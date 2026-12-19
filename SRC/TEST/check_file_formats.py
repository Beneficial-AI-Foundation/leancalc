#!/usr/bin/env python3
"""Independent ZIP/XML fixtures exercise the native XLSX reader, without Python at runtime."""
from pathlib import Path
import json
import re
import subprocess
import sys
import tempfile
import zipfile
import xml.etree.ElementTree as ET
ROOT = Path(__file__).resolve().parents[2]
BINARY = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT/'dist/LeanCalc.app/Contents/MacOS/LeanCalc'
NS = 'http://schemas.openxmlformats.org/spreadsheetml/2006/main'
RELS = 'http://schemas.openxmlformats.org/package/2006/relationships'

def main():
    result = subprocess.run([str(BINARY), '--file-formats-test'], cwd=ROOT, text=True, capture_output=True, check=True)
    print(result.stdout, end='')
    with zipfile.ZipFile(ROOT/'tmp/file-formats/styled.xlsx') as archive:
        base = {n: archive.read(n) for n in archive.namelist()}
    style = ET.fromstring(base['xl/styles.xml'])
    assert style.find('{'+NS+'}fonts')[1].find('{'+NS+'}i') is not None
    assert ET.fromstring(base['xl/worksheets/sheet1.xml']).find('.//{'+NS+'}f').text == 'A1*3'
    columns = ET.fromstring(base['xl/worksheets/sheet1.xml']).find('{'+NS+'}cols')
    assert abs(float(columns[0].attrib['width'])*7+5 - 146) < 1e-6
    xfs = style.find('{'+NS+'}cellXfs')
    first = ET.fromstring(base['xl/worksheets/sheet1.xml']).find('.//{'+NS+'}c')
    assert xfs[int(first.attrib['s'])].find('{'+NS+'}alignment').attrib['horizontal'] == 'center'
    # Inspect the stored values directly. Recalculating on open can hide a bad cache.
    times = ET.fromstring(base['xl/worksheets/sheet2.xml'])
    cells = {c.attrib['r']: c for c in times.iter('{'+NS+'}c')}
    for row, fmt_id, days, hours in [(1,'20',0.5,12), (2,'46',1.25,30)]:
        value, result = cells[f'B{row}'], cells[f'C{row}']
        assert xfs[int(value.attrib['s'])].attrib['numFmtId'] == fmt_id
        assert float(value.findtext('{'+NS+'}v')) == days
        assert result.findtext('{'+NS+'}f') == f'B{row}*24'
        assert float(result.findtext('{'+NS+'}v')) == hours
    print('PASS: Independent XML inspection validates XLSX formulas fonts widths and cell alignment')
    # Bug 11 of 12 December 2026: no white fill (it hides other programs' grid lines), and
    # the sheet states its used range.
    sheet = ET.fromstring(base['xl/worksheets/sheet1.xml'])
    colours = [c.attrib.get('rgb', '').upper() for c in style.iter('{'+NS+'}fgColor')]
    assert 'FFFFFFFF' not in colours, colours
    for xf in xfs:
        fill = style.find('{'+NS+'}fills')[int(xf.attrib['fillId'])].find('{'+NS+'}patternFill')
        assert (xf.attrib.get('applyFill', '0') == '1') == (fill.attrib['patternType'] == 'solid'), xf.attrib
    assert list(sheet)[0].tag == '{'+NS+'}dimension' and re.fullmatch(r'A1:[A-Z]+[0-9]+', sheet[0].attrib['ref']), list(sheet)[0].attrib
    cells = [c.attrib['r'] for c in sheet.iter('{'+NS+'}c')]
    last = sheet[0].attrib['ref'].split(':')[1]
    assert max(int(re.sub('[A-Z]', '', c)) for c in cells) == int(re.sub('[A-Z]', '', last)) and max(re.sub('[0-9]', '', c) for c in cells) == re.sub('[0-9]', '', last), (cells, last)
    print('PASS: XLSX writes no white fill and states the used range')
    # Bug 4 of 12 December 2026: each row number must be level with its row's text.
    # The PDF's drawing commands are read directly: each row number and the first cell
    # of its row must be written on the same baseline, to within one point.
    import zlib
    data = (ROOT/'tmp/file-formats/plain.pdf').read_bytes()
    drawing = ''
    for stream in re.findall(rb'stream\r?\n(.*?)endstream', data, re.S):
        try:
            drawing += ' '.join(zlib.decompress(stream).decode('latin1').split()) + ' '
        except zlib.error:
            pass
    if sys.platform == 'darwin':
        numbers = [float(y) for y, _ in re.findall(r'36 ([0-9.]+) Tm /\w+ 1 Tf \((\d+)\) Tj', drawing)]
        cells = [float(y) for y in re.findall(r'1 0 0 1 70 ([0-9.]+) cm BT', drawing)]
    else:  # SRC/NATIVE/pdf_portable.c writes uncompressed streams; cell text follows its clip box
        drawing = data.decode('latin1')
        numbers = [float(y) for y, _ in re.findall(r'BT /F1 9\.00 Tf 36\.00 ([0-9.]+) Td \((\d+)\) Tj ET', drawing)]
        cells = [float(y) for y in re.findall(r're W n [0-9. rgRG]+\nBT /F\d+ [0-9.]+ Tf 70\.00 ([0-9.]+) Td', drawing)]
    assert len(numbers) == 3 and len(cells) == 3, (numbers, cells)
    for number, cell in zip(numbers, cells):
        assert abs(number - cell) < 1, (number, cell)
    print('PASS: PDF row numbers are level with the text of their rows')
    def sheet(content):
        return f'<worksheet xmlns="{NS}"><sheetData><row r="1">{content}</row></sheetData></worksheet>'
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp)/'external.xlsx'
        def read(changes, rejected=None):
            content = dict(base, **changes)
            content.pop('LeanCalc/creator.txt', None)
            with zipfile.ZipFile(path,'w',zipfile.ZIP_DEFLATED) as z:
                for name,value in content.items(): z.writestr(name,value)
            r = subprocess.run([str(BINARY),'--inspect-file',str(path)],text=True,capture_output=True)
            if rejected:
                assert r.returncode and rejected in r.stderr, (r.returncode,r.stderr)
                return
            assert r.returncode == 0, r.stderr
            return json.loads(r.stdout)
        shared=f'<sst xmlns="{NS}"><si><r><t>λ </t></r><r><t>&amp; text</t></r></si><si><t>=1+1</t></si></sst>'
        rels=base['xl/_rels/workbook.xml.rels'].decode().replace('</Relationships>', '<Relationship Id="shared" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/sharedStrings" Target="sharedStrings.xml"/></Relationships>')
        b=read({'xl/sharedStrings.xml':shared,'xl/_rels/workbook.xml.rels':rels,'xl/worksheets/sheet1.xml':sheet('<c r="A1" t="s"><v>0</v></c><c r="B1" t="s"><v>1</v></c>')})
        cells={c[0]:c[1] for c in b[0]['cells']}
        assert cells['A1']==['λ & text','λ & text'] and cells['B1']==["'=1+1",'=1+1']
        print('PASS: External rich shared strings preserve Unicode and formula-looking text')
        b=read({'xl/worksheets/sheet1.xml':sheet('<c r="B1"><f t="shared" si="0"/><v>4</v></c><c r="A1"><f t="shared" si="0" ref="A1:B1">COLUMN()*2</f><v>2</v></c>')})
        assert dict((c[0],c[1][0]) for c in b[0]['cells'])['B1']=='=COLUMN()*2'
        print('PASS: Shared formulas resolve even when the dependent precedes the anchor')
        b=read({'xl/worksheets/sheet1.xml':sheet('<c r="A1"><f t="shared" si="0">A2+$B$2</f><v>0</v></c><c r="B1"><f t="shared" si="0"/><v>0</v></c>')})
        assert dict((c[0],c[1][0]) for c in b[0]['cells'])['B1']=='=B2+$B$2'
        print('PASS: Shared formula relocation preserves absolute references')
        b=read({'xl/worksheets/sheet1.xml':sheet('<c r="A1" t="str"><f>"_xlfn.SAVERAGE("</f><v>_xlfn.SAVERAGE(</v></c>')})
        assert b[0]['cells'][0][1][0]=='="_xlfn.SAVERAGE("'
        print('PASS: Excel formula import never rewrites quoted string contents')
        for name,changes,error in [
            ('Out-of-bounds data',{'xl/worksheets/sheet1.xml':sheet('<c r="AA1"><v>9</v></c>')},'beyond column Z'),
            ('Duplicate cell addresses',{'xl/worksheets/sheet1.xml':sheet('<c r="A1"><v>1</v></c><c r="A1"><v>2</v></c>')},'Duplicate Excel'),
            ('Missing shared formula anchors',{'xl/worksheets/sheet1.xml':sheet('<c r="A1"><f t="shared" si="7"/></c>')},'Missing shared'),
            ('Missing shared strings',{'xl/worksheets/sheet1.xml':sheet('<c r="A1" t="s"><v>1000</v></c>')},'outside the string table'),
            ('External workbook parts',{'_rels/.rels':base['_rels/.rels'].decode().replace('Target="xl/workbook.xml"','Target="https://example.invalid/workbook.xml" TargetMode="External"')},'External workbook'),
            ('Package traversal',{'_rels/.rels':base['_rels/.rels'].decode().replace('Target="xl/workbook.xml"','Target="../../workbook.xml"')},'escapes its package'),
            ('DTD/entity declarations',{'xl/worksheets/sheet1.xml':'<!DOCTYPE worksheet [<!ENTITY secret SYSTEM "file:///nonexistent">]>'+sheet('<c r="A1" t="inlineStr"><is><t>&secret;</t></is></c>')},'DTD'),
        ]:
            read(changes,rejected=error)
            print(f'PASS: {name} are rejected by the native XLSX reader')
        # #34: neither date system may shift a time or elapsed duration. A
        # duration of 60.5 days is valid even though serial date 60 is not.
        def check_times(workbook):
            formats = {18:'h:mm am/pm', 19:'h:mm:ss am/pm', 20:'h:mm', 21:'h:mm:ss',
                       45:'mm:ss', 46:'[h]:mm:ss', 47:'mmss.0'}
            for fmt_id, code in formats.items():
                styles = base['xl/styles.xml'].decode().replace('numFmtId="0"', f'numFmtId="{fmt_id}"')
                cells = sheet('<c r="A1" s="0"><v>0.5</v></c><c r="B1"><f>A1*24</f></c>'
                              '<c r="C1" s="0"><v>60.5</v></c><c r="D1"><f>C1*24</f></c>')
                first = read({'xl/styles.xml':styles, 'xl/workbook.xml':workbook,
                              'xl/worksheets/sheet1.xml':cells})[0]
                values = dict(first['cells'])
                assert values['A1'][0] == '0.5' and values['B1'][1] == '12', (fmt_id, values)
                assert values['C1'][0] == '60.5' and values['D1'][1] == '1452', (fmt_id, values)
                assert first['styles'][0]['numberFormat'] == code, (fmt_id, first['styles'])

        date_styles=base['xl/styles.xml'].decode().replace('numFmtId="0"','numFmtId="14"')
        b=read({'xl/styles.xml':date_styles,'xl/worksheets/sheet1.xml':sheet('<c r="A1" s="0"><v>1</v></c>')})
        assert b[0]['cells'][0][1][0]=='2'
        check_times(base['xl/workbook.xml'])
        print('PASS: Excel early-1900 date serials map to the native calendar')
        wb=base['xl/workbook.xml'].decode().replace('<bookViews>','<workbookPr date1904="1"/><bookViews>')
        # #40: a clock format can hide the date of a timestamp. Keep the
        # date and the timestamp in the same epoch without guessing from size.
        mixed = ET.fromstring(base['xl/styles.xml'])
        formats = mixed.find('{'+NS+'}cellXfs')
        formats[0].set('numFmtId','14')
        formats[1].set('numFmtId','20')
        cells = sheet('<c r="A1"><v>43538</v></c><c r="B1" s="1"><v>43538.75</v></c>'
                      '<c r="C1"><f>B1-A1</f></c><c r="D1"><f>(B1-A1)*24</f></c>'
                      '<c r="E1"><v>0</v></c><c r="F1"><f>YEAR(E1)</f></c>'
                      '<c r="G1"><f>DATE(2023,3,15)-A1</f></c>')
        b=read({'xl/styles.xml':ET.tostring(mixed),'xl/workbook.xml':wb,
                'xl/worksheets/sheet1.xml':cells})
        values = dict(b[0]['cells'])
        assert [values[c][1] for c in ('C1','D1','F1','G1')] == ['0.75','18','1904','0'], values
        # Check the exported workbook before reopening recalculates the results.
        with zipfile.ZipFile(ROOT/'tmp/file-formats/date1904.xlsx') as z:
            props = ET.fromstring(z.read('xl/workbook.xml')).find('{'+NS+'}workbookPr')
            assert props.attrib['date1904'] == '1'
            xml = ET.fromstring(z.read('xl/worksheets/sheet1.xml'))
            saved = {c.attrib['r']: c.findtext('{'+NS+'}v') for c in xml.iter('{'+NS+'}c')}
            assert [float(saved[c]) for c in ('A1','B1','C1','D1')] == [43538,43538.75,18,0], saved
        check_times(wb)
        print('PASS: Excel 1904 date serials map to the native calendar')
        read({'xl/styles.xml':date_styles,'xl/worksheets/sheet1.xml':sheet('<c r="A1" s="0"><v>60</v></c>')},rejected='fictitious')
        print('PASS: Fictitious Excel leap-day cells receive an explicit diagnostic')
        # Both font defaults and rejection of malformed new fields are important
        # for native documents produced before these formatting controls existed.
    # Reconstructed from BUGS screenshots; inspect actual saved OOXML, including
    # cached results, independently of LeanCalc's own reader.
    subprocess.run([str(BINARY), '--screenshot-roundtrip-test'], cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
    with zipfile.ZipFile(ROOT/'tmp/range-shortcuts/screenshot-table.xlsx') as z:
        sheetxml = ET.fromstring(z.read('xl/worksheets/sheet1.xml'))
        sx = ET.fromstring(z.read('xl/styles.xml'))
        cells = {c.attrib['r']: c for c in sheetxml.findall('.//{'+NS+'}c')}
        assert set(cells) == {'A2','A3','A4','A5','A6','A7','B4','B5','B6','B7','B8'}
        for row in range(2,7): assert float(cells[f'A{row}'].find('{'+NS+'}v').text) == row-1
        assert cells['A7'].find('{'+NS+'}f').text == 'SUM(A2:A6)'
        assert float(cells['A7'].find('{'+NS+'}v').text) == 15
        assert cells['B4'].find('{'+NS+'}f').text == 'COS(A6)'
        import math
        value = math.cos(5)
        for row in range(4,9):
            c = cells[f'B{row}']
            assert abs(float(c.find('{'+NS+'}v').text)-value) < 1e-12
            if row > 4: assert c.find('{'+NS+'}f').text == f'SQRT(B{row-1})'
            value = math.sqrt(value)
        xf = sx.find('{'+NS+'}cellXfs')[int(cells['A7'].attrib['s'])]
        assert sx.find('{'+NS+'}fonts')[int(xf.attrib['fontId'])].find('{'+NS+'}b') is not None
    print('PASS: Independent XML confirms reconstructed XLSX addresses formulas cached math and bold total')
    print('Independent XLSX fixtures passed.')

if __name__ == '__main__': main()
