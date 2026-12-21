#!/usr/bin/env python3
"""Make the Windows icon files from the selected artwork (needs Pillow; run by hand).

  build_windows_icon.py

Writes SRC/assets/LeanCalc.ico (16 to 256 pixels, linked into LeanCalc.exe by
SRC/NATIVE/windows_icon.rc) and SRC/assets/LeanCalc-256.png (the window and taskbar
icon the Windows app sets at start-up). Both are committed: the offline Windows
builder has no Pillow. The artwork is the centre 1110 pixels of SRC/assets/LeanCalc.png,
the same crop as the VeriApps store icon, so all icons match."""
from pathlib import Path

from PIL import Image

ROOT = Path(__file__).resolve().parents[2]
ASSETS = ROOT/'SRC/assets'
CROP = 1110
SIZES = (16, 24, 32, 48, 64, 128, 256)


def main():
    with Image.open(ASSETS/'LeanCalc.png') as artwork:
        artwork = artwork.convert('RGBA')
        left = (artwork.width - CROP)//2
        top = (artwork.height - CROP)//2
        square = artwork.crop((left, top, left + CROP, top + CROP))
    lanczos = getattr(Image, 'Resampling', Image).LANCZOS
    images = [square.resize((size, size), lanczos) for size in SIZES]
    images[-1].save(ASSETS/'LeanCalc.ico', format='ICO', sizes=[(s, s) for s in SIZES],
                    append_images=images[:-1])
    images[-1].save(ASSETS/'LeanCalc-256.png', format='PNG', optimize=True)


if __name__ == '__main__':
    main()
