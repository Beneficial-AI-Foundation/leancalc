Lean implementation, specification and proof libraries
======================================================

CODE (LeanCalcCode): executable spreadsheet implementation and regression-test
entry points. This library never imports SPECS or PROOFS. Its C output is the only
Lean code linked into the application. Tests remain here because the app exposes
headless regression-test switches; they are not logical proofs.

SPECS (LeanCalcSpec): independently readable propositions about the actual CODE
functions, plus Exact, sumSpec, productSpec and discardDecision, the definitions
needed to state those propositions. No proof tactics or proof-only helper lemmas
live here. SPECS imports CODE but never PROOFS.

PROOFS (LeanCalcProof): one theorem for each named specification, with the
specification itself as the theorem's type. Private helper lemmas and the local
ByteArray equality instance exist only here. Proofs cannot silently drift to a
different claim: the checker also kernel-checks every contract/theorem pairing.

Reading order (SPECS/SPECS_FOR_HUMANS/LeanCalcSpec.lean)
------------------------------------------------------
The library directory is SPECS. The 62 primary specs now live
in three subfolders, each with a Requirements.txt describing the requested scope,
current evidence and gaps. The 69 original clauses are grouped into 47 primary
contracts. Merged contracts conjoin the complete original clauses; their component
proofs are private lemmas. No hypothesis or conclusion has been dropped.

Privacy & Security/ (7 specs)
  Imports quote the folder name: SPECS.SPECS_FOR_HUMANS.«Privacy & Security».Devices
  Devices.lean: checked signing permissions and conditional absence of camera
  and microphone capture. macOS enforcement is a stated premise, not proved.
  Effects.lean: effect-free calculation and decoding adapters. These are local
  no-IO results, not a whole-app network-isolation proof.
  FileSaving.lean: save cancellation, conflicts and rejected serialization.
  Calculation.lean: closed-expression workbook noninterference.
  The requested preferences exception and Privacy mode are not implemented/proved.
Stability/ (11 specs)
  Bounds.lean: logical storage/navigation bounds, work limits, history length
  and reported errors. Native memory isolation, crash freedom and allocation
  capacity remain outside the proved model; Requirements.txt gives the details.
Correctness/ (23 specs)
  Arithmetic.lean: exact arithmetic, aggregate statistics and lazy conditionals.
  Persistence.lean: recovery of accepted native bytes; unchanged read-back bytes
  are an explicit premise. This includes the user's save/reload example.
  Editing.lean: cell isolation, snapshots and undo/redo.

Each primary promise starts with /--PRIMARY SPEC and retains its hypotheses.
The compile manifest uses dependency order; the reading catalogue lists the
three categories in the user's order. Supporting specs stay in their existing
SECONDARY_SPECS layout.

Sixteen supporting specs live in SPECS/SECONDARY_SPECS/, introduced by
/--SECONDARY SPEC. These are evaluator base cases, arithmetic/storage identities,
serializer/reader connections and save-handler decompositions used to support
proofs or connect their models to production handlers. Each has a short comment
explaining its supporting role. Users do not need to read these files.

The primary catalogue imports no secondary specifications. SPECS/LeanCalcSpec.lean
is the complete catalogue used by PROOFS and imports both categories. The shared
Exact, sumSpec, productSpec and discardDecision definitions stay beside the
primary statements that need their vocabulary; their ordinary doc comments are
not additional promises. Private proof lemmas and all proof bodies stay in PROOFS.

All 78 named propositions still have matching kernel-checked theorems. These are
not blanket claims that every spreadsheet function is correct, the app never crashes, or all app activity is private.
Native code, the OS, allocation failure, clipboard sharing and foreign-format
converters are outside the proved model. The merged contracts preserve all original assumptions and conclusions.

Building
--------
From this directory, with the pinned toolchain:
  lake build                 # CODE, SPECS and PROOFS (default)
  lake build LeanCalcSpec     # CODE plus contracts
  lake build LeanCalcProof    # all three libraries

From the repository root:
  python3 SRC/TOOLS/check_proofs.py # fresh objects, all 78 pairs, allowed-axiom audit
  python3 SRC/TOOLS/build.py        # native app, regression suite, proofs and PDFs

source_layout.py is the shared ordered module manifest. It rejects unlisted Lean
files and forbidden imports. verification.json records checked source hashes,
specification coverage and classification, per-category counts, dependency graph and each theorem's
standard axioms. Marker/path/catalogue mismatches and primary imports of secondary
specs are rejected.
The only permitted axioms are propext, Classical.choice and Quot.sound; sorryAx
and arbitrary additional axioms are rejected. No proofs are linked into the app.

The plain-English PRIMARY SPEC comments match column C in specs.csv. Each file
and spreadsheet block starts with broader promises, followed by details. The
proof checker rejects differences in wording, names, grouping or reading order.

There is one additional primary contract beyond the original 47 grouped promises:
no_camera_or_microphone_capture. Its OS-enforcement premise is not a Lean axiom.
The build consumes CODE.DevicePolicy and verifies the actual signed permissions
with SRC/TOOLS/verify_device_policy.py before testing and after final packaging updates.
