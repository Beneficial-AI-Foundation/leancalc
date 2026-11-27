Lean implementation, specification and proof libraries
======================================================

CODE (LeanCalcCode): executable spreadsheet implementation and regression-test
entry points. This library never imports SPEC or PROOF. Its C output is the only
Lean code linked into the application. Tests remain here because the app exposes
headless regression-test switches; they are not logical proofs.

SPEC (LeanCalcSpec): independently readable propositions about the actual CODE
functions, plus Exact, sumSpec, productSpec and discardDecision, the definitions
needed to state those propositions. No proof tactics or proof-only helper lemmas
live here. SPEC imports CODE but never PROOF.

PROOF (LeanCalcProof): one theorem for each named specification, with the
specification itself as the theorem's type. Private helper lemmas and the local
ByteArray equality instance exist only here. Proofs cannot silently drift to a
different claim: the checker also kernel-checks every contract/theorem pairing.

Reading order (SPEC/LeanCalcSpec.lean imports the groups in this order)
--------------------------------------------------------------------
1. Correctness.lean: exact arithmetic, aggregate statistics and lazy conditionals.
2. Persistence.lean: lossless recovery of accepted native bytes and rejection
   of detectable information loss. Unchanged disk bytes are an explicit premise.
3. FilePrivacy.lean: save cancellation, detected disk conflicts and failed native
   encoding cannot write in the specified continuations.
4. Privacy.lean: closed-formula workbook independence and effect-free adapters.
5. Stability.lean: storage/navigation bounds, work limits and reported errors.
6. Editing.lean: cell isolation, snapshots, undo/redo and history limits.

Each of the 78 named Prop definitions has a short English description, and every
group states its scope. These are not blanket claims that every spreadsheet
function is correct, the app never crashes, or all app activity is private.
Native code, the OS, allocation failure, clipboard sharing and foreign-format
converters are outside the proved model. No new theorem is claimed by this
refactor; all original assumptions and conclusions have been retained.

Building
--------
From this directory, with the pinned toolchain:
  lake build                 # CODE only (default)
  lake build LeanCalcSpec     # CODE plus contracts
  lake build LeanCalcProof    # all three libraries

From the repository root:
  python3 SRC/check_proofs.py # fresh objects, all 78 pairs, allowed-axiom audit
  python3 SRC/build.py        # native app, regression suite, proofs and PDFs

source_layout.py is the shared ordered module manifest. It rejects unlisted Lean
files and forbidden imports. verification.json records checked source hashes,
specification coverage, dependency graph and each theorem's standard axioms.
The only permitted axioms are propext, Classical.choice and Quot.sound; sorryAx
and arbitrary additional axioms are rejected. No proofs are linked into the app.
