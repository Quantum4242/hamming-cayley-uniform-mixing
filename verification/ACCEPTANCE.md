# Staged clean acceptance — Structural Cayley uniform mixing

**PASS: 148/148 Lean modules compiled and stock LeanChecker replayed; 728 explicit axiom reports, standard only.** No proof admissions or nonstandard axioms. Lean 4.36.0 pin 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. All 148 accepted modules have matching source and output artifact SHA256 records, plus individual compile and replay logs.

98 live structural proof modules (485 reports); four source-preserving/narrow dependency adapters (22 reports); 46 earlier graph proof modules (221 reports). The full suite uses only pinned Lean, Mathlib and its standard companions.

This is a staged clean build, not three complete repeated builds: 47 unchanged dependency-closed original modules accepted in initial clean stage; 50 additional modules accepted in clean v5; 51 additional modules accepted in final v9. At stage boundaries only successfully completed unchanged dependency-closed modules were copied after validation of their source and output hashes and compile/stock replay reports. Mathlib official caches were reused; we did not recompile or independently replay all Mathlib.

The initial wide run was stopped intentionally after 62 successful modules; only 47 Mathlib-only modules were inherited in v5. v5 reached 97/144 before a missing import for ThinQuotientApprox, caused by deliberately narrowing upstream imports. v9 added an explicit narrow helper import, with unchanged proof body, and reused the 97 already green modules before completing the remaining 51. The intermediate failure was a missing explicit import, corrected before final successful verification. Intermediate unsuccessful attempts are omitted from the public accepted-module logs. A separate fully fresh replay can be requested via the source package.

Six modules have explicit import-only edits in the isolated package; all other new mathematical source bodies unchanged. The mathematical bodies were not edited. The four narrow adapters are documented in the source snapshot and exact source manifest (previous assets or direct proof of the same generic API, not novel research results).

The final source manifest and SHA-256 list accompany the source package. All published Lean source files are byte-identical to the accepted files; the public metadata omits unnecessary local paths and internal provenance. Diagnostic source paths in log copies are made relative; diagnostic text, axiom reports, module names, line references and replay outputs are unchanged.

The verification directory includes all 148 accepted module compile/replay logs and three stages of hash-linked result records. The result JSON lists module source hashes and compiled artifact hashes. Initial stage records are filtered to the 47 accepted inherited modules, retaining full data for these modules. The second and final stage records include every accepted module. The final counts are 148 modules and 728 audit reports.

This establishes the included Lean formal statements; it is not peer review or a priority determination.
