# Authorship and licensing

QingCaiA commissioned this research. OpenAI Codex contributed the mathematical exploration, proofs, Lean implementation, checking scripts, literature review and exposition.

* New Lean and Python code and build files in this repository are offered under the [MIT License](LICENSE).
* The research note, README, proof map, verification report and priority report are licensed by QingCaiA under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) ([legal text](https://creativecommons.org/licenses/by/4.0/legalcode.en)). Please credit QingCaiA and the Codex contribution, link the [source repository](https://github.com/QingCaiA/zumkeller-families) and license, and indicate changes.
* The machine logs identify the software used. References, quotations and upstream declarations remain subject to the rights of their respective authors.

## External inputs

[Lean 4.19.0](https://github.com/leanprover/lean4/tree/v4.19.0) and the Git packages in [lake-manifest.json](lake-manifest.json) are external dependencies. No package tree or binary is distributed here. The pins and the printed versions in the [transcript](verification/lean.txt) specify the inputs.

The upstream [QingCaiA/zumkeller-towers](https://github.com/QingCaiA/zumkeller-towers/tree/292f68e8caa1d42c0e6a2aecfb0a7aeda193e256) has no standalone license file at that revision. This project imports it by Git revision, leaves its files unchanged and makes no claim to grant new rights over it. See the [proof map](THEOREMS.md#external-proof-inputs).

The other pinned packages retain their own notices. The licenses at the checked revisions are listed below.

| Package | License |
|---|---|
| [mathlib](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/LICENSE) | Apache 2.0 |
| [plausible](https://github.com/leanprover-community/plausible/blob/77e08eddc486491d7b9e470926b3dbe50319451a/LICENSE) | Apache 2.0 |
| [LeanSearchClient](https://github.com/leanprover-community/LeanSearchClient/blob/25078369972d295301f5a1e53c3e5850cf6d9d4c/LICENSE) | Apache 2.0 |
| [importGraph](https://github.com/leanprover-community/import-graph/blob/e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b/LICENSE) | Apache 2.0 |
| [proofwidgets](https://github.com/leanprover-community/ProofWidgets4/blob/c4919189477c3221e6a204008998b0d724f49904/LICENSE) | Apache 2.0 |
| [aesop](https://github.com/leanprover-community/aesop/blob/5d50b08dedd7d69b3d9b3176e0d58a23af228884/LICENSE) | Apache 2.0 |
| [Qq](https://github.com/leanprover-community/quote4/blob/fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02/LICENSE) | Apache 2.0 |
| [batteries](https://github.com/leanprover-community/batteries/blob/f5d04a9c4973d401c8c92500711518f7c656f034/LICENSE) | Apache 2.0 |
| [Cli](https://github.com/leanprover/lean4-cli/blob/02dbd02bc00ec4916e99b04b2245b30200e200d0/LICENSE) | MIT |
