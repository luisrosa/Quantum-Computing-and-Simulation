# How to check a result

A useful report points to a paper, a numbered statement, and the version you read. The [manuscript index](papers/README.md) links each review guide.

## Mathematical review

- For a possible counterexample, supply the input, the hypotheses it satisfies, the claimed output and the calculation giving a different output. A small example is ideal.
- For prior work, please include the earliest version you can locate and the precise theorem, lemma or equation. Explain how to translate the input, output, promise, error measure and work bound. A stronger theorem under the same access model is particularly helpful.
- For a formalization gap, identify the hypothesis in [the statement index](formal/STATEMENTS.md) and the proof step needed to obtain it. Formal declarations sometimes take data as input that an algorithm must compute.

## Changes

Run the [reproduction checks](REPRODUCING.md) relevant to your change. Keep code examples deterministic, including a seed if used. For a TeX change, rebuild the affected PDF, refresh the source record and check the statement links. Match any new results to the [attribution record](papers/LITERATURE.md) and any new preprint identifiers to the [chronology](literature/PREPRINTS.md). Please keep generated scratch files and Lean caches out of commits.

Use the [license](LICENSE) that applies to the file you are contributing. Identify borrowed material and its terms. Discuss changes to a theorem's hypotheses before extending its claim in the abstract.
