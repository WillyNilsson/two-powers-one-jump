# One jump for powers of two and three in additive arithmetic

Let P₂ and P₃ be the powers of two and three, including 1. In additive arithmetic on the natural numbers with P₂ and P₃, each fixed formula has an ordinary decision program on assignments. Both sentence truth and the task of producing these programs from formula codes have the Turing degree of the halting problem. The same holds for a single predicate naming P₂ ∪ P₃.

The [draft manuscript](article/two-powers.pdf) gives the argument. Its [TeX source](article/two-powers.tex), [BibTeX](article/references.bib) and [claim map](article/claims.json) accompany the proof. Only the degree of the two named predicates and their union is at issue here. The synchronized sum 2ⁿ + 3ⁿ is a separate problem.

## Statements

The entry point is [Extensions/Exact.lean](Extensions/Exact.lean).

| Lean declaration | What is proved |
| --- | --- |
| `Extensions.Exact.two_powers` | For every oracle set, four equivalences with computability of the ordinary halting oracle |
| `Extensions.Exact.fixed_queries` | For each formula code, ordinary deciders for both languages, correct on every assignment |
| `Extensions.Exact.fixed_witness` | In the union language a single tower height per body bounds existential witnesses on every stack |
| `Extensions.OneJump.halting_reduction` | A total computable halting reduction with assignment-independent truth |
| `Extensions.Logarithms.gap` | Rational separation derived from the imported proof of Matveev's theorem |

[Substitution](Extensions/Substitution.lean) defines the stack semantics and truth at the zero assignment. [Pooling](Extensions/Pooling.lean) proves the interleaved recurrence and the translations. [Select](Extensions/Select.lean) explains why one halting oracle suffices to find a correct ordinary program. The upper reduction can ask adaptive questions. No truth-table upper bound is claimed.

## Reproduction

Use Elan and Python 3.11 or later. The root project pins Lean 4.36.0, mathlib and the Matveev dependency. For a standard build, run `lake build`. To verify the evidence, use

```sh
python3 -I -S -B check.py --sources-only
lake exe cache get
python3 -I -S -B check.py
```

The cache step is optional. The first command checks source digests and evidence offline. The last builds the project, runs [Audit.lean](Audit.lean), compares the resulting declaration types and axiom lists to the [inventory](evidence/declarations.json) and replays the entry module. To replay all imported dependencies as well, run `python3 -I -S -B check.py --fresh`. This is substantially slower.

The [116 proof modules](evidence/lean-source-sha256.json) comprise 56 Extensions modules, 56 FixedQuery modules and four adapted OpenAI modules. The inventory includes 403 public extension theorems. The audit inspects all local Extensions and OpenAI declarations, including generated declarations excluded from that count. It rejects local axioms in those modules and transitive axiom dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It also checks that `Matveev.matveev_rat'` is a theorem and reports its dependencies. The [arithmetic proof](Extensions/Logarithms.lean) discharges the gap hypothesis used by earlier modules.

Run `pdflatex -halt-on-error two-powers.tex` twice in `article/` to typeset the draft with TeX Live. The references are embedded in the TeX file.

## Sources and credits

Willy Nilsson posed and directed this research. Claude Fable proposed the one-jump conjecture and the use of nearly equal dilations. GPT-6.3 Astra contributed the comparison at two scales. Codex developed the proofs, Lean implementation, tests and draft. The local verification concerns the formal statements. Priority, the correspondence with the exposition and independent expert review remain separate questions.

* The [source project](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/1f124dea38647204f3762d3a52deb981e20a8c7f/research/recurrent-degrees) in [PR 55](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/pull/55) generates this closure for Lean 4.36.0. All proof module hashes match its [combined inventory](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1f124dea38647204f3762d3a52deb981e20a8c7f/research/recurrent-degrees/unified/combined.json). The present package supplies those generated modules directly, a root Lake build, a dedicated audit and the draft. The [FixedQuery library](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/1f124dea38647204f3762d3a52deb981e20a8c7f/research/frontier/decision/lean) provides the arithmetic syntax, computability tools and elimination arguments.
* The finite word construction is due to [Philipp Hieronymi and Chris Schulz](https://arxiv.org/abs/2110.11858). The article specializes their construction to encode counter machine histories.
* [OpenAI math, family 242](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/242.md) supplies the counter machine and Turing simulation. The [four files](OAI/NumberTheory/SingleFold) are covered by the [Apache 2.0 licence](licenses/OpenAI-Apache-2.0.txt). The project adapted imports and conditional rewrite names for Lean, retained the required prefix of CounterMachine and routed MacroMachine directly through it. See the [extraction script](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/1f124dea38647204f3762d3a52deb981e20a8c7f/research/recurrent-degrees/lean/counter.py). The headers on the adapted files describe the intermediate 4.33.1 port.
* E. M. Matveev's [original theorem](https://doi.org/10.1070/IM2000v064n06ABEH000314) enters via [Javier Cobos del Álamo and the lean-matveev-theorem contributors, version 0.1.0](https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550), pinned at `4ecdc9f1dc6bac40a7f61ca41f620b176704e550` under the [Apache 2.0 licence](licenses/Matveev-Apache-2.0.txt). Their project credits Claude for the formalization under the author's direction.
