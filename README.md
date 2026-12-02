# Erdős Problem 120: Steinhaus Finite-Set Theorem

Machine-checked Lean 4 / Mathlib formalization of Steinhaus's finite-set theorem for [Erdős Problem 120](https://www.erdosproblems.com/120), structured for verification by the [Palomar Registry](https://palomar-registry.org).

## Theorem Formalized

The statement matches `FormalConjectures/ErdosProblems/120.lean` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/7db2ea3b91bfbd0ab620215163e6c488bbb916d5/FormalConjectures/ErdosProblems/120.lean) (pinned commit `7db2ea3b`) verbatim, using only Mathlib imports:

- **`Erdos120.erdos_120.variants.finite_set`** (Steinhaus, 1920):
  For every finite set $A \subseteq \mathbb{R}$, `¬ Erdos120For A` — that is, every Lebesgue measurable set $E \subseteq \mathbb{R}$ of positive measure contains a nontrivial affine copy $a \cdot A + b$ ($a \neq 0$, $b \in \mathbb{R}$).

### Proof Overview

1. If $A = \emptyset$, take $a = 1$ and $b = 0$.
2. Otherwise let $S = A.\mathrm{toFinset}$ with $n = |S| \ge 1$ and $R = 1 + \sum_{x \in S} |x| > 0$.
3. Because $\operatorname{volume}(E) > 0$, the restricted measure $\operatorname{volume}|_E$ is nonzero, so the Lebesgue–Besicovitch density theorem (`Besicovitch.ae_tendsto_measure_inter_div`) yields a density point $x_0 \in \mathbb{R}$ with
   $$\lim_{r \to 0^+} \frac{\operatorname{volume}(E \cap \overline{B}(x_0, r))}{\operatorname{volume}(\overline{B}(x_0, r))} = 1.$$
4. Choose $r > 0$ so that $\operatorname{volume}(E \cap \overline{B}(x_0, r)) / \operatorname{volume}(\overline{B}(x_0, r)) > 1 - (2n)^{-1}$, which implies $\operatorname{volume}(\overline{B}(x_0, r) \setminus E) < r / n$.
5. Set $a = r / (2R) > 0$ and $J = \overline{B}(x_0, r / 2)$ (of measure $r$). For every $x \in S$ and $b \in J$, the triangle inequality gives $a x + b \in \overline{B}(x_0, r)$.
6. By translation invariance and finite subadditivity of Lebesgue measure, the set of bad translates $B = \bigcup_{x \in S} \{b \in \mathbb{R} \mid a x + b \in \overline{B}(x_0, r) \setminus E\}$ satisfies
   $$\operatorname{volume}(B) \le n \cdot \operatorname{volume}(\overline{B}(x_0, r) \setminus E) < r = \operatorname{volume}(J).$$
   Thus $J \not\subseteq B$, yielding $b \in J \setminus B$ with $a x + b \in E$ for all $x \in A$.

## Repository Layout

- `Challenge.lean` — Minimal Mathlib-only statement surface (with `sorry` placeholder).
- `Erdos120.lean` — Complete proof of `Erdos120.erdos_120.variants.finite_set`.
- `Solution.lean` — Thin re-export of `Erdos120` for Palomar Comparator verification.
- `comparator.json` — Palomar Comparator configuration targeting `Erdos120.erdos_120.variants.finite_set` under standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `formalization.yaml` — `formalization.yaml` v0.4 metadata.

## Building

```bash
lake exe cache get
lake --wfail build Erdos120 Solution
lake build Challenge
```

## License

MIT License (see [LICENSE](LICENSE)). The verbatim upstream definition `Erdos120.Erdos120For` and theorem statement `Erdos120.erdos_120.variants.finite_set` originate from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/120.lean`, commit `7db2ea3b91bfbd0ab620215163e6c488bbb916d5`, Apache-2.0).
