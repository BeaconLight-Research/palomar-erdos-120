module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Erdős Problem 120 — Steinhaus Finite-Set Theorem

This challenge module states the exact variant
`Erdos120.erdos_120.variants.finite_set` from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/120.lean`), using only Mathlib imports.

*References:*
- H. Steinhaus, *Sur les distances des points dans les ensembles de mesure positive*,
  Fund. Math. **1** (1920), 93–104.
- Erdős Problems, Problem 120, https://www.erdosproblems.com/120.
-/

@[expose] public section

open Set MeasureTheory

namespace Erdos120

/--
There exists a set $E \subseteq \mathbb{R}$, dependent on set $A \subseteq \mathbb{R}$,
of positive measure which does not contain any set of the shape $a * A + b$
for some $a,b \in \mathbb{R}$ and $a \neq 0$?
-/
def Erdos120For (A : Set ℝ) : Prop := ∃ E : Set ℝ,
  MeasurableSet E ∧ 0 < volume E ∧ ∀ a b : ℝ, a ≠ 0 → ¬ .image (fun x => a * x + b) A ⊆ E

/--
Steinhaus [St20] has proved Erdős 120 to be false whenever $A$ is a finite set.
-/
theorem erdos_120.variants.finite_set {A : Set ℝ} (h : A.Finite) : ¬ Erdos120For A := by
  sorry

end Erdos120
