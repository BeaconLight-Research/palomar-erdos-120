module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Erdős Problem 120 — Steinhaus Finite-Set Theorem

Complete formalization of `Erdos120.erdos_120.variants.finite_set` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/120.lean`):
every Lebesgue measurable set $E \subseteq \mathbb{R}$ of positive measure contains an
affine copy $a \cdot A + b$ ($a \neq 0$) of every finite set $A \subseteq \mathbb{R}$.

## Proof Overview

1. If $A = \emptyset$, take $a = 1, b = 0$.
2. Otherwise let $S = A.\mathrm{toFinset}$ with $n = |S| \ge 1$ and $R = 1 + \sum_{x \in S} |x| > 0$.
3. By the Lebesgue–Besicovitch density theorem (`Besicovitch.ae_tendsto_measure_inter_div`),
   since $\operatorname{volume}(E) > 0$, there exists a density point $x_0 \in \mathbb{R}$ with
   $$\lim_{r \to 0^+} \frac{\operatorname{volume}(E \cap \overline{B}(x_0, r))}{\operatorname{volume}(\overline{B}(x_0, r))} = 1.$$
4. Choose $r > 0$ such that
   $\operatorname{volume}(E \cap \overline{B}(x_0, r)) / \operatorname{volume}(\overline{B}(x_0, r)) > 1 - (2n)^{-1}$,
   so $\operatorname{volume}(\overline{B}(x_0, r) \setminus E) < r / n$.
5. Set $a = r / (2R) > 0$ and $J = \overline{B}(x_0, r / 2)$ (of measure $r$).
   For every $x \in S$ and $b \in J$, $a x + b \in \overline{B}(x_0, r)$.
6. By translation invariance and subadditivity of Lebesgue measure, the set of bad translates
   $B = \bigcup_{x \in S} \{b \in \mathbb{R} \mid a x + b \in \overline{B}(x_0, r) \setminus E\}$
   has measure at most $n \cdot \operatorname{volume}(\overline{B}(x_0, r) \setminus E) < r = \operatorname{volume}(J)$.
   Hence there exists $b \in J \setminus B$, which satisfies $a x + b \in E$ for all $x \in A$.
-/

@[expose] public section

open Set MeasureTheory Filter Metric
open scoped ENNReal Topology

namespace Erdos120

/--
There exists a set $E \subseteq \mathbb{R}$, dependent on set $A \subseteq \mathbb{R}$,
of positive measure which does not contain any set of the shape $a * A + b$
for some $a,b \in \mathbb{R}$ and $a \neq 0$?
-/
def Erdos120For (A : Set ℝ) : Prop := ∃ E : Set ℝ,
  MeasurableSet E ∧ 0 < volume E ∧ ∀ a b : ℝ, a ≠ 0 → ¬ .image (fun x => a * x + b) A ⊆ E

private lemma exists_density_interval {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hE_pos : 0 < volume E) {n : ℕ} (hn : 0 < n) :
    ∃ x₀ : ℝ, ∃ r : ℝ, 0 < r ∧
      volume (closedBall x₀ r \ E) < ENNReal.ofReal r / (n : ℝ≥0∞) := by
  have hne_zero : volume.restrict E ≠ 0 := by
    intro h0
    have : (volume.restrict E) univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ] at this
    exact hE_pos.ne' this
  have : NeBot (ae (volume.restrict E)) := ae_neBot.mpr hne_zero
  obtain ⟨x₀, hx₀⟩ := (Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) E).exists
  have h2n_pos : (0 : ℝ≥0∞) < 2 * (n : ℝ≥0∞) := by positivity
  have h_inv_pos : (0 : ℝ≥0∞) < (2 * (n : ℝ≥0∞))⁻¹ := ENNReal.inv_pos.mpr (by finiteness)
  have h_inv_lt_one : (2 * (n : ℝ≥0∞))⁻¹ < 1 := by
    rw [ENNReal.inv_lt_one]
    have hn1 : (1 : ℝ≥0∞) ≤ n := by exact_mod_cast hn
    calc (1 : ℝ≥0∞) < 2 * 1 := by norm_num
      _ ≤ 2 * (n : ℝ≥0∞) := by gcongr
  have h_lt_one : 1 - (2 * (n : ℝ≥0∞))⁻¹ < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h_inv_pos.ne'
  have h_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      1 - (2 * (n : ℝ≥0∞))⁻¹ < volume (E ∩ closedBall x₀ r) / volume (closedBall x₀ r) :=
    hx₀.eventually (Ioi_mem_nhds h_lt_one)
  have h_pos_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have h_ev' : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < r ∧ 1 - (2 * (n : ℝ≥0∞))⁻¹ < volume (E ∩ closedBall x₀ r) / volume (closedBall x₀ r) :=
    h_pos_ev.and h_ev
  obtain ⟨r, hr_pos, hr_dens⟩ := h_ev'.exists
  refine ⟨x₀, r, hr_pos, ?_⟩
  have hvol_ball : volume (closedBall x₀ r) = ENNReal.ofReal (2 * r) := by
    rw [Real.volume_closedBall]
  have hvol_ne_zero : volume (closedBall x₀ r) ≠ 0 := by
    rw [hvol_ball]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hvol_ne_top : volume (closedBall x₀ r) ≠ ⊤ := by
    rw [hvol_ball]
    exact ENNReal.ofReal_ne_top
  have h_split : volume (closedBall x₀ r \ E) + volume (E ∩ closedBall x₀ r) =
      volume (closedBall x₀ r) := by
    rw [inter_comm E (closedBall x₀ r), add_comm]
    exact measure_inter_add_sdiff (closedBall x₀ r) hE_meas
  have h_mul : (1 - (2 * (n : ℝ≥0∞))⁻¹) * volume (closedBall x₀ r) <
      volume (E ∩ closedBall x₀ r) := by
    rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hvol_ne_zero) (Or.inl hvol_ne_top)] at hr_dens
  have h_rhs : ENNReal.ofReal r / (n : ℝ≥0∞) =
      (2 * (n : ℝ≥0∞))⁻¹ * volume (closedBall x₀ r) := by
    rw [hvol_ball, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    have h2 : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
    calc ENNReal.ofReal r * (n : ℝ≥0∞)⁻¹
        = (n : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * 2 * ENNReal.ofReal r) := by rw [h2, one_mul, mul_comm]
      _ = (2 : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)⁻¹ * (2 * ENNReal.ofReal r) := by ring
  rw [h_rhs]
  have h_add_eq : (1 - (2 * (n : ℝ≥0∞))⁻¹) * volume (closedBall x₀ r) +
      (2 * (n : ℝ≥0∞))⁻¹ * volume (closedBall x₀ r) = volume (closedBall x₀ r) := by
    rw [← add_mul, tsub_add_cancel_of_le h_inv_lt_one.le, one_mul]
  by_contra h_ge
  push Not at h_ge
  have h_sum_lt : volume (closedBall x₀ r) < volume (closedBall x₀ r) := by
    calc volume (closedBall x₀ r)
        = (1 - (2 * (n : ℝ≥0∞))⁻¹) * volume (closedBall x₀ r) +
            (2 * (n : ℝ≥0∞))⁻¹ * volume (closedBall x₀ r) := h_add_eq.symm
      _ < volume (E ∩ closedBall x₀ r) + volume (closedBall x₀ r \ E) :=
          ENNReal.add_lt_add_of_lt_of_le (by finiteness) h_mul h_ge
      _ = volume (closedBall x₀ r) := by rw [add_comm, h_split]
  exact lt_irrefl _ h_sum_lt

/--
Steinhaus [St20] has proved Erdős 120 to be false whenever $A$ is a finite set.
-/
theorem erdos_120.variants.finite_set {A : Set ℝ} (h : A.Finite) : ¬ Erdos120For A := by
  rintro ⟨E, hE_meas, hE_pos, hE_avoid⟩
  by_cases hA_empty : A = ∅
  · exact hE_avoid 1 0 one_ne_zero (by simp [hA_empty])
  · let S : Finset ℝ := h.toFinset
    have hS_nonempty : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hS
      apply hA_empty
      ext x
      simp only [mem_empty_iff_false, iff_false]
      intro hx
      have : x ∈ S := h.mem_toFinset.mpr hx
      simp [hS] at this
    have hn_pos : 0 < S.card := Finset.card_pos.mpr hS_nonempty
    obtain ⟨x₀, r, hr_pos, hr_diff⟩ := exists_density_interval hE_meas hE_pos hn_pos
    let R : ℝ := 1 + ∑ x ∈ S, |x|
    have hR_pos : 0 < R := by
      have hsum_nonneg : 0 ≤ ∑ x ∈ S, |x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith
    have hx_le_R : ∀ x ∈ S, |x| ≤ R := by
      intro x hx
      have hle : |x| ≤ ∑ y ∈ S, |y| :=
        Finset.single_le_sum (fun y _ => abs_nonneg y) hx
      linarith
    let a : ℝ := r / (2 * R)
    have ha_pos : 0 < a := by positivity
    let J : Set ℝ := closedBall x₀ (r / 2)
    have hvol_J : volume J = ENNReal.ofReal r := by
      simp only [J, Real.volume_closedBall]
      congr 1
      ring
    let D : Set ℝ := closedBall x₀ r \ E
    let B : Set ℝ := ⋃ x ∈ S, (fun b => a * x + b) ⁻¹' D
    have hvol_B_lt : volume B < volume J := by
      have h_le : volume B ≤ ∑ x ∈ S, volume ((fun b => a * x + b) ⁻¹' D) :=
        measure_biUnion_finset_le S (fun x => (fun b => a * x + b) ⁻¹' D)
      have h_eq : ∀ x ∈ S, volume ((fun b => a * x + b) ⁻¹' D) = volume D := by
        intro x _
        exact measure_preimage_add volume (a * x) D
      calc volume B
          ≤ ∑ x ∈ S, volume ((fun b => a * x + b) ⁻¹' D) := h_le
        _ = ∑ _x ∈ S, volume D := Finset.sum_congr rfl h_eq
        _ = (S.card : ℝ≥0∞) * volume D := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < (S.card : ℝ≥0∞) * (ENNReal.ofReal r / (S.card : ℝ≥0∞)) := by
            rw [mul_comm (S.card : ℝ≥0∞) (volume D), mul_comm (S.card : ℝ≥0∞)]
            exact ENNReal.mul_lt_mul_left (by exact_mod_cast hn_pos.ne')
              (ENNReal.natCast_ne_top S.card) hr_diff
        _ = ENNReal.ofReal r := by
            rw [ENNReal.mul_div_cancel (by exact_mod_cast hn_pos.ne')
              (ENNReal.natCast_ne_top S.card)]
        _ = volume J := hvol_J.symm
    have h_not_sub : ¬ J ⊆ B := by
      intro hsub
      exact not_lt_of_ge (measure_mono hsub) hvol_B_lt
    rw [Set.not_subset] at h_not_sub
    obtain ⟨b, hbJ, hbB⟩ := h_not_sub
    apply hE_avoid a b ha_pos.ne'
    rintro _ ⟨x, hxA, rfl⟩
    have hxS : x ∈ S := h.mem_toFinset.mpr hxA
    have hmem_ball : a * x + b ∈ closedBall x₀ r := by
      rw [Metric.mem_closedBall, Real.dist_eq] at hbJ ⊢
      have hax : |a * x| ≤ r / 2 := by
        rw [abs_mul, abs_of_pos ha_pos]
        have hle := hx_le_R x hxS
        have : a * |x| ≤ a * R := mul_le_mul_of_nonneg_left hle ha_pos.le
        have haR : a * R = r / 2 := by
          dsimp [a]
          field_simp [hR_pos.ne']
        linarith
      have htri : |a * x + b - x₀| ≤ |a * x| + |b - x₀| := by
        have : a * x + b - x₀ = a * x + (b - x₀) := by ring
        rw [this]
        exact abs_add_le _ _
      linarith
    by_contra hnotE
    apply hbB
    exact Set.mem_iUnion₂.mpr ⟨x, hxS, ⟨hmem_ball, hnotE⟩⟩

end Erdos120
