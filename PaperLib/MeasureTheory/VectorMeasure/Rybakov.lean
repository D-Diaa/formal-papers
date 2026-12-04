/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.VectorMeasure.ControlMeasure

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Rybakov's Theorem for Vector Measures

This module proves Rybakov's theorem
(`PaperLib.MeasureTheory.VectorMeasure.exists_rybakov_strongDual`): for every countably additive
vector measure $\mu : \Sigma \to E$ on an arbitrary measurable space $(X, \Sigma)$ taking values
in a real normed space $E$ (without assuming completeness or separability of $E$ or finite total
variation of $\mu$), there exists a single continuous linear functional $\ell \in E^*$ with
$\lVert \ell \rVert \le 1$ whose scalar variation $|\ell \circ \mu|$ is a control measure for
$\mu$.

Starting from a Bartle–Dunford–Schwartz sequence $(\psi_m)_{m \in \mathbb{N}}$ in $E^*$ and its
control measure $\nu = \sum_{m=0}^\infty 2^{-(m+1)} |\psi_m \circ \mu|$, the proof represents each
scalar variation $|\varphi \circ \mu| = f_\varphi\,d\nu$ by its Radon–Nikodym density, uses an
uncountable pairwise $\nu$-almost-disjoint perturbation argument on $(0, \delta)$ to merge
positivity carriers up to $\nu$-null sets, and sums a rapidly decaying series in the complete dual
space $E^*$ whose tails cannot cancel the positivity carriers on high-density good sets. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.MeasureTheory.VectorMeasure.rybakovFunctional`: canonical unit-ball continuous linear
  functional $\ell_\mu \in E^*$ whose scalar variation $|\ell_\mu \circ \mu|$ is a control
  measure for $\mu$.

## Main results

- `PaperLib.MeasureTheory.VectorMeasure.exists_rybakov_strongDual`,
  `PaperLib.MeasureTheory.VectorMeasure.exists_strongDual_variation_eq_zero_iff`: Rybakov's
  control-measure theorem and its three-way nullity characterization.
- `PaperLib.MeasureTheory.VectorMeasure.norm_rybakovFunctional_le_one`,
  `PaperLib.MeasureTheory.VectorMeasure.isControlMeasure_variation_rybakovFunctional`,
  `PaperLib.MeasureTheory.VectorMeasure.variation_rybakovFunctional_le_semivariation`,
  `PaperLib.MeasureTheory.VectorMeasure.variation_rybakovFunctional_eq_zero_iff_semivariation`:
  control, semivariation domination, and null-set properties of `rybakovFunctional`.
- `PaperLib.MeasureTheory.VectorMeasure.mapRange_rybakovFunctional_eq_zero_iff`,
  `PaperLib.MeasureTheory.VectorMeasure.rybakovFunctional_ne_zero`,
  `PaperLib.MeasureTheory.VectorMeasure.exists_rybakovFunctional_ne_zero`: faithfulness and
  non-vacuity of `rybakovFunctional`.

## References

* V. I. Rybakov, *Theorem of Bartle, Dunford, and Schwartz concerning vector measures*, Math. Notes
  Acad. Sci. USSR **7** (1970), 147–151, `doi:10.1007/BF01093500`.
* R. G. Bartle, N. Dunford, and J. Schwartz, *Weak compactness and vector measures*, Canad. J. Math.
  **7** (1955), 289–305, `doi:10.4153/CJM-1955-032-1`.
* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys and Monographs **15**,
  Amer. Math. Soc., 1977, `doi:10.1090/surv/015`.
* V. I. Bogachev, *Measure Theory*, Vol. I–II, Springer-Verlag, Berlin, 2007,
  `doi:10.1007/978-3-540-34514-5`, ISBN `978-3-540-34513-8`.

## Tags

vector measure, control measure, Rybakov theorem, scalar variation, Radon-Nikodym derivative
-/

public section

open MeasureTheory MeasureTheory.VectorMeasure Set Filter
open scoped ENNReal NNReal Topology Function

namespace PaperLib.MeasureTheory.VectorMeasure

/-! ### Rybakov's Theorem -/

section Rybakov

variable {X E : Type*} {mX : MeasurableSpace X} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def scalarVariation (μ : VectorMeasure X E) (φ : StrongDual ℝ E) :
    Measure X :=
  (μ.mapRange (φ : E →+ ℝ) φ.continuous).variation

private instance isFiniteMeasure_scalarVariation (μ : VectorMeasure X E) (φ : StrongDual ℝ E) :
    IsFiniteMeasure (scalarVariation μ φ) := by
  rw [scalarVariation, ← SignedMeasure.totalVariation_eq_variation]
  infer_instance

private noncomputable def rybakovDensity (μ : VectorMeasure X E) (ν : Measure X)
    (φ : StrongDual ℝ E) : X → ℝ≥0∞ :=
  (scalarVariation μ φ).rnDeriv ν

private def rybakovCarrier (μ : VectorMeasure X E) (ν : Measure X)
    (φ : StrongDual ℝ E) : Set X :=
  {x : X | 0 < rybakovDensity μ ν φ x}

private lemma measurable_rybakovDensity (μ : VectorMeasure X E) (ν : Measure X)
    (φ : StrongDual ℝ E) : Measurable (rybakovDensity μ ν φ) :=
  Measure.measurable_rnDeriv _ _

private lemma measurableSet_rybakovCarrier (μ : VectorMeasure X E) (ν : Measure X)
    (φ : StrongDual ℝ E) : MeasurableSet (rybakovCarrier μ ν φ) :=
  measurableSet_lt measurable_const (measurable_rybakovDensity μ ν φ)

private lemma scalarVariation_eq_setLIntegral {μ : VectorMeasure X E} {ν : Measure X}
    [IsFiniteMeasure ν] (φ : StrongDual ℝ E) (h_ac : scalarVariation μ φ ≪ ν)
    {A : Set X} (hA : MeasurableSet A) :
    scalarVariation μ φ A = ∫⁻ x in A, rybakovDensity μ ν φ x ∂ν := by
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq (scalarVariation μ φ) ν h_ac]
  rw [withDensity_apply _ hA]
  rfl

private lemma scalarVariation_eq_zero_iff_carrier {μ : VectorMeasure X E} {ν : Measure X}
    [IsFiniteMeasure ν] (φ : StrongDual ℝ E) (h_ac : scalarVariation μ φ ≪ ν)
    {A : Set X} (hA : MeasurableSet A) :
    scalarVariation μ φ A = 0 ↔ ν (A ∩ rybakovCarrier μ ν φ) = 0 := by
  rw [scalarVariation_eq_setLIntegral φ h_ac hA,
    lintegral_eq_zero_iff (measurable_rybakovDensity μ ν φ)]
  change (∀ᵐ x ∂ν.restrict A, rybakovDensity μ ν φ x = 0) ↔ ν (A ∩ rybakovCarrier μ ν φ) = 0
  rw [ae_iff, Measure.restrict_apply' hA]
  have hset : {x : X | ¬rybakovDensity μ ν φ x = 0} ∩ A = A ∩ rybakovCarrier μ ν φ := by
    ext x; simp [rybakovCarrier, pos_iff_ne_zero, and_comm]
  rw [hset]

private lemma scalarVariation_eq_zero_of_disjoint_carrier {μ : VectorMeasure X E} {ν : Measure X}
    [IsFiniteMeasure ν] (φ : StrongDual ℝ E) (h_ac : scalarVariation μ φ ≪ ν)
    {B : Set X} (hB : MeasurableSet B) (hdisj : Disjoint B (rybakovCarrier μ ν φ)) :
    scalarVariation μ φ B = 0 := by
  rw [scalarVariation_eq_zero_iff_carrier φ h_ac hB, hdisj.inter_eq, measure_empty]

private lemma exists_rybakov_perturbation {μ : VectorMeasure X E} {ν : Measure X}
    [IsFiniteMeasure ν] (h_ac : ∀ φ : StrongDual ℝ E, scalarVariation μ φ ≪ ν)
    (φ₁ φ₂ : StrongDual ℝ E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c ∈ Ioo 0 δ, ν ((rybakovCarrier μ ν φ₁ ∪ rybakovCarrier μ ν φ₂) \
      rybakovCarrier μ ν (φ₁ + c • φ₂)) = 0 := by
  let N : ℝ → Set X := fun c ↦ rybakovCarrier μ ν φ₁ \ rybakovCarrier μ ν (φ₁ + c • φ₂)
  let M : ℝ → Set X := fun c ↦ rybakovCarrier μ ν φ₂ \ rybakovCarrier μ ν (φ₁ + c • φ₂)
  have hN_meas : ∀ c, MeasurableSet (N c) :=
    fun c ↦ (measurableSet_rybakovCarrier μ ν φ₁).diff (measurableSet_rybakovCarrier μ ν _)
  have hM_meas : ∀ c, MeasurableSet (M c) :=
    fun c ↦ (measurableSet_rybakovCarrier μ ν φ₂).diff (measurableSet_rybakovCarrier μ ν _)
  have h_lin_zero : ∀ {c₁ c₂ : ℝ}, c₁ ≠ c₂ → ∀ {t : Set X}, MeasurableSet t →
      t ⊆ (rybakovCarrier μ ν (φ₁ + c₁ • φ₂))ᶜ → t ⊆ (rybakovCarrier μ ν (φ₁ + c₂ • φ₂))ᶜ →
      φ₁ (μ t) = 0 ∧ φ₂ (μ t) = 0 := by
    intro c₁ c₂ hc t ht ht₁ ht₂
    have hz : ∀ c : ℝ, t ⊆ (rybakovCarrier μ ν (φ₁ + c • φ₂))ᶜ → φ₁ (μ t) + c * φ₂ (μ t) = 0 := by
      intro c htc
      have h0 : scalarVariation μ (φ₁ + c • φ₂) t = 0 :=
        scalarVariation_eq_zero_of_disjoint_carrier _ (h_ac _) ht
          (Set.disjoint_right.mpr fun _ hx hxt ↦ htc hxt hx)
      simpa [mapRange_apply, AddMonoidHom.coe_ofClass, add_apply, smul_apply, smul_eq_mul] using
        (variation_apply_eq_zero ht).mp h0 t Subset.rfl ht
    have hz₁ := hz c₁ ht₁
    have hz₂ := hz c₂ ht₂
    have hφ₂ : φ₂ (μ t) = 0 :=
      (mul_eq_zero.mp (show (c₁ - c₂) * φ₂ (μ t) = 0 by linarith)).resolve_left (sub_ne_zero.mpr hc)
    exact ⟨by simpa [hφ₂] using hz₁, hφ₂⟩
  have h_pair : ∀ (φ : StrongDual ℝ E) (S : ℝ → Set X),
      (∀ c, MeasurableSet (S c)) →
      (∀ c, S c ⊆ rybakovCarrier μ ν φ) →
      (∀ {c₁ c₂ : ℝ}, c₁ ≠ c₂ → ∀ {t : Set X}, MeasurableSet t → t ⊆ S c₁ ∩ S c₂ →
        φ (μ t) = 0) →
      Pairwise (AEDisjoint ν on fun i : Ioo (0 : ℝ) δ ↦ S i.1) := by
    intro φ S hS_meas hS_sub hS_zero i j hij
    change ν (S i.1 ∩ S j.1) = 0
    have hB : MeasurableSet (S i.1 ∩ S j.1) := (hS_meas i.1).inter (hS_meas j.1)
    have hνφ : scalarVariation μ φ (S i.1 ∩ S j.1) = 0 :=
      (variation_apply_eq_zero hB).mpr fun t hts ht ↦ by
        simp [mapRange_apply, AddMonoidHom.coe_ofClass,
          hS_zero (Subtype.coe_ne_coe.mpr hij) ht hts]
    rwa [scalarVariation_eq_zero_iff_carrier φ (h_ac φ) hB,
      inter_eq_left.mpr (inter_subset_left.trans (hS_sub i.1))] at hνφ
  have hN_disj : Pairwise (AEDisjoint ν on fun i : Ioo (0 : ℝ) δ ↦ N i.1) :=
    h_pair φ₁ N hN_meas (fun _ ↦ sdiff_subset) fun hc _ ht hts ↦
      (h_lin_zero hc ht (fun _ hx ↦ (hts hx).1.2) (fun _ hx ↦ (hts hx).2.2)).1
  have hM_disj : Pairwise (AEDisjoint ν on fun i : Ioo (0 : ℝ) δ ↦ M i.1) :=
    h_pair φ₂ M hM_meas (fun _ ↦ sdiff_subset) fun hc _ ht hts ↦
      (h_lin_zero hc ht (fun _ hx ↦ (hts hx).1.2) (fun _ hx ↦ (hts hx).2.2)).2
  have hN_cnt : Set.Countable {i : Ioo (0 : ℝ) δ | 0 < ν (N i.1)} :=
    Measure.countable_meas_pos_of_disjoint_iUnion₀
      (fun i ↦ (hN_meas i.1).nullMeasurableSet) hN_disj
  have hM_cnt : Set.Countable {i : Ioo (0 : ℝ) δ | 0 < ν (M i.1)} :=
    Measure.countable_meas_pos_of_disjoint_iUnion₀
      (fun i ↦ (hM_meas i.1).nullMeasurableSet) hM_disj
  let Bad : Set ℝ := Subtype.val '' ({i : Ioo (0 : ℝ) δ | 0 < ν (N i.1)} ∪
    {i : Ioo (0 : ℝ) δ | 0 < ν (M i.1)})
  have hBad_cnt : Bad.Countable := (hN_cnt.union hM_cnt).image Subtype.val
  have h_diff_ne : (Ioo (0 : ℝ) δ \ Bad).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hsub : Ioo (0 : ℝ) δ ⊆ Bad := fun x hx ↦ by
      by_contra hxb; exact eq_empty_iff_forall_notMem.mp hemp x ⟨hx, hxb⟩
    exact (not_le.mpr hδ) (Cardinal.Real.Ioo_countable_iff.mp (hBad_cnt.mono hsub))
  rcases h_diff_ne with ⟨c, hc_mem, hc_not_bad⟩
  have hNc0 : ν (N c) = 0 := by
    by_contra hne; exact hc_not_bad ⟨⟨c, hc_mem⟩, Or.inl (pos_iff_ne_zero.mpr hne), rfl⟩
  have hMc0 : ν (M c) = 0 := by
    by_contra hne; exact hc_not_bad ⟨⟨c, hc_mem⟩, Or.inr (pos_iff_ne_zero.mpr hne), rfl⟩
  exact ⟨c, hc_mem, union_sdiff_distrib ▸ measure_union_null hNc0 hMc0⟩

private lemma exists_rybakov_high_density_bound {μ : VectorMeasure X E} {ν : Measure X}
    [IsFiniteMeasure ν] (h_ac : ∀ φ : StrongDual ℝ E, scalarVariation μ φ ≪ ν)
    (ψ : ℕ → StrongDual ℝ E) :
    ∃ M : ℕ → ℝ≥0, (∀ m, 1 ≤ M m) ∧ ∀ m,
      ν {x : X | (M m : ℝ≥0∞) < rybakovDensity μ ν (ψ m) x} < (2⁻¹ : ℝ≥0∞) ^ (m + 3) := by
  let M : ℕ → ℝ≥0 := fun m ↦ max 1 (((scalarVariation μ (ψ m) univ).toNNReal + 1) * 2 ^ (m + 3))
  have hM_one : ∀ m, 1 ≤ M m := fun _ ↦ le_max_left _ _
  refine ⟨M, hM_one, fun m ↦ ?_⟩
  let Hm : Set X := {x : X | (M m : ℝ≥0∞) < rybakovDensity μ ν (ψ m) x}
  have hHm_meas : MeasurableSet Hm :=
    measurableSet_lt measurable_const (measurable_rybakovDensity μ ν (ψ m))
  have h_markov : (M m : ℝ≥0∞) * ν Hm ≤ scalarVariation μ (ψ m) univ :=
    (setLIntegral_const Hm _).symm.trans_le <|
      (setLIntegral_mono (measurable_rybakovDensity μ ν (ψ m)) fun _ hx ↦ le_of_lt hx).trans <|
        (scalarVariation_eq_setLIntegral (ψ m) (h_ac (ψ m)) hHm_meas).symm.trans_le
          (measure_mono (subset_univ _))
  have h_lt : scalarVariation μ (ψ m) univ < (M m : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (m + 3) := by
    have h_coe : scalarVariation μ (ψ m) univ <
        ((scalarVariation μ (ψ m) univ).toNNReal + 1 : ℝ≥0) := by
      rw [← ENNReal.coe_toNNReal (measure_ne_top _ _), ENNReal.coe_lt_coe]
      exact lt_add_one _
    calc scalarVariation μ (ψ m) univ
      _ < (((scalarVariation μ (ψ m) univ).toNNReal + 1 : ℝ≥0) : ℝ≥0∞) *
            ((2 : ℝ≥0∞) ^ (m + 3) * (2⁻¹ : ℝ≥0∞) ^ (m + 3)) := by
        rw [← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow, mul_one]
        exact h_coe
      _ = ((((scalarVariation μ (ψ m) univ).toNNReal + 1) * 2 ^ (m + 3) : ℝ≥0) : ℝ≥0∞) *
            (2⁻¹ : ℝ≥0∞) ^ (m + 3) := by push_cast; ring
      _ ≤ (M m : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (m + 3) :=
        mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_right _ _)) _
  have hm0 : (M m : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (zero_lt_one.trans_le (hM_one m)).ne'
  exact (ENNReal.mul_lt_mul_iff_right hm0 ENNReal.coe_ne_top).mp (h_markov.trans_lt h_lt)

private lemma exists_rybakov_good_level (μ : VectorMeasure X E) (ν : Measure X)
    [IsFiniteMeasure ν] (φ : StrongDual ℝ E) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ p : ℕ, 1 ≤ p ∧
      ν (rybakovCarrier μ ν φ \ {x : X | (p : ℝ≥0∞)⁻¹ ≤ rybakovDensity μ ν φ x}) < η := by
  let D : ℕ → Set X := fun k ↦
    rybakovCarrier μ ν φ \ {x : X | ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ rybakovDensity μ ν φ x}
  have hD_meas : ∀ k, MeasurableSet (D k) := fun k ↦ (measurableSet_rybakovCarrier μ ν φ).diff
    (measurableSet_le measurable_const (measurable_rybakovDensity μ ν φ))
  have hD_anti : Antitone D := fun i j hij x hx ↦ ⟨hx.1, fun hge ↦ hx.2 <|
    show ((j + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ rybakovDensity μ ν φ x from
      (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.add_le_add_right hij 1)).trans hge⟩
  have hD_empty : (⋂ k : ℕ, D k) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    let m₀ : ℝ≥0∞ := min 1 (rybakovDensity μ ν φ x)
    have hm₀_top : m₀ ≠ ∞ := ((min_le_left 1 _).trans_lt ENNReal.one_lt_top).ne
    have hx_pos : 0 < rybakovDensity μ ν φ x := (mem_iInter.mp hx 0).1
    let r : ℝ := m₀.toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos (lt_min zero_lt_one hx_pos).ne' hm₀_top
    have hr_le : ENNReal.ofReal r ≤ rybakovDensity μ ν φ x :=
      (ENNReal.ofReal_toReal hm₀_top).trans_le (min_le_right 1 _)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr_pos
    have h_eq : ENNReal.ofReal (1 / (k + 1 : ℝ)) = ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, one_div,
        ← Nat.cast_one, ← Nat.cast_add, ENNReal.ofReal_natCast]
    exact (mem_iInter.mp hx k).2 <|
      show ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ rybakovDensity μ ν φ x from
        (h_eq ▸ ENNReal.ofReal_le_ofReal hk.le).trans hr_le
  have h_lim : Tendsto (fun k : ℕ ↦ ν (D k)) atTop (𝓝 0) := by
    simpa [Function.comp_def, hD_empty] using tendsto_measure_iInter_atTop
      (fun k ↦ (hD_meas k).nullMeasurableSet) hD_anti ⟨0, measure_ne_top ν (D 0)⟩
  rcases ((tendsto_order.mp h_lim).2 η hη).exists with ⟨k, hk⟩
  exact ⟨k + 1, Nat.succ_pos k, hk⟩

private lemma exists_rybakov_series_data {μ : VectorMeasure X E} {ν : Measure X}
    [IsFiniteMeasure ν] (h_ac : ∀ φ : StrongDual ℝ E, scalarVariation μ φ ≪ ν)
    (ψ : ℕ → StrongDual ℝ E) (M : ℕ → ℝ≥0) (hM_one : ∀ m, 1 ≤ M m) :
    ∃ (c : ℕ → ℝ) (p : ℕ → ℕ) (L_seq : ℕ → StrongDual ℝ E),
      (∀ k, 0 < c k) ∧ (∀ k, c k ≤ (2⁻¹ : ℝ) ^ (k + 2)) ∧ (∀ n, 1 ≤ p n) ∧
      (∀ {n m : ℕ}, n ≤ m → ENNReal.ofReal (c (m + 1)) * (M (m + 1) : ℝ≥0∞) ≤
        (4 * (p n : ℝ≥0∞))⁻¹ * (2⁻¹ : ℝ≥0∞) ^ (m + 2)) ∧
      (∀ n, L_seq n = ∑ k ∈ Finset.range (n + 1), c k • ψ k) ∧
      (∀ n, ν (rybakovCarrier μ ν (L_seq n) \
        {x : X | (p n : ℝ≥0∞)⁻¹ ≤ rybakovDensity μ ν (L_seq n) x}) < (2⁻¹ : ℝ≥0∞) ^ (n + 2)) ∧
      (∀ n, ∀ m ≤ n, ν (rybakovCarrier μ ν (ψ m) \ rybakovCarrier μ ν (L_seq n)) = 0) := by
  classical
  have hM_pos : ∀ m, 0 < (M m : ℝ) := fun m ↦ by exact_mod_cast zero_lt_one.trans_le (hM_one m)
  choose p_ch hp_one hp_good using
    fun (φ : StrongDual ℝ E) (n : ℕ) ↦
      exists_rybakov_good_level μ ν φ (ENNReal.pow_pos (a := (2⁻¹ : ℝ≥0∞)) (by norm_num) (n + 2))
  choose c_ch hc_mem hc_null using
    fun (φ₁ φ₂ : StrongDual ℝ E) (δ : ℝ) (hδ : 0 < δ) ↦ exists_rybakov_perturbation h_ac φ₁ φ₂ hδ
  let δ_step : ℕ → ℕ → ℝ := fun n p ↦
    min ((2⁻¹ : ℝ) ^ (n + 3)) (1 / (4 * max 1 (p : ℝ) * (M (n + 1) : ℝ) * 2 ^ (n + 2)))
  have hδ_pos : ∀ n p, 0 < δ_step n p := fun n p ↦ lt_min (by positivity) <| by
    have hM1 : 0 < (M (n + 1) : ℝ) := hM_pos (n + 1)
    positivity
  let L0 : StrongDual ℝ E := (1 / 4 : ℝ) • ψ 0
  let stepFn : ℕ → StrongDual ℝ E × ℕ → StrongDual ℝ E × ℕ := fun n st ↦
    let L_next := st.1 + c_ch st.1 (ψ (n + 1)) (δ_step n st.2) (hδ_pos n st.2) • ψ (n + 1)
    (L_next, max st.2 (p_ch L_next (n + 1)))
  let st : ℕ → StrongDual ℝ E × ℕ := Nat.rec (L0, p_ch L0 0) stepFn
  let L_seq : ℕ → StrongDual ℝ E := fun n ↦ (st n).1
  let p_seq : ℕ → ℕ := fun n ↦ (st n).2
  let c_seq : ℕ → ℝ := fun k ↦ match k with
    | 0 => 1 / 4
    | n + 1 => c_ch (L_seq n) (ψ (n + 1)) (δ_step n (p_seq n)) (hδ_pos n (p_seq n))
  have hp_ge_one : ∀ n, 1 ≤ p_seq n := fun n ↦ by
    induction n with
    | zero => exact hp_one L0 0
    | succ _ ih => exact ih.trans (le_max_left _ _)
  have hp_mono : Monotone p_seq := monotone_nat_of_le_succ fun _ ↦ le_max_left _ _
  have hp_ge_ch : ∀ n, p_ch (L_seq n) n ≤ p_seq n := fun n ↦ by
    cases n with | zero => exact le_rfl | succ _ => exact le_max_right _ _
  have hc_pos : ∀ k, 0 < c_seq k := fun k ↦ by
    cases k with
    | zero => norm_num [c_seq]
    | succ n => exact (hc_mem (L_seq n) (ψ (n + 1)) _ (hδ_pos n (p_seq n))).1
  refine ⟨c_seq, p_seq, L_seq, hc_pos, ?_, hp_ge_one, ?_, ?_, ?_, ?_⟩
  · intro k; cases k with
    | zero => norm_num [c_seq]
    | succ n =>
      exact ((hc_mem (L_seq n) (ψ (n + 1)) _ (hδ_pos n (p_seq n))).2.trans_le (min_le_left _ _)).le
  · intro n m hnm
    have hlt : c_seq (m + 1) < 1 / (4 * max 1 (p_seq m : ℝ) * (M (m + 1) : ℝ) * 2 ^ (m + 2)) :=
      (hc_mem (L_seq m) (ψ (m + 1)) _ (hδ_pos m (p_seq m))).2.trans_le (min_le_right _ _)
    rw [max_eq_right (by exact_mod_cast hp_ge_one m : (1 : ℝ) ≤ p_seq m)] at hlt
    have hM0 : 0 < (M (m + 1) : ℝ) := hM_pos (m + 1)
    have hpn_pos : (0 : ℝ) < 4 * (p_seq n : ℝ) * 2 ^ (m + 2) := by
      have := hp_ge_one n; positivity
    have hmul : c_seq (m + 1) * (M (m + 1) : ℝ) ≤ (4 * (p_seq n : ℝ))⁻¹ * (2⁻¹ : ℝ) ^ (m + 2) := by
      calc c_seq (m + 1) * (M (m + 1) : ℝ)
        _ ≤ 1 / (4 * (p_seq m : ℝ) * 2 ^ (m + 2)) :=
          (mul_le_mul_of_nonneg_right hlt.le hM0.le).trans_eq (by field_simp [hM0.ne'])
        _ ≤ 1 / (4 * (p_seq n : ℝ) * 2 ^ (m + 2)) :=
          one_div_le_one_div_of_le hpn_pos (by gcongr; exact_mod_cast hp_mono hnm)
        _ = (4 * (p_seq n : ℝ))⁻¹ * (2⁻¹ : ℝ) ^ (m + 2) := by
          rw [one_div, mul_inv_rev, mul_comm, inv_pow]
    have hc_nn : 0 ≤ c_seq (m + 1) := (hc_pos (m + 1)).le
    have h_lhs : ENNReal.ofReal (c_seq (m + 1) * (M (m + 1) : ℝ)) =
        ENNReal.ofReal (c_seq (m + 1)) * (M (m + 1) : ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul hc_nn, ENNReal.ofReal_coe_nnreal]
    have h_rhs : ENNReal.ofReal ((4 * (p_seq n : ℝ))⁻¹ * (2⁻¹ : ℝ) ^ (m + 2)) =
        (4 * (p_seq n : ℝ≥0∞))⁻¹ * (2⁻¹ : ℝ≥0∞) ^ (m + 2) := by
      have h4p : 0 < 4 * (p_seq n : ℝ) := by have := hp_ge_one n; positivity
      rw [ENNReal.ofReal_mul (by positivity), ← one_div, ENNReal.ofReal_div_of_pos h4p,
        ENNReal.ofReal_one, one_div, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ← one_div (2 : ℝ),
        ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
    exact h_lhs ▸ h_rhs ▸ ENNReal.ofReal_le_ofReal hmul
  · intro n; induction n with
    | zero => simp [L_seq, st, L0, c_seq]
    | succ n ih => rw [Finset.sum_range_succ, ← ih]
  · intro n
    have hsub : rybakovCarrier μ ν (L_seq n) \
        {x : X | (p_seq n : ℝ≥0∞)⁻¹ ≤ rybakovDensity μ ν (L_seq n) x} ⊆
        rybakovCarrier μ ν (L_seq n) \
          {x : X | (p_ch (L_seq n) n : ℝ≥0∞)⁻¹ ≤ rybakovDensity μ ν (L_seq n) x} :=
      fun x hx ↦ ⟨hx.1, fun hge ↦ hx.2 <|
        show (p_seq n : ℝ≥0∞)⁻¹ ≤ rybakovDensity μ ν (L_seq n) x from
          (ENNReal.inv_le_inv.mpr (by exact_mod_cast hp_ge_ch n)).trans hge⟩
    exact (measure_mono hsub).trans_lt (hp_good (L_seq n) n)
  · intro n; induction n with
    | zero =>
      intro m hm
      rcases Nat.eq_zero_of_le_zero hm with rfl
      let B : Set X := rybakovCarrier μ ν (ψ 0) \ rybakovCarrier μ ν L0
      have hB : MeasurableSet B :=
        (measurableSet_rybakovCarrier μ ν (ψ 0)).diff (measurableSet_rybakovCarrier μ ν L0)
      have hL0_zero : scalarVariation μ L0 B = 0 :=
        scalarVariation_eq_zero_of_disjoint_carrier L0 (h_ac L0) hB
          (Set.disjoint_left.mpr fun _ hx ↦ hx.2)
      have hψ0_zero : scalarVariation μ (ψ 0) B = 0 :=
        (variation_apply_eq_zero hB).mpr fun t hts ht ↦ by
          have h1 : (1 / 4 : ℝ) * (ψ 0) (μ t) = 0 := by
            simpa [L0, mapRange_apply, AddMonoidHom.coe_ofClass, smul_apply, smul_eq_mul] using
              (variation_apply_eq_zero hB).mp hL0_zero t hts ht
          simp [(mul_eq_zero.mp h1).resolve_left (by norm_num)]
      rwa [scalarVariation_eq_zero_iff_carrier (ψ 0) (h_ac (ψ 0)) hB,
        inter_eq_left.mpr sdiff_subset] at hψ0_zero
    | succ n ih =>
      intro m hm
      have hstep : ν ((rybakovCarrier μ ν (L_seq n) ∪ rybakovCarrier μ ν (ψ (n + 1))) \
          rybakovCarrier μ ν (L_seq (n + 1))) = 0 :=
        hc_null (L_seq n) (ψ (n + 1)) _ (hδ_pos n (p_seq n))
      rcases Nat.of_le_succ hm with hmn | rfl
      · have hsub : rybakovCarrier μ ν (ψ m) \ rybakovCarrier μ ν (L_seq (n + 1)) ⊆
            (rybakovCarrier μ ν (ψ m) \ rybakovCarrier μ ν (L_seq n)) ∪
              ((rybakovCarrier μ ν (L_seq n) ∪ rybakovCarrier μ ν (ψ (n + 1))) \
                rybakovCarrier μ ν (L_seq (n + 1))) := fun x hx ↦
          if hxL : x ∈ rybakovCarrier μ ν (L_seq n) then Or.inr ⟨Or.inl hxL, hx.2⟩
          else Or.inl ⟨hx.1, hxL⟩
        exact measure_mono_null hsub (measure_union_null (ih m hmn) hstep)
      · exact measure_mono_null (sdiff_le_sdiff_right subset_union_right) hstep

private lemma rybakov_tail_variation_le (μ : VectorMeasure X E) (ψ : ℕ → StrongDual ℝ E)
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) (h_sum : Summable (fun k ↦ c k • ψ k))
    (n : ℕ) {B : Set X} (hB : MeasurableSet B) :
    scalarVariation μ ((∑' k, c k • ψ k) - ∑ k ∈ Finset.range (n + 1), c k • ψ k) B ≤
      ∑' j : ℕ, ENNReal.ofReal (c (n + 1 + j)) * scalarVariation μ (ψ (n + 1 + j)) B := by
  let Tn : StrongDual ℝ E := (∑' k, c k • ψ k) - ∑ k ∈ Finset.range (n + 1), c k • ψ k
  have hTn_eq : Tn = ∑' j : ℕ, c (n + 1 + j) • ψ (n + 1 + j) := by
    have hsplit := h_sum.sum_add_tsum_nat_add (n + 1)
    have htail : Tn = ∑' j : ℕ, c (j + (n + 1)) • ψ (j + (n + 1)) := by
      dsimp [Tn]; rw [← hsplit, add_sub_cancel_left]
    rw [htail]; congr 1 with j; rw [add_comm]
  let m_meas : Measure X := Measure.sum (fun j : ℕ ↦
    ENNReal.ofReal (c (n + 1 + j)) • scalarVariation μ (ψ (n + 1 + j)))
  suffices scalarVariation μ Tn ≤ m_meas by
    simpa [m_meas, Measure.sum_apply _ hB, smul_apply] using this B
  refine variation_le_of_forall_eNorm_le fun E0 hE0 ↦ ?_
  rw [Measure.sum_apply _ hE0]
  have h_shift : Summable (fun j : ℕ ↦ c (n + 1 + j) • ψ (n + 1 + j)) := by
    simpa [add_comm] using (summable_nat_add_iff (n + 1)).mpr h_sum
  let evalMap : StrongDual ℝ E →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (μ E0)
  have h_eval : HasSum (fun j : ℕ ↦ c (n + 1 + j) * (ψ (n + 1 + j) (μ E0))) (Tn (μ E0)) := by
    simpa [evalMap] using (hTn_eq ▸ h_shift.hasSum.mapL evalMap)
  have h_tsum_eq : Tn (μ E0) = ∑' j : ℕ, c (n + 1 + j) * (ψ (n + 1 + j) (μ E0)) :=
    h_eval.tsum_eq.symm
  calc ‖(μ.mapRange (Tn : E →+ ℝ) Tn.continuous) E0‖ₑ
    _ = ‖∑' j : ℕ, c (n + 1 + j) * (ψ (n + 1 + j) (μ E0))‖ₑ := by rw [← h_tsum_eq]; rfl
    _ ≤ ∑' j : ℕ, ‖c (n + 1 + j) * (ψ (n + 1 + j) (μ E0))‖ₑ := eNorm_tsum_le_tsum_eNorm
    _ ≤ ∑' j : ℕ, (ENNReal.ofReal (c (n + 1 + j)) • scalarVariation μ (ψ (n + 1 + j))) E0 :=
      tsum_le_tsum fun j ↦ by
        rw [eNorm_mul, Real.eNorm_of_nonneg (hc_pos _).le, smul_apply, smul_eq_mul]
        exact mul_le_mul_right (eNorm_measure_le_variation
          (μ.mapRange (ψ (n + 1 + j) : E →+ ℝ) (ψ (n + 1 + j)).continuous) E0) _

private lemma tsum_two_inv_pow_succ : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) = 1 := by
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel (by simp) (by simp)]

private lemma rybakov_good_tail_null {μ : VectorMeasure X E} {ν : Measure X}
    [IsFiniteMeasure ν] (h_ac : ∀ φ : StrongDual ℝ E, scalarVariation μ φ ≪ ν)
    (ψ : ℕ → StrongDual ℝ E) (M : ℕ → ℝ≥0) {c_seq : ℕ → ℝ} {p_seq : ℕ → ℕ}
    {L_seq : ℕ → StrongDual ℝ E} (hc_pos : ∀ k, 0 < c_seq k) (hp_one : ∀ n, 1 ≤ p_seq n)
    (hc_tail : ∀ {n m : ℕ}, n ≤ m → ENNReal.ofReal (c_seq (m + 1)) * (M (m + 1) : ℝ≥0∞) ≤
      (4 * (p_seq n : ℝ≥0∞))⁻¹ * (2⁻¹ : ℝ≥0∞) ^ (m + 2))
    (hL_sum : ∀ n, L_seq n = ∑ k ∈ Finset.range (n + 1), c_seq k • ψ k)
    (h_summable : Summable (fun k : ℕ ↦ c_seq k • ψ k)) (n : ℕ) :
    ν (({x ∈ rybakovCarrier μ ν (L_seq n) |
        (p_seq n : ℝ≥0∞)⁻¹ ≤ rybakovDensity μ ν (L_seq n) x} \
      ⋃ j : ℕ, {x : X | (M (n + 1 + j) : ℝ≥0∞) < rybakovDensity μ ν (ψ (n + 1 + j)) x}) \
        rybakovCarrier μ ν (∑' k : ℕ, c_seq k • ψ k)) = 0 := by
  let L : StrongDual ℝ E := ∑' k : ℕ, c_seq k • ψ k
  let H_set : ℕ → Set X := fun m ↦ {x : X | (M m : ℝ≥0∞) < rybakovDensity μ ν (ψ m) x}
  have hH_meas : ∀ m, MeasurableSet (H_set m) :=
    fun m ↦ measurableSet_lt measurable_const (measurable_rybakovDensity μ ν (ψ m))
  let Gn := {x ∈ rybakovCarrier μ ν (L_seq n) |
    (p_seq n : ℝ≥0∞)⁻¹ ≤ rybakovDensity μ ν (L_seq n) x}
  let B : Set X := (Gn \ ⋃ j : ℕ, H_set (n + 1 + j)) \ rybakovCarrier μ ν L
  have hB_meas : MeasurableSet B :=
    (((measurableSet_rybakovCarrier μ ν (L_seq n)).inter
      (measurableSet_le measurable_const (measurable_rybakovDensity μ ν (L_seq n)))).diff
        (.iUnion fun j ↦ hH_meas (n + 1 + j))).diff (measurableSet_rybakovCarrier μ ν L)
  let Tn : StrongDual ℝ E := L - L_seq n
  have hTn_var_le : scalarVariation μ Tn B ≤
      ∑' j : ℕ, ENNReal.ofReal (c_seq (n + 1 + j)) * scalarVariation μ (ψ (n + 1 + j)) B := by
    simpa [Tn, hL_sum n] using rybakov_tail_variation_le μ ψ hc_pos h_summable n hB_meas
  have hL_zero_B : scalarVariation μ L B = 0 :=
    scalarVariation_eq_zero_of_disjoint_carrier L (h_ac L) hB_meas
      (Set.disjoint_left.mpr fun _ hx ↦ hx.2)
  have hLn_lower : (p_seq n : ℝ≥0∞)⁻¹ * ν B ≤ scalarVariation μ (L_seq n) B :=
    (setLIntegral_const B _).symm.trans_le <|
      (setLIntegral_mono (measurable_rybakovDensity μ ν (L_seq n)) fun _ hx ↦
        (hx.1.1).2).trans_eq
        (scalarVariation_eq_setLIntegral (L_seq n) (h_ac (L_seq n)) hB_meas).symm
  have hLn_le_Tn : scalarVariation μ (L_seq n) B ≤ scalarVariation μ Tn B := by
    have h_sub_map : μ.mapRange (L_seq n : E →+ ℝ) (L_seq n).continuous =
        μ.mapRange (L : E →+ ℝ) L.continuous - μ.mapRange (Tn : E →+ ℝ) Tn.continuous := by
      ext s _; simp [Tn]
    have hle := (h_sub_map ▸ variation_sub_le) B
    change scalarVariation μ (L_seq n) B ≤ scalarVariation μ L B + scalarVariation μ Tn B at hle
    simpa [hL_zero_B] using hle
  have hTn_upper : scalarVariation μ Tn B ≤ (4 * (p_seq n : ℝ≥0∞))⁻¹ * ν B := by
    calc scalarVariation μ Tn B
      _ ≤ ∑' j : ℕ, ((4 * (p_seq n : ℝ≥0∞))⁻¹ * (2⁻¹ : ℝ≥0∞) ^ (j + 1)) * ν B := by
        refine hTn_var_le.trans (tsum_le_tsum fun j ↦ ?_)
        have h_dens : scalarVariation μ (ψ (n + 1 + j)) B ≤ (M (n + 1 + j) : ℝ≥0∞) * ν B :=
          (scalarVariation_eq_setLIntegral _ (h_ac _) hB_meas).trans_le <|
            (setLIntegral_mono measurable_const fun _ hx ↦ by
              by_contra! hgt; exact hx.1.2 (mem_iUnion.mpr ⟨j, hgt⟩)).trans_eq
              (setLIntegral_const B _)
        have hcM : ENNReal.ofReal (c_seq (n + 1 + j)) * (M (n + 1 + j) : ℝ≥0∞) ≤
            (4 * (p_seq n : ℝ≥0∞))⁻¹ * (2⁻¹ : ℝ≥0∞) ^ (j + 1) := by
          have hj_eq : n + 1 + j = (n + j) + 1 := by omega
          rw [hj_eq]
          refine (hc_tail (Nat.le_add_right n j)).trans (mul_le_mul_right ?_ _)
          exact pow_le_pow_of_le_one (a := (2⁻¹ : ℝ≥0∞)) zero_le (by norm_num) (by omega)
        exact (mul_le_mul_right h_dens _).trans
          ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_left hcM _))
      _ = (4 * (p_seq n : ℝ≥0∞))⁻¹ * ν B := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, tsum_two_inv_pow_succ, mul_one]
  by_contra hνB_ne
  have h_inv_le : (p_seq n : ℝ≥0∞)⁻¹ ≤ (4 * (p_seq n : ℝ≥0∞))⁻¹ :=
    (ENNReal.mul_le_mul_iff_left hνB_ne (measure_ne_top ν B)).mp
      ((hLn_lower.trans hLn_le_Tn).trans hTn_upper)
  have hp_nat : 4 * p_seq n ≤ p_seq n := by exact_mod_cast ENNReal.inv_le_inv.mp h_inv_le
  have := hp_one n; omega

private lemma rybakov_carrier_diff_null {μ : VectorMeasure X E} {ν : Measure X}
    [IsFiniteMeasure ν] (h_ac : ∀ φ : StrongDual ℝ E, scalarVariation μ φ ≪ ν)
    (ψ : ℕ → StrongDual ℝ E) (M : ℕ → ℝ≥0)
    (hH_small : ∀ m,
      ν {x : X | (M m : ℝ≥0∞) < rybakovDensity μ ν (ψ m) x} < (2⁻¹ : ℝ≥0∞) ^ (m + 3))
    {c_seq : ℕ → ℝ} {p_seq : ℕ → ℕ} {L_seq : ℕ → StrongDual ℝ E}
    (hc_pos : ∀ k, 0 < c_seq k) (hp_one : ∀ n, 1 ≤ p_seq n)
    (hc_tail : ∀ {n m : ℕ}, n ≤ m → ENNReal.ofReal (c_seq (m + 1)) * (M (m + 1) : ℝ≥0∞) ≤
      (4 * (p_seq n : ℝ≥0∞))⁻¹ * (2⁻¹ : ℝ≥0∞) ^ (m + 2))
    (hL_sum : ∀ n, L_seq n = ∑ k ∈ Finset.range (n + 1), c_seq k • ψ k)
    (hG_small : ∀ n, ν (rybakovCarrier μ ν (L_seq n) \
      {x : X | (p_seq n : ℝ≥0∞)⁻¹ ≤ rybakovDensity μ ν (L_seq n) x}) < (2⁻¹ : ℝ≥0∞) ^ (n + 2))
    (h_cover_n : ∀ n, ∀ m ≤ n, ν (rybakovCarrier μ ν (ψ m) \ rybakovCarrier μ ν (L_seq n)) = 0)
    (h_summable : Summable (fun k : ℕ ↦ c_seq k • ψ k)) (m : ℕ) :
    ν (rybakovCarrier μ ν (ψ m) \ rybakovCarrier μ ν (∑' k : ℕ, c_seq k • ψ k)) = 0 := by
  classical
  let L : StrongDual ℝ E := ∑' k : ℕ, c_seq k • ψ k
  let H_set : ℕ → Set X := fun r ↦ {x : X | (M r : ℝ≥0∞) < rybakovDensity μ ν (ψ r) x}
  have h_tsum_half (d : ℕ) : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (d + k + 1) = (2⁻¹ : ℝ≥0∞) ^ d := by
    calc ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (d + k + 1)
      _ = (2⁻¹ : ℝ≥0∞) ^ d * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
        rw [← ENNReal.tsum_mul_left]; congr 1 with k; rw [add_assoc, pow_add]
      _ = (2⁻¹ : ℝ≥0∞) ^ d := by rw [tsum_two_inv_pow_succ, mul_one]
  refine le_antisymm (ge_of_tendsto'
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ≥0∞)) (by norm_num)) fun k ↦ ?_)
    zero_le
  let n : ℕ := m + k
  let Gn := {x ∈ rybakovCarrier μ ν (L_seq n) |
    (p_seq n : ℝ≥0∞)⁻¹ ≤ rybakovDensity μ ν (L_seq n) x}
  let Gn' := Gn \ ⋃ j : ℕ, H_set (n + 1 + j)
  have h_cov1 : rybakovCarrier μ ν (ψ m) \ rybakovCarrier μ ν L ⊆
      (rybakovCarrier μ ν (ψ m) \ rybakovCarrier μ ν (L_seq n)) ∪
        (rybakovCarrier μ ν (L_seq n) \ Gn') ∪ (Gn' \ rybakovCarrier μ ν L) := fun x hx ↦
    if hxLn : x ∈ rybakovCarrier μ ν (L_seq n) then
      if hxG : x ∈ Gn' then Or.inr ⟨hxG, hx.2⟩ else Or.inl (Or.inr ⟨hxLn, hxG⟩)
    else Or.inl (Or.inl ⟨hx.1, hxLn⟩)
  have h_cov2 : rybakovCarrier μ ν (L_seq n) \ Gn' ⊆
      (rybakovCarrier μ ν (L_seq n) \
        {x : X | (p_seq n : ℝ≥0∞)⁻¹ ≤ rybakovDensity μ ν (L_seq n) x}) ∪
        ⋃ j : ℕ, H_set (n + 1 + j) := fun x hx ↦
    if hxp : (p_seq n : ℝ≥0∞)⁻¹ ≤ rybakovDensity μ ν (L_seq n) x then
      Or.inr (by by_contra hnu; exact hx.2 ⟨⟨hx.1, hxp⟩, hnu⟩)
    else Or.inl ⟨hx.1, hxp⟩
  have h_Gn'_le : ν (rybakovCarrier μ ν (L_seq n) \ Gn') ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
    calc ν (rybakovCarrier μ ν (L_seq n) \ Gn')
      _ ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 2) + ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ ((n + 3) + j + 1) :=
        ((measure_mono h_cov2).trans (measure_union_le _ _)).trans <|
          add_le_add (hG_small n).le <| (measure_iUnion_le _).trans <|
            tsum_le_tsum fun j ↦ by
              have hj : n + 1 + j + 3 = (n + 3) + j + 1 := by omega
              simpa [hj] using (hH_small (n + 1 + j)).le
      _ ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 2) + (2⁻¹ : ℝ≥0∞) ^ (n + 2) := by
        rw [h_tsum_half (n + 3)]
        exact add_le_add_right
          (pow_le_pow_of_le_one (a := (2⁻¹ : ℝ≥0∞)) zero_le (by norm_num) (by omega)) _
      _ = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
        calc (2⁻¹ : ℝ≥0∞) ^ (n + 2) + (2⁻¹ : ℝ≥0∞) ^ (n + 2)
          _ = (2⁻¹ : ℝ≥0∞) ^ (n + 1) * (2⁻¹ + 2⁻¹) := by ring
          _ = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by rw [ENNReal.inv_two_add_inv_two, mul_one]
  have h_tail0 : ν (Gn' \ rybakovCarrier μ ν L) = 0 :=
    rybakov_good_tail_null h_ac ψ M hc_pos hp_one hc_tail hL_sum h_summable n
  calc ν (rybakovCarrier μ ν (ψ m) \ rybakovCarrier μ ν L)
    _ ≤ ν (rybakovCarrier μ ν (ψ m) \ rybakovCarrier μ ν (L_seq n)) +
          ν (rybakovCarrier μ ν (L_seq n) \ Gn') + ν (Gn' \ rybakovCarrier μ ν L) :=
      (measure_mono h_cov1).trans
        ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))
    _ = ν (rybakovCarrier μ ν (L_seq n) \ Gn') := by
      rw [h_cover_n n m (Nat.le_add_right m k), h_tail0, zero_add, add_zero]
    _ ≤ (2⁻¹ : ℝ≥0∞) ^ k := h_Gn'_le.trans
      (pow_le_pow_of_le_one (a := (2⁻¹ : ℝ≥0∞)) zero_le (by norm_num) (by omega))

/-- **Rybakov's theorem**: for every vector measure $\mu : \Sigma \to E$ into a real normed space,
there exists a single continuous linear functional $\ell \in E^*$ with $\lVert \ell \rVert \le 1$
such that the scalar variation $\lvert \ell \circ \mu \rvert$ is a control measure for $\mu$. -/
theorem exists_rybakov_strongDual (μ : VectorMeasure X E) :
    ∃ ℓ : StrongDual ℝ E, ‖ℓ‖ ≤ 1 ∧
      IsControlMeasure μ (μ.mapRange (ℓ : E →+ ℝ) ℓ.continuous).variation := by
  classical
  -- Step 1: Extract a Bartle–Dunford–Schwartz control measure ν and check ν-cover by ψ_m carriers.
  obtain ⟨ψ, hψ_norm, _, hν_ctrl⟩ := exists_bartleDunfordSchwartz_controlMeasure μ
  let ν : Measure X := Measure.sum (fun m : ℕ ↦
    ((1 / 2 : ℝ≥0∞) ^ (m + 1)) • scalarVariation μ (ψ m))
  have hν_ctrl' : IsControlMeasure μ ν := hν_ctrl
  have := hν_ctrl'.isFiniteMeasure
  have h_ac : ∀ φ : StrongDual ℝ E, scalarVariation μ φ ≪ ν := fun φ ↦
    Measure.AbsolutelyContinuous.mk fun _ hs hνs ↦ (variation_apply_eq_zero hs).mpr fun _ hts ht ↦
      by simp [(hν_ctrl'.measure_eq_zero_iff hs).mp hνs hts ht]
  have h_univ_cov : ν (univ \ ⋃ m : ℕ, rybakovCarrier μ ν (ψ m)) = 0 := by
    let A : Set X := univ \ ⋃ m : ℕ, rybakovCarrier μ ν (ψ m)
    have hA : MeasurableSet A :=
      MeasurableSet.univ.diff (.iUnion fun m ↦ measurableSet_rybakovCarrier μ ν (ψ m))
    refine (Measure.sum_apply_eq_zero' (μ := fun m : ℕ ↦
      ((1 / 2 : ℝ≥0∞) ^ (m + 1)) • scalarVariation μ (ψ m)) hA).mpr fun m ↦ ?_
    have h0 : scalarVariation μ (ψ m) A = 0 :=
      scalarVariation_eq_zero_of_disjoint_carrier (ψ m) (h_ac (ψ m)) hA
        (Set.disjoint_left.mpr fun _ hx hxm ↦ hx.2 (mem_iUnion.mpr ⟨m, hxm⟩))
    rw [smul_apply, smul_eq_mul, h0, mul_zero]
  -- Step 2: Choose high-density bounds M_m and inductive perturbation series L = ∑' k, c_k • ψ_k.
  obtain ⟨M, hM_one, hH_small⟩ := exists_rybakov_high_density_bound h_ac ψ
  obtain ⟨c_seq, p_seq, L_seq, hc_pos, hc_geom, hp_one, hc_tail, hL_sum, hG_small, h_cover_n⟩ :=
    exists_rybakov_series_data h_ac ψ M hM_one
  have h_term : ∀ k : ℕ, ‖c_seq k • ψ k‖ ≤ (2⁻¹ : ℝ) ^ (k + 2) := fun k ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hc_pos k).le]
    exact (mul_le_mul_of_nonneg_left (hψ_norm k) (hc_pos k).le).trans
      ((mul_one _).trans_le (hc_geom k))
  have h_geom : Summable (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 2)) := by
    simpa only [one_div, pow_add] using summable_geometric_two.mul_right ((2⁻¹ : ℝ) ^ 2)
  have h_norm_sum : Summable (fun k : ℕ ↦ ‖c_seq k • ψ k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_term h_geom
  have h_summable : Summable (fun k : ℕ ↦ c_seq k • ψ k) := Summable.of_norm h_norm_sum
  let L : StrongDual ℝ E := ∑' k : ℕ, c_seq k • ψ k
  have hL_norm_le : ‖L‖ ≤ 1 := by
    have htsum : ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 2) = 2⁻¹ := by
      calc ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 2)
        _ = (∑' k : ℕ, ((1 : ℝ) / 2) ^ k) * (2⁻¹ : ℝ) ^ 2 := by
          rw [← tsum_mul_right]; congr 1 with k; rw [one_div, pow_add]
        _ = 2⁻¹ := by rw [tsum_geometric_two]; norm_num
    exact (norm_tsum_le_tsum_norm h_norm_sum).trans
      ((Summable.tsum_le_tsum h_term h_norm_sum h_geom).trans (htsum.trans_le (by norm_num)))
  -- Step 3: Show L's positivity carrier covers X up to a ν-null set and conclude control.
  have hψ_diff_null : ∀ m : ℕ, ν (rybakovCarrier μ ν (ψ m) \ rybakovCarrier μ ν L) = 0 :=
    rybakov_carrier_diff_null h_ac ψ M hH_small hc_pos hp_one hc_tail hL_sum hG_small h_cover_n
      h_summable
  have h_compl_SL : ν (univ \ rybakovCarrier μ ν L) = 0 := by
    have h_sub : univ \ rybakovCarrier μ ν L ⊆
        (univ \ ⋃ m : ℕ, rybakovCarrier μ ν (ψ m)) ∪
          ⋃ m : ℕ, (rybakovCarrier μ ν (ψ m) \ rybakovCarrier μ ν L) := fun x hx ↦
      if hxm : x ∈ ⋃ m : ℕ, rybakovCarrier μ ν (ψ m) then
        let ⟨m, hm⟩ := mem_iUnion.mp hxm; Or.inr (mem_iUnion.mpr ⟨m, hm, hx.2⟩)
      else Or.inl ⟨hx.1, hxm⟩
    exact measure_mono_null h_sub
      (measure_union_null h_univ_cov (measure_iUnion_null_iff.mpr hψ_diff_null))
  refine ⟨L, hL_norm_le, isControlMeasure_iff.mpr
    ⟨inferInstanceAs (IsFiniteMeasure (scalarVariation μ L)),
      fun s hs ↦ ⟨fun hLs ↦ ?_, fun hsub ↦ ?_⟩⟩⟩
  · have hL_inter : ν (s ∩ rybakovCarrier μ ν L) = 0 :=
      (scalarVariation_eq_zero_iff_carrier L (h_ac L) hs).mp hLs
    have hs0 : ν s = 0 := by
      rw [← inter_union_sdiff s (rybakovCarrier μ ν L)]
      exact measure_union_null hL_inter
        (measure_mono_null (sdiff_le_sdiff_right (subset_univ s)) h_compl_SL)
    exact (hν_ctrl'.measure_eq_zero_iff hs).mp hs0
  · exact (variation_apply_eq_zero hs).mpr fun _ hts ht ↦ by simp [hsub hts ht]

/-- Unpacked three-way nullity characterization of Rybakov's theorem: there exists $\ell \in E^*$
with $\lVert \ell \rVert \le 1$ whose scalar variation $\lvert \ell \circ \mu \rvert$ controls
$\mu$ and such that on every measurable set $S$, $\lvert \ell \circ \mu \rvert(S) = 0$, vanishing
of $\ell(\mu(T))$ on measurable $T \subseteq S$, and $\lVert \mu \rVert_{\mathrm{sv}}(S) = 0$ are
mutually equivalent. -/
theorem exists_strongDual_variation_eq_zero_iff (μ : VectorMeasure X E) :
    ∃ ℓ : StrongDual ℝ E, ‖ℓ‖ ≤ 1 ∧
      IsControlMeasure μ (μ.mapRange (ℓ : E →+ ℝ) ℓ.continuous).variation ∧
      (∀ ⦃s : Set X⦄, MeasurableSet s →
        ((μ.mapRange (ℓ : E →+ ℝ) ℓ.continuous).variation s = 0 ↔
          ∀ ⦃t : Set X⦄, t ⊆ s → MeasurableSet t → ℓ (μ t) = 0)) ∧
      (∀ ⦃s : Set X⦄, MeasurableSet s →
        ((μ.mapRange (ℓ : E →+ ℝ) ℓ.continuous).variation s = 0 ↔ μ.semivariation s = 0)) := by
  obtain ⟨ℓ, hℓ_norm, hℓ_ctrl⟩ := exists_rybakov_strongDual μ
  refine ⟨ℓ, hℓ_norm, hℓ_ctrl, fun s hs ↦ ?_,
    fun s hs ↦ hℓ_ctrl.measure_eq_zero_iff_semivariation_eq_zero hs⟩
  simpa [mapRange_apply, AddMonoidHom.coe_ofClass] using
    variation_apply_eq_zero (μ := μ.mapRange (ℓ : E →+ ℝ) ℓ.continuous) hs

/-- A canonical unit-ball continuous linear functional $\ell \in E^*$ whose scalar variation
$\lvert \ell \circ \mu \rvert$ is a control measure for $\mu$, given by Rybakov's theorem. -/
noncomputable def rybakovFunctional (μ : VectorMeasure X E) : StrongDual ℝ E :=
  (exists_rybakov_strongDual μ).choose

/-- Definitional choice witness for `rybakovFunctional μ`. -/
lemma rybakovFunctional_def (μ : VectorMeasure X E) :
    rybakovFunctional μ = (exists_rybakov_strongDual μ).choose := by rfl

/-- The Rybakov control functional belongs to the closed unit ball of $E^*$. -/
theorem norm_rybakovFunctional_le_one (μ : VectorMeasure X E) :
    ‖rybakovFunctional μ‖ ≤ 1 :=
  (exists_rybakov_strongDual μ).choose_spec.1

/-- The scalar variation of $\mu$ composed with `rybakovFunctional μ` is a control measure for
$\mu$. -/
@[simp]
theorem isControlMeasure_variation_rybakovFunctional (μ : VectorMeasure X E) :
    IsControlMeasure μ
      (μ.mapRange (rybakovFunctional μ : E →+ ℝ) (rybakovFunctional μ).continuous).variation :=
  (exists_rybakov_strongDual μ).choose_spec.2

/-- The scalar variation associated to `rybakovFunctional μ` is a finite measure. -/
lemma isFiniteMeasure_variation_rybakovFunctional (μ : VectorMeasure X E) :
    IsFiniteMeasure
      (μ.mapRange (rybakovFunctional μ : E →+ ℝ) (rybakovFunctional μ).continuous).variation :=
  (isControlMeasure_variation_rybakovFunctional μ).isFiniteMeasure

/-- Every vector measure $\mu$ is $\varepsilon$-$\delta$ continuous with respect to the scalar
variation associated to `rybakovFunctional μ`. -/
theorem isEpsDeltaContinuous_variation_rybakovFunctional (μ : VectorMeasure X E) :
    IsEpsDeltaContinuous μ
      (μ.mapRange (rybakovFunctional μ : E →+ ℝ) (rybakovFunctional μ).continuous).variation :=
  (isControlMeasure_variation_rybakovFunctional μ).isEpsDeltaContinuous

/-- Every vector measure $\mu$ is absolutely continuous with respect to the scalar variation
associated to `rybakovFunctional μ`. -/
theorem absolutelyContinuous_variation_rybakovFunctional (μ : VectorMeasure X E) :
    μ ≪ᵥ (μ.mapRange (rybakovFunctional μ : E →+ ℝ)
      (rybakovFunctional μ).continuous).variation.toENNRealVectorMeasure :=
  (isControlMeasure_variation_rybakovFunctional μ).absolutelyContinuous

/-- The scalar variation associated to `rybakovFunctional μ` is absolutely continuous with respect
to any control measure $\nu$ for $\mu$. -/
theorem variation_rybakovFunctional_absolutelyContinuous {μ : VectorMeasure X E} {ν : Measure X}
    (hν : IsControlMeasure μ ν) :
    (μ.mapRange (rybakovFunctional μ : E →+ ℝ) (rybakovFunctional μ).continuous).variation ≪ ν :=
  (isControlMeasure_variation_rybakovFunctional μ).absolutelyContinuous_measure hν

/-- Any control measure $\nu$ for $\mu$ is absolutely continuous with respect to the scalar
variation associated to `rybakovFunctional μ`. -/
theorem IsControlMeasure.absolutelyContinuous_variation_rybakovFunctional {μ : VectorMeasure X E}
    {ν : Measure X} (hν : IsControlMeasure μ ν) :
    ν ≪ (μ.mapRange (rybakovFunctional μ : E →+ ℝ) (rybakovFunctional μ).continuous).variation :=
  hν.absolutelyContinuous_measure (isControlMeasure_variation_rybakovFunctional μ)

/-- The scalar variation associated to `rybakovFunctional μ` is bounded by `μ.semivariation`. -/
lemma variation_rybakovFunctional_le_semivariation (μ : VectorMeasure X E) (s : Set X) :
    (μ.mapRange (rybakovFunctional μ : E →+ ℝ) (rybakovFunctional μ).continuous).variation s ≤
      μ.semivariation s :=
  variation_mapRange_le_semivariation_of_norm_le_one μ (norm_rybakovFunctional_le_one μ) s

/-- On any measurable set $s$, the scalar variation associated to `rybakovFunctional μ`
vanishes iff `rybakovFunctional μ (μ t) = 0` for every measurable subset $t \subseteq s$. -/
lemma variation_rybakovFunctional_eq_zero_iff_forall_subset (μ : VectorMeasure X E) {s : Set X}
    (hs : MeasurableSet s) :
    (μ.mapRange (rybakovFunctional μ : E →+ ℝ) (rybakovFunctional μ).continuous).variation s = 0 ↔
      ∀ ⦃t : Set X⦄, t ⊆ s → MeasurableSet t → rybakovFunctional μ (μ t) = 0 := by
  simpa [mapRange_apply, AddMonoidHom.coe_ofClass] using variation_apply_eq_zero
    (μ := μ.mapRange (rybakovFunctional μ : E →+ ℝ) (rybakovFunctional μ).continuous) hs

/-- On any measurable set $s$, the scalar variation associated to `rybakovFunctional μ`
vanishes iff `μ.semivariation s = 0`. -/
@[simp, grind =]
lemma variation_rybakovFunctional_eq_zero_iff_semivariation (μ : VectorMeasure X E) {s : Set X}
    (hs : MeasurableSet s) :
    (μ.mapRange (rybakovFunctional μ : E →+ ℝ) (rybakovFunctional μ).continuous).variation s = 0 ↔
      μ.semivariation s = 0 :=
  (isControlMeasure_variation_rybakovFunctional μ).measure_eq_zero_iff_semivariation_eq_zero hs

/-- On any measurable set $s$, vanishing of `rybakovFunctional μ (μ t)` across all measurable
subsets $t \subseteq s$ is equivalent to `μ.semivariation s = 0`. -/
lemma forall_subset_rybakovFunctional_eq_zero_iff_semivariation (μ : VectorMeasure X E) {s : Set X}
    (hs : MeasurableSet s) :
    (∀ ⦃t : Set X⦄, t ⊆ s → MeasurableSet t → rybakovFunctional μ (μ t) = 0) ↔
      μ.semivariation s = 0 :=
  (variation_rybakovFunctional_eq_zero_iff_forall_subset μ hs).symm.trans
    (variation_rybakovFunctional_eq_zero_iff_semivariation μ hs)

/-- Pushing $\mu$ forward along `rybakovFunctional μ` yields the zero signed measure iff
`μ = 0`. -/
@[simp]
lemma mapRange_rybakovFunctional_eq_zero_iff (μ : VectorMeasure X E) :
    μ.mapRange (rybakovFunctional μ : E →+ ℝ) (rybakovFunctional μ).continuous = 0 ↔ μ = 0 := by
  refine ⟨fun h0 ↦ ext fun s hs ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hvar0 : (μ.mapRange (rybakovFunctional μ : E →+ ℝ)
      (rybakovFunctional μ).continuous).variation s = 0 := by simp [h0]
  exact ((isControlMeasure_variation_rybakovFunctional μ).measure_eq_zero_iff hs).mp
    hvar0 Subset.rfl hs

/-- The scalar variation associated to `rybakovFunctional μ` is the zero measure iff `μ = 0`. -/
lemma variation_rybakovFunctional_eq_zero_iff (μ : VectorMeasure X E) :
    (μ.mapRange (rybakovFunctional μ : E →+ ℝ) (rybakovFunctional μ).continuous).variation = 0 ↔
      μ = 0 := by
  simp [variation_eq_zero]

/-- Whenever $\mu \ne 0$, the Rybakov control functional `rybakovFunctional μ` is non-zero. -/
theorem rybakovFunctional_ne_zero {μ : VectorMeasure X E} (hμ : μ ≠ 0) :
    rybakovFunctional μ ≠ 0 := fun h0 ↦
  hμ <| (mapRange_rybakovFunctional_eq_zero_iff μ).mp <| by ext s _; simp [h0]

end Rybakov

/-- On any nonempty measurable space with a nontrivial real normed target space, there exists a
vector measure whose Rybakov control functional is non-zero. -/
theorem exists_rybakovFunctional_ne_zero (X E : Type*) [MeasurableSpace X] [Nonempty X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ μ : VectorMeasure X E, rybakovFunctional μ ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨dirac x v, rybakovFunctional_ne_zero fun h0 ↦ hv ?_⟩
  simpa using congrArg (fun m : VectorMeasure X E ↦ m univ) h0

end PaperLib.MeasureTheory.VectorMeasure
