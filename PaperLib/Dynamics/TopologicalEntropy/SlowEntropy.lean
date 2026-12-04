/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.SymbolicDynamics.UniqueErgodicity
public import PaperLib.Dynamics.TopologicalEntropy.Metric
public import Mathlib.Topology.MetricSpace.Closeds

import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Slow Topological Entropy, Expansive Single-Scale Reduction, and Complexity Bridges

Katok–Thouvenot slow topological entropy for discrete-time dynamical systems on pseudometric
spaces, strict Bowen separated sets, topological conjugacy invariance, the expansive single-scale
theorem for two-sided expansive homeomorphisms, linear symbolic complexity, symbolic oscillation
bridges, and Hausdorff openness of strict Bowen separation sets on
`TopologicalSpace.NonemptyCompacts`.

## Main declarations

All public declarations below live in `namespace PaperLib.Dynamics` (under standard Lean axioms):

- `IsSlowEntropyScale`, `IsShiftInvariantScale`, `polyScale`, `stretchedExpScale`,
  `isShiftInvariantScale_polyScale`, `isShiftInvariantScale_stretchedExpScale`,
  `not_isSlowEntropyScale_linear`:
  slow-entropy scales, shift invariance, and canonical polynomial and stretched-exponential scales.
- `IsStrictMetricSeparated`, `strictMetricSepMaxcard`, `strictMetricSepMaxcard_le_metricSepMaxcard`,
  `metricSepMaxcard_le_strictMetricSepMaxcard`: strict Bowen `(n, ε)`-separation and comparison
  with non-strict `Dynamics.metricSepMaxcard`.
- `slowTopologicalEntropyAt`, `strictSlowTopologicalEntropyAt`, `slowTopologicalEntropy`,
  `tendsto_slowTopologicalEntropyAt`, `slowTopologicalEntropy_eq_iSup_strict`: slow topological
  entropy at fixed scale and in the `ε → 0⁺` limit, with monotonicity, antitonicity, and
  strict/non-strict coincidence.
- `HasLinearComplexity`, `hasLinearComplexity_iff_exists_bound`: linear word complexity for
  two-sided subshifts.
- `slowTopologicalEntropy_eq_of_homeomorph`: topological conjugacy invariance on compact invariant
  subsets.
- `slowTopologicalEntropy_eq_slowTopologicalEntropyAt_of_isTwoSidedExpansiveWith`,
  `slowTopologicalEntropy_eq_strictSlowTopologicalEntropyAt_of_isTwoSidedExpansiveWith`,
  `limsup_metricSepMaxcard_div_eq_top_iff_of_isTwoSidedExpansiveWith`,
  `limsup_strictMetricSepMaxcard_div_eq_top_iff_of_isTwoSidedExpansiveWith`:
  expansive single-scale theorem and scale-independence of linear growth divergence for two-sided
  expansive homeomorphisms.
- `slowTopologicalEntropy_stretchedExpScale_le_one_of_coverEntropy_lt_top`,
  `slowTopologicalEntropy_stretchedExpScale_le_one_of_coverEntropy_eq_zero`,
  `biComplexity_le_strictMetricSepMaxcard`,
  `slowTopologicalEntropy_polyScale_eq_top_of_subshift_oscillation`,
  `one_le_slowTopologicalEntropy_stretchedExpScale_of_subshift_oscillation`,
  `limsup_metricSepMaxcard_div_eq_top_of_subshift`,
  `limsup_strictMetricSepMaxcard_div_eq_top_of_subshift`: entropy and symbolic complexity bridges.
- `isOpen_setOf_strictMetricSepMaxcard_ge`, `not_isOpen_setOf_metricSepMaxcard_ge`: openness of
  strict Bowen separation sets in the Hausdorff metric on `TopologicalSpace.NonemptyCompacts` and a
  counterexample showing non-strict separation fails openness.

## References

- A. Katok and J.-P. Thouvenot, *Slow entropy type invariants and smooth realization of commuting
  measure-preserving transformations*, Ann. Inst. H. Poincaré Probab. Statist. 33 (1997),
  323--338 (DOI: `10.1016/S0246-0203(97)80094-5`).
- D. Kerr and H. Li, *Ergodic Theory: Independence and Dichotomies*, Springer Monographs in
  Mathematics, Springer, 2016 (DOI: `10.1007/978-3-319-49847-8`).
- D. Lind and B. Marcus, *An Introduction to Symbolic Dynamics and Coding*, Cambridge Univ. Press,
  1995 (DOI: `10.1017/9781108899727`).
-/

public section

namespace PaperLib.Dynamics

open Filter Set Topology ENNReal ExpGrowth _root_.Dynamics
open scoped NNReal ENNReal

/-! ### 1. Slow Entropy Scales -/

section SlowEntropyScales

/-- A slow-entropy scale is a family `a : ℝ → ℕ → ℝ` of positive monotone sequences for `χ ≥ 0`
satisfying `a χ n / a χ' n → 0` whenever `0 ≤ χ < χ'`. -/
@[expose] def IsSlowEntropyScale (a : ℝ → ℕ → ℝ) : Prop :=
  (∀ χ : ℝ, 0 ≤ χ → (∀ n : ℕ, 0 < a χ n) ∧ Monotone (a χ)) ∧
    ∀ χ χ' : ℝ, 0 ≤ χ → χ < χ' → Tendsto (fun n : ℕ ↦ a χ n / a χ' n) atTop (𝓝 0)

/-- Characterization of `PaperLib.Dynamics.IsSlowEntropyScale`. -/
lemma isSlowEntropyScale_iff {a : ℝ → ℕ → ℝ} :
    IsSlowEntropyScale a ↔
      (∀ χ : ℝ, 0 ≤ χ → (∀ n : ℕ, 0 < a χ n) ∧ Monotone (a χ)) ∧
        ∀ χ χ' : ℝ, 0 ≤ χ → χ < χ' → Tendsto (fun n : ℕ ↦ a χ n / a χ' n) atTop (𝓝 0) := Iff.rfl

lemma IsSlowEntropyScale.pos {a : ℝ → ℕ → ℝ} (ha : IsSlowEntropyScale a) {χ : ℝ} (hχ : 0 ≤ χ)
    (n : ℕ) : 0 < a χ n := (ha.1 χ hχ).1 n

lemma IsSlowEntropyScale.monotone {a : ℝ → ℕ → ℝ} (ha : IsSlowEntropyScale a) {χ : ℝ}
    (hχ : 0 ≤ χ) : Monotone (a χ) := (ha.1 χ hχ).2

lemma IsSlowEntropyScale.tendsto_div_zero {a : ℝ → ℕ → ℝ} (ha : IsSlowEntropyScale a)
    {χ χ' : ℝ} (hχ : 0 ≤ χ) (hlt : χ < χ') :
    Tendsto (fun n : ℕ ↦ a χ n / a χ' n) atTop (𝓝 0) := ha.2 χ χ' hχ hlt

/-- A slow-entropy scale is shift-invariant if `a χ (n + k) / a χ' n → 0` for every time shift
`k : ℕ` and parameters `0 ≤ χ < χ'`. -/
@[expose] def IsShiftInvariantScale (a : ℝ → ℕ → ℝ) : Prop :=
  IsSlowEntropyScale a ∧
    ∀ (k : ℕ) (χ χ' : ℝ), 0 ≤ χ → χ < χ' →
      Tendsto (fun n : ℕ ↦ a χ (n + k) / a χ' n) atTop (𝓝 0)

/-- Characterization of `PaperLib.Dynamics.IsShiftInvariantScale`. -/
lemma isShiftInvariantScale_iff {a : ℝ → ℕ → ℝ} :
    IsShiftInvariantScale a ↔
      IsSlowEntropyScale a ∧
        ∀ (k : ℕ) (χ χ' : ℝ), 0 ≤ χ → χ < χ' →
          Tendsto (fun n : ℕ ↦ a χ (n + k) / a χ' n) atTop (𝓝 0) := Iff.rfl

/-- Polynomial slow-entropy scale `a_χ(n) = (max n 1)^χ`. -/
@[expose] noncomputable def polyScale (χ : ℝ) (n : ℕ) : ℝ := (max (n : ℝ) 1) ^ χ

lemma polyScale_pos (χ : ℝ) (n : ℕ) : 0 < polyScale χ n :=
  Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right (n : ℝ) 1)) χ

lemma polyScale_monotone {χ : ℝ} (hχ : 0 ≤ χ) : Monotone (polyScale χ) := fun _ _ hmn ↦
  Real.rpow_le_rpow (le_trans zero_le_one (le_max_right _ 1))
    (max_le_max_right 1 (Nat.cast_le.mpr hmn)) hχ

/-- Stretched-exponential slow-entropy scale `a_χ(n) = exp((max n 1)^χ)`. -/
@[expose] noncomputable def stretchedExpScale (χ : ℝ) (n : ℕ) : ℝ :=
  Real.exp ((max (n : ℝ) 1) ^ χ)

lemma stretchedExpScale_pos (χ : ℝ) (n : ℕ) : 0 < stretchedExpScale χ n := Real.exp_pos _

lemma stretchedExpScale_monotone {χ : ℝ} (hχ : 0 ≤ χ) : Monotone (stretchedExpScale χ) :=
  Real.exp_monotone.comp (polyScale_monotone hχ)

private lemma tendsto_polyScale_shift_div (k : ℕ) {χ χ' : ℝ} (hlt : χ < χ') :
    Tendsto (fun n : ℕ ↦ polyScale χ (n + k) / polyScale χ' n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 + (k : ℝ) / (n : ℝ)) ^ χ) atTop (𝓝 ((1 + 0) ^ χ)) := by
    refine Tendsto.rpow_const ?_ (Or.inl (by norm_num))
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (χ - χ')) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop).congr fun n ↦ by
      simp only [Function.comp_apply, neg_sub]
  have hprod : Tendsto (fun n : ℕ ↦ (1 + (k : ℝ) / (n : ℝ)) ^ χ * (n : ℝ) ^ (χ - χ'))
      atTop (𝓝 0) := by
    simpa only [add_zero, Real.one_rpow, one_mul, mul_zero] using h1.mul h2
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1n : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hnk : (1 : ℝ) ≤ (n + k : ℕ) := Nat.one_le_cast.mpr (by omega)
  rw [polyScale, polyScale, max_eq_left hnk, max_eq_left h1n, Nat.cast_add]
  have hfac : (n : ℝ) + (k : ℝ) = (1 + (k : ℝ) / (n : ℝ)) * (n : ℝ) := by field_simp [hn_pos.ne']
  rw [hfac, Real.mul_rpow (by positivity) hn_pos.le, mul_div_assoc, ← Real.rpow_sub hn_pos]

/-- The polynomial scale `polyScale` is a shift-invariant slow-entropy scale. -/
theorem isShiftInvariantScale_polyScale : IsShiftInvariantScale polyScale :=
  ⟨⟨fun χ hχ ↦ ⟨polyScale_pos χ, polyScale_monotone hχ⟩, fun _ _ _ hlt ↦ by
    simpa only [add_zero] using tendsto_polyScale_shift_div 0 hlt⟩,
    fun k _ _ _ hlt ↦ tendsto_polyScale_shift_div k hlt⟩

/-- The polynomial scale `polyScale` is a slow-entropy scale. -/
theorem isSlowEntropyScale_polyScale : IsSlowEntropyScale polyScale :=
  isShiftInvariantScale_polyScale.1

private lemma tendsto_stretchedExpScale_shift_div (k : ℕ) {χ χ' : ℝ} (hχ : 0 ≤ χ)
    (hlt : χ < χ') :
    Tendsto (fun n : ℕ ↦ stretchedExpScale χ (n + k) / stretchedExpScale χ' n) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ polyScale χ' n) atTop atTop := by
    refine ((tendsto_rpow_atTop (hχ.trans_lt hlt)).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Function.comp_apply, polyScale, max_eq_left (Nat.one_le_cast.mpr hn)]
  have hsub : Tendsto (fun n : ℕ ↦ polyScale χ (n + k) / polyScale χ' n - 1) atTop (𝓝 (-1)) := by
    simpa only [zero_sub] using (tendsto_polyScale_shift_div k hlt).sub tendsto_const_nhds
  have hdiff : Tendsto (fun n : ℕ ↦ polyScale χ (n + k) - polyScale χ' n) atTop atBot := by
    refine (hpow.atTop_mul_neg (by norm_num : (-1 : ℝ) < 0) hsub).congr fun n ↦ ?_
    have hpos := (polyScale_pos χ' n).ne'; field_simp [hpos]
  exact (Real.tendsto_exp_atBot.comp hdiff).congr fun n ↦ by
    simp only [Function.comp_apply, stretchedExpScale, polyScale, Real.exp_sub]

/-- The stretched-exponential scale `stretchedExpScale` is a shift-invariant slow-entropy scale. -/
theorem isShiftInvariantScale_stretchedExpScale : IsShiftInvariantScale stretchedExpScale :=
  ⟨⟨fun χ hχ ↦ ⟨stretchedExpScale_pos χ, stretchedExpScale_monotone hχ⟩, fun _ _ hχ hlt ↦ by
    simpa only [add_zero] using tendsto_stretchedExpScale_shift_div 0 hχ hlt⟩,
    fun k _ _ hχ hlt ↦ tendsto_stretchedExpScale_shift_div k hχ hlt⟩

/-- The stretched-exponential scale `stretchedExpScale` is a slow-entropy scale. -/
theorem isSlowEntropyScale_stretchedExpScale : IsSlowEntropyScale stretchedExpScale :=
  isShiftInvariantScale_stretchedExpScale.1

/-- Negative witness: the linear family `(χ, n) ↦ (χ + 1) * max n 1` fails `IsSlowEntropyScale`. -/
theorem not_isSlowEntropyScale_linear :
    ¬ IsSlowEntropyScale (fun χ n ↦ (χ + 1) * max (n : ℝ) 1) := by
  intro h
  have ht := h.tendsto_div_zero le_rfl zero_lt_one
  have heq : (fun n : ℕ ↦ ((0 : ℝ) + 1) * max (n : ℝ) 1 / (((1 : ℝ) + 1) * max (n : ℝ) 1)) =
      fun _ ↦ (1 / 2 : ℝ) := funext fun n ↦ by
    have hpos : (0 : ℝ) < max (n : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
    field_simp [hpos.ne']; norm_num
  rw [heq] at ht
  have h0 : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  norm_num at h0

end SlowEntropyScales

/-! ### 2. Strict Bowen Separation and Basic Cardinality API -/

section StrictSeparated

variable {X : Type*} [PseudoMetricSpace X]

/-- Strict `(n, ε)`-separated predicate: `s ⊆ F` and distinct points separate strictly beyond `ε`
at some iterate `k < n`. -/
@[expose] def IsStrictMetricSeparated (T : X → X) (F : Set X) (n : ℕ) (ε : ℝ) (s : Set X) :
    Prop :=
  s ⊆ F ∧ s.Pairwise fun x y ↦ ∃ k < n, ε < dist (T^[k] x) (T^[k] y)

/-- Characterization of `PaperLib.Dynamics.IsStrictMetricSeparated`. -/
lemma isStrictMetricSeparated_iff {T : X → X} {F : Set X} {n : ℕ} {ε : ℝ}
    {s : Set X} :
    IsStrictMetricSeparated T F n ε s ↔
      s ⊆ F ∧ s.Pairwise fun x y ↦ ∃ k < n, ε < dist (T^[k] x) (T^[k] y) := Iff.rfl

/-- Maximal cardinality in `ℕ∞` of a finite strictly `(n, ε)`-separated subset of `F`. -/
@[expose] noncomputable def strictMetricSepMaxcard (T : X → X) (F : Set X) (n : ℕ) (ε : ℝ) : ℕ∞ :=
  ⨆ (s : Finset X) (_ : IsStrictMetricSeparated T F n ε s), (s.card : ℕ∞)

private lemma card_le_strictMetricSepMaxcard {T : X → X} {F : Set X}
    {n : ℕ} {ε : ℝ} {s : Finset X} (h : IsStrictMetricSeparated T F n ε s) :
    (s.card : ℕ∞) ≤ strictMetricSepMaxcard T F n ε :=
  le_iSup₂ (f := fun (s : Finset X) (_ : IsStrictMetricSeparated T F n ε s) ↦ (s.card : ℕ∞)) s h

private lemma card_le_metricSepMaxcard' {T : X → X} {F : Set X} {n : ℕ} {ε : ℝ}
    {s : Finset X} (h : IsMetricSeparated T F n ε s) :
    (s.card : ℕ∞) ≤ metricSepMaxcard T F n ε :=
  le_iSup₂ (f := fun (s : Finset X) (_ : IsMetricSeparated T F n ε s) ↦ (s.card : ℕ∞)) s h

lemma IsStrictMetricSeparated.isMetricSeparated {T : X → X} {F : Set X} {n : ℕ} {ε : ℝ}
    {s : Set X} (h : IsStrictMetricSeparated T F n ε s) : IsMetricSeparated T F n ε s :=
  ⟨h.1, fun _ hx _ hy hne ↦ let ⟨k, hk, hlt⟩ := h.2 hx hy hne; ⟨k, hk, hlt.le⟩⟩

lemma IsMetricSeparated.isStrictMetricSeparated_of_lt {T : X → X} {F : Set X} {n : ℕ}
    {ε₁ ε₂ : ℝ} (hε : ε₁ < ε₂) {s : Set X} (h : IsMetricSeparated T F n ε₂ s) :
    IsStrictMetricSeparated T F n ε₁ s :=
  ⟨h.1, fun _ hx _ hy hne ↦ let ⟨k, hk, hle⟩ := h.2 hx hy hne; ⟨k, hk, hε.trans_le hle⟩⟩

/-- Strict separated cardinality is at most non-strict separated cardinality at the same scale. -/
theorem strictMetricSepMaxcard_le_metricSepMaxcard (T : X → X) (F : Set X) (n : ℕ) (ε : ℝ) :
    strictMetricSepMaxcard T F n ε ≤ metricSepMaxcard T F n ε :=
  biSup_mono fun _ hs ↦ hs.isMetricSeparated

/-- Non-strict separated cardinality at `ε₂` is at most strict separated cardinality at `ε₁ < ε₂`.
-/
theorem metricSepMaxcard_le_strictMetricSepMaxcard (T : X → X) (F : Set X) (n : ℕ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ < ε₂) :
    metricSepMaxcard T F n ε₂ ≤ strictMetricSepMaxcard T F n ε₁ :=
  biSup_mono fun _ hs ↦ IsMetricSeparated.isStrictMetricSeparated_of_lt hε hs

/-- Monotonicity of `metricSepMaxcard` in the subset `F`. -/
theorem metricSepMaxcard_mono_set (T : X → X) {F₁ F₂ : Set X} (hF : F₁ ⊆ F₂) (n : ℕ) (ε : ℝ) :
    metricSepMaxcard T F₁ n ε ≤ metricSepMaxcard T F₂ n ε :=
  biSup_mono fun _ hs ↦ ⟨hs.1.trans hF, hs.2⟩

/-- Monotonicity of `strictMetricSepMaxcard` in the subset `F`. -/
theorem strictMetricSepMaxcard_mono_set (T : X → X) {F₁ F₂ : Set X} (hF : F₁ ⊆ F₂) (n : ℕ)
    (ε : ℝ) : strictMetricSepMaxcard T F₁ n ε ≤ strictMetricSepMaxcard T F₂ n ε :=
  biSup_mono fun _ hs ↦ ⟨hs.1.trans hF, hs.2⟩

/-- Antitonicity of `metricSepMaxcard` in the separation scale `ε`. -/
theorem metricSepMaxcard_antitone_scale (T : X → X) (F : Set X) (n : ℕ) :
    Antitone fun ε : ℝ ↦ metricSepMaxcard T F n ε := fun _ _ hε ↦
  biSup_mono fun _ hs ↦ ⟨hs.1, fun _ hx _ hy hne ↦
    let ⟨k, hk, hd⟩ := hs.2 hx hy hne; ⟨k, hk, hε.trans hd⟩⟩

/-- Antitonicity of `strictMetricSepMaxcard` in the separation scale `ε`. -/
theorem strictMetricSepMaxcard_antitone_scale (T : X → X) (F : Set X) (n : ℕ) :
    Antitone fun ε : ℝ ↦ strictMetricSepMaxcard T F n ε := fun _ _ hε ↦
  biSup_mono fun _ hs ↦ ⟨hs.1, fun _ hx _ hy hne ↦
    let ⟨k, hk, hd⟩ := hs.2 hx hy hne; ⟨k, hk, lt_of_le_of_lt hε hd⟩⟩

@[simp] lemma metricSepMaxcard_empty (T : X → X) (n : ℕ) (ε : ℝ) :
    metricSepMaxcard T ∅ n ε = 0 :=
  le_antisymm (iSup₂_le fun s hs ↦ by
    simp [Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hs.1)]) bot_le

@[simp] lemma strictMetricSepMaxcard_empty (T : X → X) (n : ℕ) (ε : ℝ) :
    strictMetricSepMaxcard T ∅ n ε = 0 :=
  le_antisymm ((strictMetricSepMaxcard_le_metricSepMaxcard T ∅ n ε).trans_eq
    (metricSepMaxcard_empty T n ε)) bot_le

end StrictSeparated

/-! ### 3. Slow Topological Entropy and Linear Complexity -/

section LimsupHelpers

private lemma limsup_add_nat_ennreal (u : ℕ → ℝ≥0∞) (k : ℕ) :
    limsup (fun n : ℕ ↦ u (n + k)) atTop = limsup u atTop := by
  change limsup (u ∘ (fun n : ℕ ↦ n + k)) atTop = limsup u atTop
  rw [Filter.limsup_comp, Filter.map_add_atTop_eq_nat]

private lemma limsup_div_ofReal_eq_top_of_shift {u v : ℕ → ℝ≥0∞} {a : ℝ → ℕ → ℝ} {k : ℕ}
    {χ χ' : ℝ} (ha : IsSlowEntropyScale a) (hχ : 0 ≤ χ) (hχ' : 0 ≤ χ')
    (hshift : Tendsto (fun n : ℕ ↦ a χ' (n + k) / a χ n) atTop (𝓝 0))
    (hle : ∀ᶠ n : ℕ in atTop, u n ≤ v (n + k))
    (hpos : 0 < limsup (fun n : ℕ ↦ u n / ENNReal.ofReal (a χ n)) atTop) :
    limsup (fun n : ℕ ↦ v n / ENNReal.ofReal (a χ' n)) atTop = ⊤ := by
  rw [← limsup_add_nat_ennreal (fun n : ℕ ↦ v n / ENNReal.ofReal (a χ' n)) k]
  obtain ⟨c, hc0, hc_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (ENNReal.coe_pos.mp hc0)
  have hfreq : ∃ᶠ n : ℕ in atTop, (c : ℝ≥0∞) < u n / ENNReal.ofReal (a χ n) :=
    Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hc_lt
  refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
  by_cases hM0 : M = 0
  · subst hM0; exact bot_le
  have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hM0)
  have hev_ratio : ∀ᶠ n : ℕ in atTop, a χ' (n + k) / a χ n < (c : ℝ) / (M : ℝ) :=
    hshift.eventually (gt_mem_nhds (div_pos hc_pos hM_real))
  have hfreq_M : ∃ᶠ n : ℕ in atTop, (M : ℝ≥0∞) ≤ v (n + k) / ENNReal.ofReal (a χ' (n + k)) := by
    refine (hfreq.and_eventually (hle.and hev_ratio)).mono fun n ⟨hu_gt, huv, hrat⟩ ↦ ?_
    have ha_pos : 0 < a χ n := ha.pos hχ n
    have ha'_pos : 0 < a χ' (n + k) := ha.pos hχ' (n + k)
    have hmul_real : (M : ℝ) * a χ' (n + k) ≤ (c : ℝ) * a χ n := by
      have h2 := mul_lt_mul_of_pos_left ((div_lt_iff₀ ha_pos).mp hrat) hM_real
      field_simp [hM_real.ne'] at h2; linarith
    have hmul_enn : (M : ℝ≥0∞) * ENNReal.ofReal (a χ' (n + k)) ≤
        (c : ℝ≥0∞) * ENNReal.ofReal (a χ n) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg M), ← ENNReal.ofReal_mul (NNReal.coe_nonneg c)]
      exact ENNReal.ofReal_le_ofReal hmul_real
    have ha_ne0 : ENNReal.ofReal (a χ n) ≠ 0 := (ENNReal.ofReal_pos.mpr ha_pos).ne'
    have ha'_ne0 : ENNReal.ofReal (a χ' (n + k)) ≠ 0 := (ENNReal.ofReal_pos.mpr ha'_pos).ne'
    have hc_le_u : (c : ℝ≥0∞) * ENNReal.ofReal (a χ n) ≤ u n :=
      (ENNReal.le_div_iff_mul_le (Or.inl ha_ne0) (Or.inl ENNReal.ofReal_ne_top)).mp hu_gt.le
    exact (ENNReal.le_div_iff_mul_le (Or.inl ha'_ne0) (Or.inl ENNReal.ofReal_ne_top)).mpr
      (hmul_enn.trans (hc_le_u.trans huv))
  exact Filter.le_limsup_of_frequently_le hfreq_M (by isBoundedDefault)

private lemma limsup_div_ofReal_eq_zero_of_gt {u : ℕ → ℝ≥0∞} {a : ℝ → ℕ → ℝ} {χ χ' : ℝ}
    (ha : IsSlowEntropyScale a) (hχ : 0 ≤ χ) (hlt : χ < χ')
    (hfin : limsup (fun n : ℕ ↦ u n / ENNReal.ofReal (a χ n)) atTop < ⊤) :
    limsup (fun n : ℕ ↦ u n / ENNReal.ofReal (a χ' n)) atTop = 0 := by
  by_contra hne
  exact hfin.ne (limsup_div_ofReal_eq_top_of_shift (k := 0) ha (hχ.trans hlt.le) hχ
    (by simpa only [add_zero] using ha.tendsto_div_zero hχ hlt)
    (Eventually.of_forall fun _ ↦ le_rfl) (pos_iff_ne_zero.mpr hne))

private lemma lt_of_ofReal_lt_ofReal {χ χ' : ℝ} (h : ENNReal.ofReal χ < ENNReal.ofReal χ') :
    χ < χ' :=
  (ENNReal.ofReal_lt_ofReal_iff (by
    by_contra! hle
    exact not_lt_of_ge bot_le ((ENNReal.ofReal_of_nonpos hle) ▸ h))).mp h

end LimsupHelpers

section SlowEntropyDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- Slow topological entropy at scale parameter `ε` for a scale `a`, map `f`, and subset `Z`. -/
@[expose] noncomputable def slowTopologicalEntropyAt (a : ℝ → ℕ → ℝ) (f : X → X) (Z : Set X)
    (ε : ℝ) : ℝ≥0∞ :=
  sSup { t : ℝ≥0∞ | ∃ χ : ℝ, 0 ≤ χ ∧ t = ENNReal.ofReal χ ∧
    0 < limsup (fun n : ℕ ↦
      (metricSepMaxcard f Z n ε : ℝ≥0∞) / ENNReal.ofReal (a χ n)) atTop }

/-- Strict slow topological entropy at scale parameter `ε` using `strictMetricSepMaxcard`. -/
@[expose] noncomputable def strictSlowTopologicalEntropyAt (a : ℝ → ℕ → ℝ) (f : X → X)
    (Z : Set X) (ε : ℝ) : ℝ≥0∞ :=
  sSup { t : ℝ≥0∞ | ∃ χ : ℝ, 0 ≤ χ ∧ t = ENNReal.ofReal χ ∧
    0 < limsup (fun n : ℕ ↦
      (strictMetricSepMaxcard f Z n ε : ℝ≥0∞) / ENNReal.ofReal (a χ n)) atTop }

/-- Slow topological entropy `h_{top, a}(f, Z) = ⨆_{ε > 0} slowTopologicalEntropyAt a f Z ε`. -/
@[expose] noncomputable def slowTopologicalEntropy (a : ℝ → ℕ → ℝ) (f : X → X) (Z : Set X) :
    ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), slowTopologicalEntropyAt a f Z ε

lemma slowTopologicalEntropyAt_le_iff {a : ℝ → ℕ → ℝ} {f : X → X} {Z : Set X} {ε : ℝ}
    {r : ℝ≥0∞} :
    slowTopologicalEntropyAt a f Z ε ≤ r ↔
      ∀ χ : ℝ, 0 ≤ χ →
        0 < limsup (fun n : ℕ ↦
          (metricSepMaxcard f Z n ε : ℝ≥0∞) / ENNReal.ofReal (a χ n)) atTop →
        ENNReal.ofReal χ ≤ r := by
  rw [slowTopologicalEntropyAt, sSup_le_iff]
  exact ⟨fun h χ hχ hpos ↦ h _ ⟨χ, hχ, rfl, hpos⟩, fun h _ ⟨χ, hχ, ht, hpos⟩ ↦ ht ▸ h χ hχ hpos⟩

lemma strictSlowTopologicalEntropyAt_le_iff {a : ℝ → ℕ → ℝ} {f : X → X} {Z : Set X} {ε : ℝ}
    {r : ℝ≥0∞} :
    strictSlowTopologicalEntropyAt a f Z ε ≤ r ↔
      ∀ χ : ℝ, 0 ≤ χ →
        0 < limsup (fun n : ℕ ↦
          (strictMetricSepMaxcard f Z n ε : ℝ≥0∞) / ENNReal.ofReal (a χ n)) atTop →
        ENNReal.ofReal χ ≤ r := by
  rw [strictSlowTopologicalEntropyAt, sSup_le_iff]
  exact ⟨fun h χ hχ hpos ↦ h _ ⟨χ, hχ, rfl, hpos⟩, fun h _ ⟨χ, hχ, ht, hpos⟩ ↦ ht ▸ h χ hχ hpos⟩

lemma ofReal_le_slowTopologicalEntropyAt {a : ℝ → ℕ → ℝ} {f : X → X} {Z : Set X} {ε χ : ℝ}
    (hχ : 0 ≤ χ)
    (hpos : 0 < limsup (fun n : ℕ ↦
      (metricSepMaxcard f Z n ε : ℝ≥0∞) / ENNReal.ofReal (a χ n)) atTop) :
    ENNReal.ofReal χ ≤ slowTopologicalEntropyAt a f Z ε := le_sSup ⟨χ, hχ, rfl, hpos⟩

lemma ofReal_le_strictSlowTopologicalEntropyAt {a : ℝ → ℕ → ℝ} {f : X → X} {Z : Set X} {ε χ : ℝ}
    (hχ : 0 ≤ χ)
    (hpos : 0 < limsup (fun n : ℕ ↦
      (strictMetricSepMaxcard f Z n ε : ℝ≥0∞) / ENNReal.ofReal (a χ n)) atTop) :
    ENNReal.ofReal χ ≤ strictSlowTopologicalEntropyAt a f Z ε := le_sSup ⟨χ, hχ, rfl, hpos⟩

/-- If `limsup_n s_n(f, Z, ε) / a_χ(n) < ⊤` for a slow-entropy scale `a` and `χ ≥ 0`, then
`slowTopologicalEntropyAt a f Z ε ≤ ENNReal.ofReal χ`. -/
theorem slowTopologicalEntropyAt_le_of_limsup_lt_top {a : ℝ → ℕ → ℝ} (ha : IsSlowEntropyScale a)
    {f : X → X} {Z : Set X} {ε χ : ℝ} (hχ : 0 ≤ χ)
    (hfin : limsup (fun n : ℕ ↦
      (metricSepMaxcard f Z n ε : ℝ≥0∞) / ENNReal.ofReal (a χ n)) atTop < ⊤) :
    slowTopologicalEntropyAt a f Z ε ≤ ENNReal.ofReal χ :=
  slowTopologicalEntropyAt_le_iff.mpr fun _ _ hpos ↦ by
    by_contra! hgt
    exact hpos.ne' (limsup_div_ofReal_eq_zero_of_gt ha hχ (lt_of_ofReal_lt_ofReal hgt) hfin)

/-- If `ENNReal.ofReal χ < slowTopologicalEntropyAt a f Z ε` for a slow-entropy scale `a` and
`χ ≥ 0`, then `limsup_n s_n(f, Z, ε) / a_χ(n) = ⊤`. -/
theorem limsup_div_eq_top_of_lt_slowTopologicalEntropyAt {a : ℝ → ℕ → ℝ}
    (ha : IsSlowEntropyScale a) {f : X → X} {Z : Set X} {ε χ : ℝ} (hχ : 0 ≤ χ)
    (hlt : ENNReal.ofReal χ < slowTopologicalEntropyAt a f Z ε) :
    limsup (fun n : ℕ ↦
      (metricSepMaxcard f Z n ε : ℝ≥0∞) / ENNReal.ofReal (a χ n)) atTop = ⊤ := by
  by_contra hne
  exact hlt.not_ge (slowTopologicalEntropyAt_le_of_limsup_lt_top ha hχ (lt_top_iff_ne_top.mpr hne))

/-- If `ENNReal.ofReal χ < strictSlowTopologicalEntropyAt a f Z ε` for a slow-entropy scale `a` and
`χ ≥ 0`, then `limsup_n strictMetricSepMaxcard f Z n ε / a_χ(n) = ⊤`. -/
theorem limsup_strict_div_eq_top_of_lt_strictSlowTopologicalEntropyAt {a : ℝ → ℕ → ℝ}
    (ha : IsSlowEntropyScale a) {f : X → X} {Z : Set X} {ε χ : ℝ} (hχ : 0 ≤ χ)
    (hlt : ENNReal.ofReal χ < strictSlowTopologicalEntropyAt a f Z ε) :
    limsup (fun n : ℕ ↦
      (strictMetricSepMaxcard f Z n ε : ℝ≥0∞) / ENNReal.ofReal (a χ n)) atTop = ⊤ := by
  by_contra hne
  have hfin : limsup (fun n : ℕ ↦
      (strictMetricSepMaxcard f Z n ε : ℝ≥0∞) / ENNReal.ofReal (a χ n)) atTop < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  exact hlt.not_ge <| strictSlowTopologicalEntropyAt_le_iff.mpr fun _ _ hpos ↦ by
    by_contra! hgt
    exact hpos.ne' (limsup_div_ofReal_eq_zero_of_gt ha hχ (lt_of_ofReal_lt_ofReal hgt) hfin)

/-- Monotonicity of `slowTopologicalEntropyAt` in the subset `Z`. -/
theorem slowTopologicalEntropyAt_mono_set (a : ℝ → ℕ → ℝ) (f : X → X) {Z₁ Z₂ : Set X}
    (hZ : Z₁ ⊆ Z₂) (ε : ℝ) :
    slowTopologicalEntropyAt a f Z₁ ε ≤ slowTopologicalEntropyAt a f Z₂ ε :=
  slowTopologicalEntropyAt_le_iff.mpr fun _ hχ hpos ↦
    ofReal_le_slowTopologicalEntropyAt hχ <| hpos.trans_le <|
      limsup_le_limsup (Eventually.of_forall fun n ↦
        ENNReal.div_le_div_right (ENat.toENNReal_mono (metricSepMaxcard_mono_set f hZ n ε)) _)
        (by isBoundedDefault) (by isBoundedDefault)

/-- Monotonicity of `slowTopologicalEntropy` in the subset `Z`. -/
theorem slowTopologicalEntropy_mono_set (a : ℝ → ℕ → ℝ) (f : X → X) {Z₁ Z₂ : Set X}
    (hZ : Z₁ ⊆ Z₂) : slowTopologicalEntropy a f Z₁ ≤ slowTopologicalEntropy a f Z₂ :=
  iSup₂_mono fun ε _ ↦ slowTopologicalEntropyAt_mono_set a f hZ ε

/-- Antitonicity of `slowTopologicalEntropyAt` in the separation scale `ε`. -/
theorem slowTopologicalEntropyAt_antitone (a : ℝ → ℕ → ℝ) (f : X → X) (Z : Set X) :
    Antitone fun ε : ℝ ↦ slowTopologicalEntropyAt a f Z ε := fun _ _ hε ↦
  slowTopologicalEntropyAt_le_iff.mpr fun _ hχ hpos ↦
    ofReal_le_slowTopologicalEntropyAt hχ <| hpos.trans_le <|
      limsup_le_limsup (Eventually.of_forall fun n ↦
        ENNReal.div_le_div_right (ENat.toENNReal_mono (metricSepMaxcard_antitone_scale f Z n hε)) _)
        (by isBoundedDefault) (by isBoundedDefault)

/-- Antitonicity of `strictSlowTopologicalEntropyAt` in the separation scale `ε`. -/
theorem strictSlowTopologicalEntropyAt_antitone (a : ℝ → ℕ → ℝ) (f : X → X) (Z : Set X) :
    Antitone fun ε : ℝ ↦ strictSlowTopologicalEntropyAt a f Z ε := fun _ _ hε ↦
  strictSlowTopologicalEntropyAt_le_iff.mpr fun _ hχ hpos ↦
    ofReal_le_strictSlowTopologicalEntropyAt hχ <| hpos.trans_le <|
      limsup_le_limsup (Eventually.of_forall fun n ↦
        ENNReal.div_le_div_right
          (ENat.toENNReal_mono (strictMetricSepMaxcard_antitone_scale f Z n hε)) _)
        (by isBoundedDefault) (by isBoundedDefault)

/-- Right-hand limit `lim_{ε → 0⁺} slowTopologicalEntropyAt a f Z ε = slowTopologicalEntropy a f Z`.
-/
theorem tendsto_slowTopologicalEntropyAt (a : ℝ → ℕ → ℝ) (f : X → X) (Z : Set X) :
    Tendsto (fun ε : ℝ ↦ slowTopologicalEntropyAt a f Z ε)
      (𝓝[>] 0) (𝓝 (slowTopologicalEntropy a f Z)) := by
  have hsup : slowTopologicalEntropy a f Z =
      sSup ((fun ε : ℝ ↦ slowTopologicalEntropyAt a f Z ε) '' Set.Ioi 0) := by
    rw [slowTopologicalEntropy, sSup_image]; rfl
  rw [hsup]
  exact AntitoneOn.tendsto_nhdsGT
    (fun _ _ _ _ hε ↦ slowTopologicalEntropyAt_antitone a f Z hε) (OrderTop.bddAbove _)

/-- At any scale `ε`, `strictSlowTopologicalEntropyAt a f Z ε ≤ slowTopologicalEntropyAt a f Z ε`.
-/
theorem strictSlowTopologicalEntropyAt_le_slowTopologicalEntropyAt (a : ℝ → ℕ → ℝ) (f : X → X)
    (Z : Set X) (ε : ℝ) :
    strictSlowTopologicalEntropyAt a f Z ε ≤ slowTopologicalEntropyAt a f Z ε :=
  strictSlowTopologicalEntropyAt_le_iff.mpr fun _ hχ hpos ↦
    ofReal_le_slowTopologicalEntropyAt hχ <| hpos.trans_le <|
      limsup_le_limsup (Eventually.of_forall fun n ↦
        ENNReal.div_le_div_right
          (ENat.toENNReal_mono (strictMetricSepMaxcard_le_metricSepMaxcard f Z n ε)) _)
        (by isBoundedDefault) (by isBoundedDefault)

/-- For `ε₁ < ε₂`, `slowTopologicalEntropyAt a f Z ε₂ ≤ strictSlowTopologicalEntropyAt a f Z ε₁`.
-/
theorem slowTopologicalEntropyAt_le_strictSlowTopologicalEntropyAt (a : ℝ → ℕ → ℝ) (f : X → X)
    (Z : Set X) {ε₁ ε₂ : ℝ} (hε : ε₁ < ε₂) :
    slowTopologicalEntropyAt a f Z ε₂ ≤ strictSlowTopologicalEntropyAt a f Z ε₁ :=
  slowTopologicalEntropyAt_le_iff.mpr fun _ hχ hpos ↦
    ofReal_le_strictSlowTopologicalEntropyAt hχ <| hpos.trans_le <|
      limsup_le_limsup (Eventually.of_forall fun n ↦
        ENNReal.div_le_div_right
          (ENat.toENNReal_mono (metricSepMaxcard_le_strictMetricSepMaxcard f Z n hε)) _)
        (by isBoundedDefault) (by isBoundedDefault)

/-- Slow topological entropy coincides with the supremum over `ε > 0` of strict slow topological
entropy. -/
theorem slowTopologicalEntropy_eq_iSup_strict (a : ℝ → ℕ → ℝ) (f : X → X) (Z : Set X) :
    slowTopologicalEntropy a f Z =
      ⨆ (ε : ℝ) (_ : 0 < ε), strictSlowTopologicalEntropyAt a f Z ε := by
  rw [slowTopologicalEntropy]
  refine le_antisymm (iSup₂_le fun ε hε ↦ ?_) (iSup₂_mono fun ε _ ↦
    strictSlowTopologicalEntropyAt_le_slowTopologicalEntropyAt a f Z ε)
  exact (slowTopologicalEntropyAt_le_strictSlowTopologicalEntropyAt a f Z (half_lt_self hε)).trans
    (le_iSup₂_of_le (ε / 2) (half_pos hε) le_rfl)

@[simp] lemma slowTopologicalEntropyAt_empty (a : ℝ → ℕ → ℝ) (f : X → X) (ε : ℝ) :
    slowTopologicalEntropyAt a f ∅ ε = 0 :=
  le_antisymm (slowTopologicalEntropyAt_le_iff.mpr fun _ _ hpos ↦ by
    simp [metricSepMaxcard_empty] at hpos) bot_le

@[simp] lemma slowTopologicalEntropy_empty (a : ℝ → ℕ → ℝ) (f : X → X) :
    slowTopologicalEntropy a f ∅ = 0 := by simp [slowTopologicalEntropy]

/-- For the identity map on a compact subset `Z`, the polynomial slow topological entropy is `0`.
-/
theorem slowTopologicalEntropy_polyScale_id_of_isCompact {Z : Set X} (hZ : IsCompact Z) :
    slowTopologicalEntropy polyScale (id : X → X) Z = 0 := by
  rw [slowTopologicalEntropy]
  refine le_antisymm (iSup₂_le fun ε hε ↦ ?_) bot_le
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hZ.totallyBounded (ε / 2) (half_pos hε)
  have hbound : ∀ n : ℕ, (metricSepMaxcard (id : X → X) Z n ε : ℝ≥0∞) ≤
      (ht_fin.toFinset.card : ℝ≥0∞) := fun n ↦ by
    have hcard_le : metricSepMaxcard (id : X → X) Z n ε ≤ (ht_fin.toFinset.card : ℕ∞) :=
      iSup₂_le fun s hs ↦ by
        have hspan : IsMetricSpanning (id : X → X) Z n (ε / 2) (ht_fin.toFinset : Set X) :=
          fun y hy ↦ by
            obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
            exact ⟨z, ht_fin.mem_toFinset.mpr hz, fun _ _ ↦ by simpa using Metric.mem_ball.mp hyz⟩
        exact (card_le_metricSepMaxcard' hs).trans
          ((metricSepMaxcard_le_metricSpanMincard_half id Z n hε).trans
            (iInf₂_le ht_fin.toFinset hspan))
    exact_mod_cast hcard_le
  have hfin : limsup (fun n : ℕ ↦
      (metricSepMaxcard (id : X → X) Z n ε : ℝ≥0∞) / ENNReal.ofReal (polyScale 0 n)) atTop < ⊤ :=
    lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun n ↦ by simpa [polyScale] using hbound n))
      (ENNReal.natCast_lt_top ht_fin.toFinset.card)
  simpa using slowTopologicalEntropyAt_le_of_limsup_lt_top isSlowEntropyScale_polyScale le_rfl hfin

end SlowEntropyDefs

section LinearComplexity

open SymbolicDynamics.FullShift

private lemma biComplexity_top_bool (n : ℕ) : (⊤ : Subshift Bool ℤ).biComplexity n = 2 ^ n := by
  rw [Subshift.biComplexity_def]
  have hinj : Function.Injective (List.ofFn : (Fin n → Bool) → List Bool) := fun f g h ↦
    funext fun i ↦ by
      have hi : (List.ofFn f)[i.1]'(by simp) = (List.ofFn g)[i.1]'(by simp) := by simp [h]
      simpa using hi
  have himg : (⊤ : Subshift Bool ℤ).biLanguageOfLength n =
      Set.range (List.ofFn : (Fin n → Bool) → List Bool) := by
    ext u; rw [Subshift.mem_biLanguageOfLength_iff_zero, Set.mem_range]
    constructor
    · rintro ⟨x, -, hx⟩
      exact ⟨fun k : Fin n ↦ x (k : ℤ), hx ▸ List.ext_getElem (by simp) fun _ _ _ ↦ by
        simp [InfiniteWord.getElem_biSlice]⟩
    · rintro ⟨f, rfl⟩
      refine ⟨fun z : ℤ ↦ if hz : 0 ≤ z ∧ z < n then f ⟨z.toNat, by omega⟩ else false, trivial, ?_⟩
      refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
      simp only [InfiniteWord.getElem_biSlice, zero_add, List.getElem_ofFn]
      have hk' : k < n := by simpa using hk
      rw [dite_eq_left ⟨Int.natCast_nonneg k, Int.ofNat_lt.mpr hk'⟩]; simp
  rw [himg, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- A two-sided subshift `Y : Subshift A ℤ` has linear complexity if `limsup_n p_Y(n) / n < ∞`. -/
@[expose] def HasLinearComplexity {A : Type*} [TopologicalSpace A] (Y : Subshift A ℤ) : Prop :=
  limsup (fun n : ℕ ↦ (Y.biComplexity n : ℝ≥0∞) / (n : ℝ≥0∞)) atTop < ⊤

/-- Characterization of `PaperLib.Dynamics.HasLinearComplexity`. -/
lemma hasLinearComplexity_iff {A : Type*} [TopologicalSpace A]
    {Y : Subshift A ℤ} :
    HasLinearComplexity Y ↔
      limsup (fun n : ℕ ↦ (Y.biComplexity n : ℝ≥0∞) / (n : ℝ≥0∞)) atTop < ⊤ := Iff.rfl

/-- Linear complexity of a two-sided subshift is equivalent to a uniform linear upper bound
`p_Y(n) ≤ C * n` for all `n ≥ 1`. -/
theorem hasLinearComplexity_iff_exists_bound {A : Type*} [TopologicalSpace A]
    {Y : Subshift A ℤ} :
    HasLinearComplexity Y ↔ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (Y.biComplexity n : ℝ) ≤ C * (n : ℝ) := by
  constructor
  · intro hlin
    obtain ⟨M, hM_lt, _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlin
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Filter.eventually_lt_of_limsup_lt hM_lt (by isBoundedDefault))
    let B : ℕ := (Finset.range N).sup fun k ↦ Y.biComplexity k
    refine ⟨max (M : ℝ) (B : ℝ), fun n hn ↦ ?_⟩
    by_cases hltN : n < N
    · have hleB : (Y.biComplexity n : ℝ) ≤ (B : ℝ) := by
        exact_mod_cast Finset.le_sup (f := fun k ↦ Y.biComplexity k) (Finset.mem_range.mpr hltN)
      calc (Y.biComplexity n : ℝ) ≤ (B : ℝ) * 1 := by linarith
        _ ≤ max (M : ℝ) (B : ℝ) * (n : ℝ) := mul_le_mul (le_max_right _ _)
          (Nat.one_le_cast.mpr hn) zero_le_one (le_trans (Nat.cast_nonneg B) (le_max_right _ _))
    · have hn_ne0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul := (ENNReal.div_le_iff_le_mul (Or.inl hn_ne0)
        (Or.inl (ENNReal.natCast_ne_top n))).mp (hN n (Nat.le_of_not_lt hltN)).le
      have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.natCast_ne_top n)) hmul
      simp only [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.coe_toReal] at hreal
      exact hreal.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n))
  · rintro ⟨C, hC⟩
    rw [hasLinearComplexity_iff]
    refine lt_of_le_of_lt (limsup_le_of_le (a := ENNReal.ofReal (max C 0))
      (by isBoundedDefault) ?_) ENNReal.ofReal_lt_top
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine (ENNReal.div_le_iff_le_mul (Or.inl hn_ne0) (Or.inl (ENNReal.natCast_ne_top n))).mpr ?_
    have hle : (Y.biComplexity n : ℝ) ≤ max C 0 * (n : ℝ) :=
      (hC n hn).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg n))
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (le_max_right C 0)]
    exact ENNReal.ofReal_le_ofReal hle

/-- Positive witness for `PaperLib.Dynamics.HasLinearComplexity`: the constant subshift on
`Bool`. -/
theorem hasLinearComplexity_hull_const_false :
    HasLinearComplexity (Subshift.hull ({fun _ : ℤ ↦ false} : Set (ℤ → Bool))) := by
  rw [hasLinearComplexity_iff_exists_bound]
  refine ⟨1, fun n hn ↦ ?_⟩
  have hsub : (Subshift.hull ({fun _ : ℤ ↦ false} : Set (ℤ → Bool))).biLanguageOfLength n ⊆
      {List.replicate n false} := fun u hu ↦ by
    rw [Subshift.biLanguageOfLength_hull_singleton, InfiniteWord.mem_biLanguageOfLength_iff] at hu
    obtain ⟨_, rfl⟩ := hu
    exact Set.mem_singleton_iff.mpr <|
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp [InfiniteWord.getElem_biSlice]
  have hcard : (Subshift.hull ({fun _ : ℤ ↦ false} : Set (ℤ → Bool))).biComplexity n ≤ 1 := by
    rw [Subshift.biComplexity_def]
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)
  have h1 : ((Subshift.hull ({fun _ : ℤ ↦ false} : Set (ℤ → Bool))).biComplexity n : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  have h1n : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  linarith

/-- Negative witness for `PaperLib.Dynamics.HasLinearComplexity`: the full two-sided shift on
`Bool`. -/
theorem not_hasLinearComplexity_top_bool : ¬ HasLinearComplexity (⊤ : Subshift Bool ℤ) := by
  rw [hasLinearComplexity_iff_exists_bound]
  rintro ⟨C, hC⟩
  have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n / (n : ℝ)) atTop atTop := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    refine ((tendsto_exp_mul_div_rpow_atTop 1 (Real.log 2) hlog2).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [Function.comp_apply, Real.rpow_one, ← Real.rpow_def_of_pos zero_lt_two, Real.rpow_natCast]
  obtain ⟨n, hn1, hgt⟩ :=
    ((eventually_ge_atTop 1).and (htend.eventually (eventually_gt_atTop C))).exists
  have hle := hC n hn1
  rw [biComplexity_top_bool n, Nat.cast_pow, Nat.cast_ofNat] at hle
  exact not_lt_of_ge ((div_le_iff₀ (Nat.cast_pos.mpr hn1)).mpr hle) hgt

end LinearComplexity

/-! ### 4. Topological Conjugacy Invariance -/

section ConjugacyInvariance

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

private lemma semiconj_iterate_subtype {f : X → X} {g : Y → Y} {Z₁ : Set X} {Z₂ : Set Y}
    (hf : MapsTo f Z₁ Z₁) (h : Z₁ ≃ₜ Z₂) (hconj : ∀ x : Z₁, (h ⟨f x, hf x.2⟩ : Y) = g (h x)) :
    ∀ (k : ℕ) (x : Z₁), (h ⟨f^[k] x, hf.iterate k x.2⟩ : Y) = g^[k] (h x)
  | 0, _ => rfl
  | k + 1, x => by
    have hstep := hconj ⟨f^[k] x, hf.iterate k x.2⟩
    simp only [Function.iterate_succ_apply'] at hstep ⊢
    rw [hstep, semiconj_iterate_subtype hf h hconj k x]

private lemma slowTopologicalEntropy_le_of_homeomorph (a : ℝ → ℕ → ℝ) {f : X → X} {g : Y → Y}
    {Z₁ : Set X} {Z₂ : Set Y} (hZ₂ : IsCompact Z₂) (hf : MapsTo f Z₁ Z₁) (h : Z₁ ≃ₜ Z₂)
    (hconj : ∀ x : Z₁, (h ⟨f x, hf x.2⟩ : Y) = g (h x)) :
    slowTopologicalEntropy a f Z₁ ≤ slowTopologicalEntropy a g Z₂ := by
  classical
  have _ : CompactSpace Z₂ := isCompact_iff_compactSpace.mp hZ₂
  have huc : UniformContinuous h.symm :=
    CompactSpace.uniformContinuous_of_continuous h.symm.continuous
  rw [slowTopologicalEntropy]
  refine iSup₂_le fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  have hsep_le : ∀ n : ℕ, metricSepMaxcard f Z₁ n ε ≤ metricSepMaxcard g Z₂ n δ := fun n ↦
    iSup₂_le fun s hs ↦ by
      let φ : {x : X // x ∈ s} → Y := fun x ↦ (h ⟨x.1, hs.1 x.2⟩ : Y)
      have hφ_inj : Function.Injective φ := fun x y hxy ↦
        Subtype.ext (congrArg (Subtype.val : Z₁ → X) (h.injective (Subtype.ext hxy)))
      let t : Finset Y := s.attach.image φ
      have ht_sep : IsMetricSeparated g Z₂ n δ t := by
        rw [Finset.coe_image]
        refine ⟨?_, ?_⟩
        · rintro _ ⟨x, -, rfl⟩; exact (h ⟨x.1, hs.1 x.2⟩).2
        · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
          obtain ⟨k, hk, hge⟩ := hs.2 x.2 y.2 fun heq ↦ hne (congrArg φ (Subtype.ext heq))
          refine ⟨k, hk, ?_⟩
          by_contra! hlt
          have hlt_sub : dist (h ⟨f^[k] x.1, hf.iterate k (hs.1 x.2)⟩)
              (h ⟨f^[k] y.1, hf.iterate k (hs.1 y.2)⟩) < δ := by
            change dist (h ⟨f^[k] x.1, hf.iterate k (hs.1 x.2)⟩ : Y)
              (h ⟨f^[k] y.1, hf.iterate k (hs.1 y.2)⟩ : Y) < δ
            rw [semiconj_iterate_subtype hf h hconj k ⟨x.1, hs.1 x.2⟩,
              semiconj_iterate_subtype hf h hconj k ⟨y.1, hs.1 y.2⟩]
            exact hlt
          have hback := hdist hlt_sub
          rw [h.symm_apply_apply, h.symm_apply_apply] at hback
          exact hge.not_gt hback
      have hcard : t.card = s.card := by
        rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_attach]
      exact hcard ▸ card_le_metricSepMaxcard' ht_sep
  refine le_trans ?_ (le_iSup₂_of_le δ hδ le_rfl)
  exact slowTopologicalEntropyAt_le_iff.mpr fun _ hχ hpos ↦
    ofReal_le_slowTopologicalEntropyAt hχ <| hpos.trans_le <|
      limsup_le_limsup (Eventually.of_forall fun n ↦
        ENNReal.div_le_div_right (ENat.toENNReal_mono (hsep_le n)) _)
        (by isBoundedDefault) (by isBoundedDefault)

/-- **Topological conjugacy invariance of slow topological entropy**: if `h : Z₁ ≃ₜ Z₂` is a
homeomorphism between compact invariant subsets `Z₁ ⊆ X` and `Z₂ ⊆ Y` intertwining `f` and `g`,
then `slowTopologicalEntropy a f Z₁ = slowTopologicalEntropy a g Z₂` for any scale `a`. -/
theorem slowTopologicalEntropy_eq_of_homeomorph (a : ℝ → ℕ → ℝ) {f : X → X} {g : Y → Y}
    {Z₁ : Set X} {Z₂ : Set Y} (hZ₁ : IsCompact Z₁) (hZ₂ : IsCompact Z₂)
    (hf : MapsTo f Z₁ Z₁) (hg : MapsTo g Z₂ Z₂) (h : Z₁ ≃ₜ Z₂)
    (hconj : ∀ x : Z₁, (h ⟨f x, hf x.2⟩ : Y) = g (h x)) :
    slowTopologicalEntropy a f Z₁ = slowTopologicalEntropy a g Z₂ := by
  have hconj_symm : ∀ y : Z₂, (h.symm ⟨g y, hg y.2⟩ : X) = f (h.symm y) := fun y ↦ by
    have h1 := hconj (h.symm y); rw [h.apply_symm_apply] at h1
    have h2 : h ⟨f (h.symm y), hf (h.symm y).2⟩ = ⟨g y, hg y.2⟩ := Subtype.ext h1
    simpa [h.symm_apply_apply] using (congrArg (fun z : Z₁ ↦ (z : X)) (congrArg h.symm h2)).symm
  exact le_antisymm (slowTopologicalEntropy_le_of_homeomorph a hZ₂ hf h hconj)
    (slowTopologicalEntropy_le_of_homeomorph a hZ₁ hg h.symm hconj_symm)

end ConjugacyInvariance

/-! ### 5. Expansive Single-Scale Theorem -/

section ExpansiveSingleScale

variable {X : Type*} [PseudoMetricSpace X]

private lemma zpow_mem_of_image_eq {f : X ≃ₜ X} {Z : Set X} (hZ : f '' Z = Z) :
    ∀ (m : ℤ) {x : X}, x ∈ Z → (f ^ m) x ∈ Z := by
  have hfwd : MapsTo (⇑f) Z Z := fun x hx ↦ hZ ▸ ⟨x, hx, rfl⟩
  have hbwd : MapsTo (⇑f.symm) Z Z := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hZ.symm.subset hy; simpa [f.symm_apply_apply] using hx
  intro m x hx
  cases m with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, homeomorph_zpow_natCast_eq_iterate]; exact hfwd.iterate k hx
  | negSucc k =>
    have hneg : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
    rw [hneg, ← homeomorph_symm_zpow_apply, homeomorph_zpow_natCast_eq_iterate]
    exact hbwd.iterate (k + 1) hx

variable [CompactSpace X]

/-- Finite-window separated-set domination for a two-sided `c`-expansive homeomorphism: for any
`ε ≤ c`, `η > 0`, and `f`-invariant subset `Z` (`f '' Z = Z`), there is `N : ℕ` such that
`metricSepMaxcard f Z n η ≤ strictMetricSepMaxcard f Z (n + 2 * N) ε` for all `n : ℕ`. -/
theorem exists_metricSepMaxcard_le_strictMetricSepMaxcard_add {f : X ≃ₜ X} {c ε η : ℝ}
    (hexp : IsTwoSidedExpansiveWith c f) (hε : ε ≤ c) (hη : 0 < η)
    {Z : Set X} (hZ : f '' Z = Z) :
    ∃ N : ℕ, ∀ n : ℕ,
      metricSepMaxcard f Z n η ≤ strictMetricSepMaxcard f Z (n + 2 * N) ε := by
  classical
  obtain ⟨N, hN⟩ := hexp.exists_dist_lt_of_forall_abs_le hε hη
  refine ⟨N, fun n ↦ iSup₂_le fun s hs ↦ ?_⟩
  let g : X → X := ⇑(f ^ (-(N : ℤ)))
  have himg_sep : IsStrictMetricSeparated f Z (n + 2 * N) ε (s.image g) := by
    rw [Finset.coe_image]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact zpow_mem_of_image_eq hZ (-(N : ℤ)) (hs.1 hx)
    · rintro _ ⟨x, hxs, rfl⟩ _ ⟨y, hys, rfl⟩ hne_g
      obtain ⟨j, hj, hge⟩ := hs.2 hxs hys fun hxy ↦ hne_g (congrArg g hxy)
      by_contra! hle
      have hlt : dist ((⇑f)^[j] x) ((⇑f)^[j] y) < η := hN _ _ fun m hm ↦ by
        obtain ⟨hm1, hm2⟩ := abs_le.mp hm
        let k : ℕ := (m + (j : ℤ) + (N : ℤ)).toNat
        have hk_eq : (k : ℤ) + -(N : ℤ) = m + (j : ℤ) := by omega
        have heval : ∀ z : X, (⇑f)^[k] (g z) = (f ^ m) ((⇑f)^[j] z) := fun z ↦ by
          rw [← homeomorph_zpow_natCast_eq_iterate, ← homeomorph_zpow_add_apply, hk_eq,
            homeomorph_zpow_add_apply, homeomorph_zpow_natCast_eq_iterate]
        rw [← heval x, ← heval y]; exact hle k (by omega)
      exact hge.not_gt hlt
  rw [← Finset.card_image_of_injective s (f ^ (-(N : ℤ))).injective]
  exact card_le_strictMetricSepMaxcard himg_sep

/-- **Expansive single-scale theorem (strict form)**: for a two-sided `c`-expansive
homeomorphism `f` on a compact pseudometric space, an `f`-invariant subset `Z` (`f '' Z = Z`), a
shift-invariant slow-entropy scale `a`, and any `0 < ε ≤ c`, slow topological entropy is computed at
the single strict scale `ε`. -/
theorem slowTopologicalEntropy_eq_strictSlowTopologicalEntropyAt_of_isTwoSidedExpansiveWith
    {f : X ≃ₜ X} {c ε : ℝ} (hexp : IsTwoSidedExpansiveWith c f) (hε0 : 0 < ε) (hεc : ε ≤ c)
    {Z : Set X} (hZ : f '' Z = Z) {a : ℝ → ℕ → ℝ} (ha : IsShiftInvariantScale a) :
    slowTopologicalEntropy a f Z = strictSlowTopologicalEntropyAt a f Z ε := by
  refine le_antisymm ?_ ((strictSlowTopologicalEntropyAt_le_slowTopologicalEntropyAt a f Z ε).trans
    (le_iSup₂_of_le ε hε0 le_rfl))
  rw [slowTopologicalEntropy]
  refine iSup₂_le fun η hη ↦ ?_
  obtain ⟨N, hN⟩ := exists_metricSepMaxcard_le_strictMetricSepMaxcard_add hexp hεc hη hZ
  refine slowTopologicalEntropyAt_le_iff.mpr fun χ hχ hpos ↦ ?_
  rcases eq_or_lt_of_le hχ with rfl | _
  · simp
  · by_contra! hlt
    have hfin : strictSlowTopologicalEntropyAt a f Z ε ≠ ⊤ := ne_top_of_lt (hlt.trans_le le_top)
    have hnn : 0 ≤ (strictSlowTopologicalEntropyAt a f Z ε).toReal := ENNReal.toReal_nonneg
    have htoReal_lt : (strictSlowTopologicalEntropyAt a f Z ε).toReal < χ :=
      ((ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hlt).trans_eq
        (ENNReal.toReal_ofReal hχ)
    let χ₁ : ℝ := ((strictSlowTopologicalEntropyAt a f Z ε).toReal + χ) / 2
    have hχ₁_nn : 0 ≤ χ₁ := by dsimp [χ₁]; linarith
    have hχ₁_lt : χ₁ < χ := by dsimp [χ₁]; linarith
    have hχ₁_gt : strictSlowTopologicalEntropyAt a f Z ε < ENNReal.ofReal χ₁ := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp [χ₁]; linarith)).mpr (by dsimp [χ₁]; linarith)
    have htop := limsup_div_ofReal_eq_top_of_shift
      (v := fun n ↦ (strictMetricSepMaxcard f Z n ε : ℝ≥0∞)) (k := 2 * N) ha.1 hχ hχ₁_nn
      (ha.2 (2 * N) χ₁ χ hχ₁_nn hχ₁_lt)
      (Eventually.of_forall fun n ↦ ENat.toENNReal_mono (hN n)) hpos
    exact hχ₁_gt.not_ge
      (ofReal_le_strictSlowTopologicalEntropyAt hχ₁_nn (htop ▸ ENNReal.zero_lt_top))

/-- **Expansive single-scale theorem**: for a two-sided `c`-expansive homeomorphism `f` on a
compact pseudometric space, an `f`-invariant subset `Z` (`f '' Z = Z`), a shift-invariant
slow-entropy scale `a`, and any `0 < ε ≤ c`, slow topological entropy is computed at the single
scale `ε`. -/
theorem slowTopologicalEntropy_eq_slowTopologicalEntropyAt_of_isTwoSidedExpansiveWith
    {f : X ≃ₜ X} {c ε : ℝ} (hexp : IsTwoSidedExpansiveWith c f) (hε0 : 0 < ε) (hεc : ε ≤ c)
    {Z : Set X} (hZ : f '' Z = Z) {a : ℝ → ℕ → ℝ} (ha : IsShiftInvariantScale a) :
    slowTopologicalEntropy a f Z = slowTopologicalEntropyAt a f Z ε := by
  refine le_antisymm ?_ (le_iSup₂_of_le ε hε0 le_rfl)
  rw [slowTopologicalEntropy_eq_strictSlowTopologicalEntropyAt_of_isTwoSidedExpansiveWith
    hexp hε0 hεc hZ ha]
  exact strictSlowTopologicalEntropyAt_le_slowTopologicalEntropyAt a f Z ε

private lemma limsup_strict_div_eq_top_of_limsup_div_eq_top {f : X ≃ₜ X} {c ε η : ℝ}
    (hexp : IsTwoSidedExpansiveWith c f) (hεc : ε ≤ c) (hη0 : 0 < η)
    {Z : Set X} (hZ : f '' Z = Z)
    (htop : limsup (fun n : ℕ ↦ (metricSepMaxcard f Z n η : ℝ≥0∞) / (n : ℝ≥0∞)) atTop = ⊤) :
    limsup (fun n : ℕ ↦ (strictMetricSepMaxcard f Z n ε : ℝ≥0∞) / (n : ℝ≥0∞)) atTop = ⊤ := by
  obtain ⟨N, hN⟩ := exists_metricSepMaxcard_le_strictMetricSepMaxcard_add hexp hεc hη0 hZ
  by_contra hne
  have hfin : limsup (fun n : ℕ ↦
      (strictMetricSepMaxcard f Z n ε : ℝ≥0∞) / (n : ℝ≥0∞)) atTop < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  rw [← limsup_add_nat_ennreal (fun n : ℕ ↦ (strictMetricSepMaxcard f Z n ε : ℝ≥0∞) / (n : ℝ≥0∞))
    (2 * N)] at hfin
  obtain ⟨M, hM_lt, _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hfin
  have hev : ∀ᶠ n : ℕ in atTop,
      (strictMetricSepMaxcard f Z (n + 2 * N) ε : ℝ≥0∞) / ((n + 2 * N : ℕ) : ℝ≥0∞) ≤ (M : ℝ≥0∞) :=
    (Filter.eventually_lt_of_limsup_lt hM_lt (by isBoundedDefault)).mono fun _ h ↦ h.le
  have hbdd : ∀ᶠ n : ℕ in atTop,
      (metricSepMaxcard f Z n η : ℝ≥0∞) / (n : ℝ≥0∞) ≤ (M : ℝ≥0∞) * ((1 + 2 * N : ℕ) : ℝ≥0∞) := by
    filter_upwards [eventually_ge_atTop 1, hev] with n hn hMn
    have hn_ne0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnm_ne0 : ((n + 2 * N : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul := (ENNReal.div_le_iff_le_mul (Or.inl hnm_ne0)
      (Or.inl (ENNReal.natCast_ne_top _))).mp hMn
    have hcast : ((n + 2 * N : ℕ) : ℝ≥0∞) ≤ ((1 + 2 * N : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞) := by
      exact_mod_cast (by nlinarith : n + 2 * N ≤ (1 + 2 * N) * n)
    refine (ENNReal.div_le_iff_le_mul (Or.inl hn_ne0) (Or.inl (ENNReal.natCast_ne_top n))).mpr ?_
    calc (metricSepMaxcard f Z n η : ℝ≥0∞)
        ≤ (strictMetricSepMaxcard f Z (n + 2 * N) ε : ℝ≥0∞) := ENat.toENNReal_mono (hN n)
      _ ≤ (M : ℝ≥0∞) * ((n + 2 * N : ℕ) : ℝ≥0∞) := hmul
      _ ≤ (M : ℝ≥0∞) * (((1 + 2 * N : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞)) := by gcongr
      _ = (M : ℝ≥0∞) * ((1 + 2 * N : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞) := by rw [mul_assoc]
  have hle := limsup_le_of_le (by isBoundedDefault) hbdd
  rw [htop] at hle
  exact (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.natCast_lt_top _)).not_ge hle

/-- For a two-sided `c`-expansive homeomorphism `f` on a compact pseudometric space and
`f`-invariant `Z` (`f '' Z = Z`), divergence of `limsup_n s_n(f, Z, ε) / n = ⊤` is independent of
`ε ∈ (0, c]`. -/
theorem limsup_metricSepMaxcard_div_eq_top_iff_of_isTwoSidedExpansiveWith
    {f : X ≃ₜ X} {c ε η : ℝ} (hexp : IsTwoSidedExpansiveWith c f)
    (hε0 : 0 < ε) (hεc : ε ≤ c) (hη0 : 0 < η) (hηc : η ≤ c)
    {Z : Set X} (hZ : f '' Z = Z) :
    limsup (fun n : ℕ ↦ (metricSepMaxcard f Z n ε : ℝ≥0∞) / (n : ℝ≥0∞)) atTop = ⊤ ↔
      limsup (fun n : ℕ ↦ (metricSepMaxcard f Z n η : ℝ≥0∞) / (n : ℝ≥0∞)) atTop = ⊤ :=
  ⟨fun h ↦ top_unique <| (limsup_strict_div_eq_top_of_limsup_div_eq_top hexp hηc hε0 hZ h) ▸
      limsup_le_limsup (Eventually.of_forall fun n ↦ ENNReal.div_le_div_right
        (ENat.toENNReal_mono (strictMetricSepMaxcard_le_metricSepMaxcard f Z n η)) _)
        (by isBoundedDefault) (by isBoundedDefault),
    fun h ↦ top_unique <| (limsup_strict_div_eq_top_of_limsup_div_eq_top hexp hεc hη0 hZ h) ▸
      limsup_le_limsup (Eventually.of_forall fun n ↦ ENNReal.div_le_div_right
        (ENat.toENNReal_mono (strictMetricSepMaxcard_le_metricSepMaxcard f Z n ε)) _)
        (by isBoundedDefault) (by isBoundedDefault)⟩

/-- Strict separated version of `limsup_metricSepMaxcard_div_eq_top_iff_of_isTwoSidedExpansiveWith`:
for `ε, η ∈ (0, c]`, `limsup_n strictMetricSepMaxcard f Z n ε / n = ⊤` is independent of scale
and agrees with the non-strict version. -/
theorem limsup_strictMetricSepMaxcard_div_eq_top_iff_of_isTwoSidedExpansiveWith
    {f : X ≃ₜ X} {c ε η : ℝ} (hexp : IsTwoSidedExpansiveWith c f)
    (hε0 : 0 < ε) (hεc : ε ≤ c) (hη0 : 0 < η) (hηc : η ≤ c)
    {Z : Set X} (hZ : f '' Z = Z) :
    limsup (fun n : ℕ ↦ (strictMetricSepMaxcard f Z n ε : ℝ≥0∞) / (n : ℝ≥0∞)) atTop = ⊤ ↔
      limsup (fun n : ℕ ↦ (metricSepMaxcard f Z n η : ℝ≥0∞) / (n : ℝ≥0∞)) atTop = ⊤ :=
  ⟨fun h ↦ (limsup_metricSepMaxcard_div_eq_top_iff_of_isTwoSidedExpansiveWith
      hexp hε0 hεc hη0 hηc hZ).mp <|
      top_unique <| h ▸ limsup_le_limsup (Eventually.of_forall fun n ↦ ENNReal.div_le_div_right
        (ENat.toENNReal_mono (strictMetricSepMaxcard_le_metricSepMaxcard f Z n ε)) _)
        (by isBoundedDefault) (by isBoundedDefault),
    limsup_strict_div_eq_top_of_limsup_div_eq_top hexp hεc hη0 hZ⟩

end ExpansiveSingleScale

/-! ### 6. Entropy Upper Bound and Symbolic Complexity Bridges -/

section EntropyUpperBound

variable {X : Type*} [PseudoMetricSpace X]

/-- Any dynamical system with finite topological entropy `coverEntropy f Z < ⊤` has stretched-
exponential slow topological entropy at most `1`. -/
theorem slowTopologicalEntropy_stretchedExpScale_le_one_of_coverEntropy_lt_top {f : X → X}
    {Z : Set X} (hfin : coverEntropy f Z < ⊤) :
    slowTopologicalEntropy stretchedExpScale f Z ≤ 1 := by
  obtain ⟨a, ha_lt⟩ : ∃ a : ℝ, coverEntropy f Z < (a : EReal) := by
    cases h : coverEntropy f Z with
    | bot => exact ⟨0, by simp⟩
    | coe r => exact ⟨r + 1, by exact_mod_cast lt_add_one r⟩
    | top => exact absurd h hfin.ne
  rw [slowTopologicalEntropy]
  refine iSup₂_le fun ε hε ↦ ?_
  have hexp_lt : expGrowthSup (fun n ↦ (metricSepMaxcard f Z n ε : ℝ≥0∞)) < (a : EReal) := by
    refine lt_of_le_of_lt ?_ ha_lt
    rw [coverEntropy_eq_sSup_metricSep, sSup_image]; exact le_iSup₂_of_le ε hε le_rfl
  have hev_le : ∀ᶠ n : ℕ in atTop,
      (metricSepMaxcard f Z n ε : ℝ≥0∞) ≤ EReal.exp ((a : EReal) * n) :=
    ExpGrowth.eventually_le_exp hexp_lt
  refine slowTopologicalEntropyAt_le_iff.mpr fun χ _ hpos ↦ ?_
  rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
  by_contra! hgt
  have hχ_gt1 : 1 < χ := lt_of_ofReal_lt_ofReal hgt
  have hzero : Tendsto (fun n : ℕ ↦
      Real.exp (a * (n : ℝ)) / stretchedExpScale χ n) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ χ) atTop atTop :=
      (tendsto_rpow_atTop (zero_lt_one.trans hχ_gt1)).comp tendsto_natCast_atTop_atTop
    have hrat : Tendsto (fun n : ℕ ↦ a * (n : ℝ) ^ (1 - χ) - 1) atTop (𝓝 (-1)) := by
      have hneg : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - χ)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (sub_pos.mpr hχ_gt1)).comp tendsto_natCast_atTop_atTop).congr
          fun _ ↦ by simp only [Function.comp_apply, neg_sub]
      simpa only [mul_zero, zero_sub] using (tendsto_const_nhds.mul hneg).sub tendsto_const_nhds
    have hdiff : Tendsto (fun n : ℕ ↦ a * (n : ℝ) - (n : ℝ) ^ χ) atTop atBot := by
      refine (hpow.atTop_mul_neg (by norm_num : (-1 : ℝ) < 0) hrat).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [mul_sub, mul_one, mul_left_comm, ← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_one]
    refine (Real.tendsto_exp_atBot.comp hdiff).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Function.comp_apply, stretchedExpScale, max_eq_left (Nat.one_le_cast.mpr hn),
      Real.exp_sub]
  have hzero_enn : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (Real.exp (a * (n : ℝ)) / stretchedExpScale χ n)) atTop (𝓝 0) := by
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hzero
    rw [ENNReal.ofReal_zero] at hcomp; exact hcomp
  have hle_zero : limsup (fun n : ℕ ↦
      (metricSepMaxcard f Z n ε : ℝ≥0∞) / ENNReal.ofReal (stretchedExpScale χ n)) atTop ≤ 0 := by
    rw [← hzero_enn.limsup_eq]
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hev_le] with n hn
    have hexp_eq : EReal.exp ((a : EReal) * (n : EReal)) =
        ENNReal.ofReal (Real.exp (a * (n : ℝ))) := by
      rw [show (n : EReal) = ((n : ℝ) : EReal) from rfl, ← EReal.coe_mul, EReal.exp_coe]
    rw [ENNReal.ofReal_div_of_pos (stretchedExpScale_pos χ n)]
    exact ENNReal.div_le_div_right (hexp_eq ▸ hn) _
  exact hpos.not_ge hle_zero

/-- Zero topological entropy `coverEntropy f Z = 0` implies stretched-exponential slow topological
entropy at most `1`. -/
theorem slowTopologicalEntropy_stretchedExpScale_le_one_of_coverEntropy_eq_zero {f : X → X}
    {Z : Set X} (h0 : coverEntropy f Z = 0) :
    slowTopologicalEntropy stretchedExpScale f Z ≤ 1 :=
  slowTopologicalEntropy_stretchedExpScale_le_one_of_coverEntropy_lt_top (h0 ▸ EReal.zero_lt_top)

end EntropyUpperBound

section SymbolicComplexityBridge

open SymbolicDynamics.FullShift

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]

attribute [local instance] twoSidedShiftMetricSpace

private lemma dist_eq_one_of_zero_ne {x y : ℤ → A} (hxy : x 0 ≠ y 0) : dist x y = 1 := by
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  let φ : (ℤ → A) → (ℕ → A) := fun z m ↦ z (intNatEquiv.symm m)
  have h0 : φ x 0 ≠ φ y 0 := by simpa only [φ, intNatEquiv_symm_zero] using hxy
  have hne : φ x ≠ φ y := fun h ↦ h0 (congrFun h 0)
  have hfd : PiNat.firstDiff (φ x) (φ y) = 0 := by
    by_contra hpos
    exact h0 (PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero hpos))
  change dist (φ x) (φ y) = 1
  rw [PiNat.dist_eq_of_ne hne, hfd, pow_zero]

/-- On `ℤ → A` with `Dynamics.twoSidedShiftMetricSpace A`, the factor complexity `Z.biComplexity n`
of any two-sided subshift `Z` over a finite discrete alphabet is bounded above by
`strictMetricSepMaxcard (twoSidedShift A) Z n ε` for every `ε < 1`. -/
theorem biComplexity_le_strictMetricSepMaxcard [Finite A] (Z : Subshift A ℤ) (n : ℕ)
    {ε : ℝ} (hε : ε < 1) :
    (Z.biComplexity n : ℕ∞) ≤
      strictMetricSepMaxcard (twoSidedShift A) (Z : Set (ℤ → A)) n ε := by
  classical
  have hfin : (Z.biLanguageOfLength n).Finite := Z.biLanguageOfLength_finite n
  choose witness hw_mem hw_slice using fun u : Z.biLanguageOfLength n ↦
    Subshift.mem_biLanguageOfLength_iff_zero.mp u.2
  let fEmbed : {x : List A // x ∈ hfin.toFinset} ↪ Z.biLanguageOfLength n :=
    ⟨fun u ↦ ⟨u.1, hfin.mem_toFinset.mp u.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Z.biLanguageOfLength n → List A) h)⟩
  let L : Finset (Z.biLanguageOfLength n) := hfin.toFinset.attach.map fEmbed
  have hL_card : L.card = Z.biComplexity n := by
    rw [Finset.card_map, Finset.card_attach, Subshift.biComplexity_def,
      Set.ncard_eq_toFinset_card _ hfin]
  have hw_inj : Function.Injective witness := fun u v huv ↦ Subtype.ext <| by
    rw [← hw_slice u, ← hw_slice v, huv]
  let S : Finset (ℤ → A) := L.image witness
  have hS_sep : IsStrictMetricSeparated (twoSidedShift A) (Z : Set (ℤ → A)) n ε S := by
    rw [Finset.coe_image]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨u, -, rfl⟩; exact hw_mem u
    · rintro _ ⟨u, -, rfl⟩ _ ⟨v, -, rfl⟩ hne
      have huv_ne : u.1 ≠ v.1 := fun heq ↦ hne (congrArg witness (Subtype.ext heq))
      have hex : ∃ k < n, witness u (k : ℤ) ≠ witness v (k : ℤ) := by
        by_contra! hall; apply huv_ne; rw [← hw_slice u, ← hw_slice v]
        refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
        have hkn : k < n := by simpa [InfiniteWord.length_biSlice] using hk
        simpa [InfiniteWord.getElem_biSlice] using hall k hkn
      obtain ⟨k, hkn, hk_ne⟩ := hex
      refine ⟨k, hkn, ?_⟩
      have h0 : ((⇑(twoSidedShift A))^[k] (witness u)) 0 ≠
          ((⇑(twoSidedShift A))^[k] (witness v)) 0 := by
        simpa [twoSidedShift_iterate_apply] using hk_ne
      rw [dist_eq_one_of_zero_ne h0]; exact hε
  have hS_card : S.card = Z.biComplexity n := by
    rw [Finset.card_image_of_injective _ hw_inj, hL_card]
  exact hS_card ▸ card_le_strictMetricSepMaxcard hS_sep

private lemma real_log_natCast_nonneg (m : ℕ) : 0 ≤ Real.log (m : ℝ) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm))

private lemma ofReal_le_slowTopologicalEntropy_of_subseq_biComplexity [Finite A]
    (a : ℝ → ℕ → ℝ) (Z : Subshift A ℤ) {χ : ℝ} (hχ : 0 ≤ χ)
    (ha_pos : ∀ n : ℕ, 0 < a χ n) {u : ℕ → ℕ} (hu_mono : StrictMono u)
    (hev : ∀ᶠ j : ℕ in atTop, a χ (u j) ≤ (Z.biComplexity (u j) : ℝ)) :
    ENNReal.ofReal χ ≤ slowTopologicalEntropy a (twoSidedShift A) (Z : Set (ℤ → A)) := by
  have hev_one : ∀ᶠ j : ℕ in atTop,
      (1 : ℝ≥0∞) ≤ (metricSepMaxcard (twoSidedShift A) (Z : Set (ℤ → A)) (u j) (1 / 2) : ℝ≥0∞) /
        ENNReal.ofReal (a χ (u j)) := by
    filter_upwards [hev] with j hj
    have hsep_ge : (Z.biComplexity (u j) : ℝ≥0∞) ≤
        (metricSepMaxcard (twoSidedShift A) (Z : Set (ℤ → A)) (u j) (1 / 2) : ℝ≥0∞) := by
      have h1 := (biComplexity_le_strictMetricSepMaxcard Z (u j) (by norm_num)).trans
        (strictMetricSepMaxcard_le_metricSepMaxcard (twoSidedShift A) (Z : Set (ℤ → A))
          (u j) (1 / 2))
      exact_mod_cast h1
    have hpos_scale : ENNReal.ofReal (a χ (u j)) ≠ 0 := (ENNReal.ofReal_pos.mpr (ha_pos (u j))).ne'
    refine (ENNReal.le_div_iff_mul_le (Or.inl hpos_scale) (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
    rw [one_mul]
    exact (ENNReal.ofReal_le_ofReal hj).trans (by simpa [ENNReal.ofReal_natCast] using hsep_ge)
  have hfreq : ∃ᶠ n : ℕ in atTop,
      (1 : ℝ≥0∞) ≤ (metricSepMaxcard (twoSidedShift A) (Z : Set (ℤ → A)) n (1 / 2) : ℝ≥0∞) /
        ENNReal.ofReal (a χ n) := by
    rw [Filter.frequently_atTop]; intro N
    obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp hev_one
    exact ⟨u (max j₀ N), (le_max_right j₀ N).trans (hu_mono.id_le _), hj₀ _ (le_max_left j₀ N)⟩
  have hpos : 0 < limsup (fun n : ℕ ↦
      (metricSepMaxcard (twoSidedShift A) (Z : Set (ℤ → A)) n (1 / 2) : ℝ≥0∞) /
        ENNReal.ofReal (a χ n)) atTop :=
    zero_lt_one.trans_le (Filter.le_limsup_of_frequently_le hfreq (by isBoundedDefault))
  exact (ofReal_le_slowTopologicalEntropyAt hχ hpos).trans
    (le_iSup₂_of_le (1 / 2 : ℝ) (by norm_num) le_rfl)

/-- If a subshift `Z` over a finite discrete alphabet realizes every polynomial complexity exponent
`γ ≥ 1` along subsequences, then its polynomial slow topological entropy is `⊤`. -/
theorem slowTopologicalEntropy_polyScale_eq_top_of_subshift_oscillation [Finite A]
    (Z : Subshift A ℤ)
    (hosc : ∀ γ : ℝ, 1 ≤ γ → ∃ u : ℕ → ℕ, StrictMono u ∧
      Tendsto (fun j ↦ Real.log (Z.biComplexity (u j) : ℝ) / Real.log (u j : ℝ))
        atTop (𝓝 γ)) :
    slowTopologicalEntropy polyScale (twoSidedShift A) (Z : Set (ℤ → A)) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun χ ↦ ?_
  have hχ0 : (0 : ℝ) ≤ (χ : ℝ) := NNReal.coe_nonneg χ
  obtain ⟨u, hu_mono, hu_tend⟩ := hosc (max ((χ : ℝ) + 1) 1) (le_max_right _ _)
  have hχ_lt : (χ : ℝ) < max ((χ : ℝ) + 1) 1 :=
    lt_of_lt_of_le (lt_add_one (χ : ℝ)) (le_max_left _ _)
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ofReal_le_slowTopologicalEntropy_of_subseq_biComplexity polyScale Z hχ0
    (polyScale_pos (χ : ℝ)) hu_mono ?_
  filter_upwards [hu_mono.tendsto_atTop.eventually (eventually_ge_atTop 2),
    hu_tend.eventually (lt_mem_nhds hχ_lt)] with j hj2 hjgt
  have huj_gt1 : (1 : ℝ) < (u j : ℝ) := by exact_mod_cast (by omega : 1 < u j)
  have hlog_pos : 0 < Real.log (u j : ℝ) := Real.log_pos huj_gt1
  have hmul : (χ : ℝ) * Real.log (u j : ℝ) < Real.log (Z.biComplexity (u j) : ℝ) :=
    (lt_div_iff₀ hlog_pos).mp hjgt
  have hlog_comp_pos : 0 < Real.log (Z.biComplexity (u j) : ℝ) :=
    lt_of_le_of_lt (mul_nonneg hχ0 hlog_pos.le) hmul
  have hcomp_pos : (0 : ℝ) < (Z.biComplexity (u j) : ℝ) := by
    by_contra hle
    have h0 : Z.biComplexity (u j) = 0 := by
      exact_mod_cast le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    rw [h0, Nat.cast_zero, Real.log_zero] at hlog_comp_pos; exact lt_irrefl 0 hlog_comp_pos
  rw [polyScale, max_eq_left huj_gt1.le, Real.rpow_def_of_pos (zero_lt_one.trans huj_gt1),
    mul_comm]
  exact ((Real.exp_lt_exp.mpr hmul).trans_eq (Real.exp_log hcomp_pos)).le

/-- If a subshift `Z` over a finite discrete alphabet realizes every stretched-exponential
complexity exponent `γ ∈ (0, 1)` along subsequences, then its stretched-exponential slow
topological entropy is at least `1`. -/
theorem one_le_slowTopologicalEntropy_stretchedExpScale_of_subshift_oscillation [Finite A]
    (Z : Subshift A ℤ)
    (hosc : ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ u : ℕ → ℕ, StrictMono u ∧
      Tendsto (fun j ↦ Real.log (Real.log (Z.biComplexity (u j) : ℝ)) / Real.log (u j : ℝ))
        atTop (𝓝 γ)) :
    1 ≤ slowTopologicalEntropy stretchedExpScale (twoSidedShift A) (Z : Set (ℤ → A)) := by
  suffices hforall : ∀ χ ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal χ ≤
        slowTopologicalEntropy stretchedExpScale (twoSidedShift A) (Z : Set (ℤ → A)) by
    by_contra! hlt
    have hfin : slowTopologicalEntropy stretchedExpScale (twoSidedShift A) (Z : Set (ℤ → A)) ≠ ⊤ :=
      ne_top_of_lt (hlt.trans_le le_top)
    have hnn : 0 ≤ (slowTopologicalEntropy stretchedExpScale (twoSidedShift A)
        (Z : Set (ℤ → A))).toReal := ENNReal.toReal_nonneg
    have htoReal_lt :
        (slowTopologicalEntropy stretchedExpScale (twoSidedShift A) (Z : Set (ℤ → A))).toReal < 1 :=
      by simpa using (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).mpr hlt
    let χ : ℝ := ((slowTopologicalEntropy stretchedExpScale (twoSidedShift A)
      (Z : Set (ℤ → A))).toReal + 1) / 2
    have hχ_mem : χ ∈ Set.Ioo (0 : ℝ) 1 := by dsimp [χ]; constructor <;> linarith
    have hgt : slowTopologicalEntropy stretchedExpScale (twoSidedShift A) (Z : Set (ℤ → A)) <
        ENNReal.ofReal χ := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff hχ_mem.1).mpr (by dsimp [χ]; linarith)
    exact hgt.not_ge (hforall χ hχ_mem)
  intro χ hχ
  obtain ⟨u, hu_mono, hu_tend⟩ := hosc ((χ + 1) / 2) ⟨by linarith [hχ.1], by linarith [hχ.2]⟩
  refine ofReal_le_slowTopologicalEntropy_of_subseq_biComplexity stretchedExpScale Z hχ.1.le
    (stretchedExpScale_pos χ) hu_mono ?_
  filter_upwards [hu_mono.tendsto_atTop.eventually (eventually_ge_atTop 2),
    hu_tend.eventually (lt_mem_nhds (by linarith [hχ.2] : χ < (χ + 1) / 2))] with j hj2 hjgt
  have huj_gt1 : (1 : ℝ) < (u j : ℝ) := by exact_mod_cast (by omega : 1 < u j)
  have hlog_pos : 0 < Real.log (u j : ℝ) := Real.log_pos huj_gt1
  have hmul : χ * Real.log (u j : ℝ) < Real.log (Real.log (Z.biComplexity (u j) : ℝ)) :=
    (lt_div_iff₀ hlog_pos).mp hjgt
  have hloglog_pos : 0 < Real.log (Real.log (Z.biComplexity (u j) : ℝ)) :=
    (mul_pos hχ.1 hlog_pos).trans hmul
  have hlog_comp_pos : 0 < Real.log (Z.biComplexity (u j) : ℝ) :=
    lt_of_le_of_ne (real_log_natCast_nonneg (Z.biComplexity (u j))) fun heq ↦ by
      rw [← heq, Real.log_zero] at hloglog_pos; exact lt_irrefl 0 hloglog_pos
  have hcomp_pos : (0 : ℝ) < (Z.biComplexity (u j) : ℝ) := by
    by_contra hle
    have h0 : Z.biComplexity (u j) = 0 := by
      exact_mod_cast le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    rw [h0, Nat.cast_zero, Real.log_zero] at hlog_comp_pos; exact lt_irrefl 0 hlog_comp_pos
  have hpow_lt : (u j : ℝ) ^ χ < Real.log (Z.biComplexity (u j) : ℝ) := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans huj_gt1), mul_comm]
    exact (Real.exp_lt_exp.mpr hmul).trans_eq (Real.exp_log hlog_comp_pos)
  rw [stretchedExpScale, max_eq_left huj_gt1.le]
  exact ((Real.exp_lt_exp.mpr hpow_lt).trans_eq (Real.exp_log hcomp_pos)).le

/-- If a subshift `Z` over a finite discrete alphabet has superlinear factor complexity
`limsup_n Z.biComplexity n / n = ⊤`, then
`limsup_n strictMetricSepMaxcard (twoSidedShift A) Z n ε / n = ⊤` for every `ε < 1`. -/
theorem limsup_strictMetricSepMaxcard_div_eq_top_of_subshift [Finite A] (Z : Subshift A ℤ)
    (h : limsup (fun n : ℕ ↦ (Z.biComplexity n : ℝ≥0∞) / (n : ℝ≥0∞)) atTop = ⊤)
    {ε : ℝ} (hε : ε < 1) :
    limsup (fun n : ℕ ↦
      (strictMetricSepMaxcard (twoSidedShift A) (Z : Set (ℤ → A)) n ε : ℝ≥0∞) / (n : ℝ≥0∞))
        atTop = ⊤ :=
  top_unique <| h ▸ limsup_le_limsup (Eventually.of_forall fun n ↦
    ENNReal.div_le_div_right (by exact_mod_cast biComplexity_le_strictMetricSepMaxcard Z n hε) _)
    (by isBoundedDefault) (by isBoundedDefault)

/-- If a subshift `Z` over a finite discrete alphabet has superlinear factor complexity
`limsup_n Z.biComplexity n / n = ⊤`, then
`limsup_n metricSepMaxcard (twoSidedShift A) Z n ε / n = ⊤` for every `ε < 1`. -/
theorem limsup_metricSepMaxcard_div_eq_top_of_subshift [Finite A] (Z : Subshift A ℤ)
    (h : limsup (fun n : ℕ ↦ (Z.biComplexity n : ℝ≥0∞) / (n : ℝ≥0∞)) atTop = ⊤)
    {ε : ℝ} (hε : ε < 1) :
    limsup (fun n : ℕ ↦
      (metricSepMaxcard (twoSidedShift A) (Z : Set (ℤ → A)) n ε : ℝ≥0∞) / (n : ℝ≥0∞))
        atTop = ⊤ :=
  top_unique <| (limsup_strictMetricSepMaxcard_div_eq_top_of_subshift Z h hε) ▸
    limsup_le_limsup (Eventually.of_forall fun n ↦
      ENNReal.div_le_div_right
        (ENat.toENNReal_mono (strictMetricSepMaxcard_le_metricSepMaxcard
          (twoSidedShift A) (Z : Set (ℤ → A)) n ε)) _)
      (by isBoundedDefault) (by isBoundedDefault)

/-- Positive witness for `PaperLib.Dynamics.slowTopologicalEntropy`: the full two-sided shift on
`Bool` has infinite polynomial slow topological entropy. -/
theorem slowTopologicalEntropy_polyScale_twoSidedShift_univ_bool :
    slowTopologicalEntropy polyScale (twoSidedShift Bool) (Set.univ : Set (ℤ → Bool)) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun χ ↦ ?_
  have hχ0 : (0 : ℝ) ≤ (χ : ℝ) := NNReal.coe_nonneg χ
  have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n / polyScale (χ : ℝ) n) atTop atTop := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    refine ((tendsto_exp_mul_div_rpow_atTop (χ : ℝ) (Real.log 2) hlog2).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Function.comp_apply, polyScale, max_eq_left (Nat.one_le_cast.mpr hn),
      ← Real.rpow_def_of_pos zero_lt_two, Real.rpow_natCast]
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ofReal_le_slowTopologicalEntropy_of_subseq_biComplexity polyScale (⊤ : Subshift Bool ℤ)
    hχ0 (polyScale_pos (χ : ℝ)) strictMono_id ?_
  filter_upwards [htend.eventually (eventually_ge_atTop 1)] with n hn
  rw [id_eq, biComplexity_top_bool n, Nat.cast_pow, Nat.cast_ofNat]
  exact (one_le_div (polyScale_pos (χ : ℝ) n)).mp hn

end SymbolicComplexityBridge

/-! ### 7. Hausdorff Openness of Strict Bowen Separation Sets -/

section HausdorffOpenness

/-- For any metric space `X`, continuous map `f : X → X`, `n q : ℕ`, and `ε ≥ 0`, the set of
nonempty compact subsets `K` admitting at least `q` strictly `(n, ε)`-separated points is open in
the Hausdorff metric on `TopologicalSpace.NonemptyCompacts X`. -/
theorem isOpen_setOf_strictMetricSepMaxcard_ge {X : Type*} [MetricSpace X] {f : X → X}
    (hf : Continuous f) (n q : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsOpen {K : TopologicalSpace.NonemptyCompacts X |
      (q : ℕ∞) ≤ strictMetricSepMaxcard f (K : Set X) n ε} := by
  classical
  rw [Metric.isOpen_iff]; intro K hK
  rcases Nat.lt_or_ge q 2 with hq2 | hq2
  · refine ⟨1, zero_lt_one, fun K' _ ↦ ?_⟩
    rcases eq_or_ne q 0 with rfl | hq_ne0
    · change (⊥ : ℕ∞) ≤ _; exact bot_le
    · obtain rfl : q = 1 := by omega
      obtain ⟨x, hx⟩ := K'.nonempty
      have hsep : IsStrictMetricSeparated f (K' : Set X) n ε ({x} : Finset X) := by
        rw [Finset.coe_singleton]
        exact ⟨Set.singleton_subset_iff.mpr hx, Set.pairwise_singleton x _⟩
      simpa using card_le_strictMetricSepMaxcard hsep
  · have hex_s : ∃ s : Finset X, IsStrictMetricSeparated f (K : Set X) n ε s ∧ q ≤ s.card := by
      by_contra! hall
      have hle : strictMetricSepMaxcard f (K : Set X) n ε ≤ ((q - 1 : ℕ) : ℕ∞) :=
        iSup₂_le fun s hs ↦ WithTop.coe_le_coe.mpr (Nat.le_sub_one_of_lt (hall s hs))
      have hq_nat : q ≤ q - 1 := WithTop.coe_le_coe.mp (hK.trans hle)
      omega
    obtain ⟨s, hs, hscard⟩ := hex_s
    have hpairs_ne : s.offDiag.Nonempty := by
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by omega : 1 < q) hscard)
      exact ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩
    have hn_pos : 1 ≤ n := by
      obtain ⟨⟨_, _⟩, hxy⟩ := hpairs_ne
      obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
      obtain ⟨k, hk, _⟩ := hs.2 hx hy hne; omega
    have hgap_pos : ∀ p ∈ s.offDiag, 0 < bowenDist f n p.1 p.2 - ε := fun p hp ↦ by
      obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hp
      obtain ⟨k, hk, hlt⟩ := hs.2 hx hy hne
      have hle_b : dist (f^[k] p.1) (f^[k] p.2) ≤ bowenDist f n p.1 p.2 := by
        cases n with
        | zero => omega
        | succ m =>
          rw [bowenDist_succ]
          exact Finset.le_sup' (fun j : Fin (m + 1) ↦ dist (f^[(j : ℕ)] p.1) (f^[(j : ℕ)] p.2))
            (Finset.mem_univ ⟨k, hk⟩)
      linarith
    let m : ℝ := s.offDiag.inf' hpairs_ne fun p ↦ bowenDist f n p.1 p.2 - ε
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hpairs_ne).mpr hgap_pos
    let η : ℝ := m / 3
    have hη_pos : 0 < η := by positivity
    have hcont_pt : ∀ p : {p : X × Fin n // p.1 ∈ s},
        ∃ δ > 0, ∀ y : X, dist p.1.1 y < δ → dist (f^[p.1.2.1] p.1.1) (f^[p.1.2.1] y) < η :=
      fun p ↦ by
        obtain ⟨δ, hδ, hmap⟩ :=
          Metric.continuousAt_iff.mp (hf.iterate p.1.2.1).continuousAt η hη_pos
        exact ⟨δ, hδ, fun y hy ↦ by rw [dist_comm] at hy ⊢; exact hmap hy⟩
    choose δFun hδ_pos hδ_map using hcont_pt
    let idx : Finset (X × Fin n) := s ×ˢ (Finset.univ : Finset (Fin n))
    have hidx_ne : idx.Nonempty :=
      Finset.Nonempty.product (Finset.card_pos.mp (by omega))
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn_pos⟩⟩)
    let δ : ℝ := idx.attach.inf' (Finset.attach_nonempty_iff.mpr hidx_ne) fun p ↦
      δFun ⟨p.1, (Finset.mem_product.mp p.2).1⟩
    have hδ_pos_val : 0 < δ :=
      (Finset.lt_inf'_iff _).mpr fun p _ ↦ hδ_pos ⟨p.1, (Finset.mem_product.mp p.2).1⟩
    refine ⟨δ, hδ_pos_val, fun K' hK' ↦ ?_⟩
    have hdist_lt : Metric.hausdorffDist (K : Set X) (K' : Set X) < δ := by
      rw [← TopologicalSpace.NonemptyCompacts.dist_eq, dist_comm]; exact Metric.mem_ball.mp hK'
    have hfin_edist : Metric.hausdorffEDist (K : Set X) (K' : Set X) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded K.nonempty K'.nonempty
        K.isCompact.isBounded K'.isCompact.isBounded
    choose approx happrox_mem happrox_dist using fun x : {x : X // x ∈ s} ↦
      Metric.exists_dist_lt_of_hausdorffDist_lt (hs.1 x.2) hdist_lt hfin_edist
    have happrox_sep : ∀ x y : {x : X // x ∈ s}, x ≠ y →
        ∃ k < n, ε < dist (f^[k] (approx x)) (f^[k] (approx y)) := fun x y hxy ↦ by
      have hm_le : m ≤ bowenDist f n x.1 y.1 - ε :=
        Finset.inf'_le (s := s.offDiag) (f := fun p : X × X ↦ bowenDist f n p.1 p.2 - ε)
          (b := (x.1, y.1)) (Finset.mem_offDiag.mpr ⟨x.2, y.2, fun h ↦ hxy (Subtype.ext h)⟩)
      have hex_k : ∃ k < n, bowenDist f n x.1 y.1 = dist (f^[k] x.1) (f^[k] y.1) := by
        cases n with
        | zero => omega
        | succ r =>
          obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun j : Fin (r + 1) ↦ dist (f^[(j : ℕ)] x.1) (f^[(j : ℕ)] y.1))
          exact ⟨j.1, j.2, by rw [bowenDist_succ, hj]⟩
      obtain ⟨k, hkn, hbk⟩ := hex_k
      have hdx : dist (f^[k] x.1) (f^[k] (approx x)) < η :=
        hδ_map ⟨(x.1, ⟨k, hkn⟩), x.2⟩ (approx x) ((happrox_dist x).trans_le <|
          Finset.inf'_le (f := fun p : {p // p ∈ idx} ↦ δFun ⟨p.1, (Finset.mem_product.mp p.2).1⟩)
            (Finset.mem_attach idx ⟨(x.1, ⟨k, hkn⟩),
              Finset.mem_product.mpr ⟨x.2, Finset.mem_univ _⟩⟩))
      have hdy : dist (f^[k] y.1) (f^[k] (approx y)) < η :=
        hδ_map ⟨(y.1, ⟨k, hkn⟩), y.2⟩ (approx y) ((happrox_dist y).trans_le <|
          Finset.inf'_le (f := fun p : {p // p ∈ idx} ↦ δFun ⟨p.1, (Finset.mem_product.mp p.2).1⟩)
            (Finset.mem_attach idx ⟨(y.1, ⟨k, hkn⟩),
              Finset.mem_product.mpr ⟨y.2, Finset.mem_univ _⟩⟩))
      refine ⟨k, hkn, ?_⟩
      have htri1 := dist_triangle (f^[k] x.1) (f^[k] (approx x)) (f^[k] y.1)
      have htri2 := dist_triangle (f^[k] (approx x)) (f^[k] (approx y)) (f^[k] y.1)
      rw [dist_comm (f^[k] (approx y)) (f^[k] y.1)] at htri2
      dsimp only [η] at hdx hdy
      linarith [hbk, hm_le, hdx, hdy, htri1, htri2]
    have happrox_inj : Function.Injective approx := fun x y hxy ↦ by
      by_contra hne
      obtain ⟨_, -, hgt⟩ := happrox_sep x y hne
      rw [hxy, dist_self] at hgt; linarith
    let s' : Finset X := s.attach.image approx
    have hs'_sep : IsStrictMetricSeparated f (K' : Set X) n ε s' := by
      rw [Finset.coe_image]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨x, -, rfl⟩; exact happrox_mem x
      · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
        exact happrox_sep x y fun h ↦ hne (congrArg approx h)
    have hcard_eq : s'.card = s.card := by
      rw [Finset.card_image_of_injective _ happrox_inj, Finset.card_attach]
    exact (WithTop.coe_le_coe.mpr (hcard_eq ▸ hscard)).trans
      (card_le_strictMetricSepMaxcard hs'_sep)

/-- Counterexample showing that strict separation is essential for Hausdorff openness: with
non-strict `metricSepMaxcard`, `{K : NonemptyCompacts [0, 2] | 2 ≤ metricSepMaxcard id K 1 1}` is
not open. -/
theorem not_isOpen_setOf_metricSepMaxcard_ge :
    ¬ IsOpen {K : TopologicalSpace.NonemptyCompacts (Set.Icc (0 : ℝ) 2) |
      (2 : ℕ∞) ≤ metricSepMaxcard (id : Set.Icc (0 : ℝ) 2 → Set.Icc (0 : ℝ) 2)
        (K : Set (Set.Icc (0 : ℝ) 2)) 1 1} := by
  classical
  intro hopen
  let p0 : Set.Icc (0 : ℝ) 2 := ⟨0, by norm_num, by norm_num⟩
  let p1 : Set.Icc (0 : ℝ) 2 := ⟨1, by norm_num, by norm_num⟩
  let K : TopologicalSpace.NonemptyCompacts (Set.Icc (0 : ℝ) 2) :=
    ⟨⟨{p0, p1}, ((Set.finite_singleton p1).insert p0).isCompact⟩, ⟨p0, Or.inl rfl⟩⟩
  have hK_mem : (2 : ℕ∞) ≤ metricSepMaxcard (id : Set.Icc (0 : ℝ) 2 → Set.Icc (0 : ℝ) 2)
      (K : Set (Set.Icc (0 : ℝ) 2)) 1 1 := by
    have hne : p0 ≠ p1 := fun h ↦ by have : (0 : ℝ) = 1 := congrArg Subtype.val h; norm_num at this
    let s : Finset (Set.Icc (0 : ℝ) 2) := {p0, p1}
    have hs : IsMetricSeparated (id : Set.Icc (0 : ℝ) 2 → Set.Icc (0 : ℝ) 2)
        (K : Set (Set.Icc (0 : ℝ) 2)) 1 1 s := by
      refine ⟨fun x hx ↦ ?_, fun a ha b hb hab ↦ ⟨0, zero_lt_one, ?_⟩⟩
      · have hx' : x = p0 ∨ x = p1 := by simpa [s] using hx
        exact hx'
      · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, s] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · simp [p0, p1, Subtype.dist_eq]
        · simp [p0, p1, Subtype.dist_eq]
        · exact absurd rfl hab
    have hcard : (s.card : ℕ∞) = 2 := by rw [Finset.card_pair hne]; rfl
    exact hcard ▸ card_le_metricSepMaxcard' hs
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen K hK_mem
  let t : ℝ := max 0 (1 - δ / 2)
  have ht_ge0 : 0 ≤ t := le_max_left _ _
  have ht_lt1 : t < 1 := max_lt zero_lt_one (by linarith)
  let pt : Set.Icc (0 : ℝ) 2 := ⟨t, ht_ge0, by linarith⟩
  let K' : TopologicalSpace.NonemptyCompacts (Set.Icc (0 : ℝ) 2) :=
    ⟨⟨{p0, pt}, ((Set.finite_singleton pt).insert p0).isCompact⟩, ⟨p0, Or.inl rfl⟩⟩
  have hdist_p1_pt : dist p1 pt ≤ δ / 2 := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
    have : 1 - δ / 2 ≤ t := le_max_right _ _; linarith
  have hK'_ball : K' ∈ Metric.ball K δ := by
    rw [Metric.mem_ball, TopologicalSpace.NonemptyCompacts.dist_eq]
    have hle : Metric.hausdorffDist (K' : Set (Set.Icc (0 : ℝ) 2))
        (K : Set (Set.Icc (0 : ℝ) 2)) ≤ δ / 2 :=
      Metric.hausdorffDist_le_of_mem_dist (by positivity)
        (fun x hx ↦ by
          rcases hx with rfl | rfl
          · exact ⟨p0, Or.inl rfl, by simp only [dist_self]; positivity⟩
          · exact ⟨p1, Or.inr rfl, by rw [dist_comm]; exact hdist_p1_pt⟩)
        (fun y hy ↦ by
          rcases hy with rfl | rfl
          · exact ⟨p0, Or.inl rfl, by simp only [dist_self]; positivity⟩
          · exact ⟨pt, Or.inr rfl, hdist_p1_pt⟩)
    linarith
  have hK'_le1 : metricSepMaxcard (id : Set.Icc (0 : ℝ) 2 → Set.Icc (0 : ℝ) 2)
      (K' : Set (Set.Icc (0 : ℝ) 2)) 1 1 ≤ 1 := by
    refine iSup₂_le fun s hs ↦ WithTop.coe_le_coe.mpr (Finset.card_le_one.mpr fun a ha b hb ↦ ?_)
    by_contra hne
    obtain ⟨k, hk, hge⟩ := hs.2 ha hb hne
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    simp only [Function.iterate_zero, id_eq] at hge
    rcases hs.1 ha with rfl | rfl <;> rcases hs.1 hb with rfl | rfl
    · exact hne rfl
    · rw [Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht_ge0] at hge; linarith
    · rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht_ge0] at hge; linarith
    · exact hne rfl
  have h21 : ((2 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := (hball hK'_ball).trans hK'_le1
  have : (2 : ℕ) ≤ 1 := WithTop.coe_le_coe.mp h21
  omega

end HausdorffOpenness

end PaperLib.Dynamics
