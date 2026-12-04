/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import PaperLib.Meta.Megatheorem
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Removable
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Measure Non-Degeneracy of Dead-Core `p`-Laplace Free Boundaries

This module formalizes the positive-part power absorption nonlinearity `posPowerAbsorption`, the
da Silva--Salort Lebesgue measure non-degeneracy estimate for dead-core `p`-Laplace equations
(`-Δ_p u + λ₀ u_+^q = 0` with `2 ≤ p` and `0 ≤ q < p - 1`), its compactly-contained subdomain
corollary, and unconditional (standard Lean axioms) one-dimensional profile bounds, a complete
one-dimensional weak-solution base case, and hypothesis-sharpness counterexamples.

## Main declarations

* `PaperLib.NonlinearPotentialPDE.posPowerAbsorption`: positive-part power absorption
  `t ↦ χ_{t > 0} * t^q` on `ℝ`, handling both the discontinuous obstacle limit `q = 0`
  (`χ_{(0, ∞)}`) and `q > 0` uniformly, together with `posPowerAbsorption_def` and
  calculus/order/measurability lemmas.
* `PaperLib.NonlinearPotentialPDE.daSilvaSalort_deadCore_measure_nondegeneracy` (`megatheorem`):
  da Silva--Salort (2018, Theorem 4.4) measure non-degeneracy bound
  `volume.real (K ∩ {x | 0 < v x ∧ v x < ρ ^ (p / (p - 1 - q))}) ≤ κ * ρ` on compact subsets
  `K ⊆ Ω`.
* `PaperLib.NonlinearPotentialPDE.daSilvaSalort_deadCore_measure_subset`
  (`@[megatheorem_corollary]`): subdomain variant for bounded subsets `Ω'` with `closure Ω' ⊆ Ω`.
* Standard Lean axioms base cases and sharpness counterexamples:
  `PaperLib.NonlinearPotentialPDE.deadCore_oneDim_profile_measure`,
  `PaperLib.NonlinearPotentialPDE.deadCore_oneDim_baseCase`,
  `PaperLib.NonlinearPotentialPDE.deadCore_measure_sharpness_q_ge`,
  `PaperLib.NonlinearPotentialPDE.deadCore_measure_sharpness_without_pde`,
  `PaperLib.NonlinearPotentialPDE.deadCore_measure_sharpness_lambda_zero`.

## References

* J. V. da Silva and A. M. Salort, *Sharp regularity estimates for quasi-linear elliptic
  dead-core problems and applications*, Calc. Var. Partial Differential Equations **57** (2018),
  no. 5, Paper No. 137, Theorem 4.4.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.NonlinearPotentialPDE

/-! ### 1. Positive-Part Power Absorption Nonlinearity -/

section PosPowerAbsorption

/-- Positive-part power absorption `t ↦ χ_{t > 0} * t^q` on `ℝ`: returns `0` for `t ≤ 0` and
`t ^ q` for `0 < t`. At `q = 0`, this gives the characteristic function `χ_{(0, ∞)}` with value
`0` at `t = 0`. -/
def posPowerAbsorption (q t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else t ^ q

/-- Definitional unfolding of `posPowerAbsorption q t`. -/
theorem posPowerAbsorption_def (q t : ℝ) :
    posPowerAbsorption q t = if t ≤ 0 then 0 else t ^ q := by rfl

/-- `posPowerAbsorption q t` vanishes whenever `t ≤ 0`. -/
@[simp, grind =]
theorem posPowerAbsorption_eq_zero_of_nonpos {q t : ℝ} (ht : t ≤ 0) :
    posPowerAbsorption q t = 0 := by
  simp [posPowerAbsorption, ht]

/-- `posPowerAbsorption q 0` vanishes for every exponent `q : ℝ`. -/
theorem posPowerAbsorption_zero (q : ℝ) : posPowerAbsorption q 0 = 0 :=
  posPowerAbsorption_eq_zero_of_nonpos le_rfl

/-- For `0 < t`, `posPowerAbsorption q t` equals `t ^ q`. -/
@[simp, grind =]
theorem posPowerAbsorption_of_pos {q t : ℝ} (ht : 0 < t) :
    posPowerAbsorption q t = t ^ q := by
  simp [posPowerAbsorption, not_le.mpr ht]

/-- `posPowerAbsorption q t` is always nonnegative. -/
theorem posPowerAbsorption_nonneg (q t : ℝ) : 0 ≤ posPowerAbsorption q t := by
  by_cases ht : t ≤ 0
  · simp [ht]
  · simp only [posPowerAbsorption, ht, ite_false]
    exact Real.rpow_nonneg (lt_of_not_ge ht).le q

/-- `posPowerAbsorption q t` is strictly positive if and only if `0 < t`. -/
@[simp]
theorem posPowerAbsorption_pos_iff {q t : ℝ} :
    0 < posPowerAbsorption q t ↔ 0 < t := by
  constructor
  · intro h
    by_contra! ht
    rw [posPowerAbsorption_eq_zero_of_nonpos ht] at h
    exact lt_irrefl 0 h
  · intro ht
    rw [posPowerAbsorption_of_pos ht]
    exact Real.rpow_pos_of_pos ht q

/-- `posPowerAbsorption q t` vanishes if and only if `t ≤ 0`. -/
@[simp]
theorem posPowerAbsorption_eq_zero_iff {q t : ℝ} :
    posPowerAbsorption q t = 0 ↔ t ≤ 0 := by
  constructor
  · intro h
    by_contra! ht
    rw [posPowerAbsorption_of_pos ht] at h
    exact (Real.rpow_pos_of_pos ht q).ne' h
  · exact posPowerAbsorption_eq_zero_of_nonpos

/-- At `q = 0`, `posPowerAbsorption 0 t` is the indicator `if t ≤ 0 then 0 else 1`. -/
theorem posPowerAbsorption_zero_exp (t : ℝ) :
    posPowerAbsorption 0 t = if t ≤ 0 then 0 else 1 := by
  by_cases ht : t ≤ 0 <;> simp [posPowerAbsorption, ht]

/-- For `0 ≤ q`, `posPowerAbsorption q` is monotone nondecreasing on `ℝ`. -/
theorem monotone_posPowerAbsorption {q : ℝ} (hq : 0 ≤ q) :
    Monotone (posPowerAbsorption q) := by
  intro t₁ t₂ hle
  by_cases ht₁ : t₁ ≤ 0
  · rw [posPowerAbsorption_eq_zero_of_nonpos ht₁]
    exact posPowerAbsorption_nonneg q t₂
  · have ht₁_pos : 0 < t₁ := lt_of_not_ge ht₁
    have ht₂_pos : 0 < t₂ := ht₁_pos.trans_le hle
    rw [posPowerAbsorption_of_pos ht₁_pos, posPowerAbsorption_of_pos ht₂_pos]
    exact Real.rpow_le_rpow ht₁_pos.le hle hq

/-- For every `q : ℝ`, `posPowerAbsorption q` is continuous on `(0, ∞)`. -/
theorem continuousOn_posPowerAbsorption_Ioi (q : ℝ) :
    ContinuousOn (posPowerAbsorption q) (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ q) (Set.Ioi 0) :=
    continuousOn_id.rpow_const fun _ hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne'
  exact hcont.congr fun _ hx ↦ posPowerAbsorption_of_pos hx

/-- For `0 < q`, `posPowerAbsorption q t` equals `(max t 0) ^ q` everywhere on `ℝ`. -/
theorem posPowerAbsorption_eq_max_rpow {q : ℝ} (hq : 0 < q) (t : ℝ) :
    posPowerAbsorption q t = (max t 0) ^ q := by
  by_cases ht : t ≤ 0
  · rw [posPowerAbsorption_eq_zero_of_nonpos ht, max_eq_right ht, Real.zero_rpow hq.ne']
  · have ht_pos : 0 < t := lt_of_not_ge ht
    rw [posPowerAbsorption_of_pos ht_pos, max_eq_left ht_pos.le]

/-- For `0 < q`, `posPowerAbsorption q` is globally continuous on `ℝ`. -/
theorem continuous_posPowerAbsorption {q : ℝ} (hq : 0 < q) :
    Continuous (posPowerAbsorption q) := by
  rw [show posPowerAbsorption q = fun t ↦ (max t 0) ^ q from
    funext (posPowerAbsorption_eq_max_rpow hq)]
  exact (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hq.le

/-- For every `q : ℝ`, `posPowerAbsorption q` is Borel measurable on `ℝ`. -/
theorem measurable_posPowerAbsorption (q : ℝ) :
    Measurable (posPowerAbsorption q) := by
  rw [show posPowerAbsorption q = fun t ↦ if t ≤ 0 then 0 else t ^ q from
    funext (posPowerAbsorption_def q)]
  exact Measurable.ite measurableSet_Iic measurable_const (measurable_id.pow_const q)

/-- Upper bound `posPowerAbsorption q t ≤ M ^ q` whenever `t ≤ M`, `0 ≤ M`, and `0 ≤ q`. -/
theorem posPowerAbsorption_le_rpow {q : ℝ} (hq : 0 ≤ q) {t M : ℝ} (ht : t ≤ M) (hM : 0 ≤ M) :
    posPowerAbsorption q t ≤ M ^ q := by
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · rw [posPowerAbsorption_eq_zero_of_nonpos ht]
    exact Real.rpow_nonneg le_rfl q
  · calc posPowerAbsorption q t ≤ posPowerAbsorption q M := monotone_posPowerAbsorption hq ht
      _ = M ^ q := posPowerAbsorption_of_pos hM_pos

end PosPowerAbsorption

/-! ### 2. da Silva–Salort Measure Non-Degeneracy Estimate and Subdomain Corollary -/

section MeasureNondegeneracy

/-- **da Silva–Salort Dead-Core Measure Non-Degeneracy Estimate** (`megatheorem`):
for `N ≥ 1`, `2 ≤ p`, `0 ≤ q < p - 1`, a bounded open domain `Ω ⊆ ℝ^N`, a bounded positive
Lipschitz coefficient `λ₀` on `Ω` (`0 < λ_min ≤ λ₀ ≤ λ_max`), and a weak solution `u ∈ W^{1,p}(Ω)`
of `-Δ_p u + λ₀ * posPowerAbsorption q v = 0` with continuous nonnegative bounded representative
`v` on `Ω`, every compact subset `K ⊆ Ω` admits constants `ρ₀ > 0` and `κ > 0` such that
`volume.real (K ∩ {x | 0 < v x ∧ v x < ρ ^ (p / (p - 1 - q))}) ≤ κ * ρ` for all `ρ ∈ (0, ρ₀]`.

Published proof: J. V. da Silva and A. M. Salort, *Sharp regularity estimates for quasi-linear
elliptic dead-core problems and applications*, Calc. Var. Partial Differential Equations **57**
(2018), no. 5, Paper No. 137, Theorem 4.4. -/
megatheorem daSilvaSalort_deadCore_measure_nondegeneracy
    {N : ℕ} [NeZero N] {p q : ℝ} (hp : 2 ≤ p) (hq0 : 0 ≤ q) (hqp : q < p - 1)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {lamMin lamMax L_lam : ℝ} (hlam_min : 0 < lamMin) (hlam_le : lamMin ≤ lamMax)
    (hL_lam : 0 ≤ L_lam) {lam₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hlam_bd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), lamMin ≤ lam₀ x ∧ lam₀ x ≤ lamMax)
    (hlam_lip : LipschitzOnWith L_lam.toNNReal lam₀ (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {u : W1p volume Ω (ENNReal.ofReal p)} {v : EuclideanSpace ℝ (Fin N) → ℝ} {M_v : ℝ}
    (hv_cont : ContinuousOn v (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (huv : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] v)
    (hv_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ v x)
    (hv_bd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), |v x| ≤ M_v)
    (hsol : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          -(lam₀ x * posPowerAbsorption q (v x)) * φ x)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK_cpt : IsCompact K)
    (hK_sub : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ ρ₀ κ : ℝ, 0 < ρ₀ ∧ 0 < κ ∧ ∀ ρ ∈ Set.Ioc 0 ρ₀,
      volume.real (K ∩ {x | 0 < v x ∧ v x < ρ ^ (p / (p - 1 - q))}) ≤ κ * ρ

/-- **Compactly Contained Subdomain Dead-Core Measure Non-Degeneracy**:
under the hypotheses of `daSilvaSalort_deadCore_measure_nondegeneracy`, for every bounded subset
`Ω' ⊆ ℝ^N` satisfying `closure Ω' ⊆ Ω`, there exist `ρ₀ > 0` and `κ > 0` such that
`volume.real (Ω' ∩ {x | 0 < v x ∧ v x < ρ ^ (p / (p - 1 - q))}) ≤ κ * ρ` for all
`ρ ∈ (0, ρ₀]`. -/
@[megatheorem_corollary]
theorem daSilvaSalort_deadCore_measure_subset
    {N : ℕ} [NeZero N] {p q : ℝ} (hp : 2 ≤ p) (hq0 : 0 ≤ q) (hqp : q < p - 1)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {lamMin lamMax L_lam : ℝ} (hlam_min : 0 < lamMin) (hlam_le : lamMin ≤ lamMax)
    (hL_lam : 0 ≤ L_lam) {lam₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hlam_bd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), lamMin ≤ lam₀ x ∧ lam₀ x ≤ lamMax)
    (hlam_lip : LipschitzOnWith L_lam.toNNReal lam₀ (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {u : W1p volume Ω (ENNReal.ofReal p)} {v : EuclideanSpace ℝ (Fin N) → ℝ} {M_v : ℝ}
    (hv_cont : ContinuousOn v (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (huv : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] v)
    (hv_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ v x)
    (hv_bd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), |v x| ≤ M_v)
    (hsol : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          -(lam₀ x * posPowerAbsorption q (v x)) * φ x)
    {Ω' : Set (EuclideanSpace ℝ (Fin N))} (hΩ'_bdd : Bornology.IsBounded Ω')
    (hΩ'_sub : closure Ω' ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ ρ₀ κ : ℝ, 0 < ρ₀ ∧ 0 < κ ∧ ∀ ρ ∈ Set.Ioc 0 ρ₀,
      volume.real (Ω' ∩ {x | 0 < v x ∧ v x < ρ ^ (p / (p - 1 - q))}) ≤ κ * ρ := by
  have hK_cpt : IsCompact (closure Ω') := hΩ'_bdd.isCompact_closure
  obtain ⟨ρ₀, κ, hρ₀, hκ, hbound⟩ := daSilvaSalort_deadCore_measure_nondegeneracy
    hp hq0 hqp hΩ hlam_min hlam_le hL_lam hlam_bd hlam_lip hv_cont huv hv_nn hv_bd hsol
    hK_cpt hΩ'_sub
  refine ⟨ρ₀, κ, hρ₀, hκ, fun ρ hρ ↦ ?_⟩
  have hsub :
      Ω' ∩ {x | 0 < v x ∧ v x < ρ ^ (p / (p - 1 - q))} ⊆
        closure Ω' ∩ {x | 0 < v x ∧ v x < ρ ^ (p / (p - 1 - q))} :=
    Set.inter_subset_inter_left _ subset_closure
  have hfin : volume (closure Ω' ∩ {x | 0 < v x ∧ v x < ρ ^ (p / (p - 1 - q))}) ≠ ∞ :=
    ((measure_mono Set.inter_subset_left).trans_lt hK_cpt.measure_lt_top).ne
  exact (measureReal_mono hsub hfin).trans (hbound ρ hρ)

end MeasureNondegeneracy

/-! ### 3. Under standard Lean axioms One-Dimensional Base Cases and Sharpness Counterexamples -/

section BaseCasesAndSharpness

private lemma volume_real_preimage_proj_Ioo {a b : ℝ} (hab : a ≤ b) :
    volume.real
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Set.Ioo a b) = b - a := by
  have hmp := (TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)).measure_preimage
    (s := Set.Ioo a b) measurableSet_Ioo.nullMeasurableSet
  rw [Measure.real_def, hmp, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma volume_real_preimage_proj_Icc {a b : ℝ} (hab : a ≤ b) :
    volume.real
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Set.Icc a b) = b - a := by
  have hmp := (TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)).measure_preimage
    (s := Set.Icc a b) measurableSet_Icc.nullMeasurableSet
  rw [Measure.real_def, hmp, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- **One-Dimensional Dead-Core Profile Measure Bound** (standard Lean axioms):
for `N = 1`, `1 < p`, `q < p - 1`, `c > 0`, and `v(x) = c * (max 0 (x 0)) ^ (p / (p - 1 - q))`,
for every `ρ > 0` one has
`volume.real ({x | x 0 ∈ Icc (-1) 1 ∧ 0 < v x ∧ v x < ρ ^ (p / (p - 1 - q))}) ≤`
`(1 / c) ^ ((p - 1 - q) / p) * ρ`. -/
theorem deadCore_oneDim_profile_measure {p q c ρ : ℝ}
    (hp : 1 < p) (hqp : q < p - 1) (hc : 0 < c) (hρ : 0 < ρ) :
    let v : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ c * (max 0 (x 0)) ^ (p / (p - 1 - q))
    volume.real ({x : EuclideanSpace ℝ (Fin 1) |
        x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ 0 < v x ∧ v x < ρ ^ (p / (p - 1 - q))}) ≤
      (1 / c) ^ ((p - 1 - q) / p) * ρ := by
  intro v
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsub : 0 < p - 1 - q := sub_pos.mpr hqp
  set α : ℝ := p / (p - 1 - q)
  have hα : 0 < α := div_pos hp0 hsub
  set R : ℝ := (1 / c) ^ ((p - 1 - q) / p) * ρ
  have hc_inv : 0 < 1 / c := one_div_pos.mpr hc
  have hR_pos : 0 < R := mul_pos (Real.rpow_pos_of_pos hc_inv _) hρ
  have hR_pow : R ^ α = (1 / c) * ρ ^ α := by
    dsimp only [R, α]
    rw [Real.mul_rpow (Real.rpow_nonneg hc_inv.le _) hρ.le, ← Real.rpow_mul hc_inv.le,
      div_mul_div_cancel₀ hp0.ne', div_self hsub.ne', Real.rpow_one]
  have hincl :
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ 0 < v x ∧ v x < ρ ^ α} ⊆
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Set.Ioo 0 R := by
    rintro x ⟨-, hv_pos, hv_lt⟩
    change x 0 ∈ Set.Ioo 0 R
    have hx_pos : 0 < x 0 := by
      by_contra! hx_le
      have hv0 : v x = 0 := by
        dsimp only [v]
        rw [max_eq_left hx_le, Real.zero_rpow hα.ne', mul_zero]
      linarith
    have hpow_lt : (x 0) ^ α < R ^ α := by
      have hv_eq : v x = c * (x 0) ^ α := by
        dsimp only [v]
        rw [max_eq_right hx_pos.le]
      rw [hv_eq] at hv_lt
      rw [hR_pow, one_div, inv_mul_eq_div]
      exact (lt_div_iff₀' hc).mpr hv_lt
    have hx_lt : x 0 < R := by
      by_contra! hle
      exact (Real.rpow_le_rpow hR_pos.le hle hα.le).not_gt hpow_lt
    exact ⟨hx_pos, hx_lt⟩
  have hT_fin :
      volume ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Set.Ioo 0 R) ≠ ∞ := by
    rw [(TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)).measure_preimage
      (s := Set.Ioo 0 R) measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  exact (measureReal_mono hincl hT_fin).trans_eq <| by
    rw [volume_real_preimage_proj_Ioo hR_pos.le, sub_zero]

private lemma hasDerivAt_max_zero_rpow {α : ℝ} (hα : 1 < α) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max 0 s) ^ α) (α * (max 0 t) ^ (α - 1)) t := by
  have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ (max 0 s) ^ α) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      rw [max_eq_left (le_of_lt hs), Real.zero_rpow hα0]
    simpa [max_eq_left ht.le, Real.zero_rpow hα1.ne'] using
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hnorm : ∀ s : ℝ,
        ‖s⁻¹ • ((max 0 (0 + s)) ^ α - (max 0 (0 : ℝ)) ^ α)‖ ≤ |s| ^ (α - 1) := fun s ↦ by
      rw [zero_add, max_self, Real.zero_rpow hα0, sub_zero, smul_eq_mul, Real.norm_eq_abs]
      by_cases hs : s ≤ 0
      · rw [max_eq_left hs, Real.zero_rpow hα0, mul_zero, abs_zero]
        exact Real.rpow_nonneg (abs_nonneg s) _
      · have hs_pos : 0 < s := lt_of_not_ge hs
        rw [max_eq_right hs_pos.le, abs_mul, abs_inv, abs_of_pos hs_pos,
          abs_of_nonneg (Real.rpow_nonneg hs_pos.le α)]
        have hpow : s⁻¹ * s ^ α = s ^ (α - 1) := by
          rw [← Real.rpow_neg_one s, ← Real.rpow_add hs_pos, neg_add_eq_sub]
        rw [hpow]
    have hcont : Continuous (fun s : ℝ ↦ |s| ^ (α - 1)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hα1.le
    have hzero : Tendsto (fun s : ℝ ↦ |s| ^ (α - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa [Real.zero_rpow hα1.ne'] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa [max_self, Real.zero_rpow hα1.ne'] using squeeze_zero_norm hnorm hzero
  · have hev : (fun s : ℝ ↦ (max 0 s) ^ α) =ᶠ[𝓝 t] fun s ↦ s ^ α := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      rw [max_eq_right (le_of_lt hs)]
    simpa [max_eq_right ht.le] using
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).congr_of_eventuallyEq hev

private lemma hasDerivAt_max_zero_rpow_of_ne {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (max 0 s) ^ β)
      (if t ≤ 0 then 0 else β * t ^ (β - 1)) t := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hev : (fun s : ℝ ↦ (max 0 s) ^ β) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hneg] with s hs
      rw [max_eq_left (le_of_lt hs), Real.zero_rpow hβ.ne']
    simpa [hneg.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · have hev : (fun s : ℝ ↦ (max 0 s) ^ β) =ᶠ[𝓝 t] fun s ↦ s ^ β := by
      filter_upwards [isOpen_Ioi.mem_nhds hpos] with s hs
      rw [max_eq_right (le_of_lt hs)]
    simpa [not_le.mpr hpos] using
      (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).congr_of_eventuallyEq hev

private lemma norm_euclideanSpace_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma euclideanSpace_fin_one_eq_zero_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x = 0 ↔ x 0 = 0 := by
  constructor
  · intro hx
    simp [hx]
  · intro hx
    ext i
    fin_cases i
    exact hx

/-- **One-Dimensional Dead-Core Base Case** (standard Lean axioms):
for `2 ≤ p`, `0 ≤ q < p - 1`, and `c > 0`, on the bounded open ball `Ω = B₂(0) ⊆ ℝ¹` and compact
subset `K = {x | x 0 ∈ [-1, 1]} ⊆ Ω`, the profile `v(x) = c * (max 0 (x 0)) ^ (p / (p - 1 - q))`
is `C¹`, nonnegative, bounded by `M_v = c * 2 ^ (p / (p - 1 - q))`, represents a weak Sobolev
solution `u ∈ W^{1,p}(Ω)` of `-Δ_p u + λ₀ * posPowerAbsorption q v = 0` for the positive constant
`λ₀ = c ^ (p - 1 - q) * α ^ (p - 1) * ((α - 1) * (p - 1))` (`α = p / (p - 1 - q)`), and satisfies
the measure non-degeneracy bound `volume.real (K ∩ {0 < v < ρ ^ α}) ≤ κ * ρ` with `ρ₀ = 1` and
`κ = (1 / c) ^ ((p - 1 - q) / p)`. -/
theorem deadCore_oneDim_baseCase {p q c : ℝ}
    (hp : 2 ≤ p) (hq0 : 0 ≤ q) (hqp : q < p - 1) (hc : 0 < c)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
    let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}
    let α : ℝ := p / (p - 1 - q)
    let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ c * (max 0 (x 0)) ^ α
    let lam : ℝ := c ^ (p - 1 - q) * α ^ (p - 1) * ((α - 1) * (p - 1))
    let M_v : ℝ := c * (2 : ℝ) ^ α
    0 < lam ∧
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      IsCompact K ∧ K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      ContinuousOn v (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))), 0 ≤ v x) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))), |v x| ≤ M_v) ∧
      (∃ u : W1p volume Ω (ENNReal.ofReal p),
        W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))] v ∧
        ∀ φ : 𝓓(Ω, ℝ),
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))),
              ⟪pLaplaceVec p (W1p.gradient u x),
                ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ =
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))),
              -(lam * posPowerAbsorption q (v x)) * φ x) ∧
      (∃ ρ₀ κ : ℝ, 0 < ρ₀ ∧ 0 < κ ∧ ∀ ρ ∈ Set.Ioc 0 ρ₀,
        volume.real (K ∩ {x | 0 < v x ∧ v x < ρ ^ α}) ≤ κ * ρ) := by
  intro Ω K α v lam M_v
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hsub : 0 < p - 1 - q := sub_pos.mpr hqp
  have hα_gt : 1 < α := (one_lt_div hsub).mpr (by linarith)
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt
  have hlam_pos : 0 < lam := by
    dsimp only [lam]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hα_pos _))
      (mul_pos (sub_pos.mpr hα_gt) (sub_pos.mpr hp1))
  have hK_sub_cb : K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_euclideanSpace_fin_one]
    exact abs_le.mpr hx
  have hK_sub_Ω : K ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 1))) := fun x hx ↦ by
    have hcb := hK_sub_cb hx
    rw [Metric.mem_closedBall, dist_zero_right] at hcb
    rw [Opens.coe_mk, Metric.mem_ball, dist_zero_right]
    linarith
  have hK_closed : IsClosed K :=
    isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hK_cpt : IsCompact K := (isCompact_closedBall 0 1).of_isClosed_subset hK_closed hK_sub_cb
  let f : ℝ → ℝ := fun s ↦ c * (max 0 s) ^ α
  let coord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hv_comp : v = f ∘ coord := rfl
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (c * α * (max 0 s) ^ (α - 1)) s := fun s ↦ by
    simpa [f, mul_assoc] using (hasDerivAt_max_zero_rpow hα_gt s).const_mul c
  have hf_c1 : ContDiff ℝ 1 f := by
    refine contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hf_deriv s).differentiableAt, ?_⟩
    rw [show deriv f = fun s ↦ c * α * (max 0 s) ^ (α - 1) from
      funext fun s ↦ (hf_deriv s).deriv]
    exact ((continuous_const.max continuous_id).rpow_const fun _ ↦
      Or.inr (sub_pos.mpr hα_gt).le).const_mul _
  have hv_c1 : ContDiff ℝ 1 v := hv_comp ▸ hf_c1.comp coord.contDiff
  have hv_grad : ∀ x : EuclideanSpace ℝ (Fin 1),
      ∇ v x = (c * α * (max 0 (x 0)) ^ (α - 1)) • e₀ := fun x ↦ by
    have hfd : HasFDerivAt v ((c * α * (max 0 (x 0)) ^ (α - 1)) • coord) x :=
      (hf_deriv (coord x)).comp_hasFDerivAt x coord.hasFDerivAt
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_gradient_left, hfd.fderiv, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp [coord]
  have hv_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))), 0 ≤ v x := fun x _ ↦
    mul_nonneg hc.le (Real.rpow_nonneg (le_max_left _ _) α)
  have hv_bd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))), |v x| ≤ M_v := fun x hx ↦ by
    have hx_lt : ‖x‖ < 2 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
    have hx0_le : x 0 ≤ 2 := (le_abs_self (x 0)).trans
      ((norm_euclideanSpace_fin_one x).symm ▸ hx_lt.le)
    rw [abs_of_nonneg (hv_nn x hx)]
    dsimp only [v, M_v]
    gcongr
    exact max_le (by norm_num) hx0_le
  have hflux_eq : ∀ x : EuclideanSpace ℝ (Fin 1),
      pLaplaceVec p (∇ v x) =
        ((c * α) ^ (p - 1) * (max 0 (x 0)) ^ ((α - 1) * (p - 1))) • e₀ := fun x ↦ by
    have hcoeff_nn : 0 ≤ c * α * (max 0 (x 0)) ^ (α - 1) :=
      mul_nonneg (mul_nonneg hc.le hα_pos.le) (Real.rpow_nonneg (le_max_left _ _) _)
    have he₀_vec : pLaplaceVec p e₀ = e₀ := by
      have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
      rw [pLaplaceVec_def, he₀_norm, Real.one_rpow, one_smul]
    rw [hv_grad x, pLaplaceVec_smul_of_nonneg hp1 hcoeff_nn e₀, he₀_vec]
    congr 1
    rw [Real.mul_rpow (mul_nonneg hc.le hα_pos.le) (Real.rpow_nonneg (le_max_left _ _) _),
      ← Real.rpow_mul (le_max_left _ _)]
  let β : ℝ := (α - 1) * (p - 1)
  have hβ_ge : 1 ≤ β := by
    have hα_sub : α - 1 = (1 + q) / (p - 1 - q) := by
      dsimp only [α]
      field_simp [hsub.ne']
      ring
    have hβ_eq : β - 1 = α * q := by
      dsimp only [β]
      rw [hα_sub]
      dsimp only [α]
      field_simp [hsub.ne']
      ring
    linarith [mul_nonneg hα_pos.le hq0]
  have hβ_pos : 0 < β := zero_lt_one.trans_le hβ_ge
  let w : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (c * α) ^ (p - 1) * (max 0 (x 0)) ^ β
  let rhs : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ lam * posPowerAbsorption q (v x)
  have hw_cont : Continuous w :=
    ((continuous_const.max coord.continuous).rpow_const fun _ ↦
      Or.inr hβ_pos.le).const_mul _
  have hrhs_bdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))),
      ‖rhs x‖ ≤ lam * M_v ^ q := fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlam_pos.le (posPowerAbsorption_nonneg q _))]
    have hvx_le : v x ≤ M_v := (le_abs_self _).trans (hv_bd x hx)
    exact mul_le_mul_of_nonneg_left
      (posPowerAbsorption_le_rpow hq0 hvx_le (mul_nonneg hc.le (Real.rpow_nonneg (by norm_num) α)))
      hlam_pos.le
  have hrhs_meas : AEStronglyMeasurable rhs (volume.restrict (Ω : Set _)) :=
    (measurable_const.mul
      ((measurable_posPowerAbsorption q).comp hv_c1.continuous.measurable)).aestronglyMeasurable
  have hrhs_int_Ω : IntegrableOn rhs (Ω : Set (EuclideanSpace ℝ (Fin 1))) volume :=
    IntegrableOn.of_bound Metric.isBounded_ball.measure_lt_top hrhs_meas (lam * M_v ^ q)
      (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hrhs_bdd)
  have hrhs_loc : LocallyIntegrableOn (fun x ↦ rhs x • coord)
      (Ω : Set (EuclideanSpace ℝ (Fin 1))) volume :=
    IntegrableOn.locallyIntegrableOn (hrhs_int_Ω.smul_const coord)
  have hw_deriv : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))) \ {(0 : EuclideanSpace ℝ (Fin 1))},
      HasFDerivAt w (rhs x • coord) x := by
    rintro x ⟨_, hx0⟩
    have hx_ne : x 0 ≠ 0 := fun h ↦ hx0 ((euclideanSpace_fin_one_eq_zero_iff x).mpr h)
    let g : ℝ → ℝ := fun s ↦ (c * α) ^ (p - 1) * (max 0 s) ^ β
    have hw_eq : w = g ∘ coord := rfl
    have hscalar := (hasDerivAt_max_zero_rpow_of_ne hβ_pos hx_ne).const_mul ((c * α) ^ (p - 1))
    have hval_eq :
        (c * α) ^ (p - 1) * (if x 0 ≤ 0 then 0 else β * (x 0) ^ (β - 1)) = rhs x := by
      by_cases hx_le : x 0 ≤ 0
      · have hv0 : v x = 0 := by
          dsimp only [v]
          rw [max_eq_left hx_le, Real.zero_rpow hα_pos.ne', mul_zero]
        simp [rhs, hx_le, hv0]
      · have hx_pos : 0 < x 0 := lt_of_not_ge hx_le
        have hvx : v x = c * (x 0) ^ α := by
          dsimp only [v]
          rw [max_eq_right hx_pos.le]
        have hvx_pos : 0 < v x := by
          rw [hvx]
          exact mul_pos hc (Real.rpow_pos_of_pos hx_pos α)
        have hβ_sub : β - 1 = α * q := by
          dsimp only [β, α]
          field_simp [hsub.ne']
          ring
        have hc_eq : (c * α) ^ (p - 1) = c ^ (p - 1 - q) * c ^ q * α ^ (p - 1) := by
          rw [Real.mul_rpow hc.le hα_pos.le, ← Real.rpow_add hc]
          ring_nf
        split_ifs
        dsimp only [rhs]
        rw [posPowerAbsorption_of_pos hvx_pos, hvx,
          Real.mul_rpow hc.le (Real.rpow_nonneg hx_pos.le α), ← Real.rpow_mul hx_pos.le,
          hβ_sub, hc_eq]
        dsimp only [lam, β]
        ring
    have hg : HasDerivAt g (rhs x) (coord x) := hscalar.congr_deriv hval_eq
    rw [hw_eq]
    exact hg.comp_hasFDerivAt x coord.hasFDerivAt
  have hw_weakF : HasWeakFDerivOn volume Ω w (fun x ↦ rhs x • coord) :=
    hasWeakFDerivOn_of_hasFDerivAt_off_countable (Set.countable_singleton 0)
      hw_cont.continuousOn hrhs_loc hw_deriv
  have hw_weakLine : HasWeakLineDerivOn volume Ω w rhs e₀ := by
    simpa [coord, e₀] using hw_weakF.hasWeakLineDerivOn e₀
  obtain ⟨u, hu_val, hu_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := ENNReal.ofReal p) isOpen_univ hv_c1.contDiffOn
    (isCompact_closedBall 0 2) Metric.ball_subset_closedBall (Set.subset_univ _)
  have hu_pde : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))),
          ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))), -(lam * posPowerAbsorption q (v x)) * φ x := by
    intro φ
    have hgrad_ae : (fun x ↦ ⟪pLaplaceVec p (W1p.gradient u x),
        ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x e₀ * w x := by
      filter_upwards [hu_grad] with x hx
      rw [hx, hflux_eq x, real_inner_smul_left, real_inner_comm, inner_gradient_left,
        ((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv]
      dsimp only [w, β]
      ring
    have hlhs : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))),
          ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ =
        ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x e₀ • w x := by
      rw [integral_congr_ae hgrad_ae,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have hxφ : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin 1) → ℝ) :=
            fun h ↦ hx (φ.tsupport_subset h)
          have h0 : lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x e₀ = 0 := by
            rw [((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv,
              fderiv_of_notMem_tsupport ℝ hxφ, zero_apply]
          simp [h0]]
      rfl
    have hrhs_eq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))),
          -(lam * posPowerAbsorption q (v x)) * φ x =
        -∫ x, (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x • rhs x := by
      rw [← integral_neg, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h), mul_zero]]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [rhs, smul_eq_mul, mul_comm]
    rw [hlhs, hrhs_eq, hw_weakLine.integral_lineDeriv_smul_eq_neg_integral_smul φ]
  refine ⟨hlam_pos, Metric.isBounded_ball, hK_cpt, hK_sub_Ω, hv_c1.continuous.continuousOn,
    hv_nn, hv_bd, ⟨u, hu_val, hu_pde⟩, ?_⟩
  refine ⟨1, (1 / c) ^ ((p - 1 - q) / p), zero_lt_one,
    Real.rpow_pos_of_pos (one_div_pos.mpr hc) _, fun ρ hρ ↦ ?_⟩
  have hmeas := deadCore_oneDim_profile_measure hp1 hqp hc hρ.1
  have hset : K ∩ {x | 0 < v x ∧ v x < ρ ^ α} =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ 0 < v x ∧ v x < ρ ^ α} :=
    rfl
  rwa [hset]

/-- **Sharpness at the Linear Threshold `q = p - 1`** (standard Lean axioms):
at `q = p - 1` (`2 ≤ p`), the dead-core exponent denominator `p - 1 - q` vanishes, and for
`μ = (1 / (p - 1)) ^ (1 / p)` and every `ε > 0`:
1. the smooth strictly positive function `v_ε(x) = ε * exp (μ * x 0)` is bounded on `Ω = B₂(0)`
   by `ε * exp (2 * μ)` and represents a weak solution of
   `-Δ_p u + posPowerAbsorption (p - 1) v = 0` on `Ω`;
2. `x ↦ exp (x 0)` stays strictly positive everywhere on `[-1, 1]` (`exp (-1) ≤ exp (x 0)`);
3. there is no uniform measure decay `(ρ₀, κ)` valid across `ε ∈ (0, 1]` for any exponent `α > 0`,
   since small `ε > 0` makes `0 < v_ε < ρ ^ α` hold on the entire interval `K = [-1, 1]` of
   measure `2`;
4. without the PDE constraint, on `[0, 1]` the constant function `v ≡ ρ / 2` satisfies `0 < v < ρ`
   on a set of constant measure `1` independent of `ρ → 0`. -/
theorem deadCore_measure_sharpness_q_ge {p : ℝ} (hp : 2 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
    let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}
    let μ : ℝ := (1 / (p - 1)) ^ (1 / p)
    p - 1 - (p - 1) = 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), x 0 ∈ Set.Icc (-1 : ℝ) 1 →
        Real.exp (-1) ≤ Real.exp (x 0) ∧ 0 < Real.exp (x 0)) ∧
      (∀ ε : ℝ, 0 < ε →
        let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ε * Real.exp (μ * x 0)
        ContinuousOn v (Ω : Set (EuclideanSpace ℝ (Fin 1))) ∧
          (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))), 0 < v x) ∧
          (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))), |v x| ≤ ε * Real.exp (2 * μ)) ∧
          ∃ u : W1p volume Ω (ENNReal.ofReal p),
            W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))] v ∧
            ∀ φ : 𝓓(Ω, ℝ),
              ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))),
                  ⟪pLaplaceVec p (W1p.gradient u x),
                    ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ =
                ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))),
                  -(1 * posPowerAbsorption (p - 1) (v x)) * φ x) ∧
      (∀ (ρ₀ κ α : ℝ), 0 < ρ₀ → 0 < κ → 0 < α →
        ∃ ρ ∈ Set.Ioc 0 ρ₀, ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
          let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ε * Real.exp (μ * x 0)
          κ * ρ < volume.real (K ∩ {x | 0 < v x ∧ v x < ρ ^ α})) ∧
      (∀ ρ : ℝ, 0 < ρ →
        volume.real ({x : EuclideanSpace ℝ (Fin 1) |
          x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < (ρ / 2) ∧ (ρ / 2) < ρ}) = 1) := by
  intro Ω K μ
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hμ_pos : 0 < μ := Real.rpow_pos_of_pos (one_div_pos.mpr hp_sub) _
  have hμ_pow : (p - 1) * μ ^ p = 1 := by
    dsimp only [μ]
    rw [← Real.rpow_mul (one_div_nonneg.mpr hp_sub.le), one_div_mul_cancel hp0.ne',
      Real.rpow_one, mul_one_div_cancel hp_sub.ne']
  let coord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  refine ⟨sub_self _, fun x hx ↦ ⟨Real.exp_le_exp.mpr hx.1, Real.exp_pos _⟩, ?_, ?_, ?_⟩
  · intro ε hε v
    let f : ℝ → ℝ := fun s ↦ ε * Real.exp (μ * s)
    have hf_deriv : ∀ s : ℝ, HasDerivAt f (ε * μ * Real.exp (μ * s)) s := fun s ↦ by
      have h1 := ((Real.hasDerivAt_exp (μ * s)).comp s
        ((hasDerivAt_id s).const_mul μ)).const_mul ε
      simpa only [Function.comp_def, id_eq, mul_one, mul_assoc] using
        h1.congr_deriv (by ring)
    have hf_c1 : ContDiff ℝ 1 f := by
      refine contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hf_deriv s).differentiableAt, ?_⟩
      rw [show deriv f = fun s ↦ ε * μ * Real.exp (μ * s) from
        funext fun s ↦ (hf_deriv s).deriv]
      exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
    have hv_c1 : ContDiff ℝ 1 v := by
      rw [show v = f ∘ coord from rfl]
      exact hf_c1.comp coord.contDiff
    have hv_pos : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))), 0 < v x := fun x _ ↦
      mul_pos hε (Real.exp_pos _)
    have hv_bd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))), |v x| ≤ ε * Real.exp (2 * μ) :=
      fun x hx ↦ by
        have hx_lt : ‖x‖ < 2 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
        have hx0_le : x 0 ≤ 2 := (le_abs_self _).trans
          ((norm_euclideanSpace_fin_one x).symm ▸ hx_lt.le)
        rw [abs_of_pos (hv_pos x hx)]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith)) hε.le
    have hv_grad : ∀ x : EuclideanSpace ℝ (Fin 1),
        ∇ v x = (ε * μ * Real.exp (μ * x 0)) • e₀ := fun x ↦ by
      have hfd : HasFDerivAt v ((ε * μ * Real.exp (μ * x 0)) • coord) x :=
        (hf_deriv (coord x)).comp_hasFDerivAt x coord.hasFDerivAt
      refine ext_inner_right ℝ fun y ↦ ?_
      rw [inner_gradient_left, hfd.fderiv, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, real_inner_smul_left, EuclideanSpace.inner_single_left]
      simp [coord]
    let w : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (ε * μ * Real.exp (μ * x 0)) ^ (p - 1)
    let rhs : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 * posPowerAbsorption (p - 1) (v x)
    have hw_deriv : ∀ x : EuclideanSpace ℝ (Fin 1), HasFDerivAt w (rhs x • coord) x := fun x ↦ by
      let g : ℝ → ℝ := fun s ↦ (ε * μ) ^ (p - 1) * Real.exp ((p - 1) * μ * s)
      have hw_eq : w = g ∘ coord := by
        funext y
        dsimp only [w, g, Function.comp_def]
        simp only [coord, EuclideanSpace.coe_proj]
        rw [Real.mul_rpow (mul_nonneg hε.le hμ_pos.le) (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2
        ring
      have hg_deriv : HasDerivAt g (rhs x) (coord x) := by
        have h1 := ((Real.hasDerivAt_exp ((p - 1) * μ * coord x)).comp (coord x)
          ((hasDerivAt_id (coord x)).const_mul ((p - 1) * μ))).const_mul ((ε * μ) ^ (p - 1))
        refine h1.congr_deriv ?_
        have hvx_pos : 0 < v x := mul_pos hε (Real.exp_pos _)
        dsimp only [rhs]
        rw [one_mul, posPowerAbsorption_of_pos hvx_pos]
        dsimp only [v]
        rw [Real.mul_rpow hε.le (Real.exp_pos _).le, ← Real.exp_mul]
        have hmu : (ε * μ) ^ (p - 1) * ((p - 1) * μ) = ε ^ (p - 1) := by
          rw [Real.mul_rpow hε.le hμ_pos.le]
          calc ε ^ (p - 1) * μ ^ (p - 1) * ((p - 1) * μ)
              = ε ^ (p - 1) * ((p - 1) * (μ ^ (p - 1) * μ)) := by ring
            _ = ε ^ (p - 1) * ((p - 1) * μ ^ p) := by
                rw [← Real.rpow_add_one hμ_pos.ne', sub_add_cancel]
            _ = ε ^ (p - 1) * 1 := by rw [hμ_pow]
            _ = ε ^ (p - 1) := mul_one _
        calc (ε * μ) ^ (p - 1) * (Real.exp ((p - 1) * μ * coord x) * ((p - 1) * μ * 1))
            = ((ε * μ) ^ (p - 1) * ((p - 1) * μ)) * Real.exp ((p - 1) * μ * coord x) := by ring
          _ = ε ^ (p - 1) * Real.exp (μ * x 0 * (p - 1)) := by
              rw [hmu]; congr 2; simp [coord]; ring
      rw [hw_eq]
      exact hg_deriv.comp_hasFDerivAt x coord.hasFDerivAt
    have hw_loc : LocallyIntegrableOn w (Ω : Set (EuclideanSpace ℝ (Fin 1))) volume :=
      (((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul coord.continuous))).rpow_const
          fun _ ↦ Or.inr hp_sub.le).locallyIntegrable).locallyIntegrableOn _
    have hrhs_loc : LocallyIntegrableOn rhs (Ω : Set (EuclideanSpace ℝ (Fin 1))) volume :=
      (((continuous_posPowerAbsorption hp_sub).comp hv_c1.continuous).const_mul
        1).locallyIntegrable.locallyIntegrableOn _
    have hw_weakLine : HasWeakLineDerivOn volume Ω w rhs e₀ := by
      refine hasWeakLineDerivOn_of_hasLineDerivAt hw_loc hrhs_loc fun x _ ↦ ?_
      simpa [coord, e₀] using (hw_deriv x).hasLineDerivAt e₀
    obtain ⟨u, hu_val, hu_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ω) (p := ENNReal.ofReal p) isOpen_univ hv_c1.contDiffOn
      (isCompact_closedBall 0 2) Metric.ball_subset_closedBall (Set.subset_univ _)
    refine ⟨hv_c1.continuous.continuousOn, hv_pos, hv_bd, u, hu_val, fun φ ↦ ?_⟩
    have hflux_eq : ∀ x : EuclideanSpace ℝ (Fin 1), pLaplaceVec p (∇ v x) = w x • e₀ := fun x ↦ by
      have hcoeff_nn : 0 ≤ ε * μ * Real.exp (μ * x 0) :=
        mul_nonneg (mul_nonneg hε.le hμ_pos.le) (Real.exp_pos _).le
      have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
      have he₀_vec : pLaplaceVec p e₀ = e₀ := by
        rw [pLaplaceVec_def, he₀_norm, Real.one_rpow, one_smul]
      rw [hv_grad x, pLaplaceVec_smul_of_nonneg hp1 hcoeff_nn e₀, he₀_vec]
    have hgrad_ae : (fun x ↦ ⟪pLaplaceVec p (W1p.gradient u x),
        ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x e₀ * w x := by
      filter_upwards [hu_grad] with x hx
      rw [hx, hflux_eq x, real_inner_smul_left, real_inner_comm, inner_gradient_left,
        ((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv, mul_comm]
    have hlhs : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))),
          ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ =
        ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x e₀ • w x := by
      rw [integral_congr_ae hgrad_ae,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have hxφ : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin 1) → ℝ) :=
            fun h ↦ hx (φ.tsupport_subset h)
          have h0 : lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x e₀ = 0 := by
            rw [((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv,
              fderiv_of_notMem_tsupport ℝ hxφ, zero_apply]
          simp [h0]]
      rfl
    have hrhs_eq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))),
          -(1 * posPowerAbsorption (p - 1) (v x)) * φ x =
        -∫ x, (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x • rhs x := by
      rw [← integral_neg, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h), mul_zero]]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [rhs, smul_eq_mul, mul_comm]
    rw [hlhs, hrhs_eq, hw_weakLine.integral_lineDeriv_smul_eq_neg_integral_smul φ]
  · intro ρ₀ κ α hρ₀ hκ hα
    set ρ : ℝ := min ρ₀ (1 / (κ + 1))
    have hρ_pos : 0 < ρ := lt_min hρ₀ (by positivity)
    have hρ_le_ρ₀ : ρ ≤ ρ₀ := min_le_left _ _
    have hρ_le_κ : ρ ≤ 1 / (κ + 1) := min_le_right _ _
    set ε : ℝ := min 1 ((1 / 2) * ρ ^ α * Real.exp (-μ))
    have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
    have hε_le_one : ε ≤ 1 := min_le_left _ _
    have hε_le_exp : ε ≤ (1 / 2) * ρ ^ α * Real.exp (-μ) := min_le_right _ _
    refine ⟨ρ, ⟨hρ_pos, hρ_le_ρ₀⟩, ε, ⟨hε_pos, hε_le_one⟩, ?_⟩
    dsimp only
    have hsub_K : K ⊆ K ∩ {x | 0 < ε * Real.exp (μ * x 0) ∧
        ε * Real.exp (μ * x 0) < ρ ^ α} := fun x hx ↦ by
      refine ⟨hx, mul_pos hε_pos (Real.exp_pos _), ?_⟩
      have hle_exp : Real.exp (μ * x 0) ≤ Real.exp μ :=
        Real.exp_le_exp.mpr (by nlinarith [hx.2])
      calc ε * Real.exp (μ * x 0)
          ≤ ((1 / 2) * ρ ^ α * Real.exp (-μ)) * Real.exp μ :=
            mul_le_mul hε_le_exp hle_exp (Real.exp_pos _).le (by positivity)
        _ = (1 / 2) * ρ ^ α * (Real.exp (-μ) * Real.exp μ) := by ring
        _ = (1 / 2) * ρ ^ α := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ < ρ ^ α := by linarith [Real.rpow_pos_of_pos hρ_pos α]
    have hK_eq : K = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Set.Icc (-1 : ℝ) 1 := rfl
    have hK_fin : volume (K ∩ {x | 0 < ε * Real.exp (μ * x 0) ∧
        ε * Real.exp (μ * x 0) < ρ ^ α}) ≠ ∞ := by
      have hK_meas : volume K ≠ ∞ := by
        rw [hK_eq, (TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)).measure_preimage
          measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
        exact ENNReal.ofReal_ne_top
      exact ((measure_mono Set.inter_subset_left).trans_lt hK_meas.lt_top).ne
    have hvol_K : volume.real K = 2 := by
      rw [hK_eq, volume_real_preimage_proj_Icc (by norm_num)]; norm_num
    have hκρ_lt : κ * ρ < 2 := by
      have h1 : κ * ρ ≤ κ / (κ + 1) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hρ_le_κ hκ.le
      have h2 : κ / (κ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    exact hκρ_lt.trans_le (hvol_K ▸ measureReal_mono hsub_K hK_fin)
  · intro ρ hρ
    have hset : {x : EuclideanSpace ℝ (Fin 1) |
          x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < (ρ / 2) ∧ (ρ / 2) < ρ} =
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Set.Icc (0 : ℝ) 1 := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, EuclideanSpace.coe_proj]
      constructor
      · intro h
        exact h.1
      · intro hx
        exact ⟨hx, half_pos hρ, half_lt_self hρ⟩
    rw [hset, volume_real_preimage_proj_Icc zero_le_one, sub_zero]

/-- **Sharpness Without the PDE Constraint** (standard Lean axioms):
for `2 ≤ p` and `0 ≤ q < p - 1`, on `Ω = B₂(0) ⊆ ℝ¹` and `K = {x | x 0 ∈ [-1, 1]} ⊆ Ω`, the
single `C¹` nonnegative bounded function `v(x) = (max 0 (x 0)) ^ (2 * p / (p - 1 - q))` fails
the linear-in-`ρ` measure estimate of `daSilvaSalort_deadCore_measure_nondegeneracy`: its
transition set `{0 < v < ρ ^ (p / (p - 1 - q))}` has measure `ρ ^ (1 / 2)` on `K` for
`ρ ∈ (0, 1]`. -/
theorem deadCore_measure_sharpness_without_pde {p q : ℝ}
    (hp : 2 ≤ p) (hq0 : 0 ≤ q) (hqp : q < p - 1) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
    let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}
    let α : ℝ := p / (p - 1 - q)
    let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (max 0 (x 0)) ^ (2 * α)
    ContDiff ℝ 1 v ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))), 0 ≤ v x) ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))), |v x| ≤ (2 : ℝ) ^ (2 * α)) ∧
      ¬ ∃ ρ₀ κ : ℝ, 0 < ρ₀ ∧ 0 < κ ∧ ∀ ρ ∈ Set.Ioc 0 ρ₀,
        volume.real (K ∩ {x | 0 < v x ∧ v x < ρ ^ α}) ≤ κ * ρ := by
  intro Ω K α v
  have hp0 : 0 < p := by linarith
  have hsub : 0 < p - 1 - q := sub_pos.mpr hqp
  have hα_gt : 1 < α := (one_lt_div hsub).mpr (by linarith)
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt
  have h2α_gt : 1 < 2 * α := by linarith
  let coord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let f : ℝ → ℝ := fun s ↦ (max 0 s) ^ (2 * α)
  have hf_c1 : ContDiff ℝ 1 f := by
    refine contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_max_zero_rpow h2α_gt s).differentiableAt,
      ?_⟩
    rw [show deriv f = fun s ↦ (2 * α) * (max 0 s) ^ (2 * α - 1) from
      funext fun s ↦ (hasDerivAt_max_zero_rpow h2α_gt s).deriv]
    exact ((continuous_const.max continuous_id).rpow_const fun _ ↦
      Or.inr (sub_pos.mpr h2α_gt).le).const_mul _
  have hv_c1 : ContDiff ℝ 1 v := by
    rw [show v = f ∘ coord from rfl]
    exact hf_c1.comp coord.contDiff
  have hv_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))), 0 ≤ v x := fun x _ ↦
    Real.rpow_nonneg (le_max_left _ _) _
  have hv_bd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))), |v x| ≤ (2 : ℝ) ^ (2 * α) :=
    fun x hx ↦ by
      have hx_lt : ‖x‖ < 2 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
      have hx0_le : x 0 ≤ 2 := (le_abs_self _).trans
        ((norm_euclideanSpace_fin_one x).symm ▸ hx_lt.le)
      rw [abs_of_nonneg (hv_nn x hx)]
      exact Real.rpow_le_rpow (le_max_left _ _) (max_le (by norm_num) hx0_le) (by linarith)
  refine ⟨hv_c1, hv_nn, hv_bd, ?_⟩
  rintro ⟨ρ₀, κ, hρ₀, hκ, hbound⟩
  set ρ : ℝ := min 1 (min ρ₀ (1 / (κ + 1) ^ 2))
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (lt_min hρ₀ (by positivity))
  have hρ_le_one : ρ ≤ 1 := min_le_left _ _
  have hρ_le_ρ₀ : ρ ≤ ρ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_le_κ : ρ ≤ 1 / (κ + 1) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsqrt_pos : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ_pos _
  have hsqrt_le_one : ρ ^ (1 / 2 : ℝ) ≤ 1 :=
    (Real.rpow_le_rpow hρ_pos.le hρ_le_one (by norm_num)).trans_eq (Real.one_rpow _)
  have hsub_set : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹'
      Set.Ioo 0 (ρ ^ (1 / 2 : ℝ)) ⊆ K ∩ {x | 0 < v x ∧ v x < ρ ^ α} := by
    intro x hx
    change x 0 ∈ Set.Ioo 0 (ρ ^ (1 / 2 : ℝ)) at hx
    refine ⟨⟨by linarith [hx.1], hx.2.le.trans hsqrt_le_one⟩, ?_, ?_⟩
    · dsimp only [v]
      rw [max_eq_right hx.1.le]
      exact Real.rpow_pos_of_pos hx.1 _
    · dsimp only [v]
      rw [max_eq_right hx.1.le]
      have hlt : (x 0) ^ (2 * α) < (ρ ^ (1 / 2 : ℝ)) ^ (2 * α) :=
        Real.rpow_lt_rpow hx.1.le hx.2 (by linarith)
      rwa [← Real.rpow_mul hρ_pos.le, show (1 / 2 : ℝ) * (2 * α) = α by ring] at hlt
  have hK_eq : K = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Set.Icc (-1 : ℝ) 1 := rfl
  have hfin : volume (K ∩ {x | 0 < v x ∧ v x < ρ ^ α}) ≠ ∞ := by
    have hK_meas : volume K ≠ ∞ := by
      rw [hK_eq, (TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)).measure_preimage
        measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    exact ((measure_mono Set.inter_subset_left).trans_lt hK_meas.lt_top).ne
  have hmeas_ge : ρ ^ (1 / 2 : ℝ) ≤ volume.real (K ∩ {x | 0 < v x ∧ v x < ρ ^ α}) := by
    calc ρ ^ (1 / 2 : ℝ)
        = volume.real ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹'
            Set.Ioo 0 (ρ ^ (1 / 2 : ℝ))) := by
          rw [volume_real_preimage_proj_Ioo hsqrt_pos.le, sub_zero]
      _ ≤ volume.real (K ∩ {x | 0 < v x ∧ v x < ρ ^ α}) := measureReal_mono hsub_set hfin
  have hmeas_le : volume.real (K ∩ {x | 0 < v x ∧ v x < ρ ^ α}) ≤ κ * ρ :=
    hbound ρ ⟨hρ_pos, hρ_le_ρ₀⟩
  have hsqrt_le_κ : ρ ^ (1 / 2 : ℝ) ≤ 1 / (κ + 1) := by
    calc ρ ^ (1 / 2 : ℝ) ≤ (1 / (κ + 1) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hρ_pos.le hρ_le_κ (by norm_num)
      _ = ((1 / (κ + 1)) ^ 2) ^ (1 / 2 : ℝ) := by rw [div_pow, one_pow]
      _ = (1 / (κ + 1)) := by
          rw [← Real.rpow_natCast (1 / (κ + 1)) 2, ← Real.rpow_mul (by positivity)]
          norm_num
  have hρ_eq : ρ = ρ ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hρ_pos]
    norm_num
  have hκρ_lt : κ * ρ < ρ ^ (1 / 2 : ℝ) := by
    calc κ * ρ = (κ * ρ ^ (1 / 2 : ℝ)) * ρ ^ (1 / 2 : ℝ) := by
          conv_lhs => rw [hρ_eq]
          ring
      _ ≤ (κ * (1 / (κ + 1))) * ρ ^ (1 / 2 : ℝ) := by gcongr
      _ < 1 * ρ ^ (1 / 2 : ℝ) := by
          refine mul_lt_mul_of_pos_right ?_ hsqrt_pos
          rw [mul_one_div, div_lt_one (by linarith)]
          linarith
      _ = ρ ^ (1 / 2 : ℝ) := one_mul _
  linarith

/-- **Sharpness of Strict Absorption Positivity `0 < λ_min`** (standard Lean axioms):
when `λ₀ ≡ 0` (`λ_min = 0`), every positive constant `v ≡ ε` represents a `p`-harmonic weak
solution in `W^{1,p}(Ω)` of `-Δ_p u + 0 * posPowerAbsorption q v = 0`, yet no uniform `(ρ₀, κ)`
measure bound holds across `ε ∈ (0, 1]`. -/
theorem deadCore_measure_sharpness_lambda_zero {p q : ℝ} (hp : 1 ≤ p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
    let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}
    (∀ ε : ℝ, 0 < ε →
      let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ ε
      ∃ u : W1p volume Ω (ENNReal.ofReal p),
        W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))] v ∧
        ∀ φ : 𝓓(Ω, ℝ),
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))),
              ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ =
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 1))),
              -((0 : ℝ) * posPowerAbsorption q (v x)) * φ x) ∧
    (∀ (ρ₀ κ : ℝ), 0 < ρ₀ → 0 < κ → q < p - 1 →
      ∃ ρ ∈ Set.Ioc 0 ρ₀, ∃ ε ∈ Set.Ioc (0 : ℝ) 1,
        let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ ε
        κ * ρ < volume.real (K ∩ {x | 0 < v x ∧ v x < ρ ^ (p / (p - 1 - q))})) := by
  intro inst Ω K; let _ : Fact (1 ≤ ENNReal.ofReal p) := inst
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :=
    isFiniteMeasure_restrict.2 Metric.isBounded_ball.measure_lt_top.ne
  refine ⟨fun ε _ ↦ ?_, fun ρ₀ κ hρ₀ hκ hqp ↦ ?_⟩
  · dsimp only
    refine ⟨W1p.const ε, ?_, ?_⟩
    · rw [W1p.value_const]
      exact Lp.coeFn_const (ENNReal.ofReal p) _ ε
    · intro φ
      have hgrad0 : W1p.gradient (W1p.const ε : W1p volume Ω (ENNReal.ofReal p)) = 0 :=
        W1p.gradient_const ε
      have h0 : ⇑(0 : Lp (EuclideanSpace ℝ (Fin 1)) (ENNReal.ofReal p)
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))) =ᵐ[volume.restrict
            (Ω : Set (EuclideanSpace ℝ (Fin 1)))] 0 :=
        Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))
      have hzero : (fun x ↦ ⟪pLaplaceVec p (W1p.gradient (W1p.const ε : W1p volume Ω
          (ENNReal.ofReal p)) x), ∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x⟫_ℝ) =ᵐ[volume.restrict
          (Ω : Set (EuclideanSpace ℝ (Fin 1)))] fun _ ↦ (0 : ℝ) := by
        filter_upwards [h0] with x hx
        rw [hgrad0, hx, Pi.zero_apply, pLaplaceVec_zero, inner_zero_left]
      rw [integral_congr_ae hzero]
      simp
  · set ρ : ℝ := min ρ₀ (1 / (κ + 1))
    have hρ_pos : 0 < ρ := lt_min hρ₀ (by positivity)
    set α : ℝ := p / (p - 1 - q)
    set ε : ℝ := min 1 ((1 / 2) * ρ ^ α)
    have hε_pos : 0 < ε :=
      lt_min zero_lt_one (mul_pos (by norm_num) (Real.rpow_pos_of_pos hρ_pos α))
    refine ⟨ρ, ⟨hρ_pos, min_le_left _ _⟩, ε, ⟨hε_pos, min_le_left _ _⟩, ?_⟩
    have hε_lt : ε < ρ ^ α :=
      (min_le_right _ _).trans_lt (by linarith [Real.rpow_pos_of_pos hρ_pos α])
    have hset : K ∩ {x | 0 < ε ∧ ε < ρ ^ α} = K := by
      ext x
      simp [hε_pos, hε_lt]
    have hK_eq : K = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Set.Icc (-1 : ℝ) 1 := rfl
    have hvol_K : volume.real K = 2 := by
      rw [hK_eq, volume_real_preimage_proj_Icc (by norm_num)]; norm_num
    have hκρ_lt : κ * ρ < 2 := by
      have h1 : κ * ρ ≤ κ / (κ + 1) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) hκ.le
      have h2 : κ / (κ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    dsimp only
    rwa [hset, hvol_K]

end BaseCasesAndSharpness

end PaperLib.NonlinearPotentialPDE

end
