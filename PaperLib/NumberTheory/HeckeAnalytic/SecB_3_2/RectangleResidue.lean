module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Meromorphic.NormalForm
public import TauCeti.Analysis.Complex.Rectangle
public import TauCeti.Analysis.Contour.Curve.Rectangle
public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.Analysis.Meromorphic.Germ
public import TauCeti.Analysis.Meromorphic.PrincipalPart

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.PrincipalPart
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Residue.Theorem
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.Meromorphic.Counting.Basic
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Rectangle Contour Residue Formulas and Meromorphic Normal-Form Transfers

This module establishes the rectangular contour residue theorem for meromorphic products `Φ * f`
(where `Φ` is holomorphic on a neighborhood of the closed rectangle and `f` is meromorphic on an
open neighborhood `U` of the closed rectangle), together with residue product rules for `Φ * f` and
measure-zero / codiscrete transfers between raw functions and their meromorphic normal form
`toMeromorphicNFOn`.

When `f` has at most simple poles (`-1 ≤ meromorphicOrderAt f ρ`), the residue of `Φ * f` at `ρ`
is `Φ ρ * residue f ρ` (`TauCeti.Contour.residue_mul_of_analyticAt_of_neg_one_le`), recovering
manuscript equations `(B.3.2.3)` and `(B.3.2.4)`. For arbitrary pole orders
`-(N + 1) ≤ meromorphicOrderAt f ρ`, `TauCeti.Contour.residue_mul_of_analyticAt_eq_sum` expresses
`residue (fun z ↦ Φ z * f z) ρ` in terms of the principal-part coefficients
`(principalPart φ).coeff (k + 1)` and Taylor coefficients `iteratedDeriv k Φ ρ / k!`, and
`TauCeti.Contour.residue_mul_of_analyticAt_of_order_eq_neg_two` specializes to double poles.

## Main declarations

* `TauCeti.Contour.residue_mul_of_analyticAt_of_neg_one_le`,
  `TauCeti.Contour.residue_mul_of_analyticAt_eq_sum`,
  `TauCeti.Contour.residue_mul_const_div_sub_sq`,
  `TauCeti.Contour.residue_mul_of_analyticAt_of_order_eq_neg_two`: product rules for residues with
  an analytic factor.
* `TauCeti.Contour.ae_eq_toMeromorphicNFOn_verticalLine`,
  `TauCeti.Contour.ae_eq_toMeromorphicNFOn_horizontalSegment`,
  `TauCeti.Contour.intervalIntegral_mul_eq_toMeromorphicNFOn_horiz`,
  `TauCeti.Contour.intervalIntegral_mul_eq_toMeromorphicNFOn_vert`,
  `TauCeti.Contour.integral_rectBoundary_mul_eq_toMeromorphicNFOn`: codiscrete and a.e. transfers
  from raw `f` to `toMeromorphicNFOn f U`.
* `TauCeti.Contour.openRectPoles`, `TauCeti.Contour.openRectPoles_def`,
  `TauCeti.Contour.finite_openRectPoles_of_meromorphicOn`,
  `TauCeti.Contour.mem_openRectPoles_iff_of_finite`,
  `TauCeti.Contour.mem_openRectPoles_iff`,
  `TauCeti.Contour.sum_openRectPoles_eq_finsum`: finite pole set inside an open rectangle.
* `TauCeti.Contour.integral_rectBoundary_mul_eq_sum_residue`,
  `TauCeti.Contour.integral_rectBoundary_mul_edges_eq_sum_residue`,
  `TauCeti.Contour.integral_rectBoundary_mul_edges_eq_sum_residue_of_neg_one_le`: rectangle
  residue theorems for `Φ * f`, in full generality and in the simple-pole specialization.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval Nat

namespace TauCeti.Contour

/-! ### Product Rules for Residues with an Analytic Factor -/

/-- If `Φ` is analytic at `ρ` and `f` is meromorphic at `ρ` with at most a simple pole
(`-1 ≤ meromorphicOrderAt f ρ`), then `residue (fun z ↦ Φ z * f z) ρ = Φ ρ * residue f ρ`. -/
theorem residue_mul_of_analyticAt_of_neg_one_le {Φ f : ℂ → ℂ} {ρ : ℂ}
    (hΦ : AnalyticAt ℂ Φ ρ) (hf : MeromorphicAt f ρ) (hord : -1 ≤ meromorphicOrderAt f ρ) :
    residue (fun z ↦ Φ z * f z) ρ = Φ ρ * residue f ρ := by
  have hlim_f : Tendsto (fun z ↦ (z - ρ) * f z) (𝓝[≠] ρ) (𝓝 (residue f ρ)) :=
    tendsto_sub_mul_nhds_residue hf hord
  have hlim_Φ : Tendsto Φ (𝓝[≠] ρ) (𝓝 (Φ ρ)) :=
    hΦ.continuousAt.continuousWithinAt.tendsto
  have hprod : Tendsto (fun z ↦ (z - ρ) * (Φ z * f z)) (𝓝[≠] ρ) (𝓝 (Φ ρ * residue f ρ)) := by
    have hfun : (fun z ↦ (z - ρ) * (Φ z * f z)) = fun z ↦ Φ z * ((z - ρ) * f z) := by
      funext z; ring
    rw [hfun]
    exact hlim_Φ.mul hlim_f
  exact residue_eq_of_tendsto_sub_mul (hΦ.meromorphicAt.mul hf) hprod

/-- For `Φ` analytic at `ρ` and `φ : meromorphicGerms ℂ ρ` represented by `f` with pole order
at most `N + 1` (`-((N + 1 : ℕ) : ℤ) ≤ meromorphicOrderAt f ρ`), the residue of `Φ * f` at `ρ` is
the Cauchy-Leibniz pairing of the principal-part coefficients of `φ` with the Taylor coefficients
of `Φ` at `ρ`. -/
theorem residue_mul_of_analyticAt_eq_sum {Φ f : ℂ → ℂ} {ρ : ℂ}
    (hΦ : AnalyticAt ℂ Φ ρ) {ψ : TauCeti.meromorphicGerms ℂ ρ}
    (hψ : (ψ : Germ (𝓝[≠] ρ) ℂ) = f) (N : ℕ)
    (hord : ((-((N + 1 : ℕ) : ℤ)) : WithTop ℤ) ≤ meromorphicOrderAt f ρ) :
    residue (fun z ↦ Φ z * f z) ρ =
      ∑ k ∈ Finset.range (N + 1),
        (TauCeti.meromorphicGerms.principalPart ψ).coeff (k + 1) *
          (_root_.iteratedDeriv k Φ ρ / (k ! : ℂ)) := by
  have hf : MeromorphicAt f ρ :=
    TauCeti.coe_mem_meromorphicGerms.1 (hψ ▸ ψ.2)
  set P := TauCeti.meromorphicGerms.principalPart ψ
  obtain ⟨g, hg_an, hg_eq⟩ :=
    TauCeti.meromorphicGerms.exists_analyticAt_coe_sub_evalInvSub_principalPart ψ
  have hsplit_germ : (fun z ↦ f z - P.eval (z - ρ)⁻¹) =ᶠ[𝓝[≠] ρ] g := by
    rw [AddSubgroupClass.coe_sub, hψ, Polynomial.coe_evalInvSub, ← Germ.coe_sub, Germ.coe_eq]
      at hg_eq
    exact hg_eq
  have hdeg : P.natDegree ≤ N + 1 := by
    have hfin :=
      TauCeti.meromorphicGerms.natDegree_principalPart_mk_le (f := f) (a := ρ) hf
        (N := N + 1)
    have hmk : TauCeti.meromorphicGerms.mk f hf = ψ := by
      ext1
      rw [TauCeti.meromorphicGerms.coe_mk]
      exact hψ.symm
    rw [hmk] at hfin
    refine hfin (le_trans (le_of_eq ?_) hord)
    push_cast
    rfl
  have hsum_P : ∀ z ≠ ρ,
      P.eval (z - ρ)⁻¹ = ∑ k ∈ Finset.range (N + 1), P.coeff (k + 1) / (z - ρ) ^ (k + 1) := by
    intro z _
    have hP0 : P.coeff 0 = 0 := TauCeti.meromorphicGerms.coeff_zero_principalPart ψ
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
      Finset.sum_range_succ' (fun k ↦ P.coeff k * ((z - ρ)⁻¹) ^ k) (N + 1)]
    simp only [pow_zero, mul_one, hP0, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inv_pow, div_eq_mul_inv]
  have hΦf_eq : (fun z ↦ Φ z * f z) =ᶠ[𝓝[≠] ρ]
      (fun z ↦ Φ z * g z) +
        ∑ k ∈ Finset.range (N + 1), fun z ↦ P.coeff (k + 1) * (Φ z / (z - ρ) ^ (k + 1)) := by
    filter_upwards [hsplit_germ, self_mem_nhdsWithin] with z hgz hz
    have hfz : f z = g z + P.eval (z - ρ)⁻¹ := eq_add_of_sub_eq hgz
    simp only [Pi.add_apply, Finset.sum_apply]
    rw [hfz, mul_add, hsum_P z hz, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hterm_mero : ∀ k ∈ Finset.range (N + 1),
      MeromorphicAt (fun z ↦ P.coeff (k + 1) * (Φ z / (z - ρ) ^ (k + 1))) ρ := fun k _ ↦ by
    fun_prop
  have hzero : residue (fun z ↦ Φ z * g z) ρ = 0 :=
    residue_eq_zero_of_analyticAt (hΦ.mul hg_an)
  rw [residue_congr_nhdsNE hΦf_eq,
    residue_add (f := fun z ↦ Φ z * g z)
      (g := ∑ k ∈ Finset.range (N + 1), fun z ↦ P.coeff (k + 1) * (Φ z / (z - ρ) ^ (k + 1)))
      (hΦ.mul hg_an).meromorphicAt (MeromorphicAt.sum hterm_mero),
    hzero, zero_add, residue_sum (Finset.range (N + 1)) hterm_mero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [residue_const_mul, residue_div_sub_pow_of_analyticAt hΦ k]

/-- For `Φ` analytic at `ρ`, the residue of `Φ(z) * (c / (z - ρ) ^ 2)` at `ρ` is
`c * deriv Φ ρ`. -/
@[simp]
theorem residue_mul_const_div_sub_sq {Φ : ℂ → ℂ} {ρ c : ℂ} (hΦ : AnalyticAt ℂ Φ ρ) :
    residue (fun z ↦ Φ z * (c / (z - ρ) ^ 2)) ρ = c * _root_.deriv Φ ρ := by
  have hfun : (fun z ↦ Φ z * (c / (z - ρ) ^ 2)) =ᶠ[𝓝[≠] ρ]
      fun z ↦ c * (Φ z / (z - ρ) ^ (1 + 1)) :=
    Filter.Eventually.of_forall fun z ↦ by ring
  rw [residue_congr_nhdsNE hfun, residue_const_mul, residue_div_sub_pow_of_analyticAt hΦ 1,
    iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]

/-- For `Φ` analytic at `ρ` and `f` meromorphic at `ρ` with at most a double pole
(`f z = (z - ρ) ^ (-2 : ℤ) • g z` near `ρ` for `g` analytic at `ρ`), we have
`residue (Φ * f) ρ = Φ ρ * residue f ρ + deriv Φ ρ * g ρ`. -/
theorem residue_mul_of_analyticAt_of_order_eq_neg_two {Φ f g : ℂ → ℂ} {ρ : ℂ}
    (hΦ : AnalyticAt ℂ Φ ρ) (hg : AnalyticAt ℂ g ρ)
    (hfg : f =ᶠ[𝓝[≠] ρ] fun z ↦ (z - ρ) ^ (-2 : ℤ) • g z) :
    residue (fun z ↦ Φ z * f z) ρ = Φ ρ * residue f ρ + _root_.deriv Φ ρ * g ρ := by
  have hΦg : AnalyticAt ℂ (fun z ↦ Φ z * g z) ρ := hΦ.mul hg
  have hprod_eq : (fun z ↦ Φ z * f z) =ᶠ[𝓝[≠] ρ]
      fun z ↦ (z - ρ) ^ (-2 : ℤ) • (Φ z * g z) := by
    filter_upwards [hfg] with z hz
    simp only [hz, smul_eq_mul]
    ring
  rw [residue_eq_of_eventuallyEq_zpow_smul (n := -2) (by omega) hΦg hprod_eq,
    residue_eq_of_eventuallyEq_zpow_smul (n := -2) (by omega) hg hfg]
  have hidx : (-1 - (-2 : ℤ)).toNat = 1 := by omega
  rw [hidx, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, one_smul,
    iteratedDeriv_one, iteratedDeriv_one]
  have hderiv : _root_.deriv (fun z ↦ Φ z * g z) ρ =
      _root_.deriv Φ ρ * g ρ + Φ ρ * _root_.deriv g ρ :=
    deriv_mul hΦ.differentiableAt hg.differentiableAt
  rw [hderiv]
  ring

/-! ### Codiscrete and Measure-Zero Transfers to Normal Form -/

private lemma countable_toMeromorphicNFOn_ne_self {f : ℂ → ℂ} {U : Set ℂ}
    (hf : MeromorphicOn f U) :
    {z ∈ U | f z ≠ toMeromorphicNFOn f U z}.Countable := by
  have hcod : ({z | f z ≠ toMeromorphicNFOn f U z})ᶜ ∈ Filter.codiscreteWithin U := by
    have h := toMeromorphicNFOn_eqOn_codiscrete hf
    change {z | f z = toMeromorphicNFOn f U z} ∈ Filter.codiscreteWithin U at h
    convert h using 1
    ext z
    simp
  have hdisc := isDiscrete_of_codiscreteWithin hcod
  have hsub : {z ∈ U | f z ≠ toMeromorphicNFOn f U z} =
      {z | f z ≠ toMeromorphicNFOn f U z} ∩ U := by
    ext z; simp [and_comm]
  rw [hsub]
  exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdisc

private lemma ae_eq_toMeromorphicNFOn_of_injOn
    {f : ℂ → ℂ} {U : Set ℂ} {s : Set ℝ} {γ : ℝ → ℂ}
    (hf : MeromorphicOn f U) (hγ_inj : Set.InjOn γ s)
    (hγU : ∀ t ∈ s, γ t ∈ U) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ s → f (γ t) = toMeromorphicNFOn f U (γ t) := by
  let D : Set ℂ := {z ∈ U | f z ≠ toMeromorphicNFOn f U z}
  have hD_cnt : D.Countable := countable_toMeromorphicNFOn_ne_self hf
  have hpre_cnt : (s ∩ γ ⁻¹' D).Countable := by
    refine Set.countable_of_injective_of_countable_image
      (hγ_inj.mono Set.inter_subset_left) (hD_cnt.mono fun z hz ↦ ?_)
    obtain ⟨t, ht, rfl⟩ := hz
    exact ht.2
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ (s ∩ γ ⁻¹' D) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hpre_cnt.measure_zero (volume : Measure ℝ)
  filter_upwards [hae] with t ht hts
  by_contra hne
  exact ht ⟨hts, hγU t hts, hne⟩

/-- Along any vertical line `t ↦ σ + t * I` inside `U`, `f` agrees almost everywhere with its
meromorphic normal form `toMeromorphicNFOn f U`. -/
theorem ae_eq_toMeromorphicNFOn_verticalLine
    {f : ℂ → ℂ} {U : Set ℂ} {σ : ℝ}
    (hf : MeromorphicOn f U) (hσU : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * I ∈ U) :
    (fun t : ℝ ↦ f ((σ : ℂ) + (t : ℂ) * I)) =ᵐ[volume]
      fun t : ℝ ↦ toMeromorphicNFOn f U ((σ : ℂ) + (t : ℂ) * I) := by
  have hinj : Function.Injective (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * I) := by
    intro t₁ t₂ h
    simpa using congrArg Complex.im h
  filter_upwards [ae_eq_toMeromorphicNFOn_of_injOn hf
    (fun _ _ _ _ h ↦ hinj h) (fun t _ ↦ hσU t)] with t ht
  exact ht (Set.mem_univ t)

/-- Along any horizontal segment `x ↦ x + T * I` inside `U` over `[[c, d]]`, `f` agrees almost
everywhere on `volume.restrict [[c, d]]` with `toMeromorphicNFOn f U`. -/
theorem ae_eq_toMeromorphicNFOn_horizontalSegment
    {f : ℂ → ℂ} {U : Set ℂ} {c d T : ℝ}
    (hf : MeromorphicOn f U)
    (hsegU : ∀ x ∈ [[c, d]], (x : ℂ) + (T : ℂ) * I ∈ U) :
    ∀ᵐ x : ℝ ∂((volume : Measure ℝ).restrict [[c, d]]),
      f ((x : ℂ) + (T : ℂ) * I) = toMeromorphicNFOn f U ((x : ℂ) + (T : ℂ) * I) := by
  have hinj : Function.Injective (fun x : ℝ ↦ (x : ℂ) + (T : ℂ) * I) := by
    intro x₁ x₂ h
    simpa using congrArg Complex.re h
  rw [ae_restrict_iff' (measurableSet_uIcc (α := ℝ))]
  exact ae_eq_toMeromorphicNFOn_of_injOn hf (fun _ _ _ _ h ↦ hinj h) hsegU

/-- Multiplying by `Φ`, horizontal interval integrals of `Φ * f` and
`Φ * toMeromorphicNFOn f U` agree. -/
theorem intervalIntegral_mul_eq_toMeromorphicNFOn_horiz
    (Φ : ℂ → ℂ) {f : ℂ → ℂ} {U : Set ℂ} {c d T : ℝ}
    (hf : MeromorphicOn f U) (hsegU : ∀ x ∈ [[c, d]], (x : ℂ) + (T : ℂ) * I ∈ U) :
    ∫ x : ℝ in c..d, Φ ((x : ℂ) + (T : ℂ) * I) * f ((x : ℂ) + (T : ℂ) * I) =
      ∫ x : ℝ in c..d,
        Φ ((x : ℂ) + (T : ℂ) * I) * toMeromorphicNFOn f U ((x : ℂ) + (T : ℂ) * I) := by
  refine intervalIntegral.integral_congr_ae ?_
  have hinj : Function.Injective (fun x : ℝ ↦ (x : ℂ) + (T : ℂ) * I) := by
    intro x₁ x₂ h
    simpa using congrArg Complex.re h
  have hae := ae_eq_toMeromorphicNFOn_of_injOn hf (fun _ _ _ _ h ↦ hinj h) hsegU
  filter_upwards [hae] with x hx hmem
  rw [hx (Set.uIoc_subset_uIcc hmem)]

/-- Multiplying by `Φ`, vertical interval integrals of `Φ * f` and
`Φ * toMeromorphicNFOn f U` agree. -/
theorem intervalIntegral_mul_eq_toMeromorphicNFOn_vert
    (Φ : ℂ → ℂ) {f : ℂ → ℂ} {U : Set ℂ} {σ y₁ y₂ : ℝ}
    (hf : MeromorphicOn f U) (hsegU : ∀ y ∈ [[y₁, y₂]], (σ : ℂ) + (y : ℂ) * I ∈ U) :
    ∫ y : ℝ in y₁..y₂, Φ ((σ : ℂ) + (y : ℂ) * I) * f ((σ : ℂ) + (y : ℂ) * I) =
      ∫ y : ℝ in y₁..y₂,
        Φ ((σ : ℂ) + (y : ℂ) * I) * toMeromorphicNFOn f U ((σ : ℂ) + (y : ℂ) * I) := by
  refine intervalIntegral.integral_congr_ae ?_
  have hinj : Function.Injective (fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * I) := by
    intro y₁' y₂' h
    simpa using congrArg Complex.im h
  have hae := ae_eq_toMeromorphicNFOn_of_injOn hf (fun _ _ _ _ h ↦ hinj h) hsegU
  filter_upwards [hae] with y hy hmem
  rw [hy (Set.uIoc_subset_uIcc hmem)]

private lemma rectBoundary_injOn_Ioo_zero_one {z w : ℂ} (hre : z.re < w.re) :
    Set.InjOn (rectBoundary z w) (Ioo (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ h
  have h1 : rectBoundary z w t₁ = (z.re + t₁ * (w.re - z.re) : ℝ) + z.im * I :=
    rectBoundary_of_mem_Icc_zero_one (Ioo_subset_Icc_self ht₁)
  have h2 : rectBoundary z w t₂ = (z.re + t₂ * (w.re - z.re) : ℝ) + z.im * I :=
    rectBoundary_of_mem_Icc_zero_one (Ioo_subset_Icc_self ht₂)
  rw [h1, h2] at h
  have hre_eq := congrArg Complex.re h
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero] at hre_eq
  exact mul_right_cancel₀ (sub_ne_zero.mpr hre.ne') (add_left_cancel hre_eq)

private lemma rectBoundary_injOn_Ioo_one_two {z w : ℂ} (him : z.im < w.im) :
    Set.InjOn (rectBoundary z w) (Ioo (1 : ℝ) 2) := by
  intro t₁ ht₁ t₂ ht₂ h
  have h1 : rectBoundary z w t₁ = w.re + (z.im + (t₁ - 1) * (w.im - z.im) : ℝ) * I :=
    rectBoundary_of_mem_Icc_one_two (Ioo_subset_Icc_self ht₁)
  have h2 : rectBoundary z w t₂ = w.re + (z.im + (t₂ - 1) * (w.im - z.im) : ℝ) * I :=
    rectBoundary_of_mem_Icc_one_two (Ioo_subset_Icc_self ht₂)
  rw [h1, h2] at h
  have him_eq := congrArg Complex.im h
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add] at him_eq
  linarith [mul_right_cancel₀ (sub_ne_zero.mpr him.ne') (add_left_cancel him_eq)]

private lemma rectBoundary_injOn_Ioo_two_three {z w : ℂ} (hre : z.re < w.re) :
    Set.InjOn (rectBoundary z w) (Ioo (2 : ℝ) 3) := by
  intro t₁ ht₁ t₂ ht₂ h
  have h1 : rectBoundary z w t₁ = (w.re + (t₁ - 2) * (z.re - w.re) : ℝ) + w.im * I :=
    rectBoundary_of_mem_Icc_two_three (Ioo_subset_Icc_self ht₁)
  have h2 : rectBoundary z w t₂ = (w.re + (t₂ - 2) * (z.re - w.re) : ℝ) + w.im * I :=
    rectBoundary_of_mem_Icc_two_three (Ioo_subset_Icc_self ht₂)
  rw [h1, h2] at h
  have hre_eq := congrArg Complex.re h
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero] at hre_eq
  linarith [mul_right_cancel₀ (sub_ne_zero.mpr hre.ne) (add_left_cancel hre_eq)]

private lemma rectBoundary_injOn_Ioo_three_four {z w : ℂ} (him : z.im < w.im) :
    Set.InjOn (rectBoundary z w) (Ioo (3 : ℝ) 4) := by
  intro t₁ ht₁ t₂ ht₂ h
  have h1 : rectBoundary z w t₁ = z.re + (w.im + (t₁ - 3) * (z.im - w.im) : ℝ) * I :=
    rectBoundary_of_mem_Icc_three_four (Ioo_subset_Icc_self ht₁)
  have h2 : rectBoundary z w t₂ = z.re + (w.im + (t₂ - 3) * (z.im - w.im) : ℝ) * I :=
    rectBoundary_of_mem_Icc_three_four (Ioo_subset_Icc_self ht₂)
  rw [h1, h2] at h
  have him_eq := congrArg Complex.im h
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add] at him_eq
  linarith [mul_right_cancel₀ (sub_ne_zero.mpr him.ne) (add_left_cancel him_eq)]

/-- Around a non-degenerate rectangle boundary `rectBoundary z w` (`z.re < w.re`, `z.im < w.im`)
contained in `U`, the contour integral of
`deriv (rectBoundary z w) t • (Φ * f) (rectBoundary z w t)` agrees with that of
`Φ * toMeromorphicNFOn f U`. -/
theorem integral_rectBoundary_mul_eq_toMeromorphicNFOn
    (Φ : ℂ → ℂ) {f : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}
    (hre : z.re < w.re) (him : z.im < w.im)
    (hf : MeromorphicOn f U) (hrectU : Rectangle z w ⊆ U) :
    ∫ t in (0 : ℝ)..4,
        deriv (rectBoundary z w) t •
          (Φ (rectBoundary z w t) * f (rectBoundary z w t)) =
      ∫ t in (0 : ℝ)..4,
        deriv (rectBoundary z w) t •
          (Φ (rectBoundary z w t) * toMeromorphicNFOn f U (rectBoundary z w t)) := by
  refine intervalIntegral.integral_congr_ae ?_
  have h01 := ae_eq_toMeromorphicNFOn_of_injOn hf
    (rectBoundary_injOn_Ioo_zero_one hre) fun _ _ ↦ hrectU (rectBoundary_mem_rectangle _)
  have h12 := ae_eq_toMeromorphicNFOn_of_injOn hf
    (rectBoundary_injOn_Ioo_one_two him) fun _ _ ↦ hrectU (rectBoundary_mem_rectangle _)
  have h23 := ae_eq_toMeromorphicNFOn_of_injOn hf
    (rectBoundary_injOn_Ioo_two_three hre) fun _ _ ↦ hrectU (rectBoundary_mem_rectangle _)
  have h34 := ae_eq_toMeromorphicNFOn_of_injOn hf
    (rectBoundary_injOn_Ioo_three_four him) fun _ _ ↦ hrectU (rectBoundary_mem_rectangle _)
  have hpts : ∀ c : ℝ, ∀ᵐ t ∂(volume : Measure ℝ), t ≠ c := fun c ↦ by
    rw [ae_iff]
    convert (Set.countable_singleton c).measure_zero (volume : Measure ℝ) using 2
    ext t
    simp
  filter_upwards [h01, h12, h23, h34, hpts 1, hpts 2, hpts 3, hpts 4] with
      t ht01 ht12 ht23 ht34 hn1 hn2 hn3 hn4 htIoc
  rw [Set.uIoc_of_le (by norm_num)] at htIoc
  have ht04 : 0 < t ∧ t < 4 := ⟨htIoc.1, lt_of_le_of_ne htIoc.2 hn4⟩
  have hfeq : f (rectBoundary z w t) = toMeromorphicNFOn f U (rectBoundary z w t) := by
    by_cases h1 : t < 1
    · exact ht01 ⟨ht04.1, h1⟩
    · have h1' : 1 < t := lt_of_le_of_ne (not_lt.mp h1) hn1.symm
      by_cases h2 : t < 2
      · exact ht12 ⟨h1', h2⟩
      · have h2' : 2 < t := lt_of_le_of_ne (not_lt.mp h2) hn2.symm
        by_cases h3 : t < 3
        · exact ht23 ⟨h2', h3⟩
        · have h3' : 3 < t := lt_of_le_of_ne (not_lt.mp h3) hn3.symm
          exact ht34 ⟨h3', ht04.2⟩
  rw [hfeq]

/-! ### Finite Pole Set Inside an Open Rectangle -/

/-- The finite set of poles of `f` inside the open rectangle `Ioo z.re w.re ×ℂ Ioo z.im w.im`.
When infinitely many poles lie in the open rectangle (e.g. off the meromorphic domain), this is
defined as `∅` by `Set.Finite.toFinset` / `dif_neg` fallback. -/
def openRectPoles (f : ℂ → ℂ) (z w : ℂ) : Finset ℂ :=
  have _ := Classical.propDecidable ({ρ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im |
    meromorphicOrderAt f ρ < 0}.Finite)
  if h : {ρ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im | meromorphicOrderAt f ρ < 0}.Finite then
    h.toFinset
  else
    ∅

theorem openRectPoles_def (f : ℂ → ℂ) (z w : ℂ) :
    openRectPoles f z w =
      @dite _ _ (Classical.propDecidable _)
        (fun h : {ρ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im | meromorphicOrderAt f ρ < 0}.Finite ↦
          h.toFinset)
        (fun _ ↦ ∅) :=
  rfl

/-- If `f` is meromorphic on a set `U` containing the closed rectangle `Rectangle z w`, then
`f` has only finitely many poles in the open rectangle `Ioo z.re w.re ×ℂ Ioo z.im w.im`. -/
theorem finite_openRectPoles_of_meromorphicOn {f : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}
    (hf : MeromorphicOn f U) (hrectU : Rectangle z w ⊆ U) :
    {ρ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im | meromorphicOrderAt f ρ < 0}.Finite := by
  have hdiv : (Rectangle z w ∩ Function.support (MeromorphicOn.divisor f U)).Finite :=
    MeromorphicOn.divisor_finite_inter_support_of_isCompact
      (isCompact_uIcc.reProdIm isCompact_uIcc) hrectU subset_rfl
  refine hdiv.subset fun ρ hρ ↦ ?_
  have hρ_rect : ρ ∈ Rectangle z w :=
    ⟨Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hρ.1.1),
      Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hρ.1.2)⟩
  have hρU : ρ ∈ U := hrectU hρ_rect
  have hord_lt : meromorphicOrderAt f ρ < 0 := hρ.2
  have hord_ne_top : meromorphicOrderAt f ρ ≠ ⊤ := hord_lt.ne_top
  refine ⟨hρ_rect, ?_⟩
  rw [Function.mem_support, hf.divisor_apply hρU]
  intro huntop
  have hzero : meromorphicOrderAt f ρ = (0 : ℤ) := by
    rw [← WithTop.coe_untop₀_of_ne_top hord_ne_top, huntop]
  rw [hzero] at hord_lt
  exact lt_irrefl 0 hord_lt

@[simp]
theorem mem_openRectPoles_iff_of_finite {f : ℂ → ℂ} {z w ρ : ℂ}
    (hfin : {ξ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im | meromorphicOrderAt f ξ < 0}.Finite) :
    ρ ∈ openRectPoles f z w ↔ ρ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im ∧ meromorphicOrderAt f ρ < 0 := by
  rw [openRectPoles_def, dite_eq_left hfin, Set.Finite.mem_toFinset, Set.mem_sep_iff]

theorem mem_openRectPoles_iff {f : ℂ → ℂ} {U : Set ℂ} {z w ρ : ℂ}
    (hf : MeromorphicOn f U) (hrectU : Rectangle z w ⊆ U) :
    ρ ∈ openRectPoles f z w ↔ ρ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im ∧ meromorphicOrderAt f ρ < 0 :=
  mem_openRectPoles_iff_of_finite (finite_openRectPoles_of_meromorphicOn hf hrectU)

theorem sum_openRectPoles_eq_finsum {f : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}
    (hf : MeromorphicOn f U) (hrectU : Rectangle z w ⊆ U) (g : ℂ → ℂ)
    (hg_zero : ∀ ρ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im, 0 ≤ meromorphicOrderAt f ρ → g ρ = 0) :
    ∑ ρ ∈ openRectPoles f z w, g ρ =
      ∑ᶠ ρ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im, g ρ := by
  classical
  have hfin := finite_openRectPoles_of_meromorphicOn hf hrectU
  have hsup : ((Ioo z.re w.re ×ℂ Ioo z.im w.im) ∩ Function.support g).Finite := by
    refine hfin.subset fun ρ hρ ↦ ⟨hρ.1, ?_⟩
    by_contra! hnonneg
    exact hρ.2 (hg_zero ρ hρ.1 hnonneg)
  rw [finsum_mem_eq_sum _ hsup]
  refine (Finset.sum_subset (fun ρ hρ ↦ ?_) fun ρ hρ hnρ ↦ ?_).symm
  · rw [Set.Finite.mem_toFinset, Set.mem_inter_iff, Function.mem_support] at hρ
    rw [mem_openRectPoles_iff hf hrectU]
    refine ⟨hρ.1, ?_⟩
    by_contra! hnonneg
    exact hρ.2 (hg_zero ρ hρ.1 hnonneg)
  · rw [Set.Finite.mem_toFinset, Set.mem_inter_iff, Function.mem_support, not_and_or] at hnρ
    rcases hnρ with hnrect | hg0
    · exact False.elim (hnrect ((mem_openRectPoles_iff hf hrectU).1 hρ).1)
    · simpa only [not_not] using hg0

/-! ### Rectangle Residue Theorems for `Φ * f` -/

private lemma openRectPoles_subset_rectangle {f : ℂ → ℂ} {U : Set ℂ} {z w ρ : ℂ}
    (hf : MeromorphicOn f U) (hrectU : Rectangle z w ⊆ U) (hρ : ρ ∈ openRectPoles f z w) :
    ρ ∈ Rectangle z w := by
  have hmem := ((mem_openRectPoles_iff hf hrectU).1 hρ).1
  exact ⟨Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hmem.1),
    Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hmem.2)⟩

/-- **Rectangle Residue Theorem (general contour form)**. Let `z, w : ℂ` satisfy `z.re < w.re`
and `z.im < w.im`, let `U` be an open set containing `Rectangle z w`, let `Φ` be analytic on a
neighborhood of `Rectangle z w`, and let `f` be meromorphic on `U` with no poles on
`frontier (Rectangle z w)`. Then
`(2πi)⁻¹ ∫₀⁴ γ'(t) Φ(γ(t)) f(γ(t)) dt = ∑_{ρ ∈ openRectPoles f z w} Res_{s = ρ} (Φ(s) f(s))`. -/
theorem integral_rectBoundary_mul_eq_sum_residue
    {Φ f : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}
    (hre : z.re < w.re) (him : z.im < w.im)
    (hU : IsOpen U) (hrectU : Rectangle z w ⊆ U)
    (hΦ : AnalyticOnNhd ℂ Φ (Rectangle z w))
    (hf : MeromorphicOn f U)
    (hno_poles : ∀ ζ ∈ frontier (Rectangle z w), 0 ≤ meromorphicOrderAt f ζ) :
    (2 * Real.pi * I)⁻¹ *
        ∫ t in (0 : ℝ)..4,
          deriv (rectBoundary z w) t • (Φ (rectBoundary z w t) * f (rectBoundary z w t)) =
      ∑ ρ ∈ openRectPoles f z w, residue (fun s ↦ Φ s * f s) ρ := by
  set F : ℂ → ℂ := toMeromorphicNFOn f U
  set S : Finset ℂ := openRectPoles f z w
  have hF_nf : MeromorphicNFOn F U := meromorphicNFOn_toMeromorphicNFOn f U
  have hF_mero : MeromorphicOn F U := hF_nf.meromorphicOn
  set V : Set ℂ := {s ∈ U | AnalyticAt ℂ Φ s ∧ (s ∈ S ∨ AnalyticAt ℂ F s)}
  have hrectV : Rectangle z w ⊆ V := by
    intro s hs
    refine ⟨hrectU hs, hΦ s hs, ?_⟩
    by_cases hfr : s ∈ frontier (Rectangle z w)
    · right
      have h0 : 0 ≤ meromorphicOrderAt F s := by
        rw [meromorphicOrderAt_toMeromorphicNFOn hf (hrectU hs)]
        exact hno_poles s hfr
      exact (hF_nf (hrectU hs)).meromorphicOrderAt_nonneg_iff_analyticAt.1 h0
    · have hint : s ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im :=
        mem_Ioo_reProdIm_of_mem_rectangle hre.le him.le hs hfr
      rcases lt_or_ge (meromorphicOrderAt f s) 0 with hlt | hge
      · left
        exact (mem_openRectPoles_iff hf hrectU).2 ⟨hint, hlt⟩
      · right
        have h0 : 0 ≤ meromorphicOrderAt F s := by
          rw [meromorphicOrderAt_toMeromorphicNFOn hf (hrectU hs)]
          exact hge
        exact (hF_nf (hrectU hs)).meromorphicOrderAt_nonneg_iff_analyticAt.1 h0
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    have hsU : s ∈ U := hs.1
    have hsΦ : AnalyticAt ℂ Φ s := hs.2.1
    have h1 : U ∈ 𝓝 s := hU.mem_nhds hsU
    have h2 : {z | AnalyticAt ℂ Φ z} ∈ 𝓝 s := (isOpen_analyticAt ℂ Φ).mem_nhds hsΦ
    have h3 : {z | z ∈ S ∨ AnalyticAt ℂ F z} ∈ 𝓝 s := by
      rcases hs.2.2 with hsS | hsF
      · have hne : ∀ᶠ w in 𝓝[≠] s, AnalyticAt ℂ F w :=
          (hF_mero s hsU).eventually_analyticAt
        rw [eventually_nhdsWithin_iff] at hne
        filter_upwards [hne] with w hw
        by_cases hws : w = s
        · exact Or.inl (hws ▸ hsS)
        · exact Or.inr (hw hws)
      · exact Filter.mem_of_superset ((isOpen_analyticAt ℂ F).mem_nhds hsF) fun _ hw ↦ Or.inr hw
    filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
    exact ⟨hw1, hw2, hw3⟩
  have hG_diff : DifferentiableOn ℂ (fun s ↦ Φ s * F s) (V \ (S : Set ℂ)) := by
    intro s hs
    have hsΦ : AnalyticAt ℂ Φ s := hs.1.2.1
    have hsF : AnalyticAt ℂ F s := by
      rcases hs.1.2.2 with hsS | hsF
      · exact False.elim (hs.2 hsS)
      · exact hsF
    exact (hsΦ.mul hsF).differentiableAt.differentiableWithinAt
  have hG_mero : ∀ s ∈ S, s ∈ V → MeromorphicAt (fun z ↦ Φ z * F z) s := by
    intro s _ hsV
    exact hsV.2.1.meromorphicAt.mul (hF_mero s hsV.1)
  have hoff : ∀ t ∈ [[(0 : ℝ), 4]], rectBoundary z w t ∉ (S : Set ℂ) := by
    intro t _ htS
    have hfr : rectBoundary z w t ∈ frontier (Rectangle z w) := rectBoundary_mem_frontier t
    have hint : rectBoundary z w t ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im :=
      ((mem_openRectPoles_iff hf hrectU).1 htS).1
    rw [← interior_rectangle hre.le him.le] at hint
    exact disjoint_left.1 disjoint_interior_frontier hint hfr
  have hres_thm := classicalResidueTheorem_nullHomologous hV_open hG_diff hG_mero
    (isPiecewiseC1On_rectBoundary z w) (fun t _ ↦ hrectV (rectBoundary_mem_rectangle t))
    (by simp) hoff (isNullHomologous_rectBoundary hrectV)
  rw [integral_rectBoundary_mul_eq_toMeromorphicNFOn Φ hre him hf hrectU, hres_thm,
    ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  have hρ_rect : ρ ∈ Rectangle z w := openRectPoles_subset_rectangle hf hrectU hρ
  have hρ_open : ρ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im :=
    ((mem_openRectPoles_iff hf hrectU).1 hρ).1
  have hwind : windingNumber (rectBoundary z w) 0 4 ρ = 1 :=
    windingNumber_rectBoundary_eq_one hρ_open
  rw [hwind, one_mul]
  refine residue_congr_nhdsNE ?_
  filter_upwards [hf.toMeromorphicNFOn_eq_self_on_nhdsNE (hrectU hρ_rect)] with s hs
  change Φ s * toMeromorphicNFOn f U s = Φ s * f s
  rw [hs]

/-- **Rectangle Residue Theorem (4-edge contour decomposition, general pole orders)**. Under the
hypotheses of `integral_rectBoundary_mul_eq_sum_residue`, expanding the boundary integral over
`rectBoundary z w` decomposes the residue sum into the signed difference of the vertical-edge
integrals and horizontal-edge integrals:
`-(2πi)⁻¹ i ∫_{z.im}^{w.im} ... + (2πi)⁻¹ i ∫_{z.im}^{w.im} ...`
`- (2πi)⁻¹ ∫_{z.re}^{w.re} ... + (2πi)⁻¹ ∫_{z.re}^{w.re} ...`. -/
theorem integral_rectBoundary_mul_edges_eq_sum_residue
    {Φ f : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}
    (hre : z.re < w.re) (him : z.im < w.im)
    (hU : IsOpen U) (hrectU : Rectangle z w ⊆ U)
    (hΦ : AnalyticOnNhd ℂ Φ (Rectangle z w))
    (hf : MeromorphicOn f U)
    (hno_poles : ∀ ζ ∈ frontier (Rectangle z w), 0 ≤ meromorphicOrderAt f ζ) :
    -((2 * Real.pi * I)⁻¹ *
          (I * ∫ y : ℝ in z.im..w.im, Φ (z.re + y * I) * f (z.re + y * I))) +
        (2 * Real.pi * I)⁻¹ *
          (I * ∫ y : ℝ in z.im..w.im, Φ (w.re + y * I) * f (w.re + y * I)) -
        (2 * Real.pi * I)⁻¹ *
          (∫ x : ℝ in z.re..w.re, Φ (x + w.im * I) * f (x + w.im * I)) +
        (2 * Real.pi * I)⁻¹ *
          (∫ x : ℝ in z.re..w.re, Φ (x + z.im * I) * f (x + z.im * I)) =
      ∑ ρ ∈ openRectPoles f z w, residue (fun s ↦ Φ s * f s) ρ := by
  set F : ℂ → ℂ := toMeromorphicNFOn f U
  have hF_nf : MeromorphicNFOn F U := meromorphicNFOn_toMeromorphicNFOn f U
  have hF_cont : ContinuousOn (fun s ↦ Φ s * F s) (frontier (Rectangle z w)) := by
    intro ζ hζ
    have hζ_rect : ζ ∈ Rectangle z w := (isClosed_rectangle z w).frontier_subset hζ
    have h0 : 0 ≤ meromorphicOrderAt F ζ := by
      rw [meromorphicOrderAt_toMeromorphicNFOn hf (hrectU hζ_rect)]
      exact hno_poles ζ hζ
    have hFζ : AnalyticAt ℂ F ζ :=
      (hF_nf (hrectU hζ_rect)).meromorphicOrderAt_nonneg_iff_analyticAt.1 h0
    exact ((hΦ ζ hζ_rect).mul hFζ).continuousAt.continuousWithinAt
  have hedge := Complex.integral_rectBoundary hF_cont
  have hres := integral_rectBoundary_mul_eq_sum_residue hre him hU hrectU hΦ hf hno_poles
  rw [integral_rectBoundary_mul_eq_toMeromorphicNFOn Φ hre him hf hrectU, hedge] at hres
  have hhoriz_bot :
      ∫ x : ℝ in z.re..w.re, Φ (x + z.im * I) * F (x + z.im * I) =
        ∫ x : ℝ in z.re..w.re, Φ (x + z.im * I) * f (x + z.im * I) :=
    (intervalIntegral_mul_eq_toMeromorphicNFOn_horiz Φ hf fun x hx ↦ hrectU
      ⟨by simp [hx], by simp⟩).symm
  have hhoriz_top :
      ∫ x : ℝ in z.re..w.re, Φ (x + w.im * I) * F (x + w.im * I) =
        ∫ x : ℝ in z.re..w.re, Φ (x + w.im * I) * f (x + w.im * I) :=
    (intervalIntegral_mul_eq_toMeromorphicNFOn_horiz Φ hf fun x hx ↦ hrectU
      ⟨by simp [hx], by simp⟩).symm
  have hvert_left :
      ∫ y : ℝ in z.im..w.im, Φ (z.re + y * I) * F (z.re + y * I) =
        ∫ y : ℝ in z.im..w.im, Φ (z.re + y * I) * f (z.re + y * I) :=
    (intervalIntegral_mul_eq_toMeromorphicNFOn_vert Φ hf fun y hy ↦ hrectU
      ⟨by simp, by simp [hy]⟩).symm
  have hvert_right :
      ∫ y : ℝ in z.im..w.im, Φ (w.re + y * I) * F (w.re + y * I) =
        ∫ y : ℝ in z.im..w.im, Φ (w.re + y * I) * f (w.re + y * I) :=
    (intervalIntegral_mul_eq_toMeromorphicNFOn_vert Φ hf fun y hy ↦ hrectU
      ⟨by simp, by simp [hy]⟩).symm
  rw [← hres, hhoriz_bot, hhoriz_top, hvert_left, hvert_right]
  simp only [smul_eq_mul]
  ring

/-- **Rectangle Residue Theorem (4-edge contour decomposition, at most simple poles)**,
corresponding to manuscript equations `(B.3.2.3)` and `(B.3.2.4)` when every pole of `f` inside
`Ioo z.re w.re ×ℂ Ioo z.im w.im` is simple (`-1 ≤ meromorphicOrderAt f ρ`). -/
theorem integral_rectBoundary_mul_edges_eq_sum_residue_of_neg_one_le
    {Φ f : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}
    (hre : z.re < w.re) (him : z.im < w.im)
    (hU : IsOpen U) (hrectU : Rectangle z w ⊆ U)
    (hΦ : AnalyticOnNhd ℂ Φ (Rectangle z w))
    (hf : MeromorphicOn f U)
    (hno_poles : ∀ ζ ∈ frontier (Rectangle z w), 0 ≤ meromorphicOrderAt f ζ)
    (hsimple : ∀ ρ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im, -1 ≤ meromorphicOrderAt f ρ) :
    -((2 * Real.pi * I)⁻¹ *
          (I * ∫ y : ℝ in z.im..w.im, Φ (z.re + y * I) * f (z.re + y * I))) +
        (2 * Real.pi * I)⁻¹ *
          (I * ∫ y : ℝ in z.im..w.im, Φ (w.re + y * I) * f (w.re + y * I)) -
        (2 * Real.pi * I)⁻¹ *
          (∫ x : ℝ in z.re..w.re, Φ (x + w.im * I) * f (x + w.im * I)) +
        (2 * Real.pi * I)⁻¹ *
          (∫ x : ℝ in z.re..w.re, Φ (x + z.im * I) * f (x + z.im * I)) =
      ∑ ρ ∈ openRectPoles f z w, Φ ρ * residue f ρ := by
  rw [integral_rectBoundary_mul_edges_eq_sum_residue hre him hU hrectU hΦ hf hno_poles]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  have hρ_rect := openRectPoles_subset_rectangle hf hrectU hρ
  have hρ_open := ((mem_openRectPoles_iff hf hrectU).1 hρ).1
  exact residue_mul_of_analyticAt_of_neg_one_le (hΦ ρ hρ_rect) (hf ρ (hrectU hρ_rect))
    (hsimple ρ hρ_open)

end TauCeti.Contour
