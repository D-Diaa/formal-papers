module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Star
public import TauCeti.Topology.FilledHull

import PaperLib.Dynamics.Flow.PlanarODE.BendixsonDulac
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Green.Jordan
import TauCeti.Analysis.Green.Winding

/-!
# Weighted Bendixson–Dulac Divergence Criteria on Jordan-Filled Domains and Planar Annuli

This module formalizes weighted Bendixson–Dulac nonexistence and uniqueness criteria for periodic
orbits of $C^1$ planar vector fields under standard Lean axioms:

* `Analysis.DelayKrasovskiiLienard.planarWeightedDiv`: weighted planar divergence
  $\mathrm{div}(\rho V)$ together with definitional (`_def`, `_apply`), weight-negation, and
  product-rule identities.
* `Analysis.DelayKrasovskiiLienard.IsJordanFilled`: planar domains closed under taking filled hulls
  of compact subsets, with `StarConvex.isJordanFilled` and `Convex.isJordanFilled`.
* `Analysis.DelayKrasovskiiLienard.bendixsonDulac_noPeriodicOrbit_simplyConnected`: nonexistence
  of nonconstant periodic orbits on any Jordan-filled planar domain when $\mathrm{div}(\rho V)$ has
  constant sign and is nonzero on a dense subset.
* `Analysis.DelayKrasovskiiLienard.bendixsonDulac_atMostOnePeriodicOrbit_annulus`: uniqueness (at
  most one nonconstant periodic orbit up to image equality) on a planar annulus
  $\{x \in \mathbb{R}^2 : r_1 < \|x\| < r_2\}$ when $\mathrm{div}(\rho V)$ is strictly negative or
  strictly positive.
* `Analysis.DelayKrasovskiiLienard.bendixsonDulac_disk_witness` and
  `Analysis.DelayKrasovskiiLienard.bendixsonDulac_annulus_witness`: concrete disk and annulus
  non-vacuity witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace Analysis.DelayKrasovskiiLienard

section BendixsonDulac

/-- Weighted planar divergence $\mathrm{div}(\rho V)(x) = \partial_1(\rho V_1)(x) +
\partial_2(\rho V_2)(x)$ for a scalar Dulac weight $\rho \colon \mathbb{R}^2 \to \mathbb{R}$ and
planar vector field $V \colon \mathbb{R}^2 \to \mathbb{R}^2$. -/
@[expose]
def planarWeightedDiv (ρ : ℝ × ℝ → ℝ) (V : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ (fun p ↦ (ρ p • V p).1) x (1, 0) + fderiv ℝ (fun p ↦ (ρ p • V p).2) x (0, 1)

/-- Unapplied definitional identity for `planarWeightedDiv`. -/
theorem planarWeightedDiv_def (ρ : ℝ × ℝ → ℝ) (V : ℝ × ℝ → ℝ × ℝ) :
    planarWeightedDiv ρ V = fun x ↦
      fderiv ℝ (fun p ↦ (ρ p • V p).1) x (1, 0) + fderiv ℝ (fun p ↦ (ρ p • V p).2) x (0, 1) :=
  rfl

/-- Pointwise evaluation of `planarWeightedDiv`. -/
@[simp]
theorem planarWeightedDiv_apply (ρ : ℝ × ℝ → ℝ) (V : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    planarWeightedDiv ρ V x =
      fderiv ℝ (fun p ↦ (ρ p • V p).1) x (1, 0) + fderiv ℝ (fun p ↦ (ρ p • V p).2) x (0, 1) :=
  rfl

/-- Negating the Dulac weight negates the weighted planar divergence. -/
theorem planarWeightedDiv_neg_weight (ρ : ℝ × ℝ → ℝ) (V : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    planarWeightedDiv (fun p ↦ -ρ p) V x = -planarWeightedDiv ρ V x := by
  simp only [planarWeightedDiv_apply]
  have h1 : (fun p ↦ ((-ρ p) • V p).1) = -(fun p ↦ (ρ p • V p).1) :=
    funext fun p ↦ by simp [neg_smul]
  have h2 : (fun p ↦ ((-ρ p) • V p).2) = -(fun p ↦ (ρ p • V p).2) :=
    funext fun p ↦ by simp [neg_smul]
  rw [h1, h2, fderiv_neg, fderiv_neg, neg_apply, neg_apply]
  ring

/-- Product-rule expansion of `planarWeightedDiv` at a point where $\rho$ and $V$ are
differentiable: $\mathrm{div}(\rho V)(x) = \rho(x)\,\mathrm{div}(V)(x) + D\rho(x)(V(x))$. -/
theorem planarWeightedDiv_eq_of_differentiableAt {ρ : ℝ × ℝ → ℝ} {V : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ}
    (hρ : DifferentiableAt ℝ ρ x) (hV : DifferentiableAt ℝ V x) :
    planarWeightedDiv ρ V x =
      ρ x * (fderiv ℝ (fun p ↦ (V p).1) x (1, 0) + fderiv ℝ (fun p ↦ (V p).2) x (0, 1)) +
        fderiv ℝ ρ x (V x) := by
  have hV1 : DifferentiableAt ℝ (fun p ↦ (V p).1) x :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt.comp x hV
  have hV2 : DifferentiableAt ℝ (fun p ↦ (V p).2) x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt.comp x hV
  have hm1 : HasFDerivAt (fun p ↦ (ρ p • V p).1)
      (ρ x • fderiv ℝ (fun p ↦ (V p).1) x + (V x).1 • fderiv ℝ ρ x) x := by
    simpa [smul_eq_mul, mul_comm] using hρ.hasFDerivAt.fun_mul hV1.hasFDerivAt
  have hm2 : HasFDerivAt (fun p ↦ (ρ p • V p).2)
      (ρ x • fderiv ℝ (fun p ↦ (V p).2) x + (V x).2 • fderiv ℝ ρ x) x := by
    simpa [smul_eq_mul, mul_comm] using hρ.hasFDerivAt.fun_mul hV2.hasFDerivAt
  have hv : V x = (V x).1 • ((1 : ℝ), (0 : ℝ)) + (V x).2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hρV : fderiv ℝ ρ x (V x) =
      (V x).1 * fderiv ℝ ρ x (1, 0) + (V x).2 * fderiv ℝ ρ x (0, 1) := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [planarWeightedDiv_apply, hm1.fderiv, hm2.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  linarith [hρV]

/-- An open planar domain $U \subseteq \mathbb{R} \times \mathbb{R}$ is *Jordan-filled* (the
exact topological hypothesis needed for Green's theorem on simple closed curves in $U$) if the
filled hull of every compact subset $K \subseteq U$ stays inside $U$. -/
@[expose]
def IsJordanFilled (U : Set (ℝ × ℝ)) : Prop :=
  IsOpen U ∧ ∀ K ⊆ U, IsCompact K →
    Complex.equivRealProdCLM ''
      TauCeti.filledHull (Complex.equivRealProdCLM.symm '' K) ⊆ U

/-- Definitional identity for `IsJordanFilled`. -/
theorem isJordanFilled_def (U : Set (ℝ × ℝ)) :
    IsJordanFilled U =
      (IsOpen U ∧ ∀ K ⊆ U, IsCompact K →
        Complex.equivRealProdCLM ''
          TauCeti.filledHull (Complex.equivRealProdCLM.symm '' K) ⊆ U) :=
  rfl

/-- Characterization of `IsJordanFilled`. -/
@[simp]
theorem isJordanFilled_iff {U : Set (ℝ × ℝ)} :
    IsJordanFilled U ↔
      IsOpen U ∧ ∀ K ⊆ U, IsCompact K →
        Complex.equivRealProdCLM ''
          TauCeti.filledHull (Complex.equivRealProdCLM.symm '' K) ⊆ U :=
  Iff.rfl

/-- Every open star-convex planar domain is Jordan-filled. -/
theorem StarConvex.isJordanFilled {U : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ}
    (hU : IsOpen U) (hstar : StarConvex ℝ x₀ U) : IsJordanFilled U := by
  refine ⟨hU, fun K hKU _ ↦ ?_⟩
  let e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  rcases K.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · simp [TauCeti.filledHull_empty]
  have hx₀U : x₀ ∈ U := by
    have h := hstar (hKU hk₀) (show (0 : ℝ) ≤ 1 by norm_num) le_rfl (by norm_num)
    simpa using h
  rintro _ ⟨z, hz, rfl⟩
  by_contra hnotU
  have hne : e z - x₀ ≠ 0 := sub_ne_zero.mpr fun heq ↦ hnotU (heq ▸ hx₀U)
  let ray : Set ℂ := (fun t : ℝ ↦ e.symm (x₀ + t • (e z - x₀))) '' Ici (1 : ℝ)
  have hray_sub : ray ⊆ (e.symm '' K)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩ ⟨k, hk, hkeq⟩
    have hpt : x₀ + t • (e z - x₀) ∈ U := by
      have h1 := congrArg e hkeq.symm
      rw [e.apply_symm_apply] at h1
      exact h1 ▸ hKU hk
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht
    have hinv_le : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
    have hmem : (1 - t⁻¹) • x₀ + t⁻¹ • (x₀ + t • (e z - x₀)) ∈ U :=
      hstar hpt (sub_nonneg.mpr hinv_le) (inv_nonneg.mpr htpos.le) (by ring)
    have hsimp : (1 - t⁻¹) • x₀ + t⁻¹ • (x₀ + t • (e z - x₀)) = e z := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul, ← add_assoc, ← add_smul]
      simp
    exact hnotU (hsimp ▸ hmem)
  have hray_conn : IsPreconnected ray :=
    isPreconnected_Ici.image _
      (e.symm.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  have hz_ray : z ∈ ray := ⟨1, le_rfl, by simp [e.symm_apply_apply]⟩
  have hsub_comp : ray ⊆ connectedComponentIn (e.symm '' K)ᶜ z :=
    hray_conn.subset_connectedComponentIn hz_ray hray_sub
  have hbdd : Bornology.IsBounded ray := (TauCeti.mem_filledHull_iff.mp hz).subset hsub_comp
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : ℂ)
  have hnorm_pos : 0 < ‖e.symm (e z - x₀)‖ :=
    norm_pos_iff.mpr fun h ↦ hne (by have := congrArg e h; simpa using this)
  let t : ℝ := max 1 ((|C| + ‖e.symm x₀‖ + 1) / ‖e.symm (e z - x₀)‖)
  have ht1 : 1 ≤ t := le_max_left _ _
  have hmem_ray : e.symm (x₀ + t • (e z - x₀)) ∈ ray := ⟨t, ht1, rfl⟩
  have hle : ‖e.symm (x₀ + t • (e z - x₀))‖ ≤ C := by
    simpa [mem_closedBall_zero_iff] using hC hmem_ray
  have htri : t * ‖e.symm (e z - x₀)‖ - ‖e.symm x₀‖ ≤ ‖e.symm (x₀ + t • (e z - x₀))‖ := by
    have ht0 : 0 ≤ t := le_trans zero_le_one ht1
    have heq : e.symm (x₀ + t • (e z - x₀)) = e.symm x₀ + t • e.symm (e z - x₀) := by
      simp
    rw [heq]
    have h := norm_sub_le (e.symm x₀ + t • e.symm (e z - x₀)) (e.symm x₀)
    have hsub' : e.symm x₀ + t • e.symm (e z - x₀) - e.symm x₀ = t • e.symm (e z - x₀) := by abel
    rw [hsub', norm_smul, Real.norm_of_nonneg ht0] at h
    linarith
  have hgt : |C| + ‖e.symm x₀‖ + 1 ≤ t * ‖e.symm (e z - x₀)‖ := by
    calc |C| + ‖e.symm x₀‖ + 1
        = ((|C| + ‖e.symm x₀‖ + 1) / ‖e.symm (e z - x₀)‖) * ‖e.symm (e z - x₀)‖ :=
          (div_mul_cancel₀ _ hnorm_pos.ne').symm
      _ ≤ t * ‖e.symm (e z - x₀)‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hnorm_pos.le
  linarith [le_abs_self C]

/-- Every open convex planar domain is Jordan-filled. -/
theorem Convex.isJordanFilled {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hUc : Convex ℝ U) : IsJordanFilled U := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨isOpen_empty, fun K hK _ ↦ ?_⟩
    rw [subset_empty_iff.mp hK]
    simp [TauCeti.filledHull_empty]
  exact StarConvex.isJordanFilled hU (hUc.starConvex hx₀)

/-- Core complex-plane nonexistence lemma assuming the orbit's filled hull stays inside $U$. -/
private lemma bendixsonDulac_complex_core {U : Set ℂ} {V : ℂ → ℂ} {ρ : ℂ → ℝ}
    (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V U) (hρ : ContDiffOn ℝ 1 ρ U)
    (hnonpos : ∀ z ∈ U,
      fderiv ℝ (fun w ↦ (ρ w • V w).re) z 1 +
        fderiv ℝ (fun w ↦ (ρ w • V w).im) z Complex.I ≤ 0)
    (hdense : ∀ z ∈ U, ∀ r > 0, ∃ w ∈ Metric.ball z r ∩ U,
      fderiv ℝ (fun w ↦ (ρ w • V w).re) w 1 +
        fderiv ℝ (fun w ↦ (ρ w • V w).im) w Complex.I < 0)
    {γ : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ) (hperτ : Function.Periodic γ τ)
    (hinj : InjOn γ (Ico 0 τ)) (hγU : ∀ t, γ t ∈ U) (hγ : ∀ t, HasDerivAt γ (V (γ t)) t)
    (hregion : TauCeti.filledHull (γ '' uIcc 0 τ) ⊆ U) : False := by
  have hAC :=
    PaperLib.Dynamics.PlanarODE.absolutelyContinuousOnInterval_of_hasDerivAt hV hγU hγ
      (a := 0) (b := τ)
  have hclosed : γ 0 = γ τ := by simpa using (hperτ 0).symm
  let C : Set ℂ := γ '' uIcc 0 τ
  let D : Set ℂ := TauCeti.filledHull C \ C
  have hDU : D ⊆ U := sdiff_subset.trans hregion
  let X : ℂ → ℝ := fun w ↦ (ρ w • V w).re
  let Y : ℂ → ℝ := fun w ↦ (ρ w • V w).im
  have hF : ContDiffOn ℝ 1 (fun w ↦ ρ w • V w) U := hρ.smul hV
  have hX : ContDiffOn ℝ 1 X U := Complex.reCLM.contDiff.comp_contDiffOn hF
  have hY : ContDiffOn ℝ 1 Y U := Complex.imCLM.contDiff.comp_contDiffOn hF
  obtain ⟨-, hint, hgreen⟩ :=
    TauCeti.Green.green_ac_flux_jordan hτ hAC hclosed hinj hU hregion hX hY
  have hzero (t : ℝ) : X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re = 0 := by
    rw [(hγ t).deriv]
    simp only [X, Y, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.mul_im, add_zero]
    ring
  have hsign : (TauCeti.Contour.jordanSign γ 0 τ : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (hAC.jordanSign_ne_zero hτ hclosed hinj)
  have hint_zero : (∫ z in D, fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I) = 0 := by
    have hlhs :
        (∫ t in (0 : ℝ)..τ, X (γ t) * (deriv γ t).im - Y (γ t) * (deriv γ t).re) = 0 := by
      simp only [hzero, intervalIntegral.integral_zero]
    exact (mul_eq_zero.mp (by simpa [D, C] using hgreen.symm.trans hlhs)).resolve_left hsign
  have hD_open : IsOpen D :=
    (isCompact_uIcc.image_of_continuousOn hAC.continuousOn).isClosed.isOpen_filledHull_sdiff
  have hD_ne : D.Nonempty := by
    rcases hAC.jordanSign_eq_one_or_neg_one hτ hclosed hinj with h1 | hn1
    · exact (TauCeti.Contour.jordanSign_eq_one_iff.mp h1).1
    · exact (TauCeti.Contour.jordanSign_eq_neg_one_iff.mp hn1).1
  obtain ⟨z₀, hz₀⟩ := hD_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD_open z₀ hz₀
  obtain ⟨w, hw, hlt⟩ := hdense z₀ (hDU hz₀) r hr
  let divF : ℂ → ℝ := fun z ↦ fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I
  have hdiv_cont : ContinuousOn divF U :=
    ((ContinuousLinearMap.apply ℝ ℝ 1).continuous.comp_continuousOn
      (hX.continuousOn_fderiv_of_isOpen hU le_rfl)).add
      ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp_continuousOn
        (hY.continuousOn_fderiv_of_isOpen hU le_rfl))
  have hS_open : IsOpen (D ∩ Function.support (fun z ↦ -divF z)) := by
    have heq : D ∩ Function.support (fun z ↦ -divF z) = D ∩ (U ∩ divF ⁻¹' {0}ᶜ) := by
      ext z
      simp only [mem_inter_iff, Function.mem_support, ne_eq, neg_eq_zero, mem_preimage,
        mem_compl_iff, mem_singleton_iff]
      exact ⟨fun h ↦ ⟨h.1, hDU h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
    exact heq ▸ hD_open.inter (hdiv_cont.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl)
  have hmeas_pos : 0 < (volume.restrict D) (Function.support (fun z ↦ -divF z)) := by
    rw [Measure.restrict_apply' hD_open.measurableSet, inter_comm]
    refine hS_open.measure_pos volume ⟨w, hball hw.1, ?_⟩
    rw [Function.mem_support, ne_eq, neg_eq_zero]
    exact hlt.ne
  have hpos : 0 < ∫ z in D, -divF z := by
    refine (integral_pos_iff_support_of_nonneg_ae ?_ hint.neg).mpr hmeas_pos
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with z hz
    exact neg_nonneg.mpr (hnonpos z (hDU hz))
  have hneg_int : (∫ z in D, -divF z) = 0 := by rw [integral_neg]; simpa [divF] using hint_zero
  linarith

/-- **Weighted Bendixson–Dulac Criterion on Jordan-Filled Planar Domains:** if $U \subseteq
\mathbb{R}^2$ is Jordan-filled, $V \colon \mathbb{R}^2 \to \mathbb{R}^2$ and
$\rho \colon \mathbb{R}^2 \to \mathbb{R}$ are $C^1$ on $U$, and `planarWeightedDiv ρ V` has
constant sign on $U$ while being strictly nonzero on a dense subset of $U$, then $V$ admits no
nonconstant periodic orbit in $U$. -/
theorem bendixsonDulac_noPeriodicOrbit_simplyConnected
    {U : Set (ℝ × ℝ)} {V : ℝ × ℝ → ℝ × ℝ} {ρ : ℝ × ℝ → ℝ}
    (hU : IsJordanFilled U) (hV : ContDiffOn ℝ 1 V U) (hρ : ContDiffOn ℝ 1 ρ U)
    (hdiv :
      ((∀ x ∈ U, planarWeightedDiv ρ V x ≤ 0) ∧
        (∀ x ∈ U, ∀ r > 0, ∃ y ∈ Metric.ball x r ∩ U, planarWeightedDiv ρ V y < 0)) ∨
      ((∀ x ∈ U, 0 ≤ planarWeightedDiv ρ V x) ∧
        (∀ x ∈ U, ∀ r > 0, ∃ y ∈ Metric.ball x r ∩ U, 0 < planarWeightedDiv ρ V y))) :
    ¬ ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧ (¬ ∃ c, ∀ t, γ t = c) ∧
      (∀ t, γ t ∈ U) ∧ (∀ t, HasDerivAt γ (V (γ t)) t) := by
  have hneg : ∀ {ρ₀ : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 ρ₀ U →
      (∀ x ∈ U, planarWeightedDiv ρ₀ V x ≤ 0) →
      (∀ x ∈ U, ∀ r > 0, ∃ y ∈ Metric.ball x r ∩ U, planarWeightedDiv ρ₀ V y < 0) →
      ¬ ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧ (¬ ∃ c, ∀ t, γ t = c) ∧
        (∀ t, γ t ∈ U) ∧ (∀ t, HasDerivAt γ (V (γ t)) t) := by
    intro ρ₀ hρ₀ hnonpos hdense ⟨γ, T, hT, hper, hnc, hγU, hγ⟩
    let e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
    let U' : Set ℂ := e ⁻¹' U
    let V' : ℂ → ℂ := fun z ↦ e.symm (V (e z))
    let ρ' : ℂ → ℝ := fun z ↦ ρ₀ (e z)
    let γ' : ℝ → ℂ := fun t ↦ e.symm (γ t)
    have hU' : IsOpen U' := hU.1.preimage e.continuous
    have hV' : ContDiffOn ℝ 1 V' U' :=
      e.symm.contDiff.comp_contDiffOn (hV.comp e.contDiff.contDiffOn fun _ hz ↦ hz)
    have hρ' : ContDiffOn ℝ 1 ρ' U' := hρ₀.comp e.contDiff.contDiffOn fun _ hz ↦ hz
    have hF : ContDiffOn ℝ 1 (fun p ↦ ρ₀ p • V p) U := hρ₀.smul hV
    have hdiv_eq (z : ℂ) (hz : z ∈ U') :
        fderiv ℝ (fun w ↦ (ρ' w • V' w).re) z 1 +
          fderiv ℝ (fun w ↦ (ρ' w • V' w).im) z Complex.I =
        planarWeightedDiv ρ₀ V (e z) := by
      have hcomp₁ : (fun w ↦ (ρ' w • V' w).re) = (fun p ↦ (ρ₀ p • V p).1) ∘ e :=
        funext fun w ↦ by
          rw [← show e.symm (ρ₀ (e w) • V (e w)) = ρ' w • V' w by simp [ρ', V', map_smul]]; rfl
      have hcomp₂ : (fun w ↦ (ρ' w • V' w).im) = (fun p ↦ (ρ₀ p • V p).2) ∘ e :=
        funext fun w ↦ by
          rw [← show e.symm (ρ₀ (e w) • V (e w)) = ρ' w • V' w by simp [ρ', V', map_smul]]; rfl
      have hd₁ : DifferentiableAt ℝ (fun p ↦ (ρ₀ p • V p).1) (e z) :=
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp_contDiffOn hF).differentiableOn
          one_ne_zero (e z) hz).differentiableAt (hU.1.mem_nhds hz)
      have hd₂ : DifferentiableAt ℝ (fun p ↦ (ρ₀ p • V p).2) (e z) :=
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp_contDiffOn hF).differentiableOn
          one_ne_zero (e z) hz).differentiableAt (hU.1.mem_nhds hz)
      have h1 := (hd₁.hasFDerivAt.comp z e.hasFDerivAt).fderiv
      have h2 := (hd₂.hasFDerivAt.comp z e.hasFDerivAt).fderiv
      rw [← hcomp₁] at h1; rw [← hcomp₂] at h2
      rw [planarWeightedDiv_apply, h1, h2, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply,
        show (e : ℂ →L[ℝ] ℝ × ℝ) 1 = (1, 0) by simp [e],
        show (e : ℂ →L[ℝ] ℝ × ℝ) Complex.I = (0, 1) by simp [e]]
    have hγ'U : ∀ t, γ' t ∈ U' := fun t ↦ by simpa [U', γ', e] using hγU t
    have hγ' : ∀ t, HasDerivAt γ' (V' (γ' t)) t := fun t ↦ by
      simpa [V', γ', Function.comp_def, e] using e.symm.hasFDerivAt.comp_hasDerivAt t (hγ t)
    have hnc' : ¬ ∃ c, ∀ t, γ' t = c := fun ⟨c, hc⟩ ↦
      hnc ⟨e c, fun t ↦ by simpa [γ', e] using congrArg e (hc t)⟩
    obtain ⟨τ, hτ, hperτ, hinj⟩ :=
      PaperLib.Dynamics.PlanarODE.exists_minimalPeriod_of_periodicOrbit hU' hV' hγ'U hγ'
        (fun t ↦ by simp [γ', hper t]) hT hnc'
    have hK_cpt : IsCompact (γ '' uIcc 0 τ) :=
      isCompact_uIcc.image_of_continuousOn fun t _ ↦ (hγ t).continuousAt.continuousWithinAt
    have hK_sub : γ '' uIcc 0 τ ⊆ U := fun _ ⟨t, _, ht⟩ ↦ ht ▸ hγU t
    have hregion : TauCeti.filledHull (γ' '' uIcc 0 τ) ⊆ U' := by
      have himg : γ' '' uIcc 0 τ = e.symm '' (γ '' uIcc 0 τ) := by
        rw [← Set.image_comp]; rfl
      rw [himg]
      intro z hz
      exact hU.2 (γ '' uIcc 0 τ) hK_sub hK_cpt ⟨z, hz, rfl⟩
    refine bendixsonDulac_complex_core hU' hV' hρ'
      (fun z hz ↦ (hdiv_eq z hz).symm ▸ hnonpos (e z) hz)
      (fun z hz r hr ↦ ?_) hτ hperτ hinj hγ'U hγ' hregion
    have hball_open : IsOpen (e.symm ⁻¹' Metric.ball z r) :=
      Metric.isOpen_ball.preimage e.symm.continuous
    have hz_ball : e z ∈ e.symm ⁻¹' Metric.ball z r := by
      rw [Set.mem_preimage, e.symm_apply_apply]
      exact Metric.mem_ball_self hr
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hball_open (e z) hz_ball
    obtain ⟨y, hy, hlt⟩ := hdense (e z) hz δ hδ
    have hew : e.symm y ∈ U' := by simpa [U', e] using hy.2
    exact ⟨e.symm y, ⟨hsub hy.1, hew⟩, by rw [hdiv_eq (e.symm y) hew]; simpa [e] using hlt⟩
  rcases hdiv with ⟨hnonpos, hdense⟩ | ⟨hnonneg, hdense⟩
  · exact hneg hρ hnonpos hdense
  · refine hneg hρ.neg
      (fun x hx ↦ by rw [planarWeightedDiv_neg_weight]; linarith [hnonneg x hx])
      (fun x hx r hr ↦ ?_)
    obtain ⟨y, hy, hpos⟩ := hdense x hx r hr
    exact ⟨y, hy, by rw [planarWeightedDiv_neg_weight]; linarith⟩

/-- Idempotence of `TauCeti.filledHull`: filling an already-filled set adds no new points. -/
private lemma filledHull_filledHull {E : Type*} [TopologicalSpace E] [Bornology E]
    (K : Set E) : TauCeti.filledHull (TauCeti.filledHull K) = TauCeti.filledHull K := by
  refine subset_antisymm ?_ TauCeti.subset_filledHull
  intro z hz
  by_contra hznot
  have hsub : connectedComponentIn Kᶜ z ⊆ (TauCeti.filledHull K)ᶜ := fun w hw hwF ↦
    hznot ((TauCeti.mem_filledHull_iff_of_mem_connectedComponentIn hw).mp hwF)
  have hcomp : connectedComponentIn Kᶜ z ⊆ connectedComponentIn (TauCeti.filledHull K)ᶜ z :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (fun hK ↦ hznot (TauCeti.subset_filledHull hK))) hsub
  exact (TauCeti.mem_filledHull_iff.not.mp hznot)
    ((TauCeti.mem_filledHull_iff.mp hz).subset hcomp)

/-- Topological nesting lemma: if two disjoint compact connected sets $C_1, C_2 \subset \mathbb{C}$
both enclose $0$ in their bounded insides, then one curve lies inside the bounded inside of the
other. -/
private lemma nested_filledHull_of_mem_zero {C₁ C₂ : Set ℂ}
    (hC₁_cpt : IsCompact C₁) (hC₂_cpt : IsCompact C₂)
    (hC₁_conn : IsPreconnected C₁) (hC₂_conn : IsPreconnected C₂)
    (hdisj : Disjoint C₁ C₂)
    (h01 : (0 : ℂ) ∈ TauCeti.filledHull C₁ \ C₁)
    (h02 : (0 : ℂ) ∈ TauCeti.filledHull C₂ \ C₂) :
    C₁ ⊆ TauCeti.filledHull C₂ \ C₂ ∨ C₂ ⊆ TauCeti.filledHull C₁ \ C₁ := by
  by_cases h12 : (C₁ ∩ TauCeti.filledHull C₂).Nonempty
  · left
    have hsub := hC₁_conn.subset_filledHull hdisj h12
    exact fun x hx ↦ ⟨hsub hx, hdisj.notMem_of_mem_left hx⟩
  · right
    rw [Set.not_nonempty_iff_eq_empty] at h12
    let K : Set ℂ := connectedComponentIn C₂ᶜ 0
    have h0K : (0 : ℂ) ∈ K := mem_connectedComponentIn h02.2
    have hK_bdd : Bornology.IsBounded K := TauCeti.mem_filledHull_iff.mp h02.1
    have hK_F2 : K ⊆ TauCeti.filledHull C₂ := fun w hw ↦
      (TauCeti.mem_filledHull_iff_of_mem_connectedComponentIn hw).mpr h02.1
    have hK_disj : Disjoint K C₁ :=
      Set.disjoint_iff_inter_eq_empty.mpr
        (Set.subset_empty_iff.mp fun w hw ↦
          h12 ▸ ⟨hw.2, hK_F2 hw.1⟩)
    have hK_F1 : K ⊆ TauCeti.filledHull C₁ :=
      isPreconnected_connectedComponentIn.subset_filledHull hK_disj ⟨0, h0K, h01.1⟩
    have hclK_F1 : closure K ⊆ TauCeti.filledHull C₁ :=
      closure_minimal hK_F1 hC₁_cpt.isClosed.isClosed_filledHull
    have hK_open : IsOpen K := hC₂_cpt.isClosed.isOpen_compl.connectedComponentIn
    have hfr_ne : (frontier K).Nonempty := by
      by_contra hfr
      rw [Set.not_nonempty_iff_eq_empty, frontier_eq_closure_inter_closure, closure_compl,
        hK_open.interior_eq] at hfr
      have hclopen : IsClopen K := by
        refine ⟨?_, hK_open⟩
        rw [← closure_subset_iff_isClosed]
        intro w hw
        by_contra hwK
        have hw_mem : w ∈ closure K ∩ Kᶜ := ⟨hw, hwK⟩
        rw [hfr] at hw_mem
        exact hw_mem
      have hKuniv : K = Set.univ := hclopen.eq_univ ⟨0, h0K⟩
      have hbdd_univ : Bornology.IsBounded (Set.univ : Set ℂ) := hKuniv ▸ hK_bdd
      obtain ⟨R, hR⟩ := hbdd_univ.subset_closedBall (0 : ℂ)
      have hle : ‖((|R| + 1 : ℝ) : ℂ)‖ ≤ R := by
        simpa [mem_closedBall_zero_iff] using hR (mem_univ _)
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
      linarith [le_abs_self R]
    obtain ⟨w, hw_fr⟩ := hfr_ne
    have hw_cl : w ∈ closure K := hw_fr.1
    have hw_notK : w ∉ K := by
      have hw2 := hw_fr.2
      rwa [hK_open.interior_eq] at hw2
    have hw_C2 : w ∈ C₂ := by
      by_contra hwC2
      have hW_open : IsOpen (connectedComponentIn C₂ᶜ w) :=
        hC₂_cpt.isClosed.isOpen_compl.connectedComponentIn
      have hdisjKW : Disjoint K (connectedComponentIn C₂ᶜ w) := by
        rw [Set.disjoint_iff]
        intro u ⟨huK, huW⟩
        exact hw_notK (by
          have heq : connectedComponentIn C₂ᶜ 0 = connectedComponentIn C₂ᶜ w :=
            (connectedComponentIn_eq huK).trans (connectedComponentIn_eq huW).symm
          change w ∈ connectedComponentIn C₂ᶜ 0
          rw [heq]
          exact mem_connectedComponentIn hwC2)
      obtain ⟨u, huW, huK⟩ := mem_closure_iff.mp hw_cl _ hW_open (mem_connectedComponentIn hwC2)
      exact hdisjKW.notMem_of_mem_left huK huW
    have hsub := hC₂_conn.subset_filledHull hdisj.symm ⟨w, hw_C2, hclK_F1 hw_cl⟩
    exact fun x hx ↦ ⟨hsub hx, hdisj.symm.notMem_of_mem_left hx⟩

/-- A $C^1$ curve segment in $\mathbb{C}$ has two-dimensional Lebesgue measure zero. -/
private lemma volume_image_uIcc_eq_zero_of_contDiffOn {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (deriv γ t) t) (hcont : ContinuousOn (deriv γ) (Icc a b)) :
    volume (γ '' uIcc a b) = 0 := by
  rw [uIcc_of_le hab]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let L : ℝ := max M 0
  have hL_nn : 0 ≤ L := le_max_right _ _
  have hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖γ x - γ y‖ ≤ L * |x - y| := by
    intro x hx y hy
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := γ) (f' := deriv γ) (s := Icc a b) (C := L)
      (fun t ht ↦ (hγ t ht).hasDerivWithinAt)
      (fun t ht ↦ (hM t ht).trans (le_max_left M 0))
      (convex_Icc a b) hy hx
    simpa [Real.norm_eq_abs] using h
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.coe_ne_top
  let C : ℝ := Real.pi * (L * (b - a) + 1) ^ 2
  have hC_pos : 0 < C := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε.toReal)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    have hdiv : 0 < C / ε.toReal := div_pos hC_pos hεr
    rw [Nat.cast_zero] at hN
    linarith
  have hNr_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let r : ℝ := (L * (b - a) + 1) / (N : ℝ)
  have hr_pos : 0 < r := div_pos (by positivity) hNr_pos
  let pts : Fin N → ℂ := fun k ↦ γ (a + ((k : ℝ) / (N : ℝ)) * (b - a))
  have hcover : γ '' Icc a b ⊆ ⋃ k : Fin N, Metric.closedBall (pts k) r := by
    rintro _ ⟨t, ht, rfl⟩
    let idx : ℕ := min (N - 1) (Nat.floor (((t - a) / (b - a)) * (N : ℝ)))
    have hidx_lt : idx < N := lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hN_pos zero_lt_one)
    refine mem_iUnion.mpr ⟨⟨idx, hidx_lt⟩, ?_⟩
    rw [mem_closedBall, dist_eq_norm]
    let t₀ : ℝ := a + ((idx : ℝ) / (N : ℝ)) * (b - a)
    have ht₀_mem : t₀ ∈ Icc a b := by
      have hidx_le : (idx : ℝ) ≤ (N : ℝ) := by exact_mod_cast hidx_lt.le
      constructor
      · have : 0 ≤ ((idx : ℝ) / (N : ℝ)) * (b - a) := by positivity
        linarith
      · have hfrac : (idx : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNr_pos).mpr hidx_le
        nlinarith [sub_nonneg.mpr hab]
    have hdist : |t - t₀| ≤ (b - a) / (N : ℝ) := by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · have ht_eq : t = a := le_antisymm ht.2 ht.1
        have ht₀_eq : t₀ = a := by simp [t₀]
        simp [ht_eq, ht₀_eq]
      · have hba : 0 < b - a := sub_pos.mpr hlt
        set u : ℝ := ((t - a) / (b - a)) * (N : ℝ)
        have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
        have hu_nn : 0 ≤ u := mul_nonneg (div_nonneg (sub_nonneg.mpr ht.1) hba_nn) hNr_pos.le
        have hu_le : u ≤ (N : ℝ) := by
          have h1 : (t - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith [ht.2])
          nlinarith
        have habs_idx : |u - (idx : ℝ)| ≤ 1 := by
          by_cases hfl : Nat.floor u ≤ N - 1
          · have hidx_eq : idx = Nat.floor u := min_eq_right hfl
            rw [hidx_eq]
            have h1 : (Nat.floor u : ℝ) ≤ u := Nat.floor_le hu_nn
            have h2 : u < (Nat.floor u : ℝ) + 1 := Nat.lt_floor_add_one u
            rw [abs_le]; constructor <;> linarith
          · have hfl' : N - 1 ≤ Nat.floor u := le_of_not_ge hfl
            have hidx_eq : idx = N - 1 := min_eq_left hfl'
            rw [hidx_eq]
            have h1 : ((N - 1 : ℕ) : ℝ) ≤ u :=
              (Nat.cast_le.mpr hfl').trans (Nat.floor_le hu_nn)
            have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
              rw [Nat.cast_sub hN_pos, Nat.cast_one]
            rw [hcast, abs_le]; constructor <;> linarith
        have hdiff : t - t₀ = (u - (idx : ℝ)) * ((b - a) / (N : ℝ)) := by
          simp only [t₀, u]
          field_simp [hba.ne', hNr_pos.ne']
          ring
        rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg hba_nn hNr_pos.le)]
        calc |u - (idx : ℝ)| * ((b - a) / (N : ℝ))
            ≤ 1 * ((b - a) / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right habs_idx (div_nonneg hba_nn hNr_pos.le)
          _ = (b - a) / (N : ℝ) := one_mul _
    calc ‖γ t - pts ⟨idx, hidx_lt⟩‖
        ≤ L * |t - t₀| := hlip t ht t₀ ht₀_mem
      _ ≤ L * ((b - a) / (N : ℝ)) := mul_le_mul_of_nonneg_left hdist hL_nn
      _ ≤ (L * (b - a) + 1) / (N : ℝ) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hNr_pos.le
  calc volume (γ '' Icc a b)
      ≤ volume (⋃ k : Fin N, Metric.closedBall (pts k) r) := measure_mono hcover
    _ ≤ ∑ k : Fin N, volume (Metric.closedBall (pts k) r) := measure_iUnion_fintype_le _ _
    _ = ∑ _k : Fin N, ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Complex.volume_closedBall, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
    _ = (N : ENNReal) * (ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal (C / (N : ℝ)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hr_pos.le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [C, r]
        field_simp [hNr_pos.ne']
    _ ≤ (ε : ENNReal) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        have hlt : C / (N : ℝ) < ε.toReal := by
          rw [div_lt_iff₀ hNr_pos]
          have h1 := (div_lt_iff₀ hεr).mp hN
          linarith
        simpa [ENNReal.coe_toReal] using hlt.le

/-- **Annulus Bendixson–Dulac Criterion:** on a planar annulus
$U = \{x \in \mathbb{R}^2 : r_1 < \|x\| < r_2\}$ with $0 < r_1 < r_2$, if $V$ and $\rho$ are
$C^1$ on $U$ and `planarWeightedDiv ρ V` is strictly negative (or strictly positive) everywhere
on $U$, then $V$ admits at most one nonconstant periodic orbit (up to image equality) in $U$. -/
theorem bendixsonDulac_atMostOnePeriodicOrbit_annulus
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (_hr₁₂ : r₁ < r₂)
    {V : ℝ × ℝ → ℝ × ℝ} {ρ : ℝ × ℝ → ℝ}
    (hV : ContDiffOn ℝ 1 V {x : ℝ × ℝ | r₁ < ‖x‖ ∧ ‖x‖ < r₂})
    (hρ : ContDiffOn ℝ 1 ρ {x : ℝ × ℝ | r₁ < ‖x‖ ∧ ‖x‖ < r₂})
    (hdiv : (∀ x ∈ {x : ℝ × ℝ | r₁ < ‖x‖ ∧ ‖x‖ < r₂}, planarWeightedDiv ρ V x < 0) ∨
      (∀ x ∈ {x : ℝ × ℝ | r₁ < ‖x‖ ∧ ‖x‖ < r₂}, 0 < planarWeightedDiv ρ V x))
    {γ₁ γ₂ : ℝ → ℝ × ℝ} {T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hper₁ : Function.Periodic γ₁ T₁) (hper₂ : Function.Periodic γ₂ T₂)
    (hnc₁ : ¬ ∃ c, ∀ t, γ₁ t = c) (hnc₂ : ¬ ∃ c, ∀ t, γ₂ t = c)
    (hγ₁U : ∀ t, γ₁ t ∈ {x : ℝ × ℝ | r₁ < ‖x‖ ∧ ‖x‖ < r₂})
    (hγ₂U : ∀ t, γ₂ t ∈ {x : ℝ × ℝ | r₁ < ‖x‖ ∧ ‖x‖ < r₂})
    (hγ₁ : ∀ t, HasDerivAt γ₁ (V (γ₁ t)) t)
    (hγ₂ : ∀ t, HasDerivAt γ₂ (V (γ₂ t)) t) :
    Set.range γ₁ = Set.range γ₂ := by
  let U : Set (ℝ × ℝ) := {x : ℝ × ℝ | r₁ < ‖x‖ ∧ ‖x‖ < r₂}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  -- Reduce to the strictly negative divergence case by negating ρ if needed.
  have hcore : ∀ {ρ₀ : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 ρ₀ U →
      (∀ x ∈ U, planarWeightedDiv ρ₀ V x < 0) → Set.range γ₁ = Set.range γ₂ := by
    intro ρ₀ hρ₀ hlt
    by_contra hne_range
    let e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
    let U' : Set ℂ := e ⁻¹' U
    let V' : ℂ → ℂ := fun z ↦ e.symm (V (e z))
    let ρ' : ℂ → ℝ := fun z ↦ ρ₀ (e z)
    let η₁ : ℝ → ℂ := fun t ↦ e.symm (γ₁ t)
    let η₂ : ℝ → ℂ := fun t ↦ e.symm (γ₂ t)
    have hU' : IsOpen U' := hU_open.preimage e.continuous
    have hV' : ContDiffOn ℝ 1 V' U' :=
      e.symm.contDiff.comp_contDiffOn (hV.comp e.contDiff.contDiffOn fun _ hz ↦ hz)
    have hρ' : ContDiffOn ℝ 1 ρ' U' := hρ₀.comp e.contDiff.contDiffOn fun _ hz ↦ hz
    have hF : ContDiffOn ℝ 1 (fun p ↦ ρ₀ p • V p) U := hρ₀.smul hV
    have hdiv_eq (z : ℂ) (hz : z ∈ U') :
        fderiv ℝ (fun w ↦ (ρ' w • V' w).re) z 1 +
          fderiv ℝ (fun w ↦ (ρ' w • V' w).im) z Complex.I =
        planarWeightedDiv ρ₀ V (e z) := by
      have hcomp₁ : (fun w ↦ (ρ' w • V' w).re) = (fun p ↦ (ρ₀ p • V p).1) ∘ e :=
        funext fun w ↦ by
          rw [← show e.symm (ρ₀ (e w) • V (e w)) = ρ' w • V' w by simp [ρ', V', map_smul]]; rfl
      have hcomp₂ : (fun w ↦ (ρ' w • V' w).im) = (fun p ↦ (ρ₀ p • V p).2) ∘ e :=
        funext fun w ↦ by
          rw [← show e.symm (ρ₀ (e w) • V (e w)) = ρ' w • V' w by simp [ρ', V', map_smul]]; rfl
      have hd₁ : DifferentiableAt ℝ (fun p ↦ (ρ₀ p • V p).1) (e z) :=
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp_contDiffOn hF).differentiableOn
          one_ne_zero (e z) hz).differentiableAt (hU_open.mem_nhds hz)
      have hd₂ : DifferentiableAt ℝ (fun p ↦ (ρ₀ p • V p).2) (e z) :=
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp_contDiffOn hF).differentiableOn
          one_ne_zero (e z) hz).differentiableAt (hU_open.mem_nhds hz)
      have h1 := (hd₁.hasFDerivAt.comp z e.hasFDerivAt).fderiv
      have h2 := (hd₂.hasFDerivAt.comp z e.hasFDerivAt).fderiv
      rw [← hcomp₁] at h1; rw [← hcomp₂] at h2
      rw [planarWeightedDiv_apply, h1, h2, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply,
        show (e : ℂ →L[ℝ] ℝ × ℝ) 1 = (1, 0) by simp [e],
        show (e : ℂ →L[ℝ] ℝ × ℝ) Complex.I = (0, 1) by simp [e]]
    have hdiv_lt : ∀ z ∈ U',
        fderiv ℝ (fun w ↦ (ρ' w • V' w).re) z 1 +
          fderiv ℝ (fun w ↦ (ρ' w • V' w).im) z Complex.I < 0 :=
      fun z hz ↦ (hdiv_eq z hz).symm ▸ hlt (e z) hz
    have hη₁U : ∀ t, η₁ t ∈ U' := fun t ↦ by
      change e (e.symm (γ₁ t)) ∈ U
      rw [e.apply_symm_apply]
      exact hγ₁U t
    have hη₂U : ∀ t, η₂ t ∈ U' := fun t ↦ by
      change e (e.symm (γ₂ t)) ∈ U
      rw [e.apply_symm_apply]
      exact hγ₂U t
    have hη₁ : ∀ t, HasDerivAt η₁ (V' (η₁ t)) t := fun t ↦ by
      simpa [V', η₁, Function.comp_def, e] using e.symm.hasFDerivAt.comp_hasDerivAt t (hγ₁ t)
    have hη₂ : ∀ t, HasDerivAt η₂ (V' (η₂ t)) t := fun t ↦ by
      simpa [V', η₂, Function.comp_def, e] using e.symm.hasFDerivAt.comp_hasDerivAt t (hγ₂ t)
    have hnc₁' : ¬ ∃ c, ∀ t, η₁ t = c := fun ⟨c, hc⟩ ↦
      hnc₁ ⟨e c, fun t ↦ by simpa [η₁, e] using congrArg e (hc t)⟩
    have hnc₂' : ¬ ∃ c, ∀ t, η₂ t = c := fun ⟨c, hc⟩ ↦
      hnc₂ ⟨e c, fun t ↦ by simpa [η₂, e] using congrArg e (hc t)⟩
    obtain ⟨τ₁, hτ₁, hperτ₁, hinj₁⟩ :=
      PaperLib.Dynamics.PlanarODE.exists_minimalPeriod_of_periodicOrbit hU' hV' hη₁U hη₁
        (fun t ↦ by simp [η₁, hper₁ t]) hT₁ hnc₁'
    obtain ⟨τ₂, hτ₂, hperτ₂, hinj₂⟩ :=
      PaperLib.Dynamics.PlanarODE.exists_minimalPeriod_of_periodicOrbit hU' hV' hη₂U hη₂
        (fun t ↦ by simp [η₂, hper₂ t]) hT₂ hnc₂'
    let C₁ : Set ℂ := η₁ '' uIcc 0 τ₁
    let C₂ : Set ℂ := η₂ '' uIcc 0 τ₂
    have hdisj : Disjoint C₁ C₂ := by
      rw [Set.disjoint_iff]
      rintro z ⟨⟨t₁, _, rfl⟩, ⟨t₂, _, h12⟩⟩
      have heq_γ : γ₁ t₁ = γ₂ t₂ := by
        simpa [η₁, η₂, e] using congrArg e h12.symm
      have hshift := PaperLib.Dynamics.PlanarODE.eq_shift_of_hasDerivAt_eq
        hU_open hV hγ₁U hγ₁ hγ₂ heq_γ
      apply hne_range
      ext p
      constructor
      · rintro ⟨t, rfl⟩
        have h := hshift (t - t₁)
        rw [sub_add_cancel] at h
        exact ⟨t - t₁ + t₂, h.symm⟩
      · rintro ⟨t, rfl⟩
        have h := hshift (t - t₂)
        rw [sub_add_cancel] at h
        exact ⟨t - t₂ + t₁, h⟩
    let B₁ : Set ℂ := e ⁻¹' Metric.closedBall (0 : ℝ × ℝ) r₁
    let B₂ : Set ℂ := e ⁻¹' Metric.ball (0 : ℝ × ℝ) r₂
    have hB₁_conn : IsPreconnected B₁ :=
      ((convex_closedBall (0 : ℝ × ℝ) r₁).linear_preimage e.toLinearMap).isPreconnected
    have hB₂_open : IsOpen B₂ := Metric.isOpen_ball.preimage e.continuous
    have hB₂_conv : Convex ℝ B₂ := (convex_ball (0 : ℝ × ℝ) r₂).linear_preimage e.toLinearMap
    have h0B₁ : (0 : ℂ) ∈ B₁ := by simp [B₁, e, hr₁.le]
    have hU'_eq : U' = B₂ \ B₁ := by
      ext z
      change (r₁ < ‖e z‖ ∧ ‖e z‖ < r₂) ↔
        (e z ∈ Metric.ball (0 : ℝ × ℝ) r₂ ∧ e z ∉ Metric.closedBall (0 : ℝ × ℝ) r₁)
      rw [mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, and_comm]
    have hF_B₂ : ∀ {η : ℝ → ℂ} {τ : ℝ}, (∀ t, η t ∈ U') →
        TauCeti.filledHull (η '' uIcc 0 τ) ⊆ B₂ := fun hηU' ↦
      PaperLib.Dynamics.PlanarODE.filledHull_subset_of_convex hB₂_open hB₂_conv
        fun _ ⟨t, _, ht⟩ ↦ ht ▸ (hU'_eq ▸ hηU' t).1
    have h0_mem : ∀ {η : ℝ → ℂ} {τ : ℝ}, 0 < τ → Function.Periodic η τ → InjOn η (Ico 0 τ) →
        (∀ t, η t ∈ U') → (∀ t, HasDerivAt η (V' (η t)) t) →
        (0 : ℂ) ∈ TauCeti.filledHull (η '' uIcc 0 τ) \ (η '' uIcc 0 τ) := by
      intro η τ hτ hperτ hinj hηU' hη
      have hnotC : (0 : ℂ) ∉ η '' uIcc 0 τ := fun ⟨t, _, ht⟩ ↦
        (hU'_eq ▸ hηU' t).2 (ht ▸ h0B₁)
      refine ⟨?_, hnotC⟩
      by_contra hnotF
      have hdisjB : Disjoint B₁ (η '' uIcc 0 τ) :=
        Set.disjoint_iff.mpr fun z ⟨hzB, t, _, ht⟩ ↦ (hU'_eq ▸ hηU' t).2 (ht ▸ hzB)
      have hregion : TauCeti.filledHull (η '' uIcc 0 τ) ⊆ U' := by
        intro z hz
        rw [hU'_eq]
        refine ⟨hF_B₂ hηU' hz, fun hzB₁ ↦ hnotF ?_⟩
        exact hB₁_conn.subset_filledHull hdisjB ⟨z, hzB₁, hz⟩ h0B₁
      exact bendixsonDulac_complex_core hU' hV' hρ'
        (fun z hz ↦ (hdiv_lt z hz).le)
        (fun z hz r hr ↦ ⟨z, ⟨Metric.mem_ball_self hr, hz⟩, hdiv_lt z hz⟩)
        hτ hperτ hinj hηU' hη hregion
    have h01 : (0 : ℂ) ∈ TauCeti.filledHull C₁ \ C₁ := h0_mem hτ₁ hperτ₁ hinj₁ hη₁U hη₁
    have h02 : (0 : ℂ) ∈ TauCeti.filledHull C₂ \ C₂ := h0_mem hτ₂ hperτ₂ hinj₂ hη₂U hη₂
    have hC₁_cpt : IsCompact C₁ :=
      isCompact_uIcc.image_of_continuousOn fun t _ ↦ (hη₁ t).continuousAt.continuousWithinAt
    have hC₂_cpt : IsCompact C₂ :=
      isCompact_uIcc.image_of_continuousOn fun t _ ↦ (hη₂ t).continuousAt.continuousWithinAt
    have hC₁_conn : IsPreconnected C₁ :=
      isPreconnected_uIcc.image _ fun t _ ↦ (hη₁ t).continuousAt.continuousWithinAt
    have hC₂_conn : IsPreconnected C₂ :=
      isPreconnected_uIcc.image _ fun t _ ↦ (hη₂ t).continuousAt.continuousWithinAt
    -- Main contradiction step given one curve nested inside the other.
    have hcontra_nested : ∀ {α β : ℝ → ℂ} {τα τβ : ℝ},
        0 < τα → 0 < τβ → Function.Periodic α τα → Function.Periodic β τβ →
        InjOn α (Ico 0 τα) → InjOn β (Ico 0 τβ) →
        (∀ t, α t ∈ U') → (∀ t, β t ∈ U') →
        (∀ t, HasDerivAt α (V' (α t)) t) → (∀ t, HasDerivAt β (V' (β t)) t) →
        Disjoint (α '' uIcc 0 τα) (β '' uIcc 0 τβ) →
        (0 : ℂ) ∈ TauCeti.filledHull (α '' uIcc 0 τα) \ (α '' uIcc 0 τα) →
        α '' uIcc 0 τα ⊆ TauCeti.filledHull (β '' uIcc 0 τβ) \ (β '' uIcc 0 τβ) →
        False := by
      intro α β τα τβ hτα hτβ hperα hperβ hinjα hinjβ hαU hβU hα hβ hdisj' h0α hnest
      let Cα : Set ℂ := α '' uIcc 0 τα
      let Cβ : Set ℂ := β '' uIcc 0 τβ
      let Fα : Set ℂ := TauCeti.filledHull Cα
      let Fβ : Set ℂ := TauCeti.filledHull Cβ
      let Dα : Set ℂ := Fα \ Cα
      let Dβ : Set ℂ := Fβ \ Cβ
      have hCα_cpt : IsCompact Cα :=
        isCompact_uIcc.image_of_continuousOn fun t _ ↦ (hα t).continuousAt.continuousWithinAt
      have hCβ_cpt : IsCompact Cβ :=
        isCompact_uIcc.image_of_continuousOn fun t _ ↦ (hβ t).continuousAt.continuousWithinAt
      have hDα_open : IsOpen Dα := hCα_cpt.isClosed.isOpen_filledHull_sdiff
      have hDβ_open : IsOpen Dβ := hCβ_cpt.isClosed.isOpen_filledHull_sdiff
      have hFα_closed : IsClosed Fα := hCα_cpt.isClosed.isClosed_filledHull
      have hFβ_closed : IsClosed Fβ := hCβ_cpt.isClosed.isClosed_filledHull
      have hFα_sub_Fβ : Fα ⊆ Fβ := by
        dsimp only [Fα, Fβ]
        rw [← filledHull_filledHull Cβ]
        exact TauCeti.filledHull_mono (hnest.trans sdiff_subset)
      have hB₁_disj : Disjoint B₁ Cα :=
        Set.disjoint_iff.mpr fun z ⟨hzB, t, _, ht⟩ ↦ (hU'_eq ▸ hαU t).2 (ht ▸ hzB)
      have hB₁_Dα : B₁ ⊆ Dα := fun z hz ↦
        ⟨hB₁_conn.subset_filledHull hB₁_disj ⟨0, h0B₁, h0α.1⟩ hz,
          hB₁_disj.notMem_of_mem_left hz⟩
      have hK_sub_U' : Fβ \ Dα ⊆ U' := by
        intro z ⟨hzFβ, hznotDα⟩
        rw [hU'_eq]
        exact ⟨hF_B₂ hβU hzFβ, fun hzB₁ ↦ hznotDα (hB₁_Dα hzB₁)⟩
      have hFβ_cpt : IsCompact Fβ := by
        have hFβ_bdd : Bornology.IsBounded Fβ := by
          have hB₂_bdd : Bornology.IsBounded B₂ := by
            have := e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image
              (Metric.isBounded_ball (x := (0 : ℝ × ℝ)) (r := r₂))
            refine this.subset ?_
            intro z hz
            exact ⟨e z, hz, e.symm_apply_apply z⟩
          exact hB₂_bdd.subset (hF_B₂ hβU)
        exact Metric.isCompact_of_isClosed_isBounded hFβ_closed hFβ_bdd
      have hK_cpt : IsCompact (Fβ \ Dα) := hFβ_cpt.diff hDα_open
      -- Extend ρ' • V' from a neighborhood of Fβ \ Dα to a global C¹ vector field G on ℂ.
      have hW_cd : ContDiffOn ℝ 1 (fun w : ℂ ↦ ρ' w • V' w) U' := hρ'.smul hV'
      obtain ⟨G, hG_cd, _, _, _, hG_eq⟩ :=
        hW_cd.exists_contDiff_eventuallyEq_on_isCompact hK_cpt hU' hK_sub_U'
      have hGX : ContDiffOn ℝ 1 (fun w ↦ (G w).re) Set.univ :=
        (Complex.reCLM.contDiff.comp hG_cd).contDiffOn
      have hGY : ContDiffOn ℝ 1 (fun w ↦ (G w).im) Set.univ :=
        (Complex.imCLM.contDiff.comp hG_cd).contDiffOn
      have hACα := PaperLib.Dynamics.PlanarODE.absolutelyContinuousOnInterval_of_hasDerivAt
        hV' hαU hα (a := 0) (b := τα)
      have hACβ := PaperLib.Dynamics.PlanarODE.absolutelyContinuousOnInterval_of_hasDerivAt
        hV' hβU hβ (a := 0) (b := τβ)
      have hclα : α 0 = α τα := by simpa using (hperα 0).symm
      have hclβ : β 0 = β τβ := by simpa using (hperβ 0).symm
      obtain ⟨-, hintα, hgrα⟩ := TauCeti.Green.green_ac_flux_jordan hτα hACα hclα hinjα
        isOpen_univ (subset_univ _) hGX hGY
      obtain ⟨-, hintβ, hgrβ⟩ := TauCeti.Green.green_ac_flux_jordan hτβ hACβ hclβ hinjβ
        isOpen_univ (subset_univ _) hGX hGY
      have hG_on_K : ∀ z ∈ Fβ \ Dα, G z = ρ' z • V' z := fun z hz ↦
        (hG_eq z hz).eq_of_nhds
      have hflux_zero (γ : ℝ → ℂ) (τ : ℝ) (hγ_deriv : ∀ t, HasDerivAt γ (V' (γ t)) t)
          (hγ_inK : ∀ t ∈ uIcc 0 τ, γ t ∈ Fβ \ Dα) :
          (∫ t in (0 : ℝ)..τ,
            (G (γ t)).re * (deriv γ t).im - (G (γ t)).im * (deriv γ t).re) = 0 := by
        have h0 : ∀ t ∈ uIcc 0 τ,
            (G (γ t)).re * (deriv γ t).im - (G (γ t)).im * (deriv γ t).re = 0 := by
          intro t ht
          rw [hG_on_K (γ t) (hγ_inK t ht), (hγ_deriv t).deriv]
          simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, Complex.mul_im, add_zero]
          ring
        rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
      have hintα_zero :
          (∫ z in Dα, fderiv ℝ (fun w ↦ (G w).re) z 1 +
            fderiv ℝ (fun w ↦ (G w).im) z Complex.I) = 0 := by
        have hfl := hflux_zero α τα hα fun t ht ↦
          ⟨hFα_sub_Fβ (TauCeti.subset_filledHull ⟨t, ht, rfl⟩), fun hD ↦ hD.2 ⟨t, ht, rfl⟩⟩
        have hsign : (TauCeti.Contour.jordanSign α 0 τα : ℝ) ≠ 0 :=
          Int.cast_ne_zero.mpr (hACα.jordanSign_ne_zero hτα hclα hinjα)
        exact (mul_eq_zero.mp (by simpa [Dα, Cα] using hgrα.symm.trans hfl)).resolve_left hsign
      have hfr_Fα_ne : (frontier Fα).Nonempty := by
        by_contra hfr
        rw [Set.not_nonempty_iff_eq_empty, frontier_eq_closure_inter_closure,
          hFα_closed.closure_eq] at hfr
        have hFα_open : IsOpen Fα := by
          rw [← subset_interior_iff_isOpen]
          intro w hw
          by_contra hwint
          have : w ∈ Fα ∩ closure Fαᶜ := ⟨hw, by rwa [closure_compl]⟩
          rw [hfr] at this
          exact this
        have hFα_univ : Fα = Set.univ :=
          IsClopen.eq_univ ⟨hFα_closed, hFα_open⟩ ⟨0, h0α.1⟩
        have hbdd : Bornology.IsBounded (Set.univ : Set ℂ) :=
          hFα_univ ▸ (hFβ_cpt.isBounded.subset hFα_sub_Fβ)
        obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℂ)
        have hle : ‖((|R| + 1 : ℝ) : ℂ)‖ ≤ R := by
          simpa [mem_closedBall_zero_iff] using hR (mem_univ _)
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
        linarith [le_abs_self R]
      have hintβ_zero :
          (∫ z in Dβ, fderiv ℝ (fun w ↦ (G w).re) z 1 +
            fderiv ℝ (fun w ↦ (G w).im) z Complex.I) = 0 := by
        have hfl := hflux_zero β τβ hβ fun t ht ↦
          ⟨TauCeti.subset_filledHull ⟨t, ht, rfl⟩, fun hD ↦ by
            have hFα_disj_Cβ : β t ∉ Fα := by
              intro hmem
              have hCβ_conn : IsPreconnected Cβ :=
                isPreconnected_uIcc.image _ fun s _ ↦ (hβ s).continuousAt.continuousWithinAt
              have hCβ_Fα : Cβ ⊆ Fα :=
                hCβ_conn.subset_filledHull hdisj'.symm ⟨β t, ⟨t, ht, rfl⟩, hmem⟩
              have hFβ_sub_Fα : Fβ ⊆ Fα := by
                dsimp only [Fβ, Fα]
                rw [← filledHull_filledHull Cα]
                exact TauCeti.filledHull_mono hCβ_Fα
              have hFeq : Fα = Fβ := subset_antisymm hFα_sub_Fβ hFβ_sub_Fα
              obtain ⟨w, hw⟩ := hfr_Fα_ne
              have hw1 : w ∈ Cα := by
                by_contra hwCα
                have hwDα : w ∈ Dα := ⟨hFα_closed.closure_eq ▸ hw.1, hwCα⟩
                exact hw.2 (interior_maximal sdiff_subset hDα_open hwDα)
              have hw2 : w ∈ Cβ := by
                by_contra hwCβ
                have hwDβ : w ∈ Dβ := ⟨hFeq ▸ (hFα_closed.closure_eq ▸ hw.1), hwCβ⟩
                exact hw.2 (hFeq ▸ interior_maximal sdiff_subset hDβ_open hwDβ)
              exact hdisj'.notMem_of_mem_left hw1 hw2
            exact hFα_disj_Cβ hD.1⟩
        have hsign : (TauCeti.Contour.jordanSign β 0 τβ : ℝ) ≠ 0 :=
          Int.cast_ne_zero.mpr (hACβ.jordanSign_ne_zero hτβ hclβ hinjβ)
        exact (mul_eq_zero.mp (by simpa [Dβ, Cβ] using hgrβ.symm.trans hfl)).resolve_left hsign
      -- Show Fα ⊆ Dβ so Dβ \ Fα is open, nonempty, and contained in Fβ \ Dα ⊆ U'.
      have hFα_Dβ : Fα ⊆ Dβ := by
        intro z hz
        refine ⟨hFα_sub_Fβ hz, fun hzCβ ↦ ?_⟩
        have hCβ_conn : IsPreconnected Cβ :=
          isPreconnected_uIcc.image _ fun s _ ↦ (hβ s).continuousAt.continuousWithinAt
        have hCβ_Fα : Cβ ⊆ Fα := hCβ_conn.subset_filledHull hdisj'.symm ⟨z, hzCβ, hz⟩
        have hFeq : Fα = Fβ := subset_antisymm hFα_sub_Fβ
          ((TauCeti.filledHull_mono hCβ_Fα).trans (filledHull_filledHull Cα).le)
        obtain ⟨w, hw⟩ := hfr_Fα_ne
        have hw1 : w ∈ Cα := by
          by_contra hwCα
          exact hw.2 (interior_maximal sdiff_subset hDα_open ⟨hFα_closed.closure_eq ▸ hw.1, hwCα⟩)
        have hw2 : w ∈ Cβ := by
          by_contra hwCβ
          exact hw.2 (hFeq ▸ interior_maximal sdiff_subset hDβ_open
            ⟨hFeq ▸ (hFα_closed.closure_eq ▸ hw.1), hwCβ⟩)
        exact hdisj'.notMem_of_mem_left hw1 hw2
      let A : Set ℂ := Dβ \ Fα
      have hA_open : IsOpen A := hDβ_open.sdiff hFα_closed
      have hA_ne : A.Nonempty := by
        obtain ⟨p, hp⟩ := hfr_Fα_ne
        have hpDβ : p ∈ Dβ := hFα_Dβ (hFα_closed.closure_eq ▸ hp.1)
        have hp_cl : p ∈ closure Fαᶜ := by rw [closure_compl]; exact hp.2
        obtain ⟨w, hwDβ, hwFα⟩ := mem_closure_iff.mp hp_cl Dβ hDβ_open hpDβ
        exact ⟨w, hwDβ, hwFα⟩
      have hCα_vol : volume Cα = 0 := by
        refine volume_image_uIcc_eq_zero_of_contDiffOn hτα.le
          (fun t _ ↦ by rw [(hα t).deriv]; exact hα t) ?_
        have hcontV' : ContinuousOn V' U' := hV'.continuousOn
        have hcontα : ContinuousOn α (Icc 0 τα) :=
          fun t _ ↦ (hα t).continuousAt.continuousWithinAt
        exact (hcontV'.comp hcontα fun t _ ↦ hαU t).congr fun t _ ↦ (hα t).deriv
      have hDβ_ae : (Dβ : Set ℂ) =ᵐ[volume] (Dα ∪ A : Set ℂ) := by
        have hdiff : Dβ \ (Dα ∪ A) ⊆ Cα := by
          intro z ⟨hzDβ, hznot⟩
          simp only [mem_union, not_or, A, Set.mem_sdiff] at hznot
          have hzFα : z ∈ Fα := by
            by_contra hznotFα
            exact hznot.2 ⟨hzDβ, hznotFα⟩
          by_contra hzCα
          exact hznot.1 ⟨hzFα, hzCα⟩
        have hsub : Dα ∪ A ⊆ Dβ :=
          union_subset (sdiff_subset.trans hFα_Dβ) sdiff_subset
        exact (ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr hsub],
          measure_mono_null hdiff hCα_vol⟩).symm
      let divG : ℂ → ℝ := fun z ↦
        fderiv ℝ (fun w ↦ (G w).re) z 1 + fderiv ℝ (fun w ↦ (G w).im) z Complex.I
      have hintA : IntegrableOn divG A := hintβ.mono_set sdiff_subset
      have hsplit : (∫ z in Dβ, divG z) = (∫ z in Dα, divG z) + ∫ z in A, divG z := by
        rw [setIntegral_congr_set hDβ_ae, setIntegral_union
          (Set.disjoint_iff.mpr fun z ⟨hzDα, hzA⟩ ↦ hzA.2 hzDα.1)
          hA_open.measurableSet hintα hintA]
      have hintA_zero : (∫ z in A, divG z) = 0 := by linarith [hintα_zero, hintβ_zero, hsplit]
      have hdivG_eq (z : ℂ) (hz : z ∈ A) : divG z < 0 := by
        have hzK : z ∈ Fβ \ Dα := ⟨hz.1.1, fun hD ↦ hz.2 hD.1⟩
        have hloc : G =ᶠ[𝓝 z] fun w ↦ ρ' w • V' w :=
          hG_eq z hzK
        have hre : fderiv ℝ (fun w ↦ (G w).re) z =
            fderiv ℝ (fun w ↦ (ρ' w • V' w).re) z :=
          (hloc.fun_comp Complex.re).fderiv_eq
        have him : fderiv ℝ (fun w ↦ (G w).im) z =
            fderiv ℝ (fun w ↦ (ρ' w • V' w).im) z :=
          (hloc.fun_comp Complex.im).fderiv_eq
        change fderiv ℝ (fun w ↦ (G w).re) z 1 + fderiv ℝ (fun w ↦ (G w).im) z Complex.I < 0
        rw [hre, him]
        exact hdiv_lt z (hK_sub_U' hzK)
      have hmeas_pos : 0 < (volume.restrict A) (Function.support (fun z ↦ -divG z)) := by
        rw [Measure.restrict_apply' hA_open.measurableSet]
        have hsub : A ⊆ Function.support (fun z ↦ -divG z) ∩ A := fun z hz ↦
          ⟨by simp [Function.mem_support, (hdivG_eq z hz).ne], hz⟩
        exact lt_of_lt_of_le (hA_open.measure_pos volume hA_ne) (measure_mono hsub)
      have hpos : 0 < ∫ z in A, -divG z := by
        refine (integral_pos_iff_support_of_nonneg_ae ?_ hintA.neg).mpr hmeas_pos
        filter_upwards [ae_restrict_mem hA_open.measurableSet] with z hz
        exact neg_nonneg.mpr (hdivG_eq z hz).le
      have hneg : (∫ z in A, -divG z) = 0 := by rw [integral_neg, hintA_zero, neg_zero]
      linarith
    rcases nested_filledHull_of_mem_zero hC₁_cpt hC₂_cpt hC₁_conn hC₂_conn hdisj h01 h02 with
      h12 | h21
    · exact hcontra_nested hτ₁ hτ₂ hperτ₁ hperτ₂ hinj₁ hinj₂ hη₁U hη₂U hη₁ hη₂ hdisj h01 h12
    · exact hcontra_nested hτ₂ hτ₁ hperτ₂ hperτ₁ hinj₂ hinj₁ hη₂U hη₁U hη₂ hη₁ hdisj.symm h02 h21
  rcases hdiv with hlt | hgt
  · exact hcore hρ hlt
  · exact hcore hρ.neg fun x hx ↦ by rw [planarWeightedDiv_neg_weight]; linarith [hgt x hx]

/-- **Disk Bendixson–Dulac witness:** on the open unit ball $B(0, 1) \subset \mathbb{R}^2$, the
damped linear vector field $V(x, y) = (-x + y, -x - y)$ has constant divergence $-2 < 0$ and
therefore admits no nonconstant periodic orbit. -/
theorem bendixsonDulac_disk_witness :
    ¬ ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧ (¬ ∃ c, ∀ t, γ t = c) ∧
      (∀ t, γ t ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) 1) ∧
      (∀ t, HasDerivAt γ (-(γ t).1 + (γ t).2, -(γ t).1 - (γ t).2) t) := by
  let U : Set (ℝ × ℝ) := Metric.ball ((0 : ℝ), (0 : ℝ)) 1
  let V : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-p.1 + p.2, -p.1 - p.2)
  have hU : IsJordanFilled U := Convex.isJordanFilled Metric.isOpen_ball (convex_ball _ _)
  have hV : ContDiffOn ℝ 1 V U :=
    ((contDiff_fst.neg.add contDiff_snd).prodMk (contDiff_fst.neg.sub contDiff_snd)).contDiffOn
  have hρ : ContDiffOn ℝ 1 (fun _ : ℝ × ℝ ↦ (1 : ℝ)) U := contDiffOn_const
  have hdiv : ∀ x ∈ U, planarWeightedDiv (fun _ ↦ 1) V x = -2 := by
    intro x _
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ ((1 : ℝ) • V p).1)
        (-ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
      simpa [V, one_smul] using
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fun_neg.fun_add
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ ((1 : ℝ) • V p).2)
        (-ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
      simpa [V, one_smul] using
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fun_neg.fun_sub
          (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    rw [planarWeightedDiv_apply, h1.fderiv, h2.fderiv]
    norm_num
  exact bendixsonDulac_noPeriodicOrbit_simplyConnected hU hV hρ
    (Or.inl ⟨fun x hx ↦ by rw [hdiv x hx]; norm_num,
      fun x hx r hr ↦ ⟨x, ⟨Metric.mem_ball_self hr, hx⟩, by rw [hdiv x hx]; norm_num⟩⟩)

/-- **Annulus Bendixson–Dulac witness:** on the annulus $\{x : 1/2 < \|x\| < 2\}$, the vector
field $V(x, y) = (-y + x(1 - x^2 - y^2), x + y(1 - x^2 - y^2))$ has strictly negative weighted
divergence with Dulac weight $\rho(x, y) = (x^2 + y^2)^{-1}$, so it has at most one nonconstant
periodic orbit in the annulus. -/
theorem bendixsonDulac_annulus_witness :
    ∀ (γ₁ γ₂ : ℝ → ℝ × ℝ) (T₁ T₂ : ℝ),
      0 < T₁ → 0 < T₂ → Function.Periodic γ₁ T₁ → Function.Periodic γ₂ T₂ →
      (¬ ∃ c, ∀ t, γ₁ t = c) → (¬ ∃ c, ∀ t, γ₂ t = c) →
      (∀ t, γ₁ t ∈ {x : ℝ × ℝ | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 2}) →
      (∀ t, γ₂ t ∈ {x : ℝ × ℝ | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 2}) →
      (∀ t, HasDerivAt γ₁
        (-(γ₁ t).2 + (γ₁ t).1 * (1 - (γ₁ t).1 ^ 2 - (γ₁ t).2 ^ 2),
          (γ₁ t).1 + (γ₁ t).2 * (1 - (γ₁ t).1 ^ 2 - (γ₁ t).2 ^ 2)) t) →
      (∀ t, HasDerivAt γ₂
        (-(γ₂ t).2 + (γ₂ t).1 * (1 - (γ₂ t).1 ^ 2 - (γ₂ t).2 ^ 2),
          (γ₂ t).1 + (γ₂ t).2 * (1 - (γ₂ t).1 ^ 2 - (γ₂ t).2 ^ 2)) t) →
      Set.range γ₁ = Set.range γ₂ := by
  intro γ₁ γ₂ T₁ T₂ hT₁ hT₂ hper₁ hper₂ hnc₁ hnc₂ hγ₁U hγ₂U hγ₁ hγ₂
  let U : Set (ℝ × ℝ) := {x : ℝ × ℝ | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 2}
  let V : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (-p.2 + p.1 * (1 - p.1 ^ 2 - p.2 ^ 2), p.1 + p.2 * (1 - p.1 ^ 2 - p.2 ^ 2))
  let ρ : ℝ × ℝ → ℝ := fun p ↦ (p.1 ^ 2 + p.2 ^ 2)⁻¹
  have hsq_pos : ∀ p ∈ U, 0 < p.1 ^ 2 + p.2 ^ 2 := by
    intro p hp
    have hnorm : (1 / 2 : ℝ) < max |p.1| |p.2| := by simpa [Prod.norm_def] using hp.1
    rcases le_total |p.1| |p.2| with h | h
    · rw [max_eq_right h] at hnorm
      have : (1 / 4 : ℝ) < p.2 ^ 2 := by nlinarith [sq_abs p.2]
      nlinarith [sq_nonneg p.1]
    · rw [max_eq_left h] at hnorm
      have : (1 / 4 : ℝ) < p.1 ^ 2 := by nlinarith [sq_abs p.1]
      nlinarith [sq_nonneg p.2]
  have hV : ContDiffOn ℝ 1 V U :=
    ((contDiff_snd.neg.add (contDiff_fst.mul
        ((contDiff_const.sub (contDiff_fst.pow 2)).sub (contDiff_snd.pow 2)))).prodMk
      (contDiff_fst.add (contDiff_snd.mul
        ((contDiff_const.sub (contDiff_fst.pow 2)).sub (contDiff_snd.pow 2))))).contDiffOn
  have hρ : ContDiffOn ℝ 1 ρ U :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffOn.inv
      fun p hp ↦ (hsq_pos p hp).ne'
  have hdiv : ∀ p ∈ U, planarWeightedDiv ρ V p < 0 := by
    intro p hp
    have hr : 0 < p.1 ^ 2 + p.2 ^ 2 := hsq_pos p hp
    have hρd : DifferentiableAt ℝ ρ p :=
      (hρ.differentiableOn one_ne_zero p hp).differentiableAt
        (((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).mem_nhds hp)
    have hVd : DifferentiableAt ℝ V p :=
      (hV.differentiableOn one_ne_zero p hp).differentiableAt
        (((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).mem_nhds hp)
    rw [planarWeightedDiv_eq_of_differentiableAt hρd hVd]
    have hf1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)
    have hf2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)
    have hV1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (V q).1)
        ((1 - 3 * p.1 ^ 2 - p.2 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-1 - 2 * p.1 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have h := hf2.fun_neg.fun_add (hf1.fun_mul (((hasFDerivAt_const (1 : ℝ) p).fun_sub
        (hf1.fun_mul hf1)).fun_sub (hf2.fun_mul hf2)))
      have hfn : (fun i : ℝ × ℝ ↦ -(ContinuousLinearMap.snd ℝ ℝ ℝ) i +
            (ContinuousLinearMap.fst ℝ ℝ ℝ) i *
              (1 - (ContinuousLinearMap.fst ℝ ℝ ℝ) i * (ContinuousLinearMap.fst ℝ ℝ ℝ) i -
                (ContinuousLinearMap.snd ℝ ℝ ℝ) i * (ContinuousLinearMap.snd ℝ ℝ ℝ) i)) =
          (fun q : ℝ × ℝ ↦ (V q).1) := funext fun q ↦ by simp [V, sq]
      rw [hfn] at h
      refine h.congr_fderiv ?_
      ext <;> simp <;> ring
    have hV2 : HasFDerivAt (fun q : ℝ × ℝ ↦ (V q).2)
        ((1 - 2 * p.1 * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 - p.1 ^ 2 - 3 * p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have h := hf1.fun_add (hf2.fun_mul (((hasFDerivAt_const (1 : ℝ) p).fun_sub
        (hf1.fun_mul hf1)).fun_sub (hf2.fun_mul hf2)))
      have hfn : (fun i : ℝ × ℝ ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ) i +
            (ContinuousLinearMap.snd ℝ ℝ ℝ) i *
              (1 - (ContinuousLinearMap.fst ℝ ℝ ℝ) i * (ContinuousLinearMap.fst ℝ ℝ ℝ) i -
                (ContinuousLinearMap.snd ℝ ℝ ℝ) i * (ContinuousLinearMap.snd ℝ ℝ ℝ) i)) =
          (fun q : ℝ × ℝ ↦ (V q).2) := funext fun q ↦ by simp [V, sq]
      rw [hfn] at h
      refine h.congr_fderiv ?_
      ext <;> simp <;> ring
    have hρ' : HasFDerivAt ρ
        ((-(2 * p.1 / (p.1 ^ 2 + p.2 ^ 2) ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-(2 * p.2 / (p.1 ^ 2 + p.2 ^ 2) ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have hr' : (ContinuousLinearMap.fst ℝ ℝ ℝ) p * (ContinuousLinearMap.fst ℝ ℝ ℝ) p +
          (ContinuousLinearMap.snd ℝ ℝ ℝ) p * (ContinuousLinearMap.snd ℝ ℝ ℝ) p ≠ 0 := by
        simpa [sq] using hr.ne'
      have h := (hasDerivAt_inv hr').comp_hasFDerivAt p
        ((hf1.fun_mul hf1).fun_add (hf2.fun_mul hf2))
      have hfn : ((fun y : ℝ ↦ y⁻¹) ∘ fun i : ℝ × ℝ ↦
            (ContinuousLinearMap.fst ℝ ℝ ℝ) i * (ContinuousLinearMap.fst ℝ ℝ ℝ) i +
              (ContinuousLinearMap.snd ℝ ℝ ℝ) i * (ContinuousLinearMap.snd ℝ ℝ ℝ) i) = ρ :=
        funext fun q ↦ by simp [ρ, sq]
      rw [hfn] at h
      refine h.congr_fderiv ?_
      ext <;> simp [div_eq_mul_inv, sq] <;> ring
    have hfst (q : ℝ × ℝ) : (ContinuousLinearMap.fst ℝ ℝ ℝ) q = q.1 := rfl
    have hsnd (q : ℝ × ℝ) : (ContinuousLinearMap.snd ℝ ℝ ℝ) q = q.2 := rfl
    rw [hV1.fderiv, hV2.fderiv, hρ'.fderiv]
    simp only [add_apply, smul_apply, hfst, hsnd, smul_eq_mul, ρ, V]
    have heq :
        (p.1 ^ 2 + p.2 ^ 2)⁻¹ *
            ((1 - 3 * p.1 ^ 2 - p.2 ^ 2) * 1 + (-1 - 2 * p.1 * p.2) * 0 +
              ((1 - 2 * p.1 * p.2) * 0 + (1 - p.1 ^ 2 - 3 * p.2 ^ 2) * 1)) +
          (-(2 * p.1 / (p.1 ^ 2 + p.2 ^ 2) ^ 2) * (-p.2 + p.1 * (1 - p.1 ^ 2 - p.2 ^ 2)) +
            -(2 * p.2 / (p.1 ^ 2 + p.2 ^ 2) ^ 2) * (p.1 + p.2 * (1 - p.1 ^ 2 - p.2 ^ 2))) = -2 := by
      field_simp [hr.ne']
      ring
    rw [heq]
    norm_num
  exact bendixsonDulac_atMostOnePeriodicOrbit_annulus (by norm_num) (by norm_num)
    hV hρ (Or.inl hdiv) hT₁ hT₂ hper₁ hper₂ hnc₁ hnc₂ hγ₁U hγ₂U hγ₁ hγ₂

end BendixsonDulac

end Analysis.DelayKrasovskiiLienard
