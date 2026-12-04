module

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import PaperLib.Geometry.BoundedSymmetricDomain.HarishChandra
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Suffridge's Structure Theorem for Convex Mappings on the Polydisk

This module proves the holomorphic inverse function theorem on finite-dimensional complex normed
spaces and Suffridge's (1970) structure theorem for biholomorphic mappings from the open unit
polydisk `piLpDomain fun _ : ι ↦ Metric.ball (0 : ℂ) 1` in `EuclideanSpace ℂ ι` onto real-convex
open domains: every such mapping splits, up to a continuous `ℂ`-linear equivalence, into
coordinatewise one-dimensional convex univalent functions on the unit disk. As a sharpness
obstruction, the normalized quadratic shear `(z₀, z₁) ↦ (z₀ + z₁², z₁)` is biholomorphic on the
bidisk with identity Jacobian at the origin yet has a non-convex image.

## Main declarations

* `Complex.isOpen_image_of_differentiableOn_isUnit_fderiv`: a holomorphic map with invertible
  complex Fréchet derivative throughout an open set in a finite-dimensional complex normed space
  maps that open set onto an open set.
* `Complex.isBiholomorphicOn_of_differentiableOn_injOn_isUnit_fderiv`: an injective holomorphic map
  with invertible complex Fréchet derivative throughout an open set in a finite-dimensional complex
  normed space is biholomorphic onto its image.
* `Complex.eq_coordwise_of_normalized_convex_biholomorphic_polydisk`: normalized Suffridge
  structure theorem (`f 0 = 0`, `fderiv ℂ f 0 = id`), yielding coordinatewise normalized convex
  univalent functions `φ k` on `Metric.ball (0 : ℂ) 1`.
* `Complex.exists_linearEquiv_coordwise_convex_of_biholomorphic_polydisk`: full Suffridge structure
  theorem for biholomorphic maps from the open unit polydisk onto convex open domains.
* `Complex.exists_linearEquiv_coordwise_convex_of_convex_polydisk`: unbundled version assuming
  holomorphicity, injectivity, invertible Jacobian, and convexity of the image.
* `Complex.not_convex_image_quadraticShear_polydisk`: sharpness witness showing that the normalized
  quadratic shear on the bidisk does not have a convex image.
-/

public section

open Filter Function Metric Set
open scoped ComplexConjugate Topology

namespace Complex

open PaperLib.Complex

/-! ### Holomorphic inverse function theorem on finite-dimensional spaces -/

section HolomorphicInverseFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

private noncomputable def isUnitCLMToCLE {L : E →L[ℂ] E} (hu : IsUnit L) :
    {e : E ≃L[ℂ] E // (e : E →L[ℂ] E) = L} :=
  ⟨ContinuousLinearEquiv.equivOfInverse' (hu.unit : E →L[ℂ] E) (↑hu.unit⁻¹ : E →L[ℂ] E)
    hu.unit.mul_inv hu.unit.inv_mul, hu.unit_spec⟩

/-- A complex-differentiable map on an open subset of a finite-dimensional complex normed space
whose complex Fréchet derivative is invertible at every point maps that open set onto an open
set. -/
theorem isOpen_image_of_differentiableOn_isUnit_fderiv
    {U : Set E} {f : E → E} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hloc : ∀ z ∈ U, IsUnit (fderiv ℂ f z)) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨L, hL⟩ := isUnitCLMToCLE (hloc z hz)
  have hf_cd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) f z :=
    (hf.contDiffOn_of_finiteDimensional hU).contDiffAt (hU.mem_nhds hz)
  have hf' : HasFDerivAt f (L : E →L[ℂ] E) z :=
    hL.symm ▸ (hf.differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  let e := hf_cd.toOpenPartialHomeomorph f hf' (by simp)
  have hopen : IsOpen (e '' (e.source ∩ U)) :=
    e.isOpen_image_of_subset_source (e.open_source.inter hU) inter_subset_left
  exact Filter.mem_of_superset
    (hopen.mem_nhds ⟨z, ⟨hf_cd.mem_toOpenPartialHomeomorph_source hf' (by simp), hz⟩, rfl⟩)
    fun _ ⟨x, hx, hfx⟩ ↦ ⟨x, hx.2, hfx⟩

/-- **Holomorphic inverse function theorem**: an injective complex-differentiable map on an open
subset of a finite-dimensional complex normed space whose complex Fréchet derivative is invertible
at every point is biholomorphic onto its image. -/
theorem isBiholomorphicOn_of_differentiableOn_injOn_isUnit_fderiv
    {U : Set E} {f : E → E} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hinj : Set.InjOn f U) (hloc : ∀ z ∈ U, IsUnit (fderiv ℂ f z)) :
    IsBiholomorphicOn f U (f '' U) := by
  let g : E → E := Function.invFunOn f U
  have hleft : LeftInvOn g f U := hinj.leftInvOn_invFunOn
  have hgd : DifferentiableOn ℂ g (f '' U) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨L, hL⟩ := isUnitCLMToCLE (hloc z hz)
    have hf_cd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) f z :=
      (hf.contDiffOn_of_finiteDimensional hU).contDiffAt (hU.mem_nhds hz)
    have hf' : HasFDerivAt f (L : E →L[ℂ] E) z :=
      hL.symm ▸ (hf.differentiableAt (hU.mem_nhds hz)).hasFDerivAt
    let e := hf_cd.toOpenPartialHomeomorph f hf' (by simp)
    have hloc_diff : DifferentiableAt ℂ (hf_cd.localInverse hf' (by simp)) (f z) :=
      (hf_cd.to_localInverse hf' (by simp)).differentiableAt (by simp)
    have hopen : IsOpen (e '' (e.source ∩ U)) :=
      e.isOpen_image_of_subset_source (e.open_source.inter hU) inter_subset_left
    have hev : g =ᶠ[𝓝 (f z)] hf_cd.localInverse hf' (by simp) := by
      filter_upwards [hopen.mem_nhds
        ⟨z, ⟨hf_cd.mem_toOpenPartialHomeomorph_source hf' (by simp), hz⟩, rfl⟩] with y ⟨x, hx, hy⟩
      rw [← hy]; exact (hleft hx.2).trans (e.left_inv hx.1).symm
    exact (hloc_diff.congr_of_eventuallyEq hev).differentiableWithinAt
  exact isBiholomorphicOn_iff.mpr ⟨hf, ⟨mapsTo_image f U, hinj, surjOn_image f U⟩, g, hgd, hleft,
    (surjOn_image f U).rightInvOn_invFunOn⟩

end HolomorphicInverseFunction

/-! ### One-variable and geometric auxiliary lemmas -/

section OneVariableHelpers

private lemma eq_id_of_mapsTo_ball_of_deriv_eq_one {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    (h0 : h 0 = 0) (hd0 : deriv h 0 = 1) :
    ∀ ξ ∈ ball (0 : ℂ) 1, h ξ = ξ := by
  have haff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hd
    (by simpa only [h0] using hmaps) (mem_ball_self zero_lt_one) (by simp [hd0])
  intro ξ hξ
  simpa only [h0, sub_zero, dslope_same, hd0, smul_eq_mul, mul_one, zero_add] using haff hξ

private lemma eq_const_of_midpoint_norm_le {r : ℝ} (hr : 0 < r) {u : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) r))
    (hmid : ∀ h ∈ ball (0 : ℂ) r, ‖u h‖ + ‖u (-h)‖ ≤ 2 * ‖u 0‖) :
    ∀ h ∈ ball (0 : ℂ) r, u h = u 0 := by
  by_cases hu0 : u 0 = 0
  · intro h hh
    have hle := hmid h hh; rw [hu0, norm_zero, mul_zero] at hle
    exact (norm_eq_zero.mp (le_antisymm (by linarith [norm_nonneg (u (-h))]) (norm_nonneg _))).trans
      hu0.symm
  · let v : ℂ → ℂ := fun h ↦ (1 / 2 : ℂ) * (u h + u (-h))
    have hv_diff : DifferentiableOn ℂ v (ball (0 : ℂ) r) :=
      (differentiableOn_const (1 / 2 : ℂ)).mul
        (hu.fun_add (hu.comp differentiable_neg.differentiableOn fun h hh ↦ by
          simpa only [mem_ball_zero_iff, norm_neg] using hh))
    have hv0 : v 0 = u 0 := by simp [v]; ring
    have hv_max : IsMaxOn (norm ∘ v) (ball (0 : ℂ) r) 0 := fun h hh ↦ by
      change ‖v h‖ ≤ ‖v 0‖
      have hnorm : ‖v h‖ = (1 / 2 : ℝ) * ‖u h + u (-h)‖ := by simp [v]
      rw [hv0, hnorm]; linarith [norm_add_le (u h) (u (-h)), hmid h hh]
    have hv_eq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball 0 r).isPreconnected
      isOpen_ball hv_diff (mem_ball_self hr) hv_max
    let g : ℂ → ℂ := fun h ↦ u h - u 0
    have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) r) :=
      (hu.fun_sub (differentiableOn_const (u 0))).analyticOnNhd isOpen_ball
    have hg_odd : ∀ h ∈ ball (0 : ℂ) r, g (-h) = -g h := fun h hh ↦ by
      have hvh : (1 / 2 : ℂ) * (u h + u (-h)) = u 0 := by
        simpa only [v, const_apply, hv0] using hv_eq hh
      change u (-h) - u 0 = -(u h - u 0); linear_combination 2 * hvh
    rcases hg_an.is_constant_or_isOpen (convex_ball 0 r).isPreconnected with ⟨w, hw⟩ | hopen_map
    · intro h hh
      have hw0 : w = 0 := by simpa only [g, sub_self] using (hw 0 (mem_ball_self hr)).symm
      exact sub_eq_zero.mp ((hw h hh).trans hw0)
    · exfalso
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
        (hopen_map (ball 0 r) Subset.rfl isOpen_ball) 0 ⟨0, mem_ball_self hr, by simp [g]⟩
      have hu0_pos : 0 < ‖u 0‖ := norm_pos_iff.mpr hu0
      let ε : ℝ := δ / (2 * ‖u 0‖)
      have hε : 0 < ε := by positivity
      have hw_mem : (ε : ℂ) * Complex.I * u 0 ∈ ball (0 : ℂ) δ := by
        rw [mem_ball_zero_iff, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hε, Complex.norm_I, mul_one]
        have : ε * ‖u 0‖ = δ / 2 := by dsimp [ε]; field_simp
        linarith
      obtain ⟨h, hh, hgh⟩ := hball hw_mem
      have hnorm_gt : ∀ c : ℝ, c ≠ 0 → 1 < ‖(1 : ℂ) + (c : ℂ) * Complex.I‖ := fun c hc ↦ by
        have hsq : 1 < ‖(1 : ℂ) + (c : ℂ) * Complex.I‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith [sq_pos_of_ne_zero hc]
        nlinarith [norm_nonneg ((1 : ℂ) + (c : ℂ) * Complex.I)]
      have huh : u h = (1 + (ε : ℂ) * Complex.I) * u 0 := by linear_combination hgh
      have hunh : u (-h) = (1 + ((-ε : ℝ) : ℂ) * Complex.I) * u 0 := by
        have h1 : u (-h) - u 0 = -((ε : ℂ) * Complex.I * u 0) := by rw [← hgh]; exact hg_odd h hh
        push_cast; linear_combination h1
      have hgt1 : ‖u 0‖ < ‖u h‖ := by rw [huh, norm_mul]; nlinarith [hnorm_gt ε hε.ne']
      have hgt2 : ‖u 0‖ < ‖u (-h)‖ := by
        rw [hunh, norm_mul]; nlinarith [hnorm_gt (-ε) (neg_ne_zero.mpr hε.ne')]
      linarith [hmid h hh]

private lemma connectedComponentIn_slice_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Set E} (hV : IsOpen V) (hconv : Convex ℝ V) {w : E} (h0V : (0 : E) ∈ V) (hwV : w ∈ V) :
    let S : Set ℂ := {z : ℂ | z • w ∈ V}
    IsOpen (connectedComponentIn S 0) ∧ IsPreconnected (connectedComponentIn S 0) ∧
    (0 : ℂ) ∈ connectedComponentIn S 0 ∧ (1 : ℂ) ∈ connectedComponentIn S 0 ∧
    connectedComponentIn S 0 ⊆ S := by
  intro S
  have hS_open : IsOpen S := hV.preimage (continuous_id.smul continuous_const)
  have h0S : (0 : ℂ) ∈ S := by simpa only [S, Set.mem_ofPred_eq, zero_smul] using h0V
  have hI_sub : ((↑) : ℝ → ℂ) '' Icc (0 : ℝ) 1 ⊆ S := by
    rintro _ ⟨t, ht, rfl⟩
    change (t : ℂ) • w ∈ V
    have ht' := hconv (a := 1 - t) (b := t) h0V hwV (by linarith [ht.2]) ht.1 (by ring)
    simpa only [smul_zero, zero_add, Complex.coe_smul] using ht'
  have hI_conn : IsPreconnected (((↑) : ℝ → ℂ) '' Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).isPreconnected.image _ Complex.continuous_ofReal.continuousOn
  exact ⟨hS_open.connectedComponentIn, isPreconnected_connectedComponentIn,
    mem_connectedComponentIn h0S,
    hI_conn.subset_connectedComponentIn ⟨0, left_mem_Icc.mpr zero_le_one, Complex.ofReal_zero⟩
      hI_sub ⟨1, right_mem_Icc.mpr zero_le_one, Complex.ofReal_one⟩,
    connectedComponentIn_subset S 0⟩

private lemma one_sub_conj_mul_ne_zero_of_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - starRingEnd ℂ a * z ≠ 0 := by
  have hlt : ‖starRingEnd ℂ a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg a, norm_nonneg z]
  intro h0
  have heq : starRingEnd ℂ a * z = 1 := by linear_combination -h0
  rw [heq, norm_one] at hlt; exact lt_irrefl _ hlt

end OneVariableHelpers

/-! ### Polydisk Möbius automorphisms and Euclidean coordinate helpers -/

section PolydiskHelpers

private lemma euclideanSpace_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) : v = ∑ m : ι, v m • EuclideanSpace.single m (1 : ℂ) := by
  ext k
  have hk := map_sum (EuclideanSpace.proj (𝕜 := ℂ) k)
    (fun m : ι ↦ v m • EuclideanSpace.single m (1 : ℂ)) Finset.univ
  change v k = (EuclideanSpace.proj (𝕜 := ℂ) k) (∑ m : ι, v m • EuclideanSpace.single m (1 : ℂ))
  rw [hk, Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk.symm])
    (fun h ↦ (h (Finset.mem_univ k)).elim)]
  simp

private noncomputable def polydiskAut {ι : Type*} (a z : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (polydiscMoebius (-a.ofLp) z.ofLp)

private lemma polydiskAut_apply {ι : Type*} (a z : EuclideanSpace ℂ ι) (j : ι) :
    polydiskAut a z j = (z j + a j) / (1 + starRingEnd ℂ (a j) * z j) := by
  simp [polydiskAut, polydiscMoebius_apply, sub_neg_eq_add]

private lemma polydiskAut_zero {ι : Type*} (a : EuclideanSpace ℂ ι) : polydiskAut a 0 = a := by
  ext j; simp [polydiskAut_apply]

private lemma polydiskAut_neg_self {ι : Type*} (a : EuclideanSpace ℂ ι) :
    polydiskAut (-a) a = 0 := by
  ext j; simp [polydiskAut_apply]

private lemma isOpen_unitPolydisk {ι : Type*} [Finite ι] :
    IsOpen (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1) := by
  cases nonempty_fintype ι; exact isOpen_piLpDomain fun _ ↦ isOpen_ball

private lemma zero_mem_unitPolydisk {ι : Type*} :
    (0 : EuclideanSpace ℂ ι) ∈ piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1 :=
  zero_mem_piLpDomain fun _ ↦ mem_ball_self zero_lt_one

private lemma neg_mem_unitPolydisk {ι : Type*} {a : EuclideanSpace ℂ ι}
    (ha : a ∈ piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1) :
    -a ∈ piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1 :=
  mem_piLpDomain_iff.mpr fun j ↦ by
    simpa only [PiLp.neg_apply, mem_ball_zero_iff, norm_neg] using mem_piLpDomain_iff.mp ha j

private lemma mem_unitPolydisk_iff_ofLp {ι : Type*} [Fintype ι] {z : EuclideanSpace ℂ ι} :
    z ∈ piLpDomain (fun _ : ι ↦ ball (0 : ℂ) 1) ↔ z.ofLp ∈ ball (0 : ι → ℂ) 1 := by
  rw [mem_piLpDomain_iff, mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
  simp only [mem_ball_zero_iff]

private lemma mapsTo_polydiskAut {ι : Type*} [Finite ι] {a : EuclideanSpace ℂ ι}
    (ha : a ∈ piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1) :
    MapsTo (polydiskAut a) (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1)
      (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1) := by
  cases nonempty_fintype ι
  have hna : -a.ofLp ∈ ball (0 : ι → ℂ) 1 := by
    simpa only [mem_ball_zero_iff, norm_neg] using mem_unitPolydisk_iff_ofLp.mp ha
  exact fun _ hz ↦ mem_unitPolydisk_iff_ofLp.mpr
    (mapsTo_polydiscMoebius_ball hna (mem_unitPolydisk_iff_ofLp.mp hz))

private lemma differentiableOn_polydiskAut {ι : Type*} [Finite ι] {a : EuclideanSpace ℂ ι}
    (ha : a ∈ piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (polydiskAut a) (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1) := by
  cases nonempty_fintype ι
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ ℂ)
  have hna : -a.ofLp ∈ ball (0 : ι → ℂ) 1 := by
    simpa only [mem_ball_zero_iff, norm_neg] using mem_unitPolydisk_iff_ofLp.mp ha
  exact e.symm.differentiable.comp_differentiableOn
    ((differentiableOn_polydiscMoebius_ball hna).comp e.differentiable.differentiableOn
      fun _ hz ↦ mem_unitPolydisk_iff_ofLp.mp hz)

private lemma polydiskAut_neg_apply {ι : Type*} [Finite ι] {a z : EuclideanSpace ℂ ι}
    (ha : a ∈ piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1)
    (hz : z ∈ piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1) :
    polydiskAut (-a) (polydiskAut a z) = z := by
  cases nonempty_fintype ι
  ext j
  have h1 := congrFun (polydiscMoebius_apply_neg_apply (mem_unitPolydisk_iff_ofLp.mp ha)
    (mem_unitPolydisk_iff_ofLp.mp hz)) j
  have hneg : -(-a).ofLp = a.ofLp := by ext i; simp
  simpa only [polydiskAut, hneg] using h1

private lemma polydiskAut_apply_neg_apply {ι : Type*} [Finite ι] {a z : EuclideanSpace ℂ ι}
    (ha : a ∈ piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1)
    (hz : z ∈ piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1) :
    polydiskAut a (polydiskAut (-a) z) = z := by
  simpa only [neg_neg] using polydiskAut_neg_apply (neg_mem_unitPolydisk ha) hz

private lemma fderiv_polydiskAut_apply {ι : Type*} [Finite ι] {a z : EuclideanSpace ℂ ι}
    (ha : a ∈ piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1)
    (hz : z ∈ piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1) (u : EuclideanSpace ℂ ι) (j : ι) :
    fderiv ℂ (polydiskAut a) z u j =
      ((1 - starRingEnd ℂ (a j) * a j) / (1 + starRingEnd ℂ (a j) * z j) ^ 2) * u j := by
  cases nonempty_fintype ι
  have hP : IsOpen (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1) :=
    isOpen_piLpDomain fun _ ↦ isOpen_ball
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℂ ι ↦ polydiskAut a w j)
      ((EuclideanSpace.proj (𝕜 := ℂ) j).comp (fderiv ℂ (polydiskAut a) z)) z :=
    (EuclideanSpace.proj (𝕜 := ℂ) j).hasFDerivAt.comp z
      ((differentiableOn_polydiskAut ha).differentiableAt (hP.mem_nhds hz)).hasFDerivAt
  have hden : 1 - starRingEnd ℂ (-a j) * z j ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_lt_one (by simpa using mem_piLpDomain_iff.mp ha j)
      (mem_ball_zero_iff.mp (mem_piLpDomain_iff.mp hz j))
  have h2 : HasFDerivAt (fun w : EuclideanSpace ℂ ι ↦ polydiskAut a w j)
      (((1 - starRingEnd ℂ (-a j) * (-a j)) / (1 - starRingEnd ℂ (-a j) * z j) ^ 2) •
        EuclideanSpace.proj (𝕜 := ℂ) j) z := by
    have hc := (TauCeti.hasDerivAt_unitDiscMoebiusFormula (-a j) (z j) hden).comp_hasFDerivAt z
      (EuclideanSpace.proj (𝕜 := ℂ) j).hasFDerivAt
    have hfun : (fun w : EuclideanSpace ℂ ι ↦ (w j - -a j) / (1 - starRingEnd ℂ (-a j) * w j)) =
        fun w : EuclideanSpace ℂ ι ↦ polydiskAut a w j :=
      funext fun w ↦ by simp [polydiskAut_apply, sub_neg_eq_add]
    exact hfun ▸ hc
  have := congrArg (fun L : EuclideanSpace ℂ ι →L[ℂ] ℂ ↦ L u) (h1.unique h2)
  simpa [sub_neg_eq_add, neg_mul, mul_neg] using this

end PolydiskHelpers

/-! ### Suffridge's structure theorem for normalized convex polydisk mappings -/

section NormalizedSuffridge

/-- Substep A1–A2: directional vanishing of `DG` at `F (ζ • e_k)` on `w k = ζ`, `‖w j‖ ≤ ‖ζ‖`. -/
private lemma normalized_stepA_local {ι : Type*} [Finite ι] [DecidableEq ι]
    {F G : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι} {V : Set (EuclideanSpace ℂ ι)}
    (hV : IsOpen V) (hconv : Convex ℝ V)
    (hFd : DifferentiableOn ℂ F (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1))
    (hGd : DifferentiableOn ℂ G V) (hFV : MapsTo F (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1) V)
    (hGP : MapsTo G V (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1)) (hF0 : F 0 = 0) (hG0 : G 0 = 0)
    (hdF0 : fderiv ℂ F 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι))
    (hdG0 : fderiv ℂ G 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι))
    {k : ι} {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (hζ0 : ζ ≠ 0)
    {w : EuclideanSpace ℂ ι} (hwk : w k = ζ) (hw_le : ∀ j, ‖w j‖ ≤ ‖ζ‖) :
    (fderiv ℂ G (F (ζ • EuclideanSpace.single k 1))
      (F w - F (ζ • EuclideanSpace.single k 1))) k = 0 := by
  cases nonempty_fintype ι
  let P : Set (EuclideanSpace ℂ ι) := piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1
  let ek : EuclideanSpace ℂ ι := EuclideanSpace.single k (1 : ℂ)
  have h0V : (0 : EuclideanSpace ℂ ι) ∈ V := hF0 ▸ hFV zero_mem_unitPolydisk
  have hF0_at : HasFDerivAt F (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι)) 0 :=
    hdF0 ▸ (hFd.differentiableAt (isOpen_unitPolydisk.mem_nhds zero_mem_unitPolydisk)).hasFDerivAt
  have hG0_at : HasFDerivAt G (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι)) 0 :=
    hdG0 ▸ (hGd.differentiableAt (hV.mem_nhds h0V)).hasFDerivAt
  have hek_k : ek k = 1 := by simp [ek]
  have hsmul_ek : MapsTo (fun ξ : ℂ ↦ ξ • ek) (ball (0 : ℂ) 1) P := fun ξ hξ ↦
    mem_piLpDomain_iff.mpr fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simpa [ek] using hξ
      · simp [ek, hjk]
  let u : EuclideanSpace ℂ ι := ζ⁻¹ • w
  have huk : u k = 1 := by simp [u, hwk, inv_mul_cancel₀ hζ0]
  have hu_le : ∀ j, ‖u j‖ ≤ 1 := fun j ↦ by
    rw [PiLp.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hζ0)).mpr (by simpa only [mul_one] using hw_le j)
  have hζu : ζ • u = w := by simp [u, smul_smul, mul_inv_cancel₀ hζ0]
  have hA1 : ∀ t ∈ Icc (0 : ℝ) 1,
      G (((1 - t : ℝ) : ℂ) • F (ζ • ek) + ((t : ℝ) : ℂ) • F (ζ • u)) k = ζ := by
    intro t ht
    let W : ℂ → EuclideanSpace ℂ ι :=
      fun ξ ↦ ((1 - t : ℝ) : ℂ) • F (ξ • ek) + ((t : ℝ) : ℂ) • F (ξ • u)
    have hsmul_u : MapsTo (fun ξ : ℂ ↦ ξ • u) (ball (0 : ℂ) 1) P := fun ξ hξ ↦
      mem_piLpDomain_iff.mpr fun j ↦ by
        rw [mem_ball_zero_iff, PiLp.smul_apply, smul_eq_mul, norm_mul]
        calc ‖ξ‖ * ‖u j‖ ≤ ‖ξ‖ * 1 := mul_le_mul_of_nonneg_left (hu_le j) (norm_nonneg _)
          _ < 1 := by linarith [mem_ball_zero_iff.mp hξ]
    have hW_maps : MapsTo W (ball (0 : ℂ) 1) V := fun ξ hξ ↦ by
      have hc := hconv (a := 1 - t) (b := t) (hFV (hsmul_ek hξ)) (hFV (hsmul_u hξ))
        (by linarith [ht.2]) ht.1 (by ring)
      simpa only [W, Complex.coe_smul] using hc
    have hW_diff : DifferentiableOn ℂ W (ball (0 : ℂ) 1) :=
      ((differentiableOn_const ((1 - t : ℝ) : ℂ)).smul
        (hFd.comp (differentiable_id.smul_const ek).differentiableOn hsmul_ek)).fun_add
        ((differentiableOn_const ((t : ℝ) : ℂ)).smul
          (hFd.comp (differentiable_id.smul_const u).differentiableOn hsmul_u))
    let h : ℂ → ℂ := fun ξ ↦ G (W ξ) k
    have hW0 : W 0 = 0 := by simp [W, hF0]
    have hd_line : ∀ v : EuclideanSpace ℂ ι, HasDerivAt (fun ξ : ℂ ↦ F (ξ • v)) v 0 := fun v ↦ by
      have hlin : HasDerivAt (fun ξ : ℂ ↦ ξ • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
      have hF0' : HasFDerivAt F (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι)) ((0 : ℂ) • v) := by
        simpa only [zero_smul] using hF0_at
      simpa only [Function.comp_def, ContinuousLinearMap.id_apply] using hF0'.comp_hasDerivAt 0 hlin
    have hdW : HasDerivAt W (((1 - t : ℝ) : ℂ) • ek + ((t : ℝ) : ℂ) • u) 0 :=
      ((hd_line ek).const_smul ((1 - t : ℝ) : ℂ)).fun_add ((hd_line u).const_smul ((t : ℝ) : ℂ))
    have hdh : HasDerivAt h 1 0 := by
      have hG0' : HasFDerivAt G (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι)) (W 0) := by
        rwa [hW0]
      have hproj := (EuclideanSpace.proj (𝕜 := ℂ) k).hasFDerivAt.comp_hasDerivAt 0
        (hG0'.comp_hasDerivAt 0 hdW)
      have hval : (EuclideanSpace.proj (𝕜 := ℂ) k)
          (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι)
            (((1 - t : ℝ) : ℂ) • ek + ((t : ℝ) : ℂ) • u)) = 1 := by simp [hek_k, huk]
      rw [hval] at hproj; exact hproj
    exact eq_id_of_mapsTo_ball_of_deriv_eq_one
      ((EuclideanSpace.proj (𝕜 := ℂ) k).differentiable.comp_differentiableOn
        (hGd.comp hW_diff hW_maps))
      (fun ξ hξ ↦ ball_subset_closedBall (mem_piLpDomain_iff.mp (hGP (hW_maps hξ)) k))
      (by simp [hW0, hG0]) hdh.deriv ζ hζ
  let γC : ℂ → ℂ := fun t ↦ G (F (ζ • ek) + t • (F w - F (ζ • ek))) k
  have hγ_const : ∀ t ∈ Icc (0 : ℝ) 1, γC (t : ℂ) = ζ := fun t ht ↦ by
    have heq : F (ζ • ek) + (t : ℂ) • (F w - F (ζ • ek)) =
        ((1 - t : ℝ) : ℂ) • F (ζ • ek) + ((t : ℝ) : ℂ) • F (ζ • u) := by
      rw [hζu, Complex.coe_smul, Complex.coe_smul, Complex.coe_smul]; module
    simpa only [γC, heq] using hA1 t ht
  have hline : HasDerivAt (fun t : ℂ ↦ F (ζ • ek) + t • (F w - F (ζ • ek)))
      (F w - F (ζ • ek)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (F w - F (ζ • ek))).const_add (F (ζ • ek))
  have hGat : HasFDerivAt G (fderiv ℂ G (F (ζ • ek)))
      (F (ζ • ek) + (0 : ℂ) • (F w - F (ζ • ek))) := by
    simpa only [zero_smul, add_zero] using
      (hGd.differentiableAt (hV.mem_nhds (hFV (hsmul_ek hζ)))).hasFDerivAt
  have hγ_at : HasDerivAt (fun t : ℝ ↦ γC (t : ℂ))
      ((fderiv ℂ G (F (ζ • ek)) (F w - F (ζ • ek))) k) 0 :=
    ((EuclideanSpace.proj (𝕜 := ℂ) k).hasFDerivAt.comp_hasDerivAt (0 : ℂ)
      (hGat.comp_hasDerivAt (0 : ℂ) hline)).comp_ofReal
  have hγ_zero : HasDerivWithinAt (fun t : ℝ ↦ γC (t : ℂ)) 0 (Icc (0 : ℝ) 1) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) ζ).congr hγ_const
      (hγ_const 0 (left_mem_Icc.mpr zero_le_one))
  exact UniqueDiffWithinAt.eq_deriv (Icc (0 : ℝ) 1)
    (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one))
    hγ_at.hasDerivWithinAt hγ_zero

/-- Step A of Suffridge's proof: `F z k = 0` whenever `z ∈ P` and `z k = 0`. -/
private lemma normalized_stepA {ι : Type*} [Finite ι]
    {F G : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι} {V : Set (EuclideanSpace ℂ ι)}
    (hV : IsOpen V) (hconv : Convex ℝ V)
    (hFd : DifferentiableOn ℂ F (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1))
    (hGd : DifferentiableOn ℂ G V) (hFV : MapsTo F (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1) V)
    (hGP : MapsTo G V (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1)) (hF0 : F 0 = 0) (hG0 : G 0 = 0)
    (hdF0 : fderiv ℂ F 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι))
    (hdG0 : fderiv ℂ G 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι))
    {z : EuclideanSpace ℂ ι} (hz : z ∈ piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1)
    {k : ι} (hzk : z k = 0) : F z k = 0 := by
  cases nonempty_fintype ι; classical
  let ek : EuclideanSpace ℂ ι := EuclideanSpace.single k (1 : ℂ)
  have hP : IsOpen (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1) := isOpen_unitPolydisk
  have h0P : (0 : EuclideanSpace ℂ ι) ∈ piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1 :=
    zero_mem_unitPolydisk
  have h0V : (0 : EuclideanSpace ℂ ι) ∈ V := hF0 ▸ hFV h0P
  have hA3 : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 →
      (fderiv ℂ G (F (ζ • ek)) (F (ζ • ek + z) - F (ζ • ek))) k = 0 := by
    intro ζ hζ hζ0
    let M : NNReal := Finset.univ.sup fun j : ι ↦ ‖z j‖₊
    have hM_lt : (M : ℝ) < 1 := by
      have hM1 : M < 1 := (Finset.sup_lt_iff zero_lt_one).mpr fun j _ ↦ by
        exact_mod_cast (mem_ball_zero_iff.mp (mem_piLpDomain_iff.mp hz j))
      exact_mod_cast hM1
    let R : ℝ := 2 / (1 + (M : ℝ))
    have h1_lt_R : 1 < R := by
      dsimp [R]; rw [one_lt_div (by positivity : (0 : ℝ) < 1 + (M : ℝ))]; linarith
    have hline_maps : MapsTo (fun s : ℂ ↦ ζ • ek + s • z) (ball (0 : ℂ) R)
        (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1) := fun s hs ↦
      mem_piLpDomain_iff.mpr fun j ↦ by
        by_cases hjk : j = k
        · subst hjk; simpa [ek, hzk] using hζ
        · rw [mem_ball_zero_iff, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
            show ek j = 0 by simp [ek, hjk], smul_zero, zero_add, smul_eq_mul, norm_mul]
          have hzj_le : ‖z j‖ ≤ (M : ℝ) := by
            exact_mod_cast (Finset.le_sup (f := fun i : ι ↦ ‖z i‖₊) (Finset.mem_univ j))
          have hRM : R * (M : ℝ) < 1 := by
            dsimp [R]; rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
          calc ‖s‖ * ‖z j‖ ≤ R * (M : ℝ) :=
                mul_le_mul (mem_ball_zero_iff.mp hs).le hzj_le (norm_nonneg _) (by linarith)
            _ < 1 := hRM
    let ψ : ℂ → ℂ := fun s ↦ (fderiv ℂ G (F (ζ • ek)) (F (ζ • ek + s • z) - F (ζ • ek))) k
    have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) R) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) k).comp (fderiv ℂ G (F (ζ • ek)))).differentiable
        |>.comp_differentiableOn ((hFd.comp ((differentiable_const _).fun_add
          (differentiable_id.smul_const z)).differentiableOn hline_maps).fun_sub
          (differentiableOn_const _))
    have hψ_ev : ψ =ᶠ[𝓝 (0 : ℂ)] 0 := by
      filter_upwards [ball_mem_nhds (0 : ℂ) (norm_pos_iff.mpr hζ0)] with s hs
      refine normalized_stepA_local hV hconv hFd hGd hFV hGP hF0 hG0 hdF0 hdG0 hζ hζ0
        (by simp [ek, hzk]) fun j ↦ ?_
      by_cases hjk : j = k
      · subst hjk; simp [ek, hzk]
      · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
          show ek j = 0 by simp [ek, hjk], smul_zero, zero_add, smul_eq_mul, norm_mul]
        have hzj' : ‖z j‖ < 1 := mem_ball_zero_iff.mp (mem_piLpDomain_iff.mp hz j)
        calc ‖s‖ * ‖z j‖ ≤ ‖s‖ * 1 := mul_le_mul_of_nonneg_left hzj'.le (norm_nonneg _)
          _ ≤ ‖ζ‖ := by linarith [mem_ball_zero_iff.mp hs]
    have h1R : (1 : ℂ) ∈ ball (0 : ℂ) R := by simpa [mem_ball_zero_iff] using h1_lt_R
    have hzero := (hψ_diff.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball 0 R).isPreconnected (mem_ball_self (by linarith)) hψ_ev h1R
    simpa only [ψ, one_smul, Pi.zero_apply] using hzero
  let ζseq : ℕ → ℂ := fun m ↦ ((1 / ((m : ℝ) + 2) : ℝ) : ℂ)
  have hζ_tendsto : Tendsto ζseq atTop (𝓝 (0 : ℂ)) := by
    have hreal : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have hfun : ((fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) ∘ fun m : ℕ ↦ m + 1) =
          fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2) := funext fun m ↦ by simp; ring
      exact hfun ▸ h1
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hseq0 : (fun m : ℕ ↦ (fderiv ℂ G (F (ζseq m • ek))
      (F (ζseq m • ek + z) - F (ζseq m • ek))) k) = fun _ ↦ 0 := funext fun m ↦
    hA3 (ζseq m) (by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_lt_one (by positivity)]; linarith)
      (Complex.ofReal_ne_zero.mpr (by positivity))
  have hG_cont_fd : ContinuousAt (fderiv ℂ G) 0 :=
    ((hGd.contDiffOn_of_finiteDimensional hV (n := ⊤)).fderiv_of_isOpen hV (m := 0)
      (by simp)).continuousOn.continuousAt (hV.mem_nhds h0V)
  have ht_ek : Tendsto (fun m : ℕ ↦ ζseq m • ek) atTop (𝓝 (0 : EuclideanSpace ℂ ι)) := by
    simpa only [zero_smul] using hζ_tendsto.smul_const ek
  have ht_Fek : Tendsto (fun m : ℕ ↦ F (ζseq m • ek)) atTop (𝓝 (0 : EuclideanSpace ℂ ι)) := by
    simpa only [Function.comp_def, hF0] using
      (hFd.continuousOn.continuousAt (hP.mem_nhds h0P)).tendsto.comp ht_ek
  have ht_Fz : Tendsto (fun m : ℕ ↦ F (ζseq m • ek + z) - F (ζseq m • ek)) atTop (𝓝 (F z)) := by
    have h1 : Tendsto (fun m : ℕ ↦ ζseq m • ek + z) atTop (𝓝 z) := by
      simpa only [zero_add] using ht_ek.add_const z
    simpa only [Function.comp_def, sub_zero] using
      ((hFd.continuousOn.continuousAt (hP.mem_nhds hz)).tendsto.comp h1).sub ht_Fek
  have ht_DG : Tendsto (fun m : ℕ ↦ fderiv ℂ G (F (ζseq m • ek))) atTop
      (𝓝 (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι))) := by
    simpa only [Function.comp_def, hdG0] using hG_cont_fd.tendsto.comp ht_Fek
  have hclm : Tendsto (fun m : ℕ ↦
      fderiv ℂ G (F (ζseq m • ek)) (F (ζseq m • ek + z) - F (ζseq m • ek))) atTop (𝓝 (F z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht_rhs := (tendsto_iff_norm_sub_tendsto_zero.mp ht_DG).mul ht_Fz.norm |>.add
      (tendsto_iff_norm_sub_tendsto_zero.mp ht_Fz)
    rw [zero_mul, add_zero] at ht_rhs
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ht_rhs
    let Lm := fderiv ℂ G (F (ζseq m • ek))
    let vm := F (ζseq m • ek + z) - F (ζseq m • ek)
    let Id : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := ContinuousLinearMap.id ℂ _
    have hsplit : Lm vm - F z = (Lm - Id) vm + (vm - F z) := by simp [Id]
    calc ‖Lm vm - F z‖ ≤ ‖(Lm - Id) vm‖ + ‖vm - F z‖ := hsplit ▸ norm_add_le _ _
      _ ≤ ‖Lm - Id‖ * ‖vm‖ + ‖vm - F z‖ := add_le_add (ContinuousLinearMap.le_opNorm _ _) le_rfl
  have ht_eval : Tendsto (fun m : ℕ ↦
      (fderiv ℂ G (F (ζseq m • ek)) (F (ζseq m • ek + z) - F (ζseq m • ek))) k)
      atTop (𝓝 (F z k)) :=
    (EuclideanSpace.proj (𝕜 := ℂ) k).continuous.continuousAt.tendsto.comp hclm
  rw [hseq0] at ht_eval
  exact tendsto_nhds_unique ht_eval tendsto_const_nhds

/-- Step B of Suffridge's proof: `G w k = 0` whenever `w ∈ V` and `w k = 0`. -/
private lemma normalized_stepB {ι : Type*} [Finite ι]
    {F G : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι} {V : Set (EuclideanSpace ℂ ι)}
    (hV : IsOpen V) (hconv : Convex ℝ V)
    (hFd : DifferentiableOn ℂ F (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1))
    (hGd : DifferentiableOn ℂ G V) (hFV : MapsTo F (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1) V)
    (hGP : MapsTo G V (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1))
    (hleft : LeftInvOn G F (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1))
    (hF0 : F 0 = 0) (hG0 : G 0 = 0)
    (hdF0 : fderiv ℂ F 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι))
    (hdG0 : fderiv ℂ G 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι))
    {w : EuclideanSpace ℂ ι} (hw : w ∈ V) {k : ι} (hwk : w k = 0) : G w k = 0 := by
  cases nonempty_fintype ι; classical
  let P : Set (EuclideanSpace ℂ ι) := piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1
  let ek : EuclideanSpace ℂ ι := EuclideanSpace.single k (1 : ℂ)
  have hP : IsOpen P := isOpen_unitPolydisk
  have h0V : (0 : EuclideanSpace ℂ ι) ∈ V := hF0 ▸ hFV zero_mem_unitPolydisk
  let Ek : Submodule ℂ (EuclideanSpace ℂ ι) :=
    LinearMap.ker (EuclideanSpace.proj (𝕜 := ℂ) k).toLinearMap
  let incl : Ek →L[ℂ] EuclideanSpace ℂ ι := Ek.subtypeL
  let projSubLin : EuclideanSpace ℂ ι →ₗ[ℂ] Ek :=
    { toFun := fun v ↦ ⟨v - v k • ek, by change (v - v k • ek) k = 0; simp [ek]⟩
      map_add' := fun u v ↦ by ext j; simp [add_smul]; ring
      map_smul' := fun c v ↦ by ext j; simp [mul_smul]; ring }
  let projSub : EuclideanSpace ℂ ι →L[ℂ] Ek := projSubLin.toContinuousLinearMap
  have hproj_incl : projSub.comp incl = ContinuousLinearMap.id ℂ Ek := by
    ext x j; have hxk : (x : EuclideanSpace ℂ ι) k = 0 := x.2
    simp [projSub, projSubLin, incl, hxk]
  let Fred : Ek → Ek := fun x ↦ projSub (F (incl x))
  have hFred_cd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) Fred 0 := by
    have hF0_cd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) F (incl 0) := by
      simpa only [map_zero] using
        (hFd.contDiffOn_of_finiteDimensional hP).contDiffAt (hP.mem_nhds zero_mem_unitPolydisk)
    exact (projSub.contDiff.contDiffAt).comp 0 (hF0_cd.comp 0 incl.contDiff.contDiffAt)
  have hFred_fd : HasFDerivAt Fred ((ContinuousLinearEquiv.refl ℂ Ek : Ek →L[ℂ] Ek)) 0 := by
    have hF0_at : HasFDerivAt F (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι)) (incl 0) := by
      simpa only [map_zero] using
        (hdF0 ▸ (hFd.differentiableAt (hP.mem_nhds zero_mem_unitPolydisk)).hasFDerivAt)
    have hc := projSub.hasFDerivAt.comp 0 (hF0_at.comp 0 incl.hasFDerivAt)
    rw [ContinuousLinearMap.id_comp, hproj_incl] at hc; exact hc
  let e := hFred_cd.toOpenPartialHomeomorph Fred hFred_fd (by simp)
  have himg_open : IsOpen (e '' (e.source ∩ incl ⁻¹' P)) :=
    e.isOpen_image_of_subset_source (e.open_source.inter (hP.preimage incl.continuous))
      inter_subset_left
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp himg_open 0
    ⟨0, ⟨hFred_cd.mem_toOpenPartialHomeomorph_source hFred_fd (by simp), zero_mem_unitPolydisk⟩,
      by simp [e, Fred, incl, hF0]⟩
  have hlocal : ∀ w' : EuclideanSpace ℂ ι, w' k = 0 → ‖w'‖ < r → G w' k = 0 := by
    intro w' hw'k hw'r
    obtain ⟨x, hx, hFx⟩ := hball (show (⟨w', hw'k⟩ : Ek) ∈ ball (0 : Ek) r by
      rw [mem_ball_zero_iff]; exact hw'r)
    have hFzk : F (incl x) k = 0 :=
      normalized_stepA hV hconv hFd hGd hFV hGP hF0 hG0 hdF0 hdG0 hx.2 x.2
    have hFw' : F (incl x) = w' := by
      have hsub := congrArg (fun y : Ek ↦ (y : EuclideanSpace ℂ ι)) hFx
      change F (incl x) - (F (incl x) k) • ek = w' at hsub
      simpa only [hFzk, zero_smul, sub_zero] using hsub
    rw [← hFw', hleft hx.2]; exact x.2
  obtain ⟨hWw_open, hWw_conn, h0Ww, h1Ww, hWw_sub⟩ :=
    connectedComponentIn_slice_props hV hconv h0V hw
  let Ww : Set ℂ := connectedComponentIn {s : ℂ | s • w ∈ V} 0
  let φ : ℂ → ℂ := fun s ↦ G (s • w) k
  have hφ_an : AnalyticOnNhd ℂ φ Ww :=
    ((EuclideanSpace.proj (𝕜 := ℂ) k).differentiable.comp_differentiableOn
      (hGd.comp (differentiable_id.smul_const w).differentiableOn
        fun _ hs ↦ hWw_sub hs)).analyticOnNhd hWw_open
  have hφ_ev : φ =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have hcont : ContinuousAt (fun s : ℂ ↦ s • w) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have hnhds : (fun s : ℂ ↦ s • w) ⁻¹' ball (0 : EuclideanSpace ℂ ι) r ∈ 𝓝 (0 : ℂ) :=
      hcont.preimage_mem_nhds
        (by simpa only [zero_smul] using ball_mem_nhds (0 : EuclideanSpace ℂ ι) hr)
    filter_upwards [hnhds] with s hs
    exact hlocal (s • w) (by simp [hwk]) (mem_ball_zero_iff.mp hs)
  simpa only [φ, one_smul, Pi.zero_apply] using
    hφ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hWw_conn h0Ww hφ_ev h1Ww

/-- Directional derivative reduction along a coordinate hyperplane. -/
private lemma fderiv_coord_of_zero_coord {ι : Type*} [Finite ι] [DecidableEq ι]
    {H : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι} {U : Set (EuclideanSpace ℂ ι)} {k : ι}
    (hU : IsOpen U) (hHd : DifferentiableOn ℂ H U)
    (hzero : ∀ w ∈ U, w k = 0 → H w k = 0)
    {w : EuclideanSpace ℂ ι} (hw : w ∈ U) (hwk : w k = 0) (v : EuclideanSpace ℂ ι) :
    (fderiv ℂ H w v) k = v k * (fderiv ℂ H w (EuclideanSpace.single k 1)) k := by
  cases nonempty_fintype ι
  let ek : EuclideanSpace ℂ ι := EuclideanSpace.single k (1 : ℂ)
  let v0 : EuclideanSpace ℂ ι := v - v k • ek
  have hv0k : v0 k = 0 := by simp [v0, ek]
  have hline : HasDerivAt (fun t : ℂ ↦ w + t • v0) v0 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v0).const_add w
  have hHat : HasFDerivAt H (fderiv ℂ H w) (w + (0 : ℂ) • v0) := by
    simpa only [zero_smul, add_zero] using (hHd.differentiableAt (hU.mem_nhds hw)).hasFDerivAt
  have hderiv : HasDerivAt (fun t : ℂ ↦ H (w + t • v0) k) ((fderiv ℂ H w v0) k) 0 :=
    (EuclideanSpace.proj (𝕜 := ℂ) k).hasFDerivAt.comp_hasDerivAt 0 (hHat.comp_hasDerivAt 0 hline)
  have hev : (fun t : ℂ ↦ H (w + t • v0) k) =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have hcont : ContinuousAt (fun t : ℂ ↦ w + t • v0) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    filter_upwards [hcont.preimage_mem_nhds
      (by simpa only [zero_smul, add_zero] using hU.mem_nhds hw)] with t ht
    exact hzero (w + t • v0) ht (by simp [hwk, hv0k])
  have hv0_zero : (fderiv ℂ H w v0) k = 0 :=
    hderiv.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hev)
  have hv_split : v = v0 + v k • ek := by simp [v0]
  conv_lhs => rw [hv_split]
  rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv0_zero, zero_add]

/-- Midpoint norm concavity of `w ↦ ((fderiv ℂ G w e_k) k)⁻¹` on `V ∩ {w | w k = 0}`. -/
private lemma normalized_stepC_midpoint {ι : Type*} [Finite ι] [DecidableEq ι]
    {F G : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι} {V : Set (EuclideanSpace ℂ ι)} {k : ι}
    (hV : IsOpen V) (hconv : Convex ℝ V)
    (hFd : DifferentiableOn ℂ F (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1))
    (hGd : DifferentiableOn ℂ G V) (hFV : MapsTo F (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1) V)
    (hGP : MapsTo G V (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1)) (hright : RightInvOn G F V)
    (hstepB : ∀ w ∈ V, w k = 0 → G w k = 0)
    (hu_eq : ∀ w ∈ V, w k = 0 → (fderiv ℂ G w (EuclideanSpace.single k 1)) k ≠ 0 ∧
      ((fderiv ℂ G w (EuclideanSpace.single k 1)) k)⁻¹ =
        (fderiv ℂ F (G w) (EuclideanSpace.single k 1)) k)
    {w₁ w₂ : EuclideanSpace ℂ ι} (hw₁ : w₁ ∈ V) (hw₂ : w₂ ∈ V)
    (hw₁k : w₁ k = 0) (hw₂k : w₂ k = 0) :
    let ek : EuclideanSpace ℂ ι := EuclideanSpace.single k (1 : ℂ)
    let u : EuclideanSpace ℂ ι → ℂ := fun w ↦ ((fderiv ℂ G w ek) k)⁻¹
    ‖u w₁‖ + ‖u w₂‖ ≤ 2 * ‖u (((1 / 2 : ℝ) : ℂ) • (w₁ + w₂))‖ := by
  cases nonempty_fintype ι
  intro ek u
  let P : Set (EuclideanSpace ℂ ι) := piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1
  have hP : IsOpen P := isOpen_piLpDomain fun _ ↦ isOpen_ball
  have hek_k : ek k = 1 := by simp [ek]
  let w₀ : EuclideanSpace ℂ ι := ((1 / 2 : ℝ) : ℂ) • (w₁ + w₂)
  have hw₀ : w₀ ∈ V := by
    have hc := hconv (a := 1 / 2) (b := 1 / 2) hw₁ hw₂ (by norm_num) (by norm_num) (by norm_num)
    simpa only [w₀, Complex.coe_smul, smul_add] using hc
  have hw₀k : w₀ k = 0 := by simp [w₀, hw₁k, hw₂k]
  have hu₁_ne : u w₁ ≠ 0 := inv_ne_zero (hu_eq w₁ hw₁ hw₁k).1
  have hu₂_ne : u w₂ ≠ 0 := inv_ne_zero (hu_eq w₂ hw₂ hw₂k).1
  have hu₀_ne : u w₀ ≠ 0 := inv_ne_zero (hu_eq w₀ hw₀ hw₀k).1
  let c₁ : ℂ := ((‖u w₁‖ : ℝ) : ℂ) / u w₁
  let c₂ : ℂ := ((‖u w₂‖ : ℝ) : ℂ) / u w₂
  have hc₁_norm : ‖c₁‖ = 1 := by simp [c₁, div_self (norm_ne_zero_iff.mpr hu₁_ne)]
  have hc₂_norm : ‖c₂‖ = 1 := by simp [c₂, div_self (norm_ne_zero_iff.mpr hu₂_ne)]
  let b₁ : EuclideanSpace ℂ ι := G w₁
  let b₂ : EuclideanSpace ℂ ι := G w₂
  have hshift : ∀ (b' : EuclideanSpace ℂ ι) (c' : ℂ), b' ∈ P → b' k = 0 → ‖c'‖ = 1 →
      MapsTo (fun ξ : ℂ ↦ b' + (ξ * c') • ek) (ball (0 : ℂ) 1) P := fun b' c' hb'P hb'k hc' ξ hξ ↦
    mem_piLpDomain_iff.mpr fun j ↦ by
      by_cases hjk : j = k
      · subst hjk
        simp only [PiLp.add_apply, PiLp.smul_apply, hb'k, zero_add, hek_k, smul_eq_mul, mul_one,
          mem_ball_zero_iff, norm_mul, hc']
        simpa only [mem_ball_zero_iff] using hξ
      · simpa [ek, hjk] using mem_piLpDomain_iff.mp hb'P j
  let M : ℂ → EuclideanSpace ℂ ι :=
    fun ξ ↦ ((1 / 2 : ℝ) : ℂ) • (F (b₁ + (ξ * c₁) • ek) + F (b₂ + (ξ * c₂) • ek))
  have hM_maps : MapsTo M (ball (0 : ℂ) 1) V := fun ξ hξ ↦ by
    have h1 := hFV (hshift b₁ c₁ (hGP hw₁) (hstepB w₁ hw₁ hw₁k) hc₁_norm hξ)
    have h2 := hFV (hshift b₂ c₂ (hGP hw₂) (hstepB w₂ hw₂ hw₂k) hc₂_norm hξ)
    have hc := hconv (a := 1 / 2) (b := 1 / 2) h1 h2 (by norm_num) (by norm_num) (by norm_num)
    simpa only [M, Complex.coe_smul, smul_add] using hc
  have hM_diff : DifferentiableOn ℂ M (ball (0 : ℂ) 1) := by
    have d1 := hFd.comp ((differentiable_const b₁).fun_add
      ((differentiable_id.mul_const c₁).smul_const ek)).differentiableOn
      (hshift b₁ c₁ (hGP hw₁) (hstepB w₁ hw₁ hw₁k) hc₁_norm)
    have d2 := hFd.comp ((differentiable_const b₂).fun_add
      ((differentiable_id.mul_const c₂).smul_const ek)).differentiableOn
      (hshift b₂ c₂ (hGP hw₂) (hstepB w₂ hw₂ hw₂k) hc₂_norm)
    exact (differentiableOn_const ((1 / 2 : ℝ) : ℂ)).smul (d1.fun_add d2)
  let h : ℂ → ℂ := fun ξ ↦ G (M ξ) k
  have hM0 : M 0 = w₀ := by simp [M, b₁, b₂, hright hw₁, hright hw₂, w₀]
  have hh0 : h 0 = 0 := by dsimp [h]; rw [hM0]; exact hstepB w₀ hw₀ hw₀k
  have hle1 : ‖deriv h 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball
      ((EuclideanSpace.proj (𝕜 := ℂ) k).differentiable.comp_differentiableOn
        (hGd.comp hM_diff hM_maps))
      (fun ξ hξ ↦ by
        rw [hh0]; exact ball_subset_closedBall (mem_piLpDomain_iff.mp (hGP (hM_maps hξ)) k))
      zero_lt_one
  have hd_term : ∀ (b' : EuclideanSpace ℂ ι) (c' : ℂ), b' ∈ P →
      HasDerivAt (fun ξ : ℂ ↦ F (b' + (ξ * c') • ek)) (c' • fderiv ℂ F b' ek) 0 := by
    intro b' c' hb'P
    have hlin : HasDerivAt (fun ξ : ℂ ↦ b' + (ξ * c') • ek) (c' • ek) 0 :=
      (((by simpa using (hasDerivAt_id (0 : ℂ)).mul_const c' :
        HasDerivAt (fun ξ : ℂ ↦ ξ * c') c' 0).smul_const ek).const_add b')
    have hFat : HasFDerivAt F (fderiv ℂ F b') (b' + ((0 : ℂ) * c') • ek) := by
      simpa only [zero_mul, zero_smul, add_zero] using
        (hFd.differentiableAt (hP.mem_nhds hb'P)).hasFDerivAt
    have hc := hFat.comp_hasDerivAt 0 hlin
    rw [map_smul] at hc; exact hc
  have hdM : HasDerivAt M (((1 / 2 : ℝ) : ℂ) •
      (c₁ • fderiv ℂ F b₁ ek + c₂ • fderiv ℂ F b₂ ek)) 0 :=
    ((hd_term b₁ c₁ (hGP hw₁)).fun_add (hd_term b₂ c₂ (hGP hw₂))).const_smul ((1 / 2 : ℝ) : ℂ)
  have hGat : HasFDerivAt G (fderiv ℂ G w₀) (M 0) := by
    simpa only [hM0] using (hGd.differentiableAt (hV.mem_nhds hw₀)).hasFDerivAt
  have hdh : HasDerivAt h ((fderiv ℂ G w₀ (((1 / 2 : ℝ) : ℂ) •
      (c₁ • fderiv ℂ F b₁ ek + c₂ • fderiv ℂ F b₂ ek))) k) 0 :=
    (EuclideanSpace.proj (𝕜 := ℂ) k).hasFDerivAt.comp_hasDerivAt 0 (hGat.comp_hasDerivAt 0 hdM)
  have hu1_eq : (fderiv ℂ F b₁ ek) k = u w₁ := (hu_eq w₁ hw₁ hw₁k).2.symm
  have hu2_eq : (fderiv ℂ F b₂ ek) k = u w₂ := (hu_eq w₂ hw₂ hw₂k).2.symm
  have hderiv_val : deriv h 0 =
      ((1 / 2 : ℝ) : ℂ) * (((‖u w₁‖ + ‖u w₂‖ : ℝ) : ℂ) * (fderiv ℂ G w₀ ek) k) := by
    rw [hdh.deriv, fderiv_coord_of_zero_coord hV hGd hstepB hw₀ hw₀k]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hu1_eq, hu2_eq, ofReal_add]
    rw [show c₁ * u w₁ = ((‖u w₁‖ : ℝ) : ℂ) from div_mul_cancel₀ _ hu₁_ne,
      show c₂ * u w₂ = ((‖u w₂‖ : ℝ) : ℂ) from div_mul_cancel₀ _ hu₂_ne]
    change ((1 / 2 : ℝ) : ℂ) * (((‖u w₁‖ : ℝ) : ℂ) + ((‖u w₂‖ : ℝ) : ℂ)) *
      (fderiv ℂ G w₀ ek) k = _
    ring
  rw [hderiv_val, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    show ‖(fderiv ℂ G w₀ ek) k‖ = ‖u w₀‖⁻¹ by simp [u]] at hle1
  have hu₀_pos : 0 < ‖u w₀‖ := norm_pos_iff.mpr hu₀_ne
  have hmul := mul_le_mul_of_nonneg_right hle1 (by positivity : (0 : ℝ) ≤ 2 * ‖u w₀‖)
  have hlhs : 1 / 2 * ((‖u w₁‖ + ‖u w₂‖) * ‖u w₀‖⁻¹) * (2 * ‖u w₀‖) = ‖u w₁‖ + ‖u w₂‖ := by
    field_simp
  linarith

/-- Step C of Suffridge's proof: `(fderiv ℂ F b e_k) k = 1` whenever `b ∈ P` and `b k = 0`. -/
private lemma normalized_stepC {ι : Type*} [Finite ι] [DecidableEq ι]
    {F G : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι} {V : Set (EuclideanSpace ℂ ι)}
    (hV : IsOpen V) (hconv : Convex ℝ V)
    (hFd : DifferentiableOn ℂ F (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1))
    (hGd : DifferentiableOn ℂ G V) (hFV : MapsTo F (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1) V)
    (hGP : MapsTo G V (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1))
    (hleft : LeftInvOn G F (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1)) (hright : RightInvOn G F V)
    (hF0 : F 0 = 0) (hG0 : G 0 = 0)
    (hdF0 : fderiv ℂ F 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι))
    (hdG0 : fderiv ℂ G 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι))
    {b : EuclideanSpace ℂ ι} (hb : b ∈ piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1)
    {k : ι} (hbk : b k = 0) : (fderiv ℂ F b (EuclideanSpace.single k 1)) k = 1 := by
  cases nonempty_fintype ι
  let P : Set (EuclideanSpace ℂ ι) := piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1
  let ek : EuclideanSpace ℂ ι := EuclideanSpace.single k (1 : ℂ)
  have hP : IsOpen P := isOpen_unitPolydisk
  have h0V : (0 : EuclideanSpace ℂ ι) ∈ V := hF0 ▸ hFV zero_mem_unitPolydisk
  have hek_k : ek k = 1 := by simp [ek]
  have hstepA : ∀ z ∈ P, z k = 0 → F z k = 0 := fun z hz hzk ↦
    normalized_stepA hV hconv hFd hGd hFV hGP hF0 hG0 hdF0 hdG0 hz hzk
  have hstepB : ∀ w ∈ V, w k = 0 → G w k = 0 := fun w hw hwk ↦
    normalized_stepB hV hconv hFd hGd hFV hGP hleft hF0 hG0 hdF0 hdG0 hw hwk
  let u : EuclideanSpace ℂ ι → ℂ := fun w ↦ ((fderiv ℂ G w ek) k)⁻¹
  have hu_eq : ∀ w ∈ V, w k = 0 → (fderiv ℂ G w ek) k ≠ 0 ∧ u w = (fderiv ℂ F (G w) ek) k := by
    intro w hw hwk
    have hcomp : (fderiv ℂ G w).comp (fderiv ℂ F (G w)) =
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι) := by
      have hG_at : HasFDerivAt G (fderiv ℂ G w) (F (G w)) := by
        simpa only [hright hw] using (hGd.differentiableAt (hV.mem_nhds hw)).hasFDerivAt
      have hev : (G ∘ F) =ᶠ[𝓝 (G w)] id :=
        Filter.eventually_of_mem (hP.mem_nhds (hGP hw)) fun x hx ↦ hleft hx
      exact ((hG_at.comp (G w) (hFd.differentiableAt
        (hP.mem_nhds (hGP hw))).hasFDerivAt).congr_of_eventuallyEq
        hev.symm).unique (hasFDerivAt_id (G w))
    have hprod : (fderiv ℂ F (G w) ek) k * (fderiv ℂ G w ek) k = 1 := by
      have h1 := congrArg (fun L : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι ↦ (L ek) k) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hek_k] at h1
      rwa [fderiv_coord_of_zero_coord hV hGd hstepB hw hwk] at h1
    have hne : (fderiv ℂ G w ek) k ≠ 0 := right_ne_zero_of_mul_eq_one hprod
    exact ⟨hne, mul_right_cancel₀ hne (by dsimp [u]; rw [inv_mul_cancel₀ hne, hprod])⟩
  have hu0 : u 0 = 1 := by simp [u, hdG0, hek_k]
  have hu_diff : ∀ w ∈ V, w k = 0 → DifferentiableAt ℂ u w := fun w hw hwk ↦ by
    have hfd_diff : DifferentiableOn ℂ (fderiv ℂ G) V :=
      ((hGd.contDiffOn_of_finiteDimensional hV (n := ⊤)).fderiv_of_isOpen hV (m := 1)
        (by simp)).differentiableOn one_ne_zero
    exact ((EuclideanSpace.proj (𝕜 := ℂ) k).differentiableAt.comp w
      ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ ι) ek).differentiableAt.comp w
        (hfd_diff.differentiableAt (hV.mem_nhds hw)))).inv (hu_eq w hw hwk).1
  have hu_one : ∀ w ∈ V, w k = 0 → u w = 1 := fun w hw hwk ↦ by
    obtain ⟨hWw_open, hWw_conn, h0Ww, h1Ww, hWw_sub⟩ :=
      connectedComponentIn_slice_props hV hconv h0V hw
    let Ww : Set ℂ := connectedComponentIn {s : ℂ | s • w ∈ V} 0
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWw_open 0 h0Ww
    let φ : ℂ → ℂ := fun s ↦ u (s • w)
    have hφ_diff : DifferentiableOn ℂ φ Ww := fun s hs ↦
      ((hu_diff (s • w) (hWw_sub hs) (by simp [hwk])).comp s
        (differentiable_id.smul_const w).differentiableAt).differentiableWithinAt
    have hφ_const : ∀ h ∈ ball (0 : ℂ) r, φ h = 1 := fun h hh ↦ by
      have hc := eq_const_of_midpoint_norm_le hr (hφ_diff.mono hball) (fun x hx ↦ by
        have hneg : -x ∈ ball (0 : ℂ) r := by simpa only [mem_ball_zero_iff, norm_neg] using hx
        have h1 := normalized_stepC_midpoint hV hconv hFd hGd hFV hGP hright hstepB hu_eq
          (hWw_sub (hball hx)) (hWw_sub (hball hneg)) (by simp [hwk]) (by simp [hwk])
        have hsum0 : ((1 / 2 : ℝ) : ℂ) • (x • w + (-x) • w) = 0 := by simp
        simpa only [φ, hsum0, zero_smul] using h1) h hh
      simpa only [φ, zero_smul, hu0] using hc
    have h1 := ((hφ_diff.fun_sub (differentiableOn_const 1)).analyticOnNhd
      hWw_open).eqOn_zero_of_preconnected_of_eventuallyEq_zero hWw_conn h0Ww
      (Filter.eventually_of_mem (ball_mem_nhds (0 : ℂ) hr) fun s hs ↦ by simp [hφ_const s hs]) h1Ww
    exact sub_eq_zero.mp (by simpa only [φ, one_smul, Pi.zero_apply] using h1)
  have h1 := (hu_eq (F b) (hFV hb) (hstepA b hb hbk)).2
  rw [hleft hb, hu_one (F b) (hFV hb) (hstepA b hb hbk)] at h1; exact h1.symm

/-- Step D of Suffridge's proof: Möbius renormalization of `F` at `a ∈ P`. -/
private lemma normalized_stepD {ι : Type*} [Finite ι] [DecidableEq ι]
    {F G : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι} {V : Set (EuclideanSpace ℂ ι)}
    (hV : IsOpen V) (hconv : Convex ℝ V)
    (hFd : DifferentiableOn ℂ F (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1))
    (hGd : DifferentiableOn ℂ G V) (hFV : MapsTo F (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1) V)
    (hGP : MapsTo G V (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1))
    (hleft : LeftInvOn G F (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1)) (hright : RightInvOn G F V)
    {a : EuclideanSpace ℂ ι} (ha : a ∈ piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1) :
    let P : Set (EuclideanSpace ℂ ι) := piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1
    let Ainv : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := fderiv ℂ G (F a)
    (∀ k : ι, ∀ z ∈ P, z k = 0 → (Ainv (F (polydiskAut a z) - F a)) k = 0) ∧
    (∀ k : ι, ∀ z ∈ P, z k = 0 →
      (Ainv (fderiv ℂ F (polydiskAut a z) (EuclideanSpace.single k 1))) k = 1) := by
  cases nonempty_fintype ι
  intro P Ainv
  have hP : IsOpen P := isOpen_piLpDomain fun _ ↦ isOpen_ball
  have h0P : (0 : EuclideanSpace ℂ ι) ∈ P := zero_mem_piLpDomain fun _ ↦ mem_ball_self zero_lt_one
  have hna : -a ∈ P := neg_mem_unitPolydisk ha
  let FT : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι := fun z ↦ F (polydiskAut a z) - F a
  let GT : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι := fun w ↦ polydiskAut (-a) (G (w + F a))
  let Vt : Set (EuclideanSpace ℂ ι) := (fun w ↦ w - F a) '' V
  have hVt_open : IsOpen Vt := (Homeomorph.subRight (F a)).isOpenMap V hV
  have hVt_conv : Convex ℝ Vt := by
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ s t hs ht hst
    refine ⟨s • w₁ + t • w₂, hconv hw₁ hw₂ hs ht hst, ?_⟩
    dsimp only; nth_rw 1 [← one_smul ℝ (F a)]
    rw [← hst, add_smul, smul_sub, smul_sub, add_sub_add_comm]
  have hFT_d : DifferentiableOn ℂ FT P :=
    (hFd.comp (differentiableOn_polydiskAut ha) (mapsTo_polydiskAut ha)).fun_sub
      (differentiableOn_const _)
  have hGT_mapsV : MapsTo (fun w ↦ w + F a) Vt V := by
    rintro _ ⟨w, hw, rfl⟩; simpa only [sub_add_cancel] using hw
  have hGT_d : DifferentiableOn ℂ GT Vt :=
    (differentiableOn_polydiskAut hna).comp
      (hGd.comp (differentiable_id.add_const (F a)).differentiableOn hGT_mapsV)
      fun _ hw ↦ hGP (hGT_mapsV hw)
  have hFT_maps : MapsTo FT P Vt := fun z hz ↦
    ⟨F (polydiskAut a z), hFV (mapsTo_polydiskAut ha hz), rfl⟩
  have hGT_maps : MapsTo GT Vt P := fun _ hw ↦ mapsTo_polydiskAut hna (hGP (hGT_mapsV hw))
  have hleftT : LeftInvOn GT FT P := fun z hz ↦ by
    simp only [GT, FT, sub_add_cancel, hleft (mapsTo_polydiskAut ha hz),
      polydiskAut_neg_apply ha hz]
  have hrightT : RightInvOn GT FT Vt := by
    rintro _ ⟨w, hw, rfl⟩
    simp only [FT, GT, sub_add_cancel, polydiskAut_apply_neg_apply ha (hGP hw), hright hw]
  let La : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι :=
    fderivEquivOfOpen hP hVt_open hFT_maps hGT_maps hleftT hrightT hFT_d hGT_d h0P
  let Fa : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι := fun z ↦ La.symm (FT z)
  let Ga : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι := fun w ↦ GT (La w)
  let Va : Set (EuclideanSpace ℂ ι) := La.symm '' Vt
  have hVa_open : IsOpen Va := La.symm.toHomeomorph.isOpenMap Vt hVt_open
  have hVa_conv : Convex ℝ Va := by
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ s t hs ht hst
    refine ⟨s • w₁ + t • w₂, hVt_conv hw₁ hw₂ hs ht hst, ?_⟩
    simp only [← Complex.coe_smul, map_add, map_smul]
  have hGa_mapsVt : MapsTo La Va Vt := by
    rintro _ ⟨w, hw, rfl⟩; simpa only [ContinuousLinearEquiv.apply_symm_apply] using hw
  have hFa_d : DifferentiableOn ℂ Fa P := La.symm.differentiable.comp_differentiableOn hFT_d
  have hGa_d : DifferentiableOn ℂ Ga Va := hGT_d.comp La.differentiable.differentiableOn hGa_mapsVt
  have hFa_maps : MapsTo Fa P Va := fun z hz ↦ ⟨FT z, hFT_maps hz, rfl⟩
  have hGa_maps : MapsTo Ga Va P := fun _ hw ↦ hGT_maps (hGa_mapsVt hw)
  have hleft_a : LeftInvOn Ga Fa P := fun z hz ↦ by
    simp only [Ga, Fa, ContinuousLinearEquiv.apply_symm_apply, hleftT hz]
  have hright_a : RightInvOn Ga Fa Va := by
    rintro _ ⟨w, hw, rfl⟩
    simp only [Fa, Ga, ContinuousLinearEquiv.apply_symm_apply, hrightT hw]
  have hFT0 : FT 0 = 0 := by simp [FT, polydiskAut_zero]
  have hFa0 : Fa 0 = 0 := by simp [Fa, hFT0]
  have hGa0 : Ga 0 = 0 := by simp [Ga, GT, hleft ha, polydiskAut_neg_self]
  have hdFa0 : fderiv ℂ Fa 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι) := by
    have h1 : HasFDerivAt Fa ((La.symm : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι).comp
        (fderiv ℂ FT 0)) 0 :=
      La.symm.hasFDerivAt.comp 0 (hFT_d.differentiableAt (hP.mem_nhds h0P)).hasFDerivAt
    rw [h1.fderiv]
    exact ContinuousLinearMap.ext fun v ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      rw [← fderivEquivOfOpen_apply hP hVt_open hFT_maps hGT_maps hleftT hrightT hFT_d hGT_d h0P]
      exact La.symm_apply_apply v
  have hdGa0 : fderiv ℂ Ga 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι) := by
    have hGT0 : HasFDerivAt GT (fderiv ℂ GT 0) (La 0) := by
      simpa only [map_zero] using
        (hGT_d.differentiableAt (hVt_open.mem_nhds (hFT0 ▸ hFT_maps h0P))).hasFDerivAt
    have h1 : HasFDerivAt Ga ((fderiv ℂ GT 0).comp
        (La : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) 0 := hGT0.comp 0 La.hasFDerivAt
    rw [h1.fderiv]
    exact ContinuousLinearMap.ext fun v ↦ by
      have hsym : fderiv ℂ GT 0 (La v) = La.symm (La v) := by
        rw [fderivEquivOfOpen_symm_apply, hFT0]
      exact hsym.trans (La.symm_apply_apply v)
  have hfactor_ne : ∀ k : ι, 1 - starRingEnd ℂ (a k) * a k ≠ 0 := fun k ↦
    one_sub_conj_mul_ne_zero_of_lt_one (mem_ball_zero_iff.mp (mem_piLpDomain_iff.mp ha k))
      (mem_ball_zero_iff.mp (mem_piLpDomain_iff.mp ha k))
  have hLa_symm_coord : ∀ (w : EuclideanSpace ℂ ι) (k : ι),
      (La.symm w) k = (1 - starRingEnd ℂ (a k) * a k)⁻¹ * (Ainv w) k := fun w k ↦ by
    have hGT_fd : fderiv ℂ GT 0 = (fderiv ℂ (polydiskAut (-a)) a).comp Ainv := by
      have h3 : HasFDerivAt (fun x : EuclideanSpace ℂ ι ↦ x + F a)
          (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι)) 0 := (hasFDerivAt_id 0).add_const (F a)
      have h2 : HasFDerivAt G Ainv ((0 : EuclideanSpace ℂ ι) + F a) := by
        simpa only [zero_add] using (hGd.differentiableAt (hV.mem_nhds (hFV ha))).hasFDerivAt
      have h1 : HasFDerivAt (polydiskAut (-a)) (fderiv ℂ (polydiskAut (-a)) a)
          (G ((0 : EuclideanSpace ℂ ι) + F a)) := by
        simpa only [zero_add, hleft ha] using
          ((differentiableOn_polydiskAut hna).differentiableAt (hP.mem_nhds ha)).hasFDerivAt
      have hc : HasFDerivAt GT ((fderiv ℂ (polydiskAut (-a)) a).comp Ainv) 0 := by
        have h := h1.comp 0 (h2.comp 0 h3); rw [ContinuousLinearMap.comp_id] at h; exact h
      exact hc.fderiv
    have hsymm : La.symm w = fderiv ℂ GT 0 w := by rw [fderivEquivOfOpen_symm_apply, hFT0]
    rw [hsymm, hGT_fd, ContinuousLinearMap.comp_apply, fderiv_polydiskAut_apply hna ha]
    have hfac : (1 - starRingEnd ℂ ((-a) k) * (-a) k) /
        (1 + starRingEnd ℂ ((-a) k) * a k) ^ 2 = (1 - starRingEnd ℂ (a k) * a k)⁻¹ := by
      simp only [PiLp.neg_apply, map_neg, neg_mul, mul_neg, neg_neg, ← sub_eq_add_neg]
      field_simp [hfactor_ne k]
    rw [hfac]
  refine ⟨fun k z hz hzk ↦ ?_, fun k z hz hzk ↦ ?_⟩
  · have hA := normalized_stepA hVa_open hVa_conv hFa_d hGa_d hFa_maps hGa_maps
      hFa0 hGa0 hdFa0 hdGa0 hz hzk
    change (La.symm (F (polydiskAut a z) - F a)) k = 0 at hA
    rw [hLa_symm_coord] at hA
    exact (mul_eq_zero.mp hA).resolve_left (inv_ne_zero (hfactor_ne k))
  · have hC := normalized_stepC hVa_open hVa_conv hFa_d hGa_d hFa_maps hGa_maps hleft_a hright_a
      hFa0 hGa0 hdFa0 hdGa0 hz hzk
    have hTz_ek : fderiv ℂ (polydiskAut a) z (EuclideanSpace.single k 1) =
        (1 - starRingEnd ℂ (a k) * a k) • EuclideanSpace.single k 1 := by
      ext j
      rw [fderiv_polydiskAut_apply ha hz, PiLp.smul_apply, smul_eq_mul]
      by_cases hjk : j = k
      · subst hjk; simp [hzk]
      · simp [hjk]
    have hFa_fd : fderiv ℂ Fa z (EuclideanSpace.single k 1) =
        La.symm (fderiv ℂ F (polydiskAut a z)
          (fderiv ℂ (polydiskAut a) z (EuclideanSpace.single k 1))) := by
      have h2 := ((hFd.differentiableAt
        (hP.mem_nhds (mapsTo_polydiskAut ha hz))).hasFDerivAt).sub_const (F a)
      have h3 := ((differentiableOn_polydiskAut ha).differentiableAt (hP.mem_nhds hz)).hasFDerivAt
      have hc : HasFDerivAt Fa ((La.symm : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι).comp
          ((fderiv ℂ F (polydiskAut a z)).comp (fderiv ℂ (polydiskAut a) z))) z :=
        La.symm.hasFDerivAt.comp z (h2.comp z h3)
      rw [hc.fderiv]; rfl
    rw [hFa_fd, hTz_ek, map_smul, map_smul, PiLp.smul_apply, smul_eq_mul, hLa_symm_coord] at hC
    rwa [← mul_assoc, mul_inv_cancel₀ (hfactor_ne k), one_mul] at hC

/-- Explicit `k`-th row formula for `(fderiv ℂ F (ζ • e_k))⁻¹ = fderiv ℂ G (F (ζ • e_k))`. -/
private lemma normalized_stepE_ainv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F G : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι} {V : Set (EuclideanSpace ℂ ι)} (k : ι)
    (hV : IsOpen V) (hconv : Convex ℝ V)
    (hFd : DifferentiableOn ℂ F (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1))
    (hGd : DifferentiableOn ℂ G V) (hFV : MapsTo F (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1) V)
    (hGP : MapsTo G V (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1))
    (hleft : LeftInvOn G F (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1)) (hright : RightInvOn G F V)
    (hF0 : F 0 = 0) (hG0 : G 0 = 0)
    (hdF0 : fderiv ℂ F 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι))
    (hdG0 : fderiv ℂ G 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι))
    {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (y : EuclideanSpace ℂ ι) :
    let e : ι → EuclideanSpace ℂ ι := fun m ↦ EuclideanSpace.single m (1 : ℂ)
    deriv (fun s : ℂ ↦ F (s • e k) k) ζ * (fderiv ℂ G (F (ζ • e k)) y) k =
      y k - ∑ m ∈ Finset.univ.erase k, ((fderiv ℂ F (ζ • e k) (e m)) k) * y m := by
  intro e
  let P : Set (EuclideanSpace ℂ ι) := piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1
  have hP : IsOpen P := isOpen_piLpDomain fun _ ↦ isOpen_ball
  let a : EuclideanSpace ℂ ι := ζ • e k
  have ha : a ∈ P := mem_piLpDomain_iff.mpr fun m ↦ by
    by_cases hmk : m = k
    · subst hmk; simpa [a, e] using hζ
    · simp [a, e, hmk]
  have hstepA : ∀ z ∈ P, ∀ m : ι, z m = 0 → F z m = 0 := fun z hz m hzm ↦
    normalized_stepA hV hconv hFd hGd hFV hGP hF0 hG0 hdF0 hdG0 hz hzm
  have hstepC : ∀ b ∈ P, ∀ m : ι, b m = 0 → (fderiv ℂ F b (e m)) m = 1 := fun b hb m hbm ↦
    normalized_stepC hV hconv hFd hGd hFV hGP hleft hright hF0 hG0 hdF0 hdG0 hb hbm
  have hdp : (fderiv ℂ F a (e k)) k = deriv (fun s : ℂ ↦ F (s • e k) k) ζ := by
    have hlin : HasDerivAt (fun s : ℂ ↦ s • e k) (e k) ζ := by
      simpa using (hasDerivAt_id ζ).smul_const (e k)
    have hc : HasDerivAt (fun s : ℂ ↦ F (s • e k) k) ((fderiv ℂ F a (e k)) k) ζ :=
      (EuclideanSpace.proj (𝕜 := ℂ) k).hasFDerivAt.comp_hasDerivAt ζ
        ((hFd.differentiableAt (hP.mem_nhds ha)).hasFDerivAt.comp_hasDerivAt ζ hlin)
    exact hc.deriv.symm
  have hA_coord : ∀ (v : EuclideanSpace ℂ ι) (j : ι),
      (fderiv ℂ F a v) j = ∑ m : ι, v m * (fderiv ℂ F a (e m)) j := fun v j ↦ by
    have hsplit : (fderiv ℂ F a v) j = (∑ m : ι, fderiv ℂ F a (v m • e m)) j := by
      conv_lhs => rw [euclideanSpace_eq_sum_single v, map_sum]
    have hproj : (∑ m : ι, fderiv ℂ F a (v m • e m)) j = ∑ m : ι, (fderiv ℂ F a (v m • e m)) j :=
      map_sum (EuclideanSpace.proj (𝕜 := ℂ) j) _ Finset.univ
    rw [hsplit, hproj]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [map_smul]
  have hA_ne : ∀ (v : EuclideanSpace ℂ ι) (j : ι), j ≠ k → (fderiv ℂ F a v) j = v j := by
    intro v j hjk
    have haj : a j = 0 := by simp [a, e, hjk]
    rw [hA_coord v j, Finset.sum_eq_single j]
    · simp [hstepC a ha j haj]
    · intro m _ hmj
      have h0 := fderiv_coord_of_zero_coord hP hFd (fun z hz hzm ↦ hstepA z hz j hzm)
        ha haj (e m)
      simp [h0, show (e m) j = 0 by simp [e, hmj.symm]]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hA_k : ∀ v : EuclideanSpace ℂ ι,
      (fderiv ℂ F a v) k = v k * deriv (fun s : ℂ ↦ F (s • e k) k) ζ +
        ∑ m ∈ Finset.univ.erase k, ((fderiv ℂ F a (e m)) k) * v m := fun v ↦ by
    rw [hA_coord v k, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hdp]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  have hcomp_FG : (fderiv ℂ F a).comp (fderiv ℂ G (F a)) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι) := by
    have hF_at : HasFDerivAt F (fderiv ℂ F a) (G (F a)) := by
      simpa only [hleft ha] using (hFd.differentiableAt (hP.mem_nhds ha)).hasFDerivAt
    have hev : (F ∘ G) =ᶠ[𝓝 (F a)] id :=
      Filter.eventually_of_mem (hV.mem_nhds (hFV ha)) fun x hx ↦ hright hx
    exact ((hF_at.comp (F a) (hGd.differentiableAt
      (hV.mem_nhds (hFV ha))).hasFDerivAt).congr_of_eventuallyEq
      hev.symm).unique (hasFDerivAt_id (F a))
  let v : EuclideanSpace ℂ ι := fderiv ℂ G (F a) y
  have hAv : fderiv ℂ F a v = y := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      congrArg (fun L : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι ↦ L y) hcomp_FG
  have hyk : y k = v k * deriv (fun s : ℂ ↦ F (s • e k) k) ζ +
      ∑ m ∈ Finset.univ.erase k, ((fderiv ℂ F a (e m)) k) * y m := by
    rw [← hAv, hA_k v]; congr 1
    exact Finset.sum_congr rfl fun m hm ↦ by rw [← hA_ne v m (Finset.ne_of_mem_erase hm)]
  dsimp only [a, v] at hyk; linear_combination -hyk

/-- Step E of Suffridge's proof: `F w k = F (w k • e_k) k` for every `w ∈ P` and `k : ι`. -/
private lemma normalized_stepE {ι : Type*} [Finite ι] [DecidableEq ι]
    {F G : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι} {V : Set (EuclideanSpace ℂ ι)}
    (hV : IsOpen V) (hconv : Convex ℝ V)
    (hFd : DifferentiableOn ℂ F (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1))
    (hGd : DifferentiableOn ℂ G V) (hFV : MapsTo F (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1) V)
    (hGP : MapsTo G V (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1))
    (hleft : LeftInvOn G F (piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1)) (hright : RightInvOn G F V)
    (hF0 : F 0 = 0) (hG0 : G 0 = 0)
    (hdF0 : fderiv ℂ F 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι))
    (hdG0 : fderiv ℂ G 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι))
    {w : EuclideanSpace ℂ ι} (hw : w ∈ piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1) (k : ι) :
    F w k = F (w k • EuclideanSpace.single k 1) k := by
  cases nonempty_fintype ι
  let P : Set (EuclideanSpace ℂ ι) := piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1
  let e : ι → EuclideanSpace ℂ ι := fun m ↦ EuclideanSpace.single m (1 : ℂ)
  have hP : IsOpen P := isOpen_piLpDomain fun _ ↦ isOpen_ball
  have hstepA : ∀ z ∈ P, ∀ m : ι, z m = 0 → F z m = 0 := fun z hz m hzm ↦
    normalized_stepA hV hconv hFd hGd hFV hGP hF0 hG0 hdF0 hdG0 hz hzm
  have hstepC : ∀ b ∈ P, ∀ m : ι, b m = 0 → (fderiv ℂ F b (e m)) m = 1 := fun b hb m hbm ↦
    normalized_stepC hV hconv hFd hGd hFV hGP hleft hright hF0 hG0 hdF0 hdG0 hb hbm
  have hdStepA : ∀ b ∈ P, ∀ (v : EuclideanSpace ℂ ι) (m : ι),
      b m = 0 → v m = 0 → (fderiv ℂ F b v) m = 0 := fun b hb v m hbm hvm ↦ by
    rw [fderiv_coord_of_zero_coord hP hFd (fun z hz hzm ↦ hstepA z hz m hzm) hb hbm v, hvm,
      zero_mul]
  have haxis_mem : MapsTo (fun ζ : ℂ ↦ ζ • e k) (ball (0 : ℂ) 1) P := fun ζ hζ ↦
    mem_piLpDomain_iff.mpr fun m ↦ by
      by_cases hmk : m = k
      · subst hmk; simpa [e] using hζ
      · simp [e, hmk]
  let p : ℂ → ℂ := fun ζ ↦ F (ζ • e k) k
  let c : ι → ℂ → ℂ := fun m ζ ↦ (fderiv ℂ F (ζ • e k) (e m)) k
  have hM1_all : ∀ ζ ∈ ball (0 : ℂ) 1, ∀ z ∈ P, z k = 0 →
      F (polydiskAut (ζ • e k) z) k - p ζ =
        ∑ m ∈ Finset.univ.erase k, c m ζ * F (polydiskAut (ζ • e k) z) m := by
    intro ζ hζ z hz hzk
    have ha : ζ • e k ∈ P := haxis_mem hζ
    have hD := (normalized_stepD hV hconv hFd hGd hFV hGP hleft hright ha).1 k z hz hzk
    have hform : deriv p ζ * (fderiv ℂ G (F (ζ • e k))
          (F (polydiskAut (ζ • e k) z) - F (ζ • e k))) k =
        (F (polydiskAut (ζ • e k) z) - F (ζ • e k)) k -
          ∑ m ∈ Finset.univ.erase k,
            c m ζ * (F (polydiskAut (ζ • e k) z) - F (ζ • e k)) m :=
      normalized_stepE_ainv k hV hconv hFd hGd hFV hGP hleft hright hF0 hG0 hdF0 hdG0
        hζ (F (polydiskAut (ζ • e k) z) - F (ζ • e k))
    rw [hD, mul_zero] at hform
    have hsum_eq : ∑ m ∈ Finset.univ.erase k,
          c m ζ * (F (polydiskAut (ζ • e k) z) - F (ζ • e k)) m =
        ∑ m ∈ Finset.univ.erase k, c m ζ * F (polydiskAut (ζ • e k) z) m :=
      Finset.sum_congr rfl fun m hm ↦ by
        simp [hstepA (ζ • e k) ha m (by simp [e, Finset.ne_of_mem_erase hm])]
    rw [PiLp.sub_apply, hsum_eq] at hform; exact sub_eq_zero.mp hform.symm
  have hc_zero : ∀ j : ι, j ≠ k → ∀ ζ ∈ ball (0 : ℂ) 1, c j ζ = 0 := by
    intro j hjk
    have hpair_mem : ∀ ζ ∈ ball (0 : ℂ) 1, ∀ η ∈ ball (0 : ℂ) 1, ζ • e k + η • e j ∈ P :=
      fun ζ hζ η hη ↦ mem_piLpDomain_iff.mpr fun m ↦ by
        by_cases hmk : m = k
        · subst hmk; simpa [e, hjk] using hζ
        · by_cases hmj : m = j
          · subst hmj; simpa [e, hjk.symm] using hη
          · simp [e, hmk, hmj]
    have hAut_pair : ∀ ζ η : ℂ, polydiskAut (ζ • e k) (η • e j) = ζ • e k + η • e j := fun ζ η ↦ by
      ext m; rw [polydiskAut_apply]
      by_cases hmk : m = k
      · subst hmk; simp [e, hjk]
      · by_cases hmj : m = j
        · subst hmj; simp [e, hjk.symm]
        · simp [e, hmk, hmj]
    have hstar1 : ∀ ζ ∈ ball (0 : ℂ) 1, ∀ η ∈ ball (0 : ℂ) 1,
        F (ζ • e k + η • e j) k - p ζ = c j ζ * F (ζ • e k + η • e j) j := fun ζ hζ η hη ↦ by
      have hηP : η • e j ∈ P := by
        simpa only [zero_smul, zero_add] using hpair_mem 0 (mem_ball_self zero_lt_one) η hη
      have h1 := hM1_all ζ hζ (η • e j) hηP (by simp [e, hjk.symm])
      rw [hAut_pair] at h1; rw [h1, Finset.sum_eq_single j]
      · intro m hm hmj
        have hzm : (ζ • e k + η • e j) m = 0 := by simp [e, Finset.ne_of_mem_erase hm, hmj]
        rw [hstepA _ (hpair_mem ζ hζ η hη) m hzm, mul_zero]
      · intro h; exact (h (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)).elim
    have hstar2 : ∀ ζ ∈ ball (0 : ℂ) 1, ∀ η ∈ ball (0 : ℂ) 1,
        (fderiv ℂ F (ζ • e k + η • e j) (e k)) k - deriv p ζ =
          c j ζ * (fderiv ℂ F (ζ • e k + η • e j) (e k)) j := fun ζ hζ η hη ↦ by
      have hηP : η • e j ∈ P := by
        simpa only [zero_smul, zero_add] using hpair_mem 0 (mem_ball_self zero_lt_one) η hη
      have hD : (fderiv ℂ G (F (ζ • e k)) (fderiv ℂ F (ζ • e k + η • e j) (e k))) k = 1 := by
        simpa only [hAut_pair] using
          (normalized_stepD hV hconv hFd hGd hFV hGP hleft hright (haxis_mem hζ)).2
            k (η • e j) hηP (by simp [e, hjk.symm])
      have hform : deriv p ζ *
            (fderiv ℂ G (F (ζ • e k)) (fderiv ℂ F (ζ • e k + η • e j) (e k))) k =
          (fderiv ℂ F (ζ • e k + η • e j) (e k)) k -
            ∑ m ∈ Finset.univ.erase k, c m ζ * (fderiv ℂ F (ζ • e k + η • e j) (e k)) m :=
        normalized_stepE_ainv k hV hconv hFd hGd hFV hGP hleft hright hF0 hG0 hdF0 hdG0
          hζ (fderiv ℂ F (ζ • e k + η • e j) (e k))
      rw [hD, mul_one] at hform
      have hsum_j : ∑ m ∈ Finset.univ.erase k, c m ζ * (fderiv ℂ F (ζ • e k + η • e j) (e k)) m =
          c j ζ * (fderiv ℂ F (ζ • e k + η • e j) (e k)) j := by
        rw [Finset.sum_eq_single j]
        · intro m hm hmj
          have hmk : m ≠ k := Finset.ne_of_mem_erase hm
          rw [hdStepA _ (hpair_mem ζ hζ η hη) (e k) m
            (by simp [e, hmk, hmj]) (by simp [e, hmk]), mul_zero]
        · intro h; exact (h (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)).elim
      rw [hsum_j] at hform; linear_combination -hform
    have hc_diff : DifferentiableOn ℂ (c j) (ball (0 : ℂ) 1) := by
      have hfd_diff : DifferentiableOn ℂ (fderiv ℂ F) P :=
        ((hFd.contDiffOn_of_finiteDimensional hP (n := ⊤)).fderiv_of_isOpen hP (m := 1)
          (by simp)).differentiableOn one_ne_zero
      have heval := (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ ι) (e j)).differentiable
      exact (EuclideanSpace.proj (𝕜 := ℂ) k).differentiable.comp_differentiableOn
        (heval.comp_differentiableOn
          (hfd_diff.comp (differentiable_id.smul_const (e k)).differentiableOn haxis_mem))
    have hderiv_c : ∀ ζ ∈ ball (0 : ℂ) 1, deriv (c j) ζ = 0 := fun ζ hζ ↦ by
      have hex_η : ∃ η ∈ ball (0 : ℂ) 1, F (ζ • e k + η • e j) j ≠ 0 := by
        by_contra hall; push Not at hall
        have hq0 : HasDerivAt (fun η : ℂ ↦ F (ζ • e k + η • e j) j) 0 0 :=
          (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hall)
        have hlin : HasDerivAt (fun η : ℂ ↦ ζ • e k + η • e j) (e j) 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (e j)).const_add (ζ • e k)
        have hFat : HasFDerivAt F (fderiv ℂ F (ζ • e k)) (ζ • e k + (0 : ℂ) • e j) := by
          simpa only [zero_smul, add_zero] using
            (hFd.differentiableAt (hP.mem_nhds (haxis_mem hζ))).hasFDerivAt
        have hq1 : HasDerivAt (fun η : ℂ ↦ F (ζ • e k + η • e j) j) 1 0 :=
          (hstepC (ζ • e k) (haxis_mem hζ) j (by simp [e, hjk])) ▸
            ((EuclideanSpace.proj (𝕜 := ℂ) j).hasFDerivAt.comp_hasDerivAt 0
              (hFat.comp_hasDerivAt 0 hlin))
        exact zero_ne_one (hq0.unique hq1)
      obtain ⟨η, hη, hFη_ne⟩ := hex_η
      have hd_pair : ∀ m : ι, HasDerivAt (fun s : ℂ ↦ F (s • e k + η • e j) m)
          ((fderiv ℂ F (ζ • e k + η • e j) (e k)) m) ζ := fun m ↦
        (EuclideanSpace.proj (𝕜 := ℂ) m).hasFDerivAt.comp_hasDerivAt ζ
          ((hFd.differentiableAt (hP.mem_nhds (hpair_mem ζ hζ η hη))).hasFDerivAt.comp_hasDerivAt ζ
            (by simpa using ((hasDerivAt_id ζ).smul_const (e k)).add_const (η • e j)))
      have hdp_at : HasDerivAt p (deriv p ζ) ζ :=
        ((EuclideanSpace.proj (𝕜 := ℂ) k).hasFDerivAt.comp_hasDerivAt ζ
          ((hFd.differentiableAt (hP.mem_nhds (haxis_mem hζ))).hasFDerivAt.comp_hasDerivAt ζ
            (by simpa using (hasDerivAt_id ζ).smul_const (e k)))).differentiableAt.hasDerivAt
      have hdlhs := (hd_pair k).fun_sub hdp_at
      have hdrhs := ((hc_diff.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt).fun_mul
        (hd_pair j)
      have hev : (fun s : ℂ ↦ F (s • e k + η • e j) k - p s) =ᶠ[𝓝 ζ]
          fun s : ℂ ↦ c j s * F (s • e k + η • e j) j :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hζ) fun s hs ↦ hstar1 s hs η hη
      have huniq := (hdlhs.congr_of_eventuallyEq hev.symm).unique hdrhs
      exact (mul_eq_zero.mp (by linear_combination hstar2 ζ hζ η hη - huniq)).resolve_right hFη_ne
    intro ζ hζ
    rw [isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 1).isPreconnected hc_diff hderiv_c
      hζ (mem_ball_self zero_lt_one)]
    simp [c, hdF0, e, hjk.symm]
  have hζ : w k ∈ ball (0 : ℂ) 1 := mem_piLpDomain_iff.mp hw k
  let a : EuclideanSpace ℂ ι := w k • e k
  have ha : a ∈ P := haxis_mem hζ
  let z : EuclideanSpace ℂ ι := polydiskAut (-a) w
  have h1 := hM1_all (w k) hζ z (mapsTo_polydiskAut (neg_mem_unitPolydisk ha) hw)
    (by simp [z, polydiskAut_apply, a, e])
  rw [polydiskAut_apply_neg_apply ha hw,
    Finset.sum_eq_zero fun m hm ↦ by rw [hc_zero m (Finset.ne_of_mem_erase hm) (w k) hζ, zero_mul]]
    at h1
  exact sub_eq_zero.mp h1

/-- **Normalized Suffridge structure theorem (1970)**: every biholomorphic mapping `f` from the
open unit polydisk `piLpDomain fun _ : ι ↦ Metric.ball (0 : ℂ) 1` onto a convex open subset `V`
of `EuclideanSpace ℂ ι` satisfying `f 0 = 0` and `fderiv ℂ f 0 = id` splits coordinatewise into
normalized convex univalent functions `φ k : ℂ → ℂ` on the open unit disk. -/
theorem eq_coordwise_of_normalized_convex_biholomorphic_polydisk
    {ι : Type*} [Fintype ι] {f : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι}
    {V : Set (EuclideanSpace ℂ ι)}
    (hf : IsBiholomorphicOn f (piLpDomain fun _ : ι ↦ Metric.ball (0 : ℂ) 1) V)
    (hV : IsOpen V) (hconv : Convex ℝ V) (hf0 : f 0 = 0)
    (hdf0 : fderiv ℂ f 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι)) :
    ∃ φ : ι → ℂ → ℂ,
      (∀ k : ι, DifferentiableOn ℂ (φ k) (Metric.ball (0 : ℂ) 1) ∧
        Set.InjOn (φ k) (Metric.ball (0 : ℂ) 1) ∧
        Convex ℝ (φ k '' Metric.ball (0 : ℂ) 1) ∧
        φ k 0 = 0 ∧ deriv (φ k) 0 = 1) ∧
      ∀ z ∈ piLpDomain (fun _ : ι ↦ Metric.ball (0 : ℂ) 1),
        f z = WithLp.toLp 2 fun k ↦ φ k (z k) := by
  classical
  let P : Set (EuclideanSpace ℂ ι) := piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1
  obtain ⟨hFd, hbij, G, hGd, hleft, hright⟩ := isBiholomorphicOn_iff.mp hf
  have hFV : MapsTo f P V := hbij.mapsTo
  have h0V : (0 : EuclideanSpace ℂ ι) ∈ V := hf0 ▸ hFV zero_mem_unitPolydisk
  have hGP : MapsTo G V P := fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hw; simpa only [hleft hz] using hz
  have hG0 : G 0 = 0 := by nth_rw 1 [← hf0]; exact hleft zero_mem_unitPolydisk
  have hdG0 : fderiv ℂ G 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι) := by
    have hG_at : HasFDerivAt G (fderiv ℂ G 0) (f 0) := by
      rw [hf0]; exact (hGd.differentiableAt (hV.mem_nhds h0V)).hasFDerivAt
    have hev : (G ∘ f) =ᶠ[𝓝 (0 : EuclideanSpace ℂ ι)] id :=
      Filter.eventually_of_mem (isOpen_unitPolydisk.mem_nhds zero_mem_unitPolydisk) fun x hx ↦
        hleft hx
    have hcomp := ((hG_at.comp 0 (hFd.differentiableAt
      (isOpen_unitPolydisk.mem_nhds zero_mem_unitPolydisk)).hasFDerivAt).congr_of_eventuallyEq
      hev.symm).unique (hasFDerivAt_id 0)
    simpa only [hdf0, ContinuousLinearMap.comp_id] using hcomp
  let φ : ι → ℂ → ℂ := fun k ζ ↦ f (ζ • EuclideanSpace.single k (1 : ℂ)) k
  have hcoord : ∀ z ∈ P, ∀ k : ι, f z k = φ k (z k) := fun z hz k ↦
    normalized_stepE hV hconv hFd hGd hFV hGP hleft hright hf0 hG0 hdf0 hdG0 hz k
  have haxis : ∀ k : ι, MapsTo (fun ζ : ℂ ↦ ζ • EuclideanSpace.single k (1 : ℂ))
      (ball (0 : ℂ) 1) P := fun k ζ hζ ↦ mem_piLpDomain_iff.mpr fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; simpa using hζ
    · simp [hjk]
  refine ⟨φ, fun k ↦ ⟨?_, ?_, ?_, ?_, ?_⟩, fun z hz ↦ PiLp.ext fun k ↦ hcoord z hz k⟩
  · exact (EuclideanSpace.proj (𝕜 := ℂ) k).differentiable.comp_differentiableOn
      (hFd.comp (differentiable_id.smul_const _).differentiableOn (haxis k))
  · intro ζ₁ hζ₁ ζ₂ hζ₂ hφeq
    have hfeq : f (ζ₁ • EuclideanSpace.single k (1 : ℂ)) =
        f (ζ₂ • EuclideanSpace.single k (1 : ℂ)) := by
      ext j
      rw [hcoord _ (haxis k hζ₁) j, hcoord _ (haxis k hζ₂) j]
      by_cases hjk : j = k
      · subst hjk; simpa using hφeq
      · simp [hjk]
    simpa using congrArg (fun v : EuclideanSpace ℂ ι ↦ v k)
      (hbij.injOn (haxis k hζ₁) (haxis k hζ₂) hfeq)
  · rintro _ ⟨ζ₁, hζ₁, rfl⟩ _ ⟨ζ₂, hζ₂, rfl⟩ a b ha hb hab
    have hwV := hconv (hFV (haxis k hζ₁)) (hFV (haxis k hζ₂)) ha hb hab
    let z := G (a • f (ζ₁ • EuclideanSpace.single k (1 : ℂ)) +
      b • f (ζ₂ • EuclideanSpace.single k (1 : ℂ)))
    refine ⟨z k, mem_piLpDomain_iff.mp (hGP hwV) k, ?_⟩
    rw [← hcoord z (hGP hwV) k, hright hwV]; simp [φ]
  · simp [φ, hf0]
  · let ek : EuclideanSpace ℂ ι := EuclideanSpace.single k (1 : ℂ)
    have hFat : HasFDerivAt f (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι)) ((0 : ℂ) • ek) := by
      have h0d := (hFd.differentiableAt (isOpen_unitPolydisk.mem_nhds zero_mem_unitPolydisk))
        |>.hasFDerivAt
      simpa only [zero_smul] using (hdf0 ▸ h0d)
    have hlin : HasDerivAt (fun ζ : ℂ ↦ ζ • ek) ek 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const ek
    have h := (EuclideanSpace.proj (𝕜 := ℂ) k).hasFDerivAt.comp_hasDerivAt 0
      (hFat.comp_hasDerivAt 0 hlin)
    have hval : (EuclideanSpace.proj (𝕜 := ℂ) k)
        (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι) ek) = 1 := by simp [ek]
    rw [hval] at h; exact h.deriv

end NormalizedSuffridge

/-! ### Full Suffridge structure theorem and quadratic shear obstruction -/

section UnnormalizedSuffridge

/-- **Suffridge's structure theorem for convex biholomorphic polydisk mappings (1970)**:
every biholomorphic map `f` from the open unit polydisk
`piLpDomain fun _ : ι ↦ Metric.ball (0 : ℂ) 1` onto a real-convex open domain `V` in
`EuclideanSpace ℂ ι` decomposes as `f z = M (WithLp.toLp 2 fun i ↦ φ i (z i))`, where
`M : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι` is a continuous `ℂ`-linear equivalence and each
`φ i : ℂ → ℂ` is a convex univalent holomorphic function on `Metric.ball (0 : ℂ) 1`. -/
theorem exists_linearEquiv_coordwise_convex_of_biholomorphic_polydisk
    {ι : Type*} [Fintype ι] {f : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι}
    {V : Set (EuclideanSpace ℂ ι)}
    (hf : IsBiholomorphicOn f (piLpDomain fun _ : ι ↦ Metric.ball (0 : ℂ) 1) V)
    (hV : IsOpen V) (hconv : Convex ℝ V) :
    ∃ (M : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι) (φ : ι → ℂ → ℂ),
      (∀ i : ι, DifferentiableOn ℂ (φ i) (Metric.ball (0 : ℂ) 1) ∧
        Set.InjOn (φ i) (Metric.ball (0 : ℂ) 1) ∧
        Convex ℝ (φ i '' Metric.ball (0 : ℂ) 1)) ∧
      ∀ z ∈ piLpDomain (fun _ : ι ↦ Metric.ball (0 : ℂ) 1),
        f z = M (WithLp.toLp 2 fun i ↦ φ i (z i)) := by
  let P : Set (EuclideanSpace ℂ ι) := piLpDomain fun _ : ι ↦ ball (0 : ℂ) 1
  obtain ⟨hFd, hbij, G, hGd, hleft, hright⟩ := isBiholomorphicOn_iff.mp hf
  have hGP : MapsTo G V P := fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hw; simpa only [hleft hz] using hz
  let M : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι :=
    fderivEquivOfOpen isOpen_unitPolydisk hV hbij.mapsTo hGP hleft hright hFd hGd
      zero_mem_unitPolydisk
  let T : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι := fun w ↦ M.symm (w - f 0)
  let Tinv : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι := fun u ↦ M u + f 0
  let V' : Set (EuclideanSpace ℂ ι) := T '' V
  have hV'_open : IsOpen V' :=
    ((Homeomorph.subRight (f 0)).trans M.symm.toHomeomorph).isOpenMap V hV
  have hV'_conv : Convex ℝ V' := by
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ a b ha hb hab
    refine ⟨a • w₁ + b • w₂, hconv hw₁ hw₂ ha hb hab, ?_⟩
    have hsub : a • w₁ + b • w₂ - f 0 = a • (w₁ - f 0) + b • (w₂ - f 0) := by
      nth_rw 1 [← one_smul ℝ (f 0)]; rw [← hab, add_smul, smul_sub, smul_sub, add_sub_add_comm]
    dsimp [T]
    rw [hsub, ← Complex.coe_smul, ← Complex.coe_smul, map_add, map_smul, map_smul,
      Complex.coe_smul, Complex.coe_smul]
  have hT_bih : IsBiholomorphicOn T V V' :=
    IsBiholomorphicOn.of_inv
      (M.symm.differentiable.comp (differentiable_id.sub_const (f 0))).differentiableOn
      (M.differentiable.add_const (f 0)).differentiableOn (mapsTo_image T V)
      (by rintro _ ⟨w, hw, rfl⟩; simpa only [Tinv, T, ContinuousLinearEquiv.apply_symm_apply,
        sub_add_cancel] using hw)
      (fun w _ ↦ by simp [T]) (by rintro _ ⟨w, _, rfl⟩; simp [T])
  let F : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι := T ∘ f
  have hdF0 : fderiv ℂ F 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ ι) := by
    have h1 : HasFDerivAt F ((M.symm : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι).comp
        (fderiv ℂ f 0)) 0 :=
      M.symm.hasFDerivAt.comp 0
        ((hFd.differentiableAt (isOpen_unitPolydisk.mem_nhds zero_mem_unitPolydisk)).hasFDerivAt
          |>.sub_const (f 0))
    rw [h1.fderiv]
    exact ContinuousLinearMap.ext fun v ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      rw [← fderivEquivOfOpen_apply isOpen_unitPolydisk hV hbij.mapsTo hGP hleft hright hFd hGd
        zero_mem_unitPolydisk]
      exact M.symm_apply_apply v
  obtain ⟨φ, hφ_props, hφ_eq⟩ := eq_coordwise_of_normalized_convex_biholomorphic_polydisk
    (hT_bih.comp hf) hV'_open hV'_conv (by simp [T]) hdF0
  let c : EuclideanSpace ℂ ι := M.symm (f 0)
  let ψ : ι → ℂ → ℂ := fun i ζ ↦ φ i ζ + c i
  refine ⟨M, ψ, fun i ↦ ⟨(hφ_props i).1.fun_add (differentiableOn_const (c i)),
    fun ζ₁ hζ₁ ζ₂ hζ₂ heq ↦ (hφ_props i).2.1 hζ₁ hζ₂ (add_right_cancel heq), ?_⟩, fun z hz ↦ ?_⟩
  · rintro _ ⟨ζ₁, hζ₁, rfl⟩ _ ⟨ζ₂, hζ₂, rfl⟩ a b ha hb hab
    obtain ⟨ζ, hζ, hζeq⟩ := (hφ_props i).2.2.1 ⟨ζ₁, hζ₁, rfl⟩ ⟨ζ₂, hζ₂, rfl⟩ ha hb hab
    refine ⟨ζ, hζ, ?_⟩
    simp only [ψ, hζeq]
    have h1 : a • (φ i ζ₁ + c i) + b • (φ i ζ₂ + c i) =
        (a • φ i ζ₁ + b • φ i ζ₂) + (a + b) • c i := by rw [smul_add, smul_add, add_smul]; abel
    rw [h1, hab, one_smul]
  · have hsum : WithLp.toLp 2 (fun i ↦ ψ i (z i)) = F z + c := by
      ext i
      simpa only [ψ, PiLp.add_apply] using
        congrArg (· + c i) (congrArg (fun v : EuclideanSpace ℂ ι ↦ v i) (hφ_eq z hz)).symm
    rw [hsum, map_add]; simp [F, T, c]

/-- **Suffridge's structure theorem for locally biholomorphic injective convex polydisk maps**:
an injective holomorphic map `f` on the open unit polydisk with invertible complex Fréchet
derivative everywhere and real-convex image splits, up to a continuous `ℂ`-linear equivalence,
into coordinatewise convex univalent functions on the open unit disk. -/
theorem exists_linearEquiv_coordwise_convex_of_convex_polydisk
    {ι : Type*} [Finite ι] {f : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι}
    (hf : DifferentiableOn ℂ f (piLpDomain fun _ : ι ↦ Metric.ball (0 : ℂ) 1))
    (hinj : Set.InjOn f (piLpDomain fun _ : ι ↦ Metric.ball (0 : ℂ) 1))
    (hloc : ∀ z ∈ piLpDomain (fun _ : ι ↦ Metric.ball (0 : ℂ) 1), IsUnit (fderiv ℂ f z))
    (hconv : Convex ℝ (f '' piLpDomain fun _ : ι ↦ Metric.ball (0 : ℂ) 1)) :
    ∃ (M : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι) (φ : ι → ℂ → ℂ),
      (∀ i : ι, DifferentiableOn ℂ (φ i) (Metric.ball (0 : ℂ) 1) ∧
        Set.InjOn (φ i) (Metric.ball (0 : ℂ) 1) ∧
        Convex ℝ (φ i '' Metric.ball (0 : ℂ) 1)) ∧
      ∀ z ∈ piLpDomain (fun _ : ι ↦ Metric.ball (0 : ℂ) 1),
        f z = M (WithLp.toLp 2 fun i ↦ φ i (z i)) := by
  cases nonempty_fintype ι
  exact exists_linearEquiv_coordwise_convex_of_biholomorphic_polydisk
    (isBiholomorphicOn_of_differentiableOn_injOn_isUnit_fderiv isOpen_unitPolydisk hf hinj hloc)
    (isOpen_image_of_differentiableOn_isUnit_fderiv isOpen_unitPolydisk hf hloc) hconv

/-- **Sharpness witness (quadratic shear obstruction)**: the normalized holomorphic shear
`(z₀, z₁) ↦ (z₀ + z₁², z₁)` is biholomorphic on the open unit bidisk with `f 0 = 0` and
`fderiv ℂ f 0 = id`, yet its image is not real-convex. -/
theorem not_convex_image_quadraticShear_polydisk :
    let f : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 ![z 0 + z 1 ^ 2, z 1]
    IsBiholomorphicOn f (piLpDomain fun _ : Fin 2 ↦ Metric.ball (0 : ℂ) 1)
      (f '' piLpDomain fun _ : Fin 2 ↦ Metric.ball (0 : ℂ) 1) ∧
    f 0 = 0 ∧
    fderiv ℂ f 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) ∧
    ¬ Convex ℝ (f '' piLpDomain fun _ : Fin 2 ↦ Metric.ball (0 : ℂ) 1) := by
  intro f
  let P : Set (EuclideanSpace ℂ (Fin 2)) := piLpDomain fun _ : Fin 2 ↦ ball (0 : ℂ) 1
  let g : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
    fun w ↦ WithLp.toLp 2 ![w 0 - w 1 ^ 2, w 1]
  let q : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
    fun z ↦ (z 1 ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  have hfq : f = fun z ↦ id z + q z := funext fun z ↦ by ext i; fin_cases i <;> simp [f, q]
  have hgq : g = fun z ↦ id z - q z := funext fun z ↦ by ext i; fin_cases i <;> simp [g, q]
  have hq_diff : Differentiable ℂ q :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).differentiable.pow 2).smul_const _
  have hf_diff : Differentiable ℂ f := hfq ▸ differentiable_id.fun_add hq_diff
  have hg_diff : Differentiable ℂ g := hgq ▸ differentiable_id.fun_sub hq_diff
  have hgf : ∀ z, g (f z) = z := fun z ↦ by ext i; fin_cases i <;> simp [f, g]
  have hfg : ∀ w, f (g w) = w := fun w ↦ by ext i; fin_cases i <;> simp [f, g]
  have hbih : IsBiholomorphicOn f P (f '' P) :=
    IsBiholomorphicOn.of_inv hf_diff.differentiableOn hg_diff.differentiableOn
      (mapsTo_image f P) (by rintro _ ⟨z, hz, rfl⟩; simpa only [hgf] using hz)
      (fun z _ ↦ hgf z) (by rintro _ ⟨z, _, rfl⟩; exact hfg (f z))
  have hf0 : f 0 = 0 := by ext i; fin_cases i <;> simp [f]
  have hdf0 : fderiv ℂ f 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
    have hq_fd : HasFDerivAt q (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) 0 := by
      have hp0 := ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).hasFDerivAt (x := 0)).pow 2
      have hzero : ((2 : ℕ) • (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2) 0) ^ (2 - 1)) •
          EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2) = 0 := by ext v; simp
      rw [hzero] at hp0
      have hsm := hp0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      have hsm0 : (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) = 0 := by ext v; simp
      rwa [hsm0] at hsm
    have hfd := (hasFDerivAt_id (0 : EuclideanSpace ℂ (Fin 2))).fun_add hq_fd
    rw [add_zero, ← hfq] at hfd; exact hfd.fderiv
  refine ⟨hbih, hf0, hdf0, fun hconv ↦ ?_⟩
  have himg_eq : f '' P = g ⁻¹' P := Set.ext fun w ↦
    ⟨by rintro ⟨z, hz, rfl⟩; simpa only [mem_preimage, hgf] using hz, fun hw ↦ ⟨g w, hw, hfg w⟩⟩
  have himg_open : IsOpen (f '' P) := himg_eq ▸ isOpen_unitPolydisk.preimage hg_diff.continuous
  obtain ⟨φ, hφ_props, hφ_eq⟩ :=
    eq_coordwise_of_normalized_convex_biholomorphic_polydisk hbih himg_open hconv hf0 hdf0
  let z₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, (1 / 2 : ℂ)]
  have hz₁ : z₁ ∈ P := mem_piLpDomain_iff.mpr fun i ↦ by fin_cases i <;> simp [z₁]; norm_num
  have h0_val := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) (hφ_eq z₁ hz₁)
  simp only [f, z₁, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add,
    (hφ_props 0).2.2.2.1] at h0_val
  norm_num at h0_val

end UnnormalizedSuffridge

end Complex
