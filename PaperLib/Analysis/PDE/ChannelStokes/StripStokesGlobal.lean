module

public import PaperLib.Analysis.PDE.ChannelStokes.StreamStokes
public import PaperLib.Analysis.PDE.ChannelStokes.StripOrthogonality
public import PaperLib.Analysis.PDE.ChannelStokes.StripPoincare
public import PaperLib.Analysis.PDE.ChannelStokes.FourierStripTrace
public import PaperLib.Analysis.PDE.ChannelStokes.StripPressure
public import PaperLib.Analysis.PDE.ChannelStokes.StripSobolev

import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Global Channel Stokes Operator and Solvability

This module establishes the global solvability, uniqueness, and a priori $H^2 \times \dot{H}^1$
regularity estimate for the stationary Stokes system
$$
  -\Delta v + \nabla q = F, \qquad \mathrm{div}\, v = 0, \qquad v|_{y = \pm 1} = 0
$$
on the infinite two-dimensional channel strip $S = \mathbb{R} \times (-1, 1)$.

## Main declarations

* `TauCeti.PDE.ChannelStokes.stripLaplacianL`: continuous scalar weak Laplacian
  $\Delta = \partial_{xx} + \partial_{yy} : W^{2,2}(S) \to L^2(S)$.
* `TauCeti.PDE.ChannelStokes.stripStokesGlobalL`: continuous global channel Stokes operator
  $(v, q) \mapsto -\Delta v + \nabla q$ from `StripH2Solenoidal × StripDotH1Quotient` to
  `Fin 2 → Wkp volume channelStrip 2 0`.
* `TauCeti.PDE.ChannelStokes.inner_neg_stripLaplacianL_eq`: integration by parts identity
  $\langle -\Delta u, w \rangle = \langle \partial_x u, \partial_x w \rangle +
  \langle \partial_y u, \partial_y w \rangle$ for $u \in W^{2,2}(S)$ and $w \in W_0^{1,2}(S)$.
* `TauCeti.PDE.ChannelStokes.weak_stokesGlobal_eq`: weak variational formulation of
  `stripStokesGlobalL (v, q)` against any `w : StripH1Solenoidal`.
* `TauCeti.PDE.ChannelStokes.existsUnique_stripStokesGlobal` and
  `TauCeti.PDE.ChannelStokes.bijective_stripStokesGlobalL`: global existence and uniqueness of
  strong solutions `(v, q) ∈ StripH2Solenoidal × StripDotH1Quotient` for any `F ∈ L²(S; ℝ²)`.
* `TauCeti.PDE.ChannelStokes.exists_stripStokesGlobal_apriori`: universal global a priori estimate
  `‖v‖ + ‖q‖ ≤ C * ‖stripStokesGlobalL (v, q)‖`.
-/

@[expose] public section

noncomputable section

open _root_.MeasureTheory _root_.Topology _root_.TopologicalSpace _root_.Filter _root_.Set
  _root_.Function
open scoped _root_.ContDiff _root_.Distributions _root_.InnerProductSpace

namespace TauCeti.PDE.ChannelStokes

open PaperLib.Analysis.PDE.ChannelStokes

/-! ### Section 1: Global Laplacian and Stokes Operator Definitions -/

section GlobalStokesDefinitions

/-- Continuous scalar weak Laplacian `Δ = ∂_{xx} + ∂_{yy} : W^{2,2}(S) →L[ℝ] L²(S)`. -/
def stripLaplacianL :
    Wkp volume channelStrip 2 2 →L[ℝ] Wkp volume channelStrip 2 0 :=
  (partXL 0).comp (partXL 1) + (partYL 0).comp (partYL 1)

/-- Definitional unfolding of `stripLaplacianL`. -/
theorem stripLaplacianL_def :
    stripLaplacianL = (partXL 0).comp (partXL 1) + (partYL 0).comp (partYL 1) := by
  rfl

/-- Evaluation formula for `stripLaplacianL`. -/
theorem stripLaplacianL_apply (u : Wkp volume channelStrip 2 2) :
    stripLaplacianL u = partXL 0 (partXL 1 u) + partYL 0 (partYL 1 u) := by
  rfl

/-- Continuous global channel Stokes operator `(v, q) ↦ -Δ v + ∇ q` from
`StripH2Solenoidal × StripDotH1Quotient` to `Fin 2 → Wkp volume channelStrip 2 0`. -/
def stripStokesGlobalL :
    StripH2Solenoidal × StripDotH1Quotient →L[ℝ] (Fin 2 → Wkp volume channelStrip 2 0) :=
  ContinuousLinearMap.pi fun j ↦
    -(stripLaplacianL.comp ((ContinuousLinearMap.proj j).comp
      (stripH2SolenoidalSubmodule.toSubmodule.subtypeL.comp
        (ContinuousLinearMap.fst ℝ StripH2Solenoidal StripDotH1Quotient)))) +
    (DotH1Quotient.gradCoordL j).comp
      (ContinuousLinearMap.snd ℝ StripH2Solenoidal StripDotH1Quotient)

/-- Definitional coordinate unfolding of `stripStokesGlobalL`. -/
theorem stripStokesGlobalL_def (vq : StripH2Solenoidal × StripDotH1Quotient) (j : Fin 2) :
    stripStokesGlobalL vq j = -stripLaplacianL (vq.1.1 j) + DotH1Quotient.gradCoordL j vq.2 := by
  rfl

/-- Coordinate evaluation of `stripStokesGlobalL`. -/
@[simp] theorem stripStokesGlobalL_apply (v : StripH2Solenoidal) (q : StripDotH1Quotient)
    (j : Fin 2) :
    stripStokesGlobalL (v, q) j = -stripLaplacianL (v.1 j) + DotH1Quotient.gradCoordL j q := by
  rfl

end GlobalStokesDefinitions

/-! ### Section 2: Integration by Parts, Weak Formulation, and Uniqueness -/

section WeakFormulationAndUniqueness

/-- Integration by parts for a directional derivative `wkpLineDerivL ξ 0` on any open planar domain
against a test function in `wkp0Submodule volume Ω 2 1`. -/
theorem inner_wkpLineDerivL_eq_neg {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (ξ : EuclideanSpace ℝ (Fin 2)) (u w : Wkp volume Ω 2 1)
    (hw0 : w ∈ wkp0Submodule volume Ω 2 1) :
    ⟪wkpLineDerivL ξ 0 u, Wkp.value 1 w⟫_ℝ =
      -⟪Wkp.value 1 u, wkpLineDerivL ξ 0 w⟫_ℝ := by
  have hcL : Continuous fun z : Wkp volume Ω 2 1 ↦
      ⟪wkpLineDerivL ξ 0 u, Wkp.valueL 1 z⟫_ℝ :=
    (innerSL ℝ (wkpLineDerivL ξ 0 u)).continuous.comp (Wkp.valueL 1).continuous
  have hcR : Continuous fun z : Wkp volume Ω 2 1 ↦
      -⟪Wkp.value 1 u, wkpLineDerivL ξ 0 z⟫_ℝ :=
    ((innerSL ℝ (Wkp.value 1 u)).continuous.comp (wkpLineDerivL ξ 0).continuous).neg
  have hmain :
      ⟪wkpLineDerivL ξ 0 u, Wkp.valueL 1 w⟫_ℝ =
        -⟪Wkp.value 1 u, wkpLineDerivL ξ 0 w⟫_ℝ := by
    refine wkp0Submodule_subset_of_isClosed 1 (isClosed_eq hcL hcR) (fun ψ ↦ ?_) hw0
    rw [mem_ofPred_eq, Wkp.valueL_apply]
    simp only [L2.inner_def, RCLike.inner_apply, conj_trivial]
    have hwl := hasWeakLineDerivOn_wkpLineDerivL ξ 0 u
    rw [Wkp.value_zero] at hwl
    have hψ := hwl.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hψ_eq1 : ∫ p in (Ω : Set _), lineDeriv ℝ (ψ : _ → ℝ) p ξ • Wkp.value 1 u p =
        ∫ p, lineDeriv ℝ (ψ : _ → ℝ) p ξ • Wkp.value 1 u p :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
        let ψ' : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ ξ ψ
        have h0 : ψ' p = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hp (ψ'.tsupport_subset h)
        have h1 : lineDeriv ℝ (ψ : _ → ℝ) p ξ = 0 := by
          simpa only [ψ', TestFunction.coe_lineDerivCLM] using h0
        rw [h1, zero_smul]
    have hψ_eq2 : ∫ p in (Ω : Set _), (ψ : _ → ℝ) p • wkpLineDerivL ξ 0 u p =
        ∫ p, (ψ : _ → ℝ) p • wkpLineDerivL ξ 0 u p :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
        have h0 : (ψ : _ → ℝ) p = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hp (ψ.tsupport_subset h)
        rw [h0, zero_smul]
    have hv_ae : (Wkp.value 1 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ) : _ → ℝ)
        =ᵐ[volume.restrict (Ω : Set _)] (ψ : _ → ℝ) := by
      rw [Wkp.value_ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ]
      exact testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 ψ
    have hd_ae :
        (wkpLineDerivL ξ 0 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ) : _ → ℝ)
          =ᵐ[volume.restrict (Ω : Set _)] fun p ↦ lineDeriv ℝ (ψ : _ → ℝ) p ξ := by
      rw [wkpLineDerivL_ofTestFunctionₗ]
      have h0 := testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2
        (TestFunction.lineDerivCLM ℝ ξ ψ)
      rw [← Wkp.value_ofTestFunctionₗ (mu := volume) (p := 2) 0, Wkp.value_zero] at h0
      filter_upwards [h0] with p hp
      simpa only [TestFunction.coe_lineDerivCLM] using hp
    have hL : ∫ p in (Ω : Set _),
        Wkp.value 1 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ) p *
          wkpLineDerivL ξ 0 u p =
        ∫ p, (ψ : _ → ℝ) p • wkpLineDerivL ξ 0 u p := by
      rw [← hψ_eq2]
      exact integral_congr_ae (hv_ae.mono fun p hp ↦ by dsimp only; rw [hp, smul_eq_mul])
    have hR : ∫ p in (Ω : Set _),
        wkpLineDerivL ξ 0 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ) p *
          Wkp.value 1 u p =
        ∫ p, lineDeriv ℝ (ψ : _ → ℝ) p ξ • Wkp.value 1 u p := by
      rw [← hψ_eq1]
      exact integral_congr_ae (hd_ae.mono fun p hp ↦ by dsimp only; rw [hp, smul_eq_mul])
    rw [hL, hR, hψ, neg_neg]
  rw [Wkp.valueL_apply] at hmain
  exact hmain

/-- Green's first identity for `-stripLaplacianL u` against `w ∈ W₀^{1,2}(S)`:
`⟪-Δ u, w⟫ = ⟪∂_x u, ∂_x w⟫ + ⟪∂_y u, ∂_y w⟫`. -/
theorem inner_neg_stripLaplacianL_eq (u : Wkp volume channelStrip 2 2)
    (w : Wkp volume channelStrip 2 1) (hw0 : w ∈ wkp0Submodule volume channelStrip 2 1) :
    ⟪-stripLaplacianL u, Wkp.value 1 w⟫_ℝ =
      ⟪partXL 0 (Wkp.lowerOrder 1 u), partXL 0 w⟫_ℝ +
        ⟪partYL 0 (Wkp.lowerOrder 1 u), partYL 0 w⟫_ℝ := by
  rw [stripLaplacianL_apply, neg_add, inner_add_left, inner_neg_left, inner_neg_left]
  have hx := inner_wkpLineDerivL_eq_neg eX (partXL 1 u) w hw0
  have hy := inner_wkpLineDerivL_eq_neg eY (partYL 1 u) w hw0
  rw [partXL_def 0, partYL_def 0, hx, hy, neg_neg, neg_neg]
  have hpx : Wkp.value 1 (partXL 1 u) = partXL 0 (Wkp.lowerOrder 1 u) := by
    rw [Wkp.value_succ 0, partXL_def, lowerOrder_wkpLineDerivL, Wkp.value_zero, partXL_def]
  have hpy : Wkp.value 1 (partYL 1 u) = partYL 0 (Wkp.lowerOrder 1 u) := by
    rw [Wkp.value_succ 0, partYL_def, lowerOrder_wkpLineDerivL, Wkp.value_zero, partYL_def]
  rw [hpx, hpy, partXL_def 0, partYL_def 0]

/-- Weak Stokes variational identity: for any `(v, q) ∈ StripH2Solenoidal × StripDotH1Quotient`
and every `w ∈ StripH1Solenoidal`, the `L²` pairing against `stripStokesGlobalL (v, q)` equals the
Dirichlet inner product `∑ i, (⟪∂_x v_i, ∂_x w_i⟫ + ⟪∂_y v_i, ∂_y w_i⟫)`. -/
theorem weak_stokesGlobal_eq (v : StripH2Solenoidal) (q : StripDotH1Quotient)
    (w : StripH1Solenoidal) :
    (⟪partXL 0 (Wkp.lowerOrder 1 (v.1 0)), partXL 0 (w.1 0)⟫_ℝ +
      ⟪partYL 0 (Wkp.lowerOrder 1 (v.1 0)), partYL 0 (w.1 0)⟫_ℝ) +
    (⟪partXL 0 (Wkp.lowerOrder 1 (v.1 1)), partXL 0 (w.1 1)⟫_ℝ +
      ⟪partYL 0 (Wkp.lowerOrder 1 (v.1 1)), partYL 0 (w.1 1)⟫_ℝ) =
    ⟪stripStokesGlobalL (v, q) 0, Wkp.value 1 (w.1 0)⟫_ℝ +
      ⟪stripStokesGlobalL (v, q) 1, Wkp.value 1 (w.1 1)⟫_ℝ := by
  have hw0 := (mem_stripH1Solenoidal_iff.1 w.2).1
  have h0 := inner_neg_stripLaplacianL_eq (v.1 0) (w.1 0) (hw0 0)
  have h1 := inner_neg_stripLaplacianL_eq (v.1 1) (w.1 1) (hw0 1)
  have horth := sum_inner_gradCoordL_solenoidal q w
  rw [Fin.sum_univ_two] at horth
  simp only [stripStokesGlobalL_apply, inner_add_left]
  linarith

/-- Any `v ∈ StripH2Solenoidal` with zero Dirichlet energy vanishes identically. -/
theorem eq_zero_of_dirichlet_energy_zero (v : StripH2Solenoidal)
    (hE : (‖partXL 0 (Wkp.lowerOrder 1 (v.1 0))‖ ^ 2 +
        ‖partYL 0 (Wkp.lowerOrder 1 (v.1 0))‖ ^ 2) +
      (‖partXL 0 (Wkp.lowerOrder 1 (v.1 1))‖ ^ 2 +
        ‖partYL 0 (Wkp.lowerOrder 1 (v.1 1))‖ ^ 2) = 0) : v = 0 := by
  have hv0_mem := (mem_stripH2Solenoidal_iff.1 v.2).1
  have hpy0 : ‖partYL 0 (Wkp.lowerOrder 1 (v.1 0))‖ ^ 2 = 0 := by
    have a := sq_nonneg ‖partXL 0 (Wkp.lowerOrder 1 (v.1 0))‖
    have b := sq_nonneg ‖partYL 0 (Wkp.lowerOrder 1 (v.1 0))‖
    have c := sq_nonneg ‖partXL 0 (Wkp.lowerOrder 1 (v.1 1))‖
    have d := sq_nonneg ‖partYL 0 (Wkp.lowerOrder 1 (v.1 1))‖
    linarith
  have hpy1 : ‖partYL 0 (Wkp.lowerOrder 1 (v.1 1))‖ ^ 2 = 0 := by
    have a := sq_nonneg ‖partXL 0 (Wkp.lowerOrder 1 (v.1 0))‖
    have b := sq_nonneg ‖partYL 0 (Wkp.lowerOrder 1 (v.1 0))‖
    have c := sq_nonneg ‖partXL 0 (Wkp.lowerOrder 1 (v.1 1))‖
    have d := sq_nonneg ‖partYL 0 (Wkp.lowerOrder 1 (v.1 1))‖
    linarith
  have hcoord (i : Fin 2) : v.1 i = 0 := by
    have hpyi : ‖partYL 0 (Wkp.lowerOrder 1 (v.1 i))‖ ^ 2 = 0 := by
      fin_cases i
      · exact hpy0
      · exact hpy1
    have hp := strip_poincare_norm_sq (Wkp.lowerOrder 1 (v.1 i)) (hv0_mem i)
    rw [hpyi] at hp
    have hval : Wkp.value 2 (v.1 i) = 0 := by
      rw [Wkp.value_succ 1]
      exact norm_eq_zero.1 (by
        have hnn := norm_nonneg (Wkp.value 1 (Wkp.lowerOrder 1 (v.1 i)))
        nlinarith)
    exact Wkp.ext 2 (by rw [hval, ← Wkp.valueL_apply 2, map_zero])
  apply Subtype.ext
  funext i
  exact hcoord i

/-- Uniqueness for the global channel Stokes operator: `stripStokesGlobalL` is injective. -/
theorem injective_stripStokesGlobalL : Function.Injective stripStokesGlobalL := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨v, q⟩ h0
  have hv_weak := weak_stokesGlobal_eq v q (stripH2ToH1Solenoidal v)
  rw [h0, Pi.zero_apply, Pi.zero_apply, inner_zero_left, inner_zero_left, add_zero] at hv_weak
  simp only [coe_stripH2ToH1Solenoidal, real_inner_self_eq_norm_sq] at hv_weak
  have hv_zero : v = 0 := eq_zero_of_dirichlet_energy_zero v hv_weak
  have hq_zero : q = 0 := by
    have hgrad0 (j : Fin 2) : DotH1Quotient.gradCoordL j q = 0 := by
      have hj := congr_fun h0 j
      rw [stripStokesGlobalL_apply, hv_zero] at hj
      simpa only [Submodule.coe_zero, Pi.zero_apply, map_zero, neg_zero, zero_add] using hj
    have hsq := DotH1Quotient.norm_sq_eq_sum_gradCoordL q
    rw [hgrad0 0, hgrad0 1, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg q])
  exact Prod.ext hv_zero hq_zero

end WeakFormulationAndUniqueness

/-! ### Section 3: Solenoidal Curl Test Fields, Global Existence, and A Priori Estimate -/

section GlobalExistenceAndEstimate

/-- Given a compactly supported test function `φ ∈ 𝓓(S, ℝ)`, the curl vector field
`∇⊥ φ = (∂_y φ, -∂_x φ)` belongs to `StripH1Solenoidal`. -/
def curlTestStripH1Solenoidal (φ : 𝓓(channelStrip, ℝ)) : StripH1Solenoidal :=
  ⟨fun i ↦ match i with
    | ⟨0, _⟩ =>
      Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1
        (TestFunction.lineDerivCLM ℝ eY φ : 𝓓(channelStrip, ℝ))
    | ⟨1, _⟩ =>
      -Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1
        (TestFunction.lineDerivCLM ℝ eX φ : 𝓓(channelStrip, ℝ)),
   by
     let φy : 𝓓(channelStrip, ℝ) := TestFunction.lineDerivCLM ℝ eY φ
     let φx : 𝓓(channelStrip, ℝ) := TestFunction.lineDerivCLM ℝ eX φ
     refine mem_stripH1Solenoidal_iff.2 ⟨fun i ↦ ?_, ?_⟩
     · fin_cases i
       · exact Wkp.ofTestFunctionₗ_mem_wkp0Submodule 1 φy
       · exact Submodule.neg_mem _ (Wkp.ofTestFunctionₗ_mem_wkp0Submodule 1 φx)
     · rw [weakDivL_def, partXL_def, partYL_def]
       change wkpLineDerivL eX 0 (Wkp.ofTestFunctionₗ 1 φy) +
           wkpLineDerivL eY 0 (-Wkp.ofTestFunctionₗ 1 φx) = 0
       rw [map_neg, wkpLineDerivL_ofTestFunctionₗ, wkpLineDerivL_ofTestFunctionₗ]
       have hcomm : (TestFunction.lineDerivCLM ℝ eX φy : 𝓓(channelStrip, ℝ)) =
           TestFunction.lineDerivCLM ℝ eY φx := by
         ext p
         dsimp only [φy, φx]
         rw [← TestFunction.lineDerivOp_eq_lineDerivCLM,
           ← TestFunction.lineDerivOp_eq_lineDerivCLM,
           ← TestFunction.lineDerivOp_eq_lineDerivCLM,
           ← TestFunction.lineDerivOp_eq_lineDerivCLM,
           TestFunction.lineDerivOp_comm]
       rw [hcomm, add_neg_cancel]⟩

/-- First coordinate of `curlTestStripH1Solenoidal φ`. -/
@[simp] theorem curlTestStripH1Solenoidal_zero (φ : 𝓓(channelStrip, ℝ)) :
    (curlTestStripH1Solenoidal φ).1 0 =
      Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1
        (TestFunction.lineDerivCLM ℝ eY φ : 𝓓(channelStrip, ℝ)) := by
  rfl

/-- Second coordinate of `curlTestStripH1Solenoidal φ`. -/
@[simp] theorem curlTestStripH1Solenoidal_one (φ : 𝓓(channelStrip, ℝ)) :
    (curlTestStripH1Solenoidal φ).1 1 =
      -Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1
        (TestFunction.lineDerivCLM ℝ eX φ : 𝓓(channelStrip, ℝ)) := by
  rfl

/-- **Global existence and uniqueness for the channel Stokes system**: for every forcing
`F : Fin 2 → Wkp volume channelStrip 2 0`, there exists a unique strong solution
`(v, q) : StripH2Solenoidal × StripDotH1Quotient` with `stripStokesGlobalL (v, q) = F`. -/
theorem existsUnique_stripStokesGlobal (F : Fin 2 → Wkp volume channelStrip 2 0) :
    ∃! sol : StripH2Solenoidal × StripDotH1Quotient, stripStokesGlobalL sol = F := by
  obtain ⟨_, _, hsolve⟩ := exists_stripH2Solenoidal_of_biharmonic_rhs
  obtain ⟨v, hv_weak, _⟩ := hsolve (F 0) (F 1)
  let G : Fin 2 → Wkp volume channelStrip 2 0 := fun i ↦ F i + stripLaplacianL (v.1 i)
  have hcurl (φ : 𝓓(channelStrip, ℝ)) :
      ⟪G 0, Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 0
          (TestFunction.lineDerivCLM ℝ eY φ)⟫_ℝ =
        ⟪G 1, Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 0
          (TestFunction.lineDerivCLM ℝ eX φ)⟫_ℝ := by
    let w := curlTestStripH1Solenoidal φ
    have hw_eq := hv_weak w
    have hw0 := (mem_stripH1Solenoidal_iff.1 w.2).1
    have h0 := inner_neg_stripLaplacianL_eq (v.1 0) (w.1 0) (hw0 0)
    have h1 := inner_neg_stripLaplacianL_eq (v.1 1) (w.1 1) (hw0 1)
    simp only [Wkp.value_zero] at hw_eq
    have hG_sum : ⟪G 0, Wkp.value 1 (w.1 0)⟫_ℝ + ⟪G 1, Wkp.value 1 (w.1 1)⟫_ℝ = 0 := by
      dsimp only [G]
      rw [inner_add_left, inner_add_left]
      rw [inner_neg_left] at h0 h1
      linarith
    have hv0 : Wkp.value 1 (w.1 0) =
        Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 0 (TestFunction.lineDerivCLM ℝ eY φ) := by
      rw [curlTestStripH1Solenoidal_zero, Wkp.value_ofTestFunctionₗ]
      simpa only [Wkp.value_zero] using
        (Wkp.value_ofTestFunctionₗ (mu := volume) (p := 2) 0
          (TestFunction.lineDerivCLM ℝ eY φ)).symm
    have hv1 : Wkp.value 1 (w.1 1) =
        -Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 0 (TestFunction.lineDerivCLM ℝ eX φ) := by
      rw [curlTestStripH1Solenoidal_one, ← Wkp.valueL_apply 1, map_neg, Wkp.valueL_apply 1,
        Wkp.value_ofTestFunctionₗ]
      congr 1
      simpa only [Wkp.value_zero] using
        (Wkp.value_ofTestFunctionₗ (mu := volume) (p := 2) 0
          (TestFunction.lineDerivCLM ℝ eX φ)).symm
    rw [hv0, hv1, inner_neg_right] at hG_sum
    linarith
  obtain ⟨q, hq, _⟩ := existsUnique_dotH1Quotient_of_curl_zero G hcurl
  refine ⟨(v, q), ?_, fun sol hsol ↦ injective_stripStokesGlobalL ?_⟩
  · ext j : 1
    rw [stripStokesGlobalL_apply, hq j]
    dsimp only [G]
    abel
  · rw [hsol]
    ext j : 1
    symm
    rw [stripStokesGlobalL_apply, hq j]
    dsimp only [G]
    abel

/-- The global channel Stokes operator `stripStokesGlobalL` is bijective. -/
theorem bijective_stripStokesGlobalL : Function.Bijective stripStokesGlobalL :=
  ⟨injective_stripStokesGlobalL, fun F ↦
    let ⟨sol, hsol, _⟩ := existsUnique_stripStokesGlobal F
    ⟨sol, hsol⟩⟩

/-- **Universal global channel Stokes a priori estimate**: there exists a universal constant
`C > 0` such that every `(v, q) ∈ StripH2Solenoidal × StripDotH1Quotient` satisfies
`‖v‖ + ‖q‖ ≤ C * ‖stripStokesGlobalL (v, q)‖`. -/
theorem exists_stripStokesGlobal_apriori :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : StripH2Solenoidal) (q : StripDotH1Quotient),
      ‖v‖ + ‖q‖ ≤ C * ‖stripStokesGlobalL (v, q)‖ := by
  obtain ⟨C₀, hC₀_pos, hsolve⟩ := exists_stripH2Solenoidal_of_biharmonic_rhs
  let C₁ : ℝ := Real.sqrt (2 * C₀)
  let C_Δ : ℝ := ‖stripLaplacianL‖
  let C : ℝ := C₁ + Real.sqrt 2 * (1 + C_Δ * C₁)
  have hC₁_pos : 0 < C₁ := Real.sqrt_pos.2 (by positivity)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun v q ↦ ?_⟩
  let F := stripStokesGlobalL (v, q)
  obtain ⟨v', hv'_weak, hv'_bd⟩ := hsolve (F 0) (F 1)
  have hveq : v = v' := by
    let d : StripH2Solenoidal := v - v'
    have hd_weak := weak_stokesGlobal_eq v q (stripH2ToH1Solenoidal d)
    have hv'_d := hv'_weak (stripH2ToH1Solenoidal d)
    simp only [Wkp.value_zero] at hv'_d
    have hsub_lo (i : Fin 2) :
        Wkp.lowerOrder 1 (d.1 i) =
          Wkp.lowerOrder 1 (v.1 i) - Wkp.lowerOrder 1 (v'.1 i) := by
      have hdi : d.1 i = v.1 i - v'.1 i := rfl
      rw [hdi, ← Wkp.lowerOrderL_apply 1, map_sub, Wkp.lowerOrderL_apply 1,
        Wkp.lowerOrderL_apply 1]
    have h0x : partXL 0 (Wkp.lowerOrder 1 (d.1 0)) =
        partXL 0 (Wkp.lowerOrder 1 (v.1 0)) - partXL 0 (Wkp.lowerOrder 1 (v'.1 0)) := by
      rw [hsub_lo 0, map_sub]
    have h0y : partYL 0 (Wkp.lowerOrder 1 (d.1 0)) =
        partYL 0 (Wkp.lowerOrder 1 (v.1 0)) - partYL 0 (Wkp.lowerOrder 1 (v'.1 0)) := by
      rw [hsub_lo 0, map_sub]
    have h1x : partXL 0 (Wkp.lowerOrder 1 (d.1 1)) =
        partXL 0 (Wkp.lowerOrder 1 (v.1 1)) - partXL 0 (Wkp.lowerOrder 1 (v'.1 1)) := by
      rw [hsub_lo 1, map_sub]
    have h1y : partYL 0 (Wkp.lowerOrder 1 (d.1 1)) =
        partYL 0 (Wkp.lowerOrder 1 (v.1 1)) - partYL 0 (Wkp.lowerOrder 1 (v'.1 1)) := by
      rw [hsub_lo 1, map_sub]
    have hdiff :
        (‖partXL 0 (Wkp.lowerOrder 1 (d.1 0))‖ ^ 2 +
          ‖partYL 0 (Wkp.lowerOrder 1 (d.1 0))‖ ^ 2) +
        (‖partXL 0 (Wkp.lowerOrder 1 (d.1 1))‖ ^ 2 +
          ‖partYL 0 (Wkp.lowerOrder 1 (d.1 1))‖ ^ 2) = 0 := by
      simp only [coe_stripH2ToH1Solenoidal] at hd_weak hv'_d
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      have hL0x :
          ⟪partXL 0 (Wkp.lowerOrder 1 (d.1 0)), partXL 0 (Wkp.lowerOrder 1 (d.1 0))⟫_ℝ =
            ⟪partXL 0 (Wkp.lowerOrder 1 (v.1 0)), partXL 0 (Wkp.lowerOrder 1 (d.1 0))⟫_ℝ -
              ⟪partXL 0 (Wkp.lowerOrder 1 (v'.1 0)),
                partXL 0 (Wkp.lowerOrder 1 (d.1 0))⟫_ℝ := by
        rw [← inner_sub_left, ← h0x]
      have hL0y :
          ⟪partYL 0 (Wkp.lowerOrder 1 (d.1 0)), partYL 0 (Wkp.lowerOrder 1 (d.1 0))⟫_ℝ =
            ⟪partYL 0 (Wkp.lowerOrder 1 (v.1 0)), partYL 0 (Wkp.lowerOrder 1 (d.1 0))⟫_ℝ -
              ⟪partYL 0 (Wkp.lowerOrder 1 (v'.1 0)),
                partYL 0 (Wkp.lowerOrder 1 (d.1 0))⟫_ℝ := by
        rw [← inner_sub_left, ← h0y]
      have hL1x :
          ⟪partXL 0 (Wkp.lowerOrder 1 (d.1 1)), partXL 0 (Wkp.lowerOrder 1 (d.1 1))⟫_ℝ =
            ⟪partXL 0 (Wkp.lowerOrder 1 (v.1 1)), partXL 0 (Wkp.lowerOrder 1 (d.1 1))⟫_ℝ -
              ⟪partXL 0 (Wkp.lowerOrder 1 (v'.1 1)),
                partXL 0 (Wkp.lowerOrder 1 (d.1 1))⟫_ℝ := by
        rw [← inner_sub_left, ← h1x]
      have hL1y :
          ⟪partYL 0 (Wkp.lowerOrder 1 (d.1 1)), partYL 0 (Wkp.lowerOrder 1 (d.1 1))⟫_ℝ =
            ⟪partYL 0 (Wkp.lowerOrder 1 (v.1 1)), partYL 0 (Wkp.lowerOrder 1 (d.1 1))⟫_ℝ -
              ⟪partYL 0 (Wkp.lowerOrder 1 (v'.1 1)),
                partYL 0 (Wkp.lowerOrder 1 (d.1 1))⟫_ℝ := by
        rw [← inner_sub_left, ← h1y]
      rw [hL0x, hL0y, hL1x, hL1y]
      have hF0 : stripStokesGlobalL (v, q) 0 = F 0 := rfl
      have hF1 : stripStokesGlobalL (v, q) 1 = F 1 := rfl
      rw [hF0, hF1] at hd_weak
      linarith
    exact sub_eq_zero.1 (eq_zero_of_dirichlet_energy_zero d hdiff)
  subst hveq
  have hv_norm : ‖v‖ ≤ C₁ * ‖F‖ := by
    have hF0 : ‖F 0‖ ≤ ‖F‖ := norm_le_pi_norm F 0
    have hF1 : ‖F 1‖ ≤ ‖F‖ := norm_le_pi_norm F 1
    have hv_sq : ‖v.1 0‖ ^ 2 + ‖v.1 1‖ ^ 2 ≤ (C₁ * ‖F‖) ^ 2 := by
      have hFsq : ‖F 0‖ ^ 2 + ‖F 1‖ ^ 2 ≤ 2 * ‖F‖ ^ 2 := by
        nlinarith [norm_nonneg (F 0), norm_nonneg (F 1), norm_nonneg F]
      have hmul : C₀ * (‖F 0‖ ^ 2 + ‖F 1‖ ^ 2) ≤ 2 * C₀ * ‖F‖ ^ 2 := by
        nlinarith [hC₀_pos]
      have hC1sq : (C₁ * ‖F‖) ^ 2 = 2 * C₀ * ‖F‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    have hpi : ‖v.1‖ ≤ C₁ * ‖F‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
      fin_cases i
      · exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
          (by change ‖v.1 0‖ ^ 2 ≤ (C₁ * ‖F‖) ^ 2; nlinarith [sq_nonneg ‖v.1 1‖])
      · exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
          (by change ‖v.1 1‖ ^ 2 ≤ (C₁ * ‖F‖) ^ 2; nlinarith [sq_nonneg ‖v.1 0‖])
    exact hpi
  have hq_norm : ‖q‖ ≤ Real.sqrt 2 * (1 + C_Δ * C₁) * ‖F‖ := by
    have hcoord (j : Fin 2) :
        ‖DotH1Quotient.gradCoordL j q‖ ≤ (1 + C_Δ * C₁) * ‖F‖ := by
      have heq : DotH1Quotient.gradCoordL j q = F j + stripLaplacianL (v.1 j) := by
        dsimp only [F]; rw [stripStokesGlobalL_apply]; abel
      rw [heq]
      calc ‖F j + stripLaplacianL (v.1 j)‖
          ≤ ‖F j‖ + ‖stripLaplacianL (v.1 j)‖ := norm_add_le _ _
        _ ≤ ‖F‖ + C_Δ * ‖v.1 j‖ :=
            add_le_add (norm_le_pi_norm F j) (stripLaplacianL.le_opNorm _)
        _ ≤ ‖F‖ + C_Δ * ‖v‖ := add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (norm_le_pi_norm v.1 j) (norm_nonneg _))
        _ ≤ ‖F‖ + C_Δ * (C₁ * ‖F‖) := add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _))
        _ = (1 + C_Δ * C₁) * ‖F‖ := by ring
    have hqsq := DotH1Quotient.norm_sq_eq_sum_gradCoordL q
    have hle : ‖q‖ ^ 2 ≤ (Real.sqrt 2 * (1 + C_Δ * C₁) * ‖F‖) ^ 2 := by
      have h0 := hcoord 0
      have h1 := hcoord 1
      have h0sq : ‖DotH1Quotient.gradCoordL 0 q‖ ^ 2 ≤ ((1 + C_Δ * C₁) * ‖F‖) ^ 2 :=
        sq_le_sq₀ (norm_nonneg _) (by positivity) |>.2 h0
      have h1sq : ‖DotH1Quotient.gradCoordL 1 q‖ ^ 2 ≤ ((1 + C_Δ * C₁) * ‖F‖) ^ 2 :=
        sq_le_sq₀ (norm_nonneg _) (by positivity) |>.2 h1
      have hr : (Real.sqrt 2 * (1 + C_Δ * C₁) * ‖F‖) ^ 2 =
          2 * ((1 + C_Δ * C₁) * ‖F‖) ^ 2 := by
        rw [mul_assoc, mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    exact (sq_le_sq₀ (norm_nonneg q) (by positivity)).1 hle
  calc ‖v‖ + ‖q‖
      ≤ C₁ * ‖F‖ + Real.sqrt 2 * (1 + C_Δ * C₁) * ‖F‖ := add_le_add hv_norm hq_norm
    _ = C * ‖F‖ := by dsimp only [C]; ring

end GlobalExistenceAndEstimate

end TauCeti.PDE.ChannelStokes
