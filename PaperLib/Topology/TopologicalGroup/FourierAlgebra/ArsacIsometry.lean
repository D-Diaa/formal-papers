module

public import PaperLib.Topology.TopologicalGroup.FourierAlgebra.Basic
public import PaperLib.Topology.TopologicalGroup.FourierAlgebra.PlancherelSurjective
public import PaperLib.Topology.TopologicalGroup.FourierAlgebra.TraceClassPolar
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.VonNeumannAlgebra.Kaplansky
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Arsac's Isometric Isomorphism for Type I Unimodular Groups

This module proves the Arsac isometric isomorphism
$\Psi : \mathcal{B}^\oplus_1(\widehat{G}, \mu_{\mathrm{Pl}}) \xrightarrow{\sim} \mathrm{A}(G)$
for any second-countable unimodular Type I locally compact Hausdorff group `(G, μ)` with Plancherel
dual `(X, μPl, e, π)` over a standard Borel space `X`, under standard Lean axioms.

## Main results

- `PaperLib.TopologicalGroup.Plancherel.invLp`: unitary inversion isometry `(invLp μ ξ)(s) = ξ(s⁻¹)`
  intertwining `rightRegularRep μ g` with `μ.leftRegular ℂ ℂ 2 g`.
- `PaperLib.TopologicalGroup.Plancherel.coeff_invLp_eq_integral_traceClassOfHSProd`:
  exact trace formula expressing `FourierAlgebra.coeff μ (invLp μ ξ) (invLp μ η) g` as the inverse
  Fourier transform of `traceClassOfHSProd`.
- `PaperLib.TopologicalGroup.Plancherel.decomposableOp_rightMulHSFiber_mem_doubleCommutant`:
  every bounded measurable decomposable right-multiplication operator on `HSSpace he μPl` lies in
  the double commutant of `Set.range (rightMulHS hPl μPl)`.
- `PaperLib.TopologicalGroup.Plancherel.arsac_inverseFourier_isometric_exists`:
  every measurable integrable trace-class field `F` maps via `Ψ` to an element `u : FourierAlgebra`
  with `‖u‖ = ∫ x, ‖F x‖ ∂μPl`.
- `PaperLib.TopologicalGroup.Plancherel.traceClassField_ae_eq_zero_of_inverseFourier_eq_zero`:
  injectivity of `Ψ` up to `μPl`-a.e. equality.
- `PaperLib.TopologicalGroup.Plancherel.arsac_inverseFourier_surjective`:
  every `u : FourierAlgebra G μ` arises as `Ψ(F)` with `∫ x, ‖F x‖ ∂μPl = ‖u‖`.

## References

- G. Arsac, *Sur l'espace de Banach engendré par les coefficients d'une représentation unitaire*,
  Publ. Dép. Math. (Lyon) **13** (1976), no. 2, 1–101, Propositions 3.53 & 3.55.
- P. Eymard, *L'algèbre de Fourier d'un groupe localement compact*, Bull. Soc. Math. France **92**
  (1964), 181–236.
- H. Führ, *Abstract Harmonic Analysis of Continuous Wavelet Transforms*, Lecture Notes in Math.
  **1863**, Springer, 2005, Theorem 4.12(a).
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open _root_.TopologicalGroup _root_.TopologicalGroup.Plancherel
open PaperLib.TopologicalGroup.DirectIntegralPlancherel
open PaperLib.TopologicalGroup.PlancherelUnitary
open PaperLib.TopologicalGroup.PlancherelEquiv
open PaperLib.TopologicalGroup.PlancherelColumns
open PaperLib.TopologicalGroup.PlancherelSurjective
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate ZeroAtInfty Pointwise

namespace PaperLib

namespace TopologicalGroup

namespace Plancherel

universe u v w

/-! ### Section 1: Inversion isometry on `L²(G, μ)` and trace formula for coefficients -/

section InvLpAndTrace

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

/-- Unitary inversion operator `(invLp μ ξ)(s) = ξ(s⁻¹)` on `Lp ℂ 2 μ` for an inversion-invariant
Haar measure `μ`. -/
noncomputable def invLp [μ.IsInvInvariant] : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  let L : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    Lp.compMeasurePreservingₗᵢ ℂ Inv.inv (Measure.measurePreserving_inv μ)
  have hinv (ξ : Lp ℂ 2 μ) : L (L ξ) = ξ := by
    refine Lp.ext ?_
    have h1 : L (L ξ) =ᵐ[μ] fun x : G ↦ (L ξ) x⁻¹ :=
      Lp.coeFn_compMeasurePreserving (L ξ) (Measure.measurePreserving_inv μ)
    have h2 : (fun x : G ↦ (L ξ) x⁻¹) =ᵐ[μ] fun x : G ↦ ξ (x⁻¹)⁻¹ :=
      (Measure.measurePreserving_inv μ).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving ξ (Measure.measurePreserving_inv μ))
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [hx1, hx2, inv_inv]
  { toLinearEquiv :=
      { toLinearMap := L.toLinearMap
        invFun := L
        left_inv := hinv
        right_inv := hinv }
    norm_map' := L.norm_map }

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsHaarMeasure] in
lemma invLp_invLp [μ.IsInvInvariant] (ξ : Lp ℂ 2 μ) : invLp μ (invLp μ ξ) = ξ :=
  (invLp μ).left_inv ξ

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [μ.IsHaarMeasure] in
lemma coeFn_invLp [μ.IsInvInvariant] (ξ : Lp ℂ 2 μ) :
    invLp μ ξ =ᵐ[μ] fun x : G ↦ ξ x⁻¹ :=
  Lp.coeFn_compMeasurePreserving ξ (Measure.measurePreserving_inv μ)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
/-- `invLp μ` intertwines the right regular representation with the left regular representation:
`invLp μ (rightRegularRep μ g ξ) = μ.leftRegular ℂ ℂ 2 g (invLp μ ξ)`. -/
lemma invLp_rightRegularRep [μ.IsMulRightInvariant] [μ.IsInvInvariant] (g : G) (ξ : Lp ℂ 2 μ) :
    invLp μ (rightRegularRep μ g ξ) = μ.leftRegular ℂ ℂ 2 g (invLp μ ξ) := by
  refine Lp.ext ?_
  have h1 : invLp μ (rightRegularRep μ g ξ) =ᵐ[μ] fun x ↦ (rightRegularRep μ g ξ) x⁻¹ :=
    coeFn_invLp μ _
  have h2 : (fun x ↦ (rightRegularRep μ g ξ) x⁻¹) =ᵐ[μ] fun x ↦ ξ (x⁻¹ * g) :=
    (Measure.measurePreserving_inv μ).quasiMeasurePreserving.ae_eq_comp
      (coeFn_rightRegularRep μ g ξ)
  have h3 : μ.leftRegular ℂ ℂ 2 g (invLp μ ξ) =ᵐ[μ] fun x ↦ (invLp μ ξ) (g⁻¹ * x) :=
    μ.coeFn_leftRegular 2 g _
  have h4 : (fun x ↦ (invLp μ ξ) (g⁻¹ * x)) =ᵐ[μ] fun x ↦ ξ (g⁻¹ * x)⁻¹ :=
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp (coeFn_invLp μ ξ)
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  change ((invLp μ (rightRegularRep μ g ξ) : Lp ℂ 2 μ) : G → ℂ) x =
    ((μ.leftRegular ℂ ℂ 2 g (invLp μ ξ) : Lp ℂ 2 μ) : G → ℂ) x
  rw [hx1, hx2, hx3, hx4, mul_inv_rev, inv_inv]

/-- Exact trace formula expressing `FourierAlgebra.coeff μ (invLp μ ξ) (invLp μ η) g` as the
inverse Fourier transform of `traceClassOfHSProd` for `plancherelEquiv`-represented vectors. -/
theorem coeff_invLp_eq_integral_traceClassOfHSProd
    [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (hTypeI : IsTypeIGroup G)
    {X : Type w} [MeasurableSpace X] [StandardBorelSpace X] {μPl : Measure X}
    {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    [∀ x, CompleteSpace (H x)]
    {e : ℕ → ∀ x : X, H x} {π : ∀ x : X, ContRepresentation ℂ G (H x)}
    (hPl : IsPlancherelDual μ μPl e π)
    {sA sB : ∀ x : X, FiberSpace.{w, v} (gsSupportPair e) x}
    (hsA : IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) μPl sA)
    (hsB : IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) μPl sB)
    (g : G) :
    let he := hPl.isFundamentalMeasurableSeq
    let U := plancherelEquiv hTypeI hPl
    let ξ : Lp ℂ 2 μ := U.symm (DirectIntegralL2.mk (hsBasis he) μPl sA hsA)
    let η : Lp ℂ 2 μ := U.symm (DirectIntegralL2.mk (hsBasis he) μPl sB hsB)
    FourierAlgebra.coeff μ (invLp μ ξ) (invLp μ η) g =
      ∫ x : X, TauCeti.traceClassTraceCLM ℂ (H x)
        (OperatorIdeal.mulRightCLM (π x g).adjoint
          (traceClassOfHSProd he x (sA x) (sB x))) ∂μPl := by
  intro he U ξ η
  rw [FourierAlgebra.coeff_apply, ← invLp_rightRegularRep μ g ξ, (invLp μ).inner_map_map]
  have hU_inner : ⟪η, rightRegularRep μ g ξ⟫_ℂ = ⟪U η, U (rightRegularRep μ g ξ)⟫_ℂ :=
    (U.inner_map_map _ _).symm
  rw [hU_inner, plancherelEquiv_rightRegularRep hTypeI hPl g ξ]
  simp only [ξ, η, U, LinearIsometryEquiv.apply_symm_apply, rightMulHS_def]
  rw [decomposableOp_mk, inner_mk_mk]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← (hPl.isUnitary x).adjoint_eq_inv g,
    traceClassTraceCLM_mulRight_traceClassOfHSProd he x (π x g).adjoint (sA x) (sB x)]

end InvLpAndTrace

/-! ### Section 2: Double commutant membership of decomposable right-multiplication operators -/

section DoubleCommutant

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure]
  {X : Type w} [MeasurableSpace X] [StandardBorelSpace X] {μPl : Measure X}
  {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
  [∀ x, CompleteSpace (H x)]
  {e : ℕ → ∀ x : X, H x} {π : ∀ x : X, ContRepresentation ℂ G (H x)}

omit [StandardBorelSpace X] in
private lemma isSquareIntegrableSection_adjointHSFiber' {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    {s : ∀ x : X, FiberSpace.{w, v} (gsSupportPair e) x}
    (hs : IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) ν s) :
    IsSquareIntegrableSection (fiberBasis.{w, v} (gsSupportPair e)) ν
      (fun x ↦ adjointHSFiber he x (s x)) := by
  refine ⟨fun p ↦ ?_, hs.2.congr (Eventually.of_forall fun x ↦ by
    dsimp only; rw [norm_adjointHSFiber])⟩
  have hval : (fun x : X ↦ ⟪fiberBasis.{w, v} (gsSupportPair e) p x,
      adjointHSFiber he x (s x)⟫_ℂ) =
      fun x : X ↦ conj ⟪fiberBasis.{w, v} (gsSupportPair e)
        (Nat.pair (Nat.unpair p).2 (Nat.unpair p).1) x, s x⟫_ℂ := by
    funext x
    rw [inner_fiberBasis_left, inner_fiberBasis_left]
    have hp : p = Nat.pair (Nat.unpair p).1 (Nat.unpair p).2 := (Nat.pair_unpair p).symm
    conv_lhs => rw [hp]
    exact adjointHSFiber_val_pair he x (s x) (Nat.unpair p).1 (Nat.unpair p).2
  rw [hval]
  exact Complex.continuous_conj.measurable.comp (hs.1 _)

omit [StandardBorelSpace X] in
private lemma adjointHS_adjointHS {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) (a : HSSpace he ν) :
    adjointHS he ν (adjointHS he ν a) = a := by
  refine Quotient.inductionOn a fun s ↦ ?_
  change adjointHS he ν (adjointHS he ν (DirectIntegralL2.mk (hsBasis he) ν s.1 s.2)) =
    DirectIntegralL2.mk (hsBasis he) ν s.1 s.2
  have hs1 := isSquareIntegrableSection_adjointHSFiber' he ν s.2
  have hs2 := isSquareIntegrableSection_adjointHSFiber' he ν hs1
  rw [adjointHS_mk he ν s.2 hs1, adjointHS_mk he ν hs1 hs2, DirectIntegralL2.mk_eq_mk_iff]
  exact Eventually.of_forall fun x ↦ adjointHSFiber_adjointHSFiber he x (s.1 x)

omit [StandardBorelSpace X] in
private lemma norm_adjointHS_apply {e : ℕ → ∀ x : X, H x} (he : IsFundamentalMeasurableSeq e)
    (ν : Measure X) (a : HSSpace he ν) : ‖adjointHS he ν a‖ = ‖a‖ := by
  refine Quotient.inductionOn a fun s ↦ ?_
  change ‖adjointHS he ν (DirectIntegralL2.mk (hsBasis he) ν s.1 s.2)‖ =
    ‖DirectIntegralL2.mk (hsBasis he) ν s.1 s.2‖
  have hs1 := isSquareIntegrableSection_adjointHSFiber' he ν s.2
  rw [adjointHS_mk he ν s.2 hs1, norm_mk, norm_mk]
  exact congrArg Real.sqrt (integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [norm_adjointHSFiber]))

omit [StandardBorelSpace X] in
/-- Conjugation `B ↦ J ∘ B ∘ J` of a bounded `ℂ`-linear operator on `HSSpace he ν` by the
antiunitary involution `adjointHS he ν`. -/
private noncomputable def conjByAdjointHS {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    (B : HSSpace he ν →L[ℂ] HSSpace he ν) : HSSpace he ν →L[ℂ] HSSpace he ν :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ adjointHS he ν (B (adjointHS he ν a))
      map_add' := fun a b ↦ by simp only [map_add]
      map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply, map_smulₛₗ, Complex.conj_conj] }
    ‖B‖ fun a ↦ by
      change ‖adjointHS he ν (B (adjointHS he ν a))‖ ≤ ‖B‖ * ‖a‖
      rw [norm_adjointHS_apply]
      calc ‖B (adjointHS he ν a)‖
          ≤ ‖B‖ * ‖adjointHS he ν a‖ := B.le_opNorm _
        _ = ‖B‖ * ‖a‖ := by rw [norm_adjointHS_apply]

omit [StandardBorelSpace X] in
private lemma conjByAdjointHS_apply {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    (B : HSSpace he ν →L[ℂ] HSSpace he ν) (a : HSSpace he ν) :
    conjByAdjointHS he ν B a = adjointHS he ν (B (adjointHS he ν a)) := rfl

omit [StandardBorelSpace X] in
private lemma conjByAdjointHS_comp {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    (A B : HSSpace he ν →L[ℂ] HSSpace he ν) :
    conjByAdjointHS he ν (A ∘L B) = conjByAdjointHS he ν A ∘L conjByAdjointHS he ν B := by
  ext a
  simp only [conjByAdjointHS_apply, ContinuousLinearMap.comp_apply, adjointHS_adjointHS]

omit [StandardBorelSpace X] in
private lemma conjByAdjointHS_involutive {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    (B : HSSpace he ν →L[ℂ] HSSpace he ν) :
    conjByAdjointHS he ν (conjByAdjointHS he ν B) = B := by
  ext a
  simp only [conjByAdjointHS_apply, adjointHS_adjointHS]

omit [StandardBorelSpace X] in
private lemma conjByAdjointHS_decomposable_rightMul {e : ℕ → ∀ x : X, H x}
    (he : IsFundamentalMeasurableSeq e) (ν : Measure X)
    (S : ∀ x : X, H x →L[ℂ] H x)
    (hSR : IsBoundedMeasurableOpField (fiberBasis.{w, v} (gsSupportPair e)) ν
      (fun x ↦ rightMulHSFiber he x (S x)))
    (hSL : IsBoundedMeasurableOpField (fiberBasis.{w, v} (gsSupportPair e)) ν
      (fun x ↦ leftMulHSFiber he x (S x).adjoint)) :
    conjByAdjointHS he ν (decomposableOp (hsBasis he) ν (fun x ↦ rightMulHSFiber he x (S x)) hSR) =
      decomposableOp (hsBasis he) ν (fun x ↦ leftMulHSFiber he x (S x).adjoint) hSL := by
  ext a
  refine Quotient.inductionOn a fun s ↦ ?_
  change adjointHS he ν (decomposableOp (hsBasis he) ν _ hSR
      (adjointHS he ν (DirectIntegralL2.mk (hsBasis he) ν s.1 s.2))) =
    decomposableOp (hsBasis he) ν _ hSL (DirectIntegralL2.mk (hsBasis he) ν s.1 s.2)
  have hs1 := isSquareIntegrableSection_adjointHSFiber' he ν s.2
  have hs2 := hSR.isSquareIntegrableSection_apply (hsBasis he) hs1
  have hs3 := isSquareIntegrableSection_adjointHSFiber' he ν hs2
  rw [adjointHS_mk he ν s.2 hs1, decomposableOp_mk, adjointHS_mk he ν hs2 hs3,
    decomposableOp_mk, DirectIntegralL2.mk_eq_mk_iff]
  refine Eventually.of_forall fun x ↦ ?_
  rw [rightMulHSFiber_eq_adjoint_leftMul, adjointHSFiber_adjointHSFiber,
    adjointHSFiber_adjointHSFiber]

omit [T2Space G] in
/-- Every bounded Gram–Schmidt-measurable decomposable right-multiplication operator on
`HSSpace he μPl` lies in the double commutant of `Set.range (rightMulHS hPl μPl)`. -/
theorem decomposableOp_rightMulHSFiber_mem_doubleCommutant
    (hTypeI : IsTypeIGroup G)
    (hPl : IsPlancherelDual μ μPl e π)
    (S : ∀ x : X, H x →L[ℂ] H x)
    (hS_norm : ∀ x, ‖S x‖ ≤ 1)
    (hS_meas : ∀ i j : ℕ, Measurable fun x : X ↦ ⟪gsVec e i x, S x (gsVec e j x)⟫_ℂ) :
    let he := hPl.isFundamentalMeasurableSeq
    let hSR := isBoundedMeasurableOpField_rightMulHSFiber he μPl ⟨1, zero_le_one, hS_norm⟩ hS_meas
    decomposableOp (hsBasis he) μPl (fun x ↦ rightMulHSFiber he x (S x)) hSR ∈
      (Set.range fun g : G ↦ rightMulHS hPl μPl g).centralizer.centralizer := by
  intro he hSR
  have _ : SigmaFinite μPl := hPl.sigmaFinite
  let heF := isFundamentalMeasurableSeq_fiberBasis.{w, v} (measurableSet_gsSupport he)
  -- Reweight to an equivalent finite measure `ν`.
  obtain ⟨w, hw_meas, hw_bounds, hν_fin⟩ := exists_equiv_finiteMeasure μPl
  have hw_pos (x : X) : 0 < w x := (hw_bounds x).1
  let ν : Measure X := μPl.withDensity fun x ↦ ENNReal.ofReal (w x)
  have _ : IsFiniteMeasure ν := hν_fin
  have _ : CompleteSpace (DirectIntegralL2 heF ν) :=
    instCompleteSpaceDirectIntegralL2Fiber (measurableSet_gsSupport he) ν
  have _ : CompleteSpace (HSSpace he ν) := instCompleteSpaceHSSpace he ν
  have hπ_bm_ν (g : G) : IsBoundedMeasurableOpField e ν (fun x ↦ π x g) :=
    ⟨(hPl.isBoundedMeasurableOpField g).1, 1, zero_le_one, Eventually.of_forall fun x ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul, (ContRepresentation.isUnitary_iff_norm_map _).mp (hPl.isUnitary x)]⟩
  have hS_adj_meas (i j : ℕ) :
      Measurable fun x : X ↦ ⟪gsVec e i x, (S x).adjoint (gsVec e j x)⟫_ℂ := by
    have heq : (fun x : X ↦ ⟪gsVec e i x, (S x).adjoint (gsVec e j x)⟫_ℂ) =
        fun x : X ↦ conj ⟪gsVec e j x, S x (gsVec e i x)⟫_ℂ :=
      funext fun x ↦ by rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
    rw [heq]
    exact Complex.continuous_conj.measurable.comp (hS_meas j i)
  have hS_adj_norm (x : X) : ‖(S x).adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact hS_norm x
  let hSR_ν := isBoundedMeasurableOpField_rightMulHSFiber he ν ⟨1, zero_le_one, hS_norm⟩ hS_meas
  let hSL_ν :=
    isBoundedMeasurableOpField_leftMulHSFiber he ν ⟨1, zero_le_one, hS_adj_norm⟩ hS_adj_meas
  let R_μ := decomposableOp (hsBasis he) μPl (fun x ↦ rightMulHSFiber he x (S x)) hSR
  let R_ν := decomposableOp (hsBasis he) ν (fun x ↦ rightMulHSFiber he x (S x)) hSR_ν
  let L_ν := decomposableOp (hsBasis he) ν (fun x ↦ leftMulHSFiber he x (S x).adjoint) hSL_ν
  let rwIso := reweightIso he (μPl := μPl) hw_meas hw_pos
  -- Build the fiberwise operator `D_ν = ∫^⊕ conjFiberOp (S x)† dν` directly on `FiberSpace`.
  have hconj_bm : IsBoundedMeasurableOpField (fiberBasis.{w, v} (gsSupport e)) ν
      (fun x ↦ conjFiberOp he x (S x).adjoint) := by
    refine isBoundedMeasurableOpField_fiberBasis_of_inner (fun i j ↦ ?_)
      ⟨1, zero_le_one, Eventually.of_forall fun x ↦ by
        rw [norm_conjFiberOp]; exact hS_adj_norm x⟩
    have heq : (fun x : X ↦ ⟪fiberBasis.{w, v} (gsSupport e) i x,
          conjFiberOp he x (S x).adjoint (fiberBasis.{w, v} (gsSupport e) j x)⟫_ℂ) =
        fun x : X ↦ ⟪gsVec e i x, (S x).adjoint (gsVec e j x)⟫_ℂ := by
      funext x
      rw [conjFiberOp_apply, ← LinearIsometryEquiv.inner_map_map (fiberEquiv he x).symm,
        LinearIsometryEquiv.symm_apply_apply, fiberEquiv_symm_fiberBasis,
        fiberEquiv_symm_fiberBasis]
    rw [heq]
    exact hS_adj_meas i j
  let D_ν : DirectIntegralL2 heF ν →L[ℂ] DirectIntegralL2 heF ν :=
    decomposableOp heF ν (fun x ↦ conjFiberOp he x (S x).adjoint) hconj_bm
  have hconj_bm_adj : IsBoundedMeasurableOpField (fiberBasis.{w, v} (gsSupport e)) ν
      (fun x ↦ conjFiberOp he x (S x)) := by
    refine isBoundedMeasurableOpField_fiberBasis_of_inner (fun i j ↦ ?_)
      ⟨1, zero_le_one, Eventually.of_forall fun x ↦ by
        rw [norm_conjFiberOp]; exact hS_norm x⟩
    have heq : (fun x : X ↦ ⟪fiberBasis.{w, v} (gsSupport e) i x,
          conjFiberOp he x (S x) (fiberBasis.{w, v} (gsSupport e) j x)⟫_ℂ) =
        fun x : X ↦ ⟪gsVec e i x, S x (gsVec e j x)⟫_ℂ := by
      funext x
      rw [conjFiberOp_apply, ← LinearIsometryEquiv.inner_map_map (fiberEquiv he x).symm,
        LinearIsometryEquiv.symm_apply_apply, fiberEquiv_symm_fiberBasis,
        fiberEquiv_symm_fiberBasis]
    rw [heq]
    exact hS_meas i j
  -- `L_ν` intertwines `colMap` and `colMapAdj` with `D_ν`.
  have hL_col (j : ℕ) : L_ν ∘L colMap he ν j = colMap he ν j ∘L D_ν := by
    ext a
    refine Quotient.inductionOn a fun s ↦ ?_
    change L_ν (colMap he ν j (DirectIntegralL2.mk heF ν s.1 s.2)) =
      colMap he ν j (D_ν (DirectIntegralL2.mk heF ν s.1 s.2))
    have hDs := hconj_bm.isSquareIntegrableSection_apply heF s.2
    rw [colMap_mk he ν j s.2 (isSquareIntegrableSection_colFiber he ν j s.2),
      decomposableOp_mk, decomposableOp_mk,
      colMap_mk he ν j hDs (isSquareIntegrableSection_colFiber he ν j hDs),
      DirectIntegralL2.mk_eq_mk_iff]
    exact Eventually.of_forall fun x ↦ leftMulHSFiber_colFiber he j x (S x).adjoint (s.1 x)
  have hL_adj_col (i : ℕ) :
      L_ν.adjoint ∘L colMap he ν i =
        colMap he ν i ∘L decomposableOp heF ν (fun x ↦ conjFiberOp he x (S x)) hconj_bm_adj := by
    let hSL_adj := isBoundedMeasurableOpField_leftMulHSFiber he ν ⟨1, zero_le_one, hS_norm⟩ hS_meas
    have hLadj : L_ν.adjoint = decomposableOp (hsBasis he) ν
        (fun x ↦ leftMulHSFiber he x (S x)) hSL_adj := by
      rw [decomposableOp_adjoint (hsBasis he) ν]
      ext a
      refine Quotient.inductionOn a fun s ↦ ?_
      change decomposableOp (hsBasis he) ν _ _ (DirectIntegralL2.mk (hsBasis he) ν s.1 s.2) =
        decomposableOp (hsBasis he) ν _ _ (DirectIntegralL2.mk (hsBasis he) ν s.1 s.2)
      rw [decomposableOp_mk, decomposableOp_mk, DirectIntegralL2.mk_eq_mk_iff]
      exact Eventually.of_forall fun x ↦ by
        rw [leftMulHSFiber_adjoint, ContinuousLinearMap.adjoint_adjoint]
    rw [hLadj]
    ext a
    refine Quotient.inductionOn a fun s ↦ ?_
    change decomposableOp (hsBasis he) ν _ hSL_adj
        (colMap he ν i (DirectIntegralL2.mk heF ν s.1 s.2)) =
      colMap he ν i (decomposableOp heF ν _ hconj_bm_adj (DirectIntegralL2.mk heF ν s.1 s.2))
    have hDs := hconj_bm_adj.isSquareIntegrableSection_apply heF s.2
    rw [colMap_mk he ν i s.2 (isSquareIntegrableSection_colFiber he ν i s.2),
      decomposableOp_mk, decomposableOp_mk,
      colMap_mk he ν i hDs (isSquareIntegrableSection_colFiber he ν i hDs),
      DirectIntegralL2.mk_eq_mk_iff]
    exact Eventually.of_forall fun x ↦ leftMulHSFiber_colFiber he i x (S x) (s.1 x)
  have hD_adj : D_ν.adjoint =
      decomposableOp heF ν (fun x ↦ conjFiberOp he x (S x)) hconj_bm_adj := by
    rw [decomposableOp_adjoint heF ν]
    ext a
    refine Quotient.inductionOn a fun s ↦ ?_
    change decomposableOp heF ν _ _ (DirectIntegralL2.mk heF ν s.1 s.2) =
      decomposableOp heF ν _ _ (DirectIntegralL2.mk heF ν s.1 s.2)
    rw [decomposableOp_mk, decomposableOp_mk, DirectIntegralL2.mk_eq_mk_iff]
    exact Eventually.of_forall fun x ↦ by
      rw [← conjFiberOp_adjoint, ContinuousLinearMap.adjoint_adjoint]
  have hcolAdj_L (i : ℕ) : colMapAdj he ν i ∘L L_ν = D_ν ∘L colMapAdj he ν i := by
    ext a
    refine ext_inner_left ℂ fun η ↦ ?_
    simp only [ContinuousLinearMap.comp_apply]
    rw [← inner_colMap_eq, ← ContinuousLinearMap.adjoint_inner_left]
    have h1 := congrArg (fun f ↦ f η) (hL_adj_col i)
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [h1, inner_colMap_eq, ← hD_adj, ContinuousLinearMap.adjoint_inner_left]
  -- `leftMulHS hPl ν g` intertwines `colMap` and `colMapAdj` with `directIntegralRep`.
  have hleft_col (g : G) (j : ℕ) :
      leftMulHS hPl ν g ∘L colMap he ν j =
        colMap he ν j ∘L directIntegralRep he ν π hπ_bm_ν g := by
    ext a
    refine Quotient.inductionOn a fun s ↦ ?_
    change leftMulHS hPl ν g (colMap he ν j (DirectIntegralL2.mk heF ν s.1 s.2)) =
      colMap he ν j (directIntegralRep he ν π hπ_bm_ν g (DirectIntegralL2.mk heF ν s.1 s.2))
    have hcoord_sq :=
      (isBoundedMeasurableOpField_coordRep he ν π g (hπ_bm_ν g)).isSquareIntegrableSection_apply
        heF s.2
    rw [colMap_mk he ν j s.2 (isSquareIntegrableSection_colFiber he ν j s.2),
      leftMulHS_def, decomposableOp_mk, directIntegralRep_apply, decomposableOp_mk,
      colMap_mk he ν j hcoord_sq (isSquareIntegrableSection_colFiber he ν j hcoord_sq),
      DirectIntegralL2.mk_eq_mk_iff]
    exact Eventually.of_forall fun x ↦ by
      rw [coordRep_apply, ← conjFiberOp_apply]
      exact leftMulHSFiber_colFiber he j x (π x g) (s.1 x)
  have hcolAdj_left (g : G) (i : ℕ) :
      colMapAdj he ν i ∘L leftMulHS hPl ν g =
        directIntegralRep he ν π hπ_bm_ν g ∘L colMapAdj he ν i := by
    ext a
    refine ext_inner_left ℂ fun η ↦ ?_
    simp only [ContinuousLinearMap.comp_apply]
    rw [← inner_colMap_eq, ← ContinuousLinearMap.adjoint_inner_left, leftMulHS_adjoint]
    have h1 := congrArg (fun f ↦ f η) (hleft_col g⁻¹ i)
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [h1, inner_colMap_eq, ← ContinuousLinearMap.adjoint_inner_right]
    have hadj : (directIntegralRep he ν π hπ_bm_ν g⁻¹).adjoint =
        directIntegralRep he ν π hπ_bm_ν g := by
      rw [(isUnitary_directIntegralRep he ν π hπ_bm_ν hPl.isUnitary).adjoint_eq_inv g⁻¹, inv_inv]
    rw [hadj]
  -- Now prove `R_μ` commutes with every `B ∈ (range (rightMulHS hPl μPl)).centralizer`.
  rw [Set.mem_centralizer_iff]
  intro B hB
  let B_ν : HSSpace he ν →L[ℂ] HSSpace he ν :=
    rwIso.toLinearIsometry.toContinuousLinearMap ∘L B ∘L
      rwIso.symm.toLinearIsometry.toContinuousLinearMap
  have hBν_comm_right (g : G) : B_ν ∘L rightMulHS hPl ν g = rightMulHS hPl ν g ∘L B_ν := by
    have hBg : rightMulHS hPl μPl g * B = B * rightMulHS hPl μPl g := hB _ ⟨g, rfl⟩
    ext a
    have hrw_right (b : HSSpace he μPl) :
        rwIso (rightMulHS hPl μPl g b) = rightMulHS hPl ν g (rwIso b) := by
      rw [rightMulHS_def, rightMulHS_def]
      exact reweightIso_decomposableOp he hw_meas hw_pos _ _ _ b
    have hrw_right_symm :
        rightMulHS hPl μPl g (rwIso.symm a) = rwIso.symm (rightMulHS hPl ν g a) :=
      rwIso.injective (by rw [hrw_right, rwIso.apply_symm_apply, rwIso.apply_symm_apply])
    change rwIso (B (rwIso.symm (rightMulHS hPl ν g a))) =
      rightMulHS hPl ν g (rwIso (B (rwIso.symm a)))
    rw [← hrw_right_symm, ← hrw_right]
    congr 1
    exact (congrArg (fun f : HSSpace he μPl →L[ℂ] HSSpace he μPl ↦ f (rwIso.symm a)) hBg).symm
  let B' : HSSpace he ν →L[ℂ] HSSpace he ν := conjByAdjointHS he ν B_ν
  have hB'_comm_left (g : G) : B' ∘L leftMulHS hPl ν g = leftMulHS hPl ν g ∘L B' := by
    have hconj_right : conjByAdjointHS he ν (rightMulHS hPl ν g) = leftMulHS hPl ν g := by
      rw [rightMulHS_def, leftMulHS_def]
      have h1 := conjByAdjointHS_decomposable_rightMul he ν (fun x ↦ π x g⁻¹)
        (isBoundedMeasurableOpField_rightMulHS hPl ν g)
        (isBoundedMeasurableOpField_leftMulHSFiber he ν
          ⟨1, zero_le_one, fun x ↦ by
            rw [LinearIsometryEquiv.norm_map]; exact (hPl.isUnitary x).norm_le_one g⁻¹⟩
          (fun i j ↦ by
            have heq : (fun x : X ↦ ⟪gsVec e i x, (π x g⁻¹).adjoint (gsVec e j x)⟫_ℂ) =
                fun x : X ↦ conj ⟪gsVec e j x, π x g⁻¹ (gsVec e i x)⟫_ℂ :=
              funext fun x ↦ by rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
            rw [heq]
            exact Complex.continuous_conj.measurable.comp (measurable_inner_gsVec_pi hPl g⁻¹ j i)))
      rw [h1]
      ext a
      refine Quotient.inductionOn a fun s ↦ ?_
      change decomposableOp (hsBasis he) ν _ _ (DirectIntegralL2.mk (hsBasis he) ν s.1 s.2) =
        decomposableOp (hsBasis he) ν _ _ (DirectIntegralL2.mk (hsBasis he) ν s.1 s.2)
      rw [decomposableOp_mk, decomposableOp_mk, DirectIntegralL2.mk_eq_mk_iff]
      exact Eventually.of_forall fun x ↦ by
        rw [(hPl.isUnitary x).adjoint_eq_inv g⁻¹, inv_inv]
    rw [← hconj_right, ← conjByAdjointHS_comp, ← conjByAdjointHS_comp, hBν_comm_right g]
  -- Each block `colMapAdj i ∘ B' ∘ colMap j` commutes with `directIntegralRep`, hence is diagonal!
  have hB'_diag (i j : ℕ) :
      ∃ (φ : X → ℂ) (hφ : Measurable φ) (hbd : ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂ν, ‖φ x‖ ≤ R),
        colMapAdj he ν i ∘L B' ∘L colMap he ν j = diagMulOp heF ν φ hφ hbd := by
    refine (mem_commutant_directIntegralRep_iff_diag hTypeI he ν π hπ_bm_ν
      hPl.isStronglyContinuous hPl.isIrreducibleUnitary (fun x y hxy ↦ hPl.not_isUnitarilyEquiv hxy)
      (colMapAdj he ν i ∘L B' ∘L colMap he ν j)).mp ?_
    let Sgen : Set (DirectIntegralL2 heF ν →L[ℂ] DirectIntegralL2 heF ν) :=
      Set.range fun g : G ↦ (directIntegralRep he ν π hπ_bm_ν g : _ →L[ℂ] _)
    have hstar : star Sgen ⊆ Sgen :=
      (isUnitary_directIntegralRep he ν π hπ_bm_ν hPl.isUnitary).star_range_subset
    rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin,
      Set.union_eq_left.mpr hstar, Set.mem_centralizer_iff]
    rintro _ ⟨g, rfl⟩
    change directIntegralRep he ν π hπ_bm_ν g ∘L (colMapAdj he ν i ∘L B' ∘L colMap he ν j) =
      (colMapAdj he ν i ∘L B' ∘L colMap he ν j) ∘L directIntegralRep he ν π hπ_bm_ν g
    calc directIntegralRep he ν π hπ_bm_ν g ∘L (colMapAdj he ν i ∘L B' ∘L colMap he ν j)
        = (directIntegralRep he ν π hπ_bm_ν g ∘L colMapAdj he ν i) ∘L B' ∘L colMap he ν j := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = (colMapAdj he ν i ∘L leftMulHS hPl ν g) ∘L B' ∘L colMap he ν j := by
          rw [hcolAdj_left g i]
      _ = colMapAdj he ν i ∘L (leftMulHS hPl ν g ∘L B') ∘L colMap he ν j := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = colMapAdj he ν i ∘L (B' ∘L leftMulHS hPl ν g) ∘L colMap he ν j := by
          rw [hB'_comm_left g]
      _ = colMapAdj he ν i ∘L B' ∘L (leftMulHS hPl ν g ∘L colMap he ν j) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = colMapAdj he ν i ∘L B' ∘L (colMap he ν j ∘L directIntegralRep he ν π hπ_bm_ν g) := by
          rw [hleft_col g j]
      _ = (colMapAdj he ν i ∘L B' ∘L colMap he ν j) ∘L directIntegralRep he ν π hπ_bm_ν g := by
          simp only [ContinuousLinearMap.comp_assoc]
  -- Deduce `B' ∘L L_ν = L_ν ∘L B'` via `op_eq_of_forall_inner_colMap`.
  have hB'_comm_L : B' ∘L L_ν = L_ν ∘L B' := by
    refine op_eq_of_forall_inner_colMap he ν (B' ∘L L_ν) (L_ν ∘L B') fun i j η ξ ↦ ?_
    obtain ⟨φ, hφ, hbd, hblock⟩ := hB'_diag i j
    have hD_comm : diagMulOp heF ν φ hφ hbd ∘L D_ν = D_ν ∘L diagMulOp heF ν φ hφ hbd :=
      diagMulOp_comm_decomposableOp heF ν φ hφ hbd _ hconj_bm
    have h1 : ⟪colMap he ν i η, (B' ∘L L_ν) (colMap he ν j ξ)⟫_ℂ =
        ⟪η, ((colMapAdj he ν i ∘L B' ∘L colMap he ν j) ∘L D_ν) ξ⟫_ℂ := by
      simp only [ContinuousLinearMap.comp_apply]
      have hLj := congrArg (fun f ↦ f ξ) (hL_col j)
      simp only [ContinuousLinearMap.comp_apply] at hLj
      rw [hLj, inner_colMap_eq]
    have h2 : ⟪colMap he ν i η, (L_ν ∘L B') (colMap he ν j ξ)⟫_ℂ =
        ⟪η, (D_ν ∘L (colMapAdj he ν i ∘L B' ∘L colMap he ν j)) ξ⟫_ℂ := by
      simp only [ContinuousLinearMap.comp_apply]
      rw [inner_colMap_eq]
      have hLi := congrArg (fun f ↦ f (B' (colMap he ν j ξ))) (hcolAdj_L i)
      simp only [ContinuousLinearMap.comp_apply] at hLi
      rw [hLi]
    rw [h1, h2, hblock, hD_comm]
  -- Conjugate back by `adjointHS` and `rwIso` to obtain `B ∘L R_μ = R_μ ∘L B`.
  have hBν_comm_Rν : B_ν ∘L R_ν = R_ν ∘L B_ν := by
    have h1 : conjByAdjointHS he ν (B_ν ∘L R_ν) = conjByAdjointHS he ν (R_ν ∘L B_ν) := by
      rw [conjByAdjointHS_comp, conjByAdjointHS_comp,
        conjByAdjointHS_decomposable_rightMul he ν S hSR_ν hSL_ν]
      exact hB'_comm_L
    have h2 := congrArg (conjByAdjointHS he ν) h1
    simpa only [conjByAdjointHS_involutive] using h2
  ext a
  change B (R_μ a) = R_μ (B a)
  refine rwIso.injective ?_
  have hrwR (b : HSSpace he μPl) : rwIso (R_μ b) = R_ν (rwIso b) :=
    reweightIso_decomposableOp he hw_meas hw_pos _ _ _ b
  have h1 := congrArg (fun f ↦ f (rwIso a)) hBν_comm_Rν
  change rwIso (B (rwIso.symm (R_ν (rwIso a)))) = R_ν (rwIso (B (rwIso.symm (rwIso a)))) at h1
  rw [← hrwR a, rwIso.symm_apply_apply, rwIso.symm_apply_apply] at h1
  rw [hrwR (B a), ← h1]

end DoubleCommutant

/-! ### Section 3: Kaplansky pairing on `A(G)` and isometric embedding of `B₁⊕` -/

section ArsacIsometry

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure]
  {X : Type w} [MeasurableSpace X] [StandardBorelSpace X] {μPl : Measure X}
  {H : X → Type v} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
  [∀ x, CompleteSpace (H x)]
  {e : ℕ → ∀ x : X, H x} {π : ∀ x : X, ContRepresentation ℂ G (H x)}

/-- Bounded linear functional on `CompletedProjectiveTensor ℂ (Lp ℂ 2 μ) (HilbertDual ℂ (Lp ℂ 2 μ))`
associated with a bounded operator `A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ`, sending
`ξ ⊗ₜ toDualEquiv η` to `⟪η, A ξ⟫_ℂ`. -/
private noncomputable def opPairingCLM (μ : Measure G)
    (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
      (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)) →L[ℂ] ℂ :=
  let toDual := ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ)
  let innerLM (ξ : Lp ℂ 2 μ) :
      ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ) →ₗ[ℂ] ℂ :=
    { toFun := fun η' ↦ ⟪toDual.symm η', A ξ⟫_ℂ
      map_add' := fun η₁' η₂' ↦ by
        rw [map_add, inner_add_left]
      map_smul' := fun c η' ↦ by
        simp only [RingHom.id_apply]
        rw [map_smulₛₗ, inner_smul_left]
        simp only [Complex.conj_conj, smul_eq_mul] }
  let innerBd (ξ : Lp ℂ 2 μ) (η' : ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)) :
      ‖innerLM ξ η'‖ ≤ (‖A‖ * ‖ξ‖) * ‖η'‖ := by
    change ‖⟪toDual.symm η', A ξ⟫_ℂ‖ ≤ ‖A‖ * ‖ξ‖ * ‖η'‖
    calc ‖⟪toDual.symm η', A ξ⟫_ℂ‖
        ≤ ‖toDual.symm η'‖ * ‖A ξ‖ := norm_inner_le_norm _ _
      _ = ‖η'‖ * ‖A ξ‖ := by rw [toDual.symm.norm_map]
      _ ≤ ‖η'‖ * (‖A‖ * ‖ξ‖) := mul_le_mul_of_nonneg_left (A.le_opNorm ξ) (norm_nonneg _)
      _ = ‖A‖ * ‖ξ‖ * ‖η'‖ := by ring
  let B : Lp ℂ 2 μ →L[ℂ] ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun ξ ↦ LinearMap.mkContinuous (innerLM ξ) (‖A‖ * ‖ξ‖) (innerBd ξ)
        map_add' := fun ξ₁ ξ₂ ↦ ContinuousLinearMap.ext fun η' ↦ by
          change ⟪toDual.symm η', A (ξ₁ + ξ₂)⟫_ℂ =
            ⟪toDual.symm η', A ξ₁⟫_ℂ + ⟪toDual.symm η', A ξ₂⟫_ℂ
          rw [map_add, inner_add_right]
        map_smul' := fun c ξ ↦ ContinuousLinearMap.ext fun η' ↦ by
          change ⟪toDual.symm η', A (c • ξ)⟫_ℂ = c * ⟪toDual.symm η', A ξ⟫_ℂ
          rw [map_smul, inner_smul_right] }
      ‖A‖ fun ξ ↦
        LinearMap.mkContinuous_norm_le (innerLM ξ)
          (mul_nonneg (norm_nonneg A) (norm_nonneg ξ)) (innerBd ξ)
  TauCeti.CompletedProjectiveTensor.liftIsometry ℂ (Lp ℂ 2 μ)
    (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)) ℂ B

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] in
private lemma norm_opPairingCLM_le (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    ‖opPairingCLM μ A‖ ≤ ‖A‖ := by
  rw [opPairingCLM, LinearIsometryEquiv.norm_map]
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] in
private lemma opPairingCLM_tmul (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (ξ η : Lp ℂ 2 μ) :
    opPairingCLM μ A (TauCeti.CompletedProjectiveTensor.tmulL ξ
      (ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ) η)) = ⟪η, A ξ⟫_ℂ := by
  rw [opPairingCLM, TauCeti.CompletedProjectiveTensor.tmulL_apply,
    TauCeti.CompletedProjectiveTensor.liftIsometry_coe,
    TauCeti.ProjectiveTensor.liftIsometry_apply_tmul]
  change ⟪(ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ)).symm
    (ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ) η), A ξ⟫_ℂ = ⟪η, A ξ⟫_ℂ
  rw [LinearIsometryEquiv.symm_apply_apply]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] in
private lemma opPairingCLM_zero (z : TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
    (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) :
    opPairingCLM μ (0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) z = 0 := by
  have heq : opPairingCLM μ (0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = 0 := by
    refine TauCeti.CompletedProjectiveTensor.continuousLinearMap_ext fun ξ η' ↦ ?_
    obtain ⟨η, rfl⟩ := (ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ)).surjective η'
    rw [← TauCeti.CompletedProjectiveTensor.tmulL_apply, opPairingCLM_tmul]
    simp
  rw [heq]; rfl

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] in
private lemma opPairingCLM_add (A B : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (z : TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
      (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) :
    opPairingCLM μ (A + B) z = opPairingCLM μ A z + opPairingCLM μ B z := by
  have heq : opPairingCLM μ (A + B) = opPairingCLM μ A + opPairingCLM μ B := by
    refine TauCeti.CompletedProjectiveTensor.continuousLinearMap_ext fun ξ η' ↦ ?_
    obtain ⟨η, rfl⟩ := (ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ)).surjective η'
    simp only [← TauCeti.CompletedProjectiveTensor.tmulL_apply, add_apply,
      opPairingCLM_tmul, inner_add_right]
  rw [heq]; rfl

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] [μ.IsHaarMeasure] in
private lemma opPairingCLM_smul (c : ℂ) (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (z : TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
      (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) :
    opPairingCLM μ (c • A) z = c * opPairingCLM μ A z := by
  have heq : opPairingCLM μ (c • A) = c • opPairingCLM μ A := by
    refine TauCeti.CompletedProjectiveTensor.continuousLinearMap_ext fun ξ η' ↦ ?_
    obtain ⟨η, rfl⟩ := (ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ)).surjective η'
    simp only [← TauCeti.CompletedProjectiveTensor.tmulL_apply, smul_apply,
      opPairingCLM_tmul, inner_smul_right, smul_eq_mul]
  rw [heq]; rfl

private lemma opPairingCLM_leftRegular (g : G)
    (z : TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
      (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) :
    opPairingCLM μ (μ.leftRegular ℂ ℂ 2 g) z = fourierCoeffMap μ z g := by
  let evalG : C₀(G, ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ f g
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun f ↦ by rw [one_mul]; exact f.norm_coe_le_norm g
  have heq : opPairingCLM μ (μ.leftRegular ℂ ℂ 2 g) = evalG.comp (fourierCoeffMap μ) := by
    refine TauCeti.CompletedProjectiveTensor.continuousLinearMap_ext fun ξ η' ↦ ?_
    obtain ⟨η, rfl⟩ := (ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ)).surjective η'
    rw [← TauCeti.CompletedProjectiveTensor.tmulL_apply, opPairingCLM_tmul,
      ContinuousLinearMap.comp_apply]
    change ⟪η, μ.leftRegular ℂ ℂ 2 g ξ⟫_ℂ = fourierCoeffMap μ _ g
    rw [fourierCoeffMap_tmul]
  exact congrArg (fun f ↦ f z) heq

/-- The unital `ℂ`-star subalgebra of `B(L²(G, μ))` spanned by `λ(g)` (`g : G`). -/
private noncomputable def leftRegularStarSubalgebra (μ : Measure G) [μ.IsHaarMeasure] :
    StarSubalgebra ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  let L : G → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := fun g ↦ μ.leftRegular ℂ ℂ 2 g
  let M : Submodule ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := Submodule.span ℂ (Set.range L)
  { carrier := M
    add_mem' := fun {a b} ha hb ↦ M.add_mem ha hb
    one_mem' := Submodule.subset_span ⟨1, by
      change (μ.leftRegular ℂ ℂ 2 1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = 1
      rw [map_one]⟩
    mul_mem' := fun {a b} ha hb ↦ by
      refine Submodule.span_induction (p := fun x _ ↦ x * b ∈ M) ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨g, rfl⟩
        refine Submodule.span_induction (p := fun y _ ↦ L g * y ∈ M) ?_ ?_ ?_ ?_ hb
        · rintro _ ⟨h, rfl⟩
          exact Submodule.subset_span ⟨g * h, by simp [L, map_mul]⟩
        · simp [M.zero_mem]
        · intro x y _ _ hx hy; rw [mul_add]; exact M.add_mem hx hy
        · intro c x _ hx; rw [mul_smul_comm]; exact M.smul_mem c hx
      · simp [M.zero_mem]
      · intro x y _ _ hx hy; rw [add_mul]; exact M.add_mem hx hy
      · intro c x _ hx; rw [smul_mul_assoc]; exact M.smul_mem c hx
    algebraMap_mem' := fun c ↦ by
      have h1 : (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ∈ M := Submodule.subset_span ⟨1, by
        change (μ.leftRegular ℂ ℂ 2 1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = 1
        rw [map_one]⟩
      rw [Algebra.algebraMap_eq_smul_one]
      exact M.smul_mem c h1
    star_mem' := fun {a} ha ↦ by
      refine Submodule.span_induction (p := fun x _ ↦ star x ∈ M) ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨g, rfl⟩
        exact Submodule.subset_span ⟨g⁻¹, by
          change L g⁻¹ = (L g).adjoint
          exact ((μ.isUnitary_leftRegular).adjoint_eq_inv g).symm⟩
      · simp [M.zero_mem]
      · intro x y _ _ hx hy; rw [star_add]; exact M.add_mem hx hy
      · intro c x _ hx; rw [star_smul]; exact M.smul_mem (star c) hx }

/-- **Kaplansky pairing bound**: any contraction `T` in the double commutant of the left regular
representation `λ(G)` vanishes on `ker (fourierCoeffMap μ)` under `opPairingCLM μ T`, hence
satisfies `‖opPairingCLM μ T z‖ ≤ ‖FourierAlgebra.mkQuotient z‖`. -/
private lemma norm_opPairingCLM_le_norm_mkQuotient
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hT_comm : T ∈ (Set.range fun g : G ↦
      (μ.leftRegular ℂ ℂ 2 g : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).centralizer.centralizer)
    (hT_norm : ‖T‖ ≤ 1)
    (z : TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
      (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) :
    ‖opPairingCLM μ T z‖ ≤ ‖FourierAlgebra.mkQuotient z‖ := by
  let S := leftRegularStarSubalgebra μ
  have hT_S : T ∈ (S : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).centralizer.centralizer := by
    rw [Set.mem_centralizer_iff]
    intro B hB
    refine hT_comm B ?_
    rw [Set.mem_centralizer_iff]
    rintro _ ⟨g, rfl⟩
    exact hB _ (Submodule.subset_span ⟨g, rfl⟩)
  -- Apply Kaplansky density theorem on the unit ball of `S''`.
  have hmem_clos : ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
      (Lp ℂ 2 μ) (Lp ℂ 2 μ) T ∈
      closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
        (Lp ℂ 2 μ) (Lp ℂ 2 μ) '' {A | A ∈ S ∧ ‖A‖ ≤ 1}) := by
    rw [S.closure_unitBall_eq_unitBall_double_centralizer]
    exact ⟨T, ⟨hT_S, hT_norm⟩, rfl⟩
  obtain ⟨l, hl, hlS, hlim⟩ :=
    ContinuousLinearMap.toPointwiseConvergenceCLM_mem_closure_image_iff.mp hmem_clos
  -- For any `w : CompletedProjectiveTensor`, `opPairingCLM μ A w → opPairingCLM μ T w` along `l`.
  have hlim_proj (u : TauCeti.ProjectiveTensor ℂ (Lp ℂ 2 μ)
      (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) :
      Tendsto (fun A ↦ opPairingCLM μ A (u : TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
        (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)))) l
        (𝓝 (opPairingCLM μ T u)) := by
    rcases u with ⟨t⟩
    induction t using TensorProduct.inductionOn with
    | tmul ξ η' =>
      obtain ⟨η, rfl⟩ := (ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ)).surjective η'
      have htmul : ∀ A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
          opPairingCLM μ A ((⟨ξ ⊗ₜ[ℂ] ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ) η⟩ :
            TauCeti.ProjectiveTensor ℂ (Lp ℂ 2 μ)
              (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) :
            TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
              (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) = ⟪η, A ξ⟫_ℂ := fun A ↦ by
        rw [← TauCeti.CompletedProjectiveTensor.tmulL_apply, opPairingCLM_tmul]
      simp_rw [htmul]
      exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp (hlim ξ)
    | add t₁ t₂ h₁ h₂ =>
      have hadd_mk :
          (⟨t₁ + t₂⟩ : TauCeti.ProjectiveTensor ℂ (Lp ℂ 2 μ)
            (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) = ⟨t₁⟩ + ⟨t₂⟩ := by
        apply (TauCeti.ProjectiveTensor.addEquiv ℂ (Lp ℂ 2 μ)
          (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))).injective
        rw [map_add, TauCeti.ProjectiveTensor.addEquiv_apply,
          TauCeti.ProjectiveTensor.addEquiv_apply,
          TauCeti.ProjectiveTensor.addEquiv_apply]
      have hadd : ((⟨t₁ + t₂⟩ : TauCeti.ProjectiveTensor ℂ (Lp ℂ 2 μ)
          (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) :
          TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
            (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) =
          ((⟨t₁⟩ : TauCeti.ProjectiveTensor ℂ (Lp ℂ 2 μ)
            (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) : _) +
          ((⟨t₂⟩ : TauCeti.ProjectiveTensor ℂ (Lp ℂ 2 μ)
            (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) : _) := by
        rw [hadd_mk, UniformSpace.Completion.coe_add]
      simp_rw [hadd, map_add]
      exact h₁.add h₂
  have hlim_all (w : TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
      (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) :
      Tendsto (fun A ↦ opPairingCLM μ A w) l (𝓝 (opPairingCLM μ T w)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε3 : 0 < ε / 3 := by linarith
    have hdense : DenseRange
        (UniformSpace.Completion.coe' : TauCeti.ProjectiveTensor ℂ (Lp ℂ 2 μ)
          (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)) →
          TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
            (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) :=
      UniformSpace.Completion.denseRange_coe
    obtain ⟨u, hu⟩ := Metric.mem_closure_range_iff.mp (hdense w) (ε / 3) hε3
    have hu_norm : ‖w - (u : TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
        (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)))‖ < ε / 3 := by
      rwa [dist_eq_norm] at hu
    have hev_u := (Metric.tendsto_nhds.mp (hlim_proj u)) (ε / 3) hε3
    filter_upwards [hlS, hev_u] with A ⟨_, hA_norm⟩ hAu
    rw [dist_eq_norm] at hAu ⊢
    have hdecomp : opPairingCLM μ A w - opPairingCLM μ T w =
        opPairingCLM μ A (w - u) + (opPairingCLM μ A u - opPairingCLM μ T u) -
          opPairingCLM μ T (w - u) := by
      rw [map_sub, map_sub]; ring
    rw [hdecomp]
    have h1 : ‖opPairingCLM μ A (w - u)‖ ≤ ‖w - u‖ := by
      calc ‖opPairingCLM μ A (w - u)‖
          ≤ ‖opPairingCLM μ A‖ * ‖w - u‖ := (opPairingCLM μ A).le_opNorm _
        _ ≤ 1 * ‖w - u‖ := mul_le_mul_of_nonneg_right
            ((norm_opPairingCLM_le A).trans hA_norm) (norm_nonneg _)
        _ = ‖w - u‖ := one_mul _
    have h2 : ‖opPairingCLM μ T (w - u)‖ ≤ ‖w - u‖ := by
      calc ‖opPairingCLM μ T (w - u)‖
          ≤ ‖opPairingCLM μ T‖ * ‖w - u‖ := (opPairingCLM μ T).le_opNorm _
        _ ≤ 1 * ‖w - u‖ := mul_le_mul_of_nonneg_right
            ((norm_opPairingCLM_le T).trans hT_norm) (norm_nonneg _)
        _ = ‖w - u‖ := one_mul _
    have htri1 := norm_sub_le
      (opPairingCLM μ A (w - u) + (opPairingCLM μ A u - opPairingCLM μ T u))
      (opPairingCLM μ T (w - u))
    have htri2 := norm_add_le
      (opPairingCLM μ A (w - u)) (opPairingCLM μ A u - opPairingCLM μ T u)
    linarith
  -- Any `k` with `fourierCoeffMap μ k = 0` satisfies `opPairingCLM μ T k = 0`.
  have hker_zero (k : TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
      (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ))) (hk : fourierCoeffMap μ k = 0) :
      opPairingCLM μ T k = 0 := by
    have hA_zero (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hA : A ∈ S) : opPairingCLM μ A k = 0 := by
      refine Submodule.span_induction (p := fun X _ ↦ opPairingCLM μ X k = 0) ?_ ?_ ?_ ?_ hA
      · rintro _ ⟨g, rfl⟩
        rw [opPairingCLM_leftRegular, hk]; rfl
      · exact opPairingCLM_zero k
      · intro X Y _ _ hX hY; rw [opPairingCLM_add, hX, hY, add_zero]
      · intro c X _ hX; rw [opPairingCLM_smul, hX, mul_zero]
    have hev_zero : ∀ᶠ A in l, opPairingCLM μ A k = 0 :=
      hlS.mono fun A ⟨hAS, _⟩ ↦ hA_zero A hAS
    have hlim0 : Tendsto (fun A ↦ opPairingCLM μ A k) l (𝓝 0) :=
      tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm)
    exact tendsto_nhds_unique (hlim_all k) hlim0
  -- Conclude `‖opPairingCLM μ T z‖ ≤ ‖FourierAlgebra.mkQuotient z‖` by `ε`-approximation.
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let q := FourierAlgebra.quotientIsometryEquiv (FourierAlgebra.mkQuotient z)
  obtain ⟨y, hy_mk, hy_lt⟩ := Submodule.Quotient.norm_mk_lt q hε
  have hy_norm : ‖y‖ < ‖FourierAlgebra.mkQuotient z‖ + ε := by
    have hq_norm : ‖q‖ = ‖FourierAlgebra.mkQuotient z‖ :=
      FourierAlgebra.quotientIsometryEquiv.norm_map _
    rwa [hq_norm] at hy_lt
  have hdiff_ker : fourierCoeffMap μ (z - y) = 0 := by
    have hmk_eq : (Submodule.Quotient.mk y :
        TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
          (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)) ⧸
            LinearMap.ker (fourierCoeffMap μ).toLinearMap) =
        Submodule.Quotient.mk z :=
      hy_mk.trans (FourierAlgebra.quotientIsometryEquiv_mkQuotient z)
    rw [Submodule.Quotient.eq, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmk_eq
    rw [map_sub, sub_eq_zero]
    exact (sub_eq_zero.mp (by simpa only [ContinuousLinearMap.coe_coe, map_sub] using hmk_eq)).symm
  have heq_zy : opPairingCLM μ T z = opPairingCLM μ T y := by
    have h := hker_zero (z - y) hdiff_ker
    rw [map_sub, sub_eq_zero] at h
    exact h
  rw [heq_zy]
  calc ‖opPairingCLM μ T y‖
      ≤ ‖opPairingCLM μ T‖ * ‖y‖ := (opPairingCLM μ T).le_opNorm y
    _ ≤ 1 * ‖y‖ :=
        mul_le_mul_of_nonneg_right ((norm_opPairingCLM_le T).trans hT_norm) (norm_nonneg _)
    _ = ‖y‖ := one_mul _
    _ ≤ ‖FourierAlgebra.mkQuotient z‖ + ε := hy_norm.le

/-- **Arsac's isometric embedding** $\Psi : \mathcal{B}^\oplus_1(\widehat{G}, \mu_{\mathrm{Pl}})
\hookrightarrow \mathrm{A}(G)$: for any measurable integrable trace-class field `F`, there exists
`u : FourierAlgebra G μ` with `u g = ∫ x, Tr(F(x) π_x(g)*) ∂μPl` for all `g : G` and
`‖u‖ = ∫ x, ‖F x‖ ∂μPl`. -/
theorem arsac_inverseFourier_isometric_exists
    [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (hTypeI : IsTypeIGroup G)
    (hPl : IsPlancherelDual μ μPl e π)
    (F : ∀ x : X, OperatorIdeal.TraceClassEnd (H x))
    (hF_meas : WeaklyAEMeasurable e μPl (fun x ↦ (F x).toContinuousLinearMap))
    (hF_int : Integrable (fun x : X ↦ ‖F x‖) μPl) :
    ∃ u : FourierAlgebra G μ,
      (∀ g : G, u g = ∫ x : X, TauCeti.traceClassTraceCLM ℂ (H x)
        (OperatorIdeal.mulRightCLM (π x g).adjoint (F x)) ∂μPl) ∧
      ‖u‖ = ∫ x : X, ‖F x‖ ∂μPl := by
  let he := hPl.isFundamentalMeasurableSeq
  let U := plancherelEquiv hTypeI hPl
  -- Factor `F x = (opOfHSMatrix sB x)† ∘L opOfHSMatrix sA x` with `∫ ‖sA‖² = ∫ ‖sB‖² = ∫ ‖F‖`.
  obtain ⟨sA, sB, hsA, hsB, hF_eq, hA_int, hB_int⟩ :=
    exists_hsSections_of_traceClassField he hF_meas hF_int
  let ξ : Lp ℂ 2 μ := U.symm (DirectIntegralL2.mk (hsBasis he) μPl sA hsA)
  let η : Lp ℂ 2 μ := U.symm (DirectIntegralL2.mk (hsBasis he) μPl sB hsB)
  let u : FourierAlgebra G μ := FourierAlgebra.coeff μ (invLp μ ξ) (invLp μ η)
  have hu_eq (g : G) : u g = ∫ x : X, TauCeti.traceClassTraceCLM ℂ (H x)
      (OperatorIdeal.mulRightCLM (π x g).adjoint (F x)) ∂μPl := by
    rw [coeff_invLp_eq_integral_traceClassOfHSProd μ hTypeI hPl hsA hsB g]
    exact integral_congr_ae (hF_eq.mono fun x hx ↦ by dsimp only; rw [hx])
  have hnorm_le : ‖u‖ ≤ ∫ x : X, ‖F x‖ ∂μPl := by
    have hξ : ‖invLp μ ξ‖ = Real.sqrt (∫ x : X, ‖F x‖ ∂μPl) := by
      rw [(invLp μ).norm_map, U.symm.norm_map, norm_mk, hA_int]
    have hη : ‖invLp μ η‖ = Real.sqrt (∫ x : X, ‖F x‖ ∂μPl) := by
      rw [(invLp μ).norm_map, U.symm.norm_map, norm_mk, hB_int]
    calc ‖u‖
        ≤ ‖invLp μ ξ‖ * ‖invLp μ η‖ := FourierAlgebra.norm_coeff_le _ _
      _ = Real.sqrt (∫ x : X, ‖F x‖ ∂μPl) * Real.sqrt (∫ x : X, ‖F x‖ ∂μPl) := by rw [hξ, hη]
      _ = ∫ x : X, ‖F x‖ ∂μPl := Real.mul_self_sqrt (integral_nonneg fun _ ↦ norm_nonneg _)
  -- Lower bound `∫ ‖F x‖ ∂μPl ≤ ‖u‖` via measurable contractive polar approximants + Kaplansky.
  obtain ⟨S, hS_norm, hS_meas, hS_tendsto⟩ :=
    exists_contractive_polar_approx he hF_meas hF_int
  have hbound_k (k : ℕ) :
      ‖∫ x : X, TauCeti.traceClassTraceCLM ℂ (H x)
        (OperatorIdeal.mulRightCLM (S k x) (F x)) ∂μPl‖ ≤ ‖u‖ := by
    let hSR := isBoundedMeasurableOpField_rightMulHSFiber he μPl
      ⟨1, zero_le_one, hS_norm k⟩ (hS_meas k)
    let R_k : HSSpace he μPl →L[ℂ] HSSpace he μPl :=
      decomposableOp (hsBasis he) μPl (fun x ↦ rightMulHSFiber he x (S k x)) hSR
    have hRk_norm : ‖R_k‖ ≤ 1 :=
      norm_decomposableOp_le (hsBasis he) μPl _ hSR zero_le_one
        (Eventually.of_forall fun x ↦ (norm_rightMulHSFiber_le he x (S k x)).trans (hS_norm k x))
    have hRk_dc : R_k ∈ (Set.range fun g : G ↦ rightMulHS hPl μPl g).centralizer.centralizer :=
      decomposableOp_rightMulHSFiber_mem_doubleCommutant hTypeI hPl (S k) (hS_norm k) (hS_meas k)
    -- Conjugate `R_k` to `Lp ℂ 2 μ` via `V := invLp μ ∘ U.symm`.
    let V : HSSpace he μPl ≃ₗᵢ[ℂ] Lp ℂ 2 μ := U.symm.trans (invLp μ)
    let T_k : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
      V.toLinearIsometry.toContinuousLinearMap ∘L R_k ∘L
        V.symm.toLinearIsometry.toContinuousLinearMap
    have hTk_norm : ‖T_k‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound T_k zero_le_one fun v ↦ ?_
      rw [one_mul]
      change ‖V (R_k (V.symm v))‖ ≤ ‖v‖
      rw [V.norm_map]
      calc ‖R_k (V.symm v)‖
          ≤ ‖R_k‖ * ‖V.symm v‖ := R_k.le_opNorm _
        _ ≤ 1 * ‖v‖ := by
            rw [V.symm.norm_map]
            exact mul_le_mul_of_nonneg_right hRk_norm (norm_nonneg _)
        _ = ‖v‖ := one_mul _
    have hV_conj_right (g : G) (a : HSSpace he μPl) :
        V (rightMulHS hPl μPl g a) = μ.leftRegular ℂ ℂ 2 g (V a) := by
      change invLp μ (U.symm (rightMulHS hPl μPl g a)) =
        μ.leftRegular ℂ ℂ 2 g (invLp μ (U.symm a))
      have h1 : U.symm (rightMulHS hPl μPl g a) = rightRegularRep μ g (U.symm a) :=
        U.injective (by
          rw [U.apply_symm_apply, plancherelEquiv_rightRegularRep, U.apply_symm_apply])
      rw [h1, invLp_rightRegularRep]
    have hTk_dc : T_k ∈ (Set.range fun g : G ↦
        (μ.leftRegular ℂ ℂ 2 g : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).centralizer.centralizer := by
      rw [Set.mem_centralizer_iff]
      intro B hB
      let B_hs : HSSpace he μPl →L[ℂ] HSSpace he μPl :=
        V.symm.toLinearIsometry.toContinuousLinearMap ∘L B ∘L
          V.toLinearIsometry.toContinuousLinearMap
      have hBhs_comm : B_hs ∈ (Set.range fun g : G ↦ rightMulHS hPl μPl g).centralizer := by
        rw [Set.mem_centralizer_iff]
        rintro _ ⟨g, rfl⟩
        have hBg : (μ.leftRegular ℂ ℂ 2 g : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) * B =
            B * (μ.leftRegular ℂ ℂ 2 g : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := hB _ ⟨g, rfl⟩
        refine ContinuousLinearMap.ext fun a ↦ ?_
        change rightMulHS hPl μPl g (V.symm (B (V a))) =
          V.symm (B (V (rightMulHS hPl μPl g a)))
        refine V.injective ?_
        rw [hV_conj_right g, V.apply_symm_apply, V.apply_symm_apply, hV_conj_right g]
        exact congrArg (fun f : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ f (V a)) hBg
      have hcomm_hs : B_hs * R_k = R_k * B_hs := hRk_dc B_hs hBhs_comm
      refine ContinuousLinearMap.ext fun v ↦ ?_
      change B (V (R_k (V.symm v))) = V (R_k (V.symm (B v)))
      refine V.symm.injective ?_
      have h1 := congrArg (fun f : HSSpace he μPl →L[ℂ] HSSpace he μPl ↦ f (V.symm v)) hcomm_hs
      change V.symm (B (V (R_k (V.symm v)))) = R_k (V.symm (B (V (V.symm v)))) at h1
      simpa only [V.apply_symm_apply, V.symm_apply_apply] using h1
    let z₀ : TauCeti.CompletedProjectiveTensor ℂ (Lp ℂ 2 μ)
        (ContinuousLinearMap.HilbertDual ℂ (Lp ℂ 2 μ)) :=
      TauCeti.CompletedProjectiveTensor.tmulL (invLp μ ξ)
        (ContinuousLinearMap.HilbertDual.toDualEquiv ℂ (Lp ℂ 2 μ) (invLp μ η))
    have hz₀_val : opPairingCLM μ T_k z₀ =
        ∫ x : X, TauCeti.traceClassTraceCLM ℂ (H x)
          (OperatorIdeal.mulRightCLM (S k x) (F x)) ∂μPl := by
      rw [opPairingCLM_tmul]
      change ⟪V (DirectIntegralL2.mk (hsBasis he) μPl sB hsB),
        V (R_k (V.symm (V (DirectIntegralL2.mk (hsBasis he) μPl sA hsA))))⟫_ℂ = _
      rw [V.symm_apply_apply, V.inner_map_map, decomposableOp_mk, inner_mk_mk]
      refine integral_congr_ae (hF_eq.mono fun x hx ↦ ?_)
      dsimp only
      rw [← hx, traceClassTraceCLM_mulRight_traceClassOfHSProd he x (S k x) (sA x) (sB x)]
    have huz₀ : FourierAlgebra.mkQuotient z₀ = u := by
      refine FourierAlgebra.ext (ZeroAtInftyContinuousMap.ext fun g ↦ ?_)
      change (FourierAlgebra.mkQuotient z₀).toC0 g = u g
      rw [FourierAlgebra.toC0_mkQuotient, fourierCoeffMap_tmul, FourierAlgebra.coeff_apply]
    rw [← hz₀_val, ← huz₀]
    exact norm_opPairingCLM_le_norm_mkQuotient hTk_dc hTk_norm z₀
  have hnorm_ge : ∫ x : X, ‖F x‖ ∂μPl ≤ ‖u‖ := by
    have hnorm_lim : Tendsto (fun k ↦
        ‖∫ x : X, TauCeti.traceClassTraceCLM ℂ (H x)
          (OperatorIdeal.mulRightCLM (S k x) (F x)) ∂μPl‖)
        atTop (𝓝 ‖((∫ x : X, ‖F x‖ ∂μPl : ℝ) : ℂ)‖) := hS_tendsto.norm
    have hle := le_of_tendsto hnorm_lim (Eventually.of_forall hbound_k)
    rwa [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hle
  exact ⟨u, hu_eq, le_antisymm hnorm_le hnorm_ge⟩

/-- **Injectivity of `Ψ` up to `μPl`-a.e. equality**: if a measurable integrable trace-class field
`F` has vanishing inverse Fourier transform `Ψ(F) = 0`, then `F x = 0` for `μPl`-a.e. `x`. -/
theorem traceClassField_ae_eq_zero_of_inverseFourier_eq_zero
    [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (hTypeI : IsTypeIGroup G)
    (hPl : IsPlancherelDual μ μPl e π)
    {F : ∀ x : X, OperatorIdeal.TraceClassEnd (H x)}
    (hF_meas : WeaklyAEMeasurable e μPl (fun x ↦ (F x).toContinuousLinearMap))
    (hF_int : Integrable (fun x : X ↦ ‖F x‖) μPl)
    (hzero : ∀ g : G, ∫ x : X, TauCeti.traceClassTraceCLM ℂ (H x)
      (OperatorIdeal.mulRightCLM (π x g).adjoint (F x)) ∂μPl = 0) :
    ∀ᵐ x : X ∂μPl, F x = 0 := by
  obtain ⟨u, hu_eq, hu_norm⟩ := arsac_inverseFourier_isometric_exists hTypeI hPl F hF_meas hF_int
  have hu0 : u = 0 := FourierAlgebra.ext (ZeroAtInftyContinuousMap.ext fun g ↦ by
    change u g = 0; rw [hu_eq g, hzero g])
  have hint0 : ∫ x : X, ‖F x‖ ∂μPl = 0 := by rw [← hu_norm, hu0, norm_zero]
  have hae0 : (fun x : X ↦ ‖F x‖) =ᵐ[μPl] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hF_int).mp hint0
  exact hae0.mono fun x hx ↦ norm_eq_zero.mp hx

/-! ### Section 4: Surjectivity of `Ψ` onto `FourierAlgebra G μ` -/

/-- **Surjectivity of Arsac's inverse Fourier transform**: every `u : FourierAlgebra G μ` arises as
`u g = ∫ x, Tr(F(x) π_x(g)*) ∂μPl` for a measurable integrable trace-class field `F` with
`∫ x, ‖F x‖ ∂μPl = ‖u‖`. -/
theorem arsac_inverseFourier_surjective
    [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (hTypeI : IsTypeIGroup G)
    (hPl : IsPlancherelDual μ μPl e π)
    (u : FourierAlgebra G μ) :
    ∃ F : ∀ x : X, OperatorIdeal.TraceClassEnd (H x),
      WeaklyAEMeasurable e μPl (fun x ↦ (F x).toContinuousLinearMap) ∧
      Integrable (fun x : X ↦ ‖F x‖) μPl ∧
      (∀ g : G, u g = ∫ x : X, TauCeti.traceClassTraceCLM ℂ (H x)
        (OperatorIdeal.mulRightCLM (π x g).adjoint (F x)) ∂μPl) ∧
      (∫ x : X, ‖F x‖ ∂μPl) = ‖u‖ := by
  let he := hPl.isFundamentalMeasurableSeq
  let U := plancherelEquiv hTypeI hPl
  -- The image of `Ψ` is a `ℂ`-submodule of `FourierAlgebra G μ` containing all `coeff μ ξ η`.
  let inImg (v : FourierAlgebra G μ) : Prop :=
    ∃ F : ∀ x : X, OperatorIdeal.TraceClassEnd (H x),
      WeaklyAEMeasurable e μPl (fun x ↦ (F x).toContinuousLinearMap) ∧
      Integrable (fun x : X ↦ ‖F x‖) μPl ∧
      ∀ g : G, v g = ∫ x : X, TauCeti.traceClassTraceCLM ℂ (H x)
        (OperatorIdeal.mulRightCLM (π x g).adjoint (F x)) ∂μPl
  have hinImg_zero : inImg 0 :=
    ⟨fun _ ↦ 0, WeaklyAEMeasurable.zero, by simp, fun g ↦ by
      change (0 : ℂ) = _; simp⟩
  have hinImg_add {v₁ v₂ : FourierAlgebra G μ} (h₁ : inImg v₁) (h₂ : inImg v₂) :
      inImg (v₁ + v₂) := by
    rcases h₁ with ⟨F₁, hF₁_m, hF₁_i, hF₁_eq⟩
    rcases h₂ with ⟨F₂, hF₂_m, hF₂_i, hF₂_eq⟩
    refine ⟨fun x ↦ F₁ x + F₂ x, ?_, ?_, fun g ↦ ?_⟩
    · rw [weaklyAEMeasurable_iff]
      intro i j
      have heq : (fun x : X ↦ ⟪e i x, (F₁ x + F₂ x).toContinuousLinearMap (e j x)⟫_ℂ) =
          fun x ↦ ⟪e i x, (F₁ x).toContinuousLinearMap (e j x)⟫_ℂ +
            ⟪e i x, (F₂ x).toContinuousLinearMap (e j x)⟫_ℂ := by
        funext x
        change ⟪e i x, ((F₁ x).toContinuousLinearMap + (F₂ x).toContinuousLinearMap) (e j x)⟫_ℂ = _
        rw [add_apply, inner_add_right]
      rw [heq]
      exact ((weaklyAEMeasurable_iff.mp hF₁_m) i j).add ((weaklyAEMeasurable_iff.mp hF₂_m) i j)
    · have hmeas : WeaklyAEMeasurable e μPl (fun x ↦ (F₁ x + F₂ x).toContinuousLinearMap) := by
        rw [weaklyAEMeasurable_iff]
        intro i j
        have heq : (fun x : X ↦ ⟪e i x, (F₁ x + F₂ x).toContinuousLinearMap (e j x)⟫_ℂ) =
            fun x ↦ ⟪e i x, (F₁ x).toContinuousLinearMap (e j x)⟫_ℂ +
              ⟪e i x, (F₂ x).toContinuousLinearMap (e j x)⟫_ℂ := by
          funext x
          change ⟪e i x, ((F₁ x).toContinuousLinearMap +
            (F₂ x).toContinuousLinearMap) (e j x)⟫_ℂ = _
          rw [add_apply, inner_add_right]
        rw [heq]
        exact ((weaklyAEMeasurable_iff.mp hF₁_m) i j).add ((weaklyAEMeasurable_iff.mp hF₂_m) i j)
      refine (hF₁_i.add hF₂_i).mono' (aestronglyMeasurable_norm_traceClass he hmeas)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_add_le (F₁ x) (F₂ x)
    · have hint_tr (F : ∀ x : X, OperatorIdeal.TraceClassEnd (H x))
          (hFm : WeaklyAEMeasurable e μPl (fun x ↦ (F x).toContinuousLinearMap))
          (hFi : Integrable (fun x : X ↦ ‖F x‖) μPl) :
          Integrable (fun x : X ↦ TauCeti.traceClassTraceCLM ℂ (H x)
            (OperatorIdeal.mulRightCLM (π x g).adjoint (F x))) μPl := by
        have htr_meas : AEStronglyMeasurable (fun x : X ↦
            TauCeti.traceClassTraceCLM ℂ (H x)
              (OperatorIdeal.mulRightCLM (π x g).adjoint (F x))) μPl := by
          have heq : (fun x : X ↦ TauCeti.traceClassTraceCLM ℂ (H x)
                (OperatorIdeal.mulRightCLM (π x g).adjoint (F x))) =
              fun x : X ↦ ((F x).toContinuousLinearMap ∘L (π x g).adjoint).operatorTrace :=
            funext fun x ↦ by
              rw [TauCeti.traceClassTraceCLM_apply, OperatorIdeal.toContinuousLinearMap_mulRightCLM]
          rw [heq]
          exact aestronglyMeasurable_operatorTrace he
            (fun x ↦ by
              simpa only [OperatorIdeal.toContinuousLinearMap_mulRightCLM] using
                (OperatorIdeal.mulRightCLM (π x g).adjoint (F x)).mem_finiteSubmodule)
            (hFm.comp he ((weaklyAEMeasurable_iff.mpr fun i j ↦
              ((hPl.isBoundedMeasurableOpField g).1 (e j)
                (he.isMeasurableSection_apply j) i).aestronglyMeasurable).adjoint))
        refine hFi.mono' htr_meas (Eventually.of_forall fun x ↦ ?_)
        calc ‖TauCeti.traceClassTraceCLM ℂ (H x) (OperatorIdeal.mulRightCLM (π x g).adjoint (F x))‖
            ≤ ‖TauCeti.traceClassTraceCLM ℂ (H x)‖ *
                ‖OperatorIdeal.mulRightCLM (π x g).adjoint (F x)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * (‖(π x g).adjoint‖ * ‖F x‖) := by
              refine mul_le_mul TauCeti.norm_traceClassTraceCLM_le ?_ (norm_nonneg _) zero_le_one
              exact ((OperatorIdeal.mulRightCLM (π x g).adjoint).le_opNorm (F x)).trans
                (mul_le_mul_of_nonneg_right (OperatorIdeal.norm_mulRightCLM_le _) (norm_nonneg _))
          _ ≤ 1 * (1 * ‖F x‖) := by
              have hu : ‖(π x g).adjoint‖ ≤ 1 := by
                rw [LinearIsometryEquiv.norm_map]; exact (hPl.isUnitary x).norm_le_one g
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) zero_le_one
          _ = ‖F x‖ := by ring
      change v₁ g + v₂ g = _
      rw [hF₁_eq g, hF₂_eq g, ← integral_add (hint_tr F₁ hF₁_m hF₁_i) (hint_tr F₂ hF₂_m hF₂_i)]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [map_add])
  have hinImg_smul (c : ℂ) {v : FourierAlgebra G μ} (hv : inImg v) : inImg (c • v) := by
    rcases hv with ⟨F, hF_m, hF_i, hF_eq⟩
    refine ⟨fun x ↦ c • F x, ?_, ?_, fun g ↦ ?_⟩
    · rw [weaklyAEMeasurable_iff]
      intro i j
      have heq : (fun x : X ↦ ⟪e i x, (c • F x).toContinuousLinearMap (e j x)⟫_ℂ) =
          fun x ↦ c * ⟪e i x, (F x).toContinuousLinearMap (e j x)⟫_ℂ := by
        funext x
        change ⟪e i x, (c • (F x).toContinuousLinearMap) (e j x)⟫_ℂ = _
        rw [smul_apply, inner_smul_right]
      rw [heq]
      exact aestronglyMeasurable_const.mul ((weaklyAEMeasurable_iff.mp hF_m) i j)
    · have heq : (fun x : X ↦ ‖c • F x‖) = fun x : X ↦ ‖c‖ * ‖F x‖ :=
        funext fun x ↦ norm_smul c (F x)
      rw [heq]; exact hF_i.const_mul ‖c‖
    · change c * v g = _
      rw [hF_eq g, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp only [map_smul, smul_eq_mul])
  have hinImg_coeff (ξ η : Lp ℂ 2 μ) : inImg (FourierAlgebra.coeff μ ξ η) := by
    obtain ⟨sA, hsA_eq⟩ := Quotient.exists_rep (U (invLp μ ξ))
    obtain ⟨sB, hsB_eq⟩ := Quotient.exists_rep (U (invLp μ η))
    let F (x : X) : OperatorIdeal.TraceClassEnd (H x) := traceClassOfHSProd he x (sA.1 x) (sB.1 x)
    have hsA_op_meas : WeaklyAEMeasurable e μPl (fun x ↦ opOfHSMatrix he x (sA.1 x)) := by
      refine (weaklyAEMeasurable_iff_gsVec he).mpr fun i j ↦ ?_
      have heq : (fun x : X ↦ ⟪gsVec e i x, opOfHSMatrix he x (sA.1 x) (gsVec e j x)⟫_ℂ) =
          fun x : X ↦ (sA.1 x).val (Nat.pair i j) :=
        funext fun x ↦ opOfHSMatrix_inner_gsVec he x (sA.1 x) i j
      rw [heq]
      have h1 : (fun x : X ↦ (sA.1 x).val (Nat.pair i j)) =
          fun x : X ↦ ⟪fiberBasis.{w, v} (gsSupportPair e) (Nat.pair i j) x, sA.1 x⟫_ℂ :=
        funext fun x ↦ by rw [inner_fiberBasis_left]
      rw [h1]
      exact (sA.2.1 (Nat.pair i j)).aestronglyMeasurable
    have hsB_op_meas : WeaklyAEMeasurable e μPl (fun x ↦ opOfHSMatrix he x (sB.1 x)) := by
      refine (weaklyAEMeasurable_iff_gsVec he).mpr fun i j ↦ ?_
      have heq : (fun x : X ↦ ⟪gsVec e i x, opOfHSMatrix he x (sB.1 x) (gsVec e j x)⟫_ℂ) =
          fun x : X ↦ (sB.1 x).val (Nat.pair i j) :=
        funext fun x ↦ opOfHSMatrix_inner_gsVec he x (sB.1 x) i j
      rw [heq]
      have h1 : (fun x : X ↦ (sB.1 x).val (Nat.pair i j)) =
          fun x : X ↦ ⟪fiberBasis.{w, v} (gsSupportPair e) (Nat.pair i j) x, sB.1 x⟫_ℂ :=
        funext fun x ↦ by rw [inner_fiberBasis_left]
      rw [h1]
      exact (sB.2.1 (Nat.pair i j)).aestronglyMeasurable
    have hF_m : WeaklyAEMeasurable e μPl (fun x ↦ (F x).toContinuousLinearMap) := by
      have heq : (fun x : X ↦ (F x).toContinuousLinearMap) =
          fun x ↦ (opOfHSMatrix he x (sB.1 x)).adjoint ∘L opOfHSMatrix he x (sA.1 x) :=
        funext fun x ↦ toContinuousLinearMap_traceClassOfHSProd he x (sA.1 x) (sB.1 x)
      rw [heq]
      exact hsB_op_meas.adjoint.comp he hsA_op_meas
    have hF_i : Integrable (fun x : X ↦ ‖F x‖) μPl := by
      have hdom : Integrable (fun x : X ↦ (‖sA.1 x‖ ^ 2 + ‖sB.1 x‖ ^ 2) / 2) μPl :=
        (sA.2.2.add sB.2.2).div_const 2
      refine hdom.mono' (aestronglyMeasurable_norm_traceClass he hF_m)
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have h1 := norm_traceClassOfHSProd_le he x (sA.1 x) (sB.1 x)
      nlinarith [sq_nonneg (‖sA.1 x‖ - ‖sB.1 x‖)]
    refine ⟨F, hF_m, hF_i, fun g ↦ ?_⟩
    have h1 := coeff_invLp_eq_integral_traceClassOfHSProd μ hTypeI hPl sA.2 sB.2 g
    dsimp only at h1
    have hξ' : U.symm (DirectIntegralL2.mk (hsBasis he) μPl sA.1 sA.2) = invLp μ ξ := by
      change U.symm ⟦sA⟧ = invLp μ ξ
      rw [hsA_eq, U.symm_apply_apply]
    have hη' : U.symm (DirectIntegralL2.mk (hsBasis he) μPl sB.1 sB.2) = invLp μ η := by
      change U.symm ⟦sB⟧ = invLp μ η
      rw [hsB_eq, U.symm_apply_apply]
    rw [hξ', hη', invLp_invLp, invLp_invLp] at h1
    exact h1
  -- The submodule `inImg` contains `span {coeff μ ξ η}`, hence is dense in `FourierAlgebra G μ`.
  have hdense : Dense {v : FourierAlgebra G μ | inImg v} := by
    let M : Submodule ℂ (FourierAlgebra G μ) :=
      { carrier := {v | inImg v}
        add_mem' := hinImg_add
        zero_mem' := hinImg_zero
        smul_mem' := fun c _ h ↦ hinImg_smul c h }
    have hsub : (Submodule.span ℂ {v : FourierAlgebra G μ |
        ∃ ξ η : Lp ℂ 2 μ, v = FourierAlgebra.coeff μ ξ η} : Set (FourierAlgebra G μ)) ⊆
        (M : Set (FourierAlgebra G μ)) := by
      have hle : Submodule.span ℂ {v : FourierAlgebra G μ |
          ∃ ξ η : Lp ℂ 2 μ, v = FourierAlgebra.coeff μ ξ η} ≤ M :=
        Submodule.span_le.mpr (by rintro _ ⟨ξ, η, rfl⟩; exact hinImg_coeff ξ η)
      exact hle
    exact (FourierAlgebra.dense_span_coeff (μ := μ)).mono hsub
  -- Choose `w_n ∈ inImg` with `‖u - w_n‖ < (1 / 2) ^ (n + 1)` and telescope into a series!
  have hex_approx (n : ℕ) :
      ∃ w : FourierAlgebra G μ, inImg w ∧ ‖u - w‖ < (1 / 2 : ℝ) ^ (n + 1) := by
    obtain ⟨w, hw_dist, hw_mem⟩ :=
      Metric.dense_iff.mp hdense u ((1 / 2 : ℝ) ^ (n + 1)) (by positivity)
    exact ⟨w, hw_mem, by simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hw_dist⟩
  choose w hw_img hw_dist using hex_approx
  let d : ℕ → FourierAlgebra G μ
    | 0 => w 0
    | n + 1 => w (n + 1) - w n
  have hd_img (n : ℕ) : inImg (d n) := by
    cases n with
    | zero => exact hw_img 0
    | succ n =>
      simpa only [d, sub_eq_add_neg, ← neg_one_smul ℂ (w n)] using
        hinImg_add (hw_img (n + 1)) (hinImg_smul (-1) (hw_img n))
  choose Gseq hG_meas hG_int hG_eq using hd_img
  have hG_norm_eq (n : ℕ) : ∫ x : X, ‖Gseq n x‖ ∂μPl = ‖d n‖ := by
    obtain ⟨v, hv_eq, hv_norm⟩ :=
      arsac_inverseFourier_isometric_exists hTypeI hPl (Gseq n) (hG_meas n) (hG_int n)
    have hvd : v = d n := FourierAlgebra.ext (ZeroAtInftyContinuousMap.ext fun g ↦ by
      change v g = d n g; rw [hv_eq g, hG_eq n g])
    rw [← hv_norm, hvd]
  have hG_sum : Summable fun n : ℕ ↦ ∫ x : X, ‖Gseq n x‖ ∂μPl := by
    simp_rw [hG_norm_eq]
    rw [← summable_nat_add_iff 1]
    have hgeom : Summable fun n : ℕ ↦ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) :=
      (summable_geometric_two.comp_injective (add_left_injective 1)).mul_left (3 / 2)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
    have htri : ‖d (n + 1)‖ ≤ ‖u - w (n + 1)‖ + ‖u - w n‖ := by
      have : d (n + 1) = (u - w n) - (u - w (n + 1)) := by dsimp [d]; abel
      rw [this]
      calc ‖(u - w n) - (u - w (n + 1))‖
          ≤ ‖u - w n‖ + ‖u - w (n + 1)‖ := norm_sub_le _ _
        _ = ‖u - w (n + 1)‖ + ‖u - w n‖ := add_comm _ _
    have h1 := hw_dist (n + 1)
    have h2 := hw_dist n
    have hpow : (1 / 2 : ℝ) ^ (n + 1 + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) :=
      pow_succ' (1 / 2 : ℝ) (n + 1)
    linarith
  obtain ⟨F, hF_meas, hF_int, _, hF_L1⟩ :=
    exists_tsum_traceClassField he hG_meas hG_int hG_sum
  -- Prove `u g = Ψ F g` for every `g : G` by comparing partial sums!
  have hu_eq (g : G) : u g = ∫ x : X, TauCeti.traceClassTraceCLM ℂ (H x)
      (OperatorIdeal.mulRightCLM (π x g).adjoint (F x)) ∂μPl := by
    have hpart_sum (N : ℕ) : ∑ k ∈ Finset.range (N + 1), d k = w N := by
      induction N with
      | zero => simp [d]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        simp only [d, add_sub_cancel]
    have hdiff_tendsto : Tendsto (fun N : ℕ ↦
        (∫ x : X, TauCeti.traceClassTraceCLM ℂ (H x)
          (OperatorIdeal.mulRightCLM (π x g).adjoint (F x)) ∂μPl) - w N g) atTop (𝓝 0) := by
      have hL1_shift := hF_L1.comp (tendsto_add_atTop_nat 1)
      refine squeeze_zero_norm (a := fun N : ℕ ↦
          ∫ x : X, ‖F x - ∑ k ∈ Finset.range (N + 1), Gseq k x‖ ∂μPl) (fun N ↦ ?_) hL1_shift
      have hint_term (H_f : ∀ x : X, OperatorIdeal.TraceClassEnd (H x))
          (hHm : WeaklyAEMeasurable e μPl (fun x ↦ (H_f x).toContinuousLinearMap))
          (hHi : Integrable (fun x : X ↦ ‖H_f x‖) μPl) :
          Integrable (fun x : X ↦ TauCeti.traceClassTraceCLM ℂ (H x)
            (OperatorIdeal.mulRightCLM (π x g).adjoint (H_f x))) μPl := by
        have htr_meas : AEStronglyMeasurable (fun x : X ↦
            TauCeti.traceClassTraceCLM ℂ (H x)
              (OperatorIdeal.mulRightCLM (π x g).adjoint (H_f x))) μPl := by
          have heq : (fun x : X ↦ TauCeti.traceClassTraceCLM ℂ (H x)
                (OperatorIdeal.mulRightCLM (π x g).adjoint (H_f x))) =
              fun x : X ↦ ((H_f x).toContinuousLinearMap ∘L (π x g).adjoint).operatorTrace :=
            funext fun x ↦ by
              rw [TauCeti.traceClassTraceCLM_apply, OperatorIdeal.toContinuousLinearMap_mulRightCLM]
          rw [heq]
          exact aestronglyMeasurable_operatorTrace he
            (fun x ↦ by
              simpa only [OperatorIdeal.toContinuousLinearMap_mulRightCLM] using
                (OperatorIdeal.mulRightCLM (π x g).adjoint (H_f x)).mem_finiteSubmodule)
            (hHm.comp he ((weaklyAEMeasurable_iff.mpr fun i j ↦
              ((hPl.isBoundedMeasurableOpField g).1 (e j)
                (he.isMeasurableSection_apply j) i).aestronglyMeasurable).adjoint))
        refine hHi.mono' htr_meas (Eventually.of_forall fun x ↦ ?_)
        calc ‖TauCeti.traceClassTraceCLM ℂ (H x)
              (OperatorIdeal.mulRightCLM (π x g).adjoint (H_f x))‖
            ≤ ‖TauCeti.traceClassTraceCLM ℂ (H x)‖ *
                ‖OperatorIdeal.mulRightCLM (π x g).adjoint (H_f x)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * (‖(π x g).adjoint‖ * ‖H_f x‖) := by
              refine mul_le_mul TauCeti.norm_traceClassTraceCLM_le ?_ (norm_nonneg _) zero_le_one
              exact ((OperatorIdeal.mulRightCLM (π x g).adjoint).le_opNorm (H_f x)).trans
                (mul_le_mul_of_nonneg_right (OperatorIdeal.norm_mulRightCLM_le _) (norm_nonneg _))
          _ ≤ 1 * (1 * ‖H_f x‖) := by
              have hu : ‖(π x g).adjoint‖ ≤ 1 := by
                rw [LinearIsometryEquiv.norm_map]; exact (hPl.isUnitary x).norm_le_one g
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) zero_le_one
          _ = ‖H_f x‖ := by ring
      have hsum_int_and_eq (M : ℕ) :
          Integrable (fun x : X ↦ ∑ k ∈ Finset.range M, TauCeti.traceClassTraceCLM ℂ (H x)
            (OperatorIdeal.mulRightCLM (π x g).adjoint (Gseq k x))) μPl ∧
          ∫ x : X, (∑ k ∈ Finset.range M, TauCeti.traceClassTraceCLM ℂ (H x)
            (OperatorIdeal.mulRightCLM (π x g).adjoint (Gseq k x))) ∂μPl =
            ∑ k ∈ Finset.range M, ∫ x : X, TauCeti.traceClassTraceCLM ℂ (H x)
              (OperatorIdeal.mulRightCLM (π x g).adjoint (Gseq k x)) ∂μPl := by
        induction M with
        | zero => simp
        | succ m ih =>
          have hterm := hint_term (Gseq m) (hG_meas m) (hG_int m)
          have hfun : (fun x : X ↦ ∑ k ∈ Finset.range (m + 1), TauCeti.traceClassTraceCLM ℂ (H x)
                (OperatorIdeal.mulRightCLM (π x g).adjoint (Gseq k x))) =
              fun x ↦ (∑ k ∈ Finset.range m, TauCeti.traceClassTraceCLM ℂ (H x)
                (OperatorIdeal.mulRightCLM (π x g).adjoint (Gseq k x))) +
                TauCeti.traceClassTraceCLM ℂ (H x)
                  (OperatorIdeal.mulRightCLM (π x g).adjoint (Gseq m x)) :=
            funext fun x ↦ Finset.sum_range_succ _ m
          rw [hfun, Finset.sum_range_succ]
          exact ⟨ih.1.add hterm, by rw [integral_add ih.1 hterm, ih.2]⟩
      have hwN_eq : w N g = ∫ x : X, TauCeti.traceClassTraceCLM ℂ (H x)
          (OperatorIdeal.mulRightCLM (π x g).adjoint
            (∑ k ∈ Finset.range (N + 1), Gseq k x)) ∂μPl := by
        rw [← hpart_sum N]
        have hsum_eval (M : ℕ) : (∑ k ∈ Finset.range M, d k) g =
            ∑ k ∈ Finset.range M, d k g := by
          induction M with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ]
            change ((∑ k ∈ Finset.range m, d k) g) + d m g = _
            rw [ih]
        rw [hsum_eval (N + 1)]
        simp_rw [hG_eq]
        rw [← (hsum_int_and_eq (N + 1)).2]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [map_sum])
      rw [hwN_eq]
      have hSN_int : Integrable (fun x : X ↦ TauCeti.traceClassTraceCLM ℂ (H x)
          (OperatorIdeal.mulRightCLM (π x g).adjoint
            (∑ k ∈ Finset.range (N + 1), Gseq k x))) μPl := by
        have heq : (fun x : X ↦ TauCeti.traceClassTraceCLM ℂ (H x)
              (OperatorIdeal.mulRightCLM (π x g).adjoint
                (∑ k ∈ Finset.range (N + 1), Gseq k x))) =
            fun x ↦ ∑ k ∈ Finset.range (N + 1), TauCeti.traceClassTraceCLM ℂ (H x)
              (OperatorIdeal.mulRightCLM (π x g).adjoint (Gseq k x)) :=
          funext fun x ↦ by simp only [map_sum]
        rw [heq]
        exact (hsum_int_and_eq (N + 1)).1
      rw [← integral_sub (hint_term F hF_meas hF_int) hSN_int]
      have hsub_eq : (fun x : X ↦
          TauCeti.traceClassTraceCLM ℂ (H x) (OperatorIdeal.mulRightCLM (π x g).adjoint (F x)) -
          TauCeti.traceClassTraceCLM ℂ (H x)
            (OperatorIdeal.mulRightCLM (π x g).adjoint (∑ k ∈ Finset.range (N + 1), Gseq k x))) =
          fun x ↦ TauCeti.traceClassTraceCLM ℂ (H x)
            (OperatorIdeal.mulRightCLM (π x g).adjoint
              (F x - ∑ k ∈ Finset.range (N + 1), Gseq k x)) :=
        funext fun x ↦ by simp only [map_sub]
      rw [hsub_eq]
      have hdiff_int :
          Integrable (fun x : X ↦ ‖F x - ∑ k ∈ Finset.range (N + 1), Gseq k x‖) μPl := by
        have hsum_norm_int (M : ℕ) :
            Integrable (fun x : X ↦ ∑ k ∈ Finset.range M, ‖Gseq k x‖) μPl := by
          induction M with
          | zero => simp
          | succ m ih =>
            have hfun : (fun x : X ↦ ∑ k ∈ Finset.range (m + 1), ‖Gseq k x‖) =
                fun x ↦ (∑ k ∈ Finset.range m, ‖Gseq k x‖) + ‖Gseq m x‖ :=
              funext fun x ↦ Finset.sum_range_succ _ m
            rw [hfun]
            exact ih.add (hG_int m)
        have hdom : Integrable (fun x : X ↦
            ‖F x‖ + ∑ k ∈ Finset.range (N + 1), ‖Gseq k x‖) μPl :=
          hF_int.add (hsum_norm_int (N + 1))
        have hdiff_m : WeaklyAEMeasurable e μPl
            (fun x ↦ (F x - ∑ k ∈ Finset.range (N + 1), Gseq k x).toContinuousLinearMap) := by
          rw [weaklyAEMeasurable_iff]
          intro i j
          have heq : (fun x : X ↦ ⟪e i x,
                (F x - ∑ k ∈ Finset.range (N + 1), Gseq k x).toContinuousLinearMap (e j x)⟫_ℂ) =
              fun x ↦ ⟪e i x, (F x).toContinuousLinearMap (e j x)⟫_ℂ -
                ∑ k ∈ Finset.range (N + 1),
                  ⟪e i x, (Gseq k x).toContinuousLinearMap (e j x)⟫_ℂ := by
            funext x
            have hsum : (∑ k ∈ Finset.range (N + 1), Gseq k x).toContinuousLinearMap =
                ∑ k ∈ Finset.range (N + 1), (Gseq k x).toContinuousLinearMap := by
              simpa only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
                map_sum (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _)
                  (fun k ↦ Gseq k x) (Finset.range (N + 1))
            change ⟪e i x, ((F x).toContinuousLinearMap -
              (∑ k ∈ Finset.range (N + 1), Gseq k x).toContinuousLinearMap) (e j x)⟫_ℂ = _
            rw [hsum, sub_apply, FunLike.coe_sum, Finset.sum_apply, inner_sub_right, inner_sum]
          rw [heq]
          exact ((weaklyAEMeasurable_iff.mp hF_meas) i j).sub
            (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
              (weaklyAEMeasurable_iff.mp (hG_meas k)) i j)
        refine hdom.mono' (aestronglyMeasurable_norm_traceClass he hdiff_m)
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        linarith [norm_sub_le (F x) (∑ k ∈ Finset.range (N + 1), Gseq k x),
          norm_sum_le (Finset.range (N + 1)) (fun k ↦ Gseq k x)]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hdiff_int (Eventually.of_forall fun x ↦ ?_))
      calc ‖TauCeti.traceClassTraceCLM ℂ (H x)
              (OperatorIdeal.mulRightCLM (π x g).adjoint
                (F x - ∑ k ∈ Finset.range (N + 1), Gseq k x))‖
          ≤ ‖TauCeti.traceClassTraceCLM ℂ (H x)‖ *
              ‖OperatorIdeal.mulRightCLM (π x g).adjoint
                (F x - ∑ k ∈ Finset.range (N + 1), Gseq k x)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * (‖(π x g).adjoint‖ * ‖F x - ∑ k ∈ Finset.range (N + 1), Gseq k x‖) := by
            refine mul_le_mul TauCeti.norm_traceClassTraceCLM_le ?_ (norm_nonneg _) zero_le_one
            exact ((OperatorIdeal.mulRightCLM (π x g).adjoint).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (OperatorIdeal.norm_mulRightCLM_le _) (norm_nonneg _))
        _ ≤ 1 * (1 * ‖F x - ∑ k ∈ Finset.range (N + 1), Gseq k x‖) := by
            have hu : ‖(π x g).adjoint‖ ≤ 1 := by
              rw [LinearIsometryEquiv.norm_map]; exact (hPl.isUnitary x).norm_le_one g
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) zero_le_one
        _ = ‖F x - ∑ k ∈ Finset.range (N + 1), Gseq k x‖ := by ring
    have hw_tendsto : Tendsto (fun N : ℕ ↦ w N g) atTop (𝓝 (u g)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1))
      have h1 : w N g - u g = -(u - w N) g := by
        change w N g - u g = -(u g - w N g); ring
      rw [h1, norm_neg]
      exact (FourierAlgebra.norm_apply_le (u - w N) g).trans (hw_dist N).le
    have hlim1 : Tendsto (fun N : ℕ ↦ w N g) atTop
        (𝓝 (∫ x : X, TauCeti.traceClassTraceCLM ℂ (H x)
          (OperatorIdeal.mulRightCLM (π x g).adjoint (F x)) ∂μPl)) := by
      have hsub := tendsto_const_nhds (x := ∫ x : X, TauCeti.traceClassTraceCLM ℂ (H x)
          (OperatorIdeal.mulRightCLM (π x g).adjoint (F x)) ∂μPl) |>.sub hdiff_tendsto
      simpa only [sub_sub_cancel, sub_zero] using hsub
    exact tendsto_nhds_unique hw_tendsto hlim1
  -- Conclude `∫ ‖F x‖ ∂μPl = ‖u‖` via `arsac_inverseFourier_isometric_exists`.
  obtain ⟨u', hu'_eq, hu'_norm⟩ :=
    arsac_inverseFourier_isometric_exists hTypeI hPl F hF_meas hF_int
  have hu'u : u' = u := FourierAlgebra.ext (ZeroAtInftyContinuousMap.ext fun g ↦ by
    change u' g = u g; rw [hu'_eq g, hu_eq g])
  exact ⟨F, hF_meas, hF_int, hu_eq, by rw [← hu'_norm, hu'u]⟩

end ArsacIsometry

end Plancherel

end TopologicalGroup

end PaperLib
