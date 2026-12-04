module

public import PaperLib.Geometry.Poisson.Metriplectic.OneJet

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Euclidean Specialization and Dissipative Witness for One-Jet Metriplectic Systems

On `J¹(EuclideanSpace ℝ (Fin n)) = CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n))`
`(EuclideanSpace ℝ (Fin n)) × ℝ`, this module specializes the canonical one-jet metriplectic
equations of `PaperLib.Geometry.Poisson.Metriplectic.OneJet` to canonical Euclidean coordinates
`(q^i, p_k, z)` and exhibits a concrete nontrivial dissipative witness on `Fin 1` with Hamiltonian
`H(q, p, z) = p^2 / 2 + z`:

1. **Euclidean coordinate equations**: `PaperLib.Metriplectic.Euclidean.oneJetCoordQ`,
   `PaperLib.Metriplectic.Euclidean.oneJetCoordP`,
   `PaperLib.Metriplectic.Euclidean.oneJetDualCovector`,
   `PaperLib.Metriplectic.Euclidean.oneJetBaseShift`, and the equations of motion
   `PaperLib.Metriplectic.Euclidean.mvfderiv_oneJetCoordQ_oneJetMetriplecticVectorField`,
   `PaperLib.Metriplectic.Euclidean.mvfderiv_oneJetCoordP_oneJetMetriplecticVectorField`, and
   `PaperLib.Metriplectic.Euclidean.mvfderiv_oneJetCoordZ_oneJetMetriplecticVectorField_euclidean`.
2. **Concrete `Fin 1` dissipative witness**:
   `PaperLib.Metriplectic.Euclidean.oneJetDissipativeHamiltonian`,
   `PaperLib.Metriplectic.Euclidean.oneJetDissipativeCurve`
   (`γ(t) = (1 - e^{-t}, e^{-t}, (1 - e^{-2t}) / 2)`), and
   `PaperLib.Metriplectic.Euclidean.exists_nontrivial_oneJetMetriplecticVectorField`.

All definitions and results are formalized under standard Lean axioms.

## References

- Philip J. Morrison, *A paradigm for joined Hamiltonian and dissipative systems*, Physica D:
  Nonlinear Phenomena 18 (1986), no. 1–3, 410–419, DOI `10.1016/0167-2789(86)90209-5`.
- Miroslav Grmela, *Bracket formulation of dissipative fluid mechanics equations*, Physics Letters A
  102 (1984), no. 8, 355–358, DOI `10.1016/0375-9601(84)90297-4`.
- Miroslav Grmela, *Bracket formulation of dissipative time evolution equations*, Physics Letters A
  111 (1985), no. 1–2, 36–40, DOI `10.1016/0375-9601(85)90797-2`.
- Partha Guha, *Metriplectic structure, Leibniz dynamics and dissipative systems*, Journal of
  Mathematical Analysis and Applications 326 (2006), no. 1, 121–136,
  DOI `10.1016/j.jmaa.2006.02.023`.
- Hans Christian Öttinger, *Beyond Equilibrium Thermodynamics*, Wiley, 2005,
  DOI `10.1002/0471727903`.
- D. J. Saunders, *The Geometry of Jet Bundles*, London Mathematical Society Lecture Note Series,
  vol. 142, Cambridge University Press, 1989, DOI `10.1017/cbo9780511526411`.
-/

public section

noncomputable section

namespace PaperLib.Metriplectic.Euclidean

open Bundle FiberBundle Filter Manifold Set TauCeti PaperLib.Metriplectic
open scoped ContDiff Manifold Topology

/-! ### Euclidean `Fin n` coordinate equations -/

section EuclideanCoordinates

variable {n : ℕ}

local notation "Euc" => EuclideanSpace ℝ (Fin n)
local notation "IEuc" => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
local notation "BEuc" =>
  ModelWithCorners.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
    𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
local notation "JEuc" =>
  ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    𝓘(ℝ)

variable (n) in
/-- The `i`-th base coordinate function `q^i` on `J¹(EuclideanSpace ℝ (Fin n))`. -/
def oneJetCoordQ (i : Fin n) : C^∞⟮JEuc, CotangentBundle IEuc Euc × ℝ; ℝ⟯ :=
  ⟨fun q ↦ q.1.proj i,
    (EuclideanSpace.proj i : Euc →L[ℝ] ℝ).contMDiff.comp
      ((contMDiff_proj (F := Euc →L[ℝ] ℝ) _).comp contMDiff_fst)⟩

/-- Pointwise evaluation of `PaperLib.Metriplectic.Euclidean.oneJetCoordQ`. -/
@[simp, grind =]
theorem oneJetCoordQ_apply (i : Fin n) (q : CotangentBundle IEuc Euc × ℝ) :
    oneJetCoordQ n i q = q.1.proj i := by rfl

private lemma mem_eucCotangent_chartAt_source (p : CotangentBundle IEuc Euc) :
    p ∈ (chartAt (ModelProd Euc (Euc →L[ℝ] ℝ))
      (TotalSpace.mk' (Euc →L[ℝ] ℝ) (0 : Euc) 0)).source :=
  mem_chartAt_cotangent_source_of_mem_chart_source IEuc Euc 0 (Set.mem_univ _)

private lemma contMDiff_oneJetCoordP (k : Fin n) :
    ContMDiff JEuc 𝓘(ℝ) ∞ (fun q : CotangentBundle IEuc Euc × ℝ ↦
      q.1.2 ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1.proj).symm
        (EuclideanSpace.basisFun (Fin n) ℝ k))) := by
  intro q₀
  have hΦ_chart : ContMDiffAt BEuc 𝓘(ℝ, Euc × (Euc →L[ℝ] ℝ)) ∞
      (extChartAt BEuc (TotalSpace.mk' (Euc →L[ℝ] ℝ) (0 : Euc) 0)) q₀.1 :=
    contMDiffAt_extChartAt' (mem_eucCotangent_chartAt_source q₀.1)
  have hΦ_snd : ContMDiffAt BEuc 𝓘(ℝ, Euc →L[ℝ] ℝ) ∞
      ((ContinuousLinearMap.snd ℝ Euc (Euc →L[ℝ] ℝ)) ∘
        extChartAt BEuc (TotalSpace.mk' (Euc →L[ℝ] ℝ) (0 : Euc) 0)) q₀.1 :=
    (ContinuousLinearMap.snd ℝ Euc (Euc →L[ℝ] ℝ)).contMDiff.contMDiffAt.comp q₀.1 hΦ_chart
  have hΦ : ContMDiffAt BEuc 𝓘(ℝ) ∞
      (fun p : CotangentBundle IEuc Euc ↦
        ((ContinuousLinearMap.snd ℝ Euc (Euc →L[ℝ] ℝ))
          (extChartAt BEuc (TotalSpace.mk' (Euc →L[ℝ] ℝ) (0 : Euc) 0) p))
          (EuclideanSpace.basisFun (Fin n) ℝ k)) q₀.1 :=
    hΦ_snd.clm_apply (contMDiffAt_const (c := EuclideanSpace.basisFun (Fin n) ℝ k))
  refine (hΦ.comp q₀ contMDiffAt_fst).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
  simp only [Function.comp_apply, TauCeti.CotangentBundle.extChartAt_apply,
    TangentBundle.symmL_model_space]
  rfl

variable (n) in
/-- The `k`-th momentum coordinate function `p_k` on `J¹(EuclideanSpace ℝ (Fin n))`. -/
def oneJetCoordP (k : Fin n) : C^∞⟮JEuc, CotangentBundle IEuc Euc × ℝ; ℝ⟯ :=
  ⟨fun q ↦ q.1.2 ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1.proj).symm
      (EuclideanSpace.basisFun (Fin n) ℝ k)),
    contMDiff_oneJetCoordP k⟩

/-- Pointwise evaluation of `PaperLib.Metriplectic.Euclidean.oneJetCoordP`. -/
@[simp, grind =]
theorem oneJetCoordP_apply (k : Fin n) (q : CotangentBundle IEuc Euc × ℝ) :
    oneJetCoordP n k q = q.1.2 ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1.proj).symm
      (EuclideanSpace.basisFun (Fin n) ℝ k)) := by rfl

/-- The `i`-th canonical Euclidean dual covector `dq^i` on `TangentSpace 𝓘(ℝ, Euc) x`. -/
def oneJetDualCovector (x : Euc) (i : Fin n) : TangentSpace IEuc x →L[ℝ] ℝ :=
  (EuclideanSpace.proj i : Euc →L[ℝ] ℝ).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap

/-- Pointwise evaluation of `PaperLib.Metriplectic.Euclidean.oneJetDualCovector`. -/
@[simp, grind =]
theorem oneJetDualCovector_apply (x : Euc) (i : Fin n) (v : TangentSpace IEuc x) :
    oneJetDualCovector x i v = (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v).ofLp i := by rfl

/-- Shift of the base point of a covector on `EuclideanSpace ℝ (Fin n)` along `s • e_k`. -/
def oneJetBaseShift (p : CotangentBundle IEuc Euc) (k : Fin n) (s : ℝ) :
    CotangentBundle IEuc Euc :=
  TotalSpace.mk' (Euc →L[ℝ] ℝ) (p.proj + s • EuclideanSpace.basisFun (Fin n) ℝ k)
    (p.2 ∘L (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.proj).symm.toContinuousLinearMap ∘L
      (NormedSpace.fromTangentSpace (𝕜 := ℝ)
        (p.proj + s • EuclideanSpace.basisFun (Fin n) ℝ k)).toContinuousLinearMap)

/-- Definitional formula for `PaperLib.Metriplectic.Euclidean.oneJetBaseShift`. -/
theorem oneJetBaseShift_def (p : CotangentBundle IEuc Euc) (k : Fin n) (s : ℝ) :
    oneJetBaseShift p k s =
      TotalSpace.mk' (Euc →L[ℝ] ℝ) (p.proj + s • EuclideanSpace.basisFun (Fin n) ℝ k)
        (p.2 ∘L (NormedSpace.fromTangentSpace (𝕜 := ℝ) p.proj).symm.toContinuousLinearMap ∘L
          (NormedSpace.fromTangentSpace (𝕜 := ℝ)
            (p.proj + s • EuclideanSpace.basisFun (Fin n) ℝ k)).toContinuousLinearMap) := by
  rfl

/-- Base projection of `PaperLib.Metriplectic.Euclidean.oneJetBaseShift`. -/
@[simp] theorem oneJetBaseShift_proj (p : CotangentBundle IEuc Euc) (k : Fin n) (s : ℝ) :
    (oneJetBaseShift p k s).proj = p.proj + s • EuclideanSpace.basisFun (Fin n) ℝ k := by rfl

/-- Zero shift recovers `p`. -/
@[simp] theorem oneJetBaseShift_zero (p : CotangentBundle IEuc Euc) (k : Fin n) :
    oneJetBaseShift p k 0 = p := by
  refine TauCeti.CotangentBundle.ext (by rw [oneJetBaseShift_proj, zero_smul, add_zero])
    fun v ↦ ?_
  change p.2 ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.proj).symm
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (p.proj + (0 : ℝ) • _) v)) = p.2 v
  exact congrArg p.2 (by erw [zero_smul, add_zero, ContinuousLinearEquiv.symm_apply_apply])

/-- `oneJetCoordP` is invariant under `oneJetBaseShift`. -/
theorem oneJetCoordP_oneJetBaseShift (p : CotangentBundle IEuc Euc) (k j : Fin n)
    (s t : ℝ) : oneJetCoordP n j (oneJetBaseShift p k s, t) = oneJetCoordP n j (p, t) := by
  rw [oneJetCoordP_apply, oneJetCoordP_apply]
  change p.2 ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.proj).symm
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (oneJetBaseShift p k s).proj
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (oneJetBaseShift p k s).proj).symm
        (EuclideanSpace.basisFun (Fin n) ℝ j)))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

private lemma mvfderiv_oneJetCoordQ_apply (q : CotangentBundle IEuc Euc × ℝ) (i : Fin n)
    (v : TangentSpace JEuc q) :
    mvfderiv JEuc (oneJetCoordQ n i) q v =
      oneJetDualCovector q.1.proj i (mfderiv BEuc IEuc TotalSpace.proj q.1
        (TauCeti.Manifold.tangentSpaceProdEquiv q v).1) := by
  have h1 : mvfderiv JEuc (oneJetCoordQ n i) q v =
      mvfderiv BEuc (fun p : CotangentBundle IEuc Euc ↦ p.proj i) q.1
        (TauCeti.Manifold.tangentSpaceProdEquiv q v).1 := by
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]
    exact TauCeti.mvfderiv_comp_fst_apply (I := BEuc) (J := 𝓘(ℝ))
      (fun p : CotangentBundle IEuc Euc ↦ p.proj i) q v
  rw [h1]
  exact (EuclideanSpace.proj i : Euc →L[ℝ] ℝ).mvfderiv_comp_apply
    ((contMDiff_proj (F := Euc →L[ℝ] ℝ) _ (n := ∞)).mdifferentiableAt (by simp)) _

variable (n) in
/-- Base coordinate equation `q̇^i = ∂_{p_i} H` on `J¹(EuclideanSpace ℝ (Fin n))`. -/
theorem mvfderiv_oneJetCoordQ_oneJetMetriplecticVectorField
    (H : C^∞⟮JEuc, CotangentBundle IEuc Euc × ℝ; ℝ⟯)
    (q : CotangentBundle IEuc Euc × ℝ) (i : Fin n) :
    mvfderiv JEuc (oneJetCoordQ n i) q (oneJetMetriplecticVectorField IEuc Euc H q) =
      deriv (fun s : ℝ ↦ H (⟨q.1.proj, q.1.2 + s • oneJetDualCovector q.1.proj i⟩, q.2)) 0 := by
  rw [mvfderiv_oneJetCoordQ_apply, mfderiv_proj_fst_oneJetMetriplecticVectorField,
    apply_fiberDerivVec]
  have hd := fiberDeriv_apply_eq_deriv
    (differentiableAt_fiber_of_mdifferentiableAt
      ((oneJetSlice H q.2).contMDiff.mdifferentiableAt (by simp)))
    (oneJetDualCovector q.1.proj i)
  simp_rw [oneJetSlice_apply] at hd
  exact hd

private lemma comp_smulRight_one_tangent
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] {x₁ : M₁}
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] {x₂ : M₂}
    (L : TangentSpace I₁ x₁ →L[ℝ] TangentSpace I₂ x₂)
    (v : TangentSpace I₁ x₁) (w : TangentSpace I₂ x₂) (hLw : L v = w) :
    (L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v : ℝ →L[ℝ] TangentSpace I₁ x₁)) =
      ((1 : ℝ →L[ℝ] ℝ).smulRight w : ℝ →L[ℝ] TangentSpace I₂ x₂) := by
  apply ContinuousLinearMap.ext_ring
  change L (((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • v) = ((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • w
  rw [show ((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) = 1 from rfl, one_smul, one_smul, hLw]

private lemma hasMFDerivAt_oneJetBaseShift (p : CotangentBundle IEuc Euc) (k : Fin n) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ) BEuc (oneJetBaseShift p k) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((TauCeti.CotangentBundle.symplecticForm IEuc Euc).hamiltonianVectorField
          (oneJetSlice (oneJetCoordP n k) t) p)) := by
  let z₀ : CotangentBundle IEuc Euc := TotalSpace.mk' (Euc →L[ℝ] ℝ) (0 : Euc) 0
  let Φ := extChartAt BEuc z₀
  have hchart := mem_eucCotangent_chartAt_source p
  have htriv : p ∈ Φ.source := by rw [extChartAt_source]; exact hchart
  have htrg : Φ p ∈ Φ.target := Φ.map_source htriv
  have hrange : range BEuc = Set.univ := ModelWithCorners.range_eq_univ BEuc
  have hc_eq : oneJetBaseShift p k = Φ.symm ∘
      fun s : ℝ ↦ (p.proj + s • EuclideanSpace.basisFun (Fin n) ℝ k, (Φ p).2) := by
    funext s
    rw [Function.comp_apply, TauCeti.CotangentBundle.extChartAt_symm_apply z₀ _ (by simp)]
    refine TauCeti.CotangentBundle.ext ?_ fun v ↦ ?_
    · change p.proj + s • EuclideanSpace.basisFun (Fin n) ℝ k =
        (extChartAt IEuc (0 : Euc)).symm (p.proj + s • EuclideanSpace.basisFun (Fin n) ℝ k)
      rfl
    · simp only [oneJetBaseShift, Φ, z₀, TauCeti.CotangentBundle.extChartAt_apply,
        TangentBundle.continuousLinearMapAt_model_space, TangentBundle.symmL_model_space]
      rfl
  have hX_chart : NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ p)
      (mfderiv BEuc 𝓘(ℝ, Euc × (Euc →L[ℝ] ℝ)) Φ p
        ((TauCeti.CotangentBundle.symplecticForm IEuc Euc).hamiltonianVectorField
          (oneJetSlice (oneJetCoordP n k) t) p)) =
      (EuclideanSpace.basisFun (Fin n) ℝ k, 0) := by
    let u₀ := NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ p)
      (mfderiv BEuc 𝓘(ℝ, Euc × (Euc →L[ℝ] ℝ)) Φ p
        ((TauCeti.CotangentBundle.symplecticForm IEuc Euc).hamiltonianVectorField
          (oneJetSlice (oneJetCoordP n k) t) p))
    have htest (u : Euc × (Euc →L[ℝ] ℝ)) :
        strongDualCotangentSymplecticForm u₀ u = u.2 (EuclideanSpace.basisFun (Fin n) ℝ k) := by
      have hs := strongDualCotangentSymplecticForm_mfderiv_extChartAt_hamiltonianVectorField
        IEuc Euc 0 (oneJetSlice (oneJetCoordP n k) t) (Set.mem_univ p.proj) u
      have hlin : (oneJetSlice (oneJetCoordP n k) t ∘ Φ.symm) =
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin n) ℝ k)).comp
            (ContinuousLinearMap.snd ℝ Euc (Euc →L[ℝ] ℝ)) := by
        funext w
        rw [Function.comp_apply, oneJetSlice_apply, oneJetCoordP_apply,
          TauCeti.CotangentBundle.extChartAt_symm_apply z₀ w.2 (by simp)]
        simp only [z₀, TangentBundle.continuousLinearMapAt_model_space,
          ContinuousLinearMap.comp_apply]; rfl
      rw [hlin, ContinuousLinearMap.fderiv] at hs; exact hs
    have hdiff : ∀ u, strongDualCotangentSymplecticForm (V := Euc)
        (u₀ - (EuclideanSpace.basisFun (Fin n) ℝ k, 0)) u = 0 := fun u ↦ by
      have ht := htest u; rw [strongDualCotangentSymplecticForm_apply] at ht
      change strongDualCotangentSymplecticForm (V := Euc)
        (u₀ - (EuclideanSpace.basisFun (Fin n) ℝ k, 0)) u = 0
      rw [strongDualCotangentSymplecticForm_apply]
      simp only [Prod.fst_sub, Prod.snd_sub, map_sub, sub_zero]
      linarith
    exact sub_eq_zero.mp ((strongDualCotangentSymplecticForm (V := Euc)).nondegenerate.1 _ hdiff)
  have hsymm_md : MDifferentiableAt 𝓘(ℝ, Euc × (Euc →L[ℝ] ℝ)) BEuc Φ.symm (Φ p) := by
    have hW := mdifferentiableWithinAt_extChartAt_symm (I := BEuc) htrg
    rwa [hrange, mdifferentiableWithinAt_univ] at hW
  have h1 : HasDerivAt (fun s : ℝ ↦ p.proj + s • EuclideanSpace.basisFun (Fin n) ℝ k)
      (EuclideanSpace.basisFun (Fin n) ℝ k) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const
      (EuclideanSpace.basisFun (Fin n) ℝ k)).const_add p.proj
  have hline_m : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, Euc × (Euc →L[ℝ] ℝ))
      (fun s : ℝ ↦ (p.proj + s • EuclideanSpace.basisFun (Fin n) ℝ k, (Φ p).2)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ p)).symm
        (EuclideanSpace.basisFun (Fin n) ℝ k, 0))) := by
    have hfd := h1.hasFDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (Φ p).2).hasFDerivAt
    refine hfd.hasMFDerivAt.congr_mfderiv ?_
    exact ContinuousLinearMap.ext_ring rfl
  have hΦ_eq : (p.proj + (0 : ℝ) • EuclideanSpace.basisFun (Fin n) ℝ k, (Φ p).2) = Φ p := by
    refine Prod.ext ?_ rfl; rw [zero_smul, add_zero]; rfl
  have hsymm_0 : HasMFDerivAt 𝓘(ℝ, Euc × (Euc →L[ℝ] ℝ)) BEuc Φ.symm
      (p.proj + (0 : ℝ) • EuclideanSpace.basisFun (Fin n) ℝ k, (Φ p).2)
      (mfderiv 𝓘(ℝ, Euc × (Euc →L[ℝ] ℝ)) BEuc Φ.symm (Φ p)) := by
    rw [hΦ_eq]; exact hsymm_md.hasMFDerivAt
  have hcomp_m := HasMFDerivAt.comp (0 : ℝ) hsymm_0 hline_m
  rw [← hc_eq] at hcomp_m
  refine hcomp_m.congr_mfderiv (comp_smulRight_one_tangent _ _ _ ?_)
  have hX' : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ p)).symm
      (EuclideanSpace.basisFun (Fin n) ℝ k, 0) =
      mfderiv BEuc 𝓘(ℝ, Euc × (Euc →L[ℝ] ℝ)) Φ p
        ((TauCeti.CotangentBundle.symplecticForm IEuc Euc).hamiltonianVectorField
          (oneJetSlice (oneJetCoordP n k) t) p) :=
    (congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ p)).symm hX_chart.symm).trans
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ p)).symm_apply_apply _)
  rw [hX']
  have hcomp := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := BEuc) htriv
  have hDinv_eq : mfderivWithin 𝓘(ℝ, Euc × (Euc →L[ℝ] ℝ)) BEuc Φ.symm (range BEuc) (Φ p) =
      mfderiv 𝓘(ℝ, Euc × (Euc →L[ℝ] ℝ)) BEuc Φ.symm (Φ p) := by
    rw [hrange, mfderivWithin_univ]
  rw [hDinv_eq] at hcomp
  have happ := congrArg (· ((TauCeti.CotangentBundle.symplecticForm IEuc Euc).hamiltonianVectorField
    (oneJetSlice (oneJetCoordP n k) t) p)) hcomp
  change (mfderiv 𝓘(ℝ, Euc × (Euc →L[ℝ] ℝ)) BEuc Φ.symm (Φ p))
      ((mfderiv BEuc 𝓘(ℝ, Euc × (Euc →L[ℝ] ℝ)) Φ p)
        ((TauCeti.CotangentBundle.symplecticForm IEuc Euc).hamiltonianVectorField
          (oneJetSlice (oneJetCoordP n k) t) p)) =
    (TauCeti.CotangentBundle.symplecticForm IEuc Euc).hamiltonianVectorField
      (oneJetSlice (oneJetCoordP n k) t) p at happ
  exact happ

variable (n) in
/-- Momentum coordinate equation `ṗ_k = -∂_{q^k} H - ∂_{p_k} H * ∂_z H` on
`J¹(EuclideanSpace ℝ (Fin n))`. -/
theorem mvfderiv_oneJetCoordP_oneJetMetriplecticVectorField
    (H : C^∞⟮JEuc, CotangentBundle IEuc Euc × ℝ; ℝ⟯)
    (q : CotangentBundle IEuc Euc × ℝ) (k : Fin n) :
    mvfderiv JEuc (oneJetCoordP n k) q (oneJetMetriplecticVectorField IEuc Euc H q) =
      -deriv (fun s : ℝ ↦ H (oneJetBaseShift q.1 k s, q.2)) 0 -
        deriv (fun s : ℝ ↦ H (⟨q.1.proj, q.1.2 + s • oneJetDualCovector q.1.proj k⟩, q.2)) 0 *
          deriv (fun s : ℝ ↦ H (q.1, q.2 + s)) 0 := by
  let pCoord : C^∞⟮BEuc, CotangentBundle IEuc Euc; ℝ⟯ :=
    ⟨fun p ↦ p.2 ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p.proj).symm
        (EuclideanSpace.basisFun (Fin n) ℝ k)),
      fun p₀ ↦ (contMDiff_oneJetCoordP k (p₀, 0)).comp p₀
        (contMDiffAt_id.prodMk contMDiffAt_const)⟩
  have hcomp : oneJetCoordP n k = pCoord.comp ⟨Prod.fst, contMDiff_fst⟩ := rfl
  have hM : oneJetMetriplecticFourBracket IEuc Euc (oneJetCoordP n k) H
        (oneJetCoordZ IEuc Euc) H q =
      -deriv (fun s : ℝ ↦ H (⟨q.1.proj, q.1.2 + s • oneJetDualCovector q.1.proj k⟩, q.2)) 0 *
        deriv (fun s : ℝ ↦ H (q.1, q.2 + s)) 0 := by
    have hzP : oneJetZDeriv IEuc Euc (oneJetCoordP n k) q = 0 := by
      rw [hcomp, oneJetZDeriv_comp_fst, ContMDiffMap.coe_zero, Pi.zero_apply]
    have hσPH : oneJetFiberMetricBideriv IEuc Euc (oneJetCoordP n k) H q =
        deriv (fun s : ℝ ↦ H (⟨q.1.proj, q.1.2 + s • oneJetDualCovector q.1.proj k⟩, q.2)) 0 := by
      rw [oneJetFiberMetricBideriv_apply,
        fiberMetricPairing_euclidean_eq_sum_deriv
          ((oneJetSlice (oneJetCoordP n k) q.2).contMDiff.mdifferentiableAt (by simp))
          ((oneJetSlice H q.2).contMDiff.mdifferentiableAt (by simp))]
      have hterm (i : Fin n) :
          deriv (fun s : ℝ ↦ oneJetSlice (oneJetCoordP n k) q.2
            ⟨q.1.proj, q.1.2 + s • oneJetDualCovector q.1.proj i⟩) 0 =
            if i = k then 1 else 0 := by
        have hfun : (fun s : ℝ ↦ oneJetSlice (oneJetCoordP n k) q.2
            ⟨q.1.proj, q.1.2 + s • oneJetDualCovector q.1.proj i⟩) =
            fun s : ℝ ↦ oneJetCoordP n k q + s * (if i = k then 1 else 0) := by
          funext s
          simp only [oneJetSlice_apply, oneJetCoordP_apply, add_apply, smul_apply, smul_eq_mul,
            oneJetDualCovector_apply, ContinuousLinearEquiv.apply_symm_apply]
          have hbf : (EuclideanSpace.basisFun (Fin n) ℝ k).ofLp i =
              if i = k then (1 : ℝ) else 0 := by simp [EuclideanSpace.basisFun_apply, eq_comm]
          rw [hbf]
        rw [hfun]
        have hd := ((hasDerivAt_id' (0 : ℝ)).mul_const (if i = k then (1 : ℝ) else 0)).const_add
          (oneJetCoordP n k q)
        simpa using hd.deriv
      have hsum : (∑ i : Fin n,
          deriv (fun s : ℝ ↦ oneJetSlice (oneJetCoordP n k) q.2
            (TotalSpace.mk' (Euc →L[ℝ] ℝ) q.1.proj
              (q.1.2 + s • oneJetDualCovector q.1.proj i))) 0 *
          deriv (fun s : ℝ ↦ oneJetSlice H q.2
            (TotalSpace.mk' (Euc →L[ℝ] ℝ) q.1.proj
              (q.1.2 + s • oneJetDualCovector q.1.proj i))) 0) =
          deriv (fun s : ℝ ↦ H (⟨q.1.proj, q.1.2 + s • oneJetDualCovector q.1.proj k⟩, q.2))
            0 := by
        simp_rw [show ∀ i : Fin n,
          deriv (fun s : ℝ ↦ oneJetSlice (oneJetCoordP n k) q.2
            (TotalSpace.mk' (Euc →L[ℝ] ℝ) q.1.proj
              (q.1.2 + s • oneJetDualCovector q.1.proj i))) 0 = if i = k then 1 else 0 from hterm]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          oneJetSlice_apply]
      exact hsum
    have hzH : oneJetZDeriv IEuc Euc H q = deriv (fun s : ℝ ↦ H (q.1, q.2 + s)) 0 := by
      have hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ H (q.1, s)) q.2 :=
        ((H.contMDiff.mdifferentiableAt (by simp)).comp q.2
          (mdifferentiableAt_const.prodMk mdifferentiableAt_id)).differentiableAt
      have h0 : q.2 + (0 : ℝ) = q.2 := add_zero q.2
      have hc := ((h0 ▸ hdiff.hasDerivAt).comp (0 : ℝ)
        ((hasDerivAt_id' (0 : ℝ)).const_add q.2)).deriv
      simp only [Function.comp_def, mul_one, add_zero] at hc
      rw [oneJetZDeriv_apply_eq_deriv, hc]
    simp only [oneJetMetriplecticFourBracket_apply, oneJetFiberMetricBideriv_oneJetCoordZ_right,
      oneJetReebBideriv_apply, oneJetZDeriv_oneJetCoordZ, ContMDiffMap.coe_zero,
      ContMDiffMap.coe_one, Pi.zero_apply, Pi.one_apply, mul_one, zero_mul, zero_sub,
      hzP, hσPH, hzH]
    ring
  have hP : oneJetPoissonBracket IEuc Euc (oneJetCoordP n k) H q =
      -deriv (fun s : ℝ ↦ H (oneJetBaseShift q.1 k s, q.2)) 0 := by
    rw [oneJetPoissonBracket_apply,
      (TauCeti.CotangentBundle.isSymplectic_symplecticForm (I := IEuc)
        (M := Euc)).isNondegenerate.poissonBracket_eq_neg_mvfderiv]
    congr 1
    have hcomp_curve := TauCeti.Manifold.hasDerivAt_comp_curve (g := oneJetSlice H q.2)
      ((oneJetBaseShift_zero q.1 k).symm ▸ (oneJetSlice H q.2).contMDiff.mdifferentiableAt
        (by simp)) (hasMFDerivAt_oneJetBaseShift q.1 k q.2)
    rw [oneJetBaseShift_zero] at hcomp_curve
    simp_rw [Function.comp_def, oneJetSlice_apply] at hcomp_curve
    exact hcomp_curve.deriv.symm
  rw [mvfderiv_oneJetMetriplecticVectorField]
  exact (congrArg₂ (· + ·) hP hM).trans (by ring)

variable (n) in
/-- Vertical coordinate equation `ż = ∑ i, (∂_{p_i} H)^2` on `J¹(EuclideanSpace ℝ (Fin n))`. -/
theorem mvfderiv_oneJetCoordZ_oneJetMetriplecticVectorField_euclidean
    (H : C^∞⟮JEuc, CotangentBundle IEuc Euc × ℝ; ℝ⟯) (q : CotangentBundle IEuc Euc × ℝ) :
    mvfderiv JEuc (oneJetCoordZ IEuc Euc) q (oneJetMetriplecticVectorField IEuc Euc H q) =
      ∑ i : Fin n,
        (deriv (fun s : ℝ ↦ H (⟨q.1.proj, q.1.2 + s • oneJetDualCovector q.1.proj i⟩, q.2))
          0) ^ 2 := by
  rw [mvfderiv_oneJetCoordZ_oneJetMetriplecticVectorField, ← real_inner_self_eq_norm_sq,
    ← fiberMetricPairing_def,
    fiberMetricPairing_euclidean_eq_sum_deriv
      ((oneJetSlice H q.2).contMDiff.mdifferentiableAt (by simp))
      ((oneJetSlice H q.2).contMDiff.mdifferentiableAt (by simp))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [oneJetSlice_apply, sq]; rfl

end EuclideanCoordinates

/-! ### Concrete `Fin 1` dissipative witness -/

section Fin1Witness

local notation "Euc1" => EuclideanSpace ℝ (Fin 1)
local notation "IEuc1" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
local notation "BEuc1" =>
  ModelWithCorners.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
    𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
local notation "JEuc1" =>
  ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))
    𝓘(ℝ)

/-- Dissipative Hamiltonian `H(q, p, z) = p^2 / 2 + z` on `J¹(EuclideanSpace ℝ (Fin 1))`. -/
def oneJetDissipativeHamiltonian : C^∞⟮JEuc1, CotangentBundle IEuc1 Euc1 × ℝ; ℝ⟯ :=
  (1 / 2 : ℝ) • (oneJetCoordP 1 0) ^ 2 + oneJetCoordZ IEuc1 Euc1

/-- Definitional formula for `PaperLib.Metriplectic.Euclidean.oneJetDissipativeHamiltonian`. -/
theorem oneJetDissipativeHamiltonian_def :
    oneJetDissipativeHamiltonian =
      (1 / 2 : ℝ) • (oneJetCoordP 1 0) ^ 2 + oneJetCoordZ IEuc1 Euc1 := by
  rfl

/-- Pointwise evaluation of `PaperLib.Metriplectic.Euclidean.oneJetDissipativeHamiltonian`. -/
@[simp, grind =]
theorem oneJetDissipativeHamiltonian_apply (q : CotangentBundle IEuc1 Euc1 × ℝ) :
    oneJetDissipativeHamiltonian q = (oneJetCoordP 1 0 q) ^ 2 / 2 + q.2 := by
  change ((1 / 2 : ℝ) • (oneJetCoordP 1 0) ^ 2 + oneJetCoordZ IEuc1 Euc1) q = _
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, ContMDiffMap.coe_pow,
    Pi.add_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, oneJetCoordZ_apply]
  ring

/-- Explicit exponentially relaxing integral curve
`γ(t) = (1 - e^{-t}, e^{-t}, (1 - e^{-2t}) / 2)` for `oneJetDissipativeHamiltonian`. -/
def oneJetDissipativeCurve (t : ℝ) : CotangentBundle IEuc1 Euc1 × ℝ :=
  (TotalSpace.mk' (Euc1 →L[ℝ] ℝ)
      ((1 - Real.exp (-t)) • EuclideanSpace.basisFun (Fin 1) ℝ 0)
      (Real.exp (-t) • oneJetDualCovector
        ((1 - Real.exp (-t)) • EuclideanSpace.basisFun (Fin 1) ℝ 0) 0),
    (1 - Real.exp (-2 * t)) / 2)

/-- Definitional formula for `PaperLib.Metriplectic.Euclidean.oneJetDissipativeCurve`. -/
theorem oneJetDissipativeCurve_def (t : ℝ) :
    oneJetDissipativeCurve t =
      (TotalSpace.mk' (Euc1 →L[ℝ] ℝ)
          ((1 - Real.exp (-t)) • EuclideanSpace.basisFun (Fin 1) ℝ 0)
          (Real.exp (-t) • oneJetDualCovector
            ((1 - Real.exp (-t)) • EuclideanSpace.basisFun (Fin 1) ℝ 0) 0),
        (1 - Real.exp (-2 * t)) / 2) := by
  rfl

private lemma deriv_oneJetDissipativeHamiltonian_p (q : CotangentBundle IEuc1 Euc1 × ℝ) :
    deriv (fun s : ℝ ↦ oneJetDissipativeHamiltonian
      (⟨q.1.proj, q.1.2 + s • oneJetDualCovector q.1.proj 0⟩, q.2)) 0 = oneJetCoordP 1 0 q := by
  have hfun : (fun s : ℝ ↦ oneJetDissipativeHamiltonian
        (⟨q.1.proj, q.1.2 + s • oneJetDualCovector q.1.proj 0⟩, q.2)) =
      fun s : ℝ ↦ (oneJetCoordP 1 0 q + s) * (oneJetCoordP 1 0 q + s) / 2 + q.2 := by
    funext s; rw [oneJetDissipativeHamiltonian_apply, sq]
    have hp : oneJetCoordP 1 0 (⟨q.1.proj, q.1.2 + s • oneJetDualCovector q.1.proj 0⟩, q.2) =
        oneJetCoordP 1 0 q + s := by simp [oneJetCoordP_apply, oneJetDualCovector]
    rw [hp]
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ ↦ oneJetCoordP 1 0 q + s) 1 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_add _
  have hd : HasDerivAt
      (fun s : ℝ ↦ (oneJetCoordP 1 0 q + s) * (oneJetCoordP 1 0 q + s) / 2 + q.2)
      ((1 * (oneJetCoordP 1 0 q + 0) + (oneJetCoordP 1 0 q + 0) * 1) / 2) 0 :=
    ((h1.mul h1).div_const 2).add_const q.2
  rw [hd.deriv]; ring

private lemma oneJetDissipative_coordRates (q : CotangentBundle IEuc1 Euc1 × ℝ) :
    let V := oneJetMetriplecticVectorField IEuc1 Euc1 oneJetDissipativeHamiltonian
    mvfderiv JEuc1 (oneJetCoordQ 1 0) q (V q) = oneJetCoordP 1 0 q ∧
      mvfderiv JEuc1 (oneJetCoordP 1 0) q (V q) = -oneJetCoordP 1 0 q ∧
      mvfderiv JEuc1 (oneJetCoordZ IEuc1 Euc1) q (V q) = (oneJetCoordP 1 0 q) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mvfderiv_oneJetCoordQ_oneJetMetriplecticVectorField, deriv_oneJetDissipativeHamiltonian_p]
  · rw [mvfderiv_oneJetCoordP_oneJetMetriplecticVectorField, deriv_oneJetDissipativeHamiltonian_p]
    have hfun_q : (fun s : ℝ ↦ oneJetDissipativeHamiltonian (oneJetBaseShift q.1 0 s, q.2)) =
        fun _ : ℝ ↦ (oneJetCoordP 1 0 q) ^ 2 / 2 + q.2 := by
      funext s; rw [oneJetDissipativeHamiltonian_apply, oneJetCoordP_oneJetBaseShift]
    have hfun_z : (fun s : ℝ ↦ oneJetDissipativeHamiltonian (q.1, q.2 + s)) =
        fun s : ℝ ↦ (oneJetCoordP 1 0 q) ^ 2 / 2 + (q.2 + s) := by
      funext s; exact oneJetDissipativeHamiltonian_apply (q.1, q.2 + s)
    have hdz : HasDerivAt (fun s : ℝ ↦ (oneJetCoordP 1 0 q) ^ 2 / 2 + (q.2 + s)) 1 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).const_add q.2).const_add
        ((oneJetCoordP 1 0 q) ^ 2 / 2))
    rw [hfun_q, hfun_z, deriv_const', hdz.deriv]; ring
  · rw [mvfderiv_oneJetCoordZ_oneJetMetriplecticVectorField_euclidean, Fin.sum_univ_one,
      deriv_oneJetDissipativeHamiltonian_p]

private lemma oneJetDissipativeCurve_coordP (t : ℝ) :
    oneJetCoordP 1 0 (oneJetDissipativeCurve t) = Real.exp (-t) := by
  simp [oneJetDissipativeCurve, oneJetCoordP_apply, oneJetDualCovector]

private lemma mvfderiv_oneJetCoordZ_apply (q : CotangentBundle IEuc1 Euc1 × ℝ)
    (v : TangentSpace JEuc1 q) :
    mvfderiv JEuc1 (oneJetCoordZ IEuc1 Euc1) q v =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2
        (TauCeti.Manifold.tangentSpaceProdEquiv q v).2 := by
  have hprod := mvfderiv_oneJet_prod_apply IEuc1 Euc1 (oneJetCoordZ IEuc1 Euc1) q v
  have hslice_z : mvfderiv BEuc1 (oneJetSlice (oneJetCoordZ IEuc1 Euc1) q.2) q.1
      (TauCeti.Manifold.tangentSpaceProdEquiv q v).1 = 0 := by
    rw [oneJetSlice_oneJetCoordZ]
    change mvfderiv _ (fun _ ↦ q.2) q.1 _ = 0; rw [mvfderiv_const]; rfl
  have hz1 : oneJetZDeriv IEuc1 Euc1 (oneJetCoordZ IEuc1 Euc1) q = 1 := by
    rw [oneJetZDeriv_oneJetCoordZ, ContMDiffMap.coe_one, Pi.one_apply]
  rw [hslice_z, zero_add, hz1, mul_one] at hprod
  exact hprod

private lemma mvfderiv_oneJetSlice_coordQ_apply (p : CotangentBundle IEuc1 Euc1) (z : ℝ)
    (v₁ : TangentSpace BEuc1 p) :
    mvfderiv BEuc1 (oneJetSlice (oneJetCoordQ 1 0) z) p v₁ =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ)
          (extChartAt BEuc1 (TotalSpace.mk' (Euc1 →L[ℝ] ℝ) (0 : Euc1) 0) p)
        (mfderiv BEuc1 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ))
          (extChartAt BEuc1 (TotalSpace.mk' (Euc1 →L[ℝ] ℝ) (0 : Euc1) 0)) p v₁)).1 0 := by
  let z₀ : CotangentBundle IEuc1 Euc1 := TotalSpace.mk' (Euc1 →L[ℝ] ℝ) (0 : Euc1) 0
  let L : (Euc1 × (Euc1 →L[ℝ] ℝ)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj 0 : Euc1 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ Euc1 (Euc1 →L[ℝ] ℝ))
  have hL : ⇑(oneJetSlice (oneJetCoordQ 1 0) z) = L ∘ extChartAt BEuc1 z₀ := funext fun q ↦ by
    simp only [Function.comp_apply, oneJetSlice_apply, oneJetCoordQ_apply, L,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      TauCeti.CotangentBundle.extChartAt_apply, EuclideanSpace.proj, PiLp.proj_apply]
    rfl
  rw [hL, mvfderiv_comp_apply p L.mdifferentiableAt
    (mdifferentiableAt_extChartAt (mem_eucCotangent_chartAt_source (n := 1) p)),
    mvfderiv_eq_fderiv_apply, L.fderiv]
  rfl

private lemma mvfderiv_oneJetSlice_coordP_apply (p : CotangentBundle IEuc1 Euc1) (z : ℝ)
    (v₁ : TangentSpace BEuc1 p) :
    mvfderiv BEuc1 (oneJetSlice (oneJetCoordP 1 0) z) p v₁ =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ)
          (extChartAt BEuc1 (TotalSpace.mk' (Euc1 →L[ℝ] ℝ) (0 : Euc1) 0) p)
        (mfderiv BEuc1 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ))
          (extChartAt BEuc1 (TotalSpace.mk' (Euc1 →L[ℝ] ℝ) (0 : Euc1) 0)) p v₁)).2
        (EuclideanSpace.basisFun (Fin 1) ℝ 0) := by
  let z₀ : CotangentBundle IEuc1 Euc1 := TotalSpace.mk' (Euc1 →L[ℝ] ℝ) (0 : Euc1) 0
  let L : (Euc1 × (Euc1 →L[ℝ] ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 1) ℝ 0)).comp
      (ContinuousLinearMap.snd ℝ Euc1 (Euc1 →L[ℝ] ℝ))
  have hL : ⇑(oneJetSlice (oneJetCoordP 1 0) z) = L ∘ extChartAt BEuc1 z₀ := funext fun q ↦ by
    simp only [Function.comp_apply, oneJetSlice_apply, oneJetCoordP_apply, L,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.apply_apply, TauCeti.CotangentBundle.extChartAt_apply,
      TangentBundle.symmL_model_space]
    rfl
  rw [hL, mvfderiv_comp_apply p L.mdifferentiableAt
    (mdifferentiableAt_extChartAt (mem_eucCotangent_chartAt_source (n := 1) p)),
    mvfderiv_eq_fderiv_apply, L.fderiv]
  rfl

private lemma mvfderiv_oneJet_coordP_apply (q : CotangentBundle IEuc1 Euc1 × ℝ)
    (v : TangentSpace JEuc1 q) :
    mvfderiv JEuc1 (oneJetCoordP 1 0) q v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ)
          (extChartAt BEuc1 (TotalSpace.mk' (Euc1 →L[ℝ] ℝ) (0 : Euc1) 0) q.1)
        (mfderiv BEuc1 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ))
          (extChartAt BEuc1 (TotalSpace.mk' (Euc1 →L[ℝ] ℝ) (0 : Euc1) 0)) q.1
          (TauCeti.Manifold.tangentSpaceProdEquiv q v).1)).2
        (EuclideanSpace.basisFun (Fin 1) ℝ 0) := by
  rw [mvfderiv_oneJet_prod_apply IEuc1 Euc1 (oneJetCoordP 1 0) q v]
  have hz0 : oneJetZDeriv IEuc1 Euc1 (oneJetCoordP 1 0) q = 0 := by
    rw [oneJetZDeriv_apply_eq_deriv]; simp only [oneJetCoordP_apply]
    exact deriv_const q.2 (q.1.2 ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q.1.proj).symm
      (EuclideanSpace.basisFun (Fin 1) ℝ 0)))
  rw [hz0, mul_zero, add_zero, mvfderiv_oneJetSlice_coordP_apply]

private lemma mfderiv_extChartAt_symm_comp_mfderiv_extChartAt_apply
    {p : CotangentBundle IEuc1 Euc1} (u : TangentSpace BEuc1 p) :
    let z₀ : CotangentBundle IEuc1 Euc1 := TotalSpace.mk' (Euc1 →L[ℝ] ℝ) (0 : Euc1) 0
    let Φ := extChartAt BEuc1 z₀
    mfderiv 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ)) BEuc1 Φ.symm (Φ p)
      (mfderiv BEuc1 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ)) Φ p u) = u := by
  intro z₀ Φ
  have htriv : p ∈ Φ.source := by
    rw [extChartAt_source]; exact mem_eucCotangent_chartAt_source (n := 1) p
  have hcomp := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := BEuc1) htriv
  have hDinv_eq : mfderivWithin 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ)) BEuc1 Φ.symm (range BEuc1) (Φ p) =
      mfderiv 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ)) BEuc1 Φ.symm (Φ p) := by
    rw [ModelWithCorners.range_eq_univ BEuc1, mfderivWithin_univ]
  rw [hDinv_eq] at hcomp
  have happ := congrArg (· u) hcomp
  change (mfderiv 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ)) BEuc1 Φ.symm (Φ p))
      ((mfderiv BEuc1 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ)) Φ p) u) = u at happ
  exact happ

private lemma prod_smulRight_eq_smulRight (q : CotangentBundle IEuc1 Euc1 × ℝ)
    (v : TangentSpace (ModelWithCorners.prod BEuc1 𝓘(ℝ)) q) :
    ((1 : ℝ →L[ℝ] ℝ).smulRight (TauCeti.Manifold.tangentSpaceProdEquiv q v).1).prod
      ((1 : ℝ →L[ℝ] ℝ).smulRight (TauCeti.Manifold.tangentSpaceProdEquiv q v).2) =
    (1 : ℝ →L[ℝ] ℝ).smulRight v := by
  apply ContinuousLinearMap.ext_ring
  rw [TauCeti.Manifold.tangentSpaceProdEquiv_apply]
  change (((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • v.1, ((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • v.2) =
    ((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • v
  rw [show ((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) = 1 from rfl, one_smul, one_smul, one_smul]
  rfl

private lemma euc1_clm_eq_smul_proj (ξ : Euc1 →L[ℝ] ℝ) (c : ℝ)
    (hξ : ξ (EuclideanSpace.basisFun (Fin 1) ℝ 0) = c) :
    ξ = c • (EuclideanSpace.proj 0 : Euc1 →L[ℝ] ℝ) := by
  ext v
  have hv : v = v 0 • EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
    ext i; fin_cases i; simp [EuclideanSpace.basisFun_apply]
  rw [hv, ξ.map_smul, hξ, smul_apply,
    (EuclideanSpace.proj 0 : Euc1 →L[ℝ] ℝ).map_smul, smul_eq_mul, smul_eq_mul]
  simp [EuclideanSpace.proj, EuclideanSpace.basisFun_apply]; ring

private lemma hasFDerivAt_oneJetDissipativeCurve_fst_chart (t : ℝ) :
    let z₀ : CotangentBundle IEuc1 Euc1 := TotalSpace.mk' (Euc1 →L[ℝ] ℝ) (0 : Euc1) 0
    let Φ := extChartAt BEuc1 z₀
    HasFDerivAt (Φ ∘ fun s : ℝ ↦ (oneJetDissipativeCurve s).1)
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (Real.exp (-t) • EuclideanSpace.basisFun (Fin 1) ℝ 0,
          (-Real.exp (-t)) • (EuclideanSpace.proj 0 : Euc1 →L[ℝ] ℝ))) t := by
  intro z₀ Φ
  have hchart : Φ ∘ (fun s : ℝ ↦ (oneJetDissipativeCurve s).1) = fun s : ℝ ↦
      ((1 - Real.exp (-s)) • EuclideanSpace.basisFun (Fin 1) ℝ 0,
        Real.exp (-s) • (EuclideanSpace.proj 0 : Euc1 →L[ℝ] ℝ)) := by
    funext s; rw [Function.comp_apply, TauCeti.CotangentBundle.extChartAt_apply]
    refine Prod.ext rfl ?_; ext v
    simp only [oneJetDissipativeCurve, TangentBundle.symmL_model_space,
      smul_apply, smul_eq_mul, EuclideanSpace.proj]; rfl
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have hq : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-s)) • EuclideanSpace.basisFun (Fin 1) ℝ 0)
      (Real.exp (-t) • EuclideanSpace.basisFun (Fin 1) ℝ 0) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-t)) t := by
      simpa using hexp.const_sub (1 : ℝ)
    exact h1.smul_const (EuclideanSpace.basisFun (Fin 1) ℝ 0)
  have hp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) • (EuclideanSpace.proj 0 : Euc1 →L[ℝ] ℝ))
      ((-Real.exp (-t)) • (EuclideanSpace.proj 0 : Euc1 →L[ℝ] ℝ)) t :=
    hexp.smul_const (EuclideanSpace.proj 0 : Euc1 →L[ℝ] ℝ)
  rw [hchart]
  exact (hq.hasFDerivAt.prodMk hp.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext_ring rfl)

private lemma oneJetDissipative_velocity_chart (t : ℝ) :
    let V := oneJetMetriplecticVectorField IEuc1 Euc1 oneJetDissipativeHamiltonian
    let γ := oneJetDissipativeCurve
    let z₀ : CotangentBundle IEuc1 Euc1 := TotalSpace.mk' (Euc1 →L[ℝ] ℝ) (0 : Euc1) 0
    let Φ := extChartAt BEuc1 z₀
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ (γ t).1)
        (mfderiv BEuc1 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ)) Φ (γ t).1
          (TauCeti.Manifold.tangentSpaceProdEquiv (γ t) (V (γ t))).1) =
      (Real.exp (-t) • EuclideanSpace.basisFun (Fin 1) ℝ 0,
        (-Real.exp (-t)) • (EuclideanSpace.proj 0 : Euc1 →L[ℝ] ℝ)) := by
  intro V γ z₀ Φ
  have hrates := oneJetDissipative_coordRates (γ t)
  have h1 : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ (γ t).1)
      (mfderiv BEuc1 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ)) Φ (γ t).1
        (TauCeti.Manifold.tangentSpaceProdEquiv (γ t) (V (γ t))).1)).1 =
      Real.exp (-t) • EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
    ext i; fin_cases i
    have hq0 := hrates.1; rw [oneJetDissipativeCurve_coordP] at hq0
    have hmfQ := mvfderiv_oneJet_prod_apply IEuc1 Euc1 (oneJetCoordQ 1 0) (γ t) (V (γ t))
    have hz0 : oneJetZDeriv IEuc1 Euc1 (oneJetCoordQ 1 0) (γ t) = 0 := by
      rw [oneJetZDeriv_apply_eq_deriv]; simp [oneJetCoordQ_apply]
    rw [hz0, mul_zero, add_zero, mvfderiv_oneJetSlice_coordQ_apply] at hmfQ
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ (γ t).1)
      (mfderiv BEuc1 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ)) Φ (γ t).1
        (TauCeti.Manifold.tangentSpaceProdEquiv (γ t) (V (γ t))).1)).1.ofLp 0 = _
    change mvfderiv JEuc1 (oneJetCoordQ 1 0) (γ t) (V (γ t)) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ (γ t).1)
        (mfderiv BEuc1 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ)) Φ (γ t).1
          (TauCeti.Manifold.tangentSpaceProdEquiv (γ t) (V (γ t))).1)).1.ofLp 0 at hmfQ
    rw [← hmfQ, hq0]; simp [EuclideanSpace.basisFun_apply]
  have h2 : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ (γ t).1)
      (mfderiv BEuc1 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ)) Φ (γ t).1
        (TauCeti.Manifold.tangentSpaceProdEquiv (γ t) (V (γ t))).1)).2 =
      (-Real.exp (-t)) • (EuclideanSpace.proj 0 : Euc1 →L[ℝ] ℝ) := by
    refine euc1_clm_eq_smul_proj _ (-Real.exp (-t)) ?_
    have hp0 := hrates.2.1
    rw [oneJetDissipativeCurve_coordP] at hp0
    exact (mvfderiv_oneJet_coordP_apply (γ t) (V (γ t))).symm.trans hp0
  exact Prod.ext h1 h2

private lemma hasMFDerivAt_oneJetDissipativeCurve_fst (t : ℝ) :
    let V := oneJetMetriplecticVectorField IEuc1 Euc1 oneJetDissipativeHamiltonian
    let γ := oneJetDissipativeCurve
    HasMFDerivAt 𝓘(ℝ) BEuc1 (fun s : ℝ ↦ (γ s).1) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (TauCeti.Manifold.tangentSpaceProdEquiv (γ t) (V (γ t))).1) := by
  intro V γ
  let z₀ : CotangentBundle IEuc1 Euc1 := TotalSpace.mk' (Euc1 →L[ℝ] ℝ) (0 : Euc1) 0
  let Φ := extChartAt BEuc1 z₀
  have htriv : (γ t).1 ∈ Φ.source := by
    rw [extChartAt_source]; exact mem_eucCotangent_chartAt_source (n := 1) (γ t).1
  have htrg : Φ (γ t).1 ∈ Φ.target := Φ.map_source htriv
  have hΦsymm : MDifferentiableAt 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ)) BEuc1 Φ.symm (Φ (γ t).1) := by
    have hW := mdifferentiableWithinAt_extChartAt_symm (I := BEuc1) htrg
    rwa [ModelWithCorners.range_eq_univ BEuc1, mdifferentiableWithinAt_univ] at hW
  have hcomp_m := HasMFDerivAt.comp t hΦsymm.hasMFDerivAt
    (hasFDerivAt_oneJetDissipativeCurve_fst_chart t).hasMFDerivAt
  have hγ₁_eq : Φ.symm ∘ (Φ ∘ fun s : ℝ ↦ (γ s).1) = fun s : ℝ ↦ (γ s).1 := funext fun s ↦
    Φ.left_inv (by rw [extChartAt_source]; exact mem_eucCotangent_chartAt_source (n := 1) (γ s).1)
  rw [hγ₁_eq] at hcomp_m
  refine hcomp_m.congr_mfderiv (comp_smulRight_one_tangent _ _ _ ?_)
  have hV1_chart := oneJetDissipative_velocity_chart t
  have hV1' : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ (γ t).1)).symm
      (Real.exp (-t) • EuclideanSpace.basisFun (Fin 1) ℝ 0,
        (-Real.exp (-t)) • (EuclideanSpace.proj 0 : Euc1 →L[ℝ] ℝ)) =
      mfderiv BEuc1 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ)) Φ (γ t).1
        (TauCeti.Manifold.tangentSpaceProdEquiv (γ t) (V (γ t))).1 :=
    (congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ (γ t).1)).symm hV1_chart.symm).trans
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (Φ (γ t).1)).symm_apply_apply _)
  exact (congrArg (mfderiv 𝓘(ℝ, Euc1 × (Euc1 →L[ℝ] ℝ)) BEuc1 Φ.symm (Φ (γ t).1)) hV1').trans
    (mfderiv_extChartAt_symm_comp_mfderiv_extChartAt_apply
      (TauCeti.Manifold.tangentSpaceProdEquiv (γ t) (V (γ t))).1)

private lemma hasMFDerivAt_oneJetDissipativeCurve_snd (t : ℝ) :
    let V := oneJetMetriplecticVectorField IEuc1 Euc1 oneJetDissipativeHamiltonian
    let γ := oneJetDissipativeCurve
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ ↦ (γ s).2) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (TauCeti.Manifold.tangentSpaceProdEquiv (γ t) (V (γ t))).2) := by
  intro V γ
  have hl : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
    simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * -2) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-2 * t)).comp t hl
  have h3 : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-2 * s)) / 2)
      (-(Real.exp (-2 * t) * -2) / 2) t := (h2.const_sub (1 : ℝ)).div_const 2
  have hval : -(Real.exp (-2 * t) * -2) / 2 = Real.exp (-2 * t) := by ring
  rw [hval] at h3
  have hd2 : HasDerivAt (fun s : ℝ ↦ (γ s).2) (Real.exp (-2 * t)) t := h3
  have hz2 : NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ t).2
      (TauCeti.Manifold.tangentSpaceProdEquiv (γ t) (V (γ t))).2 = Real.exp (-2 * t) := by
    rw [← mvfderiv_oneJetCoordZ_apply (γ t) (V (γ t)), (oneJetDissipative_coordRates (γ t)).2.2,
      oneJetDissipativeCurve_coordP, ← Real.exp_nat_mul, Nat.cast_ofNat]
    congr 1; ring
  have hfd := hd2.hasFDerivAt.hasMFDerivAt
  rw [← hz2] at hfd; exact hfd

private lemma isMIntegralCurve_oneJetDissipativeCurve :
    IsMIntegralCurve oneJetDissipativeCurve
      (oneJetMetriplecticVectorField IEuc1 Euc1 oneJetDissipativeHamiltonian) := fun t ↦
  ((hasMFDerivAt_oneJetDissipativeCurve_fst t).prodMk
    (hasMFDerivAt_oneJetDissipativeCurve_snd t)).congr_mfderiv
    (prod_smulRight_eq_smulRight (oneJetDissipativeCurve t) _)

/-- Concrete nontrivial dissipative witness on `J¹(EuclideanSpace ℝ (Fin 1))` with Hamiltonian
`H(q, p, z) = p^2 / 2 + z`: `V_{H, z}` is nonzero, admits `oneJetDissipativeCurve` as a global
integral curve conserving `H(γ t) = 1 / 2`, satisfies `d^{fib} H ≠ 0`, and produces entropy
strictly (`z(γ 0) = 0 < z(γ 1)` and `d/dt (z ∘ γ) t > 0`). -/
theorem exists_nontrivial_oneJetMetriplecticVectorField :
    let V := oneJetMetriplecticVectorField IEuc1 Euc1 oneJetDissipativeHamiltonian
    V ≠ 0 ∧
      IsMIntegralCurve oneJetDissipativeCurve V ∧
      (∀ t : ℝ, oneJetDissipativeHamiltonian (oneJetDissipativeCurve t) = 1 / 2) ∧
      (∀ t : ℝ, 0 < deriv (oneJetCoordZ IEuc1 Euc1 ∘ oneJetDissipativeCurve) t) ∧
      (∀ t : ℝ, fiberDeriv
        (oneJetSlice oneJetDissipativeHamiltonian (oneJetDissipativeCurve t).2)
        (oneJetDissipativeCurve t).1 ≠ 0) ∧
      (oneJetDissipativeCurve 0).2 < (oneJetDissipativeCurve 1).2 := by
  have hγ_int := isMIntegralCurve_oneJetDissipativeCurve
  have hH_const (t : ℝ) : oneJetDissipativeHamiltonian (oneJetDissipativeCurve t) = 1 / 2 := by
    rw [oneJetDissipativeHamiltonian_apply, oneJetDissipativeCurve_coordP]
    change (Real.exp (-t)) ^ 2 / 2 + (1 - Real.exp (-2 * t)) / 2 = 1 / 2
    rw [← Real.exp_nat_mul, Nat.cast_ofNat]
    have hmul : (2 : ℝ) * -t = -2 * t := by ring
    rw [hmul]; ring
  have hz_deriv (t : ℝ) :
      0 < deriv (oneJetCoordZ IEuc1 Euc1 ∘ oneJetDissipativeCurve) t := by
    have hd := TauCeti.Manifold.hasDerivAt_comp_curve
      ((oneJetCoordZ IEuc1 Euc1).contMDiff.mdifferentiableAt (by simp)) (hγ_int t)
    rw [(oneJetDissipative_coordRates (oneJetDissipativeCurve t)).2.2,
      oneJetDissipativeCurve_coordP] at hd
    rw [hd.deriv]; exact sq_pos_of_pos (Real.exp_pos (-t))
  have hfib_ne (t : ℝ) : fiberDeriv
      (oneJetSlice oneJetDissipativeHamiltonian (oneJetDissipativeCurve t).2)
      (oneJetDissipativeCurve t).1 ≠ 0 := by
    intro h0
    have hsq := (oneJetFiberMetricBideriv_self_eq_zero_iff_fiberDeriv IEuc1 Euc1
      oneJetDissipativeHamiltonian (oneJetDissipativeCurve t)).mpr h0
    have hmv := mvfderiv_oneJetCoordZ_oneJetMetriplecticVectorField IEuc1 Euc1
      oneJetDissipativeHamiltonian (oneJetDissipativeCurve t)
    rw [(oneJetDissipative_coordRates (oneJetDissipativeCurve t)).2.2,
      oneJetDissipativeCurve_coordP] at hmv
    rw [oneJetFiberMetricBideriv_apply, fiberMetricPairing_def, real_inner_self_eq_norm_sq,
      ← hmv] at hsq
    exact (sq_pos_of_pos (Real.exp_pos (-t))).ne' hsq
  have hV_ne : oneJetMetriplecticVectorField IEuc1 Euc1 oneJetDissipativeHamiltonian ≠ 0 := by
    intro h0
    have hz0 := (oneJetDissipative_coordRates (oneJetDissipativeCurve 0)).2.2
    rw [h0, ContMDiffSection.coe_zero, Pi.zero_apply, map_zero, oneJetDissipativeCurve_coordP,
      neg_zero, Real.exp_zero, one_pow] at hz0
    exact zero_ne_one hz0
  have hz_lt : (oneJetDissipativeCurve 0).2 < (oneJetDissipativeCurve 1).2 := by
    change (1 - Real.exp (-2 * 0)) / 2 < (1 - Real.exp (-2 * 1)) / 2
    have hexp : Real.exp (-2 * (1 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    simp only [mul_zero, Real.exp_zero, sub_self, zero_div, mul_one] at hexp ⊢
    linarith
  exact ⟨hV_ne, hγ_int, hH_const, hz_deriv, hfib_ne, hz_lt⟩

end Fin1Witness

end PaperLib.Metriplectic.Euclidean
