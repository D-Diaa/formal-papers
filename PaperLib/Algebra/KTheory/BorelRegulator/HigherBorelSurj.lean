/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.BorelCechHomotopy
public import PaperLib.Algebra.KTheory.BorelRegulator.HigherKugaHodge

import all PaperLib.Algebra.KTheory.BorelRegulator.BorelCechHomotopy
import all PaperLib.Algebra.KTheory.BorelRegulator.BorelStableCohomology
import all PaperLib.Algebra.KTheory.BorelRegulator.BottTuDescent
import all PaperLib.Algebra.KTheory.BorelRegulator.GardingOrbit
import all PaperLib.Algebra.KTheory.BorelRegulator.ProductGardingMollifier
import all PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.RepresentationTheory.Continuous.InvariantComplement

/-!
# Stable-Range Surjectivity of the Congruence Borel Map

Proves under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`BorelCechHomotopy`, `BottTuL2`, and `HigherKugaHodge`, the unconditional stable-range
surjectivity of `borelStableMapCong F₀ N q` for `12 ≤ N` and `4 * q + 5 < N`:
1. Invariant–orthogonal Hodge decomposition (`hodge_decomp_fundKoopman`),
2. Finite-dimensional `CongProdGroup`-invariant Čech cocycle closure
   (`borelStableMap_cong_surjective`).
-/

public noncomputable section

open CategoryTheory Filter Function Matrix MeasureTheory Metric Module NumberField Set Topology
open PaperLib.Algebra.KTheory.BorelRegulator.AvgBottTu
open PaperLib.Algebra.KTheory.BorelRegulator.AvgFormBound
open PaperLib.Algebra.KTheory.BorelRegulator.AvgPoincare
open PaperLib.Algebra.KTheory.BorelRegulator.BorelCechHomotopy
open PaperLib.Algebra.KTheory.BorelRegulator.BorelStableCohomology
open PaperLib.Algebra.KTheory.BorelRegulator.BottTuDescent
open PaperLib.Algebra.KTheory.BorelRegulator.BottTuForms
open PaperLib.Algebra.KTheory.BorelRegulator.BottTuL2
open PaperLib.Algebra.KTheory.BorelRegulator.CartanCoframe
open PaperLib.Algebra.KTheory.BorelRegulator.CartanPoincareGrowth
open PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open PaperLib.Algebra.KTheory.BorelRegulator.GardingDiff
open PaperLib.Algebra.KTheory.BorelRegulator.GardingEvalLift
open PaperLib.Algebra.KTheory.BorelRegulator.GardingRep
open PaperLib.Algebra.KTheory.BorelRegulator.HigherKugaHodge
open PaperLib.Algebra.KTheory.BorelRegulator.HigherSiegelMoment
open PaperLib.Algebra.KTheory.BorelRegulator.KoopmanFormBridge
open PaperLib.Algebra.KTheory.BorelRegulator.KoopmanFrameEval
open PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar
open PaperLib.Algebra.KTheory.BorelRegulator.ProductGardingMollifier
open PaperLib.Algebra.KTheory.BorelRegulator.ProductHodgeSplit
open PaperLib.Algebra.KTheory.BorelRegulator.ProductKugaForms
open PaperLib.Algebra.KTheory.BorelRegulator.ProductSpectralGap
open PaperLib.Algebra.KTheory.BorelRegulator.SiegelVoronoiFinite
open PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCechComplex
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiConvexCover
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCuspForms
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiPartitionUnity
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.ArithmeticFiniteGen
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceSiegelDomain
open PaperLib.Algebra.KTheory.GarlandSiegel.CuspCocycleModerate
open PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox
open PaperLib.Algebra.KTheory.GarlandSiegel.SiegelKoopmanShapiro
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace
open PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve
open TauCeti
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Matrix MatrixGroups
  Matrix.Norms.L2Operator NNReal NumberField Pointwise
open scoped PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open scoped PaperLib.Algebra.KTheory.BorelRegulator.GardingRep
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace PaperLib.Algebra.KTheory.BorelRegulator.HigherBorelSurj

/-! ### 1. Invariant–Orthogonal Hodge Decomposition on `fundKoopman` -/

section FundKoopmanHodge

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

section LieComp

variable {𝕜 : Type} [RCLike 𝕜] {M₁ M₂ : Type}
  [NormedAddCommGroup M₁] [NormedSpace ℝ M₁] [NormedAddCommGroup M₂] [NormedSpace ℝ M₂]
  {ρ₁ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) M₁}
  {ρ₂ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) M₂}

private theorem hasLieDeriv_comp_clm (T : M₁ →L[ℝ] M₂) (hT : ∀ g v, T (ρ₁ g v) = ρ₂ g (T v))
    {X : Matrix (Fin N) (Fin N) 𝕜} {hX : X.trace = 0} {v w : M₁}
    (h : HasLieDeriv ρ₁ X hX v w) : HasLieDeriv ρ₂ X hX (T v) (T w) := by
  have hd : HasDerivAt (fun t : ℝ ↦
      T (ρ₁ (slExp (t • X) (by rw [Matrix.trace_smul, hX, smul_zero])) v)) (T w) 0 :=
    T.hasFDerivAt.comp_hasDerivAt 0 h
  exact hd.congr_of_eventuallyEq (.of_forall fun t ↦ (hT _ v).symm)

private theorem isDiffVec_comp_clm (T : M₁ →L[ℝ] M₂) (hT : ∀ g v, T (ρ₁ g v) = ρ₂ g (T v))
    {v : M₁} (hv : IsDiffVec ρ₁ v) : IsDiffVec ρ₂ (T v) := by
  obtain ⟨L, hL⟩ := hv
  exact ⟨T.toLinearMap.comp L, fun X hX ↦ hasLieDeriv_comp_clm T hT (hL X hX)⟩

private theorem lieDeriv_comp_clm (T : M₁ →L[ℝ] M₂) (hT : ∀ g v, T (ρ₁ g v) = ρ₂ g (T v))
    {X : Matrix (Fin N) (Fin N) 𝕜} {hX : X.trace = 0} {v : M₁} (hv : IsDiffVec ρ₁ v) :
    lieDeriv ρ₂ X hX (T v) = T (lieDeriv ρ₁ X hX v) :=
  (hasLieDeriv_comp_clm T hT (isDiffVec_hasDeriv hv X hX)).eq_lieDeriv

end LieComp

private theorem convOp_comp_clm {𝕜 : Type} [RCLike 𝕜]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {M₁ M₂ : Type} [NormedAddCommGroup M₁] [InnerProductSpace ℝ M₁] [CompleteSpace M₁]
    [NormedAddCommGroup M₂] [InnerProductSpace ℝ M₂] [CompleteSpace M₂]
    {ρ₁ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) M₁}
    {ρ₂ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) M₂}
    (hsc₁ : ρ₁.IsJointlyContinuous) (T : M₁ →L[ℝ] M₂) (hT : ∀ g v, T (ρ₁ g v) = ρ₂ g (T v))
    {f : Matrix (Fin N) (Fin N) 𝕜 → ℝ}
    (hf : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f g.1))
    (hfc : HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f g.1)) (v : M₁) :
    T (convOp μ ρ₁ f v) = convOp μ ρ₂ f (T v) := by
  rw [convOp_def, convOp_def, ← T.integral_comp_comm (integrable_conv μ hsc₁ hf hfc v)]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  dsimp only; rw [map_smul, hT g v]

private theorem gardingProdSub_comp_clm
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {M₁ M₂ : Type} [NormedAddCommGroup M₁] [InnerProductSpace ℝ M₁] [CompleteSpace M₁]
    [NormedAddCommGroup M₂] [InnerProductSpace ℝ M₂] [CompleteSpace M₂]
    {ρ₁ : ContRepresentation ℝ (ArchProd F₀ N) M₁}
    {ρ₂ : ContRepresentation ℝ (ArchProd F₀ N) M₂}
    (hsc₁ : ρ₁.IsJointlyContinuous) (T : M₁ →L[ℝ] M₂) (hT : ∀ g v, T (ρ₁ g v) = ρ₂ g (T v))
    {v : M₁} (hv : v ∈ gardingProdSub μR μC ρ₁) : T v ∈ gardingProdSub μR μC ρ₂ := by
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hv
  rintro _ ⟨fR, fC, w, hfR, hfC, rfl⟩
  have hcl : ∀ (ps : List (ProdPlace F₀)) (u : M₁),
      T (convList μR μC ρ₁ fR fC ps u) = convList μR μC ρ₂ fR fC ps (T u) := fun ps ↦ by
    induction ps with
    | nil => intro u; rfl
    | cons p ps ih =>
        intro u; rcases p with w₀ | w₀
        · exact (convOp_comp_clm μR (hsc₁.restrict (realFactorHom F₀ N w₀)) T (fun _ v ↦ hT _ v)
            ((GardingOrbit.contDiff_l2Op_of_opNorm (hfR w₀).1).continuous.comp
              continuous_subtype_val) (hfR w₀).2 _).trans (congrArg _ (ih u))
        · exact (convOp_comp_clm μC (hsc₁.restrict (cpxFactorHom F₀ N w₀)) T (fun _ v ↦ hT _ v)
            ((GardingOrbit.contDiff_l2Op_of_opNorm (hfC w₀).1).continuous.comp
              continuous_subtype_val) (hfC w₀).2 _).trans (congrArg _ (ih u))
  rw [hcl]; exact Submodule.subset_span ⟨fR, fC, T w, hfR, hfC, rfl⟩

omit [NumberField F₀] in
private theorem starProjection_invariants_comm {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) [ρ.invariants.HasOrthogonalProjection] (g : ArchProd F₀ N) (v : W) :
    ρ.invariants.starProjection (ρ g v) = ρ.invariants.starProjection v :=
  (hunit.starProjection_apply_comm (fun g' _ hw g'' ↦ by rw [hw g', hw g'']) g v).trans
    (ρ.invariants.starProjection_apply_mem v g)

private theorem hodge_decomp_hilbert (hN : 12 ≤ N) {r : ℕ} (hq : 4 * (r + 1) < N + 2)
    [MeasurableSpace SL(N, ℝ)] [BorelSpace SL(N, ℝ)]
    [MeasurableSpace SL(N, ℂ)] [BorelSpace SL(N, ℂ)]
    (μR : Measure SL(N, ℝ)) [μR.IsHaarMeasure] (μC : Measure SL(N, ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) [ρ.invariants.HasOrthogonalProjection]
    {ξ : ProdFormSpace F₀ N W (r + 1)} (hξ : ξ ∈ prodFormSub ρ (r + 1))
    (hdξ : IsDiffProdForm ρ (r + 1) ξ) (hclosed : extProd ρ (r + 1) ξ = 0) :
    ∃ ηs : ℕ → ProdFormSpace F₀ N W r,
      (∀ n, ηs n ∈ prodFormSub ρ r ∧ IsGardingProdForm μR μC ρ r (ηs n)) ∧
      Tendsto (fun n ↦ extProd ρ r (ηs n)) atTop
        (𝓝 (ξ - WithLp.toLp 2 fun I ↦ ρ.invariants.starProjection (ξ I))) := by
  have _ : CompleteSpace (ρ.invariants)ᗮ := (ρ.invariants.isClosed_orthogonal).completeSpace_coe
  let Pinv : W →L[ℝ] W := ρ.invariants.starProjection
  let ρO : ContRepresentation ℝ (ArchProd F₀ N) ↥(ρ.invariants)ᗮ := hunit.invariantsOrthogonal
  have hscO : ρO.IsJointlyContinuous := by
    rw [ContRepresentation.isJointlyContinuous_iff, Topology.IsInducing.subtypeVal.continuous_iff]
    exact (hsc.continuous_comp continuous_fst (continuous_subtype_val.comp continuous_snd)).congr
      fun p ↦ (hunit.coe_invariantsOrthogonal_apply p.1 p.2).symm
  let Q : W →L[ℝ] ↥(ρ.invariants)ᗮ :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ ⟨v - Pinv v, Submodule.sub_starProjection_mem_orthogonal v⟩
        map_add' := fun u v ↦ Subtype.ext (by simp [map_add]; abel)
        map_smul' := fun c v ↦ Subtype.ext (by simp [map_smul, smul_sub]) }
      (1 + ‖Pinv‖) fun v ↦ by
        change ‖v - Pinv v‖ ≤ _
        calc ‖v - Pinv v‖ ≤ ‖v‖ + ‖Pinv v‖ := norm_sub_le _ _
          _ ≤ 1 * ‖v‖ + ‖Pinv‖ * ‖v‖ := by linarith [Pinv.le_opNorm v]
          _ = (1 + ‖Pinv‖) * ‖v‖ := by ring
  have hQ_comm : ∀ g (v : W), Q (ρ g v) = ρO g (Q v) := fun g v ↦ by
    apply Subtype.ext; rw [hunit.coe_invariantsOrthogonal_apply]
    change ρ g v - Pinv (ρ g v) = ρ g (v - Pinv v)
    rw [starProjection_invariants_comm hunit, map_sub, ρ.invariants.starProjection_apply_mem v g]
  let ι : ↥(ρ.invariants)ᗮ →L[ℝ] W := (ρ.invariants)ᗮ.subtypeL
  have hι_comm : ∀ g u, ι (ρO g u) = ρ g (ι u) := hunit.coe_invariantsOrthogonal_apply
  let ξO : ProdFormSpace F₀ N ↥(ρ.invariants)ᗮ (r + 1) := WithLp.toLp 2 fun I ↦ Q (ξ I)
  have hξO_mem : ξO ∈ prodFormSub ρO (r + 1) := ⟨fun σ I ↦ by
    change Q (ξ (I ∘ σ)) = ((Equiv.Perm.sign σ : ℤ) : ℝ) • Q (ξ I); rw [hξ.1 σ I, map_smul],
    fun k hk I ↦ by
      change ρO k (Q (ξ I)) = ∑ J, (∏ i, conjMatProd k hk (I i) (J i)) • Q (ξ J)
      rw [← hQ_comm k (ξ I), hξ.2 k hk I, map_sum]
      exact Finset.sum_congr rfl fun J _ ↦ map_smul Q _ _⟩
  have hdξO : IsDiffProdForm ρO (r + 1) ξO := fun I ↦
    ⟨fun w ↦ isDiffVec_comp_clm Q (fun _ v ↦ hQ_comm _ v) ((hdξ I).1 w),
     fun w ↦ isDiffVec_comp_clm Q (fun _ v ↦ hQ_comm _ v) ((hdξ I).2 w)⟩
  have hclO : extProd ρO (r + 1) ξO = 0 := by
    apply WithLp.ofLp_injective; funext I
    change ∑ j : Fin (r + 2), ((-1 : ℝ) ^ (j : ℕ)) •
      lieDerivSym ρO (I j) (Q (ξ (I ∘ j.succAbove))) = 0
    have hterm : ∀ j : Fin (r + 2),
        lieDerivSym ρO (I j) (Q (ξ (I ∘ j.succAbove))) =
          Q (lieDerivSym ρ (I j) (ξ (I ∘ j.succAbove))) := fun j ↦ by
      rcases I j with ⟨w, a⟩ | ⟨w, a⟩
      · exact lieDeriv_comp_clm Q (fun _ v ↦ hQ_comm _ v) (hX := (symBasis ℝ N a).tr) ((hdξ _).1 w)
      · exact lieDeriv_comp_clm Q (fun _ v ↦ hQ_comm _ v) (hX := (symBasis ℂ N a).tr) ((hdξ _).2 w)
    simp_rw [hterm, ← map_smul, ← map_sum]
    have h0 := congrFun (congrArg WithLp.ofLp hclosed) I
    change Q (∑ j : Fin (r + 2), ((-1 : ℝ) ^ (j : ℕ)) •
      lieDerivSym ρ (I j) (ξ (I ∘ j.succAbove))) = 0
    rw [show (∑ j : Fin (r + 2), ((-1 : ℝ) ^ (j : ℕ)) •
        lieDerivSym ρ (I j) (ξ (I ∘ j.succAbove))) = 0 from h0, map_zero]
  obtain ⟨_, ηsO, _, hηsO_mem, _, hdO_tend⟩ := hodge_approx_prim_prod (by omega) hq μR μC
    hunit.isUnitary_invariantsOrthogonal hscO hunit.invariants_invariantsOrthogonal
    hξO_mem hdξO hclO
  let ηs : ℕ → ProdFormSpace F₀ N W r := fun n ↦ WithLp.toLp 2 fun J ↦ ι (ηsO n J)
  refine ⟨ηs, fun n ↦ ⟨⟨fun σ J ↦ by
    change ι (ηsO n (J ∘ σ)) = ((Equiv.Perm.sign σ : ℤ) : ℝ) • ι (ηsO n J)
    rw [(hηsO_mem n).1.1 σ J, map_smul], fun k hk J ↦ by
    change ρ k (ι (ηsO n J)) = ∑ K, (∏ i, conjMatProd k hk (J i) (K i)) • ι (ηsO n K)
    rw [← hι_comm, (hηsO_mem n).1.2 k hk J, map_sum]
    exact Finset.sum_congr rfl fun K _ ↦ map_smul ι _ _⟩,
    fun J ↦ gardingProdSub_comp_clm μR μC hscO ι hι_comm ((hηsO_mem n).2 J)⟩, ?_⟩
  have hext : ∀ n, extProd ρ r (ηs n) = WithLp.toLp 2 fun I ↦ ι (extProd ρO r (ηsO n) I) :=
    fun n ↦ by
      apply WithLp.ofLp_injective; funext I
      change ∑ j : Fin (r + 1), ((-1 : ℝ) ^ (j : ℕ)) •
          lieDerivSym ρ (I j) (ι (ηsO n (I ∘ j.succAbove))) =
        ι (∑ j : Fin (r + 1), ((-1 : ℝ) ^ (j : ℕ)) •
          lieDerivSym ρO (I j) (ηsO n (I ∘ j.succAbove)))
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul]; congr 1
      have hdg := gardingProd_isDiffProd μR μC hunit.isUnitary_invariantsOrthogonal hscO
        ((hηsO_mem n).2 (I ∘ j.succAbove))
      rcases I j with ⟨w, a⟩ | ⟨w, a⟩
      · exact lieDeriv_comp_clm ι (fun _ u ↦ hι_comm _ u) (hX := (symBasis ℝ N a).tr) (hdg.1 w)
      · exact lieDeriv_comp_clm ι (fun _ u ↦ hι_comm _ u) (hX := (symBasis ℂ N a).tr) (hdg.2 w)
  have hlim : ξ - WithLp.toLp 2 (fun I ↦ Pinv (ξ I)) = WithLp.toLp 2 fun I ↦ ι (ξO I) := by
    apply WithLp.ofLp_injective; funext I; rfl
  simp_rw [hext]; rw [hlim]
  exact (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun I ↦
    ι.continuous.comp (PiLp.continuous_apply 2 _ I))).tendsto ξO).comp hdO_tend

/-- **Invariant–Orthogonal Smooth Hodge Decomposition on `fundKoopman`**: for `12 ≤ N` and
`4 * (r + 1) < N + 2`, every closed `C¹` `K_∞`-equivariant `(r + 1)`-form `ξ` in `fundKoopman`
decomposes into an invariant Cartan form `φ : InvCartanForm F₀ N (r + 1)` plus an `L²`-limit of
exterior derivatives `extProd ρK r (ηs n)` of Gårding `r`-forms (`\label{thm:br-hbs-hodge}`). -/
theorem hodge_decomp_fundKoopman (hN : 12 ≤ N) {r : ℕ} (hq : 4 * (r + 1) < N + 2)
    [MeasurableSpace SL(N, ℝ)] [BorelSpace SL(N, ℝ)]
    [MeasurableSpace SL(N, ℂ)] [BorelSpace SL(N, ℂ)]
    (μR : Measure SL(N, ℝ)) [μR.IsHaarMeasure] (μC : Measure SL(N, ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N)
    {ξ : ProdFormSpace F₀ N
      (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) (r + 1)}
    (hξ : ξ ∈ prodFormSub (fundKoopman (by omega) (archProdHaar μR μC) C) (r + 1))
    (hdξ : IsDiffProdForm (fundKoopman (by omega) (archProdHaar μR μC) C) (r + 1) ξ)
    (hclosed : extProd (fundKoopman (by omega) (archProdHaar μR μC) C) (r + 1) ξ = 0) :
    ∃ (φ : InvCartanForm F₀ N (r + 1))
      (ηs : ℕ → ProdFormSpace F₀ N
        (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) r),
      (∀ n, ηs n ∈ prodFormSub (fundKoopman (by omega) (archProdHaar μR μC) C) r ∧
        IsGardingProdForm μR μC (fundKoopman (by omega) (archProdHaar μR μC) C) r (ηs n)) ∧
      Tendsto (fun n ↦ extProd (fundKoopman (by omega) (archProdHaar μR μC) C) r (ηs n)) atTop
        (𝓝 (ξ - WithLp.toLp 2 fun I ↦
          constFundLp hN (archProdHaar μR μC) C
            (φ.1 (fun i ↦ (2 : ℝ) • prodSymCartan (I i))))) := by
  let μ := archProdHaar (F₀ := F₀) (N := N) μR μC
  have _ : BorelSpace (ArchProd F₀ N) := borelSpace_archProd
  have _ : μ.IsHaarMeasure := isHaarMeasure_archProdHaar μR μC
  let W := Lp ℝ 2 (μ.restrict C.fundDom); let ρK := fundKoopman (by omega : 5 ≤ N) μ C
  have hunit : ρK.IsUnitary := unitary_fundKoopman (by omega) μ C
  have hinv_cl : IsClosed (ρK.invariants : Set W) := by
    rw [show (ρK.invariants : Set W) = ⋂ g : ArchProd F₀ N, { v : W | ρK g v = v } from
      Set.ext fun _ ↦ by simp [ContRepresentation.mem_invariants]]
    exact isClosed_iInter fun g ↦ isClosed_eq (ρK g).continuous continuous_id
  have _ : CompleteSpace ρK.invariants := hinv_cl.completeSpace_coe
  have _ : ρK.invariants.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  let Pinv : W →L[ℝ] W := ρK.invariants.starProjection
  let ξ_inv : ProdFormSpace F₀ N W (r + 1) := WithLp.toLp 2 fun I ↦ Pinv (ξ I)
  have hξ_inv_mem : ξ_inv ∈ prodFormSub ρK (r + 1) := ⟨fun σ I ↦ by
    change Pinv (ξ (I ∘ σ)) = ((Equiv.Perm.sign σ : ℤ) : ℝ) • Pinv (ξ I); rw [hξ.1 σ I, map_smul],
    fun k hk I ↦ by
      change ρK k (Pinv (ξ I)) = ∑ J, (∏ i, conjMatProd k hk (I i) (J i)) • Pinv (ξ J)
      rw [ρK.invariants.starProjection_apply_mem (ξ I) k,
        ← starProjection_invariants_comm hunit k (ξ I), hξ.2 k hk I, map_sum]
      exact Finset.sum_congr rfl fun J _ ↦ map_smul Pinv _ _⟩
  obtain ⟨φ, hφ⟩ := exists_invCartanForm_of_invariants hN μ C hξ_inv_mem
    fun I ↦ ρK.invariants.starProjection_apply_mem (ξ I)
  obtain ⟨ηs, hηs, htend⟩ :=
    hodge_decomp_hilbert hN hq μR μC hunit (cont_fundKoopman hN μ C) hξ hdξ hclosed
  refine ⟨φ, ηs, hηs, ?_⟩
  have heq : (WithLp.toLp 2 fun I ↦ constFundLp hN μ C
      (φ.1 (fun i ↦ (2 : ℝ) • prodSymCartan (I i))) : ProdFormSpace F₀ N W (r + 1)) =
      WithLp.toLp 2 fun I ↦ Pinv (ξ I) := by
    apply WithLp.ofLp_injective; funext I; exact (hφ I).symm
  rw [heq]; exact htend

end FundKoopmanHodge

/-! ### 3. Intersecting Face Tuples & Stable-Range Surjectivity -/

/-- Intersecting `(r + 2)`-tuples of Voronoi faces (`\label{def:br-hbs-inter}`). -/
@[expose]
def InterTuple (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N) (r : ℕ) : Type :=
  { T : Fin (r + 2) → VoronoiFace F₀ N //
      (⋂ i : Fin (r + 2), voronoiConvCover F₀ hN (T i)).Nonempty }

section StableSurjectivity

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- Diagonal `CongProdGroup F₀ N`-action on `InterTuple F₀ hN r` (`\label{def:br-hbs-inter}`). -/
scoped instance instMulActionInterTuple (hN : 1 ≤ N) (r : ℕ) :
    MulAction (CongProdGroup F₀ N) (InterTuple F₀ hN r) where
  smul p T := ⟨fun i ↦ p • T.1 i, by
    obtain ⟨q, hq⟩ := T.2
    refine ⟨hermDualAct F₀ (congProdToGL F₀ N p).1 q, Set.mem_iInter.mpr fun i ↦ ?_⟩
    exact (mem_voronoiConvCover_smul_iff hN p (T.1 i) q).mpr (Set.mem_iInter.mp hq i)⟩
  one_smul T := Subtype.ext (funext fun i ↦ one_smul _ (T.1 i))
  mul_smul p₁ p₂ T := Subtype.ext (funext fun i ↦ mul_smul p₁ p₂ (T.1 i))

/-- Finiteness of faces whose Voronoi convex cover meets that of a fixed face `S₀`
(`\label{lem:br-hbs-inter}`). -/
private theorem finite_intersecting_faces (hN : 1 ≤ N) (S₀ : VoronoiFace F₀ N) :
    { S : VoronoiFace F₀ N |
      (voronoiConvCover F₀ hN S₀ ∩ voronoiConvCover F₀ hN S).Nonempty }.Finite := by
  classical
  have hupper := finite_upper_voronoiFaces hN S₀
  let Vfin : Finset (Fin N → 𝓞 F₀) := hupper.toFinset.biUnion VoronoiFace.vecs
  have hsub : VoronoiFace.vecs ''
      { S : VoronoiFace F₀ N | (voronoiConvCover F₀ hN S₀ ∩ voronoiConvCover F₀ hN S).Nonempty } ⊆
      (Vfin.powerset : Set (Finset (Fin N → 𝓞 F₀))) := by
    rintro _ ⟨S, ⟨q, hq₀, hqS⟩, rfl⟩
    have hq : q ∈ archCone F₀ N := hq₀.1
    refine Finset.mem_powerset.mpr fun v hv ↦ Finset.mem_biUnion.mpr ?_
    let M : VoronoiFace F₀ N := ⟨faceFinset F₀ hN hq, q, hq, Set.Finite.coe_toFinset _⟩
    have hS₀M : S₀ ≤ M :=
      (mem_star_sub F₀ hN S₀ ⟨q, hq⟩).mp (voronoiConvCover_subset_star hN S₀ hq₀)
    have hSM : S ≤ M := (mem_star_sub F₀ hN S ⟨q, hq⟩).mp (voronoiConvCover_subset_star hN S hqS)
    exact ⟨M, (Set.Finite.mem_toFinset _).mpr hS₀M, hSM hv⟩
  exact ((Vfin.powerset.finite_toSet).subset hsub).of_finite_image
    fun _ _ _ _ h ↦ VoronoiFace.ext h

/-- Finiteness of `CongProdGroup F₀ N`-orbits on `InterTuple F₀ hN r` (`5 ≤ N`)
(`\label{thm:br-hbs-orbits}`). -/
theorem finite_orbits_interTuple (hN : 5 ≤ N) (r : ℕ) :
    Finite (MulAction.orbitRel.Quotient (CongProdGroup F₀ N)
      (InterTuple F₀ (by omega : 1 ≤ N) r)) := by
  classical
  have hN1 : 1 ≤ N := by omega
  have _ : Finite (MulAction.orbitRel.Quotient (CongProdGroup F₀ N) (VoronoiFace F₀ N)) :=
    finite_orbits_congProd_face F₀ hN
  let Q₀ := MulAction.orbitRel.Quotient (CongProdGroup F₀ N) (VoronoiFace F₀ N)
  let Nbr (o : Q₀) : Type :=
    { S : VoronoiFace F₀ N // (voronoiConvCover F₀ hN1 o.out ∩ voronoiConvCover F₀ hN1 S).Nonempty }
  have _ : ∀ o : Q₀, Finite (Nbr o) := fun o ↦ (finite_intersecting_faces hN1 o.out).to_subtype
  let B : Type := Σ o : Q₀, Fin (r + 2) → Nbr o
  have _ : Finite B := inferInstance
  let f : InterTuple F₀ hN1 r → B := fun T ↦
    ⟨Quotient.mk (MulAction.orbitRel (CongProdGroup F₀ N) (VoronoiFace F₀ N)) (T.1 0),
     fun i ↦ ⟨(faceOrbitElem (T.1 0))⁻¹ • T.1 i, by
      obtain ⟨q, hq⟩ := T.2
      let p := (faceOrbitElem (T.1 0))⁻¹
      refine ⟨hermDualAct F₀ (congProdToGL F₀ N p).1 q, ?_, ?_⟩
      · have h0 : p • T.1 0 = (Quotient.mk (MulAction.orbitRel (CongProdGroup F₀ N)
            (VoronoiFace F₀ N)) (T.1 0)).out := by
          dsimp only [p]; rw [inv_smul_eq_iff]; exact (faceOrbitElem_smul (T.1 0)).symm
        rw [← h0]
        exact (mem_voronoiConvCover_smul_iff hN1 p (T.1 0) q).mpr (Set.mem_iInter.mp hq 0)
      · exact (mem_voronoiConvCover_smul_iff hN1 p (T.1 i) q).mpr (Set.mem_iInter.mp hq i)⟩⟩
  have hf_inv : ∀ (p : CongProdGroup F₀ N) (T : InterTuple F₀ hN1 r), f (p • T) = f T := by
    intro p T
    have hq : Quotient.mk (MulAction.orbitRel (CongProdGroup F₀ N) (VoronoiFace F₀ N)) (p • T.1 0) =
        Quotient.mk (MulAction.orbitRel (CongProdGroup F₀ N) (VoronoiFace F₀ N)) (T.1 0) :=
      Quotient.sound ⟨p, rfl⟩
    have hsigma : ∀ (o₁ o₂ : Q₀) (ho : o₁ = o₂) (u₁ : Fin (r + 2) → Nbr o₁)
        (u₂ : Fin (r + 2) → Nbr o₂), (∀ i, (u₁ i).1 = (u₂ i).1) →
        (⟨o₁, u₁⟩ : B) = ⟨o₂, u₂⟩ := by
      rintro o _ rfl u₁ u₂ h; congr 1; funext i; exact Subtype.ext (h i)
    refine hsigma _ _ hq _ _ fun i ↦ ?_
    change (faceOrbitElem (p • T.1 0))⁻¹ • (p • T.1 i) = (faceOrbitElem (T.1 0))⁻¹ • T.1 i
    rw [faceOrbitElem_smul_left hN1 p (T.1 0), _root_.mul_inv_rev, mul_smul, inv_smul_smul]
  let desc : MulAction.orbitRel.Quotient (CongProdGroup F₀ N) (InterTuple F₀ hN1 r) → B :=
    Quotient.lift f fun T₁ T₂ ⟨p, hp⟩ ↦ by rw [← hp, hf_inv]
  have hdesc_inj : Function.Injective desc := fun q₁ q₂ hq ↦
    Quotient.inductionOn₂' q₁ q₂ (fun T₁ T₂ h ↦ by
      have hsub : ∀ i, ((faceOrbitElem (T₁.1 0))⁻¹ • T₁.1 i) =
          ((faceOrbitElem (T₂.1 0))⁻¹ • T₂.1 i) := fun i ↦ congrArg (fun b : B ↦ (b.2 i).1) h
      refine Quotient.sound ⟨faceOrbitElem (T₁.1 0) * (faceOrbitElem (T₂.1 0))⁻¹, Subtype.ext ?_⟩
      funext i
      change (faceOrbitElem (T₁.1 0) * (faceOrbitElem (T₂.1 0))⁻¹) • T₂.1 i = T₁.1 i
      rw [mul_smul, ← hsub i, smul_inv_smul]) hq
  exact Finite.of_injective desc hdesc_inj

/-- Extend a cochain on `InterTuple F₀ hN r` by zero to all `(r + 2)`-tuples of Voronoi faces
(`\label{def:br-hbs-inter}`). -/
@[expose]
def extendZero (hN : 1 ≤ N) {r : ℕ} (c : InterTuple F₀ hN r → ℝ) :
    (Fin (r + 2) → VoronoiFace F₀ N) → ℝ := by
  classical
  exact fun T ↦
    if h : (⋂ i : Fin (r + 2), voronoiConvCover F₀ hN (T i)).Nonempty then c ⟨T, h⟩ else 0

/-- Restrict a Čech cochain to intersecting tuples `InterTuple F₀ hN r`
(`\label{def:br-hbs-inter}`). -/
@[expose]
def restrictInter (hN : 1 ≤ N) {r : ℕ} (a : (Fin (r + 2) → VoronoiFace F₀ N) → ℝ) :
    InterTuple F₀ hN r → ℝ :=
  fun T ↦ a T.1

/-- `cechForm` depends only on the restriction to intersecting tuples `InterTuple`
(`\label{lem:br-hbs-extzero}`). -/
@[simp]
theorem cechForm_extendZero_restrict (hN : 1 ≤ N) {r : ℕ}
    (a : (Fin (r + 2) → VoronoiFace F₀ N) → ℝ) :
    cechForm hN (extendZero hN (restrictInter hN a)) = cechForm hN a := by
  classical
  funext P
  obtain ⟨_, F, _, hPV, _, hvan, _, _⟩ := voronoiCover_locallyFinite_cone hN P
  have h1 := cechFormAmb_eq_finset_sum hN (extendZero hN (restrictInter hN a)) (F := F)
    (fun S hS ↦ ⟨(hvan P.1 hPV S hS).1, (hvan P.1 hPV S hS).2.1⟩)
  have h2 := cechFormAmb_eq_finset_sum hN a (F := F)
    (fun S hS ↦ ⟨(hvan P.1 hPV S hS).1, (hvan P.1 hPV S hS).2.1⟩)
  change cechFormAmb hN (extendZero hN (restrictInter hN a)) P.1 = cechFormAmb hN a P.1
  rw [h1, h2]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases hT : (⋂ i : Fin (r + 2), voronoiConvCover F₀ hN (T i)).Nonempty
  · simp [extendZero, restrictInter, hT]
  · have hnot : ∃ i : Fin (r + 2), archHermToRyshkov F₀ N P.1 ∉ voronoiConvCover F₀ hN (T i) := by
      by_contra hall; push Not at hall
      exact hT ⟨archHermToRyshkov F₀ N P.1, Set.mem_iInter.mpr hall⟩
    obtain ⟨i, hi⟩ := hnot
    revert hi
    refine Fin.cases (fun hi ↦ ?_) (fun j hi ↦ ?_) i
    · obtain ⟨h0, _, _⟩ := voronoiPoUCone_vanish_jet hN (T 0) P.2 hi
      simp only [h0, mul_zero, zero_smul]
    · obtain ⟨_, h1, _⟩ := voronoiPoUCone_vanish_jet hN (T j.succ) P.2 hi
      have hdj : poUDerivAmb hN (T j.succ) P.1 = 0 := by
        ext v
        change fderiv ℝ (voronoiPoUCone F₀ hN (T j.succ)) P.1 (v 0) = 0
        rw [h1]; rfl
      have hw : wedgeOneAlt (r + 1) (fun m ↦ poUDerivAmb hN (T m.succ) P.1) = 0 := by
        ext v; rw [wedgeOneAlt_apply_eq_perm_sum]
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        have hp : ∏ m : Fin (r + 1), poUDerivAmb hN (T m.succ) P.1 (fun _ ↦ v (σ m)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hdj]; rfl)
        rw [hp, mul_zero]
      rw [hw, smul_zero, smul_zero]

private theorem cechDiff_add {α : Type*} {k : ℕ} (c₁ c₂ : (Fin (k + 1) → α) → ℝ) :
    cechDiff (c₁ + c₂) = cechDiff c₁ + cechDiff c₂ := funext fun S ↦ by
  change (∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * (c₁ + c₂) (S ∘ j.succAbove)) =
    (∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * c₁ (S ∘ j.succAbove)) +
    (∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * c₂ (S ∘ j.succAbove))
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem cechDiff_smul {α : Type*} {k : ℕ} (a : ℝ) (c : (Fin (k + 1) → α) → ℝ) :
    cechDiff (a • c) = a • cechDiff c := funext fun S ↦ by
  change (∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * (a • c) (S ∘ j.succAbove)) =
    a * (∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * c (S ∘ j.succAbove))
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem extendZero_add (hN : 1 ≤ N) {r : ℕ} (c₁ c₂ : InterTuple F₀ hN r → ℝ) :
    extendZero hN (c₁ + c₂) = extendZero hN c₁ + extendZero hN c₂ := by
  classical
  funext T; by_cases hT : (⋂ i : Fin (r + 2), voronoiConvCover F₀ hN (T i)).Nonempty <;>
    simp [extendZero, hT]; rfl

private theorem extendZero_smul (hN : 1 ≤ N) {r : ℕ} (a : ℝ) (c : InterTuple F₀ hN r → ℝ) :
    extendZero hN (a • c) = a • extendZero hN c := by
  classical
  funext T; by_cases hT : (⋂ i : Fin (r + 2), voronoiConvCover F₀ hN (T i)).Nonempty <;>
    simp [extendZero, hT]; rfl

private theorem extendZero_zero (hN : 1 ≤ N) {r : ℕ} :
    extendZero hN (0 : InterTuple F₀ hN r → ℝ) = 0 := by
  classical
  funext T; by_cases hT : (⋂ i : Fin (r + 2), voronoiConvCover F₀ hN (T i)).Nonempty <;>
    simp [extendZero, hT]; rfl

private def cechOrbitSub (hN : 1 ≤ N) (r : ℕ) :
    Submodule ℝ (MulAction.orbitRel.Quotient (CongProdGroup F₀ N) (InterTuple F₀ hN r) → ℝ) where
  carrier := { c | mextDeriv (cechForm hN (extendZero hN fun T ↦ c (Quotient.mk _ T))) = 0 }
  add_mem' {c₁ c₂} h₁ h₂ := by
    change mextDeriv (cechForm hN (extendZero hN fun T ↦ (c₁ + c₂) (Quotient.mk _ T))) = 0
    rw [show (fun T ↦ (c₁ + c₂) (Quotient.mk _ T)) =
        (fun T ↦ c₁ (Quotient.mk _ T)) + (fun T ↦ c₂ (Quotient.mk _ T)) from rfl,
      extendZero_add, mextDeriv_cechForm, cechDiff_add, cechForm_add,
      ← mextDeriv_cechForm, ← mextDeriv_cechForm, h₁, h₂, add_zero]
  zero_mem' := by
    let Q := MulAction.orbitRel.Quotient (CongProdGroup F₀ N) (InterTuple F₀ hN r)
    change mextDeriv (cechForm hN (extendZero hN fun T ↦ (0 : Q → ℝ) (Quotient.mk _ T))) = 0
    rw [show (fun T : InterTuple F₀ hN r ↦ (0 : Q → ℝ) (Quotient.mk _ T)) = 0 from rfl,
      extendZero_zero, mextDeriv_cechForm,
      show cechDiff (0 : (Fin (r + 2) → VoronoiFace F₀ N) → ℝ) = 0 from
        funext fun S ↦ by
          change (∑ j : Fin (r + 3), (-1 : ℝ) ^ (j : ℕ) *
            (0 : (Fin (r + 2) → VoronoiFace F₀ N) → ℝ) (S ∘ j.succAbove)) = 0
          simp, cechForm_zero]
  smul_mem' a {c} hc := by
    change mextDeriv (cechForm hN (extendZero hN fun T ↦ (a • c) (Quotient.mk _ T))) = 0
    rw [show (fun T ↦ (a • c) (Quotient.mk _ T)) = a • fun T ↦ c (Quotient.mk _ T) from rfl,
      extendZero_smul, mextDeriv_cechForm, cechDiff_smul, cechForm_smul,
      ← mextDeriv_cechForm, hc, smul_zero]

private theorem cechOrbitSub_isCocycle (hN : 1 ≤ N) {r : ℕ} (c : cechOrbitSub (F₀ := F₀) hN r) :
    inhomogeneousCochains.d (Rep.trivial ℝ (congElem F₀ N) ℝ) (r + 1)
      (cochainOfRoughFormCong
        (cechForm hN (extendZero hN fun T ↦ c.1 (Quotient.mk _ T)))) = 0 := by
  have hinv : ∀ (γ : congElem F₀ N) (S : Fin (r + 2) → VoronoiFace F₀ N),
      extendZero hN (fun T ↦ c.1 (Quotient.mk _ T)) (fun i ↦ congProdIncl F₀ N γ • S i) =
        extendZero hN (fun T ↦ c.1 (Quotient.mk _ T)) S := fun γ S ↦ by
    have hiff : (⋂ i : Fin (r + 2), voronoiConvCover F₀ hN (congProdIncl F₀ N γ • S i)).Nonempty ↔
        (⋂ i : Fin (r + 2), voronoiConvCover F₀ hN (S i)).Nonempty :=
      ⟨fun ⟨q, hq⟩ ↦ ⟨hermDualAct F₀ (congProdToGL F₀ N (congProdIncl F₀ N γ)⁻¹).1 q,
        Set.mem_iInter.mpr fun i ↦ by
          have h1 := (mem_voronoiConvCover_smul_iff hN (congProdIncl F₀ N γ)⁻¹
            (congProdIncl F₀ N γ • S i) q).mpr (Set.mem_iInter.mp hq i)
          rwa [inv_smul_smul] at h1⟩,
       fun ⟨q, hq⟩ ↦ ⟨hermDualAct F₀ (congProdToGL F₀ N (congProdIncl F₀ N γ)).1 q,
        Set.mem_iInter.mpr fun i ↦ (mem_voronoiConvCover_smul_iff hN (congProdIncl F₀ N γ)
          (S i) q).mpr (Set.mem_iInter.mp hq i)⟩⟩
    unfold extendZero
    by_cases hS : (⋂ i : Fin (r + 2), voronoiConvCover F₀ hN (S i)).Nonempty
    · have hS' := hiff.mpr hS; simp only [hS, hS', ↓reduceDIte]
      exact congrArg c.1 (Quotient.sound ⟨congProdIncl F₀ N γ, rfl⟩)
    · have hS' := mt hiff.mp hS; simp only [hS, hS', ↓reduceDIte]
  rw [← cochainOfRoughForm_cong_mextDeriv (isSmoothForm_cechForm hN _)
    (mpullback_cechForm hN hinv), c.2]
  funext _; exact SmoothSimplex.integral_zero _

private def cechOrbitCohomMap (hN : 1 ≤ N) (r : ℕ) :
    cechOrbitSub (F₀ := F₀) hN r →ₗ[ℝ]
      groupCohomology (Rep.trivial ℝ (congElem F₀ N) ℝ) (r + 1) where
  toFun c := (groupCohomology.π (Rep.trivial ℝ (congElem F₀ N) ℝ) (r + 1)).hom
    (groupCohomology.cocyclesMk
      (cochainOfRoughFormCong (cechForm hN (extendZero hN fun T ↦ c.1 (Quotient.mk _ T))))
      (cechOrbitSub_isCocycle hN c))
  map_add' c₁ c₂ := pi_cocyclesMk_add (by
    rw [show (fun T ↦ (c₁ + c₂).1 (Quotient.mk _ T)) =
        (fun T ↦ c₁.1 (Quotient.mk _ T)) + (fun T ↦ c₂.1 (Quotient.mk _ T)) from rfl,
      extendZero_add, cechForm_add]
    exact cochainOfRoughForm_cong_add ((isSmoothForm_cechForm hN _).of_le bot_le)
      ((isSmoothForm_cechForm hN _).of_le bot_le)) _ _ _
  map_smul' a c := pi_cocyclesMk_smul a (by
    rw [show (fun T ↦ (a • c).1 (Quotient.mk _ T)) = a • fun T ↦ c.1 (Quotient.mk _ T) from rfl,
      extendZero_smul, cechForm_smul]; exact cochainOfRoughForm_cong_smul a _) _ _

private theorem mpullback_sub3_inv {q : ℕ} {g : ArchProd F₀ N}
    {η₁ η₂ η₃ : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q}
    (h₁ : TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
      (archConeAct g) η₁ = η₁)
    (h₂ : TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
      (archConeAct g) η₂ = η₂)
    (h₃ : TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
      (archConeAct g) η₃ = η₃) :
    TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N) (archConeAct g)
      (η₁ - η₂ - η₃) = η₁ - η₂ - η₃ := by
  ext P v; simp only [TauCeti.mpullback_apply, Pi.sub_apply, ContinuousAlternatingMap.sub_apply]
  have e₁ := congrArg (fun ξ : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q ↦ ξ P v) h₁
  have e₂ := congrArg (fun ξ : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q ↦ ξ P v) h₂
  have e₃ := congrArg (fun ξ : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ q ↦ ξ P v) h₃
  simp only [TauCeti.mpullback_apply] at e₁ e₂ e₃; rw [e₁, e₂, e₃]

private theorem d_sub_trivial {G : Type} [Group G] {q : ℕ} (u v : (Fin q → G) → ℝ) :
    inhomogeneousCochains.d (Rep.trivial ℝ G ℝ) q (u - v) =
      inhomogeneousCochains.d (Rep.trivial ℝ G ℝ) q u -
      inhomogeneousCochains.d (Rep.trivial ℝ G ℝ) q v :=
  (inhomogeneousCochains.d (Rep.trivial ℝ G ℝ) q).hom.map_sub u v

private theorem cechOrbit_of_closed_inv_form (hN : 1 ≤ N) {r : ℕ}
    {β : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (r + 1)}
    {βAmb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (r + 1)]→L[ℝ] ℝ}
    (hβ_amb : ∀ P : ArchPosCone F₀ N, β P = βAmb P.1)
    (hβ_cd : ContDiffOn ℝ 1 βAmb (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (hβ_cl : ∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)), extDeriv βAmb y = 0)
    (hβ_minv : ∀ γ : congElem F₀ N,
      TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct (archEmbed F₀ N γ.1.1)) β = β) :
    ∃ (c : cechOrbitSub (F₀ := F₀) hN r) (b : (Fin r → congElem F₀ N) → ℝ),
      (∀ T : InterTuple F₀ hN r,
        c.1 (Quotient.mk _ T) = (-btSign r) * btConstAvg (piNormFormAmb βAmb) T.1) ∧
      cochainOfRoughFormCong β -
        cochainOfRoughFormCong (cechForm hN (extendZero hN fun T ↦ c.1 (Quotient.mk _ T))) =
        inhomogeneousCochains.d (Rep.trivial ℝ (congElem F₀ N) ℝ) r b := by
  let A := Rep.trivial ℝ (congElem F₀ N) ℝ
  have hβ_sm : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 β :=
    (isSmoothForm_opens_iff (ω₀ := βAmb) hβ_amb).mpr hβ_cd
  have hβ_mcl : mextDeriv β = 0 := mextDeriv_eq_zero_of_extDeriv_eq_zero hβ_amb hβ_cl
  have hβ_inv : ∀ (γ : congElem F₀ N) (P : ArchPosCone F₀ N),
      (βAmb (archConeAct (archEmbed F₀ N γ.1.1) P).1).compContinuousLinearMap
        (archHermAct (archEmbed F₀ N γ.1.1)) = βAmb P.1 :=
    fun γ P ↦ compCLM_eq_of_mpullback_archConeAct hβ_amb (hβ_minv γ) P
  have hpi_cd : ContDiffOn ℝ 1 (piNormFormAmb βAmb)
      (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
    (isSmoothForm_opens_iff (ω₀ := piNormFormAmb βAmb)
      (fun P ↦ piNormForm_eq_amb hN hβ_amb P)).mp (isSmoothForm_piNormForm hN hβ_sm)
  have hpi_cl : ∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)),
      extDeriv (piNormFormAmb βAmb) y = 0 := fun _ hy ↦
    extDeriv_eq_zero_of_mextDeriv_eq_zero (fun P ↦ piNormForm_eq_amb hN hβ_amb P)
      (hβ_sm.mextDeriv_mpullback_eq_zero hβ_mcl
        ((CartanCoframe.contMDiff_piNorm hN).of_le (by simp))) hy
  have hpi_inv : ∀ (g : CongProdGroup F₀ N) (y : ArchHermSpace F₀ N),
      y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) →
        (piNormFormAmb βAmb (congProdHermAct g y)).compContinuousLinearMap (congProdHermAct g) =
          piNormFormAmb βAmb y :=
    fun g y hy ↦ piNormFormAmb_congProd_inv hN hβ_inv g ⟨y, hy⟩
  let Qorb := MulAction.orbitRel.Quotient (CongProdGroup F₀ N) (InterTuple F₀ hN r)
  let liftOrb : (Qorb → ℝ) → InterTuple F₀ hN r → ℝ := fun c T ↦ c (Quotient.mk _ T)
  let c_fun : Qorb → ℝ :=
    Quotient.lift (fun T : InterTuple F₀ hN r ↦ (-btSign r) * btConstAvg (piNormFormAmb βAmb) T.1)
      fun T₁ T₂ ⟨g, hg⟩ ↦ by
        have hinv := btConstAvg_congProd_inv hN hpi_cd hpi_cl hpi_inv g T₂.1
        rw [show (fun i ↦ g • T₂.1 i) = T₁.1 from congrArg Subtype.val hg] at hinv
        exact congrArg ((-btSign r) * ·) hinv
  have hc_eq : cechForm hN (extendZero hN (liftOrb c_fun)) =
      (-btSign r) • cechForm hN (btConstAvg (piNormFormAmb βAmb)) := by
    rw [show liftOrb c_fun = restrictInter hN ((-btSign r) • btConstAvg (piNormFormAmb βAmb)) from
      rfl, cechForm_extendZero_restrict, cechForm_smul]
  let c : cechOrbitSub (F₀ := F₀) hN r := ⟨c_fun, by
    change mextDeriv (cechForm hN (extendZero hN (liftOrb c_fun))) = 0
    rw [show liftOrb c_fun = restrictInter hN ((-btSign r) • btConstAvg (piNormFormAmb βAmb)) from
      rfl, cechForm_extendZero_restrict, mextDeriv_cechForm, cechDiff_smul,
      cechDiff_btConstAvg, smul_zero, cechForm_zero]⟩
  have hprim := mextDeriv_btPrimitiveAvg hN hpi_cd hpi_cl hpi_inv
  rw [show (fun P : ArchPosCone F₀ N ↦ piNormFormAmb βAmb P.1) = piNormForm hN β from
    funext fun P ↦ (piNormForm_eq_amb hN hβ_amb P).symm] at hprim
  have hdiff_form : piNormForm hN β - cechForm hN (extendZero hN (liftOrb c.1)) =
      mextDeriv (btPrimitiveAvg hN (piNormFormAmb βAmb)) := by
    rw [hprim, hc_eq]; funext P; ext v
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring
  have h1 : cochainOfRoughFormCong (piNormForm hN β) -
        cochainOfRoughFormCong (cechForm hN (extendZero hN (liftOrb c.1))) =
      inhomogeneousCochains.d A r
        (cochainOfRoughFormCong (btPrimitiveAvg hN (piNormFormAmb βAmb))) := by
    rw [← cochainOfRoughForm_cong_mextDeriv
      (isSmoothForm_btPrimitiveAvg hN hpi_cd hpi_cl hpi_inv)
      (mpullback_btPrimitiveAvg_cong hN hpi_cd hpi_cl hpi_inv), ← hdiff_form]
    funext g
    exact (smoothSimplex_integral_sub _ ((isSmoothForm_piNormForm hN hβ_sm).of_le bot_le)
      ((isSmoothForm_cechForm hN _).of_le bot_le)).symm
  obtain ⟨b_pi, hb_pi⟩ := cochainOfRoughForm_cong_piNormForm_cohom_eq hN hβ_sm hβ_minv hβ_mcl
  refine ⟨c, cochainOfRoughFormCong (btPrimitiveAvg hN (piNormFormAmb βAmb)) - b_pi,
    fun _ ↦ rfl, ?_⟩
  rw [d_sub_trivial]; funext g
  have e1 := congrFun h1 g; have e2 := congrFun hb_pi g
  simp only [Pi.sub_apply] at e1 e2 ⊢; linarith

section HodgeClosure

variable [MeasurableSpace SL(N, ℝ)] [BorelSpace SL(N, ℝ)]
  [MeasurableSpace SL(N, ℂ)] [BorelSpace SL(N, ℂ)]
  (μR : Measure SL(N, ℝ)) [μR.IsHaarMeasure] (μC : Measure SL(N, ℂ)) [μC.IsHaarMeasure]
  (C : CongCover F₀ N)

private def hodgeResAmb (hN : 12 ≤ N) {r : ℕ} (a₀ : (Fin (r + 2) → VoronoiFace F₀ N) → ℝ)
    (φ : InvCartanForm F₀ N (r + 1))
    (η : ProdFormSpace F₀ N
      (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) r)
    (y : ArchHermSpace F₀ N) : ArchHermSpace F₀ N [⋀^Fin (r + 1)]→L[ℝ] ℝ :=
  cechFormAmb (by omega) a₀ y - invSmoothFormAmb φ y -
    evalProdFormAmb hN μR μC C (r + 1)
      (extProd (fundKoopman (by omega) (archProdHaar μR μC) C) r η) y

private theorem hodgeRes_de_mem (hN : 12 ≤ N) {r : ℕ}
    {η : ProdFormSpace F₀ N
      (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) r}
    (hη : η ∈ prodFormSub (fundKoopman (by omega) (archProdHaar μR μC) C) r ∧
      IsGardingProdForm μR μC (fundKoopman (by omega) (archProdHaar μR μC) C) r η) :
    let ρK := fundKoopman (by omega) (archProdHaar μR μC) C
    extProd ρK r η ∈ prodFormSub ρK (r + 1) ∧
      IsGardingProdForm μR μC ρK (r + 1) (extProd ρK r η) := by
  let μ := archProdHaar (F₀ := F₀) (N := N) μR μC
  have _ : BorelSpace (ArchProd F₀ N) := borelSpace_archProd
  have _ : μ.IsHaarMeasure := isHaarMeasure_archProdHaar μR μC
  refine ⟨extProd_mem μR μC (unitary_fundKoopman (by omega) μ C)
      (cont_fundKoopman hN μ C) hη.1 hη.2, fun I ↦ ?_⟩
  change ∑ j : Fin (r + 1), ((-1 : ℝ) ^ (j : ℕ)) •
    lieDerivSym (fundKoopman (by omega) μ C) (I j) (η (I ∘ j.succAbove)) ∈
      gardingProdSub μR μC (fundKoopman (by omega) μ C)
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (gardingProd_lieDerivSym μR μC (unitary_fundKoopman (by omega) μ C)
      (cont_fundKoopman hN μ C) (I j) (hη.2 (I ∘ j.succAbove)))

private def hodgeResForm (hN : 12 ≤ N) {r : ℕ} (a₀ : (Fin (r + 2) → VoronoiFace F₀ N) → ℝ)
    (φ : InvCartanForm F₀ N (r + 1))
    (η : ProdFormSpace F₀ N
      (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) r) :
    RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (r + 1) :=
  cechForm (by omega) a₀ - (invSmoothForm φ).1 -
    evalProdForm hN μR μC C (r + 1)
      (extProd (fundKoopman (by omega) (archProdHaar μR μC) C) r η)

private theorem hodgeResForm_eq_amb (hN : 12 ≤ N) {r : ℕ}
    (a₀ : (Fin (r + 2) → VoronoiFace F₀ N) → ℝ) (φ : InvCartanForm F₀ N (r + 1))
    (η : ProdFormSpace F₀ N
      (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) r)
    (P : ArchPosCone F₀ N) :
    hodgeResForm μR μC C hN a₀ φ η P = hodgeResAmb μR μC C hN a₀ φ η P.1 := by
  change cechForm (by omega) a₀ P - (invSmoothForm φ).1 P -
      evalProdForm hN μR μC C (r + 1)
        (extProd (fundKoopman (by omega) (archProdHaar μR μC) C) r η) P = _
  rw [invSmoothFormAmb_eq φ P]; rfl

private theorem hodgeRes_smooth_closed_inv (hN : 12 ≤ N) {r : ℕ}
    {a₀ : (Fin (r + 2) → VoronoiFace F₀ N) → ℝ}
    (hω₀_cd : ContDiffOn ℝ 1 (cechFormAmb (by omega : 1 ≤ N) a₀)
      (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (hω₀_cl : ∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)),
      extDeriv (cechFormAmb (by omega : 1 ≤ N) a₀) y = 0)
    (hω₀_minv : ∀ γ : congElem F₀ N,
      TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct (archEmbed F₀ N γ.1.1)) (cechForm (by omega : 1 ≤ N) a₀) =
        cechForm (by omega : 1 ≤ N) a₀)
    (φ : InvCartanForm F₀ N (r + 1))
    {η : ProdFormSpace F₀ N
      (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) r}
    (hη : η ∈ prodFormSub (fundKoopman (by omega) (archProdHaar μR μC) C) r ∧
      IsGardingProdForm μR μC (fundKoopman (by omega) (archProdHaar μR μC) C) r η) :
    ContDiffOn ℝ 1 (hodgeResAmb μR μC C hN a₀ φ η)
      (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) ∧
    (∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)),
      extDeriv (hodgeResAmb μR μC C hN a₀ φ η) y = 0) ∧
    (∀ γ : congElem F₀ N,
      TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct (archEmbed F₀ N γ.1.1)) (hodgeResForm μR μC C hN a₀ φ η) =
        hodgeResForm μR μC C hN a₀ φ η) := by
  have hN1 : 1 ≤ N := (by omega); have hN5 : 5 ≤ N := (by omega)
  let μ := archProdHaar (F₀ := F₀) (N := N) μR μC
  have _ : BorelSpace (ArchProd F₀ N) := borelSpace_archProd
  have _ : μ.IsHaarMeasure := isHaarMeasure_archProdHaar μR μC
  let ρK := fundKoopman hN5 μ C; let ω₀Amb := cechFormAmb hN1 a₀
  let βAmb := hodgeResAmb μR μC C hN a₀ φ η
  have hde := hodgeRes_de_mem μR μC C hN hη
  have hinv_cd := contDiffOn_invSmoothFormAmb φ
  have hβ_cd : ContDiffOn ℝ 1 βAmb (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
    (hω₀_cd.sub hinv_cd).sub (contDiffOn_evalProdFormShifted hN μR μC C 1 hde.2)
  have hβ_cl : ∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)), extDeriv βAmb y = 0 :=
    fun y hy ↦ by
      have hnhds := (archPosConeOpens F₀ N).isOpen.mem_nhds hy
      have hd1 := (hω₀_cd.contDiffAt hnhds).differentiableAt one_ne_zero
      have hd2 := (hinv_cd.contDiffAt hnhds).differentiableAt one_ne_zero
      have hd3 := ((contDiffOn_evalProdFormShifted hN μR μC C 1 hde.2).contDiffAt
        hnhds).differentiableAt one_ne_zero
      have hev_cl : extDeriv (evalProdFormAmb hN μR μC C (r + 1) (extProd ρK r η)) y = 0 := by
        rw [extDeriv_evalProdFormAmb hN μR μC C hde.1 hde.2 ⟨y, hy⟩]
        have hde2 := hodgeRes_de_mem μR μC C hN hde
        ext v
        change evalProdFormShifted hN μR μC C (r + 2) 1 (extProd ρK (r + 1) (extProd ρK r η))
            (⟨y, hy⟩ : ArchPosCone F₀ N).1 v = 0
        rw [evalProdFormShifted_apply hN μR μC C 1 hde2.1 hde2.2 ⟨y, hy⟩ v,
          extProd_sq_zero μR μC (unitary_fundKoopman hN5 μ C) (cont_fundKoopman hN μ C) hη.1 hη.2]
        simp [gardingRep_zero]
      have hsub : βAmb = (ω₀Amb - invSmoothFormAmb φ) -
          evalProdFormShifted hN μR μC C (r + 1) 1 (extProd ρK r η) := rfl
      rw [hsub, extDeriv_sub (hd1.sub hd2) hd3, extDeriv_sub hd1 hd2, hω₀_cl y hy,
        extDeriv_invSmoothFormAmb_eq_zero φ hy]
      change 0 - 0 - extDeriv (evalProdFormAmb hN μR μC C (r + 1) (extProd ρK r η)) y = 0
      rw [hev_cl, sub_zero, sub_zero]
  refine ⟨hβ_cd, hβ_cl, fun γ ↦ mpullback_sub3_inv (hω₀_minv γ)
    ((SmoothForm.coe_mpullback _ _ _).symm.trans
      (congrArg Subtype.val (mpullback_archConeAct_invSmoothForm _ φ)))
    (mpullback_evalProdForm_cong hN μR μC C hde.1 hde.2 γ)⟩

private theorem hodgeRes_l2_eq (hN : 12 ≤ N) {r : ℕ}
    {a₀ : (Fin (r + 2) → VoronoiFace F₀ N) → ℝ}
    (hmem₀ : ∀ I : Fin (r + 1) → ProdSymIdx F₀ N,
      MemLp (frameEvalProdFun (cechFormAmb (by omega : 1 ≤ N) a₀) I) 2
        ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom))
    (φ : InvCartanForm F₀ N (r + 1))
    {η : ProdFormSpace F₀ N
      (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) r}
    (hη : η ∈ prodFormSub (fundKoopman (by omega) (archProdHaar μR μC) C) r ∧
      IsGardingProdForm μR μC (fundKoopman (by omega) (archProdHaar μR μC) C) r η) :
    ∃ hmem_β : ∀ I : Fin (r + 1) → ProdSymIdx F₀ N,
        MemLp (frameEvalProdFun (hodgeResAmb μR μC C hN a₀ φ η) I) 2
          ((archProdHaar μR μC).restrict C.fundDom),
      frameEvalProd (archProdHaar μR μC) C (hodgeResAmb μR μC C hN a₀ φ η) hmem_β =
        frameEvalProd (archProdHaar μR μC) C (cechFormAmb (by omega : 1 ≤ N) a₀) hmem₀ -
        WithLp.toLp 2 (fun I ↦ constFundLp hN (archProdHaar μR μC) C
          (φ.1 (fun i ↦ (2 : ℝ) • prodSymCartan (I i)))) -
        extProd (fundKoopman (by omega) (archProdHaar μR μC) C) r η := by
  have hN1 : 1 ≤ N := (by omega); have hN5 : 5 ≤ N := (by omega)
  let μ := archProdHaar (F₀ := F₀) (N := N) μR μC
  have _ : BorelSpace (ArchProd F₀ N) := borelSpace_archProd
  have _ : μ.IsHaarMeasure := isHaarMeasure_archProdHaar μR μC
  let ρK := fundKoopman hN5 μ C; let ω₀Amb := cechFormAmb hN1 a₀
  let βAmb := hodgeResAmb μR μC C hN a₀ φ η
  have hde := hodgeRes_de_mem μR μC C hN hη
  have hfe_β : ∀ (I : Fin (r + 1) → ProdSymIdx F₀ N) (q : ArchProd F₀ N),
      frameEvalProdFun βAmb I q = frameEvalProdFun ω₀Amb I q -
        φ.1 (fun i ↦ (2 : ℝ) • prodSymCartan (I i)) -
        gardingRep hN5 μR μC C (haar_cong_fund hN μ C) (extProd ρK r η I) q := fun I q ↦ by
    change βAmb (archConeAct q (archConeBasepoint F₀ N)).1
      (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))) = _
    dsimp only [βAmb, hodgeResAmb]
    rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sub_apply,
      ← frameEvalProdFun_invSmoothForm φ I q,
      ← frameEvalProdFun_evalProdForm hN μR μC C hde.1 hde.2 I q]; rfl
  have hmem_β : ∀ I : Fin (r + 1) → ProdSymIdx F₀ N,
      MemLp (frameEvalProdFun βAmb I) 2 (μ.restrict C.fundDom) := fun I ↦ by
    rw [show frameEvalProdFun βAmb I = fun q ↦ frameEvalProdFun ω₀Amb I q -
        φ.1 (fun i ↦ (2 : ℝ) • prodSymCartan (I i)) -
        gardingRep hN5 μR μC C (haar_cong_fund hN μ C) (extProd ρK r η I) q
        from funext (hfe_β I)]
    have _ : IsFiniteMeasure (μ.restrict C.fundDom) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact haar_cong_fund hN μ C⟩
    exact ((hmem₀ I).sub (memLp_const _)).sub ((Lp.memLp (extProd ρK r η I)).ae_eq
      (gardingRep_spec hN5 μR μC C (haar_cong_fund hN μ C) (hde.2 I)).2.2.symm)
  refine ⟨hmem_β, ?_⟩
  apply WithLp.ofLp_injective; funext I; refine Lp.ext_iff.mpr ?_
  filter_upwards [(hmem_β I).coeFn_toLp,
    Lp.coeFn_sub (frameEvalProd μ C ω₀Amb hmem₀ I -
        constFundLp hN μ C (φ.1 (fun i ↦ (2 : ℝ) • prodSymCartan (I i)))) (extProd ρK r η I),
    Lp.coeFn_sub (frameEvalProd μ C ω₀Amb hmem₀ I)
      (constFundLp hN μ C (φ.1 (fun i ↦ (2 : ℝ) • prodSymCartan (I i)))),
    (hmem₀ I).coeFn_toLp, constFundLp_ae hN μ C (φ.1 (fun i ↦ (2 : ℝ) • prodSymCartan (I i))),
    (gardingRep_spec hN5 μR μC C (haar_cong_fund hN μ C) (hde.2 I)).2.2]
    with q h1 h2 h3 h4 h5 h6
  change ((hmem_β I).toLp _ : ArchProd F₀ N → ℝ) q =
    (((frameEvalProd μ C ω₀Amb hmem₀ I - constFundLp hN μ C _) -
      extProd ρK r η I : Lp ℝ 2 (μ.restrict C.fundDom)) : ArchProd F₀ N → ℝ) q
  rw [h1, h2, Pi.sub_apply, h3, Pi.sub_apply]
  change frameEvalProdFun βAmb I q = ((hmem₀ I).toLp _ : ArchProd F₀ N → ℝ) q -
    (constFundLp hN μ C (φ.1 (fun i ↦ (2 : ℝ) • prodSymCartan (I i))) : ArchProd F₀ N → ℝ) q -
    (extProd ρK r η I : ArchProd F₀ N → ℝ) q
  rw [h4, h5, ← h6, hfe_β I q]

private theorem hodgeRes_cochain_eq (hN : 12 ≤ N) {r : ℕ}
    (a₀ : (Fin (r + 2) → VoronoiFace F₀ N) → ℝ) (φ : InvCartanForm F₀ N (r + 1))
    {η : ProdFormSpace F₀ N
      (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) r}
    (hη : η ∈ prodFormSub (fundKoopman (by omega) (archProdHaar μR μC) C) r ∧
      IsGardingProdForm μR μC (fundKoopman (by omega) (archProdHaar μR μC) C) r η) :
    cochainOfRoughFormCong (hodgeResForm μR μC C hN a₀ φ η) =
      cochainOfRoughFormCong (cechForm (by omega) a₀) -
      cochainOfRoughFormCong (invSmoothForm φ).1 -
      inhomogeneousCochains.d (Rep.trivial ℝ (congElem F₀ N) ℝ) r
        (cochainOfRoughFormCong (evalProdForm hN μR μC C r η)) := by
  have hde := hodgeRes_de_mem μR μC C hN hη
  rw [← cochainOfRoughForm_cong_mextDeriv (isSmoothForm_evalProdForm hN μR μC C hη.2)
    (mpullback_evalProdForm_cong hN μR μC C hη.1 hη.2),
    mextDeriv_evalProdForm hN μR μC C hη.1 hη.2]
  funext g
  exact smoothSimplex_integral_sub3 _ ((isSmoothForm_cechForm (by omega) a₀).of_le bot_le)
    ((invSmoothForm φ).isSmoothForm.of_le bot_le)
    ((isSmoothForm_evalProdForm hN μR μC C hde.2).of_le bot_le)

private theorem hodgeRes_cech_cohom (hN : 12 ≤ N) {r : ℕ}
    (z_cyc : groupCohomology.cocycles (Rep.trivial ℝ (congElem F₀ N) ℝ) (r + 1))
    {hz_cl : inhomogeneousCochains.d (Rep.trivial ℝ (congElem F₀ N) ℝ) (r + 1)
      ((groupCohomology.iCocycles (Rep.trivial ℝ (congElem F₀ N) ℝ) (r + 1)).hom z_cyc) = 0}
    {a₀ : (Fin (r + 2) → VoronoiFace F₀ N) → ℝ}
    (ha₀ : a₀ = cechPullback (toHomog ((groupCohomology.iCocycles _ (r + 1)).hom z_cyc)))
    (φ : InvCartanForm F₀ N (r + 1))
    {η : ProdFormSpace F₀ N
      (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) r}
    (hη : η ∈ prodFormSub (fundKoopman (by omega) (archProdHaar μR μC) C) r ∧
      IsGardingProdForm μR μC (fundKoopman (by omega) (archProdHaar μR μC) C) r η)
    (hβ_cd : ContDiffOn ℝ 1 (hodgeResAmb μR μC C hN a₀ φ η)
      (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (hβ_cl : ∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)),
      extDeriv (hodgeResAmb μR μC C hN a₀ φ η) y = 0)
    (hβ_minv : ∀ γ : congElem F₀ N,
      TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct (archEmbed F₀ N γ.1.1)) (hodgeResForm μR μC C hN a₀ φ η) =
        hodgeResForm μR μC C hN a₀ φ η) :
    ∃ c : cechOrbitSub (F₀ := F₀) (by omega : 1 ≤ N) r,
      (∀ T : InterTuple F₀ (by omega : 1 ≤ N) r,
        c.1 (Quotient.mk _ T) =
          (-btSign r) * btConstAvg (piNormFormAmb (hodgeResAmb μR μC C hN a₀ φ η)) T.1) ∧
      cechOrbitCohomMap (by omega : 1 ≤ N) r c =
        (groupCohomology.π (Rep.trivial ℝ (congElem F₀ N) ℝ) (r + 1)).hom z_cyc -
          borelStableMapCong F₀ N (r + 1) φ := by
  have hN1 : 1 ≤ N := (by omega)
  let A := Rep.trivial ℝ (congElem F₀ N) ℝ
  let z : (Fin (r + 1) → congElem F₀ N) → ℝ := (groupCohomology.iCocycles A (r + 1)).hom z_cyc
  have hmk_eq : groupCohomology.cocyclesMk z hz_cl = z_cyc :=
    ConcreteCategory.injective_of_mono_of_preservesPullback
      (groupCohomology.iCocycles A (r + 1)) (groupCohomology.iCocycles_mk (A := A) z hz_cl)
  obtain ⟨c, b₁, hc_val, hb₁⟩ := cechOrbit_of_closed_inv_form hN1
    (hodgeResForm_eq_amb μR μC C hN a₀ φ η) hβ_cd hβ_cl hβ_minv
  obtain ⟨b_cech, hb_cech⟩ := cech_homotopy_cohom_eq hN1 hz_cl
  rw [← ha₀] at hb_cech
  have hβ_co := hodgeRes_cochain_eq μR μC C hN a₀ φ hη
  let b_tot : (Fin r → congElem F₀ N) → ℝ :=
    b_cech - cochainOfRoughFormCong (evalProdForm hN μR μC C r η) - b₁
  have htot : cochainOfRoughFormCong
          (cechForm hN1 (extendZero hN1 fun T ↦ c.1 (Quotient.mk _ T))) -
        (z - cochainOfRoughFormCong (invSmoothForm φ).1) = inhomogeneousCochains.d A r b_tot := by
    have hd : inhomogeneousCochains.d A r b_tot = inhomogeneousCochains.d A r b_cech -
        inhomogeneousCochains.d A r (cochainOfRoughFormCong (evalProdForm hN μR μC C r η)) -
        inhomogeneousCochains.d A r b₁ := by
      dsimp only [b_tot, A]; rw [d_sub_trivial, d_sub_trivial]
    rw [hd]; funext g
    have e1 := congrFun hb_cech g; have e2 := congrFun hb₁ g; have e3 := congrFun hβ_co g
    simp only [Pi.sub_apply] at e1 e2 e3 ⊢; linarith
  have hsub_cl : inhomogeneousCochains.d A (r + 1)
      (z - cochainOfRoughFormCong (invSmoothForm φ).1) = 0 := by
    dsimp only [A]; rw [d_sub_trivial, hz_cl,
      cochainOfRoughForm_cong_invSmoothForm_isCocycle φ, sub_self]
  have hsub_eq : (groupCohomology.π A (r + 1)).hom (groupCohomology.cocyclesMk
        (z - cochainOfRoughFormCong (invSmoothForm φ).1) hsub_cl) =
      (groupCohomology.π A (r + 1)).hom z_cyc - borelStableMapCong F₀ N (r + 1) φ := by
    rw [← hmk_eq]; exact pi_cocyclesMk_sub rfl hsub_cl hz_cl _
  exact ⟨c, hc_val, (groupCohomology_mk_eq_of_sub_eq_d
    (cechOrbitSub_isCocycle hN1 c) hsub_cl b_tot htot).trans hsub_eq⟩

private theorem borelStableMap_cong_eq_of_hodge (hN : 12 ≤ N) {r : ℕ}
    (z_cyc : groupCohomology.cocycles (Rep.trivial ℝ (congElem F₀ N) ℝ) (r + 1))
    {hz_cl : inhomogeneousCochains.d (Rep.trivial ℝ (congElem F₀ N) ℝ) (r + 1)
      ((groupCohomology.iCocycles (Rep.trivial ℝ (congElem F₀ N) ℝ) (r + 1)).hom z_cyc) = 0}
    {a₀ : (Fin (r + 2) → VoronoiFace F₀ N) → ℝ}
    (ha₀ : a₀ = cechPullback (toHomog ((groupCohomology.iCocycles _ (r + 1)).hom z_cyc)))
    (hω₀_cd : ContDiffOn ℝ 1 (cechFormAmb (by omega : 1 ≤ N) a₀)
      (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (hω₀_cl : ∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)),
      extDeriv (cechFormAmb (by omega : 1 ≤ N) a₀) y = 0)
    (hω₀_minv : ∀ γ : congElem F₀ N,
      TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct (archEmbed F₀ N γ.1.1)) (cechForm (by omega : 1 ≤ N) a₀) =
        cechForm (by omega : 1 ≤ N) a₀)
    (hmem₀ : ∀ I : Fin (r + 1) → ProdSymIdx F₀ N,
      MemLp (frameEvalProdFun (cechFormAmb (by omega : 1 ≤ N) a₀) I) 2
        ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom))
    (φ : InvCartanForm F₀ N (r + 1))
    (ηs : ℕ → ProdFormSpace F₀ N
      (Lp ℝ 2 ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) r)
    (hηs_mem : ∀ n, ηs n ∈ prodFormSub (fundKoopman (by omega) (archProdHaar μR μC) C) r ∧
      IsGardingProdForm μR μC (fundKoopman (by omega) (archProdHaar μR μC) C) r (ηs n))
    (hηs_tend : Tendsto (fun n ↦ extProd (fundKoopman (by omega) (archProdHaar μR μC) C) r (ηs n))
      atTop (𝓝 (frameEvalProd (archProdHaar μR μC) C (cechFormAmb (by omega : 1 ≤ N) a₀) hmem₀ -
        WithLp.toLp 2 fun I ↦ constFundLp hN (archProdHaar μR μC) C
          (φ.1 (fun i ↦ (2 : ℝ) • prodSymCartan (I i)))))) :
    borelStableMapCong F₀ N (r + 1) φ =
      (groupCohomology.π (Rep.trivial ℝ (congElem F₀ N) ℝ) (r + 1)).hom z_cyc := by
  classical
  have hN1 : 1 ≤ N := (by omega); have hN5 : 5 ≤ N := (by omega)
  let μ := archProdHaar (F₀ := F₀) (N := N) μR μC
  have _ : BorelSpace (ArchProd F₀ N) := borelSpace_archProd
  have _ : μ.IsHaarMeasure := isHaarMeasure_archProdHaar μR μC
  let Qorb := MulAction.orbitRel.Quotient (CongProdGroup F₀ N) (InterTuple F₀ hN1 r)
  have _ : Finite Qorb := finite_orbits_interTuple hN5 r
  let _ : Fintype Qorb := Fintype.ofFinite Qorb
  let Z_cech : Submodule ℝ (Qorb → ℝ) := cechOrbitSub hN1 r
  let Φ : Z_cech →ₗ[ℝ] groupCohomology (Rep.trivial ℝ (congElem F₀ N) ℝ) (r + 1) :=
    cechOrbitCohomMap hN1 r
  have hsm := fun n ↦ hodgeRes_smooth_closed_inv μR μC C hN hω₀_cd hω₀_cl hω₀_minv φ (hηs_mem n)
  have hl2 := fun n ↦ hodgeRes_l2_eq μR μC C hN hmem₀ φ (hηs_mem n)
  let hmem_β : ∀ n (I : Fin (r + 1) → ProdSymIdx F₀ N),
      MemLp (frameEvalProdFun (hodgeResAmb μR μC C hN a₀ φ (ηs n)) I) 2 (μ.restrict C.fundDom) :=
    fun n ↦ (hl2 n).choose
  have hβ_tend : Tendsto (fun n ↦ ‖frameEvalProd μ C (hodgeResAmb μR μC C hN a₀ φ (ηs n))
      (hmem_β n)‖) atTop (𝓝 0) := by
    have heq : (fun n ↦ ‖frameEvalProd μ C (hodgeResAmb μR μC C hN a₀ φ (ηs n)) (hmem_β n)‖) =
        fun n ↦ ‖(frameEvalProd μ C (cechFormAmb hN1 a₀) hmem₀ - WithLp.toLp 2 fun I ↦
            constFundLp hN μ C (φ.1 (fun i ↦ (2 : ℝ) • prodSymCartan (I i)))) -
          extProd (fundKoopman hN5 μ C) r (ηs n)‖ :=
      funext fun n ↦ congrArg norm (hl2 n).choose_spec
    rw [heq]
    have hsub := (tendsto_const_nhds (x := frameEvalProd μ C (cechFormAmb hN1 a₀) hmem₀ -
      WithLp.toLp 2 fun I ↦ constFundLp hN μ C
        (φ.1 (fun i ↦ (2 : ℝ) • prodSymCartan (I i))))).sub hηs_tend
    rw [sub_self] at hsub; exact tendsto_zero_iff_norm_tendsto_zero.mp hsub
  have hcohom := fun n ↦ hodgeRes_cech_cohom μR μC C hN z_cyc (hz_cl := hz_cl) ha₀ φ
    (hηs_mem n) (hsm n).1 (hsm n).2.1 (hsm n).2.2
  let cn : ℕ → Z_cech := fun n ↦ (hcohom n).choose
  have hcn_tend : Tendsto cn atTop (𝓝 0) := by
    refine tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun o ↦ ?_)
    obtain ⟨T, rfl⟩ := Quotient.exists_rep o
    obtain ⟨C_T, _, hCT⟩ := btConstAvg_abs_le_l2 hN μ C T.1
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (tendsto_const_nhds (x := |btSign r| * C_T)).mul hβ_tend))
    rw [Real.norm_eq_abs, (hcohom n).choose_spec.1 T, abs_mul, abs_neg, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCT _ (hsm n).1 (hsm n).2.1
      (fun γ P ↦ compCLM_eq_of_mpullback_archConeAct (hodgeResForm_eq_amb μR μC C hN a₀ φ (ηs n))
        ((hsm n).2.2 γ) P)
      (hmem_β n)) (abs_nonneg _)
  have hΦ_cn : ∀ n, Φ (cn n) =
      (groupCohomology.π (Rep.trivial ℝ (congElem F₀ N) ℝ) (r + 1)).hom z_cyc -
        borelStableMapCong F₀ N (r + 1) φ := fun n ↦ (hcohom n).choose_spec.2
  have hlim_ker : (0 : Z_cech) - cn 0 ∈ LinearMap.ker Φ :=
    (Submodule.isClosed_of_finiteDimensional (LinearMap.ker Φ)).mem_of_tendsto
      (hcn_tend.sub tendsto_const_nhds) (.of_forall fun n ↦ by
        rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hΦ_cn n, hΦ_cn 0, sub_self])
  rw [zero_sub, LinearMap.mem_ker, map_neg, neg_eq_zero, hΦ_cn 0, sub_eq_zero] at hlim_ker
  exact hlim_ker.symm

end HodgeClosure

end StableSurjectivity

private lemma cechForm_diff_closed {F₀ : Type} [Field F₀] [NumberField F₀] {N r : ℕ}
    (hN : 12 ≤ N) (hq : 4 * (r + 1) + 5 < N)
    [MeasurableSpace SL(N, ℝ)] [BorelSpace SL(N, ℝ)]
    [MeasurableSpace SL(N, ℂ)] [BorelSpace SL(N, ℂ)]
    (μR : Measure SL(N, ℝ)) [μR.IsHaarMeasure] (μC : Measure SL(N, ℂ)) [μC.IsHaarMeasure]
    (C : CongCover F₀ N)
    {ω₀Amb : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (r + 1)]→L[ℝ] ℝ}
    (hω₀_cd : ContDiffOn ℝ 1 ω₀Amb (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (hω₀_cl : ∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)), extDeriv ω₀Amb y = 0)
    (hω₀_inv : ∀ (γ : congElem F₀ N) (P : ArchPosCone F₀ N),
      (ω₀Amb (archConeAct (archEmbed F₀ N γ.1.1) P).1).compContinuousLinearMap
        (archHermAct (archEmbed F₀ N γ.1.1)) = ω₀Amb P.1)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hbd₀ : ∀ q ∈ C.fundDom,
      ‖(ω₀Amb (archConeAct q (archConeBasepoint F₀ N)).1).compContinuousLinearMap
        (archHermAct q)‖ ≤ M₀ * (1 + archEnv q) ^ (2 * (r + 1)))
    (hbd₁ : ∀ q ∈ C.fundDom, ∀ V : ArchHermSpace F₀ N,
      ‖(fderiv ℝ ω₀Amb (archConeAct q (archConeBasepoint F₀ N)).1
          (archHermAct q V)).compContinuousLinearMap (archHermAct q)‖ ≤
        M₁ * (1 + archEnv q) ^ (2 * (r + 1) + 2) * ‖V‖)
    (hmem₀ : ∀ I : Fin (r + 1) → ProdSymIdx F₀ N,
      MemLp (frameEvalProdFun ω₀Amb I) 2
        ((archProdHaar (F₀ := F₀) (N := N) μR μC).restrict C.fundDom)) :
    let μ := archProdHaar (F₀ := F₀) (N := N) μR μC
    let ρK := fundKoopman (by omega : 5 ≤ N) μ C
    IsDiffProdForm ρK (r + 1) (frameEvalProd μ C ω₀Amb hmem₀) ∧
      extProd ρK (r + 1) (frameEvalProd μ C ω₀Amb hmem₀) = 0 := by
  have _ : BorelSpace (ArchProd F₀ N) := borelSpace_archProd
  have _ : (archProdHaar (F₀ := F₀) (N := N) μR μC).IsHaarMeasure :=
    isHaarMeasure_archProdHaar μR μC
  let μ := archProdHaar (F₀ := F₀) (N := N) μR μC
  let ρK := fundKoopman (by omega : 5 ≤ N) μ C
  have hfund : MeasurableSet C.fundDom :=
    (BorelSpace.measurable_eq (α := ArchProd F₀ N)) ▸ C.measFund
  have hρ_act : ∀ (g : ArchProd F₀ N) {f : ArchProd F₀ N → ℝ},
      (∀ (δ : congElem F₀ N) (x : ArchProd F₀ N), f (congEmbed F₀ N δ * x) = f x) →
      ∀ hf : MemLp f 2 (μ.restrict C.fundDom),
        ((ρK g (hf.toLp f) : ArchProd F₀ N → ℝ)) =ᵐ[μ.restrict C.fundDom]
          fun q ↦ f (q * g) :=
    fun g {_} hf_inv hf ↦
      (Lp.coeFn_compMeasurePreserving (hf.toLp _) (pres_actDom (by omega) μ C g)).trans (by
        filter_upwards [(pres_actDom (by omega) μ C g).quasiMeasurePreserving.ae_eq_comp
          hf.coeFn_toLp] with q hq
        rw [hq]; exact hf_inv (retElem C q g) (q * g))
  have hbr := isDiffProdForm_and_extProd_frameEvalProd (k₀ := 2 * (r + 1))
    (k₁ := 2 * (r + 1) + 2) μ (congEmbed F₀ N)
    hfund ρK (unitary_fundKoopman (by omega) μ C) (cont_fundKoopman hN μ C) hρ_act
    (moment_cong_fund_pow (p := 2 * max (2 * (r + 1)) (2 * (r + 1) + 2)) (by omega) μ C)
    hω₀_cd hω₀_inv hM₀ hM₁ hbd₀ hbd₁
  have hfe_eq : ∀ h', frameEvalProdOn (μ.restrict C.fundDom) ω₀Amb h' =
      frameEvalProd μ C ω₀Amb hmem₀ := fun _ ↦ rfl
  refine ⟨hfe_eq _ ▸ hbr.1, ?_⟩
  have hbr₂ := hbr.2; rw [hfe_eq] at hbr₂
  rw [hbr₂]; apply WithLp.ofLp_injective; funext I; refine Lp.ext_iff.mpr ?_
  have hfe0 : frameEvalProdFun (extDeriv ω₀Amb) I = 0 := funext fun q ↦ by
    change extDeriv ω₀Amb (archConeAct q (archConeBasepoint F₀ N)).1
      (fun i ↦ (2 : ℝ) • archHermAct q (prodSymElem (I i))) = 0
    rw [hω₀_cl _ (archConeAct q (archConeBasepoint F₀ N)).2]; rfl
  have hmem₁ : MemLp (frameEvalProdFun (extDeriv ω₀Amb) I) 2 (μ.restrict C.fundDom) := by
    rw [hfe0]; exact MemLp.zero
  filter_upwards [MemLp.coeFn_toLp hmem₁,
    Lp.coeFn_zero ℝ 2 (μ.restrict C.fundDom)] with q hq1 hq2
  change ((hmem₁.toLp _ : Lp ℝ 2 (μ.restrict C.fundDom)) : ArchProd F₀ N → ℝ) q =
    ((0 : Lp ℝ 2 (μ.restrict C.fundDom)) : ArchProd F₀ N → ℝ) q
  rw [hq1, hq2, hfe0]

/-- **Stable-Range Surjectivity of `borelStableMapCong`**: for every number field `F₀`,
rank `12 ≤ N`, and degree `q` with `4 * q + 5 < N`, the congruence Borel homomorphism
`borelStableMapCong F₀ N q` is surjective (`\label{thm:br-hbs-surj}`). -/
theorem borelStableMap_cong_surjective (F₀ : Type) [Field F₀] [NumberField F₀] {N q : ℕ}
    (hN : 12 ≤ N) (hq : 4 * q + 5 < N) :
    Function.Surjective (borelStableMapCong F₀ N q) := by
  classical
  cases q with
  | zero =>
      intro x
      obtain ⟨z_cyc, rfl⟩ := (ModuleCat.epi_iff_surjective
        (groupCohomology.π (Rep.trivial ℝ (congElem F₀ N) ℝ) 0)).mp inferInstance x
      let f : (Fin 0 → congElem F₀ N) → ℝ := (groupCohomology.iCocycles _ 0).hom z_cyc
      refine ⟨⟨AlternatingMap.constOfIsEmpty ℝ (ArchCartanSpace F₀ N) (Fin 0) (f Fin.elim0),
        fun _ _ ↦ rfl⟩, ?_⟩
      change (groupCohomology.π (Rep.trivial ℝ (congElem F₀ N) ℝ) 0).hom _ =
        (groupCohomology.π (Rep.trivial ℝ (congElem F₀ N) ℝ) 0).hom z_cyc
      congr 1
      apply ConcreteCategory.injective_of_mono_of_preservesPullback (groupCohomology.iCocycles _ 0)
      rw [groupCohomology.iCocycles_mk]; funext g; rw [Subsingleton.elim g Fin.elim0]
      have h0 : coneSimplex (fun i : Fin 1 ↦
            archConeAct (archEmbed F₀ N (barPrefix (Fin.elim0 : Fin 0 → congElem F₀ N) i).1.1)
              (archConeBasepoint F₀ N)) =
          (SmoothSimplex.equiv₀ 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N)).symm
            (archConeBasepoint F₀ N) := by
        ext t : 1; apply Subtype.ext
        rw [coe_coneSimplex_apply, SmoothSimplex.toContinuousMap_equiv₀_symm_apply]
        have hbp : ∀ i : Fin 1, barPrefix (Fin.elim0 : Fin 0 → congElem F₀ N) i = 1 := fun _ ↦ rfl
        simp [hbp, OneMemClass.coe_one, map_one, archConeAct_one]
      change (coneSimplex _).integral (invSmoothForm _).1 = f Fin.elim0
      rw [h0, smoothSimplex_integral_equiv₀_symm (invSmoothForm _),
        smoothForm_zero_apply_eq (invSmoothForm _) _ 0
          (fun i ↦ archCartanIncl F₀ N ((0 : Fin 0 → ArchCartanSpace F₀ N) i)),
        invSmoothForm_apply_basepoint _ 0]; rfl
  | succ r =>
      have hN1 : 1 ≤ N := (by omega); have hN2 : 2 ≤ N := (by omega); have hN5 : 5 ≤ N := (by omega)
      intro x
      obtain ⟨z_cyc, rfl⟩ := (ModuleCat.epi_iff_surjective
        (groupCohomology.π (Rep.trivial ℝ (congElem F₀ N) ℝ) (r + 1))).mp inferInstance x
      let A := Rep.trivial ℝ (congElem F₀ N) ℝ
      let z : (Fin (r + 1) → congElem F₀ N) → ℝ := (groupCohomology.iCocycles A (r + 1)).hom z_cyc
      have hz_cl : inhomogeneousCochains.d A (r + 1) z = 0 := by
        have h1 := (groupCohomology.inhomogeneousCochains A).iCycles_d (r + 1) (r + 2)
        rw [groupCohomology.inhomogeneousCochains.d_def] at h1
        simpa [z, groupCohomology.iCocycles] using congrArg (fun f ↦ f.hom z_cyc) h1
      let _ : MeasurableSpace SL(N, ℝ) := borel _; have _ : BorelSpace SL(N, ℝ) := ⟨rfl⟩
      let _ : MeasurableSpace SL(N, ℂ) := borel _; have _ : BorelSpace SL(N, ℂ) := ⟨rfl⟩
      have _ : LocallyCompactSpace SL(N, ℝ) := locCompact_sl ℝ N
      have _ : LocallyCompactSpace SL(N, ℂ) := locCompact_sl ℂ N
      let μR : Measure SL(N, ℝ) := Measure.haar; let μC : Measure SL(N, ℂ) := Measure.haar
      let μ := archProdHaar (F₀ := F₀) (N := N) μR μC
      have _ : BorelSpace (ArchProd F₀ N) := borelSpace_archProd
      have _ : μ.IsHaarMeasure := isHaarMeasure_archProdHaar μR μC
      let C : CongCover F₀ N := congCover F₀ hN5; let ρK := fundKoopman hN5 μ C
      let a₀ : (Fin (r + 2) → VoronoiFace F₀ N) → ℝ := cechPullback (toHomog z)
      let ω₀Amb := cechFormAmb hN1 a₀
      have ha₀_inv : ∀ (γ : congElem F₀ N) (S : Fin (r + 2) → VoronoiFace F₀ N),
          a₀ (fun i ↦ congProdIncl F₀ N γ • S i) = a₀ S := fun γ S ↦ by
        change toHomog z (fun i ↦ faceOrbitProj (congProdIncl F₀ N γ • S i)) =
          toHomog z (fun i ↦ faceOrbitProj (S i))
        simp_rw [faceOrbitProj_smul hN1]; exact toHomog_inv z γ _
      have ha₀_cl : cechDiff a₀ = 0 := by
        dsimp only [a₀]; rw [cechDiff_cechPullback, ← toHomog_d, hz_cl]; funext _; rfl
      have hω₀_cd : ContDiffOn ℝ 1 ω₀Amb (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
        (isSmoothForm_opens_iff (ω₀ := ω₀Amb) (fun _ ↦ rfl)).mp (isSmoothForm_cechForm hN1 a₀)
      have hω₀_cl : ∀ y ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)),
          extDeriv ω₀Amb y = 0 := fun _ hy ↦
        extDeriv_eq_zero_of_mextDeriv_eq_zero (η := cechForm hN1 a₀) (fun _ ↦ rfl)
          (by rw [mextDeriv_cechForm, ha₀_cl, cechForm_zero]) hy
      have hω₀_minv := mpullback_cechForm hN1 ha₀_inv
      have hω₀_inv : ∀ (γ : congElem F₀ N) (P : ArchPosCone F₀ N),
          (ω₀Amb (archConeAct (archEmbed F₀ N γ.1.1) P).1).compContinuousLinearMap
            (archHermAct (archEmbed F₀ N γ.1.1)) = ω₀Amb P.1 :=
        fun γ P ↦ compCLM_eq_of_mpullback_archConeAct (fun _ ↦ rfl) (hω₀_minv γ) P
      obtain ⟨M₀, M₁, hM₀_pos, hM₁_pos, hfb⟩ := cechForm_frame_bounds hN2 C a₀
      have hmem₀ : ∀ I : Fin (r + 1) → ProdSymIdx F₀ N,
          MemLp (frameEvalProdFun ω₀Amb I) 2 (μ.restrict C.fundDom) := fun I ↦
        memLp_frameEvalProdFun (k := 2 * (r + 1)) (by omega) μ C hω₀_cd.continuousOn hM₀_pos.le
          (fun q hq ↦ (hfb q hq).1) I
      obtain ⟨hbr₁, hclξ₀⟩ := cechForm_diff_closed hN hq μR μC C hω₀_cd hω₀_cl hω₀_inv
        hM₀_pos.le hM₁_pos.le (fun q hq ↦ (hfb q hq).1) (fun q hq Y ↦ (hfb q hq).2 Y) hmem₀
      obtain ⟨φ, ηs, hηs_mem, hηs_tend⟩ := hodge_decomp_fundKoopman hN (r := r)
        (by omega : 4 * (r + 1) < N + 2) μR μC C
        (frameEvalProd_mem hN5 μ C hω₀_inv hmem₀) hbr₁ hclξ₀
      exact ⟨φ, borelStableMap_cong_eq_of_hodge μR μC C hN z_cyc (hz_cl := hz_cl) rfl
        hω₀_cd hω₀_cl hω₀_minv hmem₀ φ ηs hηs_mem hηs_tend⟩

/-! ### 4. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness over `ℚ` at rank `12` exercising `borelStableMap_cong_surjective` in degrees
`q = 0` and `q = 1` (`\label{prop:br-hbs-ground}`). -/
theorem ground_higher_borel_surj :
    Function.Surjective (borelStableMapCong ℚ 12 0) ∧
      Function.Surjective (borelStableMapCong ℚ 12 1) :=
  ⟨borelStableMap_cong_surjective ℚ (by omega) (by omega),
   borelStableMap_cong_surjective ℚ (by omega) (by omega)⟩

end PaperLib.Algebra.KTheory.BorelRegulator.HigherBorelSurj

end
