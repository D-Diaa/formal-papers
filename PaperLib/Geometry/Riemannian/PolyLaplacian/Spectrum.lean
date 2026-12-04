/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.CompactCoercive
public import PaperLib.Geometry.Riemannian.PolyLaplacian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.Poisson
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Chart
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Rellich–Kondrachov Compactness and Discrete Poly-Laplacian Spectrum

Establishes under standard Lean axioms Rellich–Kondrachov compactness and the discrete
Courant–Fischer variational spectrum of the Dirichlet poly-Laplacian `(-Δ)^p` (`1 ≤ p`) on open
domains `Ω : Opens M` of compact smooth boundaryless Riemannian manifolds `(M, g)`:

1. **Rellich–Kondrachov compactness** (`isCompactOperator_sobolevH1_toLp`, `sobolevH10ToH1`,
   `isCompactOperator_sobolevH10_toLp`, `isCompactOperator_sobolevHp0_toLp`):
   partitioning `M` into finitely many small chart coordinate balls, applying
   `SobolevH1.exists_continuousLinearMap_w1p_extChartAt` and
   `W1p.isCompactOperator_valueL_restrictL`, and extending by zero proves compactness of
   `SobolevH1.toLp`, which factors through `sobolevH10ToH1` and `SobolevHp0.toH10` to yield
   compactness of `SobolevH10.toLp` and `SobolevHp0.toLp`.
2. **Infinite dimensionality of test functions** (`exists_finrank_eq_smoothCompactSupport`,
   `courantFischerSet_smoothCompactSupport_nonempty`, `not_finiteDimensional_rangeClosure_toLp`):
   transplanting disjoint Euclidean bump functions into a nonempty open set `Ω` constructs
   subspaces of `SmoothCompactSupport I Ω` of any finite dimension `k + 1` and shows that the
   closure of `Set.range (SobolevHp0.toLp)` in `L²(M)` is infinite-dimensional.
3. **Discrete variational spectrum and Courant–Fischer identification**
   (`polyDirichletEigenvalue_mul_massForm_le_of_ortho`, `exists_polyDirichlet_hilbertBasis_nat`,
   `polyDirichletEigenvalue_zero_pos`):
   applying `IsCoercive.exists_hilbertBasis_rangeClosure_nat_forall_apply_eq_smul_inner` to the
   coercive form `polyDirichletForm + massForm` and compact embedding `SobolevHp0.toLp` yields a
   nondecreasing divergent sequence of eigenvalues `0 ≤ λ_0 ≤ λ_1 ≤ ⋯ → ∞` matching
   `polyDirichletEigenvalue I Ω p k` for every `k : ℕ` with `L²`-orthonormal eigenfunctions and
   Rayleigh–Ritz lower bounds on orthogonal complements. When `M` is connected and
   `(closure (Ω : Set M))ᶜ.Nonempty`, the ground-state eigenvalue
   `polyDirichletEigenvalue I Ω p 0` is strictly positive.

## Main declarations

* `Manifold.isCompactOperator_sobolevH1_toLp`,
  `Manifold.sobolevH10ToH1`,
  `Manifold.sobolevH10ToH1_ofSmoothCompact`,
  `Manifold.sobolevH10_toLp_eq_H1_toLp`,
  `Manifold.sobolevH10_dirichletForm_eq_H1`,
  `Manifold.isCompactOperator_sobolevH10_toLp`,
  `Manifold.isCompactOperator_sobolevHp0_toLp`.
* `Manifold.exists_finrank_eq_smoothCompactSupport`,
  `Manifold.courantFischerSet_smoothCompactSupport_nonempty`,
  `Manifold.not_finiteDimensional_rangeClosure_toLp`.
* `Manifold.polyDirichletEigenvalue_mul_massForm_le_of_ortho`,
  `Manifold.exists_polyDirichlet_hilbertBasis_nat`,
  `Manifold.polyDirichletEigenvalue_zero_pos`.
-/

public section

open Bundle MeasureTheory Metric Set TauCeti TauCeti.Manifold TopologicalSpace
open LinearMap (BilinForm)
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace Manifold

/-! ### Section 1: Rellich–Kondrachov Compactness on Closed Manifolds -/

private def modelEquivEuclidean (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ((Module.finBasis ℝ E).equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm).toContinuousLinearEquiv

section Compactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private structure ChartCompactPiece (p : M) where
  L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  center : M
  Ω : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
  V : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
  hV_cl : closure (V : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) ⊆
    (Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
  hV_cpt : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))))
  r : ℝ
  hr : 0 < r
  hrt : ball (extChartAt I center center) r ⊆ (extChartAt I center).target
  hV_ball : ∀ y ∈ (V : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))),
    L.symm y ∈ ball (extChartAt I center center) r
  densityBound : ℝ
  hdensity_pos : 0 < densityBound
  hdensity_le : ∀ y ∈ ball (extChartAt I center center) r,
    chartVolumeDensity (I := I) center ((extChartAt I center).symm y) ≤ densityBound
  T : SobolevH1 I M →L[ℝ] W1p volume Ω 2
  hT_val : ∀ w : SobolevH1 I M, W1p.value (T w) =ᵐ[volume.restrict (Ω : Set _)]
    fun y ↦ SobolevH1.toLp w ((extChartAt I center).symm (L.symm y))
  U : Set M
  hU_open : IsOpen U
  hp_mem : p ∈ U
  hU_eq : U = (extChartAt I center).source ∩
    extChartAt I center ⁻¹' (L ⁻¹' (V : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))))

private lemma exists_chartCompactPiece (p : M) :
    Nonempty (ChartCompactPiece (I := I) (M := M) p) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let L : E ≃L[ℝ] F := modelEquivEuclidean E
  obtain ⟨Ω, hLmem, _, T, _, hTval⟩ :=
    SobolevH1.exists_continuousLinearMap_w1p_extChartAt (I := I) (M := M) p L
  obtain ⟨_, _, r, hr, hrt, hball⟩ :=
    exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo (I := I) (M := M) p
  have hmem_pre : L (extChartAt I p p) ∈ L.symm ⁻¹' ball (extChartAt I p p) r := by
    rw [mem_preimage, L.symm_apply_apply]; exact mem_ball_self hr
  have hopen_int : IsOpen ((Ω : Set F) ∩ L.symm ⁻¹' ball (extChartAt I p p) r) :=
    Ω.isOpen.inter (isOpen_ball.preimage L.symm.continuous)
  obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp hopen_int _ ⟨hLmem, hmem_pre⟩
  let V : Opens F := ⟨ball (L (extChartAt I p p)) (δ / 2), isOpen_ball⟩
  have hV_cl_sub : closure (V : Set F) ⊆ (Ω : Set F) :=
    closure_ball_subset_closedBall.trans ((closedBall_subset_ball (half_lt_self hδpos)).trans
      (hδsub.trans inter_subset_left))
  have hV_ball : ∀ y ∈ (V : Set F), L.symm y ∈ ball (extChartAt I p p) r := fun y hy ↦
    (hδsub (ball_subset_ball (half_lt_self hδpos).le hy)).2
  have hV_cpt : IsCompact (closure (V : Set F)) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hρp_pos : 0 < chartVolumeDensity (I := I) p p :=
    chartVolumeDensity_pos p (FiberBundle.mem_baseSet_trivializationAt' p)
  let U : Set M := (extChartAt I p).source ∩ extChartAt I p ⁻¹' (L ⁻¹' (V : Set F))
  have hU_open : IsOpen U := isOpen_extChartAt_preimage' p (V.isOpen.preimage L.continuous)
  have hp_mem : p ∈ U := ⟨mem_extChartAt_source p, by
    change L (extChartAt I p p) ∈ ball (L (extChartAt I p p)) (δ / 2)
    exact mem_ball_self (half_pos hδpos)⟩
  exact ⟨{
    L := L
    center := p
    Ω := Ω
    V := V
    hV_cl := hV_cl_sub
    hV_cpt := hV_cpt
    r := r
    hr := hr
    hrt := hrt
    hV_ball := hV_ball
    densityBound := 2 * chartVolumeDensity (I := I) p p
    hdensity_pos := by positivity
    hdensity_le := fun y hy ↦ (hball y hy).2.2.le
    T := T
    hT_val := hTval
    U := U
    hU_open := hU_open
    hp_mem := hp_mem
    hU_eq := rfl }⟩

private def pieceMap {p : M} (P : ChartCompactPiece (I := I) (M := M) p) :
    M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  @Set.piecewise _ _ (extChartAt I P.center).source (fun x ↦ P.L (extChartAt I P.center x))
    (fun _ ↦ 0) (Classical.decPred _)

omit [I.Boundaryless] in
private lemma measurable_pieceMap {p : M} (P : ChartCompactPiece (I := I) (M := M) p) :
    Measurable (pieceMap P) := by
  classical
  have h1 : ContinuousOn (fun x ↦ P.L (extChartAt I P.center x)) (extChartAt I P.center).source :=
    P.L.continuous.comp_continuousOn (continuousOn_extChartAt _)
  exact ContinuousOn.measurable_piecewise h1 continuousOn_const
    (isOpen_extChartAt_source _).measurableSet

omit [I.Boundaryless] in
private lemma piece_map_le_smul {p : M} (P : ChartCompactPiece (I := I) (M := M) p)
    {A : Set M} (hA_meas : MeasurableSet A) (hAU : A ⊆ P.U) :
    ∃ C_enn : ℝ≥0∞, C_enn ≠ ⊤ ∧
      ((riemannianVolume I M).restrict A).map (pieceMap P) ≤
        C_enn • (volume.restrict (P.V : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) := by
  classical
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hψ_meas : Measurable (pieceMap P) := measurable_pieceMap P
  have hψ_eq : ∀ x ∈ (extChartAt I P.center).source,
      pieceMap P x = P.L (extChartAt I P.center x) := fun x hx ↦ by
    dsimp only [pieceMap]
    exact Set.piecewise_eq_of_mem _ _ _ hx
  have hA_src : A ⊆ (extChartAt I P.center).source :=
    hAU.trans (P.hU_eq ▸ inter_subset_left)
  have : ((Module.finBasis ℝ E).addHaar.map P.L).IsAddHaarMeasure :=
    P.L.isAddHaarMeasure_map (Module.finBasis ℝ E).addHaar
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (Module.finBasis ℝ E).addHaar.map P.L = c • (volume : Measure F) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  let C_enn : ℝ≥0∞ := ENNReal.ofReal P.densityBound * (c : ℝ≥0∞)
  have hC_ne_top : C_enn ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top
  refine ⟨C_enn, hC_ne_top, Measure.le_iff.2 fun S hS ↦ ?_⟩
  rw [Measure.map_apply hψ_meas hS, Measure.restrict_apply (hψ_meas hS), smul_apply, smul_eq_mul,
    Measure.restrict_apply hS, ← lintegral_indicator_one ((hψ_meas hS).inter hA_meas),
    lintegral_indicator ((hψ_meas hS).inter hA_meas)]
  have hsub_src : (pieceMap P ⁻¹' S) ∩ A ⊆ (chartAt H P.center).source := by
    rw [← extChartAt_source (I := I)]; exact inter_subset_right.trans hA_src
  rw [setLIntegral_riemannianVolume_of_subset (I := I) hsub_src ((hψ_meas hS).inter hA_meas)]
  have himg_sub : extChartAt I P.center '' ((pieceMap P ⁻¹' S) ∩ A) ⊆
      P.L ⁻¹' (S ∩ (P.V : Set F)) := by
    rintro y ⟨x, ⟨hxS, hxA⟩, rfl⟩
    have hxU := hAU hxA
    rw [P.hU_eq] at hxU
    have hψx : pieceMap P x = P.L (extChartAt I P.center x) := hψ_eq x hxU.1
    rw [mem_preimage]
    refine ⟨?_, hxU.2⟩
    simpa only [mem_preimage, hψx] using hxS
  have hbound :
      ∫⁻ y in extChartAt I P.center '' ((pieceMap P ⁻¹' S) ∩ A),
          ENNReal.ofReal (chartVolumeDensity (I := I) P.center ((extChartAt I P.center).symm y)) *
            (1 : M → ℝ≥0∞) ((extChartAt I P.center).symm y) ∂(Module.finBasis ℝ E).addHaar ≤
        ENNReal.ofReal P.densityBound *
          (Module.finBasis ℝ E).addHaar (P.L ⁻¹' (S ∩ (P.V : Set F))) := by
    calc ∫⁻ y in extChartAt I P.center '' ((pieceMap P ⁻¹' S) ∩ A),
            ENNReal.ofReal (chartVolumeDensity (I := I) P.center ((extChartAt I P.center).symm y)) *
              1 ∂(Module.finBasis ℝ E).addHaar
        ≤ ∫⁻ _y in extChartAt I P.center '' ((pieceMap P ⁻¹' S) ∩ A),
            ENNReal.ofReal P.densityBound ∂(Module.finBasis ℝ E).addHaar := by
          refine setLIntegral_mono_ae' ?_ (Filter.Eventually.of_forall fun y hy ↦ ?_)
          · exact ((hψ_meas hS).inter hA_meas).image_extChartAt P.center
              (inter_subset_right.trans hA_src)
          · rw [mul_one]
            obtain ⟨x, ⟨_, hxA⟩, rfl⟩ := hy
            have hxU := hAU hxA
            rw [P.hU_eq] at hxU
            have hy_ball : extChartAt I P.center x ∈ ball (extChartAt I P.center P.center) P.r := by
              have h := P.hV_ball _ hxU.2
              rwa [P.L.symm_apply_apply] at h
            exact ENNReal.ofReal_le_ofReal (P.hdensity_le _ hy_ball)
      _ = ENNReal.ofReal P.densityBound *
            (Module.finBasis ℝ E).addHaar (extChartAt I P.center '' ((pieceMap P ⁻¹' S) ∩ A)) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal P.densityBound *
            (Module.finBasis ℝ E).addHaar (P.L ⁻¹' (S ∩ (P.V : Set F))) :=
          mul_le_mul_of_nonneg_left (measure_mono himg_sub) bot_le
  refine hbound.trans_eq ?_
  have hL_meas : MeasurableSet (S ∩ (P.V : Set F)) := hS.inter P.V.isOpen.measurableSet
  rw [← Measure.map_apply P.L.continuous.measurable hL_meas, hc, smul_apply, ENNReal.smul_def,
    smul_eq_mul, ← mul_assoc]

private def pieceRestrictOp {p : M} (P : ChartCompactPiece (I := I) (M := M) p)
    {A : Set M} (hA_meas : MeasurableSet A) (hAU : A ⊆ P.U) :
    SobolevH1 I M →L[ℝ] Lp ℝ 2 ((riemannianVolume I M).restrict A) :=
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hVO : P.V ≤ P.Ω := SetLike.coe_subset_coe.mp (subset_closure.trans P.hV_cl)
  let R_val : W1p volume P.Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (P.V : Set F)) :=
    (W1p.valueL (mu := volume) (Omega := P.V) (p := 2)).comp (W1p.restrictL hVO)
  have hspec := (piece_map_le_smul P hA_meas hAU).choose_spec
  let Q : Lp ℝ 2 (volume.restrict (P.V : Set F)) →L[ℝ]
      Lp ℝ 2 ((riemannianVolume I M).restrict A) :=
    Lp.compOfMapLeSmul ℝ (measurable_pieceMap P) hspec.1 hspec.2
  Q.comp (R_val.comp P.T)

private def pieceCompactOp {p : M} (P : ChartCompactPiece (I := I) (M := M) p)
    {A : Set M} (hA_meas : MeasurableSet A) (hAU : A ⊆ P.U) :
    SobolevH1 I M →L[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
  have hle_univ :
      riemannianVolume I M ≤ (1 : ENNReal) • (riemannianVolume I M).restrict Set.univ := by
    rw [Measure.restrict_univ, one_smul]
  let E_ext : Lp ℝ 2 ((riemannianVolume I M).restrict A) →L[ℝ]
      Lp ℝ 2 (riemannianVolume I M) :=
    (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top hle_univ).comp
      (extendByZeroLpₗᵢ ℝ (riemannianVolume I M) hA_meas.nullMeasurableSet
        (subset_univ A)).toContinuousLinearMap
  E_ext.comp (pieceRestrictOp P hA_meas hAU)

omit [I.Boundaryless] in
private lemma isCompactOperator_pieceCompactOp {p : M} (P : ChartCompactPiece (I := I) (M := M) p)
    {A : Set M} (hA_meas : MeasurableSet A) (hAU : A ⊆ P.U) :
    IsCompactOperator (pieceCompactOp P hA_meas hAU) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hVO : P.V ≤ P.Ω := SetLike.coe_subset_coe.mp (subset_closure.trans P.hV_cl)
  let R_val : W1p volume P.Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (P.V : Set F)) :=
    (W1p.valueL (mu := volume) (Omega := P.V) (p := 2)).comp (W1p.restrictL hVO)
  have hspec := (piece_map_le_smul P hA_meas hAU).choose_spec
  let Q : Lp ℝ 2 (volume.restrict (P.V : Set F)) →L[ℝ]
      Lp ℝ 2 ((riemannianVolume I M).restrict A) :=
    Lp.compOfMapLeSmul ℝ (measurable_pieceMap P) hspec.1 hspec.2
  have hle_univ :
      riemannianVolume I M ≤ (1 : ENNReal) • (riemannianVolume I M).restrict Set.univ := by
    rw [Measure.restrict_univ, one_smul]
  let E_ext : Lp ℝ 2 ((riemannianVolume I M).restrict A) →L[ℝ]
      Lp ℝ 2 (riemannianVolume I M) :=
    (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top hle_univ).comp
      (extendByZeroLpₗᵢ ℝ (riemannianVolume I M) hA_meas.nullMeasurableSet
        (subset_univ A)).toContinuousLinearMap
  have hR : IsCompactOperator R_val := W1p.isCompactOperator_valueL_restrictL P.hV_cpt P.hV_cl
  exact ((hR.comp_clm P.T).clm_comp Q).clm_comp E_ext

omit [I.Boundaryless] in
private lemma pieceCompactOp_ae_eq_indicator {p : M}
    (P : ChartCompactPiece (I := I) (M := M) p)
    {A : Set M} (hA_meas : MeasurableSet A) (hAU : A ⊆ P.U) (w : SobolevH1 I M) :
    (pieceCompactOp P hA_meas hAU w : M → ℝ) =ᵐ[riemannianVolume I M]
      A.indicator (SobolevH1.toLp w) := by
  classical
  have hA_null : NullMeasurableSet A (riemannianVolume I M) := hA_meas.nullMeasurableSet
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hVO : P.V ≤ P.Ω := SetLike.coe_subset_coe.mp (subset_closure.trans P.hV_cl)
  let R_val : W1p volume P.Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (P.V : Set F)) :=
    (W1p.valueL (mu := volume) (Omega := P.V) (p := 2)).comp (W1p.restrictL hVO)
  have hψ_meas : Measurable (pieceMap P) := measurable_pieceMap P
  have hψ_eq : ∀ x ∈ (extChartAt I P.center).source,
      pieceMap P x = P.L (extChartAt I P.center x) := fun x hx ↦ by
    dsimp only [pieceMap]
    exact Set.piecewise_eq_of_mem _ _ _ hx
  have hspec := (piece_map_le_smul P hA_meas hAU).choose_spec
  let Q : Lp ℝ 2 (volume.restrict (P.V : Set F)) →L[ℝ]
      Lp ℝ 2 ((riemannianVolume I M).restrict A) :=
    Lp.compOfMapLeSmul ℝ hψ_meas hspec.1 hspec.2
  have hle_univ :
      riemannianVolume I M ≤ (1 : ENNReal) • (riemannianVolume I M).restrict Set.univ := by
    rw [Measure.restrict_univ, one_smul]
  let E_ext : Lp ℝ 2 ((riemannianVolume I M).restrict A) →L[ℝ]
      Lp ℝ 2 (riemannianVolume I M) :=
    (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top hle_univ).comp
      (extendByZeroLpₗᵢ ℝ (riemannianVolume I M) hA_null (subset_univ A)).toContinuousLinearMap
  have hR_ae : R_val (P.T w) =ᵐ[volume.restrict (P.V : Set F)]
      fun y ↦ SobolevH1.toLp w ((extChartAt I P.center).symm (P.L.symm y)) := by
    have h1 := W1p.value_restrictL_ae (mu := volume) (p := 2) hVO (P.T w)
    have h2 := (P.hT_val w).filter_mono (ae_mono (Measure.restrict_mono_set volume hVO))
    filter_upwards [h1, h2] with y hy1 hy2
    simpa only [R_val, ContinuousLinearMap.comp_apply, W1p.valueL_apply] using hy1.trans hy2
  have hQ_ae : Q (R_val (P.T w)) =ᵐ[(riemannianVolume I M).restrict A] SobolevH1.toLp w := by
    have hqmp := QuasiMeasurePreserving.of_map_le_smul hψ_meas hspec.2
    filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) hψ_meas hspec.1 hspec.2 (R_val (P.T w)),
      hqmp.ae_eq_comp hR_ae, ae_restrict_mem hA_meas] with x h1 h2 hxA
    have hxU := hAU hxA
    rw [P.hU_eq] at hxU
    have hψx : pieceMap P x = P.L (extChartAt I P.center x) := hψ_eq x hxU.1
    change (Q (R_val (P.T w)) : M → ℝ) x = (SobolevH1.toLp w : M → ℝ) x
    have hcomp : (R_val (P.T w) : F → ℝ) (pieceMap P x) =
        SobolevH1.toLp w ((extChartAt I P.center).symm (P.L.symm (pieceMap P x))) := h2
    rw [h1, Function.comp_apply, hcomp, hψx, P.L.symm_apply_apply,
      (extChartAt I P.center).left_inv hxU.1]
  have hE_mem : ∀ᵐ x ∂riemannianVolume I M,
      x ∈ A → E_ext (Q (R_val (P.T w))) x = SobolevH1.toLp w x := by
    have h1 := Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top
      hle_univ
      (extendByZeroLpₗᵢ ℝ (riemannianVolume I M) hA_null (subset_univ A) (Q (R_val (P.T w))))
    have h2 := (coeFn_extendByZeroLpₗᵢ ℝ hA_null (subset_univ A) (Q (R_val (P.T w)))).filter_mono
      (ae_mono (Measure.restrict_univ (μ := riemannianVolume I M)).ge)
    have h3 := (ae_restrict_iff' hA_meas).mp hQ_ae
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3 hxA
    change ((Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top hle_univ)
      ((extendByZeroLpₗᵢ ℝ (riemannianVolume I M) hA_null (subset_univ A))
        (Q (R_val (P.T w))))) x = (SobolevH1.toLp w) x
    rw [hx1, hx2, indicator_of_mem hxA, hx3 hxA]
  have hE_notMem : ∀ᵐ x ∂riemannianVolume I M,
      x ∉ A → E_ext (Q (R_val (P.T w))) x = 0 := by
    have h1 := Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top
      hle_univ
      (extendByZeroLpₗᵢ ℝ (riemannianVolume I M) hA_null (subset_univ A) (Q (R_val (P.T w))))
    have h2 := (ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ hA_null (subset_univ A)
      (Q (R_val (P.T w)))).filter_mono
      (ae_mono (Measure.restrict_univ (μ := riemannianVolume I M)).ge)
    filter_upwards [h1, h2] with x hx1 hx2 hxA
    change ((Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top hle_univ)
      ((extendByZeroLpₗᵢ ℝ (riemannianVolume I M) hA_null (subset_univ A))
        (Q (R_val (P.T w))))) x = 0
    rw [hx1, hx2 hxA]
  have hE_univ : (E_ext (Q (R_val (P.T w))) : M → ℝ) =ᵐ[riemannianVolume I M]
      A.indicator (SobolevH1.toLp w) := by
    filter_upwards [hE_mem, hE_notMem] with x hmem hnot
    by_cases hxA : x ∈ A
    · rw [hmem hxA, indicator_of_mem hxA]
    · rw [hnot hxA, indicator_of_notMem hxA]
  dsimp only [pieceCompactOp, pieceRestrictOp]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  exact hE_univ

/-- **Rellich–Kondrachov compactness on a closed Riemannian manifold**:
the canonical `L²` embedding `SobolevH1.toLp : H¹(M) →L[ℝ] L²(M, dV)` is a compact linear
operator. -/
theorem isCompactOperator_sobolevH1_toLp :
    IsCompactOperator (SobolevH1.toLp (I := I) (M := M)) := by
  classical
  by_cases hM : IsEmpty M
  · have hzero : (SobolevH1.toLp (I := I) (M := M)) = 0 := by
      ext1 w; apply Lp.ext; exact Filter.Eventually.of_forall fun x ↦ hM.elim x
    rw [hzero]
    exact isCompactOperator_zero
  rw [not_isEmpty_iff] at hM
  let P : (p : M) → ChartCompactPiece (I := I) (M := M) p :=
    fun p ↦ Classical.choice (exists_chartCompactPiece p)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun p : M ↦ (P p).U)
    (fun p ↦ (P p).hU_open) fun x _ ↦ Set.mem_iUnion.mpr ⟨x, (P x).hp_mem⟩
  let e : Fin s.card ≃ s := s.equivFin.symm
  let U : Fin s.card → Set M := fun i ↦ (P (e i).1).U
  let A : Fin s.card → Set M := fun i ↦ U i \ ⋃ j ∈ Finset.Iio i, U j
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦
    (P (e i).1).hU_open.measurableSet.diff
      (MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ ↦ (P (e j).1).hU_open.measurableSet)
  have hAU : ∀ i, A i ⊆ U i := fun _ ↦ sdiff_subset
  have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · rw [Set.disjoint_left]
      intro x hxi hxj
      exact hxj.2 (Set.mem_biUnion (Finset.mem_Iio.mpr hlt) (hAU i hxi))
    · rw [Set.disjoint_right]
      intro x hxj hxi
      exact hxi.2 (Set.mem_biUnion (Finset.mem_Iio.mpr hlt) (hAU j hxj))
  have hA_union : ⋃ i, A i = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    have hxU : ∃ i : Fin s.card, x ∈ U i := by
      have hx_cov : x ∈ ⋃ p ∈ s, (P p).U := hs (Set.mem_univ x)
      simp only [Set.mem_iUnion, exists_prop] at hx_cov
      obtain ⟨p, hp, hxp⟩ := hx_cov
      refine ⟨e.symm ⟨p, hp⟩, ?_⟩
      change x ∈ (P (e (e.symm ⟨p, hp⟩)).1).U
      rw [e.apply_symm_apply]
      exact hxp
    let i₀ := Fin.find (fun i ↦ x ∈ U i) hxU
    refine Set.mem_iUnion.mpr ⟨i₀, Fin.find_spec hxU, ?_⟩
    simp only [Set.mem_iUnion, Finset.mem_Iio, exists_prop, not_exists, not_and]
    intro j hj hxj
    exact Fin.find_min hxU hj hxj
  let K : Fin s.card → (SobolevH1 I M →L[ℝ] Lp ℝ 2 (riemannianVolume I M)) :=
    fun i ↦ pieceCompactOp (P (e i).1) (hA_meas i) (hAU i)
  have hK_compact : ∀ i, IsCompactOperator (K i) := fun i ↦
    isCompactOperator_pieceCompactOp (P (e i).1) (hA_meas i) (hAU i)
  have hsum_compact : IsCompactOperator (∑ i : Fin s.card, K i : SobolevH1 I M →L[ℝ] _) := by
    have hrec : ∀ t : Finset (Fin s.card),
        IsCompactOperator (∑ i ∈ t, K i : SobolevH1 I M →L[ℝ] _) :=
      fun t ↦ by
        induction t using Finset.induction_on with
        | empty =>
          simpa using isCompactOperator_zero (M₁ := SobolevH1 I M)
            (M₂ := Lp ℝ 2 (riemannianVolume I M))
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha]
          simpa only [FunLike.coe_add] using (hK_compact a).add ih
    exact hrec Finset.univ
  have h_eq : (SobolevH1.toLp (I := I) (M := M) : SobolevH1 I M → Lp ℝ 2 (riemannianVolume I M)) =
      (∑ i : Fin s.card, K i : SobolevH1 I M →L[ℝ] _) := by
    ext1 w
    apply Lp.ext
    have hae_K : ∀ i : Fin s.card, (K i w : M → ℝ) =ᵐ[riemannianVolume I M]
        (A i).indicator (SobolevH1.toLp w) :=
      fun i ↦ pieceCompactOp_ae_eq_indicator (P (e i).1) (hA_meas i) (hAU i) w
    have hae_all : ∀ᵐ x ∂riemannianVolume I M,
        ∀ i : Fin s.card, (K i w : M → ℝ) x = (A i).indicator (SobolevH1.toLp w) x :=
      ae_all_iff.mpr hae_K
    have hsum_coe : (↑(∑ i : Fin s.card, K i w) : M → ℝ) =ᵐ[riemannianVolume I M]
        ∑ i : Fin s.card, (K i w : M → ℝ) := by
      have hrec : ∀ t : Finset (Fin s.card),
          (↑(∑ i ∈ t, K i w) : M → ℝ) =ᵐ[riemannianVolume I M]
            ∑ i ∈ t, (K i w : M → ℝ) := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simpa using Lp.coeFn_zero ℝ 2 (riemannianVolume I M)
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (K a w) (∑ i ∈ t, K i w), ih] with x hx1 hx2
          rw [hx1, Pi.add_apply, hx2]; rfl
      exact hrec Finset.univ
    filter_upwards [hsum_coe, hae_all] with x hx1 hx2
    rw [sum_apply, hx1, Finset.sum_apply]
    have hsum_ind : ∑ i : Fin s.card, (A i).indicator (SobolevH1.toLp w) x =
        (SobolevH1.toLp w : M → ℝ) x := by
      have hx_mem : x ∈ ⋃ i, A i := hA_union.symm ▸ Set.mem_univ x
      obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hx_mem
      rw [Finset.sum_eq_single i₀]
      · exact indicator_of_mem hi₀ _
      · intro j _ hji
        exact indicator_of_notMem (Set.disjoint_left.mp (hA_disj hji.symm) hi₀) _
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    calc (SobolevH1.toLp w : M → ℝ) x
        = ∑ i : Fin s.card, (A i).indicator (SobolevH1.toLp w) x := hsum_ind.symm
      _ = ∑ i : Fin s.card, (K i w : M → ℝ) x := Finset.sum_congr rfl fun i _ ↦ (hx2 i).symm
  rw [h_eq]
  exact hsum_compact

private def preToH1 (Ω : Opens M) : PreSobolevH10 I Ω →L[ℝ] SobolevH1 I M :=
  LinearMap.mkContinuous
    (SobolevH1.ofSmooth ∘ₗ (smoothCompactSupport I Ω).subtype ∘ₗ PreSobolevH10.ofPre.toLinearMap) 1
    fun u ↦ by
      obtain ⟨u, rfl⟩ := PreSobolevH10.toPre.surjective u
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, PreSobolevH10.ofPre_toPre, SobolevH1.inner_ofSmooth,
        PreSobolevH10.inner_toPre, massBilinForm_apply, dirichletBilinForm_apply]
      rfl

/-- Canonical continuous inclusion `SobolevH10 I Ω →L[ℝ] SobolevH1 I M` on a compact manifold. -/
def sobolevH10ToH1 (Ω : Opens M) : SobolevH10 I Ω →L[ℝ] SobolevH1 I M :=
  (preToH1 Ω).fromCompletion

omit [I.Boundaryless] in
/-- Action of `sobolevH10ToH1` on embedded compactly supported smooth test functions. -/
@[simp, grind =]
theorem sobolevH10ToH1_ofSmoothCompact (Ω : Opens M) (u : SmoothCompactSupport I Ω) :
    sobolevH10ToH1 Ω (SobolevH10.ofSmoothCompact u) = SobolevH1.ofSmooth u.1 := by
  rw [sobolevH10ToH1, SobolevH10.ofSmoothCompact_apply,
    ContinuousLinearMap.fromCompletion_apply_coe, preToH1, LinearMap.mkContinuous_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    PreSobolevH10.ofPre_toPre]
  rfl

omit [I.Boundaryless] in
/-- Compatibility of `sobolevH10ToH1` with the `L²` embeddings on `H¹₀(Ω)` and `H¹(M)`. -/
theorem sobolevH10_toLp_eq_H1_toLp (Ω : Opens M) (w : SobolevH10 I Ω) :
    SobolevH10.toLp w = SobolevH1.toLp (sobolevH10ToH1 Ω w) := by
  induction w using SobolevH10.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h u =>
    rw [sobolevH10ToH1_ofSmoothCompact]
    apply Lp.ext
    have h1 := SobolevH10.toLp_ofSmoothCompact_ae_eq u
    have h2 : SobolevH1.toLp (SobolevH1.ofSmooth u.1) =ᵐ[riemannianVolume I M] (u : M → ℝ) := by
      rw [SobolevH1.toLp_ofSmooth]
      exact ContinuousMap.coeFn_toLp (riemannianVolume I M) (u.1 : C(M, ℝ))
    exact h1.trans h2.symm

omit [I.Boundaryless] in
/-- Compatibility of `sobolevH10ToH1` with the Dirichlet energy forms on `H¹₀(Ω)` and `H¹(M)`. -/
theorem sobolevH10_dirichletForm_eq_H1 (Ω : Opens M) (w v : SobolevH10 I Ω) :
    SobolevH10.dirichletForm w v =
      SobolevH1.dirichletForm (sobolevH10ToH1 Ω w) (sobolevH10ToH1 Ω v) := by
  refine SobolevH10.induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  refine SobolevH10.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun z ↦ ?_
  rw [sobolevH10ToH1_ofSmoothCompact, sobolevH10ToH1_ofSmoothCompact,
    SobolevH10.dirichletForm_ofSmoothCompact, SobolevH1.dirichletForm_ofSmooth,
    dirichletBilinForm_apply]
  rfl

/-- **Rellich–Kondrachov compactness** for `SobolevH10.toLp : H¹₀(Ω) →L[ℝ] L²(M, dV)` on a compact
boundaryless Riemannian manifold. -/
theorem isCompactOperator_sobolevH10_toLp (Ω : Opens M) :
    IsCompactOperator (SobolevH10.toLp (I := I) (Ω := Ω)) := by
  have hcomp : SobolevH10.toLp (I := I) (Ω := Ω) =
      (SobolevH1.toLp (I := I) (M := M)).comp (sobolevH10ToH1 Ω) := by
    ext1 w; exact sobolevH10_toLp_eq_H1_toLp Ω w
  rw [hcomp]
  exact isCompactOperator_sobolevH1_toLp.comp_clm (sobolevH10ToH1 Ω)

end Compactness

section CompactnessHp0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Rellich–Kondrachov compactness** for `SobolevHp0.toLp : H^p₀(Ω) →L[ℝ] L²(M, dV)` (`1 ≤ p`)
on a compact smooth boundaryless Riemannian manifold. -/
theorem isCompactOperator_sobolevHp0_toLp (Ω : Opens M) {p : ℕ} (hp : 1 ≤ p) :
    IsCompactOperator (SobolevHp0.toLp (I := I) (Ω := Ω) (p := p)) := by
  have hcomp : SobolevHp0.toLp (I := I) (Ω := Ω) (p := p) =
      (SobolevH10.toLp (I := I) (Ω := Ω)).comp (SobolevHp0.toH10 hp) := by
    ext1 w; exact SobolevHp0.toLp_eq_H10_toLp hp w
  rw [hcomp]
  exact (isCompactOperator_sobolevH10_toLp Ω).comp_clm (SobolevHp0.toH10 hp)

end CompactnessHp0

/-! ### Section 2: Infinite Dimensionality of Test Functions on Nonempty Open Sets -/

section TestFunctionSubspaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Every nonempty open set `Ω ⊆ M` on a manifold of dimension `≥ 1` contains a
`(k + 1)`-dimensional subspace of compactly supported smooth functions
`SmoothCompactSupport I Ω`. -/
theorem exists_finrank_eq_smoothCompactSupport [FiniteDimensional ℝ E] [I.Boundaryless]
    [T2Space M] [IsManifold I ∞ M] (hdim : 1 ≤ Module.finrank ℝ E)
    {Ω : Opens M} (hΩ : (Ω : Set M).Nonempty) (k : ℕ) :
    ∃ (u : Fin (k + 1) → SmoothCompactSupport I Ω) (pts : Fin (k + 1) → M),
      (∀ i j, u i (pts j) = if i = j then 1 else 0) ∧
      LinearIndependent ℝ u := by
  have hNontriv : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨v, hv⟩ := exists_norm_eq (E := E) (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨c, hc⟩ := hΩ
  have hsymm_cont : ContinuousAt (extChartAt I c).symm (extChartAt I c c) :=
    (continuousOn_extChartAt_symm c).continuousAt (extChartAt_target_mem_nhds c)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (extChartAt_target_mem_nhds (I := I) c)
      (hsymm_cont.preimage_mem_nhds (by
        rw [(extChartAt I c).left_inv (mem_extChartAt_source c)]
        exact Ω.isOpen.mem_nhds hc)))
  let c₀ : E := extChartAt I c c
  let step : ℝ := r / (2 * (k : ℝ) + 4)
  let ρ : ℝ := r / (4 * (k : ℝ) + 8)
  have hstep_pos : 0 < step := by positivity
  have hρ_pos : 0 < ρ := by positivity
  let center : Fin (k + 1) → E := fun i ↦ c₀ + ((2 * (i : ℝ) + 1) * step) • v
  have hball_sub : ∀ i : Fin (k + 1), closedBall (center i) ρ ⊆ ball c₀ r := by
    intro i y hy
    rw [mem_ball]
    have hy' : dist y (center i) ≤ ρ := mem_closedBall.mp hy
    have hci : dist (center i) c₀ = (2 * (i : ℝ) + 1) * step := by
      dsimp only [center]
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs]
      exact abs_of_pos (by positivity)
    have hi_le : (i : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ i.2
    have hdist : dist y c₀ ≤ (2 * (k : ℝ) + 1) * step + ρ := by
      calc dist y c₀ ≤ dist y (center i) + dist (center i) c₀ := dist_triangle _ _ _
        _ ≤ ρ + (2 * (i : ℝ) + 1) * step := add_le_add hy' hci.le
        _ ≤ (2 * (k : ℝ) + 1) * step + ρ := by
            nlinarith [hstep_pos]
    have hlt : (2 * (k : ℝ) + 1) * step + ρ < r := by
      dsimp only [step, ρ]
      have hdenom : 0 < 4 * (k : ℝ) + 8 := by positivity
      calc (2 * (k : ℝ) + 1) * (r / (2 * (k : ℝ) + 4)) + r / (4 * (k : ℝ) + 8)
          = r * ((4 * (k : ℝ) + 3) / (4 * (k : ℝ) + 8)) := by field_simp; ring
        _ < r * 1 := by
            refine mul_lt_mul_of_pos_left ?_ hr
            rw [div_lt_one hdenom]; linarith
        _ = r := mul_one r
    exact lt_of_le_of_lt hdist hlt
  have hdisj_ball : Pairwise fun i j : Fin (k + 1) ↦
      Disjoint (closedBall (center i) ρ) (closedBall (center j) ρ) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    have h1 : dist y (center i) ≤ ρ := mem_closedBall.mp hyi
    have h2 : dist y (center j) ≤ ρ := mem_closedBall.mp hyj
    have htri : dist (center i) (center j) ≤ 2 * ρ := by
      calc dist (center i) (center j) ≤ dist (center i) y + dist y (center j) :=
            dist_triangle _ _ _
        _ = dist y (center i) + dist y (center j) := by rw [dist_comm]
        _ ≤ ρ + ρ := add_le_add h1 h2
        _ = 2 * ρ := by ring
    have hdiff : dist (center i) (center j) = |2 * ((i : ℝ) - (j : ℝ))| * step := by
      have hsub : center i - center j = ((2 * ((i : ℝ) - (j : ℝ))) * step) • v := by
        simp only [center]
        rw [add_sub_add_left_eq_sub, ← sub_smul]
        congr 1; ring
      rw [dist_eq_norm, hsub, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos hstep_pos]
    have hne_real : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
        rw [abs_of_pos (by linarith)]; linarith
    have hge : 4 * ρ ≤ dist (center i) (center j) := by
      rw [hdiff]
      have h21 : (2 : ℝ) ≤ |2 * ((i : ℝ) - (j : ℝ))| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      calc 4 * ρ = 2 * step := by dsimp only [ρ, step]; field_simp; ring
        _ ≤ |2 * ((i : ℝ) - (j : ℝ))| * step := mul_le_mul_of_nonneg_right h21 hstep_pos.le
    linarith
  let b (i : Fin (k + 1)) : ContDiffBump (center i) :=
    ⟨ρ / 2, ρ, half_pos hρ_pos, half_lt_self hρ_pos⟩
  have hex : ∀ i : Fin (k + 1),
      ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u ∧ HasCompactSupport u ∧
        tsupport u ⊆ (extChartAt I c).symm '' closedBall (center i) ρ ∧
        ∀ y ∈ (extChartAt I c).target, u ((extChartAt I c).symm y) = b i y := fun i ↦ by
    obtain ⟨u, h1, h2, h3, h4⟩ := exists_contMDiff_comp_extChartAt_symm_eq (n := (∞ : WithTop ℕ∞))
      (I := I) (c := c) (b i).contDiff (b i).hasCompactSupport (by
        rw [(b i).tsupport_eq]
        exact (hball_sub i).trans fun y hy ↦ (hball hy).1)
    rw [(b i).tsupport_eq] at h3
    exact ⟨u, h1, h2, h3, h4⟩
  choose f hf_diff hf_supp hf_tsupp hf_eq using hex
  let F : Fin (k + 1) → C^∞⟮I, M; ℝ⟯ := fun i ↦ ⟨f i, hf_diff i⟩
  let u : Fin (k + 1) → SmoothCompactSupport I Ω := fun i ↦
    SmoothCompactSupport.mk (F i)
      (hf_supp i) ((hf_tsupp i).trans (by
        rintro _ ⟨y, hy, rfl⟩
        exact (hball (hball_sub i hy)).2))
  let pts : Fin (k + 1) → M := fun i ↦ (extChartAt I c).symm (center i)
  have hval : ∀ i j, u i (pts j) = if i = j then 1 else 0 := by
    intro i j
    have hcj_tgt : center j ∈ (extChartAt I c).target :=
      (hball (hball_sub j (mem_closedBall_self hρ_pos.le))).1
    dsimp only [pts]
    have hui : u i ((extChartAt I c).symm (center j)) = f i ((extChartAt I c).symm (center j)) := by
      dsimp only [u]
      exact congrFun (SmoothCompactSupport.coe_mk (I := I) (Ω := Ω) (F i) _ _) _
    rw [hui, hf_eq i (center j) hcj_tgt]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      exact (b i).one_of_mem_closedBall (mem_closedBall_self (half_pos hρ_pos).le)
    · simp only [hij, ↓reduceIte]
      have hnot : center j ∉ tsupport (b i) := by
        rw [(b i).tsupport_eq]
        exact Set.disjoint_right.mp (hdisj_ball hij) (mem_closedBall_self hρ_pos.le)
      exact image_eq_zero_of_notMem_tsupport hnot
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum j
    have hpt := congrArg (fun w : SmoothCompactSupport I Ω ↦ w (pts j)) hsum
    have hsum_apply : (∑ i : Fin (k + 1), coeff i • u i) (pts j) =
        ∑ i : Fin (k + 1), coeff i * u i (pts j) := by
      clear hpt
      induction (Finset.univ : Finset (Fin (k + 1))) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothCompactSupport.coe_add, Pi.add_apply,
          SmoothCompactSupport.coe_smul, Pi.smul_apply, smul_eq_mul, ih]
    rw [hsum_apply, SmoothCompactSupport.coe_zero, Pi.zero_apply] at hpt
    simp_rw [hval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at hpt
    exact hpt
  exact ⟨u, pts, hval, hli⟩

/-- For any nonempty open set `Ω ⊆ M` on a smooth boundaryless Riemannian manifold of dimension
`≥ 1`, the `k`-th smooth Courant–Fischer set of `orderEnergyBilinForm I Ω p` is nonempty. -/
theorem courantFischerSet_smoothCompactSupport_nonempty [FiniteDimensional ℝ E] [I.Boundaryless]
    [T2Space M] [IsManifold I ∞ M] (hdim : 1 ≤ Module.finrank ℝ E)
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {Ω : Opens M} (hΩ : (Ω : Set M).Nonempty) (p k : ℕ) :
    ((orderEnergyBilinForm I Ω p).courantFischerSet (massBilinForm I Ω) ⊤ k).Nonempty := by
  obtain ⟨u, _, _, hli⟩ := exists_finrank_eq_smoothCompactSupport (I := I) hdim hΩ k
  refine ⟨_, Submodule.span ℝ (Set.range u),
    ⟨le_top, Module.Finite.span_of_finite ℝ (Set.finite_range u), ?_⟩, rfl⟩
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- For a nonempty open set `Ω ⊆ M` on a manifold of dimension `≥ 1`, the closure of the range
of `SobolevHp0.toLp` in `L²(M)` is infinite-dimensional. -/
theorem not_finiteDimensional_rangeClosure_toLp [FiniteDimensional ℝ E] [I.Boundaryless]
    [T2Space M] [IsManifold I ∞ M] (hdim : 1 ≤ Module.finrank ℝ E)
    [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {Ω : Opens M} (hΩ : (Ω : Set M).Nonempty) (p : ℕ) :
    ¬ FiniteDimensional ℝ
      (LinearMap.range (SobolevHp0.toLp (I := I) (Ω := Ω) (p := p) :
        SobolevHp0 I Ω p →ₗ[ℝ] Lp ℝ 2 (riemannianVolume I M))).topologicalClosure := by
  intro hfin
  set k := Module.finrank ℝ
    (LinearMap.range (SobolevHp0.toLp (I := I) (Ω := Ω) (p := p) :
      SobolevHp0 I Ω p →ₗ[ℝ] Lp ℝ 2 (riemannianVolume I M))).topologicalClosure
  obtain ⟨u, pts, hval, _⟩ := exists_finrank_eq_smoothCompactSupport (I := I) hdim hΩ k
  let f : Fin (k + 1) → (LinearMap.range (SobolevHp0.toLp (I := I) (Ω := Ω) (p := p) :
      SobolevHp0 I Ω p →ₗ[ℝ] Lp ℝ 2 (riemannianVolume I M))).topologicalClosure := fun i ↦
    ⟨SobolevHp0.toLp (SobolevHp0.ofSmoothCompact (u i)),
      Submodule.le_topologicalClosure _ ⟨SobolevHp0.ofSmoothCompact (u i), rfl⟩⟩
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum j
    have hsum_lp : ∑ i : Fin (k + 1), coeff i • SobolevHp0.toLp (p := p)
        (SobolevHp0.ofSmoothCompact (u i)) = 0 := by
      have hsub := congrArg Subtype.val hsum
      clear hsum
      simpa only [f, Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using hsub
    have hcont : Continuous (fun x : M ↦ ∑ i : Fin (k + 1), coeff i * (u i : M → ℝ) x) :=
      continuous_finsetSum _ fun i _ ↦ continuous_const.mul (u i).continuous
    have hae : (fun x : M ↦ ∑ i : Fin (k + 1), coeff i * (u i : M → ℝ) x) =ᵐ[riemannianVolume I M]
        0 := by
      have hsum_coe : (↑(∑ i : Fin (k + 1), coeff i • SobolevHp0.toLp (p := p)
          (SobolevHp0.ofSmoothCompact (u i))) : M → ℝ) =ᵐ[riemannianVolume I M]
          fun x ↦ ∑ i : Fin (k + 1), coeff i * (u i : M → ℝ) x := by
        have hrec : ∀ t : Finset (Fin (k + 1)),
            (↑(∑ i ∈ t, coeff i • SobolevHp0.toLp (p := p)
              (SobolevHp0.ofSmoothCompact (u i))) : M → ℝ) =ᵐ[riemannianVolume I M]
              fun x ↦ ∑ i ∈ t, coeff i * (u i : M → ℝ) x := fun t ↦ by
          induction t using Finset.induction_on with
          | empty =>
            exact (Lp.coeFn_zero ℝ 2 (riemannianVolume I M)).trans
              (Filter.Eventually.of_forall fun _ ↦ rfl)
          | @insert a t ha ih =>
            rw [Finset.sum_insert ha]
            filter_upwards [Lp.coeFn_add (coeff a • SobolevHp0.toLp (p := p)
                (SobolevHp0.ofSmoothCompact (u a)))
                (∑ i ∈ t, coeff i • SobolevHp0.toLp (p := p) (SobolevHp0.ofSmoothCompact (u i))),
              Lp.coeFn_smul (coeff a) (SobolevHp0.toLp (p := p)
                (SobolevHp0.ofSmoothCompact (u a))),
              SobolevHp0.toLp_ofSmoothCompact_ae_eq (p := p) (u a), ih] with x h1 h2 h3 h4
            rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Finset.sum_insert ha]
        exact hrec Finset.univ
      have hz := Lp.coeFn_zero ℝ 2 (riemannianVolume I M)
      rw [← hsum_lp] at hz
      exact hsum_coe.symm.trans hz
    have hzero : (fun x : M ↦ ∑ i : Fin (k + 1), coeff i * (u i : M → ℝ) x) = 0 :=
      (hcont.ae_eq_iff_eq (riemannianVolume I M) continuous_const).mp hae
    have hpt := congrFun hzero (pts j)
    simp only [Pi.zero_apply, hval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at hpt
    exact hpt
  have hle : Fintype.card (Fin (k + 1)) ≤ k := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

end TestFunctionSubspaces

/-! ### Section 3: Discrete Poly-Laplacian Spectrum and Ground-State Positivity -/

section RayleighComplement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma mul_massForm_le_polyDirichletForm_of_hilbertBasis_ortho [LindelofSpace M]
    {Ω : Opens M} {p : ℕ}
    (basis : HilbertBasis ℕ ℝ
      (LinearMap.range (SobolevHp0.toLp (I := I) (Ω := Ω) (p := p) :
        SobolevHp0 I Ω p →ₗ[ℝ] Lp ℝ 2 (riemannianVolume I M))).topologicalClosure)
    (eigvec : ℕ → SobolevHp0 I Ω p) (lam : ℕ → ℝ) (hlam_mono : Monotone lam)
    (hJeq : ∀ n, SobolevHp0.toLp (eigvec n) = (basis n : Lp ℝ 2 (riemannianVolume I M)))
    (heig_lam : ∀ (n : ℕ) (w : SobolevHp0 I Ω p),
      SobolevHp0.polyDirichletForm (eigvec n) w = lam n * SobolevHp0.massForm (eigvec n) w)
    {k : ℕ} {v : SobolevHp0 I Ω p}
    (hv_ortho : ∀ n < k, SobolevHp0.massForm (eigvec n) v = 0) :
    lam k * SobolevHp0.massForm v v ≤ SobolevHp0.polyDirichletForm v v := by
  have hortho : ∀ m n, SobolevHp0.massForm (eigvec m) (eigvec n) = if m = n then 1 else 0 :=
    fun m n ↦ by
      rw [SobolevHp0.massForm_eq_inner_toLp, hJeq m, hJeq n]
      change ⟪basis m, basis n⟫_ℝ = _
      by_cases hmn : m = n
      · subst hmn; simp [basis.orthonormal.1 m]
      · simp [hmn, basis.orthonormal.2 hmn]
  let x : (LinearMap.range (SobolevHp0.toLp (I := I) (Ω := Ω) (p := p) :
      SobolevHp0 I Ω p →ₗ[ℝ] Lp ℝ 2 (riemannianVolume I M))).topologicalClosure :=
    ⟨SobolevHp0.toLp v, Submodule.le_topologicalClosure _ ⟨v, rfl⟩⟩
  let c : ℕ → ℝ := fun n ↦ basis.repr x n
  have hc_eq : ∀ n, c n = SobolevHp0.massForm (eigvec n) v := fun n ↦ by
    rw [SobolevHp0.massForm_eq_inner_toLp, hJeq n]
    change basis.repr x n = ⟪(basis n : Lp ℝ 2 (riemannianVolume I M)), (x : Lp ℝ 2 _)⟫_ℝ
    change basis.repr x n = ⟪basis n, x⟫_ℝ
    exact basis.repr_apply_apply x n
  have hc_lt : ∀ n < k, c n = 0 := fun n hn ↦ (hc_eq n).trans (hv_ortho n hn)
  have hparseval : HasSum (fun n ↦ c n ^ 2) (SobolevHp0.massForm v v) := by
    have hs := basis.hasSum_inner_mul_inner x x
    have hxx : ⟪x, x⟫_ℝ = SobolevHp0.massForm v v := by
      rw [SobolevHp0.massForm_eq_inner_toLp]; rfl
    rw [hxx] at hs
    convert hs using 1
    ext n
    have hcn : c n = ⟪basis n, x⟫_ℝ := basis.repr_apply_apply x n
    rw [hcn, real_inner_comm x (basis n), sq]
  have htail : ∀ N : ℕ, k ≤ N →
      lam k * (∑ n ∈ Finset.range N, c n ^ 2) ≤ SobolevHp0.polyDirichletForm v v :=
    fun N _ ↦ by
      let wN : SobolevHp0 I Ω p := v - ∑ n ∈ Finset.range N, c n • eigvec n
      have hwN_nonneg : 0 ≤ SobolevHp0.polyDirichletForm wN wN :=
        SobolevHp0.polyDirichletForm_self_nonneg wN
      have hP_sum_v : SobolevHp0.polyDirichletForm
          (∑ n ∈ Finset.range N, c n • eigvec n) v =
          ∑ n ∈ Finset.range N, lam n * c n ^ 2 := by
        conv_lhs => rw [map_sum]
        rw [sum_apply]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [map_smul, smul_apply, smul_eq_mul, heig_lam, ← hc_eq]
        ring
      have hP_v_sum : SobolevHp0.polyDirichletForm v
          (∑ n ∈ Finset.range N, c n • eigvec n) =
          ∑ n ∈ Finset.range N, lam n * c n ^ 2 := by
        rw [SobolevHp0.polyDirichletForm_comm, hP_sum_v]
      have hP_sum_sum : SobolevHp0.polyDirichletForm
          (∑ m ∈ Finset.range N, c m • eigvec m)
          (∑ n ∈ Finset.range N, c n • eigvec n) =
          ∑ n ∈ Finset.range N, lam n * c n ^ 2 := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [map_smul, smul_eq_mul, map_sum, sum_apply]
        have hinner : ∑ m ∈ Finset.range N,
            SobolevHp0.polyDirichletForm (c m • eigvec m) (eigvec n) = lam n * c n := by
          trans ∑ m ∈ Finset.range N, if m = n then lam n * c n else 0
          · refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [map_smul, smul_apply, smul_eq_mul, SobolevHp0.polyDirichletForm_comm,
              heig_lam, SobolevHp0.massForm_comm, hortho]
            by_cases hmn : m = n
            · subst hmn; simp [mul_comm]
            · simp [hmn]
          · simp [Finset.mem_range.mp hn]
        rw [hinner]; ring
      have hP_wN : SobolevHp0.polyDirichletForm wN wN =
          SobolevHp0.polyDirichletForm v v - ∑ n ∈ Finset.range N, lam n * c n ^ 2 := by
        simp only [wN, map_sub, sub_apply, hP_sum_v, hP_v_sum, hP_sum_sum]
        ring
      have hsum_le : lam k * (∑ n ∈ Finset.range N, c n ^ 2) ≤
          ∑ n ∈ Finset.range N, lam n * c n ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rcases lt_or_ge n k with hlt | hge
        · simp [hc_lt n hlt]
        · exact mul_le_mul_of_nonneg_right (hlam_mono hge) (sq_nonneg _)
      linarith
  have htend_N : Filter.Tendsto (fun N : ℕ ↦ lam k * ∑ n ∈ Finset.range N, c n ^ 2)
      Filter.atTop (𝓝 (lam k * SobolevHp0.massForm v v)) :=
    (hparseval.tendsto_sum_nat).const_mul (lam k)
  exact le_of_tendsto htend_N
    (Filter.eventually_atTop.mpr ⟨k, fun N hN ↦ htail N hN⟩)

/-- **Rayleigh–Ritz lower bound on the orthogonal complement of the first `k` eigenfunctions**:
given an `L²`-orthonormal eigenbasis `eigvec : ℕ → H^p₀(Ω)` realizing
`polyDirichletEigenvalue I Ω p`, any `v ∈ H^p₀(Ω)` orthogonal in `massForm` to `eigvec j` for all
`j < k` satisfies `λ_k M(v, v) ≤ P_p(v, v)`. -/
theorem polyDirichletEigenvalue_mul_massForm_le_of_ortho [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] {Ω : Opens M} {p : ℕ}
    (basis : HilbertBasis ℕ ℝ
      (LinearMap.range (SobolevHp0.toLp (I := I) (Ω := Ω) (p := p) :
        SobolevHp0 I Ω p →ₗ[ℝ] Lp ℝ 2 (riemannianVolume I M))).topologicalClosure)
    (eigvec : ℕ → SobolevHp0 I Ω p)
    (hbasis : ∀ n, SobolevHp0.toLp (eigvec n) = (basis n : Lp ℝ 2 (riemannianVolume I M)))
    (heig : ∀ (n : ℕ) (w : SobolevHp0 I Ω p),
      SobolevHp0.polyDirichletForm (eigvec n) w =
        polyDirichletEigenvalue I Ω p n * SobolevHp0.massForm (eigvec n) w)
    {k : ℕ} {v : SobolevHp0 I Ω p}
    (hortho : ∀ j < k, SobolevHp0.massForm (eigvec j) v = 0) :
    polyDirichletEigenvalue I Ω p k * SobolevHp0.massForm v v ≤
      SobolevHp0.polyDirichletForm v v := by
  have hortho_eig : ∀ m n, SobolevHp0.massForm (eigvec m) (eigvec n) = if m = n then 1 else 0 :=
    fun m n ↦ by
      rw [SobolevHp0.massForm_eq_inner_toLp, hbasis m, hbasis n]
      change ⟪basis m, basis n⟫_ℝ = _
      by_cases hmn : m = n
      · subst hmn; simp [basis.orthonormal.1 m]
      · simp [hmn, basis.orthonormal.2 hmn]
  have hmono : Monotone (polyDirichletEigenvalue I Ω p) := fun j m hjm ↦ by
    let f : Fin (m + 1) → SobolevHp0 I Ω p := fun i ↦ eigvec i.1
    have hli : LinearIndependent ℝ f := by
      rw [Fintype.linearIndependent_iff]
      intro coeff hsum i
      have hmass := congrArg (fun w ↦ SobolevHp0.massForm (f i) w) hsum
      rw [map_zero, map_sum] at hmass
      have hterm : ∀ r : Fin (m + 1),
          SobolevHp0.massForm (f i) (coeff r • f r) = if i = r then coeff r else 0 := fun r ↦ by
        rw [map_smul, smul_eq_mul, hortho_eig i.1 r.1]
        by_cases hir : i = r
        · subst hir; simp
        · simp [hir, Fin.val_ne_of_ne hir]
      simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hmass
      exact hmass
    refine polyDirichletEigenvalue_mono hjm ⟨_, Submodule.span ℝ (Set.range f),
      ⟨le_top, Module.Finite.span_of_finite ℝ (Set.finite_range f), ?_⟩, rfl⟩
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  exact mul_massForm_le_polyDirichletForm_of_hilbertBasis_ortho basis eigvec
    (polyDirichletEigenvalue I Ω p) hmono hbasis heig hortho

end RayleighComplement

section DiscreteSpectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Discrete variational spectrum of the Dirichlet poly-Laplacian** `(-Δ)^p` (`1 ≤ p`) on a
nonempty open subset `Ω ⊆ M` of a compact smooth boundaryless Riemannian manifold of dimension
`≥ 1`: yields an `ℕ`-indexed orthonormal basis of `L²(M)`-images in `rangeClosure(toLp)` and
eigenfunctions `eigvec : ℕ → H^p₀(Ω)` realizing every Courant–Fischer eigenvalue
`polyDirichletEigenvalue I Ω p k` with Rayleigh–Ritz orthogonal-complement lower bounds and
`0 ≤ λ_0 ≤ λ_1 ≤ ⋯ → +∞`. -/
theorem exists_polyDirichlet_hilbertBasis_nat (hdim : 1 ≤ Module.finrank ℝ E)
    {Ω : Opens M} (hΩ : (Ω : Set M).Nonempty) {p : ℕ} (hp : 1 ≤ p) :
    ∃ (basis : HilbertBasis ℕ ℝ
        (LinearMap.range (SobolevHp0.toLp (I := I) (Ω := Ω) (p := p) :
          SobolevHp0 I Ω p →ₗ[ℝ] Lp ℝ 2 (riemannianVolume I M))).topologicalClosure)
      (eigvec : ℕ → SobolevHp0 I Ω p),
      (∀ k, SobolevHp0.toLp (eigvec k) = (basis k : Lp ℝ 2 (riemannianVolume I M))) ∧
      (∀ j k, SobolevHp0.massForm (eigvec j) (eigvec k) = if j = k then 1 else 0) ∧
      (∀ (k : ℕ) (v : SobolevHp0 I Ω p),
        SobolevHp0.polyDirichletForm (eigvec k) v =
          polyDirichletEigenvalue I Ω p k * SobolevHp0.massForm (eigvec k) v) ∧
      (∀ (k : ℕ) (v : SobolevHp0 I Ω p),
        (∀ j < k, SobolevHp0.massForm (eigvec j) v = 0) →
        polyDirichletEigenvalue I Ω p k * SobolevHp0.massForm v v ≤
          SobolevHp0.polyDirichletForm v v) ∧
      Monotone (polyDirichletEigenvalue I Ω p) ∧
      Filter.Tendsto (polyDirichletEigenvalue I Ω p) Filter.atTop Filter.atTop := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let B := SobolevHp0.polyDirichletForm (I := I) (Ω := Ω) (p := p) +
    SobolevHp0.massForm (I := I) (Ω := Ω) (p := p)
  have hB : IsCoercive B := SobolevHp0.isCoercive_polyDirichletForm_add_massForm
  have hB_symm : ∀ u v : SobolevHp0 I Ω p, B u v = B v u := fun u v ↦ by
    simp only [B, add_apply, SobolevHp0.polyDirichletForm_comm, SobolevHp0.massForm_comm]
  obtain ⟨basis, mu, eigvec, _, hmu_mono, hmu_tend, hJeq, heig⟩ :=
    hB.exists_hilbertBasis_rangeClosure_nat_forall_apply_eq_smul_inner
      (isCompactOperator_sobolevHp0_toLp Ω hp) hB_symm
      (not_finiteDimensional_rangeClosure_toLp hdim hΩ p)
  let lam : ℕ → ℝ := fun k ↦ mu k - 1
  have hlam_mono : Monotone lam := fun j k hjk ↦ sub_le_sub_right (hmu_mono hjk) 1
  have hlam_tend : Filter.Tendsto lam Filter.atTop Filter.atTop :=
    hmu_tend.atTop_add tendsto_const_nhds
  have hortho : ∀ j k, SobolevHp0.massForm (eigvec j) (eigvec k) = if j = k then 1 else 0 :=
    fun j k ↦ by
      rw [SobolevHp0.massForm_eq_inner_toLp, hJeq j, hJeq k]
      change ⟪basis j, basis k⟫_ℝ = _
      by_cases hjk : j = k
      · subst hjk; simp [basis.orthonormal.1 j]
      · simp [hjk, basis.orthonormal.2 hjk]
  have heig_lam : ∀ (k : ℕ) (v : SobolevHp0 I Ω p),
      SobolevHp0.polyDirichletForm (eigvec k) v = lam k * SobolevHp0.massForm (eigvec k) v :=
    fun k v ↦ by
      have h := heig k v
      simp only [B, add_apply, ← SobolevHp0.massForm_eq_inner_toLp] at h
      dsimp only [lam]; linarith
  have hcf_eq : ∀ k : ℕ, polyDirichletEigenvalue I Ω p k = lam k := fun k ↦ by
    rw [polyDirichletEigenvalue_def]
    let e : Fin (k + 1) → SobolevHp0 I Ω p := fun i ↦ eigvec i.1
    let μf : Fin (k + 1) → ℝ := fun i ↦ lam i.1
    have hμf : Monotone μf := fun i j hij ↦ hlam_mono hij
    have he_mem : ∀ i, e i ∈
        (SobolevHp0.polyDirichletForm (I := I) (Ω := Ω) (p := p)).toBilinForm.genEigenspace
          (SobolevHp0.massForm (I := I) (Ω := Ω) (p := p)).toBilinForm ⊤ (μf i) := fun i ↦
      ⟨Submodule.mem_top, fun v _ ↦ heig_lam i.1 v⟩
    have he_ortho : ∀ i j : Fin (k + 1),
        SobolevHp0.massForm (e i) (e j) = if i = j then 1 else 0 := fun i j ↦ by
      rw [hortho i.1 j.1]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Fin.val_ne_of_ne hij]
    have hComp : ∀ v ∈ (⊤ : Submodule ℝ (SobolevHp0 I Ω p)),
        (∀ i : Fin k, SobolevHp0.massForm (e i.castSucc) v = 0) →
        μf (Fin.last k) * SobolevHp0.massForm v v ≤ SobolevHp0.polyDirichletForm v v :=
      fun v _ hv_ortho ↦
        mul_massForm_le_polyDirichletForm_of_hilbertBasis_ortho basis eigvec lam hlam_mono hJeq
          heig_lam fun n hn ↦ hv_ortho ⟨n, hn⟩
    simpa only [μf, Fin.val_last] using
      LinearMap.BilinForm.courantFischer_eq_eigenvalue_of_b_orthonormal
        SobolevHp0.isPosDefOn_massForm hμf he_mem he_ortho hComp
  have heig_cf : ∀ (k : ℕ) (v : SobolevHp0 I Ω p),
      SobolevHp0.polyDirichletForm (eigvec k) v =
        polyDirichletEigenvalue I Ω p k * SobolevHp0.massForm (eigvec k) v := fun k v ↦ by
    rw [hcf_eq k]; exact heig_lam k v
  refine ⟨basis, eigvec, hJeq, hortho, heig_cf, fun k v hv ↦
    polyDirichletEigenvalue_mul_massForm_le_of_ortho basis eigvec hJeq heig_cf hv, ?_, ?_⟩
  · intro j k hjk; rw [hcf_eq j, hcf_eq k]; exact hlam_mono hjk
  · rw [show polyDirichletEigenvalue I Ω p = lam from funext hcf_eq]; exact hlam_tend

/-- **Strict positivity of the ground-state poly-Laplacian eigenvalue**: if `(M, g)` is compact,
connected, smooth, boundaryless, of dimension `≥ 1`, and `Ω ⊆ M` is a nonempty open set with
`(closure (Ω : Set M))ᶜ.Nonempty`, then `0 < polyDirichletEigenvalue I Ω p 0` (`1 ≤ p`). -/
theorem polyDirichletEigenvalue_zero_pos (hdim : 1 ≤ Module.finrank ℝ E) [ConnectedSpace M]
    {Ω : Opens M} (hΩ : (Ω : Set M).Nonempty) (hΩ_compl : (closure (Ω : Set M))ᶜ.Nonempty)
    {p : ℕ} (hp : 1 ≤ p) :
    0 < polyDirichletEigenvalue I Ω p 0 := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨_, eigvec, _, hortho, heig, _, _, _⟩ :=
    exists_polyDirichlet_hilbertBasis_nat (I := I) hdim hΩ hp
  refine lt_of_le_of_ne (polyDirichletEigenvalue_nonneg Ω p 0) (Ne.symm fun h0 ↦ ?_)
  set u₀ := eigvec 0
  have hm1 : SobolevHp0.massForm u₀ u₀ = 1 := by simpa using hortho 0 0
  have hP0 : SobolevHp0.polyDirichletForm u₀ u₀ = 0 := by
    rw [heig 0 u₀, h0, zero_mul]
  have hD0 : SobolevHp0.dirichletForm hp u₀ u₀ = 0 := by
    refine le_antisymm ?_ ?_
    · have hle := SobolevHp0.dirichletForm_le_rpow_of_massForm_eq_one hp hm1
      rw [hP0, Real.zero_rpow (by positivity)] at hle
      exact hle
    · rw [SobolevHp0.dirichletForm_eq_H10 hp, sobolevH10_dirichletForm_eq_H1]
      exact SobolevH1.dirichletForm_self_nonneg _
  let z : SobolevH1 I M := sobolevH10ToH1 Ω (SobolevHp0.toH10 hp u₀)
  have hzD0 : SobolevH1.dirichletForm z z = 0 := by
    rw [← sobolevH10_dirichletForm_eq_H1, ← SobolevHp0.dirichletForm_eq_H10 hp, hD0]
  have hz_toLp : SobolevH1.toLp z = SobolevHp0.toLp u₀ := by
    rw [← sobolevH10_toLp_eq_H1_toLp Ω, ← SobolevHp0.toLp_eq_H10_toLp hp]
  have hVpos : 0 < (riemannianVolume I M).real Set.univ := by
    rw [← riemannianTotalVolume_def]
    exact riemannianTotalVolume_pos
  let c : ℝ := (∫ x, SobolevH1.toLp z x ∂riemannianVolume I M) /
    (riemannianVolume I M).real Set.univ
  let w : SobolevH1 I M := z - c • SobolevH1.ofSmooth 1
  have hwD0 : SobolevH1.dirichletForm w w = 0 := by
    have h1 : SobolevH1.dirichletForm (SobolevH1.ofSmooth (I := I) (M := M) 1) z = 0 := by
      rw [SobolevH1.dirichletForm_comm, SobolevH1.dirichletForm_ofSmooth_one]
    have h1' : SobolevH1.dirichletForm z (SobolevH1.ofSmooth (I := I) (M := M) 1) = 0 :=
      SobolevH1.dirichletForm_ofSmooth_one z
    have h11 : SobolevH1.dirichletForm (SobolevH1.ofSmooth (I := I) (M := M) 1)
        (SobolevH1.ofSmooth (I := I) (M := M) 1) = 0 :=
      SobolevH1.dirichletForm_ofSmooth_one _
    simp only [w, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hzD0, h1, h1', h11]
    ring
  have hw_int : ∫ x, SobolevH1.toLp w x ∂riemannianVolume I M = 0 := by
    have hae : (SobolevH1.toLp w : M → ℝ) =ᵐ[riemannianVolume I M]
        fun x ↦ SobolevH1.toLp z x - c := by
      have h1 := SobolevH1.toLp_ofSmooth_ae_eq (I := I) (M := M) 1
      filter_upwards [Lp.coeFn_sub (SobolevH1.toLp z)
          (c • SobolevH1.toLp (SobolevH1.ofSmooth (I := I) (M := M) 1)),
        Lp.coeFn_smul c (SobolevH1.toLp (SobolevH1.ofSmooth (I := I) (M := M) 1)), h1]
        with x hx1 hx2 hx3
      change (SobolevH1.toLp (z - c • SobolevH1.ofSmooth 1) : M → ℝ) x = _
      rw [map_sub, map_smul, hx1, Pi.sub_apply, hx2, Pi.smul_apply, smul_eq_mul, hx3]
      simp
    rw [integral_congr_ae hae, integral_sub
      ((Lp.memLp (SobolevH1.toLp z)).integrable one_le_two)
      (integrable_const c)]
    simp only [integral_const, smul_eq_mul, c]
    rw [mul_div_cancel₀ _ hVpos.ne', sub_self]
  obtain ⟨C, _, hPW⟩ := SobolevH1.exists_norm_toLp_sq_le (I := I) (M := M)
  have hw_norm := hPW w
  rw [hwD0, hw_int, mul_zero, zero_add] at hw_norm
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hw_norm
  have hw_zero : SobolevH1.toLp w = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hw_norm (sq_nonneg _)))
  have hz_const : (SobolevHp0.toLp u₀ : M → ℝ) =ᵐ[riemannianVolume I M] fun _ ↦ c := by
    have h1 := SobolevH1.toLp_ofSmooth_ae_eq (I := I) (M := M) 1
    have hw_ae : (SobolevH1.toLp w : M → ℝ) =ᵐ[riemannianVolume I M] 0 := by
      rw [hw_zero]; exact Lp.coeFn_zero ℝ 2 (riemannianVolume I M)
    filter_upwards [hw_ae,
      Lp.coeFn_sub (SobolevH1.toLp z)
        (c • SobolevH1.toLp (SobolevH1.ofSmooth (I := I) (M := M) 1)),
      Lp.coeFn_smul c (SobolevH1.toLp (SobolevH1.ofSmooth (I := I) (M := M) 1)), h1]
      with x hx0 hx1 hx2 hx3
    rw [← hz_toLp]
    have hw_eq : (SobolevH1.toLp w : M → ℝ) x =
        (SobolevH1.toLp z : M → ℝ) x -
          c * (SobolevH1.toLp (SobolevH1.ofSmooth (I := I) (M := M) 1) : M → ℝ) x := by
      change (SobolevH1.toLp (z - c • SobolevH1.ofSmooth 1) : M → ℝ) x = _
      rw [map_sub, map_smul, hx1, Pi.sub_apply, hx2, Pi.smul_apply, smul_eq_mul]
    rw [hx0, hx3] at hw_eq
    simp only [Pi.zero_apply, ContMDiffMap.coe_one, Pi.one_apply, mul_one] at hw_eq
    linarith
  have hc0 : c = 0 := by
    let V : Set M := (closure (Ω : Set M))ᶜ
    have hV_open : IsOpen V := isClosed_closure.isOpen_compl
    have hV_sub : V ⊆ (Ω : Set M)ᶜ := compl_subset_compl.mpr subset_closure
    have hV_pos : riemannianVolume I M V ≠ 0 := hV_open.measure_ne_zero _ hΩ_compl
    have hae_V : ∀ᵐ x ∂(riemannianVolume I M).restrict V,
        (SobolevHp0.toLp u₀ : M → ℝ) x = c ∧ (SobolevHp0.toLp u₀ : M → ℝ) x = 0 := by
      refine (hz_const.filter_mono (ae_mono Measure.restrict_le_self)).and ?_
      exact (SobolevHp0.toLp_ae_eq_zero_compl u₀).filter_mono
        (ae_mono (Measure.restrict_mono hV_sub le_rfl))
    have hnon : ∃ x, (SobolevHp0.toLp u₀ : M → ℝ) x = c ∧ (SobolevHp0.toLp u₀ : M → ℝ) x = 0 := by
      by_contra hnone
      push Not at hnone
      have hsub : Set.univ ⊆
          {x | ¬((SobolevHp0.toLp u₀ : M → ℝ) x = c ∧ (SobolevHp0.toLp u₀ : M → ℝ) x = 0)} :=
        fun x _ h ↦ hnone x h.1 h.2
      have h0 : (riemannianVolume I M).restrict V Set.univ = 0 :=
        measure_mono_null hsub (ae_iff.mp hae_V)
      rw [Measure.restrict_apply_univ] at h0
      exact hV_pos h0
    obtain ⟨x, hx1, hx2⟩ := hnon
    linarith
  have hu0_zero : SobolevHp0.toLp u₀ = 0 := by
    apply Lp.ext
    filter_upwards [hz_const, Lp.coeFn_zero ℝ 2 (riemannianVolume I M)] with x hx1 hx2
    rw [hx1, hc0, hx2]; rfl
  rw [SobolevHp0.massForm_eq_inner_toLp, hu0_zero, inner_zero_left] at hm1
  norm_num at hm1

end DiscreteSpectrum

end Manifold

end
