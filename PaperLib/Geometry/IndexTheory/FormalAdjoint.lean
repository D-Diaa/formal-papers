/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.LocalDiffOp

/-!
# Formal Adjoints and Elliptic Laplacians on Framed Bundles

Constructs the global formal adjoint `formalAdjoint D` of any Grothendieck differential operator
`D` between framed smooth vector bundles over a `BallAtlas` with respect to the global `L²` inner
products `realInner` / `complexInner`, computes its local principal symbol
`localPrincipalReal_formalAdjoint`, proves ellipticity of `formalAdjoint D`, and builds the
elliptic symmetric nonnegative Laplacians `laplacianPos D = D^* D` and `laplacianNeg D = D D^*`
with strict positivity and parameter-dependent invertibility of their Fourier principal symbols.

## Main declarations

- `TauCeti.formalAdjoint`, `TauCeti.realInner_apply_eq_formalAdjoint`,
  `TauCeti.complexInner_apply_eq_formalAdjoint`
- `TauCeti.localPrincipalReal_formalAdjoint`, `TauCeti.isElliptic_formalAdjoint`
- `TauCeti.laplacianPos`, `TauCeti.laplacianNeg`, `TauCeti.isElliptic_laplacianPos`,
  `TauCeti.isElliptic_laplacianNeg`
- `TauCeti.complexInner_laplacianPos_left`, `TauCeti.complexInner_laplacianPos_symm`
- `TauCeti.fourierPrincipal_laplacianPos_eq`,
  `TauCeti.re_inner_gramMatrixC_fourierPrincipal_laplacianPos`,
  `TauCeti.re_inner_gramMatrixC_fourierPrincipal_laplacianPos_nonneg`,
  `TauCeti.fourierPrincipal_laplacianPos_add_isInvertible`
-/

public section

noncomputable section

open Bundle Filter Finset MeasureTheory Metric Module Set Topology
open PaperLib.Analysis.Calculus PaperLib.Geometry.IndexTheory
open scoped ContDiff Manifold RealInnerProductSpace Nat

namespace TauCeti

open PaperLib

section FormalAdjointSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {n : ℕ} {A : BallAtlas I M n}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {rV : ℕ}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  {rW : ℕ}

/-- Auxiliary smooth compactly supported factor `A_{j,α}(z)† (M_{W,j}(z) t_j(z))`. -/
private def adjFactor [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (j : Fin A.card) (α : Fin n → ℕ) (t : Cₛ^∞⟮I; G, W⟯) (z : CoordinateSpace n) :
    EuclideanSpace ℝ (Fin rV) :=
  ContinuousLinearMap.adjoint (localMatReal FrmV FrmW D j α z)
    (FrmW.gramMatrix j z (FrmW.localFun t j z))

private theorem contDiff_adjFactor [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (j : Fin A.card) (α : Fin n → ℕ) (t : Cₛ^∞⟮I; G, W⟯) :
    ContDiff ℝ ∞ (adjFactor FrmV FrmW D j α t) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ Metric.ball (0 : CoordinateSpace n) 5
  · have hopen := Metric.isOpen_ball.mem_nhds hz
    have hadj : ContDiffAt ℝ ∞
        (fun w ↦ ContinuousLinearMap.adjoint (localMatReal FrmV FrmW D j α w)) z :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin rV))
        (F := EuclideanSpace ℝ (Fin rW))).toContinuousLinearEquiv.contDiff.contDiffAt.comp z
        (contDiff_localMatReal FrmV FrmW D j α).contDiffAt
    have hM := (FrmW.contDiffOn_gramMatrix j).contDiffAt hopen
    have ht := (FrmW.contDiffOn_localFun t j).contDiffAt hopen
    exact hadj.clm_apply (hM.clm_apply ht)
  · have hz46 : z ∉ Metric.closedBall (0 : CoordinateSpace n) (46 / 10) := fun h ↦
      hz (Metric.closedBall_subset_ball (by norm_num) h)
    refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin rV)))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz46] with w hw
    have h0 : localMatReal FrmV FrmW D j α w = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦
        hw (tsupport_localMatReal_subset FrmV FrmW D j α h)
    simp [adjFactor, h0]

/-- Local expression of the formal adjoint `D^* t` in chart `j`. -/
private def adjLocalFun [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (j : Fin A.card) (t : Cₛ^∞⟮I; G, W⟯) (z : CoordinateSpace n) :
    EuclideanSpace ℝ (Fin rV) :=
  FrmV.gramMatrixInv j z <|
    ∑ k ∈ Finset.range (d + 1), ∑ α ∈ piAntidiag Finset.univ k,
      (-1 : ℝ) ^ k • coordinateDeriv (multiIndexWord α).reverse (adjFactor FrmV FrmW D j α t) z

private theorem contDiffOn_adjLocalFun [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (j : Fin A.card) (t : Cₛ^∞⟮I; G, W⟯) :
    ContDiffOn ℝ ∞ (adjLocalFun FrmV FrmW D j t) (Metric.ball 0 5) := by
  have hsum : ContDiff ℝ ∞ (fun z : CoordinateSpace n ↦
      ∑ k ∈ Finset.range (d + 1), ∑ α ∈ piAntidiag Finset.univ k,
        (-1 : ℝ) ^ k •
          coordinateDeriv (multiIndexWord α).reverse (adjFactor FrmV FrmW D j α t) z) := by
    refine ContDiff.sum fun k _ ↦ ContDiff.sum fun α _ ↦ ?_
    exact (contDiff_const (c := (-1 : ℝ) ^ k)).smul
      ((contDiff_adjFactor FrmV FrmW D j α t).coordinateDeriv _)
  exact (FrmV.contDiffOn_gramMatrixInv j).clm_apply hsum.contDiffOn

/-- Local integration-by-parts pairing for a section supported in `Metric.ball 0 (42 / 10)`. -/
private theorem realInner_diffOp_sectionOfLocal [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (j : Fin A.card) (u : CoordinateSpace n → EuclideanSpace ℝ (Fin rV))
    (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u)
    (hsupp : tsupport u ⊆ Metric.ball 0 (42 / 10)) (t : Cₛ^∞⟮I; G, W⟯) :
    FrmW.realInner
        (D.1 (FrmV.sectionOfLocal j u hu hcs
          (hsupp.trans (Metric.ball_subset_ball (by norm_num)))))
        t =
      ∫ z : CoordinateSpace n,
        inner ℝ (u z) (FrmV.gramMatrix j z (adjLocalFun FrmV FrmW D j t z)) := by
  obtain ⟨hcd, hcs', hsupp', hDs⟩ := diffOp_sectionOfLocal_eq FrmV FrmW D j u hu hcs hsupp
  rw [hDs, FrmW.realInner_sectionOfLocal j _ hcd hcs' hsupp' t]
  have hint_term : ∀ k ∈ Finset.range (d + 1), ∀ α ∈ piAntidiag Finset.univ k,
      Integrable (fun z : CoordinateSpace n ↦
        inner ℝ (coordinateDeriv (multiIndexWord α) u z) (adjFactor FrmV FrmW D j α t z)) := by
    intro k _ α _
    have hcont : Continuous (fun z ↦
        inner ℝ (coordinateDeriv (multiIndexWord α) u z) (adjFactor FrmV FrmW D j α t z)) :=
      (hu.coordinateDeriv _).continuous.inner (contDiff_adjFactor FrmV FrmW D j α t).continuous
    have hcs_w : HasCompactSupport (coordinateDeriv (multiIndexWord α) u) :=
      hasCompactSupport_coordinateDeriv (multiIndexWord α) hcs
    exact hcont.integrable_of_hasCompactSupport (hcs_w.of_isClosed_subset isClosed_closure <|
      closure_minimal (fun z hz ↦ by
        rw [Function.mem_support] at hz
        exact subset_tsupport _ fun h0 ↦ hz (by simp [h0])) isClosed_closure)
  have hint_rhs : ∀ k ∈ Finset.range (d + 1), ∀ α ∈ piAntidiag Finset.univ k,
      Integrable (fun z : CoordinateSpace n ↦
        (-1 : ℝ) ^ k * inner ℝ (u z)
          (coordinateDeriv (multiIndexWord α).reverse (adjFactor FrmV FrmW D j α t) z)) := by
    intro k _ α _
    have hcont : Continuous (fun z ↦ (-1 : ℝ) ^ k *
        inner ℝ (u z)
          (coordinateDeriv (multiIndexWord α).reverse (adjFactor FrmV FrmW D j α t) z)) :=
      continuous_const.mul (hu.continuous.inner
        ((contDiff_adjFactor FrmV FrmW D j α t).coordinateDeriv _).continuous)
    exact hcont.integrable_of_hasCompactSupport (hcs.of_isClosed_subset isClosed_closure <|
      closure_minimal (fun z hz ↦ by
        rw [Function.mem_support] at hz
        exact subset_tsupport _ fun h0 ↦ hz (by simp [h0])) isClosed_closure)
  have hlhs : (fun z : CoordinateSpace n ↦
        inner ℝ (localDiffApplyReal FrmV FrmW D j u z)
          (FrmW.gramMatrix j z (FrmW.localFun t j z))) =
      fun z ↦ ∑ k ∈ Finset.range (d + 1), ∑ α ∈ piAntidiag Finset.univ k,
        inner ℝ (coordinateDeriv (multiIndexWord α) u z) (adjFactor FrmV FrmW D j α t z) := by
    funext z
    simp only [localDiffApplyReal_eq, sum_inner, adjFactor, ContinuousLinearMap.adjoint_inner_right]
  rw [hlhs, integral_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun α hα ↦ hint_term k hk α hα]
  have hstep : ∀ k ∈ Finset.range (d + 1),
      (∫ z, ∑ α ∈ piAntidiag Finset.univ k,
        inner ℝ (coordinateDeriv (multiIndexWord α) u z) (adjFactor FrmV FrmW D j α t z)) =
      ∑ α ∈ piAntidiag Finset.univ k,
        ∫ z, (-1 : ℝ) ^ k * inner ℝ (u z)
          (coordinateDeriv (multiIndexWord α).reverse (adjFactor FrmV FrmW D j α t) z) := by
    intro k hk
    rw [integral_finsetSum _ fun α hα ↦ hint_term k hk α hα]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [mem_piAntidiag] at hα
    rw [integral_inner_coordinateDeriv_left (multiIndexWord α) hu hcs
      (contDiff_adjFactor FrmV FrmW D j α t), length_multiIndexWord, hα.1, integral_const_mul]
  rw [Finset.sum_congr rfl hstep]
  have hback : ∀ k ∈ Finset.range (d + 1),
      (∑ α ∈ piAntidiag Finset.univ k, ∫ z, (-1 : ℝ) ^ k * inner ℝ (u z)
          (coordinateDeriv (multiIndexWord α).reverse (adjFactor FrmV FrmW D j α t) z)) =
      ∫ z, ∑ α ∈ piAntidiag Finset.univ k, (-1 : ℝ) ^ k * inner ℝ (u z)
        (coordinateDeriv (multiIndexWord α).reverse (adjFactor FrmV FrmW D j α t) z) :=
    fun k hk ↦ (integral_finsetSum _ fun α hα ↦ hint_rhs k hk α hα).symm
  rw [Finset.sum_congr rfl hback,
    ← integral_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun α hα ↦ hint_rhs k hk α hα]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ Metric.ball (0 : CoordinateSpace n) 5
  · dsimp only [adjLocalFun]
    rw [← ContinuousLinearMap.comp_apply, FrmV.gramMatrix_comp_inv j hz,
      ContinuousLinearMap.id_apply]
    simp [inner_sum, real_inner_smul_right]
  · have hu0 : u z = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦
        hz (Metric.ball_subset_ball (by norm_num) (hsupp h))
    simp [hu0]

/-- Helper proving smoothness, compact support, and ball-5 support of `θ_j^2 • g` for any `g`
smooth on `Metric.ball 0 5`. -/
private theorem contDiff_thetaLoc_sq_smul {r : ℕ} (A : BallAtlas I M n) (j : Fin A.card)
    {g : CoordinateSpace n → EuclideanSpace ℝ (Fin r)} (hg : ContDiffOn ℝ ∞ g (Metric.ball 0 5)) :
    ContDiff ℝ ∞ (fun z ↦ (A.thetaLoc j z) ^ 2 • g z) ∧
      HasCompactSupport (fun z ↦ (A.thetaLoc j z) ^ 2 • g z) ∧
      tsupport (fun z ↦ (A.thetaLoc j z) ^ 2 • g z) ⊆ Metric.closedBall 0 2 := by
  have hts : tsupport (fun z ↦ (A.thetaLoc j z) ^ 2 • g z) ⊆ Metric.closedBall 0 2 :=
    closure_minimal (fun z hz ↦ by
      rw [Function.mem_support] at hz
      have hne : A.thetaLoc j z ≠ 0 := fun h0 ↦ hz (by simp [h0])
      exact A.tsupport_thetaLoc_subset j (subset_tsupport _ hne)) Metric.isClosed_closedBall
  refine ⟨?_, (isCompact_closedBall (0 : CoordinateSpace n) 2).of_isClosed_subset
    isClosed_closure hts, hts⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ Metric.ball (0 : CoordinateSpace n) 5
  · exact ((A.contDiff_thetaLoc j).pow 2).contDiffAt.smul
      (hg.contDiffAt (Metric.isOpen_ball.mem_nhds hz))
  · have hz2 : z ∉ Metric.closedBall (0 : CoordinateSpace n) 2 := fun h ↦
      hz (Metric.closedBall_subset_ball (by norm_num) h)
    refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin r)))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz2] with w hw
    have h0 : A.thetaLoc j w = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hw (A.tsupport_thetaLoc_subset j h)
    simp [h0]

/-- Underlying function of the global formal adjoint `D^* t`. -/
private def formalAdjointFun [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (t : Cₛ^∞⟮I; G, W⟯) : Cₛ^∞⟮I; F, V⟯ :=
  ∑ j : Fin A.card,
    let h := contDiff_thetaLoc_sq_smul A j (contDiffOn_adjLocalFun FrmV FrmW D j t)
    FrmV.sectionOfLocal j (fun z ↦ (A.thetaLoc j z) ^ 2 • adjLocalFun FrmV FrmW D j t z)
      h.1 h.2.1 (h.2.2.trans (Metric.closedBall_subset_ball (by norm_num)))

private theorem realInner_apply_eq_formalAdjointFun [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (s : Cₛ^∞⟮I; F, V⟯) (t : Cₛ^∞⟮I; G, W⟯) :
    FrmW.realInner (D.1 s) t = FrmV.realInner s (formalAdjointFun FrmV FrmW D t) := by
  have hpart : s = ∑ j : Fin A.card, (A.theta j) ^ 2 • s := by
    ext x
    rw [contMDiffSection_sum_apply]
    simp only [ContMDiffSection.smul_apply, ContMDiffMap.coe_pow, Pi.pow_apply,
      ← Finset.sum_smul, A.sum_theta_sq x, one_smul]
  have hterm_eq : ∀ j : Fin A.card,
      (A.theta j) ^ 2 • s =
        let h := contDiff_thetaLoc_sq_smul A j (FrmV.contDiffOn_localFun s j)
        FrmV.sectionOfLocal j (fun z ↦ (A.thetaLoc j z) ^ 2 • FrmV.localFun s j z)
          h.1 h.2.1 (h.2.2.trans (Metric.closedBall_subset_ball (by norm_num))) := by
    intro j
    ext x
    by_cases hx : x ∈ (A.chart j).source
    · let _ := FrmV.isLinear j
      have hbase := FrmV.source_subset_baseSet j hx
      rw [FrmV.sectionOfLocal_apply_of_mem j _ _ _ _ hx, ContMDiffSection.smul_apply,
        ContMDiffMap.coe_pow, Pi.pow_apply, A.thetaLoc_comp_chart j hx,
        FrmV.localFun_comp_chart s j hx, map_smul]
      have htr := ((FrmV.triv j).linearEquivAt ℝ x hbase).symm.map_smul ((A.theta j x) ^ 2)
        (FrmV.fiberEquiv.symm (FrmV.fiberEquiv ((FrmV.triv j ⟨x, s x⟩).2)))
      rw [FrmV.fiberEquiv.symm_apply_apply] at htr ⊢
      have hback := ((FrmV.triv j).linearEquivAt ℝ x hbase).symm_apply_apply (s x)
      simpa only [Trivialization.linearEquivAt_apply, Trivialization.linearEquivAt_symm_apply]
        using (htr.trans (congrArg (((A.theta j x) ^ 2) • ·) hback)).symm
    · rw [FrmV.sectionOfLocal_apply_of_notMem j _ _ _ _ hx, ContMDiffSection.smul_apply,
        ContMDiffMap.coe_pow, Pi.pow_apply]
      have h0 : A.theta j x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hx (A.tsupport_theta_subset_source j h)
      simp [h0]
  have hreal_sum_left : ∀ {ι : Type} (u : Finset ι)
      (f : ι → Cₛ^∞⟮I; G, W⟯) (w : Cₛ^∞⟮I; G, W⟯),
      FrmW.realInner (∑ j ∈ u, f j) w = ∑ j ∈ u, FrmW.realInner (f j) w := fun u f w ↦ by
    classical
    induction u using Finset.induction_on with
    | empty => simp [FrmW.realInner_zero_left]
    | insert j u hj ih => simp [Finset.sum_insert hj, FrmW.realInner_add_left, ih]
  have hreal_sum_right : ∀ {ι : Type} (u : Finset ι)
      (w : Cₛ^∞⟮I; F, V⟯) (f : ι → Cₛ^∞⟮I; F, V⟯),
      FrmV.realInner w (∑ j ∈ u, f j) = ∑ j ∈ u, FrmV.realInner w (f j) := fun u w f ↦ by
    classical
    induction u using Finset.induction_on with
    | empty => simp [FrmV.realInner_zero_right]
    | insert j u hj ih => simp [Finset.sum_insert hj, FrmV.realInner_add_right, ih]
  conv_lhs => rw [hpart]
  rw [map_sum, hreal_sum_left, formalAdjointFun, hreal_sum_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hterm_eq j]
  have hsupp42 : tsupport (fun z ↦ (A.thetaLoc j z) ^ 2 • FrmV.localFun s j z) ⊆
      Metric.ball 0 (42 / 10) :=
    (contDiff_thetaLoc_sq_smul A j (FrmV.contDiffOn_localFun s j)).2.2.trans
      (Metric.closedBall_subset_ball (by norm_num))
  rw [realInner_diffOp_sectionOfLocal FrmV FrmW D j _ _ _ hsupp42 t, FrmV.realInner_comm,
    FrmV.realInner_sectionOfLocal j _ _ _ _ s]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [real_inner_smul_left, real_inner_smul_left, ← ContinuousLinearMap.adjoint_inner_left,
    FrmV.gramMatrix_adjoint, real_inner_comm]

/-- Adjointness of scalar multiplication `g • ·` with respect to `realInner`. -/
private theorem realInner_smul_fun_left (Frm : BundleFraming A F V rV)
    (g : C^∞⟮I, M; ℝ⟯) (s t : Cₛ^∞⟮I; F, V⟯) :
    Frm.realInner (g • s) t = Frm.realInner s (g • t) := by
  rw [Frm.realInner_eq, Frm.realInner_eq]
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Metric.ball (0 : CoordinateSpace n) 5
  · simp only [Frm.weightedLocal_eq, Frm.localFun_smul_fun g _ i hy,
      real_inner_smul_left, real_inner_smul_right]
    ring
  · have h0 : A.thetaLoc i y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦
        hy (Metric.closedBall_subset_ball (by norm_num) (A.tsupport_thetaLoc_subset i h))
    simp [Frm.weightedLocal_eq, h0]

private theorem mem_differentialOperators_of_realAdjoint
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) :
    ∀ {m : ℕ} {L : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯}
      {L' : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯},
      (∀ s t, FrmW.realInner (L s) t = FrmV.realInner s (L' t)) →
      L ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ m →
      L' ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; G, W⟯ Cₛ^∞⟮I; F, V⟯ m
  | 0, L, L', hadj, hL => by
    rw [mem_differentialOperators_zero_iff_smulCommutator] at hL ⊢
    intro g
    ext t
    have h0 : FrmV.realInner (smulCommutator ℝ g L' t) (smulCommutator ℝ g L' t) = 0 := by
      have hcomm : ∀ s, FrmW.realInner (smulCommutator ℝ g L s) t =
          -FrmV.realInner s (smulCommutator ℝ g L' t) := fun s ↦ by
        rw [smulCommutator_apply_apply, smulCommutator_apply_apply, sub_eq_add_neg,
          sub_eq_add_neg, ← neg_one_smul ℝ (g • L s), ← neg_one_smul ℝ (g • L' t),
          FrmW.realInner_add_left, FrmW.realInner_smul_left, hadj,
          realInner_smul_fun_left FrmW, hadj, FrmV.realInner_add_right,
          FrmV.realInner_smul_right, realInner_smul_fun_left FrmV]
        ring
      have h := hcomm (smulCommutator ℝ g L' t)
      rw [hL g, LinearMap.zero_apply, FrmW.realInner_zero_left] at h
      linarith
    exact congrArg (fun u : Cₛ^∞⟮I; F, V⟯ ↦ u _) ((FrmV.realInner_self_eq_zero_iff _).1 h0)
  | m + 1, L, L', hadj, hL => by
    rw [mem_differentialOperators_succ_iff] at hL ⊢
    intro g
    have hadj_g : ∀ s t,
        FrmW.realInner (smulCommutator ℝ g L s) t =
          FrmV.realInner s ((-smulCommutator ℝ g L') t) := fun s t ↦ by
      rw [smulCommutator_apply_apply, LinearMap.neg_apply, smulCommutator_apply_apply,
        sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ (g • L s),
        ← neg_one_smul ℝ (L' (g • t) + -(g • L' t)), ← neg_one_smul ℝ (g • L' t),
        FrmW.realInner_add_left, FrmW.realInner_smul_left, hadj,
        realInner_smul_fun_left FrmW, hadj, FrmV.realInner_smul_right,
        FrmV.realInner_add_right, FrmV.realInner_smul_right, realInner_smul_fun_left FrmV]
      ring
    have hneg := mem_differentialOperators_of_realAdjoint FrmV FrmW hadj_g (hL g)
    simpa using neg_mem hneg

/-- The global formal adjoint `D^* ∈ differentialOperators ... d` of `D` with respect to
`FrmV.realInner` and `FrmW.realInner`. -/
def formalAdjoint [FiniteDimensional ℝ E] [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; G, W⟯ Cₛ^∞⟮I; F, V⟯ d :=
  let L' : Cₛ^∞⟮I; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ :=
    { toFun := formalAdjointFun FrmV FrmW D
      map_add' := fun t₁ t₂ ↦ by
        set diff := formalAdjointFun FrmV FrmW D (t₁ + t₂) -
          (formalAdjointFun FrmV FrmW D t₁ + formalAdjointFun FrmV FrmW D t₂)
        have h0 : FrmV.realInner diff diff = 0 := by
          have h1 : ∀ s, FrmV.realInner s diff = 0 := fun s ↦ by
            dsimp only [diff]
            rw [sub_eq_add_neg, ← neg_one_smul ℝ (formalAdjointFun FrmV FrmW D t₁ + _),
              FrmV.realInner_add_right, FrmV.realInner_smul_right, FrmV.realInner_add_right,
              ← realInner_apply_eq_formalAdjointFun, ← realInner_apply_eq_formalAdjointFun,
              ← realInner_apply_eq_formalAdjointFun, FrmW.realInner_add_right]
            ring
          exact h1 diff
        exact sub_eq_zero.1 ((FrmV.realInner_self_eq_zero_iff diff).1 h0)
      map_smul' := fun c t ↦ by
        set diff := formalAdjointFun FrmV FrmW D (c • t) - c • formalAdjointFun FrmV FrmW D t
        have h0 : FrmV.realInner diff diff = 0 := by
          have h1 : ∀ s, FrmV.realInner s diff = 0 := fun s ↦ by
            dsimp only [diff]
            rw [sub_eq_add_neg, ← neg_one_smul ℝ (c • formalAdjointFun FrmV FrmW D t),
              FrmV.realInner_add_right, FrmV.realInner_smul_right, FrmV.realInner_smul_right,
              ← realInner_apply_eq_formalAdjointFun, ← realInner_apply_eq_formalAdjointFun,
              FrmW.realInner_smul_right]
            ring
          exact h1 diff
        exact sub_eq_zero.1 ((FrmV.realInner_self_eq_zero_iff diff).1 h0) }
  ⟨L', mem_differentialOperators_of_realAdjoint FrmV FrmW
    (realInner_apply_eq_formalAdjointFun FrmV FrmW D) D.2⟩

/-- Global real `L²` adjointness identity `⟪D s, t⟫ = ⟪s, D^* t⟫` for `formalAdjoint`. -/
theorem realInner_apply_eq_formalAdjoint [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (s : Cₛ^∞⟮I; F, V⟯) (t : Cₛ^∞⟮I; G, W⟯) :
    FrmW.realInner (D.1 s) t = FrmV.realInner s ((formalAdjoint FrmV FrmW D).1 t) :=
  realInner_apply_eq_formalAdjointFun FrmV FrmW D s t

/-- Global complex `L²` adjointness identity `⟪D_ℂ s, t⟫ = ⟪s, D^*_ℂ t⟫` for `formalAdjoint`. -/
theorem complexInner_apply_eq_formalAdjoint [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (s : ComplexSection I F V) (t : ComplexSection I G W) :
    FrmW.complexInner (complexifyLinearMap D.1 s) t =
      FrmV.complexInner s (complexifyLinearMap (formalAdjoint FrmV FrmW D).1 t) := by
  rw [FrmW.complexInner_eq_mk_realInner, FrmV.complexInner_eq_mk_realInner]
  simp only [complexifyLinearMap_re, complexifyLinearMap_im,
    realInner_apply_eq_formalAdjoint FrmV FrmW D]

private theorem realInner_smulCommutator_pow_adjoint [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (g : C^∞⟮I, M; ℝ⟯) :
    ∀ (k : ℕ) (s : Cₛ^∞⟮I; F, V⟯) (t : Cₛ^∞⟮I; G, W⟯),
      FrmW.realInner (((smulCommutator ℝ g) ^ k) D.1 s) t =
        (-1 : ℝ) ^ k * FrmV.realInner s
          (((smulCommutator ℝ g) ^ k) (formalAdjoint FrmV FrmW D).1 t)
  | 0, s, t => by simpa using realInner_apply_eq_formalAdjoint FrmV FrmW D s t
  | k + 1, s, t => by
    rw [pow_succ' (smulCommutator ℝ g) k, mul_apply_eq_comp,
      pow_succ' (smulCommutator ℝ g) k, mul_apply_eq_comp,
      smulCommutator_apply_apply, smulCommutator_apply_apply,
      sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ (g • _), ← neg_one_smul ℝ (g • _),
      FrmW.realInner_add_left, FrmW.realInner_smul_left,
      realInner_smulCommutator_pow_adjoint FrmV FrmW D g k,
      realInner_smul_fun_left FrmW,
      realInner_smulCommutator_pow_adjoint FrmV FrmW D g k,
      FrmV.realInner_add_right, FrmV.realInner_smul_right, realInner_smul_fun_left FrmV,
      pow_succ (-1 : ℝ) k]
    ring

/-- Helper: continuity and integrability of `ρ^2 * g` when `tsupport ρ ⊆ ball 0 (42/10)` and
`g` is continuous on `ball 0 (42/10)`. -/
private theorem continuous_integrable_bump_sq_mul {y : CoordinateSpace n} (ρ : ContDiffBump y)
    (hρ_sub : tsupport ρ ⊆ Metric.ball 0 (42 / 10))
    {g : CoordinateSpace n → ℝ} (hg : ContinuousOn g (Metric.ball 0 (42 / 10))) :
    Continuous (fun z ↦ (ρ z) ^ 2 * g z) ∧ Integrable (fun z ↦ (ρ z) ^ 2 * g z) := by
  have hc : Continuous (fun z ↦ (ρ z) ^ 2 * g z) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ Metric.ball (0 : CoordinateSpace n) (42 / 10)
    · exact (ρ.continuous.pow 2).continuousAt.mul
        (hg.continuousAt (Metric.isOpen_ball.mem_nhds hz))
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
        (fun h ↦ hz (hρ_sub h))] with z' hz'
      simp [image_eq_zero_of_notMem_tsupport hz']
  exact ⟨hc, hc.integrable_of_hasCompactSupport (ρ.hasCompactSupport.of_isClosed_subset
    isClosed_closure <| closure_minimal (fun z hz ↦ by
      rw [Function.mem_support] at hz
      exact subset_tsupport ρ fun h0 ↦ hz (by simp [h0])) isClosed_closure)⟩

/-- Exact local principal symbol of `formalAdjoint D` on `Metric.ball 0 (42 / 10)`. -/
theorem localPrincipalReal_formalAdjoint [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (j : Fin A.card) {y : CoordinateSpace n} (hy : y ∈ Metric.ball 0 (42 / 10))
    (ξ : CoordinateSpace n) :
    localPrincipalReal FrmW FrmV (formalAdjoint FrmV FrmW D) j y ξ =
      (-1 : ℝ) ^ d • ((FrmV.gramMatrixInv j y).comp
        ((ContinuousLinearMap.adjoint (localPrincipalReal FrmV FrmW D j y ξ)).comp
          (FrmW.gramMatrix j y))) := by
  have hy5 : y ∈ Metric.ball (0 : CoordinateSpace n) 5 := Metric.ball_subset_ball (by norm_num) hy
  have hinner : ∀ (v : EuclideanSpace ℝ (Fin rV)) (w : EuclideanSpace ℝ (Fin rW)),
      inner ℝ (localPrincipalReal FrmV FrmW D j y ξ v) (FrmW.gramMatrix j y w) =
        (-1 : ℝ) ^ d * inner ℝ v
          (FrmV.gramMatrix j y
            (localPrincipalReal FrmW FrmV (formalAdjoint FrmV FrmW D) j y ξ w)) := by
    intro v w
    set gA : CoordinateSpace n → ℝ := fun z ↦
      inner ℝ (localPrincipalReal FrmV FrmW D j z ξ v) (FrmW.gramMatrix j z w)
    set gB : CoordinateSpace n → ℝ := fun z ↦
      inner ℝ v (FrmV.gramMatrix j z
        (localPrincipalReal FrmW FrmV (formalAdjoint FrmV FrmW D) j z ξ w))
    set h : CoordinateSpace n → ℝ := fun z ↦ gA z - (-1 : ℝ) ^ d * gB z
    suffices hh0 : h y = 0 from sub_eq_zero.1 hh0
    have hgA_cont : ContinuousOn gA (Metric.ball 0 (42 / 10)) := fun z hz ↦
      (((contDiff_localPrincipalReal FrmV FrmW D j).comp
        (contDiff_id.prodMk contDiff_const)).continuous.continuousAt.clm_apply continuousAt_const
        |>.inner (((FrmW.contDiffOn_gramMatrix j).contDiffAt
          (Metric.isOpen_ball.mem_nhds
            (Metric.ball_subset_ball (by norm_num) hz))).continuousAt.clm_apply
            continuousAt_const)).continuousWithinAt
    have hgB_cont : ContinuousOn gB (Metric.ball 0 (42 / 10)) := fun z hz ↦
      (continuousAt_const.inner
        (((FrmV.contDiffOn_gramMatrix j).contDiffAt
          (Metric.isOpen_ball.mem_nhds
            (Metric.ball_subset_ball (by norm_num) hz))).continuousAt.clm_apply
            (((contDiff_localPrincipalReal FrmW FrmV (formalAdjoint FrmV FrmW D) j).comp
              (contDiff_id.prodMk contDiff_const)).continuous.continuousAt.clm_apply
                continuousAt_const))).continuousWithinAt
    have hcont : ContinuousAt h y :=
      (hgA_cont.continuousAt (Metric.isOpen_ball.mem_nhds hy)).sub
        (continuousAt_const.mul (hgB_cont.continuousAt (Metric.isOpen_ball.mem_nhds hy)))
    by_contra hne
    have hopen_ball : ∀ᶠ z in 𝓝 y, z ∈ Metric.ball (0 : CoordinateSpace n) (42 / 10) :=
      Metric.isOpen_ball.mem_nhds hy
    have hsign_nhds : ∀ᶠ z in 𝓝 y, 0 < h y * h z :=
      (continuousAt_const.mul hcont).eventually (isOpen_Ioi.mem_nhds (mul_self_pos.2 hne))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hopen_ball.and hsign_nhds)
    let ρ : ContDiffBump y := ⟨ε / 3, ε / 2, by positivity, by linarith⟩
    have hρ_sub : tsupport ρ ⊆ Metric.ball 0 (42 / 10) := by
      rw [ρ.tsupport_eq]
      intro z hz
      exact (hball (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε) hz)).1
    have hρ_sub5 : tsupport ρ ⊆ Metric.ball 0 5 :=
      hρ_sub.trans (Metric.ball_subset_ball (by norm_num))
    let s := FrmV.sectionOfLocal j (fun z ↦ ρ z • v) (ρ.contDiff.smul contDiff_const)
      ρ.hasCompactSupport.smul_right
      ((tsupport_smul_subset_left (f := ρ) (g := fun _ ↦ v)).trans hρ_sub5)
    let t := FrmW.sectionOfLocal j (fun z ↦ ρ z • w) (ρ.contDiff.smul contDiff_const)
      ρ.hasCompactSupport.smul_right
      ((tsupport_smul_subset_left (f := ρ) (g := fun _ ↦ w)).trans hρ_sub5)
    have hid := realInner_smulCommutator_pow_adjoint FrmV FrmW D (coordPhase A j y ξ) d s t
    rw [FrmW.realInner_comm, FrmW.realInner_sectionOfLocal, FrmV.realInner_sectionOfLocal] at hid
    have hlhs_eq : ∀ z, inner ℝ (ρ z • w)
        (FrmW.gramMatrix j z
          (FrmW.localFun (((smulCommutator ℝ (coordPhase A j y ξ)) ^ d) D.1 s) j z)) =
        (d ! : ℝ) * ((ρ z) ^ 2 * gA z) := fun z ↦ by
      by_cases hz : z ∈ Metric.ball (0 : CoordinateSpace n) (42 / 10)
      · rw [localFun_smulCommutator_pow_coordPhase FrmV FrmW D j y ξ s hz,
          FrmV.localFun_sectionOfLocal_self, map_smul, map_smul, map_smul,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right, FrmW.gramMatrix_adjoint]
        dsimp only [gA]
        ring
      · have h0 : ρ z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hρ_sub h)
        simp [h0]
    have hrhs_eq : ∀ z, inner ℝ (ρ z • v)
        (FrmV.gramMatrix j z
          (FrmV.localFun (((smulCommutator ℝ (coordPhase A j y ξ)) ^ d)
            (formalAdjoint FrmV FrmW D).1 t) j z)) =
        (d ! : ℝ) * ((ρ z) ^ 2 * gB z) := fun z ↦ by
      by_cases hz : z ∈ Metric.ball (0 : CoordinateSpace n) (42 / 10)
      · rw [localFun_smulCommutator_pow_coordPhase FrmW FrmV (formalAdjoint FrmV FrmW D) j y ξ t hz,
          FrmW.localFun_sectionOfLocal_self, map_smul, map_smul, map_smul,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
        dsimp only [gB]
        ring
      · have h0 : ρ z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hρ_sub h)
        simp [h0]
    simp_rw [hlhs_eq, hrhs_eq, integral_const_mul] at hid
    have hfac : (d ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)
    have hEqInt : ∫ z, (ρ z) ^ 2 * gA z = (-1 : ℝ) ^ d * ∫ z, (ρ z) ^ 2 * gB z := by
      have hid' : (d ! : ℝ) * ∫ z, (ρ z) ^ 2 * gA z =
          (d ! : ℝ) * ((-1 : ℝ) ^ d * ∫ z, (ρ z) ^ 2 * gB z) := by linarith
      exact mul_left_cancel₀ hfac hid'
    obtain ⟨hcontA, hintA⟩ := continuous_integrable_bump_sq_mul ρ hρ_sub hgA_cont
    obtain ⟨hcontB, hintB⟩ := continuous_integrable_bump_sq_mul ρ hρ_sub hgB_cont
    have hfn : (fun z ↦ (ρ z) ^ 2 * (h y * h z)) =
        fun z ↦ h y * ((ρ z) ^ 2 * gA z - (-1 : ℝ) ^ d * ((ρ z) ^ 2 * gB z)) := by
      funext z; dsimp only [h]; ring
    have hint0 : ∫ z, (ρ z) ^ 2 * (h y * h z) = 0 := by
      rw [hfn, integral_const_mul, integral_sub hintA (hintB.const_mul _), integral_const_mul,
        hEqInt, sub_self, mul_zero]
    have hnn : ∀ z, 0 ≤ (ρ z) ^ 2 * (h y * h z) := fun z ↦ by
      by_cases hz : z ∈ Metric.ball y ε
      · exact mul_nonneg (sq_nonneg _) (hball hz).2.le
      · have h0 : ρ z = 0 := ρ.zero_of_le_dist (by
          rw [Metric.mem_ball, not_lt] at hz
          change ε / 2 ≤ dist z y
          linarith)
        simp [h0]
    have hcont_pos : Continuous (fun z ↦ (ρ z) ^ 2 * (h y * h z)) := by
      rw [hfn]
      exact continuous_const.mul (hcontA.sub (continuous_const.mul hcontB))
    have hEq0 := (integral_eq_zero_iff_of_nonneg hnn
      (((hintA.sub (hintB.const_mul _)).const_mul (h y)).congr
        (Eventually.of_forall fun z ↦ (congrFun hfn z).symm))).1 hint0
    have hy0 := congrFun ((hcont_pos.ae_eq_iff_eq volume continuous_const).1 hEq0) y
    have hρy : ρ y = 1 := ρ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    simp only [hρy, one_pow, one_mul] at hy0
    exact (mul_self_pos.2 hne).ne' hy0
  ext1 w
  have hM : FrmV.gramMatrix j y
      (localPrincipalReal FrmW FrmV (formalAdjoint FrmV FrmW D) j y ξ w) =
      (-1 : ℝ) ^ d • (ContinuousLinearMap.adjoint (localPrincipalReal FrmV FrmW D j y ξ)
        (FrmW.gramMatrix j y w)) := by
    refine ext_inner_left ℝ fun v ↦ ?_
    rw [real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right, hinner v w]
    have hsq : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by
      rw [← mul_pow]; simp
    calc inner ℝ v _ = 1 * inner ℝ v _ := (one_mul _).symm
      _ = (-1 : ℝ) ^ d * ((-1 : ℝ) ^ d * inner ℝ v _) := by rw [← mul_assoc, hsq]
  have hinv := congrArg (FrmV.gramMatrixInv j y) hM
  rw [← ContinuousLinearMap.comp_apply, FrmV.gramMatrixInv_comp_self j hy5,
    ContinuousLinearMap.id_apply, map_smul] at hinv
  exact hinv

/-- The formal adjoint of an elliptic differential operator is elliptic. -/
theorem isElliptic_formalAdjoint [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    IsEllipticDifferentialOperator (formalAdjoint FrmV FrmW D) := by
  rw [isEllipticDifferentialOperator_iff]
  intro x hx ξ hξ
  obtain ⟨j, hxj, hy1⟩ := A.cover_ball_one x
  set y := A.chart j x
  have hy42 : y ∈ Metric.ball (0 : CoordinateSpace n) (42 / 10) :=
    Metric.ball_subset_ball (by norm_num) hy1
  have hy5 : y ∈ Metric.ball (0 : CoordinateSpace n) 5 := Metric.ball_subset_ball (by norm_num) hy1
  have hmd1 : MDifferentiableAt 𝓘(ℝ, CoordinateSpace n) I (A.chart j).symm y :=
    ((A.contMDiffOn_symm j).contMDiffAt (Metric.isOpen_ball.mem_nhds hy5)).mdifferentiableAt
      (by simp)
  have hmd2 : MDifferentiableAt I 𝓘(ℝ, CoordinateSpace n) (A.chart j) x :=
    ((A.contMDiffOn_chart j).contMDiffAt ((A.chart j).open_source.mem_nhds hxj)).mdifferentiableAt
      (by simp)
  let eT : CoordinateSpace n →L[ℝ] TangentSpace I x :=
    (mfderiv 𝓘(ℝ, CoordinateSpace n) I (A.chart j).symm y).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap
  have hcomp_id : ∀ v : TangentSpace I x,
      eT (mvfderiv I (A.chart j) x v) = v := fun v ↦ by
    have hleft : ((A.chart j).symm ∘ A.chart j) =ᶠ[𝓝 x] id := by
      filter_upwards [(A.chart j).open_source.mem_nhds hxj] with x' hx'
      exact (A.chart j).left_inv hx'
    have h := Filter.EventuallyEq.mfderiv_eq (I := I) (I' := I) hleft
    have hcomp : mfderiv I I ((A.chart j).symm ∘ A.chart j) x =
        (mfderiv 𝓘(ℝ, CoordinateSpace n) I (A.chart j).symm y).comp
          (mfderiv I 𝓘(ℝ, CoordinateSpace n) (A.chart j) x) :=
      mfderiv_comp x hmd1 hmd2
    rw [hcomp, mfderiv_id] at h
    have hv := DFunLike.congr_fun h v
    simp only [eT, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv ⊢
    change (mfderiv 𝓘(ℝ, CoordinateSpace n) I (A.chart j).symm y)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y
          (mfderiv I 𝓘(ℝ, CoordinateSpace n) (A.chart j) x v))) = v
    rw [(NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm_apply_apply]
    exact hv
  let η : CoordinateSpace n := (InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm (ξ.comp eT)
  have hη_ne : η ≠ 0 := by
    intro h0
    apply hξ
    ext v
    have hdual : ξ.comp eT = 0 := by
      simpa [η] using congrArg (InnerProductSpace.toDual ℝ (CoordinateSpace n)) h0
    rw [← hcomp_id v]
    exact DFunLike.congr_fun hdual (mvfderiv I (A.chart j) x v)
  have hmvf : mvfderiv I (coordPhase A j y η) x = ξ := by
    ext v
    have hEv : coordPhase A j y η =ᶠ[𝓝 x] fun x' ↦ ⟪η, A.chart j x' - y⟫ := by
      have hcont := (A.chart j).continuousAt hxj
      filter_upwards [(A.chart j).open_source.mem_nhds hxj,
        hcont.eventually (Metric.isOpen_ball.mem_nhds hy42)] with x' hx's hx'b
      simpa [(A.chart j).left_inv hx's] using coordPhase_apply_symm_of_mem A j y η hx'b
    rw [Filter.EventuallyEq.mvfderiv_eq hEv]
    have hlin_f : HasFDerivAt (fun z : CoordinateSpace n ↦ ⟪η, z - y⟫) (innerSL ℝ η) y :=
      (innerSL ℝ η).hasFDerivAt.comp y
        ((hasFDerivAt_id (𝕜 := ℝ) (E := CoordinateSpace n) y).sub_const y)
    have hlin : MDifferentiableAt 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, ℝ) (fun z ↦ ⟪η, z - y⟫) y :=
      hlin_f.differentiableAt.mdifferentiableAt
    have hmc : mvfderiv I ((fun z ↦ ⟪η, z - y⟫) ∘ A.chart j) x =
        (mvfderiv 𝓘(ℝ, CoordinateSpace n) (fun z ↦ ⟪η, z - y⟫) y).comp
          (mfderiv I 𝓘(ℝ, CoordinateSpace n) (A.chart j) x) :=
      mvfderiv_comp x hlin hmd2
    change (mvfderiv I ((fun z ↦ ⟪η, z - y⟫) ∘ A.chart j) x) v = ξ v
    rw [DFunLike.congr_fun hmc v, ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv,
      ContinuousLinearMap.comp_apply, hlin_f.fderiv, innerSL_apply_apply]
    have hdual := (InnerProductSpace.toDual ℝ (CoordinateSpace n)).apply_symm_apply (ξ.comp eT)
    have hval := DFunLike.congr_fun hdual (mvfderiv I (A.chart j) x v)
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply] at hval
    rw [hcomp_id v] at hval
    exact hval
  have hinv_D := localPrincipalReal_isInvertible FrmV FrmW hD j hy42 hη_ne
  have hinv_adj_D :
      (ContinuousLinearMap.adjoint (localPrincipalReal FrmV FrmW D j y η)).IsInvertible := by
    obtain ⟨e, he⟩ := hinv_D
    refine ⟨{
      toLinearMap := (ContinuousLinearMap.adjoint e.toContinuousLinearMap).toLinearMap
      invFun := ContinuousLinearMap.adjoint e.symm.toContinuousLinearMap
      left_inv := fun u ↦ by
        change ((ContinuousLinearMap.adjoint e.symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.adjoint e.toContinuousLinearMap)) u = u
        rw [← ContinuousLinearMap.adjoint_comp]
        have hcomp : e.toContinuousLinearMap.comp e.symm.toContinuousLinearMap =
            ContinuousLinearMap.id ℝ _ := by
          ext z; simp
        rw [hcomp, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
      right_inv := fun u ↦ by
        change ((ContinuousLinearMap.adjoint e.toContinuousLinearMap).comp
          (ContinuousLinearMap.adjoint e.symm.toContinuousLinearMap)) u = u
        rw [← ContinuousLinearMap.adjoint_comp]
        have hcomp : e.symm.toContinuousLinearMap.comp e.toContinuousLinearMap =
            ContinuousLinearMap.id ℝ _ := by
          ext z; simp
        rw [hcomp, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
      continuous_toFun := (ContinuousLinearMap.adjoint e.toContinuousLinearMap).continuous
      continuous_invFun :=
        (ContinuousLinearMap.adjoint e.symm.toContinuousLinearMap).continuous }, ?_⟩
    ext1 u
    simp [he]
  have hinv_MV : (FrmV.gramMatrixInv j y).IsInvertible := by
    refine ⟨{
      toLinearMap := (FrmV.gramMatrixInv j y).toLinearMap
      invFun := FrmV.gramMatrix j y
      left_inv := fun u ↦ by
        change (FrmV.gramMatrix j y) ((FrmV.gramMatrixInv j y) u) = u
        rw [← ContinuousLinearMap.comp_apply, FrmV.gramMatrix_comp_inv j hy5,
          ContinuousLinearMap.id_apply]
      right_inv := fun u ↦ by
        change (FrmV.gramMatrixInv j y) ((FrmV.gramMatrix j y) u) = u
        rw [← ContinuousLinearMap.comp_apply, FrmV.gramMatrixInv_comp_self j hy5,
          ContinuousLinearMap.id_apply]
      continuous_toFun := (FrmV.gramMatrixInv j y).continuous
      continuous_invFun := (FrmV.gramMatrix j y).continuous }, rfl⟩
  have hinv_MW : (FrmW.gramMatrix j y).IsInvertible := FrmW.gramMatrix_isInvertible j hy5
  have hinv_adj :
      (localPrincipalReal FrmW FrmV (formalAdjoint FrmV FrmW D) j y η).IsInvertible := by
    rw [localPrincipalReal_formalAdjoint FrmV FrmW D j hy42 η]
    have hprod := hinv_MV.comp (hinv_adj_D.comp hinv_MW)
    have hne : (-1 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    obtain ⟨e, he⟩ := hprod
    refine ⟨{
      toLinearMap := ((-1 : ℝ) ^ d • e.toContinuousLinearMap).toLinearMap
      invFun := ((-1 : ℝ) ^ d)⁻¹ • e.symm.toContinuousLinearMap
      left_inv := fun u ↦ by
        change ((-1 : ℝ) ^ d)⁻¹ • e.symm ((-1 : ℝ) ^ d • e u) = u
        rw [map_smul, e.symm_apply_apply, smul_smul, inv_mul_cancel₀ hne, one_smul]
      right_inv := fun u ↦ by
        change (-1 : ℝ) ^ d • e (((-1 : ℝ) ^ d)⁻¹ • e.symm u) = u
        rw [map_smul, e.apply_symm_apply, smul_smul, mul_inv_cancel₀ hne, one_smul]
      continuous_toFun := ((-1 : ℝ) ^ d • e.toContinuousLinearMap).continuous
      continuous_invFun := (((-1 : ℝ) ^ d)⁻¹ • e.symm.toContinuousLinearMap).continuous }, ?_⟩
    ext1 u; simp [he]
  obtain ⟨e, he⟩ := hinv_adj
  let _ := FrmV.isLinear j
  let _ := FrmW.isLinear j
  have hbaseV := FrmV.source_subset_baseSet j hxj
  have hbaseW := FrmW.source_subset_baseSet j hxj
  have hx_eq : (A.chart j).symm y = x := (A.chart j).left_inv hxj
  have hrel : ∀ w : EuclideanSpace ℝ (Fin rW),
      localPrincipalReal FrmW FrmV (formalAdjoint FrmV FrmW D) j y η w =
        FrmV.fiberEquiv ((FrmV.triv j).linearEquivAt ℝ x hbaseV
          (bundlePrincipalSymbol I G W F V (formalAdjoint FrmV FrmW D) x hx ξ
            (((FrmW.triv j).linearEquivAt ℝ x hbaseW).symm
              (FrmW.fiberEquiv.symm w)))) := fun w ↦ by
    have hgen : ∀ (x' : M) (hx' : I.IsInteriorPoint x') (ξ' : TangentSpace I x' →L[ℝ] ℝ)
        (_ : (A.chart j).symm y = x') (_ : mvfderiv I (coordPhase A j y η) x' = ξ'),
        localPrincipalReal FrmW FrmV (formalAdjoint FrmV FrmW D) j y η w =
          FrmV.fiberEquiv ((FrmV.triv j ⟨x',
            bundlePrincipalSymbol I G W F V (formalAdjoint FrmV FrmW D) x' hx' ξ'
              ((FrmW.triv j).symm x' (FrmW.fiberEquiv.symm w))⟩).2) := by
      rintro _ hx' _ rfl rfl
      exact localPrincipalReal_eq_bundlePrincipalSymbol FrmW FrmV (formalAdjoint FrmV FrmW D)
        j hy42 hx' η w
    rw [Trivialization.linearEquivAt_apply, Trivialization.linearEquivAt_symm_apply]
    exact hgen x hx ξ hx_eq hmvf
  have hbij_comp : Function.Bijective
      (FrmV.fiberEquiv ∘ (FrmV.triv j).linearEquivAt ℝ x hbaseV ∘
        bundlePrincipalSymbol I G W F V (formalAdjoint FrmV FrmW D) x hx ξ ∘
        ((FrmW.triv j).linearEquivAt ℝ x hbaseW).symm ∘ FrmW.fiberEquiv.symm) := by
    have hfun : (FrmV.fiberEquiv ∘ (FrmV.triv j).linearEquivAt ℝ x hbaseV ∘
        bundlePrincipalSymbol I G W F V (formalAdjoint FrmV FrmW D) x hx ξ ∘
        ((FrmW.triv j).linearEquivAt ℝ x hbaseW).symm ∘ FrmW.fiberEquiv.symm) = ⇑e := by
      funext w
      dsimp only [Function.comp_apply]
      rw [← hrel w, ← he]
      rfl
    rw [hfun]
    exact e.bijective
  have hL_bij : Function.Bijective (FrmV.fiberEquiv ∘ (FrmV.triv j).linearEquivAt ℝ x hbaseV) :=
    FrmV.fiberEquiv.bijective.comp ((FrmV.triv j).linearEquivAt ℝ x hbaseV).bijective
  have hR_bij : Function.Bijective
      (((FrmW.triv j).linearEquivAt ℝ x hbaseW).symm ∘ FrmW.fiberEquiv.symm) :=
    ((FrmW.triv j).linearEquivAt ℝ x hbaseW).symm.bijective.comp FrmW.fiberEquiv.symm.bijective
  have hmid : Function.Bijective
      (bundlePrincipalSymbol I G W F V (formalAdjoint FrmV FrmW D) x hx ξ ∘
        (((FrmW.triv j).linearEquivAt ℝ x hbaseW).symm ∘ FrmW.fiberEquiv.symm)) :=
    (Function.Bijective.of_comp_iff' hL_bij _).1 (by simpa [Function.comp_assoc] using hbij_comp)
  exact (Function.Bijective.of_comp_iff _ hR_bij).1 hmid

/-- Positive elliptic Laplacian `Δ₁ = D^* D` of order `2 * d` on `Cₛ^∞(V)`. -/
def laplacianPos [FiniteDimensional ℝ E] [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d) :=
  ⟨(formalAdjoint FrmV FrmW D).1 ∘ₗ D.1,
    comp_mem_differentialOperators (formalAdjoint FrmV FrmW D).2 D.2⟩

@[simp]
theorem laplacianPos_apply [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (s : Cₛ^∞⟮I; F, V⟯) :
    (laplacianPos FrmV FrmW D).1 s = (formalAdjoint FrmV FrmW D).1 (D.1 s) := by rfl

/-- Negative elliptic Laplacian `Δ₂ = D D^*` of order `2 * d` on `Cₛ^∞(W)`. -/
def laplacianNeg [FiniteDimensional ℝ E] [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d) :
    differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; G, W⟯ Cₛ^∞⟮I; G, W⟯ (d + d) :=
  ⟨D.1 ∘ₗ (formalAdjoint FrmV FrmW D).1,
    comp_mem_differentialOperators D.2 (formalAdjoint FrmV FrmW D).2⟩

@[simp]
theorem laplacianNeg_apply [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (t : Cₛ^∞⟮I; G, W⟯) :
    (laplacianNeg FrmV FrmW D).1 t = D.1 ((formalAdjoint FrmV FrmW D).1 t) := by rfl

/-- Ellipticity of the positive Laplacian `Δ₁ = D^* D` when `D` is elliptic. -/
theorem isElliptic_laplacianPos [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    IsEllipticDifferentialOperator (laplacianPos FrmV FrmW D) :=
  (isElliptic_formalAdjoint FrmV FrmW hD).comp hD

/-- Ellipticity of the negative Laplacian `Δ₂ = D D^*` when `D` is elliptic. -/
theorem isElliptic_laplacianNeg [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) :
    IsEllipticDifferentialOperator (laplacianNeg FrmV FrmW D) :=
  hD.comp (isElliptic_formalAdjoint FrmV FrmW hD)

private theorem complexInner_conj_symm [ContMDiffVectorBundle ∞ F V I]
    (Frm : BundleFraming A F V rV) (s t : ComplexSection I F V) :
    Frm.complexInner s t = star (Frm.complexInner t s) := by
  rw [Frm.complexInner_eq_mk_realInner, Frm.complexInner_eq_mk_realInner]
  apply Complex.ext
  · simp [Frm.realInner_comm]
  · simp [Frm.realInner_comm]

/-- Integration-by-parts identity `⟪Δ₁ s, t⟫ = ⟪D s, D t⟫` for the complexified positive
Laplacian. -/
theorem complexInner_laplacianPos_left [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (s t : ComplexSection I F V) :
    FrmV.complexInner (complexifyLinearMap (laplacianPos FrmV FrmW D).1 s) t =
      FrmW.complexInner (complexifyLinearMap D.1 s) (complexifyLinearMap D.1 t) := by
  have hcomp : complexifyLinearMap (laplacianPos FrmV FrmW D).1 s =
      complexifyLinearMap (formalAdjoint FrmV FrmW D).1 (complexifyLinearMap D.1 s) :=
    Complexification.ext (by simp [laplacianPos, complexifyLinearMap_re])
      (by simp [laplacianPos, complexifyLinearMap_im])
  rw [hcomp]
  have hsym := complexInner_apply_eq_formalAdjoint FrmV FrmW D t (complexifyLinearMap D.1 s)
  rw [complexInner_conj_symm FrmV, complexInner_conj_symm FrmW]
  exact congrArg star hsym.symm

/-- Formal symmetry `⟪Δ₁ s, t⟫ = ⟪s, Δ₁ t⟫` of the complexified positive Laplacian. -/
theorem complexInner_laplacianPos_symm [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (s t : ComplexSection I F V) :
    FrmV.complexInner (complexifyLinearMap (laplacianPos FrmV FrmW D).1 s) t =
      FrmV.complexInner s (complexifyLinearMap (laplacianPos FrmV FrmW D).1 t) := by
  rw [complexInner_laplacianPos_left, complexInner_conj_symm FrmV,
    complexInner_laplacianPos_left, ← complexInner_conj_symm FrmW]

/-- Exact Fourier principal symbol `i^(2d) • σ_{Δ₁,ℂ}(j, y, ξ)` of `Δ₁ = D^* D`. -/
theorem fourierPrincipal_laplacianPos_eq [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (j : Fin A.card) {y : CoordinateSpace n} (hy : y ∈ Metric.ball 0 (42 / 10))
    (ξ : CoordinateSpace n) :
    Complex.I ^ (d + d) • localPrincipalC FrmV FrmV (laplacianPos FrmV FrmW D) j y ξ =
      (FrmV.gramMatrixInvC j y).comp
        ((ContinuousLinearMap.adjoint (localPrincipalC FrmV FrmW D j y ξ)).comp
          ((FrmW.gramMatrixC j y).comp (localPrincipalC FrmV FrmW D j y ξ))) := by
  have hreal : localPrincipalReal FrmV FrmV (laplacianPos FrmV FrmW D) j y ξ =
      (-1 : ℝ) ^ d • ((FrmV.gramMatrixInv j y).comp
        ((ContinuousLinearMap.adjoint (localPrincipalReal FrmV FrmW D j y ξ)).comp
          ((FrmW.gramMatrix j y).comp (localPrincipalReal FrmV FrmW D j y ξ)))) := by
    rw [laplacianPos, localPrincipalReal_comp FrmV FrmW FrmV _ _ j hy ξ,
      localPrincipalReal_formalAdjoint FrmV FrmW D j hy ξ]
    ext v
    simp [ContinuousLinearMap.comp_apply]
  have hI : (Complex.I : ℂ) ^ (d + d) = (-1 : ℂ) ^ d := by
    rw [← two_mul, pow_mul, Complex.I_sq]
  rw [localPrincipalC_eq, hreal, map_smul, complexifyCLM_comp, complexifyCLM_comp,
    complexifyCLM_comp, complexifyCLM_adjoint, hI, ← FrmV.gramMatrixInvC_eq,
    ← FrmW.gramMatrixC_eq, ← localPrincipalC_eq]
  ext w a
  simp only [smul_apply, PiLp.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc]
  push_cast
  have hsq : (-1 : ℂ) ^ d * (-1 : ℂ) ^ d = 1 := by rw [← mul_pow]; simp
  rw [hsq, one_mul]

/-- Strict positivity of the Fourier principal symbol of `Δ₁` with respect to
`FrmV.gramMatrixC`. -/
theorem re_inner_gramMatrixC_fourierPrincipal_laplacianPos [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (j : Fin A.card) {y ξ : CoordinateSpace n}
    (hy : y ∈ Metric.ball 0 (42 / 10)) (hξ : ξ ≠ 0) {w : EuclideanSpace ℂ (Fin rV)}
    (hw : w ≠ 0) :
    0 < (inner ℂ w (FrmV.gramMatrixC j y
      ((Complex.I ^ (d + d) •
        localPrincipalC FrmV FrmV (laplacianPos FrmV FrmW D) j y ξ) w))).re := by
  have hy5 : y ∈ Metric.ball (0 : CoordinateSpace n) 5 := Metric.ball_subset_ball (by norm_num) hy
  rw [fourierPrincipal_laplacianPos_eq FrmV FrmW D j hy ξ]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.comp_apply (FrmV.gramMatrixC j y) (FrmV.gramMatrixInvC j y),
    FrmV.gramMatrixC_comp_inv j hy5, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.adjoint_inner_right]
  obtain ⟨e, he⟩ := localPrincipalC_isInvertible FrmV FrmW hD j hy hξ
  have hne : localPrincipalC FrmV FrmW D j y ξ w ≠ 0 := fun h0 ↦
    hw (e.injective (by rw [map_zero]; exact (congrArg (fun L : _ →L[ℂ] _ ↦ L w) he).trans h0))
  exact FrmW.re_inner_gramMatrixC_pos j hy5 hne

/-- Nonnegativity of the Fourier principal symbol of `Δ₁` for all `ξ` (including `ξ = 0`). -/
theorem re_inner_gramMatrixC_fourierPrincipal_laplacianPos_nonneg [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (j : Fin A.card) {y : CoordinateSpace n} (hy : y ∈ Metric.ball 0 (42 / 10))
    (ξ : CoordinateSpace n) (w : EuclideanSpace ℂ (Fin rV)) :
    0 ≤ (inner ℂ w (FrmV.gramMatrixC j y
      ((Complex.I ^ (d + d) •
        localPrincipalC FrmV FrmV (laplacianPos FrmV FrmW D) j y ξ) w))).re := by
  have hy5 : y ∈ Metric.ball (0 : CoordinateSpace n) 5 := Metric.ball_subset_ball (by norm_num) hy
  rw [fourierPrincipal_laplacianPos_eq FrmV FrmW D j hy ξ]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.comp_apply (FrmV.gramMatrixC j y) (FrmV.gramMatrixInvC j y),
    FrmV.gramMatrixC_comp_inv j hy5, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.adjoint_inner_right]
  by_cases h0 : localPrincipalC FrmV FrmW D j y ξ w = 0
  · simp [h0]
  · exact (FrmW.re_inner_gramMatrixC_pos j hy5 h0).le

/-- Parameter-dependent ellipticity: `p_{2d}(y, ξ) + μ^(2d) I` is invertible for every
`y ∈ Metric.ball 0 (42 / 10)` and every `(ξ, μ)` with `μ ≥ 0` and `ξ ≠ 0 ∨ 0 < μ`. -/
theorem fourierPrincipal_laplacianPos_add_isInvertible [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (j : Fin A.card) {y ξ : CoordinateSpace n}
    (hy : y ∈ Metric.ball 0 (42 / 10)) {μ : ℝ} (hμ : 0 ≤ μ) (hne : ξ ≠ 0 ∨ 0 < μ) :
    (Complex.I ^ (d + d) • localPrincipalC FrmV FrmV (laplacianPos FrmV FrmW D) j y ξ +
      ((μ ^ (d + d) : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin rV))).IsInvertible := by
  set P := Complex.I ^ (d + d) • localPrincipalC FrmV FrmV (laplacianPos FrmV FrmW D) j y ξ
  set T := P + ((μ ^ (d + d) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin rV))
  have hy5 : y ∈ Metric.ball (0 : CoordinateSpace n) 5 := Metric.ball_subset_ball (by norm_num) hy
  have hinj : Function.Injective T :=
    (LinearMap.ker_eq_bot (f := T.toLinearMap)).1 <|
      (Submodule.eq_bot_iff _).2 fun w hw ↦ by
        by_contra hw0
        rw [LinearMap.mem_ker] at hw
        change T w = 0 at hw
        have hpos : 0 < (inner ℂ w (FrmV.gramMatrixC j y (T w))).re := by
          have hsplit : (inner ℂ w (FrmV.gramMatrixC j y (T w))).re =
              (inner ℂ w (FrmV.gramMatrixC j y (P w))).re +
                μ ^ (d + d) * (inner ℂ w (FrmV.gramMatrixC j y w)).re := by
            simp only [T, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
              inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          rw [hsplit]
          have h1 : 0 ≤ (inner ℂ w (FrmV.gramMatrixC j y (P w))).re :=
            re_inner_gramMatrixC_fourierPrincipal_laplacianPos_nonneg FrmV FrmW D j hy ξ w
          have h2 := FrmV.re_inner_gramMatrixC_pos j hy5 hw0
          rcases hne with hξ | hμpos
          · have h1' : 0 < (inner ℂ w (FrmV.gramMatrixC j y (P w))).re :=
              re_inner_gramMatrixC_fourierPrincipal_laplacianPos FrmV FrmW hD j hy hξ hw0
            linarith [mul_nonneg (pow_nonneg hμ (d + d)) h2.le]
          · have h2' : 0 < μ ^ (d + d) * (inner ℂ w (FrmV.gramMatrixC j y w)).re :=
              mul_pos (pow_pos hμpos (d + d)) h2
            linarith
        rw [hw, map_zero, inner_zero_right, Complex.zero_re] at hpos
        exact lt_irrefl 0 hpos
  let e := LinearEquiv.ofBijective T.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  exact ⟨{ e with
    continuous_toFun := T.continuous
    continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }, rfl⟩

end FormalAdjointSection

end TauCeti
