module

public import PaperLib.Analysis.PDE.DirichletEigenbasis

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Outward Normal Derivatives, Boundary Measures, and All-Dimension Green Identities

This module develops foundational geometric and boundary-measure infrastructure on smooth bounded
domains $\Omega \subset \mathbb{R}^N$ in all space dimensions $N \ge 1$.

## Main declarations

* `PDE.outwardNormalDeriv`: outward normal derivative
  $\partial_\nu w = \langle \nabla w, -\nabla\rho \rangle$ induced by an inward-positive smooth
  boundary defining function $\rho$.
* `PDE.IsBoundaryPartition`: measurable disjoint decomposition $\partial\Omega = \Gamma_1 \sqcup
  \Gamma_2$.
* `PDE.exists_Ioo_of_isSmoothConnectedDomain_oneDim`,
  `PDE.frontier_nonempty_of_isSmoothConnectedDomain`: one-dimensional interval classification and
  boundary nonemptiness for smooth connected domains ($N \ge 1$).
* `PDE.surfaceMeasure_lt_top_allDim`, `PDE.surfaceMeasure_ball_pos_allDim`,
  `PDE.surfaceMeasure_relOpen_ball_pos_allDim`, `PDE.surfaceMeasure_frontier_pos_allDim`:
  finiteness and strict positivity of boundary surface measure on boundary balls, relatively open
  boundary subsets, and the full boundary across all dimensions $N \ge 1$.
* `PDE.exists_globalSmoothDefiningFunction_allDim`: existence of global smooth defining functions
  on smooth connected domains for all $N \ge 1$.
* `PDE.greenSecondIdentity_allDim`, `PDE.greenSecondIdentity_of_eq_zero_frontier_allDim`,
  `PDE.integral_surfaceMeasure_boundaryPartition`,
  `PDE.neg_integral_surfaceMeasure_boundaryControl`: Green's second identity and boundary control
  integrals across all dimensions $N \ge 1$.

All results are proved strictly under standard Lean axioms.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Real

namespace PDE

/-! ### Section 1: Outward Normal Derivative and Boundary Partition -/

/-- Outward normal derivative $\partial_\nu w = \langle \nabla w, -\nabla\rho \rangle$ at `x`
with respect to an inward-positive smooth defining function `ρ` (`ρ > 0` in `Ω`, `ρ = 0` on
`frontier Ω`, `‖∇ρ‖ = 1` on `frontier Ω`). -/
@[expose]
def outwardNormalDeriv {N : ℕ} (ρ w : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ⟪gradient w x, -gradient ρ x⟫_ℝ

/-- Definitional unfolding of `outwardNormalDeriv`. -/
theorem outwardNormalDeriv_def {N : ℕ} (ρ w : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    outwardNormalDeriv ρ w x = ⟪gradient w x, -gradient ρ x⟫_ℝ :=
  rfl

/-- Rewriting `outwardNormalDeriv` as `-⟪gradient w x, gradient ρ x⟫_ℝ`. -/
theorem outwardNormalDeriv_eq_neg_inner_gradient {N : ℕ}
    (ρ w : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    outwardNormalDeriv ρ w x = -⟪gradient w x, gradient ρ x⟫_ℝ := by
  rw [outwardNormalDeriv_def, inner_neg_right]

/-- Additivity of the outward normal derivative at a point of differentiability. -/
theorem outwardNormalDeriv_add {N : ℕ} (ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    {w₁ w₂ : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hw₁ : DifferentiableAt ℝ w₁ x) (hw₂ : DifferentiableAt ℝ w₂ x) :
    outwardNormalDeriv ρ (w₁ + w₂) x =
      outwardNormalDeriv ρ w₁ x + outwardNormalDeriv ρ w₂ x := by
  simp only [outwardNormalDeriv_def, TauCeti.gradient_add hw₁ hw₂, inner_add_left]

/-- Scalar homogeneity of the outward normal derivative. -/
@[simp]
theorem outwardNormalDeriv_smul {N : ℕ} (ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    (c : ℝ) (w : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    outwardNormalDeriv ρ (c • w) x = c * outwardNormalDeriv ρ w x := by
  simp only [outwardNormalDeriv_def, TauCeti.gradient_const_smul, starRingEnd_apply,
    star_trivial, real_inner_smul_left]

/-- Measurable disjoint two-piece partition `frontier Ω = Γ₁ ∪ Γ₂` of the boundary of `Ω`. -/
def IsBoundaryPartition {N : ℕ} (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  MeasurableSet Γ₁ ∧ MeasurableSet Γ₂ ∧ frontier Ω = Γ₁ ∪ Γ₂ ∧ Disjoint Γ₁ Γ₂

/-- Equivalence characterization of `IsBoundaryPartition`. -/
@[simp]
theorem isBoundaryPartition_iff {N : ℕ} (Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin N))) :
    IsBoundaryPartition Ω Γ₁ Γ₂ ↔
      MeasurableSet Γ₁ ∧ MeasurableSet Γ₂ ∧ frontier Ω = Γ₁ ∪ Γ₂ ∧ Disjoint Γ₁ Γ₂ :=
  Iff.rfl

/-! ### Section 2: All-Dimension Smooth Connected Domains and Green's Identities -/

private def oneDimEquiv : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ where
  toFun x := x 0
  invFun t := EuclideanSpace.single (0 : Fin 1) t
  left_inv x := by
    ext i
    fin_cases i
    simp
  right_inv t := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := (EuclideanSpace.proj (0 : Fin 1)).continuous
  continuous_invFun := by
    have h : (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) =
        fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext t i
      fin_cases i
      simp
    rw [h]
    exact continuous_id.smul continuous_const

@[simp]
private lemma oneDimEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) : oneDimEquiv x = x 0 :=
  rfl

@[simp]
private lemma oneDimEquiv_symm_apply (t : ℝ) :
    oneDimEquiv.symm t = EuclideanSpace.single (0 : Fin 1) t :=
  rfl

private lemma oneDimEquiv_norm (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

/-- Every smooth connected domain in `EuclideanSpace ℝ (Fin 1)` is an open bounded interval
`{x | a < x 0 ∧ x 0 < b}` for some `a < b`. -/
theorem exists_Ioo_of_isSmoothConnectedDomain_oneDim
    {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) :
    ∃ a b : ℝ, a < b ∧ Ω = {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} := by
  let U : Set ℝ := oneDimEquiv '' Ω
  have hU_open : IsOpen U := oneDimEquiv.toHomeomorph.isOpenMap Ω hΩ.isOpen
  have hU_conn : IsConnected U :=
    hΩ.isConnected.image oneDimEquiv oneDimEquiv.continuous.continuousOn
  have hU_bdd : Bornology.IsBounded U :=
    oneDimEquiv.toContinuousLinearMap.lipschitzWith.isBounded_image hΩ.isBounded
  have hU_ne : U.Nonempty := hU_conn.nonempty
  let a : ℝ := sInf U
  let b : ℝ := sSup U
  have hsub : U ⊆ Ioo a b := by
    intro t ht
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open t ht
    have h1 : t - ε / 2 ∈ U := hball (by
      rw [Metric.mem_ball, dist_self_sub_left, Real.norm_of_nonneg (half_pos hε).le]
      linarith)
    have h2 : t + ε / 2 ∈ U := hball (by
      rw [Metric.mem_ball, dist_self_add_left, Real.norm_of_nonneg (half_pos hε).le]
      linarith)
    exact ⟨lt_of_le_of_lt (csInf_le hU_bdd.bddBelow h1) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup hU_bdd.bddAbove h2)⟩
  obtain ⟨t₀, ht₀⟩ := hU_conn.nonempty
  have hab : a < b := (hsub ht₀).1.trans (hsub ht₀).2
  have hU_eq : U = Ioo a b := by
    refine subset_antisymm hsub fun t ht ↦ ?_
    obtain ⟨t₁, ht₁, hlt₁⟩ := exists_lt_of_csInf_lt hU_conn.nonempty ht.1
    obtain ⟨t₂, ht₂, hlt₂⟩ := exists_lt_of_lt_csSup hU_conn.nonempty ht.2
    exact hU_conn.isPreconnected.ordConnected.out ht₁ ht₂ ⟨hlt₁.le, hlt₂.le⟩
  refine ⟨a, b, hab, ?_⟩
  ext x
  have hx : x ∈ Ω ↔ oneDimEquiv x ∈ U :=
    ⟨fun h ↦ ⟨x, h, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ oneDimEquiv.injective hyx ▸ hy⟩
  rw [hx, hU_eq]
  rfl

private lemma finite_frontier_oneDim {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) :
    (frontier Ω).Finite := by
  have hloc : ∀ x₀ ∈ frontier Ω, ∃ δ > 0, frontier Ω ∩ Metric.ball x₀ δ = {x₀} := by
    intro x₀ hx₀
    obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ :=
      (TauCeti.PDE.isSmoothBoundedDomain_iff.mp hΩ).2.2 x₀ hx₀
    let g : ℝ → ℝ := fun t ↦ φ (oneDimEquiv.symm t)
    have hg_cd : ContDiff ℝ ∞ g := hφ.comp oneDimEquiv.symm.contDiff
    have hg'_ne : deriv g (x₀ 0) ≠ 0 := by
      intro h0
      apply hgrad
      rw [TauCeti.gradient_eq_zero_iff]
      ext v
      have hv : v = v 0 • oneDimEquiv.symm 1 := by
        ext i; fin_cases i; simp [oneDimEquiv_symm_apply]
      have hderiv : deriv g (x₀ 0) = fderiv ℝ φ x₀ (oneDimEquiv.symm 1) := by
        have hcomp : HasFDerivAt g ((fderiv ℝ φ (oneDimEquiv.symm (x₀ 0))).comp
            oneDimEquiv.symm.toContinuousLinearMap) (x₀ 0) :=
          (hφ.differentiable (by simp) _).hasFDerivAt.comp (x₀ 0)
            oneDimEquiv.symm.hasFDerivAt
        have hsymm : oneDimEquiv.symm (x₀ 0) = x₀ := oneDimEquiv.left_inv x₀
        rw [hsymm] at hcomp
        simpa using hcomp.hasDerivAt.deriv
      rw [hv, map_smul, ← hderiv, h0, smul_zero, zero_apply]
    obtain ⟨δ₁, hδ₁, hV_ball⟩ := Metric.isOpen_iff.mp hV x₀ hx₀V
    obtain ⟨δ₂, hδ₂, hg'_ball⟩ := Metric.continuous_iff.mp
      (hg_cd.continuous_deriv (by simp)) (x₀ 0) |deriv g (x₀ 0)| (abs_pos.mpr hg'_ne)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    ext x
    simp only [mem_inter_iff, Metric.mem_ball, mem_singleton_iff]
    refine ⟨fun ⟨hxfr, hdist⟩ ↦ ?_, ?_⟩
    swap
    · rintro rfl
      exact ⟨hx₀, mem_ball_self (lt_min hδ₁ hδ₂)⟩
    by_contra hne
    have hxV : x ∈ V := hV_ball (lt_of_lt_of_le hdist (min_le_left _ _))
    have h0_ne : x 0 ≠ x₀ 0 := fun heq ↦ hne (oneDimEquiv.injective heq)
    have hφx_ne : φ x ≠ 0 := by
      intro hφx
      have hgx : g (x 0) = 0 := (congrArg φ (oneDimEquiv.left_inv x)).trans hφx
      have hgx₀ : g (x₀ 0) = 0 := (congrArg φ (oneDimEquiv.left_inv x₀)).trans hφ0
      have hg_diff : Differentiable ℝ g := hg_cd.differentiable (by simp)
      obtain ⟨c, hc_mem, hc_eq⟩ : ∃ c ∈ Ioo (min (x 0) (x₀ 0)) (max (x 0) (x₀ 0)),
          deriv g c = 0 := by
        rcases lt_or_gt_of_ne h0_ne with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          exact exists_deriv_eq_zero hlt hg_diff.continuous.continuousOn (hgx.trans hgx₀.symm)
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]
          exact exists_deriv_eq_zero hgt hg_diff.continuous.continuousOn (hgx₀.trans hgx.symm)
      have hc_dist : dist c (x₀ 0) < δ₂ := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        have hx_abs : |x 0 - x₀ 0| < δ₂ := by
          rw [show x 0 - x₀ 0 = (x - x₀) 0 from rfl, ← oneDimEquiv_norm (x - x₀)]
          exact lt_of_lt_of_le hdist (min_le_right _ _)
        rcases abs_lt.mp hx_abs with ⟨hl, hr⟩
        rcases lt_or_gt_of_ne h0_ne with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hc_mem
          exact ⟨by linarith [hc_mem.1, hc_mem.2], by linarith [hc_mem.1, hc_mem.2]⟩
        · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hc_mem
          exact ⟨by linarith [hc_mem.1, hc_mem.2], by linarith [hc_mem.1, hc_mem.2]⟩
      have hne_c : deriv g c ≠ 0 := by
        intro hc0
        have hlt := hg'_ball c hc_dist
        rw [hc0, dist_zero_left, Real.norm_eq_abs] at hlt
        exact lt_irrefl _ hlt
      exact hne_c hc_eq
    rcases lt_or_gt_of_ne hφx_ne with hlt | hgt
    · have hxΩ : x ∈ Ω := (Set.ext_iff.mp hchart x).mpr ⟨hxV, hlt⟩ |>.2
      exact hxfr.2 (hΩ.isOpen.interior_eq.symm ▸ hxΩ)
    · have hW_open : IsOpen (V ∩ {y | 0 < φ y}) :=
        hV.inter (isOpen_lt continuous_const hφ.continuous)
      obtain ⟨y, ⟨hyV, hypos⟩, hyΩ⟩ :=
        mem_closure_iff.mp (frontier_subset_closure hxfr) (V ∩ {y | 0 < φ y}) hW_open ⟨hxV, hgt⟩
      have hypos' : 0 < φ y := hypos
      have hylt : φ y < 0 := ((Set.ext_iff.mp hchart y).mp ⟨hyV, hyΩ⟩).2
      linarith
  choose δ hδ hball using hloc
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t, ht⟩ := hfr_cpt.elim_finite_subcover (fun x : frontier Ω ↦ Metric.ball x.1 (δ x.1 x.2))
    (fun x ↦ Metric.isOpen_ball) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hδ x hx)⟩
  have hsub : frontier Ω ⊆ (t.image Subtype.val : Set (EuclideanSpace ℝ (Fin 1))) := by
    intro x hx
    obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht hx)
    have hyx : x = y.1 := by
      have hmem : x ∈ frontier Ω ∩ Metric.ball y.1 (δ y.1 y.2) := ⟨hx, hxy⟩
      rw [hball y.1 y.2, mem_singleton_iff] at hmem
      exact hmem
    rw [hyx]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hyt)
  exact (t.image Subtype.val).finite_toSet.subset hsub

/-- Boundary surface measure of any smooth bounded domain in `ℝ^N` (`N ≥ 1`) is finite. -/
theorem surfaceMeasure_lt_top_allDim {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) :
    TauCeti.PDE.surfaceMeasure Ω univ < ⊤ := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · rw [TauCeti.PDE.surfaceMeasure_def, Measure.restrict_apply_univ]
    simp only [Nat.sub_self, Measure.euclideanHausdorffMeasure_zero]
    have hfin := finite_frontier_oneDim hΩ
    have hle : (μH[(0 : ℝ)] : Measure (EuclideanSpace ℝ (Fin 1))) (frontier Ω) ≤
        ∑ x ∈ hfin.toFinset, (μH[(0 : ℝ)] : Measure (EuclideanSpace ℝ (Fin 1))) {x} := by
      calc (μH[(0 : ℝ)] : Measure (EuclideanSpace ℝ (Fin 1))) (frontier Ω)
          = μH[(0 : ℝ)] (⋃ x ∈ hfin.toFinset, ({x} : Set (EuclideanSpace ℝ (Fin 1)))) := by
            congr 1; ext x; simp
        _ ≤ ∑ x ∈ hfin.toFinset, μH[(0 : ℝ)] ({x} : Set (EuclideanSpace ℝ (Fin 1))) :=
            measure_biUnion_finset_le _ _
    refine hle.trans_lt ?_
    simp [Measure.hausdorffMeasure_zero_singleton]
  · exact TauCeti.PDE.surfaceMeasure_lt_top hN2 hΩ

/-- Every smooth connected domain in `ℝ^N` (`N ≥ 1`) has nonempty topological boundary. -/
theorem frontier_nonempty_of_isSmoothConnectedDomain {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) :
    (frontier Ω).Nonempty := by
  rw [nonempty_frontier_iff]
  refine ⟨hΩ.nonempty, ?_⟩
  intro h_univ
  have hbdd := hΩ.isBounded
  rw [h_univ] at hbdd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
  let y : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 (max R 0 + 1)
  have hy : dist y 0 ≤ R := hR (mem_univ y)
  rw [dist_zero_right] at hy
  have hyn : ‖y‖ = max R 0 + 1 := by
    simp [y, abs_of_pos (by linarith [le_max_right R 0] : 0 < max R 0 + 1)]
  linarith [le_max_left R 0]

/-- Every open ball centered at a boundary point of a smooth bounded domain in `ℝ^N` (`N ≥ 1`)
has strictly positive boundary surface measure. -/
theorem surfaceMeasure_ball_pos_allDim {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ frontier Ω) {r : ℝ} (hr : 0 < r) :
    0 < TauCeti.PDE.surfaceMeasure Ω (Metric.ball x₀ r) := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · rw [TauCeti.PDE.surfaceMeasure_def, Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    simp only [Nat.sub_self, Measure.euclideanHausdorffMeasure_zero]
    have hsub : ({x₀} : Set (EuclideanSpace ℝ (Fin 1))) ⊆ Metric.ball x₀ r ∩ frontier Ω := by
      intro x hx
      rw [mem_singleton_iff] at hx
      subst hx
      exact ⟨Metric.mem_ball_self hr, hx₀⟩
    have hone : (0 : ℝ≥0∞) <
        (μH[(0 : ℝ)] : Measure (EuclideanSpace ℝ (Fin 1))) {x₀} := by
      rw [Measure.hausdorffMeasure_zero_singleton]
      exact zero_lt_one
    exact hone.trans_le (measure_mono hsub)
  · exact TauCeti.PDE.surfaceMeasure_ball_pos hN2 hΩ hx₀ hr

/-- Every boundary ball around a point of a relatively open boundary subset `Γ₁ = ∂Ω ∩ U` of a
smooth bounded domain `Ω ⊆ ℝ^N` (`N ≥ 1`) has strictly positive and finite surface measure. -/
theorem surfaceMeasure_relOpen_ball_pos_allDim {N : ℕ} (hN : 1 ≤ N)
    {Ω Γ₁ : Set (EuclideanSpace ℝ (Fin N))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hΓ₁_open : ∃ U : Set (EuclideanSpace ℝ (Fin N)), IsOpen U ∧ Γ₁ = frontier Ω ∩ U)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ Γ₁) {r : ℝ} (hr : 0 < r) :
    0 < TauCeti.PDE.surfaceMeasure Ω (Γ₁ ∩ Metric.ball x₀ r) ∧
      TauCeti.PDE.surfaceMeasure Ω (Γ₁ ∩ Metric.ball x₀ r) < ⊤ := by
  obtain ⟨U, hU_open, rfl⟩ := hΓ₁_open
  obtain ⟨hx₀_fr, hx₀_U⟩ := hx₀
  obtain ⟨δ, hδ, hU_sub⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀_U
  have hpos_ball := surfaceMeasure_ball_pos_allDim hN hΩ hx₀_fr (lt_min hr hδ)
  have hmeas_lhs : MeasurableSet ((frontier Ω ∩ U) ∩ Metric.ball x₀ r) :=
    (isClosed_frontier.measurableSet.inter hU_open.measurableSet).inter
      Metric.isOpen_ball.measurableSet
  have hle : TauCeti.PDE.surfaceMeasure Ω (Metric.ball x₀ (min r δ)) ≤
      TauCeti.PDE.surfaceMeasure Ω ((frontier Ω ∩ U) ∩ Metric.ball x₀ r) := by
    rw [TauCeti.PDE.surfaceMeasure_def, Measure.restrict_apply Metric.isOpen_ball.measurableSet,
      Measure.restrict_apply hmeas_lhs]
    refine measure_mono fun x hx ↦ ?_
    exact ⟨⟨⟨hx.2, hU_sub (Metric.ball_subset_ball (min_le_right r δ) hx.1)⟩,
      Metric.ball_subset_ball (min_le_left r δ) hx.1⟩, hx.2⟩
  refine ⟨hpos_ball.trans_le hle, ?_⟩
  exact (measure_mono (subset_univ _)).trans_lt (surfaceMeasure_lt_top_allDim hN hΩ)

/-- The full boundary of any smooth connected domain in `ℝ^N` (`N ≥ 1`) has strictly positive
surface measure. -/
theorem surfaceMeasure_frontier_pos_allDim {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) :
    0 < TauCeti.PDE.surfaceMeasure Ω (frontier Ω) := by
  obtain ⟨x₀, hx₀⟩ := frontier_nonempty_of_isSmoothConnectedDomain hN hΩ
  have hpos := surfaceMeasure_ball_pos_allDim hN hΩ.isSmoothBoundedDomain hx₀ zero_lt_one
  refine hpos.trans_le ?_
  rw [TauCeti.PDE.surfaceMeasure_def, Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    Measure.restrict_apply isClosed_frontier.measurableSet, inter_self]
  exact measure_mono inter_subset_right

/-- Every smooth connected domain `Ω ⊆ ℝ^N` (`N ≥ 1`) admits a global smooth defining function
`ρ ∈ C^∞(ℝ^N)` positive on `Ω`, zero on `frontier Ω`, negative outside `closure Ω`, with
`‖∇ρ‖ = 1` and `∇ρ` equal to the unique inward unit normal along `frontier Ω`. -/
theorem exists_globalSmoothDefiningFunction_allDim {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) :
    ∃ ρ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ ∞ ρ ∧
      (∀ x ∈ Ω, 0 < ρ x) ∧
      (∀ x ∈ frontier Ω, ρ x = 0) ∧
      (∀ x ∈ (closure Ω)ᶜ, ρ x < 0) ∧
      (∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1 ∧
        ∀ ν, TauCeti.PDE.HasInwardUnitNormalAt Ω ν x ↔ ν = gradient ρ x) := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · obtain ⟨a, b, hab, hΩ_eq⟩ := exists_Ioo_of_isSmoothConnectedDomain_oneDim hΩ
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0 - a) * (b - x 0) / (b - a)
    have hcl : closure Ω = {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} := by
      have hpre : Ω = oneDimEquiv.toHomeomorph ⁻¹' Ioo a b := hΩ_eq
      rw [hpre, ← oneDimEquiv.toHomeomorph.preimage_closure, closure_Ioo hab.ne]
      rfl
    have hfr : frontier Ω = {oneDimEquiv.symm a, oneDimEquiv.symm b} := by
      rw [frontier_eq_closure_inter_closure, hcl]
      have hcomp_cl : closure Ωᶜ = {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ a ∨ b ≤ x 0} := by
        have hpre : Ωᶜ = oneDimEquiv.toHomeomorph ⁻¹' (Ioo a b)ᶜ := by rw [hΩ_eq]; rfl
        rw [hpre, ← oneDimEquiv.toHomeomorph.preimage_closure]
        have hc : (Ioo a b)ᶜ = Iic a ∪ Ici b := by
          ext t
          simp only [mem_compl_iff, mem_Ioo, mem_union, mem_Iic, mem_Ici]
          exact ⟨fun h ↦ (le_or_gt t a).imp_right fun ha ↦ not_lt.mp fun hb ↦ h ⟨ha, hb⟩,
            fun h ⟨ha, hb⟩ ↦ h.elim (fun h1 ↦ h1.not_gt ha) (fun h2 ↦ h2.not_gt hb)⟩
        rw [hc, closure_union, closure_Iic, closure_Ici]
        ext x
        simp [oneDimEquiv_apply]
      rw [hcomp_cl]
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨⟨ha1, hb1⟩, ha2 | hb2⟩
        · left; exact oneDimEquiv.injective (by simp; linarith)
        · right; exact oneDimEquiv.injective (by simp; linarith)
      · rintro (rfl | rfl)
        · exact ⟨⟨le_rfl, hab.le⟩, Or.inl (by simp)⟩
        · exact ⟨⟨hab.le, le_rfl⟩, Or.inr (by simp)⟩
    have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1),
        gradient ρ x = oneDimEquiv.symm (((b - x 0) - (x 0 - a)) / (b - a)) := by
      intro x
      have hfd : HasFDerivAt ρ ((((b - x 0) - (x 0 - a)) / (b - a)) • p) x := by
        have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 - a) p x :=
          p.hasFDerivAt.sub_const a
        have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ b - y 0) (-p) x := by
          rw [← zero_sub p]
          exact (hasFDerivAt_const b x).sub p.hasFDerivAt
        have hmul := (h1.mul h2).const_mul (b - a)⁻¹
        have hfun : ρ = fun y : EuclideanSpace ℝ (Fin 1) ↦
            (b - a)⁻¹ * ((y 0 - a) * (b - y 0)) := by
          ext y; simp [ρ, div_eq_inv_mul]
        rw [hfun]
        convert hmul using 1
        ext v
        simp only [smul_apply, add_apply, neg_apply, p, EuclideanSpace.proj, PiLp.proj_apply,
          smul_eq_mul]
        ring
      have hg : HasGradientAt ρ (oneDimEquiv.symm (((b - x 0) - (x 0 - a)) / (b - a))) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hfd using 1
        ext v
        simp [p, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      exact hg.gradient
    refine ⟨ρ, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((p.contDiff.sub contDiff_const).mul (contDiff_const.sub p.contDiff)).div_const _
    · intro x hx
      rw [hΩ_eq] at hx
      exact div_pos (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)) (sub_pos.mpr hab)
    · intro x hx
      rw [hfr] at hx
      rcases hx with rfl | rfl <;> simp [ρ]
    · intro x hx
      rw [hcl] at hx
      simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] at hx
      rcases hx with hlt | hgt
      · exact div_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr (hlt.trans hab)))
          (sub_pos.mpr hab)
      · exact div_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (sub_pos.mpr (hab.trans hgt)) (sub_neg.mpr hgt))
          (sub_pos.mpr hab)
    · intro x hx
      have hxfr := hx
      rw [hfr] at hx
      rcases hx with rfl | rfl
      · have hgr : gradient ρ (oneDimEquiv.symm a) = oneDimEquiv.symm 1 := by
          rw [hgrad]
          congr 1
          simp [hba]
        rw [hgr]
        refine ⟨by rw [oneDimEquiv_norm]; simp, fun ν ↦ ?_⟩
        rw [TauCeti.PDE.hasInwardUnitNormalAt_iff]
        constructor
        · rintro ⟨_, hnorm, ⟨ε, hε, hray⟩, _⟩
          rw [oneDimEquiv_norm] at hnorm
          rcases abs_eq zero_le_one |>.mp hnorm with h1 | hm1
          · exact oneDimEquiv.injective (by simpa using h1)
          · exfalso
            have hr := hray (min (ε / 2) 1) ⟨lt_min (half_pos hε) zero_lt_one,
              (min_le_left _ _).trans_lt (half_lt_self hε)⟩
            rw [hΩ_eq] at hr
            have hlt : 0 < min (ε / 2) 1 := lt_min (half_pos hε) zero_lt_one
            have hr1 : a < (oneDimEquiv.symm a + min (ε / 2) 1 • ν) 0 := hr.1
            simp only [PiLp.add_apply, PiLp.smul_apply, oneDimEquiv_symm_apply, PiLp.ofLp_single,
              Pi.single_eq_same, smul_eq_mul, hm1, mul_neg_one] at hr1
            linarith
        · rintro rfl
          refine ⟨hxfr, by rw [oneDimEquiv_norm]; simp, ⟨b - a, sub_pos.mpr hab, fun r hr ↦ ?_⟩,
            fun τ hτ ↦ ?_⟩
          · rw [hΩ_eq]
            simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, oneDimEquiv_symm_apply,
              PiLp.ofLp_single, Pi.single_eq_same, smul_eq_mul, mul_one]
            exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
          · have hτ0 : τ 0 = 0 := by
              simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one] using hτ
            have hτz : τ = 0 := oneDimEquiv.injective (by simpa using hτ0)
            subst hτz
            exact ⟨fun _ ↦ oneDimEquiv.symm a, rfl, hasDerivAt_const 0 _,
              Filter.Eventually.of_forall fun _ ↦ hxfr⟩
      · have hgr : gradient ρ (oneDimEquiv.symm b) = oneDimEquiv.symm (-1) := by
          rw [hgrad]
          congr 1
          simp only [oneDimEquiv_symm_apply, PiLp.ofLp_single, Pi.single_eq_same, sub_self,
            zero_sub]
          field_simp [hba]
        rw [hgr]
        refine ⟨by rw [oneDimEquiv_norm]; simp, fun ν ↦ ?_⟩
        rw [TauCeti.PDE.hasInwardUnitNormalAt_iff]
        constructor
        · rintro ⟨_, hnorm, ⟨ε, hε, hray⟩, _⟩
          rw [oneDimEquiv_norm] at hnorm
          rcases abs_eq zero_le_one |>.mp hnorm with h1 | hm1
          · exfalso
            have hr := hray (min (ε / 2) 1) ⟨lt_min (half_pos hε) zero_lt_one,
              (min_le_left _ _).trans_lt (half_lt_self hε)⟩
            rw [hΩ_eq] at hr
            have hlt : 0 < min (ε / 2) 1 := lt_min (half_pos hε) zero_lt_one
            have hr2 : (oneDimEquiv.symm b + min (ε / 2) 1 • ν) 0 < b := hr.2
            simp only [PiLp.add_apply, PiLp.smul_apply, oneDimEquiv_symm_apply, PiLp.ofLp_single,
              Pi.single_eq_same, smul_eq_mul, h1, mul_one] at hr2
            linarith
          · exact oneDimEquiv.injective (by simpa using hm1)
        · rintro rfl
          refine ⟨hxfr, by rw [oneDimEquiv_norm]; simp, ⟨b - a, sub_pos.mpr hab, fun r hr ↦ ?_⟩,
            fun τ hτ ↦ ?_⟩
          · rw [hΩ_eq]
            simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, oneDimEquiv_symm_apply,
              PiLp.ofLp_single, Pi.single_eq_same, smul_eq_mul, mul_neg_one]
            exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
          · have hτ0 : τ 0 = 0 := by
              simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one] using hτ
            have hτz : τ = 0 := oneDimEquiv.injective (by simpa using hτ0)
            subst hτz
            exact ⟨fun _ ↦ oneDimEquiv.symm b, rfl, hasDerivAt_const 0 _,
              Filter.Eventually.of_forall fun _ ↦ hxfr⟩
  · exact TauCeti.PDE.exists_globalSmoothDefiningFunction hN2 hΩ.isSmoothBoundedDomain

private lemma dirac_eq_hausdorffMeasure_zero_restrict {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (x : X) :
    (μHE[0] : Measure X).restrict {x} = Measure.dirac x := by
  ext s hs
  rw [Measure.euclideanHausdorffMeasure_zero, Measure.restrict_apply hs]
  by_cases hx : x ∈ s
  · have hinter : s ∩ {x} = {x} := inter_eq_right.mpr (singleton_subset_iff.mpr hx)
    rw [hinter, Measure.hausdorffMeasure_zero_singleton, Measure.dirac_apply' x hs,
      indicator_of_mem hx, Pi.one_apply]
  · have hinter : s ∩ {x} = ∅ := inter_singleton_eq_empty.mpr hx
    rw [hinter, measure_empty, Measure.dirac_apply' x hs, indicator_of_notMem hx]

private lemma greenFirstIdentity_oneDim {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin 1) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {u v : EuclideanSpace ℝ (Fin 1) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) :
    ∫ x in Ω, Laplacian.laplacian u x * v x =
      -(∫ x in Ω, ⟪gradient u x, gradient v x⟫_ℝ) +
        ∫ x, v x * outwardNormalDeriv ρ u x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  obtain ⟨a, b, hab, hΩ_eq⟩ := exists_Ioo_of_isSmoothConnectedDomain_oneDim hΩ
  have hcl : closure Ω = {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} := by
    have hpre : Ω = oneDimEquiv.toHomeomorph ⁻¹' Ioo a b := hΩ_eq
    rw [hpre, ← oneDimEquiv.toHomeomorph.preimage_closure, closure_Ioo hab.ne]
    rfl
  have hfr : frontier Ω = {oneDimEquiv.symm a, oneDimEquiv.symm b} := by
    rw [frontier_eq_closure_inter_closure, hcl]
    have hcomp_cl : closure Ωᶜ = {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ a ∨ b ≤ x 0} := by
      have hpre : Ωᶜ = oneDimEquiv.toHomeomorph ⁻¹' (Ioo a b)ᶜ := by rw [hΩ_eq]; rfl
      rw [hpre, ← oneDimEquiv.toHomeomorph.preimage_closure]
      have hc : (Ioo a b)ᶜ = Iic a ∪ Ici b := by
        ext t
        simp only [mem_compl_iff, mem_Ioo, mem_union, mem_Iic, mem_Ici]
        exact ⟨fun h ↦ (le_or_gt t a).imp_right fun ha ↦ not_lt.mp fun hb ↦ h ⟨ha, hb⟩,
          fun h ⟨ha, hb⟩ ↦ h.elim (fun h1 ↦ h1.not_gt ha) (fun h2 ↦ h2.not_gt hb)⟩
      rw [hc, closure_union, closure_Iic, closure_Ici]
      ext x; simp [oneDimEquiv_apply]
    rw [hcomp_cl]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨ha1, hb1⟩, ha2 | hb2⟩
      · left; exact oneDimEquiv.injective (by simp; linarith)
      · right; exact oneDimEquiv.injective (by simp; linarith)
    · rintro (rfl | rfl)
      · exact ⟨⟨le_rfl, hab.le⟩, Or.inl (by simp)⟩
      · exact ⟨⟨hab.le, le_rfl⟩, Or.inr (by simp)⟩
  have hgrad_1d : ∀ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (t : ℝ),
      DifferentiableAt ℝ f (oneDimEquiv.symm t) →
      gradient f (oneDimEquiv.symm t) = oneDimEquiv.symm (deriv (f ∘ oneDimEquiv.symm) t) := by
    intro f t hf
    have hderiv : deriv (f ∘ oneDimEquiv.symm) t =
        fderiv ℝ f (oneDimEquiv.symm t) (oneDimEquiv.symm 1) := by
      have hcomp := hf.hasFDerivAt.comp t oneDimEquiv.symm.hasFDerivAt
      simpa using hcomp.hasDerivAt.deriv
    have hg : HasGradientAt f (oneDimEquiv.symm (deriv (f ∘ oneDimEquiv.symm) t))
        (oneDimEquiv.symm t) := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hf.hasFDerivAt using 1
      rw [hderiv]
      ext v
      have hv : v = v 0 • oneDimEquiv.symm 1 := by
        ext i; fin_cases i; simp [oneDimEquiv_symm_apply]
      nth_rw 2 [hv]
      rw [map_smul, smul_eq_mul]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact hg.gradient
  have hlap_1d : ∀ t : ℝ,
      Laplacian.laplacian u (oneDimEquiv.symm t) = deriv (deriv (u ∘ oneDimEquiv.symm)) t := by
    intro t
    have hud : DifferentiableAt ℝ (fderiv ℝ u) (oneDimEquiv.symm t) :=
      (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (oneDimEquiv.symm t)
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 1) ℝ) hud,
      Fin.sum_univ_one]
    have hb0 : EuclideanSpace.basisFun (Fin 1) ℝ 0 = oneDimEquiv.symm 1 := by
      ext i; fin_cases i; simp [oneDimEquiv_symm_apply]
    rw [hb0]
    let g₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ fderiv ℝ u y (oneDimEquiv.symm 1)
    have heq : deriv (u ∘ oneDimEquiv.symm) = g₁ ∘ oneDimEquiv.symm := by
      ext s
      have hs := ((hu.differentiable (by norm_num) (oneDimEquiv.symm s)).hasFDerivAt.comp s
        oneDimEquiv.symm.hasFDerivAt).hasDerivAt.deriv
      simpa [g₁] using hs
    rw [heq]
    have hg₁ : DifferentiableAt ℝ g₁ (oneDimEquiv.symm t) :=
      (ContinuousLinearMap.apply ℝ ℝ (oneDimEquiv.symm 1)).differentiableAt.comp
        (oneDimEquiv.symm t) hud
    have hcomp := (hg₁.hasFDerivAt.comp t oneDimEquiv.symm.hasFDerivAt).hasDerivAt.deriv
    simpa [g₁] using hcomp.symm
  let r : ℝ → ℝ := ρ ∘ oneDimEquiv.symm
  have hr_cd : ContDiff ℝ ∞ r := hρ_cd.comp oneDimEquiv.symm.contDiff
  have hra : r a = 0 := hρ_zero (oneDimEquiv.symm a) (hfr ▸ mem_insert _ _)
  have hrb : r b = 0 :=
    hρ_zero (oneDimEquiv.symm b) (hfr ▸ mem_insert_of_mem _ (mem_singleton _))
  have hr'a : deriv r a = 1 := by
    have hnonneg : 0 ≤ deriv r a := by
      have htend : Tendsto (fun t ↦ (r t - r a) / (t - a)) (𝓝[>] a) (𝓝 (deriv r a)) := by
        have hslope := hasDerivAt_iff_tendsto_slope.mp
          (hr_cd.differentiable (by simp) a).hasDerivAt
        have hslope_eq : (fun t ↦ (r t - r a) / (t - a)) = slope r a :=
          funext fun t ↦ (slope_def_field r a t).symm
        rw [hslope_eq]
        exact hslope.mono_left (nhdsWithin_mono a (s := Ioi a) (t := {a}ᶜ) fun _ ht ↦ ht.ne')
      have hev : ∀ᶠ t in 𝓝[>] a, 0 ≤ (r t - r a) / (t - a) := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT hab]
        refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
        rw [hra, sub_zero]
        have htΩ : oneDimEquiv.symm t ∈ Ω := by rw [hΩ_eq]; simpa using ht
        exact div_nonneg (hρ_pos _ htΩ).le (sub_pos.mpr ht.1).le
      exact ge_of_tendsto htend hev
    have habs : |deriv r a| = 1 := by
      have hg := hgrad_1d ρ a (hρ_cd.differentiable (by simp) _)
      have hn := hρ_norm (oneDimEquiv.symm a) (hfr ▸ mem_insert _ _)
      rw [hg, oneDimEquiv_norm] at hn
      simpa [r] using hn
    rcases abs_eq zero_le_one |>.mp habs with h1 | hm1
    · exact h1
    · linarith
  have hr'b : deriv r b = -1 := by
    have hnonpos : deriv r b ≤ 0 := by
      have htend : Tendsto (fun t ↦ (r t - r b) / (t - b)) (𝓝[<] b) (𝓝 (deriv r b)) := by
        have hslope := hasDerivAt_iff_tendsto_slope.mp
          (hr_cd.differentiable (by simp) b).hasDerivAt
        have hslope_eq : (fun t ↦ (r t - r b) / (t - b)) = slope r b :=
          funext fun t ↦ (slope_def_field r b t).symm
        rw [hslope_eq]
        exact hslope.mono_left (nhdsWithin_mono b (s := Iio b) (t := {b}ᶜ) fun _ ht ↦ ht.ne)
      have hev : ∀ᶠ t in 𝓝[<] b, (r t - r b) / (t - b) ≤ 0 := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT hab]
        refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
        rw [hrb, sub_zero]
        have htΩ : oneDimEquiv.symm t ∈ Ω := by rw [hΩ_eq]; simpa using ht
        exact div_nonpos_of_nonneg_of_nonpos (hρ_pos _ htΩ).le (sub_neg.mpr ht.2).le
      exact le_of_tendsto htend hev
    have habs : |deriv r b| = 1 := by
      have hg := hgrad_1d ρ b (hρ_cd.differentiable (by simp) _)
      have hn := hρ_norm (oneDimEquiv.symm b)
        (hfr ▸ mem_insert_of_mem _ (mem_singleton _))
      rw [hg, oneDimEquiv_norm] at hn
      simpa [r] using hn
    rcases abs_eq zero_le_one |>.mp habs with h1 | hm1
    · linarith
    · exact hm1
  have hsurf : (∫ x, v x * outwardNormalDeriv ρ u x ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      v (oneDimEquiv.symm a) * outwardNormalDeriv ρ u (oneDimEquiv.symm a) +
        v (oneDimEquiv.symm b) * outwardNormalDeriv ρ u (oneDimEquiv.symm b) := by
    have hdisj : Disjoint ({oneDimEquiv.symm a} : Set (EuclideanSpace ℝ (Fin 1)))
        {oneDimEquiv.symm b} :=
      disjoint_singleton.mpr (fun h ↦ hab.ne (oneDimEquiv.symm.injective h))
    rw [TauCeti.PDE.surfaceMeasure_def, Nat.sub_self, hfr,
      show ({oneDimEquiv.symm a, oneDimEquiv.symm b} : Set (EuclideanSpace ℝ (Fin 1))) =
        {oneDimEquiv.symm a} ∪ {oneDimEquiv.symm b} from rfl,
      Measure.restrict_union hdisj (measurableSet_singleton _),
      dirac_eq_hausdorffMeasure_zero_restrict, dirac_eq_hausdorffMeasure_zero_restrict]
    rw [integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
      integral_dirac, integral_dirac]
  let u₁ : ℝ → ℝ := u ∘ oneDimEquiv.symm
  let v₁ : ℝ → ℝ := v ∘ oneDimEquiv.symm
  have hu₁_cd : ContDiff ℝ 2 u₁ := hu.comp oneDimEquiv.symm.contDiff
  have hv₁_cd : ContDiff ℝ 1 v₁ := hv.comp oneDimEquiv.symm.contDiff
  have hu₁'_diff : Differentiable ℝ (deriv u₁) := by
    simpa only [iteratedDeriv_one] using hu₁_cd.differentiable_iteratedDeriv 1 (by norm_num)
  have hu₁''_cont : Continuous (deriv (deriv u₁)) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hu₁_cd.continuous_iteratedDeriv' 2
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := deriv u₁) (v := v₁) (u' := deriv (deriv u₁)) (v' := deriv v₁) (a := a) (b := b)
    (fun t _ ↦ (hu₁'_diff t).hasDerivAt)
    (fun t _ ↦ (hv₁_cd.differentiable (by norm_num) t).hasDerivAt)
    (hu₁''_cont.intervalIntegrable a b)
    ((hv₁_cd.continuous_deriv (by norm_num)).intervalIntegrable a b)
  have hvol1 : (∫ x in Ω, Laplacian.laplacian u x * v x) =
      ∫ t in a..b, deriv (deriv u₁) t * v₁ t := by
    have hpre : Ω = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ⁻¹' Ioo a b := hΩ_eq
    rw [hpre, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ Laplacian.laplacian u x * v x) =
        fun x ↦ deriv (deriv u₁) (x 0) * v₁ (x 0) := by
      ext x
      have hx : oneDimEquiv.symm (x 0) = x := oneDimEquiv.left_inv x
      rw [← hlap_1d (x 0), hx]
      simp only [v₁, Function.comp_apply, hx]
    rw [hfun]
    exact TauCeti.setIntegral_comp_euclideanSpace_proj_preimage
      (fun t ↦ deriv (deriv u₁) t * v₁ t) (Ioo a b) 0
  have hvol2 : (∫ x in Ω, ⟪gradient u x, gradient v x⟫_ℝ) =
      ∫ t in a..b, deriv u₁ t * deriv v₁ t := by
    have hpre : Ω = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ⁻¹' Ioo a b := hΩ_eq
    rw [hpre, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪gradient u x, gradient v x⟫_ℝ) =
        fun x ↦ deriv u₁ (x 0) * deriv v₁ (x 0) := by
      ext x
      have hx : oneDimEquiv.symm (x 0) = x := oneDimEquiv.left_inv x
      have hgu := hgrad_1d u (x 0) (hu.differentiable (by norm_num) _)
      have hgv := hgrad_1d v (x 0) (hv.differentiable (by norm_num) _)
      rw [hx] at hgu hgv
      rw [hgu, hgv]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, oneDimEquiv_symm_apply,
        PiLp.ofLp_single, star_trivial, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Pi.single_eq_same]
      exact mul_comm _ _
    rw [hfun]
    exact TauCeti.setIntegral_comp_euclideanSpace_proj_preimage
      (fun t ↦ deriv u₁ t * deriv v₁ t) (Ioo a b) 0
  have ha_val : outwardNormalDeriv ρ u (oneDimEquiv.symm a) = -deriv u₁ a := by
    rw [outwardNormalDeriv_eq_neg_inner_gradient,
      hgrad_1d u a (hu.differentiable (by norm_num) _),
      hgrad_1d ρ a (hρ_cd.differentiable (by simp) _)]
    change -(⟪oneDimEquiv.symm (deriv u₁ a), oneDimEquiv.symm (deriv r a)⟫_ℝ) = -deriv u₁ a
    rw [hr'a]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hb_val : outwardNormalDeriv ρ u (oneDimEquiv.symm b) = deriv u₁ b := by
    rw [outwardNormalDeriv_eq_neg_inner_gradient,
      hgrad_1d u b (hu.differentiable (by norm_num) _),
      hgrad_1d ρ b (hρ_cd.differentiable (by simp) _)]
    change -(⟪oneDimEquiv.symm (deriv u₁ b), oneDimEquiv.symm (deriv r b)⟫_ℝ) = deriv u₁ b
    rw [hr'b]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [hvol1, hvol2, hsurf, ha_val, hb_val, hibp]
  simp only [v₁, Function.comp_apply]
  ring

private lemma greenFirstIdentity_allDim {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {u v : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) :
    ∫ x in Ω, Laplacian.laplacian u x * v x =
      -(∫ x in Ω, ⟪gradient u x, gradient v x⟫_ℝ) +
        ∫ x, v x * outwardNormalDeriv ρ u x ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · exact greenFirstIdentity_oneDim hΩ hρ_cd hρ_pos hρ_zero hρ_norm hu hv
  · rw [TauCeti.PDE.greenFirstIdentity hN2 hΩ.isSmoothBoundedDomain hρ_cd hρ_pos hρ_zero
      hρ_norm hu hv, sub_eq_add_neg]
    congr 1
    rw [← integral_neg (μ := TauCeti.PDE.surfaceMeasure Ω)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [outwardNormalDeriv_eq_neg_inner_gradient, mul_neg]

private lemma integrable_surfaceMeasure_of_continuous {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : Continuous f) :
    Integrable f (TauCeti.PDE.surfaceMeasure Ω) := by
  have hfin : IsFiniteMeasure (TauCeti.PDE.surfaceMeasure Ω) :=
    ⟨surfaceMeasure_lt_top_allDim hN hΩ⟩
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨C, hC⟩ := hfr_cpt.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
  exact hC x hx

/-- **Green's Second Identity on Smooth Connected Domains (`N ≥ 1`)**: for `u, v ∈ C²(ℝ^N)`,
`∫_Ω ((Δu) v - u (Δv)) = ∫_{∂Ω} ((∂_ν u) v - u (∂_ν v)) dσ`. -/
theorem greenSecondIdentity_allDim {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {u v : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    ∫ x in Ω, (Laplacian.laplacian u x * v x - u x * Laplacian.laplacian v x) =
      ∫ x, (outwardNormalDeriv ρ u x * v x - u x * outwardNormalDeriv ρ v x)
        ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  have h1 := greenFirstIdentity_allDim hN hΩ hρ_cd hρ_pos hρ_zero hρ_norm hu
    (hv.of_le (by norm_num))
  have h2 := greenFirstIdentity_allDim hN hΩ hρ_cd hρ_pos hρ_zero hρ_norm hv
    (hu.of_le (by norm_num))
  have hcl := hΩ.isSmoothBoundedDomain.isCompact_closure
  have hi1 : IntegrableOn (fun x ↦ Laplacian.laplacian u x * v x) Ω :=
    ((hu.continuous_laplacian.mul hv.continuous).continuousOn.integrableOn_compact hcl).mono_set
      subset_closure
  have hi2 : IntegrableOn (fun x ↦ u x * Laplacian.laplacian v x) Ω :=
    ((hu.continuous.mul hv.continuous_laplacian).continuousOn.integrableOn_compact hcl).mono_set
      subset_closure
  have hs1 : Integrable (fun x ↦ outwardNormalDeriv ρ u x * v x) (TauCeti.PDE.surfaceMeasure Ω) :=
    integrable_surfaceMeasure_of_continuous hN hΩ.isSmoothBoundedDomain
      (((hu.continuous_gradient (by norm_num)).inner
        (hρ_cd.continuous_gradient (by simp)).neg).mul hv.continuous)
  have hs2 : Integrable (fun x ↦ u x * outwardNormalDeriv ρ v x) (TauCeti.PDE.surfaceMeasure Ω) :=
    integrable_surfaceMeasure_of_continuous hN hΩ.isSmoothBoundedDomain
      (hu.continuous.mul ((hv.continuous_gradient (by norm_num)).inner
        (hρ_cd.continuous_gradient (by simp)).neg))
  have hinner : (∫ x in Ω, ⟪gradient u x, gradient v x⟫_ℝ) =
      ∫ x in Ω, ⟪gradient v x, gradient u x⟫_ℝ :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ real_inner_comm _ _
  have hvol_sub : (∫ x in Ω, (Laplacian.laplacian u x * v x - u x * Laplacian.laplacian v x)) =
      (∫ x in Ω, Laplacian.laplacian u x * v x) - (∫ x in Ω, u x * Laplacian.laplacian v x) :=
    integral_sub hi1 hi2
  have hvu_comm : (∫ x in Ω, u x * Laplacian.laplacian v x) =
      ∫ x in Ω, Laplacian.laplacian v x * u x :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ mul_comm _ _
  have hsurf_sub : (∫ x, (outwardNormalDeriv ρ u x * v x - u x * outwardNormalDeriv ρ v x)
        ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      (∫ x, outwardNormalDeriv ρ u x * v x ∂(TauCeti.PDE.surfaceMeasure Ω)) -
        (∫ x, u x * outwardNormalDeriv ρ v x ∂(TauCeti.PDE.surfaceMeasure Ω)) :=
    integral_sub hs1 hs2
  have hsurf_comm : (∫ x, outwardNormalDeriv ρ u x * v x ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      ∫ x, v x * outwardNormalDeriv ρ u x ∂(TauCeti.PDE.surfaceMeasure Ω) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  linarith

/-- **Green's Second Identity with Homogeneous Dirichlet Adjoint Boundary Data (`N ≥ 1`)**:
if `w = 0` on `frontier Ω`, then `∫_Ω ((Δu) w - u (Δw)) = -∫_{∂Ω} u (∂_ν w) dσ`. -/
theorem greenSecondIdentity_of_eq_zero_frontier_allDim {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hρ_zero : ∀ x ∈ frontier Ω, ρ x = 0)
    (hρ_norm : ∀ x ∈ frontier Ω, ‖gradient ρ x‖ = 1)
    {u w : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 2 w)
    (hw_zero : ∀ x ∈ frontier Ω, w x = 0) :
    ∫ x in Ω, (Laplacian.laplacian u x * w x - u x * Laplacian.laplacian w x) =
      -(∫ x, u x * outwardNormalDeriv ρ w x ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
  rw [greenSecondIdentity_allDim hN hΩ hρ_cd hρ_pos hρ_zero hρ_norm hu hw, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
  rw [hw_zero x hx, mul_zero, zero_sub]

/-- Splitting a boundary surface integral across a measurable disjoint boundary partition
`frontier Ω = Γ₁ ∪ Γ₂`. -/
theorem integral_surfaceMeasure_boundaryPartition {N : ℕ}
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin N))}
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : Integrable f (TauCeti.PDE.surfaceMeasure Ω)) :
    (∫ x, f x ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      (∫ x in Γ₁, f x ∂(TauCeti.PDE.surfaceMeasure Ω)) +
        (∫ x in Γ₂, f x ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
  let σ := TauCeti.PDE.surfaceMeasure Ω
  have hσ_eq : σ = σ.restrict Γ₁ + σ.restrict Γ₂ := by
    have h1 : σ = σ.restrict (frontier Ω) := by
      simp [σ, TauCeti.PDE.surfaceMeasure_def, Measure.restrict_restrict_of_subset subset_rfl]
    nth_rw 1 [h1]
    rw [hpart.2.2.1, Measure.restrict_union hpart.2.2.2 hpart.2.1]
  change (∫ x, f x ∂σ) = (∫ x in Γ₁, f x ∂σ) + (∫ x in Γ₂, f x ∂σ)
  nth_rw 1 [hσ_eq]
  exact integral_add_measure hf.restrict hf.restrict

/-- Boundary control simplification under a partition `frontier Ω = Γ₁ ∪ Γ₂` where `u = g` on
`Γ₁` and `u = 0` on `Γ₂`. -/
theorem neg_integral_surfaceMeasure_boundaryControl {N : ℕ}
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin N))}
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂)
    {ρ u g w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu1 : ∀ x ∈ Γ₁, u x = g x) (hu2 : ∀ x ∈ Γ₂, u x = 0)
    (hint : Integrable (fun x ↦ u x * outwardNormalDeriv ρ w x)
      (TauCeti.PDE.surfaceMeasure Ω)) :
    -(∫ x, u x * outwardNormalDeriv ρ w x ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      -(∫ x in Γ₁, g x * outwardNormalDeriv ρ w x ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
  rw [integral_surfaceMeasure_boundaryPartition hpart hint]
  have h1 : (∫ x in Γ₁, u x * outwardNormalDeriv ρ w x ∂(TauCeti.PDE.surfaceMeasure Ω)) =
      ∫ x in Γ₁, g x * outwardNormalDeriv ρ w x ∂(TauCeti.PDE.surfaceMeasure Ω) :=
    setIntegral_congr_fun hpart.1 fun x hx ↦ by rw [hu1 x hx]
  have h2 : (∫ x in Γ₂, u x * outwardNormalDeriv ρ w x ∂(TauCeti.PDE.surfaceMeasure Ω)) = 0 := by
    have hz : (∫ x in Γ₂, u x * outwardNormalDeriv ρ w x ∂(TauCeti.PDE.surfaceMeasure Ω)) =
        ∫ _ in Γ₂, (0 : ℝ) ∂(TauCeti.PDE.surfaceMeasure Ω) :=
      setIntegral_congr_fun hpart.2.1 fun x hx ↦ by rw [hu2 x hx, zero_mul]
    rw [hz, integral_zero]
  rw [h1, h2, add_zero]

end PDE

end
