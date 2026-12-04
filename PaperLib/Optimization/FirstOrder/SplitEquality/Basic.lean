/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SmoothGauge
public import PaperLib.Optimization.MonotoneEquation.HalfspaceProjection
public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.MetricSpace.Contracting

import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Split Equality Problems, Product Projections, and Subgradient Half-Spaces

Reusable Hilbert-space infrastructure for split equality problems
(`PaperLib.Optimization.splitEqualitySet`), weak-convergence transfer on `L²` products
`WithLp 2 (H₁ × H₂)` and under continuous linear maps, projected fixed-point reformulation,
contraction-induced viscosity fixed points via Banach's fixed point theorem, and
subgradient-linearized affine half-spaces (`PaperLib.Optimization.affineHalfspace`).

## Main declarations

- **Weak convergence & Hilbert projection bridges (`PaperLib.Optimization`)**:
  `PaperLib.Optimization.tendsto_toWeakSpace_continuousLinearMap`,
  `PaperLib.Optimization.tendsto_toWeakSpace_prod_iff`,
  `PaperLib.Optimization.isWeaklyDemiclosedAtZero_hilbertProjection`.
- **Split equality solution set & fixed-point characterization (`PaperLib.Optimization`)**:
  `PaperLib.Optimization.splitEqualitySet`, `PaperLib.Optimization.splitEqualitySet_def`,
  `PaperLib.Optimization.mem_splitEqualitySet_iff`,
  `PaperLib.Optimization.isClosed_splitEqualitySet`,
  `PaperLib.Optimization.convex_splitEqualitySet`,
  `PaperLib.Optimization.mem_splitEqualitySet_iff_eq_sub_cqStep`,
  `PaperLib.Optimization.contractingWith_hilbertProjection_prod`,
  `PaperLib.Optimization.existsUnique_hilbertProjection_prod_fixedPt`.
- **Affine subgradient half-spaces (`PaperLib.Optimization`)**:
  `PaperLib.Optimization.affineHalfspace`, `PaperLib.Optimization.affineHalfspace_def`,
  `PaperLib.Optimization.mem_affineHalfspace_iff`,
  `PaperLib.Optimization.isClosed_affineHalfspace`,
  `PaperLib.Optimization.convex_affineHalfspace`,
  `PaperLib.Optimization.sublevel_subset_affineHalfspace_of_mem_subdifferential`,
  `PaperLib.Optimization.le_norm_mul_norm_sub_of_mem_affineHalfspace`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace PaperLib.Optimization

section WeakAndProjection

/-- Every continuous linear map `T : E →L[𝕜] F` preserves sequential weak convergence. -/
theorem tendsto_toWeakSpace_continuousLinearMap {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) {u : ℕ → E} {x : E}
    (hu : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x))) :
    Tendsto (fun n ↦ toWeakSpace 𝕜 F (T (u n))) atTop (𝓝 (toWeakSpace 𝕜 F (T x))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
  intro f
  simpa only [ContinuousLinearMap.comp_apply] using hu (f.comp T)

/-- Sequential weak convergence in the `L²` product `WithLp 2 (H₁ × H₂)` is equivalent to
componentwise sequential weak convergence in `H₁` and `H₂`. -/
theorem tendsto_toWeakSpace_prod_iff {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {x : ℕ → H₁} {y : ℕ → H₂} {xBar : H₁} {yBar : H₂} :
    Tendsto (fun n ↦ toWeakSpace ℝ (WithLp 2 (H₁ × H₂)) (WithLp.toLp 2 (x n, y n))) atTop
        (𝓝 (toWeakSpace ℝ (WithLp 2 (H₁ × H₂)) (WithLp.toLp 2 (xBar, yBar)))) ↔
      Tendsto (fun n ↦ toWeakSpace ℝ H₁ (x n)) atTop (𝓝 (toWeakSpace ℝ H₁ xBar)) ∧
        Tendsto (fun n ↦ toWeakSpace ℝ H₂ (y n)) atTop (𝓝 (toWeakSpace ℝ H₂ yBar)) := by
  constructor
  · intro h
    exact ⟨by simpa only [WithLp.fstL_apply, WithLp.toLp_fst] using
        tendsto_toWeakSpace_continuousLinearMap (WithLp.fstL 2 ℝ H₁ H₂) h,
      by simpa only [WithLp.sndL_apply, WithLp.toLp_snd] using
        tendsto_toWeakSpace_continuousLinearMap (WithLp.sndL 2 ℝ H₁ H₂) h⟩
  · rintro ⟨hx, hy⟩
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx hy ⊢
    intro f
    let inlL : H₁ →L[ℝ] WithLp 2 (H₁ × H₂) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm :
        H₁ × H₂ →L[ℝ] WithLp 2 (H₁ × H₂)).comp (ContinuousLinearMap.inl ℝ H₁ H₂)
    let inrL : H₂ →L[ℝ] WithLp 2 (H₁ × H₂) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm :
        H₁ × H₂ →L[ℝ] WithLp 2 (H₁ × H₂)).comp (ContinuousLinearMap.inr ℝ H₁ H₂)
    have hfst : Tendsto (fun n ↦ f (inlL (x n))) atTop (𝓝 (f (inlL xBar))) :=
      hx (f.comp inlL)
    have hsnd : Tendsto (fun n ↦ f (inrL (y n))) atTop (𝓝 (f (inrL yBar))) :=
      hy (f.comp inrL)
    have hdecomp_lim : WithLp.toLp 2 (xBar, yBar) = inlL xBar + inrL yBar := by
      apply (WithLp.equiv 2 (H₁ × H₂)).injective
      ext <;> simp [inlL, inrL]
    have hsum := hfst.add hsnd
    rw [← map_add, ← hdecomp_lim] at hsum
    refine hsum.congr' (Eventually.of_forall fun n ↦ ?_)
    have hdecomp : WithLp.toLp 2 (x n, y n) = inlL (x n) + inrL (y n) := by
      apply (WithLp.equiv 2 (H₁ × H₂)).injective
      ext <;> simp [inlL, inrL]
    rw [← map_add, ← hdecomp]

/-- The Hilbert metric projection onto any nonempty complete convex subset `K` of a real inner
product space is weakly demiclosed at `0` (`I - P_K` is demiclosed at `0`). -/
theorem isWeaklyDemiclosedAtZero_hilbertProjection {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K) :
    MonotoneOperator.IsWeaklyDemiclosedAtZero (GameTheory.hilbertProjection K hne hcomp hconv) :=
  (GameTheory.lipschitzWith_one_hilbertProjection K hne hcomp hconv).isWeaklyDemiclosedAtZero

end WeakAndProjection

section SplitEquality

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

/-- Solution set of the split equality problem
`Ω = {(x, y) ∈ C × Q | A x = B y}` embedded in the `L²` product `WithLp 2 (H₁ × H₂)`. -/
def splitEqualitySet (C : Set H₁) (Q : Set H₂) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) :
    Set (WithLp 2 (H₁ × H₂)) :=
  {p | p.fst ∈ C ∧ p.snd ∈ Q ∧ A p.fst = B p.snd}

/-- Definitional unfolding of `PaperLib.Optimization.splitEqualitySet`. -/
theorem splitEqualitySet_def (C : Set H₁) (Q : Set H₂) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) :
    splitEqualitySet C Q A B = {p | p.fst ∈ C ∧ p.snd ∈ Q ∧ A p.fst = B p.snd} := by
  rfl

/-- Membership characterization for `PaperLib.Optimization.splitEqualitySet`. -/
@[grind =]
theorem mem_splitEqualitySet_iff {C : Set H₁} {Q : Set H₂}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {p : WithLp 2 (H₁ × H₂)} :
    p ∈ splitEqualitySet C Q A B ↔ p.fst ∈ C ∧ p.snd ∈ Q ∧ A p.fst = B p.snd := by
  exact Iff.rfl

/-- The split equality solution set `splitEqualitySet C Q A B` is closed whenever `C` and `Q` are
closed. -/
theorem isClosed_splitEqualitySet {C : Set H₁} {Q : Set H₂}
    (hC : IsClosed C) (hQ : IsClosed Q) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) :
    IsClosed (splitEqualitySet C Q A B) := by
  have h1 : IsClosed {p : WithLp 2 (H₁ × H₂) | p.fst ∈ C} :=
    hC.preimage (WithLp.fstL 2 ℝ H₁ H₂).continuous
  have h2 : IsClosed {p : WithLp 2 (H₁ × H₂) | p.snd ∈ Q} :=
    hQ.preimage (WithLp.sndL 2 ℝ H₁ H₂).continuous
  have h3 : IsClosed {p : WithLp 2 (H₁ × H₂) | A p.fst = B p.snd} :=
    isClosed_eq (A.continuous.comp (WithLp.fstL 2 ℝ H₁ H₂).continuous)
      (B.continuous.comp (WithLp.sndL 2 ℝ H₁ H₂).continuous)
  exact h1.inter (h2.inter h3)

/-- The split equality solution set `splitEqualitySet C Q A B` is convex whenever `C` and `Q` are
convex. -/
theorem convex_splitEqualitySet {C : Set H₁} {Q : Set H₂}
    (hC : Convex ℝ C) (hQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) :
    Convex ℝ (splitEqualitySet C Q A B) := by
  rintro p hp q hq a b ha hb hab
  rw [mem_splitEqualitySet_iff] at hp hq ⊢
  refine ⟨hC hp.1 hq.1 ha hb hab, hQ hp.2.1 hq.2.1 ha hb hab, ?_⟩
  simp only [WithLp.add_fst, WithLp.smul_fst, WithLp.add_snd, WithLp.smul_snd, map_add, map_smul,
    hp.2.2, hq.2.2]

section CompleteSplitEquality

variable [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃]

/-- Fixed-point equivalence for the split equality problem: assuming `Ω = splitEqualitySet C Q A B`
is nonempty and `γ > 0`, a pair `(x, y)` lies in `Ω` if and only if it satisfies the CQ
fixed-point equations
`x = x - γ • ((x - P_C x) + A* (A x - B y))` and
`y = y - γ • ((y - P_Q y) - B* (A x - B y))`. -/
theorem mem_splitEqualitySet_iff_eq_sub_cqStep {C : Set H₁} {Q : Set H₂}
    (hCne : C.Nonempty) (hCc : IsClosed C) (hCconv : Convex ℝ C)
    (hQne : Q.Nonempty) (hQc : IsClosed Q) (hQconv : Convex ℝ Q)
    (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃)
    (hΩ : (splitEqualitySet C Q A B).Nonempty) {γ : ℝ} (hγ : 0 < γ) (x : H₁) (y : H₂) :
    WithLp.toLp 2 (x, y) ∈ splitEqualitySet C Q A B ↔
      x = x - γ • ((x - GameTheory.hilbertProjection C hCne hCc.isComplete hCconv x) +
        A.adjoint (A x - B y)) ∧
      y = y - γ • ((y - GameTheory.hilbertProjection Q hQne hQc.isComplete hQconv y) -
        B.adjoint (A x - B y)) := by
  set pC := GameTheory.hilbertProjection C hCne hCc.isComplete hCconv
  set pQ := GameTheory.hilbertProjection Q hQne hQc.isComplete hQconv
  constructor
  · intro hxy
    rw [mem_splitEqualitySet_iff] at hxy
    rcases hxy with ⟨hxC, hyQ, hAB⟩
    simp only [WithLp.toLp_fst, WithLp.toLp_snd] at hxC hyQ hAB
    have hpCx : pC x = x := GameTheory.hilbertProjection_eq_self hCne hCc.isComplete hCconv hxC
    have hpQy : pQ y = y := GameTheory.hilbertProjection_eq_self hQne hQc.isComplete hQconv hyQ
    simp only [hpCx, hpQy, hAB, sub_self, map_zero, add_zero, sub_zero, smul_zero, and_self]
  · rintro ⟨hx_eq, hy_eq⟩
    have hx_zero : (x - pC x) + A.adjoint (A x - B y) = 0 := by
      have hsmul : γ • ((x - pC x) + A.adjoint (A x - B y)) = 0 := by
        have h := congrArg (fun z ↦ x - z) hx_eq
        simpa only [sub_self, sub_sub_cancel] using h.symm
      exact (smul_eq_zero.mp hsmul).resolve_left hγ.ne'
    have hy_zero : (y - pQ y) - B.adjoint (A x - B y) = 0 := by
      have hsmul : γ • ((y - pQ y) - B.adjoint (A x - B y)) = 0 := by
        have h := congrArg (fun z ↦ y - z) hy_eq
        simpa only [sub_self, sub_sub_cancel] using h.symm
      exact (smul_eq_zero.mp hsmul).resolve_left hγ.ne'
    obtain ⟨w, hw⟩ := hΩ
    rw [mem_splitEqualitySet_iff] at hw
    rcases hw with ⟨hw1, hw2, hwAB⟩
    have hvi_x : ⟪x - pC x, pC x - w.fst⟫_ℝ ≥ 0 := by
      have h := GameTheory.inner_hilbertProjection_le_zero hCne hCc.isComplete hCconv x hw1
      rw [show w.fst - pC x = -(pC x - w.fst) by abel, inner_neg_right] at h
      linarith
    have hvi_y : ⟪y - pQ y, pQ y - w.snd⟫_ℝ ≥ 0 := by
      have h := GameTheory.inner_hilbertProjection_le_zero hQne hQc.isComplete hQconv y hw2
      rw [show w.snd - pQ y = -(pQ y - w.snd) by abel, inner_neg_right] at h
      linarith
    have h1 : ‖x - pC x‖ ^ 2 + ⟪A x - B y, A x - A w.fst⟫_ℝ ≤ 0 := by
      have h0 : ⟪(x - pC x) + A.adjoint (A x - B y), x - w.fst⟫_ℝ = 0 := by
        rw [hx_zero, inner_zero_left]
      have hsplit : x - w.fst = (x - pC x) + (pC x - w.fst) := by abel
      rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left] at h0
      have hleft : ⟪x - pC x, x - w.fst⟫_ℝ = ‖x - pC x‖ ^ 2 + ⟪x - pC x, pC x - w.fst⟫_ℝ := by
        conv_lhs => rw [hsplit]
        rw [inner_add_right, real_inner_self_eq_norm_sq]
      rw [hleft, map_sub] at h0
      linarith
    have h2 : ‖y - pQ y‖ ^ 2 - ⟪A x - B y, B y - B w.snd⟫_ℝ ≤ 0 := by
      have h0 : ⟪(y - pQ y) - B.adjoint (A x - B y), y - w.snd⟫_ℝ = 0 := by
        rw [hy_zero, inner_zero_left]
      have hsplit : y - w.snd = (y - pQ y) + (pQ y - w.snd) := by abel
      rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left] at h0
      have hleft : ⟪y - pQ y, y - w.snd⟫_ℝ = ‖y - pQ y‖ ^ 2 + ⟪y - pQ y, pQ y - w.snd⟫_ℝ := by
        conv_lhs => rw [hsplit]
        rw [inner_add_right, real_inner_self_eq_norm_sq]
      rw [hleft, map_sub] at h0
      linarith
    have hsum : ‖x - pC x‖ ^ 2 + ‖y - pQ y‖ ^ 2 + ‖A x - B y‖ ^ 2 ≤ 0 := by
      have hAB_diff : (A x - A w.fst) - (B y - B w.snd) = A x - B y := by
        rw [hwAB]
        abel
      have hin_diff : ⟪A x - B y, A x - A w.fst⟫_ℝ - ⟪A x - B y, B y - B w.snd⟫_ℝ =
          ‖A x - B y‖ ^ 2 := by
        rw [← inner_sub_right, hAB_diff, real_inner_self_eq_norm_sq]
      linarith
    have hx_pC : x = pC x := by
      have hle : ‖x - pC x‖ ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg ‖y - pQ y‖, sq_nonneg ‖A x - B y‖]
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (x - pC x)]))
    have hy_pQ : y = pQ y := by
      have hle : ‖y - pQ y‖ ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg ‖x - pC x‖, sq_nonneg ‖A x - B y‖]
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (y - pQ y)]))
    have hAB_eq : A x = B y := by
      have hle : ‖A x - B y‖ ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg ‖x - pC x‖, sq_nonneg ‖y - pQ y‖]
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (A x - B y)]))
    rw [mem_splitEqualitySet_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [WithLp.toLp_fst, hx_pC]
      exact GameTheory.hilbertProjection_mem C hCne hCc.isComplete hCconv x
    · rw [WithLp.toLp_snd, hy_pQ]
      exact GameTheory.hilbertProjection_mem Q hQne hQc.isComplete hQconv y
    · simpa only [WithLp.toLp_fst, WithLp.toLp_snd] using hAB_eq

/-- Given contractions `f : H₁ → H₁` (`LipschitzWith c₁ f`, `c₁ < 1`) and `g : H₂ → H₂`
(`LipschitzWith c₂ g`, `c₂ < 1`), the projected map
`p ↦ P_Ω (f p.fst, g p.snd)` is a `max c₁ c₂`-contraction on `WithLp 2 (H₁ × H₂)`. -/
theorem contractingWith_hilbertProjection_prod {Ω : Set (WithLp 2 (H₁ × H₂))}
    (hΩne : Ω.Nonempty) (hΩc : IsClosed Ω) (hΩconv : Convex ℝ Ω)
    {f : H₁ → H₁} {g : H₂ → H₂} {c₁ c₂ : ℝ≥0}
    (hf : LipschitzWith c₁ f) (hg : LipschitzWith c₂ g) (hc₁ : c₁ < 1) (hc₂ : c₂ < 1) :
    ContractingWith (max c₁ c₂) (fun p : WithLp 2 (H₁ × H₂) ↦
      GameTheory.hilbertProjection Ω hΩne hΩc.isComplete hΩconv
        (WithLp.toLp 2 (f p.fst, g p.snd))) := by
  refine ⟨max_lt hc₁ hc₂, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  set P := GameTheory.hilbertProjection Ω hΩne hΩc.isComplete hΩconv
  have hP_lip : LipschitzWith 1 P :=
    GameTheory.lipschitzWith_one_hilbertProjection Ω hΩne hΩc.isComplete hΩconv
  have h1 := hP_lip.dist_le_mul
    (WithLp.toLp 2 (f p.fst, g p.snd)) (WithLp.toLp 2 (f q.fst, g q.snd))
  simp only [NNReal.coe_one, one_mul] at h1
  refine h1.trans ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖WithLp.toLp 2 (f p.fst, g p.snd) - WithLp.toLp 2 (f q.fst, g q.snd)‖ ^ 2 ≤
      ((max c₁ c₂ : ℝ≥0) * ‖p - q‖) ^ 2 := by
    have hsub : WithLp.toLp 2 (f p.fst, g p.snd) - WithLp.toLp 2 (f q.fst, g q.snd) =
        WithLp.toLp 2 (f p.fst - f q.fst, g p.snd - g q.snd) := rfl
    rw [hsub, WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    have hfx : ‖f p.fst - f q.fst‖ ≤ (max c₁ c₂ : ℝ≥0) * ‖p.fst - q.fst‖ := by
      have h := hf.dist_le_mul p.fst q.fst
      rw [dist_eq_norm, dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left c₁ c₂)
        (norm_nonneg _))
    have hgy : ‖g p.snd - g q.snd‖ ≤ (max c₁ c₂ : ℝ≥0) * ‖p.snd - q.snd‖ := by
      have h := hg.dist_le_mul p.snd q.snd
      rw [dist_eq_norm, dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right c₁ c₂)
        (norm_nonneg _))
    have hfx_sq : ‖f p.fst - f q.fst‖ ^ 2 ≤ ((max c₁ c₂ : ℝ≥0) : ℝ) ^ 2 * ‖p.fst - q.fst‖ ^ 2 := by
      have hp := pow_le_pow_left₀ (norm_nonneg _) hfx 2
      rwa [mul_pow] at hp
    have hgy_sq : ‖g p.snd - g q.snd‖ ^ 2 ≤ ((max c₁ c₂ : ℝ≥0) : ℝ) ^ 2 * ‖p.snd - q.snd‖ ^ 2 := by
      have hp := pow_le_pow_left₀ (norm_nonneg _) hgy 2
      rwa [mul_pow] at hp
    calc ‖f p.fst - f q.fst‖ ^ 2 + ‖g p.snd - g q.snd‖ ^ 2
        ≤ ((max c₁ c₂ : ℝ≥0) : ℝ) ^ 2 * ‖p.fst - q.fst‖ ^ 2 +
            ((max c₁ c₂ : ℝ≥0) : ℝ) ^ 2 * ‖p.snd - q.snd‖ ^ 2 := add_le_add hfx_sq hgy_sq
      _ = ((max c₁ c₂ : ℝ≥0) : ℝ) ^ 2 * (‖(p - q).fst‖ ^ 2 + ‖(p - q).snd‖ ^ 2) := by
          simp only [WithLp.sub_fst, WithLp.sub_snd]; ring
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))).2

/-- Existence and uniqueness of the viscosity projection fixed point
`(x*, y*) = P_Ω (f x*, g y*)` in `Ω`. -/
theorem existsUnique_hilbertProjection_prod_fixedPt {Ω : Set (WithLp 2 (H₁ × H₂))}
    (hΩne : Ω.Nonempty) (hΩc : IsClosed Ω) (hΩconv : Convex ℝ Ω)
    {f : H₁ → H₁} {g : H₂ → H₂} {c₁ c₂ : ℝ≥0}
    (hf : LipschitzWith c₁ f) (hg : LipschitzWith c₂ g) (hc₁ : c₁ < 1) (hc₂ : c₂ < 1) :
    ∃! p : WithLp 2 (H₁ × H₂), p ∈ Ω ∧
      p = GameTheory.hilbertProjection Ω hΩne hΩc.isComplete hΩconv
        (WithLp.toLp 2 (f p.fst, g p.snd)) := by
  have hcontr := contractingWith_hilbertProjection_prod hΩne hΩc hΩconv hf hg hc₁ hc₂
  let pStar := hcontr.fixedPoint _
  have hpStar_fix : GameTheory.hilbertProjection Ω hΩne hΩc.isComplete hΩconv
      (WithLp.toLp 2 (f pStar.fst, g pStar.snd)) = pStar := hcontr.fixedPoint_isFixedPt
  have hpStar_mem : pStar ∈ Ω := by
    rw [← hpStar_fix]
    exact GameTheory.hilbertProjection_mem Ω hΩne hΩc.isComplete hΩconv _
  refine ⟨pStar, ⟨hpStar_mem, hpStar_fix.symm⟩, fun q ⟨_, hq⟩ ↦ ?_⟩
  exact hcontr.fixedPoint_unique hq.symm

end CompleteSplitEquality

end SplitEquality

section AffineHalfspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Subgradient-linearized closed half-space `{x : E | c + ⟪ξ, x - x₀⟫_ℝ ≤ 0}` anchored at
`x₀` with value `c` and normal `ξ`. -/
def affineHalfspace (x₀ ξ : E) (c : ℝ) : Set E :=
  {x | c + ⟪ξ, x - x₀⟫_ℝ ≤ 0}

/-- Definitional unfolding of `PaperLib.Optimization.affineHalfspace`. -/
theorem affineHalfspace_def (x₀ ξ : E) (c : ℝ) :
    affineHalfspace x₀ ξ c = {x | c + ⟪ξ, x - x₀⟫_ℝ ≤ 0} := by
  rfl

/-- Membership characterization for `PaperLib.Optimization.affineHalfspace`. -/
@[simp, grind =]
theorem mem_affineHalfspace_iff {x₀ ξ : E} {c : ℝ} {x : E} :
    x ∈ affineHalfspace x₀ ξ c ↔ c + ⟪ξ, x - x₀⟫_ℝ ≤ 0 := by
  exact Iff.rfl

/-- Every affine half-space `affineHalfspace x₀ ξ c` is closed. -/
theorem isClosed_affineHalfspace (x₀ ξ : E) (c : ℝ) :
    IsClosed (affineHalfspace x₀ ξ c) :=
  isClosed_le
    (continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const)))
    continuous_const

/-- Every affine half-space `affineHalfspace x₀ ξ c` is convex. -/
theorem convex_affineHalfspace (x₀ ξ : E) (c : ℝ) :
    Convex ℝ (affineHalfspace x₀ ξ c) := by
  intro x hx y hy a b ha hb hab
  rw [mem_affineHalfspace_iff] at hx hy ⊢
  have hcomb : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
    calc a • x + b • y - x₀ = a • x + b • y - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
  rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  nlinarith

/-- If `ξ ∈ ∂f(x₀)`, then the nonpositive sublevel set `{x | f x ≤ 0}` is contained in
`affineHalfspace x₀ ξ (f x₀)`. -/
theorem sublevel_subset_affineHalfspace_of_mem_subdifferential {f : E → ℝ} {x₀ ξ : E}
    (hξ : ξ ∈ TauCeti.subdifferential (innerₗ E) (fun y ↦ (f y : EReal)) x₀) :
    {x : E | f x ≤ 0} ⊆ affineHalfspace x₀ ξ (f x₀) := by
  intro x hx
  rw [mem_affineHalfspace_iff]
  have hsub := (TauCeti.mem_subdifferential_innerₗ_coe_iff.mp hξ) x
  exact (hsub.trans hx)

/-- If `p ∈ affineHalfspace x₀ ξ c`, then `c ≤ ‖ξ‖ * ‖x₀ - p‖`. -/
theorem le_norm_mul_norm_sub_of_mem_affineHalfspace {x₀ ξ p : E} {c : ℝ}
    (hp : p ∈ affineHalfspace x₀ ξ c) :
    c ≤ ‖ξ‖ * ‖x₀ - p‖ := by
  rw [mem_affineHalfspace_iff] at hp
  have hcs : ⟪ξ, x₀ - p⟫_ℝ ≤ ‖ξ‖ * ‖x₀ - p‖ := real_inner_le_norm ξ (x₀ - p)
  rw [show x₀ - p = -(p - x₀) by abel, inner_neg_right, norm_neg, norm_sub_rev] at hcs
  linarith

end AffineHalfspace

section Witnesses

/-- Positive non-vacuity witness for `splitEqualitySet` and
`mem_splitEqualitySet_iff_eq_sub_cqStep`: on `EuclideanSpace ℝ (Fin 2)` with halfspaces
`C = {x | x 0 ≤ 1}`, `Q = {y | 0 ≤ y 1}`, and `A = B = id`, `(0, 0)` lies in `Ω`
and `existsUnique_hilbertProjection_prod_fixedPt` produces a unique viscosity fixed point. -/
private theorem splitEquality_pos_witness :
    let H := EuclideanSpace ℝ (Fin 2)
    let C : Set H := {x | x 0 ≤ 1}
    let Q : Set H := {y | 0 ≤ y 1}
    let A : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
    let B : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
    let Ω := splitEqualitySet C Q A B
    Ω.Nonempty ∧ IsClosed Ω ∧ Convex ℝ Ω ∧
      (∃! p : WithLp 2 (H × H), p ∈ Ω ∧
        p = GameTheory.hilbertProjection Ω
          ⟨WithLp.toLp 2 (0, 0), by simp [Ω, splitEqualitySet, C, Q, A, B]⟩
          (isClosed_splitEqualitySet (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const)
            (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)) A B).isComplete
          (convex_splitEqualitySet
            (fun x hx y hy a b ha hb _ ↦ by
              change a * x.ofLp 0 + b * y.ofLp 0 ≤ 1
              nlinarith [show x.ofLp 0 ≤ 1 from hx, show y.ofLp 0 ≤ 1 from hy])
            (fun x hx y hy a b ha hb _ ↦ by
              change 0 ≤ a * x.ofLp 1 + b * y.ofLp 1
              nlinarith [show 0 ≤ x.ofLp 1 from hx, show 0 ≤ y.ofLp 1 from hy]) A B)
          (WithLp.toLp 2 ((1 / 2 : ℝ) • p.fst, (1 / 2 : ℝ) • p.snd))) := by
  intro H C Q A B Ω
  have hC_closed : IsClosed C := isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const
  have hQ_closed : IsClosed Q := isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)
  have hC_conv : Convex ℝ C := fun x hx y hy a b ha hb hab ↦ by
    change a * x.ofLp 0 + b * y.ofLp 0 ≤ 1
    nlinarith [show x.ofLp 0 ≤ 1 from hx, show y.ofLp 0 ≤ 1 from hy]
  have hQ_conv : Convex ℝ Q := fun x hx y hy a b ha hb hab ↦ by
    change 0 ≤ a * x.ofLp 1 + b * y.ofLp 1
    nlinarith [show 0 ≤ x.ofLp 1 from hx, show 0 ≤ y.ofLp 1 from hy]
  have hΩne : Ω.Nonempty := ⟨WithLp.toLp 2 (0, 0), by simp [Ω, splitEqualitySet, C, Q, A, B]⟩
  have hΩc : IsClosed Ω := isClosed_splitEqualitySet hC_closed hQ_closed A B
  have hΩconv : Convex ℝ Ω := convex_splitEqualitySet hC_conv hQ_conv A B
  have hLip : LipschitzWith (1 / 2 : ℝ≥0) (fun x : H ↦ (1 / 2 : ℝ) • x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    norm_num
  refine ⟨hΩne, hΩc, hΩconv, ?_⟩
  simpa using existsUnique_hilbertProjection_prod_fixedPt hΩne hΩc hΩconv hLip hLip
    (by norm_num) (by norm_num)

/-- Sharpness witness for `0 < γ` in `mem_splitEqualitySet_iff_eq_sub_cqStep`: at `γ = 0`,
`1 = 1 - 0 • ...` holds trivially on `ℝ` with `C = {0}`, `Q = {0}`, `A = B = id`, even though
`(1, 1) ∉ splitEqualitySet {0} {0} id id`. -/
private theorem splitEquality_zero_step_sharpness :
    let C : Set ℝ := {0}
    let Q : Set ℝ := {0}
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let B : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) ∈ splitEqualitySet C Q A B) ∧
      ((1 : ℝ) = 1 - (0 : ℝ) • ((1 - 0) + A.adjoint (A 1 - B 1))) ∧
      WithLp.toLp 2 ((1 : ℝ), (1 : ℝ)) ∉ splitEqualitySet C Q A B := by
  refine ⟨by simp [splitEqualitySet], by simp, ?_⟩
  simp [splitEqualitySet]

end Witnesses

end PaperLib.Optimization
