module

public import PaperLib.NumericalAnalysis.SimplexSpline.SmoothingCofactor
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Pure Cross-Cut Spline Spaces and Dimension Formula

This module defines the pure cross-cut bivariate spline space `crossCutSplineSpace Ω ℓ d r` on a
planar domain `Ω` cut by `L` affine lines `ℓ : Fin L → (EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)` and
constructs the truncated-power synthesis map `crossCutMap`. Under the Chui--Wang pure cross-cut
hypotheses (`r < d`, `2 * d ≤ 3 * r + 1`, convex nonempty open `Ω`, pairwise linearly independent
line directions, and at most 3 lines concurrent at any point of `Ω`), `crossCutMap` is a linear
isomorphism `crossCutEquiv`, yielding the exact dimension formula
`finrank ℝ (crossCutSplineSpace Ω ℓ d r) = (d + 2).choose 2 + L * (d - r + 1).choose 2`.

## Main declarations

* `SimplexSpline.crossCutSplineSpace`, `SimplexSpline.mem_crossCutSplineSpace_iff`: the `ℝ`-linear
  subspace of `C^r` piecewise degree-`≤ d` polynomial splines on `Ω` relative to cross-cut lines.
* `SimplexSpline.crossCutMap`, `SimplexSpline.crossCutMap_def`, `SimplexSpline.crossCutMap_apply`:
  the truncated-power synthesis map `(p, q) ↦ p + ∑ i, q i * (ℓ i)_+^(r + 1)`.
* `SimplexSpline.crossCutMap_injective`, `SimplexSpline.crossCutMap_surjective`: injectivity and
  surjectivity of `crossCutMap` via smoothing cofactors and 2- and 3-line syzygy-freeness.
* `SimplexSpline.crossCutEquiv`, `SimplexSpline.crossCutEquiv_apply`,
  `SimplexSpline.finrank_crossCutSplineSpace`: linear equivalence and exact Chui--Wang dimension
  formula for pure cross-cut spline spaces.
* `SimplexSpline.exists_one_line_crossCut_witness`,
  `SimplexSpline.exists_three_concurrent_lines_crossCut_witness`: concrete nontrivial 1-line and
  3-concurrent-line witnesses verifying exact dimensions and non-polynomial splines.
-/

@[expose] public section

namespace SimplexSpline

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev Mv2 := MvPolynomial (Fin 2) ℝ

/-! ### 1. Pure Cross-Cut Spline Space and Truncated-Power Synthesis Map -/

/-- The pure cross-cut spline space `S_d^r(Ω, ℓ)` on a planar set `Ω` with lines `ℓ`.
Its elements are functions `f : Ω → ℝ` admitting a `C^r` extension `F` on `Ω` that agrees on
each open sign cell `{x ∈ Ω | ∀ i, (0 < ℓ i x ↔ s i = true) ∧ ℓ i x ≠ 0}` with a polynomial
in `polyFun2 d`. -/
noncomputable def crossCutSplineSpace (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    {L : ℕ} (ℓ : Fin L → (EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)) (d r : ℕ) :
    Submodule ℝ (Ω → ℝ) where
  carrier := {f : Ω → ℝ | ∃ F : EuclideanSpace ℝ (Fin 2) → ℝ,
    (∀ x : Ω, F x = f x) ∧ ContDiffOn ℝ r F Ω ∧
    ∀ s : Fin L → Bool, ∃ p ∈ polyFun2 d,
      ∀ x ∈ Ω, (∀ i : Fin L, (0 < ℓ i x ↔ s i = true) ∧ ℓ i x ≠ 0) → F x = p x}
  zero_mem' := ⟨0, fun _ ↦ rfl, contDiffOn_const,
    fun _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ _ ↦ rfl⟩⟩
  add_mem' := by
    rintro f g ⟨F, hFf, hFr, hFp⟩ ⟨G, hGg, hGr, hGp⟩
    refine ⟨F + G, fun x ↦ by simp [hFf x, hGg x], hFr.add hGr, fun s ↦ ?_⟩
    obtain ⟨p, hp, hFp'⟩ := hFp s; obtain ⟨q, hq, hGp'⟩ := hGp s
    exact ⟨p + q, Submodule.add_mem _ hp hq,
      fun x hx hs ↦ by simp [hFp' x hx hs, hGp' x hx hs]⟩
  smul_mem' := by
    rintro c f ⟨F, hFf, hFr, hFp⟩
    refine ⟨c • F, fun x ↦ by simp [hFf x], hFr.const_smul c, fun s ↦ ?_⟩
    obtain ⟨p, hp, hFp'⟩ := hFp s
    exact ⟨c • p, Submodule.smul_mem _ c hp, fun x hx hs ↦ by simp [hFp' x hx hs]⟩

theorem mem_crossCutSplineSpace_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {L : ℕ} {ℓ : Fin L → (EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)}
    {d r : ℕ} {f : Ω → ℝ} :
    f ∈ crossCutSplineSpace Ω ℓ d r ↔ ∃ F : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ x : Ω, F x = f x) ∧ ContDiffOn ℝ r F Ω ∧
      ∀ s : Fin L → Bool, ∃ p ∈ polyFun2 d,
        ∀ x ∈ Ω, (∀ i : Fin L, (0 < ℓ i x ↔ s i = true) ∧ ℓ i x ≠ 0) →
          F x = p x := Iff.rfl

/-- Truncated-power synthesis linear map sending `(p, q)` to
`x ↦ p x + ∑ i, q i x * posPow (r + 1) (ℓ i x)` in `crossCutSplineSpace Ω ℓ d r`. -/
noncomputable def crossCutMap (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    {L : ℕ} (ℓ : Fin L → (EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ))
    (d r : ℕ) (hdr : r < d) :
    polyFun2 d × (Fin L → polyFun2 (d - r - 1)) →ₗ[ℝ] crossCutSplineSpace Ω ℓ d r where
  toFun pq := ⟨fun x ↦
      pq.1.1 x.1 + ∑ i : Fin L, (pq.2 i).1 x.1 * posPow (r + 1) (ℓ i x.1), by
    refine ⟨fun x ↦ pq.1.1 x + ∑ i : Fin L, (pq.2 i).1 x * posPow (r + 1) (ℓ i x),
      fun _ ↦ rfl,
      ((contDiff_of_mem_polyFun2 pq.1.2).of_le le_top).contDiffOn.add
        (ContDiffOn.sum fun i _ ↦ (contDiff_mul_posPow_affine
          ((contDiff_of_mem_polyFun2 (pq.2 i).2).of_le le_top) (ℓ i)).contDiffOn),
      fun s ↦ ?_⟩
    choose Q hQmem hQeq using fun i : Fin L ↦ mem_polyFun2_iff.mp (pq.2 i).2
    obtain ⟨P, hPmem, hPeq⟩ := mem_polyFun2_iff.mp pq.1.2
    refine ⟨polyEval2 (P + ∑ i : Fin L,
        if s i = true then Q i * affineToMvPoly (ℓ i) ^ (r + 1) else 0),
      mem_polyFun2_iff.mpr ⟨_, Submodule.add_mem _ hPmem (Submodule.sum_mem _ fun i _ ↦ by
        by_cases hsi : s i = true
        · simp only [hsi, ↓reduceIte, MvPolynomial.mem_restrictTotalDegree]
          have h1 := (MvPolynomial.mem_restrictTotalDegree (Fin 2) (d - r - 1) (Q i)).mp (hQmem i)
          have h2 := (MvPolynomial.totalDegree_pow (affineToMvPoly (ℓ i)) (r + 1)).trans
            (Nat.mul_le_mul_left (r + 1) (totalDegree_affineToMvPoly_le (ℓ i)))
          exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
        · simp [hsi]), rfl⟩, fun x _ hs ↦ ?_⟩
    simp only [map_add, map_sum, Pi.add_apply, Finset.sum_apply, hPeq]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← hQeq i]
    by_cases hsi : s i = true
    · simp only [hsi, ↓reduceIte, posPow_of_nonneg ((hs i).1.mpr hsi).le, polyEval2_mul,
        polyEval2_pow, polyEval2_affineToMvPoly]
    · simp [hsi, posPow_of_neg
        (lt_of_le_of_ne (not_lt.mp fun h ↦ hsi ((hs i).1.mp h)) (hs i).2)]⟩
  map_add' pq₁ pq₂ := by ext x; simp [add_mul, Finset.sum_add_distrib]; ring
  map_smul' c pq := by ext x; simp [mul_add, Finset.mul_sum, mul_assoc]

theorem crossCutMap_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    {L : ℕ} (ℓ : Fin L → (EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ))
    (d r : ℕ) (hdr : r < d)
    (pq : polyFun2 d × (Fin L → polyFun2 (d - r - 1))) (x : Ω) :
    (crossCutMap Ω ℓ d r hdr pq).1 x =
      pq.1.1 x.1 + ∑ i : Fin L, (pq.2 i).1 x.1 * posPow (r + 1) (ℓ i x.1) := rfl

@[simp, grind =]
theorem crossCutMap_apply (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    {L : ℕ} (ℓ : Fin L → (EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ))
    (d r : ℕ) (hdr : r < d)
    (pq : polyFun2 d × (Fin L → polyFun2 (d - r - 1))) (x : Ω) :
    (crossCutMap Ω ℓ d r hdr pq).1 x =
      pq.1.1 x.1 + ∑ i : Fin L, (pq.2 i).1 x.1 * posPow (r + 1) (ℓ i x.1) := rfl

/-! ### 2. Geometric Helpers and Injectivity of `crossCutMap` -/

private lemma affine_segment_apply (ℓ : E2 →ᵃ[ℝ] ℝ) (x y : E2) (t : ℝ) :
    ℓ ((1 - t) • x + t • y) = (1 - t) * ℓ x + t * ℓ y := by
  have h1 := ℓ.map_vadd x (t • (y - x))
  have h2 : t • (y - x) +ᵥ x = (1 - t) • x + t • y := by
    rw [vadd_eq_add, smul_sub, sub_smul, one_smul]; abel
  have h3 : ℓ.linear (y - x) = ℓ y - ℓ x := by
    have := ℓ.map_vadd x (y - x); simp only [vadd_eq_add, sub_add_cancel] at this; linarith
  simp only [h2, vadd_eq_add, map_smul, smul_eq_mul, h3] at h1; linarith

private lemma exists_ball_const_sign {Ω : Set E2} (hΩ : IsOpen Ω)
    {L : ℕ} {ℓ : Fin L → (E2 →ᵃ[ℝ] ℝ)} {x : E2}
    (hx : x ∈ Ω) (S : Finset (Fin L)) (hS : ∀ j ∈ S, ℓ j x ≠ 0) :
    ∃ ε > 0, Metric.ball x ε ⊆ Ω ∧
      ∀ y ∈ Metric.ball x ε, ∀ j ∈ S, (0 < ℓ j y ↔ 0 < ℓ j x) ∧ ℓ j y ≠ 0 := by
  let U := Ω ∩ ⋂ j ∈ S, {y | (0 < ℓ j y ↔ 0 < ℓ j x) ∧ ℓ j y ≠ 0}
  have hU : IsOpen U := hΩ.inter <| isOpen_biInter_finset fun j hj ↦ by
    have hc : Continuous (ℓ j) := (contDiff_affineMap (ℓ j)).continuous
    by_cases hpos : 0 < ℓ j x
    · convert (isOpen_Ioi (a := (0 : ℝ))).preimage hc using 1
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, hpos, iff_true]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.ne'⟩⟩
    · have hneg : ℓ j x < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hS j hj)
      convert (isOpen_Iio (a := (0 : ℝ))).preimage hc using 1
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio,
        not_lt.mpr hneg.le, iff_false, not_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2, fun h ↦ ⟨h.le, h.ne⟩⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x
    ⟨hx, Set.mem_iInter₂.mpr fun j hj ↦ ⟨Iff.rfl, hS j hj⟩⟩
  exact ⟨ε, hε, fun y hy ↦ (hball hy).1,
    fun y hy j hj ↦ Set.mem_iInter₂.mp (hball hy).2 j hj⟩

private lemma exists_simple_point_on_line {Ω : Set E2} (hΩ : IsOpen Ω)
    {L : ℕ} {ℓ : Fin L → (E2 →ᵃ[ℝ] ℝ)}
    (hℓ_indep : ∀ ⦃i j : Fin L⦄, i ≠ j →
      LinearIndependent ℝ ![(ℓ i).linear, (ℓ j).linear])
    {i : Fin L} {x₀ : E2} (hx₀ : x₀ ∈ Ω) (h0 : ℓ i x₀ = 0) :
    ∃ y ∈ Ω, ℓ i y = 0 ∧ ∀ j : Fin L, j ≠ i → ℓ j y ≠ 0 := by
  classical
  let w : E2 := WithLp.toLp 2
    ![-(ℓ i).linear (EuclideanSpace.single 1 1), (ℓ i).linear (EuclideanSpace.single 0 1)]
  have hℓiw : (ℓ i).linear w = 0 := by
    rw [euclidean2_basis_expand w, map_add, map_smul, map_smul]; simp [w]; ring
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    (hΩ.preimage (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous fun t : ℝ ↦ x₀ + t • w)) 0 (by simpa using hx₀)
  let bad : Finset ℝ := (Finset.univ.erase i).image fun j ↦ -(ℓ j x₀) / (ℓ j).linear w
  obtain ⟨t, htI, htbad⟩ :=
    ((Set.Ioo_infinite (by linarith : -δ < δ)).sdiff bad.finite_toSet).nonempty
  refine ⟨x₀ + t • w, @hball t (by simpa [Real.dist_eq, abs_lt] using htI), ?_,
    fun j hji hz ↦ ?_⟩
  · simpa [vadd_eq_add, add_comm, map_smul, hℓiw, h0] using (ℓ i).map_vadd x₀ (t • w)
  · have hljw : (ℓ j).linear w ≠ 0 := fun h ↦ (linearIndependent_pair_iff_det_ne_zero
      (ℓ i).linear (ℓ j).linear).mp (hℓ_indep hji.symm) <| by
        rw [euclidean2_basis_expand w, map_add, map_smul, map_smul] at h
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h
        linear_combination h
    have hval : ℓ j (x₀ + t • w) = t * (ℓ j).linear w + ℓ j x₀ := by
      simpa [vadd_eq_add, add_comm, map_smul, smul_eq_mul] using (ℓ j).map_vadd x₀ (t • w)
    exact htbad (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
        (div_eq_iff hljw).mpr (by linarith)⟩))

private lemma exists_pos_neg_in_ball {ℓ : E2 →ᵃ[ℝ] ℝ} (hℓ : ℓ.linear ≠ 0)
    {x : E2} (hx : ℓ x = 0) {ε : ℝ} (hε : 0 < ε) :
    (Metric.ball x ε ∩ {y | 0 < ℓ y}).Nonempty ∧
      (Metric.ball x ε ∩ {y | ℓ y < 0}).Nonempty := by
  obtain ⟨v, hv⟩ : ∃ v, ℓ.linear v ≠ 0 := by by_contra! h; exact hℓ (LinearMap.ext h)
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr fun h ↦ hv (by simp [h])
  let t := ε / (2 * ‖v‖); have ht : 0 < t := by positivity
  have hmem : ∀ s : ℝ, |s| = t → x + s • v ∈ Metric.ball x ε := fun s hs ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hs]
    have : t * ‖v‖ = ε / 2 := by simp [t]; field_simp [hnorm.ne']
    linarith
  have hval : ∀ s : ℝ, ℓ (x + s • v) = s * ℓ.linear v := fun s ↦ by
    simpa [vadd_eq_add, add_comm, hx] using ℓ.map_vadd x (s • v)
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · exact ⟨⟨x + (-t) • v, hmem (-t) (by simp [abs_of_pos ht]),
      by change 0 < _; rw [hval]; nlinarith⟩,
      ⟨x + t • v, hmem t (abs_of_pos ht), by change _ < 0; rw [hval]; nlinarith⟩⟩
  · exact ⟨⟨x + t • v, hmem t (abs_of_pos ht), by change 0 < _; rw [hval]; positivity⟩,
      ⟨x + (-t) • v, hmem (-t) (by simp [abs_of_pos ht]),
        by change _ < 0; rw [hval]; nlinarith⟩⟩

/-- Injectivity of `crossCutMap` whenever every line intersects `Ω` with pairwise linearly
independent linear parts. -/
theorem crossCutMap_injective {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {L : ℕ} {ℓ : Fin L → (EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)}
    (hℓ_ne : ∀ i : Fin L, (ℓ i).linear ≠ 0)
    (hℓ_cross : ∀ i : Fin L, ∃ x ∈ Ω, ℓ i x = 0)
    (hℓ_indep : ∀ ⦃i j : Fin L⦄, i ≠ j →
      LinearIndependent ℝ ![(ℓ i).linear, (ℓ j).linear])
    {d r : ℕ} (hdr : r < d) : Function.Injective (crossCutMap Ω ℓ d r hdr) := by
  classical
  rw [injective_iff_map_eq_zero]; rintro ⟨p, q⟩ hzero
  have hval : ∀ x ∈ Ω, p.1 x + ∑ i : Fin L, (q i).1 x * posPow (r + 1) (ℓ i x) = 0 :=
    fun x hx ↦ congrFun (congrArg Subtype.val hzero) ⟨x, hx⟩
  obtain ⟨P, _, hPeq⟩ := mem_polyFun2_iff.mp p.2
  choose Q _ hQeq using fun i : Fin L ↦ mem_polyFun2_iff.mp (q i).2
  have hQ0 : ∀ i : Fin L, Q i = 0 := fun i ↦ by
    obtain ⟨x₀, hx₀Ω, hx₀0⟩ := hℓ_cross i
    obtain ⟨y, hyΩ, hy0, hyne⟩ :=
      exists_simple_point_on_line hΩ_open hℓ_indep hx₀Ω hx₀0
    obtain ⟨ε, hε, hball, hsign⟩ := exists_ball_const_sign hΩ_open hyΩ (Finset.univ.erase i)
      (fun j hj ↦ hyne j (Finset.ne_of_mem_erase hj))
    let R : Mv2 := P + ∑ j ∈ Finset.univ.erase i,
      if 0 < ℓ j y then Q j * affineToMvPoly (ℓ j) ^ (r + 1) else 0
    have hR_eq : ∀ x ∈ Metric.ball y ε,
        polyEval2 R x + polyEval2 (Q i) x * posPow (r + 1) (ℓ i x) = 0 := fun x hx ↦ by
      have h1 := hval x (hball hx)
      rw [← hPeq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← hQeq i] at h1
      have hsum : ∑ j ∈ Finset.univ.erase i, (q j).1 x * posPow (r + 1) (ℓ j x) =
          polyEval2 (∑ j ∈ Finset.univ.erase i,
            if 0 < ℓ j y then Q j * affineToMvPoly (ℓ j) ^ (r + 1) else 0) x := by
        rw [map_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [← hQeq j]
        have hsj := hsign x hx j hj
        by_cases hpos : 0 < ℓ j y
        · simp only [hpos, ↓reduceIte, posPow_of_nonneg (hsj.1.mpr hpos).le, polyEval2_mul,
            polyEval2_pow, polyEval2_affineToMvPoly]
        · simp [hpos, posPow_of_neg
            (lt_of_le_of_ne (not_lt.mp fun h ↦ hpos (hsj.1.mp h)) hsj.2)]
      rw [hsum] at h1; simpa [R, add_assoc, add_left_comm, add_comm] using h1
    have ⟨hne_pos, hne_neg⟩ := exists_pos_neg_in_ball (hℓ_ne i) hy0 hε
    have hR0 : R = 0 := polyEval2_eq_zero_of_eq_zero_on_nonempty_open
      (Metric.isOpen_ball.inter (isOpen_Iio.preimage (contDiff_affineMap (ℓ i)).continuous))
      hne_neg fun x ⟨hxB, hxneg⟩ ↦ by
        have := hR_eq x hxB; rwa [posPow_of_neg hxneg, mul_zero, add_zero] at this
    refine polyEval2_eq_zero_of_eq_zero_on_nonempty_open
      (Metric.isOpen_ball.inter (isOpen_Ioi.preimage (contDiff_affineMap (ℓ i)).continuous))
      hne_pos fun x ⟨hxB, hxpos⟩ ↦ ?_
    have := hR_eq x hxB
    rw [hR0, map_zero, Pi.zero_apply, zero_add, posPow_of_nonneg hxpos.le] at this
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero (r + 1) hxpos.ne')
  have hP0 : P = 0 := polyEval2_eq_zero_of_eq_zero_on_nonempty_open hΩ_open hΩ_ne fun x hx ↦ by
    simpa [← hPeq, ← hQeq, hQ0] using hval x hx
  exact Prod.ext (Subtype.ext (by rw [← hPeq, hP0, map_zero]; rfl))
    (funext fun i ↦ Subtype.ext (by rw [← hQeq i, hQ0 i, map_zero]; rfl))

/-! ### 3. Cofactor Constancy Along Cross-Cut Lines and Surjectivity -/

private lemma segment_locally_const_eq {α : Type*} {φ : ℝ → α} {S : Finset ℝ}
    (hconst : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      (∀ t ∈ S, t ∉ Set.Icc a b) → φ a = φ b)
    (hcross : ∀ t ∈ S, 0 < t → t < 1 → ∃ δ > 0, ∀ a b,
      0 ≤ a → a < t → t < b → b ≤ 1 →
      t - δ < a → b < t + δ → a ∉ S → b ∉ S → φ a = φ b)
    (h0 : (0 : ℝ) ∉ S) (h1 : (1 : ℝ) ∉ S) : φ 0 = φ 1 := by
  classical
  have hgen : ∀ (n : ℕ) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ 1 → a ∉ S → b ∉ S →
      (S.filter fun t ↦ a < t ∧ t < b).card = n → φ a = φ b := fun n ↦
    Nat.strong_induction_on n fun n ih a b ha hab hb haS hbS hcard ↦ by
      let T := S.filter fun t ↦ a < t ∧ t < b
      by_cases hT : T.Nonempty
      · let tstar := T.min' hT
        have htm := Finset.mem_filter.mp (Finset.min'_mem T hT)
        obtain ⟨δ, hδ, hstep⟩ := hcross tstar htm.1 (by linarith) (by linarith)
        let a' := max ((a + tstar) / 2) (tstar - δ / 2)
        have ha'_gt : a < a' := lt_max_of_lt_left (by linarith [htm.2.1])
        have ha'_lt : a' < tstar := max_lt (by linarith [htm.2.1]) (by linarith)
        obtain ⟨b', ⟨hb'_gt, hb'_lt⟩, hb'_notS⟩ :=
          ((Set.Ioo_infinite (lt_min htm.2.2 (by linarith : tstar < tstar + δ))).sdiff
            S.finite_toSet).nonempty
        have hb'_le : b' ≤ b := (lt_of_lt_of_le hb'_lt (min_le_left _ _)).le
        have hno_left : ∀ t ∈ S, t ∉ Set.Icc a a' := fun t htS ⟨h1, h2⟩ ↦ by
          rcases eq_or_lt_of_le h1 with rfl | hlt
          · exact haS htS
          · have := Finset.min'_le T t (Finset.mem_filter.mpr ⟨htS, hlt, by linarith⟩)
            linarith
        have hlt_card : (S.filter fun t ↦ b' < t ∧ t < b).card < n := by
          rw [← hcard]; refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun t ht ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,
              by linarith [(Finset.mem_filter.mp ht).2.1], (Finset.mem_filter.mp ht).2.2⟩,
            fun heq ↦ by
              have hmin : tstar ∈ S.filter fun t ↦ b' < t ∧ t < b :=
                heq.symm ▸ Finset.min'_mem T hT
              linarith [(Finset.mem_filter.mp hmin).2.1]⟩)
        exact (hconst a a' ha ha'_gt.le (by linarith [htm.2.2]) hno_left).trans
          ((hstep a' b' (by linarith) ha'_lt hb'_gt (hb'_le.trans hb)
            (lt_of_lt_of_le (by linarith) (le_max_right _ _))
            (lt_of_lt_of_le hb'_lt (min_le_right _ _))
            (fun ha'S ↦ hno_left a' ha'S ⟨ha'_gt.le, le_rfl⟩) hb'_notS).trans
            (ih _ hlt_card b' b (by linarith [htm.2.1]) hb'_le hb hb'_notS hbS rfl))
      · refine hconst a b ha hab hb fun t htS ⟨h1, h2⟩ ↦ ?_
        rcases eq_or_lt_of_le h1 with rfl | hlt1
        · exact haS htS
        · rcases eq_or_lt_of_le h2 with rfl | hlt2
          · exact hbS htS
          · exact hT ⟨t, Finset.mem_filter.mpr ⟨htS, hlt1, hlt2⟩⟩
  exact hgen _ 0 1 le_rfl zero_le_one le_rfl h0 h1 rfl

private lemma affine_sign_const_on_segment {ℓ : E2 →ᵃ[ℝ] ℝ}
    {x₁ x₂ : E2} {a b : ℝ} (hab : a ≤ b)
    (hno : ∀ t ∈ Set.Icc a b, ℓ ((1 - t) • x₁ + t • x₂) ≠ 0) :
    0 < ℓ ((1 - a) • x₁ + a • x₂) ↔ 0 < ℓ ((1 - b) • x₁ + b • x₂) := by
  set va := ℓ ((1 - a) • x₁ + a • x₂); set vb := ℓ ((1 - b) • x₁ + b • x₂)
  have hopp : va * vb < 0 → False := fun hmul ↦ by
    have hne : va - vb ≠ 0 := fun h ↦ by
      have heq : va = vb := sub_eq_zero.mp h; rw [heq] at hmul; linarith [mul_self_nonneg vb]
    let s := va / (va - vb)
    have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨div_nonneg_of_nonpos (by nlinarith) hlt.le,
          (div_le_iff_of_neg hlt).mpr (by nlinarith)⟩
      · exact ⟨div_nonneg (by nlinarith) hgt.le, (div_le_one hgt).mpr (by nlinarith)⟩
    apply hno ((1 - s) * a + s * b) ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    have hcomb : ℓ ((1 - ((1 - s) * a + s * b)) • x₁ + ((1 - s) * a + s * b) • x₂) =
        (1 - s) * va + s * vb := by
      rw [affine_segment_apply,
        show va = (1 - a) * ℓ x₁ + a * ℓ x₂ from affine_segment_apply ..,
        show vb = (1 - b) * ℓ x₁ + b * ℓ x₂ from affine_segment_apply ..]
      ring
    rw [hcomb]; dsimp only [s]; field_simp [hne]; ring
  have ha0 : va ≠ 0 := hno a ⟨le_rfl, hab⟩; have hb0 : vb ≠ 0 := hno b ⟨hab, le_rfl⟩
  constructor <;> intro h <;> by_contra h' <;> exact hopp (by
    rcases lt_or_gt_of_ne ha0 with ha' | ha' <;> rcases lt_or_gt_of_ne hb0 with hb' | hb' <;>
      nlinarith)

private lemma eq_on_line_of_cont_pos {U : Set E2} (hU : IsOpen U)
    {ℓ : E2 →ᵃ[ℝ] ℝ} (hℓ : ℓ.linear ≠ 0)
    {g₁ g₂ : E2 → ℝ} {y : E2}
    (hy : y ∈ U) (hy0 : ℓ y = 0) (hg₁ : ContinuousAt g₁ y) (hg₂ : ContinuousAt g₂ y)
    (heq : ∀ z ∈ U, 0 < ℓ z → g₁ z = g₂ z) : g₁ y = g₂ y := by
  obtain ⟨v, hv⟩ : ∃ v, 0 < ℓ.linear v := by
    obtain ⟨u, hu⟩ : ∃ u, ℓ.linear u ≠ 0 := by by_contra! h; exact hℓ (LinearMap.ext h)
    exact (lt_or_gt_of_ne hu).elim (fun h ↦ ⟨-u, by simp; linarith⟩) fun h ↦ ⟨u, h⟩
  have hcont : Continuous fun t : ℝ ↦ y + t • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend :
      Filter.Tendsto (fun t : ℝ ↦ y + t • v) (nhdsWithin 0 (Set.Ioi 0)) (nhds y) := by
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun t : ℝ ↦ g₁ (y + t • v)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun t : ℝ ↦ g₂ (y + t • v)) := by
    filter_upwards [htend (hU.mem_nhds hy), self_mem_nhdsWithin] with t htU htpos
    refine heq _ htU ?_
    have h1 := ℓ.map_vadd y (t • v)
    rw [vadd_eq_add, vadd_eq_add, add_comm (t • v) y, hy0, add_zero, map_smul, smul_eq_mul] at h1
    rw [h1]; exact mul_pos htpos hv
  exact tendsto_nhds_unique (hg₁.tendsto.comp htend) ((hg₂.tendsto.comp htend).congr' hev.symm)

private lemma cofactor_at_simple_point {Ω : Set E2} (hΩ : IsOpen Ω)
    {L : ℕ} {ℓ : Fin L → (E2 →ᵃ[ℝ] ℝ)}
    {d r : ℕ} (hdr : r < d) {F : E2 → ℝ} (hFr : ContDiffOn ℝ r F Ω)
    {P : (Fin L → Bool) → Mv2}
    (hPdeg : ∀ s, P s ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d)
    (hPeq : ∀ s, ∀ x ∈ Ω, (∀ k : Fin L, (0 < ℓ k x ↔ s k = true) ∧ ℓ k x ≠ 0) →
      F x = polyEval2 (P s) x)
    {i : Fin L} (hℓi : (ℓ i).linear ≠ 0) {x : E2}
    (hxΩ : x ∈ Ω) (hxi : ℓ i x = 0) (hxne : ∀ j : Fin L, j ≠ i → ℓ j x ≠ 0) :
    ∃! Q : Mv2,
      Q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d - r - 1) ∧
      P (Function.update (fun k ↦ decide (0 < ℓ k x)) i true) -
        P (Function.update (fun k ↦ decide (0 < ℓ k x)) i false) =
        Q * affineToMvPoly (ℓ i) ^ (r + 1) := by
  classical
  obtain ⟨ε, hε, hball, hsign⟩ := exists_ball_const_sign hΩ hxΩ (Finset.univ.erase i)
    (fun j hj ↦ hxne j (Finset.ne_of_mem_erase hj))
  let s₀ : Fin L → Bool := fun k ↦ decide (0 < ℓ k x)
  let sPos := Function.update s₀ i true; let sNeg := Function.update s₀ i false
  have hcell : ∀ y ∈ Metric.ball x ε,
      (0 < ℓ i y → F y = polyEval2 (P sPos) y) ∧
        (ℓ i y < 0 → F y = polyEval2 (P sNeg) y) :=
    fun y hy ↦ ⟨fun hpos ↦ hPeq sPos y (hball hy) fun k ↦ by
        by_cases hki : k = i
        · subst hki; simp [sPos, hpos, hpos.ne']
        · have hsk := hsign y hy k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
          simp [sPos, s₀, hki, hsk.1, hsk.2],
      fun hneg ↦ hPeq sNeg y (hball hy) fun k ↦ by
        by_cases hki : k = i
        · subst hki; simp [sNeg, not_lt.mpr hneg.le, hneg.ne]
        · have hsk := hsign y hy k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
          simp [sNeg, s₀, hki, hsk.1, hsk.2]⟩
  have hdiff_eq : ∀ y ∈ Metric.ball x ε,
      (if 0 ≤ ℓ i y then polyEval2 (P sPos - P sNeg) y else 0) =
        F y - polyEval2 (P sNeg) y := by
    intro y hy; rcases lt_trichotomy (ℓ i y) 0 with hyneg | hy0 | hypos
    · simp only [not_le.mpr hyneg, ↓reduceIte, (hcell y hy).2 hyneg, sub_self]
    · simp only [hy0, le_refl, ↓reduceIte, map_sub, Pi.sub_apply]
      exact eq_on_line_of_cont_pos Metric.isOpen_ball hℓi hy hy0
        ((contDiff_polyEval2 (P sPos)).continuous.continuousAt.sub
          (contDiff_polyEval2 (P sNeg)).continuous.continuousAt)
        ((hFr.continuousOn.continuousAt (hΩ.mem_nhds (hball hy))).sub
          (contDiff_polyEval2 (P sNeg)).continuous.continuousAt)
        fun z hz hpos ↦ by
          change polyEval2 (P sPos) z - polyEval2 (P sNeg) z = F z - polyEval2 (P sNeg) z
          rw [(hcell z hz).1 hpos]
    · simp only [hypos.le, ↓reduceIte, map_sub, Pi.sub_apply, (hcell y hy).1 hypos]
  obtain ⟨Q, ⟨hQmem, hQeq, _⟩, hQuniq⟩ :=
    existsUnique_cofactor_of_contDiffOn_piecewise_line hdr hℓi
      Metric.isOpen_ball ⟨x, Metric.mem_ball_self hε, hxi⟩
      (Submodule.sub_mem _ (hPdeg sPos) (hPdeg sNeg))
      (((hFr.mono hball).sub ((contDiff_polyEval2 (P sNeg)).of_le le_top).contDiffOn).congr
        hdiff_eq)
  exact ⟨Q, ⟨hQmem, hQeq⟩, fun Q' ⟨hQ'm, hQ'e⟩ ↦ hQuniq Q' ⟨hQ'm, hQ'e, fun z ↦ by
    change P sPos - P sNeg = _ at hQ'e
    by_cases hz : 0 ≤ ℓ i z
    · simp only [hz, ↓reduceIte, posPow_of_nonneg hz, hQ'e, polyEval2_mul, polyEval2_pow,
        polyEval2_affineToMvPoly]
    · simp only [hz, ↓reduceIte, posPow_of_neg (not_le.mp hz), mul_zero]⟩⟩

private lemma exists_two_line_chart {ℓ₁ ℓ₂ : E2 →ᵃ[ℝ] ℝ}
    (hli : LinearIndependent ℝ ![ℓ₁.linear, ℓ₂.linear]) {v : E2}
    (hv₁ : ℓ₁ v = 0) (hv₂ : ℓ₂ v = 0) :
    ∃ ψ : ℝ → ℝ → E2,
      ψ 0 0 = v ∧ Continuous (fun p : ℝ × ℝ ↦ ψ p.1 p.2) ∧
      (∀ u₁ u₂, ℓ₁ (ψ u₁ u₂) = u₁) ∧
      (∀ u₁ u₂, ℓ₂ (ψ u₁ u₂) = u₂) := by
  let a₁ := ℓ₁.linear (EuclideanSpace.single 0 1)
  let b₁ := ℓ₁.linear (EuclideanSpace.single 1 1)
  let a₂ := ℓ₂.linear (EuclideanSpace.single 0 1)
  let b₂ := ℓ₂.linear (EuclideanSpace.single 1 1)
  let D := a₁ * b₂ - b₁ * a₂
  have hD : D ≠ 0 := (linearIndependent_pair_iff_det_ne_zero ℓ₁.linear ℓ₂.linear).mp hli
  let e₁ : E2 := WithLp.toLp 2 ![b₂ / D, -a₂ / D]
  let e₂ : E2 := WithLp.toLp 2 ![-b₁ / D, a₁ / D]
  have heval : ∀ (ℓ : E2 →ᵃ[ℝ] ℝ), ℓ v = 0 → ∀ u₁ u₂,
      ℓ (v + u₁ • e₁ + u₂ • e₂) =
        u₁ * (b₂ / D * ℓ.linear (EuclideanSpace.single 0 1) +
          -a₂ / D * ℓ.linear (EuclideanSpace.single 1 1)) +
        u₂ * (-b₁ / D * ℓ.linear (EuclideanSpace.single 0 1) +
          a₁ / D * ℓ.linear (EuclideanSpace.single 1 1)) := fun ℓ hv u₁ u₂ ↦ by
    have h := ℓ.map_vadd v (u₁ • e₁ + u₂ • e₂)
    rw [vadd_eq_add, vadd_eq_add, add_comm (u₁ • e₁ + u₂ • e₂) v, ← add_assoc, hv,
      add_zero] at h
    rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, euclidean2_basis_expand e₁,
      euclidean2_basis_expand e₂]
    simp [e₁, e₂, map_add, map_smul]
  refine ⟨fun u₁ u₂ ↦ v + u₁ • e₁ + u₂ • e₂, by simp,
    (continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const),
    fun u₁ u₂ ↦ by rw [heval ℓ₁ hv₁]; field_simp [D, hD]; ring,
    fun u₁ u₂ ↦ by rw [heval ℓ₂ hv₂]; field_simp [D, hD]; ring⟩

private lemma div_pos_iff_of_mul_pos {a b c : ℝ} (hc : c ≠ 0) (hab : 0 < a * b) :
    0 < a / c ↔ 0 < b / c := by
  rcases mul_pos_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases lt_or_gt_of_ne hc with hc | hc
  · simp [not_lt.mpr (div_neg_of_pos_of_neg ha hc).le,
      not_lt.mpr (div_neg_of_pos_of_neg hb hc).le]
  · simp [div_pos ha hc, div_pos hb hc]
  · simp [div_pos_of_neg_of_neg ha hc, div_pos_of_neg_of_neg hb hc]
  · simp [not_lt.mpr (div_neg_of_neg_of_pos ha hc).le,
      not_lt.mpr (div_neg_of_neg_of_pos hb hc).le]

private lemma div_mul_div_neg_of_mul_neg {a b c : ℝ} (hc : c ≠ 0) (hab : a * b < 0) :
    (a / c) * (b / c) < 0 := by
  rw [div_mul_div_comm]; exact div_neg_of_neg_of_pos hab (mul_self_pos.mpr hc)

private lemma vertex_cofactor_eq_three {Ω : Set E2} (hΩ : IsOpen Ω)
    {L : ℕ} {ℓ : Fin L → (E2 →ᵃ[ℝ] ℝ)}
    (hℓ_ne : ∀ k : Fin L, (ℓ k).linear ≠ 0)
    (hℓ_indep : ∀ ⦃i j : Fin L⦄, i ≠ j →
      LinearIndependent ℝ ![(ℓ i).linear, (ℓ j).linear])
    {d r : ℕ} (hdr : r < d) (hbound : 2 * d ≤ 3 * r + 1)
    {F : E2 → ℝ} (hFr : ContDiffOn ℝ r F Ω)
    {P : (Fin L → Bool) → Mv2}
    (hPdeg : ∀ s, P s ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d)
    (hPeq : ∀ s, ∀ x ∈ Ω, (∀ k : Fin L, (0 < ℓ k x ↔ s k = true) ∧ ℓ k x ≠ 0) →
      F x = polyEval2 (P s) x)
    {i j k : Fin L} {v : E2} {Iv : Finset (Fin L)} {ε : ℝ} (hε : 0 < ε)
    (hball : Metric.ball v ε ⊆ Ω)
    (hsign : ∀ y ∈ Metric.ball v ε, ∀ n ∈ Finset.univ \ Iv,
      (0 < ℓ n y ↔ 0 < ℓ n v) ∧ ℓ n y ≠ 0)
    (hiIv : i ∈ Iv) (hjIv : j ∈ Iv) (hkIv : k ∈ Iv)
    (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k)
    (hvi : ℓ i v = 0) (hvj : ℓ j v = 0) (hvk : ℓ k v = 0)
    (hIv_eq : ∀ n ∈ Iv, n = i ∨ n = j ∨ n = k)
    (hjump_cof : ∀ y z₁ z₂, y ∈ Metric.ball v ε → z₁ ∈ Metric.ball v ε →
      z₂ ∈ Metric.ball v ε → ∀ m ∈ Iv,
      (∀ n ∈ Iv, n ≠ m →
        (0 < ℓ n z₁ ↔ 0 < ℓ n y) ∧ (0 < ℓ n z₂ ↔ 0 < ℓ n y)) →
      ℓ m z₁ * ℓ m z₂ < 0 → ∀ Q,
      P (Function.update (fun n ↦ decide (0 < ℓ n y)) m true) -
        P (Function.update (fun n ↦ decide (0 < ℓ n y)) m false) =
          Q * affineToMvPoly (ℓ m) ^ (r + 1) →
      P (fun n ↦ decide (0 < ℓ n z₁)) - P (fun n ↦ decide (0 < ℓ n z₂)) =
        (if 0 < ℓ m z₁ then Q else -Q) * affineToMvPoly (ℓ m) ^ (r + 1))
    (hjump : ∀ y z₁ z₂, y ∈ Metric.ball v ε → z₁ ∈ Metric.ball v ε →
      z₂ ∈ Metric.ball v ε → ∀ m ∈ Iv, ℓ m y = 0 →
      (∀ n ∈ Iv, n ≠ m →
        ℓ n y ≠ 0 ∧ (0 < ℓ n z₁ ↔ 0 < ℓ n y) ∧ (0 < ℓ n z₂ ↔ 0 < ℓ n y)) →
      ℓ m z₁ * ℓ m z₂ < 0 →
      ∃ Q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d - r - 1),
        P (fun n ↦ decide (0 < ℓ n z₁)) - P (fun n ↦ decide (0 < ℓ n z₂)) =
          Q * affineToMvPoly (ℓ m) ^ (r + 1))
    (hsame_cof : ∀ x y, x ∈ Metric.ball v ε → y ∈ Metric.ball v ε →
      (∀ n ∈ Iv, n ≠ i → (0 < ℓ n x ↔ 0 < ℓ n y)) → ∀ Qx Qy,
      P (Function.update (fun n ↦ decide (0 < ℓ n x)) i true) -
        P (Function.update (fun n ↦ decide (0 < ℓ n x)) i false) =
          Qx * affineToMvPoly (ℓ i) ^ (r + 1) →
      P (Function.update (fun n ↦ decide (0 < ℓ n y)) i true) -
        P (Function.update (fun n ↦ decide (0 < ℓ n y)) i false) =
          Qy * affineToMvPoly (ℓ i) ^ (r + 1) → Qx = Qy)
    {x₁ x₂ : E2} (hx₁ : x₁ ∈ Metric.ball v ε) (hx₂ : x₂ ∈ Metric.ball v ε)
    (hx₁i : ℓ i x₁ = 0) (hx₁ne : ∀ n ≠ i, ℓ n x₁ ≠ 0)
    (hx₂i : ℓ i x₂ = 0) (hx₂ne : ∀ n ≠ i, ℓ n x₂ ≠ 0)
    {Q₁ Q₂ : Mv2}
    (hQ₁e : P (Function.update (fun n ↦ decide (0 < ℓ n x₁)) i true) -
      P (Function.update (fun n ↦ decide (0 < ℓ n x₁)) i false) =
        Q₁ * affineToMvPoly (ℓ i) ^ (r + 1))
    (hQ₂e : P (Function.update (fun n ↦ decide (0 < ℓ n x₂)) i true) -
      P (Function.update (fun n ↦ decide (0 < ℓ n x₂)) i false) =
        Q₂ * affineToMvPoly (ℓ i) ^ (r + 1)) : Q₁ = Q₂ := by
  classical
  let a₁ := (ℓ i).linear (EuclideanSpace.single 0 1)
  let b₁ := (ℓ i).linear (EuclideanSpace.single 1 1)
  let a₂ := (ℓ j).linear (EuclideanSpace.single 0 1)
  let b₂ := (ℓ j).linear (EuclideanSpace.single 1 1)
  let a₃ := (ℓ k).linear (EuclideanSpace.single 0 1)
  let b₃ := (ℓ k).linear (EuclideanSpace.single 1 1)
  let D := a₁ * b₂ - b₁ * a₂
  have hD : D ≠ 0 :=
    (linearIndependent_pair_iff_det_ne_zero (ℓ i).linear (ℓ j).linear).mp (hℓ_indep hji.symm)
  let α := (a₃ * b₂ - b₃ * a₂) / D; let β := (a₁ * b₃ - b₁ * a₃) / D
  have hα : α ≠ 0 := div_ne_zero (fun h ↦ (linearIndependent_pair_iff_det_ne_zero
    (ℓ j).linear (ℓ k).linear).mp (hℓ_indep hjk) (by linear_combination -h)) hD
  have hβ : β ≠ 0 := div_ne_zero ((linearIndependent_pair_iff_det_ne_zero
    (ℓ i).linear (ℓ k).linear).mp (hℓ_indep hki.symm)) hD
  have hℓk_comb : ∀ x, ℓ k x = α * ℓ i x + β * ℓ j x := fun x ↦ by
    have hlin : ∀ m : Fin L, ℓ m v = 0 →
        ℓ m x = (ℓ m).linear (EuclideanSpace.single 0 1) * (x 0 - v 0) +
          (ℓ m).linear (EuclideanSpace.single 1 1) * (x 1 - v 1) := fun m hvm ↦ by
      have h1 := (ℓ m).map_vadd v (x - v)
      rw [vadd_eq_add, vadd_eq_add, sub_add_cancel, hvm, add_zero,
        euclidean2_basis_expand (x - v)] at h1
      simpa [map_add, map_smul, smul_eq_mul, mul_comm] using h1
    rw [hlin i hvi, hlin j hvj, hlin k hvk]
    have hα' : α * D = a₃ * b₂ - b₃ * a₂ := div_mul_cancel₀ _ hD
    have hβ' : β * D = a₁ * b₃ - b₁ * a₃ := div_mul_cancel₀ _ hD
    exact mul_right_cancel₀ hD <| by
      change (a₃ * (x 0 - v 0) + b₃ * (x 1 - v 1)) * D =
        (α * (a₁ * (x 0 - v 0) + b₁ * (x 1 - v 1)) +
          β * (a₂ * (x 0 - v 0) + b₂ * (x 1 - v 1))) * D
      linear_combination -(a₁ * (x 0 - v 0) + b₁ * (x 1 - v 1)) * hα' -
        (a₂ * (x 0 - v 0) + b₂ * (x 1 - v 1)) * hβ'
  obtain ⟨ψ₀, hψ₀0, hψ₀c, hψ₀i, hψ₀j⟩ :=
    exists_two_line_chart (hℓ_indep hji.symm) hvi hvj
  let ψ : ℝ → ℝ → E2 := fun u₁ u₂ ↦ ψ₀ (u₁ / α) (u₂ / β)
  have hψi : ∀ u₁ u₂, ℓ i (ψ u₁ u₂) = u₁ / α :=
    fun u₁ u₂ ↦ hψ₀i (u₁ / α) (u₂ / β)
  have hψj : ∀ u₁ u₂, ℓ j (ψ u₁ u₂) = u₂ / β :=
    fun u₁ u₂ ↦ hψ₀j (u₁ / α) (u₂ / β)
  have hψk : ∀ u₁ u₂, ℓ k (ψ u₁ u₂) = u₁ + u₂ := fun u₁ u₂ ↦ by
    rw [hℓk_comb, hψi, hψj, mul_div_cancel₀ _ hα, mul_div_cancel₀ _ hβ]
  obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.mp
    ((Metric.isOpen_ball (x := v) (ε := ε)).preimage
      (hψ₀c.comp ((continuous_fst.div_const α).prodMk (continuous_snd.div_const β))))
    (0, 0) (by change ψ₀ (0 / α) (0 / β) ∈ Metric.ball v ε; simp [hψ₀0, hε])
  let t := δ / 2; have ht : 0 < t := half_pos hδ
  have hB : ∀ {u₁ u₂}, |u₁| ≤ t → |u₂| ≤ t → ψ u₁ u₂ ∈ Metric.ball v ε :=
    fun h1 h2 ↦
    @hδB (_, _) (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      have hlt : t < δ := half_lt_self hδ
      exact ⟨by simpa [Real.dist_eq] using lt_of_le_of_lt h1 hlt,
        by simpa [Real.dist_eq] using lt_of_le_of_lt h2 hlt⟩)
  have ht0 : |(0 : ℝ)| ≤ t := by simp [ht.le]
  have htt : |t| ≤ t := by rw [abs_of_pos ht]
  have hnt : |-t| ≤ t := by rw [abs_neg, abs_of_pos ht]
  have ht2 : |t / 2| ≤ t := by rw [abs_of_pos (half_pos ht)]; linarith
  have hnt2 : |-(t / 2)| ≤ t := by rw [abs_neg, abs_of_pos (half_pos ht)]; linarith
  have htop := cofactor_at_simple_point hΩ hdr hFr hPdeg hPeq (hℓ_ne i) (hball (hB ht0 htt))
    (by simp [hψi]) fun n hni ↦ by
      by_cases hnj : n = j; · subst hnj; rw [hψj]; exact div_ne_zero ht.ne' hβ
      · by_cases hnk : n = k; · subst hnk; rw [hψk]; linarith
        · exact (hsign _ (hB ht0 htt) n (Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ n, fun hnIv ↦ by
              rcases hIv_eq n hnIv with rfl | rfl | rfl <;> contradiction⟩)).2
  have hbot := cofactor_at_simple_point hΩ hdr hFr hPdeg hPeq (hℓ_ne i) (hball (hB ht0 hnt))
    (by simp [hψi]) fun n hni ↦ by
      by_cases hnj : n = j
      · subst hnj; rw [hψj]; exact div_ne_zero (neg_ne_zero.mpr ht.ne') hβ
      · by_cases hnk : n = k; · subst hnk; rw [hψk]; linarith
        · exact (hsign _ (hB ht0 hnt) n (Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ n, fun hnIv ↦ by
              rcases hIv_eq n hnIv with rfl | rfl | rfl <;> contradiction⟩)).2
  obtain ⟨Qt, ⟨hQtm, hQte⟩, _⟩ := htop; obtain ⟨Qb, ⟨hQbm, hQbe⟩, _⟩ := hbot
  have hE1 := hjump_cof (ψ 0 t) (ψ (t / 2) t) (ψ (-(t / 2)) t) (hB ht0 htt) (hB ht2 htt)
    (hB hnt2 htt) i hiIv (fun n hn hni ↦ by
      rcases hIv_eq n hn with rfl | rfl | rfl
      · exact (hni rfl).elim
      · simp [hψj]
      · simp only [hψk]; exact ⟨by constructor <;> intro <;> linarith,
          by constructor <;> intro <;> linarith⟩)
    (by rw [hψi, hψi]; exact div_mul_div_neg_of_mul_neg hα (by nlinarith)) Qt hQte
  have hE4 := hjump_cof (ψ 0 (-t)) (ψ (-(t / 2)) (-t)) (ψ (t / 2) (-t)) (hB ht0 hnt)
    (hB hnt2 hnt) (hB ht2 hnt) i hiIv (fun n hn hni ↦ by
      rcases hIv_eq n hn with rfl | rfl | rfl
      · exact (hni rfl).elim
      · simp [hψj]
      · simp only [hψk]; exact ⟨by constructor <;> intro <;> linarith,
          by constructor <;> intro <;> linarith⟩)
    (by rw [hψi, hψi]; exact div_mul_div_neg_of_mul_neg hα (by nlinarith)) Qb hQbe
  obtain ⟨A₂, hA₂m, hE2⟩ := hjump (ψ (-t) t) (ψ (-(t / 2)) t) (ψ (-t) (t / 2))
    (hB hnt htt) (hB hnt2 htt) (hB hnt ht2) k hkIv (by simp [hψk]) (fun n hn hnk ↦ by
      rcases hIv_eq n hn with rfl | rfl | rfl
      · exact ⟨by rw [hψi]; exact div_ne_zero (neg_ne_zero.mpr ht.ne') hα,
          by rw [hψi, hψi]; exact div_pos_iff_of_mul_pos hα (by nlinarith), by simp [hψi]⟩
      · exact ⟨by rw [hψj]; exact div_ne_zero ht.ne' hβ,
          by simp [hψj], by rw [hψj, hψj]; exact div_pos_iff_of_mul_pos hβ (by nlinarith)⟩
      · exact (hnk rfl).elim) (by rw [hψk, hψk]; nlinarith)
  obtain ⟨A₃, _, hE3⟩ := hjump (ψ (-t) 0) (ψ (-t) (t / 2)) (ψ (-(t / 2)) (-t)) (hB hnt ht0)
    (hB hnt ht2) (hB hnt2 hnt) j hjIv (by simp [hψj]) (fun n hn hnj ↦ by
      rcases hIv_eq n hn with rfl | rfl | rfl
      · exact ⟨by rw [hψi]; exact div_ne_zero (neg_ne_zero.mpr ht.ne') hα,
          by simp [hψi], by rw [hψi, hψi]; exact div_pos_iff_of_mul_pos hα (by nlinarith)⟩
      · exact (hnj rfl).elim
      · exact ⟨by rw [hψk]; linarith, by rw [hψk, hψk]; constructor <;> intro <;> linarith,
          by rw [hψk, hψk]; constructor <;> intro <;> linarith⟩)
    (by rw [hψj, hψj]; exact div_mul_div_neg_of_mul_neg hβ (by nlinarith))
  obtain ⟨A₅, hA₅m, hE5⟩ := hjump (ψ t (-t)) (ψ (t / 2) (-t)) (ψ t (-(t / 2)))
    (hB htt hnt) (hB ht2 hnt) (hB htt hnt2) k hkIv (by simp [hψk]) (fun n hn hnk ↦ by
      rcases hIv_eq n hn with rfl | rfl | rfl
      · exact ⟨by rw [hψi]; exact div_ne_zero ht.ne' hα,
          by rw [hψi, hψi]; exact div_pos_iff_of_mul_pos hα (by nlinarith), by simp [hψi]⟩
      · exact ⟨by rw [hψj]; exact div_ne_zero (neg_ne_zero.mpr ht.ne') hβ,
          by simp [hψj], by rw [hψj, hψj]; exact div_pos_iff_of_mul_pos hβ (by nlinarith)⟩
      · exact (hnk rfl).elim) (by rw [hψk, hψk]; nlinarith)
  obtain ⟨A₆, _, hE6⟩ := hjump (ψ t 0) (ψ t (-(t / 2))) (ψ (t / 2) t) (hB htt ht0)
    (hB htt hnt2) (hB ht2 htt) j hjIv (by simp [hψj]) (fun n hn hnj ↦ by
      rcases hIv_eq n hn with rfl | rfl | rfl
      · exact ⟨by rw [hψi]; exact div_ne_zero ht.ne' hα,
          by simp [hψi], by rw [hψi, hψi]; exact div_pos_iff_of_mul_pos hα (by nlinarith)⟩
      · exact (hnj rfl).elim
      · exact ⟨by rw [hψk]; linarith, by rw [hψk, hψk]; constructor <;> intro <;> linarith,
          by rw [hψk, hψk]; constructor <;> intro <;> linarith⟩)
    (by rw [hψj, hψj]; exact div_mul_div_neg_of_mul_neg hβ (by nlinarith))
  have hE4' : P (fun n ↦ decide (0 < ℓ n (ψ (-(t / 2)) (-t)))) -
      P (fun n ↦ decide (0 < ℓ n (ψ (t / 2) (-t)))) =
      (if 0 < ℓ i (ψ (t / 2) t) then -Qb else Qb) * affineToMvPoly (ℓ i) ^ (r + 1) := by
    have hopp : 0 < ℓ i (ψ (-(t / 2)) (-t)) ↔ ¬ 0 < ℓ i (ψ (t / 2) t) := by
      rw [hψi, hψi, neg_div, neg_pos]
      exact ⟨fun h ↦ not_lt.mpr h.le,
        fun h ↦ lt_of_le_of_ne (not_lt.mp h) (div_ne_zero (half_pos ht).ne' hα)⟩
    rw [hE4]; by_cases h : 0 < ℓ i (ψ (t / 2) t) <;> simp [hopp, h]
  have hQtb : Qt = Qb := by
    have hsyz := (syzygy_free_concurrent_three
      (q₁ := if 0 < ℓ i (ψ (t / 2) t) then Qt - Qb else Qb - Qt)
      (q₂ := A₃ + A₆) (q₃ := A₂ + A₅) (by omega) hbound
      (hℓ_indep hji.symm) (hℓ_indep hki.symm) (hℓ_indep hjk) hvi hvj hvk
      (by split_ifs <;> [exact Submodule.sub_mem _ hQtm hQbm;
        exact Submodule.sub_mem _ hQbm hQtm])
      (Submodule.add_mem _ hA₂m hA₅m)
      (by by_cases h : 0 < ℓ i (ψ (t / 2) t) <;>
        simp only [h, ↓reduceIte] at hE1 hE4' ⊢ <;>
        linear_combination -(hE1 + hE2 + hE3 + hE4' + hE5 + hE6))).1
    split_ifs at hsyz <;> [exact sub_eq_zero.mp hsyz; exact (sub_eq_zero.mp hsyz).symm]
  have hmatch : ∀ x ∈ Metric.ball v ε, ℓ i x = 0 → (∀ n ≠ i, ℓ n x ≠ 0) → ∀ Q,
      P (Function.update (fun n ↦ decide (0 < ℓ n x)) i true) -
        P (Function.update (fun n ↦ decide (0 < ℓ n x)) i false) =
        Q * affineToMvPoly (ℓ i) ^ (r + 1) → Q = Qt := fun x hx hxi hne Q hQe ↦ by
    have hkx : ℓ k x = β * ℓ j x := by rw [hℓk_comb x, hxi, mul_zero, zero_add]
    rcases lt_or_gt_of_ne (hne k hki) with hlt | hgt
    · refine (hsame_cof x (ψ 0 (-t)) hx (hB ht0 hnt) (fun n hn hni ↦ ?_) Q Qb hQe hQbe).trans
        hQtb.symm
      rcases hIv_eq n hn with rfl | rfl | rfl
      · exact (hni rfl).elim
      · rw [hψj, show ℓ n x = ℓ k x / β from eq_div_of_mul_eq hβ (by linarith)]
        exact div_pos_iff_of_mul_pos hβ (mul_pos_of_neg_of_neg hlt (neg_lt_zero.mpr ht))
      · rw [hψk, zero_add]
        exact ⟨fun h ↦ (not_lt.mpr hlt.le h).elim,
          fun h ↦ (not_lt.mpr (neg_nonpos.mpr ht.le) h).elim⟩
    · refine hsame_cof x (ψ 0 t) hx (hB ht0 htt) (fun n hn hni ↦ ?_) Q Qt hQe hQte
      rcases hIv_eq n hn with rfl | rfl | rfl
      · exact (hni rfl).elim
      · rw [hψj, show ℓ n x = ℓ k x / β from eq_div_of_mul_eq hβ (by linarith)]
        exact div_pos_iff_of_mul_pos hβ (mul_pos hgt ht)
      · rw [hψk, zero_add]; exact ⟨fun _ ↦ ht, fun _ ↦ hgt⟩
  exact (hmatch x₁ hx₁ hx₁i hx₁ne Q₁ hQ₁e).trans
    (hmatch x₂ hx₂ hx₂i hx₂ne Q₂ hQ₂e).symm

private lemma vertex_cofactor_eq {Ω : Set E2} (hΩ : IsOpen Ω)
    {L : ℕ} {ℓ : Fin L → (E2 →ᵃ[ℝ] ℝ)}
    (hℓ_ne : ∀ k : Fin L, (ℓ k).linear ≠ 0)
    (hℓ_indep : ∀ ⦃i j : Fin L⦄, i ≠ j →
      LinearIndependent ℝ ![(ℓ i).linear, (ℓ j).linear])
    (hℓ_card : ∀ x ∈ Ω, ∀ s : Finset (Fin L), (∀ k ∈ s, ℓ k x = 0) → s.card ≤ 3)
    {d r : ℕ} (hdr : r < d) (hbound : 2 * d ≤ 3 * r + 1)
    {F : E2 → ℝ} (hFr : ContDiffOn ℝ r F Ω)
    {P : (Fin L → Bool) → Mv2}
    (hPdeg : ∀ s, P s ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d)
    (hPeq : ∀ s, ∀ x ∈ Ω, (∀ k : Fin L, (0 < ℓ k x ↔ s k = true) ∧ ℓ k x ≠ 0) →
      F x = polyEval2 (P s) x)
    {i : Fin L} {v : E2} (hvΩ : v ∈ Ω) (hvi : ℓ i v = 0) :
    ∃ ε > 0, Metric.ball v ε ⊆ Ω ∧
      ∀ x₁ ∈ Metric.ball v ε, ∀ x₂ ∈ Metric.ball v ε,
        ℓ i x₁ = 0 → (∀ k ≠ i, ℓ k x₁ ≠ 0) →
        ℓ i x₂ = 0 → (∀ k ≠ i, ℓ k x₂ ≠ 0) →
        ∀ Q₁ Q₂ : Mv2,
          P (Function.update (fun k ↦ decide (0 < ℓ k x₁)) i true) -
            P (Function.update (fun k ↦ decide (0 < ℓ k x₁)) i false) =
              Q₁ * affineToMvPoly (ℓ i) ^ (r + 1) →
          P (Function.update (fun k ↦ decide (0 < ℓ k x₂)) i true) -
            P (Function.update (fun k ↦ decide (0 < ℓ k x₂)) i false) =
              Q₂ * affineToMvPoly (ℓ i) ^ (r + 1) → Q₁ = Q₂ := by
  classical
  let Iv : Finset (Fin L) := Finset.univ.filter fun k ↦ ℓ k v = 0
  have hiIv : i ∈ Iv := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩
  have hIv_card : Iv.card ≤ 3 := hℓ_card v hvΩ Iv fun k hk ↦ (Finset.mem_filter.mp hk).2
  let J : Finset (Fin L) := Iv.erase i
  have hJ_card : J.card ≤ 2 := by
    have hce : J.card = Iv.card - 1 := Finset.card_erase_of_mem hiIv
    omega
  obtain ⟨ε, hε, hball, hsign⟩ :=
    exists_ball_const_sign hΩ hvΩ (Finset.univ \ Iv) fun k hk ↦ by
      rw [Finset.mem_sdiff, Finset.mem_filter] at hk
      exact fun h ↦ hk.2 ⟨Finset.mem_univ k, h⟩
  refine ⟨ε, hε, hball,
    fun x₁ hx₁ x₂ hx₂ hx₁i hx₁ne hx₂i hx₂ne Q₁ Q₂ hQ₁e hQ₂e ↦ ?_⟩
  let sig (y : E2) : Fin L → Bool := fun k ↦ decide (0 < ℓ k y)
  have hℓi_ne : affineToMvPoly (ℓ i) ^ (r + 1) ≠ 0 :=
    pow_ne_zero (r + 1) (affineToMvPoly_ne_zero (hℓ_ne i))
  have hsig_upd : ∀ y z, y ∈ Metric.ball v ε → z ∈ Metric.ball v ε → ∀ m ∈ Iv,
      (∀ n ∈ Iv, n ≠ m → (0 < ℓ n z ↔ 0 < ℓ n y)) →
      sig z = Function.update (sig y) m (decide (0 < ℓ m z)) := by
    intro y z hy hz m _ hIv; ext n; by_cases hnm : n = m
    · subst hnm; simp [sig]
    · rw [Function.update_of_ne hnm]; simp only [sig, decide_eq_decide]
      exact if hn : n ∈ Iv then hIv n hn hnm else
        (hsign z hz n (Finset.mem_sdiff.mpr ⟨Finset.mem_univ n, hn⟩)).1.trans
          (hsign y hy n (Finset.mem_sdiff.mpr ⟨Finset.mem_univ n, hn⟩)).1.symm
  have hjump_cof : ∀ y z₁ z₂, y ∈ Metric.ball v ε → z₁ ∈ Metric.ball v ε →
      z₂ ∈ Metric.ball v ε → ∀ m ∈ Iv,
      (∀ n ∈ Iv, n ≠ m →
        (0 < ℓ n z₁ ↔ 0 < ℓ n y) ∧ (0 < ℓ n z₂ ↔ 0 < ℓ n y)) →
      ℓ m z₁ * ℓ m z₂ < 0 → ∀ Q,
      P (Function.update (sig y) m true) - P (Function.update (sig y) m false) =
        Q * affineToMvPoly (ℓ m) ^ (r + 1) →
      P (sig z₁) - P (sig z₂) =
        (if 0 < ℓ m z₁ then Q else -Q) * affineToMvPoly (ℓ m) ^ (r + 1) := by
    intro y z₁ z₂ hy hz₁ hz₂ m hm hIv hopp Q hQe
    rw [hsig_upd y z₁ hy hz₁ m hm fun n hn hnm ↦ (hIv n hn hnm).1,
      hsig_upd y z₂ hy hz₂ m hm fun n hn hnm ↦ (hIv n hn hnm).2]
    by_cases h1 : 0 < ℓ m z₁
    · have h2 : ¬ 0 < ℓ m z₂ := by nlinarith
      simp only [h1, h2, decide_true, decide_false, ↓reduceIte, hQe]
    · have h2 : 0 < ℓ m z₂ := by nlinarith
      simp only [h1, h2, decide_true, decide_false, ↓reduceIte, neg_mul]; linear_combination -hQe
  have hjump : ∀ y z₁ z₂, y ∈ Metric.ball v ε → z₁ ∈ Metric.ball v ε →
      z₂ ∈ Metric.ball v ε → ∀ m ∈ Iv, ℓ m y = 0 →
      (∀ n ∈ Iv, n ≠ m →
        ℓ n y ≠ 0 ∧ (0 < ℓ n z₁ ↔ 0 < ℓ n y) ∧ (0 < ℓ n z₂ ↔ 0 < ℓ n y)) →
      ℓ m z₁ * ℓ m z₂ < 0 →
      ∃ Q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d - r - 1),
        P (sig z₁) - P (sig z₂) = Q * affineToMvPoly (ℓ m) ^ (r + 1) := by
    intro y z₁ z₂ hy hz₁ hz₂ m hm hmy hIv hopp
    have hall : ∀ n ≠ m, ℓ n y ≠ 0 := fun n hnm ↦ if hn : n ∈ Iv then (hIv n hn hnm).1
      else (hsign y hy n (Finset.mem_sdiff.mpr ⟨Finset.mem_univ n, hn⟩)).2
    obtain ⟨Q, ⟨hQm, hQe⟩, _⟩ := cofactor_at_simple_point hΩ hdr hFr hPdeg hPeq (hℓ_ne m)
      (hball hy) hmy hall
    exact ⟨if 0 < ℓ m z₁ then Q else -Q,
      by split_ifs <;> [exact hQm; exact Submodule.neg_mem _ hQm],
      hjump_cof y z₁ z₂ hy hz₁ hz₂ m hm (fun n hn hnm ↦ (hIv n hn hnm).2) hopp Q hQe⟩
  have hsame_cof : ∀ x y, x ∈ Metric.ball v ε → y ∈ Metric.ball v ε →
      (∀ n ∈ Iv, n ≠ i → (0 < ℓ n x ↔ 0 < ℓ n y)) → ∀ Qx Qy,
      P (Function.update (sig x) i true) - P (Function.update (sig x) i false) =
        Qx * affineToMvPoly (ℓ i) ^ (r + 1) →
      P (Function.update (sig y) i true) - P (Function.update (sig y) i false) =
        Qy * affineToMvPoly (ℓ i) ^ (r + 1) → Qx = Qy := by
    intro x y hx hy hIv Qx Qy hQx hQy
    have hu : ∀ b, Function.update (sig x) i b = Function.update (sig y) i b := fun b ↦ by
      rw [hsig_upd y x hy hx i hiIv hIv, Function.update_idem]
    rw [hu true, hu false] at hQx; exact mul_right_cancel₀ hℓi_ne (hQx.symm.trans hQy)
  have hJ_cases : J.card = 0 ∨ J.card = 1 ∨ J.card = 2 := by omega
  rcases hJ_cases with hJ0 | hJ1 | hJ2
  · refine hsame_cof x₁ x₂ hx₁ hx₂ (fun n hn hni ↦ ?_) Q₁ Q₂ hQ₁e hQ₂e
    exact (Finset.notMem_empty n ((Finset.card_eq_zero.mp hJ0) ▸
      Finset.mem_erase.mpr ⟨hni, hn⟩)).elim
  · obtain ⟨j, hJj⟩ := Finset.card_eq_one.mp hJ1
    have hjJ : j ∈ J := hJj ▸ Finset.mem_singleton_self j
    have hji : j ≠ i := Finset.ne_of_mem_erase hjJ
    have hjIv : j ∈ Iv := Finset.mem_of_mem_erase hjJ
    have hvj : ℓ j v = 0 := (Finset.mem_filter.mp hjIv).2
    have hIv_eq : ∀ n ∈ Iv, n = i ∨ n = j := fun n hn ↦
      if hni : n = i then Or.inl hni else Or.inr (Finset.mem_singleton.mp
        (hJj ▸ Finset.mem_erase.mpr ⟨hni, hn⟩))
    obtain ⟨ψ, hψ0, hψc, hψi, hψj⟩ := exists_two_line_chart (hℓ_indep hji.symm) hvi hvj
    obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.mp
      ((Metric.isOpen_ball (x := v) (ε := ε)).preimage hψc) (0, 0)
      (by change ψ 0 0 ∈ Metric.ball v ε; rw [hψ0]; exact Metric.mem_ball_self hε)
    let t := δ / 2; have ht : 0 < t := half_pos hδ
    have hB : ∀ {a b}, |a| ≤ t → |b| ≤ t → ψ a b ∈ Metric.ball v ε := fun h1 h2 ↦
      @hδB (_, _) (by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        have hlt : t < δ := half_lt_self hδ
        exact ⟨by simpa [Real.dist_eq] using lt_of_le_of_lt h1 hlt,
          by simpa [Real.dist_eq] using lt_of_le_of_lt h2 hlt⟩)
    have ht0 : |(0 : ℝ)| ≤ t := by simp [ht.le]
    have htt : |t| ≤ t := by rw [abs_of_pos ht]
    have hnt : |-t| ≤ t := by rw [abs_neg, abs_of_pos ht]
    have htop := cofactor_at_simple_point hΩ hdr hFr hPdeg hPeq (hℓ_ne i) (hball (hB ht0 htt))
      (hψi 0 t) fun n hni ↦ if hnj : n = j then hnj ▸ by rw [hψj]; exact ht.ne'
        else (hsign _ (hB ht0 htt) n (Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ n, fun hnIv ↦ (hIv_eq n hnIv).elim hni hnj⟩)).2
    have hbot := cofactor_at_simple_point hΩ hdr hFr hPdeg hPeq (hℓ_ne i) (hball (hB ht0 hnt))
      (hψi 0 (-t)) fun n hni ↦ if hnj : n = j then hnj ▸ by rw [hψj]; linarith
        else (hsign _ (hB ht0 hnt) n (Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ n, fun hnIv ↦ (hIv_eq n hnIv).elim hni hnj⟩)).2
    obtain ⟨Qt, ⟨hQtm, hQte⟩, _⟩ := htop; obtain ⟨Qb, ⟨hQbm, hQbe⟩, _⟩ := hbot
    have hE1 : P (sig (ψ t t)) - P (sig (ψ (-t) t)) = Qt * affineToMvPoly (ℓ i) ^ (r + 1) := by
      simpa [hψi, ht] using hjump_cof (ψ 0 t) (ψ t t) (ψ (-t) t) (hB ht0 htt) (hB htt htt)
        (hB hnt htt) i hiIv (fun n hn hni ↦ by
          rcases hIv_eq n hn with rfl | rfl; · exact (hni rfl).elim
          · simp [hψj]) (by rw [hψi, hψi]; nlinarith) Qt hQte
    have hE3 : P (sig (ψ (-t) (-t))) - P (sig (ψ t (-t))) =
        (-Qb) * affineToMvPoly (ℓ i) ^ (r + 1) := by
      simpa [hψi, not_lt.mpr (neg_nonpos.mpr ht.le)] using hjump_cof (ψ 0 (-t)) (ψ (-t) (-t))
        (ψ t (-t)) (hB ht0 hnt) (hB hnt hnt) (hB htt hnt) i hiIv (fun n hn hni ↦ by
          rcases hIv_eq n hn with rfl | rfl; · exact (hni rfl).elim
          · simp [hψj]) (by rw [hψi, hψi]; nlinarith) Qb hQbe
    obtain ⟨A₂, _, hE2⟩ := hjump (ψ (-t) 0) (ψ (-t) t) (ψ (-t) (-t)) (hB hnt ht0)
      (hB hnt htt) (hB hnt hnt) j hjIv (hψj (-t) 0) (fun n hn hnj ↦ by
        rcases hIv_eq n hn with rfl | rfl
        · exact ⟨by rw [hψi]; linarith, by simp [hψi], by simp [hψi]⟩
        · exact (hnj rfl).elim) (by rw [hψj, hψj]; nlinarith)
    obtain ⟨A₄, _, hE4⟩ := hjump (ψ t 0) (ψ t (-t)) (ψ t t) (hB htt ht0) (hB htt hnt)
      (hB htt htt) j hjIv (hψj t 0) (fun n hn hnj ↦ by
        rcases hIv_eq n hn with rfl | rfl
        · exact ⟨by rw [hψi]; exact ht.ne', by simp [hψi], by simp [hψi]⟩
        · exact (hnj rfl).elim) (by rw [hψj, hψj]; nlinarith)
    have hQtb : Qt = Qb := sub_eq_zero.mp
      (syzygy_free_concurrent_two (q₂ := A₂ + A₄) (by omega)
        (hℓ_indep hji.symm) hvi hvj (Submodule.sub_mem _ hQtm hQbm)
        (by linear_combination -(hE1 + hE2 + hE3 + hE4))).1
    have hmatch : ∀ x ∈ Metric.ball v ε, (∀ n ≠ i, ℓ n x ≠ 0) → ∀ Q,
        P (Function.update (sig x) i true) - P (Function.update (sig x) i false) =
          Q * affineToMvPoly (ℓ i) ^ (r + 1) → Q = Qt := fun x hx hne Q hQe ↦ by
      rcases lt_or_gt_of_ne (hne j hji) with hlt | hgt
      · exact (hsame_cof x (ψ 0 (-t)) hx (hB ht0 hnt) (fun n hn hni ↦ by
          rcases hIv_eq n hn with rfl | rfl; · exact (hni rfl).elim
          · simp [hψj, not_lt.mpr hlt.le, not_lt.mpr (neg_nonpos.mpr ht.le)]) Q Qb hQe hQbe).trans
          hQtb.symm
      · exact hsame_cof x (ψ 0 t) hx (hB ht0 htt) (fun n hn hni ↦ by
          rcases hIv_eq n hn with rfl | rfl; · exact (hni rfl).elim
          · simp [hψj, hgt, ht]) Q Qt hQe hQte
    exact (hmatch x₁ hx₁ hx₁ne Q₁ hQ₁e).trans (hmatch x₂ hx₂ hx₂ne Q₂ hQ₂e).symm
  · obtain ⟨j, k, hjk, hJjk⟩ := Finset.card_eq_two.mp hJ2
    have hjJ : j ∈ J := hJjk ▸ Finset.mem_insert_self j {k}
    have hkJ : k ∈ J := hJjk ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
    have hji : j ≠ i := Finset.ne_of_mem_erase hjJ
    have hki : k ≠ i := Finset.ne_of_mem_erase hkJ
    have hjIv : j ∈ Iv := Finset.mem_of_mem_erase hjJ
    have hkIv : k ∈ Iv := Finset.mem_of_mem_erase hkJ
    have hvj : ℓ j v = 0 := (Finset.mem_filter.mp hjIv).2
    have hvk : ℓ k v = 0 := (Finset.mem_filter.mp hkIv).2
    have hIv_eq : ∀ n ∈ Iv, n = i ∨ n = j ∨ n = k := fun n hn ↦
      if hni : n = i then Or.inl hni else Or.inr <| by
        have hnJ : n ∈ J := Finset.mem_erase.mpr ⟨hni, hn⟩
        rwa [hJjk, Finset.mem_insert, Finset.mem_singleton] at hnJ
    exact vertex_cofactor_eq_three hΩ hℓ_ne hℓ_indep hdr hbound hFr hPdeg hPeq hε hball hsign
      hiIv hjIv hkIv hji hki hjk hvi hvj hvk hIv_eq hjump_cof hjump hsame_cof
      hx₁ hx₂ hx₁i hx₁ne hx₂i hx₂ne hQ₁e hQ₂e

/-- Surjectivity of `crossCutMap` under the pure cross-cut hypotheses (`r < d`,
`2 * d ≤ 3 * r + 1`, convex open domain `Ω`, pairwise linearly independent line directions,
at most 3 concurrent lines). -/
theorem crossCutMap_surjective {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {L : ℕ} {ℓ : Fin L → (EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)}
    (hℓ_ne : ∀ i : Fin L, (ℓ i).linear ≠ 0)
    (hℓ_cross : ∀ i : Fin L, ∃ x ∈ Ω, ℓ i x = 0)
    (hℓ_indep : ∀ ⦃i j : Fin L⦄, i ≠ j →
      LinearIndependent ℝ ![(ℓ i).linear, (ℓ j).linear])
    (hℓ_card : ∀ x ∈ Ω, ∀ s : Finset (Fin L), (∀ i ∈ s, ℓ i x = 0) → s.card ≤ 3)
    {d r : ℕ} (hdr : r < d) (hbound : 2 * d ≤ 3 * r + 1) :
    Function.Surjective (crossCutMap Ω ℓ d r hdr) := by
  classical
  induction L with
  | zero =>
    rintro ⟨f, hf⟩; obtain ⟨F, hFf, _, hFp⟩ := hf
    obtain ⟨p, hp, hpeq⟩ := hFp Fin.elim0
    refine ⟨(⟨p, hp⟩, Fin.elim0), Subtype.ext (funext fun ⟨x, hxΩ⟩ ↦ ?_)⟩
    simp [crossCutMap_apply, ← hFf ⟨x, hxΩ⟩, hpeq x hxΩ fun i ↦ i.elim0]
  | succ L ih =>
    rintro ⟨f, hf⟩; obtain ⟨F, hFf, hFr, hFp⟩ := hf
    have hFp' := hFp
    choose p_fun hp_mem hp_eq using hFp'
    choose P hPdeg hPfun using fun s : Fin (L + 1) → Bool ↦ mem_polyFun2_iff.mp (hp_mem s)
    have hPeq : ∀ s, ∀ x ∈ Ω,
        (∀ k : Fin (L + 1), (0 < ℓ k x ↔ s k = true) ∧ ℓ k x ≠ 0) →
        F x = polyEval2 (P s) x := fun s x hx hs ↦ by rw [hPfun s]; exact hp_eq s x hx hs
    let i₀ : Fin (L + 1) := Fin.last L
    obtain ⟨x_cr, hx_crΩ, hx_cr0⟩ := hℓ_cross i₀
    obtain ⟨x₀, hx₀Ω, hx₀i, hx₀ne⟩ :=
      exists_simple_point_on_line hΩ_open hℓ_indep hx_crΩ hx_cr0
    obtain ⟨Q₀, ⟨hQ₀deg, hQ₀eq⟩, _⟩ :=
      cofactor_at_simple_point hΩ_open hdr hFr hPdeg hPeq (hℓ_ne i₀) hx₀Ω hx₀i hx₀ne
    have hQ₀_global : ∀ y ∈ Ω, ℓ i₀ y = 0 → (∀ j ≠ i₀, ℓ j y ≠ 0) →
        P (Function.update (fun k ↦ decide (0 < ℓ k y)) i₀ true) -
          P (Function.update (fun k ↦ decide (0 < ℓ k y)) i₀ false) =
            Q₀ * affineToMvPoly (ℓ i₀) ^ (r + 1) := by
      intro y hyΩ hyi hyne
      obtain ⟨Qy, ⟨_, hQye⟩, _⟩ := cofactor_at_simple_point hΩ_open hdr hFr hPdeg hPeq
        (hℓ_ne i₀) hyΩ hyi hyne
      suffices h : Q₀ = Qy by rw [h, hQye]
      let γ : ℝ → E2 := fun t ↦ (1 - t) • x₀ + t • y
      have hγΩ : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ⟨h0, h1⟩ ↦
        hΩ_conv hx₀Ω hyΩ (by linarith) h0 (by ring)
      have hγi : ∀ t : ℝ, ℓ i₀ (γ t) = 0 := fun t ↦ by
        rw [affine_segment_apply, hx₀i, hyi]; ring
      let S : Finset ℝ := ((Finset.univ.erase i₀).filter fun j ↦ ℓ j x₀ ≠ ℓ j y).image
        fun j ↦ ℓ j x₀ / (ℓ j x₀ - ℓ j y)
      have hγ_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j ≠ i₀, ℓ j (γ t) = 0 → t ∈ S :=
        fun t _ j hji hz ↦ by
          rw [affine_segment_apply] at hz
          have hden : ℓ j x₀ - ℓ j y ≠ 0 :=
            fun h ↦ hx₀ne j hji (by linear_combination hz + t * h)
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, sub_ne_zero.mp hden⟩,
            (div_eq_iff hden).mpr (by linarith)⟩
      let φ : ℝ → Mv2 := fun t ↦
        if ht : t ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j ≠ i₀, ℓ j (γ t) ≠ 0 then
          Classical.choose (cofactor_at_simple_point hΩ_open hdr hFr hPdeg hPeq (hℓ_ne i₀)
            (hγΩ t ht.1) (hγi t) ht.2).exists
        else 0
      have hφ_spec : ∀ t ∈ Set.Icc (0 : ℝ) 1, (∀ j ≠ i₀, ℓ j (γ t) ≠ 0) →
          P (Function.update (fun k ↦ decide (0 < ℓ k (γ t))) i₀ true) -
            P (Function.update (fun k ↦ decide (0 < ℓ k (γ t))) i₀ false) =
              φ t * affineToMvPoly (ℓ i₀) ^ (r + 1) := fun t ht hne ↦ by
        dsimp only [φ]
        rw [dite_eq_left_of_eq_true (eq_true ⟨ht, hne⟩)]
        exact (Classical.choose_spec (cofactor_at_simple_point hΩ_open hdr hFr hPdeg hPeq
          (hℓ_ne i₀) (hγΩ t ht) (hγi t) hne).exists).2
      have hφ_eq : φ 0 = φ 1 := by
        refine segment_locally_const_eq (S := S) (φ := φ) ?_ ?_ ?_ ?_
        · intro a b ha hab hb hno
          have ha_ne : ∀ j ≠ i₀, ℓ j (γ a) ≠ 0 := fun j hji hz ↦
            hno a (hγ_zero a ⟨ha, hab.trans hb⟩ j hji hz) ⟨le_rfl, hab⟩
          have hb_ne : ∀ j ≠ i₀, ℓ j (γ b) ≠ 0 := fun j hji hz ↦
            hno b (hγ_zero b ⟨ha.trans hab, hb⟩ j hji hz) ⟨hab, le_rfl⟩
          have hsa := hφ_spec a ⟨ha, hab.trans hb⟩ ha_ne
          have hsb := hφ_spec b ⟨ha.trans hab, hb⟩ hb_ne
          have hsign : ∀ b', Function.update (fun k ↦ decide (0 < ℓ k (γ a))) i₀ b' =
              Function.update (fun k ↦ decide (0 < ℓ k (γ b))) i₀ b' := fun b' ↦ by
            ext k; by_cases hki : k = i₀; · subst hki; simp
            · simp only [Function.update_of_ne hki, decide_eq_decide]
              exact affine_sign_const_on_segment hab fun t ht hz ↦
                hno t (hγ_zero t ⟨ha.trans ht.1, ht.2.trans hb⟩ k hki hz) ht
          rw [hsign true, hsign false] at hsa
          exact mul_right_cancel₀ (pow_ne_zero (r + 1) (affineToMvPoly_ne_zero (hℓ_ne i₀)))
            (hsa.symm.trans hsb)
        · intro t _ ht0 ht1
          obtain ⟨ε, hε, _, hveq⟩ :=
            vertex_cofactor_eq hΩ_open hℓ_ne hℓ_indep hℓ_card hdr hbound
              hFr hPdeg hPeq (hγΩ t ⟨ht0.le, ht1.le⟩) (hγi t)
          obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.mp
            ((Metric.isOpen_ball (x := γ t) (ε := ε)).preimage
              (((continuous_const.sub continuous_id).smul continuous_const).add
                (continuous_id.smul continuous_const) : Continuous γ)) t
            (Metric.mem_ball_self hε)
          refine ⟨δ, hδ, fun a b ha hat htb hb had hbd haS hbS ↦ ?_⟩
          have haI : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, (hat.trans (htb.trans_le hb)).le⟩
          have hbI : b ∈ Set.Icc (0 : ℝ) 1 := ⟨(ha.trans_lt (hat.trans htb)).le, hb⟩
          have ha_ok : ∀ j ≠ i₀, ℓ j (γ a) ≠ 0 :=
            fun j hji hz ↦ haS (hγ_zero a haI j hji hz)
          have hb_ok : ∀ j ≠ i₀, ℓ j (γ b) ≠ 0 :=
            fun j hji hz ↦ hbS (hγ_zero b hbI j hji hz)
          exact hveq (γ a) (@hδB a (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                                       constructor <;> linarith))
            (γ b) (@hδB b (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                              constructor <;> linarith))
            (hγi a) ha_ok (hγi b) hb_ok _ _ (hφ_spec a haI ha_ok) (hφ_spec b hbI hb_ok)
        · intro h0S; obtain ⟨j, hj, h0eq⟩ := Finset.mem_image.mp h0S
          obtain ⟨hj', hne⟩ := Finset.mem_filter.mp hj
          exact hx₀ne j (Finset.ne_of_mem_erase hj')
            ((div_eq_zero_iff.mp h0eq).resolve_right (sub_ne_zero.mpr hne))
        · intro h1S; obtain ⟨j, hj, h1eq⟩ := Finset.mem_image.mp h1S
          obtain ⟨hj', hne⟩ := Finset.mem_filter.mp hj
          have := (div_eq_iff (sub_ne_zero.mpr hne)).mp h1eq
          exact hyne j (Finset.ne_of_mem_erase hj') (by linarith)
      have h0sp := hφ_spec 0 ⟨le_rfl, zero_le_one⟩ (by simpa [γ] using hx₀ne)
      have h1sp := hφ_spec 1 ⟨zero_le_one, le_rfl⟩ (by simpa [γ] using hyne)
      simp only [γ, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at h0sp h1sp
      exact (mul_right_cancel₀ (pow_ne_zero (r + 1) (affineToMvPoly_ne_zero (hℓ_ne i₀)))
        (hQ₀eq.symm.trans h0sp)).trans (hφ_eq.trans (mul_right_cancel₀
        (pow_ne_zero (r + 1) (affineToMvPoly_ne_zero (hℓ_ne i₀))) (h1sp.symm.trans hQye)))
    let F' : E2 → ℝ := fun x ↦ F x - polyEval2 Q₀ x * posPow (r + 1) (ℓ i₀ x)
    have hF'r : ContDiffOn ℝ r F' Ω := hFr.sub
      (contDiff_mul_posPow_affine ((contDiff_polyEval2 Q₀).of_le le_top) (ℓ i₀)).contDiffOn
    have hQ₀L_deg : Q₀ * affineToMvPoly (ℓ i₀) ^ (r + 1) ∈
        MvPolynomial.restrictTotalDegree (Fin 2) ℝ d := by
      rw [MvPolynomial.mem_restrictTotalDegree]
      have h1 := (MvPolynomial.mem_restrictTotalDegree (Fin 2) (d - r - 1) Q₀).mp hQ₀deg
      have h2 := (MvPolynomial.totalDegree_pow (affineToMvPoly (ℓ i₀)) (r + 1)).trans
        (Nat.mul_le_mul_left (r + 1) (totalDegree_affineToMvPoly_le (ℓ i₀)))
      exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have hF'mem : (fun x : Ω ↦ F' x.1) ∈ crossCutSplineSpace Ω (Fin.init ℓ) d r := by
      refine ⟨F', fun _ ↦ rfl, hF'r, fun s' ↦ ?_⟩
      let U : Set E2 :=
        {x ∈ Ω | ∀ j : Fin L,
          (0 < ℓ j.castSucc x ↔ s' j = true) ∧ ℓ j.castSucc x ≠ 0}
      have hU_open : IsOpen U := Metric.isOpen_iff.mpr fun y hy ↦ by
        obtain ⟨ε, hε, hball, hsign⟩ := exists_ball_const_sign hΩ_open hy.1
          (Finset.univ.image Fin.castSucc) fun k hk ↦ by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk; exact (hy.2 j).2
        refine ⟨ε, hε, fun z hz ↦ ⟨hball hz, fun j ↦ ?_⟩⟩
        have hsj := hsign z hz j.castSucc (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
        exact ⟨hsj.1.trans (hy.2 j).1, hsj.2⟩
      have hsnoc_eq : ∀ (x : E2) (b : Bool), x ∈ U →
          (0 < ℓ i₀ x ↔ b = true) → ℓ i₀ x ≠ 0 →
          F x = polyEval2 (P (Fin.snoc s' b)) x := fun x b hxU hb hne ↦
        hPeq (Fin.snoc s' b) x hxU.1 fun k ↦ Fin.lastCases (by simpa [i₀] using ⟨hb, hne⟩)
          (fun j ↦ by simpa [Fin.snoc_castSucc] using hxU.2 j) k
      by_cases hU0 : ∃ y ∈ U, ℓ i₀ y = 0
      · obtain ⟨y, hyU, hy0⟩ := hU0
        have hyne : ∀ k ≠ i₀, ℓ k y ≠ 0 := fun k hk ↦
          Fin.lastCases (fun h ↦ (h rfl).elim) (fun j _ ↦ (hyU.2 j).2) k hk
        have hupd : ∀ b : Bool, Function.update (fun k ↦ decide (0 < ℓ k y)) i₀ b =
            Fin.snoc s' b := fun b ↦ by
          ext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k
          · simp [i₀]
          · simp [i₀, Fin.snoc_castSucc, (hyU.2 j).1]
        have hjump := hQ₀_global y hyU.1 hy0 hyne
        rw [hupd true, hupd false] at hjump
        refine ⟨polyEval2 (P (Fin.snoc s' false)),
          mem_polyFun2_iff.mpr ⟨_, hPdeg _, rfl⟩, fun x hxΩ hxs ↦ ?_⟩
        have hxU : x ∈ U := ⟨hxΩ, hxs⟩
        have hpos_eq : ∀ z ∈ U, 0 < ℓ i₀ z → F' z = polyEval2 (P (Fin.snoc s' false)) z :=
          fun z hzU hzpos ↦ by
            simp only [F', hsnoc_eq z true hzU (by simp [hzpos]) hzpos.ne',
              posPow_of_nonneg hzpos.le]
            have h1 := congrArg (fun M ↦ polyEval2 M z) hjump
            simp only [map_sub, Pi.sub_apply, polyEval2_mul, polyEval2_pow,
              polyEval2_affineToMvPoly] at h1
            linarith
        rcases lt_trichotomy (ℓ i₀ x) 0 with hneg | hz | hpos
        · simp only [F', posPow_of_neg hneg, mul_zero, sub_zero]
          exact hsnoc_eq x false hxU (by simp [not_lt.mpr hneg.le]) hneg.ne
        · exact eq_on_line_of_cont_pos hU_open (hℓ_ne i₀) hxU hz
            (hF'r.continuousOn.continuousAt (hΩ_open.mem_nhds hxΩ))
            (contDiff_polyEval2 _).continuous.continuousAt hpos_eq
        · exact hpos_eq x hxU hpos
      · push Not at hU0
        by_cases hUne : U.Nonempty
        · obtain ⟨y₀, hy₀U⟩ := hUne
          let b : Bool := decide (0 < ℓ i₀ y₀)
          let Pb : Mv2 :=
            P (Fin.snoc s' b) - if b = true then Q₀ * affineToMvPoly (ℓ i₀) ^ (r + 1) else 0
          have hPb_deg : Pb ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d :=
            Submodule.sub_mem _ (hPdeg _)
              (by split_ifs <;> [exact hQ₀L_deg; exact Submodule.zero_mem _])
          refine ⟨polyEval2 Pb, mem_polyFun2_iff.mpr ⟨Pb, hPb_deg, rfl⟩,
            fun x hxΩ hxs ↦ ?_⟩
          have hxU : x ∈ U := ⟨hxΩ, hxs⟩
          have hsegU : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • y₀ + t • x ∈ U :=
            fun t ⟨h0, h1⟩ ↦
            ⟨hΩ_conv hy₀U.1 hxΩ (by linarith) h0 (by ring), fun j ↦ by
              rw [affine_segment_apply]
              by_cases hsj : s' j = true
              · have h1' : 0 < ℓ j.castSucc y₀ := (hy₀U.2 j).1.mpr hsj
                have h2' : 0 < ℓ j.castSucc x := (hxs j).1.mpr hsj
                have hpos : 0 < (1 - t) * ℓ j.castSucc y₀ + t * ℓ j.castSucc x := by
                  rcases eq_or_lt_of_le h0 with rfl | ht0
                  · simpa using h1'
                  · nlinarith
                exact ⟨by simp [hsj, hpos], hpos.ne'⟩
              · have h1' : ℓ j.castSucc y₀ < 0 :=
                  lt_of_le_of_ne (not_lt.mp fun h ↦ hsj ((hy₀U.2 j).1.mp h)) (hy₀U.2 j).2
                have h2' : ℓ j.castSucc x < 0 :=
                  lt_of_le_of_ne (not_lt.mp fun h ↦ hsj ((hxs j).1.mp h)) (hxs j).2
                have hneg : (1 - t) * ℓ j.castSucc y₀ + t * ℓ j.castSucc x < 0 := by
                  rcases eq_or_lt_of_le h0 with rfl | ht0
                  · simpa using h1'
                  · nlinarith
                exact ⟨by simp [hsj, not_lt.mpr hneg.le], hneg.ne⟩⟩
          have hsign_x : 0 < ℓ i₀ x ↔ b = true := by
            have :=
              affine_sign_const_on_segment (ℓ := ℓ i₀) (x₁ := y₀) (x₂ := x) zero_le_one
                fun t ht ↦ hU0 _ (hsegU t ht)
            simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at this
            simpa [b] using this.symm
          have hFx := hsnoc_eq x b hxU hsign_x (hU0 x hxU)
          simp only [F', Pb, map_sub, Pi.sub_apply, hFx]
          cases hb : b
          · simp only [Bool.false_eq_true, ↓reduceIte, map_zero, Pi.zero_apply, sub_zero]
            rw [posPow_of_neg (lt_of_le_of_ne (not_lt.mp (by simp [hsign_x, hb])) (hU0 x hxU)),
              mul_zero, sub_zero]
          · simp only [↓reduceIte, posPow_of_nonneg (hsign_x.mpr hb).le, polyEval2_mul,
              polyEval2_pow, polyEval2_affineToMvPoly]
        · refine ⟨0, Submodule.zero_mem _, fun x hxΩ hxs ↦ (hUne ⟨x, hxΩ, hxs⟩).elim⟩
    have hcard' : ∀ x ∈ Ω, ∀ s : Finset (Fin L),
        (∀ i ∈ s, Fin.init ℓ i x = 0) → s.card ≤ 3 :=
      fun x hx s hs ↦ by
        have := hℓ_card x hx (s.map (Fin.castSuccEmb)) fun k hk ↦ by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk; exact hs j hj
        simpa using this
    obtain ⟨⟨p, q'⟩, hih⟩ := ih (fun i ↦ hℓ_ne i.castSucc)
      (fun i ↦ hℓ_cross i.castSucc)
      (fun i j hij ↦ hℓ_indep (Fin.castSucc_injective L |>.ne hij)) hcard' ⟨_, hF'mem⟩
    let qLast : polyFun2 (d - r - 1) :=
      ⟨polyEval2 Q₀, mem_polyFun2_iff.mpr ⟨Q₀, hQ₀deg, rfl⟩⟩
    refine ⟨(p, Fin.snoc q' qLast), Subtype.ext (funext fun ⟨x, hxΩ⟩ ↦ ?_)⟩
    have hxih : p.1 x + ∑ i : Fin L, (q' i).1 x * posPow (r + 1) (ℓ i.castSucc x) = F' x := by
      simpa [crossCutMap_apply, Fin.init] using congrFun (congrArg Subtype.val hih) ⟨x, hxΩ⟩
    simp only [crossCutMap_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have hqL : qLast.1 x = polyEval2 Q₀ x := rfl
    rw [hqL, ← add_assoc, hxih]; simp [F', i₀, hFf ⟨x, hxΩ⟩]

/-! ### 4. Pure Cross-Cut Equivalence and Dimension Formula -/

/-- **Pure Cross-Cut Spline Equivalence**: on a convex nonempty open planar domain `Ω` cut by `L`
lines with pairwise linearly independent linear parts and at most 3 lines concurrent at any point
of `Ω`, when `r < d` and `2 * d ≤ 3 * r + 1`, `crossCutMap` is a linear isomorphism. -/
noncomputable def crossCutEquiv (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_ne : Ω.Nonempty)
    {L : ℕ} (ℓ : Fin L → (EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ))
    (hℓ_ne : ∀ i : Fin L, (ℓ i).linear ≠ 0)
    (hℓ_cross : ∀ i : Fin L, ∃ x ∈ Ω, ℓ i x = 0)
    (hℓ_indep : ∀ ⦃i j : Fin L⦄, i ≠ j →
      LinearIndependent ℝ ![(ℓ i).linear, (ℓ j).linear])
    (hℓ_card : ∀ x ∈ Ω, ∀ s : Finset (Fin L), (∀ i ∈ s, ℓ i x = 0) → s.card ≤ 3)
    (d r : ℕ) (hdr : r < d) (hbound : 2 * d ≤ 3 * r + 1) :
    (polyFun2 d × (Fin L → polyFun2 (d - r - 1))) ≃ₗ[ℝ] crossCutSplineSpace Ω ℓ d r :=
  LinearEquiv.ofBijective (crossCutMap Ω ℓ d r hdr)
    ⟨crossCutMap_injective hΩ_open hΩ_ne hℓ_ne hℓ_cross hℓ_indep hdr,
     crossCutMap_surjective hΩ_open hΩ_conv hℓ_ne hℓ_cross hℓ_indep hℓ_card hdr hbound⟩

@[simp, grind =]
theorem crossCutEquiv_apply (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_ne : Ω.Nonempty)
    {L : ℕ} (ℓ : Fin L → (EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ))
    (hℓ_ne : ∀ i : Fin L, (ℓ i).linear ≠ 0)
    (hℓ_cross : ∀ i : Fin L, ∃ x ∈ Ω, ℓ i x = 0)
    (hℓ_indep : ∀ ⦃i j : Fin L⦄, i ≠ j →
      LinearIndependent ℝ ![(ℓ i).linear, (ℓ j).linear])
    (hℓ_card : ∀ x ∈ Ω, ∀ s : Finset (Fin L), (∀ i ∈ s, ℓ i x = 0) → s.card ≤ 3)
    (d r : ℕ) (hdr : r < d) (hbound : 2 * d ≤ 3 * r + 1)
    (pq : polyFun2 d × (Fin L → polyFun2 (d - r - 1))) :
    crossCutEquiv Ω hΩ_open hΩ_conv hΩ_ne ℓ hℓ_ne hℓ_cross hℓ_indep hℓ_card
      d r hdr hbound pq = crossCutMap Ω ℓ d r hdr pq := rfl

/-- **Pure Cross-Cut Spline Dimension Theorem**: under the hypotheses of `crossCutEquiv`,
`finrank ℝ (crossCutSplineSpace Ω ℓ d r) = (d + 2).choose 2 + L * (d - r + 1).choose 2`. -/
theorem finrank_crossCutSplineSpace (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_ne : Ω.Nonempty)
    {L : ℕ} (ℓ : Fin L → (EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ))
    (hℓ_ne : ∀ i : Fin L, (ℓ i).linear ≠ 0)
    (hℓ_cross : ∀ i : Fin L, ∃ x ∈ Ω, ℓ i x = 0)
    (hℓ_indep : ∀ ⦃i j : Fin L⦄, i ≠ j →
      LinearIndependent ℝ ![(ℓ i).linear, (ℓ j).linear])
    (hℓ_card : ∀ x ∈ Ω, ∀ s : Finset (Fin L), (∀ i ∈ s, ℓ i x = 0) → s.card ≤ 3)
    (d r : ℕ) (hdr : r < d) (hbound : 2 * d ≤ 3 * r + 1) :
    Module.finrank ℝ (crossCutSplineSpace Ω ℓ d r) =
      (d + 2).choose 2 + L * (d - r + 1).choose 2 := by
  rw [← (crossCutEquiv Ω hΩ_open hΩ_conv hΩ_ne ℓ hℓ_ne hℓ_cross hℓ_indep hℓ_card
        d r hdr hbound).finrank_eq,
    Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, finrank_polyFun2, finrank_polyFun2,
    show d - r - 1 + 2 = d - r + 1 by omega]

/-! ### 5. Nontrivial Witnesses -/

/-- Nontrivial 1-line witness on `ℝ²` for `(d, r) = (2, 1)`: exact dimension `7` and
`x ↦ (x 0)_+^2` is a non-polynomial cross-cut spline. -/
theorem exists_one_line_crossCut_witness :
    let ℓ : Fin 1 → (EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :=
      ![(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap.toAffineMap]
    Module.finrank ℝ (crossCutSplineSpace Set.univ ℓ 2 1) = 7 ∧
    ∃ f : Set.univ → ℝ, f ∈ crossCutSplineSpace Set.univ ℓ 2 1 ∧
      ∀ p ∈ polyFun2 2, ∃ x : Set.univ, f x ≠ p x.1 := by
  intro ℓ
  have hℓ_ne : ∀ i : Fin 1, (ℓ i).linear ≠ 0 := fun i h ↦ by
    fin_cases i
    have := congrArg (fun L : E2 →ₗ[ℝ] ℝ ↦ L (EuclideanSpace.single 0 1)) h
    simp [ℓ] at this
  have hℓ_cross : ∀ i : Fin 1, ∃ x ∈ (Set.univ : Set E2), ℓ i x = 0 :=
    fun i ↦ ⟨0, trivial, by fin_cases i; simp [ℓ]⟩
  have hℓ_indep : ∀ ⦃i j : Fin 1⦄, i ≠ j →
      LinearIndependent ℝ ![(ℓ i).linear, (ℓ j).linear] :=
    fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
  have hℓ_card : ∀ x ∈ (Set.univ : Set E2), ∀ s : Finset (Fin 1),
      (∀ i ∈ s, ℓ i x = 0) → s.card ≤ 3 :=
    fun _ _ s _ ↦ (Finset.card_le_univ s).trans (by decide)
  refine ⟨by
    rw [finrank_crossCutSplineSpace Set.univ isOpen_univ convex_univ Set.univ_nonempty ℓ
      hℓ_ne hℓ_cross hℓ_indep hℓ_card 2 1 (by omega) (by omega)]
    decide, ?_⟩
  let q1 : polyFun2 (2 - 1 - 1) :=
    ⟨fun _ ↦ 1, mem_polyFun2_iff.mpr ⟨1, by rw [MvPolynomial.mem_restrictTotalDegree]; simp,
      by ext x; simp⟩⟩
  refine ⟨(crossCutMap Set.univ ℓ 2 1 (by omega) (0, fun _ ↦ q1)).1,
    (crossCutMap Set.univ ℓ 2 1 (by omega) (0, fun _ ↦ q1)).2, fun p hp ↦ ?_⟩
  by_contra! hpeq
  have hinj := crossCutMap_injective isOpen_univ Set.univ_nonempty hℓ_ne hℓ_cross hℓ_indep
    (d := 2) (r := 1) (by omega) (show crossCutMap Set.univ ℓ 2 1 (by omega) (0, fun _ ↦ q1) =
      crossCutMap Set.univ ℓ 2 1 (by omega) (⟨p, hp⟩, 0) from Subtype.ext (funext fun x ↦ by
        rw [hpeq x, crossCutMap_apply]; simp))
  have h01 := congrFun (congrArg (fun u ↦ (u.2 0).1) hinj) 0; simp [q1] at h01

/-- Nontrivial 3-concurrent-line witness on the unit disk `Metric.ball 0 1` for `(d, r) = (5, 3)`:
exact dimension `30` and `x ↦ (x 0)_+^4` is a non-polynomial cross-cut spline. -/
theorem exists_three_concurrent_lines_crossCut_witness :
    let e₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
    let e₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
    let ℓ : Fin 3 → (EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :=
      ![e₀.toAffineMap, e₁.toAffineMap, (e₀ + e₁).toAffineMap]
    Module.finrank ℝ (crossCutSplineSpace (Metric.ball 0 1) ℓ 5 3) = 30 ∧
    ∃ f : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ,
      f ∈ crossCutSplineSpace (Metric.ball 0 1) ℓ 5 3 ∧
      ∀ p ∈ polyFun2 5, ∃ x : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        f x ≠ p x.1 := by
  intro e₀ e₁ ℓ
  have hne : (Metric.ball (0 : E2) 1).Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hℓ_ne : ∀ i : Fin 3, (ℓ i).linear ≠ 0 := fun i h ↦ by
    fin_cases i <;>
    · have h0 := congrArg (fun L : E2 →ₗ[ℝ] ℝ ↦ L (EuclideanSpace.single 0 1)) h
      have h1 := congrArg (fun L : E2 →ₗ[ℝ] ℝ ↦ L (EuclideanSpace.single 1 1)) h
      simp [ℓ, e₀, e₁] at h0 h1
  have hℓ_cross : ∀ i : Fin 3, ∃ x ∈ Metric.ball (0 : E2) 1, ℓ i x = 0 :=
    fun i ↦ ⟨0, Metric.mem_ball_self zero_lt_one, by fin_cases i <;> simp [ℓ, e₀, e₁]⟩
  have hℓ_indep : ∀ ⦃i j : Fin 3⦄, i ≠ j →
      LinearIndependent ℝ ![(ℓ i).linear, (ℓ j).linear] := by
    intro i j hij; rw [linearIndependent_pair_iff_det_ne_zero]
    fin_cases i <;> fin_cases j <;> simp_all [ℓ, e₀, e₁]
  have hℓ_card : ∀ x ∈ Metric.ball (0 : E2) 1, ∀ s : Finset (Fin 3),
      (∀ i ∈ s, ℓ i x = 0) → s.card ≤ 3 :=
    fun _ _ s _ ↦ (Finset.card_le_univ s).trans (by decide)
  refine ⟨by
    rw [finrank_crossCutSplineSpace (Metric.ball 0 1) Metric.isOpen_ball (convex_ball 0 1)
      hne ℓ hℓ_ne hℓ_cross hℓ_indep hℓ_card 5 3 (by omega) (by omega)]
    decide, ?_⟩
  let q1 : polyFun2 (5 - 3 - 1) :=
    ⟨fun _ ↦ 1, mem_polyFun2_iff.mpr ⟨1, by rw [MvPolynomial.mem_restrictTotalDegree]; simp,
      by ext x; simp⟩⟩
  let qvec : Fin 3 → polyFun2 (5 - 3 - 1) := fun i ↦ if i = 0 then q1 else 0
  refine ⟨(crossCutMap (Metric.ball 0 1) ℓ 5 3 (by omega) (0, qvec)).1,
    (crossCutMap (Metric.ball 0 1) ℓ 5 3 (by omega) (0, qvec)).2, fun p hp ↦ ?_⟩
  by_contra! hpeq
  have hinj := crossCutMap_injective Metric.isOpen_ball hne hℓ_ne hℓ_cross hℓ_indep
    (d := 5) (r := 3) (by omega)
    (show crossCutMap (Metric.ball 0 1) ℓ 5 3 (by omega) (0, qvec) =
      crossCutMap (Metric.ball 0 1) ℓ 5 3 (by omega) (⟨p, hp⟩, 0) from
      Subtype.ext (funext fun x ↦ by rw [hpeq x, crossCutMap_apply]; simp))
  have h01 := congrFun (congrArg (fun u ↦ (u.2 0).1) hinj) 0; simp [qvec, q1] at h01

end SimplexSpline

end
