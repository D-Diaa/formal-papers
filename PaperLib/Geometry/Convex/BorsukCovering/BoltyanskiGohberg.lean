/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Convex.BorsukCovering.Metric
public import PaperLib.Geometry.Convex.Homothetic

import Mathlib.Analysis.Convex.Radon
import TauCeti.Analysis.Normed.Module.Convex

/-!
# Bohnenblust Enlargement, Boltyanski–Gohberg Conjecture, and Minkowski Cube Witnesses

This module builds on `PaperLib.Geometry.Convex.BorsukCovering.Metric` to establish:

1. **Bohnenblust circumradius & full-dimensional convex-body enlargement**:
   `PaperLib.Metric.exists_mem_subset_closedBall_diam_mul_div` via `Convex.helly_theorem_compact'`,
   and `PaperLib.Metric.exists_isConvexBody_superset_diam_eq` yielding finiteness
   `PaperLib.Metric.borsukNumber_lt_top_of_isBounded_of_diam_pos` for bounded sets of positive
   diameter in finite-dimensional real normed spaces.
2. **Affine parallelotopes, Boltyanski–Gohberg conjecture, and cube witnesses**:
   * `PaperLib.Convex.IsParallelotope` (with `isConvexBody`, `closedBall_pi`, `symmUnitCube`).
   * `PaperLib.Metric.BoltyanskiGohbergConjecture` and its proof in dimension `1`
     (`PaperLib.Metric.boltyanskiGohbergConjecture_one`).
   * Exact Minkowski cube witnesses `PaperLib.Metric.borsukNumber_symmUnitCube_minkowski`
     (`= 2 ^ n`), `PaperLib.Metric.isBorsukCover_symmUnitCube_minkowski`, and
     `PaperLib.Metric.not_isBorsukCover_symmUnitCube_minkowski` (for `k < 2 ^ n`, in particular
     `2 ^ n - 1`).

## Main declarations

* `PaperLib.Metric.exists_mem_subset_closedBall_diam_mul_div`,
  `PaperLib.Metric.exists_isConvexBody_superset_diam_eq`,
  `PaperLib.Metric.borsukNumber_lt_top_of_isBounded_of_diam_pos`.
* `PaperLib.Convex.IsParallelotope`, `PaperLib.Convex.isParallelotope_def`,
  `PaperLib.Convex.isParallelotope_iff`, `PaperLib.Convex.IsParallelotope.isConvexBody`,
  `PaperLib.Convex.isParallelotope_closedBall_pi`, `PaperLib.Convex.isParallelotope_symmUnitCube`,
  `PaperLib.Convex.isCenteredSymmetricConvexBody_symmUnitCube`.
* `PaperLib.Metric.BoltyanskiGohbergConjecture`,
  `PaperLib.Metric.boltyanskiGohbergConjecture_def`,
  `PaperLib.Metric.boltyanskiGohbergConjecture_iff`,
  `PaperLib.Metric.boltyanskiGohbergConjecture_one`.
* `PaperLib.Metric.isBorsukCover_symmUnitCube_minkowski`,
  `PaperLib.Metric.not_isBorsukCover_symmUnitCube_minkowski`,
  `PaperLib.Metric.borsukNumber_symmUnitCube_minkowski`.
-/

public section

open Set Metric
open scoped Pointwise Topology

/-! ### Section 1: Bohnenblust Circumradius & Full-Dimensional Convex-Body Enlargement -/

namespace PaperLib.Metric

section Bohnenblust

/-- **Bohnenblust's circumradius theorem**: in a finite-dimensional real normed space `E` of
dimension `n = Module.finrank ℝ E`, every bounded set `S` is contained in a closed ball of radius
`(n / (n + 1)) * Metric.diam S`. -/
theorem exists_mem_subset_closedBall_diam_mul_div {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (hS : Bornology.IsBounded S) :
    ∃ c : E, S ⊆ closedBall c
      ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1) * diam S) := by
  classical
  set n : ℕ := Module.finrank ℝ E
  set r : ℝ := (n : ℝ) / ((n : ℝ) + 1) * diam S
  rcases S.eq_empty_or_nonempty with rfl | _
  · exact ⟨0, empty_subset _⟩
  by_cases hn : n = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hn
    refine ⟨0, fun x _ ↦ ?_⟩
    rw [mem_closedBall, Subsingleton.elim x 0, dist_self]
    positivity
  have hne : (⋂ x : S, closedBall (x : E) r).Nonempty := by
    refine Convex.helly_theorem_compact'
      (fun x : S ↦ convex_closedBall (x : E) r)
      (fun x : S ↦ isCompact_closedBall (x : E) r) fun I hI ↦ ?_
    rcases I.eq_empty_or_nonempty with rfl | hIne
    · exact ⟨0, by simp⟩
    let m : ℕ := I.card
    have hm_pos : 0 < m := Finset.card_pos.mpr hIne
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    let c : E := (m : ℝ)⁻¹ • ∑ x ∈ I, (x : E)
    refine ⟨c, mem_iInter₂.mpr fun y hy ↦ mem_closedBall.mpr ?_⟩
    have hc_sub : c - (y : E) = (m : ℝ)⁻¹ • ∑ x ∈ I.erase y, ((x : E) - (y : E)) := by
      have hsum : ∑ x ∈ I, ((x : E) - (y : E)) = ∑ x ∈ I.erase y, ((x : E) - (y : E)) := by
        rw [← Finset.add_sum_erase I (fun x : S ↦ (x : E) - (y : E)) hy, sub_self, zero_add]
      rw [← hsum, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_sub, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hm_ne, one_smul]
    have hnorm : ‖∑ x ∈ I.erase y, ((x : E) - (y : E))‖ ≤ ((m - 1 : ℕ) : ℝ) * diam S := by
      calc ‖∑ x ∈ I.erase y, ((x : E) - (y : E))‖
          ≤ ∑ x ∈ I.erase y, ‖(x : E) - (y : E)‖ := norm_sum_le _ _
        _ ≤ ∑ _x ∈ I.erase y, diam S := Finset.sum_le_sum fun x _ ↦ by
            rw [← dist_eq_norm]; exact dist_le_diam_of_mem hS x.2 y.2
        _ = ((m - 1 : ℕ) : ℝ) * diam S := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hy, nsmul_eq_mul]
    have hcoef : ((m - 1 : ℕ) : ℝ) / (m : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by
      rw [Nat.cast_sub hm_pos, Nat.cast_one, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmn : (m : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hI
      nlinarith
    rw [dist_eq_norm, hc_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (m : ℝ)⁻¹ * ‖∑ x ∈ I.erase y, ((x : E) - (y : E))‖
        ≤ (m : ℝ)⁻¹ * (((m - 1 : ℕ) : ℝ) * diam S) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = ((m - 1 : ℕ) : ℝ) / (m : ℝ) * diam S := by ring
      _ ≤ (n : ℝ) / ((n : ℝ) + 1) * diam S := mul_le_mul_of_nonneg_right hcoef diam_nonneg
  obtain ⟨c, hc⟩ := hne
  exact ⟨c, fun x hx ↦ mem_closedBall.mpr
    (by rw [dist_comm]; exact mem_closedBall.mp (mem_iInter.mp hc ⟨x, hx⟩))⟩

/-- **Full-dimensional convex-body enlargement**: in a finite-dimensional real normed space `E`,
every bounded set `S` with `0 < Metric.diam S` is contained in a full-dimensional convex body
`K` having the exact same metric diameter `Metric.diam K = Metric.diam S`. -/
theorem exists_isConvexBody_superset_diam_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS : Bornology.IsBounded S) (hdiam : 0 < diam S) :
    ∃ K : Set E, S ⊆ K ∧ Convex.IsConvexBody K ∧ diam K = diam S := by
  have : Nontrivial E := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hdiam.ne' (diam_subsingleton fun x _ y _ ↦ Subsingleton.elim x y)
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
  obtain ⟨c, hc⟩ := exists_mem_subset_closedBall_diam_mul_div hS
  set r₀ : ℝ := (n : ℝ) / ((n : ℝ) + 1) * diam S
  set ρ : ℝ := diam S / ((n : ℝ) + 1)
  have hρ_pos : 0 < ρ := div_pos hdiam (by positivity)
  have hr₀_ρ : r₀ + ρ = diam S := by dsimp only [r₀, ρ]; field_simp
  have h2ρ : 2 * ρ ≤ diam S := by
    dsimp only [ρ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  let K : Set E := closure (convexHull ℝ (S ∪ closedBall c ρ))
  have hK_sub : S ⊆ K := subset_union_left.trans ((subset_convexHull ℝ _).trans subset_closure)
  have hball_sub : closedBall c ρ ⊆ K :=
    subset_union_right.trans ((subset_convexHull ℝ _).trans subset_closure)
  have hK_bdd : Bornology.IsBounded K :=
    (isBounded_convexHull.mpr (hS.union isBounded_closedBall)).closure
  have hK_comp : IsCompact K :=
    (isBounded_convexHull.mpr (hS.union isBounded_closedBall)).isCompact_closure
  have hK_int : (interior K).Nonempty := ⟨c, interior_mono hball_sub (by
    rw [mem_interior_iff_mem_nhds]
    exact closedBall_mem_nhds c hρ_pos)⟩
  have hK_diam : diam K = diam S := by
    refine le_antisymm ?_ (diam_mono hK_sub hK_bdd)
    have hdiam_eq : diam K = diam (S ∪ closedBall c ρ) := by
      dsimp only [K]
      rw [← closedConvexHull_eq_closure_convexHull]
      exact TauCeti.diam_closedConvexHull
    rw [hdiam_eq]
    refine diam_le_of_forall_dist_le hdiam.le fun x hx y hy ↦ ?_
    rcases hx with hxS | hxB <;> rcases hy with hyS | hyB
    · exact dist_le_diam_of_mem hS hxS hyS
    · calc dist x y ≤ dist x c + dist c y := dist_triangle x c y
        _ ≤ r₀ + ρ := add_le_add (mem_closedBall.mp (hc hxS))
            (by rw [dist_comm]; exact mem_closedBall.mp hyB)
        _ = diam S := hr₀_ρ
    · calc dist x y ≤ dist x c + dist c y := dist_triangle x c y
        _ ≤ ρ + r₀ := add_le_add (mem_closedBall.mp hxB)
            (by rw [dist_comm]; exact mem_closedBall.mp (hc hyS))
        _ = diam S := by linarith [hr₀_ρ]
    · calc dist x y ≤ dist x c + dist c y := dist_triangle x c y
        _ ≤ ρ + ρ := add_le_add (mem_closedBall.mp hxB)
            (by rw [dist_comm]; exact mem_closedBall.mp hyB)
        _ ≤ diam S := by linarith [h2ρ]
  exact ⟨K, hK_sub, ⟨(convex_convexHull ℝ _).closure, hK_comp, hK_int⟩, hK_diam⟩

/-- Finiteness of `Metric.borsukNumber S` for every bounded set `S` of positive diameter in a
finite-dimensional real normed space. -/
theorem borsukNumber_lt_top_of_isBounded_of_diam_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (hS : Bornology.IsBounded S)
    (hdiam : 0 < diam S) : borsukNumber S < ⊤ := by
  obtain ⟨K, hSK, hK, hKdiam⟩ := exists_isConvexBody_superset_diam_eq hS hdiam
  have hle : borsukNumber S ≤ borsukNumber K :=
    borsukNumber_le_of_subset_of_diam_eq hSK hK.isBounded hKdiam.le
  have hK_cl : closure (convexHull ℝ K) = K := by
    rw [hK.convex.convexHull_eq, hK.isClosed.closure_eq]
  have hK_cov := borsukNumber_le_coveringNumber_interior_closure_convexHull
    (hK_cl.symm ▸ hK.isCompact) (hK_cl.symm ▸ hK.nonempty_interior) (hKdiam ▸ hdiam)
  rw [hK_cl] at hK_cov
  have : Nontrivial E := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hdiam.ne' (diam_subsingleton fun x _ y _ ↦ Subsingleton.elim x y)
  have hlt := Convex.pointIlluminationNumber_lt_top hK.convex hK.isCompact hK.nonempty_interior
  rw [Convex.pointIlluminationNumber_eq_coveringNumber_interior
    hK.convex hK.isCompact hK.nonempty_interior] at hlt
  exact (hle.trans hK_cov).trans_lt hlt

end Bohnenblust

end PaperLib.Metric

/-! ### Section 2: Parallelotopes and the Boltyanski–Gohberg Conjecture -/

namespace PaperLib.Convex

open _root_.Convex
open _root_.PaperLib.Convex

section Parallelotopes

/-- A subset `K` of a real vector space `E` is an **`n`-dimensional affine parallelotope** if it is
the image of the unit cube `Metric.closedBall (0 : Fin n → ℝ) 1` under an affine equivalence
`(Fin n → ℝ) ≃ᵃ[ℝ] E`. -/
def IsParallelotope {E : Type*} [AddCommGroup E] [Module ℝ E] (n : ℕ) (K : Set E) : Prop :=
  ∃ e : (Fin n → ℝ) ≃ᵃ[ℝ] E, K = e '' Metric.closedBall (0 : Fin n → ℝ) 1

/-- Definitional unfolding of `PaperLib.Convex.IsParallelotope`. -/
theorem isParallelotope_def {E : Type*} [AddCommGroup E] [Module ℝ E] (n : ℕ) (K : Set E) :
    IsParallelotope n K ↔
      ∃ e : (Fin n → ℝ) ≃ᵃ[ℝ] E, K = e '' Metric.closedBall (0 : Fin n → ℝ) 1 :=
  Iff.rfl

theorem isParallelotope_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (n : ℕ) (K : Set E) :
    IsParallelotope n K ↔
      ∃ e : (Fin n → ℝ) ≃ᵃ[ℝ] E, K = e '' Metric.closedBall (0 : Fin n → ℝ) 1 :=
  Iff.rfl

/-- Every affine parallelotope in a real normed space is a full-dimensional convex body. -/
theorem IsParallelotope.isConvexBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {K : Set E} (hK : IsParallelotope n K) :
    IsConvexBody K := by
  obtain ⟨e, rfl⟩ := hK
  exact (isConvexBody_closedBall (0 : Fin n → ℝ) one_pos).image_affineEquiv e

/-- `Metric.closedBall (0 : Fin n → ℝ) 1` is an `n`-dimensional parallelotope. -/
theorem isParallelotope_closedBall_pi (n : ℕ) :
    IsParallelotope n (Metric.closedBall (0 : Fin n → ℝ) 1) :=
  ⟨AffineEquiv.refl ℝ (Fin n → ℝ), by simp⟩

/-- The symmetric unit cube `Convex.symmUnitCube n` in `EuclideanSpace ℝ (Fin n)` is an
`n`-dimensional parallelotope. -/
theorem isParallelotope_symmUnitCube (n : ℕ) : IsParallelotope n (symmUnitCube n) := by
  refine ⟨(WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toAffineEquiv, ?_⟩
  ext x
  simp only [Set.mem_image, mem_symmUnitCube_iff, Metric.mem_closedBall, dist_zero_right,
    LinearEquiv.coe_toAffineEquiv, WithLp.linearEquiv_symm_apply,
    pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs]
  exact ⟨fun hx ↦ ⟨x.ofLp, fun i ↦ hx i, rfl⟩, fun ⟨y, hy, hyx⟩ i ↦ by rw [← hyx]; exact hy i⟩

/-- `Convex.symmUnitCube n` is a centered symmetric convex body in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCenteredSymmetricConvexBody_symmUnitCube (n : ℕ) :
    IsCenteredSymmetricConvexBody (symmUnitCube n) := by
  have hbody := isConvexBody_symmUnitCube n
  refine ⟨hbody.convex, hbody.isCompact.isClosed, hbody.isBounded, ?_, fun x hx ↦ ?_⟩
  · exact interior_mono (closedBall_subset_symmUnitCube n)
      (by rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero]
          exact Metric.mem_ball_self zero_lt_one)
  · rw [← neg_symmUnitCube n] at hx
    simpa using hx

end Parallelotopes

end PaperLib.Convex

namespace PaperLib.Metric

section BoltyanskiGohbergAndWitnesses

/-- **Boltyanski–Gohberg conjecture** in dimension `n` (`1 ≤ n`): for every centered symmetric
convex body `C` in `EuclideanSpace ℝ (Fin n)` and every bounded subset `S` of positive diameter in
the Minkowski space `Convex.MinkowskiNormedSpace C hC`,
`PaperLib.Metric.borsukNumber S ≤ (2 : ℕ∞) ^ n`, with equality if and only if `C` is an
`n`-dimensional parallelotope and the closed convex hull of `S` is positively homothetic to
`C`. -/
def BoltyanskiGohbergConjecture (n : ℕ) : Prop :=
  1 ≤ n →
    ∀ (C : Set (EuclideanSpace ℝ (Fin n))) (hC : _root_.Convex.IsCenteredSymmetricConvexBody C)
      (S : Set (_root_.Convex.MinkowskiNormedSpace C hC)),
      Bornology.IsBounded S → 0 < diam S →
        borsukNumber S ≤ (2 : ℕ∞) ^ n ∧
          (borsukNumber S = (2 : ℕ∞) ^ n ↔
            PaperLib.Convex.IsParallelotope n C ∧
              _root_.PaperLib.Convex.IsHomotheticSet
                (_root_.Convex.MinkowskiNormedSpace.ofMinkowski '' closure (convexHull ℝ S)) C)

/-- Definitional unfolding of `PaperLib.Metric.BoltyanskiGohbergConjecture`. -/
theorem boltyanskiGohbergConjecture_def (n : ℕ) :
    BoltyanskiGohbergConjecture n ↔
      1 ≤ n →
        ∀ (C : Set (EuclideanSpace ℝ (Fin n))) (hC : _root_.Convex.IsCenteredSymmetricConvexBody C)
          (S : Set (_root_.Convex.MinkowskiNormedSpace C hC)),
          Bornology.IsBounded S → 0 < diam S →
            borsukNumber S ≤ (2 : ℕ∞) ^ n ∧
              (borsukNumber S = (2 : ℕ∞) ^ n ↔
                PaperLib.Convex.IsParallelotope n C ∧
                  _root_.PaperLib.Convex.IsHomotheticSet
                    (_root_.Convex.MinkowskiNormedSpace.ofMinkowski ''
                      closure (convexHull ℝ S)) C) :=
  Iff.rfl

theorem boltyanskiGohbergConjecture_iff {n : ℕ} :
    BoltyanskiGohbergConjecture n ↔
      1 ≤ n →
        ∀ (C : Set (EuclideanSpace ℝ (Fin n))) (hC : _root_.Convex.IsCenteredSymmetricConvexBody C)
          (S : Set (_root_.Convex.MinkowskiNormedSpace C hC)),
          Bornology.IsBounded S → 0 < diam S →
            borsukNumber S ≤ (2 : ℕ∞) ^ n ∧
              (borsukNumber S = (2 : ℕ∞) ^ n ↔
                PaperLib.Convex.IsParallelotope n C ∧
                  _root_.PaperLib.Convex.IsHomotheticSet
                    (_root_.Convex.MinkowskiNormedSpace.ofMinkowski ''
                      closure (convexHull ℝ S)) C) :=
  Iff.rfl

private lemma centeredSymmetric_dim_one_eq_Icc (C : Set (EuclideanSpace ℝ (Fin 1)))
    (hC : Convex.IsCenteredSymmetricConvexBody C) :
    ∃ R : ℝ, 0 < R ∧ C = {x : EuclideanSpace ℝ (Fin 1) | |x 0| ≤ R} := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v 0, invFun := fun r ↦ WithLp.toLp 2 (fun _ ↦ r)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ by ext i; rw [Subsingleton.elim i 0], right_inv := fun _ ↦ rfl }
  let C₁ : Set ℝ := e '' C
  have hC₁_cpt : IsCompact C₁ :=
    (isCompact_of_isClosed_isBounded hC.isClosed hC.isBounded).image
      e.continuous_of_finiteDimensional
  have hC₁_ne : C₁.Nonempty := ⟨0, 0, hC.zero_mem, map_zero e⟩
  let R : ℝ := sSup C₁
  have hR_mem : R ∈ C₁ := hC₁_cpt.isClosed.csSup_mem hC₁_ne hC₁_cpt.bddAbove
  have hC₁_sym : ∀ r ∈ C₁, -r ∈ C₁ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hC.neg_mem hx, map_neg e x⟩
  have hC₁_eq : C₁ = Icc (-R) R :=
    Subset.antisymm (fun r hr ↦ ⟨by linarith [le_csSup hC₁_cpt.bddAbove (hC₁_sym r hr)],
        le_csSup hC₁_cpt.bddAbove hr⟩)
      ((hC.convex.linear_image e.toLinearMap).ordConnected.out (hC₁_sym R hR_mem) hR_mem)
  have hR_pos : 0 < R := by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : EuclideanSpace ℝ (Fin 1))
      hC.zero_mem_interior
    let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (δ / 2)
    have hu_mem : u ∈ C := interior_subset (hδ (by
      rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
      exact half_lt_self hδ_pos))
    have hu_in : e u ∈ C₁ := ⟨u, hu_mem, rfl⟩
    rw [hC₁_eq, mem_Icc] at hu_in
    have heu : e u = δ / 2 := by
      change (EuclideanSpace.single (0 : Fin 1) (δ / 2) : EuclideanSpace ℝ (Fin 1)) 0 = δ / 2
      simp
    linarith [hu_in.2]
  refine ⟨R, hR_pos, ?_⟩
  ext x
  have hiff : x ∈ C ↔ e x ∈ C₁ := ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy⟩
  rw [hiff, hC₁_eq, mem_Icc, mem_ofPred_eq, abs_le]
  rfl

private lemma gauge_dim_one_eq {C : Set (EuclideanSpace ℝ (Fin 1))}
    (hC : Convex.IsCenteredSymmetricConvexBody C) {R : ℝ} (hR : 0 < R)
    (hCR : C = {x : EuclideanSpace ℝ (Fin 1) | |x 0| ≤ R})
    (x : EuclideanSpace ℝ (Fin 1)) :
    gauge C x = |x 0| / R := by
  by_cases hx0 : x 0 = 0
  · have hx : x = 0 := by ext i; rw [Subsingleton.elim i 0, hx0]; rfl
    subst hx; simp [hC.gauge_eq_zero_iff.mpr rfl]
  · set t : ℝ := |x 0| / R
    have ht_pos : 0 < t := div_pos (abs_pos.mpr hx0) hR
    have hfront : (t⁻¹ • x) ∈ frontier C := by
      rw [hCR]
      have hcoord : |(t⁻¹ • x) 0| = R := by
        change |t⁻¹ * x 0| = R
        rw [abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
        dsimp only [t]; field_simp [abs_pos.mpr hx0]
      refine ⟨subset_closure (by rw [mem_ofPred_eq]; exact hcoord.le), fun hint ↦ ?_⟩
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
      let s : ℝ := if 0 ≤ (t⁻¹ • x) 0 then δ / 2 else -(δ / 2)
      let y : EuclideanSpace ℝ (Fin 1) := t⁻¹ • x + EuclideanSpace.single 0 s
      have hy_ball : y ∈ Metric.ball (t⁻¹ • x) δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs]
        dsimp only [s]
        split_ifs <;> simp [abs_of_pos (half_pos hδ_pos), half_lt_self hδ_pos]
      have hy_C : |y 0| ≤ R := interior_subset (hδ hy_ball)
      have hy0 : y 0 = (t⁻¹ • x) 0 + s := by simp [y]
      rw [hy0] at hy_C
      dsimp only [s] at hy_C
      split_ifs at hy_C with hpos
      · have h1 : (t⁻¹ • x) 0 = R := by rwa [abs_of_nonneg hpos] at hcoord
        linarith [abs_le.mp hy_C, hδ_pos]
      · have hneg := not_le.mp hpos
        have h1 : (t⁻¹ • x) 0 = -R := by have := abs_of_neg hneg; linarith
        linarith [abs_le.mp hy_C, hδ_pos]
    have hg1 := hC.mem_frontier_iff_gauge_eq_one.mp hfront
    rw [hC.gauge_smul, abs_of_pos (inv_pos.mpr ht_pos)] at hg1
    calc gauge C x = t * (t⁻¹ * gauge C x) := by
          rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]
      _ = t := by rw [hg1, mul_one]

private lemma borsukNumber_Icc_real {a b : ℝ} (hab : a < b) :
    borsukNumber (Icc a b) = 2 := by
  have hI_bdd : Bornology.IsBounded (Icc a b) := isBounded_Icc a b
  have hI_diam : diam (Icc a b) = b - a := Real.diam_Icc hab.le
  have hle2 : borsukNumber (Icc a b) ≤ 2 := by
    let m : ℝ := (a + b) / 2
    let C : Fin 2 → Set ℝ := ![Icc a m, Icc m b]
    refine IsBorsukCover.borsukNumber_le hI_bdd
      ((isBorsukCover_iff _ _).mpr ⟨C, fun x hx ↦ ?_, fun i ↦ ?_⟩)
    · rcases le_total x m with hxm | hmx
      · exact mem_iUnion.mpr ⟨0, by simp [C, hx.1, hxm]⟩
      · exact mem_iUnion.mpr ⟨1, by simp [C, hmx, hx.2]⟩
    · fin_cases i
      · refine ⟨isBounded_Icc a m, ?_⟩
        change diam (Icc a m) < diam (Icc a b)
        rw [hI_diam, Real.diam_Icc (by dsimp [m]; linarith)]; dsimp [m]; linarith
      · refine ⟨isBounded_Icc m b, ?_⟩
        change diam (Icc m b) < diam (Icc a b)
        rw [hI_diam, Real.diam_Icc (by dsimp [m]; linarith)]; dsimp [m]; linarith
  refine le_antisymm hle2 (le_borsukNumber_iff.mpr fun k hk ↦ ?_)
  rcases eq_or_ne k 0 with rfl | hk0
  · obtain ⟨C, -, hU, -⟩ := (isBorsukPartition_iff _ _).mp hk
    have ha : a ∈ (⋃ i : Fin 0, C i) := hU.symm ▸ ⟨le_rfl, hab.le⟩
    simp at ha
  · by_cases hk1 : k = 1
    · subst hk1
      obtain ⟨C, -, hU, hdiam⟩ := (isBorsukPartition_iff _ _).mp hk
      have ha_mem : a ∈ ⋃ i : Fin 1, C i := by rw [hU]; exact ⟨le_rfl, hab.le⟩
      have hb_mem : b ∈ ⋃ i : Fin 1, C i := by rw [hU]; exact ⟨hab.le, le_rfl⟩
      have ha : a ∈ C 0 := by simpa using mem_iUnion.mp ha_mem
      have hb : b ∈ C 0 := by simpa using mem_iUnion.mp hb_mem
      have hle := dist_le_diam_of_mem (hI_bdd.subset (hU ▸ subset_iUnion C 0)) ha hb
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hab), neg_sub] at hle
      exact absurd hle ((hI_diam ▸ hdiam 0).not_ge)
    · exact_mod_cast (show 2 ≤ k by omega)

/-- The Boltyanski–Gohberg conjecture holds in dimension `1`. -/
theorem boltyanskiGohbergConjecture_one : BoltyanskiGohbergConjecture 1 := by
  intro _ C hC S hS_bdd hS_diam
  obtain ⟨R, hR_pos, hCR⟩ := centeredSymmetric_dim_one_eq_Icc C hC
  let φ : Convex.MinkowskiNormedSpace C hC → ℝ := fun x ↦ x.ofMinkowski 0 / R
  have hφ_isom : Isometry φ := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, Convex.MinkowskiNormedSpace.norm_eq_gauge,
      Convex.MinkowskiNormedSpace.ofMinkowski_sub, gauge_dim_one_eq hC hR_pos hCR]
    dsimp only [φ]
    rw [PiLp.sub_apply, ← sub_div, abs_div, abs_of_pos hR_pos]
  let A : Set ℝ := φ '' S
  let I : Set ℝ := closure (convexHull ℝ A)
  have hA_bdd : Bornology.IsBounded A := hφ_isom.lipschitzWith.isBounded_image hS_bdd
  have hA_diam : 0 < diam A := by rwa [hφ_isom.diam_image]
  have hA_ne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, diam_empty] at hA_diam
    exact lt_irrefl 0 hA_diam
  have hI_cpt : IsCompact I := (isBounded_convexHull.mpr hA_bdd).isCompact_closure
  have hI_conv : Convex ℝ I := (convex_convexHull ℝ A).closure
  have hI_ne : I.Nonempty := hA_ne.mono ((subset_convexHull ℝ A).trans subset_closure)
  let a : ℝ := sInf I
  let b : ℝ := sSup I
  have hI_eq : I = Icc a b :=
    Subset.antisymm (fun x hx ↦ ⟨csInf_le hI_cpt.bddBelow hx, le_csSup hI_cpt.bddAbove hx⟩)
      (hI_conv.ordConnected.out (hI_cpt.isClosed.csInf_mem hI_ne hI_cpt.bddBelow)
        (hI_cpt.isClosed.csSup_mem hI_ne hI_cpt.bddAbove))
  have hab : a < b := by
    by_contra hle
    have hdiam_I : diam I = 0 := by
      rw [hI_eq]
      rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
      · rw [Icc_eq_empty (not_le.mpr hlt), diam_empty]
      · rw [heq, Icc_self, diam_singleton]
    have hdiam_eq : diam I = diam A := by
      dsimp only [I]
      rw [← closedConvexHull_eq_closure_convexHull]
      exact TauCeti.diam_closedConvexHull
    linarith
  have hbn : borsukNumber S = 2 := by
    rw [← borsukNumber_image_isometry hφ_isom S, ← borsukNumber_closure_convexHull_eq A]
    change borsukNumber I = 2
    rw [hI_eq]
    exact borsukNumber_Icc_real hab
  refine ⟨by rw [hbn]; norm_num, ⟨fun _ ↦ ⟨?_, ?_⟩, fun _ ↦ by rw [hbn]; norm_num⟩⟩
  · let τ : (Fin 1 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      { toFun := fun t ↦ WithLp.toLp 2 (fun _ ↦ t 0)
        invFun := fun v _ ↦ v 0
        left_inv := fun t ↦ by ext i; rw [Subsingleton.elim i 0]
        right_inv := fun v ↦ by ext i; rw [Subsingleton.elim i 0]
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    refine ⟨(LinearEquiv.smulOfNeZero ℝ (Fin 1 → ℝ) R hR_pos.ne').toAffineEquiv.trans
      τ.toAffineEquiv, ?_⟩
    rw [hCR]
    ext x
    simp only [Set.mem_image, mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs, AffineEquiv.coe_trans,
      Function.comp_apply, LinearEquiv.coe_toAffineEquiv, LinearEquiv.smulOfNeZero_apply,
      τ, LinearEquiv.coe_mk, mem_ofPred_eq]
    constructor
    · intro hx
      refine ⟨fun _ ↦ x 0 / R, fun i ↦ ?_, ?_⟩
      · rw [Subsingleton.elim i 0, abs_div, abs_of_pos hR_pos]; exact (div_le_one hR_pos).mpr hx
      · ext i; rw [Subsingleton.elim i 0]; change R * (x 0 / R) = x 0; field_simp [hR_pos.ne']
    · rintro ⟨t, ht, rfl⟩
      change |R * t 0| ≤ R
      rw [abs_mul, abs_of_pos hR_pos]
      exact mul_le_of_le_one_right hR_pos.le (ht 0)
  · let e : Convex.MinkowskiNormedSpace C hC ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      Convex.MinkowskiNormedSpace.continuousLinearEquiv C hC
    let ψ : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ v 0 / R, invFun := fun r ↦ WithLp.toLp 2 (fun _ ↦ R * r)
        map_add' := fun x y ↦ by simp [add_div], map_smul' := fun c x ↦ by simp [mul_div_assoc]
        left_inv := fun x ↦ by
          ext i; rw [Subsingleton.elim i 0]; change R * (x 0 / R) = x 0; field_simp [hR_pos.ne']
        right_inv := fun r ↦ by change R * r / R = r; field_simp [hR_pos.ne'] }
    let ψC : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
      { toLinearEquiv := ψ
        continuous_toFun := ψ.toLinearMap.continuous_of_finiteDimensional
        continuous_invFun := ψ.symm.toLinearMap.continuous_of_finiteDimensional }
    let hhomeo : Convex.MinkowskiNormedSpace C hC ≃ₜ ℝ := e.toHomeomorph.trans ψC.toHomeomorph
    have hheq : (hhomeo : Convex.MinkowskiNormedSpace C hC → ℝ) = φ := by ext x; rfl
    have himg_cl :
        ψ '' (Convex.MinkowskiNormedSpace.ofMinkowski '' closure (convexHull ℝ S)) = I := by
      have h1 : ψ '' (e '' closure (convexHull ℝ S)) =
          (hhomeo : _ → ℝ) '' closure (convexHull ℝ S) := by
        ext r; simp [hhomeo, ψC, e]
      change ψ '' (e '' closure (convexHull ℝ S)) = I
      rw [h1, hhomeo.image_closure (convexHull ℝ S), hheq]
      congr 1
      have hlin :
          ((ψ.toLinearMap.comp e.toLinearMap) : Convex.MinkowskiNormedSpace C hC → ℝ) = φ := by
        ext x; rfl
      have himg_conv := (ψ.toLinearMap.comp e.toLinearMap).image_convexHull S
      change (ψ.toLinearMap.comp e.toLinearMap) '' convexHull ℝ S =
        convexHull ℝ ((ψ.toLinearMap.comp e.toLinearMap) '' S) at himg_conv
      rw [hlin] at himg_conv
      exact himg_conv
    have himg_C : ψ '' C = Icc (-1 : ℝ) 1 := by
      rw [hCR]
      ext r
      simp only [Set.mem_image, mem_ofPred_eq, mem_Icc, abs_le]
      constructor
      · rintro ⟨x, hx, rfl⟩
        change -1 ≤ x 0 / R ∧ x 0 / R ≤ 1
        exact ⟨by rw [le_div_iff₀ hR_pos]; linarith [hx.1],
          by rw [div_le_iff₀ hR_pos]; linarith [hx.2]⟩
      · intro hr
        refine ⟨WithLp.toLp 2 (fun _ ↦ R * r), ⟨by nlinarith, by nlinarith⟩, ?_⟩
        change R * r / R = r; field_simp [hR_pos.ne']
    rw [← PaperLib.Convex.isHomotheticSet_image_linearEquiv ψ, himg_cl, himg_C, hI_eq,
      PaperLib.Convex.isHomotheticSet_comm]
    refine ⟨(a + b) / 2, (b - a) / 2, by linarith, ?_⟩
    ext y
    simp only [mem_Icc, mem_vadd_set, mem_smul_set, vadd_eq_add, smul_eq_mul]
    constructor
    · intro hy
      refine ⟨((b - a) / 2) * ((2 * y - (a + b)) / (b - a)),
        ⟨(2 * y - (a + b)) / (b - a), ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · rw [le_div_iff₀ (sub_pos.mpr hab)]; linarith [hy.1]
      · rw [div_le_iff₀ (sub_pos.mpr hab)]; linarith [hy.2]
      · field_simp [(sub_pos.mpr hab).ne']; ring
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨by nlinarith [ht.1, hab], by nlinarith [ht.2, hab]⟩

section CubeWitness

private lemma dist_minkowski_symmUnitCube_le_one {n : ℕ}
    {x y : _root_.Convex.MinkowskiNormedSpace (_root_.Convex.symmUnitCube n)
      (PaperLib.Convex.isCenteredSymmetricConvexBody_symmUnitCube n)}
    (hxy : x.ofMinkowski - y.ofMinkowski ∈ _root_.Convex.symmUnitCube n) :
    dist x y ≤ 1 := by
  rw [dist_eq_norm, _root_.Convex.MinkowskiNormedSpace.norm_eq_gauge,
    _root_.Convex.MinkowskiNormedSpace.ofMinkowski_sub]
  exact (PaperLib.Convex.isCenteredSymmetricConvexBody_symmUnitCube n).mem_iff_gauge_le_one.mp hxy

private lemma diam_minkowski_symmUnitCube {n : ℕ} [NeZero n] :
    diam (_root_.Convex.MinkowskiNormedSpace.toMinkowski (_root_.Convex.symmUnitCube n)
      (PaperLib.Convex.isCenteredSymmetricConvexBody_symmUnitCube n) ''
        _root_.Convex.symmUnitCube n) = 2 := by
  let hC := PaperLib.Convex.isCenteredSymmetricConvexBody_symmUnitCube n
  let Q : Set (_root_.Convex.MinkowskiNormedSpace (_root_.Convex.symmUnitCube n) hC) :=
    _root_.Convex.MinkowskiNormedSpace.toMinkowski (_root_.Convex.symmUnitCube n) hC ''
      _root_.Convex.symmUnitCube n
  have hQ_eq :
      Q = closedBall
        (0 : _root_.Convex.MinkowskiNormedSpace (_root_.Convex.symmUnitCube n) hC) 1 := by
    ext x
    rw [_root_.Convex.MinkowskiNormedSpace.mem_closedBall_zero_one_iff]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; exact hy, fun hx ↦ ⟨x.ofMinkowski, hx, rfl⟩⟩
  change diam Q = 2
  rw [hQ_eq]
  refine le_antisymm ((diam_closedBall zero_le_one).trans_eq (mul_one 2)) ?_
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  have hu_mem : u ∈ _root_.Convex.symmUnitCube n := fun i ↦ by
    by_cases hi : i = i₀ <;> simp [u, hi]
  have hu_gauge : gauge (_root_.Convex.symmUnitCube n) u = 1 := by
    refine le_antisymm (hC.mem_iff_gauge_le_one.mp hu_mem) (le_of_not_gt fun hlt ↦ ?_)
    obtain ⟨r, hr_pos, hr_lt, hu_mem_r⟩ := exists_lt_of_gauge_lt hC.absorbent hlt
    obtain ⟨c, hc, hce⟩ := hu_mem_r
    have hci : c i₀ = r⁻¹ := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₀) hce
      simp only [u, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true] at h0
      calc c i₀ = r⁻¹ * (r * c i₀) := by rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
        _ = r⁻¹ * 1 := by rw [h0]
        _ = r⁻¹ := mul_one _
    have hle1 := _root_.Convex.mem_symmUnitCube_iff.mp hc i₀
    rw [hci, abs_of_pos (inv_pos.mpr hr_pos)] at hle1
    linarith [(one_lt_inv₀ hr_pos).mpr hr_lt]
  let w := _root_.Convex.MinkowskiNormedSpace.toMinkowski (_root_.Convex.symmUnitCube n) hC u
  have hw_mem :
      w ∈ closedBall
        (0 : _root_.Convex.MinkowskiNormedSpace (_root_.Convex.symmUnitCube n) hC) 1 :=
    _root_.Convex.MinkowskiNormedSpace.mem_closedBall_zero_one_iff.mpr hu_mem
  have hnw_mem :
      -w ∈ closedBall
        (0 : _root_.Convex.MinkowskiNormedSpace (_root_.Convex.symmUnitCube n) hC) 1 :=
    _root_.Convex.MinkowskiNormedSpace.mem_closedBall_zero_one_iff.mpr (hC.neg_mem hu_mem)
  have hdist : dist w (-w) = 2 := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ w, norm_smul, Real.norm_of_nonneg (by norm_num),
      _root_.Convex.MinkowskiNormedSpace.norm_eq_gauge,
      _root_.Convex.MinkowskiNormedSpace.ofMinkowski_toMinkowski, hu_gauge, mul_one]
  exact hdist ▸ dist_le_diam_of_mem isBounded_closedBall hw_mem hnw_mem

/-- Positive witness: in `MinkowskiNormedSpace (symmUnitCube n) ...` (`[NeZero n]`), the unit
cube admits a Borsuk cover of size `2 ^ n`. -/
theorem isBorsukCover_symmUnitCube_minkowski (n : ℕ) [NeZero n] :
    IsBorsukCover
      (_root_.Convex.MinkowskiNormedSpace.toMinkowski (_root_.Convex.symmUnitCube n)
        (PaperLib.Convex.isCenteredSymmetricConvexBody_symmUnitCube n) ''
          _root_.Convex.symmUnitCube n)
      (2 ^ n) := by
  classical
  let hC := PaperLib.Convex.isCenteredSymmetricConvexBody_symmUnitCube n
  let Q : Set (_root_.Convex.MinkowskiNormedSpace (_root_.Convex.symmUnitCube n) hC) :=
    _root_.Convex.MinkowskiNormedSpace.toMinkowski (_root_.Convex.symmUnitCube n) hC ''
      _root_.Convex.symmUnitCube n
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])).symm
  let C : Fin (2 ^ n) →
      Set (_root_.Convex.MinkowskiNormedSpace (_root_.Convex.symmUnitCube n) hC) := fun j ↦
    {x ∈ Q | ∀ i : Fin n, if e j i then 0 ≤ x.ofMinkowski i else x.ofMinkowski i ≤ 0}
  refine (isBorsukCover_iff _ _).mpr ⟨C, fun x hx ↦ ?_, fun j ↦ ?_⟩
  · let σ : Fin n → Bool := fun i ↦ decide (0 ≤ x.ofMinkowski i)
    refine mem_iUnion.mpr ⟨e.symm σ, hx, fun i ↦ ?_⟩
    rw [Equiv.apply_symm_apply]
    by_cases h0 : 0 ≤ x.ofMinkowski i
    · simp [σ, decide_eq_true_eq.mpr h0, h0]
    · simp [σ, decide_eq_false h0, (not_le.mp h0).le]
  · have hQ_bdd : Bornology.IsBounded Q := by
      have : Q = closedBall
          (0 : _root_.Convex.MinkowskiNormedSpace (_root_.Convex.symmUnitCube n) hC) 1 := by
        ext y
        rw [_root_.Convex.MinkowskiNormedSpace.mem_closedBall_zero_one_iff]
        exact ⟨fun ⟨z, hz, hzy⟩ ↦ by rw [← hzy]; exact hz, fun hy ↦ ⟨y.ofMinkowski, hy, rfl⟩⟩
      exact this ▸ isBounded_closedBall
    refine ⟨hQ_bdd.subset (fun _ hy ↦ hy.1), ?_⟩
    rw [diam_minkowski_symmUnitCube]
    refine (diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ ?_).trans_lt (by norm_num)
    refine dist_minkowski_symmUnitCube_le_one fun i ↦ ?_
    obtain ⟨_, hxQ, rfl⟩ := hx.1
    obtain ⟨_, hyQ, rfl⟩ := hy.1
    have hxi := hx.2 i
    have hyi := hy.2 i
    have hxbd := abs_le.mp (_root_.Convex.mem_symmUnitCube_iff.mp hxQ i)
    have hybd := abs_le.mp (_root_.Convex.mem_symmUnitCube_iff.mp hyQ i)
    simp only [_root_.Convex.MinkowskiNormedSpace.ofMinkowski_toMinkowski] at hxi hyi ⊢
    rw [PiLp.sub_apply, abs_le]
    split_ifs at hxi hyi <;> constructor <;> linarith

/-- Negative witness: in `MinkowskiNormedSpace (symmUnitCube n) ...` (`[NeZero n]`), the unit
cube admits no Borsuk cover of size `k < 2 ^ n` (in particular, none of size `2 ^ n - 1`). -/
theorem not_isBorsukCover_symmUnitCube_minkowski {n k : ℕ} [NeZero n] (hk : k < 2 ^ n) :
    ¬ IsBorsukCover
        (_root_.Convex.MinkowskiNormedSpace.toMinkowski (_root_.Convex.symmUnitCube n)
          (PaperLib.Convex.isCenteredSymmetricConvexBody_symmUnitCube n) ''
            _root_.Convex.symmUnitCube n)
        k := by
  intro hcov_ex
  obtain ⟨C, hcov, hpiece⟩ := (isBorsukCover_iff _ _).mp hcov_ex
  let hC := PaperLib.Convex.isCenteredSymmetricConvexBody_symmUnitCube n
  let vtx : (Fin n → Bool) →
      _root_.Convex.MinkowskiNormedSpace (_root_.Convex.symmUnitCube n) hC :=
    fun σ ↦ _root_.Convex.MinkowskiNormedSpace.toMinkowski (_root_.Convex.symmUnitCube n) hC
      (WithLp.toLp 2 fun i ↦ if σ i then (1 : ℝ) else -1)
  have hvtx_mem : ∀ σ : Fin n → Bool,
      vtx σ ∈ _root_.Convex.MinkowskiNormedSpace.toMinkowski (_root_.Convex.symmUnitCube n) hC ''
        _root_.Convex.symmUnitCube n := fun σ ↦
    ⟨WithLp.toLp 2 fun i ↦ if σ i then (1 : ℝ) else -1,
      fun i ↦ by cases h : σ i <;> simp [h], rfl⟩
  have hmem : ∀ σ : Fin n → Bool, ∃ j : Fin k, vtx σ ∈ C j :=
    fun σ ↦ mem_iUnion.mp (hcov (hvtx_mem σ))
  choose φ hφ using hmem
  obtain ⟨σ₁, σ₂, hne, hφeq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ
    (by simpa [Fintype.card_pi] using hk)
  obtain ⟨i, hi⟩ : ∃ i : Fin n, σ₁ i ≠ σ₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hdist_ge : (2 : ℝ) ≤ dist (vtx σ₁) (vtx σ₂) := by
    refine le_of_not_gt fun hlt ↦ ?_
    rw [dist_eq_norm, _root_.Convex.MinkowskiNormedSpace.norm_eq_gauge,
      _root_.Convex.MinkowskiNormedSpace.ofMinkowski_sub] at hlt
    obtain ⟨r, hr_pos, hr_lt, hmem_r⟩ := exists_lt_of_gauge_lt hC.absorbent hlt
    obtain ⟨c, hc, hce⟩ := hmem_r
    have hdiff_abs : |(vtx σ₁).ofMinkowski i - (vtx σ₂).ofMinkowski i| = 2 := by
      simp only [vtx, _root_.Convex.MinkowskiNormedSpace.ofMinkowski_toMinkowski]
      cases h1 : σ₁ i <;> cases h2 : σ₂ i <;>
        first | exact absurd (h1.trans h2.symm) hi | (simp; norm_num)
    have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u i) hce
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply] at hcoord
    have hci : |c i| = 2 / r := by
      have : r * |c i| = |(r • c) i| := by
        rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr_pos]
      rw [PiLp.smul_apply, smul_eq_mul, hcoord, hdiff_abs] at this
      exact (eq_div_iff hr_pos.ne').mpr (by linarith)
    have hle1 := _root_.Convex.mem_symmUnitCube_iff.mp hc i
    rw [hci, div_le_one hr_pos] at hle1
    linarith
  have hle_diam : (2 : ℝ) ≤ diam (C (φ σ₁)) :=
    hdist_ge.trans (dist_le_diam_of_mem (hpiece (φ σ₁)).1 (hφ σ₁) (hφeq ▸ hφ σ₂))
  have hlt_diam := (hpiece (φ σ₁)).2
  rw [diam_minkowski_symmUnitCube] at hlt_diam
  exact hlt_diam.not_ge hle_diam

/-- Exact Borsuk number of the unit cube in `MinkowskiNormedSpace (symmUnitCube n) ...` (`2 ^ n`
for `[NeZero n]`). -/
theorem borsukNumber_symmUnitCube_minkowski (n : ℕ) [NeZero n] :
    borsukNumber
        (_root_.Convex.MinkowskiNormedSpace.toMinkowski (_root_.Convex.symmUnitCube n)
          (PaperLib.Convex.isCenteredSymmetricConvexBody_symmUnitCube n) ''
            _root_.Convex.symmUnitCube n) =
      (2 : ℕ∞) ^ n := by
  let hC := PaperLib.Convex.isCenteredSymmetricConvexBody_symmUnitCube n
  let Q : Set (_root_.Convex.MinkowskiNormedSpace (_root_.Convex.symmUnitCube n) hC) :=
    _root_.Convex.MinkowskiNormedSpace.toMinkowski (_root_.Convex.symmUnitCube n) hC ''
      _root_.Convex.symmUnitCube n
  have hQ_eq :
      Q = closedBall
        (0 : _root_.Convex.MinkowskiNormedSpace (_root_.Convex.symmUnitCube n) hC) 1 := by
    ext x
    rw [_root_.Convex.MinkowskiNormedSpace.mem_closedBall_zero_one_iff]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; exact hy, fun hx ↦ ⟨x.ofMinkowski, hx, rfl⟩⟩
  have hQ_bdd : Bornology.IsBounded Q := hQ_eq ▸ isBounded_closedBall
  have hle : borsukNumber Q ≤ ((2 ^ n : ℕ) : ℕ∞) :=
    (isBorsukCover_symmUnitCube_minkowski n).borsukNumber_le hQ_bdd
  have hge : ((2 ^ n : ℕ) : ℕ∞) ≤ borsukNumber Q := by
    refine le_borsukNumber_iff.mpr fun k hk ↦ ?_
    by_contra hlt
    have hk_lt : k < 2 ^ n := by exact_mod_cast lt_of_not_ge hlt
    exact not_isBorsukCover_symmUnitCube_minkowski hk_lt (hk.isBorsukCover hQ_bdd)
  simpa using le_antisymm hle hge

end CubeWitness

end BoltyanskiGohbergAndWitnesses

end PaperLib.Metric
