/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import PaperLib.Analysis.Normed.SubmultiplicativeRay
import PaperLib.MeasureTheory.Geometric.Kirchheim
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Seminorm John Ellipsoid Equivalence and SVD Lower Bounds

This module proves two Euclidean geometric inequalities for real seminorms on finite-dimensional
real inner product spaces under standard Lean axioms, combining the symmetric John ellipsoid
theorem with the singular value decomposition:

1. **Linear-map Euclideanization of seminorms**
   (`PaperLib.Seminorm.exists_linearMap_norm_equiv`): any seminorm `N` on a finite-dimensional
   real inner product space `E` is equivalent, up to a factor of `√(dim E)`, to the Euclidean
   norm pulled back along a linear endomorphism `A : E →ₗ[ℝ] E`, satisfying
   `N v ≤ ‖A v‖ ≤ √(dim E) * N v` for all `v : E`.
2. **SVD adapted orthonormal basis lower bound**
   (`PaperLib.Seminorm.exists_orthonormalBasis_lower_bound`): if a seminorm `N` on `ℝ^{n + m}` is
   bounded below by `δ ‖v‖` (`δ > 0`) on an `n`-dimensional subspace `P`, then there exists an
   orthonormal basis `(b_i)` of `ℝ^{n + m}` such that the first `n` coordinates control `N` from
   below:
   `δ / (√(max 1 n) * √(max 1 (n + m))) * ∑ i : Fin n, |a i| ≤ N (∑ i, a i • b i)`.

## Main results

* `PaperLib.Seminorm.exists_linearMap_norm_equiv`: Euclidean approximation of any seminorm on a
  finite-dimensional real inner product space via the symmetric John ellipsoid (with the sharp
  symmetric John constant `√(dim E)`).
* `PaperLib.Seminorm.exists_orthonormalBasis_lower_bound`: adapted orthonormal basis with an `ℓ¹`
  lower bound on the first `n` coordinates from an `n`-dimensional coercive subspace.

## References

* G. C. David and R. Schul, *Lower bounds on mapping content and quantitative factorization
  through trees*, *J. London Math. Soc.* (2022), doi:10.1112/jlms.12595.
* R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Cambridge Univ. Press
  (2014), doi:10.1017/cbo9781139003858.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge Univ. Press (1985),
  doi:10.1017/cbo9780511810817.
-/

open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace PaperLib.Seminorm

section LinearMapEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The null subspace `{v : E | N v = 0}` of a real seminorm `N`. -/
private def nullSubmodule (N : Seminorm ℝ E) : Submodule ℝ E where
  carrier := {v : E | N v = 0}
  add_mem' {x y} hx hy := le_antisymm
    ((map_add_le_add N x y).trans_eq (by
      rw [Set.mem_ofPred_eq] at hx hy
      rw [hx, hy, add_zero]))
    (apply_nonneg N _)
  zero_mem' := map_zero N
  smul_mem' c x hx := by
    rw [Set.mem_ofPred_eq] at hx ⊢
    rw [map_smul_eq_mul, hx, mul_zero]

omit [FiniteDimensional ℝ E] in
private lemma apply_eq_of_sub_mem_null (N : Seminorm ℝ E) {x y : E}
    (h : x - y ∈ nullSubmodule N) : N x = N y := by
  have h0 : N (x - y) = 0 := h
  have h1 : N x ≤ N y := by
    have := map_add_le_add N (x - y) y
    rwa [sub_add_cancel, h0, zero_add] at this
  have h2 : N y ≤ N x := by
    have := map_add_le_add N (y - x) x
    rw [sub_add_cancel, ← neg_sub x y, map_neg_eq_map, h0, zero_add] at this
    exact this
  exact le_antisymm h1 h2

/-- Any real seminorm `N` on a finite-dimensional real inner product space `E` is equivalent to the
pullback of the Euclidean norm along a linear endomorphism `A : E →ₗ[ℝ] E`, with
`N v ≤ ‖A v‖ ≤ √(Module.finrank ℝ E) * N v` for all `v : E`. -/
public theorem exists_linearMap_norm_equiv (N : Seminorm ℝ E) :
    ∃ A : E →ₗ[ℝ] E,
      ∀ v : E, N v ≤ ‖A v‖ ∧ ‖A v‖ ≤ Real.sqrt (Module.finrank ℝ E) * N v := by
  let K : Submodule ℝ E := nullSubmodule N
  let V : Submodule ℝ E := Kᗮ
  have hproj_eq : ∀ w : E, N (V.starProjection w) = N w := fun w ↦ by
    apply (apply_eq_of_sub_mem_null N _).symm
    have hsub : w - V.starProjection w ∈ Vᗮ := V.sub_starProjection_mem_orthogonal w
    rwa [show Vᗮ = K from K.orthogonal_orthogonal] at hsub
  by_cases hV0 : Module.finrank ℝ V = 0
  · have hVsub : Subsingleton V := Module.finrank_zero_iff.mp hV0
    refine ⟨0, fun v ↦ ?_⟩
    have hvp : V.orthogonalProjectionOnto v = 0 := Subsingleton.elim _ 0
    have hNv : N v = 0 := by
      rw [← hproj_eq v, Submodule.starProjection_apply, hvp, ZeroMemClass.coe_zero, map_zero]
    simp [hNv]
  · let p : Seminorm ℝ V := N.comp V.subtype
    have hp_def : ∀ v : V, p v = 0 → v = 0 := fun v hv ↦ by
      have hvK : (v : E) ∈ K := hv
      have hvV : (v : E) ∈ Kᗮ := v.2
      have hzero : (v : E) = 0 := by
        have hinner : ⟪(v : E), (v : E)⟫_ℝ = 0 := hvV (v : E) hvK
        exact inner_self_eq_zero.mp hinner
      exact Subtype.ext hzero
    obtain ⟨c, C, hc, hC, hbd⟩ := p.exists_pos_mul_norm_le hp_def
    let B : Set V := {v : V | p v ≤ 1}
    have hB_conv : Convex ℝ B := fun x hx y hy a b ha hb hab ↦
      (map_add_le_add p _ _).trans <| by
        simp only [map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        nlinarith [show p x ≤ 1 from hx, show p y ≤ 1 from hy]
    have hB_closed : IsClosed B := isClosed_le p.continuous_of_finiteDimensional continuous_const
    have hB_bdd : Bornology.IsBounded B := (Metric.isBounded_iff_subset_closedBall (0 : V)).mpr
      ⟨1 / c, fun x hx ↦ mem_closedBall_zero_iff.mpr <| by
        have h1 : c * ‖x‖ ≤ 1 := (hbd x).1.trans hx
        rw [le_div_iff₀' hc]
        exact h1⟩
    have hB_int : (interior B).Nonempty := ⟨0, mem_interior.mpr
      ⟨Metric.ball (0 : V) (1 / C), fun x hx ↦ by
        have h1 : ‖x‖ ≤ 1 / C := (mem_ball_zero_iff.mp hx).le
        have h2 : C * ‖x‖ ≤ 1 := (le_div_iff₀' hC).mp h1
        exact (hbd x).2.trans h2,
      Metric.isOpen_ball, Metric.mem_ball_self (by positivity)⟩⟩
    have hB_symm : ∀ x ∈ B, -x ∈ B := fun x hx ↦ by simpa [B] using hx
    have hB_comp : IsCompact B := Metric.isCompact_of_isClosed_isBounded hB_closed hB_bdd
    obtain ⟨T, hT_john⟩ :=
      Convex.exists_linearEquiv_isAffineJohnPosition_of_symm hB_conv hB_comp hB_int hB_symm
    have hTB_sub := hT_john.subset_closedBall_sqrt_finrank_of_symm
      (hB_conv.linear_image T.toLinearMap)
      (hB_comp.image T.toLinearMap.continuous_of_finiteDimensional)
      (by rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, hB_symm x hx, map_neg T x⟩)
    have hT_bounds : ∀ v : V, p v ≤ ‖T v‖ ∧ ‖T v‖ ≤ Real.sqrt (Module.finrank ℝ V) * p v := by
      intro v
      constructor
      · by_cases hv : v = 0
        · subst hv; simp
        · have hTv : 0 < ‖T v‖ := norm_pos_iff.mpr (T.map_ne_zero_iff.mpr hv)
          obtain ⟨y, hyB, hy_eq⟩ := hT_john.closedBall_subset
            (mem_closedBall_zero_iff.mpr (by
              rw [norm_smul (‖T v‖⁻¹ : ℝ) (T v), Real.norm_of_nonneg (inv_nonneg.mpr hTv.le),
                inv_mul_cancel₀ hTv.ne']))
          have hy_val : y = ‖T v‖⁻¹ • v := T.injective (by rw [hy_eq, map_smul])
          change p y ≤ 1 at hyB
          rwa [hy_val, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hTv.le),
            inv_mul_le_iff₀ hTv, mul_one] at hyB
      · by_cases hv : v = 0
        · subst hv; simp
        · have hpv : 0 < p v := lt_of_le_of_ne (apply_nonneg p v) (fun h ↦ hv (hp_def v h.symm))
          have hvB : (p v)⁻¹ • v ∈ B := by
            change p ((p v)⁻¹ • v) ≤ 1
            rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpv.le),
              inv_mul_cancel₀ hpv.ne']
          have hmem := mem_closedBall_zero_iff.mp (hTB_sub ⟨_, hvB, rfl⟩)
          rwa [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpv.le),
            inv_mul_le_iff₀ hpv, mul_comm] at hmem
    let A : E →ₗ[ℝ] E := V.subtype ∘ₗ T.toLinearMap ∘ₗ V.orthogonalProjectionOnto.toLinearMap
    refine ⟨A, fun w ↦ ?_⟩
    have hAw : ‖A w‖ = ‖T (V.orthogonalProjectionOnto w)‖ := rfl
    have hpw : p (V.orthogonalProjectionOnto w) = N w := by
      change N (V.orthogonalProjectionOnto w : E) = N w
      exact hproj_eq w
    have hdim_le : Real.sqrt (Module.finrank ℝ V) ≤ Real.sqrt (Module.finrank ℝ E) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (Submodule.finrank_le V))
    have hTv := hT_bounds (V.orthogonalProjectionOnto w)
    rw [hpw] at hTv
    rw [hAw]
    exact ⟨hTv.1, hTv.2.trans (mul_le_mul_of_nonneg_right hdim_le (apply_nonneg N w))⟩

end LinearMapEquiv

section SVDLowerBound

/-- If a seminorm `N` on `ℝ^{n + m}` satisfies `δ * ‖v‖ ≤ N v` (`0 < δ`) on an `n`-dimensional
subspace `P`, then there exists an orthonormal basis `b` of `ℝ^{n + m}` whose first `n`
coordinates bound `N` from below:
`δ / (√(max 1 n) * √(max 1 (n + m))) * ∑ i : Fin n, |a (Fin.castAdd m i)| ≤`
`N (∑ i, a i • b i)`. -/
public theorem exists_orthonormalBasis_lower_bound {n m : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin (n + m))))
    (P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + m))))
    (hP : Module.finrank ℝ P = n) {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ v ∈ P, δ * ‖v‖ ≤ N v) :
    ∃ b : OrthonormalBasis (Fin (n + m)) ℝ (EuclideanSpace ℝ (Fin (n + m))),
      ∀ a : Fin (n + m) → ℝ,
        δ / (Real.sqrt (max 1 n) * Real.sqrt (max 1 (n + m))) *
          (∑ i : Fin n, |a (Fin.castAdd m i)|) ≤ N (∑ i : Fin (n + m), a i • b i) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨EuclideanSpace.basisFun (Fin (0 + m)) ℝ, fun a ↦ ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    exact apply_nonneg N _
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hnm_pos : 0 < n + m := Nat.add_pos_left hn_pos m
    let E := EuclideanSpace ℝ (Fin (n + m))
    have hfin : Module.finrank ℝ E = n + m := finrank_euclideanSpace_fin
    obtain ⟨A, hA⟩ := exists_linearMap_norm_equiv N
    let eFin : Fin (Module.finrank ℝ E) ≃ Fin (n + m) := finCongr hfin
    let b : OrthonormalBasis (Fin (n + m)) ℝ E := A.rightSingularBasis.reindex eFin
    have hσ_ge : δ ≤ A.singularValues (n - 1) := by
      let S : Finset (Fin (Module.finrank ℝ E)) :=
        Finset.univ.filter fun i ↦ n - 1 ≤ (i : ℕ)
      let W : Submodule ℝ E := A.rightSingularBasis.spanIndices (S : Set _)
      have hScard : S.card = m + 1 := by
        have hbij : S = Finset.Ici ⟨n - 1, by omega⟩ := by
          ext i
          simp [S, Fin.le_def]
        rw [hbij, Fin.card_Ici]
        change Module.finrank ℝ E - (n - 1) = m + 1
        omega
      have hWdim : Module.finrank ℝ W = m + 1 := by
        rw [A.rightSingularBasis.finrank_spanIndices S, hScard]
      have hinf_ne : P ⊓ W ≠ ⊥ := by
        have hlt : Module.finrank ℝ E < Module.finrank ℝ P + Module.finrank ℝ W := by
          rw [hfin, hP, hWdim]
          omega
        exact Submodule.inf_ne_bot_of_finrank_lt hlt
      obtain ⟨x, hxPW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
      obtain ⟨hxP, hxW⟩ := Submodule.mem_inf.mp hxPW
      have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have h1 : δ * ‖x‖ ≤ ‖A x‖ := (hlow x hxP).trans (hA x).1
      have h2 : ‖A x‖ ≤ A.singularValues (n - 1) * ‖x‖ := by
        have hxW' : x ∈ A.rightSingularBasis.spanIndices {i | n - 1 ≤ (i : ℕ)} := by
          convert hxW using 2
          ext i
          simp [S]
        exact A.norm_apply_le_singularValues_mul_norm hxW'
      exact le_of_mul_le_mul_right (h1.trans h2) hx_norm_pos
    refine ⟨b, fun a ↦ ?_⟩
    let v : E := ∑ i : Fin (n + m), a i • b i
    have hAv_sq : ‖A v‖ ^ 2 = ∑ i : Fin (n + m), A.singularValues i ^ 2 * a i ^ 2 := by
      have hinner : ‖A v‖ ^ 2 = ⟪v, (LinearMap.adjoint A ∘ₗ A) v⟫_ℝ := by
        rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
      have hgram : (LinearMap.adjoint A ∘ₗ A) v =
          ∑ j : Fin (n + m), (A.singularValues j ^ 2 * a j) • b j := by
        simp only [v, map_sum, map_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hbj : b j = A.rightSingularBasis (eFin.symm j) := by
          simp [b, OrthonormalBasis.reindex_apply]
        have hval : ((eFin.symm j : Fin (Module.finrank ℝ E)) : ℕ) = (j : ℕ) := by
          simp [eFin]
        rw [hbj, A.adjoint_comp_self_rightSingularBasis, hval, smul_smul]
        congr 1
        simp [mul_comm]
      rw [hinner, hgram, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right, show v = ∑ i : Fin (n + m), a i • b i from rfl, sum_inner]
      have hdot : ∑ i : Fin (n + m), ⟪a i • b i, b j⟫_ℝ = a j := by
        rw [Finset.sum_eq_single j]
        · rw [inner_smul_left, real_inner_self_eq_norm_sq, b.norm_eq_one j]
          simp
        · intro i _ hij
          rw [inner_smul_left, b.orthonormal.2 hij]
          ring
        · intro hj
          exact (hj (Finset.mem_univ j)).elim
      rw [hdot]
      ring
    have hsum_ge :
        δ ^ 2 * ∑ i : Fin n, a (Fin.castAdd m i) ^ 2 ≤ ‖A v‖ ^ 2 := by
      rw [hAv_sq, Finset.mul_sum]
      let g : Fin n ↪ Fin (n + m) := ⟨Fin.castAdd m, Fin.castAdd_injective n m⟩
      have hsub : ∑ i : Fin n, A.singularValues (g i) ^ 2 * a (g i) ^ 2 ≤
          ∑ j : Fin (n + m), A.singularValues j ^ 2 * a j ^ 2 := by
        rw [← Finset.sum_map Finset.univ g (f := fun j ↦ A.singularValues j ^ 2 * a j ^ 2)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun j _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
      refine le_trans ?_ hsub
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi_le : (g i : ℕ) ≤ n - 1 := by
        change (i : ℕ) ≤ n - 1
        omega
      have hσ_i : δ ≤ A.singularValues (g i) :=
        hσ_ge.trans (A.singularValues_antitone hi_le)
      have hσ_sq : δ ^ 2 ≤ A.singularValues (g i) ^ 2 :=
        pow_le_pow_left₀ hδ.le hσ_i 2
      exact mul_le_mul_of_nonneg_right hσ_sq (sq_nonneg _)
    have hcs :
        (∑ i : Fin n, |a (Fin.castAdd m i)|) ^ 2 ≤
          (n : ℝ) * ∑ i : Fin n, a (Fin.castAdd m i) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
        (f := fun i : Fin n ↦ |a (Fin.castAdd m i)|)
      simpa only [Finset.card_univ, Fintype.card_fin, sq_abs] using h
    have hL1_le_Av :
        δ * (∑ i : Fin n, |a (Fin.castAdd m i)|) ≤ Real.sqrt n * ‖A v‖ := by
      have hsq : (δ * ∑ i : Fin n, |a (Fin.castAdd m i)|) ^ 2 ≤
          (Real.sqrt n * ‖A v‖) ^ 2 := by
        calc (δ * ∑ i : Fin n, |a (Fin.castAdd m i)|) ^ 2
            = δ ^ 2 * (∑ i : Fin n, |a (Fin.castAdd m i)|) ^ 2 := by ring
          _ ≤ δ ^ 2 * ((n : ℝ) * ∑ i : Fin n, a (Fin.castAdd m i) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg δ)
          _ = (n : ℝ) * (δ ^ 2 * ∑ i : Fin n, a (Fin.castAdd m i) ^ 2) := by ring
          _ ≤ (n : ℝ) * ‖A v‖ ^ 2 := mul_le_mul_of_nonneg_left hsum_ge (Nat.cast_nonneg n)
          _ = (Real.sqrt n * ‖A v‖) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      exact (pow_le_pow_iff_left₀
        (mul_nonneg hδ.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).mp hsq
    have hAv_le_N : ‖A v‖ ≤ Real.sqrt (n + m : ℕ) * N v := by
      have h := (hA v).2
      rwa [hfin] at h
    have hden_pos : 0 < Real.sqrt (max 1 n) * Real.sqrt (max 1 (n + m)) := by
      have h1 : (0 : ℝ) < (max 1 n : ℕ) := by exact_mod_cast (show 0 < max 1 n by omega)
      have h2 : (0 : ℝ) < (max 1 (n + m) : ℕ) := by
        exact_mod_cast (show 0 < max 1 (n + m) by omega)
      exact mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast h1))
        (Real.sqrt_pos.mpr (by exact_mod_cast h2))
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    have hcast_n : Real.sqrt (max (1 : ℝ) (n : ℝ)) = Real.sqrt (n : ℝ) := by
      congr 1
      exact max_eq_right (by exact_mod_cast hn_pos)
    have hcast_nm : Real.sqrt (max (1 : ℝ) ((n : ℝ) + (m : ℝ))) =
        Real.sqrt (n + m : ℕ) := by
      rw [Nat.cast_add]
      congr 1
      exact max_eq_right (by exact_mod_cast hnm_pos)
    calc δ * ∑ i : Fin n, |a (Fin.castAdd m i)|
        ≤ Real.sqrt (n : ℝ) * ‖A v‖ := hL1_le_Av
      _ ≤ Real.sqrt (n : ℝ) * (Real.sqrt (n + m : ℕ) * N v) :=
          mul_le_mul_of_nonneg_left hAv_le_N (Real.sqrt_nonneg _)
      _ = N v * (Real.sqrt (max 1 (n : ℝ)) * Real.sqrt (max 1 ((n : ℝ) + (m : ℝ)))) := by
          rw [hcast_n, hcast_nm]
          ring

end SVDLowerBound

end PaperLib.Seminorm
