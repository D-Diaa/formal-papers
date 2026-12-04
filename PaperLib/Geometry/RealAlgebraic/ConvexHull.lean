/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import PaperLib.Geometry.RealAlgebraic.Dimension
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.AlgebraicDependence

/-!
# Topological Interiors of Convex Sets, Semialgebraic Convex Hulls, and Frontier Polynomials

This module establishes the finite-dimensional topological regularity of convex sets, proves
semialgebraicity of convex hulls of real semialgebraic sets via Carathéodory's theorem, and
derives polynomial annihilation of semialgebraic frontiers and convex-hull boundaries under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Interior and frontier stability under closure for finite-dimensional convex sets**:
   over any Hausdorff finite-dimensional real topological vector space `E` (without assuming a
   norm), `affineSpan ℝ s = ⊤` implies `(interior (convexHull ℝ s)).Nonempty`, so every convex set
   `s : Set E` satisfies `interior (closure s) = interior s` and
   `frontier (closure s) = frontier s`, generalizing the normed-space identity unconditionally
   even when `interior s = ∅`.
2. **Semialgebraicity of convex hulls and polynomial annihilation of frontiers**:
   for any finite coordinate type `σ` (`[Finite σ]`) and any real semialgebraic set
   `s : Set (σ → ℝ)`, Carathéodory's theorem represents `convexHull ℝ s` as the polynomial image of
   a semialgebraic simplex–tuple product, making `convexHull ℝ s` semialgebraic by Tarski–Seidenberg
   projection closure (`TauCeti.HasSemialgebraicProjections ℝ`). Combining empty-interior
   semialgebraic frontier nullity (`TauCeti.IsSemialgebraic.interior_frontier_eq_empty`) with
   `TauCeti.IsSemialgebraic.exists_ne_zero_polynomial_of_interior_eq_empty` yields a nonzero
   polynomial vanishing on `frontier s`, `frontier (convexHull ℝ s)`, and
   `frontier (closure (convexHull ℝ s))`.
3. **Counterexamples and sharpness witnesses**:
   in `ℓ²(ℕ, ℝ)`, the finitely supported sequences form a dense convex subspace with empty interior
   (showing finite dimensionality is essential in
   `PaperLib.Convex.interior_closure_eq_interior_of_finiteDimensional`); in `Fin 2 → ℝ`, the
   standard unit 2-simplex is a semialgebraic convex hull whose frontier is annihilated by
   `X 0 * X 1 * (X 0 + X 1 - 1) ≠ 0`, while the open unit disk is convex and semialgebraic with
   nonempty interior and no nonzero annihilating polynomial.

## Main results

- `PaperLib.Convex.interior_convexHull_nonempty_of_affineSpan_eq_top`,
  `PaperLib.Convex.interior_nonempty_iff_affineSpan_eq_top_of_finiteDimensional`,
  `PaperLib.Convex.interior_closure_eq_interior_of_finiteDimensional`,
  `PaperLib.Convex.frontier_closure_eq_frontier`: topological interior and frontier stability under
  closure for finite-dimensional real convex sets.
- `PaperLib.IsSemialgebraic.convexHull`,
  `PaperLib.IsSemialgebraic.exists_ne_zero_polynomial_frontier`,
  `PaperLib.IsSemialgebraic.exists_ne_zero_polynomial_frontier_convexHull`,
  `PaperLib.IsSemialgebraic.exists_ne_zero_polynomial_frontier_closure_convexHull`:
  semialgebraicity of convex hulls and polynomial annihilation of frontiers.
- `PaperLib.Convex.finSuppLpTwo_interior_closure_ne_interior`,
  `PaperLib.Convex.unitSimplex_isSemialgebraic_frontier_polynomial`,
  `PaperLib.Convex.openUnitDisk_not_vanish_ne_zero_polynomial`: infinite-dimensional
  counterexample and planar boundary witnesses.

## References

- J. Bochnak, M. Coste, and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998,
  doi:10.1007/978-3-662-03718-8.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  doi:10.1515/9781400873173.
- A. Tarski, *A Decision Method for Elementary Algebra and Geometry*, University of California
  Press, 1951, doi:10.1525/9780520348097.
- S. Basu, R. Pollack, and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, Springer, 2006,
  doi:10.1007/3-540-33099-2.
-/

public section

open Filter MvPolynomial Set Topology

/-! ### Topological interior and frontier of finite-dimensional real convex sets -/

namespace PaperLib.Convex

section FiniteDimensionalTVS

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

/-- If the affine span of `s : Set E` in a Hausdorff finite-dimensional real topological vector
space is `⊤`, then the convex hull of `s` has nonempty interior. -/
theorem interior_convexHull_nonempty_of_affineSpan_eq_top {s : Set E}
    (h : affineSpan ℝ s = ⊤) : (interior (convexHull ℝ s)).Nonempty := by
  let d := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let eAff : E ≃ᵃ[ℝ] (Fin d → ℝ) := e.toLinearEquiv.toAffineEquiv
  have hspan : affineSpan ℝ (e '' s) = ⊤ := by
    have hAff : affineSpan ℝ (eAff.toAffineMap '' s) = ⊤ := by
      rw [← AffineSubspace.map_span eAff.toAffineMap s, h]
      exact top_unique fun y _ ↦ ⟨eAff.symm y, trivial, eAff.apply_symm_apply y⟩
    simpa [eAff] using hAff
  obtain ⟨y, hy⟩ := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hspan
  have himg : convexHull ℝ (e '' s) = e '' convexHull ℝ s :=
    (e.toLinearEquiv.toLinearMap.image_convexHull s).symm
  rw [himg] at hy
  change y ∈ interior (e.toHomeomorph '' convexHull ℝ s) at hy
  rw [← e.toHomeomorph.image_interior] at hy
  obtain ⟨x, hx, _⟩ := hy
  exact ⟨x, hx⟩

private lemma isClosed_affineSubspace (A : AffineSubspace ℝ E) : IsClosed (A : Set E) := by
  by_cases hemp : (A : Set E) = ∅
  · rw [hemp]
    exact isClosed_empty
  · obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr hemp
    have h_eq : (A : Set E) = (fun y : E ↦ y - p) ⁻¹' (A.direction : Set E) := by
      ext y
      simp only [SetLike.mem_coe, mem_preimage]
      refine ⟨fun hy ↦ AffineSubspace.vsub_mem_direction hy hp, fun hv ↦ ?_⟩
      simpa only [vsub_eq_sub, vadd_eq_add, sub_add_cancel] using
        AffineSubspace.vadd_mem_of_mem_direction hv hp
    rw [h_eq]
    exact A.direction.isClosed_of_finiteDimensional.preimage (by fun_prop)

omit [T2Space E] [FiniteDimensional ℝ E] in
private lemma affineSubspace_eq_top_of_nonempty_interior {A : AffineSubspace ℝ E}
    (hint : (interior (A : Set E)).Nonempty) : A = ⊤ := by
  obtain ⟨x, hx⟩ := hint
  have hxA : x ∈ A := interior_subset hx
  rw [eq_top_iff]
  intro y _
  let f : ℝ → E := fun t ↦ x + t • (y - x)
  have hf : Continuous f := by fun_prop
  have h0 : f 0 = x := by simp [f]
  have hnhds : f ⁻¹' (A : Set E) ∈ 𝓝 (0 : ℝ) := by
    refine hf.continuousAt.preimage_mem_nhds ?_
    rw [h0]
    exact mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hnhds
  have ht_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hmem : x + (ε / 2) • (y - x) ∈ A := hεsub ht_mem
  have hdir : (ε / 2) • (y - x) ∈ A.direction := by
    simpa only [vsub_eq_sub, add_sub_cancel_left] using
      AffineSubspace.vsub_mem_direction hmem hxA
  have hdir' : y - x ∈ A.direction := by
    simpa only [smul_smul, inv_mul_cancel₀ (half_pos hε).ne', one_smul] using
      A.direction.smul_mem (ε / 2)⁻¹ hdir
  simpa only [vsub_eq_sub, vadd_eq_add, sub_add_cancel] using
    AffineSubspace.vadd_mem_of_mem_direction hdir' hxA

/-- In a Hausdorff finite-dimensional real topological vector space, a convex set has nonempty
interior if and only if its affine span is the whole space. -/
theorem interior_nonempty_iff_affineSpan_eq_top_of_finiteDimensional {s : Set E}
    (hs : Convex ℝ s) : (interior s).Nonempty ↔ affineSpan ℝ s = ⊤ :=
  ⟨fun h ↦ affineSubspace_eq_top_of_nonempty_interior
    (h.mono (interior_mono (subset_affineSpan ℝ s))),
    fun h ↦ hs.convexHull_eq ▸ interior_convexHull_nonempty_of_affineSpan_eq_top h⟩

/-- In a Hausdorff finite-dimensional real topological vector space, the interior of the closure
of any convex set equals its interior, without assuming nonempty interior. -/
theorem interior_closure_eq_interior_of_finiteDimensional {s : Set E} (hs : Convex ℝ s) :
    interior (closure s) = interior s := by
  rcases (interior s).eq_empty_or_nonempty with hemp | hne
  · rw [hemp]
    refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have hcl_sub : closure s ⊆ (affineSpan ℝ s : Set E) :=
      closure_minimal (subset_affineSpan ℝ s) (isClosed_affineSubspace (affineSpan ℝ s))
    have htop : affineSpan ℝ s = ⊤ :=
      affineSubspace_eq_top_of_nonempty_interior ⟨x, interior_mono hcl_sub hx⟩
    obtain ⟨y, hy⟩ :=
      (interior_nonempty_iff_affineSpan_eq_top_of_finiteDimensional hs).mpr htop
    exact absurd (hemp ▸ hy) (notMem_empty y)
  · exact hs.interior_closure_eq_interior_of_nonempty_interior hne

/-- In a Hausdorff finite-dimensional real topological vector space, the frontier of the closure
of any convex set equals its frontier. -/
theorem frontier_closure_eq_frontier {s : Set E} (hs : Convex ℝ s) :
    frontier (closure s) = frontier s := by
  rw [frontier, closure_closure, interior_closure_eq_interior_of_finiteDimensional hs]
  rfl

end FiniteDimensionalTVS

end PaperLib.Convex

/-! ### Semialgebraicity of convex hulls and polynomial annihilation of frontiers -/

namespace PaperLib.IsSemialgebraic

section SemialgebraicConvexHull

open Function TauCeti

/-- **Semialgebraicity of convex hulls.** For any finite index type `σ` (`[Finite σ]`), the
convex hull of a real semialgebraic subset `s : Set (σ → ℝ)` is semialgebraic. -/
theorem convexHull {σ : Type*} [Finite σ] {s : Set (σ → ℝ)}
    (hs : IsSemialgebraic s) : IsSemialgebraic (_root_.convexHull ℝ s) := by
  classical
  cases nonempty_fintype σ
  -- Step 1: Parameterize `(Fin m)`-fold convex combinations from `s` by a semialgebraic set `K`.
  let m : ℕ := Fintype.card σ + 1
  let K : Set (Fin m ⊕ (Fin m × σ) → ℝ) :=
    (⋂ i : Fin m, {z | 0 ≤ eval z (X (Sum.inl i))}) ∩
      {z | eval z (∑ i : Fin m, X (Sum.inl i)) = eval z 1} ∩
      (⋂ i : Fin m, (fun z (j : σ) ↦ z (Sum.inr (i, j))) ⁻¹' s)
  have hK : IsSemialgebraic K :=
    ((IsSemialgebraic.iInter fun i ↦ isSemialgebraic_eval_nonneg (X (Sum.inl i))).inter
      (isSemialgebraic_eval_eq (∑ i : Fin m, X (Sum.inl i)) 1)).inter
      (IsSemialgebraic.iInter fun i ↦ hs.preimage_comp fun j ↦ Sum.inr (i, j))
  let P : σ → MvPolynomial (Fin m ⊕ (Fin m × σ)) ℝ :=
    fun j ↦ ∑ i : Fin m, X (Sum.inl i) * X (Sum.inr (i, j))
  -- Step 2: Identify `_root_.convexHull ℝ s` with the polynomial evaluation image of `K`.
  have himg : (fun z j ↦ eval z (P j)) '' K = _root_.convexHull ℝ s := by
    refine subset_antisymm ?_ fun x hx ↦ ?_
    · rintro _ ⟨z, ⟨⟨hw, hsum⟩, hzs⟩, rfl⟩
      have hconv : (fun j ↦ eval z (P j)) =
          ∑ i : Fin m, z (Sum.inl i) • (fun j ↦ z (Sum.inr (i, j))) := by
        ext j
        simp [P, map_sum, map_mul, eval_X, Finset.sum_apply]
      change (fun j ↦ eval z (P j)) ∈ _root_.convexHull ℝ s
      rw [hconv]
      refine (convex_convexHull ℝ s).sum_mem (fun i _ ↦ ?_) ?_ fun i _ ↦
        subset_convexHull ℝ s ?_
      · simpa only [mem_ofPred_eq, eval_X] using mem_iInter.mp hw i
      · simpa only [mem_ofPred_eq, map_sum, eval_X, map_one] using hsum
      · exact mem_preimage.mp (mem_iInter.mp hzs i)
    · -- Step 3: Embed a Carathéodory representation of length `≤ |σ| + 1` into `Fin m`.
      obtain ⟨ι, _, y, w, hys, hy_ind, hw₀, hw₁, rfl⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      obtain ⟨i₀⟩ : Nonempty ι := by
        by_contra h
        simp [not_nonempty_iff.mp h] at hw₁
      have hcard : Fintype.card ι ≤ Fintype.card (Fin m) := by
        rw [Fintype.card_fin]
        have hle : Fintype.card ι ≤ Module.finrank ℝ (σ → ℝ) + 1 :=
          hy_ind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
        rwa [Module.finrank_fintype_fun_eq_card] at hle
      obtain ⟨g⟩ := Embedding.nonempty_of_card_le hcard
      let w' : Fin m → ℝ := extend g w 0
      let y' : Fin m → σ → ℝ := extend g y (fun _ ↦ y i₀)
      let z : Fin m ⊕ (Fin m × σ) → ℝ := Sum.elim w' (uncurry y')
      refine ⟨z, ⟨⟨mem_iInter.mpr fun i ↦ ?_, ?_⟩, mem_iInter.mpr fun i ↦ ?_⟩, ?_⟩
      · change 0 ≤ eval z (X (Sum.inl i))
        simp only [eval_X, z, Sum.elim_inl, w']
        by_cases hi : ∃ a, g a = i
        · obtain ⟨a, rfl⟩ := hi
          rw [g.injective.extend_apply]
          exact (hw₀ a).le
        · rw [extend_apply' _ _ _ hi]
          rfl
      · change eval z (∑ i : Fin m, X (Sum.inl i)) = eval z 1
        simp only [map_sum, eval_X, map_one, z, Sum.elim_inl, w']
        rw [← hw₁]
        exact (Fintype.sum_of_injective g g.injective w (extend g w 0)
          (fun j hj ↦ extend_apply' w (0 : Fin m → ℝ) j hj)
          fun a ↦ (g.injective.extend_apply w 0 a).symm).symm
      · change (fun j ↦ z (Sum.inr (i, j))) ∈ s
        simp only [z, Sum.elim_inr, uncurry_apply_pair, y']
        by_cases hi : ∃ a, g a = i
        · obtain ⟨a, rfl⟩ := hi
          rw [g.injective.extend_apply]
          exact hys (mem_range_self a)
        · rw [extend_apply' _ _ _ hi]
          exact hys (mem_range_self i₀)
      · ext j
        simp only [P, map_sum, map_mul, eval_X, z, Sum.elim_inl, Sum.elim_inr, uncurry_apply_pair,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w', y']
        exact (Fintype.sum_of_injective g g.injective (fun i ↦ w i * y i j)
          (fun k ↦ extend g w 0 k * extend g y (fun _ ↦ y i₀) k j)
          (fun k hk ↦ by simp [extend_apply' w (0 : Fin m → ℝ) k hk])
          fun i ↦ by simp only [g.injective.extend_apply]).symm
  rw [← himg]
  exact hK.image_eval P

private lemma interior_frontier_eq_empty_of_finite {σ : Type*} [Finite σ]
    {s : Set (σ → ℝ)} (hs : IsSemialgebraic s) : interior (frontier s) = ∅ := by
  cases nonempty_fintype σ
  let e := Fintype.equivFin σ
  let φ : (σ → ℝ) ≃ₜ (Fin (Fintype.card σ) → ℝ) :=
    { toFun := fun x ↦ x ∘ e.symm
      invFun := fun y ↦ y ∘ e
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext i; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hφs : IsSemialgebraic (φ '' s) := by
    have himg : φ '' s = (fun y : Fin (Fintype.card σ) → ℝ ↦ y ∘ e) ⁻¹' s := by
      ext y
      simp only [mem_image, mem_preimage]
      refine ⟨?_, fun hy ↦ ⟨y ∘ e, hy, by ext i; simp [φ]⟩⟩
      rintro ⟨x, hx, rfl⟩
      simpa [φ, Function.comp_assoc] using hx
    rw [himg]
    exact hs.preimage_comp (e : σ → Fin (Fintype.card σ))
  have hfin : interior (frontier (φ '' s)) = ∅ :=
    hφs.interior_frontier_eq_empty
  have himg : φ '' interior (frontier s) = ∅ := by
    rw [φ.image_interior, φ.image_frontier, hfin]
  exact eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have hx' : φ x ∈ φ '' interior (frontier s) := mem_image_of_mem φ hx
    rw [himg] at hx'
    exact hx'

/-- **Polynomial annihilation of semialgebraic frontiers.** Every semialgebraic subset
`s : Set (σ → ℝ)` (`[Finite σ]`) has its topological frontier contained in the zero locus of a
nonzero multivariate polynomial. -/
theorem exists_ne_zero_polynomial_frontier {σ : Type*} [Finite σ]
    {s : Set (σ → ℝ)} (hs : IsSemialgebraic s) :
    ∃ p : MvPolynomial σ ℝ, p ≠ 0 ∧ ∀ x ∈ frontier s, eval x p = 0 :=
  hs.frontier.exists_ne_zero_polynomial_of_interior_eq_empty
    (interior_frontier_eq_empty_of_finite hs)

/-- **Polynomial annihilation of convex-hull frontiers.** For any finite index type `σ`
(`[Finite σ]`) and semialgebraic set `s : Set (σ → ℝ)`, there exists a nonzero polynomial
vanishing on `frontier (convexHull ℝ s)`. -/
theorem exists_ne_zero_polynomial_frontier_convexHull {σ : Type*} [Finite σ]
    {s : Set (σ → ℝ)} (hs : IsSemialgebraic s) :
    ∃ p : MvPolynomial σ ℝ, p ≠ 0 ∧ ∀ x ∈ frontier (_root_.convexHull ℝ s), eval x p = 0 :=
  exists_ne_zero_polynomial_frontier (convexHull hs)

/-- **Polynomial annihilation of closed convex-hull frontiers.** For any finite index type `σ`
(`[Finite σ]`) and semialgebraic set `s : Set (σ → ℝ)`, there exists a nonzero polynomial vanishing
on `frontier (closure (convexHull ℝ s))` (and simultaneously on `frontier (convexHull ℝ s)`). -/
theorem exists_ne_zero_polynomial_frontier_closure_convexHull
    {σ : Type*} [Finite σ] {s : Set (σ → ℝ)} (hs : IsSemialgebraic s) :
    ∃ p : MvPolynomial σ ℝ, p ≠ 0 ∧
      ∀ x ∈ frontier (closure (_root_.convexHull ℝ s)), eval x p = 0 := by
  obtain ⟨p, hp, hzero⟩ := exists_ne_zero_polynomial_frontier_convexHull hs
  rw [PaperLib.Convex.frontier_closure_eq_frontier (convex_convexHull ℝ s)]
  exact ⟨p, hp, hzero⟩

end SemialgebraicConvexHull

end PaperLib.IsSemialgebraic

/-! ### Non-vacuity and sharpness witnesses -/

namespace PaperLib.Convex

/-- Sharpness witness for finite dimensionality in
`PaperLib.Convex.interior_closure_eq_interior_of_finiteDimensional`: in `ℓ²(ℕ, ℝ)`, the finitely
supported sequences form a dense proper convex subspace with empty interior, so
`interior (closure S) ≠ interior S` and `frontier (closure S) ≠ frontier S`. -/
theorem finSuppLpTwo_interior_closure_ne_interior :
    let S : Set (lp (fun _ : ℕ ↦ ℝ) 2) := {x | {n : ℕ | x n ≠ 0}.Finite}
    Convex ℝ S ∧ interior S = ∅ ∧ closure S = univ ∧
      interior (closure S) ≠ interior S ∧
      frontier (closure S) ≠ frontier S := by
  intro S
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a b _ _ _
    refine (hx.union hy).subset fun n hn ↦ ?_
    by_contra hxy
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hxy
    simp only [mem_ofPred_eq, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hxy.1, hxy.2, mul_zero, add_zero, ne_eq, not_true_eq_false] at hn
  have hz_memℓp : Memℓp (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) 2 := by
    refine memℓp_gen ?_
    have hsum0 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 : ℕ)) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    have hsum : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (2 : ℕ)) :=
      (hsum0.comp_injective Nat.succ_injective).congr fun n ↦ by
        simp [Nat.cast_add, Nat.cast_one]
    refine hsum.congr fun n ↦ ?_
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [Real.norm_eq_abs, one_div, abs_inv, abs_of_pos hn, ENNReal.toReal_ofNat,
      Real.rpow_two, inv_pow]
  let z : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n : ℕ ↦ 1 / ((n : ℝ) + 1), hz_memℓp⟩
  have hz_notMem : z ∉ S := by
    intro hz
    have hz_fin : {n : ℕ | z n ≠ 0}.Finite := hz
    have huniv : {n : ℕ | z n ≠ 0} = univ := eq_univ_of_forall fun n ↦ by
      change 1 / ((n : ℝ) + 1) ≠ 0
      positivity
    rw [huniv] at hz_fin
    exact Set.infinite_univ hz_fin
  have hS_int : interior S = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have hxS : x ∈ S := interior_subset hx
    let f : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun t ↦ x + t • z
    have hnhds : f ⁻¹' S ∈ 𝓝 (0 : ℝ) :=
      (by fun_prop : Continuous f).continuousAt.preimage_mem_nhds
        (by simpa [f] using isOpen_interior.mem_nhds hx)
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hnhds
    have ht_mem : x + (ε / 2) • z ∈ S := hεsub (by
      simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε)
    refine hz_notMem ((ht_mem.union hxS).subset fun n hzn ↦ ?_)
    by_contra hcontra
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, lp.coeFn_add, lp.coeFn_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcontra
    have hmul : (ε / 2) * z n = 0 := by linarith [hcontra.1, hcontra.2]
    exact hzn ((mul_eq_zero.mp hmul).resolve_left (half_pos hε).ne')
  have hS_cl : closure S = univ := by
    refine eq_univ_of_forall fun f ↦ ?_
    have hfact : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
    have hhas := lp.hasSum_single (p := (2 : ENNReal)) (by simp) f
    refine mem_closure_of_tendsto hhas (Eventually.of_forall fun F ↦ ?_)
    refine F.finite_toSet.subset fun n hn ↦ ?_
    by_contra hnF
    apply hn
    simp only [lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i hi ↦ Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hnF).symm _
  have hint_cl : interior (closure S) = univ := by
    rw [hS_cl, interior_univ]
  have hne_int : interior (closure S) ≠ interior S := by
    rw [hint_cl, hS_int]
    exact Set.empty_ne_univ.symm
  have hne_fr : frontier (closure S) ≠ frontier S := by
    have h1 : frontier (closure S) = ∅ := by
      rw [frontier, closure_closure, hS_cl, interior_univ, Set.sdiff_self]
    have h2 : frontier S = univ := by
      rw [frontier, hS_cl, hS_int, sdiff_empty]
    rw [h1, h2]
    exact empty_ne_univ
  exact ⟨hS_conv, hS_int, hS_cl, hne_int, hne_fr⟩

open TauCeti

/-- Positive convex-hull witness on `Fin 2 → ℝ`: the unit 2-simplex
`Δ = convexHull ℝ {![0, 0], ![1, 0], ![0, 1]}` is semialgebraic, satisfies
`frontier (closure Δ) = frontier Δ`, has nonempty interior, and its frontier is annihilated by the
nonzero polynomial `X 0 * X 1 * (X 0 + X 1 - 1)`. -/
theorem unitSimplex_isSemialgebraic_frontier_polynomial :
    let Δ : Set (Fin 2 → ℝ) := convexHull ℝ {![0, 0], ![1, 0], ![0, 1]}
    let p : MvPolynomial (Fin 2) ℝ := X 0 * X 1 * (X 0 + X 1 - 1)
    IsSemialgebraic Δ ∧ frontier (closure Δ) = frontier Δ ∧
      (interior Δ).Nonempty ∧ p ≠ 0 ∧
      ∀ x ∈ frontier Δ, eval x p = 0 := by
  intro Δ p
  have hsemi : IsSemialgebraic Δ :=
    PaperLib.IsSemialgebraic.convexHull
      ((toFinite ({![0, 0], ![1, 0], ![0, 1]} : Set (Fin 2 → ℝ))).isSemialgebraic)
  have hfr_cl : frontier (closure Δ) = frontier Δ :=
    frontier_closure_eq_frontier (convex_convexHull ℝ _)
  let T : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}
  have hT_conv : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx.2.2, hy.2.2]
  have hΔ_eq : Δ = T := by
    refine subset_antisymm (convexHull_min ?_ hT_conv) fun x hx ↦ ?_
    · rintro y (rfl | rfl | rfl) <;> simp [T]
    · let w : Fin 3 → ℝ := ![1 - x 0 - x 1, x 0, x 1]
      let v : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 1]]
      have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ by
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, w, Matrix.cons_val_zero]
          linarith [hx.2.2]
        · simp only [Fin.mk_one, Fin.isValue, w, Matrix.cons_val_one]
          exact hx.1
        · simp only [Fin.reduceFinMk, Fin.isValue, w, Matrix.cons_val]
          exact hx.2.1
      have hw_sum : ∑ i : Fin 3, w i = 1 := by
        simp only [Fin.sum_univ_three, w, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        ring
      have hv_mem : ∀ i, v i ∈ Δ := fun i ↦ by
        fin_cases i <;> exact subset_convexHull ℝ _ (by simp [v])
      have hx_eq : ∑ i : Fin 3, w i • v i = x := by
        ext j
        fin_cases j <;> simp [Fin.sum_univ_three, w, v]
      exact hx_eq ▸ (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw_nonneg i) hw_sum
        (fun i _ ↦ hv_mem i)
  let U : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1}
  have hU_eq : U = {x : Fin 2 → ℝ | 0 < x 0} ∩
      ({x : Fin 2 → ℝ | 0 < x 1} ∩ {x : Fin 2 → ℝ | x 0 + x 1 < 1}) := rfl
  have hU_open : IsOpen U := by
    rw [hU_eq]
    exact (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
        (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const))
  have hU_sub : U ⊆ Δ := hΔ_eq ▸ fun _ hx ↦ ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
  have hU_int : U ⊆ interior Δ := interior_maximal hU_sub hU_open
  have hΔ_closed : IsClosed Δ := by
    have hT_eq : T = {x : Fin 2 → ℝ | 0 ≤ x 0} ∩
        ({x : Fin 2 → ℝ | 0 ≤ x 1} ∩ {x : Fin 2 → ℝ | x 0 + x 1 ≤ 1}) := rfl
    rw [hΔ_eq, hT_eq]
    exact (isClosed_le continuous_const (continuous_apply 0)).inter
      ((isClosed_le continuous_const (continuous_apply 1)).inter
        (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const))
  have hint_ne : (interior Δ).Nonempty :=
    ⟨![1 / 4, 1 / 4], hU_int ⟨by norm_num, by norm_num, by norm_num⟩⟩
  have hp_ne : p ≠ 0 := by
    intro h0
    have hev := congrArg (eval ![1, 1]) h0
    simp [p] at hev
  have hp_fr : ∀ x ∈ frontier Δ, eval x p = 0 := by
    intro x hx
    have hxT : x ∈ T := hΔ_eq ▸ hΔ_closed.closure_eq ▸ hx.1
    have hxnotU : x ∉ U := fun h ↦ hx.2 (hU_int h)
    have hcase : x 0 = 0 ∨ x 1 = 0 ∨ x 0 + x 1 = 1 := by
      by_contra h
      push Not at h
      exact hxnotU ⟨lt_of_le_of_ne hxT.1 h.1.symm, lt_of_le_of_ne hxT.2.1 h.2.1.symm,
        lt_of_le_of_ne hxT.2.2 h.2.2⟩
    simp only [p, map_mul, map_sub, map_add, eval_X, map_one]
    rcases hcase with h0 | h1 | h01
    · simp [h0]
    · simp [h1]
    · simp [h01, sub_self]
  exact ⟨hsemi, hfr_cl, hint_ne, hp_ne, hp_fr⟩

/-- Sharpness of `interior s = ∅` in
`TauCeti.IsSemialgebraic.exists_ne_zero_polynomial_of_interior_eq_empty` together with an explicit
frontier annihilator: the open unit disk `D = {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 < 1}` is convex
and semialgebraic with nonempty interior, no nonzero polynomial vanishes on `D`, yet
`X 0 ^ 2 + X 1 ^ 2 - 1 ≠ 0` vanishes on `frontier D`. -/
theorem openUnitDisk_not_vanish_ne_zero_polynomial :
    let D : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 < 1}
    let p : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2 - 1
    IsSemialgebraic D ∧ Convex ℝ D ∧ (interior D).Nonempty ∧
      (∀ q : MvPolynomial (Fin 2) ℝ, (∀ x ∈ D, eval x q = 0) → q = 0) ∧
      (p ≠ 0 ∧ ∀ x ∈ frontier D, eval x p = 0) := by
  intro D p
  have hsemi : IsSemialgebraic D := by
    convert isSemialgebraic_eval_lt (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) 1 using 1
    ext x
    simp [D]
  have hconv : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    have hx' : x 0 ^ 2 + x 1 ^ 2 < 1 := hx
    have hy' : y 0 ^ 2 + y 1 ^ 2 < 1 := hy
    have hid : (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 +
        a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) =
        (a + b) * (a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2)) := by
      ring
    rw [hab, one_mul] at hid
    have hsq : 0 ≤ a * b * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by positivity
    have hlt : a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2) < 1 := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_add] at hab
        subst hab
        simpa using hy'
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · simp only [add_zero] at hab
          subst hab
          simpa using hx'
        · nlinarith [mul_lt_mul_of_pos_left hx' ha_pos, mul_lt_mul_of_pos_left hy' hb_pos]
    change (a • x + b • y) 0 ^ 2 + (a • x + b • y) 1 ^ 2 < 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hopen : IsOpen D :=
    isOpen_lt (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const
  have hint : (interior D).Nonempty := by
    rw [hopen.interior_eq]
    exact ⟨0, by simp [D]⟩
  have hno_poly : ∀ q : MvPolynomial (Fin 2) ℝ, (∀ x ∈ D, eval x q = 0) → q = 0 := by
    intro q hq
    refine MvPolynomial.funext_set (fun _ : Fin 2 ↦ Ioo (-1 / 2 : ℝ) (1 / 2))
      (fun _ ↦ Ioo_infinite (by norm_num)) fun x hx ↦ ?_
    have hx0 : x 0 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := hx 0 (mem_univ _)
    have hx1 : x 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := hx 1 (mem_univ _)
    have hxD : x ∈ D := by
      change x 0 ^ 2 + x 1 ^ 2 < 1
      nlinarith [hx0.1, hx0.2, hx1.1, hx1.2]
    simpa only [map_zero] using hq x hxD
  have hp_ne : p ≠ 0 := by
    intro h0
    have hev := congrArg (eval 0) h0
    simp [p] at hev
  have hp_fr : ∀ x ∈ frontier D, eval x p = 0 := by
    intro x hx
    let B : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 ≤ 1}
    have hB_closed : IsClosed B :=
      isClosed_le (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const
    have hcl_sub : closure D ⊆ B := closure_minimal
      (fun y (hy : y ∈ D) ↦ show y 0 ^ 2 + y 1 ^ 2 ≤ 1 from le_of_lt (mem_ofPred_eq.mp hy))
      hB_closed
    have hle : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := hcl_sub hx.1
    have hnotlt : ¬ x 0 ^ 2 + x 1 ^ 2 < 1 := by
      rw [frontier, hopen.interior_eq] at hx
      exact hx.2
    have heq : x 0 ^ 2 + x 1 ^ 2 = 1 := le_antisymm hle (not_lt.mp hnotlt)
    simp [p, heq, sub_self]
  exact ⟨hsemi, hconv, hint, hno_poly, hp_ne, hp_fr⟩

end PaperLib.Convex
