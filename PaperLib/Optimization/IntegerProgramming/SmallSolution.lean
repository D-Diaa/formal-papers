/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.IntegerProgramming.Basic

import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# Integer Linear Programming Small-Solution Bounds and Extreme-Point Estimates

This module establishes quantitative Cramer bounds on extreme points of integral half-space
polyhedra, bounded-ILP solution bounds, and the universal and objective-preserving small-solution
theorems for integer linear programming (`ILP ∈ NP`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Cramer extreme-point bounds**: any extreme point `x` of `{x | A *ᵥ x ≤ b}` for an integer
  system `(A, b)` with `|A i j|, |b i| ≤ B` satisfies Cramer's formula on an invertible `n × n`
  active integer submatrix and entry bound `|x j| ≤ n! * B ^ n`.
- **Bounded-ILP relaxation tightness**: if a nonempty integer linear feasible set
  `{z : Fin n → ℤ | A *ᵥ z ≤ b}` is bounded, then its LP relaxation is bounded and every feasible
  integer vector satisfies `|z j| ≤ n! * B ^ n`.
- **Line-free polyhedral Minkowski decomposition and universal ILP small-solution theorem**: any
  line-free real half-space polyhedron decomposes into `convexHull ℝ (extremePoints ℝ P)` plus its
  recession cone; whenever `A *ᵥ x₀ ≤ b` is feasible (and optionally `c ⬝ᵥ r ≥ 0` for integer
  recession directions `r`), there exists `xBar : Fin n → ℤ` with `A *ᵥ xBar ≤ b`,
  `c ⬝ᵥ xBar ≤ c ⬝ᵥ x₀`, and `|xBar j| ≤ (n + 2) * n! * B ^ n`, together with an explicit
  polynomial binary bit-length bound.

## Main results

Inside `PaperLib.Optimization.IntegerProgramming`:

* `exists_cramer_of_mem_extremePoints_halfspacePolyhedron`,
  `mem_extremePoints_halfspacePolyhedron_abs_le`:
  Cramer characterization and `n! * B ^ n` entry bound for extreme points of integral polyhedra.
* `isBounded_halfspacePolyhedron_of_isBounded_inter_intPoints`,
  `abs_le_of_mem_bounded_halfspacePolyhedron_inter_intPoints`:
  LP-relaxation boundedness and `n! * B ^ n` entry bound for bounded integer feasible sets.
* `exists_convexHull_extremePoints_add_recessionCone`:
  Minkowski decomposition of line-free half-space polyhedra.
* `exists_int_sol_dotProduct_le_and_abs_le`, `exists_int_sol_abs_le`,
  `exists_min_int_sol_abs_le`, `nat_bitLength_smallSolution_le`:
  universal, objective-preserving, and optimal ILP small-solution bounds and bit-length estimate.

## References

* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley-Interscience Series in Discrete
  Mathematics, John Wiley & Sons, Chichester (1986), Sections 8.5, 8.9, and 17.1.
* C. H. Papadimitriou, "On the complexity of integer programming", *Journal of the ACM* **28**
  (1981), no. 4, 765–768.
* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series **28**, Princeton University
  Press, Princeton, NJ (1970), Sections 17–19, ISBN 0-691-08069-0.
* [B. Simon, *Convexity: An Analytic Viewpoint*][simon2011], Cambridge University Press (2011),
  Ch. 8 & Ch. 10, doi:10.1017/CBO9780511910135.
* I. Borosh and L. B. Treybig, "Bounds on positive integral solutions of linear Diophantine
  equations", *Proceedings of the American Mathematical Society* **55** (1976), no. 2, 299–304.

## Tags

integer linear programming, small solution, Cramer bound, Minkowski-Weyl, extreme point,
recession cone
-/

public section

open scoped Matrix Pointwise

namespace PaperLib.Optimization.IntegerProgramming

/-! ### Private Geometry and Summation Helpers -/

section PrivateHelpers

private lemma abs_coord_le_of_mem_convexHull {n : ℕ} {S : Set (Fin n → ℝ)} {C : ℝ}
    (hS : ∀ e ∈ S, ∀ j : Fin n, |e j| ≤ C) {v : Fin n → ℝ}
    (hv : v ∈ convexHull ℝ S) (j : Fin n) : |v j| ≤ C := by
  have hsub : convexHull ℝ S ⊆ {y : Fin n → ℝ | |y j| ≤ C} := by
    refine convexHull_min (fun e he ↦ hS e he j) ?_
    intro y₁ hy₁ y₂ hy₂ t₁ t₂ ht₁ ht₂ ht12
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy₁ hy₂ ⊢
    calc |t₁ * y₁ j + t₂ * y₂ j| ≤ |t₁ * y₁ j| + |t₂ * y₂ j| := abs_add_le _ _
      _ = t₁ * |y₁ j| + t₂ * |y₂ j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht₁, abs_of_nonneg ht₂]
      _ ≤ t₁ * C + t₂ * C :=
        add_le_add (mul_le_mul_of_nonneg_left hy₁ ht₁) (mul_le_mul_of_nonneg_left hy₂ ht₂)
      _ = (t₁ + t₂) * C := (add_mul _ _ _).symm
      _ = C := by rw [ht12, one_mul]
  exact hsub hv

private lemma sum_fin_ite_val_eq_mul {n : ℕ} (a u : Fin n → ℝ) (j : Fin n) :
    (∑ c : Fin n, (if c.1 = j.1 then a c else 0) * u c) = a j * u j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro c _ hc
    have hne : c.1 ≠ j.1 := fun hv ↦ hc (Fin.ext hv)
    simp [hne]
  · intro hm
    exact False.elim (hm (Finset.mem_univ j))

end PrivateHelpers

/-! ### 1. Determinant and Extreme-Point Cramer Bounds -/

section DetAndCramer

private lemma span_activeRows_eq_top {ι : Type*} {n : ℕ} {A : Matrix ι (Fin n) ℝ}
    (hker : ∀ w : Fin n → ℝ, (∀ i : ι, (A *ᵥ w) i = 0) → w = 0) :
    Submodule.span ℝ (Set.range (fun i : ι ↦ A i)) = ⊤ := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ (Set.range (fun i : ι ↦ e.symm (A i)))
  have hU_orth : Uᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_orthogonal] at hw
    have hw_ker : ∀ i : ι, (A *ᵥ e w) i = 0 := fun i ↦ by
      have hi := hw (e.symm (A i)) (Submodule.subset_span ⟨i, rfl⟩)
      have h_eq : @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (e.symm (A i)) w = A i ⬝ᵥ e w := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [e, RCLike.inner_apply, conj_trivial, mul_comm]
      simpa [Matrix.mulVec, h_eq] using hi
    have hew : e w = 0 := hker (e w) hw_ker
    have hw0 : w = 0 := e.injective (hew.trans (map_zero e).symm)
    simpa using hw0
  have hU_top : U = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hU_orth
  have hmap : U.map e.toLinearMap = ⊤ := by
    rw [hU_top, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  rw [← hmap, Submodule.map_span]
  congr 1
  ext v
  simp

/-- Every extreme point `x` of an integral half-space polyhedron `{x | A *ᵥ x ≤ b}` in `Fin n → ℝ`
is determined by Cramer's rule on an invertible `n × n` submatrix of active rows of `A` and
corresponding entries of `b`. -/
theorem exists_cramer_of_mem_extremePoints_halfspacePolyhedron {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) {x : Fin n → ℝ}
    (hx : x ∈ Set.extremePoints ℝ
      ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)))) :
    ∃ (rows : Fin n → Fin m),
      let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun r c ↦ A (rows r) c
      let bsub : Fin n → ℤ := fun r ↦ b (rows r)
      M.det ≠ 0 ∧ ∀ r : Fin n, (M.map (Int.cast : ℤ → ℝ) *ᵥ x) r = (bsub r : ℝ) ∧
        ∀ j : Fin n, (M.det : ℝ) * x j = (M.cramer bsub j : ℝ) := by
  classical
  -- Step 1: Extract a basis of `n` active rows of `A` at the extreme point `x`.
  let AR : Matrix (Fin m) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  let bR : Fin m → ℝ := fun i ↦ (b i : ℝ)
  obtain ⟨_, hact⟩ := (AR.mem_extremePoints_halfspacePolyhedron_iff).mp hx
  let I := {i : Fin m // (AR *ᵥ x) i = bR i}
  let AI : Matrix I (Fin n) ℝ := Matrix.of fun i j ↦ AR i.1 j
  have hker : ∀ w : Fin n → ℝ, (∀ i : I, (AI *ᵥ w) i = 0) → w = 0 := fun w hw ↦
    hact w fun i hi ↦ hw ⟨i, hi⟩
  let s : Set (Fin n → ℝ) := Set.range (fun i : I ↦ AI i)
  have hspan_top : Submodule.span ℝ s = ⊤ := span_activeRows_eq_top hker
  obtain ⟨Bset, hBsub, hBspan, hBli⟩ := exists_linearIndependent ℝ s
  have hBspan_top : Submodule.span ℝ Bset = ⊤ := hBspan.trans hspan_top
  let bBasis : Module.Basis Bset ℝ (Fin n → ℝ) :=
    Module.Basis.mk hBli (by simpa using hBspan_top.ge)
  have hB_fin : Bset.Finite := (Set.finite_range (fun i : I ↦ AI i)).subset hBsub
  let _ : Fintype Bset := hB_fin.fintype
  have hcard : Fintype.card Bset = n := by
    simpa [Module.finrank_fin_fun] using (Module.finrank_eq_card_basis bBasis).symm
  let equivIdx : Fin n ≃ Bset := (Fintype.equivFinOfCardEq hcard).symm
  have hrow_in (k : Fin n) : ∃ i : I, AI i = (equivIdx k).1 := by
    have hm := hBsub (equivIdx k).2
    simpa [s] using hm
  choose rowsI hrowsI using hrow_in
  -- Step 2: Form the invertible `n × n` integer submatrix `M` and verify `M *ᵥ x = bsub`.
  let rows : Fin n → Fin m := fun r ↦ (rowsI r).1
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun r c ↦ A (rows r) c
  let bsub : Fin n → ℤ := fun r ↦ b (rows r)
  let MR : Matrix (Fin n) (Fin n) ℝ := M.map (Int.cast : ℤ → ℝ)
  have hMR_eq : MR = Matrix.of fun r c ↦ AI (rowsI r) c := by
    ext r c; simp [MR, M, AI, AR, rows]
  have hMR_rows : MR.row = fun r ↦ (equivIdx r).1 := by
    ext r c
    have hc := congrFun (hrowsI r) c
    simpa [Matrix.row, hMR_eq] using hc
  have hli_MR : LinearIndependent ℝ MR.row := by
    rw [hMR_rows]
    exact hBli.comp equivIdx equivIdx.injective
  have hMR_det : MR.det ≠ 0 :=
    Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.Nonsingular.of_linearIndependent_row hli_MR)
  have hM_det : M.det ≠ 0 := by
    intro h0
    apply hMR_det
    have hmap : MR.det = ((M.det : ℤ) : ℝ) := by
      change (M.map (Int.castRingHom ℝ)).det = Int.castRingHom ℝ M.det
      exact ((Int.castRingHom ℝ).map_det M).symm
    rw [hmap, h0, Int.cast_zero]
  have heq_row (r : Fin n) : (MR *ᵥ x) r = (bsub r : ℝ) := by
    have hact_r : (AR *ᵥ x) (rows r) = bR (rows r) := (rowsI r).2
    simpa [MR, M, bsub, AR, bR, Matrix.mulVec, dotProduct] using hact_r
  have hmul : MR *ᵥ x = fun r ↦ (bsub r : ℝ) := funext heq_row
  -- Step 3: Deduce Cramer's identity `(M.det : ℝ) * x j = (M.cramer bsub j : ℝ)`.
  have hdet_eq : (M.det : ℝ) = MR.det := by
    change Int.castRingHom ℝ M.det = (M.map (Int.castRingHom ℝ)).det
    exact (Int.castRingHom ℝ).map_det M
  have hcramer_vec : MR *ᵥ ((M.det : ℝ) • x) = MR *ᵥ (fun j ↦ (M.cramer bsub j : ℝ)) := by
    rw [Matrix.mulVec_smul, hmul, hdet_eq]
    have hcram : MR *ᵥ MR.cramer (fun r ↦ (bsub r : ℝ)) = MR.det • (fun r ↦ (bsub r : ℝ)) :=
      Matrix.mulVec_cramer MR (fun r ↦ (bsub r : ℝ))
    have hmap_cram : MR.cramer (fun r ↦ (bsub r : ℝ)) = fun j ↦ (M.cramer bsub j : ℝ) := by
      ext j
      rw [Matrix.cramer_apply, Matrix.cramer_apply]
      have hupd : MR.updateCol j (fun r ↦ (bsub r : ℝ)) =
          (M.updateCol j bsub).map (Int.castRingHom ℝ) := by
        ext r c
        by_cases hc : c = j <;> simp [MR, hc]
      rw [hupd]
      exact ((Int.castRingHom ℝ).map_det (M.updateCol j bsub)).symm
    rw [← hmap_cram, hcram]
  have hinj : Function.Injective (fun y : Fin n → ℝ ↦ MR *ᵥ y) := by
    intro y₁ y₂ hy
    dsimp only at hy
    have hsub : MR *ᵥ (y₁ - y₂) = 0 := by rw [Matrix.mulVec_sub, hy, sub_self]
    have h0 : y₁ - y₂ = 0 := by
      by_contra hne
      exact hMR_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨y₁ - y₂, hne, hsub⟩)
    exact sub_eq_zero.mp h0
  have hvec_eq : (M.det : ℝ) • x = fun j ↦ (M.cramer bsub j : ℝ) := hinj hcramer_vec
  refine ⟨rows, hM_det, fun r ↦ ⟨heq_row r, fun j ↦ ?_⟩⟩
  simpa [Pi.smul_apply, smul_eq_mul] using congrFun hvec_eq j

/-- Every extreme point `x` of `{x | A *ᵥ x ≤ b}` for an integer system `(A, b)` with entrywise
bound `B` satisfies `|x j| ≤ n! * B ^ n` at every coordinate `j`. -/
theorem mem_extremePoints_halfspacePolyhedron_abs_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) {B : ℕ}
    (hA : ∀ i j, |A i j| ≤ (B : ℤ)) (hb : ∀ i, |b i| ≤ (B : ℤ))
    {x : Fin n → ℝ}
    (hx : x ∈ Set.extremePoints ℝ
      ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))))
    (j : Fin n) : |x j| ≤ ((Nat.factorial n * B ^ n : ℕ) : ℝ) := by
  obtain ⟨rows, hM_det, hspec⟩ := exists_cramer_of_mem_extremePoints_halfspacePolyhedron A b hx
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun r c ↦ A (rows r) c
  let bsub : Fin n → ℤ := fun r ↦ b (rows r)
  have hmul : (M.det : ℝ) * x j = (M.cramer bsub j : ℝ) := (hspec j).2 j
  have hM_abs : 1 ≤ |M.det| := Int.one_le_abs hM_det
  have hupd_le : ∀ r c, AbsoluteValue.abs ((M.updateCol j bsub) r c) ≤ (B : ℤ) := fun r c ↦ by
    by_cases hc : c = j
    · subst hc; simpa [bsub, Matrix.updateCol_self] using hb (rows r)
    · simpa [M, Matrix.updateCol_ne hc] using hA (rows r) c
  have hnum_int : |M.cramer bsub j| ≤ ((Nat.factorial n * B ^ n : ℕ) : ℤ) := by
    rw [Matrix.cramer_apply]
    simpa [nsmul_eq_mul, Fintype.card_fin] using
      Matrix.det_le (abv := AbsoluteValue.abs) hupd_le
  have hnum_real : |(M.det : ℝ) * x j| ≤ ((Nat.factorial n * B ^ n : ℕ) : ℝ) := by
    rw [hmul]
    exact_mod_cast hnum_int
  have hdet_real : (1 : ℝ) ≤ |(M.det : ℝ)| := by exact_mod_cast hM_abs
  rw [abs_mul] at hnum_real
  calc |x j| = 1 * |x j| := (one_mul _).symm
    _ ≤ |(M.det : ℝ)| * |x j| := mul_le_mul_of_nonneg_right hdet_real (abs_nonneg _)
    _ ≤ ((Nat.factorial n * B ^ n : ℕ) : ℝ) := hnum_real

end DetAndCramer

/-! ### 2. Bounded-ILP Relaxation Tightness and Bounds -/

section BoundedILP

/-- If a nonempty integer linear feasible set `P ∩ intPoints (Fin n)` is bounded, then the
continuous rational polyhedron `P` itself is bounded. -/
theorem isBounded_halfspacePolyhedron_of_isBounded_inter_intPoints {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (hne : ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) ∩
      intPoints (Fin n)).Nonempty)
    (hbdd : Bornology.IsBounded
      ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) ∩
        intPoints (Fin n))) :
    Bornology.IsBounded
      ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) := by
  let P := (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))
  have hP_rat : TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin n)) P :=
    isRationalPolyhedron_int_halfspacePolyhedron A b
  obtain ⟨x₀, hx₀P, hx₀Z⟩ := hne
  have hP_ne : P.Nonempty := ⟨x₀, hx₀P⟩
  obtain ⟨V, R, _, _, hR_int, hP_eq, hrec⟩ :=
    exists_finset_conv_add_cone_of_isRationalPolyhedron hP_rat hP_ne
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall x₀
  have hR_zero : ∀ r ∈ R, r = 0 := by
    intro r hr
    by_contra hr0
    have hr_cone : r ∈ (PointedCone.hull ℝ (R : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
      PointedCone.subset_hull hr
    have hr_rec : r ∈ Set.recessionCone ℝ P := by rw [← hrec] at hr_cone; exact hr_cone
    obtain ⟨j, hj⟩ : ∃ j : Fin n, r j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hr0 (funext hall)
    have hpos : 0 < |r j| := abs_pos.mpr hj
    let k : ℕ := Nat.ceil ((max C 0 + 1) / |r j|)
    have hk_ge : (max C 0 + 1) / |r j| ≤ (k : ℝ) := Nat.le_ceil _
    have hk_mem : x₀ + (k : ℤ) • r ∈ P ∩ intPoints (Fin n) := by
      refine ⟨?_, add_mem_intPoints hx₀Z (zsmul_mem_intPoints (hR_int hr) k)⟩
      have hk_smul : (k : ℤ) • r = (k : ℝ) • r := by ext i; simp
      rw [hk_smul]
      exact Set.mem_recessionCone.mp hr_rec x₀ hx₀P (k : ℝ) (Nat.cast_nonneg k)
    have hball := hC hk_mem
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] at hball
    have hcoord : ‖((k : ℤ) • r) j‖ ≤ ‖(k : ℤ) • r‖ := norm_le_pi_norm _ j
    have hnorm_j : max C 0 + 1 ≤ ‖((k : ℤ) • r) j‖ := by
      have hk_eq : ((k : ℤ) • r) j = (k : ℝ) * r j := by simp
      rw [hk_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      exact (div_le_iff₀ hpos).mp hk_ge
    have hcontra : max C 0 + 1 ≤ C := (hnorm_j.trans hcoord).trans hball
    linarith [le_max_left C 0]
  have hcone_bot : (PointedCone.hull ℝ (R : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) = {0} := by
    ext z
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hz
      refine Submodule.span_induction ?_ rfl ?_ ?_ hz
      · intro r hr; exact hR_zero r hr
      · intro _ _ _ _ ha hb; simp [ha, hb]
      · intro t _ _ ha; simp [ha]
    · rintro rfl; exact Submodule.zero_mem _
  have hP_conv : P = convexHull ℝ (V : Set (Fin n → ℝ)) := by
    rw [hP_eq, hcone_bot]; simp
  change Bornology.IsBounded P
  rw [hP_conv]
  exact (V.finite_toSet.isCompact_convexHull ℝ).isBounded

/-- Every integer solution `z : Fin n → ℤ` of a bounded integer linear feasible set
`{z | A *ᵥ z ≤ b}` with entrywise bound `B` satisfies `|z j| ≤ n! * B ^ n`. -/
theorem abs_le_of_mem_bounded_halfspacePolyhedron_inter_intPoints {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) {B : ℕ}
    (hA : ∀ i j, |A i j| ≤ (B : ℤ)) (hb : ∀ i, |b i| ≤ (B : ℤ))
    (hbdd : Bornology.IsBounded
      ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) ∩
        intPoints (Fin n)))
    {z : Fin n → ℤ} (hz : A *ᵥ z ≤ b) (j : Fin n) :
    |z j| ≤ ((Nat.factorial n * B ^ n : ℕ) : ℤ) := by
  let P := (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))
  let x : Fin n → ℝ := fun k ↦ (z k : ℝ)
  have hxP : x ∈ P := by
    rw [Matrix.mem_halfspacePolyhedron_iff]
    intro i
    have hi : (A *ᵥ z) i ≤ b i := hz i
    have hiR : ((A *ᵥ z) i : ℝ) ≤ (b i : ℝ) := Int.cast_le.mpr hi
    simpa [x, Matrix.mulVec, dotProduct] using hiR
  have hx_mem : x ∈ P ∩ intPoints (Fin n) := ⟨hxP, intCast_mem_intPoints z⟩
  have hP_bdd := isBounded_halfspacePolyhedron_of_isBounded_inter_intPoints A b ⟨x, hx_mem⟩ hbdd
  have hP_rat : TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin n)) P :=
    isRationalPolyhedron_int_halfspacePolyhedron A b
  obtain ⟨_, hconv⟩ := convexHull_extremePoints_of_isRationalPolyhedron_of_isBounded hP_rat hP_bdd
    ⟨x, hxP⟩
  have hx_conv : x ∈ convexHull ℝ (Set.extremePoints ℝ P) := by rw [hconv]; exact hxP
  have hx_bound : |x j| ≤ ((Nat.factorial n * B ^ n : ℕ) : ℝ) :=
    abs_coord_le_of_mem_convexHull
      (fun v hv k ↦ mem_extremePoints_halfspacePolyhedron_abs_le A b hA hb hv k) hx_conv j
  dsimp only [x] at hx_bound
  exact_mod_cast hx_bound

end BoundedILP

/-! ### 3. Signed-Orthant Minkowski Decomposition and Universal ILP Small-Solution Theorem -/

section SmallSolution

private lemma exists_step_tighter_face {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ) (r : Fin k → ℝ)
    (d : ℕ) (x : Fin n → ℝ) (hx : x ∈ M.halfspacePolyhedron r)
    (hd : (Finset.univ.filter fun i : Fin k ↦ (M *ᵥ x) i < r i).card ≤ d + 1)
    (u : Fin n → ℝ)
    (hu_act : ∀ i : Fin k, (M *ᵥ x) i = r i → (M *ᵥ u) i = 0)
    (hu_pos : ∃ i : Fin k, 0 < (M *ᵥ u) i) :
    ∃ t : ℝ, 0 < t ∧ (x + t • u) ∈ M.halfspacePolyhedron r ∧
      (Finset.univ.filter fun i : Fin k ↦ (M *ᵥ (x + t • u)) i < r i).card ≤ d := by
  let Ipos : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ 0 < (M *ᵥ u) i
  have hIpos_ne : Ipos.Nonempty := by
    rcases hu_pos with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let ratio (i : Fin k) : ℝ := (r i - (M *ᵥ x) i) / (M *ᵥ u) i
  obtain ⟨i₁, hi₁_mem, hi₁_min⟩ := Ipos.exists_min_image ratio hIpos_ne
  have hi₁_pos : 0 < (M *ᵥ u) i₁ := (Finset.mem_filter.mp hi₁_mem).2
  have hi₁_lt : (M *ᵥ x) i₁ < r i₁ := by
    rcases (hx i₁).eq_or_lt with heq | hlt
    · have hz := hu_act i₁ heq
      linarith
    · exact hlt
  let t : ℝ := ratio i₁
  have ht_pos : 0 < t := div_pos (sub_pos.mpr hi₁_lt) hi₁_pos
  let x' : Fin n → ℝ := x + t • u
  have hx'_mem : x' ∈ M.halfspacePolyhedron r := fun i ↦ by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases le_or_gt ((M *ᵥ u) i) 0 with hui | hui
    · have hle : t * (M *ᵥ u) i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hui
      linarith [hx i]
    · have hi_mem : i ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui⟩
      have hmin : t ≤ ratio i := hi₁_min i hi_mem
      have hmul : t * (M *ᵥ u) i ≤ r i - (M *ᵥ x) i := (le_div_iff₀ hui).mp hmin
      linarith
  have hx'_eq : (M *ᵥ x') i₁ = r i₁ := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hmul : t * (M *ᵥ u) i₁ = r i₁ - (M *ᵥ x) i₁ := div_mul_cancel₀ _ hi₁_pos.ne'
    linarith
  have hx'_card : (Finset.univ.filter fun i : Fin k ↦ (M *ᵥ x') i < r i).card ≤ d := by
    have hsub : (Finset.univ.filter fun i : Fin k ↦ (M *ᵥ x') i < r i) ⊆
        (Finset.univ.filter fun i : Fin k ↦ (M *ᵥ x) i < r i).erase i₁ := by
      intro i hi
      have hi_lt : (M *ᵥ x') i < r i := (Finset.mem_filter.mp hi).2
      have hne : i ≠ i₁ := by
        rintro rfl
        linarith [hx'_eq]
      refine Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
      by_contra hge
      have heq : (M *ᵥ x) i = r i := le_antisymm (hx i) (not_lt.mp hge)
      have hui : (M *ᵥ u) i = 0 := hu_act i heq
      have hx'i : (M *ᵥ x') i = r i := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          heq, hui, mul_zero, add_zero]
      linarith
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁_lt⟩)] at hle
    omega
  exact ⟨t, ht_pos, hx'_mem, hx'_card⟩

private lemma exists_convexHull_extremePoints_add_recessionCone_aux {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ) (r : Fin k → ℝ)
    (hpointed : ∀ w : Fin n → ℝ, M *ᵥ w ≤ 0 → M *ᵥ (-w) ≤ 0 → w = 0)
    (d : ℕ) (x : Fin n → ℝ) (hx : x ∈ M.halfspacePolyhedron r)
    (hd : (Finset.univ.filter fun i : Fin k ↦ (M *ᵥ x) i < r i).card ≤ d) :
    x ∈ convexHull ℝ (Set.extremePoints ℝ (M.halfspacePolyhedron r)) +
      (Set.recessionCone ℝ (M.halfspacePolyhedron r) : Set (Fin n → ℝ)) := by
  induction d generalizing x with
  | zero =>
    have hnone : ∀ i : Fin k, (M *ᵥ x) i = r i := fun i ↦ by
      have hle : (M *ᵥ x) i ≤ r i := hx i
      have hnotlt : ¬ (M *ᵥ x) i < r i := by
        intro hlt
        have hpos : 0 < (Finset.univ.filter fun j : Fin k ↦ (M *ᵥ x) j < r j).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩⟩
        omega
      exact le_antisymm hle (not_lt.mp hnotlt)
    have hx_ext : x ∈ Set.extremePoints ℝ (M.halfspacePolyhedron r) :=
      (M.mem_extremePoints_halfspacePolyhedron_iff).mpr ⟨hx, fun w hw ↦
        hpointed w (fun i ↦ le_of_eq (hw i (hnone i))) (fun i ↦ by
          change (M *ᵥ (-w)) i ≤ 0
          rw [Matrix.mulVec_neg, Pi.neg_apply, hw i (hnone i), neg_zero])⟩
    exact ⟨x, subset_convexHull ℝ _ hx_ext, 0, Submodule.zero_mem _, add_zero x⟩
  | succ d ih =>
    by_cases hx_ext : x ∈ Set.extremePoints ℝ (M.halfspacePolyhedron r)
    · exact ⟨x, subset_convexHull ℝ _ hx_ext, 0, Submodule.zero_mem _, add_zero x⟩
    · have hnot := (M.mem_extremePoints_halfspacePolyhedron_iff).not.mp hx_ext
      push Not at hnot
      obtain ⟨w₀, hw₀_act, hw₀_ne⟩ := hnot hx
      have hrec_eq : (Set.recessionCone ℝ (M.halfspacePolyhedron r) : Set (Fin n → ℝ)) =
          M.halfspacePolyhedron 0 := M.recessionCone_halfspacePolyhedron ⟨x, hx⟩
      have hex_pos : ∃ w : Fin n → ℝ,
          (∀ i : Fin k, (M *ᵥ x) i = r i → (M *ᵥ w) i = 0) ∧
          (∃ i : Fin k, 0 < (M *ᵥ w) i) := by
        by_cases h1 : ∃ i : Fin k, 0 < (M *ᵥ w₀) i
        · exact ⟨w₀, hw₀_act, h1⟩
        · push Not at h1
          have h2 : ∃ i : Fin k, 0 < (M *ᵥ (-w₀)) i := by
            by_contra h2
            push Not at h2
            exact hw₀_ne (hpointed w₀ h1 h2)
          refine ⟨-w₀, fun i hi ↦ ?_, h2⟩
          rw [Matrix.mulVec_neg, Pi.neg_apply, hw₀_act i hi, neg_zero]
      obtain ⟨w, hw_act, hw_pos⟩ := hex_pos
      obtain ⟨t₁, ht₁_pos, hx₁_mem, hx₁_card⟩ :=
        exists_step_tighter_face M r d x hx hd w hw_act hw_pos
      obtain ⟨v₁, hv₁, r₁, hr₁, hx₁_dec⟩ := ih (x + t₁ • w) hx₁_mem hx₁_card
      by_cases hneg_pos : ∃ i : Fin k, 0 < (M *ᵥ (-w)) i
      · have hneg_act : ∀ i : Fin k, (M *ᵥ x) i = r i → (M *ᵥ (-w)) i = 0 := fun i hi ↦ by
          rw [Matrix.mulVec_neg, Pi.neg_apply, hw_act i hi, neg_zero]
        obtain ⟨t₂, ht₂_pos, hx₂_mem, hx₂_card⟩ :=
          exists_step_tighter_face M r d x hx hd (-w) hneg_act hneg_pos
        obtain ⟨v₂, hv₂, r₂, hr₂, hx₂_dec⟩ := ih (x + t₂ • (-w)) hx₂_mem hx₂_card
        let α : ℝ := t₂ / (t₁ + t₂)
        let β : ℝ := t₁ / (t₁ + t₂)
        have hsum_pos : 0 < t₁ + t₂ := add_pos ht₁_pos ht₂_pos
        have hα : 0 ≤ α := (div_pos ht₂_pos hsum_pos).le
        have hβ : 0 ≤ β := (div_pos ht₁_pos hsum_pos).le
        have hαβ : α + β = 1 := by
          dsimp only [α, β]
          rw [← add_div, add_comm t₂ t₁, div_self hsum_pos.ne']
        have hx_comb : x = α • (x + t₁ • w) + β • (x + t₂ • (-w)) := by
          dsimp only [α, β]
          ext j
          simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
          field_simp [hsum_pos.ne']
          ring
        refine ⟨α • v₁ + β • v₂,
          (convex_convexHull ℝ (Set.extremePoints ℝ (M.halfspacePolyhedron r)))
            hv₁ hv₂ hα hβ hαβ,
          α • r₁ + β • r₂,
          (Set.recessionCone ℝ (M.halfspacePolyhedron r)).add_mem
            (PointedCone.smul_mem _ hα hr₁) (PointedCone.smul_mem _ hβ hr₂), ?_⟩
        dsimp only at hx₁_dec hx₂_dec ⊢
        rw [hx_comb, ← hx₁_dec, ← hx₂_dec]
        module
      · push Not at hneg_pos
        have hneg_rec : -w ∈ (Set.recessionCone ℝ (M.halfspacePolyhedron r) : Set (Fin n → ℝ)) := by
          rw [hrec_eq]
          exact hneg_pos
        have ht_neg_rec : t₁ • (-w) ∈
            (Set.recessionCone ℝ (M.halfspacePolyhedron r) : Set (Fin n → ℝ)) :=
          PointedCone.smul_mem _ ht₁_pos.le hneg_rec
        refine ⟨v₁, hv₁, r₁ + t₁ • (-w),
          (Set.recessionCone ℝ (M.halfspacePolyhedron r)).add_mem hr₁ ht_neg_rec, ?_⟩
        have hx_eq : x = (x + t₁ • w) + t₁ • (-w) := by
          rw [smul_neg, add_neg_cancel_right]
        dsimp only at hx₁_dec ⊢
        rw [hx_eq, ← hx₁_dec, add_assoc]

/-- Decomposition of a line-free finite half-space polyhedron into the sum of the convex hull of
its extreme points and its recession cone. -/
theorem exists_convexHull_extremePoints_add_recessionCone {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ) (r : Fin k → ℝ)
    (hpointed : ∀ w : Fin n → ℝ, M *ᵥ w ≤ 0 → M *ᵥ (-w) ≤ 0 → w = 0)
    {x : Fin n → ℝ} (hx : x ∈ M.halfspacePolyhedron r) :
    x ∈ convexHull ℝ (Set.extremePoints ℝ (M.halfspacePolyhedron r)) +
      (Set.recessionCone ℝ (M.halfspacePolyhedron r) : Set (Fin n → ℝ)) :=
  exists_convexHull_extremePoints_add_recessionCone_aux M r hpointed k x hx
    ((Finset.card_filter_le _ _).trans (by simp))

private lemma exists_ray_basis_decomp {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (σ : Fin n → ℤ)
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    {B : ℕ} (hB : 1 ≤ B) (hA : ∀ i j, |A i j| ≤ (B : ℤ))
    {d : Fin n → ℝ}
    (hdA : (A.map (Int.cast : ℤ → ℝ)) *ᵥ d ≤ 0)
    (hdσ : ∀ j : Fin n, (σ j : ℝ) * d j ≤ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → Fin n → ℤ) (μ : ι → ℝ),
      (∀ t, 0 ≤ μ t) ∧
      (∀ t, A *ᵥ r t ≤ 0) ∧
      (∀ t, ∀ j, (σ j : ℤ) * r t j ≤ 0) ∧
      (∀ t, ∀ j, |r t j| ≤ ((Nat.factorial n * B ^ n : ℕ) : ℤ)) ∧
      Fintype.card ι ≤ n + 1 ∧
      d = ∑ t : ι, μ t • (fun j ↦ (r t j : ℝ)) := by
  classical
  by_cases hd0 : d = 0
  · refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun t ↦ t.elim, fun t ↦ t.elim,
      fun t ↦ t.elim, fun t ↦ t.elim, by simp, ?_⟩
    simp [hd0]
  -- Step 1: Form the normalized bounded polytope slice `K` of the signed recession cone.
  let AR : Matrix (Fin m) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  let Mslice : Matrix (Fin (m + n + 2)) (Fin n) ℤ := Matrix.of fun row j ↦
    if h1 : row.1 < m then A ⟨row.1, h1⟩ j
    else if h2 : row.1 < m + n then
      if j.1 = row.1 - m then σ j else 0
    else if row.1 = m + n then -σ j else σ j
  let bslice : Fin (m + n + 2) → ℤ := fun row ↦
    if row.1 < m + n then 0 else if row.1 = m + n then 1 else -1
  let K : Set (Fin n → ℝ) :=
    (Mslice.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun row ↦ (bslice row : ℝ))
  have hMslice_le (row : Fin (m + n + 2)) (j : Fin n) : |Mslice row j| ≤ (B : ℤ) := by
    simp only [Mslice, Matrix.of_apply]
    split_ifs with h1 h2 h3 h4
    · exact hA _ _
    · rcases hσ j with h | h <;> rw [h] <;> norm_num <;> omega
    · norm_num
    · rcases hσ j with h | h <;> rw [h] <;> norm_num <;> omega
    · rcases hσ j with h | h <;> rw [h] <;> norm_num <;> omega
  have hmem_K_iff (u : Fin n → ℝ) : u ∈ K ↔
      (AR *ᵥ u ≤ 0) ∧ (∀ j : Fin n, (σ j : ℝ) * u j ≤ 0) ∧ (∑ j : Fin n, -(σ j : ℝ) * u j) = 1 := by
    rw [Matrix.mem_halfspacePolyhedron_iff]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun j ↦ ?_, ?_⟩
      · have hi := h ⟨i.1, by omega⟩
        simpa [Mslice, bslice, AR, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
          i.2, show i.1 < m + n by omega] using hi
      · have hj := h ⟨m + j.1, by omega⟩
        simp only [Mslice, bslice, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
          show ¬ (m + j.1 < m) by omega, ↓reduceDIte, show m + j.1 < m + n by omega,
          show m + j.1 - m = j.1 by omega, Int.cast_ite, Int.cast_zero, Int.cast_zero] at hj
        rw [sum_fin_ite_val_eq_mul (fun c ↦ (σ c : ℝ)) u j] at hj
        exact hj
      · have hle1 := h ⟨m + n, by omega⟩
        have hle2 := h ⟨m + n + 1, by omega⟩
        simp only [Mslice, bslice, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
          show ¬ (m + n < m) by omega, show ¬ (m + n < m + n) by omega, ↓reduceDIte,
          ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul,
          show ¬ (m + n + 1 < m) by omega, show ¬ (m + n + 1 < m + n) by omega,
          show m + n + 1 ≠ m + n by omega] at hle1 hle2
        have hneg : (∑ j : Fin n, (σ j : ℝ) * u j) = -∑ j : Fin n, -(σ j : ℝ) * u j := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [Finset.sum_neg_distrib] at hle1
        linarith
    · rintro ⟨huA, huσ, husum⟩ row
      dsimp only [Mslice, bslice, Matrix.mulVec, dotProduct]
      simp only [Matrix.map_apply, Matrix.of_apply]
      by_cases h1 : row.1 < m
      · have h12 : row.1 < m + n := by omega
        simpa [AR, Matrix.mulVec, dotProduct, h1, h12] using huA ⟨row.1, h1⟩
      · by_cases h2 : row.1 < m + n
        · simp only [h1, ↓reduceDIte, h2, ↓reduceIte, Int.cast_ite, Int.cast_zero]
          rw [sum_fin_ite_val_eq_mul (fun c ↦ (σ c : ℝ)) u ⟨row.1 - m, by omega⟩]
          exact huσ ⟨row.1 - m, by omega⟩
        · by_cases h3 : row.1 = m + n
          · have hm1 : ¬ m + n < m := by omega
            have hm2 : ¬ m + n < m + n := by omega
            simp only [h3, hm1, hm2, ↓reduceDIte, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul]
            have hneg : (∑ x : Fin n, -((σ x : ℝ) * u x)) = 1 := by
              simpa only [neg_mul] using husum
            exact hneg.le
          · have hrow_eq : row.1 = m + n + 1 := by omega
            have hm1 : ¬ m + n + 1 < m := by omega
            have hm2 : ¬ m + n + 1 < m + n := by omega
            have hm3 : m + n + 1 ≠ m + n := by omega
            simp only [hrow_eq, hm1, hm2, hm3, ↓reduceDIte, ↓reduceIte, Int.cast_neg, Int.cast_one]
            have hpos : (∑ j : Fin n, (σ j : ℝ) * u j) = -∑ j : Fin n, -(σ j : ℝ) * u j := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
            linarith
  -- Step 2: Show `K` is bounded, normalize `d` into `K`, and apply Carathéodory on `ext(K)`.
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)]
    refine ⟨1, fun u hu ↦ ?_⟩
    obtain ⟨_, huσ, husum⟩ := (hmem_K_iff u).mp hu
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have hnonneg : ∀ k : Fin n, 0 ≤ -(σ k : ℝ) * u k := fun k ↦ by linarith [huσ k]
    have hle_sum : -(σ j : ℝ) * u j ≤ 1 := by
      rw [← husum]
      exact Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ j)
    have habs_uj : |u j| = -(σ j : ℝ) * u j := by
      rcases hσ j with hj | hj
      · have hσu := huσ j
        rw [hj] at hσu ⊢
        have hle0 : u j ≤ 0 := by norm_num at hσu; exact hσu
        rw [abs_of_nonpos hle0]; simp
      · have hσu := huσ j
        rw [hj] at hσu ⊢
        have hge0 : 0 ≤ u j := by norm_num at hσu; exact hσu
        rw [abs_of_nonneg hge0]; simp
    simpa [Real.norm_eq_abs, habs_uj] using hle_sum
  let S : ℝ := ∑ j : Fin n, -(σ j : ℝ) * d j
  have hS_pos : 0 < S := by
    have hterm_nn (j : Fin n) : 0 ≤ -(σ j : ℝ) * d j := by linarith [hdσ j]
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, d j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hd0 (funext hall)
    have hterm_pos : 0 < -(σ j₀ : ℝ) * d j₀ := by
      rcases hσ j₀ with h | h <;> have hdσj := hdσ j₀ <;> rw [h] at hdσj ⊢
      · have hle : d j₀ ≤ 0 := by norm_num at hdσj; exact hdσj
        have hlt : d j₀ < 0 := lt_of_le_of_ne hle hj₀
        norm_num; exact hlt
      · have hge : 0 ≤ d j₀ := by norm_num at hdσj; exact hdσj
        have hgt : 0 < d j₀ := lt_of_le_of_ne hge (Ne.symm hj₀)
        norm_num; exact hgt
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun k _ ↦ hterm_nn k) (Finset.mem_univ j₀))
  let d_hat : Fin n → ℝ := S⁻¹ • d
  have hd_hat_mem : d_hat ∈ K := (hmem_K_iff d_hat).mpr ⟨fun i ↦ by
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hS_pos.le) (hdA i),
    fun j ↦ by
      dsimp only [d_hat, Pi.smul_apply, smul_eq_mul]
      have hmul : (σ j : ℝ) * (S⁻¹ * d j) = S⁻¹ * ((σ j : ℝ) * d j) := by ring
      rw [hmul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hS_pos.le) (hdσ j),
    by
      dsimp only [d_hat, Pi.smul_apply, smul_eq_mul]
      have hsum : (∑ j : Fin n, -(σ j : ℝ) * (S⁻¹ * d j)) = S⁻¹ * S := by
        dsimp only [S]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum, inv_mul_cancel₀ hS_pos.ne']⟩
  have hK_rat : TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin n)) K :=
    isRationalPolyhedron_int_halfspacePolyhedron Mslice bslice
  obtain ⟨_, hK_conv⟩ := convexHull_extremePoints_of_isRationalPolyhedron_of_isBounded hK_rat hK_bdd
    ⟨d_hat, hd_hat_mem⟩
  have hd_hat_conv : d_hat ∈ convexHull ℝ (Set.extremePoints ℝ K) := by
    rw [hK_conv]; exact hd_hat_mem
  obtain ⟨ι, hFin, z, w, hz_ext, hz_indep, hw_pos, _, hzw⟩ :=
    eq_pos_convex_span_of_mem_convexHull hd_hat_conv
  have hcard_le : Fintype.card ι ≤ n + 1 := by
    have hfin := AffineIndependent.card_le_finrank_succ hz_indep
    have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ (Fin n → ℝ) :=
      Submodule.finrank_le _
    rw [Module.finrank_fin_fun] at hle
    omega
  -- Step 3: Scale each extreme point `z t` by `|det(M_t)|` via Cramer's rule to integer rays.
  have hz_cramer (t : ι) : ∃ (rows : Fin n → Fin (m + n + 2)),
      let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun r c ↦ Mslice (rows r) c
      let bsub : Fin n → ℤ := fun r ↦ bslice (rows r)
      M.det ≠ 0 ∧ ∀ j : Fin n, (M.det : ℝ) * z t j = (M.cramer bsub j : ℝ) := by
    obtain ⟨rows, hM, hsp⟩ := exists_cramer_of_mem_extremePoints_halfspacePolyhedron
      Mslice bslice (hz_ext (Set.mem_range_self t))
    exact ⟨rows, hM, fun j ↦ (hsp j).2 j⟩
  choose rowsI hdet_ne hcr_eq using hz_cramer
  let q_nat (t : ι) : ℕ := Int.natAbs (Matrix.of fun r c ↦ Mslice (rowsI t r) c).det
  have hq_pos (t : ι) : 0 < q_nat t := Int.natAbs_pos.mpr (hdet_ne t)
  let sgn_z (t : ι) : ℤ :=
    if 0 ≤ (Matrix.of fun r c ↦ Mslice (rowsI t r) c).det then 1 else -1
  have hdet_eq (t : ι) :
      (Matrix.of fun r c ↦ Mslice (rowsI t r) c).det = sgn_z t * (q_nat t : ℤ) := by
    dsimp only [sgn_z, q_nat]
    split_ifs with h
    · rw [one_mul, Int.natAbs_of_nonneg h]
    · rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos (le_of_not_ge h), neg_neg]
  let r_int (t : ι) (j : Fin n) : ℤ :=
    sgn_z t * (Matrix.of fun r c ↦ Mslice (rowsI t r) c).cramer (fun r ↦ bslice (rowsI t r)) j
  have hr_cast (t : ι) (j : Fin n) : (r_int t j : ℝ) = (q_nat t : ℝ) * z t j := by
    have hcr := hcr_eq t j
    have hdetR : ((Matrix.of fun r c ↦ Mslice (rowsI t r) c).det : ℝ) =
        (sgn_z t : ℝ) * (q_nat t : ℝ) := by exact_mod_cast hdet_eq t
    have hsgn2 : (sgn_z t : ℝ) * (sgn_z t : ℝ) = 1 := by
      dsimp only [sgn_z]; split_ifs <;> norm_num
    have hcr' : (sgn_z t : ℝ) * ((q_nat t : ℝ) * z t j) =
        ((Matrix.of fun r c ↦ Mslice (rowsI t r) c).cramer (fun r ↦ bslice (rowsI t r)) j : ℝ) := by
      simpa [hdetR, mul_assoc] using hcr
    calc (r_int t j : ℝ)
        = (sgn_z t : ℝ) * ((Matrix.of fun r c ↦ Mslice (rowsI t r) c).cramer
            (fun r ↦ bslice (rowsI t r)) j : ℝ) := by simp [r_int]
      _ = ((sgn_z t : ℝ) * (sgn_z t : ℝ)) * ((q_nat t : ℝ) * z t j) := by rw [← hcr']; ring
      _ = (q_nat t : ℝ) * z t j := by rw [hsgn2, one_mul]
  have hz_mem (t : ι) : z t ∈ K := extremePoints_subset (hz_ext (Set.mem_range_self t))
  have hr_abs (t : ι) (j : Fin n) :
      |r_int t j| ≤ ((Nat.factorial n * B ^ n : ℕ) : ℤ) := by
    obtain ⟨_, hzσ, hzsum⟩ := (hmem_K_iff (z t)).mp (hz_mem t)
    have hnonneg : ∀ k : Fin n, 0 ≤ -(σ k : ℝ) * z t k := fun k ↦ by linarith [hzσ k]
    have hle1 : |z t j| ≤ 1 := by
      have hle_sum : -(σ j : ℝ) * z t j ≤ 1 :=
        hzsum ▸ Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ j)
      rcases hσ j with hj | hj <;> have hzσj := hzσ j <;> rw [hj] at hle_sum hzσj
      · have h0 : z t j ≤ 0 := by norm_num at hzσj; exact hzσj
        rw [abs_of_nonpos h0]; norm_num at hle_sum; exact hle_sum
      · have h0 : 0 ≤ z t j := by norm_num at hzσj; exact hzσj
        rw [abs_of_nonneg h0]; norm_num at hle_sum; exact hle_sum
    have hq_bound : (q_nat t : ℤ) ≤ ((Nat.factorial n * B ^ n : ℕ) : ℤ) := by
      dsimp only [q_nat]
      rw [← Int.abs_eq_natAbs]
      exact (Matrix.det_le (abv := AbsoluteValue.abs)
        fun r c ↦ hMslice_le (rowsI t r) c).trans_eq (by
          simp only [Fintype.card_fin, nsmul_eq_mul]
          push_cast
          rfl)
    have hreal : |(r_int t j : ℝ)| ≤ ((Nat.factorial n * B ^ n : ℕ) : ℝ) := by
      rw [hr_cast, abs_mul, abs_of_nonneg (Nat.cast_nonneg (q_nat t))]
      calc (q_nat t : ℝ) * |z t j| ≤ (q_nat t : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg _)
        _ = (q_nat t : ℝ) := mul_one _
        _ ≤ ((Nat.factorial n * B ^ n : ℕ) : ℝ) := by exact_mod_cast hq_bound
    exact_mod_cast hreal
  refine ⟨ι, hFin, r_int, fun t ↦ S * w t / (q_nat t : ℝ), fun t ↦ ?_, fun t i ↦ ?_,
    fun t j ↦ ?_, hr_abs, hcard_le, ?_⟩
  · exact div_nonneg (mul_nonneg hS_pos.le (hw_pos t).le) (Nat.cast_nonneg _)
  · obtain ⟨hzA, _, _⟩ := (hmem_K_iff (z t)).mp (hz_mem t)
    have hiR : ((A *ᵥ r_int t) i : ℝ) ≤ 0 := by
      have hcast : ((A *ᵥ r_int t) i : ℝ) = (q_nat t : ℝ) * (AR *ᵥ z t) i := by
        simp only [Matrix.mulVec, dotProduct, AR, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
          hr_cast, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hcast]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hzA i)
    exact_mod_cast hiR
  · obtain ⟨_, hzσ, _⟩ := (hmem_K_iff (z t)).mp (hz_mem t)
    have hcast : ((σ j : ℤ) * r_int t j : ℝ) = (q_nat t : ℝ) * ((σ j : ℝ) * z t j) := by
      rw [hr_cast]; ring
    have hjR : ((σ j : ℤ) * r_int t j : ℝ) ≤ 0 := by
      rw [hcast]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hzσ j)
    exact_mod_cast hjR
  · have hd_eq : d = S • d_hat := by
      dsimp only [d_hat]
      rw [smul_smul, mul_inv_cancel₀ hS_pos.ne', one_smul]
    rw [hd_eq, ← hzw, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, hr_cast]
    have hq_ne : (q_nat t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hq_pos t).ne'
    field_simp [hq_ne]

/-- **Universal and Objective-Preserving ILP Small-Solution Theorem**:
Let `A : Matrix (Fin m) (Fin n) ℤ`, `b : Fin m → ℤ`, `c : Fin n → ℤ`, and `B : ℕ` satisfy `1 ≤ B`,
`|A i j| ≤ B`, and `|b i| ≤ B`. If `x₀ : Fin n → ℤ` is feasible (`A *ᵥ x₀ ≤ b`) and `c ⬝ᵥ r ≥ 0`
for every integer recession direction `r` (`A *ᵥ r ≤ 0`), then there exists an integer solution
`xBar : Fin n → ℤ` satisfying `A *ᵥ xBar ≤ b`, `c ⬝ᵥ xBar ≤ c ⬝ᵥ x₀`, and entrywise bound
`|xBar j| ≤ (n + 2) * n! * B ^ n`. -/
theorem exists_int_sol_dotProduct_le_and_abs_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (c : Fin n → ℤ)
    {B : ℕ} (hB : 1 ≤ B) (hA : ∀ i j, |A i j| ≤ (B : ℤ)) (hb : ∀ i, |b i| ≤ (B : ℤ))
    {x₀ : Fin n → ℤ} (hx₀ : A *ᵥ x₀ ≤ b)
    (hrec : ∀ r : Fin n → ℤ, A *ᵥ r ≤ 0 → 0 ≤ c ⬝ᵥ r) :
    ∃ xBar : Fin n → ℤ, A *ᵥ xBar ≤ b ∧ c ⬝ᵥ xBar ≤ c ⬝ᵥ x₀ ∧
      ∀ j : Fin n, |xBar j| ≤ (((n + 2) * Nat.factorial n * B ^ n : ℕ) : ℤ) := by
  classical
  -- Step 1: Restrict `P(A, b)` to the closed orthant containing `x₀`.
  let σ : Fin n → ℤ := fun j ↦ if 0 ≤ x₀ j then -1 else 1
  have hσ : ∀ j, σ j = 1 ∨ σ j = -1 := fun j ↦ by
    dsimp only [σ]; split_ifs <;> [right; left] <;> rfl
  let A_orth : Matrix (Fin (m + n)) (Fin n) ℤ := Matrix.of fun row j ↦
    if h1 : row.1 < m then A ⟨row.1, h1⟩ j
    else if j.1 = row.1 - m then σ j else 0
  let b_orth : Fin (m + n) → ℤ := fun row ↦
    if h1 : row.1 < m then b ⟨row.1, h1⟩ else 0
  have hA_orth : ∀ row j, |A_orth row j| ≤ (B : ℤ) := fun row j ↦ by
    simp only [A_orth, Matrix.of_apply]
    split_ifs with h1 h2
    · exact hA _ _
    · rcases hσ j with h | h <;> rw [h] <;> norm_num <;> omega
    · norm_num
  have hb_orth : ∀ row, |b_orth row| ≤ (B : ℤ) := fun row ↦ by
    dsimp only [b_orth]
    split_ifs
    · exact hb _
    · norm_num
  let A_orthR : Matrix (Fin (m + n)) (Fin n) ℝ := A_orth.map (Int.cast : ℤ → ℝ)
  let b_orthR : Fin (m + n) → ℝ := fun row ↦ (b_orth row : ℝ)
  let Pσ := A_orthR.halfspacePolyhedron b_orthR
  let x₀R : Fin n → ℝ := fun j ↦ (x₀ j : ℝ)
  have hx₀_mem : x₀R ∈ Pσ := fun row ↦ by
    dsimp only [A_orthR, b_orthR, A_orth, b_orth, x₀R, Matrix.mulVec, dotProduct]
    simp only [Matrix.map_apply, Matrix.of_apply]
    split_ifs with h1
    · have hi : (A *ᵥ x₀) ⟨row.1, h1⟩ ≤ b ⟨row.1, h1⟩ := hx₀ ⟨row.1, h1⟩
      exact_mod_cast hi
    · simp only [Int.cast_ite, Int.cast_zero]
      rw [sum_fin_ite_val_eq_mul (fun j ↦ (σ j : ℝ)) (fun j ↦ (x₀ j : ℝ))
        ⟨row.1 - m, by omega⟩]
      dsimp only [σ]
      have hx_le : (if 0 ≤ x₀ ⟨row.1 - m, by omega⟩ then (-1 : ℤ) else 1) *
          x₀ ⟨row.1 - m, by omega⟩ ≤ 0 := by
        split_ifs with hnn <;> [linarith; linarith]
      exact_mod_cast hx_le
  have hpointed : ∀ w : Fin n → ℝ, A_orthR *ᵥ w ≤ 0 → A_orthR *ᵥ (-w) ≤ 0 → w = 0 := by
    intro w hw1 hw2
    ext j
    have hrow (u : Fin n → ℝ) (hu : A_orthR *ᵥ u ≤ 0) : (σ j : ℝ) * u j ≤ 0 := by
      have hj := hu ⟨m + j.1, by omega⟩
      simp only [A_orthR, A_orth, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
        show ¬ (m + j.1 < m) by omega, ↓reduceDIte, show m + j.1 - m = j.1 by omega,
        Int.cast_ite, Int.cast_zero] at hj
      rwa [sum_fin_ite_val_eq_mul (fun c ↦ (σ c : ℝ)) u j] at hj
    have h1 := hrow w hw1
    have h2 := hrow (-w) hw2
    simp only [Pi.neg_apply, mul_neg] at h2
    have hprod : (σ j : ℝ) * w j = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hσ0 | hw0
    · rcases hσ j with h | h <;> rw [h] at hσ0 <;> norm_num at hσ0
    · exact hw0
  -- Step 2: Decompose `x₀ = v + d` via line-free Minkowski decomposition and Carathéodory rays.
  obtain ⟨v, hv_conv, d, hd_rec, hx₀_eq⟩ :=
    exists_convexHull_extremePoints_add_recessionCone A_orthR b_orthR hpointed hx₀_mem
  have hv_mem : v ∈ Pσ :=
    convexHull_min (fun _ h ↦ extremePoints_subset h)
      (A_orthR.convex_halfspacePolyhedron b_orthR) hv_conv
  have hv_abs (j : Fin n) : |v j| ≤ ((Nat.factorial n * B ^ n : ℕ) : ℝ) :=
    abs_coord_le_of_mem_convexHull (fun e he k ↦
      mem_extremePoints_halfspacePolyhedron_abs_le A_orth b_orth hA_orth hb_orth he k) hv_conv j
  have hd_le0 : A_orthR *ᵥ d ≤ 0 := by
    change d ∈ (Set.recessionCone ℝ (A_orthR.halfspacePolyhedron b_orthR) :
      Set (Fin n → ℝ)) at hd_rec
    rw [A_orthR.recessionCone_halfspacePolyhedron ⟨x₀R, hx₀_mem⟩] at hd_rec
    exact hd_rec
  have hdA : (A.map (Int.cast : ℤ → ℝ)) *ᵥ d ≤ 0 := fun i ↦ by
    have hi := hd_le0 ⟨i.1, by omega⟩
    simp only [A_orthR, A_orth, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
      i.2, ↓reduceDIte] at hi
    exact hi
  have hdσ : ∀ j : Fin n, (σ j : ℝ) * d j ≤ 0 := fun j ↦ by
    have hj := hd_le0 ⟨m + j.1, by omega⟩
    simp only [A_orthR, A_orth, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
      show ¬ (m + j.1 < m) by omega, ↓reduceDIte, show m + j.1 - m = j.1 by omega,
      Int.cast_ite, Int.cast_zero] at hj
    rwa [sum_fin_ite_val_eq_mul (fun c ↦ (σ c : ℝ)) d j] at hj
  obtain ⟨ι, hFin, r, μ, hμ_nn, hrA, _, hr_abs, hcard_le, hd_sum⟩ :=
    exists_ray_basis_decomp A σ hσ hB hA hdA hdσ
  -- Step 3: Subtract integer parts of the ray coefficients to obtain a small solution `xBar`.
  let xBar : Fin n → ℤ := x₀ - ∑ t : ι, ⌊μ t⌋ • r t
  let xBarR : Fin n → ℝ := fun j ↦ (xBar j : ℝ)
  have hxBarR_eq : xBarR = v + ∑ t : ι, (Int.fract (μ t)) • (fun j ↦ (r t j : ℝ)) := by
    ext j
    have h1 : (xBar j : ℝ) = (x₀ j : ℝ) - ∑ t : ι, (⌊μ t⌋ : ℝ) * (r t j : ℝ) := by
      simp [xBar, Finset.sum_apply]
    have h2 : (x₀ j : ℝ) = v j + ∑ t : ι, μ t * (r t j : ℝ) := by
      have h3 := congrFun hx₀_eq j
      have h4 := congrFun hd_sum j
      dsimp only [x₀R, Pi.add_apply] at h3
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h4
      rw [← h4]; exact h3.symm
    dsimp only [xBarR]
    rw [h1, h2]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.fract]
    have hsub : (∑ t : ι, μ t * (r t j : ℝ)) - ∑ t : ι, (⌊μ t⌋ : ℝ) * (r t j : ℝ) =
        ∑ t : ι, (μ t - (⌊μ t⌋ : ℝ)) * (r t j : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    linarith [hsub]
  -- Step 4: Verify feasibility, objective preservation, and the `(n + 2) * n! * B ^ n` bound.
  have hxBar_feas : A *ᵥ xBar ≤ b := fun i ↦ by
    have hv_i : (A.map (Int.cast : ℤ → ℝ) *ᵥ v) i ≤ (b i : ℝ) := by
      have hi := hv_mem ⟨i.1, by omega⟩
      simp only [A_orthR, A_orth, b_orthR, b_orth, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Matrix.of_apply, i.2, ↓reduceDIte] at hi
      exact hi
    have hfract_nn (t : ι) : 0 ≤ Int.fract (μ t) := Int.fract_nonneg (μ t)
    have hr_i (t : ι) : ((A.map (Int.cast : ℤ → ℝ)) *ᵥ (fun j ↦ (r t j : ℝ))) i ≤ 0 := by
      have hi : (A *ᵥ r t) i ≤ 0 := hrA t i
      have hiR : ((A *ᵥ r t) i : ℝ) ≤ 0 := by exact_mod_cast hi
      simpa [Matrix.mulVec, dotProduct] using hiR
    have hxBarR_i : ((A *ᵥ xBar) i : ℝ) ≤ (b i : ℝ) := by
      have hcast : ((A *ᵥ xBar) i : ℝ) = ((A.map (Int.cast : ℤ → ℝ)) *ᵥ xBarR) i := by
        simp [xBarR, Matrix.mulVec, dotProduct]
      have hlin_sum : ((A.map (Int.cast : ℤ → ℝ)) *ᵥ
          ∑ t : ι, Int.fract (μ t) • fun j ↦ (r t j : ℝ)) i =
          ∑ t : ι, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ
            (Int.fract (μ t) • fun j ↦ (r t j : ℝ))) i := by
        rw [← Matrix.mulVecLin_apply, map_sum, Finset.sum_apply]
        rfl
      rw [hcast, hxBarR_eq, Matrix.mulVec_add, Pi.add_apply, hlin_sum]
      have hsum_le0 : (∑ t : ι, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ
          (Int.fract (μ t) • fun j ↦ (r t j : ℝ))) i) ≤ 0 := by
        refine Finset.sum_nonpos fun t _ ↦ ?_
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (hfract_nn t) (hr_i t)
      linarith
    exact_mod_cast hxBarR_i
  have hxBar_cost : c ⬝ᵥ xBar ≤ c ⬝ᵥ x₀ := by
    have hdiff : c ⬝ᵥ x₀ - c ⬝ᵥ xBar = ∑ t : ι, ⌊μ t⌋ * (c ⬝ᵥ r t) := by
      dsimp only [xBar]
      rw [dotProduct_sub, sub_sub_cancel, dotProduct_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul]
    have hsum_nn : 0 ≤ ∑ t : ι, ⌊μ t⌋ * (c ⬝ᵥ r t) :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (Int.floor_nonneg.mpr (hμ_nn t)) (hrec (r t) (hrA t))
    linarith
  have hxBar_abs (j : Fin n) : |xBar j| ≤ (((n + 2) * Nat.factorial n * B ^ n : ℕ) : ℤ) := by
    have hreal : |xBarR j| ≤ (((n + 2) * Nat.factorial n * B ^ n : ℕ) : ℝ) := by
      rw [hxBarR_eq, Pi.add_apply, Finset.sum_apply]
      calc |v j + ∑ t : ι, (Int.fract (μ t) • fun k ↦ (r t k : ℝ)) j|
          ≤ |v j| + |∑ t : ι, Int.fract (μ t) * (r t j : ℝ)| := abs_add_le _ _
        _ ≤ |v j| + ∑ t : ι, |Int.fract (μ t) * (r t j : ℝ)| :=
          add_le_add (le_refl |v j|) (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ((Nat.factorial n * B ^ n : ℕ) : ℝ) +
            ∑ _t : ι, (1 : ℝ) * ((Nat.factorial n * B ^ n : ℕ) : ℝ) := by
          refine add_le_add (hv_abs j) (Finset.sum_le_sum fun t _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (Int.fract_nonneg (μ t))]
          have hfr1 : Int.fract (μ t) ≤ 1 := (Int.fract_lt_one (μ t)).le
          have hrR : |(r t j : ℝ)| ≤ ((Nat.factorial n * B ^ n : ℕ) : ℝ) := by
            exact_mod_cast hr_abs t j
          exact mul_le_mul hfr1 hrR (abs_nonneg _) zero_le_one
        _ = (1 + (Fintype.card ι : ℝ)) * ((Nat.factorial n * B ^ n : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ ((n + 2 : ℕ) : ℝ) * ((Nat.factorial n * B ^ n : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have hc : (Fintype.card ι : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
          push_cast at hc ⊢
          linarith
        _ = (((n + 2) * Nat.factorial n * B ^ n : ℕ) : ℝ) := by push_cast; ring
    dsimp only [xBarR] at hreal
    exact_mod_cast hreal
  exact ⟨xBar, hxBar_feas, hxBar_cost, hxBar_abs⟩

/-- **ILP Small-Solution Theorem**: if `A *ᵥ x₀ ≤ b` has an integer solution for `A ∈ ℤ^{m × n}`,
`b ∈ ℤ^m` with entrywise bound `B ≥ 1`, then it admits an integer solution `xBar` satisfying
`|xBar j| ≤ (n + 2) * n! * B ^ n` at every coordinate. -/
theorem exists_int_sol_abs_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    {B : ℕ} (hB : 1 ≤ B) (hA : ∀ i j, |A i j| ≤ (B : ℤ)) (hb : ∀ i, |b i| ≤ (B : ℤ))
    (hfeas : ∃ x₀ : Fin n → ℤ, A *ᵥ x₀ ≤ b) :
    ∃ xBar : Fin n → ℤ, A *ᵥ xBar ≤ b ∧
      ∀ j : Fin n, |xBar j| ≤ (((n + 2) * Nat.factorial n * B ^ n : ℕ) : ℤ) := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  obtain ⟨xBar, hxBar, _, hbd⟩ :=
    exists_int_sol_dotProduct_le_and_abs_le A b 0 hB hA hb hx₀ (fun _ _ ↦ by simp)
  exact ⟨xBar, hxBar, hbd⟩

/-- **Optimal ILP Small-Solution Theorem**: if `x₀` minimizes `c ⬝ᵥ x` over
`{x : Fin n → ℤ | A *ᵥ x ≤ b}`, then there exists an optimal integer solution `xBar` satisfying
`A *ᵥ xBar ≤ b`, `c ⬝ᵥ xBar = c ⬝ᵥ x₀`, and `|xBar j| ≤ (n + 2) * n! * B ^ n`. -/
theorem exists_min_int_sol_abs_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : Fin n → ℤ) {B : ℕ} (hB : 1 ≤ B) (hA : ∀ i j, |A i j| ≤ (B : ℤ))
    (hb : ∀ i, |b i| ≤ (B : ℤ)) {x₀ : Fin n → ℤ} (hx₀ : A *ᵥ x₀ ≤ b)
    (hmin : ∀ y : Fin n → ℤ, A *ᵥ y ≤ b → c ⬝ᵥ x₀ ≤ c ⬝ᵥ y) :
    ∃ xBar : Fin n → ℤ, A *ᵥ xBar ≤ b ∧ c ⬝ᵥ xBar = c ⬝ᵥ x₀ ∧
      ∀ j : Fin n, |xBar j| ≤ (((n + 2) * Nat.factorial n * B ^ n : ℕ) : ℤ) := by
  have hrec : ∀ r : Fin n → ℤ, A *ᵥ r ≤ 0 → 0 ≤ c ⬝ᵥ r := fun r hr ↦ by
    have hfeas_add : A *ᵥ (x₀ + r) ≤ b := fun i ↦ by
      rw [Matrix.mulVec_add, Pi.add_apply]
      have h1 : (A *ᵥ x₀) i ≤ b i := hx₀ i
      have h2 : (A *ᵥ r) i ≤ 0 := hr i
      linarith
    have hle := hmin (x₀ + r) hfeas_add
    rw [dotProduct_add] at hle
    linarith
  obtain ⟨xBar, hxBar, hle, hbd⟩ := exists_int_sol_dotProduct_le_and_abs_le A b c hB hA hb hx₀ hrec
  exact ⟨xBar, hxBar, le_antisymm hle (hmin xBar hxBar), hbd⟩

private lemma clog_two_mul_le (a b : ℕ) :
    Nat.clog 2 (a * b + 1) ≤ Nat.clog 2 (a + 1) + Nat.clog 2 (b + 1) := by
  refine Nat.clog_le_of_le_pow ?_
  have h1 : a + 1 ≤ 2 ^ Nat.clog 2 (a + 1) := Nat.le_pow_clog (by decide) (a + 1)
  have h2 : b + 1 ≤ 2 ^ Nat.clog 2 (b + 1) := Nat.le_pow_clog (by decide) (b + 1)
  calc a * b + 1 ≤ a * b + a + b + 1 := by omega
    _ = (a + 1) * (b + 1) := by ring
    _ ≤ 2 ^ Nat.clog 2 (a + 1) * 2 ^ Nat.clog 2 (b + 1) := Nat.mul_le_mul h1 h2
    _ = 2 ^ (Nat.clog 2 (a + 1) + Nat.clog 2 (b + 1)) := (pow_add 2 _ _).symm

private lemma clog_two_factorial_le (k : ℕ) :
    Nat.clog 2 (Nat.factorial (k + 1) + 1) ≤ (k + 1) * Nat.clog 2 (k + 2) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hmono : Nat.clog 2 (m + 2) ≤ Nat.clog 2 (m + 3) :=
      Nat.clog_mono_right 2 (Nat.le_succ (m + 2))
    calc Nat.clog 2 (Nat.factorial (m + 2) + 1)
        = Nat.clog 2 ((m + 2) * Nat.factorial (m + 1) + 1) := by rw [Nat.factorial_succ]
      _ ≤ Nat.clog 2 (m + 3) + Nat.clog 2 (Nat.factorial (m + 1) + 1) :=
          clog_two_mul_le (m + 2) _
      _ ≤ Nat.clog 2 (m + 3) + (m + 1) * Nat.clog 2 (m + 2) := Nat.add_le_add_left ih _
      _ ≤ Nat.clog 2 (m + 3) + (m + 1) * Nat.clog 2 (m + 3) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left (m + 1) hmono) _
      _ = (m + 2) * Nat.clog 2 (m + 3) := by ring

private lemma clog_two_pow_le (B k : ℕ) :
    Nat.clog 2 (B ^ (k + 1) + 1) ≤ (k + 1) * Nat.clog 2 (B + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    calc Nat.clog 2 (B ^ (m + 2) + 1)
        = Nat.clog 2 (B ^ (m + 1) * B + 1) := by rw [pow_succ]
      _ ≤ Nat.clog 2 (B ^ (m + 1) + 1) + Nat.clog 2 (B + 1) := clog_two_mul_le (B ^ (m + 1)) B
      _ ≤ (m + 1) * Nat.clog 2 (B + 1) + Nat.clog 2 (B + 1) := Nat.add_le_add_right ih _
      _ = (m + 2) * Nat.clog 2 (B + 1) := by ring

/-- Explicit polynomial binary bit-length bound for `(n + 2) * n! * B ^ n`:
`Nat.clog 2 ((n + 2) * n! * B ^ n + 1) ≤ (n + 1) * Nat.clog 2 (n + 3) + n * Nat.clog 2 (B + 1)`,
establishing polynomial witness size in `(n, Nat.clog 2 (B + 1))`. -/
theorem nat_bitLength_smallSolution_le (n B : ℕ) :
    Nat.clog 2 ((n + 2) * Nat.factorial n * B ^ n + 1) ≤
      (n + 1) * Nat.clog 2 (n + 3) + n * Nat.clog 2 (B + 1) := by
  cases n with
  | zero => simp
  | succ k =>
    have hmono : Nat.clog 2 (k + 2) ≤ Nat.clog 2 (k + 4) :=
      Nat.clog_mono_right 2 (Nat.le_add_right (k + 2) 2)
    calc Nat.clog 2 (((k + 3) * Nat.factorial (k + 1)) * B ^ (k + 1) + 1)
        ≤ Nat.clog 2 ((k + 3) * Nat.factorial (k + 1) + 1) +
            Nat.clog 2 (B ^ (k + 1) + 1) :=
          clog_two_mul_le _ _
      _ ≤ (Nat.clog 2 (k + 4) + Nat.clog 2 (Nat.factorial (k + 1) + 1)) +
            ((k + 1) * Nat.clog 2 (B + 1)) :=
          add_le_add (clog_two_mul_le (k + 3) (Nat.factorial (k + 1))) (clog_two_pow_le B k)
      _ ≤ (Nat.clog 2 (k + 4) + (k + 1) * Nat.clog 2 (k + 2)) +
            (k + 1) * Nat.clog 2 (B + 1) := by
          gcongr; exact clog_two_factorial_le k
      _ ≤ (Nat.clog 2 (k + 4) + (k + 1) * Nat.clog 2 (k + 4)) +
            (k + 1) * Nat.clog 2 (B + 1) := by
          gcongr
      _ = (k + 2) * Nat.clog 2 (k + 4) + (k + 1) * Nat.clog 2 (B + 1) := by ring

end SmallSolution

/-! ### 4. Concrete Unbounded and Bounded ILP Witnesses -/

section Witnesses

-- Concrete unbounded integer program on `Fin 2`: `-x₀ ≤ -1` and `2 x₀ - x₁ ≤ 0` (`x₀ ≥ 1,
-- x₁ ≥ 2 x₀`) admits arbitrarily large integer solutions `(k, 2k)`, while `exists_int_sol_abs_le`
-- guarantees a small integer solution bounded by `(2 + 2) * 2! * 2 ^ 2 = 32` (witnessed by
-- `(1, 2)`).
example :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -1 | 0, 1 => 0
      | 1, 0 => 2  | 1, 1 => -1
    let b : Fin 2 → ℤ := fun i ↦ if i = 0 then -1 else 0
    (∀ k : ℕ, 1 ≤ k → A *ᵥ (fun i : Fin 2 ↦ if i = 0 then (k : ℤ) else 2 * (k : ℤ)) ≤ b) ∧
      ∃ xBar : Fin 2 → ℤ, A *ᵥ xBar ≤ b ∧
        ∀ j : Fin 2, |xBar j| ≤ (((2 + 2) * Nat.factorial 2 * 2 ^ 2 : ℕ) : ℤ) := by
  intro A b
  refine ⟨fun k hk i ↦ ?_, ?_⟩
  · fin_cases i
    · simp [A, b, Matrix.mulVec, dotProduct]; omega
    · simp [A, b, Matrix.mulVec, dotProduct]
  · exact exists_int_sol_abs_le A b (B := 2) (by omega)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A])
      (fun i ↦ by fin_cases i <;> simp [b])
      ⟨fun i ↦ if i = 0 then 1 else 2, fun i ↦ by
        fin_cases i <;> simp [A, b, Matrix.mulVec, dotProduct]⟩

-- Concrete bounded integer program on `Fin 2`: for `-x₀ ≤ 0, -x₁ ≤ 0, x₀ + x₁ ≤ 2` with `B = 2`,
-- the LP relaxation is bounded and every feasible integer vector (including `(1, 1)`) satisfies
-- `|z j| ≤ 2! * 2 ^ 2 = 8`.
example :
    let A : Matrix (Fin 3) (Fin 2) ℤ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -1 | 0, 1 => 0
      | 1, 0 => 0  | 1, 1 => -1
      | 2, 0 => 1  | 2, 1 => 1
    let b : Fin 3 → ℤ := fun i ↦ if i = 2 then 2 else 0
    let z : Fin 2 → ℤ := fun _ ↦ 1
    A *ᵥ z ≤ b ∧
      Bornology.IsBounded ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ))) ∧
      ∀ j : Fin 2, |z j| ≤ ((Nat.factorial 2 * 2 ^ 2 : ℕ) : ℤ) := by
  intro A b z
  have hfeas : A *ᵥ z ≤ b := fun i ↦ by fin_cases i <;> simp [A, b, z, Matrix.mulVec, dotProduct]
  have hz_mem : (fun k : Fin 2 ↦ (z k : ℝ)) ∈
      (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) ∩ intPoints (Fin 2) := by
    refine ⟨fun i ↦ ?_, intCast_mem_intPoints z⟩
    have hi : (A *ᵥ z) i ≤ b i := hfeas i
    have hiR : ((A *ᵥ z) i : ℝ) ≤ (b i : ℝ) := Int.cast_le.mpr hi
    simpa [Matrix.mulVec, dotProduct] using hiR
  have hbdd : Bornology.IsBounded
      ((A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (b i : ℝ)) ∩
        intPoints (Fin 2)) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → ℝ)]
    refine ⟨2, fun x ⟨hxP, _⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    have hx0 := hxP 0
    have hx1 := hxP 1
    have hx2 := hxP 2
    simp only [A, b, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
      Fin.sum_univ_two] at hx0 hx1 hx2
    norm_num at hx0 hx1 hx2
    intro j
    fin_cases j
    · change ‖x 0‖ ≤ 2; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    · change ‖x 1‖ ≤ 2; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  exact ⟨hfeas, isBounded_halfspacePolyhedron_of_isBounded_inter_intPoints A b ⟨_, hz_mem⟩ hbdd,
    fun j ↦ abs_le_of_mem_bounded_halfspacePolyhedron_inter_intPoints A b (B := 2)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A])
      (fun i ↦ by fin_cases i <;> simp [b]) hbdd hfeas j⟩

end Witnesses

end PaperLib.Optimization.IntegerProgramming
