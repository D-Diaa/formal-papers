module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombVeroneseMinors.ChartEquiv
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombVeroneseMinors.DeterminantalMinors
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombVeroneseMinors.LocalRegSeq
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.RegularSequenceLift
public import PaperLib.RingTheory.MvPolynomial.TaylorJet

import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Affine Node Coordinates, Veronese Tangents, and Dual Local Bases on Rational Combs

Given an aligned nodal rational comb `C : AlgebraicGeometry.RationalComb k r s`, this module
constructs the affine node coordinates, chart specialization maps, Veronese tangent
transversality, and dual local defining polynomials at every node `(i, m)`:

1. **Affine Veronese and node coordinates**: `affineVeronesePt`, `compPt`, and `nodePt` (uniformly
   indexed by any chart `row0 : Fin (r + 1)`), together with linear-form evaluation, vanishing of
   `2 × 2` determinantal minors, spine–tooth node agreement (`nodePt_eq_tooth`), injectivity across
   nodes (`nodePt_injective`), chart fraction evaluation (`eval_div_pow_eq_eval_compPt`), and
   containment of component kernels in point maximal ideals (`evChartComp_ker_le_mvMaxIdeal`).
2. **Veronese tangents via dual-number jets**: the Veronese tangent vector `affineVeroneseTan` and
   chain-rule orthogonality `diffAt_dot_affineVeroneseTan_eq_zero` proved via
   `PaperLib.RingTheory.dualEval` into Mathlib's `DualNumber k`.
3. **Veronese tangent transversality and dual local bases**: linear independence of the `r - 1`
   determinantal minor differentials (`linearIndependent_diffAt_minors`), transversality of spine
   and tooth tangent vectors (`linearIndependent_nodeTangents`), tuple constructors `nodeTuple`
   and `nodeSeq`, and existence of dual local defining polynomials `(f0, f1, a, b)` with
   invertible `r × r` Jacobian (`exists_node_basis_polys`).

## Main declarations

* `PaperLib.AlgebraicGeometry.affineVeronesePt`, `PaperLib.AlgebraicGeometry.compPt`,
  `PaperLib.AlgebraicGeometry.nodePt`, `PaperLib.AlgebraicGeometry.nodePt_eq_tooth`,
  `PaperLib.AlgebraicGeometry.nodePt_injective`,
  `PaperLib.AlgebraicGeometry.eval_div_pow_eq_eval_compPt`,
  `PaperLib.AlgebraicGeometry.evChartComp_ker_le_mvMaxIdeal`.
* `PaperLib.AlgebraicGeometry.affineVeroneseTan`,
  `PaperLib.AlgebraicGeometry.diffAt_dot_affineVeroneseTan_eq_zero`.
* `PaperLib.AlgebraicGeometry.linearIndependent_diffAt_minors`,
  `PaperLib.AlgebraicGeometry.linearIndependent_nodeTangents`,
  `PaperLib.AlgebraicGeometry.nodeTuple`, `PaperLib.AlgebraicGeometry.nodeSeq`,
  `PaperLib.AlgebraicGeometry.exists_node_basis_polys`.
-/

public section

open scoped BigOperators Polynomial Matrix

namespace PaperLib.AlgebraicGeometry

section AffinePointsAndChartEval

open _root_.AlgebraicGeometry
open PaperLib.RingTheory

variable {k : Type*} [Field k] {r s : ℕ}

/-- The affine coordinates in chart `{X_{row0} ≠ 0}` of the image of `[u : v] ∈ ℙ¹` under the
Veronese curve defined by `G`. -/
@[expose]
noncomputable def affineVeronesePt (G : Matrix (Fin (r + 1)) (Fin (r + 1)) k)
    (row0 : Fin (r + 1)) (u v : k) : Fin r → k :=
  fun i ↦ G.mulVec (veroneseHom r u v) (row0.succAbove i) / G.mulVec (veroneseHom r u v) row0

/-- The affine point on component `α` of `C` in chart `{X_{row0} ≠ 0}` corresponding to
`[u : v]`. -/
@[expose]
noncomputable def compPt (C : RationalComb k r s) (α : Fin (s + 1))
    (row0 : Fin (r + 1)) (u v : k) : Fin r → k :=
  affineVeronesePt (C.comp α) row0 u v

/-- Affine coordinates of node `(i, m)` on chart `{X_{row0} ≠ 0}`. -/
@[expose]
noncomputable def nodePt (C : RationalComb k r s) (row0 : Fin (r + 1))
    (i : Fin s) (m : Fin (r + 2)) : Fin r → k :=
  compPt C 0 row0 1 (C.spinePt i m)

/-- Coordinate evaluation of `affineVeronesePt G row0 u v` at index `i : Fin r`. -/
@[simp]
theorem affineVeronesePt_apply (G : Matrix (Fin (r + 1)) (Fin (r + 1)) k)
    (row0 : Fin (r + 1)) (u v : k) (i : Fin r) :
    affineVeronesePt G row0 u v i =
      G.mulVec (veroneseHom r u v) (row0.succAbove i) / G.mulVec (veroneseHom r u v) row0 :=
  rfl

/-- Evaluating the affine homogeneous coordinate `homCoord r row0 l` at
`affineVeronesePt G row0 u v` yields the dehomogenized projective coordinate ratio, assuming the
`row0`-coordinate is nonzero. -/
theorem eval_homCoord_affineVeronesePt (G : Matrix (Fin (r + 1)) (Fin (r + 1)) k)
    (row0 : Fin (r + 1)) (u v : k) (hw : G.mulVec (veroneseHom r u v) row0 ≠ 0)
    (l : Fin (r + 1)) :
    MvPolynomial.eval (affineVeronesePt G row0 u v) (homCoord r row0 l) =
      G.mulVec (veroneseHom r u v) l / G.mulVec (veroneseHom r u v) row0 := by
  rcases eq_or_ne l row0 with rfl | hl
  · rw [homCoord_self, map_one, div_self hw]
  · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hl
    subst hi
    rw [homCoord_succAbove, MvPolynomial.eval_X, affineVeronesePt_apply]

/-- When `G` is invertible and the `row0`-coordinate of `G *ᵥ veroneseHom r u v` is nonzero,
evaluating the inverse-matrix linear form `linForm G row0 j` at `affineVeronesePt G row0 u v`
recovers the `j`-th Veronese monomial divided by the `row0`-coordinate. -/
theorem eval_linForm_affineVeronesePt {G : Matrix (Fin (r + 1)) (Fin (r + 1)) k} (hG : G.det ≠ 0)
    (row0 : Fin (r + 1)) (u v : k) (hw : G.mulVec (veroneseHom r u v) row0 ≠ 0)
    (j : Fin (r + 1)) :
    MvPolynomial.eval (affineVeronesePt G row0 u v) (linForm G row0 j) =
      veroneseHom r u v j / G.mulVec (veroneseHom r u v) row0 := by
  rw [linForm_def, map_sum]
  have hterm : ∀ l : Fin (r + 1),
      MvPolynomial.eval (affineVeronesePt G row0 u v)
        (MvPolynomial.C (G⁻¹ j l) * homCoord r row0 l) =
        G⁻¹ j l * G.mulVec (veroneseHom r u v) l / G.mulVec (veroneseHom r u v) row0 := fun l ↦ by
    rw [map_mul, MvPolynomial.eval_C, eval_homCoord_affineVeronesePt G row0 u v hw l, mul_div_assoc]
  simp_rw [hterm, ← Finset.sum_div]
  congr 1
  have hm : (G⁻¹ *ᵥ (G *ᵥ veroneseHom r u v)) j = veroneseHom r u v j := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG),
      Matrix.one_mulVec]
  simpa [Matrix.mulVec, dotProduct] using hm

/-- Every `2 × 2` determinantal minor `minor2x2 G row0 a b` vanishes at
`affineVeronesePt G row0 u v` whenever `G` is invertible and the `row0`-coordinate is nonzero. -/
theorem eval_minor2x2_affineVeronesePt {G : Matrix (Fin (r + 1)) (Fin (r + 1)) k} (hG : G.det ≠ 0)
    (row0 : Fin (r + 1)) (u v : k) (hw : G.mulVec (veroneseHom r u v) row0 ≠ 0)
    (a b : Fin r) :
    MvPolynomial.eval (affineVeronesePt G row0 u v) (minor2x2 G row0 a b) = 0 := by
  change MvPolynomial.eval (affineVeronesePt G row0 u v)
    (linForm G row0 a.castSucc * linForm G row0 b.succ -
      linForm G row0 a.succ * linForm G row0 b.castSucc) = 0
  simp only [map_sub, map_mul, eval_linForm_affineVeronesePt hG row0 u v hw,
    div_mul_div_comm, veroneseHom_apply, Fin.val_castSucc, Fin.val_succ]
  have h1 : r - a.val + (r - (b.val + 1)) = r - (a.val + 1) + (r - b.val) := by omega
  have h2 : a.val + (b.val + 1) = a.val + 1 + b.val := by omega
  have hnum : (u ^ (r - a.val) * v ^ a.val) * (u ^ (r - (b.val + 1)) * v ^ (b.val + 1)) =
      (u ^ (r - (a.val + 1)) * v ^ (a.val + 1)) * (u ^ (r - b.val) * v ^ b.val) := by
    calc (u ^ (r - a.val) * v ^ a.val) * (u ^ (r - (b.val + 1)) * v ^ (b.val + 1))
        = (u ^ (r - a.val) * u ^ (r - (b.val + 1))) * (v ^ a.val * v ^ (b.val + 1)) := by ring
      _ = u ^ (r - a.val + (r - (b.val + 1))) * v ^ (a.val + (b.val + 1)) := by
          rw [← pow_add, ← pow_add]
      _ = u ^ (r - (a.val + 1) + (r - b.val)) * v ^ (a.val + 1 + b.val) := by rw [h1, h2]
      _ = (u ^ (r - (a.val + 1)) * u ^ (r - b.val)) * (v ^ (a.val + 1) * v ^ b.val) := by
          rw [pow_add, pow_add]
      _ = _ := by ring
  rw [hnum, sub_self]

/-- On chart `{X_{row0} ≠ 0}`, the spine coordinate `nodePt C row0 i m` of node `(i, m)` equals
the corresponding tooth point `compPt C i.succ row0 1 (C.toothPt i m)`. -/
theorem nodePt_eq_tooth (C : RationalComb k r s) (row0 : Fin (r + 1))
    (i : Fin s) (m : Fin (r + 2)) :
    nodePt C row0 i m = compPt C i.succ row0 1 (C.toothPt i m) := by
  ext j
  obtain ⟨hc, heq⟩ := nodeRatio_spec C i m
  simp only [nodePt, compPt, affineVeronesePt_apply, heq, Pi.smul_apply, smul_eq_mul,
    mul_div_mul_left _ _ hc]

/-- For `1 ≤ r` and an invertible matrix `G`, the affine Veronese parametrization
`z ↦ affineVeronesePt G row0 1 z` is injective on parameters where the `row0`-coordinate is
nonzero. -/
theorem affineVeronesePt_one_injective (hr : 1 ≤ r)
    {G : Matrix (Fin (r + 1)) (Fin (r + 1)) k} (hG : G.det ≠ 0) (row0 : Fin (r + 1))
    {z₁ z₂ : k} (h1 : G.mulVec (veroneseHom r 1 z₁) row0 ≠ 0)
    (h2 : G.mulVec (veroneseHom r 1 z₂) row0 ≠ 0)
    (heq : affineVeronesePt G row0 1 z₁ = affineVeronesePt G row0 1 z₂) :
    z₁ = z₂ := by
  have hz : ∀ (z : k) (hz : G.mulVec (veroneseHom r 1 z) row0 ≠ 0),
      MvPolynomial.eval (affineVeronesePt G row0 1 z) (linForm G row0 ⟨1, by omega⟩) /
        MvPolynomial.eval (affineVeronesePt G row0 1 z) (linForm G row0 0) = z := by
    intro z hzw
    rw [eval_linForm_affineVeronesePt hG row0 1 z hzw,
      eval_linForm_affineVeronesePt hG row0 1 z hzw]
    simp only [veroneseHom_apply, one_pow, one_mul, pow_one, Fin.val_zero, pow_zero]
    exact (div_div_div_cancel_right₀ hzw z 1).trans (div_one z)
  rw [← hz z₁ h1, heq, hz z₂ h2]

/-- For `1 ≤ r`, the `s * (r + 2)` node coordinates `nodePt C row0 i m` on chart `{X_{row0} ≠ 0}`
are pairwise distinct whenever the `row0`-coordinate is nonzero at every node. -/
theorem nodePt_injective (hr : 1 ≤ r) (C : RationalComb k r s) (row0 : Fin (r + 1))
    (hw : ∀ i m, (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) row0 ≠ 0) :
    Function.Injective (fun p : Fin s × Fin (r + 2) ↦ nodePt C row0 p.1 p.2) := by
  rintro ⟨i₁, m₁⟩ ⟨i₂, m₂⟩ heq
  have hsp : C.spinePt i₁ m₁ = C.spinePt i₂ m₂ :=
    affineVeronesePt_one_injective hr (C.comp_det_ne_zero 0) row0
      (hw i₁ m₁) (hw i₂ m₂) heq
  exact C.spinePt_injective hsp

/-- Evaluating a fraction representation `P / (compPoly C α row0)^N` of `evChartComp C α row0 f`
at `z` agrees with evaluating `f` at `compPt C α row0 1 z` whenever
`(compPoly C α row0).eval z ≠ 0`. -/
theorem eval_div_pow_eq_eval_compPt (C : RationalComb k r s) (α : Fin (s + 1))
    (row0 : Fin (r + 1)) (z : k) (hz : (compPoly C α row0).eval z ≠ 0)
    (f : MvPolynomial (Fin r) k) (N : ℕ) (P : k[X])
    (hP : evChartComp C α row0 f =
      algebraMap k[X] (RatFunc k) P /
        (algebraMap k[X] (RatFunc k) (compPoly C α row0)) ^ N) :
    P.eval z / ((compPoly C α row0).eval z) ^ N =
      MvPolynomial.eval (compPt C α row0 1 z) f := by
  let D : k[X] := compPoly C α row0
  have hD : D ≠ 0 := fun h0 ↦ hz (by simp [D, h0])
  let S := Localization.Away D
  let invD : S := IsLocalization.Away.invSelf D
  let toLoc : MvPolynomial (Fin r) k →ₐ[k] S :=
    MvPolynomial.aeval fun i ↦ algebraMap k[X] S (compPoly C α (row0.succAbove i)) * invD
  let toRat : S →ₐ[k] RatFunc k :=
    IsLocalization.Away.liftAlgHom (S := S) (A := k) D
      (f := IsScalarTower.toAlgHom k k[X] (RatFunc k))
      (IsUnit.mk0 (algebraMap k[X] (RatFunc k) D) (RatFunc.algebraMap_ne_zero hD))
  let evS : S →ₐ[k] k :=
    IsLocalization.Away.liftAlgHom (S := S) (A := k) D
      (f := Polynomial.aeval z)
      (IsUnit.mk0 (Polynomial.aeval z D) (by simpa [D] using hz))
  have htoRat_amap : ∀ q : k[X], toRat (algebraMap k[X] S q) = algebraMap k[X] (RatFunc k) q :=
    fun q ↦ IsLocalization.lift_eq _ q
  have hevS_amap : ∀ q : k[X], evS (algebraMap k[X] S q) = q.eval z :=
    fun q ↦ IsLocalization.lift_eq _ q
  have hrat_inv : toRat invD = (algebraMap k[X] (RatFunc k) D)⁻¹ := by
    apply mul_left_cancel₀ (RatFunc.algebraMap_ne_zero hD)
    rw [mul_inv_cancel₀ (RatFunc.algebraMap_ne_zero hD), ← htoRat_amap D, ← map_mul,
      IsLocalization.Away.mul_invSelf, map_one]
  have hcomp_rat : toRat.comp toLoc = evChartComp C α row0 := by
    apply MvPolynomial.algHom_ext; intro i
    simp [toLoc, evChartComp, htoRat_amap, hrat_inv, div_eq_mul_inv, D]
  have hev_inv : evS invD = (D.eval z)⁻¹ := by
    apply mul_left_cancel₀ (show D.eval z ≠ 0 from hz)
    rw [mul_inv_cancel₀ hz, ← hevS_amap D, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hcomp_ev : evS.comp toLoc = MvPolynomial.aeval (compPt C α row0 1 z) := by
    apply MvPolynomial.algHom_ext; intro i
    simp [toLoc, compPt, affineVeronesePt_apply, hevS_amap, hev_inv, div_eq_mul_inv, D,
      compPoly_eval]
  have htoRat_inj : Function.Injective toRat := by
    change Function.Injective toRat.toRingHom
    rw [injective_iff_map_eq_zero]
    intro x hx
    change toRat x = 0 at hx
    obtain ⟨n, A, hA⟩ := IsLocalization.Away.surj D x
    have hA' := congrArg toRat hA
    rw [map_mul, hx, zero_mul, htoRat_amap] at hA'
    have hArat : algebraMap k[X] (RatFunc k) A = 0 := hA'.symm
    have hA0 : A = 0 := IsFractionRing.injective k[X] (RatFunc k) (by simpa using hArat)
    rw [hA0, map_zero] at hA
    have hunit : IsUnit (algebraMap k[X] S D ^ n) :=
      (IsLocalization.Away.algebraMap_isUnit D).pow n
    exact hunit.mul_left_eq_zero.mp hA
  have hloc_eq : toLoc f = algebraMap k[X] S P * invD ^ N := by
    apply htoRat_inj
    have hlhs : toRat (toLoc f) = evChartComp C α row0 f := AlgHom.congr_fun hcomp_rat f
    have hrhs : toRat (algebraMap k[X] S P * invD ^ N) =
        algebraMap k[X] (RatFunc k) P / (algebraMap k[X] (RatFunc k) D) ^ N := by
      rw [map_mul, map_pow, htoRat_amap, hrat_inv, div_eq_mul_inv, inv_pow]
    rw [hlhs, hrhs, hP]
  have hev := congrArg evS hloc_eq
  have hlhs_ev : evS (toLoc f) = MvPolynomial.eval (compPt C α row0 1 z) f := by
    simpa [MvPolynomial.coe_aeval_eq_eval] using AlgHom.congr_fun hcomp_ev f
  have hrhs_ev : evS (algebraMap k[X] S P * invD ^ N) = P.eval z / (D.eval z) ^ N := by
    rw [map_mul, map_pow, hevS_amap, hev_inv, div_eq_mul_inv, inv_pow]
  exact hrhs_ev.symm.trans (hev.symm.trans hlhs_ev)

/-- Every polynomial in `RingHom.ker (evChartComp C α row0).toRingHom` vanishes at
`compPt C α row0 1 z` whenever `(compPoly C α row0).eval z ≠ 0`. -/
theorem evChartComp_ker_le_mvMaxIdeal (C : RationalComb k r s) (α : Fin (s + 1))
    (row0 : Fin (r + 1)) (z : k) (hz : (compPoly C α row0).eval z ≠ 0) :
    RingHom.ker (evChartComp C α row0).toRingHom ≤ mvMaxIdeal (compPt C α row0 1 z) := by
  intro f hf
  rw [mem_mvMaxIdeal_iff]
  have h := eval_div_pow_eq_eval_compPt C α row0 z hz f 0 0 (by simpa [RingHom.mem_ker] using hf)
  simpa using h.symm

end AffinePointsAndChartEval

section VeroneseTangentsAndDualJets

open _root_.AlgebraicGeometry
open PaperLib.RingTheory

variable {k : Type*} [Field k] {r s : ℕ}

/-- Tangent vector to the Veronese curve defined by `G` on chart `{X_{row0} ≠ 0}` at `[1 : z]`. -/
@[expose]
noncomputable def affineVeroneseTan (G : Matrix (Fin (r + 1)) (Fin (r + 1)) k)
    (row0 : Fin (r + 1)) (z : k) : Fin r → k :=
  let w := G.mulVec (veroneseHom r 1 z)
  let w' := G.mulVec (veroneseDeriv r z)
  fun i ↦ (w' (row0.succAbove i) * w row0 - w (row0.succAbove i) * w' row0) / w row0 ^ 2

private theorem dual_add_eps_pow (z : k) (n : ℕ) :
    (TrivSqZeroExt.inl z + DualNumber.eps : DualNumber k) ^ n =
      TrivSqZeroExt.inl (z ^ n) + TrivSqZeroExt.inr ((n : k) * z ^ (n - 1)) := by
  induction n with
  | zero =>
    ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    have hcoeff : ((n : k) * z ^ (n - 1)) * z + z ^ n = ((n + 1 : ℕ) : k) * z ^ n := by
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [mul_assoc, ← pow_succ]
        ring
    ext
    · simp [pow_succ]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, DualNumber.fst_eps, DualNumber.snd_eps, add_zero, zero_add,
        smul_eq_mul, MulOpposite.smul_eq_mul_unop, mul_one]
      rw [add_comm]
      exact hcoeff

/-- For an invertible matrix `G` and parameter `z` with nonzero `row0`-coordinate, the gradient
at `affineVeronesePt G row0 1 z` of every polynomial in `minorIdeal G row0` annihilates the
Veronese tangent vector `affineVeroneseTan G row0 z`. -/
theorem diffAt_dot_affineVeroneseTan_eq_zero {G : Matrix (Fin (r + 1)) (Fin (r + 1)) k}
    (hG : G.det ≠ 0) (row0 : Fin (r + 1)) (z : k)
    (hw : G.mulVec (veroneseHom r 1 z) row0 ≠ 0) {f : MvPolynomial (Fin r) k}
    (hf : f ∈ minorIdeal G row0) :
    diffAt (affineVeronesePt G row0 1 z) f ⬝ᵥ affineVeroneseTan G row0 z = 0 := by
  let p := affineVeronesePt G row0 1 z
  let t := affineVeroneseTan G row0 z
  let w := G.mulVec (veroneseHom r 1 z)
  let w' := G.mulVec (veroneseDeriv r z)
  let invU : DualNumber k :=
    TrivSqZeroExt.inl (w row0)⁻¹ - TrivSqZeroExt.inr (w' row0 / w row0 ^ 2)
  have hhom : ∀ l : Fin (r + 1),
      dualEval p t (homCoord r row0 l) =
        (TrivSqZeroExt.inl (w l) + TrivSqZeroExt.inr (w' l)) * invU := by
    intro l
    have hmul_id : ∀ a b : k,
        (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b) * invU =
          TrivSqZeroExt.inl (a / w row0) +
            TrivSqZeroExt.inr ((b * w row0 - a * w' row0) / w row0 ^ 2) := by
      intro a b
      ext
      · simp [invU, div_eq_mul_inv]
      · simp [invU]
        field_simp [hw]
        ring
    rw [hmul_id]
    rcases eq_or_ne l row0 with rfl | hl
    · rw [homCoord_self, map_one, div_self hw, mul_comm (w' l) (w l), sub_self, zero_div]
      ext <;> simp
    · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hl
      subst hi
      rw [homCoord_succAbove, dualEval_X]
      rfl
  have hlin : ∀ j : Fin (r + 1),
      dualEval p t (linForm G row0 j) =
        (TrivSqZeroExt.inl z + DualNumber.eps) ^ j.val * invU := by
    intro j
    rw [linForm_def, map_sum]
    have hterm : ∀ l : Fin (r + 1),
        dualEval p t (MvPolynomial.C (G⁻¹ j l) * homCoord r row0 l) =
          (TrivSqZeroExt.inl (G⁻¹ j l * w l) + TrivSqZeroExt.inr (G⁻¹ j l * w' l)) * invU := by
      intro l
      rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, hhom l, ← mul_assoc]
      congr 1
      change (TrivSqZeroExt.inl (G⁻¹ j l) : DualNumber k) *
          (TrivSqZeroExt.inl (w l) + TrivSqZeroExt.inr (w' l)) = _
      ext <;> simp
    simp_rw [hterm, ← Finset.sum_mul]
    congr 1
    have h1 : ∑ l : Fin (r + 1), G⁻¹ j l * w l = z ^ j.val := by
      have hm : (G⁻¹ *ᵥ (G *ᵥ veroneseHom r 1 z)) j = veroneseHom r 1 z j := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG),
          Matrix.one_mulVec]
      simpa [w, Matrix.mulVec, dotProduct, veroneseHom_apply] using hm
    have h2 : ∑ l : Fin (r + 1), G⁻¹ j l * w' l = (j.val : k) * z ^ (j.val - 1) := by
      have hm : (G⁻¹ *ᵥ (G *ᵥ veroneseDeriv r z)) j = veroneseDeriv r z j := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG),
          Matrix.one_mulVec]
      simpa [w', Matrix.mulVec, dotProduct, veroneseDeriv_apply] using hm
    rw [dual_add_eps_pow z j.val, ← h1, ← h2]
    ext <;> simp [TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum]
  have hminor : ∀ a b : Fin r, diffAt p (minor2x2 G row0 a b) ⬝ᵥ t = 0 := by
    intro a b
    have htr : dualEval p t (minor2x2 G row0 a b) = 0 := by
      change dualEval p t (linForm G row0 a.castSucc * linForm G row0 b.succ -
        linForm G row0 a.succ * linForm G row0 b.castSucc) = 0
      simp only [map_sub, map_mul, hlin, Fin.val_castSucc, Fin.val_succ]
      have hpow : (TrivSqZeroExt.inl z + DualNumber.eps : DualNumber k) ^ a.val *
            (TrivSqZeroExt.inl z + DualNumber.eps : DualNumber k) ^ (b.val + 1) =
          (TrivSqZeroExt.inl z + DualNumber.eps : DualNumber k) ^ (a.val + 1) *
            (TrivSqZeroExt.inl z + DualNumber.eps : DualNumber k) ^ b.val := by
        rw [← pow_add, ← pow_add, show a.val + (b.val + 1) = a.val + 1 + b.val by omega]
      calc ((TrivSqZeroExt.inl z + DualNumber.eps) ^ a.val * invU) *
              ((TrivSqZeroExt.inl z + DualNumber.eps) ^ (b.val + 1) * invU) -
            ((TrivSqZeroExt.inl z + DualNumber.eps) ^ (a.val + 1) * invU) *
              ((TrivSqZeroExt.inl z + DualNumber.eps) ^ b.val * invU)
          = ((TrivSqZeroExt.inl z + DualNumber.eps) ^ a.val *
              (TrivSqZeroExt.inl z + DualNumber.eps) ^ (b.val + 1) -
            (TrivSqZeroExt.inl z + DualNumber.eps) ^ (a.val + 1) *
              (TrivSqZeroExt.inl z + DualNumber.eps) ^ b.val) * (invU * invU) := by ring
        _ = 0 := by rw [hpow, sub_self, zero_mul]
    have hsnd := congrArg TrivSqZeroExt.snd htr
    simpa [dualEval_snd] using hsnd
  have hev_zero : ∀ g ∈ minorIdeal G row0, MvPolynomial.eval p g = 0 := by
    intro g hg
    refine Submodule.span_induction (fun _ ⟨⟨a, b⟩, hab⟩ ↦ by
      subst hab; exact eval_minor2x2_affineVeronesePt hG row0 1 z hw a b)
      (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun a _ _ hb ↦ by rw [smul_eq_mul, map_mul, hb, mul_zero]) hg
  refine Submodule.span_induction (fun _ ⟨⟨a, b⟩, hab⟩ ↦ by subst hab; exact hminor a b)
    (by
      rw [show (0 : MvPolynomial (Fin r) k) = MvPolynomial.C 0 from (map_zero MvPolynomial.C).symm,
        diffAt_C, zero_dotProduct])
    (fun _ _ _ _ ha hb ↦ by rw [diffAt_add, add_dotProduct, ha, hb, add_zero])
    (fun a b hb hdb ↦ ?_) hf
  rw [smul_eq_mul, diffAt_mul, add_dotProduct, smul_dotProduct, smul_dotProduct, hdb,
    hev_zero b hb, smul_zero, zero_smul, add_zero]

end VeroneseTangentsAndDualJets

section TransversalityAndDualBasis

open _root_.AlgebraicGeometry
open PaperLib.RingTheory

variable {k : Type*} [Field k] {r s : ℕ}

private theorem diffAt_linForm (G : Matrix (Fin (r + 1)) (Fin (r + 1)) k)
    (row0 j : Fin (r + 1)) (p : Fin r → k) (i : Fin r) :
    diffAt p (linForm G row0 j) i = G⁻¹ j (row0.succAbove i) := by
  rw [linForm_def, diffAt_sum, Finset.sum_apply, Finset.sum_eq_single (row0.succAbove i)]
  · rw [homCoord_succAbove, diffAt_C_mul, diffAt_X, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one]
  · intro l _ hl
    by_cases hlr : l = row0
    · subst hlr; rw [homCoord_self, mul_one, diffAt_C]; rfl
    · obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hlr
      subst hm
      have hmi : m ≠ i := fun h ↦ hl (by rw [h])
      rw [homCoord_succAbove, diffAt_C_mul, diffAt_X, Pi.smul_apply,
        Pi.single_eq_of_ne hmi.symm, smul_zero]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- The differentials of the `r - 1` minors `minor2x2 G row0 0 ⟨m + 1, _⟩` are linearly
independent at every point `affineVeronesePt G row0 1 z` on chart `{X_{row0} ≠ 0}`. -/
theorem linearIndependent_diffAt_minors (hr : 2 ≤ r)
    {G : Matrix (Fin (r + 1)) (Fin (r + 1)) k} (hG : G.det ≠ 0) (row0 : Fin (r + 1)) (z : k)
    (hw : G.mulVec (veroneseHom r 1 z) row0 ≠ 0) :
    LinearIndependent k (fun m : Fin (r - 1) ↦
      diffAt (affineVeronesePt G row0 1 z)
        (minor2x2 G row0 ⟨0, by omega⟩ ⟨m.val + 1, by omega⟩)) := by
  let p := affineVeronesePt G row0 1 z
  let w := G.mulVec (veroneseHom r 1 z)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let eVec : Fin (r - 1) → Fin (r + 1) → k := fun m ↦
    Pi.single ⟨m.val + 2, by omega⟩ (1 : k) + z ^ (m.val + 2) • Pi.single 0 1 -
      z • Pi.single ⟨m.val + 1, by omega⟩ 1 - z ^ (m.val + 1) • Pi.single ⟨1, by omega⟩ 1
  have hdiff_m : ∀ (m : Fin (r - 1)) (i : Fin r),
      diffAt p (minor2x2 G row0 ⟨0, by omega⟩ ⟨m.val + 1, by omega⟩) i =
        (w row0)⁻¹ * (eVec m ᵥ* G⁻¹) (row0.succAbove i) := by
    intro m i
    have h0c : (⟨0, by omega⟩ : Fin r).castSucc = (0 : Fin (r + 1)) := Fin.ext rfl
    have h0s : (⟨0, by omega⟩ : Fin r).succ = (⟨1, by omega⟩ : Fin (r + 1)) := Fin.ext rfl
    have hmc : (⟨m.val + 1, by omega⟩ : Fin r).castSucc = (⟨m.val + 1, by omega⟩ : Fin (r + 1)) :=
      Fin.ext rfl
    have hms : (⟨m.val + 1, by omega⟩ : Fin r).succ = (⟨m.val + 2, by omega⟩ : Fin (r + 1)) :=
      Fin.ext rfl
    change diffAt p (linForm G row0 (⟨0, by omega⟩ : Fin r).castSucc *
        linForm G row0 (⟨m.val + 1, by omega⟩ : Fin r).succ -
      linForm G row0 (⟨0, by omega⟩ : Fin r).succ *
        linForm G row0 (⟨m.val + 1, by omega⟩ : Fin r).castSucc) i = _
    dsimp only [p]
    simp only [h0c, h0s, hmc, hms, diffAt_sub, diffAt_mul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, eval_linForm_affineVeronesePt hG row0 1 z hw, diffAt_linForm,
      veroneseHom_apply, one_pow, one_mul, Fin.val_zero, pow_zero, pow_one]
    have hvec : (eVec m ᵥ* G⁻¹) (row0.succAbove i) =
        G⁻¹ ⟨m.val + 2, by omega⟩ (row0.succAbove i) +
          z ^ (m.val + 2) * G⁻¹ 0 (row0.succAbove i) -
          z * G⁻¹ ⟨m.val + 1, by omega⟩ (row0.succAbove i) -
          z ^ (m.val + 1) * G⁻¹ ⟨1, by omega⟩ (row0.succAbove i) := by
      simp only [eVec, Matrix.sub_vecMul, Matrix.add_vecMul, Matrix.smul_vecMul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Matrix.vecMul, single_dotProduct, one_mul]
    rw [hvec]
    simp only [w, div_eq_mul_inv]
    ring
  let η : Fin (r + 1) → k := ∑ m : Fin (r - 1), c m • eVec m
  have hη_succ : ∀ i : Fin r, (η ᵥ* G⁻¹) (row0.succAbove i) = 0 := by
    intro i
    have hci := congrFun hc i
    dsimp only [p] at hdiff_m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hdiff_m] at hci
    have hfact : (w row0)⁻¹ * (η ᵥ* G⁻¹) (row0.succAbove i) = 0 := by
      rw [← hci]
      simp only [η, Matrix.sum_vecMul, Matrix.smul_vecMul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    exact (mul_eq_zero.mp hfact).resolve_left (inv_ne_zero hw)
  have hη_dot : η ⬝ᵥ veroneseHom r 1 z = 0 := by
    simp only [η, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have he : eVec m ⬝ᵥ veroneseHom r 1 z = 0 := by
      simp only [eVec, sub_dotProduct, add_dotProduct, smul_dotProduct, single_dotProduct,
        veroneseHom_apply, one_pow, one_mul, Fin.val_zero, pow_zero, pow_one, smul_eq_mul]
      rw [show z ^ (m.val + 2) = z * z ^ (m.val + 1) by rw [pow_succ']]
      ring
    rw [he, mul_zero]
  have hv_zero : η ᵥ* G⁻¹ = 0 := by
    have hrow0 : (η ᵥ* G⁻¹) row0 = 0 := by
      have hdot : (η ᵥ* G⁻¹) ⬝ᵥ w = 0 := by
        calc (η ᵥ* G⁻¹) ⬝ᵥ (G *ᵥ veroneseHom r 1 z)
            = η ⬝ᵥ (G⁻¹ *ᵥ (G *ᵥ veroneseHom r 1 z)) := by rw [← Matrix.dotProduct_mulVec]
          _ = η ⬝ᵥ veroneseHom r 1 z := by
              rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG),
                Matrix.one_mulVec]
          _ = 0 := hη_dot
      have hsum : (η ᵥ* G⁻¹) ⬝ᵥ w = (η ᵥ* G⁻¹) row0 * w row0 := by
        simp only [dotProduct]
        rw [Finset.sum_eq_single row0]
        · intro l _ hl
          obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hl
          subst hi
          rw [hη_succ i, zero_mul]
        · intro hnot; exact absurd (Finset.mem_univ row0) hnot
      rw [hsum] at hdot
      exact (mul_eq_zero.mp hdot).resolve_right hw
    ext l
    by_cases hl : l = row0
    · subst hl; exact hrow0
    · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hl
      subst hi; exact hη_succ i
  have hη_zero : η = 0 := by
    calc η = η ᵥ* (G⁻¹ * G) := by
          rw [Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG), Matrix.vecMul_one]
      _ = (η ᵥ* G⁻¹) ᵥ* G := by rw [Matrix.vecMul_vecMul]
      _ = 0 := by rw [hv_zero, Matrix.zero_vecMul]
  have hdown : ∀ d : ℕ, ∀ (m : Fin (r - 1)), (r - 1 - 1 - m.val) ≤ d → c m = 0 := by
    intro d
    induction d with
    | zero =>
      intro m hmd
      have hm_last : m.val + 1 = r - 1 := by omega
      have hcoord := congrFun hη_zero ⟨m.val + 2, by omega⟩
      simp only [η, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
      rw [Finset.sum_eq_single m] at hcoord
      · have hne0 : (⟨m.val + 2, by omega⟩ : Fin (r + 1)) ≠ 0 := by
          intro h; have := congrArg Fin.val h; simp at this
        have hne1 : (⟨m.val + 2, by omega⟩ : Fin (r + 1)) ≠ ⟨1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        have hne2 : (⟨m.val + 2, by omega⟩ : Fin (r + 1)) ≠ ⟨m.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        simp only [eVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1,
          Pi.single_eq_of_ne hne2] at hcoord
        simpa using hcoord
      · intro m' _ hm'
        have hne_a : (⟨m.val + 2, by omega⟩ : Fin (r + 1)) ≠ ⟨m'.val + 2, by omega⟩ := by
          intro h; apply hm'; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        have hne_b : (⟨m.val + 2, by omega⟩ : Fin (r + 1)) ≠ 0 := by
          intro h; have := congrArg Fin.val h; simp at this
        have hne_c : (⟨m.val + 2, by omega⟩ : Fin (r + 1)) ≠ ⟨m'.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne_d : (⟨m.val + 2, by omega⟩ : Fin (r + 1)) ≠ ⟨1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        simp only [eVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne hne_a, Pi.single_eq_of_ne hne_b, Pi.single_eq_of_ne hne_c,
          Pi.single_eq_of_ne hne_d, mul_zero, add_zero, sub_zero]
      · intro hnot; exact absurd (Finset.mem_univ m) hnot
    | succ d ih =>
      intro m hmd
      by_cases hlt : m.val + 1 < r - 1
      · let m1 : Fin (r - 1) := ⟨m.val + 1, hlt⟩
        have hm1_zero : c m1 = 0 := ih m1 (by dsimp [m1]; omega)
        have hcoord := congrFun hη_zero ⟨m.val + 2, by omega⟩
        simp only [η, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
        have hother : ∀ m' : Fin (r - 1), m' ≠ m → c m' * eVec m' ⟨m.val + 2, by omega⟩ = 0 := by
          intro m' hm'
          by_cases hm'1 : m' = m1
          · rw [hm'1, hm1_zero, zero_mul]
          · have hne_a : (⟨m.val + 2, by omega⟩ : Fin (r + 1)) ≠ ⟨m'.val + 2, by omega⟩ := by
              intro h; apply hm'
              exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
            have hne_b : (⟨m.val + 2, by omega⟩ : Fin (r + 1)) ≠ 0 := by
              intro h; have := congrArg Fin.val h; simp at this
            have hne_c : (⟨m.val + 2, by omega⟩ : Fin (r + 1)) ≠ ⟨m'.val + 1, by omega⟩ := by
              intro h; apply hm'1
              exact Fin.ext (by
                have := congrArg Fin.val h; dsimp only at this; change m'.val = m.val + 1; omega)
            have hne_d : (⟨m.val + 2, by omega⟩ : Fin (r + 1)) ≠ ⟨1, by omega⟩ := by
              intro h; have := congrArg Fin.val h; simp at this
            simp only [eVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_of_ne hne_a, Pi.single_eq_of_ne hne_b, Pi.single_eq_of_ne hne_c,
              Pi.single_eq_of_ne hne_d, mul_zero, add_zero, sub_zero]
        rw [Finset.sum_eq_single m (fun m' _ hm' ↦ hother m' hm')
          (fun hnot ↦ absurd (Finset.mem_univ m) hnot)] at hcoord
        have hne0 : (⟨m.val + 2, by omega⟩ : Fin (r + 1)) ≠ 0 := by
          intro h; have := congrArg Fin.val h; simp at this
        have hne1 : (⟨m.val + 2, by omega⟩ : Fin (r + 1)) ≠ ⟨1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        have hne2 : (⟨m.val + 2, by omega⟩ : Fin (r + 1)) ≠ ⟨m.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        simp only [eVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1,
          Pi.single_eq_of_ne hne2] at hcoord
        simpa using hcoord
      · exact ih m (by omega)
  intro m
  exact hdown (r - 1) m (by omega)

/-- The spine and tooth affine tangent vectors at any node `(i, m)` are linearly independent. -/
theorem linearIndependent_nodeTangents (C : RationalComb k r s) (row0 : Fin (r + 1))
    (i : Fin s) (m : Fin (r + 2))
    (hw0 : (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) row0 ≠ 0) :
    LinearIndependent k
      ![affineVeroneseTan (C.comp 0) row0 (C.spinePt i m),
        affineVeroneseTan (C.comp i.succ) row0 (C.toothPt i m)] := by
  let w₀ := (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m))
  let w₀' := (C.comp 0).mulVec (veroneseDeriv r (C.spinePt i m))
  let w₁ := (C.comp i.succ).mulVec (veroneseHom r 1 (C.toothPt i m))
  let w₁' := (C.comp i.succ).mulVec (veroneseDeriv r (C.toothPt i m))
  obtain ⟨hγ, hw₁_eq⟩ := nodeRatio_spec C i m
  let γ := nodeRatio C i m
  have hγ' : γ ≠ 0 := hγ
  have hw₁_row0 : w₁ row0 ≠ 0 := by
    rw [show w₁ = γ • w₀ from hw₁_eq, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero hγ' hw0
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let α₀ := c 0
  let α₁ := c 1
  have hrel : ∀ j : Fin r, α₀ * affineVeroneseTan (C.comp 0) row0 (C.spinePt i m) j +
      α₁ * affineVeroneseTan (C.comp i.succ) row0 (C.toothPt i m) j = 0 := fun j ↦ by
    have := congrFun hc j
    simpa [Fin.sum_univ_two, α₀, α₁] using this
  let β : k := -(α₀ * w₀' row0 / w₀ row0 ^ 2 + α₁ * w₁' row0 / (γ * w₀ row0 ^ 2))
  let coeff3 : Fin 3 → k := ![β, α₀ / w₀ row0, α₁ / (γ * w₀ row0)]
  have hcomb : ∑ t : Fin 3, coeff3 t •
      (![w₀, w₀', w₁'] : Fin 3 → Fin (r + 1) → k) t = 0 := by
    ext l
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    change β * w₀ l + (α₀ / w₀ row0) * w₀' l + (α₁ / (γ * w₀ row0)) * w₁' l = 0
    rcases eq_or_ne l row0 with rfl | hl
    · dsimp only [β]
      field_simp [hw0, hγ']
      ring
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hl
      subst hj
      have hjrel := hrel j
      have hw₁_j : w₁ (row0.succAbove j) = γ * w₀ (row0.succAbove j) := by
        rw [show w₁ = γ • w₀ from hw₁_eq, Pi.smul_apply, smul_eq_mul]
      have hw₁_r : w₁ row0 = γ * w₀ row0 := by
        rw [show w₁ = γ • w₀ from hw₁_eq, Pi.smul_apply, smul_eq_mul]
      simp only [affineVeroneseTan] at hjrel
      change α₀ * ((w₀' (row0.succAbove j) * w₀ row0 - w₀ (row0.succAbove j) * w₀' row0) /
            w₀ row0 ^ 2) +
          α₁ * ((w₁' (row0.succAbove j) * w₁ row0 - w₁ (row0.succAbove j) * w₁' row0) /
            w₁ row0 ^ 2) = 0 at hjrel
      rw [hw₁_j, hw₁_r] at hjrel
      have hclear : α₀ * (w₀' (row0.succAbove j) * w₀ row0 - w₀ (row0.succAbove j) * w₀' row0) *
            γ + α₁ * (w₁' (row0.succAbove j) * w₀ row0 - w₀ (row0.succAbove j) * w₁' row0) = 0 := by
        have hden : γ * w₀ row0 ^ 2 ≠ 0 := mul_ne_zero hγ' (pow_ne_zero 2 hw0)
        have hdiv : (α₀ * (w₀' (row0.succAbove j) * w₀ row0 - w₀ (row0.succAbove j) * w₀' row0) *
              γ + α₁ * (w₁' (row0.succAbove j) * w₀ row0 - w₀ (row0.succAbove j) * w₁' row0)) /
              (γ * w₀ row0 ^ 2) = 0 := by
          rw [← hjrel]; field_simp [hw0, hγ']
        exact (div_eq_zero_iff.mp hdiv).resolve_right hden
      have hgoal : β * w₀ (row0.succAbove j) + (α₀ / w₀ row0) * w₀' (row0.succAbove j) +
            (α₁ / (γ * w₀ row0)) * w₁' (row0.succAbove j) =
          (α₀ * (w₀' (row0.succAbove j) * w₀ row0 - w₀ (row0.succAbove j) * w₀' row0) * γ +
            α₁ * (w₁' (row0.succAbove j) * w₀ row0 - w₀ (row0.succAbove j) * w₁' row0)) /
            (γ * w₀ row0 ^ 2) := by
        dsimp only [β]
        field_simp [hw0, hγ']
        ring
      rw [hgoal, hclear, zero_div]
  have htr := (Fintype.linearIndependent_iff.mp (C.transverse i m)) coeff3 hcomb
  have hc0 : α₀ = 0 := by
    have h1 : α₀ / w₀ row0 = 0 := htr 1
    exact (div_eq_zero_iff.mp h1).resolve_right hw0
  have hc1 : α₁ = 0 := by
    have h2 : α₁ / (γ * w₀ row0) = 0 := htr 2
    exact (div_eq_zero_iff.mp h2).resolve_right (mul_ne_zero hγ' hw0)
  intro a
  fin_cases a
  · exact hc0
  · exact hc1

/-- Cast a snoc'd `(r - 2) + 1 + 1`-tuple to a `Fin r`-tuple when `2 ≤ r`. -/
@[expose]
def nodeTuple (hr : 2 ≤ r) {α : Type*} (g : Fin (r - 2) → α) (a b : α) : Fin r → α :=
  fun idx ↦ Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) g a) b (Fin.cast (by omega) idx)

/-- Cast a snoc'd `(r - 2) + 1`-tuple to a `Fin (r - 1)`-tuple when `2 ≤ r`. -/
@[expose]
def nodeSeq (hr : 2 ≤ r) {α : Type*} (g : Fin (r - 2) → α) (c : α) : Fin (r - 1) → α :=
  fun idx ↦ Fin.snoc (α := fun _ ↦ α) g c (Fin.cast (by omega) idx)

/-- Any covector annihilating the tangent vector of a rational normal curve at a point is the
differential of a polynomial in `minorIdeal G row0`. -/
private theorem exists_minorIdeal_diffAt_eq (hr : 2 ≤ r)
    (G : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (hG : G.det ≠ 0) (row0 : Fin (r + 1)) (z : k)
    (hw : G.mulVec (veroneseHom r 1 z) row0 ≠ 0) (ω : Fin r → k)
    (hsurj : ∃ ω', ω' ⬝ᵥ affineVeroneseTan G row0 z = 1)
    (hω : ω ⬝ᵥ affineVeroneseTan G row0 z = 0) :
    ∃ f ∈ minorIdeal G row0, diffAt (affineVeronesePt G row0 1 z) f = ω := by
  obtain ⟨ω', hω'⟩ := hsurj
  let L : (Fin r → k) →ₗ[k] k :=
    { toFun := fun v ↦ v ⬝ᵥ affineVeroneseTan G row0 z
      map_add' := fun x y ↦ add_dotProduct x y _
      map_smul' := fun c x ↦ smul_dotProduct c x _ }
  have hL_surj : LinearMap.range L = ⊤ := by
    rw [eq_top_iff]
    intro c _
    exact ⟨c • ω', by simp [L, hω']⟩
  have hkerL : Module.finrank k (LinearMap.ker L) = r - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    rw [hL_surj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
    omega
  let v : Fin (r - 1) → (Fin r → k) := fun q ↦
    diffAt (affineVeronesePt G row0 1 z)
      (minor2x2 G row0 ⟨0, by omega⟩ ⟨q.val + 1, by omega⟩)
  have hv_li : LinearIndependent k v := linearIndependent_diffAt_minors hr hG row0 z hw
  have hmem_minor : ∀ q : Fin (r - 1),
      minor2x2 G row0 ⟨0, by omega⟩ ⟨q.val + 1, by omega⟩ ∈ minorIdeal G row0 :=
    fun q ↦ Ideal.subset_span ⟨(⟨0, by omega⟩, ⟨q.val + 1, by omega⟩), rfl⟩
  let S := Submodule.span k (Set.range v)
  have hS_le : S ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨q, rfl⟩
    exact diffAt_dot_affineVeroneseTan_eq_zero hG row0 z hw (hmem_minor q)
  have hS_dim : Module.finrank k S = r - 1 := by
    rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  have hS_eq : S = LinearMap.ker L :=
    Submodule.eq_of_le_of_finrank_eq hS_le (hS_dim.trans hkerL.symm)
  have hω_mem : ω ∈ S := hS_eq.symm ▸ hω
  rw [Submodule.mem_span_range_iff_exists_fun] at hω_mem
  obtain ⟨c, hc⟩ := hω_mem
  refine ⟨∑ q : Fin (r - 1), MvPolynomial.C (c q) *
      minor2x2 G row0 ⟨0, by omega⟩ ⟨q.val + 1, by omega⟩, ?_, ?_⟩
  · exact Ideal.sum_mem _ fun q _ ↦ Ideal.mul_mem_left _ _ (hmem_minor q)
  · rw [diffAt_sum]
    simpa [v] using hc

/-- At any node `(i, m)` in chart `row0`, constructs polynomials `f0 : Fin (r - 2) → P`, `a : P`
in `minorIdeal (C.comp 0) row0` and `f1 : Fin (r - 2) → P`, `b : P` in
`minorIdeal (C.comp i.succ) row0` whose differentials match on `f0, f1`, pair as `(0, 1)` and
`(1, 0)` with the two node tangents, and form an invertible `r × r` Jacobian. -/
theorem exists_node_basis_polys (hr : 2 ≤ r) (C : RationalComb k r s) (row0 : Fin (r + 1))
    (i : Fin s) (m : Fin (r + 2))
    (hw0 : (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) row0 ≠ 0) :
    let p := compPt C 0 row0 1 (C.spinePt i m)
    let t₀ := affineVeroneseTan (C.comp 0) row0 (C.spinePt i m)
    let t₁ := affineVeroneseTan (C.comp i.succ) row0 (C.toothPt i m)
    ∃ (f0 f1 : Fin (r - 2) → MvPolynomial (Fin r) k) (a b : MvPolynomial (Fin r) k),
      (∀ j, f0 j ∈ minorIdeal (C.comp 0) row0) ∧
      a ∈ minorIdeal (C.comp 0) row0 ∧
      (∀ j, f1 j ∈ minorIdeal (C.comp i.succ) row0) ∧
      b ∈ minorIdeal (C.comp i.succ) row0 ∧
      (∀ j, diffAt p (f0 j) = diffAt p (f1 j)) ∧
      diffAt p a ⬝ᵥ t₁ = 1 ∧
      diffAt p b ⬝ᵥ t₀ = 1 ∧
      (Matrix.of fun idx col : Fin r ↦ diffAt p (nodeTuple hr f0 a b idx) col).det ≠ 0 := by
  classical
  let p := compPt C 0 row0 1 (C.spinePt i m)
  let t₀ := affineVeroneseTan (C.comp 0) row0 (C.spinePt i m)
  let t₁ := affineVeroneseTan (C.comp i.succ) row0 (C.toothPt i m)
  obtain ⟨hγ, hw₁_eq⟩ := nodeRatio_spec C i m
  have hw₁ : (C.comp i.succ).mulVec (veroneseHom r 1 (C.toothPt i m)) row0 ≠ 0 := by
    rw [hw₁_eq, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero hγ hw0
  have hp_eq : p = compPt C i.succ row0 1 (C.toothPt i m) := by
    ext j
    simp only [p, compPt, affineVeronesePt_apply, hw₁_eq, Pi.smul_apply, smul_eq_mul,
      mul_div_mul_left _ _ hγ]
  have hli_t : LinearIndependent k ![t₀, t₁] := linearIndependent_nodeTangents C row0 i m hw0
  have ht0_ne : t₀ ≠ 0 := by
    intro h0
    have hsum0 : ∑ a : Fin 2, (![1, 0] : Fin 2 → k) a • (![t₀, t₁] : Fin 2 → Fin r → k) a = 0 := by
      rw [Fin.sum_univ_two]
      change (1 : k) • t₀ + (0 : k) • t₁ = 0
      rw [h0, smul_zero, zero_smul, add_zero]
    exact one_ne_zero ((Fintype.linearIndependent_iff.mp hli_t) ![1, 0] hsum0 0)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin r, t₀ j₀ ≠ 0 := Function.ne_iff.mp ht0_ne
  obtain ⟨j₁, hD⟩ : ∃ j₁ : Fin r, t₀ j₀ * t₁ j₁ - t₀ j₁ * t₁ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hdep : t₁ = (t₁ j₀ / t₀ j₀) • t₀ := by
      ext j
      simp only [Pi.smul_apply, smul_eq_mul]
      have h := hall j
      field_simp [hj₀]
      linear_combination h
    have hsum0 : ∑ a : Fin 2,
        (![-(t₁ j₀ / t₀ j₀), 1] : Fin 2 → k) a • (![t₀, t₁] : Fin 2 → Fin r → k) a = 0 := by
      rw [Fin.sum_univ_two]
      change (-(t₁ j₀ / t₀ j₀)) • t₀ + (1 : k) • t₁ = 0
      rw [one_smul, neg_smul]
      nth_rw 2 [hdep]
      exact neg_add_cancel _
    exact one_ne_zero ((Fintype.linearIndependent_iff.mp hli_t) ![-(t₁ j₀ / t₀ j₀), 1] hsum0 1)
  let D := t₀ j₀ * t₁ j₁ - t₀ j₁ * t₁ j₀
  have hD' : D ≠ 0 := hD
  let ω_a : Fin r → k := (t₀ j₀ / D) • Pi.single j₁ 1 - (t₀ j₁ / D) • Pi.single j₀ 1
  let ω_b : Fin r → k := (t₁ j₁ / D) • Pi.single j₀ 1 - (t₁ j₀ / D) • Pi.single j₁ 1
  have hωa0 : ω_a ⬝ᵥ t₀ = 0 := by
    simp only [ω_a, sub_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div]; ring
  have hωa1 : ω_a ⬝ᵥ t₁ = 1 := by
    simp only [ω_a, sub_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div,
      show t₀ j₀ * t₁ j₁ - t₀ j₁ * t₁ j₀ = D from rfl, div_self hD']
  have hωb0 : ω_b ⬝ᵥ t₀ = 1 := by
    simp only [ω_b, sub_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div,
      show t₁ j₁ * t₀ j₀ - t₁ j₀ * t₀ j₁ = D by dsimp only [D]; ring, div_self hD']
  have hωb1 : ω_b ⬝ᵥ t₁ = 0 := by
    simp only [ω_b, sub_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div]; ring
  let Φ : (Fin r → k) →ₗ[k] (Fin 2 → k) :=
    { toFun := fun ω ↦ ![ω ⬝ᵥ t₀, ω ⬝ᵥ t₁]
      map_add' := fun x y ↦ by ext a; fin_cases a <;> simp [add_dotProduct]
      map_smul' := fun c x ↦ by ext a; fin_cases a <;> simp [smul_dotProduct] }
  have hΦ_surj : LinearMap.range Φ = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine ⟨y 0 • ω_b + y 1 • ω_a, ?_⟩
    ext a; fin_cases a
    · simp [Φ, add_dotProduct, smul_dotProduct, hωb0, hωa0]
    · simp [Φ, add_dotProduct, smul_dotProduct, hωb1, hωa1]
  have hker_dim : Module.finrank k (LinearMap.ker Φ) = r - 2 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hΦ_surj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk
    omega
  let B := Module.finBasisOfFinrankEq k (LinearMap.ker Φ) hker_dim
  let u : Fin (r - 2) → (Fin r → k) := fun j ↦ (B j).1
  have hu0 : ∀ j, u j ⬝ᵥ t₀ = 0 := fun j ↦ by
    have h := (B j).2
    rw [LinearMap.mem_ker] at h
    exact congrFun h 0
  have hu1 : ∀ j, u j ⬝ᵥ t₁ = 0 := fun j ↦ by
    have h := (B j).2
    rw [LinearMap.mem_ker] at h
    exact congrFun h 1
  have hf0_ex : ∀ j : Fin (r - 2), ∃ f ∈ minorIdeal (C.comp 0) row0, diffAt p f = u j :=
    fun j ↦ exists_minorIdeal_diffAt_eq hr (C.comp 0) (C.comp_det_ne_zero 0) row0
      (C.spinePt i m) hw0 (u j) ⟨ω_b, hωb0⟩ (hu0 j)
  choose f0 hf0_mem hf0_diff using hf0_ex
  obtain ⟨a, ha_mem, ha_diff⟩ :=
    exists_minorIdeal_diffAt_eq hr (C.comp 0) (C.comp_det_ne_zero 0) row0
      (C.spinePt i m) hw0 ω_a ⟨ω_b, hωb0⟩ hωa0
  have hf1_ex : ∀ j : Fin (r - 2), ∃ f ∈ minorIdeal (C.comp i.succ) row0, diffAt p f = u j :=
    fun j ↦ by
      rw [hp_eq]
      exact exists_minorIdeal_diffAt_eq hr (C.comp i.succ) (C.comp_det_ne_zero i.succ) row0
        (C.toothPt i m) hw₁ (u j) ⟨ω_a, hωa1⟩ (hu1 j)
  choose f1 hf1_mem hf1_diff using hf1_ex
  have hb_ex : ∃ f ∈ minorIdeal (C.comp i.succ) row0, diffAt p f = ω_b := by
    rw [hp_eq]
    exact exists_minorIdeal_diffAt_eq hr (C.comp i.succ) (C.comp_det_ne_zero i.succ) row0
      (C.toothPt i m) hw₁ ω_b ⟨ω_a, hωa1⟩ hωb1
  obtain ⟨b, hb_mem, hb_diff⟩ := hb_ex
  have ha_diff' : diffAt p a = ω_a := ha_diff
  refine ⟨f0, f1, a, b, hf0_mem, ha_mem, hf1_mem, hb_mem,
    fun j ↦ (hf0_diff j).trans (hf1_diff j).symm, by rw [ha_diff', hωa1], by rw [hb_diff, hωb0], ?_⟩
  let M : Matrix (Fin r) (Fin r) k := Matrix.of fun idx col ↦
    diffAt p (nodeTuple hr f0 a b idx) col
  intro hdet0
  obtain ⟨v, hv_ne, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
  let hrr : r = (r - 2) + 1 + 1 := by omega
  let v' : Fin ((r - 2) + 1 + 1) → k := fun idx ↦ v (Fin.cast hrr.symm idx)
  have hsum : ∑ j : Fin (r - 2), v' j.castSucc.castSucc • u j +
      v' (Fin.last (r - 2)).castSucc • ω_a + v' (Fin.last (r - 2 + 1)) • ω_b = 0 := by
    ext col
    have hv_col := congrFun hvM col
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hv_col
    have hreindex : ∑ idx : Fin r, v idx * M idx col =
        ∑ idx : Fin ((r - 2) + 1 + 1), v' idx *
          diffAt p (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin r) k)
            (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin r) k) f0 a) b idx) col := by
      refine Fintype.sum_equiv (finCongr hrr) _ _ fun idx ↦ ?_
      simp only [v', M, nodeTuple, Matrix.of_apply, finCongr_apply]
      rfl
    rw [hreindex, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hv_col
    simp only [Fin.snoc_last, Fin.snoc_castSucc, hf0_diff, ha_diff', hb_diff] at hv_col
    simpa [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hv_col
  have hv_b : v' (Fin.last (r - 2 + 1)) = 0 := by
    have hd := congrArg (fun x ↦ x ⬝ᵥ t₀) hsum
    simp only [add_dotProduct, sum_dotProduct, smul_dotProduct, zero_dotProduct,
      hu0, hωa0, hωb0, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add, mul_one] at hd
    exact hd
  have hv_a : v' (Fin.last (r - 2)).castSucc = 0 := by
    have hd := congrArg (fun x ↦ x ⬝ᵥ t₁) hsum
    simp only [add_dotProduct, sum_dotProduct, smul_dotProduct, zero_dotProduct,
      hu1, hωa1, hωb1, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
      mul_one] at hd
    exact hd
  rw [hv_a, hv_b, zero_smul, zero_smul, add_zero, add_zero] at hsum
  have hv_u : ∀ j : Fin (r - 2), v' j.castSucc.castSucc = 0 := by
    have hB : ∑ j : Fin (r - 2), v' j.castSucc.castSucc • B j = 0 :=
      Subtype.ext (by simpa [u] using hsum)
    exact Fintype.linearIndependent_iff.mp B.linearIndependent _ hB
  apply hv_ne
  ext idx
  have heq_idx : idx = Fin.cast hrr.symm (Fin.cast hrr idx) := by simp
  rw [heq_idx]
  change v' (Fin.cast hrr idx) = 0
  generalize Fin.cast hrr idx = idx'
  refine Fin.lastCases hv_b (fun idx'' ↦ ?_) idx'
  exact Fin.lastCases hv_a hv_u idx''

end TransversalityAndDualBasis

end PaperLib.AlgebraicGeometry
