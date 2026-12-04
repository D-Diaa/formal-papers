/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.RationalCombGeometry.Alignment
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombResultant.Involution
import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombResultant.ResultantNonzero
import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombResultant.UniversalParam
import PaperLib.AlgebraicGeometry.ModuliCurveK3.HoraceMaximalRank.Induction
import PaperLib.AlgebraicGeometry.ModuliCurveK3.RationalCombGeometry.NodeTransversality

/-!
# Generic Nodal Rational Combs via Universal Quadrics and Resultants

Constructs a generic aligned nodal rational comb `RationalComb k r s` of maximal quadric rank for
all `3 ≤ r` and `1 ≤ s` over any algebraically closed field `k` of characteristic zero, proved under
standard Lean axioms:

1. Evaluates the universal `2r + 1`-sample quadric matrix `univQuadMat` at a maximal-rank Horace
   `PreComb k r s` (`exists_preComb_maximalQuadricRank`) to extract a nonzero maximal-rank minor
   `P_quad` on the affine parameter space `CombParam r s`.
2. Intersects the nonvanishing loci of `combDistinctPoly`, `P_quad`, the spine-tooth Sylvester
   resultants `univSpineToothRes`, and the pairwise tooth-disjointness resultants
   `univToothDisjRes` to pick a single generic parameter vector `ξ`.
3. Shifts each tooth by `T_i ∈ GL₂(k)` so all `r + 2` nodes are finite, verifies exact spine-tooth
   intersections (`tooth_exact_spine_intersection`), pairwise disjoint teeth, and nodal
   transversality (`tooth_node_transverse`), and applies `exists_aligned_rationalComb`.

## Main results

* `PaperLib.AlgebraicGeometry.exists_rationalComb`: for `3 ≤ r` and `1 ≤ s` over an algebraically
  closed field of characteristic zero, there exists an aligned `RationalComb k r s` with maximal
  quadric rank, proved under standard Lean axioms.

## References

* E. Ballico and P. Ellia, *The maximal rank conjecture for non-special curves in ℙⁿ*, Math. Z.
  **196** (1987), 355–367, DOI `10.1007/bf01200358`.
* G. Farkas, *Koszul divisors on moduli spaces of curves*, Amer. J. Math. **131** (2009), no. 3,
  819–867, DOI `10.1353/ajm.0.0053`.
* I. M. Gelfand, M. M. Kapranov, and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, 1994, DOI `10.1007/978-0-8176-4771-1`.
* J. Harris, *Algebraic Geometry: A First Course*, Graduate Texts in Mathematics **133**,
  Springer, 1992, DOI `10.1007/978-1-4757-2189-8`.
* J. Harris and I. Morrison, *Moduli of Curves*, Graduate Texts in Mathematics **187**, Springer,
  1998, DOI `10.1007/b98867`.
* R. Hartshorne and A. Hirschowitz, *Smoothing algebraic space curves*, Lecture Notes in
  Mathematics **1124**, Springer, 1985, 98–131, DOI `10.1007/bfb0074998`.
* A. Hirschowitz, *Sur la postulation générique des courbes rationnelles*, Acta Math. **146**
  (1981), 209–230, DOI `10.1007/bf02392464`.
-/

public section

open scoped BigOperators Polynomial

open AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

section UniversalCombQuadrics

/-- Universal quadric evaluation matrix sampling `2r + 1` points on the spine and on each tooth. -/
private noncomputable def univQuadMat (k : Type*) [CommRing k] (r s : ℕ) :
    Matrix (Fin (2 * r + 1) ⊕ (Fin s × Fin (2 * r + 1))) (Sym2 (Fin (r + 1)))
      (MvPolynomial (CombParam r s) k) :=
  Matrix.of fun idx p ↦
    match idx with
    | Sum.inl n => quadricEvalVec (veroneseHom r 1 (MvPolynomial.C (n.val : k))) p
    | Sum.inr (i, n) =>
        quadricEvalVec ((univG k r s i).mulVec (veroneseHom r (MvPolynomial.C (n.val : k)) 1)) p

private theorem ker_univQuadMat_eval {k : Type*} [Field k] [CharZero k] {r s : ℕ}
    (ξ : CombParam r s → k) :
    LinearMap.ker ((univQuadMat k r s).map (MvPolynomial.eval ξ)).mulVecLin =
      curveQuadricKer (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) k) ⊓
        ⨅ i : Fin s, curveQuadricKer ((univG k r s i).map (MvPolynomial.eval ξ)) := by
  let pts : Fin (2 * r + 1) → k := fun n ↦ (n.val : k)
  have hpts_inj : Function.Injective pts := fun a b h ↦ Fin.ext (Nat.cast_injective h)
  have hmul : ∀ (Q : Quadric k r) (idx : Fin (2 * r + 1) ⊕ (Fin s × Fin (2 * r + 1))),
      ((univQuadMat k r s).map (MvPolynomial.eval ξ)).mulVec Q idx =
        match idx with
        | Sum.inl n => evalQuadric Q (veroneseHom r 1 (pts n))
        | Sum.inr (i, n) =>
            evalQuadric Q (((univG k r s i).map (MvPolynomial.eval ξ)).mulVec
              (veroneseHom r (pts n) 1)) := by
    intro Q idx
    rw [Matrix.mulVec, dotProduct]
    rcases idx with n | ⟨i, n⟩
    · dsimp only
      rw [evalQuadric_eq_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have h := quadricEvalVec_map (MvPolynomial.eval ξ)
        (veroneseHom r 1 (MvPolynomial.C (n.val : k))) p
      have hv : (fun d ↦ MvPolynomial.eval ξ (veroneseHom r 1 (MvPolynomial.C (n.val : k)) d)) =
          veroneseHom r 1 (pts n) := by
        ext d; simp [veroneseHom_apply, pts]
      simp only [Matrix.map_apply, univQuadMat, Matrix.of_apply, h, hv, mul_comm]
    · dsimp only
      rw [evalQuadric_eq_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have h := quadricEvalVec_map (MvPolynomial.eval ξ)
        ((univG k r s i).mulVec (veroneseHom r (MvPolynomial.C (n.val : k)) 1)) p
      have hv : (fun d ↦ MvPolynomial.eval ξ
          (((univG k r s i).mulVec (veroneseHom r (MvPolynomial.C (n.val : k)) 1)) d)) =
          ((univG k r s i).map (MvPolynomial.eval ξ)).mulVec (veroneseHom r (pts n) 1) := by
        ext d
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, veroneseHom_apply, map_sum,
          map_mul, map_pow, map_one, MvPolynomial.eval_C, pts]
      simp only [Matrix.map_apply, univQuadMat, Matrix.of_apply, h, hv, mul_comm]
  ext Q
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_inf, Submodule.mem_iInf,
    mem_curveQuadricKer, Matrix.one_mulVec]
  constructor
  · intro hQ
    have hidx : ∀ idx, ((univQuadMat k r s).map (MvPolynomial.eval ξ)).mulVec Q idx = 0 :=
      congrFun hQ
    refine ⟨fun u v ↦ ?_, fun i u v ↦ ?_⟩
    · have h := evalQuadric_curve_eq_zero_of_samples_snd 1 Q pts hpts_inj (fun n ↦ by
        have := hidx (Sum.inl n); rw [hmul] at this; simpa using this) u v
      simpa using h
    · exact evalQuadric_curve_eq_zero_of_samples ((univG k r s i).map (MvPolynomial.eval ξ)) Q
        pts hpts_inj (fun n ↦ by have := hidx (Sum.inr (i, n)); rw [hmul] at this; exact this) u v
  · rintro ⟨h0, hteeth⟩
    ext idx
    rw [hmul, Pi.zero_apply]
    rcases idx with n | ⟨i, n⟩
    · exact h0 1 (pts n)
    · exact hteeth i (pts n) 1

/-- Produces a generic parameter vector `ξ : CombParam r s → k` simultaneously achieving distinct
spine/tooth parameters, nonvanishing spine-tooth and tooth-tooth Sylvester resultants, and the
maximal quadric rank bound inherited from `exists_preComb_maximalQuadricRank`. -/
private theorem exists_generic_comb_param {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {r s : ℕ} (hr : 3 ≤ r) (hs : 1 ≤ s) :
    ∃ ξ : CombParam r s → k,
      Function.Injective (fun p : Fin s × Fin (r + 2) ↦ ξ (p.1, Sum.inl p.2)) ∧
      (∀ i : Fin s, Function.Injective (fun m : Fin (r + 1) ↦ ξ (i, Sum.inr m))) ∧
      (∀ i : Fin s,
        (sylvesterMat (r - 2)
          (polyToForm (r - 2) ((univQ1 k hr s i).map (MvPolynomial.eval ξ)))
          (polyToForm (r - 2) ((univQ2 k hr s i).map (MvPolynomial.eval ξ)))).det ≠ 0) ∧
      (∀ {i j : Fin s}, i ≠ j →
        (sylvesterMat (2 * r)
          (polyToForm (2 * r) ((univRelP1 k hr s i j).map (MvPolynomial.eval ξ)))
          (polyToForm (2 * r) ((univRelP3 k hr s i j).map (MvPolynomial.eval ξ)))).det ≠ 0) ∧
      Module.finrank k
        ↥(curveQuadricKer (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) k) ⊓
            ⨅ i : Fin s, curveQuadricKer ((univG k r s i).map (MvPolynomial.eval ξ))) ≤
        r.choose 2 - s * (r - 1) := by
  classical
  obtain ⟨C_hor, hC_hor⟩ := exists_preComb_maximalQuadricRank (k := k) (by omega : 2 ≤ r) hs
  let ξ_hor : CombParam r s → k := fun p ↦
    match p.2 with
    | Sum.inl m => C_hor.spinePt p.1 m
    | Sum.inr m => C_hor.toothParam p.1 m
  have hker_hor : LinearMap.ker ((univQuadMat k r s).map (MvPolynomial.eval ξ_hor)).mulVecLin =
      C_hor.quadricKer := by
    rw [ker_univQuadMat_eval]
    have hteeth : ∀ i : Fin s,
        curveQuadricKer ((univG k r s i).map (MvPolynomial.eval ξ_hor)) =
          curveQuadricKer (C_hor.tooth i) := by
      intro i
      obtain ⟨c, hc, hGeq⟩ := eq_smul_univG_of_hits i ξ_hor (C_hor.tooth i)
        (C_hor.tooth_det_ne_zero i) (C_hor.spinePt_injective i) (C_hor.toothParam_injective i)
        (fun m ↦ let ⟨c', _, hc'⟩ := C_hor.hits_finite i m; ⟨c', hc'⟩)
        (let ⟨c', _, hc'⟩ := C_hor.hits_inf i; ⟨c', hc'⟩)
      ext Q
      simp only [mem_curveQuadricKer, hGeq, Matrix.smul_mulVec, evalQuadric_smul]
      constructor
      · intro h u v; rw [h u v, mul_zero]
      · intro h u v; exact (mul_eq_zero.mp (h u v)).resolve_left (pow_ne_zero 2 hc)
    ext Q
    simp only [Submodule.mem_inf, Submodule.mem_iInf, PreComb.mem_quadricKer_iff, hteeth,
      mem_curveQuadricKer, Matrix.one_mulVec]
  obtain ⟨c_rk, rowIdx, colIdx, hc_rk, hdet_hor⟩ :=
    exists_submatrix_det_ne_zero ((univQuadMat k r s).map (MvPolynomial.eval ξ_hor))
  let P_quad : MvPolynomial (CombParam r s) k :=
    ((univQuadMat k r s).submatrix rowIdx colIdx).det
  have hP_quad_ne : P_quad ≠ 0 := by
    intro h0
    apply hdet_hor
    have hmap := RingHom.map_det (MvPolynomial.eval ξ_hor)
      ((univQuadMat k r s).submatrix rowIdx colIdx)
    change MvPolynomial.eval ξ_hor P_quad =
      (((univQuadMat k r s).submatrix rowIdx colIdx).map (MvPolynomial.eval ξ_hor)).det at hmap
    rw [← Matrix.submatrix_map] at hmap
    rw [h0, map_zero] at hmap
    exact hmap.symm
  let P_all : MvPolynomial (CombParam r s) k :=
    combDistinctPoly k r s * P_quad *
      (∏ i : Fin s, univSpineToothRes k hr s i) *
      (∏ p : Fin s × Fin s, if p.1 ≠ p.2 then univToothDisjRes k hr s p.1 p.2 else 1)
  have hP_all_ne : P_all ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (combDistinctPoly_ne_zero r s) hP_quad_ne) ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ univSpineToothRes_ne_zero hr i
    · refine Finset.prod_ne_zero_iff.mpr fun p _ ↦ ?_
      split_ifs with hp
      · exact univToothDisjRes_ne_zero hr hp
      · exact one_ne_zero
  obtain ⟨ξ, hξ⟩ := exists_eval_ne_zero_of_mvPoly_ne_zero hP_all_ne
  simp only [P_all, map_mul, map_prod, mul_ne_zero_iff] at hξ
  obtain ⟨⟨⟨hdist_ξ, hquad_ξ⟩, hres_st_ξ⟩, hres_tt_ξ⟩ := hξ
  obtain ⟨hsp_inj, htp_inj⟩ := combDistinctPoly_eval_injective hdist_ξ
  refine ⟨ξ, hsp_inj, htp_inj, ?_, ?_, ?_⟩
  · intro i
    have h := Finset.prod_ne_zero_iff.mp hres_st_ξ i (Finset.mem_univ i)
    rwa [eval_univSpineToothRes hr i ξ] at h
  · intro i j hij
    have h := Finset.prod_ne_zero_iff.mp hres_tt_ξ (i, j) (Finset.mem_univ _)
    simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte] at h
    rwa [eval_univToothDisjRes hr i j ξ] at h
  · rw [← ker_univQuadMat_eval ξ]
    have hdetξ :
        (((univQuadMat k r s).map (MvPolynomial.eval ξ)).submatrix rowIdx colIdx).det ≠ 0 := by
      have hmap := RingHom.map_det (MvPolynomial.eval ξ)
        ((univQuadMat k r s).submatrix rowIdx colIdx)
      change MvPolynomial.eval ξ P_quad =
        (((univQuadMat k r s).submatrix rowIdx colIdx).map (MvPolynomial.eval ξ)).det at hmap
      rw [← Matrix.submatrix_map] at hmap
      rwa [← hmap]
    have hle := finrank_ker_le_of_submatrix_det_ne_zero
      ((univQuadMat k r s).map (MvPolynomial.eval ξ)) rowIdx colIdx hdetξ
    have hbound : Module.finrank k C_hor.quadricKer ≤ Fintype.card (Sym2 (Fin (r + 1))) := by
      rw [← Module.finrank_pi (R := k)]; exact Submodule.finrank_le _
    rw [hker_hor] at hc_rk
    rw [hc_rk, Nat.sub_sub_self hbound] at hle
    exact hle.trans hC_hor

/-- Homogeneous factorization of `q1Val` and `q2Val` along the evaluated universal tooth `G i`,
together with non-vanishing of the residual binary forms from the spine-tooth Sylvester
resultant. -/
private theorem generic_tooth_quadric_factorization {k : Type*} [Field k] {r s : ℕ}
    (hr : 3 ≤ r) (ξ : CombParam r s → k) (i : Fin s)
    (hG_inf : ((univG k r s i).map (MvPolynomial.eval ξ)).mulVec (veroneseHom r 1 0) =
      ((univE k r s i).map (MvPolynomial.eval ξ)).det •
        veroneseHom r 1 (ξ (i, Sum.inl (Fin.last (r + 1)))))
    (hres_i : (sylvesterMat (r - 2)
      (polyToForm (r - 2) ((univQ1 k hr s i).map (MvPolynomial.eval ξ)))
      (polyToForm (r - 2) ((univQ2 k hr s i).map (MvPolynomial.eval ξ)))).det ≠ 0) :
    let G_i := (univG k r s i).map (MvPolynomial.eval ξ)
    let Q1ξ := (univQ1 k hr s i).map (MvPolynomial.eval ξ)
    let Q2ξ := (univQ2 k hr s i).map (MvPolynomial.eval ξ)
    (∀ u v : k,
      q1Val hr (G_i.mulVec (veroneseHom r u v)) =
        v * (∏ l : Fin (r + 1), (u - ξ (i, Sum.inr l) * v)) *
          evalBinaryForm (r - 2) (polyToForm (r - 2) Q1ξ) u v) ∧
    (∀ u v : k,
      q2Val hr (G_i.mulVec (veroneseHom r u v)) =
        v * (∏ l : Fin (r + 1), (u - ξ (i, Sum.inr l) * v)) *
          evalBinaryForm (r - 2) (polyToForm (r - 2) Q2ξ) u v) ∧
    (∀ u v : k, (u ≠ 0 ∨ v ≠ 0) →
      evalBinaryForm (r - 2) (polyToForm (r - 2) Q1ξ) u v ≠ 0 ∨
        evalBinaryForm (r - 2) (polyToForm (r - 2) Q2ξ) u v ≠ 0) := by
  intro G_i Q1ξ Q2ξ
  obtain ⟨hdiv1, hdeg1⟩ := univ_div_exact (k := k) i (q1Quadric k hr) (q1Quadric_vanishes k hr)
  obtain ⟨hdiv2, hdeg2⟩ := univ_div_exact (k := k) i (q2Quadric k hr) (q2Quadric_vanishes k hr)
  change univP1 k hr s i = univL k r s i * univQ1 k hr s i at hdiv1
  change univP2 k hr s i = univL k r s i * univQ2 k hr s i at hdiv2
  have hdeg1ξ : Q1ξ.natDegree ≤ r - 2 := Polynomial.natDegree_map_le.trans hdeg1
  have hdeg2ξ : Q2ξ.natDegree ≤ r - 2 := Polynomial.natDegree_map_le.trans hdeg2
  have hdiv1ξ : (univP1 k hr s i).map (MvPolynomial.eval ξ) =
      (univL k r s i).map (MvPolynomial.eval ξ) * Q1ξ := by
    rw [hdiv1, Polynomial.map_mul]
  have hdiv2ξ : (univP2 k hr s i).map (MvPolynomial.eval ξ) =
      (univL k r s i).map (MvPolynomial.eval ξ) * Q2ξ := by
    rw [hdiv2, Polynomial.map_mul]
  have hhom_gen : ∀ (q : (Fin (r + 1) → k) → k) (P Q : k[X]),
      (∀ c v, q (c • v) = c ^ 2 * q v) →
      (q (G_i.mulVec (veroneseHom r 1 0)) = 0) →
      (∀ t : k, P.eval t = q (G_i.mulVec (veroneseHom r t 1))) →
      (P = (univL k r s i).map (MvPolynomial.eval ξ) * Q) →
      Q.natDegree ≤ r - 2 →
      ∀ u v : k, q (G_i.mulVec (veroneseHom r u v)) =
        v * (∏ l : Fin (r + 1), (u - ξ (i, Sum.inr l) * v)) *
          evalBinaryForm (r - 2) (polyToForm (r - 2) Q) u v := by
    intro q P Q hhom hinf0 hevP hPQ hdegQ u v
    by_cases hv : v = 0
    · subst hv
      have hv0 : veroneseHom r u 0 = u ^ r • veroneseHom r 1 0 := by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, veroneseHom_apply]
        by_cases hj : j.val = 0
        · simp [hj]
        · simp [zero_pow hj]
      rw [hv0, Matrix.mulVec_smul, hhom, hinf0, mul_zero, zero_mul, zero_mul]
    · have hscaleR : veroneseHom r u v = v ^ r • veroneseHom r (u / v) 1 := by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, veroneseHom_apply, one_pow, mul_one,
          div_pow]
        have hpow : v ^ r = v ^ (r - j.val) * v ^ j.val := by
          rw [← pow_add, show r - j.val + j.val = r by have := j.isLt; omega]
        rw [hpow]; field_simp [hv]
      have hscaleQ : evalBinaryForm (r - 2) (polyToForm (r - 2) Q) u v =
          v ^ (r - 2) * Q.eval (u / v) := by
        have hsc : veroneseHom (r - 2) u v = v ^ (r - 2) • veroneseHom (r - 2) (u / v) 1 := by
          ext j; simp only [Pi.smul_apply, smul_eq_mul, veroneseHom_apply, one_pow, mul_one,
            div_pow]
          have hpow : v ^ (r - 2) = v ^ (r - 2 - j.val) * v ^ j.val := by
            rw [← pow_add, show r - 2 - j.val + j.val = r - 2 by have := j.isLt; omega]
          rw [hpow]; field_simp [hv]
        change (polyToForm (r - 2) Q) ⬝ᵥ veroneseHom (r - 2) u v = _
        rw [hsc, dotProduct_smul, smul_eq_mul]
        change v ^ (r - 2) * evalBinaryForm (r - 2) (polyToForm (r - 2) Q) (u / v) 1 = _
        rw [evalBinaryForm_polyToForm (r - 2) Q hdegQ (u / v)]
      have hprodL : ∏ l : Fin (r + 1), (u - ξ (i, Sum.inr l) * v) =
          v ^ (r + 1) * ((univL k r s i).map (MvPolynomial.eval ξ)).eval (u / v) := by
        rw [univL_map_eval, Polynomial.eval_prod]
        have hcard : v ^ (r + 1) = ∏ _l : Fin (r + 1), v := by simp
        rw [hcard, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        field_simp [hv]
      rw [hscaleR, Matrix.mulVec_smul, hhom, ← hevP (u / v), hPQ, Polynomial.eval_mul,
        hscaleQ, hprodL, ← pow_mul, mul_comm r 2]
      have hpow2r : v ^ (2 * r) = v * v ^ (r + 1) * v ^ (r - 2) := by
        rw [← pow_succ', ← pow_add, show r + 1 + 1 + (r - 2) = 2 * r by omega]
      rw [hpow2r]; ring
  have hevP1 : ∀ t : k, ((univP1 k hr s i).map (MvPolynomial.eval ξ)).eval t =
      q1Val hr (G_i.mulVec (veroneseHom r t 1)) := fun t ↦ by
    rw [univP1_map_eval]
    have h := q1Val_map (Polynomial.evalRingHom t) hr
      ((G_i.map Polynomial.C).mulVec (veroneseHom r Polynomial.X 1))
    have hev := eval_map_C_mulVec_veronese G_i t
    simpa only [Polynomial.coe_evalRingHom] using h.trans (congrArg (q1Val hr) hev)
  have hevP2 : ∀ t : k, ((univP2 k hr s i).map (MvPolynomial.eval ξ)).eval t =
      q2Val hr (G_i.mulVec (veroneseHom r t 1)) := fun t ↦ by
    rw [univP2_map_eval]
    have h := q2Val_map (Polynomial.evalRingHom t) hr
      ((G_i.map Polynomial.C).mulVec (veroneseHom r Polynomial.X 1))
    have hev := eval_map_C_mulVec_veronese G_i t
    simpa only [Polynomial.coe_evalRingHom] using h.trans (congrArg (q2Val hr) hev)
  refine ⟨hhom_gen (q1Val hr) _ Q1ξ (q1Val_smul hr)
      (by rw [hG_inf, q1Val_smul, q1Val_veronese, mul_zero])
      hevP1 hdiv1ξ hdeg1ξ,
    hhom_gen (q2Val hr) _ Q2ξ (q2Val_smul hr)
      (by rw [hG_inf, q2Val_smul, q2Val_veronese, mul_zero])
      hevP2 hdiv2ξ hdeg2ξ,
    fun u v huv ↦ by
      by_contra h
      push Not at h
      exact no_common_zero_of_sylvesterMat_det_ne_zero (by omega : 1 ≤ r - 2) _ _ hres_i
        u v huv h.1 h.2⟩

/-- Pairwise disjointness of shifted generic teeth `G i * T_i` and `G j * T_j` (`i ≠ j`) from
nonvanishing of the tooth-disjointness Sylvester resultant. -/
private theorem generic_teeth_disjoint {k : Type*} [Field k] {r s : ℕ}
    (hr : 3 ≤ r) (ξ : CombParam r s → k)
    (cShift : Fin s → k) (Tmat : Fin s → Matrix (Fin (r + 1)) (Fin (r + 1)) k)
    (hTmat_vec : ∀ (i : Fin s) (u v : k),
      (Tmat i).mulVec (veroneseHom r u v) = veroneseHom r (u + cShift i * v) v)
    {i j : Fin s}
    (hdet_ij : (sylvesterMat (2 * r)
      (polyToForm (2 * r) ((univRelP1 k hr s i j).map (MvPolynomial.eval ξ)))
      (polyToForm (2 * r) ((univRelP3 k hr s i j).map (MvPolynomial.eval ξ)))).det ≠ 0)
    (u₁ v₁ u₂ v₂ c : k) (huv₂ : u₂ ≠ 0 ∨ v₂ ≠ 0) (hc : c ≠ 0) :
    ((univG k r s i).map (MvPolynomial.eval ξ) * Tmat i).mulVec (veroneseHom r u₁ v₁) ≠
      c • ((univG k r s j).map (MvPolynomial.eval ξ) * Tmat j).mulVec (veroneseHom r u₂ v₂) := by
  intro heq
  let Gi := (univG k r s i).map (MvPolynomial.eval ξ)
  let Gj := (univG k r s j).map (MvPolynomial.eval ξ)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hTmat_vec i, hTmat_vec j] at heq
  let u₂' := u₂ + cShift j * v₂
  have huv₂' : u₂' ≠ 0 ∨ v₂ ≠ 0 := by
    rcases huv₂ with hu₂ | hv₂
    · by_cases hv : v₂ = 0
      · exact Or.inl (by simp [u₂', hv, hu₂])
      · exact Or.inr hv
    · exact Or.inr hv₂
  let Hξ := (univRelMat k r s i j).map (MvPolynomial.eval ξ)
  have hH_eq : Hξ = Gi.adjugate * Gj := eval_univRelMat i j ξ
  have hmul_adj := congrArg Gi.adjugate.mulVec heq
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hH_eq] at hmul_adj
  have hq1_0 : q1Val hr (Hξ.mulVec (veroneseHom r u₂' v₂)) = 0 := by
    have h1 := congrArg (q1Val hr) hmul_adj
    rw [q1Val_smul, q1Val_veronese, mul_zero, q1Val_smul] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero 2 hc)
  have hq3_0 : q3Val hr (Hξ.mulVec (veroneseHom r u₂' v₂)) = 0 := by
    have h3 := congrArg (q3Val hr) hmul_adj
    rw [q3Val_smul, q3Val_veronese, mul_zero, q3Val_smul] at h3
    exact (mul_eq_zero.mp h3.symm).resolve_left (pow_ne_zero 2 hc)
  obtain ⟨hbf1, hbf3⟩ := evalBinaryForm_univRel_eq hr i j ξ u₂' v₂
  exact no_common_zero_of_sylvesterMat_det_ne_zero (by omega : 1 ≤ 2 * r) _ _ hdet_ij
    u₂' v₂ huv₂' (by rw [hbf1]; exact hq1_0) (by rw [hbf3]; exact hq3_0)

/-- **Existence of generic aligned nodal rational combs** (`3 ≤ r`, `1 ≤ s`): produces a
`RationalComb k r s` (satisfying the truncated maximal quadric rank bound
`finrank ≤ r.choose 2 - s * (r - 1)`, i.e. `max(0, C(r, 2) - s * (r - 1))`) over any
algebraically closed field of characteristic zero. -/
theorem exists_rationalComb {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {r s : ℕ} (hr : 3 ≤ r) (hs : 1 ≤ s) :
    Nonempty (RationalComb k r s) := by
  classical
  obtain ⟨ξ, hsp_inj, htp_inj, hres_st_ξ, hres_tt_ξ, hker_ξ⟩ :=
    exists_generic_comb_param (k := k) hr hs
  let G : Fin s → Matrix (Fin (r + 1)) (Fin (r + 1)) k :=
    fun i ↦ (univG k r s i).map (MvPolynomial.eval ξ)
  have hG_props : ∀ i : Fin s,
      ((univE k r s i).map (MvPolynomial.eval ξ)).det ≠ 0 ∧
      (∀ m, MvPolynomial.eval ξ (univW k r s i m) ≠ 0) ∧
      (G i).det ≠ 0 ∧
      (∀ m : Fin (r + 1), ∃ c : k, c ≠ 0 ∧
        (G i).mulVec (veroneseHom r (ξ (i, Sum.inr m)) 1) =
          c • veroneseHom r 1 (ξ (i, Sum.inl m.castSucc))) ∧
      ((G i).mulVec (veroneseHom r 1 0) =
        ((univE k r s i).map (MvPolynomial.eval ξ)).det •
          veroneseHom r 1 (ξ (i, Sum.inl (Fin.last (r + 1))))) := fun i ↦
    univG_eval_props i ξ (fun a b h ↦ (Prod.ext_iff.mp (@hsp_inj (i, a) (i, b) h)).2) (htp_inj i)
  -- Reparametrize each tooth by `T_i = !![1, c_i; 0, 1]` so all `r + 2` nodes are finite.
  have hc_exists : ∀ i : Fin s,
      ∃ c : k, ∀ m : Fin (r + 1), ξ (i, Sum.inr m) ≠ c := fun i ↦ by
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
      (Finset.univ.image fun m : Fin (r + 1) ↦ ξ (i, Sum.inr m))
    exact ⟨c, fun m h ↦ hc (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, h⟩)⟩
  let cShift : Fin s → k := fun i ↦ (hc_exists i).choose
  have hcShift : ∀ (i : Fin s) (m : Fin (r + 1)),
      ξ (i, Sum.inr m) - cShift i ≠ 0 := fun i m ↦
    sub_ne_zero.mpr ((hc_exists i).choose_spec m)
  let Tmat : Fin s → Matrix (Fin (r + 1)) (Fin (r + 1)) k :=
    fun i ↦ symPowMat r !![(1 : k), cShift i; 0, 1]
  have hTmat_det : ∀ i, (Tmat i).det ≠ 0 := fun i ↦
    symPowMat_det_ne_zero r _ (by simp [Matrix.det_fin_two])
  let comp0 : Fin (s + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) k :=
    Fin.cons 1 (fun i ↦ G i * Tmat i)
  have hcomp0_det : ∀ α, (comp0 α).det ≠ 0 := fun α ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) α
    · simp [comp0]
    · simp only [comp0, Fin.cons_succ, Matrix.det_mul]
      exact mul_ne_zero (hG_props i).2.2.1 (hTmat_det i)
  let spinePt0 : Fin s → Fin (r + 2) → k := fun i m ↦ ξ (i, Sum.inl m)
  let toothPt0 : Fin s → Fin (r + 2) → k := fun i m ↦
    Fin.lastCases (0 : k) (fun l ↦ (ξ (i, Sum.inr l) - cShift i)⁻¹) m
  have htoothPt0_inj : ∀ i, Function.Injective (toothPt0 i) := fun i a b hab ↦ by
    revert hab
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a
    · refine Fin.lastCases (fun _ ↦ rfl) (fun b' h ↦ ?_) b
      simp only [toothPt0, Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact absurd h.symm (inv_ne_zero (hcShift i b'))
    · refine Fin.lastCases (fun h ↦ ?_) (fun b' h ↦ ?_) b
      · simp only [toothPt0, Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd h (inv_ne_zero (hcShift i a'))
      · simp only [toothPt0, Fin.lastCases_castSucc] at h
        have h1 := inv_injective h
        exact congrArg Fin.castSucc (htp_inj i (sub_left_inj.mp h1))
  have hTmat_vec : ∀ (i : Fin s) (u v : k),
      (Tmat i).mulVec (veroneseHom r u v) = veroneseHom r (u + cShift i * v) v := fun i u v ↦ by
    simpa [Tmat] using symPowMat_mulVec_veroneseHom r !![(1 : k), cShift i; 0, 1] u v
  have hhits0 : ∀ (i : Fin s) (m : Fin (r + 2)), ∃ c : k, c ≠ 0 ∧
      (comp0 i.succ).mulVec (veroneseHom r 1 (toothPt0 i m)) =
        c • (comp0 0).mulVec (veroneseHom r 1 (spinePt0 i m)) := fun i m ↦ by
    simp only [comp0, Fin.cons_succ, Fin.cons_zero, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      hTmat_vec]
    refine Fin.lastCases ?_ (fun l ↦ ?_) m
    · simp only [toothPt0, Fin.lastCases_last, mul_zero, add_zero, spinePt0]
      exact ⟨((univE k r s i).map (MvPolynomial.eval ξ)).det,
        (hG_props i).1, (hG_props i).2.2.2.2⟩
    · simp only [toothPt0, Fin.lastCases_castSucc, spinePt0]
      let z := (ξ (i, Sum.inr l) - cShift i)⁻¹
      have hz : z ≠ 0 := inv_ne_zero (hcShift i l)
      have h1z : 1 + cShift i * z = ξ (i, Sum.inr l) * z := by
        dsimp only [z]; field_simp [hcShift i l]; ring
      have hv : veroneseHom r (1 + cShift i * z) z =
          z ^ r • veroneseHom r (ξ (i, Sum.inr l)) 1 := by
        rw [h1z]
        ext d
        simp only [Pi.smul_apply, smul_eq_mul, veroneseHom_apply, one_pow, mul_one, mul_pow]
        rw [mul_assoc, ← pow_add, show r - d.val + d.val = r by have := d.isLt; omega, mul_comm]
      obtain ⟨c, hc, hce⟩ := (hG_props i).2.2.2.1 l
      exact ⟨z ^ r * c, mul_ne_zero (pow_ne_zero r hz) hc, by
        rw [hv, Matrix.mulVec_smul, hce, smul_smul]⟩
  have hker0_eq : (⨅ α : Fin (s + 1), curveQuadricKer (comp0 α)) =
      curveQuadricKer (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) k) ⊓
        ⨅ i : Fin s, curveQuadricKer (G i) := by
    have hsplit : (⨅ α : Fin (s + 1), curveQuadricKer (comp0 α)) =
        curveQuadricKer (comp0 0) ⊓ ⨅ i : Fin s, curveQuadricKer (comp0 i.succ) := by
      ext Q
      simp only [Submodule.mem_inf, Submodule.mem_iInf, Fin.forall_fin_succ]
    rw [hsplit]
    simp only [comp0, Fin.cons_zero, Fin.cons_succ]
    congr 1
    refine iInf_congr fun i ↦ ?_
    ext Q
    simp only [mem_curveQuadricKer]
    constructor
    · intro h u v
      have h' := h (u - cShift i * v) v
      rw [← Matrix.mulVec_mulVec, hTmat_vec] at h'
      simpa [sub_add_cancel] using h'
    · intro h u v
      rw [← Matrix.mulVec_mulVec, hTmat_vec]
      exact h (u + cShift i * v) v
  suffices h : ∃ (A : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (C : RationalComb k r s),
      A.det ≠ 0 ∧ (∀ α, C.comp α = A * comp0 α) ∧
        C.spinePt = spinePt0 ∧ C.toothPt = toothPt0 by
    obtain ⟨_, C, _⟩ := h
    exact ⟨C⟩
  refine exists_aligned_rationalComb (by omega : 2 ≤ r) comp0 hcomp0_det spinePt0 hsp_inj
    toothPt0 htoothPt0_inj hhits0 ?_ ?_ ?_ (by rw [hker0_eq]; exact hker_ξ)
  · intro i u₀ v₀ u₁ v₁ _ huv₁ c hc heq
    simp only [comp0, Fin.cons_succ, Fin.cons_zero, Matrix.one_mulVec] at heq
    obtain ⟨hf1, hf2, hncz⟩ := generic_tooth_quadric_factorization hr ξ i
      (hG_props i).2.2.2.2 (hres_st_ξ i)
    exact tooth_exact_spine_intersection hr (G i) (Tmat i) (cShift i)
      (fun l ↦ ξ (i, Sum.inr l)) (spinePt0 i) (hcShift i) (hTmat_vec i)
      (hG_props i).2.2.2.1 ⟨_, (hG_props i).1, (hG_props i).2.2.2.2⟩
      (evalBinaryForm (r - 2) (polyToForm (r - 2) ((univQ1 k hr s i).map (MvPolynomial.eval ξ))))
      (evalBinaryForm (r - 2) (polyToForm (r - 2) ((univQ2 k hr s i).map (MvPolynomial.eval ξ))))
      (fun u v ↦ by simpa [q1Val_def] using hf1 u v)
      (fun u v ↦ by simpa [q2Val_def] using hf2 u v)
      hncz u₀ v₀ u₁ v₁ huv₁ c hc heq
  · intro i j hij u₁ v₁ u₂ v₂ c _ huv₂ hc
    simp only [comp0, Fin.cons_succ]
    exact generic_teeth_disjoint hr ξ cShift Tmat hTmat_vec (hres_tt_ξ hij) u₁ v₁ u₂ v₂ c huv₂ hc
  · intro i m₀
    simp only [comp0, Fin.cons_zero, Fin.cons_succ, Matrix.one_mulVec]
    obtain ⟨hf1, hf2, hncz⟩ := generic_tooth_quadric_factorization hr ξ i
      (hG_props i).2.2.2.2 (hres_st_ξ i)
    let Q1ξ := (univQ1 k hr s i).map (MvPolynomial.eval ξ)
    let Q2ξ := (univQ2 k hr s i).map (MvPolynomial.eval ξ)
    let R1poly : k[X] :=
      evalBinaryForm (r - 2) (fun j ↦ Polynomial.C (polyToForm (r - 2) Q1ξ j))
        (1 + Polynomial.C (cShift i) * Polynomial.X) Polynomial.X
    let R2poly : k[X] :=
      evalBinaryForm (r - 2) (fun j ↦ Polynomial.C (polyToForm (r - 2) Q2ξ j))
        (1 + Polynomial.C (cShift i) * Polynomial.X) Polynomial.X
    have hR1_ev : ∀ z : k, R1poly.eval z =
        evalBinaryForm (r - 2) (polyToForm (r - 2) Q1ξ) (1 + cShift i * z) z := fun z ↦ by
      have h := evalBinaryForm_map (Polynomial.evalRingHom z) (r - 2)
        (fun j ↦ Polynomial.C (polyToForm (r - 2) Q1ξ j))
        (1 + Polynomial.C (cShift i) * Polynomial.X) Polynomial.X
      simpa [R1poly] using h
    have hR2_ev : ∀ z : k, R2poly.eval z =
        evalBinaryForm (r - 2) (polyToForm (r - 2) Q2ξ) (1 + cShift i * z) z := fun z ↦ by
      have h := evalBinaryForm_map (Polynomial.evalRingHom z) (r - 2)
        (fun j ↦ Polynomial.C (polyToForm (r - 2) Q2ξ j))
        (1 + Polynomial.C (cShift i) * Polynomial.X) Polynomial.X
      simpa [R2poly] using h
    have huv0 : 1 + cShift i * toothPt0 i m₀ ≠ 0 ∨ toothPt0 i m₀ ≠ 0 := by
      by_cases hz : toothPt0 i m₀ = 0
      · exact Or.inl (by simp [hz])
      · exact Or.inr hz
    exact tooth_node_transverse hr (G i) (Tmat i) (cShift i)
      (fun l ↦ ξ (i, Sum.inr l)) (spinePt0 i) (hcShift i) (htoothPt0_inj i) (hTmat_vec i) m₀
      (by simpa [comp0] using hhits0 i m₀) R1poly R2poly
      (fun z ↦ by rw [hR1_ev z]; simpa [q1Val_def] using hf1 (1 + cShift i * z) z)
      (fun z ↦ by rw [hR2_ev z]; simpa [q2Val_def] using hf2 (1 + cShift i * z) z)
      (by rw [hR1_ev, hR2_ev]; exact hncz (1 + cShift i * toothPt0 i m₀) (toothPt0 i m₀) huv0)

end UniversalCombQuadrics

end PaperLib.AlgebraicGeometry
