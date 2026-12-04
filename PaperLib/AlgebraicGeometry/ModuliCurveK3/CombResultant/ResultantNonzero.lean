/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombResultant.Involution
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombResultant.UniversalParam
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.SylvesterResultant

/-!
# Universal Spine-Tooth and Tooth-Disjointness Sylvester Resultants

Converts univariate quotient and relative polynomials into binary homogeneous forms via
`PaperLib.AlgebraicGeometry.polyToForm`, instantiates the universal pullback and quotient
polynomials `PaperLib.AlgebraicGeometry.univP1`, `PaperLib.AlgebraicGeometry.univP2`,
`PaperLib.AlgebraicGeometry.univQ1`, and `PaperLib.AlgebraicGeometry.univQ2` from `univP`/`univQ`
at the Veronese quadrics `PaperLib.AlgebraicGeometry.q1Quadric` and
`PaperLib.AlgebraicGeometry.q2Quadric`, defines the universal spine-tooth resultant
`PaperLib.AlgebraicGeometry.univSpineToothRes` and pairwise tooth-disjointness resultant
`PaperLib.AlgebraicGeometry.univToothDisjRes`, establishes their specialization and homogenization
identities, and proves both resultants are nonzero under standard Lean axioms via the involution
witness `Π` and the anti-diagonal witness `S * M₂ * Π`.

## Main definitions

* `PaperLib.AlgebraicGeometry.polyToForm`: conversion of univariate polynomials to degree-`D`
  binary homogeneous form coefficient vectors.
* `PaperLib.AlgebraicGeometry.q1Quadric`, `PaperLib.AlgebraicGeometry.q2Quadric`:
  Veronese-vanishing quadrics `v₀ v₂ - v₁²` and `v₀ vᵣ - v₁ v_{r-1}` as elements of
  `Quadric R r`.
* `PaperLib.AlgebraicGeometry.univP1`, `PaperLib.AlgebraicGeometry.univP2`,
  `PaperLib.AlgebraicGeometry.univQ1`, `PaperLib.AlgebraicGeometry.univQ2`: specialized universal
  pullback and quotient polynomials at `q1Quadric` and `q2Quadric`.
* `PaperLib.AlgebraicGeometry.univSpineToothRes`: universal spine-tooth Sylvester resultant.
* `PaperLib.AlgebraicGeometry.univRelMat`, `PaperLib.AlgebraicGeometry.univRelP1`,
  `PaperLib.AlgebraicGeometry.univRelP3`, `PaperLib.AlgebraicGeometry.univToothDisjRes`:
  universal relative tooth matrix, quadratic pullbacks, and pairwise disjointness resultant.

## Main results

* `PaperLib.AlgebraicGeometry.polyToForm_zero`, `PaperLib.AlgebraicGeometry.polyToForm_map`,
  `PaperLib.AlgebraicGeometry.evalBinaryForm_polyToForm`: zero, ring-homomorphism, and
  dehomogenization identities for `polyToForm` (with a private quadratic witness on `ℤ[X]`).
* `PaperLib.AlgebraicGeometry.evalQuadric_q1Quadric`,
  `PaperLib.AlgebraicGeometry.evalQuadric_q2Quadric`, `PaperLib.AlgebraicGeometry.q1Quadric_map`,
  `PaperLib.AlgebraicGeometry.q2Quadric_map`, `PaperLib.AlgebraicGeometry.q1Quadric_vanishes`,
  `PaperLib.AlgebraicGeometry.q2Quadric_vanishes`: evaluation, base-change, and
  Veronese-vanishing lemmas for `q1Quadric` and `q2Quadric`.
* `PaperLib.AlgebraicGeometry.univQ1_def`, `PaperLib.AlgebraicGeometry.univQ2_def`,
  `PaperLib.AlgebraicGeometry.univP1_map_eval`, `PaperLib.AlgebraicGeometry.univP2_map_eval`:
  definitional division identities and parameter specialization formulas.
* `PaperLib.AlgebraicGeometry.eval_univSpineToothRes`,
  `PaperLib.AlgebraicGeometry.univSpineToothRes_ne_zero`: specialization formula and nonvanishing
  of `univSpineToothRes` via the involution tooth `Π`.
* `PaperLib.AlgebraicGeometry.quadDiff_coeff_two_mul`,
  `PaperLib.AlgebraicGeometry.evalBinaryForm_quadric_eq`,
  `PaperLib.AlgebraicGeometry.eval_univToothDisjRes`, `PaperLib.AlgebraicGeometry.eval_univRelMat`,
  `PaperLib.AlgebraicGeometry.evalBinaryForm_univRel_eq`,
  `PaperLib.AlgebraicGeometry.univToothDisjRes_ne_zero`: leading-coefficient and homogenization
  identities and nonvanishing of `univToothDisjRes` for `i ≠ j`.

## References

* I. M. Gelfand, M. M. Kapranov, and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, 1994, DOI `10.1007/978-0-8176-4771-1`.
* J. Harris, *Algebraic Geometry: A First Course*, Graduate Texts in Mathematics 133, Springer,
  1992, DOI `10.1007/978-1-4757-2189-8`.
* S. Lang, *Algebra*, Graduate Texts in Mathematics 211, Springer, 2002,
  DOI `10.1007/978-1-4613-0041-0`.
-/

public section

open scoped BigOperators Polynomial

open AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

section ResultantNonzero

/-- Binary degree-`D` form coefficients extracted from a univariate polynomial `Q`. -/
noncomputable def polyToForm {R : Type*} [CommSemiring R] (D : ℕ) (Q : R[X]) :
    Fin (D + 1) → R :=
  fun j ↦ Q.coeff (D - j.val)

/-- The binary form associated to the zero polynomial is zero. -/
@[simp]
theorem polyToForm_zero {R : Type*} [CommSemiring R] (D : ℕ) :
    polyToForm D (0 : R[X]) = 0 := by
  ext j; simp [polyToForm]

/-- Ring-homomorphism compatibility of `polyToForm`. -/
theorem polyToForm_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (D : ℕ) (Q : R[X]) :
    (fun j ↦ φ (polyToForm D Q j)) = polyToForm D (Q.map φ) := by
  ext j; simp [polyToForm]

/-- Dehomogenizing `polyToForm D Q` at `(t, 1)` recovers `Q.eval t` when `Q.natDegree ≤ D`. -/
theorem evalBinaryForm_polyToForm {R : Type*} [CommSemiring R] (D : ℕ) (Q : R[X])
    (hdeg : Q.natDegree ≤ D) (t : R) :
    evalBinaryForm D (polyToForm D Q) t 1 = Q.eval t := by
  change (polyToForm D Q) ⬝ᵥ veroneseHom D t 1 = Q.eval t
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), ← Fin.sum_univ_eq_sum_range]
  rw [dotProduct]
  refine Fintype.sum_equiv (Fin.revPerm) _ _ fun j ↦ ?_
  simp only [polyToForm, veroneseHom_apply, one_pow, mul_one, Fin.revPerm_apply, Fin.val_rev]
  have hlt := j.isLt
  have hidx : D.succ - (j.val + 1) = D - j.val := by omega
  rw [hidx]

/-- Concrete non-vacuity witness on `ℤ[X]`: `polyToForm 2 (X ^ 2 + 1)` is nonzero and evaluates
to `5` at `(2, 1)`. -/
private theorem polyToForm_quadratic_witness :
    polyToForm 2 (Polynomial.X ^ 2 + 1 : ℤ[X]) ≠ 0 ∧
    evalBinaryForm 2 (polyToForm 2 (Polynomial.X ^ 2 + 1 : ℤ[X])) 2 1 = 5 := by
  have hdeg : (Polynomial.X ^ 2 + 1 : ℤ[X]).natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans (by simp)
  have hev : evalBinaryForm 2 (polyToForm 2 (Polynomial.X ^ 2 + 1 : ℤ[X])) 2 1 = 5 := by
    rw [evalBinaryForm_polyToForm 2 _ hdeg 2]
    norm_num
  refine ⟨fun h0 ↦ ?_, hev⟩
  have h0' := congrFun h0 0
  simp [polyToForm, Polynomial.coeff_one] at h0'

/-- Quadric `q₁(v) = v₀ v₂ - v₁²` represented as a `Quadric R r` (`r ≥ 3`). -/
noncomputable def q1Quadric (R : Type*) [CommRing R] {r : ℕ} (hr : 3 ≤ r) : Quadric R r :=
  Pi.single s(⟨0, by omega⟩, ⟨2, by omega⟩) 1 - Pi.single s(⟨1, by omega⟩, ⟨1, by omega⟩) 1

/-- Quadric `q₂(v) = v₀ vᵣ - v₁ v_{r-1}` represented as a `Quadric R r` (`r ≥ 3`). -/
noncomputable def q2Quadric (R : Type*) [CommRing R] {r : ℕ} (hr : 3 ≤ r) : Quadric R r :=
  Pi.single s(⟨0, by omega⟩, ⟨r, by omega⟩) 1 - Pi.single s(⟨1, by omega⟩, ⟨r - 1, by omega⟩) 1

/-- Evaluating `q1Quadric R hr` on a vector `v` equals `q1Val hr v`. -/
theorem evalQuadric_q1Quadric {R : Type*} [CommRing R] {r : ℕ} (hr : 3 ≤ r)
    (v : Fin (r + 1) → R) :
    evalQuadric (q1Quadric R hr) v = q1Val hr v := by
  simp only [evalQuadric_def, q1Quadric, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hterm : ∀ a : Sym2 (Fin (r + 1)),
      ∑ p : Sym2 (Fin (r + 1)), (Pi.single a (1 : R) : Quadric R r) p * quadricEvalVec v p =
        quadricEvalVec v a := fun a ↦ by
    rw [Finset.sum_eq_single a]
    · simp only [Pi.single_eq_same, one_mul]
    · intro b _ hba
      simp only [Pi.single_eq_of_ne hba, zero_mul]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [hterm, hterm, quadricEvalVec_mk, quadricEvalVec_mk, ← sq, q1Val_def]

/-- Evaluating `q2Quadric R hr` on a vector `v` equals `q2Val hr v`. -/
theorem evalQuadric_q2Quadric {R : Type*} [CommRing R] {r : ℕ} (hr : 3 ≤ r)
    (v : Fin (r + 1) → R) :
    evalQuadric (q2Quadric R hr) v = q2Val hr v := by
  simp only [evalQuadric_def, q2Quadric, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hterm : ∀ a : Sym2 (Fin (r + 1)),
      ∑ p : Sym2 (Fin (r + 1)), (Pi.single a (1 : R) : Quadric R r) p * quadricEvalVec v p =
        quadricEvalVec v a := fun a ↦ by
    rw [Finset.sum_eq_single a]
    · simp only [Pi.single_eq_same, one_mul]
    · intro b _ hba
      simp only [Pi.single_eq_of_ne hba, zero_mul]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [hterm, hterm, quadricEvalVec_mk, quadricEvalVec_mk, q2Val_def]

/-- Ring-homomorphism compatibility of `q1Quadric`. -/
theorem q1Quadric_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {r : ℕ}
    (hr : 3 ≤ r) :
    (fun p ↦ φ (q1Quadric R hr p)) = q1Quadric S hr := by
  ext p
  simp only [q1Quadric, Pi.sub_apply, map_sub, Pi.single_apply, apply_ite φ, map_one, map_zero]

/-- Ring-homomorphism compatibility of `q2Quadric`. -/
theorem q2Quadric_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {r : ℕ}
    (hr : 3 ≤ r) :
    (fun p ↦ φ (q2Quadric R hr p)) = q2Quadric S hr := by
  ext p
  simp only [q2Quadric, Pi.sub_apply, map_sub, Pi.single_apply, apply_ite φ, map_one, map_zero]

/-- The quadric `q1Quadric R hr` vanishes identically on `veroneseHom r Polynomial.X 1`. -/
theorem q1Quadric_vanishes (R : Type*) [CommRing R] {r : ℕ} (hr : 3 ≤ r) :
    evalQuadric (fun p ↦ Polynomial.C (q1Quadric R hr p)) (veroneseHom r Polynomial.X 1) = 0 := by
  rw [q1Quadric_map Polynomial.C hr, evalQuadric_q1Quadric, q1Val_veronese]

/-- The quadric `q2Quadric R hr` vanishes identically on `veroneseHom r Polynomial.X 1`. -/
theorem q2Quadric_vanishes (R : Type*) [CommRing R] {r : ℕ} (hr : 3 ≤ r) :
    evalQuadric (fun p ↦ Polynomial.C (q2Quadric R hr p)) (veroneseHom r Polynomial.X 1) = 0 := by
  rw [q2Quadric_map Polynomial.C hr, evalQuadric_q2Quadric, q2Val_veronese]

/-- Universal degree-`2r` polynomial `q₁(G_i · veroneseHom r T 1)` in
`(MvPolynomial (CombParam r s) k)[T]`. -/
@[expose] noncomputable def univP1 (k : Type*) [CommRing k] {r : ℕ} (hr : 3 ≤ r) (s : ℕ)
    (i : Fin s) : (MvPolynomial (CombParam r s) k)[X] :=
  univP k r s i (q1Quadric k hr)

/-- Universal degree-`2r` polynomial `q₂(G_i · veroneseHom r T 1)` in
`(MvPolynomial (CombParam r s) k)[T]`. -/
@[expose] noncomputable def univP2 (k : Type*) [CommRing k] {r : ℕ} (hr : 3 ≤ r) (s : ℕ)
    (i : Fin s) : (MvPolynomial (CombParam r s) k)[X] :=
  univP k r s i (q2Quadric k hr)

/-- Universal quotient polynomial `Q₁_i = P₁_i /ₘ L_i`. -/
@[expose] noncomputable def univQ1 (k : Type*) [CommRing k] {r : ℕ} (hr : 3 ≤ r) (s : ℕ)
    (i : Fin s) : (MvPolynomial (CombParam r s) k)[X] :=
  univQ k r s i (q1Quadric k hr)

/-- Universal quotient polynomial `Q₂_i = P₂_i /ₘ L_i`. -/
@[expose] noncomputable def univQ2 (k : Type*) [CommRing k] {r : ℕ} (hr : 3 ≤ r) (s : ℕ)
    (i : Fin s) : (MvPolynomial (CombParam r s) k)[X] :=
  univQ k r s i (q2Quadric k hr)

/-- Definitional equation for `univQ1`. -/
theorem univQ1_def (k : Type*) [CommRing k] {r : ℕ} (hr : 3 ≤ r) (s : ℕ) (i : Fin s) :
    univQ1 k hr s i = Polynomial.divByMonic (univP1 k hr s i) (univL k r s i) := by
  rw [univQ1, univQ_def, univP1]

/-- Definitional equation for `univQ2`. -/
theorem univQ2_def (k : Type*) [CommRing k] {r : ℕ} (hr : 3 ≤ r) (s : ℕ) (i : Fin s) :
    univQ2 k hr s i = Polynomial.divByMonic (univP2 k hr s i) (univL k r s i) := by
  rw [univQ2, univQ_def, univP2]

/-- Specialization of `univP1` at a parameter point `ξ`. -/
theorem univP1_map_eval {k : Type*} [CommRing k] {r : ℕ} (hr : 3 ≤ r) (s : ℕ) (i : Fin s)
    (ξ : CombParam r s → k) :
    (univP1 k hr s i).map (MvPolynomial.eval ξ) =
      q1Val hr ((((univG k r s i).map (MvPolynomial.eval ξ)).map Polynomial.C).mulVec
        (veroneseHom r Polynomial.X 1)) := by
  rw [univP1, univP_map_eval, q1Quadric_map, evalQuadric_q1Quadric]

/-- Specialization of `univP2` at a parameter point `ξ`. -/
theorem univP2_map_eval {k : Type*} [CommRing k] {r : ℕ} (hr : 3 ≤ r) (s : ℕ) (i : Fin s)
    (ξ : CombParam r s → k) :
    (univP2 k hr s i).map (MvPolynomial.eval ξ) =
      q2Val hr ((((univG k r s i).map (MvPolynomial.eval ξ)).map Polynomial.C).mulVec
        (veroneseHom r Polynomial.X 1)) := by
  rw [univP2, univP_map_eval, q2Quadric_map, evalQuadric_q2Quadric]

/-- Universal Sylvester resultant controlling exact spine-tooth intersection and transversality
for tooth `i`. -/
noncomputable def univSpineToothRes (k : Type*) [CommRing k] {r : ℕ} (hr : 3 ≤ r)
    (s : ℕ) (i : Fin s) : MvPolynomial (CombParam r s) k :=
  (sylvesterMat (r - 2) (polyToForm (r - 2) (univQ1 k hr s i))
    (polyToForm (r - 2) (univQ2 k hr s i))).det

/-- Evaluation of `univSpineToothRes` at a parameter point `ξ`. -/
theorem eval_univSpineToothRes {k : Type*} [Field k] {r s : ℕ} (hr : 3 ≤ r)
    (i : Fin s) (ξ : CombParam r s → k) :
    MvPolynomial.eval ξ (univSpineToothRes k hr s i) =
      (sylvesterMat (r - 2)
        (polyToForm (r - 2) ((univQ1 k hr s i).map (MvPolynomial.eval ξ)))
        (polyToForm (r - 2) ((univQ2 k hr s i).map (MvPolynomial.eval ξ)))).det := by
  rw [univSpineToothRes, RingHom.map_det]
  change ((sylvesterMat (r - 2) (polyToForm (r - 2) (univQ1 k hr s i))
    (polyToForm (r - 2) (univQ2 k hr s i))).map (MvPolynomial.eval ξ)).det = _
  rw [sylvesterMat_map, polyToForm_map, polyToForm_map]

/-- Witnessing `univSpineToothRes k hr s i ≠ 0` via the involution tooth `Π`. -/
theorem univSpineToothRes_ne_zero {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {r s : ℕ} (hr : 3 ≤ r) (i : Fin s) :
    univSpineToothRes k hr s i ≠ 0 := by
  obtain ⟨ζ, hζ_inj, hζ_ne0, hζ_pow, hζ_prod⟩ := exists_roots_X_pow_sub_one (k := k) r
  let ξ : CombParam r s → k := fun p ↦
    match p.2 with
    | Sum.inl m => Fin.lastCases (0 : k) (fun l ↦ ζ l) m
    | Sum.inr m => ζ m
  have hb : Function.Injective fun m : Fin (r + 2) ↦ ξ (i, Sum.inl m) := by
    intro a b hab
    revert hab
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a
    · refine Fin.lastCases (fun _ ↦ rfl) (fun b' h ↦ ?_) b
      simp only [ξ, Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact absurd h.symm (hζ_ne0 b')
    · refine Fin.lastCases (fun h ↦ ?_) (fun b' h ↦ ?_) b
      · simp only [ξ, Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd h (hζ_ne0 a')
      · simp only [ξ, Fin.lastCases_castSucc] at h
        exact congrArg Fin.castSucc (hζ_inj h)
  have hfin : ∀ m : Fin (r + 1), ∃ c : k,
      (involutionMat k r).mulVec (veroneseHom r (ξ (i, Sum.inr m)) 1) =
        c • veroneseHom r 1 (ξ (i, Sum.inl m.castSucc)) := fun m ↦
    ⟨ζ m ^ r, by simpa [ξ] using involutionMat_mulVec_veronese_root r (hζ_pow m)⟩
  have hinf : ∃ c : k,
      (involutionMat k r).mulVec (veroneseHom r 1 0) =
        c • veroneseHom r 1 (ξ (i, Sum.inl (Fin.last (r + 1)))) :=
    ⟨1, by simpa [ξ] using involutionMat_mulVec_veronese_inf r⟩
  obtain ⟨c, hc, hPi⟩ := eq_smul_univG_of_hits i ξ (involutionMat k r)
    (involutionMat_det_ne_zero r) hb hζ_inj hfin hinf
  have hGξ_eq : (univG k r s i).map (MvPolynomial.eval ξ) = c⁻¹ • involutionMat k r := by
    rw [hPi, inv_smul_smul₀ hc]
  have hmap_inv : (c⁻¹ • involutionMat k r).map Polynomial.C =
      Polynomial.C c⁻¹ • involutionMat k[X] r := by
    rw [← involutionMat_map Polynomial.C r]
    ext a b
    simp [Matrix.map_apply, Matrix.smul_apply]
  have hP1ξ : (univP1 k hr s i).map (MvPolynomial.eval ξ) =
      Polynomial.C (c⁻¹ ^ 2) * (Polynomial.X ^ (r + 1) - 1) := by
    rw [univP1_map_eval, hGξ_eq, hmap_inv, Matrix.smul_mulVec, q1Val_smul,
      q1Val_involution hr, map_pow]
  have hP2ξ : (univP2 k hr s i).map (MvPolynomial.eval ξ) =
      Polynomial.C (c⁻¹ ^ 2) * Polynomial.X ^ (r - 2) * (Polynomial.X ^ (r + 1) - 1) := by
    rw [univP2_map_eval, hGξ_eq, hmap_inv, Matrix.smul_mulVec, q2Val_smul,
      q2Val_involution hr, map_pow]; ring
  have hLξ : (univL k r s i).map (MvPolynomial.eval ξ) = Polynomial.X ^ (r + 1) - 1 := by
    rw [univL_map_eval]; simpa [ξ] using hζ_prod
  have hLmon : (Polynomial.X ^ (r + 1) - (1 : k[X])).Monic :=
    Polynomial.monic_X_pow_sub_C 1 (Nat.succ_ne_zero r)
  have hQ1ξ : (univQ1 k hr s i).map (MvPolynomial.eval ξ) = Polynomial.C (c⁻¹ ^ 2) := by
    rw [univQ1_def, Polynomial.map_divByMonic (MvPolynomial.eval ξ) (univL_monic k r s i),
      hP1ξ, hLξ, mul_comm, Polynomial.mul_divByMonic_cancel_left _ hLmon]
  have hQ2ξ : (univQ2 k hr s i).map (MvPolynomial.eval ξ) =
      Polynomial.C (c⁻¹ ^ 2) * Polynomial.X ^ (r - 2) := by
    rw [univQ2_def, Polynomial.map_divByMonic (MvPolynomial.eval ξ) (univL_monic k r s i),
      hP2ξ, hLξ, mul_comm, Polynomial.mul_divByMonic_cancel_left _ hLmon]
  intro h0
  have hev0 : MvPolynomial.eval ξ (univSpineToothRes k hr s i) = 0 := by rw [h0, map_zero]
  have hdet_eq : MvPolynomial.eval ξ (univSpineToothRes k hr s i) =
      (sylvesterMat (r - 2) (polyToForm (r - 2) (Polynomial.C (c⁻¹ ^ 2)))
        (polyToForm (r - 2) (Polynomial.C (c⁻¹ ^ 2) * Polynomial.X ^ (r - 2)))).det := by
    rw [eval_univSpineToothRes, hQ1ξ, hQ2ξ]
  rw [hdet_eq] at hev0
  refine sylvesterMat_det_ne_zero_of_no_common_zero (by omega : 1 ≤ r - 2) _ _ ?_ hev0
  intro u v huv hf10 hf20
  have hf1 : evalBinaryForm (r - 2) (polyToForm (r - 2) (Polynomial.C (c⁻¹ ^ 2))) u v =
      c⁻¹ ^ 2 * v ^ (r - 2) := by
    change (polyToForm (r - 2) (Polynomial.C (c⁻¹ ^ 2))) ⬝ᵥ veroneseHom (r - 2) u v = _
    rw [dotProduct, Finset.sum_eq_single (Fin.last (r - 2))]
    · simp [polyToForm, veroneseHom_apply]
    · intro j _ hj
      have hne : r - 2 - j.val ≠ 0 := by
        have := j.isLt; intro h; exact hj (Fin.ext (by simp [Fin.val_last]; omega))
      simp [polyToForm, Polynomial.coeff_C, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hf2 : evalBinaryForm (r - 2)
      (polyToForm (r - 2) (Polynomial.C (c⁻¹ ^ 2) * Polynomial.X ^ (r - 2))) u v =
      c⁻¹ ^ 2 * u ^ (r - 2) := by
    change (polyToForm (r - 2) (Polynomial.C (c⁻¹ ^ 2) * Polynomial.X ^ (r - 2))) ⬝ᵥ
      veroneseHom (r - 2) u v = _
    rw [dotProduct, Finset.sum_eq_single (0 : Fin (r - 2 + 1))]
    · simp [polyToForm, veroneseHom_apply, Polynomial.coeff_C_mul]
    · intro j _ hj
      have hne : r - 2 - j.val ≠ r - 2 := by
        have hpos : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        omega
      simp [polyToForm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hf1] at hf10
  rw [hf2] at hf20
  have hc2 : c⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hc)
  rcases huv with hu | hv
  · exact mul_ne_zero hc2 (pow_ne_zero _ hu) hf20
  · exact mul_ne_zero hc2 (pow_ne_zero _ hv) hf10

/-- Universal relative matrix `H_{i,j} = G_i.adjugate * G_j`. -/
noncomputable def univRelMat (k : Type*) [CommRing k] (r s : ℕ) (i j : Fin s) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) (MvPolynomial (CombParam r s) k) :=
  (univG k r s i).adjugate * univG k r s j

/-- Universal degree-`2r` polynomial `q₁(H_{i,j} · veroneseHom r T 1)` for teeth `(i, j)`. -/
noncomputable def univRelP1 (k : Type*) [CommRing k] {r : ℕ} (hr : 3 ≤ r) (s : ℕ)
    (i j : Fin s) : (MvPolynomial (CombParam r s) k)[X] :=
  q1Val hr (((univRelMat k r s i j).map Polynomial.C).mulVec (veroneseHom r Polynomial.X 1))

/-- Universal degree-`2r` polynomial `q₃(H_{i,j} · veroneseHom r T 1)` for teeth `(i, j)`. -/
noncomputable def univRelP3 (k : Type*) [CommRing k] {r : ℕ} (hr : 3 ≤ r) (s : ℕ)
    (i j : Fin s) : (MvPolynomial (CombParam r s) k)[X] :=
  q3Val hr (((univRelMat k r s i j).map Polynomial.C).mulVec (veroneseHom r Polynomial.X 1))

/-- Universal Sylvester resultant controlling disjointness of distinct teeth `R_i` and `R_j`. -/
noncomputable def univToothDisjRes (k : Type*) [CommRing k] {r : ℕ} (hr : 3 ≤ r)
    (s : ℕ) (i j : Fin s) : MvPolynomial (CombParam r s) k :=
  (sylvesterMat (2 * r) (polyToForm (2 * r) (univRelP1 k hr s i j))
    (polyToForm (2 * r) (univRelP3 k hr s i j))).det

/-- Leading coefficient `2 * r` of a quadratic difference `v a * v b - v c * v d` on
`(G.map C).mulVec (veroneseHom r X 1)` equals the quadratic difference at `(1, 0)`. -/
theorem quadDiff_coeff_two_mul {k : Type*} [Field k] {r : ℕ}
    (G : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (a b c d : Fin (r + 1)) :
    let vX : Fin (r + 1) → k[X] := (G.map Polynomial.C).mulVec (veroneseHom r Polynomial.X 1)
    (vX a * vX b - vX c * vX d).coeff (2 * r) =
      G.mulVec (veroneseHom r 1 0) a * G.mulVec (veroneseHom r 1 0) b -
      G.mulVec (veroneseHom r 1 0) c * G.mulVec (veroneseHom r 1 0) d := by
  intro vX
  have hvX_deg : ∀ l, (vX l).natDegree ≤ r := fun l ↦ by
    dsimp only [vX, Matrix.mulVec, dotProduct]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    simp only [Matrix.map_apply, veroneseHom_apply, one_pow, mul_one]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)
  have hvX_coeff_r : ∀ l, (vX l).coeff r = G.mulVec (veroneseHom r 1 0) l := fun l ↦ by
    simp only [vX, Matrix.mulVec, dotProduct, Matrix.map_apply, veroneseHom_apply, one_pow,
      mul_one]
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    by_cases hj : j.val = 0
    · simp [hj]
    · have hne : r - j.val ≠ r := by omega
      simp [Polynomial.coeff_X_pow, hne.symm, zero_pow hj]
  have hprod : ∀ x y : Fin (r + 1),
      (vX x * vX y).coeff (2 * r) = (vX x).coeff r * (vX y).coeff r := fun x y ↦ by
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (r, r)]
    · intro pq hpq hne
      rw [Finset.mem_antidiagonal] at hpq
      by_cases h1 : r < pq.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hvX_deg x) h1), zero_mul]
      · have h2 : r < pq.2 := by
          by_contra hn
          exact hne (Prod.ext (by omega) (by omega))
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hvX_deg y) h2), mul_zero]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
  rw [Polynomial.coeff_sub, hprod a b, hprod c d, hvX_coeff_r, hvX_coeff_r, hvX_coeff_r,
    hvX_coeff_r]

/-- Homogenizing a degree-`≤ 2r` polynomial evaluated on `G · veroneseHom r T 1` recovers
`q(G · veroneseHom r u v)`. -/
theorem evalBinaryForm_quadric_eq {k : Type*} [Field k] {r : ℕ}
    (G : Matrix (Fin (r + 1)) (Fin (r + 1)) k) (q : (Fin (r + 1) → k) → k)
    (P : k[X]) (hdeg : P.natDegree ≤ 2 * r)
    (hhom : ∀ c v, q (c • v) = c ^ 2 * q v)
    (heval : ∀ t : k, P.eval t = q (G.mulVec (veroneseHom r t 1)))
    (hlead : P.coeff (2 * r) = q (G.mulVec (veroneseHom r 1 0)))
    (u v : k) :
    evalBinaryForm (2 * r) (polyToForm (2 * r) P) u v = q (G.mulVec (veroneseHom r u v)) := by
  by_cases hv : v = 0
  · subst hv
    have hcoeff0 : evalBinaryForm (2 * r) (polyToForm (2 * r) P) u 0 =
        P.coeff (2 * r) * u ^ (2 * r) := by
      change (polyToForm (2 * r) P) ⬝ᵥ veroneseHom (2 * r) u 0 = _
      rw [dotProduct, Finset.sum_eq_single (0 : Fin (2 * r + 1))]
      · simp [polyToForm, veroneseHom_apply]
      · intro j _ hj
        have hpos : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [veroneseHom_apply, zero_pow hpos]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcoeff0, hlead]
    have hv0 : veroneseHom r u 0 = u ^ r • veroneseHom r 1 0 := by
      ext j
      simp only [Pi.smul_apply, smul_eq_mul, veroneseHom_apply]
      by_cases hj : j.val = 0
      · simp [hj]
      · simp [zero_pow hj]
    rw [hv0, Matrix.mulVec_smul, hhom, ← pow_mul, mul_comm r 2, mul_comm]
  · have hscale : veroneseHom (2 * r) u v = v ^ (2 * r) • veroneseHom (2 * r) (u / v) 1 := by
      ext j
      simp only [Pi.smul_apply, smul_eq_mul, veroneseHom_apply, one_pow, mul_one]
      rw [div_pow]
      have hpow : v ^ (2 * r) = v ^ (2 * r - j.val) * v ^ j.val := by
        rw [← pow_add, show 2 * r - j.val + j.val = 2 * r by have := j.isLt; omega]
      rw [hpow]
      field_simp [hv]
    have hscaleR : veroneseHom r u v = v ^ r • veroneseHom r (u / v) 1 := by
      ext j
      simp only [Pi.smul_apply, smul_eq_mul, veroneseHom_apply, one_pow, mul_one]
      rw [div_pow]
      have hpow : v ^ r = v ^ (r - j.val) * v ^ j.val := by
        rw [← pow_add, show r - j.val + j.val = r by have := j.isLt; omega]
      rw [hpow]
      field_simp [hv]
    change (polyToForm (2 * r) P) ⬝ᵥ veroneseHom (2 * r) u v = _
    rw [hscale, dotProduct_smul, smul_eq_mul]
    change v ^ (2 * r) * evalBinaryForm (2 * r) (polyToForm (2 * r) P) (u / v) 1 = _
    rw [evalBinaryForm_polyToForm (2 * r) P hdeg (u / v), heval (u / v), hscaleR,
      Matrix.mulVec_smul, hhom, ← pow_mul, mul_comm r 2]

/-- Evaluation of `univToothDisjRes` at a parameter point `ξ`. -/
theorem eval_univToothDisjRes {k : Type*} [Field k] {r s : ℕ} (hr : 3 ≤ r)
    (i j : Fin s) (ξ : CombParam r s → k) :
    MvPolynomial.eval ξ (univToothDisjRes k hr s i j) =
      (sylvesterMat (2 * r)
        (polyToForm (2 * r) ((univRelP1 k hr s i j).map (MvPolynomial.eval ξ)))
        (polyToForm (2 * r) ((univRelP3 k hr s i j).map (MvPolynomial.eval ξ)))).det := by
  rw [univToothDisjRes, RingHom.map_det]
  change ((sylvesterMat (2 * r) (polyToForm (2 * r) (univRelP1 k hr s i j))
    (polyToForm (2 * r) (univRelP3 k hr s i j))).map (MvPolynomial.eval ξ)).det = _
  rw [sylvesterMat_map, polyToForm_map, polyToForm_map]

/-- Evaluation of `univRelMat` at a parameter point `ξ`. -/
theorem eval_univRelMat {k : Type*} [Field k] {r s : ℕ} (i j : Fin s) (ξ : CombParam r s → k) :
    (univRelMat k r s i j).map (MvPolynomial.eval ξ) =
      ((univG k r s i).map (MvPolynomial.eval ξ)).adjugate *
        (univG k r s j).map (MvPolynomial.eval ξ) := by
  simp only [univRelMat]
  have h1 := RingHom.map_mul (MvPolynomial.eval ξ).mapMatrix
    (univG k r s i).adjugate (univG k r s j)
  have h2 := RingHom.map_adjugate (MvPolynomial.eval ξ) (univG k r s i)
  simpa [h2] using h1

/-- Homogenizing the evaluated relative polynomials `univRelP1`, `univRelP3` recovers `q₁`, `q₃`
on `Hξ · veroneseHom r u v`. -/
theorem evalBinaryForm_univRel_eq {k : Type*} [Field k] {r s : ℕ} (hr : 3 ≤ r)
    (i j : Fin s) (ξ : CombParam r s → k) (u v : k) :
    evalBinaryForm (2 * r)
        (polyToForm (2 * r) ((univRelP1 k hr s i j).map (MvPolynomial.eval ξ))) u v =
      q1Val hr (((univRelMat k r s i j).map (MvPolynomial.eval ξ)).mulVec
        (veroneseHom r u v)) ∧
    evalBinaryForm (2 * r)
        (polyToForm (2 * r) ((univRelP3 k hr s i j).map (MvPolynomial.eval ξ))) u v =
      q3Val hr (((univRelMat k r s i j).map (MvPolynomial.eval ξ)).mulVec
        (veroneseHom r u v)) := by
  let Hξ := (univRelMat k r s i j).map (MvPolynomial.eval ξ)
  have hP1ξ : (univRelP1 k hr s i j).map (MvPolynomial.eval ξ) =
      q1Val hr ((Hξ.map Polynomial.C).mulVec (veroneseHom r Polynomial.X 1)) := by
    have h := q1Val_map (Polynomial.mapRingHom (MvPolynomial.eval ξ)) hr
      (((univRelMat k r s i j).map Polynomial.C).mulVec (veroneseHom r Polynomial.X 1))
    simpa [univRelP1, Hξ, map_poly_mulVec_veronese] using h
  have hP3ξ : (univRelP3 k hr s i j).map (MvPolynomial.eval ξ) =
      q3Val hr ((Hξ.map Polynomial.C).mulVec (veroneseHom r Polynomial.X 1)) := by
    have h := q3Val_map (Polynomial.mapRingHom (MvPolynomial.eval ξ)) hr
      (((univRelMat k r s i j).map Polynomial.C).mulVec (veroneseHom r Polynomial.X 1))
    simpa [univRelP3, Hξ, map_poly_mulVec_veronese] using h
  have hdeg_vec : ∀ d,
      (((Hξ.map Polynomial.C).mulVec (veroneseHom r Polynomial.X 1)) d).natDegree ≤ r := by
    intro d
    dsimp only [Matrix.mulVec, dotProduct]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ ↦ ?_
    simp only [Matrix.map_apply, veroneseHom_apply, one_pow, mul_one]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)
  have hP1deg : ((univRelP1 k hr s i j).map (MvPolynomial.eval ξ)).natDegree ≤ 2 * r := by
    rw [hP1ξ, q1Val_def, sq]
    refine Polynomial.natDegree_sub_le _ _ |>.trans (max_le ?_ ?_)
    · exact le_trans Polynomial.natDegree_mul_le
        (by have := hdeg_vec ⟨0, by omega⟩; have := hdeg_vec ⟨2, by omega⟩; omega)
    · exact le_trans Polynomial.natDegree_mul_le (by have := hdeg_vec ⟨1, by omega⟩; omega)
  have hP3deg : ((univRelP3 k hr s i j).map (MvPolynomial.eval ξ)).natDegree ≤ 2 * r := by
    rw [hP3ξ, q3Val_def, sq]
    refine Polynomial.natDegree_sub_le _ _ |>.trans (max_le ?_ ?_)
    · exact le_trans Polynomial.natDegree_mul_le
        (by have := hdeg_vec ⟨1, by omega⟩; have := hdeg_vec ⟨3, by omega⟩; omega)
    · exact le_trans Polynomial.natDegree_mul_le (by have := hdeg_vec ⟨2, by omega⟩; omega)
  have hlead1 : ((univRelP1 k hr s i j).map (MvPolynomial.eval ξ)).coeff (2 * r) =
      q1Val hr (Hξ.mulVec (veroneseHom r 1 0)) := by
    rw [hP1ξ, q1Val_def, sq, quadDiff_coeff_two_mul Hξ ⟨0, by omega⟩ ⟨2, by omega⟩
      ⟨1, by omega⟩ ⟨1, by omega⟩, ← sq, q1Val_def]
  have hlead3 : ((univRelP3 k hr s i j).map (MvPolynomial.eval ξ)).coeff (2 * r) =
      q3Val hr (Hξ.mulVec (veroneseHom r 1 0)) := by
    rw [hP3ξ, q3Val_def, sq, quadDiff_coeff_two_mul Hξ ⟨1, by omega⟩ ⟨3, by omega⟩
      ⟨2, by omega⟩ ⟨2, by omega⟩, ← sq, q3Val_def]
  have hev1 : ∀ t : k, ((univRelP1 k hr s i j).map (MvPolynomial.eval ξ)).eval t =
      q1Val hr (Hξ.mulVec (veroneseHom r t 1)) := fun t ↦ by
    rw [hP1ξ]
    have h := q1Val_map (Polynomial.evalRingHom t) hr
      ((Hξ.map Polynomial.C).mulVec (veroneseHom r Polynomial.X 1))
    simpa [eval_map_C_mulVec_veronese] using h
  have hev3 : ∀ t : k, ((univRelP3 k hr s i j).map (MvPolynomial.eval ξ)).eval t =
      q3Val hr (Hξ.mulVec (veroneseHom r t 1)) := fun t ↦ by
    rw [hP3ξ]
    have h := q3Val_map (Polynomial.evalRingHom t) hr
      ((Hξ.map Polynomial.C).mulVec (veroneseHom r Polynomial.X 1))
    simpa [eval_map_C_mulVec_veronese] using h
  exact ⟨evalBinaryForm_quadric_eq Hξ (q1Val hr) _ hP1deg (q1Val_smul hr) hev1 hlead1 u v,
    evalBinaryForm_quadric_eq Hξ (q3Val hr) _ hP3deg (q3Val_smul hr) hev3 hlead3 u v⟩

/-- Witnessing `univToothDisjRes k hr s i j ≠ 0` for `i ≠ j` via `(S * Π, S * M₂ * Π)`. -/
theorem univToothDisjRes_ne_zero {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {r s : ℕ} (hr : 3 ≤ r) {i j : Fin s} (hij : i ≠ j) :
    univToothDisjRes k hr s i j ≠ 0 := by
  classical
  obtain ⟨ζ, hζ_inj, hζ_ne0, hζ_pow, _⟩ := exists_roots_X_pow_sub_one (k := k) r
  let bad : Finset k :=
    {0} ∪ Finset.univ.image (fun m ↦ -(ζ m)⁻¹) ∪ Finset.univ.image (fun m ↦ -(ζ m / 2))
  obtain ⟨d, hd_not⟩ := Infinite.exists_notMem_finset bad
  have hd0 : d ≠ 0 := fun h ↦
    hd_not (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h])))
  have h1dζ : ∀ m, 1 + d * ζ m ≠ 0 := fun m h ↦ by
    apply hd_not
    refine Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, ?_⟩))
    have : d * ζ m = -1 := by linear_combination h
    field_simp [hζ_ne0 m]; linear_combination -this
  have h1d2ζ : ∀ m, 1 + d * (2 / ζ m) ≠ 0 := fun m h ↦ by
    apply hd_not
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, ?_⟩)
    have h2 : (2 : k) ≠ 0 := by norm_num
    have : d * (2 / ζ m) = -1 := by linear_combination h
    field_simp [hζ_ne0 m, h2] at this ⊢; linear_combination -this
  let Bd : Matrix (Fin 2) (Fin 2) k := !![1, d; 0, 1]
  have hBd_det : Bd.det ≠ 0 := by simp [Bd, Matrix.det_fin_two]
  let S : Matrix (Fin (r + 1)) (Fin (r + 1)) k := symPowMat r Bd
  have hS_det : S.det ≠ 0 := symPowMat_det_ne_zero r Bd hBd_det
  let A2 : Matrix (Fin 2) (Fin 2) k := !![0, 1; 2, 0]
  have hA2_det : A2.det ≠ 0 := by simp [A2, Matrix.det_fin_two]
  let M2 : Matrix (Fin (r + 1)) (Fin (r + 1)) k := symPowMat r A2
  have hM2_det : M2.det ≠ 0 := symPowMat_det_ne_zero r A2 hA2_det
  let Gi : Matrix (Fin (r + 1)) (Fin (r + 1)) k := S * involutionMat k r
  let Gj : Matrix (Fin (r + 1)) (Fin (r + 1)) k := S * M2 * involutionMat k r
  have hGi_det : Gi.det ≠ 0 := by
    rw [Matrix.det_mul]; exact mul_ne_zero hS_det (involutionMat_det_ne_zero r)
  have hGj_det : Gj.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hS_det hM2_det) (involutionMat_det_ne_zero r)
  let mob : k → k := fun z ↦ z / (1 + d * z)
  have hmob_inj : ∀ {z₁ z₂ : k},
      1 + d * z₁ ≠ 0 → 1 + d * z₂ ≠ 0 → mob z₁ = mob z₂ → z₁ = z₂ := by
    intro z₁ z₂ h1 h2 heq
    dsimp only [mob] at heq
    have hcross : z₁ * (1 + d * z₂) = z₂ * (1 + d * z₁) := (div_eq_div_iff h1 h2).mp heq
    linear_combination hcross
  have hmob_ne_dinv : ∀ {z : k}, 1 + d * z ≠ 0 → mob z ≠ d⁻¹ := by
    intro z hz heq
    dsimp only [mob] at heq
    have hcross : z * d = 1 + d * z := by
      rw [inv_eq_one_div] at heq
      simpa using (div_eq_div_iff hz hd0).mp heq
    have : (0 : k) = 1 := by linear_combination hcross
    exact zero_ne_one this
  have hS_fin : ∀ z : k, 1 + d * z ≠ 0 →
      S.mulVec (veroneseHom r 1 z) = (1 + d * z) ^ r • veroneseHom r 1 (mob z) := by
    intro z hz
    have h := symPowMat_mulVec_veroneseHom r Bd 1 z
    have h1 : S.mulVec (veroneseHom r 1 z) = veroneseHom r (1 + d * z) z := by
      simpa [S, Bd] using h
    rw [h1]
    ext l
    simp only [Pi.smul_apply, smul_eq_mul, veroneseHom_apply, one_pow, one_mul, mob, div_pow]
    have hpow : (1 + d * z) ^ r = (1 + d * z) ^ (r - l.val) * (1 + d * z) ^ l.val := by
      rw [← pow_add, show r - l.val + l.val = r by have := l.isLt; omega]
    rw [hpow]; field_simp [hz]
  have hS_inf : S.mulVec (veroneseHom r 0 1) = d ^ r • veroneseHom r 1 d⁻¹ := by
    have h := symPowMat_mulVec_veroneseHom r Bd 0 1
    have h1 : S.mulVec (veroneseHom r 0 1) = veroneseHom r d 1 := by
      simpa [S, Bd] using h
    rw [h1]
    ext l
    simp only [Pi.smul_apply, smul_eq_mul, veroneseHom_apply, one_pow, mul_one, one_mul, inv_pow]
    have hpow : d ^ r = d ^ (r - l.val) * d ^ l.val := by
      rw [← pow_add, show r - l.val + l.val = r by have := l.isLt; omega]
    rw [hpow]; field_simp [hd0]
  let ξ : CombParam r s → k := fun p ↦
    if p.1 = i then
      match p.2 with
      | Sum.inl m => Fin.lastCases (0 : k) (fun l ↦ mob (ζ l)) m
      | Sum.inr m => ζ m
    else
      match p.2 with
      | Sum.inl m => Fin.lastCases d⁻¹ (fun l ↦ mob (2 / ζ l)) m
      | Sum.inr m => ζ m
  have hbi : Function.Injective fun m : Fin (r + 2) ↦ ξ (i, Sum.inl m) := by
    intro a b hab
    simp only [ξ, ↓reduceIte] at hab
    revert hab
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a
    · refine Fin.lastCases (fun _ ↦ rfl) (fun b' h ↦ ?_) b
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
      have h0 : mob (ζ b') = mob 0 := by simpa [mob] using h.symm
      exact absurd (hmob_inj (h1dζ b') (by simp) h0) (hζ_ne0 b')
    · refine Fin.lastCases (fun h ↦ ?_) (fun b' h ↦ ?_) b
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        have h0 : mob (ζ a') = mob 0 := by simpa [mob] using h
        exact absurd (hmob_inj (h1dζ a') (by simp) h0) (hζ_ne0 a')
      · simp only [Fin.lastCases_castSucc] at h
        exact congrArg Fin.castSucc (hζ_inj (hmob_inj (h1dζ a') (h1dζ b') h))
  have hbj : Function.Injective fun m : Fin (r + 2) ↦ ξ (j, Sum.inl m) := by
    intro a b hab
    simp only [ξ, hij.symm, ↓reduceIte] at hab
    revert hab
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a
    · refine Fin.lastCases (fun _ ↦ rfl) (fun b' h ↦ ?_) b
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact absurd h.symm (hmob_ne_dinv (h1d2ζ b'))
    · refine Fin.lastCases (fun h ↦ ?_) (fun b' h ↦ ?_) b
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd h (hmob_ne_dinv (h1d2ζ a'))
      · simp only [Fin.lastCases_castSucc] at h
        have heq := hmob_inj (h1d2ζ a') (h1d2ζ b') h
        have hζeq : ζ a' = ζ b' := by
          field_simp [hζ_ne0 a', hζ_ne0 b'] at heq
          exact heq.symm
        exact congrArg Fin.castSucc (hζ_inj hζeq)
  have hGi_eq :
      ∃ ci : k, ci ≠ 0 ∧ Gi = ci • (univG k r s i).map (MvPolynomial.eval ξ) := by
    refine eq_smul_univG_of_hits i ξ Gi hGi_det hbi (by simpa [ξ] using hζ_inj) (fun m ↦ ?_) ?_
    · simp only [ξ, ↓reduceIte, Fin.lastCases_castSucc, Gi, ← Matrix.mulVec_mulVec]
      rw [involutionMat_mulVec_veronese_root r (hζ_pow m), Matrix.mulVec_smul,
        hS_fin (ζ m) (h1dζ m), smul_smul]
      exact ⟨_, rfl⟩
    · simp only [ξ, ↓reduceIte, Fin.lastCases_last, Gi, ← Matrix.mulVec_mulVec]
      rw [involutionMat_mulVec_veronese_inf r]
      have hS0 : S.mulVec (veroneseHom r 1 0) = veroneseHom r 1 0 := by
        simpa [mob] using hS_fin 0 (by simp)
      exact ⟨1, by rw [hS0, one_smul]⟩
  have hGj_eq :
      ∃ cj : k, cj ≠ 0 ∧ Gj = cj • (univG k r s j).map (MvPolynomial.eval ξ) := by
    refine eq_smul_univG_of_hits j ξ Gj hGj_det hbj (by simpa [ξ, hij.symm] using hζ_inj)
      (fun m ↦ ?_) ?_
    · simp only [ξ, hij.symm, ↓reduceIte, Fin.lastCases_castSucc, Gj, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec]
      rw [involutionMat_mulVec_veronese_root r (hζ_pow m), Matrix.mulVec_smul, Matrix.mulVec_smul]
      have hM2 : M2.mulVec (veroneseHom r 1 (ζ m)) =
          (ζ m) ^ r • veroneseHom r 1 (2 / ζ m) := by
        rw [show M2 = symPowMat r !![(0 : k), 1; 2, 0] from rfl, antiDiag_mulVec_veronese]
        ext l
        simp only [Pi.smul_apply, smul_eq_mul, veroneseHom_apply, one_pow, one_mul, div_pow,
          mul_one]
        have hpow : (ζ m) ^ r = (ζ m) ^ (r - l.val) * (ζ m) ^ l.val := by
          rw [← pow_add, show r - l.val + l.val = r by have := l.isLt; omega]
        rw [hpow]; field_simp [hζ_ne0 m]
      rw [hM2, Matrix.mulVec_smul, hS_fin (2 / ζ m) (h1d2ζ m), smul_smul, smul_smul]
      exact ⟨_, rfl⟩
    · simp only [ξ, hij.symm, ↓reduceIte, Fin.lastCases_last, Gj, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec]
      rw [involutionMat_mulVec_veronese_inf r]
      have hM2 : M2.mulVec (veroneseHom r 1 0) = (2 : k) ^ r • veroneseHom r 0 1 := by
        rw [show M2 = symPowMat r !![(0 : k), 1; 2, 0] from rfl, antiDiag_mulVec_veronese]
        ext l
        simp only [Pi.smul_apply, smul_eq_mul, veroneseHom_apply, mul_one]
        by_cases hl : l.val = r
        · simp [hl]
        · have hne : r - l.val ≠ 0 := by omega
          simp [zero_pow hne]
      rw [hM2, Matrix.mulVec_smul, hS_inf, smul_smul]
      exact ⟨(2 : k) ^ r * d ^ r, rfl⟩
  obtain ⟨ci, hci, hGi⟩ := hGi_eq
  obtain ⟨cj, hcj, hGj⟩ := hGj_eq
  let Hξ := (univRelMat k r s i j).map (MvPolynomial.eval ξ)
  let Hwit := involutionMat k r * M2 * involutionMat k r
  have hHξ : ∃ lam0 : k, lam0 ≠ 0 ∧ Hξ = lam0 • Hwit := by
    have hmap : Hξ = ((univG k r s i).map (MvPolynomial.eval ξ)).adjugate *
        ((univG k r s j).map (MvPolynomial.eval ξ)) :=
      eval_univRelMat i j ξ
    have hGi' : (univG k r s i).map (MvPolynomial.eval ξ) = ci⁻¹ • Gi := by
      rw [hGi, inv_smul_smul₀ hci]
    have hGj' : (univG k r s j).map (MvPolynomial.eval ξ) = cj⁻¹ • Gj := by
      rw [hGj, inv_smul_smul₀ hcj]
    have hGinv : Gi.adjugate * Gj = Gi.det • Hwit := by
      have h1 : Gi * Hwit = Gj := by
        simp only [Gi, Gj, Hwit, Matrix.mul_assoc]
        have : involutionMat k r * (involutionMat k r * (M2 * involutionMat k r)) =
            M2 * involutionMat k r := by
          rw [← Matrix.mul_assoc (involutionMat k r), involutionMat_mul_self, Matrix.one_mul]
        rw [this]
      calc
        Gi.adjugate * Gj = Gi.adjugate * (Gi * Hwit) := by rw [h1]
        _ = (Gi.adjugate * Gi) * Hwit := (Matrix.mul_assoc _ _ _).symm
        _ = (Gi.det • (1 : Matrix _ _ k)) * Hwit := by rw [Matrix.adjugate_mul]
        _ = Gi.det • Hwit := by rw [Matrix.smul_mul, Matrix.one_mul]
    rw [hmap, hGi', hGj', Matrix.adjugate_smul, Fintype.card_fin, Nat.add_sub_cancel,
      Matrix.smul_mul, Matrix.mul_smul, hGinv, smul_smul, smul_smul, mul_assoc]
    exact ⟨ci⁻¹ ^ r * (cj⁻¹ * Gi.det),
      mul_ne_zero (pow_ne_zero _ (inv_ne_zero hci)) (mul_ne_zero (inv_ne_zero hcj) hGi_det), rfl⟩
  obtain ⟨lam0, hlam0, hHξ_eq⟩ := hHξ
  intro h0
  have hev0 : MvPolynomial.eval ξ (univToothDisjRes k hr s i j) = 0 := by rw [h0, map_zero]
  have hdet_eq : MvPolynomial.eval ξ (univToothDisjRes k hr s i j) =
      (sylvesterMat (2 * r)
        (polyToForm (2 * r) ((univRelP1 k hr s i j).map (MvPolynomial.eval ξ)))
        (polyToForm (2 * r) ((univRelP3 k hr s i j).map (MvPolynomial.eval ξ)))).det :=
    eval_univToothDisjRes hr i j ξ
  rw [hdet_eq] at hev0
  refine sylvesterMat_det_ne_zero_of_no_common_zero (by omega : 1 ≤ 2 * r) _ _ ?_ hev0
  intro u v huv hq10 hq30
  obtain ⟨hbf1, hbf3⟩ := evalBinaryForm_univRel_eq hr i j ξ u v
  rw [hbf1] at hq10
  rw [hbf3] at hq30
  change q1Val hr (Hξ.mulVec (veroneseHom r u v)) = 0 at hq10
  change q3Val hr (Hξ.mulVec (veroneseHom r u v)) = 0 at hq30
  rw [hHξ_eq, Matrix.smul_mulVec, q1Val_smul] at hq10
  rw [hHξ_eq, Matrix.smul_mulVec, q3Val_smul] at hq30
  rcases witness_pair_no_common_zero hr u v huv with h1 | h3
  · exact mul_ne_zero (pow_ne_zero 2 hlam0) h1 hq10
  · exact mul_ne_zero (pow_ne_zero 2 hlam0) h3 hq30

end ResultantNonzero

end PaperLib.AlgebraicGeometry
