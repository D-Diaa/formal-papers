/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.RealInvolution
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Topology.PureDimension

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Nullstellensatz
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Square-Zero Matrix Coordinate Rings and Real-Place Special Fibers

This module constructs the universal affine coordinate ring `SquareZeroRing R n` of `n × n`
square-zero matrices `R[N_{ij}] / (N^2)` and establishes its irreducibility together with its exact
global, local, and completed Krull dimensions over any field `k`:

1. **Universal square-zero coordinate ring**:
   * `SquareZeroRing R n := MvPolynomial (Fin n × Fin n) R ⧸ squareZeroIdeal R n`, representing
     the functor `S ↦ {N : Matrix (Fin n) (Fin n) S // N ^ 2 = 0}` (`squareZeroRingAlgHomEquiv`).
2. **Irreducibility of the square-zero variety** (`isPrime_nilradical_squareZeroRing`):
   Using the rational conjugation parameterization `(P, t) ↦ P * D(t) * P⁻¹` over
   `AlgebraicClosure k`, Jordan normal form (`exists_conj_stdSquareZeroMatrix`), and Hilbert's
   Nullstellensatz (`MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`), the nilradical of
   `SquareZeroRing k n` is prime, so `PrimeSpectrum (SquareZeroRing k n)` is irreducible and has a
   unique minimal prime.
3. **Exact global, local, and completed Krull dimensions**:
   * `ringKrullDim_squareZeroRing`: `ringKrullDim (SquareZeroRing k n) = (n ^ 2 / 2 : ℕ)`.
   * `isPureDimensional_squareZeroRing`: `PrimeSpectrum (SquareZeroRing k n)` is pure-dimensional
     of dimension `n ^ 2 / 2`.
   * `ringKrullDim_localization_squareZeroPointIdeal` and
     `ringKrullDim_adicCompletion_squareZeroPointIdeal`: at any `k`-rational square-zero point
     `M₀ ^ 2 = 0`, both `Localization.AtPrime` and its `𝔪`-adic completion have Krull dimension
     `n ^ 2 / 2`.
-/

@[expose] public section

namespace GaloisDeformation

open Matrix MvPolynomial

/-! ### Arithmetic and Localization Helpers -/

/-- For every `n : ℕ`, `2 * (n / 2) * (n - n / 2) = n ^ 2 / 2`. -/
theorem two_mul_div_two_mul_sub_eq_sq_div_two (n : ℕ) :
    2 * (n / 2) * (n - n / 2) = n ^ 2 / 2 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show 2 * k - k = k by omega,
      show (2 * k) ^ 2 = 2 * (2 * k * k) by ring, Nat.mul_div_right _ (by omega : 0 < 2)]
  · rw [show (2 * k + 1) / 2 = k by omega, show 2 * k + 1 - k = k + 1 by omega,
      show (2 * k + 1) ^ 2 = 1 + 2 * (2 * k * (k + 1)) by ring,
      Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    norm_num

/-- Over `ℕ`, `2 * r * (n - r) ≤ n ^ 2 / 2` whenever `2 * r ≤ n`. -/
theorem two_mul_mul_sub_le_sq_div_two {n r : ℕ} (hr : 2 * r ≤ n) :
    2 * r * (n - r) ≤ n ^ 2 / 2 := by
  have hsq : (n - 2 * r) ^ 2 + 2 * (2 * r * (n - r)) = n ^ 2 := by
    zify [hr, show r ≤ n by omega]; ring
  omega

/-- Every entry of `M.adjugate` belongs to any `R`-subalgebra containing all entries of `M`. -/
theorem mem_subalgebra_adjugate {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (S : Subalgebra R A) {m : ℕ} (M : Matrix (Fin m) (Fin m) A)
    (hM : ∀ i j, M i j ∈ S) (i j : Fin m) : M.adjugate i j ∈ S := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine S.sum_mem fun σ _ ↦ ?_
  have hprod : (∏ x : Fin m, M.updateRow j (Pi.single i 1) (σ x) x) ∈ S :=
    S.prod_mem fun x _ ↦ by
      simp only [Matrix.updateRow_apply, Pi.single_apply]
      split_ifs <;> simp [hM, S.one_mem, S.zero_mem]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hprod
  · rw [hs, Units.neg_smul, one_smul]; exact S.neg_mem hprod

/-- An `R`-algebra homomorphism `ψ : A →ₐ[R] B` into a localization `B` of `P` away from `g` is
surjective whenever `ψ.range` contains `algebraMap P B` and `g⁻¹`. -/
theorem surjective_away_lift_of_generators {R P A B : Type*} [CommRing R] [CommRing P]
    [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [Algebra P B]
    {g : P} [IsLocalization.Away g B]
    (ψ : A →ₐ[R] B) (hP : ∀ p : P, algebraMap P B p ∈ ψ.range)
    (hg_inv : (↑(IsLocalization.Away.algebraMap_isUnit (S := B) g).unit⁻¹ : B) ∈ ψ.range) :
    Function.Surjective ψ := by
  intro z
  obtain ⟨⟨f, _, ⟨m, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers g) z
  dsimp only at hz
  let u := (IsLocalization.Away.algebraMap_isUnit (S := B) g).unit
  have hu : (u : B) = algebraMap P B g :=
    (IsLocalization.Away.algebraMap_isUnit (S := B) g).unit_spec
  have hzm : z = algebraMap P B f * (↑u⁻¹ : B) ^ m := by
    apply (u ^ m).mul_left_inj.mp
    have hm : ((u ^ m : Bˣ) : B) = algebraMap P B (g ^ m) := by
      rw [Units.val_pow_eq_pow_val, hu, map_pow]
    have hinv : (↑u⁻¹ : B) ^ m * ((u ^ m : Bˣ) : B) = 1 := by
      rw [Units.val_pow_eq_pow_val, ← mul_pow, Units.inv_mul, one_pow]
    rw [mul_assoc, hinv, mul_one, hm, hz]
  rw [hzm]
  exact ψ.range.mul_mem (hP f) (ψ.range.pow_mem hg_inv m)

/-! ### Generic Polynomial Matrix and Universal Square-Zero Ring -/

section UniversalSquareZero

variable (R : Type*) [CommRing R] (n : ℕ)

/-- Generic `n × n` matrix of coordinate variables `X (i, j)` in `MvPolynomial (Fin n × Fin n) R`.
-/
noncomputable def genericPolyMatrix : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
  Matrix.of fun i j ↦ MvPolynomial.X (i, j)

/-- Entrywise unfolding of `genericPolyMatrix`. -/
@[simp]
theorem genericPolyMatrix_apply (i j : Fin n) :
    genericPolyMatrix R n i j = MvPolynomial.X (i, j) := by
  rw [genericPolyMatrix, Matrix.of_apply]

/-- Evaluating every entry of `genericPolyMatrix R n` at `fun p ↦ M p.1 p.2` yields `M`. -/
@[simp]
theorem map_aeval_genericPolyMatrix {S : Type*} [CommRing S] [Algebra R S]
    (M : Matrix (Fin n) (Fin n) S) :
    (genericPolyMatrix R n).map (MvPolynomial.aeval (R := R) fun p : Fin n × Fin n ↦ M p.1 p.2) =
      M :=
  Matrix.ext fun _ _ ↦ by simp

/-- Defining ideal of `n × n` square-zero matrices inside `MvPolynomial (Fin n × Fin n) R`,
generated by the matrix entries of `(genericPolyMatrix R n) ^ 2`. -/
noncomputable def squareZeroIdeal : Ideal (MvPolynomial (Fin n × Fin n) R) :=
  Ideal.span (Set.range fun p : Fin n × Fin n ↦
    (((genericPolyMatrix R n) ^ 2 : Matrix (Fin n) (Fin n) _) p.1 p.2))

/-- Definitional unfolding of `squareZeroIdeal`. -/
theorem squareZeroIdeal_def :
    squareZeroIdeal R n = Ideal.span (Set.range fun p : Fin n × Fin n ↦
      (((genericPolyMatrix R n) ^ 2 : Matrix (Fin n) (Fin n) _) p.1 p.2)) := by
  rw [squareZeroIdeal]

/-- Universal coordinate ring `R[N_{ij}] / (N^2)` of `n × n` square-zero matrices over `R`. -/
abbrev SquareZeroRing : Type _ :=
  MvPolynomial (Fin n × Fin n) R ⧸ squareZeroIdeal R n

/-- Universal `n × n` square-zero matrix over `SquareZeroRing R n`. -/
noncomputable def universalSquareZero : Matrix (Fin n) (Fin n) (SquareZeroRing R n) :=
  (genericPolyMatrix R n).map (Ideal.Quotient.mk (squareZeroIdeal R n))

/-- Entrywise unfolding of `universalSquareZero`. -/
@[simp]
theorem universalSquareZero_apply (i j : Fin n) :
    universalSquareZero R n i j =
      Ideal.Quotient.mk (squareZeroIdeal R n) (MvPolynomial.X (i, j)) := by
  rw [universalSquareZero, Matrix.map_apply, genericPolyMatrix_apply]

/-- The universal matrix `universalSquareZero R n` squares to `0`. -/
@[simp]
theorem universalSquareZero_sq : (universalSquareZero R n) ^ 2 = 0 := by
  let q := Ideal.Quotient.mk (squareZeroIdeal R n)
  have hmap : (universalSquareZero R n) ^ 2 = q.mapMatrix ((genericPolyMatrix R n) ^ 2) := by
    rw [sq, sq, map_mul]; rfl
  ext i j
  rw [congrFun (congrFun hmap i) j, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨(i, j), rfl⟩

section UniversalProperty

variable {R n} {S : Type*} [CommRing S] [Algebra R S]

/-- `MvPolynomial.aeval` at a square-zero matrix vanishes on `squareZeroIdeal R n`. -/
theorem aeval_vanishes_squareZeroIdeal (N : Matrix (Fin n) (Fin n) S) (hN : N ^ 2 = 0) :
    squareZeroIdeal R n ≤
      RingHom.ker (MvPolynomial.aeval (R := R) fun p : Fin n × Fin n ↦ N p.1 p.2).toRingHom := by
  rw [squareZeroIdeal, Ideal.span_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  let ev := (MvPolynomial.aeval (R := R) fun p : Fin n × Fin n ↦ N p.1 p.2).toRingHom
  have hmap : ev.mapMatrix ((genericPolyMatrix R n) ^ 2) = 0 := by
    rw [sq, map_mul, show ev.mapMatrix (genericPolyMatrix R n) = N from
      map_aeval_genericPolyMatrix R n N, ← sq, hN]
  exact congrFun (congrFun hmap i) j

/-- Universal `R`-algebra homomorphism `SquareZeroRing R n →ₐ[R] S` sending
`universalSquareZero` to a given square-zero matrix `N` (`N ^ 2 = 0`). -/
noncomputable def squareZeroRingLift (N : Matrix (Fin n) (Fin n) S) (hN : N ^ 2 = 0) :
    SquareZeroRing R n →ₐ[R] S :=
  Ideal.Quotient.liftₐ (squareZeroIdeal R n)
    (MvPolynomial.aeval fun p : Fin n × Fin n ↦ N p.1 p.2)
    (fun _ hf ↦ aeval_vanishes_squareZeroIdeal N hN hf)

/-- `squareZeroRingLift N hN` maps `universalSquareZero R n` entrywise to `N`. -/
@[simp]
theorem squareZeroRingLift_universalSquareZero (N : Matrix (Fin n) (Fin n) S) (hN : N ^ 2 = 0) :
    (universalSquareZero R n).map (squareZeroRingLift N hN) = N := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.map_apply, universalSquareZero_apply]
  exact (Ideal.Quotient.lift_mk (squareZeroIdeal R n) _ _).trans (MvPolynomial.aeval_X _ (i, j))

/-- Universal property of `SquareZeroRing R n`: `R`-algebra homomorphisms
`SquareZeroRing R n →ₐ[R] S` biject with `{N : Matrix (Fin n) (Fin n) S // N ^ 2 = 0}`. -/
noncomputable def squareZeroRingAlgHomEquiv :
    (SquareZeroRing R n →ₐ[R] S) ≃ {N : Matrix (Fin n) (Fin n) S // N ^ 2 = 0} where
  toFun φ :=
    ⟨(universalSquareZero R n).map φ.toRingHom, by
      rw [sq, ← Matrix.map_mul, ← sq, universalSquareZero_sq, Matrix.map_zero _ (map_zero _)]⟩
  invFun N := squareZeroRingLift N.1 N.2
  left_inv φ := by
    apply Ideal.Quotient.algHom_ext; ext ⟨i, j⟩
    simpa using congrFun (congrFun (squareZeroRingLift_universalSquareZero
      ((universalSquareZero R n).map φ.toRingHom)
      (by rw [sq, ← Matrix.map_mul, ← sq, universalSquareZero_sq,
        Matrix.map_zero _ (map_zero _)])) i) j
  right_inv N := Subtype.ext (squareZeroRingLift_universalSquareZero N.1 N.2)

/-- Forward evaluation of `squareZeroRingAlgHomEquiv`. -/
@[simp]
theorem squareZeroRingAlgHomEquiv_apply (φ : SquareZeroRing R n →ₐ[R] S) :
    (squareZeroRingAlgHomEquiv φ).1 = (universalSquareZero R n).map φ.toRingHom := by
  rw [squareZeroRingAlgHomEquiv]; rfl

/-- Inverse evaluation of `squareZeroRingAlgHomEquiv`. -/
@[simp]
theorem squareZeroRingAlgHomEquiv_symm_apply (N : {N : Matrix (Fin n) (Fin n) S // N ^ 2 = 0}) :
    (squareZeroRingAlgHomEquiv (R := R) (S := S)).symm N = squareZeroRingLift N.1 N.2 := by
  rw [squareZeroRingAlgHomEquiv]; rfl

end UniversalProperty

end UniversalSquareZero

/-! ### Irreducibility of the Square-Zero Variety -/

section Irreducibility

private def diagSquareZeroMatrix {R : Type*} [CommRing R] {n : ℕ} (t : Fin (n / 2) → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if h : i.val % 2 = 0 ∧ j.val = i.val + 1 ∧ i.val < 2 * (n / 2) then
      t ⟨i.val / 2, by omega⟩
    else 0

private theorem diagSquareZeroMatrix_sq {R : Type*} [CommRing R] {n : ℕ} (t : Fin (n / 2) → R) :
    (diagSquareZeroMatrix t) ^ 2 = 0 := by
  rw [sq]; refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.zero_apply, diagSquareZeroMatrix, Matrix.of_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases h1 : i.val % 2 = 0 ∧ l.val = i.val + 1 ∧ i.val < 2 * (n / 2)
  · have h2 : ¬ (l.val % 2 = 0 ∧ j.val = l.val + 1 ∧ l.val < 2 * (n / 2)) := by omega
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2), mul_zero]
  · rw [dite_eq_right_of_eq_false (eq_false h1), zero_mul]

private theorem diagSquareZeroMatrix_eq_std {R : Type*} [CommRing R] {n s : ℕ} :
    diagSquareZeroMatrix (n := n) (fun r : Fin (n / 2) ↦ if r.val < s then (1 : R) else 0) =
      stdSquareZeroMatrix R n s := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [diagSquareZeroMatrix, stdSquareZeroMatrix_apply, Matrix.of_apply]
  by_cases h1 : i.val % 2 = 0 ∧ j.val = i.val + 1 ∧ i.val < 2 * (n / 2)
  · rw [dite_eq_left h1]
    by_cases hs : i.val < 2 * s
    · rw [ite_eq_left (by omega : i.val / 2 < s), ite_eq_left ⟨h1.1, h1.2.1, hs⟩]
    · rw [ite_eq_right (by omega : ¬ i.val / 2 < s),
        ite_eq_right (by omega : ¬ (i.val % 2 = 0 ∧ j.val = i.val + 1 ∧ i.val < 2 * s))]
  · rw [dite_eq_right h1,
      ite_eq_right (by omega : ¬ (i.val % 2 = 0 ∧ j.val = i.val + 1 ∧ i.val < 2 * s))]

/-- The radical of `squareZeroIdeal k n` is a prime ideal over any field `k`. -/
theorem isPrime_radical_squareZeroIdeal (k : Type*) [Field k] (n : ℕ) :
    (squareZeroIdeal k n).radical.IsPrime := by
  classical
  let K := AlgebraicClosure k
  let σ := (Fin n × Fin n) ⊕ Fin (n / 2)
  let Poly := MvPolynomial σ K
  let Y : Matrix (Fin n) (Fin n) Poly := Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))
  let D : Matrix (Fin n) (Fin n) Poly :=
    diagSquareZeroMatrix fun r ↦ MvPolynomial.X (Sum.inr r)
  have hYdet_ne : Y.det ≠ 0 := by
    intro h0
    let ev1 : Poly →+* K :=
      MvPolynomial.eval (Sum.elim
        (fun p : Fin n × Fin n ↦ (1 : Matrix (Fin n) (Fin n) K) p.1 p.2)
        (fun _ : Fin (n / 2) ↦ (0 : K)))
    have hmap : ev1.mapMatrix Y = 1 :=
      Matrix.ext fun i j ↦ by
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Y, Matrix.of_apply, ev1]
        rw [MvPolynomial.eval_X, Sum.elim_inl]
    have hdet1 : ev1 Y.det = 1 := by rw [RingHom.map_det, hmap, Matrix.det_one]
    rw [h0, map_zero] at hdet1
    exact zero_ne_one hdet1
  let B := Localization.Away Y.det
  have : IsDomain B :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hYdet_ne)
  let udet : Bˣ := (IsLocalization.Away.algebraMap_isUnit (S := B) Y.det).unit
  have hudet_val : (udet : B) = algebraMap Poly B Y.det :=
    (IsLocalization.Away.algebraMap_isUnit (S := B) Y.det).unit_spec
  let M_gen : Matrix (Fin n) (Fin n) B :=
    (↑udet⁻¹ : B) • (Y * D * Y.adjugate).map (algebraMap Poly B)
  let ψ : MvPolynomial (Fin n × Fin n) k →+* B :=
    (MvPolynomial.aeval (R := k) fun p : Fin n × Fin n ↦ M_gen p.1 p.2).toRingHom
  have hker : RingHom.ker ψ = (squareZeroIdeal k n).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K) (squareZeroIdeal k n)]
    apply le_antisymm
    · intro f hf
      rw [RingHom.mem_ker] at hf
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro m hm
      let M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ m (i, j)
      have hM_sq : M ^ 2 = 0 := by
        refine Matrix.ext fun i j ↦ ?_
        have hgen : (((genericPolyMatrix k n) ^ 2 : Matrix (Fin n) (Fin n) _) i j) ∈
            squareZeroIdeal k n := Ideal.subset_span ⟨(i, j), rfl⟩
        have hvan := hm _ hgen
        have hev : MvPolynomial.aeval m (((genericPolyMatrix k n) ^ 2) i j) = (M ^ 2) i j := by
          simp [M, sq, Matrix.mul_apply]
        exact hev.symm.trans hvan
      obtain ⟨P, hP⟩ := exists_conj_stdSquareZeroMatrix M hM_sq
      let t : Fin (n / 2) → K := fun r ↦ if r.val < M.rank then 1 else 0
      have hDt : diagSquareZeroMatrix t = stdSquareZeroMatrix K n M.rank :=
        diagSquareZeroMatrix_eq_std
      let Q : Matrix (Fin n) (Fin n) K := P⁻¹.val
      have hQdet_unit : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp P⁻¹.isUnit
      let evPt : Poly →+* K :=
        MvPolynomial.eval (Sum.elim (fun p : Fin n × Fin n ↦ Q p.1 p.2) t)
      have hY_ev : evPt.mapMatrix Y = Q :=
        Matrix.ext fun i j ↦ by
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Y, Matrix.of_apply, evPt]
          rw [MvPolynomial.eval_X, Sum.elim_inl]
      have hD_ev : evPt.mapMatrix D = diagSquareZeroMatrix t :=
        Matrix.ext fun i j ↦ by
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, D, diagSquareZeroMatrix,
            Matrix.of_apply]
          split_ifs
          · dsimp only [evPt]; rw [MvPolynomial.eval_X, Sum.elim_inr]
          · exact map_zero evPt
      have hdet_ev : IsUnit (evPt Y.det) := by rw [RingHom.map_det, hY_ev]; exact hQdet_unit
      let liftPt : B →+* K := IsLocalization.Away.lift Y.det hdet_ev
      have hlift_alg : ∀ p : Poly, liftPt (algebraMap Poly B p) = evPt p :=
        IsLocalization.Away.lift_eq Y.det hdet_ev
      have hlift_udet_inv : liftPt (↑udet⁻¹ : B) = ↑hQdet_unit.unit⁻¹ := by
        apply hQdet_unit.unit.mul_right_inj.mp
        have hu1 : (hQdet_unit.unit : K) * liftPt (↑udet⁻¹ : B) =
            liftPt ((udet : B) * (↑udet⁻¹ : B)) := by
          rw [map_mul, hudet_val, hlift_alg]
          congr 1
          exact ((RingHom.map_det evPt Y).trans (congrArg Matrix.det hY_ev)).symm
        rw [hu1, Units.mul_inv, map_one, Units.mul_inv]
      have hMgen_ev : M_gen.map liftPt = M := by
        have hQinv : (↑hQdet_unit.unit⁻¹ : K) • Q.adjugate = P.val := by
          have hmul : Q * ((↑hQdet_unit.unit⁻¹ : K) • Q.adjugate) = 1 := by
            rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hQdet_unit.val_inv_mul, one_smul]
          calc (↑hQdet_unit.unit⁻¹ : K) • Q.adjugate
              = P.val * (Q * ((↑hQdet_unit.unit⁻¹ : K) • Q.adjugate)) := by
                  rw [← Matrix.mul_assoc,
                    show P.val * Q = 1 by rw [← Units.val_mul, mul_inv_cancel, Units.val_one],
                    Matrix.one_mul]
            _ = P.val := by rw [hmul, Matrix.mul_one]
        have hprod : ((Y * D * Y.adjugate).map (algebraMap Poly B)).map liftPt =
            Q * diagSquareZeroMatrix t * Q.adjugate := by
          have hcomp : ((Y * D * Y.adjugate).map (algebraMap Poly B)).map liftPt =
              evPt.mapMatrix (Y * D * Y.adjugate) :=
            Matrix.ext fun i j ↦ by
              simp only [Matrix.map_apply, RingHom.mapMatrix_apply]; exact hlift_alg _
          rw [hcomp, map_mul, map_mul, hY_ev, hD_ev, RingHom.map_adjugate, hY_ev]
        have hsmul : M_gen.map liftPt =
            (↑hQdet_unit.unit⁻¹ : K) • (Q * diagSquareZeroMatrix t * Q.adjugate) :=
          Matrix.ext fun i j ↦ by
            simp only [M_gen, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
              hlift_udet_inv]
            exact congrArg (_ * ·) (congrFun (congrFun hprod i) j)
        rw [hsmul, ← Matrix.mul_smul, hQinv, hDt, ← hP]
        calc Q * (P.val * M * P⁻¹.val) * P.val
            = (P⁻¹.val * P.val) * M * (P⁻¹.val * P.val) := by simp only [Q, Matrix.mul_assoc]
          _ = M := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_one]
      let liftAlg : B →ₐ[k] K :=
        { liftPt with
          commutes' := fun c ↦ by
            change liftPt (algebraMap k B c) = algebraMap k K c
            rw [IsScalarTower.algebraMap_apply k Poly B, hlift_alg,
              IsScalarTower.algebraMap_apply k K Poly, MvPolynomial.algebraMap_eq]
            exact MvPolynomial.eval_C _ }
      have heq : MvPolynomial.aeval (R := k) m =
          liftAlg.comp (MvPolynomial.aeval (R := k) fun p : Fin n × Fin n ↦ M_gen p.1 p.2) := by
        ext ⟨i, j⟩
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
        change m (i, j) = liftPt (M_gen i j)
        exact (congrFun (congrFun hMgen_ev i) j).symm
      have hval : MvPolynomial.aeval m f = liftPt (ψ f) := congrFun (congrArg DFunLike.coe heq) f
      rw [hval, hf, map_zero]
    · rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K)]
      have hMgen_sq : M_gen ^ 2 = 0 := by
        have hYD_sq : (Y * D * Y.adjugate) * (Y * D * Y.adjugate) = 0 := by
          have hadj : Y.adjugate * Y = Y.det • 1 := Matrix.adjugate_mul Y
          have hDD : D * D = 0 := by simpa [sq] using diagSquareZeroMatrix_sq _
          calc (Y * D * Y.adjugate) * (Y * D * Y.adjugate)
              = Y * D * (Y.adjugate * Y) * D * Y.adjugate := by simp only [Matrix.mul_assoc]
            _ = Y.det • (Y * (D * D) * Y.adjugate) := by
                rw [hadj, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hDD, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
        rw [sq]; ext i j
        have hmap_mul : ((Y * D * Y.adjugate).map (algebraMap Poly B) *
            (Y * D * Y.adjugate).map (algebraMap Poly B)) = 0 := by
          rw [← Matrix.map_mul, hYD_sq, Matrix.map_zero _ (map_zero _)]
        simp only [M_gen, Matrix.smul_mul, Matrix.mul_smul, hmap_mul, smul_zero,
          Matrix.zero_apply]
      exact (RingHom.ker_isPrime (f := ψ)).isRadical.radical_le_iff.mpr
        (aeval_vanishes_squareZeroIdeal M_gen hMgen_sq)
  rw [← hker]
  exact RingHom.ker_isPrime (f := ψ)

/-- **Irreducibility of the square-zero variety** (`lem:real-special`): over any field `k`, the
nilradical of `SquareZeroRing k n` is a prime ideal. -/
theorem isPrime_nilradical_squareZeroRing (k : Type*) [Field k] (n : ℕ) :
    (nilradical (SquareZeroRing k n)).IsPrime := by
  have hpre : (nilradical (SquareZeroRing k n)).comap
      (Ideal.Quotient.mk (squareZeroIdeal k n)) = (squareZeroIdeal k n).radical := by
    ext f
    simp only [Ideal.mem_comap, mem_nilradical, IsNilpotent, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_radical_iff]
  have hmap : nilradical (SquareZeroRing k n) =
      (squareZeroIdeal k n).radical.map (Ideal.Quotient.mk (squareZeroIdeal k n)) := by
    rw [← hpre, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  rw [hmap]
  have := isPrime_radical_squareZeroIdeal k n
  exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact Ideal.le_radical)

/-- Over any field `k`, `PrimeSpectrum (SquareZeroRing k n)` is an irreducible space. -/
instance instIrreducibleSpacePrimeSpectrumSquareZeroRing (k : Type*) [Field k] (n : ℕ) :
    IrreducibleSpace (PrimeSpectrum (SquareZeroRing k n)) :=
  PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mpr
    (isPrime_nilradical_squareZeroRing k n)

/-- The reduced quotient `SquareZeroRing k n ⧸ nilradical (SquareZeroRing k n)` is an integral
domain. -/
instance instIsDomainReducedSquareZeroRing (k : Type*) [Field k] (n : ℕ) :
    IsDomain (SquareZeroRing k n ⧸ nilradical (SquareZeroRing k n)) := by
  have := isPrime_nilradical_squareZeroRing k n
  exact (Ideal.Quotient.isDomain_iff_prime _).mpr inferInstance

/-- `SquareZeroRing k n` has a unique minimal prime ideal, namely its nilradical. -/
theorem minimalPrimes_squareZeroRing_eq_singleton (k : Type*) [Field k] (n : ℕ) :
    minimalPrimes (SquareZeroRing k n) = {nilradical (SquareZeroRing k n)} := by
  have hp := isPrime_nilradical_squareZeroRing k n
  ext P
  simp only [minimalPrimes, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨⟨hP, _⟩, hmin⟩ ↦
      le_antisymm (hmin ⟨hp, bot_le⟩ (nilradical_le_prime P)) (nilradical_le_prime P),
    fun h ↦ h ▸ ⟨⟨hp, bot_le⟩, fun Q ⟨hQ, _⟩ _ ↦ nilradical_le_prime Q⟩⟩

end Irreducibility

/-! ### Exact Global Krull Dimension of `SquareZeroRing k n` -/

section GlobalDimension

private theorem le_ringKrullDim_squareZeroRing (k : Type*) [Field k] (n : ℕ) :
    ((n ^ 2 / 2 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (SquareZeroRing k n) := by
  classical
  set q := n / 2
  set p := n - q
  have hpq : p + q = n := by omega
  let VarAB := (Fin p × Fin q) ⊕ (Fin q × Fin p)
  let PolyAB := MvPolynomial VarAB k
  let eIdx : Fin p ⊕ Fin q ≃ Fin n := finSumFinEquiv.trans (finCongr hpq)
  let emb : Fin q → Fin p := fun i ↦ ⟨i.val, by omega⟩
  let A : Matrix (Fin p) (Fin q) PolyAB := Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))
  let B : Matrix (Fin q) (Fin p) PolyAB := Matrix.of fun i j ↦ MvPolynomial.X (Sum.inr (i, j))
  let Mblk : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) PolyAB :=
    Matrix.fromBlocks (-(A * B)) A (-(B * A * B)) (B * A)
  have hMblk_sq : Mblk ^ 2 = 0 := by
    rw [sq]; simp only [Mblk, Matrix.fromBlocks_multiply]
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.fromBlocks, Matrix.mul_assoc]
  let M : Matrix (Fin n) (Fin n) PolyAB := Matrix.reindex eIdx eIdx Mblk
  have hM_sq : M ^ 2 = 0 := by
    have hm : M * M = Matrix.reindex eIdx eIdx (Mblk * Mblk) := by
      simp only [M, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [sq, hm, ← sq, hMblk_sq]; exact Matrix.ext fun _ _ ↦ by simp
  let φ : SquareZeroRing k n →ₐ[k] PolyAB := squareZeroRingLift M hM_sq
  have hφM : (universalSquareZero k n).map φ.toRingHom = M :=
    squareZeroRingLift_universalSquareZero M hM_sq
  let U0 : Matrix (Fin q) (Fin q) (SquareZeroRing k n) :=
    (universalSquareZero k n).submatrix
      (fun i ↦ eIdx (Sum.inl (emb i))) (fun j ↦ eIdx (Sum.inr j))
  let A0 : Matrix (Fin q) (Fin q) PolyAB := A.submatrix emb id
  have hφU0 : U0.map φ.toRingHom = A0 := by
    refine Matrix.ext fun i j ↦ ?_
    have hij := congrFun (congrFun hφM (eIdx (Sum.inl (emb i)))) (eIdx (Sum.inr j))
    have h1 : φ (U0 i j) = M (eIdx (Sum.inl (emb i))) (eIdx (Sum.inr j)) := by
      simpa [U0] using hij
    have h2 : M (eIdx (Sum.inl (emb i))) (eIdx (Sum.inr j)) = A0 i j := by simp [M, Mblk, A0]
    exact h1.trans h2
  have hφ_det : φ U0.det = A0.det := by
    have := RingHom.map_det φ.toRingHom U0
    rwa [show φ.toRingHom.mapMatrix U0 = U0.map φ.toRingHom from rfl, hφU0] at this
  have hA0_ne : A0.det ≠ 0 := by
    intro h0
    let ev0 : PolyAB →+* k :=
      MvPolynomial.eval (Sum.elim
        (fun x : Fin p × Fin q ↦ if x.1.val = x.2.val then (1 : k) else 0)
        (fun _ : Fin q × Fin p ↦ (0 : k)))
    have hmap : ev0.mapMatrix A0 = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, A0, Matrix.submatrix_apply, A,
        Matrix.of_apply, id_eq, ev0]
      rw [MvPolynomial.eval_X, Sum.elim_inl]
      by_cases hij : i = j
      · subst hij; simp [emb]
      · have hne : i.val ≠ j.val := fun hv ↦ hij (Fin.ext hv)
        simp [emb, hij, hne]
    have hdet1 : ev0 A0.det = 1 := by rw [RingHom.map_det, hmap, Matrix.det_one]
    rw [h0, map_zero] at hdet1; exact zero_ne_one hdet1
  let LocS := Localization.Away U0.det
  let LocP := Localization.Away A0.det
  have huA0 : IsUnit (algebraMap PolyAB LocP (φ U0.det)) := by
    rw [hφ_det]; exact IsLocalization.Away.algebraMap_isUnit A0.det
  let ψ : LocS →+* LocP :=
    IsLocalization.Away.lift U0.det (g := (algebraMap PolyAB LocP).comp φ.toRingHom) huA0
  have hψ_alg : ∀ x : SquareZeroRing k n,
      ψ (algebraMap (SquareZeroRing k n) LocS x) = algebraMap PolyAB LocP (φ x) :=
    IsLocalization.Away.lift_eq U0.det huA0
  let ψAlg : LocS →ₐ[k] LocP :=
    { ψ with
      commutes' := fun c ↦ by
        change ψ (algebraMap k LocS c) = algebraMap k LocP c
        rw [IsScalarTower.algebraMap_apply k (SquareZeroRing k n) LocS, hψ_alg,
          AlgHom.commutes, ← IsScalarTower.algebraMap_apply k PolyAB LocP] }
  have hψ_surj : Function.Surjective ψ := by
    have hA_in : ∀ (i : Fin p) (j : Fin q),
        algebraMap PolyAB LocP (A i j) ∈ ψAlg.range := fun i j ↦ by
      refine ⟨algebraMap _ LocS
        (universalSquareZero k n (eIdx (Sum.inl i)) (eIdx (Sum.inr j))), ?_⟩
      change ψ _ = _; rw [hψ_alg]
      have hij := congrFun (congrFun hφM (eIdx (Sum.inl i))) (eIdx (Sum.inr j))
      have h1 : φ (universalSquareZero k n (eIdx (Sum.inl i)) (eIdx (Sum.inr j))) =
          M (eIdx (Sum.inl i)) (eIdx (Sum.inr j)) := by simpa using hij
      have h2 : M (eIdx (Sum.inl i)) (eIdx (Sum.inr j)) = A i j := by simp [M, Mblk]
      exact congrArg (algebraMap PolyAB LocP) (h1.trans h2)
    let uP : LocPˣ := (IsLocalization.Away.algebraMap_isUnit (S := LocP) A0.det).unit
    have huP_val : (uP : LocP) = algebraMap PolyAB LocP A0.det :=
      (IsLocalization.Away.algebraMap_isUnit (S := LocP) A0.det).unit_spec
    have hdet_inv_in : (↑uP⁻¹ : LocP) ∈ ψAlg.range := by
      let uS : LocSˣ := (IsLocalization.Away.algebraMap_isUnit (S := LocS) U0.det).unit
      have huS_val : (uS : LocS) = algebraMap _ LocS U0.det :=
        (IsLocalization.Away.algebraMap_isUnit (S := LocS) U0.det).unit_spec
      refine ⟨(↑uS⁻¹ : LocS), ?_⟩
      apply uP.mul_right_inj.mp; rw [Units.mul_inv]
      have huP_ψ : (uP : LocP) = ψ (uS : LocS) := by
        rw [huP_val, huS_val, hψ_alg, hφ_det]
      change (uP : LocP) * ψ (↑uS⁻¹ : LocS) = 1
      rw [huP_ψ, ← map_mul, Units.mul_inv, map_one]
    have hAB_in : ∀ (i : Fin q) (j : Fin p),
        algebraMap PolyAB LocP ((-(A * B)) (emb i) j) ∈ ψAlg.range := fun i j ↦ by
      refine ⟨algebraMap _ LocS
        (universalSquareZero k n (eIdx (Sum.inl (emb i))) (eIdx (Sum.inl j))), ?_⟩
      change ψ _ = _; rw [hψ_alg]
      have hij := congrFun (congrFun hφM (eIdx (Sum.inl (emb i)))) (eIdx (Sum.inl j))
      have h1 : φ (universalSquareZero k n (eIdx (Sum.inl (emb i))) (eIdx (Sum.inl j))) =
          M (eIdx (Sum.inl (emb i))) (eIdx (Sum.inl j)) := by simpa using hij
      have h2 : M (eIdx (Sum.inl (emb i))) (eIdx (Sum.inl j)) = (-(A * B)) (emb i) j := by
        simp [M, Mblk]
      exact congrArg (algebraMap PolyAB LocP) (h1.trans h2)
    have hB_in : ∀ (i : Fin q) (j : Fin p),
        algebraMap PolyAB LocP (B i j) ∈ ψAlg.range := fun i j ↦ by
      have hid : A0.det * B i j = -(∑ l : Fin q, A0.adjugate i l * (-(A * B)) (emb l) j) := by
        have h1 : A0 * B = (A * B).submatrix emb id :=
          Matrix.ext fun r c ↦ by simp [A0, Matrix.mul_apply]
        have h2 : (A0.adjugate * (A0 * B)) i j = A0.det * B i j := by
          rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
            Matrix.smul_apply, smul_eq_mul]
        rw [← h2, h1, Matrix.mul_apply]; simp [Matrix.submatrix_apply]
      have hBi : algebraMap PolyAB LocP (B i j) =
          (↑uP⁻¹ : LocP) * algebraMap PolyAB LocP (A0.det * B i j) := by
        rw [map_mul, ← huP_val, ← mul_assoc, Units.inv_mul, one_mul]
      rw [hBi, hid, map_neg, map_sum]
      refine ψAlg.range.mul_mem hdet_inv_in
        (ψAlg.range.neg_mem (ψAlg.range.sum_mem fun l _ ↦ ?_))
      rw [map_mul]
      refine ψAlg.range.mul_mem ?_ (hAB_in l j)
      have hmap_adj : algebraMap PolyAB LocP (A0.adjugate i l) =
          (A0.map (algebraMap PolyAB LocP)).adjugate i l := by
        simpa using congrFun (congrFun (RingHom.map_adjugate (algebraMap PolyAB LocP) A0) i) l
      rw [hmap_adj]
      exact mem_subalgebra_adjugate ψAlg.range _ (fun r c ↦ hA_in (emb r) c) i l
    exact surjective_away_lift_of_generators (P := PolyAB) (g := A0.det) ψAlg (fun f ↦ by
      induction f using MvPolynomial.induction_on with
      | C c =>
          rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply k PolyAB LocP]
          exact ψAlg.range.algebraMap_mem c
      | add f₁ f₂ ih₁ ih₂ => rw [map_add]; exact ψAlg.range.add_mem ih₁ ih₂
      | mul_X f₁ v ih =>
          rw [map_mul]
          exact ψAlg.range.mul_mem ih
            (v.casesOn (fun r ↦ hA_in r.1 r.2) (fun r ↦ hB_in r.1 r.2))) hdet_inv_in
  have hdim_LocP : ringKrullDim LocP = (n ^ 2 / 2 : ℕ) := by
    rw [TauCeti.ringKrullDim_localization_away k hA0_ne LocP,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add]
    have hcard : Nat.card VarAB = n ^ 2 / 2 := by
      simp only [VarAB, Nat.card_sum, Nat.card_prod, Nat.card_fin]
      calc p * q + q * p = 2 * q * p := by ring
        _ = n ^ 2 / 2 := two_mul_div_two_mul_sub_eq_sq_div_two n
    rw [hcard]
  have hle1 : ringKrullDim LocP ≤ ringKrullDim LocS := ringKrullDim_le_of_surjective ψ hψ_surj
  have hle2 : ringKrullDim LocS ≤ ringKrullDim (SquareZeroRing k n) := by
    have hmono : Monotone (PrimeSpectrum.comap (algebraMap (SquareZeroRing k n) LocS)) :=
      fun _ _ h ↦ Ideal.comap_mono h
    exact Order.krullDim_le_of_strictMono _
      (hmono.strictMono_of_injective
        (PrimeSpectrum.localization_comap_injective LocS (Submonoid.powers U0.det)))
  exact hdim_LocP ▸ hle1.trans hle2

private theorem exists_finset_card_le_entries_mem_adjoin_of_sq_eq_zero
    {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hM : M ^ 2 = 0) :
    ∃ S : Finset K, S.card ≤ n ^ 2 / 2 ∧
      ∀ i j : Fin n, M i j ∈ Algebra.adjoin k (S : Set K) := by
  classical
  set r := M.rank
  have h2r : 2 * r ≤ n := two_mul_rank_le_of_sq_eq_zero hM
  obtain ⟨rows, cols, hdet⟩ := exists_submatrix_det_ne_zero_of_rank M
  set M0 : Matrix (Fin r) (Fin r) K := M.submatrix rows cols
  have hrows_inj : Function.Injective rows := by
    by_contra hnot
    rw [Function.not_injective_iff] at hnot
    obtain ⟨a, b, hab, hne⟩ := hnot
    exact hdet (Matrix.det_zero_of_row_eq hne (by ext j; simp [M0, hab]))
  let U : Matrix (Fin n) (Fin r) K := M.submatrix id cols * M0⁻¹
  let V : Matrix (Fin r) (Fin n) K := M.submatrix rows id
  have hU_rows : U.submatrix rows id = 1 := by
    have hsub : (M.submatrix id cols * M0⁻¹).submatrix rows id = M0 * M0⁻¹ := by ext i j; rfl
    rw [show U = M.submatrix id cols * M0⁻¹ from rfl, hsub, Matrix.mul_nonsing_inv _ hdet.isUnit]
  have hU_indep : LinearIndependent K U.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have ha := congrFun hc (rows a)
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul] at ha
    have hUa : ∀ b : Fin r, U (rows a) b = (1 : Matrix (Fin r) (Fin r) K) a b :=
      fun b ↦ congrFun (congrFun hU_rows a) b
    simpa [hUa, Matrix.one_apply, mul_ite] using ha
  have hU_range : Submodule.span K (Set.range U.col) = Submodule.span K (Set.range M.col) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      have hcol : U.col b = ∑ a : Fin r, M0⁻¹ a b • M.col (cols a) := by
        ext i
        simp only [U, Matrix.col_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      rw [hcol]
      exact Submodule.sum_mem _ fun a _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · rw [finrank_span_eq_card hU_indep, Fintype.card_fin, ← M.rank_eq_finrank_span_cols]
  have hM_eq_UV : M = U * V := by
    ext i j
    have hmem : M.col j ∈ Submodule.span K (Set.range U.col) := by
      rw [hU_range]; exact Submodule.subset_span ⟨j, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc_eq : c = fun b ↦ V b j := by
      ext a
      have ha := congrFun hc (rows a)
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul] at ha
      have hUa : ∀ b : Fin r, U (rows a) b = (1 : Matrix (Fin r) (Fin r) K) a b :=
        fun b ↦ congrFun (congrFun hU_rows a) b
      simpa [hUa, V, Matrix.one_apply, mul_ite] using ha
    have hij := congrFun hc i
    rw [hc_eq] at hij
    simpa [Matrix.mul_apply, Matrix.col_apply, mul_comm] using hij.symm
  have hVU : V * U = 0 := by
    have h0 : U * (V * U) * V = 0 := by
      calc U * (V * U) * V = (U * V) * (U * V) := by simp only [Matrix.mul_assoc]
        _ = M ^ 2 := by rw [← hM_eq_UV, sq]
        _ = 0 := hM
    have h1 : (V * U) * V = 0 := by
      have hsub := congrArg (fun X : Matrix (Fin n) (Fin n) K ↦ X.submatrix rows id) h0
      have lhs : (U * (V * U) * V).submatrix rows id =
          (U.submatrix rows id) * ((V * U) * V) := by
        ext a j; simp [Matrix.mul_assoc, Matrix.mul_apply]
      rwa [lhs, hU_rows, Matrix.one_mul] at hsub
    have h2 : (V * U) * M0 = 0 := by
      have hsub := congrArg (fun X : Matrix (Fin r) (Fin n) K ↦ X.submatrix id cols) h1
      have lhs : ((V * U) * V).submatrix id cols = (V * U) * M0 := by
        ext a b; simp [V, M0, Matrix.mul_apply]
      rwa [lhs] at hsub
    calc V * U = (V * U) * (M0 * M0⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdet.isUnit, Matrix.mul_one]
      _ = ((V * U) * M0) * M0⁻¹ := by rw [← Matrix.mul_assoc]
      _ = 0 := by rw [h2, Matrix.zero_mul]
  let I : Finset (Fin n) := Finset.univ.image rows
  have hIc_card : Iᶜ.card = n - r := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ hrows_inj,
      Finset.card_univ, Fintype.card_fin]
  let S_U : Finset K := (Iᶜ ×ˢ (Finset.univ : Finset (Fin r))).image fun p ↦ U p.1 p.2
  let S_V : Finset K := ((Finset.univ : Finset (Fin r)) ×ˢ Iᶜ).image fun p ↦ V p.1 p.2
  let S : Finset K := S_U ∪ S_V
  have hS_card : S.card ≤ n ^ 2 / 2 := by
    calc S.card ≤ S_U.card + S_V.card := Finset.card_union_le _ _
      _ ≤ (Iᶜ ×ˢ (Finset.univ : Finset (Fin r))).card +
            ((Finset.univ : Finset (Fin r)) ×ˢ Iᶜ).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = (n - r) * r + r * (n - r) := by simp [Finset.card_product, hIc_card]
      _ = 2 * r * (n - r) := by ring
      _ ≤ n ^ 2 / 2 := two_mul_mul_sub_le_sq_div_two h2r
  have hU_mem (i : Fin n) (b : Fin r) : U i b ∈ Algebra.adjoin k (S : Set K) := by
    by_cases hi : i ∈ I
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
      have h1 : U (rows a) b = (1 : Matrix (Fin r) (Fin r) K) a b :=
        congrFun (congrFun hU_rows a) b
      rw [h1]; by_cases hab : a = b <;> simp [Matrix.one_apply, hab, zero_mem, one_mem]
    · exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(i, b), Finset.mem_product.mpr
          ⟨Finset.mem_compl.mpr hi, Finset.mem_univ b⟩, rfl⟩)))
  have hV_mem (a : Fin r) (j : Fin n) : V a j ∈ Algebra.adjoin k (S : Set K) := by
    by_cases hj : j ∈ I
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
      have h0 : ∑ l : Fin n, V a l * U l b = 0 := congrFun (congrFun hVU a) b
      rw [← Finset.sum_add_sum_compl I] at h0
      have hsumI : ∑ l ∈ I, V a l * U l b = V a (rows b) := by
        rw [Finset.sum_eq_single (rows b)]
        · have hub : U (rows b) b = 1 := by simpa using congrFun (congrFun hU_rows b) b
          rw [hub, mul_one]
        · intro l hl hne
          obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hl
          have hcb : c ≠ b := fun h ↦ hne (h ▸ rfl)
          have huc : U (rows c) b = 0 := by
            simpa [Matrix.one_apply, hcb] using congrFun (congrFun hU_rows c) b
          rw [huc, mul_zero]
        · intro hm; exact (hm (Finset.mem_image_of_mem _ (Finset.mem_univ b))).elim
      rw [hsumI] at h0
      rw [eq_neg_of_add_eq_zero_left h0]
      refine Subalgebra.neg_mem _
        (Subalgebra.sum_mem _ fun l hl ↦ Subalgebra.mul_mem _ ?_ (hU_mem l b))
      exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(a, l),
          Finset.mem_product.mpr ⟨Finset.mem_univ a, hl⟩, rfl⟩)))
    · exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(a, j), Finset.mem_product.mpr
          ⟨Finset.mem_univ a, Finset.mem_compl.mpr hj⟩, rfl⟩)))
  refine ⟨S, hS_card, fun i j ↦ ?_⟩
  rw [hM_eq_UV, Matrix.mul_apply]
  exact Subalgebra.sum_mem _ fun b _ ↦ Subalgebra.mul_mem _ (hU_mem i b) (hV_mem b j)

private theorem ringKrullDim_le_of_finset_adjoin
    {k : Type*} {T K : Type*} [Field k] [CommRing T] [IsDomain T] [Algebra k T]
    [Algebra.FiniteType k T] [Field K] [Algebra k K] [Algebra T K] [IsScalarTower k T K]
    [IsFractionRing T K] (S : Finset K) {d : ℕ} (hd : S.card ≤ d)
    (hT : ∀ t : T, algebraMap T K t ∈ Algebra.adjoin k (S : Set K)) :
    ringKrullDim T ≤ (d : ℕ) := by
  let A_sub := Algebra.adjoin k (S : Set K)
  let T_sub : Subalgebra k K := (IsScalarTower.toAlgHom k T K).range
  have hle : T_sub ≤ A_sub := by rintro _ ⟨t, rfl⟩; exact hT t
  let inc : T_sub →ₐ[k] A_sub := Subalgebra.inclusion hle
  have hinc_inj : Function.Injective inc := Subalgebra.inclusion_injective hle
  let eT : T ≃ₐ[k] T_sub :=
    AlgEquiv.ofInjective (IsScalarTower.toAlgHom k T K) (IsFractionRing.injective T K)
  let polyToA : MvPolynomial S k →ₐ[k] A_sub :=
    (MvPolynomial.aeval ((↑) : S → K)).codRestrict A_sub fun p ↦ by
      have hmem : (MvPolynomial.aeval (R := k) ((↑) : S → K)) p ∈
          (MvPolynomial.aeval (R := k) ((↑) : S → K)).range := ⟨p, rfl⟩
      rwa [MvPolynomial.aeval_range, Subtype.range_coe] at hmem
  have hpoly_surj : Function.Surjective polyToA := fun y ↦ by
    have hy : (y : K) ∈ (MvPolynomial.aeval (R := k) ((↑) : S → K)).range := by
      rw [MvPolynomial.aeval_range, Subtype.range_coe]; exact y.2
    rcases hy with ⟨p, hp⟩
    exact ⟨p, Subtype.ext hp⟩
  have h1 : (Algebra.trdeg k T).toNat = (Algebra.trdeg k T_sub).toNat := by
    rw [← Cardinal.toNat_lift, eT.lift_trdeg_eq, Cardinal.toNat_lift]
  have h2 : Algebra.trdeg k T_sub ≤ Algebra.trdeg k A_sub :=
    trdeg_le_of_injective inc hinc_inj
  have h3_lift := lift_trdeg_le_of_surjective polyToA hpoly_surj
  rw [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_coe_finset, Cardinal.lift_natCast,
    Cardinal.lift_natCast] at h3_lift
  have h3 : Algebra.trdeg k A_sub ≤ (S.card : Cardinal) := by
    simpa [Cardinal.lift_le] using h3_lift
  have hfin : (Algebra.trdeg k T).toNat ≤ S.card := by
    rw [h1]
    simpa using Cardinal.toNat_le_toNat (h2.trans h3) (by simp [Cardinal.natCast_lt_aleph0])
  rw [TauCeti.ringKrullDim_eq_toNat_trdeg k T]
  exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (hfin.trans hd))

private theorem ringKrullDim_squareZeroRing_le (k : Type*) [Field k] (n : ℕ) :
    ringKrullDim (SquareZeroRing k n) ≤ (n ^ 2 / 2 : ℕ) := by
  classical
  let T := SquareZeroRing k n ⧸ nilradical (SquareZeroRing k n)
  let K := FractionRing T
  rw [← TauCeti.ringKrullDim_quotient_nilradical (SquareZeroRing k n)]
  let π : SquareZeroRing k n →ₐ[k] T :=
    Ideal.Quotient.mkₐ k (nilradical (SquareZeroRing k n))
  let ι : T →ₐ[k] K := IsScalarTower.toAlgHom k T K
  let M : Matrix (Fin n) (Fin n) K := (universalSquareZero k n).map (ι.comp π).toRingHom
  have hM_sq : M ^ 2 = 0 := by
    rw [sq, ← Matrix.map_mul, ← sq, universalSquareZero_sq, Matrix.map_zero _ (map_zero _)]
  obtain ⟨S, hS_card, hM_mem⟩ :=
    exists_finset_card_le_entries_mem_adjoin_of_sq_eq_zero (k := k) M hM_sq
  refine ringKrullDim_le_of_finset_adjoin (k := k) (T := T) (K := K) S hS_card fun t ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective t
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction f using MvPolynomial.induction_on with
  | C c =>
      have hc : algebraMap T K (Ideal.Quotient.mk (nilradical (SquareZeroRing k n))
          (Ideal.Quotient.mk (squareZeroIdeal k n) (MvPolynomial.C c))) =
          algebraMap k K c := by
        rw [← MvPolynomial.algebraMap_eq]
        change (ι.comp π) (algebraMap k (SquareZeroRing k n) c) = algebraMap k K c
        exact (ι.comp π).commutes c
      rw [hc]
      exact (Algebra.adjoin k (S : Set K)).algebraMap_mem c
  | add f₁ f₂ ih₁ ih₂ =>
      simp only [map_add] at ih₁ ih₂ ⊢
      exact (Algebra.adjoin k (S : Set K)).add_mem ih₁ ih₂
  | mul_X f₁ p ih =>
      simp only [map_mul] at ih ⊢
      refine (Algebra.adjoin k (S : Set K)).mul_mem ih ?_
      have hp : algebraMap T K (Ideal.Quotient.mk (nilradical (SquareZeroRing k n))
          (Ideal.Quotient.mk (squareZeroIdeal k n) (MvPolynomial.X p))) = M p.1 p.2 := by
        change (ι.comp π) (universalSquareZero k n p.1 p.2) = M p.1 p.2
        simp [M]
      rw [hp]
      exact hM_mem p.1 p.2

/-- **Exact global Krull dimension of the square-zero coordinate ring**:
over any field `k`, `ringKrullDim (SquareZeroRing k n) = (n ^ 2 / 2 : ℕ)`. -/
theorem ringKrullDim_squareZeroRing (k : Type*) [Field k] (n : ℕ) :
    ringKrullDim (SquareZeroRing k n) = (n ^ 2 / 2 : ℕ) :=
  le_antisymm (ringKrullDim_squareZeroRing_le k n) (le_ringKrullDim_squareZeroRing k n)

/-- `PrimeSpectrum (SquareZeroRing k n)` is pure-dimensional of dimension `n ^ 2 / 2`. -/
theorem isPureDimensional_squareZeroRing (k : Type*) [Field k] (n : ℕ) :
    TauCeti.IsPureDimensional (n ^ 2 / 2) (PrimeSpectrum (SquareZeroRing k n)) := by
  rw [TauCeti.isPureDimensional_primeSpectrum_iff, minimalPrimes_squareZeroRing_eq_singleton]
  intro P hP
  rw [Set.mem_singleton_iff.mp hP, TauCeti.ringKrullDim_quotient_nilradical,
    ringKrullDim_squareZeroRing]

end GlobalDimension

/-! ### Local and Completed Dimensions at `k`-Rational Square-Zero Points -/

section LocalAndCompletedDimension

/-- Maximal ideal of `SquareZeroRing k n` attached to a `k`-rational square-zero matrix `M₀`. -/
noncomputable def squareZeroPointIdeal {k : Type*} [Field k] {n : ℕ}
    (M₀ : Matrix (Fin n) (Fin n) k) (hM₀ : M₀ ^ 2 = 0) : Ideal (SquareZeroRing k n) :=
  RingHom.ker (squareZeroRingLift M₀ hM₀).toRingHom

/-- Definitional unfolding of `squareZeroPointIdeal`. -/
theorem squareZeroPointIdeal_def {k : Type*} [Field k] {n : ℕ}
    (M₀ : Matrix (Fin n) (Fin n) k) (hM₀ : M₀ ^ 2 = 0) :
    squareZeroPointIdeal M₀ hM₀ = RingHom.ker (squareZeroRingLift M₀ hM₀).toRingHom := by
  rw [squareZeroPointIdeal]

/-- `squareZeroPointIdeal M₀ hM₀` is a maximal ideal of `SquareZeroRing k n`. -/
instance instIsMaximalSquareZeroPointIdeal {k : Type*} [Field k] {n : ℕ}
    (M₀ : Matrix (Fin n) (Fin n) k) (hM₀ : M₀ ^ 2 = 0) :
    (squareZeroPointIdeal M₀ hM₀).IsMaximal := by
  have hsurj : Function.Surjective (squareZeroRingLift M₀ hM₀).toRingHom := fun c ↦
    ⟨algebraMap k _ c, (squareZeroRingLift M₀ hM₀).commutes c⟩
  rw [squareZeroPointIdeal, Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact (RingHom.quotientKerEquivOfSurjective hsurj).toMulEquiv.isField (Field.toIsField k)

/-- At any `k`-rational square-zero matrix `M₀`, the localized ring of `SquareZeroRing k n` has
Krull dimension `n ^ 2 / 2`. -/
theorem ringKrullDim_localization_squareZeroPointIdeal {k : Type*} [Field k] {n : ℕ}
    (M₀ : Matrix (Fin n) (Fin n) k) (hM₀ : M₀ ^ 2 = 0) :
    ringKrullDim (Localization.AtPrime (squareZeroPointIdeal M₀ hM₀)) = (n ^ 2 / 2 : ℕ) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (squareZeroPointIdeal M₀ hM₀),
    TauCeti.height_eq_ringKrullDim_of_isMaximal k (squareZeroPointIdeal M₀ hM₀),
    ringKrullDim_squareZeroRing]

/-- At any `k`-rational square-zero matrix `M₀`, the `𝔪`-adic completion of the stalk of
`SquareZeroRing k n` has Krull dimension `n ^ 2 / 2`. -/
theorem ringKrullDim_adicCompletion_squareZeroPointIdeal {k : Type*} [Field k] {n : ℕ}
    (M₀ : Matrix (Fin n) (Fin n) k) (hM₀ : M₀ ^ 2 = 0) :
    ringKrullDim (AdicCompletion
      (IsLocalRing.maximalIdeal (Localization.AtPrime (squareZeroPointIdeal M₀ hM₀)))
      (Localization.AtPrime (squareZeroPointIdeal M₀ hM₀))) = (n ^ 2 / 2 : ℕ) := by
  have : IsNoetherianRing (SquareZeroRing k n) :=
    Algebra.FiniteType.isNoetherianRing k (SquareZeroRing k n)
  have : IsNoetherianRing (Localization.AtPrime (squareZeroPointIdeal M₀ hM₀)) :=
    IsLocalization.isNoetherianRing (squareZeroPointIdeal M₀ hM₀).primeCompl _ inferInstance
  rw [TauCeti.AdicCompletion.ringKrullDim_eq, ringKrullDim_localization_squareZeroPointIdeal]

end LocalAndCompletedDimension

/-! ### Non-vacuity and Non-reducedness Witnesses -/

section Witnesses

/-- Positive witness: `SquareZeroRing (ZMod 2) 2` has Krull dimension `2` (`2 ^ 2 / 2 = 2`) and
`SquareZeroRing (ZMod 2) 3` has Krull dimension `4` (`3 ^ 2 / 2 = 4`). -/
theorem witness_squareZeroRing_dim_two_three :
    ringKrullDim (SquareZeroRing (ZMod 2) 2) = 2 ∧
      ringKrullDim (SquareZeroRing (ZMod 2) 3) = 4 := by
  exact ⟨by simpa using ringKrullDim_squareZeroRing (ZMod 2) 2,
    by simpa using ringKrullDim_squareZeroRing (ZMod 2) 3⟩

/-- Negative witness: `SquareZeroRing k 2` is **not** reduced (`tr(universalSquareZero k 2)` is a
nonzero nilpotent element over any field `k`). -/
theorem witness_squareZeroRing_not_isReduced (k : Type*) [Field k] :
    ¬ IsReduced (SquareZeroRing k 2) := by
  intro _
  let N := universalSquareZero k 2
  have hN00 : (N ^ 2) 0 0 = 0 := by rw [universalSquareZero_sq]; rfl
  have hN01 : (N ^ 2) 0 1 = 0 := by rw [universalSquareZero_sq]; rfl
  have hN11 : (N ^ 2) 1 1 = 0 := by rw [universalSquareZero_sq]; rfl
  simp only [sq, Matrix.mul_apply, Fin.sum_univ_two] at hN00 hN01 hN11
  have htr_cube : (N 0 0 + N 1 1) ^ 3 = 0 := by
    linear_combination
      (N 0 0 + 3 * N 1 1) * hN00 + (3 * N 0 0 + N 1 1) * hN11 - 4 * N 1 0 * hN01
  have htr_zero : N 0 0 + N 1 1 = 0 := IsNilpotent.eq_zero ⟨3, htr_cube⟩
  let Rε := Polynomial k ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial k)}
  let ε : Rε := Ideal.Quotient.mk _ Polynomial.X
  have hε_sq : ε ^ 2 = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hε_ne : ε ≠ 0 := by
    intro h0
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0) with ⟨q, hq⟩
    by_cases hq0 : q = 0
    · simp [hq0] at hq
    · have hdeg := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_X, Polynomial.natDegree_mul (by simp) hq0,
        Polynomial.natDegree_X_pow] at hdeg
      omega
  let Mε : Matrix (Fin 2) (Fin 2) Rε :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then ε else 0
  have hMε_sq : Mε ^ 2 = 0 := by
    rw [sq]; refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [Mε, Matrix.mul_apply, ← sq, hε_sq]
  let φε : SquareZeroRing k 2 →ₐ[k] Rε := squareZeroRingLift Mε hMε_sq
  have h00 : φε (N 0 0) = ε := by
    simpa [N, Mε] using
      congrFun (congrFun (squareZeroRingLift_universalSquareZero Mε hMε_sq) 0) 0
  have h11 : φε (N 1 1) = 0 := by
    simpa [N, Mε] using
      congrFun (congrFun (squareZeroRingLift_universalSquareZero Mε hMε_sq) 1) 1
  have htr_im : φε (N 0 0 + N 1 1) = ε := by rw [map_add, h00, h11, add_zero]
  rw [htr_zero, map_zero] at htr_im
  exact hε_ne htr_im.symm

end Witnesses

end GaloisDeformation
