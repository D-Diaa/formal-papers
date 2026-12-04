module

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import PaperLib.RingTheory.Polynomial.Armendariz
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Idempotents and Reversibility in Polynomial, Power Series, and Laurent Polynomial Rings

For an arbitrary associative unital ring `R` (without assuming commutativity), we develop the
shifted formal power series embedding `LaurentPolynomial R →+* PowerSeries R` sending `T ↦ 1 + X`,
the Kanwar–Leroy–Matczuk six-way characterization of abelian (`Ring.IsIdempotentCentral`) rings
via units and idempotents in `PowerSeries R`, `LaurentPolynomial R`, and `R[X]`, the Kim–Lee
reversibility transfer between `R`, `R[X]`, and `LaurentPolynomial R`, and concrete `[Nontrivial]`
positive and negative witnesses.

1. **Shifted power series embedding (`T ↦ 1 + X`)**: over any associative ring `R`, the alternating
   geometric series `PowerSeries.invOneAddX R = ∑ (-1) ^ n X ^ n` is a two-sided inverse to
   `1 + X`, yielding a constant-commuting unit `PowerSeries.unitOneAddX R : (PowerSeries R)ˣ` and
   an injective ring homomorphism
   `LaurentPolynomial.toPowerSeriesShift R : LaurentPolynomial R →+* PowerSeries R` satisfying
   `C r ↦ PowerSeries.C r`, `T n ↦ ↑((PowerSeries.unitOneAddX R) ^ n)`, and
   `Polynomial.toLaurent p ↦ (p.comp (1 + X) : PowerSeries R)`.
2. **Kanwar–Leroy–Matczuk six-way characterization of abelian rings**: for every ring `R`,
   `Ring.isIdempotentCentral_tfae_polynomial R` establishes the equivalence of:
   (1) `Ring.IsIdempotentCentral R`;
   (2) every idempotent of `R` commutes with every unit of `R`;
   (3) every idempotent of `PowerSeries R` is constant (`PowerSeries.C e`);
   (4) every idempotent of `LaurentPolynomial R` is constant (`LaurentPolynomial.C e`);
   (5) every idempotent of `R[X]` is constant (`Polynomial.C e`);
   (6) there exists `n ≥ 1` such that no idempotent of `R[X]` has `natDegree = n`.
   As corollaries, abelianity and the trivial-idempotent property (`e = 0 ∨ e = 1`) pass to and
   from `PowerSeries R`, `LaurentPolynomial R`, and `R[X]`.
3. **Kim–Lee reversibility transfer**: for every associative semiring `R`,
   `LaurentPolynomial.isReversible_iff_polynomial` shows `Ring.IsReversible (LaurentPolynomial R) ↔
   Ring.IsReversible R[X]`, and whenever `R` is both Armendariz and reversible, both `R[X]` and
   `LaurentPolynomial R` are reversible (`Polynomial.isReversible_of_isArmendariz`,
   `LaurentPolynomial.isReversible_of_isArmendariz`).
4. **Concrete `[Nontrivial]` witnesses**: `ℤ[X]` has only the trivial idempotents `0` and `1`
   (`Polynomial.idempotent_eq_zero_or_one_int`), whereas over the non-abelian upper-triangular ring
   `Matrix.upperTriangularSubring (Fin 2) ℤ`, every degree `n ≥ 1` is realized by an idempotent
   polynomial (`Matrix.exists_isIdempotentElem_natDegree_eq_upperTriangular_two_int`).

## Main declarations

* `PowerSeries.invOneAddX`, `PowerSeries.invOneAddX_def`, `PowerSeries.coeff_invOneAddX`,
  `PowerSeries.one_add_X_mul_invOneAddX`, `PowerSeries.invOneAddX_mul_one_add_X`,
  `PowerSeries.unitOneAddX`, `PowerSeries.val_unitOneAddX`, `PowerSeries.val_inv_unitOneAddX`,
  `PowerSeries.commute_C_unitOneAddX`.
* `LaurentPolynomial.toPowerSeriesShift`, `LaurentPolynomial.toPowerSeriesShift_def`,
  `LaurentPolynomial.toPowerSeriesShift_C`, `LaurentPolynomial.toPowerSeriesShift_T`,
  `LaurentPolynomial.toPowerSeriesShift_T_one`, `LaurentPolynomial.toPowerSeriesShift_toLaurent`,
  `LaurentPolynomial.exists_T_mul_eq_toLaurent`, `LaurentPolynomial.toPowerSeriesShift_injective`,
  `LaurentPolynomial.toPowerSeriesShift_eq_zero_iff`.
* `Ring.isIdempotentCentral_tfae_polynomial`,
  `Ring.isIdempotentCentral_iff_idempotent_commute_unit`,
  `Ring.isIdempotentCentral_iff_powerSeries_idempotent`,
  `Ring.isIdempotentCentral_iff_laurentPolynomial_idempotent`,
  `Ring.isIdempotentCentral_iff_polynomial_idempotent`,
  `Ring.isIdempotentCentral_iff_exists_no_idempotent_natDegree`,
  `PowerSeries.isIdempotentCentral_iff`, `LaurentPolynomial.isIdempotentCentral_iff`,
  `Polynomial.isIdempotentCentral_iff`,
  `PowerSeries.idempotent_eq_zero_or_one_of_idempotent_eq_zero_or_one`,
  `LaurentPolynomial.idempotent_eq_zero_or_one_of_idempotent_eq_zero_or_one`,
  `Polynomial.idempotent_eq_zero_or_one_of_idempotent_eq_zero_or_one`.
* `LaurentPolynomial.isReversible_iff_polynomial`, `Polynomial.isReversible_of_isArmendariz`,
  `LaurentPolynomial.isReversible_of_isArmendariz`.
* `Polynomial.idempotent_eq_zero_or_one_int`,
  `Matrix.exists_isIdempotentElem_natDegree_eq_upperTriangular_two_int`.
-/

open scoped Polynomial

/-! ### 1. Shifted Formal Power Series Embedding of Laurent Polynomials -/

namespace PowerSeries

section UnitOneAddX

variable (R : Type*) [Ring R]

/-- The alternating geometric formal power series `∑ n, (-1) ^ n * X ^ n`, serving as the two-sided
inverse of `1 + X` over an arbitrary associative unital ring `R`. -/
@[expose]
public noncomputable def invOneAddX : PowerSeries R :=
  PowerSeries.mk fun n ↦ (-1 : R) ^ n

/-- Definitional unfolding of `PowerSeries.invOneAddX`. -/
public theorem invOneAddX_def : invOneAddX R = PowerSeries.mk fun n ↦ (-1 : R) ^ n := rfl

/-- Coefficient formula for `PowerSeries.invOneAddX`: the `n`-th coefficient is `(-1) ^ n`. -/
@[simp, grind =]
public theorem coeff_invOneAddX (n : ℕ) : coeff n (invOneAddX R) = (-1 : R) ^ n :=
  coeff_mk n _

/-- Right inverse identity `(1 + X) * invOneAddX R = 1` in `PowerSeries R` over any ring `R`. -/
@[simp, grind =]
public theorem one_add_X_mul_invOneAddX : (1 + X : PowerSeries R) * invOneAddX R = 1 := by
  ext n
  rw [add_mul, one_mul, map_add, coeff_invOneAddX]
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, add_zero, pow_zero, coeff_one, ite_eq_left rfl]
  | succ k =>
    rw [coeff_succ_X_mul, coeff_invOneAddX, coeff_one, ite_eq_right (Nat.succ_ne_zero k),
      pow_succ, mul_neg_one, neg_add_cancel]

/-- Left inverse identity `invOneAddX R * (1 + X) = 1` in `PowerSeries R` over any ring `R`. -/
@[simp, grind =]
public theorem invOneAddX_mul_one_add_X : invOneAddX R * (1 + X : PowerSeries R) = 1 :=
  ((Commute.one_right (invOneAddX R)).add_right (commute_X (invOneAddX R))).eq.trans
    (one_add_X_mul_invOneAddX R)

/-- The formal power series `1 + X` bundled as a two-sided unit of `PowerSeries R` over an
arbitrary associative unital ring `R`. -/
@[expose]
public noncomputable def unitOneAddX : (PowerSeries R)ˣ where
  val := 1 + X
  inv := invOneAddX R
  val_inv := one_add_X_mul_invOneAddX R
  inv_val := invOneAddX_mul_one_add_X R

/-- The underlying power series of `PowerSeries.unitOneAddX R` is `1 + X`. -/
@[simp, grind =]
public theorem val_unitOneAddX : (unitOneAddX R : PowerSeries R) = 1 + X := rfl

/-- The underlying power series of `(PowerSeries.unitOneAddX R)⁻¹` is `invOneAddX R`. -/
@[simp, grind =]
public theorem val_inv_unitOneAddX : (↑(unitOneAddX R)⁻¹ : PowerSeries R) = invOneAddX R := rfl

end UnitOneAddX

/-- Every constant power series `C r` commutes with `unitOneAddX R`. -/
public theorem commute_C_unitOneAddX {R : Type*} [Ring R] (r : R) :
    Commute (C r) (unitOneAddX R : PowerSeries R) := by
  rw [val_unitOneAddX]
  exact (Commute.one_right (C r)).add_right (commute_X (C r))

end PowerSeries

namespace LaurentPolynomial

section ShiftEmbedding

/-- Every Laurent polynomial over a semiring `R` can be cleared of negative powers on the left by
multiplying by `T m` for some `m : ℕ`. -/
theorem exists_T_mul_eq_toLaurent {R : Type*} [Semiring R] (f : LaurentPolynomial R) :
    ∃ (m : ℕ) (p : R[X]), T (m : ℤ) * f = Polynomial.toLaurent p := by
  obtain ⟨m, p, hp⟩ := f.exists_T_pow
  exact ⟨m, p, by rw [T_mul, hp]⟩

variable (R : Type*) [Ring R]

/-- The shifted formal power series embedding `LaurentPolynomial R →+* PowerSeries R` over an
arbitrary associative unital ring `R`, sending `C r ↦ PowerSeries.C r` and
`T n ↦ ↑((PowerSeries.unitOneAddX R) ^ n)`. -/
noncomputable def toPowerSeriesShift : LaurentPolynomial R →+* PowerSeries R :=
  AddMonoidAlgebra.liftNCRingHom PowerSeries.C
    ((Units.coeHom (PowerSeries R)).comp (zpowersHom (PowerSeries R)ˣ (PowerSeries.unitOneAddX R)))
    fun r n ↦ (PowerSeries.commute_C_unitOneAddX r).units_zpow_right (Multiplicative.toAdd n)

/-- Definitional expansion of `LaurentPolynomial.toPowerSeriesShift`. -/
theorem toPowerSeriesShift_def :
    toPowerSeriesShift R = AddMonoidAlgebra.liftNCRingHom PowerSeries.C
      ((Units.coeHom (PowerSeries R)).comp
        (zpowersHom (PowerSeries R)ˣ (PowerSeries.unitOneAddX R)))
      fun r n ↦ (PowerSeries.commute_C_unitOneAddX r).units_zpow_right (Multiplicative.toAdd n) :=
  rfl

/-- Evaluation of `LaurentPolynomial.toPowerSeriesShift` on constant Laurent polynomials `C r`. -/
@[simp, grind =]
theorem toPowerSeriesShift_C (r : R) :
    toPowerSeriesShift R (C r) = PowerSeries.C r := by
  have h := AddMonoidAlgebra.liftNCRingHom_single PowerSeries.C
    ((Units.coeHom (PowerSeries R)).comp (zpowersHom (PowerSeries R)ˣ (PowerSeries.unitOneAddX R)))
    (fun s n ↦ (PowerSeries.commute_C_unitOneAddX s).units_zpow_right (Multiplicative.toAdd n)) 0 r
  rw [single_eq_C] at h
  refine h.trans ?_
  change PowerSeries.C r * ↑((PowerSeries.unitOneAddX R) ^ (0 : ℤ)) = PowerSeries.C r
  rw [zpow_zero, Units.val_one, mul_one]

/-- Evaluation of `LaurentPolynomial.toPowerSeriesShift` on Laurent monomials `T n`. -/
@[simp, grind =]
theorem toPowerSeriesShift_T (n : ℤ) :
    toPowerSeriesShift R (T n) = ↑((PowerSeries.unitOneAddX R) ^ n) := by
  have h := AddMonoidAlgebra.liftNCRingHom_single PowerSeries.C
    ((Units.coeHom (PowerSeries R)).comp (zpowersHom (PowerSeries R)ˣ (PowerSeries.unitOneAddX R)))
    (fun s k ↦ (PowerSeries.commute_C_unitOneAddX s).units_zpow_right (Multiplicative.toAdd k)) n 1
  change toPowerSeriesShift R (T n) = _ at h
  rw [h, map_one, one_mul]
  rfl

/-- On the Laurent generator `T 1`, `toPowerSeriesShift R` evaluates to `1 + PowerSeries.X`. -/
theorem toPowerSeriesShift_T_one :
    toPowerSeriesShift R (T 1) = 1 + PowerSeries.X := by
  rw [toPowerSeriesShift_T, zpow_one, PowerSeries.val_unitOneAddX]

private noncomputable def shiftAddOneRingHom {S : Type*} [Ring S] : S[X] →+* S[X] :=
  Polynomial.eval₂RingHom' Polynomial.C (1 + Polynomial.X) fun r ↦
    (Commute.one_right (Polynomial.C r)).add_right (Polynomial.commute_X (Polynomial.C r)).symm

private noncomputable def shiftSubOneRingHom {S : Type*} [Ring S] : S[X] →+* S[X] :=
  Polynomial.eval₂RingHom' Polynomial.C (Polynomial.X - 1) fun r ↦
    (Polynomial.commute_X (Polynomial.C r)).symm.sub_right (Commute.one_right (Polynomial.C r))

private lemma shiftAddOneRingHom_apply {S : Type*} [Ring S] (p : S[X]) :
    shiftAddOneRingHom p = p.comp (1 + Polynomial.X) := rfl

private lemma shiftSubOne_comp_shiftAddOne {S : Type*} [Ring S] (p : S[X]) :
    shiftSubOneRingHom (p.comp (1 + Polynomial.X)) = p := by
  have h : (shiftSubOneRingHom (S := S)).comp shiftAddOneRingHom = RingHom.id S[X] := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [shiftAddOneRingHom, shiftSubOneRingHom]
    · simp [shiftAddOneRingHom, shiftSubOneRingHom]
  exact DFunLike.congr_fun h p

/-- On polynomials embedded via `Polynomial.toLaurent`, `toPowerSeriesShift R` agrees with
substituting `X ↦ 1 + X` and coercing to `PowerSeries R`. -/
@[simp, grind =]
theorem toPowerSeriesShift_toLaurent (p : R[X]) :
    toPowerSeriesShift R (Polynomial.toLaurent p) =
      ((p.comp (1 + Polynomial.X) : R[X]) : PowerSeries R) := by
  have h : (toPowerSeriesShift R).comp Polynomial.toLaurent =
      Polynomial.coeToPowerSeries.ringHom.comp (shiftAddOneRingHom (S := R)) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [shiftAddOneRingHom]
    · simp [shiftAddOneRingHom]
  simpa only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
    shiftAddOneRingHom_apply] using DFunLike.congr_fun h p

/-- The shifted power series embedding `LaurentPolynomial.toPowerSeriesShift R` is injective over
every associative unital ring `R`. -/
theorem toPowerSeriesShift_injective : Function.Injective (toPowerSeriesShift R) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨m, p, hp⟩ := exists_T_mul_eq_toLaurent f
  have hp0 : toPowerSeriesShift R (Polynomial.toLaurent p) = 0 := by
    rw [← hp, map_mul, hf, mul_zero]
  rw [toPowerSeriesShift_toLaurent, Polynomial.coe_eq_zero_iff] at hp0
  have hp_zero : p = 0 := by
    rw [← shiftSubOne_comp_shiftAddOne p, hp0, map_zero]
  have hTf : T (m : ℤ) * f = 0 := by
    rw [hp, hp_zero, map_zero]
  calc f = 1 * f := (one_mul f).symm
    _ = T (-(m : ℤ)) * T (m : ℤ) * f := by rw [← T_add, neg_add_cancel, T_zero]
    _ = T (-(m : ℤ)) * (T (m : ℤ) * f) := mul_assoc _ _ _
    _ = 0 := by rw [hTf, mul_zero]

/-- An element of `LaurentPolynomial R` maps to `0` under `toPowerSeriesShift R` if and only if
it equals `0`. -/
theorem toPowerSeriesShift_eq_zero_iff {f : LaurentPolynomial R} :
    toPowerSeriesShift R f = 0 ↔ f = 0 :=
  map_eq_zero_iff _ (toPowerSeriesShift_injective R)

end ShiftEmbedding

end LaurentPolynomial

/-! ### 2. Kanwar–Leroy–Matczuk Six-Way Characterization of Abelian Rings -/

section KanwarLeroyMatczuk

private lemma isIdempotentElem_C_add_monomial {R : Type*} [Ring R] {e r : R}
    (he : IsIdempotentElem e) (n : ℕ) :
    IsIdempotentElem (Polynomial.C e + Polynomial.monomial n (e * r * (1 - e))) := by
  set c : R := e * r * (1 - e)
  have hec : e * c = c := by simp only [c, ← mul_assoc, he.eq]
  have hce : c * e = 0 := by simp only [c, mul_assoc, he.one_sub_mul_self, mul_zero]
  have hcc : c * c = 0 := by
    calc c * c = e * r * ((1 - e) * e) * r * (1 - e) := by simp only [c, mul_assoc]
      _ = 0 := by rw [he.one_sub_mul_self, mul_zero, zero_mul, zero_mul]
  rw [IsIdempotentElem, add_mul, mul_add, mul_add, ← Polynomial.C_mul, he.eq,
    Polynomial.C_mul_monomial, hec, Polynomial.monomial_mul_C, hce, map_zero,
    Polynomial.monomial_mul_monomial, hcc, map_zero, add_zero, add_zero]

private lemma natDegree_C_add_monomial {R : Type*} [Ring R] (e : R) {c : R} (hc : c ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.C e + Polynomial.monomial n c).natDegree = n := by
  have hlt : (Polynomial.C e).natDegree < (Polynomial.monomial n c).natDegree := by
    rw [Polynomial.natDegree_C, Polynomial.natDegree_monomial_eq n hc]
    exact Nat.pos_of_ne_zero (by omega)
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, Polynomial.natDegree_monomial_eq n hc]

private lemma powerSeries_idempotent_eq_C_of_isIdempotentCentral {R : Type*} [Ring R]
    [Ring.IsIdempotentCentral R] {f : PowerSeries R} (hf : IsIdempotentElem f) :
    ∃ e : R, f = PowerSeries.C e := by
  set e : R := PowerSeries.constantCoeff f
  have he : IsIdempotentElem e := by
    change e * e = e
    rw [← map_mul, hf.eq]
  have hsq : (e + e - 1) * (e + e - 1) = 1 := by
    rw [sub_mul, mul_sub, mul_sub, add_mul, mul_add, mul_add, one_mul, mul_one, mul_one, he.eq]
    abel
  have hcoeff : ∀ k : ℕ, 1 ≤ k → PowerSeries.coeff k f = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hff : PowerSeries.coeff k f =
          ∑ p ∈ Finset.antidiagonal k, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f := by
        rw [← PowerSeries.coeff_mul, hf.eq]
      have hsub : ({(0, k), (k, 0)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal k := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> simp [Finset.mem_antidiagonal]
      have hzero : ∀ p ∈ Finset.antidiagonal k, p ∉ ({(0, k), (k, 0)} : Finset (ℕ × ℕ)) →
          PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f = 0 := by
        intro p hp hnot
        have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
        have hp1_ne0 : p.1 ≠ 0 := by
          intro h0
          apply hnot
          simp only [Finset.mem_insert, Finset.mem_singleton]
          left
          ext <;> omega
        have hp1_nek : p.1 ≠ k := by
          intro hEq
          apply hnot
          simp only [Finset.mem_insert, Finset.mem_singleton]
          right
          ext <;> omega
        rw [ih p.1 (by omega) (by omega), zero_mul]
      rw [← Finset.sum_subset hsub hzero,
        Finset.sum_pair (by intro hEq; have := congrArg Prod.fst hEq; dsimp at this; omega)] at hff
      have hcomm : PowerSeries.coeff k f * e = e * PowerSeries.coeff k f :=
        (Ring.IsIdempotentCentral.commute_of_isIdempotentElem he (PowerSeries.coeff k f)).symm.eq
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hff
      change PowerSeries.coeff k f = e * PowerSeries.coeff k f + PowerSeries.coeff k f * e at hff
      rw [hcomm, ← add_mul] at hff
      have hmul : (e + e - 1) * PowerSeries.coeff k f = 0 := by
        rw [sub_mul, one_mul, ← hff, sub_self]
      calc PowerSeries.coeff k f = 1 * PowerSeries.coeff k f := (one_mul _).symm
        _ = ((e + e - 1) * (e + e - 1)) * PowerSeries.coeff k f := by rw [hsq]
        _ = (e + e - 1) * ((e + e - 1) * PowerSeries.coeff k f) := mul_assoc _ _ _
        _ = 0 := by rw [hmul, mul_zero]
  refine ⟨e, PowerSeries.ext fun k ↦ ?_⟩
  cases k with
  | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_C]
  | succ m => rw [hcoeff (m + 1) (Nat.succ_le_succ (Nat.zero_le m)), PowerSeries.coeff_succ_C]

namespace Ring

/-- **Kanwar–Leroy–Matczuk Six-Way Characterization of Abelian Rings**: over an arbitrary
associative unital ring `R`, the following six conditions are equivalent:
1. `R` is abelian (`Ring.IsIdempotentCentral R`);
2. every idempotent of `R` commutes with every unit of `R`;
3. every idempotent of `PowerSeries R` is constant (`PowerSeries.C e`);
4. every idempotent of `LaurentPolynomial R` is constant (`LaurentPolynomial.C e`);
5. every idempotent of `R[X]` is constant (`Polynomial.C e`);
6. there exists `n ≥ 1` such that no idempotent of `R[X]` has `natDegree = n`. -/
theorem isIdempotentCentral_tfae_polynomial (R : Type*) [Ring R] :
    List.TFAE
      [Ring.IsIdempotentCentral R,
       ∀ (e : R) (u : Rˣ), IsIdempotentElem e → Commute e (u : R),
       ∀ f : PowerSeries R, IsIdempotentElem f → ∃ e : R, f = PowerSeries.C e,
       ∀ f : LaurentPolynomial R, IsIdempotentElem f → ∃ e : R, f = LaurentPolynomial.C e,
       ∀ f : R[X], IsIdempotentElem f → ∃ e : R, f = Polynomial.C e,
       ∃ n : ℕ, 1 ≤ n ∧ ∀ f : R[X], IsIdempotentElem f → f.natDegree ≠ n] := by
  tfae_have 1 → 2 := fun h e u he ↦
    @IsIdempotentCentral.commute_of_isIdempotentElem R _ h e he (u : R)
  tfae_have 2 → 1 := fun h ↦
    Ring.isIdempotentCentral_iff_mul_mul_one_sub_eq_zero.mpr fun e r he ↦ by
    have hcomm := (h e (he.leftShearUnit r) he).eq
    rw [IsIdempotentElem.val_leftShearUnit, mul_add, mul_one, ← mul_assoc, ← mul_assoc, he.eq,
      add_mul, one_mul] at hcomm
    have hzero : e * r * (1 - e) * e = 0 := by rw [mul_assoc, he.one_sub_mul_self, mul_zero]
    rw [hzero, add_zero] at hcomm
    exact left_eq_add.mp hcomm.symm
  tfae_have 1 → 3 := fun h f hf ↦ by
    have : Ring.IsIdempotentCentral R := h
    exact powerSeries_idempotent_eq_C_of_isIdempotentCentral hf
  tfae_have 3 → 4 := fun h f hf ↦ by
    obtain ⟨e, he⟩ := h (LaurentPolynomial.toPowerSeriesShift R f)
      (hf.map (LaurentPolynomial.toPowerSeriesShift R))
    refine ⟨e, LaurentPolynomial.toPowerSeriesShift_injective R ?_⟩
    rw [he, LaurentPolynomial.toPowerSeriesShift_C]
  tfae_have 4 → 5 := fun h f hf ↦ by
    obtain ⟨e, he⟩ := h (Polynomial.toLaurent f) (hf.map Polynomial.toLaurent)
    refine ⟨e, Polynomial.toLaurent_injective ?_⟩
    rw [he, Polynomial.toLaurent_C]
  tfae_have 5 → 6 := fun h ↦ ⟨1, le_rfl, fun f hf ↦ by
    obtain ⟨e, rfl⟩ := h f hf
    rw [Polynomial.natDegree_C]
    exact Nat.zero_ne_one⟩
  tfae_have 6 → 1 := fun ⟨n, hn, hno⟩ ↦ by
    by_contra hnot
    rw [Ring.isIdempotentCentral_iff_mul_mul_one_sub_eq_zero] at hnot
    push Not at hnot
    obtain ⟨e, r, he, hne⟩ := hnot
    exact hno (Polynomial.C e + Polynomial.monomial n (e * r * (1 - e)))
      (isIdempotentElem_C_add_monomial he n) (natDegree_C_add_monomial e hne hn)
  tfae_finish

/-- A ring `R` is abelian if and only if every idempotent of `R` commutes with every unit of `R`. -/
theorem isIdempotentCentral_iff_idempotent_commute_unit {R : Type*} [Ring R] :
    Ring.IsIdempotentCentral R ↔ ∀ (e : R) (u : Rˣ), IsIdempotentElem e → Commute e (u : R) :=
  (isIdempotentCentral_tfae_polynomial R).out 1 2

/-- A ring `R` is abelian if and only if every idempotent of `PowerSeries R` is constant. -/
theorem isIdempotentCentral_iff_powerSeries_idempotent {R : Type*} [Ring R] :
    Ring.IsIdempotentCentral R ↔
      ∀ f : PowerSeries R, IsIdempotentElem f → ∃ e : R, f = PowerSeries.C e :=
  (isIdempotentCentral_tfae_polynomial R).out 1 3

/-- A ring `R` is abelian if and only if every idempotent of `LaurentPolynomial R` is constant. -/
theorem isIdempotentCentral_iff_laurentPolynomial_idempotent {R : Type*} [Ring R] :
    Ring.IsIdempotentCentral R ↔
      ∀ f : LaurentPolynomial R, IsIdempotentElem f → ∃ e : R, f = LaurentPolynomial.C e :=
  (isIdempotentCentral_tfae_polynomial R).out 1 4

/-- A ring `R` is abelian if and only if every idempotent of `R[X]` is constant. -/
theorem isIdempotentCentral_iff_polynomial_idempotent {R : Type*} [Ring R] :
    Ring.IsIdempotentCentral R ↔ ∀ f : R[X], IsIdempotentElem f → ∃ e : R, f = Polynomial.C e :=
  (isIdempotentCentral_tfae_polynomial R).out 1 5

/-- A ring `R` is abelian if and only if some positive degree `n ≥ 1` is not attained by any
idempotent polynomial in `R[X]`. -/
theorem isIdempotentCentral_iff_exists_no_idempotent_natDegree {R : Type*} [Ring R] :
    Ring.IsIdempotentCentral R ↔
      ∃ n : ℕ, 1 ≤ n ∧ ∀ f : R[X], IsIdempotentElem f → f.natDegree ≠ n :=
  (isIdempotentCentral_tfae_polynomial R).out 1 6

end Ring

private lemma isIdempotentCentral_of_idempotent_eq_zero_or_one {R : Type*} [Semiring R]
    (h : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) : Ring.IsIdempotentCentral R :=
  ⟨fun {e} he ↦ (h e he).elim (fun h0 ↦ h0 ▸ Subsemiring.zero_mem _)
    (fun h1 ↦ h1 ▸ Subsemiring.one_mem _)⟩

/-- The formal power series ring `PowerSeries R` is abelian if and only if `R` is abelian. -/
theorem PowerSeries.isIdempotentCentral_iff {R : Type*} [Ring R] :
    Ring.IsIdempotentCentral (PowerSeries R) ↔ Ring.IsIdempotentCentral R := by
  refine ⟨fun h ↦ ⟨fun {e} he ↦ Subsemiring.mem_center_iff.mpr fun r ↦ ?_⟩, fun h ↦ ?_⟩
  · have hcomm := (@Ring.IsIdempotentCentral.commute_of_isIdempotentElem (PowerSeries R) _ h
      (PowerSeries.C e) (he.map PowerSeries.C) (PowerSeries.C r)).symm.eq
    rw [← map_mul, ← map_mul] at hcomm
    exact PowerSeries.C_injective hcomm
  · refine ⟨fun {f} hf ↦ Subsemiring.mem_center_iff.mpr fun g ↦ ?_⟩
    obtain ⟨e, rfl⟩ := Ring.isIdempotentCentral_iff_powerSeries_idempotent.mp h f hf
    have he : IsIdempotentElem e := by
      change e * e = e
      exact PowerSeries.C_injective (by rw [map_mul, hf.eq])
    ext n
    rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul]
    exact (@Ring.IsIdempotentCentral.commute_of_isIdempotentElem R _ h e he
      (PowerSeries.coeff n g)).symm.eq

/-- The Laurent polynomial ring `LaurentPolynomial R` is abelian if and only if `R` is abelian. -/
theorem LaurentPolynomial.isIdempotentCentral_iff {R : Type*} [Ring R] :
    Ring.IsIdempotentCentral (LaurentPolynomial R) ↔ Ring.IsIdempotentCentral R := by
  refine ⟨fun h ↦ ⟨fun {e} he ↦ Subsemiring.mem_center_iff.mpr fun r ↦ ?_⟩, fun h ↦ ?_⟩
  · have hcomm := (@Ring.IsIdempotentCentral.commute_of_isIdempotentElem (LaurentPolynomial R) _ h
      (LaurentPolynomial.C e) (he.map LaurentPolynomial.C) (LaurentPolynomial.C r)).symm.eq
    rw [← map_mul, ← map_mul] at hcomm
    simpa only [LaurentPolynomial.C_apply, ite_true] using
      congrArg (fun p : LaurentPolynomial R ↦ p.coeff 0) hcomm
  · refine ⟨fun {f} hf ↦ Subsemiring.mem_center_iff.mpr fun g ↦ ?_⟩
    obtain ⟨e, rfl⟩ := Ring.isIdempotentCentral_iff_laurentPolynomial_idempotent.mp h f hf
    have he : IsIdempotentElem e := by
      change e * e = e
      have hmul : LaurentPolynomial.C (e * e) = LaurentPolynomial.C e := by rw [map_mul, hf.eq]
      simpa only [LaurentPolynomial.C_apply, ite_true] using
        congrArg (fun p : LaurentPolynomial R ↦ p.coeff 0) hmul
    induction g using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [add_mul, mul_add, hp, hq]
    | C_mul_T n a =>
      have hcomm : a * e = e * a :=
        (@Ring.IsIdempotentCentral.commute_of_isIdempotentElem R _ h e he a).symm.eq
      calc LaurentPolynomial.C a * LaurentPolynomial.T n * LaurentPolynomial.C e
          = LaurentPolynomial.C a * (LaurentPolynomial.T n * LaurentPolynomial.C e) :=
            mul_assoc _ _ _
        _ = LaurentPolynomial.C a * (LaurentPolynomial.C e * LaurentPolynomial.T n) := by
            rw [LaurentPolynomial.T_mul]
        _ = LaurentPolynomial.C (a * e) * LaurentPolynomial.T n := by
            rw [← mul_assoc, ← map_mul]
        _ = LaurentPolynomial.C (e * a) * LaurentPolynomial.T n := by rw [hcomm]
        _ = LaurentPolynomial.C e * (LaurentPolynomial.C a * LaurentPolynomial.T n) := by
            rw [map_mul, mul_assoc]

/-- The polynomial ring `R[X]` is abelian if and only if `R` is abelian. -/
theorem Polynomial.isIdempotentCentral_iff {R : Type*} [Ring R] :
    Ring.IsIdempotentCentral R[X] ↔ Ring.IsIdempotentCentral R := by
  refine ⟨fun h ↦ ⟨fun {e} he ↦ Subsemiring.mem_center_iff.mpr fun r ↦ ?_⟩, fun h ↦ ?_⟩
  · have hcomm := (@Ring.IsIdempotentCentral.commute_of_isIdempotentElem R[X] _ h
      (Polynomial.C e) (he.map Polynomial.C) (Polynomial.C r)).symm.eq
    rw [← map_mul, ← map_mul] at hcomm
    exact Polynomial.C_injective hcomm
  · refine ⟨fun {f} hf ↦ Subsemiring.mem_center_iff.mpr fun g ↦ ?_⟩
    obtain ⟨e, rfl⟩ := Ring.isIdempotentCentral_iff_polynomial_idempotent.mp h f hf
    have he : IsIdempotentElem e := by
      change e * e = e
      exact Polynomial.C_injective (by rw [map_mul, hf.eq])
    ext n
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul]
    exact (@Ring.IsIdempotentCentral.commute_of_isIdempotentElem R _ h e he (g.coeff n)).symm.eq

/-- If `0` and `1` are the only idempotents of a ring `R`, then `0` and `1` are also the only
idempotents of `PowerSeries R`. -/
theorem PowerSeries.idempotent_eq_zero_or_one_of_idempotent_eq_zero_or_one {R : Type*} [Ring R]
    (h : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    ∀ f : PowerSeries R, IsIdempotentElem f → f = 0 ∨ f = 1 := by
  have hab : Ring.IsIdempotentCentral R := isIdempotentCentral_of_idempotent_eq_zero_or_one h
  intro f hf
  obtain ⟨e, rfl⟩ := Ring.isIdempotentCentral_iff_powerSeries_idempotent.mp hab f hf
  have he : IsIdempotentElem e := by
    change e * e = e
    exact PowerSeries.C_injective (by rw [map_mul, hf.eq])
  rcases h e he with rfl | rfl
  · left; exact map_zero PowerSeries.C
  · right; exact map_one PowerSeries.C

/-- If `0` and `1` are the only idempotents of a ring `R`, then `0` and `1` are also the only
idempotents of `LaurentPolynomial R`. -/
theorem LaurentPolynomial.idempotent_eq_zero_or_one_of_idempotent_eq_zero_or_one {R : Type*}
    [Ring R] (h : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    ∀ f : LaurentPolynomial R, IsIdempotentElem f → f = 0 ∨ f = 1 := by
  have hab : Ring.IsIdempotentCentral R := isIdempotentCentral_of_idempotent_eq_zero_or_one h
  intro f hf
  obtain ⟨e, rfl⟩ := Ring.isIdempotentCentral_iff_laurentPolynomial_idempotent.mp hab f hf
  have he : IsIdempotentElem e := by
    change e * e = e
    have hmul : LaurentPolynomial.C (e * e) = LaurentPolynomial.C e := by rw [map_mul, hf.eq]
    simpa only [LaurentPolynomial.C_apply, ite_true] using
      congrArg (fun p : LaurentPolynomial R ↦ p.coeff 0) hmul
  rcases h e he with rfl | rfl
  · left; exact map_zero LaurentPolynomial.C
  · right; exact map_one LaurentPolynomial.C

/-- If `0` and `1` are the only idempotents of a ring `R`, then `0` and `1` are also the only
idempotents of `R[X]`. -/
theorem Polynomial.idempotent_eq_zero_or_one_of_idempotent_eq_zero_or_one {R : Type*} [Ring R]
    (h : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    ∀ f : R[X], IsIdempotentElem f → f = 0 ∨ f = 1 := by
  have hab : Ring.IsIdempotentCentral R := isIdempotentCentral_of_idempotent_eq_zero_or_one h
  intro f hf
  obtain ⟨e, rfl⟩ := Ring.isIdempotentCentral_iff_polynomial_idempotent.mp hab f hf
  have he : IsIdempotentElem e := by
    change e * e = e
    exact Polynomial.C_injective (by rw [map_mul, hf.eq])
  rcases h e he with rfl | rfl
  · left; exact map_zero Polynomial.C
  · right; exact map_one Polynomial.C

end KanwarLeroyMatczuk

/-! ### 3. Reversibility of Polynomial and Laurent Polynomial Extensions -/

section ReversibilityTransfer

/-- For any associative unital semiring `R`, the Laurent polynomial semiring `LaurentPolynomial R`
is reversible if and only if the polynomial semiring `R[X]` is reversible. -/
theorem LaurentPolynomial.isReversible_iff_polynomial {R : Type*} [Semiring R] :
    Ring.IsReversible (LaurentPolynomial R) ↔ Ring.IsReversible R[X] := by
  refine ⟨fun h ↦ ⟨fun {f g} hfg ↦ ?_⟩, fun h ↦ ⟨fun {f g} hfg ↦ ?_⟩⟩
  · have hmul : Polynomial.toLaurent f * Polynomial.toLaurent g = 0 := by
      rw [← map_mul, hfg, map_zero]
    have hcomm := h.mul_zero_comm hmul
    rw [← map_mul, Polynomial.toLaurent_eq_zero] at hcomm
    exact hcomm
  · obtain ⟨m, p, hp⟩ := LaurentPolynomial.exists_T_mul_eq_toLaurent f
    obtain ⟨n, q, hq⟩ := LaurentPolynomial.exists_T_mul_eq_toLaurent g
    have hpq : p * q = 0 := by
      rw [← Polynomial.toLaurent_eq_zero, map_mul, ← hp, ← hq]
      calc LaurentPolynomial.T (m : ℤ) * f * (LaurentPolynomial.T (n : ℤ) * g)
          = LaurentPolynomial.T (m : ℤ) * (f * LaurentPolynomial.T (n : ℤ)) * g := by
            simp only [mul_assoc]
        _ = LaurentPolynomial.T (m : ℤ) * (LaurentPolynomial.T (n : ℤ) * f) * g := by
            rw [← LaurentPolynomial.T_mul (n : ℤ) f]
        _ = LaurentPolynomial.T ((m : ℤ) + (n : ℤ)) * (f * g) := by
            rw [LaurentPolynomial.T_add]; simp only [mul_assoc]
        _ = 0 := by rw [hfg, mul_zero]
    have hqp : q * p = 0 := h.mul_zero_comm hpq
    have hTgf : LaurentPolynomial.T ((n : ℤ) + (m : ℤ)) * (g * f) = 0 := by
      calc LaurentPolynomial.T ((n : ℤ) + (m : ℤ)) * (g * f)
          = LaurentPolynomial.T (n : ℤ) * (LaurentPolynomial.T (m : ℤ) * g) * f := by
            rw [LaurentPolynomial.T_add]; simp only [mul_assoc]
        _ = LaurentPolynomial.T (n : ℤ) * (g * LaurentPolynomial.T (m : ℤ)) * f := by
            rw [LaurentPolynomial.T_mul (m : ℤ) g]
        _ = LaurentPolynomial.T (n : ℤ) * g * (LaurentPolynomial.T (m : ℤ) * f) := by
            simp only [mul_assoc]
        _ = Polynomial.toLaurent (q * p) := by rw [hq, hp, map_mul]
        _ = 0 := by rw [hqp, map_zero]
    calc g * f = 1 * (g * f) := (one_mul _).symm
      _ = LaurentPolynomial.T (-((n : ℤ) + (m : ℤ))) *
            LaurentPolynomial.T ((n : ℤ) + (m : ℤ)) * (g * f) := by
          rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
      _ = LaurentPolynomial.T (-((n : ℤ) + (m : ℤ))) *
            (LaurentPolynomial.T ((n : ℤ) + (m : ℤ)) * (g * f)) := mul_assoc _ _ _
      _ = 0 := by rw [hTgf, mul_zero]

/-- If an associative unital semiring `R` is both Armendariz and reversible, then the polynomial
semiring `R[X]` is reversible. -/
theorem Polynomial.isReversible_of_isArmendariz {R : Type*} [Semiring R] [Ring.IsArmendariz R]
    [Ring.IsReversible R] : Ring.IsReversible R[X] :=
  ⟨fun {_ _} hfg ↦ Polynomial.mul_eq_zero_of_coeff_mul_eq_zero fun j i ↦
    Ring.IsReversible.mul_zero_comm (Ring.IsArmendariz.coeff_mul_eq_zero hfg i j)⟩

/-- If an associative unital semiring `R` is both Armendariz and reversible, then the Laurent
polynomial semiring `LaurentPolynomial R` is reversible. -/
theorem LaurentPolynomial.isReversible_of_isArmendariz {R : Type*} [Semiring R]
    [Ring.IsArmendariz R] [Ring.IsReversible R] : Ring.IsReversible (LaurentPolynomial R) :=
  (LaurentPolynomial.isReversible_iff_polynomial (R := R)).mpr
    Polynomial.isReversible_of_isArmendariz

end ReversibilityTransfer

/-! ### 4. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

/-- The only idempotents of the integer polynomial ring `ℤ[X]` are `0` and `1`. -/
theorem Polynomial.idempotent_eq_zero_or_one_int :
    ∀ f : ℤ[X], IsIdempotentElem f → f = 0 ∨ f = 1 :=
  Polynomial.idempotent_eq_zero_or_one_of_idempotent_eq_zero_or_one fun _ he ↦
    (mul_eq_zero.mp he.mul_one_sub_self).imp_right fun h ↦ (sub_eq_zero.mp h).symm

/-- Over the non-abelian upper-triangular matrix ring `Matrix.upperTriangularSubring (Fin 2) ℤ`,
every positive degree `n ≥ 1` is realized by an idempotent polynomial `E₀₀ + E₀₁ X ^ n`. -/
theorem Matrix.exists_isIdempotentElem_natDegree_eq_upperTriangular_two_int (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : (Matrix.upperTriangularSubring (Fin 2) ℤ)[X], IsIdempotentElem f ∧ f.natDegree = n := by
  let T₂ := Matrix.upperTriangularSubring (Fin 2) ℤ
  let E₀₀ : T₂ := ⟨Matrix.single 0 0 1, Matrix.single_mem_upperTriangularSubring le_rfl 1⟩
  let E₀₁ : T₂ := ⟨Matrix.single 0 1 1,
    Matrix.single_mem_upperTriangularSubring (by decide : (0 : Fin 2) ≤ 1) 1⟩
  have hE₀₀ : IsIdempotentElem E₀₀ := Subtype.ext <| by
    change Matrix.single 0 0 (1 : ℤ) * Matrix.single 0 0 1 = Matrix.single 0 0 1
    rw [Matrix.single_mul_single_same, one_mul]
  have hprod : E₀₀ * E₀₁ * (1 - E₀₀) = E₀₁ := Subtype.ext <| by
    change Matrix.single 0 0 (1 : ℤ) * Matrix.single 0 1 1 * (1 - Matrix.single 0 0 1) =
      Matrix.single 0 1 1
    rw [Matrix.single_mul_single_same, one_mul, mul_sub, mul_one,
      Matrix.single_mul_single_of_ne (h := (by decide : (1 : Fin 2) ≠ 0)), sub_zero]
  have hne : E₀₀ * E₀₁ * (1 - E₀₀) ≠ 0 := by
    rw [hprod]
    intro h0
    have h01 : (E₀₁.1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by
      simpa only [Subring.coe_zero, Matrix.zero_apply] using
        congrFun (congrFun (congrArg Subtype.val h0) 0) 1
    simp [E₀₁] at h01
  exact ⟨Polynomial.C E₀₀ + Polynomial.monomial n (E₀₀ * E₀₁ * (1 - E₀₀)),
    isIdempotentElem_C_add_monomial hE₀₀ n, natDegree_C_add_monomial E₀₀ hne hn⟩
