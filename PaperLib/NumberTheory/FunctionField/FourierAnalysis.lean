module

public import PaperLib.NumberTheory.FunctionField.LaurentInf
public import PaperLib.NumberTheory.FunctionField.PolyArith
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.FieldTheory.Finite.Trace

/-!
# Discrete Harmonic Analysis on Monic Polynomials over Finite Fields

This module develops discrete Fourier analysis on the monic degree-`n` polynomial strata
`𝕄_{F, n} = Polynomial.monicPolysOfNatDegree F n` over an arbitrary finite field `F`.

Built directly on the uniformizer convention `T⁻¹ = HahnSeries.single 1 1` of
`PaperLib.NumberTheory.FunctionField.LaurentInf` and Mathlib's additive character
`Real.fourierChar : AddChar ℝ Circle`:

1. **Residue at infinity, polynomial embedding, and torus (`LaurentSeries.resInf`,
   `LaurentSeries.polyToLaurentInf`, `LaurentSeries.shiftPoly`, `LaurentSeries.InfTorus`)**:
   extracts the `T⁻¹`-coefficient `ξ.coeff 1`, embeds `k[X]` into `LaurentSeries k` agreeing with
   `RatFunc.toLaurentInf k ∘ algebraMap k[X] (RatFunc k)` over fields, evaluates the shifted
   pairing `resInf (T⁻ⁿ P Q) = ∑_{i < n} P_i Q_{n - 1 - i}`, and descends the residue to the
   canonical torus `𝕋_k = k((T⁻¹)) / k[T]`.
2. **Canonical additive character (`LaurentSeries.ffAddChar`, `LaurentSeries.ffAddCharTorus`)**:
   defines `e_F(ξ) = Real.fourierChar (val(Tr_{F/𝔽_p}(resInf ξ)) / p)` for any finite field `F`
   of prime characteristic `p = ringChar F`, proving multiplicativity, conjugation, unit modulus,
   `F[X]`-periodicity (descent to `InfTorus F`), specialization to
   `exp(2π i · val(resInf ξ) / p)` on `ZMod p`, and single-coordinate orthogonality via
   nondegeneracy of the finite-field trace.
3. **Single-field Fourier analysis on `𝕄_{F, n}` (`Polynomial.monicFourier`)**: establishes
   character orthogonality, Fourier inversion, Parseval–Plancherel, and the `L²` Plancherel norm
   identity on `monicPolysOfNatDegree F n`.
4. **Concrete witnesses**: explicit evaluations over `ZMod 3` at `n = 1`.

## Main declarations

* `LaurentSeries.resInf`, `LaurentSeries.resInfLinearMap`, `LaurentSeries.polyToLaurentInf`,
  `LaurentSeries.polyToLaurentInf_eq_toLaurentInf`, `LaurentSeries.shiftPoly`,
  `LaurentSeries.resInf_shiftPoly_mul_eq_sum`, `LaurentSeries.InfTorus`,
  `LaurentSeries.resInfTorus`.
* `LaurentSeries.ffAddChar`, `LaurentSeries.ffAddChar_add`,
  `LaurentSeries.ffAddChar_neg`, `LaurentSeries.norm_ffAddChar`,
  `LaurentSeries.ffAddChar_add_toLaurentInf_poly`, `LaurentSeries.ffAddChar_zmod`,
  `LaurentSeries.ffAddCharTorus`, `LaurentSeries.sum_ffAddChar_single_one`.
* `Polynomial.monicFourier`, `Polynomial.sum_monicPolysOfNatDegree_ffAddChar_shiftPoly`,
  `Polynomial.sum_monicPolysOfNatDegree_ffAddChar_shiftPoly_of_mem`,
  `Polynomial.sum_monicPolysOfNatDegree_ffAddChar_neg_shiftPoly_of_mem`,
  `Polynomial.monicFourier_inversion`, `Polynomial.monicFourier_parseval`,
  `Polynomial.monicFourier_plancherel_norm_sq`.
-/

public section

open scoped LaurentSeries Polynomial

/-! ### 1. Residue at Infinity, Polynomial Embedding, Shift, and Torus -/

namespace LaurentSeries

section Residue

/-- The residue at infinity `resInf ξ` of a Laurent series `ξ ∈ k((T⁻¹))`, defined as the
coefficient of `T⁻¹ = HahnSeries.single 1 1`. -/
def resInf {k : Type*} [Zero k] (ξ : LaurentSeries k) : k := ξ.coeff 1

/-- Definitional unfolding of `resInf`. -/
theorem resInf_def {k : Type*} [Zero k] (ξ : LaurentSeries k) : resInf ξ = ξ.coeff 1 := by
  unfold resInf; rfl

@[simp, grind =] theorem resInf_zero {k : Type*} [Zero k] :
    resInf (0 : LaurentSeries k) = 0 := by rw [resInf_def, HahnSeries.coeff_zero]

@[simp, grind =] theorem resInf_single {k : Type*} [Zero k] (n : ℤ) (c : k) :
    resInf (HahnSeries.single n c) = if n = 1 then c else 0 := by
  rw [resInf_def, HahnSeries.coeff_single]; by_cases h : n = 1 <;> simp [h, eq_comm]

@[grind =] theorem resInf_single_one {k : Type*} [Zero k] (c : k) :
    resInf (HahnSeries.single 1 c) = c := by simp

@[simp, grind =] theorem resInf_add {k : Type*} [AddMonoid k] (ξ η : LaurentSeries k) :
    resInf (ξ + η) = resInf ξ + resInf η := HahnSeries.coeff_add

@[simp, grind =] theorem resInf_neg {k : Type*} [AddGroup k] (ξ : LaurentSeries k) :
    resInf (-ξ) = -resInf ξ := HahnSeries.coeff_neg

@[simp, grind =] theorem resInf_sub {k : Type*} [AddGroup k] (ξ η : LaurentSeries k) :
    resInf (ξ - η) = resInf ξ - resInf η := HahnSeries.coeff_sub

@[simp, grind =] theorem resInf_smul {R k : Type*} [Zero R] [Zero k] [SMulWithZero R k]
    (c : R) (ξ : LaurentSeries k) : resInf (c • ξ) = c • resInf ξ := HahnSeries.coeff_smul

/-- `resInf` commutes with finite sums. -/
theorem resInf_sum {ι k : Type*} [AddCommMonoid k] (s : Finset ι) (f : ι → LaurentSeries k) :
    resInf (∑ i ∈ s, f i) = ∑ i ∈ s, resInf (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, resInf_add, ih, Finset.sum_insert ha]

/-- The residue at infinity `resInf` as a `k`-linear map `LaurentSeries k →ₗ[k] k`. -/
noncomputable def resInfLinearMap (k : Type*) [Semiring k] : LaurentSeries k →ₗ[k] k where
  toFun := resInf
  map_add' := resInf_add
  map_smul' := resInf_smul

@[simp, grind =] theorem resInfLinearMap_apply {k : Type*} [Semiring k] (ξ : LaurentSeries k) :
    resInfLinearMap k ξ = resInf ξ := by
  unfold resInfLinearMap; rfl

end Residue

section PolyEmbedding

/-- The canonical `k`-algebra embedding `k[X] →ₐ[k] k((T⁻¹))` sending `X ↦ T = single (-1) 1`.
Over a field `k`, this coincides with `RatFunc.toLaurentInf k ∘ algebraMap k[X] (RatFunc k)`. -/
noncomputable def polyToLaurentInf (k : Type*) [CommSemiring k] : k[X] →ₐ[k] LaurentSeries k :=
  Polynomial.aeval (HahnSeries.single (-1) (1 : k))

/-- Definitional unfolding of `polyToLaurentInf`. -/
theorem polyToLaurentInf_def (k : Type*) [CommSemiring k] :
    polyToLaurentInf k = Polynomial.aeval (HahnSeries.single (-1) (1 : k)) := by
  unfold polyToLaurentInf; rfl

@[simp, grind =] theorem polyToLaurentInf_X (k : Type*) [CommSemiring k] :
    polyToLaurentInf k Polynomial.X = HahnSeries.single (-1) 1 := by simp [polyToLaurentInf]

@[simp, grind =] theorem polyToLaurentInf_C (k : Type*) [CommSemiring k] (c : k) :
    polyToLaurentInf k (Polynomial.C c) = HahnSeries.C c := by
  simp [polyToLaurentInf, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq,
    HahnSeries.ofPowerSeries_C]

@[simp, grind =] theorem polyToLaurentInf_X_pow (k : Type*) [CommSemiring k] (m : ℕ) :
    polyToLaurentInf k (Polynomial.X ^ m) = HahnSeries.single (-(m : ℤ)) 1 := by
  induction m with
  | zero => simp [HahnSeries.single_zero_one]
  | succ m ih =>
    rw [pow_succ, map_mul, ih, polyToLaurentInf_X, HahnSeries.single_mul_single, mul_one]
    have hexp : -(m : ℤ) + -1 = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hexp]

/-- A polynomial monomial `c X^m` embeds as `HahnSeries.single (-m) c`. -/
theorem polyToLaurentInf_monomial (k : Type*) [CommSemiring k] (m : ℕ) (c : k) :
    polyToLaurentInf k (Polynomial.monomial m c) = HahnSeries.single (-(m : ℤ)) c := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, polyToLaurentInf_C, polyToLaurentInf_X_pow,
    HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

/-- Coefficient formula for `polyToLaurentInf k p`: coefficients of `p` sit at exponents `≤ 0`. -/
@[simp, grind =] theorem coeff_polyToLaurentInf {k : Type*} [CommSemiring k]
    (p : k[X]) (n : ℤ) :
    (polyToLaurentInf k p).coeff n = if n ≤ 0 then p.coeff (-n).toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq]
    split_ifs <;> simp only [Polynomial.coeff_add, add_zero]
  | monomial m c =>
    rw [polyToLaurentInf_monomial, HahnSeries.coeff_single]
    by_cases hn : n = -(m : ℤ)
    · subst hn
      rw [ite_eq_left rfl, ite_eq_left (by omega),
        show (-(-(m : ℤ))).toNat = m by omega, Polynomial.coeff_monomial_same]
    · rw [ite_eq_right hn]
      split_ifs
      · exact (Polynomial.coeff_monomial_of_ne c (by omega)).symm
      · rfl

/-- Every embedded polynomial has zero residue at infinity. -/
@[simp, grind =] theorem resInf_polyToLaurentInf {k : Type*} [CommSemiring k] (p : k[X]) :
    resInf (polyToLaurentInf k p) = 0 := by
  rw [resInf_def, coeff_polyToLaurentInf, ite_eq_right (by omega)]

/-- Over a field `k`, `polyToLaurentInf k` coincides with `RatFunc.toLaurentInf k` composed with
`algebraMap k[X] (RatFunc k)`. -/
theorem polyToLaurentInf_eq_toLaurentInf {k : Type*} [Field k] (p : k[X]) :
    polyToLaurentInf k p = RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) p) := by
  ext n; rw [coeff_polyToLaurentInf, RatFunc.coeff_toLaurentInf_poly]

/-- Every polynomial embedded via `RatFunc.toLaurentInf` has zero residue at infinity. -/
@[simp, grind =] theorem resInf_toLaurentInf_poly {k : Type*} [Field k] (p : k[X]) :
    resInf (RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) p)) = 0 := by
  rw [← polyToLaurentInf_eq_toLaurentInf, resInf_polyToLaurentInf]

/-- The shifted polynomial `T⁻ⁿ P` in `LaurentSeries k`, realized as
`HahnSeries.single (n : ℤ) 1 * polyToLaurentInf k P`. -/
noncomputable def shiftPoly {k : Type*} [CommSemiring k] (n : ℕ) (p : k[X]) : LaurentSeries k :=
  HahnSeries.single (n : ℤ) 1 * polyToLaurentInf k p

/-- Definitional unfolding of `shiftPoly`. -/
theorem shiftPoly_def {k : Type*} [CommSemiring k] (n : ℕ) (p : k[X]) :
    shiftPoly n p = HahnSeries.single (n : ℤ) 1 * polyToLaurentInf k p := by
  unfold shiftPoly; rfl

/-- Over a field `k`, `shiftPoly n p` equals `HahnSeries.single n 1 * toLaurentInf k p`. -/
theorem shiftPoly_eq_single_mul_toLaurentInf {k : Type*} [Field k] (n : ℕ) (p : k[X]) :
    shiftPoly n p =
      HahnSeries.single (n : ℤ) 1 * RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) p) := by
  rw [shiftPoly_def, polyToLaurentInf_eq_toLaurentInf]

@[simp, grind =] theorem shiftPoly_zero {k : Type*} [CommSemiring k] (n : ℕ) :
    shiftPoly n (0 : k[X]) = 0 := by rw [shiftPoly_def, map_zero, mul_zero]

@[simp, grind =] theorem shiftPoly_add {k : Type*} [CommSemiring k] (n : ℕ) (p q : k[X]) :
    shiftPoly n (p + q) = shiftPoly n p + shiftPoly n q := by
  rw [shiftPoly_def, shiftPoly_def, shiftPoly_def, map_add, mul_add]

@[simp, grind =] theorem shiftPoly_neg {k : Type*} [CommRing k] (n : ℕ) (p : k[X]) :
    shiftPoly n (-p) = -shiftPoly n p := by
  rw [shiftPoly_def, shiftPoly_def, map_neg, mul_neg]

@[simp, grind =] theorem shiftPoly_sub {k : Type*} [CommRing k] (n : ℕ) (p q : k[X]) :
    shiftPoly n (p - q) = shiftPoly n p - shiftPoly n q := by
  rw [shiftPoly_def, shiftPoly_def, shiftPoly_def, map_sub, mul_sub]

/-- Multiplying `shiftPoly n p` by `polyToLaurentInf k q` gives `shiftPoly n (p * q)`. -/
theorem shiftPoly_mul_polyToLaurentInf {k : Type*} [CommSemiring k] (n : ℕ) (p q : k[X]) :
    shiftPoly n p * polyToLaurentInf k q = shiftPoly n (p * q) := by
  rw [shiftPoly_def, shiftPoly_def, mul_assoc, ← map_mul]

/-- Symmetry of the bilinear pairing `(p, q) ↦ shiftPoly n p * polyToLaurentInf k q`. -/
theorem shiftPoly_mul_polyToLaurentInf_comm {k : Type*} [CommSemiring k] (n : ℕ) (p q : k[X]) :
    shiftPoly n p * polyToLaurentInf k q = shiftPoly n q * polyToLaurentInf k p := by
  rw [shiftPoly_mul_polyToLaurentInf, shiftPoly_mul_polyToLaurentInf, mul_comm]

/-- Coefficient formula for `shiftPoly n p`. -/
@[simp, grind =] theorem coeff_shiftPoly {k : Type*} [CommSemiring k]
    (n : ℕ) (p : k[X]) (m : ℤ) :
    (shiftPoly n p).coeff m = if m ≤ n then p.coeff ((n : ℤ) - m).toNat else 0 := by
  rw [shiftPoly_def, HahnSeries.coeff_single_mul, one_mul, coeff_polyToLaurentInf]
  by_cases hm : m ≤ n
  · rw [ite_eq_left (by omega), ite_eq_left hm]; congr 2; omega
  · rw [ite_eq_right (by omega), ite_eq_right hm]

/-- The residue of `T⁻ⁿ P` is `P.coeff (n - 1)` for `1 ≤ n` and `0` for `n = 0`. -/
theorem resInf_shiftPoly {k : Type*} [CommSemiring k] (n : ℕ) (p : k[X]) :
    resInf (shiftPoly n p) = if n = 0 then 0 else p.coeff (n - 1) := by
  rw [resInf_def, coeff_shiftPoly]
  rcases n with _ | n
  · simp
  · rw [ite_eq_left (by omega), ite_eq_right (Nat.succ_ne_zero n)]; congr 1; omega

/-- The residue of `T⁻ⁿ P Q` is `(P * Q).coeff (n - 1)` for `1 ≤ n` and `0` for `n = 0`. -/
theorem resInf_shiftPoly_mul {k : Type*} [CommSemiring k] (n : ℕ) (p q : k[X]) :
    resInf (shiftPoly n p * polyToLaurentInf k q) =
      if n = 0 then 0 else (p * q).coeff (n - 1) := by
  rw [shiftPoly_mul_polyToLaurentInf, resInf_shiftPoly]

/-- Explicit bilinear-form formula for the residue of `T⁻ⁿ P Q`:
`resInf (shiftPoly n p * polyToLaurentInf k q)` equals
`∑ i ∈ Finset.range n, p.coeff i * q.coeff (n - 1 - i)` for all `n : ℕ` (including `n = 0`). -/
theorem resInf_shiftPoly_mul_eq_sum {k : Type*} [CommSemiring k] (n : ℕ) (p q : k[X]) :
    resInf (shiftPoly n p * polyToLaurentInf k q) =
      ∑ i ∈ Finset.range n, p.coeff i * q.coeff (n - 1 - i) := by
  rw [resInf_shiftPoly_mul]
  rcases n with _ | n
  · simp
  · rw [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ p.coeff i * q.coeff j) n]

/-- Field-level formulation of `resInf_shiftPoly_mul_eq_sum` directly via `RatFunc.toLaurentInf`. -/
theorem resInf_single_mul_toLaurentInf_mul {k : Type*} [Field k] (n : ℕ) (p q : k[X]) :
    resInf (HahnSeries.single (n : ℤ) 1 *
      RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) p) *
      RatFunc.toLaurentInf k (algebraMap k[X] (RatFunc k) q)) =
      ∑ i ∈ Finset.range n, p.coeff i * q.coeff (n - 1 - i) := by
  rw [← polyToLaurentInf_eq_toLaurentInf, ← polyToLaurentInf_eq_toLaurentInf, ← shiftPoly_def,
    resInf_shiftPoly_mul_eq_sum]

end PolyEmbedding

section Torus

/-- The `k`-submodule of polynomials `k[X]` embedded in `LaurentSeries k`. -/
noncomputable def polySubmodule (k : Type*) [CommRing k] : Submodule k (LaurentSeries k) where
  carrier := Set.range (polyToLaurentInf k)
  add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p + q, map_add _ _ _⟩
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨p, rfl⟩
    refine ⟨Polynomial.C c * p, ?_⟩
    rw [map_mul, polyToLaurentInf_C, HahnSeries.C_apply, HahnSeries.single_zero_mul_eq_smul]

/-- Definitional carrier characterization of `polySubmodule`. -/
theorem polySubmodule_def (k : Type*) [CommRing k] :
    (polySubmodule k : Set (LaurentSeries k)) = Set.range (polyToLaurentInf k) := by
  unfold polySubmodule; rfl

/-- Membership characterization for `polySubmodule k`. -/
@[simp, grind =] theorem mem_polySubmodule {k : Type*} [CommRing k] (ξ : LaurentSeries k) :
    ξ ∈ polySubmodule k ↔ ∃ p : k[X], polyToLaurentInf k p = ξ := by
  unfold polySubmodule; rfl

/-- The canonical function-field torus `𝕋_k = k((T⁻¹)) / k[T]`. -/
abbrev InfTorus (k : Type*) [CommRing k] := LaurentSeries k ⧸ polySubmodule k

/-- The residue at infinity descended to the torus `InfTorus k = k((T⁻¹)) / k[T]`. -/
noncomputable def resInfTorus (k : Type*) [CommRing k] : InfTorus k →ₗ[k] k :=
  (polySubmodule k).liftQ (resInfLinearMap k) <| by
    rintro _ ⟨p, rfl⟩; exact resInf_polyToLaurentInf p

@[simp, grind =] theorem resInfTorus_mk {k : Type*} [CommRing k] (ξ : LaurentSeries k) :
    resInfTorus k (Submodule.Quotient.mk ξ) = resInf ξ := by
  unfold resInfTorus; rfl

end Torus

/-! ### 2. Canonical Additive Character on Finite Fields -/

section FiniteFieldAddChar

private theorem fourierChar_int (k : ℤ) : (Real.fourierChar (k : ℝ) : ℂ) = 1 := by
  rw [Real.fourierChar_apply]
  have h : ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private theorem fourierChar_add_int (x : ℝ) (k : ℤ) :
    (Real.fourierChar (x + k) : ℂ) = (Real.fourierChar x : ℂ) := by
  rw [AddChar.map_add_eq_mul, Circle.coe_mul, fourierChar_int, mul_one]

private theorem fourierChar_zmod_add {m : ℕ} (hm : 0 < m) (a b : ZMod m) :
    (Real.fourierChar (((a + b).val : ℝ) / (m : ℝ)) : ℂ) =
      (Real.fourierChar ((a.val : ℝ) / (m : ℝ)) : ℂ) *
        (Real.fourierChar ((b.val : ℝ) / (m : ℝ)) : ℂ) := by
  have : NeZero m := ⟨hm.ne'⟩
  set q : ℕ := (a.val + b.val) / m
  have hdiv : (a.val + b.val : ℕ) = (a + b).val + m * q := by
    rw [ZMod.val_add]; exact (Nat.mod_add_div (a.val + b.val) m).symm
  have hreal : ((a.val : ℝ) / (m : ℝ)) + ((b.val : ℝ) / (m : ℝ)) =
      (((a + b).val : ℝ) / (m : ℝ)) + ((q : ℤ) : ℝ) := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hcast : (a.val : ℝ) + (b.val : ℝ) = ((a + b).val : ℝ) + (m : ℝ) * (q : ℝ) := by
      exact_mod_cast hdiv
    rw [Int.cast_natCast]; field_simp [hm0]; linarith
  rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, hreal, fourierChar_add_int]

private theorem fourierChar_zmod_eq_one_iff {m : ℕ} (hm : 0 < m) (a : ZMod m) :
    (Real.fourierChar ((a.val : ℝ) / (m : ℝ)) : ℂ) = 1 ↔ a = 0 := by
  have : NeZero m := ⟨hm.ne'⟩
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [Real.fourierChar_apply, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hk' : (2 * Real.pi * Complex.I) * (((a.val : ℝ) / (m : ℝ) : ℝ) : ℂ) =
      (2 * Real.pi * Complex.I) * (k : ℂ) := by
    calc (2 * Real.pi * Complex.I) * (((a.val : ℝ) / (m : ℝ) : ℝ) : ℂ)
        = ↑(2 * Real.pi * ((a.val : ℝ) / (m : ℝ))) * Complex.I := by push_cast; ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = (2 * Real.pi * Complex.I) * (k : ℂ) := mul_comm _ _
  have hEqC : (((a.val : ℝ) / (m : ℝ) : ℝ) : ℂ) = (k : ℂ) := mul_left_cancel₀ h2piI hk'
  have hEqR : (a.val : ℝ) / (m : ℝ) = (k : ℝ) := by exact_mod_cast hEqC
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnonneg : (0 : ℝ) ≤ (k : ℝ) := hEqR ▸ div_nonneg (Nat.cast_nonneg _) hm_pos.le
  have hlt1 : (k : ℝ) < (1 : ℝ) := hEqR ▸ (div_lt_one hm_pos).mpr (by exact_mod_cast ZMod.val_lt a)
  have hk_ge : (0 : ℤ) ≤ k := by exact_mod_cast hnonneg
  have hk_lt : k < (1 : ℤ) := by exact_mod_cast hlt1
  have hk0 : k = 0 := by omega
  rw [hk0, Int.cast_zero, div_eq_zero_iff] at hEqR
  have hval0 : a.val = 0 := by
    rcases hEqR with h0 | hm0
    · exact_mod_cast h0
    · exact absurd hm0 hm_pos.ne'
  exact (ZMod.val_eq_zero a).mp hval0

/-- The canonical prime-field trace `Tr_{F / 𝔽_p} : F → ZMod (ringChar F)` on a field `F`. -/
private noncomputable def primeFieldTrace {F : Type*} [Field F] (x : F) : ZMod (ringChar F) :=
  @Algebra.trace (ZMod (ringChar F)) F _ _ (@ZMod.algebra F _ (ringChar F) (ringChar.charP F)) x

private theorem primeFieldTrace_zero {F : Type*} [Field F] : primeFieldTrace (0 : F) = 0 := by
  dsimp only [primeFieldTrace]; exact map_zero _

private theorem primeFieldTrace_add {F : Type*} [Field F] (x y : F) :
    primeFieldTrace (x + y) = primeFieldTrace x + primeFieldTrace y := by
  dsimp only [primeFieldTrace]; exact map_add _ x y

/-- The canonical additive character `e_F : F((T⁻¹)) → ℂ` of a finite field `F` of prime
characteristic `p = ringChar F`, defined via `Real.fourierChar` by
`e_F(ξ) = (Real.fourierChar (val(Tr_{F / 𝔽_p}(resInf ξ)) / p) : ℂ)`. -/
noncomputable def ffAddChar {F : Type*} [Field F] (ξ : LaurentSeries F) : ℂ :=
  (Real.fourierChar (((primeFieldTrace (resInf ξ)).val : ℝ) / (ringChar F : ℝ)) : ℂ)

/-- Definitional unfolding of `ffAddChar`. -/
theorem ffAddChar_def {F : Type*} [Field F] (ξ : LaurentSeries F) :
    ffAddChar ξ =
      (Real.fourierChar
        (((@Algebra.trace (ZMod (ringChar F)) F _ _
          (@ZMod.algebra F _ (ringChar F) (ringChar.charP F))
          (resInf ξ)).val : ℝ) / (ringChar F : ℝ)) : ℂ) := by
  unfold ffAddChar primeFieldTrace; rfl

/-- `ffAddChar ξ` depends only on the residue `resInf ξ`. -/
theorem ffAddChar_eq_single_one {F : Type*} [Field F] (ξ : LaurentSeries F) :
    ffAddChar ξ = ffAddChar (HahnSeries.single 1 (resInf ξ)) := by
  simp only [ffAddChar, resInf_single_one]

@[simp, grind =] theorem ffAddChar_zero {F : Type*} [Field F] :
    ffAddChar (0 : LaurentSeries F) = 1 := by
  simp only [ffAddChar, resInf_zero, primeFieldTrace_zero, ZMod.val_zero, Nat.cast_zero,
    zero_div, AddChar.map_zero_eq_one, Circle.coe_one]

/-- Unit modulus: `‖ffAddChar ξ‖ = 1` for every `ξ ∈ LaurentSeries F`. -/
@[simp, grind =] theorem norm_ffAddChar {F : Type*} [Field F] (ξ : LaurentSeries F) :
    ‖ffAddChar ξ‖ = 1 := Circle.norm_coe _

/-- Multiplicativity of `ffAddChar` on `LaurentSeries F` over any finite field `F`. -/
theorem ffAddChar_add {F : Type*} [Field F] [Finite F] (ξ η : LaurentSeries F) :
    ffAddChar (ξ + η) = ffAddChar ξ * ffAddChar η := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  simp only [ffAddChar, resInf_add, primeFieldTrace_add]
  exact fourierChar_zmod_add hp.pos _ _

/-- Negation corresponds to complex conjugation: `ffAddChar (-ξ) = conj (ffAddChar ξ)`. -/
theorem ffAddChar_neg {F : Type*} [Field F] [Finite F] (ξ : LaurentSeries F) :
    ffAddChar (-ξ) = starRingEnd ℂ (ffAddChar ξ) := by
  have hprod : ffAddChar (-ξ) * ffAddChar ξ = 1 := by
    rw [← ffAddChar_add, neg_add_cancel, ffAddChar_zero]
  have hnorm : starRingEnd ℂ (ffAddChar ξ) * ffAddChar ξ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ffAddChar, one_pow,
      Complex.ofReal_one]
  have hne : ffAddChar ξ ≠ 0 := fun h0 ↦ by
    have := norm_ffAddChar ξ; rw [h0, norm_zero] at this; exact zero_ne_one this
  exact mul_right_cancel₀ hne (hprod.trans hnorm.symm)

/-- Subtraction law `ffAddChar (ξ - η) = ffAddChar ξ * conj (ffAddChar η)`. -/
theorem ffAddChar_sub {F : Type*} [Field F] [Finite F] (ξ η : LaurentSeries F) :
    ffAddChar (ξ - η) = ffAddChar ξ * starRingEnd ℂ (ffAddChar η) := by
  rw [sub_eq_add_neg, ffAddChar_add, ffAddChar_neg]

/-- `ffAddChar` converts finite sums into finite products. -/
theorem ffAddChar_sum {ι F : Type*} [Field F] [Finite F]
    (s : Finset ι) (f : ι → LaurentSeries F) :
    ffAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ffAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, ffAddChar_add, ih, Finset.prod_insert ha]

/-- `ffAddChar` equals `1` on every embedded polynomial `polyToLaurentInf F P`. -/
@[simp, grind =] theorem ffAddChar_polyToLaurentInf {F : Type*} [Field F] (P : F[X]) :
    ffAddChar (polyToLaurentInf F P) = 1 := by
  simp only [ffAddChar, resInf_polyToLaurentInf, primeFieldTrace_zero, ZMod.val_zero,
    Nat.cast_zero, zero_div, AddChar.map_zero_eq_one, Circle.coe_one]

/-- `F[X]`-periodicity of `ffAddChar` under `polyToLaurentInf`. -/
@[simp, grind =] theorem ffAddChar_add_polyToLaurentInf {F : Type*} [Field F] [Finite F]
    (ξ : LaurentSeries F) (P : F[X]) :
    ffAddChar (ξ + polyToLaurentInf F P) = ffAddChar ξ := by
  rw [ffAddChar_add, ffAddChar_polyToLaurentInf, mul_one]

/-- `F[X]`-periodicity of `ffAddChar` under `RatFunc.toLaurentInf`. -/
@[simp, grind =] theorem ffAddChar_add_toLaurentInf_poly {F : Type*} [Field F] [Finite F]
    (ξ : LaurentSeries F) (P : F[X]) :
    ffAddChar (ξ + RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) P)) = ffAddChar ξ := by
  rw [← polyToLaurentInf_eq_toLaurentInf, ffAddChar_add_polyToLaurentInf]

private theorem primeFieldTrace_zmod_val {p : ℕ} [Fact p.Prime] (q : ℕ) (hq : q = p)
    [hc : CharP (ZMod p) q] (x : ZMod p) :
    (@Algebra.trace (ZMod q) (ZMod p) _ _ (@ZMod.algebra (ZMod p) _ q hc) x).val = x.val := by
  subst hq
  have hsub : @ZMod.algebra (ZMod q) _ q hc = Algebra.id (ZMod q) := Subsingleton.elim _ _
  rw [hsub, Algebra.trace_self_apply]

/-- Over a prime field `ZMod p`, `ffAddChar` simplifies to
`Complex.exp (2 * Real.pi * Complex.I * ((resInf ξ).val : ℂ) / p)`. -/
theorem ffAddChar_zmod {p : ℕ} [Fact p.Prime] (ξ : LaurentSeries (ZMod p)) :
    ffAddChar ξ =
      Complex.exp (2 * Real.pi * Complex.I * ((resInf ξ).val : ℂ) / (p : ℂ)) := by
  have hrc : ringChar (ZMod p) = p := ZMod.ringChar_zmod_n p
  have hval : (primeFieldTrace (resInf ξ)).val = (resInf ξ).val :=
    @primeFieldTrace_zmod_val p _ (ringChar (ZMod p)) hrc (ringChar.charP (ZMod p)) (resInf ξ)
  rw [ffAddChar, Real.fourierChar_apply, hval, hrc]; congr 1; push_cast; ring

/-- The canonical additive character `ffAddChar` descended to the torus `InfTorus F`. -/
noncomputable def ffAddCharTorus {F : Type*} [Field F] (x : InfTorus F) : ℂ :=
  (Real.fourierChar (((primeFieldTrace (resInfTorus F x)).val : ℝ) / (ringChar F : ℝ)) : ℂ)

@[simp, grind =] theorem ffAddCharTorus_mk {F : Type*} [Field F] (ξ : LaurentSeries F) :
    ffAddCharTorus (Submodule.Quotient.mk ξ) = ffAddChar ξ := by
  unfold ffAddCharTorus ffAddChar; rw [resInfTorus_mk]

@[simp, grind =] theorem ffAddCharTorus_zero {F : Type*} [Field F] :
    ffAddCharTorus (0 : InfTorus F) = 1 := by
  unfold ffAddCharTorus; exact ffAddChar_zero

/-- Multiplicativity of `ffAddCharTorus` on the torus `InfTorus F`. -/
theorem ffAddCharTorus_add {F : Type*} [Field F] [Finite F] (x y : InfTorus F) :
    ffAddCharTorus (x + y) = ffAddCharTorus x * ffAddCharTorus y := by
  induction x using Submodule.Quotient.induction_on with | _ ξ =>
  induction y using Submodule.Quotient.induction_on with | _ η =>
  exact ffAddChar_add ξ η

/-- Conjugation law for `ffAddCharTorus` on `InfTorus F`. -/
theorem ffAddCharTorus_neg {F : Type*} [Field F] [Finite F] (x : InfTorus F) :
    ffAddCharTorus (-x) = starRingEnd ℂ (ffAddCharTorus x) := by
  induction x using Submodule.Quotient.induction_on with | _ ξ =>
  exact ffAddChar_neg ξ

/-- Unit modulus for `ffAddCharTorus` on `InfTorus F`. -/
@[simp, grind =] theorem norm_ffAddCharTorus {F : Type*} [Field F] (x : InfTorus F) :
    ‖ffAddCharTorus x‖ = 1 := Circle.norm_coe _

/-- Single-coordinate character orthogonality on a finite field `F`:
`∑ g : F, ffAddChar (HahnSeries.single 1 (a * g)) = if a = 0 then Nat.card F else 0`. -/
theorem sum_ffAddChar_single_one {F : Type*} [Field F] [Fintype F] (a : F) [Decidable (a = 0)] :
    ∑ g : F, ffAddChar (HahnSeries.single 1 (a * g)) =
      if a = 0 then (Nat.card F : ℂ) else 0 := by
  split_ifs with ha
  · subst ha
    simp only [zero_mul, map_zero, ffAddChar_zero, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]
  · have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
    let : Algebra (ZMod (ringChar F)) F := @ZMod.algebra F _ (ringChar F) (ringChar.charP F)
    obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate F ha
    have hc_ne : ffAddChar (HahnSeries.single 1 (a * b)) ≠ 1 := by
      rw [ffAddChar, resInf_single_one]
      intro h1
      exact hb ((fourierChar_zmod_eq_one_iff hp.pos (primeFieldTrace (a * b))).mp h1)
    have hshift :
        ∑ g : F, ffAddChar (HahnSeries.single 1 (a * g)) =
          ffAddChar (HahnSeries.single 1 (a * b)) *
            ∑ g : F, ffAddChar (HahnSeries.single 1 (a * g)) := by
      calc ∑ g : F, ffAddChar (HahnSeries.single 1 (a * g))
          = ∑ g : F, ffAddChar (HahnSeries.single 1 (a * (b + g))) :=
            (Equiv.sum_comp (Equiv.addLeft b)
              (fun g ↦ ffAddChar (HahnSeries.single 1 (a * g)))).symm
        _ = ∑ g : F,
              ffAddChar (HahnSeries.single 1 (a * b)) *
                ffAddChar (HahnSeries.single 1 (a * g)) :=
            Finset.sum_congr rfl fun g _ ↦ by
              rw [mul_add, HahnSeries.single_add, ffAddChar_add]
        _ = ffAddChar (HahnSeries.single 1 (a * b)) *
              ∑ g : F, ffAddChar (HahnSeries.single 1 (a * g)) := by rw [← Finset.mul_sum]
    have hmul0 : (ffAddChar (HahnSeries.single 1 (a * b)) - 1) *
        ∑ g : F, ffAddChar (HahnSeries.single 1 (a * g)) = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hc_ne)

/-- Concrete character evaluation over `ZMod 3`: `ffAddChar (single 1 1) = exp(2π i / 3)`. -/
theorem ffAddChar_single_one_zmod3 :
    ffAddChar (HahnSeries.single 1 (1 : ZMod 3)) =
      Complex.exp (2 * Real.pi * Complex.I / 3) := by
  rw [ffAddChar_zmod, resInf_single_one, ZMod.val_one]; norm_num

end FiniteFieldAddChar

end LaurentSeries

/-! ### 3. Single-Field Fourier Analysis on Monic Degree-`n` Polynomials -/

namespace Polynomial

section SingleFieldFourier

variable {F : Type*} [Field F] [Finite F]

/-- The discrete Fourier transform of `η : F[X] → ℂ` over the monic degree-`n` polynomial stratum
`monicPolysOfNatDegree F n`, evaluated at `ξ ∈ F((T⁻¹))`:
`η̂(ξ) = ∑_{G ∈ 𝕄_{F, n}} η(G) e_F(ξ G)`. -/
noncomputable def monicFourier (n : ℕ) (η : F[X] → ℂ) (ξ : LaurentSeries F) : ℂ :=
  ∑ G ∈ monicPolysOfNatDegree F n,
    η G * LaurentSeries.ffAddChar (ξ * LaurentSeries.polyToLaurentInf F G)

/-- Definitional unfolding of `monicFourier`. -/
theorem monicFourier_def (n : ℕ) (η : F[X] → ℂ) (ξ : LaurentSeries F) :
    monicFourier n η ξ =
      ∑ G ∈ monicPolysOfNatDegree F n,
        η G * LaurentSeries.ffAddChar (ξ * LaurentSeries.polyToLaurentInf F G) := by
  unfold monicFourier; rfl

/-- Formulation of `monicFourier` directly in terms of `RatFunc.toLaurentInf`. -/
theorem monicFourier_eq_sum_toLaurentInf (n : ℕ) (η : F[X] → ℂ) (ξ : LaurentSeries F) :
    monicFourier n η ξ =
      ∑ G ∈ monicPolysOfNatDegree F n,
        η G * LaurentSeries.ffAddChar
          (ξ * RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) G)) :=
  Finset.sum_congr rfl fun _ _ ↦ by rw [LaurentSeries.polyToLaurentInf_eq_toLaurentInf]

/-- Additivity of `monicFourier` in the weight function `η`. -/
theorem monicFourier_add (n : ℕ) (η₁ η₂ : F[X] → ℂ) (ξ : LaurentSeries F) :
    monicFourier n (fun G ↦ η₁ G + η₂ G) ξ = monicFourier n η₁ ξ + monicFourier n η₂ ξ := by
  simp only [monicFourier, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `monicFourier` in the weight function `η`. -/
theorem monicFourier_smul (n : ℕ) (c : ℂ) (η : F[X] → ℂ) (ξ : LaurentSeries F) :
    monicFourier n (fun G ↦ c * η G) ξ = c * monicFourier n η ξ := by
  simp only [monicFourier, mul_assoc, Finset.mul_sum]

/-- Evaluation of `monicFourier` at `ξ = 0` is the unweighted sum over `𝕄_{F, n}`. -/
@[simp, grind =] theorem monicFourier_zero_point (n : ℕ) (η : F[X] → ℂ) :
    monicFourier n η 0 = ∑ G ∈ monicPolysOfNatDegree F n, η G := by simp [monicFourier]

/-- `F[X]`-periodicity of `monicFourier` in the frequency argument `ξ`. -/
@[simp, grind =] theorem monicFourier_add_polyToLaurentInf (n : ℕ) (η : F[X] → ℂ)
    (ξ : LaurentSeries F) (P : F[X]) :
    monicFourier n η (ξ + LaurentSeries.polyToLaurentInf F P) = monicFourier n η ξ :=
  Finset.sum_congr rfl fun _ _ ↦ by
    rw [add_mul, ← map_mul, LaurentSeries.ffAddChar_add_polyToLaurentInf]

private noncomputable def monicFromCoeffs (n : ℕ) (v : Fin n → F) : F[X] :=
  X ^ n + ∑ i : Fin n, monomial i.1 (v i)

omit [Finite F] in
private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → F[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

omit [Finite F] in
private theorem coeff_monicFromCoeffs (n : ℕ) (v : Fin n → F) (m : ℕ) :
    (monicFromCoeffs n v).coeff m =
      if h : m < n then v ⟨m, h⟩ else if m = n then 1 else 0 := by
  classical
  rw [monicFromCoeffs, coeff_add, coeff_X_pow, coeff_finset_sum]
  by_cases hlt : m < n
  · rw [dite_eq_left hlt, ite_eq_right hlt.ne, zero_add]
    rw [Finset.sum_eq_single ⟨m, hlt⟩
      (fun j _ hj ↦ by rw [coeff_monomial_apply, ite_eq_right (fun h ↦ hj (Fin.ext h))])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  · rw [dite_eq_right hlt]
    have hsum0 : ∑ i : Fin n, (monomial i.1 (v i)).coeff m = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [coeff_monomial_apply, ite_eq_right (by omega)]
    rw [hsum0, add_zero]

private theorem monicFromCoeffs_mem (n : ℕ) (v : Fin n → F) :
    monicFromCoeffs n v ∈ monicPolysOfNatDegree F n := by
  rw [mem_monicPolysOfNatDegree]
  have hrem : (∑ i : Fin n, monomial i.1 (v i)).degree < (X ^ n : F[X]).degree := by
    rw [degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm; rw [coeff_finset_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [coeff_monomial_apply, ite_eq_right (by omega)]
  exact ⟨(monic_X_pow n).add_of_left hrem, by
    rw [monicFromCoeffs,
      Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hrem),
      natDegree_X_pow]⟩

private noncomputable def monicEquivFinFun (n : ℕ) :
    {G : F[X] // G ∈ monicPolysOfNatDegree F n} ≃ (Fin n → F) where
  toFun G i := G.1.coeff i.1
  invFun v := ⟨monicFromCoeffs n v, monicFromCoeffs_mem n v⟩
  left_inv G := Subtype.ext <| by
    obtain ⟨hGm, hGdeg⟩ := (mem_monicPolysOfNatDegree n).mp G.2
    ext m; rw [coeff_monicFromCoeffs]
    by_cases hlt : m < n
    · rw [dite_eq_left hlt]
    · rw [dite_eq_right hlt]
      by_cases heq : m = n
      · rw [ite_eq_left heq, heq]
        have hlc : G.1.coeff n = 1 := by
          have h1 : G.1.coeff G.1.natDegree = 1 := hGm.leadingCoeff
          rwa [hGdeg] at h1
        exact hlc.symm
      · rw [ite_eq_right heq]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  right_inv v := by ext i; simp [coeff_monicFromCoeffs, i.2]

private theorem coeff_lt_eq_zero_iff_eq_X_pow {n : ℕ} {P : F[X]}
    (hP : P ∈ monicPolysOfNatDegree F n) :
    (∀ j < n, P.coeff j = 0) ↔ P = X ^ n := by
  obtain ⟨hPm, hPdeg⟩ := (mem_monicPolysOfNatDegree n).mp hP
  refine ⟨fun h ↦ ?_, fun h j hj ↦ by rw [h, coeff_X_pow, ite_eq_right hj.ne]⟩
  ext m; rw [coeff_X_pow]
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne, h m hlt]
  · rw [ite_eq_left rfl, ← hPdeg]; exact hPm.leadingCoeff
  · rw [ite_eq_right hgt.ne', Polynomial.coeff_eq_zero_of_natDegree_lt (hPdeg ▸ hgt)]

omit [Finite F] in
private theorem single_one_sum {ι : Type*} (s : Finset ι) (f : ι → F) :
    HahnSeries.single (1 : ℤ) (∑ i ∈ s, f i) = ∑ i ∈ s, HahnSeries.single (1 : ℤ) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, HahnSeries.single_add, ih, Finset.sum_insert ha]

/-- General character orthogonality on `monicPolysOfNatDegree F n`: for any polynomial `P : F[X]`,
`∑ G ∈ 𝕄_{F, n}, e_F(T⁻ⁿ P G)` equals `|F|^n` if all coefficients of `P` of index `< n` vanish,
and `0` otherwise. -/
theorem sum_monicPolysOfNatDegree_ffAddChar_shiftPoly (n : ℕ) (P : F[X])
    [Decidable (∀ j < n, P.coeff j = 0)] :
    ∑ G ∈ monicPolysOfNatDegree F n,
      LaurentSeries.ffAddChar
        (LaurentSeries.shiftPoly n P * LaurentSeries.polyToLaurentInf F G) =
      if ∀ j < n, P.coeff j = 0 then (Nat.card F : ℂ) ^ n else 0 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hstep1 :
      ∑ G ∈ monicPolysOfNatDegree F n,
        LaurentSeries.ffAddChar
          (LaurentSeries.shiftPoly n P * LaurentSeries.polyToLaurentInf F G) =
        ∑ v : Fin n → F,
          ∏ i : Fin n,
            LaurentSeries.ffAddChar (HahnSeries.single 1 (P.coeff (n - 1 - i.1) * v i)) := by
    rw [← Finset.sum_coe_sort (monicPolysOfNatDegree F n)]
    refine Fintype.sum_equiv (monicEquivFinFun (F := F) n) _ _ fun G ↦ ?_
    rw [LaurentSeries.ffAddChar_eq_single_one,
      LaurentSeries.shiftPoly_mul_polyToLaurentInf_comm,
      LaurentSeries.resInf_shiftPoly_mul_eq_sum]
    have hsum :
        (∑ i ∈ Finset.range n, G.1.coeff i * P.coeff (n - 1 - i)) =
          ∑ i : Fin n, P.coeff (n - 1 - i.1) * monicEquivFinFun n G i := by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsum, single_one_sum, LaurentSeries.ffAddChar_sum]
  have hfactor :
      (∑ v : Fin n → F,
        ∏ i : Fin n,
          LaurentSeries.ffAddChar (HahnSeries.single 1 (P.coeff (n - 1 - i.1) * v i))) =
      ∏ i : Fin n, ∑ g : F,
        LaurentSeries.ffAddChar (HahnSeries.single 1 (P.coeff (n - 1 - i.1) * g)) := by
    simpa using (Finset.prod_univ_sum (fun _ : Fin n ↦ (Finset.univ : Finset F))
      (fun (i : Fin n) (g : F) ↦
        LaurentSeries.ffAddChar (HahnSeries.single 1 (P.coeff (n - 1 - i.1) * g)))).symm
  rw [hstep1, hfactor]
  have hinner :
      ∏ i : Fin n, ∑ g : F,
        LaurentSeries.ffAddChar (HahnSeries.single 1 (P.coeff (n - 1 - i.1) * g)) =
      ∏ i : Fin n, if P.coeff (n - 1 - i.1) = 0 then (Nat.card F : ℂ) else 0 :=
    Finset.prod_congr rfl fun _ _ ↦ LaurentSeries.sum_ffAddChar_single_one _
  rw [hinner]
  split_ifs with hzero
  · have hconst :
        ∏ i : Fin n, (if P.coeff (n - 1 - i.1) = 0 then (Nat.card F : ℂ) else 0) =
          ∏ _ : Fin n, (Nat.card F : ℂ) :=
      Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hzero _ (by omega))
    rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · push Not at hzero
    obtain ⟨j, hjlt, hjne⟩ := hzero
    refine Finset.prod_eq_zero (i := ⟨n - 1 - j, by omega⟩) (Finset.mem_univ _) ?_
    have hidx : n - 1 - (n - 1 - j) = j := by omega
    rw [hidx, ite_eq_right hjne]

/-- Character orthogonality for monic polynomials `P ∈ monicPolysOfNatDegree F n`:
`∑ G ∈ 𝕄_{F, n}, e_F(T⁻ⁿ P G) = |F|^n` if `P = X^n`, and `0` otherwise. -/
theorem sum_monicPolysOfNatDegree_ffAddChar_shiftPoly_of_mem {n : ℕ} {P : F[X]}
    (hP : P ∈ monicPolysOfNatDegree F n) [Decidable (P = X ^ n)] :
    ∑ G ∈ monicPolysOfNatDegree F n,
      LaurentSeries.ffAddChar
        (LaurentSeries.shiftPoly n P * LaurentSeries.polyToLaurentInf F G) =
      if P = X ^ n then (Nat.card F : ℂ) ^ n else 0 := by
  classical
  rw [sum_monicPolysOfNatDegree_ffAddChar_shiftPoly]
  have hiff := coeff_lt_eq_zero_iff_eq_X_pow hP
  by_cases h : P = X ^ n
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Negated-frequency character orthogonality for `P ∈ monicPolysOfNatDegree F n`:
`∑ G ∈ 𝕄_{F, n}, e_F(-T⁻ⁿ P G) = |F|^n` if `P = X^n`, and `0` otherwise. -/
theorem sum_monicPolysOfNatDegree_ffAddChar_neg_shiftPoly_of_mem {n : ℕ} {P : F[X]}
    (hP : P ∈ monicPolysOfNatDegree F n) [Decidable (P = X ^ n)] :
    ∑ G ∈ monicPolysOfNatDegree F n,
      LaurentSeries.ffAddChar
        (-LaurentSeries.shiftPoly n P * LaurentSeries.polyToLaurentInf F G) =
      if P = X ^ n then (Nat.card F : ℂ) ^ n else 0 := by
  classical
  have hrewrite :
      ∑ G ∈ monicPolysOfNatDegree F n,
        LaurentSeries.ffAddChar
          (-LaurentSeries.shiftPoly n P * LaurentSeries.polyToLaurentInf F G) =
        ∑ G ∈ monicPolysOfNatDegree F n,
          LaurentSeries.ffAddChar
            (LaurentSeries.shiftPoly n (-P) * LaurentSeries.polyToLaurentInf F G) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [LaurentSeries.shiftPoly_neg]
  rw [hrewrite, sum_monicPolysOfNatDegree_ffAddChar_shiftPoly]
  have hiff : (∀ j < n, (-P).coeff j = 0) ↔ P = X ^ n := by
    simpa [Polynomial.coeff_neg] using coeff_lt_eq_zero_iff_eq_X_pow hP
  by_cases h : P = X ^ n
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Difference orthogonality on `𝕄_{F, n}`: for `P, Q ∈ monicPolysOfNatDegree F n`,
`∑ G ∈ 𝕄_{F, n}, e_F(T⁻ⁿ (P - Q) G) = |F|^n` if `P = Q`, and `0` otherwise. -/
theorem sum_monicPolysOfNatDegree_ffAddChar_shiftPoly_sub_of_mem {n : ℕ} {P Q : F[X]}
    (hP : P ∈ monicPolysOfNatDegree F n) (hQ : Q ∈ monicPolysOfNatDegree F n)
    [Decidable (P = Q)] :
    ∑ G ∈ monicPolysOfNatDegree F n,
      LaurentSeries.ffAddChar
        (LaurentSeries.shiftPoly n (P - Q) * LaurentSeries.polyToLaurentInf F G) =
      if P = Q then (Nat.card F : ℂ) ^ n else 0 := by
  classical
  rw [sum_monicPolysOfNatDegree_ffAddChar_shiftPoly]
  obtain ⟨hPm, hPdeg⟩ := (mem_monicPolysOfNatDegree n).mp hP
  obtain ⟨hQm, hQdeg⟩ := (mem_monicPolysOfNatDegree n).mp hQ
  have hiff : (∀ j < n, (P - Q).coeff j = 0) ↔ P = Q := by
    refine ⟨fun h ↦ ?_, fun h j _ ↦ by simp [h]⟩
    ext m
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact sub_eq_zero.mp (by simpa [Polynomial.coeff_sub] using h m hlt)
    · have hp1 : P.coeff m = 1 := hPdeg ▸ hPm.leadingCoeff
      have hq1 : Q.coeff m = 1 := hQdeg ▸ hQm.leadingCoeff
      rw [hp1, hq1]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hPdeg ▸ hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hQdeg ▸ hgt)]
  by_cases h : P = Q
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Discrete Fourier inversion on `𝕄_{F, n}`: for any `η : F[X] → ℂ` and
`P ∈ monicPolysOfNatDegree F n`,
`η P = |F|⁻ⁿ ∑_{G ∈ 𝕄_{F, n}} monicFourier n η (T⁻ⁿ G) · e_F(-T⁻ⁿ G P)`. -/
theorem monicFourier_inversion {n : ℕ} (η : F[X] → ℂ) {P : F[X]}
    (hP : P ∈ monicPolysOfNatDegree F n) :
    η P = ((Nat.card F : ℂ) ^ n)⁻¹ *
      ∑ G ∈ monicPolysOfNatDegree F n,
        monicFourier n η (LaurentSeries.shiftPoly n G) *
          LaurentSeries.ffAddChar
            (-(LaurentSeries.shiftPoly n G * LaurentSeries.polyToLaurentInf F P)) := by
  classical
  have hq0 : ((Nat.card F : ℂ) ^ n) ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hsum :
      ∑ G ∈ monicPolysOfNatDegree F n,
        monicFourier n η (LaurentSeries.shiftPoly n G) *
          LaurentSeries.ffAddChar
            (-(LaurentSeries.shiftPoly n G * LaurentSeries.polyToLaurentInf F P)) =
      (Nat.card F : ℂ) ^ n * η P := by
    simp only [monicFourier, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner :
        ∀ H ∈ monicPolysOfNatDegree F n,
          ∑ G ∈ monicPolysOfNatDegree F n,
            η H * LaurentSeries.ffAddChar
              (LaurentSeries.shiftPoly n G * LaurentSeries.polyToLaurentInf F H) *
              LaurentSeries.ffAddChar
                (-(LaurentSeries.shiftPoly n G * LaurentSeries.polyToLaurentInf F P)) =
          η H * (if H = P then (Nat.card F : ℂ) ^ n else 0) := by
      intro H hH
      have hterm :
          ∀ G : F[X],
            η H * LaurentSeries.ffAddChar
              (LaurentSeries.shiftPoly n G * LaurentSeries.polyToLaurentInf F H) *
              LaurentSeries.ffAddChar
                (-(LaurentSeries.shiftPoly n G * LaurentSeries.polyToLaurentInf F P)) =
            η H * LaurentSeries.ffAddChar
              (LaurentSeries.shiftPoly n (H - P) * LaurentSeries.polyToLaurentInf F G) := by
        intro G
        rw [mul_assoc, ← LaurentSeries.ffAddChar_add]; congr 2
        rw [LaurentSeries.shiftPoly_sub, sub_mul, sub_eq_add_neg,
          LaurentSeries.shiftPoly_mul_polyToLaurentInf_comm n H G,
          LaurentSeries.shiftPoly_mul_polyToLaurentInf_comm n P G]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [sum_monicPolysOfNatDegree_ffAddChar_shiftPoly_sub_of_mem hH hP]
    rw [Finset.sum_congr rfl hinner]; simp [hP, mul_comm]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]

/-- Parseval–Plancherel identity on `𝕄_{F, n}`: for any `η ζ : F[X] → ℂ`,
`∑_{P ∈ 𝕄_{F, n}} η(P) ζ(P) = |F|⁻ⁿ ∑_{G ∈ 𝕄_{F, n}} η̂(T⁻ⁿ G) ζ̂(-T⁻ⁿ G)`. -/
theorem monicFourier_parseval (n : ℕ) (η ζ : F[X] → ℂ) :
    ∑ P ∈ monicPolysOfNatDegree F n, η P * ζ P =
      ((Nat.card F : ℂ) ^ n)⁻¹ *
        ∑ G ∈ monicPolysOfNatDegree F n,
          monicFourier n η (LaurentSeries.shiftPoly n G) *
            monicFourier n ζ (-LaurentSeries.shiftPoly n G) := by
  classical
  have hq0 : ((Nat.card F : ℂ) ^ n) ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hsum :
      ∑ G ∈ monicPolysOfNatDegree F n,
        monicFourier n η (LaurentSeries.shiftPoly n G) *
          monicFourier n ζ (-LaurentSeries.shiftPoly n G) =
      (Nat.card F : ℂ) ^ n * ∑ P ∈ monicPolysOfNatDegree F n, η P * ζ P := by
    calc ∑ G ∈ monicPolysOfNatDegree F n,
            monicFourier n η (LaurentSeries.shiftPoly n G) *
              monicFourier n ζ (-LaurentSeries.shiftPoly n G)
        = ∑ G ∈ monicPolysOfNatDegree F n,
            ∑ P ∈ monicPolysOfNatDegree F n,
              ∑ Q ∈ monicPolysOfNatDegree F n,
                η P * ζ Q * LaurentSeries.ffAddChar
                  (LaurentSeries.shiftPoly n (P - Q) * LaurentSeries.polyToLaurentInf F G) := by
          refine Finset.sum_congr rfl fun G _ ↦ ?_
          simp only [monicFourier, Finset.sum_mul]
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Q _ ↦ ?_
          have harg :
              LaurentSeries.shiftPoly n G * LaurentSeries.polyToLaurentInf F P +
                -LaurentSeries.shiftPoly n G * LaurentSeries.polyToLaurentInf F Q =
              LaurentSeries.shiftPoly n (P - Q) * LaurentSeries.polyToLaurentInf F G := by
            rw [LaurentSeries.shiftPoly_sub, sub_mul, sub_eq_add_neg, neg_mul,
              LaurentSeries.shiftPoly_mul_polyToLaurentInf_comm n P G,
              LaurentSeries.shiftPoly_mul_polyToLaurentInf_comm n Q G]
          rw [← harg, LaurentSeries.ffAddChar_add]; ring
      _ = ∑ P ∈ monicPolysOfNatDegree F n,
            ∑ Q ∈ monicPolysOfNatDegree F n,
              η P * ζ Q *
                ∑ G ∈ monicPolysOfNatDegree F n,
                  LaurentSeries.ffAddChar
                    (LaurentSeries.shiftPoly n (P - Q) * LaurentSeries.polyToLaurentInf F G) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
      _ = ∑ P ∈ monicPolysOfNatDegree F n,
            ∑ Q ∈ monicPolysOfNatDegree F n,
              η P * ζ Q * (if P = Q then (Nat.card F : ℂ) ^ n else 0) :=
          Finset.sum_congr rfl fun _ hP ↦ Finset.sum_congr rfl fun _ hQ ↦ by
            rw [sum_monicPolysOfNatDegree_ffAddChar_shiftPoly_sub_of_mem hP hQ]
      _ = (Nat.card F : ℂ) ^ n * ∑ P ∈ monicPolysOfNatDegree F n, η P * ζ P := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ hP ↦ by simp [hP, mul_comm]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]

/-- Hermitian `L²` Plancherel norm identity on `𝕄_{F, n}`:
`∑_{P ∈ 𝕄_{F, n}} ‖η(P)‖² = |F|⁻ⁿ ∑_{G ∈ 𝕄_{F, n}} ‖η̂(T⁻ⁿ G)‖²`. -/
theorem monicFourier_plancherel_norm_sq (n : ℕ) (η : F[X] → ℂ) :
    ∑ P ∈ monicPolysOfNatDegree F n, ‖η P‖ ^ 2 =
      ((Nat.card F : ℝ) ^ n)⁻¹ *
        ∑ G ∈ monicPolysOfNatDegree F n,
          ‖monicFourier n η (LaurentSeries.shiftPoly n G)‖ ^ 2 := by
  have hconj : ∀ ξ : LaurentSeries F,
      monicFourier n (fun P ↦ starRingEnd ℂ (η P)) (-ξ) =
        starRingEnd ℂ (monicFourier n η ξ) := fun ξ ↦ by
    simp only [monicFourier, map_sum, map_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [neg_mul, LaurentSeries.ffAddChar_neg]
  have hparse := monicFourier_parseval (F := F) n η (fun P ↦ starRingEnd ℂ (η P))
  have hlhs :
      ∑ P ∈ monicPolysOfNatDegree F n, η P * starRingEnd ℂ (η P) =
        ((∑ P ∈ monicPolysOfNatDegree F n, ‖η P‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hrhs :
      ((Nat.card F : ℂ) ^ n)⁻¹ *
        ∑ G ∈ monicPolysOfNatDegree F n,
          monicFourier n η (LaurentSeries.shiftPoly n G) *
            monicFourier n (fun P ↦ starRingEnd ℂ (η P)) (-LaurentSeries.shiftPoly n G) =
      ((((Nat.card F : ℝ) ^ n)⁻¹ *
        ∑ G ∈ monicPolysOfNatDegree F n,
          ‖monicFourier n η (LaurentSeries.shiftPoly n G)‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [hlhs, hrhs] at hparse
  exact_mod_cast hparse

end SingleFieldFourier

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

private theorem X_add_one_mem_monicPolys_one_zmod3 :
    (X + 1 : (ZMod 3)[X]) ∈ monicPolysOfNatDegree (ZMod 3) 1 := by
  rw [mem_monicPolysOfNatDegree]
  have hlt : (1 : (ZMod 3)[X]).degree < (X : (ZMod 3)[X]).degree := by
    rw [degree_one, degree_X]; exact WithBot.coe_lt_coe.mpr (by decide)
  exact ⟨monic_X.add_of_left hlt, by
    rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hlt),
      natDegree_X]⟩

/-- Positive orthogonality witness over `ZMod 3` at `n = 1`: `P = X` yields `3`. -/
theorem sum_monicPolysOfNatDegree_one_X_zmod3 :
    ∑ G ∈ monicPolysOfNatDegree (ZMod 3) 1,
      LaurentSeries.ffAddChar
        (LaurentSeries.shiftPoly 1 (X : (ZMod 3)[X]) *
          LaurentSeries.polyToLaurentInf (ZMod 3) G) = 3 := by
  have hX : (X : (ZMod 3)[X]) ∈ monicPolysOfNatDegree (ZMod 3) 1 :=
    (mem_monicPolysOfNatDegree 1).mpr ⟨monic_X, natDegree_X⟩
  rw [sum_monicPolysOfNatDegree_ffAddChar_shiftPoly_of_mem hX]; simp

/-- Negative orthogonality witness over `ZMod 3` at `n = 1`: `P = X + 1` yields `0`. -/
theorem sum_monicPolysOfNatDegree_one_X_add_one_zmod3 :
    ∑ G ∈ monicPolysOfNatDegree (ZMod 3) 1,
      LaurentSeries.ffAddChar
        (LaurentSeries.shiftPoly 1 (X + 1 : (ZMod 3)[X]) *
          LaurentSeries.polyToLaurentInf (ZMod 3) G) = 0 := by
  have hne : (X + 1 : (ZMod 3)[X]) ≠ X ^ 1 := fun h ↦ by
    have hc := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 0) h; simp at hc
  rw [sum_monicPolysOfNatDegree_ffAddChar_shiftPoly_of_mem X_add_one_mem_monicPolys_one_zmod3,
    ite_eq_right hne]

/-- Concrete Fourier inversion witness over `ZMod 3` at `n = 1` evaluated at `X + 1`. -/
theorem monicFourier_inversion_witness_zmod3 (η : (ZMod 3)[X] → ℂ) :
    η (X + 1) = (3 : ℂ)⁻¹ *
      ∑ G ∈ monicPolysOfNatDegree (ZMod 3) 1,
        monicFourier 1 η (LaurentSeries.shiftPoly 1 G) *
          LaurentSeries.ffAddChar
            (-(LaurentSeries.shiftPoly 1 G *
              LaurentSeries.polyToLaurentInf (ZMod 3) (X + 1))) := by
  simpa [Nat.card_zmod] using monicFourier_inversion η X_add_one_mem_monicPolys_one_zmod3

end Witnesses

end Polynomial
