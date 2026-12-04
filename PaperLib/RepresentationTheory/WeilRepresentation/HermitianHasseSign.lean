module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hermitian Discriminant Signs, Rallis Doubling Spaces, and Lagrangian Splitting

This module develops the sesquilinear discriminant algebra and Rallis doubling geometry underlying
local unitary theta correspondence:

1. **Binomial sign arithmetic and quadratic norm-coset characters**: the triangular sign exponent
   `t(n) = n * (n - 1) / 2`, its exact additive law `t(m + n) = t(m) + t(n) + m * n`, and
   quadratic norm-coset sign characters `QuadraticNormSign F d` on `QuadraticAlgebra F d 0`,
   instantiated both in the archimedean ramified regime `ω(-1) = -1` over `(ℝ, -1)` and `(ℚ, -1)`
   and in the non-archimedean inert `3`-adic unramified regime `ω₃(-1) = +1`, `ω₃(3) = -1`.
2. **Nondegenerate Hermitian Gram forms and normalized Hasse–Kudla discriminant signs**:
   `HermitianGram F d n`, congruence invariance `det(gᴴ H g).re = Nm(det g) * (det H).re`,
   the orthogonal direct sum law `ε(H₁ ⊕ H₂) = ω(-1)^(m * n) * ε(H₁) * ε(H₂)`, hyperbolic plane
   sign stability `ε(H ⊕ J₂) = ε(H)`, exhaustive realization of both sign fibers in every positive
   rank when `ω` is nontrivial, and split-extension collapse over `QuadraticAlgebra F 1 0`.
3. **Rallis doubling Hermitian spaces and diagonal Lagrangian splitting**: the rank-`2n` doubling
   form `H ⊕ (-H)`, conjugate symmetry of the sesquilinear pairing, identical vanishing on the
   rank-`n` diagonal Lagrangian `Δ_n = {(v, v)}`, canonical normalized Hasse–Kudla sign `+1`, and
   explicit `GL_{2n}` congruence to the standard split hyperbolic matrix.

## Main declarations

* `WeilRepresentation.HermitianHasseSign.QuadraticNormSign`
* `WeilRepresentation.HermitianHasseSign.realGaussianNormSign`
* `WeilRepresentation.HermitianHasseSign.ratThreeAdicNormSign`
* `WeilRepresentation.HermitianHasseSign.HermitianGram`
* `WeilRepresentation.HermitianHasseSign.realSplitRankTwoGram`
* `WeilRepresentation.HermitianHasseSign.ratDefiniteRankThreeGram`
* `WeilRepresentation.HermitianHasseSign.hasseSign_ground_hermitianGrams`
* `WeilRepresentation.HermitianHasseSign.HermitianGram.hasseSign_congruenceGram`
* `WeilRepresentation.HermitianHasseSign.HermitianGram.hasseSign_orthogonalSumGram`
* `WeilRepresentation.HermitianHasseSign.exists_complementary_gram_pair`
* `WeilRepresentation.HermitianHasseSign.split_hasseSign_collapse`
* `WeilRepresentation.HermitianHasseSign.rallisDoubling_isotropic_on_diagLagrangian`
* `WeilRepresentation.HermitianHasseSign.rallisDoubling_congruent_splitHyperbolic`

## References

* M. Harris, S. S. Kudla, and W. J. Sweet (1996), *Theta dichotomy for unitary groups*,
  J. Amer. Math. Soc. 9, 941–1004.
* W. T. Gan and A. Ichino (2014), *Formal degrees and local theta correspondence*,
  Invent. Math. 195, 509–672.
* B. Sun and C.-B. Zhu (2015), *Conservation relations for local theta correspondence*,
  J. Amer. Math. Soc. 28, 939–983.
-/

@[expose] public section

namespace WeilRepresentation.HermitianHasseSign

open scoped Matrix

universe u

/-! ### 1. Binomial Sign Arithmetic and Quadratic Norm-Coset Characters -/

/-- The triangular exponent `t(n) = n * (n - 1) / 2` governing normalized Hasse–Kudla
discriminant signs of rank-`n` Hermitian spaces. -/
def triangularNum (n : ℕ) : ℕ :=
  n * (n - 1) / 2

@[scoped simp]
lemma triangularNum_zero : triangularNum 0 = 0 :=
  rfl

@[scoped simp]
lemma triangularNum_one : triangularNum 1 = 0 :=
  rfl

@[scoped simp]
lemma triangularNum_two : triangularNum 2 = 1 :=
  rfl

private lemma even_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  rcases n with _ | k
  · exact dvd_zero 2
  · rw [Nat.add_sub_cancel, mul_comm]
    exact (Nat.even_mul_succ_self k).two_dvd

private lemma two_mul_triangularNum (n : ℕ) : 2 * triangularNum n = n * (n - 1) :=
  Nat.mul_div_cancel' (even_mul_pred n)

/-- Step recursion `t(n + 1) = t(n) + n` for the triangular sign exponent. -/
theorem triangularNum_succ (n : ℕ) : triangularNum (n + 1) = triangularNum n + n := by
  apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
  rw [mul_add, two_mul_triangularNum, two_mul_triangularNum]
  rcases n with _ | k
  · rfl
  · simp only [Nat.add_sub_cancel]
    ring

/-- Exact additive law `t(m + n) = t(m) + t(n) + m * n` for triangular sign exponents. -/
theorem triangularNum_add (m n : ℕ) :
    triangularNum (m + n) = triangularNum m + triangularNum n + m * n := by
  induction n with
  | zero =>
    simp [triangularNum_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, triangularNum_succ, ih, triangularNum_succ]
    ring

/-- Modulo-`2` binomial sign parity congruence `t(m + n) ≡ t(m) + t(n) + m * n (mod 2)`. -/
theorem triangularNum_add_mod_two (m n : ℕ) :
    triangularNum (m + n) % 2 = (triangularNum m + triangularNum n + m * n) % 2 := by
  rw [triangularNum_add]

/-- Multiplicative law for `ε ^ t(m + n)` in any commutative monoid. -/
theorem neg_one_pow_triangularNum_add {M : Type*} [CommMonoid M] {ε : M} (m n : ℕ) :
    ε ^ triangularNum (m + n) = ε ^ triangularNum m * ε ^ triangularNum n * ε ^ (m * n) := by
  rw [triangularNum_add, pow_add, pow_add]

/-- For every involutive sign `ε` (`ε ^ 2 = 1`), `ε ^ t(n + n) * ε ^ n = 1`. -/
theorem neg_one_pow_triangularNum_two_mul {M : Type*} [CommMonoid M] {ε : M}
    (hε : ε ^ 2 = 1) (n : ℕ) :
    ε ^ triangularNum (n + n) * ε ^ n = 1 := by
  have h_even : Even (n * n + n) := by
    simpa [Nat.mul_add, mul_one] using Nat.even_mul_succ_self n
  rcases h_even with ⟨k, hk⟩
  rw [triangularNum_add]
  calc
    ε ^ (triangularNum n + triangularNum n + n * n) * ε ^ n
      = ε ^ (2 * triangularNum n) * ε ^ (n * n + n) := by
        rw [← pow_add, ← pow_add]
        congr 1
        ring
    _ = (ε ^ 2) ^ triangularNum n * (ε ^ 2) ^ k := by
        rw [hk, ← two_mul k, pow_mul, pow_mul]
    _ = 1 := by
        rw [hε, one_pow, one_pow, mul_one]

/-- A quadratic norm-coset sign character on `Fˣ` associated to the quadratic `F`-algebra
`QuadraticAlgebra F d 0 = F[X] / (X^2 - d)`, trivial on all norms of units in
`(QuadraticAlgebra F d 0)ˣ`. -/
@[ext]
structure QuadraticNormSign (F : Type u) [Field F] (d : F) where
  /-- The underlying multiplicative sign character `Fˣ →* ℤˣ`. -/
  signHom : Fˣ →* ℤˣ
  /-- Triviality of `signHom` on norms of units of `QuadraticAlgebra F d 0`. -/
  map_norm_unit_eq_one :
    ∀ u : (QuadraticAlgebra F d 0)ˣ, signHom (Units.map QuadraticAlgebra.norm u) = 1

namespace QuadraticNormSign

/-- A quadratic norm-coset sign character is nontrivial when it takes the value `-1` on some unit
of `Fˣ`, equivalently having image `{1, -1} = ℤˣ`. -/
def IsNontrivial {F : Type u} [Field F] {d : F} (ω : QuadraticNormSign F d) : Prop :=
  ∃ u : Fˣ, ω.signHom u = -1

/-- Every value of a `ℤˣ`-valued norm-coset character squares to `1`. -/
lemma sq_signHom {F : Type u} [Field F] {d : F} (ω : QuadraticNormSign F d) (u : Fˣ) :
    ω.signHom u ^ 2 = 1 := by
  rcases Int.units_eq_one_or (ω.signHom u) with h | h
  · rw [h, one_pow]
  · rw [h]
    decide

/-- Every square of a unit in `Fˣ` is mapped to `1` by `ω.signHom`. -/
lemma signHom_sq_eq_one {F : Type u} [Field F] {d : F} (ω : QuadraticNormSign F d) (u : Fˣ) :
    ω.signHom (u ^ 2) = 1 := by
  rw [map_pow, ω.sq_signHom u]

end QuadraticNormSign

/-- Multiplicative real sign homomorphism `ℝˣ →* ℤˣ` sending positive units to `1` and negative
units to `-1`. -/
noncomputable def realUnitSignHom : ℝˣ →* ℤˣ where
  toFun u := if (0 : ℝ) < u.val then 1 else -1
  map_one' := by simp
  map_mul' u v := by
    have hu : (u.val : ℝ) ≠ 0 := u.ne_zero
    have hv : (v.val : ℝ) ≠ 0 := v.ne_zero
    rcases lt_trichotomy (0 : ℝ) u.val with hu_pos | hu_eq | hu_neg
    · rcases lt_trichotomy (0 : ℝ) v.val with hv_pos | hv_eq | hv_neg
      · have huv : (0 : ℝ) < u.val * v.val := mul_pos hu_pos hv_pos
        simp [Units.val_mul, hu_pos, hv_pos, huv]
      · exact False.elim (hv hv_eq.symm)
      · have huv : ¬ (0 : ℝ) < u.val * v.val :=
          not_lt.mpr (le_of_lt (mul_neg_of_pos_of_neg hu_pos hv_neg))
        have hv_not : ¬ (0 : ℝ) < v.val := not_lt.mpr (le_of_lt hv_neg)
        simp [Units.val_mul, hu_pos, hv_not, huv]
    · exact False.elim (hu hu_eq.symm)
    · rcases lt_trichotomy (0 : ℝ) v.val with hv_pos | hv_eq | hv_neg
      · have huv : ¬ (0 : ℝ) < u.val * v.val :=
          not_lt.mpr (le_of_lt (mul_neg_of_neg_of_pos hu_neg hv_pos))
        have hu_not : ¬ (0 : ℝ) < u.val := not_lt.mpr (le_of_lt hu_neg)
        simp [Units.val_mul, hu_not, hv_pos, huv]
      · exact False.elim (hv hv_eq.symm)
      · have huv : (0 : ℝ) < u.val * v.val := mul_pos_of_neg_of_neg hu_neg hv_neg
        have hu_not : ¬ (0 : ℝ) < u.val := not_lt.mpr (le_of_lt hu_neg)
        have hv_not : ¬ (0 : ℝ) < v.val := not_lt.mpr (le_of_lt hv_neg)
        simp [Units.val_mul, hu_not, hv_not, huv]

/-- Archimedean quadratic norm-coset sign character on `(ℝ, -1)` (`ℂ / ℝ`). -/
noncomputable def realGaussianNormSign : QuadraticNormSign ℝ (-1) where
  signHom := realUnitSignHom
  map_norm_unit_eq_one u := by
    have hne : (u.val : QuadraticAlgebra ℝ (-1) 0) ≠ 0 := u.ne_zero
    have hpos : (0 : ℝ) < QuadraticAlgebra.norm u.val := by
      have hsum : QuadraticAlgebra.norm u.val = u.val.re ^ 2 + u.val.im ^ 2 := by
        rw [QuadraticAlgebra.norm_def]
        ring
      rw [hsum]
      by_cases hre : u.val.re = 0
      · have him : u.val.im ≠ 0 := fun him0 ↦ hne (QuadraticAlgebra.ext hre him0)
        linarith [sq_pos_of_ne_zero him, sq_nonneg u.val.re]
      · linarith [sq_pos_of_ne_zero hre, sq_nonneg u.val.im]
    simp [realUnitSignHom, hpos]

/-- In the archimedean Gaussian extension `ℂ / ℝ`, `-1` has norm-coset sign `-1`. -/
theorem realGaussianNormSign_neg_one :
    realGaussianNormSign.signHom (-1 : ℝˣ) = -1 := by
  simp [realGaussianNormSign, realUnitSignHom]

/-- The archimedean Gaussian norm-coset sign character on `(ℝ, -1)` is nontrivial. -/
theorem isNontrivial_realGaussianNormSign : realGaussianNormSign.IsNontrivial :=
  ⟨-1, realGaussianNormSign_neg_one⟩

/-- Archimedean quadratic norm-coset sign character restricted to `(ℚ, -1)` (`ℚ(i) / ℚ`). -/
noncomputable def ratArchimedeanNormSign : QuadraticNormSign ℚ (-1) where
  signHom := realUnitSignHom.comp (Units.map (Rat.castHom ℝ).toMonoidHom)
  map_norm_unit_eq_one u := by
    have hne : (u.val : QuadraticAlgebra ℚ (-1) 0) ≠ 0 := u.ne_zero
    have hpos_q : (0 : ℚ) < QuadraticAlgebra.norm u.val := by
      have hsum : QuadraticAlgebra.norm u.val = u.val.re ^ 2 + u.val.im ^ 2 := by
        rw [QuadraticAlgebra.norm_def]
        ring
      rw [hsum]
      by_cases hre : u.val.re = 0
      · have him : u.val.im ≠ 0 := fun him0 ↦ hne (QuadraticAlgebra.ext hre him0)
        linarith [sq_pos_of_ne_zero him, sq_nonneg u.val.re]
      · linarith [sq_pos_of_ne_zero hre, sq_nonneg u.val.im]
    have hpos_r : (0 : ℝ) < ((QuadraticAlgebra.norm u.val : ℚ) : ℝ) := by
      exact_mod_cast hpos_q
    simp [realUnitSignHom, hpos_r]

private lemma zmod3_sq_add_sq_eq_zero :
    ∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by
  decide

private lemma not_three_dvd_sq_add_sq_of_not_both {a b : ℤ}
    (hab : ¬ ((3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b)) :
    ¬ (3 : ℤ) ∣ (a ^ 2 + b ^ 2) := by
  intro hdvd
  apply hab
  have hz : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) 3).mpr hdvd
  push_cast at hz
  have hxy := zmod3_sq_add_sq_eq_zero (a : ZMod 3) (b : ZMod 3) hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp hxy.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp hxy.2⟩

private lemma padicValInt_three_pow (m : ℕ) :
    padicValInt 3 ((3 : ℤ) ^ m) = m := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  induction m with
  | zero =>
    simp
  | succ k ih =>
    have hpow_ne : ((3 : ℤ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    have h3_ne : (3 : ℤ) ≠ 0 := by norm_num
    rw [pow_succ, @padicValInt.mul 3 hp3 _ _ hpow_ne h3_ne, ih]
    have hself : @padicValInt 3 (3 : ℤ) = 1 := @padicValInt_self 3 hp3
    rw [hself]

private lemma even_padicValInt_three_sq_add_sq {a b : ℤ} (hne : a ≠ 0 ∨ b ≠ 0) :
    Even (padicValInt 3 (a ^ 2 + b ^ 2)) := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  by_cases ha : a = 0
  · rcases hne with ha' | hb
    · exact False.elim (ha' ha)
    · subst ha
      rw [zero_pow (by norm_num), zero_add, sq,
        @padicValInt.mul 3 hp3 _ _ hb hb, ← two_mul]
      exact even_two_mul _
  · by_cases hb : b = 0
    · subst hb
      rw [zero_pow (by norm_num), add_zero, sq,
        @padicValInt.mul 3 hp3 _ _ ha ha, ← two_mul]
      exact even_two_mul _
    · let k := min (padicValInt 3 a) (padicValInt 3 b)
      have hk_a : (3 : ℤ) ^ k ∣ a :=
        dvd_trans (pow_dvd_pow 3 (Nat.min_le_left _ _)) (padicValInt_dvd a)
      have hk_b : (3 : ℤ) ^ k ∣ b :=
        dvd_trans (pow_dvd_pow 3 (Nat.min_le_right _ _)) (padicValInt_dvd b)
      rcases hk_a with ⟨a₀, ha₀⟩
      rcases hk_b with ⟨b₀, hb₀⟩
      have hnot_both : ¬ ((3 : ℤ) ∣ a₀ ∧ (3 : ℤ) ∣ b₀) := by
        rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        have hka1 : k + 1 ≤ padicValInt 3 a := by
          refine (@padicValInt_dvd_iff 3 hp3 (k + 1) a).mp ?_ |>.resolve_left ha
          refine ⟨x, ?_⟩
          rw [ha₀, hx, pow_succ]
          ring
        have hkb1 : k + 1 ≤ padicValInt 3 b := by
          refine (@padicValInt_dvd_iff 3 hp3 (k + 1) b).mp ?_ |>.resolve_left hb
          refine ⟨y, ?_⟩
          rw [hb₀, hy, pow_succ]
          ring
        have hle : k + 1 ≤ k := le_min hka1 hkb1
        omega
      have hndvd : ¬ (3 : ℤ) ∣ (a₀ ^ 2 + b₀ ^ 2) :=
        not_three_dvd_sq_add_sq_of_not_both hnot_both
      have hsum_ne : a₀ ^ 2 + b₀ ^ 2 ≠ 0 := by
        intro h0
        apply hndvd
        rw [h0]
        exact dvd_zero 3
      have hval0 : padicValInt 3 (a₀ ^ 2 + b₀ ^ 2) = 0 := by
        by_contra hpos
        have h1 : 1 ≤ padicValInt 3 (a₀ ^ 2 + b₀ ^ 2) := Nat.pos_of_ne_zero hpos
        have hd1 : (3 : ℤ) ^ 1 ∣ (a₀ ^ 2 + b₀ ^ 2) :=
          (@padicValInt_dvd_iff 3 hp3 1 (a₀ ^ 2 + b₀ ^ 2)).mpr (Or.inr h1)
        rw [pow_one] at hd1
        exact hndvd hd1
      have hfac : a ^ 2 + b ^ 2 = ((3 : ℤ) ^ (2 * k)) * (a₀ ^ 2 + b₀ ^ 2) := by
        rw [ha₀, hb₀]
        ring
      have hpow2_ne : ((3 : ℤ) ^ (2 * k)) ≠ 0 := pow_ne_zero (2 * k) (by norm_num)
      rw [hfac, @padicValInt.mul 3 hp3 _ _ hpow2_ne hsum_ne, hval0, add_zero,
        padicValInt_three_pow]
      exact even_two_mul k

/-- Multiplicative `3`-adic valuation parity homomorphism `ℚˣ →* ℤˣ`, `q ↦ (-1) ^ v₃(q)`. -/
noncomputable def ratThreeAdicParityHom : ℚˣ →* ℤˣ where
  toFun u := (-1 : ℤˣ) ^ padicValRat 3 u.val
  map_one' := by simp
  map_mul' u v := by
    have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    simp only [Units.val_mul]
    rw [@padicValRat.mul 3 hp3 _ _ u.ne_zero v.ne_zero, zpow_add]

/-- Non-archimedean unramified `3`-adic quadratic norm-coset sign character on `(ℚ, -1)`. -/
noncomputable def ratThreeAdicNormSign : QuadraticNormSign ℚ (-1) where
  signHom := ratThreeAdicParityHom
  map_norm_unit_eq_one u := by
    have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hne : (u.val : QuadraticAlgebra ℚ (-1) 0) ≠ 0 := u.ne_zero
    let x : ℚ := u.val.re
    let y : ℚ := u.val.im
    let c : ℕ := x.den * y.den
    have hc_pos : 0 < c := Nat.mul_pos x.pos y.pos
    have hc_q_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc_pos)
    let a : ℤ := x.num * (y.den : ℤ)
    let b : ℤ := y.num * (x.den : ℤ)
    have hx_c : x * (c : ℚ) = (a : ℚ) := by
      dsimp [c, a]
      push_cast
      calc
        x * ((x.den : ℚ) * (y.den : ℚ)) = (x * (x.den : ℚ)) * (y.den : ℚ) := by ring
        _ = (x.num : ℚ) * (y.den : ℚ) := by rw [Rat.mul_den_eq_num]
    have hy_c : y * (c : ℚ) = (b : ℚ) := by
      dsimp [c, b]
      push_cast
      calc
        y * ((x.den : ℚ) * (y.den : ℚ)) = (y * (y.den : ℚ)) * (x.den : ℚ) := by ring
        _ = (y.num : ℚ) * (x.den : ℚ) := by rw [Rat.mul_den_eq_num]
    have hnorm_eq :
        QuadraticAlgebra.norm u.val * ((c : ℚ) ^ 2) = ((a ^ 2 + b ^ 2 : ℤ) : ℚ) := by
      have hsum : QuadraticAlgebra.norm u.val = x ^ 2 + y ^ 2 := by
        dsimp [x, y]
        rw [QuadraticAlgebra.norm_def]
        ring
      rw [hsum]
      push_cast
      calc
        (x ^ 2 + y ^ 2) * (c : ℚ) ^ 2 = (x * (c : ℚ)) ^ 2 + (y * (c : ℚ)) ^ 2 := by ring
        _ = (a : ℚ) ^ 2 + (b : ℚ) ^ 2 := by rw [hx_c, hy_c]
    have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hne
      have hx0 : x = 0 := by
        apply mul_right_cancel₀ hc_q_ne
        rw [hx_c, hboth.1, Int.cast_zero, zero_mul]
      have hy0 : y = 0 := by
        apply mul_right_cancel₀ hc_q_ne
        rw [hy_c, hboth.2, Int.cast_zero, zero_mul]
      exact QuadraticAlgebra.ext hx0 hy0
    have hnorm_ne : QuadraticAlgebra.norm u.val ≠ 0 :=
      (Units.map QuadraticAlgebra.norm u).ne_zero
    have hcsq_ne : ((c : ℚ) ^ 2) ≠ 0 := pow_ne_zero 2 hc_q_ne
    have hval_add :
        padicValRat 3 (QuadraticAlgebra.norm u.val) + padicValRat 3 ((c : ℚ) ^ 2) =
          (padicValInt 3 (a ^ 2 + b ^ 2) : ℤ) := by
      rw [← @padicValRat.mul 3 hp3 _ _ hnorm_ne hcsq_ne, hnorm_eq, padicValRat.of_int]
    rcases even_padicValInt_three_sq_add_sq hab_ne with ⟨m, hm⟩
    have hc_sq_val : padicValRat 3 ((c : ℚ) ^ 2) = 2 * padicValRat 3 (c : ℚ) := by
      rw [sq, @padicValRat.mul 3 hp3 _ _ hc_q_ne hc_q_ne, two_mul]
    have heven_norm :
        padicValRat 3 (QuadraticAlgebra.norm u.val) =
          2 * ((m : ℤ) - padicValRat 3 (c : ℚ)) := by
      linarith [hval_add, hm, hc_sq_val]
    change (-1 : ℤˣ) ^ padicValRat 3 (QuadraticAlgebra.norm u.val) = 1
    rw [heven_norm, zpow_mul]
    have hneg_sq : (-1 : ℤˣ) ^ (2 : ℤ) = 1 := by decide
    rw [hneg_sq, one_zpow]

/-- In the unramified `3`-adic character on `ℚ(i) / ℚ`, `-1` is a local norm unit (`ω₃(-1) = 1`). -/
theorem ratThreeAdicNormSign_neg_one :
    ratThreeAdicNormSign.signHom (-1 : ℚˣ) = 1 := by
  change (-1 : ℤˣ) ^ padicValRat 3 (-1 : ℚ) = 1
  rw [padicValRat.neg, padicValRat.one, zpow_zero]

/-- The uniformizer `3 ∈ ℚˣ` has `3`-adic norm-coset sign `-1`, proving nontriviality. -/
theorem isNontrivial_ratThreeAdicNormSign : ratThreeAdicNormSign.IsNontrivial := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨Units.mk0 (3 : ℚ) (by norm_num), ?_⟩
  change (-1 : ℤˣ) ^ padicValRat 3 (3 : ℚ) = -1
  have h3 : padicValRat 3 (3 : ℚ) = (padicValInt 3 (3 : ℤ) : ℤ) := by
    simpa using (@padicValRat.of_int 3 (3 : ℤ))
  have h3self : padicValInt 3 (3 : ℤ) = 1 := @padicValInt_self 3 hp3
  rw [h3, h3self]
  decide

/-! ### 2. Nondegenerate Hermitian Gram Forms and Normalized Hasse–Kudla Signs -/

/-- A nondegenerate `n`-dimensional Hermitian Gram form over `QuadraticAlgebra F d 0`,
given by a matrix `gram` with `gramᴴ = gram` and nonzero base-field determinant component. -/
@[ext]
structure HermitianGram (F : Type u) [Field F] (d : F) (n : ℕ) where
  /-- The `n × n` Gram matrix over `QuadraticAlgebra F d 0`. -/
  gram : Matrix (Fin n) (Fin n) (QuadraticAlgebra F d 0)
  /-- Hermitian symmetry `gramᴴ = gram` under the quadratic involution. -/
  is_hermitian : gram.IsHermitian
  /-- Nondegeneracy recorded on the canonical base-field determinant component `(gram.det).re`. -/
  det_re_ne_zero : (gram.det).re ≠ 0

namespace HermitianGram

/-- The normalized signed discriminant `(-1) ^ t(n) * (gram.det).re` as a unit in `Fˣ`. -/
def signedDiscrUnit {F : Type u} [Field F] {d : F} {n : ℕ}
    (H : HermitianGram F d n) : Fˣ :=
  (-1 : Fˣ) ^ triangularNum n * Units.mk0 (H.gram.det).re H.det_re_ne_zero

/-- The normalized Hasse–Kudla discriminant sign `ω((-1)^(n(n-1)/2) * Re(det H)) ∈ {±1}`. -/
def hasseSign {F : Type u} [Field F] {d : F} {n : ℕ}
    (ω : QuadraticNormSign F d) (H : HermitianGram F d n) : ℤˣ :=
  ω.signHom H.signedDiscrUnit

/-- Definitional unfolding of `HermitianGram.hasseSign`. -/
lemma hasseSign_def {F : Type u} [Field F] {d : F} {n : ℕ}
    (ω : QuadraticNormSign F d) (H : HermitianGram F d n) :
    H.hasseSign ω = ω.signHom H.signedDiscrUnit :=
  rfl

/-- When `2 ≠ 0` in `F`, the determinant of any Hermitian Gram matrix lies in the base field `F`,
satisfying `algebraMap F _ (H.gram.det).re = H.gram.det`. -/
theorem algebraMap_detRe_eq_det {F : Type u} [Field F] {d : F} {n : ℕ}
    (h2 : (2 : F) ≠ 0) (H : HermitianGram F d n) :
    algebraMap F (QuadraticAlgebra F d 0) (H.gram.det).re = H.gram.det := by
  have hstar : star H.gram.det = H.gram.det := by
    rw [← Matrix.det_conjTranspose, H.is_hermitian.eq]
  have him_eq : -(H.gram.det).im = (H.gram.det).im := by
    simpa using congrArg QuadraticAlgebra.im hstar
  have htwo_im : (2 : F) * (H.gram.det).im = 0 := by
    calc
      (2 : F) * (H.gram.det).im = (H.gram.det).im + (H.gram.det).im := two_mul _
      _ = -(H.gram.det).im + (H.gram.det).im := by rw [him_eq]
      _ = 0 := neg_add_cancel _
  have him0 : (H.gram.det).im = 0 :=
    (mul_eq_zero.mp htwo_im).resolve_left h2
  ext
  · simp
  · simp [him0]

end HermitianGram

/-- Congruence transformation of `(A.det).re` under `gᴴ * A * g`: the base-field component scales
by the multiplicative quadratic norm `QuadraticAlgebra.norm g.det`. -/
theorem detRe_conjTranspose_mul_mul {F : Type u} [Field F] {d : F} {n : ℕ}
    (A g : Matrix (Fin n) (Fin n) (QuadraticAlgebra F d 0)) :
    ((gᴴ * A * g).det).re = QuadraticAlgebra.norm g.det * (A.det).re := by
  have hdet :
      (gᴴ * A * g).det =
        algebraMap F (QuadraticAlgebra F d 0) (QuadraticAlgebra.norm g.det) * A.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
      QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    ring
  rw [hdet]
  simp [QuadraticAlgebra.re_mul]

namespace HermitianGram

/-- Congruent Hermitian Gram form `gᴴ * H.gram * g` for any invertible `g ∈ GL_n(E_d)`. -/
def congruenceGram {F : Type u} [Field F] {d : F} {n : ℕ}
    (H : HermitianGram F d n)
    (g : (Matrix (Fin n) (Fin n) (QuadraticAlgebra F d 0))ˣ) :
    HermitianGram F d n where
  gram := g.valᴴ * H.gram * g.val
  is_hermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, H.is_hermitian.eq, Matrix.mul_assoc]
  det_re_ne_zero := by
    rw [detRe_conjTranspose_mul_mul]
    have hg_unit : IsUnit g.val.det := Matrix.isUnit_iff_isUnit_det g.val |>.mp g.isUnit
    have hnorm_unit : IsUnit (QuadraticAlgebra.norm g.val.det) :=
      (QuadraticAlgebra.isUnit_iff_norm_isUnit).mp hg_unit
    exact mul_ne_zero hnorm_unit.ne_zero H.det_re_ne_zero

/-- Isometry / congruence invariance of the normalized Hasse–Kudla discriminant sign:
`ε_ω(gᴴ H g) = ε_ω(H)` for every `g ∈ GL_n(E_d)`. -/
theorem hasseSign_congruenceGram {F : Type u} [Field F] {d : F} {n : ℕ}
    (ω : QuadraticNormSign F d) (H : HermitianGram F d n)
    (g : (Matrix (Fin n) (Fin n) (QuadraticAlgebra F d 0))ˣ) :
    (H.congruenceGram g).hasseSign ω = H.hasseSign ω := by
  let udet : (QuadraticAlgebra F d 0)ˣ := Units.map Matrix.detMonoidHom g
  have hudet_val : udet.val = g.val.det := rfl
  have hunit_eq :
      (H.congruenceGram g).signedDiscrUnit =
        Units.map QuadraticAlgebra.norm udet * H.signedDiscrUnit := by
    ext
    simp only [signedDiscrUnit, congruenceGram, Units.val_mul, Units.coe_map,
      Units.val_mk0, hudet_val]
    rw [detRe_conjTranspose_mul_mul]
    ring
  rw [hasseSign, hunit_eq, map_mul, ω.map_norm_unit_eq_one udet, one_mul]
  rfl

/-- Orthogonal direct sum `H₁ ⊕ H₂` of rank-`m` and rank-`n` Hermitian Gram forms (when `2 ≠ 0`
in `F`), indexed on `Fin (m + n)` via `finSumFinEquiv`. -/
def orthogonalSumGram {F : Type u} [Field F] {d : F} {m n : ℕ}
    (h2 : (2 : F) ≠ 0) (H₁ : HermitianGram F d m) (H₂ : HermitianGram F d n) :
    HermitianGram F d (m + n) where
  gram := (Matrix.fromBlocks H₁.gram 0 0 H₂.gram).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm
  is_hermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose,
      H₁.is_hermitian.eq, H₂.is_hermitian.eq]
  det_re_ne_zero := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂,
      ← H₁.algebraMap_detRe_eq_det h2, ← H₂.algebraMap_detRe_eq_det h2, ← map_mul,
      QuadraticAlgebra.algebraMap_re]
    exact mul_ne_zero H₁.det_re_ne_zero H₂.det_re_ne_zero

/-- Orthogonal direct sum sign multiplicativity law:
`ε_ω(H₁ ⊕ H₂) = ω(-1)^(m * n) * ε_ω(H₁) * ε_ω(H₂)`. -/
theorem hasseSign_orthogonalSumGram {F : Type u} [Field F] {d : F} {m n : ℕ}
    (h2 : (2 : F) ≠ 0) (ω : QuadraticNormSign F d)
    (H₁ : HermitianGram F d m) (H₂ : HermitianGram F d n) :
    (H₁.orthogonalSumGram h2 H₂).hasseSign ω =
      ω.signHom (-1 : Fˣ) ^ (m * n) * H₁.hasseSign ω * H₂.hasseSign ω := by
  have hunit_eq :
      (H₁.orthogonalSumGram h2 H₂).signedDiscrUnit =
        (-1 : Fˣ) ^ (m * n) * H₁.signedDiscrUnit * H₂.signedDiscrUnit := by
    ext
    simp only [signedDiscrUnit, orthogonalSumGram, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, Units.val_mk0]
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂,
      ← H₁.algebraMap_detRe_eq_det h2, ← H₂.algebraMap_detRe_eq_det h2, ← map_mul,
      neg_one_pow_triangularNum_add]
    simp only [QuadraticAlgebra.algebraMap_re]
    ring
  rw [hasseSign, hunit_eq, map_mul, map_mul, map_pow]
  rfl

end HermitianGram

/-- Standard `n`-dimensional identity Hermitian Gram form `diag(1, ..., 1)`. -/
def unitDiagonalGram (F : Type u) [Field F] (d : F) (n : ℕ) : HermitianGram F d n where
  gram := 1
  is_hermitian := Matrix.isHermitian_one
  det_re_ne_zero := by
    rw [Matrix.det_one, QuadraticAlgebra.re_one]
    exact one_ne_zero

/-- Hasse–Kudla sign of the `n`-dimensional identity Hermitian Gram form `I_n`. -/
@[scoped simp]
theorem hasseSign_unitDiagonalGram {F : Type u} [Field F] {d : F}
    (ω : QuadraticNormSign F d) (n : ℕ) :
    (unitDiagonalGram F d n).hasseSign ω = ω.signHom (-1 : Fˣ) ^ triangularNum n := by
  have hunit : (unitDiagonalGram F d n).signedDiscrUnit = (-1 : Fˣ) ^ triangularNum n := by
    ext
    simp [HermitianGram.signedDiscrUnit, unitDiagonalGram, Matrix.det_one,
      QuadraticAlgebra.re_one]
  rw [HermitianGram.hasseSign, hunit, map_pow]

/-- Rank-`(n + 1)` diagonal Hermitian Gram form `diag(1, ..., 1, a)` twisted in the final
coordinate by `a ∈ Fˣ`. -/
def scaledLastGram (F : Type u) [Field F] (d : F) (n : ℕ) (a : Fˣ) :
    HermitianGram F d (n + 1) where
  gram := Matrix.diagonal fun i : Fin (n + 1) ↦
    if i = Fin.last n then algebraMap F (QuadraticAlgebra F d 0) a.val else 1
  is_hermitian := by
    rw [Matrix.IsHermitian]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
      split_ifs with hlast
      · ext
        · simp
        · simp
      · simp
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne' _ hij,
        Matrix.diagonal_apply_ne _ hij]
  det_re_ne_zero := by
    rw [Matrix.det_diagonal]
    have hprod :
        (∏ i : Fin (n + 1),
          (if i = Fin.last n then algebraMap F (QuadraticAlgebra F d 0) a.val else 1)) =
        algebraMap F (QuadraticAlgebra F d 0) a.val := by
      rw [Finset.prod_eq_single (Fin.last n)]
      · simp
      · intro b _ hb
        simp [hb]
      · intro hnotmem
        exact False.elim (hnotmem (Finset.mem_univ _))
    rw [hprod, QuadraticAlgebra.algebraMap_re]
    exact a.ne_zero

/-- The split rank-`2` hyperbolic plane `J₂ = [[0, 1], [1, 0]]`. -/
def hyperbolicPlaneGram (F : Type u) [Field F] (d : F) : HermitianGram F d 2 where
  gram := Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
  is_hermitian := by
    rw [Matrix.IsHermitian]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  det_re_ne_zero := by
    rw [Matrix.det_fin_two]
    simp [QuadraticAlgebra.re_one]

/-- The split rank-`2` hyperbolic plane `J₂` has normalized Hasse–Kudla sign `+1`. -/
theorem hasseSign_hyperbolicPlaneGram {F : Type u} [Field F] {d : F}
    (ω : QuadraticNormSign F d) :
    (hyperbolicPlaneGram F d).hasseSign ω = 1 := by
  have hunit : (hyperbolicPlaneGram F d).signedDiscrUnit = 1 := by
    ext
    simp [HermitianGram.signedDiscrUnit, hyperbolicPlaneGram, Matrix.det_fin_two,
      triangularNum_two, QuadraticAlgebra.re_one]
  rw [HermitianGram.hasseSign, hunit, map_one]

/-- Witt stabilization by a hyperbolic plane preserves the normalized Hasse–Kudla discriminant
sign in every characteristic `≠ 2`, regardless of `ω(-1)`. -/
theorem hasseSign_orthogonalSum_hyperbolicPlane {F : Type u} [Field F] {d : F} {m : ℕ}
    (h2 : (2 : F) ≠ 0) (ω : QuadraticNormSign F d) (H : HermitianGram F d m) :
    (H.orthogonalSumGram h2 (hyperbolicPlaneGram F d)).hasseSign ω = H.hasseSign ω := by
  rw [H.hasseSign_orthogonalSumGram h2 ω (hyperbolicPlaneGram F d),
    hasseSign_hyperbolicPlaneGram ω, mul_one, mul_comm m 2, pow_mul,
    ω.sq_signHom (-1 : Fˣ), one_pow, one_mul]

/-- Explicit Hasse–Kudla sign of the twisted diagonal Gram form `scaledLastGram F d n a`. -/
theorem hasseSign_scaledLastGram {F : Type u} [Field F] {d : F}
    (ω : QuadraticNormSign F d) (n : ℕ) (a : Fˣ) :
    (scaledLastGram F d n a).hasseSign ω =
      ω.signHom ((-1 : Fˣ) ^ triangularNum (n + 1) * a) := by
  have hunit :
      (scaledLastGram F d n a).signedDiscrUnit = (-1 : Fˣ) ^ triangularNum (n + 1) * a := by
    ext
    simp only [HermitianGram.signedDiscrUnit, scaledLastGram, Units.val_mul,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Units.val_mk0, Matrix.det_diagonal]
    have hprod :
        (∏ i : Fin (n + 1),
          (if i = Fin.last n then algebraMap F (QuadraticAlgebra F d 0) a.val else 1)) =
        algebraMap F (QuadraticAlgebra F d 0) a.val := by
      rw [Finset.prod_eq_single (Fin.last n)]
      · simp
      · intro b _ hb
        simp [hb]
      · intro hnotmem
        exact False.elim (hnotmem (Finset.mem_univ _))
    rw [hprod, QuadraticAlgebra.algebraMap_re]
  rw [HermitianGram.hasseSign, hunit]

/-- Closed rank-`2` split-signature `(1, 1)` diagonal Hermitian Gram form `diag(1, -1)` over
`ℂ = QuadraticAlgebra ℝ (-1) 0`. -/
noncomputable def realSplitRankTwoGram : HermitianGram ℝ (-1) 2 :=
  scaledLastGram ℝ (-1) 1 (-1 : ℝˣ)

/-- Closed rank-`3` positive-definite diagonal Hermitian Gram form `diag(1, 1, 3)` over
`ℚ(i) = QuadraticAlgebra ℚ (-1) 0`. -/
def ratDefiniteRankThreeGram : HermitianGram ℚ (-1) 3 :=
  scaledLastGram ℚ (-1) 2 (Units.mk0 (3 : ℚ) (by norm_num))

/-- Distinct normalized Hasse–Kudla discriminant signs on the higher-rank ground Hermitian Gram
forms `realSplitRankTwoGram` (`+1`) and `ratDefiniteRankThreeGram` (`-1` both `3`-adically and
archimedeanly). -/
theorem hasseSign_ground_hermitianGrams :
    realSplitRankTwoGram.hasseSign realGaussianNormSign = 1 ∧
      ratDefiniteRankThreeGram.hasseSign ratThreeAdicNormSign = -1 ∧
      ratDefiniteRankThreeGram.hasseSign ratArchimedeanNormSign = -1 := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h_real : realSplitRankTwoGram.hasseSign realGaussianNormSign = 1 := by
    rw [realSplitRankTwoGram, hasseSign_scaledLastGram, triangularNum_two, pow_one]
    have h1 : (-1 : ℝˣ) * (-1 : ℝˣ) = 1 := by
      ext
      norm_num
    rw [h1, map_one]
  have h_t3 : triangularNum 3 = 3 := rfl
  have h_pow3 : (-1 : ℚˣ) ^ 3 = -1 := by
    ext
    norm_num
  have h_padic : ratDefiniteRankThreeGram.hasseSign ratThreeAdicNormSign = -1 := by
    rw [ratDefiniteRankThreeGram, hasseSign_scaledLastGram, h_t3, h_pow3, map_mul,
      ratThreeAdicNormSign_neg_one, one_mul]
    change (-1 : ℤˣ) ^ padicValRat 3 (3 : ℚ) = -1
    have h3 : padicValRat 3 (3 : ℚ) = (padicValInt 3 (3 : ℤ) : ℤ) := by
      simpa using (@padicValRat.of_int 3 (3 : ℤ))
    have h3self : padicValInt 3 (3 : ℤ) = 1 := @padicValInt_self 3 hp3
    rw [h3, h3self]
    decide
  have h_arch : ratDefiniteRankThreeGram.hasseSign ratArchimedeanNormSign = -1 := by
    rw [ratDefiniteRankThreeGram, hasseSign_scaledLastGram, h_t3, h_pow3]
    change realUnitSignHom (Units.map (Rat.castHom ℝ).toMonoidHom
      ((-1 : ℚˣ) * Units.mk0 (3 : ℚ) (by norm_num))) = -1
    simp [realUnitSignHom]
  exact ⟨h_real, h_padic, h_arch⟩

/-- When `ω` is nontrivial, every target sign `s ∈ {1, -1}` is realized in every positive rank
`n + 1` by an explicit diagonal Hermitian Gram form. -/
theorem exists_gram_of_hasseSign {F : Type u} [Field F] {d : F}
    {ω : QuadraticNormSign F d} (hω : ω.IsNontrivial) (n : ℕ) (s : ℤˣ) :
    ∃ H : HermitianGram F d (n + 1), H.hasseSign ω = s := by
  rcases hω with ⟨u, hu⟩
  let c₀ : Fˣ := (-1 : Fˣ) ^ triangularNum (n + 1)
  have hc₀_sq : c₀ * c₀ = 1 := by
    dsimp [c₀]
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  rcases Int.units_eq_one_or s with rfl | rfl
  · refine ⟨scaledLastGram F d n c₀, ?_⟩
    rw [hasseSign_scaledLastGram, show (-1 : Fˣ) ^ triangularNum (n + 1) * c₀ = 1 from hc₀_sq,
      map_one]
  · refine ⟨scaledLastGram F d n (c₀ * u), ?_⟩
    rw [hasseSign_scaledLastGram, show (-1 : Fˣ) ^ triangularNum (n + 1) * (c₀ * u) = u by
      calc
        c₀ * (c₀ * u) = (c₀ * c₀) * u := by rw [mul_assoc]
        _ = u := by rw [hc₀_sq, one_mul], hu]

/-- When `ω` is nontrivial, every positive rank `n + 1` admits a complementary pair `(H⁺, H⁻)`
of nondegenerate Hermitian Gram forms with `ε_ω(H⁺) = 1` and `ε_ω(H⁻) = -1`. -/
theorem exists_complementary_gram_pair {F : Type u} [Field F] {d : F}
    {ω : QuadraticNormSign F d} (hω : ω.IsNontrivial) (n : ℕ) :
    ∃ Hpos Hneg : HermitianGram F d (n + 1),
      Hpos.hasseSign ω = 1 ∧ Hneg.hasseSign ω = -1 := by
  rcases exists_gram_of_hasseSign hω n 1 with ⟨Hpos, hpos⟩
  rcases exists_gram_of_hasseSign hω n (-1) with ⟨Hneg, hneg⟩
  exact ⟨Hpos, Hneg, hpos, hneg⟩

/-- Over any field `F` with `2 ≠ 0`, the unit norm map of the split quadratic algebra
`QuadraticAlgebra F 1 0 = F[X] / (X^2 - 1)` is surjective onto `Fˣ`. -/
theorem split_quadratic_unit_norm_surjective {F : Type u} [Field F] (h2 : (2 : F) ≠ 0)
    (u : Fˣ) :
    ∃ z : (QuadraticAlgebra F 1 0)ˣ, Units.map QuadraticAlgebra.norm z = u := by
  let z₀ : QuadraticAlgebra F 1 0 := ⟨(u.val + 1) / 2, (u.val - 1) / 2⟩
  have hnorm : QuadraticAlgebra.norm z₀ = u.val := by
    dsimp [z₀]
    rw [QuadraticAlgebra.norm_def]
    field_simp [h2]
    ring
  have hz_unit : IsUnit z₀ :=
    QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (hnorm ▸ u.isUnit)
  rcases hz_unit with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  ext
  simpa [hz] using hnorm

/-- Over any field `F` with `2 ≠ 0`, every quadratic norm-coset sign character on the split
algebra `QuadraticAlgebra F 1 0` is identically `1`. -/
theorem split_normSign_eq_one {F : Type u} [Field F] (h2 : (2 : F) ≠ 0)
    (ω : QuadraticNormSign F 1) (u : Fˣ) :
    ω.signHom u = 1 := by
  rcases split_quadratic_unit_norm_surjective h2 u with ⟨z, rfl⟩
  exact ω.map_norm_unit_eq_one z

/-- Sharpness under split quadratic extensions: when `d = 1` and `2 ≠ 0` in `F`, every
`n`-dimensional Hermitian Gram form has Hasse–Kudla sign `+1`, so no opposite-sign pair exists. -/
theorem split_hasseSign_collapse {F : Type u} [Field F] (h2 : (2 : F) ≠ 0)
    (ω : QuadraticNormSign F 1) (n : ℕ) :
    (∀ H : HermitianGram F 1 n, H.hasseSign ω = 1) ∧
      ¬ ∃ Hpos Hneg : HermitianGram F 1 n, Hpos.hasseSign ω = -Hneg.hasseSign ω := by
  refine ⟨fun H ↦ split_normSign_eq_one h2 ω H.signedDiscrUnit, ?_⟩
  rintro ⟨Hpos, Hneg, h_opp⟩
  dsimp [HermitianGram.hasseSign] at h_opp
  rw [split_normSign_eq_one h2 ω Hpos.signedDiscrUnit,
    split_normSign_eq_one h2 ω Hneg.signedDiscrUnit] at h_opp
  exact absurd h_opp (by decide)

/-! ### 3. Rallis Doubling Hermitian Space and Diagonal Lagrangian Splitting -/

namespace HermitianGram

/-- The negated `n`-dimensional Hermitian Gram form `-H`. -/
def negGram {F : Type u} [Field F] {d : F} {n : ℕ}
    (H : HermitianGram F d n) : HermitianGram F d n where
  gram := -H.gram
  is_hermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, H.is_hermitian.eq]
  det_re_ne_zero := by
    rw [Matrix.det_neg, Fintype.card_fin]
    have hpow :
        ((-1 : QuadraticAlgebra F d 0) ^ n) =
          algebraMap F (QuadraticAlgebra F d 0) ((-1 : F) ^ n) := by
      rw [map_pow, map_neg, map_one]
    rw [hpow]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im, mul_zero, zero_mul, add_zero]
    exact mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) H.det_re_ne_zero

/-- Hasse–Kudla sign of the negated Hermitian form: `ε_ω(-H) = ω(-1)^n * ε_ω(H)`. -/
lemma hasseSign_negGram {F : Type u} [Field F] {d : F} {n : ℕ}
    (ω : QuadraticNormSign F d) (H : HermitianGram F d n) :
    H.negGram.hasseSign ω = ω.signHom (-1 : Fˣ) ^ n * H.hasseSign ω := by
  have hunit : H.negGram.signedDiscrUnit = (-1 : Fˣ) ^ n * H.signedDiscrUnit := by
    ext
    simp only [signedDiscrUnit, negGram, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, Units.val_mk0, Matrix.det_neg, Fintype.card_fin]
    have hpow :
        ((-1 : QuadraticAlgebra F d 0) ^ n) =
          algebraMap F (QuadraticAlgebra F d 0) ((-1 : F) ^ n) := by
      rw [map_pow, map_neg, map_one]
    rw [hpow]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im, mul_zero, zero_mul, add_zero]
    ring
  rw [hasseSign, hunit, map_mul, map_pow]
  rfl

/-- The rank-`(n + n)` Rallis doubling Hermitian Gram form `H ⊕ (-H)`. -/
def rallisDoublingGram {F : Type u} [Field F] {d : F} {n : ℕ}
    (h2 : (2 : F) ≠ 0) (H : HermitianGram F d n) : HermitianGram F d (n + n) :=
  H.orthogonalSumGram h2 H.negGram

/-- The sesquilinear Hermitian pairing `⟨u, v⟩_H = ∑ i, ∑ j, star (u i) * H_{i j} * v j`
on `E_d^n`. -/
def hermitianPairing {F : Type u} [Field F] {d : F} {n : ℕ}
    (H : HermitianGram F d n) (u v : Fin n → QuadraticAlgebra F d 0) :
    QuadraticAlgebra F d 0 :=
  ∑ i : Fin n, ∑ j : Fin n, star (u i) * H.gram i j * v j

/-- Conjugate symmetry `⟨v, u⟩_H = star ⟨u, v⟩_H` of the Hermitian sesquilinear pairing. -/
theorem hermitianPairing_conj_symm {F : Type u} [Field F] {d : F} {n : ℕ}
    (H : HermitianGram F d n) (u v : Fin n → QuadraticAlgebra F d 0) :
    H.hermitianPairing v u = star (H.hermitianPairing u v) := by
  unfold hermitianPairing
  conv_lhs => rw [← H.is_hermitian.eq]
  simp only [Matrix.conjTranspose_apply, star_sum, star_mul, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end HermitianGram

/-- The diagonal Lagrangian linear embedding `ι_Δ : E_d^n →ₗ[E_d] E_d^(n + n)` sending `v` to
`(v, v)` along `finSumFinEquiv`. -/
def diagLagrangianMap (F : Type u) [Field F] (d : F) (n : ℕ) :
    (Fin n → QuadraticAlgebra F d 0) →ₗ[QuadraticAlgebra F d 0]
      (Fin (n + n) → QuadraticAlgebra F d 0) where
  toFun v i := Sum.elim v v (finSumFinEquiv.symm i)
  map_add' u v := by
    funext i
    simp only [Pi.add_apply]
    cases finSumFinEquiv.symm i
    · rfl
    · rfl
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    cases finSumFinEquiv.symm i
    · rfl
    · rfl

/-- The diagonal Lagrangian submodule `Δ_n = range(ι_Δ) ⊆ E_d^(n + n)`. -/
def diagLagrangianSubmodule (F : Type u) [Field F] (d : F) (n : ℕ) :
    Submodule (QuadraticAlgebra F d 0) (Fin (n + n) → QuadraticAlgebra F d 0) :=
  LinearMap.range (diagLagrangianMap F d n)

/-- The diagonal Lagrangian submodule `Δ_n ⊆ E_d^(n + n)` has `E_d`-rank `n` (half the ambient
doubling rank `2n`). -/
theorem finrank_diagLagrangianSubmodule (F : Type u) [Field F] (d : F) (n : ℕ) :
    Module.finrank (QuadraticAlgebra F d 0) (diagLagrangianSubmodule F d n) = n := by
  have hinj : Function.Injective (diagLagrangianMap F d n) := by
    intro u v huv
    funext j
    have hj := congrFun huv (finSumFinEquiv (Sum.inl j))
    simpa [diagLagrangianMap] using hj
  rw [diagLagrangianSubmodule, ← LinearEquiv.finrank_eq (LinearEquiv.ofInjective _ hinj),
    Module.finrank_fin_fun]

/-- Identical isotropy of the Rallis doubling Hermitian pairing `H ⊕ (-H)` on the diagonal
Lagrangian `Δ_n`. -/
theorem rallisDoubling_isotropic_on_diagLagrangian {F : Type u} [Field F] {d : F} {n : ℕ}
    (h2 : (2 : F) ≠ 0) (H : HermitianGram F d n)
    (u v : Fin n → QuadraticAlgebra F d 0) :
    (H.rallisDoublingGram h2).hermitianPairing
      (diagLagrangianMap F d n u) (diagLagrangianMap F d n v) = 0 := by
  dsimp [HermitianGram.hermitianPairing, HermitianGram.rallisDoublingGram,
    HermitianGram.orthogonalSumGram, HermitianGram.negGram, diagLagrangianMap]
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp only [Fintype.sum_sum_type, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  have hrow_inl :
      ∀ i : Fin n,
        (∑ k : Fin (n + n),
          star (u i) *
            (Matrix.fromBlocks H.gram 0 0 (-H.gram)) (Sum.inl i) (finSumFinEquiv.symm k) *
            Sum.elim v v (finSumFinEquiv.symm k)) =
        ∑ j : Fin n, star (u i) * H.gram i j * v j := by
    intro i
    rw [← Equiv.sum_comp finSumFinEquiv]
    simp [Fintype.sum_sum_type]
  have hrow_inr :
      ∀ i : Fin n,
        (∑ k : Fin (n + n),
          star (u i) *
            (Matrix.fromBlocks H.gram 0 0 (-H.gram)) (Sum.inr i) (finSumFinEquiv.symm k) *
            Sum.elim v v (finSumFinEquiv.symm k)) =
        ∑ j : Fin n, -(star (u i) * H.gram i j * v j) := by
    intro i
    rw [← Equiv.sum_comp finSumFinEquiv]
    simp [Fintype.sum_sum_type]
  simp_rw [hrow_inl, hrow_inr, Finset.sum_neg_distrib, add_neg_cancel]

/-- Every Rallis doubling Hermitian space `H ⊕ (-H)` has normalized Hasse–Kudla sign `+1`. -/
theorem hasseSign_rallisDoublingGram {F : Type u} [Field F] {d : F} {n : ℕ}
    (h2 : (2 : F) ≠ 0) (ω : QuadraticNormSign F d) (H : HermitianGram F d n) :
    (H.rallisDoublingGram h2).hasseSign ω = 1 := by
  rw [HermitianGram.rallisDoublingGram, H.hasseSign_orthogonalSumGram h2 ω H.negGram,
    H.hasseSign_negGram ω]
  have h_even : Even (n * n + n) := by
    simpa [Nat.mul_add, mul_one] using Nat.even_mul_succ_self n
  rcases h_even with ⟨k, hk⟩
  have hH_sq : H.hasseSign ω * H.hasseSign ω = 1 := by
    rw [← sq]
    exact ω.sq_signHom H.signedDiscrUnit
  calc
    ω.signHom (-1 : Fˣ) ^ (n * n) * H.hasseSign ω * (ω.signHom (-1 : Fˣ) ^ n * H.hasseSign ω)
      = (ω.signHom (-1 : Fˣ) ^ (n * n) * ω.signHom (-1 : Fˣ) ^ n) *
          (H.hasseSign ω * H.hasseSign ω) :=
        mul_mul_mul_comm _ _ _ _
    _ = ω.signHom (-1 : Fˣ) ^ (n * n + n) * 1 := by
        rw [← pow_add, hH_sq]
    _ = (ω.signHom (-1 : Fˣ) ^ 2) ^ k := by
        rw [mul_one, hk, ← two_mul k, pow_mul]
    _ = 1 := by
        rw [ω.sq_signHom (-1 : Fˣ), one_pow]

/-- Standard split rank-`(n + n)` hyperbolic matrix `[[0, I_n], [I_n, 0]]` indexed on
`Fin (n + n)`. -/
def splitHyperbolicMatrix (F : Type u) [Field F] (d : F) (n : ℕ) :
    Matrix (Fin (n + n)) (Fin (n + n)) (QuadraticAlgebra F d 0) :=
  (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) (QuadraticAlgebra F d 0)) 1 1 0).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

/-- Explicit `GL_{2n}(E_d)` congruence between any Rallis doubling space `H ⊕ (-H)` and the
standard split hyperbolic matrix `[[0, I_n], [I_n, 0]]` when `2 ≠ 0` in `F`. -/
theorem rallisDoubling_congruent_splitHyperbolic {F : Type u} [Field F] {d : F}
    {n : ℕ} (h2 : (2 : F) ≠ 0) (H : HermitianGram F d n) :
    ∃ Q : (Matrix (Fin (n + n)) (Fin (n + n)) (QuadraticAlgebra F d 0))ˣ,
      ((H.rallisDoublingGram h2).congruenceGram Q).gram = splitHyperbolicMatrix F d n := by
  have hdet_unit : IsUnit H.gram.det := by
    rw [← H.algebraMap_detRe_eq_det h2]
    exact (Units.mk0 (H.gram.det).re H.det_re_ne_zero).isUnit.map
      (algebraMap F (QuadraticAlgebra F d 0))
  have hmul_inv : H.gram * H.gram⁻¹ = 1 := Matrix.mul_nonsing_inv H.gram hdet_unit
  have hinv_mul : H.gram⁻¹ * H.gram = 1 := Matrix.nonsing_inv_mul H.gram hdet_unit
  have hinv_herm : (H.gram⁻¹)ᴴ = H.gram⁻¹ := by
    calc
      (H.gram⁻¹)ᴴ = (H.gram⁻¹)ᴴ * (H.gram * H.gram⁻¹) := by rw [hmul_inv, Matrix.mul_one]
      _ = ((H.gram⁻¹)ᴴ * H.gram) * H.gram⁻¹ := by rw [Matrix.mul_assoc]
      _ = (H.gramᴴ * H.gram⁻¹)ᴴ * H.gram⁻¹ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = 1ᴴ * H.gram⁻¹ := by rw [H.is_hermitian.eq, hmul_inv]
      _ = H.gram⁻¹ := by rw [Matrix.conjTranspose_one, Matrix.one_mul]
  let halfE : QuadraticAlgebra F d 0 := algebraMap F (QuadraticAlgebra F d 0) (2 : F)⁻¹
  have hhalf_star : star halfE = halfE := by
    dsimp [halfE]
    ext
    · simp
    · simp
  have htwo_inv : (2 : F)⁻¹ + (2 : F)⁻¹ = 1 := by
    field_simp [h2]
    ring
  have hhalf_add : halfE + halfE = 1 := by
    dsimp [halfE]
    rw [← map_add, htwo_inv, map_one]
  let oneMat : Matrix (Fin n) (Fin n) (QuadraticAlgebra F d 0) := 1
  let qBlk : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (QuadraticAlgebra F d 0) :=
    Matrix.fromBlocks (halfE • H.gram⁻¹) oneMat (halfE • H.gram⁻¹) (-oneMat)
  let qInvBlk : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (QuadraticAlgebra F d 0) :=
    Matrix.fromBlocks H.gram H.gram (halfE • oneMat) (-(halfE • oneMat))
  have h_q_mul_inv : qBlk * qInvBlk = 1 := by
    dsimp [qBlk, qInvBlk, oneMat]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.smul_mul, hinv_mul, Matrix.one_mul, Matrix.mul_neg, neg_mul, neg_neg,
      ← add_smul, hhalf_add, one_smul, add_neg_cancel, Matrix.fromBlocks_one]
  have h_inv_mul_q : qInvBlk * qBlk = 1 := by
    dsimp [qBlk, qInvBlk, oneMat]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_smul, Matrix.smul_mul, hmul_inv, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_neg, neg_mul, neg_neg, ← add_smul, hhalf_add, one_smul, add_neg_cancel,
      Matrix.fromBlocks_one]
  let qMat : Matrix (Fin (n + n)) (Fin (n + n)) (QuadraticAlgebra F d 0) :=
    qBlk.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  let qInvMat : Matrix (Fin (n + n)) (Fin (n + n)) (QuadraticAlgebra F d 0) :=
    qInvBlk.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  have hq_right : qMat * qInvMat = 1 := by
    dsimp [qMat, qInvMat]
    rw [Matrix.submatrix_mul_equiv, h_q_mul_inv, Matrix.submatrix_one_equiv]
  have hq_left : qInvMat * qMat = 1 := by
    dsimp [qMat, qInvMat]
    rw [Matrix.submatrix_mul_equiv, h_inv_mul_q, Matrix.submatrix_one_equiv]
  let Q : (Matrix (Fin (n + n)) (Fin (n + n)) (QuadraticAlgebra F d 0))ˣ :=
    ⟨qMat, qInvMat, hq_right, hq_left⟩
  refine ⟨Q, ?_⟩
  change qMatᴴ * (H.rallisDoublingGram h2).gram * qMat = splitHyperbolicMatrix F d n
  dsimp [qMat, qBlk, oneMat, HermitianGram.rallisDoublingGram, HermitianGram.orthogonalSumGram,
    HermitianGram.negGram, splitHyperbolicMatrix]
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  congr 1
  rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_smul, hhalf_star, hinv_herm,
    Matrix.conjTranspose_one, Matrix.conjTranspose_neg, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp [hinv_mul, hmul_inv, ← add_smul, hhalf_add]

end WeilRepresentation.HermitianHasseSign
