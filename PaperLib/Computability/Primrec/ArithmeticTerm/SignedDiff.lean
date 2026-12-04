module

public import PaperLib.Computability.Primrec.ArithmeticTerm.Basic

/-!
# Signed-Difference Simulation of Integer Arithmetic Terms

This module establishes the converse bridge from integer-parameter arithmetic terms
(`PaperLib.Int.ArithTerm`) back to divisor-positive, underflow-free natural-number Mazzanti
arithmetic terms (`PaperLib.Nat.ArithTerm`) on natural-number assignments.

Every `U : PaperLib.Int.ArithTerm k` decomposes syntactically via
`PaperLib.Int.ArithTerm.toNatDiff` into a pair `(U⁺, U⁻)` of `PaperLib.Nat.ArithTerm k` terms
representing the signed difference `U⁺ - U⁻`. Addition, subtraction, and multiplication follow the
standard semiring-of-differences rules, base-`2` exponentiation `2 ^ E` translates to
`(2 ^ (E⁺ - E⁻), 0)`, and Euclidean division `A / B` shifts the dividend by `A⁻ * (B⁺ - B⁻)` via
`(((A⁺ + A⁻ * (B⁺ - B⁻)) - A⁻) / (B⁺ - B⁻), A⁻)` so that all intermediate natural-number
subtractions and divisions remain nonnegative and underflow-free whenever `0 < B`. Taking the
truncated difference `PaperLib.Int.ArithTerm.toNatArithTerm U := U⁺.sub U⁻` then yields a single
divisor-positive, underflow-free `PaperLib.Nat.ArithTerm k` whenever `U` evaluates nonnegatively.

## Main declarations

- `PaperLib.Int.ArithTerm.toNatDiff`: recursive syntactic decomposition of
  `PaperLib.Int.ArithTerm k` into a pair of `PaperLib.Nat.ArithTerm k` terms representing its
  positive and negative parts.
- `PaperLib.Int.ArithTerm.wellDefinedAt_toNatDiff_fst`,
  `PaperLib.Int.ArithTerm.wellDefinedAt_toNatDiff_snd`,
  `PaperLib.Int.ArithTerm.noUnderflowAt_toNatDiff_fst`,
  `PaperLib.Int.ArithTerm.noUnderflowAt_toNatDiff_snd`,
  `PaperLib.Int.ArithTerm.eval_toNatDiff_sub`: divisor-positivity, underflow-freeness, and
  signed-difference evaluation of `toNatDiff` on cast natural-number inputs where `U` is
  well-defined.
- `PaperLib.Int.ArithTerm.toNatArithTerm`,
  `PaperLib.Int.ArithTerm.wellDefinedAt_toNatArithTerm`,
  `PaperLib.Int.ArithTerm.noUnderflowAt_toNatArithTerm`,
  `PaperLib.Int.ArithTerm.natCast_eval_toNatArithTerm`,
  `PaperLib.Int.ArithTerm.eval_toNatArithTerm`: simulation of nonnegative well-defined integer
  terms by a single divisor-positive, underflow-free natural-number arithmetic term.
- `PaperLib.Int.ArithTerm.isArithTermRepresentable_eval_toNat`,
  `PaperLib.Int.ArithTerm.isArithTermRepresentable_of_eval_eq_natCast`: total
  `PaperLib.Nat.IsArithTermRepresentable` corollaries for globally well-defined nonnegative integer
  terms.
- `PaperLib.Int.ArithTerm.exists_not_noUnderflowAt_toNatArithTerm_of_eval_neg`,
  `PaperLib.Int.ArithTerm.exists_eval_toNatDiff_sub_ne_of_not_wellDefinedAt`: sharpness witnesses
  showing that neither nonnegativity of `U.eval` nor semantic well-definedness of `U` can be
  omitted.

## References

- S. Mazzanti, *Plain Bases for Classes of Primitive Recursive Functions*, Math. Logic Quart.
  **48** (2002), no. 1, 93–104, `doi:10.1002/1521-3870(200201)48:1<93::aid-malq93>3.0.co;2-8`.
- S. S. Marchenkov, *Superpositions of elementary arithmetic functions*, J. Appl. Ind. Math.
  (2007), `doi:10.1134/s1990478907030106`.
- H. E. Rose, *Subrecursion: Functions and Hierarchies*, Oxford Logic Guides, Clarendon Press,
  Oxford, 1984.
- P. Odifreddi, *Classical Recursion Theory: The Theory of Functions and Sets of Natural Numbers*,
  North-Holland, Amsterdam, 1989, `ISBN 978-0-444-87295-1`, `Zbl 0661.03029`.

## Tags

arithmetic terms, signed difference, Mazzanti bases, Kalmár elementary functions
-/

public section

namespace PaperLib

namespace Int.ArithTerm

/-! ### Signed-Difference Decomposition into Natural-Number Terms -/

/-- Decomposes an integer-parameter arithmetic term `U : PaperLib.Int.ArithTerm k` syntactically
into a pair `(U⁺, U⁻) : PaperLib.Nat.ArithTerm k × PaperLib.Nat.ArithTerm k` of natural-number
arithmetic terms whose difference simulates `U` on natural-number assignments. -/
def toNatDiff {k : ℕ} : Int.ArithTerm k → Nat.ArithTerm k × Nat.ArithTerm k
  | var i => (.var i, .const 0)
  | const c => if 0 ≤ c then (.const c.toNat, .const 0) else (.const 0, .const (-c).toNat)
  | add A B => (.add A.toNatDiff.1 B.toNatDiff.1, .add A.toNatDiff.2 B.toNatDiff.2)
  | sub A B => (.add A.toNatDiff.1 B.toNatDiff.2, .add A.toNatDiff.2 B.toNatDiff.1)
  | mul A B =>
      (.add (.mul A.toNatDiff.1 B.toNatDiff.1) (.mul A.toNatDiff.2 B.toNatDiff.2),
        .add (.mul A.toNatDiff.1 B.toNatDiff.2) (.mul A.toNatDiff.2 B.toNatDiff.1))
  | ediv A B =>
      let Btilde := .sub B.toNatDiff.1 B.toNatDiff.2
      (.div (.sub (.add A.toNatDiff.1 (.mul A.toNatDiff.2 Btilde)) A.toNatDiff.2) Btilde,
        A.toNatDiff.2)
  | twoPow E => (.twoPow (.sub E.toNatDiff.1 E.toNatDiff.2), .const 0)

/-- Definitional unfolding of `PaperLib.Int.ArithTerm.toNatDiff`. -/
theorem toNatDiff_def {k : ℕ} (U : Int.ArithTerm k) :
    U.toNatDiff =
      match U with
      | var i => (.var i, .const 0)
      | const c => if 0 ≤ c then (.const c.toNat, .const 0) else (.const 0, .const (-c).toNat)
      | add A B => (.add A.toNatDiff.1 B.toNatDiff.1, .add A.toNatDiff.2 B.toNatDiff.2)
      | sub A B => (.add A.toNatDiff.1 B.toNatDiff.2, .add A.toNatDiff.2 B.toNatDiff.1)
      | mul A B =>
          (.add (.mul A.toNatDiff.1 B.toNatDiff.1) (.mul A.toNatDiff.2 B.toNatDiff.2),
            .add (.mul A.toNatDiff.1 B.toNatDiff.2) (.mul A.toNatDiff.2 B.toNatDiff.1))
      | ediv A B =>
          let Btilde := .sub B.toNatDiff.1 B.toNatDiff.2
          (.div (.sub (.add A.toNatDiff.1 (.mul A.toNatDiff.2 Btilde)) A.toNatDiff.2) Btilde,
            A.toNatDiff.2)
      | twoPow E => (.twoPow (.sub E.toNatDiff.1 E.toNatDiff.2), .const 0) := by
  cases U <;> rfl

@[simp, grind =] theorem toNatDiff_var {k : ℕ} (i : Fin k) :
    (var i).toNatDiff = (.var i, .const 0) := by rfl

@[simp, grind =] theorem toNatDiff_const {k : ℕ} (c : ℤ) :
    (const c : Int.ArithTerm k).toNatDiff =
      if 0 ≤ c then (.const c.toNat, .const 0) else (.const 0, .const (-c).toNat) := by rfl

@[simp, grind =] theorem toNatDiff_add {k : ℕ} (A B : Int.ArithTerm k) :
    (add A B).toNatDiff = (.add A.toNatDiff.1 B.toNatDiff.1, .add A.toNatDiff.2 B.toNatDiff.2) :=
  by rfl

@[simp, grind =] theorem toNatDiff_sub {k : ℕ} (A B : Int.ArithTerm k) :
    (sub A B).toNatDiff = (.add A.toNatDiff.1 B.toNatDiff.2, .add A.toNatDiff.2 B.toNatDiff.1) :=
  by rfl

@[simp, grind =] theorem toNatDiff_mul {k : ℕ} (A B : Int.ArithTerm k) :
    (mul A B).toNatDiff =
      (.add (.mul A.toNatDiff.1 B.toNatDiff.1) (.mul A.toNatDiff.2 B.toNatDiff.2),
        .add (.mul A.toNatDiff.1 B.toNatDiff.2) (.mul A.toNatDiff.2 B.toNatDiff.1)) := by rfl

@[simp, grind =] theorem toNatDiff_ediv {k : ℕ} (A B : Int.ArithTerm k) :
    (ediv A B).toNatDiff =
      (.div (.sub (.add A.toNatDiff.1
          (.mul A.toNatDiff.2 (.sub B.toNatDiff.1 B.toNatDiff.2))) A.toNatDiff.2)
        (.sub B.toNatDiff.1 B.toNatDiff.2), A.toNatDiff.2) := by rfl

@[simp, grind =] theorem toNatDiff_twoPow {k : ℕ} (E : Int.ArithTerm k) :
    (twoPow E).toNatDiff = (.twoPow (.sub E.toNatDiff.1 E.toNatDiff.2), .const 0) := by rfl

/-- Simulates an integer-parameter arithmetic term `U : PaperLib.Int.ArithTerm k` on
natural-number inputs by the truncated difference `U.toNatDiff.1.sub U.toNatDiff.2` of its
signed-difference components. -/
def toNatArithTerm {k : ℕ} (U : Int.ArithTerm k) : Nat.ArithTerm k :=
  U.toNatDiff.1.sub U.toNatDiff.2

/-- Definitional unfolding of `PaperLib.Int.ArithTerm.toNatArithTerm`. -/
theorem toNatArithTerm_def {k : ℕ} (U : Int.ArithTerm k) :
    U.toNatArithTerm = U.toNatDiff.1.sub U.toNatDiff.2 := by rfl

/-! ### Domain Preservation and Evaluation of `toNatDiff` and `toNatArithTerm` -/

private lemma toNatDiff_spec {k : ℕ} {U : Int.ArithTerm k} {x : Fin k → ℕ}
    (hU : U.WellDefinedAt (fun i ↦ (x i : ℤ))) :
    U.toNatDiff.1.WellDefinedAt x ∧
      U.toNatDiff.2.WellDefinedAt x ∧
      U.toNatDiff.1.NoUnderflowAt x ∧
      U.toNatDiff.2.NoUnderflowAt x ∧
      (U.toNatDiff.1.eval x : ℤ) - (U.toNatDiff.2.eval x : ℤ) =
        U.eval (fun i ↦ (x i : ℤ)) := by
  induction U with
  | var i => simp
  | const c =>
    rw [toNatDiff_const, eval_const]
    split_ifs with hc
    · simp only [Nat.ArithTerm.wellDefinedAt_const, Nat.ArithTerm.noUnderflowAt_const,
        Nat.ArithTerm.eval_const, _root_.Nat.cast_zero, sub_zero, true_and]
      omega
    · simp only [Nat.ArithTerm.wellDefinedAt_const, Nat.ArithTerm.noUnderflowAt_const,
        Nat.ArithTerm.eval_const, _root_.Nat.cast_zero, zero_sub, true_and]
      omega
  | add A B ihA ihB =>
    rw [wellDefinedAt_add] at hU
    obtain ⟨hAw₁, hAw₂, hAu₁, hAu₂, hAe⟩ := ihA hU.1
    obtain ⟨hBw₁, hBw₂, hBu₁, hBu₂, hBe⟩ := ihB hU.2
    refine ⟨by simp [hAw₁, hBw₁], by simp [hAw₂, hBw₂], by simp [hAu₁, hBu₁],
      by simp [hAu₂, hBu₂], ?_⟩
    simp only [toNatDiff_add, Nat.ArithTerm.eval_add, _root_.Nat.cast_add, eval_add]
    linarith
  | sub A B ihA ihB =>
    rw [wellDefinedAt_sub] at hU
    obtain ⟨hAw₁, hAw₂, hAu₁, hAu₂, hAe⟩ := ihA hU.1
    obtain ⟨hBw₁, hBw₂, hBu₁, hBu₂, hBe⟩ := ihB hU.2
    refine ⟨by simp [hAw₁, hBw₂], by simp [hAw₂, hBw₁], by simp [hAu₁, hBu₂],
      by simp [hAu₂, hBu₁], ?_⟩
    simp only [toNatDiff_sub, Nat.ArithTerm.eval_add, _root_.Nat.cast_add, eval_sub]
    linarith
  | mul A B ihA ihB =>
    rw [wellDefinedAt_mul] at hU
    obtain ⟨hAw₁, hAw₂, hAu₁, hAu₂, hAe⟩ := ihA hU.1
    obtain ⟨hBw₁, hBw₂, hBu₁, hBu₂, hBe⟩ := ihB hU.2
    refine ⟨by simp [hAw₁, hAw₂, hBw₁, hBw₂], by simp [hAw₁, hAw₂, hBw₁, hBw₂],
      by simp [hAu₁, hAu₂, hBu₁, hBu₂], by simp [hAu₁, hAu₂, hBu₁, hBu₂], ?_⟩
    simp only [toNatDiff_mul, Nat.ArithTerm.eval_add, Nat.ArithTerm.eval_mul,
      _root_.Nat.cast_add, _root_.Nat.cast_mul, eval_mul, ← hAe, ← hBe]
    ring
  | ediv A B ihA ihB =>
    rw [wellDefinedAt_ediv] at hU
    obtain ⟨hA, hB, hBpos⟩ := hU
    obtain ⟨hAw₁, hAw₂, hAu₁, hAu₂, hAe⟩ := ihA hA
    obtain ⟨hBw₁, hBw₂, hBu₁, hBu₂, hBe⟩ := ihB hB
    set a₁ := A.toNatDiff.1.eval x
    set a₂ := A.toNatDiff.2.eval x
    set b₁ := B.toNatDiff.1.eval x
    set b₂ := B.toNatDiff.2.eval x
    have hb_le : b₂ ≤ b₁ := by omega
    have hb_pos : 0 < b₁ - b₂ := by omega
    have ha₂_mul : a₂ ≤ a₂ * (b₁ - b₂) := _root_.Nat.le_mul_of_pos_right a₂ hb_pos
    have ha₂_le : a₂ ≤ a₁ + a₂ * (b₁ - b₂) := by omega
    refine ⟨?_, hAw₂, ?_, hAu₂, ?_⟩
    · simp only [toNatDiff_ediv, Nat.ArithTerm.wellDefinedAt_div, Nat.ArithTerm.wellDefinedAt_sub,
        Nat.ArithTerm.wellDefinedAt_add, Nat.ArithTerm.wellDefinedAt_mul, Nat.ArithTerm.eval_sub]
      exact ⟨⟨⟨hAw₁, hAw₂, hBw₁, hBw₂⟩, hAw₂⟩, ⟨hBw₁, hBw₂⟩, hb_pos⟩
    · simp only [toNatDiff_ediv, Nat.ArithTerm.noUnderflowAt_div, Nat.ArithTerm.noUnderflowAt_sub,
        Nat.ArithTerm.noUnderflowAt_add, Nat.ArithTerm.noUnderflowAt_mul, Nat.ArithTerm.eval_add,
        Nat.ArithTerm.eval_mul, Nat.ArithTerm.eval_sub]
      exact ⟨⟨⟨hAu₁, hAu₂, hBu₁, hBu₂, hb_le⟩, hAu₂, ha₂_le⟩, hBu₁, hBu₂, hb_le⟩
    · simp only [toNatDiff_ediv, Nat.ArithTerm.eval_div, Nat.ArithTerm.eval_sub,
        Nat.ArithTerm.eval_add, Nat.ArithTerm.eval_mul, eval_ediv]
      have hdiv_cast : (((a₁ + a₂ * (b₁ - b₂) - a₂) / (b₁ - b₂) : ℕ) : ℤ) =
          ((a₁ + a₂ * (b₁ - b₂) - a₂ : ℕ) : ℤ) / ((b₁ - b₂ : ℕ) : ℤ) := by norm_cast
      have hb_cast : ((b₁ - b₂ : ℕ) : ℤ) = B.eval (fun i ↦ (x i : ℤ)) := by omega
      have hnum_cast : ((a₁ + a₂ * (b₁ - b₂) - a₂ : ℕ) : ℤ) =
          A.eval (fun i ↦ (x i : ℤ)) + (a₂ : ℤ) * B.eval (fun i ↦ (x i : ℤ)) := by
        rw [_root_.Nat.cast_sub ha₂_le, _root_.Nat.cast_add, _root_.Nat.cast_mul, hb_cast]
        linarith
      rw [hdiv_cast, hnum_cast, hb_cast, _root_.Int.add_mul_ediv_right _ _ hBpos.ne']
      ring
  | twoPow E ihE =>
    rw [wellDefinedAt_twoPow] at hU
    obtain ⟨hE, hEnonneg⟩ := hU
    obtain ⟨hEw₁, hEw₂, hEu₁, hEu₂, hEe⟩ := ihE hE
    have he_le : E.toNatDiff.2.eval x ≤ E.toNatDiff.1.eval x := by omega
    have he_eq : E.toNatDiff.1.eval x - E.toNatDiff.2.eval x =
        (E.eval (fun i ↦ (x i : ℤ))).toNat := by omega
    refine ⟨by simp [hEw₁, hEw₂], by simp, by simp [hEu₁, hEu₂, he_le], by simp, ?_⟩
    simp only [toNatDiff_twoPow, Nat.ArithTerm.eval_twoPow, Nat.ArithTerm.eval_sub,
      Nat.ArithTerm.eval_const, he_eq, _root_.Nat.cast_pow, _root_.Nat.cast_ofNat,
      _root_.Nat.cast_zero, sub_zero, eval_twoPow]

/-- Whenever `U : PaperLib.Int.ArithTerm k` is semantically well-defined at `(fun i ↦ (x i : ℤ))`,
the positive component `U.toNatDiff.1` is divisor-positive (`WellDefinedAt`) at `x`. -/
theorem wellDefinedAt_toNatDiff_fst {k : ℕ} {U : Int.ArithTerm k} {x : Fin k → ℕ}
    (hU : U.WellDefinedAt (fun i ↦ (x i : ℤ))) :
    U.toNatDiff.1.WellDefinedAt x :=
  (toNatDiff_spec hU).1

/-- Whenever `U : PaperLib.Int.ArithTerm k` is semantically well-defined at `(fun i ↦ (x i : ℤ))`,
the negative component `U.toNatDiff.2` is divisor-positive (`WellDefinedAt`) at `x`. -/
theorem wellDefinedAt_toNatDiff_snd {k : ℕ} {U : Int.ArithTerm k} {x : Fin k → ℕ}
    (hU : U.WellDefinedAt (fun i ↦ (x i : ℤ))) :
    U.toNatDiff.2.WellDefinedAt x :=
  (toNatDiff_spec hU).2.1

/-- Whenever `U : PaperLib.Int.ArithTerm k` is semantically well-defined at `(fun i ↦ (x i : ℤ))`,
the positive component `U.toNatDiff.1` has no subtraction underflow (`NoUnderflowAt`) at `x`. -/
theorem noUnderflowAt_toNatDiff_fst {k : ℕ} {U : Int.ArithTerm k} {x : Fin k → ℕ}
    (hU : U.WellDefinedAt (fun i ↦ (x i : ℤ))) :
    U.toNatDiff.1.NoUnderflowAt x :=
  (toNatDiff_spec hU).2.2.1

/-- Whenever `U : PaperLib.Int.ArithTerm k` is semantically well-defined at `(fun i ↦ (x i : ℤ))`,
the negative component `U.toNatDiff.2` has no subtraction underflow (`NoUnderflowAt`) at `x`. -/
theorem noUnderflowAt_toNatDiff_snd {k : ℕ} {U : Int.ArithTerm k} {x : Fin k → ℕ}
    (hU : U.WellDefinedAt (fun i ↦ (x i : ℤ))) :
    U.toNatDiff.2.NoUnderflowAt x :=
  (toNatDiff_spec hU).2.2.2.1

/-- Whenever `U : PaperLib.Int.ArithTerm k` is semantically well-defined at `(fun i ↦ (x i : ℤ))`,
the signed difference of the natural-number evaluations of `U.toNatDiff.1` and `U.toNatDiff.2` at
`x` equals `U.eval (fun i ↦ (x i : ℤ))`. -/
theorem eval_toNatDiff_sub {k : ℕ} {U : Int.ArithTerm k} {x : Fin k → ℕ}
    (hU : U.WellDefinedAt (fun i ↦ (x i : ℤ))) :
    (U.toNatDiff.1.eval x : ℤ) - (U.toNatDiff.2.eval x : ℤ) =
      U.eval (fun i ↦ (x i : ℤ)) :=
  (toNatDiff_spec hU).2.2.2.2

/-- Whenever `U : PaperLib.Int.ArithTerm k` is semantically well-defined at `(fun i ↦ (x i : ℤ))`,
the truncated-difference term `U.toNatArithTerm` is divisor-positive (`WellDefinedAt`) at `x`. -/
theorem wellDefinedAt_toNatArithTerm {k : ℕ} {U : Int.ArithTerm k} {x : Fin k → ℕ}
    (hU : U.WellDefinedAt (fun i ↦ (x i : ℤ))) :
    U.toNatArithTerm.WellDefinedAt x := by
  rw [toNatArithTerm_def, Nat.ArithTerm.wellDefinedAt_sub]
  exact ⟨wellDefinedAt_toNatDiff_fst hU, wellDefinedAt_toNatDiff_snd hU⟩

/-- Whenever `U : PaperLib.Int.ArithTerm k` is semantically well-defined and nonnegative at
`(fun i ↦ (x i : ℤ))`, the truncated-difference term `U.toNatArithTerm` has no subtraction
underflow (`NoUnderflowAt`) at `x`. -/
theorem noUnderflowAt_toNatArithTerm {k : ℕ} {U : Int.ArithTerm k} {x : Fin k → ℕ}
    (hU : U.WellDefinedAt (fun i ↦ (x i : ℤ)))
    (h_nonneg : 0 ≤ U.eval (fun i ↦ (x i : ℤ))) :
    U.toNatArithTerm.NoUnderflowAt x := by
  rw [toNatArithTerm_def, Nat.ArithTerm.noUnderflowAt_sub]
  refine ⟨noUnderflowAt_toNatDiff_fst hU, noUnderflowAt_toNatDiff_snd hU, ?_⟩
  have hsub := eval_toNatDiff_sub hU
  omega

/-- Whenever `U : PaperLib.Int.ArithTerm k` is semantically well-defined and nonnegative at
`(fun i ↦ (x i : ℤ))`, the integer cast `(U.toNatArithTerm.eval x : ℤ)` equals
`U.eval (fun i ↦ (x i : ℤ))`. -/
theorem natCast_eval_toNatArithTerm {k : ℕ} {U : Int.ArithTerm k} {x : Fin k → ℕ}
    (hU : U.WellDefinedAt (fun i ↦ (x i : ℤ)))
    (h_nonneg : 0 ≤ U.eval (fun i ↦ (x i : ℤ))) :
    (U.toNatArithTerm.eval x : ℤ) = U.eval (fun i ↦ (x i : ℤ)) := by
  have hle : U.toNatDiff.2.eval x ≤ U.toNatDiff.1.eval x := by
    have hsub := eval_toNatDiff_sub hU
    omega
  rw [toNatArithTerm_def, Nat.ArithTerm.eval_sub, _root_.Nat.cast_sub hle, eval_toNatDiff_sub hU]

/-- Whenever `U : PaperLib.Int.ArithTerm k` is semantically well-defined and nonnegative at
`(fun i ↦ (x i : ℤ))`, `U.toNatArithTerm.eval x` equals `(U.eval (fun i ↦ (x i : ℤ))).toNat`. -/
theorem eval_toNatArithTerm {k : ℕ} {U : Int.ArithTerm k} {x : Fin k → ℕ}
    (hU : U.WellDefinedAt (fun i ↦ (x i : ℤ)))
    (h_nonneg : 0 ≤ U.eval (fun i ↦ (x i : ℤ))) :
    U.toNatArithTerm.eval x = (U.eval (fun i ↦ (x i : ℤ))).toNat := by
  rw [← natCast_eval_toNatArithTerm hU h_nonneg, _root_.Int.toNat_natCast]

/-! ### Arithmetic-Term Representability Corollaries and Sharpness Witnesses -/

/-- If `U : PaperLib.Int.ArithTerm k` is semantically well-defined and nonnegative at
`(fun i ↦ (x i : ℤ))` for every `x : Fin k → ℕ`, then `fun x ↦ (U.eval (fun i ↦ (x i : ℤ))).toNat`
is representable by a divisor-positive, underflow-free natural-number arithmetic term. -/
theorem isArithTermRepresentable_eval_toNat {k : ℕ} {U : Int.ArithTerm k}
    (hU : ∀ x : Fin k → ℕ, U.WellDefinedAt (fun i ↦ (x i : ℤ)))
    (h_nonneg : ∀ x : Fin k → ℕ, 0 ≤ U.eval (fun i ↦ (x i : ℤ))) :
    Nat.IsArithTermRepresentable fun x ↦ (U.eval (fun i ↦ (x i : ℤ))).toNat :=
  Nat.isArithTermRepresentable_iff.2
    ⟨U.toNatArithTerm, fun x ↦
      ⟨wellDefinedAt_toNatArithTerm (hU x),
        noUnderflowAt_toNatArithTerm (hU x) (h_nonneg x),
        eval_toNatArithTerm (hU x) (h_nonneg x)⟩⟩

/-- If `U : PaperLib.Int.ArithTerm k` is semantically well-defined at `(fun i ↦ (x i : ℤ))` and
evaluates to `(f x : ℤ)` for every `x : Fin k → ℕ`, then `f` is representable by a
divisor-positive, underflow-free natural-number arithmetic term. -/
theorem isArithTermRepresentable_of_eval_eq_natCast {k : ℕ} {U : Int.ArithTerm k}
    {f : (Fin k → ℕ) → ℕ}
    (hU : ∀ x : Fin k → ℕ, U.WellDefinedAt (fun i ↦ (x i : ℤ)))
    (hf : ∀ x : Fin k → ℕ, U.eval (fun i ↦ (x i : ℤ)) = (f x : ℤ)) :
    Nat.IsArithTermRepresentable f := by
  refine Nat.isArithTermRepresentable_iff.2
    ⟨U.toNatArithTerm, fun x ↦ ⟨wellDefinedAt_toNatArithTerm (hU x), ?_, ?_⟩⟩
  · exact noUnderflowAt_toNatArithTerm (hU x)
      (by rw [hf x]; exact _root_.Int.natCast_nonneg (f x))
  · rw [eval_toNatArithTerm (hU x) (by rw [hf x]; exact _root_.Int.natCast_nonneg (f x)),
      hf x, _root_.Int.toNat_natCast]

/-- Sharpness witness for `noUnderflowAt_toNatArithTerm` and `natCast_eval_toNatArithTerm`: at
every arity `k`, `const (-1)` is semantically well-defined with negative evaluation, and its
translation `(const (-1)).toNatArithTerm` is divisor-positive yet fails `NoUnderflowAt` and
evaluates to `0 ≠ -1` at every natural-number assignment `x`. -/
theorem exists_not_noUnderflowAt_toNatArithTerm_of_eval_neg (k : ℕ) :
    ∃ U : Int.ArithTerm k, ∀ x : Fin k → ℕ,
      U.WellDefinedAt (fun i ↦ (x i : ℤ)) ∧
        U.eval (fun i ↦ (x i : ℤ)) < 0 ∧
        U.toNatArithTerm.WellDefinedAt x ∧
        ¬ U.toNatArithTerm.NoUnderflowAt x ∧
        (U.toNatArithTerm.eval x : ℤ) ≠ U.eval (fun i ↦ (x i : ℤ)) :=
  ⟨.const (-1), fun _ ↦ by simp [toNatArithTerm_def]⟩

/-- Sharpness witness for `eval_toNatDiff_sub`: without semantic well-definedness (positive
divisors), `ediv (const (-3)) (const (-1))` evaluates over `ℤ` to `3` while its signed-difference
simulation evaluates to `-3` at every natural-number assignment `x`. -/
theorem exists_eval_toNatDiff_sub_ne_of_not_wellDefinedAt (k : ℕ) :
    ∃ U : Int.ArithTerm k, ∀ x : Fin k → ℕ,
      ¬ U.WellDefinedAt (fun i ↦ (x i : ℤ)) ∧
        (U.toNatDiff.1.eval x : ℤ) - (U.toNatDiff.2.eval x : ℤ) ≠
          U.eval (fun i ↦ (x i : ℤ)) :=
  ⟨.ediv (.const (-3)) (.const (-1)), fun _ ↦ by simp⟩

end Int.ArithTerm

end PaperLib
