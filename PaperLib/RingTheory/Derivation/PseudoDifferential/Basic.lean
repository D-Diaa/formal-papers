module

public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.Binomial
public import TauCeti.RingTheory.Derivation.Basic

import Mathlib.Tactic.Ring

/-!
# Formal Pseudo-Differential Operators: Ring and Differential Power Calculus

Constructs the associative unital noncommutative ring `Derivation.PseudoDifferentialOp D` of
formal pseudo-differential operators $A((\mathrm{D}^{-1}))$ over a commutative differential ring
`(A, D)` (`D : Derivation k A A`), represented by integer-indexed coefficient maps `ℤ → A` with
bounded-above support, together with the scalar embedding `C : A →+* PseudoDifferentialOp D`,
the derivation operator `derivOp`, integer powers `derivPow`, and Leibniz commutation laws.

## Main declarations

* `Derivation.PseudoDifferentialOp`: carrier of formal series $\sum_{n \le N} a_n \mathrm{D}^n$ with
  bounded-above integer support, carrying `AddCommGroup`, `Ring`, `Algebra k`, and `Module A`.
* `Derivation.PseudoDifferentialOp.ofCoeff`, `Derivation.PseudoDifferentialOp.exists_upperBound`:
  bounded-above constructor and finite upper-bound extraction.
* `Derivation.PseudoDifferentialOp.single`, `Derivation.PseudoDifferentialOp.C`: single-term
  operators $a \mathrm{D}^m$ and the scalar ring embedding $A \hookrightarrow A((\mathrm{D}^{-1}))$.
* `Derivation.PseudoDifferentialOp.derivOp`, `Derivation.PseudoDifferentialOp.derivPow`,
  `Derivation.PseudoDifferentialOp.derivOpUnit`: $\mathrm{D}$, integer powers $\mathrm{D}^m$, and
  invertibility of $\mathrm{D}^m$.
* `Derivation.PseudoDifferentialOp.coeff_single_mul_single`,
  `Derivation.PseudoDifferentialOp.derivOp_mul_C`,
  `Derivation.PseudoDifferentialOp.coeff_mul_derivPow`,
  `Derivation.PseudoDifferentialOp.coeff_derivPow_mul`: Leibniz product formulas.
-/

@[expose] public section

noncomputable section

namespace Derivation

/-- The ring $A((\mathrm{D}^{-1}))$ of formal pseudo-differential operators over a commutative
differential ring `(A, D)`, represented as integer-indexed coefficient maps `ℤ → A` with
bounded-above support. -/
@[ext]
structure PseudoDifferentialOp {k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) where
  /-- Coefficient of $\mathrm{D}^n$ for `n : ℤ`. -/
  coeff : ℤ → A
  /-- The support `{n : ℤ | coeff n ≠ 0}` is bounded above. -/
  bddAbove_support : BddAbove (Function.support coeff)

namespace PseudoDifferentialOp

section Additive

variable {k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A] {D : Derivation k A A}

/-- Equality of `PseudoDifferentialOp`s is equivalent to equality of coefficient functions. -/
theorem coeff_injective :
    Function.Injective (coeff : PseudoDifferentialOp D → ℤ → A) :=
  fun _ _ h ↦ PseudoDifferentialOp.ext h

@[simp, grind =]
theorem coeff_inj {P Q : PseudoDifferentialOp D} : P.coeff = Q.coeff ↔ P = Q :=
  coeff_injective.eq_iff

private lemma coeff_eq_zero_of_upperBound_lt {P : PseudoDifferentialOp D} {n : ℤ}
    (hn : Classical.choose P.bddAbove_support < n) : P.coeff n = 0 := by
  by_contra hne
  exact absurd (Classical.choose_spec P.bddAbove_support hne) (not_le_of_gt hn)

/-- Extract an integer upper bound on the support of `P`. -/
theorem exists_upperBound (P : PseudoDifferentialOp D) :
    ∃ M : ℤ, ∀ n : ℤ, M < n → P.coeff n = 0 :=
  ⟨Classical.choose P.bddAbove_support, fun _ hn ↦ coeff_eq_zero_of_upperBound_lt hn⟩

/-- Construct a `PseudoDifferentialOp D` from a coefficient function vanishing above `M`. -/
def ofCoeff (D : Derivation k A A) (f : ℤ → A) (M : ℤ)
    (hf : ∀ n : ℤ, M < n → f n = 0) : PseudoDifferentialOp D :=
  ⟨f, ⟨M, fun n hn ↦ by by_contra hlt; exact hn (hf n (lt_of_not_ge hlt))⟩⟩

/-- Coefficient extraction `(ofCoeff D f M hf).coeff n = f n`. -/
@[simp, grind =]
theorem coeff_ofCoeff (f : ℤ → A) (M : ℤ) (hf : ∀ n : ℤ, M < n → f n = 0) (n : ℤ) :
    (ofCoeff D f M hf).coeff n = f n := rfl

/-- Zero instance on `PseudoDifferentialOp D`. -/
instance instZero : Zero (PseudoDifferentialOp D) where
  zero := ⟨0, ⟨0, fun _ h ↦ False.elim (h rfl)⟩⟩

/-- Canonical `Inhabited` instance on `PseudoDifferentialOp D`. -/
instance instInhabited : Inhabited (PseudoDifferentialOp D) := ⟨0⟩

/-- Subsingleton instance on `PseudoDifferentialOp D` when `A` is a subsingleton. -/
instance instSubsingleton [Subsingleton A] : Subsingleton (PseudoDifferentialOp D) :=
  ⟨fun _ _ ↦ PseudoDifferentialOp.ext (funext fun _ ↦ Subsingleton.elim _ _)⟩

@[simp, grind =]
theorem coeff_zero (n : ℤ) : (0 : PseudoDifferentialOp D).coeff n = 0 := rfl

/-- Addition instance on `PseudoDifferentialOp D`. -/
instance instAdd : Add (PseudoDifferentialOp D) where
  add P Q := ofCoeff D (P.coeff + Q.coeff)
    (max (Classical.choose P.bddAbove_support) (Classical.choose Q.bddAbove_support))
    fun n hn ↦ by
      have hp : P.coeff n = 0 := by
        by_contra hne
        exact absurd (Classical.choose_spec P.bddAbove_support hne)
          (not_le_of_gt (lt_of_le_of_lt (le_max_left _ _) hn))
      have hq : Q.coeff n = 0 := by
        by_contra hne
        exact absurd (Classical.choose_spec Q.bddAbove_support hne)
          (not_le_of_gt (lt_of_le_of_lt (le_max_right _ _) hn))
      simp [hp, hq]

@[simp, grind =]
theorem coeff_add (P Q : PseudoDifferentialOp D) (n : ℤ) :
    (P + Q).coeff n = P.coeff n + Q.coeff n := rfl

/-- Additive negation instance on `PseudoDifferentialOp D`. -/
instance instNeg : Neg (PseudoDifferentialOp D) where
  neg P := ofCoeff D (-P.coeff) (Classical.choose P.bddAbove_support) fun n hn ↦ by
    have hp : P.coeff n = 0 := by
      by_contra hne
      exact absurd (Classical.choose_spec P.bddAbove_support hne) (not_le_of_gt hn)
    simp [hp]

@[simp, grind =]
theorem coeff_neg (P : PseudoDifferentialOp D) (n : ℤ) : (-P).coeff n = -P.coeff n := rfl

/-- Subtraction instance on `PseudoDifferentialOp D`. -/
instance instSub : Sub (PseudoDifferentialOp D) where
  sub P Q := ofCoeff D (P.coeff - Q.coeff)
    (max (Classical.choose P.bddAbove_support) (Classical.choose Q.bddAbove_support))
    fun n hn ↦ by
      have hp : P.coeff n = 0 := by
        by_contra hne
        exact absurd (Classical.choose_spec P.bddAbove_support hne)
          (not_le_of_gt (lt_of_le_of_lt (le_max_left _ _) hn))
      have hq : Q.coeff n = 0 := by
        by_contra hne
        exact absurd (Classical.choose_spec Q.bddAbove_support hne)
          (not_le_of_gt (lt_of_le_of_lt (le_max_right _ _) hn))
      simp [hp, hq]

@[simp, grind =]
theorem coeff_sub (P Q : PseudoDifferentialOp D) (n : ℤ) :
    (P - Q).coeff n = P.coeff n - Q.coeff n := rfl

/-- Scalar multiplication instance on `PseudoDifferentialOp D` from `SMulZeroClass R A`. -/
instance instSMul {R : Type*} [SMulZeroClass R A] :
    SMul R (PseudoDifferentialOp D) where
  smul r P := ofCoeff D (fun n ↦ r • P.coeff n) (Classical.choose P.bddAbove_support)
    fun n hn ↦ by
      have hp : P.coeff n = 0 := by
        by_contra hne
        exact absurd (Classical.choose_spec P.bddAbove_support hne) (not_le_of_gt hn)
      rw [hp, smul_zero]

@[simp, grind =]
theorem coeff_smul {R : Type*} [SMulZeroClass R A] (r : R) (P : PseudoDifferentialOp D) (n : ℤ) :
    (r • P).coeff n = r • P.coeff n := rfl

/-- `AddCommGroup` instance on `PseudoDifferentialOp D`. -/
instance instAddCommGroup : AddCommGroup (PseudoDifferentialOp D) where
  add_assoc P Q S := by ext n; simp [add_assoc]
  zero_add P := by ext n; simp
  add_zero P := by ext n; simp
  neg_add_cancel P := by ext n; simp
  add_comm P Q := by ext n; simp [add_comm]
  sub_eq_add_neg P Q := by ext n; simp [sub_eq_add_neg]
  nsmul n P := n • P
  nsmul_zero P := by ext n; simp
  nsmul_succ m P := by ext n; simp [add_smul]
  zsmul z P := z • P
  zsmul_zero' P := by ext n; simp
  zsmul_succ' m P := by ext n; simp [add_smul, add_comm]
  zsmul_neg' m P := by ext n; simp [Int.negSucc_eq]; ring

/-- `Module R` instance on `PseudoDifferentialOp D` lifted from `Module R A`. -/
instance instModule {R : Type*} [Semiring R] [Module R A] :
    Module R (PseudoDifferentialOp D) where
  one_smul P := by ext n; simp
  mul_smul r s P := by ext n; simp [mul_smul]
  smul_zero r := by ext n; simp
  smul_add r P Q := by ext n; simp
  add_smul r s P := by ext n; simp [add_smul]
  zero_smul P := by ext n; simp

/-- `IsScalarTower R S` instance on `PseudoDifferentialOp D`. -/
instance instIsScalarTower {R S : Type*} [SMulZeroClass R A] [SMulZeroClass S A]
    [SMul R S] [IsScalarTower R S A] : IsScalarTower R S (PseudoDifferentialOp D) where
  smul_assoc r s P := by ext n; simp [smul_assoc]

@[simp, grind =]
theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → PseudoDifferentialOp D) (n : ℤ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Single-monomial pseudo-differential operator `a * D^m`. -/
def single (m : ℤ) (a : A) : PseudoDifferentialOp D :=
  ofCoeff D (fun n ↦ if n = m then a else 0) m fun n hn ↦ by simp [ne_of_gt hn]

/-- Definitional expansion of `PseudoDifferentialOp.single`. -/
theorem single_def (m : ℤ) (a : A) :
    (single m a : PseudoDifferentialOp D).coeff = fun n ↦ if n = m then a else 0 := rfl

@[simp, grind =]
theorem coeff_single (m : ℤ) (a : A) (n : ℤ) :
    (single m a : PseudoDifferentialOp D).coeff n = if n = m then a else 0 := rfl

@[simp]
theorem single_zero (m : ℤ) : (single m (0 : A) : PseudoDifferentialOp D) = 0 := by
  ext n; simp

/-- Additivity of `single m` in the coefficient argument. -/
theorem single_add (m : ℤ) (a b : A) :
    (single m (a + b) : PseudoDifferentialOp D) = single m a + single m b := by
  ext n; simp only [coeff_single, coeff_add]; split_ifs <;> simp

/-- Negation compatibility of `single m`. -/
theorem single_neg (m : ℤ) (a : A) :
    (single m (-a) : PseudoDifferentialOp D) = -single m a := by
  ext n; simp only [coeff_single, coeff_neg]; split_ifs <;> simp

/-- Subtraction compatibility of `single m`. -/
theorem single_sub (m : ℤ) (a b : A) :
    (single m (a - b) : PseudoDifferentialOp D) = single m a - single m b := by
  ext n; simp only [coeff_single, coeff_sub]; split_ifs <;> simp

/-- Scalar-multiplication compatibility of `single m`. -/
theorem single_smul {R : Type*} [SMulZeroClass R A] (r : R) (m : ℤ) (a : A) :
    (single m (r • a) : PseudoDifferentialOp D) = r • single m a := by
  ext n; simp only [coeff_single, coeff_smul]; split_ifs <;> simp

end Additive

/-! ### Noncommutative Leibniz multiplication and ring structure -/

section Ring

variable {k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A] {D : Derivation k A A}

private lemma iterate_map_zero' (m : ℕ) : (D : A → A)^[m] 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, D.map_zero]

private lemma iterate_succ_map_one' (m : ℕ) : (D : A → A)^[m + 1] 1 = 0 := by
  rw [Function.iterate_succ_apply, D.map_one_eq_zero, iterate_map_zero']

private lemma iterate_map_add' (m : ℕ) (a b : A) :
    (D : A → A)^[m] (a + b) = (D : A → A)^[m] a + (D : A → A)^[m] b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, D.map_add]

private lemma iterate_map_zsmul' (z : ℤ) (m : ℕ) (a : A) :
    (D : A → A)^[m] (z • a) = z • (D : A → A)^[m] a := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_zsmul]

private def mulCoeff (D : Derivation k A A) (P Q : PseudoDifferentialOp D) (M R n : ℤ) : A :=
  ∑ m ∈ Finset.Icc (n - R) M,
    ∑ j ∈ Finset.range ((R - n + m).toNat + 1),
      ((Ring.choose m j : ℤ) : A) * (P.coeff m * (D : A → A)^[j] (Q.coeff (n - m + j)))

private lemma mulCoeff_eq_left {P Q : PseudoDifferentialOp D} {M₁ M₂ R n : ℤ}
    (hM : M₁ ≤ M₂) (hP : ∀ m, M₁ < m → P.coeff m = 0) :
    mulCoeff D P Q M₁ R n = mulCoeff D P Q M₂ R n := by
  unfold mulCoeff
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hM) fun m hm hnot ↦ ?_
  have hmgt : M₁ < m := by
    simp only [Finset.mem_Icc, not_and_or, not_le] at hm hnot
    exact hnot.resolve_left (not_lt_of_ge hm.1)
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [hP m hmgt, zero_mul, mul_zero]

private lemma mulCoeff_eq_right {P Q : PseudoDifferentialOp D} {M R₁ R₂ n : ℤ}
    (hR : R₁ ≤ R₂) (hQ : ∀ r, R₁ < r → Q.coeff r = 0) :
    mulCoeff D P Q M R₁ n = mulCoeff D P Q M R₂ n := by
  unfold mulCoeff
  refine Finset.sum_subset (Finset.Icc_subset_Icc_left (sub_le_sub_left hR n)) ?_ |>.trans ?_
  · intro m hm hnot
    have hmlt : m < n - R₁ := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hm hnot
      exact hnot.resolve_right (not_lt_of_ge hm.2)
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hQ _ (by omega), iterate_map_zero', mul_zero, mul_zero]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hsub : Finset.range ((R₁ - n + m).toNat + 1) ⊆
        Finset.range ((R₂ - n + m).toNat + 1) :=
      Finset.range_mono (Nat.succ_le_succ (Int.toNat_le_toNat (by omega)))
    refine Finset.sum_subset hsub fun j hj hjnot ↦ ?_
    have hjgt : (R₁ - n + m).toNat < j := by
      simp only [Finset.mem_range, not_lt] at hj hjnot; omega
    have hrgt : R₁ < n - m + (j : ℤ) := by omega
    rw [hQ _ hrgt, iterate_map_zero', mul_zero, mul_zero]

private lemma mulCoeff_indep {P Q : PseudoDifferentialOp D} {M R : ℤ}
    (hM : ∀ m, M < m → P.coeff m = 0) (hR : ∀ r, R < r → Q.coeff r = 0) (n : ℤ) :
    mulCoeff D P Q (Classical.choose P.bddAbove_support)
      (Classical.choose Q.bddAbove_support) n = mulCoeff D P Q M R n := by
  have hP0 : ∀ m, Classical.choose P.bddAbove_support < m → P.coeff m = 0 :=
    fun _ hm ↦ coeff_eq_zero_of_upperBound_lt hm
  have hQ0 : ∀ r, Classical.choose Q.bddAbove_support < r → Q.coeff r = 0 :=
    fun _ hr ↦ coeff_eq_zero_of_upperBound_lt hr
  have h1 : mulCoeff D P Q (Classical.choose P.bddAbove_support)
      (Classical.choose Q.bddAbove_support) n =
      mulCoeff D P Q (max (Classical.choose P.bddAbove_support) M)
        (max (Classical.choose Q.bddAbove_support) R) n := by
    rw [mulCoeff_eq_left (le_max_left _ _) hP0, mulCoeff_eq_right (le_max_left _ _) hQ0]
  have h2 : mulCoeff D P Q M R n =
      mulCoeff D P Q (max (Classical.choose P.bddAbove_support) M)
        (max (Classical.choose Q.bddAbove_support) R) n := by
    rw [mulCoeff_eq_left (le_max_right _ _) hM, mulCoeff_eq_right (le_max_right _ _) hR]
  exact h1.trans h2.symm

/-- Multiplicative identity `1 = single 0 1` on `PseudoDifferentialOp D`. -/
instance instOne : One (PseudoDifferentialOp D) where
  one := single 0 1

/-- Definitional identity `(1 : PseudoDifferentialOp D) = single 0 1`. -/
theorem one_def : (1 : PseudoDifferentialOp D) = single 0 1 := rfl

@[simp, grind =]
theorem coeff_one (n : ℤ) : (1 : PseudoDifferentialOp D).coeff n = if n = 0 then 1 else 0 := rfl

/-- Noncommutative Leibniz multiplication instance on `PseudoDifferentialOp D`. -/
instance instMul : Mul (PseudoDifferentialOp D) where
  mul P Q := ofCoeff D
    (fun n ↦ ∑ m ∈ Finset.Icc (n - Classical.choose Q.bddAbove_support)
        (Classical.choose P.bddAbove_support),
      ∑ j ∈ Finset.range ((Classical.choose Q.bddAbove_support - n + m).toNat + 1),
        ((Ring.choose m j : ℤ) : A) * (P.coeff m * (D : A → A)^[j] (Q.coeff (n - m + j))))
    (Classical.choose P.bddAbove_support + Classical.choose Q.bddAbove_support)
    fun n hn ↦ by
      have hemp : Finset.Icc (n - Classical.choose Q.bddAbove_support)
          (Classical.choose P.bddAbove_support) = ∅ := by
        rw [Finset.Icc_eq_empty_iff]; omega
      rw [hemp, Finset.sum_empty]

/-- Coefficient of `P * Q` at degree `n` evaluated using any upper bounds `M, R` for `P, Q`. -/
theorem coeff_mul_eq_sum_of_bounds {P Q : PseudoDifferentialOp D} {M R : ℤ}
    (hP : ∀ m, M < m → P.coeff m = 0) (hR : ∀ r, R < r → Q.coeff r = 0) (n : ℤ) :
    (P * Q).coeff n = ∑ m ∈ Finset.Icc (n - R) M,
      ∑ j ∈ Finset.range ((R - n + m).toNat + 1),
        ((Ring.choose m j : ℤ) : A) * (P.coeff m * (D : A → A)^[j] (Q.coeff (n - m + j))) :=
  mulCoeff_indep hP hR n

/-- Vanishing of `(P * Q).coeff n` when `n` exceeds the sum of upper bounds of `P` and `Q`. -/
theorem coeff_mul_eq_zero_of_bounds_lt {P Q : PseudoDifferentialOp D} {M R n : ℤ}
    (hP : ∀ m, M < m → P.coeff m = 0) (hR : ∀ r, R < r → Q.coeff r = 0) (hn : M + R < n) :
    (P * Q).coeff n = 0 := by
  rw [coeff_mul_eq_sum_of_bounds hP hR n]
  have hemp : Finset.Icc (n - R) M = ∅ := by rw [Finset.Icc_eq_empty_iff]; omega
  rw [hemp, Finset.sum_empty]

/-- Exact formula for the `n`-th coefficient of a product of two monomials. -/
@[simp, grind =]
theorem coeff_single_mul_single (m r : ℤ) (a b : A) (n : ℤ) :
    ((single m a : PseudoDifferentialOp D) * single r b).coeff n =
      if n ≤ m + r then
        ((Ring.choose m (m + r - n).toNat : ℤ) : A) *
          (a * (D : A → A)^[(m + r - n).toNat] b)
      else 0 := by
  have hP : ∀ m', m < m' → (single m a : PseudoDifferentialOp D).coeff m' = 0 := fun m' hm ↦ by
    simp [ne_of_gt hm]
  have hQ : ∀ r', r < r' → (single r b : PseudoDifferentialOp D).coeff r' = 0 := fun r' hr ↦ by
    simp [ne_of_gt hr]
  rw [coeff_mul_eq_sum_of_bounds hP hQ n]
  split_ifs with hn
  · have hm : m ∈ Finset.Icc (n - r) m := Finset.mem_Icc.mpr ⟨by omega, le_refl m⟩
    rw [Finset.sum_eq_single m]
    · set j0 : ℕ := (m + r - n).toNat
      have hj0 : j0 ∈ Finset.range ((r - n + m).toNat + 1) := by
        rw [Finset.mem_range]; omega
      rw [Finset.sum_eq_single j0]
      · have hidx : n - m + (j0 : ℤ) = r := by omega
        rw [coeff_single, ite_eq_left rfl, coeff_single, ite_eq_left hidx]
      · intro j _ hjne
        have hidx : n - m + (j : ℤ) ≠ r := by omega
        rw [coeff_single, ite_eq_left rfl, coeff_single, ite_eq_right hidx,
          iterate_map_zero', mul_zero, mul_zero]
      · intro hnot; exact absurd hj0 hnot
    · intro m' _ hmne
      refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [hmne]
    · intro hnot; exact absurd hm hnot
  · have hemp : Finset.Icc (n - r) m = ∅ := by rw [Finset.Icc_eq_empty_iff]; omega
    rw [hemp, Finset.sum_empty]

/-- Monomial multiplication in `PseudoDifferentialOp D` is associative. -/
theorem single_mul_single_assoc (m r k' : ℤ) (a b c : A) :
    ((single m a : PseudoDifferentialOp D) * single r b) * single k' c =
      (single m a : PseudoDifferentialOp D) * (single r b * single k' c) := by
  ext n
  have hP1 : ∀ u, m < u → (single m a : PseudoDifferentialOp D).coeff u = 0 :=
    fun u hu ↦ by simp [ne_of_gt hu]
  have hP2 : ∀ u, r < u → (single r b : PseudoDifferentialOp D).coeff u = 0 :=
    fun u hu ↦ by simp [ne_of_gt hu]
  have hP3 : ∀ u, k' < u → (single k' c : PseudoDifferentialOp D).coeff u = 0 :=
    fun u hu ↦ by simp [ne_of_gt hu]
  have h12 : ∀ u, m + r < u →
      ((single m a : PseudoDifferentialOp D) * single r b).coeff u = 0 :=
    fun u hu ↦ coeff_mul_eq_zero_of_bounds_lt hP1 hP2 hu
  have h23 : ∀ u, r + k' < u →
      ((single r b : PseudoDifferentialOp D) * single k' c).coeff u = 0 :=
    fun u hu ↦ coeff_mul_eq_zero_of_bounds_lt hP2 hP3 hu
  by_cases hn : n ≤ m + r + k'
  · set t : ℕ := (m + r + k' - n).toNat
    rw [coeff_mul_eq_sum_of_bounds h12 hP3 n]
    have hL :
        (∑ u ∈ Finset.Icc (n - k') (m + r),
          ∑ l ∈ Finset.range ((k' - n + u).toNat + 1),
            ((Ring.choose u l : ℤ) : A) *
              (((single m a : PseudoDifferentialOp D) * single r b).coeff u *
                (D : A → A)^[l] ((single k' c : PseudoDifferentialOp D).coeff (n - u + l)))) =
          ∑ j ∈ Finset.range (t + 1),
            ((Ring.choose m j * Ring.choose (m + r - j) (t - j) : ℤ) : A) *
              (a * ((D : A → A)^[j] b * (D : A → A)^[t - j] c)) := by
      have heq :
          (∑ u ∈ Finset.Icc (n - k') (m + r),
            ∑ l ∈ Finset.range ((k' - n + u).toNat + 1),
              ((Ring.choose u l : ℤ) : A) *
                (((single m a : PseudoDifferentialOp D) * single r b).coeff u *
                  (D : A → A)^[l]
                    ((single k' c : PseudoDifferentialOp D).coeff (n - u + l)))) =
          ∑ u ∈ Finset.Icc (n - k') (m + r),
            ((Ring.choose m (m + r - u).toNat * Ring.choose u (u + k' - n).toNat : ℤ) : A) *
              (a * ((D : A → A)^[(m + r - u).toNat] b *
                (D : A → A)^[(u + k' - n).toNat] c)) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hu1 : n - k' ≤ u := (Finset.mem_Icc.mp hu).1
        have hu2 : u ≤ m + r := (Finset.mem_Icc.mp hu).2
        set l0 : ℕ := (u + k' - n).toNat
        have hl0 : l0 ∈ Finset.range ((k' - n + u).toNat + 1) := by
          rw [Finset.mem_range]; omega
        rw [Finset.sum_eq_single l0]
        · have hidx : n - u + (l0 : ℤ) = k' := by omega
          rw [hidx, coeff_single, ite_eq_left rfl, coeff_single_mul_single, ite_eq_left hu2]
          push_cast; ring
        · intro l _ hlne
          have hidx : n - u + (l : ℤ) ≠ k' := by omega
          rw [coeff_single, ite_eq_right hidx, iterate_map_zero', mul_zero, mul_zero]
        · intro hnot; exact absurd hl0 hnot
      rw [heq]
      refine Finset.sum_bij (fun u _ ↦ (m + r - u).toNat) ?_ ?_ ?_ ?_
      · intro u hu
        have hu1 := (Finset.mem_Icc.mp hu).1
        have hu2 := (Finset.mem_Icc.mp hu).2
        rw [Finset.mem_range]; omega
      · intro u₁ hu₁ u₂ hu₂ h
        have hu₁2 := (Finset.mem_Icc.mp hu₁).2
        have hu₂2 := (Finset.mem_Icc.mp hu₂).2
        omega
      · intro j hj
        have hjle : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact ⟨m + r - (j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro u hu
        have hu1 := (Finset.mem_Icc.mp hu).1
        have hu2 := (Finset.mem_Icc.mp hu).2
        have h2 : t - (m + r - u).toNat = (u + k' - n).toNat := by omega
        have hu_eq : m + r - ((m + r - u).toNat : ℤ) = u := by omega
        rw [← h2]
        nth_rw 2 [← hu_eq]
    rw [hL, coeff_mul_eq_sum_of_bounds hP1 h23 n]
    have hR :
        (∑ m' ∈ Finset.Icc (n - (r + k')) m,
          ∑ v ∈ Finset.range ((r + k' - n + m').toNat + 1),
            ((Ring.choose m' v : ℤ) : A) *
              ((single m a : PseudoDifferentialOp D).coeff m' *
                (D : A → A)^[v] (((single r b : PseudoDifferentialOp D) *
                  single k' c).coeff (n - m' + v)))) =
          ∑ v ∈ Finset.range (t + 1),
            ((Ring.choose m v : ℤ) : A) * (a * (D : A → A)^[v]
              (((Ring.choose r (t - v) : ℤ) : A) * (b * (D : A → A)^[t - v] c))) := by
      have hm_mem : m ∈ Finset.Icc (n - (r + k')) m :=
        Finset.mem_Icc.mpr ⟨by omega, le_refl m⟩
      rw [Finset.sum_eq_single m]
      · refine Finset.sum_congr (by congr 1; omega) fun v hv ↦ ?_
        have hvle : v ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
        have hle : n - m + (v : ℤ) ≤ r + k' := by omega
        have hsub : (r + k' - (n - m + (v : ℤ))).toNat = t - v := by omega
        rw [coeff_single, ite_eq_left rfl, coeff_single_mul_single, ite_eq_left hle, hsub]
      · intro m' _ hmne
        refine Finset.sum_eq_zero fun v _ ↦ ?_; simp [hmne]
      · intro hnot; exact absurd hm_mem hnot
    rw [hR]
    have hexp :
        (∑ v ∈ Finset.range (t + 1),
          ((Ring.choose m v : ℤ) : A) * (a * (D : A → A)^[v]
            (((Ring.choose r (t - v) : ℤ) : A) * (b * (D : A → A)^[t - v] c)))) =
        ∑ v ∈ Finset.range (t + 1),
          ∑ ij ∈ Finset.antidiagonal v,
            ((Ring.choose m v * Ring.choose r (t - v) * (v.choose ij.1 : ℤ) : ℤ) : A) *
              (a * ((D : A → A)^[ij.1] b * (D : A → A)^[ij.2 + (t - v)] c)) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hz : ∀ x : A, ((Ring.choose r (t - v) : ℤ) : A) * x = Ring.choose r (t - v) • x :=
        fun x ↦ (zsmul_eq_mul _ _).symm
      simp_rw [hz, iterate_map_zsmul', D.iterate_apply_mul, zsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [← Function.iterate_add_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_mul,
        Int.cast_natCast]
      ring
    rw [hexp]
    have hreidx :
        (∑ v ∈ Finset.range (t + 1),
          ∑ ij ∈ Finset.antidiagonal v,
            ((Ring.choose m v * Ring.choose r (t - v) * (v.choose ij.1 : ℤ) : ℤ) : A) *
              (a * ((D : A → A)^[ij.1] b * (D : A → A)^[ij.2 + (t - v)] c))) =
        ∑ j ∈ Finset.range (t + 1),
          ∑ u ∈ Finset.range (t - j + 1),
            ((Ring.choose m (t - u) * Ring.choose r u * ((t - u).choose j : ℤ) : ℤ) : A) *
              (a * ((D : A → A)^[j] b * (D : A → A)^[t - j] c)) := by
      symm
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨t - p.2, (p.1, t - p.2 - p.1)⟩) ?_ ?_ ?_ ?_
      · rintro ⟨j, u⟩ hju
        simp only [Finset.mem_sigma, Finset.mem_range] at hju ⊢
        exact ⟨by omega, Finset.mem_antidiagonal.mpr (by omega)⟩
      · rintro ⟨j₁, u₁⟩ h₁ ⟨j₂, u₂⟩ h₂ heq
        simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
        have hfst : t - u₁ = t - u₂ := congrArg Sigma.fst heq
        have hjeq : j₁ = j₂ := congrArg (fun x : Σ _ : ℕ, ℕ × ℕ ↦ x.2.1) heq
        have hueq : u₁ = u₂ := by omega
        simp [hjeq, hueq]
      · rintro ⟨v, ⟨j, s⟩⟩ hvs
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hvs
        refine ⟨⟨j, t - v⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · have hv : t - (t - v) = v := by omega
          have hs : v - j = s := by omega
          simp [hv, hs]
      · rintro ⟨j, u⟩ hju
        simp only [Finset.mem_sigma, Finset.mem_range] at hju
        rw [show t - (t - u) = u by omega, show t - u - j + u = t - j by omega]
    rw [hreidx]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_mul]
    congr 1
    have hcoeff :
        (∑ u ∈ Finset.range (t - j + 1),
          (Ring.choose m (t - u) * Ring.choose r u * ((t - u).choose j : ℤ) : ℤ)) =
          Ring.choose m j * Ring.choose (m + r - j) (t - j) := by
      have hterm : ∀ u ∈ Finset.range (t - j + 1),
          Ring.choose m (t - u) * Ring.choose r u * ((t - u).choose j : ℤ) =
            Ring.choose m j * (Ring.choose (m - j) (t - j - u) * Ring.choose r u) := by
        intro u hu
        have hule : u ≤ t - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        have hju : j ≤ t - u := by omega
        have hsm := Ring.choose_smul_choose m hju
        rw [nsmul_eq_mul, show t - u - j = t - j - u by omega] at hsm
        calc
          Ring.choose m (t - u) * Ring.choose r u * ((t - u).choose j : ℤ)
              = (((t - u).choose j : ℤ) * Ring.choose m (t - u)) * Ring.choose r u := by ring
          _ = (Ring.choose m j * Ring.choose (m - j) (t - j - u)) * Ring.choose r u := by rw [hsm]
          _ = Ring.choose m j * (Ring.choose (m - j) (t - j - u) * Ring.choose r u) := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      rw [show m + r - (j : ℤ) = r + (m - j) by ring,
        Ring.add_choose_eq (t - j) (Commute.all r (m - j)),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only
      rw [mul_comm]
    rw [← Int.cast_sum, hcoeff, Int.cast_mul]
  · rw [coeff_mul_eq_zero_of_bounds_lt h12 hP3 (not_le.mp hn),
      coeff_mul_eq_zero_of_bounds_lt hP1 h23 (by omega)]

/-- Unital associative `Ring` instance on `PseudoDifferentialOp D`. -/
instance instRing : Ring (PseudoDifferentialOp D) where
  zero_mul P := by
    obtain ⟨Mp, hP⟩ := P.exists_upperBound
    ext n
    rw [coeff_mul_eq_sum_of_bounds (M := 0) (fun _ _ ↦ rfl) hP n]
    simp
  mul_zero P := by
    obtain ⟨Mp, hP⟩ := P.exists_upperBound
    ext n
    rw [coeff_mul_eq_sum_of_bounds hP (R := 0) (fun _ _ ↦ rfl) n]
    have h0 : ∀ j : ℕ, (D : A → A)^[j] 0 = 0 := fun j ↦ by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, D.map_zero]
    simp [h0]
  left_distrib P Q₁ Q₂ := by
    obtain ⟨Mp, hP⟩ := P.exists_upperBound
    obtain ⟨M₁, h₁⟩ := Q₁.exists_upperBound
    obtain ⟨M₂, h₂⟩ := Q₂.exists_upperBound
    set R := max M₁ M₂
    have hQ₁ : ∀ r, R < r → Q₁.coeff r = 0 := fun r hr ↦ h₁ r (lt_of_le_of_lt (le_max_left _ _) hr)
    have hQ₂ : ∀ r, R < r → Q₂.coeff r = 0 := fun r hr ↦
      h₂ r (lt_of_le_of_lt (le_max_right _ _) hr)
    have hQ₁₂ : ∀ r, R < r → (Q₁ + Q₂).coeff r = 0 := fun r hr ↦ by simp [hQ₁ r hr, hQ₂ r hr]
    have hadd : ∀ (j : ℕ) (a b : A),
        (D : A → A)^[j] (a + b) = (D : A → A)^[j] a + (D : A → A)^[j] b := fun j a b ↦ by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, D.map_add]
    ext n
    rw [coeff_add, coeff_mul_eq_sum_of_bounds hP hQ₁₂ n, coeff_mul_eq_sum_of_bounds hP hQ₁ n,
      coeff_mul_eq_sum_of_bounds hP hQ₂ n, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [coeff_add, hadd, mul_add]
  right_distrib P₁ P₂ Q := by
    obtain ⟨M₁, h₁⟩ := P₁.exists_upperBound
    obtain ⟨M₂, h₂⟩ := P₂.exists_upperBound
    obtain ⟨Mq, hQ⟩ := Q.exists_upperBound
    set M := max M₁ M₂
    have hP₁ : ∀ m, M < m → P₁.coeff m = 0 := fun m hm ↦ h₁ m (lt_of_le_of_lt (le_max_left _ _) hm)
    have hP₂ : ∀ m, M < m → P₂.coeff m = 0 := fun m hm ↦
      h₂ m (lt_of_le_of_lt (le_max_right _ _) hm)
    have hP₁₂ : ∀ m, M < m → (P₁ + P₂).coeff m = 0 := fun m hm ↦ by simp [hP₁ m hm, hP₂ m hm]
    ext n
    rw [coeff_add, coeff_mul_eq_sum_of_bounds hP₁₂ hQ n, coeff_mul_eq_sum_of_bounds hP₁ hQ n,
      coeff_mul_eq_sum_of_bounds hP₂ hQ n, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [coeff_add, add_mul, mul_add]
  one_mul P := by
    obtain ⟨Mp, hMp⟩ := P.exists_upperBound
    ext n
    have h1 : ∀ m, (0 : ℤ) < m → (1 : PseudoDifferentialOp D).coeff m = 0 := fun m hm ↦ by
      simp [ne_of_gt hm]
    set R := max n Mp
    have hP : ∀ r, R < r → P.coeff r = 0 := fun r hr ↦ hMp r (lt_of_le_of_lt (le_max_right _ _) hr)
    rw [coeff_mul_eq_sum_of_bounds h1 hP n]
    have h0 : (0 : ℤ) ∈ Finset.Icc (n - R) 0 := Finset.mem_Icc.mpr ⟨by omega, le_refl 0⟩
    rw [Finset.sum_eq_single 0]
    · have hj0 : 0 ∈ Finset.range ((R - n + 0).toNat + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hjne
        have hch : Ring.choose (0 : ℤ) j = 0 := Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hjne)
        simp [hch]
      · intro hnot; exact absurd hj0 hnot
    · intro m _ hmne; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [coeff_one, hmne]
    · intro hnot; exact absurd h0 hnot
  mul_one P := by
    obtain ⟨Mp, hMp⟩ := P.exists_upperBound
    have h0 : ∀ j : ℕ, (D : A → A)^[j] 0 = 0 := fun j ↦ by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, D.map_zero]
    ext n
    have h1 : ∀ r, (0 : ℤ) < r → (1 : PseudoDifferentialOp D).coeff r = 0 := fun r hr ↦ by
      simp [ne_of_gt hr]
    rw [coeff_mul_eq_sum_of_bounds hMp h1 n]
    simp only [sub_zero]
    by_cases hn : n ≤ Mp
    · have hmem : n ∈ Finset.Icc n Mp := Finset.mem_Icc.mpr ⟨le_refl n, hn⟩
      rw [Finset.sum_eq_single n]
      · have hj0 : 0 ∈ Finset.range ((0 - n + n).toNat + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j hj hjne
          rw [Finset.mem_range] at hj
          omega
        · intro hnot; exact absurd hj0 hnot
      · intro m hm hmne
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hmge : n ≤ m := (Finset.mem_Icc.mp hm).1
        by_cases hmj : n - m + (j : ℤ) = 0
        · have hjpos : 0 < j := by omega
          obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
          have h1z : (D : A → A)^[j' + 1] 1 = 0 := by
            rw [Function.iterate_succ_apply, D.map_one_eq_zero, h0]
          rw [coeff_one, ite_eq_left hmj, hj', h1z, mul_zero, mul_zero]
        · rw [coeff_one, ite_eq_right hmj, h0, mul_zero, mul_zero]
      · intro hnot; exact absurd hmem hnot
    · have hemp : Finset.Icc n Mp = ∅ := by rw [Finset.Icc_eq_empty_iff]; omega
      rw [hemp, Finset.sum_empty, hMp n (not_le.mp hn)]
  mul_assoc P Q S := by
    classical
    obtain ⟨Mp, hP⟩ := P.exists_upperBound
    obtain ⟨Mq, hQ⟩ := Q.exists_upperBound
    obtain ⟨Ms, hS⟩ := S.exists_upperBound
    have h0D : ∀ j : ℕ, (D : A → A)^[j] 0 = 0 := fun j ↦ by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, D.map_zero]
    have h0L : ∀ (X Y : PseudoDifferentialOp D), X = 0 → X * Y = 0 := by
      rintro X Y rfl
      obtain ⟨My, hy⟩ := Y.exists_upperBound
      ext m; rw [coeff_mul_eq_sum_of_bounds (M := 0) (fun _ _ ↦ rfl) hy m]; simp
    have h0R : ∀ (X Y : PseudoDifferentialOp D), Y = 0 → X * Y = 0 := by
      rintro X Y rfl
      obtain ⟨Mx, hx⟩ := X.exists_upperBound
      ext m; rw [coeff_mul_eq_sum_of_bounds hx (R := 0) (fun _ _ ↦ rfl) m]
      simp [h0D]
    have haddL : ∀ (X₁ X₂ Y : PseudoDifferentialOp D), (X₁ + X₂) * Y = X₁ * Y + X₂ * Y := by
      intro X₁ X₂ Y
      obtain ⟨M₁, hX₁⟩ := X₁.exists_upperBound
      obtain ⟨M₂, hX₂⟩ := X₂.exists_upperBound
      obtain ⟨My, hY⟩ := Y.exists_upperBound
      set M := max M₁ M₂
      have hX₁' : ∀ m, M < m → X₁.coeff m = 0 := fun m hm ↦
        hX₁ m (lt_of_le_of_lt (le_max_left _ _) hm)
      have hX₂' : ∀ m, M < m → X₂.coeff m = 0 := fun m hm ↦
        hX₂ m (lt_of_le_of_lt (le_max_right _ _) hm)
      have hX₁₂ : ∀ m, M < m → (X₁ + X₂).coeff m = 0 := fun m hm ↦ by simp [hX₁' m hm, hX₂' m hm]
      ext m
      rw [coeff_add, coeff_mul_eq_sum_of_bounds hX₁₂ hY m, coeff_mul_eq_sum_of_bounds hX₁' hY m,
        coeff_mul_eq_sum_of_bounds hX₂' hY m, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [coeff_add, add_mul, mul_add]
    have haddR : ∀ (X Y₁ Y₂ : PseudoDifferentialOp D), X * (Y₁ + Y₂) = X * Y₁ + X * Y₂ := by
      intro X Y₁ Y₂
      obtain ⟨Mx, hX⟩ := X.exists_upperBound
      obtain ⟨R₁, hY₁⟩ := Y₁.exists_upperBound
      obtain ⟨R₂, hY₂⟩ := Y₂.exists_upperBound
      set R := max R₁ R₂
      have hY₁' : ∀ r, R < r → Y₁.coeff r = 0 := fun r hr ↦
        hY₁ r (lt_of_le_of_lt (le_max_left _ _) hr)
      have hY₂' : ∀ r, R < r → Y₂.coeff r = 0 := fun r hr ↦
        hY₂ r (lt_of_le_of_lt (le_max_right _ _) hr)
      have hY₁₂ : ∀ r, R < r → (Y₁ + Y₂).coeff r = 0 := fun r hr ↦ by simp [hY₁' r hr, hY₂' r hr]
      have hadd : ∀ (j : ℕ) (a b : A),
          (D : A → A)^[j] (a + b) = (D : A → A)^[j] a + (D : A → A)^[j] b := fun j a b ↦ by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            Function.iterate_succ_apply', ih, D.map_add]
      ext m
      rw [coeff_add, coeff_mul_eq_sum_of_bounds hX hY₁₂ m, coeff_mul_eq_sum_of_bounds hX hY₁' m,
        coeff_mul_eq_sum_of_bounds hX hY₂' m, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [coeff_add, hadd, mul_add]
    have hsumL : ∀ (s : Finset ℤ) (f : ℤ → PseudoDifferentialOp D)
        (Y : PseudoDifferentialOp D), (∑ i ∈ s, f i) * Y = ∑ i ∈ s, f i * Y := by
      intro s f Y
      induction s using Finset.induction_on with
      | empty => simp [h0L]
      | insert a s ha ih => simp [Finset.sum_insert ha, haddL, ih]
    have hsumR : ∀ (X : PseudoDifferentialOp D) (s : Finset ℤ)
        (f : ℤ → PseudoDifferentialOp D), X * (∑ i ∈ s, f i) = ∑ i ∈ s, X * f i := by
      intro X s f
      induction s using Finset.induction_on with
      | empty => simp [h0R]
      | insert a s ha ih => simp [Finset.sum_insert ha, haddR, ih]
    ext n
    set P₁ : PseudoDifferentialOp D := ∑ m ∈ Finset.Icc (n - Mq - Ms) Mp, single m (P.coeff m)
    set P₂ : PseudoDifferentialOp D := P - P₁
    set Q₁ : PseudoDifferentialOp D := ∑ r ∈ Finset.Icc (n - Mp - Ms) Mq, single r (Q.coeff r)
    set Q₂ : PseudoDifferentialOp D := Q - Q₁
    set S₁ : PseudoDifferentialOp D := ∑ k' ∈ Finset.Icc (n - Mp - Mq) Ms, single k' (S.coeff k')
    set S₂ : PseudoDifferentialOp D := S - S₁
    have hP₁ : ∀ m, Mp < m → P₁.coeff m = 0 := fun m hm ↦ by
      simp only [P₁, coeff_sum, coeff_single, Finset.sum_ite_eq, Finset.mem_Icc]
      exact ite_eq_right fun h ↦ not_le_of_gt hm h.2
    have hP₂ : ∀ m, (n - Mq - Ms) - 1 < m → P₂.coeff m = 0 := fun m hm ↦ by
      simp only [P₂, P₁, coeff_sub, coeff_sum, coeff_single, Finset.sum_ite_eq, Finset.mem_Icc]
      by_cases hM : m ≤ Mp
      · simp [show n - Mq - Ms ≤ m ∧ m ≤ Mp from ⟨by omega, hM⟩]
      · rw [ite_eq_right (fun h ↦ hM h.2), sub_zero]
        exact hP m (not_le.mp hM)
    have hQ₁ : ∀ r, Mq < r → Q₁.coeff r = 0 := fun r hr ↦ by
      simp only [Q₁, coeff_sum, coeff_single, Finset.sum_ite_eq, Finset.mem_Icc]
      exact ite_eq_right fun h ↦ not_le_of_gt hr h.2
    have hQ₂ : ∀ r, (n - Mp - Ms) - 1 < r → Q₂.coeff r = 0 := fun r hr ↦ by
      simp only [Q₂, Q₁, coeff_sub, coeff_sum, coeff_single, Finset.sum_ite_eq, Finset.mem_Icc]
      by_cases hM : r ≤ Mq
      · simp [show n - Mp - Ms ≤ r ∧ r ≤ Mq from ⟨by omega, hM⟩]
      · rw [ite_eq_right (fun h ↦ hM h.2), sub_zero]
        exact hQ r (not_le.mp hM)
    have hS₁ : ∀ k', Ms < k' → S₁.coeff k' = 0 := fun k' hk ↦ by
      simp only [S₁, coeff_sum, coeff_single, Finset.sum_ite_eq, Finset.mem_Icc]
      exact ite_eq_right fun h ↦ not_le_of_gt hk h.2
    have hS₂ : ∀ k', (n - Mp - Mq) - 1 < k' → S₂.coeff k' = 0 := fun k' hk ↦ by
      simp only [S₂, S₁, coeff_sub, coeff_sum, coeff_single, Finset.sum_ite_eq, Finset.mem_Icc]
      by_cases hM : k' ≤ Ms
      · simp [show n - Mp - Mq ≤ k' ∧ k' ≤ Ms from ⟨by omega, hM⟩]
      · rw [ite_eq_right (fun h ↦ hM h.2), sub_zero]
        exact hS k' (not_le.mp hM)
    have hP_eq : P = P₁ + P₂ := by simp [P₂]
    have hQ_eq : Q = Q₁ + Q₂ := by simp [Q₂]
    have hS_eq : S = S₁ + S₂ := by simp [S₂]
    have hfin : (P₁ * Q₁) * S₁ = P₁ * (Q₁ * S₁) := by
      calc
        (P₁ * Q₁) * S₁
            = (∑ m ∈ Finset.Icc (n - Mq - Ms) Mp,
                ∑ r ∈ Finset.Icc (n - Mp - Ms) Mq, single m (P.coeff m) * single r (Q.coeff r)) *
              ∑ k' ∈ Finset.Icc (n - Mp - Mq) Ms, single k' (S.coeff k') := by
                dsimp only [P₁, Q₁, S₁]
                rw [hsumL]
                congr 1
                refine Finset.sum_congr rfl fun m _ ↦ hsumR _ _ _
        _ = ∑ m ∈ Finset.Icc (n - Mq - Ms) Mp,
              ∑ r ∈ Finset.Icc (n - Mp - Ms) Mq,
                ∑ k' ∈ Finset.Icc (n - Mp - Mq) Ms,
                  (single m (P.coeff m) * single r (Q.coeff r)) * single k' (S.coeff k') := by
              rw [hsumL]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [hsumL]
              refine Finset.sum_congr rfl fun r _ ↦ hsumR _ _ _
        _ = ∑ m ∈ Finset.Icc (n - Mq - Ms) Mp,
              ∑ r ∈ Finset.Icc (n - Mp - Ms) Mq,
                ∑ k' ∈ Finset.Icc (n - Mp - Mq) Ms,
                  single m (P.coeff m) * (single r (Q.coeff r) * single k' (S.coeff k')) := by
              refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦
                Finset.sum_congr rfl fun k' _ ↦
                  single_mul_single_assoc m r k' (P.coeff m) (Q.coeff r) (S.coeff k')
        _ = P₁ * (Q₁ * S₁) := by
              symm
              dsimp only [P₁, Q₁, S₁]
              rw [hsumL]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [hsumL, hsumR]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [hsumR (single r (Q.coeff r)), hsumR (single m (P.coeff m))]
    have hL_p2 : ((P₂ * Q) * S).coeff n = 0 :=
      coeff_mul_eq_zero_of_bounds_lt
        (fun u hu ↦ coeff_mul_eq_zero_of_bounds_lt hP₂ hQ hu) hS (by omega)
    have hL_q2 : ((P₁ * Q₂) * S).coeff n = 0 :=
      coeff_mul_eq_zero_of_bounds_lt
        (fun u hu ↦ coeff_mul_eq_zero_of_bounds_lt hP₁ hQ₂ hu) hS (by omega)
    have hL_s2 : ((P₁ * Q₁) * S₂).coeff n = 0 :=
      coeff_mul_eq_zero_of_bounds_lt
        (fun u hu ↦ coeff_mul_eq_zero_of_bounds_lt hP₁ hQ₁ hu) hS₂ (by omega)
    have hR_p2 : (P₂ * (Q * S)).coeff n = 0 :=
      coeff_mul_eq_zero_of_bounds_lt hP₂
        (fun u hu ↦ coeff_mul_eq_zero_of_bounds_lt hQ hS hu) (by omega)
    have hR_q2 : (P₁ * (Q₂ * S)).coeff n = 0 :=
      coeff_mul_eq_zero_of_bounds_lt hP₁
        (fun u hu ↦ coeff_mul_eq_zero_of_bounds_lt hQ₂ hS hu) (by omega)
    have hR_s2 : (P₁ * (Q₁ * S₂)).coeff n = 0 :=
      coeff_mul_eq_zero_of_bounds_lt hP₁
        (fun u hu ↦ coeff_mul_eq_zero_of_bounds_lt hQ₁ hS₂ hu) (by omega)
    have hL : ((P * Q) * S).coeff n = ((P₁ * Q₁) * S₁).coeff n := by
      conv_lhs => rw [hP_eq, haddL, haddL, coeff_add, hL_p2, add_zero,
        hQ_eq, haddR, haddL, coeff_add, hL_q2, add_zero,
        hS_eq, haddR, coeff_add, hL_s2, add_zero]
    have hR : (P * (Q * S)).coeff n = (P₁ * (Q₁ * S₁)).coeff n := by
      conv_lhs => rw [hP_eq, haddL, coeff_add, hR_p2, add_zero,
        hQ_eq, haddL, haddR, coeff_add, hR_q2, add_zero,
        hS_eq, haddR, haddR, coeff_add, hR_s2, add_zero]
    rw [hL, hR, hfin]

/-- Canonical ring embedding `A →+* PseudoDifferentialOp D` sending `a` to `a * D^0`. -/
def C : A →+* PseudoDifferentialOp D where
  toFun a := single 0 a
  map_one' := rfl
  map_mul' a b := by
    ext n
    rw [coeff_single_mul_single, add_zero]
    split_ifs with hn
    · obtain h0 | hlt := eq_or_lt_of_le hn
      · subst h0; simp
      · have hpos : 0 < (0 - n).toNat := by omega
        have hch : Ring.choose (0 : ℤ) (0 - n).toNat = 0 := Ring.choose_zero_pos ℤ hpos
        rw [coeff_single, ite_eq_right (ne_of_lt hlt), hch]
        simp
    · simp [ne_of_gt (not_le.mp hn)]
  map_zero' := single_zero 0
  map_add' := single_add 0

/-- Definitional formula for `PseudoDifferentialOp.C`. -/
theorem C_def (a : A) : (C a : PseudoDifferentialOp D) = single 0 a := rfl

@[simp, grind =]
theorem coeff_C (a : A) (n : ℤ) :
    (C a : PseudoDifferentialOp D).coeff n = if n = 0 then a else 0 := rfl

/-- Injectivity of the scalar ring homomorphism `C : A →+* PseudoDifferentialOp D`. -/
theorem C_injective : Function.Injective (C : A →+* PseudoDifferentialOp D) := fun a b h ↦ by
  have := congrArg (fun P : PseudoDifferentialOp D ↦ P.coeff 0) h
  simpa using this

@[simp]
theorem C_inj {a b : A} : (C a : PseudoDifferentialOp D) = C b ↔ a = b :=
  C_injective.eq_iff

/-- Left multiplication of `single m b` by a scalar `C a`. -/
@[simp]
theorem C_mul_single (a : A) (m : ℤ) (b : A) :
    (C a : PseudoDifferentialOp D) * single m b = single m (a * b) := by
  ext n
  rw [C_def, coeff_single_mul_single, zero_add]
  split_ifs with hn
  · obtain h0 | hlt := eq_or_lt_of_le hn
    · subst h0; simp
    · have hpos : 0 < (m - n).toNat := by omega
      have hch : Ring.choose (0 : ℤ) (m - n).toNat = 0 := Ring.choose_zero_pos ℤ hpos
      rw [coeff_single, ite_eq_right (ne_of_lt hlt), hch]
      simp
  · simp [ne_of_gt (not_le.mp hn)]

/-- Left multiplication by `C a` agrees with scalar action `a • P`. -/
theorem C_mul_apply (a : A) (P : PseudoDifferentialOp D) :
    (C a : PseudoDifferentialOp D) * P = a • P := by
  ext n
  have hC : ∀ m, (0 : ℤ) < m → (C a : PseudoDifferentialOp D).coeff m = 0 := fun m hm ↦ by
    rw [coeff_C, ite_eq_right (ne_of_gt hm)]
  obtain ⟨Mp, hMp⟩ := P.exists_upperBound
  set R := max n Mp
  have hP : ∀ r, R < r → P.coeff r = 0 := fun r hr ↦ hMp r (lt_of_le_of_lt (le_max_right _ _) hr)
  rw [coeff_mul_eq_sum_of_bounds hC hP n]
  have h0 : (0 : ℤ) ∈ Finset.Icc (n - R) 0 := Finset.mem_Icc.mpr ⟨by omega, le_refl 0⟩
  rw [Finset.sum_eq_single 0]
  · have hj0 : 0 ∈ Finset.range ((R - n + 0).toNat + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 0]
    · simp [smul_eq_mul]
    · intro j _ hjne
      have hch : Ring.choose (0 : ℤ) j = 0 := Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hjne)
      rw [hch]; simp
    · intro hnot; exact absurd hj0 hnot
  · intro m _ hmne; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [coeff_C, hmne]
  · intro hnot; exact absurd h0 hnot

/-- Coefficients of `C a * P` scale pointwise by `a`. -/
@[simp, grind =]
theorem coeff_C_mul (a : A) (P : PseudoDifferentialOp D) (n : ℤ) :
    (C a * P).coeff n = a * P.coeff n := by
  rw [C_mul_apply, coeff_smul, smul_eq_mul]

/-- `Algebra k` structure on `PseudoDifferentialOp D` via `C.comp (algebraMap k A)`. -/
instance instAlgebra : Algebra k (PseudoDifferentialOp D) where
  algebraMap := C.comp (algebraMap k A)
  commutes' c P := by
    simp only [RingHom.coe_comp, Function.comp_apply]
    obtain ⟨Mp, hMp⟩ := P.exists_upperBound
    have hC : ∀ r, (0 : ℤ) < r → (C (algebraMap k A c) : PseudoDifferentialOp D).coeff r = 0 :=
      fun r hr ↦ by rw [coeff_C, ite_eq_right (ne_of_gt hr)]
    have h0 : ∀ j : ℕ, (D : A → A)^[j] 0 = 0 := fun j ↦ by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, D.map_zero]
    ext n
    rw [coeff_C_mul, coeff_mul_eq_sum_of_bounds hMp hC n]
    simp only [sub_zero]
    by_cases hn : n ≤ Mp
    · have hmem : n ∈ Finset.Icc n Mp := Finset.mem_Icc.mpr ⟨le_refl n, hn⟩
      rw [Finset.sum_eq_single n]
      · have hj0 : 0 ∈ Finset.range ((0 - n + n).toNat + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single 0]
        · simp [mul_comm]
        · intro j hj hjne
          rw [Finset.mem_range] at hj
          omega
        · intro hnot; exact absurd hj0 hnot
      · intro m hm hmne
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hmge : n ≤ m := (Finset.mem_Icc.mp hm).1
        by_cases hmj : n - m + (j : ℤ) = 0
        · have hjpos : 0 < j := by omega
          obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
          have hcj : (D : A → A)^[j' + 1] (algebraMap k A c) = 0 := by
            rw [Function.iterate_succ_apply, D.map_algebraMap, h0]
          rw [coeff_C, ite_eq_left hmj, hj', hcj, mul_zero, mul_zero]
        · rw [coeff_C, ite_eq_right hmj, h0, mul_zero, mul_zero]
      · intro hnot; exact absurd hmem hnot
    · have hemp : Finset.Icc n Mp = ∅ := by rw [Finset.Icc_eq_empty_iff]; omega
      rw [hemp, Finset.sum_empty, hMp n (not_le.mp hn), mul_zero]
  smul_def' c P := by
    simp only [RingHom.coe_comp, Function.comp_apply, C_mul_apply]
    ext n
    rw [coeff_smul, coeff_smul, algebraMap_smul]

@[simp]
theorem algebraMap_apply (c : k) :
    algebraMap k (PseudoDifferentialOp D) c = C (algebraMap k A c) := rfl

/-! ### The operator `D` and integer powers `D^m` -/

/-- Fundamental derivation operator $\mathrm{D} = 1 \cdot \mathrm{D}^1 \in A((\mathrm{D}^{-1}))$. -/
def derivOp (D : Derivation k A A) : PseudoDifferentialOp D := single 1 1

/-- Definitional formula for `PseudoDifferentialOp.derivOp`. -/
theorem derivOp_def : derivOp D = single 1 1 := rfl

@[simp, grind =]
theorem coeff_derivOp (n : ℤ) :
    (derivOp D).coeff n = if n = 1 then 1 else 0 := rfl

/-- Integer powers $\mathrm{D}^m = 1 \cdot \mathrm{D}^m$ for `m : ℤ`. -/
def derivPow (D : Derivation k A A) (m : ℤ) : PseudoDifferentialOp D := single m 1

/-- Definitional formula for `PseudoDifferentialOp.derivPow`. -/
theorem derivPow_def (m : ℤ) : derivPow D m = single m 1 := rfl

@[simp, grind =]
theorem coeff_derivPow (m n : ℤ) :
    (derivPow D m).coeff n = if n = m then 1 else 0 := rfl

@[simp]
theorem derivPow_zero : derivPow D 0 = 1 := rfl

@[simp]
theorem derivPow_one : derivPow D 1 = derivOp D := rfl

/-- Multiplicative law `derivPow D (m + r) = derivPow D m * derivPow D r`. -/
@[simp]
theorem derivPow_add (m r : ℤ) : derivPow D (m + r) = derivPow D m * derivPow D r := by
  ext n
  rw [derivPow_def, derivPow_def, derivPow_def, coeff_single_mul_single, coeff_single]
  by_cases h1 : n = m + r
  · subst h1; simp
  · by_cases h2 : n ≤ m + r
    · have hpos : 0 < (m + r - n).toNat := by omega
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      simp [h1, h2, hj, iterate_succ_map_one']
    · simp [h1, h2]

/-- Nonnegative integer powers `derivPow D (n : ℤ)` equal `(derivOp D) ^ n`. -/
theorem derivPow_natCast (n : ℕ) : derivPow D (n : ℤ) = derivOp D ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, derivPow_add, pow_succ, ih, derivPow_one]

/-- Left inverse identity `derivPow D (-m) * derivPow D m = 1`. -/
theorem derivPow_neg_mul (m : ℤ) : derivPow D (-m) * derivPow D m = 1 := by
  rw [← derivPow_add, neg_add_cancel, derivPow_zero]

/-- Right inverse identity `derivPow D m * derivPow D (-m) = 1`. -/
theorem derivPow_mul_neg (m : ℤ) : derivPow D m * derivPow D (-m) = 1 := by
  rw [← derivPow_add, add_neg_cancel, derivPow_zero]

/-- Unit witness for `derivOp D` with inverse `derivPow D (-1)`. -/
def derivOpUnit (D : Derivation k A A) : (PseudoDifferentialOp D)ˣ where
  val := derivOp D
  inv := derivPow D (-1)
  val_inv := by rw [← derivPow_one, derivPow_mul_neg]
  inv_val := by rw [← derivPow_one, derivPow_neg_mul]

/-- The derivation operator `derivOp D` is a unit in `PseudoDifferentialOp D`. -/
theorem isUnit_derivOp : IsUnit (derivOp D) := ⟨derivOpUnit D, rfl⟩

/-- Every integer power `derivPow D m` is a unit in `PseudoDifferentialOp D`. -/
theorem isUnit_derivPow (m : ℤ) : IsUnit (derivPow D m) :=
  ⟨⟨derivPow D m, derivPow D (-m), derivPow_mul_neg m, derivPow_neg_mul m⟩, rfl⟩

/-- Monomial factorization `single m a = C a * derivPow D m`. -/
theorem single_eq_C_mul_derivPow (m : ℤ) (a : A) :
    (single m a : PseudoDifferentialOp D) = C a * derivPow D m := by
  rw [derivPow_def, C_mul_single, mul_one]

/-- Fundamental Leibniz commutator identity $\mathrm{D} \cdot a = a \mathrm{D} + D(a)$ in
`PseudoDifferentialOp D`. -/
theorem derivOp_mul_C (a : A) :
    derivOp D * C a = C a * derivOp D + C (D a) := by
  ext n
  rw [derivOp_def, C_def, coeff_add, coeff_single_mul_single, coeff_single_mul_single, coeff_C]
  by_cases hn1 : n = 1
  · subst hn1; simp
  · by_cases hn0 : n = 0
    · subst hn0; simp
    · by_cases hle : n ≤ 1
      · have hpos : 0 < (1 - n).toNat := by omega
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        have hgt1 : 1 < (1 + 0 - n).toNat := by omega
        have hch : Ring.choose (1 : ℤ) (1 + 0 - n).toNat = 0 := by
          have hNat := Ring.choose_natCast (R := ℤ) 1 (1 + 0 - n).toNat
          rw [Nat.cast_one, Nat.choose_eq_zero_of_lt hgt1, Nat.cast_zero] at hNat
          exact hNat
        have h01 : n ≤ 0 + 1 := by omega
        have h10 : n ≤ 1 + 0 := by omega
        rw [ite_eq_left h10, ite_eq_left h01, ite_eq_right hn0, hch, Int.cast_zero, zero_mul,
          zero_add, add_zero, hj, iterate_succ_map_one', mul_zero, mul_zero]
      · have hnot01 : ¬ n ≤ 0 + 1 := by omega
        have hnot10 : ¬ n ≤ 1 + 0 := by omega
        rw [ite_eq_right hnot10, ite_eq_right hnot01, ite_eq_right hn0, add_zero]

/-- Commutator `[derivOp D, C a] = C (D a)`. -/
theorem commutator_derivOp_C (a : A) :
    derivOp D * C a - C a * derivOp D = C (D a) := by
  rw [derivOp_mul_C, add_sub_cancel_left]

/-- Exact coefficient expansion of `derivPow D m * C a`. -/
theorem coeff_derivPow_mul_C (m : ℤ) (a : A) (n : ℤ) :
    (derivPow D m * C a).coeff n =
      if n ≤ m then ((Ring.choose m (m - n).toNat : ℤ) : A) * (D : A → A)^[(m - n).toNat] a
      else 0 := by
  rw [derivPow_def, C_def, coeff_single_mul_single, add_zero, one_mul]

/-- Exact coefficient expansion of `P * derivPow D m` (pure index shift). -/
@[simp, grind =]
theorem coeff_mul_derivPow (P : PseudoDifferentialOp D) (m n : ℤ) :
    (P * derivPow D m).coeff n = P.coeff (n - m) := by
  obtain ⟨Mp, hMp⟩ := P.exists_upperBound
  have hm : ∀ r, m < r → (derivPow D m).coeff r = 0 := fun r hr ↦ by simp [ne_of_gt hr]
  rw [coeff_mul_eq_sum_of_bounds hMp hm n]
  by_cases hle : n - m ≤ Mp
  · have hmem : n - m ∈ Finset.Icc (n - m) Mp := Finset.mem_Icc.mpr ⟨le_refl _, hle⟩
    rw [Finset.sum_eq_single (n - m)]
    · have hj0 : 0 ∈ Finset.range ((m - n + (n - m)).toNat + 1) :=
        Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j hj hjne
        rw [Finset.mem_range] at hj
        omega
      · intro hnot; exact absurd hj0 hnot
    · intro k hk hkne
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hkge : n - m ≤ k := (Finset.mem_Icc.mp hk).1
      by_cases hkj : n - k + (j : ℤ) = m
      · have hjpos : 0 < j := by omega
        obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hjpos.ne'
        rw [coeff_derivPow, ite_eq_left hkj, hj', iterate_succ_map_one', mul_zero, mul_zero]
      · rw [coeff_derivPow, ite_eq_right hkj, iterate_map_zero', mul_zero, mul_zero]
    · intro hnot; exact absurd hmem hnot
  · have hemp : Finset.Icc (n - m) Mp = ∅ := by rw [Finset.Icc_eq_empty_iff]; omega
    rw [hemp, Finset.sum_empty, hMp _ (not_le.mp hle)]

/-- Exact coefficient expansion of `derivPow D m * P` using any upper bound `M` for `P`. -/
theorem coeff_derivPow_mul (m : ℤ) {P : PseudoDifferentialOp D} {M : ℤ}
    (hM : ∀ r, M < r → P.coeff r = 0) (n : ℤ) :
    (derivPow D m * P).coeff n =
      ∑ j ∈ Finset.range ((M - n + m).toNat + 1),
        ((Ring.choose m j : ℤ) : A) * (D : A → A)^[j] (P.coeff (n - m + j)) := by
  have hm : ∀ m', m < m' → (derivPow D m).coeff m' = 0 := fun m' hm' ↦ by
    simp [ne_of_gt hm']
  rw [coeff_mul_eq_sum_of_bounds hm hM n]
  by_cases hle : n - M ≤ m
  · have hmem : m ∈ Finset.Icc (n - M) m := Finset.mem_Icc.mpr ⟨hle, le_refl m⟩
    rw [Finset.sum_eq_single m]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; simp
    · intro m' _ hmne; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [hmne]
    · intro hnot; exact absurd hmem hnot
  · have hemp : Finset.Icc (n - M) m = ∅ := by rw [Finset.Icc_eq_empty_iff]; omega
    have h0 : (M - n + m).toNat = 0 := by omega
    rw [hemp, Finset.sum_empty, h0, Finset.range_one, Finset.sum_singleton]
    rw [hM _ (by omega), iterate_map_zero', mul_zero]

end Ring

end PseudoDifferentialOp

end Derivation

end
