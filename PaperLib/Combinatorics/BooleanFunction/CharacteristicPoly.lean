module

public import Mathlib.Algebra.MvPolynomial.Degrees

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Positivity

/-!
# Integer Characteristic Polynomials of Boolean Functions

This module develops multilinear integer polynomial representations of Boolean functions
`φ : (ι → Bool) → Bool` on finite hypercubes under standard Lean axioms via Möbius inversion over
`Finset ι`:

- integer bit encoding (`PaperLib.BooleanFunction.boolToInt`) and squarefree multilinearity
  (`PaperLib.BooleanFunction.IsMultilinearIntPoly`);
- Möbius-inversion characteristic coefficients (`PaperLib.BooleanFunction.charPolyCoeff`),
  characteristic polynomials (`PaperLib.BooleanFunction.charPoly`), and characteristic degree
  (`PaperLib.BooleanFunction.charDeg`);
- exact `{0, 1}`-cube evaluation, multilinear uniqueness, supremum degree formulas, Boolean
  negation identities (`PaperLib.BooleanFunction.charPoly_not`,
  `PaperLib.BooleanFunction.charDeg_not`), variable-substitution degree monotonicity
  (`PaperLib.BooleanFunction.charDeg_comp_le`), and the exponential coefficient bound
  `|c_S(φ)| ≤ 2 ^ deg_ℤ(φ)` (`PaperLib.BooleanFunction.abs_charPolyCoeff_le_two_pow_charDeg`);
- zero-pinning minimal-monomial degree reduction
  (`PaperLib.BooleanFunction.exists_pinZero_restrict_charDeg_eq`) and pure two-variable
  identification for degree-`2` Boolean functions
  (`PaperLib.BooleanFunction.exists_twoVarId_of_charDeg_eq_two`).

## Main definitions

- `PaperLib.BooleanFunction.boolToInt`: canonical integer bit encoding (`true ↦ 1`, `false ↦ 0`).
- `PaperLib.BooleanFunction.IsMultilinearIntPoly`: squarefree multivariate integer polynomials.
- `PaperLib.BooleanFunction.charPolyCoeff`: Möbius-inversion characteristic coefficients `c_S(φ)`.
- `PaperLib.BooleanFunction.charPoly`: integer characteristic polynomial `χ_φ ∈ ℤ[X_i : i ∈ ι]`.
- `PaperLib.BooleanFunction.charDeg`: characteristic degree `deg_ℤ(φ) = (charPoly φ).totalDegree`.

## Main results

- `PaperLib.BooleanFunction.coeff_charPoly`, `PaperLib.BooleanFunction.eval_charPoly`,
  `PaperLib.BooleanFunction.eq_of_isMultilinearIntPoly_of_eval_eq`,
  `PaperLib.BooleanFunction.charPoly_eq_of_isMultilinearIntPoly_of_eval_eq`.
- `PaperLib.BooleanFunction.charDeg_eq_sup`, `PaperLib.BooleanFunction.charPoly_not`,
  `PaperLib.BooleanFunction.charDeg_not`, `PaperLib.BooleanFunction.charPoly_comp_eq`,
  `PaperLib.BooleanFunction.charDeg_comp_le`.
- `PaperLib.BooleanFunction.abs_charPolyCoeff_le_two_pow_charDeg`,
  `PaperLib.BooleanFunction.exists_pinZero_restrict_charDeg_eq`,
  `PaperLib.BooleanFunction.exists_twoVarId_of_charDeg_eq_two`.

## References

- Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
  ISBN 978-1-107-03832-5.
- Noam Nisan and Mario Szegedy, "On the degree of Boolean functions as real polynomials",
  *Computational Complexity* 4 (1994), 301–313, doi:10.1007/BF01263419.
-/

public section

namespace PaperLib

namespace BooleanFunction

/-! ### Boolean-to-Integer Encoding, Multilinearity, and Characteristic Polynomials -/

section BasicCharacteristicPoly

/-- Canonical integer bit encoding sending `true` to `1` and `false` to `0`. -/
@[expose] def boolToInt (b : Bool) : ℤ := if b then 1 else 0

@[simp, grind =] lemma boolToInt_true : boolToInt true = 1 := by rfl

@[simp, grind =] lemma boolToInt_false : boolToInt false = 0 := by rfl

/-- Negation under `boolToInt` corresponds to `1 - boolToInt b`. -/
@[simp, grind =] lemma boolToInt_not (b : Bool) : boolToInt (!b) = 1 - boolToInt b := by
  cases b <;> decide

/-- Conjunction under `boolToInt` corresponds to multiplication. -/
lemma boolToInt_and (a b : Bool) : boolToInt (a && b) = boolToInt a * boolToInt b := by
  cases a <;> cases b <;> decide

/-- Disjunction under `boolToInt` corresponds to `a + b - a * b`. -/
lemma boolToInt_or (a b : Bool) :
    boolToInt (a || b) = boolToInt a + boolToInt b - boolToInt a * boolToInt b := by
  cases a <;> cases b <;> decide

/-- Exclusive-or under `boolToInt` corresponds to `a + b - 2 * a * b`. -/
lemma boolToInt_xor (a b : Bool) :
    boolToInt (a ^^ b) = boolToInt a + boolToInt b - 2 * boolToInt a * boolToInt b := by
  cases a <;> cases b <;> decide

/-- `boolToInt b` is always nonnegative. -/
lemma boolToInt_nonneg (b : Bool) : 0 ≤ boolToInt b := by
  cases b <;> decide

/-- `boolToInt b` is bounded above by `1`. -/
lemma boolToInt_le_one (b : Bool) : boolToInt b ≤ 1 := by
  cases b <;> decide

/-- `boolToInt b` is idempotent under squaring. -/
@[simp] lemma boolToInt_sq (b : Bool) : boolToInt b ^ 2 = boolToInt b := by
  cases b <;> decide

/-- Positive natural powers of `boolToInt b` equal `boolToInt b`. -/
lemma boolToInt_pow_eq_self (b : Bool) {e : ℕ} (he : e ≠ 0) :
    boolToInt b ^ e = boolToInt b := by
  cases b <;> simp [he]

/-- `boolToInt` is injective. -/
lemma boolToInt_inj : Function.Injective boolToInt := fun a b h ↦ by
  cases a <;> cases b <;> simp_all

@[simp, grind =] lemma boolToInt_eq_one_iff (b : Bool) : boolToInt b = 1 ↔ b = true := by
  cases b <;> decide

@[simp, grind =] lemma boolToInt_eq_zero_iff (b : Bool) : boolToInt b = 0 ↔ b = false := by
  cases b <;> decide

/-- A multivariate integer polynomial `p : MvPolynomial ι ℤ` is multilinear if every variable has
exponent at most `1` in every monomial in `p.support`. -/
def IsMultilinearIntPoly {ι : Type*} (p : MvPolynomial ι ℤ) : Prop :=
  ∀ m ∈ p.support, ∀ i : ι, m i ≤ 1

/-- Membership characterization of `IsMultilinearIntPoly`. -/
lemma isMultilinearIntPoly_iff {ι : Type*} (p : MvPolynomial ι ℤ) :
    IsMultilinearIntPoly p ↔ ∀ m ∈ p.support, ∀ i : ι, m i ≤ 1 := by rfl

/-- The zero polynomial is multilinear. -/
lemma IsMultilinearIntPoly.zero {ι : Type*} :
    IsMultilinearIntPoly (0 : MvPolynomial ι ℤ) := fun _ hm ↦ by
  simp at hm

/-- Constant integer polynomials are multilinear. -/
lemma IsMultilinearIntPoly.C {ι : Type*} (c : ℤ) :
    IsMultilinearIntPoly (MvPolynomial.C c : MvPolynomial ι ℤ) := by
  classical
  intro m hm i
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with h
  · subst h; simp
  · exact absurd rfl hm

/-- The constant polynomial `1` is multilinear. -/
lemma IsMultilinearIntPoly.one {ι : Type*} :
    IsMultilinearIntPoly (1 : MvPolynomial ι ℤ) := by
  simpa using IsMultilinearIntPoly.C (ι := ι) 1

/-- Multilinear integer polynomials are closed under addition. -/
lemma IsMultilinearIntPoly.add {ι : Type*} {p q : MvPolynomial ι ℤ}
    (hp : IsMultilinearIntPoly p) (hq : IsMultilinearIntPoly q) :
    IsMultilinearIntPoly (p + q) := by
  classical
  intro m hm i
  exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hp m · i) (hq m · i)

/-- Multilinear integer polynomials are closed under negation. -/
lemma IsMultilinearIntPoly.neg {ι : Type*} {p : MvPolynomial ι ℤ}
    (hp : IsMultilinearIntPoly p) : IsMultilinearIntPoly (-p) := fun m hm i ↦
  hp m (MvPolynomial.support_neg (p := p) ▸ hm) i

/-- Multilinear integer polynomials are closed under subtraction. -/
lemma IsMultilinearIntPoly.sub {ι : Type*} {p q : MvPolynomial ι ℤ}
    (hp : IsMultilinearIntPoly p) (hq : IsMultilinearIntPoly q) :
    IsMultilinearIntPoly (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

/-- Multilinear integer polynomials are closed under scalar multiplication by `MvPolynomial.C c`. -/
lemma IsMultilinearIntPoly.C_mul {ι : Type*} (c : ℤ) {p : MvPolynomial ι ℤ}
    (hp : IsMultilinearIntPoly p) : IsMultilinearIntPoly (MvPolynomial.C c * p) := fun m hm i ↦
  hp m (MvPolynomial.support_smul (MvPolynomial.smul_eq_C_mul p c ▸ hm)) i

/-- Multilinear integer polynomials are closed under finite sums. -/
lemma IsMultilinearIntPoly.sum {ι α : Type*} (s : Finset α)
    (f : α → MvPolynomial ι ℤ) (hf : ∀ a ∈ s, IsMultilinearIntPoly (f a)) :
    IsMultilinearIntPoly (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact IsMultilinearIntPoly.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Expressing a squarefree product of indeterminates as a single indicator monomial. -/
lemma prod_X_eq_monomial_indicator {ι : Type*} (S : Finset ι) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial ι ℤ)) =
      MvPolynomial.monomial (Finsupp.indicator S (fun _ _ ↦ 1)) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : Finsupp.indicator (∅ : Finset ι) (fun _ _ ↦ 1) = 0 := by
      ext i
      rw [Finsupp.indicator_of_notMem (Finset.notMem_empty i), Finsupp.zero_apply]
    rw [Finset.prod_empty, h0, MvPolynomial.monomial_zero', MvPolynomial.C_1]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    refine congrArg (fun d ↦ MvPolynomial.monomial d (1 : ℤ)) (Finsupp.ext fun i ↦ ?_)
    rw [Finsupp.add_apply]
    by_cases hia : i = a
    · subst hia
      rw [Finsupp.indicator_of_mem (Finset.mem_insert_self i S),
        Finsupp.indicator_of_notMem ha, Finsupp.single_eq_same, add_zero]
    · by_cases hiS : i ∈ S
      · rw [Finsupp.indicator_of_mem (Finset.mem_insert_of_mem hiS),
          Finsupp.indicator_of_mem hiS, Finsupp.single_eq_of_ne hia, zero_add]
      · rw [Finsupp.indicator_of_notMem (fun h ↦ (Finset.mem_insert.mp h).elim hia hiS),
          Finsupp.indicator_of_notMem hiS, Finsupp.single_eq_of_ne hia, zero_add]

/-- Every squarefree product of indeterminates over a `Finset` is multilinear. -/
lemma IsMultilinearIntPoly.prod_X {ι : Type*} (S : Finset ι) :
    IsMultilinearIntPoly (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial ι ℤ)) := by
  classical
  rw [prod_X_eq_monomial_indicator]
  intro m hm i
  have hmeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst hmeq
  simp only [Finsupp.indicator_apply]
  split_ifs <;> decide

/-- Every single indeterminate `MvPolynomial.X i` is multilinear. -/
lemma IsMultilinearIntPoly.X {ι : Type*} (i : ι) :
    IsMultilinearIntPoly (MvPolynomial.X i : MvPolynomial ι ℤ) := by
  simpa using IsMultilinearIntPoly.prod_X ({i} : Finset ι)

/-- The product of two distinct indeterminates is multilinear. -/
lemma IsMultilinearIntPoly.X_mul_X {ι : Type*} {i j : ι} (hij : i ≠ j) :
    IsMultilinearIntPoly ((MvPolynomial.X i * MvPolynomial.X j : MvPolynomial ι ℤ)) := by
  classical
  simpa [Finset.prod_pair hij] using IsMultilinearIntPoly.prod_X ({i, j} : Finset ι)

/-- Möbius-inversion coefficient of the integer characteristic polynomial of `φ` at `S`. -/
@[expose] def charPolyCoeff {ι : Type*} [DecidableEq ι] (φ : (ι → Bool) → Bool)
    (S : Finset ι) : ℤ :=
  ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * boolToInt (φ (fun i ↦ decide (i ∈ T)))

/-- Explicit Möbius sum formula for `charPolyCoeff φ S`. -/
lemma charPolyCoeff_eq_sum {ι : Type*} [DecidableEq ι] (φ : (ι → Bool) → Bool) (S : Finset ι) :
    charPolyCoeff φ S =
      ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) * boolToInt (φ (fun i ↦ decide (i ∈ T))) := by
  rfl

/-- The constant term `charPolyCoeff φ ∅` equals `boolToInt (φ (fun _ ↦ false))`. -/
@[simp, grind =] lemma charPolyCoeff_empty {ι : Type*} [DecidableEq ι]
    (φ : (ι → Bool) → Bool) : charPolyCoeff φ ∅ = boolToInt (φ (fun _ ↦ false)) := by
  simp [charPolyCoeff]

/-- Integer characteristic polynomial `χ_φ ∈ ℤ[X_i : i ∈ ι]` of a Boolean function
`φ : (ι → Bool) → Bool`. -/
noncomputable def charPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : (ι → Bool) → Bool) : MvPolynomial ι ℤ :=
  ∑ S : Finset ι, MvPolynomial.C (charPolyCoeff φ S) * ∏ i ∈ S, MvPolynomial.X i

/-- Expansion of `charPoly φ` over all subsets `S : Finset ι`. -/
lemma charPoly_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : (ι → Bool) → Bool) :
    charPoly φ =
      ∑ S : Finset ι, MvPolynomial.C (charPolyCoeff φ S) * ∏ i ∈ S, MvPolynomial.X i := by rfl

/-- Characteristic degree `deg_ℤ(φ) := (charPoly φ).totalDegree` of a Boolean function
`φ : (ι → Bool) → Bool`. -/
noncomputable def charDeg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : (ι → Bool) → Bool) : ℕ :=
  (charPoly φ).totalDegree

/-- Total-degree characterization of `charDeg φ`. -/
lemma charDeg_eq_totalDegree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : (ι → Bool) → Bool) : charDeg φ = (charPoly φ).totalDegree := by rfl

private lemma support_indicator_one {ι : Type*} (S : Finset ι) :
    (Finsupp.indicator S (fun _ _ ↦ (1 : ℕ))).support = S := by
  classical
  ext i
  simp only [Finsupp.mem_support_iff, Finsupp.indicator_apply]
  split_ifs <;> simp [*]

private lemma sum_powerset_neg_one_pow_card {ι : Type*} [DecidableEq ι] (A : Finset ι) :
    ∑ R ∈ A.powerset, (-1 : ℤ) ^ R.card = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha _ =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) :=
      Finset.disjoint_left.mpr fun t hts htim ↦ by
        rcases Finset.mem_image.mp htim with ⟨r, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hts (Finset.mem_insert_self a r))
    have hinj : ∀ x ∈ s.powerset, ∀ y ∈ s.powerset, insert a x = insert a y → x = y :=
      fun x hx y hy h ↦ by
        rw [← Finset.erase_insert (fun m ↦ ha (Finset.mem_powerset.mp hx m)),
          h, Finset.erase_insert (fun m ↦ ha (Finset.mem_powerset.mp hy m))]
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
      show ∑ x ∈ s.powerset, (-1 : ℤ) ^ (insert a x).card = - ∑ x ∈ s.powerset, (-1 : ℤ) ^ x.card
        from by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Finset.card_insert_of_notMem (fun m ↦ ha (Finset.mem_powerset.mp hx m)),
            pow_succ, mul_neg_one],
      add_neg_cancel, ite_eq_right (Finset.insert_ne_empty a s)]

private lemma sum_filter_subset_powerset_neg_one_pow {ι : Type*} [DecidableEq ι]
    (U T : Finset ι) (hTU : T ⊆ U) :
    ∑ S ∈ U.powerset.filter (T ⊆ ·), (-1 : ℤ) ^ (S.card - T.card) =
      if T = U then 1 else 0 := by
  rw [show ∑ S ∈ U.powerset.filter (T ⊆ ·), (-1 : ℤ) ^ (S.card - T.card) =
      ∑ R ∈ (U \ T).powerset, (-1 : ℤ) ^ R.card from Finset.sum_bij (fun S _ ↦ S \ T)
        (fun S hS ↦ Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) le_rfl))
        (fun S₁ hS₁ S₂ hS₂ heq ↦ by
          rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS₁).2,
            ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS₂).2, heq])
        (fun R hR ↦ ⟨T ∪ R, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.union_subset hTU ((Finset.mem_powerset.mp hR).trans Finset.sdiff_subset)),
            Finset.subset_union_left⟩,
          Finset.union_sdiff_cancel_left (Finset.disjoint_left.mpr fun _ hx hr ↦
            (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hR hr)).2 hx)⟩)
        (fun S hS ↦ by rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hS).2]),
    sum_powerset_neg_one_pow_card]
  exact if_congr (Finset.sdiff_eq_empty_iff_subset.trans
    ⟨Finset.Subset.antisymm hTU, fun h ↦ h ▸ le_rfl⟩) rfl rfl

section CharPolyTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact monomial coefficient formula for `charPoly φ`: it returns `charPolyCoeff φ m.support`
when `m` is squarefree (`∀ i, m i ≤ 1`) and `0` otherwise. -/
theorem coeff_charPoly (φ : (ι → Bool) → Bool) (m : ι →₀ ℕ) :
    (charPoly φ).coeff m =
      if ∀ i : ι, m i ≤ 1 then charPolyCoeff φ m.support else 0 := by
  rw [charPoly_eq_sum]
  simp_rw [prod_X_eq_monomial_indicator, MvPolynomial.C_mul_monomial, mul_one]
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  split_ifs with hm
  · refine (Finset.sum_eq_single m.support (fun S _ hSm ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (by simpa [support_indicator_one] using congrArg Finsupp.support h) hSm)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
    have hind : Finsupp.indicator m.support (fun _ _ ↦ 1) = m := by
      ext i
      simp only [Finsupp.indicator_apply, Finsupp.mem_support_iff]
      have := hm i
      split_ifs <;> omega
    rw [hind, ite_eq_left rfl]
  · refine Finset.sum_eq_zero fun S _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (fun i ↦ ?_) hm
    rw [← h, Finsupp.indicator_apply]
    split_ifs <;> decide

/-- At the indicator monomial of `S`, the coefficient of `charPoly φ` equals
`charPolyCoeff φ S`. -/
@[simp, grind =] theorem coeff_charPoly_indicator (φ : (ι → Bool) → Bool) (S : Finset ι) :
    (charPoly φ).coeff (Finsupp.indicator S (fun _ _ ↦ 1)) = charPolyCoeff φ S := by
  have hle : ∀ i : ι, Finsupp.indicator S (fun _ _ ↦ 1) i ≤ 1 := fun i ↦ by
    simp only [Finsupp.indicator_apply]
    split_ifs <;> decide
  rw [coeff_charPoly, ite_eq_left hle, support_indicator_one]

/-- Every non-squarefree monomial has coefficient `0` in `charPoly φ`. -/
theorem coeff_charPoly_eq_zero_of_exists_gt_one (φ : (ι → Bool) → Bool) {m : ι →₀ ℕ}
    (hm : ∃ i : ι, 1 < m i) : (charPoly φ).coeff m = 0 := by
  rw [coeff_charPoly]
  exact ite_eq_right_iff.mpr fun h ↦ let ⟨i, hi⟩ := hm; absurd (h i) (Nat.not_le_of_gt hi)

/-- Every characteristic polynomial `charPoly φ` is multilinear. -/
theorem isMultilinearIntPoly_charPoly (φ : (ι → Bool) → Bool) :
    IsMultilinearIntPoly (charPoly φ) :=
  IsMultilinearIntPoly.sum Finset.univ _ fun S _ ↦
    IsMultilinearIntPoly.C_mul _ (IsMultilinearIntPoly.prod_X S)

/-- Exact Möbius-inversion evaluation: evaluating `charPoly φ` at `fun i ↦ boolToInt (x i)`
recovers `boolToInt (φ x)`. -/
@[simp] theorem eval_charPoly (φ : (ι → Bool) → Bool) (x : ι → Bool) :
    MvPolynomial.eval (fun i ↦ boolToInt (x i)) (charPoly φ) = boolToInt (φ x) := by
  let U : Finset ι := Finset.univ.filter fun i ↦ x i = true
  have hprod : ∀ S : Finset ι, (∏ i ∈ S, boolToInt (x i)) = if S ⊆ U then (1 : ℤ) else 0 := by
    intro S
    split_ifs with hSU
    · exact Finset.prod_eq_one fun i hi ↦ by rw [(Finset.mem_filter.mp (hSU hi)).2, boolToInt_true]
    · obtain ⟨i, hiS, hiU⟩ := Finset.not_subset.mp hSU
      exact Finset.prod_eq_zero hiS (by
        rw [Bool.eq_false_iff.mpr fun h ↦ hiU (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩),
          boolToInt_false])
  rw [charPoly_eq_sum, map_sum]
  simp only [map_mul, MvPolynomial.eval_C, map_prod,
    MvPolynomial.eval_X, hprod, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
    show (Finset.univ : Finset (Finset ι)).filter (· ⊆ U) = U.powerset by ext S; simp]
  let hfun : Finset ι → ℤ := fun T ↦ boolToInt (φ (fun i ↦ decide (i ∈ T)))
  calc ∑ S ∈ U.powerset, charPolyCoeff φ S
      = ∑ S ∈ U.powerset, ∑ T ∈ U.powerset,
          if T ⊆ S then (-1 : ℤ) ^ (S.card - T.card) * hfun T else 0 := Finset.sum_congr rfl
          fun S hS ↦ by
            rw [charPolyCoeff_eq_sum, ← Finset.sum_filter]
            congr 1
            ext T
            simp only [Finset.mem_powerset, Finset.mem_filter]
            exact ⟨fun hTS ↦ ⟨hTS.trans (Finset.mem_powerset.mp hS), hTS⟩, fun h ↦ h.2⟩
    _ = ∑ T ∈ U.powerset, (∑ S ∈ U.powerset.filter (T ⊆ ·),
          (-1 : ℤ) ^ (S.card - T.card)) * hfun T := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun T _ ↦ by rw [← Finset.sum_filter, Finset.sum_mul]
    _ = ∑ T ∈ U.powerset, if T = U then hfun T else 0 := Finset.sum_congr rfl fun T hT ↦ by
          rw [sum_filter_subset_powerset_neg_one_pow U T (Finset.mem_powerset.mp hT)]
          split_ifs <;> simp
    _ = boolToInt (φ x) := by simp [hfun, show (fun i ↦ decide (i ∈ U)) = x from by ext i; simp [U]]

end CharPolyTheory

section UniquenessAndDegree

/-- A multilinear integer polynomial vanishing on all `{0, 1}` Boolean inputs is zero. -/
theorem eq_zero_of_isMultilinearIntPoly_of_eval_eq_zero {ι : Type*} {p : MvPolynomial ι ℤ}
    (hp : IsMultilinearIntPoly p)
    (heq : ∀ x : ι → Bool, MvPolynomial.eval (fun i ↦ boolToInt (x i)) p = 0) : p = 0 := by
  classical
  by_contra hp0
  obtain ⟨m, hm, hmin⟩ := p.support.exists_min_image
    (fun m' : ι →₀ ℕ ↦ m'.support.card) (MvPolynomial.support_nonempty.mpr hp0)
  let x : ι → Bool := fun i ↦ decide (i ∈ m.support)
  have heval : MvPolynomial.eval (fun i ↦ boolToInt (x i)) p = p.coeff m := by
    rw [MvPolynomial.eval_eq]
    refine (Finset.sum_eq_single m (fun m' hm' hne' ↦ ?_) (fun h ↦ absurd hm h)).trans ?_
    · have hnsub : ¬ m'.support ⊆ m.support := fun hsub ↦ by
        by_cases heq_supp : m'.support = m.support
        · apply hne'
          ext i
          have hmi := hp m hm i
          have hm'i := hp m' hm' i
          have him : i ∈ m.support ↔ i ∈ m'.support := by rw [heq_supp]
          simp only [Finsupp.mem_support_iff, ne_eq] at him
          omega
        · exact Nat.not_lt.mpr (hmin m' hm')
            (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq_supp⟩))
      obtain ⟨i, him', him⟩ := Finset.not_subset.mp hnsub
      have hmi_pos : 0 < m' i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp him')
      rw [Finset.prod_eq_zero him'
        (by simp only [x, him, decide_false, boolToInt_false, zero_pow hmi_pos.ne']), mul_zero]
    · rw [Finset.prod_eq_one (fun i hi ↦ by
        simp only [x, hi, decide_true, boolToInt_true, one_pow]), mul_one]
  exact (MvPolynomial.mem_support_iff.mp hm) (heval ▸ heq x)

/-- Uniqueness of multilinear integer polynomials agreeing on `{0, 1}^ι` (via `ι → Bool`). -/
theorem eq_of_isMultilinearIntPoly_of_eval_eq {ι : Type*} {p q : MvPolynomial ι ℤ}
    (hp : IsMultilinearIntPoly p) (hq : IsMultilinearIntPoly q)
    (heq : ∀ x : ι → Bool,
      MvPolynomial.eval (fun i ↦ boolToInt (x i)) p =
        MvPolynomial.eval (fun i ↦ boolToInt (x i)) q) : p = q :=
  sub_eq_zero.mp (eq_zero_of_isMultilinearIntPoly_of_eval_eq_zero (hp.sub hq)
    fun x ↦ by rw [map_sub, heq x, sub_self])

/-- Uniqueness of multilinear integer polynomials agreeing on `{0, 1}^ι ⊂ ι → ℤ`. -/
theorem eq_of_isMultilinearIntPoly_of_eval_zero_one_eq {ι : Type*} {p q : MvPolynomial ι ℤ}
    (hp : IsMultilinearIntPoly p) (hq : IsMultilinearIntPoly q)
    (heq : ∀ x : ι → ℤ, (∀ i : ι, x i = 0 ∨ x i = 1) →
      MvPolynomial.eval x p = MvPolynomial.eval x q) : p = q :=
  eq_of_isMultilinearIntPoly_of_eval_eq hp hq fun x ↦
    heq (fun i ↦ boolToInt (x i)) fun i ↦ by cases x i <;> simp

/-- Any multilinear integer polynomial matching `boolToInt (φ x)` on `{0, 1}^ι` equals
`charPoly φ`. -/
theorem charPoly_eq_of_isMultilinearIntPoly_of_eval_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : (ι → Bool) → Bool} {p : MvPolynomial ι ℤ} (hp : IsMultilinearIntPoly p)
    (heq : ∀ x : ι → Bool, MvPolynomial.eval (fun i ↦ boolToInt (x i)) p = boolToInt (φ x)) :
    p = charPoly φ :=
  eq_of_isMultilinearIntPoly_of_eval_eq hp (isMultilinearIntPoly_charPoly φ) fun x ↦ by
    rw [heq x, eval_charPoly]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Supremum characterization of `charDeg`: it is the maximum cardinality of a subset `S` with
nonzero `charPolyCoeff φ S` (or `0` if all vanish). -/
theorem charDeg_eq_sup (φ : (ι → Bool) → Bool) :
    charDeg φ = Finset.univ.sup fun S : Finset ι ↦ if charPolyCoeff φ S = 0 then 0 else S.card := by
  rw [charDeg_eq_totalDegree, MvPolynomial.totalDegree]
  refine le_antisymm (Finset.sup_le fun m hm ↦ ?_) (Finset.sup_le fun S _ ↦ ?_)
  · have hm_supp := MvPolynomial.mem_support_iff.mp hm
    rw [coeff_charPoly] at hm_supp
    split_ifs at hm_supp with hle
    · have hsum : (m.sum fun _ e ↦ e) = m.support.card := by
        rw [Finsupp.sum, Finset.sum_congr rfl fun i hi ↦ show m i = 1 from by
          have := hle i
          have := Finsupp.mem_support_iff.mp hi
          omega]
        simp
      rw [hsum]
      exact Finset.le_sup_of_le (Finset.mem_univ m.support) (by simp [hm_supp])
    · exact absurd rfl hm_supp
  · split_ifs with h0
    · exact Nat.zero_le _
    · have hmem : Finsupp.indicator S (fun _ _ ↦ 1) ∈ (charPoly φ).support := by
        rw [MvPolynomial.mem_support_iff, coeff_charPoly_indicator]
        exact h0
      rw [← show ((Finsupp.indicator S (fun _ _ ↦ (1 : ℕ))).sum fun _ e ↦ e) = S.card by
        rw [Finsupp.sum, support_indicator_one]
        simp]
      exact Finset.le_sup (f := fun m : ι →₀ ℕ ↦ m.sum fun _ e ↦ e) hmem

/-- The characteristic degree of `φ : (ι → Bool) → Bool` is at most `Fintype.card ι`. -/
lemma charDeg_le_card (φ : (ι → Bool) → Bool) : charDeg φ ≤ Fintype.card ι := by
  rw [charDeg_eq_sup]
  refine Finset.sup_le fun S _ ↦ ?_
  split_ifs
  exacts [Nat.zero_le _, S.card_le_univ]

/-- For `φ : (Fin r → Bool) → Bool`, `charDeg φ ≤ r`. -/
lemma charDeg_fin_le {r : ℕ} (φ : (Fin r → Bool) → Bool) : charDeg φ ≤ r :=
  (charDeg_le_card φ).trans_eq (Fintype.card_fin r)

/-- Any subset `S` of cardinality strictly exceeding `charDeg φ` has zero characteristic
coefficient. -/
theorem charPolyCoeff_eq_zero_of_lt_card {φ : (ι → Bool) → Bool} {S : Finset ι}
    (hS : charDeg φ < S.card) : charPolyCoeff φ S = 0 := by
  by_contra hne
  exact Nat.not_lt_of_ge (charDeg_eq_sup φ ▸ Finset.le_sup_of_le (Finset.mem_univ S)
    (by simp [hne])) hS

/-- If `charPolyCoeff φ S ≠ 0`, then `S.card ≤ charDeg φ`. -/
lemma card_le_charDeg_of_charPolyCoeff_ne_zero {φ : (ι → Bool) → Bool} {S : Finset ι}
    (hS : charPolyCoeff φ S ≠ 0) : S.card ≤ charDeg φ :=
  Nat.le_of_not_lt fun hlt ↦ hS (charPolyCoeff_eq_zero_of_lt_card hlt)

/-- If `0 < charDeg φ`, then some `S : Finset ι` of cardinality `charDeg φ` has nonzero
characteristic coefficient. -/
lemma exists_card_eq_charDeg_of_pos {φ : (ι → Bool) → Bool} (hpos : 0 < charDeg φ) :
    ∃ S : Finset ι, S.card = charDeg φ ∧ charPolyCoeff φ S ≠ 0 := by
  rw [charDeg_eq_sup] at hpos ⊢
  obtain ⟨S, _, hS⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Finset ι))
    Finset.univ_nonempty (fun S : Finset ι ↦ if charPolyCoeff φ S = 0 then 0 else S.card)
  rw [hS] at hpos
  split_ifs at hpos with h0
  · exact absurd hpos (Nat.lt_irrefl 0)
  · exact ⟨S, by rw [hS, ite_eq_right h0], h0⟩

/-- A Boolean function has characteristic degree `0` if and only if it is constant. -/
theorem charDeg_eq_zero_iff_forall_eq (φ : (ι → Bool) → Bool) :
    charDeg φ = 0 ↔ ∀ x : ι → Bool, φ x = φ (fun _ ↦ false) := by
  constructor
  · intro hdeg x
    have hpoly : charPoly φ = MvPolynomial.C (boolToInt (φ (fun _ ↦ false))) := by
      have h0 : (charPoly φ).totalDegree = 0 := hdeg
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
      have hc0 : (charPoly φ).coeff 0 = boolToInt (φ (fun _ ↦ false)) := by
        rw [← show (Finsupp.indicator (∅ : Finset ι) (fun _ _ ↦ 1)) = 0 by ext i; simp,
          coeff_charPoly_indicator, charPolyCoeff_empty]
      rwa [hc0] at h0
    have hev := eval_charPoly φ x
    rw [hpoly, MvPolynomial.eval_C] at hev
    exact boolToInt_inj hev.symm
  · intro hconst
    rw [charDeg_eq_totalDegree,
      ← charPoly_eq_of_isMultilinearIntPoly_of_eval_eq (IsMultilinearIntPoly.C _)
        fun x ↦ by rw [MvPolynomial.eval_C, hconst x],
      MvPolynomial.totalDegree_C]

/-- A Boolean function has positive characteristic degree if and only if it is non-constant. -/
theorem pos_charDeg_iff_exists_ne (φ : (ι → Bool) → Bool) :
    0 < charDeg φ ↔ ∃ x : ι → Bool, φ x ≠ φ (fun _ ↦ false) := by
  rw [Nat.pos_iff_ne_zero, ne_eq, charDeg_eq_zero_iff_forall_eq]
  push Not
  rfl

/-- For `0 < r`, an `r`-ary Boolean function `φ : (Fin r → Bool) → Bool` has full characteristic
degree `r` if and only if its top coefficient `charPolyCoeff φ Finset.univ` is nonzero. -/
theorem charDeg_fin_eq_iff {r : ℕ} (hr : 0 < r) (φ : (Fin r → Bool) → Bool) :
    charDeg φ = r ↔ charPolyCoeff φ Finset.univ ≠ 0 := by
  constructor
  · intro hdeg h0
    have hle : charDeg φ ≤ r - 1 := by
      rw [charDeg_eq_sup]
      refine Finset.sup_le fun S _ ↦ ?_
      split_ifs with hS0
      · exact Nat.zero_le _
      · have hlt : S.card < (Finset.univ : Finset (Fin r)).card :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun heq ↦ hS0 (heq ▸ h0))
        simp only [Finset.card_univ, Fintype.card_fin] at hlt
        omega
    omega
  · intro hne
    exact le_antisymm (charDeg_fin_le φ)
      (by simpa using card_le_charDeg_of_charPolyCoeff_ne_zero hne)

/-- Characteristic polynomial of Boolean negation: `charPoly (fun x ↦ !φ x) = 1 - charPoly φ`. -/
theorem charPoly_not (φ : (ι → Bool) → Bool) :
    charPoly (fun x ↦ !φ x) = 1 - charPoly φ :=
  (charPoly_eq_of_isMultilinearIntPoly_of_eval_eq
    (IsMultilinearIntPoly.one.sub (isMultilinearIntPoly_charPoly φ)) fun x ↦ by
      rw [map_sub, map_one, eval_charPoly, boolToInt_not]).symm

/-- Characteristic degree is invariant under Boolean negation:
`charDeg (fun x ↦ !φ x) = charDeg φ`. -/
@[simp] theorem charDeg_not (φ : (ι → Bool) → Bool) :
    charDeg (fun x ↦ !φ x) = charDeg φ := by
  have hneg : ∀ {S : Finset ι}, S.Nonempty →
      charPolyCoeff (fun x ↦ !φ x) S = - charPolyCoeff φ S := fun {S} hS ↦ by
    have hne : Finsupp.indicator S (fun _ _ ↦ (1 : ℕ)) ≠ 0 := fun h0 ↦ by
      have hsupp := congrArg Finsupp.support h0
      rw [support_indicator_one, Finsupp.support_zero] at hsupp
      exact hS.ne_empty hsupp
    rw [← coeff_charPoly_indicator, charPoly_not, MvPolynomial.coeff_sub, MvPolynomial.coeff_one,
      ite_eq_right (Ne.symm hne), zero_sub, coeff_charPoly_indicator]
  rw [charDeg_eq_sup, charDeg_eq_sup]
  refine congrArg (Finset.univ.sup ·) (funext fun S ↦ ?_)
  by_cases hS : S.Nonempty
  · simp [hneg hS]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, ite_self, ite_self]

end UniquenessAndDegree

/-- For every nonempty subset `S`, negating `φ` negates `charPolyCoeff φ S`. -/
theorem charPolyCoeff_not_of_nonempty {ι : Type*} [DecidableEq ι]
    (φ : (ι → Bool) → Bool) {S : Finset ι} (hS : S.Nonempty) :
    charPolyCoeff (fun x ↦ !φ x) S = - charPolyCoeff φ S := by
  simp only [charPolyCoeff, boolToInt_not, mul_sub, mul_one, Finset.sum_sub_distrib]
  have h0 : ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) = 0 := by
    have hbij : (∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card)) =
        ∑ R ∈ S.powerset, (-1 : ℤ) ^ R.card :=
      Finset.sum_bij (fun T _ ↦ S \ T)
        (fun T _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
        (fun T₁ hT₁ T₂ hT₂ hEq ↦ by
          rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT₁),
            ← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT₂), hEq])
        (fun R hR ↦ ⟨S \ R, Finset.mem_powerset.mpr Finset.sdiff_subset,
          Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hR)⟩)
        (fun T hT ↦ by rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT)])
    rw [hbij, sum_powerset_neg_one_pow_card, ite_eq_right hS.ne_empty]
  rw [h0, zero_sub]

end BasicCharacteristicPoly

/-! ### Characteristic Coefficient Bound -/

section CoefficientBound

/-- Every characteristic coefficient satisfies `|c_S(φ)| ≤ 2 ^ charDeg φ`. -/
theorem abs_charPolyCoeff_le_two_pow_charDeg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : (ι → Bool) → Bool) (S : Finset ι) :
    |charPolyCoeff φ S| ≤ (2 : ℤ) ^ charDeg φ := by
  by_cases hlt : charDeg φ < S.card
  · rw [charPolyCoeff_eq_zero_of_lt_card hlt, abs_zero]
    positivity
  · have hle : S.card ≤ charDeg φ := Nat.le_of_not_lt hlt
    calc |charPolyCoeff φ S|
        ≤ ∑ T ∈ S.powerset, |(-1 : ℤ) ^ (S.card - T.card) *
            boolToInt (φ (fun i ↦ decide (i ∈ T)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _T ∈ S.powerset, (1 : ℤ) := Finset.sum_le_sum fun T _ ↦ by
          rw [abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (boolToInt_nonneg _)]
          exact boolToInt_le_one _
      _ = (2 : ℤ) ^ S.card := by simp
      _ ≤ (2 : ℤ) ^ charDeg φ := by exact_mod_cast Nat.pow_le_pow_right (by decide) hle

/-- Natural absolute value version of `abs_charPolyCoeff_le_two_pow_charDeg`. -/
theorem natAbs_charPolyCoeff_le_two_pow_charDeg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : (ι → Bool) → Bool) (S : Finset ι) :
    (charPolyCoeff φ S).natAbs ≤ 2 ^ charDeg φ := by
  have h := abs_le.mp (abs_charPolyCoeff_le_two_pow_charDeg φ S)
  refine Int.ofNat_le.mp ?_
  rw [Nat.cast_pow, Nat.cast_ofNat]
  rcases Int.natAbs_eq (charPolyCoeff φ S) with hp | hn <;> omega

end CoefficientBound

/-! ### Variable Substitution, Zero-Pinning Degree Reduction, and Two-Variable Identification -/

section DegreeReduction

private lemma prod_boolToInt_comp_eq_prod_image {ι κ : Type*} [DecidableEq κ]
    (S : Finset ι) (σ : ι → κ) (y : κ → Bool) :
    (∏ i ∈ S, boolToInt (y (σ i))) = ∏ j ∈ S.image σ, boolToInt (y j) := by
  by_cases htrue : ∀ i ∈ S, y (σ i) = true
  · rw [Finset.prod_eq_one fun i hi ↦ by rw [htrue i hi, boolToInt_true],
      Finset.prod_eq_one fun j hj ↦ by
        rcases Finset.mem_image.mp hj with ⟨i, hiS, rfl⟩
        rw [htrue i hiS, boolToInt_true]]
  · push Not at htrue
    obtain ⟨i, hiS, hxi⟩ := htrue
    have hxf : y (σ i) = false := Bool.eq_false_iff.mpr hxi
    rw [Finset.prod_eq_zero hiS (by rw [hxf, boolToInt_false]),
      Finset.prod_eq_zero (Finset.mem_image_of_mem σ hiS) (by rw [hxf, boolToInt_false])]

/-- Explicit multilinear characteristic polynomial of a variable-substituted Boolean function
`y ↦ φ (y ∘ σ)`. -/
theorem charPoly_comp_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (φ : (ι → Bool) → Bool) (σ : ι → κ) :
    charPoly (fun y : κ → Bool ↦ φ (y ∘ σ)) =
      ∑ S : Finset ι, MvPolynomial.C (charPolyCoeff φ S) * ∏ j ∈ S.image σ, MvPolynomial.X j := by
  symm
  refine charPoly_eq_of_isMultilinearIntPoly_of_eval_eq
    (IsMultilinearIntPoly.sum Finset.univ _ fun S _ ↦
      IsMultilinearIntPoly.C_mul _ (IsMultilinearIntPoly.prod_X (S.image σ))) fun y ↦ ?_
  rw [← eval_charPoly φ (y ∘ σ), charPoly_eq_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, Function.comp_apply]
  congr 1
  exact (prod_boolToInt_comp_eq_prod_image S σ y).symm

/-- Variable identification cannot increase characteristic degree:
`charDeg (fun y ↦ φ (y ∘ σ)) ≤ charDeg φ`. -/
theorem charDeg_comp_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (φ : (ι → Bool) → Bool) (σ : ι → κ) :
    charDeg (fun y : κ → Bool ↦ φ (y ∘ σ)) ≤ charDeg φ := by
  rw [charDeg_eq_sup]
  refine Finset.sup_le fun T _ ↦ ?_
  split_ifs with hT0
  · exact Nat.zero_le _
  · have hcoeff : charPolyCoeff (fun y : κ → Bool ↦ φ (y ∘ σ)) T =
        ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.image σ = T), charPolyCoeff φ S := by
      rw [← coeff_charPoly_indicator, charPoly_comp_eq, MvPolynomial.coeff_sum]
      simp_rw [prod_X_eq_monomial_indicator, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial, ← Finset.sum_filter]
      refine Finset.sum_congr (by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ by simpa [support_indicator_one] using congrArg Finsupp.support h,
          fun h ↦ by rw [h]⟩) fun _ _ ↦ rfl
    rw [hcoeff] at hT0
    obtain ⟨S, hSmem, hSne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT0
    have himg : S.image σ = T := (Finset.mem_filter.mp hSmem).2
    calc T.card = (S.image σ).card := by rw [himg]
      _ ≤ S.card := Finset.card_image_le
      _ ≤ charDeg φ := card_le_charDeg_of_charPolyCoeff_ne_zero hSne

private lemma pinZero_charDeg_eq_aux {ι : Type*} [Finite ι] [DecidableEq ι]
    {φ : (ι → Bool) → Bool} {k : ℕ} (hk : 1 ≤ k) (S₀ : Finset ι) (σ : S₀ → Fin k)
    (hsurj : Function.Surjective σ) (hS₀ne : charPolyCoeff φ S₀ ≠ 0)
    (hmin : ∀ S : Finset ι, k ≤ S.card → S.card < S₀.card → charPolyCoeff φ S = 0) :
    charDeg (fun y : Fin k → Bool ↦
      φ (fun i ↦ if hi : i ∈ S₀ then y (σ ⟨i, hi⟩) else false)) = k := by
  let φ' : (Fin k → Bool) → Bool :=
    fun y ↦ φ (fun i ↦ if hi : i ∈ S₀ then y (σ ⟨i, hi⟩) else false)
  let σext : ι → Fin k := fun i ↦ if hi : i ∈ S₀ then σ ⟨i, hi⟩ else ⟨0, by omega⟩
  let p : MvPolynomial (Fin k) ℤ :=
    ∑ S ∈ S₀.powerset, MvPolynomial.C (charPolyCoeff φ S) * ∏ j ∈ S.image σext, MvPolynomial.X j
  have hp_ml : IsMultilinearIntPoly p := IsMultilinearIntPoly.sum S₀.powerset _ fun S _ ↦
    IsMultilinearIntPoly.C_mul _ (IsMultilinearIntPoly.prod_X (S.image σext))
  have hp_ev : ∀ y : Fin k → Bool,
      MvPolynomial.eval (fun j ↦ boolToInt (y j)) p = boolToInt (φ' y) := fun y ↦ by
    let _ : Fintype ι := Fintype.ofFinite ι
    let x : ι → Bool := fun i ↦ if hi : i ∈ S₀ then y (σ ⟨i, hi⟩) else false
    rw [show boolToInt (φ' y) = MvPolynomial.eval (fun i ↦ boolToInt (x i)) (charPoly φ) from
      (eval_charPoly φ x).symm, charPoly_eq_sum, map_sum, map_sum, ← Finset.sum_subset
      (Finset.subset_univ S₀.powerset) (fun S _ hSnot ↦ by
        obtain ⟨i, hiS, hiS₀⟩ := Finset.not_subset.mp fun hs ↦ hSnot (Finset.mem_powerset.mpr hs)
        rw [map_mul, map_prod, Finset.prod_eq_zero hiS (by simp [x, hiS₀]), mul_zero])]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
    congr 1
    exact ((Finset.prod_congr rfl fun i hi ↦ by
      simp [x, σext, dite_eq_left (Finset.mem_powerset.mp hS hi)]).trans
      (prod_boolToInt_comp_eq_prod_image S σext y)).symm
  have hp_eq : p = charPoly φ' := charPoly_eq_of_isMultilinearIntPoly_of_eval_eq hp_ml hp_ev
  have him_S₀ : S₀.image σext = Finset.univ := by
    ext j
    simp only [Finset.mem_univ, iff_true, Finset.mem_image]
    obtain ⟨⟨i, hi₀⟩, hσ⟩ := hsurj j
    exact ⟨i, hi₀, by simpa [σext, dite_eq_left hi₀] using hσ⟩
  have hcoeff : charPolyCoeff φ' Finset.univ = charPolyCoeff φ S₀ := by
    rw [← coeff_charPoly_indicator, ← hp_eq]
    dsimp only [p]
    rw [MvPolynomial.coeff_sum]
    simp_rw [prod_X_eq_monomial_indicator, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    refine (Finset.sum_eq_single S₀ (fun S hS hne ↦ ite_eq_right_iff.mpr fun hind ↦ ?_)
      (fun h ↦ absurd (Finset.mem_powerset.mpr le_rfl) h)).trans (by rw [him_S₀, ite_eq_left rfl])
    have hkS : k ≤ S.card := by
      have him : S.image σext = Finset.univ := by
        simpa [support_indicator_one] using congrArg Finsupp.support hind
      have h1 := Finset.card_image_le (f := σext) (s := S)
      rwa [him, Finset.card_univ, Fintype.card_fin] at h1
    exact hmin S hkS
      (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hS, hne⟩))
  have hge := card_le_charDeg_of_charPolyCoeff_ne_zero (hcoeff ▸ hS₀ne)
  rw [Finset.card_univ, Fintype.card_fin] at hge
  exact le_antisymm (charDeg_fin_le φ') hge

/-- Zero-pinning minimal-monomial degree reduction: whenever `1 ≤ k ≤ charDeg φ`, there exist a
subset `S₀` with `k ≤ S₀.card` and a surjection `σ : S₀ → Fin k` such that identifying `S₀` along
`σ` and pinning `S₀ᶜ` to `false` produces a `k`-ary Boolean function of characteristic degree `k`.
-/
theorem exists_pinZero_restrict_charDeg_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : (ι → Bool) → Bool} {k : ℕ} (hk : 1 ≤ k) (hdeg : k ≤ charDeg φ) :
    ∃ S₀ : Finset ι, ∃ σ : S₀ → Fin k, Function.Surjective σ ∧
      charDeg (fun y : Fin k → Bool ↦
        φ (fun i ↦ if hi : i ∈ S₀ then y (σ ⟨i, hi⟩) else false)) = k := by
  let cand : Finset (Finset ι) :=
    Finset.univ.filter fun S : Finset ι ↦ k ≤ S.card ∧ charPolyCoeff φ S ≠ 0
  have hcand : cand.Nonempty := by
    obtain ⟨S, hScard, hSne⟩ := exists_card_eq_charDeg_of_pos (lt_of_lt_of_le hk hdeg)
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hScard.symm ▸ hdeg, hSne⟩⟩
  obtain ⟨S₀, hS₀mem, hS₀min⟩ := cand.exists_min_image Finset.card hcand
  have hS₀card : k ≤ S₀.card := (Finset.mem_filter.mp hS₀mem).2.1
  have hS₀ne : charPolyCoeff φ S₀ ≠ 0 := (Finset.mem_filter.mp hS₀mem).2.2
  have hmin : ∀ S : Finset ι, k ≤ S.card → S.card < S₀.card → charPolyCoeff φ S = 0 :=
    fun S hkS hlt ↦ by_contra fun hne ↦
      Nat.not_lt_of_ge (hS₀min S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hkS, hne⟩)) hlt
  let e : S₀ ≃ Fin S₀.card := S₀.equivFin
  let σ : S₀ → Fin k := fun x ↦ ⟨min (e x).1 (k - 1), by omega⟩
  have hsurj : Function.Surjective σ := fun j ↦ ⟨e.symm ⟨j.1, lt_of_lt_of_le j.2 hS₀card⟩,
    Fin.ext (by simp [σ, Nat.min_eq_left (Nat.le_sub_one_of_lt j.2)])⟩
  exact ⟨S₀, σ, hsurj, pinZero_charDeg_eq_aux hk S₀ σ hsurj hS₀ne hmin⟩

/-- Zero-pinning minimal-monomial degree reduction to `Fin 3`. -/
theorem exists_pinZero_restrict_charDeg_eq_three {r : ℕ} {φ : (Fin r → Bool) → Bool}
    (hdeg : 3 ≤ charDeg φ) :
    ∃ S₀ : Finset (Fin r), ∃ σ : S₀ → Fin 3, Function.Surjective σ ∧
      charDeg (fun y : Fin 3 → Bool ↦
        φ (fun i ↦ if hi : i ∈ S₀ then y (σ ⟨i, hi⟩) else false)) = 3 :=
  exists_pinZero_restrict_charDeg_eq (by decide) hdeg

/-- Zero-pinning minimal-monomial degree reduction to `Fin 2`. -/
theorem exists_pinZero_restrict_charDeg_eq_two {r : ℕ} {φ : (Fin r → Bool) → Bool}
    (hdeg : 2 ≤ charDeg φ) :
    ∃ S₀ : Finset (Fin r), ∃ σ : S₀ → Fin 2, Function.Surjective σ ∧
      charDeg (fun y : Fin 2 → Bool ↦
        φ (fun i ↦ if hi : i ∈ S₀ then y (σ ⟨i, hi⟩) else false)) = 2 :=
  exists_pinZero_restrict_charDeg_eq (by decide) hdeg

private lemma charPolyCoeff_comp_univ_fin_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : (ι → Bool) → Bool} (hdeg : charDeg φ ≤ 2) (σ : ι → Fin 2) :
    charPolyCoeff (fun y : Fin 2 → Bool ↦ φ (y ∘ σ)) Finset.univ =
      ∑ S ∈ Finset.univ.powersetCard 2,
        if S.image σ = Finset.univ then charPolyCoeff φ S else 0 := by
  rw [← coeff_charPoly_indicator, charPoly_comp_eq, MvPolynomial.coeff_sum]
  simp_rw [prod_X_eq_monomial_indicator, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial, show ∀ S : Finset ι,
      (if Finsupp.indicator (S.image σ) (fun _ _ ↦ 1) =
          Finsupp.indicator (Finset.univ : Finset (Fin 2)) (fun _ _ ↦ 1)
        then charPolyCoeff φ S else 0) =
      if S.image σ = Finset.univ then charPolyCoeff φ S else 0 from fun S ↦ by
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (by simpa [support_indicator_one] using congrArg Finsupp.support h1) h2
        · rw [h2] at h1
          exact absurd rfl h1
        · rfl]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.powersetCard 2))]
  intro S _ hSnot
  refine ite_eq_right_iff.mpr fun him ↦ ?_
  have hge : 2 ≤ S.card := by
    calc 2 = (Finset.univ : Finset (Fin 2)).card := (Fintype.card_fin 2).symm
      _ = (S.image σ).card := by rw [him]
      _ ≤ S.card := Finset.card_image_le
  exact charPolyCoeff_eq_zero_of_lt_card
    (by have : S.card ≠ 2 := fun hc ↦ hSnot (Finset.mem_powersetCard.mpr ⟨by simp, hc⟩); omega)

private lemma image_fin_two_eq_univ_iff {ι : Type*} (S : Finset ι) (σ : ι → Fin 2) :
    S.image σ = Finset.univ ↔ (∃ a ∈ S, σ a = 1) ∧ (∃ b ∈ S, σ b = 0) := by
  classical
  constructor
  · intro h
    exact ⟨Finset.mem_image.mp (h ▸ Finset.mem_univ 1), Finset.mem_image.mp (h ▸ Finset.mem_univ 0)⟩
  · rintro ⟨⟨a, ha, hσa⟩, ⟨b, hb, hσb⟩⟩
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact ⟨b, hb, hσb⟩
    · rw [Subsingleton.elim j' 0]
      exact ⟨a, ha, hσa⟩

/-- Pure 2-variable identification for quadratic Boolean functions: if `charDeg φ = 2`, there
exists `σ : ι → Fin 2` such that `y ↦ φ (y ∘ σ)` has characteristic degree `2`. -/
theorem exists_twoVarId_of_charDeg_eq_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : (ι → Bool) → Bool} (hdeg : charDeg φ = 2) :
    ∃ σ : ι → Fin 2, charDeg (fun y ↦ φ (y ∘ σ)) = 2 := by
  obtain ⟨S₀, hS₀card, hS₀ne⟩ := exists_card_eq_charDeg_of_pos (by omega : 0 < charDeg φ)
  rw [hdeg] at hS₀card
  obtain ⟨u, v, huv, hS₀eq⟩ := Finset.card_eq_two.mp hS₀card
  let σu : ι → Fin 2 := fun i ↦ if i = u then 1 else 0
  let σv : ι → Fin 2 := fun i ↦ if i = v then 1 else 0
  let σuv : ι → Fin 2 := fun i ↦ if i = u ∨ i = v then 1 else 0
  have himg_ns : ∀ (S : Finset ι) (a : ι), a ∉ S →
      S.image (fun i ↦ if i = a then (1 : Fin 2) else 0) ≠ Finset.univ := fun S a ha h ↦ by
    obtain ⟨⟨x, hx, hσ⟩, _⟩ := (image_fin_two_eq_univ_iff S _).mp h
    exact ha ((by by_contra hne; simp [hne] at hσ : x = a) ▸ hx)
  have himg_pair : ∀ (S : Finset ι) {w a : ι}, w ∈ S → a ∈ S →
      ∀ (P : ι → Prop) [DecidablePred P], P a → ¬ P w →
      S.image (fun i ↦ if P i then (1 : Fin 2) else 0) = Finset.univ :=
    fun S {w a} hw ha P _ hPa hPw ↦ (image_fin_two_eq_univ_iff S _).mpr
      ⟨⟨_, ha, ite_eq_left hPa⟩, ⟨_, hw, ite_eq_right hPw⟩⟩
  have hsum :
      charPolyCoeff (fun y ↦ φ (y ∘ σu)) Finset.univ +
      charPolyCoeff (fun y ↦ φ (y ∘ σv)) Finset.univ -
      charPolyCoeff (fun y ↦ φ (y ∘ σuv)) Finset.univ = 2 * charPolyCoeff φ S₀ := by
    rw [charPolyCoeff_comp_univ_fin_two hdeg.le σu, charPolyCoeff_comp_univ_fin_two hdeg.le σv,
      charPolyCoeff_comp_univ_fin_two hdeg.le σuv, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine (Finset.sum_eq_single S₀ (fun S hS hne ↦ ?_) (fun h ↦
      absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S₀, hS₀card⟩) h)).trans ?_
    · have hScard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
      by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
      · have hsub : S₀ ⊆ S := fun x hx ↦ by
          rw [hS₀eq] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact huS
          · rwa [Finset.mem_singleton.mp hx2]
        exact absurd (Finset.eq_of_subset_of_card_le hsub (by rw [hS₀card, hScard])).symm hne
      · obtain ⟨w, hwS, hwu⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) u
        rw [ite_eq_left (himg_pair S hwS huS (· = u) rfl hwu), ite_eq_right (himg_ns S v hvS),
          ite_eq_left (himg_pair S hwS huS (fun i ↦ i = u ∨ i = v) (Or.inl rfl)
            (by simp [hwu, show w ≠ v from fun h ↦ hvS (h ▸ hwS)])), add_zero, sub_self]
      · obtain ⟨w, hwS, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) v
        rw [ite_eq_right (himg_ns S u huS), ite_eq_left (himg_pair S hwS hvS (· = v) rfl hwv),
          ite_eq_left (himg_pair S hwS hvS (fun i ↦ i = u ∨ i = v) (Or.inr rfl)
            (by simp [show w ≠ u from fun h ↦ huS (h ▸ hwS), hwv])), zero_add, sub_self]
      · have h3 : S.image σuv ≠ Finset.univ := fun h ↦ by
          obtain ⟨⟨a, ha, hσ⟩, _⟩ := (image_fin_two_eq_univ_iff S σuv).mp h
          rcases (by by_contra hne'; simp [σuv, hne'] at hσ : a = u ∨ a = v) with rfl | rfl <;>
            contradiction
        rw [ite_eq_right (himg_ns S u huS), ite_eq_right (himg_ns S v hvS), ite_eq_right h3,
          add_zero, sub_zero]
    · have huS₀ : u ∈ S₀ := by rw [hS₀eq]; simp
      have hvS₀ : v ∈ S₀ := by rw [hS₀eq]; simp
      have h3 : S₀.image σuv ≠ Finset.univ := fun h ↦ by
        obtain ⟨_, ⟨b, hb, hσ⟩⟩ := (image_fin_two_eq_univ_iff S₀ σuv).mp h
        rw [hS₀eq] at hb
        rcases Finset.mem_insert.mp hb with rfl | hb2 <;>
          [simp [σuv] at hσ; (rw [Finset.mem_singleton.mp hb2] at hσ; simp [σuv] at hσ)]
      rw [ite_eq_left (himg_pair S₀ hvS₀ huS₀ (· = u) rfl huv.symm),
        ite_eq_left (himg_pair S₀ huS₀ hvS₀ (· = v) rfl huv), ite_eq_right h3, sub_zero, two_mul]
  have htwo_iff : ∀ ψ : (Fin 2 → Bool) → Bool,
      charDeg ψ = 2 ↔ charPolyCoeff ψ Finset.univ ≠ 0 :=
    charDeg_fin_eq_iff (by decide)
  by_cases h1 : charPolyCoeff (fun y ↦ φ (y ∘ σu)) Finset.univ ≠ 0
  · exact ⟨σu, (htwo_iff _).mpr h1⟩
  · by_cases h2 : charPolyCoeff (fun y ↦ φ (y ∘ σv)) Finset.univ ≠ 0
    · exact ⟨σv, (htwo_iff _).mpr h2⟩
    · refine ⟨σuv, (htwo_iff _).mpr fun h3 ↦ ?_⟩
      push Not at h1 h2
      rw [h1, h2, h3] at hsum
      exact hS₀ne (by omega)

end DegreeReduction

/-! ### Private Non-Vacuity Witnesses -/

example :
    charDeg (fun x : Fin 3 → Bool ↦ x 0 && x 1 && x 2) = 3 ∧
      charDeg (fun x : Fin 3 → Bool ↦ !(x 0 && x 1 && x 2)) = 3 := by
  have h : charDeg (fun x : Fin 3 → Bool ↦ x 0 && x 1 && x 2) = 3 :=
    (charDeg_fin_eq_iff (by decide) _).mpr (by decide)
  exact ⟨h, (charDeg_not _).trans h⟩

end BooleanFunction

end PaperLib
