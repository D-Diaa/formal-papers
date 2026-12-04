module

public import PaperLib.Algebra.CharP.Derivation
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Algebra.Lie.AdjointAction.Frobenius

import PaperLib.Algebra.CharP.GeometricPower
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Restricted Lie Algebras, Jacobson Polynomials, Morphisms, and Modules

Foundational theory of restricted (`p`-)Lie algebras over a commutative ring `R` of prime
characteristic `p`: Jacobson's commutator polynomials `s_i` and the associative `(x + y)^p`
formula (`LieAlgebra.jacobsonSum`, `LieAlgebra.add_pow_prime_eq_add_jacobsonSum`), the
`RestrictedLieAlgebra R p L` class with `@[simp, grind =]` API, characteristic-`2` sum formulas,
`RestrictedLieAlgebra.ofPMap`, `RestrictedLieAlgebra.WithPMap`, Jacobson's centerless theorem
(`RestrictedLieAlgebra.ofCenterless`), canonical associative/derivation/abelian instances,
morphisms/equivalences (`RestrictedLieHom`, `RestrictedLieEquiv`), and `IsRestrictedLieModule`.

## Main declarations

* `LieAlgebra.jacobsonScaledTerm`, `LieAlgebra.jacobsonTerm`, `LieAlgebra.jacobsonSum`,
  `LieAlgebra.nsmul_jacobsonTerm`, `LieAlgebra.jacobsonSum_two`, `LieAlgebra.jacobsonSum_three`,
  `LieAlgebra.add_pow_prime_eq_add_jacobsonSum`.
* `RestrictedLieAlgebra`, `RestrictedLieAlgebra.pOp`, `RestrictedLieAlgebra.pMap_smul`,
  `RestrictedLieAlgebra.pMap_zero`, `RestrictedLieAlgebra.pMap_neg`,
  `RestrictedLieAlgebra.lie_pMap`, `RestrictedLieAlgebra.pMap_add`,
  `RestrictedLieAlgebra.ad_pMap`, `RestrictedLieAlgebra.pMap_sub`,
  `RestrictedLieAlgebra.pMap_sub_charTwo`, `RestrictedLieAlgebra.pMap_sum_charTwo`.
* `RestrictedLieAlgebra.ofPMap`, `RestrictedLieAlgebra.WithPMap`,
  `RestrictedLieAlgebra.ofCenterless`, `RestrictedLieAlgebra.ofFaithful`,
  `RestrictedLieAlgebra.ofAssociative`, `RestrictedLieAlgebra.instDerivation`,
  `RestrictedLieAlgebra.instDerivationLieAlgebra`, `RestrictedLieAlgebra.ofSemilinear`,
  `RestrictedLieAlgebra.ofAbelian`.
* `RestrictedLieHom`, `RestrictedLieEquiv`, `IsRestrictedLieModule`,
  `IsRestrictedLieModule.instSelf`, `IsRestrictedLieModule.instTrivial`,
  `LieHom.isRestrictedLieModule_of_map_pMap`.
-/

@[expose] public section

universe u v w

namespace LieAlgebra

section Jacobson

/-- For `1 ≤ i < p`, the unscaled Jacobson Lie polynomial `i • s_i(x, y)`, given by the sum over
sequences `w : Fin (p - 2) → Bool` containing `i - 1` occurrences of `true` of the `(p - 2)`-fold
left-bracket `List.foldr (fun b acc ↦ ⁅if b then x else y, acc⁆) ⁅y, x⁆ (List.ofFn w)`.
Returns `0` outside `1 ≤ i < p`. -/
def jacobsonScaledTerm (L : Type*) [LieRing L] (p i : ℕ) (x y : L) : L :=
  if 1 ≤ i ∧ i < p then
    ∑ w ∈ (Finset.univ : Finset (Fin (p - 2) → Bool)).filter
        (fun w ↦ (Finset.univ.filter fun k : Fin (p - 2) ↦ w k = true).card = i - 1),
      List.foldr (fun b acc ↦ ⁅if b then x else y, acc⁆) ⁅y, x⁆ (List.ofFn w)
  else 0

/-- Definitional unfolding of `LieAlgebra.jacobsonScaledTerm`. -/
theorem jacobsonScaledTerm_def (L : Type*) [LieRing L] (p i : ℕ) (x y : L) :
    jacobsonScaledTerm L p i x y =
      if 1 ≤ i ∧ i < p then
        ∑ w ∈ (Finset.univ : Finset (Fin (p - 2) → Bool)).filter
            (fun w ↦ (Finset.univ.filter fun k : Fin (p - 2) ↦ w k = true).card = i - 1),
          List.foldr (fun b acc ↦ ⁅if b then x else y, acc⁆) ⁅y, x⁆ (List.ofFn w)
      else 0 := rfl

/-- The `i`-th Jacobson Lie polynomial `s_i(x, y) = (i : ZMod p)⁻¹.val • (i • s_i(x, y))`. -/
def jacobsonTerm (L : Type*) [LieRing L] (p i : ℕ) (x y : L) : L :=
  ((i : ZMod p)⁻¹.val) • jacobsonScaledTerm L p i x y

/-- Definitional unfolding of `LieAlgebra.jacobsonTerm`. -/
theorem jacobsonTerm_def (L : Type*) [LieRing L] (p i : ℕ) (x y : L) :
    jacobsonTerm L p i x y = ((i : ZMod p)⁻¹.val) • jacobsonScaledTerm L p i x y := rfl

/-- Total Jacobson commutator correction `∑ i ∈ Finset.Ico 1 p, jacobsonTerm L p i x y`. -/
def jacobsonSum (L : Type*) [LieRing L] (p : ℕ) (x y : L) : L :=
  ∑ i ∈ Finset.Ico 1 p, jacobsonTerm L p i x y

/-- Definitional unfolding of `LieAlgebra.jacobsonSum`. -/
theorem jacobsonSum_def (L : Type*) [LieRing L] (p : ℕ) (x y : L) :
    jacobsonSum L p x y = ∑ i ∈ Finset.Ico 1 p, jacobsonTerm L p i x y := rfl

variable {L : Type*} [LieRing L]

/-- Outside `1 ≤ i < p`, `LieAlgebra.jacobsonScaledTerm` vanishes. -/
theorem jacobsonScaledTerm_eq_zero_of_not_mem (p i : ℕ) (x y : L) (hi : ¬ (1 ≤ i ∧ i < p)) :
    jacobsonScaledTerm L p i x y = 0 := by
  rw [jacobsonScaledTerm_def, ite_eq_right_iff]; exact fun h ↦ absurd h hi

@[simp] theorem jacobsonScaledTerm_zero_index (p : ℕ) (x y : L) :
    jacobsonScaledTerm L p 0 x y = 0 := jacobsonScaledTerm_eq_zero_of_not_mem p 0 x y (by omega)

/-- Outside `1 ≤ i < p`, `LieAlgebra.jacobsonTerm` vanishes. -/
theorem jacobsonTerm_eq_zero_of_not_mem (p i : ℕ) (x y : L) (hi : ¬ (1 ≤ i ∧ i < p)) :
    jacobsonTerm L p i x y = 0 := by
  rw [jacobsonTerm_def, jacobsonScaledTerm_eq_zero_of_not_mem p i x y hi, smul_zero]

@[simp] theorem jacobsonTerm_zero_index (p : ℕ) (x y : L) : jacobsonTerm L p 0 x y = 0 := by
  simp [jacobsonTerm_def]

private lemma foldr_lie_eq_zero_of_zero {x y z : L} (hz : z = 0) (l : List Bool) :
    List.foldr (fun b acc ↦ ⁅if b then x else y, acc⁆) z l = 0 := by
  subst hz; induction l with
  | nil => rfl
  | cons b bs ih => rw [List.foldr_cons, ih, lie_zero]

private lemma jacobsonScaledTerm_eq_zero_of_lie (p i : ℕ) {x y : L} (h : ⁅y, x⁆ = 0) :
    jacobsonScaledTerm L p i x y = 0 := by
  rw [jacobsonScaledTerm_def]; split_ifs
  · exact Finset.sum_eq_zero fun w _ ↦ foldr_lie_eq_zero_of_zero h (List.ofFn w)
  · rfl

@[simp] theorem jacobsonScaledTerm_self (p i : ℕ) (x : L) :
    jacobsonScaledTerm L p i x x = 0 := jacobsonScaledTerm_eq_zero_of_lie p i (lie_self x)
@[simp] theorem jacobsonTerm_self (p i : ℕ) (x : L) :
    jacobsonTerm L p i x x = 0 := by simp [jacobsonTerm_def]
@[simp] theorem jacobsonSum_self (p : ℕ) (x : L) :
    jacobsonSum L p x x = 0 := by simp [jacobsonSum_def]
@[simp] theorem jacobsonScaledTerm_neg_self (p i : ℕ) (x : L) :
    jacobsonScaledTerm L p i x (-x) = 0 := jacobsonScaledTerm_eq_zero_of_lie p i (by simp)
@[simp] theorem jacobsonTerm_neg_self (p i : ℕ) (x : L) :
    jacobsonTerm L p i x (-x) = 0 := by simp [jacobsonTerm_def]
@[simp] theorem jacobsonSum_neg_self (p : ℕ) (x : L) :
    jacobsonSum L p x (-x) = 0 := by simp [jacobsonSum_def]
@[simp] theorem jacobsonScaledTerm_zero_left (p i : ℕ) (y : L) :
    jacobsonScaledTerm L p i 0 y = 0 := jacobsonScaledTerm_eq_zero_of_lie p i (lie_zero y)
@[simp] theorem jacobsonScaledTerm_zero_right (p i : ℕ) (x : L) :
    jacobsonScaledTerm L p i x 0 = 0 := jacobsonScaledTerm_eq_zero_of_lie p i (zero_lie x)
@[simp] theorem jacobsonTerm_zero_left (p i : ℕ) (y : L) :
    jacobsonTerm L p i 0 y = 0 := by simp [jacobsonTerm_def]
@[simp] theorem jacobsonTerm_zero_right (p i : ℕ) (x : L) :
    jacobsonTerm L p i x 0 = 0 := by simp [jacobsonTerm_def]
@[simp] theorem jacobsonSum_zero_left (p : ℕ) (y : L) :
    jacobsonSum L p 0 y = 0 := by simp [jacobsonSum_def]
@[simp] theorem jacobsonSum_zero_right (p : ℕ) (x : L) :
    jacobsonSum L p x 0 = 0 := by simp [jacobsonSum_def]
@[simp] theorem jacobsonScaledTerm_of_isLieAbelian [IsLieAbelian L] (p i : ℕ) (x y : L) :
    jacobsonScaledTerm L p i x y = 0 :=
  jacobsonScaledTerm_eq_zero_of_lie p i (trivial_lie_zero L L y x)
@[simp] theorem jacobsonTerm_of_isLieAbelian [IsLieAbelian L] (p i : ℕ) (x y : L) :
    jacobsonTerm L p i x y = 0 := by simp [jacobsonTerm_def]
@[simp] theorem jacobsonSum_of_isLieAbelian [IsLieAbelian L] (p : ℕ) (x y : L) :
    jacobsonSum L p x y = 0 := by simp [jacobsonSum_def]

private lemma foldr_lie_smul_base {R : Type*} [CommRing R] [LieAlgebra R L]
    (c : R) (x y z : L) (l : List Bool) :
    List.foldr (fun b acc ↦ ⁅if b then x else y, acc⁆) (c • z) l =
      c • List.foldr (fun b acc ↦ ⁅if b then x else y, acc⁆) z l := by
  induction l with
  | nil => rfl
  | cons b bs ih => simp [List.foldr_cons, ih, lie_smul]

private lemma foldr_smul_left {R : Type*} [CommRing R] [LieAlgebra R L] (c : R) (x y z : L) :
    ∀ l : List Bool, List.foldr (fun b acc ↦ ⁅if b then c • x else y, acc⁆) z l =
      c ^ (l.count true) • List.foldr (fun b acc ↦ ⁅if b then x else y, acc⁆) z l
  | [] => by simp
  | b :: bs => by
    cases b <;>
      simp [List.foldr_cons, foldr_smul_left c x y z bs, smul_lie, lie_smul, smul_smul, pow_succ]

private lemma foldr_smul_right {R : Type*} [CommRing R] [LieAlgebra R L] (c : R) (x y z : L) :
    ∀ l : List Bool, List.foldr (fun b acc ↦ ⁅if b then x else c • y, acc⁆) z l =
      c ^ (l.count false) • List.foldr (fun b acc ↦ ⁅if b then x else y, acc⁆) z l
  | [] => by simp
  | b :: bs => by
    cases b <;>
      simp [List.foldr_cons, foldr_smul_right c x y z bs, smul_lie, lie_smul, smul_smul, pow_succ]

private lemma list_ofFn_count_eq_card_filter {n : ℕ} (w : Fin n → Bool) (b : Bool) :
    (List.ofFn w).count b = (Finset.univ.filter fun k : Fin n ↦ w k = b).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, Finset.card_filter, Fin.sum_univ_succ,
      ← Finset.card_filter, ← ih (fun k ↦ w k.succ)]
    simp only [beq_iff_eq]; split_ifs <;> omega

/-- Left homogeneity of `jacobsonScaledTerm`: scaling `x` by `c : R` scales the `i`-th scaled term
by `c ^ i`. -/
theorem jacobsonScaledTerm_smul_left {R : Type*} [CommRing R] [LieAlgebra R L]
    (p i : ℕ) (c : R) (x y : L) :
    jacobsonScaledTerm L p i (c • x) y = c ^ i • jacobsonScaledTerm L p i x y := by
  rw [jacobsonScaledTerm_def, jacobsonScaledTerm_def]; split_ifs with hi
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hcnt : (List.ofFn w).count true = i - 1 := by
      rw [list_ofFn_count_eq_card_filter]; exact (Finset.mem_filter.mp hw).2
    rw [foldr_smul_left, hcnt, lie_smul, foldr_lie_smul_base, smul_smul, ← pow_succ,
      Nat.sub_add_cancel hi.1]
  · simp

/-- Right homogeneity of `jacobsonScaledTerm`: scaling `y` by `c : R` scales the `i`-th scaled term
by `c ^ (p - i)`. -/
theorem jacobsonScaledTerm_smul_right {R : Type*} [CommRing R] [LieAlgebra R L]
    (p i : ℕ) (c : R) (x y : L) :
    jacobsonScaledTerm L p i x (c • y) = c ^ (p - i) • jacobsonScaledTerm L p i x y := by
  rw [jacobsonScaledTerm_def, jacobsonScaledTerm_def]; split_ifs with hi
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have htrue : (Finset.univ.filter fun k : Fin (p - 2) ↦ w k = true).card = i - 1 :=
      (Finset.mem_filter.mp hw).2
    have hpart : (Finset.univ.filter fun k : Fin (p - 2) ↦ w k = true).card +
        (Finset.univ.filter fun k : Fin (p - 2) ↦ w k = false).card = p - 2 := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ by
        simp [h1] at h2), show (Finset.univ.filter fun k : Fin (p - 2) ↦ w k = true) ∪
          (Finset.univ.filter fun k : Fin (p - 2) ↦ w k = false) = Finset.univ by
            ext k; cases hk : w k <;> simp [hk], Finset.card_univ, Fintype.card_fin]
    have hfalse : (List.ofFn w).count false = p - 1 - i := by
      rw [list_ofFn_count_eq_card_filter]; omega
    rw [foldr_smul_right, hfalse, smul_lie, foldr_lie_smul_base, smul_smul, ← pow_succ,
      show p - 1 - i + 1 = p - i by omega]
  · simp

/-- Homogeneity of `jacobsonSum` under simultaneous scaling:
`jacobsonSum L p (c • x) (c • y) = c ^ p • jacobsonSum L p x y`. -/
theorem jacobsonSum_smul {R : Type*} [CommRing R] [LieAlgebra R L] (p : ℕ) (c : R) (x y : L) :
    jacobsonSum L p (c • x) (c • y) = c ^ p • jacobsonSum L p x y := by
  rw [jacobsonSum_def, jacobsonSum_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Ico] at hi
  rw [jacobsonTerm_def, jacobsonTerm_def, jacobsonScaledTerm_smul_left,
    jacobsonScaledTerm_smul_right, smul_smul, ← pow_add, Nat.add_sub_of_le hi.2.le, smul_comm]

/-- Defining property `i • jacobsonTerm L p i x y = jacobsonScaledTerm L p i x y` whenever `p` kills
every element of `L`. -/
theorem nsmul_jacobsonTerm (p : ℕ) [Fact p.Prime] (hpz : ∀ z : L, p • z = 0)
    (i : ℕ) (x y : L) : i • jacobsonTerm L p i x y = jacobsonScaledTerm L p i x y := by
  by_cases hi : 1 ≤ i ∧ i < p
  · have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
    have hcop : i.Coprime p := (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have := Nat.le_of_dvd hi.1 hdvd; omega).symm
    have hmod : (i * (i : ZMod p)⁻¹.val) % p = 1 := by
      have h2 := congrArg ZMod.val (show ((i * (i : ZMod p)⁻¹.val : ℕ) : ZMod p) = (1 : ℕ) by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one i hcop, Nat.cast_one])
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hp.one_lt] at h2
    rw [jacobsonTerm_def, ← mul_nsmul',
      show i * (i : ZMod p)⁻¹.val = 1 + p * ((i * (i : ZMod p)⁻¹.val) / p) by
        rw [← hmod, Nat.mod_add_div],
      add_nsmul, one_nsmul, mul_nsmul, hpz, smul_zero, add_zero]
  · rw [jacobsonTerm_eq_zero_of_not_mem p i x y hi,
      jacobsonScaledTerm_eq_zero_of_not_mem p i x y hi, smul_zero]

/-- `CharP R p` specialization of `LieAlgebra.nsmul_jacobsonTerm`. -/
theorem nsmul_jacobsonTerm_of_charP {R : Type*} (p : ℕ) [CommRing R] [CharP R p]
    [Fact p.Prime] [LieAlgebra R L] (i : ℕ) (x y : L) :
    i • jacobsonTerm L p i x y = jacobsonScaledTerm L p i x y :=
  nsmul_jacobsonTerm p (fun z ↦ by
    rw [← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero, zero_smul]) i x y

/-- At `p = 2`, Jacobson's sum reduces to `⁅y, x⁆`. -/
@[simp] theorem jacobsonSum_two (x y : L) : jacobsonSum L 2 x y = ⁅y, x⁆ := by
  rw [jacobsonSum_def, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, jacobsonTerm_def,
    jacobsonScaledTerm_def]
  simp only [Nat.reduceSub, le_refl, Nat.one_lt_ofNat, and_self, ↓reduceIte, tsub_self,
    Nat.cast_one, ZMod.inv_one, ZMod.val_one, one_smul]
  rw [Finset.sum_eq_single Fin.elim0 (fun w _ hw ↦ absurd (Subsingleton.elim w Fin.elim0) hw)
    (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩) h)]
  simp

/-- In characteristic `2`, `jacobsonSum L 2 x y = ⁅x, y⁆`. -/
theorem jacobsonSum_two_eq_lie (h2 : ∀ z : L, 2 • z = 0) (x y : L) :
    jacobsonSum L 2 x y = ⁅x, y⁆ := by
  rw [jacobsonSum_two, ← lie_skew x y]
  exact eq_neg_of_add_eq_zero_left (by rw [← two_nsmul]; exact h2 _)

/-- At `p = 3`, Jacobson's sum reduces to `⁅⁅x, y⁆, y⁆ + 2 • ⁅⁅x, y⁆, x⁆`. -/
theorem jacobsonSum_three (x y : L) :
    jacobsonSum L 3 x y = ⁅⁅x, y⁆, y⁆ + 2 • ⁅⁅x, y⁆, x⁆ := by
  rw [jacobsonSum_def, show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide)]
  have hinv2 : ((2 : ZMod 3)⁻¹).val = 2 := by
    rw [ZMod.inv_eq_of_mul_eq_one 3 2 2 (by decide)]; decide
  have h1 : jacobsonTerm L 3 1 x y = ⁅⁅x, y⁆, y⁆ := by
    rw [jacobsonTerm_def, Nat.cast_one, ZMod.inv_one, ZMod.val_one, one_smul,
      jacobsonScaledTerm_def, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
    rw [Finset.sum_eq_single (fun _ ↦ false)]
    · simp only [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil,
        Bool.false_eq_true, ↓reduceIte]
      calc ⁅y, ⁅y, x⁆⁆ = -⁅⁅y, x⁆, y⁆ := (lie_skew _ _).symm
        _ = ⁅-⁅y, x⁆, y⁆ := (neg_lie _ _).symm
        _ = ⁅⁅x, y⁆, y⁆ := by rw [lie_skew]
    · intro w hw hne
      exfalso; apply hne; ext j
      have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hj
      by_contra hfalse
      have hw1 : w ⟨0, by omega⟩ = true := by
        cases h0 : w ⟨0, by omega⟩
        · exact absurd h0 hfalse
        · rfl
      have hc := (Finset.mem_filter.mp hw).2
      have hpos : 0 < (Finset.univ.filter fun k : Fin (3 - 2) ↦ w k = true).card :=
        Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩⟩
      omega
    · intro hnot; exfalso; apply hnot; decide
  have h2 : jacobsonTerm L 3 2 x y = 2 • ⁅⁅x, y⁆, x⁆ := by
    rw [jacobsonTerm_def, Nat.cast_ofNat, hinv2, jacobsonScaledTerm_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
    rw [Finset.sum_eq_single (fun _ ↦ true)]
    · simp only [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil, ↓reduceIte]
      congr 1
      calc ⁅x, ⁅y, x⁆⁆ = -⁅⁅y, x⁆, x⁆ := (lie_skew _ _).symm
        _ = ⁅-⁅y, x⁆, x⁆ := (neg_lie _ _).symm
        _ = ⁅⁅x, y⁆, x⁆ := by rw [lie_skew]
    · intro w hw hne
      exfalso; apply hne; ext j
      have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hj
      by_contra htrue
      have hw0 : w ⟨0, by omega⟩ = false := by
        cases h0 : w ⟨0, by omega⟩
        · rfl
        · exact absurd h0 htrue
      have hc := (Finset.mem_filter.mp hw).2
      have hzero : (Finset.univ.filter fun k : Fin (3 - 2) ↦ w k = true).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _; rw [show k = ⟨0, by omega⟩ from Fin.ext (by omega), hw0]; decide
      omega
    · intro hnot; exfalso; apply hnot; decide
  rw [h1, h2]

end Jacobson

section Naturality

private lemma map_foldr_lie {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    (f : L₁ →+ L₂) (hlie : ∀ a b : L₁, f ⁅a, b⁆ = ⁅f a, f b⁆) (x y z : L₁) :
    ∀ l : List Bool, f (List.foldr (fun b acc ↦ ⁅if b then x else y, acc⁆) z l) =
      List.foldr (fun b acc ↦ ⁅if b then f x else f y, acc⁆) (f z) l
  | [] => rfl
  | b :: bs => by simp only [List.foldr_cons, hlie, map_foldr_lie f hlie x y z bs]; cases b <;> rfl

/-- Naturality of `jacobsonScaledTerm` along any additive map preserving the Lie bracket. -/
theorem map_jacobsonScaledTerm_of_addMonoidHom {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    (f : L₁ →+ L₂) (hlie : ∀ a b : L₁, f ⁅a, b⁆ = ⁅f a, f b⁆) (p i : ℕ) (x y : L₁) :
    f (jacobsonScaledTerm L₁ p i x y) = jacobsonScaledTerm L₂ p i (f x) (f y) := by
  rw [jacobsonScaledTerm_def, jacobsonScaledTerm_def]; split_ifs
  · rw [map_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by
      rw [map_foldr_lie f hlie x y ⁅y, x⁆ (List.ofFn w), hlie y x]
  · exact map_zero f

/-- Naturality of `jacobsonTerm` along any additive map preserving the Lie bracket. -/
theorem map_jacobsonTerm_of_addMonoidHom {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    (f : L₁ →+ L₂) (hlie : ∀ a b : L₁, f ⁅a, b⁆ = ⁅f a, f b⁆) (p i : ℕ) (x y : L₁) :
    f (jacobsonTerm L₁ p i x y) = jacobsonTerm L₂ p i (f x) (f y) := by
  rw [jacobsonTerm_def, jacobsonTerm_def, map_nsmul,
    map_jacobsonScaledTerm_of_addMonoidHom f hlie p i x y]

/-- Naturality of `jacobsonSum` along any additive map preserving the Lie bracket. -/
theorem map_jacobsonSum_of_addMonoidHom {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    (f : L₁ →+ L₂) (hlie : ∀ a b : L₁, f ⁅a, b⁆ = ⁅f a, f b⁆) (p : ℕ) (x y : L₁) :
    f (jacobsonSum L₁ p x y) = jacobsonSum L₂ p (f x) (f y) := by
  rw [jacobsonSum_def, jacobsonSum_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_jacobsonTerm_of_addMonoidHom f hlie p i x y

end Naturality

end LieAlgebra

namespace LieHom

variable {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
  [LieRing L₂] [LieAlgebra R L₂]

/-- Naturality of `jacobsonScaledTerm` along a Lie algebra homomorphism. -/
theorem map_jacobsonScaledTerm (f : L₁ →ₗ⁅R⁆ L₂) (p i : ℕ) (x y : L₁) :
    f (LieAlgebra.jacobsonScaledTerm L₁ p i x y) =
      LieAlgebra.jacobsonScaledTerm L₂ p i (f x) (f y) :=
  LieAlgebra.map_jacobsonScaledTerm_of_addMonoidHom (f : L₁ →ₗ[R] L₂).toAddMonoidHom
    (fun a b ↦ f.map_lie a b) p i x y

/-- Naturality of `jacobsonTerm` along a Lie algebra homomorphism. -/
theorem map_jacobsonTerm (f : L₁ →ₗ⁅R⁆ L₂) (p i : ℕ) (x y : L₁) :
    f (LieAlgebra.jacobsonTerm L₁ p i x y) =
      LieAlgebra.jacobsonTerm L₂ p i (f x) (f y) :=
  LieAlgebra.map_jacobsonTerm_of_addMonoidHom (f : L₁ →ₗ[R] L₂).toAddMonoidHom
    (fun a b ↦ f.map_lie a b) p i x y

/-- Naturality of `jacobsonSum` along a Lie algebra homomorphism. -/
theorem map_jacobsonSum (f : L₁ →ₗ⁅R⁆ L₂) (p : ℕ) (x y : L₁) :
    f (LieAlgebra.jacobsonSum L₁ p x y) = LieAlgebra.jacobsonSum L₂ p (f x) (f y) :=
  LieAlgebra.map_jacobsonSum_of_addMonoidHom (f : L₁ →ₗ[R] L₂).toAddMonoidHom
    (fun a b ↦ f.map_lie a b) p x y

end LieHom

namespace LieAlgebra

section AssociativeBinomial

attribute [local instance 100] LieRing.ofAssociativeRing

open Polynomial (C X)

private lemma derivative_linear_pow {A : Type*} [Ring A] (x y : A) :
    ∀ n : ℕ, Polynomial.derivative ((C x * X + C y) ^ n) =
      ∑ k ∈ Finset.range n, (C x * X + C y) ^ k * C x * (C x * X + C y) ^ (n - 1 - k)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, Polynomial.derivative_mul, derivative_linear_pow x y n,
      show Polynomial.derivative (C x * X + C y) = C x by simp, Finset.sum_mul,
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    refine congrArg (· + _) (Finset.sum_congr rfl fun k hk ↦ ?_)
    rw [Finset.mem_range] at hk
    rw [show n - k = n - 1 - k + 1 by omega, pow_succ, mul_assoc, mul_assoc]

private lemma ad_linear_poly_C_mul_X_pow {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (x y a : A) (m : ℕ) :
    LieAlgebra.ad R (Polynomial A) (C x * X + C y) (C a * X ^ m) =
      C ⁅x, a⁆ * X ^ (m + 1) + C ⁅y, a⁆ * X ^ m := by
  have hXc : Commute (X : Polynomial A) (C a) := Polynomial.commute_X (C a)
  have hXmc : Commute (X ^ m : Polynomial A) (C x) := (Polynomial.commute_X (C x)).pow_left m
  have hXmy : Commute (X ^ m : Polynomial A) (C y) := (Polynomial.commute_X (C y)).pow_left m
  rw [ad_apply, Ring.lie_def, add_mul, mul_add]
  have h1 : C x * X * (C a * X ^ m) - C a * X ^ m * (C x * X) = C ⁅x, a⁆ * X ^ (m + 1) := by
    calc C x * X * (C a * X ^ m) - C a * X ^ m * (C x * X)
        = C x * (X * C a) * X ^ m - C a * (X ^ m * C x) * X := by simp only [mul_assoc]
      _ = C x * (C a * X) * X ^ m - C a * (C x * X ^ m) * X := by rw [hXc.eq, hXmc.eq]
      _ = (C x * C a) * (X * X ^ m) - (C a * C x) * (X ^ m * X) := by simp only [mul_assoc]
      _ = C (x * a) * X ^ (m + 1) - C (a * x) * X ^ (m + 1) := by
          rw [← Polynomial.C_mul, ← Polynomial.C_mul, ← pow_succ', ← pow_succ]
      _ = C ⁅x, a⁆ * X ^ (m + 1) := by rw [← sub_mul, ← Polynomial.C_sub]; rfl
  have h2 : C y * (C a * X ^ m) - C a * X ^ m * C y = C ⁅y, a⁆ * X ^ m := by
    calc C y * (C a * X ^ m) - C a * X ^ m * C y
        = C y * C a * X ^ m - C a * (X ^ m * C y) := by simp only [mul_assoc]
      _ = C y * C a * X ^ m - C a * C y * X ^ m := by rw [hXmy.eq, ← mul_assoc]
      _ = C ⁅y, a⁆ * X ^ m := by
          rw [← sub_mul, ← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_sub]; rfl
  rw [add_sub_add_comm, h1, h2]

private lemma ad_linear_poly_pow_C {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (x y z : A) :
    ∀ r : ℕ, (LieAlgebra.ad R (Polynomial A) (C x * X + C y) ^ r) (C z) =
      ∑ w : Fin r → Bool,
        C (List.foldr (fun b acc ↦ ⁅if b then x else y, acc⁆) z (List.ofFn w)) *
          X ^ (Finset.univ.filter fun k : Fin r ↦ w k = true).card
  | 0 => by simp
  | r + 1 => by
    rw [pow_succ', mul_apply_eq_comp, ad_linear_poly_pow_C x y z r, map_sum]
    have hstep : ∀ w : Fin r → Bool,
        LieAlgebra.ad R (Polynomial A) (C x * X + C y)
          (C (List.foldr (fun b acc ↦ ⁅if b then x else y, acc⁆) z (List.ofFn w)) *
            X ^ (Finset.univ.filter fun k : Fin r ↦ w k = true).card) =
          ∑ b : Bool,
            C (List.foldr (fun b' acc ↦ ⁅if b' then x else y, acc⁆) z (b :: List.ofFn w)) *
              X ^ ((if b = true then 1 else 0) +
                (Finset.univ.filter fun k : Fin r ↦ w k = true).card) := fun w ↦ by
      rw [ad_linear_poly_C_mul_X_pow, Fintype.sum_bool]; simp [Nat.add_comm 1]
    simp_rw [hstep]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    let e : Bool × (Fin r → Bool) ≃ (Fin (r + 1) → Bool) :=
      { toFun := fun bw ↦ Fin.cons bw.1 bw.2, invFun := fun w' ↦ (w' 0, Fin.tail w')
        left_inv := fun _ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
        right_inv := fun _ ↦ funext (Fin.cases rfl (fun _ ↦ rfl)) }
    let f : Bool × (Fin r → Bool) → Polynomial A := fun bw ↦
      C (List.foldr (fun b' acc ↦ ⁅if b' then x else y, acc⁆) z (bw.1 :: List.ofFn bw.2)) *
        X ^ ((if bw.1 = true then 1 else 0) +
          (Finset.univ.filter fun k : Fin r ↦ bw.2 k = true).card)
    let g : (Fin (r + 1) → Bool) → Polynomial A := fun w' ↦
      C (List.foldr (fun b' acc ↦ ⁅if b' then x else y, acc⁆) z (List.ofFn w')) *
        X ^ (Finset.univ.filter fun k : Fin (r + 1) ↦ w' k = true).card
    refine Fintype.sum_equiv e f g fun ⟨b, w⟩ ↦ ?_
    simp only [f, g, e, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    congr 2
    conv_rhs => rw [Finset.card_filter, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [Finset.card_filter]

private lemma coeff_linear_pow_bounds {A : Type*} [Ring A] (x y : A) :
    ∀ n : ℕ, ((C x * X + C y) ^ n).coeff n = x ^ n ∧
      ∀ k > n, ((C x * X + C y) ^ n).coeff k = 0
  | 0 => ⟨by simp, fun k hk ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; simp [Polynomial.coeff_one]⟩
  | n + 1 => by
    obtain ⟨ihn, ihgt⟩ := coeff_linear_pow_bounds x y n
    have hmul (k : ℕ) : ((C x * X + C y) ^ (n + 1)).coeff (k + 1) =
        ((C x * X + C y) ^ n).coeff k * x + ((C x * X + C y) ^ n).coeff (k + 1) * y := by
      rw [pow_succ, mul_add, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_C, Polynomial.coeff_mul_C]
    refine ⟨by rw [hmul n, ihn, ihgt (n + 1) (Nat.lt_succ_self n), zero_mul, add_zero, pow_succ],
      fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [hmul m, ihgt m (by omega), ihgt (m + 1) (by omega), zero_mul, zero_mul, add_zero]

/-- **Jacobson's associative binomial formula**: in any associative `R`-algebra `A` over a
commutative ring `R` of prime characteristic `p`,
`(x + y) ^ p = x ^ p + y ^ p + jacobsonSum A p x y`. -/
theorem add_pow_prime_eq_add_jacobsonSum {R A : Type*} [CommRing R] {p : ℕ} [CharP R p]
    [Fact p.Prime] [Ring A] [Algebra R A] (x y : A) :
    (x + y) ^ p = x ^ p + y ^ p + jacobsonSum A p x y := by
  have hp : p.Prime := Fact.out; have hExpR : ExpChar R p := ExpChar.prime hp
  set u : Polynomial A := C x * X + C y; set P : Polynomial A := u ^ p
  have hneg1 : (-1 : R) ^ (p - 1) = 1 := hp.eq_two_or_odd'.elim
    (fun h2 ↦ by subst h2; exact (pow_one (-1 : R)).trans (CharTwo.neg_eq (1 : R)))
    (fun hodd ↦ Even.neg_one_pow (Nat.Odd.sub_odd hodd odd_one))
  have had_eq_deriv : (LieAlgebra.ad R (Polynomial A) u ^ (p - 1)) (C x) =
      Polynomial.derivative P := by
    rw [TauCeti.LieAlgebra.ad_pow_apply u (C x) (p - 1), derivative_linear_pow x y p,
      Nat.sub_add_cancel hp.one_lt.le]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    have hchoose : (((p - 1).choose k : ℕ) : R) = (-1 : R) ^ k := by
      simpa only [pow_one] using ExpChar.natCast_choose_expChar_pow_sub_one p 1 (by simpa using hk)
    have hneg : (-u) ^ (p - 1 - k) = ((-1 : R) ^ (p - 1 - k)) • u ^ (p - 1 - k) := by
      rw [neg_eq_neg_one_mul, Commute.mul_pow (Commute.neg_one_left u), ← Int.cast_one,
        ← Int.cast_neg, ← Int.cast_pow, ← zsmul_eq_mul, ← Int.cast_smul_eq_zsmul R]; simp
    rw [← Nat.cast_smul_eq_nsmul R, hchoose, hneg, mul_smul_comm, smul_smul, ← pow_add,
      Nat.add_sub_of_le (by omega : k ≤ p - 1), hneg1, one_smul]
  have had_eq_fold : (LieAlgebra.ad R (Polynomial A) u ^ (p - 1)) (C x) =
      ∑ w : Fin (p - 2) → Bool,
        C (List.foldr (fun b acc ↦ ⁅if b then x else y, acc⁆) ⁅y, x⁆ (List.ofFn w)) *
          X ^ (Finset.univ.filter fun k : Fin (p - 2) ↦ w k = true).card := by
    have hpred : p - 1 = (p - 2) + 1 := by have := hp.two_le; omega
    have had1 : LieAlgebra.ad R (Polynomial A) u (C x) = C ⁅y, x⁆ := by
      rw [ad_apply, Ring.lie_def, add_mul, mul_add, mul_assoc, (Polynomial.commute_X (C x)).eq,
        ← mul_assoc (C x) (C x) X, mul_assoc (C x) (C x) X, add_sub_add_left_eq_sub,
        ← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_sub]; rfl
    rw [hpred, pow_succ, mul_apply_eq_comp, had1, ad_linear_poly_pow_C]
  have hmid : ∀ i ∈ Finset.Ico 1 p, P.coeff i = jacobsonTerm A p i x y := fun i hi ↦ by
    rw [Finset.mem_Ico] at hi
    have hcoeff_eq : (i : R) • P.coeff i = jacobsonScaledTerm A p i x y := by
      have hderiv := congrArg (fun f : Polynomial A ↦ f.coeff (i - 1))
        (had_eq_deriv.symm.trans had_eq_fold)
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hi.1, ← Nat.cast_succ,
        Nat.succ_eq_add_one, Nat.sub_add_cancel hi.1, show P.coeff i * ((i : ℕ) : A) =
          (i : R) • P.coeff i by rw [← map_natCast (algebraMap R A), ← Algebra.commutes,
            ← Algebra.smul_def, Nat.cast_smul_eq_nsmul], Polynomial.finsetSum_coeff] at hderiv
      rw [hderiv, jacobsonScaledTerm_def, ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs <;> first | rfl | omega
    have hcop : i.Coprime p := (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have := Nat.le_of_dvd hi.1 hdvd; omega).symm
    have hinv_mul : (((i : ZMod p)⁻¹.val : ℕ) : R) * (i : R) = 1 := by
      simpa using congrArg (ZMod.castHom (dvd_refl p) R)
        (show (((i : ZMod p)⁻¹.val * i : ℕ) : ZMod p) = 1 by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm, ZMod.coe_mul_inv_eq_one i hcop])
    calc P.coeff i = ((((i : ZMod p)⁻¹.val : ℕ) : R) * (i : R)) • P.coeff i := by
          rw [hinv_mul, one_smul]
      _ = jacobsonTerm A p i x y := by
          rw [← smul_smul, hcoeff_eq, Nat.cast_smul_eq_nsmul]; rfl
  have hconst : P.coeff 0 = y ^ p := by
    change ((C x * X + C y) ^ p).coeff 0 = y ^ p
    rw [← Polynomial.constantCoeff_apply, map_pow, map_add, map_mul]
    simp [Polynomial.constantCoeff_apply]
  have htop : P.coeff p = x ^ p := (coeff_linear_pow_bounds x y p).1
  have hdeg : P.natDegree < p + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      (coeff_linear_pow_bounds x y p).2)
  let ev1 : Polynomial A →+* A := Polynomial.eval₂RingHom' (RingHom.id A) 1
    fun _ ↦ Commute.one_right _
  have hev1 : ev1 P = (x + y) ^ p := by
    change ev1 ((C x * X + C y) ^ p) = (x + y) ^ p
    rw [map_pow, map_add, map_mul]
    simp only [ev1, Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_C, Polynomial.eval₂_X,
      RingHom.id_apply, mul_one]
  have hsum : ev1 P = ∑ i ∈ Finset.range (p + 1), P.coeff i := by
    conv_lhs => rw [Polynomial.as_sum_range' P (p + 1) hdeg, map_sum]
    simp [ev1, Polynomial.eval₂RingHom'_apply]
  have hsplit : ∑ i ∈ Finset.range (p + 1), P.coeff i =
      P.coeff 0 + (∑ i ∈ Finset.Ico 1 p, P.coeff i) + P.coeff p := by
    rw [Finset.sum_range_succ, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hp.pos,
      add_assoc]
  rw [← hev1, hsum, hsplit, hconst, htop, jacobsonSum_def, Finset.sum_congr rfl hmid]; abel

end AssociativeBinomial

end LieAlgebra

/-- A **restricted Lie algebra** (`p`-Lie algebra) over a commutative ring `R` of prime
characteristic `p`: a Lie algebra `L` equipped with a `p`-map `pMap : L → L` satisfying
`p`-semilinearity, the adjoint power law `⁅x, pMap y⁆ = (fun z ↦ ⁅z, y⁆)^[p] x`, and
Jacobson's addition formula `pMap (x + y) = pMap x + pMap y + jacobsonSum L p x y`. -/
class RestrictedLieAlgebra (R : Type*) (p : ℕ) (L : Type*)
    [CommRing R] [CharP R p] [Fact p.Prime] [LieRing L] [LieAlgebra R L] where
  /-- The restricted `p`-operation `x ↦ x^[p]`. -/
  pMap : L → L
  /-- Axiom (R1): `p`-semilinearity `pMap (c • x) = c ^ p • pMap x`. -/
  pMap_smul' : ∀ (c : R) (x : L), pMap (c • x) = c ^ p • pMap x
  /-- Axiom (R2): adjoint power law `⁅x, pMap y⁆ = (fun z ↦ ⁅z, y⁆)^[p] x`. -/
  lie_pMap' : ∀ x y : L, ⁅x, pMap y⁆ = (fun z ↦ ⁅z, y⁆)^[p] x
  /-- Axiom (R3): Jacobson's addition formula
  `pMap (x + y) = pMap x + pMap y + jacobsonSum L p x y`. -/
  pMap_add' : ∀ x y : L, pMap (x + y) = pMap x + pMap y + LieAlgebra.jacobsonSum L p x y

namespace RestrictedLieAlgebra

/-- Ergonomic `p`-map wrapper keeping `[CharP R p]` and `[Fact p.Prime]` as instance-implicit
arguments so Lean synthesizes them directly on global instances such as `Derivation R A A`. -/
@[reducible]
def pOp {R : Type*} {p : ℕ} {L : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    [LieRing L] [LieAlgebra R L] [RestrictedLieAlgebra R p L] (x : L) : L :=
  pMap (R := R) (p := p) x

private lemma neg_eq_self_of_charTwo {R M : Type*} [CommRing R] [CharP R 2]
    [AddCommGroup M] [Module R M] (z : M) : -z = z :=
  (eq_neg_of_add_eq_zero_left (by rw [← two_smul R, CharTwo.two_eq_zero, zero_smul])).symm

private lemma iterate_lie_right_eq_ad_pow {R L : Type*} [CommRing R] {p : ℕ} [CharP R p]
    [Fact p.Prime] [LieRing L] [LieAlgebra R L] (x y : L) :
    (fun z ↦ ⁅z, y⁆)^[p] x = -((LieAlgebra.ad R L y ^ p) x) := by
  have hiter : ∀ m : ℕ, (fun z ↦ ⁅z, y⁆)^[m] x = (-1 : R) ^ m • (LieAlgebra.ad R L y ^ m) x :=
    fun m ↦ by induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, smul_lie, ← lie_skew _ y, ← LieAlgebra.ad_apply R]
      conv_rhs => rw [pow_succ' (-1 : R), pow_succ' (LieAlgebra.ad R L y), mul_apply_eq_comp]
      rw [← neg_one_smul R ((LieAlgebra.ad R L y) (((LieAlgebra.ad R L y ^ m) x))),
        smul_comm ((-1 : R) ^ m), smul_smul]
  rw [hiter p]
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hodd
  · rw [neg_one_sq, one_smul, neg_eq_self_of_charTwo (R := R)]
  · rw [Odd.neg_one_pow hodd, neg_one_smul]

section BasicAPI

variable {R : Type*} {p : ℕ} {L : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
  [LieRing L] [LieAlgebra R L] [RestrictedLieAlgebra R p L]

@[simp, grind =] theorem pMap_smul (c : R) (x : L) :
    pMap (R := R) (p := p) (c • x) = c ^ p • pMap (R := R) (p := p) x := pMap_smul' c x

@[simp, grind =] theorem pMap_zero : pMap (R := R) (p := p) (0 : L) = 0 := by
  have h := pMap_smul (R := R) (p := p) (0 : R) (0 : L)
  rwa [zero_smul, zero_pow (Fact.out : p.Prime).ne_zero, zero_smul] at h

@[simp, grind =] theorem lie_pMap (x y : L) :
    ⁅x, pMap (R := R) (p := p) y⁆ = (fun z ↦ ⁅z, y⁆)^[p] x := lie_pMap' x y

@[simp, grind =] theorem pMap_add (x y : L) :
    pMap (R := R) (p := p) (x + y) =
      pMap (R := R) (p := p) x + pMap (R := R) (p := p) y + LieAlgebra.jacobsonSum L p x y :=
  pMap_add' x y

@[simp, grind =] theorem pMap_neg (x : L) :
    pMap (R := R) (p := p) (-x) = -pMap (R := R) (p := p) x := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hodd
  · have h := pMap_add (R := R) (p := 2) x (-x)
    simp only [add_neg_cancel, pMap_zero, LieAlgebra.jacobsonSum_neg_self, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  · rw [← neg_one_smul R x, pMap_smul, Odd.neg_one_pow hodd, neg_one_smul]

@[simp, grind =] theorem pMap_sub (x y : L) :
    pMap (R := R) (p := p) (x - y) =
      pMap (R := R) (p := p) x - pMap (R := R) (p := p) y + LieAlgebra.jacobsonSum L p x (-y) := by
  rw [sub_eq_add_neg, pMap_add, pMap_neg, sub_eq_add_neg]

/-- Adjoint power identity `LieAlgebra.ad R L (pMap y) = LieAlgebra.ad R L y ^ p`. -/
@[simp, grind =] theorem ad_pMap (y : L) :
    LieAlgebra.ad R L (pMap (R := R) (p := p) y) = LieAlgebra.ad R L y ^ p := by
  ext x
  rw [LieAlgebra.ad_apply, ← neg_inj, lie_skew, lie_pMap, iterate_lie_right_eq_ad_pow (R := R)]

/-- Evaluation form of `RestrictedLieAlgebra.ad_pMap`: `⁅pMap y, x⁆ = (ad R L y ^ p) x`. -/
theorem pMap_lie (y x : L) :
    ⁅pMap (R := R) (p := p) y, x⁆ = (LieAlgebra.ad R L y ^ p) x := by
  rw [← LieAlgebra.ad_apply R, ad_pMap]

end BasicAPI

private lemma charTwo_nsmul_two (R : Type*) {L : Type*} [CommRing R] [CharP R 2]
    [LieRing L] [LieAlgebra R L] (z : L) : 2 • z = 0 := by
  rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_smul]

section CharTwo

variable {R : Type*} {L : Type*} [CommRing R] [CharP R 2]
  [LieRing L] [LieAlgebra R L] [RestrictedLieAlgebra R 2 L]

/-- In characteristic `2`, `pMap (x + y) = pMap x + pMap y + ⁅x, y⁆`. -/
theorem pMap_add_charTwo (x y : L) :
    pMap (R := R) (p := 2) (x + y) =
      pMap (R := R) (p := 2) x + pMap (R := R) (p := 2) y + ⁅x, y⁆ := by
  rw [pMap_add, LieAlgebra.jacobsonSum_two_eq_lie (charTwo_nsmul_two R)]

/-- In characteristic `2`, `pMap (x - y) = pMap x + pMap y + ⁅x, y⁆`. -/
theorem pMap_sub_charTwo (x y : L) :
    pMap (R := R) (p := 2) (x - y) =
      pMap (R := R) (p := 2) x + pMap (R := R) (p := 2) y + ⁅x, y⁆ := by
  rw [sub_eq_add_neg, neg_eq_self_of_charTwo (R := R) y, pMap_add_charTwo]

/-- In characteristic `2`, `pMap` on a `Finset` sum expands into diagonal `pMap` terms plus
ordered pairwise brackets `⁅f i, f j⁆` (`i < j`). -/
theorem pMap_sum_charTwo {ι : Type*} [LinearOrder ι] (s : Finset ι) (f : ι → L) :
    pMap (R := R) (p := 2) (∑ i ∈ s, f i) =
      (∑ i ∈ s, pMap (R := R) (p := 2) (f i)) +
        ∑ i ∈ s, ∑ j ∈ s.filter (i < ·), ⁅f i, f j⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hlt : ¬ (a < a) := lt_irrefl a
    rw [Finset.sum_insert ha, pMap_add_charTwo, ih, Finset.sum_insert ha, Finset.sum_insert ha,
      Finset.filter_insert, ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
    have hsplit : ⁅f a, ∑ i ∈ s, f i⁆ =
        (∑ j ∈ s.filter (a < ·), ⁅f a, f j⁆) + ∑ i ∈ s.filter (· < a), ⁅f i, f a⁆ := by
      rw [lie_sum]
      have hdisj : Disjoint (s.filter (a < ·)) (s.filter (· < a)) :=
        Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ (lt_asymm h1 h2).elim
      have hunion : s.filter (a < ·) ∪ s.filter (· < a) = s := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hi ↦ ?_⟩
        rcases lt_trichotomy a i with h | rfl | h
        · exact Or.inl ⟨hi, h⟩
        · exact absurd hi ha
        · exact Or.inr ⟨hi, h⟩
      conv_lhs => rw [← hunion, Finset.sum_union hdisj]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← lie_skew (f i) (f a), neg_eq_self_of_charTwo (R := R)]
    have hother : ∑ i ∈ s, ∑ j ∈ (insert a s).filter (i < ·), ⁅f i, f j⁆ =
        (∑ i ∈ s, ∑ j ∈ s.filter (i < ·), ⁅f i, f j⁆) +
          ∑ i ∈ s.filter (· < a), ⁅f i, f a⁆ := by
      have hterm : ∀ i ∈ s, ∑ j ∈ (insert a s).filter (i < ·), ⁅f i, f j⁆ =
          (∑ j ∈ s.filter (i < ·), ⁅f i, f j⁆) + if i < a then ⁅f i, f a⁆ else 0 := by
        intro i _; rw [Finset.filter_insert]
        split_ifs with hia
        · rw [Finset.sum_insert (fun h ↦ ha (Finset.mem_filter.mp h).1), add_comm]
        · rw [add_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_filter]
    rw [hsplit, hother]; abel

/-- Specialization of `RestrictedLieAlgebra.pMap_sum_charTwo` to `Finset.range n`. -/
theorem pMap_sum_range_charTwo (n : ℕ) (f : ℕ → L) :
    pMap (R := R) (p := 2) (∑ i ∈ Finset.range n, f i) =
      (∑ i ∈ Finset.range n, pMap (R := R) (p := 2) (f i)) +
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico (i + 1) n, ⁅f i, f j⁆ := by
  rw [pMap_sum_charTwo]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega

end CharTwo

section Constructors

private lemma lie_pMap_of_ad_pMap {R : Type*} {p : ℕ} {L : Type*} [CommRing R] [CharP R p]
    [Fact p.Prime] [LieRing L] [LieAlgebra R L] {f : L → L}
    (had : ∀ y : L, LieAlgebra.ad R L (f y) = LieAlgebra.ad R L y ^ p) :
    ∀ x y : L, ⁅x, f y⁆ = (fun z ↦ ⁅z, y⁆)^[p] x := fun x y ↦ by
  rw [← lie_skew x (f y), ← neg_inj, neg_neg, ← LieAlgebra.ad_apply R, had y,
    iterate_lie_right_eq_ad_pow (R := R), neg_neg]

/-- Alternative constructor for `RestrictedLieAlgebra R p L` taking the adjoint identity
`LieAlgebra.ad R L (f y) = LieAlgebra.ad R L y ^ p` in place of `lie_pMap'`. -/
@[instance_reducible]
def ofPMap (R : Type*) (p : ℕ) (L : Type*) [CommRing R] [CharP R p] [Fact p.Prime]
    [LieRing L] [LieAlgebra R L]
    (f : L → L) (hsmul : ∀ (c : R) (x : L), f (c • x) = c ^ p • f x)
    (had : ∀ y : L, LieAlgebra.ad R L (f y) = LieAlgebra.ad R L y ^ p)
    (hadd : ∀ x y : L, f (x + y) = f x + f y + LieAlgebra.jacobsonSum L p x y) :
    RestrictedLieAlgebra R p L where
  pMap := f
  pMap_smul' := hsmul
  lie_pMap' := by exact lie_pMap_of_ad_pMap had
  pMap_add' := hadd

/-- In a Lie algebra whose adjoint representation `LieAlgebra.ad R L` is injective, the adjoint
power identity `⁅x, f y⁆ = (fun z ↦ ⁅z, y⁆)^[p] x` automatically forces `p`-semilinearity. -/
theorem pMap_smul_of_ad_injective {R : Type*} {p : ℕ} {L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] (hinj : Function.Injective (LieAlgebra.ad R L))
    (f : L → L) (hlie : ∀ x y : L, ⁅x, f y⁆ = (fun z ↦ ⁅z, y⁆)^[p] x) (c : R) (y : L) :
    f (c • y) = c ^ p • f y := by
  have hiter : ∀ (m : ℕ) (x : L), (fun z ↦ ⁅z, c • y⁆)^[m] x = c ^ m • (fun z ↦ ⁅z, y⁆)^[m] x :=
    fun m ↦ by induction m with
    | zero => simp
    | succ m ih =>
      intro x; rw [Function.iterate_succ_apply', ih, lie_smul, smul_lie,
        Function.iterate_succ_apply', smul_smul, pow_succ']
  apply hinj; ext x
  rw [LieAlgebra.ad_apply, LieAlgebra.ad_apply, ← lie_skew (f (c • y)), ← lie_skew (c ^ p • f y),
    hlie x (c • y), hiter p x, ← hlie x y, lie_smul]

/-- In a Lie algebra whose adjoint representation `LieAlgebra.ad R L` is injective, the adjoint
power identity `⁅x, f y⁆ = (fun z ↦ ⁅z, y⁆)^[p] x` automatically forces Jacobson's addition
formula `f (x + y) = f x + f y + jacobsonSum L p x y`. -/
theorem pMap_add_of_ad_injective {R : Type*} {p : ℕ} {L : Type*} [CommRing R] [CharP R p]
    [Fact p.Prime] [LieRing L] [LieAlgebra R L] (hinj : Function.Injective (LieAlgebra.ad R L))
    (f : L → L) (hlie : ∀ x y : L, ⁅x, f y⁆ = (fun z ↦ ⁅z, y⁆)^[p] x) (x y : L) :
    f (x + y) = f x + f y + LieAlgebra.jacobsonSum L p x y := by
  have had : ∀ z : L, LieAlgebra.ad R L (f z) = LieAlgebra.ad R L z ^ p := fun z ↦ by
    ext w
    rw [LieAlgebra.ad_apply, ← neg_inj, lie_skew, hlie w z, iterate_lie_right_eq_ad_pow (R := R)]
  apply hinj
  let _ := LieRing.ofAssociativeRing (A := Module.End R L)
  have hexp := LieAlgebra.add_pow_prime_eq_add_jacobsonSum (R := R) (p := p)
    (LieAlgebra.ad R L x) (LieAlgebra.ad R L y)
  rw [map_add, map_add, had (x + y), map_add, hexp, had x, had y,
    ← (LieAlgebra.ad R L).map_jacobsonSum p x y]

/-- **Jacobson's centerless theorem**: whenever `LieAlgebra.ad R L` is injective, any map `f`
satisfying `⁅x, f y⁆ = (fun z ↦ ⁅z, y⁆)^[p] x` automatically satisfies all three axioms of a
restricted Lie algebra. -/
@[instance_reducible]
def ofCenterless (R : Type*) (p : ℕ) (L : Type*) [CommRing R] [CharP R p] [Fact p.Prime]
    [LieRing L] [LieAlgebra R L] (hinj : Function.Injective (LieAlgebra.ad R L))
    (f : L → L) (hlie : ∀ x y : L, ⁅x, f y⁆ = (fun z ↦ ⁅z, y⁆)^[p] x) :
    RestrictedLieAlgebra R p L where
  pMap := f
  pMap_smul' := by exact pMap_smul_of_ad_injective hinj f hlie
  lie_pMap' := hlie
  pMap_add' := by exact pMap_add_of_ad_injective hinj f hlie

/-- Specialization of `RestrictedLieAlgebra.ofCenterless` to faithful self-modules
`[LieModule.IsFaithful R L L]`. -/
@[instance_reducible]
def ofFaithful (R : Type*) (p : ℕ) (L : Type*) [CommRing R] [CharP R p] [Fact p.Prime]
    [LieRing L] [LieAlgebra R L] [LieModule.IsFaithful R L L]
    (f : L → L) (hlie : ∀ x y : L, ⁅x, f y⁆ = (fun z ↦ ⁅z, y⁆)^[p] x) :
    RestrictedLieAlgebra R p L :=
  ofCenterless R p L LieModule.IsFaithful.injective_toEnd f hlie

end Constructors

section WithPMap

/-- Type synonym equipping a Lie algebra `L` with a specified candidate `p`-map `f : L → L`,
avoiding typeclass diamonds with any pre-existing `RestrictedLieAlgebra` instance on `L`. -/
@[nolint unusedArguments]
structure WithPMap (L : Type*) (f : L → L) where
  /-- Underlying element of `L`. -/
  toVal : L

namespace WithPMap

variable {L : Type*} {f : L → L}

@[ext] theorem ext {x y : WithPMap L f} (h : x.toVal = y.toVal) : x = y := by
  cases x; cases y; congr

/-- Underlying equivalence `WithPMap L f ≃ L`. -/
def equiv (L : Type*) (f : L → L) : WithPMap L f ≃ L where
  toFun x := x.toVal; invFun v := ⟨v⟩; left_inv _ := rfl; right_inv _ := rfl

instance [AddCommGroup L] : AddCommGroup (WithPMap L f) := (equiv L f).addCommGroup
@[simp] theorem toVal_zero [AddCommGroup L] : (0 : WithPMap L f).toVal = 0 := rfl
@[simp] theorem toVal_add [AddCommGroup L] (x y : WithPMap L f) :
    (x + y).toVal = x.toVal + y.toVal := rfl
@[simp] theorem toVal_neg [AddCommGroup L] (x : WithPMap L f) : (-x).toVal = -x.toVal := rfl
@[simp] theorem toVal_sub [AddCommGroup L] (x y : WithPMap L f) :
    (x - y).toVal = x.toVal - y.toVal := rfl

instance {R : Type*} [CommRing R] [AddCommGroup L] [Module R L] : Module R (WithPMap L f) :=
  { equiv L f with map_add' _ _ := rfl : WithPMap L f ≃+ L }.module R

@[simp] theorem toVal_smul {R : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (c : R) (x : WithPMap L f) : (c • x).toVal = c • x.toVal := rfl

instance [LieRing L] : Bracket (WithPMap L f) (WithPMap L f) := ⟨fun x y ↦ ⟨⁅x.toVal, y.toVal⁆⟩⟩

@[simp] theorem toVal_bracket [LieRing L] (x y : WithPMap L f) :
    ⁅x, y⁆.toVal = ⁅x.toVal, y.toVal⁆ := rfl

instance [LieRing L] : LieRing (WithPMap L f) where
  add_lie _ _ _ := ext (add_lie _ _ _)
  lie_add _ _ _ := ext (lie_add _ _ _)
  lie_self _ := ext (lie_self _)
  leibniz_lie _ _ _ := ext (leibniz_lie _ _ _)

instance {R : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] : LieAlgebra R (WithPMap L f) where
  lie_smul _ _ _ := ext (lie_smul _ _ _)

/-- Canonical Lie algebra equivalence `WithPMap L f ≃ₗ⁅R⁆ L`. -/
def lieEquiv (R : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] : WithPMap L f ≃ₗ⁅R⁆ L where
  toFun x := x.toVal; map_add' _ _ := rfl; map_smul' _ _ := rfl; map_lie' := rfl
  invFun v := ⟨v⟩; left_inv _ := rfl; right_inv _ := rfl

@[simp, grind =] theorem lieEquiv_apply {R : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x : WithPMap L f) : lieEquiv R x = x.toVal := rfl

@[simp, grind =] theorem lieEquiv_symm_apply {R : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (v : L) : (lieEquiv R (f := f)).symm v = ⟨v⟩ := rfl

/-- Equip `WithPMap L f` with `RestrictedLieAlgebra R p (WithPMap L f)` from explicit axiom
proofs on `f`. -/
@[instance_reducible]
def restrictedLieAlgebra (R : Type*) (p : ℕ) [CommRing R] [CharP R p] [Fact p.Prime]
    [LieRing L] [LieAlgebra R L]
    (hsmul : ∀ (c : R) (x : L), f (c • x) = c ^ p • f x)
    (hlie : ∀ x y : L, ⁅x, f y⁆ = (fun z ↦ ⁅z, y⁆)^[p] x)
    (hadd : ∀ x y : L, f (x + y) = f x + f y + LieAlgebra.jacobsonSum L p x y) :
    RestrictedLieAlgebra R p (WithPMap L f) where
  pMap x := ⟨f x.toVal⟩
  pMap_smul' c x := by exact ext (hsmul c x.toVal)
  lie_pMap' x y := by
    apply ext
    have hiter : ∀ m : ℕ, ((fun z ↦ ⁅z, y⁆)^[m] x).toVal = (fun z ↦ ⁅z, y.toVal⁆)^[m] x.toVal :=
      fun m ↦ by induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', toVal_bracket, ih]
    rw [toVal_bracket, hiter p]; exact hlie x.toVal y.toVal
  pMap_add' x y := by
    apply ext
    have hjac : (LieAlgebra.jacobsonSum (WithPMap L f) p x y).toVal =
        LieAlgebra.jacobsonSum L p x.toVal y.toVal :=
      (lieEquiv R (f := f)).toLieHom.map_jacobsonSum p x y
    rw [toVal_add, toVal_add, toVal_add, hjac]; exact hadd x.toVal y.toVal

/-- Equip `WithPMap L f` with `RestrictedLieAlgebra R p (WithPMap L f)` when `LieAlgebra.ad R L`
is injective and `f` satisfies `lie_pMap`. -/
@[instance_reducible]
def restrictedLieAlgebraOfCenterless (R : Type*) (p : ℕ) [CommRing R] [CharP R p] [Fact p.Prime]
    [LieRing L] [LieAlgebra R L] (hinj : Function.Injective (LieAlgebra.ad R L))
    (hlie : ∀ x y : L, ⁅x, f y⁆ = (fun z ↦ ⁅z, y⁆)^[p] x) :
    RestrictedLieAlgebra R p (WithPMap L f) :=
  restrictedLieAlgebra R p (pMap_smul_of_ad_injective hinj f hlie) hlie
    (pMap_add_of_ad_injective hinj f hlie)

end WithPMap

end WithPMap

section Instances

section Associative

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma expChar_of_algebra_nontrivial {R A : Type*} [CommRing R] {p : ℕ} [CharP R p]
    [Fact p.Prime] [Ring A] [Algebra R A] [Nontrivial A] : ExpChar A p := by
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast (algebraMap R A), CharP.cast_eq_zero, map_zero])
  exact ExpChar.prime Fact.out

/-- Canonical restricted Lie algebra structure on any associative `R`-algebra `A` with `p`-map
`x ↦ x ^ p` (under `LieRing.ofAssociativeRing`). -/
@[instance_reducible]
scoped instance (priority := 100) ofAssociative (R : Type*) (p : ℕ) (A : Type*)
    [CommRing R] [CharP R p] [Fact p.Prime] [Ring A] [Algebra R A] :
    RestrictedLieAlgebra R p A :=
  ofPMap R p A (· ^ p) (fun c x ↦ smul_pow c x p) (fun y ↦ by
    rcases subsingleton_or_nontrivial A with _ | _
    · exact Subsingleton.elim _ _
    · have : ExpChar A p := expChar_of_algebra_nontrivial (R := R) (p := p)
      simpa only [pow_one] using TauCeti.LieAlgebra.ad_pow_expChar_pow (R := R) p y 1)
    (LieAlgebra.add_pow_prime_eq_add_jacobsonSum (R := R) (p := p))

@[simp] theorem pMap_ofAssociative {R : Type*} {p : ℕ} {A : Type*} [CommRing R] [CharP R p]
    [Fact p.Prime] [Ring A] [Algebra R A] (x : A) :
    let _ := LieRing.ofAssociativeRing (A := A)
    let _ := ofAssociative R p A
    pMap (R := R) (p := p) x = x ^ p := rfl

end Associative

section Derivation

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma derivation_pow_leibniz {R A : Type*} [CommRing R] {p : ℕ} [CharP R p]
    [Fact p.Prime] [CommRing A] [Algebra R A] (D : Derivation R A A) (a b : A) :
    ((D : A →ₗ[R] A) ^ p) (a * b) =
      a • ((D : A →ₗ[R] A) ^ p) b + b • ((D : A →ₗ[R] A) ^ p) a := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  · have : ExpChar A p := expChar_of_algebra_nontrivial (R := R) (p := p)
    have hleib := (D.powExpChar p).leibniz' a b
    rw [_root_.pow_apply_eq_iterate, _root_.pow_apply_eq_iterate, _root_.pow_apply_eq_iterate]
    simpa only [Derivation.powExpChar_apply, Derivation.coeFn_coe] using hleib

/-- Global restricted Lie algebra instance on `Derivation R A A` for any commutative `R`-algebra
`A` when `[CommRing R] [CharP R p] [Fact p.Prime]`, with `pMap D = D ^ p` (agreeing with
`Derivation.powExpChar D p` when `[ExpChar A p]`). -/
instance instDerivation (R : Type*) (p : ℕ) (A : Type*) [CommRing R] [CharP R p]
    [Fact p.Prime] [CommRing A] [Algebra R A] :
    RestrictedLieAlgebra R p (Derivation R A A) :=
  ofPMap R p (Derivation R A A)
    (fun D ↦ Derivation.mk' ((D : A →ₗ[R] A) ^ p) (by exact derivation_pow_leibniz D))
    (fun c D ↦ by ext a; exact LinearMap.congr_fun (smul_pow c (D : Module.End R A) p) a)
    (fun D ↦ by
      rcases subsingleton_or_nontrivial A with _ | _
      · have : Subsingleton (Derivation R A A) :=
          ⟨fun D₁ D₂ ↦ Derivation.ext fun a ↦ Subsingleton.elim _ _⟩
        exact Subsingleton.elim _ _
      · have : ExpChar A p := expChar_of_algebra_nontrivial (R := R) (p := p)
        have hpow : Derivation.mk' ((D : A →ₗ[R] A) ^ p) (by exact derivation_pow_leibniz D) =
            D.powExpChar p := by
          ext a
          change ((D : A →ₗ[R] A) ^ p) a = (D.powExpChar p) a
          rw [Derivation.powExpChar_apply, _root_.pow_apply_eq_iterate (D : A →ₗ[R] A) p a]
          rfl
        rw [hpow]; exact D.ad_powExpChar p)
    (fun D₁ D₂ ↦ by
      let e : Derivation R A A →ₗ⁅R⁆ Module.End R A :=
        { toLinearMap := { toFun D := (D : A →ₗ[R] A), map_add' _ _ := rfl, map_smul' _ _ := rfl }
          map_lie' := rfl }
      ext a
      have hexp := LinearMap.congr_fun
        (LieAlgebra.add_pow_prime_eq_add_jacobsonSum (R := R) (p := p) (e D₁) (e D₂)) a
      have hmap : e (LieAlgebra.jacobsonSum (Derivation R A A) p D₁ D₂) =
          LieAlgebra.jacobsonSum (Module.End R A) p (e D₁) (e D₂) :=
        e.map_jacobsonSum p D₁ D₂
      change (((D₁ + D₂ : Derivation R A A) : A →ₗ[R] A) ^ p) a =
        ((D₁ : A →ₗ[R] A) ^ p) a + ((D₂ : A →ₗ[R] A) ^ p) a +
          e (LieAlgebra.jacobsonSum (Derivation R A A) p D₁ D₂) a
      rw [hmap]
      exact hexp)

@[simp] theorem toLinearMap_pMap_derivation {R A : Type*} {p : ℕ} [CommRing R] [CharP R p]
    [Fact p.Prime] [CommRing A] [Algebra R A] (D : Derivation R A A) :
    ((@pMap R p (Derivation R A A) _ inferInstance inferInstance _ _ _ D :
      Derivation R A A) : A →ₗ[R] A) = (D : A →ₗ[R] A) ^ p := rfl

@[simp, grind =] theorem pMap_derivation_apply {R A : Type*} {p : ℕ} [CommRing R] [CharP R p]
    [Fact p.Prime] [CommRing A] [Algebra R A] (D : Derivation R A A) (a : A) :
    (@pMap R p (Derivation R A A) _ inferInstance inferInstance _ _ _ D) a =
      (D : A → A)^[p] a :=
  _root_.pow_apply_eq_iterate (D : A →ₗ[R] A) p a

theorem pMap_derivation_eq_powExpChar {R A : Type*} {p : ℕ} [CommRing R] [CharP R p]
    [Fact p.Prime] [CommRing A] [Algebra R A] [ExpChar A p] (D : Derivation R A A) :
    @pMap R p (Derivation R A A) _ inferInstance inferInstance _ _ _ D = D.powExpChar p := by
  ext a; rw [pMap_derivation_apply, Derivation.powExpChar_apply]

/-- Global restricted Lie algebra instance on `TauCeti.derivationLieAlgebra R B` for any
non-unital non-associative `R`-algebra `B` over `[CommRing R] [CharP R p] [Fact p.Prime]`. -/
instance instDerivationLieAlgebra (R : Type*) (p : ℕ) (B : Type*) [CommRing R] [CharP R p]
    [Fact p.Prime] [NonUnitalNonAssocRing B] [Module R B] [SMulCommClass R B B]
    [IsScalarTower R B B] :
    RestrictedLieAlgebra R p (TauCeti.derivationLieAlgebra R B) :=
  have : ExpChar R p := ExpChar.prime Fact.out
  ofPMap R p (TauCeti.derivationLieAlgebra R B)
    (fun D ↦ ⟨(D : Module.End R B) ^ p, TauCeti.pow_expChar_mem_derivationLieAlgebra p D.2⟩)
    (fun c D ↦ Subtype.ext (smul_pow c (D : Module.End R B) p))
    (fun D ↦ by
      ext E b
      have hpow : ∀ m : ℕ,
          (((LieAlgebra.ad R (TauCeti.derivationLieAlgebra R B) D) ^ m) E : Module.End R B) =
            ((LieAlgebra.ad R (Module.End R B) (D : Module.End R B)) ^ m) (E : Module.End R B) :=
        fun m ↦ by induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, ih,
            pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]
      have hcoe : (LieAlgebra.ad R (TauCeti.derivationLieAlgebra R B)
            ⟨(D : Module.End R B) ^ p, TauCeti.pow_expChar_mem_derivationLieAlgebra p D.2⟩ E :
            Module.End R B) =
          (((LieAlgebra.ad R (TauCeti.derivationLieAlgebra R B) D) ^ p) E : Module.End R B) := by
        rw [hpow p]
        rcases subsingleton_or_nontrivial (Module.End R B) with _ | _
        · exact Subsingleton.elim _ _
        · have : ExpChar (Module.End R B) p := expChar_of_algebra_nontrivial (R := R) (p := p)
          have had := TauCeti.LieAlgebra.ad_pow_expChar_pow (R := R) p (D : Module.End R B) 1
          simp only [pow_one] at had; exact LinearMap.congr_fun had (E : Module.End R B)
      exact LinearMap.congr_fun hcoe b)
    (fun D₁ D₂ ↦ Subtype.ext <| by
      have hsum : (LieAlgebra.jacobsonSum (TauCeti.derivationLieAlgebra R B) p D₁ D₂ :
            Module.End R B) =
          LieAlgebra.jacobsonSum (Module.End R B) p
            (D₁ : Module.End R B) (D₂ : Module.End R B) :=
        (TauCeti.derivationLieAlgebra R B).incl.map_jacobsonSum p D₁ D₂
      change (D₁.1 + D₂.1) ^ p = D₁.1 ^ p + D₂.1 ^ p + _
      rw [hsum]; exact LieAlgebra.add_pow_prime_eq_add_jacobsonSum (R := R) (p := p) D₁.1 D₂.1)

@[simp] theorem coe_pMap_derivationLieAlgebra {R B : Type*} {p : ℕ} [CommRing R] [CharP R p]
    [Fact p.Prime] [NonUnitalNonAssocRing B] [Module R B] [SMulCommClass R B B]
    [IsScalarTower R B B] (D : TauCeti.derivationLieAlgebra R B) :
    ((@pMap R p (TauCeti.derivationLieAlgebra R B) _ inferInstance inferInstance _ _ _ D :
      TauCeti.derivationLieAlgebra R B) : Module.End R B) = (D : Module.End R B) ^ p := rfl

end Derivation

section Abelian

/-- On an abelian Lie algebra `L` over `R`, any additive `p`-semilinear map `f : L → L` defines a
restricted Lie algebra structure. -/
@[instance_reducible]
def ofSemilinear (R : Type*) (p : ℕ) (L : Type*) [CommRing R] [CharP R p] [Fact p.Prime]
    [LieRing L] [LieAlgebra R L] [IsLieAbelian L] (f : L → L)
    (hf_add : ∀ x y : L, f (x + y) = f x + f y)
    (hf_smul : ∀ (c : R) (x : L), f (c • x) = c ^ p • f x) : RestrictedLieAlgebra R p L where
  pMap := f
  pMap_smul' := hf_smul
  lie_pMap' x y := by
    have h0 : ⁅x, f y⁆ = 0 := trivial_lie_zero L L x (f y)
    have h1 : (fun z ↦ ⁅z, y⁆)^[p] x = 0 := by
      have hp : p = (p - 1) + 1 := (Nat.sub_add_cancel (Fact.out : p.Prime).pos).symm
      rw [hp, Function.iterate_add_apply, Function.iterate_one, trivial_lie_zero L L x y]
      clear hp
      induction (p - 1) with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, zero_lie]
    exact h0.trans h1.symm
  pMap_add' x y := by simp [hf_add]

/-- Trivial restricted Lie algebra structure `x ↦ 0` on an abelian Lie algebra `L`. -/
@[instance_reducible]
def ofAbelian (R : Type*) (p : ℕ) (L : Type*) [CommRing R] [CharP R p] [Fact p.Prime]
    [LieRing L] [LieAlgebra R L] [IsLieAbelian L] : RestrictedLieAlgebra R p L :=
  ofSemilinear R p L (fun _ ↦ 0) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

@[simp] theorem pMap_ofSemilinear {R : Type*} {p : ℕ} {L : Type*} [CommRing R] [CharP R p]
    [Fact p.Prime] [LieRing L] [LieAlgebra R L] [IsLieAbelian L] (f : L → L)
    (hf_add : ∀ x y : L, f (x + y) = f x + f y)
    (hf_smul : ∀ (c : R) (x : L), f (c • x) = c ^ p • f x) (x : L) :
    let _ := ofSemilinear R p L f hf_add hf_smul
    pMap (R := R) (p := p) x = f x := rfl

@[simp] theorem pMap_ofAbelian {R : Type*} {p : ℕ} {L : Type*} [CommRing R] [CharP R p]
    [Fact p.Prime] [LieRing L] [LieAlgebra R L] [IsLieAbelian L] (x : L) :
    let _ := ofAbelian R p L
    pMap (R := R) (p := p) x = 0 := rfl

end Abelian

end Instances

end RestrictedLieAlgebra

/-- A morphism of restricted Lie algebras over `R` in characteristic `p`: a Lie algebra
homomorphism preserving the restricted `p`-map. -/
structure RestrictedLieHom (R : Type*) (p : ℕ) (L₁ L₂ : Type*)
    [CommRing R] [CharP R p] [Fact p.Prime]
    [LieRing L₁] [LieAlgebra R L₁] [RestrictedLieAlgebra R p L₁]
    [LieRing L₂] [LieAlgebra R L₂] [RestrictedLieAlgebra R p L₂]
    extends L₁ →ₗ⁅R⁆ L₂ where
  /-- A restricted Lie homomorphism commutes with the `p`-map. -/
  map_pMap' : ∀ x : L₁,
    toFun (RestrictedLieAlgebra.pMap (R := R) (p := p) x) =
      RestrictedLieAlgebra.pMap (R := R) (p := p) (toFun x)

namespace RestrictedLieHom

variable {R : Type*} {p : ℕ} {L₁ L₂ L₃ : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
  [LieRing L₁] [LieAlgebra R L₁] [RestrictedLieAlgebra R p L₁]
  [LieRing L₂] [LieAlgebra R L₂] [RestrictedLieAlgebra R p L₂]
  [LieRing L₃] [LieAlgebra R L₃] [RestrictedLieAlgebra R p L₃]

attribute [coe] RestrictedLieHom.toLieHom
instance : Coe (RestrictedLieHom R p L₁ L₂) (L₁ →ₗ⁅R⁆ L₂) := ⟨RestrictedLieHom.toLieHom⟩
@[macro_inline] instance : FunLike (RestrictedLieHom R p L₁ L₂) L₁ L₂ where
  coe f := f.toFun; coe_injective x y h := by cases x; cases y; simp at h; simp [h]
@[simp, norm_cast] theorem coe_toLieHom (f : RestrictedLieHom R p L₁ L₂) :
    ⇑(f : L₁ →ₗ⁅R⁆ L₂) = f := rfl
@[simp] theorem toFun_eq_coe (f : RestrictedLieHom R p L₁ L₂) : f.toFun = ⇑f := rfl
instance : LinearMapClass (RestrictedLieHom R p L₁ L₂) R L₁ L₂ where
  map_add _ _ _ := by rw [← coe_toLieHom, map_add]
  map_smulₛₗ _ _ _ := by rw [← coe_toLieHom, map_smulₛₗ]
@[simp, grind =] theorem map_lie (f : RestrictedLieHom R p L₁ L₂) (x y : L₁) :
    f ⁅x, y⁆ = ⁅f x, f y⁆ := f.toLieHom.map_lie x y
@[simp, grind =] theorem map_pMap (f : RestrictedLieHom R p L₁ L₂) (x : L₁) :
    f (RestrictedLieAlgebra.pMap (R := R) (p := p) x) =
      RestrictedLieAlgebra.pMap (R := R) (p := p) (f x) := f.map_pMap' x
@[ext] theorem ext {f g : RestrictedLieHom R p L₁ L₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h
theorem congr_fun {f g : RestrictedLieHom R p L₁ L₂} (h : f = g) (x : L₁) : f x = g x := h ▸ rfl

/-- The identity morphism of restricted Lie algebras. -/
def id : RestrictedLieHom R p L₁ L₁ where toLieHom := LieHom.id; map_pMap' _ := rfl
@[simp, norm_cast] theorem coe_id : ⇑(id : RestrictedLieHom R p L₁ L₁) = _root_.id := rfl
@[simp, grind =] theorem id_apply (x : L₁) : (id : RestrictedLieHom R p L₁ L₁) x = x := rfl

/-- The zero morphism of restricted Lie algebras. -/
instance : Zero (RestrictedLieHom R p L₁ L₂) :=
  ⟨{ toLieHom := 0, map_pMap' := fun _ ↦ RestrictedLieAlgebra.pMap_zero.symm }⟩
@[simp] theorem zero_apply (x : L₁) : (0 : RestrictedLieHom R p L₁ L₂) x = 0 := rfl
instance : Inhabited (RestrictedLieHom R p L₁ L₂) := ⟨0⟩

/-- Composition of morphisms of restricted Lie algebras. -/
def comp (g : RestrictedLieHom R p L₂ L₃) (f : RestrictedLieHom R p L₁ L₂) :
    RestrictedLieHom R p L₁ L₃ where
  toLieHom := g.toLieHom.comp f.toLieHom
  map_pMap' x := by
    change g (f (RestrictedLieAlgebra.pMap (R := R) (p := p) x)) =
      RestrictedLieAlgebra.pMap (R := R) (p := p) (g (f x))
    rw [f.map_pMap, g.map_pMap]
@[simp, grind =] theorem comp_apply (g : RestrictedLieHom R p L₂ L₃)
    (f : RestrictedLieHom R p L₁ L₂) (x : L₁) : g.comp f x = g (f x) := rfl
@[norm_cast, simp] theorem coe_comp (g : RestrictedLieHom R p L₂ L₃)
    (f : RestrictedLieHom R p L₁ L₂) : ⇑(g.comp f) = g ∘ f := rfl
@[simp] theorem comp_id (f : RestrictedLieHom R p L₁ L₂) :
    f.comp (id : RestrictedLieHom R p L₁ L₁) = f := rfl
@[simp] theorem id_comp (f : RestrictedLieHom R p L₁ L₂) :
    (id : RestrictedLieHom R p L₂ L₂).comp f = f := rfl

/-- Inverse of a bijective restricted Lie homomorphism. -/
def inverse (f : RestrictedLieHom R p L₁ L₂) (g : L₂ → L₁) (h₁ : Function.LeftInverse g f)
    (h₂ : Function.RightInverse g f) : RestrictedLieHom R p L₂ L₁ where
  toLieHom := f.toLieHom.inverse g h₁ h₂
  map_pMap' y := by
    change g (RestrictedLieAlgebra.pMap (R := R) (p := p) y) =
      RestrictedLieAlgebra.pMap (R := R) (p := p) (g y)
    conv_lhs => rw [← h₂ y, ← f.map_pMap]
    exact h₁ _

end RestrictedLieHom

/-- An equivalence (isomorphism) of restricted Lie algebras over `R` in characteristic `p`. -/
structure RestrictedLieEquiv (R : Type*) (p : ℕ) (L₁ L₂ : Type*)
    [CommRing R] [CharP R p] [Fact p.Prime]
    [LieRing L₁] [LieAlgebra R L₁] [RestrictedLieAlgebra R p L₁]
    [LieRing L₂] [LieAlgebra R L₂] [RestrictedLieAlgebra R p L₂]
    extends RestrictedLieHom R p L₁ L₂ where
  /-- The inverse function of a restricted Lie algebra equivalence. -/
  invFun : L₂ → L₁
  /-- Left inverse property. -/
  left_inv : Function.LeftInverse invFun toFun
  /-- Right inverse property. -/
  right_inv : Function.RightInverse invFun toFun

namespace RestrictedLieEquiv

variable {R : Type*} {p : ℕ} {L₁ L₂ L₃ : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
  [LieRing L₁] [LieAlgebra R L₁] [RestrictedLieAlgebra R p L₁]
  [LieRing L₂] [LieAlgebra R L₂] [RestrictedLieAlgebra R p L₂]
  [LieRing L₃] [LieAlgebra R L₃] [RestrictedLieAlgebra R p L₃]

/-- Underlying Lie algebra equivalence `L₁ ≃ₗ⁅R⁆ L₂`. -/
def toLieEquiv (e : RestrictedLieEquiv R p L₁ L₂) : L₁ ≃ₗ⁅R⁆ L₂ := { e.toLieHom, e with }
/-- Underlying `R`-linear equivalence `L₁ ≃ₗ[R] L₂`. -/
def toLinearEquiv (e : RestrictedLieEquiv R p L₁ L₂) : L₁ ≃ₗ[R] L₂ := { e.toLieEquiv with }
instance : Coe (RestrictedLieEquiv R p L₁ L₂) (RestrictedLieHom R p L₁ L₂) :=
  ⟨RestrictedLieEquiv.toRestrictedLieHom⟩
instance : CoeOut (RestrictedLieEquiv R p L₁ L₂) (L₁ ≃ₗ⁅R⁆ L₂) :=
  ⟨RestrictedLieEquiv.toLieEquiv⟩
@[macro_inline] instance : EquivLike (RestrictedLieEquiv R p L₁ L₂) L₁ L₂ where
  coe f := f.toFun; inv f := f.invFun; left_inv f := f.left_inv; right_inv f := f.right_inv
  coe_injective' f g h₁ h₂ := by cases f; cases g; simp at h₁ h₂; simp [*]
instance : LinearEquivClass (RestrictedLieEquiv R p L₁ L₂) R L₁ L₂ where
  map_add e x y := e.toLieEquiv.map_add x y; map_smulₛₗ e c x := e.toLieEquiv.map_smulₛₗ c x
@[simp] theorem coe_toRestrictedLieHom (e : RestrictedLieEquiv R p L₁ L₂) :
    ⇑(e : RestrictedLieHom R p L₁ L₂) = e := rfl
@[simp] theorem coe_toLieEquiv (e : RestrictedLieEquiv R p L₁ L₂) :
    ⇑(e : L₁ ≃ₗ⁅R⁆ L₂) = e := rfl
@[simp, grind =] theorem map_lie (e : RestrictedLieEquiv R p L₁ L₂) (x y : L₁) :
    e ⁅x, y⁆ = ⁅e x, e y⁆ := e.toRestrictedLieHom.map_lie x y
@[simp, grind =] theorem map_pMap (e : RestrictedLieEquiv R p L₁ L₂) (x : L₁) :
    e (RestrictedLieAlgebra.pMap (R := R) (p := p) x) =
      RestrictedLieAlgebra.pMap (R := R) (p := p) (e x) := e.toRestrictedLieHom.map_pMap x
@[ext] theorem ext {e₁ e₂ : RestrictedLieEquiv R p L₁ L₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Reflexivity of restricted Lie algebra equivalences. -/
def refl : RestrictedLieEquiv R p L₁ L₁ := { RestrictedLieHom.id, (LinearEquiv.refl R L₁) with }
@[simp, grind =] theorem refl_apply (x : L₁) : (refl : RestrictedLieEquiv R p L₁ L₁) x = x := rfl

/-- Symmetry of restricted Lie algebra equivalences. -/
@[symm] def symm (e : RestrictedLieEquiv R p L₁ L₂) : RestrictedLieEquiv R p L₂ L₁ :=
  { e.toRestrictedLieHom.inverse e.invFun e.left_inv e.right_inv, e.toLinearEquiv.symm with }
@[simp] theorem symm_symm (e : RestrictedLieEquiv R p L₁ L₂) : e.symm.symm = e := rfl
@[simp] theorem apply_symm_apply (e : RestrictedLieEquiv R p L₁ L₂) (y : L₂) : e (e.symm y) = y :=
  e.right_inv y
@[simp] theorem symm_apply_apply (e : RestrictedLieEquiv R p L₁ L₂) (x : L₁) : e.symm (e x) = x :=
  e.left_inv x
@[simp] theorem refl_symm : (refl : RestrictedLieEquiv R p L₁ L₁).symm = refl := rfl

/-- Transitivity of restricted Lie algebra equivalences. -/
@[trans] def trans (e₁ : RestrictedLieEquiv R p L₁ L₂) (e₂ : RestrictedLieEquiv R p L₂ L₃) :
    RestrictedLieEquiv R p L₁ L₃ :=
  { e₂.toRestrictedLieHom.comp e₁.toRestrictedLieHom,
    e₁.toLinearEquiv.trans e₂.toLinearEquiv with }
@[simp, grind =] theorem trans_apply (e₁ : RestrictedLieEquiv R p L₁ L₂)
    (e₂ : RestrictedLieEquiv R p L₂ L₃) (x : L₁) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl
@[simp] theorem symm_trans (e₁ : RestrictedLieEquiv R p L₁ L₂)
    (e₂ : RestrictedLieEquiv R p L₂ L₃) : (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := rfl
@[simp] theorem self_trans_symm (e : RestrictedLieEquiv R p L₁ L₂) : e.trans e.symm = refl :=
  ext e.symm_apply_apply
@[simp] theorem symm_trans_self (e : RestrictedLieEquiv R p L₁ L₂) : e.symm.trans e = refl :=
  ext e.apply_symm_apply

/-- Promote a bijective `RestrictedLieHom` to a `RestrictedLieEquiv`. -/
noncomputable def ofBijective (f : RestrictedLieHom R p L₁ L₂) (hf : Function.Bijective f) :
    RestrictedLieEquiv R p L₁ L₂ :=
  { LinearEquiv.ofBijective (f : L₁ →ₗ[R] L₂) hf with toRestrictedLieHom := f }
@[simp, grind =] theorem ofBijective_apply (f : RestrictedLieHom R p L₁ L₂)
    (hf : Function.Bijective f) (x : L₁) : ofBijective f hf x = f x := rfl

/-- Promote a `p`-map-preserving Lie equivalence `L₁ ≃ₗ⁅R⁆ L₂` to a `RestrictedLieEquiv`. -/
def ofLieEquiv (e : L₁ ≃ₗ⁅R⁆ L₂)
    (he : ∀ x : L₁, e (RestrictedLieAlgebra.pMap (R := R) (p := p) x) =
      RestrictedLieAlgebra.pMap (R := R) (p := p) (e x)) : RestrictedLieEquiv R p L₁ L₂ where
  toLieHom := e.toLieHom; map_pMap' := he
  invFun := e.invFun; left_inv := e.left_inv; right_inv := e.right_inv
@[simp, grind =] theorem ofLieEquiv_apply (e : L₁ ≃ₗ⁅R⁆ L₂)
    (he : ∀ x : L₁, e (RestrictedLieAlgebra.pMap (R := R) (p := p) x) =
      RestrictedLieAlgebra.pMap (R := R) (p := p) (e x)) (x : L₁) : ofLieEquiv e he x = e x := rfl

end RestrictedLieEquiv

/-- A Lie module `M` over a restricted Lie algebra `(L, pMap)` is **restricted** if
`⁅pMap x, m⁆ = (LieModule.toEnd R L M x ^ p) m` for all `x : L` and `m : M`. -/
class IsRestrictedLieModule (R : Type*) (p : ℕ) (L M : Type*)
    [CommRing R] [CharP R p] [Fact p.Prime] [LieRing L] [LieAlgebra R L]
    [RestrictedLieAlgebra R p L] [AddCommGroup M] [Module R M]
    [LieRingModule L M] [LieModule R L M] : Prop where
  /-- Action of `pMap x` equals the `p`-th power of the action of `x`. -/
  pMap_lie' : ∀ (x : L) (m : M),
    ⁅RestrictedLieAlgebra.pMap (R := R) (p := p) x, m⁆ = (LieModule.toEnd R L M x ^ p) m

namespace IsRestrictedLieModule

section Basic

variable {R : Type*} {p : ℕ} {L M : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
  [LieRing L] [LieAlgebra R L] [RestrictedLieAlgebra R p L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Equivalence characterizing `IsRestrictedLieModule R p L M`. -/
theorem isRestrictedLieModule_iff :
    IsRestrictedLieModule R p L M ↔
      ∀ (x : L) (m : M),
        ⁅RestrictedLieAlgebra.pMap (R := R) (p := p) x, m⁆ =
          (LieModule.toEnd R L M x ^ p) m := ⟨fun h ↦ h.pMap_lie', fun h ↦ ⟨h⟩⟩

@[simp, grind =] theorem pMap_lie [IsRestrictedLieModule R p L M] (x : L) (m : M) :
    ⁅RestrictedLieAlgebra.pMap (R := R) (p := p) x, m⁆ = (LieModule.toEnd R L M x ^ p) m :=
  pMap_lie' x m

theorem toEnd_pMap [IsRestrictedLieModule R p L M] (x : L) :
    LieModule.toEnd R L M (RestrictedLieAlgebra.pMap (R := R) (p := p) x) =
      LieModule.toEnd R L M x ^ p := by ext m; exact pMap_lie x m

/-- Every restricted Lie algebra `L` is a restricted Lie module over itself via the adjoint
action. -/
instance instSelf : IsRestrictedLieModule R p L L where
  pMap_lie' x y := RestrictedLieAlgebra.pMap_lie x y

/-- Every trivial Lie module over a restricted Lie algebra `L` is a restricted Lie module. -/
instance instTrivial [LieModule.IsTrivial L M] : IsRestrictedLieModule R p L M where
  pMap_lie' x m := by
    have h0 : LieModule.toEnd R L M x = 0 := by ext m'; simp [trivial_lie_zero]
    rw [trivial_lie_zero, h0, zero_pow (Fact.out : p.Prime).ne_zero, LinearMap.zero_apply]

end Basic

private lemma toEnd_compLieHom_pow {R L₁ L₂ M : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] [AddCommGroup M] [Module R M] [LieRingModule L₂ M]
    [LieModule R L₂ M] (f : L₁ →ₗ⁅R⁆ L₂) (x : L₁) (k : ℕ) (m : M) :
    let _ := LieRingModule.compLieHom M f
    let _ := LieModule.compLieHom M f
    (LieModule.toEnd R L₁ M x ^ k) m = (LieModule.toEnd R L₂ M (f x) ^ k) m := by
  dsimp only
  let _ := LieRingModule.compLieHom M f
  let _ := LieModule.compLieHom M f
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih]; rfl

/-- Pulling back a restricted Lie module along a `RestrictedLieHom` yields a restricted Lie
module. -/
theorem compLieHom {R : Type*} {p : ℕ} {L₁ L₂ M : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    [LieRing L₁] [LieAlgebra R L₁] [RestrictedLieAlgebra R p L₁]
    [LieRing L₂] [LieAlgebra R L₂] [RestrictedLieAlgebra R p L₂]
    [AddCommGroup M] [Module R M] [LieRingModule L₂ M] [LieModule R L₂ M]
    [IsRestrictedLieModule R p L₂ M] (f : RestrictedLieHom R p L₁ L₂) :
    let _ := LieRingModule.compLieHom M (f : L₁ →ₗ⁅R⁆ L₂)
    let _ := LieModule.compLieHom M (f : L₁ →ₗ⁅R⁆ L₂)
    IsRestrictedLieModule R p L₁ M := by
  let _ := LieRingModule.compLieHom M (f : L₁ →ₗ⁅R⁆ L₂)
  let _ := LieModule.compLieHom M (f : L₁ →ₗ⁅R⁆ L₂)
  refine ⟨fun x m ↦ ?_⟩
  rw [LieRingModule.compLieHom_apply, RestrictedLieHom.coe_toLieHom, f.map_pMap, pMap_lie]
  exact (toEnd_compLieHom_pow (f : L₁ →ₗ⁅R⁆ L₂) x p m).symm

end IsRestrictedLieModule

namespace LieHom

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A Lie representation `ρ : L →ₗ⁅R⁆ Module.End R M` makes `M` a restricted Lie module if and
only if `ρ (pMap x) = ρ x ^ p` for all `x : L`. -/
theorem isRestrictedLieModule_iff_map_pMap
    {R : Type*} {p : ℕ} {L M : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    [LieRing L] [LieAlgebra R L] [RestrictedLieAlgebra R p L]
    [AddCommGroup M] [Module R M] (ρ : L →ₗ⁅R⁆ Module.End R M) :
    (let _ := LieRingModule.compLieHom M ρ
     let _ := LieModule.compLieHom M ρ
     IsRestrictedLieModule R p L M) ↔
      ∀ x : L, ρ (RestrictedLieAlgebra.pMap (R := R) (p := p) x) = ρ x ^ p := by
  let _ := LieRingModule.compLieHom M ρ
  let _ := LieModule.compLieHom M ρ
  have hpow (x : L) (m : M) : (LieModule.toEnd R L M x ^ p) m = (ρ x ^ p) m := by
    simpa using IsRestrictedLieModule.toEnd_compLieHom_pow ρ x p m
  constructor
  · intro h x; ext m
    have hlie := @IsRestrictedLieModule.pMap_lie R p L M _ _ _ _ _ _ _ _ _ _ h x m
    rwa [LieRingModule.compLieHom_apply, Module.End.lie_apply, hpow x m] at hlie
  · intro hρ; refine ⟨fun x m ↦ ?_⟩
    rw [LieRingModule.compLieHom_apply, Module.End.lie_apply, hρ x, hpow x m]

/-- A representation `ρ : L →ₗ⁅R⁆ Module.End R M` satisfying `ρ (pMap x) = ρ x ^ p` turns `M`
into a restricted Lie module over `(L, pMap)`. -/
theorem isRestrictedLieModule_of_map_pMap
    {R : Type*} {p : ℕ} {L M : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    [LieRing L] [LieAlgebra R L] [RestrictedLieAlgebra R p L]
    [AddCommGroup M] [Module R M] (ρ : L →ₗ⁅R⁆ Module.End R M)
    (hρ : ∀ x : L, ρ (RestrictedLieAlgebra.pMap (R := R) (p := p) x) = ρ x ^ p) :
    let _ := LieRingModule.compLieHom M ρ
    let _ := LieModule.compLieHom M ρ
    IsRestrictedLieModule R p L M :=
  (isRestrictedLieModule_iff_map_pMap ρ).mpr hρ

end LieHom

namespace RestrictedLieAlgebra

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Non-abelian restricted Lie witness in characteristic `2` on `Module.End (ZMod 2) (ZMod 2 ×
ZMod 2)`: nilpotent operators `e₁₂ (a, b) = (b, 0)` and `e₂₁ (a, b) = (0, a)` satisfy
`pMap e₁₂ = 0`, `pMap e₂₁ = 0`, and `pMap (e₁₂ + e₂₁) = 1 ≠ 0`. -/
theorem exists_nonabelian_pMap_add_witness_charTwo :
    let _ := ofAssociative (ZMod 2) 2 (Module.End (ZMod 2) (ZMod 2 × ZMod 2))
    ∃ e₁₂ e₂₁ : Module.End (ZMod 2) (ZMod 2 × ZMod 2),
      pMap (R := ZMod 2) (p := 2) e₁₂ = 0 ∧
        pMap (R := ZMod 2) (p := 2) e₂₁ = 0 ∧
        pMap (R := ZMod 2) (p := 2) (e₁₂ + e₂₁) = 1 ∧
        pMap (R := ZMod 2) (p := 2) (e₁₂ + e₂₁) ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ := ofAssociative (ZMod 2) 2 (Module.End (ZMod 2) (ZMod 2 × ZMod 2))
  let e₁₂ : Module.End (ZMod 2) (ZMod 2 × ZMod 2) :=
    { toFun v := (v.2, 0), map_add' _ _ := by ext <;> simp, map_smul' _ _ := by ext <;> simp }
  let e₂₁ : Module.End (ZMod 2) (ZMod 2 × ZMod 2) :=
    { toFun v := (0, v.1), map_add' _ _ := by ext <;> simp, map_smul' _ _ := by ext <;> simp }
  have he₁₂ : pMap (R := ZMod 2) (p := 2) e₁₂ = 0 := by
    apply LinearMap.ext; rintro ⟨a, b⟩; change (e₁₂ ^ 2) (a, b) = 0; simp [sq, e₁₂]
  have he₂₁ : pMap (R := ZMod 2) (p := 2) e₂₁ = 0 := by
    apply LinearMap.ext; rintro ⟨a, b⟩; change (e₂₁ ^ 2) (a, b) = 0; simp [sq, e₂₁]
  have hsum : pMap (R := ZMod 2) (p := 2) (e₁₂ + e₂₁) = 1 := by
    apply LinearMap.ext; rintro ⟨a, b⟩
    change ((e₁₂ + e₂₁) ^ 2) (a, b) = (a, b); simp [sq, e₁₂, e₂₁]
  refine ⟨e₁₂, e₂₁, he₁₂, he₂₁, hsum, fun h ↦ ?_⟩
  have h1 := LinearMap.congr_fun (hsum.symm.trans h) (1, 0); simp at h1

/-- Non-vacuity and separation witness for `RestrictedLieAlgebra.instDerivation` over `ZMod p`. -/
theorem derivation_polynomial_zmod_witness (p : ℕ) [Fact p.Prime] :
    pOp (R := ZMod p) (p := p)
        (Polynomial.derivative' :
          Derivation (ZMod p) (Polynomial (ZMod p)) (Polynomial (ZMod p))) = 0 ∧
      pOp (R := ZMod p) (p := p) (Polynomial.eulerDerivation (ZMod p)) =
        Polynomial.eulerDerivation (ZMod p) ∧
      Polynomial.eulerDerivation (ZMod p) ≠ 0 := by
  dsimp only [pOp]
  refine ⟨?_, ?_, Polynomial.eulerDerivation_zmod_ne_zero p⟩
  · rw [pMap_derivation_eq_powExpChar]
    exact Polynomial.powExpChar_derivative'_zmod p
  · rw [pMap_derivation_eq_powExpChar]
    exact Polynomial.powExpChar_eulerDerivation_zmod p

/-- Separation witness showing that a Lie algebra isomorphism need not commute with `pMap`. -/
theorem exists_lieEquiv_not_map_pMap (p : ℕ) [Fact p.Prime] :
    have _ : IsLieAbelian (ZMod p) := isMulCommutative_iff_isLieAbelian.mp inferInstance
    let rZero := ofAbelian (ZMod p) p (ZMod p)
    let rPow := ofAssociative (ZMod p) p (ZMod p)
    ∃ e : ZMod p ≃ₗ⁅ZMod p⁆ ZMod p,
      @pMap (ZMod p) p (ZMod p) _ _ _ _ _ rPow (e 1) ≠
        e (@pMap (ZMod p) p (ZMod p) _ _ _ _ _ rZero 1) := by
  have _ : IsLieAbelian (ZMod p) := isMulCommutative_iff_isLieAbelian.mp inferInstance
  let rZero := ofAbelian (ZMod p) p (ZMod p)
  let rPow := ofAssociative (ZMod p) p (ZMod p)
  refine ⟨LieEquiv.refl, fun h ↦ ?_⟩
  simp only [LieEquiv.refl_apply, pMap_ofAssociative, pMap_ofAbelian, one_pow] at h
  exact one_ne_zero h

end Witnesses

end RestrictedLieAlgebra

end
