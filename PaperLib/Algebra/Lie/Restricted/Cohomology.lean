module

public import PaperLib.Algebra.Lie.Restricted.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg
public import TauCeti.Algebra.Lie.Cohomology.LowDegree

import PaperLib.Algebra.CharP.GeometricPower
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Alternating.Curry

/-!
# Odd-Characteristic Restricted Lie Algebra Cohomology

Restricted Chevalley--Eilenberg cochain complex up to degree `3` and restricted cohomology in
degrees `1` and `2` for restricted Lie algebras and restricted modules over a commutative ring `R`
of prime characteristic `p` (principally odd `p > 2`).

## Main declarations

* `ceDiff`: signed Chevalley--Eilenberg differential `-d`.
* `starDiff`, `HasStarProp`, `doubleStarDiff`, `HasDoubleStarProp`: Evans--Fuchs `(*)` and
  corrected `(**)` obstructions (including `k = 0` and `j = p - 2`).
* `indOne`, `indTwo`, `indOne_ceDiff_zero`, `hasStarProp_ceDiff_indOne`,
  `hasDoubleStarProp_ceDiff_indTwo`, `indTwo_ceDiff_indOne`: induced `p`-map components and
  compatibility theorems.
-/

public section
universe u v w
namespace RestrictedLieAlgebra.Cohomology
open TauCeti.LieModule.Cohomology

/-! ### Shared Private Helpers -/
section Helpers
private abbrev boolFinset (n m : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun w ↦ (Finset.univ.filter fun k : Fin n ↦ w k = true).card = m

private abbrev boolWord {L : Type v} (x y : L) {n : ℕ} (w : Fin n → Bool) : List L :=
  List.ofFn fun t : Fin n ↦ if w t then x else y

private lemma boolWord_eq_map {L : Type v} (x y : L) {n : ℕ} (w : Fin n → Bool) :
    boolWord x y w = (List.ofFn w).map fun b ↦ if b then x else y := by
  simp [boolWord, List.map_ofFn, Function.comp_def]
section AltHelpers
variable {R : Type u} {L : Type v} {M : Type w}
  [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
private lemma altTwo_swap (φ : L [⋀^Fin 2]→ₗ[R] M) (a b : L) : φ ![a, b] = -φ ![b, a] :=
  eq_neg_of_add_eq_zero_right <| by
    simpa [show ![a, b] ∘ Equiv.swap (0 : Fin 2) 1 = ![b, a] by ext i; fin_cases i <;> rfl]
      using φ.map_swap_add ![a, b] (i := 0) (j := 1) (by decide)

private lemma altTwo_add_right (φ : L [⋀^Fin 2]→ₗ[R] M) (a b₁ b₂ : L) :
    φ ![a, b₁ + b₂] = φ ![a, b₁] + φ ![a, b₂] := by
  rw [altTwo_swap φ, φ.map_vecCons_add, altTwo_swap φ b₁, altTwo_swap φ b₂]; abel

private lemma altTwo_smul_right (φ : L [⋀^Fin 2]→ₗ[R] M) (c : R) (a b : L) :
    φ ![a, c • b] = c • φ ![a, b] := by
  rw [altTwo_swap φ, φ.map_vecCons_smul, altTwo_swap φ b, smul_neg, neg_neg]

private lemma altTwo_neg_left (φ : L [⋀^Fin 2]→ₗ[R] M) (a b : L) : φ ![-a, b] = -φ ![a, b] := by
  simpa [neg_one_smul] using φ.map_vecCons_smul ![b] (-1 : R) a

private lemma altThree_swap12 (α : L [⋀^Fin 3]→ₗ[R] M) (u a b : L) :
    α ![u, a, b] = -α ![u, b, a] := eq_neg_of_add_eq_zero_right <| by
  simpa [show ![u, a, b] ∘ Equiv.swap (1 : Fin 3) 2 = ![u, b, a] by ext i; fin_cases i <;> rfl]
    using α.map_swap_add ![u, a, b] (i := 1) (j := 2) (by decide)

private lemma altThree_zsmul_last (α : L [⋀^Fin 3]→ₗ[R] M) (k : ℤ) (u a b : L) :
    α ![u, a, k • b] = k • α ![u, a, b] := by
  have h := α.map_update_smul ![u, a, b] 2 (k : R) b
  rw [show Function.update ![u, a, b] 2 ((k : R) • b) = ![u, a, k • b] by
      ext i; fin_cases i <;> simp [Int.cast_smul_eq_zsmul],
    show Function.update ![u, a, b] 2 b = ![u, a, b] by ext i; fin_cases i <;> rfl] at h
  simpa [Int.cast_smul_eq_zsmul] using h
end AltHelpers
private lemma foldr_lie_action_zero {L : Type v} {M : Type w} [LieRing L] [AddCommGroup M]
    [LieRingModule L M] : ∀ ls : List L, ls.foldr (fun a acc ↦ ⁅a, acc⁆) (0 : M) = 0
  | [] => rfl | _ :: r => by simp [foldr_lie_action_zero r]

private lemma foldr_lie_action_add {L : Type v} {M : Type w} [LieRing L] [AddCommGroup M]
    [LieRingModule L M] : ∀ (ls : List L) (m₁ m₂ : M), ls.foldr (fun a acc ↦ ⁅a, acc⁆) (m₁ + m₂) =
      ls.foldr (fun a acc ↦ ⁅a, acc⁆) m₁ + ls.foldr (fun a acc ↦ ⁅a, acc⁆) m₂
  | [], _, _ => rfl | _ :: r, _, _ => by simp [foldr_lie_action_add r, lie_add]

private lemma foldr_lie_action_smul {R : Type u} {L : Type v} {M : Type w} [CommRing R]
    [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M]
    [LieModule R L M] (c : R) : ∀ (ls : List L) (m : M),
    ls.foldr (fun a acc ↦ ⁅a, acc⁆) (c • m) = c • ls.foldr (fun a acc ↦ ⁅a, acc⁆) m
  | [], _ => rfl | _ :: r, _ => by simp [foldr_lie_action_smul c r, lie_smul]

private lemma foldr_lie_left_eq_right {L : Type v} [LieRing L] (x y : L) : ∀ l : List L,
    l.foldr (fun z acc ↦ ⁅z, acc⁆) ⁅y, x⁆ =
      (-1 : ℤ) ^ (l.length + 1) • l.foldr (fun b acc ↦ ⁅acc, b⁆) ⁅x, y⁆
  | [] => by rw [← lie_skew y x]; simp
  | a :: r => by
    rw [List.foldr_cons, List.length_cons, foldr_lie_left_eq_right x y r, lie_zsmul, ← lie_skew a,
      zsmul_neg, List.foldr_cons, show (-1 : ℤ) ^ (r.length + 1 + 1) =
        -((-1 : ℤ) ^ (r.length + 1)) by rw [pow_succ']; ring, neg_zsmul]

private lemma sum_finOne_filter_eq {A : Type*} [AddCommMonoid A] (c : ℕ) (b : Bool)
    (h1 : c = if b then 1 else 0) (g : (Fin 1 → Bool) → A) :
    (∑ w ∈ boolFinset 1 c, g w) = g (fun _ ↦ b) := by
  have hs : boolFinset 1 c = {fun _ ↦ b} := by
    ext w; simp only [boolFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, funext_iff, Fin.forall_fin_one, Finset.univ_unique,
      Fin.default_eq_zero, Finset.filter_singleton]; cases b <;> cases w 0 <;> simp [h1]
  rw [hs, Finset.sum_singleton]

private lemma zmod3_inv2_val : ((2 : ZMod 3)⁻¹).val = 2 := by
  rw [ZMod.inv_eq_of_mul_eq_one 3 2 2 (by decide)]; decide

private lemma nsmul_two_eq_neg_charThree (R : Type u) {M : Type w} [CommRing R] [CharP R 3]
    [AddCommGroup M] [Module R M] (m : M) : (2 : ℕ) • m = -m := eq_neg_of_add_eq_zero_left
  (by rw [← succ_nsmul, ← Nat.cast_smul_eq_nsmul R 3, CharP.cast_eq_zero, zero_smul])

private lemma five_le_of_prime_gt_three {p : ℕ} [Fact p.Prime] (hp : 3 < p) : 5 ≤ p := by
  by_contra h; exact absurd ((show p = 4 by omega) ▸ (Fact.out : p.Prime)) (by decide)
end Helpers

/-! ### Section 1: Chevalley–Eilenberg Differential Sign Alignment -/
section ChevalleyEilenberg
variable (R : Type u) (L : Type v) (M : Type w) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
/-- The Chevalley--Eilenberg differential in degree `n`: `ceDiff R L M n = -d R L M n`. -/
def ceDiff (n : ℕ) : (L [⋀^Fin n]→ₗ[R] M) →ₗ[R] L [⋀^Fin (n + 1)]→ₗ[R] M :=
  -TauCeti.LieModule.Cohomology.d R L M n
variable {R L M}
theorem ceDiff_def (n : ℕ) : ceDiff R L M n = -TauCeti.LieModule.Cohomology.d R L M n := by rfl

theorem ceDiff_apply_eq_neg_d (n : ℕ) (ω : L [⋀^Fin n]→ₗ[R] M) (v : Fin (n + 1) → L) :
    ceDiff R L M n ω v = -TauCeti.LieModule.Cohomology.d R L M n ω v := by rfl

@[simp] theorem ceDiff_zero_apply (ω : L [⋀^Fin 0]→ₗ[R] M) (v : Fin 1 → L) :
    ceDiff R L M 0 ω v = -⁅v 0, ω ![]⁆ := by rw [ceDiff_apply_eq_neg_d, d_zero_apply]

@[simp] theorem ceDiff_one_apply (f : L [⋀^Fin 1]→ₗ[R] M) (x y : L) :
    ceDiff R L M 1 f ![x, y] = -⁅x, f ![y]⁆ + ⁅y, f ![x]⁆ + f ![⁅x, y⁆] := by
  rw [ceDiff_apply_eq_neg_d, ← twoCochainEquiv_apply, twoCochainEquiv_d_one,
    _root_.LieModule.Cohomology.d₁₂_apply_apply]; simp only [oneCochainEquiv_apply]; abel

@[simp] theorem ceDiff_two_apply (α : L [⋀^Fin 2]→ₗ[R] M) (x y z : L) :
    ceDiff R L M 2 α ![x, y, z] = α ![⁅y, z⁆, x] - α ![⁅x, z⁆, y] + α ![⁅x, y⁆, z] -
      ⁅x, α ![y, z]⁆ + ⁅y, α ![x, z]⁆ - ⁅z, α ![x, y]⁆ := by
  rw [ceDiff_apply_eq_neg_d, ← d₂₃_twoCochainEquiv, _root_.LieModule.Cohomology.d₂₃_apply]
  simp only [twoCochainEquiv_apply]; abel

@[simp] theorem ceDiff_ceDiff (n : ℕ) (ω : L [⋀^Fin n]→ₗ[R] M) :
    ceDiff R L M (n + 1) (ceDiff R L M n ω) = 0 := by simp [ceDiff_def]

theorem ceDiff_comp_ceDiff (n : ℕ) : ceDiff R L M (n + 1) ∘ₗ ceDiff R L M n = 0 :=
  LinearMap.ext (ceDiff_ceDiff n)
end ChevalleyEilenberg

/-! ### Section 2: The `(*)`-Property and `starDiff` -/
section StarProperty
variable (R : Type u) (p : ℕ) (L : Type v) (M : Type w) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M]
/-- The `(*)`-obstruction polynomial `starDiff R p L M φ x y : M`. -/
def starDiff (φ : L [⋀^Fin 2]→ₗ[R] M) (x y : L) : M :=
  ∑ i ∈ Finset.Ico 1 p, ((i : ZMod p)⁻¹.val) •
    ∑ w ∈ (Finset.univ : Finset (Fin (p - 2) → Bool)).filter
        (fun w ↦ (Finset.univ.filter fun k : Fin (p - 2) ↦ w k = true).card = i - 1),
      (List.foldr (fun b (acc : L × M) ↦ let z := if b then x else y
          (⁅z, acc.1⁆, ⁅z, acc.2⁆ + φ ![z, acc.1])) (⁅y, x⁆, φ ![y, x]) (List.ofFn w)).2
variable {R p L M}
theorem starDiff_def (φ : L [⋀^Fin 2]→ₗ[R] M) (x y : L) :
    starDiff R p L M φ x y = ∑ i ∈ Finset.Ico 1 p, ((i : ZMod p)⁻¹.val) •
      ∑ w ∈ (Finset.univ : Finset (Fin (p - 2) → Bool)).filter
          (fun w ↦ (Finset.univ.filter fun k : Fin (p - 2) ↦ w k = true).card = i - 1),
        (List.foldr (fun b (acc : L × M) ↦ let z := if b then x else y
            (⁅z, acc.1⁆, ⁅z, acc.2⁆ + φ ![z, acc.1])) (⁅y, x⁆, φ ![y, x]) (List.ofFn w)).2 := by rfl

private def starFold (φ : L [⋀^Fin 2]→ₗ[R] M) (x y : L) (l : List Bool) : L × M :=
  List.foldr (fun b (acc : L × M) ↦ let z := if b then x else y
    (⁅z, acc.1⁆, ⁅z, acc.2⁆ + φ ![z, acc.1])) (⁅y, x⁆, φ ![y, x]) l

private lemma starFold_cons (φ : L [⋀^Fin 2]→ₗ[R] M) (x y : L) (b : Bool) (l : List Bool) :
    starFold φ x y (b :: l) = let z := if b then x else y
      (⁅z, (starFold φ x y l).1⁆, ⁅z, (starFold φ x y l).2⁆ + φ ![z, (starFold φ x y l).1]) := rfl

private lemma foldr_ext_fst_bool (φ : L [⋀^Fin 2]→ₗ[R] M) (x y : L) : ∀ l : List Bool,
    (starFold φ x y l).1 = l.foldr (fun b acc ↦ ⁅if b then x else y, acc⁆) ⁅y, x⁆
  | [] => rfl | _ :: bs => by simp [starFold_cons, foldr_ext_fst_bool φ x y bs]

private lemma foldr_ext_snd_add (φ₁ φ₂ : L [⋀^Fin 2]→ₗ[R] M) (x y : L) : ∀ l : List Bool,
    (starFold (φ₁ + φ₂) x y l).2 = (starFold φ₁ x y l).2 + (starFold φ₂ x y l).2
  | [] => rfl | _ :: bs => by
    simp only [starFold_cons]; rw [foldr_ext_fst_bool, foldr_ext_fst_bool,
      foldr_ext_fst_bool, foldr_ext_snd_add φ₁ φ₂ x y bs, lie_add, add_apply]; abel

private lemma foldr_ext_snd_smul [LieModule R L M] (c : R) (φ : L [⋀^Fin 2]→ₗ[R] M)
    (x y : L) : ∀ l : List Bool, (starFold (c • φ) x y l).2 = c • (starFold φ x y l).2
  | [] => rfl | _ :: bs => by
    simp only [starFold_cons]; rw [foldr_ext_fst_bool, foldr_ext_fst_bool,
      foldr_ext_snd_smul c φ x y bs, lie_smul, smul_apply, smul_add]

private lemma foldr_ext_snd_zero (x y : L) :
    ∀ l : List Bool, (starFold (0 : L [⋀^Fin 2]→ₗ[R] M) x y l).2 = 0
  | [] => rfl | _ :: bs => by
    simp only [starFold_cons, zero_apply, add_zero, foldr_ext_snd_zero x y bs, lie_zero]

@[simp] theorem starDiff_zero (x y : L) : starDiff R p L M 0 x y = 0 := by
  rw [starDiff_def]; exact Finset.sum_eq_zero fun _ _ ↦ by
    rw [Finset.sum_eq_zero (fun w _ ↦ foldr_ext_snd_zero x y (List.ofFn w)), smul_zero]

theorem starDiff_add (φ₁ φ₂ : L [⋀^Fin 2]→ₗ[R] M) (x y : L) :
    starDiff R p L M (φ₁ + φ₂) x y = starDiff R p L M φ₁ x y + starDiff R p L M φ₂ x y := by
  simp only [starDiff_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← smul_add, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun w _ ↦ foldr_ext_snd_add φ₁ φ₂ x y (List.ofFn w))

theorem starDiff_smul [LieModule R L M] (c : R) (φ : L [⋀^Fin 2]→ₗ[R] M) (x y : L) :
    starDiff R p L M (c • φ) x y = c • starDiff R p L M φ x y := by
  rw [starDiff_def, starDiff_def, Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [smul_comm c]; congr 1; rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun w _ ↦ foldr_ext_snd_smul c φ x y (List.ofFn w)

theorem starDiff_neg [LieModule R L M] (φ : L [⋀^Fin 2]→ₗ[R] M) (x y : L) :
    starDiff R p L M (-φ) x y = -starDiff R p L M φ x y := by
  rw [← neg_one_smul R φ, starDiff_smul, neg_one_smul]

theorem starDiff_sub [LieModule R L M] (φ₁ φ₂ : L [⋀^Fin 2]→ₗ[R] M) (x y : L) :
    starDiff R p L M (φ₁ - φ₂) x y = starDiff R p L M φ₁ x y - starDiff R p L M φ₂ x y := by
  rw [sub_eq_add_neg, starDiff_add, starDiff_neg, sub_eq_add_neg]

private lemma starFold_eq_foldr (φ : L [⋀^Fin 2]→ₗ[R] M) (x y : L) (l : List Bool) :
    starFold φ x y l = List.foldr (fun b (acc : L × M) ↦ let z := if b then x else y
      (⁅z, acc.1⁆, ⁅z, acc.2⁆ + φ ![z, acc.1])) (⁅y, x⁆, φ ![y, x]) l := rfl

@[simp] theorem starDiff_self (φ : L [⋀^Fin 2]→ₗ[R] M) (x : L) : starDiff R p L M φ x x = 0 := by
  have hnil : ∀ l : List Bool, starFold φ x x l = (0, 0) := fun l ↦ by
    induction l with
    | nil =>
      simp [starFold, lie_self, φ.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)]
    | cons b bs ih =>
      simp only [starFold_cons, ih, ite_self, lie_zero, zero_add,
        show φ ![x, 0] = 0 from φ.map_coord_zero 1 rfl]
  rw [starDiff_def]; exact Finset.sum_eq_zero fun _ _ ↦ by
    rw [Finset.sum_eq_zero (fun w _ ↦ congrArg Prod.snd ((starFold_eq_foldr φ x x _).symm ▸
      hnil (List.ofFn w))), smul_zero]

/-- Explicit evaluation of `starDiff` at `p = 3` in characteristic `3`. -/
theorem starDiff_three [CharP R 3] (φ : L [⋀^Fin 2]→ₗ[R] M) (x y : L) :
    starDiff R 3 L M φ x y =
      φ ![⁅x, y⁆, y] - φ ![⁅x, y⁆, x] + ⁅x, φ ![x, y]⁆ - ⁅y, φ ![x, y]⁆ := by
  rw [starDiff_def, show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp only [show 3 - 2 = 1 by rfl]
  rw [sum_finOne_filter_eq 0 false rfl, sum_finOne_filter_eq 1 true rfl]
  simp only [Nat.cast_one, ZMod.inv_one, ZMod.val_one, one_smul, Nat.cast_ofNat, List.ofFn_succ,
    List.ofFn_zero, List.foldr_cons, List.foldr_nil, Bool.false_eq_true, ↓reduceIte,
    zmod3_inv2_val]
  rw [nsmul_two_eq_neg_charThree R, altTwo_swap φ y x, lie_neg, lie_neg,
    show ⁅y, x⁆ = -⁅x, y⁆ from (lie_skew y x).symm, altTwo_swap φ y (-⁅x, y⁆),
    altTwo_swap φ x (-⁅x, y⁆), altTwo_neg_left, altTwo_neg_left, neg_neg, neg_neg]; abel

private abbrev starFuchsTerm (φ : L [⋀^Fin 2]→ₗ[R] M) (x y : L) (l : List L) (k : ℕ) : M :=
  (l.take k).foldr (fun a acc ↦ ⁅a, acc⁆) (match l.drop k with
    | [] => φ ![x, y] | a :: rest => φ ![rest.foldr (fun b acc ↦ ⁅acc, b⁆) ⁅x, y⁆, a])

private lemma extFoldr_snd_eq_evansFuchs (φ : L [⋀^Fin 2]→ₗ[R] M) (x y : L) (l : List L) :
    (l.foldr (fun z (acc : L × M) ↦ (⁅z, acc.1⁆, ⁅z, acc.2⁆ + φ ![z, acc.1]))
      (⁅y, x⁆, φ ![y, x])).2 = (-1 : ℤ) ^ (l.length + 1) •
      ∑ k ∈ Finset.range (l.length + 1), (-1 : ℤ) ^ k • starFuchsTerm φ x y l k := by
  have hfst : ∀ ls : List L,
      (ls.foldr (fun z (acc : L × M) ↦ (⁅z, acc.1⁆, ⁅z, acc.2⁆ + φ ![z, acc.1]))
        (⁅y, x⁆, φ ![y, x])).1 = ls.foldr (fun z acc ↦ ⁅z, acc⁆) ⁅y, x⁆ := fun ls ↦ by
    induction ls with | nil => rfl | cons _ _ ih => simp [List.foldr_cons, ih]
  induction l with
  | nil => simp [starFuchsTerm, altTwo_swap φ y x]
  | cons b bs ih =>
    rw [List.foldr_cons, List.length_cons]; dsimp only
    rw [ih, hfst bs, foldr_lie_left_eq_right x y bs]; conv_rhs => rw [Finset.sum_range_succ']
    have hs : (-1 : ℤ) ^ (bs.length + 1 + 1) = -((-1 : ℤ) ^ (bs.length + 1)) := by
      rw [pow_succ']; ring
    have htail : φ ![b, (-1 : ℤ) ^ (bs.length + 1) • bs.foldr (fun c acc ↦ ⁅acc, c⁆) ⁅x, y⁆] =
        (-1 : ℤ) ^ (bs.length + 1 + 1) • φ ![bs.foldr (fun c acc ↦ ⁅acc, c⁆) ⁅x, y⁆, b] := by
      rw [← Int.cast_smul_eq_zsmul R, altTwo_smul_right, Int.cast_smul_eq_zsmul,
        altTwo_swap φ b, zsmul_neg, ← neg_zsmul, ← hs]
    have hfirst : (-1 : ℤ) ^ (bs.length + 1 + 1) • ∑ k ∈ Finset.range (bs.length + 1),
          (-1 : ℤ) ^ (k + 1) • ⁅b, starFuchsTerm φ x y bs k⁆ =
        ⁅b, (-1 : ℤ) ^ (bs.length + 1) • ∑ k ∈ Finset.range (bs.length + 1),
          (-1 : ℤ) ^ k • starFuchsTerm φ x y bs k⁆ := by
      rw [hs, neg_zsmul, lie_zsmul, lie_sum, Finset.smul_sum, Finset.smul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ' (-1 : ℤ) k, neg_one_mul, neg_zsmul, smul_neg, neg_neg, lie_zsmul]
    simp_rw [show starFuchsTerm φ x y (b :: bs) 0 =
        φ ![bs.foldr (fun c acc ↦ ⁅acc, c⁆) ⁅x, y⁆, b] from rfl,
      show ∀ k, starFuchsTerm φ x y (b :: bs) (k + 1) = ⁅b, starFuchsTerm φ x y bs k⁆
        from fun _ ↦ rfl, pow_zero, one_zsmul, smul_add, hfirst, htail]

/-- For any odd prime `p > 2`, `starDiff` equals the explicit Evans--Fuchs double sum. -/
theorem starDiff_eq_evansFuchs [Fact p.Prime] (hp : 2 < p) (φ : L [⋀^Fin 2]→ₗ[R] M) (x y : L) :
    starDiff R p L M φ x y =
      ∑ i ∈ Finset.Ico 1 p, ((i : ZMod p)⁻¹.val) •
        ∑ w ∈ (Finset.univ : Finset (Fin (p - 2) → Bool)).filter
            (fun w ↦ (Finset.univ.filter fun k : Fin (p - 2) ↦ w k = true).card = i - 1),
          let l : List L := List.ofFn (fun t : Fin (p - 2) ↦ if w t then x else y)
          ∑ k ∈ Finset.range (p - 1), (-1 : ℤ) ^ k • (l.take k).foldr (fun a acc ↦ ⁅a, acc⁆)
            (match l.drop k with
            | [] => φ ![x, y]
            | a :: rest => φ ![rest.foldr (fun b acc ↦ ⁅acc, b⁆) ⁅x, y⁆, a]) := by
  have hev : Even (p - 1) := Nat.Odd.sub_odd ((Fact.out : p.Prime).odd_of_ne_two hp.ne') odd_one
  rw [starDiff_def]; refine Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Finset.sum_congr rfl ?_)
  intro w _
  rw [← starFold_eq_foldr, show starFold φ x y (List.ofFn w) = (boolWord x y w).foldr
      (fun z (acc : L × M) ↦ (⁅z, acc.1⁆, ⁅z, acc.2⁆ + φ ![z, acc.1])) (⁅y, x⁆, φ ![y, x]) by
    rw [starFold_eq_foldr, boolWord_eq_map, List.foldr_map], extFoldr_snd_eq_evansFuchs,
    show (boolWord x y w).length + 1 = p - 1 by simp only [boolWord, List.length_ofFn]; omega,
    hev.neg_one_pow, one_zsmul]; rfl

private lemma foldr_leftTail_eq_zero_of_nilpotent (hL : ∀ a b c : L, ⁅⁅a, b⁆, c⁆ = 0)
    (x y : L) : ∀ ls : List L, 1 ≤ ls.length → ls.foldr (fun b acc ↦ ⁅acc, b⁆) ⁅x, y⁆ = 0
  | [], h => by simp at h | [b], _ => by simp [hL]
  | _ :: b :: rest, _ => by
    have ih := foldr_leftTail_eq_zero_of_nilpotent hL x y (b :: rest) (by simp)
    simp only [List.foldr_cons] at ih ⊢; rw [ih, zero_lie]

/-- For `p > 3`, if `⁅⁅a, b⁆, c⁆ = 0` and `⁅a, ⁅b, m⁆⁆ = 0`, then `starDiff R p L M φ x y = 0`. -/
theorem starDiff_eq_zero_of_nilpotent [Fact p.Prime] (hp : 3 < p)
    (hL : ∀ a b c : L, ⁅⁅a, b⁆, c⁆ = 0) (hM : ∀ (a b : L) (m : M), ⁅a, ⁅b, m⁆⁆ = 0)
    (φ : L [⋀^Fin 2]→ₗ[R] M) (x y : L) : starDiff R p L M φ x y = 0 := by
  have hp5 : 5 ≤ p := five_le_of_prime_gt_three hp
  rw [starDiff_eq_evansFuchs (by omega : 2 < p)]
  refine Finset.sum_eq_zero fun _ _ ↦ by
    rw [Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun k hk ↦ ?_, smul_zero]
    rw [Finset.mem_range] at hk; have hlen : (boolWord x y w).length = p - 2 := by simp
    by_cases hk2 : 2 ≤ k
    · have htk : 2 ≤ ((boolWord x y w).take k).length := by rw [List.length_take, hlen]; omega
      match ht : (boolWord x y w).take k with
      | _ :: _ :: _ => rw [List.foldr_cons, List.foldr_cons, hM, smul_zero]
      | [] => simp [ht] at htk | [_] => simp [ht] at htk
    · have hdl : 2 ≤ ((boolWord x y w).drop k).length := by rw [List.length_drop, hlen]; omega
      match hd : (boolWord x y w).drop k with
      | [] => simp [hd] at hdl | [_] => simp [hd] at hdl
      | _ :: _ :: _ =>
        dsimp only; rw [foldr_leftTail_eq_zero_of_nilpotent hL x y _ (by simp),
          φ.map_coord_zero 0 rfl, foldr_lie_action_zero, smul_zero]
variable (R p L M)
/-- The `(*)`-property for `(φ, ω)`. -/
def HasStarProp (φ : L [⋀^Fin 2]→ₗ[R] M) (ω : L → M) : Prop :=
  (∀ (c : R) (x : L), ω (c • x) = c ^ p • ω x) ∧
    (∀ x y : L, ω (x + y) = ω x + ω y + starDiff R p L M φ x y)
variable {R p L M}
theorem hasStarProp_def (φ : L [⋀^Fin 2]→ₗ[R] M) (ω : L → M) :
    HasStarProp R p L M φ ω = ((∀ (c : R) (x : L), ω (c • x) = c ^ p • ω x) ∧
      (∀ x y : L, ω (x + y) = ω x + ω y + starDiff R p L M φ x y)) := by rfl

@[simp] theorem hasStarProp_iff (φ : L [⋀^Fin 2]→ₗ[R] M) (ω : L → M) :
    HasStarProp R p L M φ ω ↔ (∀ (c : R) (x : L), ω (c • x) = c ^ p • ω x) ∧
      (∀ x y : L, ω (x + y) = ω x + ω y + starDiff R p L M φ x y) := by rfl

theorem hasStarProp_zero : HasStarProp R p L M 0 (0 : L → M) :=
  ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

theorem HasStarProp.add {φ₁ φ₂ : L [⋀^Fin 2]→ₗ[R] M} {ω₁ ω₂ : L → M}
    (h₁ : HasStarProp R p L M φ₁ ω₁) (h₂ : HasStarProp R p L M φ₂ ω₂) :
    HasStarProp R p L M (φ₁ + φ₂) (ω₁ + ω₂) :=
  ⟨fun c x ↦ by simp [h₁.1 c x, h₂.1 c x, smul_add],
   fun x y ↦ by simp only [Pi.add_apply, h₁.2 x y, h₂.2 x y, starDiff_add]; abel⟩

theorem HasStarProp.smul [LieModule R L M] (r : R) {φ : L [⋀^Fin 2]→ₗ[R] M} {ω : L → M}
    (h : HasStarProp R p L M φ ω) : HasStarProp R p L M (r • φ) (r • ω) :=
  ⟨fun c x ↦ by simp only [Pi.smul_apply, h.1 c x, smul_smul, mul_comm],
   fun x y ↦ by simp only [Pi.smul_apply, h.2 x y, starDiff_smul, smul_add]⟩

theorem HasStarProp.neg [LieModule R L M] {φ : L [⋀^Fin 2]→ₗ[R] M} {ω : L → M}
    (h : HasStarProp R p L M φ ω) : HasStarProp R p L M (-φ) (-ω) := by
  rw [← neg_one_smul R φ, ← neg_one_smul R ω]; exact h.smul (-1 : R)

theorem HasStarProp.sub [LieModule R L M] {φ₁ φ₂ : L [⋀^Fin 2]→ₗ[R] M} {ω₁ ω₂ : L → M}
    (h₁ : HasStarProp R p L M φ₁ ω₁) (h₂ : HasStarProp R p L M φ₂ ω₂) :
    HasStarProp R p L M (φ₁ - φ₂) (ω₁ - ω₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h₁.add h₂.neg
end StarProperty

/-! ### Section 3: The `(**)`-Property and `doubleStarDiff` -/
section DoubleStarProperty
variable (R : Type u) (p : ℕ) (L : Type v) (M : Type w) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M]
/-- The corrected `(**)`-obstruction polynomial `doubleStarDiff R p L M α x y₁ y₂ : M` for
`α : L [⋀^Fin 3]→ₗ[R] M`, including `k = 0` and `j = p - 2`. -/
def doubleStarDiff (α : L [⋀^Fin 3]→ₗ[R] M) (x y₁ y₂ : L) : M :=
  ∑ i ∈ Finset.Ico 1 p, ((i : ZMod p)⁻¹.val) •
    ∑ w ∈ (Finset.univ : Finset (Fin (p - 2) → Bool)).filter
        (fun w ↦ (Finset.univ.filter fun k : Fin (p - 2) ↦ w k = true).card = i - 1),
      let l : List L := List.ofFn (fun t : Fin (p - 2) ↦ if w t then y₁ else y₂)
      ∑ j ∈ Finset.range (p - 1), (-1 : ℤ) ^ j • ∑ k ∈ Finset.range (j + 1), j.choose k •
        (l.take k).foldr (fun a acc ↦ ⁅a, acc⁆)
          (let x' := ((l.drop k).take (j - k)).foldl (fun acc a ↦ ⁅acc, a⁆) x
           match l.drop j with
           | [] => α ![x', y₁, y₂]
           | a :: rest => α ![x', rest.foldr (fun b acc ↦ ⁅acc, b⁆) ⁅y₁, y₂⁆, a])
variable {R p L M}
theorem doubleStarDiff_def (α : L [⋀^Fin 3]→ₗ[R] M) (x y₁ y₂ : L) :
    doubleStarDiff R p L M α x y₁ y₂ = ∑ i ∈ Finset.Ico 1 p, ((i : ZMod p)⁻¹.val) •
      ∑ w ∈ (Finset.univ : Finset (Fin (p - 2) → Bool)).filter
          (fun w ↦ (Finset.univ.filter fun k : Fin (p - 2) ↦ w k = true).card = i - 1),
        let l : List L := List.ofFn (fun t : Fin (p - 2) ↦ if w t then y₁ else y₂)
        ∑ j ∈ Finset.range (p - 1), (-1 : ℤ) ^ j • ∑ k ∈ Finset.range (j + 1), j.choose k •
          (l.take k).foldr (fun a acc ↦ ⁅a, acc⁆)
            (let x' := ((l.drop k).take (j - k)).foldl (fun acc a ↦ ⁅acc, a⁆) x
             match l.drop j with
             | [] => α ![x', y₁, y₂]
             | a :: rest => α ![x', rest.foldr (fun b acc ↦ ⁅acc, b⁆) ⁅y₁, y₂⁆, a]) := by rfl

@[simp] theorem doubleStarDiff_zero (x y₁ y₂ : L) : doubleStarDiff R p L M 0 x y₁ y₂ = 0 := by
  rw [doubleStarDiff_def]; refine Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_, smul_zero]
  rw [Finset.sum_eq_zero fun _ _ ↦ ?_, smul_zero]; dsimp only
  split <;> simp [foldr_lie_action_zero]

theorem doubleStarDiff_add (α₁ α₂ : L [⋀^Fin 3]→ₗ[R] M) (x y₁ y₂ : L) :
    doubleStarDiff R p L M (α₁ + α₂) x y₁ y₂ =
      doubleStarDiff R p L M α₁ x y₁ y₂ + doubleStarDiff R p L M α₂ x y₁ y₂ := by
  rw [doubleStarDiff_def, doubleStarDiff_def, doubleStarDiff_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← smul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun _ _ ↦ ?_); dsimp only; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← smul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun _ _ ↦ ?_); rw [← smul_add]; congr 1
  split <;> simp [foldr_lie_action_add]

theorem doubleStarDiff_smul [LieModule R L M] (c : R) (α : L [⋀^Fin 3]→ₗ[R] M) (x y₁ y₂ : L) :
    doubleStarDiff R p L M (c • α) x y₁ y₂ = c • doubleStarDiff R p L M α x y₁ y₂ := by
  rw [doubleStarDiff_def, doubleStarDiff_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [smul_comm c]; congr 1; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; dsimp only; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [smul_comm c]; congr 1; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [smul_comm c]; congr 1
  split <;> simp [foldr_lie_action_smul]

theorem doubleStarDiff_neg [LieModule R L M] (α : L [⋀^Fin 3]→ₗ[R] M) (x y₁ y₂ : L) :
    doubleStarDiff R p L M (-α) x y₁ y₂ = -doubleStarDiff R p L M α x y₁ y₂ := by
  rw [← neg_one_smul R α, doubleStarDiff_smul, neg_one_smul]

theorem doubleStarDiff_sub [LieModule R L M] (α₁ α₂ : L [⋀^Fin 3]→ₗ[R] M) (x y₁ y₂ : L) :
    doubleStarDiff R p L M (α₁ - α₂) x y₁ y₂ =
      doubleStarDiff R p L M α₁ x y₁ y₂ - doubleStarDiff R p L M α₂ x y₁ y₂ := by
  rw [sub_eq_add_neg, doubleStarDiff_add, doubleStarDiff_neg, sub_eq_add_neg]

/-- Explicit evaluation of `doubleStarDiff` at `p = 3` in characteristic `3`. -/
theorem doubleStarDiff_three [CharP R 3] (α : L [⋀^Fin 3]→ₗ[R] M) (x y₁ y₂ : L) :
    doubleStarDiff R 3 L M α x y₁ y₂ = α ![x, ⁅y₁, y₂⁆, y₂] - α ![x, ⁅y₁, y₂⁆, y₁] -
      (⁅y₂, α ![x, y₁, y₂]⁆ + α ![⁅x, y₂⁆, y₁, y₂]) +
      (⁅y₁, α ![x, y₁, y₂]⁆ + α ![⁅x, y₁⁆, y₁, y₂]) := by
  rw [doubleStarDiff_def, show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp only [show 3 - 2 = 1 by rfl, show 3 - 1 = 2 by rfl]
  rw [sum_finOne_filter_eq 0 false rfl, sum_finOne_filter_eq 1 true rfl]
  simp only [Nat.cast_one, ZMod.inv_one, ZMod.val_one, one_smul, Nat.cast_ofNat,
    List.ofFn_succ, List.ofFn_zero, Bool.false_eq_true, ↓reduceIte, zmod3_inv2_val]
  rw [nsmul_two_eq_neg_charThree R]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; simp; abel
variable (R p L M)
/-- The `(**)`-property for `(α, β)`. -/
def HasDoubleStarProp (α : L [⋀^Fin 3]→ₗ[R] M) (β : L →ₗ[R] L → M) : Prop :=
  (∀ (c : R) (x y : L), β x (c • y) = c ^ p • β x y) ∧
    (∀ (x y₁ y₂ : L), β x (y₁ + y₂) = β x y₁ + β x y₂ - doubleStarDiff R p L M α x y₁ y₂)
variable {R p L M}
theorem hasDoubleStarProp_def (α : L [⋀^Fin 3]→ₗ[R] M) (β : L →ₗ[R] L → M) :
    HasDoubleStarProp R p L M α β = ((∀ (c : R) (x y : L), β x (c • y) = c ^ p • β x y) ∧
      (∀ (x y₁ y₂ : L), β x (y₁ + y₂) = β x y₁ + β x y₂ - doubleStarDiff R p L M α x y₁ y₂)) := by
  rfl

@[simp] theorem hasDoubleStarProp_iff (α : L [⋀^Fin 3]→ₗ[R] M) (β : L →ₗ[R] L → M) :
    HasDoubleStarProp R p L M α β ↔ (∀ (c : R) (x y : L), β x (c • y) = c ^ p • β x y) ∧
      (∀ (x y₁ y₂ : L), β x (y₁ + y₂) = β x y₁ + β x y₂ - doubleStarDiff R p L M α x y₁ y₂) := by
  rfl

theorem hasDoubleStarProp_zero : HasDoubleStarProp R p L M 0 (0 : L →ₗ[R] L → M) :=
  ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

theorem HasDoubleStarProp.add {α₁ α₂ : L [⋀^Fin 3]→ₗ[R] M} {β₁ β₂ : L →ₗ[R] L → M}
    (h₁ : HasDoubleStarProp R p L M α₁ β₁) (h₂ : HasDoubleStarProp R p L M α₂ β₂) :
    HasDoubleStarProp R p L M (α₁ + α₂) (β₁ + β₂) :=
  ⟨fun c x y ↦ by simp [h₁.1 c x y, h₂.1 c x y, smul_add], fun x y₁ y₂ ↦ by
    simp only [LinearMap.add_apply, Pi.add_apply, h₁.2 x y₁ y₂, h₂.2 x y₁ y₂, doubleStarDiff_add]
    abel⟩

theorem HasDoubleStarProp.smul [LieModule R L M] (r : R) {α : L [⋀^Fin 3]→ₗ[R] M}
    {β : L →ₗ[R] L → M} (h : HasDoubleStarProp R p L M α β) :
    HasDoubleStarProp R p L M (r • α) (r • β) :=
  ⟨fun c x y ↦ by simp only [LinearMap.smul_apply, Pi.smul_apply, h.1 c x y, smul_smul, mul_comm],
   fun x y₁ y₂ ↦ by
    simp only [LinearMap.smul_apply, Pi.smul_apply, h.2 x y₁ y₂, doubleStarDiff_smul, smul_sub,
      smul_add]⟩

theorem HasDoubleStarProp.neg [LieModule R L M] {α : L [⋀^Fin 3]→ₗ[R] M} {β : L →ₗ[R] L → M}
    (h : HasDoubleStarProp R p L M α β) : HasDoubleStarProp R p L M (-α) (-β) := by
  rw [← neg_one_smul R α, ← neg_one_smul R β]; exact h.smul (-1 : R)

theorem HasDoubleStarProp.sub [LieModule R L M] {α₁ α₂ : L [⋀^Fin 3]→ₗ[R] M}
    {β₁ β₂ : L →ₗ[R] L → M} (h₁ : HasDoubleStarProp R p L M α₁ β₁)
    (h₂ : HasDoubleStarProp R p L M α₂ β₂) : HasDoubleStarProp R p L M (α₁ - α₂) (β₁ - β₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h₁.add h₂.neg
end DoubleStarProperty

/-! ### Section 4: Induced Restricted Maps `indOne`, `indTwo`, and Fundamental Theorems -/
section InducedMaps
variable (R : Type u) (p : ℕ) (L : Type v) (M : Type w) [CommRing R] [CharP R p] [Fact p.Prime]
  [LieRing L] [LieAlgebra R L] [RestrictedLieAlgebra R p L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M]

/-- Induced map `indOne R p L M f : L → M` for `f : L [⋀^Fin 1]→ₗ[R] M`. -/
def indOne (f : L [⋀^Fin 1]→ₗ[R] M) (x : L) : M :=
  f ![RestrictedLieAlgebra.pMap (R := R) (p := p) x] -
    (LieModule.toEnd R L M x ^ (p - 1)) (f ![x])
variable {R p L M}
theorem indOne_def (f : L [⋀^Fin 1]→ₗ[R] M) (x : L) :
    indOne R p L M f x = f ![RestrictedLieAlgebra.pMap (R := R) (p := p) x] -
      (LieModule.toEnd R L M x ^ (p - 1)) (f ![x]) := by rfl

@[simp] theorem indOne_zero (x : L) : indOne R p L M 0 x = 0 := by simp [indOne_def]

theorem indOne_add (f₁ f₂ : L [⋀^Fin 1]→ₗ[R] M) (x : L) :
    indOne R p L M (f₁ + f₂) x = indOne R p L M f₁ x + indOne R p L M f₂ x := by
  simp only [indOne_def, add_apply, map_add]; abel

theorem indOne_smul (c : R) (f : L [⋀^Fin 1]→ₗ[R] M) (x : L) :
    indOne R p L M (c • f) x = c • indOne R p L M f x := by
  simp only [indOne_def, smul_apply, map_smul, smul_sub]

theorem indOne_neg (f : L [⋀^Fin 1]→ₗ[R] M) (x : L) :
    indOne R p L M (-f) x = -indOne R p L M f x := by
  rw [← neg_one_smul R f, indOne_smul, neg_one_smul]

theorem indOne_sub (f₁ f₂ : L [⋀^Fin 1]→ₗ[R] M) (x : L) :
    indOne R p L M (f₁ - f₂) x = indOne R p L M f₁ x - indOne R p L M f₂ x := by
  rw [sub_eq_add_neg, indOne_add, indOne_neg, sub_eq_add_neg]

/-- The induced `p`-map component of any `0`-coboundary `ceDiff 0 ω` vanishes identically. -/
theorem indOne_ceDiff_zero [IsRestrictedLieModule R p L M]
    (ω : L [⋀^Fin 0]→ₗ[R] M) (x : L) : indOne R p L M (ceDiff R L M 0 ω) x = 0 := by
  rw [indOne_def, ceDiff_zero_apply, ceDiff_zero_apply]
  simp only [Matrix.cons_val_zero, map_neg, sub_neg_eq_add, IsRestrictedLieModule.pMap_lie]
  rw [← LieModule.toEnd_apply_apply (R := R) L M x, ← mul_apply_eq_comp, ← pow_succ,
    Nat.sub_add_cancel (Fact.out : p.Prime).one_le, neg_add_cancel]

private def pertRep (f : L [⋀^Fin 1]→ₗ[R] M) : L →+ Module.End R (M × R) where
  toFun x :=
    { toFun := fun q ↦ (⁅x, q.1⁆ + q.2 • f ![x], 0)
      map_add' := fun _ _ ↦ Prod.ext (by simp [lie_add, add_smul]; abel) (by simp)
      map_smul' := fun _ _ ↦ Prod.ext (by simp [lie_smul, ← smul_smul]) (by simp) }
  map_zero' := LinearMap.ext fun ⟨_, _⟩ ↦
    Prod.ext (by simp [show f ![0] = 0 from f.map_coord_zero 0 rfl]) rfl
  map_add' x y := LinearMap.ext fun ⟨_, _⟩ ↦
    Prod.ext (by simp [add_lie, f.map_vecCons_add ![] x y, smul_add]; abel) (by simp)

private def shiftEnd : M →+ Module.End R (M × R) where
  toFun a :=
    { toFun := fun q ↦ (q.2 • a, 0)
      map_add' := fun _ _ ↦ Prod.ext (by simp [add_smul]) (by simp)
      map_smul' := fun _ _ ↦ Prod.ext (by simp [← smul_smul]) (by simp) }
  map_zero' := LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp) rfl
  map_add' _ _ := LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp [smul_add]) (by simp)

private lemma pertRep_pow_succ (f : L [⋀^Fin 1]→ₗ[R] M) (x : L) :
    ∀ (k : ℕ) (m : M) (r : R), (pertRep f x ^ (k + 1)) (m, r) =
      ((LieModule.toEnd R L M x ^ (k + 1)) m + r • (LieModule.toEnd R L M x ^ k) (f ![x]), 0)
  | 0, _, _ => by simp [pow_one, pow_zero, pertRep]
  | k + 1, m, r => by
    rw [pow_succ', mul_apply_eq_comp, pertRep_pow_succ f x k m r]
    refine Prod.ext ?_ (by simp [pertRep])
    dsimp only [pertRep, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [zero_smul, add_zero, lie_add, lie_smul, ← LieModule.toEnd_apply_apply (R := R) L M x,
      ← LieModule.toEnd_apply_apply (R := R) L M x, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
      ← pow_succ', ← pow_succ']

private lemma pertRep_pMap_sub_pow [IsRestrictedLieModule R p L M]
    (f : L [⋀^Fin 1]→ₗ[R] M) (x : L) :
    pertRep f (RestrictedLieAlgebra.pMap (R := R) (p := p) x) - pertRep f x ^ p =
      shiftEnd (R := R) (indOne R p L M f x) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  rw [show pertRep f x ^ p = pertRep f x ^ (p - 1 + 1) by congr 1; omega]
  refine LinearMap.ext fun ⟨m, r⟩ ↦ ?_; rw [LinearMap.sub_apply, pertRep_pow_succ]
  refine Prod.ext ?_ (by simp [pertRep, shiftEnd]); rw [Prod.fst_sub]
  dsimp only [pertRep, shiftEnd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [IsRestrictedLieModule.pMap_lie, indOne_def, Nat.sub_add_cancel hp, smul_sub]; abel

private lemma pertRep_lie_shiftEnd (f : L [⋀^Fin 1]→ₗ[R] M) (z : L) (a : M) :
    let _ := LieRing.ofAssociativeRing (A := Module.End R (M × R))
    ⁅pertRep f z, shiftEnd (R := R) a⁆ = shiftEnd (R := R) ⁅z, a⁆ := by
  let _ := LieRing.ofAssociativeRing (A := Module.End R (M × R))
  refine LinearMap.ext fun ⟨_, _⟩ ↦ ?_; rw [Ring.lie_def, LinearMap.sub_apply]
  exact Prod.ext (by simp [mul_apply_eq_comp, pertRep, shiftEnd]) (by simp [pertRep, shiftEnd])

private lemma pertRep_lie_pertRep (f : L [⋀^Fin 1]→ₗ[R] M) (u v : L) :
    let _ := LieRing.ofAssociativeRing (A := Module.End R (M × R))
    ⁅pertRep f u, pertRep f v⁆ =
      pertRep f ⁅u, v⁆ - shiftEnd (R := R) (ceDiff R L M 1 f ![u, v]) := by
  let _ := LieRing.ofAssociativeRing (A := Module.End R (M × R))
  refine LinearMap.ext fun ⟨_, _⟩ ↦ ?_; rw [Ring.lie_def, LinearMap.sub_apply, LinearMap.sub_apply]
  refine Prod.ext ?_ (by simp [mul_apply_eq_comp, pertRep, shiftEnd])
  simp only [Prod.fst_sub, mul_apply_eq_comp, pertRep, shiftEnd, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, ceDiff_one_apply, lie_add, lie_smul,
    zero_smul, add_zero, smul_add, smul_neg]; rw [leibniz_lie]; abel

private lemma pertRep_foldr_sub (f : L [⋀^Fin 1]→ₗ[R] M) (x y : L) : ∀ l : List Bool,
    let _ := LieRing.ofAssociativeRing (A := Module.End R (M × R))
    pertRep f (List.foldr (fun b acc ↦ ⁅if b then x else y, acc⁆) ⁅y, x⁆ l) -
      List.foldr (fun b acc ↦ ⁅if b then pertRep f x else pertRep f y, acc⁆)
        ⁅pertRep f y, pertRep f x⁆ l =
    shiftEnd (R := R) (starFold (ceDiff R L M 1 f) x y l).2
  | [] => by simp [starFold, pertRep_lie_pertRep]
  | b :: bs => by
    let _ := LieRing.ofAssociativeRing (A := Module.End R (M × R))
    simp only [List.foldr_cons]
    have hQ : bs.foldr (fun b acc ↦ ⁅if b then pertRep f x else pertRep f y, acc⁆)
        ⁅pertRep f y, pertRep f x⁆ =
        pertRep f (bs.foldr (fun b acc ↦ ⁅if b then x else y, acc⁆) ⁅y, x⁆) -
          shiftEnd (R := R) (starFold (ceDiff R L M 1 f) x y bs).2 := by
      rw [← pertRep_foldr_sub f x y bs]; abel
    rw [show (if b then pertRep f x else pertRep f y) = pertRep f (if b then x else y) by
        cases b <;> rfl, hQ, lie_sub, pertRep_lie_pertRep, pertRep_lie_shiftEnd]
    rw [starFold_cons, foldr_ext_fst_bool (ceDiff R L M 1 f) x y bs, map_add]; abel

/-- **Fundamental `(*)` compatibility theorem**: `indOne f` has `HasStarProp` w.r.t.
`ceDiff 1 f`. -/
theorem hasStarProp_ceDiff_indOne [IsRestrictedLieModule R p L M]
    (f : L [⋀^Fin 1]→ₗ[R] M) : HasStarProp R p L M (ceDiff R L M 1 f) (indOne R p L M f) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  refine ⟨fun c x ↦ ?_, fun x y ↦ ?_⟩
  · rw [indOne_def, indOne_def, RestrictedLieAlgebra.pMap_smul, f.map_vecCons_smul ![] (c ^ p),
      f.map_vecCons_smul ![] c, map_smul (LieModule.toEnd R L M), smul_pow, LinearMap.smul_apply,
      map_smul, smul_smul, ← pow_succ, Nat.sub_add_cancel hp, smul_sub]
  · let _ := LieRing.ofAssociativeRing (A := Module.End R (M × R))
    have hjac := LieAlgebra.add_pow_prime_eq_add_jacobsonSum (R := R) (p := p)
      (pertRep f x) (pertRep f y)
    have hpert : pertRep f (LieAlgebra.jacobsonSum L p x y) -
        LieAlgebra.jacobsonSum (Module.End R (M × R)) p (pertRep f x) (pertRep f y) =
        shiftEnd (R := R) (starDiff R p L M (ceDiff R L M 1 f) x y) := by
      rw [LieAlgebra.jacobsonSum_def, LieAlgebra.jacobsonSum_def, starDiff_def, map_sum, map_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Ico] at hi
      simp only [LieAlgebra.jacobsonTerm_def, LieAlgebra.jacobsonScaledTerm_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd hi h), map_nsmul, ← nsmul_sub, map_sum,
        ← Finset.sum_sub_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun w _ ↦ pertRep_foldr_sub f x y (List.ofFn w))
    have hm : pertRep f (RestrictedLieAlgebra.pMap (R := R) (p := p) (x + y)) -
        pertRep f (x + y) ^ p =
        (pertRep f (RestrictedLieAlgebra.pMap (R := R) (p := p) x) - pertRep f x ^ p) +
        (pertRep f (RestrictedLieAlgebra.pMap (R := R) (p := p) y) - pertRep f y ^ p) +
        (pertRep f (LieAlgebra.jacobsonSum L p x y) -
          LieAlgebra.jacobsonSum (Module.End R (M × R)) p (pertRep f x) (pertRep f y)) := by
      rw [RestrictedLieAlgebra.pMap_add, map_add, map_add, map_add, hjac]; abel
    rw [pertRep_pMap_sub_pow, pertRep_pMap_sub_pow, pertRep_pMap_sub_pow, hpert] at hm
    simpa [shiftEnd] using congrArg (fun T : Module.End R (M × R) ↦ (T (0, 1)).1) hm

private lemma iterate_lie_right_add (y : L) : ∀ (k : ℕ) (x₁ x₂ : L),
    ((fun z ↦ ⁅z, y⁆)^[k]) (x₁ + x₂) = ((fun z ↦ ⁅z, y⁆)^[k]) x₁ + ((fun z ↦ ⁅z, y⁆)^[k]) x₂
  | 0, _, _ => rfl
  | k + 1, _, _ => by simp [Function.iterate_succ_apply', iterate_lie_right_add y k, add_lie]

private lemma iterate_lie_right_smul (y : L) : ∀ (k : ℕ) (c : R) (x : L),
    ((fun z ↦ ⁅z, y⁆)^[k]) (c • x) = c • ((fun z ↦ ⁅z, y⁆)^[k]) x
  | 0, _, _ => rfl
  | k + 1, _, _ => by simp [Function.iterate_succ_apply', iterate_lie_right_smul y k, smul_lie]

private lemma iterate_lie_right_smul_right (y : L) : ∀ (k : ℕ) (c : R) (x : L),
    ((fun z ↦ ⁅z, c • y⁆)^[k]) x = c ^ k • ((fun z ↦ ⁅z, y⁆)^[k]) x
  | 0, _, _ => by simp
  | k + 1, c, x => by
    rw [Function.iterate_succ_apply', iterate_lie_right_smul_right y k c x, lie_smul, smul_lie,
      smul_smul, mul_comm c, ← pow_succ, Function.iterate_succ_apply']

variable (R p L M)
/-- Induced map `indTwo R p L M α β : L →ₗ[R] L → M` associated to `(α, β)`. -/
def indTwo (α : L [⋀^Fin 2]→ₗ[R] M) (β : L → M) : L →ₗ[R] L → M where
  toFun x y := α ![x, RestrictedLieAlgebra.pMap (R := R) (p := p) y] -
    (∑ i ∈ Finset.range p, (-1 : ℤ) ^ i •
      (LieModule.toEnd R L M y ^ i) (α ![((fun z ↦ ⁅z, y⁆)^[p - 1 - i]) x, y])) + ⁅x, β y⁆
  map_add' _ _ := by
    ext y; simp only [Pi.add_apply, AlternatingMap.map_vecCons_add, iterate_lie_right_add, map_add,
      smul_add, Finset.sum_add_distrib, add_lie]; abel
  map_smul' _ _ := by
    ext y; simp only [RingHom.id_apply, Pi.smul_apply, AlternatingMap.map_vecCons_smul,
      iterate_lie_right_smul, map_smul, smul_lie, smul_sub, smul_add]; congr 2
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R, smul_smul, smul_smul, mul_comm]
variable {R p L M}
theorem indTwo_def (α : L [⋀^Fin 2]→ₗ[R] M) (β : L → M) :
    (indTwo R p L M α β : L → L → M) = fun x y ↦
      α ![x, RestrictedLieAlgebra.pMap (R := R) (p := p) y] - (∑ i ∈ Finset.range p,
        (-1 : ℤ) ^ i • (LieModule.toEnd R L M y ^ i)
          (α ![((fun z ↦ ⁅z, y⁆)^[p - 1 - i]) x, y])) + ⁅x, β y⁆ := by rfl

@[simp] theorem indTwo_apply (α : L [⋀^Fin 2]→ₗ[R] M) (β : L → M) (x y : L) :
    indTwo R p L M α β x y = α ![x, RestrictedLieAlgebra.pMap (R := R) (p := p) y] -
      (∑ i ∈ Finset.range p, (-1 : ℤ) ^ i • (LieModule.toEnd R L M y ^ i)
        (α ![((fun z ↦ ⁅z, y⁆)^[p - 1 - i]) x, y])) + ⁅x, β y⁆ := by rfl

@[simp] theorem indTwo_zero : indTwo R p L M 0 0 = 0 := by ext x y; simp

theorem indTwo_add (α₁ α₂ : L [⋀^Fin 2]→ₗ[R] M) (β₁ β₂ : L → M) :
    indTwo R p L M (α₁ + α₂) (β₁ + β₂) = indTwo R p L M α₁ β₁ + indTwo R p L M α₂ β₂ := by
  ext x y; simp only [indTwo_apply, LinearMap.add_apply, Pi.add_apply, add_apply, map_add,
    smul_add, Finset.sum_add_distrib, lie_add]; abel

theorem indTwo_smul (c : R) (α : L [⋀^Fin 2]→ₗ[R] M) (β : L → M) :
    indTwo R p L M (c • α) (c • β) = c • indTwo R p L M α β := by
  ext x y; simp only [indTwo_apply, LinearMap.smul_apply, Pi.smul_apply, smul_apply, map_smul,
    lie_smul, smul_sub, smul_add]; congr 2; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R, smul_smul, smul_smul, mul_comm]

theorem indTwo_neg (α : L [⋀^Fin 2]→ₗ[R] M) (β : L → M) :
    indTwo R p L M (-α) (-β) = -indTwo R p L M α β := by
  rw [← neg_one_smul R α, ← neg_one_smul R β, indTwo_smul, neg_one_smul]

theorem indTwo_sub (α₁ α₂ : L [⋀^Fin 2]→ₗ[R] M) (β₁ β₂ : L → M) :
    indTwo R p L M (α₁ - α₂) (β₁ - β₂) = indTwo R p L M α₁ β₁ - indTwo R p L M α₂ β₂ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, indTwo_add, indTwo_neg, sub_eq_add_neg]

section
omit [CharP R p] [Fact p.Prime] [RestrictedLieAlgebra R p L]
/-- Explicit evaluation of `indTwo` at `p = 3`. -/
theorem indTwo_p3_eq [CharP R 3] [RestrictedLieAlgebra R 3 L]
    (α : L [⋀^Fin 2]→ₗ[R] M) (β : L → M) (x y : L) :
    indTwo R 3 L M α β x y = α ![x, RestrictedLieAlgebra.pMap (R := R) (p := 3) y] -
      α ![⁅⁅x, y⁆, y⁆, y] + ⁅y, α ![⁅x, y⁆, y]⁆ - ⁅y, ⁅y, α ![x, y]⁆⁆ + ⁅x, β y⁆ := by
  rw [indTwo_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, one_zsmul, pow_one, neg_one_zsmul, one_apply_eq_self, pow_two,
    neg_one_mul, neg_neg, mul_apply_eq_comp, LieModule.toEnd_apply_apply]
  rw [show ((fun z ↦ ⁅z, y⁆)^[3 - 1 - 0]) x = ⁅⁅x, y⁆, y⁆ by rfl,
    show ((fun z ↦ ⁅z, y⁆)^[3 - 1 - 1]) x = ⁅x, y⁆ by rfl,
    show ((fun z ↦ ⁅z, y⁆)^[3 - 1 - 2]) x = x by rfl]; abel
end

/-- For `p > 3`, if `⁅⁅a, b⁆, c⁆ = 0` and `⁅a, ⁅b, m⁆⁆ = 0`, then
`indTwo α β x y = α ![x, pMap y] + ⁅x, β y⁆`. -/
theorem indTwo_eq_of_nilpotent (hp : 3 < p)
    (hL : ∀ a b c : L, ⁅⁅a, b⁆, c⁆ = 0) (hM : ∀ (a b : L) (m : M), ⁅a, ⁅b, m⁆⁆ = 0)
    (α : L [⋀^Fin 2]→ₗ[R] M) (β : L → M) (x y : L) :
    indTwo R p L M α β x y =
      α ![x, RestrictedLieAlgebra.pMap (R := R) (p := p) y] + ⁅x, β y⁆ := by
  have hp5 : 5 ≤ p := five_le_of_prime_gt_three hp
  have hiter0 : ∀ m, 2 ≤ m → ((fun z ↦ ⁅z, y⁆)^[m]) x = 0 := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => simp [hL] | succ _ _ ih => rw [Function.iterate_succ_apply', ih, zero_lie]
  have hpow0 : ∀ i (m : M), 2 ≤ i → (LieModule.toEnd R L M y ^ i) m = 0 := fun i m hi ↦ by
    induction i, hi using Nat.le_induction with
    | base => rw [pow_two, mul_apply_eq_comp, LieModule.toEnd_apply_apply,
        LieModule.toEnd_apply_apply, hM]
    | succ _ _ ih => rw [pow_succ', mul_apply_eq_comp, ih, map_zero]
  rw [indTwo_apply]; suffices h : (∑ i ∈ Finset.range p, (-1 : ℤ) ^ i •
      (LieModule.toEnd R L M y ^ i) (α ![((fun z ↦ ⁅z, y⁆)^[p - 1 - i]) x, y])) = 0 by
    rw [h, sub_zero]
  refine Finset.sum_eq_zero fun i hi ↦ ?_; rw [Finset.mem_range] at hi
  by_cases hi2 : 2 ≤ i
  · rw [hpow0 i _ hi2, smul_zero]
  · rw [hiter0 (p - 1 - i) (by omega), α.map_coord_zero 0 rfl, map_zero, smul_zero]

private lemma zsmul_neg_one_pow_prime {A : Type*} [AddCommGroup A] [Module R A] (a : A) :
    (-1 : ℤ) ^ p • a = -a := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hodd
  · have h2 : (2 : ℕ) • a = 0 := by
      rw [← Nat.cast_smul_eq_nsmul R 2 a, CharP.cast_eq_zero, zero_smul]
    rw [pow_two, neg_one_mul, neg_neg, one_zsmul, two_nsmul] at *
    exact eq_neg_of_add_eq_zero_left h2
  · rw [Odd.neg_one_pow hodd, neg_one_zsmul]

private def extBracket (φ : L [⋀^Fin 2]→ₗ[R] M) (a b : L × M) : L × M :=
  (⁅a.1, b.1⁆, ⁅a.1, b.2⁆ - ⁅b.1, a.2⁆ + φ ![a.1, b.1])

private def adExt (φ : L [⋀^Fin 2]→ₗ[R] M) : L × M →+ Module.End R (L × M) where
  toFun a :=
    { toFun := fun b ↦ extBracket φ a b
      map_add' := fun _ _ ↦ by ext <;> simp [extBracket, lie_add, add_lie, altTwo_add_right]; abel
      map_smul' := fun _ _ ↦ by
        ext <;> simp [extBracket, lie_smul, smul_lie, altTwo_smul_right, smul_add, smul_sub] }
  map_zero' := LinearMap.ext fun ⟨b1, _⟩ ↦ Prod.ext (by simp [extBracket])
    (by simp [extBracket, show φ ![0, b1] = 0 from φ.map_coord_zero 0 rfl])
  map_add' _ _ := LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp [extBracket, add_lie])
    (by simp [extBracket, add_lie, lie_add, AlternatingMap.map_vecCons_add]; abel)

private lemma adExt_pow_apply (φ : L [⋀^Fin 2]→ₗ[R] M) (y x : L) : ∀ k : ℕ,
    (adExt φ (y, 0) ^ k) (x, 0) = ((-1 : ℤ) ^ k • ((fun z ↦ ⁅z, y⁆)^[k] x),
      (-1 : ℤ) ^ k • ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i •
        (LieModule.toEnd R L M y ^ i) (φ ![((fun z ↦ ⁅z, y⁆)^[k - 1 - i]) x, y]))
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', mul_apply_eq_comp, adExt_pow_apply φ y x k]
    change extBracket φ (y, 0) _ = _; dsimp only [extBracket]
    set f := fun z : L ↦ ⁅z, y⁆; set T := LieModule.toEnd R L M y
    have hs : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by rw [pow_succ']; ring
    have h1 : ⁅y, (-1 : ℤ) ^ k • (f^[k] x)⁆ = (-1 : ℤ) ^ (k + 1) • (f^[k + 1] x) := by
      rw [lie_zsmul, ← lie_skew y, zsmul_neg, Function.iterate_succ_apply', hs, neg_zsmul]
    have hφ : φ ![y, (-1 : ℤ) ^ k • (f^[k] x)] = (-1 : ℤ) ^ (k + 1) • φ ![f^[k] x, y] := by
      rw [← Int.cast_smul_eq_zsmul R, altTwo_smul_right, Int.cast_smul_eq_zsmul, altTwo_swap φ y,
        zsmul_neg, hs, neg_zsmul]
    have hsh : (-1 : ℤ) ^ k • ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i •
          ⁅y, (T ^ i) (φ ![f^[k - 1 - i] x, y])⁆ =
        (-1 : ℤ) ^ (k + 1) • ∑ i ∈ Finset.range k, (-1 : ℤ) ^ (i + 1) •
          (T ^ (i + 1)) (φ ![f^[k - (i + 1)] x, y]) := by
      rw [hs, neg_zsmul, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ', neg_one_mul, neg_zsmul, smul_neg, neg_neg, pow_succ',
        mul_apply_eq_comp, LieModule.toEnd_apply_apply, show k - (i + 1) = k - 1 - i by omega]
    refine Prod.ext h1 ?_; dsimp only
    rw [lie_zero, sub_zero, hφ, lie_zsmul, lie_sum]; simp_rw [lie_zsmul]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_zsmul, one_apply_eq_self]
    rw [smul_add, hsh, add_comm]

private lemma adExt_pMap_diff (φ : L [⋀^Fin 2]→ₗ[R] M) (ω : L → M) (x y : L) :
    (adExt φ (y, 0) ^ p - adExt φ (RestrictedLieAlgebra.pMap (R := R) (p := p) y, ω y)) (x, 0) =
      (0, indTwo R p L M φ ω x y) := by
  rw [LinearMap.sub_apply, adExt_pow_apply]; refine Prod.ext ?_ ?_
  · rw [Prod.fst_sub]; dsimp only; change _ - ⁅RestrictedLieAlgebra.pMap (R := R) (p := p) y, x⁆ = 0
    rw [zsmul_neg_one_pow_prime (R := R) (p := p),
      ← lie_skew (RestrictedLieAlgebra.pMap (R := R) (p := p) y) x, sub_neg_eq_add,
      RestrictedLieAlgebra.lie_pMap, neg_add_cancel]
  · rw [Prod.snd_sub]; dsimp only
    change _ - (⁅RestrictedLieAlgebra.pMap (R := R) (p := p) y, (0 : M)⁆ - ⁅x, ω y⁆ +
        φ ![RestrictedLieAlgebra.pMap (R := R) (p := p) y, x]) = _
    rw [zsmul_neg_one_pow_prime (R := R) (p := p), lie_zero, zero_sub,
      altTwo_swap φ (RestrictedLieAlgebra.pMap (R := R) (p := p) y) x, indTwo_apply]; abel

private def liftLin (ψ : L →ₗ[R] M) : Module.End R (L × M) where
  toFun b := (0, ψ b.1)
  map_add' _ _ := Prod.ext (by simp) (map_add _ _ _)
  map_smul' _ _ := Prod.ext (by simp) (map_smul _ _ _)

private def deltaLin (z : L) : (L →ₗ[R] M) →ₗ[R] (L →ₗ[R] M) where
  toFun ψ := { toFun := fun u ↦ ⁅z, ψ u⁆ + ψ ⁅u, z⁆
               map_add' := fun _ _ ↦ by simp [add_lie, lie_add]; abel
               map_smul' := fun _ _ ↦ by simp [smul_lie, lie_smul] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [lie_add]; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [lie_smul]

private def tailAltLin (α : L [⋀^Fin 3]→ₗ[R] M) (a b : L) : L →ₗ[R] M where
  toFun u := α ![u, a, b]; map_add' _ _ := α.map_vecCons_add ![a, b] _ _
  map_smul' _ _ := α.map_vecCons_smul ![a, b] _ _

private lemma adExt_lie_adExt (φ : L [⋀^Fin 2]→ₗ[R] M) (a b : L × M) :
    let _ := LieRing.ofAssociativeRing (A := Module.End R (L × M))
    ⁅adExt φ a, adExt φ b⁆ =
      adExt φ (extBracket φ a b) - liftLin (tailAltLin (ceDiff R L M 2 φ) a.1 b.1) := by
  let _ := LieRing.ofAssociativeRing (A := Module.End R (L × M))
  refine LinearMap.ext fun ⟨u, m⟩ ↦ ?_; rw [Ring.lie_def, LinearMap.sub_apply, LinearMap.sub_apply]
  refine Prod.ext (by
    simp only [Prod.fst_sub, adExt, extBracket, liftLin, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp, sub_zero]; rw [leibniz_lie]; abel) ?_
  simp only [Prod.snd_sub, adExt, extBracket, liftLin, tailAltLin, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp, ceDiff_two_apply,
    lie_add, lie_sub]
  rw [altTwo_swap φ b.1 u, altTwo_swap φ a.1 u,
    show φ ![a.1, ⁅b.1, u⁆] = φ ![⁅u, b.1⁆, a.1] by
      rw [← lie_skew u b.1, altTwo_neg_left, altTwo_swap φ a.1],
    show φ ![b.1, ⁅a.1, u⁆] = φ ![⁅u, a.1⁆, b.1] by
      rw [← lie_skew u a.1, altTwo_neg_left, altTwo_swap φ b.1],
    altTwo_swap φ ⁅a.1, b.1⁆ u, leibniz_lie a.1 b.1 m, leibniz_lie a.1 u b.2,
    leibniz_lie b.1 u a.2]; simp only [lie_neg]; abel

private lemma adExt_lie_liftLin (φ : L [⋀^Fin 2]→ₗ[R] M) (z : L) (ψ : L →ₗ[R] M) :
    let _ := LieRing.ofAssociativeRing (A := Module.End R (L × M))
    ⁅adExt φ (z, 0), liftLin ψ⁆ = liftLin (deltaLin z ψ) := by
  let _ := LieRing.ofAssociativeRing (A := Module.End R (L × M))
  refine LinearMap.ext fun ⟨u, _⟩ ↦ ?_; rw [Ring.lie_def, LinearMap.sub_apply]
  refine Prod.ext (by simp [adExt, extBracket, liftLin, mul_apply_eq_comp]) ?_
  simp only [Prod.snd_sub, mul_apply_eq_comp, adExt, extBracket, liftLin, deltaLin,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, lie_zero, sub_zero]
  rw [φ.map_coord_zero 1 rfl, ← lie_skew u z, map_neg]; abel

private def psiList (α : L [⋀^Fin 3]→ₗ[R] M) (y₁ y₂ : L) : List L → (L →ₗ[R] M)
  | [] => -tailAltLin α y₂ y₁
  | z :: rest => deltaLin z (psiList α y₁ y₂ rest) -
      tailAltLin α z (rest.foldr (fun b acc ↦ ⁅b, acc⁆) ⁅y₂, y₁⁆)

omit [LieModule R L M] in
private lemma extFoldr2_fst (φ : L [⋀^Fin 2]→ₗ[R] M) (y₁ y₂ : L) : ∀ l : List L,
    (l.foldr (fun z acc ↦ extBracket φ (z, 0) acc) (extBracket φ (y₂, 0) (y₁, 0))).1 =
      l.foldr (fun b acc ↦ ⁅b, acc⁆) ⁅y₂, y₁⁆
  | [] => rfl | a :: rest => congrArg (⁅a, ·⁆) (extFoldr2_fst φ y₁ y₂ rest)

private lemma adFoldr2_sub_adExt (φ : L [⋀^Fin 2]→ₗ[R] M) (y₁ y₂ : L) : ∀ l : List L,
    let _ := LieRing.ofAssociativeRing (A := Module.End R (L × M))
    l.foldr (fun z acc ↦ ⁅adExt φ (z, 0), acc⁆) ⁅adExt φ (y₂, 0), adExt φ (y₁, 0)⁆ -
      adExt φ (l.foldr (fun z acc ↦ extBracket φ (z, 0) acc) (extBracket φ (y₂, 0) (y₁, 0))) =
      liftLin (psiList (ceDiff R L M 2 φ) y₁ y₂ l)
  | [] => by
    let _ := LieRing.ofAssociativeRing (A := Module.End R (L × M))
    simp only [List.foldr_nil, adExt_lie_adExt, psiList]
    exact LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp [liftLin]) (by simp [liftLin])
  | z :: rest => by
    let _ := LieRing.ofAssociativeRing (A := Module.End R (L × M))
    simp only [List.foldr_cons, psiList]
    rw [eq_add_of_sub_eq (adFoldr2_sub_adExt φ y₁ y₂ rest), lie_add, adExt_lie_adExt,
      adExt_lie_liftLin, extFoldr2_fst]
    exact LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp [liftLin]) (by simp [liftLin]; abel)

private abbrev psiFuchsTerm (α : L [⋀^Fin 3]→ₗ[R] M) (y₁ y₂ : L) (l : List L) (j : ℕ) :
    L →ₗ[R] M :=
  (l.take j).foldr (fun z acc ↦ deltaLin z acc) (match l.drop j with
    | [] => tailAltLin α y₁ y₂
    | a :: rest => tailAltLin α (rest.foldr (fun b acc ↦ ⁅acc, b⁆) ⁅y₁, y₂⁆) a)

private lemma psiList_eq_sum (α : L [⋀^Fin 3]→ₗ[R] M) (y₁ y₂ : L) : ∀ l : List L,
    psiList α y₁ y₂ l = (-1 : ℤ) ^ l.length • ∑ j ∈ Finset.range (l.length + 1),
      (-1 : ℤ) ^ j • psiFuchsTerm α y₁ y₂ l j
  | [] => by ext u; simp [psiList, psiFuchsTerm, tailAltLin, altThree_swap12 α u y₂ y₁]
  | b :: bs => by
    rw [psiList, psiList_eq_sum α y₁ y₂ bs, List.length_cons]
    conv_rhs => rw [Finset.sum_range_succ']
    have h1 : deltaLin b ((-1 : ℤ) ^ bs.length • ∑ j ∈ Finset.range (bs.length + 1),
          (-1 : ℤ) ^ j • psiFuchsTerm α y₁ y₂ bs j) = (-1 : ℤ) ^ (bs.length + 1) •
        ∑ j ∈ Finset.range (bs.length + 1), (-1 : ℤ) ^ (j + 1) •
          deltaLin b (psiFuchsTerm α y₁ y₂ bs j) := by
      rw [map_zsmul, map_sum, pow_succ' (-1 : ℤ) bs.length, neg_one_mul, neg_zsmul,
        Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul, pow_succ' (-1 : ℤ) j, neg_one_mul, neg_zsmul, smul_neg, neg_neg]
    have htail : -tailAltLin α b (bs.foldr (fun c acc ↦ ⁅c, acc⁆) ⁅y₂, y₁⁆) =
        (-1 : ℤ) ^ (bs.length + 1) • (-1 : ℤ) ^ 0 •
          tailAltLin α (bs.foldr (fun c acc ↦ ⁅acc, c⁆) ⁅y₁, y₂⁆) b := by
      ext u; change -(α ![u, b, _]) = _
      rw [foldr_lie_left_eq_right, altThree_zsmul_last, altThree_swap12 α u b, zsmul_neg,
        neg_neg, pow_zero, one_zsmul]; rfl
    simp_rw [show ∀ j, psiFuchsTerm α y₁ y₂ (b :: bs) (j + 1) =
        deltaLin b (psiFuchsTerm α y₁ y₂ bs j) from fun _ ↦ rfl,
      show psiFuchsTerm α y₁ y₂ (b :: bs) 0 =
        tailAltLin α (bs.foldr (fun c acc ↦ ⁅acc, c⁆) ⁅y₁, y₂⁆) b from rfl, smul_add]
    rw [h1, sub_eq_add_neg, htail]

private lemma foldr_deltaLin_apply :
    ∀ (j : ℕ) (v : Fin j → L) (ψ : L →ₗ[R] M) (x : L),
      ((List.ofFn v).foldr (fun z acc ↦ deltaLin z acc) ψ) x = ∑ S : Finset (Fin j),
        ((List.finRange j).filter (· ∈ S) |>.map v).foldr (fun a acc ↦ ⁅a, acc⁆)
          (ψ (((List.finRange j).filter (· ∉ S) |>.map v).foldl (fun acc a ↦ ⁅acc, a⁆) x))
  | 0, _, _, _ => by simp
  | j + 1, v, ψ, x => by
    rw [List.ofFn_succ, List.foldr_cons]
    change ⁅v 0, ((List.ofFn (Fin.tail v)).foldr (fun z acc ↦ deltaLin z acc) ψ) x⁆ +
      ((List.ofFn (Fin.tail v)).foldr (fun z acc ↦ deltaLin z acc) ψ) ⁅x, v 0⁆ = _
    rw [foldr_deltaLin_apply j (Fin.tail v) ψ x, foldr_deltaLin_apply j (Fin.tail v) ψ ⁅x, v 0⁆,
      lie_sum]
    let e : Finset (Fin j) ⊕ Finset (Fin j) ≃ Finset (Fin (j + 1)) :=
      { toFun := Sum.elim (fun S ↦ insert 0 (S.map (Fin.succEmb j))) (·.map (Fin.succEmb j))
        invFun := fun S ↦ if 0 ∈ S then Sum.inl (Finset.univ.filter fun i : Fin j ↦ i.succ ∈ S)
          else Sum.inr (Finset.univ.filter fun i : Fin j ↦ i.succ ∈ S)
        left_inv := by rintro (S | S) <;> dsimp <;> split_ifs with h <;>
          simp_all [Fin.coe_succEmb, Fin.succ_ne_zero]
        right_inv := fun S ↦ by dsimp; split_ifs with h <;> ext i <;>
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
          simp [h, Fin.coe_succEmb, Fin.succ_ne_zero] }
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
    have hcons {p : Fin (j + 1) → Bool} (h0 : p 0 = true) :
        (List.finRange (j + 1)).filter p =
          0 :: ((List.finRange j).filter (fun i ↦ p i.succ)).map Fin.succ := by
      rw [List.finRange_succ, List.filter_cons]; simp [h0, List.filter_map]; rfl
    have hdrop {p : Fin (j + 1) → Bool} (h0 : p 0 = false) :
        (List.finRange (j + 1)).filter p =
          ((List.finRange j).filter (fun i ↦ p i.succ)).map Fin.succ := by
      rw [List.finRange_succ, List.filter_cons]; simp [h0, List.filter_map]; rfl
    have hmem_inl (S : Finset (Fin j)) :
        (List.finRange (j + 1)).filter (· ∈ e (Sum.inl S)) =
          0 :: ((List.finRange j).filter (· ∈ S)).map Fin.succ := by
      rw [hcons (p := fun k ↦ decide (k ∈ e (Sum.inl S)))
        (decide_eq_true (by change 0 ∈ insert 0 _; exact Finset.mem_insert_self 0 _))]
      congr 2; exact List.filter_congr fun i _ ↦ decide_eq_decide.mpr
        (by change i.succ ∈ insert 0 (S.map (Fin.succEmb j)) ↔ i ∈ S
            simp [Fin.coe_succEmb, Fin.succ_ne_zero])
    have hnot_inl (S : Finset (Fin j)) :
        (List.finRange (j + 1)).filter (· ∉ e (Sum.inl S)) =
          ((List.finRange j).filter (· ∉ S)).map Fin.succ := by
      rw [hdrop (p := fun k ↦ decide (k ∉ e (Sum.inl S)))
        (decide_eq_false (by change ¬ (0 ∉ insert 0 _); simp))]
      congr 1; exact List.filter_congr fun i _ ↦ decide_eq_decide.mpr
        (by change i.succ ∉ insert 0 (S.map (Fin.succEmb j)) ↔ i ∉ S
            simp [Fin.coe_succEmb, Fin.succ_ne_zero])
    have hmem_inr (S : Finset (Fin j)) :
        (List.finRange (j + 1)).filter (· ∈ e (Sum.inr S)) =
          ((List.finRange j).filter (· ∈ S)).map Fin.succ := by
      rw [hdrop (p := fun k ↦ decide (k ∈ e (Sum.inr S)))
        (decide_eq_false (by change 0 ∉ S.map (Fin.succEmb j)
                             simp [Fin.coe_succEmb, Fin.succ_ne_zero]))]
      congr 1; exact List.filter_congr fun i _ ↦ decide_eq_decide.mpr
        (by change i.succ ∈ S.map (Fin.succEmb j) ↔ i ∈ S; simp [Fin.coe_succEmb])
    have hnot_inr (S : Finset (Fin j)) :
        (List.finRange (j + 1)).filter (· ∉ e (Sum.inr S)) =
          0 :: ((List.finRange j).filter (· ∉ S)).map Fin.succ := by
      rw [hcons (p := fun k ↦ decide (k ∉ e (Sum.inr S)))
        (decide_eq_true (by change 0 ∉ S.map (Fin.succEmb j)
                            simp [Fin.coe_succEmb, Fin.succ_ne_zero]))]
      congr 2; exact List.filter_congr fun i _ ↦ decide_eq_decide.mpr
        (by change i.succ ∉ S.map (Fin.succEmb j) ↔ i ∉ S; simp [Fin.coe_succEmb])
    congr 1 <;> refine Finset.sum_congr rfl fun S _ ↦ ?_
    · rw [hmem_inl S, hnot_inl S]; simp only [List.map_cons, List.map_map, List.foldr_cons]; rfl
    · rw [hmem_inr S, hnot_inr S]; simp only [List.map_cons, List.map_map, List.foldl_cons]; rfl

private lemma finRange_filter_length {j : ℕ} (q : Fin j → Bool) :
    ((List.finRange j).filter (fun i ↦ q i)).length =
      (Finset.univ.filter (fun i : Fin j ↦ q i = true)).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange j).filter _)]; congr 1; ext i; simp

private lemma sum_word_subset_symmetrize {A : Type*} [AddCommMonoid A] (n j m : ℕ) (hj : j ≤ n)
    (G : List Bool → List Bool → List Bool → A) :
    (∑ w ∈ boolFinset n m, ∑ S : Finset (Fin j),
        G ((List.finRange j).filter (· ∈ S) |>.map (fun i ↦ w (Fin.castLE hj i)))
          ((List.finRange j).filter (· ∉ S) |>.map (fun i ↦ w (Fin.castLE hj i)))
          ((List.ofFn w).drop j)) =
    ∑ w ∈ boolFinset n m, ∑ k ∈ Finset.range (j + 1), j.choose k •
        G ((List.ofFn w).take k) (((List.ofFn w).drop k).take (j - k))
          ((List.ofFn w).drop j) := by
  rw [Finset.sum_comm, show (∑ S : Finset (Fin j), _) = ∑ k ∈ Finset.range (j + 1),
      ∑ S ∈ Finset.univ.powersetCard k, _ by
    rw [← Finset.powerset_univ, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]]
  have hfix : ∀ k ∈ Finset.range (j + 1), ∀ S ∈ (Finset.univ : Finset (Fin j)).powersetCard k,
      (∑ w ∈ boolFinset n m,
        G ((List.finRange j).filter (· ∈ S) |>.map (fun i ↦ w (Fin.castLE hj i)))
          ((List.finRange j).filter (· ∉ S) |>.map (fun i ↦ w (Fin.castLE hj i)))
          ((List.ofFn w).drop j)) = ∑ w ∈ boolFinset n m,
        G ((List.ofFn w).take k) (((List.ofFn w).drop k).take (j - k))
          ((List.ofFn w).drop j) := by
    intro k hk S hS; have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
    let lS := ((List.finRange j).filter (· ∈ S)).map (Fin.castLE hj)
    let lSc := ((List.finRange j).filter (· ∉ S)).map (Fin.castLE hj)
    let lTail := (List.finRange n).drop j; let LS := lS ++ lSc ++ lTail
    have hlS : lS.length = k := by
      simp only [lS, List.length_map, finRange_filter_length, decide_eq_true_eq]
      convert hSc; ext; simp
    have hlSc : lSc.length = j - k := by
      simp only [lSc, List.length_map, finRange_filter_length, decide_eq_true_eq]
      rw [show (Finset.univ.filter fun i : Fin j ↦ i ∉ S) = Sᶜ by ext; simp,
        Finset.card_compl, Fintype.card_fin, hSc]
    have hk_le : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hLS : LS.length = n := by
      simp only [LS, List.length_append, hlS, hlSc, lTail, List.length_drop, List.length_finRange]
      omega
    have hLS_nodup : LS.Nodup := by
      refine ((((List.nodup_finRange j).filter _).map (Fin.castLE_injective hj)).append
        (((List.nodup_finRange j).filter _).map (Fin.castLE_injective hj)) fun a ha hb ↦
          ?_).append ((List.drop_sublist j (List.finRange n)).nodup (List.nodup_finRange n))
        fun a hab ht ↦ ?_
      · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at ha hb
        rcases ha with ⟨_, hi₁, rfl⟩; rcases hb with ⟨_, hi₂, heq⟩
        exact hi₂ ((Fin.castLE_injective hj heq) ▸ hi₁)
      · simp only [List.mem_append, List.mem_map] at hab
        simp only [lTail, List.mem_iff_getElem, List.length_drop, List.length_finRange,
          List.getElem_drop, List.getElem_finRange] at ht
        rcases ht with ⟨t, _, rfl⟩; rcases hab with ⟨i, _, heq⟩ | ⟨i, _, heq⟩ <;>
          exact absurd i.isLt (by
            have hv : (i : ℕ) = j + t := by simpa using congrArg Fin.val heq
            omega)
    let τ : Equiv.Perm (Fin n) := Equiv.ofBijective (fun i ↦ LS[(i : ℕ)]'(by omega))
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h ↦ Fin.ext (hLS_nodup.getElem_inj_iff.mp h), rfl⟩)
    let eW : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := (· ∘ τ), invFun := (· ∘ τ.symm)
        left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp }
    have hcard (w : Fin n → Bool) : (Finset.univ.filter fun t : Fin n ↦ eW w t = true).card =
        (Finset.univ.filter fun t : Fin n ↦ w t = true).card := by
      rw [show (Finset.univ.filter fun t : Fin n ↦ eW w t = true) =
          (Finset.univ.filter fun t : Fin n ↦ w t = true).map τ.symm.toEmbedding by
            ext t; simp [eW],
        Finset.card_map]
    refine Finset.sum_bij (fun w _ ↦ eW w) (fun w hw ↦ by simpa [hcard] using hw)
      (fun _ _ _ _ h ↦ eW.injective h) (fun w hw ↦ ⟨eW.symm w, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rw [← hcard (eW.symm w), eW.apply_symm_apply]; exact hw, eW.apply_symm_apply w⟩)
      fun w _ ↦ ?_
    have hmap : List.ofFn (eW w) = LS.map w := by
      rw [← show List.ofFn τ = LS from List.ext_getElem (by simp [hLS]) fun _ _ _ ↦ by simp [τ],
        List.map_ofFn]; rfl
    rw [show (List.ofFn (eW w)).take k = lS.map w by
        rw [hmap]; dsimp only [LS]
        rw [List.map_append, List.map_append, List.append_assoc,
          List.take_left' (by simp [hlS])],
      show ((List.ofFn (eW w)).drop k).take (j - k) = lSc.map w by
        rw [hmap]; dsimp only [LS]
        rw [List.map_append, List.map_append, List.append_assoc,
          List.drop_left' (by simp [hlS]), List.take_left' (by simp [hlSc])],
      show (List.ofFn (eW w)).drop j = (List.ofFn w).drop j by
        rw [hmap, List.map_append, List.map_append, List.drop_left' (by
          simp only [List.length_map, List.length_append, hlS, hlSc]
          exact Nat.add_sub_cancel' hk_le)]
        dsimp only [lTail]; rw [List.map_drop, show (List.finRange n).map w = List.ofFn w from
          List.ext_getElem (by simp) fun _ _ _ ↦ by simp]]
    simp [lS, lSc, List.map_map, Function.comp_def]
  rw [Finset.sum_congr rfl fun k hk ↦ by
    rw [Finset.sum_congr rfl (hfix k hk), Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]]
  simp_rw [Finset.smul_sum]; exact Finset.sum_comm

omit [CharP R p] [RestrictedLieAlgebra R p L] in
private lemma doubleStarDiff_step_symm (hp : 2 < p) (α : L [⋀^Fin 3]→ₗ[R] M) (x y₁ y₂ : L)
    (i : ℕ) : (∑ w ∈ boolFinset (p - 2) (i - 1), psiList α y₁ y₂ (boolWord y₁ y₂ w) x) =
    -∑ w ∈ boolFinset (p - 2) (i - 1), let l := boolWord y₁ y₂ w
      ∑ j ∈ Finset.range (p - 1), (-1 : ℤ) ^ j • ∑ k ∈ Finset.range (j + 1), j.choose k •
        (l.take k).foldr (fun a acc ↦ ⁅a, acc⁆)
          (let x' := ((l.drop k).take (j - k)).foldl (fun acc a ↦ ⁅acc, a⁆) x
           match l.drop j with
           | [] => α ![x', y₁, y₂]
           | a :: rest => α ![x', rest.foldr (fun b acc ↦ ⁅acc, b⁆) ⁅y₁, y₂⁆, a]) := by
  have hodd : Odd (p - 2) := by
    obtain ⟨k, _⟩ := (Fact.out : p.Prime).odd_of_ne_two hp.ne'; exact ⟨k - 1, by omega⟩
  let G : List Bool → List Bool → List Bool → M := fun bs₁ bs₂ bs₃ ↦
    (bs₁.map (fun b ↦ if b then y₁ else y₂)).foldr (fun a acc ↦ ⁅a, acc⁆)
      (let x' := (bs₂.map (fun b ↦ if b then y₁ else y₂)).foldl (fun acc a ↦ ⁅acc, a⁆) x
       match bs₃.map (fun b ↦ if b then y₁ else y₂) with
       | [] => α ![x', y₁, y₂]
       | a :: rest => α ![x', rest.foldr (fun b acc ↦ ⁅acc, b⁆) ⁅y₁, y₂⁆, a])
  have hpsi (w : Fin (p - 2) → Bool) : psiList α y₁ y₂ (boolWord y₁ y₂ w) x =
      -∑ j ∈ Finset.range (p - 1),
        (-1 : ℤ) ^ j • (psiFuchsTerm α y₁ y₂ (boolWord y₁ y₂ w) j) x := by
    rw [psiList_eq_sum]; simp only [boolWord, List.length_ofFn, show p - 2 + 1 = p - 1 by omega,
      hodd.neg_one_pow, neg_one_zsmul, LinearMap.neg_apply, LinearMap.sum_apply,
      LinearMap.smul_apply]
  simp_rw [hpsi, Finset.sum_neg_distrib]; congr 1
  rw [Finset.sum_comm, ← Finset.sum_attach (Finset.range (p - 1))]
  have hsub : ∀ j : {x // x ∈ Finset.range (p - 1)}, (∑ w ∈ boolFinset (p - 2) (i - 1),
        (-1 : ℤ) ^ (j.1) • (psiFuchsTerm α y₁ y₂ (boolWord y₁ y₂ w) j.1) x) =
      (-1 : ℤ) ^ j.1 • ∑ w ∈ boolFinset (p - 2) (i - 1), ∑ k ∈ Finset.range (j.1 + 1),
        j.1.choose k • G ((List.ofFn w).take k) (((List.ofFn w).drop k).take (j.1 - k))
          ((List.ofFn w).drop j.1) := by
    intro ⟨j, hj⟩; have hj_le : j ≤ p - 2 := by rw [Finset.mem_range] at hj; omega
    rw [← Finset.smul_sum]; congr 1; rw [← sum_word_subset_symmetrize (p - 2) j (i - 1) hj_le G]
    refine Finset.sum_congr rfl fun w _ ↦ ?_; set l := boolWord y₁ y₂ w
    have htake : l.take j =
        List.ofFn (fun t : Fin j ↦ if w (Fin.castLE hj_le t) then y₁ else y₂) :=
      List.ext_getElem (by simp [l, hj_le]) fun t ht _ ↦ by
        simp only [l, boolWord, List.length_take, List.length_ofFn, Nat.min_eq_left hj_le] at ht
        simp [l, List.getElem_take, List.getElem_ofFn]
    have hdrop : l.drop j = ((List.ofFn w).drop j).map (fun b ↦ if b then y₁ else y₂) := by
      dsimp only [l]; rw [boolWord_eq_map, List.map_drop]
    dsimp only [psiFuchsTerm]; rw [htake, foldr_deltaLin_apply]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [G, hdrop, List.map_map]; cases (List.ofFn w).drop j <;> rfl
  simp_rw [hsub]; symm; rw [Finset.sum_comm, ← Finset.sum_attach (Finset.range (p - 1))]
  refine Finset.sum_congr rfl fun ⟨j, _⟩ _ ↦ ?_; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; dsimp only [G]; simp only [boolWord_eq_map, List.map_take, List.map_drop]

/-- **Fundamental `(**)` compatibility theorem**: for odd prime `p > 2`, if `HasStarProp φ ω`
then `HasDoubleStarProp (ceDiff 2 φ) (indTwo φ ω)`. -/
theorem hasDoubleStarProp_ceDiff_indTwo
    (hp : 2 < p) {φ : L [⋀^Fin 2]→ₗ[R] M} {ω : L → M} (hstar : HasStarProp R p L M φ ω) :
    HasDoubleStarProp R p L M (ceDiff R L M 2 φ) (indTwo R p L M φ ω) := by
  refine ⟨fun c x y ↦ ?_, fun x y₁ y₂ ↦ ?_⟩
  · rw [indTwo_apply, indTwo_apply, RestrictedLieAlgebra.pMap_smul, altTwo_smul_right,
      hstar.1 c y, lie_smul]
    have hsum : (∑ i ∈ Finset.range p, (-1 : ℤ) ^ i • (LieModule.toEnd R L M (c • y) ^ i)
          (φ ![((fun z ↦ ⁅z, c • y⁆)^[p - 1 - i]) x, c • y])) =
        c ^ p • ∑ i ∈ Finset.range p, (-1 : ℤ) ^ i • (LieModule.toEnd R L M y ^ i)
          (φ ![((fun z ↦ ⁅z, y⁆)^[p - 1 - i]) x, y]) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
      rw [map_smul, smul_pow, LinearMap.smul_apply, iterate_lie_right_smul_right,
        φ.map_vecCons_smul, altTwo_smul_right, map_smul, map_smul, ← Int.cast_smul_eq_zsmul R]
      simp only [smul_smul]; rw [← Int.cast_smul_eq_zsmul R, smul_smul]; congr 1
      rw [← pow_succ c (p - 1 - i), ← pow_add, show i + (p - 1 - i + 1) = p by omega, mul_comm]
    rw [hsum, ← smul_sub, ← smul_add]
  · let _ := LieRing.ofAssociativeRing (A := Module.End R (L × M))
    have hjac := LieAlgebra.add_pow_prime_eq_add_jacobsonSum (R := R) (p := p)
      (adExt φ (y₁, 0)) (adExt φ (y₂, 0))
    have hsum_pMap : (RestrictedLieAlgebra.pMap (R := R) (p := p) (y₁ + y₂), ω (y₁ + y₂)) =
        (RestrictedLieAlgebra.pMap (R := R) (p := p) y₁, ω y₁) +
        (RestrictedLieAlgebra.pMap (R := R) (p := p) y₂, ω y₂) +
        (LieAlgebra.jacobsonSum L p y₁ y₂, starDiff R p L M φ y₁ y₂) :=
      Prod.ext (RestrictedLieAlgebra.pMap_add y₁ y₂) (hstar.2 y₁ y₂)
    have hext : ∀ l : List Bool,
        l.foldr (fun b acc ↦ extBracket φ (if b then y₁ else y₂, 0) acc)
          (extBracket φ (y₂, 0) (y₁, 0)) = starFold φ y₁ y₂ l := fun l ↦ by
      induction l with
      | nil => simp [extBracket, starFold]
      | cons _ _ ih => rw [List.foldr_cons, ih]; simp [extBracket, starFold]
    have hpair_jac : (LieAlgebra.jacobsonSum L p y₁ y₂, starDiff R p L M φ y₁ y₂) =
        ∑ i ∈ Finset.Ico 1 p, ((i : ZMod p)⁻¹.val) • ∑ w ∈ boolFinset (p - 2) (i - 1),
          (boolWord y₁ y₂ w).foldr (fun z acc ↦ extBracket φ (z, 0) acc)
            (extBracket φ (y₂, 0) (y₁, 0)) := by
      ext
      · simp only [LieAlgebra.jacobsonSum_def, Prod.fst_sum, Prod.smul_fst]
        refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Ico] at hi
        simp only [LieAlgebra.jacobsonTerm_def, LieAlgebra.jacobsonScaledTerm_def,
          ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]; congr 1
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [extFoldr2_fst, boolWord_eq_map, List.foldr_map]
      · simp only [starDiff_def, Prod.snd_sum, Prod.smul_snd]
        refine Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Finset.sum_congr rfl fun w _ ↦ ?_)
        rw [← starFold_eq_foldr, boolWord_eq_map, List.foldr_map, hext]
    have had_diff : LieAlgebra.jacobsonSum (Module.End R (L × M)) p
          (adExt φ (y₁, 0)) (adExt φ (y₂, 0)) -
        adExt φ (LieAlgebra.jacobsonSum L p y₁ y₂, starDiff R p L M φ y₁ y₂) =
        ∑ i ∈ Finset.Ico 1 p, ((i : ZMod p)⁻¹.val) • ∑ w ∈ boolFinset (p - 2) (i - 1),
          liftLin (psiList (ceDiff R L M 2 φ) y₁ y₂ (boolWord y₁ y₂ w)) := by
      rw [hpair_jac, LieAlgebra.jacobsonSum_def, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Ico] at hi
      simp only [LieAlgebra.jacobsonTerm_def, LieAlgebra.jacobsonScaledTerm_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd hi h), map_nsmul, ← nsmul_sub, map_sum,
        ← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hfun : (fun b : Bool ↦ fun (acc : Module.End R (L × M)) ↦
          ⁅if b then adExt φ (y₁, 0) else adExt φ (y₂, 0), acc⁆) =
          fun b acc ↦ ⁅adExt φ (if b then y₁ else y₂, 0), acc⁆ := by funext b acc; cases b <;> rfl
      rw [← adFoldr2_sub_adExt φ y₁ y₂ (boolWord y₁ y₂ w), boolWord_eq_map,
        List.foldr_map, List.foldr_map, hfun]
    have hmain : (adExt φ (y₁ + y₂, 0) ^ p -
          adExt φ (RestrictedLieAlgebra.pMap (R := R) (p := p) (y₁ + y₂), ω (y₁ + y₂))) =
        (adExt φ (y₁, 0) ^ p - adExt φ (RestrictedLieAlgebra.pMap (R := R) (p := p) y₁, ω y₁)) +
        (adExt φ (y₂, 0) ^ p - adExt φ (RestrictedLieAlgebra.pMap (R := R) (p := p) y₂, ω y₂)) +
        (LieAlgebra.jacobsonSum (Module.End R (L × M)) p (adExt φ (y₁, 0)) (adExt φ (y₂, 0)) -
          adExt φ (LieAlgebra.jacobsonSum L p y₁ y₂, starDiff R p L M φ y₁ y₂)) := by
      rw [show (y₁ + y₂, (0 : M)) = (y₁, 0) + (y₂, 0) by simp, map_add, hjac, hsum_pMap,
        map_add, map_add]; abel
    have heval := congrArg (fun T : Module.End R (L × M) ↦ (T (x, 0)).2) hmain
    simp only [LinearMap.add_apply, Prod.snd_add, adExt_pMap_diff] at heval
    have hrhs : ((LieAlgebra.jacobsonSum (Module.End R (L × M)) p
            (adExt φ (y₁, 0)) (adExt φ (y₂, 0)) -
          adExt φ (LieAlgebra.jacobsonSum L p y₁ y₂, starDiff R p L M φ y₁ y₂)) (x, 0)).2 =
        -doubleStarDiff R p L M (ceDiff R L M 2 φ) x y₁ y₂ := by
      rw [had_diff, doubleStarDiff_def]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Prod.snd_sum, Prod.smul_snd]
      simp_rw [show ∀ ψ : L →ₗ[R] M, (liftLin ψ (x, 0)).2 = ψ x from fun _ ↦ rfl]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [doubleStarDiff_step_symm hp (ceDiff R L M 2 φ) x y₁ y₂ i, smul_neg]; rfl
    rw [hrhs] at heval; rw [heval]; abel

omit [CharP R p] [Fact p.Prime] [RestrictedLieAlgebra R p L] in
private lemma lie_toEnd_pow (x y : L) (m : M) : ∀ k : ℕ, ⁅x, (LieModule.toEnd R L M y ^ k) m⁆ =
    ∑ i ∈ Finset.range (k + 1),
      k.choose i • (LieModule.toEnd R L M y ^ i) ⁅((fun z ↦ ⁅z, y⁆)^[k - i]) x, m⁆
  | 0 => by simp
  | k + 1 => by
    set f := fun z : L ↦ ⁅z, y⁆; set T := LieModule.toEnd R L M y
    rw [pow_succ', mul_apply_eq_comp, LieModule.toEnd_apply_apply, leibniz_lie,
      lie_toEnd_pow ⁅x, y⁆ y m k, lie_toEnd_pow x y m k]
    have hA : (∑ i ∈ Finset.range (k + 1), k.choose i • (T ^ i) ⁅f^[k - i] ⁅x, y⁆, m⁆) =
        (∑ i ∈ Finset.range k, k.choose (i + 1) • (T ^ (i + 1)) ⁅f^[k + 1 - (i + 1)] x, m⁆) +
          ⁅f^[k + 1] x, m⁆ := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right, one_nsmul, pow_zero, one_apply_eq_self,
        Nat.sub_zero, ← Function.iterate_succ_apply f k x]
      refine congrArg (· + _) (Finset.sum_congr rfl fun i hi ↦ ?_); rw [Finset.mem_range] at hi
      rw [← Function.iterate_succ_apply f (k - (i + 1)) x,
        show (k - (i + 1)).succ = (k + 1) - (i + 1) by omega]
    have hB : ⁅y, ∑ i ∈ Finset.range (k + 1), k.choose i • (T ^ i) ⁅f^[k - i] x, m⁆⁆ =
        (∑ i ∈ Finset.range k, k.choose i • (T ^ (i + 1)) ⁅f^[k + 1 - (i + 1)] x, m⁆) +
        (T ^ (k + 1)) ⁅x, m⁆ := by
      rw [lie_sum, Finset.sum_range_succ, Nat.choose_self, one_nsmul, Nat.sub_self,
        Function.iterate_zero_apply, ← LieModule.toEnd_apply_apply (R := R) L M y,
        ← mul_apply_eq_comp, ← pow_succ']
      refine congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [lie_nsmul, ← LieModule.toEnd_apply_apply (R := R) L M y, ← mul_apply_eq_comp,
        ← pow_succ', show k - i = k + 1 - (i + 1) by omega]
    rw [hA, hB, Finset.sum_range_succ, Nat.choose_self, one_nsmul, Nat.sub_self,
      Function.iterate_zero_apply, Finset.sum_range_succ', Nat.choose_zero_right, one_nsmul,
      pow_zero, one_apply_eq_self, Nat.sub_zero]
    have hcomb : (∑ i ∈ Finset.range k, (k + 1).choose (i + 1) •
          (T ^ (i + 1)) ⁅f^[k + 1 - (i + 1)] x, m⁆) =
        (∑ i ∈ Finset.range k, k.choose (i + 1) • (T ^ (i + 1)) ⁅f^[k + 1 - (i + 1)] x, m⁆) +
          ∑ i ∈ Finset.range k, k.choose i • (T ^ (i + 1)) ⁅f^[k + 1 - (i + 1)] x, m⁆ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← add_nsmul, Nat.choose_succ_succ, add_comm]
    rw [hcomb]; abel

/-- **Fundamental coboundary compatibility**: `indTwo (ceDiff 1 f) (indOne f) = 0`. -/
theorem indTwo_ceDiff_indOne [IsRestrictedLieModule R p L M]
    (f : L [⋀^Fin 1]→ₗ[R] M) (x y : L) :
    indTwo R p L M (ceDiff R L M 1 f) (indOne R p L M f) x y = 0 := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hExp : ExpChar R p := ExpChar.prime Fact.out
  set adR := fun z : L ↦ ⁅z, y⁆; set T := LieModule.toEnd R L M y
  rw [indTwo_apply, ceDiff_one_apply, IsRestrictedLieModule.pMap_lie,
    RestrictedLieAlgebra.lie_pMap, indOne_def, lie_sub]
  have hcomm (i : ℕ) (m : M) : (T ^ i) ⁅y, m⁆ = ⁅y, (T ^ i) m⁆ := by
    change (T ^ i) (T m) = T ((T ^ i) m)
    rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]
  have hsplit : (∑ i ∈ Finset.range p, (-1 : ℤ) ^ i • (T ^ i)
        (ceDiff R L M 1 f ![adR^[p - 1 - i] x, y])) =
      (∑ i ∈ Finset.range p, ((-1 : ℤ) ^ i • (T ^ i) ⁅y, f ![adR^[p - 1 - i] x]⁆ +
        (-1 : ℤ) ^ i • (T ^ i) (f ![adR^[p - i] x]))) -
      ∑ i ∈ Finset.range p, (-1 : ℤ) ^ i • (T ^ i) ⁅adR^[p - 1 - i] x, f ![y]⁆ := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hiter : ⁅adR^[p - 1 - i] x, y⁆ = adR^[p - i] x := by
      change adR (adR^[p - 1 - i] x) = _
      rw [← Function.iterate_succ_apply' adR (p - 1 - i) x, show (p - 1 - i).succ = p - i by omega]
    rw [ceDiff_one_apply, hiter]; simp only [map_add, map_neg, smul_add, smul_neg, hcomm]; abel
  let a : ℕ → M := fun i ↦ (-1 : ℤ) ^ i • (T ^ i) (f ![adR^[p - i] x])
  have htel : (∑ i ∈ Finset.range p, ((-1 : ℤ) ^ i • (T ^ i) ⁅y, f ![adR^[p - 1 - i] x]⁆ +
        (-1 : ℤ) ^ i • (T ^ i) (f ![adR^[p - i] x]))) = f ![adR^[p] x] + (T ^ p) (f ![x]) := by
    have heq : (∑ i ∈ Finset.range p, ((-1 : ℤ) ^ i • (T ^ i) ⁅y, f ![adR^[p - 1 - i] x]⁆ +
          (-1 : ℤ) ^ i • (T ^ i) (f ![adR^[p - i] x]))) =
        ∑ i ∈ Finset.range p, (a i - a (i + 1)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
      have ht : (-1 : ℤ) ^ i • (T ^ i) ⁅y, f ![adR^[p - 1 - i] x]⁆ = -a (i + 1) := by
        dsimp only [a]; rw [hcomm, pow_succ', neg_one_mul, neg_zsmul, neg_neg, pow_succ',
          mul_apply_eq_comp, LieModule.toEnd_apply_apply, show p - (i + 1) = p - 1 - i by omega]
      rw [ht, add_comm, sub_eq_add_neg]
    rw [heq, Finset.sum_range_sub' a p]
    simp only [a, pow_zero, one_zsmul, one_apply_eq_self, Nat.sub_zero, Nat.sub_self,
      Function.iterate_zero_apply, zsmul_neg_one_pow_prime (R := R) (p := p), sub_neg_eq_add]
  have hbinom : ⁅x, (T ^ (p - 1)) (f ![y])⁆ =
      ∑ i ∈ Finset.range p, (-1 : ℤ) ^ i • (T ^ i) ⁅adR^[p - 1 - i] x, f ![y]⁆ := by
    have hlt := lie_toEnd_pow (R := R) x y (f ![y]) (p - 1)
    rw [Nat.sub_add_cancel hp] at hlt; rw [hlt]
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
    have hch := ExpChar.natCast_choose_expChar_pow_sub_one (R := R) p 1 (by simpa using hi)
    simp only [pow_one] at hch
    rw [← Nat.cast_smul_eq_nsmul R, hch, ← Int.cast_one, ← Int.cast_neg, ← Int.cast_pow,
      Int.cast_smul_eq_zsmul]
  rw [hsplit, htel, hbinom]; abel

end InducedMaps

end RestrictedLieAlgebra.Cohomology
