module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Data.Int.Bitwise
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ToAdditive

/-!
# Vector Prefix Scans, Blelloch Tree Scan, Fenwick Trees, and Circulant Algebra

Certified algebraic algorithms on fixed-length `Vector α n` arrays under standard Lean axioms.

## Main declarations

1. **Index equivalence & scoped algebra**: `PaperLib.Vector.equivFin`, `PaperLib.Vector.ext_fin`,
   `PaperLib.Vector.vectorZero`, `PaperLib.Vector.vectorSingle`, and scoped group/module instances
   (`PaperLib.Vector.instAddVector`–`PaperLib.Vector.instModuleVector`).
2. **Prefix scans**: `PaperLib.Vector.prefixScan` (`PaperLib.Vector.prefixSum`),
   `PaperLib.Vector.exclusiveScan` (`PaperLib.Vector.exclusiveSum`), concatenation on `u ++ v`,
   and `PaperLib.Vector.prefixScan_assoc_parallel`.
3. **Blelloch parallel tree scan**: `PaperLib.Vector.blellochPad`,
   `PaperLib.Vector.blellochUpsweep`, `PaperLib.Vector.blellochClearRoot`,
   `PaperLib.Vector.blellochDownsweep`, `PaperLib.Vector.blellochScan`
   (`PaperLib.Vector.blellochSum`), `PaperLib.Vector.blellochScanDepth`, and
   `PaperLib.Vector.blellochScan_eq_exclusiveScan`.
4. **Fenwick trees**: `PaperLib.Nat.fenwickLowestBit`, `PaperLib.Nat.fenwickNext`,
   `PaperLib.Nat.fenwickPrev`, `PaperLib.Nat.fenwickQuerySteps_le_log2`,
   `PaperLib.Nat.fenwickStepCount_le_log2`, `PaperLib.Vector.fenwickBuild`,
   `PaperLib.Vector.fenwickPrefixQuery`, `PaperLib.Vector.fenwickPointAdd`,
   `PaperLib.Vector.fenwickInverse`, `PaperLib.Vector.fenwickEquiv`, and
   `PaperLib.Vector.fenwickTree_pointUpdate_prefixSum_eq`.
5. **Differences, circulant algebra, & witnesses**: `PaperLib.Vector.difference`,
   `PaperLib.Vector.differencePrefixEquiv`, `PaperLib.Vector.differencePrefixLinearEquiv`,
   `PaperLib.Vector.cyclicShift`, `PaperLib.Vector.circulantConv`, `PaperLib.Vector.circulantOne`,
   `PaperLib.Matrix.circulant_circulantConv`, `PaperLib.Vector.circulantConv_one_left`,
   `PaperLib.Vector.circulantConv_one_right`, and `Fin 4`/`Fin 8` witnesses.
-/

public section

namespace PaperLib

namespace Nat

open _root_.Nat

private theorem two_dvd_iff_one_le_padicValNat {x : ℕ} (hx : 0 < x) (k : ℕ) :
    2 ^ k ∣ x ↔ k ≤ padicValNat 2 x := by
  rw [padicValNat_def]; exact pow_dvd_iff_le_multiplicity (by decide) hx.ne'
private theorem padicValNat_eq_iff {x : ℕ} (hx : 0 < x) (ℓ : ℕ) :
    padicValNat 2 x = ℓ ↔ 2 ^ ℓ ∣ x ∧ ¬ 2 ^ (ℓ + 1) ∣ x := by
  rw [two_dvd_iff_one_le_padicValNat hx ℓ, two_dvd_iff_one_le_padicValNat hx (ℓ + 1)]; omega
private theorem padicValNat_sub_pow_two {m ℓ : ℕ} (h : 2 ^ (ℓ + 1) ∣ m + 1) :
    padicValNat 2 (m + 1 - 2 ^ ℓ) = ℓ := by
  have hle := le_of_dvd (succ_pos m) h
  have _hlt : 2 ^ ℓ < 2 ^ (ℓ + 1) := _root_.Nat.pow_lt_pow_right one_lt_two (lt_succ_self ℓ)
  rw [padicValNat_eq_iff (by omega) ℓ]
  refine ⟨dvd_sub (dvd_trans (pow_dvd_pow 2 (le_succ ℓ)) h) dvd_rfl, fun hbad ↦ ?_⟩
  have hdv := (by omega : m + 1 - (m + 1 - 2 ^ ℓ) = 2 ^ ℓ) ▸ dvd_sub h hbad
  exact absurd (le_of_dvd (_root_.Nat.two_pow_pos ℓ) hdv) (by omega)
private theorem padicValNat_add_pow_two_ge {m ℓ : ℕ} (h1 : 2 ^ ℓ ∣ m + 1)
    (h2 : ¬ 2 ^ (ℓ + 1) ∣ m + 1) : ℓ + 1 ≤ padicValNat 2 (m + 1 + 2 ^ ℓ) := by
  rw [← two_dvd_iff_one_le_padicValNat (by omega) (ℓ + 1)]; rcases h1 with ⟨q, hq⟩
  have hmod : q % 2 = 1 := by
    by_contra hne; apply h2; refine ⟨q / 2, ?_⟩
    rw [hq, show 2 ^ (ℓ + 1) = 2 ^ ℓ * 2 from _root_.pow_succ 2 ℓ, _root_.mul_assoc,
      show 2 * (q / 2) = q from by omega]
  refine ⟨(q + 1) / 2, ?_⟩
  calc m + 1 + 2 ^ ℓ = 2 ^ ℓ * (q + 1) := by rw [hq]; ring
    _ = 2 ^ ℓ * (2 * ((q + 1) / 2)) := by rw [show 2 * ((q + 1) / 2) = q + 1 from by omega]
    _ = 2 ^ (ℓ + 1) * ((q + 1) / 2) := by rw [_root_.pow_succ]; ring
private theorem add_pow_two_lt_of_not_dvd {m ℓ d : ℕ} (hm : m < 2 ^ d) (hℓ : ℓ < d)
    (h1 : 2 ^ ℓ ∣ m + 1) (h2 : ¬ 2 ^ (ℓ + 1) ∣ m + 1) : m + 2 ^ ℓ < 2 ^ d := by
  rcases h1 with ⟨q, hq⟩; rcases pow_dvd_pow 2 hℓ with ⟨M, hM⟩
  have hpow2 : 2 ^ ℓ * (2 * M) = 2 ^ d := by rw [hM, _root_.pow_succ]; ring
  have hqM := _root_.Nat.le_of_mul_le_mul_left (by omega : 2 ^ ℓ * q ≤ 2 ^ ℓ * (2 * M))
    (_root_.Nat.two_pow_pos ℓ)
  have hne : q ≠ 2 * M := fun heq ↦ h2 ⟨M, by rw [hq, heq, _root_.pow_succ]; ring⟩
  have hmul := _root_.Nat.mul_le_mul_left (2 ^ ℓ) (by omega : q + 1 ≤ 2 * M)
  have hpow1 : 2 ^ ℓ * (q + 1) = 2 ^ ℓ * q + 2 ^ ℓ := by ring
  omega

end Nat

namespace Vector

open _root_.Vector

section VectorFinEquiv
/-- Canonical equivalence between fixed-length `Vector α n` and functions `Fin n → α`. -/
@[expose] def equivFin {α : Type*} {n : ℕ} : Vector α n ≃ (Fin n → α) where
  toFun v i := v[i]; invFun f := ofFn f
  left_inv v := by ext i hi; simp
  right_inv f := by funext i; simp
theorem equivFin_def {α : Type*} {n : ℕ} : (equivFin : Vector α n ≃ (Fin n → α)) =
    { toFun := fun v i ↦ v[i], invFun := ofFn,
      left_inv := fun v ↦ by ext i hi; simp, right_inv := fun f ↦ by funext i; simp } := rfl
@[simp, grind =] theorem equivFin_apply {α : Type*} {n : ℕ} (v : Vector α n) (i : Fin n) :
    equivFin v i = v[i.1] := rfl
@[simp, grind =] theorem equivFin_symm_apply {α : Type*} {n : ℕ} (f : Fin n → α) (i : ℕ)
    (hi : i < n) : (equivFin.symm f)[i] = f ⟨i, hi⟩ := by simp [equivFin]
@[simp, grind =] theorem equivFin_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) :
    equivFin (ofFn f) = f := by funext i; simp
/-- Coordinatewise extensionality for `Vector α n` indexed by `Fin n`. -/
theorem ext_fin {α : Type*} {n : ℕ} {u v : Vector α n} (h : ∀ i : Fin n, u[i.1] = v[i.1]) :
    u = v := by ext i hi; exact h ⟨i, hi⟩
/-- Constant zero vector of length `n`. -/
@[expose] def vectorZero {α : Type*} [Zero α] (n : ℕ) : Vector α n := replicate n 0
theorem vectorZero_def {α : Type*} [Zero α] (n : ℕ) : vectorZero n = replicate n (0 : α) := rfl
@[simp, grind =] theorem vectorZero_apply {α : Type*} [Zero α] (n i : ℕ) (hi : i < n) :
    (vectorZero n : Vector α n)[i] = 0 := getElem_replicate ..
/-- Standard basis / single-entry vector supported at index `i`. -/
@[expose] def vectorSingle {α : Type*} [Zero α] (n : ℕ) (i : Fin n) (a : α) : Vector α n :=
  ofFn fun j : Fin n ↦ if j = i then a else 0
theorem vectorSingle_def {α : Type*} [Zero α] (n : ℕ) (i : Fin n) (a : α) :
    vectorSingle n i a = ofFn fun j : Fin n ↦ if j = i then a else 0 := rfl
@[simp, grind =] theorem vectorSingle_apply {α : Type*} [Zero α] (n : ℕ) (i : Fin n) (a : α)
    (j : ℕ) (hj : j < n) :
    (vectorSingle n i a)[j] = if (⟨j, hj⟩ : Fin n) = i then a else 0 := by simp [vectorSingle]
/-- Pointwise addition on fixed-length `Vector α n`. -/
scoped instance instAddVector {α : Type*} [Add α] {n : ℕ} :
    Add (Vector α n) := ⟨fun u v ↦ ofFn fun i ↦ u[i] + v[i]⟩
/-- Zero fixed-length `Vector α n`. -/
scoped instance instZeroVector {α : Type*} [Zero α] {n : ℕ} :
    Zero (Vector α n) := ⟨replicate n 0⟩
/-- Pointwise negation on fixed-length `Vector α n`. -/
scoped instance instNegVector {α : Type*} [Neg α] {n : ℕ} :
    Neg (Vector α n) := ⟨fun v ↦ ofFn fun i ↦ -v[i]⟩
/-- Pointwise subtraction on fixed-length `Vector α n`. -/
scoped instance instSubVector {α : Type*} [Sub α] {n : ℕ} :
    Sub (Vector α n) := ⟨fun u v ↦ ofFn fun i ↦ u[i] - v[i]⟩
/-- Pointwise scalar multiplication on fixed-length `Vector α n`. -/
scoped instance instSMulVector {R α : Type*} [SMul R α] {n : ℕ} :
    SMul R (Vector α n) := ⟨fun r v ↦ ofFn fun i ↦ r • v[i]⟩
@[scoped simp, scoped grind =] theorem vector_add_apply {α : Type*} [Add α] {n : ℕ}
    (u v : Vector α n) (i : ℕ) (hi : i < n) : (u + v)[i] = u[i] + v[i] := getElem_ofFn ..
@[scoped simp, scoped grind =] theorem vector_zero_apply {α : Type*} [Zero α] {n : ℕ}
    (i : ℕ) (hi : i < n) : (0 : Vector α n)[i] = 0 := getElem_replicate ..
@[scoped simp, scoped grind =] theorem vector_neg_apply {α : Type*} [Neg α] {n : ℕ}
    (v : Vector α n) (i : ℕ) (hi : i < n) : (-v)[i] = -v[i] := getElem_ofFn ..
@[scoped simp, scoped grind =] theorem vector_sub_apply {α : Type*} [Sub α] {n : ℕ}
    (u v : Vector α n) (i : ℕ) (hi : i < n) : (u - v)[i] = u[i] - v[i] := getElem_ofFn ..
@[scoped simp, scoped grind =] theorem vector_smul_apply {R α : Type*} [SMul R α] {n : ℕ}
    (r : R) (v : Vector α n) (i : ℕ) (hi : i < n) : (r • v)[i] = r • v[i] := getElem_ofFn ..
/-- Pointwise `AddCommGroup` structure on `Vector α n`. -/
scoped instance instAddCommGroupVector {α : Type*} [AddCommGroup α] {n : ℕ} :
    AddCommGroup (Vector α n) :=
  Function.Injective.addCommGroup equivFin equivFin.injective
    (by ext i; simp) (by intros; ext i; simp) (by intros; ext i; simp)
    (by intros; ext i; simp) (by intros; ext i; simp) (by intros; ext i; simp)
/-- Pointwise `Module` structure on `Vector M n`. -/
scoped instance instModuleVector {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {n : ℕ} : Module R (Vector M n) :=
  Function.Injective.module R
    { toFun := equivFin, map_zero' := by ext i; simp, map_add' := by intros; ext i; simp }
    equivFin.injective (by intros; ext i; simp)
end VectorFinEquiv

section PrefixScans
/-- Inclusive prefix scan on `Vector α n`: `(prefixScan v)[i] = v[0] * ... * v[i]`. -/
@[expose, to_additive prefixSum /-- Inclusive prefix sum on `Vector α n`. -/]
def prefixScan {α : Type*} [Monoid α] {n : ℕ} (v : Vector α n) : Vector α n :=
  ofFn fun i : Fin n ↦ Fin.partialProd (fun j : Fin n ↦ v[j.1]) i.succ
@[to_additive prefixSum_def]
theorem prefixScan_def {α : Type*} [Monoid α] {n : ℕ} (v : Vector α n) :
    prefixScan v = ofFn fun i : Fin n ↦ Fin.partialProd (fun j : Fin n ↦ v[j.1]) i.succ := rfl
@[to_additive prefixSum_apply, simp, grind =]
theorem prefixScan_apply {α : Type*} [Monoid α] {n : ℕ} (v : Vector α n) (i : ℕ) (hi : i < n) :
    (prefixScan v)[i] =
      Fin.partialProd (fun j : Fin n ↦ v[j.1]) ⟨i + 1, Nat.succ_lt_succ hi⟩ := getElem_ofFn ..
/-- Exclusive prefix scan on `Vector α n`: `(exclusiveScan v)[i] = v[0] * ... * v[i-1]`. -/
@[expose, to_additive exclusiveSum /-- Exclusive prefix sum on `Vector α n`. -/]
def exclusiveScan {α : Type*} [Monoid α] {n : ℕ} (v : Vector α n) : Vector α n :=
  ofFn fun i : Fin n ↦ Fin.partialProd (fun j : Fin n ↦ v[j.1]) i.castSucc
@[to_additive exclusiveSum_def]
theorem exclusiveScan_def {α : Type*} [Monoid α] {n : ℕ} (v : Vector α n) : exclusiveScan v =
    ofFn fun i : Fin n ↦ Fin.partialProd (fun j : Fin n ↦ v[j.1]) i.castSucc := rfl
@[to_additive exclusiveSum_apply, simp, grind =]
theorem exclusiveScan_apply {α : Type*} [Monoid α] {n : ℕ} (v : Vector α n) (i : ℕ)
    (hi : i < n) : (exclusiveScan v)[i] =
      Fin.partialProd (fun j : Fin n ↦ v[j.1]) ⟨i, Nat.lt_succ_of_lt hi⟩ := getElem_ofFn ..
/-- Base case: the zero-th entry of `Vector.exclusiveScan` is `1`. -/
@[to_additive exclusiveSum_zero /-- The zero-th entry of `Vector.exclusiveSum` is `0`. -/, grind =]
theorem exclusiveScan_zero {α : Type*} [Monoid α] {n : ℕ} (v : Vector α (n + 1)) :
    (exclusiveScan v)[0] = 1 := by simp [Fin.partialProd_zero]
/-- Successor recurrence for `Vector.exclusiveScan`. -/
@[to_additive exclusiveSum_succ /-- Successor recurrence for `Vector.exclusiveSum`. -/, grind =]
theorem exclusiveScan_succ {α : Type*} [Monoid α] {n : ℕ} (v : Vector α (n + 1)) (j : Fin n) :
    (exclusiveScan v)[j.1 + 1] = (exclusiveScan v)[j.1] * v[j.1] := by
  rw [exclusiveScan_apply v (j.1 + 1) (Nat.succ_lt_succ j.2),
    exclusiveScan_apply v j.1 (Nat.lt_succ_of_lt j.2)]
  exact Fin.partialProd_succ (fun t : Fin (n + 1) ↦ v[t.1]) j.castSucc
/-- Base case: the zero-th entry of `Vector.prefixScan` is `v[0]`. -/
@[to_additive prefixSum_zero /-- The zero-th entry of `Vector.prefixSum` is `v[0]`. -/, grind =]
theorem prefixScan_zero {α : Type*} [Monoid α] {n : ℕ} (v : Vector α (n + 1)) :
    (prefixScan v)[0] = v[0] := by
  rw [prefixScan_apply v 0 (Nat.zero_lt_succ n), show (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ :
    Fin (n + 2)) = (0 : Fin (n + 1)).succ from rfl, Fin.partialProd_succ]
  change Fin.partialProd (fun j : Fin (n + 1) ↦ v[j.1]) 0 * v[0] = v[0]
  rw [Fin.partialProd_zero, _root_.one_mul]
/-- Successor recurrence for `Vector.prefixScan`. -/
@[to_additive prefixSum_succ /-- Successor recurrence for `Vector.prefixSum`. -/, grind =]
theorem prefixScan_succ {α : Type*} [Monoid α] {n : ℕ} (v : Vector α (n + 1)) (j : Fin n) :
    (prefixScan v)[j.1 + 1] = (prefixScan v)[j.1] * v[j.1 + 1] := by
  rw [prefixScan_apply v (j.1 + 1) (Nat.succ_lt_succ j.2),
    prefixScan_apply v j.1 (Nat.lt_succ_of_lt j.2)]
  exact Fin.partialProd_succ (fun t : Fin (n + 1) ↦ v[t.1]) j.succ
/-- Exclusive scan times current element equals inclusive scan. -/
@[to_additive exclusiveSum_add_self /-- Exclusive sum plus current element equals prefix sum. -/,
  grind =]
theorem exclusiveScan_mul_self {α : Type*} [Monoid α] {n : ℕ} (v : Vector α n)
    (i : ℕ) (hi : i < n) : (exclusiveScan v)[i] * v[i] = (prefixScan v)[i] := by
  rw [exclusiveScan_apply v i hi, prefixScan_apply v i hi]
  exact (Fin.partialProd_succ (fun t : Fin n ↦ v[t.1]) ⟨i, hi⟩).symm
/-- Shifting `Vector.exclusiveScan` by one index yields `Vector.prefixScan`. -/
@[to_additive exclusiveSum_succ_eq_prefixSum
  /-- Shifting `Vector.exclusiveSum` by one index yields `Vector.prefixSum`. -/]
theorem exclusiveScan_succ_eq_prefixScan {α : Type*} [Monoid α] {n : ℕ}
    (v : Vector α (n + 1)) (j : Fin n) : (exclusiveScan v)[j.1 + 1] = (prefixScan v)[j.1] := by
  rw [exclusiveScan_apply v (j.1 + 1) (Nat.succ_lt_succ j.2),
    prefixScan_apply v j.1 (Nat.lt_succ_of_lt j.2)]
@[to_additive]
private theorem partialProd_congr_idx {α : Type*} [Monoid α] {m k : ℕ} (f : Fin m → α)
    (g : Fin k → α) (a : ℕ) (ha : a ≤ m) (hb : a ≤ k)
    (hfg : ∀ i : ℕ, (hi : i < a) →
      f ⟨i, Nat.lt_of_lt_of_le hi ha⟩ = g ⟨i, Nat.lt_of_lt_of_le hi hb⟩) :
    Fin.partialProd f ⟨a, Nat.lt_succ_of_le ha⟩ = Fin.partialProd g ⟨a, Nat.lt_succ_of_le hb⟩ := by
  induction a with
  | zero => simp [Fin.partialProd_zero]
  | succ a ih =>
    have ha' : a < m := ha; have hb' : a < k := hb
    change Fin.partialProd f (⟨a, ha'⟩ : Fin m).succ = Fin.partialProd g (⟨a, hb'⟩ : Fin k).succ
    rw [Fin.partialProd_succ, Fin.partialProd_succ]
    exact congrArg₂ (· * ·) (ih ha'.le hb'.le fun i hi ↦ hfg i (Nat.lt_succ_of_lt hi))
      (hfg a (Nat.lt_succ_self a))
@[to_additive]
private theorem partialProd_congr_eq {α : Type*} [Monoid α] {m k : ℕ} (f : Fin m → α)
    (g : Fin k → α) (a b : ℕ) (ha : a ≤ m) (hb : b ≤ k) (hab : a = b)
    (hfg : ∀ i : ℕ, (hi : i < a) →
      f ⟨i, Nat.lt_of_lt_of_le hi ha⟩ = g ⟨i, Nat.lt_of_lt_of_le (hab ▸ hi) hb⟩) :
    Fin.partialProd f ⟨a, Nat.lt_succ_of_le ha⟩ = Fin.partialProd g ⟨b, Nat.lt_succ_of_le hb⟩ := by
  subst hab; exact partialProd_congr_idx f g a ha hb hfg
@[to_additive]
private theorem partialProd_last_eq_one {α : Type*} [Monoid α] {n : ℕ} (f : Fin n → α)
    (hn : n = 0) : Fin.partialProd f (Fin.last n) = 1 := by subst hn; exact Fin.partialProd_zero f
@[to_additive]
private theorem partialProd_eq_prod_filter_lt {α : Type*} [CommMonoid α] {n : ℕ}
    (f : Fin n → α) (k : ℕ) (hk : k ≤ n) :
    Fin.partialProd f ⟨k, Nat.lt_succ_of_le hk⟩ = ∏ j : Fin n with j.1 < k, f j := by
  induction k with
  | zero => simp [Fin.partialProd_zero]
  | succ k ih =>
    have hk' : k < n := hk
    rw [show (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = (⟨k, hk'⟩ : Fin n).succ from rfl,
      Fin.partialProd_succ]
    change Fin.partialProd f ⟨k, Nat.lt_succ_of_le hk'.le⟩ * f ⟨k, hk'⟩ = _
    rw [ih hk'.le, show (Finset.univ.filter fun j : Fin n ↦ j.1 < k + 1) =
        insert ⟨k, hk'⟩ (Finset.univ.filter fun j : Fin n ↦ j.1 < k) by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega, Finset.prod_insert (by simp), _root_.mul_comm]
/-- Over a commutative monoid, `Vector.prefixScan` agrees with `∏ j ≤ i, v[j]`. -/
@[to_additive prefixSum_eq_sum_filter
  /-- Over an `AddCommMonoid`, `Vector.prefixSum` equals `∑ j ≤ i, v[j]`. -/]
theorem prefixScan_eq_prod_filter {α : Type*} [CommMonoid α] {n : ℕ} (v : Vector α n)
    (i : ℕ) (hi : i < n) : (prefixScan v)[i] = ∏ j : Fin n with j.1 ≤ i, v[j.1] := by
  rw [prefixScan_apply v i hi, partialProd_eq_prod_filter_lt (fun j : Fin n ↦ v[j.1]) (i + 1) hi]
  exact Finset.prod_congr
    (by ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega) fun _ _ ↦ rfl
/-- Over a commutative monoid, `Vector.exclusiveScan` agrees with `∏ j < i, v[j]`. -/
@[to_additive exclusiveSum_eq_sum_filter
  /-- Over an `AddCommMonoid`, `Vector.exclusiveSum` equals `∑ j < i, v[j]`. -/]
theorem exclusiveScan_eq_prod_filter {α : Type*} [CommMonoid α] {n : ℕ} (v : Vector α n)
    (i : ℕ) (hi : i < n) : (exclusiveScan v)[i] = ∏ j : Fin n with j.1 < i, v[j.1] := by
  rw [exclusiveScan_apply v i hi]; exact partialProd_eq_prod_filter_lt _ i hi.le
@[to_additive]
private theorem partialProd_castAdd {α : Type*} [Monoid α] {m k : ℕ} (f : Fin (m + k) → α)
    (i : ℕ) (hi : i ≤ m) :
    Fin.partialProd f ⟨i, Nat.lt_succ_of_le (Nat.le_add_right_of_le hi)⟩ =
      Fin.partialProd (fun t : Fin m ↦ f (Fin.castAdd k t)) ⟨i, Nat.lt_succ_of_le hi⟩ :=
  partialProd_congr_idx f _ i (Nat.le_add_right_of_le hi) hi fun _ _ ↦ rfl
@[to_additive]
private theorem partialProd_add {α : Type*} [Monoid α] {m k : ℕ} (f : Fin (m + k) → α)
    (j : ℕ) (hj : j ≤ k) :
    Fin.partialProd f ⟨m + j, Nat.lt_succ_of_le (Nat.add_le_add_left hj m)⟩ =
      Fin.partialProd (fun t : Fin m ↦ f (Fin.castAdd k t)) (Fin.last m) *
        Fin.partialProd (fun t : Fin k ↦ f (Fin.natAdd m t)) ⟨j, Nat.lt_succ_of_le hj⟩ := by
  induction j with
  | zero =>
    rw [show (⟨0, Nat.lt_succ_of_le hj⟩ : Fin (k + 1)) = 0 from rfl, Fin.partialProd_zero,
      _root_.mul_one, ← show (⟨m, Nat.lt_succ_of_le le_rfl⟩ : Fin (m + 1)) = Fin.last m from rfl]
    exact partialProd_castAdd f m le_rfl
  | succ j ih =>
    have hjk : j < k := hj
    rw [show (⟨m + (j + 1), Nat.lt_succ_of_le (Nat.add_le_add_left hj m)⟩ : Fin (m + k + 1)) =
        (⟨m + j, Nat.add_lt_add_left hjk m⟩ : Fin (m + k)).succ from rfl,
      show (⟨j + 1, Nat.lt_succ_of_le hj⟩ : Fin (k + 1)) = (⟨j, hjk⟩ : Fin k).succ from rfl,
      Fin.partialProd_succ, Fin.partialProd_succ]
    change Fin.partialProd f ⟨m + j, Nat.lt_succ_of_le (Nat.add_le_add_left hjk.le m)⟩ *
      f ⟨m + j, Nat.add_lt_add_left hjk m⟩ = _
    rw [ih hjk.le, _root_.mul_assoc]; rfl
/-- Left block formula for `Vector.prefixScan` on concatenated vectors `u ++ v`. -/
@[to_additive prefixSum_append_castAdd
  /-- Left block formula for `Vector.prefixSum` on `u ++ v`. -/]
theorem prefixScan_append_castAdd {α : Type*} [Monoid α] {m k : ℕ}
    (u : Vector α m) (v : Vector α k) (i : Fin m) :
    (prefixScan (u ++ v))[i.1] = (prefixScan u)[i.1] := by
  rw [prefixScan_apply _ i.1 (Nat.lt_add_right k i.2), prefixScan_apply u i.1 i.2,
    partialProd_castAdd (fun t : Fin (m + k) ↦ (u ++ v)[t.1]) (i.1 + 1) i.2]
  congr 1; funext t; exact getElem_append_left t.2
/-- Right block formula for `Vector.prefixScan` on concatenated vectors `u ++ v`. -/
@[to_additive prefixSum_append_natAdd
  /-- Right block formula for `Vector.prefixSum` on `u ++ v`. -/]
theorem prefixScan_append_natAdd {α : Type*} [Monoid α] {m k : ℕ}
    (u : Vector α m) (v : Vector α k) (j : Fin k) :
    (prefixScan (u ++ v))[m + j.1] =
      Fin.partialProd (fun i : Fin m ↦ u[i.1]) (Fin.last m) * (prefixScan v)[j.1] := by
  have hj : m + j.1 < m + k := Nat.add_lt_add_left j.2 m
  rw [prefixScan_apply _ (m + j.1) hj, prefixScan_apply v j.1 j.2,
    partialProd_congr_eq _ (fun t : Fin (m + k) ↦ (u ++ v)[t.1])
      (m + j.1 + 1) (m + (j.1 + 1)) hj (Nat.add_le_add_left j.2 m) (Nat.add_assoc m j.1 1)
      (fun _ _ ↦ rfl),
    partialProd_add (fun t : Fin (m + k) ↦ (u ++ v)[t.1]) (j.1 + 1) j.2]
  exact congrArg₂ (· * ·)
    (congrArg (Fin.partialProd · _) (funext fun t ↦ getElem_append_left t.2))
    (congrArg (Fin.partialProd · _) (funext fun t ↦ by
      simp [getElem_append_right (Nat.add_lt_add_left t.2 m) (Nat.le_add_right m t.1)]))
@[to_additive]
private theorem partialProd_mul_blocks {α : Type*} [Monoid α] (b q : ℕ) (f : Fin (b * q) → α) :
    Fin.partialProd f (Fin.last (b * q)) =
      Fin.partialProd (fun r : Fin b ↦ Fin.partialProd
        (fun c : Fin q ↦ f ⟨r.1 * q + c.1, by nlinarith [r.2, c.2]⟩) (Fin.last q))
        (Fin.last b) := by
  induction b with
  | zero =>
    rw [show (Fin.last (0 * q) : Fin (0 * q + 1)) = 0 from Fin.ext (by simp),
      show (Fin.last 0 : Fin 1) = 0 from rfl, Fin.partialProd_zero, Fin.partialProd_zero]
  | succ b ih =>
    let g : Fin (b * q + q) → α := fun t ↦ f ⟨t.1, Nat.lt_of_lt_of_eq t.2 (Nat.succ_mul b q).symm⟩
    have hcast : Fin.partialProd f (Fin.last ((b + 1) * q)) =
        Fin.partialProd g ⟨b * q + q, Nat.lt_succ_of_le le_rfl⟩ :=
      partialProd_congr_eq f g ((b + 1) * q) (b * q + q) le_rfl le_rfl (Nat.succ_mul b q)
        (fun _ _ ↦ rfl)
    rw [hcast, partialProd_add g q le_rfl,
      show (Fin.last (b + 1) : Fin (b + 2)) = (Fin.last b : Fin (b + 1)).succ from rfl,
      Fin.partialProd_succ, ih (fun t : Fin (b * q) ↦ g (Fin.castAdd q t))]
    exact congrArg (· * _) (partialProd_congr_idx _ _ b le_rfl (Nat.le_succ b) fun _ _ ↦ rfl)
/-- Associative block-parallel prefix scan theorem on `Vector α (b * q)`. -/
@[to_additive prefixSum_assoc_parallel
  /-- Associative block-parallel prefix sum theorem on `Vector α (b * q)`. -/]
theorem prefixScan_assoc_parallel {α : Type*} [Monoid α] {b q : ℕ}
    (v : Vector α (b * q)) (idx : Fin (b * q)) :
    have hq : 0 < q := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact Fin.elim0 idx)
    have hr : idx.1 / q < b := Nat.div_lt_of_lt_mul (Nat.mul_comm b q ▸ idx.2)
    have hc : idx.1 % q < q := Nat.mod_lt idx.1 hq
    (prefixScan v)[idx.1] =
      (exclusiveScan (ofFn fun r : Fin b ↦
        Fin.partialProd (fun c : Fin q ↦ v[r.1 * q + c.1]'(by nlinarith [r.2, c.2]))
          (Fin.last q)))[idx.1 / q]'hr *
      (prefixScan (ofFn fun c : Fin q ↦
        v[(idx.1 / q) * q + c.1]'(by nlinarith [c.2])))[idx.1 % q]'hc := by
  intro hq hr hc
  rw [prefixScan_apply v idx.1 idx.2, exclusiveScan_apply _ (idx.1 / q) hr,
    prefixScan_apply _ (idx.1 % q) hc]
  have hmul_le : (idx.1 / q) * q + q ≤ b * q := by nlinarith
  let g : Fin ((idx.1 / q) * q + q) → α := fun t ↦ v[t.1]'(Nat.lt_of_lt_of_le t.2 hmul_le)
  have hdm : (idx.1 / q) * q + idx.1 % q = idx.1 := by rw [Nat.mul_comm, Nat.div_add_mod]
  rw [partialProd_congr_eq (fun j : Fin (b * q) ↦ v[j.1]) g (idx.1 + 1)
      ((idx.1 / q) * q + (idx.1 % q + 1)) idx.2 (by omega) (by omega) (fun _ _ ↦ rfl),
    partialProd_add g (idx.1 % q + 1) hc]
  refine congrArg₂ (· * ·) ?_ (partialProd_congr_idx _ _ (idx.1 % q + 1) hc hc
    fun c _ ↦ by rw [getElem_ofFn]; rfl)
  rw [partialProd_mul_blocks (idx.1 / q) q]
  refine partialProd_congr_idx _ _ (idx.1 / q) le_rfl hr.le fun r hir ↦ ?_
  have _hr' : r < b := Nat.lt_trans hir hr; rw [getElem_ofFn]; rfl
end PrefixScans

section BlellochScan
/-- Pad a fixed-length vector `Vector α n` with identity elements to length `2 ^ d`. -/
@[expose, to_additive blellochSumPad /-- Pad `Vector α n` with `0` to length `2 ^ d`. -/]
def blellochPad {α : Type*} [One α] {n : ℕ} (d : ℕ) (v : Vector α n) : Vector α (2 ^ d) :=
  ofFn fun m : Fin (2 ^ d) ↦ if h : m.1 < n then v[m.1] else 1
@[to_additive blellochSumPad_def]
theorem blellochPad_def {α : Type*} [One α] {n : ℕ} (d : ℕ) (v : Vector α n) :
    blellochPad d v = ofFn fun m : Fin (2 ^ d) ↦ if h : m.1 < n then v[m.1] else 1 := rfl
@[to_additive blellochSumPad_apply, simp, grind =]
theorem blellochPad_apply {α : Type*} [One α] {n : ℕ} (d : ℕ) (v : Vector α n) (m : ℕ)
    (hm : m < 2 ^ d) : (blellochPad d v)[m] = if h : m < n then v[m] else 1 := getElem_ofFn ..
/-- One parallel upsweep (reduce) step at dyadic level `ℓ` on `Vector α (2 ^ d)`. -/
@[expose, to_additive blellochUpsweepSumStep /-- Additive Blelloch upsweep step at `ℓ`. -/]
def blellochUpsweepStep {α : Type*} [Mul α] {d : ℕ} (ℓ : ℕ) (A : Vector α (2 ^ d)) :
    Vector α (2 ^ d) :=
  ofFn fun m : Fin (2 ^ d) ↦ if h : 2 ^ (ℓ + 1) ∣ m.1 + 1 then
      (A[m.1 - 2 ^ ℓ]'(by
        have := Nat.le_of_dvd (Nat.succ_pos m.1) h
        have := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self ℓ); omega)) * A[m.1]
    else A[m.1]
/-- Iterated `t`-level Blelloch upsweep pass on `Vector α (2 ^ d)`. -/
@[expose, to_additive blellochUpsweepSumLoop /-- Iterated additive Blelloch upsweep pass. -/]
def blellochUpsweepLoop {α : Type*} [Mul α] {d : ℕ} (t : ℕ) (A : Vector α (2 ^ d)) :
    Vector α (2 ^ d) := Nat.rec A (fun k acc ↦ blellochUpsweepStep k acc) t
@[to_additive blellochUpsweepSumLoop_zero]
private theorem blellochUpsweepLoop_zero {α : Type*} [Mul α] {d : ℕ} (A : Vector α (2 ^ d)) :
    blellochUpsweepLoop 0 A = A := rfl
@[to_additive blellochUpsweepSumLoop_succ]
private theorem blellochUpsweepLoop_succ {α : Type*} [Mul α] {d : ℕ} (t : ℕ) (A : Vector α (2 ^ d))
    :
    blellochUpsweepLoop (t + 1) A = blellochUpsweepStep t (blellochUpsweepLoop t A) := rfl
/-- Full `d`-level Blelloch upsweep pass on `Vector α (2 ^ d)`. -/
@[expose, to_additive blellochUpsweepSum /-- Full additive Blelloch upsweep pass. -/]
def blellochUpsweep {α : Type*} [Mul α] {d : ℕ} (A : Vector α (2 ^ d)) : Vector α (2 ^ d) :=
  blellochUpsweepLoop d A
@[to_additive blellochUpsweepSum_def]
theorem blellochUpsweep_def {α : Type*} [Mul α] {d : ℕ} (A : Vector α (2 ^ d)) :
    blellochUpsweep A = blellochUpsweepLoop d A := rfl
/-- Clear the root entry `A[2 ^ d - 1]` to `1` between Blelloch upsweep and downsweep. -/
@[expose, to_additive blellochClearRootSum /-- Clear root entry `A[2 ^ d - 1]` to `0`. -/]
def blellochClearRoot {α : Type*} [One α] {d : ℕ} (A : Vector α (2 ^ d)) : Vector α (2 ^ d) :=
  ofFn fun m : Fin (2 ^ d) ↦ if m.1 = 2 ^ d - 1 then 1 else A[m.1]
@[to_additive blellochClearRootSum_apply, simp, grind =]
theorem blellochClearRoot_apply {α : Type*} [One α] {d : ℕ} (A : Vector α (2 ^ d)) (m : ℕ)
    (hm : m < 2 ^ d) : (blellochClearRoot A)[m] = if m = 2 ^ d - 1 then 1 else A[m] :=
  getElem_ofFn ..
/-- One parallel downsweep step at dyadic level `ℓ` on `Vector α (2 ^ d)`. -/
@[expose, to_additive blellochDownsweepSumStep /-- Additive Blelloch downsweep step at `ℓ`. -/]
def blellochDownsweepStep {α : Type*} [Mul α] {d : ℕ} (ℓ : ℕ) (A : Vector α (2 ^ d)) :
    Vector α (2 ^ d) :=
  ofFn fun m : Fin (2 ^ d) ↦ if hR : 2 ^ (ℓ + 1) ∣ m.1 + 1 then
      A[m.1] * (A[m.1 - 2 ^ ℓ]'(by
        have := Nat.le_of_dvd (Nat.succ_pos m.1) hR
        have := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self ℓ); omega))
    else if hL : 2 ^ ℓ ∣ m.1 + 1 ∧ m.1 + 2 ^ ℓ < 2 ^ d then A[m.1 + 2 ^ ℓ]'hL.2 else A[m.1]
/-- Iterated top-down Blelloch downsweep loop from level `ℓ` down to `0`. -/
@[expose, to_additive blellochDownsweepSumLoop /-- Iterated additive Blelloch downsweep pass. -/]
def blellochDownsweepLoop {α : Type*} [Mul α] {d : ℕ} (ℓ : ℕ) (A : Vector α (2 ^ d)) :
    Vector α (2 ^ d) := Nat.rec (fun B ↦ B) (fun k ih B ↦ ih (blellochDownsweepStep k B)) ℓ A
@[to_additive blellochDownsweepSumLoop_zero]
private theorem blellochDownsweepLoop_zero {α : Type*} [Mul α] {d : ℕ} (A : Vector α (2 ^ d)) :
    blellochDownsweepLoop 0 A = A := rfl
@[to_additive blellochDownsweepSumLoop_succ]
private theorem blellochDownsweepLoop_succ {α : Type*} [Mul α] {d : ℕ} (ℓ : ℕ)
    (A : Vector α (2 ^ d)) :
    blellochDownsweepLoop (ℓ + 1) A = blellochDownsweepLoop ℓ (blellochDownsweepStep ℓ A) := rfl
/-- Full `d`-level Blelloch downsweep pass on `Vector α (2 ^ d)`. -/
@[expose, to_additive blellochDownsweepSum /-- Full additive Blelloch downsweep pass. -/]
def blellochDownsweep {α : Type*} [Monoid α] {d : ℕ} (A : Vector α (2 ^ d)) : Vector α (2 ^ d) :=
  blellochDownsweepLoop d (blellochClearRoot A)
@[to_additive blellochDownsweepSum_def]
theorem blellochDownsweep_def {α : Type*} [Monoid α] {d : ℕ} (A : Vector α (2 ^ d)) :
    blellochDownsweep A = blellochDownsweepLoop d (blellochClearRoot A) := rfl
/-- Blelloch parallel exclusive prefix scan on arbitrary-length `Vector α n`. -/
@[expose, to_additive blellochSum /-- Additive Blelloch exclusive prefix sum on `Vector α n`. -/]
def blellochScan {α : Type*} [Monoid α] {n : ℕ} (v : Vector α n) : Vector α n :=
  let d := Nat.log2 n + 1; let out := blellochDownsweep (blellochUpsweep (blellochPad d v))
  ofFn fun i : Fin n ↦ out[i.1]'(Nat.lt_trans i.2 (by
    dsimp only [d]; rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self one_lt_two n))
@[to_additive blellochSum_def]
theorem blellochScan_def {α : Type*} [Monoid α] {n : ℕ} (v : Vector α n) : blellochScan v =
    let d := Nat.log2 n + 1; let out := blellochDownsweep (blellochUpsweep (blellochPad d v))
    ofFn fun i : Fin n ↦ out[i.1]'(Nat.lt_trans i.2 (by
      dsimp only [d]; rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self one_lt_two n)) := rfl
/-- Parallel circuit depth (upsweep + downsweep rounds) of `Vector.blellochScan` on length `n`. -/
@[expose] def blellochScanDepth (n : ℕ) : ℕ := 2 * (Nat.log2 n + 1)
theorem blellochScanDepth_def (n : ℕ) : blellochScanDepth n = 2 * (Nat.log2 n + 1) := rfl
/-- Logarithmic circuit depth bound `blellochScanDepth n ≤ 2 * Nat.log2 n + 2`. -/
theorem blellochScan_depth_le_log2 (n : ℕ) : blellochScanDepth n ≤ 2 * Nat.log2 n + 2 := by
  rw [blellochScanDepth_def]; omega
@[to_additive blellochUpsweepSumLoop_invariant]
private theorem blellochUpsweepLoop_invariant {α : Type*} [Monoid α] {d : ℕ}
    (A : Vector α (2 ^ d)) (t m : ℕ) (hm : m < 2 ^ d) (r : ℕ)
    (hr : r = min t (padicValNat 2 (m + 1))) :
    have hr_le : 2 ^ r ≤ m + 1 := Nat.le_of_dvd (Nat.succ_pos m)
      ((Nat.two_dvd_iff_one_le_padicValNat (Nat.succ_pos m) r).mpr (hr ▸ min_le_right t _))
    (blellochUpsweepLoop t A)[m] = Fin.partialProd
      (fun j : Fin (2 ^ r) ↦ A[m + 1 - 2 ^ r + j.1]'(by omega)) (Fin.last (2 ^ r)) := by
  induction t generalizing m r with
  | zero =>
    obtain rfl : r = 0 := by rw [hr, Nat.zero_min]
    intro _; rw [blellochUpsweepLoop_zero,
      show (Fin.last (2 ^ 0) : Fin (2 ^ 0 + 1)) = (0 : Fin (2 ^ 0)).succ from rfl,
      Fin.partialProd_succ]; change A[m] = Fin.partialProd _ 0 * A[m + 1 - 2 ^ 0 + 0]
    rw [Fin.partialProd_zero, _root_.one_mul]; congr 1
  | succ t ih =>
    intro _; rw [blellochUpsweepLoop_succ, blellochUpsweepStep, getElem_ofFn]
    by_cases hdvd : 2 ^ (t + 1) ∣ m + 1
    · have hval_m := (Nat.two_dvd_iff_one_le_padicValNat (Nat.succ_pos m) (t + 1)).mp hdvd
      obtain rfl : r = t + 1 := by rw [hr, min_eq_left hval_m]
      have hpow_succ : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [_root_.pow_succ]; omega
      have _hm_ge := Nat.le_of_dvd (Nat.succ_pos m) hdvd
      have hval_left : padicValNat 2 (m - 2 ^ t + 1) = t :=
        (by omega : m - 2 ^ t + 1 = m + 1 - 2 ^ t) ▸ Nat.padicValNat_sub_pow_two hdvd
      rw [dite_eq_left hdvd, ih (m - 2 ^ t) (by omega) t (by rw [hval_left, min_self]),
        ih m hm t (min_eq_left (Nat.le_trans (Nat.le_succ t) hval_m)).symm]
      let g : Fin (2 ^ t + 2 ^ t) → α := fun j ↦ A[m + 1 - 2 ^ (t + 1) + j.1]'(by omega)
      change _ = Fin.partialProd (fun j : Fin (2 ^ (t + 1)) ↦
        A[m + 1 - 2 ^ (t + 1) + j.1]'(by omega)) ⟨2 ^ (t + 1), Nat.lt_succ_of_le le_rfl⟩
      rw [partialProd_congr_eq _ g (2 ^ (t + 1)) (2 ^ t + 2 ^ t) le_rfl le_rfl hpow_succ
          fun _ _ ↦ rfl, partialProd_add g (2 ^ t) le_rfl]
      exact congrArg₂ (· * ·) (partialProd_congr_idx _ _ (2 ^ t) le_rfl le_rfl fun i _ ↦ by
          simp only [g, Fin.val_castAdd]; congr 1; omega)
        (partialProd_congr_idx _ _ (2 ^ t) le_rfl le_rfl fun i _ ↦ by
          simp only [g, Fin.val_natAdd]; congr 1; omega)
    · rw [dite_eq_right hdvd]
      have hlt : padicValNat 2 (m + 1) < t + 1 := by
        by_contra hnot; exact hdvd
          ((Nat.two_dvd_iff_one_le_padicValNat (Nat.succ_pos m) (t + 1)).mpr
            (Nat.le_of_not_lt hnot))
      exact ih m hm r (by rw [hr, min_eq_right (Nat.le_trans (Nat.lt_succ_iff.mp hlt)
        (Nat.le_succ t)), min_eq_right (Nat.lt_succ_iff.mp hlt)])
@[to_additive BlellochDownSumInv]
private def BlellochDownInv {α : Type*} [Monoid α] {d : ℕ}
    (A B : Vector α (2 ^ d)) (ℓ : ℕ) : Prop :=
  ∀ m : ℕ, (hm : m < 2 ^ d) → let s := padicValNat 2 (m + 1)
    if hℓ : ℓ ≤ s then
      have hpow := Nat.le_of_dvd (Nat.succ_pos m)
        ((Nat.two_dvd_iff_one_le_padicValNat (Nat.succ_pos m) ℓ).mpr hℓ)
      B[m] = Fin.partialProd
        (fun j : Fin (m + 1 - 2 ^ ℓ) ↦ A[j.1]'(by have := Nat.two_pow_pos ℓ; omega)) (Fin.last _)
    else
      have hpow := Nat.le_of_dvd (Nat.succ_pos m)
        ((Nat.two_dvd_iff_one_le_padicValNat (Nat.succ_pos m) s).mpr le_rfl)
      B[m] = Fin.partialProd (fun j : Fin (2 ^ s) ↦ A[m + 1 - 2 ^ s + j.1]'(by omega)) (Fin.last _)
@[to_additive blellochClearRootSum_downInv]
private theorem blellochClearRoot_downInv {α : Type*} [Monoid α] {d : ℕ}
    (A : Vector α (2 ^ d)) : BlellochDownInv A (blellochClearRoot (blellochUpsweep A)) d := by
  intro m hm; dsimp only; split_ifs with hd
  · have hpow := Nat.le_of_dvd (Nat.succ_pos m)
      ((Nat.two_dvd_iff_one_le_padicValNat (Nat.succ_pos m) d).mpr hd)
    obtain rfl : m = 2 ^ d - 1 := by omega
    rw [blellochClearRoot_apply _ _ hm, ite_eq_left rfl, partialProd_last_eq_one _ (by omega)]
  · have hne : m ≠ 2 ^ d - 1 := fun heq ↦ hd (by
      rw [heq, Nat.sub_add_cancel (Nat.two_pow_pos d),
        ← Nat.two_dvd_iff_one_le_padicValNat (Nat.two_pow_pos d) d])
    rw [blellochClearRoot_apply _ m hm, ite_eq_right hne, blellochUpsweep,
      blellochUpsweepLoop_invariant A d m hm (padicValNat 2 (m + 1)) (by omega)]
@[to_additive blellochDownsweepSumStep_downInv]
private theorem blellochDownsweepStep_downInv {α : Type*} [Monoid α] {d : ℕ}
    (A B : Vector α (2 ^ d)) (ℓ : ℕ) (hℓ : ℓ < d)
    (hB : BlellochDownInv A B (ℓ + 1)) : BlellochDownInv A (blellochDownsweepStep ℓ B) ℓ := by
  intro m hm; dsimp only; rw [blellochDownsweepStep, getElem_ofFn]
  have _hpow_succ : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [_root_.pow_succ]; omega
  by_cases hR : 2 ^ (ℓ + 1) ∣ m + 1
  · have hℓ1_le := (Nat.two_dvd_iff_one_le_padicValNat (Nat.succ_pos m) (ℓ + 1)).mp hR
    have hpow1 := Nat.le_of_dvd (Nat.succ_pos m) hR
    have hleft_val : padicValNat 2 (m - 2 ^ ℓ + 1) = ℓ :=
      (by omega : m - 2 ^ ℓ + 1 = m + 1 - 2 ^ ℓ) ▸ Nat.padicValNat_sub_pow_two hR
    have hBm := hB m hm; have hBleft := hB (m - 2 ^ ℓ) (by omega); dsimp only at hBm hBleft
    rw [dite_eq_left hℓ1_le] at hBm
    rw [dite_eq_right (by omega : ¬ (ℓ + 1 ≤ padicValNat 2 (m - 2 ^ ℓ + 1)))] at hBleft
    rw [dite_eq_left (Nat.le_trans (Nat.le_succ ℓ) hℓ1_le), dite_eq_left hR, hBm, hBleft]
    let g : Fin ((m + 1 - 2 ^ (ℓ + 1)) + 2 ^ ℓ) → α := fun j ↦ A[j.1]'(by omega)
    change _ = Fin.partialProd (fun j : Fin (m + 1 - 2 ^ ℓ) ↦
      A[j.1]'(by have := Nat.two_pow_pos ℓ; omega)) ⟨m + 1 - 2 ^ ℓ, Nat.lt_succ_of_le le_rfl⟩
    rw [partialProd_congr_eq _ g (m + 1 - 2 ^ ℓ) ((m + 1 - 2 ^ (ℓ + 1)) + 2 ^ ℓ)
        le_rfl le_rfl (by omega) (fun _ _ ↦ rfl), partialProd_add g (2 ^ ℓ) le_rfl]
    congr 1; have h2val : 2 ^ padicValNat 2 (m - 2 ^ ℓ + 1) = 2 ^ ℓ := by rw [hleft_val]
    refine partialProd_congr_eq _ _ _ (2 ^ ℓ) le_rfl le_rfl h2val fun i hi ↦ ?_
    have _hi' : i < 2 ^ ℓ := h2val ▸ hi; simp only [g, Fin.val_natAdd]; congr 1; omega
  · rw [dite_eq_right hR]; by_cases hL1 : 2 ^ ℓ ∣ m + 1
    · have hℓ_le := (Nat.two_dvd_iff_one_le_padicValNat (Nat.succ_pos m) ℓ).mp hL1
      have hright_lt := Nat.add_pow_two_lt_of_not_dvd hm hℓ hL1 hR
      have hBright := hB (m + 2 ^ ℓ) hright_lt; dsimp only at hBright
      rw [dite_eq_left ((by omega : m + 2 ^ ℓ + 1 = m + 1 + 2 ^ ℓ) ▸
        Nat.padicValNat_add_pow_two_ge hL1 hR)] at hBright
      rw [dite_eq_left hℓ_le, dite_eq_left ⟨hL1, hright_lt⟩, hBright]
      exact partialProd_congr_eq _ _ (m + 2 ^ ℓ + 1 - 2 ^ (ℓ + 1)) (m + 1 - 2 ^ ℓ)
        le_rfl le_rfl (by omega) fun _ _ ↦ rfl
    · have hnot_le : ¬ (ℓ ≤ padicValNat 2 (m + 1)) := fun hle ↦
        hL1 ((Nat.two_dvd_iff_one_le_padicValNat (Nat.succ_pos m) ℓ).mpr hle)
      have hBm := hB m hm; dsimp only at hBm
      rw [dite_eq_right (by omega : ¬ (ℓ + 1 ≤ padicValNat 2 (m + 1)))] at hBm
      rw [dite_eq_right hnot_le,
        dite_eq_right (fun h : 2 ^ ℓ ∣ m + 1 ∧ m + 2 ^ ℓ < 2 ^ d ↦ hL1 h.1), hBm]
@[to_additive blellochDownsweepSumLoop_downInv]
private theorem blellochDownsweepLoop_downInv {α : Type*} [Monoid α] {d : ℕ}
    (A B : Vector α (2 ^ d)) (ℓ : ℕ) (hℓ : ℓ ≤ d) (hB : BlellochDownInv A B ℓ) :
    BlellochDownInv A (blellochDownsweepLoop ℓ B) 0 := by
  induction ℓ generalizing B with
  | zero => exact hB
  | succ ℓ ih =>
    rw [blellochDownsweepLoop_succ]; exact ih _ (Nat.le_of_lt hℓ)
      (blellochDownsweepStep_downInv A B ℓ hℓ hB)
/-- Blelloch parallel tree scan equals `Vector.exclusiveScan v`. -/
@[to_additive blellochSum_eq_exclusiveSum
  /-- Additive Blelloch parallel tree scan equals `Vector.exclusiveSum v`. -/]
theorem blellochScan_eq_exclusiveScan {α : Type*} [Monoid α] {n : ℕ} (v : Vector α n) :
    blellochScan v = exclusiveScan v := by
  apply ext_fin; intro i; rw [blellochScan, getElem_ofFn, exclusiveScan_apply v i.1 i.2]
  set d := Nat.log2 n + 1
  have hn_lt : n < 2 ^ d := by
    dsimp only [d]; rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self one_lt_two n
  have hinv := blellochDownsweepLoop_downInv (blellochPad d v)
    (blellochClearRoot (blellochUpsweep (blellochPad d v))) d le_rfl
    (blellochClearRoot_downInv (blellochPad d v)) i.1 (Nat.lt_trans i.2 hn_lt)
  dsimp only at hinv; rw [dite_eq_left (Nat.zero_le _)] at hinv
  change (blellochDownsweep (blellochUpsweep (blellochPad d v)))[i.1] = _
  rw [blellochDownsweep_def, hinv]
  refine partialProd_congr_eq _ (fun j : Fin n ↦ v[j.1]) (i.1 + 1 - 2 ^ 0) i.1
    le_rfl i.2.le (by simp) fun j hj ↦ ?_
  have hj_lt : j < n := Nat.lt_trans (by omega) i.2
  rw [blellochPad_apply d v j (Nat.lt_trans hj_lt hn_lt), dite_eq_left hj_lt]
end BlellochScan

end Vector

section FenwickTree

namespace Nat

open _root_.Nat

/-- Lowest set bit of `i : ℕ`, defined via `i - (i &&& (i - 1))`. -/
@[expose] def fenwickLowestBit (i : ℕ) : ℕ := i - (i &&& (i - 1))
theorem fenwickLowestBit_def (i : ℕ) : fenwickLowestBit i = i - (i &&& (i - 1)) := rfl
@[simp, grind =] theorem fenwickLowestBit_zero : fenwickLowestBit 0 = 0 := rfl
@[simp, grind =] theorem fenwickLowestBit_one : fenwickLowestBit 1 = 1 := rfl
private theorem land_le_left (a b : ℕ) : a &&& b ≤ a := by
  induction a using _root_.Nat.binaryRec generalizing b with
  | zero => simp
  | bit c a ih =>
    obtain ⟨d, e, rfl⟩ : ∃ d e, b = bit d e := ⟨b.bodd, b.div2, (bit_bodd_div2 b).symm⟩
    rw [land_bit, bit_val, bit_val]; have := ih e; cases c <;> cases d <;> simp <;> omega
private theorem bit_false_eq (k : ℕ) : bit false k = 2 * k := by simp [bit_val]
private theorem bit_true_eq (k : ℕ) : bit true k = 2 * k + 1 := by simp [bit_val]
/-- Doubling recurrence `Nat.fenwickLowestBit (2 * i) = 2 * Nat.fenwickLowestBit i`. -/
@[simp, grind =]
theorem fenwickLowestBit_two_mul (i : ℕ) : fenwickLowestBit (2 * i) = 2 * fenwickLowestBit i := by
  rcases i with _ | i
  · rfl
  · rw [fenwickLowestBit, fenwickLowestBit]
    have hbit : 2 * (i + 1) &&& (2 * (i + 1) - 1) = bit false (i + 1) &&& bit true i := by
      rw [show 2 * (i + 1) - 1 = 2 * i + 1 from by omega, bit_false_eq, bit_true_eq]
    rw [hbit, land_bit, Bool.and_true, bit_false_eq]
    have := land_le_left (i + 1) i; simp only [_root_.Nat.add_sub_cancel]; omega
/-- Odd recurrence `Nat.fenwickLowestBit (2 * i + 1) = 1`. -/
@[simp, grind =]
theorem fenwickLowestBit_two_mul_add_one (i : ℕ) : fenwickLowestBit (2 * i + 1) = 1 := by
  rw [fenwickLowestBit, show (2 * i + 1) &&& (2 * i + 1 - 1) = bit true i &&& bit false i by
      rw [bit_true_eq, bit_false_eq, _root_.Nat.add_sub_cancel],
    land_bit, Bool.and_false, _root_.Nat.and_self, bit_false_eq]; omega
/-- Equivalence between `Nat.fenwickLowestBit i` and `2 ^ padicValNat 2 i` for all `i > 0`. -/
theorem fenwickLowestBit_eq_two_pow_padicValNat {i : ℕ} (hi : 0 < i) :
    fenwickLowestBit i = 2 ^ padicValNat 2 i := by
  induction i using _root_.Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨k, rfl | rfl⟩ := even_or_odd' i
    · have hk : 0 < k := by omega
      have hval : padicValNat 2 (2 * k) = padicValNat 2 k + 1 := by
        rw [padicValNat_def, padicValNat_def]; exact multiplicity_base_mul one_lt_two hk.ne'
      rw [fenwickLowestBit_two_mul, ih k (by omega) hk, hval, _root_.pow_succ']
    · have hval : padicValNat 2 (2 * k + 1) = 0 := by
        rw [padicValNat_def, ← fst_maxPowDvdDiv, maxPowDvdDiv_of_not_dvd (by omega)]
      rw [fenwickLowestBit_two_mul_add_one, hval, _root_.pow_zero]
/-- Equivalence between `Nat.fenwickLowestBit i` and `(i ^^^ (i - 1)) &&& i`. -/
theorem fenwickLowestBit_eq_xorLand (i : ℕ) : fenwickLowestBit i = (i ^^^ (i - 1)) &&& i := by
  induction i using _root_.Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | i
    · simp
    · obtain ⟨k, hk | hk⟩ := even_or_odd' (i + 1)
      · rw [hk]; rcases k with _ | k
        · simp
        · rw [fenwickLowestBit_two_mul, ih (k + 1) (by omega)]
          have hbit : ((2 * (k + 1)) ^^^ (2 * (k + 1) - 1)) &&& (2 * (k + 1)) =
              (bit false (k + 1) ^^^ bit true k) &&& bit false (k + 1) := by
            rw [show 2 * (k + 1) - 1 = 2 * k + 1 from by omega, bit_false_eq, bit_true_eq]
          rw [hbit, xor_bit, land_bit, Bool.bne_true, Bool.not_false, Bool.and_false,
            bit_false_eq, _root_.Nat.add_sub_cancel]
      · rw [hk, fenwickLowestBit_two_mul_add_one]
        have hbit : ((2 * k + 1) ^^^ (2 * k + 1 - 1)) &&& (2 * k + 1) =
            (bit true k ^^^ bit false k) &&& bit true k := by
          rw [bit_true_eq, bit_false_eq, _root_.Nat.add_sub_cancel]
        rw [hbit, xor_bit, land_bit, Bool.bne_false, Bool.and_self, _root_.Nat.xor_self,
          _root_.Nat.zero_and, bit_true_eq]
private theorem ldiff_self (k : ℕ) : ldiff k k = 0 := by
  induction k using _root_.Nat.binaryRec with
  | zero => simp [ldiff] | bit b k ih => rw [ldiff_bit, Bool.and_not_self, ih]; rfl
private theorem ldiff_succ_left (x : ℕ) : ldiff (x + 1) x = fenwickLowestBit (x + 1) := by
  induction x using _root_.Nat.strong_induction_on with
  | ind x ih =>
    obtain ⟨k, hk | hk⟩ := even_or_odd' x
    · rw [hk, fenwickLowestBit_two_mul_add_one, ← bit_true_eq k, ← bit_false_eq k, ldiff_bit,
        Bool.not_false, Bool.and_self, ldiff_self, bit_true_eq]
    · have h3 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [hk, h3, fenwickLowestBit_two_mul, ← h3,
        show 2 * k + 1 + 1 = bit false (k + 1) by rw [bit_false_eq]; omega, ← bit_true_eq k,
        ldiff_bit, Bool.not_true, Bool.and_false, bit_false_eq, ih k (by omega)]
/-- Two's-complement identity: `Nat.fenwickLowestBit i = (Int.land i (0 - i)).toNat`. -/
theorem fenwickLowestBit_eq_intLand (i : ℕ) :
    fenwickLowestBit i = (Int.land (i : ℤ) (0 - (i : ℤ))).toNat := by
  rcases i with _ | i
  · rfl
  · change fenwickLowestBit (i + 1) = (Int.land (Int.ofNat (i + 1)) (0 - ((i + 1 : ℕ) : ℤ))).toNat
    rw [show (0 : ℤ) - ((i + 1 : ℕ) : ℤ) = Int.negSucc i by rw [zero_sub, ← Int.neg_ofNat_succ],
      Int.land]; exact (ldiff_succ_left i).symm
/-- Positivity of `Nat.fenwickLowestBit i` for positive `i`. -/
theorem fenwickLowestBit_pos {i : ℕ} (hi : 0 < i) : 0 < fenwickLowestBit i := by
  rw [fenwickLowestBit_eq_two_pow_padicValNat hi]; exact _root_.Nat.two_pow_pos _
/-- Upper bound `Nat.fenwickLowestBit i ≤ i` for all `i : ℕ`. -/
theorem fenwickLowestBit_le (i : ℕ) : fenwickLowestBit i ≤ i := by rw [fenwickLowestBit]; omega
/-- Fenwick update parent step `i ↦ i + lowbit(i)`. -/
@[expose] def fenwickNext (i : ℕ) : ℕ := i + fenwickLowestBit i
theorem fenwickNext_def (i : ℕ) : fenwickNext i = i + fenwickLowestBit i := rfl
@[simp, grind =] theorem fenwickNext_apply (i : ℕ) : fenwickNext i = i + fenwickLowestBit i := rfl
/-- Strict monotonicity of `Nat.fenwickNext` on positive indices. -/
theorem fenwickLt_next {i : ℕ} (hi : 0 < i) : i < fenwickNext i := by
  rw [fenwickNext]; have := fenwickLowestBit_pos hi; omega
/-- Fenwick prefix-query ancestor step `i ↦ i - lowbit(i)`. -/
@[expose] def fenwickPrev (i : ℕ) : ℕ := i - fenwickLowestBit i
theorem fenwickPrev_def (i : ℕ) : fenwickPrev i = i - fenwickLowestBit i := rfl
@[simp, grind =] theorem fenwickPrev_apply (i : ℕ) : fenwickPrev i = i - fenwickLowestBit i := rfl
/-- Strict descent of `Nat.fenwickPrev` on positive indices. -/
theorem fenwickPrev_lt {i : ℕ} (hi : 0 < i) : fenwickPrev i < i := by
  rw [fenwickPrev]; have := fenwickLowestBit_pos hi; have := fenwickLowestBit_le i; omega
/-- Non-strict descent `Nat.fenwickPrev i ≤ i` for all `i : ℕ`. -/
theorem fenwickPrev_le (i : ℕ) : fenwickPrev i ≤ i := sub_le _ _
private theorem padicValNat_fenwickNext_gt {p : ℕ} (hp : 0 < p) :
    padicValNat 2 p + 1 ≤ padicValNat 2 (fenwickNext p) := by
  have hpos_next : 0 < fenwickNext p := lt_trans hp (fenwickLt_next hp)
  rw [fenwickNext_apply, fenwickLowestBit_eq_two_pow_padicValNat hp] at hpos_next ⊢
  rw [← two_dvd_iff_one_le_padicValNat hpos_next (padicValNat 2 p + 1)]; set r := padicValNat 2 p
  obtain ⟨q, hq⟩ : 2 ^ r ∣ p := (two_dvd_iff_one_le_padicValNat hp r).mpr le_rfl
  have hndvd : ¬ 2 ^ (r + 1) ∣ p := by rw [two_dvd_iff_one_le_padicValNat hp (r + 1)]; omega
  have hqodd : q % 2 = 1 := by
    by_contra hne; apply hndvd; refine ⟨q / 2, ?_⟩
    rw [hq, show 2 ^ (r + 1) = 2 ^ r * 2 from _root_.pow_succ 2 r, _root_.mul_assoc,
      show 2 * (q / 2) = q from by omega]
  refine ⟨(q + 1) / 2, ?_⟩
  calc p + 2 ^ r = 2 ^ r * (q + 1) := by rw [hq]; ring
    _ = 2 ^ r * (2 * ((q + 1) / 2)) := by rw [show 2 * ((q + 1) / 2) = q + 1 from by omega]
    _ = 2 ^ (r + 1) * ((q + 1) / 2) := by rw [_root_.pow_succ]; ring
private theorem iterate_fenwickNext_ge (p s : ℕ) : p ≤ iterate fenwickNext s p := by
  induction s generalizing p with
  | zero => simp
  | succ s ih => rw [Function.iterate_succ_apply]; exact le_trans (le_add_right p _) (ih _)
private theorem iterate_fenwickNext_padicValNat {p : ℕ} (hp : 0 < p) {s : ℕ} (hs : 0 < s) :
    padicValNat 2 p + 1 ≤ padicValNat 2 (iterate fenwickNext s p) := by
  rcases exists_eq_succ_of_ne_zero hs.ne' with ⟨s, rfl⟩
  induction s generalizing p with
  | zero => exact padicValNat_fenwickNext_gt hp
  | succ s ih =>
    have hp1 : 0 < fenwickNext p := lt_trans hp (fenwickLt_next hp)
    rw [Function.iterate_succ_apply]
    exact le_trans (padicValNat_fenwickNext_gt hp) (le_trans (le_succ _) (ih hp1 (succ_pos s)))
private theorem exists_iterate_fenwickNext_iff {p m : ℕ} (hp : 0 < p) (hm : 0 < m) :
    (∃ s : ℕ, iterate fenwickNext s p = m) ↔ fenwickPrev m < p ∧ p ≤ m := by
  suffices h : ∀ d p' m' : ℕ, d = m' - p' → 0 < p' → 0 < m' →
      ((∃ s : ℕ, iterate fenwickNext s p' = m') ↔ fenwickPrev m' < p' ∧ p' ≤ m') from
    h (m - p) p m rfl hp hm
  clear p m hp hm; intro d; induction d using _root_.Nat.strong_induction_on with
  | ind d ih =>
    rintro p m rfl hp hm; by_cases hgt : m < p
    · exact ⟨fun ⟨s, hs⟩ ↦ absurd (hs ▸ iterate_fenwickNext_ge p s) (by omega), fun _ ↦ by omega⟩
    · by_cases heq : p = m
      · subst heq; exact ⟨fun _ ↦ ⟨fenwickPrev_lt hp, le_rfl⟩, fun _ ↦ ⟨0, rfl⟩⟩
      · have hlt : p < m := by omega
        have hp1 : 0 < fenwickNext p := lt_trans hp (fenwickLt_next hp)
        have hstep : (∃ s : ℕ, iterate fenwickNext s p = m) ↔
            (∃ s : ℕ, iterate fenwickNext s (fenwickNext p) = m) := by
          refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ⟨s + 1, by simpa [Function.iterate_succ_apply]⟩⟩
          cases s with | zero => exact absurd hs hlt.ne | succ s => exact ⟨s, by
            simpa [Function.iterate_succ_apply] using hs⟩
        have hd1 : m - fenwickNext p < m - p := _root_.Nat.sub_lt_sub_left hlt (fenwickLt_next hp)
        rw [hstep, ih (m - fenwickNext p) hd1 (fenwickNext p) m rfl hp1 hm]
        set r := padicValNat 2 p; set t := padicValNat 2 m
        have hlow_p := fenwickLowestBit_eq_two_pow_padicValNat hp
        have hlow_m := fenwickLowestBit_eq_two_pow_padicValNat hm
        constructor
        · rintro ⟨hprev1, hnext_le⟩; refine ⟨?_, hlt.le⟩
          have hr_lt_t : r + 1 ≤ t := by
            obtain ⟨s, hs⟩ :=
              (ih (m - fenwickNext p) hd1 (fenwickNext p) m rfl hp1 hm).mpr ⟨hprev1, hnext_le⟩
            rcases _root_.Nat.eq_zero_or_pos s with rfl | hs_pos
            · change padicValNat 2 p + 1 ≤ padicValNat 2 m
              rw [← (hs : fenwickNext p = m)]; exact padicValNat_fenwickNext_gt hp
            · have h2 := iterate_fenwickNext_padicValNat hp1 hs_pos
              have h3 := padicValNat_fenwickNext_gt hp; rw [hs] at h2; omega
          obtain ⟨a, ha⟩ : 2 ^ r ∣ p := (two_dvd_iff_one_le_padicValNat hp r).mpr le_rfl
          have hm_ge := le_of_dvd hm ((two_dvd_iff_one_le_padicValNat hm t).mpr le_rfl)
          obtain ⟨b, hb⟩ : 2 ^ r ∣ m - 2 ^ t := dvd_sub
            (dvd_trans (pow_dvd_pow 2 (le_of_succ_le hr_lt_t))
              ((two_dvd_iff_one_le_padicValNat hm t).mpr le_rfl))
            (pow_dvd_pow 2 (le_of_succ_le hr_lt_t))
          rw [fenwickPrev_apply, hlow_m]; by_contra hnot
          have hab : a ≤ b := _root_.Nat.le_of_mul_le_mul_left
            (by rw [← ha, ← hb]; exact _root_.Nat.le_of_not_lt hnot) (_root_.Nat.two_pow_pos r)
          rw [fenwickPrev_apply, hlow_m, fenwickNext_apply, hlow_p] at hprev1
          have hab_lt : b < a + 1 := _root_.Nat.lt_of_mul_lt_mul_left (by
            calc 2 ^ r * b = m - 2 ^ t := hb.symm
              _ < p + 2 ^ r := hprev1
              _ = 2 ^ r * (a + 1) := by rw [ha]; ring)
          have hpeq : p = m - 2 ^ t := by rw [ha, hb, show a = b by omega]
          have hdvd_p1 : 2 ^ (r + 1) ∣ p := hpeq ▸ dvd_sub
            (dvd_trans (pow_dvd_pow 2 hr_lt_t) ((two_dvd_iff_one_le_padicValNat hm t).mpr le_rfl))
            (pow_dvd_pow 2 hr_lt_t)
          exact absurd ((two_dvd_iff_one_le_padicValNat hp (r + 1)).mp hdvd_p1) (by omega)
        · rintro ⟨hprev, _⟩; rw [fenwickPrev_apply, hlow_m] at hprev
          have hm_ge := le_of_dvd hm ((two_dvd_iff_one_le_padicValNat hm t).mpr le_rfl)
          have hr_lt_t : r < t := by
            by_contra htr; have hge := le_of_dvd (by omega) (dvd_sub
              ((two_dvd_iff_one_le_padicValNat hm t).mpr le_rfl)
              (dvd_trans (pow_dvd_pow 2 (_root_.Nat.le_of_not_lt htr))
                ((two_dvd_iff_one_le_padicValNat hp r).mpr le_rfl)))
            exact absurd (lt_of_lt_of_le hprev (by omega : p ≤ m - 2 ^ t)) (lt_irrefl _)
          have hge_sub : 2 ^ r ≤ m - p := le_of_dvd (by omega) (dvd_sub
            (dvd_trans (pow_dvd_pow 2 hr_lt_t.le)
              ((two_dvd_iff_one_le_padicValNat hm t).mpr le_rfl))
            ((two_dvd_iff_one_le_padicValNat hp r).mpr le_rfl))
          rw [fenwickPrev_apply, hlow_m, fenwickNext_apply, hlow_p]
          change m - 2 ^ t < p + 2 ^ r ∧ p + 2 ^ r ≤ m
          exact ⟨lt_of_lt_of_le hprev (le_add_right _ _), by omega⟩
/-- Fuel-driven step counter for Fenwick prefix queries starting at 1-based `m`. -/
@[expose] def fenwickQueryStepsAux : ℕ → ℕ → ℕ
  | 0, _ => 0 | fuel + 1, m => if 0 < m then fenwickQueryStepsAux fuel (fenwickPrev m) + 1 else 0
/-- Number of ancestor steps executed by a Fenwick prefix query from 1-based position `m`. -/
@[expose] def fenwickQuerySteps (m : ℕ) : ℕ := fenwickQueryStepsAux m m
@[simp, grind =] theorem fenwickQuerySteps_zero : fenwickQuerySteps 0 = 0 := rfl
private theorem fenwickQueryStepsAux_eq_self (fuel m : ℕ) (hm : m ≤ fuel) :
    fenwickQueryStepsAux fuel m = fenwickQuerySteps m := by
  induction m using _root_.Nat.strong_induction_on generalizing fuel with
  | ind m ih =>
    rcases m with _ | k
    · cases fuel <;> rfl
    · obtain ⟨f, rfl⟩ := exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
      rw [fenwickQueryStepsAux, ite_eq_left (succ_pos k), fenwickQuerySteps,
        fenwickQueryStepsAux, ite_eq_left (succ_pos k)]; congr 1
      have hlt := fenwickPrev_lt (succ_pos k)
      exact (ih _ hlt f (by omega)).trans (ih _ hlt k (_root_.Nat.lt_succ_iff.mp hlt)).symm
private theorem fenwickQuerySteps_succ (m : ℕ) (hm0 : 0 < m) :
    fenwickQuerySteps m = fenwickQuerySteps (fenwickPrev m) + 1 := by
  obtain ⟨k, rfl⟩ := exists_eq_succ_of_ne_zero hm0.ne'
  rw [fenwickQuerySteps, fenwickQueryStepsAux, ite_eq_left hm0]; congr 1
  exact fenwickQueryStepsAux_eq_self k _ (_root_.Nat.lt_succ_iff.mp (fenwickPrev_lt hm0))
private theorem fenwickQuerySteps_two_mul (m : ℕ) :
    fenwickQuerySteps (2 * m) = fenwickQuerySteps m := by
  induction m using _root_.Nat.strong_induction_on with
  | ind m ih =>
    rcases _root_.Nat.eq_zero_or_pos m with rfl | hm; · rfl
    have hprev : fenwickPrev (2 * m) = 2 * fenwickPrev m := by
      rw [fenwickPrev_apply, fenwickPrev_apply, fenwickLowestBit_two_mul]; omega
    rw [fenwickQuerySteps_succ (2 * m) (by omega), hprev, ih _ (fenwickPrev_lt hm),
      ← fenwickQuerySteps_succ m hm]
/-- Logarithmic step count bound `Nat.fenwickQuerySteps m ≤ Nat.log2 m + 1`. -/
theorem fenwickQuerySteps_le_log2 (m : ℕ) : fenwickQuerySteps m ≤ log2 m + 1 := by
  induction m using _root_.Nat.strong_induction_on with
  | ind m ih =>
    rcases _root_.Nat.eq_zero_or_pos m with rfl | hm; · simp [fenwickQuerySteps_zero]
    obtain ⟨k, rfl | rfl⟩ := even_or_odd' m
    · have _hk : 0 < k := by omega
      have hlog : log2 k ≤ log2 (2 * k) := by
        rw [log2_eq_log_two, log2_eq_log_two]; exact log_mono_right (by omega)
      rw [fenwickQuerySteps_two_mul]
      exact le_trans (ih k (by omega)) (_root_.Nat.add_le_add_right hlog 1)
    · rcases _root_.Nat.eq_zero_or_pos k with rfl | hk; · decide
      rw [fenwickQuerySteps_succ (2 * k + 1) (by omega),
        show fenwickPrev (2 * k + 1) = 2 * k by
          rw [fenwickPrev_apply, fenwickLowestBit_two_mul_add_one]; omega,
        fenwickQuerySteps_two_mul]
      have hlog1 : log2 k + 1 ≤ log2 (2 * k) := by
        rw [log2_eq_log_two, log2_eq_log_two]; refine le_log_of_pow_le one_lt_two ?_
        have hle : 2 ^ log 2 k ≤ k := pow_log_le_self 2 hk.ne'; rw [_root_.pow_succ']; omega
      have hlog2 : log2 (2 * k) ≤ log2 (2 * k + 1) := by
        rw [log2_eq_log_two, log2_eq_log_two]; exact log_mono_right (by omega)
      have ihk := ih k (by omega); omega
/-- Fuel-driven step counter for Fenwick point updates starting at 1-based `p`. -/
@[expose] def fenwickUpdateStepsAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, p => if 0 < p ∧ p ≤ n then fenwickUpdateStepsAux n fuel (fenwickNext p) + 1 else 0
/-- Number of ancestor-update steps executed by `Vector.fenwickPointAdd` from 1-based `p`. -/
@[expose] def fenwickUpdateSteps (n p : ℕ) : ℕ := fenwickUpdateStepsAux n (n + 1 - p) p
/-- Logarithmic step count bound `Nat.fenwickUpdateSteps n p ≤ Nat.log2 n + 1` for `1 ≤ p ≤ n`. -/
theorem fenwickStepCount_le_log2 {n p : ℕ} (hp0 : 0 < p) (hpn : p ≤ n) :
    fenwickUpdateSteps n p ≤ log2 n + 1 := by
  suffices h : ∀ fuel p : ℕ, n + 1 - p ≤ fuel → 0 < p → p ≤ n →
      fenwickUpdateStepsAux n fuel p + padicValNat 2 p ≤ log2 n + 1 by
    have := h (n + 1 - p) p le_rfl hp0 hpn; rw [fenwickUpdateSteps]; omega
  intro fuel; induction fuel with
  | zero => intro p hfuel _ hpn; omega
  | succ fuel ih =>
    intro p hfuel hp0 hpn; rw [fenwickUpdateStepsAux, ite_eq_left ⟨hp0, hpn⟩]
    by_cases hnext : fenwickNext p ≤ n
    · have hlt := fenwickLt_next hp0; have hval := padicValNat_fenwickNext_gt hp0
      have ih1 := ih (fenwickNext p) (by omega) (lt_trans hp0 hlt) hnext; omega
    · have hzero : fenwickUpdateStepsAux n fuel (fenwickNext p) = 0 := by
        cases fuel with
        | zero => rfl
        | succ _ => rw [fenwickUpdateStepsAux, ite_eq_right (fun h ↦ hnext h.2)]
      have hpow := le_of_dvd hp0 ((two_dvd_iff_one_le_padicValNat hp0 _).mpr le_rfl)
      have hlog : padicValNat 2 p ≤ log2 n := by
        rw [log2_eq_log_two]; exact le_log_of_pow_le one_lt_two (le_trans hpow hpn)
      rw [hzero, _root_.zero_add]; omega
end Nat

namespace Vector

open _root_.Vector

/-- Build a 0-indexed Fenwick tree table from `v : Vector α n`. -/
@[expose] def fenwickBuild {α : Type*} [AddCommGroup α] {n : ℕ} (v : Vector α n) : Vector α n :=
  ofFn fun k : Fin n ↦ ∑ j : Fin n with Nat.fenwickPrev (k.1 + 1) ≤ j.1 ∧ j.1 ≤ k.1, v[j.1]
theorem fenwickBuild_def {α : Type*} [AddCommGroup α] {n : ℕ} (v : Vector α n) :
    fenwickBuild v = ofFn fun k : Fin n ↦
      ∑ j : Fin n with Nat.fenwickPrev (k.1 + 1) ≤ j.1 ∧ j.1 ≤ k.1, v[j.1] := rfl
@[simp, grind =] theorem fenwickBuild_apply {α : Type*} [AddCommGroup α] {n : ℕ}
    (v : Vector α n) (k : ℕ) (hk : k < n) :
    (fenwickBuild v)[k] = ∑ j : Fin n with Nat.fenwickPrev (k + 1) ≤ j.1 ∧ j.1 ≤ k, v[j.1] :=
  getElem_ofFn ..
@[simp, grind =] theorem fenwickBuild_zero {α : Type*} [AddCommGroup α] (n : ℕ) :
    fenwickBuild (0 : Vector α n) = 0 := by ext k hk; simp
@[simp, grind =] theorem fenwickBuild_add {α : Type*} [AddCommGroup α] {n : ℕ}
    (u v : Vector α n) : fenwickBuild (u + v) = fenwickBuild u + fenwickBuild v := by
  ext k hk; rw [vector_add_apply _ _ k hk, fenwickBuild_apply _ k hk, fenwickBuild_apply u k hk,
    fenwickBuild_apply v k hk, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ vector_add_apply u v j.1 j.2
/-- Structural fuel-driven ancestor-accumulation loop for Fenwick prefix sum queries. -/
@[expose] def fenwickPrefixQueryAux {α : Type*} [AddCommGroup α] {n : ℕ}
    (T : Vector α n) : ℕ → ℕ → α
  | 0, _ => 0
  | fuel + 1, m => if _hm : 0 < m then
      (if h : m - 1 < n then T[m - 1] else 0) +
        fenwickPrefixQueryAux T fuel (Nat.fenwickPrev m) else 0
private theorem fenwickPrefixQueryAux_eq_self {α : Type*} [AddCommGroup α] {n : ℕ}
    (T : Vector α n) (fuel m : ℕ) (hm : m ≤ fuel) :
    fenwickPrefixQueryAux T fuel m = fenwickPrefixQueryAux T m m := by
  induction m using Nat.strong_induction_on generalizing fuel with
  | ind m ih =>
    rcases m with _ | k
    · cases fuel <;> rfl
    · obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
      rw [fenwickPrefixQueryAux, dite_eq_left (Nat.succ_pos k),
        fenwickPrefixQueryAux, dite_eq_left (Nat.succ_pos k)]; congr 1
      have hlt := Nat.fenwickPrev_lt (Nat.succ_pos k)
      exact (ih _ hlt f (by omega)).trans (ih _ hlt k (Nat.lt_succ_iff.mp hlt)).symm
private theorem fenwickPrefixQueryAux_succ {α : Type*} [AddCommGroup α] {n : ℕ}
    (T : Vector α n) (m : ℕ) (hm0 : 0 < m) : fenwickPrefixQueryAux T m m =
      (if h : m - 1 < n then T[m - 1] else 0) +
        fenwickPrefixQueryAux T (Nat.fenwickPrev m) (Nat.fenwickPrev m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
  rw [fenwickPrefixQueryAux, dite_eq_left hm0]; congr 1
  exact fenwickPrefixQueryAux_eq_self T k (Nat.fenwickPrev (k + 1))
    (Nat.lt_succ_iff.mp (Nat.fenwickPrev_lt hm0))
/-- `O(log n)` Fenwick prefix-sum query computing the sum of the first `k` entries `0 ≤ j < k`. -/
@[expose] def fenwickPrefixQuery {α : Type*} [AddCommGroup α] {n : ℕ}
    (T : Vector α n) (k : ℕ) : α := fenwickPrefixQueryAux T (min k n) (min k n)
theorem fenwickPrefixQuery_def {α : Type*} [AddCommGroup α] {n : ℕ} (T : Vector α n) (k : ℕ) :
    fenwickPrefixQuery T k = fenwickPrefixQueryAux T (min k n) (min k n) := rfl
@[simp, grind =] theorem fenwickPrefixQuery_zero {α : Type*} [AddCommGroup α] {n : ℕ}
    (T : Vector α n) : fenwickPrefixQuery T 0 = 0 := rfl
private theorem fenwickBuild_prefixQueryAux_eq {α : Type*} [AddCommGroup α] {n : ℕ}
    (v : Vector α n) (m : ℕ) (hmn : m ≤ n) :
    fenwickPrefixQueryAux (fenwickBuild v) m m = ∑ j : Fin n with j.1 < m, v[j.1] := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp [fenwickPrefixQueryAux]
    · have hmn1 : m - 1 < n := by omega
      have hple := Nat.fenwickPrev_le m
      rw [fenwickPrefixQueryAux_succ (fenwickBuild v) m hm0, dite_eq_left hmn1,
        ih (Nat.fenwickPrev m) (Nat.fenwickPrev_lt hm0) (le_trans hple hmn),
        fenwickBuild_apply v (m - 1) hmn1, show m - 1 + 1 = m from by omega]
      have hdisj :
          Disjoint (Finset.univ.filter fun j : Fin n ↦ Nat.fenwickPrev m ≤ j.1 ∧ j.1 ≤ m - 1)
            (Finset.univ.filter fun j : Fin n ↦ j.1 < Nat.fenwickPrev m) := by
        rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_congr (by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        fun _ _ ↦ rfl
/-- Exact correctness of Fenwick prefix-sum queries on `Vector.fenwickBuild v` for all `k : ℕ`. -/
theorem fenwickBuild_prefixQuery_eq {α : Type*} [AddCommGroup α] {n : ℕ}
    (v : Vector α n) (k : ℕ) :
    fenwickPrefixQuery (fenwickBuild v) k = ∑ j : Fin n with j.1 < k, v[j.1] := by
  rw [fenwickPrefixQuery, fenwickBuild_prefixQueryAux_eq v (min k n) (Nat.min_le_right k n)]
  exact Finset.sum_congr (by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega) fun _ _ ↦ rfl
/-- Structural fuel-driven point-update propagation loop starting at 1-based `p`. -/
@[expose] def fenwickPointAddAux {α : Type*} [AddCommGroup α] {n : ℕ}
    (δ : α) : ℕ → Vector α n → ℕ → Vector α n
  | 0, T, _ => T
  | fuel + 1, T, p => if _hp : 0 < p ∧ p ≤ n then
      let T' := ofFn fun k : Fin n ↦ if k.1 + 1 = p then T[k.1] + δ else T[k.1]
      fenwickPointAddAux δ fuel T' (Nat.fenwickNext p) else T
/-- `O(log n)` Fenwick point update adding `δ` at 0-based index `i : Fin n`. -/
@[expose] def fenwickPointAdd {α : Type*} [AddCommGroup α] {n : ℕ}
    (T : Vector α n) (i : Fin n) (δ : α) : Vector α n :=
  fenwickPointAddAux δ (n + 1 - (i.1 + 1)) T (i.1 + 1)
theorem fenwickPointAdd_def {α : Type*} [AddCommGroup α] {n : ℕ} (T : Vector α n) (i : Fin n)
    (δ : α) : fenwickPointAdd T i δ = fenwickPointAddAux δ (n + 1 - (i.1 + 1)) T (i.1 + 1) := rfl
private theorem fenwickPointAddAux_apply {α : Type*} [AddCommGroup α] {n : ℕ}
    (δ : α) (fuel : ℕ) (T : Vector α n) (p : ℕ) (hp : 0 < p)
    (hfuel : n + 1 - p ≤ fuel) (k : ℕ) (hk : k < n) :
    (fenwickPointAddAux δ fuel T p)[k] =
      T[k] + @ite _ (∃ s : ℕ, Nat.iterate Nat.fenwickNext s p = k + 1)
        (Classical.propDecidable _) δ 0 := by
  classical
  induction fuel generalizing T p with
  | zero =>
    rw [fenwickPointAddAux, ite_eq_right (by
      rintro ⟨s, hs⟩; have := Nat.iterate_fenwickNext_ge p s; omega), _root_.add_zero]
  | succ fuel ih =>
    rw [fenwickPointAddAux]; by_cases hle : p ≤ n
    · have hlt := Nat.fenwickLt_next hp
      rw [dite_eq_left ⟨hp, hle⟩, ih _ (Nat.fenwickNext p) (lt_trans hp hlt) (by omega),
        getElem_ofFn]
      by_cases heq : k + 1 = p
      · have hnot : ¬ (∃ s : ℕ, Nat.iterate Nat.fenwickNext s (Nat.fenwickNext p) = k + 1) := by
          rintro ⟨s, hs⟩; have := Nat.iterate_fenwickNext_ge (Nat.fenwickNext p) s; omega
        rw [ite_eq_left heq, ite_eq_right hnot, ite_eq_left ⟨0, heq.symm⟩, _root_.add_zero]
      · have hex : (∃ s : ℕ, Nat.iterate Nat.fenwickNext s (Nat.fenwickNext p) = k + 1) ↔
            (∃ s : ℕ, Nat.iterate Nat.fenwickNext s p = k + 1) := by
          refine ⟨fun ⟨s, hs⟩ ↦ ⟨s + 1, by simpa [Function.iterate_succ_apply] using hs⟩, ?_⟩
          rintro ⟨s, hs⟩; cases s with | zero => exact absurd hs.symm heq | succ s => exact ⟨s, by
            simpa [Function.iterate_succ_apply] using hs⟩
        rw [ite_eq_right heq]; by_cases h1 :
          ∃ s : ℕ, Nat.iterate Nat.fenwickNext s (Nat.fenwickNext p) = k + 1
        · rw [ite_eq_left h1, ite_eq_left (hex.mp h1)]
        · rw [ite_eq_right h1, ite_eq_right (mt hex.mpr h1)]
    · rw [dite_eq_right (fun h : 0 < p ∧ p ≤ n ↦ hle h.2), ite_eq_right (by
        rintro ⟨s, hs⟩; have := Nat.iterate_fenwickNext_ge p s; omega), _root_.add_zero]
private theorem sum_filter_ite_eq {α : Type*} [AddCommGroup α] {n : ℕ}
    (P : Fin n → Prop) [DecidablePred P] (i : Fin n) (δ : α) :
    (∑ j : Fin n with P j, if j = i then δ else 0) = if P i then δ else 0 := by
  classical
  rw [← Finset.sum_filter]; by_cases hi : P i
  · rw [show ((Finset.univ.filter P).filter fun j ↦ j = i) = {i} by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hi, h⟩⟩, Finset.sum_singleton, ite_eq_left hi]
  · rw [show ((Finset.univ.filter P).filter fun j ↦ j = i) = ∅ by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; rintro ⟨hj, rfl⟩; exact hi hj, Finset.sum_empty, ite_eq_right hi]
private theorem sum_filter_set_add {α : Type*} [AddCommGroup α] {n : ℕ} (P : Fin n → Prop)
    [DecidablePred P] (v : Vector α n) (i : Fin n) (δ : α) :
    (∑ j : Fin n with P j, (v.set i.1 (v[i.1] + δ))[j.1]) =
      (∑ j : Fin n with P j, v[j.1]) + if P i then δ else 0 := by
  classical
  rw [show (∑ j : Fin n with P j, (v.set i.1 (v[i.1] + δ))[j.1]) =
      ∑ j : Fin n with P j, (v[j.1] + if j = i then δ else 0) from
    Finset.sum_congr rfl fun j _ ↦ by
      rw [getElem_set]; by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
      · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        rw [ite_eq_right hij', ite_eq_right (fun h ↦ hij h.symm), _root_.add_zero],
    Finset.sum_add_distrib, sum_filter_ite_eq P i δ]
/-- Point update on a built Fenwick tree commutes with `Vector.fenwickBuild` (via `Vector.set`). -/
theorem fenwickPointAdd_build {α : Type*} [AddCommGroup α] {n : ℕ}
    (v : Vector α n) (i : Fin n) (δ : α) :
    fenwickPointAdd (fenwickBuild v) i δ = fenwickBuild (v.set i.1 (v[i.1] + δ)) := by
  classical
  ext k hk
  rw [fenwickPointAdd, fenwickPointAddAux_apply δ _ _ (i.1 + 1) (Nat.succ_pos i.1) le_rfl k hk,
    fenwickBuild_apply v k hk, fenwickBuild_apply _ k hk,
    sum_filter_set_add (fun j : Fin n ↦ Nat.fenwickPrev (k + 1) ≤ j.1 ∧ j.1 ≤ k) v i δ]
  have hex_iff : (∃ s : ℕ, Nat.iterate Nat.fenwickNext s (i.1 + 1) = k + 1) ↔
      (Nat.fenwickPrev (k + 1) ≤ i.1 ∧ i.1 ≤ k) := by
    rw [Nat.exists_iterate_fenwickNext_iff (Nat.succ_pos i.1) (Nat.succ_pos k)]
    have := Nat.fenwickPrev_lt (Nat.succ_pos k)
    change Nat.fenwickPrev (k + 1) < i.1 + 1 ∧ i.1 + 1 ≤ k + 1 ↔ _; omega
  congr 1; by_cases hi : Nat.fenwickPrev (k + 1) ≤ i.1 ∧ i.1 ≤ k
  · rw [ite_eq_left hi, ite_eq_left (hex_iff.mpr hi)]
  · rw [ite_eq_right hi, ite_eq_right (mt hex_iff.mp hi)]
/-- Explicit inverse reconstruction recovering the underlying array from any Fenwick table `T`. -/
@[expose] def fenwickInverse {α : Type*} [AddCommGroup α] {n : ℕ} (T : Vector α n) : Vector α n :=
  ofFn fun k : Fin n ↦ fenwickPrefixQuery T (k.1 + 1) - fenwickPrefixQuery T k.1
theorem fenwickInverse_def {α : Type*} [AddCommGroup α] {n : ℕ} (T : Vector α n) :
    fenwickInverse T = ofFn fun k : Fin n ↦
      fenwickPrefixQuery T (k.1 + 1) - fenwickPrefixQuery T k.1 := rfl
@[simp, grind =] theorem fenwickInverse_apply {α : Type*} [AddCommGroup α] {n : ℕ}
    (T : Vector α n) (k : ℕ) (hk : k < n) :
    (fenwickInverse T)[k] = fenwickPrefixQuery T (k + 1) - fenwickPrefixQuery T k :=
  getElem_ofFn ..
/-- `Vector.fenwickInverse` is a left inverse to `Vector.fenwickBuild`. -/
theorem fenwickInverse_build {α : Type*} [AddCommGroup α] {n : ℕ} (v : Vector α n) :
    fenwickInverse (fenwickBuild v) = v := by
  ext k hk; rw [fenwickInverse_apply (fenwickBuild v) k hk,
    fenwickBuild_prefixQuery_eq v (k + 1), fenwickBuild_prefixQuery_eq v k,
    show (Finset.univ.filter fun j : Fin n ↦ j.1 < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun j : Fin n ↦ j.1 < k) by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega, Finset.sum_insert (by simp)]; abel
private theorem sum_filter_Ico_telescope {α : Type*} [AddCommGroup α] {n : ℕ}
    (f : ℕ → α) (a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
    (∑ j : Fin n with a ≤ j.1 ∧ j.1 < b, (f (j.1 + 1) - f j.1)) = f b - f a := by
  induction b with
  | zero => obtain rfl : a = 0 := (by omega); simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hab'
    · rw [show (Finset.univ.filter fun j : Fin n ↦ b + 1 ≤ j.1 ∧ j.1 < b + 1) = ∅ by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega, Finset.sum_empty, _root_.sub_self]
    · have hbn' : b < n := hbn
      rw [show (Finset.univ.filter fun j : Fin n ↦ a ≤ j.1 ∧ j.1 < b + 1) =
          insert ⟨b, hbn'⟩ (Finset.univ.filter fun j : Fin n ↦ a ≤ j.1 ∧ j.1 < b) by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega, Finset.sum_insert (by simp),
        ih (Nat.le_of_lt_succ hab') (Nat.le_of_succ_le hbn)]; abel
/-- `Vector.fenwickInverse` is a right inverse to `Vector.fenwickBuild`. -/
theorem fenwickBuild_inverse {α : Type*} [AddCommGroup α] {n : ℕ} (T : Vector α n) :
    fenwickBuild (fenwickInverse T) = T := by
  ext k hk; rw [fenwickBuild_apply (fenwickInverse T) k hk]
  have hcongr : (∑ j : Fin n with Nat.fenwickPrev (k + 1) ≤ j.1 ∧ j.1 ≤ k,
        (fenwickInverse T)[j.1]) = ∑ j : Fin n with Nat.fenwickPrev (k + 1) ≤ j.1 ∧ j.1 < k + 1,
        (fenwickPrefixQueryAux T (j.1 + 1) (j.1 + 1) - fenwickPrefixQueryAux T j.1 j.1) := by
    refine Finset.sum_congr (by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega) fun j _ ↦ ?_
    rw [fenwickInverse_apply T j.1 j.2, fenwickPrefixQuery_def, fenwickPrefixQuery_def,
      Nat.min_eq_left (Nat.succ_le_of_lt j.2), Nat.min_eq_left j.2.le]
  rw [hcongr, sum_filter_Ico_telescope (fun m ↦ fenwickPrefixQueryAux T m m)
    (Nat.fenwickPrev (k + 1)) (k + 1) (Nat.fenwickPrev_le (k + 1)) hk,
    fenwickPrefixQueryAux_succ T (k + 1) (Nat.succ_pos k),
    dite_eq_left (by omega : k + 1 - 1 < n)]; simp only [Nat.add_sub_cancel]; abel
/-- Exact additive group isomorphism between `Vector α n` and Fenwick tree tables. -/
@[expose] def fenwickEquiv {α : Type*} [AddCommGroup α] {n : ℕ} : Vector α n ≃+ Vector α n where
  toFun := fenwickBuild; invFun := fenwickInverse
  left_inv := fenwickInverse_build; right_inv := fenwickBuild_inverse; map_add' := fenwickBuild_add
theorem fenwickEquiv_def {α : Type*} [AddCommGroup α] {n : ℕ} :
    (fenwickEquiv : Vector α n ≃+ Vector α n) =
      { toFun := fenwickBuild, invFun := fenwickInverse, left_inv := fenwickInverse_build,
        right_inv := fenwickBuild_inverse, map_add' := fenwickBuild_add } := rfl
@[simp, grind =] theorem fenwickEquiv_apply {α : Type*} [AddCommGroup α] {n : ℕ}
    (v : Vector α n) : fenwickEquiv v = fenwickBuild v := rfl
@[simp, grind =] theorem fenwickEquiv_symm_apply {α : Type*} [AddCommGroup α] {n : ℕ}
    (T : Vector α n) : fenwickEquiv.symm T = fenwickInverse T := rfl
/-- Exact point-update / prefix-sum query theorem for arbitrary Fenwick trees `T : Vector α n`. -/
theorem fenwickTree_pointUpdate_prefixSum_eq {α : Type*} [AddCommGroup α] {n : ℕ}
    (T : Vector α n) (i : Fin n) (δ : α) (k : ℕ) :
    fenwickPrefixQuery (fenwickPointAdd T i δ) k =
      fenwickPrefixQuery T k + if i.1 < k then δ else 0 := by
  obtain ⟨v, rfl⟩ := fenwickEquiv.surjective T
  change fenwickPrefixQuery (fenwickPointAdd (fenwickBuild v) i δ) k =
    fenwickPrefixQuery (fenwickBuild v) k + if i.1 < k then δ else 0
  rw [fenwickPointAdd_build, fenwickBuild_prefixQuery_eq, fenwickBuild_prefixQuery_eq,
    sum_filter_set_add (fun j : Fin n ↦ j.1 < k) v i δ]
end Vector

end FenwickTree

section DifferenceAndCirculant

namespace Vector

open _root_.Vector

/-- Discrete forward difference operator on `Vector α n`:
`Δv[0] = v[0]`, `Δv[i + 1] = v[i + 1] - v[i]`. -/
@[expose] def difference {α : Type*} [Sub α] {n : ℕ} (v : Vector α n) : Vector α n :=
  ofFn fun i : Fin n ↦ match i with
    | ⟨0, _⟩ => v[0] | ⟨k + 1, hk⟩ => v[k + 1] - v[k]'(Nat.lt_of_succ_lt hk)
theorem difference_def {α : Type*} [Sub α] {n : ℕ} (v : Vector α n) : difference v = ofFn fun
    i : Fin n ↦ match i with
      | ⟨0, _⟩ => v[0] | ⟨k + 1, hk⟩ => v[k + 1] - v[k]'(Nat.lt_of_succ_lt hk) := rfl
@[simp, grind =] theorem difference_zero {α : Type*} [Sub α] {n : ℕ} (v : Vector α (n + 1)) :
    (difference v)[0] = v[0] := getElem_ofFn ..
@[simp, grind =] theorem difference_succ {α : Type*} [Sub α] {n : ℕ} (v : Vector α (n + 1))
    (k : Fin n) : (difference v)[k.1 + 1] = v[k.1 + 1] - v[k.1] := getElem_ofFn ..
/-- Discrete forward difference is a left inverse to `Vector.prefixSum`. -/
theorem difference_prefixSum {α : Type*} [AddCommGroup α] {n : ℕ} (v : Vector α n) :
    difference (prefixSum v) = v := by
  rcases n with _ | n; · ext i hi; omega
  ext i hi; rcases i with _ | i
  · rw [difference_zero, prefixSum_zero]
  · have hi' : i < n := Nat.succ_lt_succ_iff.mp hi
    rw [difference_succ _ ⟨i, hi'⟩, prefixSum_succ v ⟨i, hi'⟩]; abel
/-- `Vector.prefixSum` is a left inverse to discrete forward difference. -/
theorem prefixSum_difference {α : Type*} [AddCommGroup α] {n : ℕ} (v : Vector α n) :
    prefixSum (difference v) = v := by
  rcases n with _ | n; · ext i hi; omega
  ext i hi; induction i with
  | zero => rw [prefixSum_zero, difference_zero]
  | succ i ih =>
    have hi' : i < n := Nat.succ_lt_succ_iff.mp hi
    rw [prefixSum_succ _ ⟨i, hi'⟩, ih (Nat.lt_succ_of_lt hi'), difference_succ v ⟨i, hi'⟩]; abel
/-- Exact additive group isomorphism between `Vector α n` and its discrete difference table. -/
@[expose] def differencePrefixEquiv {α : Type*} [AddCommGroup α] {n : ℕ} :
    Vector α n ≃+ Vector α n where
  toFun := difference; invFun := prefixSum
  left_inv := prefixSum_difference; right_inv := difference_prefixSum
  map_add' u v := by
    rcases n with _ | n; · ext i hi; omega
    ext i hi; rcases i with _ | i
    · simp
    · have hi' : i < n := Nat.succ_lt_succ_iff.mp hi
      rw [vector_add_apply _ _ (i + 1) hi, difference_succ _ ⟨i, hi'⟩,
        difference_succ u ⟨i, hi'⟩, difference_succ v ⟨i, hi'⟩,
        vector_add_apply u v (i + 1) hi, vector_add_apply u v i (Nat.lt_succ_of_lt hi')]; abel
theorem differencePrefixEquiv_def {α : Type*} [AddCommGroup α] {n : ℕ} :
    (differencePrefixEquiv : Vector α n ≃+ Vector α n) =
      { toFun := difference, invFun := prefixSum, left_inv := prefixSum_difference,
        right_inv := difference_prefixSum, map_add' := differencePrefixEquiv.map_add' } := rfl
@[simp, grind =] theorem differencePrefixEquiv_apply {α : Type*} [AddCommGroup α] {n : ℕ}
    (v : Vector α n) : differencePrefixEquiv v = difference v := rfl
@[simp, grind =] theorem differencePrefixEquiv_symm_apply {α : Type*} [AddCommGroup α] {n : ℕ}
    (v : Vector α n) : differencePrefixEquiv.symm v = prefixSum v := rfl
/-- Exact `R`-linear isomorphism between `Vector M n` and its discrete difference table. -/
@[expose] def differencePrefixLinearEquiv {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {n : ℕ} : Vector M n ≃ₗ[R] Vector M n where
  toAddEquiv := differencePrefixEquiv
  map_smul' r v := by
    rcases n with _ | n; · ext i hi; omega
    ext i hi; rcases i with _ | i
    · simp
    · have hi' : i < n := Nat.succ_lt_succ_iff.mp hi
      change (differencePrefixEquiv (r • v))[i + 1] =
        ((RingHom.id R r) • differencePrefixEquiv v)[i + 1]
      rw [differencePrefixEquiv_apply, differencePrefixEquiv_apply, RingHom.id_apply,
        vector_smul_apply r _ (i + 1) hi, difference_succ (r • v) ⟨i, hi'⟩,
        difference_succ v ⟨i, hi'⟩, vector_smul_apply r v (i + 1) hi,
        vector_smul_apply r v i (Nat.lt_succ_of_lt hi'), smul_sub]
private theorem emod_toNat_lt {n : ℕ} (hn : 0 < n) (z : ℤ) : ((z % (n : ℤ)).toNat) < n := by
  have h1 := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hn.ne')
  have h2 := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hn); omega
/-- Cyclic shift of `v : Vector α n` by integer offset `k : ℤ`:
`(cyclicShift k v)[i] = v[(i - k) mod n]`. -/
@[expose] def cyclicShift {α : Type*} {n : ℕ} (k : ℤ) (v : Vector α n) : Vector α n :=
  ofFn fun i : Fin n ↦ v[(((i.1 : ℤ) - k) % (n : ℤ)).toNat]'(by
    have h1 := Int.emod_nonneg ((i.1 : ℤ) - k) (Int.natCast_ne_zero.mpr i.pos.ne')
    have h2 := Int.emod_lt_of_pos ((i.1 : ℤ) - k) (Int.natCast_pos.mpr i.pos); omega)
theorem cyclicShift_def {α : Type*} {n : ℕ} (k : ℤ) (v : Vector α n) :
    cyclicShift k v = ofFn fun i : Fin n ↦
      v[(((i.1 : ℤ) - k) % (n : ℤ)).toNat]'(by
        have h1 := Int.emod_nonneg ((i.1 : ℤ) - k) (Int.natCast_ne_zero.mpr i.pos.ne')
        have h2 := Int.emod_lt_of_pos ((i.1 : ℤ) - k) (Int.natCast_pos.mpr i.pos); omega) := rfl
@[simp, grind =] theorem cyclicShift_apply {α : Type*} {n : ℕ} (k : ℤ) (v : Vector α n)
    (i : ℕ) (hi : i < n) : (cyclicShift k v)[i] =
      v[(((i : ℤ) - k) % (n : ℤ)).toNat]'(by
        have hn : 0 < n := Nat.zero_lt_of_lt hi
        have h1 := Int.emod_nonneg ((i : ℤ) - k) (Int.natCast_ne_zero.mpr hn.ne')
        have h2 := Int.emod_lt_of_pos ((i : ℤ) - k) (Int.natCast_pos.mpr hn); omega) :=
  getElem_ofFn ..
@[simp, grind =] theorem cyclicShift_zero {α : Type*} {n : ℕ} (v : Vector α n) :
    cyclicShift 0 v = v := by
  ext i hi; rw [cyclicShift_apply 0 v i hi]; congr 1
  rw [sub_zero, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
/-- Group action law: shifting by `a + b` composes shifts by `a` and `b`. -/
theorem cyclicShift_add {α : Type*} {n : ℕ} (a b : ℤ) (v : Vector α n) :
    cyclicShift (a + b) v = cyclicShift a (cyclicShift b v) := by
  ext i hi; rw [cyclicShift_apply (a + b) v i hi,
    cyclicShift_apply a (cyclicShift b v) i hi, cyclicShift_apply b v _ _]
  congr 1; have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  rw [show ((((((i : ℤ) - a) % (n : ℤ)).toNat : ℤ) - b) % (n : ℤ)) = ((i : ℤ) - (a + b)) % (n : ℤ)
    by rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hn.ne')),
      Int.emod_sub_emod]; congr 1; ring]
/-- Cyclic circulant convolution `(circulantConv u v)[i] = ∑ j : Fin n, u[j] * v[i - j]`. -/
@[expose] def circulantConv {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    (u v : Vector R n) : Vector R n := ofFn fun i : Fin n ↦ ∑ j : Fin n, u[j.1] * v[(i - j).1]
theorem circulantConv_def {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    (u v : Vector R n) : circulantConv u v =
      ofFn fun i : Fin n ↦ ∑ j : Fin n, u[j.1] * v[(i - j).1] := rfl
@[simp, grind =] theorem circulantConv_apply {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    (u v : Vector R n) (i : Fin n) :
    (circulantConv u v)[i.1] = ∑ j : Fin n, u[j.1] * v[(i - j).1] := by simp [circulantConv]
/-- Multiplicative identity vector `(1, 0, ..., 0)` for circulant convolution. -/
@[expose] def circulantOne (R : Type*) [Zero R] [One R] (n : ℕ) : Vector R n :=
  ofFn fun i : Fin n ↦ if i.1 = 0 then 1 else 0
theorem circulantOne_def (R : Type*) [Zero R] [One R] (n : ℕ) :
    circulantOne R n = ofFn fun i : Fin n ↦ if i.1 = 0 then 1 else 0 := rfl
@[simp, grind =] theorem circulantOne_apply (R : Type*) [Zero R] [One R] (n : ℕ) (i : Fin n) :
    (circulantOne R n)[i.1] = if i.1 = 0 then 1 else 0 := by simp [circulantOne]
end Vector

namespace Matrix

open _root_.Matrix

private theorem fin_sub_sub_cancel {n : ℕ} (a b : Fin n) : a - (a - b) = b := by
  cases n with | zero => exact Fin.elim0 a | succ n => exact sub_sub_cancel a b
private theorem fin_sub_right_comm {n : ℕ} (a b c : Fin n) : a - b - c = a - c - b := by
  cases n with | zero => exact Fin.elim0 a | succ n => exact sub_right_comm a b c
/-- Compatibility of `PaperLib.Vector.circulantConv` with `Matrix.circulant` multiplication. -/
theorem circulant_circulantConv {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    (u v : Vector R n) :
    circulant (Vector.equivFin (Vector.circulantConv u v)) =
      circulant (Vector.equivFin u) * circulant (Vector.equivFin v) := by
  ext i j
  rw [circulant_apply, Vector.equivFin_apply, Vector.circulantConv_apply, _root_.Matrix.mul_apply]
  refine Finset.sum_bij (fun k _ ↦ i - k) (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ hab ↦ by
      have h := congrArg (i - ·) hab; rwa [fin_sub_sub_cancel, fin_sub_sub_cancel] at h)
    (fun b _ ↦ ⟨i - b, Finset.mem_univ _, fin_sub_sub_cancel i b⟩) fun k _ ↦ ?_
  rw [circulant_apply, circulant_apply, Vector.equivFin_apply, Vector.equivFin_apply,
    fin_sub_sub_cancel i k]; congr 3; exact fin_sub_right_comm i j k
end Matrix

namespace Vector

open _root_.Vector

/-- Associativity of circulant convolution on `Vector R n`. -/
theorem circulantConv_assoc {R : Type*} [Semiring R] {n : ℕ} (u v w : Vector R n) :
    circulantConv (circulantConv u v) w = circulantConv u (circulantConv v w) := by
  apply equivFin.injective; apply _root_.Matrix.Fin.circulant_injective; dsimp only
  rw [Matrix.circulant_circulantConv, Matrix.circulant_circulantConv,
    Matrix.circulant_circulantConv, Matrix.circulant_circulantConv, _root_.mul_assoc]
/-- Commutativity of circulant convolution over any commutative semiring. -/
theorem circulantConv_comm {R : Type*} [CommSemiring R] {n : ℕ} (u v : Vector R n) :
    circulantConv u v = circulantConv v u := by
  apply equivFin.injective; apply _root_.Matrix.Fin.circulant_injective; dsimp only
  rw [Matrix.circulant_circulantConv, Matrix.circulant_circulantConv,
    _root_.Matrix.Fin.circulant_mul_comm]
private theorem matrix_circulant_circulantOne (R : Type*) [Semiring R] (n : ℕ) :
    _root_.Matrix.circulant (equivFin (circulantOne R n)) = 1 := by
  convert _root_.Matrix.Fin.circulant_ite R n using 2; ext i; simp [circulantOne_apply]
/-- Left unitality of `PaperLib.Vector.circulantOne R n` for circulant convolution. -/
theorem circulantConv_one_left {R : Type*} [Semiring R] {n : ℕ} (v : Vector R n) :
    circulantConv (circulantOne R n) v = v := by
  apply equivFin.injective; apply _root_.Matrix.Fin.circulant_injective; dsimp only
  rw [Matrix.circulant_circulantConv, matrix_circulant_circulantOne, _root_.one_mul]
/-- Right unitality of `PaperLib.Vector.circulantOne R n` for circulant convolution. -/
theorem circulantConv_one_right {R : Type*} [Semiring R] {n : ℕ} (v : Vector R n) :
    circulantConv v (circulantOne R n) = v := by
  apply equivFin.injective; apply _root_.Matrix.Fin.circulant_injective; dsimp only
  rw [Matrix.circulant_circulantConv, matrix_circulant_circulantOne, _root_.mul_one]
/-- Left distributivity of circulant convolution over vector addition. -/
theorem circulantConv_add_left {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    (u v w : Vector R n) : circulantConv (u + v) w = circulantConv u w + circulantConv v w := by
  ext i hi; rw [vector_add_apply _ _ i hi]
  change (circulantConv (u + v) w)[(⟨i, hi⟩ : Fin n).1] =
    (circulantConv u w)[(⟨i, hi⟩ : Fin n).1] + (circulantConv v w)[(⟨i, hi⟩ : Fin n).1]
  rw [circulantConv_apply, circulantConv_apply, circulantConv_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [vector_add_apply u v j.1 j.2, add_mul]
private theorem fin_sub_val_eq_emod {n : ℕ} (a b : Fin n) :
    ((a - b).1 : ℤ) = ((a.1 : ℤ) - b.1) % (n : ℤ) := by
  have _hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le a.1) a.2
  rw [Fin.val_sub]; have h1 : (n - b.1 + a.1 : ℕ) = (n : ℤ) + ((a.1 : ℤ) - b.1) := by omega
  change (((n - b.1 + a.1 : ℕ) % n : ℕ) : ℤ) = ((a.1 : ℤ) - b.1) % n
  rw [Int.natCast_emod, h1, Int.add_emod, Int.emod_self, _root_.zero_add, Int.emod_emod]
/-- Cyclic shift equivariance of circulant convolution. -/
theorem circulantConv_cyclicShift_left {R : Type*} [NonUnitalNonAssocSemiring R] {n : ℕ}
    (k : ℤ) (u v : Vector R n) :
    circulantConv (cyclicShift k u) v = cyclicShift k (circulantConv u v) := by
  ext i hi; have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  set idx : Fin n := ⟨i, hi⟩
  set shiftIdx : Fin n := ⟨(((idx.1 : ℤ) - k) % (n : ℤ)).toNat, emod_toNat_lt hn _⟩
  change (circulantConv (cyclicShift k u) v)[idx.1] = (cyclicShift k (circulantConv u v))[idx.1]
  rw [circulantConv_apply, cyclicShift_apply k (circulantConv u v) idx.1 idx.2]
  change ∑ j : Fin n, (cyclicShift k u)[j.1] * v[(idx - j).1] = (circulantConv u v)[shiftIdx.1]
  rw [circulantConv_apply]
  refine Finset.sum_bij (fun j _ ↦ ⟨(((j.1 : ℤ) - k) % (n : ℤ)).toNat, emod_toNat_lt hn _⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun a _ b _ hab ↦ ?_)
    (fun b _ ↦ ⟨⟨(((b.1 : ℤ) + k) % (n : ℤ)).toNat, emod_toNat_lt hn _⟩, Finset.mem_univ _, ?_⟩)
    fun j _ ↦ ?_
  · have ha1 := Fin.mk.inj hab
    have hnn := Int.emod_nonneg ((a.1 : ℤ) - k) (Int.natCast_ne_zero.mpr hn.ne')
    have hnnb := Int.emod_nonneg ((b.1 : ℤ) - k) (Int.natCast_ne_zero.mpr hn.ne')
    have hab_mod : ((a.1 : ℤ) - (b.1 : ℤ)) % (n : ℤ) = 0 := by
      rw [show ((a.1 : ℤ) - (b.1 : ℤ)) = ((a.1 : ℤ) - k) - ((b.1 : ℤ) - k) by ring,
        Int.sub_emod, show ((a.1 : ℤ) - k) % (n : ℤ) = ((b.1 : ℤ) - k) % (n : ℤ) by omega,
        sub_self, Int.zero_emod]
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hab_mod
    have hq0 : q = 0 := by
      by_contra hne; rcases Int.lt_trichotomy q 0 with _ | rfl | _
      · have : (n : ℤ) * q ≤ -(n : ℤ) := by nlinarith
        omega
      · exact hne rfl
      · have : (n : ℤ) ≤ (n : ℤ) * q := by nlinarith
        omega
    subst hq0; simp at hq; exact Fin.ext (by omega)
  · ext; change ((((((b.1 : ℤ) + k) % (n : ℤ)).toNat : ℤ) - k) % (n : ℤ)).toNat = b.1
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hn.ne')),
      Int.emod_sub_emod, add_sub_cancel_right, Int.emod_eq_of_lt (by omega) (by omega),
      Int.toNat_natCast]
  · rw [cyclicShift_apply k u j.1 j.2]; congr 2; apply Int.natCast_inj.mp
    rw [fin_sub_val_eq_emod, fin_sub_val_eq_emod,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hn.ne')),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hn.ne')), ← Int.sub_emod]
    congr 1; ring
end Vector
end DifferenceAndCirculant

section ConcreteWitnesses
namespace Vector
/-- Concrete witness on `Vector ℤ 4` verifying Blelloch, Fenwick, difference, & circulant laws. -/
private theorem blelloch_fenwick_circulant_witness_fin4 :
    let v : Vector ℤ 4 := #v[3, -1, 4, 2]; let u : Vector ℤ 4 := #v[1, 2, 0, -1]
    blellochSum v = #v[0, 3, 2, 6] ∧ fenwickPrefixQuery (fenwickBuild v) 3 = 6 ∧
      fenwickPrefixQuery (fenwickPointAdd (fenwickBuild v) (1 : Fin 4) 5) 3 = 11 ∧
      differencePrefixEquiv (prefixSum v) = v ∧
      circulantConv u v = #v[8, 1, 0, 7] ∧ circulantConv v (circulantOne ℤ 4) = v := by decide
/-- Concrete witness on `Vector ℤ 8` verifying Blelloch, Fenwick, and logarithmic step bounds. -/
private theorem blelloch_fenwick_witness_fin8 :
    let v : Vector ℤ 8 := #v[2, 5, -3, 7, 1, -4, 6, 3]
    blellochSum v = exclusiveSum v ∧ fenwickPrefixQuery (fenwickBuild v) 6 = 8 ∧
      fenwickPrefixQuery (fenwickPointAdd (fenwickBuild v) (2 : Fin 8) 10) 6 = 18 ∧
      Nat.fenwickUpdateSteps 8 3 ≤ _root_.Nat.log2 8 + 1 ∧
      Nat.fenwickQuerySteps 6 ≤ _root_.Nat.log2 6 + 1 := by
  refine ⟨blellochSum_eq_exclusiveSum _, ?_, ?_,
    Nat.fenwickStepCount_le_log2 (by decide) (by decide), Nat.fenwickQuerySteps_le_log2 6⟩ <;>
    decide
end Vector
end ConcreteWitnesses

end PaperLib
