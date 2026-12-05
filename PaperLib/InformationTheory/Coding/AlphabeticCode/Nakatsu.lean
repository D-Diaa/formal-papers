module

public import PaperLib.InformationTheory.Coding.AlphabeticCode.Basic
public import PaperLib.InformationTheory.Coding.DirectAccess.BinaryWord

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Nakatsu's Cumulative Sum, Nakatsu–Yeung Characterization, and Non-Dyadic Bounds

Binary truncation (`dyadicTruncQ`, `dyadicTrunc`), Nakatsu's cumulative sum (`nakatsuSumStep`,
`nakatsuSum`, `nakatsuSumList`), dyadic word values (`dyadicWordValQ`, `dyadicStart`) and dyadic
interval separation (`isOrderPreservingCode_iff_dyadicWordValQ_sep`), the Nakatsu–Yeung
characterization of realizable alphabetic length profiles (`nakatsuCodeword`,
`exists_isOrderPreservingCode_length_eq_iff`, `nakatsuSum_yeungLengths_lt_one`), alternating-list
bounds (`altLengths`, `nakatsuSum_alternating_le`), dyadic probability mass functions
(`IsDyadicPMF`), the Bruno–De Prisco–De Santis–Vaccaro non-dyadic alphabetic expected-length upper
bound (`exists_isOrderPreservingCode_nonDyadic_bound`), and numerical sharpness benchmarks,
all inside `namespace PaperLib.InformationTheory`.

## Main declarations

- `PaperLib.InformationTheory.dyadicTruncQ`, `dyadicTrunc`, `nakatsuSumStep`, `nakatsuSum`,
  `nakatsuSumList`, `nakatsuSumList_eq_nakatsuSum`.
- `PaperLib.InformationTheory.dyadicWordValQ`, `dyadicWordVal`,
  `isOrderPreservingCode_iff_dyadicWordValQ_sep`, `isOrderPreservingCode_iff_dyadicStart_sep`,
  `isOrderPreservingCode_iff_dyadicWordValQ_sep_of_linearOrder`,
  `isOrderPreservingCode_iff_dyadicStart_sep_of_linearOrder`.
- `PaperLib.Nat.binWord`, `nakatsuCodeword`,
  `isOrderPreservingCode_nakatsuCodeword`, `exists_isOrderPreservingCode_length_eq_iff`,
  `exists_isOrderPreservingCode_length_eq_iff_of_linearOrder`, `yeungLengths`,
  `nakatsuSum_yeungLengths_lt_one`.
- `PaperLib.InformationTheory.altLengths`, `nakatsuSum_alternating_le`, `IsDyadicPMF`,
  `isDyadicPMF_fin_one`, `not_isDyadicPMF_iff`,
  `sum_one_div_pow_ceil_lt_one_of_not_isDyadicPMF`, `forall_exists_pos_pow_half_iff`,
  `exists_isOrderPreservingCode_nonDyadic_bound`.
- `PaperLib.InformationTheory.nakatsuSum_four_two_three_three`,
  `not_exists_isOrderPreservingCode_two_one_two`.

## References

- T. C. Hu and A. C. Tucker, *Optimal computer search trees and variable-length alphabetical
  codes*, SIAM J. Appl. Math. 21 (1971), 514–532 (DOI: 10.1137/0121057).
- R. Bruno, R. De Prisco, A. De Santis, and U. Vaccaro, *Bounds and algorithms for alphabetic
  codes and binary search trees*, IEEE Trans. Inform. Theory (2024),
  DOI: 10.1109/tit.2024.3428699.
-/

open scoped BigOperators ENNReal
public section
namespace PaperLib.InformationTheory
open _root_.InformationTheory

/-! ### Binary truncation and Nakatsu's cumulative sum -/

section TruncationAndNakatsuSum
/-- Rational `i`-bit binary truncation $\lfloor 2^i x \rfloor / 2^i$. -/
@[expose] def dyadicTruncQ (i : ℕ) (x : ℚ) : ℚ := ((⌊(2 : ℚ) ^ i * x⌋ : ℤ) : ℚ) / (2 : ℚ) ^ i

lemma dyadicTruncQ_def (i : ℕ) (x : ℚ) :
    dyadicTruncQ i x = ((⌊(2 : ℚ) ^ i * x⌋ : ℤ) : ℚ) / (2 : ℚ) ^ i := rfl

@[simp, grind =] lemma dyadicTruncQ_zero_right (i : ℕ) : dyadicTruncQ i 0 = 0 := by
  simp [dyadicTruncQ_def]

/-- Rational binary truncation never exceeds its argument: $\mathrm{trunc}(i, x) \le x$. -/
lemma dyadicTruncQ_le (i : ℕ) (x : ℚ) : dyadicTruncQ i x ≤ x := by
  rw [dyadicTruncQ_def, div_le_iff₀ (by positivity), mul_comm x]; exact Int.floor_le _

/-- Rational binary truncation satisfies $x < \mathrm{trunc}(i, x) + 2^{-i}$. -/
lemma lt_dyadicTruncQ_add (i : ℕ) (x : ℚ) : x < dyadicTruncQ i x + (1 / 2 : ℚ) ^ i := by
  rw [dyadicTruncQ_def, one_div_pow, ← add_div, lt_div_iff₀ (by positivity), mul_comm x]
  exact Int.lt_floor_add_one _

/-- Rational binary truncation is monotone in `x`. -/
lemma dyadicTruncQ_mono (i : ℕ) {x y : ℚ} (hxy : x ≤ y) :
    dyadicTruncQ i x ≤ dyadicTruncQ i y := by
  rw [dyadicTruncQ_def, dyadicTruncQ_def]
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr
    (Int.floor_mono (mul_le_mul_of_nonneg_left hxy (by positivity)))) (by positivity)

lemma dyadicTruncQ_nonneg {i : ℕ} {x : ℚ} (hx : 0 ≤ x) : 0 ≤ dyadicTruncQ i x := by
  simpa using dyadicTruncQ_mono i hx

/-- Characterization of fixed points of rational `i`-bit truncation:
$\mathrm{trunc}(i, x) = x$ iff $2^i x \in \mathbb{Z}$. -/
theorem dyadicTruncQ_eq_self_iff (i : ℕ) (x : ℚ) :
    dyadicTruncQ i x = x ↔ ∃ k : ℤ, (2 : ℚ) ^ i * x = k := by
  rw [dyadicTruncQ_def, div_eq_iff (by positivity), mul_comm x]
  exact ⟨fun h ↦ ⟨⌊(2 : ℚ) ^ i * x⌋, h.symm⟩, fun ⟨k, hk⟩ ↦ by rw [hk, Int.floor_intCast]⟩

private lemma dyadicTruncQ_add_pow_le_of_lt {i : ℕ} {x y : ℚ} (hxy : x < y)
    (hy : ∃ k : ℤ, (2 : ℚ) ^ i * y = k) : dyadicTruncQ i x + (1 / 2 : ℚ) ^ i ≤ y := by
  rcases hy with ⟨k, hk⟩; have hpow : (0 : ℚ) < (2 : ℚ) ^ i := by positivity
  have hlt : (2 : ℚ) ^ i * x < (k : ℚ) := by simpa [hk] using mul_lt_mul_of_pos_left hxy hpow
  have hfl : ⌊(2 : ℚ) ^ i * x⌋ + 1 ≤ k := Int.add_one_le_of_lt (Int.floor_lt.mpr hlt)
  rw [dyadicTruncQ_def, one_div_pow, ← add_div, div_le_iff₀ hpow, mul_comm y, hk]
  exact_mod_cast hfl

/-- Real `i`-bit binary truncation $\lfloor 2^i x \rfloor / 2^i$. -/
@[expose] noncomputable def dyadicTrunc (i : ℕ) (x : ℝ) : ℝ :=
  ((⌊(2 : ℝ) ^ i * x⌋ : ℤ) : ℝ) / (2 : ℝ) ^ i

lemma dyadicTrunc_def (i : ℕ) (x : ℝ) :
    dyadicTrunc i x = ((⌊(2 : ℝ) ^ i * x⌋ : ℤ) : ℝ) / (2 : ℝ) ^ i := rfl

@[simp, grind =] lemma coe_dyadicTruncQ (i : ℕ) (x : ℚ) :
    (dyadicTruncQ i x : ℝ) = dyadicTrunc i (x : ℝ) := by
  rw [dyadicTruncQ_def, dyadicTrunc_def]
  have hfl : ⌊(2 : ℝ) ^ i * (x : ℝ)⌋ = ⌊(2 : ℚ) ^ i * x⌋ := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast Int.floor_le ((2 : ℚ) ^ i * x),
      by exact_mod_cast Int.lt_floor_add_one ((2 : ℚ) ^ i * x)⟩
  push_cast [hfl]; rfl

@[simp, grind =] lemma dyadicTrunc_zero_right (i : ℕ) : dyadicTrunc i 0 = 0 := by
  simp [dyadicTrunc_def]

/-- Real binary truncation never exceeds its argument: $\mathrm{trunc}(i, x) \le x$. -/
lemma dyadicTrunc_le (i : ℕ) (x : ℝ) : dyadicTrunc i x ≤ x := by
  rw [dyadicTrunc_def, div_le_iff₀ (by positivity), mul_comm x]; exact Int.floor_le _

/-- Real binary truncation satisfies $x < \mathrm{trunc}(i, x) + 2^{-i}$. -/
lemma lt_dyadicTrunc_add (i : ℕ) (x : ℝ) : x < dyadicTrunc i x + (1 / 2 : ℝ) ^ i := by
  rw [dyadicTrunc_def, one_div_pow, ← add_div, lt_div_iff₀ (by positivity), mul_comm x]
  exact Int.lt_floor_add_one _

/-- Real binary truncation is monotone in `x`. -/
lemma dyadicTrunc_mono (i : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    dyadicTrunc i x ≤ dyadicTrunc i y := by
  rw [dyadicTrunc_def, dyadicTrunc_def]
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr
    (Int.floor_mono (mul_le_mul_of_nonneg_left hxy (by positivity)))) (by positivity)

lemma dyadicTrunc_nonneg {i : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ dyadicTrunc i x := by
  simpa using dyadicTrunc_mono i hx

/-- Characterization of fixed points of real `i`-bit truncation:
$\mathrm{trunc}(i, x) = x$ iff $2^i x \in \mathbb{Z}$. -/
theorem dyadicTrunc_eq_self_iff (i : ℕ) (x : ℝ) :
    dyadicTrunc i x = x ↔ ∃ k : ℤ, (2 : ℝ) ^ i * x = k := by
  rw [dyadicTrunc_def, div_eq_iff (by positivity), mul_comm x]
  exact ⟨fun h ↦ ⟨⌊(2 : ℝ) ^ i * x⌋, h.symm⟩, fun ⟨k, hk⟩ ↦ by rw [hk, Int.floor_intCast]⟩

/-- One step of Nakatsu's cumulative sum recurrence:
`dyadicTruncQ (min a b) s + (1 / 2 : ℚ) ^ min a b`. -/
@[expose] def nakatsuSumStep (a b : ℕ) (s : ℚ) : ℚ :=
  dyadicTruncQ (min a b) s + (1 / 2 : ℚ) ^ min a b

lemma nakatsuSumStep_def (a b : ℕ) (s : ℚ) :
    nakatsuSumStep a b s = dyadicTruncQ (min a b) s + (1 / 2 : ℚ) ^ min a b := rfl

lemma lt_nakatsuSumStep (a b : ℕ) (s : ℚ) : s < nakatsuSumStep a b s :=
  lt_dyadicTruncQ_add (min a b) s

lemma nakatsuSumStep_le (a b : ℕ) (s : ℚ) : nakatsuSumStep a b s ≤ s + (1 / 2 : ℚ) ^ min a b := by
  rw [nakatsuSumStep_def]; linarith [dyadicTruncQ_le (min a b) s]

lemma nakatsuSumStep_mono (a b : ℕ) {s t : ℚ} (hst : s ≤ t) :
    nakatsuSumStep a b s ≤ nakatsuSumStep a b t := by
  rw [nakatsuSumStep_def, nakatsuSumStep_def]; linarith [dyadicTruncQ_mono (min a b) hst]

private lemma exists_nat_two_pow_mul_nakatsuSumStep {a b : ℕ} {s : ℚ} (hs : 0 ≤ s) :
    ∃ N : ℕ, (2 : ℚ) ^ b * nakatsuSumStep a b s = N := by
  have hmin : min a b ≤ b := min_le_right a b
  have hfl_nn : 0 ≤ ⌊(2 : ℚ) ^ min a b * s⌋ := Int.floor_nonneg.mpr (mul_nonneg (by positivity) hs)
  let M : ℕ := Int.toNat (⌊(2 : ℚ) ^ min a b * s⌋ + 1)
  have hM : (M : ℚ) = (⌊(2 : ℚ) ^ min a b * s⌋ : ℚ) + 1 := by
    have hi : (M : ℤ) = ⌊(2 : ℚ) ^ min a b * s⌋ + 1 := Int.toNat_of_nonneg (by omega)
    calc (M : ℚ) = ((M : ℤ) : ℚ) := by push_cast; rfl
      _ = (⌊(2 : ℚ) ^ min a b * s⌋ : ℚ) + 1 := by rw [hi]; push_cast; rfl
  refine ⟨2 ^ (b - min a b) * M, ?_⟩
  rw [nakatsuSumStep_def, dyadicTruncQ_def, one_div_pow, ← add_div, ← hM]
  calc (2 : ℚ) ^ b * ((M : ℚ) / (2 : ℚ) ^ min a b)
      = (2 : ℚ) ^ (b - min a b) * ((2 : ℚ) ^ min a b * ((M : ℚ) / (2 : ℚ) ^ min a b)) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hmin]
    _ = ((2 ^ (b - min a b) * M : ℕ) : ℚ) := by
          rw [mul_div_cancel₀ _ (by positivity)]; push_cast; ring

/-- Nakatsu's cumulative sum $\mathrm{sm}(L, i + 1) \in \mathbb{Q}$ indexed by `i : Fin m`. -/
@[expose] def nakatsuSum {m : ℕ} (L : Fin m → ℕ) (i : Fin m) : ℚ :=
  Nat.rec (motive := fun k ↦ k < m → ℚ) (fun _ ↦ 0)
    (fun k ih hk ↦ nakatsuSumStep (L ⟨k, Nat.lt_of_succ_lt hk⟩) (L ⟨k + 1, hk⟩)
      (ih (Nat.lt_of_succ_lt hk))) i.1 i.2

@[simp] lemma nakatsuSum_zero {m : ℕ} [NeZero m] (L : Fin m → ℕ) : nakatsuSum L 0 = 0 := by
  rw [show (0 : Fin m) = ⟨0, NeZero.pos m⟩ from Fin.ext (Fin.val_zero m)]; rfl

lemma nakatsuSum_mk_zero {m : ℕ} (hm : 0 < m) (L : Fin m → ℕ) :
    nakatsuSum L ⟨0, hm⟩ = 0 := rfl

lemma nakatsuSum_succ {m : ℕ} (L : Fin m → ℕ) (k : ℕ) (hk : k + 1 < m) :
    nakatsuSum L ⟨k + 1, hk⟩ = nakatsuSumStep (L ⟨k, Nat.lt_of_succ_lt hk⟩) (L ⟨k + 1, hk⟩)
      (nakatsuSum L ⟨k, Nat.lt_of_succ_lt hk⟩) := rfl

private lemma nakatsuSum_lt_succ {m : ℕ} (L : Fin m → ℕ) (k : ℕ) (hk : k + 1 < m) :
    nakatsuSum L ⟨k, Nat.lt_of_succ_lt hk⟩ < nakatsuSum L ⟨k + 1, hk⟩ := by
  rw [nakatsuSum_succ]; exact lt_nakatsuSumStep _ _ _

/-- Strict monotonicity of Nakatsu's cumulative sum: `0 = sm(L, 0) < sm(L, 1) < ...`. -/
theorem nakatsuSum_strictMono {m : ℕ} (L : Fin m → ℕ) : StrictMono (nakatsuSum L) := by
  intro i j hij
  have hind : ∀ b : ℕ, ∀ (hb : b < m), i.1 < b → nakatsuSum L i < nakatsuSum L ⟨b, hb⟩ := by
    intro b; induction b with
    | zero => intro _ h; omega
    | succ b ih =>
      intro hb hlt; rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hib
      · exact nakatsuSum_lt_succ L i.1 hb
      · exact (ih (Nat.lt_of_succ_lt hb) hib).trans (nakatsuSum_lt_succ L b hb)
  exact hind j.1 j.2 hij

/-- Nakatsu's cumulative sum is nonnegative at every index `i : Fin m`. -/
lemma nakatsuSum_nonneg {m : ℕ} (L : Fin m → ℕ) (i : Fin m) : 0 ≤ nakatsuSum L i := by
  rw [← nakatsuSum_mk_zero i.pos L]
  exact (nakatsuSum_strictMono L).monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))

/-- Single-step upper bound on Nakatsu's cumulative sum:
$\mathrm{sm}(L, k + 2) \le \mathrm{sm}(L, k + 1) + 2^{-\min(\ell_k, \ell_{k+1})}$. -/
lemma nakatsuSum_le_add_pow {m : ℕ} (L : Fin m → ℕ) (k : ℕ) (hk : k + 1 < m) :
    nakatsuSum L ⟨k + 1, hk⟩ ≤ nakatsuSum L ⟨k, Nat.lt_of_succ_lt hk⟩ +
      (1 / 2 : ℚ) ^ min (L ⟨k, Nat.lt_of_succ_lt hk⟩) (L ⟨k + 1, hk⟩) := by
  rw [nakatsuSum_succ]; exact nakatsuSumStep_le _ _ _

/-- Dyadic integrality of Nakatsu's cumulative sum:
$2^{\ell_i}\, \mathrm{sm}(L, i + 1) \in \mathbb{N}$ for every index `i : Fin m`. -/
theorem exists_nat_two_pow_mul_nakatsuSum {m : ℕ} (L : Fin m → ℕ) (i : Fin m) :
    ∃ N : ℕ, (2 : ℚ) ^ L i * nakatsuSum L i = N := by
  rcases i with ⟨k, hk⟩; cases k with
  | zero => exact ⟨0, by simp [nakatsuSum_mk_zero]⟩
  | succ k =>
    rw [nakatsuSum_succ]
    exact exists_nat_two_pow_mul_nakatsuSumStep (nakatsuSum_nonneg L ⟨k, Nat.lt_of_succ_lt hk⟩)

/-- Fixed-point property of Nakatsu's cumulative sum under `L i`-bit truncation:
$\mathrm{trunc}(\ell_i, \mathrm{sm}(L, i + 1)) = \mathrm{sm}(L, i + 1)$. -/
theorem dyadicTruncQ_length_nakatsuSum {m : ℕ} (L : Fin m → ℕ) (i : Fin m) :
    dyadicTruncQ (L i) (nakatsuSum L i) = nakatsuSum L i := by
  obtain ⟨N, hN⟩ := exists_nat_two_pow_mul_nakatsuSum L i
  exact (dyadicTruncQ_eq_self_iff (L i) (nakatsuSum L i)).mpr ⟨N, by simpa using hN⟩

/-- One-based list interface $\mathrm{sm}(L, k)$ for Nakatsu's cumulative sum (`1 ≤ k ≤ L.length`).
Returns `0` outside `[1, L.length]`. -/
@[expose] def nakatsuSumList (L : List ℕ) : ℕ → ℚ
  | 0 => 0
  | 1 => 0
  | k + 2 => if h : k + 1 < L.length then
      nakatsuSumStep (L[k]'(Nat.lt_of_succ_lt h)) (L[k + 1]'h) (nakatsuSumList L (k + 1))
    else 0

@[simp] lemma nakatsuSumList_zero (L : List ℕ) : nakatsuSumList L 0 = 0 := rfl

@[simp] lemma nakatsuSumList_one (L : List ℕ) : nakatsuSumList L 1 = 0 := rfl

lemma nakatsuSumList_succ_of_lt (L : List ℕ) {k : ℕ} (hk : k + 1 < L.length) :
    nakatsuSumList L (k + 2) =
      nakatsuSumStep (L[k]'(Nat.lt_of_succ_lt hk)) (L[k + 1]'hk) (nakatsuSumList L (k + 1)) := by
  simp [nakatsuSumList, hk]

/-- Bridge between the 1-based list interface `nakatsuSumList L k` (`1 ≤ k ≤ L.length`) and the
0-based `Fin L.length` interface `nakatsuSum`. -/
theorem nakatsuSumList_eq_nakatsuSum (L : List ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ L.length) :
    nakatsuSumList L k = nakatsuSum (fun j : Fin L.length ↦ L[j.1]) ⟨k - 1, by omega⟩ := by
  induction k with
  | zero => omega
  | succ k ih => cases k with
    | zero => simp [nakatsuSum_mk_zero]
    | succ k =>
      have hk_lt : k + 1 < L.length := by omega
      rw [nakatsuSumList_succ_of_lt L hk_lt]; simp only [Nat.add_sub_cancel]
      rw [nakatsuSum_succ, ih (by omega) (by omega)]; simp

/-- Specialization of `nakatsuSumList_eq_nakatsuSum` to `List.ofFn L`. -/
theorem nakatsuSumList_ofFn_eq_nakatsuSum {m : ℕ} (L : Fin m → ℕ) (i : Fin m) :
    nakatsuSumList (List.ofFn L) (i.1 + 1) = nakatsuSum L i := by
  have hi2 := i.2
  rw [nakatsuSumList_eq_nakatsuSum (List.ofFn L) (Nat.succ_pos _)
    (by simp only [List.length_ofFn]; omega)]
  have hind : ∀ k : ℕ, ∀ (hk : k < m) (hk' : k < (List.ofFn L).length),
      nakatsuSum (fun j : Fin (List.ofFn L).length ↦ (List.ofFn L)[j.1]) ⟨k, hk'⟩ =
        nakatsuSum L ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro hk hk'; simp [nakatsuSum_mk_zero]
    | succ k ih =>
      intro hk hk'
      rw [nakatsuSum_succ, nakatsuSum_succ, ih (Nat.lt_of_succ_lt hk) (Nat.lt_of_succ_lt hk')]
      simp [List.getElem_ofFn]
  simpa using hind i.1 hi2 (by simp only [List.length_ofFn]; exact hi2)
end TruncationAndNakatsuSum

/-! ### Dyadic word values and interval separation criterion -/

section DyadicWordsAndSeparation
/-- Rational dyadic value $\mathrm{val}_2(w) = \sum_{r=0}^{|w|-1} w_r 2^{-(r+1)} \in [0, 1)$. -/
@[expose] def dyadicWordValQ (w : List Bool) : ℚ :=
  ∑ r : Fin w.length, if w[r] then (1 / 2 : ℚ) ^ (r.1 + 1) else 0

lemma dyadicWordValQ_def (w : List Bool) :
    dyadicWordValQ w = ∑ r : Fin w.length, if w[r] then (1 / 2 : ℚ) ^ (r.1 + 1) else 0 := rfl

@[simp, grind =] lemma dyadicWordValQ_nil : dyadicWordValQ [] = 0 := by simp [dyadicWordValQ_def]

@[simp, grind =] lemma dyadicWordValQ_cons (b : Bool) (w : List Bool) :
    dyadicWordValQ (b :: w) = (if b then (1 / 2 : ℚ) else 0) + (1 / 2 : ℚ) * dyadicWordValQ w := by
  rw [dyadicWordValQ_def, dyadicWordValQ_def]; simp only [List.length_cons]
  rw [Fin.sum_univ_succ, Finset.mul_sum]; congr 1
  · simp [Fin.getElem_fin]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ]
    by_cases h : w[j.1] = true <;> simp [h, pow_succ', mul_comm]

lemma dyadicWordValQ_append (u v : List Bool) :
    dyadicWordValQ (u ++ v) = dyadicWordValQ u + (1 / 2 : ℚ) ^ u.length * dyadicWordValQ v := by
  induction u with
  | nil => simp
  | cons b u ih =>
    rw [List.cons_append, dyadicWordValQ_cons, dyadicWordValQ_cons, ih, List.length_cons,
      pow_succ']; ring

/-- Every rational dyadic word value is nonnegative. -/
lemma dyadicWordValQ_nonneg (w : List Bool) : 0 ≤ dyadicWordValQ w := by
  rw [dyadicWordValQ_def]; exact Finset.sum_nonneg fun r _ ↦ by split_ifs <;> positivity

lemma dyadicWordValQ_add_pow_le_one (w : List Bool) :
    dyadicWordValQ w + (1 / 2 : ℚ) ^ w.length ≤ 1 := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [dyadicWordValQ_cons, List.length_cons, pow_succ']
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add] <;> linarith

/-- Every rational dyadic word value lies strictly below `1`. -/
lemma dyadicWordValQ_lt_one (w : List Bool) : dyadicWordValQ w < 1 := by
  linarith [dyadicWordValQ_add_pow_le_one w, (by positivity : (0 : ℚ) < (1 / 2 : ℚ) ^ w.length)]

/-- Multiplying `dyadicWordValQ w` by $2^{|w|}$ produces a natural number. -/
lemma exists_nat_two_pow_mul_dyadicWordValQ (w : List Bool) :
    ∃ N : ℕ, (2 : ℚ) ^ w.length * dyadicWordValQ w = N := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | cons b w ih =>
    obtain ⟨N, hN⟩ := ih; rw [dyadicWordValQ_cons, List.length_cons, pow_succ']; cases b
    · refine ⟨N, ?_⟩; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      calc (2 : ℚ) * (2 : ℚ) ^ w.length * ((1 / 2 : ℚ) * dyadicWordValQ w)
          = (2 : ℚ) ^ w.length * dyadicWordValQ w := by ring
        _ = (N : ℚ) := hN
    · refine ⟨2 ^ w.length + N, ?_⟩; simp only [↓reduceIte]
      calc (2 : ℚ) * (2 : ℚ) ^ w.length * ((1 / 2 : ℚ) + (1 / 2 : ℚ) * dyadicWordValQ w)
          = (2 : ℚ) ^ w.length + (2 : ℚ) ^ w.length * dyadicWordValQ w := by ring
        _ = ((2 ^ w.length + N : ℕ) : ℚ) := by rw [hN]; push_cast; ring

/-- Prefix monotonicity of dyadic word values: if $u \preceq_{\mathrm{pref}} v$, then
$\mathrm{val}_2(u) \le \mathrm{val}_2(v)$. -/
lemma dyadicWordValQ_le_of_prefix {u v : List Bool} (h : u <+: v) :
    dyadicWordValQ u ≤ dyadicWordValQ v := by
  rcases h with ⟨t, rfl⟩; rw [dyadicWordValQ_append]
  linarith [mul_nonneg (by positivity : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ u.length)
    (dyadicWordValQ_nonneg t)]

/-- Prefix interval containment on upper endpoints: if $u \preceq_{\mathrm{pref}} v$, then
$\mathrm{val}_2(v) + 2^{-|v|} \le \mathrm{val}_2(u) + 2^{-|u|}$. -/
lemma dyadicWordValQ_add_pow_le_of_prefix {u v : List Bool} (h : u <+: v) :
    dyadicWordValQ v + (1 / 2 : ℚ) ^ v.length ≤ dyadicWordValQ u + (1 / 2 : ℚ) ^ u.length := by
  rcases h with ⟨t, rfl⟩; rw [dyadicWordValQ_append, List.length_append, pow_add]
  nlinarith [dyadicWordValQ_add_pow_le_one t, (by positivity : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ u.length)]

/-- Coercion of `dyadicWordValQ w` to `ℝ` coincides with canonical `dyadicStart w`. -/
@[simp, grind =] lemma coe_dyadicWordValQ_eq_dyadicStart (w : List Bool) :
    (dyadicWordValQ w : ℝ) = dyadicStart w := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [dyadicWordValQ_cons, dyadicStart_cons, ← ih]
    cases b <;> simp <;> ring

private lemma dyadicWordValQ_sep_of_lex_not_prefix :
    ∀ {u v : List Bool}, List.Lex (· < ·) u v → ¬ u <+: v →
      dyadicWordValQ u + (1 / 2 : ℚ) ^ u.length ≤ dyadicWordValQ v
  | [], _, _, hnp => False.elim (hnp List.nil_prefix)
  | _ :: _, [], hlex, _ => by cases hlex
  | a :: u, b :: v, hlex, hnp => by
    by_cases hab : a = b
    · subst hab
      have h1 := dyadicWordValQ_sep_of_lex_not_prefix (List.lex_cons_iff.mp hlex)
        fun h ↦ hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      rw [dyadicWordValQ_cons, dyadicWordValQ_cons, List.length_cons, pow_succ']; linarith
    · cases hlex with
      | rel hlt =>
        cases a <;> cases b
        · exact False.elim (hab rfl)
        · rw [dyadicWordValQ_cons, dyadicWordValQ_cons, List.length_cons, pow_succ']
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
          linarith [dyadicWordValQ_add_pow_le_one u, dyadicWordValQ_nonneg v]
        · cases hlt
        · exact False.elim (hab rfl)
      | cons _ => exact False.elim (hab rfl)

private lemma lex_trichotomy_of_not_prefix :
    ∀ (u v : List Bool), ¬ u <+: v → ¬ v <+: u → List.Lex (· < ·) u v ∨ List.Lex (· < ·) v u
  | [], _, h1, _ => False.elim (h1 List.nil_prefix)
  | _, [], _, h2 => False.elim (h2 List.nil_prefix)
  | a :: u, b :: v, h1, h2 => by
    by_cases hab : a = b
    · subst hab
      rcases lex_trichotomy_of_not_prefix u v (fun h ↦ h1 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
        (fun h ↦ h2 (List.cons_prefix_cons.mpr ⟨rfl, h⟩)) with hl | hr
      · exact Or.inl (List.Lex.cons hl)
      · exact Or.inr (List.Lex.cons hr)
    · cases a <;> cases b <;> first | exact False.elim (hab rfl) |
        exact Or.inl (List.Lex.rel Bool.false_lt_true) |
        exact Or.inr (List.Lex.rel Bool.false_lt_true)

/-- Pairwise dyadic interval separation characterizes `IsOrderPreservingCode` over
`[LinearOrder S]`. -/
theorem isOrderPreservingCode_iff_dyadicWordValQ_forall_lt {S : Type*} [LinearOrder S]
    (c : S → List Bool) :
    IsOrderPreservingCode c ↔ ∀ x y : S, x < y →
      dyadicWordValQ (c x) + (1 / 2 : ℚ) ^ (c x).length ≤ dyadicWordValQ (c y) := by
  rw [isOrderPreservingCode_iff_forall_prefix_lex]; constructor
  · exact fun ⟨hpf, hlex⟩ x y hxy ↦
      dyadicWordValQ_sep_of_lex_not_prefix (hlex x y hxy) fun hp ↦ hxy.ne (hpf x y hp)
  · intro hsep
    have hpf : ∀ x y : S, c x <+: c y → x = y := fun x y hp ↦ by
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · linarith [hsep x y hxy, dyadicWordValQ_add_pow_le_of_prefix hp,
          (by positivity : (0 : ℚ) < (1 / 2 : ℚ) ^ (c y).length)]
      · rfl
      · linarith [hsep y x hyx, dyadicWordValQ_le_of_prefix hp,
          (by positivity : (0 : ℚ) < (1 / 2 : ℚ) ^ (c y).length)]
    refine ⟨hpf, fun x y hxy ↦ ?_⟩
    have hnp1 : ¬ c x <+: c y := fun hp ↦ hxy.ne (hpf x y hp)
    have hnp2 : ¬ c y <+: c x := fun hp ↦ hxy.ne' (hpf y x hp)
    rcases lex_trichotomy_of_not_prefix (c x) (c y) hnp1 hnp2 with hl | hr
    · exact hl
    · linarith [hsep x y hxy, dyadicWordValQ_sep_of_lex_not_prefix hr hnp2,
        (by positivity : (0 : ℚ) < (1 / 2 : ℚ) ^ (c x).length),
        (by positivity : (0 : ℚ) < (1 / 2 : ℚ) ^ (c y).length)]

/-- Adjacent rational dyadic interval separation characterizes `IsOrderPreservingCode` on `Fin m`:
$\mathrm{val}_2(c(i)) + 2^{-|c(i)|} \le \mathrm{val}_2(c(i + 1))$ for all `i : Fin (m - 1)`. -/
theorem isOrderPreservingCode_iff_dyadicWordValQ_sep {m : ℕ} (c : Fin m → List Bool) :
    IsOrderPreservingCode c ↔
      ∀ i : Fin (m - 1), dyadicWordValQ (c ⟨i.1, by omega⟩) +
        (1 / 2 : ℚ) ^ (c ⟨i.1, by omega⟩).length ≤ dyadicWordValQ (c ⟨i.1 + 1, by omega⟩) := by
  rw [isOrderPreservingCode_iff_dyadicWordValQ_forall_lt]; constructor
  · exact fun h i ↦ h ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
  · intro h i j hij
    have hind : ∀ b : ℕ, ∀ (hb : b < m), i.1 < b →
        dyadicWordValQ (c i) + (1 / 2 : ℚ) ^ (c i).length ≤ dyadicWordValQ (c ⟨b, hb⟩) := by
      intro b; induction b with
      | zero => intro _ h0; omega
      | succ b ih =>
        intro hb hlt; rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with rfl | hib
        · exact h ⟨i.1, by omega⟩
        · linarith [h ⟨b, by omega⟩, ih (Nat.lt_of_succ_lt hb) hib,
            (by positivity : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (c ⟨b, Nat.lt_of_succ_lt hb⟩).length)]
    exact hind j.1 j.2 hij

/-- Adjacent real dyadic interval separation (via canonical `dyadicStart`) characterizes
`IsOrderPreservingCode` on `Fin m`. -/
theorem isOrderPreservingCode_iff_dyadicStart_sep {m : ℕ} (c : Fin m → List Bool) :
    IsOrderPreservingCode c ↔
      ∀ i : Fin (m - 1), dyadicStart (c ⟨i.1, by omega⟩) +
        (1 / 2 : ℝ) ^ (c ⟨i.1, by omega⟩).length ≤ dyadicStart (c ⟨i.1 + 1, by omega⟩) := by
  rw [isOrderPreservingCode_iff_dyadicWordValQ_sep]; refine forall_congr' fun i ↦ ?_
  have hq :
      ((dyadicWordValQ (c ⟨i.1, by omega⟩) + (1 / 2 : ℚ) ^ (c ⟨i.1, by omega⟩).length : ℚ) : ℝ) =
      dyadicStart (c ⟨i.1, by omega⟩) + (1 / 2 : ℝ) ^ (c ⟨i.1, by omega⟩).length := by
    push_cast; rw [coe_dyadicWordValQ_eq_dyadicStart]
  rw [← hq, ← coe_dyadicWordValQ_eq_dyadicStart (c ⟨i.1 + 1, by omega⟩), Rat.cast_le]

private lemma isOrderPreservingCode_comp_orderIso_iff {S' S : Type*} [Preorder S'] [Preorder S]
    (e : S' ≃o S) {c : S → List Bool} : IsOrderPreservingCode (c ∘ e) ↔ IsOrderPreservingCode c :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_orderIso e.symm, fun h ↦ h.comp_orderIso e⟩

/-- Adjacent rational dyadic interval separation characterizes `IsOrderPreservingCode` on any finite
linearly ordered alphabet `S`. -/
theorem isOrderPreservingCode_iff_dyadicWordValQ_sep_of_linearOrder {S : Type*} [Fintype S]
    [LinearOrder S] (c : S → List Bool) :
    IsOrderPreservingCode c ↔ ∀ i : Fin (Fintype.card S - 1),
      let e := Fintype.orderIsoFinOfCardEq S rfl
      dyadicWordValQ (c (e ⟨i.1, by omega⟩)) + (1 / 2 : ℚ) ^ (c (e ⟨i.1, by omega⟩)).length ≤
        dyadicWordValQ (c (e ⟨i.1 + 1, by omega⟩)) := by
  rw [← isOrderPreservingCode_comp_orderIso_iff (Fintype.orderIsoFinOfCardEq S rfl),
    isOrderPreservingCode_iff_dyadicWordValQ_sep]; rfl

/-- Adjacent real dyadic interval separation (via canonical `dyadicStart`) characterizes
`IsOrderPreservingCode` on any finite linearly ordered alphabet `S`. -/
theorem isOrderPreservingCode_iff_dyadicStart_sep_of_linearOrder {S : Type*} [Fintype S]
    [LinearOrder S] (c : S → List Bool) :
    IsOrderPreservingCode c ↔ ∀ i : Fin (Fintype.card S - 1),
      let e := Fintype.orderIsoFinOfCardEq S rfl
      dyadicStart (c (e ⟨i.1, by omega⟩)) + (1 / 2 : ℝ) ^ (c (e ⟨i.1, by omega⟩)).length ≤
        dyadicStart (c (e ⟨i.1 + 1, by omega⟩)) := by
  rw [← isOrderPreservingCode_comp_orderIso_iff (Fintype.orderIsoFinOfCardEq S rfl),
    isOrderPreservingCode_iff_dyadicStart_sep]; rfl
end DyadicWordsAndSeparation

/-! ### Nakatsu–Yeung characterization and Yeung's sufficient length condition -/

section NakatsuYeung
/-- For $n < 2^{\mathrm{len}}$, the rational dyadic value of `PaperLib.Nat.binWord len n` equals
$n / 2^{\mathrm{len}}$. -/
theorem dyadicWordValQ_binWord {len n : ℕ} (hn : n < 2 ^ len) :
    dyadicWordValQ (PaperLib.Nat.binWord len n) = (n : ℚ) / (2 : ℚ) ^ len := by
  rw [← Rat.cast_inj (α := ℝ), coe_dyadicWordValQ_eq_dyadicStart, dyadicStart_binWord hn]
  push_cast; rfl

/-- Canonical Nakatsu codeword of length `L i` representing `nakatsuSum L i` in binary. -/
@[expose] def nakatsuCodeword {m : ℕ} (L : Fin m → ℕ) (i : Fin m) : List Bool :=
  PaperLib.Nat.binWord (L i) ⌊(2 : ℚ) ^ L i * nakatsuSum L i⌋₊

lemma nakatsuCodeword_def {m : ℕ} (L : Fin m → ℕ) (i : Fin m) :
    nakatsuCodeword L i = PaperLib.Nat.binWord (L i) ⌊(2 : ℚ) ^ L i * nakatsuSum L i⌋₊ := rfl

/-- Length of the canonical Nakatsu codeword `nakatsuCodeword L i` equals `L i`. -/
@[simp, grind =] lemma length_nakatsuCodeword {m : ℕ} (L : Fin m → ℕ) (i : Fin m) :
    (nakatsuCodeword L i).length = L i := by simp [nakatsuCodeword_def]

/-- Whenever $\mathrm{sm}(L, i + 1) < 1$, the dyadic value of `nakatsuCodeword L i` recovers
$\mathrm{sm}(L, i + 1)$. -/
theorem dyadicWordValQ_nakatsuCodeword {m : ℕ} (L : Fin m → ℕ) (i : Fin m)
    (hi : nakatsuSum L i < 1) : dyadicWordValQ (nakatsuCodeword L i) = nakatsuSum L i := by
  obtain ⟨N, hN⟩ := exists_nat_two_pow_mul_nakatsuSum L i
  have hfl : ⌊(2 : ℚ) ^ L i * nakatsuSum L i⌋₊ = N := by rw [hN, Nat.floor_natCast]
  have hlt : N < 2 ^ L i := by
    have hq : (N : ℚ) < (2 ^ L i : ℕ) := by
      rw [← hN]; simpa using mul_lt_mul_of_pos_left hi (by positivity : (0 : ℚ) < (2 : ℚ) ^ L i)
    exact_mod_cast hq
  rw [nakatsuCodeword_def, hfl, dyadicWordValQ_binWord hlt, ← hN,
    mul_div_cancel_left₀ _ (by positivity)]

private lemma nakatsuSum_sep_succ {m : ℕ} (L : Fin m → ℕ) (k : ℕ) (hk : k + 1 < m) :
    nakatsuSum L ⟨k, Nat.lt_of_succ_lt hk⟩ + (1 / 2 : ℚ) ^ L ⟨k, Nat.lt_of_succ_lt hk⟩ ≤
      nakatsuSum L ⟨k + 1, hk⟩ := by
  let i : Fin m := ⟨k, Nat.lt_of_succ_lt hk⟩; let j : Fin m := ⟨k + 1, hk⟩
  by_cases hle : L i ≤ L j
  · rw [nakatsuSum_succ, nakatsuSumStep_def, min_eq_left hle, dyadicTruncQ_length_nakatsuSum]
  · have hlt : L j < L i := Nat.lt_of_not_le hle
    have hs_lt : nakatsuSum L i < nakatsuSum L j :=
      nakatsuSum_strictMono L (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    obtain ⟨N₁, hN₁⟩ := exists_nat_two_pow_mul_nakatsuSum L i
    obtain ⟨N₂, hN₂⟩ := exists_nat_two_pow_mul_nakatsuSum L j
    have hpow_j : (2 : ℚ) ^ L i * nakatsuSum L j = ((2 ^ (L i - L j) * N₂ : ℕ) : ℚ) := by
      nth_rw 1 [show L i = L i - L j + L j from (Nat.sub_add_cancel hlt.le).symm]
      rw [pow_add, mul_assoc, hN₂]; push_cast; rfl
    have hN_lt : N₁ < 2 ^ (L i - L j) * N₂ := by
      have hq := mul_lt_mul_of_pos_left hs_lt (by positivity : (0 : ℚ) < (2 : ℚ) ^ L i)
      rw [hN₁, hpow_j] at hq; exact_mod_cast hq
    have hmul_le : (2 : ℚ) ^ L i * (nakatsuSum L i + (1 / 2 : ℚ) ^ L i) ≤
        (2 : ℚ) ^ L i * nakatsuSum L j := by
      rw [mul_add, hN₁, one_div_pow, mul_one_div_cancel (by positivity), hpow_j]
      exact_mod_cast (Nat.succ_le_of_lt hN_lt : N₁ + 1 ≤ 2 ^ (L i - L j) * N₂)
    exact le_of_mul_le_mul_left hmul_le (by positivity)

/-- Whenever $\mathrm{sm}(L, m) < 1$, `nakatsuCodeword L` is a binary alphabetic code on `Fin m`. -/
theorem isOrderPreservingCode_nakatsuCodeword {m : ℕ} (hm : 0 < m) (L : Fin m → ℕ)
    (hsm : nakatsuSum L ⟨m - 1, by omega⟩ < 1) : IsOrderPreservingCode (nakatsuCodeword L) := by
  rw [isOrderPreservingCode_iff_dyadicWordValQ_sep]; intro k
  have hle_last : ∀ i : Fin m, nakatsuSum L i < 1 := fun i ↦
    ((nakatsuSum_strictMono L).monotone (Fin.mk_le_mk.mpr (by omega : i.1 ≤ m - 1))).trans_lt hsm
  rw [length_nakatsuCodeword, dyadicWordValQ_nakatsuCodeword L _ (hle_last _),
    dyadicWordValQ_nakatsuCodeword L _ (hle_last _)]
  exact nakatsuSum_sep_succ L k.1 (by omega)

/-- **Nakatsu–Yeung characterization**: for `0 < m` and `L : Fin m → ℕ`, there exists a binary
alphabetic code realizing lengths `L` iff `nakatsuSum L ⟨m - 1, _⟩ < 1`. -/
theorem exists_isOrderPreservingCode_length_eq_iff {m : ℕ} (hm : 0 < m) (L : Fin m → ℕ) :
    (∃ c : Fin m → List Bool, IsOrderPreservingCode c ∧ ∀ i : Fin m, (c i).length = L i) ↔
      nakatsuSum L ⟨m - 1, by omega⟩ < 1 := by
  constructor
  · rintro ⟨c, hc, hlen⟩; have hsep := (isOrderPreservingCode_iff_dyadicWordValQ_sep c).mp hc
    have hbound : ∀ k : ℕ, ∀ (hk : k < m), nakatsuSum L ⟨k, hk⟩ ≤ dyadicWordValQ (c ⟨k, hk⟩) := by
      intro k; induction k with
      | zero => intro hk; rw [nakatsuSum_mk_zero]; exact dyadicWordValQ_nonneg _
      | succ k ih =>
        intro hk; have hk0 := Nat.lt_of_succ_lt hk
        have hstep : dyadicWordValQ (c ⟨k, hk0⟩) + (1 / 2 : ℚ) ^ L ⟨k, hk0⟩ ≤
            dyadicWordValQ (c ⟨k + 1, hk⟩) := by simpa [hlen ⟨k, hk0⟩] using hsep ⟨k, by omega⟩
        rw [nakatsuSum_succ]; refine (nakatsuSumStep_mono _ _ (ih hk0)).trans ?_
        rw [nakatsuSumStep_def]
        by_cases hle : L ⟨k, hk0⟩ ≤ L ⟨k + 1, hk⟩
        · rw [min_eq_left hle]
          obtain ⟨N, hN⟩ := exists_nat_two_pow_mul_dyadicWordValQ (c ⟨k, hk0⟩)
          rw [hlen ⟨k, hk0⟩] at hN
          rw [(dyadicTruncQ_eq_self_iff _ _).mpr ⟨N, by simpa using hN⟩]; exact hstep
        · have hlt_len : L ⟨k + 1, hk⟩ < L ⟨k, hk0⟩ := Nat.lt_of_not_le hle
          rw [min_eq_right hlt_len.le]
          obtain ⟨N, hN⟩ := exists_nat_two_pow_mul_dyadicWordValQ (c ⟨k + 1, hk⟩)
          rw [hlen ⟨k + 1, hk⟩] at hN
          have hlt_val : dyadicWordValQ (c ⟨k, hk0⟩) < dyadicWordValQ (c ⟨k + 1, hk⟩) := by
            linarith [(by positivity : (0 : ℚ) < (1 / 2 : ℚ) ^ L ⟨k, hk0⟩)]
          exact dyadicTruncQ_add_pow_le_of_lt hlt_val ⟨N, by simpa using hN⟩
    exact (hbound (m - 1) (by omega)).trans_lt (dyadicWordValQ_lt_one _)
  · intro hsm
    exact ⟨nakatsuCodeword L, isOrderPreservingCode_nakatsuCodeword hm L hsm,
      length_nakatsuCodeword L⟩

/-- **Nakatsu–Yeung characterization** for an arbitrary finite nonempty linearly ordered alphabet
`S`, transported along `Fintype.orderIsoFinOfCardEq S rfl`. -/
theorem exists_isOrderPreservingCode_length_eq_iff_of_linearOrder {S : Type*} [Fintype S]
    [Nonempty S]
    [LinearOrder S] (ℓ : S → ℕ) :
    (∃ c : S → List Bool, IsOrderPreservingCode c ∧ ∀ s : S, (c s).length = ℓ s) ↔
      nakatsuSum (ℓ ∘ Fintype.orderIsoFinOfCardEq S rfl)
        ⟨Fintype.card S - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ < 1 := by
  let e := Fintype.orderIsoFinOfCardEq S rfl
  rw [← exists_isOrderPreservingCode_length_eq_iff Fintype.card_pos (ℓ ∘ e)]
  exact ⟨fun ⟨c, hc, hlen⟩ ↦ ⟨c ∘ e, hc.comp_orderIso e, fun i ↦ hlen (e i)⟩,
    fun ⟨c, hc, hlen⟩ ↦ ⟨c ∘ e.symm, hc.comp_orderIso e.symm, fun s ↦ by
      simpa [Function.comp_def] using hlen (e.symm s)⟩⟩

/-- Nakatsu–Yeung realizability $\mathrm{sm}(L, m) < 1$ implies Kraft's inequality. -/
theorem sum_one_div_pow_le_one_of_nakatsuSum_lt_one {m : ℕ} (hm : 0 < m) (L : Fin m → ℕ)
    (hsm : nakatsuSum L ⟨m - 1, by omega⟩ < 1) : ∑ i : Fin m, (1 / (2 : ℝ)) ^ L i ≤ 1 := by
  simpa [length_nakatsuCodeword] using
    (isOrderPreservingCode_nakatsuCodeword hm L hsm).sum_one_div_pow_length_le_one

/-- Yeung's interior-incremented length profile: `k i` at `i = 0` and `i = m - 1`, and `k i + 1`
at interior indices `0 < i.1 < m - 1`. -/
@[expose] def yeungLengths {m : ℕ} (k : Fin m → ℕ) (i : Fin m) : ℕ :=
  if 0 < i.1 ∧ i.1 < m - 1 then k i + 1 else k i

lemma yeungLengths_def {m : ℕ} (k : Fin m → ℕ) (i : Fin m) :
    yeungLengths k i = if 0 < i.1 ∧ i.1 < m - 1 then k i + 1 else k i := rfl

@[simp] lemma yeungLengths_zero {m : ℕ} [NeZero m] (k : Fin m → ℕ) :
    yeungLengths k 0 = k 0 := by simp [yeungLengths_def]

lemma yeungLengths_last {m : ℕ} (hm : 0 < m) (k : Fin m → ℕ) :
    yeungLengths k ⟨m - 1, by omega⟩ = k ⟨m - 1, by omega⟩ := by simp [yeungLengths_def]

lemma yeungLengths_interior {m : ℕ} (k : Fin m → ℕ) {i : Fin m} (hi0 : 0 < i.1)
    (him : i.1 < m - 1) : yeungLengths k i = k i + 1 := by simp [yeungLengths_def, hi0, him]

private lemma fin_sum_split_endpoints {α : Type*} [AddCommMonoid α] {m : ℕ} (hm : 2 ≤ m)
    (g : Fin m → α) :
    ∑ i : Fin m, g i = g ⟨0, by omega⟩ + g ⟨m - 1, by omega⟩ +
      ∑ i : Fin m, if 0 < i.1 ∧ i.1 < m - 1 then g i else 0 := by
  let g₀ : Fin m → α := fun i ↦ if i.1 = 0 then g ⟨0, by omega⟩ else 0
  let g₁ : Fin m → α := fun i ↦ if i.1 = m - 1 then g ⟨m - 1, by omega⟩ else 0
  let g₂ : Fin m → α := fun i ↦ if 0 < i.1 ∧ i.1 < m - 1 then g i else 0
  have hpt : ∀ i : Fin m, g i = g₀ i + g₁ i + g₂ i := fun i ↦ by
    by_cases h0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
      simp [g₀, g₁, g₂, hi, show (0 : ℕ) ≠ m - 1 by omega]
    · by_cases hm1 : i.1 = m - 1
      · have hi : i = ⟨m - 1, by omega⟩ := Fin.ext hm1
        simp [g₀, g₁, g₂, hi, show m - 1 ≠ 0 by omega]
      · simp [g₀, g₁, g₂, h0, hm1, Nat.pos_of_ne_zero h0, show i.1 < m - 1 by omega]
  have hsum : ∑ i : Fin m, g i = (∑ i, g₀ i) + (∑ i, g₁ i) + ∑ i, g₂ i := by
    rw [Finset.sum_congr rfl fun i _ ↦ hpt i, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have s0 : ∑ i, g₀ i = g ⟨0, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [g₀]
    · intro i _ hi; have hi' : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); simp [g₀, hi']
    · simp
  have sm : ∑ i, g₁ i = g ⟨m - 1, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
    · simp [g₁]
    · intro i _ hi; have hi' : i.1 ≠ m - 1 := fun h ↦ hi (Fin.ext h); simp [g₁, hi']
    · simp
  rw [hsum, s0, sm]

private lemma sum_adj_add_eq_endpoints_add_two_mul_interior {m : ℕ} (hm : 2 ≤ m)
    (f : Fin m → ℚ) :
    (∑ j : Fin (m - 1), (f ⟨j.1, by omega⟩ + f ⟨j.1 + 1, by omega⟩)) =
      f ⟨0, by omega⟩ + f ⟨m - 1, by omega⟩ +
        2 * ∑ i : Fin m, if 0 < i.1 ∧ i.1 < m - 1 then f i else 0 := by
  have hm1 : m = (m - 1) + 1 := by omega
  have hsplit := fin_sum_split_endpoints hm f
  have hcast : ∑ i : Fin m, f i = (∑ j : Fin (m - 1), f ⟨j.1, by omega⟩) + f ⟨m - 1, by omega⟩ :=
    (fun (n : ℕ) (hn : m = n + 1) (hfn : Fin m → ℚ) ↦ by
      subst hn; rw [Fin.sum_univ_castSucc]; rfl) (m - 1) hm1 f
  have hsucc : ∑ i : Fin m, f i = f ⟨0, by omega⟩ + ∑ j : Fin (m - 1), f ⟨j.1 + 1, by omega⟩ :=
    (fun (n : ℕ) (hn : m = n + 1) (hfn : Fin m → ℚ) ↦ by
      subst hn; rw [Fin.sum_univ_succ]; rfl) (m - 1) hm1 f
  rw [Finset.sum_add_distrib]; linarith

private lemma nakatsuSum_le_sum_adj_min {m : ℕ} (L : Fin m → ℕ) :
    ∀ k : ℕ, ∀ (hk : k < m), nakatsuSum L ⟨k, hk⟩ ≤
      ∑ j : Fin k, (1 / 2 : ℚ) ^ min (L ⟨j.1, by omega⟩) (L ⟨j.1 + 1, by omega⟩) := by
  intro k; induction k with
  | zero => intro hk; simp [nakatsuSum_mk_zero]
  | succ k ih =>
    intro hk; rw [Fin.sum_univ_castSucc]
    refine (nakatsuSum_le_add_pow L k hk).trans (add_le_add (ih (Nat.lt_of_succ_lt hk)) ?_); simp

/-- **Yeung's sufficient alphabetic condition**: if `2 ≤ m` and `k : Fin m → ℕ` satisfies Kraft's
inequality, incrementing all interior lengths yields `nakatsuSum (yeungLengths k) ⟨m - 1, _⟩ < 1`.
-/
theorem nakatsuSum_yeungLengths_lt_one {m : ℕ} (hm : 2 ≤ m) (k : Fin m → ℕ)
    (hKraft : ∑ i : Fin m, (1 / (2 : ℝ)) ^ k i ≤ 1) :
    nakatsuSum (yeungLengths k) ⟨m - 1, by omega⟩ < 1 := by
  let ℓ := yeungLengths k; have h1 := nakatsuSum_le_sum_adj_min ℓ (m - 1) (by omega)
  have hlt_each : ∀ j : Fin (m - 1),
      (1 / 2 : ℚ) ^ min (ℓ ⟨j.1, by omega⟩) (ℓ ⟨j.1 + 1, by omega⟩) <
        (1 / 2 : ℚ) ^ ℓ ⟨j.1, by omega⟩ + (1 / 2 : ℚ) ^ ℓ ⟨j.1 + 1, by omega⟩ := fun j ↦ by
    have ha : (0 : ℚ) < (1 / 2 : ℚ) ^ ℓ ⟨j.1, by omega⟩ := by positivity
    have hb : (0 : ℚ) < (1 / 2 : ℚ) ^ ℓ ⟨j.1 + 1, by omega⟩ := by positivity
    rcases le_total (ℓ ⟨j.1, by omega⟩) (ℓ ⟨j.1 + 1, by omega⟩) with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]; linarith
  have hsum_lt : (∑ j : Fin (m - 1),
        (1 / 2 : ℚ) ^ min (ℓ ⟨j.1, by omega⟩) (ℓ ⟨j.1 + 1, by omega⟩)) <
      ∑ j : Fin (m - 1), ((1 / 2 : ℚ) ^ ℓ ⟨j.1, by omega⟩ +
        (1 / 2 : ℚ) ^ ℓ ⟨j.1 + 1, by omega⟩) :=
    Finset.sum_lt_sum (fun j _ ↦ (hlt_each j).le)
      ⟨⟨0, by omega⟩, Finset.mem_univ _, hlt_each ⟨0, by omega⟩⟩
  have hsum_eq : (∑ j : Fin (m - 1), ((1 / 2 : ℚ) ^ ℓ ⟨j.1, by omega⟩ +
        (1 / 2 : ℚ) ^ ℓ ⟨j.1 + 1, by omega⟩)) = ∑ i : Fin m, (1 / 2 : ℚ) ^ k i := by
    rw [sum_adj_add_eq_endpoints_add_two_mul_interior hm (fun i ↦ (1 / 2 : ℚ) ^ ℓ i)]
    have hint : 2 * (∑ i : Fin m, if 0 < i.1 ∧ i.1 < m - 1 then (1 / 2 : ℚ) ^ ℓ i else 0) =
        ∑ i : Fin m, if 0 < i.1 ∧ i.1 < m - 1 then (1 / 2 : ℚ) ^ k i else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rw [show ℓ i = k i + 1 from yeungLengths_interior k hi.1 hi.2, pow_succ']; ring
      · simp
    rw [show ℓ ⟨0, by omega⟩ = k ⟨0, by omega⟩ from by simp [ℓ, yeungLengths_def],
      show ℓ ⟨m - 1, by omega⟩ = k ⟨m - 1, by omega⟩ from yeungLengths_last (by omega) k,
      hint, ← fin_sum_split_endpoints hm (fun i ↦ (1 / 2 : ℚ) ^ k i)]
  exact h1.trans_lt (hsum_lt.trans_le (hsum_eq.le.trans (by
    exact_mod_cast (by push_cast; exact hKraft : ((∑ i : Fin m, (1 / 2 : ℚ) ^ k i : ℚ) : ℝ) ≤ 1))))

/-- **Yeung's realizability corollary**: any `k : Fin m → ℕ` (`2 ≤ m`) satisfying Kraft's
inequality yields an alphabetic code of lengths `yeungLengths k`. -/
theorem exists_isOrderPreservingCode_yeung {m : ℕ} (hm : 2 ≤ m) (k : Fin m → ℕ)
    (hKraft : ∑ i : Fin m, (1 / (2 : ℝ)) ^ k i ≤ 1) :
    ∃ c : Fin m → List Bool, IsOrderPreservingCode c ∧
      ∀ i : Fin m, (c i).length = yeungLengths k i :=
  (exists_isOrderPreservingCode_length_eq_iff (by omega) (yeungLengths k)).mpr
    (nakatsuSum_yeungLengths_lt_one hm k hKraft)
end NakatsuYeung

/-! ### Alternating-list bound, dyadic distributions, and non-dyadic upper bound -/

section AlternatingAndNonDyadicBound
/-- Alternating length profile $(\ell_0, k, \ell_1, k, \dots, k, \ell_{m-1})$ on `Fin (2 * m - 1)`.
-/
@[expose] def altLengths {m : ℕ} (hm : 0 < m) (ℓ : Fin m → ℕ) (k : ℕ) (x : Fin (2 * m - 1)) : ℕ :=
  Sum.elim ℓ (fun _ ↦ k) ((altSumEquiv m hm).symm x)

lemma altLengths_def {m : ℕ} (hm : 0 < m) (ℓ : Fin m → ℕ) (k : ℕ) (x : Fin (2 * m - 1)) :
    altLengths hm ℓ k x = Sum.elim ℓ (fun _ ↦ k) ((altSumEquiv m hm).symm x) := rfl

@[simp, grind =] lemma altLengths_even {m : ℕ} (hm : 0 < m) (ℓ : Fin m → ℕ) (k : ℕ)
    (i : Fin m) : altLengths hm ℓ k ⟨2 * i.1, by omega⟩ = ℓ i := by simp [altLengths_def]

@[simp, grind =] lemma altLengths_odd {m : ℕ} (hm : 0 < m) (ℓ : Fin m → ℕ) (k : ℕ)
    (j : Fin (m - 1)) : altLengths hm ℓ k ⟨2 * j.1 + 1, by omega⟩ = k := by simp [altLengths_def]

@[simp, grind =] lemma altLengths_apply_altSumEquiv {m : ℕ} (hm : 0 < m) (ℓ : Fin m → ℕ) (k : ℕ)
    (x : Fin m ⊕ Fin (m - 1)) :
    altLengths hm ℓ k (altSumEquiv m hm x) = Sum.elim ℓ (fun _ ↦ k) x := by simp [altLengths_def]

/-- **Alternating-list bound on Nakatsu's cumulative sum**: if $k \ge \ell_i$ for all `i`, then
$\mathrm{sm}((\ell_0, k, \ell_1, \dots, \ell_{m-1}), 2m - 1) \le
2^{-\ell_0} + 2^{-\ell_{m-1}} + 2 \sum_{0 < i < m - 1} 2^{-\ell_i}$. -/
theorem nakatsuSum_alternating_le {m : ℕ} (hm : 0 < m) (ℓ : Fin m → ℕ) (k : ℕ)
    (hk : ∀ i : Fin m, ℓ i ≤ k) :
    nakatsuSum (altLengths hm ℓ k) ⟨2 * m - 2, by omega⟩ ≤
      (1 / 2 : ℚ) ^ ℓ ⟨0, hm⟩ + (1 / 2 : ℚ) ^ ℓ ⟨m - 1, by omega⟩ +
        2 * ∑ i : Fin m, if 0 < i.1 ∧ i.1 < m - 1 then (1 / 2 : ℚ) ^ ℓ i else 0 := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · rw [nakatsuSum_mk_zero]; positivity
  · have hbound : ∀ t : ℕ, ∀ (ht : 2 * t < 2 * m - 1),
        nakatsuSum (altLengths hm ℓ k) ⟨2 * t, ht⟩ ≤
          ∑ j : Fin t, ((1 / 2 : ℚ) ^ ℓ ⟨j.1, by omega⟩ +
            (1 / 2 : ℚ) ^ ℓ ⟨j.1 + 1, by omega⟩) := by
      intro t; induction t with
      | zero => intro ht; simp [nakatsuSum_mk_zero]
      | succ t ih =>
        intro ht; rw [Fin.sum_univ_castSucc]
        have hstep1 := nakatsuSum_le_add_pow (altLengths hm ℓ k) (2 * t) (by omega)
        have hstep2 := nakatsuSum_le_add_pow (altLengths hm ℓ k) (2 * t + 1) (by omega)
        have he2 : altLengths hm ℓ k ⟨2 * t + 1 + 1, ht⟩ = ℓ ⟨t + 1, by omega⟩ := by
          simpa [Nat.mul_add, Nat.add_assoc] using altLengths_even hm ℓ k ⟨t + 1, by omega⟩
        rw [altLengths_even hm ℓ k ⟨t, by omega⟩, altLengths_odd hm ℓ k ⟨t, by omega⟩,
          min_eq_left (hk _)] at hstep1
        rw [altLengths_odd hm ℓ k ⟨t, by omega⟩, he2, min_eq_right (hk _)] at hstep2
        have hcomb : nakatsuSum (altLengths hm ℓ k) ⟨2 * (t + 1), ht⟩ ≤
            nakatsuSum (altLengths hm ℓ k) ⟨2 * t, by omega⟩ +
              ((1 / 2 : ℚ) ^ ℓ ⟨t, by omega⟩ + (1 / 2 : ℚ) ^ ℓ ⟨t + 1, by omega⟩) := by
          rw [show (⟨2 * (t + 1), ht⟩ : Fin (2 * m - 1)) = ⟨2 * t + 1 + 1, ht⟩ from
            Fin.ext (by dsimp; omega)]
          linarith
        refine hcomb.trans (add_le_add (ih (by omega)) ?_); simp
    have hfin := hbound (m - 1) (by omega)
    rw [show (⟨2 * m - 2, by omega⟩ : Fin (2 * m - 1)) = ⟨2 * (m - 1), by omega⟩ from
      Fin.ext (by dsimp; omega)]
    exact hfin.trans_eq
      (sum_adj_add_eq_endpoints_add_two_mul_interior hm2 (fun i ↦ (1 / 2 : ℚ) ^ ℓ i))

/-- A probability mass function `p : PMF α` is dyadic if every atom in its support has
probability $2^{-k}$ for some $k \in \mathbb{N}$. -/
@[expose] def IsDyadicPMF {α : Type*} (p : PMF α) : Prop :=
  ∀ x : α, p x ≠ 0 → ∃ k : ℕ, (p x).toReal = (1 / (2 : ℝ)) ^ k

lemma isDyadicPMF_def {α : Type*} (p : PMF α) :
    IsDyadicPMF p = (∀ x : α, p x ≠ 0 → ∃ k : ℕ, (p x).toReal = (1 / (2 : ℝ)) ^ k) := rfl

@[grind =] lemma isDyadicPMF_iff {α : Type*} {p : PMF α} :
    IsDyadicPMF p ↔ ∀ x : α, p x ≠ 0 → ∃ k : ℕ, (p x).toReal = (1 / (2 : ℝ)) ^ k := Iff.rfl

/-- Every probability mass function on `Fin 1` is dyadic (with $k = 0$). -/
lemma isDyadicPMF_fin_one (p : PMF (Fin 1)) : IsDyadicPMF p := by
  intro x _; refine ⟨0, ?_⟩
  have hsum : (p 0).toReal = 1 := by simpa using p.sum_toReal_eq_one
  rw [Subsingleton.elim x 0, hsum, pow_zero]

/-- Characterization of non-dyadic `PMF`s by existence of a positive non-dyadic atom. -/
theorem not_isDyadicPMF_iff {α : Type*} {p : PMF α} :
    ¬ IsDyadicPMF p ↔ ∃ x : α, p x ≠ 0 ∧ ∀ k : ℕ, (p x).toReal ≠ (1 / (2 : ℝ)) ^ k := by
  rw [isDyadicPMF_iff]; push Not; rfl

/-- Equivalence between support positivity (`p x ≠ 0`) and real positivity (`0 < (p x).toReal`)
in `IsDyadicPMF`. -/
theorem forall_exists_pos_pow_half_iff {α : Type*} (p : PMF α) :
    (∀ x : α, 0 < (p x).toReal → ∃ k : ℕ, (p x).toReal = (1 / (2 : ℝ)) ^ k) ↔ IsDyadicPMF p := by
  rw [isDyadicPMF_iff]; refine forall_congr' fun x ↦ ?_
  rw [show (0 < (p x).toReal ↔ p x ≠ 0) from
    ⟨fun h h0 ↦ by simp [h0] at h, fun h ↦ ENNReal.toReal_pos h (p.apply_ne_top x)⟩]

private lemma one_div_pow_shannonCodeLength_le {α : Type*} {p : PMF α} {x : α} (hx : p x ≠ 0) :
    (1 / (2 : ℝ)) ^ shannonCodeLength 2 p x ≤ (p x).toReal := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpx_pos : 0 < (p x).toReal := ENNReal.toReal_pos hx (p.apply_ne_top x)
  rw [shannonCodeLength_of_ne_zero 2 hx]; set k := ⌈-Real.log (p x).toReal / Real.log 2⌉₊
  have hmul : -Real.log (p x).toReal ≤ (k : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).mp
    (Nat.le_ceil _)
  have hexp := Real.exp_le_exp.mpr (show -(k : ℝ) * Real.log 2 ≤ Real.log (p x).toReal by linarith)
  rw [Real.exp_log hpx_pos] at hexp
  rwa [show Real.exp (-(k : ℝ) * Real.log 2) = (1 / (2 : ℝ)) ^ k from by
    rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k), Real.log_pow, one_div,
      Real.log_inv]; congr 1; ring] at hexp

/-- For any non-dyadic `p : PMF α` on a finite type, the support sum of
$2^{-\lceil -\log_2 p(x) \rceil}$ is strictly less than `1`. -/
theorem sum_one_div_pow_ceil_lt_one_of_not_isDyadicPMF {α : Type*} [Fintype α] {p : PMF α}
    (hp : ¬ IsDyadicPMF p) :
    (∑ x : α, if p x = 0 then 0 else (1 / (2 : ℝ)) ^ shannonCodeLength 2 p x) < 1 := by
  obtain ⟨x₀, hx₀_ne, hx₀_nd⟩ := not_isDyadicPMF_iff.mp hp
  have hle : ∀ x : α, (if p x = 0 then 0 else (1 / (2 : ℝ)) ^ shannonCodeLength 2 p x) ≤
      (p x).toReal := fun x ↦ by
    by_cases hx : p x = 0 <;> [simp [hx]; exact by
      simp only [hx, ↓reduceIte]; exact one_div_pow_shannonCodeLength_le hx]
  have hlt : (if p x₀ = 0 then 0 else (1 / (2 : ℝ)) ^ shannonCodeLength 2 p x₀) <
      (p x₀).toReal := by
    simp only [hx₀_ne, ↓reduceIte]
    exact lt_of_le_of_ne (one_div_pow_shannonCodeLength_le hx₀_ne) fun h ↦
      hx₀_nd (shannonCodeLength 2 p x₀) h.symm
  exact (Finset.sum_lt_sum (fun x _ ↦ hle x) ⟨x₀, Finset.mem_univ x₀, hlt⟩).trans_eq
    p.sum_toReal_eq_one

private lemma exists_nat_two_mul_mul_pow_half_lt {m : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, (2 * m : ℝ) * (1 / (2 : ℝ)) ^ k < δ := by
  by_cases hm0 : m = 0
  · subst hm0; exact ⟨0, by simpa using hδ⟩
  have hm_pos : (0 : ℝ) < 2 * m := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 * m : ℝ) / δ)
  have hKpos : (0 : ℝ) < K := lt_of_le_of_lt (div_nonneg hm_pos.le hδ.le) hK
  have hdiv1 : (2 * m : ℝ) / (2 : ℝ) ^ K < (2 * m : ℝ) / K :=
    div_lt_div_of_pos_left hm_pos hKpos (by exact_mod_cast Nat.lt_two_pow_self)
  have hdiv2 : (2 * m : ℝ) / K < δ := by
    rw [div_lt_iff₀ hKpos]
    calc (2 * m : ℝ) = ((2 * m : ℝ) / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ < (K : ℝ) * δ := mul_lt_mul_of_pos_right hK hδ
      _ = δ * (K : ℝ) := mul_comm _ _
  refine ⟨K, ?_⟩
  rw [one_div_pow, mul_one_div]; exact hdiv1.trans hdiv2

private lemma nonDyadic_altLengths_sm_lt_one {m : ℕ} (hm : 2 ≤ m) (φ : PMF (Fin m))
    (hnd : ¬ IsDyadicPMF φ) (hφ0 : φ ⟨0, by omega⟩ ≠ 0) (hφm : φ ⟨m - 1, by omega⟩ ≠ 0) :
    ∃ (k : ℕ), let ℓ : Fin m → ℕ := fun i ↦ if i.1 = 0 ∨ i.1 = m - 1 then shannonCodeLength 2 φ i
        else if φ i = 0 then k else shannonCodeLength 2 φ i + 1
      nakatsuSum (altLengths (by omega : 0 < m) ℓ k) ⟨2 * m - 2, by omega⟩ < 1 := by
  let gS : Fin m → ℝ := fun i ↦ if φ i = 0 then 0 else (1 / (2 : ℝ)) ^ shannonCodeLength 2 φ i
  have hδ : 0 < 1 - ∑ i : Fin m, gS i :=
    sub_pos.mpr (sum_one_div_pow_ceil_lt_one_of_not_isDyadicPMF hnd)
  obtain ⟨k₀, hk₀⟩ := exists_nat_two_mul_mul_pow_half_lt (m := m) hδ
  let k : ℕ := max k₀ (Finset.univ.sup fun i : Fin m ↦ shannonCodeLength 2 φ i + 1)
  have hk_pow : (2 * m : ℝ) * (1 / (2 : ℝ)) ^ k < 1 - ∑ i : Fin m, gS i :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (le_max_left _ _)) (by positivity)).trans_lt hk₀
  have hk_sh : ∀ i : Fin m, shannonCodeLength 2 φ i + 1 ≤ k := fun i ↦
    (Finset.le_sup (f := fun j : Fin m ↦ shannonCodeLength 2 φ j + 1)
      (Finset.mem_univ i)).trans (le_max_right _ _)
  let ℓ : Fin m → ℕ := fun i ↦ if i.1 = 0 ∨ i.1 = m - 1 then shannonCodeLength 2 φ i
    else if φ i = 0 then k else shannonCodeLength 2 φ i + 1
  have hℓ_le : ∀ i : Fin m, ℓ i ≤ k := fun i ↦ by
    dsimp only [ℓ]; split_ifs <;> first | exact (Nat.le_succ _).trans (hk_sh i) | exact le_rfl |
      exact hk_sh i
  have hm_pos : 0 < m := by omega
  have hcast : (nakatsuSum (altLengths hm_pos ℓ k) ⟨2 * m - 2, by omega⟩ : ℝ) ≤
      (1 / (2 : ℝ)) ^ ℓ ⟨0, hm_pos⟩ + (1 / (2 : ℝ)) ^ ℓ ⟨m - 1, by omega⟩ +
        2 * ∑ i : Fin m, if 0 < i.1 ∧ i.1 < m - 1 then (1 / (2 : ℝ)) ^ ℓ i else 0 := by
    have hq := Rat.cast_le (K := ℝ).mpr (nakatsuSum_alternating_le hm_pos ℓ k hℓ_le)
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sum,
      apply_ite (Rat.cast (K := ℝ)), Rat.cast_zero, Rat.cast_pow, Rat.cast_div, Rat.cast_one] at hq
    exact hq
  have ht0 : (1 / (2 : ℝ)) ^ ℓ ⟨0, hm_pos⟩ = gS ⟨0, hm_pos⟩ := by simp [ℓ, gS, hφ0]
  have htm : (1 / (2 : ℝ)) ^ ℓ ⟨m - 1, by omega⟩ = gS ⟨m - 1, by omega⟩ := by simp [ℓ, gS, hφm]
  have h2sum : 2 * (∑ i : Fin m, if 0 < i.1 ∧ i.1 < m - 1 then (1 / (2 : ℝ)) ^ ℓ i else 0) =
      (∑ i : Fin m, if 0 < i.1 ∧ i.1 < m - 1 then gS i else 0) +
        ∑ i : Fin m, if 0 < i.1 ∧ i.1 < m - 1 ∧ φ i = 0 then 2 * (1 / (2 : ℝ)) ^ k else 0 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 0 < i.1 ∧ i.1 < m - 1
    · rcases hi with ⟨hi1, hi2⟩; by_cases h0 : φ i = 0
      · simp [ℓ, gS, hi1, hi2, hi1.ne', hi2.ne, h0]
      · simp only [ℓ, gS, hi1, hi2, hi1.ne', hi2.ne, h0, ↓reduceIte, or_self, and_self,
          and_false, add_zero, pow_succ']; ring
    · have hnot : ¬ (0 < i.1 ∧ i.1 < m - 1 ∧ φ i = 0) := fun h ↦ hi ⟨h.1, h.2.1⟩
      simp [hi, hnot]
  have hzero_le : (∑ i : Fin m, if 0 < i.1 ∧ i.1 < m - 1 ∧ φ i = 0 then
        2 * (1 / (2 : ℝ)) ^ k else 0) ≤ (2 * m : ℝ) * (1 / (2 : ℝ)) ^ k :=
    (Finset.sum_le_sum (g := fun _ : Fin m ↦ 2 * (1 / (2 : ℝ)) ^ k) fun i _ ↦ by
      by_cases h : 0 < i.1 ∧ i.1 < m - 1 ∧ φ i = 0 <;> [simp [h];
        (simp only [h, ↓reduceIte]; positivity)]).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)
  rw [ht0, htm, h2sum, ← add_assoc, ← fin_sum_split_endpoints hm gS] at hcast
  exact ⟨k, by exact_mod_cast (show (nakatsuSum (altLengths hm_pos ℓ k) ⟨2 * m - 2, by omega⟩ : ℝ) <
    1 by linarith)⟩

private lemma shannonCodeLength_lt_add_one {m : ℕ} (φ : PMF (Fin m)) {i : Fin m}
    (hi : φ i ≠ 0) : (shannonCodeLength 2 φ i : ℝ) < -Real.log (φ i).toReal / Real.log 2 + 1 := by
  have hpx_pos : 0 < (φ i).toReal := ENNReal.toReal_pos hi (φ.apply_ne_top i)
  have hpx_le : (φ i).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (φ.coe_le_one i)
  rw [shannonCodeLength_of_ne_zero 2 hi]
  exact Nat.ceil_lt_add_one (div_nonneg (neg_nonneg.mpr (Real.log_nonpos hpx_pos.le hpx_le))
    (Real.log_pos (by norm_num)).le)

private lemma nonDyadic_sum_ell_le {m : ℕ} (hm : 2 ≤ m) (φ : PMF (Fin m))
    (hφ0 : φ ⟨0, by omega⟩ ≠ 0) (hφm : φ ⟨m - 1, by omega⟩ ≠ 0) (k : ℕ) :
    let ℓ : Fin m → ℕ := fun i ↦ if i.1 = 0 ∨ i.1 = m - 1 then shannonCodeLength 2 φ i
      else if φ i = 0 then k else shannonCodeLength 2 φ i + 1
    (∑ i : Fin m, (φ i).toReal * (ℓ i : ℝ)) ≤
      pmfEntropyBase 2 φ + 2 -
        (φ ⟨0, by omega⟩).toReal * (2 - Real.log (φ ⟨0, by omega⟩).toReal / Real.log 2 -
          (⌈-Real.log (φ ⟨0, by omega⟩).toReal / Real.log 2⌉₊ : ℝ)) -
        (φ ⟨m - 1, by omega⟩).toReal *
          (2 - Real.log (φ ⟨m - 1, by omega⟩).toReal / Real.log 2 -
            (⌈-Real.log (φ ⟨m - 1, by omega⟩).toReal / Real.log 2⌉₊ : ℝ)) := by
  intro ℓ
  let bd : Fin m → ℝ := fun i ↦
    (φ i).toReal * (2 - Real.log (φ i).toReal / Real.log 2 - (shannonCodeLength 2 φ i : ℝ))
  have hterm_le : ∀ i : Fin m, (φ i).toReal * (ℓ i : ℝ) ≤
      Real.negMulLog (φ i).toReal / Real.log 2 + 2 * (φ i).toReal -
        (if i.1 = 0 ∨ i.1 = m - 1 then bd i else 0) := fun i ↦ by
    by_cases hi : φ i = 0
    · have hnot : ¬ (i.1 = 0 ∨ i.1 = m - 1) := by
        rintro (h0 | hm1) <;> [exact hφ0 (by rwa [show (⟨0, by omega⟩ : Fin m) = i from
            Fin.ext h0.symm]);
          exact hφm (by rwa [show (⟨m - 1, by omega⟩ : Fin m) = i from Fin.ext hm1.symm])]
      simp [hi, hnot]
    · have hpx_pos : 0 < (φ i).toReal := ENNReal.toReal_pos hi (φ.apply_ne_top i)
      have hnegmul : Real.negMulLog (φ i).toReal / Real.log 2 =
          -(φ i).toReal * Real.log (φ i).toReal / Real.log 2 := by rw [Real.negMulLog_def]
      by_cases hbd : i.1 = 0 ∨ i.1 = m - 1
      · simp only [hbd, ↓reduceIte, ℓ, bd, hnegmul]; ring_nf; exact le_rfl
      · simp only [hbd, ↓reduceIte, hi, sub_zero, ℓ]
        have hmul : (φ i).toReal * ((shannonCodeLength 2 φ i + 1 : ℕ) : ℝ) ≤
            (φ i).toReal * (-Real.log (φ i).toReal / Real.log 2 + 2) :=
          mul_le_mul_of_nonneg_left (by push_cast; linarith [shannonCodeLength_lt_add_one φ hi])
            hpx_pos.le
        refine hmul.trans_eq ?_; rw [hnegmul]; ring
  have hsum_all := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm_le i
  have hpmf : (∑ i : Fin m, Real.negMulLog (φ i).toReal) / Real.log 2 = pmfEntropyBase 2 φ := by
    rw [pmfEntropyBase_def]; simp
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, φ.sum_toReal_eq_one, mul_one, hpmf] at hsum_all
  have hbd_sum : (∑ i : Fin m, if i.1 = 0 ∨ i.1 = m - 1 then bd i else 0) =
      bd ⟨0, by omega⟩ + bd ⟨m - 1, by omega⟩ := by
    have hsp := fin_sum_split_endpoints hm
      (fun i : Fin m ↦ if i.1 = 0 ∨ i.1 = m - 1 then bd i else 0)
    have h0 : (∑ i : Fin m, if 0 < i.1 ∧ i.1 < m - 1 then
        (if i.1 = 0 ∨ i.1 = m - 1 then bd i else 0) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> first | omega | rfl
    simpa [h0] using hsp
  simp only [hbd_sum, bd, shannonCodeLength_of_ne_zero 2 hφ0,
    shannonCodeLength_of_ne_zero 2 hφm] at hsum_all
  linarith

/-- **Non-dyadic alphabetic code upper bound**: for `2 ≤ m` and a non-dyadic `φ : PMF (Fin m)`
with positive endpoint probabilities $\phi_0, \phi_{m-1} > 0$, there exists a full binary leaf tree
`t : LeafBinaryTree (Fin m)` with sorted frontier `List.finRange m`, alphabetic code `t.toCode`
of lengths `≤ m - 1`, and expected codeword length satisfying both improved upper bounds. -/
theorem exists_isOrderPreservingCode_nonDyadic_bound {m : ℕ} (hm : 2 ≤ m) (φ : PMF (Fin m))
    (hnd : ¬ IsDyadicPMF φ) (hφ0 : φ ⟨0, by omega⟩ ≠ 0) (hφm : φ ⟨m - 1, by omega⟩ ≠ 0) :
    ∃ t : LeafBinaryTree (Fin m),
      t.leaves = List.finRange m ∧ IsOrderPreservingCode t.toCode ∧
      (∀ i : Fin m, (t.toCode i).length ≤ m - 1) ∧
      expectedCodeLength φ (fun i ↦ (t.toCode i).length) ≤
        pmfEntropyBase 2 φ + 2 -
          (φ ⟨0, by omega⟩).toReal * (2 - Real.log (φ ⟨0, by omega⟩).toReal / Real.log 2 -
            (⌈-Real.log (φ ⟨0, by omega⟩).toReal / Real.log 2⌉₊ : ℝ)) -
          (φ ⟨m - 1, by omega⟩).toReal *
            (2 - Real.log (φ ⟨m - 1, by omega⟩).toReal / Real.log 2 -
              (⌈-Real.log (φ ⟨m - 1, by omega⟩).toReal / Real.log 2⌉₊ : ℝ)) -
          ∑ j : Fin (m - 1), min (φ ⟨j.1, by omega⟩).toReal (φ ⟨j.1 + 1, by omega⟩).toReal ∧
      expectedCodeLength φ (fun i ↦ (t.toCode i).length) <
        pmfEntropyBase 2 φ + 2 - (φ ⟨0, by omega⟩).toReal - (φ ⟨m - 1, by omega⟩).toReal -
          ∑ j : Fin (m - 1), min (φ ⟨j.1, by omega⟩).toReal (φ ⟨j.1 + 1, by omega⟩).toReal := by
  obtain ⟨k, halt_lt⟩ := nonDyadic_altLengths_sm_lt_one hm φ hnd hφ0 hφm
  let ℓ : Fin m → ℕ := fun i ↦ if i.1 = 0 ∨ i.1 = m - 1 then shannonCodeLength 2 φ i
    else if φ i = 0 then k else shannonCodeLength 2 φ i + 1
  have hm_pos : 0 < m := by omega
  obtain ⟨c_alt, hc_alt, hc_len⟩ :=
    (exists_isOrderPreservingCode_length_eq_iff (by omega : 0 < 2 * m - 1)
      (altLengths hm_pos ℓ k)).mpr
      (by simpa [show (2 * m - 1) - 1 = 2 * m - 2 by omega] using halt_lt)
  obtain ⟨t, ht_leaves, ht_alph, ht_len, ht_exp⟩ :=
    alternating_compress_and_prune hm_pos φ c_alt hc_alt
  have hsum_eq : (∑ i : Fin m, (φ i).toReal * ((c_alt ⟨2 * i.1, by omega⟩).length : ℝ)) =
      ∑ i : Fin m, (φ i).toReal * (ℓ i : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hc_len, altLengths_even]
  have hsum_ℓ := hsum_eq.trans_le (nonDyadic_sum_ell_le hm φ hφ0 hφm k)
  have hbound1 : expectedCodeLength φ (fun i ↦ (t.toCode i).length) ≤
      pmfEntropyBase 2 φ + 2 -
        (φ ⟨0, by omega⟩).toReal * (2 - Real.log (φ ⟨0, by omega⟩).toReal / Real.log 2 -
          (⌈-Real.log (φ ⟨0, by omega⟩).toReal / Real.log 2⌉₊ : ℝ)) -
        (φ ⟨m - 1, by omega⟩).toReal *
          (2 - Real.log (φ ⟨m - 1, by omega⟩).toReal / Real.log 2 -
            (⌈-Real.log (φ ⟨m - 1, by omega⟩).toReal / Real.log 2⌉₊ : ℝ)) -
        ∑ j : Fin (m - 1), min (φ ⟨j.1, by omega⟩).toReal (φ ⟨j.1 + 1, by omega⟩).toReal := by
    linarith
  have hstrict_term : ∀ {i : Fin m}, φ i ≠ 0 →
      (φ i).toReal < (φ i).toReal * (2 - Real.log (φ i).toReal / Real.log 2 -
        (⌈-Real.log (φ i).toReal / Real.log 2⌉₊ : ℝ)) := fun {i} hi ↦ by
    have hpx_pos : 0 < (φ i).toReal := ENNReal.toReal_pos hi (φ.apply_ne_top i)
    have hlt := shannonCodeLength_lt_add_one φ hi; rw [shannonCodeLength_of_ne_zero 2 hi] at hlt
    simp only [Nat.cast_ofNat] at hlt; have hlt' := hlt.trans_eq (by rw [neg_div])
    have hceil_eq : (⌈-Real.log (φ i).toReal / Real.log 2⌉₊ : ℝ) =
        (⌈-Real.log (φ i).toReal / Real.log (2 : ℕ)⌉₊ : ℝ) := by simp
    simpa using mul_lt_mul_of_pos_left (show 1 < 2 - Real.log (φ i).toReal / Real.log 2 -
      (⌈-Real.log (φ i).toReal / Real.log 2⌉₊ : ℝ) by linarith) hpx_pos
  exact ⟨t, ht_leaves, ht_alph, fun i ↦ (ht_len i).trans (min_le_right _ _), hbound1,
    by linarith [hstrict_term hφ0, hstrict_term hφm]⟩
end AlternatingAndNonDyadicBound

/-! ### Numerical examples and non-dyadic strict witnesses -/

section Witnesses
/-- Numerical evaluation of Nakatsu's cumulative sum on $(4, 2, 3, 3)$, yielding
`(0, 1/4, 1/2, 5/8) < 1` and the explicit alphabetic code `([0000], [01], [100], [101])`. -/
theorem nakatsuSum_four_two_three_three :
    let L : Fin 4 → ℕ := ![4, 2, 3, 3]
    nakatsuSum L 0 = 0 ∧ nakatsuSum L 1 = 1 / 4 ∧
      nakatsuSum L 2 = 1 / 2 ∧ nakatsuSum L 3 = 5 / 8 ∧ nakatsuSum L 3 < 1 ∧
      nakatsuCodeword L 0 = [false, false, false, false] ∧
      nakatsuCodeword L 1 = [false, true] ∧
      nakatsuCodeword L 2 = [true, false, false] ∧
      nakatsuCodeword L 3 = [true, false, true] ∧
      IsOrderPreservingCode (nakatsuCodeword L) ∧
      ∀ i : Fin 4, (nakatsuCodeword L i).length = L i := by
  intro L
  have h0 : nakatsuSum L 0 = 0 := nakatsuSum_zero L
  have h1 : nakatsuSum L 1 = 1 / 4 := by
    change nakatsuSum L ⟨1, by omega⟩ = 1 / 4
    rw [nakatsuSum_succ, nakatsuSumStep_def]; simp [L]; norm_num
  have h2 : nakatsuSum L 2 = 1 / 2 := by
    change nakatsuSum L ⟨2, by omega⟩ = 1 / 2
    rw [nakatsuSum_succ, nakatsuSumStep_def, show nakatsuSum L ⟨1, by omega⟩ = 1 / 4 from h1]
    simp [L, dyadicTruncQ_def]; norm_num
  have h3 : nakatsuSum L 3 = 5 / 8 := by
    change nakatsuSum L ⟨3, by omega⟩ = 5 / 8
    rw [nakatsuSum_succ, nakatsuSumStep_def, show nakatsuSum L ⟨2, by omega⟩ = 1 / 2 from h2]
    simp [L, dyadicTruncQ_def]; norm_num
  have h3_lt : nakatsuSum L 3 < 1 := by rw [h3]; norm_num
  have hfl : ∀ (k n : ℕ) (q : ℚ), (2 : ℚ) ^ k * q = n → ⌊(2 : ℚ) ^ k * q⌋₊ = n :=
    fun k n q h ↦ by rw [h, Nat.floor_natCast]
  refine ⟨h0, h1, h2, h3, h3_lt, ?_, ?_, ?_, ?_,
    isOrderPreservingCode_nakatsuCodeword (by omega) L h3_lt, length_nakatsuCodeword L⟩
  · rw [nakatsuCodeword_def, h0, show L 0 = 4 from by simp [L], hfl 4 0 _ (by norm_num)]; decide
  · rw [nakatsuCodeword_def, h1, show L 1 = 2 from rfl, hfl 2 1 _ (by norm_num)]; decide
  · rw [nakatsuCodeword_def, h2, show L 2 = 3 from rfl, hfl 3 4 _ (by norm_num)]; decide
  · rw [nakatsuCodeword_def, h3, show L 3 = 3 from rfl, hfl 3 5 _ (by norm_num)]; decide

/-- Separation witness on `(2, 1, 2)`: Kraft's equality holds and a prefix-free code exists, yet
`nakatsuSum = 1` and no binary alphabetic code realizes `(2, 1, 2)`. -/
theorem not_exists_isOrderPreservingCode_two_one_two :
    let L : Fin 3 → ℕ := ![2, 1, 2]
    nakatsuSum L 0 = 0 ∧ nakatsuSum L 1 = 1 / 2 ∧ nakatsuSum L 2 = 1 ∧
      (∑ i : Fin 3, (1 / (2 : ℝ)) ^ L i = 1) ∧
      (∃ c : Fin 3 → List Bool, IsPrefixFreeCode c ∧ ∀ i : Fin 3, (c i).length = L i) ∧
      ¬ ∃ c : Fin 3 → List Bool, IsOrderPreservingCode c ∧ ∀ i : Fin 3, (c i).length = L i := by
  intro L
  have h0 : nakatsuSum L 0 = 0 := nakatsuSum_zero L
  have h1 : nakatsuSum L 1 = 1 / 2 := by
    change nakatsuSum L ⟨1, by omega⟩ = 1 / 2; rw [nakatsuSum_succ, nakatsuSumStep_def]; simp [L]
  have h2 : nakatsuSum L 2 = 1 := by
    change nakatsuSum L ⟨2, by omega⟩ = 1
    rw [nakatsuSum_succ, nakatsuSumStep_def, show nakatsuSum L ⟨1, by omega⟩ = 1 / 2 from h1]
    simp [L, dyadicTruncQ_def]; norm_num
  refine ⟨h0, h1, h2, by rw [Fin.sum_univ_three]; simp [L]; norm_num, ?_, ?_⟩
  · let c : Fin 3 → List Bool := ![[false, false], [true], [false, true]]
    refine ⟨c, isPrefixFreeCode_iff_forall_prefix.mpr fun i j ⟨t, ht⟩ ↦ ?_,
      fun i ↦ by fin_cases i <;> rfl⟩
    fin_cases i <;> fin_cases j <;> simp [c] at ht ⊢
  · rw [exists_isOrderPreservingCode_length_eq_iff (by omega) L]
    change ¬ nakatsuSum L 2 < 1; rw [h2]; norm_num

/-- Non-dyadic strict expected-length witness for the uniform law `(1/3, 1/3, 1/3)` on `Fin 3`. -/
private theorem exists_fin_three_nonDyadic_orderPreservingCode_witness :
    ∃ (φ : PMF (Fin 3)) (t : LeafBinaryTree (Fin 3)),
      ¬ IsDyadicPMF φ ∧ φ 0 ≠ 0 ∧ φ 2 ≠ 0 ∧
      t.leaves = List.finRange 3 ∧ IsOrderPreservingCode t.toCode ∧
      expectedCodeLength φ (fun i ↦ (t.toCode i).length) <
        pmfEntropyBase 2 φ + 2 - (φ 0).toReal - (φ 2).toReal -
          ∑ j : Fin 2, min (φ ⟨j.1, by omega⟩).toReal (φ ⟨j.1 + 1, by omega⟩).toReal ∧
      expectedCodeLength φ (fun i ↦ (t.toCode i).length) < pmfEntropyBase 2 φ + 2 / 3 := by
  let w : Fin 3 → ℝ≥0∞ := fun _ ↦ 3⁻¹
  let φ : PMF (Fin 3) := PMF.ofFintype w (by
    rw [Fin.sum_univ_three]; dsimp [w]
    rw [show (3⁻¹ : ℝ≥0∞) + 3⁻¹ + 3⁻¹ = 3 * 3⁻¹ from by ring,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])
  have hval : ∀ i : Fin 3, (φ i).toReal = 1 / 3 := fun i ↦ by simp [φ, w]
  have hφ0 : φ 0 ≠ 0 := by simp [φ, w]
  have hφ2 : φ 2 ≠ 0 := by simp [φ, w]
  have hnd : ¬ IsDyadicPMF φ := by
    rw [not_isDyadicPMF_iff]; refine ⟨0, hφ0, fun k heq ↦ ?_⟩; rw [hval 0] at heq
    have hmul : (2 : ℝ) ^ k = 3 := by
      have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
      rw [one_div_pow] at heq; field_simp [hpow] at heq; linarith
    have hnat : 2 ^ k = 3 := by exact_mod_cast hmul
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; rw [pow_succ'] at hnat; omega
  obtain ⟨t, ht_leaves, ht_alph, _, _, ht_strict⟩ :=
    exists_isOrderPreservingCode_nonDyadic_bound (by omega : 2 ≤ 3) φ hnd hφ0 hφ2
  have hrhs : pmfEntropyBase 2 φ + 2 - (φ ⟨0, by omega⟩).toReal - (φ ⟨3 - 1, by omega⟩).toReal -
      ∑ j : Fin 2, min (φ ⟨j.1, by omega⟩).toReal (φ ⟨j.1 + 1, by omega⟩).toReal =
      pmfEntropyBase 2 φ + 2 / 3 := by
    rw [Fin.sum_univ_two]; simp_rw [hval]; norm_num; ring
  exact ⟨φ, t, hnd, hφ0, hφ2, ht_leaves, ht_alph, ht_strict, ht_strict.trans_eq hrhs⟩
end Witnesses

end PaperLib.InformationTheory
end
