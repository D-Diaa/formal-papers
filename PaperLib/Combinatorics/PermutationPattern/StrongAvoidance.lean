module

public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns
public import Mathlib.Data.Rat.Floor

/-!
# Strong 312-Avoidance and the Bóna–Smith Unimodal Characterization

Explicit construction and basic theory of the Bóna–Smith unimodal permutations `bonaSmithPerm`,
their involutive-like squaring behavior and `312`-avoidance for `ω` and `ω ^ 2`, Bóna–Smith's
characterization of `312`-avoiding permutations `ω : Equiv.Perm (Fin n)` ending in `0` whose
squares also avoid `312`, exact enumeration of this class, and concrete separation witnesses.

## Main declarations

- `Equiv.Perm.bonaSmithPerm`: the unimodal permutation on `Fin n` with an increasing prefix of
  length `n - k` shifted by `k` and a decreasing suffix of length `k` ending at `0`.
- `Equiv.Perm.bonaSmithPerm_apply_lt`, `Equiv.Perm.bonaSmithPerm_apply_ge`,
  `Equiv.Perm.bonaSmithPerm_apply_val`, `Equiv.Perm.bonaSmithPerm_symm_apply_lt`,
  `Equiv.Perm.bonaSmithPerm_symm_apply_ge`, `Equiv.Perm.bonaSmithPerm_last_eq_zero`,
  `Equiv.Perm.bonaSmithPerm_fin_last_eq_zero`, `Equiv.Perm.bonaSmithPerm_zero_eq_one`,
  `Equiv.Perm.bonaSmithPerm_n_eq_revPerm`, `Equiv.Perm.bonaSmithPerm_sub_one_eq_revPerm`,
  `Equiv.Perm.bonaSmithPerm_injective_on`, `Equiv.Perm.bonaSmithPerm_sq_eq`: basic evaluation,
  boundary, injectivity, and squaring identities.
- `Equiv.Perm.bonaSmithPerm_avoidsPattern_perm312`,
  `Equiv.Perm.bonaSmithPerm_sq_avoidsPattern_perm312`: `312`-avoidance of `bonaSmithPerm n k hk`
  and its square (when `n ≤ 2 * k`).
- `Equiv.Perm.avoidsPattern_perm312_and_sq_last_eq_zero_iff`,
  `Equiv.Perm.avoidsPattern_perm312_and_sq_fin_last_eq_zero_iff`: Bóna–Smith's classification of
  permutations ending in `0` whose square and self both avoid `312`.
- `Equiv.Perm.card_filter_avoidsPattern_perm312_sq_last_eq_zero`,
  `Equiv.Perm.card_filter_avoidsPattern_perm312_sq_last_eq_zero_of_two_le`,
  `Equiv.Perm.card_filter_avoidsPattern_perm312_sq_last_eq_zero_eq_sub_ceil`,
  `Equiv.Perm.card_filter_avoidsPattern_perm312_sq_last_eq_zero_of_two_le_eq_sub_ceil`,
  `Equiv.Perm.card_filter_avoidsPattern_perm312_sq_fin_last_eq_zero`: exact enumeration formulas.
-/

@[expose] public section

private lemma card_filter_val_Ico (n a b : ℕ) (hbn : b ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < b).card = b - a := by
  symm
  rw [← Nat.card_Ico a b]
  refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_Ico.mp hx).2.trans_le hbn⟩) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_Ico] at hx
    simp [hx.1, hx.2]
  · intro x₁ _ x₂ _ h
    exact congrArg Fin.val h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨i.val, Finset.mem_Ico.mpr hi, Fin.ext rfl⟩

private lemma card_filter_val_lt (n b : ℕ) (hbn : b ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < b).card = b := by
  have h : (Finset.univ.filter fun i : Fin n ↦ i.val < b) =
      Finset.univ.filter fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < b := by
    ext x
    simp
  rw [h, card_filter_val_Ico n 0 b hbn, Nat.sub_zero]

private lemma card_filter_val_ge (n a : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ a ≤ i.val).card = n - a := by
  have h : (Finset.univ.filter fun i : Fin n ↦ a ≤ i.val) =
      Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < n := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ ⟨hx, x.isLt⟩, fun ⟨hx, _⟩ ↦ hx⟩
  rw [h, card_filter_val_Ico n a n le_rfl]

private lemma card_lt_of_insert_image_subset {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} {f : α → β} (hf : Function.Injective f)
    {x : α} (hx : x ∉ S) (hsub : (insert x S).image f ⊆ T) : S.card < T.card := by
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf, Finset.card_insert_of_notMem hx] at hle
  omega

private lemma nat_ceil_div_two_eq (n : ℕ) : Nat.ceil ((n : ℚ) / 2) = (n + 1) / 2 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hpos : (0 : ℕ) < (n + 1) / 2 := by omega
    rw [Nat.ceil_eq_iff (Nat.ne_of_gt hpos)]
    have hltq : ((2 * ((n + 1) / 2 - 1) : ℕ) : ℚ) < (n : ℚ) := Nat.cast_lt.mpr (by omega)
    have hleq : (n : ℚ) ≤ ((2 * ((n + 1) / 2) : ℕ) : ℚ) := Nat.cast_le.mpr (by omega)
    have h2pos : (0 : ℚ) < 2 := by norm_num
    constructor
    · rw [lt_div_iff₀ h2pos]; simpa [Nat.cast_mul, mul_comm] using hltq
    · rw [div_le_iff₀ h2pos]; simpa [Nat.cast_mul, mul_comm] using hleq

namespace Equiv.Perm

section BonaSmithPerm

/-- The Bóna–Smith unimodal permutation on `Fin n` parameterized by `k ≤ n`: it sends
`i < n - k` to `k + i` (strictly increasing prefix) and `n - k ≤ i` to `n - 1 - i`
(strictly decreasing suffix). -/
def bonaSmithPerm (n k : ℕ) (hk : k ≤ n) : Perm (Fin n) where
  toFun i := if _ : i.val < n - k then ⟨k + i.val, by omega⟩ else ⟨n - 1 - i.val, by omega⟩
  invFun j := if _ : j.val < k then ⟨n - 1 - j.val, by omega⟩ else ⟨j.val - k, by omega⟩
  left_inv i := by
    ext
    by_cases h : i.val < n - k
    · have h' : ¬ k + i.val < k := by omega
      simp only [h, ↓reduceDIte, Fin.val_mk, h']; omega
    · have h' : n - 1 - i.val < k := by omega
      simp only [h, ↓reduceDIte, Fin.val_mk, h']; omega
  right_inv j := by
    ext
    by_cases h : j.val < k
    · have h' : ¬ n - 1 - j.val < n - k := by omega
      simp only [h, ↓reduceDIte, Fin.val_mk, h']; omega
    · have h' : j.val - k < n - k := by omega
      simp only [h, ↓reduceDIte, Fin.val_mk, h']; omega

/-- Value formula for `bonaSmithPerm n k hk` on `Fin n`. -/
theorem bonaSmithPerm_apply_val {n k : ℕ} (hk : k ≤ n) (i : Fin n) :
    (bonaSmithPerm n k hk i).val =
      if i.val < n - k then k + i.val else n - 1 - i.val := by
  change (if _ : i.val < n - k then (⟨k + i.val, _⟩ : Fin n) else ⟨n - 1 - i.val, _⟩).val = _
  split_ifs <;> rfl

/-- Evaluation of `bonaSmithPerm n k hk` on the lower increasing prefix `i < n - k`. -/
theorem bonaSmithPerm_apply_lt {n k : ℕ} (hk : k ≤ n) {i : Fin n} (hi : i.val < n - k) :
    (bonaSmithPerm n k hk i).val = k + i.val := by
  rw [bonaSmithPerm_apply_val]; split_ifs; rfl

/-- Evaluation of `bonaSmithPerm n k hk` on the upper decreasing suffix `n - k ≤ i`. -/
theorem bonaSmithPerm_apply_ge {n k : ℕ} (hk : k ≤ n) {i : Fin n} (hi : n - k ≤ i.val) :
    (bonaSmithPerm n k hk i).val = n - 1 - i.val := by
  rw [bonaSmithPerm_apply_val]; split_ifs with h
  · omega
  · rfl

/-- Inverse evaluation of `bonaSmithPerm n k hk` on values `j < k`. -/
theorem bonaSmithPerm_symm_apply_lt {n k : ℕ} (hk : k ≤ n) {j : Fin n} (hj : j.val < k) :
    ((bonaSmithPerm n k hk).symm j).val = n - 1 - j.val := by
  change (if _ : j.val < k then (⟨n - 1 - j.val, _⟩ : Fin n) else ⟨j.val - k, _⟩).val = _
  split_ifs; rfl

/-- Inverse evaluation of `bonaSmithPerm n k hk` on values `k ≤ j`. -/
theorem bonaSmithPerm_symm_apply_ge {n k : ℕ} (hk : k ≤ n) {j : Fin n} (hj : k ≤ j.val) :
    ((bonaSmithPerm n k hk).symm j).val = j.val - k := by
  change (if _ : j.val < k then (⟨n - 1 - j.val, _⟩ : Fin n) else ⟨j.val - k, _⟩).val = _
  split_ifs with h
  · omega
  · rfl

private lemma bonaSmithPerm_congr_param {n k₁ k₂ : ℕ} {hk₁ : k₁ ≤ n} {hk₂ : k₂ ≤ n}
    (h : k₁ = k₂) : bonaSmithPerm n k₁ hk₁ = bonaSmithPerm n k₂ hk₂ := by
  subst h
  rfl

/-- When `1 ≤ k ≤ n`, `bonaSmithPerm n k hk` sends the last index `n - 1` to `0`. -/
theorem bonaSmithPerm_last_eq_zero {n k : ℕ} (hn : 0 < n) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    bonaSmithPerm n k hk ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = ⟨0, hn⟩ := by
  refine Fin.ext ?_
  rw [bonaSmithPerm_apply_ge hk (by dsimp; omega)]; dsimp; omega

/-- `Fin.last m` variant of `bonaSmithPerm_last_eq_zero`. -/
theorem bonaSmithPerm_fin_last_eq_zero {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m + 1) :
    bonaSmithPerm (m + 1) k hk (Fin.last m) = 0 :=
  bonaSmithPerm_last_eq_zero (Nat.succ_pos m) hk1 hk

/-- At `k = 0`, `bonaSmithPerm n 0 _` is the identity permutation. -/
theorem bonaSmithPerm_zero_eq_one (n : ℕ) : bonaSmithPerm n 0 (Nat.zero_le n) = 1 := by
  ext i; rw [bonaSmithPerm_apply_lt (Nat.zero_le n) (by omega), Nat.zero_add]; rfl

/-- At `k = n`, `bonaSmithPerm n n _` equals `Fin.revPerm`. -/
@[simp, grind =] theorem bonaSmithPerm_n_eq_revPerm (n : ℕ) :
    bonaSmithPerm n n (le_refl n) = Fin.revPerm := by
  ext i; rw [bonaSmithPerm_apply_ge (le_refl n) (by omega), Fin.revPerm_apply, Fin.val_rev]; omega

/-- For `0 < n`, `bonaSmithPerm n (n - 1) _` also equals `Fin.revPerm`. -/
theorem bonaSmithPerm_sub_one_eq_revPerm {n : ℕ} (hn : 0 < n) :
    bonaSmithPerm n (n - 1) (Nat.sub_le n 1) = Fin.revPerm := by
  ext i; rw [Fin.revPerm_apply, Fin.val_rev]
  by_cases hi : i.val < n - (n - 1)
  · rw [bonaSmithPerm_apply_lt _ hi]; omega
  · rw [bonaSmithPerm_apply_ge _ (le_of_not_gt hi)]; omega

/-- Evaluating `bonaSmithPerm n k hk` at `0` recovers `k` whenever `k < n`. -/
theorem bonaSmithPerm_apply_zero_of_lt {n k : ℕ} (hk : k < n) :
    (bonaSmithPerm n k hk.le ⟨0, Nat.zero_lt_of_lt hk⟩).val = k := by
  rw [bonaSmithPerm_apply_lt hk.le (by dsimp; omega), Nat.add_zero]

/-- On parameters `k < n`, `bonaSmithPerm n k _` is injective. -/
theorem bonaSmithPerm_injective_on {n k₁ k₂ : ℕ} {hk₁ : k₁ ≤ n} {hk₂ : k₂ ≤ n}
    (h₁ : k₁ < n) (h₂ : k₂ < n)
    (heq : bonaSmithPerm n k₁ hk₁ = bonaSmithPerm n k₂ hk₂) : k₁ = k₂ := by
  have hval := congrArg (fun ω : Perm (Fin n) ↦ (ω ⟨0, Nat.zero_lt_of_lt h₁⟩).val) heq
  rwa [bonaSmithPerm_apply_zero_of_lt h₁, bonaSmithPerm_apply_zero_of_lt h₂] at hval

section Squaring

/-- First piece of `(bonaSmithPerm n k hk) ^ 2` for `i < n - k` when `n ≤ 2 * k`. -/
theorem bonaSmithPerm_sq_apply_lt {n k : ℕ} (hk : k ≤ n) (hn2k : n ≤ 2 * k) {i : Fin n}
    (hi : i.val < n - k) : ((bonaSmithPerm n k hk ^ 2) i).val = n - 1 - (k + i.val) := by
  rw [pow_two, mul_apply, bonaSmithPerm_apply_ge hk, bonaSmithPerm_apply_lt hk hi]
  rw [bonaSmithPerm_apply_lt hk hi]; omega

/-- For `n ≤ 2 * k`, `(bonaSmithPerm n k hk) ^ 2` maps `{i | i < n - k}` into `{j | j < n - k}`. -/
theorem bonaSmithPerm_sq_lt_sub_of_lt {n k : ℕ} (hk : k ≤ n) (hn2k : n ≤ 2 * k) {i : Fin n}
    (hi : i.val < n - k) : ((bonaSmithPerm n k hk ^ 2) i).val < n - k := by
  rw [bonaSmithPerm_sq_apply_lt hk hn2k hi]; omega

/-- Middle fixed-point piece of `(bonaSmithPerm n k hk) ^ 2` for `n - k ≤ i < k`. -/
theorem bonaSmithPerm_sq_apply_mid {n k : ℕ} (hk : k ≤ n) {i : Fin n}
    (hi1 : n - k ≤ i.val) (hi2 : i.val < k) : (bonaSmithPerm n k hk ^ 2) i = i := by
  ext
  rw [pow_two, mul_apply, bonaSmithPerm_apply_ge hk, bonaSmithPerm_apply_ge hk hi1]
  · omega
  · rw [bonaSmithPerm_apply_ge hk hi1]; omega

/-- Upper piece of `(bonaSmithPerm n k hk) ^ 2` for `k ≤ i` when `n ≤ 2 * k`. -/
theorem bonaSmithPerm_sq_apply_ge {n k : ℕ} (hk : k ≤ n) (hn2k : n ≤ 2 * k) {i : Fin n}
    (hi : k ≤ i.val) : ((bonaSmithPerm n k hk ^ 2) i).val = k + (n - 1 - i.val) := by
  have hi' : n - k ≤ i.val := by omega
  rw [pow_two, mul_apply, bonaSmithPerm_apply_lt hk, bonaSmithPerm_apply_ge hk hi']
  rw [bonaSmithPerm_apply_ge hk hi']; omega

/-- For `n ≤ 2 * k`, `(bonaSmithPerm n k hk) ^ 2` maps `{i | k ≤ i}` into `{j | k ≤ j}`. -/
theorem le_bonaSmithPerm_sq_of_le {n k : ℕ} (hk : k ≤ n) (hn2k : n ≤ 2 * k) {i : Fin n}
    (hi : k ≤ i.val) : k ≤ ((bonaSmithPerm n k hk ^ 2) i).val := by
  rw [bonaSmithPerm_sq_apply_ge hk hn2k hi]; omega

/-- Combined piecewise formula for `(bonaSmithPerm n k hk) ^ 2` when `n ≤ 2 * k`. -/
theorem bonaSmithPerm_sq_eq {n k : ℕ} (hk : k ≤ n) (hn2k : n ≤ 2 * k) (i : Fin n) :
    ((bonaSmithPerm n k hk ^ 2) i).val =
      if i.val < n - k then n - 1 - (k + i.val)
      else if i.val < k then i.val
      else k + (n - 1 - i.val) := by
  split_ifs with h1 h2
  · exact bonaSmithPerm_sq_apply_lt hk hn2k h1
  · exact congrArg Fin.val (bonaSmithPerm_sq_apply_mid hk (le_of_not_gt h1) h2)
  · exact bonaSmithPerm_sq_apply_ge hk hn2k (le_of_not_gt h2)

end Squaring

/-- Every Bóna–Smith permutation `bonaSmithPerm n k hk` (for all `k ≤ n`) avoids `312`. -/
theorem bonaSmithPerm_avoidsPattern_perm312 {n k : ℕ} (hk : k ≤ n) :
    (bonaSmithPerm n k hk).AvoidsPattern PatternPerm.perm312 := by
  rw [avoidsPattern_perm312_iff]
  rintro i j l hij hjl ⟨hjli, hlij⟩
  change (bonaSmithPerm n k hk j).val < (bonaSmithPerm n k hk l).val at hjli
  change (bonaSmithPerm n k hk l).val < (bonaSmithPerm n k hk i).val at hlij
  have hijv : i.val < j.val := hij
  have hjlv : j.val < l.val := hjl
  by_cases hj : j.val < n - k
  · have hi : i.val < n - k := hijv.trans hj
    rw [bonaSmithPerm_apply_lt hk hi] at hlij
    rw [bonaSmithPerm_apply_lt hk hj] at hjli
    by_cases hl : l.val < n - k
    · rw [bonaSmithPerm_apply_lt hk hl] at hlij
      omega
    · rw [bonaSmithPerm_apply_ge hk (le_of_not_gt hl)] at hjli
      omega
  · rw [bonaSmithPerm_apply_ge hk (le_of_not_gt hj),
      bonaSmithPerm_apply_ge hk ((le_of_not_gt hj).trans hjlv.le)] at hjli
    omega

/-- When `n ≤ 2 * k`, `(bonaSmithPerm n k hk) ^ 2` also avoids `312`. -/
theorem bonaSmithPerm_sq_avoidsPattern_perm312 {n k : ℕ} (hk : k ≤ n) (hn2k : n ≤ 2 * k) :
    (bonaSmithPerm n k hk ^ 2).AvoidsPattern PatternPerm.perm312 := by
  rw [avoidsPattern_perm312_iff]
  rintro i j l hij hjl ⟨hjli, hlij⟩
  change ((bonaSmithPerm n k hk ^ 2) j).val < ((bonaSmithPerm n k hk ^ 2) l).val at hjli
  change ((bonaSmithPerm n k hk ^ 2) l).val < ((bonaSmithPerm n k hk ^ 2) i).val at hlij
  have hijv : i.val < j.val := hij
  have hjlv : j.val < l.val := hjl
  rw [bonaSmithPerm_sq_eq hk hn2k i] at hlij
  rw [bonaSmithPerm_sq_eq hk hn2k j] at hjli
  rw [bonaSmithPerm_sq_eq hk hn2k l] at hjli hlij
  split_ifs at hjli hlij with hi1 hi2 hj1 hj2 hl1 hl2 <;> omega

end BonaSmithPerm

section BonaSmithCharacterization

private lemma antitone_ge_of_avoidsPattern_perm312 {n : ℕ} {ω : Perm (Fin n)}
    (hω : ω.AvoidsPattern PatternPerm.perm312) {m : Fin n}
    (hm : ω m = ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt m.isLt) Nat.zero_lt_one⟩)
    {j₁ j₂ : Fin n} (hj₁ : m ≤ j₁) (hj₁₂ : j₁ < j₂) : ω j₂ < ω j₁ := by
  rcases eq_or_lt_of_le hj₁ with hm_eq | hmj₁
  · have hj₂ne : ω j₂ ≠ ω j₁ := fun hEq ↦ hj₁₂.ne (ω.injective hEq.symm)
    have hj₂le : (ω j₂).val ≤ n - 1 := Nat.le_pred_of_lt (ω j₂).isLt
    have hj₁val : (ω j₁).val = n - 1 := congrArg Fin.val (hm_eq ▸ hm)
    exact Fin.lt_def.mpr (lt_of_le_of_ne (hj₁val ▸ hj₂le) (fun hval ↦ hj₂ne (Fin.ext hval)))
  · have hnot : ¬ (ω j₁ < ω j₂ ∧ ω j₂ < ω m) :=
      (avoidsPattern_perm312_iff ω).mp hω m j₁ j₂ hmj₁ hj₁₂
    have hj₂ne : ω j₂ ≠ ω m := fun hEq ↦ (hmj₁.trans hj₁₂).ne (ω.injective hEq.symm)
    have hj₂lt : ω j₂ < ω m := by
      have hmval : (ω m).val = n - 1 := congrArg Fin.val hm
      have hj₂le : (ω j₂).val ≤ n - 1 := Nat.le_pred_of_lt (ω j₂).isLt
      exact Fin.lt_def.mpr (lt_of_le_of_ne (hmval ▸ hj₂le) (fun hval ↦ hj₂ne (Fin.ext hval)))
    have hnotlt : ¬ ω j₁ < ω j₂ := fun h ↦ hnot ⟨h, hj₂lt⟩
    exact lt_of_le_of_ne (le_of_not_gt hnotlt) (fun hEq ↦ hj₁₂.ne (ω.injective hEq.symm))

private lemma sq_lt_of_le_of_lt {n : ℕ} (hn : 0 < n) {ω : Perm (Fin n)}
    (hω2 : (ω ^ 2).AvoidsPattern PatternPerm.perm312)
    {m : Fin n} (hsqm : (ω ^ 2) m = ⟨0, hn⟩)
    {a b : Fin n} (ha : a ≤ m) (hb : m < b) : (ω ^ 2) a < (ω ^ 2) b := by
  have hzero_lt : ∀ {x : Fin n}, m < x → ⟨0, hn⟩ < (ω ^ 2) x := fun {x} hx ↦ by
    have hne : (ω ^ 2) x ≠ ⟨0, hn⟩ := fun hEq ↦ hx.ne ((ω ^ 2).injective (hsqm.trans hEq.symm))
    exact Fin.lt_def.mpr (Nat.pos_of_ne_zero (fun hv ↦ hne (Fin.ext hv)))
  rcases eq_or_lt_of_le ha with hm_eq | ham
  · rw [hm_eq, hsqm]
    exact hzero_lt hb
  · have hmb : (ω ^ 2) m < (ω ^ 2) b := by rw [hsqm]; exact hzero_lt hb
    have hnot : ¬ ((ω ^ 2) m < (ω ^ 2) b ∧ (ω ^ 2) b < (ω ^ 2) a) :=
      (avoidsPattern_perm312_iff (ω ^ 2)).mp hω2 a m b ham hb
    have hba : ¬ (ω ^ 2) b < (ω ^ 2) a := fun h ↦ hnot ⟨hmb, h⟩
    exact lt_of_le_of_ne (le_of_not_gt hba)
      fun hEq ↦ (ham.trans hb).ne ((ω ^ 2).injective hEq)

private lemma sq_le_iff {n : ℕ} (hn : 0 < n) {ω : Perm (Fin n)}
    (hω2 : (ω ^ 2).AvoidsPattern PatternPerm.perm312)
    {m : Fin n} (hsqm : (ω ^ 2) m = ⟨0, hn⟩) :
    ∀ i : Fin n, (ω ^ 2) i ≤ m ↔ i ≤ m := by
  let L : Finset (Fin n) := Finset.univ.filter fun x ↦ x ≤ m
  let B : Finset (Fin n) := Finset.univ.filter fun x ↦ m < x
  have hle_fwd : ∀ a : Fin n, a ≤ m → (ω ^ 2) a ≤ m := by
    intro a ha
    by_contra hgt
    have hagt : m < (ω ^ 2) a := lt_of_not_ge hgt
    have haB : a ∉ B := by simp [B, not_lt_of_ge ha]
    have hsub : (insert a B).image (⇑(ω ^ 2)) ⊆ B := by
      intro y hy
      simp only [Finset.mem_image, Finset.mem_insert, B, Finset.mem_filter,
        Finset.mem_univ, true_and] at hy ⊢
      rcases hy with ⟨x, rfl | hx, rfl⟩
      · exact hagt
      · exact hagt.trans (sq_lt_of_le_of_lt hn hω2 hsqm ha hx)
    exact lt_irrefl B.card (card_lt_of_insert_image_subset (ω ^ 2).injective haB hsub)
  have himg : L.image (⇑(ω ^ 2)) = L := by
    refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_)
      (by rw [Finset.card_image_of_injective _ (ω ^ 2).injective])
    simp only [Finset.mem_image, L, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rcases hy with ⟨x, hx, rfl⟩; exact hle_fwd x hx
  intro i
  refine ⟨fun hi ↦ ?_, hle_fwd i⟩
  have himem : (ω ^ 2) i ∈ L := by simpa [L] using hi
  rw [← himg, Finset.mem_image] at himem
  rcases himem with ⟨a, haL, haEq⟩
  simpa [L, (ω ^ 2).injective haEq] using haL

private lemma bonaSmith_le_mem_B_and_two_mul {n : ℕ} (hn : 0 < n) {ω : Perm (Fin n)}
    (hlast : ω ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = ⟨0, hn⟩)
    (hω : ω.AvoidsPattern PatternPerm.perm312)
    {m : Fin n} (hm_val : ω m = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) (hm_lt : m.val < n - 1)
    (hsq_le : ∀ i : Fin n, (ω ^ 2) i ≤ m ↔ i ≤ m) :
    (∀ i : Fin n, i ≤ m → m < ω i) ∧ n ≤ 2 * (n - 1 - m.val) := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let zero : Fin n := ⟨0, hn⟩
  have hω0_gt : m < ω zero := by
    have hlt := not_le.mp fun hle ↦
      (not_le_of_gt (Fin.lt_def.mpr hm_lt)) ((hsq_le last).mp hle)
    rw [pow_two, mul_apply] at hlt
    simpa [last, zero, hlast] using hlt
  have hω_symm_m_gt : m < ω.symm m := by
    by_contra hle
    have hsq := (hsq_le (ω.symm m)).mpr (le_of_not_gt hle)
    rw [pow_two, mul_apply, ω.apply_symm_apply, hm_val] at hsq
    exact absurd hsq (not_le_of_gt (Fin.lt_def.mpr hm_lt))
  have hL_to_B : ∀ i : Fin n, i ≤ m → m < ω i := by
    intro i him
    rcases eq_or_lt_of_le him with hm_eq | him_lt
    · simpa [hm_eq, hm_val] using Fin.lt_def.mpr hm_lt
    · by_cases hi0 : i = zero
      · subst hi0; exact hω0_gt
      · have h0i : zero < i :=
          Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hv ↦ hi0 (Fin.ext hv))
        by_contra hle
        have hle' : ω i ≤ m := le_of_not_gt hle
        have hne : ω i ≠ m := fun hEq ↦
          (him_lt.trans hω_symm_m_gt).ne ((Equiv.eq_symm_apply ω).mpr hEq)
        have hlt_m : ω i < ω (ω.symm m) := by
          rw [ω.apply_symm_apply]; exact lt_of_le_of_ne hle' hne
        have hm_lt_0 : ω (ω.symm m) < ω zero := by
          rw [ω.apply_symm_apply]; exact hω0_gt
        exact (avoidsPattern_perm312_iff ω).mp hω zero i (ω.symm m)
          h0i (him_lt.trans hω_symm_m_gt) ⟨hlt_m, hm_lt_0⟩
  refine ⟨hL_to_B, ?_⟩
  let L : Finset (Fin n) := Finset.univ.filter fun x ↦ x ≤ m
  let B : Finset (Fin n) := Finset.univ.filter fun x ↦ m < x
  have hL_eq : L = Finset.univ.filter fun x : Fin n ↦ x.val < m.val + 1 := by
    ext x; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ Nat.lt_succ_of_le hx, fun hx ↦ Nat.le_of_lt_succ hx⟩
  have hB_eq : B = Finset.univ.filter fun x : Fin n ↦ m.val + 1 ≤ x.val := by
    ext x; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  have hsub : L.image ω ⊆ B := by
    intro y hy
    simp only [Finset.mem_image, L, B, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rcases hy with ⟨x, hx, rfl⟩; exact hL_to_B x hx
  have hcard := (Finset.card_image_of_injective L ω.injective).symm.trans_le
    (Finset.card_le_card hsub)
  rw [hL_eq, card_filter_val_lt n (m.val + 1) (by omega),
    hB_eq, card_filter_val_ge n (m.val + 1)] at hcard
  omega

private lemma bonaSmith_value_partition {n : ℕ} {ω : Perm (Fin n)} {m : Fin n}
    (hk_le : n - 1 - m.val ≤ n)
    (hanti : ∀ {j₁ j₂ : Fin n}, m ≤ j₁ → j₁ < j₂ → ω j₂ < ω j₁)
    (hsq_le : ∀ i : Fin n, (ω ^ 2) i ≤ m ↔ i ≤ m)
    (hL_to_B : ∀ i : Fin n, i ≤ m → m < ω i) :
    (∀ b : Fin n, b ≤ m → n - 1 - m.val ≤ (ω b).val) ∧
      (∀ a : Fin n, m < a → (ω a).val < n - 1 - m.val) := by
  let k : ℕ := n - 1 - m.val
  have hB_lt_L : ∀ {a b : Fin n}, m < a → b ≤ m → ω a < ω b := by
    intro a b ha hb
    have hωb_gt : m < ω b := hL_to_B b hb
    by_cases hωa : ω a ≤ m
    · exact hωa.trans_lt hωb_gt
    · have hsq_b : ω (ω b) ≤ m := by
        simpa only [pow_two, mul_apply] using (hsq_le b).mpr hb
      have hsq_a : m < ω (ω a) := by
        simpa only [pow_two, mul_apply] using not_le.mp ((hsq_le a).not.mpr (not_le_of_gt ha))
      have hωω : ω (ω b) < ω (ω a) := hsq_b.trans_lt hsq_a
      by_contra hle
      rcases eq_or_lt_of_le (le_of_not_gt hle) with hEq | hlt
      · exact absurd (congrArg ω hEq) hωω.ne
      · exact hωω.not_gt (hanti hωb_gt.le hlt)
  have hL_ge_k : ∀ b : Fin n, b ≤ m → k ≤ (ω b).val := by
    intro b hb; by_contra hlt
    have hblt : (ω b).val < k := lt_of_not_ge hlt
    let B : Finset (Fin n) := Finset.univ.filter fun x ↦ m.val + 1 ≤ x.val
    let K : Finset (Fin n) := Finset.univ.filter fun v ↦ v.val < k
    have hbB : b ∉ B := by simp [B]; omega
    have hsub : (insert b B).image ω ⊆ K := by
      intro v hv
      simp only [Finset.mem_image, Finset.mem_insert, B, K, Finset.mem_filter,
        Finset.mem_univ, true_and] at hv ⊢
      rcases hv with ⟨x, rfl | hx, rfl⟩
      · exact hblt
      · exact (Fin.lt_def.mp (hB_lt_L hx hb)).trans hblt
    have hlt_card := card_lt_of_insert_image_subset ω.injective hbB hsub
    rw [card_filter_val_ge, card_filter_val_lt n k hk_le] at hlt_card; omega
  refine ⟨hL_ge_k, fun a ha ↦ ?_⟩
  by_contra hge
  have hage : k ≤ (ω a).val := le_of_not_gt hge
  let L : Finset (Fin n) := Finset.univ.filter fun x ↦ x.val < m.val + 1
  let Kc : Finset (Fin n) := Finset.univ.filter fun v ↦ k ≤ v.val
  have haL : a ∉ L := by simp [L]; omega
  have hsub : (insert a L).image ω ⊆ Kc := by
    intro v hv
    simp only [Finset.mem_image, Finset.mem_insert, L, Kc, Finset.mem_filter,
      Finset.mem_univ, true_and] at hv ⊢
    rcases hv with ⟨x, rfl | hx, rfl⟩
    · exact hage
    · exact hL_ge_k x (Fin.le_def.mpr (Nat.le_of_lt_succ hx))
  have hlt_card := card_lt_of_insert_image_subset ω.injective haL hsub
  rw [card_filter_val_lt n (m.val + 1) (by omega), card_filter_val_ge] at hlt_card; omega

private lemma bonaSmith_eq_on_gt {n : ℕ} {ω : Perm (Fin n)} {m : Fin n}
    (hk_le : n - 1 - m.val ≤ n)
    (hanti : ∀ {j₁ j₂ : Fin n}, m ≤ j₁ → j₁ < j₂ → ω j₂ < ω j₁)
    (hB_lt_k : ∀ a : Fin n, m < a → (ω a).val < n - 1 - m.val)
    {j : Fin n} (hj : m < j) : (ω j).val = n - 1 - j.val := by
  let k : ℕ := n - 1 - m.val
  have hjk : (ω j).val < k := hB_lt_k j hj
  have hlb : n - 1 - j.val ≤ (ω j).val := by
    let S : Finset (Fin n) := Finset.univ.filter fun x ↦ j.val + 1 ≤ x.val
    let V : Finset (Fin n) := Finset.univ.filter fun v ↦ v.val < (ω j).val
    have hsub : S.image ω ⊆ V := by
      intro v hv
      simp only [Finset.mem_image, S, V, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rcases hv with ⟨x, hx, rfl⟩; exact hanti hj.le hx
    have hcard := (Finset.card_image_of_injective S ω.injective).symm.trans_le
      (Finset.card_le_card hsub)
    rw [card_filter_val_ge, card_filter_val_lt n (ω j).val (ω j).isLt.le] at hcard; omega
  have hub : j.val - (m.val + 1) ≤ k - 1 - (ω j).val := by
    let T : Finset (Fin n) := Finset.univ.filter fun x ↦ m.val + 1 ≤ x.val ∧ x.val < j.val
    let W : Finset (Fin n) := Finset.univ.filter fun v ↦ (ω j).val + 1 ≤ v.val ∧ v.val < k
    have hsub : T.image ω ⊆ W := by
      intro v hv
      simp only [Finset.mem_image, T, W, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rcases hv with ⟨x, ⟨hx1, hx2⟩, rfl⟩
      have hmx : m < x := Fin.lt_def.mpr (by omega)
      exact ⟨Nat.succ_le_of_lt (hanti hmx.le (Fin.lt_def.mpr hx2)), hB_lt_k x hmx⟩
    have hcard := (Finset.card_image_of_injective T ω.injective).symm.trans_le
      (Finset.card_le_card hsub)
    rw [card_filter_val_Ico n (m.val + 1) j.val j.isLt.le,
      card_filter_val_Ico n ((ω j).val + 1) k hk_le] at hcard; omega
  omega

private lemma bonaSmith_strictMono_le {n : ℕ} (hn : 0 < n) {ω : Perm (Fin n)}
    (hω2 : (ω ^ 2).AvoidsPattern PatternPerm.perm312)
    {m : Fin n} (hm_val : ω m = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)
    (hn2k : n ≤ 2 * (n - 1 - m.val))
    (hB_eq : ∀ j : Fin n, m < j → (ω j).val = n - 1 - j.val)
    {a b : Fin n} (hab : a < b) (hbm : b ≤ m) : ω a < ω b := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  rcases eq_or_lt_of_le hbm with hb_eq | hb_lt
  · have hane : ω a ≠ ω b := fun hEq ↦ hab.ne (ω.injective hEq)
    have hale : (ω a).val ≤ n - 1 := Nat.le_pred_of_lt (ω a).isLt
    have hbval : (ω b).val = n - 1 := congrArg Fin.val (hb_eq ▸ hm_val)
    exact Fin.lt_def.mpr (lt_of_le_of_ne (hbval ▸ hale) fun hval ↦ hane (Fin.ext hval))
  · let k : ℕ := n - 1 - m.val
    let kIdx : Fin n := ⟨k, by omega⟩
    let x : Fin n := ⟨n - 1 - b.val, by omega⟩
    let y : Fin n := ⟨n - 1 - a.val, by omega⟩
    have hbv : b.val < m.val := hb_lt
    have habv : a.val < b.val := hab
    have hkx : kIdx < x := Fin.lt_def.mpr (by dsimp [kIdx, x, k]; omega)
    have hxy : x < y := Fin.lt_def.mpr (by dsimp [x, y]; omega)
    have hωkIdx : ω kIdx = m := Fin.ext <| by
      rw [hB_eq kIdx (Fin.lt_def.mpr (by dsimp [kIdx, k]; omega))]; dsimp [kIdx, k]; omega
    have hωx : ω x = b := Fin.ext <| by
      rw [hB_eq x (Fin.lt_def.mpr (by dsimp [x]; omega))]; dsimp [x]; omega
    have hωy : ω y = a := Fin.ext <| by
      rw [hB_eq y (Fin.lt_def.mpr (by dsimp [y]; omega))]; dsimp [y]; omega
    have hsq_k : (ω ^ 2) kIdx = last := by rw [pow_two, mul_apply, hωkIdx, hm_val]
    have hsq_x : (ω ^ 2) x = ω b := by rw [pow_two, mul_apply, hωx]
    have hsq_y : (ω ^ 2) y = ω a := by rw [pow_two, mul_apply, hωy]
    have hωa_lt : ω a < last := by
      have hane : ω a ≠ last := fun hEq ↦ (hab.trans hb_lt).ne
        (ω.injective (hEq.trans hm_val.symm))
      exact Fin.lt_def.mpr (lt_of_le_of_ne (Nat.le_pred_of_lt (ω a).isLt)
        fun hval ↦ hane (Fin.ext hval))
    have hnot := (avoidsPattern_perm312_iff (ω ^ 2)).mp hω2 kIdx x y hkx hxy
    rw [hsq_k, hsq_x, hsq_y] at hnot
    have hnba : ¬ ω b < ω a := fun h ↦ hnot ⟨h, hωa_lt⟩
    exact lt_of_le_of_ne (le_of_not_gt hnba) fun hEq ↦ hab.ne (ω.injective hEq)

private lemma bonaSmith_eq_on_le {n : ℕ} {ω : Perm (Fin n)} {m : Fin n}
    (hL_ge_k : ∀ b : Fin n, b ≤ m → n - 1 - m.val ≤ (ω b).val)
    (hmono : ∀ {a b : Fin n}, a < b → b ≤ m → ω a < ω b)
    {i : Fin n} (hi : i ≤ m) : (ω i).val = (n - 1 - m.val) + i.val := by
  let k : ℕ := n - 1 - m.val
  have hik : k ≤ (ω i).val := hL_ge_k i hi
  have hlb : i.val ≤ (ω i).val - k := by
    let S : Finset (Fin n) := Finset.univ.filter fun x ↦ x.val < i.val
    let V : Finset (Fin n) := Finset.univ.filter fun v ↦ k ≤ v.val ∧ v.val < (ω i).val
    have hsub : S.image ω ⊆ V := by
      intro v hv
      simp only [Finset.mem_image, S, V, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rcases hv with ⟨x, hx, rfl⟩
      exact ⟨hL_ge_k x ((Fin.le_def.mpr (Nat.le_of_lt hx)).trans hi),
        hmono (Fin.lt_def.mpr hx) hi⟩
    have hcard := (Finset.card_image_of_injective S ω.injective).symm.trans_le
      (Finset.card_le_card hsub)
    rw [card_filter_val_lt n i.val i.isLt.le,
      card_filter_val_Ico n k (ω i).val (ω i).isLt.le] at hcard; omega
  have hub : m.val - i.val ≤ n - 1 - (ω i).val := by
    let T : Finset (Fin n) := Finset.univ.filter fun x ↦ i.val + 1 ≤ x.val ∧ x.val < m.val + 1
    let W : Finset (Fin n) := Finset.univ.filter fun v ↦ (ω i).val + 1 ≤ v.val ∧ v.val < n
    have hsub : T.image ω ⊆ W := by
      intro v hv
      simp only [Finset.mem_image, T, W, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rcases hv with ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨Nat.succ_le_of_lt (hmono (Fin.lt_def.mpr (by omega)) (Fin.le_def.mpr (by omega))),
        (ω x).isLt⟩
    have hcard := (Finset.card_image_of_injective T ω.injective).symm.trans_le
      (Finset.card_le_card hsub)
    rw [card_filter_val_Ico n (i.val + 1) (m.val + 1) (by omega),
      card_filter_val_Ico n ((ω i).val + 1) n le_rfl] at hcard; omega
  omega

private lemma bonaSmith_forward_of_two_le {n : ℕ} (hn2 : 2 ≤ n) {ω : Perm (Fin n)}
    (hlast : ω ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ = ⟨0, by omega⟩)
    (hω : ω.AvoidsPattern PatternPerm.perm312)
    (hω2 : (ω ^ 2).AvoidsPattern PatternPerm.perm312) :
    ∃ (k : ℕ) (hk : k ≤ n), n ≤ 2 * k ∧ ω = bonaSmithPerm n k hk := by
  have hn : 0 < n := by omega
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let m : Fin n := ω.symm last
  have hm_val : ω m = last := ω.apply_symm_apply last
  have hm_ne_last : m ≠ last := fun hm_eq ↦ by
    have h0v := congrArg Fin.val (hm_val.symm.trans ((congrArg ω hm_eq).trans hlast))
    change n - 1 = 0 at h0v; omega
  have hm_lt : m.val < n - 1 :=
    lt_of_le_of_ne (Nat.le_pred_of_lt m.isLt) fun h ↦ hm_ne_last (Fin.ext h)
  let k : ℕ := n - 1 - m.val
  have hk_le : k ≤ n := by omega
  have hsqm : (ω ^ 2) m = ⟨0, hn⟩ := by rw [pow_two, mul_apply, hm_val]; exact hlast
  have hanti : ∀ {j₁ j₂ : Fin n}, m ≤ j₁ → j₁ < j₂ → ω j₂ < ω j₁ := fun hj₁ hj₁₂ ↦
    antitone_ge_of_avoidsPattern_perm312 hω hm_val hj₁ hj₁₂
  have hsq_le : ∀ i : Fin n, (ω ^ 2) i ≤ m ↔ i ≤ m := sq_le_iff hn hω2 hsqm
  obtain ⟨hL_to_B, hn2k⟩ := bonaSmith_le_mem_B_and_two_mul hn hlast hω hm_val hm_lt hsq_le
  obtain ⟨hL_ge_k, hB_lt_k⟩ := bonaSmith_value_partition hk_le hanti hsq_le hL_to_B
  have hB_eq : ∀ j : Fin n, m < j → (ω j).val = n - 1 - j.val := fun j hj ↦
    bonaSmith_eq_on_gt hk_le hanti hB_lt_k hj
  have hmono : ∀ {a b : Fin n}, a < b → b ≤ m → ω a < ω b := fun hab hbm ↦
    bonaSmith_strictMono_le hn hω2 hm_val hn2k hB_eq hab hbm
  refine ⟨k, hk_le, hn2k, ?_⟩
  ext i
  by_cases hi : i.val < n - k
  · rw [bonaSmithPerm_apply_lt hk_le hi]
    exact bonaSmith_eq_on_le hL_ge_k hmono (Fin.le_def.mpr (by omega))
  · rw [bonaSmithPerm_apply_ge hk_le (le_of_not_gt hi)]
    exact hB_eq i (Fin.lt_def.mpr (by omega))

/-- Bóna–Smith characterization of strongly `312`-avoiding permutations ending in `0`:
for `0 < n` and `ω : Perm (Fin n)` with `ω (n - 1) = 0`, both `ω` and `ω ^ 2` avoid `312` if
and only if `ω = bonaSmithPerm n k hk` for some `k ≤ n` with `n ≤ 2 * k`. -/
theorem avoidsPattern_perm312_and_sq_last_eq_zero_iff {n : ℕ} (hn : 0 < n)
    {ω : Perm (Fin n)} (hlast : ω ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = ⟨0, hn⟩) :
    ω.AvoidsPattern PatternPerm.perm312 ∧ (ω ^ 2).AvoidsPattern PatternPerm.perm312 ↔
      ∃ (k : ℕ) (hk : k ≤ n), n ≤ 2 * k ∧ ω = bonaSmithPerm n k hk := by
  constructor
  · rintro ⟨hω, hω2⟩
    by_cases hn1 : n = 1
    · subst hn1
      exact ⟨1, le_rfl, by decide, Subsingleton.elim ω (bonaSmithPerm 1 1 le_rfl)⟩
    · exact bonaSmith_forward_of_two_le (by omega) hlast hω hω2
  · rintro ⟨k, hk, hn2k, rfl⟩
    exact ⟨bonaSmithPerm_avoidsPattern_perm312 hk,
      bonaSmithPerm_sq_avoidsPattern_perm312 hk hn2k⟩

/-- `Fin.last m` variant of `avoidsPattern_perm312_and_sq_last_eq_zero_iff`. -/
theorem avoidsPattern_perm312_and_sq_fin_last_eq_zero_iff {m : ℕ}
    {ω : Perm (Fin (m + 1))} (hlast : ω (Fin.last m) = 0) :
    ω.AvoidsPattern PatternPerm.perm312 ∧ (ω ^ 2).AvoidsPattern PatternPerm.perm312 ↔
      ∃ (k : ℕ) (hk : k ≤ m + 1), m + 1 ≤ 2 * k ∧ ω = bonaSmithPerm (m + 1) k hk :=
  avoidsPattern_perm312_and_sq_last_eq_zero_iff (Nat.succ_pos m) hlast

end BonaSmithCharacterization

section Enumeration

/-- Exact enumeration of strongly `312`-avoiding permutations on `Fin n` ending in `0`:
the count is `1` when `n = 1` and `n - (n + 1) / 2` for `n ≥ 2`. -/
theorem card_filter_avoidsPattern_perm312_sq_last_eq_zero {n : ℕ} (hn : 0 < n) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦
      ω ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = ⟨0, hn⟩ ∧
      ω.AvoidsPattern PatternPerm.perm312 ∧
      (ω ^ 2).AvoidsPattern PatternPerm.perm312).card =
        if n = 1 then 1 else n - (n + 1) / 2 := by
  by_cases hn1 : n = 1
  · subst hn1
    simp only [↓reduceIte]
    have hfilt : Finset.univ.filter (fun ω : Perm (Fin 1) ↦
        ω ⟨1 - 1, Nat.sub_lt Nat.one_pos Nat.zero_lt_one⟩ = ⟨0, Nat.one_pos⟩ ∧
        ω.AvoidsPattern PatternPerm.perm312 ∧
        (ω ^ 2).AvoidsPattern PatternPerm.perm312) = {1} := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Subsingleton.elim ω 1, iff_true]
      refine ⟨Fin.ext rfl, avoidsPattern_of_lt _ (by decide), avoidsPattern_of_lt _ (by decide)⟩
    rw [hfilt, Finset.card_singleton]
  · simp only [hn1, ↓reduceIte]
    have hn2 : 2 ≤ n := by omega
    rw [← Nat.card_Ico ((n + 1) / 2) n]
    symm
    refine Finset.card_bij
      (fun k hk ↦ bonaSmithPerm n k (Finset.mem_Ico.mp hk).2.le) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      have hkn : k ≤ n := hk.2.le
      have hn2k : n ≤ 2 * k := by omega
      have hk1 : 1 ≤ k := by omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨bonaSmithPerm_last_eq_zero hn hk1 hkn,
        bonaSmithPerm_avoidsPattern_perm312 hkn,
        bonaSmithPerm_sq_avoidsPattern_perm312 hkn hn2k⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Ico] at hk₁ hk₂
      exact bonaSmithPerm_injective_on hk₁.2 hk₂.2 heq
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      rcases hω with ⟨hlast, h312, hsq312⟩
      rcases (avoidsPattern_perm312_and_sq_last_eq_zero_iff hn hlast).mp
          ⟨h312, hsq312⟩ with ⟨k, hk, hn2k, rfl⟩
      by_cases hk_lt : k < n
      · refine ⟨k, Finset.mem_Ico.mpr ⟨by omega, hk_lt⟩, rfl⟩
      · have hkn : k = n := by omega
        refine ⟨n - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [bonaSmithPerm_sub_one_eq_revPerm hn, bonaSmithPerm_congr_param (hk₂ := le_rfl) hkn,
          bonaSmithPerm_n_eq_revPerm]

/-- Enumeration of strongly `312`-avoiding permutations on `Fin n` ending in `0` for `n ≥ 2`. -/
theorem card_filter_avoidsPattern_perm312_sq_last_eq_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦
      ω ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ = ⟨0, by omega⟩ ∧
      ω.AvoidsPattern PatternPerm.perm312 ∧
      (ω ^ 2).AvoidsPattern PatternPerm.perm312).card = n - (n + 1) / 2 := by
  have h := card_filter_avoidsPattern_perm312_sq_last_eq_zero (by omega : 0 < n)
  simpa [show n ≠ 1 by omega] using h

/-- Ceiling form of `card_filter_avoidsPattern_perm312_sq_last_eq_zero` using
`Nat.ceil ((n : ℚ) / 2)`. -/
theorem card_filter_avoidsPattern_perm312_sq_last_eq_zero_eq_sub_ceil {n : ℕ} (hn : 0 < n) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦
      ω ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = ⟨0, hn⟩ ∧
      ω.AvoidsPattern PatternPerm.perm312 ∧
      (ω ^ 2).AvoidsPattern PatternPerm.perm312).card =
        if n = 1 then 1 else n - Nat.ceil ((n : ℚ) / 2) := by
  rw [card_filter_avoidsPattern_perm312_sq_last_eq_zero hn, nat_ceil_div_two_eq]

/-- Ceiling form of `card_filter_avoidsPattern_perm312_sq_last_eq_zero_of_two_le` for `n ≥ 2`. -/
theorem card_filter_avoidsPattern_perm312_sq_last_eq_zero_of_two_le_eq_sub_ceil
    {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter fun ω : Perm (Fin n) ↦
      ω ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ = ⟨0, by omega⟩ ∧
      ω.AvoidsPattern PatternPerm.perm312 ∧
      (ω ^ 2).AvoidsPattern PatternPerm.perm312).card =
        n - Nat.ceil ((n : ℚ) / 2) := by
  rw [card_filter_avoidsPattern_perm312_sq_last_eq_zero_of_two_le hn, nat_ceil_div_two_eq]

/-- `Fin.last m` variant of `card_filter_avoidsPattern_perm312_sq_last_eq_zero`. -/
theorem card_filter_avoidsPattern_perm312_sq_fin_last_eq_zero (m : ℕ) :
    (Finset.univ.filter fun ω : Perm (Fin (m + 1)) ↦
      ω (Fin.last m) = 0 ∧
      ω.AvoidsPattern PatternPerm.perm312 ∧
      (ω ^ 2).AvoidsPattern PatternPerm.perm312).card =
        if m = 0 then 1 else (m + 1) - (m + 2) / 2 := by
  have h := card_filter_avoidsPattern_perm312_sq_last_eq_zero (Nat.succ_pos m)
  have hlast_eq : Fin.last m = ⟨(m + 1) - 1, Nat.sub_lt (Nat.succ_pos m) Nat.zero_lt_one⟩ :=
    Fin.ext rfl
  have hzero_eq : (0 : Fin (m + 1)) = ⟨0, Nat.succ_pos m⟩ := Fin.ext rfl
  rw [hlast_eq, hzero_eq, h]
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte]
  · have hm1 : m + 1 ≠ 1 := by omega
    simp only [hm, hm1, ↓reduceIte]

end Enumeration

section StrongAvoidanceWitnesses

/-- Base witness on `Fin 1`: the identity permutation (`= bonaSmithPerm 1 1 _`) ends in `0` and
both it and its square avoid `312`, with exact filter cardinality `1`. -/
theorem strong_312_witness_fin1 :
    (1 : Perm (Fin 1)) (Fin.last 0) = 0 ∧
      (1 : Perm (Fin 1)).AvoidsPattern PatternPerm.perm312 ∧
      ((1 : Perm (Fin 1)) ^ 2).AvoidsPattern PatternPerm.perm312 ∧
      (Finset.univ.filter fun ω : Perm (Fin 1) ↦
        ω (Fin.last 0) = 0 ∧
        ω.AvoidsPattern PatternPerm.perm312 ∧
        (ω ^ 2).AvoidsPattern PatternPerm.perm312).card = 1 := by
  decide

/-- Separation witness on `Fin 4`: `bonaSmithPerm 4 2 _` (`3421`) ends in `0` and strongly avoids
`312`, whereas `2431` (`Equiv.swap 0 1 * Equiv.swap 1 3`) ends in `0` and avoids `312` yet its
square contains `312`; the strongly `312`-avoiding permutations ending in `0` have cardinality
`2`. -/
theorem strong_312_witness_fin4 :
    bonaSmithPerm 4 2 (by decide) (Fin.last 3) = 0 ∧
      (bonaSmithPerm 4 2 (by decide)).AvoidsPattern PatternPerm.perm312 ∧
      ((bonaSmithPerm 4 2 (by decide)) ^ 2).AvoidsPattern PatternPerm.perm312 ∧
      (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 3 : Perm (Fin 4)) (Fin.last 3) = 0 ∧
      (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 3).AvoidsPattern PatternPerm.perm312 ∧
      ¬ ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 3) ^ 2).AvoidsPattern PatternPerm.perm312 ∧
      (∀ i : Fin 4,
        ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 3 : Perm (Fin 4)) i).val =
          ([1, 3, 2, 0] : List ℕ)[i.val]) ∧
      (Finset.univ.filter fun ω : Perm (Fin 4) ↦
        ω (Fin.last 3) = 0 ∧
        ω.AvoidsPattern PatternPerm.perm312 ∧
        (ω ^ 2).AvoidsPattern PatternPerm.perm312).card = 2 := by
  decide

/-- Separation witness on `Fin 5`: `bonaSmithPerm 5 3 _` (`45321`) ends in `0` and strongly avoids
`312`, whereas `43521` (`swap 0 3 * swap 3 1 * swap 1 2 * swap 2 4`) ends in `0` and avoids `312`
yet its square contains `312`. -/
theorem strong_312_witness_fin5 :
    bonaSmithPerm 5 3 (by decide) (Fin.last 4) = 0 ∧
      (bonaSmithPerm 5 3 (by decide)).AvoidsPattern PatternPerm.perm312 ∧
      ((bonaSmithPerm 5 3 (by decide)) ^ 2).AvoidsPattern PatternPerm.perm312 ∧
      (Equiv.swap (0 : Fin 5) 3 * Equiv.swap 3 1 * Equiv.swap 1 2 * Equiv.swap 2 4 : Perm (Fin 5))
          (Fin.last 4) = 0 ∧
      (Equiv.swap (0 : Fin 5) 3 * Equiv.swap 3 1 * Equiv.swap 1 2 * Equiv.swap 2 4).AvoidsPattern
        PatternPerm.perm312 ∧
      ¬ ((Equiv.swap (0 : Fin 5) 3 * Equiv.swap 3 1 * Equiv.swap 1 2 * Equiv.swap 2 4) ^
          2).AvoidsPattern PatternPerm.perm312 ∧
      (∀ i : Fin 5,
        ((Equiv.swap (0 : Fin 5) 3 * Equiv.swap 3 1 * Equiv.swap 1 2 * Equiv.swap 2 4 :
            Perm (Fin 5)) i).val = ([3, 2, 4, 1, 0] : List ℕ)[i.val]) := by
  decide

end StrongAvoidanceWitnesses

end Equiv.Perm
