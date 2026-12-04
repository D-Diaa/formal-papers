module

public import PaperLib.SetTheory.Game.SchmidtGame.Defs

import PaperLib.SetTheory.Game.SchmidtGame.Perfect

/-!
# Trivial and Non-Trivial Parameter Regimes in Schmidt's Game

This module classifies the parameter square `(0, 1)^2` of W. M. Schmidt's one-dimensional `(α, β)`
intersection game on `ℝ` along the threshold curves `α = 2 - 1 / β` and `β = 2 - 1 / α`:

1. **Non-trivial parameter regime and disjointness of the trivial regimes** (`IsNontrivialParams`,
   `isNontrivialParams_iff_not_trivial`, `not_le_two_sub_one_div_and_symm`): within `(0, 1)^2`, the
   first trivial regime `α ≤ 2 - 1 / β` and the second trivial regime `β ≤ 2 - 1 / α` are disjoint
   (forcing `1 / 2 < β`, `α < β` and `1 / 2 < α`, `β < α`, respectively), and their complement in
   `(0, 1)^2` is the non-trivial parameter regime `IsNontrivialParams α β`.
2. **First trivial regime (`α ≤ 2 - 1 / β`)**: Alice pins a single dense point `x ∈ T` inside the
   central buffer `[b_n⁻ + α/2 * L_n, b_n⁺ - α/2 * L_n]`, so every dense subset of `ℝ` is
   `(α, β)`-winning (`isWinning_of_dense_of_le_two_sub_one_div`), `IsWinning α β T ↔ Dense T`
   (`isWinning_iff_dense_of_le_two_sub_one_div`), every subset of `ℝ` is `(α, β)`-determined
   (`isDetermined_of_le_two_sub_one_div`), and these properties sharply characterize
   `α ≤ 2 - 1 / β` (`forall_dense_isWinning_iff`, `le_two_sub_one_div_right_tfae`).
3. **Fixed-interval forced-complement obstruction (`β ≤ 2 - 1 / α`)**: if `y ∉ T` satisfies
   `|y - B₀.center| ≤ (α - 1/2 - αβ/2) * B₀.length` (equivalently endpoint margin
   `1 - α + αβ/2`), Bob has a legal strategy from `B₀` forcing `⋂ n, (B n).toSet = {y}`
   (`exists_isLegalBobStrategy_iInter_eq_singleton`, `not_isWinningFrom_of_mem_forced_compl`,
   `not_isWinningFrom_of_forced_compl_margin`, `isLosing_of_mem_forced_compl`).
4. **Second trivial regime (`β ≤ 2 - 1 / α`) and co-countable winning above `2 - 1 / α`**: when
   `β ≤ 2 - 1 / α`, every `T ≠ Set.univ` is `(α, β)`-losing
   (`isLosing_of_ne_univ_of_le_two_sub_one_div`), `IsWinning α β T ↔ T = Set.univ`
   (`isWinning_iff_eq_univ_of_le_two_sub_one_div`), and every subset of `ℝ` is `(α, β)`-determined
   (`isDetermined_of_le_two_sub_one_div_left`). When `2 - 1 / α < β`, Alice dodges any countable
   complement in `M`-turn flush blocks (`isWinning_of_countable_compl`,
   `isWinning_compl_singleton`), yielding `forall_ne_univ_isLosing_iff`,
   `forall_isWinning_iff_eq_univ`, and `le_two_sub_one_div_tfae`.

## Main definitions
- `IsNontrivialParams`: non-trivial parameter region `0 < α, β < 1` with `2 - 1 / β < α` and
  `2 - 1 / α < β`.

## Main results
- `isNontrivialParams_iff_not_trivial`, `IsNontrivialParams.symm`, `isNontrivialParams_comm`,
  `not_le_two_sub_one_div_and_symm`, `one_half_lt_of_pos_of_le_two_sub_one_div`,
  `lt_of_lt_one_of_le_two_sub_one_div`.
- `isWinningFrom_of_dense_of_le_two_sub_one_div`, `isWinning_of_dense_of_le_two_sub_one_div`,
  `isWinning_of_dense_of_lt`, `isWinning_iff_dense_of_le_two_sub_one_div`,
  `isDetermined_of_le_two_sub_one_div`, `forall_dense_isWinning_iff`,
  `forall_isWinning_iff_dense`, `le_two_sub_one_div_right_tfae`.
- `abs_sub_center_le_iff_forced_compl_margin`, `exists_isLegalBobStrategy_iInter_eq_singleton`,
  `not_isWinningFrom_of_mem_forced_compl`, `not_isWinningFrom_of_forced_compl_margin`,
  `isLosing_of_mem_forced_compl`.
- `isLosing_of_ne_univ_of_le_two_sub_one_div`, `isWinning_iff_eq_univ_of_le_two_sub_one_div`,
  `isDetermined_of_le_two_sub_one_div_left`, `isWinning_of_countable_compl`,
  `isWinning_compl_singleton`, `forall_ne_univ_isLosing_iff`, `forall_isWinning_iff_eq_univ`,
  `le_two_sub_one_div_tfae`.

## References
- W. M. Schmidt, *On Badly Approximable Numbers and Certain Games*,
  Trans. Amer. Math. Soc. 123 (1966), 178–199, doi:10.1090/s0002-9947-1966-0195595-4.
- W. M. Schmidt, *Diophantine Approximation*, Lecture Notes in Mathematics 785,
  Springer-Verlag, Berlin, 1980, doi:10.1007/bfb0087376.
- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer-Verlag, New York, 1995, doi:10.1007/978-1-4612-4190-4.
-/

public section

namespace PaperLib.SchmidtGame

open scoped Topology

/-! ### Non-trivial parameter regime and disjointness of the two trivial regimes -/

section Params

/-- A parameter pair `(α, β)` lies in the non-trivial parameter regime of Schmidt's game if
`0 < α < 1`, `0 < β < 1`, `2 - 1 / β < α`, and `2 - 1 / α < β`. -/
def IsNontrivialParams (α β : ℝ) : Prop :=
  0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ 2 - 1 / β < α ∧ 2 - 1 / α < β

/-- Definitional equality for `IsNontrivialParams`. -/
theorem isNontrivialParams_def (α β : ℝ) :
    IsNontrivialParams α β =
      (0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ 2 - 1 / β < α ∧ 2 - 1 / α < β) := by rfl

/-- Logical characterization of `IsNontrivialParams`. -/
@[grind =] theorem isNontrivialParams_iff (α β : ℝ) :
    IsNontrivialParams α β ↔
      0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ 2 - 1 / β < α ∧ 2 - 1 / α < β := .rfl

/-- Equivalent formulation of `IsNontrivialParams` as membership in `(0, 1)^2` outside both trivial
regimes `α ≤ 2 - 1 / β` and `β ≤ 2 - 1 / α`. -/
theorem isNontrivialParams_iff_not_trivial (α β : ℝ) :
    IsNontrivialParams α β ↔
      0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ ¬ (α ≤ 2 - 1 / β) ∧ ¬ (β ≤ 2 - 1 / α) := by
  simp only [isNontrivialParams_iff, not_le]

/-- Symmetry of the non-trivial parameter regime in `(α, β)`. -/
theorem IsNontrivialParams.symm {α β : ℝ} (h : IsNontrivialParams α β) :
    IsNontrivialParams β α := by
  rcases (isNontrivialParams_iff α β).mp h with ⟨hα0, hα1, hβ0, hβ1, h1, h2⟩
  exact (isNontrivialParams_iff β α).mpr ⟨hβ0, hβ1, hα0, hα1, h2, h1⟩

/-- Commutativity equivalence for `IsNontrivialParams`. -/
theorem isNontrivialParams_comm (α β : ℝ) :
    IsNontrivialParams α β ↔ IsNontrivialParams β α :=
  ⟨IsNontrivialParams.symm, IsNontrivialParams.symm⟩

private lemma mul_le_two_mul_sub_one_iff {a b : ℝ} (hb0 : 0 < b) :
    a ≤ 2 - 1 / b ↔ a * b ≤ 2 * b - 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm := mul_le_mul_of_nonneg_right h hb0.le
    have h1 : (2 - 1 / b) * b = 2 * b - 1 := by field_simp [hb0.ne']
    linarith
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hb0]
    linarith

/-- Within `(0, 1)^2`, the two trivial parameter regimes `α ≤ 2 - 1 / β` and `β ≤ 2 - 1 / α` are
disjoint (`(1 - α) * (1 - β) > 0` obstructs `1 + α * β ≤ α + β`). -/
theorem not_le_two_sub_one_div_and_symm {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ¬ (α ≤ 2 - 1 / β ∧ β ≤ 2 - 1 / α) := by
  rintro ⟨h1, h2⟩
  have hm1 : α * β ≤ 2 * β - 1 := (mul_le_two_mul_sub_one_iff hβ0).mp h1
  have hm2 : β * α ≤ 2 * α - 1 := (mul_le_two_mul_sub_one_iff hα0).mp h2
  have hprod : 0 < (1 - α) * (1 - β) := mul_pos (sub_pos.mpr hα1) (sub_pos.mpr hβ1)
  nlinarith

/-- If `0 < a`, `0 < b`, and `a ≤ 2 - 1 / b`, then `1 / 2 < b`. -/
theorem one_half_lt_of_pos_of_le_two_sub_one_div {a b : ℝ}
    (ha0 : 0 < a) (hb0 : 0 < b) (hle : a ≤ 2 - 1 / b) : 1 / 2 < b := by
  have hm : a * b ≤ 2 * b - 1 := (mul_le_two_mul_sub_one_iff hb0).mp hle
  have hab : 0 < a * b := mul_pos ha0 hb0
  linarith

/-- If `0 < b < 1` and `a ≤ 2 - 1 / b`, then `a < b`. -/
theorem lt_of_lt_one_of_le_two_sub_one_div {a b : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hle : a ≤ 2 - 1 / b) : a < b := by
  have hm : a * b ≤ 2 * b - 1 := (mul_le_two_mul_sub_one_iff hb0).mp hle
  have hsq : 0 < (1 - b) ^ 2 := sq_pos_of_pos (sub_pos.mpr hb1)
  have hlt : a * b < b * b := by nlinarith
  exact lt_of_mul_lt_mul_right hlt hb0.le

/-- Concrete witness: `(1 / 2, 1 / 2)` lies in the non-trivial parameter regime. -/
theorem isNontrivialParams_half_half : IsNontrivialParams (1 / 2) (1 / 2) := by
  rw [isNontrivialParams_iff]; norm_num

/-- Concrete negative witness: `(1 / 4, 3 / 4)` lies in `(0, 1)^2` (inside the first trivial regime
`1 / 4 ≤ 2 - 4 / 3 = 2 / 3`), hence outside the non-trivial parameter regime. -/
theorem not_isNontrivialParams_one_fourth_three_fourths :
    ¬ IsNontrivialParams (1 / 4) (3 / 4) := by
  rw [isNontrivialParams_iff]; norm_num

/-- Existential witness that the non-trivial parameter regime is nonempty. -/
theorem exists_isNontrivialParams : ∃ α β : ℝ, IsNontrivialParams α β :=
  ⟨1 / 2, 1 / 2, isNontrivialParams_half_half⟩

/-- Existential witness inside `(0, 1)^2` outside the non-trivial parameter regime. -/
theorem exists_not_isNontrivialParams :
    ∃ α β : ℝ, 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ ¬ IsNontrivialParams α β :=
  ⟨1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
    not_isNontrivialParams_one_fourth_three_fourths⟩

end Params

/-! ### Internal single-move helpers -/

section MoveHelpers

private lemma isLegalMove_ofCenterLength_of_margins {r x : ℝ} {I : Interval}
    (hr0 : 0 < r) (hI : IsPosInterval I)
    (hl : I.left + r / 2 * I.length ≤ x) (hr : x ≤ I.right - r / 2 * I.length) :
    IsLegalMove r I (Interval.ofCenterLength x (r * I.length)) := by
  have hpos : 0 < r * I.length := mul_pos hr0 hI.length_pos
  rw [isLegalMove_iff, isPosInterval_iff, Interval.length_ofCenterLength]
  refine ⟨hpos, ?_, rfl⟩
  rw [Interval.toSet_subset_toSet_iff_of_length_nonneg
    (by rw [Interval.length_ofCenterLength]; exact hpos.le)]
  rw [Interval.left_ofCenterLength, Interval.right_ofCenterLength]
  exact ⟨by linarith, by linarith⟩

private lemma isLegalMove_ofCenterLength_center {r : ℝ} {I : Interval}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hI : IsPosInterval I) :
    IsLegalMove r I (Interval.ofCenterLength I.center (r * I.length)) := by
  have hpos : 0 < r * I.length := mul_pos hr0 hI.length_pos
  have hle : r * I.length ≤ I.length := mul_le_of_le_one_left hI.length_nonneg hr1
  rw [isLegalMove_iff, isPosInterval_iff, Interval.length_ofCenterLength]
  exact ⟨hpos, Interval.ofCenterLength_center_subset hle, rfl⟩

private lemma isPosInterval_last_of_isLegalBobPrefix {α β : ℝ} {n : ℕ}
    {B : Fin (n + 1) → Interval} {A : Fin n → Interval}
    (hpre : IsLegalBobPrefix α β n B A) : IsPosInterval (B (Fin.last n)) := by
  have h := (isLegalBobPrefix_iff α β n B A).mp hpre
  cases n with
  | zero => exact h.1
  | succ m => exact ((isLegalMove_iff β _ _).mp (h.2.2 (Fin.last m))).1

private noncomputable def pinPointMove (r x : ℝ) (I : Interval) : Interval :=
  if I.left + r / 2 * I.length ≤ x ∧ x ≤ I.right - r / 2 * I.length then
    Interval.ofCenterLength x (r * I.length)
  else
    Interval.ofCenterLength I.center (r * I.length)

private lemma isLegalMove_pinPointMove {r : ℝ} (x : ℝ) {I : Interval}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hI : IsPosInterval I) :
    IsLegalMove r I (pinPointMove r x I) := by
  dsimp only [pinPointMove]
  split_ifs with hm
  · exact isLegalMove_ofCenterLength_of_margins hr0 hI hm.1 hm.2
  · exact isLegalMove_ofCenterLength_center hr0 hr1 hI

private lemma pinPointMove_eq_of_margins {r x : ℝ} {I : Interval}
    (hl : I.left + r / 2 * I.length ≤ x) (hr : x ≤ I.right - r / 2 * I.length) :
    pinPointMove r x I = Interval.ofCenterLength x (r * I.length) := by
  dsimp only [pinPointMove]
  simp only [hl, hr, and_self, ↓reduceIte]

end MoveHelpers

/-! ### First trivial regime: `α ≤ 2 - 1 / β` and dense winning sets -/

section FirstTrivialRegime

/-- Fixed-start version of the first trivial regime: if `0 < α < 1`, `0 < β < 1`, `α ≤ 2 - 1 / β`,
`B₀` has positive length, and `T` is dense in `ℝ`, then `T` is `(α, β, B₀)`-winning. -/
theorem isWinningFrom_of_dense_of_le_two_sub_one_div
    {α β : ℝ} {B₀ : Interval} {T : Set ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hle : α ≤ 2 - 1 / β) (hB₀ : IsPosInterval B₀) (hdense : Dense T) :
    IsWinningFrom α β B₀ T := by
  have hL0 : 0 < B₀.length := hB₀.length_pos
  have hB₀_len : B₀.length = B₀.right - B₀.left := Interval.length_def B₀
  have hopen_ne : (Set.Ioo (B₀.left + α / 2 * B₀.length)
      (B₀.right - α / 2 * B₀.length)).Nonempty := by
    rw [Set.nonempty_Ioo]
    have hpos : 0 < (1 - α) * B₀.length := mul_pos (sub_pos.mpr hα1) hL0
    linarith
  obtain ⟨x, hxIoo, hxT⟩ := hdense.inter_open_nonempty _ isOpen_Ioo hopen_ne
  rw [Set.mem_Ioo] at hxIoo
  let τ : AliceStrategy := fun n B ↦ pinPointMove α x (B (Fin.last n))
  rw [isWinningFrom_iff]
  refine ⟨τ, (isWinningAliceStrategyFrom_iff α β B₀ T τ).mpr ⟨?_, ?_⟩⟩
  · rw [isLegalAliceStrategyFrom_iff]
    intro n B _ hpre
    exact isLegalMove_pinPointMove x hα0 hα1.le (isPosInterval_last_of_isLegalBobPrefix hpre)
  · intro B hB0 hplay
    have hm : α * β ≤ 2 * β - 1 := (mul_le_two_mul_sub_one_iff hβ0).mp hle
    have hinv : ∀ n : ℕ, (B n).left + α / 2 * (B n).length ≤ x ∧
        x ≤ (B n).right - α / 2 * (B n).length := by
      intro n
      induction n with
      | zero => rw [hB0]; exact ⟨hxIoo.1.le, hxIoo.2.le⟩
      | succ n ih =>
        have hAn_eq : playAlice τ B n = Interval.ofCenterLength x (α * (B n).length) := by
          rw [playAlice_apply]
          exact pinPointMove_eq_of_margins ih.1 ih.2
        have hBmove := (isLegalMove_iff β _ _).mp (((isLegalPlay_iff α β B _).mp hplay).2.2 n)
        have hAmove := (isLegalMove_iff α _ _).mp (((isLegalPlay_iff α β B _).mp hplay).2.1 n)
        have hBn1_len : (B (n + 1)).length = α * β * (B n).length := by
          rw [hBmove.2.2, hAmove.2.2]; ring
        have hBn1_def : (B (n + 1)).right - (B (n + 1)).left = α * β * (B n).length := by
          rw [← Interval.length_def, hBn1_len]
        have hsub := (Interval.toSet_subset_toSet_iff hBmove.1).mp hBmove.2.1
        rw [hAn_eq, Interval.left_ofCenterLength, Interval.right_ofCenterLength] at hsub
        have hLn_nn : 0 ≤ (B n).length := (hplay.isPosInterval_bob n).length_nonneg
        have hgap : 0 ≤ α * (2 * β - 1 - α * β) * (B n).length :=
          mul_nonneg (mul_nonneg hα0.le (by linarith)) hLn_nn
        have hleft_id : (B (n + 1)).left + α / 2 * (B (n + 1)).length =
            (B (n + 1)).right - (1 - α / 2) * (α * β * (B n).length) := by
          rw [hBn1_len]; linarith [show (B (n + 1)).right - (B (n + 1)).left -
            (1 - α / 2) * (α * β * (B n).length) - α / 2 * (α * β * (B n).length) =
            (B (n + 1)).right - (B (n + 1)).left - α * β * (B n).length by ring]
        have hright_id : (B (n + 1)).right - α / 2 * (B (n + 1)).length =
            (B (n + 1)).left + (1 - α / 2) * (α * β * (B n).length) := by
          rw [hBn1_len]; linarith [show (B (n + 1)).right - (B (n + 1)).left -
            (1 - α / 2) * (α * β * (B n).length) - α / 2 * (α * β * (B n).length) =
            (B (n + 1)).right - (B (n + 1)).left - α * β * (B n).length by ring]
        have hdiff1 : x - ((B (n + 1)).right - (1 - α / 2) * (α * β * (B n).length)) ≥
            x - (x + α * (B n).length / 2 - (1 - α / 2) * (α * β * (B n).length)) := by
          linarith [hsub.2]
        have hdiff2 : (B (n + 1)).left + (1 - α / 2) * (α * β * (B n).length) - x ≥
            x - α * (B n).length / 2 + (1 - α / 2) * (α * β * (B n).length) - x := by
          linarith [hsub.1]
        have halg : x - (x + α * (B n).length / 2 - (1 - α / 2) * (α * β * (B n).length)) =
            α * (2 * β - 1 - α * β) * (B n).length / 2 := by ring
        have halg2 : x - α * (B n).length / 2 + (1 - α / 2) * (α * β * (B n).length) - x =
            α * (2 * β - 1 - α * β) * (B n).length / 2 := by ring
        exact ⟨by linarith [hleft_id, hdiff1, halg], by linarith [hright_id, hdiff2, halg2]⟩
    have hx_mem : x ∈ ⋂ n : ℕ, (playAlice τ B n).toSet := Set.mem_iInter.mpr fun n ↦ by
      have hAn_eq : playAlice τ B n = Interval.ofCenterLength x (α * (B n).length) := by
        rw [playAlice_apply]
        exact pinPointMove_eq_of_margins (hinv n).1 (hinv n).2
      have hlen_nn : 0 ≤ (Interval.ofCenterLength x (α * (B n).length)).length := by
        rw [Interval.length_ofCenterLength]
        exact mul_nonneg hα0.le (hplay.isPosInterval_bob n).length_nonneg
      have hmem := Interval.center_mem_toSet hlen_nn
      rwa [Interval.center_ofCenterLength, ← hAn_eq] at hmem
    have hαβ : α * β < 1 := (mul_lt_of_lt_one_left hβ0 hα1).trans hβ1
    intro z hz
    have hzx : z = x := (hplay.limitPoint_unique hαβ hz).trans
      (hplay.limitPoint_unique hαβ hx_mem).symm
    exact hzx ▸ hxT

/-- **First Trivial Regime (Dense Sets Winning)**: if `0 < α < 1`, `0 < β < 1`, `α ≤ 2 - 1 / β`,
and `T ⊆ ℝ` is dense, then `T` is `(α, β)`-winning. -/
theorem isWinning_of_dense_of_le_two_sub_one_div
    {α β : ℝ} {T : Set ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hle : α ≤ 2 - 1 / β) (hdense : Dense T) : IsWinning α β T :=
  isWinning_iff_forall_isWinningFrom.mpr fun _ hB₀ ↦
    isWinningFrom_of_dense_of_le_two_sub_one_div hα0 hα1 hβ0 hβ1 hle hB₀ hdense

/-- Specialization of `isWinning_of_dense_of_le_two_sub_one_div` to strict inequality
`α < 2 - 1 / β`. -/
theorem isWinning_of_dense_of_lt
    {α β : ℝ} {T : Set ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlt : α < 2 - 1 / β) (hdense : Dense T) : IsWinning α β T :=
  isWinning_of_dense_of_le_two_sub_one_div hα0 hα1 hβ0 hβ1 hlt.le hdense

/-- In the first trivial regime `α ≤ 2 - 1 / β` (`0 < α, β < 1`), a subset `T ⊆ ℝ` is
`(α, β)`-winning if and only if `T` is dense in `ℝ`. -/
theorem isWinning_iff_dense_of_le_two_sub_one_div
    {α β : ℝ} {T : Set ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hle : α ≤ 2 - 1 / β) : IsWinning α β T ↔ Dense T :=
  ⟨fun h ↦ h.dense hβ0 hβ1.le, isWinning_of_dense_of_le_two_sub_one_div hα0 hα1 hβ0 hβ1 hle⟩

/-- In the first trivial regime `α ≤ 2 - 1 / β` (`0 < α, β < 1`), every subset `T ⊆ ℝ` is
`(α, β)`-determined (winning if dense, losing if not dense). -/
theorem isDetermined_of_le_two_sub_one_div
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hle : α ≤ 2 - 1 / β) (T : Set ℝ) : IsDetermined α β T := by
  by_cases hd : Dense T
  · exact (isWinning_of_dense_of_le_two_sub_one_div hα0 hα1 hβ0 hβ1 hle hd).isDetermined
  · exact (isLosing_of_not_dense hβ0 hβ1.le hd).isDetermined

/-- Sharp threshold characterization of the first trivial regime: for `0 < α, β < 1`, every dense
subset of `ℝ` is `(α, β)`-winning if and only if `α ≤ 2 - 1 / β`. -/
theorem forall_dense_isWinning_iff
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ T : Set ℝ, Dense T → IsWinning α β T) ↔ α ≤ 2 - 1 / β := by
  refine ⟨fun h ↦ ?_, fun hle _ hd ↦
    isWinning_of_dense_of_le_two_sub_one_div hα0 hα1 hβ0 hβ1 hle hd⟩
  by_contra hnot
  exact not_isWinning_range_ratCast hα0 hα1 hβ0 hβ1 (lt_of_not_ge hnot)
    (h _ Rat.denseRange_cast)

/-- For `0 < α, β < 1`, `(α, β)`-winning coincides with density on all subsets of `ℝ` if and only
if `α ≤ 2 - 1 / β`. -/
theorem forall_isWinning_iff_dense
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ T : Set ℝ, IsWinning α β T ↔ Dense T) ↔ α ≤ 2 - 1 / β := by
  refine ⟨fun h ↦ (forall_dense_isWinning_iff hα0 hα1 hβ0 hβ1).mp fun T hd ↦ (h T).mpr hd,
    fun hle T ↦ isWinning_iff_dense_of_le_two_sub_one_div hα0 hα1 hβ0 hβ1 hle⟩

/-- Three-way `List.TFAE` equivalence for the first trivial regime `α ≤ 2 - 1 / β` when
`0 < α, β < 1`. -/
theorem le_two_sub_one_div_right_tfae
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    List.TFAE
      [α ≤ 2 - 1 / β,
       ∀ T : Set ℝ, Dense T → IsWinning α β T,
       ∀ T : Set ℝ, IsWinning α β T ↔ Dense T] := by
  tfae_have 1 → 3 := fun hle T ↦ isWinning_iff_dense_of_le_two_sub_one_div hα0 hα1 hβ0 hβ1 hle
  tfae_have 3 → 2 := fun h T hd ↦ (h T).mpr hd
  tfae_have 2 → 1 := (forall_dense_isWinning_iff hα0 hα1 hβ0 hβ1).mp
  tfae_finish

end FirstTrivialRegime

/-! ### Fixed-interval forced-complement obstruction -/

section ForcedComplObstruction

/-- Equivalence between the centered distance bound `|y - B₀.center| ≤ (α - 1/2 - αβ/2) * |B₀|` and
the endpoint margin inequalities `B₀.left + (1 - α + αβ/2) * |B₀| ≤ y` and
`y + (1 - α + αβ/2) * |B₀| ≤ B₀.right`. -/
theorem abs_sub_center_le_iff_forced_compl_margin (α β y : ℝ) (B₀ : Interval) :
    |y - B₀.center| ≤ (α - 1 / 2 - α * β / 2) * B₀.length ↔
      B₀.left + (1 - α + α * β / 2) * B₀.length ≤ y ∧
        y ≤ B₀.right - (1 - α + α * β / 2) * B₀.length := by
  rw [abs_le, Interval.center_def, Interval.length_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], by linarith [h2]⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith [h1], by linarith [h2]⟩⟩

/-- When `0 < α, β < 1`, `β ≤ 2 - 1 / α`, `B₀` has positive length, and `y ∈ ℝ` satisfies
`|y - B₀.center| ≤ (α - 1/2 - αβ/2) * B₀.length`, Bob has a legal strategy `σ` starting at `B₀`
that forces `⋂ n, (playBob σ A n).toSet = {y}` against every legal Alice sequence `A`. -/
theorem exists_isLegalBobStrategy_iInter_eq_singleton
    {α β y : ℝ} {B₀ : Interval}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hle : β ≤ 2 - 1 / α) (hB₀ : IsPosInterval B₀)
    (hy : |y - B₀.center| ≤ (α - 1 / 2 - α * β / 2) * B₀.length) :
    ∃ σ : BobStrategy, σ 0 Fin.elim0 = B₀ ∧ IsLegalBobStrategy α β σ ∧
      ∀ A : ℕ → Interval, IsLegalPlay α β (playBob σ A) A →
        (⋂ n : ℕ, (playBob σ A n).toSet) = {y} := by
  let σ : BobStrategy
    | 0, _ => B₀
    | n + 1, A => pinPointMove β y (A (Fin.last n))
  have hσ0 : σ 0 Fin.elim0 = B₀ := by rfl
  have hσleg : IsLegalBobStrategy α β σ := by
    rw [isLegalBobStrategy_iff]
    refine ⟨hB₀, fun n A hpre ↦ ?_⟩
    have hAmove := (isLegalMove_iff α _ _).mp
      (((isLegalAlicePrefix_iff α β (n + 1) _ A).mp hpre).2.1 (Fin.last n))
    exact isLegalMove_pinPointMove y hβ0 hβ1.le hAmove.1
  refine ⟨σ, hσ0, hσleg, fun A hplay ↦ ?_⟩
  have hm : β * α ≤ 2 * α - 1 := (mul_le_two_mul_sub_one_iff hα0).mp hle
  have hrad_nn : 0 ≤ α - 1 / 2 - α * β / 2 := by linarith
  have hy0 := (abs_sub_center_le_iff_forced_compl_margin α β y B₀).mp hy
  have hB0_eq : playBob σ A 0 = B₀ := by rfl
  have hinv : ∀ n : ℕ,
      (playBob σ A n).left + (1 - α + α * β / 2) * (playBob σ A n).length ≤ y ∧
        y ≤ (playBob σ A n).right - (1 - α + α * β / 2) * (playBob σ A n).length := by
    intro n
    induction n with
    | zero => rw [hB0_eq]; exact hy0
    | succ n ih =>
      set Bn := playBob σ A n
      have hAmove := (isLegalMove_iff α _ _).mp (((isLegalPlay_iff α β _ A).mp hplay).2.1 n)
      have hsub := (Interval.toSet_subset_toSet_iff hAmove.1).mp hAmove.2.1
      have hAn_def : (A n).length = (A n).right - (A n).left := Interval.length_def (A n)
      have hBn_def : Bn.length = Bn.right - Bn.left := Interval.length_def Bn
      have hAn_len : (A n).length = α * Bn.length := hAmove.2.2
      have hhalf : β / 2 * (A n).length = α * β / 2 * Bn.length := by rw [hAn_len]; ring
      have hAl : (A n).left + β / 2 * (A n).length ≤ y := by linarith [hsub.2, ih.1]
      have hAr : y ≤ (A n).right - β / 2 * (A n).length := by linarith [hsub.1, ih.2]
      have hBn1_eq : playBob σ A (n + 1) = Interval.ofCenterLength y (β * (A n).length) := by
        rw [playBob_apply]; exact pinPointMove_eq_of_margins hAl hAr
      rw [← abs_sub_center_le_iff_forced_compl_margin, hBn1_eq,
        Interval.center_ofCenterLength, Interval.length_ofCenterLength, sub_self, abs_zero]
      exact mul_nonneg hrad_nn (mul_nonneg hβ0.le hAmove.1.length_nonneg)
  have hy_mem : y ∈ ⋂ n : ℕ, (playBob σ A n).toSet := Set.mem_iInter.mpr fun n ↦ by
    have hpos : 0 < (playBob σ A n).length := (hplay.isPosInterval_bob n).length_pos
    have hcpos : 0 ≤ (1 - α + α * β / 2) * (playBob σ A n).length :=
      mul_nonneg (by positivity) hpos.le
    rw [Interval.mem_toSet_iff]
    exact ⟨by linarith [(hinv n).1], by linarith [(hinv n).2]⟩
  have hαβ : α * β < 1 := (mul_lt_of_lt_one_left hβ0 hα1).trans hβ1
  rw [← hplay.iInter_alice_eq_iInter_bob] at hy_mem
  rw [hplay.iInter_bob_eq_singleton hαβ, ← hplay.limitPoint_unique hαβ hy_mem]

/-- **Fixed-Interval Forced-Complement Obstruction** (centered form): if `0 < α, β < 1`,
`β ≤ 2 - 1 / α`, `B₀` has positive length, and `y ∉ T` satisfies
`|y - B₀.center| ≤ (α - 1/2 - αβ/2) * B₀.length`, then `T` is not `(α, β, B₀)`-winning. -/
theorem not_isWinningFrom_of_mem_forced_compl
    {α β y : ℝ} {B₀ : Interval} {T : Set ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hle : β ≤ 2 - 1 / α) (hB₀ : IsPosInterval B₀) (hyT : y ∉ T)
    (hy : |y - B₀.center| ≤ (α - 1 / 2 - α * β / 2) * B₀.length) :
    ¬ IsWinningFrom α β B₀ T := by
  intro hwin
  obtain ⟨σ, hσ0, hσleg, hσforced⟩ :=
    exists_isLegalBobStrategy_iInter_eq_singleton hα0 hα1 hβ0 hβ1 hle hB₀ hy
  refine hwin.not_isWinningBobStrategy hσ0
    ((isWinningBobStrategy_iff α β T σ).mpr ⟨hσleg, fun A hplay ↦ ?_⟩)
  rw [hplay.iInter_alice_eq_iInter_bob, hσforced A hplay, Set.disjoint_singleton_left]
  exact hyT

/-- Endpoint-margin form of `not_isWinningFrom_of_mem_forced_compl`: if `0 < α, β < 1`,
`β ≤ 2 - 1 / α`, `B₀` has positive length, `y ∉ T`, and
`B₀.left + (1 - α + αβ/2) * B₀.length ≤ y ≤ B₀.right - (1 - α + αβ/2) * B₀.length`, then `T` is
not `(α, β, B₀)`-winning. -/
theorem not_isWinningFrom_of_forced_compl_margin
    {α β y : ℝ} {B₀ : Interval} {T : Set ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hle : β ≤ 2 - 1 / α) (hB₀ : IsPosInterval B₀) (hyT : y ∉ T)
    (hl : B₀.left + (1 - α + α * β / 2) * B₀.length ≤ y)
    (hr : y ≤ B₀.right - (1 - α + α * β / 2) * B₀.length) :
    ¬ IsWinningFrom α β B₀ T :=
  not_isWinningFrom_of_mem_forced_compl hα0 hα1 hβ0 hβ1 hle hB₀ hyT
    ((abs_sub_center_le_iff_forced_compl_margin α β y B₀).mpr ⟨hl, hr⟩)

/-- Under the hypotheses of `not_isWinningFrom_of_mem_forced_compl`, Bob's pinning strategy from
`B₀` witnesses that `T` is `(α, β)`-losing. -/
theorem isLosing_of_mem_forced_compl
    {α β y : ℝ} {B₀ : Interval} {T : Set ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hle : β ≤ 2 - 1 / α) (hB₀ : IsPosInterval B₀) (hyT : y ∉ T)
    (hy : |y - B₀.center| ≤ (α - 1 / 2 - α * β / 2) * B₀.length) :
    IsLosing α β T := by
  obtain ⟨σ, _, hσleg, hσforced⟩ :=
    exists_isLegalBobStrategy_iInter_eq_singleton hα0 hα1 hβ0 hβ1 hle hB₀ hy
  refine (isLosing_iff α β T).mpr ⟨σ, (isWinningBobStrategy_iff α β T σ).mpr ⟨hσleg, ?_⟩⟩
  intro A hplay
  rw [hplay.iInter_alice_eq_iInter_bob, hσforced A hplay, Set.disjoint_singleton_left]
  exact hyT

end ForcedComplObstruction

/-! ### Second trivial regime: `β ≤ 2 - 1 / α` and co-countable winning above `2 - 1 / α` -/

section SecondTrivialRegime

/-- **Second Trivial Regime (Proper Sets Losing)**: if `0 < α, β < 1`, `β ≤ 2 - 1 / α`, and
`T ≠ Set.univ`, then `T` is `(α, β)`-losing. -/
theorem isLosing_of_ne_univ_of_le_two_sub_one_div
    {α β : ℝ} {T : Set ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hle : β ≤ 2 - 1 / α) (hT : T ≠ Set.univ) : IsLosing α β T := by
  have hex : ∃ y : ℝ, y ∉ T := by
    by_contra hall; push Not at hall; exact hT (Set.eq_univ_of_forall hall)
  obtain ⟨y, hyT⟩ := hex
  have hm : β * α ≤ 2 * α - 1 := (mul_le_two_mul_sub_one_iff hα0).mp hle
  have hB₀ : IsPosInterval (Interval.ofCenterLength y 1) := by
    rw [isPosInterval_iff, Interval.length_ofCenterLength]; norm_num
  refine isLosing_of_mem_forced_compl hα0 hα1 hβ0 hβ1 hle hB₀ hyT ?_
  rw [Interval.center_ofCenterLength, Interval.length_ofCenterLength, sub_self, abs_zero]
  linarith

/-- In the second trivial regime `β ≤ 2 - 1 / α` (`0 < α, β < 1`), `Set.univ` is the unique
`(α, β)`-winning subset of `ℝ`: `IsWinning α β T ↔ T = Set.univ`. -/
theorem isWinning_iff_eq_univ_of_le_two_sub_one_div
    {α β : ℝ} {T : Set ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hle : β ≤ 2 - 1 / α) : IsWinning α β T ↔ T = Set.univ := by
  refine ⟨fun hwin ↦ ?_, fun hT ↦ hT ▸ isWinning_univ hα0 hα1.le⟩
  by_contra hne
  exact hwin.not_isLosing (isLosing_of_ne_univ_of_le_two_sub_one_div hα0 hα1 hβ0 hβ1 hle hne)

/-- In the second trivial regime `β ≤ 2 - 1 / α` (`0 < α, β < 1`), every subset `T ⊆ ℝ` is
`(α, β)`-determined (`Set.univ` is winning, and every proper subset is losing). -/
theorem isDetermined_of_le_two_sub_one_div_left
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hle : β ≤ 2 - 1 / α) (T : Set ℝ) : IsDetermined α β T := by
  by_cases hT : T = Set.univ
  · exact (hT ▸ isWinning_univ hα0 hα1.le).isDetermined
  · exact (isLosing_of_ne_univ_of_le_two_sub_one_div hα0 hα1 hβ0 hβ1 hle hT).isDetermined

private def flushSideMove : Bool → ℝ → Interval → Interval
  | true, α, I => ⟨I.left, I.left + α * I.length⟩
  | false, α, I => ⟨I.right - α * I.length, I.right⟩

private lemma length_flushSideMove (flushLeft : Bool) (α : ℝ) (I : Interval) :
    (flushSideMove flushLeft α I).length = α * I.length := by
  cases flushLeft <;> (rw [Interval.length_def]; dsimp only [flushSideMove]; ring)

private lemma isLegalMove_flushSideMove (flushLeft : Bool) {α : ℝ} {I : Interval}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hI : IsPosInterval I) :
    IsLegalMove α I (flushSideMove flushLeft α I) := by
  have hpos : 0 < α * I.length := mul_pos hα0 hI.length_pos
  have hle : α * I.length ≤ I.length := mul_le_of_le_one_left hI.length_nonneg hα1
  have hdef : I.length = I.right - I.left := Interval.length_def I
  rw [isLegalMove_iff, isPosInterval_iff, length_flushSideMove]
  refine ⟨hpos, ?_, rfl⟩
  rw [Interval.toSet_subset_toSet_iff_of_length_nonneg
    (by rw [length_flushSideMove]; exact hpos.le)]
  cases flushLeft <;> dsimp only [flushSideMove] <;> exact ⟨by linarith, by linarith⟩

private lemma exists_dodge_block_steps {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hgap : 2 - 1 / α < β) :
    ∃ M : ℕ, 1 ≤ M ∧ 1 / 2 < (1 - α) * (1 - (α * β) ^ M) / (1 - α * β) := by
  have hq0 : 0 < α * β := mul_pos hα0 hβ0
  have hq1 : α * β < 1 := (mul_lt_of_lt_one_left hβ0 hα1).trans hβ1
  have h1q : 0 < 1 - α * β := sub_pos.mpr hq1
  have hlt_lim : 1 / 2 < (1 - α) * (1 - 0) / (1 - α * β) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) h1q]
    have h1 : (2 - 1 / α) * α < β * α := mul_lt_mul_of_pos_right hgap hα0
    have h2 : (2 - 1 / α) * α = 2 * α - 1 := by field_simp [hα0.ne']
    linarith
  have htend0 : Filter.Tendsto (fun m : ℕ ↦ (α * β) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
  have htend : Filter.Tendsto (fun m : ℕ ↦ (1 - α) * (1 - (α * β) ^ m) / (1 - α * β))
      Filter.atTop (nhds ((1 - α) * (1 - 0) / (1 - α * β))) :=
    ((tendsto_const_nhds.sub htend0).const_mul (1 - α)).div_const (1 - α * β)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (lt_mem_nhds hlt_lim))
  exact ⟨max N 1, le_max_right N 1, hN (max N 1) (le_max_left N 1)⟩

private lemma finite_geometric_step_le {q c : ℝ} (hq : 1 - q ≠ 0) {M : ℕ} {u : ℕ → ℝ}
    (hstep : ∀ k < M, u (k + 1) ≤ u k - c * q ^ k) :
    ∀ k ≤ M, u k ≤ u 0 - c * ((1 - q ^ k) / (1 - q))
  | 0, _ => by simp
  | k + 1, hk => by
    have hs := hstep k (Nat.lt_of_succ_le hk)
    have ih := finite_geometric_step_le hq hstep k (Nat.le_of_succ_le hk)
    calc u (k + 1) ≤ u k - c * q ^ k := hs
      _ ≤ u 0 - c * ((1 - q ^ k) / (1 - q)) - c * q ^ k := by linarith
      _ = u 0 - c * ((1 - q ^ (k + 1)) / (1 - q)) := by field_simp [hq]; ring

/-- Above the second trivial threshold (`2 - 1 / α < β` with `0 < α, β < 1`), every co-countable
subset `T ⊆ ℝ` (`Tᶜ.Countable`) is `(α, β)`-winning. -/
theorem isWinning_of_countable_compl
    {α β : ℝ} {T : Set ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hgap : 2 - 1 / α < β) (hTc : Tᶜ.Countable) : IsWinning α β T := by
  classical
  by_cases hne : Tᶜ.Nonempty
  · obtain ⟨y, hy_eq⟩ := hTc.exists_eq_range hne
    obtain ⟨M, hM, hM_gt⟩ := exists_dodge_block_steps hα0 hα1 hβ0 hβ1 hgap
    have hM_pos : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one hM
    have hblock_le : ∀ n : ℕ, (n / M) * M ≤ n := fun n ↦ by
      have hdiv := Nat.div_add_mod n M
      rw [Nat.mul_comm] at hdiv; omega
    let τ : AliceStrategy := fun n B ↦
      let j := n / M
      let Bstart := B ⟨j * M, Nat.lt_succ_of_le (hblock_le n)⟩
      flushSideMove (decide (Bstart.center ≤ y j)) α (B (Fin.last n))
    rw [isWinning_iff]
    refine ⟨τ, (isWinningAliceStrategy_iff α β T τ).mpr ⟨?_, ?_⟩⟩
    · rw [isLegalAliceStrategy_iff]
      intro n B hpre
      exact isLegalMove_flushSideMove _ hα0 hα1.le (isPosInterval_last_of_isLegalBobPrefix hpre)
    · intro B hplay
      have hαβ_lt : α * β < 1 := (mul_lt_of_lt_one_left hβ0 hα1).trans hβ1
      have h1q : 1 - α * β ≠ 0 := (sub_pos.mpr hαβ_lt).ne'
      have havoid : ∀ j : ℕ, y j ∉ (B ((j + 1) * M)).toSet := by
        intro j
        set L : ℝ := (B (j * M)).length
        have hL_pos : 0 < L := (hplay.isPosInterval_bob (j * M)).length_pos
        have hlen_rel : ∀ r : ℕ, (B (j * M + r)).length = (α * β) ^ r * L := fun r ↦ by
          change (B (j * M + r)).length = (α * β) ^ r * (B (j * M)).length
          rw [hplay.length_bob (j * M + r), hplay.length_bob (j * M), pow_add]; ring
        have hdiv_eq : ∀ r < M, (j * M + r) / M = j := fun r hr ↦ by
          rw [Nat.mul_comm j M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hr, Nat.add_zero]
        have hgt : 1 / 2 * L < ((1 - α) * L) * ((1 - (α * β) ^ M) / (1 - α * β)) := by
          have hm := mul_lt_mul_of_pos_right hM_gt hL_pos
          linarith [show (1 - α) * (1 - (α * β) ^ M) / (1 - α * β) * L =
            ((1 - α) * L) * ((1 - (α * β) ^ M) / (1 - α * β)) by ring]
        have hcenter_def := Interval.center_def (B (j * M))
        have hlen_def0 := Interval.length_def (B (j * M))
        by_cases hyj : (B (j * M)).center ≤ y j
        · have hBM := finite_geometric_step_le (u := fun k ↦ (B (j * M + k)).right)
            (c := (1 - α) * L) h1q (fun k hk_lt ↦ by
              have hAn : playAlice τ B (j * M + k) =
                  ⟨(B (j * M + k)).left,
                    (B (j * M + k)).left + α * (B (j * M + k)).length⟩ := by
                rw [playAlice_apply]; dsimp only [τ]
                simp only [hdiv_eq k hk_lt, hyj, decide_true, flushSideMove, Fin.val_last]
              have hBmove := (isLegalMove_iff β _ _).mp
                (((isLegalPlay_iff α β B _).mp hplay).2.2 (j * M + k))
              have hsub := (Interval.toSet_subset_toSet_iff hBmove.1).mp hBmove.2.1
              rw [hAn] at hsub
              have hd := Interval.length_def (B (j * M + k))
              have hs : (B (j * M + (k + 1))).right ≤
                  (B (j * M + k)).right - (1 - α) * (B (j * M + k)).length := by
                change (B (j * M + k + 1)).right ≤ _; linarith [hsub.2]
              rw [hlen_rel k] at hs
              linarith [show (1 - α) * ((α * β) ^ k * L) = ((1 - α) * L) * (α * β) ^ k by ring])
            M le_rfl
          rw [show j * M + 0 = j * M by simp, show j * M + M = (j + 1) * M by ring] at hBM
          intro hmem; rw [Interval.mem_toSet_iff] at hmem; linarith
        · push Not at hyj
          have hBM := finite_geometric_step_le (u := fun k ↦ -(B (j * M + k)).left)
            (c := (1 - α) * L) h1q (fun k hk_lt ↦ by
              have hnot_le : ¬ ((B (j * M)).center ≤ y j) := not_le.mpr hyj
              have hAn : playAlice τ B (j * M + k) =
                  ⟨(B (j * M + k)).right - α * (B (j * M + k)).length,
                    (B (j * M + k)).right⟩ := by
                rw [playAlice_apply]; dsimp only [τ]
                simp only [hdiv_eq k hk_lt, hnot_le, decide_false, flushSideMove, Fin.val_last]
              have hBmove := (isLegalMove_iff β _ _).mp
                (((isLegalPlay_iff α β B _).mp hplay).2.2 (j * M + k))
              have hsub := (Interval.toSet_subset_toSet_iff hBmove.1).mp hBmove.2.1
              rw [hAn] at hsub
              have hd := Interval.length_def (B (j * M + k))
              have hs : -(B (j * M + (k + 1))).left ≤
                  -(B (j * M + k)).left - (1 - α) * (B (j * M + k)).length := by
                change -(B (j * M + k + 1)).left ≤ _; linarith [hsub.1]
              rw [hlen_rel k] at hs
              linarith [show (1 - α) * ((α * β) ^ k * L) = ((1 - α) * L) * (α * β) ^ k by ring])
            M le_rfl
          rw [show j * M + 0 = j * M by simp, show j * M + M = (j + 1) * M by ring] at hBM
          intro hmem; rw [Interval.mem_toSet_iff] at hmem; linarith
      rw [hplay.iInter_alice_eq_iInter_bob]
      intro x hx
      by_contra hxT
      obtain ⟨j, rfl⟩ : x ∈ Set.range y := hy_eq ▸ hxT
      exact havoid j (Set.mem_iInter.mp hx ((j + 1) * M))
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
    exact hne ▸ isWinning_univ hα0 hα1.le

/-- Above the second trivial threshold (`2 - 1 / α < β` with `0 < α, β < 1`), the complement
`{x}ᶜ` of any singleton is `(α, β)`-winning. -/
theorem isWinning_compl_singleton
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hgap : 2 - 1 / α < β) (x : ℝ) : IsWinning α β ({x}ᶜ : Set ℝ) :=
  isWinning_of_countable_compl hα0 hα1 hβ0 hβ1 hgap
    (by rw [compl_compl]; exact Set.countable_singleton x)

/-- Sharp threshold characterization of losing proper subsets: for `0 < α, β < 1`, every proper
subset `T ≠ Set.univ` is `(α, β)`-losing if and only if `β ≤ 2 - 1 / α`. -/
theorem forall_ne_univ_isLosing_iff
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ T : Set ℝ, T ≠ Set.univ → IsLosing α β T) ↔ β ≤ 2 - 1 / α := by
  refine ⟨fun h ↦ ?_, fun hle _ hT ↦
    isLosing_of_ne_univ_of_le_two_sub_one_div hα0 hα1 hβ0 hβ1 hle hT⟩
  by_contra hnot
  have hne : ({0}ᶜ : Set ℝ) ≠ Set.univ := by
    intro heq
    have h0 : (0 : ℝ) ∈ ({0}ᶜ : Set ℝ) := heq.symm ▸ Set.mem_univ 0
    exact h0 (Set.mem_singleton 0)
  exact not_isLosing_compl_singleton hα0 hα1 hβ0 hβ1 (lt_of_not_ge hnot) 0 (h _ hne)

/-- Sharp threshold characterization of unique universal winning: for `0 < α, β < 1`, `Set.univ`
is the unique `(α, β)`-winning subset of `ℝ` if and only if `β ≤ 2 - 1 / α`. -/
theorem forall_isWinning_iff_eq_univ
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ T : Set ℝ, IsWinning α β T ↔ T = Set.univ) ↔ β ≤ 2 - 1 / α := by
  refine ⟨fun h ↦ ?_, fun hle T ↦
    isWinning_iff_eq_univ_of_le_two_sub_one_div hα0 hα1 hβ0 hβ1 hle⟩
  by_contra hnot
  have hwin := isWinning_compl_singleton hα0 hα1 hβ0 hβ1 (lt_of_not_ge hnot) 0
  have heq : ({0}ᶜ : Set ℝ) = Set.univ := (h _).mp hwin
  have h0 : (0 : ℝ) ∈ ({0}ᶜ : Set ℝ) := heq.symm ▸ Set.mem_univ 0
  exact h0 (Set.mem_singleton 0)

/-- Three-way `List.TFAE` equivalence for the second trivial regime `β ≤ 2 - 1 / α` when
`0 < α, β < 1`. -/
theorem le_two_sub_one_div_tfae
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    List.TFAE
      [β ≤ 2 - 1 / α,
       ∀ T : Set ℝ, T ≠ Set.univ → IsLosing α β T,
       ∀ T : Set ℝ, IsWinning α β T ↔ T = Set.univ] := by
  tfae_have 1 → 2 := fun hle T hT ↦
    isLosing_of_ne_univ_of_le_two_sub_one_div hα0 hα1 hβ0 hβ1 hle hT
  tfae_have 2 → 3 := fun h T ↦
    ⟨fun hwin ↦ by by_contra hne; exact hwin.not_isLosing (h T hne),
     fun hT ↦ hT ▸ isWinning_univ hα0 hα1.le⟩
  tfae_have 3 → 1 := (forall_isWinning_iff_eq_univ hα0 hα1 hβ0 hβ1).mp
  tfae_finish

end SecondTrivialRegime

end PaperLib.SchmidtGame
