module

public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Schmidt's Game on `ℝ`: Intervals, Strategies, Plays, and Basic Properties

Foundational development of W. M. Schmidt's `(α, β)` intersection game on `ℝ`: closed intervals
(`Interval`, `IsPosInterval`), full-history strategies and joint plays (`AliceStrategy`,
`BobStrategy`, `playStrategies`), legality predicates, Cantor nested-interval limit points, game
outcomes (`IsWinning`, `IsLosing`, `IsDetermined`, `IsUndetermined`, `IsAlphaWinning`,
`IsWinningFrom`, `IsWinningOfDiam`), monotonicity, mutual exclusivity, global/local equivalences,
density, affine invariance, boundary obstructions, and nontrivial positive/negative witnesses.

## Main definitions
- `Interval`, `IsPosInterval`, `Interval.toSet`, `Interval.length`, `Interval.center`,
  `Interval.ofCenterLength`, `Interval.shift`, `Interval.scale`, `Interval.thickening`.
- `AliceStrategy`, `BobStrategy`, `playAlice`, `playBob`, `prefixAlice`, `prefixBob`,
  `playStrategies`, `IsLegalMove`, `IsLegalBobPrefix`, `IsLegalAlicePrefix`, `IsLegalPlay`,
  `IsLegalAliceStrategy`, `IsLegalAliceStrategyFrom`, `IsLegalBobStrategy`.
- `IsLegalPlay.limitPoint`.
- `IsWinningAliceStrategy`, `IsWinningAliceStrategyFrom`, `IsWinningBobStrategy`, `IsWinning`,
  `IsLosing`, `IsDetermined`, `IsUndetermined`, `IsAlphaWinning`, `IsWinningFrom`,
  `IsWinningOfDiam`.

## Main results
- `existsUnique_mem_iInter_of_isLegalPlay`, `IsLegalPlay.length_bob`, `IsLegalPlay.length_alice`,
  `IsLegalPlay.antitone_bob`, `IsLegalPlay.antitone_alice`,
  `IsLegalPlay.iInter_alice_eq_iInter_bob`: Cantor nested-interval convergence for legal plays.
- Monotonicity, mutual exclusivity (`IsWinning.not_isLosing`), global/local equivalences
  (`isWinning_iff_forall_isWinningFrom`, `isWinningOfDiam_iff_forall_isWinningFrom`),
  `isWinning_univ`, `isAlphaWinning_univ`, `not_isWinning_empty`, `isLosing_empty`,
  `IsWinning.dense`, affine invariance, and parameter boundary obstructions.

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

/-! ### Closed real intervals -/

/-- A closed real interval `[left, right]` represented by its endpoints, without `Prop` fields. -/
@[ext] structure Interval where
  /-- The left endpoint of the interval. -/
  left : ℝ
  /-- The right endpoint of the interval. -/
  right : ℝ

/-- `Interval` is nontrivial, witnessed by `⟨0, 0⟩ ≠ ⟨0, 1⟩`. -/
instance : Nontrivial Interval :=
  ⟨⟨⟨0, 0⟩, ⟨0, 1⟩, fun h ↦ by have := congrArg Interval.right h; norm_num at this⟩⟩

namespace Interval
variable (I J : Interval)
/-- The underlying closed subset `[I.left, I.right]` of `ℝ`. -/
def toSet : Set ℝ := Set.Icc I.left I.right

/-- The signed length `I.right - I.left` of `I`. -/
def length : ℝ := I.right - I.left

/-- The midpoint `(I.left + I.right) / 2` of `I`. -/
noncomputable def center : ℝ := (I.left + I.right) / 2

/-- The closed interval centered at `c` with length `L`. -/
noncomputable def ofCenterLength (c L : ℝ) : Interval := ⟨c - L / 2, c + L / 2⟩

/-- Translate both endpoints of `I` by `t`. -/
def shift (t : ℝ) : Interval := ⟨I.left + t, I.right + t⟩

/-- Scale both endpoints of `I` by `s`. -/
def scale (s : ℝ) : Interval := ⟨s * I.left, s * I.right⟩

/-- Expand each endpoint of `I` outward by `δ * I.length`. -/
def thickening (δ : ℝ) : Interval := ⟨I.left - δ * I.length, I.right + δ * I.length⟩

theorem toSet_def : I.toSet = Set.Icc I.left I.right := by rfl

theorem length_def : I.length = I.right - I.left := by rfl

theorem center_def : I.center = (I.left + I.right) / 2 := by rfl

theorem ofCenterLength_def (c L : ℝ) : ofCenterLength c L = ⟨c - L / 2, c + L / 2⟩ := by rfl

theorem shift_def (t : ℝ) : I.shift t = ⟨I.left + t, I.right + t⟩ := by rfl

theorem scale_def (s : ℝ) : I.scale s = ⟨s * I.left, s * I.right⟩ := by rfl

theorem thickening_def (δ : ℝ) :
    I.thickening δ = ⟨I.left - δ * I.length, I.right + δ * I.length⟩ := by rfl

@[simp, grind =] theorem mem_toSet_iff {I : Interval} {x : ℝ} :
    x ∈ I.toSet ↔ I.left ≤ x ∧ x ≤ I.right := Set.mem_Icc

@[simp, grind =] theorem left_ofCenterLength (c L : ℝ) :
    (ofCenterLength c L).left = c - L / 2 := by rfl

@[simp, grind =] theorem right_ofCenterLength (c L : ℝ) :
    (ofCenterLength c L).right = c + L / 2 := by rfl

@[simp, grind =] theorem length_ofCenterLength (c L : ℝ) : (ofCenterLength c L).length = L := by
  dsimp [length, ofCenterLength]; ring

@[simp, grind =] theorem center_ofCenterLength (c L : ℝ) : (ofCenterLength c L).center = c := by
  dsimp [center, ofCenterLength]; ring

/-- A centered subinterval of length at most `I.length` is contained in `I`. -/
theorem ofCenterLength_center_subset {I : Interval} {L : ℝ} (hL : L ≤ I.length) :
    (ofCenterLength I.center L).toSet ⊆ I.toSet := fun _ hx ↦ by
  rw [mem_toSet_iff] at hx ⊢; rw [length_def] at hL
  rw [left_ofCenterLength, right_ofCenterLength, center_def] at hx; exact ⟨by linarith, by linarith⟩

@[simp, grind =] theorem left_shift (t : ℝ) : (I.shift t).left = I.left + t := by rfl

@[simp, grind =] theorem right_shift (t : ℝ) : (I.shift t).right = I.right + t := by rfl

@[simp, grind =] theorem length_shift (t : ℝ) :
    (I.shift t).length = I.length := by dsimp [length, shift]; ring

@[simp, grind =] theorem center_shift (t : ℝ) :
    (I.shift t).center = I.center + t := by dsimp [center, shift]; ring

@[simp, grind =] theorem shift_zero : I.shift 0 = I := by ext <;> simp

@[simp, grind =] theorem shift_shift (t₁ t₂ : ℝ) : (I.shift t₁).shift t₂ = I.shift (t₁ + t₂) := by
  ext <;> simp [add_assoc]

/-- Shifting an interval corresponds to translating its underlying set by `+ t`. -/
theorem toSet_shift (t : ℝ) : (I.shift t).toSet = (· + t) '' I.toSet := by
  ext x; simp only [mem_toSet_iff, left_shift, right_shift, Set.mem_image]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - t, ⟨by linarith [h1], by linarith [h2]⟩, by ring⟩,
    fun ⟨_, ⟨h1, h2⟩, hy⟩ ↦ ⟨by linarith [h1, hy], by linarith [h2, hy]⟩⟩

@[simp, grind =] theorem left_scale (s : ℝ) : (I.scale s).left = s * I.left := by rfl

@[simp, grind =] theorem right_scale (s : ℝ) : (I.scale s).right = s * I.right := by rfl

@[simp, grind =] theorem length_scale (s : ℝ) :
    (I.scale s).length = s * I.length := by dsimp [length, scale]; ring

@[simp, grind =] theorem center_scale (s : ℝ) :
    (I.scale s).center = s * I.center := by dsimp [center, scale]; ring

@[simp, grind =] theorem scale_one : I.scale 1 = I := by ext <;> simp

@[simp, grind =] theorem scale_scale (s₁ s₂ : ℝ) : (I.scale s₁).scale s₂ = I.scale (s₂ * s₁) := by
  ext <;> simp [mul_assoc]

/-- Scaling an interval by `s > 0` scales its underlying set by `s * ·`. -/
theorem toSet_scale {s : ℝ} (hs : 0 < s) : (I.scale s).toSet = (s * ·) '' I.toSet := by
  ext x; simp only [mem_toSet_iff, left_scale, right_scale, Set.mem_image]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x / s, ⟨(le_div_iff₀' hs).mpr h1, (div_le_iff₀' hs).mpr h2⟩,
      mul_div_cancel₀ x hs.ne'⟩,
    fun ⟨_, ⟨h1, h2⟩, hy⟩ ↦ by rw [← hy]; exact
      ⟨mul_le_mul_of_nonneg_left h1 hs.le, mul_le_mul_of_nonneg_left h2 hs.le⟩⟩

@[simp, grind =] theorem left_thickening (δ : ℝ) :
    (I.thickening δ).left = I.left - δ * I.length := by rfl

@[simp, grind =] theorem right_thickening (δ : ℝ) :
    (I.thickening δ).right = I.right + δ * I.length := by rfl

@[simp, grind =] theorem length_thickening (δ : ℝ) :
    (I.thickening δ).length = (1 + 2 * δ) * I.length := by dsimp [length, thickening]; ring

@[simp, grind =] theorem center_thickening (δ : ℝ) :
    (I.thickening δ).center = I.center := by dsimp [center, thickening]; ring

/-- Nonnegative thickening contains the original interval (vacuously if `I.toSet` is empty). -/
theorem subset_toSet_thickening {I : Interval} {δ : ℝ} (hδ : 0 ≤ δ) :
    I.toSet ⊆ (I.thickening δ).toSet := fun _ hx ↦ by
  rw [mem_toSet_iff] at hx ⊢
  have hmul : 0 ≤ δ * I.length := mul_nonneg hδ (by rw [length_def]; linarith)
  rw [left_thickening, right_thickening]; exact ⟨by linarith, by linarith⟩

/-- Every closed interval represents a closed subset of `ℝ`. -/
theorem isClosed_toSet : IsClosed I.toSet := isClosed_Icc

/-- Every closed interval represents a compact subset of `ℝ`. -/
theorem isCompact_toSet : IsCompact I.toSet := isCompact_Icc

@[simp, grind =] theorem nonempty_toSet_iff : I.toSet.Nonempty ↔ 0 ≤ I.length := by
  rw [toSet_def, length_def, Set.nonempty_Icc, sub_nonneg]

theorem toSet_subset_toSet_iff_of_length_nonneg {I J : Interval} (hI : 0 ≤ I.length) :
    I.toSet ⊆ J.toSet ↔ J.left ≤ I.left ∧ I.right ≤ J.right := by
  rw [toSet_def, toSet_def, Set.Icc_subset_Icc_iff (sub_nonneg.mp hI)]

/-- A nonnegative-length interval contained in another of equal length equals it. -/
theorem eq_of_toSet_subset_of_length_eq {I J : Interval} (hsub : I.toSet ⊆ J.toSet)
    (hI : 0 ≤ I.length) (hlen : I.length = J.length) : I = J := by
  have ⟨hl, hr⟩ := (toSet_subset_toSet_iff_of_length_nonneg hI).mp hsub
  rw [length_def, length_def] at hlen; ext <;> linarith

/-- The midpoint of a nonnegative-length interval belongs to the interval. -/
theorem center_mem_toSet {I : Interval} (hI : 0 ≤ I.length) : I.center ∈ I.toSet := by
  rw [mem_toSet_iff, center_def]; rw [length_def] at hI; exact ⟨by linarith, by linarith⟩

/-- If `I.toSet ⊆ J.toSet` with `0 ≤ I.length`, then `I.length ≤ J.length`. -/
theorem length_le_of_toSet_subset {I J : Interval} (hsub : I.toSet ⊆ J.toSet)
    (hI : 0 ≤ I.length) : I.length ≤ J.length := by
  have ⟨hl, hr⟩ := (toSet_subset_toSet_iff_of_length_nonneg hI).mp hsub
  rw [length_def, length_def]; linarith
end Interval

/-- Predicate asserting that `I` has strictly positive length (`0 < I.length`). -/
def IsPosInterval (I : Interval) : Prop := 0 < I.length

theorem isPosInterval_def (I : Interval) : IsPosInterval I = (0 < I.length) := by rfl

@[simp, grind =] theorem isPosInterval_iff (I : Interval) : IsPosInterval I ↔ 0 < I.length := .rfl

/-- Positive length extracted from `IsPosInterval`. -/
theorem IsPosInterval.length_pos {I : Interval} (h : IsPosInterval I) : 0 < I.length := h

/-- Nonnegative length extracted from `IsPosInterval`. -/
theorem IsPosInterval.length_nonneg {I : Interval} (h : IsPosInterval I) : 0 ≤ I.length := h.le

/-- Nonemptiness of the underlying set of a positive-length interval. -/
theorem IsPosInterval.nonempty_toSet {I : Interval} (h : IsPosInterval I) : I.toSet.Nonempty :=
  (Interval.nonempty_toSet_iff I).mpr h.length_nonneg

/-- Witness that positive-length intervals exist. -/
theorem exists_isPosInterval : ∃ I : Interval, IsPosInterval I :=
  ⟨⟨0, 1⟩, by rw [isPosInterval_iff, Interval.length_def]; norm_num⟩

/-- Witness that non-positive-length intervals exist. -/
theorem exists_not_isPosInterval : ∃ I : Interval, ¬ IsPosInterval I :=
  ⟨⟨0, 0⟩, by rw [isPosInterval_iff, Interval.length_def]; norm_num⟩

theorem Interval.toSet_subset_toSet_iff {I J : Interval} (hI : IsPosInterval I) :
    I.toSet ⊆ J.toSet ↔ J.left ≤ I.left ∧ I.right ≤ J.right :=
  toSet_subset_toSet_iff_of_length_nonneg hI.length_nonneg

theorem Interval.toSet_eq_iff {I J : Interval} (hI : IsPosInterval I) :
    I.toSet = J.toSet ↔ I = J := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hJ : 0 ≤ J.length := (nonempty_toSet_iff J).mp (heq ▸ hI.nonempty_toSet)
  have ⟨hl1, hr1⟩ := (toSet_subset_toSet_iff hI).mp heq.subset
  have ⟨hl2, hr2⟩ := (toSet_subset_toSet_iff_of_length_nonneg hJ).mp heq.symm.subset
  ext <;> linarith

/-! ### Full-history strategies, prefixes, and legal plays -/

/-- Full-history strategy for Alice: at round `n`, given `B 0, ..., B n`, returns `A n`. -/
abbrev AliceStrategy := ∀ n : ℕ, (Fin (n + 1) → Interval) → Interval

/-- Full-history strategy for Bob: at round `n`, given `A 0, ..., A (n - 1)`, returns `B n`. -/
abbrev BobStrategy := ∀ n : ℕ, (Fin n → Interval) → Interval

section StrategyOps
variable (τ : AliceStrategy) (σ : BobStrategy)
/-- Sequence of Alice's responses under `τ` against Bob's sequence `B`. -/
@[expose] def playAlice (B : ℕ → Interval) (n : ℕ) : Interval :=
  τ n (fun i : Fin (n + 1) ↦ B i.val)

theorem playAlice_def (B : ℕ → Interval) :
    playAlice τ B = fun n ↦ τ n (fun i : Fin (n + 1) ↦ B i.val) := by rfl

@[simp, grind =] theorem playAlice_apply (B : ℕ → Interval) (n : ℕ) :
    playAlice τ B n = τ n (fun i : Fin (n + 1) ↦ B i.val) := by rfl

/-- Finite prefix of Alice's responses under `τ` to Bob's length-`n + 1` prefix `B`. -/
@[expose] def prefixAlice {n : ℕ} (B : Fin (n + 1) → Interval) (k : Fin n) : Interval :=
  τ k.val (fun i : Fin (k.val + 1) ↦ B ⟨i.val, by omega⟩)

theorem prefixAlice_def {n : ℕ} (B : Fin (n + 1) → Interval) :
    prefixAlice τ B = fun k : Fin n ↦
      τ k.val (fun i : Fin (k.val + 1) ↦ B ⟨i.val, by omega⟩) := by rfl

@[simp, grind =] theorem prefixAlice_apply {n : ℕ} (B : Fin (n + 1) → Interval) (k : Fin n) :
    prefixAlice τ B k = τ k.val (fun i : Fin (k.val + 1) ↦ B ⟨i.val, by omega⟩) := by rfl

/-- Sequence of Bob's moves under `σ` against Alice's sequence `A`. -/
@[expose] def playBob (A : ℕ → Interval) (n : ℕ) : Interval := σ n (fun i : Fin n ↦ A i.val)

theorem playBob_def (A : ℕ → Interval) :
    playBob σ A = fun n ↦ σ n (fun i : Fin n ↦ A i.val) := by rfl

@[simp, grind =] theorem playBob_apply (A : ℕ → Interval) (n : ℕ) :
    playBob σ A n = σ n (fun i : Fin n ↦ A i.val) := by rfl

/-- Finite prefix of Bob's moves under `σ` in response to Alice's length-`n` prefix `A`. -/
@[expose] def prefixBob {n : ℕ} (A : Fin n → Interval) (k : Fin n) : Interval :=
  σ k.val (fun i : Fin k.val ↦ A ⟨i.val, by omega⟩)

theorem prefixBob_def {n : ℕ} (A : Fin n → Interval) :
    prefixBob σ A = fun k : Fin n ↦ σ k.val (fun i : Fin k.val ↦ A ⟨i.val, by omega⟩) := by rfl

@[simp, grind =] theorem prefixBob_apply {n : ℕ} (A : Fin n → Interval) (k : Fin n) :
    prefixBob σ A k = σ k.val (fun i : Fin k.val ↦ A ⟨i.val, by omega⟩) := by rfl
end StrategyOps

section JointPlay
variable (σ : BobStrategy) (τ : AliceStrategy)
/-- Joint infinite play `n ↦ (B n, A n)` produced by Bob's strategy `σ` against Alice's `τ`. -/
def playStrategies (n : ℕ) : Interval × Interval :=
  (Nat.rec (motive := fun m ↦ Fin m → Interval × Interval) (fun i ↦ Fin.elim0 i)
    (fun m ih i ↦ if h : i.val < m then ih ⟨i.val, h⟩
      else let bn := σ m fun j : Fin m ↦ (ih j).2
        (bn, τ m fun j : Fin (m + 1) ↦ if hj : j.val < m then (ih ⟨j.val, hj⟩).1 else bn))
    (n + 1)) (Fin.last n)

private def playStrategiesRec : (m : ℕ) → Fin m → Interval × Interval :=
  Nat.rec (motive := fun m ↦ Fin m → Interval × Interval) (fun i ↦ Fin.elim0 i)
    fun m ih i ↦ if h : i.val < m then ih ⟨i.val, h⟩
      else let bn := σ m fun j : Fin m ↦ (ih j).2
        (bn, τ m fun j : Fin (m + 1) ↦ if hj : j.val < m then (ih ⟨j.val, hj⟩).1 else bn)

private lemma playStrategiesRec_of_le {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (k : ℕ) (hk : k < m₁) :
    playStrategiesRec σ τ m₂ ⟨k, lt_of_lt_of_le hk hle⟩ = playStrategiesRec σ τ m₁ ⟨k, hk⟩ := by
  induction m₂, hle using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    change (if h : k < m then playStrategiesRec σ τ m ⟨k, h⟩ else _) = _
    simp only [lt_of_lt_of_le hk hm, ↓reduceDIte]; exact ih

private lemma playStrategies_last (n : ℕ) :
    playStrategies σ τ n = (σ n fun j : Fin n ↦ (playStrategiesRec σ τ n j).2,
      τ n fun j : Fin (n + 1) ↦ if hj : j.val < n then (playStrategiesRec σ τ n ⟨j.val, hj⟩).1
        else σ n fun k : Fin n ↦ (playStrategiesRec σ τ n k).2) := by
  change (if h : n < n then _ else _) = _; simp only [lt_self_iff_false, ↓reduceDIte]; rfl

/-- Bob's move at round `n` in `playStrategies σ τ` equals `playBob σ` applied to Alice's moves. -/
theorem playStrategies_fst_eq_playBob (n : ℕ) :
    (playStrategies σ τ n).1 = playBob σ (fun k ↦ (playStrategies σ τ k).2) n := by
  rw [playStrategies_last, playBob_apply]; dsimp only; congr 1; funext j
  exact congrArg Prod.snd
    (playStrategiesRec_of_le σ τ (Nat.succ_le_of_lt j.isLt) j.val (Nat.lt_succ_self _))

/-- Alice's move at round `n` in `playStrategies σ τ` equals `playAlice τ` on Bob's moves. -/
theorem playStrategies_snd_eq_playAlice (n : ℕ) :
    (playStrategies σ τ n).2 = playAlice τ (fun k ↦ (playStrategies σ τ k).1) n := by
  have hfst := congrArg Prod.fst (playStrategies_last σ τ n)
  rw [playStrategies_last, playAlice_apply]; dsimp only; congr 1; funext j
  by_cases hj : j.val < n
  · simp only [hj, ↓reduceDIte]
    exact congrArg Prod.fst
      (playStrategiesRec_of_le σ τ (Nat.succ_le_of_lt hj) j.val (Nat.lt_succ_self _))
  · simp only [hj, ↓reduceDIte]; rw [show j.val = n by omega, hfst]

/-- Equation characterizing `playStrategies` via `playBob` and `playAlice`. -/
theorem playStrategies_def (n : ℕ) : playStrategies σ τ n =
    (playBob σ (fun k ↦ (playStrategies σ τ k).2) n,
     playAlice τ (fun k ↦ (playStrategies σ τ k).1) n) :=
  Prod.ext (playStrategies_fst_eq_playBob σ τ n) (playStrategies_snd_eq_playAlice σ τ n)

@[simp, grind =] theorem playStrategies_zero_fst : (playStrategies σ τ 0).1 = σ 0 Fin.elim0 := by
  rw [playStrategies_fst_eq_playBob, playBob_apply]; congr 1; funext j; exact Fin.elim0 j
end JointPlay

section LegalityDefs
variable (α β : ℝ)
/-- One legal shrinking move: `J` is positive-length, `J ⊆ I`, and `J.length = r * I.length`. -/
def IsLegalMove (r : ℝ) (I J : Interval) : Prop :=
  IsPosInterval J ∧ J.toSet ⊆ I.toSet ∧ J.length = r * I.length

theorem isLegalMove_def (r : ℝ) (I J : Interval) :
    IsLegalMove r I J = (IsPosInterval J ∧ J.toSet ⊆ I.toSet ∧ J.length = r * I.length) := by rfl

@[grind =] theorem isLegalMove_iff (r : ℝ) (I J : Interval) :
    IsLegalMove r I J ↔ IsPosInterval J ∧ J.toSet ⊆ I.toSet ∧ J.length = r * I.length := .rfl

/-- Legality of a finite prefix `(B 0, A 0, ..., A (n - 1), B n)` ending with Bob's move `B n`. -/
def IsLegalBobPrefix (n : ℕ) (B : Fin (n + 1) → Interval) (A : Fin n → Interval) : Prop :=
  IsPosInterval (B 0) ∧ (∀ k, IsLegalMove α (B k.castSucc) (A k)) ∧
    (∀ k, IsLegalMove β (A k) (B k.succ))

theorem isLegalBobPrefix_def (n : ℕ) (B : Fin (n + 1) → Interval) (A : Fin n → Interval) :
    IsLegalBobPrefix α β n B A = (IsPosInterval (B 0) ∧
      (∀ k, IsLegalMove α (B k.castSucc) (A k)) ∧ (∀ k, IsLegalMove β (A k) (B k.succ))) := by rfl

@[grind =] theorem isLegalBobPrefix_iff (n : ℕ) (B : Fin (n + 1) → Interval)
    (A : Fin n → Interval) : IsLegalBobPrefix α β n B A ↔ IsPosInterval (B 0) ∧
      (∀ k, IsLegalMove α (B k.castSucc) (A k)) ∧ (∀ k, IsLegalMove β (A k) (B k.succ)) := .rfl

/-- Legality of a finite prefix `(B 0, A 0, ..., B (n - 1), A (n - 1))` ending with Alice. -/
def IsLegalAlicePrefix (n : ℕ) (B A : Fin n → Interval) : Prop :=
  (∀ h0 : 0 < n, IsPosInterval (B ⟨0, h0⟩)) ∧ (∀ k, IsLegalMove α (B k) (A k)) ∧
    (∀ (k : Fin n) (hk : k.val + 1 < n), IsLegalMove β (A k) (B ⟨k.val + 1, hk⟩))

theorem isLegalAlicePrefix_def (n : ℕ) (B A : Fin n → Interval) :
    IsLegalAlicePrefix α β n B A = ((∀ h0 : 0 < n, IsPosInterval (B ⟨0, h0⟩)) ∧
      (∀ k, IsLegalMove α (B k) (A k)) ∧
      (∀ (k : Fin n) (hk : k.val + 1 < n), IsLegalMove β (A k) (B ⟨k.val + 1, hk⟩))) := by rfl

@[grind =] theorem isLegalAlicePrefix_iff (n : ℕ) (B A : Fin n → Interval) :
    IsLegalAlicePrefix α β n B A ↔ (∀ h0 : 0 < n, IsPosInterval (B ⟨0, h0⟩)) ∧
      (∀ k, IsLegalMove α (B k) (A k)) ∧
      (∀ (k : Fin n) (hk : k.val + 1 < n), IsLegalMove β (A k) (B ⟨k.val + 1, hk⟩)) := .rfl

/-- Legality of an infinite play `(B, A)` in Schmidt's `(α, β)`-game. -/
def IsLegalPlay (B A : ℕ → Interval) : Prop :=
  IsPosInterval (B 0) ∧ (∀ n, IsLegalMove α (B n) (A n)) ∧ (∀ n, IsLegalMove β (A n) (B (n + 1)))

theorem isLegalPlay_def (B A : ℕ → Interval) : IsLegalPlay α β B A = (IsPosInterval (B 0) ∧
    (∀ n, IsLegalMove α (B n) (A n)) ∧ (∀ n, IsLegalMove β (A n) (B (n + 1)))) := by rfl

@[grind =] theorem isLegalPlay_iff (B A : ℕ → Interval) : IsLegalPlay α β B A ↔
    IsPosInterval (B 0) ∧ (∀ n, IsLegalMove α (B n) (A n)) ∧
      (∀ n, IsLegalMove β (A n) (B (n + 1))) := .rfl

/-- Alice strategy `τ` is legal for `(α, β)` if it answers every legal Bob prefix legally. -/
def IsLegalAliceStrategy (τ : AliceStrategy) : Prop := ∀ (n : ℕ) (B : Fin (n + 1) → Interval),
  IsLegalBobPrefix α β n B (prefixAlice τ B) → IsLegalMove α (B (Fin.last n)) (τ n B)

theorem isLegalAliceStrategy_def (τ : AliceStrategy) : IsLegalAliceStrategy α β τ =
    (∀ (n : ℕ) (B : Fin (n + 1) → Interval), IsLegalBobPrefix α β n B (prefixAlice τ B) →
      IsLegalMove α (B (Fin.last n)) (τ n B)) := by rfl

@[grind =] theorem isLegalAliceStrategy_iff (τ : AliceStrategy) :
    IsLegalAliceStrategy α β τ ↔ ∀ (n : ℕ) (B : Fin (n + 1) → Interval),
      IsLegalBobPrefix α β n B (prefixAlice τ B) → IsLegalMove α (B (Fin.last n)) (τ n B) := .rfl

/-- Alice strategy `τ` is legal from `B₀` if it answers every legal Bob prefix from `B₀`. -/
def IsLegalAliceStrategyFrom (B₀ : Interval) (τ : AliceStrategy) : Prop :=
  ∀ (n : ℕ) (B : Fin (n + 1) → Interval), B 0 = B₀ →
    IsLegalBobPrefix α β n B (prefixAlice τ B) → IsLegalMove α (B (Fin.last n)) (τ n B)

theorem isLegalAliceStrategyFrom_def (B₀ : Interval) (τ : AliceStrategy) :
    IsLegalAliceStrategyFrom α β B₀ τ = (∀ (n : ℕ) (B : Fin (n + 1) → Interval), B 0 = B₀ →
      IsLegalBobPrefix α β n B (prefixAlice τ B) → IsLegalMove α (B (Fin.last n)) (τ n B)) := by rfl

@[grind =] theorem isLegalAliceStrategyFrom_iff (B₀ : Interval) (τ : AliceStrategy) :
    IsLegalAliceStrategyFrom α β B₀ τ ↔ ∀ (n : ℕ) (B : Fin (n + 1) → Interval), B 0 = B₀ →
      IsLegalBobPrefix α β n B (prefixAlice τ B) → IsLegalMove α (B (Fin.last n)) (τ n B) := .rfl

/-- Bob strategy `σ` is legal for `(α, β)` if its start is positive and moves are legal. -/
def IsLegalBobStrategy (σ : BobStrategy) : Prop :=
  IsPosInterval (σ 0 Fin.elim0) ∧ ∀ (n : ℕ) (A : Fin (n + 1) → Interval),
    IsLegalAlicePrefix α β (n + 1) (prefixBob σ A) A → IsLegalMove β (A (Fin.last n)) (σ (n + 1) A)

theorem isLegalBobStrategy_def (σ : BobStrategy) : IsLegalBobStrategy α β σ =
    (IsPosInterval (σ 0 Fin.elim0) ∧ ∀ (n : ℕ) (A : Fin (n + 1) → Interval),
      IsLegalAlicePrefix α β (n + 1) (prefixBob σ A) A →
        IsLegalMove β (A (Fin.last n)) (σ (n + 1) A)) := by rfl

@[grind =] theorem isLegalBobStrategy_iff (σ : BobStrategy) : IsLegalBobStrategy α β σ ↔
    IsPosInterval (σ 0 Fin.elim0) ∧ ∀ (n : ℕ) (A : Fin (n + 1) → Interval),
      IsLegalAlicePrefix α β (n + 1) (prefixBob σ A) A →
        IsLegalMove β (A (Fin.last n)) (σ (n + 1) A) := .rfl
end LegalityDefs

/-- A global legal Alice strategy is legal from every initial move `B₀`. -/
theorem IsLegalAliceStrategy.from {α β : ℝ} {τ : AliceStrategy}
    (h : IsLegalAliceStrategy α β τ) (B₀ : Interval) : IsLegalAliceStrategyFrom α β B₀ τ :=
  fun n B _ hpre ↦ h n B hpre

section LegalPlayProps
variable {α β : ℝ} {B A : ℕ → Interval}
/-- Every Bob interval in a legal play has positive length. -/
theorem IsLegalPlay.isPosInterval_bob (h : IsLegalPlay α β B A) : ∀ n, IsPosInterval (B n)
  | 0 => h.1 | n + 1 => (h.2.2 n).1

/-- Every Alice interval in a legal play has positive length. -/
theorem IsLegalPlay.isPosInterval_alice (h : IsLegalPlay α β B A) (n : ℕ) :
    IsPosInterval (A n) := (h.2.1 n).1

/-- Any legal play forces `0 < α`. -/
theorem IsLegalPlay.alpha_pos (h : IsLegalPlay α β B A) : 0 < α :=
  pos_of_mul_pos_left ((h.2.1 0).2.2 ▸ (h.2.1 0).1) h.1.length_nonneg

/-- Any legal play forces `0 < β`. -/
theorem IsLegalPlay.beta_pos (h : IsLegalPlay α β B A) : 0 < β :=
  pos_of_mul_pos_left ((h.2.2 0).2.2 ▸ (h.2.2 0).1) (h.2.1 0).1.length_nonneg

/-- Exact geometric formula for the length of Bob's `n`-th move in a legal play. -/
theorem IsLegalPlay.length_bob (h : IsLegalPlay α β B A) :
    ∀ n, (B n).length = (α * β) ^ n * (B 0).length
  | 0 => by simp
  | n + 1 => by rw [(h.2.2 n).2.2, (h.2.1 n).2.2, h.length_bob n, pow_succ]; ring

/-- Exact geometric formula for the length of Alice's `n`-th move in a legal play. -/
theorem IsLegalPlay.length_alice (h : IsLegalPlay α β B A) (n : ℕ) :
    (A n).length = α * (α * β) ^ n * (B 0).length := by rw [(h.2.1 n).2.2, h.length_bob n]; ring

/-- Bob's moves form an antitone sequence of closed intervals. -/
theorem IsLegalPlay.antitone_bob (h : IsLegalPlay α β B A) : Antitone (fun n ↦ (B n).toSet) :=
  antitone_nat_of_succ_le fun n ↦ (h.2.2 n).2.1.trans (h.2.1 n).2.1

/-- Alice's moves form an antitone sequence of closed intervals. -/
theorem IsLegalPlay.antitone_alice (h : IsLegalPlay α β B A) : Antitone (fun n ↦ (A n).toSet) :=
  antitone_nat_of_succ_le fun n ↦ (h.2.1 (n + 1)).2.1.trans (h.2.2 n).2.1

/-- Alice's and Bob's moves share the exact same countable intersection. -/
theorem IsLegalPlay.iInter_alice_eq_iInter_bob (h : IsLegalPlay α β B A) :
    (⋂ n, (A n).toSet) = ⋂ n, (B n).toSet :=
  Set.Subset.antisymm (Set.iInter_mono fun n ↦ (h.2.1 n).2.1) (Set.subset_iInter fun n ↦
    (Set.iInter_subset (fun k ↦ (B k).toSet) (n + 1)).trans (h.2.2 n).2.1)

/-- By Cantor's intersection theorem, the intersection of a legal play is always nonempty. -/
theorem IsLegalPlay.nonempty_iInter (h : IsLegalPlay α β B A) : (⋂ n, (A n).toSet).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n ↦ (A n).toSet)
    (fun n ↦ (h.2.1 (n + 1)).2.1.trans (h.2.2 n).2.1)
    (fun n ↦ (h.isPosInterval_alice n).nonempty_toSet)
    (Interval.isCompact_toSet (A 0)) (fun n ↦ Interval.isClosed_toSet (A n))
end LegalPlayProps

/-- The joint play of a legal Bob strategy `σ` and an Alice strategy `τ` legal from `σ`'s start
is a legal play. -/
theorem isLegalPlay_playStrategies_from {α β : ℝ} {σ : BobStrategy} {τ : AliceStrategy}
    (hσ : IsLegalBobStrategy α β σ) (hτ : IsLegalAliceStrategyFrom α β (σ 0 Fin.elim0) τ) :
    IsLegalPlay α β (fun n ↦ (playStrategies σ τ n).1) (fun n ↦ (playStrategies σ τ n).2) := by
  set B := fun n ↦ (playStrategies σ τ n).1; set A := fun n ↦ (playStrategies σ τ n).2
  have hB0_eq : B 0 = σ 0 Fin.elim0 := playStrategies_zero_fst σ τ
  have hB0_pos : IsPosInterval (B 0) := hB0_eq ▸ hσ.1
  have hstep : ∀ n : ℕ, (∀ k ≤ n, IsLegalMove α (B k) (A k)) ∧
      (∀ k < n, IsLegalMove β (A k) (B (k + 1))) := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      simpa [A, B, playStrategies_snd_eq_playAlice] using hτ 0 (fun i ↦ B i.val) hB0_eq
        ⟨by simpa only [Fin.val_zero] using hB0_pos, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
    | succ n ih =>
      have hprefB : prefixBob σ (fun i : Fin (n + 1) ↦ A i.val) = fun i ↦ B i.val := funext fun i ↦
        by simpa [B, A, prefixBob_apply, playBob_apply] using
          (playStrategies_fst_eq_playBob σ τ i.val).symm
      have hBn1 : IsLegalMove β (A n) (B (n + 1)) := by
        simpa [B, A, playStrategies_fst_eq_playBob] using hσ.2 n (fun i ↦ A i.val)
          (hprefB ▸ ⟨fun _ ↦ hB0_pos, fun k ↦ ih.1 k.val (Nat.lt_succ_iff.mp k.isLt),
            fun k hk ↦ ih.2 k.val (Nat.lt_of_succ_lt_succ hk)⟩)
      have hB_lt : ∀ k < n + 1, IsLegalMove β (A k) (B (k + 1)) := fun k hk ↦
        (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (ih.2 k) (fun h ↦ h ▸ hBn1)
      have hprefA : prefixAlice τ (fun i : Fin (n + 2) ↦ B i.val) = fun i ↦ A i.val :=
        funext fun i ↦ by simpa [A, B, prefixAlice_apply, playAlice_apply] using
          (playStrategies_snd_eq_playAlice σ τ i.val).symm
      have hAn1 : IsLegalMove α (B (n + 1)) (A (n + 1)) := by
        simpa [A, B, playStrategies_snd_eq_playAlice] using hτ (n + 1) (fun i ↦ B i.val) hB0_eq
          (hprefA ▸ ⟨by simpa only [Fin.val_zero] using hB0_pos,
            fun k ↦ ih.1 k.val (Nat.lt_succ_iff.mp k.isLt), fun k ↦ hB_lt k.val k.isLt⟩)
      exact ⟨fun k hk ↦ (Nat.eq_or_lt_of_le hk).elim (fun h ↦ h ▸ hAn1)
        (fun h ↦ ih.1 k (Nat.lt_succ_iff.mp h)), hB_lt⟩
  exact ⟨hB0_pos, fun n ↦ (hstep n).1 n le_rfl, fun n ↦ (hstep (n + 1)).2 n (Nat.lt_succ_self n)⟩

/-- The joint play of a legal Bob strategy `σ` and a global legal Alice strategy `τ` is legal. -/
theorem isLegalPlay_playStrategies {α β : ℝ} {σ : BobStrategy} {τ : AliceStrategy}
    (hσ : IsLegalBobStrategy α β σ) (hτ : IsLegalAliceStrategy α β τ) :
    IsLegalPlay α β (fun n ↦ (playStrategies σ τ n).1) (fun n ↦ (playStrategies σ τ n).2) :=
  isLegalPlay_playStrategies_from hσ (hτ.from (σ 0 Fin.elim0))

private lemma isLegalMove_ofCenterLength {r : ℝ} {I : Interval} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hI : IsPosInterval I) : IsLegalMove r I (Interval.ofCenterLength I.center (r * I.length)) :=
  ⟨by rw [isPosInterval_iff, Interval.length_ofCenterLength]; exact mul_pos hr0 hI.length_pos,
    Interval.ofCenterLength_center_subset (mul_le_of_le_one_left hI.length_nonneg hr1), by simp⟩

private noncomputable def centerAliceStrategy (α : ℝ) : AliceStrategy :=
  fun n B ↦ Interval.ofCenterLength (B (Fin.last n)).center (α * (B (Fin.last n)).length)

private lemma isLegalAliceStrategy_centerAlice {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsLegalAliceStrategy α β (centerAliceStrategy α) := fun n B hpre ↦
  isLegalMove_ofCenterLength hα0 hα1 (match n, B, hpre with
    | 0, _, h => h.1 | m + 1, _, h => (h.2.2 (Fin.last m)).1)

private noncomputable def centerBobStrategy (β : ℝ) (B₀ : Interval) : BobStrategy
  | 0, _ => B₀
  | n + 1, A => Interval.ofCenterLength (A (Fin.last n)).center (β * (A (Fin.last n)).length)

private lemma isLegalBobStrategy_centerBob {α β : ℝ} {B₀ : Interval}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hB₀ : IsPosInterval B₀) :
    IsLegalBobStrategy α β (centerBobStrategy β B₀) :=
  ⟨hB₀, fun n _ hpre ↦ isLegalMove_ofCenterLength hβ0 hβ1 (hpre.2.1 (Fin.last n)).1⟩

/-- Any Alice strategy legal from `B₀` admits a legal play starting at `B₀` when `0 < β ≤ 1`. -/
theorem exists_isLegalPlay_of_isLegalAliceStrategyFrom {α β : ℝ} {B₀ : Interval}
    {τ : AliceStrategy} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hB₀ : IsPosInterval B₀)
    (hτ : IsLegalAliceStrategyFrom α β B₀ τ) :
    ∃ B : ℕ → Interval, B 0 = B₀ ∧ IsLegalPlay α β B (playAlice τ B) :=
  let σ := centerBobStrategy β B₀
  ⟨fun n ↦ (playStrategies σ τ n).1, by simp [σ, centerBobStrategy],
    (funext fun n ↦ playStrategies_snd_eq_playAlice σ τ n) ▸
      isLegalPlay_playStrategies_from (isLegalBobStrategy_centerBob hβ0 hβ1 hB₀) hτ⟩

/-- Any legal Bob strategy admits a legal play provided `0 < α ≤ 1`. -/
theorem exists_isLegalPlay_of_isLegalBobStrategy {α β : ℝ} {σ : BobStrategy}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hσ : IsLegalBobStrategy α β σ) :
    ∃ A : ℕ → Interval, IsLegalPlay α β (playBob σ A) A :=
  let τ := centerAliceStrategy α
  ⟨fun n ↦ (playStrategies σ τ n).2,
    (funext fun n ↦ playStrategies_fst_eq_playBob σ τ n) ▸
      isLegalPlay_playStrategies hσ (isLegalAliceStrategy_centerAlice hα0 hα1)⟩

/-! ### Cantor nested-interval uniqueness and limit point -/

/-- When `α * β < 1`, every legal play determines a unique point in `⋂ n, (A n).toSet`. -/
theorem existsUnique_mem_iInter_of_isLegalPlay {α β : ℝ} {B A : ℕ → Interval}
    (hαβ : α * β < 1) (hplay : IsLegalPlay α β B A) : ∃! x : ℝ, x ∈ ⋂ n, (A n).toSet := by
  obtain ⟨x, hx⟩ := hplay.nonempty_iInter; refine ⟨x, hx, fun y hy ↦ ?_⟩
  have htend : Filter.Tendsto (fun n : ℕ ↦ α * (α * β) ^ n * (B 0).length)
      Filter.atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg hplay.alpha_pos.le hplay.beta_pos.le) hαβ).const_mul α).mul_const (B 0).length
  have hdist : ∀ n, |y - x| ≤ α * (α * β) ^ n * (B 0).length := fun n ↦ by
    have hxn := Set.mem_iInter.mp hx n; have hyn := Set.mem_iInter.mp hy n
    rw [Interval.mem_toSet_iff] at hxn hyn
    rw [← hplay.length_alice n, Interval.length_def, abs_le]; exact ⟨by linarith, by linarith⟩
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hdist) (abs_nonneg _)))

section LimitPoint
variable {α β : ℝ} {B A : ℕ → Interval} (hplay : IsLegalPlay α β B A) (hαβ : α * β < 1)
/-- The unique limit point of a legal play when `α * β < 1`. -/
noncomputable def IsLegalPlay.limitPoint : ℝ :=
  (existsUnique_mem_iInter_of_isLegalPlay hαβ hplay).choose

theorem IsLegalPlay.limitPoint_def :
    hplay.limitPoint hαβ = (existsUnique_mem_iInter_of_isLegalPlay hαβ hplay).choose := by rfl

/-- The limit point lies in the intersection of Alice's moves. -/
theorem IsLegalPlay.limitPoint_mem_iInter_alice : hplay.limitPoint hαβ ∈ ⋂ n, (A n).toSet :=
  (existsUnique_mem_iInter_of_isLegalPlay hαβ hplay).choose_spec.1

/-- The limit point belongs to every Alice interval `A n`. -/
theorem IsLegalPlay.limitPoint_mem_alice (n : ℕ) : hplay.limitPoint hαβ ∈ (A n).toSet :=
  Set.mem_iInter.mp (hplay.limitPoint_mem_iInter_alice hαβ) n

/-- The limit point belongs to every Bob interval `B n`. -/
theorem IsLegalPlay.limitPoint_mem_bob (n : ℕ) : hplay.limitPoint hαβ ∈ (B n).toSet :=
  (hplay.2.1 n).2.1 (hplay.limitPoint_mem_alice hαβ n)

/-- Uniqueness of the limit point: any element of `⋂ n, (A n).toSet` equals `limitPoint`. -/
theorem IsLegalPlay.limitPoint_unique {x : ℝ} (hx : x ∈ ⋂ n, (A n).toSet) :
    x = hplay.limitPoint hαβ :=
  (existsUnique_mem_iInter_of_isLegalPlay hαβ hplay).choose_spec.2 x hx

/-- The intersection of Alice's intervals equals `{limitPoint}`. -/
theorem IsLegalPlay.iInter_alice_eq_singleton : (⋂ n, (A n).toSet) = {hplay.limitPoint hαβ} := by
  ext x; exact ⟨hplay.limitPoint_unique hαβ, fun hx ↦ hx ▸ hplay.limitPoint_mem_iInter_alice hαβ⟩

/-- The intersection of Bob's intervals equals `{limitPoint}`. -/
theorem IsLegalPlay.iInter_bob_eq_singleton : (⋂ n, (B n).toSet) = {hplay.limitPoint hαβ} := by
  rw [← hplay.iInter_alice_eq_iInter_bob, hplay.iInter_alice_eq_singleton hαβ]
end LimitPoint

/-! ### Winning, losing, determined, undetermined, and parametric predicates -/

section OutcomeDefs
variable (α β : ℝ)
/-- Winning Alice strategy for `(α, β, T)`: legal and forces every play's intersection into `T`. -/
def IsWinningAliceStrategy (T : Set ℝ) (τ : AliceStrategy) : Prop :=
  IsLegalAliceStrategy α β τ ∧
    ∀ B, IsLegalPlay α β B (playAlice τ B) → (⋂ n, (playAlice τ B n).toSet) ⊆ T

theorem isWinningAliceStrategy_def (T : Set ℝ) (τ : AliceStrategy) :
    IsWinningAliceStrategy α β T τ = (IsLegalAliceStrategy α β τ ∧
      ∀ B, IsLegalPlay α β B (playAlice τ B) → (⋂ n, (playAlice τ B n).toSet) ⊆ T) := by rfl

@[grind =] theorem isWinningAliceStrategy_iff (T : Set ℝ) (τ : AliceStrategy) :
    IsWinningAliceStrategy α β T τ ↔ IsLegalAliceStrategy α β τ ∧
      ∀ B, IsLegalPlay α β B (playAlice τ B) → (⋂ n, (playAlice τ B n).toSet) ⊆ T := .rfl

/-- Winning Alice strategy from initial move `B₀` for `(α, β, T)`. -/
def IsWinningAliceStrategyFrom (B₀ : Interval) (T : Set ℝ) (τ : AliceStrategy) : Prop :=
  IsLegalAliceStrategyFrom α β B₀ τ ∧
    ∀ B, B 0 = B₀ → IsLegalPlay α β B (playAlice τ B) → (⋂ n, (playAlice τ B n).toSet) ⊆ T

theorem isWinningAliceStrategyFrom_def (B₀ : Interval) (T : Set ℝ) (τ : AliceStrategy) :
    IsWinningAliceStrategyFrom α β B₀ T τ = (IsLegalAliceStrategyFrom α β B₀ τ ∧
      ∀ B, B 0 = B₀ → IsLegalPlay α β B (playAlice τ B) → (⋂ n, (playAlice τ B n).toSet) ⊆ T) := by
  rfl

@[grind =] theorem isWinningAliceStrategyFrom_iff (B₀ : Interval) (T : Set ℝ)
    (τ : AliceStrategy) : IsWinningAliceStrategyFrom α β B₀ T τ ↔
      IsLegalAliceStrategyFrom α β B₀ τ ∧ ∀ B, B 0 = B₀ → IsLegalPlay α β B (playAlice τ B) →
        (⋂ n, (playAlice τ B n).toSet) ⊆ T := .rfl

/-- Winning Bob strategy for `(α, β, T)`: legal and keeps every play's intersection off `T`. -/
def IsWinningBobStrategy (T : Set ℝ) (σ : BobStrategy) : Prop :=
  IsLegalBobStrategy α β σ ∧
    ∀ A, IsLegalPlay α β (playBob σ A) A → Disjoint (⋂ n, (A n).toSet) T

theorem isWinningBobStrategy_def (T : Set ℝ) (σ : BobStrategy) :
    IsWinningBobStrategy α β T σ = (IsLegalBobStrategy α β σ ∧
      ∀ A, IsLegalPlay α β (playBob σ A) A → Disjoint (⋂ n, (A n).toSet) T) := by rfl

@[grind =] theorem isWinningBobStrategy_iff (T : Set ℝ) (σ : BobStrategy) :
    IsWinningBobStrategy α β T σ ↔ IsLegalBobStrategy α β σ ∧
      ∀ A, IsLegalPlay α β (playBob σ A) A → Disjoint (⋂ n, (A n).toSet) T := .rfl
section
variable (T : Set ℝ)
/-- `T` is `(α, β)`-winning if Alice has a winning strategy for `(α, β, T)`. -/
def IsWinning : Prop := ∃ τ, IsWinningAliceStrategy α β T τ

theorem isWinning_def : IsWinning α β T = ∃ τ, IsWinningAliceStrategy α β T τ := by rfl

@[grind =] theorem isWinning_iff :
    IsWinning α β T ↔ ∃ τ, IsWinningAliceStrategy α β T τ := .rfl

/-- `T` is `(α, β)`-losing if Bob has a winning strategy for `(α, β, T)`. -/
def IsLosing : Prop := ∃ σ, IsWinningBobStrategy α β T σ

theorem isLosing_def : IsLosing α β T = ∃ σ, IsWinningBobStrategy α β T σ := by rfl

@[grind =] theorem isLosing_iff : IsLosing α β T ↔ ∃ σ, IsWinningBobStrategy α β T σ := .rfl

/-- `T` is `(α, β)`-determined if either Alice or Bob has a winning strategy. -/
def IsDetermined : Prop := IsWinning α β T ∨ IsLosing α β T

theorem isDetermined_def : IsDetermined α β T = (IsWinning α β T ∨ IsLosing α β T) := by rfl

@[simp, grind =] theorem isDetermined_iff :
    IsDetermined α β T ↔ IsWinning α β T ∨ IsLosing α β T := .rfl

/-- `T` is `(α, β)`-undetermined if neither player has a winning strategy. -/
def IsUndetermined : Prop := ¬ IsDetermined α β T

theorem isUndetermined_def : IsUndetermined α β T = ¬ IsDetermined α β T := by rfl

@[simp, grind =] theorem isUndetermined_iff :
    IsUndetermined α β T ↔ ¬ IsWinning α β T ∧ ¬ IsLosing α β T := by
  rw [isUndetermined_def, isDetermined_iff, not_or]

/-- `T` is `α`-winning if it is `(α, β)`-winning for every `β ∈ (0, 1)`. -/
def IsAlphaWinning : Prop := ∀ β, 0 < β → β < 1 → IsWinning α β T

theorem isAlphaWinning_def : IsAlphaWinning α T = ∀ β, 0 < β → β < 1 → IsWinning α β T := by rfl

@[grind =] theorem isAlphaWinning_iff :
    IsAlphaWinning α T ↔ ∀ β, 0 < β → β < 1 → IsWinning α β T := .rfl
end
/-- `T` is `(α, β, B₀)`-winning if Alice has a winning strategy starting from `B₀`. -/
def IsWinningFrom (B₀ : Interval) (T : Set ℝ) : Prop := ∃ τ, IsWinningAliceStrategyFrom α β B₀ T τ

theorem isWinningFrom_def (B₀ : Interval) (T : Set ℝ) :
    IsWinningFrom α β B₀ T = ∃ τ, IsWinningAliceStrategyFrom α β B₀ T τ := by rfl

@[grind =] theorem isWinningFrom_iff (B₀ : Interval) (T : Set ℝ) :
    IsWinningFrom α β B₀ T ↔ ∃ τ, IsWinningAliceStrategyFrom α β B₀ T τ := .rfl

/-- `T` is `(α, β, ρ)`-winning if Alice wins against all initial moves of diameter `ρ`. -/
def IsWinningOfDiam (ρ : ℝ) (T : Set ℝ) : Prop :=
  ∃ τ, ∀ B₀ : Interval, B₀.length = ρ → IsWinningAliceStrategyFrom α β B₀ T τ

theorem isWinningOfDiam_def (ρ : ℝ) (T : Set ℝ) : IsWinningOfDiam α β ρ T =
    ∃ τ, ∀ B₀ : Interval, B₀.length = ρ → IsWinningAliceStrategyFrom α β B₀ T τ := by rfl

@[grind =] theorem isWinningOfDiam_iff (ρ : ℝ) (T : Set ℝ) : IsWinningOfDiam α β ρ T ↔
    ∃ τ, ∀ B₀ : Interval, B₀.length = ρ → IsWinningAliceStrategyFrom α β B₀ T τ := .rfl
end OutcomeDefs

/-! ### Structural properties: monotonicity, determinacy, global/local equivalence -/

section Structural
variable {α β ρ : ℝ} {B₀ : Interval} {S T : Set ℝ}
/-- `(α, β)`-winning is upward-closed under set inclusion. -/
theorem IsWinning.mono (hS : IsWinning α β S) (hST : S ⊆ T) : IsWinning α β T :=
  let ⟨τ, hleg, hwin⟩ := hS; ⟨τ, hleg, fun B hplay ↦ (hwin B hplay).trans hST⟩

/-- Fixed-start winning is upward-closed under set inclusion. -/
theorem IsWinningFrom.mono (hS : IsWinningFrom α β B₀ S) (hST : S ⊆ T) :
    IsWinningFrom α β B₀ T :=
  let ⟨τ, hleg, hwin⟩ := hS; ⟨τ, hleg, fun B hB0 hplay ↦ (hwin B hB0 hplay).trans hST⟩

/-- Fixed-diameter winning is upward-closed under set inclusion. -/
theorem IsWinningOfDiam.mono (hS : IsWinningOfDiam α β ρ S) (hST : S ⊆ T) :
    IsWinningOfDiam α β ρ T :=
  let ⟨τ, hτ⟩ := hS
  ⟨τ, fun C hc ↦ ⟨(hτ C hc).1, fun B h0 hplay ↦ ((hτ C hc).2 B h0 hplay).trans hST⟩⟩

/-- `α`-winning is upward-closed under set inclusion. -/
theorem IsAlphaWinning.mono (hS : IsAlphaWinning α S) (hST : S ⊆ T) : IsAlphaWinning α T :=
  fun β hβ0 hβ1 ↦ (hS β hβ0 hβ1).mono hST

/-- `(α, β)`-losing is downward-closed under set inclusion. -/
theorem IsLosing.anti (hT : IsLosing α β T) (hST : S ⊆ T) : IsLosing α β S :=
  let ⟨σ, hleg, hlose⟩ := hT; ⟨σ, hleg, fun A hplay ↦ (hlose A hplay).mono_right hST⟩

/-- If Alice can win from `B₀`, then no Bob strategy starting at `B₀` can win for Bob. -/
theorem IsWinningFrom.not_isWinningBobStrategy {σ : BobStrategy}
    (hwin : IsWinningFrom α β B₀ T) (hσ0 : σ 0 Fin.elim0 = B₀) :
    ¬ IsWinningBobStrategy α β T σ := fun hBob ↦ by
  rcases hwin with ⟨τ, hτleg, hτwin⟩
  have hplay := isLegalPlay_playStrategies_from hBob.1 (hσ0 ▸ hτleg)
  have hAeq : (fun n ↦ (playStrategies σ τ n).2) = playAlice τ (fun n ↦ (playStrategies σ τ n).1) :=
    funext fun n ↦ playStrategies_snd_eq_playAlice σ τ n
  have hBeq : (fun n ↦ (playStrategies σ τ n).1) = playBob σ (fun n ↦ (playStrategies σ τ n).2) :=
    funext fun n ↦ playStrategies_fst_eq_playBob σ τ n
  have hsub : (⋂ n, (playStrategies σ τ n).2.toSet) ⊆ T := by
    have h := hτwin _ (by rw [playStrategies_zero_fst, hσ0]) (hAeq ▸ hplay)
    simpa only [← playStrategies_snd_eq_playAlice] using h
  obtain ⟨x, hx⟩ := hplay.nonempty_iInter
  exact Set.disjoint_left.mp (hBob.2 _ (hBeq ▸ hplay)) hx (hsub hx)

/-- No set can simultaneously be `(α, β)`-winning and `(α, β)`-losing. -/
theorem IsWinning.not_isLosing (hwin : IsWinning α β T) : ¬ IsLosing α β T := fun ⟨σ, hσ⟩ ↦ by
  rcases hwin with ⟨τ, hleg, hτ⟩
  have hfrom : IsWinningFrom α β (σ 0 Fin.elim0) T :=
    ⟨τ, hleg.from (σ 0 Fin.elim0), fun B _ hplay ↦ hτ B hplay⟩
  exact hfrom.not_isWinningBobStrategy rfl hσ

/-- Every `(α, β)`-winning set is `(α, β)`-determined. -/
theorem IsWinning.isDetermined (hwin : IsWinning α β T) : IsDetermined α β T := Or.inl hwin

/-- Every `(α, β)`-losing set is `(α, β)`-determined. -/
theorem IsLosing.isDetermined (hlose : IsLosing α β T) : IsDetermined α β T := Or.inr hlose

private theorem stitch_from {P : Interval → Prop} (h : ∀ B₀, P B₀ → IsWinningFrom α β B₀ T) :
    ∃ τ, ∀ B₀, P B₀ → IsWinningAliceStrategyFrom α β B₀ T τ := by
  classical
  let F : Interval → AliceStrategy := fun B₀ ↦
    if hP : P B₀ then (h B₀ hP).choose else fun _ _ ↦ ⟨0, 0⟩
  refine ⟨fun n B ↦ F (B 0) n B, fun B₀ hP ↦ ⟨fun n B hB0 hpre ↦ ?_, fun B hB0 hplay ↦ ?_⟩⟩
  · have hF : F B₀ = (h B₀ hP).choose := by simp only [F, hP, ↓reduceDIte]
    have heq : prefixAlice (fun m C ↦ F (C 0) m C) B = prefixAlice (h B₀ hP).choose B :=
      funext fun k ↦ by change F (B 0) k.val _ = _; rw [hB0, hF]; rfl
    simpa only [hB0, hF] using (h B₀ hP).choose_spec.1 n B hB0 (heq ▸ hpre)
  · have hF : F B₀ = (h B₀ hP).choose := by simp only [F, hP, ↓reduceDIte]
    have heq : playAlice (fun m C ↦ F (C 0) m C) B = playAlice (h B₀ hP).choose B :=
      funext fun n ↦ by change F (B 0) n _ = _; rw [hB0, hF]; rfl
    rw [heq] at hplay ⊢; exact (h B₀ hP).choose_spec.2 B hB0 hplay

/-- `T` is `(α, β)`-winning iff it is `(α, β, B₀)`-winning for every positive interval `B₀`. -/
theorem isWinning_iff_forall_isWinningFrom :
    IsWinning α β T ↔ ∀ B₀ : Interval, IsPosInterval B₀ → IsWinningFrom α β B₀ T :=
  ⟨fun ⟨τ, hleg, hwin⟩ B₀ _ ↦ ⟨τ, hleg.from B₀, fun B _ h ↦ hwin B h⟩, fun h ↦ by
    obtain ⟨τ, hτ⟩ := stitch_from h
    exact ⟨τ, fun n B hpre ↦ (hτ (B 0) hpre.1).1 n B rfl hpre,
      fun B hplay ↦ (hτ (B 0) hplay.1).2 B rfl hplay⟩⟩

/-- `T` is `(α, β, ρ)`-winning iff it is `(α, β, B₀)`-winning for every `B₀` of length `ρ`. -/
theorem isWinningOfDiam_iff_forall_isWinningFrom :
    IsWinningOfDiam α β ρ T ↔ ∀ B₀ : Interval, B₀.length = ρ → IsWinningFrom α β B₀ T :=
  ⟨fun ⟨τ, hτ⟩ B₀ hlen ↦ ⟨τ, hτ B₀ hlen⟩, stitch_from⟩
end Structural

/-! ### Trivial target sets and density -/

section TrivialAndDensity
variable {α β : ℝ} {B₀ : Interval} {T : Set ℝ}
/-- The entire real line `Set.univ` is `(α, β)`-winning whenever `0 < α ≤ 1`. -/
theorem isWinning_univ (hα0 : 0 < α) (hα1 : α ≤ 1) : IsWinning α β Set.univ :=
  ⟨centerAliceStrategy α, isLegalAliceStrategy_centerAlice hα0 hα1, fun _ _ ↦ Set.subset_univ _⟩

/-- The entire real line `Set.univ` is `α`-winning whenever `0 < α ≤ 1`. -/
theorem isAlphaWinning_univ (hα0 : 0 < α) (hα1 : α ≤ 1) : IsAlphaWinning α Set.univ :=
  fun _ _ _ ↦ isWinning_univ hα0 hα1

/-- Any target set disjoint from a positive-length interval `B₀` is losing when `0 < β ≤ 1`. -/
theorem isLosing_of_disjoint_toSet (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hB₀ : IsPosInterval B₀)
    (hd : Disjoint B₀.toSet T) : IsLosing α β T :=
  ⟨centerBobStrategy β B₀, isLegalBobStrategy_centerBob hβ0 hβ1 hB₀, fun A hplay ↦
    hd.mono_left ((Set.iInter_subset (fun n ↦ (A n).toSet) 0).trans (hplay.2.1 0).2.1)⟩

/-- The empty set is `(α, β)`-losing whenever `0 < β ≤ 1`. -/
theorem isLosing_empty (hβ0 : 0 < β) (hβ1 : β ≤ 1) : IsLosing α β ∅ :=
  isLosing_of_disjoint_toSet hβ0 hβ1 (B₀ := ⟨0, 1⟩)
    (by rw [isPosInterval_iff, Interval.length_def]; norm_num) (Set.disjoint_empty _)

/-- The empty set is never `(α, β)`-winning when `0 < β ≤ 1`. -/
theorem not_isWinning_empty (hβ0 : 0 < β) (hβ1 : β ≤ 1) : ¬ IsWinning α β ∅ :=
  fun h ↦ h.not_isLosing (isLosing_empty hβ0 hβ1)

/-- If `T` is winning from a positive interval `B₀` and `0 < β ≤ 1`, then `T` meets `B₀`. -/
theorem IsWinningFrom.inter_toSet_nonempty (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hB₀ : IsPosInterval B₀)
    (hwin : IsWinningFrom α β B₀ T) : (B₀.toSet ∩ T).Nonempty := by
  rcases hwin with ⟨τ, hleg, hτ⟩
  obtain ⟨B, hB0, hplay⟩ := exists_isLegalPlay_of_isLegalAliceStrategyFrom hβ0 hβ1 hB₀ hleg
  obtain ⟨x, hx⟩ := hplay.nonempty_iInter
  exact ⟨x, hB0 ▸ (hplay.2.1 0).2.1 (Set.mem_iInter.mp hx 0), hτ B hB0 hplay hx⟩

/-- Every `(α, β)`-winning set meets every positive-length closed interval when `0 < β ≤ 1`. -/
theorem IsWinning.inter_toSet_nonempty (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hwin : IsWinning α β T)
    (hB₀ : IsPosInterval B₀) : (B₀.toSet ∩ T).Nonempty :=
  ((isWinning_iff_forall_isWinningFrom.mp hwin) B₀ hB₀).inter_toSet_nonempty hβ0 hβ1 hB₀

/-- Any non-dense subset of `ℝ` is `(α, β)`-losing whenever `0 < β ≤ 1`. -/
theorem isLosing_of_not_dense (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hnd : ¬ Dense T) : IsLosing α β T := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall] at hnd; push Not at hnd
  obtain ⟨x, hx⟩ := hnd
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hx
  refine isLosing_of_disjoint_toSet hβ0 hβ1 (B₀ := Interval.ofCenterLength x r)
    (by rw [isPosInterval_iff, Interval.length_ofCenterLength]; exact hr)
    (Set.disjoint_left.mpr fun y hy hyT ↦ ?_)
  rw [Interval.mem_toSet_iff, Interval.left_ofCenterLength, Interval.right_ofCenterLength] at hy
  exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
    (subset_closure hyT)

/-- Every `(α, β)`-winning set is dense in `ℝ` when `0 < β ≤ 1`. -/
theorem IsWinning.dense (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hwin : IsWinning α β T) : Dense T := by
  by_contra hnd; exact hwin.not_isLosing (isLosing_of_not_dense hβ0 hβ1 hnd)

/-- Every `α`-winning set is dense in `ℝ`. -/
theorem IsAlphaWinning.dense (h : IsAlphaWinning α T) : Dense T :=
  (h (1 / 2) (by norm_num) (by norm_num)).dense (by norm_num) (by norm_num)
end TrivialAndDensity

/-! ### Translation and positive scaling invariance -/

section AffineTransport
private lemma transport_set_inv {f g : Interval → Interval} {φ ψ : ℝ → ℝ}
    (hfg : ∀ I, f (g I) = I) (hψφ : ∀ x, ψ (φ x) = x) (hset : ∀ I, (f I).toSet = φ '' I.toSet)
    (I : Interval) : (g I).toSet = ψ '' I.toSet := by
  have h := congrArg (ψ '' ·) (hset (g I)); rw [hfg, Set.image_image] at h
  simpa [hψφ] using h.symm

private lemma isLosing_transport_fwd {α β : ℝ} {T : Set ℝ} {f g : Interval → Interval}
    {φ ψ : ℝ → ℝ} (hfg : ∀ I, f (g I) = I) (hψφ : ∀ x, ψ (φ x) = x)
    (hset : ∀ I, (f I).toSet = φ '' I.toSet) (hpos : ∀ I, IsPosInterval (f I) ↔ IsPosInterval I)
    (hmove : ∀ r I J, IsLegalMove r (f I) (f J) ↔ IsLegalMove r I J) (hlose : IsLosing α β T) :
    IsLosing α β (φ '' T) := by
  rcases hlose with ⟨σ, hleg, hσ⟩
  refine ⟨fun n A ↦ f (σ n fun i ↦ g (A i)), ⟨?_, fun n A hpre ↦ ?_⟩, fun A hplay ↦ ?_⟩
  · have h0 : (fun i : Fin 0 ↦ g (Fin.elim0 i)) = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    dsimp only; rw [h0, hpos]; exact hleg.1
  · have hres := hleg.2 n (fun i ↦ g (A i)) ⟨fun h0 ↦ (hpos _).mp (hpre.1 h0),
      fun k ↦ (hmove _ _ _).mp (by have := hpre.2.1 k; rwa [hfg]),
      fun k hk ↦ (hmove _ _ _).mp (by have := hpre.2.2 k hk; rwa [hfg])⟩
    rwa [← hmove β (g (A (Fin.last n))) _, hfg] at hres
  · have hplay' : IsLegalPlay α β (playBob σ fun k ↦ g (A k)) (fun k ↦ g (A k)) :=
      ⟨(hpos _).mp hplay.1, fun n ↦ (hmove _ _ _).mp (by have := hplay.2.1 n; rwa [hfg]),
        fun n ↦ (hmove _ _ _).mp (by have := hplay.2.2 n; rwa [hfg])⟩
    refine Set.disjoint_left.mpr fun x hx ⟨y, hyT, hyx⟩ ↦ Set.disjoint_left.mp (hσ _ hplay') ?_ hyT
    exact Set.mem_iInter.mpr fun n ↦ by
      have hxn := Set.mem_iInter.mp hx n; rw [← hfg (A n), hset] at hxn
      rcases hxn with ⟨z, hz, hzx⟩; exact (show z = y by rw [← hψφ z, ← hψφ y, hzx, hyx]) ▸ hz
section
variable {α β : ℝ} {T : Set ℝ} {f g : Interval → Interval} {φ ψ : ℝ → ℝ}
  (hfg : ∀ I, f (g I) = I) (hgf : ∀ I, g (f I) = I)
  (hφψ : ∀ x, φ (ψ x) = x) (hψφ : ∀ x, ψ (φ x) = x) (hset : ∀ I, (f I).toSet = φ '' I.toSet)
  (hpos : ∀ I, IsPosInterval (f I) ↔ IsPosInterval I)
  (hmove : ∀ r I J, IsLegalMove r (f I) (f J) ↔ IsLegalMove r I J)
include hfg hgf hφψ hψφ hset hpos hmove
private lemma isWinningFrom_transport {B₀ : Interval} (hwin : IsWinningFrom α β B₀ T) :
    IsWinningFrom α β (f B₀) (φ '' T) := by
  rcases hwin with ⟨τ, hleg, hτ⟩
  have hpg : ∀ I, IsPosInterval (g I) ↔ IsPosInterval I := fun I ↦ by rw [← hpos (g I), hfg I]
  refine ⟨fun n B ↦ f (τ n fun i ↦ g (B i)), fun n B hB0 hpre ↦ ?_, fun B hB0 hplay x hx ↦ ?_⟩
  · have hres := hleg n (fun i ↦ g (B i)) (by simp [hB0, hgf])
      ⟨(hpg (B 0)).mpr hpre.1, fun k ↦ (hmove _ _ _).mp (by have := hpre.2.1 k; rwa [hfg]),
        fun k ↦ (hmove _ _ _).mp (by have := hpre.2.2 k; rwa [hfg])⟩
    rwa [← hmove α (g (B (Fin.last n))) _, hfg] at hres
  · have hplay' : IsLegalPlay α β (fun k ↦ g (B k)) (playAlice τ fun k ↦ g (B k)) :=
      ⟨(hpg (B 0)).mpr hplay.1, fun n ↦ (hmove _ _ _).mp (by have := hplay.2.1 n; rwa [hfg]),
        fun n ↦ (hmove _ _ _).mp (by have := hplay.2.2 n; rwa [hfg])⟩
    have hx' : ψ x ∈ ⋂ n, (playAlice τ (fun k ↦ g (B k)) n).toSet := Set.mem_iInter.mpr fun n ↦ by
      have hxn : x ∈ (f (playAlice τ (fun k ↦ g (B k)) n)).toSet := Set.mem_iInter.mp hx n
      rw [hset] at hxn; rcases hxn with ⟨y, hy, hyx⟩
      exact (show y = ψ x by rw [← hyx, hψφ]) ▸ hy
    exact ⟨ψ x, hτ (fun k ↦ g (B k)) (by simp [hB0, hgf]) hplay' hx', hφψ x⟩

private lemma transport_iff_all :
    (∀ B₀, IsWinningFrom α β (f B₀) (φ '' T) ↔ IsWinningFrom α β B₀ T) ∧
    (IsWinning α β (φ '' T) ↔ IsWinning α β T) ∧ (IsLosing α β (φ '' T) ↔ IsLosing α β T) := by
  have hpos' : ∀ I, IsPosInterval (g I) ↔ IsPosInterval I := fun I ↦ by rw [← hpos (g I), hfg I]
  have hmove' : ∀ r I J, IsLegalMove r (g I) (g J) ↔ IsLegalMove r I J :=
    fun r I J ↦ by rw [← hmove r (g I) (g J), hfg I, hfg J]
  have hT : ψ '' (φ '' T) = T := by rw [Set.image_image]; simp [hψφ]
  have hfrom : ∀ B₀, IsWinningFrom α β (f B₀) (φ '' T) ↔ IsWinningFrom α β B₀ T := fun B₀ ↦
    ⟨fun h ↦ by
      have h' := isWinningFrom_transport hgf hfg hψφ hφψ (transport_set_inv hfg hψφ hset)
        hpos' hmove' h; rwa [hgf, hT] at h',
     isWinningFrom_transport hfg hgf hφψ hψφ hset hpos hmove⟩
  refine ⟨hfrom, ?_, ⟨fun h ↦ by
      have h' := isLosing_transport_fwd hgf hφψ (transport_set_inv hfg hψφ hset) hpos' hmove' h
      rwa [hT] at h', isLosing_transport_fwd hfg hψφ hset hpos hmove⟩⟩
  rw [isWinning_iff_forall_isWinningFrom, isWinning_iff_forall_isWinningFrom]
  exact ⟨fun h B₀ hB₀ ↦ (hfrom B₀).mp (h (f B₀) ((hpos B₀).mpr hB₀)),
    fun h B₀ hB₀ ↦ by rw [← hfg B₀, hfrom]; exact h (g B₀) ((hpos (g B₀)).mp (by rwa [hfg]))⟩
end
private lemma shift_transport {α β : ℝ} {T : Set ℝ} (t : ℝ) :
    (∀ B₀, IsWinningFrom α β (B₀.shift t) ((· + t) '' T) ↔ IsWinningFrom α β B₀ T) ∧
    (IsWinning α β ((· + t) '' T) ↔ IsWinning α β T) ∧
    (IsLosing α β ((· + t) '' T) ↔ IsLosing α β T) :=
  transport_iff_all (f := (·.shift t)) (g := (·.shift (-t))) (φ := (· + t)) (ψ := (· - t))
    (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun I ↦ Interval.toSet_shift I t) (fun _ ↦ by simp) fun r I J ↦ by
      simp only [isLegalMove_iff, isPosInterval_iff, Interval.length_shift, Interval.toSet_shift,
        Set.image_subset_image_iff (add_left_injective t)]

private lemma scale_transport {α β : ℝ} {T : Set ℝ} {s : ℝ} (hs : 0 < s) :
    (∀ B₀, IsWinningFrom α β (B₀.scale s) ((s * ·) '' T) ↔ IsWinningFrom α β B₀ T) ∧
    (IsWinning α β ((s * ·) '' T) ↔ IsWinning α β T) ∧
    (IsLosing α β ((s * ·) '' T) ↔ IsLosing α β T) :=
  transport_iff_all (f := (·.scale s)) (g := (·.scale s⁻¹)) (φ := (s * ·)) (ψ := (s⁻¹ * ·))
    (fun _ ↦ by simp [mul_inv_cancel₀ hs.ne']) (fun _ ↦ by simp [inv_mul_cancel₀ hs.ne'])
    (mul_inv_cancel_left₀ hs.ne') (inv_mul_cancel_left₀ hs.ne') (fun I ↦ Interval.toSet_scale I hs)
    (fun _ ↦ by simp [mul_pos_iff_of_pos_left hs]) fun r I J ↦ by
      simp only [isLegalMove_iff, isPosInterval_iff, Interval.length_scale,
        mul_pos_iff_of_pos_left hs, Interval.toSet_scale _ hs,
        Set.image_subset_image_iff (mul_right_injective₀ hs.ne')]
      rw [mul_left_comm r s I.length, mul_right_inj' hs.ne']

/-- Fixed-start winning is invariant under translation of both the start interval and target. -/
theorem isWinningFrom_image_add_const_iff {α β : ℝ} {B₀ : Interval} {T : Set ℝ} (t : ℝ) :
    IsWinningFrom α β (B₀.shift t) ((· + t) '' T) ↔ IsWinningFrom α β B₀ T :=
  (shift_transport t).1 B₀

/-- `(α, β)`-winning is invariant under translation. -/
theorem isWinning_image_add_const_iff {α β : ℝ} {T : Set ℝ} (t : ℝ) :
    IsWinning α β ((· + t) '' T) ↔ IsWinning α β T := (shift_transport t).2.1

/-- `(α, β)`-losing is invariant under translation. -/
theorem isLosing_image_add_const_iff {α β : ℝ} {T : Set ℝ} (t : ℝ) :
    IsLosing α β ((· + t) '' T) ↔ IsLosing α β T := (shift_transport t).2.2

/-- `α`-winning is invariant under translation. -/
theorem isAlphaWinning_image_add_const_iff {α : ℝ} {T : Set ℝ} (t : ℝ) :
    IsAlphaWinning α ((· + t) '' T) ↔ IsAlphaWinning α T := by
  simp only [isAlphaWinning_iff, isWinning_image_add_const_iff]

/-- Fixed-start winning is invariant under positive scaling of start interval and target. -/
theorem isWinningFrom_image_mul_pos_iff {α β : ℝ} {B₀ : Interval} {T : Set ℝ} {s : ℝ}
    (hs : 0 < s) : IsWinningFrom α β (B₀.scale s) ((s * ·) '' T) ↔ IsWinningFrom α β B₀ T :=
  (scale_transport hs).1 B₀

/-- `(α, β)`-winning is invariant under positive scaling. -/
theorem isWinning_image_mul_pos_iff {α β : ℝ} {T : Set ℝ} {s : ℝ} (hs : 0 < s) :
    IsWinning α β ((s * ·) '' T) ↔ IsWinning α β T := (scale_transport hs).2.1

/-- `(α, β)`-losing is invariant under positive scaling. -/
theorem isLosing_image_mul_pos_iff {α β : ℝ} {T : Set ℝ} {s : ℝ} (hs : 0 < s) :
    IsLosing α β ((s * ·) '' T) ↔ IsLosing α β T := (scale_transport hs).2.2

/-- `α`-winning is invariant under positive scaling. -/
theorem isAlphaWinning_image_mul_pos_iff {α : ℝ} {T : Set ℝ} {s : ℝ} (hs : 0 < s) :
    IsAlphaWinning α ((s * ·) '' T) ↔ IsAlphaWinning α T := by
  simp only [isAlphaWinning_iff, isWinning_image_mul_pos_iff hs]
end AffineTransport

/-! ### Parameter boundary obstructions -/

/-- No Alice strategy is legal when `1 < α`. -/
theorem not_isLegalAliceStrategy_of_one_lt {α β : ℝ} (hα : 1 < α) (τ : AliceStrategy) :
    ¬ IsLegalAliceStrategy α β τ := fun hleg ↦ by
  obtain ⟨hpos, hsub, hlen⟩ := hleg 0 (fun _ ↦ ⟨0, 1⟩)
    ⟨by rw [isPosInterval_iff, Interval.length_def]; norm_num, fun k ↦ k.elim0, fun k ↦ k.elim0⟩
  have hle := Interval.length_le_of_toSet_subset hsub hpos.length_nonneg
  have h1 : (⟨0, 1⟩ : Interval).length = 1 := by simp [Interval.length_def]
  rw [h1] at hle hlen; linarith

/-- No set is `(α, β)`-winning when `1 < α`. -/
theorem not_isWinning_of_one_lt {α β : ℝ} (hα : 1 < α) (T : Set ℝ) : ¬ IsWinning α β T :=
  fun ⟨τ, hleg, _⟩ ↦ not_isLegalAliceStrategy_of_one_lt hα τ hleg

/-- When `α = 1` and `0 < β ≤ 1`, no proper subset of `ℝ` is `(1, β)`-winning. -/
theorem not_isWinning_one_left_of_ne_univ {β : ℝ} {T : Set ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hT : T ≠ Set.univ) : ¬ IsWinning 1 β T := by
  have hex : ∃ x : ℝ, x ∉ T := by by_contra h; push Not at h; exact hT (Set.eq_univ_of_forall h)
  obtain ⟨x, hxT⟩ := hex; rintro ⟨τ, hleg, hwin⟩
  let B₀ := Interval.ofCenterLength x 1
  have hB₀ : IsPosInterval B₀ := by rw [isPosInterval_iff, Interval.length_ofCenterLength]; norm_num
  let σ := centerBobStrategy β B₀
  have hplay := isLegalPlay_playStrategies (isLegalBobStrategy_centerBob hβ0 hβ1 hB₀) hleg
  set B := fun n ↦ (playStrategies σ τ n).1; set A := fun n ↦ (playStrategies σ τ n).2
  have hAeqB : ∀ n, A n = B n := fun n ↦ Interval.eq_of_toSet_subset_of_length_eq
    (hplay.2.1 n).2.1 (hplay.2.1 n).1.length_nonneg (by rw [(hplay.2.1 n).2.2, one_mul])
  have hcenter : ∀ n, (B n).center = x := fun n ↦ by
    induction n with
    | zero => rw [show B 0 = B₀ by simp [B, σ, centerBobStrategy], Interval.center_ofCenterLength]
    | succ n ih =>
      have hBn1 : B (n + 1) = Interval.ofCenterLength (A n).center (β * (A n).length) := by
        simpa [B, A, σ, centerBobStrategy, playBob_apply] using
          playStrategies_fst_eq_playBob σ τ (n + 1)
      rw [hBn1, Interval.center_ofCenterLength, hAeqB n, ih]
  have hxmem : x ∈ ⋂ n, (A n).toSet := Set.mem_iInter.mpr fun n ↦ by
    rw [hAeqB n, ← hcenter n]
    exact Interval.center_mem_toSet (hplay.isPosInterval_bob n).length_nonneg
  have hAeq : A = playAlice τ B := funext fun n ↦ playStrategies_snd_eq_playAlice σ τ n
  exact hxT (hwin B (hAeq ▸ hplay) (hAeq ▸ hxmem))

/-! ### Nontrivial positive and negative witnesses -/

/-- Witness of a nontrivial `(α, β)`-winning subset of `ℝ` whenever `0 < α ≤ 1`. -/
theorem exists_nontrivial_isWinning {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ T : Set ℝ, T.Nontrivial ∧ IsWinning α β T :=
  ⟨Set.univ, ⟨0, trivial, 1, trivial, by norm_num⟩, isWinning_univ hα0 hα1⟩

/-- Witness of a nontrivial `(α, β)`-losing subset of `ℝ` (`[0, 1]`) whenever `0 < β ≤ 1`. -/
theorem exists_nontrivial_isLosing {α β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ T : Set ℝ, T.Nontrivial ∧ IsLosing α β T :=
  ⟨Set.Icc (0 : ℝ) 1, ⟨0, by norm_num, 1, by norm_num, by norm_num⟩,
    isLosing_of_disjoint_toSet hβ0 hβ1 (B₀ := ⟨-2, -1⟩)
      (by rw [isPosInterval_iff, Interval.length_def]; norm_num)
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        rw [Interval.mem_toSet_iff] at h1; rw [Set.mem_Icc] at h2; linarith)⟩

/-- Witness of a nontrivial subset of `ℝ` that is not `(α, β)`-winning whenever `0 < β ≤ 1`. -/
theorem exists_nontrivial_not_isWinning {α β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ T : Set ℝ, T.Nontrivial ∧ ¬ IsWinning α β T :=
  let ⟨T, hT, hlose⟩ := exists_nontrivial_isLosing (α := α) hβ0 hβ1
  ⟨T, hT, fun h ↦ h.not_isLosing hlose⟩

/-- Witness of a nontrivial `α`-winning subset of `ℝ` whenever `0 < α ≤ 1`. -/
theorem exists_nontrivial_isAlphaWinning {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ T : Set ℝ, T.Nontrivial ∧ IsAlphaWinning α T :=
  ⟨Set.univ, ⟨0, trivial, 1, trivial, by norm_num⟩, isAlphaWinning_univ hα0 hα1⟩

/-- Witness of a nontrivial subset of `ℝ` that is not `α`-winning for any `α : ℝ`. -/
theorem exists_nontrivial_not_isAlphaWinning (α : ℝ) :
    ∃ T : Set ℝ, T.Nontrivial ∧ ¬ IsAlphaWinning α T :=
  let ⟨T, hT, hnot⟩ := exists_nontrivial_not_isWinning (α := α) (β := 1 / 2)
    (by norm_num) (by norm_num)
  ⟨T, hT, fun h ↦ hnot (h (1 / 2) (by norm_num) (by norm_num))⟩

end PaperLib.SchmidtGame
