module

public import PaperLib.SetTheory.Game.SchmidtGame.Defs

/-!
# The Countably Complete Filter of `α`-Winning Sets in Schmidt's Game

This module establishes the three fundamental structural theorems for `α`-winning sets in
W. M. Schmidt's one-dimensional `(α, β)` intersection game on `ℝ`:

1. **Schmidt's countable intersection theorem** (`IsAlphaWinning.iInter_nat`,
   `IsAlphaWinning.iInter`, `IsAlphaWinning.sInter`, `IsAlphaWinning.biInter`,
   `IsAlphaWinning.inter`): for `0 < α ≤ 1`, every countable intersection of `α`-winning subsets
   of `ℝ` is `α`-winning, proved by time-sharing winning strategies along the 2-adic arithmetic
   progression partition `n(k, m) = 2^k (2m + 1) - 1` of `ℕ`.
2. **Monotonicity in `α`** (`IsWinningFrom.of_le_alpha_mul`, `IsWinning.of_le_alpha_mul`,
   `IsWinningOfDiam.of_le_alpha_mul`, `IsAlphaWinning.mono_alpha`): decreasing Alice's contraction
   ratio from `α` to `α'` with `0 < α' ≤ α` preserves winning after rescaling Bob's ratio via
   `β = (α' / α) * β'`, hence enlarges the family of `α`-winning sets.
3. **The `α`-winning countably complete filter** (`alphaWinningFilter`): for `0 < α < 1`, the
   `α`-winning subsets of `ℝ` form a proper `CountableInterFilter` on `ℝ`, invariant under
   translations, positive dilations, and reflection (`map_add_const_alphaWinningFilter`,
   `map_mul_pos_alphaWinningFilter`, `map_neg_alphaWinningFilter`), monotone in `α` under
   Mathlib's reversed filter order (`alphaWinningFilter_mono`), and consisting solely of dense
   subsets of `ℝ`.

## Main definitions
- `alphaWinningFilter`: proper countably complete filter of `α`-winning subsets of `ℝ` for
  `0 < α < 1`.

## Main results
- `IsAlphaWinning.iInter_nat`, `IsAlphaWinning.iInter`, `IsAlphaWinning.sInter`,
  `IsAlphaWinning.biInter`, `IsAlphaWinning.inter`, `isAlphaWinning_iInter_iff`,
  `isAlphaWinning_sInter_iff`, `isAlphaWinning_biInter_iff`, `isAlphaWinning_inter_iff`.
- `IsWinningFrom.of_le_alpha_mul`, `IsWinning.of_le_alpha_mul`,
  `IsWinningOfDiam.of_le_alpha_mul`, `IsAlphaWinning.mono_alpha`.
- `isWinningFrom_image_neg_iff`, `isWinning_image_neg_iff`, `isAlphaWinning_image_neg_iff`.
- `mem_alphaWinningFilter_iff`, `instCountableInterFilterAlphaWinningFilter`,
  `instNeBotAlphaWinningFilter`, `alphaWinningFilter_mono`, `dense_of_mem_alphaWinningFilter`,
  `map_add_const_alphaWinningFilter`, `map_mul_pos_alphaWinningFilter`,
  `map_neg_alphaWinningFilter`.

## References
- W. M. Schmidt, *On Badly Approximable Numbers and Certain Games*,
  Trans. Amer. Math. Soc. 123 (1966), 178–199, doi:10.1090/s0002-9947-1966-0195595-4.
- W. M. Schmidt, *Diophantine Approximation*, Lecture Notes in Mathematics 785,
  Springer-Verlag, Berlin, 1980, doi:10.1007/bfb0087376.
- C. T. McMullen, *Winning Sets, Quasiconformal Maps and Diophantine Approximation*,
  Geom. Funct. Anal. 20 (2010), 726–740, doi:10.1007/s00039-010-0078-3.
-/

public section

namespace PaperLib.SchmidtGame

/-! ### Prefix-level length, positivity, and nesting helpers -/

private lemma isPosInterval_bob_prefix {α β : ℝ} {n : ℕ} {B : Fin (n + 1) → Interval}
    {A : Fin n → Interval} (hpre : IsLegalBobPrefix α β n B A) (i : Fin (n + 1)) :
    IsPosInterval (B i) := by
  have h := (isLegalBobPrefix_iff α β n B A).mp hpre
  cases i using Fin.cases with
  | zero => exact h.1
  | succ k => exact ((isLegalMove_iff β _ _).mp (h.2.2 k)).1

private lemma length_bob_prefix {α β : ℝ} {n : ℕ} {B : Fin (n + 1) → Interval}
    {A : Fin n → Interval} (hpre : IsLegalBobPrefix α β n B A) (i : Fin (n + 1)) :
    (B i).length = (α * β) ^ i.val * (B 0).length := by
  rcases i with ⟨v, hv⟩
  induction v with
  | zero => simp
  | succ j ih =>
    have h := (isLegalBobPrefix_iff α β n B A).mp hpre
    have hj : j < n := Nat.lt_of_succ_lt_succ hv
    have hmA := (isLegalMove_iff α _ _).mp (h.2.1 ⟨j, hj⟩)
    have hmB := (isLegalMove_iff β _ _).mp (h.2.2 ⟨j, hj⟩)
    have ihj := ih (lt_trans (Nat.lt_succ_self j) hv)
    have hsucc : (⟨j, hj⟩ : Fin n).succ = ⟨j + 1, hv⟩ := by rfl
    have hcast : (⟨j, hj⟩ : Fin n).castSucc = ⟨j, lt_trans (Nat.lt_succ_self j) hv⟩ := by rfl
    rw [hsucc] at hmB; rw [hcast] at hmA
    rw [hmB.2.2, hmA.2.2, ihj, pow_succ]; ring

private lemma bob_subset_of_le_prefix {α β : ℝ} {n : ℕ} {B : Fin (n + 1) → Interval}
    {A : Fin n → Interval} (hpre : IsLegalBobPrefix α β n B A)
    {i j : Fin (n + 1)} (hij : i.val ≤ j.val) : (B j).toSet ⊆ (B i).toSet := by
  rcases i with ⟨u, hu⟩; rcases j with ⟨v, hv⟩; dsimp only at hij
  induction v, hij using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ m _ ih =>
    have hm' : m < n := Nat.lt_of_succ_lt_succ hv
    have h := (isLegalBobPrefix_iff α β n B A).mp hpre
    have hmA := (isLegalMove_iff α _ _).mp (h.2.1 ⟨m, hm'⟩)
    have hmB := (isLegalMove_iff β _ _).mp (h.2.2 ⟨m, hm'⟩)
    exact (hmB.2.1.trans hmA.2.1).trans (ih (lt_trans (Nat.lt_succ_self m) hv))

private lemma bob_subset_alice_of_lt_prefix {α β : ℝ} {n : ℕ} {B : Fin (n + 1) → Interval}
    {A : Fin n → Interval} (hpre : IsLegalBobPrefix α β n B A)
    {k : Fin n} {j : Fin (n + 1)} (hkj : k.val < j.val) : (B j).toSet ⊆ (A k).toSet :=
  (bob_subset_of_le_prefix hpre (i := k.succ) hkj).trans
    ((isLegalMove_iff β _ _).mp (((isLegalBobPrefix_iff α β n B A).mp hpre).2.2 k)).2.1

/-! ### 2-adic interleaving schedule and Schmidt's countable intersection theorem -/

private def scheduleIdx (k m : ℕ) : ℕ := 2 ^ k * (2 * m + 1) - 1

private lemma scheduleIdx_add_one (k m : ℕ) : scheduleIdx k m + 1 = 2 ^ k * (2 * m + 1) := by
  have hpos : 1 ≤ 2 ^ k * (2 * m + 1) := Nat.mul_pos (Nat.two_pow_pos k) (Nat.succ_pos _)
  dsimp [scheduleIdx]; omega

private lemma scheduleIdx_succ (k m : ℕ) :
    scheduleIdx k (m + 1) = scheduleIdx k m + 2 ^ (k + 1) := by
  have h1 := scheduleIdx_add_one k (m + 1)
  have h2 := scheduleIdx_add_one k m
  have h3 : 2 ^ k * (2 * (m + 1) + 1) = 2 ^ k * (2 * m + 1) + 2 ^ (k + 1) := by ring
  omega

private lemma scheduleIdx_strictMono (k : ℕ) : StrictMono (scheduleIdx k) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    rw [scheduleIdx_succ]; exact Nat.lt_add_of_pos_right (Nat.two_pow_pos (k + 1))

private lemma scheduleIdx_mono (k : ℕ) {j m : ℕ} (h : j ≤ m) :
    scheduleIdx k j ≤ scheduleIdx k m :=
  (scheduleIdx_strictMono k).monotone h

private def twoAdicSplit : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    if (n + 1) % 2 = 0 then
      let p := twoAdicSplit ((n + 1) / 2)
      (p.1 + 1, p.2)
    else (0, n / 2)

private lemma twoAdicSplit_spec (N : ℕ) (hN : 0 < N) :
    2 ^ (twoAdicSplit N).1 * (2 * (twoAdicSplit N).2 + 1) = N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    cases N with
    | zero => exact absurd hN (Nat.lt_irrefl 0)
    | succ n =>
      rw [twoAdicSplit]
      by_cases he : (n + 1) % 2 = 0
      · simp only [he, ↓reduceIte]
        have hih := ih ((n + 1) / 2) (Nat.div_lt_self (Nat.succ_pos n) (by decide)) (by omega)
        rw [pow_succ', mul_assoc, hih]; omega
      · simp only [he, ↓reduceIte, pow_zero, one_mul]; omega

private lemma twoAdicSplit_mul_odd (k m : ℕ) :
    twoAdicSplit (2 ^ k * (2 * m + 1)) = (k, m) := by
  induction k with
  | zero =>
    have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
    rw [pow_zero, one_mul, twoAdicSplit]
    simp only [hodd, ↓reduceIte]; ext <;> simp
  | succ k ih =>
    have hpos : 0 < 2 ^ (k + 1) * (2 * m + 1) :=
      Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)
    have hev : (2 ^ (k + 1) * (2 * m + 1)) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
    have hdiv : 2 ^ (k + 1) * (2 * m + 1) / 2 = 2 ^ k * (2 * m + 1) := by
      rw [pow_succ', mul_assoc]; exact Nat.mul_div_cancel_left _ (by decide)
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hpos
    have hn' : 2 ^ (k + 1) * (2 * m + 1) = n + 1 := by omega
    rw [hn', twoAdicSplit, ← hn']
    simp only [hev, ↓reduceIte, hdiv, ih]

private def sched (n : ℕ) : ℕ × ℕ := twoAdicSplit (n + 1)

private lemma scheduleIdx_sched (n : ℕ) : scheduleIdx (sched n).1 (sched n).2 = n := by
  have h1 := scheduleIdx_add_one (sched n).1 (sched n).2
  have h2 := twoAdicSplit_spec (n + 1) (Nat.succ_pos n)
  dsimp [sched] at h1 ⊢; omega

private lemma sched_scheduleIdx (k m : ℕ) : sched (scheduleIdx k m) = (k, m) := by
  dsimp [sched]; rw [scheduleIdx_add_one]; exact twoAdicSplit_mul_odd k m

private noncomputable def effBeta (α β : ℝ) (k : ℕ) : ℝ :=
  β * (α * β) ^ (2 ^ (k + 1) - 1)

private lemma effBeta_pos {α β : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (k : ℕ) :
    0 < effBeta α β k :=
  mul_pos hβ0 (pow_pos (mul_pos hα0 hβ0) _)

private lemma effBeta_lt_one {α β : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (k : ℕ) : effBeta α β k < 1 := by
  have hpow : (α * β) ^ (2 ^ (k + 1) - 1) ≤ 1 :=
    pow_le_one₀ (mul_nonneg hα0.le hβ0.le) ((mul_le_of_le_one_left hβ0.le hα1).trans hβ1.le)
  exact (mul_le_of_le_one_right hβ0.le hpow).trans_lt hβ1

private lemma effBeta_mul_alpha (α β : ℝ) (k : ℕ) :
    effBeta α β k * α = (α * β) ^ (2 ^ (k + 1)) := by
  dsimp [effBeta]
  calc β * (α * β) ^ (2 ^ (k + 1) - 1) * α
      = (α * β) * (α * β) ^ (2 ^ (k + 1) - 1) := by ring
    _ = (α * β) ^ (2 ^ (k + 1) - 1 + 1) := by rw [← pow_succ']
    _ = (α * β) ^ (2 ^ (k + 1)) := by rw [Nat.sub_add_cancel Nat.one_le_two_pow]

private def interleaveStrategy (τ : ℕ → AliceStrategy) : AliceStrategy :=
  fun n B ↦
    τ (sched n).1 (sched n).2 fun i : Fin ((sched n).2 + 1) ↦
      B ⟨scheduleIdx (sched n).1 i.val,
        Nat.lt_succ_of_le ((scheduleIdx_mono (sched n).1
          (Nat.lt_succ_iff.mp i.isLt)).trans_eq (scheduleIdx_sched n))⟩

private lemma aliceStrategy_eval_eq (τ : ℕ → AliceStrategy)
    {k₁ k₂ m₁ m₂ : ℕ} (hk : k₁ = k₂) (hm : m₁ = m₂)
    {B₁ : Fin (m₁ + 1) → Interval} {B₂ : Fin (m₂ + 1) → Interval}
    (hB : ∀ i : ℕ, (h1 : i < m₁ + 1) → (h2 : i < m₂ + 1) → B₁ ⟨i, h1⟩ = B₂ ⟨i, h2⟩) :
    τ k₁ m₁ B₁ = τ k₂ m₂ B₂ := by
  subst hk; subst hm; congr 1; funext i; exact hB i.val i.isLt i.isLt

private lemma interleaveStrategy_at_scheduleIdx (τ : ℕ → AliceStrategy)
    (k m : ℕ) (B : Fin (scheduleIdx k m + 1) → Interval) :
    interleaveStrategy τ (scheduleIdx k m) B =
      τ k m (fun i : Fin (m + 1) ↦ B ⟨scheduleIdx k i.val,
        Nat.lt_succ_of_le (scheduleIdx_mono k (Nat.lt_succ_iff.mp i.isLt))⟩) := by
  dsimp only [interleaveStrategy]
  have hs := sched_scheduleIdx k m
  have hk : (sched (scheduleIdx k m)).1 = k := congrArg Prod.fst hs
  exact aliceStrategy_eval_eq τ hk (congrArg Prod.snd hs) fun i _ _ ↦ by
    congr 1; ext; dsimp only; rw [hk]

private lemma playAlice_interleaveStrategy (τ : ℕ → AliceStrategy)
    (B : ℕ → Interval) (k m : ℕ) :
    playAlice (interleaveStrategy τ) B (scheduleIdx k m) =
      playAlice (τ k) (fun j ↦ B (scheduleIdx k j)) m := by
  rw [playAlice_apply, playAlice_apply, interleaveStrategy_at_scheduleIdx]

private lemma isLegalBobPrefix_subgame {α β : ℝ} {τ : ℕ → AliceStrategy}
    {n : ℕ} {B : Fin (n + 1) → Interval}
    (hpre : IsLegalBobPrefix α β n B (prefixAlice (interleaveStrategy τ) B))
    {k m : ℕ} (hkm : scheduleIdx k m = n) :
    IsLegalBobPrefix α (effBeta α β k) m
      (fun i : Fin (m + 1) ↦ B ⟨scheduleIdx k i.val,
        Nat.lt_succ_of_le ((scheduleIdx_mono k (Nat.lt_succ_iff.mp i.isLt)).trans_eq hkm)⟩)
      (prefixAlice (τ k) (fun i : Fin (m + 1) ↦ B ⟨scheduleIdx k i.val,
        Nat.lt_succ_of_le ((scheduleIdx_mono k (Nat.lt_succ_iff.mp i.isLt)).trans_eq hkm)⟩)) := by
  let Bsub : Fin (m + 1) → Interval := fun i ↦ B ⟨scheduleIdx k i.val,
    Nat.lt_succ_of_le ((scheduleIdx_mono k (Nat.lt_succ_iff.mp i.isLt)).trans_eq hkm)⟩
  have hjlt : ∀ j : Fin m, scheduleIdx k j.val < n := fun j ↦
    hkm ▸ scheduleIdx_strictMono k j.isLt
  have hAeq : ∀ j : Fin m,
      prefixAlice (τ k) Bsub j =
        prefixAlice (interleaveStrategy τ) B ⟨scheduleIdx k j.val, hjlt j⟩ := fun j ↦ by
    rw [prefixAlice_apply, prefixAlice_apply]
    exact (interleaveStrategy_at_scheduleIdx τ k j.val fun i ↦
      B ⟨i.val, lt_trans i.isLt (Nat.succ_lt_succ (hjlt j))⟩).symm
  have hpre' := (isLegalBobPrefix_iff α β n B (prefixAlice (interleaveStrategy τ) B)).mp hpre
  rw [isLegalBobPrefix_iff]
  refine ⟨isPosInterval_bob_prefix hpre _, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [hAeq j]; exact hpre'.2.1 ⟨scheduleIdx k j.val, hjlt j⟩
  · rw [hAeq j, isLegalMove_iff]
    have hsub_lt : scheduleIdx k j.val < scheduleIdx k (j.val + 1) := by
      rw [scheduleIdx_succ]; exact Nat.lt_add_of_pos_right (Nat.two_pow_pos (k + 1))
    have hmA := (isLegalMove_iff α _ _).mp (hpre'.2.1 ⟨scheduleIdx k j.val, hjlt j⟩)
    have hlen1 := length_bob_prefix hpre (⟨scheduleIdx k j.val, hjlt j⟩ : Fin n).castSucc
    have hlen2 := length_bob_prefix hpre ⟨scheduleIdx k (j.val + 1),
      Nat.lt_succ_of_le ((scheduleIdx_mono k j.isLt).trans_eq hkm)⟩
    refine ⟨isPosInterval_bob_prefix hpre _,
      bob_subset_alice_of_lt_prefix hpre (k := ⟨scheduleIdx k j.val, hjlt j⟩) hsub_lt, ?_⟩
    dsimp only [Bsub, Fin.val_succ] at hlen2 ⊢
    rw [hlen2, hmA.2.2, hlen1, Fin.val_castSucc, scheduleIdx_succ, pow_add,
      ← effBeta_mul_alpha]
    ring

private lemma isLegalPlay_subgame {α β : ℝ} {τ : ℕ → AliceStrategy} {B : ℕ → Interval}
    (hplay : IsLegalPlay α β B (playAlice (interleaveStrategy τ) B)) (k : ℕ) :
    IsLegalPlay α (effBeta α β k) (fun m ↦ B (scheduleIdx k m))
      (playAlice (τ k) (fun m ↦ B (scheduleIdx k m))) := by
  have hplay' := (isLegalPlay_iff α β B (playAlice (interleaveStrategy τ) B)).mp hplay
  rw [isLegalPlay_iff]
  refine ⟨hplay.isPosInterval_bob (scheduleIdx k 0), fun m ↦ ?_, fun m ↦ ?_⟩
  · rw [← playAlice_interleaveStrategy τ B k m]; exact hplay'.2.1 (scheduleIdx k m)
  · rw [← playAlice_interleaveStrategy τ B k m, isLegalMove_iff]
    have hmA := (isLegalMove_iff α _ _).mp (hplay'.2.1 (scheduleIdx k m))
    have hmB := (isLegalMove_iff β _ _).mp (hplay'.2.2 (scheduleIdx k m))
    have hle : scheduleIdx k m + 1 ≤ scheduleIdx k (m + 1) := by
      rw [scheduleIdx_succ]; exact Nat.add_le_add_left Nat.one_le_two_pow _
    refine ⟨hplay.isPosInterval_bob (scheduleIdx k (m + 1)),
      (hplay.antitone_bob hle).trans hmB.2.1, ?_⟩
    rw [hplay.length_bob (scheduleIdx k (m + 1)), hmA.2.2, hplay.length_bob (scheduleIdx k m),
      scheduleIdx_succ, pow_add, ← effBeta_mul_alpha]
    ring

/-- **Schmidt's Countable Intersection Theorem (`ℕ`-indexed)**: for `0 < α ≤ 1`, the countable
intersection of a sequence of `α`-winning subsets of `ℝ` is `α`-winning. -/
theorem IsAlphaWinning.iInter_nat {α : ℝ} {T : ℕ → Set ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hT : ∀ k, IsAlphaWinning α (T k)) : IsAlphaWinning α (⋂ k, T k) := by
  rw [isAlphaWinning_iff]; intro β hβ0 hβ1
  have hwin_k : ∀ k : ℕ, ∃ σ : AliceStrategy,
      IsWinningAliceStrategy α (effBeta α β k) (T k) σ := fun k ↦
    (isWinning_iff α (effBeta α β k) (T k)).mp
      ((isAlphaWinning_iff α (T k)).mp (hT k) (effBeta α β k)
        (effBeta_pos hα0 hβ0 k) (effBeta_lt_one hα0 hα1 hβ0 hβ1 k))
  let τ : ℕ → AliceStrategy := fun k ↦ (hwin_k k).choose
  have hτ : ∀ k, IsWinningAliceStrategy α (effBeta α β k) (T k) (τ k) :=
    fun k ↦ (hwin_k k).choose_spec
  rw [isWinning_iff]
  refine ⟨interleaveStrategy τ, (isWinningAliceStrategy_iff ..).mpr ⟨?_, ?_⟩⟩
  · rw [isLegalAliceStrategy_iff]; intro n B hpre
    have hleg_k := (isLegalAliceStrategy_iff α (effBeta α β (sched n).1) (τ (sched n).1)).mp
      ((isWinningAliceStrategy_iff ..).mp (hτ (sched n).1)).1
    have hres := hleg_k (sched n).2 _ (isLegalBobPrefix_subgame hpre (scheduleIdx_sched n))
    have hlast : (⟨scheduleIdx (sched n).1 (Fin.last (sched n).2).val,
        Nat.lt_succ_of_le ((scheduleIdx_mono (sched n).1
          (Nat.lt_succ_iff.mp (Fin.last (sched n).2).isLt)).trans_eq (scheduleIdx_sched n))⟩ :
        Fin (n + 1)) = Fin.last n := by ext; exact scheduleIdx_sched n
    simpa only [interleaveStrategy, hlast] using hres
  · intro B hplay x hx
    refine Set.mem_iInter.mpr fun k ↦
      ((isWinningAliceStrategy_iff ..).mp (hτ k)).2 _ (isLegalPlay_subgame hplay k) ?_
    refine Set.mem_iInter.mpr fun m ↦ ?_
    rw [← playAlice_interleaveStrategy τ B k m]
    exact Set.mem_iInter.mp hx (scheduleIdx k m)

/-- **Schmidt's Countable Intersection Theorem**: for `0 < α ≤ 1` and any countable index type `ι`,
the intersection `⋂ i, T i` of `α`-winning subsets of `ℝ` is `α`-winning. -/
theorem IsAlphaWinning.iInter {ι : Sort*} [Countable ι] {α : ℝ} {T : ι → Set ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : ∀ i, IsAlphaWinning α (T i)) :
    IsAlphaWinning α (⋂ i, T i) := by
  rcases isEmpty_or_nonempty ι with h | h
  · rw [Set.iInter_of_empty]; exact isAlphaWinning_univ hα0 hα1
  · have : Nonempty (PLift ι) := h.map PLift.up
    obtain ⟨f, hf⟩ := exists_surjective_nat (PLift ι)
    refine (IsAlphaWinning.iInter_nat hα0 hα1 fun n ↦ hT (f n).down).mono fun x hx ↦ ?_
    refine Set.mem_iInter.mpr fun i ↦ ?_
    obtain ⟨n, hn⟩ := hf (PLift.up i)
    have hi : (f n).down = i := congrArg PLift.down hn
    exact hi ▸ Set.mem_iInter.mp hx n

/-- A countable intersection of sets in `ℝ` is `α`-winning iff each member is `α`-winning
(for `0 < α ≤ 1`). -/
theorem isAlphaWinning_iInter_iff {ι : Sort*} [Countable ι] {α : ℝ} {T : ι → Set ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsAlphaWinning α (⋂ i, T i) ↔ ∀ i, IsAlphaWinning α (T i) :=
  ⟨fun h i ↦ h.mono (Set.iInter_subset T i), IsAlphaWinning.iInter hα0 hα1⟩

/-- For `0 < α ≤ 1`, the intersection `⋂₀ S` of a countable family `S` of `α`-winning subsets
of `ℝ` is `α`-winning. -/
theorem IsAlphaWinning.sInter {α : ℝ} {S : Set (Set ℝ)} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hSc : S.Countable) (hS : ∀ T ∈ S, IsAlphaWinning α T) : IsAlphaWinning α (⋂₀ S) := by
  rw [Set.sInter_eq_iInter]; have := hSc.to_subtype
  exact IsAlphaWinning.iInter hα0 hα1 fun s ↦ hS s.1 s.2

/-- A countable `sInter` of subsets of `ℝ` is `α`-winning iff every member is `α`-winning
(for `0 < α ≤ 1`). -/
theorem isAlphaWinning_sInter_iff {α : ℝ} {S : Set (Set ℝ)} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hSc : S.Countable) : IsAlphaWinning α (⋂₀ S) ↔ ∀ T ∈ S, IsAlphaWinning α T :=
  ⟨fun h _ hT ↦ h.mono (Set.sInter_subset_of_mem hT), IsAlphaWinning.sInter hα0 hα1 hSc⟩

/-- For `0 < α ≤ 1`, a bounded intersection over a countable set `I` of `α`-winning subsets
of `ℝ` is `α`-winning. -/
theorem IsAlphaWinning.biInter {ι : Type*} {α : ℝ} {I : Set ι} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hI : I.Countable) {T : ι → Set ℝ} (hT : ∀ i ∈ I, IsAlphaWinning α (T i)) :
    IsAlphaWinning α (⋂ i ∈ I, T i) := by
  rw [Set.biInter_eq_iInter]; have := hI.to_subtype
  exact IsAlphaWinning.iInter hα0 hα1 fun i ↦ hT i.1 i.2

/-- A bounded intersection over a countable set `I` is `α`-winning iff every member is `α`-winning
(for `0 < α ≤ 1`). -/
theorem isAlphaWinning_biInter_iff {ι : Type*} {α : ℝ} {I : Set ι} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hI : I.Countable) {T : ι → Set ℝ} :
    IsAlphaWinning α (⋂ i ∈ I, T i) ↔ ∀ i ∈ I, IsAlphaWinning α (T i) :=
  ⟨fun h _ hi ↦ h.mono (Set.biInter_subset_of_mem hi), IsAlphaWinning.biInter hα0 hα1 hI⟩

/-- For `0 < α ≤ 1`, the binary intersection of two `α`-winning sets is `α`-winning. -/
theorem IsAlphaWinning.inter {α : ℝ} {S T : Set ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hS : IsAlphaWinning α S) (hT : IsAlphaWinning α T) : IsAlphaWinning α (S ∩ T) := by
  have heq : S ∩ T = ⋂ b : Bool, cond b S T := by ext x; simp [Bool.forall_bool, and_comm]
  rw [heq]
  exact IsAlphaWinning.iInter hα0 hα1 fun b ↦ by cases b <;> assumption

/-- A binary intersection of subsets of `ℝ` is `α`-winning iff both factors are `α`-winning
(for `0 < α ≤ 1`). -/
theorem isAlphaWinning_inter_iff {α : ℝ} {S T : Set ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsAlphaWinning α (S ∩ T) ↔ IsAlphaWinning α S ∧ IsAlphaWinning α T :=
  ⟨fun h ↦ ⟨h.mono Set.inter_subset_left, h.mono Set.inter_subset_right⟩,
    fun ⟨hS, hT⟩ ↦ hS.inter hα0 hα1 hT⟩

/-! ### Monotonicity in `α` -/

private noncomputable def shrinkStrategy (α' : ℝ) (τ : AliceStrategy) : AliceStrategy :=
  fun n B ↦ Interval.ofCenterLength (τ n B).center (α' * (B (Fin.last n)).length)

private lemma shrinkStrategy_subset {α' α : ℝ} (hle : α' ≤ α) {τ : AliceStrategy}
    {n : ℕ} {B : Fin (n + 1) → Interval} (hpos : IsPosInterval (B (Fin.last n)))
    (hm : IsLegalMove α (B (Fin.last n)) (τ n B)) :
    (shrinkStrategy α' τ n B).toSet ⊆ (τ n B).toSet := by
  refine Interval.ofCenterLength_center_subset ?_
  rw [((isLegalMove_iff α _ _).mp hm).2.2]
  exact mul_le_mul_of_nonneg_right hle hpos.length_nonneg

private lemma isLegalBobPrefix_of_shrinkStrategy {α' α β' : ℝ} (hα'0 : 0 < α') (hle : α' ≤ α)
    {B₀ : Interval} {τ : AliceStrategy}
    (hτ : IsLegalAliceStrategyFrom α ((α' / α) * β') B₀ τ) :
    ∀ (n : ℕ) (B : Fin (n + 1) → Interval), B 0 = B₀ →
      IsLegalBobPrefix α' β' n B (prefixAlice (shrinkStrategy α' τ) B) →
      IsLegalBobPrefix α ((α' / α) * β') n B (prefixAlice τ B) := by
  have hα0 : 0 < α := lt_of_lt_of_le hα'0 hle
  intro n
  induction n with
  | zero =>
    intro B _ hpre'
    rw [isLegalBobPrefix_iff] at hpre' ⊢
    exact ⟨hpre'.1, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
  | succ n ih =>
    intro B hB0 hpre'
    let Binit : Fin (n + 1) → Interval := fun i ↦ B i.castSucc
    have hpre'_un := (isLegalBobPrefix_iff α' β' (n + 1) B _).mp hpre'
    have hpre'_init : IsLegalBobPrefix α' β' n Binit
        (prefixAlice (shrinkStrategy α' τ) Binit) :=
      (isLegalBobPrefix_iff ..).mpr
        ⟨hpre'_un.1, fun k ↦ hpre'_un.2.1 k.castSucc, fun k ↦ hpre'_un.2.2 k.castSucc⟩
    have hpre_init := ih Binit hB0 hpre'_init
    have hpre_init_un := (isLegalBobPrefix_iff α ((α' / α) * β') n Binit _).mp hpre_init
    have hAn : IsLegalMove α (Binit (Fin.last n)) (τ n Binit) :=
      (isLegalAliceStrategyFrom_iff ..).mp hτ n Binit hB0 hpre_init
    have hsub_n := shrinkStrategy_subset hle (isPosInterval_bob_prefix hpre'_init _) hAn
    have hBn1' := (isLegalMove_iff β' _ _).mp (hpre'_un.2.2 (Fin.last n))
    have hBn1 : IsLegalMove ((α' / α) * β') (τ n Binit) (B (Fin.last n).succ) := by
      rw [isLegalMove_iff]
      refine ⟨hBn1'.1, hBn1'.2.1.trans hsub_n, ?_⟩
      have hlen_sh : (prefixAlice (shrinkStrategy α' τ) B (Fin.last n)).length =
          α' * (Binit (Fin.last n)).length := by
        rw [prefixAlice_apply]; exact Interval.length_ofCenterLength _ _
      rw [hBn1'.2.2, hlen_sh, ((isLegalMove_iff α _ _).mp hAn).2.2]
      have hαne : α ≠ 0 := hα0.ne'
      field_simp [hαne]
    rw [isLegalBobPrefix_iff]
    refine ⟨hpre'_un.1, fun k ↦ ?_, fun k ↦ ?_⟩
    · cases k using Fin.lastCases with
      | last => exact hAn
      | cast j => exact hpre_init_un.2.1 j
    · cases k using Fin.lastCases with
      | last => exact hBn1
      | cast j => exact hpre_init_un.2.2 j

/-- **Fixed-start monotonicity in `α`**: if `0 < α' ≤ α` and `T` is
`(α, (α' / α) * β', B₀)`-winning, then `T` is `(α', β', B₀)`-winning. -/
theorem IsWinningFrom.of_le_alpha_mul {α' α β' : ℝ} {B₀ : Interval} {T : Set ℝ}
    (hα'0 : 0 < α') (hle : α' ≤ α) (h : IsWinningFrom α ((α' / α) * β') B₀ T) :
    IsWinningFrom α' β' B₀ T := by
  obtain ⟨τ, hτ⟩ := (isWinningFrom_iff ..).mp h
  obtain ⟨hleg, hwin⟩ := (isWinningAliceStrategyFrom_iff ..).mp hτ
  rw [isWinningFrom_iff]
  refine ⟨shrinkStrategy α' τ, (isWinningAliceStrategyFrom_iff ..).mpr ⟨?_, ?_⟩⟩
  · rw [isLegalAliceStrategyFrom_iff]; intro n B hB0 hpre'
    have hpre := isLegalBobPrefix_of_shrinkStrategy hα'0 hle hleg n B hB0 hpre'
    have hm := (isLegalAliceStrategyFrom_iff ..).mp hleg n B hB0 hpre
    have hpos := isPosInterval_bob_prefix hpre' (Fin.last n)
    rw [isLegalMove_iff]
    refine ⟨?_, (shrinkStrategy_subset hle hpos hm).trans ((isLegalMove_iff α _ _).mp hm).2.1, ?_⟩
    · rw [isPosInterval_iff]; dsimp only [shrinkStrategy]
      rw [Interval.length_ofCenterLength]; exact mul_pos hα'0 hpos.length_pos
    · dsimp only [shrinkStrategy]; exact Interval.length_ofCenterLength _ _
  · intro B hB0 hplay'
    have hpref : ∀ n : ℕ, IsLegalBobPrefix α ((α' / α) * β') n (fun i : Fin (n + 1) ↦ B i.val)
        (prefixAlice τ (fun i : Fin (n + 1) ↦ B i.val)) := fun n ↦ by
      refine isLegalBobPrefix_of_shrinkStrategy hα'0 hle hleg n (fun i ↦ B i.val) hB0 ?_
      have hu := (isLegalPlay_iff ..).mp hplay'
      exact (isLegalBobPrefix_iff ..).mpr ⟨hu.1, fun k ↦ hu.2.1 k.val, fun k ↦ hu.2.2 k.val⟩
    have hplay : IsLegalPlay α ((α' / α) * β') B (playAlice τ B) :=
      (isLegalPlay_iff ..).mpr ⟨hplay'.isPosInterval_bob 0,
        fun n ↦ ((isLegalBobPrefix_iff ..).mp (hpref (n + 1))).2.1 (Fin.last n),
        fun n ↦ ((isLegalBobPrefix_iff ..).mp (hpref (n + 1))).2.2 (Fin.last n)⟩
    have hsub : (⋂ n, (playAlice (shrinkStrategy α' τ) B n).toSet) ⊆
        ⋂ n, (playAlice τ B n).toSet := Set.iInter_mono fun n ↦ by
      rw [playAlice_apply, playAlice_apply]
      exact shrinkStrategy_subset hle (hplay'.isPosInterval_bob n)
        (((isLegalPlay_iff ..).mp hplay).2.1 n)
    exact hsub.trans (hwin B hB0 hplay)

/-- **Monotonicity in `α` for `(α, β)`-winning**: if `0 < α' ≤ α` and `T` is
`(α, (α' / α) * β')`-winning, then `T` is `(α', β')`-winning. -/
theorem IsWinning.of_le_alpha_mul {α' α β' : ℝ} {T : Set ℝ}
    (hα'0 : 0 < α') (hle : α' ≤ α) (h : IsWinning α ((α' / α) * β') T) :
    IsWinning α' β' T :=
  isWinning_iff_forall_isWinningFrom.mpr fun B₀ hB₀ ↦
    (isWinning_iff_forall_isWinningFrom.mp h B₀ hB₀).of_le_alpha_mul hα'0 hle

/-- **Fixed-diameter monotonicity in `α`**: if `0 < α' ≤ α` and `T` is
`(α, (α' / α) * β', ρ)`-winning, then `T` is `(α', β', ρ)`-winning. -/
theorem IsWinningOfDiam.of_le_alpha_mul {α' α β' ρ : ℝ} {T : Set ℝ}
    (hα'0 : 0 < α') (hle : α' ≤ α) (h : IsWinningOfDiam α ((α' / α) * β') ρ T) :
    IsWinningOfDiam α' β' ρ T :=
  isWinningOfDiam_iff_forall_isWinningFrom.mpr fun B₀ hlen ↦
    (isWinningOfDiam_iff_forall_isWinningFrom.mp h B₀ hlen).of_le_alpha_mul hα'0 hle

/-- **`α`-winning is antitone in `α`**: if `0 < α' ≤ α` and `T` is `α`-winning,
then `T` is `α'`-winning. -/
theorem IsAlphaWinning.mono_alpha {α' α : ℝ} {T : Set ℝ}
    (hα'0 : 0 < α') (hle : α' ≤ α) (h : IsAlphaWinning α T) : IsAlphaWinning α' T := by
  have hα0 : 0 < α := lt_of_lt_of_le hα'0 hle
  rw [isAlphaWinning_iff] at h ⊢; intro β' hβ'0 hβ'1
  exact (h ((α' / α) * β') (mul_pos (div_pos hα'0 hα0) hβ'0)
    ((mul_le_of_le_one_left hβ'0.le ((div_le_one hα0).mpr hle)).trans_lt hβ'1)).of_le_alpha_mul
    hα'0 hle

/-! ### Reflection invariance -/

private def reflectInterval (I : Interval) : Interval := ⟨-I.right, -I.left⟩

private lemma reflectInterval_invol (I : Interval) :
    reflectInterval (reflectInterval I) = I := by ext <;> simp [reflectInterval]

private lemma length_reflectInterval (I : Interval) :
    (reflectInterval I).length = I.length := by
  rw [Interval.length_def, Interval.length_def]; dsimp only [reflectInterval]; ring

private lemma toSet_reflectInterval (I : Interval) :
    (reflectInterval I).toSet = Neg.neg '' I.toSet := by
  ext x; simp only [Interval.mem_toSet_iff, Set.mem_image, reflectInterval]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨-x, ⟨by linarith [h2], by linarith [h1]⟩, neg_neg x⟩,
    fun ⟨_, ⟨h1, h2⟩, hy⟩ ↦ ⟨by linarith [h2, hy], by linarith [h1, hy]⟩⟩

private lemma isPosInterval_reflectInterval_iff (I : Interval) :
    IsPosInterval (reflectInterval I) ↔ IsPosInterval I := by
  rw [isPosInterval_iff, isPosInterval_iff, length_reflectInterval]

private lemma isLegalMove_reflectInterval_iff (r : ℝ) (I J : Interval) :
    IsLegalMove r (reflectInterval I) (reflectInterval J) ↔ IsLegalMove r I J := by
  simp only [isLegalMove_iff, isPosInterval_reflectInterval_iff, length_reflectInterval,
    toSet_reflectInterval, Set.image_subset_image_iff neg_injective]

private lemma isWinningFrom_image_neg {α β : ℝ} {B₀ : Interval} {T : Set ℝ}
    (h : IsWinningFrom α β B₀ T) :
    IsWinningFrom α β (reflectInterval B₀) (Neg.neg '' T) := by
  obtain ⟨τ, hτ⟩ := (isWinningFrom_iff ..).mp h
  obtain ⟨hleg, hwin⟩ := (isWinningAliceStrategyFrom_iff ..).mp hτ
  rw [isWinningFrom_iff]
  refine ⟨fun n B ↦ reflectInterval (τ n fun i ↦ reflectInterval (B i)),
    (isWinningAliceStrategyFrom_iff ..).mpr ⟨?_, ?_⟩⟩
  · rw [isLegalAliceStrategyFrom_iff]; intro n B hB0 hpre
    have hpre_un := (isLegalBobPrefix_iff α β n B _).mp hpre
    have hB0' : reflectInterval (B 0) = B₀ := by rw [hB0, reflectInterval_invol]
    have hpre' : IsLegalBobPrefix α β n (fun i ↦ reflectInterval (B i))
        (prefixAlice τ fun i ↦ reflectInterval (B i)) :=
      (isLegalBobPrefix_iff ..).mpr ⟨(isPosInterval_reflectInterval_iff (B 0)).mpr hpre_un.1,
        fun k ↦ (isLegalMove_reflectInterval_iff α _ _).mp
          (by have hk := hpre_un.2.1 k; rwa [reflectInterval_invol]),
        fun k ↦ (isLegalMove_reflectInterval_iff β _ _).mp
          (by have hk := hpre_un.2.2 k; rwa [reflectInterval_invol])⟩
    have hres := (isLegalAliceStrategyFrom_iff ..).mp hleg n _ hB0' hpre'
    rwa [← isLegalMove_reflectInterval_iff α _ _, reflectInterval_invol] at hres
  · intro B hB0 hplay x hx
    have hplay_un := (isLegalPlay_iff α β B _).mp hplay
    have hB0' : reflectInterval (B 0) = B₀ := by rw [hB0, reflectInterval_invol]
    have hplay' : IsLegalPlay α β (fun k ↦ reflectInterval (B k))
        (playAlice τ fun k ↦ reflectInterval (B k)) :=
      (isLegalPlay_iff ..).mpr ⟨(isPosInterval_reflectInterval_iff (B 0)).mpr hplay_un.1,
        fun k ↦ (isLegalMove_reflectInterval_iff α _ _).mp
          (by have hk := hplay_un.2.1 k; rwa [reflectInterval_invol]),
        fun k ↦ (isLegalMove_reflectInterval_iff β _ _).mp
          (by have hk := hplay_un.2.2 k; rwa [reflectInterval_invol])⟩
    have hx' : -x ∈ ⋂ n, (playAlice τ (fun k ↦ reflectInterval (B k)) n).toSet :=
      Set.mem_iInter.mpr fun n ↦ by
        have hxn := Set.mem_iInter.mp hx n
        rw [playAlice_apply, toSet_reflectInterval] at hxn
        rcases hxn with ⟨y, hy, hyx⟩
        exact (show y = -x by linarith) ▸ hy
    exact ⟨-x, hwin (fun k ↦ reflectInterval (B k)) hB0' hplay' hx', neg_neg x⟩

/-- Fixed-start winning is invariant under reflection `x ↦ -x`. -/
theorem isWinningFrom_image_neg_iff {α β : ℝ} {B₀ : Interval} {T : Set ℝ} :
    IsWinningFrom α β ⟨-B₀.right, -B₀.left⟩ (Neg.neg '' T) ↔ IsWinningFrom α β B₀ T :=
  ⟨fun h ↦ by
    change IsWinningFrom α β (reflectInterval B₀) (Neg.neg '' T) at h
    have h' := isWinningFrom_image_neg h
    rw [reflectInterval_invol, Set.image_image] at h'
    simpa [neg_neg] using h',
   isWinningFrom_image_neg⟩

/-- `(α, β)`-winning is invariant under reflection `x ↦ -x`. -/
theorem isWinning_image_neg_iff {α β : ℝ} {T : Set ℝ} :
    IsWinning α β (Neg.neg '' T) ↔ IsWinning α β T := by
  rw [isWinning_iff_forall_isWinningFrom, isWinning_iff_forall_isWinningFrom]
  exact ⟨fun h B₀ hB₀ ↦ isWinningFrom_image_neg_iff.mp
      (h (reflectInterval B₀) ((isPosInterval_reflectInterval_iff B₀).mpr hB₀)),
    fun h B₀ hB₀ ↦ by
      simpa only [reflectInterval_invol] using isWinningFrom_image_neg
        (h (reflectInterval B₀) ((isPosInterval_reflectInterval_iff B₀).mpr hB₀))⟩

/-- `α`-winning is invariant under reflection `x ↦ -x`. -/
theorem isAlphaWinning_image_neg_iff {α : ℝ} {T : Set ℝ} :
    IsAlphaWinning α (Neg.neg '' T) ↔ IsAlphaWinning α T := by
  simp only [isAlphaWinning_iff, isWinning_image_neg_iff]

/-! ### The `α`-winning countably complete filter -/

section AlphaWinningFilter

/-- The countably complete proper filter of `α`-winning subsets of `ℝ` for `0 < α < 1`. -/
def alphaWinningFilter (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) : Filter ℝ :=
  Filter.ofCountableInter {T | IsAlphaWinning α T}
    (fun _ hSc hS ↦ IsAlphaWinning.sInter hα0 hα1.le hSc fun _ hT ↦ hS hT)
    (fun _ _ h hsub ↦ h.mono hsub)

/-- Definitional equation for `alphaWinningFilter`. -/
theorem alphaWinningFilter_def (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    alphaWinningFilter α hα0 hα1 =
      Filter.ofCountableInter {T | IsAlphaWinning α T}
        (fun _ hSc hS ↦ IsAlphaWinning.sInter hα0 hα1.le hSc fun _ hT ↦ hS hT)
        (fun _ _ h hsub ↦ h.mono hsub) := by rfl

/-- Membership in `alphaWinningFilter` is equivalent to being `α`-winning. -/
@[simp, grind =]
theorem mem_alphaWinningFilter_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {s : Set ℝ} :
    s ∈ alphaWinningFilter α hα0 hα1 ↔ IsAlphaWinning α s := .rfl

/-- The filter of `α`-winning sets is closed under countable intersections. -/
instance instCountableInterFilterAlphaWinningFilter (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    CountableInterFilter (alphaWinningFilter α hα0 hα1) :=
  Filter.countableInter_ofCountableInter _ _ _

/-- The filter of `α`-winning sets is proper (`∅` is not `α`-winning). -/
instance instNeBotAlphaWinningFilter (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (alphaWinningFilter α hα0 hα1).NeBot :=
  Filter.neBot_iff.mpr fun hbot ↦ by
    have hmem : (∅ : Set ℝ) ∈ alphaWinningFilter α hα0 hα1 := by
      rw [hbot]; exact Filter.empty_mem_iff_bot.mpr rfl
    rw [mem_alphaWinningFilter_iff] at hmem
    exact not_isWinning_empty (α := α) (β := 1 / 2) (by norm_num) (by norm_num)
      ((isAlphaWinning_iff α ∅).mp hmem (1 / 2) (by norm_num) (by norm_num))

/-- Decreasing `α` enlarges the family of `α`-winning sets (`F_α ⊆ F_{α'}`), so in Mathlib's
reversed filter order `alphaWinningFilter α' ≤ alphaWinningFilter α` for `0 < α' ≤ α < 1`. -/
theorem alphaWinningFilter_mono {α' α : ℝ} (hα'0 : 0 < α') (hα'1 : α' < 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hle : α' ≤ α) :
    alphaWinningFilter α' hα'0 hα'1 ≤ alphaWinningFilter α hα0 hα1 :=
  fun _ hs ↦ IsAlphaWinning.mono_alpha hα'0 hle ((mem_alphaWinningFilter_iff hα0 hα1).mp hs)

variable {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)

/-- Every member of `alphaWinningFilter α hα0 hα1` is dense in `ℝ`. -/
theorem dense_of_mem_alphaWinningFilter {s : Set ℝ} (hs : s ∈ alphaWinningFilter α hα0 hα1) :
    Dense s :=
  ((mem_alphaWinningFilter_iff hα0 hα1).mp hs).dense

/-- `alphaWinningFilter` is invariant under translation `x ↦ x + t`. -/
theorem map_add_const_alphaWinningFilter (t : ℝ) :
    Filter.map (· + t) (alphaWinningFilter α hα0 hα1) = alphaWinningFilter α hα0 hα1 := by
  ext s
  rw [Filter.mem_map, mem_alphaWinningFilter_iff, mem_alphaWinningFilter_iff,
    ← isAlphaWinning_image_add_const_iff t, Set.image_preimage_eq s (add_right_surjective t)]

/-- `alphaWinningFilter` is invariant under positive scaling `x ↦ s * x` (`0 < s`). -/
theorem map_mul_pos_alphaWinningFilter {s : ℝ} (hs : 0 < s) :
    Filter.map (s * ·) (alphaWinningFilter α hα0 hα1) = alphaWinningFilter α hα0 hα1 := by
  ext T
  rw [Filter.mem_map, mem_alphaWinningFilter_iff, mem_alphaWinningFilter_iff,
    ← isAlphaWinning_image_mul_pos_iff hs, Set.image_preimage_eq T (mul_left_surjective₀ hs.ne')]

/-- `alphaWinningFilter` is invariant under reflection `x ↦ -x`. -/
theorem map_neg_alphaWinningFilter :
    Filter.map (Neg.neg : ℝ → ℝ) (alphaWinningFilter α hα0 hα1) =
      alphaWinningFilter α hα0 hα1 := by
  ext T
  rw [Filter.mem_map, mem_alphaWinningFilter_iff, mem_alphaWinningFilter_iff,
    ← isAlphaWinning_image_neg_iff, Set.image_preimage_eq T neg_surjective]

/-! ### Positive and negative witnesses -/

/-- The whole real line `Set.univ` belongs to `alphaWinningFilter`. -/
theorem univ_mem_alphaWinningFilter : Set.univ ∈ alphaWinningFilter α hα0 hα1 :=
  (mem_alphaWinningFilter_iff hα0 hα1).mpr (isAlphaWinning_univ hα0 hα1.le)

/-- The empty set does not belong to `alphaWinningFilter`. -/
theorem empty_notMem_alphaWinningFilter : (∅ : Set ℝ) ∉ alphaWinningFilter α hα0 hα1 :=
  Filter.empty_notMem _

/-- No singleton `{x}` belongs to `alphaWinningFilter`. -/
theorem singleton_notMem_alphaWinningFilter (x : ℝ) :
    ({x} : Set ℝ) ∉ alphaWinningFilter α hα0 hα1 := fun h ↦ by
  have hcl := (dense_of_mem_alphaWinningFilter hα0 hα1 h).closure_eq
  rw [isClosed_singleton.closure_eq] at hcl
  have hmem : x + 1 ∈ ({x} : Set ℝ) := hcl.symm ▸ Set.mem_univ (x + 1)
  rw [Set.mem_singleton_iff] at hmem; linarith

/-- No bounded closed interval `[a, b]` belongs to `alphaWinningFilter`. -/
theorem Icc_notMem_alphaWinningFilter (a b : ℝ) :
    Set.Icc a b ∉ alphaWinningFilter α hα0 hα1 := fun h ↦ by
  have hcl := (dense_of_mem_alphaWinningFilter hα0 hα1 h).closure_eq
  rw [isClosed_Icc.closure_eq] at hcl
  have hmem : b + 1 ∈ Set.Icc a b := hcl.symm ▸ Set.mem_univ (b + 1)
  rw [Set.mem_Icc] at hmem; linarith

/-- Witness of a nontrivial set belonging to `alphaWinningFilter`. -/
theorem exists_nontrivial_mem_alphaWinningFilter :
    ∃ T : Set ℝ, T.Nontrivial ∧ T ∈ alphaWinningFilter α hα0 hα1 :=
  ⟨Set.univ, ⟨0, trivial, 1, trivial, by norm_num⟩, univ_mem_alphaWinningFilter hα0 hα1⟩

/-- Witness of a nontrivial set (`[0, 1]`) not belonging to `alphaWinningFilter`. -/
theorem exists_nontrivial_notMem_alphaWinningFilter :
    ∃ T : Set ℝ, T.Nontrivial ∧ T ∉ alphaWinningFilter α hα0 hα1 :=
  ⟨Set.Icc (0 : ℝ) 1, ⟨0, by norm_num, 1, by norm_num, by norm_num⟩,
    Icc_notMem_alphaWinningFilter hα0 hα1 0 1⟩

end AlphaWinningFilter

end PaperLib.SchmidtGame
