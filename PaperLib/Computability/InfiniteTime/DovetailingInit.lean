module

public import PaperLib.Computability.InfiniteTime.Dovetailing

/-!
# Dovetailing Subroutines, Copy-Run Locality, and Phase-0 Initialization

This module establishes the verified scratch-register subroutines, copy-local finite-step and
$\omega$-loop invariants, and Phase-0 initialization theorem (`[0, ω + ω + d₀)`) for the
dovetailing $3$-tape Infinite-Time Turing Machine `dovetailSearchTCM` defined in
`PaperLib.Computability.InfiniteTime.Dovetailing`.

## Main declarations

- `DovetailIsScratchCell`, `DovetailScratchRun`: scratch-only cell predicate and composable
  finite-step execution preserving tracks `0..5` and all flags.
- `dovetail_run_clear`, `dovetail_run_pairSub`, `dovetail_run_gotoLoadAndPair`: verified
  scratch-register subroutines for `dovetailSearchTCM`.
- `DovetailIsCopyCell`, `DovetailCopyAgreeExcept`, `DovetailCopySeg`, `DovetailCopyRun`:
  copy-$m$ locality predicate and composable finite-step execution keeping tracks `1..3` within
  initial/final endpoint values.
- `DovetailCopyMatches`, `DovetailScratchBlank`, `DovetailInitFlags`, `DovetailReadyFlags`:
  round-boundary track and flag invariants encoding all simulated copies simultaneously.
- `dovetail_omegaCopyLoop`: generic $\omega$-copy loop limit evaluator stabilizing every non-scratch
  cell before `α + ω`.
- `dovetail_phase0_init_to_round0`: full Phase-0 trajectory from stage $0$ through
  $\omega + \omega + d_0$, reaching `dovetailRoundEntry C` with all copies initialized to stage $0$
  and scratch registers blank.
-/

@[expose] public section

section ScratchSubroutines

private lemma dovetail_add_natCast_add_omega0 (α : Ordinal.{0}) (k : ℕ) :
    α + (k : Ordinal.{0}) + Ordinal.omega0 = α + Ordinal.omega0 := by
  rw [add_assoc, Ordinal.natCast_add_omega0]

private lemma dovetail_track_ne_of_lt {t r : Fin 11} (ht : t.val < r.val) : t ≠ r :=
  fun h ↦ by subst h; omega

private lemma update4_cancel {α : Type*} {r₁ r₂ : Fin 11}
    (T : Fin 11 → α) (v₁ v₂ w₁ w₂ : α) :
    Function.update (Function.update (Function.update (Function.update T r₁ v₁) r₂ v₂) r₁ w₁)
      r₂ w₂ = Function.update (Function.update T r₁ w₁) r₂ w₂ := by
  ext t; by_cases h2 : t = r₂
  · subst h2; simp
  · by_cases h1 : t = r₁
    · subst h1; simp [h2]
    · simp [h1, h2]

/-- Scratch-cell predicate: cell index `p` lies in one of the five scratch tracks `6..10`. -/
def DovetailIsScratchCell (p : ℕ) : Prop := 4 ≤ p ∧ 6 ≤ (p - 4) % 11

/-- Characterization of `DovetailIsScratchCell`. -/
lemma dovetailIsScratchCell_iff (p : ℕ) :
    DovetailIsScratchCell p ↔ 4 ≤ p ∧ 6 ≤ (p - 4) % 11 := Iff.rfl

@[simp] lemma not_dovetailIsScratchCell_zero : ¬ DovetailIsScratchCell 0 := by
  intro h; unfold DovetailIsScratchCell at h; omega

@[simp] lemma not_dovetailIsScratchCell_flag (j : Fin 3) :
    ¬ DovetailIsScratchCell (1 + j.val) := by
  intro h; unfold DovetailIsScratchCell at h; omega

/-- No cell on persistent tracks `0..5` is a scratch cell. -/
lemma not_dovetailIsScratchCell_track {t : Fin 11} (ht : t.val < 6) (i : ℕ) :
    ¬ DovetailIsScratchCell (4 + 11 * i + t.val) := by
  intro h; unfold DovetailIsScratchCell at h
  have hmod : (4 + 11 * i + t.val - 4) % 11 = t.val := by
    rw [show 4 + 11 * i + t.val - 4 = 11 * i + t.val by omega,
      Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
  omega

/-- Every cell on scratch tracks `6..10` is a scratch cell. -/
lemma dovetailIsScratchCell_track {t : Fin 11} (ht : 6 ≤ t.val) (i : ℕ) :
    DovetailIsScratchCell (4 + 11 * i + t.val) := by
  refine ⟨by omega, ?_⟩
  rw [show 4 + 11 * i + t.val - 4 = 11 * i + t.val by omega,
    Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
  exact ht

/-- Encoded tapes agreeing on tracks `0..5` agree on every non-scratch cell. -/
lemma dovetail_encoded_eq_of_nonScratch {T₁ T₂ : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool}
    (h : ∀ t : Fin 11, t.val < 6 → T₁ t = T₂ t) {p : ℕ} (hp : ¬ DovetailIsScratchCell p) :
    tcmEncodedTape T₁ F p = tcmEncodedTape T₂ F p := by
  rw [tcmEncodedTape_def, tcmEncodedTape_def]; dsimp only
  split_ifs with h0 hf hN
  · rfl
  · rfl
  · have hlt : (p - 4) % 11 < 6 := by
      by_contra! hge; exact hp ⟨by omega, hge⟩
    exact congrFun (h ⟨(p - 4) % 11, Nat.mod_lt _ (by omega)⟩ hlt) _
  · rfl

/-- Composable finite-step execution modifying only scratch tracks `6..10` while keeping all flags,
`inputTape = tcmWallTape`, `outputTape = unaryTape 0`, and non-scratch cells unchanged. -/
def DovetailScratchRun {Q : Type} [Fintype Q] (M : TCMMachine 11 3 Q) (input : ℕ → Bool)
    (α : Ordinal.{0}) (q' : Q) (T T' : Fin 11 → ℕ → Bool) (F : Fin 3 → Bool) : Prop :=
  ∃ k : ℕ, 0 < k ∧ M.Matches input (α + (k : Ordinal.{0})) q' T' F ∧
    (∀ t : Fin 11, t.val < 6 → T' t = T t) ∧
    ∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
      (M.toITTM3.evalConfig input β).state ≠ .halt ∧
      (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
      (M.toITTM3.evalConfig input β).outputTape = unaryTape 0 ∧
      ∀ p, ¬ DovetailIsScratchCell p →
        (M.toITTM3.evalConfig input β).scratchTape p = tcmEncodedTape T F p

/-- Characterization of `DovetailScratchRun`. -/
lemma dovetailScratchRun_iff {Q : Type} [Fintype Q] (M : TCMMachine 11 3 Q) (input : ℕ → Bool)
    (α : Ordinal.{0}) (q' : Q) (T T' : Fin 11 → ℕ → Bool) (F : Fin 3 → Bool) :
    DovetailScratchRun M input α q' T T' F ↔
      ∃ k : ℕ, 0 < k ∧ M.Matches input (α + (k : Ordinal.{0})) q' T' F ∧
        (∀ t : Fin 11, t.val < 6 → T' t = T t) ∧
        ∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
          (M.toITTM3.evalConfig input β).state ≠ .halt ∧
          (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
          (M.toITTM3.evalConfig input β).outputTape = unaryTape 0 ∧
          ∀ p, ¬ DovetailIsScratchCell p →
            (M.toITTM3.evalConfig input β).scratchTape p = tcmEncodedTape T F p :=
  Iff.rfl

/-- Sequential composition of two `DovetailScratchRun` segments. -/
lemma DovetailScratchRun.trans {Q : Type} [Fintype Q] {M : TCMMachine 11 3 Q} {input : ℕ → Bool}
    {α : Ordinal.{0}} {q₁ q₂ : Q} {T₀ T₁ T₂ : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool}
    (h₁ : DovetailScratchRun M input α q₁ T₀ T₁ F)
    (h₂ : ∀ α', M.Matches input α' q₁ T₁ F → DovetailScratchRun M input α' q₂ T₁ T₂ F) :
    DovetailScratchRun M input α q₂ T₀ T₂ F := by
  obtain ⟨k₁, hk₁, hM₁, hag₁, hseg₁⟩ := h₁
  obtain ⟨k₂, hk₂, hM₂, hag₂, hseg₂⟩ := h₂ _ hM₁
  refine ⟨k₁ + k₂, by omega, by rwa [Nat.cast_add, ← add_assoc],
    fun t ht ↦ (hag₂ t ht).trans (hag₁ t ht), fun β hle hlt ↦ ?_⟩
  rw [Nat.cast_add, ← add_assoc] at hlt
  rcases lt_or_ge β (α + (k₁ : Ordinal.{0})) with hl | hg
  · exact hseg₁ β hle hl
  · obtain ⟨hs, hi, ho, hscr⟩ := hseg₂ β hg hlt
    exact ⟨hs, hi, ho, fun p hp ↦ (hscr p hp).trans (dovetail_encoded_eq_of_nonScratch hag₁ hp)⟩

/-- Incrementing a scratch register (`6 ≤ r.val`) yields a `DovetailScratchRun`. -/
lemma DovetailScratchRun.of_inc {Q : Type} [Fintype Q] {M : TCMMachine 11 3 Q} {input : ℕ → Bool}
    {α : Ordinal.{0}} {q next : Q} {r : Fin 11} (hr : 6 ≤ r.val) {v : ℕ}
    {T : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool}
    (hM : M.Matches input α q T F) (hp : M.prog q = .inc r next) (hv : T r = unaryTape v) :
    DovetailScratchRun M input α next T (Function.update T r (unaryTape (v + 1))) F := by
  obtain ⟨k, hk, hM', hseg⟩ := M.step_inc input hM hp hv
  refine ⟨k, hk, hM', fun t ht ↦ Function.update_of_ne (by intro h; subst h; omega) _ _,
    fun β hle hlt ↦ ?_⟩
  obtain ⟨hs, hi, ho, hscr⟩ := hseg β hle hlt
  refine ⟨hs, hi, ho, fun p hp' ↦ hscr p ?_⟩
  intro heq; subst heq; exact hp' (dovetailIsScratchCell_track hr v)

/-- Decrementing a zero register yields a `DovetailScratchRun`. -/
lemma DovetailScratchRun.of_dec_zero {Q : Type} [Fintype Q] {M : TCMMachine 11 3 Q}
    {input : ℕ → Bool} {α : Ordinal.{0}} {q qP qZ : Q} {r : Fin 11}
    {T : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool}
    (hM : M.Matches input α q T F) (hp : M.prog q = .dec r qP qZ) (hv : T r 0 = false) :
    DovetailScratchRun M input α qZ T T F := by
  obtain ⟨k, hk, hM', hseg⟩ := M.step_dec_zero input hM hp hv
  refine ⟨k, hk, hM', fun _ _ ↦ rfl, fun β hle hlt ↦ ?_⟩
  obtain ⟨hs, hi, hscr, ho⟩ := hseg β hle hlt
  exact ⟨hs, hi, ho, fun p _ ↦ congrFun hscr p⟩

/-- Decrementing a positive scratch register (`6 ≤ r.val`) yields a `DovetailScratchRun`. -/
lemma DovetailScratchRun.of_dec_pos {Q : Type} [Fintype Q] {M : TCMMachine 11 3 Q}
    {input : ℕ → Bool} {α : Ordinal.{0}} {q qP qZ : Q} {r : Fin 11} (hr : 6 ≤ r.val) {v : ℕ}
    {T : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool}
    (hM : M.Matches input α q T F) (hp : M.prog q = .dec r qP qZ)
    (hv : T r = unaryTape (v + 1)) :
    DovetailScratchRun M input α qP T (Function.update T r (unaryTape v)) F := by
  obtain ⟨k, hk, hM', hseg⟩ := M.step_dec_pos input hM hp hv
  refine ⟨k, hk, hM', fun t ht ↦ Function.update_of_ne (by intro h; subst h; omega) _ _,
    fun β hle hlt ↦ ?_⟩
  obtain ⟨hs, hi, ho, hscr⟩ := hseg β hle hlt
  refine ⟨hs, hi, ho, fun p hp' ↦ hscr p ?_⟩
  intro heq; subst heq; exact hp' (dovetailIsScratchCell_track hr v)

/-- Reading a bit from any track at an indexed position yields a `DovetailScratchRun`. -/
lemma DovetailScratchRun.of_readBit {Q : Type} [Fintype Q] {M : TCMMachine 11 3 Q}
    {input : ℕ → Bool} {α : Ordinal.{0}} {q qT qF : Q} {t r : Fin 11} {v : ℕ}
    {T : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool}
    (hM : M.Matches input α q T F) (hp : M.prog q = .readBit t r qT qF) (hv : T r = unaryTape v) :
    DovetailScratchRun M input α (if T t v then qT else qF) T T F := by
  obtain ⟨k, hk, hM', hseg⟩ := M.step_readBit input hM hp hv
  refine ⟨k, hk, hM', fun _ _ ↦ rfl, fun β hle hlt ↦ ?_⟩
  obtain ⟨hs, hi, hscr, ho⟩ := hseg β hle hlt
  exact ⟨hs, hi, ho, fun p _ ↦ congrFun hscr p⟩

/-- Clearing a unary scratch register `r` (`6 ≤ r.val`) to `unaryTape 0` via a self-looping
`.dec r q next` instruction. -/
lemma dovetail_run_clear {Q : Type} [Fintype Q] (M : TCMMachine 11 3 Q) (input : ℕ → Bool)
    {r : Fin 11} (hr : 6 ≤ r.val) {q next : Q} (hp : M.prog q = .dec r q next)
    {F : Fin 3 → Bool} :
    ∀ (v : ℕ) {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool},
      M.Matches input α q T F → T r = unaryTape v →
      DovetailScratchRun M input α next T (Function.update T r (unaryTape 0)) F
  | 0, α, T, hM, hv => by
    have heq : Function.update T r (unaryTape 0) = T := by rw [← hv, Function.update_eq_self]
    rw [heq]; exact DovetailScratchRun.of_dec_zero hM hp (by rw [hv]; rfl)
  | v + 1, α, T, hM, hv => by
    have h1 := DovetailScratchRun.of_dec_pos hr hM hp hv
    refine h1.trans fun _ hM' ↦ ?_
    have h2 := dovetail_run_clear M input hr hp v hM' (Function.update_self r (unaryTape v) T)
    rwa [Function.update_idem] at h2

/-- Destructively adds unary scratch register `src` into distinct scratch register `dst`. -/
lemma dovetail_run_move {Q : Type} [Fintype Q] (M : TCMMachine 11 3 Q) (input : ℕ → Bool)
    {src dst : Fin 11} (hs : 6 ≤ src.val) (hd : 6 ≤ dst.val) (hne : src ≠ dst)
    {qDec qInc next : Q} (hp1 : M.prog qDec = .dec src qInc next)
    (hp2 : M.prog qInc = .inc dst qDec) {F : Fin 3 → Bool} :
    ∀ (v w : ℕ) {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool},
      M.Matches input α qDec T F → T src = unaryTape v → T dst = unaryTape w →
      DovetailScratchRun M input α next T
        (Function.update (Function.update T src (unaryTape 0)) dst (unaryTape (w + v))) F
  | 0, w, α, T, hM, hv, hw => by
    have h1 : Function.update (Function.update T src (unaryTape 0)) dst
        (unaryTape (w + 0)) = T := by
      rw [Nat.add_zero, ← hv, Function.update_eq_self, ← hw, Function.update_eq_self]
    rw [h1]; exact DovetailScratchRun.of_dec_zero hM hp1 (by rw [hv]; rfl)
  | v + 1, w, α, T, hM, hv, hw => by
    have h1 := DovetailScratchRun.of_dec_pos hs hM hp1 hv
    refine h1.trans fun _ hM₁ ↦ ?_
    have h2 := DovetailScratchRun.of_inc hd hM₁ hp2 (by rw [Function.update_of_ne hne.symm, hw])
    refine h2.trans fun _ hM₂ ↦ ?_
    have h3 := dovetail_run_move M input hs hd hne hp1 hp2 v (w + 1) hM₂
      (by rw [Function.update_of_ne hne, Function.update_self]) (Function.update_self _ _ _)
    rw [update4_cancel, show w + 1 + v = w + (v + 1) by omega] at h3
    exact h3

/-- Non-destructively scans a unary track `src` into distinct scratch register `dst`. -/
lemma dovetail_run_readUnary {Q : Type} [Fintype Q] (M : TCMMachine 11 3 Q)
    (input : ℕ → Bool) {src dst : Fin 11} (hd : 6 ≤ dst.val) (hne : dst ≠ src)
    {qRead qInc next : Q} (hp1 : M.prog qRead = .readBit src dst qInc next)
    (hp2 : M.prog qInc = .inc dst qRead) {F : Fin 3 → Bool} :
    ∀ (d a k : ℕ), a = k + d → ∀ {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool},
      M.Matches input α qRead T F → T src = unaryTape a → T dst = unaryTape k →
      DovetailScratchRun M input α next T (Function.update T dst (unaryTape a)) F
  | 0, a, k, ha, α, T, hM, hsrc, hdst => by
    have hak : a = k := by omega
    subst hak
    have hbit : T src a = false := by rw [hsrc, unaryTape_apply]; exact decide_eq_false (by omega)
    have h1 := DovetailScratchRun.of_readBit hM hp1 hdst
    rw [hbit] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
    have hup : Function.update T dst (unaryTape a) = T := by rw [← hdst, Function.update_eq_self]
    rwa [hup]
  | d + 1, a, k, ha, α, T, hM, hsrc, hdst => by
    have hbit : T src k = true := by rw [hsrc, unaryTape_apply]; exact decide_eq_true (by omega)
    have h1 := DovetailScratchRun.of_readBit hM hp1 hdst
    rw [hbit] at h1; simp only [↓reduceIte] at h1
    refine h1.trans fun _ hM₁ ↦ ?_
    have h2 := DovetailScratchRun.of_inc hd hM₁ hp2 hdst
    refine h2.trans fun _ hM₂ ↦ ?_
    have h3 := dovetail_run_readUnary M input hd hne hp1 hp2 d a (k + 1) (by omega) hM₂
      (by rw [Function.update_of_ne hne.symm, hsrc]) (Function.update_self _ _ _)
    rwa [Function.update_idem] at h3

/-- Non-destructively adds unary track `src` (`src ≠ dtB`) into `dtIdx` using temporary `dtB`. -/
lemma dovetail_run_addVal {Q : Type} [Fintype Q] (M : TCMMachine 11 3 Q) (input : ℕ → Bool)
    {src : Fin 11} (hneB : src ≠ dtB)
    {qOp : Fin 4 → Q} {next : Q}
    (hp0 : M.prog (qOp 0) = .readBit src dtB (qOp 1) (qOp 2))
    (hp1 : M.prog (qOp 1) = .inc dtB (qOp 0))
    (hp2 : M.prog (qOp 2) = .dec dtB (qOp 3) next)
    (hp3 : M.prog (qOp 3) = .inc dtIdx (qOp 2))
    {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool} {a w : ℕ}
    (hM : M.Matches input α (qOp 0) T F)
    (ha : T src = unaryTape a) (hw : T dtIdx = unaryTape w) (hb : T dtB = unaryTape 0) :
    DovetailScratchRun M input α next T (Function.update T dtIdx (unaryTape (w + a))) F := by
  have h1 := dovetail_run_readUnary M input (src := src) (dst := dtB) (by decide) hneB.symm
    hp0 hp1 a a 0 (by omega) hM ha hb
  refine h1.trans fun _ hM₁ ↦ ?_
  have h2 := dovetail_run_move M input (src := dtB) (dst := dtIdx) (by decide) (by decide)
    (by decide) hp2 hp3 a w hM₁ (Function.update_self _ _ _)
    (by rw [Function.update_of_ne (by decide), hw])
  have heq : Function.update (Function.update (Function.update T dtB (unaryTape a)) dtB
      (unaryTape 0)) dtIdx (unaryTape (w + a)) = Function.update T dtIdx (unaryTape (w + a)) := by
    rw [Function.update_idem, ← hb, Function.update_eq_self]
  rwa [heq] at h2

/-- Multiplies `dtA` by unary track `src`, adding the product into `dtIdx` and clearing `dtA`. -/
lemma dovetail_run_mul {C : ℕ} (M : ITTM3 C) (input : ℕ → Bool) (ret : DovetailPairRet C)
    {src : Fin 11} (hneB : src ≠ dtB) (hneA : src ≠ dtA) (hneIdx : src ≠ dtIdx)
    {qDec : DovetailQ C} {qAdd : Fin 4 → DovetailQ C} {qDone : DovetailQ C}
    (hDec : (dovetailSearchTCM M).prog qDec = .dec dtA (qAdd 0) qDone)
    (hAdd : ∀ op, (dovetailSearchTCM M).prog (qAdd op) = dovetailAddInstr src qAdd qDec op)
    {F : Fin 3 → Bool} :
    ∀ (k a w : ℕ) {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool},
      (dovetailSearchTCM M).Matches input α qDec T F →
      T src = unaryTape a → T dtA = unaryTape k → T dtB = unaryTape 0 → T dtIdx = unaryTape w →
      DovetailScratchRun (dovetailSearchTCM M) input α qDone T
        (Function.update (Function.update T dtA (unaryTape 0)) dtIdx (unaryTape (w + k * a))) F
  | 0, a, w, α, T, hM, _, hA, _, hIdx => by
    have heq : Function.update (Function.update T dtA (unaryTape 0)) dtIdx
        (unaryTape (w + 0 * a)) = T := by
      rw [Nat.zero_mul, Nat.add_zero, ← hA, Function.update_eq_self, ← hIdx,
        Function.update_eq_self]
    rw [heq]; exact DovetailScratchRun.of_dec_zero hM hDec (by rw [hA]; rfl)
  | k + 1, a, w, α, T, hM, hsrc, hA, hB, hIdx => by
    have h1 := DovetailScratchRun.of_dec_pos (r := dtA) (by decide) hM hDec hA
    refine h1.trans fun _ hM₁ ↦ ?_
    have h2 := dovetail_run_addVal (dovetailSearchTCM M) input hneB
      (hAdd 0) (hAdd 1) (hAdd 2) (hAdd 3) hM₁ (by rw [Function.update_of_ne hneA, hsrc])
      (by rw [Function.update_of_ne (by decide), hIdx])
      (by rw [Function.update_of_ne (by decide), hB])
    refine h2.trans fun _ hM₂ ↦ ?_
    have h3 := dovetail_run_mul M input ret hneB hneA hneIdx hDec hAdd k a (w + a) hM₂
      (by rw [Function.update_of_ne hneIdx, Function.update_of_ne hneA, hsrc])
      (by rw [Function.update_of_ne (by decide), Function.update_self])
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hB])
      (Function.update_self _ _ _)
    rw [update4_cancel, show w + a + k * a = w + (k + 1) * a by rw [Nat.add_mul]; omega] at h3
    exact h3

/-- Destructively compares `dtA` and `dtB`, branching on `a < b` while clearing both registers. -/
lemma dovetail_run_cmp {C : ℕ} (M : ITTM3 C) (input : ℕ → Bool) (ret : DovetailPairRet C)
    {F : Fin 3 → Bool} :
    ∀ (b a : ℕ) {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool},
      (dovetailSearchTCM M).Matches input α (.pair ret .cmpB) T F →
      T dtA = unaryTape a → T dtB = unaryTape b →
      DovetailScratchRun (dovetailSearchTCM M) input α
        (if a < b then .pair ret (.ltLoad false) else .pair ret (.geLoad false)) T
        (Function.update (Function.update T dtA (unaryTape 0)) dtB (unaryTape 0)) F
  | 0, a, α, T, hM, hA, hB => by
    simp only [Nat.not_lt_zero, ↓reduceIte]
    refine (DovetailScratchRun.of_dec_zero hM (by rfl) (by rw [hB]; rfl)).trans fun _ hM₁ ↦ ?_
    have h2 := dovetail_run_clear (dovetailSearchTCM M) input (r := dtA) (by decide) (by rfl)
      a hM₁ hA
    have heq : Function.update (Function.update T dtA (unaryTape 0)) dtB (unaryTape 0) =
        Function.update T dtA (unaryTape 0) := by
      rw [Function.update_comm (by decide : dtA ≠ dtB), ← hB, Function.update_eq_self]
    rwa [heq]
  | b + 1, 0, α, T, hM, hA, hB => by
    simp only [Nat.succ_pos, ↓reduceIte]
    refine (DovetailScratchRun.of_dec_pos (r := dtB) (by decide) hM (by rfl) hB).trans
      fun _ hM₁ ↦ ?_
    refine (DovetailScratchRun.of_dec_zero hM₁ (by rfl)
      (by rw [Function.update_of_ne (by decide), hA]; rfl)).trans fun _ hM₂ ↦ ?_
    have h3 := dovetail_run_clear (dovetailSearchTCM M) input (r := dtB) (by decide) (by rfl)
      b hM₂ (Function.update_self _ _ _)
    have hA0 : Function.update T dtA (unaryTape 0) = T := by rw [← hA, Function.update_eq_self]
    rw [Function.update_idem] at h3; rwa [hA0]
  | b + 1, a + 1, α, T, hM, hA, hB => by
    refine (DovetailScratchRun.of_dec_pos (r := dtB) (by decide) hM (by rfl) hB).trans
      fun _ hM₁ ↦ ?_
    refine (DovetailScratchRun.of_dec_pos (r := dtA) (by decide) hM₁ (by rfl)
      (by rw [Function.update_of_ne (by decide), hA])).trans fun _ hM₂ ↦ ?_
    have h3 := dovetail_run_cmp M input ret b a hM₂ (Function.update_self _ _ _)
      (by rw [Function.update_of_ne (by decide), Function.update_self])
    have heq : Function.update (Function.update (Function.update (Function.update T dtB
        (unaryTape b)) dtA (unaryTape a)) dtA (unaryTape 0)) dtB (unaryTape 0) =
        Function.update (Function.update T dtA (unaryTape 0)) dtB (unaryTape 0) := by
      rw [Function.update_idem, Function.update_comm (by decide : dtB ≠ dtA), Function.update_idem]
    rw [heq] at h3
    simpa only [Nat.add_lt_add_iff_right] using h3

private lemma pairArgs_lt8 {C : ℕ} (ret : DovetailPairRet C) :
    (dovetailPairArgs ret).1.val < 8 ∧ (dovetailPairArgs ret).2.val < 8 := by
  cases ret with
  | initMoveLim => exact ⟨Nat.zero_lt_succ 7, by change 6 < 8; omega⟩
  | _ => exact ⟨by change 6 < 8; omega, by change 7 < 8; omega⟩

/-- Executes the non-destructive `Nat.pair` subroutine on `dovetailPairArgs ret`, storing
`unaryTape (Nat.pair a b)` in `dtIdx` and returning to `dovetailPairRetState ret`. -/
lemma dovetail_run_pairSub {C : ℕ} (M : ITTM3 C) (input : ℕ → Bool) (ret : DovetailPairRet C)
    {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool} {a b : ℕ}
    (hM : (dovetailSearchTCM M).Matches input α (.pair ret (.loadA false)) T F)
    (ha : T (dovetailPairArgs ret).1 = unaryTape a)
    (hb : T (dovetailPairArgs ret).2 = unaryTape b)
    (hIdx : T dtIdx = unaryTape 0) (hA : T dtA = unaryTape 0) (hB : T dtB = unaryTape 0) :
    DovetailScratchRun (dovetailSearchTCM M) input α (dovetailPairRetState ret) T
      (Function.update T dtIdx (unaryTape (Nat.pair a b))) F := by
  have ⟨hra, hrb⟩ := pairArgs_lt8 ret
  have hne : ∀ {r s : Fin 11}, r.val < 8 → 8 ≤ s.val → r ≠ s := fun hr hs h ↦ by subst h; omega
  have h1A : (dovetailPairArgs ret).1 ≠ dtA := hne hra (by decide)
  have h1B : (dovetailPairArgs ret).1 ≠ dtB := hne hra (by decide)
  have h1I : (dovetailPairArgs ret).1 ≠ dtIdx := hne hra (by decide)
  have h2A : (dovetailPairArgs ret).2 ≠ dtA := hne hrb (by decide)
  have h2B : (dovetailPairArgs ret).2 ≠ dtB := hne hrb (by decide)
  have h2I : (dovetailPairArgs ret).2 ≠ dtIdx := hne hrb (by decide)
  refine (dovetail_run_readUnary (dovetailSearchTCM M) input (by decide) h1A.symm
    (qRead := .pair ret (.loadA false)) (qInc := .pair ret (.loadA true)) (by rfl) (by rfl)
    a a 0 (by omega) hM ha hA).trans fun _ hM₁ ↦ ?_
  refine (dovetail_run_readUnary (dovetailSearchTCM M) input (by decide) h2B.symm
    (qRead := .pair ret (.loadB false)) (qInc := .pair ret (.loadB true)) (by rfl) (by rfl)
    b b 0 (by omega) hM₁ (by rw [Function.update_of_ne h2A, hb])
    (by rw [Function.update_of_ne (by decide), hB])).trans fun _ hM₂ ↦ ?_
  have hcmp := dovetail_run_cmp M input ret b a hM₂
    (by rw [Function.update_of_ne (by decide), Function.update_self])
    (Function.update_self _ _ _)
  have hA0 : Function.update T dtA (unaryTape 0) = T := by rw [← hA, Function.update_eq_self]
  rw [update4_cancel, hA0, ← hB, Function.update_eq_self] at hcmp
  refine hcmp.trans fun _ hM₃ ↦ ?_
  by_cases hab : a < b
  · simp only [hab, ↓reduceIte] at hM₃
    refine (dovetail_run_readUnary (dovetailSearchTCM M) input (by decide) h2A.symm
      (qRead := .pair ret (.ltLoad false)) (qInc := .pair ret (.ltLoad true)) (by rfl) (by rfl)
      b b 0 (by omega) hM₃ hb hA).trans fun _ hM₄ ↦ ?_
    have hmul := dovetail_run_mul M input ret h2B h2A h2I (qDec := .pair ret .ltSqDec)
      (qAdd := fun k ↦ .pair ret (.ltSqAdd k)) (qDone := .pair ret (.ltAddA 0))
      (by rfl) (fun _ ↦ rfl) b b 0 hM₄ (by rw [Function.update_of_ne h2A, hb])
      (Function.update_self _ _ _) (by rw [Function.update_of_ne (by decide), hB])
      (by rw [Function.update_of_ne (by decide), hIdx])
    rw [Nat.zero_add, Function.update_idem, ← hA, Function.update_eq_self] at hmul
    refine hmul.trans fun _ hM₅ ↦ ?_
    have hadd := dovetail_run_addVal (dovetailSearchTCM M) input h1B
      (qOp := fun k ↦ .pair ret (.ltAddA k)) (by rfl) (by rfl) (by rfl) (by rfl) hM₅
      (by rw [Function.update_of_ne h1I, ha]) (Function.update_self _ _ _)
      (by rw [Function.update_of_ne (by decide), hB])
    rw [Function.update_idem] at hadd
    simpa only [Nat.pair, hab, ↓reduceIte] using hadd
  · simp only [hab, ↓reduceIte] at hM₃
    refine (dovetail_run_readUnary (dovetailSearchTCM M) input (by decide) h1A.symm
      (qRead := .pair ret (.geLoad false)) (qInc := .pair ret (.geLoad true)) (by rfl) (by rfl)
      a a 0 (by omega) hM₃ ha hA).trans fun _ hM₄ ↦ ?_
    have hmul := dovetail_run_mul M input ret h1B h1A h1I (qDec := .pair ret .geSqDec)
      (qAdd := fun k ↦ .pair ret (.geSqAdd k)) (qDone := .pair ret (.geAddA 0))
      (by rfl) (fun _ ↦ rfl) a a 0 hM₄ (by rw [Function.update_of_ne h1A, ha])
      (Function.update_self _ _ _) (by rw [Function.update_of_ne (by decide), hB])
      (by rw [Function.update_of_ne (by decide), hIdx])
    rw [Nat.zero_add, Function.update_idem, ← hA, Function.update_eq_self] at hmul
    refine hmul.trans fun _ hM₅ ↦ ?_
    have haddA := dovetail_run_addVal (dovetailSearchTCM M) input h1B
      (qOp := fun k ↦ .pair ret (.geAddA k)) (by rfl) (by rfl) (by rfl) (by rfl) hM₅
      (by rw [Function.update_of_ne h1I, ha]) (Function.update_self _ _ _)
      (by rw [Function.update_of_ne (by decide), hB])
    rw [Function.update_idem] at haddA
    refine haddA.trans fun _ hM₆ ↦ ?_
    have haddB := dovetail_run_addVal (dovetailSearchTCM M) input h2B
      (qOp := fun k ↦ .pair ret (.geAddB k)) (by rfl) (by rfl) (by rfl) (by rfl) hM₆
      (by rw [Function.update_of_ne h2I, hb]) (Function.update_self _ _ _)
      (by rw [Function.update_of_ne (by decide), hB])
    rw [Function.update_idem] at haddB
    simpa only [Nat.pair, hab, ↓reduceIte] using haddB

/-- Increments `dtLim` by `k + 1` via `.loadConst` and enters `.pair ret (.loadA false)`. -/
lemma dovetail_run_loadConst {C : ℕ} (M : ITTM3 C) (input : ℕ → Bool)
    (ret : DovetailPairRet C) {F : Fin 3 → Bool} :
    ∀ (k : ℕ) (hk : k < C) (v : ℕ) {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool},
      (dovetailSearchTCM M).Matches input α (.loadConst ⟨k, hk⟩ ret) T F →
      T dtLim = unaryTape v →
      DovetailScratchRun (dovetailSearchTCM M) input α (.pair ret (.loadA false)) T
        (Function.update T dtLim (unaryTape (v + k + 1))) F
  | 0, hk, v, α, T, hM, hv => by
    have hp : (dovetailSearchTCM M).prog (.loadConst ⟨0, hk⟩ ret) =
        .inc dtLim (.pair ret (.loadA false)) := rfl
    simpa [Nat.add_zero] using DovetailScratchRun.of_inc (by decide) hM hp hv
  | k + 1, hk, v, α, T, hM, hv => by
    have hp : (dovetailSearchTCM M).prog (.loadConst ⟨k + 1, hk⟩ ret) =
        .inc dtLim (.loadConst ⟨k, by omega⟩ ret) := rfl
    have h1 := DovetailScratchRun.of_inc (by decide) hM hp hv
    refine h1.trans fun _ hM₁ ↦ ?_
    have h2 := dovetail_run_loadConst M input ret k (by omega) (v + 1) hM₁
      (Function.update_self _ _ _)
    rw [Function.update_idem, show v + 1 + k + 1 = v + (k + 1) + 1 by omega] at h2
    exact h2

/-- Evaluation of `dovetailGotoLoadAndPair` when `j.val = 0`. -/
lemma dovetailGotoLoadAndPair_of_zero {C : ℕ} (j : Fin C) (ret : DovetailPairRet C)
    (hj : j.val = 0) : dovetailGotoLoadAndPair j ret = .pair ret (.loadA false) :=
  dite_eq_left hj

/-- Evaluation of `dovetailGotoLoadAndPair` when `j.val ≠ 0`. -/
lemma dovetailGotoLoadAndPair_of_ne_zero {C : ℕ} (j : Fin C) (ret : DovetailPairRet C)
    (hj : j.val ≠ 0) :
    dovetailGotoLoadAndPair j ret = .loadConst ⟨j.val - 1, by omega⟩ ret :=
  dite_eq_right hj

/-- Loads constant `j.val` into `dtLim` (from `0`) and computes `Nat.pair m j.val` into `dtIdx`. -/
lemma dovetail_run_gotoLoadAndPair {C : ℕ} (M : ITTM3 C) (input : ℕ → Bool)
    (j : Fin C) (ret : DovetailPairRet C) (hret : dovetailPairArgs ret = (dtM, dtLim))
    {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool} {m : ℕ}
    (hM : (dovetailSearchTCM M).Matches input α (dovetailGotoLoadAndPair j ret) T F)
    (hm : T dtM = unaryTape m) (hLim : T dtLim = unaryTape 0)
    (hIdx : T dtIdx = unaryTape 0) (hA : T dtA = unaryTape 0) (hB : T dtB = unaryTape 0) :
    DovetailScratchRun (dovetailSearchTCM M) input α (dovetailPairRetState ret) T
      (Function.update (Function.update T dtLim (unaryTape j.val)) dtIdx
        (unaryTape (Nat.pair m j.val))) F := by
  by_cases hj : j.val = 0
  · rw [dovetailGotoLoadAndPair_of_zero j ret hj] at hM
    have h1 := dovetail_run_pairSub M input ret (a := m) (b := j.val) hM
      (by rw [hret]; exact hm) (by rw [hret, hj]; exact hLim) hIdx hA hB
    have heq : Function.update T dtLim (unaryTape j.val) = T := by
      rw [hj, ← hLim, Function.update_eq_self]
    rwa [heq]
  · rw [dovetailGotoLoadAndPair_of_ne_zero j ret hj] at hM
    have h1 := dovetail_run_loadConst M input ret (j.val - 1) (by omega) 0 hM hLim
    rw [show 0 + (j.val - 1) + 1 = j.val by omega] at h1
    refine h1.trans fun _ hM₁ ↦ ?_
    exact dovetail_run_pairSub M input ret hM₁
      (by rw [hret]; rw [Function.update_of_ne (by decide), hm])
      (by rw [hret]; exact Function.update_self _ _ _)
      (by rw [Function.update_of_ne (by decide), hIdx])
      (by rw [Function.update_of_ne (by decide), hA])
      (by rw [Function.update_of_ne (by decide), hB])

end ScratchSubroutines

section TrackInvariantsAndCopyRun

private lemma omegaLoop_locate (seq : ℕ → ℕ) (h0 : seq 0 = 0)
    (hstep : ∀ m, seq m < seq (m + 1)) :
    (∀ m, m ≤ seq m) ∧ ∀ k : ℕ, ∃ m : ℕ, seq m ≤ k ∧ k < seq (m + 1) := by
  have hge : ∀ m, m ≤ seq m := by
    intro m; induction m with
    | zero => omega
    | succ m ih => have := hstep m; omega
  refine ⟨hge, fun k ↦ ?_⟩
  have hex : ∃ m, k < seq (m + 1) := ⟨k, by have := hge (k + 1); omega⟩
  classical
  let m := Nat.find hex
  have hm : k < seq (m + 1) := Nat.find_spec hex
  refine ⟨m, ?_, hm⟩
  by_cases hm0 : m = 0
  · rw [hm0, h0]; exact Nat.zero_le k
  · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hltm : m' < m := by rw [hm']; exact Nat.lt_succ_self m'
    rw [hm']; exact le_of_not_gt (Nat.find_min hex hltm)

/-- Cell index `p` belongs to simulated copy `m` on one of the five persistent copy tracks
`dtIn, dtScr, dtOut, dtHead, dtState` (`1 ≤ t ≤ 5`). -/
def DovetailIsCopyCell (m p : ℕ) : Prop :=
  4 ≤ p ∧ 1 ≤ (p - 4) % 11 ∧ (p - 4) % 11 ≤ 5 ∧ ((p - 4) / 11).unpair.1 = m

/-- Characterization of `DovetailIsCopyCell`. -/
lemma dovetailIsCopyCell_iff (m p : ℕ) :
    DovetailIsCopyCell m p ↔
      4 ≤ p ∧ 1 ≤ (p - 4) % 11 ∧ (p - 4) % 11 ≤ 5 ∧ ((p - 4) / 11).unpair.1 = m :=
  Iff.rfl

/-- Any cell on persistent copy tracks `1..5` at `Nat.pair m i` belongs to copy `m`. -/
lemma dovetailIsCopyCell_track {t : Fin 11} (ht1 : 1 ≤ t.val) (ht5 : t.val ≤ 5) (m i : ℕ) :
    DovetailIsCopyCell m (4 + 11 * Nat.pair m i + t.val) := by
  have hsub : 4 + 11 * Nat.pair m i + t.val - 4 = 11 * Nat.pair m i + t.val := by omega
  have hmod : (11 * Nat.pair m i + t.val) % 11 = t.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
  have hdiv : (11 * Nat.pair m i + t.val) / 11 = Nat.pair m i := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt t.isLt, Nat.add_zero]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [hsub, hmod]; exact ht1
  · rw [hsub, hmod]; exact ht5
  · rw [hsub, hdiv, Nat.unpair_pair]

/-- Distinct copies own disjoint sets of persistent copy cells. -/
lemma not_dovetailIsCopyCell_of_ne {m m' p : ℕ} (hne : m' ≠ m) (h : DovetailIsCopyCell m p) :
    ¬ DovetailIsCopyCell m' p := fun h' ↦ hne (h'.2.2.2.symm.trans h.2.2.2)

@[simp] lemma not_dovetailIsCopyCell_zero (m : ℕ) : ¬ DovetailIsCopyCell m 0 := by
  intro h; unfold DovetailIsCopyCell at h; omega

@[simp] lemma not_dovetailIsCopyCell_flag (m : ℕ) (j : Fin 3) :
    ¬ DovetailIsCopyCell m (1 + j.val) := by
  intro h; unfold DovetailIsCopyCell at h; omega

@[simp] lemma not_dovetailIsCopyCell_dtX (m i : ℕ) : ¬ DovetailIsCopyCell m (4 + 11 * i) := by
  intro h; unfold DovetailIsCopyCell at h
  have hmod : (4 + 11 * i - 4) % 11 = 0 := by
    rw [show 4 + 11 * i - 4 = 11 * i by omega, Nat.mul_mod_right]
  omega

/-- Two track configurations agree on `dtX` and on persistent tracks `1..5` for all copies `≠ m`. -/
def DovetailCopyAgreeExcept (m : ℕ) (T₁ T₂ : Fin 11 → ℕ → Bool) : Prop :=
  T₁ dtX = T₂ dtX ∧
  ∀ (t : Fin 11), 1 ≤ t.val → t.val ≤ 5 → ∀ p : ℕ, p.unpair.1 ≠ m → T₁ t p = T₂ t p

/-- Characterization of `DovetailCopyAgreeExcept`. -/
lemma dovetailCopyAgreeExcept_iff (m : ℕ) (T₁ T₂ : Fin 11 → ℕ → Bool) :
    DovetailCopyAgreeExcept m T₁ T₂ ↔
      T₁ dtX = T₂ dtX ∧
      ∀ (t : Fin 11), 1 ≤ t.val → t.val ≤ 5 → ∀ p : ℕ, p.unpair.1 ≠ m → T₁ t p = T₂ t p :=
  Iff.rfl

/-- Reflexivity of `DovetailCopyAgreeExcept`. -/
lemma DovetailCopyAgreeExcept.refl (m : ℕ) (T : Fin 11 → ℕ → Bool) :
    DovetailCopyAgreeExcept m T T :=
  ⟨rfl, fun _ _ _ _ _ ↦ rfl⟩

/-- Transitivity of `DovetailCopyAgreeExcept`. -/
lemma DovetailCopyAgreeExcept.trans {m : ℕ} {T₀ T₁ T₂ : Fin 11 → ℕ → Bool}
    (h₁ : DovetailCopyAgreeExcept m T₀ T₁) (h₂ : DovetailCopyAgreeExcept m T₁ T₂) :
    DovetailCopyAgreeExcept m T₀ T₂ :=
  ⟨h₁.1.trans h₂.1, fun t ht1 ht5 p hp ↦ (h₁.2 t ht1 ht5 p hp).trans (h₂.2 t ht1 ht5 p hp)⟩

/-- Tracks agreeing on `0..5` satisfy `DovetailCopyAgreeExcept m` for any `m`. -/
lemma DovetailCopyAgreeExcept.of_nonScratch {m : ℕ} {T₁ T₂ : Fin 11 → ℕ → Bool}
    (h : ∀ t : Fin 11, t.val < 6 → T₂ t = T₁ t) : DovetailCopyAgreeExcept m T₁ T₂ :=
  ⟨(h dtX (by change 0 < 6; omega)).symm,
    fun t _ ht5 p _ ↦ congrFun (h t (by omega)).symm p⟩

/-- Writing a single cell of copy `m` on track `1 ≤ t ≤ 5` preserves all other copies. -/
lemma DovetailCopyAgreeExcept.of_writeCopy {m i : ℕ} {t : Fin 11}
    (ht1 : 1 ≤ t.val) (ht5 : t.val ≤ 5) (b : Bool) (T : Fin 11 → ℕ → Bool) :
    DovetailCopyAgreeExcept m T (Function.update T t (Function.update (T t) (Nat.pair m i) b)) := by
  have hneX : dtX ≠ t := fun h ↦ by
    have := congrArg Fin.val h; change 0 = _ at this; omega
  refine ⟨(Function.update_of_ne hneX _ _).symm, fun t' _ _ p hp ↦ ?_⟩
  rcases eq_or_ne t' t with rfl | hne
  · rw [Function.update_self, Function.update_of_ne]
    intro heq; subst heq; rw [Nat.unpair_pair] at hp; exact hp rfl
  · rw [Function.update_of_ne hne]

/-- Encoded tapes satisfying `DovetailCopyAgreeExcept m` agree on all non-scratch non-copy-`m`
cells. -/
lemma dovetail_encoded_eq_of_copyAgree {m : ℕ} {T₁ T₂ : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool}
    (hag : DovetailCopyAgreeExcept m T₁ T₂) {p : ℕ}
    (hns : ¬ DovetailIsScratchCell p) (hnc : ¬ DovetailIsCopyCell m p) :
    tcmEncodedTape T₁ F p = tcmEncodedTape T₂ F p := by
  rw [tcmEncodedTape_def, tcmEncodedTape_def]; dsimp only
  split_ifs with h0 hf hN
  · rfl
  · rfl
  · have hlt6 : (p - 4) % 11 < 6 := by
      by_contra! hge; exact hns ⟨by omega, hge⟩
    by_cases hm0 : (p - 4) % 11 = 0
    · have hfin : (⟨(p - 4) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = dtX := Fin.ext hm0
      rw [hfin, hag.1]
    · have hne : ((p - 4) / 11).unpair.1 ≠ m := fun heq ↦
        hnc ⟨by omega, by omega, by omega, heq⟩
      exact hag.2 ⟨(p - 4) % 11, Nat.mod_lt _ (by omega)⟩ (by dsimp; omega) (by dsimp; omega)
        ((p - 4) / 11) hne
  · rfl

/-- Single-stage locality invariant for copy `m` at ordinal `β`: non-halting, canonical input/output
tapes, copy-`m` tape cells (`1 ≤ t ≤ 3`) within `{T t (Nat.pair m i), T' t (Nat.pair m i)}`, and
all non-scratch non-copy-`m` cells equal to `tcmEncodedTape T F`. -/
def DovetailCopySeg {Q : Type} [Fintype Q] (M : TCMMachine 11 3 Q) (input : ℕ → Bool)
    (m : ℕ) (T T' : Fin 11 → ℕ → Bool) (F : Fin 3 → Bool) (β : Ordinal.{0}) : Prop :=
  (M.toITTM3.evalConfig input β).state ≠ .halt ∧
  (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
  (M.toITTM3.evalConfig input β).outputTape = unaryTape 0 ∧
  (∀ (t : Fin 11), 1 ≤ t.val → t.val ≤ 3 → ∀ i : ℕ,
    let p := 4 + 11 * Nat.pair m i + t.val
    (M.toITTM3.evalConfig input β).scratchTape p = T t (Nat.pair m i) ∨
    (M.toITTM3.evalConfig input β).scratchTape p = T' t (Nat.pair m i)) ∧
  ∀ p, ¬ DovetailIsScratchCell p → ¬ DovetailIsCopyCell m p →
    (M.toITTM3.evalConfig input β).scratchTape p = tcmEncodedTape T F p

/-- Characterization of `DovetailCopySeg`. -/
lemma dovetailCopySeg_iff {Q : Type} [Fintype Q] (M : TCMMachine 11 3 Q) (input : ℕ → Bool)
    (m : ℕ) (T T' : Fin 11 → ℕ → Bool) (F : Fin 3 → Bool) (β : Ordinal.{0}) :
    DovetailCopySeg M input m T T' F β ↔
      (M.toITTM3.evalConfig input β).state ≠ .halt ∧
      (M.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
      (M.toITTM3.evalConfig input β).outputTape = unaryTape 0 ∧
      (∀ (t : Fin 11), 1 ≤ t.val → t.val ≤ 3 → ∀ i : ℕ,
        let p := 4 + 11 * Nat.pair m i + t.val
        (M.toITTM3.evalConfig input β).scratchTape p = T t (Nat.pair m i) ∨
        (M.toITTM3.evalConfig input β).scratchTape p = T' t (Nat.pair m i)) ∧
      ∀ p, ¬ DovetailIsScratchCell p → ¬ DovetailIsCopyCell m p →
        (M.toITTM3.evalConfig input β).scratchTape p = tcmEncodedTape T F p :=
  Iff.rfl

/-- Composable finite-step execution for copy `m` modifying at most scratch cells (`6..10`) and
copy-`m` cells (`DovetailIsCopyCell m`), satisfying `DovetailCopySeg` throughout `[α, α + k)`. -/
def DovetailCopyRun {Q : Type} [Fintype Q] (M : TCMMachine 11 3 Q) (input : ℕ → Bool)
    (m : ℕ) (α : Ordinal.{0}) (q' : Q) (T T' : Fin 11 → ℕ → Bool) (F : Fin 3 → Bool) : Prop :=
  ∃ k : ℕ, 0 < k ∧ M.Matches input (α + (k : Ordinal.{0})) q' T' F ∧
    DovetailCopyAgreeExcept m T T' ∧
    ∀ β, α ≤ β → β < α + (k : Ordinal.{0}) → DovetailCopySeg M input m T T' F β

/-- Characterization of `DovetailCopyRun`. -/
lemma dovetailCopyRun_iff {Q : Type} [Fintype Q] (M : TCMMachine 11 3 Q) (input : ℕ → Bool)
    (m : ℕ) (α : Ordinal.{0}) (q' : Q) (T T' : Fin 11 → ℕ → Bool) (F : Fin 3 → Bool) :
    DovetailCopyRun M input m α q' T T' F ↔
      ∃ k : ℕ, 0 < k ∧ M.Matches input (α + (k : Ordinal.{0})) q' T' F ∧
        DovetailCopyAgreeExcept m T T' ∧
        ∀ β, α ≤ β → β < α + (k : Ordinal.{0}) → DovetailCopySeg M input m T T' F β :=
  Iff.rfl

/-- Extracts `DovetailCopyAgreeExcept m T T'` from a `DovetailCopyRun`. -/
lemma DovetailCopyRun.agree {Q : Type} [Fintype Q] {M : TCMMachine 11 3 Q} {input : ℕ → Bool}
    {m : ℕ} {α : Ordinal.{0}} {q' : Q} {T T' : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool}
    (h : DovetailCopyRun M input m α q' T T' F) : DovetailCopyAgreeExcept m T T' := by
  obtain ⟨_, _, _, hag, _⟩ := h; exact hag

/-- Upgrades any `DovetailScratchRun` into a `DovetailCopyRun` for copy `m`. -/
lemma DovetailScratchRun.toCopyRun {Q : Type} [Fintype Q] {M : TCMMachine 11 3 Q}
    {input : ℕ → Bool} (m : ℕ) {α : Ordinal.{0}} {q' : Q}
    {T T' : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool}
    (h : DovetailScratchRun M input α q' T T' F) : DovetailCopyRun M input m α q' T T' F := by
  obtain ⟨k, hk, hM, hag, hseg⟩ := h
  refine ⟨k, hk, hM, DovetailCopyAgreeExcept.of_nonScratch hag, fun β hle hlt ↦ ?_⟩
  obtain ⟨hs, hi, ho, hscr⟩ := hseg β hle hlt
  refine ⟨hs, hi, ho, fun t _ ht3 i ↦ Or.inl ?_, fun p hns _ ↦ hscr p hns⟩
  rw [hscr _ (not_dovetailIsScratchCell_track (by omega) _), tcmEncodedTape_track]

/-- Sequential composition of two `DovetailCopyRun` segments whose intermediate tape cells lie
within the initial/final endpoint values. -/
lemma DovetailCopyRun.trans {Q : Type} [Fintype Q] {M : TCMMachine 11 3 Q} {input : ℕ → Bool}
    {m : ℕ} {α : Ordinal.{0}} {q₁ q₂ : Q} {T₀ T₁ T₂ : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool}
    (h₁ : DovetailCopyRun M input m α q₁ T₀ T₁ F)
    (h₂ : ∀ α', M.Matches input α' q₁ T₁ F → DovetailCopyRun M input m α' q₂ T₁ T₂ F)
    (hmono : ∀ (t : Fin 11), 1 ≤ t.val → t.val ≤ 3 → ∀ i : ℕ,
      T₁ t (Nat.pair m i) = T₀ t (Nat.pair m i) ∨ T₁ t (Nat.pair m i) = T₂ t (Nat.pair m i)) :
    DovetailCopyRun M input m α q₂ T₀ T₂ F := by
  obtain ⟨k₁, hk₁, hM₁, hag₁, hseg₁⟩ := h₁
  obtain ⟨k₂, hk₂, hM₂, hag₂, hseg₂⟩ := h₂ _ hM₁
  refine ⟨k₁ + k₂, by omega, by rwa [Nat.cast_add, ← add_assoc], hag₁.trans hag₂,
    fun β hle hlt ↦ ?_⟩
  rw [Nat.cast_add, ← add_assoc] at hlt
  rcases lt_or_ge β (α + (k₁ : Ordinal.{0})) with hl | hg
  · obtain ⟨hs, hi, ho, hval, hscr⟩ := hseg₁ β hle hl
    refine ⟨hs, hi, ho, fun t ht1 ht3 i ↦ ?_, hscr⟩
    rcases hval t ht1 ht3 i with hv | hv
    · exact Or.inl hv
    · rcases hmono t ht1 ht3 i with hm | hm
      · exact Or.inl (hv.trans hm)
      · exact Or.inr (hv.trans hm)
  · obtain ⟨hs, hi, ho, hval, hscr⟩ := hseg₂ β hg hlt
    refine ⟨hs, hi, ho, fun t ht1 ht3 i ↦ ?_, fun p hns hnc ↦
      (hscr p hns hnc).trans (dovetail_encoded_eq_of_copyAgree hag₁ hns hnc).symm⟩
    rcases hval t ht1 ht3 i with hv | hv
    · rcases hmono t ht1 ht3 i with hm | hm
      · exact Or.inl (hv.trans hm)
      · exact Or.inr (hv.trans hm)
    · exact Or.inr hv

/-- Prepends a `DovetailScratchRun` before a `DovetailCopyRun`. -/
lemma DovetailCopyRun.trans_left {Q : Type} [Fintype Q] {M : TCMMachine 11 3 Q} {input : ℕ → Bool}
    {m : ℕ} {α : Ordinal.{0}} {q₁ q₂ : Q} {T₀ T₁ T₂ : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool}
    (h₁ : DovetailScratchRun M input α q₁ T₀ T₁ F)
    (h₂ : ∀ α', M.Matches input α' q₁ T₁ F → DovetailCopyRun M input m α' q₂ T₁ T₂ F) :
    DovetailCopyRun M input m α q₂ T₀ T₂ F := by
  have hag := h₁.choose_spec.2.2.1
  exact (h₁.toCopyRun m).trans h₂ fun t _ ht3 i ↦ Or.inl (congrFun (hag t (by omega)) _)

/-- Appends a `DovetailScratchRun` after a `DovetailCopyRun`. -/
lemma DovetailCopyRun.trans_scratch {Q : Type} [Fintype Q] {M : TCMMachine 11 3 Q}
    {input : ℕ → Bool} {m : ℕ} {α : Ordinal.{0}} {q₁ q₂ : Q}
    {T₀ T₁ T₂ : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool}
    (h₁ : DovetailCopyRun M input m α q₁ T₀ T₁ F)
    (h₂ : ∀ α', M.Matches input α' q₁ T₁ F → DovetailScratchRun M input α' q₂ T₁ T₂ F)
    (hag₂ : ∀ (t : Fin 11), t.val < 6 → T₂ t = T₁ t) :
    DovetailCopyRun M input m α q₂ T₀ T₂ F :=
  h₁.trans (fun α' hM ↦ (h₂ α' hM).toCopyRun m)
    fun t _ ht3 i ↦ Or.inr (congrFun (hag₂ t (by omega)).symm _)

/-- Lifts a `.writeBit` instruction targeting copy `m` on track `1 ≤ t ≤ 5` into
`DovetailCopyRun`. -/
lemma DovetailCopyRun.of_writeCopy {Q : Type} [Fintype Q] {M : TCMMachine 11 3 Q}
    {input : ℕ → Bool} {m i : ℕ} {α : Ordinal.{0}} {q next : Q} {t r : Fin 11}
    (ht1 : 1 ≤ t.val) (ht5 : t.val ≤ 5) {b : Bool}
    {T : Fin 11 → ℕ → Bool} {F : Fin 3 → Bool}
    (hM : M.Matches input α q T F) (hp : M.prog q = .writeBit t r b next)
    (hr : T r = unaryTape (Nat.pair m i)) :
    DovetailCopyRun M input m α next T
      (Function.update T t (Function.update (T t) (Nat.pair m i) b)) F := by
  obtain ⟨k, hk, hM', hseg⟩ := M.step_writeBit input hM hp hr
  refine ⟨k, hk, hM', DovetailCopyAgreeExcept.of_writeCopy ht1 ht5 b T, fun β hle hlt ↦ ?_⟩
  obtain ⟨hs, hi, ho, hval, hscr⟩ := hseg β hle hlt
  refine ⟨hs, hi, ho, fun t' ht1' ht3' i' ↦ ?_, fun p _ hnc ↦ hscr p ?_⟩
  · by_cases heq : t' = t ∧ i' = i
    · rcases heq with ⟨rfl, rfl⟩
      rw [Function.update_self, Function.update_self]
      exact hval
    · have hp_ne : 4 + 11 * Nat.pair m i' + t'.val ≠ 4 + 11 * Nat.pair m i + t.val := by
        intro hc
        have hmod : t'.val = t.val := by
          have h1 : (4 + 11 * Nat.pair m i' + t'.val - 4) % 11 = t'.val := by
            rw [show 4 + 11 * Nat.pair m i' + t'.val - 4 = 11 * Nat.pair m i' + t'.val by omega,
              Nat.mul_add_mod, Nat.mod_eq_of_lt t'.isLt]
          have h2 : (4 + 11 * Nat.pair m i + t.val - 4) % 11 = t.val := by
            rw [show 4 + 11 * Nat.pair m i + t.val - 4 = 11 * Nat.pair m i + t.val by omega,
              Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
          rw [← h1, hc, h2]
        have ht_eq : t' = t := Fin.ext hmod
        have hpair : Nat.pair m i' = Nat.pair m i := by omega
        have hi_eq : i' = i := by
          have := congrArg (fun k ↦ (Nat.unpair k).2) hpair
          simpa only [Nat.unpair_pair] using this
        exact heq ⟨ht_eq, hi_eq⟩
      exact Or.inl ((hscr _ hp_ne).trans (tcmEncodedTape_track T F t' _))
  · intro heq; subst heq; exact hnc (dovetailIsCopyCell_track ht1 ht5 m i)

/-- Persistent track invariant encoding the configuration of simulated copy `m` at stage `γ`. -/
def DovetailCopyMatches {C : ℕ} (M : ITTM3 C) (x m : ℕ) (γ : Ordinal.{0})
    (T : Fin 11 → ℕ → Bool) : Prop :=
  let c := M.evalConfig (unaryTape (Nat.pair x m)) γ
  (∀ i : ℕ, T dtIn (Nat.pair m i) = c.inputTape i) ∧
  (∀ i : ℕ, T dtScr (Nat.pair m i) = c.scratchTape i) ∧
  (∀ i : ℕ, T dtOut (Nat.pair m i) = c.outputTape i) ∧
  (∀ i : ℕ, T dtHead (Nat.pair m i) = unaryTape c.head i) ∧
  (∀ i : ℕ, T dtState (Nat.pair m i) =
    match c.state with
    | .work j => decide (i = j.val)
    | _ => false)

/-- Characterization of `DovetailCopyMatches`. -/
lemma dovetailCopyMatches_iff {C : ℕ} (M : ITTM3 C) (x m : ℕ) (γ : Ordinal.{0})
    (T : Fin 11 → ℕ → Bool) :
    DovetailCopyMatches M x m γ T ↔
      let c := M.evalConfig (unaryTape (Nat.pair x m)) γ
      (∀ i : ℕ, T dtIn (Nat.pair m i) = c.inputTape i) ∧
      (∀ i : ℕ, T dtScr (Nat.pair m i) = c.scratchTape i) ∧
      (∀ i : ℕ, T dtOut (Nat.pair m i) = c.outputTape i) ∧
      (∀ i : ℕ, T dtHead (Nat.pair m i) = unaryTape c.head i) ∧
      (∀ i : ℕ, T dtState (Nat.pair m i) =
        match c.state with
        | .work j => decide (i = j.val)
        | _ => false) :=
  Iff.rfl

/-- All five scratch registers (`dtM, dtLim, dtIdx, dtA, dtB`) hold `unaryTape 0`. -/
def DovetailScratchBlank (T : Fin 11 → ℕ → Bool) : Prop :=
  T dtM = unaryTape 0 ∧ T dtLim = unaryTape 0 ∧ T dtIdx = unaryTape 0 ∧
  T dtA = unaryTape 0 ∧ T dtB = unaryTape 0

/-- Characterization of `DovetailScratchBlank`. -/
lemma dovetailScratchBlank_iff (T : Fin 11 → ℕ → Bool) :
    DovetailScratchBlank T ↔
      T dtM = unaryTape 0 ∧ T dtLim = unaryTape 0 ∧ T dtIdx = unaryTape 0 ∧
      T dtA = unaryTape 0 ∧ T dtB = unaryTape 0 :=
  Iff.rfl

/-- Flag vector during Phase-0 initialization: all three flags are `false`. -/
def DovetailInitFlags : Fin 3 → Bool := fun _ ↦ false

/-- Definitional equality for `DovetailInitFlags`. -/
lemma dovetailInitFlags_def : DovetailInitFlags = fun _ ↦ false := rfl

@[simp] lemma dovetailInitFlags_apply (j : Fin 3) : DovetailInitFlags j = false := rfl

/-- Flag vector at the start of every simulated ordinal round: only `dfInited` is `true`. -/
def DovetailReadyFlags : Fin 3 → Bool := fun j ↦ decide (j = dfInited)

/-- Definitional equality for `DovetailReadyFlags`. -/
lemma dovetailReadyFlags_def : DovetailReadyFlags = fun j ↦ decide (j = dfInited) := rfl

@[simp] lemma dovetailReadyFlags_apply (j : Fin 3) :
    DovetailReadyFlags j = decide (j = dfInited) := rfl

/-- `DovetailCopyMatches` for copy `m' ≠ m` transfers across `DovetailCopyAgreeExcept m`. -/
lemma dovetailCopyMatches_of_copyAgree {C : ℕ} {M : ITTM3 C} {x m m' : ℕ} (hne : m' ≠ m)
    {γ : Ordinal.{0}} {T₁ T₂ : Fin 11 → ℕ → Bool}
    (hag : DovetailCopyAgreeExcept m T₁ T₂) (hm : DovetailCopyMatches M x m' γ T₁) :
    DovetailCopyMatches M x m' γ T₂ := by
  have hne_pair : ∀ i : ℕ, (Nat.pair m' i).unpair.1 ≠ m := fun i ↦ by
    rw [Nat.unpair_pair]; exact hne
  refine ⟨fun i ↦ (hag.2 dtIn (by decide) (by decide) _ (hne_pair i)).symm.trans (hm.1 i),
    fun i ↦ (hag.2 dtScr (by decide) (by decide) _ (hne_pair i)).symm.trans (hm.2.1 i),
    fun i ↦ (hag.2 dtOut (by decide) (by decide) _ (hne_pair i)).symm.trans (hm.2.2.1 i),
    fun i ↦ (hag.2 dtHead (by decide) (by decide) _ (hne_pair i)).symm.trans (hm.2.2.2.1 i),
    fun i ↦ (hag.2 dtState (by decide) (by decide) _ (hne_pair i)).symm.trans (hm.2.2.2.2 i)⟩

/-- Generic $\omega$-copy loop: if from stage `α` a machine satisfies invariant `P 0 T₀` and for
each copy `m` advances via `DovetailCopyRun` from `P m T` to some `T'` with `P (m + 1) T'`, then
there exist intermediate track states `Ts` (`Ts 0 = T₀`, `∀ m, P m (Ts m)`) and a limit track
configuration `T_lim` such that on `[α, α + ω)` the machine never halts, preserves flags and `dtX`,
keeps every copy-`m` tape cell (`1 ≤ t ≤ 3`) within `{T₀ t (Nat.pair m i), Ts (m + 1) t (Nat.pair m
i)}`, and at `α + ω` reaches `ITTMState.limit` at head $0$ with every persistent copy-`m` track
(`1 ≤ t ≤ 5`) equal to `Ts (m + 1)`. -/
theorem dovetail_omegaCopyLoop {Q : Type} [Fintype Q] (N : TCMMachine 11 3 Q) (input : ℕ → Bool)
    (α : Ordinal.{0}) (q : Q) (F : Fin 3 → Bool)
    (P : ℕ → (Fin 11 → ℕ → Bool) → Prop) (T₀ : Fin 11 → ℕ → Bool)
    (hM₀ : N.Matches input α q T₀ F) (hP₀ : P 0 T₀)
    (hstep : ∀ m α' T, N.Matches input α' q T F → P m T →
      ∃ T', DovetailCopyRun N input m α' q T T' F ∧ P (m + 1) T') :
    ∃ (Ts : ℕ → Fin 11 → ℕ → Bool) (T_lim : Fin 11 → ℕ → Bool),
      Ts 0 = T₀ ∧
      (∀ m : ℕ, P m (Ts m)) ∧
      (∀ β, α ≤ β → β < α + Ordinal.omega0 →
        (N.toITTM3.evalConfig input β).state ≠ .halt ∧
        (N.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
        (N.toITTM3.evalConfig input β).outputTape = unaryTape 0 ∧
        (N.toITTM3.evalConfig input β).scratchTape 0 = false ∧
        (∀ j : Fin 3, (N.toITTM3.evalConfig input β).scratchTape (1 + j.val) = F j) ∧
        (∀ i : ℕ, (N.toITTM3.evalConfig input β).scratchTape (4 + 11 * i) = T₀ dtX i) ∧
        (∀ (t : Fin 11), 1 ≤ t.val → t.val ≤ 3 → ∀ m i : ℕ,
          let p := 4 + 11 * Nat.pair m i + t.val
          (N.toITTM3.evalConfig input β).scratchTape p = T₀ t (Nat.pair m i) ∨
          (N.toITTM3.evalConfig input β).scratchTape p = Ts (m + 1) t (Nat.pair m i))) ∧
      N.toITTM3.evalConfig input (α + Ordinal.omega0) =
        ⟨.limit, 0, tcmWallTape, tcmEncodedTape T_lim F, unaryTape 0⟩ ∧
      T_lim dtX = T₀ dtX ∧
      ∀ (t : Fin 11), 1 ≤ t.val → t.val ≤ 5 → ∀ m i : ℕ,
        T_lim t (Nat.pair m i) = Ts (m + 1) t (Nat.pair m i) := by
  classical
  let stepEx : ∀ m (s : ℕ) (T : Fin 11 → ℕ → Bool),
      N.Matches input (α + (s : Ordinal.{0})) q T F ∧ P m T →
      ∃ (k : ℕ) (T' : Fin 11 → ℕ → Bool),
        0 < k ∧
        (N.Matches input (α + ((s + k : ℕ) : Ordinal.{0})) q T' F ∧ P (m + 1) T') ∧
        DovetailCopyAgreeExcept m T T' ∧
        ∀ β, α + (s : Ordinal.{0}) ≤ β → β < α + ((s + k : ℕ) : Ordinal.{0}) →
          DovetailCopySeg N input m T T' F β := by
    rintro m s T ⟨hMs, hPs⟩
    obtain ⟨T', ⟨k, hk, hMk, hag, hseg⟩, hP'⟩ := hstep m _ T hMs hPs
    have hadd : α + (s : Ordinal.{0}) + (k : Ordinal.{0}) =
        α + ((s + k : ℕ) : Ordinal.{0}) := by rw [add_assoc, ← Nat.cast_add]
    rw [hadd] at hMk
    exact ⟨k, T', hk, ⟨hMk, hP'⟩, hag, fun β hle hlt ↦ hseg β hle (by rwa [hadd])⟩
  have hM₀_z : N.Matches input (α + ((0 : ℕ) : Ordinal.{0})) q T₀ F := by
    rw [Nat.cast_zero, add_zero]; exact hM₀
  let pack : ∀ m : ℕ, PSigma fun s : ℕ ↦ PSigma fun T : Fin 11 → ℕ → Bool ↦
      N.Matches input (α + (s : Ordinal.{0})) q T F ∧ P m T :=
    Nat.rec ⟨0, T₀, hM₀_z, hP₀⟩ fun m ih ↦
      let hex := stepEx m ih.1 ih.2.1 ih.2.2
      let hspec := Classical.choose_spec hex
      ⟨ih.1 + Classical.choose hex, Classical.choose hspec, (Classical.choose_spec hspec).2.1⟩
  let seq : ℕ → ℕ := fun m ↦ (pack m).1
  let Ts : ℕ → Fin 11 → ℕ → Bool := fun m ↦ (pack m).2.1
  have hstep' : ∀ m : ℕ, seq m < seq (m + 1) ∧
      DovetailCopyAgreeExcept m (Ts m) (Ts (m + 1)) ∧
      (∀ β, α + (seq m : Ordinal.{0}) ≤ β → β < α + (seq (m + 1) : Ordinal.{0}) →
        DovetailCopySeg N input m (Ts m) (Ts (m + 1)) F β) := fun m ↦ by
    let hex := stepEx m (pack m).1 (pack m).2.1 (pack m).2.2
    let hT' := Classical.choose_spec (Classical.choose_spec hex)
    have hpos : 0 < Classical.choose hex := hT'.1
    exact ⟨by change (pack m).1 < (pack m).1 + Classical.choose hex; omega, hT'.2.2.1, hT'.2.2.2⟩
  have hloc := omegaLoop_locate seq rfl (fun m ↦ (hstep' m).1)
  have hdtX : ∀ r : ℕ, Ts r dtX = T₀ dtX := fun r ↦ by
    induction r with
    | zero => rfl
    | succ r ih => exact (hstep' r).2.1.1.symm.trans ih
  have hpre0 : ∀ r m : ℕ, r ≤ m → ∀ (t : Fin 11), 1 ≤ t.val → t.val ≤ 5 → ∀ i : ℕ,
      Ts r t (Nat.pair m i) = T₀ t (Nat.pair m i) := fun r ↦ by
    induction r with
    | zero => intros; rfl
    | succ r ih =>
      intro m hrm t ht1 ht5 i
      exact ((hstep' r).2.1.2 t ht1 ht5 _ (by rw [Nat.unpair_pair]; omega)).symm.trans
        (ih m (by omega) t ht1 ht5 i)
  have hpres : ∀ m d : ℕ, ∀ (t : Fin 11), 1 ≤ t.val → t.val ≤ 5 → ∀ i : ℕ,
      Ts (m + 1 + d) t (Nat.pair m i) = Ts (m + 1) t (Nat.pair m i) := fun m d t ht1 ht5 i ↦ by
    induction d with
    | zero => rfl
    | succ d ih =>
      exact ((hstep' (m + 1 + d)).2.1.2 t ht1 ht5 _ (by rw [Nat.unpair_pair]; omega)).symm.trans ih
  have hmono_seq : ∀ a d : ℕ, seq a ≤ seq (a + d) := fun a d ↦ by
    induction d with
    | zero => simp
    | succ d ih => exact ih.trans (hstep' (a + d)).1.le
  have hnat : ∀ {β : Ordinal.{0}}, α ≤ β → β < α + Ordinal.omega0 →
      ∃ k : ℕ, β = α + (k : Ordinal.{0}) := fun hle hlt ↦
    let ⟨k, hk⟩ := Ordinal.lt_omega0.1 ((Ordinal.sub_lt_of_le hle).mpr hlt)
    ⟨k, by rw [← hk, Ordinal.add_sub_cancel_of_le hle]⟩
  have hpost : ∀ β, α ≤ β → β < α + Ordinal.omega0 →
      ∀ (t : Fin 11), 1 ≤ t.val → t.val ≤ 5 → ∀ m i : ℕ,
        α + (seq (m + 1) : Ordinal.{0}) ≤ β →
        (N.toITTM3.evalConfig input β).scratchTape (4 + 11 * Nat.pair m i + t.val) =
          Ts (m + 1) t (Nat.pair m i) := by
    intro β hle hlt t ht1 ht5 m i hmβ
    obtain ⟨k, rfl⟩ := hnat hle hlt
    obtain ⟨r, hr1, hr2⟩ := hloc.2 k
    obtain ⟨_, _, _, _, hscr⟩ := (hstep' r).2.2 (α + (k : Ordinal.{0}))
      ((add_le_add_iff_left α).mpr (Nat.cast_le.mpr hr1))
      ((add_lt_add_iff_left α).mpr (Nat.cast_lt.mpr hr2))
    have hsk : seq (m + 1) ≤ k := Nat.cast_le.mp ((add_le_add_iff_left α).mp hmβ)
    have hmr : m + 1 ≤ r := by
      by_contra! hlt_rm
      have hm_le := hmono_seq (r + 1) (m - r)
      rw [show r + 1 + (m - r) = m + 1 by omega] at hm_le; omega
    rw [hscr _ (not_dovetailIsScratchCell_track (by omega) _)
        (not_dovetailIsCopyCell_of_ne (by omega) (dovetailIsCopyCell_track ht1 ht5 m i)),
      tcmEncodedTape_track]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmr
    exact hpres m d t ht1 ht5 i
  have hseg : ∀ β, α ≤ β → β < α + Ordinal.omega0 →
      (N.toITTM3.evalConfig input β).state ≠ .halt ∧
      (N.toITTM3.evalConfig input β).inputTape = tcmWallTape ∧
      (N.toITTM3.evalConfig input β).outputTape = unaryTape 0 ∧
      (N.toITTM3.evalConfig input β).scratchTape 0 = false ∧
      (∀ j : Fin 3, (N.toITTM3.evalConfig input β).scratchTape (1 + j.val) = F j) ∧
      (∀ i : ℕ, (N.toITTM3.evalConfig input β).scratchTape (4 + 11 * i) = T₀ dtX i) ∧
      (∀ (t : Fin 11), 1 ≤ t.val → t.val ≤ 3 → ∀ m i : ℕ,
        let p := 4 + 11 * Nat.pair m i + t.val
        (N.toITTM3.evalConfig input β).scratchTape p = T₀ t (Nat.pair m i) ∨
        (N.toITTM3.evalConfig input β).scratchTape p = Ts (m + 1) t (Nat.pair m i)) := by
    intro β hle hlt
    obtain ⟨k, rfl⟩ := hnat hle hlt
    obtain ⟨r, hr1, hr2⟩ := hloc.2 k
    obtain ⟨hs, hi, ho, hval, hscr⟩ := (hstep' r).2.2 (α + (k : Ordinal.{0}))
      ((add_le_add_iff_left α).mpr (Nat.cast_le.mpr hr1))
      ((add_lt_add_iff_left α).mpr (Nat.cast_lt.mpr hr2))
    refine ⟨hs, hi, ho,
      by rw [hscr 0 not_dovetailIsScratchCell_zero (not_dovetailIsCopyCell_zero r),
        tcmEncodedTape_zero],
      fun j ↦ by rw [hscr (1 + j.val) (not_dovetailIsScratchCell_flag j)
        (not_dovetailIsCopyCell_flag r j), tcmEncodedTape_flag],
      fun i ↦ by
        have h0x : 4 + 11 * i = 4 + 11 * i + dtX.val := (Nat.add_zero _).symm
        rw [hscr (4 + 11 * i) (by rw [h0x]; exact not_dovetailIsScratchCell_track (by decide) i)
          (not_dovetailIsCopyCell_dtX r i), h0x, tcmEncodedTape_track, hdtX r],
      fun t ht1 ht3 m i ↦ ?_⟩
    rcases lt_trichotomy r m with hrm | rfl | hmr
    · refine Or.inl ?_
      rw [hscr _ (not_dovetailIsScratchCell_track (by omega) _) (not_dovetailIsCopyCell_of_ne
        (by omega) (dovetailIsCopyCell_track ht1 (by omega) m i)), tcmEncodedTape_track]
      exact hpre0 r m hrm.le t ht1 (by omega) i
    · rcases hval t ht1 ht3 i with hv | hv
      · exact Or.inl (hv.trans (hpre0 r r le_rfl t ht1 (by omega) i))
      · exact Or.inr hv
    · refine Or.inr ?_
      rw [hscr _ (not_dovetailIsScratchCell_track (by omega) _) (not_dovetailIsCopyCell_of_ne
        (by omega) (dovetailIsCopyCell_track ht1 (by omega) m i)), tcmEncodedTape_track]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ r by omega)
      exact hpres m d t ht1 (by omega) i
  have hlt_om : α < α + Ordinal.omega0 := lt_add_of_pos_right α Ordinal.omega0_pos
  have hL : Order.IsSuccLimit (α + Ordinal.omega0) :=
    Ordinal.isSuccLimit_add α Ordinal.isSuccLimit_omega0
  let scrL := (N.toITTM3.evalConfig input (α + Ordinal.omega0)).scratchTape
  have hscrEv := fun p b (h : ∃ γ < α + Ordinal.omega0, ∀ β, γ ≤ β → β < α + Ordinal.omega0 →
      (N.toITTM3.evalConfig input β).scratchTape p = b) ↦
    N.toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq input hL p h
  let T_lim : Fin 11 → ℕ → Bool := fun t i ↦ scrL (4 + 11 * i + t.val)
  have hdtX_val : dtX.val = 0 := rfl
  refine ⟨Ts, T_lim, rfl, fun m ↦ (pack m).2.2.2, hseg,
    ITTM3Config.ext (N.toITTM3.evalConfig_state_of_isSuccLimit input hL)
      (N.toITTM3.evalConfig_head_of_isSuccLimit input hL)
      (funext fun p ↦ N.toITTM3.evalConfig_inputTape_of_isSuccLimit_of_eventually_eq input hL p
        ⟨α, hlt_om, fun β hle hlt ↦ congrFun (hseg β hle hlt).2.1 p⟩)
      (by
        rw [← funext fun j : Fin 3 ↦ hscrEv (1 + j.val) (F j)
          ⟨α, hlt_om, fun β hle hlt ↦ (hseg β hle hlt).2.2.2.2.1 j⟩]
        exact tcmEncodedTape_of_zero_false (hscrEv 0 false
          ⟨α, hlt_om, fun β hle hlt ↦ (hseg β hle hlt).2.2.2.1⟩))
      (funext fun p ↦ N.toITTM3.evalConfig_outputTape_of_isSuccLimit_of_eventually_eq input hL p
        ⟨α, hlt_om, fun β hle hlt ↦ congrFun (hseg β hle hlt).2.2.1 p⟩),
    funext fun i ↦ by
      dsimp only [T_lim]; rw [hdtX_val, Nat.add_zero]
      exact hscrEv (4 + 11 * i) (T₀ dtX i)
        ⟨α, hlt_om, fun β hle hlt ↦ (hseg β hle hlt).2.2.2.2.2.1 i⟩,
    fun t ht1 ht5 m i ↦ hscrEv _ (Ts (m + 1) t (Nat.pair m i))
      ⟨α + (seq (m + 1) : Ordinal.{0}), (add_lt_add_iff_left α).mpr (Ordinal.natCast_lt_omega0 _),
        fun β hle hlt ↦ hpost β (le_self_add.trans hle) hlt t ht1 ht5 m i hle⟩⟩

end TrackInvariantsAndCopyRun

section InitPhase

private def InitInv {C : ℕ} (M : ITTM3 C) (x m : ℕ) (T : Fin 11 → ℕ → Bool) : Prop :=
  T dtX = unaryTape x ∧
  (∀ m' < m, DovetailCopyMatches M x m' 0 T) ∧
  (∀ (t : Fin 11), 1 ≤ t.val → t.val ≤ 5 → ∀ p : ℕ, m ≤ p.unpair.1 → T t p = false) ∧
  T dtM = unaryTape m ∧ T dtLim = unaryTape 0 ∧ T dtIdx = unaryTape 0 ∧
  T dtA = unaryTape 0 ∧ T dtB = unaryTape 0

private lemma run_initTapeLoop {C : ℕ} (M : ITTM3 C) (x m : ℕ) (hinit : M.initState ≠ .halt) :
    ∀ (u : ℕ) {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool},
      (dovetailSearchTCM M).Matches (unaryTape x) α .initTapeDec T DovetailInitFlags →
      T dtM = unaryTape m → T dtLim = unaryTape u → T dtIdx = unaryTape 0 →
      T dtA = unaryTape 0 → T dtB = unaryTape 0 →
      DovetailCopyRun (dovetailSearchTCM M) (unaryTape x) m α
        (match M.initState with
          | .work j => dovetailGotoLoadAndPair j .initWriteState
          | _ => .initNextM)
        T
        (Function.update (Function.update T dtLim (unaryTape 0)) dtIn
          (fun p ↦ if p.unpair.1 = m ∧ p.unpair.2 < u then true else T dtIn p)) DovetailInitFlags
  | 0, α, T, hM, _, hLim, _, _, _ => by
    have h1 := (DovetailScratchRun.of_dec_zero hM (by rfl) (by rw [hLim]; rfl)).toCopyRun m
    have heq : Function.update (Function.update T dtLim (unaryTape 0)) dtIn
        (fun p ↦ if p.unpair.1 = m ∧ p.unpair.2 < 0 then true else T dtIn p) = T := by
      ext t p
      by_cases ht1 : t = dtIn
      · subst ht1; simp
      · by_cases ht2 : t = dtLim
        · subst ht2; simp [ht1, hLim]
        · simp [ht1, ht2]
    rwa [heq]
  | u + 1, α, T, hM, hm, hLim, hIdx, hA, hB => by
    let T_a := Function.update (Function.update T dtLim (unaryTape u)) dtIdx
      (unaryTape (Nat.pair m u))
    have h12 : DovetailScratchRun (dovetailSearchTCM M) (unaryTape x) α .initWriteIn T T_a
        DovetailInitFlags := by
      refine (DovetailScratchRun.of_dec_pos (r := dtLim) (by decide) hM (by rfl) hLim).trans
        fun _ hM₁ ↦ ?_
      exact dovetail_run_pairSub M (unaryTape x) .initWriteIn hM₁
        (by change Function.update T dtLim _ dtM = _; rw [Function.update_of_ne (by decide), hm])
        (Function.update_self _ _ _)
        (by rw [Function.update_of_ne (by decide), hIdx])
        (by rw [Function.update_of_ne (by decide), hA])
        (by rw [Function.update_of_ne (by decide), hB])
    refine DovetailCopyRun.trans_left h12 fun _ hM₂ ↦ ?_
    have h3 := DovetailCopyRun.of_writeCopy (t := dtIn) (r := dtIdx) (m := m) (i := u)
      (by decide) (by decide) hM₂ (by rfl) (Function.update_self _ _ _)
    have h34 := h3.trans_scratch
      (fun _ hM₃ ↦ dovetail_run_clear (dovetailSearchTCM M) (unaryTape x) (r := dtIdx)
        (by decide) (by rfl) (Nat.pair m u) hM₃
        (by rw [Function.update_of_ne (by decide)]; exact Function.update_self _ _ _))
      (fun t ht ↦ Function.update_of_ne (dovetail_track_ne_of_lt (by change t.val < 8; omega)) _ _)
    refine h34.trans (fun _ hM₄ ↦ ?_) (fun t ht1 ht3 i ↦ ?_)
    · have h4ne : ∀ r : Fin 11, r ≠ dtIdx → r ≠ dtIn → r ≠ dtLim →
          Function.update (Function.update T_a dtIn (Function.update (T_a dtIn) (Nat.pair m u)
            true)) dtIdx (unaryTape 0) r = T r := fun r hI hIn hL ↦ by simp [T_a, hI, hIn, hL]
      have h5 := run_initTapeLoop M x m hinit u hM₄
        (by rw [h4ne dtM (by decide) (by decide) (by decide), hm])
        (by simp [T_a, show dtLim ≠ dtIdx by decide, show dtLim ≠ dtIn by decide])
        (Function.update_self _ _ _)
        (by rw [h4ne dtA (by decide) (by decide) (by decide), hA])
        (by rw [h4ne dtB (by decide) (by decide) (by decide), hB])
      have heq : Function.update (Function.update (Function.update (Function.update T_a dtIn
          (Function.update (T_a dtIn) (Nat.pair m u) true)) dtIdx (unaryTape 0)) dtLim
          (unaryTape 0)) dtIn (fun p ↦ if p.unpair.1 = m ∧ p.unpair.2 < u then true else
            (Function.update (Function.update T_a dtIn
              (Function.update (T_a dtIn) (Nat.pair m u) true)) dtIdx (unaryTape 0)) dtIn p) =
          Function.update (Function.update T dtLim (unaryTape 0)) dtIn
            (fun p ↦ if p.unpair.1 = m ∧ p.unpair.2 < u + 1 then true else T dtIn p) := by
        ext t p; by_cases ht1 : t = dtIn
        · subst ht1
          simp only [T_a, Function.update_self,
            Function.update_of_ne (show dtIn ≠ dtIdx by decide),
            Function.update_of_ne (show dtIn ≠ dtLim by decide)]
          by_cases hp : p = Nat.pair m u
          · subst hp; simp [Nat.unpair_pair]
          · rw [Function.update_of_ne hp]
            by_cases hm1 : p.unpair.1 = m
            · by_cases hlt : p.unpair.2 < u
              · simp [hm1, hlt, Nat.lt_succ_of_lt hlt]
              · have hpu : p.unpair.2 ≠ u := fun hu ↦ hp (by rw [← hm1, ← hu, Nat.pair_unpair])
                simp [hm1, hlt, show ¬ p.unpair.2 < u + 1 by omega]
            · simp [hm1]
        · by_cases ht2 : t = dtLim
          · subst ht2; simp [T_a, ht1]
          · by_cases ht3 : t = dtIdx
            · subst ht3; simp [T_a, ht1, ht2, hIdx]
            · simp [T_a, ht1, ht2, ht3]
      rwa [heq] at h5
    · have ht_neI : t ≠ dtIdx := dovetail_track_ne_of_lt (by change t.val < 8; omega)
      have ht_neL : t ≠ dtLim := dovetail_track_ne_of_lt (by change t.val < 7; omega)
      rw [Function.update_of_ne ht_neI]
      rcases eq_or_ne t dtIn with rfl | ht_neIn
      · rw [Function.update_self, Function.update_self]
        by_cases hi : i = u
        · subst hi; simp [Nat.unpair_pair]
        · rw [Function.update_of_ne (fun h ↦ hi (by
            have := congrArg (fun k ↦ (Nat.unpair k).2) h
            simpa only [Nat.unpair_pair] using this))]
          simp [T_a, ht_neI, ht_neL]
      · simp [T_a, ht_neIn, ht_neI, ht_neL]

private lemma run_initOneCopy {C : ℕ} (M : ITTM3 C) (x m : ℕ) (hinit : M.initState ≠ .halt)
    {α : Ordinal.{0}} {T : Fin 11 → ℕ → Bool}
    (hM : (dovetailSearchTCM M).Matches (unaryTape x) α (.pair .initMoveLim (.loadA false))
      T DovetailInitFlags)
    (hinv : InitInv M x m T) :
    ∃ T', DovetailCopyRun (dovetailSearchTCM M) (unaryTape x) m α
      (.pair .initMoveLim (.loadA false)) T T' DovetailInitFlags ∧ InitInv M x (m + 1) T' := by
  rcases hinv with ⟨hX, hprev, hblank, hM_tr, hLim, hIdx, hA, hB⟩
  have h1 := dovetail_run_pairSub M (unaryTape x) .initMoveLim hM hX hM_tr hIdx hA hB
  have hret1 : dovetailPairRetState (C := C) .initMoveLim = .initMoveDec := rfl
  rw [hret1] at h1
  let T₁ := Function.update T dtIn
    (fun p ↦ if p.unpair.1 = m ∧ p.unpair.2 < Nat.pair x m then true else T dtIn p)
  have hstep2 : DovetailCopyRun (dovetailSearchTCM M) (unaryTape x) m α
      (match M.initState with
        | .work j => dovetailGotoLoadAndPair j .initWriteState
        | _ => .initNextM)
      T T₁ DovetailInitFlags := by
    have h1m : DovetailScratchRun (dovetailSearchTCM M) (unaryTape x) α .initTapeDec T
        (Function.update T dtLim (unaryTape (Nat.pair x m))) DovetailInitFlags := by
      refine h1.trans fun _ hM₁ ↦ ?_
      have hm2 := dovetail_run_move (dovetailSearchTCM M) (unaryTape x) (src := dtIdx)
        (dst := dtLim) (by decide) (by decide) (by decide) (by rfl) (by rfl) (Nat.pair x m) 0 hM₁
        (Function.update_self _ _ _) (by rw [Function.update_of_ne (by decide), hLim])
      have hsimp1 : Function.update (Function.update (Function.update T dtIdx
          (unaryTape (Nat.pair x m))) dtIdx (unaryTape 0)) dtLim (unaryTape (0 + Nat.pair x m)) =
          Function.update T dtLim (unaryTape (Nat.pair x m)) := by
        rw [Nat.zero_add, Function.update_idem, ← hIdx, Function.update_eq_self]
      rwa [hsimp1] at hm2
    refine DovetailCopyRun.trans_left h1m fun _ hM₂ ↦ ?_
    have ht := run_initTapeLoop M x m hinit (Nat.pair x m) hM₂
      (by rw [Function.update_of_ne (by decide), hM_tr]) (Function.update_self _ _ _)
      (by rw [Function.update_of_ne (by decide), hIdx])
      (by rw [Function.update_of_ne (by decide), hA])
      (by rw [Function.update_of_ne (by decide), hB])
    have hsimp2 : Function.update (Function.update (Function.update T dtLim
        (unaryTape (Nat.pair x m))) dtLim (unaryTape 0)) dtIn
        (fun p ↦ if p.unpair.1 = m ∧ p.unpair.2 < Nat.pair x m then true else
          Function.update T dtLim (unaryTape (Nat.pair x m)) dtIn p) = T₁ := by
      have hfn : Function.update T dtLim (unaryTape (Nat.pair x m)) dtIn = T dtIn :=
        Function.update_of_ne (by decide) _ _
      rw [hfn, Function.update_idem, ← hLim, Function.update_eq_self]
    rwa [hsimp2] at ht
  have hT1_M : T₁ dtM = unaryTape m := by simp [T₁, show dtM ≠ dtIn by decide, hM_tr]
  have hT1_L : T₁ dtLim = unaryTape 0 := by simp [T₁, show dtLim ≠ dtIn by decide, hLim]
  have hT1_I : T₁ dtIdx = unaryTape 0 := by simp [T₁, show dtIdx ≠ dtIn by decide, hIdx]
  have hT1_A : T₁ dtA = unaryTape 0 := by simp [T₁, show dtA ≠ dtIn by decide, hA]
  have hT1_B : T₁ dtB = unaryTape 0 := by simp [T₁, show dtB ≠ dtIn by decide, hB]
  have hT1_in : ∀ i : ℕ, T₁ dtIn (Nat.pair m i) =
      (M.evalConfig (unaryTape (Nat.pair x m)) 0).inputTape i := fun i ↦ by
    dsimp only [T₁]; rw [Function.update_self]
    simp only [Nat.unpair_pair, true_and, M.evalConfig_zero, M.initConfig_inputTape,
      unaryTape_apply]
    by_cases hi : i < Nat.pair x m
    · simp [hi]
    · simp only [hi, ↓reduceIte, decide_false]
      exact hblank dtIn (by decide) (by decide) (Nat.pair m i) (by rw [Nat.unpair_pair])
  have hT1_other : ∀ (t : Fin 11), t ≠ dtIn → 1 ≤ t.val → t.val ≤ 5 →
      ∀ p : ℕ, m ≤ p.unpair.1 → T₁ t p = false := fun t hne ht1 ht5 p hp ↦ by
    dsimp only [T₁]; rw [Function.update_of_ne hne]; exact hblank t ht1 ht5 p hp
  have hbase : ∀ (U : Fin 11 → ℕ → Bool),
      (∀ t : Fin 11, 1 ≤ t.val → t.val ≤ 4 → U t = T₁ t) →
      (∀ i : ℕ, U dtState (Nat.pair m i) = match M.initState with
        | .work j => decide (i = j.val) | _ => false) →
      DovetailCopyMatches M x m 0 U := fun U hU4 hUst ↦
    ⟨fun i ↦ by rw [hU4 dtIn (by decide) (by decide)]; exact hT1_in i,
      fun i ↦ by
        rw [hU4 dtScr (by decide) (by decide), M.evalConfig_zero, M.initConfig_scratchTape,
          unaryTape_zero]
        exact hT1_other dtScr (by decide) (by decide) (by decide) _ (by rw [Nat.unpair_pair]),
      fun i ↦ by
        rw [hU4 dtOut (by decide) (by decide), M.evalConfig_zero, M.initConfig_outputTape,
          unaryTape_zero]
        exact hT1_other dtOut (by decide) (by decide) (by decide) _ (by rw [Nat.unpair_pair]),
      fun i ↦ by
        rw [hU4 dtHead (by decide) (by decide), M.evalConfig_zero, M.initConfig_head,
          unaryTape_zero]
        exact hT1_other dtHead (by decide) (by decide) (by decide) _ (by rw [Nat.unpair_pair]),
      fun i ↦ by rw [M.evalConfig_zero, M.initConfig_state]; exact hUst i⟩
  cases hs : M.initState with
  | halt => exact absurd hs hinit
  | limit =>
    rw [hs] at hstep2
    have hfin : DovetailCopyRun (dovetailSearchTCM M) (unaryTape x) m α
        (.pair .initMoveLim (.loadA false)) T
        (Function.update T₁ dtM (unaryTape (m + 1))) DovetailInitFlags :=
      hstep2.trans_scratch (fun _ hM₃ ↦ DovetailScratchRun.of_inc (by decide) hM₃ (by rfl) hT1_M)
        (fun t ht ↦ Function.update_of_ne
          (dovetail_track_ne_of_lt (by change t.val < 6; omega)) _ _)
    have hag := hfin.agree
    refine ⟨_, hfin, hag.1.symm.trans hX, fun m' hm' ↦ ?_, fun t ht1 ht5 p hp ↦ ?_,
      Function.update_self _ _ _,
      by rw [Function.update_of_ne (by decide), hT1_L],
      by rw [Function.update_of_ne (by decide), hT1_I],
      by rw [Function.update_of_ne (by decide), hT1_A],
      by rw [Function.update_of_ne (by decide), hT1_B]⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | rfl
      · exact dovetailCopyMatches_of_copyAgree (by omega) hag (hprev m' hlt)
      · exact hbase _
          (fun t _ ht4 ↦ Function.update_of_ne
            (dovetail_track_ne_of_lt (by change t.val < 6; omega)) _ _)
          (fun i ↦ by
            rw [Function.update_of_ne (by decide), hs]
            exact hT1_other dtState (by decide) (by decide) (by decide) _ (by rw [Nat.unpair_pair]))
    · rw [Function.update_of_ne (dovetail_track_ne_of_lt (by change t.val < 6; omega))]
      rcases eq_or_ne t dtIn with rfl | hne
      · dsimp only [T₁]; rw [Function.update_self]
        simp only [show p.unpair.1 ≠ m by omega, false_and, ↓reduceIte]
        exact hblank dtIn ht1 ht5 p (by omega)
      · exact hT1_other t hne ht1 ht5 p (by omega)
  | work j =>
    rw [hs] at hstep2
    let T₂ := Function.update (Function.update T₁ dtState
      (Function.update (T₁ dtState) (Nat.pair m j.val) true)) dtM (unaryTape (m + 1))
    let T_b := Function.update (Function.update T₁ dtLim (unaryTape j.val)) dtIdx
      (unaryTape (Nat.pair m j.val))
    let T_c := Function.update T_b dtState (Function.update (T_b dtState) (Nat.pair m j.val) true)
    have hfin : DovetailCopyRun (dovetailSearchTCM M) (unaryTape x) m α
        (.pair .initMoveLim (.loadA false)) T T₂ DovetailInitFlags := by
      have h23 := hstep2.trans_scratch
        (fun _ hM₃ ↦ dovetail_run_gotoLoadAndPair M (unaryTape x) j .initWriteState rfl hM₃
          hT1_M hT1_L hT1_I hT1_A hT1_B)
        (fun t ht ↦ by
          rw [Function.update_of_ne (dovetail_track_ne_of_lt (by change t.val < 8; omega)),
            Function.update_of_ne (dovetail_track_ne_of_lt (by change t.val < 7; omega))])
      have h234 := h23.trans
        (fun _ hM₄ ↦ DovetailCopyRun.of_writeCopy (t := dtState) (r := dtIdx) (m := m) (i := j.val)
          (by decide) (by decide) hM₄ (by rfl) (Function.update_self _ _ _))
        (fun t _ ht3 i ↦ Or.inr (by
          symm
          rw [Function.update_of_ne (dovetail_track_ne_of_lt (by change t.val < 5; omega))]))
      have htail := h234.trans_scratch
        (q₂ := .pair .initMoveLim (.loadA false))
        (T₂ := Function.update (Function.update (Function.update T_c dtIdx (unaryTape 0))
          dtLim (unaryTape 0)) dtM (unaryTape (m + 1)))
        (fun _ hM₅ ↦ by
          have hci := dovetail_run_clear (dovetailSearchTCM M) (unaryTape x) (r := dtIdx)
            (by decide) (by rfl) (Nat.pair m j.val) hM₅
            (by rw [Function.update_of_ne (by decide), Function.update_self])
          refine hci.trans fun _ hM₆ ↦ ?_
          have hcl := dovetail_run_clear (dovetailSearchTCM M) (unaryTape x) (r := dtLim)
            (by decide) (by rfl) j.val hM₆ (by rw [Function.update_of_ne (by decide),
              Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              Function.update_self])
          refine hcl.trans fun _ hM₇ ↦ ?_
          exact DovetailScratchRun.of_inc (r := dtM) (by decide) hM₇ (by rfl)
            (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              Function.update_of_ne (by decide), Function.update_of_ne (by decide),
              Function.update_of_ne (by decide), hT1_M]))
        (fun t ht ↦ by
          rw [Function.update_of_ne (dovetail_track_ne_of_lt (by change t.val < 6; omega)),
            Function.update_of_ne (dovetail_track_ne_of_lt (by change t.val < 7; omega)),
            Function.update_of_ne (dovetail_track_ne_of_lt (by change t.val < 8; omega))])
      have heq : Function.update (Function.update (Function.update T_c dtIdx (unaryTape 0))
          dtLim (unaryTape 0)) dtM (unaryTape (m + 1)) = T₂ := by
        ext t p; by_cases htM : t = dtM
        · subst htM; simp [T₂]
        · by_cases htS : t = dtState
          · subst htS
            simp [T_c, T_b, T₂, htM, show dtState ≠ dtLim by decide,
              show dtState ≠ dtIdx by decide]
          · by_cases htL : t = dtLim
            · subst htL; simp [T_c, T_b, T₂, htM, htS, hT1_L]
            · by_cases htI : t = dtIdx
              · subst htI; simp [T_c, T_b, T₂, htM, htS, htL, hT1_I]
              · simp [T_c, T_b, T₂, htM, htS, htL, htI]
      rwa [heq] at htail
    have hag := hfin.agree
    refine ⟨T₂, hfin, hag.1.symm.trans hX, fun m' hm' ↦ ?_, fun t ht1 ht5 p hp ↦ ?_,
      Function.update_self _ _ _,
      by simp [T₂, show dtLim ≠ dtM by decide, show dtLim ≠ dtState by decide, hT1_L],
      by simp [T₂, show dtIdx ≠ dtM by decide, show dtIdx ≠ dtState by decide, hT1_I],
      by simp [T₂, show dtA ≠ dtM by decide, show dtA ≠ dtState by decide, hT1_A],
      by simp [T₂, show dtB ≠ dtM by decide, show dtB ≠ dtState by decide, hT1_B]⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | rfl
      · exact dovetailCopyMatches_of_copyAgree (by omega) hag (hprev m' hlt)
      · refine hbase _ (fun t _ ht4 ↦ by
          dsimp only [T₂]
          rw [Function.update_of_ne (dovetail_track_ne_of_lt (by change t.val < 6; omega)),
            Function.update_of_ne (dovetail_track_ne_of_lt (by change t.val < 5; omega))])
          (fun i ↦ ?_)
        dsimp only [T₂]; rw [Function.update_of_ne (by decide), Function.update_self, hs]
        dsimp only
        by_cases hij : i = j.val
        · subst hij; simp
        · rw [Function.update_of_ne (fun h ↦ hij (by
            have hp2 := congrArg (fun k ↦ (Nat.unpair k).2) h
            simpa only [Nat.unpair_pair] using hp2)), decide_eq_false hij]
          exact hT1_other dtState (by decide) (by decide) (by decide) _ (by rw [Nat.unpair_pair])
    · dsimp only [T₂]
      rw [Function.update_of_ne (dovetail_track_ne_of_lt (by change t.val < 6; omega))]
      rcases eq_or_ne t dtState with rfl | htS
      · rw [Function.update_self, Function.update_of_ne (fun h ↦ by
          subst h; rw [Nat.unpair_pair] at hp; omega)]
        exact hT1_other dtState (by decide) ht1 ht5 p (by omega)
      · rw [Function.update_of_ne htS]
        rcases eq_or_ne t dtIn with rfl | htI
        · dsimp only [T₁]; rw [Function.update_self]
          simp only [show p.unpair.1 ≠ m by omega, false_and, ↓reduceIte]
          exact hblank dtIn ht1 ht5 p (by omega)
        · exact hT1_other t htI ht1 ht5 p (by omega)

/-- Phase-0 initialization theorem (`[0, ω + ω + d₀)`): when `M.initState ≠ .halt`,
`dovetailSearchTCM M` initializes every simulated copy `m` on `[0, ω)`, sets `dfInited := true`
and wipes scratch tracks `6..10` on `[ω, ω + ω)`, and enters `dovetailRoundEntry C` at
`ω + ω + d₀` with `DovetailCopyMatches M x m 0` for all `m`, `DovetailScratchBlank`, and
`DovetailReadyFlags`. -/
theorem dovetail_phase0_init_to_round0 {C : ℕ} (M : ITTM3 C) (x : ℕ)
    (hinit : M.initState ≠ .halt) :
    ∃ (d₀ : ℕ) (T₀ : Fin 11 → ℕ → Bool),
      0 < d₀ ∧
      (∀ β < Ordinal.omega0 + Ordinal.omega0 + (d₀ : Ordinal.{0}),
        ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).state ≠ .halt) ∧
      (∀ β, Ordinal.omega0 + Ordinal.omega0 ≤ β →
        β < Ordinal.omega0 + Ordinal.omega0 + (d₀ : Ordinal.{0}) →
        ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).inputTape = tcmWallTape ∧
        ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).outputTape = unaryTape 0 ∧
        ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).scratchTape 0 = false ∧
        ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).scratchTape (1 + dfInited.val) =
          true ∧
        ∀ (t : Fin 11), 1 ≤ t.val → t.val ≤ 3 → ∀ m i : ℕ,
          ((dovetailSearchTCM M).toITTM3.evalConfig (unaryTape x) β).scratchTape
            (4 + 11 * Nat.pair m i + t.val) = T₀ t (Nat.pair m i)) ∧
      (dovetailSearchTCM M).Matches (unaryTape x)
        (Ordinal.omega0 + Ordinal.omega0 + (d₀ : Ordinal.{0}))
        (dovetailRoundEntry C) T₀ DovetailReadyFlags ∧
      T₀ dtX = unaryTape x ∧
      (∀ m : ℕ, DovetailCopyMatches M x m 0 T₀) ∧
      DovetailScratchBlank T₀ := by
  obtain ⟨t₀, ht₀, hno_pre, hM0⟩ := (dovetailSearchTCM M).exists_nat_startup x
  have hinit_q : (dovetailSearchTCM M).init = .pair .initMoveLim (.loadA false) := by
    cases hs : M.initState with
    | halt => exact absurd hs hinit
    | limit => change (match M.initState with | .halt => _ | _ => _) = _; rw [hs]
    | work j => change (match M.initState with | .halt => _ | _ => _) = _; rw [hs]
  rw [hinit_q] at hM0
  let T_init0 : Fin 11 → ℕ → Bool :=
    Function.update (fun _ _ ↦ false) (0 : Fin 11) (unaryTape x)
  have hblank0 : ∀ t : Fin 11, t ≠ 0 → T_init0 t = unaryTape 0 := fun t ht ↦ by
    dsimp only [T_init0]; rw [Function.update_of_ne ht, unaryTape_zero]
  have hinv0 : InitInv M x 0 T_init0 :=
    ⟨Function.update_self _ _ _, fun _ hm ↦ absurd hm (Nat.not_lt_zero _),
      fun t ht1 _ p _ ↦ by
        rw [hblank0 t (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega),
          unaryTape_zero],
      hblank0 dtM (by decide), hblank0 dtLim (by decide), hblank0 dtIdx (by decide),
      hblank0 dtA (by decide), hblank0 dtB (by decide)⟩
  obtain ⟨Ts, T_lim, _, hP_all, hseg_om, hcfg_om, hX_lim, hC_lim⟩ :=
    dovetail_omegaCopyLoop (dovetailSearchTCM M) (unaryTape x) (t₀ : Ordinal.{0})
      (.pair .initMoveLim (.loadA false)) DovetailInitFlags (InitInv M x) T_init0 hM0 hinv0
      (fun m _ _ hMs hInvs ↦ run_initOneCopy M x m hinit hMs hInvs)
  rw [Ordinal.natCast_add_omega0] at hseg_om hcfg_om
  obtain ⟨hM_d1, hseg_d1⟩ := (dovetailSearchTCM M).step_limDispatch (unaryTape x) hcfg_om
  have hdisp1 : (dovetailSearchTCM M).limDispatch DovetailInitFlags = .initDoneSetInited := rfl
  rw [hdisp1] at hM_d1
  obtain ⟨k1, hk1, hM_s1, hseg_s1⟩ :=
    (dovetailSearchTCM M).step_setFlag (unaryTape x) hM_d1 rfl
  obtain ⟨k2, hk2, hM_s2, hseg_s2⟩ :=
    (dovetailSearchTCM M).step_setFlag (unaryTape x) hM_s1 rfl
  have hsum_ord : Ordinal.omega0 + (TCMMachine.limDispatchSteps 3 : Ordinal.{0}) +
      (k1 : Ordinal.{0}) + (k2 : Ordinal.{0}) =
      Ordinal.omega0 + ((TCMMachine.limDispatchSteps 3 + k1 + k2 : ℕ) : Ordinal.{0}) := by
    simp only [add_assoc, Nat.cast_add]
  rw [hsum_ord] at hM_s2
  obtain ⟨hseg_sw, _, hcfg_2om⟩ :=
    (dovetailSearchTCM M).step_sweepClear (unaryTape x) hM_s2 rfl
  rw [dovetail_add_natCast_add_omega0] at hseg_sw hcfg_2om
  obtain ⟨hM_d2, hseg_d2⟩ := (dovetailSearchTCM M).step_limDispatch (unaryTape x) hcfg_2om
  have hdisp2 : (dovetailSearchTCM M).limDispatch
      (Function.update (Function.update DovetailInitFlags dfInited true) dfWiping true) =
      .wipeDoneClearFlag := rfl
  rw [hdisp2] at hM_d2
  obtain ⟨k3, hk3, hM_done, hseg_done⟩ :=
    (dovetailSearchTCM M).step_setFlag (unaryTape x) hM_d2 rfl
  have hflags_eq : Function.update
      (Function.update (Function.update DovetailInitFlags dfInited true) dfWiping true)
      dfWiping false = DovetailReadyFlags := by
    ext ⟨_ | _ | _ | k, hj⟩ <;> [rfl; rfl; rfl; omega]
  rw [hflags_eq] at hM_done
  have hd0_eq : Ordinal.omega0 + Ordinal.omega0 + (TCMMachine.limDispatchSteps 3 : Ordinal.{0}) +
      (k3 : Ordinal.{0}) =
      Ordinal.omega0 + Ordinal.omega0 +
        ((TCMMachine.limDispatchSteps 3 + k3 : ℕ) : Ordinal.{0}) := by
    rw [add_assoc _ (TCMMachine.limDispatchSteps 3 : Ordinal.{0}), Nat.cast_add]
  rw [hd0_eq] at hM_done hseg_done
  let T₀ : Fin 11 → ℕ → Bool := fun t i ↦ if dtMaskScratch t then false else T_lim t i
  refine ⟨TCMMachine.limDispatchSteps 3 + k3, T₀, by omega,
    fun β hβ ↦ ?_, fun β hle hlt ↦ ?_, hM_done, ?_, ?_, ?_⟩
  · rcases lt_or_ge β (t₀ : Ordinal.{0}) with h1 | h1
    · exact hno_pre β h1
    · rcases lt_or_ge β Ordinal.omega0 with h2 | h2
      · exact (hseg_om β h1 h2).1
      · rcases lt_or_ge β (Ordinal.omega0 + (TCMMachine.limDispatchSteps 3 : Ordinal.{0}))
          with h3 | h3
        · exact (hseg_d1 β h2 h3).1
        · rcases lt_or_ge β (Ordinal.omega0 + (TCMMachine.limDispatchSteps 3 : Ordinal.{0}) +
            (k1 : Ordinal.{0})) with h4 | h4
          · exact (hseg_s1 β h3 h4).1
          · rcases lt_or_ge β (Ordinal.omega0 +
              ((TCMMachine.limDispatchSteps 3 + k1 + k2 : ℕ) : Ordinal.{0})) with h5 | h5
            · rw [← hsum_ord] at h5; exact (hseg_s2 β h4 h5).1
            · rcases lt_or_ge β (Ordinal.omega0 + Ordinal.omega0) with h6 | h6
              · exact (hseg_sw β h5 h6).1
              · rcases lt_or_ge β (Ordinal.omega0 + Ordinal.omega0 +
                  (TCMMachine.limDispatchSteps 3 : Ordinal.{0})) with h7 | h7
                · exact (hseg_d2 β h6 h7).1
                · exact (hseg_done β h7 hβ).1
  · rcases lt_or_ge β (Ordinal.omega0 + Ordinal.omega0 +
        (TCMMachine.limDispatchSteps 3 : Ordinal.{0})) with h7 | h7
    · obtain ⟨_, hi, hscr, ho⟩ := hseg_d2 β hle h7
      refine ⟨hi, ho, ?_, ?_, fun t _ _ m i ↦ ?_⟩
      · rw [hscr, tcmEncodedTape_zero]
      · rw [hscr, tcmEncodedTape_flag]; rfl
      · rw [hscr, tcmEncodedTape_track]
    · obtain ⟨_, hi, ho, _, hscr⟩ := hseg_done β h7 hlt
      refine ⟨hi, ho, ?_, ?_, fun t _ _ m i ↦ ?_⟩
      · rw [hscr 0 (by decide), tcmEncodedTape_zero]
      · rw [hscr (1 + dfInited.val) (by decide), tcmEncodedTape_flag]; rfl
      · have hp_ne : 4 + 11 * Nat.pair m i + t.val ≠ 1 + dfWiping.val := by
          have hw : dfWiping.val = 1 := rfl
          omega
        rw [hscr _ hp_ne, tcmEncodedTape_track]
  · have hmx : dtMaskScratch dtX = false := rfl
    ext i; dsimp only [T₀]; rw [hmx]; simp only [Bool.false_eq_true, ↓reduceIte, hX_lim]
    exact congrFun hinv0.1 i
  · intro m
    have hm1 := (hP_all (m + 1)).2.1 m (Nat.lt_succ_self m)
    have unmasked : ∀ (t : Fin 11), 1 ≤ t.val → t.val ≤ 5 → ∀ i : ℕ,
        T₀ t (Nat.pair m i) = Ts (m + 1) t (Nat.pair m i) := fun t ht1 ht5 i ↦ by
      have hmt : dtMaskScratch t = false := by
        rw [dtMaskScratch_def]; exact decide_eq_false (by omega)
      dsimp only [T₀]; rw [hmt]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact hC_lim t ht1 ht5 m i
    exact ⟨fun i ↦ (unmasked dtIn (by decide) (by decide) i).trans (hm1.1 i),
      fun i ↦ (unmasked dtScr (by decide) (by decide) i).trans (hm1.2.1 i),
      fun i ↦ (unmasked dtOut (by decide) (by decide) i).trans (hm1.2.2.1 i),
      fun i ↦ (unmasked dtHead (by decide) (by decide) i).trans (hm1.2.2.2.1 i),
      fun i ↦ (unmasked dtState (by decide) (by decide) i).trans (hm1.2.2.2.2 i)⟩
  · have masked : ∀ (t : Fin 11), 6 ≤ t.val → T₀ t = unaryTape 0 := fun t ht ↦ by
      have hmt : dtMaskScratch t = true := by rw [dtMaskScratch_def]; exact decide_eq_true ht
      ext i; dsimp only [T₀]; rw [hmt, unaryTape_zero]; rfl
    exact ⟨masked dtM (by decide), masked dtLim (by decide), masked dtIdx (by decide),
      masked dtA (by decide), masked dtB (by decide)⟩

end InitPhase

end
