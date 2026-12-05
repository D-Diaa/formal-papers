module

public import PaperLib.Computability.InfiniteTime.TreePruningMachine

import PaperLib.Computability.InfiniteTime.Dovetailing

/-!
# Transfinite Leaf-Pruning Semi-Decidability for Well-Founded Trees on `ITTM3`

This module proves the operational soundness of the $(K + 6)$-track, $4$-flag Tape-Counter Machine
`treeWellFoundedTCM` and its compiled $3$-tape Infinite-Time Turing Machine `treeWellFoundedITTM3`
(defined in `PaperLib.Computability.InfiniteTime.TreePruningMachine`), establishing
unconditionally that well-foundedness of any uniformly `RegProg`-computable family of descriptive
trees `T : ℕ → Descriptive.tree ℕ` is ITTM-semi-decidable (`IsITTMSemiDecidableNat`).

Because the deleted-node bitset track `twDel` is strictly monotone (bits are only ever set from
`false` to `true`, never cleared by `writeBit` or `sweepClear`), every cell of `twDel` stabilizes
below every limit ordinal without $\limsup$ oscillation: at each successor round leaves are pruned
once all their children are deleted, and at each limit round the deleted set is the union of all
earlier rounds.

## Main declarations

- `treeWellFoundedITTM3_halts_iff`: exact halting equivalence
  `(treeWellFoundedITTM3 ...).Halts (unaryTape x) ↔ Descriptive.Tree.IsWellFounded (T x)`.
- `isITTMSemiDecidableNat_of_regProg_tree_isWellFounded`: unconditional semi-decidability of
  `{x : ℕ | Descriptive.Tree.IsWellFounded (T x)}` for any `RegProg`-computable family of
  descriptive trees under an injective sequence coding `code : List ℕ → ℕ`.
-/

@[expose] public section

section PhaseSemantics

private lemma add_natCast_add_omega0 (α : Ordinal.{0}) (k : ℕ) :
    α + (k : Ordinal.{0}) + Ordinal.omega0 = α + Ordinal.omega0 := by
  rw [add_assoc, Ordinal.natCast_add_omega0]

private def LoopFrame {K : ℕ} {Q : Type} [Fintype Q] (M : TCMMachine (K + 6) 4 Q)
    (x : ℕ) (F : Fin 4 → Bool) (β : Ordinal.{0}) : Prop :=
  (M.toITTM3.evalConfig (unaryTape x) β).state ≠ .halt ∧
  (M.toITTM3.evalConfig (unaryTape x) β).inputTape = tcmWallTape ∧
  (M.toITTM3.evalConfig (unaryTape x) β).outputTape = unaryTape 0 ∧
  (M.toITTM3.evalConfig (unaryTape x) β).scratchTape 0 = false ∧
  (∀ j : Fin 4, (M.toITTM3.evalConfig (unaryTape x) β).scratchTape (1 + j.val) = F j) ∧
  (∀ i : ℕ, (M.toITTM3.evalConfig (unaryTape x) β).scratchTape (5 + (K + 6) * i + 0) =
    unaryTape x i)

private lemma omegaLoop_index_gt {a β : Ordinal.{0}} {seq : ℕ → ℕ}
    (hseqInc : ∀ m, seq m < seq (m + 1)) {v m : ℕ}
    (h1 : a + (seq (v + 1) : Ordinal.{0}) ≤ β) (hm2 : β < a + (seq (m + 1) : Ordinal.{0})) :
    v < m := by
  by_contra hge; push Not at hge
  have hmono : Monotone seq := monotone_nat_of_le_succ fun n ↦ le_of_lt (hseqInc n)
  have hle : seq (m + 1) ≤ seq (v + 1) := hmono (by omega)
  exact not_lt.mpr h1 (hm2.trans_le ((add_le_add_iff_left a).mpr (Nat.cast_le.mpr hle)))

private lemma limit_evalConfig_of_loopFrame {K : ℕ} {Q : Type} [Fintype Q]
    (M : TCMMachine (K + 6) 4 Q) {x : ℕ} {F : Fin 4 → Bool} {a L : Ordinal.{0}}
    (hL : Order.IsSuccLimit L) (ha : a < L)
    (hframe : ∀ β, a ≤ β → β < L → LoopFrame M x F β) :
    let scr := (M.toITTM3.evalConfig (unaryTape x) L).scratchTape
    let TL : Fin (K + 6) → ℕ → Bool := fun t i ↦ scr (5 + (K + 6) * i + t.val)
    let FL : Fin 4 → Bool := fun j ↦ scr (1 + j.val)
    M.toITTM3.evalConfig (unaryTape x) L =
      ⟨.limit, 0, tcmWallTape, tcmEncodedTape TL FL, unaryTape 0⟩ ∧
    FL = F ∧ TL (twX K) = unaryTape x := by
  intro scr TL FL
  have hscr0 : scr 0 = false :=
    M.toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq _ hL 0
      ⟨a, ha, fun β h1 h2 ↦ (hframe β h1 h2).2.2.2.1⟩
  refine ⟨ITTM3Config.ext (M.toITTM3.evalConfig_state_of_isSuccLimit _ hL)
    (M.toITTM3.evalConfig_head_of_isSuccLimit _ hL)
    (funext fun p ↦ M.toITTM3.evalConfig_inputTape_of_isSuccLimit_of_eventually_eq _ hL p
      ⟨a, ha, fun β h1 h2 ↦ congrFun (hframe β h1 h2).2.1 p⟩)
    (tcmEncodedTape_of_zero_false hscr0)
    (funext fun p ↦ M.toITTM3.evalConfig_outputTape_of_isSuccLimit_of_eventually_eq _ hL p
      ⟨a, ha, fun β h1 h2 ↦ congrFun (hframe β h1 h2).2.2.1 p⟩),
    funext fun j ↦ M.toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq _ hL (1 + j.val)
      ⟨a, ha, fun β h1 h2 ↦ (hframe β h1 h2).2.2.2.2.1 j⟩,
    funext fun i ↦ M.toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq _ hL
      (5 + (K + 6) * i + 0) ⟨a, ha, fun β h1 h2 ↦ (hframe β h1 h2).2.2.2.2.2 i⟩⟩

private lemma maskRound_eq {K x : ℕ} {T : Fin (K + 6) → ℕ → Bool} {d : ℕ → Bool}
    (hX : T (twX K) = unaryTape x) (hD : T (twDel K) = d) :
    (fun t i ↦ if twMaskRound K t then false else T t i) = twRoundTracks K x d := by
  ext t i
  by_cases h0 : t.val = 0
  · have ht : t = twX K := Fin.ext h0; subst ht; simp [hX]
  · by_cases h1 : t.val = 1
    · have ht : t = twDel K := Fin.ext h1; subst ht; simp [hD]
    · by_cases h2 : t.val = 2
      · have ht : t = twHasChild K := Fin.ext h2; subst ht; simp [twMaskRound_def]
      · by_cases h3 : t.val = 3
        · have ht : t = twU K := Fin.ext h3; subst ht; simp [twMaskRound_def]
        · have ht : t = twReg K ⟨t.val - 4, by omega⟩ := by ext; simp; omega
          rw [ht, twMaskRound_def, twRoundTracks_twReg]
          simp [show 2 ≤ 4 + (t.val - 4) by omega]

private lemma maskMark_eq {K x : ℕ} {T : Fin (K + 6) → ℕ → Bool} {d hc : ℕ → Bool}
    (hX : T (twX K) = unaryTape x) (hD : T (twDel K) = d) (hH : T (twHasChild K) = hc) :
    (fun t i ↦ if twMaskMark K t then false else T t i) = twMarkTracks K x d hc := by
  ext t i
  by_cases h0 : t.val = 0
  · have ht : t = twX K := Fin.ext h0; subst ht; simp [hX]
  · by_cases h1 : t.val = 1
    · have ht : t = twDel K := Fin.ext h1; subst ht; simp [hD]
    · by_cases h2 : t.val = 2
      · have ht : t = twHasChild K := Fin.ext h2; subst ht; simp [hH]
      · by_cases h3 : t.val = 3
        · have ht : t = twU K := Fin.ext h3; subst ht; simp [twMaskMark_def]
        · have ht : t = twReg K ⟨t.val - 4, by omega⟩ := by ext; simp; omega
          rw [ht, twMaskMark_def, twMarkTracks_twReg]
          simp [show 3 ≤ 4 + (t.val - 4) by omega]

private lemma run_init_step {K rootCode : ℕ}
    {pInTree pIsNonEmpty pParent : RegProg (K + 2)}
    {outInTree outNonEmpty outParent : Fin (K + 2)}
    {T : ℕ → Descriptive.tree ℕ} {code : List ℕ → ℕ}
    (hInTree : ∀ x u : ℕ, ∃ regs' : Fin (K + 2) → ℕ,
      pInTree.Eval (fun r ↦ if r.val = 0 then x else if r.val = 1 then u else 0) regs' ∧
      (regs' outInTree ≠ 0 ↔ ∃ s ∈ T x, code s = u))
    (x u : ℕ) {α : Ordinal.{0}} :
    let M := treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent outInTree outNonEmpty outParent
    let dP (n : ℕ) : ℕ → Bool := fun v ↦ if v < n then twDelAt (T x) code 0 v else false
    let tr (n : ℕ) : Fin (K + 6) → ℕ → Bool :=
      Function.update (twRoundTracks K x (dP n)) (twU K) (unaryTape n)
    M.Matches (unaryTape x) α (.initCopyX false) (tr u) (twFlags false false false false) →
    ∃ k : ℕ, 0 < k ∧
      M.Matches (unaryTape x) (α + (k : Ordinal.{0})) (.initCopyX false)
        (tr (u + 1)) (twFlags false false false false) ∧
      ∀ β, α ≤ β → β < α + (k : Ordinal.{0}) →
        LoopFrame M x (twFlags false false false false) β ∧
        ∀ v < u, (M.toITTM3.evalConfig (unaryTape x) β).scratchTape (5 + (K + 6) * v + 1) =
          twDelAt (T x) code 0 v := by
  intro M dP tr hM
  obtain ⟨regs', heval, hiff⟩ := hInTree x u
  have hpre := (run_copyUnary M (unaryTape x) (src := twX K) (dst := twReg K ⟨0, by omega⟩)
    (by simp) (twReg_ne_twX K _) (qRead := .initCopyX false) (qInc := .initCopyX true)
    (next := .initCopyU false) rfl rfl x x 0 (by omega) hM (by simp [tr])
    (by simp [tr, unaryTape_zero])).trans fun _ hM₁ ↦
    (run_copyUnary M (unaryTape x) (src := twU K) (dst := twReg K ⟨1, by omega⟩)
      (by simp) (twReg_ne_twU K _) (qRead := .initCopyU false) (qInc := .initCopyU true)
      (next := RegProg.entryTarget .initTestInTree pInTree TreeWFQ.inTreeProg) rfl rfl
      u u 0 (by omega) hM₁ (by simp [tr]) (by simp [tr, unaryTape_zero])).trans fun _ hM₂ ↦
      run_regProg_safe M (unaryTape x) (p := pInTree) (exitQ := .initTestInTree)
        (ι := TreeWFQ.inTreeProg) (fun _ ↦ rfl) hM₂
        (tw_inTreeRegs_eq (by simp) (by simp) (fun r hr ↦ by
          have h0 : r ≠ ⟨0, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; change r.val = 0 at this; omega
          have h1 : r ≠ ⟨1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; change r.val = 1 at this; omega
          rw [Function.update_of_ne ((twReg_injective K).ne h1),
            Function.update_of_ne ((twReg_injective K).ne h0)]
          simp [tr, unaryTape_zero])) heval
  set T₃ := twSetRegs (Function.update (Function.update (tr u) (twReg K ⟨0, by omega⟩)
    (unaryTape x)) (twReg K ⟨1, by omega⟩) (unaryTape u)) regs'
  have hT3_lt4 : ∀ t : Fin (K + 6), t.val < 4 → T₃ t = tr u t := fun t ht ↦ by
    dsimp only [T₃]
    rw [twSetRegs_of_lt4 _ _ ht,
      Function.update_of_ne (fun h ↦ by subst h; simp at ht),
      Function.update_of_ne (fun h ↦ by subst h; simp at ht)]
  cases hout : regs' outInTree with
  | zero =>
    have hd0 : twDelAt (T x) code 0 u = true :=
      (twDelAt_zero (T x) code u).mpr fun hex ↦ (hiff.mpr hex) hout
    have hpre' := hpre.trans fun _ hM₃ ↦
      TWRun.of_dec_zero hM₃ rfl (by dsimp only [T₃]; rw [twSetRegs_reg, hout]; rfl)
    obtain ⟨k, hk, hMend, hseg⟩ := hpre'.trans_writeBit_inc (t := twDel K) (r := twU K)
      (v := u) (u := u) rfl (by rw [hT3_lt4 (twU K) (by simp)]; simp [tr])
      (fun _ hMw ↦ run_clearRegs (pInTree := pInTree) (pIsNonEmpty := pIsNonEmpty)
        (pParent := pParent) (outInTree := outInTree) (outNonEmpty := outNonEmpty)
        (outParent := outParent) (unaryTape x) 0 (regs := regs') hMw (fun r ↦ by simp [T₃]))
      rfl (by simp [T₃, tr])
    have hend : Function.update (twSetRegs (Function.update T₃ (twDel K)
        (Function.update (T₃ (twDel K)) u true)) (fun _ ↦ 0)) (twU K) (unaryTape (u + 1)) =
        tr (u + 1) := by
      ext t i
      rcases eq_or_ne t (twU K) with rfl | hnu
      · simp [tr]
      · rw [Function.update_of_ne hnu]
        by_cases ht4 : 4 ≤ t.val
        · have ht : t = twReg K ⟨t.val - 4, by omega⟩ := by ext; simp; omega
          rw [ht]; simp [tr]
        · rw [twSetRegs_of_lt4 _ _ (by omega)]
          rcases eq_or_ne t (twDel K) with rfl | hnd
          · rw [Function.update_self]
            by_cases hiu : i = u
            · subst hiu; simp [tr, dP, hd0]
            · rw [Function.update_of_ne hiu, hT3_lt4 (twDel K) (by simp)]
              simp [tr, dP, show i ≤ u ↔ i < u by omega]
          · rw [Function.update_of_ne hnd, hT3_lt4 t (by omega)]
            by_cases h0 : t.val = 0
            · have ht : t = twX K := Fin.ext h0; subst ht; simp [tr]
            · have ht : t = twHasChild K := by
                ext; simp
                have h1 : t.val ≠ 1 := fun h ↦ hnd (Fin.ext h)
                have h3 : t.val ≠ 3 := fun h ↦ hnu (Fin.ext h)
                omega
              subst ht; simp [tr]
    rw [hend] at hMend
    refine ⟨k, hk, hMend, fun β hle hlt ↦ ?_⟩
    obtain ⟨hs, hi, ho, h0, hfl, hot, hsame, _⟩ := hseg β hle hlt
    exact ⟨⟨hs, hi, ho, h0, hfl, fun i ↦ by
        have h := hot (twX K) (by simp) (twX_ne_twDel K) i; simpa [tr] using h⟩,
      fun v hv ↦ by
        have h := hsame (by simp) v (by omega); simpa [tr, dP, hv] using h⟩
  | succ w =>
    have hd0 : twDelAt (T x) code 0 u = false := by
      rw [Bool.eq_false_iff, ne_eq, twDelAt_zero]; exact fun h ↦ h (hiff.mp (by omega))
    have hd_eq : dP (u + 1) = dP u := by
      ext v; dsimp only [dP]
      by_cases hvu : v = u
      · subst hvu; simp [hd0]
      · simp [show v < u + 1 ↔ v < u by omega]
    have hstep := hpre.trans fun _ hM₃ ↦
      (TWRun.of_dec_pos (by simp; omega) hM₃ rfl
        (by dsimp only [T₃]; rw [twSetRegs_reg, hout])).trans fun _ hMd ↦
        run_clearRegs (pInTree := pInTree) (pIsNonEmpty := pIsNonEmpty)
          (pParent := pParent) (outInTree := outInTree) (outNonEmpty := outNonEmpty)
          (outParent := outParent) (unaryTape x) 0 hMd
          (by dsimp only [T₃]; rw [update_reg_eq_twSetRegs (twSetRegs_reg _ _)]
              exact twSetRegs_reg _ _)
    obtain ⟨k, hk, hMend, hseg⟩ := hstep.trans_inc (r := twU K) (v := u) (by simp) rfl
      (by simp [T₃, tr])
    have hend : Function.update (twSetRegs (Function.update T₃ (twReg K outInTree) (unaryTape w))
        (fun _ ↦ 0)) (twU K) (unaryTape (u + 1)) = tr (u + 1) := by
      ext t i
      rcases eq_or_ne t (twU K) with rfl | hnu
      · simp [tr]
      · rw [Function.update_of_ne hnu]
        by_cases ht4 : 4 ≤ t.val
        · have ht : t = twReg K ⟨t.val - 4, by omega⟩ := by ext; simp; omega
          rw [ht]; simp [tr]
        · rw [twSetRegs_of_lt4 _ _ (by omega),
            Function.update_of_ne (fun h ↦ by subst h; simp at ht4), hT3_lt4 t (by omega)]
          simp [tr, hnu, hd_eq]
    rw [hend] at hMend
    refine ⟨k, hk, hMend, fun β hle hlt ↦ ?_⟩
    obtain ⟨hs, hi, ho, h0, hfl, htr'⟩ := hseg β hle hlt
    exact ⟨⟨hs, hi, ho, h0, hfl, fun i ↦ by simpa [tr] using htr' (twX K) (by simp) i⟩,
      fun v hv ↦ by simpa [tr, dP, hv] using htr' (twDel K) (by simp) v⟩

private lemma run_init_phase {K rootCode : ℕ}
    {pInTree pIsNonEmpty pParent : RegProg (K + 2)}
    {outInTree outNonEmpty outParent : Fin (K + 2)}
    {T : ℕ → Descriptive.tree ℕ} {code : List ℕ → ℕ}
    (hInTree : ∀ x u : ℕ, ∃ regs' : Fin (K + 2) → ℕ,
      pInTree.Eval (fun r ↦ if r.val = 0 then x else if r.val = 1 then u else 0) regs' ∧
      (regs' outInTree ≠ 0 ↔ ∃ s ∈ T x, code s = u))
    (x : ℕ) :
    let M := treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent outInTree outNonEmpty outParent
    (∀ β < Ordinal.omega0 * 2, (M.toITTM3.evalConfig (unaryTape x) β).state ≠ .halt) ∧
    M.toITTM3.evalConfig (unaryTape x) (Ordinal.omega0 * 2) =
      ⟨.limit, 0, tcmWallTape,
        tcmEncodedTape (twRoundTracks K x (twDelAt (T x) code 0)) (twFlags true true false false),
        unaryTape 0⟩ := by
  intro M
  obtain ⟨t₀, _, hpre₀, hM₀⟩ := M.exists_nat_startup x
  let dP (u : ℕ) : ℕ → Bool := fun v ↦ if v < u then twDelAt (T x) code 0 v else false
  let tr (u : ℕ) : Fin (K + 6) → ℕ → Bool :=
    Function.update (twRoundTracks K x (dP u)) (twU K) (unaryTape u)
  have htr0 : Function.update (fun (_ : Fin (K + 6)) (_ : ℕ) ↦ false) (0 : Fin (K + 6))
      (unaryTape x) = tr 0 := by
    ext t i
    by_cases h0 : t.val = 0
    · have ht0 : t = (0 : Fin (K + 6)) := Fin.ext h0
      have htX : (0 : Fin (K + 6)) = twX K := Fin.ext rfl
      rw [ht0, Function.update_self, htX]; simp [tr]
    · rw [Function.update_of_ne (fun h ↦ h0 (by rw [h]; rfl))]
      by_cases h1 : t.val = 1
      · have ht : t = twDel K := Fin.ext h1; subst ht; simp [tr, dP]
      · by_cases h2 : t.val = 2
        · have ht : t = twHasChild K := Fin.ext h2; subst ht; simp [tr]
        · by_cases h3 : t.val = 3
          · have ht : t = twU K := Fin.ext h3; subst ht; simp [tr]
          · have ht : t = twReg K ⟨t.val - 4, by omega⟩ := by ext; simp; omega
            rw [ht]; simp [tr]
  have hfl0 : (fun _ : Fin 4 ↦ false) = twFlags false false false false := by
    ext j; fin_cases j <;> rfl
  rw [htr0, hfl0] at hM₀
  obtain ⟨seq, hseq0, hseqInc, _, hseqSeg⟩ := omegaLoop_exists (a := (t₀ : Ordinal.{0}))
    (P := fun u α ↦ M.Matches (unaryTape x) α (.initCopyX false) (tr u)
      (twFlags false false false false))
    (Q := fun u a b ↦ ∀ β, a ≤ β → β < b →
      LoopFrame M x (twFlags false false false false) β ∧
      ∀ v < u, (M.toITTM3.evalConfig (unaryTape x) β).scratchTape (5 + (K + 6) * v + 1) =
        twDelAt (T x) code 0 v)
    hM₀ (fun u _ hM ↦ run_init_step hInTree x u hM)
  have ht0_add : (t₀ : Ordinal.{0}) + Ordinal.omega0 = Ordinal.omega0 :=
    Ordinal.natCast_add_omega0 t₀
  have hlt_om : ∀ β, (t₀ : Ordinal.{0}) ≤ β → β < Ordinal.omega0 →
      LoopFrame M x (twFlags false false false false) β := fun β hle hlt ↦ by
    obtain ⟨m, hm1, hm2⟩ := omegaLoop_cover hseq0 hseqInc hle (ht0_add.symm ▸ hlt)
    exact (hseqSeg m β hm1 hm2).1
  obtain ⟨hcfg_om, hF_om, hTX_om⟩ := limit_evalConfig_of_loopFrame M Ordinal.isSuccLimit_omega0
    (Ordinal.natCast_lt_omega0 t₀) hlt_om
  set scr_om := (M.toITTM3.evalConfig (unaryTape x) Ordinal.omega0).scratchTape
  set T_om : Fin (K + 6) → ℕ → Bool := fun t i ↦ scr_om (5 + (K + 6) * i + t.val)
  set F_om : Fin 4 → Bool := fun j ↦ scr_om (1 + j.val)
  have hTD_om : T_om (twDel K) = twDelAt (T x) code 0 := funext fun v ↦
    M.toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq (unaryTape x)
      Ordinal.isSuccLimit_omega0 (5 + (K + 6) * v + 1)
      ⟨(t₀ : Ordinal.{0}) + (seq (v + 1) : Ordinal.{0}),
        (by rw [← Nat.cast_add]; exact Ordinal.natCast_lt_omega0 _), fun β hle hlt ↦ by
          obtain ⟨m, hm1, hm2⟩ := omegaLoop_cover hseq0 hseqInc (le_self_add.trans hle)
            (ht0_add.symm ▸ hlt)
          exact (hseqSeg m β hm1 hm2).2 v (omegaLoop_index_gt hseqInc hle hm2)⟩
  obtain ⟨hMd, hsegd⟩ := M.step_limDispatch (unaryTape x) hcfg_om
  have hdisp : M.limDispatch F_om = .initDoneSetInited := by rw [hF_om]; rfl
  rw [hdisp, hF_om] at hMd
  obtain ⟨k₁, _, hM₁, hseg₁⟩ := M.step_setFlag (unaryTape x) hMd rfl
  obtain ⟨k₂, _, hM₂, hseg₂⟩ := M.step_setFlag (unaryTape x) hM₁ rfl
  have hfl2 : Function.update (Function.update (twFlags false false false false) tfInited true)
      tfWiping true = twFlags true true false false := by ext j; fin_cases j <;> rfl
  rw [hfl2] at hM₂
  have hsw := M.step_sweepClear (unaryTape x) hM₂ rfl
  have htime : Ordinal.omega0 + (TCMMachine.limDispatchSteps 4 : Ordinal.{0}) +
      (k₁ : Ordinal.{0}) + (k₂ : Ordinal.{0}) + Ordinal.omega0 = Ordinal.omega0 * 2 := by
    rw [add_assoc Ordinal.omega0, add_assoc Ordinal.omega0, ← Nat.cast_add, ← Nat.cast_add,
      add_natCast_add_omega0, Ordinal.mul_two]
  refine ⟨fun β hβ ↦ ?_, by rw [← htime, hsw.2.2, maskRound_eq hTX_om hTD_om]⟩
  rcases lt_or_ge β Ordinal.omega0 with hlt | hge
  · rcases lt_or_ge β (t₀ : Ordinal.{0}) with h1 | h1
    · exact hpre₀ β h1
    · exact (hlt_om β h1 hlt).1
  · rcases lt_or_ge β (Ordinal.omega0 + (TCMMachine.limDispatchSteps 4 : Ordinal.{0})) with h1 | h1
    · exact (hsegd β hge h1).1
    · rcases lt_or_ge β (Ordinal.omega0 + (TCMMachine.limDispatchSteps 4 : Ordinal.{0}) +
          (k₁ : Ordinal.{0})) with h2 | h2
      · exact (hseg₁ β h1 h2).1
      · rcases lt_or_ge β (Ordinal.omega0 + (TCMMachine.limDispatchSteps 4 : Ordinal.{0}) +
            (k₁ : Ordinal.{0}) + (k₂ : Ordinal.{0})) with h3 | h3
        · exact (hseg₂ β h2 h3).1
        · exact (hsw.1 β h3 (htime.symm ▸ hβ)).1

private lemma run_round_halt {K rootCode : ℕ}
    {pInTree pIsNonEmpty pParent : RegProg (K + 2)}
    {outInTree outNonEmpty outParent : Fin (K + 2)}
    {x : ℕ} {d : ℕ → Bool} {L₀ : Ordinal.{0}}
    (hL : (treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent
      outInTree outNonEmpty outParent).toITTM3.evalConfig (unaryTape x) L₀ =
      ⟨.limit, 0, tcmWallTape,
        tcmEncodedTape (twRoundTracks K x d) (twFlags true true false false), unaryTape 0⟩)
    (hroot : d rootCode = true) :
    (treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent
      outInTree outNonEmpty outParent).toITTM3.Halts (unaryTape x) := by
  let M := treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent outInTree outNonEmpty outParent
  obtain ⟨hMd, _⟩ := M.step_limDispatch (unaryTape x) hL
  have hdisp : M.limDispatch (twFlags true true false false) = .wipeDoneClearFlag := rfl
  rw [hdisp] at hMd
  obtain ⟨k₁, _, hM₁, _⟩ := M.step_setFlag (unaryTape x) hMd rfl
  have hfl1 : Function.update (twFlags true true false false) tfWiping false =
      twFlags true false false false := by ext j; fin_cases j <;> rfl
  rw [hfl1] at hM₁
  obtain ⟨k₂, _, hM₂, _⟩ := M.step_readFlag (unaryTape x) hM₁ rfl
  simp only [twFlags_tfMarkDone, Bool.false_eq_true, ↓reduceIte] at hM₂
  obtain ⟨k₃, hM₃, _, _⟩ := run_loadRoot (unaryTape x) hM₂ (by simp [unaryTape_zero])
  obtain ⟨k₄, _, hM₄, _⟩ := M.step_readBit (unaryTape x) hM₃ rfl (Function.update_self _ _ _)
  have hbit : Function.update (twRoundTracks K x d) (twU K) (unaryTape rootCode) (twDel K)
      rootCode = true := by simpa using hroot
  rw [hbit] at hM₄; simp only [↓reduceIte] at hM₄
  obtain ⟨k₅, _, _, hhalt, _, _⟩ := M.step_halt (unaryTape x) hM₄ rfl (v := x) (by simp)
  exact (M.toITTM3.halts_iff (unaryTape x)).mpr ⟨_, hhalt⟩

private lemma run_mark_step {K rootCode : ℕ}
    {pInTree pIsNonEmpty pParent : RegProg (K + 2)}
    {outInTree outNonEmpty outParent : Fin (K + 2)}
    {T : ℕ → Descriptive.tree ℕ} {code : List ℕ → ℕ}
    (hcode : Function.Injective code)
    (hNonEmpty : ∀ u : ℕ, ∃ regs' : Fin (K + 2) → ℕ,
      pIsNonEmpty.Eval (fun r ↦ if r.val = 0 then u else 0) regs' ∧
      (regs' outNonEmpty ≠ 0 ↔ ∃ s : List ℕ, s ≠ [] ∧ code s = u))
    (hParent : ∀ u : ℕ, ∃ regs' : Fin (K + 2) → ℕ,
      pParent.Eval (fun r ↦ if r.val = 0 then u else 0) regs' ∧
      ∀ (s : List ℕ) (a : ℕ), code (s ++ [a]) = u → regs' outParent = code s)
    (x : ℕ) (α : Ordinal.{0}) (u : ℕ) {γ₀ : Ordinal.{0}} :
    let M := treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent outInTree outNonEmpty outParent
    let d := twDelAt (T x) code α
    let hit (v p : ℕ) : Prop := ∃ (s : List ℕ) (a : ℕ),
      s ++ [a] ∈ T x ∧ code (s ++ [a]) = v ∧ code s = p ∧ d v = false
    let hcP (n : ℕ) (p : ℕ) : Bool := @decide (∃ v < n, hit v p) (Classical.propDecidable _)
    let tr (n : ℕ) : Fin (K + 6) → ℕ → Bool :=
      Function.update (twMarkTracks K x d (hcP n)) (twU K) (unaryTape n)
    M.Matches (unaryTape x) γ₀ .markReadDel (tr u) (twFlags true false false false) →
    ∃ k : ℕ, 0 < k ∧
      M.Matches (unaryTape x) (γ₀ + (k : Ordinal.{0})) .markReadDel
        (tr (u + 1)) (twFlags true false false false) ∧
      ∀ β, γ₀ ≤ β → β < γ₀ + (k : Ordinal.{0}) →
        LoopFrame M x (twFlags true false false false) β ∧
        (∀ v : ℕ, (M.toITTM3.evalConfig (unaryTape x) β).scratchTape (5 + (K + 6) * v + 1) = d v) ∧
        (∀ p : ℕ, hcP u p ≤ (M.toITTM3.evalConfig (unaryTape x) β).scratchTape
            (5 + (K + 6) * p + 2) ∧
          (M.toITTM3.evalConfig (unaryTape x) β).scratchTape (5 + (K + 6) * p + 2) ≤
            hcP (u + 1) p) := by
  intro M d hit hcP tr hM
  have hread := TWRun.of_readBit hM rfl (v := u) (by simp [tr])
  have hdu_val : tr u (twDel K) u = d u := by simp [tr]
  rw [hdu_val] at hread
  cases hdu : d u with
  | true =>
    simp only [hdu, ↓reduceIte] at hread
    have hhc_eq : hcP (u + 1) = hcP u := by
      ext p; simp only [hcP, decide_eq_decide]
      refine ⟨fun ⟨v, hv, s, a, hmem, hca, hcs, hdf⟩ ↦ ?_, fun ⟨v, hv, h⟩ ↦ ⟨v, by omega, h⟩⟩
      by_cases hvu : v = u
      · subst hvu; rw [hdu] at hdf; exact False.elim (Bool.false_ne_true hdf.symm)
      · exact ⟨v, by omega, s, a, hmem, hca, hcs, hdf⟩
    obtain ⟨k, hk, hMend, hseg⟩ := hread.trans_inc (r := twU K) (v := u) (by simp) rfl
      (by simp [tr])
    have hend : Function.update (tr u) (twU K) (unaryTape (u + 1)) = tr (u + 1) := by
      simp [tr, hhc_eq]
    rw [hend] at hMend
    refine ⟨k, hk, hMend, fun β hle hlt ↦ ?_⟩
    obtain ⟨hs, hi, ho, h0, hfl, htr'⟩ := hseg β hle hlt
    exact ⟨⟨hs, hi, ho, h0, hfl, fun i ↦ by simpa [tr] using htr' (twX K) (by simp) i⟩,
      fun v ↦ by simpa [tr] using htr' (twDel K) (by simp) v,
      fun p ↦ by
        have h : (M.toITTM3.evalConfig (unaryTape x) β).scratchTape (5 + (K + 6) * p + 2) =
            hcP u p := by simpa [tr] using htr' (twHasChild K) (by simp) p
        rw [h, hhc_eq]; exact ⟨le_rfl, le_rfl⟩⟩
  | false =>
    simp only [hdu, Bool.false_eq_true, ↓reduceIte] at hread
    obtain ⟨regs₁, hev₁, hiff₁⟩ := hNonEmpty u
    have hne_run := hread.trans fun _ hM₁ ↦
      (run_copyUnary M (unaryTape x) (src := twU K) (dst := twReg K ⟨0, by omega⟩)
        (by simp) (twReg_ne_twU K _) (qRead := .markCopyU1 false) (qInc := .markCopyU1 true)
        (next := RegProg.entryTarget .markTestNonEmpty pIsNonEmpty TreeWFQ.nonEmptyProg) rfl rfl
        u u 0 (by omega) hM₁ (by simp [tr]) (by simp [tr, unaryTape_zero])).trans fun _ hM₂ ↦
        run_regProg_safe M (unaryTape x) (p := pIsNonEmpty) (exitQ := .markTestNonEmpty)
          (ι := TreeWFQ.nonEmptyProg) (fun _ ↦ rfl) hM₂
          (tw_initRegs_eq (by simp) (fun r hr ↦ by
            have h0 : r ≠ ⟨0, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; change r.val = 0 at this; omega
            rw [Function.update_of_ne ((twReg_injective K).ne h0)]
            simp [tr, unaryTape_zero])) hev₁
    set T₁ := twSetRegs (Function.update (tr u) (twReg K ⟨0, by omega⟩) (unaryTape u)) regs₁
    have hT1_lt4 : ∀ t : Fin (K + 6), t.val < 4 → T₁ t = tr u t := fun t ht ↦ by
      dsimp only [T₁]
      rw [twSetRegs_of_lt4 _ _ ht, Function.update_of_ne (fun h ↦ by subst h; simp at ht)]
    cases hout₁ : regs₁ outNonEmpty with
    | zero =>
      have hhc_eq : hcP (u + 1) = hcP u := by
        ext p; simp only [hcP, decide_eq_decide]
        refine ⟨fun ⟨v, hv, s, a, hmem, hca, hcs, hdf⟩ ↦ ?_, fun ⟨v, hv, h⟩ ↦ ⟨v, by omega, h⟩⟩
        by_cases hvu : v = u
        · subst hvu
          have : regs₁ outNonEmpty ≠ 0 :=
            hiff₁.mpr ⟨s ++ [a], List.append_ne_nil_of_right_ne_nil _ (by simp), hca⟩
          exact False.elim (this hout₁)
        · exact ⟨v, by omega, s, a, hmem, hca, hcs, hdf⟩
      have hclr := hne_run.trans fun _ hM₃ ↦
        (TWRun.of_dec_zero hM₃ rfl (by dsimp only [T₁]; rw [twSetRegs_reg, hout₁]; rfl)).trans
          fun _ hM₄ ↦
            run_clearRegs (pInTree := pInTree) (pIsNonEmpty := pIsNonEmpty) (pParent := pParent)
              (outInTree := outInTree) (outNonEmpty := outNonEmpty) (outParent := outParent)
              (unaryTape x) 2 hM₄ (twSetRegs_reg _ _)
      obtain ⟨k, hk, hMend, hseg⟩ := hclr.trans_inc (r := twU K) (v := u) (by simp) rfl
        (by simp [T₁, tr])
      have hend : Function.update (twSetRegs T₁ (fun _ ↦ 0)) (twU K) (unaryTape (u + 1)) =
          tr (u + 1) := by
        ext t i
        rcases eq_or_ne t (twU K) with rfl | hnu
        · simp [tr]
        · rw [Function.update_of_ne hnu]
          by_cases ht4 : 4 ≤ t.val
          · have ht : t = twReg K ⟨t.val - 4, by omega⟩ := by ext; simp; omega
            rw [ht]; simp [tr]
          · rw [twSetRegs_of_lt4 _ _ (by omega), hT1_lt4 t (by omega)]; simp [tr, hnu, hhc_eq]
      rw [hend] at hMend
      refine ⟨k, hk, hMend, fun β hle hlt ↦ ?_⟩
      obtain ⟨hs, hi, ho, h0, hfl, htr'⟩ := hseg β hle hlt
      exact ⟨⟨hs, hi, ho, h0, hfl, fun i ↦ by simpa [tr] using htr' (twX K) (by simp) i⟩,
        fun v ↦ by simpa [tr] using htr' (twDel K) (by simp) v,
        fun p ↦ by
          have h : (M.toITTM3.evalConfig (unaryTape x) β).scratchTape (5 + (K + 6) * p + 2) =
              hcP u p := by simpa [tr] using htr' (twHasChild K) (by simp) p
          rw [h, hhc_eq]; exact ⟨le_rfl, le_rfl⟩⟩
    | succ w =>
      obtain ⟨s', hs'_ne, hcs'⟩ := hiff₁.mp (by omega)
      obtain ⟨s, hs_mem, hcs⟩ := exists_mem_of_twDelAt_eq_false hdu
      obtain rfl : s = s' := hcode (hcs.trans hcs'.symm)
      obtain ⟨s₀, a, hsa⟩ : ∃ s₀ a, s = s₀ ++ [a] :=
        ⟨s.dropLast, s.getLast hs'_ne, (List.dropLast_append_getLast hs'_ne).symm⟩
      subst hsa
      obtain ⟨regs₂, hev₂, hpar⟩ := hParent u
      have hpar_eq : regs₂ outParent = code s₀ := hpar s₀ a hcs
      have hhc_upd : Function.update (hcP u) (code s₀) true = hcP (u + 1) := by
        ext p
        by_cases hp : p = code s₀
        · subst hp; rw [Function.update_self]; symm; simp only [hcP, decide_eq_true_eq]
          exact ⟨u, Nat.lt_succ_self u, s₀, a, hs_mem, hcs, rfl, hdu⟩
        · rw [Function.update_of_ne hp]; simp only [hcP, decide_eq_decide]
          refine ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, by omega, h⟩,
            fun ⟨v, hv, s₁, a₁, hmem₁, hca₁, hcs₁, hdf₁⟩ ↦ ?_⟩
          by_cases hvu : v = u
          · subst hvu
            have heq := hcode (hca₁.trans hcs.symm)
            have hs10 : s₁ = s₀ := List.append_inj_left' heq rfl
            exact False.elim (hp (hcs₁.symm.trans (congrArg code hs10)))
          · exact ⟨v, by omega, s₁, a₁, hmem₁, hca₁, hcs₁, hdf₁⟩
      have hpar_run := hne_run.trans fun _ hM₃ ↦
        (TWRun.of_dec_pos (by simp; omega) hM₃ rfl
          (by dsimp only [T₁]; rw [twSetRegs_reg, hout₁])).trans fun _ hM₄ ↦
          (run_clearRegs (pInTree := pInTree) (pIsNonEmpty := pIsNonEmpty) (pParent := pParent)
            (outInTree := outInTree) (outNonEmpty := outNonEmpty) (outParent := outParent)
            (unaryTape x) 1 hM₄
            (by dsimp only [T₁]; rw [update_reg_eq_twSetRegs (twSetRegs_reg _ _)]
                exact twSetRegs_reg _ _)).trans
            fun _ hM₅ ↦
              (run_copyUnary M (unaryTape x) (src := twU K) (dst := twReg K ⟨0, by omega⟩)
                (by simp) (twReg_ne_twU K _) (qRead := .markCopyU2 false)
                (qInc := .markCopyU2 true)
                (next := RegProg.entryTarget .markWriteHasChild pParent TreeWFQ.parentProg) rfl rfl
                u u 0 (by omega) hM₅ (by simp [T₁, tr]) (by simp)).trans fun _ hM₆ ↦
                run_regProg_safe M (unaryTape x) (p := pParent) (exitQ := .markWriteHasChild)
                  (ι := TreeWFQ.parentProg) (fun _ ↦ rfl) hM₆
                  (tw_initRegs_eq (by simp) (fun r hr ↦ by
                    have h0 : r ≠ ⟨0, by omega⟩ := fun h ↦ by
                      have := congrArg Fin.val h; change r.val = 0 at this; omega
                    rw [Function.update_of_ne ((twReg_injective K).ne h0)]
                    simp)) hev₂
      set T₂ := twSetRegs (Function.update (twSetRegs (Function.update T₁ (twReg K outNonEmpty)
        (unaryTape w)) (fun _ ↦ 0)) (twReg K ⟨0, by omega⟩) (unaryTape u)) regs₂
      have hT2_lt4 : ∀ t : Fin (K + 6), t.val < 4 → T₂ t = tr u t := fun t ht ↦ by
        dsimp only [T₂]
        rw [twSetRegs_of_lt4 _ _ ht, Function.update_of_ne (fun h ↦ by subst h; simp at ht),
          twSetRegs_of_lt4 _ _ ht, Function.update_of_ne (fun h ↦ by subst h; simp at ht),
          hT1_lt4 t ht]
      obtain ⟨k, hk, hMend, hseg⟩ := hpar_run.trans_writeBit_inc (t := twHasChild K)
        (r := twReg K outParent) (v := code s₀) (u := u) rfl
        (by dsimp only [T₂]; rw [twSetRegs_reg, hpar_eq])
        (fun _ hMw ↦ run_clearRegs (pInTree := pInTree) (pIsNonEmpty := pIsNonEmpty)
          (pParent := pParent) (outInTree := outInTree) (outNonEmpty := outNonEmpty)
          (outParent := outParent) (unaryTape x) 2 (regs := regs₂) hMw (fun r ↦ by simp [T₂]))
        rfl (by simp [T₂, T₁, tr])
      have hend : Function.update (twSetRegs (Function.update T₂ (twHasChild K)
          (Function.update (T₂ (twHasChild K)) (code s₀) true)) (fun _ ↦ 0)) (twU K)
          (unaryTape (u + 1)) = tr (u + 1) := by
        ext t i
        rcases eq_or_ne t (twU K) with rfl | hnu
        · simp [tr]
        · rw [Function.update_of_ne hnu]
          by_cases ht4 : 4 ≤ t.val
          · have ht : t = twReg K ⟨t.val - 4, by omega⟩ := by ext; simp; omega
            rw [ht]; simp [tr]
          · rw [twSetRegs_of_lt4 _ _ (by omega)]
            rcases eq_or_ne t (twHasChild K) with rfl | hnh
            · rw [Function.update_self, hT2_lt4 (twHasChild K) (by simp)]
              have hbase : tr u (twHasChild K) = hcP u := by simp [tr]
              rw [hbase, hhc_upd]; simp [tr]
            · rw [Function.update_of_ne hnh, hT2_lt4 t (by omega)]
              by_cases h0 : t.val = 0
              · have ht : t = twX K := Fin.ext h0; subst ht; simp [tr]
              · have ht : t = twDel K := by
                  ext; simp
                  have h2 : t.val ≠ 2 := fun h ↦ hnh (Fin.ext h)
                  have h3 : t.val ≠ 3 := fun h ↦ hnu (Fin.ext h)
                  omega
                subst ht; simp [tr]
      rw [hend] at hMend
      refine ⟨k, hk, hMend, fun β hle hlt ↦ ?_⟩
      obtain ⟨hs, hi, ho, h0, hfl, hot, hsame, hge⟩ := hseg β hle hlt
      refine ⟨⟨hs, hi, ho, h0, hfl, fun i ↦ by
          simpa [tr] using hot (twX K) (by simp) (twX_ne_twHasChild K) i⟩,
        fun v ↦ by simpa [tr] using hot (twDel K) (by simp) (twDel_ne_twHasChild K) v,
        fun p ↦ ?_⟩
      by_cases hp : p = code s₀
      · subst hp
        have h1 : hcP u (code s₀) ≤ (M.toITTM3.evalConfig (unaryTape x) β).scratchTape
            (5 + (K + 6) * code s₀ + 2) := by simpa [tr] using hge (by simp)
        have hhi : hcP (u + 1) (code s₀) = true := by rw [← hhc_upd, Function.update_self]
        rw [hhi]; exact ⟨h1, Bool.le_true _⟩
      · have h1 : (M.toITTM3.evalConfig (unaryTape x) β).scratchTape (5 + (K + 6) * p + 2) =
            hcP u p := by simpa [tr] using hsame (by simp) p hp
        have hhi : hcP (u + 1) p = hcP u p := by rw [← hhc_upd, Function.update_of_ne hp]
        rw [h1, hhi]; exact ⟨le_rfl, le_rfl⟩

private lemma run_mark_phase {K rootCode : ℕ}
    {pInTree pIsNonEmpty pParent : RegProg (K + 2)}
    {outInTree outNonEmpty outParent : Fin (K + 2)}
    {T : ℕ → Descriptive.tree ℕ} {code : List ℕ → ℕ}
    (hcode : Function.Injective code)
    (hNonEmpty : ∀ u : ℕ, ∃ regs' : Fin (K + 2) → ℕ,
      pIsNonEmpty.Eval (fun r ↦ if r.val = 0 then u else 0) regs' ∧
      (regs' outNonEmpty ≠ 0 ↔ ∃ s : List ℕ, s ≠ [] ∧ code s = u))
    (hParent : ∀ u : ℕ, ∃ regs' : Fin (K + 2) → ℕ,
      pParent.Eval (fun r ↦ if r.val = 0 then u else 0) regs' ∧
      ∀ (s : List ℕ) (a : ℕ), code (s ++ [a]) = u → regs' outParent = code s)
    {x : ℕ} {α L₀ : Ordinal.{0}} :
    let M := treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent outInTree outNonEmpty outParent
    let d := twDelAt (T x) code α
    let hc := twHasChildBool (T x) code d
    M.toITTM3.evalConfig (unaryTape x) L₀ =
      ⟨.limit, 0, tcmWallTape,
        tcmEncodedTape (twRoundTracks K x d) (twFlags true true false false), unaryTape 0⟩ →
    d rootCode = false →
    RoundTrace M (unaryTape x) L₀ (L₀ + Ordinal.omega0 * 2) x d d ∧
    M.toITTM3.evalConfig (unaryTape x) (L₀ + Ordinal.omega0 * 2) =
      ⟨.limit, 0, tcmWallTape,
        tcmEncodedTape (twMarkTracks K x d hc) (twFlags true true true false), unaryTape 0⟩ := by
  intro M d hc hL hroot
  obtain ⟨hMd, hsegd⟩ := M.step_limDispatch (unaryTape x) hL
  have hdisp : M.limDispatch (twFlags true true false false) = .wipeDoneClearFlag := rfl
  rw [hdisp] at hMd
  obtain ⟨k₁, _, hM₁, hseg₁⟩ := M.step_setFlag (unaryTape x) hMd rfl
  have hfl1 : Function.update (twFlags true true false false) tfWiping false =
      twFlags true false false false := by ext j; fin_cases j <;> rfl
  rw [hfl1] at hM₁
  obtain ⟨k₂, _, hM₂, hseg₂⟩ := M.step_readFlag (unaryTape x) hM₁ rfl
  simp only [twFlags_tfMarkDone, Bool.false_eq_true, ↓reduceIte] at hM₂
  have hstart := (run_loadRoot (unaryTape x) hM₂ (by simp [unaryTape_zero])).trans fun _ hM₃ ↦
    (TWRun.of_readBit hM₃ rfl (Function.update_self _ _ _)).trans fun _ hM₄ ↦ by
      have hbit : Function.update (twRoundTracks K x d) (twU K) (unaryTape rootCode) (twDel K)
          rootCode = false := by simpa using hroot
      rw [hbit] at hM₄; simp only [Bool.false_eq_true, ↓reduceIte] at hM₄
      exact run_clear M (unaryTape x) (by simp) rfl rootCode hM₄ (Function.update_self _ _ _)
  obtain ⟨k₃, hM₃, _, hseg₃⟩ := hstart
  let hit (v p : ℕ) : Prop := ∃ (s : List ℕ) (a : ℕ),
    s ++ [a] ∈ T x ∧ code (s ++ [a]) = v ∧ code s = p ∧ d v = false
  let hcP (n : ℕ) (p : ℕ) : Bool := @decide (∃ v < n, hit v p) (Classical.propDecidable _)
  let tr (n : ℕ) : Fin (K + 6) → ℕ → Bool :=
    Function.update (twMarkTracks K x d (hcP n)) (twU K) (unaryTape n)
  have htr0 : Function.update (Function.update (twRoundTracks K x d) (twU K) (unaryTape rootCode))
      (twU K) (unaryTape 0) = tr 0 := by
    rw [Function.update_idem]; ext t i
    by_cases h0 : t.val = 0
    · have ht : t = twX K := Fin.ext h0; subst ht; simp [tr]
    · by_cases h1 : t.val = 1
      · have ht : t = twDel K := Fin.ext h1; subst ht; simp [tr]
      · by_cases h2 : t.val = 2
        · have ht : t = twHasChild K := Fin.ext h2; subst ht; simp [tr, hcP]
        · by_cases h3 : t.val = 3
          · have ht : t = twU K := Fin.ext h3; subst ht; simp [tr]
          · have ht : t = twReg K ⟨t.val - 4, by omega⟩ := by ext; simp; omega
            rw [ht]; simp [tr]
  rw [htr0] at hM₃
  let kpre : ℕ := TCMMachine.limDispatchSteps 4 + k₁ + k₂ + k₃
  have hM₃' : M.Matches (unaryTape x) (L₀ + (kpre : Ordinal.{0})) .markReadDel (tr 0)
      (twFlags true false false false) := by
    simpa only [kpre, Nat.cast_add, add_assoc] using hM₃
  have hrt_pre : RoundTrace M (unaryTape x) L₀ (L₀ + (kpre : Ordinal.{0})) x d d := by
    have ha := RoundTrace.of_const (d := d) rfl (twRoundTracks_twX K x d)
      (twRoundTracks_twDel K x d) hsegd
    have hb := RoundTrace.of_flagMod (j := tfWiping) (by decide) (d := d) rfl
      (twRoundTracks_twX K x d) (twRoundTracks_twDel K x d)
      (fun β h1 h2 ↦ let ⟨s, i, o, _, sc⟩ := hseg₁ β h1 h2; ⟨s, i, o, sc⟩)
    have hc' := RoundTrace.of_const (d := d) rfl (twRoundTracks_twX K x d)
      (twRoundTracks_twDel K x d) hseg₂
    have hd' : RoundTrace M (unaryTape x) _ _ x d d := fun γ h1 h2 ↦ by
      obtain ⟨hs, hi, ho, h0, hfl, htr⟩ := hseg₃ γ h1 h2
      exact ⟨hs, hi, ho, h0, hfl tfInited,
        fun i ↦ by simpa using htr (twX K) (by simp) i,
        fun u ↦ by
          have h : (M.toITTM3.evalConfig (unaryTape x) γ).scratchTape (5 + (K + 6) * u + 1) =
              d u := by simpa using htr (twDel K) (by simp) u
          rw [h]; exact ⟨le_rfl, le_rfl⟩⟩
    simpa only [kpre, Nat.cast_add, add_assoc] using ((ha.trans hb).trans hc').trans hd'
  obtain ⟨seq, hseq0, hseqInc, _, hseqSeg⟩ := omegaLoop_exists (a := L₀ + (kpre : Ordinal.{0}))
    (P := fun u γ ↦ M.Matches (unaryTape x) γ .markReadDel (tr u) (twFlags true false false false))
    (Q := fun u a b ↦ ∀ β, a ≤ β → β < b →
      LoopFrame M x (twFlags true false false false) β ∧
      (∀ v : ℕ, (M.toITTM3.evalConfig (unaryTape x) β).scratchTape (5 + (K + 6) * v + 1) = d v) ∧
      (∀ p : ℕ, hcP u p ≤ (M.toITTM3.evalConfig (unaryTape x) β).scratchTape (5 + (K + 6) * p + 2) ∧
        (M.toITTM3.evalConfig (unaryTape x) β).scratchTape (5 + (K + 6) * p + 2) ≤ hcP (u + 1) p))
    hM₃' (fun u _ hM ↦ run_mark_step hcode hNonEmpty hParent x α u hM)
  have hadd_om : L₀ + (kpre : Ordinal.{0}) + Ordinal.omega0 = L₀ + Ordinal.omega0 :=
    add_natCast_add_omega0 L₀ kpre
  have hframe₁ : ∀ β, L₀ + (kpre : Ordinal.{0}) ≤ β → β < L₀ + Ordinal.omega0 →
      LoopFrame M x (twFlags true false false false) β := fun β hle hlt ↦ by
    obtain ⟨m, hm1, hm2⟩ := omegaLoop_cover hseq0 hseqInc hle (hadd_om.symm ▸ hlt)
    exact (hseqSeg m β hm1 hm2).1
  have hrt_mark : RoundTrace M (unaryTape x) (L₀ + (kpre : Ordinal.{0}))
      (L₀ + Ordinal.omega0) x d d := fun β hle hlt ↦ by
    obtain ⟨m, hm1, hm2⟩ := omegaLoop_cover hseq0 hseqInc hle (hadd_om.symm ▸ hlt)
    obtain ⟨⟨hs, hi, ho, h0, hfl, hx⟩, hd', _⟩ := hseqSeg m β hm1 hm2
    exact ⟨hs, hi, ho, h0, hfl tfInited, hx, fun u ↦ by rw [hd' u]; exact ⟨le_rfl, le_rfl⟩⟩
  have hL1 : Order.IsSuccLimit (L₀ + Ordinal.omega0) :=
    Ordinal.isSuccLimit_add L₀ Ordinal.isSuccLimit_omega0
  have hpre_lt : L₀ + (kpre : Ordinal.{0}) < L₀ + Ordinal.omega0 :=
    (add_lt_add_iff_left L₀).mpr (Ordinal.natCast_lt_omega0 kpre)
  obtain ⟨hcfg₁, hF₁, hTX₁⟩ := limit_evalConfig_of_loopFrame M hL1 hpre_lt hframe₁
  set scr₁ := (M.toITTM3.evalConfig (unaryTape x) (L₀ + Ordinal.omega0)).scratchTape
  set T₁ : Fin (K + 6) → ℕ → Bool := fun t i ↦ scr₁ (5 + (K + 6) * i + t.val)
  set F₁ : Fin 4 → Bool := fun j ↦ scr₁ (1 + j.val)
  have hTD₁ : T₁ (twDel K) = d := funext fun u ↦
    M.toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq _ hL1 (5 + (K + 6) * u + 1)
      ⟨_, hpre_lt, fun β h1 h2 ↦
        le_antisymm ((hrt_mark β h1 h2).2.2.2.2.2.2 u).2 ((hrt_mark β h1 h2).2.2.2.2.2.2 u).1⟩
  have hTH₁ : T₁ (twHasChild K) = hc := funext fun p ↦ by
    cases hcp : hc p with
    | true =>
      obtain ⟨s, a, hmem, hcs, hdf⟩ := (twHasChildBool_eq_true_iff (T x) code d p).mp hcp
      let u₀ := code (s ++ [a])
      have hlt_u : L₀ + (kpre : Ordinal.{0}) + (seq (u₀ + 1) : Ordinal.{0}) <
          L₀ + Ordinal.omega0 := by
        rw [add_assoc, ← Nat.cast_add]
        exact (add_lt_add_iff_left L₀).mpr (Ordinal.natCast_lt_omega0 _)
      refine M.toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq _ hL1
        (5 + (K + 6) * p + 2) ⟨_, hlt_u, fun β h1 h2 ↦ ?_⟩
      obtain ⟨m, hm1, hm2⟩ := omegaLoop_cover hseq0 hseqInc (le_self_add.trans h1)
        (hadd_om.symm ▸ h2)
      have hhc_true : hcP m p = true := by
        simp only [hcP, decide_eq_true_eq]
        exact ⟨u₀, omegaLoop_index_gt hseqInc h1 hm2, s, a, hmem, rfl, hcs, hdf⟩
      exact le_antisymm (Bool.le_true _) (hhc_true ▸ ((hseqSeg m β hm1 hm2).2.2 p).1)
    | false =>
      refine M.toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq _ hL1
        (5 + (K + 6) * p + 2) ⟨_, hpre_lt, fun β h1 h2 ↦ ?_⟩
      obtain ⟨m, hm1, hm2⟩ := omegaLoop_cover hseq0 hseqInc h1 (hadd_om.symm ▸ h2)
      have hhc_false : hcP (m + 1) p = false := by
        rw [Bool.eq_false_iff, ne_eq]; simp only [hcP, decide_eq_true_eq]
        rintro ⟨v, _, s, a, hmem, hca, hcs, hdf⟩
        have ht : hc p = true := (twHasChildBool_eq_true_iff (T x) code d p).mpr
          ⟨s, a, hmem, hcs, hca.symm ▸ hdf⟩
        rw [hcp] at ht; exact Bool.false_ne_true ht
      exact le_antisymm (hhc_false ▸ ((hseqSeg m β hm1 hm2).2.2 p).2) (Bool.false_le _)
  obtain ⟨hMd₁, hsegd₁⟩ := M.step_limDispatch (unaryTape x) hcfg₁
  have hdisp₁ : M.limDispatch F₁ = .markDoneSetFlag := by rw [hF₁]; rfl
  rw [hdisp₁, hF₁] at hMd₁
  obtain ⟨ka, _, hMa, hsega⟩ := M.step_setFlag (unaryTape x) hMd₁ rfl
  obtain ⟨kb, _, hMb, hsegb⟩ := M.step_setFlag (unaryTape x) hMa rfl
  have hflb : Function.update (Function.update (twFlags true false false false) tfMarkDone true)
      tfWiping true = twFlags true true true false := by ext j; fin_cases j <;> rfl
  rw [hflb] at hMb
  have hsw := M.step_sweepClear (unaryTape x) hMb rfl
  have hrt_sw := RoundTrace.of_sweep M (unaryTape x) hMb rfl (twMaskMark_twX K)
    (twMaskMark_twDel K) rfl hTX₁ hTD₁
  have htime : L₀ + Ordinal.omega0 + (TCMMachine.limDispatchSteps 4 : Ordinal.{0}) +
      (ka : Ordinal.{0}) + (kb : Ordinal.{0}) + Ordinal.omega0 = L₀ + Ordinal.omega0 * 2 := by
    rw [add_assoc (L₀ + Ordinal.omega0), add_assoc (L₀ + Ordinal.omega0), ← Nat.cast_add,
      ← Nat.cast_add, add_natCast_add_omega0, add_assoc, ← Ordinal.mul_two]
  refine ⟨?_, by rw [← htime, hsw.2.2, maskMark_eq hTX₁ hTD₁ hTH₁]⟩
  have hrt_d1 := RoundTrace.of_const (d := d) (by rw [hF₁]; rfl) hTX₁ hTD₁ hsegd₁
  have hrt_a := RoundTrace.of_flagMod (j := tfMarkDone) (by decide) (d := d) rfl hTX₁ hTD₁
    (fun β h1 h2 ↦ let ⟨s, i, o, _, sc⟩ := hsega β h1 h2; ⟨s, i, o, sc⟩)
  have hrt_b := RoundTrace.of_flagMod (j := tfWiping) (by decide) (d := d) rfl hTX₁ hTD₁
    (fun β h1 h2 ↦ let ⟨s, i, o, _, sc⟩ := hsegb β h1 h2; ⟨s, i, o, sc⟩)
  rw [← htime]
  exact (hrt_pre.trans hrt_mark).trans (((hrt_d1.trans hrt_a).trans hrt_b).trans hrt_sw)

private lemma run_prune_step {K rootCode : ℕ}
    {pInTree pIsNonEmpty pParent : RegProg (K + 2)}
    {outInTree outNonEmpty outParent : Fin (K + 2)}
    {T : ℕ → Descriptive.tree ℕ} {code : List ℕ → ℕ}
    (x : ℕ) (α : Ordinal.{0}) (p : ℕ) {γ₀ : Ordinal.{0}} :
    let M := treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent outInTree outNonEmpty outParent
    let d := twDelAt (T x) code α
    let hc := twHasChildBool (T x) code d
    let d' := twDelAt (T x) code (α + 1)
    let dP (n : ℕ) : ℕ → Bool := fun v ↦ if v < n then d' v else d v
    let tr (n : ℕ) : Fin (K + 6) → ℕ → Bool :=
      Function.update (twMarkTracks K x (dP n) hc) (twU K) (unaryTape n)
    M.Matches (unaryTape x) γ₀ .pruneReadDel (tr p) (twFlags true false true false) →
    ∃ k : ℕ, 0 < k ∧
      M.Matches (unaryTape x) (γ₀ + (k : Ordinal.{0})) .pruneReadDel
        (tr (p + 1)) (twFlags true false true false) ∧
      ∀ β, γ₀ ≤ β → β < γ₀ + (k : Ordinal.{0}) →
        LoopFrame M x (twFlags true false true false) β ∧
        (∀ v : ℕ, d v ≤ (M.toITTM3.evalConfig (unaryTape x) β).scratchTape (5 + (K + 6) * v + 1) ∧
          (M.toITTM3.evalConfig (unaryTape x) β).scratchTape (5 + (K + 6) * v + 1) ≤ d' v) ∧
        (∀ v < p, (M.toITTM3.evalConfig (unaryTape x) β).scratchTape (5 + (K + 6) * v + 1) =
          d' v) := by
  intro M d hc d' dP tr hM
  have hd_le : ∀ v, d v ≤ d' v := fun v ↦ twDelAt_le_mono (T x) code (Order.le_succ α) v
  have hdP_bounds : ∀ v, d v ≤ dP p v ∧ dP p v ≤ d' v := fun v ↦ by
    dsimp only [dP]; split_ifs
    · exact ⟨hd_le v, le_rfl⟩
    · exact ⟨le_rfl, hd_le v⟩
  have hread := TWRun.of_readBit hM rfl (v := p) (by simp [tr])
  have hdp_val : tr p (twDel K) p = d p := by simp [tr, dP]
  rw [hdp_val] at hread
  cases hdp : d p with
  | true =>
    simp only [hdp, ↓reduceIte] at hread
    have hd'_p : d' p = true := by
      dsimp only [d']; rw [twDelAt_succ]; change (d p || !hc p) = true; rw [hdp]; rfl
    have hdP_eq : dP (p + 1) = dP p := by
      ext v; dsimp only [dP]
      by_cases hvp : v = p
      · subst hvp; simp [hdp, hd'_p]
      · simp [show v < p + 1 ↔ v < p by omega]
    obtain ⟨k, hk, hMend, hseg⟩ := hread.trans_inc (r := twU K) (v := p) (by simp) rfl
      (by simp [tr])
    rw [show Function.update (tr p) (twU K) (unaryTape (p + 1)) = tr (p + 1) by
      simp [tr, hdP_eq]] at hMend
    refine ⟨k, hk, hMend, fun β hle hlt ↦ ?_⟩
    obtain ⟨hs, hi, ho, h0, hfl, htr'⟩ := hseg β hle hlt
    exact ⟨⟨hs, hi, ho, h0, hfl, fun i ↦ by simpa [tr] using htr' (twX K) (by simp) i⟩,
      fun v ↦ by
        have h : (M.toITTM3.evalConfig (unaryTape x) β).scratchTape (5 + (K + 6) * v + 1) =
            dP p v := by simpa [tr] using htr' (twDel K) (by simp) v
        rw [h]; exact hdP_bounds v,
      fun v hv ↦ by simpa [tr, dP, hv] using htr' (twDel K) (by simp) v⟩
  | false =>
    simp only [hdp, Bool.false_eq_true, ↓reduceIte] at hread
    have hread2 := hread.trans fun _ hM₁ ↦ TWRun.of_readBit hM₁ rfl (v := p) (by simp [tr])
    have hhcp_val : tr p (twHasChild K) p = hc p := by simp [tr]
    rw [hhcp_val] at hread2
    cases hhcp : hc p with
    | true =>
      simp only [hhcp, ↓reduceIte] at hread2
      have hd'_p : d' p = false := by
        dsimp only [d']; rw [twDelAt_succ]; change (d p || !hc p) = false; rw [hdp, hhcp]; rfl
      have hdP_eq : dP (p + 1) = dP p := by
        ext v; dsimp only [dP]
        by_cases hvp : v = p
        · subst hvp; simp [hdp, hd'_p]
        · simp [show v < p + 1 ↔ v < p by omega]
      obtain ⟨k, hk, hMend, hseg⟩ := hread2.trans_inc (r := twU K) (v := p) (by simp) rfl
        (by simp [tr])
      rw [show Function.update (tr p) (twU K) (unaryTape (p + 1)) = tr (p + 1) by
        simp [tr, hdP_eq]] at hMend
      refine ⟨k, hk, hMend, fun β hle hlt ↦ ?_⟩
      obtain ⟨hs, hi, ho, h0, hfl, htr'⟩ := hseg β hle hlt
      exact ⟨⟨hs, hi, ho, h0, hfl, fun i ↦ by simpa [tr] using htr' (twX K) (by simp) i⟩,
        fun v ↦ by
          have h : (M.toITTM3.evalConfig (unaryTape x) β).scratchTape (5 + (K + 6) * v + 1) =
              dP p v := by simpa [tr] using htr' (twDel K) (by simp) v
          rw [h]; exact hdP_bounds v,
        fun v hv ↦ by simpa [tr, dP, hv] using htr' (twDel K) (by simp) v⟩
    | false =>
      simp only [hhcp, Bool.false_eq_true, ↓reduceIte] at hread2
      have hd'_p : d' p = true := by
        dsimp only [d']; rw [twDelAt_succ]; change (d p || !hc p) = true; rw [hdp, hhcp]; rfl
      obtain ⟨k, hk, hMend, hseg⟩ := hread2.trans_writeBit_inc (t := twDel K) (r := twU K)
        (v := p) (u := p) rfl (by simp [tr]) (fun _ hMw ↦ TWRun.refl hMw) rfl (by simp [tr])
      have hend : Function.update (Function.update (tr p) (twDel K)
          (Function.update (tr p (twDel K)) p true)) (twU K) (unaryTape (p + 1)) = tr (p + 1) := by
        ext t i
        rcases eq_or_ne t (twU K) with rfl | hnu
        · simp [tr]
        · rw [Function.update_of_ne hnu]
          rcases eq_or_ne t (twDel K) with rfl | hnd
          · rw [Function.update_self]
            by_cases hip : i = p
            · subst hip; simp [tr, dP, hd'_p]
            · rw [Function.update_of_ne hip]
              simp [tr, dP, show i ≤ p ↔ i < p by omega]
          · rw [Function.update_of_ne hnd]
            by_cases h0 : t.val = 0
            · have ht : t = twX K := Fin.ext h0; subst ht; simp [tr]
            · by_cases h2 : t.val = 2
              · have ht : t = twHasChild K := Fin.ext h2; subst ht; simp [tr]
              · have ht : t = twReg K ⟨t.val - 4, by
                    have h1 : t.val ≠ 1 := fun h ↦ hnd (Fin.ext h)
                    have h3 : t.val ≠ 3 := fun h ↦ hnu (Fin.ext h)
                    omega⟩ := by
                  ext; simp
                  have h1 : t.val ≠ 1 := fun h ↦ hnd (Fin.ext h)
                  have h3 : t.val ≠ 3 := fun h ↦ hnu (Fin.ext h)
                  omega
                rw [ht]; simp [tr]
      rw [hend] at hMend
      refine ⟨k, hk, hMend, fun β hle hlt ↦ ?_⟩
      obtain ⟨hs, hi, ho, h0, hfl, hot, hsame, _⟩ := hseg β hle hlt
      refine ⟨⟨hs, hi, ho, h0, hfl, fun i ↦ by
          simpa [tr] using hot (twX K) (by simp) (twX_ne_twDel K) i⟩,
        fun v ↦ ?_, fun v hv ↦ ?_⟩
      · by_cases hvp : v = p
        · subst hvp; rw [hdp, hd'_p]; exact ⟨Bool.false_le _, Bool.le_true _⟩
        · have h : (M.toITTM3.evalConfig (unaryTape x) β).scratchTape (5 + (K + 6) * v + 1) =
              dP p v := by simpa [tr] using hsame (by simp) v hvp
          rw [h]; exact hdP_bounds v
      · simpa [tr, dP, hv] using hsame (by simp) v (by omega)

private lemma run_prune_phase {K rootCode : ℕ}
    {pInTree pIsNonEmpty pParent : RegProg (K + 2)}
    {outInTree outNonEmpty outParent : Fin (K + 2)}
    {T : ℕ → Descriptive.tree ℕ} {code : List ℕ → ℕ}
    {x : ℕ} {α L₂ : Ordinal.{0}} :
    let M := treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent outInTree outNonEmpty outParent
    let d := twDelAt (T x) code α
    let hc := twHasChildBool (T x) code d
    let d' := twDelAt (T x) code (α + 1)
    M.toITTM3.evalConfig (unaryTape x) L₂ =
      ⟨.limit, 0, tcmWallTape,
        tcmEncodedTape (twMarkTracks K x d hc) (twFlags true true true false), unaryTape 0⟩ →
    RoundTrace M (unaryTape x) L₂ (L₂ + Ordinal.omega0 * 2) x d d' ∧
    (∃ δ, L₂ ≤ δ ∧ δ < L₂ + Ordinal.omega0 * 2 ∧
      (M.toITTM3.evalConfig (unaryTape x) δ).scratchTape (1 + tfMacro.val) = true) ∧
    M.toITTM3.evalConfig (unaryTape x) (L₂ + Ordinal.omega0 * 2) =
      ⟨.limit, 0, tcmWallTape,
        tcmEncodedTape (twRoundTracks K x d') (twFlags true true false false), unaryTape 0⟩ := by
  intro M d hc d' hL
  have hd_le : ∀ u, d u ≤ d' u := fun u ↦ twDelAt_le_mono (T x) code (Order.le_succ α) u
  obtain ⟨hMd, hsegd⟩ := M.step_limDispatch (unaryTape x) hL
  have hdisp : M.limDispatch (twFlags true true true false) = .wipeDoneClearFlag := rfl
  rw [hdisp] at hMd
  obtain ⟨k₁, _, hM₁, hseg₁⟩ := M.step_setFlag (unaryTape x) hMd rfl
  have hfl1 : Function.update (twFlags true true true false) tfWiping false =
      twFlags true false true false := by ext j; fin_cases j <;> rfl
  rw [hfl1] at hM₁
  obtain ⟨k₂, _, hM₂, hseg₂⟩ := M.step_readFlag (unaryTape x) hM₁ rfl
  simp only [twFlags_tfMarkDone, ↓reduceIte] at hM₂
  let dP (n : ℕ) : ℕ → Bool := fun v ↦ if v < n then d' v else d v
  let tr (n : ℕ) : Fin (K + 6) → ℕ → Bool :=
    Function.update (twMarkTracks K x (dP n) hc) (twU K) (unaryTape n)
  have htr0 : twMarkTracks K x d hc = tr 0 := by
    ext t i
    by_cases h0 : t.val = 0
    · have ht : t = twX K := Fin.ext h0; subst ht; simp [tr]
    · by_cases h1 : t.val = 1
      · have ht : t = twDel K := Fin.ext h1; subst ht; simp [tr, dP]
      · by_cases h2 : t.val = 2
        · have ht : t = twHasChild K := Fin.ext h2; subst ht; simp [tr]
        · by_cases h3 : t.val = 3
          · have ht : t = twU K := Fin.ext h3; subst ht; simp [tr]
          · have ht : t = twReg K ⟨t.val - 4, by omega⟩ := by ext; simp; omega
            rw [ht]; simp [tr]
  rw [htr0] at hM₂
  let kpre : ℕ := TCMMachine.limDispatchSteps 4 + k₁ + k₂
  have hM₂' : M.Matches (unaryTape x) (L₂ + (kpre : Ordinal.{0})) .pruneReadDel (tr 0)
      (twFlags true false true false) := by simpa only [kpre, Nat.cast_add, add_assoc] using hM₂
  have hrt_pre : RoundTrace M (unaryTape x) L₂ (L₂ + (kpre : Ordinal.{0})) x d d' := by
    have ha := RoundTrace.of_const (d := d) rfl (twMarkTracks_twX K x d hc)
      (twMarkTracks_twDel K x d hc) hsegd
    have hb := RoundTrace.of_flagMod (j := tfWiping) (by decide) (d := d) rfl
      (twMarkTracks_twX K x d hc) (twMarkTracks_twDel K x d hc)
      (fun β h1 h2 ↦ let ⟨s, i, o, _, sc⟩ := hseg₁ β h1 h2; ⟨s, i, o, sc⟩)
    have hc' := RoundTrace.of_const (d := d) rfl (twMarkTracks_twX K x d hc)
      (twMarkTracks_twDel K x d hc) hseg₂
    simpa only [kpre, Nat.cast_add, add_assoc] using
      ((ha.trans hb).trans hc').mono (fun _ ↦ le_rfl) hd_le
  obtain ⟨seq, hseq0, hseqInc, _, hseqSeg⟩ := omegaLoop_exists (a := L₂ + (kpre : Ordinal.{0}))
    (P := fun p γ ↦ M.Matches (unaryTape x) γ .pruneReadDel (tr p) (twFlags true false true false))
    (Q := fun p a b ↦ ∀ β, a ≤ β → β < b →
      LoopFrame M x (twFlags true false true false) β ∧
      (∀ v : ℕ, d v ≤ (M.toITTM3.evalConfig (unaryTape x) β).scratchTape (5 + (K + 6) * v + 1) ∧
        (M.toITTM3.evalConfig (unaryTape x) β).scratchTape (5 + (K + 6) * v + 1) ≤ d' v) ∧
      (∀ v < p, (M.toITTM3.evalConfig (unaryTape x) β).scratchTape (5 + (K + 6) * v + 1) = d' v))
    hM₂' (fun p _ hM ↦ run_prune_step x α p hM)
  have hadd_om : L₂ + (kpre : Ordinal.{0}) + Ordinal.omega0 = L₂ + Ordinal.omega0 :=
    add_natCast_add_omega0 L₂ kpre
  have hframe₃ : ∀ β, L₂ + (kpre : Ordinal.{0}) ≤ β → β < L₂ + Ordinal.omega0 →
      LoopFrame M x (twFlags true false true false) β := fun β hle hlt ↦ by
    obtain ⟨m, hm1, hm2⟩ := omegaLoop_cover hseq0 hseqInc hle (hadd_om.symm ▸ hlt)
    exact (hseqSeg m β hm1 hm2).1
  have hrt_pr : RoundTrace M (unaryTape x) (L₂ + (kpre : Ordinal.{0}))
      (L₂ + Ordinal.omega0) x d d' := fun β hle hlt ↦ by
    obtain ⟨m, hm1, hm2⟩ := omegaLoop_cover hseq0 hseqInc hle (hadd_om.symm ▸ hlt)
    obtain ⟨⟨hs, hi, ho, h0, hfl, hx⟩, hd', _⟩ := hseqSeg m β hm1 hm2
    exact ⟨hs, hi, ho, h0, hfl tfInited, hx, hd'⟩
  have hL3 : Order.IsSuccLimit (L₂ + Ordinal.omega0) :=
    Ordinal.isSuccLimit_add L₂ Ordinal.isSuccLimit_omega0
  have hpre_lt : L₂ + (kpre : Ordinal.{0}) < L₂ + Ordinal.omega0 :=
    (add_lt_add_iff_left L₂).mpr (Ordinal.natCast_lt_omega0 kpre)
  obtain ⟨hcfg₃, hF₃, hTX₃⟩ := limit_evalConfig_of_loopFrame M hL3 hpre_lt hframe₃
  set scr₃ := (M.toITTM3.evalConfig (unaryTape x) (L₂ + Ordinal.omega0)).scratchTape
  set T₃ : Fin (K + 6) → ℕ → Bool := fun t i ↦ scr₃ (5 + (K + 6) * i + t.val)
  set F₃ : Fin 4 → Bool := fun j ↦ scr₃ (1 + j.val)
  have hTD₃ : T₃ (twDel K) = d' := funext fun v ↦ by
    have hlt_v : L₂ + (kpre : Ordinal.{0}) + (seq (v + 1) : Ordinal.{0}) <
        L₂ + Ordinal.omega0 := by
      rw [add_assoc, ← Nat.cast_add]
      exact (add_lt_add_iff_left L₂).mpr (Ordinal.natCast_lt_omega0 _)
    exact M.toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq _ hL3
      (5 + (K + 6) * v + 1) ⟨_, hlt_v, fun β h1 h2 ↦ by
        obtain ⟨m, hm1, hm2⟩ := omegaLoop_cover hseq0 hseqInc (le_self_add.trans h1)
          (hadd_om.symm ▸ h2)
        exact (hseqSeg m β hm1 hm2).2.2 v (omegaLoop_index_gt hseqInc h1 hm2)⟩
  obtain ⟨hMd₃, hsegd₃⟩ := M.step_limDispatch (unaryTape x) hcfg₃
  have hdisp₃ : M.limDispatch F₃ = .pruneDoneFlashMacro := by rw [hF₃]; rfl
  rw [hdisp₃, hF₃] at hMd₃
  obtain ⟨ka, _, hMa, ⟨δ, hδ1, hδ2, hδscr⟩, hsega⟩ := M.step_flashFlag (unaryTape x) hMd₃ rfl
  have hfla : Function.update (twFlags true false true false) tfMacro false =
      twFlags true false true false := by ext j; fin_cases j <;> rfl
  rw [hfla] at hMa
  obtain ⟨kb, _, hMb, hsegb⟩ := M.step_setFlag (unaryTape x) hMa rfl
  obtain ⟨kc, _, hMc, hsegc⟩ := M.step_setFlag (unaryTape x) hMb rfl
  have hflc : Function.update (Function.update (twFlags true false true false) tfMarkDone false)
      tfWiping true = twFlags true true false false := by ext j; fin_cases j <;> rfl
  rw [hflc] at hMc
  have hsw := M.step_sweepClear (unaryTape x) hMc rfl
  have hrt_sw := RoundTrace.of_sweep M (unaryTape x) hMc rfl (twMaskRound_twX K)
    (twMaskRound_twDel K) rfl hTX₃ hTD₃
  have htime : L₂ + Ordinal.omega0 + (TCMMachine.limDispatchSteps 4 : Ordinal.{0}) +
      (ka : Ordinal.{0}) + (kb : Ordinal.{0}) + (kc : Ordinal.{0}) + Ordinal.omega0 =
      L₂ + Ordinal.omega0 * 2 := by
    rw [add_assoc (L₂ + Ordinal.omega0), add_assoc (L₂ + Ordinal.omega0),
      add_assoc (L₂ + Ordinal.omega0), ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add,
      add_natCast_add_omega0, add_assoc, ← Ordinal.mul_two]
  have hrt_tail : RoundTrace M (unaryTape x) (L₂ + Ordinal.omega0)
      (L₂ + Ordinal.omega0 * 2) x d' d' := by
    have hr0 := RoundTrace.of_const (d := d') (by rw [hF₃]; rfl) hTX₃ hTD₃ hsegd₃
    have hr1 := RoundTrace.of_flagMod (j := tfMacro) (by decide) (d := d') rfl hTX₃ hTD₃ hsega
    have hr2 := RoundTrace.of_flagMod (j := tfMarkDone) (by decide) (d := d') rfl hTX₃ hTD₃
      (fun β h1 h2 ↦ let ⟨s, i, o, _, sc⟩ := hsegb β h1 h2; ⟨s, i, o, sc⟩)
    have hr3 := RoundTrace.of_flagMod (j := tfWiping) (by decide) (d := d') rfl hTX₃ hTD₃
      (fun β h1 h2 ↦ let ⟨s, i, o, _, sc⟩ := hsegc β h1 h2; ⟨s, i, o, sc⟩)
    rw [← htime]; exact (((hr0.trans hr1).trans hr2).trans hr3).trans hrt_sw
  refine ⟨(hrt_pre.trans hrt_pr).trans (hrt_tail.mono hd_le (fun _ ↦ le_rfl)),
    ⟨δ, (le_self_add.trans le_self_add).trans hδ1, ?_, hδscr⟩,
    by rw [← htime, hsw.2.2, maskRound_eq hTX₃ hTD₃]⟩
  calc δ < L₂ + Ordinal.omega0 + (TCMMachine.limDispatchSteps 4 : Ordinal.{0}) +
        (ka : Ordinal.{0}) := hδ2
    _ ≤ L₂ + Ordinal.omega0 + (TCMMachine.limDispatchSteps 4 : Ordinal.{0}) + (ka : Ordinal.{0}) +
          (kb : Ordinal.{0}) + (kc : Ordinal.{0}) := le_self_add.trans le_self_add
    _ < L₂ + Ordinal.omega0 + (TCMMachine.limDispatchSteps 4 : Ordinal.{0}) + (ka : Ordinal.{0}) +
          (kb : Ordinal.{0}) + (kc : Ordinal.{0}) + Ordinal.omega0 :=
        lt_add_of_pos_right _ Ordinal.omega0_pos
    _ = L₂ + Ordinal.omega0 * 2 := htime

private lemma run_outer_limit {K rootCode : ℕ}
    {pInTree pIsNonEmpty pParent : RegProg (K + 2)}
    {outInTree outNonEmpty outParent : Fin (K + 2)}
    {x : ℕ} {d : ℕ → Bool} {L : Ordinal.{0}} :
    let M := treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent outInTree outNonEmpty outParent
    let scrL := (M.toITTM3.evalConfig (unaryTape x) L).scratchTape
    M.toITTM3.evalConfig (unaryTape x) L = ⟨.limit, 0, tcmWallTape, scrL, unaryTape 0⟩ →
    scrL 0 = false →
    scrL (1 + tfInited.val) = true →
    scrL (1 + tfMacro.val) = true →
    (∀ i : ℕ, scrL (5 + (K + 6) * i + 0) = unaryTape x i) →
    (∀ u : ℕ, scrL (5 + (K + 6) * u + 1) = d u) →
    RoundTrace M (unaryTape x) L (L + Ordinal.omega0) x d d ∧
    M.toITTM3.evalConfig (unaryTape x) (L + Ordinal.omega0) =
      ⟨.limit, 0, tcmWallTape,
        tcmEncodedTape (twRoundTracks K x d) (twFlags true true false false), unaryTape 0⟩ := by
  intro M scrL hcfg h0 hfi hfm hx hd
  let TL : Fin (K + 6) → ℕ → Bool := fun t i ↦ scrL (5 + (K + 6) * i + t.val)
  let FL : Fin 4 → Bool := fun j ↦ scrL (1 + j.val)
  have hcfg' : M.toITTM3.evalConfig (unaryTape x) L =
      ⟨.limit, 0, tcmWallTape, tcmEncodedTape TL FL, unaryTape 0⟩ := by
    rw [hcfg, ← tcmEncodedTape_of_zero_false h0]
  have hTX : TL (twX K) = unaryTape x := funext hx
  have hTD : TL (twDel K) = d := funext hd
  have hFLi : FL tfInited = true := hfi
  have hFLm : FL tfMacro = true := hfm
  obtain ⟨hMd, hsegd⟩ := M.step_limDispatch (unaryTape x) hcfg'
  have hdisp : M.limDispatch FL = .outerLimClearMacro := by
    change (if !FL tfInited then _ else if FL tfMacro then _ else _) = _
    rw [hFLi, hFLm]; rfl
  rw [hdisp] at hMd
  obtain ⟨ka, _, hMa, hsega⟩ := M.step_setFlag (unaryTape x) hMd rfl
  obtain ⟨kb, _, hMb, hsegb⟩ := M.step_setFlag (unaryTape x) hMa rfl
  obtain ⟨kc, _, hMc, hsegc⟩ := M.step_setFlag (unaryTape x) hMb rfl
  have hflc : Function.update (Function.update (Function.update FL tfMacro false) tfMarkDone false)
      tfWiping true = twFlags true true false false := by
    ext j; fin_cases j
    · change FL tfInited = true; exact hFLi
    · rfl
    · rfl
    · rfl
  rw [hflc] at hMc
  have hsw := M.step_sweepClear (unaryTape x) hMc rfl
  have hrt_sw := RoundTrace.of_sweep M (unaryTape x) hMc rfl (twMaskRound_twX K)
    (twMaskRound_twDel K) rfl hTX hTD
  have htime : L + (TCMMachine.limDispatchSteps 4 : Ordinal.{0}) + (ka : Ordinal.{0}) +
      (kb : Ordinal.{0}) + (kc : Ordinal.{0}) + Ordinal.omega0 = L + Ordinal.omega0 := by
    rw [add_assoc L, add_assoc L, add_assoc L, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add,
      add_natCast_add_omega0]
  have hr0 := RoundTrace.of_const (d := d) hFLi hTX hTD hsegd
  have hr1 := RoundTrace.of_flagMod (j := tfMacro) (by decide) (d := d) hFLi hTX hTD
    (fun β h1 h2 ↦ let ⟨s, i, o, _, sc⟩ := hsega β h1 h2; ⟨s, i, o, sc⟩)
  have hFLi₁ : Function.update FL tfMacro false tfInited = true := by
    rw [Function.update_of_ne (by decide)]; exact hFLi
  have hr2 := RoundTrace.of_flagMod (j := tfMarkDone) (by decide) (d := d) hFLi₁ hTX hTD
    (fun β h1 h2 ↦ let ⟨s, i, o, _, sc⟩ := hsegb β h1 h2; ⟨s, i, o, sc⟩)
  have hFLi₂ : Function.update (Function.update FL tfMacro false) tfMarkDone false tfInited =
      true := by rw [Function.update_of_ne (by decide)]; exact hFLi₁
  have hr3 := RoundTrace.of_flagMod (j := tfWiping) (by decide) (d := d) hFLi₂ hTX hTD
    (fun β h1 h2 ↦ let ⟨s, i, o, _, sc⟩ := hsegc β h1 h2; ⟨s, i, o, sc⟩)
  exact ⟨by rw [← htime]; exact (((hr0.trans hr1).trans hr2).trans hr3).trans hrt_sw,
    by rw [← htime, hsw.2.2, maskRound_eq hTX hTD]⟩

end PhaseSemantics

section TransfiniteInduction

private noncomputable def twRoundLim : Ordinal.{0} → Ordinal.{0} :=
  fun α ↦ Ordinal.limitRecOn α
    (Ordinal.omega0 * 2)
    (fun _ ih ↦ ih + Ordinal.omega0 * 4)
    (fun lam _ ih ↦ (⨆ β : Set.Iio lam, ih β.1 β.2) + Ordinal.omega0)

private lemma twRoundLim_zero : twRoundLim 0 = Ordinal.omega0 * 2 := by simp [twRoundLim]

private lemma twRoundLim_succ (α : Ordinal.{0}) :
    twRoundLim (α + 1) = twRoundLim α + Ordinal.omega0 * 4 := by simp [twRoundLim]

private lemma twRoundLim_limit {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) :
    twRoundLim lam = (⨆ β : Set.Iio lam, twRoundLim β.1) + Ordinal.omega0 := by
  simp [twRoundLim, Ordinal.limitRecOn_limit _ _ _ _ hlam]

private lemma omega0_mul_two_pos : (0 : Ordinal.{0}) < Ordinal.omega0 * 2 := by
  rw [Ordinal.mul_two]; exact lt_add_of_le_of_pos zero_le Ordinal.omega0_pos

private lemma omega0_mul_four_pos : (0 : Ordinal.{0}) < Ordinal.omega0 * 4 := by
  rw [show (4 : Ordinal.{0}) = 2 + 2 by norm_num, mul_add]
  exact lt_add_of_le_of_pos zero_le omega0_mul_two_pos

private lemma twRoundLim_strictMono : StrictMono twRoundLim := by
  intro α β hlt
  induction β using Ordinal.limitRecOn with
  | zero => exact False.elim (not_lt_of_ge zero_le hlt)
  | add_one β ih =>
    rw [twRoundLim_succ]
    rcases lt_or_eq_of_le (Order.le_of_lt_add_one hlt) with h | rfl
    · exact (ih h).trans (lt_add_of_pos_right _ omega0_mul_four_pos)
    · exact lt_add_of_pos_right _ omega0_mul_four_pos
  | limit lam hlam ih =>
    rw [twRoundLim_limit hlam]
    have h1 : α + 1 < lam := hlam.succ_lt hlt
    calc twRoundLim α < twRoundLim (α + 1) := ih (α + 1) h1 (Order.lt_succ α)
      _ ≤ ⨆ γ : Set.Iio lam, twRoundLim γ.1 :=
          Ordinal.le_iSup (fun γ : Set.Iio lam ↦ twRoundLim γ.1) ⟨α + 1, h1⟩
      _ < (⨆ γ : Set.Iio lam, twRoundLim γ.1) + Ordinal.omega0 :=
          lt_add_of_pos_right _ Ordinal.omega0_pos

private lemma le_twRoundLim (α : Ordinal.{0}) : α ≤ twRoundLim α := by
  induction α using Ordinal.limitRecOn with
  | zero => exact zero_le
  | add_one α ih =>
    rw [twRoundLim_succ]
    exact Order.add_one_le_of_lt (ih.trans_lt (lt_add_of_pos_right _ omega0_mul_four_pos))
  | limit lam hlam ih =>
    rw [twRoundLim_limit hlam]
    refine le_trans ?_ le_self_add
    by_contra hlt; push Not at hlt
    have hsup := Ordinal.le_iSup (fun β : Set.Iio lam ↦ twRoundLim β.1)
      ⟨(⨆ β : Set.Iio lam, twRoundLim β.1) + 1, hlam.succ_lt hlt⟩
    exact not_lt.mpr hsup ((ih _ hlt).trans_lt (twRoundLim_strictMono (Order.lt_succ _)))

private lemma isSuccLimit_iSup_twRoundLim {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) :
    Order.IsSuccLimit (⨆ β : Set.Iio lam, twRoundLim β.1) := by
  rw [Ordinal.isSuccLimit_iff]
  refine ⟨?_, fun γ hγ ↦ ?_⟩
  · have hpos : (0 : Ordinal.{0}) < twRoundLim 0 := by
      rw [twRoundLim_zero]; exact omega0_mul_two_pos
    exact ne_of_gt (hpos.trans_le
      (Ordinal.le_iSup (fun β : Set.Iio lam ↦ twRoundLim β.1) ⟨0, hlam.bot_lt⟩))
  · obtain ⟨⟨β, hβ⟩, hlt⟩ := Ordinal.lt_iSup_iff.mp hγ.lt
    have hβ1 : β + 1 < lam := hlam.succ_lt hβ
    have hsucc : Order.succ γ < twRoundLim (β + 1) := by
      rw [twRoundLim_succ]
      exact (Order.succ_le_of_lt hlt).trans_lt (lt_add_of_pos_right _ omega0_mul_four_pos)
    exact hγ.2 (Order.lt_succ γ)
      (hsucc.trans_le (Ordinal.le_iSup (fun δ : Set.Iio lam ↦ twRoundLim δ.1) ⟨β + 1, hβ1⟩))

private lemma roundInv_of_forall_lt_false {K rootCode : ℕ}
    {pInTree pIsNonEmpty pParent : RegProg (K + 2)}
    {outInTree outNonEmpty outParent : Fin (K + 2)}
    {T : ℕ → Descriptive.tree ℕ} {code : List ℕ → ℕ}
    (hcode : Function.Injective code)
    (hInTree : ∀ x u : ℕ, ∃ regs' : Fin (K + 2) → ℕ,
      pInTree.Eval (fun r ↦ if r.val = 0 then x else if r.val = 1 then u else 0) regs' ∧
      (regs' outInTree ≠ 0 ↔ ∃ s ∈ T x, code s = u))
    (hNonEmpty : ∀ u : ℕ, ∃ regs' : Fin (K + 2) → ℕ,
      pIsNonEmpty.Eval (fun r ↦ if r.val = 0 then u else 0) regs' ∧
      (regs' outNonEmpty ≠ 0 ↔ ∃ s : List ℕ, s ≠ [] ∧ code s = u))
    (hParent : ∀ u : ℕ, ∃ regs' : Fin (K + 2) → ℕ,
      pParent.Eval (fun r ↦ if r.val = 0 then u else 0) regs' ∧
      ∀ (s : List ℕ) (a : ℕ), code (s ++ [a]) = u → regs' outParent = code s)
    (x : ℕ) (α : Ordinal.{0}) :
    let M := treeWellFoundedTCM rootCode pInTree pIsNonEmpty pParent outInTree outNonEmpty outParent
    (∀ β < α, twDelAt (T x) code β rootCode = false) →
    M.toITTM3.evalConfig (unaryTape x) (twRoundLim α) =
      ⟨.limit, 0, tcmWallTape,
        tcmEncodedTape (twRoundTracks K x (twDelAt (T x) code α)) (twFlags true true false false),
        unaryTape 0⟩ ∧
    (∀ β < twRoundLim α, (M.toITTM3.evalConfig (unaryTape x) β).state ≠ .halt) ∧
    (∀ γ ≤ α, RoundTrace M (unaryTape x) (twRoundLim γ) (twRoundLim α) x
      (twDelAt (T x) code γ) (twDelAt (T x) code α)) ∧
    (∀ γ < α, ∃ δ, twRoundLim γ ≤ δ ∧ δ < twRoundLim (γ + 1) ∧
      (M.toITTM3.evalConfig (unaryTape x) δ).scratchTape (1 + tfMacro.val) = true) := by
  intro M
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro _
    obtain ⟨hnh, hcfg⟩ := run_init_phase (rootCode := rootCode) (pIsNonEmpty := pIsNonEmpty)
      (pParent := pParent) (outNonEmpty := outNonEmpty) (outParent := outParent) hInTree x
    rw [twRoundLim_zero]
    refine ⟨hcfg, hnh, fun γ hγ β hle hlt ↦ ?_, fun γ hγ ↦ absurd hγ (not_lt_of_ge zero_le)⟩
    rw [nonpos_iff_eq_zero.mp hγ, twRoundLim_zero] at hle
    exact False.elim (not_lt.mpr hle hlt)
  | add_one α ih =>
    intro hlt
    obtain ⟨hcfg, hnh, htr, hmac⟩ := ih (fun β hβ ↦ hlt β (hβ.trans (Order.lt_succ α)))
    have hrt0 : twDelAt (T x) code α rootCode = false := hlt α (Order.lt_succ α)
    obtain ⟨hrt1, hcfg1⟩ := run_mark_phase hcode hNonEmpty hParent hcfg hrt0
    obtain ⟨hrt2, ⟨δ, hδ1, hδ2, hδscr⟩, hcfg2⟩ := run_prune_phase hcfg1
    have h4 : twRoundLim α + Ordinal.omega0 * 2 + Ordinal.omega0 * 2 = twRoundLim (α + 1) := by
      rw [twRoundLim_succ, add_assoc, ← mul_add]; norm_num
    have hd_le : ∀ u, twDelAt (T x) code α u ≤ twDelAt (T x) code (α + 1) u :=
      fun u ↦ twDelAt_le_mono (T x) code (Order.le_succ α) u
    have hrt_step : RoundTrace M (unaryTape x) (twRoundLim α) (twRoundLim (α + 1)) x
        (twDelAt (T x) code α) (twDelAt (T x) code (α + 1)) := by
      rw [← h4]; exact (hrt1.mono (fun _ ↦ le_rfl) hd_le).trans hrt2
    refine ⟨h4 ▸ hcfg2, fun β hβ ↦ ?_, fun γ hγ β hle hltβ ↦ ?_, fun γ hγ ↦ ?_⟩
    · rcases lt_or_ge β (twRoundLim α) with h1 | h1
      · exact hnh β h1
      · exact (hrt_step β h1 hβ).1
    · rcases lt_or_ge β (twRoundLim α) with h1 | h1
      · have hγα : γ ≤ α := by
          by_contra hgt; push Not at hgt
          have : γ = α + 1 := le_antisymm hγ (Order.add_one_le_of_lt hgt)
          subst this
          exact not_lt.mpr (le_trans (twRoundLim_strictMono.monotone (Order.le_succ α)) hle) h1
        exact (htr γ hγα).mono (fun _ ↦ le_rfl) hd_le β hle h1
      · have hγα : γ ≤ α := by
          by_contra hgt; push Not at hgt
          have : γ = α + 1 := le_antisymm hγ (Order.add_one_le_of_lt hgt)
          subst this; exact not_lt.mpr hle hltβ
        exact hrt_step.mono (fun u ↦ twDelAt_le_mono (T x) code hγα u) (fun _ ↦ le_rfl) β h1 hltβ
    · rcases lt_or_eq_of_le (Order.le_of_lt_add_one hγ) with h1 | rfl
      · exact hmac γ h1
      · exact ⟨δ, le_self_add.trans hδ1, h4 ▸ hδ2, hδscr⟩
  | limit lam hlam ih =>
    intro hlt
    let L : Ordinal.{0} := ⨆ β : Set.Iio lam, twRoundLim β.1
    have hL_lim : Order.IsSuccLimit L := isSuccLimit_iSup_twRoundLim hlam
    have h1_lt : (1 : Ordinal.{0}) < lam := by simpa using hlam.succ_lt hlam.bot_lt
    have h0_lt : twRoundLim 0 < L :=
      (twRoundLim_strictMono zero_lt_one).trans_le
        (Ordinal.le_iSup (fun β : Set.Iio lam ↦ twRoundLim β.1) ⟨1, h1_lt⟩)
    have hbelow : ∀ β, twRoundLim 0 ≤ β → β < L →
        ∃ α < lam, twRoundLim 0 ≤ β ∧ β < twRoundLim α := fun β hle hβ ↦ by
      obtain ⟨⟨α, hα⟩, hβα⟩ := Ordinal.lt_iSup_iff.mp hβ
      exact ⟨α, hα, hle, hβα⟩
    have hscr0 : (M.toITTM3.evalConfig (unaryTape x) L).scratchTape 0 = false :=
      M.toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq _ hL_lim 0
        ⟨twRoundLim 0, h0_lt, fun β hle hβ ↦ by
          obtain ⟨α, hα, h1, h2⟩ := hbelow β hle hβ
          exact ((ih α hα (fun δ hδ ↦ hlt δ (hδ.trans hα))).2.2.1 0 zero_le β h1 h2).2.2.2.1⟩
    have hfi : (M.toITTM3.evalConfig (unaryTape x) L).scratchTape (1 + tfInited.val) = true :=
      M.toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq _ hL_lim (1 + tfInited.val)
        ⟨twRoundLim 0, h0_lt, fun β hle hβ ↦ by
          obtain ⟨α, hα, h1, h2⟩ := hbelow β hle hβ
          exact ((ih α hα (fun δ hδ ↦ hlt δ (hδ.trans hα))).2.2.1 0 zero_le β h1 h2).2.2.2.2.1⟩
    have hxL : ∀ i, (M.toITTM3.evalConfig (unaryTape x) L).scratchTape (5 + (K + 6) * i + 0) =
        unaryTape x i := fun i ↦
      M.toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq _ hL_lim
        (5 + (K + 6) * i + 0)
        ⟨twRoundLim 0, h0_lt, fun β hle hβ ↦ by
          obtain ⟨α, hα, h1, h2⟩ := hbelow β hle hβ
          exact ((ih α hα (fun δ hδ ↦ hlt δ (hδ.trans hα))).2.2.1 0 zero_le
            β h1 h2).2.2.2.2.2.1 i⟩
    have hdL : ∀ u, (M.toITTM3.evalConfig (unaryTape x) L).scratchTape (5 + (K + 6) * u + 1) =
        twDelAt (T x) code lam u := fun u ↦ by
      cases hdu : twDelAt (T x) code lam u with
      | true =>
        obtain ⟨γ₀, hγ₀, htrue⟩ := (twDelAt_limit (T x) code hlam u).mp hdu
        have hγ₀_lt : twRoundLim γ₀ < L :=
          (twRoundLim_strictMono (Order.lt_succ γ₀)).trans_le
            (Ordinal.le_iSup (fun β : Set.Iio lam ↦ twRoundLim β.1) ⟨γ₀ + 1, hlam.succ_lt hγ₀⟩)
        refine M.toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq _ hL_lim
          (5 + (K + 6) * u + 1) ⟨twRoundLim γ₀, hγ₀_lt, fun β hle hβ ↦ ?_⟩
        obtain ⟨⟨α, hα⟩, hβα⟩ := Ordinal.lt_iSup_iff.mp hβ
        let α' := max γ₀ α
        have hα' : α' < lam := max_lt hγ₀ hα
        have hβα' : β < twRoundLim α' :=
          hβα.trans_le (twRoundLim_strictMono.monotone (le_max_right _ _))
        have h1 := ((ih α' hα' (fun δ hδ ↦ hlt δ (hδ.trans hα'))).2.2.1 γ₀ (le_max_left _ _)
          β hle hβα').2.2.2.2.2.2 u
        exact le_antisymm (Bool.le_true _) (htrue ▸ h1.1)
      | false =>
        refine M.toITTM3.evalConfig_scratchTape_of_isSuccLimit_of_eventually_eq _ hL_lim
          (5 + (K + 6) * u + 1) ⟨twRoundLim 0, h0_lt, fun β hle hβ ↦ ?_⟩
        obtain ⟨α, hα, h1, h2⟩ := hbelow β hle hβ
        have hαf : twDelAt (T x) code α u = false := by
          rw [Bool.eq_false_iff]; intro ht
          have := (twDelAt_limit (T x) code hlam u).mpr ⟨α, hα, ht⟩
          rw [hdu] at this; exact Bool.false_ne_true this
        have h2' := ((ih α hα (fun δ hδ ↦ hlt δ (hδ.trans hα))).2.2.1 0 zero_le
          β h1 h2).2.2.2.2.2.2 u
        exact le_antisymm (hαf ▸ h2'.2) (Bool.false_le _)
    have hfm : (M.toITTM3.evalConfig (unaryTape x) L).scratchTape (1 + tfMacro.val) = true := by
      rw [M.toITTM3.evalConfig_scratchTape_of_isSuccLimit (unaryTape x) hL_lim (1 + tfMacro.val)]
      have : Nonempty (Set.Iio L) := ⟨⟨0, hL_lim.bot_lt⟩⟩
      rw [bool_limsup_atTop_eq_true_iff]
      rintro ⟨β, hβ⟩
      obtain ⟨⟨γ, hγ⟩, hβγ⟩ := Ordinal.lt_iSup_iff.mp hβ
      have hγ1 : γ + 1 < lam := hlam.succ_lt hγ
      obtain ⟨δ, hδ1, hδ2, hδscr⟩ :=
        (ih (γ + 1) hγ1 (fun ε hε ↦ hlt ε (hε.trans hγ1))).2.2.2 γ (Order.lt_succ γ)
      have hδL : δ < L :=
        hδ2.trans_le (Ordinal.le_iSup (fun ε : Set.Iio lam ↦ twRoundLim ε.1) ⟨γ + 1, hγ1⟩)
      exact ⟨⟨δ, hδL⟩, (le_of_lt hβγ).trans hδ1, hδscr⟩
    have hcfgL : M.toITTM3.evalConfig (unaryTape x) L =
        ⟨.limit, 0, tcmWallTape, (M.toITTM3.evalConfig (unaryTape x) L).scratchTape,
          unaryTape 0⟩ :=
      ITTM3Config.ext (M.toITTM3.evalConfig_state_of_isSuccLimit _ hL_lim)
        (M.toITTM3.evalConfig_head_of_isSuccLimit _ hL_lim)
        (funext fun p ↦ M.toITTM3.evalConfig_inputTape_of_isSuccLimit_of_eventually_eq _ hL_lim p
          ⟨twRoundLim 0, h0_lt, fun β hle hβ ↦ by
            obtain ⟨α, hα, h1, h2⟩ := hbelow β hle hβ
            exact congrFun ((ih α hα (fun δ hδ ↦ hlt δ (hδ.trans hα))).2.2.1 0 zero_le
              β h1 h2).2.1 p⟩)
        rfl
        (funext fun p ↦ M.toITTM3.evalConfig_outputTape_of_isSuccLimit_of_eventually_eq _ hL_lim p
          ⟨twRoundLim 0, h0_lt, fun β hle hβ ↦ by
            obtain ⟨α, hα, h1, h2⟩ := hbelow β hle hβ
            exact congrFun ((ih α hα (fun δ hδ ↦ hlt δ (hδ.trans hα))).2.2.1 0 zero_le
              β h1 h2).2.2.1 p⟩)
    obtain ⟨hrt_out, hcfg_end⟩ :=
      run_outer_limit (d := twDelAt (T x) code lam) hcfgL hscr0 hfi hfm hxL hdL
    rw [twRoundLim_limit hlam]
    refine ⟨hcfg_end, fun β hβ ↦ ?_, fun γ hγ β hle hltβ ↦ ?_, fun γ hγ ↦ ?_⟩
    · rcases lt_or_ge β L with h1 | h1
      · obtain ⟨⟨α, hα⟩, hβα⟩ := Ordinal.lt_iSup_iff.mp h1
        exact (ih α hα (fun δ hδ ↦ hlt δ (hδ.trans hα))).2.1 β hβα
      · exact (hrt_out β h1 hβ).1
    · rcases lt_or_ge β L with h1 | h1
      · obtain ⟨⟨α, hα⟩, hβα⟩ := Ordinal.lt_iSup_iff.mp h1
        have hγlt : γ < lam := by
          rcases lt_or_eq_of_le hγ with h | rfl
          · exact h
          · rw [twRoundLim_limit hlam] at hle
            exact False.elim (not_lt.mpr (le_self_add.trans hle) h1)
        let α' := max γ α
        have hα' : α' < lam := max_lt hγlt hα
        have hβα' : β < twRoundLim α' :=
          hβα.trans_le (twRoundLim_strictMono.monotone (le_max_right _ _))
        exact ((ih α' hα' (fun δ hδ ↦ hlt δ (hδ.trans hα'))).2.2.1 γ (le_max_left _ _)).mono
          (fun _ ↦ le_rfl) (fun u ↦ twDelAt_le_mono (T x) code (le_of_lt hα') u) β hle hβα'
      · exact hrt_out.mono (fun u ↦ twDelAt_le_mono (T x) code hγ u) (fun _ ↦ le_rfl) β h1 hltβ
    · have hγ1 : γ + 1 < lam := hlam.succ_lt hγ
      exact (ih (γ + 1) hγ1 (fun δ hδ ↦ hlt δ (hδ.trans hγ1))).2.2.2 γ (Order.lt_succ γ)

/-- **Transfinite Leaf-Pruning Halting Equivalence**: given an injective sequence coding
`code : List ℕ → ℕ` with `code [] = rootCode` and total `RegProg (K + 2)` programs deciding node
membership, nonemptiness, and parent codes for a family `T : ℕ → Descriptive.tree ℕ`,
`treeWellFoundedITTM3` halts on `unaryTape x` if and only if `T x` is well-founded. -/
theorem treeWellFoundedITTM3_halts_iff {K rootCode : ℕ}
    {pInTree pIsNonEmpty pParent : RegProg (K + 2)}
    {outInTree outNonEmpty outParent : Fin (K + 2)}
    {T : ℕ → Descriptive.tree ℕ} {code : List ℕ → ℕ}
    (hcode : Function.Injective code) (hroot : code [] = rootCode)
    (hInTree : ∀ x u : ℕ, ∃ regs' : Fin (K + 2) → ℕ,
      pInTree.Eval (fun r ↦ if r.val = 0 then x else if r.val = 1 then u else 0) regs' ∧
      (regs' outInTree ≠ 0 ↔ ∃ s ∈ T x, code s = u))
    (hNonEmpty : ∀ u : ℕ, ∃ regs' : Fin (K + 2) → ℕ,
      pIsNonEmpty.Eval (fun r ↦ if r.val = 0 then u else 0) regs' ∧
      (regs' outNonEmpty ≠ 0 ↔ ∃ s : List ℕ, s ≠ [] ∧ code s = u))
    (hParent : ∀ u : ℕ, ∃ regs' : Fin (K + 2) → ℕ,
      pParent.Eval (fun r ↦ if r.val = 0 then u else 0) regs' ∧
      ∀ (s : List ℕ) (a : ℕ), code (s ++ [a]) = u → regs' outParent = code s)
    (x : ℕ) :
    (treeWellFoundedITTM3 rootCode pInTree pIsNonEmpty pParent
      outInTree outNonEmpty outParent).Halts (unaryTape x) ↔
      Descriptive.Tree.IsWellFounded (T x) := by
  rw [treeWellFoundedITTM3_def]
  constructor
  · intro hhalts
    by_contra hnwf
    have hall : ∀ α : Ordinal.{0}, twDelAt (T x) code α rootCode = false := fun α ↦
      hroot ▸ twDelAt_root_eq_false_of_not_isWellFounded hnwf α
    obtain ⟨β, hβ⟩ := (ITTM3.halts_iff _ _).mp hhalts
    have hinv := (roundInv_of_forall_lt_false hcode hInTree hNonEmpty hParent x (β + 1)
      (fun γ _ ↦ hall γ)).2.1
    have hlt : β < twRoundLim (β + 1) :=
      (le_twRoundLim β).trans_lt (twRoundLim_strictMono (Order.lt_succ β))
    exact hinv β hlt hβ
  · intro hwf
    let S : Set Ordinal.{0} := {α : Ordinal.{0} | twDelAt (T x) code α rootCode = true}
    have hS : S.Nonempty := by
      simpa only [S, Set.Nonempty, Set.mem_ofPred_eq, hroot] using
        exists_twDelAt_root_eq_true_of_isWellFounded hcode hwf
    let α₀ : Ordinal.{0} := WellFounded.min wellFounded_lt S hS
    have hα₀ : twDelAt (T x) code α₀ rootCode = true :=
      WellFounded.min_mem wellFounded_lt S hS
    have hmin : ∀ β < α₀, twDelAt (T x) code β rootCode = false := fun β hβ ↦ by
      rw [Bool.eq_false_iff]; intro ht
      exact WellFounded.not_lt_min wellFounded_lt S ht hβ
    have hcfg := (roundInv_of_forall_lt_false hcode hInTree hNonEmpty hParent x α₀ hmin).1
    exact run_round_halt hcfg hα₀

/-- **Transfinite Leaf-Pruning Semi-Decidability Theorem**: for any family of descriptive trees
`T : ℕ → Descriptive.tree ℕ` whose node membership, nonemptiness, and parent map are computed by
total `RegProg (K + 2)` programs under an injective coding `code : List ℕ → ℕ`, the set
`{x : ℕ | Descriptive.Tree.IsWellFounded (T x)}` is ITTM-semi-decidable (`IsITTMSemiDecidableNat`).
-/
theorem isITTMSemiDecidableNat_of_regProg_tree_isWellFounded {K rootCode : ℕ}
    {pInTree pIsNonEmpty pParent : RegProg (K + 2)}
    {outInTree outNonEmpty outParent : Fin (K + 2)}
    {T : ℕ → Descriptive.tree ℕ} {code : List ℕ → ℕ}
    (hcode : Function.Injective code) (hroot : code [] = rootCode)
    (hInTree : ∀ x u : ℕ, ∃ regs' : Fin (K + 2) → ℕ,
      pInTree.Eval (fun r ↦ if r.val = 0 then x else if r.val = 1 then u else 0) regs' ∧
      (regs' outInTree ≠ 0 ↔ ∃ s ∈ T x, code s = u))
    (hNonEmpty : ∀ u : ℕ, ∃ regs' : Fin (K + 2) → ℕ,
      pIsNonEmpty.Eval (fun r ↦ if r.val = 0 then u else 0) regs' ∧
      (regs' outNonEmpty ≠ 0 ↔ ∃ s : List ℕ, s ≠ [] ∧ code s = u))
    (hParent : ∀ u : ℕ, ∃ regs' : Fin (K + 2) → ℕ,
      pParent.Eval (fun r ↦ if r.val = 0 then u else 0) regs' ∧
      ∀ (s : List ℕ) (a : ℕ), code (s ++ [a]) = u → regs' outParent = code s) :
    IsITTMSemiDecidableNat {x : ℕ | Descriptive.Tree.IsWellFounded (T x)} :=
  ⟨treeWellFoundedStateCount rootCode pInTree pIsNonEmpty pParent,
    treeWellFoundedITTM3 rootCode pInTree pIsNonEmpty pParent outInTree outNonEmpty outParent,
    fun x ↦ (treeWellFoundedITTM3_halts_iff hcode hroot hInTree hNonEmpty hParent x).symm⟩

end TransfiniteInduction
