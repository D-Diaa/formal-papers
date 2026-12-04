module

public import PaperLib.Computability.ProofComplexity.LongDistanceResolution.Restrictions
import Mathlib.Data.List.GetD

/-!
# Soundness of `Q-Res` through `LQU⁺-Res`

This module proves refutational soundness of all five reduction-based QBF resolution proof systems
(`Q-Res`, `QU-Res`, `LD-Q-Res`, `LQU-Res`, `LQU⁺-Res`) by prefix induction using existential
restriction closure (`restrict_ldDeriv`) and outermost universal projection
(`univ_project_ldDeriv`),
all under standard Lean axioms.

## Main results

* `PaperLib.PrenexQBF.sound_checkLDDerivB`: refutational soundness of all five calculi.

## References

* H. Kleine Büning, M. Karpinski, and A. Flögel, "Resolution for quantified Boolean formulas",
  *Information and Computation* 117(1):12–18, 1995, doi:10.1006/inco.1995.1025.
* V. Balabanov, M. Widmer, and J.-H. R. Jiang, "QBF resolution systems and their proof
  complexities", *Theory and Applications of Satisfiability Testing (SAT 2014)*, LNCS 8561,
  pp. 154–170, 2014, doi:10.1007/978-3-319-09284-3_12.
-/

public section

namespace PaperLib
namespace PrenexQBF

private theorem eraseDupsBy_sublist_aux {α : Type*} {r : α → α → Bool} {l : List α} :
    (l.eraseDupsBy r).Sublist l := by
  induction hn : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons a t =>
      simp only [List.length_cons] at hn
      rw [List.eraseDupsBy_cons]
      have hlt : (t.filter fun b ↦ decide (r b a = false)).length < n :=
        (List.length_filter_le _ _).trans_lt (by omega)
      exact ((ih _ hlt rfl).trans List.filter_sublist).cons_cons a

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Outermost universal projection and refutational soundness -/

/-- Outermost universal projection: for a well-formed `Φ` whose first block is `(false, u :: Z)`,
if `checkLDDerivB mode Φ ls = true`, then at least one of `Φ.restrictVar u false` or
`Φ.restrictVar u true` admits a valid `mode`-refutation. -/
private theorem univ_project_ldDeriv {mode : LDMode} {Φ : PCNF} (hwf : Φ.WellFormed)
    {u : ℕ} {Z : List ℕ} {rest : List (Bool × List ℕ)}
    (hqp : Φ.qprefix = (false, u :: Z) :: rest)
    {ls : List (LDClause × LDStep)} (h : checkLDDerivB mode Φ ls = true) :
    ∃ b : Bool, ∃ ls' : List (LDClause × LDStep),
      checkLDDerivB mode (Φ.restrictVar u b) ls' = true := by
  rw [checkLDDerivB_eq_true_iff] at h
  obtain ⟨-, hne, hderiv, hlast⟩ := h
  have huBlock0 : Φ.blockOf u = some 0 :=
    (hwf.blockOf_eq_some_iff).2 ⟨by simp [hqp], by simp [hqp]⟩
  have huVarsHead : Φ.vars.idxOf u = 0 := by
    have hvars : Φ.vars = u :: (Z ++ rest.flatMap Prod.snd) := by
      rw [PCNF.vars_of_qprefix_eq hqp]; simp
    rw [hvars, List.idxOf_cons_self]
  have hnoPrecU : ∀ p : ℕ, ¬ Φ.Precedes p u := by
    intro p hpr
    obtain ⟨i, j, hi, hj, hij⟩ := hwf.precedes_iff_blockOf.1 hpr
    rw [huBlock0] at hj; cases hj; omega
  have huInU : u ∈ Φ.univVars := PCNF.mem_univVars_iff.2 ⟨u :: Z, by simp [hqp], by simp⟩
  have hwfB : ∀ b : Bool, (Φ.restrictVar u b).WellFormed := fun b ↦ hwf.restrict _
  have hExEq : ∀ b : Bool, (Φ.restrictVar u b).existVars = Φ.existVars := by
    intro b
    rw [PCNF.restrictVar_eq_restrict, PCNF.existVars_restrict]
    refine List.filter_eq_self.2 fun x hx ↦ ?_
    have hne' : x ≠ u := fun heq ↦ hwf.disjoint_exist_univ (heq ▸ hx) huInU
    simp [hne']
  have hUnEq : ∀ b : Bool, (Φ.restrictVar u b).univVars = Φ.univVars.filter (· != u) := by
    intro b
    rw [PCNF.restrictVar_eq_restrict, PCNF.univVars_restrict]
    refine List.filter_congr fun v _ ↦ ?_
    by_cases hvu : v = u <;> simp [hvu]
  -- Since `Φ.vars.idxOf u = 0`, `(u, .merged)` never occurs in any line of `ls`.
  have hnoMerged : ∀ (k : ℕ) (hk : k < ls.length), (ls[k]).1.uLookup u ≠ some .merged := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      have hmem : (ls[k], k) ∈ ls.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hk]
      have hs := hderiv _ hmem
      have hwfK := hderiv.clauseWfB hk
      have hndK : ((ls[k]).1.uLits.map Prod.fst).Nodup :=
        (uLitsWfB_eq_true_iff.1 (ldClauseWfB_eq_true_iff.1 hwfK).2.2).2
      rcases hlk : ls[k] with ⟨C, s⟩
      rw [hlk] at hs hndK
      cases s with
      | axiomIdx aIdx =>
        rw [checkLDStepB_axiomIdx] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        rw [hs.2.2]
        intro hlu
        have hmemU := (uLookup_eq_some_iff_of_nodup (by rw [← hs.2.2]; exact hndK)).1 hlu
        have hsub := eraseDupsBy_sublist_aux (r := fun a b ↦ a.1 == b.1)
          (l := ((Φ.matrix.getD aIdx []).filter fun l ↦ decide (l.1 ∈ Φ.univVars)).map
            fun l ↦ (l.1, if l.2 then UnivEntry.pos else UnivEntry.neg))
        obtain ⟨l, -, hle⟩ := List.mem_map.1 (hsub.subset hmemU)
        split_ifs at hle <;> cases hle
      | univRed i v =>
        rw [checkLDStepB_univRed] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        intro hlu
        have hmemU := (uLookup_eq_some_iff_of_nodup hndK).1 hlu
        rw [hs.2.2] at hmemU
        have hwfI := hderiv.clauseWfB (hs.2.1.1.1.1.1.trans hk)
        have hndI : (((ls.getD i (LDClause.empty, .axiomIdx 0)).1.uLits).map Prod.fst).Nodup := by
          rw [List.getD_eq_getElem _ _ (hs.2.1.1.1.1.1.trans hk)]
          exact (uLitsWfB_eq_true_iff.1 (ldClauseWfB_eq_true_iff.1 hwfI).2.2).2
        have hluI : (ls[i]'(hs.2.1.1.1.1.1.trans hk)).1.uLookup u = some .merged := by
          rw [uLookup_eq_some_iff_of_nodup
            (by rwa [List.getD_eq_getElem _ _ (hs.2.1.1.1.1.1.trans hk)] at hndI)]
          rw [← List.getD_eq_getElem _ _ (hs.2.1.1.1.1.1.trans hk)]
          exact List.mem_of_mem_filter hmemU
        exact ih i hs.2.1.1.1.1.1 (hs.2.1.1.1.1.1.trans hk) hluI
      | res i₁ i₂ pivot =>
        rw [checkLDStepB_res] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨-, ⟨h1k, h2k⟩, hres⟩ := hs
        set C₁ := (ls.getD i₁ (LDClause.empty, .axiomIdx 0)).1
        set C₂ := (ls.getD i₂ (LDClause.empty, .axiomIdx 0)).1
        have hC1eq : C₁ = (ls[i₁]'(h1k.trans hk)).1 :=
          congrArg Prod.fst (List.getD_eq_getElem _ _ (h1k.trans hk))
        have hC2eq : C₂ = (ls[i₂]'(h2k.trans hk)).1 :=
          congrArg Prod.fst (List.getD_eq_getElem _ _ (h2k.trans hk))
        have hnd1 : (C₁.uLits.map Prod.fst).Nodup := by
          have hwf1 := hderiv.clauseWfB (h1k.trans hk)
          rw [← hC1eq] at hwf1
          exact (uLitsWfB_eq_true_iff.1 (ldClauseWfB_eq_true_iff.1 hwf1).2.2).2
        have hnd2 : (C₂.uLits.map Prod.fst).Nodup := by
          have hwf2 := hderiv.clauseWfB (h2k.trans hk)
          rw [← hC2eq] at hwf2
          exact (uLitsWfB_eq_true_iff.1 (ldClauseWfB_eq_true_iff.1 hwf2).2.2).2
        have hih1 : C₁.uLookup u ≠ some .merged := by rw [hC1eq]; exact ih i₁ h1k (h1k.trans hk)
        have hih2 : C₂.uLookup u ≠ some .merged := by rw [hC2eq]; exact ih i₂ h2k (h2k.trans hk)
        split_ifs at hres with hpE hpU
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hres
          obtain ⟨⟨⟨-, -⟩, hok⟩, hCu⟩ := hres
          intro hlu
          have hmU := (uLookup_eq_some_iff_of_nodup hndK).1 hlu
          rw [hCu] at hmU
          rcases (mem_mergeULitsResult_iff hnd1 hnd2).1 hmU with
            ⟨e₁, he₁, ⟨e₂, he₂, hcomb⟩ | ⟨-, rfl⟩⟩ | ⟨-, he₂⟩
          · rw [mergeULitsOkB_eq_true_iff] at hok
            have hfind := LDClause.find?_eq_some_of_uLookup_eq_some
              ((uLookup_eq_some_iff_of_nodup (C := ⟨[], C₂.uLits⟩) hnd2).2 he₂)
            rcases hok (u, e₁) he₁ (u, e₂) hfind with hss | ⟨-, hpr⟩
            · cases e₁ <;> cases e₂ <;> simp at hss hcomb
            · exact hnoPrecU pivot ((PCNF.precedesB_eq_true_iff _ _ _).1 hpr)
          · exact hih1 ((uLookup_eq_some_iff_of_nodup hnd1).2 he₁)
          · exact hih2 ((uLookup_eq_some_iff_of_nodup hnd2).2 he₂)
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hres
          obtain ⟨⟨⟨⟨⟨-, hlu1⟩, hlu2⟩, -⟩, hok⟩, hCu⟩ := hres
          intro hlu
          have hmU := (uLookup_eq_some_iff_of_nodup hndK).1 hlu
          rw [hCu] at hmU
          set u1 := C₁.uLits.filter fun p ↦ p.1 != pivot
          set u2 := C₂.uLits.filter fun p ↦ p.1 != pivot
          have hndu1 : (u1.map Prod.fst).Nodup := hnd1.sublist (List.filter_sublist.map Prod.fst)
          have hndu2 : (u2.map Prod.fst).Nodup := hnd2.sublist (List.filter_sublist.map Prod.fst)
          rcases (mem_mergeULitsResult_iff hndu1 hndu2).1 hmU with
            ⟨e₁, he₁, ⟨e₂, he₂, hcomb⟩ | ⟨-, rfl⟩⟩ | ⟨-, he₂⟩
          · rw [mergeULitsOkB_eq_true_iff] at hok
            have hfind := LDClause.find?_eq_some_of_uLookup_eq_some
              ((uLookup_eq_some_iff_of_nodup (C := ⟨[], u2⟩) hndu2).2 he₂)
            rcases hok (u, e₁) he₁ (u, e₂) hfind with hss | ⟨-, hlt⟩
            · cases e₁ <;> cases e₂ <;> simp at hss hcomb
            · rw [decide_eq_true_eq, huVarsHead] at hlt
              exact Nat.not_lt_zero _ hlt
          · exact hih1 ((uLookup_eq_some_iff_of_nodup hnd1).2 (List.mem_of_mem_filter he₁))
          · exact hih2 ((uLookup_eq_some_iff_of_nodup hnd2).2 (List.mem_of_mem_filter he₂))
  -- Helper: given a valid derivation `out` in `Φ.restrictVar u b`, lifting `out` or extending it
  let satU (b : Bool) (C : LDClause) : Prop := (u, if b then .pos else .neg) ∈ C.uLits
  let stepInv (b : Bool) (k : ℕ) (hk : k ≤ ls.length) (out : List (LDClause × LDStep)) : Prop :=
    IsLDDeriv mode (Φ.restrictVar u b) out ∧
      ∀ (i : ℕ) (hi : i < k), ¬ satU b (ls[i]'(hi.trans_le hk)).1 →
        ∃ (j : ℕ) (hj : j < out.length),
          (out[j]).1.Subclause ⟨(ls[i]'(hi.trans_le hk)).1.eLits,
            (ls[i]'(hi.trans_le hk)).1.uLits.filter (fun p ↦ p.1 != u)⟩
  -- Single-step extension for a fixed branch `b : Bool` when line `k` is NOT `univRed i u`
  -- hitting `satU b C₁`.
  have hprefix : ∀ (k : ℕ) (hk : k ≤ ls.length),
      (∃ b : Bool, ∃ ls' : List (LDClause × LDStep),
        checkLDDerivB mode (Φ.restrictVar u b) ls' = true) ∨
      ∃ (outF outT : List (LDClause × LDStep)),
        stepInv false k hk outF ∧ stepInv true k hk outT := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine Or.inr ⟨[], [], ⟨fun _ hp ↦ by simp at hp, fun _ hi ↦ by omega⟩,
        ⟨fun _ hp ↦ by simp at hp, fun _ hi ↦ by omega⟩⟩
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with hdone | ⟨outF, outT, hinvF, hinvT⟩
      · exact Or.inl hdone
      have hkLt : k < ls.length := hk
      have hstepK : checkLDStepB mode Φ ls k ls[k] = true := by
        have hmem : (ls[k], k) ∈ ls.zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hkLt]
        exact hderiv _ hmem
      set C := (ls[k]).1
      have hwfC : ldClauseWfB Φ C = true := hderiv.clauseWfB hkLt
      have hwfCE := ldClauseWfB_eq_true_iff.1 hwfC
      have hndCU : (C.uLits.map Prod.fst).Nodup := (uLitsWfB_eq_true_iff.1 hwfCE.2.2).2
      -- Branch-uniform step builder for fixed `b : Bool` assuming `out` satisfies `stepInv b k`.
      have extBranch : ∀ (b : Bool) (out : List (LDClause × LDStep)),
          stepInv b k (Nat.le_of_succ_le hk) out →
          (∀ i v, (ls[k]).2 = .univRed i v → v = u → ¬ satU b C → False) →
          ∃ out' : List (LDClause × LDStep), stepInv b (k + 1) hk out' := by
        intro b out ⟨houtD, houtMap⟩ hnoURu
        have keepOut : ∀ (j : ℕ) (hj : j < out.length),
            (out[j]).1.Subclause ⟨C.eLits, C.uLits.filter fun p ↦ p.1 != u⟩ →
            ∃ out' : List (LDClause × LDStep), stepInv b (k + 1) hk out' := by
          intro j hj hsub
          refine ⟨out, houtD, fun i hi hunsat ↦ ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · exact houtMap i hlt hunsat
          · exact ⟨j, hj, hsub⟩
        have pushEntry : ∀ (newEntry : LDClause × LDStep),
            checkLDStepB mode (Φ.restrictVar u b) (out ++ [newEntry]) out.length newEntry = true →
            newEntry.1.Subclause ⟨C.eLits, C.uLits.filter fun p ↦ p.1 != u⟩ →
            ∃ out' : List (LDClause × LDStep), stepInv b (k + 1) hk out' := by
          intro newEntry hns hsub
          refine ⟨out ++ [newEntry], houtD.append_step hns, fun i hi hunsat ↦ ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · obtain ⟨j', hj', hs'⟩ := houtMap i hlt hunsat
            exact ⟨j', by simp; omega, by simpa [List.getElem_append_left hj'] using hs'⟩
          · exact ⟨out.length, by simp, by simpa using hsub⟩
        by_cases hsatC : satU b C
        · refine ⟨out, houtD, fun i hi hunsat ↦ ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · exact houtMap i hlt hunsat
          · exact absurd hsatC hunsat
        rcases hlk : ls[k] with ⟨C₀, s⟩
        have hCeq : C₀ = C := congrArg Prod.fst hlk.symm
        subst hCeq
        rw [hlk] at hstepK
        cases s with
        | axiomIdx aIdx =>
          rw [checkLDStepB_axiomIdx] at hstepK
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hstepK
          obtain ⟨-, ⟨haLt, hAnt⟩, hCax⟩ := hstepK
          set A := Φ.matrix.getD aIdx []
          have hAeq : A = Φ.matrix[aIdx] := List.getD_eq_getElem _ _ haLt
          have hAunsat : (u, b) ∉ A := by
            intro hmemA
            have hmemMap : (u, if b then UnivEntry.pos else UnivEntry.neg) ∈
                (A.filter fun l ↦ decide (l.1 ∈ Φ.univVars)).map
                  fun l ↦ (l.1, if l.2 then UnivEntry.pos else UnivEntry.neg) :=
              List.mem_map.2 ⟨(u, b), List.mem_filter.2 ⟨hmemA, decide_eq_true huInU⟩, rfl⟩
            have hmemKey : u ∈ (C.uLits.map Prod.fst) := by
              rw [hCax, axiomLDClause_uLits, mem_map_eraseDupsBy_key]
              exact List.mem_map.2 ⟨_, hmemMap, rfl⟩
            obtain ⟨p, hp, hpu⟩ := List.mem_map.1 hmemKey
            rcases p with ⟨pu, pe⟩
            dsimp only at hpu; cases hpu
            have hpeNe : pe ≠ (if b then .pos else .neg) :=
              fun heq ↦ hsatC (show (u, if b then .pos else .neg) ∈ C.uLits by rw [← heq]; exact hp)
            have hmemOther : (u, !b) ∈ A := by
              have hsub := eraseDupsBy_sublist_aux (r := fun x y ↦ x.1 == y.1)
                (l := (A.filter fun l ↦ decide (l.1 ∈ Φ.univVars)).map
                  fun l ↦ (l.1, if l.2 then UnivEntry.pos else UnivEntry.neg))
              have hpm : (u, pe) ∈ (A.filter fun l ↦ decide (l.1 ∈ Φ.univVars)).map
                  fun l ↦ (l.1, if l.2 then UnivEntry.pos else UnivEntry.neg) :=
                hsub.subset (by rw [hCax] at hp; exact hp)
              obtain ⟨⟨l1, l2⟩, hl12, hlEq⟩ := List.mem_map.1 hpm
              have hl1 : l1 = u := congrArg Prod.fst hlEq
              subst hl1
              have hlb : l2 ≠ b := by
                intro heq; subst heq; exact hpeNe (congrArg Prod.snd hlEq).symm
              have hlb' : l2 = !b := by cases l2 <;> cases b <;> simp_all
              subst hlb'
              exact (List.mem_filter.1 hl12).1
            exact (clauseNonTautB_eq_true_iff A).1 hAnt (u, b) hmemA hmemOther
          have haIdx'Ex : ∃ (aIdx' : ℕ) (haIdx'Lt : aIdx' < (Φ.restrictVar u b).matrix.length),
              (Φ.restrictVar u b).matrix[aIdx'] = A.filter (fun l ↦ decide (l.1 ≠ u)) := by
            have hAunsat' : ∀ l ∈ A, (if l.1 = u then some b else none) ≠ some l.2 := by
              intro l hl heq
              by_cases hlu : l.1 = u
              · simp only [hlu, ↓reduceIte, Option.some.injEq] at heq
                exact hAunsat (by
                  rcases l with ⟨l1, l2⟩; dsimp only at hlu heq; subst hlu heq; exact hl)
              · simp [hlu] at heq
            have hgen : ∀ (m : CNF ℕ) (i : ℕ) (hi : i < m.length),
                (∀ l ∈ m[i], (if l.1 = u then some b else none) ≠ some l.2) →
                ∃ (j : ℕ) (hj : j < (CNF.restrictBy m
                    (fun w ↦ if w = u then some b else none)).length),
                  (CNF.restrictBy m (fun w ↦ if w = u then some b else none))[j] =
                    m[i].filter (fun l ↦ decide (l.1 ≠ u)) := by
              intro m
              induction m with
              | nil => intro _ hi; simp at hi
              | cons c t ih =>
                intro i hi hc
                cases i with
                | zero =>
                  simp only [List.getElem_cons_zero] at hc ⊢
                  have hdec : decide (∀ l ∈ c, (if l.1 = u then some b else none) ≠ some l.2) =
                      true := decide_eq_true hc
                  refine ⟨0, by simp [CNF.restrictBy, hdec], ?_⟩
                  simp only [CNF.restrictBy, List.filter_cons, hdec, ↓reduceIte, List.map_cons,
                    List.getElem_cons_zero]
                  refine List.filter_congr fun l _ ↦ ?_
                  by_cases hlu : l.1 = u <;> simp [hlu]
                | succ i =>
                  simp only [List.getElem_cons_succ] at hc ⊢
                  obtain ⟨j, hj, hjeq⟩ := ih i (Nat.lt_of_succ_lt_succ hi) hc
                  by_cases hdec : ∀ l ∈ c, (if l.1 = u then some b else none) ≠ some l.2
                  · have hstep : CNF.restrictBy (c :: t) (fun w ↦ if w = u then some b else none) =
                        (c.filter fun l ↦ decide ((if l.1 = u then some b else none) = none)) ::
                          CNF.restrictBy t (fun w ↦ if w = u then some b else none) := by
                      simp [CNF.restrictBy, decide_eq_true hdec]
                    exact ⟨j + 1, by rw [hstep, List.length_cons]; exact Nat.succ_lt_succ hj,
                      by simp [hstep, hjeq]⟩
                  · have hstep : CNF.restrictBy (c :: t) (fun w ↦ if w = u then some b else none) =
                        CNF.restrictBy t (fun w ↦ if w = u then some b else none) := by
                      simp [CNF.restrictBy, decide_eq_false hdec]
                    exact ⟨j, by rw [hstep]; exact hj, by simp [hstep, hjeq]⟩
            obtain ⟨j, hj, hjeq⟩ := hgen Φ.matrix aIdx haLt (by rw [← hAeq]; exact hAunsat')
            exact ⟨j, hj, by rw [hAeq]; exact hjeq⟩
          obtain ⟨aIdx', haIdx'Lt, haIdx'Eq⟩ := haIdx'Ex
          set A' := A.filter fun l ↦ decide (l.1 ≠ u)
          set D := axiomLDClause (Φ.restrictVar u b) A'
          have hDe : D.eLits = C.eLits := by
            dsimp only [D]
            rw [hCax, axiomLDClause_eLits, axiomLDClause_eLits, hExEq b]
            congr 1
            rw [List.filter_filter]
            refine List.filter_congr fun l _ ↦ ?_
            by_cases hle : l.1 ∈ Φ.existVars
            · have hne' : l.1 ≠ u := fun heq ↦ hwf.disjoint_exist_univ (heq ▸ hle) huInU
              simp [hle, hne']
            · simp [hle]
          have hDu : D.uLits = C.uLits.filter fun p ↦ p.1 != u := by
            dsimp only [D]
            rw [hCax, axiomLDClause_uLits, axiomLDClause_uLits, hUnEq b]
            rw [filter_eraseDupsBy_key (Prod.fst : ℕ × UnivEntry → ℕ) (fun v ↦ v != u)]
            congr 1
            rw [List.filter_map, List.filter_filter, List.filter_filter]
            congr 1
            refine List.filter_congr fun l _ ↦ ?_
            by_cases hlu : l.1 = u <;> simp [hlu, Bool.and_comm]
          have hDsub : D.Subclause ⟨C.eLits, C.uLits.filter fun p ↦ p.1 != u⟩ :=
            ⟨fun l hl ↦ by rw [← hDe]; exact hl,
              fun p hp ↦ ⟨p.2, (uLookup_eq_some_iff_of_nodup
                (hndCU.sublist (List.filter_sublist.map Prod.fst))).2 (hDu ▸ hp), Or.inl rfl⟩⟩
          have hDwf : ldClauseWfB (Φ.restrictVar u b) D = true := by
            rw [ldClauseWfB_eq_true_iff]
            refine ⟨fun l hl ↦ by rw [hExEq b]; exact hwfCE.1 l (hDe ▸ hl),
              by rw [hDe]; exact hwfCE.2.1, ?_⟩
            rw [hDu, uLitsWfB_eq_true_iff, hUnEq b]
            refine ⟨fun p hp ↦ ?_, hndCU.sublist (List.filter_sublist.map Prod.fst)⟩
            rw [List.mem_filter] at hp ⊢
            exact ⟨(uLitsWfB_eq_true_iff.1 hwfCE.2.2).1 p hp.1, hp.2⟩
          have hns : checkLDStepB mode (Φ.restrictVar u b) (out ++ [(D,
            .axiomIdx aIdx')]) out.length
              (D, .axiomIdx aIdx') = true := by
            rw [checkLDStepB_axiomIdx]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨hDwf, ⟨haIdx'Lt, ?_⟩, ?_⟩
            · rw [List.getD_eq_getElem _ _ haIdx'Lt, haIdx'Eq, clauseNonTautB_eq_true_iff]
              intro l hl hneg
              exact (clauseNonTautB_eq_true_iff A).1 hAnt l (List.mem_of_mem_filter hl)
                (List.mem_of_mem_filter hneg)
            · rw [List.getD_eq_getElem _ _ haIdx'Lt, haIdx'Eq]
          exact pushEntry (D, .axiomIdx aIdx') hns hDsub
        | univRed i v =>
          by_cases hvu : v = u
          · exact False.elim (hnoURu i v (by simp [hlk]) hvu hsatC)
          rw [checkLDStepB_univRed] at hstepK
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hstepK
          obtain ⟨-, ⟨⟨⟨⟨⟨hik, hvMem⟩, hvAny⟩, hprec⟩, hCe⟩, hCu⟩⟩ := hstepK
          set C₁ := (ls.getD i (LDClause.empty, .axiomIdx 0)).1
          have hC1eq : C₁ = (ls[i]'(hik.trans hkLt)).1 :=
            congrArg Prod.fst (List.getD_eq_getElem _ _ (hik.trans hkLt))
          have hunsat1 : ¬ satU b C₁ := by
            intro hs1
            have hmemC : (u, if b then .pos else .neg) ∈ C.uLits := by
              rw [hCu, List.mem_filter]
              exact ⟨hs1, bne_iff_ne.2 (Ne.symm hvu)⟩
            exact hsatC hmemC
          obtain ⟨j, hj, hsub1⟩ := houtMap i hik (by simpa [← hC1eq] using hunsat1)
          rw [← hC1eq] at hsub1
          set D₁ := (out[j]).1
          have hwfD1 := houtD.clauseWfB hj
          have hndD1 : (D₁.uLits.map Prod.fst).Nodup :=
            (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfD1).2).2
          have hndC1F : ((C₁.uLits.filter fun p ↦ p.1 != u).map Prod.fst).Nodup :=
            (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _)
              (by rw [hC1eq]; exact hderiv.clauseWfB (hik.trans hkLt))).2).2.sublist
                (List.filter_sublist.map Prod.fst)
          have hndCuF : ((C.uLits.filter fun p ↦ p.1 != u).map Prod.fst).Nodup :=
            hndCU.sublist (List.filter_sublist.map Prod.fst)
          by_cases hvD1 : D₁.uLits.any (fun p ↦ p.1 == v) = true
          · set D : LDClause := ⟨D₁.eLits, D₁.uLits.filter fun p ↦ p.1 != v⟩
            have hDsub : D.Subclause ⟨C.eLits, C.uLits.filter fun p ↦ p.1 != u⟩ := by
              refine ⟨fun l hl ↦ by rw [hCe]; exact hsub1.1 l hl, fun p hp ↦ ?_⟩
              rw [List.mem_filter] at hp
              obtain ⟨e', he', href⟩ := hsub1.2 p hp.1
              refine ⟨e', ?_, href⟩
              rw [uLookup_eq_some_iff_of_nodup hndC1F] at he'
              rw [uLookup_eq_some_iff_of_nodup hndCuF]
              rw [List.mem_filter] at he' ⊢
              rw [hCu, List.mem_filter]
              exact ⟨⟨he'.1, hp.2⟩, he'.2⟩
            have hns : checkLDStepB mode (Φ.restrictVar u b) (out ++ [(D, .univRed j v)]) out.length
                (D, .univRed j v) = true := by
              rw [checkLDStepB_univRed]
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              have hwfD1' := ldClauseWfB_eq_true_iff.1 hwfD1
              have hu1 := uLitsWfB_eq_true_iff.1 hwfD1'.2.2
              refine ⟨ldClauseWfB_eq_true_iff.2 ⟨hwfD1'.1, hwfD1'.2.1, uLitsWfB_eq_true_iff.2
                ⟨fun p hp ↦ hu1.1 p (List.mem_of_mem_filter hp),
                  hu1.2.sublist (List.filter_sublist.map Prod.fst)⟩⟩, ?_⟩
              · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj]
                refine ⟨⟨⟨⟨⟨hj, by rw [hUnEq b, List.mem_filter]; exact ⟨hvMem, bne_iff_ne.2 hvu⟩⟩,
                  hvD1⟩, ?_⟩, rfl⟩, rfl⟩
                rw [List.all_eq_true]
                intro l hl
                simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, PCNF.precedesB_eq_true_iff]
                intro hpr
                have hpr' := (PCNF.precedes_of_precedes_restrict hpr).1
                have := (List.all_eq_true.1 hprec) l (hsub1.1 l hl)
                simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
                  PCNF.precedesB_eq_true_iff] at this
                exact this hpr'
            exact pushEntry (D, .univRed j v) hns hDsub
          · refine keepOut j hj ⟨fun l hl ↦ by rw [hCe]; exact hsub1.1 l hl, fun p hp ↦ ?_⟩
            have hpne : (p.1 != v) = true := by
              simp only [List.any_eq_true, not_exists, not_and] at hvD1
              simp only [bne_iff_ne, ne_eq]
              intro heq; exact hvD1 p hp (beq_iff_eq.2 heq)
            obtain ⟨e', he', href⟩ := hsub1.2 p hp
            refine ⟨e', ?_, href⟩
            rw [uLookup_eq_some_iff_of_nodup hndC1F] at he'
            rw [uLookup_eq_some_iff_of_nodup hndCuF]
            rw [List.mem_filter] at he' ⊢
            rw [hCu, List.mem_filter]
            exact ⟨⟨he'.1, hpne⟩, he'.2⟩
        | res i₁ i₂ pivot =>
          rw [checkLDStepB_res] at hstepK
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hstepK
          obtain ⟨-, ⟨h1k, h2k⟩, hres⟩ := hstepK
          set C₁ := (ls.getD i₁ (LDClause.empty, .axiomIdx 0)).1
          set C₂ := (ls.getD i₂ (LDClause.empty, .axiomIdx 0)).1
          have hC1eq : C₁ = (ls[i₁]'(h1k.trans hkLt)).1 :=
            congrArg Prod.fst (List.getD_eq_getElem _ _ (h1k.trans hkLt))
          have hC2eq : C₂ = (ls[i₂]'(h2k.trans hkLt)).1 :=
            congrArg Prod.fst (List.getD_eq_getElem _ _ (h2k.trans hkLt))
          have hwfC1 : ldClauseWfB Φ C₁ = true := by
            rw [hC1eq]; exact hderiv.clauseWfB (h1k.trans hkLt)
          have hwfC2 : ldClauseWfB Φ C₂ = true := by
            rw [hC2eq]; exact hderiv.clauseWfB (h2k.trans hkLt)
          have hndC1 : (C₁.uLits.map Prod.fst).Nodup :=
            (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfC1).2).2
          have hndC2 : (C₂.uLits.map Prod.fst).Nodup :=
            (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfC2).2).2
          have hndC1F : ((C₁.uLits.filter fun p ↦ p.1 != u).map Prod.fst).Nodup :=
            hndC1.sublist (List.filter_sublist.map Prod.fst)
          have hndC2F : ((C₂.uLits.filter fun p ↦ p.1 != u).map Prod.fst).Nodup :=
            hndC2.sublist (List.filter_sublist.map Prod.fst)
          have hndCuF : ((C.uLits.filter fun p ↦ p.1 != u).map Prod.fst).Nodup :=
            hndCU.sublist (List.filter_sublist.map Prod.fst)
          split_ifs at hres with hpivE hpivU
          · -- Existential pivot `pivot ∈ Φ.existVars` (so `pivot ≠ u`)
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hres
            obtain ⟨⟨⟨⟨hp1, hp2⟩, hCe⟩, hok⟩, hCu⟩ := hres
            have hunsat1 : ¬ satU b C₁ := by
              intro hs1
              obtain ⟨e', he', hr'⟩ :=
                (subclause_mergeULitsResult_left hndC1 hndC2).2 _ hs1
              have hmemC : (u, e') ∈ C.uLits :=
                (uLookup_eq_some_iff_of_nodup hndCU).1
                  ((LDClause.uLookup_congr hCu).trans he')
              rcases hr' with rfl | rfl
              · exact hsatC hmemC
              · exact hnoMerged k hkLt
                  (by rw [hlk]; exact (uLookup_eq_some_iff_of_nodup hndCU).2 hmemC)
            have hunsat2 : ¬ satU b C₂ := by
              intro hs2
              obtain ⟨e', he', hr'⟩ :=
                (subclause_mergeULitsResult_right hndC1 hndC2).2 _ hs2
              have hmemC : (u, e') ∈ C.uLits :=
                (uLookup_eq_some_iff_of_nodup hndCU).1
                  ((LDClause.uLookup_congr hCu).trans he')
              rcases hr' with rfl | rfl
              · exact hsatC hmemC
              · exact hnoMerged k hkLt
                  (by rw [hlk]; exact (uLookup_eq_some_iff_of_nodup hndCU).2 hmemC)
            obtain ⟨j₁, hj₁, hsub1⟩ := houtMap i₁ h1k (by simpa [← hC1eq] using hunsat1)
            obtain ⟨j₂, hj₂, hsub2⟩ := houtMap i₂ h2k (by simpa [← hC2eq] using hunsat2)
            rw [← hC1eq] at hsub1
            rw [← hC2eq] at hsub2
            set D₁ := (out[j₁]).1
            set D₂ := (out[j₂]).1
            have hCeSub1 : ∀ l ∈ C₁.eLits, l ≠ (pivot, true) → l ∈ C.eLits := fun l hl hne ↦ by
              rw [hCe]
              exact mem_eraseDupsBy_beq.2 (List.mem_append_left _
                (List.mem_filter.2 ⟨hl, bne_iff_ne.2 hne⟩))
            have hCeSub2 : ∀ l ∈ C₂.eLits, l ≠ (pivot, false) → l ∈ C.eLits := fun l hl hne ↦ by
              rw [hCe]
              exact mem_eraseDupsBy_beq.2 (List.mem_append_right _
                (List.mem_filter.2 ⟨hl, bne_iff_ne.2 hne⟩))
            have hCuSub1 : (LDClause.mk [] (C₁.uLits.filter fun p ↦ p.1 != u)).Subclause
                ⟨[], C.uLits.filter fun p ↦ p.1 != u⟩ := by
              refine ⟨by simp, fun p hp ↦ ?_⟩
              rw [List.mem_filter] at hp
              obtain ⟨e', he', hr'⟩ := (subclause_mergeULitsResult_left hndC1 hndC2).2 p hp.1
              refine ⟨e', (uLookup_eq_some_iff_of_nodup hndCuF).2
                (List.mem_filter.2 ⟨(uLookup_eq_some_iff_of_nodup hndCU).1
                  ((LDClause.uLookup_congr hCu).trans he'), hp.2⟩), hr'⟩
            have hCuSub2 : (LDClause.mk [] (C₂.uLits.filter fun p ↦ p.1 != u)).Subclause
                ⟨[], C.uLits.filter fun p ↦ p.1 != u⟩ := by
              refine ⟨by simp, fun p hp ↦ ?_⟩
              rw [List.mem_filter] at hp
              obtain ⟨e', he', hr'⟩ := (subclause_mergeULitsResult_right hndC1 hndC2).2 p hp.1
              refine ⟨e', (uLookup_eq_some_iff_of_nodup hndCuF).2
                (List.mem_filter.2 ⟨(uLookup_eq_some_iff_of_nodup hndCU).1
                  ((LDClause.uLookup_congr hCu).trans he'), hp.2⟩), hr'⟩
            by_cases hD1p : (pivot, true) ∈ D₁.eLits
            · by_cases hD2p : (pivot, false) ∈ D₂.eLits
              · have hwfD1 := houtD.clauseWfB hj₁
                have hwfD2 := houtD.clauseWfB hj₂
                have hndD1 : (D₁.uLits.map Prod.fst).Nodup :=
                  (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfD1).2).2
                have hndD2 : (D₂.uLits.map Prod.fst).Nodup :=
                  (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfD2).2).2
                set De := (D₁.eLits.filter (· != (pivot, true)) ++
                    D₂.eLits.filter (· != (pivot, false))).eraseDupsBy (· == ·)
                set Du := mergeULitsResult D₁.uLits D₂.uLits
                set D : LDClause := ⟨De, Du⟩
                have hDsubE : ∀ l ∈ D.eLits, l ∈ C.eLits := by
                  intro l hl
                  rw [mem_eraseDupsBy_beq, List.mem_append, List.mem_filter, List.mem_filter] at hl
                  rcases hl with ⟨hl1, hne⟩ | ⟨hl2, hne⟩
                  · exact hCeSub1 l (hsub1.1 l hl1) (bne_iff_ne.1 hne)
                  · exact hCeSub2 l (hsub2.1 l hl2) (bne_iff_ne.1 hne)
                have hDsubU : (LDClause.mk [] D.uLits).Subclause
                    ⟨[], C.uLits.filter fun p ↦ p.1 != u⟩ := by
                  have h1 : (LDClause.mk [] D.uLits).Subclause
                      ⟨[], mergeULitsResult (C₁.uLits.filter fun p ↦ p.1 != u)
                        (C₂.uLits.filter fun p ↦ p.1 != u)⟩ :=
                    mergeULitsResult_subclause_mono hndD1 hndD2 hndC1F hndC2F
                      ⟨by simp, hsub1.2⟩ ⟨by simp, hsub2.2⟩
                  refine ⟨by simp, fun p hp ↦ ?_⟩
                  obtain ⟨e', he', hr'⟩ := h1.2 p hp
                  have hndMF : ((mergeULitsResult (C₁.uLits.filter fun p ↦ p.1 != u)
                      (C₂.uLits.filter fun p ↦ p.1 != u)).map Prod.fst).Nodup := by
                    have hm := uLitsWfB_mergeULitsResult
                      (Φ := ⟨[(false, C₁.uLits.map Prod.fst ++ C₂.uLits.map Prod.fst)], []⟩)
                      (uLitsWfB_eq_true_iff.2 ⟨fun q hq ↦ by
                        simp only [PCNF.mem_univVars_iff]
                        exact ⟨_, List.mem_cons_self, List.mem_append_left _
                          (List.mem_map_of_mem (List.mem_of_mem_filter hq))⟩, hndC1F⟩)
                      (uLitsWfB_eq_true_iff.2 ⟨fun q hq ↦ by
                        simp only [PCNF.mem_univVars_iff]
                        exact ⟨_, List.mem_cons_self, List.mem_append_right _
                          (List.mem_map_of_mem (List.mem_of_mem_filter hq))⟩, hndC2F⟩)
                    exact (uLitsWfB_eq_true_iff.1 hm).2
                  have hmemMF := (uLookup_eq_some_iff_of_nodup hndMF).1 he'
                  rcases (mem_mergeULitsResult_iff hndC1F hndC2F).1 hmemMF with
                    ⟨e₁, he₁, ⟨e₂, he₂, rfl⟩ | ⟨hnot2, rfl⟩⟩ | ⟨hnot1, he₂⟩
                  · rw [List.mem_filter] at he₁ he₂
                    have hmemM := (mem_mergeULitsResult_iff hndC1 hndC2).2
                      (Or.inl ⟨e₁, he₁.1, Or.inl ⟨e₂, he₂.1, rfl⟩⟩)
                    exact ⟨e₁.combine e₂, (uLookup_eq_some_iff_of_nodup hndCuF).2
                      (List.mem_filter.2 ⟨hCu ▸ hmemM, he₁.2⟩), hr'⟩
                  · rw [List.mem_filter] at he₁
                    have hmemM : (p.1, e') ∈ C.uLits := by
                      by_cases hex2 : ∃ e₂, (p.1, e₂) ∈ C₂.uLits
                      · obtain ⟨e₂, he₂⟩ := hex2
                        exact absurd (List.mem_filter.2 ⟨he₂, he₁.2⟩) (hnot2 e₂)
                      · push Not at hex2
                        exact hCu ▸ (mem_mergeULitsResult_iff hndC1 hndC2).2
                          (Or.inl ⟨e', he₁.1, Or.inr ⟨hex2, rfl⟩⟩)
                    exact ⟨e', (uLookup_eq_some_iff_of_nodup hndCuF).2
                      (List.mem_filter.2 ⟨hmemM, he₁.2⟩), hr'⟩
                  · rw [List.mem_filter] at he₂
                    have hmemM : (p.1, e') ∈ C.uLits := by
                      by_cases hex1 : ∃ e₁, (p.1, e₁) ∈ C₁.uLits
                      · obtain ⟨e₁, he₁⟩ := hex1
                        exact absurd (List.mem_filter.2 ⟨he₁, he₂.2⟩) (hnot1 e₁)
                      · push Not at hex1
                        exact hCu ▸ (mem_mergeULitsResult_iff hndC1 hndC2).2 (Or.inr ⟨hex1, he₂.1⟩)
                    exact ⟨e', (uLookup_eq_some_iff_of_nodup hndCuF).2
                      (List.mem_filter.2 ⟨hmemM, he₂.2⟩), hr'⟩
                have hns : checkLDStepB mode (Φ.restrictVar u b)
                    (out ++ [(D, .res j₁ j₂ pivot)]) out.length (D, .res j₁ j₂ pivot) = true := by
                  have hpivE' : pivot ∈ (Φ.restrictVar u b).existVars := by
                    rw [hExEq b]; exact hpivE
                  have hwfDu : uLitsWfB (Φ.restrictVar u b) Du = true :=
                    uLitsWfB_mergeULitsResult
                      (Eq.mp (Bool.and_eq_true _ _) hwfD1).2
                      (Eq.mp (Bool.and_eq_true _ _) hwfD2).2
                  have hwfD : ldClauseWfB (Φ.restrictVar u b) D = true := by
                    rw [ldClauseWfB_eq_true_iff]
                    refine ⟨fun l hl ↦ by rw [hExEq b]; exact hwfCE.1 l (hDsubE l hl), ?_, hwfDu⟩
                    rw [clauseNonTautB_eq_true_iff]
                    intro l hl hneg
                    exact (clauseNonTautB_eq_true_iff C.eLits).1 hwfCE.2.1 l
                      (hDsubE l hl) (hDsubE (l.1, !l.2) hneg)
                  rw [checkLDStepB_res]; dsimp only
                  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj₁,
                    List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj₂]
                  simp only [Bool.and_eq_true, decide_eq_true_eq, hwfD, true_and, hpivE',
                    ↓reduceIte]
                  refine ⟨⟨hj₁, hj₂⟩, ⟨⟨⟨⟨hD1p, hD2p⟩, rfl⟩, ?_⟩, rfl⟩⟩
                  refine mergeULitsOkB_of_subclause hndC1 hndC2
                    (LDClause.Subclause.trans
                      (⟨by simp, hsub1.2⟩ : (LDClause.mk [] D₁.uLits).Subclause
                        ⟨[], C₁.uLits.filter fun p ↦ p.1 != u⟩)
                      ⟨by simp, fun p hp ↦ ⟨p.2,
                        (uLookup_eq_some_iff_of_nodup (C := ⟨[], C₁.uLits⟩) hndC1).2
                          (List.mem_of_mem_filter hp), Or.inl rfl⟩⟩ hndC1F)
                    (LDClause.Subclause.trans
                      (⟨by simp, hsub2.2⟩ : (LDClause.mk [] D₂.uLits).Subclause
                        ⟨[], C₂.uLits.filter fun p ↦ p.1 != u⟩)
                      ⟨by simp, fun p hp ↦ ⟨p.2,
                        (uLookup_eq_some_iff_of_nodup (C := ⟨[], C₂.uLits⟩) hndC2).2
                          (List.mem_of_mem_filter hp), Or.inl rfl⟩⟩ hndC2F)
                    (fun w hw1 _ hpr ↦ ?_) hok
                  rw [PCNF.precedesB_eq_true_iff] at hpr ⊢
                  obtain ⟨ew, hew⟩ := hw1
                  have hwu' : w ∈ (Φ.restrictVar u b).univVars :=
                    (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfD1).2).1 (w, ew) hew
                  rw [hUnEq b, List.mem_filter] at hwu'
                  have hpivNeU : pivot ≠ u := fun heq ↦ hwf.disjoint_exist_univ (heq ▸ hpivE) huInU
                  exact PCNF.precedes_restrict_of_opposite (by simp [hpivNeU])
                    (by simp [bne_iff_ne.1 hwu'.2]) (Or.inl ⟨hpivE, hwu'.1⟩) hwf hpr
                exact pushEntry (D, .res j₁ j₂ pivot) hns ⟨hDsubE, hDsubU.2⟩
              · refine keepOut j₂ hj₂
                  ⟨fun l hl ↦ hCeSub2 l (hsub2.1 l hl) fun heq ↦ hD2p (heq ▸ hl),
                  (LDClause.Subclause.trans
                    (⟨by simp, hsub2.2⟩ : (LDClause.mk [] D₂.uLits).Subclause
                      ⟨[], C₂.uLits.filter fun p ↦ p.1 != u⟩)
                    hCuSub2 hndC2F).2⟩
            · refine keepOut j₁ hj₁ ⟨fun l hl ↦ hCeSub1 l (hsub1.1 l hl) fun heq ↦ hD1p (heq ▸ hl),
                (LDClause.Subclause.trans
                  (⟨by simp, hsub1.2⟩ : (LDClause.mk [] D₁.uLits).Subclause
                    ⟨[], C₁.uLits.filter fun p ↦ p.1 != u⟩)
                  hCuSub1 hndC1F).2⟩
          · -- Universal pivot `pivot ∈ Φ.univVars`
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hres
            obtain ⟨⟨⟨⟨⟨hallowU, hlu1⟩, hlu2⟩, hCe⟩, hok⟩, hCu⟩ := hres
            have hCeSub1 : ∀ l ∈ C₁.eLits, l ∈ C.eLits := fun l hl ↦ by
              rw [hCe]; exact mem_eraseDupsBy_beq.2 (List.mem_append_left _ hl)
            have hCeSub2 : ∀ l ∈ C₂.eLits, l ∈ C.eLits := fun l hl ↦ by
              rw [hCe]; exact mem_eraseDupsBy_beq.2 (List.mem_append_right _ hl)
            by_cases hpivEq : pivot = u
            · -- Resolving on `u` itself! `C₁` has `(u, .pos)`, `C₂` has `(u, .neg)`.
              subst pivot
              cases b
              · have hunsat1 : ¬ satU false C₁ := by
                  intro hs1
                  have h1 := (uLookup_eq_some_iff_of_nodup hndC1).2 hs1
                  rw [hlu1] at h1; cases h1
                obtain ⟨j₁, hj₁, hsub1⟩ := houtMap i₁ h1k (by simpa [← hC1eq] using hunsat1)
                rw [← hC1eq] at hsub1
                refine keepOut j₁ hj₁ ⟨fun l hl ↦ hCeSub1 l (hsub1.1 l hl), fun p hp ↦ ?_⟩
                obtain ⟨e₁, he₁, hr₁⟩ := hsub1.2 p hp
                have hm1 := (uLookup_eq_some_iff_of_nodup hndC1F).1 he₁
                have hndu1 : ((C₁.uLits.filter fun q ↦ q.1 != u).map Prod.fst).Nodup := hndC1F
                have hndu2 : ((C₂.uLits.filter fun q ↦ q.1 != u).map Prod.fst).Nodup := hndC2F
                obtain ⟨e', he', hr'⟩ :=
                  (subclause_mergeULitsResult_left hndu1 hndu2).2 (p.1, e₁) hm1
                have hmemC : (p.1, e') ∈ C.uLits :=
                  (uLookup_eq_some_iff_of_nodup hndCU).1
                    ((LDClause.uLookup_congr hCu).trans he')
                exact ⟨e', (uLookup_eq_some_iff_of_nodup hndCuF).2
                  (List.mem_filter.2 ⟨hmemC, (List.mem_filter.1 hm1).2⟩),
                  by rcases hr' with rfl | rfl <;> [exact hr₁; exact Or.inr rfl]⟩
              · have hunsat2 : ¬ satU true C₂ := by
                  intro hs2
                  have h2 := (uLookup_eq_some_iff_of_nodup hndC2).2 hs2
                  rw [hlu2] at h2; cases h2
                obtain ⟨j₂, hj₂, hsub2⟩ := houtMap i₂ h2k (by simpa [← hC2eq] using hunsat2)
                rw [← hC2eq] at hsub2
                refine keepOut j₂ hj₂ ⟨fun l hl ↦ hCeSub2 l (hsub2.1 l hl), fun p hp ↦ ?_⟩
                obtain ⟨e₂, he₂, hr₂⟩ := hsub2.2 p hp
                have hm2 := (uLookup_eq_some_iff_of_nodup hndC2F).1 he₂
                have hndu1 : ((C₁.uLits.filter fun q ↦ q.1 != u).map Prod.fst).Nodup := hndC1F
                have hndu2 : ((C₂.uLits.filter fun q ↦ q.1 != u).map Prod.fst).Nodup := hndC2F
                obtain ⟨e', he', hr'⟩ :=
                  (subclause_mergeULitsResult_right hndu1 hndu2).2 (p.1, e₂) hm2
                have hmemC : (p.1, e') ∈ C.uLits :=
                  (uLookup_eq_some_iff_of_nodup hndCU).1
                    ((LDClause.uLookup_congr hCu).trans he')
                exact ⟨e', (uLookup_eq_some_iff_of_nodup hndCuF).2
                  (List.mem_filter.2 ⟨hmemC, (List.mem_filter.1 hm2).2⟩),
                  by rcases hr' with rfl | rfl <;> [exact hr₂; exact Or.inr rfl]⟩
            · -- Universal pivot `pivot ≠ u`
              set u1 := C₁.uLits.filter fun p ↦ p.1 != pivot
              set u2 := C₂.uLits.filter fun p ↦ p.1 != pivot
              have hndu1 : (u1.map Prod.fst).Nodup :=
                hndC1.sublist (List.filter_sublist.map Prod.fst)
              have hndu2 : (u2.map Prod.fst).Nodup :=
                hndC2.sublist (List.filter_sublist.map Prod.fst)
              have hunsat1 : ¬ satU b C₁ := by
                intro hs1
                have h1 : (u, if b then .pos else .neg) ∈ u1 :=
                  List.mem_filter.2 ⟨hs1, bne_iff_ne.2 (Ne.symm hpivEq)⟩
                obtain ⟨e', he', hr'⟩ := (subclause_mergeULitsResult_left hndu1 hndu2).2 _ h1
                have hmemC : (u, e') ∈ C.uLits :=
                  (uLookup_eq_some_iff_of_nodup hndCU).1
                    ((LDClause.uLookup_congr hCu).trans he')
                rcases hr' with rfl | rfl
                · exact hsatC hmemC
                · exact hnoMerged k hkLt
                    (by rw [hlk]; exact (uLookup_eq_some_iff_of_nodup hndCU).2 hmemC)
              have hunsat2 : ¬ satU b C₂ := by
                intro hs2
                have h2 : (u, if b then .pos else .neg) ∈ u2 :=
                  List.mem_filter.2 ⟨hs2, bne_iff_ne.2 (Ne.symm hpivEq)⟩
                obtain ⟨e', he', hr'⟩ := (subclause_mergeULitsResult_right hndu1 hndu2).2 _ h2
                have hmemC : (u, e') ∈ C.uLits :=
                  (uLookup_eq_some_iff_of_nodup hndCU).1
                    ((LDClause.uLookup_congr hCu).trans he')
                rcases hr' with rfl | rfl
                · exact hsatC hmemC
                · exact hnoMerged k hkLt
                    (by rw [hlk]; exact (uLookup_eq_some_iff_of_nodup hndCU).2 hmemC)
              obtain ⟨j₁, hj₁, hsub1⟩ := houtMap i₁ h1k (by simpa [← hC1eq] using hunsat1)
              obtain ⟨j₂, hj₂, hsub2⟩ := houtMap i₂ h2k (by simpa [← hC2eq] using hunsat2)
              rw [← hC1eq] at hsub1
              rw [← hC2eq] at hsub2
              set D₁ := (out[j₁]).1
              set D₂ := (out[j₂]).1
              have hwfD1 := houtD.clauseWfB hj₁
              have hwfD2 := houtD.clauseWfB hj₂
              have hndD1 : (D₁.uLits.map Prod.fst).Nodup :=
                (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfD1).2).2
              have hndD2 : (D₂.uLits.map Prod.fst).Nodup :=
                (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfD2).2).2
              cases hD1u : D₁.uLookup pivot with
              | none =>
                refine keepOut j₁ hj₁ ⟨fun l hl ↦ hCeSub1 l (hsub1.1 l hl), fun p hp ↦ ?_⟩
                have hpne : p.1 ≠ pivot := by
                  rintro rfl
                  rw [(uLookup_eq_some_iff_of_nodup hndD1).2 hp] at hD1u; cases hD1u
                obtain ⟨e₁, he₁, hr₁⟩ := hsub1.2 p hp
                have hm1F := (uLookup_eq_some_iff_of_nodup hndC1F).1 he₁
                have hm1 : (p.1, e₁) ∈ u1 :=
                  List.mem_filter.2 ⟨(List.mem_filter.1 hm1F).1, bne_iff_ne.2 hpne⟩
                obtain ⟨e', he', hr'⟩ := (subclause_mergeULitsResult_left hndu1 hndu2).2 _ hm1
                have hmemC : (p.1, e') ∈ C.uLits :=
                  (uLookup_eq_some_iff_of_nodup hndCU).1
                    ((LDClause.uLookup_congr hCu).trans he')
                exact ⟨e', (uLookup_eq_some_iff_of_nodup hndCuF).2
                  (List.mem_filter.2 ⟨hmemC, (List.mem_filter.1 hm1F).2⟩),
                  by rcases hr' with rfl | rfl <;> [exact hr₁; exact Or.inr rfl]⟩
              | some e₁ =>
                cases hD2u : D₂.uLookup pivot with
                | none =>
                  refine keepOut j₂ hj₂ ⟨fun l hl ↦ hCeSub2 l (hsub2.1 l hl), fun p hp ↦ ?_⟩
                  have hpne : p.1 ≠ pivot := by
                    rintro rfl
                    rw [(uLookup_eq_some_iff_of_nodup hndD2).2 hp] at hD2u; cases hD2u
                  obtain ⟨e₂, he₂, hr₂⟩ := hsub2.2 p hp
                  have hm2F := (uLookup_eq_some_iff_of_nodup hndC2F).1 he₂
                  have hm2 : (p.1, e₂) ∈ u2 :=
                    List.mem_filter.2 ⟨(List.mem_filter.1 hm2F).1, bne_iff_ne.2 hpne⟩
                  obtain ⟨e', he', hr'⟩ := (subclause_mergeULitsResult_right hndu1 hndu2).2 _ hm2
                  have hmemC : (p.1, e') ∈ C.uLits :=
                    (uLookup_eq_some_iff_of_nodup hndCU).1
                      ((LDClause.uLookup_congr hCu).trans he')
                  exact ⟨e', (uLookup_eq_some_iff_of_nodup hndCuF).2
                    (List.mem_filter.2 ⟨hmemC, (List.mem_filter.1 hm2F).2⟩),
                    by rcases hr' with rfl | rfl <;> [exact hr₂; exact Or.inr rfl]⟩
                | some e₂ =>
                  have he1pos : e₁ = .pos := by
                    obtain ⟨f₁, hf₁, hr₁⟩ := hsub1.2 (pivot, e₁)
                      ((uLookup_eq_some_iff_of_nodup hndD1).1 hD1u)
                    have hf1' := (List.mem_filter.1 ((uLookup_eq_some_iff_of_nodup hndC1F).1 hf₁)).1
                    have := (uLookup_eq_some_iff_of_nodup hndC1).2 hf1'
                    rw [hlu1] at this; cases this
                    rcases hr₁ with rfl | h' <;> [rfl; cases h']
                  have he2neg : e₂ = .neg := by
                    obtain ⟨f₂, hf₂, hr₂⟩ := hsub2.2 (pivot, e₂)
                      ((uLookup_eq_some_iff_of_nodup hndD2).1 hD2u)
                    have hf2' := (List.mem_filter.1 ((uLookup_eq_some_iff_of_nodup hndC2F).1 hf₂)).1
                    have := (uLookup_eq_some_iff_of_nodup hndC2).2 hf2'
                    rw [hlu2] at this; cases this
                    rcases hr₂ with rfl | h' <;> [rfl; cases h']
                  subst he1pos he2neg
                  set du1 := D₁.uLits.filter fun p ↦ p.1 != pivot
                  set du2 := D₂.uLits.filter fun p ↦ p.1 != pivot
                  have hnddu1 : (du1.map Prod.fst).Nodup :=
                    hndD1.sublist (List.filter_sublist.map Prod.fst)
                  have hnddu2 : (du2.map Prod.fst).Nodup :=
                    hndD2.sublist (List.filter_sublist.map Prod.fst)
                  set De := (D₁.eLits ++ D₂.eLits).eraseDupsBy (· == ·)
                  set Du := mergeULitsResult du1 du2
                  set D : LDClause := ⟨De, Du⟩
                  have hDsubE : ∀ l ∈ D.eLits, l ∈ C.eLits := by
                    intro l hl
                    rw [mem_eraseDupsBy_beq, List.mem_append] at hl
                    rcases hl with hl1 | hl2
                    · exact hCeSub1 l (hsub1.1 l hl1)
                    · exact hCeSub2 l (hsub2.1 l hl2)
                  have hsubdu1 : (LDClause.mk [] du1).Subclause ⟨[], u1⟩ := by
                    refine ⟨by simp, fun p hp ↦ ?_⟩
                    rw [List.mem_filter] at hp
                    obtain ⟨f, hf, hr⟩ := hsub1.2 p hp.1
                    have hf' := (List.mem_filter.1 ((uLookup_eq_some_iff_of_nodup hndC1F).1 hf)).1
                    exact ⟨f, (uLookup_eq_some_iff_of_nodup hndu1).2
                      (List.mem_filter.2 ⟨hf', hp.2⟩), hr⟩
                  have hsubdu2 : (LDClause.mk [] du2).Subclause ⟨[], u2⟩ := by
                    refine ⟨by simp, fun p hp ↦ ?_⟩
                    rw [List.mem_filter] at hp
                    obtain ⟨f, hf, hr⟩ := hsub2.2 p hp.1
                    have hf' := (List.mem_filter.1 ((uLookup_eq_some_iff_of_nodup hndC2F).1 hf)).1
                    exact ⟨f, (uLookup_eq_some_iff_of_nodup hndu2).2
                      (List.mem_filter.2 ⟨hf', hp.2⟩), hr⟩
                  have hDsubU : (LDClause.mk [] D.uLits).Subclause
                      ⟨[], C.uLits.filter fun p ↦ p.1 != u⟩ := by
                    refine ⟨by simp, fun p hp ↦ ?_⟩
                    obtain ⟨e', he', hr'⟩ := (mergeULitsResult_subclause_mono hnddu1 hnddu2 hndu1
                      hndu2 hsubdu1 hsubdu2).2 p hp
                    have hmemC : (p.1, e') ∈ C.uLits :=
                      (uLookup_eq_some_iff_of_nodup hndCU).1
                        ((LDClause.uLookup_congr hCu).trans he')
                    have hpneU : (p.1 != u) = true := by
                      rcases (mem_mergeULitsResult_iff hnddu1 hnddu2).1 hp with
                        ⟨a, ha, _⟩ | ⟨-, ha⟩
                      · obtain ⟨f, hf, _⟩ := hsub1.2 (p.1, a) (List.mem_of_mem_filter ha)
                        exact (List.mem_filter.1 ((uLookup_eq_some_iff_of_nodup hndC1F).1 hf)).2
                      · obtain ⟨f, hf, _⟩ := hsub2.2 p (List.mem_of_mem_filter ha)
                        exact (List.mem_filter.1 ((uLookup_eq_some_iff_of_nodup hndC2F).1 hf)).2
                    exact ⟨e', (uLookup_eq_some_iff_of_nodup hndCuF).2
                      (List.mem_filter.2 ⟨hmemC, hpneU⟩), hr'⟩
                  have hns : checkLDStepB mode (Φ.restrictVar u b)
                      (out ++ [(D, .res j₁ j₂ pivot)]) out.length (D, .res j₁ j₂ pivot) = true := by
                    have hpivNotE : pivot ∉ (Φ.restrictVar u b).existVars := by
                      rw [hExEq b]
                      exact fun hpe ↦ hwf.disjoint_exist_univ hpe hpivU
                    have hpivU' : pivot ∈ (Φ.restrictVar u b).univVars := by
                      rw [hUnEq b, List.mem_filter]; exact ⟨hpivU, bne_iff_ne.2 hpivEq⟩
                    have hwfDu : uLitsWfB (Φ.restrictVar u b) Du = true := by
                      refine uLitsWfB_mergeULitsResult ?_ ?_
                      · have hw1 := uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfD1).2
                        exact uLitsWfB_eq_true_iff.2
                          ⟨fun p hp ↦ hw1.1 p (List.mem_of_mem_filter hp), hnddu1⟩
                      · have hw2 := uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfD2).2
                        exact uLitsWfB_eq_true_iff.2
                          ⟨fun p hp ↦ hw2.1 p (List.mem_of_mem_filter hp), hnddu2⟩
                    have hwfD : ldClauseWfB (Φ.restrictVar u b) D = true := by
                      rw [ldClauseWfB_eq_true_iff]
                      refine ⟨fun l hl ↦ by rw [hExEq b]; exact hwfCE.1 l (hDsubE l hl), ?_, hwfDu⟩
                      rw [clauseNonTautB_eq_true_iff]
                      intro l hl hneg
                      exact (clauseNonTautB_eq_true_iff C.eLits).1 hwfCE.2.1 l
                        (hDsubE l hl) (hDsubE (l.1, !l.2) hneg)
                    rw [checkLDStepB_res]; dsimp only
                    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj₁,
                      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj₂]
                    simp only [Bool.and_eq_true, decide_eq_true_eq, hwfD, true_and, hpivNotE,
                      hpivU', ↓reduceIte]
                    refine ⟨⟨hj₁, hj₂⟩, ⟨⟨⟨⟨⟨hallowU, hD1u⟩, hD2u⟩, rfl⟩, ?_⟩, rfl⟩⟩
                    refine mergeULitsOkB_of_subclause hndu1 hndu2 hsubdu1 hsubdu2
                      (fun w hw1 _ hpr ↦ ?_) hok
                    simp only [decide_eq_true_eq] at hpr ⊢
                    rw [PCNF.restrictVar_eq_restrict, PCNF.vars_restrict]
                    have hpivMem : pivot ∈ Φ.vars.filter fun v ↦
                        ((if v = u then some b else none) : Option Bool).isNone := by
                      rw [← PCNF.vars_restrict]
                      change pivot ∈ (Φ.restrictVar u b).vars
                      obtain ⟨Z', hZ', hv'⟩ := PCNF.mem_univVars_iff.1 hpivU'
                      exact PCNF.mem_vars_iff.2 ⟨(false, Z'), hZ', hv'⟩
                    have hwMem : w ∈ Φ.vars.filter fun v ↦
                        ((if v = u then some b else none) : Option Bool).isNone := by
                      obtain ⟨ew, hew⟩ := hw1
                      have hwu' : w ∈ (Φ.restrictVar u b).univVars :=
                        (uLitsWfB_eq_true_iff.1 (ldClauseWfB_eq_true_iff.1 hwfD1).2.2).1
                          (w, ew) (List.mem_of_mem_filter hew)
                      rw [← PCNF.vars_restrict]
                      change w ∈ (Φ.restrictVar u b).vars
                      obtain ⟨Z', hZ', hv'⟩ := PCNF.mem_univVars_iff.1 hwu'
                      exact PCNF.mem_vars_iff.2 ⟨(false, Z'), hZ', hv'⟩
                    exact idxOf_filter_lt_of_idxOf_lt hwf.2.2.1 _ hpivMem hwMem hpr
                  exact pushEntry (D, .res j₁ j₂ pivot) hns ⟨hDsubE, hDsubU.2⟩
      -- Check whether line `k` is `.univRed i u`: if so and `C₁` has `eLits = []`, one branch
      -- already has an existential-empty clause and immediately yields a refutation!
      rcases hlk : ls[k] with ⟨C₀, s⟩
      cases s with
      | univRed i v =>
        by_cases hvu : v = u
        · subst v
          have hstepK' := hstepK
          rw [hlk] at hstepK'
          rw [checkLDStepB_univRed] at hstepK'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hstepK'
          obtain ⟨-, ⟨⟨⟨⟨⟨hik, _⟩, huAny⟩, hprec⟩, hCe⟩, _⟩⟩ := hstepK'
          set C₁ := (ls.getD i (LDClause.empty, .axiomIdx 0)).1
          have hC1eq : C₁ = (ls[i]'(hik.trans hkLt)).1 :=
            congrArg Prod.fst (List.getD_eq_getElem _ _ (hik.trans hkLt))
          have hC1eEmpty : C₁.eLits = [] := by
            refine List.eq_nil_iff_forall_not_mem.2 fun l hl ↦ ?_
            have hwfC1 := hderiv.clauseWfB (hik.trans hkLt)
            rw [← hC1eq] at hwfC1
            have hle : l.1 ∈ Φ.existVars := (ldClauseWfB_eq_true_iff.1 hwfC1).1 l hl
            have hpr : Φ.Precedes u l.1 := by
              rcases hwf.precedes_or_precedes hle huInU with h' | h'
              · exact absurd h' (hnoPrecU l.1)
              · exact h'
            have := (List.all_eq_true.1 hprec) l hl
            simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
              PCNF.precedesB_eq_true_iff] at this
            exact this hpr
          obtain ⟨⟨p1, p2⟩, hpMem, hpu⟩ := List.any_eq_true.1 huAny
          have hp1u : p1 = u := beq_iff_eq.1 hpu
          subst hp1u
          have hp2NotM : p2 ≠ .merged := fun heq ↦
            hnoMerged i (hik.trans hkLt) (by
              rw [← hC1eq]
              have hwfI := hderiv.clauseWfB (hik.trans hkLt)
              rw [← hC1eq] at hwfI
              exact (uLookup_eq_some_iff_of_nodup
                (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfI).2).2).2
                (heq ▸ hpMem))
          have hwfI := hderiv.clauseWfB (hik.trans hkLt)
          rw [← hC1eq] at hwfI
          have hndC1 : (C₁.uLits.map Prod.fst).Nodup :=
            (uLitsWfB_eq_true_iff.1 (Eq.mp (Bool.and_eq_true _ _) hwfI).2).2
          -- Since `p2 ∈ {.pos, .neg}`, `C₁` is NOT satisfied by `u := !b0`.
          cases p2 with
          | merged => exact absurd rfl hp2NotM
          | pos =>
            have hunsatF : ¬ satU false C₁ := by
              intro hs
              have h1 := (uLookup_eq_some_iff_of_nodup hndC1).2 hpMem
              have h2 := (uLookup_eq_some_iff_of_nodup hndC1).2 hs
              rw [h1] at h2; cases h2
            obtain ⟨j, hj, hsub⟩ := hinvF.2 i hik (by simpa [← hC1eq] using hunsatF)
            have hDe : (outF[j]).1.eLits = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl ↦ by
              have := hsub.1 l hl; rw [← hC1eq, hC1eEmpty] at this; simp at this
            obtain ⟨ls', hls'D, hls'Ne, -, -, hls'Last⟩ := hinvF.1.reduce_to_empty hj hDe
            exact Or.inl ⟨false, ls',
              checkLDDerivB_eq_true_iff.2 ⟨hwfB false, hls'Ne, hls'D, hls'Last⟩⟩
          | neg =>
            have hunsatT : ¬ satU true C₁ := by
              intro hs
              have h1 := (uLookup_eq_some_iff_of_nodup hndC1).2 hpMem
              have h2 := (uLookup_eq_some_iff_of_nodup hndC1).2 hs
              rw [h1] at h2; cases h2
            obtain ⟨j, hj, hsub⟩ := hinvT.2 i hik (by simpa [← hC1eq] using hunsatT)
            have hDe : (outT[j]).1.eLits = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl ↦ by
              have := hsub.1 l hl; rw [← hC1eq, hC1eEmpty] at this; simp at this
            obtain ⟨ls', hls'D, hls'Ne, -, -, hls'Last⟩ := hinvT.1.reduce_to_empty hj hDe
            exact Or.inl ⟨true, ls',
              checkLDDerivB_eq_true_iff.2 ⟨hwfB true, hls'Ne, hls'D, hls'Last⟩⟩
        · obtain ⟨outF', hF'⟩ := extBranch false outF hinvF
            (fun _ _ h' hv _ ↦ by rw [hlk] at h'; cases h'; exact hvu hv)
          obtain ⟨outT', hT'⟩ := extBranch true outT hinvT
            (fun _ _ h' hv _ ↦ by rw [hlk] at h'; cases h'; exact hvu hv)
          exact Or.inr ⟨outF', outT', hF', hT'⟩
      | axiomIdx _ =>
        obtain ⟨outF', hF'⟩ := extBranch false outF hinvF (fun _ _ h' ↦ by rw [hlk] at h'; cases h')
        obtain ⟨outT', hT'⟩ := extBranch true outT hinvT (fun _ _ h' ↦ by rw [hlk] at h'; cases h')
        exact Or.inr ⟨outF', outT', hF', hT'⟩
      | res _ _ _ =>
        obtain ⟨outF', hF'⟩ := extBranch false outF hinvF (fun _ _ h' ↦ by rw [hlk] at h'; cases h')
        obtain ⟨outT', hT'⟩ := extBranch true outT hinvT (fun _ _ h' ↦ by rw [hlk] at h'; cases h')
        exact Or.inr ⟨outF', outT', hF', hT'⟩
  rcases hprefix ls.length le_rfl with hdone | ⟨outF, _, hinvF, _⟩
  · exact hdone
  · have hlastIdx : ls.length - 1 < ls.length :=
      Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
    have hlastEq : (ls[ls.length - 1]).1 = LDClause.empty := by
      rw [← List.getD_eq_getElem _ _ hlastIdx]; exact hlast
    have hunsat : ¬ satU false (ls[ls.length - 1]).1 := by
      simp [satU, hlastEq]
    obtain ⟨j, hj, hsub⟩ := hinvF.2 (ls.length - 1) hlastIdx hunsat
    have hDe : (outF[j]).1.eLits = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl ↦ by
      have := hsub.1 l hl; simp [hlastEq] at this
    obtain ⟨ls', hls'D, hls'Ne, -, -, hls'Last⟩ := hinvF.1.reduce_to_empty hj hDe
    exact ⟨false, ls', checkLDDerivB_eq_true_iff.2 ⟨hwfB false, hls'Ne, hls'D, hls'Last⟩⟩

/-- Refutational soundness of `checkLDDerivB`: every accepted derivation proves `Φ ∈ FalsePCNF`. -/
theorem sound_checkLDDerivB (mode : LDMode) (Φ : PCNF) (ls : List (LDClause × LDStep))
    (h : checkLDDerivB mode Φ ls = true) : Φ ∈ FalsePCNF := by
  have hwf : Φ.WellFormed := (checkLDDerivB_eq_true_iff.1 h).1
  refine ⟨hwf, ?_⟩
  -- Strong induction on `Φ.vars.length`
  suffices ∀ (n : ℕ) (Ψ : PCNF) (ds : List (LDClause × LDStep)),
      Ψ.vars.length = n → checkLDDerivB mode Ψ ds = true → Ψ.IsFalse from
    this Φ.vars.length Φ ls rfl h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Ψ ds hlen hd
    have hwfΨ : Ψ.WellFormed := (checkLDDerivB_eq_true_iff.1 hd).1
    rcases hqp : Ψ.qprefix with _ | ⟨⟨q, Z⟩, rest⟩
    · -- Base case: empty quantifier prefix.
      have hvarsNil : Ψ.vars = [] := PCNF.vars_eq_nil_of_qprefix_nil hqp
      have heNil : Ψ.existVars = [] := PCNF.existVars_eq_nil_of_qprefix_nil hqp
      have huNil : Ψ.univVars = [] := PCNF.univVars_eq_nil_of_qprefix_nil hqp
      rw [checkLDDerivB_eq_true_iff] at hd
      obtain ⟨-, hne, hderiv, hlast⟩ := hd
      have hlastIdx : ds.length - 1 < ds.length :=
        Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
      have hmemLast : (ds[ds.length - 1], ds.length - 1) ∈ ds.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hlastIdx]
      have hs := hderiv _ hmemLast
      have hCeq : (ds[ds.length - 1]).1 = LDClause.empty := by
        rw [← List.getD_eq_getElem _ _ hlastIdx]; exact hlast
      -- Any step on an empty prefix must be `axiomIdx aIdx` with `Ψ.matrix[aIdx] = []`!
      rcases hlk : ds[ds.length - 1] with ⟨C, s⟩
      rw [hlk] at hs
      cases s with
      | axiomIdx aIdx =>
        rw [checkLDStepB_axiomIdx] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        have hAempty : Ψ.matrix[aIdx]'hs.2.1.1 = [] := by
          refine List.eq_nil_iff_forall_not_mem.2 fun l hl ↦ ?_
          have hlv : l.1 ∈ Ψ.vars :=
            hwfΨ.2.2.2 l.1 (CNF.mem_vars.2 ⟨_, List.getElem_mem hs.2.1.1, l.2, hl⟩)
          simp [hvarsNil] at hlv
        rw [PCNF.isFalse_iff_eval_false_of_qprefix_nil hqp]
        rw [Bool.eq_false_iff, ne_eq, CNF.eval_eq_true_iff]
        intro hall
        have := hall [] (hAempty ▸ List.getElem_mem hs.2.1.1)
        simp [Clause.eval] at this
      | univRed i v =>
        rw [checkLDStepB_univRed] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        simp [huNil] at hs
      | res i₁ i₂ pivot =>
        rw [checkLDStepB_res] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        simp [heNil, huNil] at hs
    · -- Nonempty prefix: `Z` is nonempty by `WellFormed`.
      have hZne : Z ≠ [] := hwfΨ.2.1 (q, Z) (by simp [hqp])
      rcases hZ : Z with _ | ⟨v, Z'⟩
      · exact absurd hZ hZne
      · subst hZ
        have hlenDrop : ∀ b : Bool, (Ψ.restrictVar v b).vars.length < n := by
          intro b
          rw [← hlen, PCNF.restrictVar_eq_restrict, PCNF.vars_restrict]
          have hvMem : v ∈ Ψ.vars := PCNF.mem_vars_iff.2 ⟨(q, v :: Z'), by simp [hqp], by simp⟩
          have hfilt : ∀ (l : List ℕ), v ∈ l →
              (l.filter fun w ↦ (if w = v then some b else none).isNone).length < l.length := by
            intro l
            induction l with
            | nil => intro h; simp at h
            | cons a t ih =>
              intro hm
              by_cases hav : a = v
              · subst hav
                have hle :=
                  List.length_filter_le (fun w ↦ (if w = a then some b else none).isNone) t
                simp only [List.filter_cons, ↓reduceIte, Option.isNone_some, Bool.false_eq_true,
                  List.length_cons]
                omega
              · rcases List.mem_cons.1 hm with rfl | ht
                · exact absurd rfl hav
                · have := ih ht
                  simp only [List.filter_cons, hav, ↓reduceIte, Option.isNone_none,
                    List.length_cons]
                  omega
          exact hfilt Ψ.vars hvMem
        cases q
        · -- Outermost universal `v`
          obtain ⟨b, ds', hds'⟩ := univ_project_ldDeriv hwfΨ hqp hd
          have hfB : (Ψ.restrictVar v b).IsFalse := ih _ (hlenDrop b) _ ds' rfl hds'
          exact PCNF.isFalse_of_restrictVar_head_univ hwfΨ hqp hfB
        · -- Outermost existential `v`
          refine PCNF.isFalse_of_forall_restrictVar_head_exist hwfΨ hqp fun b ↦ ?_
          have hρ : Ψ.IsExistRestriction (fun w ↦ if w = v then some b else none) := by
            intro w hw
            by_cases hwv : w = v
            · subst hwv
              exact PCNF.mem_existVars_iff.2 ⟨w :: Z', by simp [hqp], by simp⟩
            · simp [hwv] at hw
          obtain ⟨ds', hds', -, -⟩ := restrict_ldDeriv hwfΨ hρ hd
          exact ih _ (hlenDrop b) _ ds' rfl hds'

end PrenexQBF
end PaperLib
