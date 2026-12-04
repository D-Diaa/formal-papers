module

public import PaperLib.Computability.TuringDegree.LachlanYates.MarkerStabilization

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import TauCeti.Computability.Join
import TauCeti.Computability.RecursiveIn

/-!
# Certified Branch Identification, Ping-Pong Computation Survival, and Lachlan's Theorem 2

This module completes the proof of Lachlan's relativized Maximal Minimal-Pair Theorem (1966,
Theorem 2) by proving that `(mSet A, nSet A)` constructed in
`PaperLib.Computability.TuringDegree.LachlanYates.MaximalMachine` forms a minimal pair relative
to `A`:

1. **Certified branch identification**: Whenever `c₁` on `mSet A ⊕ A` and `c₂` on `nSet A ⊕ A`
   compute the same total function `g : ℕ → ℕ`, at requirement depth `r = encodePair c₁ c₂` the
   true outcome `lachlanTruePath A r` equals `q_lim = encodeSigmas r σM_lim σN_lim`, where
   `σM_lim` and `σN_lim` are the tail-constant limiting `r`-states on `(mSet A)ᶜ` and `(nSet A)ᶜ`.
2. **Ping-pong computation survival**: Because at most one side (`M` or `N`) promotes at any stage,
   and neither lower-priority requirements (`e ≥ r`, blocked by `tInit`) nor higher-priority
   requirements (`e < r`, blocked by certified lower bounds `≥ σ_lim` against the global `r`-state
   ceiling `≤ σ_lim`) can injure the unacted computation before the next visit to
   `pathPrefix (lachlanTruePath A) (r + 1)`, every certified stage agreement past stabilization
   computes the true value `g x`.
3. **Relativized minimal-pair interpolation**: Searching `A`-computably for the first
   post-threshold visit stage of `pathPrefix (lachlanTruePath A) (r + 1)` with record `≥ x`
   computes `X.indicator 1` relative to `A.oracle`, establishing `X.oracle ≤ᵀ A.oracle`.

## Main declarations

- `TuringDegree.LachlanYates.certifiesBranch_spec`,
  `TuringDegree.LachlanYates.lachlanTruePath_eq_encodeSigmas`: certification unpacking and exact
  true-branch identification under total bilateral agreement.
- `TuringDegree.LachlanYates.evaln_output_eq_of_visit`,
  `TuringDegree.LachlanYates.computableIn_of_eval_join_eq`: ping-pong computation survival and
  `A`-computability of bilaterally reducible total functions.
- `TuringDegree.LachlanYates.turingReducible_of_join_mSet_nSet`,
  `TuringDegree.LachlanYates.exists_isMaximalIn_minimalPair_witness`: relativized minimal-pair
  interpolation for `(mSet A, nSet A)` and full witness package for Lachlan's Theorem 2.
-/

@[expose] public section

open scoped Computability
open Encodable Denumerable Set TauCeti.Oracle.Single PaperLib.Priority

namespace TuringDegree.LachlanYates

/-! ### List prefix and node visit-record helpers -/

private theorem take_append_add_len {α : Type*} (l₁ l₂ : List α) (j : ℕ) :
    (l₁ ++ l₂).take (l₁.length + j) = l₁ ++ l₂.take j := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [Nat.succ_add, ih]

private theorem strictLeftOf_take_right {β δ : List ℕ} {m : ℕ}
    (h : StrictLeftOf β δ) (hm : β.length ≤ m) :
    StrictLeftOf β (δ.take m) := by
  rcases h with ⟨γ, a, b, α', β', hab, hβ, hδ⟩
  have hlen : γ.length + 1 ≤ m := by
    have hb_len := congrArg List.length hβ
    simp only [List.length_append, List.length_cons] at hb_len
    omega
  let k' := m - (γ.length + 1)
  have hm_eq : m = γ.length + (k' + 1) := by omega
  have htake : δ.take m = γ ++ b :: β'.take k' := by
    rw [hδ, hm_eq, take_append_add_len]
    rfl
  exact ⟨γ, a, b, α', β'.take k', hab, hβ, htake⟩

private theorem assocGet_records_mono_of_no_leftInjury {A : Set ℕ} {β : List ℕ} (hβ : β ≠ [])
    {s₀ s₁ s₂ : ℕ} (hno : ∀ t ≥ s₀, ¬ StrictLeftOf (accPath A t) β)
    (hs₀ : s₀ ≤ s₁) (hs : s₁ ≤ s₂) :
    assocGet (records (state A s₁)) β ≤ assocGet (records (state A s₂)) β := by
  induction s₂, hs using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih =>
    rw [assocGet_records_state_succ A t hβ, ite_eq_right (hno t (hs₀.trans ht))]
    split_ifs
    · exact ih.trans (Nat.le_succ _)
    · exact ih

private theorem exists_visit_record_ge {A : Set ℕ} {β : List ℕ} (hβ : β ≠ []) {s₀ : ℕ}
    (hno : ∀ t ≥ s₀, ¬ StrictLeftOf (accPath A t) β)
    (hinf : (visitStages (stageOutcome A) β).Infinite) :
    ∀ x s_min : ℕ, s₀ ≤ s_min →
      ∃ s ≥ s_min, s ∈ visitStages (stageOutcome A) β ∧
        x ≤ assocGet (records (state A s)) β := by
  intro x
  induction x with
  | zero =>
    intro s_min _
    obtain ⟨s, hs_vis, hs_gt⟩ := hinf.exists_gt s_min
    exact ⟨s, hs_gt.le, hs_vis, Nat.zero_le _⟩
  | succ x ih =>
    intro s_min hs_min
    obtain ⟨s₁, hs₁_ge, hs₁_vis, hx_le⟩ := ih s_min hs_min
    have hs₁_pref : β <+: accPath A s₁ := hs₁_vis
    have hs₁_succ : assocGet (records (state A (s₁ + 1))) β =
        assocGet (records (state A s₁)) β + 1 := by
      rw [assocGet_records_state_succ A s₁ hβ]
      rw [ite_eq_right (hno s₁ (hs_min.trans hs₁_ge)), ite_eq_left hs₁_pref]
    obtain ⟨s₂, hs₂_vis, hs₂_gt⟩ := hinf.exists_gt s₁
    have hs₁2 : s₁ + 1 ≤ s₂ := Nat.succ_le_of_lt hs₂_gt
    have hmono := assocGet_records_mono_of_no_leftInjury hβ hno
      (hs_min.trans (hs₁_ge.trans (Nat.le_succ s₁))) hs₁2
    rw [hs₁_succ] at hmono
    exact ⟨s₂, hs₁_ge.trans hs₂_gt.le, hs₂_vis, (Nat.succ_le_succ hx_le).trans hmono⟩

private theorem assocGet_records_const_of_quiet {A : Set ℕ} {β : List ℕ} (hβ : β ≠ [])
    {s₀ s : ℕ}
    (hquiet : ∀ t ≥ s₀, ¬ StrictLeftOf (accPath A t) β ∧ ¬ (β <+: accPath A t))
    (hs : s₀ ≤ s) :
    assocGet (records (state A s)) β = assocGet (records (state A s₀)) β := by
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    obtain ⟨hnl, hnv⟩ := hquiet t ht
    rw [assocGet_records_state_succ A t hβ, ite_eq_right hnl, ite_eq_right hnv, ih]

private theorem tInit_ge_succ_of_strictLeftOf {A : Set ℕ} {s₁ t : ℕ} {γ : List ℕ}
    (hst : s₁ < t) (hl : StrictLeftOf (accPath A s₁) γ) :
    s₁ + 1 ≤ tInit (pastPaths (state A t)) γ := by
  have h1 : s₁ + 1 ≤ tInit (pastPaths (state A (s₁ + 1))) γ := by
    rw [tInit_state_succ, ite_eq_left hl]
  have hmono : ∀ u, s₁ + 1 ≤ u →
      tInit (pastPaths (state A (s₁ + 1))) γ ≤ tInit (pastPaths (state A u)) γ := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact le_rfl
    | succ u _ ih =>
      rw [pastPaths_state_succ A u]
      exact ih.trans (le_tInit_concat _ _ _)
  exact h1.trans (hmono t (Nat.succ_le_of_lt hst))

/-! ### Unpacking and packing `certifiesBranch` -/

/-- Unpacking a successful branch certification `certifiesBranch aBits st s α q = true`. -/
theorem certifiesBranch_spec {aBits : ℕ} {st : MachineState} {s : ℕ} {α : List ℕ} {q : ℕ}
    (hcert : certifiesBranch aBits st s α q = true) :
    let r := α.length
    let R := assocGet (records st) (α ++ [q])
    let i0 := max r (tInit (pastPaths st) α)
    marker (mBits st) (i0 + R + 1) < s ∧
    marker (nBits st) (i0 + R + 1) < s ∧
    (∀ z < marker (mBits st) (i0 + R + 1),
      (mBits st).testBit z = false → marker (mBits st) i0 ≤ z →
        decodeSigmaM r q ≤ rState aBits r s z) ∧
    (∀ z < marker (nBits st) (i0 + R + 1),
      (nBits st).testBit z = false → marker (nBits st) i0 ≤ z →
        decodeSigmaN r q ≤ rState aBits r s z) ∧
    (∀ x ≤ R, ∃ d₁ d₂ : Code.Halt,
      Code.evaln (joinAnswers (mBits st) aBits) s (reqCode1 r) x = some d₁ ∧
      Code.evaln (joinAnswers (nBits st) aBits) s (reqCode2 r) x = some d₂ ∧
      d₁.output = d₂.output ∧
      (∀ z < d₁.use, (mBits st).testBit z = false → marker (mBits st) i0 ≤ z →
        decodeSigmaM r q ≤ rState aBits r s z) ∧
      (∀ z < d₂.use, (nBits st).testBit z = false → marker (nBits st) i0 ≤ z →
        decodeSigmaN r q ≤ rState aBits r s z)) := by
  rw [certifiesBranch_def] at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq, allBelow_eq_true_iff] at hcert
  rcases hcert with ⟨⟨⟨⟨hmB, hnB⟩, hagr⟩, hunifM⟩, hunifN⟩
  refine ⟨hmB, hnB, fun z hz hbit hm0 ↦ ?_, fun z hz hbit hn0 ↦ ?_, fun x hx ↦ ?_⟩
  · have hu := hunifM z (lt_of_lt_of_le hz (le_max_right _ _))
    simp only [hbit, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hu
    exact hu.resolve_left (not_lt.mpr hm0)
  · have hu := hunifN z (lt_of_lt_of_le hz (le_max_right _ _))
    simp only [hbit, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hu
    exact hu.resolve_left (not_lt.mpr hn0)
  · have hx' : x < _ + 1 := Nat.lt_succ_of_le hx
    have hag := hagr x hx'
    rw [agreesAtBoth_def] at hag
    cases hd₁ : Code.evaln (joinAnswers (mBits st) aBits) s (reqCode1 α.length) x with
    | none =>
      rw [hd₁] at hag
      cases hag
    | some d₁ =>
      cases hd₂ : Code.evaln (joinAnswers (nBits st) aBits) s (reqCode2 α.length) x with
      | none =>
        rw [hd₁, hd₂] at hag
        cases hag
      | some d₂ =>
        rw [hd₁, hd₂, decide_eq_true_eq] at hag
        refine ⟨d₁, d₂, rfl, rfl, hag, fun z hz hbit hm0 ↦ ?_, fun z hz hbit hn0 ↦ ?_⟩
        · have huse1 : d₁.use ≤ maxBelow (assocGet (records st) (α ++ [q]) + 1)
              (fun y ↦ Code.stageUse (joinAnswers (mBits st) aBits) s (reqCode1 α.length) y) := by
            rw [← Code.stageUse_eq_of_evaln_eq_some hd₁]
            exact le_maxBelow (f := fun y ↦
              Code.stageUse (joinAnswers (mBits st) aBits) s (reqCode1 α.length) y) hx'
          have hu := hunifM z (lt_of_lt_of_le (lt_of_lt_of_le hz huse1) (le_max_left _ _))
          simp only [hbit, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hu
          exact hu.resolve_left (not_lt.mpr hm0)
        · have huse2 : d₂.use ≤ maxBelow (assocGet (records st) (α ++ [q]) + 1)
              (fun y ↦ Code.stageUse (joinAnswers (nBits st) aBits) s (reqCode2 α.length) y) := by
            rw [← Code.stageUse_eq_of_evaln_eq_some hd₂]
            exact le_maxBelow (f := fun y ↦
              Code.stageUse (joinAnswers (nBits st) aBits) s (reqCode2 α.length) y) hx'
          have hu := hunifN z (lt_of_lt_of_le (lt_of_lt_of_le hz huse2) (le_max_left _ _))
          simp only [hbit, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hu
          exact hu.resolve_left (not_lt.mpr hn0)

/-! ### True branch identification under bilateral total agreement -/

private theorem finite_leftInjuryStages_append_of_lt_truePath {A : Set ℕ} {r q : ℕ}
    (hq : q < lachlanTruePath A r) :
    (leftInjuryStages (stageOutcome A)
      (pathPrefix (lachlanTruePath A) r ++ [q])).Finite := by
  let α := pathPrefix (lachlanTruePath A) r
  have h1 : (leftInjuryStages (stageOutcome A) α).Finite :=
    (isTruePath_lachlanTruePath A).finite_leftInjuryStages r
  have h2 : (⋃ a < lachlanTruePath A r, visitStages (stageOutcome A) (α ++ [a])).Finite :=
    (isTruePath_iff_forall_succ.mp (isTruePath_lachlanTruePath A) r).2
  refine (h1.union h2).subset fun s hs ↦ ?_
  rw [mem_leftInjuryStages_iff] at hs
  rcases hs with ⟨γ, a, b, ξ₁, ξ₂, hab, hδ, hβ⟩
  have hlenα : α.length = r := length_pathPrefix _ _
  rcases lt_or_ge γ.length r with hlt | hge
  · refine Or.inl ?_
    rw [mem_leftInjuryStages_iff]
    have htake := congrArg (List.take (γ.length + 1)) hβ
    have h1_le : γ.length + 1 ≤ α.length := by omega
    rw [List.take_append_of_le_length h1_le] at htake
    have hright : (γ ++ b :: ξ₂).take (γ.length + 1) = γ ++ [b] := by
      simpa using take_append_add_len γ (b :: ξ₂) 1
    rw [hright] at htake
    have hpref : γ ++ [b] <+: α := by
      rw [← htake]
      exact List.take_prefix _ α
    have hleft_base : StrictLeftOf (γ ++ a :: ξ₁) (γ ++ [b]) :=
      ⟨γ, a, b, ξ₁, [], hab, rfl, rfl⟩
    exact hleft_base.of_isPrefix (hδ ▸ List.prefix_refl _) hpref
  · refine Or.inr ?_
    have hlen_tot := congrArg List.length hβ
    simp only [List.length_append, List.length_cons, List.length_nil, length_pathPrefix] at hlen_tot
    have hγ_len : γ.length = r := by omega
    have hξ₂_nil : ξ₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hξ₂_nil
    have hγ_eq : γ = α := by
      have htake := congrArg (List.take r) hβ
      rw [List.take_left' hlenα, ← hγ_len, List.take_left] at htake
      exact htake.symm
    subst hγ_eq
    have hb_eq : b = q := (List.singleton_inj.mp ((List.append_right_inj α).mp hβ)).symm
    subst hb_eq
    refine Set.mem_iUnion₂.mpr ⟨a, hab.trans hq, ?_⟩
    rw [mem_visitStages_iff]
    exact ⟨ξ₁, by simpa [List.append_assoc] using hδ.symm⟩

/-- **Certified branch identification**: if `c₁` on `mSet A ⊕ A` and `c₂` on `nSet A ⊕ A` both
compute the total function `g : ℕ → ℕ`, then at `r = encodePair c₁ c₂` the true outcome
`lachlanTruePath A r` equals `encodeSigmas r σM_lim σN_lim`. -/
theorem lachlanTruePath_eq_encodeSigmas {A : Set ℕ} {c₁ c₂ : Code} {g : ℕ → ℕ}
    (hc₁ : ∀ x, Code.eval ((mSet A).join A).oracle c₁ x = Part.some (g x))
    (hc₂ : ∀ x, Code.eval ((nSet A).join A).oracle c₂ x = Part.some (g x))
    {I_M I_N : ℕ}
    (hIM_ge : max (encodePair c₁ c₂) (finalTInit A (encodePair c₁ c₂)) ≤ I_M)
    (hIM_min : ∀ k ≥ max (encodePair c₁ c₂) (finalTInit A (encodePair c₁ c₂)),
      limRState A (encodePair c₁ c₂) (finalMarkerM A I_M) ≤
        limRState A (encodePair c₁ c₂) (finalMarkerM A k))
    (hIN_ge : max (encodePair c₁ c₂) (finalTInit A (encodePair c₁ c₂)) ≤ I_N)
    (hIN_min : ∀ k ≥ max (encodePair c₁ c₂) (finalTInit A (encodePair c₁ c₂)),
      limRState A (encodePair c₁ c₂) (finalMarkerN A I_N) ≤
        limRState A (encodePair c₁ c₂) (finalMarkerN A k)) :
    let r := encodePair c₁ c₂
    lachlanTruePath A r =
      encodeSigmas r (limRState A r (finalMarkerM A I_M))
        (limRState A r (finalMarkerN A I_N)) := by
  intro r
  let α := pathPrefix (lachlanTruePath A) r
  have hlenα : α.length = r := length_pathPrefix _ _
  let I₀ := max r (finalTInit A r)
  let σM_lim := limRState A r (finalMarkerM A I_M)
  let σN_lim := limRState A r (finalMarkerN A I_N)
  have hσM_lt : σM_lim < 2 ^ r := limRState_lt_two_pow A r _
  have hσN_lt : σN_lim < 2 ^ r := limRState_lt_two_pow A r _
  let q_lim := encodeSigmas r σM_lim σN_lim
  have hqlim_lt : q_lim < 2 ^ r * 2 ^ r := encodeSigmas_lt hσM_lt hσN_lt
  rcases lt_trichotomy (lachlanTruePath A r) q_lim with hlt | heq | hgt
  · exfalso
    let q := lachlanTruePath A r
    let β := α ++ [q]
    have hβ_eq : β = pathPrefix (lachlanTruePath A) (r + 1) := (pathPrefix_succ _ r).symm
    have hβ_ne : β ≠ [] := by simp [β]
    have hno_β : ∀ t ≥ tInitStabStage A (r + 1), ¬ StrictLeftOf (accPath A t) β := by
      intro t ht
      rw [hβ_eq]
      exact (no_leftInjury_and_tInit_eq_of_le ht).1
    have hinf_β : (visitStages (stageOutcome A) β).Infinite := by
      rw [hβ_eq]
      exact (isTruePath_lachlanTruePath A).infinite_visitStages (r + 1)
    let s_min := max (max (tInitStabStage A (r + 1)) (tInitStabStage A r))
      (max (stabStage A (max I_M I_N))
        (max (rStateStab A r (finalMarkerM A I_M)) (rStateStab A r (finalMarkerN A I_N))))
    have hs₀_le : tInitStabStage A (r + 1) ≤ s_min :=
      (le_max_left _ _).trans (le_max_left _ _)
    obtain ⟨s, hs_ge, hs_vis, hR_ge⟩ :=
      exists_visit_record_ge hβ_ne hno_β hinf_β (max I_M I_N) s_min hs₀_le
    obtain ⟨_, _, hgo⟩ := mem_visitStages_append_singleton_iff.mp hs_vis
    have hq_lt_B : q < 2 ^ α.length * 2 ^ α.length := by
      rw [hlenα]
      exact hlt.trans hqlim_lt
    have hcert : certifiesBranch (aMask A s) (state A s) s α q = true := by
      have hspec := firstTrue_spec (n := 2 ^ α.length * 2 ^ α.length)
        (p := certifiesBranch (aMask A s) (state A s) s α)
      change outcome (aMask A s) (state A s) s α = q at hgo
      rw [outcome_def] at hgo
      rw [hgo] at hspec
      exact hspec hq_lt_B
    obtain ⟨_, _, hunifM, hunifN, _⟩ := certifiesBranch_spec hcert
    have hs_tr : tInitStabStage A r ≤ s :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hs_ge
    have hs_st : stabStage A (max I_M I_N) ≤ s :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hs_ge
    have hs_rM : rStateStab A r (finalMarkerM A I_M) ≤ s :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hs_ge
    have hs_rN : rStateStab A r (finalMarkerN A I_N) ≤ s :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hs_ge
    have hi0_eq : max α.length (tInit (pastPaths (state A s)) α) = I₀ := by
      rw [hlenα, (no_leftInjury_and_tInit_eq_of_le hs_tr).2]
    rcases lt_decodeSigma_of_lt_encodeSigmas hσM_lt hσN_lt hlt with hM_gt | hN_gt
    · have hmIM_eq : marker (mBits (state A s)) I_M = finalMarkerM A I_M :=
        (marker_state_eq_final_of_le hs_st (le_max_left I_M I_N)).1
      have hIM_lt_bnd : I_M < max α.length (tInit (pastPaths (state A s)) α) +
          assocGet (records (state A s)) β + 1 := by
        have h1 : I_M ≤ assocGet (records (state A s)) β := (le_max_left _ _).trans hR_ge
        omega
      have hz_lt : finalMarkerM A I_M < marker (mBits (state A s))
          (max α.length (tInit (pastPaths (state A s)) α) +
            assocGet (records (state A s)) β + 1) := by
        rw [← hmIM_eq]
        exact strictMono_marker _ hIM_lt_bnd
      have hz_bit : (mBits (state A s)).testBit (finalMarkerM A I_M) = false := by
        rw [← hmIM_eq]
        exact testBit_marker _ I_M
      have hz_ge : marker (mBits (state A s))
          (max α.length (tInit (pastPaths (state A s)) α)) ≤ finalMarkerM A I_M := by
        rw [hi0_eq, ← hmIM_eq]
        exact (strictMono_marker _).monotone hIM_ge
      have hle_sig := hunifM (finalMarkerM A I_M) hz_lt hz_bit hz_ge
      rw [hlenα, rState_eq_limRState_of_le hs_rM] at hle_sig
      exact absurd hle_sig (not_le.mpr hM_gt)
    · have hnIN_eq : marker (nBits (state A s)) I_N = finalMarkerN A I_N :=
        (marker_state_eq_final_of_le hs_st (le_max_right I_M I_N)).2
      have hIN_lt_bnd : I_N < max α.length (tInit (pastPaths (state A s)) α) +
          assocGet (records (state A s)) β + 1 := by
        have h1 : I_N ≤ assocGet (records (state A s)) β := (le_max_right _ _).trans hR_ge
        omega
      have hz_lt : finalMarkerN A I_N < marker (nBits (state A s))
          (max α.length (tInit (pastPaths (state A s)) α) +
            assocGet (records (state A s)) β + 1) := by
        rw [← hnIN_eq]
        exact strictMono_marker _ hIN_lt_bnd
      have hz_bit : (nBits (state A s)).testBit (finalMarkerN A I_N) = false := by
        rw [← hnIN_eq]
        exact testBit_marker _ I_N
      have hz_ge : marker (nBits (state A s))
          (max α.length (tInit (pastPaths (state A s)) α)) ≤ finalMarkerN A I_N := by
        rw [hi0_eq, ← hnIN_eq]
        exact (strictMono_marker _).monotone hIN_ge
      have hle_sig := hunifN (finalMarkerN A I_N) hz_lt hz_bit hz_ge
      rw [hlenα, rState_eq_limRState_of_le hs_rN] at hle_sig
      exact absurd hle_sig (not_le.mpr hN_gt)
  · exact heq
  · exfalso
    classical
    let β := α ++ [q_lim]
    have hβ_ne : β ≠ [] := by simp [β]
    have hfin_left_sib :
        (⋃ q' < lachlanTruePath A r, visitStages (stageOutcome A) (α ++ [q'])).Finite :=
      (isTruePath_iff_forall_succ.mp (isTruePath_lachlanTruePath A) r).2
    have hfin_inj_β : (leftInjuryStages (stageOutcome A) β).Finite :=
      finite_leftInjuryStages_append_of_lt_truePath hgt
    let badSet := leftInjuryStages (stageOutcome A) β ∪
      ⋃ q' < lachlanTruePath A r, visitStages (stageOutcome A) (α ++ [q'])
    have hbad_fin : badSet.Finite := hfin_inj_β.union hfin_left_sib
    let s₁ := max (hbad_fin.toFinset.sup id + 1) (tInitStabStage A r)
    have hno_bad : ∀ t ≥ s₁, t ∉ badSet := by
      intro t ht hmem
      have hle : t ≤ hbad_fin.toFinset.sup id :=
        Finset.le_sup (f := id) (hbad_fin.mem_toFinset.mpr hmem)
      have hs₁_gt : hbad_fin.toFinset.sup id + 1 ≤ t := (le_max_left _ _).trans ht
      omega
    have hquiet_β : ∀ t ≥ s₁, ¬ StrictLeftOf (accPath A t) β ∧ ¬ (β <+: accPath A t) := by
      intro t ht
      refine ⟨fun hl ↦ hno_bad t ht (Or.inl hl), fun hv ↦ hno_bad t ht (Or.inr ?_)⟩
      exact Set.mem_iUnion₂.mpr ⟨q_lim, hgt, hv⟩
    let R_star := assocGet (records (state A s₁)) β
    have hR_eq : ∀ s ≥ s₁, assocGet (records (state A s)) β = R_star :=
      fun s hs ↦ assocGet_records_const_of_quiet hβ_ne hquiet_β hs
    have hex1 : ∀ x : ℕ, ∃ k d,
        Code.evaln (Code.setAnswers ((mSet A).join A)) k c₁ x = some d ∧ d.output = g x := by
      intro x
      have hmem : g x ∈ Code.eval ((mSet A).join A).oracle c₁ x := by
        rw [hc₁ x]
        exact Part.mem_some_iff.mpr rfl
      exact (Code.mem_eval_iff_exists_evaln
        (fun z y ↦ by simp [Code.setAnswers_apply, Set.oracle_apply, eq_comm])).mp hmem
    have hex2 : ∀ x : ℕ, ∃ k d,
        Code.evaln (Code.setAnswers ((nSet A).join A)) k c₂ x = some d ∧ d.output = g x := by
      intro x
      have hmem : g x ∈ Code.eval ((nSet A).join A).oracle c₂ x := by
        rw [hc₂ x]
        exact Part.mem_some_iff.mpr rfl
      exact (Code.mem_eval_iff_exists_evaln
        (fun z y ↦ by simp [Code.setAnswers_apply, Set.oracle_apply, eq_comm])).mp hmem
    let k₁ : ℕ → ℕ := fun x ↦ (hex1 x).choose
    let d₁ : ℕ → Code.Halt := fun x ↦ (hex1 x).choose_spec.choose
    let k₂ : ℕ → ℕ := fun x ↦ (hex2 x).choose
    let d₂ : ℕ → Code.Halt := fun x ↦ (hex2 x).choose_spec.choose
    let U₁_star := maxBelow (R_star + 1) fun x ↦ (d₁ x).use
    let U₂_star := maxBelow (R_star + 1) fun x ↦ (d₂ x).use
    let K_fuel := maxBelow (R_star + 1) fun x ↦ max (k₁ x) (k₂ x)
    let mBnd_star := finalMarkerM A (I₀ + R_star + 1)
    let nBnd_star := finalMarkerN A (I₀ + R_star + 1)
    let B_M := max U₁_star mBnd_star
    let B_N := max U₂_star nBnd_star
    let K_mark := max (I₀ + R_star + 1) (max B_M B_N)
    let S_r := max (maxBelow B_M (rStateStab A r)) (maxBelow B_N (rStateStab A r))
    let s_big := max (max s₁ (max K_fuel (stabStage A K_mark)))
      (max S_r (max (mBnd_star + 1) (max (nBnd_star + 1) (r + 1))))
    have hinf_α := (isTruePath_lachlanTruePath A).infinite_visitStages r
    obtain ⟨s, hs_vis, hs_gt⟩ := hinf_α.exists_gt s_big
    have hs_s1 : s₁ ≤ s :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hs_gt.le
    have hs_fuel : K_fuel ≤ s :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hs_gt.le
    have hs_stab : stabStage A K_mark ≤ s :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hs_gt.le
    have hs_Sr : S_r ≤ s :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hs_gt.le
    have hmBnd_lt : mBnd_star < s :=
      Nat.lt_of_succ_le
        (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hs_gt.le)
    have hnBnd_lt : nBnd_star < s :=
      Nat.lt_of_succ_le (((le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hs_gt.le)
    have hr_lt_s : r < s :=
      Nat.lt_of_succ_le (((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hs_gt.le)
    have hs_tr' : tInitStabStage A r ≤ s := (le_max_right _ _).trans hs_s1
    have hi0_eq : max α.length (tInit (pastPaths (state A s)) α) = I₀ := by
      rw [hlenα, (no_leftInjury_and_tInit_eq_of_le hs_tr').2]
    have hRs_eq : assocGet (records (state A s)) β = R_star := hR_eq s hs_s1
    have hI0_le_K : I₀ ≤ K_mark :=
      (Nat.le_add_right I₀ (R_star + 1)).trans (le_max_left _ _)
    have hIR_le_K : I₀ + R_star + 1 ≤ K_mark := le_max_left _ _
    have hm0_eq : marker (mBits (state A s)) I₀ = finalMarkerM A I₀ :=
      (marker_state_eq_final_of_le hs_stab hI0_le_K).1
    have hn0_eq : marker (nBits (state A s)) I₀ = finalMarkerN A I₀ :=
      (marker_state_eq_final_of_le hs_stab hI0_le_K).2
    have hmB_eq : marker (mBits (state A s)) (I₀ + R_star + 1) = mBnd_star :=
      (marker_state_eq_final_of_le hs_stab hIR_le_K).1
    have hnB_eq : marker (nBits (state A s)) (I₀ + R_star + 1) = nBnd_star :=
      (marker_state_eq_final_of_le hs_stab hIR_le_K).2
    have heval1 : ∀ x < R_star + 1,
        Code.evaln (joinAnswers (mBits (state A s)) (aMask A s)) s (reqCode1 r) x =
          some (d₁ x) := by
      intro x hx
      have hspec := (hex1 x).choose_spec.choose_spec
      have hk_le : k₁ x ≤ s :=
        ((le_max_left (k₁ x) (k₂ x)).trans
          (le_maxBelow (f := fun y ↦ max (k₁ y) (k₂ y)) hx)).trans hs_fuel
      have hmono := Code.evaln_mono hk_le hspec.1
      rw [reqCode1_encodePair]
      refine Code.evaln_eq_some_of_eqOn hmono fun z hz ↦ ?_
      have hzu : z < (d₁ x).use := Set.mem_Iio.mp hz
      have huse_le_BM : (d₁ x).use ≤ B_M :=
        (le_maxBelow (f := fun y ↦ (d₁ y).use) hx).trans (le_max_left _ _)
      have hdiv_lt : z / 2 < B_M := (lt_of_le_of_lt (Nat.div_le_self z 2) hzu).trans_le huse_le_BM
      have hdiv_le_mK : z / 2 ≤ finalMarkerM A K_mark :=
        (hdiv_lt.le.trans ((le_max_left _ _).trans (le_max_right _ _))).trans
          (le_finalMarkerM A K_mark)
      have hdiv_lt_s : z / 2 < s :=
        (lt_of_le_of_lt (Nat.div_le_self z 2) hzu).trans_le
          ((Code.evaln_use_le hspec.1).trans hk_le)
      have hbitM := (testBit_eq_decide_mem_of_stabStage_le hs_stab).1 (z / 2) hdiv_le_mK
      rw [Code.setAnswers_apply, joinAnswers_apply, Option.some.injEq]
      rcases Nat.mod_two_eq_zero_or_one z with hm0 | hm1
      · rw [ite_eq_left hm0]
        by_cases hmem : z / 2 ∈ mSet A
        · have htb : (mBits (state A s)).testBit (z / 2) = true := hbitM.mpr hmem
          have hj : z ∈ (mSet A).join A := Set.mem_join.mpr (Or.inl ⟨hm0, hmem⟩)
          simp [htb, hj]
        · have hnottb : ¬ (mBits (state A s)).testBit (z / 2) = true := mt hbitM.mp hmem
          have hj : z ∉ (mSet A).join A := by
            rw [Set.mem_join]
            rintro (⟨_, hin⟩ | ⟨hm1, _⟩)
            · exact hmem hin
            · omega
          simp [hnottb, hj]
      · have hne0 : z % 2 ≠ 0 := by omega
        rw [ite_eq_right hne0, indicator_eq_of_lt_aMask hdiv_lt_s]
        by_cases hmem : z / 2 ∈ A
        · have hj : z ∈ (mSet A).join A := Set.mem_join.mpr (Or.inr ⟨hm1, hmem⟩)
          simp [hmem, hj]
        · have hj : z ∉ (mSet A).join A := by
            rw [Set.mem_join]
            rintro (⟨hm0, _⟩ | ⟨_, hin⟩)
            · omega
            · exact hmem hin
          simp [hmem, hj]
    have heval2 : ∀ x < R_star + 1,
        Code.evaln (joinAnswers (nBits (state A s)) (aMask A s)) s (reqCode2 r) x =
          some (d₂ x) := by
      intro x hx
      have hspec := (hex2 x).choose_spec.choose_spec
      have hk_le : k₂ x ≤ s :=
        ((le_max_right (k₁ x) (k₂ x)).trans
          (le_maxBelow (f := fun y ↦ max (k₁ y) (k₂ y)) hx)).trans hs_fuel
      have hmono := Code.evaln_mono hk_le hspec.1
      rw [reqCode2_encodePair]
      refine Code.evaln_eq_some_of_eqOn hmono fun z hz ↦ ?_
      have hzu : z < (d₂ x).use := Set.mem_Iio.mp hz
      have huse_le_BN : (d₂ x).use ≤ B_N :=
        (le_maxBelow (f := fun y ↦ (d₂ y).use) hx).trans (le_max_left _ _)
      have hdiv_lt : z / 2 < B_N := (lt_of_le_of_lt (Nat.div_le_self z 2) hzu).trans_le huse_le_BN
      have hdiv_le_nK : z / 2 ≤ finalMarkerN A K_mark :=
        (hdiv_lt.le.trans ((le_max_right _ _).trans (le_max_right _ _))).trans
          (le_finalMarkerN A K_mark)
      have hdiv_lt_s : z / 2 < s :=
        (lt_of_le_of_lt (Nat.div_le_self z 2) hzu).trans_le
          ((Code.evaln_use_le hspec.1).trans hk_le)
      have hbitN := (testBit_eq_decide_mem_of_stabStage_le hs_stab).2 (z / 2) hdiv_le_nK
      rw [Code.setAnswers_apply, joinAnswers_apply, Option.some.injEq]
      rcases Nat.mod_two_eq_zero_or_one z with hm0 | hm1
      · rw [ite_eq_left hm0]
        by_cases hmem : z / 2 ∈ nSet A
        · have htb : (nBits (state A s)).testBit (z / 2) = true := hbitN.mpr hmem
          have hj : z ∈ (nSet A).join A := Set.mem_join.mpr (Or.inl ⟨hm0, hmem⟩)
          simp [htb, hj]
        · have hnottb : ¬ (nBits (state A s)).testBit (z / 2) = true := mt hbitN.mp hmem
          have hj : z ∉ (nSet A).join A := by
            rw [Set.mem_join]
            rintro (⟨_, hin⟩ | ⟨hm1, _⟩)
            · exact hmem hin
            · omega
          simp [hnottb, hj]
      · have hne0 : z % 2 ≠ 0 := by omega
        rw [ite_eq_right hne0, indicator_eq_of_lt_aMask hdiv_lt_s]
        by_cases hmem : z / 2 ∈ A
        · have hj : z ∈ (nSet A).join A := Set.mem_join.mpr (Or.inr ⟨hm1, hmem⟩)
          simp [hmem, hj]
        · have hj : z ∉ (nSet A).join A := by
            rw [Set.mem_join]
            rintro (⟨hm0, _⟩ | ⟨_, hin⟩)
            · omega
            · exact hmem hin
          simp [hmem, hj]
    have hu1_eq : maxBelow (R_star + 1) (fun x ↦
        Code.stageUse (joinAnswers (mBits (state A s)) (aMask A s)) s (reqCode1 r) x) =
          U₁_star := by
      refine le_antisymm (maxBelow_le fun x hx ↦ ?_) (maxBelow_le fun x hx ↦ ?_)
      · rw [Code.stageUse_eq_of_evaln_eq_some (heval1 x hx)]
        exact le_maxBelow (f := fun y ↦ (d₁ y).use) hx
      · rw [← Code.stageUse_eq_of_evaln_eq_some (heval1 x hx)]
        exact le_maxBelow (f := fun y ↦
          Code.stageUse (joinAnswers (mBits (state A s)) (aMask A s)) s (reqCode1 r) y) hx
    have hu2_eq : maxBelow (R_star + 1) (fun x ↦
        Code.stageUse (joinAnswers (nBits (state A s)) (aMask A s)) s (reqCode2 r) x) =
          U₂_star := by
      refine le_antisymm (maxBelow_le fun x hx ↦ ?_) (maxBelow_le fun x hx ↦ ?_)
      · rw [Code.stageUse_eq_of_evaln_eq_some (heval2 x hx)]
        exact le_maxBelow (f := fun y ↦ (d₂ y).use) hx
      · rw [← Code.stageUse_eq_of_evaln_eq_some (heval2 x hx)]
        exact le_maxBelow (f := fun y ↦
          Code.stageUse (joinAnswers (nBits (state A s)) (aMask A s)) s (reqCode2 r) y) hx
    have hcert_qlim : certifiesBranch (aMask A s) (state A s) s α q_lim = true := by
      rw [certifiesBranch_def]
      dsimp only
      rw [hRs_eq, hi0_eq, hlenα, hm0_eq, hn0_eq, hmB_eq, hnB_eq, hu1_eq, hu2_eq]
      rw [decodeSigmaM_encodeSigmas hσM_lt hσN_lt, decodeSigmaN_encodeSigmas hσM_lt hσN_lt]
      simp only [hmBnd_lt, hnBnd_lt, decide_true, Bool.true_and, Bool.and_eq_true,
        allBelow_eq_true_iff]
      refine ⟨⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩, fun z hz ↦ ?_⟩
      · rw [agreesAtBoth_def, heval1 x hx, heval2 x hx, decide_eq_true_eq]
        exact ((hex1 x).choose_spec.choose_spec.2).trans ((hex2 x).choose_spec.choose_spec.2).symm
      · by_cases hbit : (mBits (state A s)).testBit z = true
        · simp [hbit]
        · have hbit_f : (mBits (state A s)).testBit z = false := Bool.eq_false_iff.mpr hbit
          by_cases hlt_m0 : z < finalMarkerM A I₀
          · simp [hbit_f, hlt_m0]
          · simp only [hbit_f, hlt_m0, decide_false, Bool.false_or, decide_eq_true_eq]
            have hz_le_mK : z ≤ finalMarkerM A K_mark :=
              (hz.le.trans ((le_max_left _ _).trans (le_max_right _ _))).trans
                (le_finalMarkerM A K_mark)
            have hdec := (testBit_eq_decide_mem_of_stabStage_le hs_stab).1 z hz_le_mK
            have hnotM : z ∉ mSet A := mt hdec.mpr hbit
            have hrange : z ∈ Set.range (finalMarkerM A) := by
              rw [range_finalMarkerM_eq_compl A]
              exact hnotM
            obtain ⟨k, rfl⟩ := hrange
            have hk_ge : I₀ ≤ k := by
              by_contra hlt_k
              exact hlt_m0 (strictMono_finalMarkerM A (Nat.lt_of_not_ge hlt_k))
            have hrs_le : rStateStab A r (finalMarkerM A k) ≤ s :=
              ((le_maxBelow hz).trans (le_max_left _ _)).trans hs_Sr
            rw [rState_eq_limRState_of_le hrs_le]
            exact hIM_min k hk_ge
      · by_cases hbit : (nBits (state A s)).testBit z = true
        · simp [hbit]
        · have hbit_f : (nBits (state A s)).testBit z = false := Bool.eq_false_iff.mpr hbit
          by_cases hlt_n0 : z < finalMarkerN A I₀
          · simp [hbit_f, hlt_n0]
          · simp only [hbit_f, hlt_n0, decide_false, Bool.false_or, decide_eq_true_eq]
            have hz_le_nK : z ≤ finalMarkerN A K_mark :=
              (hz.le.trans ((le_max_right _ _).trans (le_max_right _ _))).trans
                (le_finalMarkerN A K_mark)
            have hdec := (testBit_eq_decide_mem_of_stabStage_le hs_stab).2 z hz_le_nK
            have hnotN : z ∉ nSet A := mt hdec.mpr hbit
            have hrange : z ∈ Set.range (finalMarkerN A) := by
              rw [range_finalMarkerN_eq_compl A]
              exact hnotN
            obtain ⟨k, rfl⟩ := hrange
            have hk_ge : I₀ ≤ k := by
              by_contra hlt_k
              exact hlt_n0 (strictMono_finalMarkerN A (Nat.lt_of_not_ge hlt_k))
            have hrs_le : rStateStab A r (finalMarkerN A k) ≤ s :=
              ((le_maxBelow hz).trans (le_max_right _ _)).trans hs_Sr
            rw [rState_eq_limRState_of_le hrs_le]
            exact hIN_min k hk_ge
    let q_out := stageOutcome A s α
    have hq_out_le : q_out ≤ q_lim := by
      dsimp only [q_out]
      rw [stageOutcome_def, outcome_def, hlenα]
      exact firstTrue_le_of_true hqlim_lt hcert_qlim
    have hq_out_lt : q_out < lachlanTruePath A r := lt_of_le_of_lt hq_out_le hgt
    have hsv_child : s ∈ visitStages (stageOutcome A) (α ++ [q_out]) :=
      mem_visitStages_append_singleton_iff.mpr ⟨hs_vis, hlenα ▸ hr_lt_s, rfl⟩
    exact hno_bad s hs_s1 (Or.inr (Set.mem_iUnion₂.mpr ⟨q_out, hq_out_lt, hsv_child⟩))

/-! ### Ping-pong computation survival and relativized minimal-pair theorem -/

/-- Stage computation output read at `(s, c, x)` against `M_s ⊕ A`. -/
noncomputable def stageOutM (A : Set ℕ) (s : ℕ) (c : Code) (x : ℕ) : ℕ :=
  ((Code.evaln (joinAnswers (mBits (state A s)) (aMask A s)) s c x).map Code.Halt.output).getD 0

private theorem strictLeftOf_between_visits {A : Set ℕ} {β : List ℕ} {s₁ t : ℕ}
    (_hs₁_vis : s₁ ∈ visitStages (stageOutcome A) β)
    (ht_gt : s₁ < t)
    (hβ_lt : β.length ≤ s₁)
    (ht_not_vis : t ∉ visitStages (stageOutcome A) β)
    (ht_not_inj : ¬ StrictLeftOf (accPath A t) β) :
    StrictLeftOf β (accPath A t) := by
  have hlen_t : (accPath A t).length = t := length_accessiblePath _ t
  rcases eq_or_isPrefix_or_strictLeftOf β (accPath A t) with
      heq | ⟨hp, _⟩ | ⟨hp, _⟩ | hleft | hright
  · exact absurd (heq ▸ List.prefix_refl _) ht_not_vis
  · exact absurd hp ht_not_vis
  · have hle := hp.length_le
    omega
  · exact hleft
  · exact absurd hright ht_not_inj

/-- Multi-hop ping-pong survival across any two post-threshold visit stages `s₁ ≤ s₂` and equal
target identification `stageOutM A s₁ c₁ x = g x`. -/
theorem evaln_output_eq_of_visit {A : Set ℕ} {c₁ c₂ : Code} {g : ℕ → ℕ}
    (hc₁ : ∀ x, Code.eval ((mSet A).join A).oracle c₁ x = Part.some (g x))
    (hc₂ : ∀ x, Code.eval ((nSet A).join A).oracle c₂ x = Part.some (g x)) :
    let r := encodePair c₁ c₂
    let β := pathPrefix (lachlanTruePath A) (r + 1)
    ∃ s_safe : ℕ,
      (∀ x : ℕ, ∃ s ≥ s_safe, s ∈ visitStages (stageOutcome A) β ∧
        x ≤ assocGet (records (state A s)) β) ∧
      (∀ s ≥ s_safe, s ∈ visitStages (stageOutcome A) β →
        ∀ x ≤ assocGet (records (state A s)) β, stageOutM A s c₁ x = g x) := by
  intro r β
  obtain ⟨I_M, hIM_ge, hIM_const, hIM_min⟩ := exists_tail_const_limRState_m A r
  obtain ⟨I_N, hIN_ge, hIN_const, hIN_min⟩ := exists_tail_const_limRState_n A r
  let I_top := max I_M I_N
  have hItop_ge : max r (finalTInit A r) ≤ I_top := hIM_ge.trans (le_max_left _ _)
  have hItop_M_eq : limRState A r (finalMarkerM A I_top) = limRState A r (finalMarkerM A I_M) :=
    hIM_const I_top (le_max_left _ _)
  have hItop_N_eq : limRState A r (finalMarkerN A I_top) = limRState A r (finalMarkerN A I_N) :=
    hIN_const I_top (le_max_right _ _)
  have hItop_minM : ∀ k ≥ max r (finalTInit A r),
      limRState A r (finalMarkerM A I_top) ≤ limRState A r (finalMarkerM A k) := by
    intro k hk
    rw [hItop_M_eq]
    exact hIM_min k hk
  have hItop_minN : ∀ k ≥ max r (finalTInit A r),
      limRState A r (finalMarkerN A I_top) ≤ limRState A r (finalMarkerN A k) := by
    intro k hk
    rw [hItop_N_eq]
    exact hIN_min k hk
  have hq_true := lachlanTruePath_eq_encodeSigmas hc₁ hc₂ hItop_ge hItop_minM hItop_ge hItop_minN
  let s_safe := max (max (tInitStabStage A (r + 1)) (tInitStabStage A r))
    (max (stabStage A I_top)
      (max (rStateStab A r (finalMarkerM A I_top))
        (max (rStateStab A r (finalMarkerN A I_top)) (r + 1))))
  have hsafe_tr1 : tInitStabStage A (r + 1) ≤ s_safe :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hsafe_tr : tInitStabStage A r ≤ s_safe :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hsafe_st : stabStage A I_top ≤ s_safe :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hsafe_rM : rStateStab A r (finalMarkerM A I_top) ≤ s_safe :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hsafe_rN : rStateStab A r (finalMarkerN A I_top) ≤ s_safe :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hsafe_len : r + 1 ≤ s_safe :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hβ_ne : β ≠ [] := by
    dsimp only [β]
    rw [pathPrefix_succ]
    simp
  have hno_inj_β : ∀ t ≥ tInitStabStage A (r + 1), ¬ StrictLeftOf (accPath A t) β :=
    fun t ht ↦ (no_leftInjury_and_tInit_eq_of_le ht).1
  have hinf_β : (visitStages (stageOutcome A) β).Infinite :=
    (isTruePath_lachlanTruePath A).infinite_visitStages (r + 1)
  refine ⟨s_safe, fun x ↦ ?_, ?_⟩
  · obtain ⟨s, hs_ge, hs_vis, hx⟩ :=
      exists_visit_record_ge hβ_ne hno_inj_β hinf_β x s_safe hsafe_tr1
    exact ⟨s, hs_ge, hs_vis, hx⟩
  · -- Prove consecutive-visit and multi-hop equality using `I_top` on both `M` and `N`.
    have hconsec : ∀ s₁ s₂ x,
        s_safe ≤ s₁ → s₁ < s₂ →
        s₁ ∈ visitStages (stageOutcome A) β →
        s₂ ∈ visitStages (stageOutcome A) β →
        (∀ t, s₁ < t → t < s₂ → t ∉ visitStages (stageOutcome A) β) →
        x ≤ assocGet (records (state A s₁)) β →
        stageOutM A s₁ c₁ x = stageOutM A s₂ c₁ x := by
      intro s₁ s₂ x hs₁_ge hs₁₂ hs₁_vis hs₂_vis hno_mid hx
      let α := pathPrefix (lachlanTruePath A) r
      let σM_lim := limRState A r (finalMarkerM A I_top)
      let σN_lim := limRState A r (finalMarkerN A I_top)
      have hσM_lt : σM_lim < 2 ^ r := limRState_lt_two_pow A r _
      have hσN_lt : σN_lim < 2 ^ r := limRState_lt_two_pow A r _
      let q_lim := encodeSigmas r σM_lim σN_lim
      have hqlim_lt : q_lim < 2 ^ r * 2 ^ r := encodeSigmas_lt hσM_lt hσN_lt
      have hβ_split : β = α ++ [q_lim] := by
        dsimp only [β]
        rw [pathPrefix_succ, hq_true]
      have hlenα : α.length = r := length_pathPrefix _ _
      have hlenβ : β.length = r + 1 := length_pathPrefix _ _
      have hcert_at : ∀ s ≥ s_safe, s ∈ visitStages (stageOutcome A) β →
          certifiesBranch (aMask A s) (state A s) s α q_lim = true := by
        intro s _ hsv
        rw [hβ_split] at hsv
        obtain ⟨_, _, hgo⟩ := mem_visitStages_append_singleton_iff.mp hsv
        change outcome (aMask A s) (state A s) s α = q_lim at hgo
        rw [outcome_def] at hgo
        have hspec := firstTrue_spec (n := 2 ^ α.length * 2 ^ α.length)
          (p := certifiesBranch (aMask A s) (state A s) s α)
        rw [hgo] at hspec
        exact hspec (hlenα ▸ hqlim_lt)
      have hcert1 := certifiesBranch_spec (hcert_at s₁ hs₁_ge hs₁_vis)
      have hcert2 := certifiesBranch_spec (hcert_at s₂ (hs₁_ge.trans hs₁₂.le) hs₂_vis)
      have hx2 : x ≤ assocGet (records (state A s₂)) β :=
        hx.trans (assocGet_records_mono_of_no_leftInjury hβ_ne hno_inj_β
          (hsafe_tr1.trans hs₁_ge) hs₁₂.le)
      rw [← hβ_split] at hcert1 hcert2
      obtain ⟨_, _, _, _, hall1⟩ := hcert1
      obtain ⟨_, _, _, _, hall2⟩ := hcert2
      obtain ⟨d₁, d₂, hd₁, hd₂, hout1, hunif1M, hunif1N⟩ := hall1 x hx
      obtain ⟨d₁', d₂', hd₁', hd₂', hout2, _, _⟩ := hall2 x hx2
      rw [hlenα, reqCode1_encodePair] at hd₁ hd₁'
      rw [hlenα, reqCode2_encodePair] at hd₂ hd₂'
      rw [hlenα, decodeSigmaM_encodeSigmas hσM_lt hσN_lt] at hunif1M
      rw [hlenα, decodeSigmaN_encodeSigmas hσM_lt hσN_lt] at hunif1N
      have hi0_s1 : max r (tInit (pastPaths (state A s₁)) α) = max r (finalTInit A r) := by
        rw [(no_leftInjury_and_tInit_eq_of_le (hsafe_tr.trans hs₁_ge)).2]
      rw [hi0_s1] at hunif1M hunif1N
      have hs₁_st : stabStage A I_top ≤ s₁ := hsafe_st.trans hs₁_ge
      have hm0_s1 : marker (mBits (state A s₁)) (max r (finalTInit A r)) =
          finalMarkerM A (max r (finalTInit A r)) :=
        (marker_state_eq_final_of_le hs₁_st hItop_ge).1
      have hn0_s1 : marker (nBits (state A s₁)) (max r (finalTInit A r)) =
          finalMarkerN A (max r (finalTInit A r)) :=
        (marker_state_eq_final_of_le hs₁_st hItop_ge).2
      rw [hm0_s1] at hunif1M
      rw [hn0_s1] at hunif1N
      have hstep_s1 : mBits (state A (s₁ + 1)) = mBits (state A s₁) ∨
          nBits (state A (s₁ + 1)) = nBits (state A s₁) := by
        rw [state_succ, step_def]
        dsimp only
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
      have hout_s1 : stageOutM A s₁ c₁ x = d₁.output := by simp [stageOutM, hd₁]
      have hout_s2 : stageOutM A s₂ c₁ x = d₁'.output := by simp [stageOutM, hd₁']
      rw [hout_s1, hout_s2]
      rcases hstep_s1 with hm_stay | hn_stay
      · have hpres : ∀ t, s₁ + 1 ≤ t → t ≤ s₂ →
            ∀ q < d₁.use, (mBits (state A t)).testBit q = (mBits (state A s₁)).testBit q := by
          intro t ht1 ht2
          induction t, ht1 using Nat.le_induction with
          | base =>
            intro q _
            rw [hm_stay]
          | succ t ht1 ih =>
            have ht_lt_s2 : t < s₂ := Nat.lt_of_succ_le ht2
            have iht := ih ht_lt_s2.le
            intro q hq
            by_cases hchg : (mBits (state A (t + 1))).testBit q = (mBits (state A t)).testBit q
            · exact hchg.trans (iht q hq)
            · exfalso
              rw [state_succ, step_def] at hchg
              dsimp only at hchg
              rw [accPathOf_state_eq] at hchg
              let k := promoK A t
              have hk_def : findPromoK (aMask A t) (state A t) t (accPath A t) = k := rfl
              rw [hk_def] at hchg
              have hkt : k < t := by
                by_contra hnkt
                rw [ite_eq_right hnkt] at hchg
                exact hchg rfl
              have heM_le : findPromoE (aMask A t) (pastPaths (state A t)) (accPath A t)
                  (mBits (state A t)) t k ≤ k := by
                by_contra hneM
                rw [ite_eq_left hkt, ite_eq_right hneM] at hchg
                exact hchg rfl
              rw [ite_eq_left hkt, ite_eq_left heM_le] at hchg
              let eM := findPromoE (aMask A t) (pastPaths (state A t)) (accPath A t)
                (mBits (state A t)) t k
              change ¬ (dumpRange (mBits (state A t)) (marker (mBits (state A t)) k)
                (marker (mBits (state A t))
                  (findTargetJ (aMask A t) (mBits (state A t)) t k eM))).testBit q =
                    (mBits (state A t)).testBit q at hchg
              obtain ⟨_, hti_le_mk, _, hkj, _, hr_lt⟩ := promo_params_valid_m rfl heM_le
              let z := marker (mBits (state A t)) k
              have hz_le_q : z ≤ q := by
                by_contra hgt_zq
                dsimp only [z] at hgt_zq
                rw [testBit_dumpRange] at hchg
                exact hchg (by simp [hgt_zq])
              have hz_lt_use : z < d₁.use := lt_of_le_of_lt hz_le_q hq
              have huse_le_s1 : d₁.use ≤ s₁ := Code.evaln_use_le hd₁
              have ht_ge_safe : s_safe ≤ t := hs₁_ge.trans (Nat.le_of_succ_le ht1)
              have hk_gt_Itop : I_top < k := by
                by_contra hle
                exact not_actsAtMost_of_stabStage_le (hsafe_st.trans ht_ge_safe)
                  ⟨hkt, Nat.not_lt.mp hle⟩
              rcases le_or_gt r eM with hr_le_eM | heM_lt_r
              · have hleft_β : StrictLeftOf β (accPath A t) :=
                  strictLeftOf_between_visits hs₁_vis ht1 (hlenβ ▸ (hsafe_len.trans hs₁_ge))
                    (hno_mid t ht1 ht_lt_s2) (hno_inj_β t (hsafe_tr1.trans ht_ge_safe))
                have hleft_take : StrictLeftOf β ((accPath A t).take (eM + 1)) :=
                  strictLeftOf_take_right hleft_β (by omega)
                have hleft_acc : StrictLeftOf (accPath A s₁) ((accPath A t).take (eM + 1)) :=
                  hleft_take.of_isPrefix hs₁_vis (List.prefix_refl _)
                have hti_ge :
                    s₁ + 1 ≤ tInit (pastPaths (state A t)) ((accPath A t).take (eM + 1)) :=
                  tInit_ge_succ_of_strictLeftOf ht1 hleft_acc
                exact Nat.lt_irrefl s₁ ((Nat.lt_of_succ_le
                  (hti_ge.trans hti_le_mk)).trans (lt_of_lt_of_le hz_lt_use huse_le_s1))
              · have hz_out_t : (mBits (state A t)).testBit z = false := testBit_marker _ k
                have hz_out_s1 : (mBits (state A s₁)).testBit z = false :=
                  (iht z hz_lt_use).symm.trans hz_out_t
                have hmItop_t : marker (mBits (state A t)) I_top = finalMarkerM A I_top :=
                  (marker_state_eq_final_of_le (hsafe_st.trans ht_ge_safe) le_rfl).1
                have hz_gt_Itop : finalMarkerM A I_top < z := by
                  rw [← hmItop_t]
                  exact strictMono_marker _ hk_gt_Itop
                have hz_ge_I0 : finalMarkerM A (max r (finalTInit A r)) ≤ z :=
                  ((strictMono_finalMarkerM A).monotone hItop_ge).trans hz_gt_Itop.le
                have hsig_le_z : σM_lim ≤ rState (aMask A t) r t z :=
                  (hunif1M z hz_lt_use hz_out_s1 hz_ge_I0).trans
                    (rState_aMask_mono (Nat.le_of_succ_le ht1) r z)
                let jM := findTargetJ (aMask A t) (mBits (state A t)) t k eM
                let w := marker (mBits (state A t)) jM
                have hr_zw : rState (aMask A t) r t z < rState (aMask A t) r t w :=
                  rState_lt_of_le (Nat.succ_le_of_lt heM_lt_r) hr_lt
                have hw_out : (mBits (state A t)).testBit w = false := testBit_marker _ jM
                have hw_gt_Itop : finalMarkerM A I_top < w :=
                  hz_gt_Itop.trans (strictMono_marker _ hkj)
                have hw_ceil : rState (aMask A t) r t w ≤ σM_lim :=
                  rState_mBits_le_of_gt hItop_ge (hsafe_st.trans ht_ge_safe)
                    (hsafe_tr.trans ht_ge_safe) (hsafe_rM.trans ht_ge_safe) hw_out hw_gt_Itop
                omega
        have heqOn := eqOn_joinAnswers_aMask (A := A) (Code.evaln_use_le hd₁) hs₁₂.le
          fun q hq ↦ (hpres s₂ (Nat.succ_le_of_lt hs₁₂) le_rfl q hq).symm
        have hd₁_at_s2 := Code.evaln_eq_some_of_eqOn (Code.evaln_mono hs₁₂.le hd₁) heqOn
        have heq_d : d₁ = d₁' := Option.some.inj (hd₁_at_s2.symm.trans hd₁')
        rw [heq_d]
      · have hpres : ∀ t, s₁ + 1 ≤ t → t ≤ s₂ →
            ∀ q < d₂.use, (nBits (state A t)).testBit q = (nBits (state A s₁)).testBit q := by
          intro t ht1 ht2
          induction t, ht1 using Nat.le_induction with
          | base =>
            intro q _
            rw [hn_stay]
          | succ t ht1 ih =>
            have ht_lt_s2 : t < s₂ := Nat.lt_of_succ_le ht2
            have iht := ih ht_lt_s2.le
            intro q hq
            by_cases hchg : (nBits (state A (t + 1))).testBit q = (nBits (state A t)).testBit q
            · exact hchg.trans (iht q hq)
            · exfalso
              rw [state_succ, step_def] at hchg
              dsimp only at hchg
              rw [accPathOf_state_eq] at hchg
              let k := promoK A t
              have hk_def : findPromoK (aMask A t) (state A t) t (accPath A t) = k := rfl
              rw [hk_def] at hchg
              have hkt : k < t := by
                by_contra hnkt
                rw [ite_eq_right hnkt] at hchg
                exact hchg rfl
              have hk_pos : findPromoK (aMask A t) (state A t) t (accPath A t) < t := hkt
              have hneM : ¬ findPromoE (aMask A t) (pastPaths (state A t)) (accPath A t)
                  (mBits (state A t)) t k ≤ k := by
                intro heM_le
                rw [ite_eq_left hkt, ite_eq_left heM_le] at hchg
                exact hchg rfl
              rw [ite_eq_left hkt, ite_eq_right hneM] at hchg
              have hspecK := firstTrue_spec hk_pos
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hspecK
              have heN_le : findPromoE (aMask A t) (pastPaths (state A t)) (accPath A t)
                  (nBits (state A t)) t k ≤ k := hspecK.resolve_left hneM
              let eN := findPromoE (aMask A t) (pastPaths (state A t)) (accPath A t)
                (nBits (state A t)) t k
              change ¬ (dumpRange (nBits (state A t)) (marker (nBits (state A t)) k)
                (marker (nBits (state A t))
                  (findTargetJ (aMask A t) (nBits (state A t)) t k eN))).testBit q =
                    (nBits (state A t)).testBit q at hchg
              obtain ⟨_, hti_le_nk, _, hkj, _, hr_lt⟩ := promo_params_valid_n rfl heN_le
              let z := marker (nBits (state A t)) k
              have hz_le_q : z ≤ q := by
                by_contra hgt_zq
                dsimp only [z] at hgt_zq
                rw [testBit_dumpRange] at hchg
                exact hchg (by simp [hgt_zq])
              have hz_lt_use : z < d₂.use := lt_of_le_of_lt hz_le_q hq
              have huse_le_s1 : d₂.use ≤ s₁ := Code.evaln_use_le hd₂
              have ht_ge_safe : s_safe ≤ t := hs₁_ge.trans (Nat.le_of_succ_le ht1)
              have hk_gt_Itop : I_top < k := by
                by_contra hle
                exact not_actsAtMost_of_stabStage_le (hsafe_st.trans ht_ge_safe)
                  ⟨hkt, Nat.not_lt.mp hle⟩
              rcases le_or_gt r eN with hr_le_eN | heN_lt_r
              · have hleft_β : StrictLeftOf β (accPath A t) :=
                  strictLeftOf_between_visits hs₁_vis ht1 (hlenβ ▸ (hsafe_len.trans hs₁_ge))
                    (hno_mid t ht1 ht_lt_s2) (hno_inj_β t (hsafe_tr1.trans ht_ge_safe))
                have hleft_take : StrictLeftOf β ((accPath A t).take (eN + 1)) :=
                  strictLeftOf_take_right hleft_β (by omega)
                have hleft_acc : StrictLeftOf (accPath A s₁) ((accPath A t).take (eN + 1)) :=
                  hleft_take.of_isPrefix hs₁_vis (List.prefix_refl _)
                have hti_ge :
                    s₁ + 1 ≤ tInit (pastPaths (state A t)) ((accPath A t).take (eN + 1)) :=
                  tInit_ge_succ_of_strictLeftOf ht1 hleft_acc
                exact Nat.lt_irrefl s₁ ((Nat.lt_of_succ_le
                  (hti_ge.trans hti_le_nk)).trans (lt_of_lt_of_le hz_lt_use huse_le_s1))
              · have hz_out_t : (nBits (state A t)).testBit z = false := testBit_marker _ k
                have hz_out_s1 : (nBits (state A s₁)).testBit z = false :=
                  (iht z hz_lt_use).symm.trans hz_out_t
                have hnItop_t : marker (nBits (state A t)) I_top = finalMarkerN A I_top :=
                  (marker_state_eq_final_of_le (hsafe_st.trans ht_ge_safe) le_rfl).2
                have hz_gt_Itop : finalMarkerN A I_top < z := by
                  rw [← hnItop_t]
                  exact strictMono_marker _ hk_gt_Itop
                have hz_ge_I0 : finalMarkerN A (max r (finalTInit A r)) ≤ z :=
                  ((strictMono_finalMarkerN A).monotone hItop_ge).trans hz_gt_Itop.le
                have hsig_le_z : σN_lim ≤ rState (aMask A t) r t z :=
                  (hunif1N z hz_lt_use hz_out_s1 hz_ge_I0).trans
                    (rState_aMask_mono (Nat.le_of_succ_le ht1) r z)
                let jN := findTargetJ (aMask A t) (nBits (state A t)) t k eN
                let w := marker (nBits (state A t)) jN
                have hr_zw : rState (aMask A t) r t z < rState (aMask A t) r t w :=
                  rState_lt_of_le (Nat.succ_le_of_lt heN_lt_r) hr_lt
                have hw_out : (nBits (state A t)).testBit w = false := testBit_marker _ jN
                have hw_gt_Itop : finalMarkerN A I_top < w :=
                  hz_gt_Itop.trans (strictMono_marker _ hkj)
                have hw_ceil : rState (aMask A t) r t w ≤ σN_lim :=
                  rState_nBits_le_of_gt hItop_ge (hsafe_st.trans ht_ge_safe)
                    (hsafe_tr.trans ht_ge_safe) (hsafe_rN.trans ht_ge_safe) hw_out hw_gt_Itop
                omega
        have heqOn := eqOn_joinAnswers_aMask (A := A) (Code.evaln_use_le hd₂) hs₁₂.le
          fun q hq ↦ (hpres s₂ (Nat.succ_le_of_lt hs₁₂) le_rfl q hq).symm
        have hd₂_at_s2 := Code.evaln_eq_some_of_eqOn (Code.evaln_mono hs₁₂.le hd₂) heqOn
        have heq_d : d₂ = d₂' := Option.some.inj (hd₂_at_s2.symm.trans hd₂')
        rw [hout1, heq_d, ← hout2]
    have hmulti : ∀ gap s₁ s₂ x, s₂ - s₁ ≤ gap →
        s_safe ≤ s₁ → s₁ ≤ s₂ →
        s₁ ∈ visitStages (stageOutcome A) β →
        s₂ ∈ visitStages (stageOutcome A) β →
        x ≤ assocGet (records (state A s₁)) β →
        stageOutM A s₁ c₁ x = stageOutM A s₂ c₁ x := by
      intro gap
      induction gap with
      | zero =>
        intro s₁ s₂ x hgap _ hs₁₂ _ _ _
        have heq_s : s₁ = s₂ := by omega
        rw [heq_s]
      | succ gap ih =>
        intro s₁ s₂ x hgap hs₁_ge hs₁₂ hs₁_vis hs₂_vis hx
        rcases eq_or_lt_of_le hs₁₂ with rfl | hlt
        · rfl
        · classical
          have hex_next : ∃ u, u ∈ visitStages (stageOutcome A) β ∧ s₁ < u :=
            ⟨s₂, hs₂_vis, hlt⟩
          let s_mid := Nat.find hex_next
          obtain ⟨hmid_vis, hs₁_lt_mid⟩ := Nat.find_spec hex_next
          have hmid_le_s2 : s_mid ≤ s₂ := Nat.find_min' hex_next ⟨hs₂_vis, hlt⟩
          have hno_between : ∀ t, s₁ < t → t < s_mid → t ∉ visitStages (stageOutcome A) β :=
            fun t ht1 ht2 htv ↦ Nat.find_min hex_next ht2 ⟨htv, ht1⟩
          have hstep1 := hconsec s₁ s_mid x hs₁_ge hs₁_lt_mid hs₁_vis hmid_vis hno_between hx
          have hx_mid : x ≤ assocGet (records (state A s_mid)) β :=
            hx.trans (assocGet_records_mono_of_no_leftInjury hβ_ne hno_inj_β
              (hsafe_tr1.trans hs₁_ge) hs₁_lt_mid.le)
          have hstep2 := ih s_mid s₂ x (by omega) (hs₁_ge.trans hs₁_lt_mid.le)
            hmid_le_s2 hmid_vis hs₂_vis hx_mid
          exact hstep1.trans hstep2
    intro s hs_ge hs_vis x hx
    have hmem_true : g x ∈ Code.eval ((mSet A).join A).oracle c₁ x := by
      rw [hc₁ x]
      exact Part.mem_some_iff.mpr rfl
    obtain ⟨k_t, d_t, hd_t, hd_out⟩ := (Code.mem_eval_iff_exists_evaln
      (σ := Code.setAnswers ((mSet A).join A))
      (fun z y ↦ by simp [Code.setAnswers_apply, Set.oracle_apply, eq_comm])).mp hmem_true
    obtain ⟨s₂, hs₂_vis, hs₂_gt⟩ :=
      hinf_β.exists_gt (max s (max k_t (stabStage A d_t.use)))
    have hs_le_s2 : s ≤ s₂ := (le_max_left _ _).trans hs₂_gt.le
    have hkt_le_s2 : k_t ≤ s₂ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hs₂_gt.le
    have hst_le_s2 : stabStage A d_t.use ≤ s₂ :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hs₂_gt.le
    have hd_at_s2 : Code.evaln (joinAnswers (mBits (state A s₂)) (aMask A s₂)) s₂ c₁ x =
        some d_t := by
      have hmono := Code.evaln_mono hkt_le_s2 hd_t
      refine Code.evaln_eq_some_of_eqOn hmono fun z hz ↦ ?_
      have hzu : z < d_t.use := Set.mem_Iio.mp hz
      have hdiv_le : z / 2 ≤ finalMarkerM A d_t.use :=
        ((lt_of_le_of_lt (Nat.div_le_self z 2) hzu).le).trans (le_finalMarkerM A d_t.use)
      have hdiv_lt_s2 : z / 2 < s₂ :=
        (lt_of_le_of_lt (Nat.div_le_self z 2) hzu).trans_le
          ((Code.evaln_use_le hd_t).trans hkt_le_s2)
      have hbitM := (testBit_eq_decide_mem_of_stabStage_le hst_le_s2).1 (z / 2) hdiv_le
      rw [Code.setAnswers_apply, joinAnswers_apply, Option.some.injEq]
      rcases Nat.mod_two_eq_zero_or_one z with hm0 | hm1
      · rw [ite_eq_left hm0]
        by_cases hmem : z / 2 ∈ mSet A
        · have htb : (mBits (state A s₂)).testBit (z / 2) = true := hbitM.mpr hmem
          have hj : z ∈ (mSet A).join A := Set.mem_join.mpr (Or.inl ⟨hm0, hmem⟩)
          simp [htb, hj]
        · have hnottb : ¬ (mBits (state A s₂)).testBit (z / 2) = true := mt hbitM.mp hmem
          have hj : z ∉ (mSet A).join A := by
            rw [Set.mem_join]
            rintro (⟨_, hin⟩ | ⟨hm1, _⟩)
            · exact hmem hin
            · omega
          simp [hnottb, hj]
      · have hne0 : z % 2 ≠ 0 := by omega
        rw [ite_eq_right hne0, indicator_eq_of_lt_aMask hdiv_lt_s2]
        by_cases hmem : z / 2 ∈ A
        · have hj : z ∈ (mSet A).join A := Set.mem_join.mpr (Or.inr ⟨hm1, hmem⟩)
          simp [hmem, hj]
        · have hj : z ∉ (mSet A).join A := by
            rw [Set.mem_join]
            rintro (⟨hm0, _⟩ | ⟨_, hin⟩)
            · omega
            · exact hmem hin
          simp [hmem, hj]
    have hmul := hmulti (s₂ - s) s s₂ x le_rfl hs_ge hs_le_s2 hs_vis hs₂_vis hx
    rw [hmul, stageOutM, hd_at_s2]
    exact hd_out

private theorem computableIn_find_nat {G : Set (ℕ →. ℕ)}
    {b : ℕ × ℕ → Bool} (hb : ComputableIn G b) (hex : ∀ x : ℕ, ∃ s : ℕ, b (x, s) = true) :
    ComputableIn G (fun x : ℕ ↦ Nat.find (hex x)) := by
  classical
  have hnot : ComputableIn G (fun p : ℕ × ℕ ↦ !b p) := Primrec.not.computableIn.comp hb
  refine (Nat.RecursiveIn.rfind hnot).of_eq fun x ↦ ?_
  simp only [decode_prod_val, Nat.unpair_pair, decode_nat, Option.map_some, Option.bind_some,
    Part.map_some, Part.map_eq_map, Part.coe_some, Part.bind_some, encode_nat]
  have hrfind : (Nat.rfind fun n ↦ Part.some (decide (encode (!b (x, n)) = 0))) =
      Nat.rfind fun n ↦ Part.some (b (x, n)) := by
    congr 1
    funext n
    cases b (x, n)
    · rfl
    · rfl
  rw [hrfind, Part.eq_some_iff]
  exact Nat.mem_rfind.2 ⟨by simp [Nat.find_spec (hex x)],
    fun hn ↦ by simp [Bool.eq_false_iff.2 (Nat.find_min (hex x) hn)]⟩

private theorem isPrefix_iff_take_eq {β δ : List ℕ} :
    β <+: δ ↔ β.length ≤ δ.length ∧ δ.take β.length = β := by
  constructor
  · rintro ⟨ξ, rfl⟩
    exact ⟨by simp, List.take_left⟩
  · rintro ⟨hlen, htake⟩
    rw [← htake]
    exact List.take_prefix _ δ

/-- Any total function `g : ℕ → ℕ` computed both from `mSet A ⊕ A` and from `nSet A ⊕ A` is
computable in `{A.oracle}`. -/
theorem computableIn_of_eval_join_eq {A : Set ℕ} {c₁ c₂ : Code} {g : ℕ → ℕ}
    (hc₁ : ∀ x, Code.eval ((mSet A).join A).oracle c₁ x = Part.some (g x))
    (hc₂ : ∀ x, Code.eval ((nSet A).join A).oracle c₂ x = Part.some (g x)) :
    ComputableIn {A.oracle} g := by
  obtain ⟨s_safe, hex_vis, hout_eq⟩ := evaln_output_eq_of_visit hc₁ hc₂
  obtain ⟨β, hβ_def⟩ : ∃ β : List ℕ,
      β = pathPrefix (lachlanTruePath A) (encodePair c₁ c₂ + 1) := ⟨_, rfl⟩
  rw [← hβ_def] at hex_vis hout_eq
  let b : ℕ × ℕ → Bool := fun p ↦
    let x := p.1
    let s := p.2
    let δ := accPathOf (aMask A s) (state A s) s
    decide (s_safe ≤ s) &&
      (decide (β.length ≤ δ.length) && decide (δ.take β.length = β)) &&
      decide (x ≤ assocGet (records (state A s)) β)
  have hb_iff : ∀ x s : ℕ, b (x, s) = true ↔
      s_safe ≤ s ∧ s ∈ visitStages (stageOutcome A) β ∧
        x ≤ assocGet (records (state A s)) β := by
    intro x s
    dsimp only [b]
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    rw [accPathOf_state_eq, accPath_def, mem_visitStages_iff, isPrefix_iff_take_eq, and_assoc]
  have hex_b : ∀ x : ℕ, ∃ s : ℕ, b (x, s) = true := by
    intro x
    obtain ⟨s, hs_ge, hs_vis, hx⟩ := hex_vis x
    exact ⟨s, (hb_iff x s).mpr ⟨hs_ge, hs_vis, hx⟩⟩
  have hb_comp : ComputableIn {A.oracle} b := by
    have ha : ComputableIn {A.oracle} (fun p : ℕ × ℕ ↦ aMask A p.2) :=
      (computableIn_aMask A).comp ComputableIn.snd
    have hst : ComputableIn {A.oracle} (fun p : ℕ × ℕ ↦ state A p.2) :=
      (computableIn_state A).comp ComputableIn.snd
    have hp_prim : Primrec fun q : (ℕ × ℕ) × (ℕ × MachineState) ↦
        let x := q.1.1
        let s := q.1.2
        let δ := accPathOf q.2.1 q.2.2 s
        decide (s_safe ≤ s) &&
          (decide (β.length ≤ δ.length) && decide (δ.take β.length = β)) &&
          decide (x ≤ assocGet (records q.2.2) β) := by
      let Q := (ℕ × ℕ) × (ℕ × MachineState)
      have hx : Primrec fun q : Q ↦ q.1.1 := Primrec.fst.comp Primrec.fst
      have hs : Primrec fun q : Q ↦ q.1.2 := Primrec.snd.comp Primrec.fst
      have ha' : Primrec fun q : Q ↦ q.2.1 := Primrec.fst.comp Primrec.snd
      have hst' : Primrec fun q : Q ↦ q.2.2 := Primrec.snd.comp Primrec.snd
      have hrecs := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hst'))
      have hδ := primrec_accPathOf.comp (ha'.pair (hst'.pair hs))
      have hc1 := (Primrec.nat_le.comp (Primrec.const s_safe) hs).decide
      have hc2 :=
        (Primrec.nat_le.comp (Primrec.const β.length) (Primrec.list_length.comp hδ)).decide
      have hc3 := (Primrec.eq.comp (Primrec.list_take.comp (Primrec.const β.length) hδ)
        (Primrec.const β)).decide
      have hc4 := (Primrec.nat_le.comp hx (primrec₂_assocGet.comp hrecs (Primrec.const β))).decide
      exact ((Primrec.dom_bool₂ (· && ·)).comp
        ((Primrec.dom_bool₂ (· && ·)).comp hc1 ((Primrec.dom_bool₂ (· && ·)).comp hc2 hc3)) hc4
        ).of_eq fun _ ↦ rfl
    exact RecursiveIn.of_eq
      (hp_prim.computableIn.comp (ComputableIn.id.pair (ha.pair hst))) fun _ ↦ rfl
  have hfind_ex : ∃ f : ℕ → ℕ, ComputableIn {A.oracle} f ∧ ∀ x, b (x, f x) = true :=
    ⟨fun x ↦ Nat.find (hex_b x), computableIn_find_nat hb_comp hex_b,
      fun x ↦ Nat.find_spec (hex_b x)⟩
  obtain ⟨f, hf_comp, hf_spec⟩ := hfind_ex
  have hout_prim : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦
      ((Code.evaln (joinAnswers p.1 p.2.1) p.2.2.1 c₁ p.2.2.2).map Code.Halt.output).getD 0 := by
    let P := ℕ × ℕ × ℕ × ℕ
    have hm : Primrec fun p : P ↦ p.1 := Primrec.fst
    have ha : Primrec fun p : P ↦ p.2.1 := Primrec.fst.comp Primrec.snd
    have hs : Primrec fun p : P ↦ p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hx : Primrec fun p : P ↦ p.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hev := (Code.primrec_evaln primrec_joinAnswers).comp
      ((hm.pair ha).pair (hs.pair ((Primrec.const c₁).pair hx)))
    refine (Primrec.option_casesOn hev (Primrec.const 0)
      (Code.Halt.primrec_output.comp Primrec.snd).to₂).of_eq fun p ↦ ?_
    cases Code.evaln (joinAnswers p.1 p.2.1) p.2.2.1 c₁ p.2.2.2
    · rfl
    · rfl
  have hm_f : ComputableIn {A.oracle} (fun x : ℕ ↦ mBits (state A (f x))) :=
    Primrec.fst.computableIn.comp ((computableIn_state A).comp hf_comp)
  have ha_f : ComputableIn {A.oracle} (fun x : ℕ ↦ aMask A (f x)) :=
    (computableIn_aMask A).comp hf_comp
  have harg : ComputableIn {A.oracle}
      (fun x : ℕ ↦ (mBits (state A (f x)), aMask A (f x), f x, x)) :=
    hm_f.pair (ha_f.pair (hf_comp.pair ComputableIn.id))
  refine RecursiveIn.of_eq (hout_prim.computableIn.comp harg) fun x ↦ ?_
  obtain ⟨hs_ge, hs_vis, hx_le⟩ := (hb_iff x (f x)).mp (hf_spec x)
  exact congrArg Part.some (hout_eq (f x) hs_ge hs_vis x hx_le)

/-- If a set `X : Set ℕ` is Turing reducible to both `mSet A ⊕ A` and `nSet A ⊕ A`, then `X` is
Turing reducible to `A`. -/
theorem turingReducible_of_join_mSet_nSet {A X : Set ℕ}
    (hM : X.oracle ≤ᵀ ((mSet A).join A).oracle)
    (hN : X.oracle ≤ᵀ ((nSet A).join A).oracle) :
    X.oracle ≤ᵀ A.oracle := by
  obtain ⟨c₁, hc₁⟩ := Code.turingReducible_iff_exists_code.mp hM
  obtain ⟨c₂, hc₂⟩ := Code.turingReducible_iff_exists_code.mp hN
  have hc₁' : ∀ x, Code.eval ((mSet A).join A).oracle c₁ x = Part.some (X.indicator 1 x) :=
    fun x ↦ (congrFun hc₁ x).trans (X.oracle_apply x)
  have hc₂' : ∀ x, Code.eval ((nSet A).join A).oracle c₂ x = Part.some (X.indicator 1 x) :=
    fun x ↦ (congrFun hc₂ x).trans (X.oracle_apply x)
  exact (X.turingReducible_iff_computableIn_indicator A.oracle).mpr
    (computableIn_of_eval_join_eq hc₁' hc₂')

/-- Explicit witness theorem for Lachlan's relativized Maximal Minimal-Pair Theorem (1966,
Theorem 2): `mSet A` and `nSet A` are `A`-maximal, non-`A`-computable, and interpolate all common
set lower bounds down to `A`. -/
theorem exists_isMaximalIn_minimalPair_witness (A : Set ℕ) :
    ∃ M N : Set ℕ, M.IsMaximalIn A ∧ N.IsMaximalIn A ∧
      ¬ (M.oracle ≤ᵀ A.oracle) ∧ ¬ (N.oracle ≤ᵀ A.oracle) ∧
      ∀ X : Set ℕ, X.oracle ≤ᵀ (M.join A).oracle → X.oracle ≤ᵀ (N.join A).oracle →
        X.oracle ≤ᵀ A.oracle :=
  ⟨mSet A, nSet A, isMaximalIn_mSet A, isMaximalIn_nSet A,
    (isMaximalIn_mSet A).not_turingReducible,
    (isMaximalIn_nSet A).not_turingReducible,
    fun _ ↦ turingReducible_of_join_mSet_nSet⟩

end TuringDegree.LachlanYates
