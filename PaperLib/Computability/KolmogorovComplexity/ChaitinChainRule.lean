module

public import PaperLib.Computability.KolmogorovComplexity.LevinCoding

import PaperLib.Computability.AlgorithmicRandomness.KraftChaitin

/-!
# Chaitin's Prefix-Free Chain Rule

This module formalizes Chaitin's chain rule for prefix-free Kolmogorov complexity
`Computability.prefixComplexity` on `List Bool` using `Computability.chaitinComplexityCond` and
the pair-marginal form of Levin's coding theorem from
`PaperLib.Computability.KolmogorovComplexity.LevinCoding`:

- Pair prefix-free complexity `Computability.prefixComplexityPair` ($K(x, y)$), projection bounds,
  and swap symmetry (`Computability.asymptoticEq_prefixComplexityPair_swap`).
- **Chaitin's Prefix-Free Chain Rule** (`Computability.abs_prefixComplexityPair_sub_add_le_chaitin`,
  `Computability.asymptoticEq_prefixComplexityPair_add_chaitin`).
- Logarithmic comparison between $K(y \mid x^*)$ and $K(y \mid x)$
  (`Computability.abs_prefixComplexityCond_sub_chaitin_le_log2`) and the two-sided logarithmic
  chain rule (`Computability.abs_prefixComplexityPair_sub_add_le_log2`).

## Main declarations

- `Computability.prefixComplexityPair`,
  `Computability.prefixComplexity_le_prefixComplexityPair_left`,
  `Computability.prefixComplexity_le_prefixComplexityPair_right`,
  `Computability.asymptoticEq_prefixComplexityPair_swap`: pair prefix-free complexity and symmetry.
- `Computability.prefixComplexityPair_le_add_chaitinComplexityCond`,
  `Computability.add_chaitinComplexityCond_le_prefixComplexityPair`,
  `Computability.chaitinComplexityCond_le_prefixComplexityPair_sub`,
  `Computability.abs_prefixComplexityPair_sub_add_le_chaitin`,
  `Computability.asymptoticEq_prefixComplexityPair_add_chaitin`: Chaitin's prefix-free chain
  rule.
- `Computability.exists_chaitinComplexityCond_le_prefixComplexityCond`,
  `Computability.exists_prefixComplexityCond_le_chaitinComplexityCond`,
  `Computability.abs_prefixComplexityCond_sub_chaitin_le_log2`,
  `Computability.prefixComplexityPair_le_add_prefixComplexityCond`,
  `Computability.abs_prefixComplexityPair_sub_add_le_log2`: logarithmic comparison and logarithmic
  prefix-free chain rule.
-/

@[expose] public section

namespace Computability

open Encodable Denumerable Computable InformationTheory
open scoped ENNReal KolmogorovComplexity

section ChaitinChainRule

/-- Pair prefix-free Kolmogorov complexity $K(x, y) := K(\langle x, y \rangle_{\mathrm{sd}})$ of
two binary words `(x, y)` encoded via `Computability.pairStrings`. -/
noncomputable def prefixComplexityPair (x y : List Bool) : ℕ :=
  prefixComplexity (pairStrings x y)

/-- Definitional characterization of `Computability.prefixComplexityPair`. -/
lemma prefixComplexityPair_def (x y : List Bool) :
    prefixComplexityPair x y = prefixComplexity (pairStrings x y) := rfl

/-- Unconditional prefix-free complexity of the first component is bounded above by pair complexity
up to a uniform additive constant: `∃ c, ∀ x y, K(x) ≤ K(x, y) + c`. -/
theorem prefixComplexity_le_prefixComplexityPair_left :
    ∃ c : ℕ, ∀ x y : List Bool, prefixComplexity x ≤ prefixComplexityPair x y + c := by
  have hf : Computable (fun u : List Bool ↦ ((unpairStrings u).getD ([], [])).1) :=
    (Primrec.fst.comp
      (Primrec.option_getD.comp primrec_unpairStrings (Primrec.const ([], [])))).to_comp
  obtain ⟨c, hc⟩ := prefixComplexity_map_le hf
  exact ⟨c, fun x y ↦ by simpa [prefixComplexityPair_def] using hc (pairStrings x y)⟩

/-- Unconditional prefix-free complexity of the second component is bounded above by pair
complexity up to a uniform additive constant: `∃ c, ∀ x y, K(y) ≤ K(x, y) + c`. -/
theorem prefixComplexity_le_prefixComplexityPair_right :
    ∃ c : ℕ, ∀ x y : List Bool, prefixComplexity y ≤ prefixComplexityPair x y + c := by
  have hf : Computable (fun u : List Bool ↦ ((unpairStrings u).getD ([], [])).2) :=
    (Primrec.snd.comp
      (Primrec.option_getD.comp primrec_unpairStrings (Primrec.const ([], [])))).to_comp
  obtain ⟨c, hc⟩ := prefixComplexity_map_le hf
  exact ⟨c, fun x y ↦ by simpa [prefixComplexityPair_def] using hc (pairStrings x y)⟩

/-- Prefix-free pair complexity is symmetric up to a uniform additive constant:
`∃ c, ∀ x y, K(x, y) ≤ K(y, x) + c`. -/
theorem prefixComplexityPair_comm_le :
    ∃ c : ℕ, ∀ x y : List Bool, prefixComplexityPair x y ≤ prefixComplexityPair y x + c := by
  have hunp := Primrec.option_getD.comp primrec_unpairStrings (Primrec.const ([], []))
  have hf : Computable (fun u : List Bool ↦
      pairStrings ((unpairStrings u).getD ([], [])).2 ((unpairStrings u).getD ([], [])).1) :=
    (primrec_pairStrings.comp ((Primrec.snd.comp hunp).pair (Primrec.fst.comp hunp))).to_comp
  obtain ⟨c, hc⟩ := prefixComplexity_map_le hf
  exact ⟨c, fun x y ↦ by simpa [prefixComplexityPair_def] using hc (pairStrings y x)⟩

/-- Prefix-free pair complexity is asymptotically symmetric (`=⁺`) on `List Bool × List Bool`. -/
theorem asymptoticEq_prefixComplexityPair_swap :
    (fun xy : List Bool × List Bool ↦ prefixComplexityPair xy.1 xy.2) =⁺
      (fun xy : List Bool × List Bool ↦ prefixComplexityPair xy.2 xy.1) := by
  obtain ⟨c, hc⟩ := prefixComplexityPair_comm_le
  exact asymptoticEq_iff.mpr
    ⟨asymptoticLe_iff.mpr ⟨c, fun ⟨x, y⟩ ↦ hc x y⟩,
      asymptoticLe_iff.mpr ⟨c, fun ⟨x, y⟩ ↦ hc y x⟩⟩

private noncomputable def chainPairStage (w : List Bool) (s : ℕ) : Option (List Bool) :=
  seqPrefixCombine (fun xy ↦ pairStrings xy.1 xy.2) (stageProg s.unpair.1) (stageProg s.unpair.2)
    w (evalPrefixStage univPrefixCode (stageProg s.unpair.1) [] s.unpair.1)
    (evalPrefixStage univPrefixCode (stageProg s.unpair.2) (stageProg s.unpair.1) s.unpair.2)

private lemma primrec_chainPairStage :
    Primrec (fun ws : (List Bool × List Bool) × ℕ ↦ chainPairStage ws.1.1 ws.2) := by
  have hunp := Primrec.unpair.comp (Primrec.snd (α := List Bool × List Bool) (β := ℕ))
  have h1 := Primrec.fst.comp hunp
  have h2 := Primrec.snd.comp hunp
  have hq₁ := primrec_stageProg.comp h1
  have hq₂ := primrec_stageProg.comp h2
  have ho₁ := (primrec_evalPrefixStage_stageProg univPrefixCode).comp
    ((Primrec.const ([] : List Bool)).pair h1)
  have ho₂ := (primrec_evalPrefixStage_stageProg univPrefixCode).comp (hq₁.pair h2)
  have hw := Primrec.fst.comp (Primrec.fst (α := List Bool × List Bool) (β := ℕ))
  have hcomb := (primrec_seqPrefixCombine primrec_pairStrings).comp
    (((hq₁.pair hq₂).pair hw).pair (ho₁.pair ho₂))
  exact hcomb.of_eq fun _ ↦ by dsimp only [chainPairStage]

private noncomputable def chainPairMachine (w _ : List Bool) : Part (List Bool) :=
  Nat.rfindOpt (chainPairStage w)

private lemma mem_chainPairStage_decomp {w z : List Bool} {s : ℕ}
    (h : z ∈ chainPairStage w s) :
    ∃ q₁ q₂ x y : List Bool, w = q₁ ++ q₂ ∧
      x ∈ evalPrefixCode univPrefixCode q₁ [] ∧ y ∈ evalPrefixCode univPrefixCode q₂ q₁ ∧
      z = pairStrings x y := by
  simp only [chainPairStage, seqPrefixCombine_def, Option.mem_def] at h
  split_ifs at h with hcond
  rcases Option.isSome_iff_exists.mp hcond.2.1 with ⟨x, hx⟩
  rcases Option.isSome_iff_exists.mp hcond.2.2 with ⟨y, hy⟩
  simp only [hx, hy, Option.getD_some, Option.some.injEq] at h
  exact ⟨stageProg s.unpair.1, stageProg s.unpair.2, x, y, hcond.1.symm,
    mem_evalPrefixCode_iff.mpr ⟨s.unpair.1, hx⟩,
    mem_evalPrefixCode_iff.mpr ⟨s.unpair.2, hy⟩, h.symm⟩

private lemma isPrefixFreeMachine_chainPairMachine : IsPrefixFreeMachine chainPairMachine := by
  refine isPrefixFreeMachine_iff.mpr
    ⟨isPlainMachine_iff.mpr (Partrec.rfindOpt primrec_chainPairStage.to_comp.to₂),
      fun _ w₁ hw₁ w₂ hw₂ hpref ↦ ?_⟩
  rcases Part.dom_iff_mem.mp hw₁ with ⟨z₁, hz₁⟩
  rcases Part.dom_iff_mem.mp hw₂ with ⟨z₂, hz₂⟩
  rcases Nat.rfindOpt_spec hz₁ with ⟨s₁, hs₁⟩
  rcases Nat.rfindOpt_spec hz₂ with ⟨s₂, hs₂⟩
  obtain ⟨q₁, r₁, x₁, y₁, rfl, hx₁, hy₁, -⟩ := mem_chainPairStage_decomp hs₁
  obtain ⟨q₂, r₂, x₂, y₂, rfl, hx₂, hy₂, -⟩ := mem_chainPairStage_decomp hs₂
  obtain rfl : q₁ = q₂ := eq_left_of_append_prefix_dom_evalPrefixCode hx₁.fst hx₂.fst hpref
  exact congrArg (q₁ ++ ·) (isPrefixFree_dom_evalPrefixCode univPrefixCode q₁ r₁ hy₁.fst r₂ hy₂.fst
    ((List.prefix_append_right_inj q₁).mp hpref))

private lemma mem_chainPairMachine_of_mem {q₁ q₂ x y : List Bool}
    (hx : x ∈ evalPrefixCode univPrefixCode q₁ [])
    (hy : y ∈ evalPrefixCode univPrefixCode q₂ q₁) :
    pairStrings x y ∈ chainPairMachine (q₁ ++ q₂) [] := by
  rcases mem_evalPrefixCode_iff.mp hx with ⟨s₁, hs₁⟩
  rcases mem_evalPrefixCode_iff.mp hy with ⟨s₂, hs₂⟩
  have hq₁ := stageProg_eq_of_mem_evalPrefixStage hs₁
  have hq₂ := stageProg_eq_of_mem_evalPrefixStage hs₂
  have hs : pairStrings x y ∈ chainPairStage (q₁ ++ q₂) (Nat.pair s₁ s₂) := by
    simp only [chainPairStage, Nat.unpair_pair, hq₁, hq₂, Option.mem_def]
    rw [Option.mem_def] at hs₁ hs₂; simp [hs₁, hs₂]
  have hdom : (chainPairMachine (q₁ ++ q₂) []).Dom :=
    Nat.rfindOpt_dom.mpr ⟨Nat.pair s₁ s₂, pairStrings x y, hs⟩
  obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  obtain ⟨q₁', q₂', x', y', hw', hx', hy', hz'⟩ := mem_chainPairStage_decomp hs'
  have hpref : q₁ ++ q₂ <+: q₁' ++ q₂' := by rw [hw']
  obtain rfl : q₁ = q₁' := eq_left_of_append_prefix_dom_evalPrefixCode hx.fst hx'.fst hpref
  obtain rfl : q₂ = q₂' := isPrefixFree_dom_evalPrefixCode univPrefixCode q₁ q₂ hy.fst q₂' hy'.fst
    ((List.prefix_append_right_inj q₁).mp hpref)
  obtain rfl : x = x' := Part.mem_unique hx hx'
  obtain rfl : y = y' := Part.mem_unique hy hy'
  exact hz' ▸ Part.get_mem hdom

/-- Upper bound in Chaitin's prefix-free chain rule: there exists `c : ℕ` such that
$K(x, y) \le K(x) + K(y \mid x^*) + c$ for all binary words `x y : List Bool`. -/
theorem prefixComplexityPair_le_add_chaitinComplexityCond :
    ∃ c : ℕ, ∀ x y : List Bool,
      prefixComplexityPair x y ≤ prefixComplexity x + chaitinComplexityCond y x + c := by
  obtain ⟨c, hc⟩ := prefixComplexity_le_of_isPrefixFreeMachine isPrefixFreeMachine_chainPairMachine
  refine ⟨c, fun x y ↦ ?_⟩
  let q₁ := canonMinPrefixProg x
  obtain ⟨q₂, hq₂_len, hq₂_mem⟩ := exists_prog_prefixComplexityCond y q₁
  have hx : x ∈ evalPrefixCode univPrefixCode q₁ [] := by
    rw [evalPrefixCode_univPrefixCode]; exact mem_univPrefixMachine_canonMinPrefixProg x
  have hy : y ∈ evalPrefixCode univPrefixCode q₂ q₁ := by
    rw [evalPrefixCode_univPrefixCode]; exact hq₂_mem
  have hle := hc (q₁ ++ q₂) (pairStrings x y) (mem_chainPairMachine_of_mem hx hy)
  rw [List.length_append, length_canonMinPrefixProg, hq₂_len, ← chaitinComplexityCond_def,
    ← prefixComplexityPair_def] at hle
  exact hle

private noncomputable def chainCand (C k : ℕ) (x : List Bool) (s : ℕ) :
    Option ((List Bool × List Bool) × ℕ) :=
  ((evalPrefixStage univPrefixCode (stageProg s) [] s).bind unpairStrings).bind fun xy ↦
    if xy.1 = x then some ((stageProg s, xy.2), (stageProg s).length + C - k) else none

private lemma primrec_chainCand (C : ℕ) :
    Primrec (fun kxs : (ℕ × List Bool) × ℕ ↦ chainCand C kxs.1.1 kxs.1.2 kxs.2) := by
  have hev := (primrec_evalPrefixStage_stageProg univPrefixCode).comp
    ((Primrec.const ([] : List Bool)).pair (Primrec.snd (α := ℕ × List Bool) (β := ℕ)))
  have hunp := Primrec.option_bind hev (primrec_unpairStrings.comp Primrec.snd).to₂
  have hbase := Primrec.fst (α := (ℕ × List Bool) × ℕ) (β := List Bool × List Bool)
  have hp := primrec_stageProg.comp (Primrec.snd (α := ℕ × List Bool) (β := ℕ) |>.comp hbase)
  have hd := Primrec.nat_sub.comp (Primrec.nat_add.comp (Primrec.list_length.comp hp)
    (Primrec.const C)) (Primrec.fst.comp (Primrec.fst.comp hbase))
  have hbr := (Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.fst.comp hbase)))
    (Primrec.option_some.comp ((hp.pair (Primrec.snd.comp Primrec.snd)).pair hd))
    (Primrec.const (none : Option ((List Bool × List Bool) × ℕ)))).to₂
  exact (Primrec.option_bind hunp hbr).of_eq fun _ ↦ rfl

private lemma chainCand_eq_some_iff {C k : ℕ} {x p y : List Bool} {s d : ℕ} :
    chainCand C k x s = some ((p, y), d) ↔
      (∃ w, evalPrefixStage univPrefixCode (stageProg s) [] s = some w ∧
        unpairStrings w = some (x, y)) ∧ p = stageProg s ∧ d = p.length + C - k := by
  dsimp only [chainCand]
  rcases hev : evalPrefixStage univPrefixCode (stageProg s) [] s with _ | w
  · simp
  · simp only [Option.bind_some]
    rcases hunp : unpairStrings w with _ | ⟨x', y'⟩
    · simp [hunp]
    · simp only [Option.bind_some]
      by_cases hx : x' = x
      · subst hx
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
        refine ⟨fun ⟨⟨hp, hy⟩, hd⟩ ↦ ⟨⟨w, rfl, hy ▸ hunp⟩, hp.symm, hp ▸ hd.symm⟩,
          fun ⟨⟨w', hw', hunp'⟩, hp, hd⟩ ↦ ?_⟩
        rw [← hw'] at hunp'
        have hy : y' = y := (Prod.ext_iff.mp (Option.some.inj (hunp.symm.trans hunp'))).2
        exact ⟨⟨hp.symm, hy⟩, hp ▸ hd.symm⟩
      · simp [hunp, hx]

private noncomputable def chainReqsStep (C k : ℕ) (x : List Bool) (s : ℕ)
    (acc : List ((List Bool × List Bool) × ℕ)) : List ((List Bool × List Bool) × ℕ) :=
  match chainCand C k x s with
  | none => acc
  | some ((p, y), d) =>
    if p ∉ acc.map (fun e ↦ e.1.1) ∧ (kcAllocList (acc.map Prod.snd ++ [d])).isSome then
      acc ++ [((p, y), d)]
    else acc

private lemma chainReqsStep_eq (C k : ℕ) (x : List Bool) (s : ℕ)
    (acc : List ((List Bool × List Bool) × ℕ)) :
    chainReqsStep C k x s acc =
      Option.casesOn (chainCand C k x s) acc (fun pyd ↦
        if pyd.1.1 ∉ acc.map (fun e ↦ e.1.1) ∧
            (kcAllocList (acc.map Prod.snd ++ [pyd.2])).isSome then
          acc ++ [pyd]
        else acc) := by
  dsimp only [chainReqsStep]
  rcases chainCand C k x s with _ | ⟨⟨p, y⟩, d⟩ <;> rfl

private noncomputable def chainReqs (C k : ℕ) (x : List Bool) :
    ℕ → List ((List Bool × List Bool) × ℕ)
  | 0 => []
  | s + 1 => chainReqsStep C k x s (chainReqs C k x s)

private lemma primrecRel_mem_list {α : Type*} [Primcodable α] :
    PrimrecRel (fun (L : List α) (a : α) ↦ a ∈ L) := by
  classical
  exact (PrimrecRel.exists_mem_list Primrec.eq).of_eq fun _ _ ↦ by simp

private lemma primrec_chainReqs (C : ℕ) :
    Primrec (fun kxs : (ℕ × List Bool) × ℕ ↦ chainReqs C kxs.1.1 kxs.1.2 kxs.2) := by
  let S := List ((List Bool × List Bool) × ℕ)
  let A := ℕ × List Bool
  have hcand := (primrec_chainCand C).comp
    ((Primrec.fst (α := A) (β := ℕ × S)).pair (Primrec.fst.comp Primrec.snd))
  have hacc := Primrec.snd.comp
    (Primrec.snd.comp (Primrec.fst (α := A × (ℕ × S)) (β := (List Bool × List Bool) × ℕ)))
  have hmem := primrecRel_mem_list.comp
    (Primrec.list_map hacc (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).to₂)
    (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have hds := Primrec.list_append.comp (Primrec.list_map hacc (Primrec.snd.comp Primrec.snd).to₂)
    (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const ([] : List ℕ)))
  have hsome := Primrec.eq.comp (Primrec.option_isSome.comp (primrec_kcAllocList.comp hds))
    (Primrec.const true)
  have hbr := (Primrec.ite (hmem.not.and hsome)
    (Primrec.list_append.comp hacc
      (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : S))))
    hacc).to₂
  have hstep := (Primrec.option_casesOn hcand (Primrec.snd.comp Primrec.snd) hbr).to₂.of_eq
    fun (kx : A) (sacc : ℕ × S) ↦ (chainReqsStep_eq C kx.1 kx.2 sacc.1 sacc.2).symm
  refine (Primrec.nat_rec' Primrec.snd (Primrec.const ([] : S))
    (hstep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun ⟨⟨k, x⟩, s⟩ ↦ ?_
  dsimp only
  induction s with
  | zero => rfl
  | succ s ih => simp only [chainReqs, ih]

private lemma chainReqs_prefix {C k : ℕ} {x : List Bool} {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) :
    chainReqs C k x s₁ <+: chainReqs C k x s₂ := by
  induction s₂, hle using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ s _ ih =>
    refine ih.trans ?_
    dsimp only [chainReqs, chainReqsStep]
    rcases chainCand C k x s with _ | ⟨⟨p, y⟩, d⟩
    · exact List.prefix_rfl
    · dsimp only; split_ifs; exacts [List.prefix_append _ _, List.prefix_rfl]

private lemma chainReqs_isSome_kcAllocList (C k : ℕ) (x : List Bool) (s : ℕ) :
    (kcAllocList ((chainReqs C k x s).map Prod.snd)).isSome = true := by
  induction s with
  | zero => simp [chainReqs]
  | succ s ih =>
    dsimp only [chainReqs, chainReqsStep]
    rcases chainCand C k x s with _ | ⟨⟨p, y⟩, d⟩
    · exact ih
    · dsimp only; split_ifs with h
      · simpa [List.map_append] using h.2
      · exact ih

private lemma chainReqs_sound (C k : ℕ) (x : List Bool) (s : ℕ) :
    ∀ e ∈ chainReqs C k x s,
      pairStrings x e.1.2 ∈ univPrefixMachine e.1.1 [] ∧ e.2 = e.1.1.length + C - k := by
  induction s with
  | zero => intro _ h; simp [chainReqs] at h
  | succ s ih =>
    intro e he
    dsimp only [chainReqs, chainReqsStep] at he
    rcases hcand : chainCand C k x s with _ | ⟨⟨p, y⟩, d⟩
    · rw [hcand] at he; exact ih e he
    · rw [hcand] at he; dsimp only at he
      split_ifs at he with h
      · rcases List.mem_append.mp he with hold | hnew
        · exact ih e hold
        · rw [List.mem_singleton] at hnew; subst hnew
          rcases chainCand_eq_some_iff.mp hcand with ⟨⟨w, hw, hunp⟩, rfl, rfl⟩
          rw [← evalPrefixCode_univPrefixCode, mem_evalPrefixCode_iff]
          exact ⟨⟨s, (unpairStrings_eq_some_iff.mp hunp) ▸ hw⟩, rfl⟩
      · exact ih e he

private lemma chainReqs_nodup_prog (C k : ℕ) (x : List Bool) (s : ℕ) :
    ((chainReqs C k x s).map fun e ↦ e.1.1).Nodup := by
  induction s with
  | zero => exact List.nodup_nil
  | succ s ih =>
    dsimp only [chainReqs, chainReqsStep]
    rcases chainCand C k x s with _ | ⟨⟨p, y⟩, d⟩
    · exact ih
    · dsimp only; split_ifs with h
      · simp only [List.map_append, List.map_singleton, List.nodup_append, List.nodup_singleton]
        exact ⟨ih, trivial, fun _ ha _ hb heq ↦ h.1 (List.mem_singleton.mp hb ▸ heq ▸ ha)⟩
      · exact ih

private noncomputable def chainAlloc (C k : ℕ) (x : List Bool) (s : ℕ) : List (List Bool) :=
  ((kcAllocList ((chainReqs C k x s).map Prod.snd)).getD ([], [])).1

private lemma primrec_chainAlloc (C : ℕ) :
    Primrec (fun kxs : (ℕ × List Bool) × ℕ ↦ chainAlloc C kxs.1.1 kxs.1.2 kxs.2) :=
  Primrec.fst.comp <| Primrec.option_getD.comp
    (primrec_kcAllocList.comp
      (Primrec.list_map (primrec_chainReqs C) (Primrec.snd.comp Primrec.snd).to₂))
    (Primrec.const ([], []))

private lemma chainAlloc_spec (C k : ℕ) (x : List Bool) (s : ℕ) :
    ∃ free : List (List Bool),
      kcAllocList ((chainReqs C k x s).map Prod.snd) = some (chainAlloc C k x s, free) := by
  rcases Option.isSome_iff_exists.mp (chainReqs_isSome_kcAllocList C k x s) with
    ⟨⟨alloc, free⟩, hs⟩
  exact ⟨free, by simp [chainAlloc, hs]⟩

private noncomputable def chainEntry (C k : ℕ) (x : List Bool) (u : ℕ) :
    Option (List Bool × List Bool) :=
  ((chainAlloc C k x u.unpair.1)[u.unpair.2]?).bind fun r ↦
    ((chainReqs C k x u.unpair.1)[u.unpair.2]?).map fun pyd ↦ (r, pyd.1.2)

private lemma primrec_chainEntry (C : ℕ) :
    Primrec (fun kxu : (ℕ × List Bool) × ℕ ↦ chainEntry C kxu.1.1 kxu.1.2 kxu.2) := by
  have hs := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd (α := ℕ × List Bool) (β := ℕ)))
  have hi := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd (α := ℕ × List Bool) (β := ℕ)))
  have halloc := Primrec.list_getElem?.comp ((primrec_chainAlloc C).comp (Primrec.fst.pair hs)) hi
  have houter := Primrec.fst (α := (ℕ × List Bool) × ℕ) (β := List Bool)
  have hreqs := Primrec.list_getElem?.comp
    ((primrec_chainReqs C).comp ((Primrec.fst.comp houter).pair (hs.comp houter)))
    (hi.comp houter)
  exact (Primrec.option_bind halloc (Primrec.option_map hreqs
    ((Primrec.snd.comp Primrec.fst).pair
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))).to₂).to₂).of_eq fun _ ↦ rfl

private lemma chainEntry_at {C k : ℕ} {x : List Bool} {u : ℕ} {r y : List Bool} {S : ℕ}
    (hu : chainEntry C k x u = some (r, y)) (hle : u.unpair.1 ≤ S) :
    ∃ hi : u.unpair.2 < (chainReqs C k x S).length,
    ∃ ha : u.unpair.2 < (chainAlloc C k x S).length,
      ((chainReqs C k x S)[u.unpair.2]'hi).1.2 = y ∧
      (chainAlloc C k x S)[u.unpair.2]'ha = r := by
  simp only [chainEntry, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    List.getElem?_eq_some_iff] at hu
  rcases hu with ⟨r', ⟨ha₀, hr'⟩, pyd, ⟨hi₀, hpy⟩, heq⟩
  rcases Prod.mk.inj heq with ⟨hr, hy⟩
  subst hr; subst hy; subst hr'; subst hpy
  rcases chainReqs_prefix (C := C) (k := k) (x := x) hle with ⟨rtail, hrtail⟩
  rcases chainAlloc_spec C k x u.unpair.1 with ⟨free₀, hs₀⟩
  rcases chainAlloc_spec C k x S with ⟨freeS, hsS⟩
  have hsS' : kcAllocList ((chainReqs C k x u.unpair.1).map Prod.snd ++ rtail.map Prod.snd) =
      some (chainAlloc C k x S, freeS) := by simpa [← hrtail] using hsS
  rcases prefix_of_kcAllocList_append hsS' hs₀ with ⟨atail, hatail⟩
  have hiS : u.unpair.2 < (chainReqs C k x S).length := by rw [← hrtail, List.length_append]; omega
  have haS : u.unpair.2 < (chainAlloc C k x S).length := by rw [← hatail, List.length_append]; omega
  have h1 : (chainReqs C k x S)[u.unpair.2]'hiS =
      (chainReqs C k x u.unpair.1)[u.unpair.2]'hi₀ := by
    simp [← hrtail, List.getElem_append_left hi₀]
  have h2 : (chainAlloc C k x S)[u.unpair.2]'haS =
      (chainAlloc C k x u.unpair.1)[u.unpair.2]'ha₀ := by
    simp [← hatail, List.getElem_append_left ha₀]
  exact ⟨hiS, haS, by rw [h1], h2⟩

private lemma chainEntry_unique {C k : ℕ} {x : List Bool} {u₁ u₂ : ℕ}
    {r₁ y₁ r₂ y₂ : List Bool}
    (h₁ : chainEntry C k x u₁ = some (r₁, y₁)) (h₂ : chainEntry C k x u₂ = some (r₂, y₂)) :
    (r₁ <+: r₂ → r₁ = r₂) ∧ (r₁ = r₂ → y₁ = y₂) := by
  let S := max u₁.unpair.1 u₂.unpair.1
  rcases chainEntry_at h₁ (le_max_left _ _) with ⟨hi₁, ha₁, hy₁, hr₁⟩
  rcases chainEntry_at h₂ (le_max_right _ _) with ⟨hi₂, ha₂, hy₂, hr₂⟩
  rcases chainAlloc_spec C k x S with ⟨freeS, hsS⟩
  refine ⟨fun hpref ↦ isPrefixFree_fst_of_kcAllocList_eq_some hsS
      r₁ (hr₁ ▸ List.getElem_mem ha₁) r₂ (hr₂ ▸ List.getElem_mem ha₂) hpref,
    fun heq ↦ ?_⟩
  have hidx : u₁.unpair.2 = u₂.unpair.2 :=
    (nodup_fst_of_kcAllocList_eq_some hsS).getElem_inj_iff.mp (hr₁.trans (heq.trans hr₂.symm))
  rw [← hy₁, ← hy₂]; simp [hidx]

private noncomputable def condKC (C k : ℕ) (x r : List Bool) : Part (List Bool) :=
  Nat.rfindOpt fun u ↦ (chainEntry C k x u).bind fun ry ↦ if ry.1 = r then some ry.2 else none

private lemma partrec_condKC (C : ℕ) :
    Partrec (fun a : (ℕ × List Bool) × List Bool ↦ condKC C a.1.1 a.1.2 a.2) := by
  let A := (ℕ × List Bool) × List Bool
  have hent : Primrec (fun q : A × ℕ ↦ chainEntry C q.1.1.1 q.1.1.2 q.2) :=
    (primrec_chainEntry C).comp
      (((Primrec.fst (α := ℕ × List Bool) (β := List Bool)).comp
        (Primrec.fst (α := A) (β := ℕ))).pair (Primrec.snd (α := A) (β := ℕ)))
  have hr := Primrec.snd (α := A × ℕ) (β := List Bool × List Bool)
  have htarget : Primrec (fun q : (A × ℕ) × (List Bool × List Bool) ↦ q.1.1.2) :=
    (Primrec.snd (α := ℕ × List Bool) (β := List Bool)).comp
      ((Primrec.fst (α := A) (β := ℕ)).comp (Primrec.fst (α := A × ℕ) (β := List Bool × List Bool)))
  have hbr := (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hr) htarget)
    (Primrec.option_some.comp (Primrec.snd.comp hr))
    (Primrec.const (none : Option (List Bool)))).to₂
  exact (Partrec.rfindOpt (Primrec.option_bind hent hbr).to_comp.to₂).of_eq fun _ ↦ rfl

private lemma mem_condKC_iff {C k : ℕ} {x r y : List Bool} :
    y ∈ condKC C k x r ↔ ∃ u : ℕ, chainEntry C k x u = some (r, y) := by
  refine ⟨fun hy ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · rcases Nat.rfindOpt_spec hy with ⟨u, hu⟩
    simp only [Option.mem_def, Option.bind_eq_some_iff] at hu
    rcases hu with ⟨ry, hent, hif⟩; split_ifs at hif with hr
    exact ⟨u, hent.trans (congrArg some (Prod.ext hr (Option.some.inj hif)))⟩
  · have hdom : (condKC C k x r).Dom := Nat.rfindOpt_dom.mpr ⟨u, y, by simp [hu]⟩
    rcases Nat.rfindOpt_spec (Part.get_mem hdom) with ⟨u', hu'⟩
    simp only [Option.mem_def, Option.bind_eq_some_iff] at hu'
    rcases hu' with ⟨ry', hent', hif'⟩; split_ifs at hif' with hr'
    have hy' : chainEntry C k x u' = some (r, (condKC C k x r).get hdom) :=
      hent'.trans (congrArg some (Prod.ext hr' (Option.some.inj hif')))
    obtain rfl := (chainEntry_unique hu hy').2 rfl
    exact Part.get_mem hdom

private lemma two_inv_pow_lt_of_lt {a b : ℕ} (h : a < b) :
    (2 : ℝ≥0∞)⁻¹ ^ b < (2 : ℝ≥0∞)⁻¹ ^ a := by
  have hpow (k : ℕ) : (2 : ℝ≥0∞)⁻¹ ^ k = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat]
  rw [hpow a, hpow b, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  exact pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) h

private lemma prefixComplexity_le_of_pair_mem {C : ℕ}
    (hC : ∀ x : List Bool, (∑' y : List Bool, univPriorProb (pairStrings x y)) ≤
      (2 : ℝ≥0∞) ^ C * (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity x)
    {x y p : List Bool} (hp : pairStrings x y ∈ univPrefixMachine p []) :
    prefixComplexity x ≤ p.length + C := by
  classical
  by_contra hlt
  have hlt' : p.length + C < prefixComplexity x := not_le.mp hlt
  have h1 : (2 : ℝ≥0∞)⁻¹ ^ p.length ≤ univPriorProb (pairStrings x y) := by
    rw [univPriorProb_def]
    have hle := le_tsum (fun q : List Bool ↦
      @ite ℝ≥0∞ (pairStrings x y ∈ univPrefixMachine q []) (Classical.propDecidable _)
        ((2 : ℝ≥0∞)⁻¹ ^ q.length) 0) p
    rwa [ite_eq_left_iff.mpr fun h ↦ (h hp).elim] at hle
  have h2 : univPriorProb (pairStrings x y) ≤
      (2 : ℝ≥0∞) ^ C * (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity x :=
    (le_tsum (fun y' ↦ univPriorProb (pairStrings x y')) y).trans (hC x)
  have h3 : (2 : ℝ≥0∞) ^ C * (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity x =
      (2 : ℝ≥0∞)⁻¹ ^ (prefixComplexity x - C) := by
    conv_lhs => rw [show prefixComplexity x = C + (prefixComplexity x - C) by omega]
    rw [pow_add, ← mul_assoc, ← mul_pow,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]
  exact lt_irrefl _ ((h1.trans (h2.trans_eq h3)).trans_lt
    (two_inv_pow_lt_of_lt (show p.length < prefixComplexity x - C by omega)))

private lemma chainReqs_complete {C : ℕ}
    (hC : ∀ x : List Bool, (∑' y : List Bool, univPriorProb (pairStrings x y)) ≤
      (2 : ℝ≥0∞) ^ C * (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity x)
    {x y p : List Bool} (hp : pairStrings x y ∈ univPrefixMachine p []) :
    ∃ s d : ℕ, d = p.length + C - prefixComplexity x ∧
      ((p, y), d) ∈ chainReqs C (prefixComplexity x) x s := by
  classical
  have hp' := hp
  rw [← evalPrefixCode_univPrefixCode, mem_evalPrefixCode_iff] at hp'
  rcases hp' with ⟨s₀, hs₀⟩
  have hsp : stageProg s₀ = p := stageProg_eq_of_mem_evalPrefixStage hs₀
  refine ⟨s₀ + 1, p.length + C - prefixComplexity x, rfl, ?_⟩
  have hcand : chainCand C (prefixComplexity x) x s₀ =
      some ((p, y), p.length + C - prefixComplexity x) :=
    chainCand_eq_some_iff.mpr
      ⟨⟨pairStrings x y, hsp ▸ hs₀, unpairStrings_pairStrings x y⟩, hsp.symm, rfl⟩
  dsimp only [chainReqs, chainReqsStep]; rw [hcand]; dsimp only
  by_cases hmem : p ∈ (chainReqs C (prefixComplexity x) x s₀).map (fun e ↦ e.1.1)
  · rw [ite_eq_right_iff.mpr fun h ↦ (h.1 hmem).elim]
    rcases List.mem_map.mp hmem with ⟨⟨⟨p', y'⟩, d'⟩, he, rfl⟩
    have hsound := chainReqs_sound C (prefixComplexity x) x s₀ ((p', y'), d') he
    obtain rfl : y' = y := eq_right_of_pairStrings_eq (Part.mem_unique hsound.1 hp)
    exact hsound.2 ▸ he
  · have hkraft : (((chainReqs C (prefixComplexity x) x s₀).map Prod.snd ++
        [p.length + C - prefixComplexity x]).map fun d ↦ (2 : ℝ≥0∞)⁻¹ ^ d).sum ≤ 1 := by
      let L := chainReqs C (prefixComplexity x) x s₀ ++
        [((p, y), p.length + C - prefixComplexity x)]
      have hL_sound : ∀ e ∈ L, pairStrings x e.1.2 ∈ univPrefixMachine e.1.1 [] ∧
          e.2 = e.1.1.length + C - prefixComplexity x ∧
          prefixComplexity x ≤ e.1.1.length + C := fun e he ↦ by
        rcases List.mem_append.mp he with hold | hnew
        · have hs := chainReqs_sound C (prefixComplexity x) x s₀ e hold
          exact ⟨hs.1, hs.2, prefixComplexity_le_of_pair_mem hC hs.1⟩
        · rw [List.mem_singleton] at hnew; subst hnew
          exact ⟨hp, rfl, prefixComplexity_le_of_pair_mem hC hp⟩
      have hterm : ∀ e ∈ L, (2 : ℝ≥0∞)⁻¹ ^ e.2 =
          (2 : ℝ≥0∞) ^ prefixComplexity x * (2 : ℝ≥0∞)⁻¹ ^ C *
            (2 : ℝ≥0∞)⁻¹ ^ e.1.1.length := fun e he ↦ by
        rcases hL_sound e he with ⟨_, hd, hle⟩
        have hinv : (2 : ℝ≥0∞) ^ prefixComplexity x *
            (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity x = 1 := by
          rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
        have hexp : (2 : ℝ≥0∞)⁻¹ ^ e.2 * (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity x =
            (2 : ℝ≥0∞)⁻¹ ^ C * (2 : ℝ≥0∞)⁻¹ ^ e.1.1.length := by
          rw [← pow_add, ← pow_add, hd, Nat.sub_add_cancel hle, add_comm C]
        calc (2 : ℝ≥0∞)⁻¹ ^ e.2
            = (2 : ℝ≥0∞) ^ prefixComplexity x *
                ((2 : ℝ≥0∞)⁻¹ ^ e.2 * (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity x) := by
              rw [mul_left_comm, hinv, mul_one]
          _ = (2 : ℝ≥0∞) ^ prefixComplexity x *
                ((2 : ℝ≥0∞)⁻¹ ^ C * (2 : ℝ≥0∞)⁻¹ ^ e.1.1.length) := congrArg _ hexp
          _ = _ := by ac_rfl
      have hnodup_p : (L.map fun e ↦ e.1.1).Nodup := by
        simp only [L, List.map_append, List.map_singleton, List.nodup_append, List.nodup_singleton]
        exact ⟨chainReqs_nodup_prog C (prefixComplexity x) x s₀, trivial,
          fun _ ha _ hb heq ↦ hmem (List.mem_singleton.mp hb ▸ heq ▸ ha)⟩
      have hsum_p_le : ((L.map fun e ↦ e.1.1).map fun q ↦ (2 : ℝ≥0∞)⁻¹ ^ q.length).sum ≤
          ∑' y' : List Bool, univPriorProb (pairStrings x y') := by
        rw [← List.sum_toFinset _ hnodup_p]
        have hswap : (∑' y' : List Bool, univPriorProb (pairStrings x y')) =
            ∑' q : List Bool, ∑' y' : List Bool,
              @ite ℝ≥0∞ (pairStrings x y' ∈ univPrefixMachine q []) (Classical.propDecidable _)
                ((2 : ℝ≥0∞)⁻¹ ^ q.length) 0 := by simp_rw [univPriorProb_def]; exact tsum_comm
        refine (Finset.sum_le_sum fun q hq ↦ ?_).trans ((sum_le_tsum _).trans_eq hswap.symm)
        rcases List.mem_map.mp (List.mem_toFinset.mp hq) with ⟨e, he, rfl⟩
        have h1 := le_tsum (fun y' ↦
          @ite ℝ≥0∞ (pairStrings x y' ∈ univPrefixMachine e.1.1 [])
            (Classical.propDecidable _) ((2 : ℝ≥0∞)⁻¹ ^ e.1.1.length) 0) e.1.2
        rwa [ite_eq_left_iff.mpr fun h ↦ (h (hL_sound e he).1).elim] at h1
      have hsum_eq : (((chainReqs C (prefixComplexity x) x s₀).map Prod.snd ++
          [p.length + C - prefixComplexity x]).map fun d ↦ (2 : ℝ≥0∞)⁻¹ ^ d).sum =
          (2 : ℝ≥0∞) ^ prefixComplexity x * (2 : ℝ≥0∞)⁻¹ ^ C *
            ((L.map fun e ↦ e.1.1).map fun q ↦ (2 : ℝ≥0∞)⁻¹ ^ q.length).sum := by
        rw [show ((chainReqs C (prefixComplexity x) x s₀).map Prod.snd ++
            [p.length + C - prefixComplexity x]).map (fun d ↦ (2 : ℝ≥0∞)⁻¹ ^ d) =
            L.map (fun e ↦ (2 : ℝ≥0∞)⁻¹ ^ e.2) by simp [L],
          List.map_map, ← List.sum_map_mul_left]
        exact congrArg List.sum (List.map_congr_left hterm)
      rw [hsum_eq]
      calc (2 : ℝ≥0∞) ^ prefixComplexity x * (2 : ℝ≥0∞)⁻¹ ^ C *
            ((L.map fun e ↦ e.1.1).map fun q ↦ (2 : ℝ≥0∞)⁻¹ ^ q.length).sum
          ≤ (2 : ℝ≥0∞) ^ prefixComplexity x * (2 : ℝ≥0∞)⁻¹ ^ C *
              ((2 : ℝ≥0∞) ^ C * (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity x) := by
            gcongr; exact hsum_p_le.trans (hC x)
        _ = ((2 : ℝ≥0∞) ^ prefixComplexity x * (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity x) *
              ((2 : ℝ≥0∞) ^ C * (2 : ℝ≥0∞)⁻¹ ^ C) := by ac_rfl
        _ = 1 := by
            simp only [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
              one_pow, mul_one]
    rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hmem, isSome_kcAllocList_of_sum_le_one hkraft⟩).elim]
    exact List.mem_append_right _ (List.mem_singleton_self _)

private noncomputable def chainDecodeMachine (C : ℕ) (r z : List Bool) : Part (List Bool) :=
  (evalPrefixCode univPrefixCode z []).bind fun x ↦ condKC C z.length x r

private lemma partrec_chainDecodeMachine (C : ℕ) :
    Partrec₂ (chainDecodeMachine C) := by
  have hlen_z : Computable (fun a : (List Bool × List Bool) × List Bool ↦
      ((a.1.2.length, a.2), a.1.1)) :=
    ((Primrec.list_length.to_comp.comp
      ((Computable.snd (α := List Bool) (β := List Bool)).comp
        (Computable.fst (α := List Bool × List Bool) (β := List Bool)))).pair
      (Computable.snd (α := List Bool × List Bool) (β := List Bool))).pair
      ((Computable.fst (α := List Bool) (β := List Bool)).comp
        (Computable.fst (α := List Bool × List Bool) (β := List Bool)))
  have hcond_part : Partrec₂ (fun (rz : List Bool × List Bool) (x : List Bool) ↦
      condKC C rz.2.length x rz.1) :=
    ((partrec_condKC C).comp hlen_z).to₂
  have hev_part : Partrec (fun rz : List Bool × List Bool ↦
      evalPrefixCode univPrefixCode rz.2 []) :=
    partrec_evalPrefixCode.comp
      ((Computable.const univPrefixCode).pair
        ((Computable.snd (α := List Bool) (β := List Bool)).pair (Computable.const [])))
  exact Partrec.bind hev_part hcond_part

private lemma isPrefixFreeMachine_chainDecodeMachine (C : ℕ) :
    IsPrefixFreeMachine (chainDecodeMachine C) := by
  refine isPrefixFreeMachine_iff.mpr
    ⟨isPlainMachine_iff.mpr (partrec_chainDecodeMachine C), fun z r₁ hr₁ r₂ hr₂ hpref ↦ ?_⟩
  rcases Part.dom_iff_mem.mp hr₁ with ⟨y₁, hy₁⟩
  rcases Part.dom_iff_mem.mp hr₂ with ⟨y₂, hy₂⟩
  rw [chainDecodeMachine, Part.mem_bind_iff] at hy₁ hy₂
  rcases hy₁ with ⟨x₁, hx₁, hy₁⟩; rcases hy₂ with ⟨x₂, hx₂, hy₂⟩
  obtain rfl : x₁ = x₂ := Part.mem_unique hx₁ hx₂
  rcases mem_condKC_iff.mp hy₁ with ⟨u₁, hu₁⟩
  rcases mem_condKC_iff.mp hy₂ with ⟨u₂, hu₂⟩
  exact (chainEntry_unique hu₁ hu₂).1 hpref

/-- Lower bound in Chaitin's prefix-free chain rule: there exists `c : ℕ` such that
$K(x) + K(y \mid x^*) \le K(x, y) + c$ for all binary words `x y : List Bool`. -/
theorem add_chaitinComplexityCond_le_prefixComplexityPair :
    ∃ c : ℕ, ∀ x y : List Bool,
      prefixComplexity x + chaitinComplexityCond y x ≤ prefixComplexityPair x y + c := by
  obtain ⟨C, hC⟩ := exists_tsum_univPriorProb_pairStrings_le
  obtain ⟨cM, hcM⟩ :=
    prefixComplexityCond_le_of_isPrefixFreeMachine (isPrefixFreeMachine_chainDecodeMachine C)
  refine ⟨C + cM, fun x y ↦ ?_⟩
  obtain ⟨p, hplen, hp⟩ := exists_prog_prefixComplexity (pairStrings x y)
  obtain ⟨s, d, hd, hmem_req⟩ := chainReqs_complete hC hp
  rcases List.getElem_of_mem hmem_req with ⟨i, hi, hget⟩
  rcases chainAlloc_spec C (prefixComplexity x) x s with ⟨free, hs_alloc⟩
  have ha : i < (chainAlloc C (prefixComplexity x) x s).length := by
    rw [length_fst_of_kcAllocList_eq_some hs_alloc, List.length_map]; exact hi
  let r := (chainAlloc C (prefixComplexity x) x s)[i]'ha
  have hr_len : r.length = d := by
    have hds_i : i < ((chainReqs C (prefixComplexity x) x s).map Prod.snd).length := by simp [hi]
    simpa [r, hget] using getElem_length_of_kcAllocList_eq_some hs_alloc i hds_i
  have hu_entry : chainEntry C (prefixComplexity x) x (Nat.pair s i) = some (r, y) := by
    simp [chainEntry, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem ha, hget, r]
  have hy_M : y ∈ chainDecodeMachine C r (canonMinPrefixProg x) := by
    rw [chainDecodeMachine, Part.mem_bind_iff]
    refine ⟨x, ?_, ?_⟩
    · rw [evalPrefixCode_univPrefixCode]; exact mem_univPrefixMachine_canonMinPrefixProg x
    · rw [length_canonMinPrefixProg]; exact mem_condKC_iff.mpr ⟨Nat.pair s i, hu_entry⟩
  have hle_M := hcM r y (canonMinPrefixProg x) hy_M
  rw [← chaitinComplexityCond_def, hr_len, hd, hplen, ← prefixComplexityPair_def] at hle_M
  have hpx_le := hplen ▸ prefixComplexity_le_of_pair_mem hC hp
  rw [← prefixComplexityPair_def] at hpx_le
  omega

/-- Subtraction form of Chaitin's lower bound: `∃ c, ∀ x y, K(y ∣ x*) ≤ K(x, y) - K(x) + c`. -/
theorem chaitinComplexityCond_le_prefixComplexityPair_sub :
    ∃ c : ℕ, ∀ x y : List Bool,
      chaitinComplexityCond y x ≤ prefixComplexityPair x y - prefixComplexity x + c := by
  obtain ⟨c, hc⟩ := add_chaitinComplexityCond_le_prefixComplexityPair
  exact ⟨c, fun x y ↦ by have h := hc x y; omega⟩

/-- **Chaitin's Prefix-Free Chain Rule**: there exists a uniform constant `c : ℕ` such that
$|K(x, y) - (K(x) + K(y \mid x^*))| \le c$ for all binary words `x y : List Bool`. -/
theorem abs_prefixComplexityPair_sub_add_le_chaitin :
    ∃ c : ℕ, ∀ x y : List Bool,
      |(prefixComplexityPair x y : ℤ) -
          ((prefixComplexity x : ℤ) + (chaitinComplexityCond y x : ℤ))| ≤ (c : ℤ) := by
  obtain ⟨c₁, hc₁⟩ := prefixComplexityPair_le_add_chaitinComplexityCond
  obtain ⟨c₂, hc₂⟩ := add_chaitinComplexityCond_le_prefixComplexityPair
  refine ⟨max c₁ c₂, fun x y ↦ ?_⟩
  have h₁ := hc₁ x y; have h₂ := hc₂ x y
  rw [abs_le]; omega

/-- **Chaitin's Prefix-Free Chain Rule (Asymptotic Equivalence Form)**:
`(fun xy ↦ prefixComplexityPair xy.1 xy.2) =⁺
(fun xy ↦ prefixComplexity xy.1 + chaitinComplexityCond xy.2 xy.1)`. -/
theorem asymptoticEq_prefixComplexityPair_add_chaitin :
    (fun xy : List Bool × List Bool ↦ prefixComplexityPair xy.1 xy.2) =⁺
      (fun xy : List Bool × List Bool ↦
        prefixComplexity xy.1 + chaitinComplexityCond xy.2 xy.1) := by
  obtain ⟨c₁, hc₁⟩ := prefixComplexityPair_le_add_chaitinComplexityCond
  obtain ⟨c₂, hc₂⟩ := add_chaitinComplexityCond_le_prefixComplexityPair
  exact asymptoticEq_iff.mpr
    ⟨asymptoticLe_iff.mpr ⟨c₁, fun ⟨x, y⟩ ↦ hc₁ x y⟩,
      asymptoticLe_iff.mpr ⟨c₂, fun ⟨x, y⟩ ↦ hc₂ x y⟩⟩

end ChaitinChainRule

section ChaitinConditionalComparison

/-- Chaitin's conditional complexity $K(y \mid x^*)$ never exceeds $K(y \mid x)$ up to a uniform
additive constant: `∃ c, ∀ x y, K(y ∣ x*) ≤ K(y ∣ x) + c`. -/
theorem exists_chaitinComplexityCond_le_prefixComplexityCond :
    ∃ c : ℕ, ∀ x y : List Bool,
      chaitinComplexityCond y x ≤ prefixComplexityCond y x + c := by
  have hev : Partrec (fun p : List Bool ↦ evalPrefixCode univPrefixCode p []) :=
    partrec_evalPrefixCode.comp
      ((Computable.const univPrefixCode).pair (Computable.id.pair (Computable.const [])))
  obtain ⟨c, hc⟩ := prefixComplexityCond_comp_right_partrec hev
  refine ⟨c, fun x y ↦ ?_⟩
  have hx : x ∈ evalPrefixCode univPrefixCode (canonMinPrefixProg x) [] := by
    rw [evalPrefixCode_univPrefixCode]; exact mem_univPrefixMachine_canonMinPrefixProg x
  exact hc y x (canonMinPrefixProg x) hx

/-- Standard conditional prefix-free complexity $K(y \mid x)$ is bounded above by Chaitin's
$K(y \mid x^*) + 2 \lfloor \log_2 K(x) \rfloor + c$ for a uniform constant `c : ℕ`. -/
theorem exists_prefixComplexityCond_le_chaitinComplexityCond :
    ∃ c : ℕ, ∀ x y : List Bool,
      prefixComplexityCond y x ≤
        chaitinComplexityCond y x + 2 * Nat.log2 (prefixComplexity x) + c := by
  let M (w x : List Bool) : Part (List Bool) :=
    (Part.ofOption (unpairStrings w)).bind fun bq ↦
      (pairToMinProg (pairStrings x (natAsString (ofBits bq.1)))).bind fun xStar ↦
        univPrefixMachine bq.2 xStar
  have hplain : IsPlainMachine M := by
    have h₁ : Partrec (fun wx : List Bool × List Bool ↦ Part.ofOption (unpairStrings wx.1)) :=
      (primrec_unpairStrings.to_comp.comp Computable.fst).ofOption
    have hpair : Computable (fun a : (List Bool × List Bool) × (List Bool × List Bool) ↦
        pairStrings a.1.2 (natAsString (ofBits a.2.1))) :=
      (primrec_pairStrings.comp
        ((Primrec.snd.comp Primrec.fst).pair
          (primrec_natAsString.comp (primrec_ofBits.comp (Primrec.fst.comp Primrec.snd))))).to_comp
    have h₂ : Partrec (fun a : (List Bool × List Bool) × (List Bool × List Bool) ↦
        (pairToMinProg (pairStrings a.1.2 (natAsString (ofBits a.2.1)))).bind
          fun xStar ↦ univPrefixMachine a.2.2 xStar) :=
      Partrec.bind (partrec_pairToMinProg.comp hpair)
        (Partrec₂.comp (isPlainMachine_iff.mp isPlainMachine_univPrefixMachine)
          (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd).to₂
    exact isPlainMachine_iff.mpr (Partrec.bind h₁ h₂.to₂)
  have hpf : IsPrefixFreeMachine M := by
    refine isPrefixFreeMachine_iff.mpr ⟨hplain, fun x w₁ hw₁ w₂ hw₂ hpref ↦ ?_⟩
    rcases Part.dom_iff_mem.mp hw₁ with ⟨y₁, hy₁⟩
    rcases Part.dom_iff_mem.mp hw₂ with ⟨y₂, hy₂⟩
    rw [Part.mem_bind_iff] at hy₁ hy₂
    rcases hy₁ with ⟨⟨b₁, q₁⟩, hbq₁, hy₁⟩; rcases hy₂ with ⟨⟨b₂, q₂⟩, hbq₂, hy₂⟩
    rw [Part.mem_ofOption, Option.mem_def, unpairStrings_eq_some_iff, ← selfDelim_append]
      at hbq₁ hbq₂
    rw [hbq₁, hbq₂] at hpref ⊢
    have hsd_pref : selfDelim b₁ <+: selfDelim b₂ ++ q₂ :=
      (List.prefix_append (selfDelim b₁) q₁).trans hpref
    have hsd_eq : selfDelim b₁ = selfDelim b₂ := by
      rcases List.prefix_or_prefix_of_prefix hsd_pref (List.prefix_append (selfDelim b₂) q₂) with
        h | h
      · exact isPrefixFree_range_selfDelim _ ⟨b₁, rfl⟩ _ ⟨b₂, rfl⟩ h
      · exact (isPrefixFree_range_selfDelim _ ⟨b₂, rfl⟩ _ ⟨b₁, rfl⟩ h).symm
    have hb_eq : b₁ = b₂ := by simpa using congrArg decodeSelfDelim hsd_eq
    subst hb_eq
    have hq_pref : q₁ <+: q₂ := (List.prefix_append_right_inj (selfDelim b₁)).mp hpref
    rw [Part.mem_bind_iff] at hy₁ hy₂
    rcases hy₁ with ⟨xStar₁, hx₁, hy₁⟩; rcases hy₂ with ⟨xStar₂, hx₂, hy₂⟩
    obtain rfl : xStar₁ = xStar₂ := Part.mem_unique hx₁ hx₂
    rw [isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom xStar₁ q₁ hy₁.fst q₂ hy₂.fst hq_pref]
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine hpf
  refine ⟨c + 3, fun x y ↦ ?_⟩
  obtain ⟨q, hq_len, hq_mem⟩ := exists_prog_prefixComplexityCond y (canonMinPrefixProg x)
  let w := pairStrings (prefixComplexity x).bits q
  have hmem : y ∈ M w x := by
    rw [Part.mem_bind_iff]
    refine ⟨((prefixComplexity x).bits, q), by simp [w], ?_⟩
    rw [Part.mem_bind_iff]
    exact ⟨canonMinPrefixProg x, by simpa using mem_pairToMinProg_pairStrings x, hq_mem⟩
  have hle := hc w y x hmem
  have hw_len := length_pairStrings (prefixComplexity x).bits q
  have hbits := length_bits_le_log2_add_one (prefixComplexity x)
  rw [hw_len, hq_len, ← chaitinComplexityCond_def] at hle
  omega

/-- Two-sided logarithmic comparison between $K(y \mid x)$ and $K(y \mid x^*)$: there exist
uniform constants `c₁ c₀ : ℕ` such that
$|K(y \mid x) - K(y \mid x^*)| \le c_1 \lfloor \log_2 K(x) \rfloor + c_0$ for all `x y`. -/
theorem abs_prefixComplexityCond_sub_chaitin_le_log2 :
    ∃ c₁ c₀ : ℕ, ∀ x y : List Bool,
      |(prefixComplexityCond y x : ℤ) - (chaitinComplexityCond y x : ℤ)| ≤
        (c₁ : ℤ) * (Nat.log2 (prefixComplexity x) : ℤ) + (c₀ : ℤ) := by
  obtain ⟨c₁, hc₁⟩ := exists_chaitinComplexityCond_le_prefixComplexityCond
  obtain ⟨c₂, hc₂⟩ := exists_prefixComplexityCond_le_chaitinComplexityCond
  refine ⟨2, max c₁ c₂, fun x y ↦ ?_⟩
  have h₁ := hc₁ x y; have h₂ := hc₂ x y
  rw [abs_le]; omega

/-- Constant-error upper bound in the prefix-free chain rule without logarithmic overhead:
`∃ c, ∀ x y, K(x, y) ≤ K(x) + K(y ∣ x) + c`. -/
theorem prefixComplexityPair_le_add_prefixComplexityCond :
    ∃ c : ℕ, ∀ x y : List Bool,
      prefixComplexityPair x y ≤ prefixComplexity x + prefixComplexityCond y x + c := by
  obtain ⟨c₁, hc₁⟩ := prefixComplexityPair_le_add_chaitinComplexityCond
  obtain ⟨c₂, hc₂⟩ := exists_chaitinComplexityCond_le_prefixComplexityCond
  refine ⟨c₁ + c₂, fun x y ↦ ?_⟩
  have h₁ := hc₁ x y; have h₂ := hc₂ x y
  omega

/-- Two-sided logarithmic chain rule for prefix-free Kolmogorov complexity: there exist uniform
constants `c₁ c₀ : ℕ` such that
$|K(x, y) - (K(x) + K(y \mid x))| \le c_1(\lfloor \log_2 K(x) \rfloor + \lfloor \log_2 K(y) \rfloor)
+ c_0$ for all binary words `x y : List Bool`. -/
theorem abs_prefixComplexityPair_sub_add_le_log2 :
    ∃ c₁ c₀ : ℕ, ∀ x y : List Bool,
      |(prefixComplexityPair x y : ℤ) -
          ((prefixComplexity x : ℤ) + (prefixComplexityCond y x : ℤ))| ≤
        (c₁ : ℤ) * ((Nat.log2 (prefixComplexity x) : ℤ) +
          (Nat.log2 (prefixComplexity y) : ℤ)) + (c₀ : ℤ) := by
  obtain ⟨c_up, h_up⟩ := prefixComplexityPair_le_add_prefixComplexityCond
  obtain ⟨c_lo, h_lo⟩ := add_chaitinComplexityCond_le_prefixComplexityPair
  obtain ⟨c_cmp, h_cmp⟩ := exists_prefixComplexityCond_le_chaitinComplexityCond
  refine ⟨2, max c_up (c_lo + c_cmp), fun x y ↦ ?_⟩
  have h1 := h_up x y; have h2 := h_lo x y; have h3 := h_cmp x y
  rw [abs_le]; omega

end ChaitinConditionalComparison

end Computability

end
