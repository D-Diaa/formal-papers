/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Syntax.GuardedFragment.ChartClosure

import Mathlib.Data.Finset.Card

/-!
# Soundness and Tree-Unravelling Completeness of Guarded Chart Pruning

Proves model-theoretic soundness and injective tree-unravelling completeness
(`gfDecideSat_eq_true_iff`, `gfDecideFull_eq_true_iff`) for the deterministic Boolean chart-pruning
decision procedure on the equality-free Guarded Fragment over `GFArityLang` and `Fin k`.

## Main declarations

* `PaperLib.GuardedFragment.gfDecideFull`: combined Boolean decision operator checking syntactic
  well-guardedness (`wellGuardedBool`) and chart satisfiability (`gfDecideSat`).
* `PaperLib.GuardedFragment.gfDecideSat_eq_true_iff`: for well-guarded `φ₀`,
  `gfDecideSat k φ₀ = true ↔ φ₀.IsSatisfiable`.
* `PaperLib.GuardedFragment.gfDecideFull_eq_true_iff`:
  `gfDecideFull k φ₀ = true ↔ φ₀.WellGuarded ∧ φ₀.IsSatisfiable`.

## References

* E. Grädel (1999), "On the Restraining Power of Guards", *Journal of Symbolic Logic* **64**(4),
  1719–1742.
* M. Marx and Y. Venema (2007), "Local Variations on a Loose Theme: Modal Logic and Decidability",
  in *Finite Model Theory and Its Applications*, Springer, 371–429.
-/

public section

namespace PaperLib.GuardedFragment

open Computability FirstOrder FirstOrder.Language PaperLib.ModelTheory.GuardedFragment

/-! ### Section 1: Model-Theoretic Soundness of Boolean Chart Pruning -/

private theorem getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  have hiR : i < (List.range n).length := by simpa using hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hiR,
    List.getElem_range, Option.map_some, Option.getD_some]

private theorem ite_true_false_eq_true (p : Prop) [Decidable p] :
    (if p then true else false) = true ↔ p := by
  by_cases hp : p
  · simp [hp]
  · simp [hp]

private theorem not_if_or_if_eq_true (p q : Prop) [Decidable p] [Decidable q] :
    (!(if p then true else false) || (if q then true else false)) = true ↔ (p → q) := by
  by_cases hp : p
  · by_cases hq : q
    · simp [hp, hq]
    · simp [hp, hq]
  · simp [hp]

private theorem if_or_beq_eq_true {α : Type*} [BEq α] [LawfulBEq α] (p : Prop) [Decidable p]
    (a b : α) : ((if p then true else false) || (a == b)) = true ↔ (p ∨ a = b) := by
  by_cases hp : p
  · simp [hp]
  · simp [hp]

private theorem dite_true {α : Type*} {p : Prop} [Decidable p] (hp : p) (t : p → α)
    (e : ¬ p → α) : (if h : p then t h else e h) = t hp := by
  split
  · rfl
  · next hn => exact False.elim (hn hp)

private theorem dite_false {α : Type*} {p : Prop} [Decidable p] (hnp : ¬ p) (t : p → α)
    (e : ¬ p → α) : (if h : p then t h else e h) = e hnp := by
  split
  · next hp => exact False.elim (hnp hp)
  · rfl

private theorem bool_eq_not_of_iff {a b : Bool} (h : a = true ↔ ¬ (b = true)) : a = !b := by
  cases a
  · cases b
    · exact False.elim (Bool.false_ne_true (h.mpr Bool.false_ne_true))
    · rfl
  · cases b
    · rfl
    · exact False.elim ((h.mp rfl) rfl)

private theorem bool_eq_and_of_iff {a b c : Bool} (h : a = true ↔ b = true ∧ c = true) :
    a = (b && c) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true]
  exact h

private theorem exists_chart_of_structure {k : ℕ} (φ₀ : GFFormula GFArityLang (Fin k))
    {M₀ : Type} [GFArityLang.Structure M₀] (s : Fin k → M₀) :
    let M := (subformulas φ₀).length
    let K := k ^ k
    ∃ c < 2 ^ (2 * M * K), ∀ i < 2 * M, ∀ t < K,
      (chartBit K c i t = true ↔ ((closureFormulas φ₀).getD i .top).Realize (s ∘ tupleAt k t)) := by
  classical
  let M := (subformulas φ₀).length
  let K := k ^ k
  let B := 2 * M * K
  let C := closureFormulas φ₀
  let L : List Bool := (List.range B).map fun idx ↦
    if (C.getD (idx / K) .top).Realize (s ∘ tupleAt k (idx % K)) then true else false
  have hLlen : L.length = B := by simp [L]
  refine ⟨natOfBits L, by simpa only [hLlen] using natOfBits_lt_two_pow L, fun i hi t ht ↦ ?_⟩
  have hKpos : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le t) ht
  have hidx : i * K + t < B := by
    have h1 : (i + 1) * K ≤ 2 * M * K := Nat.mul_le_mul_right K (by omega)
    rw [Nat.add_one_mul] at h1
    dsimp only [B]
    omega
  rw [chartBit_def, getD_encodeBinaryNat_natOfBits]
  dsimp only [L]
  rw [getD_map_range B _ false hidx]
  have hdiv : (i * K + t) / K = i := by
    rw [add_comm (i * K) t, mul_comm i K, Nat.add_mul_div_left t i hKpos,
      Nat.div_eq_of_lt ht, zero_add]
  have hmod : (i * K + t) % K = t := by
    rw [add_comm (i * K) t, mul_comm i K, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  rw [hdiv, hmod]
  exact ite_true_false_eq_true _

private theorem gfDecideSat_of_isSatisfiable {k : ℕ} {φ₀ : GFFormula GFArityLang (Fin k)}
    (hsat : φ₀.IsSatisfiable) : gfDecideSat k φ₀ = true := by
  rcases hsat with ⟨M₀, instM₀, _, g₀, hg₀⟩
  let _ : GFArityLang.Structure M₀ := instM₀
  let M := (subformulas φ₀).length
  let K := k ^ k
  let B := 2 * M * K
  let C := closureFormulas φ₀
  let Realizable (c : ℕ) : Prop :=
    c < 2 ^ B ∧ ∃ s : Fin k → M₀, ∀ i < 2 * M, ∀ t < K,
      chartBit K c i t = true ↔ (C.getD i .top).Realize (s ∘ tupleAt k t)
  have hLocal : ∀ c, Realizable c → isLocalChart k φ₀ c = true := by
    rintro c ⟨_, s, hs⟩
    rw [isLocalChart_def, List.all_eq_true]
    intro i hi
    rw [List.mem_range] at hi
    rw [List.all_eq_true]
    intro t ht
    rw [List.mem_range] at ht
    rw [localEntryOk_def]
    have hbit := hs i hi t ht
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · by_cases hiM : i < M
      · have hCi : C.getD i .top = (subformulas φ₀).getD i .top := getD_closureFormulas_lt φ₀ hiM
        rw [hCi] at hbit ⊢
        cases hψ : (subformulas φ₀).getD i .top with
        | top =>
          rw [hψ] at hbit
          exact hbit.mpr trivial
        | rel _ _ => rfl
        | not χ =>
          obtain ⟨hi1, h1⟩ := (subformulas_children φ₀ hiM).1 χ hψ
          have hb1 := hs (i + 1) (by omega) t ht
          rw [getD_closureFormulas_lt φ₀ hi1, h1] at hb1
          rw [hψ, GFFormula.realize_not] at hbit
          exact beq_iff_eq.mpr (bool_eq_not_of_iff (hbit.trans (not_congr hb1.symm)))
        | and χ₁ χ₂ =>
          obtain ⟨hi1, h1, hi2, h2⟩ := (subformulas_children φ₀ hiM).2.2 χ₁ χ₂ hψ
          have hb1 := hs (i + 1) (by omega) t ht
          have hb2 := hs (i + 1 + (subformulas χ₁).length) (by omega) t ht
          rw [getD_closureFormulas_lt φ₀ hi1, h1] at hb1
          rw [getD_closureFormulas_lt φ₀ hi2, h2] at hb2
          rw [hψ, GFFormula.realize_and] at hbit
          exact beq_iff_eq.mpr (bool_eq_and_of_iff (hbit.trans (and_congr hb1.symm hb2.symm)))
        | existsGuarded Y G χ =>
          obtain ⟨hi1, h1⟩ := (subformulas_children φ₀ hiM).2.1 Y G χ hψ
          rw [List.all_eq_true]
          intro t' ht'
          rw [List.mem_range] at ht'
          by_cases hcond : (List.finRange k).all (fun v ↦
              (if v ∈ Y then true else false) || (tupleVal k t' v.1 == tupleVal k t v.1)) = true
          · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hcond)]
            cases hG : chartBit K c (M + i) t'
            · rfl
            · cases h1b : chartBit K c (i + 1) t'
              · rfl
              · simp only [Bool.and_self, Bool.not_true, Bool.false_or]
                have hGR : G.Realize (s ∘ tupleAt k t') := by
                  have h0 := (hs (M + i) (by omega) t' ht').mp hG
                  rwa [getD_closureFormulas_add φ₀ hiM, hψ, guardFormula_existsGuarded] at h0
                have hχR : χ.Realize (s ∘ tupleAt k t') := by
                  have h0 := (hs (i + 1) (by omega) t' ht').mp h1b
                  rwa [getD_closureFormulas_lt φ₀ hi1, h1] at h0
                rw [hψ, GFFormula.realize_existsGuarded] at hbit
                refine hbit.mpr ⟨s ∘ tupleAt k t', fun z hz ↦ ?_, hGR, hχR⟩
                simp only [List.all_eq_true, List.mem_finRange, forall_const,
                  if_or_beq_eq_true] at hcond
                rcases hcond z with hzY | hv
                · exact False.elim (hz hzY)
                · refine congrArg s (Fin.ext ?_)
                  rw [tupleAt_def, tupleAt_def]
                  exact hv
          · exact ite_eq_right_iff.mpr fun h ↦ False.elim (hcond h)
      · have hi0 : i - M < M := by omega
        have hCi : C.getD i .top = guardFormula ((subformulas φ₀).getD (i - M) .top) := by
          have heq : i = M + (i - M) := by omega
          exact (congrArg (fun x ↦ C.getD x .top) heq).trans (getD_closureFormulas_add φ₀ hi0)
        rw [hCi] at hbit ⊢
        cases hsub : (subformulas φ₀).getD (i - M) .top with
        | existsGuarded _ _ _ =>
          rw [guardFormula_existsGuarded]
        | top | rel _ _ | not _ | and _ _ =>
          rw [hsub, guardFormula_def] at hbit
          rw [guardFormula_def]
          exact hbit.mpr trivial
    · rw [List.all_eq_true]
      intro t' ht'
      rw [List.mem_range] at ht'
      by_cases hcond : (List.finRange k).all (fun v ↦
          !(if v ∈ (C.getD i .top).freeVars then true else false) ||
            (tupleVal k t v.1 == tupleVal k t' v.1)) = true
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hcond), beq_iff_eq]
        apply Bool.eq_iff_iff.mpr
        rw [hbit, hs i hi t' ht']
        refine GFFormula.realize_congr fun v hv ↦ ?_
        rw [List.all_eq_true] at hcond
        have hv' := hcond v (List.mem_finRange v)
        simp only [hv, ↓reduceIte, Bool.not_true, Bool.false_or, beq_iff_eq] at hv'
        refine congrArg s (Fin.ext ?_)
        rw [tupleAt_def, tupleAt_def]
        exact hv'
      · exact ite_eq_right_iff.mpr fun h ↦ False.elim (hcond h)
    · rw [List.all_eq_true]
      intro i' hi'
      rw [List.mem_range] at hi'
      rw [List.all_eq_true]
      intro t' ht'
      rw [List.mem_range] at ht'
      cases hψ1 : C.getD i .top with
      | top | not _ | and _ _ | existsGuarded _ _ _ =>
        rw [atomEvalSig_def]
      | @rel n₁ r₁ ts₁ =>
        cases hψ2 : C.getD i' .top with
        | top | not _ | and _ _ | existsGuarded _ _ _ =>
          rw [atomEvalSig_def t (GFFormula.rel r₁ ts₁), atomEvalSig_def]
        | @rel n₂ r₂ ts₂ =>
          rw [atomEvalSig_def, atomEvalSig_def]
          dsimp only
          by_cases hsig : ((r₁, (List.finRange n₁).map fun j ↦ tupleVal k t (ts₁ j).1) ==
              (r₂, (List.finRange n₂).map fun j ↦ tupleVal k t' (ts₂ j).1)) = true
          · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hsig), beq_iff_eq]
            rw [beq_iff_eq, Prod.mk.injEq] at hsig
            obtain ⟨hr, hlist⟩ := hsig
            have hn : n₁ = n₂ := by simpa using congrArg List.length hlist
            subst hn
            subst hr
            apply Bool.eq_iff_iff.mpr
            rw [hbit, hs i' hi' t' ht', hψ1, hψ2, GFFormula.realize_rel, GFFormula.realize_rel]
            have hfun : (s ∘ tupleAt k t) ∘ ts₁ = (s ∘ tupleAt k t') ∘ ts₂ := funext fun j ↦ by
              have hj := congrArg (fun l ↦ l[j.1]?) hlist
              have hjlen : j.1 < (List.finRange n₁).length := by simp
              simp only [List.getElem?_map, List.getElem?_eq_getElem hjlen,
                List.getElem_finRange, Fin.cast_mk, Fin.eta, Option.map_some,
                Option.some.injEq] at hj
              refine congrArg s (Fin.ext ?_)
              rw [tupleAt_def, tupleAt_def]
              exact hj
            rw [hfun]
          · exact ite_eq_right_iff.mpr fun h ↦ False.elim (hsig h)
  have hStepPres : ∀ S : List Bool, (∀ c, Realizable c → S.getD c false = true) →
      ∀ c, Realizable c → (pruneStep k φ₀ S).getD c false = true := by
    intro S hS c ⟨hcB, s, hs⟩
    rw [pruneStep_def]
    dsimp only
    rw [getD_map_range _ _ false hcB, Bool.and_eq_true]
    refine ⟨hS c ⟨hcB, s, hs⟩, List.all_eq_true.mpr fun i hi ↦ List.all_eq_true.mpr fun t ht ↦ ?_⟩
    rw [List.mem_range] at hi ht
    rw [pruneWitnessOk_def]
    dsimp only
    cases hψ : (subformulas φ₀).getD i .top with
    | top | rel _ _ | not _ | and _ _ => rfl
    | existsGuarded Y G χ =>
      dsimp only
      by_cases hct : chartBit K c i t = true
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hct)]
        have hreal : (GFFormula.existsGuarded Y G χ).Realize (s ∘ tupleAt k t) := by
          have hb := (hs i (by omega) t ht).mp hct
          rwa [getD_closureFormulas_lt φ₀ hi, hψ] at hb
        rw [GFFormula.realize_existsGuarded] at hreal
        rcases hreal with ⟨h, hhOut, hGR, hχR⟩
        let τ := tupleAt k t
        let F : Finset (Fin k) := (G.vars ∪ χ.freeVars) \ Y
        let U : Finset (Fin k) := F.image τ
        have hcardF : F.card + Y.card ≤ k := by
          have hunion : (F ∪ Y).card ≤ k :=
            (Finset.card_le_univ (F ∪ Y)).trans_eq (Fintype.card_fin k)
          rwa [Finset.card_union_of_disjoint Finset.sdiff_disjoint] at hunion
        have hcardCompl : Y.card ≤ (Finset.univ \ U).card := by
          have hcardU : U.card ≤ F.card := Finset.card_image_le
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
          rw [Finset.card_fin] at h1
          omega
        let eY : ↥Y ≃ Fin Y.card := Y.equivFin
        let eC : ↥(Finset.univ \ U) ≃ Fin (Finset.univ \ U).card := (Finset.univ \ U).equivFin
        let emb (y : ↥Y) : Fin k := (eC.symm ⟨(eY y).1, Nat.lt_of_lt_of_le (eY y).2 hcardCompl⟩).1
        have hemb_inj : Function.Injective emb := fun y₁ y₂ heq ↦ by
          have hfin := eC.symm.injective (Subtype.ext heq)
          have hval : (eY y₁).1 = (eY y₂).1 :=
            congrArg (fun z : Fin (Finset.univ \ U).card ↦ z.1) hfin
          exact eY.injective (Fin.ext hval)
        have hemb_notMem : ∀ y : ↥Y, emb y ∉ U := fun y ↦
          (Finset.mem_sdiff.mp (eC.symm ⟨(eY y).1, Nat.lt_of_lt_of_le (eY y).2 hcardCompl⟩).2).2
        let σ : Fin k → Fin k := fun v ↦ if hv : v ∈ Y then emb ⟨v, hv⟩ else τ v
        classical
        let s' : Fin k → M₀ := fun w ↦
          if hw : ∃ y : ↥Y, emb y = w then h (Classical.choose hw).1 else s w
        have hs'_on_U : ∀ w ∈ U, s' w = s w := fun w hwU ↦
          dite_false (fun ⟨y, hy⟩ ↦ hemb_notMem y (hy ▸ hwU)) _ _
        have hs'σ : ∀ v ∈ G.vars ∪ χ.freeVars, s' (σ v) = h v := fun v hv ↦ by
          by_cases hvY : v ∈ Y
          · have hσv : σ v = emb ⟨v, hvY⟩ := dite_true hvY _ _
            have hex : ∃ y : ↥Y, emb y = emb ⟨v, hvY⟩ := ⟨⟨v, hvY⟩, rfl⟩
            have hch : Classical.choose hex = ⟨v, hvY⟩ := hemb_inj (Classical.choose_spec hex)
            rw [hσv]
            exact (dite_true hex _ _).trans (congrArg h (congrArg Subtype.val hch))
          · have hτU : τ v ∈ U := Finset.mem_image_of_mem τ (Finset.mem_sdiff.mpr ⟨hv, hvY⟩)
            have hσv : σ v = τ v := dite_false hvY _ _
            rw [hσv]
            exact (hs'_on_U (τ v) hτU).trans (hhOut v hvY).symm
        obtain ⟨c', hc'B, hs'c⟩ := exists_chart_of_structure φ₀ s'
        obtain ⟨u, huB, huEq⟩ := exists_maskSet_eq U
        obtain ⟨t', ht'B, ht'Eq⟩ := exists_tupleAt_eq σ
        obtain ⟨hi1, h1⟩ := (subformulas_children φ₀ hi).2.1 Y G χ hψ
        rw [List.any_eq_true]
        refine ⟨c', List.mem_range.mpr hc'B, Bool.and_eq_true_iff.mpr
          ⟨hS c' ⟨hc'B, s', hs'c⟩, List.any_eq_true.mpr ⟨u, List.mem_range.mpr huB, ?_⟩⟩⟩
        refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
        · simp only [List.all_eq_true, List.mem_finRange, forall_const, not_if_or_if_eq_true, huEq]
          exact fun v hv ↦ Finset.mem_image_of_mem τ hv
        · rw [chartAgree_def, List.all_eq_true]
          intro i₀ hi₀
          rw [List.mem_range] at hi₀
          rw [List.all_eq_true]
          intro t₀ ht₀
          rw [List.mem_range] at ht₀
          by_cases hcond : (List.finRange k).all (fun v ↦
              !(if v ∈ (C.getD i₀ .top).freeVars then true else false) ||
                (if tupleAt k t₀ v ∈ maskSet k u then true else false)) = true
          · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hcond), beq_iff_eq]
            apply Bool.eq_iff_iff.mpr
            rw [hs i₀ hi₀ t₀ ht₀, hs'c i₀ hi₀ t₀ ht₀]
            simp only [List.all_eq_true, List.mem_finRange, forall_const,
              not_if_or_if_eq_true, huEq] at hcond
            exact GFFormula.realize_congr fun v hv ↦ (hs'_on_U (tupleAt k t₀ v) (hcond v hv)).symm
          · exact ite_eq_right_iff.mpr fun hn ↦ False.elim (hcond hn)
        · rw [List.any_eq_true]
          refine ⟨t', List.mem_range.mpr ht'B,
            Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩⟩
          · simp only [List.all_eq_true, List.mem_finRange, forall_const, if_or_beq_eq_true]
            intro v
            by_cases hvY : v ∈ Y
            · exact Or.inl hvY
            · refine Or.inr ?_
              have hfeq : tupleAt k t' v = σ v := congrFun ht'Eq v
              rw [show σ v = τ v from dite_false hvY _ _] at hfeq
              rw [← tupleAt_def, ← tupleAt_def]
              exact congrArg Fin.val hfeq
          · rw [hs'c (M + i) (by omega) t' ht'B, getD_closureFormulas_add φ₀ hi, hψ,
              guardFormula_existsGuarded, ht'Eq]
            exact (G.realize_congr fun v hv ↦ hs'σ v (Finset.mem_union_left _ hv)).mpr hGR
          · rw [hs'c (i + 1) (by omega) t' ht'B, getD_closureFormulas_lt φ₀ hi1, h1, ht'Eq]
            exact (χ.realize_congr fun v hv ↦ hs'σ v (Finset.mem_union_right _ hv)).mpr hχR
      · exact ite_eq_right_iff.mpr fun h ↦ False.elim (hct h)
  have hIterPres : ∀ n c, Realizable c →
      ((pruneStep k φ₀)^[n] ((List.range (2 ^ B)).map (isLocalChart k φ₀))).getD c false = true :=
    fun n ↦ by
      induction n with
      | zero =>
        intro c hc
        rw [Function.iterate_zero_apply, getD_map_range (2 ^ B) _ false hc.1]
        exact hLocal c hc
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hStepPres _ ih
  obtain ⟨c₀, hc₀B, hs₀⟩ := exists_chart_of_structure φ₀ g₀
  obtain ⟨t₀, ht₀B, ht₀Eq⟩ := exists_tupleAt_eq (id : Fin k → Fin k)
  rw [gfDecideSat_def, List.any_eq_true]
  refine ⟨c₀, List.mem_range.mpr hc₀B, Bool.and_eq_true_iff.mpr ⟨?_,
    List.any_eq_true.mpr ⟨t₀, List.mem_range.mpr ht₀B, ?_⟩⟩⟩
  · rw [prunedCharts_def]
    exact hIterPres (2 ^ B) c₀ ⟨hc₀B, g₀, hs₀⟩
  · have hMpos := length_subformulas_pos φ₀
    rw [hs₀ 0 (by omega) t₀ ht₀B, getD_closureFormulas_lt φ₀ hMpos, getD_zero_subformulas, ht₀Eq]
    exact hg₀

/-! ### Section 2: Tree-Unravelling Model Construction and Completeness -/

private inductive TreeNode : Type
  | root : TreeNode
  | step : TreeNode → ℕ → ℕ → TreeNode

private def nodeDepth : TreeNode → ℕ
  | .root => 0
  | .step π _ _ => nodeDepth π + 1

private def nodeChart (cRoot : ℕ) : TreeNode → ℕ
  | .root => cRoot
  | .step _ _ c' => c'

private def nodeAssign (k : ℕ) : TreeNode → Fin k → TreeNode × Fin k
  | .root, v => (.root, v)
  | .step π u c', v => if v ∈ maskSet k u then nodeAssign k π v else (.step π u c', v)

private theorem snd_nodeAssign (k : ℕ) (π : TreeNode) (v : Fin k) :
    (nodeAssign k π v).2 = v := by
  induction π with
  | root => rfl
  | step π u c' ih =>
    dsimp only [nodeAssign]
    by_cases hv : v ∈ maskSet k u
    · simp [hv, ih]
    · simp [hv]

private theorem depth_nodeAssign_le_and_eq (k : ℕ) (π : TreeNode) (v : Fin k) :
    nodeDepth (nodeAssign k π v).1 ≤ nodeDepth π ∧
      (nodeDepth (nodeAssign k π v).1 = nodeDepth π → (nodeAssign k π v).1 = π) := by
  induction π with
  | root => exact ⟨le_rfl, fun _ ↦ rfl⟩
  | step π' u c' ih =>
    dsimp only [nodeAssign]
    by_cases hv : v ∈ maskSet k u
    · simp only [hv, ↓reduceIte, nodeDepth]
      have hle := ih.1
      exact ⟨by omega, fun h ↦ by omega⟩
    · simp [hv]

private def GoodChart (k : ℕ) (φ₀ : GFFormula GFArityLang (Fin k)) (c : ℕ) : Prop :=
  c < 2 ^ (2 * (subformulas φ₀).length * k ^ k) ∧ (prunedCharts k φ₀).getD c false = true

private def ValidNode (k : ℕ) (φ₀ : GFFormula GFArityLang (Fin k)) (cRoot : ℕ) :
    TreeNode → Prop
  | .root => GoodChart k φ₀ cRoot
  | .step π u c' =>
      ValidNode k φ₀ cRoot π ∧ u < 2 ^ k ∧ GoodChart k φ₀ c' ∧
        chartAgree k φ₀ u (nodeChart cRoot π) c' = true

private theorem goodChart_of_validNode {k : ℕ} {φ₀ : GFFormula GFArityLang (Fin k)} {cRoot : ℕ} :
    ∀ {π : TreeNode}, ValidNode k φ₀ cRoot π → GoodChart k φ₀ (nodeChart cRoot π)
  | .root, h => h
  | .step _ _ _, h => h.2.2.1

private theorem isLocalChart_of_goodChart {k : ℕ} {φ₀ : GFFormula GFArityLang (Fin k)} {c : ℕ}
    (hc : GoodChart k φ₀ c) : isLocalChart k φ₀ c = true := by
  let B := 2 * (subformulas φ₀).length * k ^ k
  have hinit : ∀ n, ((pruneStep k φ₀)^[n]
      ((List.range (2 ^ B)).map (isLocalChart k φ₀))).getD c false = true →
      isLocalChart k φ₀ c = true := fun n ↦ by
    induction n with
    | zero =>
      rw [Function.iterate_zero_apply, getD_map_range (2 ^ B) _ false hc.1]
      exact id
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun h ↦ ih (pruneStep_imp k φ₀ _ hc.1 h)
  have hc2 := hc.2
  rw [prunedCharts_def] at hc2
  exact hinit (2 ^ B) hc2

private theorem localEntryOk_of_validNode {k : ℕ} {φ₀ : GFFormula GFArityLang (Fin k)}
    {cRoot : ℕ} {π : TreeNode} (hπ : ValidNode k φ₀ cRoot π) {i t : ℕ}
    (hi : i < 2 * (subformulas φ₀).length) (ht : t < k ^ k) :
    localEntryOk k φ₀ (nodeChart cRoot π) i t = true := by
  have hloc := isLocalChart_of_goodChart (goodChart_of_validNode hπ)
  rw [isLocalChart_def, List.all_eq_true] at hloc
  have h1 := hloc i (List.mem_range.mpr hi)
  rw [List.all_eq_true] at h1
  exact h1 t (List.mem_range.mpr ht)

private theorem chartBit_eq_of_shared_vars {k : ℕ} {φ₀ : GFFormula GFArityLang (Fin k)}
    {cRoot : ℕ} {i t : ℕ} (hi : i < 2 * (subformulas φ₀).length) (ht : t < k ^ k) :
    ∀ {π₁ π₂ : TreeNode}, ValidNode k φ₀ cRoot π₁ → ValidNode k φ₀ cRoot π₂ →
      (∀ v ∈ ((closureFormulas φ₀).getD i .top).freeVars,
        nodeAssign k π₁ (tupleAt k t v) = nodeAssign k π₂ (tupleAt k t v)) →
      chartBit (k ^ k) (nodeChart cRoot π₁) i t =
        chartBit (k ^ k) (nodeChart cRoot π₂) i t := by
  intro π₁ π₂ h₁ h₂ hsh
  generalize hd : nodeDepth π₁ + nodeDepth π₂ = D
  induction D using Nat.strong_induction_on generalizing π₁ π₂ with
  | ind D ih =>
    by_cases heq : π₁ = π₂
    · subst heq
      rfl
    · have hstep_case : ∀ {a b : TreeNode}, ValidNode k φ₀ cRoot a → ValidNode k φ₀ cRoot b →
          a ≠ b → nodeDepth b ≤ nodeDepth a → nodeDepth a + nodeDepth b = D →
          (∀ v ∈ ((closureFormulas φ₀).getD i .top).freeVars,
            nodeAssign k a (tupleAt k t v) = nodeAssign k b (tupleAt k t v)) →
          chartBit (k ^ k) (nodeChart cRoot a) i t =
            chartBit (k ^ k) (nodeChart cRoot b) i t := by
        intro a b ha hb hne hle hsum hshab
        cases a with
        | root =>
          cases b with
          | root => exact False.elim (hne rfl)
          | step _ _ _ =>
            simp only [nodeDepth] at hle
            omega
        | step a' u c' =>
          obtain ⟨ha', _, _, hagree⟩ := ha
          have hinMask : ∀ v ∈ ((closureFormulas φ₀).getD i .top).freeVars,
              tupleAt k t v ∈ maskSet k u := by
            intro v hv
            by_contra hnot
            have ha_eq : nodeAssign k (.step a' u c') (tupleAt k t v) =
                (.step a' u c', tupleAt k t v) := by simp [nodeAssign, hnot]
            have hb_fst : (nodeAssign k b (tupleAt k t v)).1 = .step a' u c' := by
              rw [← hshab v hv, ha_eq]
            obtain ⟨hdb_le, hdb_eq⟩ := depth_nodeAssign_le_and_eq k b (tupleAt k t v)
            rw [hb_fst] at hdb_le hdb_eq
            exact hne (hdb_eq (by omega))
          have hbit_agree : chartBit (k ^ k) (nodeChart cRoot a') i t =
              chartBit (k ^ k) c' i t := by
            rw [chartAgree_def, List.all_eq_true] at hagree
            have hai := hagree i (List.mem_range.mpr hi)
            rw [List.all_eq_true] at hai
            have hat := hai t (List.mem_range.mpr ht)
            have hcond : (List.finRange k).all (fun v ↦
                !(if v ∈ ((closureFormulas φ₀).getD i .top).freeVars then true else false) ||
                  (if tupleAt k t v ∈ maskSet k u then true else false)) = true := by
              simp only [List.all_eq_true, List.mem_finRange, forall_const, not_if_or_if_eq_true]
              exact hinMask
            rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hcond), beq_iff_eq] at hat
            exact hat
          have hsh' : ∀ v ∈ ((closureFormulas φ₀).getD i .top).freeVars,
              nodeAssign k a' (tupleAt k t v) = nodeAssign k b (tupleAt k t v) := by
            intro v hv
            have hm := hinMask v hv
            have hstep_eq : nodeAssign k (.step a' u c') (tupleAt k t v) =
                nodeAssign k a' (tupleAt k t v) := by simp [nodeAssign, hm]
            exact hstep_eq.symm.trans (hshab v hv)
          have hltD : nodeDepth a' + nodeDepth b < D := by
            simp only [nodeDepth] at hsum
            omega
          exact hbit_agree.symm.trans (ih (nodeDepth a' + nodeDepth b) hltD ha' hb hsh' rfl)
      by_cases hle : nodeDepth π₂ ≤ nodeDepth π₁
      · exact hstep_case h₁ h₂ heq hle hd hsh
      · exact (hstep_case h₂ h₁ (Ne.symm heq) (by omega) (by omega)
          (fun v hv ↦ (hsh v hv).symm)).symm

@[instance_reducible]
private def treeStructure (k : ℕ) (φ₀ : GFFormula GFArityLang (Fin k)) (cRoot : ℕ) :
    GFArityLang.Structure (Option (TreeNode × Fin k)) where
  funMap f := PEmpty.elim f
  RelMap {n} r d :=
    ∃ (π : TreeNode) (i t : ℕ) (ts : Fin n → Fin k),
      ValidNode k φ₀ cRoot π ∧
      i < 2 * (subformulas φ₀).length ∧
      t < k ^ k ∧
      (closureFormulas φ₀).getD i .top = .rel r ts ∧
      (∀ j : Fin n, d j = some (nodeAssign k π (tupleAt k t (ts j)))) ∧
      chartBit (k ^ k) (nodeChart cRoot π) i t = true

private theorem realize_rel_treeStructure_iff {k : ℕ} (φ₀ : GFFormula GFArityLang (Fin k))
    (cRoot : ℕ) {π : TreeNode} (hπ : ValidNode k φ₀ cRoot π) {i t n : ℕ}
    (hi : i < 2 * (subformulas φ₀).length) (ht : t < k ^ k) {r : ℕ} {ts : Fin n → Fin k}
    (hCi : (closureFormulas φ₀).getD i .top = .rel r ts) :
    @GFFormula.Realize GFArityLang (Fin k) (Option (TreeNode × Fin k))
      (treeStructure k φ₀ cRoot) (fun v ↦ some (nodeAssign k π (tupleAt k t v))) (.rel r ts) ↔
      chartBit (k ^ k) (nodeChart cRoot π) i t = true := by
  let _ : GFArityLang.Structure (Option (TreeNode × Fin k)) := treeStructure k φ₀ cRoot
  constructor
  · rintro ⟨π', i', t', ts', hπ', hi', ht', hCi', hdEq, hbit'⟩
    have hcoord : ∀ j : Fin n, tupleAt k t (ts j) = tupleAt k t' (ts' j) := fun j ↦ by
      have hsnd := congrArg Prod.snd (Option.some.inj (hdEq j))
      rwa [snd_nodeAssign, snd_nodeAssign] at hsnd
    have hok := localEntryOk_of_validNode hπ' hi ht
    rw [localEntryOk_def] at hok
    have h2 := (Bool.and_eq_true_iff.mp hok).2
    rw [List.all_eq_true] at h2
    have h3 := h2 i' (List.mem_range.mpr hi')
    rw [List.all_eq_true] at h3
    have hrel := h3 t' (List.mem_range.mpr ht')
    rw [hCi, hCi', atomEvalSig_def, atomEvalSig_def] at hrel
    dsimp only at hrel
    have hsig : ((r, (List.finRange n).map fun j ↦ tupleVal k t (ts j).1) ==
        (r, (List.finRange n).map fun j ↦ tupleVal k t' (ts' j).1)) = true := by
      rw [beq_iff_eq]
      refine congrArg (r, ·) (List.map_congr_left fun j _ ↦ ?_)
      rw [← tupleAt_def, ← tupleAt_def]
      exact congrArg Fin.val (hcoord j)
    rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hsig), beq_iff_eq] at hrel
    have hbit_π' : chartBit (k ^ k) (nodeChart cRoot π') i t = true := hrel.trans hbit'
    have hshared : ∀ v ∈ ((closureFormulas φ₀).getD i .top).freeVars,
        nodeAssign k π (tupleAt k t v) = nodeAssign k π' (tupleAt k t v) := by
      rw [hCi, GFFormula.freeVars_rel]
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
      have hj := Option.some.inj (hdEq j)
      rwa [← hcoord j] at hj
    exact (chartBit_eq_of_shared_vars hi ht hπ hπ' hshared).trans hbit_π'
  · intro hbit
    exact ⟨π, i, t, ts, hπ, hi, ht, hCi, fun _ ↦ rfl, hbit⟩

private theorem isSatisfiable_of_gfDecideSat {k : ℕ} {φ₀ : GFFormula GFArityLang (Fin k)}
    (hwg : φ₀.WellGuarded) (hdec : gfDecideSat k φ₀ = true) : φ₀.IsSatisfiable := by
  let M := (subformulas φ₀).length
  let K := k ^ k
  let C := closureFormulas φ₀
  rw [gfDecideSat_def, List.any_eq_true] at hdec
  rcases hdec with ⟨cRoot, hcRootR, hcRootBoth⟩
  rw [List.mem_range] at hcRootR
  simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range] at hcRootBoth
  rcases hcRootBoth with ⟨hcRootS, tRoot, htRootK, hbitRoot⟩
  have hRootValid : ValidNode k φ₀ cRoot .root := ⟨hcRootR, hcRootS⟩
  let _ : GFArityLang.Structure (Option (TreeNode × Fin k)) := treeStructure k φ₀ cRoot
  let α (π : TreeNode) (v : Fin k) : Option (TreeNode × Fin k) := some (nodeAssign k π v)
  have hTruth : ∀ s : ℕ, ∀ i < 2 * M, (subformulas (C.getD i .top)).length = s →
      ∀ {π : TreeNode}, ValidNode k φ₀ cRoot π → ∀ t < K,
        (C.getD i .top).Realize (α π ∘ tupleAt k t) ↔
          chartBit K (nodeChart cRoot π) i t = true := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro i hi hsize π hπ t ht
      have hconn : (match C.getD i .top with
          | .top => chartBit K (nodeChart cRoot π) i t
          | .rel _ _ => true
          | .not _ => chartBit K (nodeChart cRoot π) i t ==
              !chartBit K (nodeChart cRoot π) (i + 1) t
          | .and χ₁ _ =>
              chartBit K (nodeChart cRoot π) i t ==
                (chartBit K (nodeChart cRoot π) (i + 1) t &&
                  chartBit K (nodeChart cRoot π) (i + 1 + (subformulas χ₁).length) t)
          | .existsGuarded Y _ _ =>
              (List.range K).all fun t' ↦
                if (List.finRange k).all (fun v ↦
                    (if v ∈ Y then true else false) || (tupleVal k t' v.1 == tupleVal k t v.1)) then
                  !(chartBit K (nodeChart cRoot π) (M + i) t' &&
                    chartBit K (nodeChart cRoot π) (i + 1) t') ||
                    chartBit K (nodeChart cRoot π) i t
                else true) = true := by
        have hok := localEntryOk_of_validNode hπ hi ht
        rw [localEntryOk_def] at hok
        exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hok).1).1
      by_cases hiM : i < M
      · have hCi : C.getD i .top = (subformulas φ₀).getD i .top := getD_closureFormulas_lt φ₀ hiM
        cases hψ : (subformulas φ₀).getD i .top with
        | top =>
          rw [hCi, hψ] at hconn ⊢
          exact ⟨fun _ ↦ hconn, fun _ ↦ trivial⟩
        | rel r ts =>
          rw [hCi, hψ]
          exact realize_rel_treeStructure_iff φ₀ cRoot hπ hi ht (hCi.trans hψ)
        | not χ =>
          obtain ⟨hi1, h1⟩ := (subformulas_children φ₀ hiM).1 χ hψ
          have hC1 : C.getD (i + 1) .top = χ := (getD_closureFormulas_lt φ₀ hi1).trans h1
          rw [hCi, hψ] at hsize hconn ⊢
          rw [subformulas_def] at hsize
          simp only [List.length_cons] at hsize
          rw [beq_iff_eq] at hconn
          have ih1 := ih (subformulas χ).length (by omega) (i + 1) (by omega) (by rw [hC1]) hπ t ht
          rw [hC1] at ih1
          rw [GFFormula.realize_not, ih1, hconn]
          cases chartBit K (nodeChart cRoot π) (i + 1) t
          · simp
          · simp
        | and χ₁ χ₂ =>
          obtain ⟨hi1, h1, hi2, h2⟩ := (subformulas_children φ₀ hiM).2.2 χ₁ χ₂ hψ
          have hC1 : C.getD (i + 1) .top = χ₁ := (getD_closureFormulas_lt φ₀ hi1).trans h1
          have hC2 : C.getD (i + 1 + (subformulas χ₁).length) .top = χ₂ :=
            (getD_closureFormulas_lt φ₀ hi2).trans h2
          rw [hCi, hψ] at hsize hconn ⊢
          rw [subformulas_def] at hsize
          simp only [List.length_cons, List.length_append] at hsize
          rw [beq_iff_eq] at hconn
          have ih1 := ih (subformulas χ₁).length (by omega) (i + 1) (by omega) (by rw [hC1]) hπ t ht
          have ih2 := ih (subformulas χ₂).length (by omega) (i + 1 + (subformulas χ₁).length)
            (by omega) (by rw [hC2]) hπ t ht
          rw [hC1] at ih1
          rw [hC2] at ih2
          rw [GFFormula.realize_and, ih1, ih2, hconn, Bool.and_eq_true]
        | existsGuarded Y G χ =>
          obtain ⟨hi1, h1⟩ := (subformulas_children φ₀ hiM).2.1 Y G χ hψ
          have hC1 : C.getD (i + 1) .top = χ := (getD_closureFormulas_lt φ₀ hi1).trans h1
          have hCG : C.getD (M + i) .top = .rel G.R G.ts := by
            rw [getD_closureFormulas_add φ₀ hiM, hψ, guardFormula_existsGuarded]
          have hmem : GFFormula.existsGuarded Y G χ ∈ subformulas φ₀ := by
            rw [← hψ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiM, Option.getD_some]
            exact List.getElem_mem hiM
          obtain ⟨hfv_sub, hY_sub, _⟩ := wellGuarded_of_mem_subformulas hwg hmem
          rw [hCi, hψ] at hsize hconn ⊢
          rw [subformulas_def] at hsize
          simp only [List.length_cons] at hsize
          have ihχ : ∀ {π₀ : TreeNode}, ValidNode k φ₀ cRoot π₀ → ∀ t₀ < K,
              χ.Realize (α π₀ ∘ tupleAt k t₀) ↔ chartBit K (nodeChart cRoot π₀) (i + 1) t₀ = true :=
            fun hπ₀ t₀ ht₀ ↦ by
              rw [← hC1]
              exact ih (subformulas χ).length (by omega) (i + 1) (by omega) (by rw [hC1])
                hπ₀ t₀ ht₀
          constructor
          · intro hExR
            rw [GFFormula.realize_existsGuarded] at hExR
            rcases hExR with ⟨g', hg'Out, hGR, hχR⟩
            rcases hGR with ⟨π', ig, tg, tsg, hπ', hi_g, ht_g, hC_g, hgdEq, hbit_g⟩
            have hg'_in_π' : ∀ v ∈ G.vars, ∃ w : Fin k, g' v = α π' w := fun v hv ↦ by
              rcases GFGuard.mem_vars.mp hv with ⟨j, rfl⟩
              exact ⟨tupleAt k tg (tsg j), hgdEq j⟩
            classical
            let σ' : Fin k → Fin k := fun v ↦
              if hv : v ∈ Y then Classical.choose (hg'_in_π' v (hY_sub hv)) else tupleAt k t v
            have hshared_out : ∀ v ∈ G.vars \ Y,
                nodeAssign k π (tupleAt k t v) = nodeAssign k π' (tupleAt k t v) := by
              intro v hv
              obtain ⟨hvG, hvY⟩ := Finset.mem_sdiff.mp hv
              rcases hg'_in_π' v hvG with ⟨w, hw⟩
              have heq_pair := Option.some.inj ((hg'Out v hvY).symm.trans hw)
              have hw_eq : tupleAt k t v = w := by
                have hsnd := congrArg Prod.snd heq_pair
                rwa [snd_nodeAssign, snd_nodeAssign] at hsnd
              rwa [← hw_eq] at heq_pair
            have hAgreeG : AgreeOn G.vars (α π' ∘ σ') g' := fun v hvG ↦ by
              by_cases hvY : v ∈ Y
              · rw [Function.comp_apply, show σ' v = Classical.choose (hg'_in_π' v (hY_sub hvY))
                  from dite_true hvY _ _]
                exact (Classical.choose_spec (hg'_in_π' v (hY_sub hvY))).symm
              · rw [Function.comp_apply, show σ' v = tupleAt k t v from dite_false hvY _ _]
                exact (congrArg some (hshared_out v (Finset.mem_sdiff.mpr ⟨hvG, hvY⟩))).symm.trans
                  (hg'Out v hvY).symm
            obtain ⟨t', ht'K, ht'Eq⟩ := exists_tupleAt_eq σ'
            have hG_at_π' : G.Realize (α π' ∘ tupleAt k t') := by
              rw [ht'Eq]
              exact (G.realize_congr hAgreeG).mpr
                ⟨π', ig, tg, tsg, hπ', hi_g, ht_g, hC_g, hgdEq, hbit_g⟩
            have hχ_at_π' : χ.Realize (α π' ∘ tupleAt k t') := by
              rw [ht'Eq]
              exact (χ.realize_congr (hAgreeG.mono hfv_sub)).mpr hχR
            have hbitG : chartBit K (nodeChart cRoot π') (M + i) t' = true :=
              (realize_rel_treeStructure_iff φ₀ cRoot hπ' (by omega) ht'K hCG).mp hG_at_π'
            have hbitχ : chartBit K (nodeChart cRoot π') (i + 1) t' = true :=
              (ihχ hπ' t' ht'K).mp hχ_at_π'
            have hl2 := localEntryOk_of_validNode hπ' hi ht
            rw [localEntryOk_def] at hl2
            have hl2' := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hl2).1).1
            rw [hCi, hψ, List.all_eq_true] at hl2'
            have hl3 := hl2' t' (List.mem_range.mpr ht'K)
            have hcondY : (List.finRange k).all (fun v ↦
                (if v ∈ Y then true else false) || (tupleVal k t' v.1 == tupleVal k t v.1)) =
                true := by
              simp only [List.all_eq_true, List.mem_finRange, forall_const, if_or_beq_eq_true]
              intro v
              by_cases hvY : v ∈ Y
              · exact Or.inl hvY
              · refine Or.inr ?_
                have hfeq : tupleAt k t' v = σ' v := congrFun ht'Eq v
                rw [show σ' v = tupleAt k t v from dite_false hvY _ _] at hfeq
                rw [← tupleAt_def, ← tupleAt_def]
                exact congrArg Fin.val hfeq
            rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hcondY)] at hl3
            rw [hbitG, hbitχ] at hl3
            simp only [Bool.and_self, Bool.not_true, Bool.false_or] at hl3
            have hfv_ex : (C.getD i .top).freeVars ⊆ G.vars \ Y := by
              rw [hCi, hψ, GFFormula.freeVars_existsGuarded]
              exact Finset.sdiff_subset_sdiff (Finset.union_subset le_rfl hfv_sub) le_rfl
            exact (chartBit_eq_of_shared_vars hi ht hπ hπ' fun v hv ↦
              hshared_out v (hfv_ex hv)).trans hl3
          · intro hbit_ex
            have hgood := goodChart_of_validNode hπ
            have hfix_eq : (pruneStep k φ₀ (prunedCharts k φ₀)).getD (nodeChart cRoot π) false =
                true := by
              rw [pruneStep_prunedCharts]
              exact hgood.2
            rw [pruneStep_def] at hfix_eq
            dsimp only at hfix_eq
            rw [getD_map_range _ _ false hgood.1, Bool.and_eq_true] at hfix_eq
            have hex_i := List.all_eq_true.mp hfix_eq.2 i (List.mem_range.mpr hiM)
            have hex_t := List.all_eq_true.mp hex_i t (List.mem_range.mpr ht)
            rw [pruneWitnessOk_def] at hex_t
            dsimp only at hex_t
            rw [hψ] at hex_t
            dsimp only at hex_t
            rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hbit_ex),
              List.any_eq_true] at hex_t
            rcases hex_t with ⟨c', hc'R, hc'Rest⟩
            rw [List.mem_range] at hc'R
            simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range] at hc'Rest
            rcases hc'Rest with ⟨hc'S, u, huB, ⟨⟨huFV, hagree⟩, t', ht'K, ⟨ht'Y, hbG⟩, hbχ⟩⟩
            let π' : TreeNode := .step π u c'
            have hπ'Valid : ValidNode k φ₀ cRoot π' := ⟨hπ, huB, ⟨hc'R, hc'S⟩, hagree⟩
            have hGR' : G.Realize (α π' ∘ tupleAt k t') :=
              (realize_rel_treeStructure_iff φ₀ cRoot hπ'Valid (by omega) ht'K hCG).mpr hbG
            have hχR' : χ.Realize (α π' ∘ tupleAt k t') := (ihχ hπ'Valid t' ht'K).mpr hbχ
            rw [GFFormula.realize_existsGuarded_iff_agreeOn]
            refine ⟨α π' ∘ tupleAt k t', fun v hv ↦ ?_, hGR', hχR'⟩
            have hvNotY : v ∉ Y := (Finset.mem_sdiff.mp hv).2
            simp only [List.all_eq_true, List.mem_finRange, forall_const,
              not_if_or_if_eq_true] at huFV
            simp only [List.all_eq_true, List.mem_finRange, forall_const,
              if_or_beq_eq_true] at ht'Y
            have hinU : tupleAt k t v ∈ maskSet k u := huFV v hv
            have ht'_v : tupleVal k t' v.1 = tupleVal k t v.1 := by
              rcases ht'Y v with hY | heq
              · exact False.elim (hvNotY hY)
              · exact heq
            have htuple_eq : tupleAt k t' v = tupleAt k t v := by
              apply Fin.ext
              rwa [tupleAt_def, tupleAt_def]
            simp only [Function.comp_apply, α, π', htuple_eq, nodeAssign, hinU, ↓reduceIte]
      · have hi0 : i - M < M := by omega
        have hCi : C.getD i .top = guardFormula ((subformulas φ₀).getD (i - M) .top) := by
          have heq : i = M + (i - M) := by omega
          exact (congrArg (fun x ↦ C.getD x .top) heq).trans (getD_closureFormulas_add φ₀ hi0)
        cases hsub : (subformulas φ₀).getD (i - M) .top with
        | existsGuarded Y G χ =>
          rw [hsub, guardFormula_existsGuarded] at hCi
          rw [hCi]
          exact realize_rel_treeStructure_iff φ₀ cRoot hπ hi ht hCi
        | top | rel _ _ | not _ | and _ _ =>
          rw [hsub, guardFormula_def] at hCi
          rw [hCi] at hconn ⊢
          exact ⟨fun _ ↦ hconn, fun _ ↦ trivial⟩
  have hMpos := length_subformulas_pos φ₀
  have hC0 : C.getD 0 .top = φ₀ :=
    (getD_closureFormulas_lt φ₀ hMpos).trans (getD_zero_subformulas φ₀)
  have hRootPhi := hTruth (subformulas φ₀).length 0 (by omega) (by rw [hC0]) hRootValid tRoot
    htRootK
  rw [hC0] at hRootPhi
  exact ⟨Option (TreeNode × Fin k), treeStructure k φ₀ cRoot, ⟨none⟩,
    α .root ∘ tupleAt k tRoot, hRootPhi.mpr hbitRoot⟩

/-- **Soundness and Completeness of Boolean Guarded Chart Pruning**: for every syntactically
well-guarded `φ₀ : GFFormula GFArityLang (Fin k)`, `gfDecideSat k φ₀ = true` if and only if
`φ₀.IsSatisfiable`. -/
theorem gfDecideSat_eq_true_iff {k : ℕ} {φ₀ : GFFormula GFArityLang (Fin k)}
    (hwg : φ₀.WellGuarded) : gfDecideSat k φ₀ = true ↔ φ₀.IsSatisfiable :=
  ⟨isSatisfiable_of_gfDecideSat hwg, gfDecideSat_of_isSatisfiable⟩

/-- Combined Boolean decision operator checking both syntactic well-guardedness and `GF`
satisfiability. -/
def gfDecideFull (k : ℕ) (φ₀ : GFFormula GFArityLang (Fin k)) : Bool :=
  wellGuardedBool φ₀ && gfDecideSat k φ₀

/-- Definitional unfolding of `PaperLib.GuardedFragment.gfDecideFull`. -/
theorem gfDecideFull_def (k : ℕ) (φ₀ : GFFormula GFArityLang (Fin k)) :
    gfDecideFull k φ₀ = (wellGuardedBool φ₀ && gfDecideSat k φ₀) := by rfl

/-- `gfDecideFull k .top = true` for every arity `k : ℕ`. -/
@[simp]
theorem gfDecideFull_top (k : ℕ) : gfDecideFull k .top = true := by
  rw [gfDecideFull_def, wellGuardedBool_top, Bool.true_and,
    gfDecideSat_eq_true_iff GFFormula.wellGuarded_top]
  exact ⟨Unit, { funMap := fun f ↦ PEmpty.elim f, RelMap := fun _ _ ↦ False }, ⟨()⟩,
    fun _ ↦ (), trivial⟩

/-- `gfDecideFull k φ₀ = true` if and only if `φ₀.WellGuarded ∧ φ₀.IsSatisfiable`. -/
theorem gfDecideFull_eq_true_iff {k : ℕ} (φ₀ : GFFormula GFArityLang (Fin k)) :
    gfDecideFull k φ₀ = true ↔ φ₀.WellGuarded ∧ φ₀.IsSatisfiable := by
  rw [gfDecideFull_def, Bool.and_eq_true, wellGuardedBool_eq_true_iff]
  exact ⟨fun ⟨hwg, hsat⟩ ↦ ⟨hwg, (gfDecideSat_eq_true_iff hwg).mp hsat⟩,
    fun ⟨hwg, hsat⟩ ↦ ⟨hwg, (gfDecideSat_eq_true_iff hwg).mpr hsat⟩⟩

end PaperLib.GuardedFragment
