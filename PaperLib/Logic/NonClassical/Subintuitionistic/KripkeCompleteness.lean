/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.NonClassical.Subintuitionistic.Kripke

import Mathlib.Order.Zorn

/-!
# Strong Kripke Completeness for $\mathsf{F}$ and Its Relational Extensions

Formalizes the finite-conjunction deduction theorem
(`Subintuitionistic.FProvable.iff_exists_listConj`), Zorn prime-theory extension
(`Subintuitionistic.exists_fPrimeTheory_of_not_fProvable`), the $R_\Gamma$-closure prime extension
for the canonical implication lemma (`Subintuitionistic.exists_fPrimeTheory_rel_of_not_mem`), the
canonical rooted Kripke model (`Subintuitionistic.fCanonicalFrame`,
`Subintuitionistic.fCanonicalVal`), the Truth Lemma
(`Subintuitionistic.subForces_fCanonicalFrame_iff`), consistency
(`Subintuitionistic.not_fProvable_empty_bot`), and soundness and strong completeness of
$\mathsf{F}$, $\mathsf{FR}$, $\mathsf{FT}_1$, $\mathsf{FT}_2$, $\mathsf{FP}$, $\mathsf{FP}_T$,
$\mathsf{FRT}$, and $\mathsf{FRP}$ with respect to their classes of rooted subintuitionistic Kripke
models, all under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Subintuitionistic.IsFTheory`, `Subintuitionistic.IsFPrimeTheory`: $\mathsf{F}+E$-theories and
  consistent prime $\mathsf{F}+E$-theories.
- `Subintuitionistic.FCanonicalWorld`, `Subintuitionistic.fCanonicalRel`,
  `Subintuitionistic.fCanonicalVal0`: consistent prime theories equipped with the canonical
  accessibility relation and atomic valuation.
- `Subintuitionistic.fCanonicalFrame`, `Subintuitionistic.fCanonicalVal`: canonical rooted Kripke
  frame and valuation obtained by adjoining an omniscient root.

## Main results

- `Subintuitionistic.FProvable.iff_exists_listConj`,
  `Subintuitionistic.FProvable.insert_iff_exists`: finite-conjunction deduction characterizations.
- `Subintuitionistic.isFTheory_iff_fProvable`,
  `Subintuitionistic.exists_fPrimeTheory_of_not_fProvable`,
  `Subintuitionistic.exists_fPrimeTheory_rel_of_not_mem`: theory characterization and Zorn
  prime-theory extension lemmas.
- `Subintuitionistic.relForces_fCanonicalRel_iff`,
  `Subintuitionistic.subForces_fCanonicalFrame_iff`: canonical Truth Lemmas.
- `Subintuitionistic.isRefl_fCanonicalFrame`, `Subintuitionistic.isTrans_fCanonicalFrame`,
  `Subintuitionistic.isPersistent_fCanonicalFrame`: canonical frame and valuation properties.
- `Subintuitionistic.not_fProvable_empty_bot`,
  `Subintuitionistic.fProvable_empty_iff_kripkeEntails`,
  `Subintuitionistic.fProvable_fExtR_iff_kripkeEntails`,
  `Subintuitionistic.fProvable_fExtT2_iff_kripkeEntails`,
  `Subintuitionistic.fProvable_fExtT1_iff_kripkeEntails`,
  `Subintuitionistic.fProvable_fExtP_iff_kripkeEntails`,
  `Subintuitionistic.fProvable_fExtPT_iff_kripkeEntails`,
  `Subintuitionistic.fProvable_fExtFRT_iff_kripkeEntails`,
  `Subintuitionistic.fProvable_fExtFRP_iff_kripkeEntails`: consistency and strong Kripke
  completeness for $\mathsf{F}$ and its relational extensions.

## References

- G. Corsi, *Weak Logics with Strict Implication*, Mathematical Logic Quarterly **33** (1987),
  389–406, doi:10.1002/malq.19870330503.
- G. Restall, *Subintuitionistic Logics*, Notre Dame Journal of Formal Logic **35** (1994),
  116–129, doi:10.1305/ndjfl/1040609299.
- S. Celani and R. Jansana, *A Closer Look at Some Subintuitionistic Logics*, Notre Dame Journal
  of Formal Logic **42** (2001), 225–255, doi:10.1305/ndjfl/1063372244.

## Tags

subintuitionistic logic, Kripke completeness, canonical model, prime theory, Zorn's lemma
-/

public section

universe u

namespace Subintuitionistic

section FiniteConjunctionDeduction

variable {P : Type u} {E : Set (IntFormula P)} {Γ : Set (IntFormula P)}

private lemma fTheorem_listConj_append_left (cs₁ cs₂ : List (IntFormula P)) :
    FTheorem E
      ((PaperLib.IntFormula.listConj (cs₁ ++ cs₂)).imp (PaperLib.IntFormula.listConj cs₁)) := by
  induction cs₁ with
  | nil => exact .weakening _ FTheorem.top
  | cons a rest ih =>
    simp only [List.cons_append, PaperLib.IntFormula.listConj_cons]
    exact FTheorem.imp_and (.axC1 a _) (FTheorem.imp_trans (.axC2 a _) ih)

private lemma fTheorem_listConj_append_right (cs₁ cs₂ : List (IntFormula P)) :
    FTheorem E
      ((PaperLib.IntFormula.listConj (cs₁ ++ cs₂)).imp (PaperLib.IntFormula.listConj cs₂)) := by
  induction cs₁ with
  | nil => exact .axId _
  | cons a rest ih =>
    simp only [List.cons_append, PaperLib.IntFormula.listConj_cons]
    exact FTheorem.imp_trans (.axC2 a _) ih

private lemma fProvable_listConj {cs : List (IntFormula P)} (h : ∀ c ∈ cs, c ∈ Γ) :
    FProvable E Γ (PaperLib.IntFormula.listConj cs) := by
  induction cs with
  | nil => exact .thm FTheorem.top
  | cons a rest ih =>
    exact .andIntro (.hyp (h a (by simp))) (ih fun c hc ↦ h c (by simp [hc]))

/-- Finite-conjunction deduction characterization of `FProvable E Γ φ`. -/
theorem FProvable.iff_exists_listConj {φ : IntFormula P} :
    FProvable E Γ φ ↔
      ∃ cs : List (IntFormula P),
        (∀ c ∈ cs, c ∈ Γ) ∧ FTheorem E ((PaperLib.IntFormula.listConj cs).imp φ) := by
  refine ⟨fun h ↦ ?_, fun ⟨cs, hsub, ht⟩ ↦ .weakMP (fProvable_listConj hsub) ht⟩
  induction h with
  | @hyp θ hm =>
    exact ⟨[θ], fun c hc ↦ by simp only [List.mem_singleton] at hc; exact hc ▸ hm,
      .axC1 θ IntFormula.top⟩
  | @thm θ ht => exact ⟨[], fun _ hc ↦ by simp at hc, .weakening IntFormula.top ht⟩
  | andIntro _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨cs₁, h₁, t₁⟩
    rcases ih₂ with ⟨cs₂, h₂, t₂⟩
    refine ⟨cs₁ ++ cs₂, fun c hc ↦ ?_, FTheorem.imp_and
      (FTheorem.imp_trans (fTheorem_listConj_append_left cs₁ cs₂) t₁)
      (FTheorem.imp_trans (fTheorem_listConj_append_right cs₁ cs₂) t₂)⟩
    rcases List.mem_append.mp hc with hc₁ | hc₂
    exacts [h₁ c hc₁, h₂ c hc₂]
  | weakMP _ ht ih =>
    rcases ih with ⟨cs, hsub, t⟩
    exact ⟨cs, hsub, FTheorem.imp_trans t ht⟩

private lemma fTheorem_and_listConj_subset_insert (a : IntFormula P)
    {cs' : List (IntFormula P)} (h : ∀ c ∈ cs', c ∈ insert a Γ) :
    ∃ cs : List (IntFormula P), (∀ c ∈ cs, c ∈ Γ) ∧
      FTheorem E
        ((a.and (PaperLib.IntFormula.listConj cs)).imp (PaperLib.IntFormula.listConj cs')) := by
  induction cs' with
  | nil => exact ⟨[], fun _ hc ↦ by simp at hc, .axC2 a IntFormula.top⟩
  | cons c rest ih =>
    obtain ⟨cs_r, hcs_r, ht_r⟩ := ih fun x hx ↦ h x (by simp [hx])
    rcases Set.mem_insert_iff.mp (h c (by simp)) with rfl | hcΓ
    · exact ⟨cs_r, hcs_r, FTheorem.imp_and (.axC1 c _) ht_r⟩
    · refine ⟨c :: cs_r, fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        exacts [hcΓ, hcs_r x hx']
      · simp only [PaperLib.IntFormula.listConj_cons]
        have h1 : FTheorem E ((a.and (c.and (PaperLib.IntFormula.listConj cs_r))).imp c) :=
          FTheorem.imp_trans (.axC2 a _) (.axC1 c _)
        have h2 : FTheorem E
            ((a.and (c.and (PaperLib.IntFormula.listConj cs_r))).imp
              (a.and (PaperLib.IntFormula.listConj cs_r))) :=
          FTheorem.imp_and (.axC1 a _) (FTheorem.imp_trans (.axC2 a _) (.axC2 c _))
        exact FTheorem.imp_and h1 (FTheorem.imp_trans h2 ht_r)

/-- Insertion characterization for `FProvable`: `insert a Γ ⊢ φ` iff some `Γ`-provable formula `C`
satisfies `∅ ⊢ (a ∧ C) → φ`. -/
theorem FProvable.insert_iff_exists {a φ : IntFormula P} :
    FProvable E (insert a Γ) φ ↔
      ∃ C : IntFormula P, FProvable E Γ C ∧ FTheorem E ((a.and C).imp φ) := by
  refine ⟨fun h ↦ ?_, fun ⟨C, hC, ht⟩ ↦ ?_⟩
  · rcases FProvable.iff_exists_listConj.mp h with ⟨cs', hsub', ht'⟩
    obtain ⟨cs, hsub, ht_and⟩ := fTheorem_and_listConj_subset_insert a hsub'
    exact ⟨PaperLib.IntFormula.listConj cs, fProvable_listConj hsub, FTheorem.imp_trans ht_and ht'⟩
  · exact .weakMP
      (.andIntro (.hyp (Set.mem_insert a Γ)) (hC.mono Set.Subset.rfl (Set.subset_insert a Γ))) ht

end FiniteConjunctionDeduction

/-! ### $\mathsf{F}$-Theories, Prime Theories, and Zorn Extension -/

section Theories

variable {P : Type u} {E : Set (IntFormula P)}

/-- An $\mathsf{F}+E$-theory is a formula set containing all theorems and closed under conjunction
and provable implication. -/
@[expose] def IsFTheory (E T : Set (IntFormula P)) : Prop :=
  (∀ φ : IntFormula P, FTheorem E φ → φ ∈ T) ∧
    (∀ a b : IntFormula P, a ∈ T → b ∈ T → a.and b ∈ T) ∧
    (∀ a b : IntFormula P, FTheorem E (a.imp b) → a ∈ T → b ∈ T)

/-- Definitional unfolding of `Subintuitionistic.IsFTheory`. -/
lemma isFTheory_def (E T : Set (IntFormula P)) :
    IsFTheory E T = ((∀ φ : IntFormula P, FTheorem E φ → φ ∈ T) ∧
      (∀ a b : IntFormula P, a ∈ T → b ∈ T → a.and b ∈ T) ∧
      (∀ a b : IntFormula P, FTheorem E (a.imp b) → a ∈ T → b ∈ T)) := rfl

/-- A consistent prime $\mathsf{F}+E$-theory is an `IsFTheory` avoiding `⊥` with the disjunction
property. -/
@[expose] def IsFPrimeTheory (E T : Set (IntFormula P)) : Prop :=
  IsFTheory E T ∧ IntFormula.bot ∉ T ∧
    (∀ a b : IntFormula P, a.or b ∈ T → a ∈ T ∨ b ∈ T)

/-- Definitional unfolding of `Subintuitionistic.IsFPrimeTheory`. -/
lemma isFPrimeTheory_def (E T : Set (IntFormula P)) :
    IsFPrimeTheory E T = (IsFTheory E T ∧ IntFormula.bot ∉ T ∧
      (∀ a b : IntFormula P, a.or b ∈ T → a ∈ T ∨ b ∈ T)) := rfl

/-- `T` is an `IsFTheory` if and only if `FProvable E T φ ↔ φ ∈ T` for every formula `φ`. -/
theorem isFTheory_iff_fProvable {T : Set (IntFormula P)} :
    IsFTheory E T ↔ ∀ φ : IntFormula P, FProvable E T φ ↔ φ ∈ T := by
  refine ⟨fun ⟨hthm, hand, hmp⟩ φ ↦ ⟨fun h ↦ ?_, fun hm ↦ .hyp hm⟩, fun h ↦ ?_⟩
  · induction h with
    | hyp hm => exact hm
    | thm ht => exact hthm _ ht
    | andIntro _ _ ih₁ ih₂ => exact hand _ _ ih₁ ih₂
    | weakMP _ ht ih => exact hmp _ _ ht ih
  · refine ⟨fun φ ht ↦ (h φ).mp (.thm ht),
      fun a b ha hb ↦ (h (a.and b)).mp (.andIntro (.hyp ha) (.hyp hb)),
      fun a b hab ha ↦ (h b).mp (.weakMP (.hyp ha) hab)⟩

private lemma exists_mem_chain_of_list {α : Type*} {c : Set (Set α)} (hc : IsChain (· ⊆ ·) c)
    {s₀ : Set α} (hs₀ : s₀ ∈ c) {ls : List α} (hls : ∀ x ∈ ls, x ∈ ⋃₀ c) :
    ∃ s ∈ c, ∀ x ∈ ls, x ∈ s := by
  induction ls with
  | nil => exact ⟨s₀, hs₀, fun _ h ↦ by simp at h⟩
  | cons a rest ih =>
    obtain ⟨s₁, hs₁, hrest⟩ := ih fun x hx ↦ hls x (by simp [hx])
    obtain ⟨s₂, hs₂, ha⟩ := hls a (by simp)
    rcases hc.total hs₁ hs₂ with hsub | hsub
    · exact ⟨s₂, hs₂, fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx'
        exacts [ha, hsub (hrest x hx')]⟩
    · exact ⟨s₁, hs₁, fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx'
        exacts [hsub ha, hrest x hx']⟩

private lemma fTheorem_and_left_proj (a c₁ c₂ : IntFormula P) :
    FTheorem E ((a.and (c₁.and c₂)).imp (a.and c₁)) :=
  FTheorem.imp_and (.axC1 a _) (FTheorem.imp_trans (.axC2 a _) (.axC1 c₁ c₂))

private lemma fTheorem_and_right_proj (a c₁ c₂ : IntFormula P) :
    FTheorem E ((a.and (c₁.and c₂)).imp (a.and c₂)) :=
  FTheorem.imp_and (.axC1 a _) (FTheorem.imp_trans (.axC2 a _) (.axC2 c₁ c₂))

private lemma fTheorem_or_and_distrib (a b c : IntFormula P) :
    FTheorem E (((a.or b).and c).imp ((a.and c).or (b.and c))) := by
  have hswap : FTheorem E (((a.or b).and c).imp (c.and (a.or b))) :=
    FTheorem.imp_and (.axC2 _ _) (.axC1 _ _)
  have hperm : FTheorem E (((c.and a).or (c.and b)).imp ((a.and c).or (b.and c))) :=
    FTheorem.or_imp
      (FTheorem.imp_trans (FTheorem.imp_and (.axC2 c a) (.axC1 c a)) (.axD1 _ _))
      (FTheorem.imp_trans (FTheorem.imp_and (.axC2 c b) (.axC1 c b)) (.axD2 _ _))
  exact FTheorem.imp_trans hswap (FTheorem.imp_trans (.axDist c a b) hperm)

private lemma fTheorem_disj_factor {a b c₁ c₂ φ : IntFormula P}
    (ht₁ : FTheorem E ((a.and c₁).imp φ)) (ht₂ : FTheorem E ((b.and c₂).imp φ)) :
    FTheorem E (((a.or b).and (c₁.and c₂)).imp φ) := by
  have ha_c : FTheorem E ((a.and (c₁.and c₂)).imp φ) :=
    FTheorem.imp_trans (fTheorem_and_left_proj a c₁ c₂) ht₁
  have hb_c : FTheorem E ((b.and (c₁.and c₂)).imp φ) :=
    FTheorem.imp_trans (fTheorem_and_right_proj b c₁ c₂) ht₂
  exact FTheorem.imp_trans (fTheorem_or_and_distrib a b (c₁.and c₂)) (FTheorem.or_imp ha_c hb_c)

/-- Zorn prime-theory extension lemma: if `S₀ ⊬_{F+E} φ`, there exists a consistent prime
$\mathsf{F}+E$-theory `T ⊇ S₀` with `φ ∉ T`. -/
theorem exists_fPrimeTheory_of_not_fProvable {S₀ : Set (IntFormula P)} {φ : IntFormula P}
    (hnot : ¬ FProvable E S₀ φ) :
    ∃ T : Set (IntFormula P), S₀ ⊆ T ∧ IsFPrimeTheory E T ∧ φ ∉ T := by
  -- Step 1: Apply Zorn's lemma to the poset of non-proving extensions of `S₀`.
  let S : Set (Set (IntFormula P)) := {Δ | S₀ ⊆ Δ ∧ ¬ FProvable E Δ φ}
  have hS : S₀ ∈ S := ⟨Set.Subset.rfl, hnot⟩
  obtain ⟨T, _, hmax⟩ := zorn_subset_nonempty S (fun c hcS hc hne ↦ by
    refine ⟨⋃₀ c, ⟨?_, fun hp ↦ ?_⟩, fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨Δ₀, hΔ₀⟩ := hne
      exact (hcS hΔ₀).1.trans (Set.subset_sUnion_of_mem hΔ₀)
    · obtain ⟨cs, hsub, ht⟩ := FProvable.iff_exists_listConj.mp hp
      obtain ⟨Δ₀, hΔ₀⟩ := hne
      obtain ⟨Δ, hΔ, hcsΔ⟩ := exists_mem_chain_of_list hc hΔ₀ hsub
      exact (hcS hΔ).2 (FProvable.iff_exists_listConj.mpr ⟨cs, hcsΔ, ht⟩)) S₀ hS
  -- Step 2: Characterize membership in the maximal extension `T` via `FProvable.insert_iff_exists`.
  have hTS := hmax.prop
  have hmax_mem : ∀ a : IntFormula P,
      (∃ C, FProvable E T C ∧ FTheorem E ((a.and C).imp φ)) ∨ a ∈ T := by
    intro a
    by_cases ha : a ∈ T
    · exact Or.inr ha
    · left
      by_contra hno
      have hsub : T ⊂ insert a T := ⟨Set.subset_insert a T, fun h ↦ ha (h (Set.mem_insert a T))⟩
      have hmemS : insert a T ∈ S :=
        ⟨hTS.1.trans (Set.subset_insert a T), fun hp ↦ hno (FProvable.insert_iff_exists.mp hp)⟩
      exact hsub.ne (hmax.eq_of_ge hmemS hsub.le).symm
  -- Step 3: Deduce that `T` is a consistent prime theory avoiding `φ`.
  have htheory : IsFTheory E T := isFTheory_iff_fProvable.mpr fun ψ ↦ by
    refine ⟨fun hp ↦ ?_, fun hm ↦ .hyp hm⟩
    rcases hmax_mem ψ with ⟨C, hC, ht⟩ | hm
    · exact False.elim (hTS.2 (.weakMP (.andIntro hp hC) ht))
    · exact hm
  refine ⟨T, hTS.1, ⟨htheory, fun hbot ↦ ?_, fun a b hab ↦ ?_⟩, fun hφ ↦ hTS.2 (.hyp hφ)⟩
  · exact hTS.2 (.weakMP (.hyp hbot) (.axEFQ φ))
  · by_contra hno
    rw [not_or] at hno
    rcases hmax_mem a with ⟨C₁, hC₁, ht₁⟩ | ha
    · rcases hmax_mem b with ⟨C₂, hC₂, ht₂⟩ | hb
      · exact hTS.2 (.weakMP (.andIntro (.hyp hab) (.andIntro hC₁ hC₂))
          (fTheorem_disj_factor ht₁ ht₂))
      · exact hno.2 hb
    · exact hno.1 ha

private inductive FRelClosure {P : Type u} (E : Set (IntFormula P)) (Γ Δ : Set (IntFormula P)) :
    IntFormula P → Prop where
  | hyp {ψ} : ψ ∈ Δ → FRelClosure E Γ Δ ψ
  | thm {ψ} : FTheorem E ψ → FRelClosure E Γ Δ ψ
  | andIntro {x y} :
      FRelClosure E Γ Δ x → FRelClosure E Γ Δ y → FRelClosure E Γ Δ (x.and y)
  | relMP {x y} : FRelClosure E Γ Δ x → x.imp y ∈ Γ → FRelClosure E Γ Δ y

private lemma fRelClosure_witness {E Γ Δ : Set (IntFormula P)} (hΓ : IsFTheory E Γ)
    (hΔ : IsFTheory E Δ) (c ψ : IntFormula P) (h : FRelClosure E Γ (insert c Δ) ψ) :
    ∃ u ∈ Δ, (c.and u).imp ψ ∈ Γ := by
  induction h with
  | @hyp x hx =>
    rcases Set.mem_insert_iff.mp hx with rfl | hxΔ
    · exact ⟨IntFormula.top, hΔ.1 _ FTheorem.top, hΓ.1 _ (.axC1 x IntFormula.top)⟩
    · exact ⟨x, hxΔ, hΓ.1 _ (.axC2 c x)⟩
  | @thm x hx =>
    exact ⟨IntFormula.top, hΔ.1 _ FTheorem.top, hΓ.1 _ (.weakening (c.and IntFormula.top) hx)⟩
  | @andIntro x y _ _ ih₁ ih₂ =>
    obtain ⟨u₁, hu₁, h₁⟩ := ih₁
    obtain ⟨u₂, hu₂, h₂⟩ := ih₂
    have hm₁ : (c.and (u₁.and u₂)).imp x ∈ Γ :=
      hΓ.2.2 _ _ (FTheorem.imp_left x (fTheorem_and_left_proj c u₁ u₂)) h₁
    have hm₂ : (c.and (u₁.and u₂)).imp y ∈ Γ :=
      hΓ.2.2 _ _ (FTheorem.imp_left y (fTheorem_and_right_proj c u₁ u₂)) h₂
    exact ⟨u₁.and u₂, hΔ.2.1 _ _ hu₁ hu₂, hΓ.2.2 _ _ (.axConjImp _ x y) (hΓ.2.1 _ _ hm₁ hm₂)⟩
  | @relMP x y _ hxy ih =>
    obtain ⟨u, hu, h₁⟩ := ih
    exact ⟨u, hu, hΓ.2.2 _ _ (.axComp (c.and u) x y) (hΓ.2.1 _ _ h₁ hxy)⟩

/-- Relative prime-theory extension preserving canonical accessibility `Γ R T` when `Γ` is an
`IsFTheory`. -/
theorem exists_fPrimeTheory_rel_of_not_mem {Γ S₀ : Set (IntFormula P)} {φ : IntFormula P}
    (hΓ : IsFTheory E Γ) (hS₀ : IsFTheory E S₀)
    (hrel₀ : ∀ x y : IntFormula P, x.imp y ∈ Γ → x ∈ S₀ → y ∈ S₀) (hnot : φ ∉ S₀) :
    ∃ T : Set (IntFormula P), S₀ ⊆ T ∧ IsFPrimeTheory E T ∧
      (∀ x y : IntFormula P, x.imp y ∈ Γ → x ∈ T → y ∈ T) ∧ φ ∉ T := by
  -- Step 1: Apply Zorn's lemma to `Γ`-accessible theories extending `S₀` and avoiding `φ`.
  let S : Set (Set (IntFormula P)) :=
    {Δ | S₀ ⊆ Δ ∧ IsFTheory E Δ ∧ (∀ x y : IntFormula P, x.imp y ∈ Γ → x ∈ Δ → y ∈ Δ) ∧ φ ∉ Δ}
  have hS : S₀ ∈ S := ⟨Set.Subset.rfl, hS₀, hrel₀, hnot⟩
  obtain ⟨T, _, hmax⟩ := zorn_subset_nonempty S (fun c hcS hc hne ↦ by
    obtain ⟨Δ₀, hΔ₀⟩ := hne
    refine ⟨⋃₀ c, ⟨(hcS hΔ₀).1.trans (Set.subset_sUnion_of_mem hΔ₀), ?_, ?_, ?_⟩,
      fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
    · refine ⟨fun ψ ht ↦ Set.mem_sUnion.mpr ⟨Δ₀, hΔ₀, (hcS hΔ₀).2.1.1 ψ ht⟩,
        fun a b ⟨Δ₁, hΔ₁, ha⟩ ⟨Δ₂, hΔ₂, hb⟩ ↦ ?_,
        fun a b hab ⟨Δ₁, hΔ₁, ha⟩ ↦ Set.mem_sUnion.mpr ⟨Δ₁, hΔ₁, (hcS hΔ₁).2.1.2.2 a b hab ha⟩⟩
      rcases hc.total hΔ₁ hΔ₂ with hsub | hsub
      · exact Set.mem_sUnion.mpr ⟨Δ₂, hΔ₂, (hcS hΔ₂).2.1.2.1 a b (hsub ha) hb⟩
      · exact Set.mem_sUnion.mpr ⟨Δ₁, hΔ₁, (hcS hΔ₁).2.1.2.1 a b ha (hsub hb)⟩
    · intro x y hxy ⟨Δ₁, hΔ₁, hx⟩
      exact Set.mem_sUnion.mpr ⟨Δ₁, hΔ₁, (hcS hΔ₁).2.2.1 x y hxy hx⟩
    · rintro ⟨Δ₁, hΔ₁, hφ⟩
      exact (hcS hΔ₁).2.2.2 hφ) S₀ hS
  -- Step 2: Characterize non-membership in the maximal theory `T` via `FRelClosure`.
  have hTS := hmax.prop
  have hmax_mem : ∀ c : IntFormula P, c ∈ T ∨ FRelClosure E Γ (insert c T) φ := by
    intro c
    by_cases hc : c ∈ T
    · exact Or.inl hc
    · right
      by_contra hno
      let T' : Set (IntFormula P) := {ψ | FRelClosure E Γ (insert c T) ψ}
      have hsub : T ⊂ T' := ⟨fun x hx ↦ FRelClosure.hyp (Set.mem_insert_of_mem c hx),
        fun h ↦ hc (h (FRelClosure.hyp (Set.mem_insert c T)))⟩
      have hT'S : T' ∈ S := by
        refine ⟨hTS.1.trans hsub.1, ⟨fun ψ ht ↦ FRelClosure.thm ht,
          fun x y hx hy ↦ FRelClosure.andIntro hx hy,
          fun x y hxy hx ↦ FRelClosure.relMP hx (hΓ.1 _ hxy)⟩,
          fun x y hxy hx ↦ FRelClosure.relMP hx hxy, hno⟩
      exact hsub.ne (hmax.eq_of_ge hT'S hsub.le).symm
  -- Step 3: Verify consistency and primality of `T` via `fRelClosure_witness`.
  refine ⟨T, hTS.1, ⟨hTS.2.1, fun hbot ↦ ?_, fun a b hab ↦ ?_⟩, hTS.2.2.1, hTS.2.2.2⟩
  · exact hTS.2.2.2 (hTS.2.1.2.2 _ _ (.axEFQ φ) hbot)
  · by_contra hno
    rw [not_or] at hno
    rcases hmax_mem a with ha | ha_cl
    · exact hno.1 ha
    · rcases hmax_mem b with hb | hb_cl
      · exact hno.2 hb
      · obtain ⟨u₁, hu₁, h₁⟩ := fRelClosure_witness hΓ hTS.2.1 a φ ha_cl
        obtain ⟨u₂, hu₂, h₂⟩ := fRelClosure_witness hΓ hTS.2.1 b φ hb_cl
        have hm₁ : (a.and (u₁.and u₂)).imp φ ∈ Γ :=
          hΓ.2.2 _ _ (FTheorem.imp_left φ (fTheorem_and_left_proj a u₁ u₂)) h₁
        have hm₂ : (b.and (u₁.and u₂)).imp φ ∈ Γ :=
          hΓ.2.2 _ _ (FTheorem.imp_left φ (fTheorem_and_right_proj b u₁ u₂)) h₂
        have hdisj : ((a.and (u₁.and u₂)).or (b.and (u₁.and u₂))).imp φ ∈ Γ :=
          hΓ.2.2 _ _ (.axDisjImp _ _ φ) (hΓ.2.1 _ _ hm₁ hm₂)
        have hgoal : ((a.or b).and (u₁.and u₂)).imp φ ∈ Γ :=
          hΓ.2.2 _ _ (FTheorem.imp_left φ (fTheorem_or_and_distrib a b (u₁.and u₂))) hdisj
        exact hTS.2.2.2 (hTS.2.2.1 _ _ hgoal (hTS.2.1.2.1 _ _ hab (hTS.2.1.2.1 _ _ hu₁ hu₂)))

end Theories

/-! ### Canonical Rooted Kripke Model and Truth Lemma -/

section CanonicalModel

variable {P : Type u}

/-- Canonical Kripke world carrier: consistent prime $\mathsf{F}+E$-theories. -/
@[expose] def FCanonicalWorld (E : Set (IntFormula P)) : Type u :=
  {T : Set (IntFormula P) // IsFPrimeTheory E T}

/-- Canonical accessibility relation on `FCanonicalWorld E`: `Γ R Δ` iff for all `a → b ∈ Γ`,
`a ∈ Δ` implies `b ∈ Δ`. -/
@[expose] def fCanonicalRel (E : Set (IntFormula P)) :
    SetRel (FCanonicalWorld E) (FCanonicalWorld E) :=
  {p | ∀ a b : IntFormula P, a.imp b ∈ p.1.1 → a ∈ p.2.1 → b ∈ p.2.1}

/-- Membership criterion for `(Γ, Δ) ∈ fCanonicalRel E`. -/
@[simp, grind =]
lemma mem_fCanonicalRel_iff {E : Set (IntFormula P)} {Γ Δ : FCanonicalWorld E} :
    (Γ, Δ) ∈ fCanonicalRel E ↔ ∀ a b : IntFormula P, a.imp b ∈ Γ.1 → a ∈ Δ.1 → b ∈ Δ.1 :=
  Iff.rfl

/-- Canonical atomic valuation on `FCanonicalWorld E`: `Γ ∈ V₀ p ↔ var p ∈ Γ`. -/
@[expose] def fCanonicalVal0 (E : Set (IntFormula P)) (p : P) : Set (FCanonicalWorld E) :=
  {Γ | IntFormula.var p ∈ Γ.1}

/-- Membership criterion for `Γ ∈ fCanonicalVal0 E p`. -/
@[simp, grind =]
lemma mem_fCanonicalVal0_iff {E : Set (IntFormula P)} {p : P} {Γ : FCanonicalWorld E} :
    Γ ∈ fCanonicalVal0 E p ↔ IntFormula.var p ∈ Γ.1 :=
  Iff.rfl

/-- Canonical rooted Kripke frame `RootedFrame.withRoot (fCanonicalRel E)` on
`Option (FCanonicalWorld E)`. -/
@[expose] def fCanonicalFrame (E : Set (IntFormula P)) : RootedFrame (Option (FCanonicalWorld E)) :=
  RootedFrame.withRoot (fCanonicalRel E)

/-- Designated omniscient root of `fCanonicalFrame E` is `none`. -/
@[simp, grind =]
lemma fCanonicalFrame_root (E : Set (IntFormula P)) : (fCanonicalFrame E).root = none := rfl

/-- Canonical valuation `RootedFrame.withRootVal (fCanonicalVal0 E)` on
`Option (FCanonicalWorld E)`. -/
@[expose] def fCanonicalVal (E : Set (IntFormula P)) : P → Set (Option (FCanonicalWorld E)) :=
  RootedFrame.withRootVal (fCanonicalVal0 E)

/-- Truth Lemma on `FCanonicalWorld E`: `relForces` coincides with theory membership. -/
@[simp, grind =]
theorem relForces_fCanonicalRel_iff (E : Set (IntFormula P)) (Γ : FCanonicalWorld E)
    (φ : IntFormula P) :
    IntFormula.relForces (fCanonicalRel E) (fCanonicalVal0 E) Γ φ ↔ φ ∈ Γ.1 := by
  induction φ generalizing Γ with
  | var _ => rfl
  | bot => exact ⟨False.elim, fun hbot ↦ Γ.2.2.1 hbot⟩
  | and a b ih₁ ih₂ =>
    refine ⟨fun ⟨ha, hb⟩ ↦ Γ.2.1.2.1 a b ((ih₁ Γ).mp ha) ((ih₂ Γ).mp hb), fun hab ↦ ?_⟩
    exact ⟨(ih₁ Γ).mpr (Γ.2.1.2.2 _ _ (.axC1 a b) hab),
      (ih₂ Γ).mpr (Γ.2.1.2.2 _ _ (.axC2 a b) hab)⟩
  | or a b ih₁ ih₂ =>
    refine ⟨fun h ↦ h.elim (fun ha ↦ Γ.2.1.2.2 _ _ (.axD1 a b) ((ih₁ Γ).mp ha))
      (fun hb ↦ Γ.2.1.2.2 _ _ (.axD2 a b) ((ih₂ Γ).mp hb)), fun hab ↦ ?_⟩
    rcases Γ.2.2.2 a b hab with ha | hb
    exacts [Or.inl ((ih₁ Γ).mpr ha), Or.inr ((ih₂ Γ).mpr hb)]
  | imp a b ih₁ ih₂ =>
    constructor
    · intro hforce
      by_contra hab
      let S₀ : Set (IntFormula P) := {e | a.imp e ∈ Γ.1}
      have hS₀ : IsFTheory E S₀ := by
        refine ⟨fun e he ↦ Γ.2.1.1 (a.imp e) (.weakening a he),
          fun e₁ e₂ h₁ h₂ ↦ Γ.2.1.2.2 _ _ (.axConjImp a e₁ e₂) (Γ.2.1.2.1 _ _ h₁ h₂),
          fun e₁ e₂ h₁₂ h₁ ↦ Γ.2.1.2.2 _ _ (FTheorem.imp_right a h₁₂) h₁⟩
      have hrel₀ : ∀ x y : IntFormula P, x.imp y ∈ Γ.1 → x ∈ S₀ → y ∈ S₀ :=
        fun x y hxy hx ↦ Γ.2.1.2.2 _ _ (.axComp a x y) (Γ.2.1.2.1 _ _ hx hxy)
      obtain ⟨Δset, hSΔ, hΔprime, hrel, hbΔ⟩ :=
        exists_fPrimeTheory_rel_of_not_mem Γ.2.1 hS₀ hrel₀ hab
      let Δ : FCanonicalWorld E := ⟨Δset, hΔprime⟩
      have haΔ : a ∈ Δ.1 := hSΔ (Γ.2.1.1 (a.imp a) (.axId a))
      exact hbΔ ((ih₂ Δ).mp (hforce hrel ((ih₁ Δ).mpr haΔ)))
    · intro hab Δ hrel ha
      exact (ih₂ Δ).mpr (hrel a b hab ((ih₁ Δ).mp ha))

/-- Truth Lemma on the rooted canonical frame `fCanonicalFrame E`: forcing at `some Γ` coincides
with `φ ∈ Γ.1`. -/
@[simp, grind =]
theorem subForces_fCanonicalFrame_iff (E : Set (IntFormula P)) (Γ : FCanonicalWorld E)
    (φ : IntFormula P) :
    IntFormula.SubForces (fCanonicalFrame E) (fCanonicalVal E) (some Γ) φ ↔ φ ∈ Γ.1 :=
  (IntFormula.subForces_withRoot_some_iff (fCanonicalRel E) (fCanonicalVal0 E) Γ φ).trans
    (relForces_fCanonicalRel_iff E Γ φ)

end CanonicalModel

/-! ### Canonical Frame Properties, Consistency, and Strong Completeness -/

section Completeness

variable {P : Type u}

/-- When `fExtR P ⊆ E`, the canonical frame `fCanonicalFrame E` is reflexive. -/
theorem isRefl_fCanonicalFrame {E : Set (IntFormula P)} (hE : fExtR P ⊆ E) :
    (fCanonicalFrame E).IsRefl := by
  refine RootedFrame.isRefl_withRoot fun Γ ↦ ?_
  intro a b hab ha
  have hr : FTheorem E (axR a b) := .extra (hE ⟨a, b, rfl⟩)
  exact Γ.2.1.2.2 _ _ hr (Γ.2.1.2.1 _ _ ha hab)

private lemma isTrans_fCanonicalFrame_of_axT1 {E : Set (IntFormula P)}
    (ht1 : ∀ a b : IntFormula P, FTheorem E (axT1 a b (b.imp b))) :
    (fCanonicalFrame E).IsTrans := by
  refine RootedFrame.isTrans_withRoot fun Γ Δ Θ h₁ h₂ a b hab ha ↦ ?_
  have hmem : (b.imp b).imp (a.imp b) ∈ Γ.1 := Γ.2.1.2.2 _ _ (ht1 a b) hab
  have hbb : b.imp b ∈ Δ.1 := Δ.2.1.1 _ (.axId b)
  exact h₂ a b (h₁ _ _ hmem hbb) ha

/-- When `fExtT2 P ⊆ E`, the canonical frame `fCanonicalFrame E` is transitive. -/
theorem isTrans_fCanonicalFrame {E : Set (IntFormula P)} (hE : fExtT2 P ⊆ E) :
    (fCanonicalFrame E).IsTrans :=
  isTrans_fCanonicalFrame_of_axT1 fun a b ↦ (fTheorem_axT1_of_t2 a b (b.imp b)).mono hE

private lemma isPersistent_fCanonicalFrame_of_axP {E : Set (IntFormula P)}
    (hax : ∀ p : P, FTheorem E (axP p)) :
    (fCanonicalFrame E).IsPersistent (fCanonicalVal E) := by
  refine RootedFrame.isPersistent_withRoot fun p Γ Δ hp hrel ↦ ?_
  have htop : IntFormula.top ∈ Δ.1 := Δ.2.1.1 _ FTheorem.top
  exact hrel IntFormula.top (.var p) (Γ.2.1.2.2 _ _ (hax p) hp) htop

/-- When `fExtP P ⊆ E`, the canonical valuation `fCanonicalVal E` is persistent. -/
theorem isPersistent_fCanonicalFrame {E : Set (IntFormula P)} (hE : fExtP P ⊆ E) :
    (fCanonicalFrame E).IsPersistent (fCanonicalVal E) :=
  isPersistent_fCanonicalFrame_of_axP fun p ↦ .extra (hE ⟨p, rfl⟩)

private theorem fProvable_of_kripkeCountermodel {E : Set (IntFormula P)} {Γ : Set (IntFormula P)}
    {φ : IntFormula P} (h : ∀ T : FCanonicalWorld E, (∀ ψ ∈ Γ, ψ ∈ T.1) → φ ∈ T.1) :
    FProvable E Γ φ := by
  by_contra hnot
  obtain ⟨T, hΓT, hTprime, hφT⟩ := exists_fPrimeTheory_of_not_fProvable hnot
  exact hφT (h ⟨T, hTprime⟩ fun ψ hψ ↦ hΓT hψ)

/-- Strong completeness helper: if `(fCanonicalFrame E, fCanonicalVal E)` lies in `K`, then `K`
entailment implies `FProvable E`. -/
theorem fProvable_of_subKripkeEntails {E : Set (IntFormula P)}
    {K : ∀ {W : Type u}, RootedFrame W → (P → Set W) → Prop}
    (hcan : K (fCanonicalFrame E) (fCanonicalVal E))
    {Γ : Set (IntFormula P)} {φ : IntFormula P}
    (hent : IntFormula.SubKripkeEntails K Γ φ) : FProvable E Γ φ :=
  fProvable_of_kripkeCountermodel fun T hΓ ↦
    (subForces_fCanonicalFrame_iff E T φ).mp <|
      hent (fCanonicalFrame E) (fCanonicalVal E) hcan (some T) fun ψ hψ ↦
        (subForces_fCanonicalFrame_iff E T ψ).mpr (hΓ ψ hψ)

/-- Consistency of $\mathsf{F}$: `∅ ⊬_F ⊥`. -/
theorem not_fProvable_empty_bot : ¬ FProvable (∅ : Set (IntFormula P)) ∅ .bot := by
  intro h
  exact FProvable.entails (F := reflTransTwoFrame) (V := fun _ ↦ ∅)
    (fun _ hm ↦ False.elim hm) h false (fun _ hm ↦ False.elim hm)

/-- Soundness and strong completeness of $\mathsf{F}$ with respect to all rooted subintuitionistic
Kripke models. -/
theorem fProvable_empty_iff_kripkeEntails {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    FProvable (∅ : Set (IntFormula P)) Γ φ ↔
      IntFormula.SubKripkeEntails.{u, u} (fun _ _ ↦ True) Γ φ :=
  ⟨fun h _ _ _ _ w hΓ ↦ h.entails (fun _ hm ↦ False.elim hm) w hΓ,
   fProvable_of_subKripkeEntails trivial⟩

/-- Soundness and strong completeness of $\mathsf{FR}$ with respect to reflexive rooted Kripke
models. -/
theorem fProvable_fExtR_iff_kripkeEntails {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    FProvable (fExtR P) Γ φ ↔
      IntFormula.SubKripkeEntails.{u, u} (fun F _ ↦ F.IsRefl) Γ φ :=
  ⟨fun h _ _ V hrefl w hΓ ↦ h.entails (by
    rintro _ ⟨_, _, rfl⟩; exact subFrameValid_axR_of_isRefl hrefl _ _ V) w hΓ,
   fProvable_of_subKripkeEntails (isRefl_fCanonicalFrame Set.Subset.rfl)⟩

/-- Soundness and strong completeness of $\mathsf{FT}_2$ with respect to transitive rooted Kripke
models. -/
theorem fProvable_fExtT2_iff_kripkeEntails {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    FProvable (fExtT2 P) Γ φ ↔
      IntFormula.SubKripkeEntails.{u, u} (fun F _ ↦ F.IsTrans) Γ φ :=
  ⟨fun h _ _ V htrans w hΓ ↦ h.entails (by
    rintro _ ⟨_, _, _, rfl⟩; exact subFrameValid_axT2_of_isTrans htrans _ _ _ V) w hΓ,
   fProvable_of_subKripkeEntails (isTrans_fCanonicalFrame Set.Subset.rfl)⟩

/-- Soundness and strong completeness of $\mathsf{FT}_1$ with respect to transitive rooted Kripke
models. -/
theorem fProvable_fExtT1_iff_kripkeEntails {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    FProvable (fExtT1 P) Γ φ ↔
      IntFormula.SubKripkeEntails.{u, u} (fun F _ ↦ F.IsTrans) Γ φ := by
  refine ⟨fun h _ _ V htrans w hΓ ↦ h.entails (by
    rintro _ ⟨_, _, _, rfl⟩; exact subFrameValid_axT1_of_isTrans htrans _ _ _ V) w hΓ,
    fun hent ↦ ?_⟩
  obtain ⟨cs, hsub, ht⟩ :=
    FProvable.iff_exists_listConj.mp (fProvable_fExtT2_iff_kripkeEntails.mpr hent)
  exact FProvable.iff_exists_listConj.mpr ⟨cs, hsub, fTheorem_t1_iff_t2.mpr ht⟩

/-- Soundness and strong completeness of $\mathsf{FP}$ with respect to persistent rooted Kripke
models. -/
theorem fProvable_fExtP_iff_kripkeEntails {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    FProvable (fExtP P) Γ φ ↔
      IntFormula.SubKripkeEntails.{u, u} (fun F V ↦ F.IsPersistent V) Γ φ :=
  ⟨fun h _ _ _ hpers w hΓ ↦ h.entails (by
    rintro _ ⟨p, rfl⟩; exact trueIn_axP_iff_isPersistent.mpr hpers p) w hΓ,
   fProvable_of_subKripkeEntails (isPersistent_fCanonicalFrame Set.Subset.rfl)⟩

/-- Soundness and strong completeness of $\mathsf{FP}_T$ with respect to transitive persistent
rooted Kripke models. -/
theorem fProvable_fExtPT_iff_kripkeEntails {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    FProvable (fExtPT P) Γ φ ↔
      IntFormula.SubKripkeEntails.{u, u} (fun F V ↦ F.IsTrans ∧ F.IsPersistent V) Γ φ :=
  ⟨fun h _ _ _ ⟨ht, hp⟩ w hΓ ↦ h.entails (by
    rintro _ ⟨_, _, rfl⟩; exact trueIn_axPT_of_isTrans_isPersistent ht hp _ _) w hΓ,
   fProvable_of_subKripkeEntails
     ⟨isTrans_fCanonicalFrame_of_axT1 fun a b ↦ .extra ⟨a.imp b, b.imp b, rfl⟩,
      isPersistent_fCanonicalFrame_of_axP fun p ↦ .extra ⟨IntFormula.var p, IntFormula.top, rfl⟩⟩⟩

/-- Soundness and strong completeness of $\mathsf{FRT}$ with respect to reflexive transitive rooted
Kripke models. -/
theorem fProvable_fExtFRT_iff_kripkeEntails {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    FProvable (fExtFRT P) Γ φ ↔
      IntFormula.SubKripkeEntails.{u, u} (fun F _ ↦ F.IsRefl ∧ F.IsTrans) Γ φ :=
  ⟨fun h _ _ V ⟨hr, ht⟩ w hΓ ↦ h.entails (by
    rintro _ (⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩)
    exacts [subFrameValid_axR_of_isRefl hr _ _ V, subFrameValid_axT2_of_isTrans ht _ _ _ V]) w hΓ,
   fProvable_of_subKripkeEntails
     ⟨isRefl_fCanonicalFrame Set.subset_union_left,
      isTrans_fCanonicalFrame Set.subset_union_right⟩⟩

/-- Soundness and strong completeness of $\mathsf{FRP}$ with respect to reflexive persistent rooted
Kripke models. -/
theorem fProvable_fExtFRP_iff_kripkeEntails {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    FProvable (fExtFRP P) Γ φ ↔
      IntFormula.SubKripkeEntails.{u, u} (fun F V ↦ F.IsRefl ∧ F.IsPersistent V) Γ φ :=
  ⟨fun h _ _ V ⟨hr, hp⟩ w hΓ ↦ h.entails (by
    rintro _ (⟨_, _, rfl⟩ | ⟨p, rfl⟩)
    exacts [subFrameValid_axR_of_isRefl hr _ _ V, trueIn_axP_iff_isPersistent.mpr hp p]) w hΓ,
   fProvable_of_subKripkeEntails
     ⟨isRefl_fCanonicalFrame Set.subset_union_left,
      isPersistent_fCanonicalFrame Set.subset_union_right⟩⟩

end Completeness

end Subintuitionistic
