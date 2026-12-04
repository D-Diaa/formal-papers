module

public import PaperLib.Logic.NonClassical.Subintuitionistic.Neighborhood

import Mathlib.Order.Zorn

/-!
# Strong Neighborhood Completeness for $\mathsf{WF}$ and Its Extensions

Formalizes the finite-conjunction deduction and weak deduction theorems for $\mathsf{WF}+E$
(`WFProvable.iff_exists_listConj`, `wfProvable_singleton_iff`), Zorn prime-theory extension
(`exists_wfPrimeTheory_of_not_wfProvable`), the canonical root valuation $g_{\mathrm{sat}}$
(`gSat`, `wfTruth`), the standard canonical neighborhood frame (`wfCanonicalNbFrame`) for
$\mathsf{WF}$, the general canonical neighborhood frame (`wfCanonicalGeneralFrame`) for extensions
$\mathsf{WF}+E$, the Truth Lemma (`nbForces_wfCanonicalGeneralFrame_iff`), and soundness and
strong completeness for $\mathsf{WF}$ (with respect to standard neighborhood frames) and
$\mathsf{WF}+E$ (with respect to full admissible general neighborhood frames satisfying $E$).

## Main declarations

- `Subintuitionistic.WFProvable.iff_exists_listConj`,
  `Subintuitionistic.wfProvable_singleton_iff`,
  `Subintuitionistic.WFProvable.insert_iff_exists`: finite-conjunction and weak deduction theorems.
- `Subintuitionistic.IsWFTheory`, `Subintuitionistic.IsWFPrimeTheory`,
  `Subintuitionistic.isWFTheory_iff_wfProvable`,
  `Subintuitionistic.exists_wfPrimeTheory_of_not_wfProvable`: $\mathsf{WF}$-theories and Zorn
  extension.
- `Subintuitionistic.WFCanonicalWorld`, `Subintuitionistic.gSat`, `Subintuitionistic.wfTruth`,
  `Subintuitionistic.wfTruth_subset_iff`, `Subintuitionistic.wfCanonicalGeneralFrame`,
  `Subintuitionistic.wfCanonicalNbFrame`, `Subintuitionistic.wfCanonicalVal`,
  `Subintuitionistic.nbForces_wfCanonicalGeneralFrame_iff`.
- `Subintuitionistic.not_wfProvable_empty_bot`,
  `Subintuitionistic.wfProvable_empty_iff_nbEntails_standard`,
  `Subintuitionistic.wfProvable_iff_nbEntails`.
-/

@[expose] public section

universe u

namespace Subintuitionistic

section WFDeduction

variable {P : Type u} {E : Set WFExt} {Γ : Set (IntFormula P)}

private lemma wfTheorem_listConj_append_left (cs₁ cs₂ : List (IntFormula P)) :
    WFTheorem E
      ((PaperLib.IntFormula.listConj (cs₁ ++ cs₂)).imp
        (PaperLib.IntFormula.listConj cs₁)) := by
  induction cs₁ with
  | nil => exact .weakening _ (WFTheorem.top P)
  | cons a rest ih =>
    simp only [List.cons_append, PaperLib.IntFormula.listConj_cons]
    exact .impConj (.axC1 a _) (.impTrans (.axC2 a _) ih)

private lemma wfTheorem_listConj_append_right (cs₁ cs₂ : List (IntFormula P)) :
    WFTheorem E
      ((PaperLib.IntFormula.listConj (cs₁ ++ cs₂)).imp
        (PaperLib.IntFormula.listConj cs₂)) := by
  induction cs₁ with
  | nil => exact .axId _
  | cons a rest ih =>
    simp only [List.cons_append, PaperLib.IntFormula.listConj_cons]
    exact .impTrans (.axC2 a _) ih

private lemma wfProvable_listConj {cs : List (IntFormula P)} (h : ∀ c ∈ cs, c ∈ Γ) :
    WFProvable E Γ (PaperLib.IntFormula.listConj cs) := by
  induction cs with
  | nil => exact .thm (WFTheorem.top P)
  | cons a rest ih =>
    exact .andIntro (.hyp (h a (by simp))) (ih fun c hc ↦ h c (by simp [hc]))

/-- Weak Deduction Theorem for $\mathsf{WF}+E$: `{a} ⊢ φ ↔ ∅ ⊢ a → φ`. -/
theorem wfProvable_singleton_iff {a φ : IntFormula P} :
    WFProvable E {a} φ ↔ WFTheorem E (a.imp φ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ .weakMP (.hyp (Set.mem_singleton a)) h⟩
  induction h with
  | hyp hm =>
    cases Set.mem_singleton_iff.mp hm
    exact .axId a
  | thm ht => exact .weakening a ht
  | andIntro _ _ ih₁ ih₂ => exact .impConj ih₁ ih₂
  | weakMP _ ht ih => exact .impTrans ih ht

/-- Finite-conjunction deduction characterization of `WFProvable E Γ φ`. -/
theorem WFProvable.iff_exists_listConj {φ : IntFormula P} :
    WFProvable E Γ φ ↔
      ∃ cs : List (IntFormula P),
        (∀ c ∈ cs, c ∈ Γ) ∧ WFTheorem E ((PaperLib.IntFormula.listConj cs).imp φ) := by
  refine ⟨fun h ↦ ?_, fun ⟨cs, hsub, ht⟩ ↦ .weakMP (wfProvable_listConj hsub) ht⟩
  induction h with
  | @hyp θ hm =>
    exact ⟨[θ], fun c hc ↦ by simp only [List.mem_singleton] at hc; exact hc ▸ hm,
      .axC1 θ IntFormula.top⟩
  | @thm θ ht => exact ⟨[], fun _ hc ↦ by simp at hc, .weakening IntFormula.top ht⟩
  | andIntro _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨cs₁, h₁, t₁⟩
    rcases ih₂ with ⟨cs₂, h₂, t₂⟩
    refine ⟨cs₁ ++ cs₂, fun c hc ↦ ?_, .impConj
      (.impTrans (wfTheorem_listConj_append_left cs₁ cs₂) t₁)
      (.impTrans (wfTheorem_listConj_append_right cs₁ cs₂) t₂)⟩
    rcases List.mem_append.mp hc with hc₁ | hc₂
    exacts [h₁ c hc₁, h₂ c hc₂]
  | weakMP _ ht ih =>
    rcases ih with ⟨cs, hsub, t⟩
    exact ⟨cs, hsub, .impTrans t ht⟩

private lemma wfTheorem_and_listConj_subset_insert (a : IntFormula P)
    {cs' : List (IntFormula P)} (h : ∀ c ∈ cs', c ∈ insert a Γ) :
    ∃ cs : List (IntFormula P), (∀ c ∈ cs, c ∈ Γ) ∧
      WFTheorem E
        ((a.and (PaperLib.IntFormula.listConj cs)).imp
          (PaperLib.IntFormula.listConj cs')) := by
  induction cs' with
  | nil => exact ⟨[], fun _ hc ↦ by simp at hc, .axC2 a IntFormula.top⟩
  | cons c rest ih =>
    obtain ⟨cs_r, hcs_r, ht_r⟩ := ih fun x hx ↦ h x (by simp [hx])
    rcases Set.mem_insert_iff.mp (h c (by simp)) with rfl | hcΓ
    · exact ⟨cs_r, hcs_r, .impConj (.axC1 c _) ht_r⟩
    · refine ⟨c :: cs_r, fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        exacts [hcΓ, hcs_r x hx']
      · simp only [PaperLib.IntFormula.listConj_cons]
        have h1 : WFTheorem E ((a.and (c.and (PaperLib.IntFormula.listConj cs_r))).imp c) :=
          .impTrans (.axC2 a _) (.axC1 c _)
        have h2 : WFTheorem E
            ((a.and (c.and (PaperLib.IntFormula.listConj cs_r))).imp
              (a.and (PaperLib.IntFormula.listConj cs_r))) :=
          .impConj (.axC1 a _) (.impTrans (.axC2 a _) (.axC2 c _))
        exact .impConj h1 (.impTrans h2 ht_r)

/-- Insertion characterization for `WFProvable`: `insert a Γ ⊢ φ` iff some `Γ`-provable formula
`C` satisfies `∅ ⊢ (a ∧ C) → φ`. -/
theorem WFProvable.insert_iff_exists {a φ : IntFormula P} :
    WFProvable E (insert a Γ) φ ↔
      ∃ C : IntFormula P, WFProvable E Γ C ∧ WFTheorem E ((a.and C).imp φ) := by
  refine ⟨fun h ↦ ?_, fun ⟨C, hC, ht⟩ ↦ ?_⟩
  · rcases WFProvable.iff_exists_listConj.mp h with ⟨cs', hsub', ht'⟩
    obtain ⟨cs, hsub, ht_and⟩ := wfTheorem_and_listConj_subset_insert a hsub'
    exact ⟨PaperLib.IntFormula.listConj cs, wfProvable_listConj hsub, .impTrans ht_and ht'⟩
  · exact .weakMP
      (.andIntro (.hyp (Set.mem_insert a Γ)) (hC.mono Set.Subset.rfl (Set.subset_insert a Γ))) ht

end WFDeduction

/-! ### $\mathsf{WF}$-Theories, Prime Theories, and Zorn Extension -/

section WFTheories

variable {P : Type u} {E : Set WFExt}

/-- A $\mathsf{WF}+E$-theory is a formula set containing all theorems and closed under conjunction
and provable implication. -/
def IsWFTheory (E : Set WFExt) (T : Set (IntFormula P)) : Prop :=
  (∀ φ : IntFormula P, WFTheorem E φ → φ ∈ T) ∧
    (∀ a b : IntFormula P, a ∈ T → b ∈ T → a.and b ∈ T) ∧
    (∀ a b : IntFormula P, WFTheorem E (a.imp b) → a ∈ T → b ∈ T)

/-- Definitional unfolding of `Subintuitionistic.IsWFTheory`. -/
lemma isWFTheory_def (E : Set WFExt) (T : Set (IntFormula P)) :
    IsWFTheory E T = ((∀ φ : IntFormula P, WFTheorem E φ → φ ∈ T) ∧
      (∀ a b : IntFormula P, a ∈ T → b ∈ T → a.and b ∈ T) ∧
      (∀ a b : IntFormula P, WFTheorem E (a.imp b) → a ∈ T → b ∈ T)) := rfl

/-- A consistent prime $\mathsf{WF}+E$-theory is an `IsWFTheory` avoiding `⊥` with the
disjunction property. -/
def IsWFPrimeTheory (E : Set WFExt) (T : Set (IntFormula P)) : Prop :=
  IsWFTheory E T ∧ IntFormula.bot ∉ T ∧
    (∀ a b : IntFormula P, a.or b ∈ T → a ∈ T ∨ b ∈ T)

/-- Definitional unfolding of `Subintuitionistic.IsWFPrimeTheory`. -/
lemma isWFPrimeTheory_def (E : Set WFExt) (T : Set (IntFormula P)) :
    IsWFPrimeTheory E T = (IsWFTheory E T ∧ IntFormula.bot ∉ T ∧
      (∀ a b : IntFormula P, a.or b ∈ T → a ∈ T ∨ b ∈ T)) := rfl

/-- `T` is an `IsWFTheory` if and only if `WFProvable E T φ ↔ φ ∈ T` for every formula `φ`. -/
theorem isWFTheory_iff_wfProvable {T : Set (IntFormula P)} :
    IsWFTheory E T ↔ ∀ φ : IntFormula P, WFProvable E T φ ↔ φ ∈ T := by
  refine ⟨fun ⟨hthm, hand, hmp⟩ φ ↦ ⟨fun h ↦ ?_, fun hm ↦ .hyp hm⟩, fun h ↦ ?_⟩
  · induction h with
    | hyp hm => exact hm
    | thm ht => exact hthm _ ht
    | andIntro _ _ ih₁ ih₂ => exact hand _ _ ih₁ ih₂
    | weakMP _ ht ih => exact hmp _ _ ht ih
  · refine ⟨fun φ ht ↦ (h φ).mp (.thm ht),
      fun a b ha hb ↦ (h (a.and b)).mp (.andIntro (.hyp ha) (.hyp hb)),
      fun a b hab ha ↦ (h b).mp (.weakMP (.hyp ha) hab)⟩

private lemma exists_mem_chain_of_list_wf {α : Type*} {c : Set (Set α)} (hc : IsChain (· ⊆ ·) c)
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

private lemma wfTheorem_disj_factor {a b c₁ c₂ φ : IntFormula P}
    (ht₁ : WFTheorem E ((a.and c₁).imp φ)) (ht₂ : WFTheorem E ((b.and c₂).imp φ)) :
    WFTheorem E (((a.or b).and (c₁.and c₂)).imp φ) := by
  have ha_c : WFTheorem E ((a.and (c₁.and c₂)).imp φ) :=
    .impTrans (.impConj (.axC1 a _) (.impTrans (.axC2 a _) (.axC1 c₁ c₂))) ht₁
  have hb_c : WFTheorem E ((b.and (c₁.and c₂)).imp φ) :=
    .impTrans (.impConj (.axC1 b _) (.impTrans (.axC2 b _) (.axC2 c₁ c₂))) ht₂
  have hswap : WFTheorem E (((a.or b).and (c₁.and c₂)).imp ((c₁.and c₂).and (a.or b))) :=
    .impConj (.axC2 _ _) (.axC1 _ _)
  have hdisj : WFTheorem E ((((c₁.and c₂).and a).or ((c₁.and c₂).and b)).imp φ) :=
    .disjImp
      (.impTrans (.impConj (.axC2 _ a) (.axC1 _ a)) ha_c)
      (.impTrans (.impConj (.axC2 _ b) (.axC1 _ b)) hb_c)
  exact .impTrans hswap (.impTrans (.axDist (c₁.and c₂) a b) hdisj)

/-- Zorn prime-theory extension lemma: if `S₀ ⊬_{WF+E} φ`, there exists a consistent prime
$\mathsf{WF}+E$-theory `T ⊇ S₀` with `φ ∉ T`. -/
theorem exists_wfPrimeTheory_of_not_wfProvable {S₀ : Set (IntFormula P)} {φ : IntFormula P}
    (hnot : ¬ WFProvable E S₀ φ) :
    ∃ T : Set (IntFormula P), S₀ ⊆ T ∧ IsWFPrimeTheory E T ∧ φ ∉ T := by
  let S : Set (Set (IntFormula P)) := {Δ | S₀ ⊆ Δ ∧ ¬ WFProvable E Δ φ}
  have hS : S₀ ∈ S := ⟨Set.Subset.rfl, hnot⟩
  obtain ⟨T, _, hmax⟩ := zorn_subset_nonempty S (fun c hcS hc hne ↦ by
    refine ⟨⋃₀ c, ⟨?_, fun hp ↦ ?_⟩, fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨Δ₀, hΔ₀⟩ := hne
      exact (hcS hΔ₀).1.trans (Set.subset_sUnion_of_mem hΔ₀)
    · obtain ⟨cs, hsub, ht⟩ := (WFProvable.iff_exists_listConj (E := E)).mp hp
      obtain ⟨Δ₀, hΔ₀⟩ := hne
      obtain ⟨Δ, hΔ, hcsΔ⟩ := exists_mem_chain_of_list_wf hc hΔ₀ hsub
      exact (hcS hΔ).2 (WFProvable.iff_exists_listConj.mpr ⟨cs, hcsΔ, ht⟩)) S₀ hS
  have hTS := hmax.prop
  have hmax_mem : ∀ a : IntFormula P,
      (∃ C, WFProvable E T C ∧ WFTheorem E ((a.and C).imp φ)) ∨ a ∈ T := by
    intro a
    by_cases ha : a ∈ T
    · exact Or.inr ha
    · left
      by_contra hno
      have hsub : T ⊂ insert a T := ⟨Set.subset_insert a T, fun h ↦ ha (h (Set.mem_insert a T))⟩
      have hmemS : insert a T ∈ S :=
        ⟨hTS.1.trans (Set.subset_insert a T), fun hp ↦ hno (WFProvable.insert_iff_exists.mp hp)⟩
      exact hsub.ne (hmax.eq_of_ge hmemS hsub.le).symm
  have htheory : IsWFTheory E T := isWFTheory_iff_wfProvable.mpr fun ψ ↦ by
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
          (wfTheorem_disj_factor ht₁ ht₂))
      · exact hno.2 hb
    · exact hno.1 ha

end WFTheories

/-! ### Canonical Neighborhood Models, $g_{\mathrm{sat}}$, and Truth Lemma -/

section CanonicalNeighborhoodModel

/-- Canonical neighborhood world carrier: consistent prime $\mathsf{WF}+E$-theories. -/
def WFCanonicalWorld (P : Type u) (E : Set WFExt) : Type u :=
  {T : Set (IntFormula P) // IsWFPrimeTheory E T}

/-- Root satisfaction predicate `gSat P E φ` defining truth at the omniscient root `none`. -/
def gSat (P : Type u) (E : Set WFExt) : IntFormula P → Prop
  | .var _ => False
  | .bot => False
  | .and a b => gSat P E a ∧ gSat P E b
  | .or a b => gSat P E a ∨ gSat P E b
  | .imp a b => (gSat P E a → gSat P E b) ∧ ∀ T : WFCanonicalWorld P E, a ∈ T.1 → b ∈ T.1

/-- Canonical truth set `wfTruth P E φ` in `Option (WFCanonicalWorld P E)`. -/
def wfTruth (P : Type u) (E : Set WFExt) (φ : IntFormula P) :
    Set (Option (WFCanonicalWorld P E)) :=
  {x | match x with | none => gSat P E φ | some T => φ ∈ T.1}

/-- Membership of `none` in `wfTruth P E φ` is `gSat P E φ`. -/
@[simp, grind =] lemma none_mem_wfTruth (P : Type u) (E : Set WFExt) (φ : IntFormula P) :
    (none : Option (WFCanonicalWorld P E)) ∈ wfTruth P E φ ↔ gSat P E φ := Iff.rfl

/-- Membership of `some T` in `wfTruth P E φ` is `φ ∈ T.1`. -/
@[simp, grind =] lemma some_mem_wfTruth (P : Type u) (E : Set WFExt) (T : WFCanonicalWorld P E)
    (φ : IntFormula P) : (some T : Option (WFCanonicalWorld P E)) ∈ wfTruth P E φ ↔ φ ∈ T.1 :=
  Iff.rfl

/-- `wfTruth P E bot` is `∅`. -/
@[simp, grind =] theorem wfTruth_bot (P : Type u) (E : Set WFExt) :
    wfTruth P E .bot = ∅ := by
  ext x; cases x with | none => exact iff_of_false id id | some T => exact iff_of_false T.2.2.1 id

/-- `wfTruth P E (a.and b)` equals `wfTruth P E a ∩ wfTruth P E b`. -/
@[simp, grind =] theorem wfTruth_and (P : Type u) (E : Set WFExt) (a b : IntFormula P) :
    wfTruth P E (a.and b) = wfTruth P E a ∩ wfTruth P E b := by
  ext x
  cases x with
  | none => rfl
  | some T =>
    exact ⟨fun hab ↦ ⟨T.2.1.2.2 _ _ (.axC1 a b) hab, T.2.1.2.2 _ _ (.axC2 a b) hab⟩,
      fun ⟨ha, hb⟩ ↦ T.2.1.2.1 a b ha hb⟩

/-- `wfTruth P E (a.or b)` equals `wfTruth P E a ∪ wfTruth P E b`. -/
@[simp, grind =] theorem wfTruth_or (P : Type u) (E : Set WFExt) (a b : IntFormula P) :
    wfTruth P E (a.or b) = wfTruth P E a ∪ wfTruth P E b := by
  ext x
  cases x with
  | none => rfl
  | some T =>
    exact ⟨T.2.2.2 a b, fun h ↦ h.elim (T.2.1.2.2 _ _ (.axD1 a b)) (T.2.1.2.2 _ _ (.axD2 a b))⟩

private lemma wfTheorem_imp_iff_forall_prime {P : Type u} {E : Set WFExt} {a b : IntFormula P} :
    WFTheorem E (a.imp b) ↔ ∀ T : WFCanonicalWorld P E, a ∈ T.1 → b ∈ T.1 := by
  refine ⟨fun hab T ha ↦ T.2.1.2.2 a b hab ha, fun h ↦ ?_⟩
  by_contra hnot
  have hnotp : ¬ WFProvable E {a} b := fun hp ↦ hnot (wfProvable_singleton_iff.mp hp)
  obtain ⟨T, haT, hTprime, hbT⟩ := exists_wfPrimeTheory_of_not_wfProvable hnotp
  exact hbT (h ⟨T, hTprime⟩ (haT (Set.mem_singleton a)))

private lemma gSat_of_wfTheorem {P : Type u} {E : Set WFExt} {φ : IntFormula P}
    (h : WFTheorem E φ) : gSat P E φ := by
  induction h with
  | axD1 x y =>
    exact ⟨fun hx ↦ Or.inl hx, fun T hx ↦ T.2.1.2.2 _ _ (.axD1 x y) hx⟩
  | axD2 x y =>
    exact ⟨fun hy ↦ Or.inr hy, fun T hy ↦ T.2.1.2.2 _ _ (.axD2 x y) hy⟩
  | axC1 x y =>
    exact ⟨fun h ↦ h.1, fun T hxy ↦ T.2.1.2.2 _ _ (.axC1 x y) hxy⟩
  | axC2 x y =>
    exact ⟨fun h ↦ h.2, fun T hxy ↦ T.2.1.2.2 _ _ (.axC2 x y) hxy⟩
  | axDist x y z =>
    refine ⟨fun ⟨hx, hyz⟩ ↦ hyz.imp (fun hy ↦ ⟨hx, hy⟩) (fun hz ↦ ⟨hx, hz⟩),
      fun T h ↦ T.2.1.2.2 _ _ (.axDist x y z) h⟩
  | axEFQ x =>
    exact ⟨False.elim, fun T h ↦ T.2.1.2.2 _ _ (.axEFQ x) h⟩
  | axId x => exact ⟨id, fun _ hx ↦ hx⟩
  | andIntro _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | mp _ _ ih₁ ih₂ => exact ih₂.1 ih₁
  | weakening y ha ih => exact ⟨fun _ ↦ ih, fun T _ ↦ T.2.1.1 _ ha⟩
  | @impConj x y z h₁ h₂ ih₁ ih₂ =>
    exact ⟨fun hx ↦ ⟨ih₁.1 hx, ih₂.1 hx⟩,
      fun T hx ↦ T.2.1.2.1 y z (T.2.1.2.2 _ _ h₁ hx) (T.2.1.2.2 _ _ h₂ hx)⟩
  | @disjImp x y z h₁ h₂ ih₁ ih₂ =>
    exact ⟨fun hxy ↦ hxy.elim ih₁.1 ih₂.1, fun T hxy ↦ (T.2.2.2 x y hxy).elim
      (T.2.1.2.2 _ _ h₁) (T.2.1.2.2 _ _ h₂)⟩
  | @impTrans x y z h₁ h₂ ih₁ ih₂ =>
    exact ⟨fun hx ↦ ih₂.1 (ih₁.1 hx), fun T hx ↦ T.2.1.2.2 _ _ h₂ (T.2.1.2.2 _ _ h₁ hx)⟩
  | @impCongr x y z u h₁ h₂ ih₁ ih₂ =>
    have hxy : gSat P E x ↔ gSat P E y := ⟨ih₁.1.1, ih₁.2.1⟩
    have hzu : gSat P E z ↔ gSat P E u := ⟨ih₂.1.1, ih₂.2.1⟩
    have hxT : ∀ T : WFCanonicalWorld P E, x ∈ T.1 ↔ y ∈ T.1 :=
      fun T ↦ ⟨fun hx ↦ T.2.1.2.2 _ _ h₁.and_elim_left hx,
        fun hy ↦ T.2.1.2.2 _ _ h₁.and_elim_right hy⟩
    have hzT : ∀ T : WFCanonicalWorld P E, z ∈ T.1 ↔ u ∈ T.1 :=
      fun T ↦ ⟨fun hz ↦ T.2.1.2.2 _ _ h₂.and_elim_left hz,
        fun hu ↦ T.2.1.2.2 _ _ h₂.and_elim_right hu⟩
    have hcong := WFTheorem.impCongr h₁ h₂
    refine ⟨⟨fun ⟨hf, hT⟩ ↦ ⟨fun hy ↦ hzu.mp (hf (hxy.mpr hy)),
      fun T hy ↦ (hzT T).mp (hT T ((hxT T).mpr hy))⟩,
      fun T hxz ↦ T.2.1.2.2 _ _ hcong.and_elim_left hxz⟩,
      ⟨fun ⟨hf, hT⟩ ↦ ⟨fun hx ↦ hzu.mpr (hf (hxy.mp hx)),
        fun T hx ↦ (hzT T).mpr (hT T ((hxT T).mp hx))⟩,
        fun T hyu ↦ T.2.1.2.2 _ _ hcong.and_elim_right hyu⟩⟩
  | axI hm x y z =>
    exact ⟨fun ⟨hxy, hyz⟩ ↦ ⟨fun hx ↦ hyz.1 (hxy.1 hx), fun T hx ↦ hyz.2 T (hxy.2 T hx)⟩,
      fun T h ↦ T.2.1.2.2 _ _ (.axI hm x y z) h⟩
  | axC hm x y z =>
    exact ⟨fun ⟨hxy, hxz⟩ ↦ ⟨fun hx ↦ ⟨hxy.1 hx, hxz.1 hx⟩,
        fun T hx ↦ T.2.1.2.1 y z (hxy.2 T hx) (hxz.2 T hx)⟩,
      fun T h ↦ T.2.1.2.2 _ _ (.axC hm x y z) h⟩
  | axD hm x y z =>
    exact ⟨fun ⟨hxz, hyz⟩ ↦ ⟨fun hxy ↦ hxy.elim hxz.1 hyz.1,
        fun T hxy ↦ (T.2.2.2 x y hxy).elim (hxz.2 T) (hyz.2 T)⟩,
      fun T h ↦ T.2.1.2.2 _ _ (.axD hm x y z) h⟩
  | axCHat hm x y z =>
    exact ⟨fun hxyz ↦ ⟨⟨fun hx ↦ (hxyz.1 hx).1, fun T hx ↦ T.2.1.2.2 _ _ (.axC1 y z) (hxyz.2 T hx)⟩,
        ⟨fun hx ↦ (hxyz.1 hx).2, fun T hx ↦ T.2.1.2.2 _ _ (.axC2 y z) (hxyz.2 T hx)⟩⟩,
      fun T h ↦ T.2.1.2.2 _ _ (.axCHat hm x y z) h⟩
  | axDHat hm x y z =>
    exact ⟨fun hxyz ↦ ⟨⟨fun hx ↦ hxyz.1 (Or.inl hx),
          fun T hx ↦ hxyz.2 T (T.2.1.2.2 _ _ (.axD1 x y) hx)⟩,
        ⟨fun hy ↦ hxyz.1 (Or.inr hy),
          fun T hy ↦ hxyz.2 T (T.2.1.2.2 _ _ (.axD2 x y) hy)⟩⟩,
      fun T h ↦ T.2.1.2.2 _ _ (.axDHat hm x y z) h⟩
  | axNb hm x y =>
    exact ⟨⟨fun hxy ↦ ⟨fun hx ↦ ⟨hx, hxy.1 hx⟩, fun T hx ↦ T.2.1.2.1 x y hx (hxy.2 T hx)⟩,
        fun T h ↦ T.2.1.2.2 _ _ ((WFTheorem.axNb hm x y).and_elim_left) h⟩,
      ⟨fun hxy ↦ ⟨fun hx ↦ (hxy.1 hx).2, fun T hx ↦ T.2.1.2.2 _ _ (.axC2 x y) (hxy.2 T hx)⟩,
        fun T h ↦ T.2.1.2.2 _ _ ((WFTheorem.axNb hm x y).and_elim_right) h⟩⟩
  | axCW hm x y z =>
    exact ⟨fun hxy ↦ ⟨fun ⟨hz, hx⟩ ↦ ⟨hz, hxy.1 hx⟩,
        fun T hzx ↦ T.2.1.2.1 z y (T.2.1.2.2 _ _ (.axC1 z x) hzx)
          (hxy.2 T (T.2.1.2.2 _ _ (.axC2 z x) hzx))⟩,
      fun T h ↦ T.2.1.2.2 _ _ (.axCW hm x y z) h⟩
  | @ruleN hm a b c d h1 h2 h3 h4 ih1 ih2 ih3 ih4 =>
    have hnr := WFTheorem.ruleN hm h1 h2 h3 h4
    have g_iff : (gSat P E a → gSat P E b) ↔ (gSat P E c → gSat P E d) := by
      constructor
      · intro hab hc
        rcases ih2.1 hc with ha | hd
        · exact ih4.1 ⟨ha, hc, hab ha⟩
        · exact hd
      · intro hcd ha
        rcases ih1.1 ha with hb | hc
        · exact hb
        · exact ih3.1 ⟨ha, hc, hcd hc⟩
    have t_iff : (∀ T : WFCanonicalWorld P E, a ∈ T.1 → b ∈ T.1) ↔
        (∀ T : WFCanonicalWorld P E, c ∈ T.1 → d ∈ T.1) := by
      rw [← wfTheorem_imp_iff_forall_prime, ← wfTheorem_imp_iff_forall_prime]
      exact ⟨fun hab ↦ .mp hab hnr.and_elim_left, fun hcd ↦ .mp hcd hnr.and_elim_right⟩
    exact ⟨⟨fun ⟨hg, ht⟩ ↦ ⟨g_iff.mp hg, t_iff.mp ht⟩,
        fun T hab ↦ T.2.1.2.2 _ _ hnr.and_elim_left hab⟩,
      ⟨fun ⟨hg, ht⟩ ↦ ⟨g_iff.mpr hg, t_iff.mpr ht⟩,
        fun T hcd ↦ T.2.1.2.2 _ _ hnr.and_elim_right hcd⟩⟩
  | @ruleN2 hm a b c d h1 h2 ih1 ih2 =>
    have hnr := WFTheorem.ruleN2 hm h1 h2
    refine ⟨fun ⟨hg, ht⟩ ↦ ⟨fun hc ↦ ?_, fun T hc ↦ ?_⟩, fun T hab ↦ T.2.1.2.2 _ _ hnr hab⟩
    · rcases ih1.1 hc with ha | hd
      · exact ih2.1 ⟨ha, hc, hg ha⟩
      · exact hd
    · have hab : WFTheorem E (a.imp b) := wfTheorem_imp_iff_forall_prime.mpr ht
      exact T.2.1.2.2 _ _ (.mp hab hnr) hc

/-- Key canonical inclusion equivalence:
`wfTruth P E a ⊆ wfTruth P E b ↔ WFTheorem E (a.imp b)`. -/
theorem wfTruth_subset_iff {P : Type u} {E : Set WFExt} {a b : IntFormula P} :
    wfTruth P E a ⊆ wfTruth P E b ↔ WFTheorem E (a.imp b) := by
  refine ⟨fun hsub ↦ wfTheorem_imp_iff_forall_prime.mpr fun T ha ↦ @hsub (some T) ha,
    fun hab x hx ↦ ?_⟩
  cases x with
  | none =>
    have hg := gSat_of_wfTheorem hab
    exact hg.1 hx
  | some T => exact T.2.1.2.2 a b hab hx

/-- Canonical general neighborhood frame `wfCanonicalGeneralFrame P E` for any extension `E`. -/
def wfCanonicalGeneralFrame (P : Type u) (E : Set WFExt) :
    GeneralNbFrame (Option (WFCanonicalWorld P E)) where
  root := none
  admissible := Set.range (wfTruth P E)
  nb x := match x with
    | none => {p | p.1 ⊆ p.2}
    | some T => {p | ∃ a b : IntFormula P, p = (wfTruth P E a, wfTruth P E b) ∧ a.imp b ∈ T.1}
  subset_nb x := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ hsub
    cases x with
    | none => exact hsub
    | some T => exact ⟨a, b, rfl, T.2.1.1 _ (wfTruth_subset_iff.mp hsub)⟩
  nb_root_iff := by rintro _ _ _ _; exact Iff.rfl

/-- Canonical standard neighborhood frame `wfCanonicalNbFrame P` for plain $\mathsf{WF}$. -/
def wfCanonicalNbFrame (P : Type u) : NbFrame (Option (WFCanonicalWorld P ∅)) where
  root := none
  nb x := match x with
    | none => {p | p.1 ⊆ p.2}
    | some T =>
        {p | ∃ a b : IntFormula P, p = (wfTruth P ∅ a, wfTruth P ∅ b) ∧ a.imp b ∈ T.1} ∪
          {p | p.1 ⊆ p.2}
  subset_nb x _ _ h := by cases x with | none => exact h | some _ => exact Or.inr h
  nb_root_iff := Iff.rfl

/-- Canonical admissible valuation `wfCanonicalVal P E p = wfTruth P E (.var p)`. -/
def wfCanonicalVal (P : Type u) (E : Set WFExt) (p : P) : Set (Option (WFCanonicalWorld P E)) :=
  wfTruth P E (.var p)

private lemma mem_wfCanonicalGeneralFrame_nb_some_iff {P : Type u} (E : Set WFExt)
    (T : WFCanonicalWorld P E) (a b : IntFormula P) :
    (wfTruth P E a, wfTruth P E b) ∈ (wfCanonicalGeneralFrame P E).nb (some T) ↔
      a.imp b ∈ T.1 := by
  refine ⟨?_, fun h ↦ ⟨a, b, rfl, h⟩⟩
  rintro ⟨c, d, heq, hcd⟩
  have h1 := Prod.ext_iff.mp heq
  have hac : WFTheorem E (a.biimp c) :=
    .andIntro (wfTruth_subset_iff.mp h1.1.subset) (wfTruth_subset_iff.mp h1.1.symm.subset)
  have hbd : WFTheorem E (b.biimp d) :=
    .andIntro (wfTruth_subset_iff.mp h1.2.subset) (wfTruth_subset_iff.mp h1.2.symm.subset)
  exact T.2.1.2.2 _ _ ((WFTheorem.impCongr hac hbd).and_elim_right) hcd

private lemma mem_wfCanonicalNbFrame_nb_some_iff {P : Type u} (T : WFCanonicalWorld P ∅)
    (a b : IntFormula P) :
    (wfTruth P ∅ a, wfTruth P ∅ b) ∈ (wfCanonicalNbFrame P).nb (some T) ↔ a.imp b ∈ T.1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨a, b, rfl, h⟩⟩
  rcases h with ⟨c, d, heq, hcd⟩ | hsub
  · have h1 := Prod.ext_iff.mp heq
    have hac : WFTheorem ∅ (a.biimp c) :=
      .andIntro (wfTruth_subset_iff.mp h1.1.subset) (wfTruth_subset_iff.mp h1.1.symm.subset)
    have hbd : WFTheorem ∅ (b.biimp d) :=
      .andIntro (wfTruth_subset_iff.mp h1.2.subset) (wfTruth_subset_iff.mp h1.2.symm.subset)
    exact T.2.1.2.2 _ _ ((WFTheorem.impCongr hac hbd).and_elim_right) hcd
  · exact T.2.1.1 _ (wfTruth_subset_iff.mp hsub)

/-- Full admissibility of `wfCanonicalGeneralFrame P E`. -/
theorem isFullAdmissible_wfCanonicalGeneralFrame (P : Type u) (E : Set WFExt) :
    (wfCanonicalGeneralFrame P E).IsFullAdmissible := by
  refine ⟨⟨.bot, wfTruth_bot P E⟩, ?_, ?_, ?_⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a.or b, wfTruth_or P E a b⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a.and b, wfTruth_and P E a b⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨a.imp b, ?_⟩
    ext x
    cases x with
    | none =>
      change gSat P E (a.imp b) ↔ wfTruth P E a ⊆ wfTruth P E b
      refine ⟨fun hg ↦ wfTruth_subset_iff.mpr (wfTheorem_imp_iff_forall_prime.mpr hg.2),
        fun hsub ↦ ⟨fun ha ↦ @hsub none ha, fun T ha ↦ @hsub (some T) ha⟩⟩
    | some T =>
      exact (mem_wfCanonicalGeneralFrame_nb_some_iff E T a b).symm

/-- Admissibility of `wfCanonicalVal P E` on `wfCanonicalGeneralFrame P E`. -/
theorem isAdmissibleVal_wfCanonicalVal (P : Type u) (E : Set WFExt) :
    (wfCanonicalGeneralFrame P E).IsAdmissibleVal (wfCanonicalVal P E) :=
  fun p ↦ ⟨.var p, rfl⟩

/-- Truth Lemma on `wfCanonicalGeneralFrame P E`: `nbTruthSet` coincides with `wfTruth P E`. -/
theorem nbTruthSet_wfCanonicalGeneralFrame (P : Type u) (E : Set WFExt) (φ : IntFormula P) :
    IntFormula.nbTruthSet (wfCanonicalGeneralFrame P E) (wfCanonicalVal P E) φ =
      wfTruth P E φ := by
  induction φ with
  | var _ => rfl
  | bot => exact (wfTruth_bot P E).symm
  | and a b ih₁ ih₂ => simp [ih₁, ih₂]
  | or a b ih₁ ih₂ => simp [ih₁, ih₂]
  | imp a b ih₁ ih₂ =>
    ext x
    simp only [IntFormula.nbTruthSet_imp, ih₁, ih₂, Set.mem_ofPred_eq]
    cases x with
    | none =>
      change (wfTruth P E a ⊆ wfTruth P E b) ↔ gSat P E (a.imp b)
      exact ⟨fun hsub ↦ ⟨fun ha ↦ @hsub none ha, fun T ha ↦ @hsub (some T) ha⟩,
        fun hg ↦ wfTruth_subset_iff.mpr (wfTheorem_imp_iff_forall_prime.mpr hg.2)⟩
    | some T => exact mem_wfCanonicalGeneralFrame_nb_some_iff E T a b

/-- Truth Lemma on `wfCanonicalGeneralFrame P E` at every world `x`. -/
theorem nbForces_wfCanonicalGeneralFrame_iff (P : Type u) (E : Set WFExt)
    (x : Option (WFCanonicalWorld P E)) (φ : IntFormula P) :
    IntFormula.NbForces (wfCanonicalGeneralFrame P E) (wfCanonicalVal P E) x φ ↔
      x ∈ wfTruth P E φ := by
  rw [IntFormula.nbForces_def, nbTruthSet_wfCanonicalGeneralFrame]

/-- Truth Lemma on the standard canonical frame `wfCanonicalNbFrame P` at every world `x`. -/
theorem nbForces_wfCanonicalNbFrame_iff (P : Type u) (x : Option (WFCanonicalWorld P ∅))
    (φ : IntFormula P) :
    IntFormula.NbForces (wfCanonicalNbFrame P).toGeneralNbFrame (wfCanonicalVal P ∅) x φ ↔
      x ∈ wfTruth P ∅ φ := by
  induction φ generalizing x with
  | var _ => rfl
  | bot => simp [wfTruth_bot]
  | and a b ih₁ ih₂ => simp [ih₁, ih₂, wfTruth_and]
  | or a b ih₁ ih₂ => simp [ih₁, ih₂, wfTruth_or]
  | imp a b ih₁ ih₂ =>
    have hta :
        IntFormula.nbTruthSet (wfCanonicalNbFrame P).toGeneralNbFrame (wfCanonicalVal P ∅) a =
          wfTruth P ∅ a := by
      ext y; exact ih₁ y
    have htb :
        IntFormula.nbTruthSet (wfCanonicalNbFrame P).toGeneralNbFrame (wfCanonicalVal P ∅) b =
          wfTruth P ∅ b := by
      ext y; exact ih₂ y
    rw [IntFormula.nbForces_imp, hta, htb]
    cases x with
    | none =>
      change (wfTruth P ∅ a ⊆ wfTruth P ∅ b) ↔ gSat P ∅ (a.imp b)
      exact ⟨fun hsub ↦ ⟨fun ha ↦ @hsub none ha, fun T ha ↦ @hsub (some T) ha⟩,
        fun hg ↦ wfTruth_subset_iff.mpr (wfTheorem_imp_iff_forall_prime.mpr hg.2)⟩
    | some T => exact mem_wfCanonicalNbFrame_nb_some_iff T a b

end CanonicalNeighborhoodModel

/-! ### Canonical Closure Properties and Strong Completeness -/

section WFCompleteness

variable {P : Type u}

private lemma wfTheorem_of_n_eq_truth {E : Set WFExt} (hn : WFExt.N ∈ E)
    {a b c d : IntFormula P}
    (heq : (wfTruth P E a)ᶜ ∪ wfTruth P E b = (wfTruth P E c)ᶜ ∪ wfTruth P E d) :
    WFTheorem E ((a.imp b).biimp (c.imp d)) := by
  have s1 : wfTruth P E a ⊆ wfTruth P E (b.or c) := fun x hx ↦ by
    rw [wfTruth_or]
    by_cases hxc : x ∈ wfTruth P E c
    · exact Or.inr hxc
    · rcases (Set.ext_iff.mp heq x).mpr (Or.inl hxc) with hna | hb
      exacts [absurd hx hna, Or.inl hb]
  have s2 : wfTruth P E c ⊆ wfTruth P E (a.or d) := fun x hx ↦ by
    rw [wfTruth_or]
    by_cases hxa : x ∈ wfTruth P E a
    · exact Or.inl hxa
    · rcases (Set.ext_iff.mp heq x).mp (Or.inl hxa) with hnc | hd
      exacts [absurd hx hnc, Or.inr hd]
  have s3 : wfTruth P E (a.and d) ⊆ wfTruth P E b := fun x hxd ↦ by
    rw [wfTruth_and] at hxd
    rcases (Set.ext_iff.mp heq x).mpr (Or.inr hxd.2) with hna | hb
    exacts [absurd hxd.1 hna, hb]
  have s4 : wfTruth P E (c.and b) ⊆ wfTruth P E d := fun x hxb ↦ by
    rw [wfTruth_and] at hxb
    rcases (Set.ext_iff.mp heq x).mp (Or.inr hxb.2) with hnc | hd
    exacts [absurd hxb.1 hnc, hd]
  have h1 := wfTruth_subset_iff.mp s1
  have h2 := wfTruth_subset_iff.mp s2
  have h3 := wfTruth_subset_iff.mp s3
  have h4 := wfTruth_subset_iff.mp s4
  exact .ruleN hn h1 h2
    (.impTrans (.impConj (.axC1 a _) (.impTrans (.axC2 a _) (.axC2 c d))) h3)
    (.impTrans (.axC2 a _) h4)

private lemma wfTheorem_of_n2_subset_truth {E : Set WFExt} (hn2 : WFExt.N2 ∈ E)
    {a b c d : IntFormula P}
    (hsub : (wfTruth P E a)ᶜ ∪ wfTruth P E b ⊆ (wfTruth P E c)ᶜ ∪ wfTruth P E d) :
    WFTheorem E ((a.imp b).imp (c.imp d)) := by
  have s1 : wfTruth P E c ⊆ wfTruth P E (a.or d) := fun x hx ↦ by
    rw [wfTruth_or]
    by_cases hxa : x ∈ wfTruth P E a
    · exact Or.inl hxa
    · rcases hsub (Or.inl hxa) with hnc | hd
      exacts [absurd hx hnc, Or.inr hd]
  have s2 : wfTruth P E (c.and b) ⊆ wfTruth P E d := fun x hxb ↦ by
    rw [wfTruth_and] at hxb
    rcases hsub (Or.inr hxb.2) with hnc | hd
    exacts [absurd hxb.1 hnc, hd]
  have h1 := wfTruth_subset_iff.mp s1
  have h2 := wfTruth_subset_iff.mp s2
  exact .ruleN2 hn2 h1 (.impTrans (.axC2 a _) h2)

/-- Every extension `e ∈ E` is satisfied as a frame property by `wfCanonicalGeneralFrame P E`. -/
theorem wfCanonicalGeneralFrame_satisfiesExt {E : Set WFExt} {e : WFExt} (he : e ∈ E) :
    (wfCanonicalGeneralFrame P E).SatisfiesExt e := by
  cases e with
  | I =>
    rintro x _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ hxy hyz
    cases x with
    | none => exact Set.Subset.trans hxy hyz
    | some T =>
      have hab := (mem_wfCanonicalGeneralFrame_nb_some_iff E T a b).mp hxy
      have hbc := (mem_wfCanonicalGeneralFrame_nb_some_iff E T b c).mp hyz
      exact (mem_wfCanonicalGeneralFrame_nb_some_iff E T a c).mpr
        (T.2.1.2.2 _ _ (.axI he a b c) (T.2.1.2.1 _ _ hab hbc))
  | C =>
    rintro x _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ hxy hxz
    rw [← wfTruth_and]
    cases x with
    | none =>
      change wfTruth P E a ⊆ wfTruth P E (b.and c)
      rw [wfTruth_and]
      exact Set.subset_inter hxy hxz
    | some T =>
      have hab := (mem_wfCanonicalGeneralFrame_nb_some_iff E T a b).mp hxy
      have hac := (mem_wfCanonicalGeneralFrame_nb_some_iff E T a c).mp hxz
      exact (mem_wfCanonicalGeneralFrame_nb_some_iff E T a (b.and c)).mpr
        (T.2.1.2.2 _ _ (.axC he a b c) (T.2.1.2.1 _ _ hab hac))
  | D =>
    rintro x _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ hxy hzy
    rw [← wfTruth_or]
    cases x with
    | none =>
      change wfTruth P E (a.or c) ⊆ wfTruth P E b
      rw [wfTruth_or]
      exact Set.union_subset hxy hzy
    | some T =>
      have hab := (mem_wfCanonicalGeneralFrame_nb_some_iff E T a b).mp hxy
      have hcb := (mem_wfCanonicalGeneralFrame_nb_some_iff E T c b).mp hzy
      exact (mem_wfCanonicalGeneralFrame_nb_some_iff E T (a.or c) b).mpr
        (T.2.1.2.2 _ _ (.axD he a c b) (T.2.1.2.1 _ _ hab hcb))
  | cHat =>
    rintro x _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ hxy hyz
    cases x with
    | none => exact Set.Subset.trans hxy hyz
    | some T =>
      have hab := (mem_wfCanonicalGeneralFrame_nb_some_iff E T a b).mp hxy
      have hbc : WFTheorem E (b.imp c) := wfTruth_subset_iff.mp hyz
      exact (mem_wfCanonicalGeneralFrame_nb_some_iff E T a c).mpr
        (T.2.1.2.2 _ _ (wfTheorem_iL_of_cHat he a hbc) hab)
  | dHat =>
    rintro x _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ hxy hzx
    cases x with
    | none => exact Set.Subset.trans hzx hxy
    | some T =>
      have hab := (mem_wfCanonicalGeneralFrame_nb_some_iff E T a b).mp hxy
      have hca : WFTheorem E (c.imp a) := wfTruth_subset_iff.mp hzx
      exact (mem_wfCanonicalGeneralFrame_nb_some_iff E T c b).mpr
        (T.2.1.2.2 _ _ (wfTheorem_iR_of_dHat he b hca) hab)
  | N =>
    rintro x _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ ⟨d, rfl⟩ hxy heq
    have hnr := wfTheorem_of_n_eq_truth (E := E) he heq
    cases x with
    | none => exact wfTruth_subset_iff.mpr (.mp (wfTruth_subset_iff.mp hxy) hnr.and_elim_left)
    | some T =>
      have hab := (mem_wfCanonicalGeneralFrame_nb_some_iff E T a b).mp hxy
      exact (mem_wfCanonicalGeneralFrame_nb_some_iff E T c d).mpr
        (T.2.1.2.2 _ _ hnr.and_elim_left hab)
  | N2 =>
    rintro x _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ ⟨d, rfl⟩ hxy hsub
    have hnr := wfTheorem_of_n2_subset_truth (E := E) he hsub
    cases x with
    | none => exact wfTruth_subset_iff.mpr (.mp (wfTruth_subset_iff.mp hxy) hnr)
    | some T =>
      have hab := (mem_wfCanonicalGeneralFrame_nb_some_iff E T a b).mp hxy
      exact (mem_wfCanonicalGeneralFrame_nb_some_iff E T c d).mpr (T.2.1.2.2 _ _ hnr hab)
  | Nb =>
    rintro x _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    rw [← wfTruth_and]
    cases x with
    | none =>
      change wfTruth P E a ⊆ wfTruth P E b ↔ wfTruth P E a ⊆ wfTruth P E (a.and b)
      rw [wfTruth_and]
      exact ⟨fun h w ha ↦ ⟨ha, h ha⟩, fun h ↦ Set.Subset.trans h Set.inter_subset_right⟩
    | some T =>
      rw [mem_wfCanonicalGeneralFrame_nb_some_iff, mem_wfCanonicalGeneralFrame_nb_some_iff]
      exact ⟨fun hab ↦ T.2.1.2.2 _ _ (.and_elim_left (.axNb he a b)) hab,
        fun hab ↦ T.2.1.2.2 _ _ (.and_elim_right (.axNb he a b)) hab⟩
  | CW =>
    rintro x _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ hxy
    rw [← wfTruth_and, ← wfTruth_and]
    cases x with
    | none =>
      change wfTruth P E (a.and c) ⊆ wfTruth P E (b.and c)
      rw [wfTruth_and, wfTruth_and]
      exact Set.inter_subset_inter_left (wfTruth P E c) hxy
    | some T =>
      have hab := (mem_wfCanonicalGeneralFrame_nb_some_iff E T a b).mp hxy
      have hcw := T.2.1.2.2 _ _ (.axCW he a b c) hab
      have h1 : WFTheorem E ((a.and c).imp (c.and a)) := .impConj (.axC2 a c) (.axC1 a c)
      have h2 : WFTheorem E ((c.and b).imp (b.and c)) := .impConj (.axC2 c b) (.axC1 c b)
      have hswap : WFTheorem E (((c.and a).imp (c.and b)).imp ((a.and c).imp (b.and c))) :=
        (WFTheorem.impCongr (.andIntro (.impConj (.axC2 c a) (.axC1 c a)) h1)
          (.andIntro h2 (.impConj (.axC2 b c) (.axC1 b c)))).and_elim_left
      exact (mem_wfCanonicalGeneralFrame_nb_some_iff E T (a.and c) (b.and c)).mpr
        (T.2.1.2.2 _ _ hswap hcw)

/-- Consistency of $\mathsf{WF}$: `∅ ⊬_WF ⊥`. -/
theorem not_wfProvable_empty_bot : ¬ WFProvable (P := P) ∅ ∅ .bot := by
  intro h
  exact WFProvable.nbEntails (F := subsetTwoNbFrame.toGeneralNbFrame)
    (GeneralNbFrame.isFullAdmissible_toGeneralNbFrame _)
    (GeneralNbFrame.isAdmissibleVal_of_isStandard (GeneralNbFrame.isStandard_toGeneralNbFrame _)
      (fun _ ↦ ∅))
    (fun _ hm ↦ False.elim hm) h false (fun _ hm ↦ False.elim hm)

/-- Soundness and strong completeness of $\mathsf{WF}$ with respect to all standard neighborhood
frames `NbFrame`. -/
theorem wfProvable_empty_iff_nbEntails_standard {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    WFProvable (∅ : Set WFExt) Γ φ ↔
      ∀ {W : Type u} (F : NbFrame W) (V : P → Set W) (w : W),
        (∀ ψ ∈ Γ, IntFormula.NbForces F.toGeneralNbFrame V w ψ) →
          IntFormula.NbForces F.toGeneralNbFrame V w φ := by
  refine ⟨fun h W F V w hΓ ↦ ?_, fun h ↦ ?_⟩
  · exact h.nbEntails (GeneralNbFrame.isFullAdmissible_toGeneralNbFrame F)
      (GeneralNbFrame.isAdmissibleVal_of_isStandard
        (GeneralNbFrame.isStandard_toGeneralNbFrame F) V)
      (fun _ hm ↦ False.elim hm) w hΓ
  · by_contra hnot
    obtain ⟨T, hΓT, hTprime, hφT⟩ := exists_wfPrimeTheory_of_not_wfProvable hnot
    have hc := h (wfCanonicalNbFrame P) (wfCanonicalVal P ∅) (some ⟨T, hTprime⟩) fun ψ hψ ↦
      (nbForces_wfCanonicalNbFrame_iff P (some ⟨T, hTprime⟩) ψ).mpr (hΓT hψ)
    exact hφT ((nbForces_wfCanonicalNbFrame_iff P (some ⟨T, hTprime⟩) φ).mp hc)

/-- Soundness and strong completeness of $\mathsf{WF} + E$ with respect to full admissible
general neighborhood frames satisfying all properties in `E`. -/
theorem wfProvable_iff_nbEntails {E : Set WFExt} {Γ : Set (IntFormula P)} {φ : IntFormula P} :
    WFProvable E Γ φ ↔
      IntFormula.NbEntails.{u, u}
        (fun F V ↦ F.IsFullAdmissible ∧ F.IsAdmissibleVal V ∧ ∀ e ∈ E, F.SatisfiesExt e)
        Γ φ := by
  refine ⟨fun h _ F V ⟨hfull, hV, hE⟩ w hΓ ↦ h.nbEntails hfull hV hE w hΓ, fun hent ↦ ?_⟩
  by_contra hnot
  obtain ⟨T, hΓT, hTprime, hφT⟩ := exists_wfPrimeTheory_of_not_wfProvable hnot
  have hcan : (wfCanonicalGeneralFrame P E).IsFullAdmissible ∧
      (wfCanonicalGeneralFrame P E).IsAdmissibleVal (wfCanonicalVal P E) ∧
      ∀ e ∈ E, (wfCanonicalGeneralFrame P E).SatisfiesExt e :=
    ⟨isFullAdmissible_wfCanonicalGeneralFrame P E, isAdmissibleVal_wfCanonicalVal P E,
     fun _ he ↦ wfCanonicalGeneralFrame_satisfiesExt he⟩
  have hc := hent (wfCanonicalGeneralFrame P E) (wfCanonicalVal P E) hcan (some ⟨T, hTprime⟩)
    fun ψ hψ ↦ (nbForces_wfCanonicalGeneralFrame_iff P E (some ⟨T, hTprime⟩) ψ).mpr (hΓT hψ)
  exact hφT ((nbForces_wfCanonicalGeneralFrame_iff P E (some ⟨T, hTprime⟩) φ).mp hc)

end WFCompleteness

end Subintuitionistic
