module

public import PaperLib.Logic.TransitionSystem.InternalPi.Congruence
import Mathlib.Data.Finset.Insert

/-!
# Polyadic Internal π-Calculus: Structural Laws and Strict Inclusion

This module establishes the structural strong bisimilarities and strict inclusion separating
expansion from weak bisimilarity in the polyadic internal π-calculus (πI):

- **Structural strong bisimilarities**: monoid laws for parallel composition (`par_nil_left`,
  `par_nil_right`, `par_comm`, `par_assoc`), restriction laws (`res_nil`, `res_swap`,
  `res_unused`), and scope extrusion (`res_par_left`, `res_par_right`).
- **Strict inclusion**: explicit counterexample `exists_piWeakBisim_not_piExpands` separating
  `PiExpands` from `PiWeakBisim`.

## Formalization Notes

None.

All results are proved under standard Lean axioms.
-/

public section

namespace InternalPi


universe u v

section Helpers

variable {Name : Type u} {Const : Type v} [DecidableEq Name] {env : ConstEnv Name Const}

private theorem exists_resList_fresh_pair [Infinite Name]
    (cs : List Name) (A B : Proc Name Const) (S : Finset Name) :
    ∃ (cs' : List Name) (π : Equiv.Perm Name),
      (∀ c ∈ cs', c ∉ S) ∧
      (Proc.resList cs A).EquivAlpha (Proc.resList cs' (A.perm π)) ∧
      (Proc.resList cs B).EquivAlpha (Proc.resList cs' (B.perm π)) := by
  induction cs with
  | nil => exact ⟨[], 1, by simp, by simp [Proc.EquivAlpha.refl], by simp [Proc.EquivAlpha.refl]⟩
  | cons c cs ih =>
    obtain ⟨cs', π₁, hcs', hA, hB⟩ := ih
    let F : Finset Name := S ∪ (Proc.resList cs' (A.perm π₁)).fn ∪
      (Proc.resList cs' (B.perm π₁)).fn ∪ cs'.toFinset
    obtain ⟨c', hc'⟩ := Infinite.exists_notMem_finset F
    have hc'S : c' ∉ S := fun h => hc' (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    have hc'A : c' ∉ (Proc.resList cs' (A.perm π₁)).fn := fun h => hc' (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    have hc'B : c' ∉ (Proc.resList cs' (B.perm π₁)).fn := fun h => hc' (Finset.mem_union_left _
      (Finset.mem_union_right _ h))
    have hc'cs : c' ∉ cs' := fun h => hc' (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
    let σ : Equiv.Perm Name := Equiv.swap c c'
    refine ⟨c' :: cs'.map σ, σ * π₁, ?_, ?_, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
      · exact hc'S
      · rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
        by_cases hdc : d = c
        · subst hdc; simpa [σ] using hc'S
        · have hdc' : d ≠ c' := fun h => hc'cs (h ▸ hd)
          simpa [σ, Equiv.swap_apply_of_ne_of_ne hdc hdc'] using hcs' d hd
    · rw [Proc.resList_cons, Proc.resList_cons]
      have h1 : (Proc.res c (Proc.resList cs A)).EquivAlpha
          (Proc.res c (Proc.resList cs' (A.perm π₁))) :=
        .res 1 rfl (fun _ _ => rfl) (by simpa using hA)
      have h2 := @Proc.EquivAlpha.res_swap_fresh _ _ _ c c' (Proc.resList cs' (A.perm π₁)) hc'A
      simpa [σ, Proc.perm_resList, Proc.perm_mul] using h1.trans h2
    · rw [Proc.resList_cons, Proc.resList_cons]
      have h1 : (Proc.res c (Proc.resList cs B)).EquivAlpha
          (Proc.res c (Proc.resList cs' (B.perm π₁))) :=
        .res 1 rfl (fun _ _ => rfl) (by simpa using hB)
      have h2 := @Proc.EquivAlpha.res_swap_fresh _ _ _ c c' (Proc.resList cs' (B.perm π₁)) hc'B
      simpa [σ, Proc.perm_resList, Proc.perm_mul] using h1.trans h2

private theorem step_com_fresh [Infinite Name] (henv : env.IsClosed)
    {ν : Action Name} {P P' Q Q' : Proc Name Const}
    (hP : Step env ν P P') (hQ : Step env ν.comp Q Q') (hio : ν.isIO) (S : Finset Name) :
    ∃ (ν' : Action Name) (P'' Q'' : Proc Name Const),
      ν'.isIO ∧ Step env ν' P P'' ∧ Step env ν'.comp Q Q'' ∧
      (∀ b ∈ ν'.bn, b ∉ S) ∧
      (Proc.resList ν.bn (.par P' Q')).EquivAlpha (Proc.resList ν'.bn (.par P'' Q'')) := by
  have hwfP := hP.isWellFormed
  have hwfQ := hQ.isWellFormed
  have hdisj : ∀ b ∈ ν.bn, b ∉ P.fn ∪ Q.fn ∪ ν.fn := by
    intro b hb hmem
    have hP' := ((Action.isWellFormed_iff ν P.fn).mp hwfP).2 b hb
    have hQ' := ((Action.isWellFormed_iff ν.comp Q.fn).mp hwfQ).2 b (by simpa using hb)
    simp only [Finset.mem_union] at hmem
    rcases hmem with (h1 | h2) | h3
    · exact hP'.2 h1
    · exact hQ'.2 h2
    · exact hP'.1 h3
  obtain ⟨τ, hfix, hfresh⟩ :=
    exists_perm_fix_finset_disjoint (P.fn ∪ Q.fn ∪ ν.fn) S hwfP.nodup hdisj
  have hfixP : ∀ x ∈ P.fn, τ x = x := fun x hx => hfix x (by simp [hx])
  have hfixQ : ∀ x ∈ Q.fn, τ x = x := fun x hx => hfix x (by simp [hx])
  have hfixR : ∀ x ∈ (Proc.resList ν.bn (.par P' Q')).fn, τ x = x := by
    intro x hx
    simp only [Proc.fn_resList, Proc.fn_par, Finset.mem_sdiff, Finset.mem_union,
      List.mem_toFinset] at hx
    rcases hx with ⟨h1 | h2, hnb⟩
    · rcases Finset.mem_union.mp (Step.fn_subset henv hP h1) with h' | h'
      · exact hfixP x h'
      · exact (hnb (List.mem_toFinset.mp h')).elim
    · rcases Finset.mem_union.mp (Step.fn_subset henv hQ h2) with h' | h'
      · exact hfixQ x h'
      · exact (hnb (by simpa using List.mem_toFinset.mp h')).elim
  refine ⟨ν.perm τ, P'.perm τ, Q'.perm τ, (Action.perm_isIO τ ν).mpr hio,
    Step.alpha (Proc.EquivAlpha.perm_of_eqOn_fn hfixP).symm (hP.perm henv τ),
    Step.alpha (Proc.EquivAlpha.perm_of_eqOn_fn hfixQ).symm
      (by simpa [Action.perm_comp] using hQ.perm henv τ), ?_, ?_⟩
  · intro y hy; rw [Action.perm_bn, List.mem_map] at hy
    rcases hy with ⟨b, hb, rfl⟩; exact hfresh b hb
  · have hα := (Proc.EquivAlpha.perm_of_eqOn_fn hfixR).symm
    simpa [Proc.perm_resList, Proc.perm_par, Action.perm_bn] using hα

private theorem step_fresh_bn_avoid [Infinite Name] (henv : env.IsClosed)
    {μ : Action Name} {P P' : Proc Name Const} (h : Step env μ P P')
    (F T : Finset Name) (hF : ∀ b ∈ μ.bn, b ∉ F) :
    ∃ π : Equiv.Perm Name,
      (∀ x ∈ P.fn, π x = x) ∧ (∀ x ∈ F, π x = x) ∧ (∀ x ∈ μ.fn, π x = x) ∧
      Step env (μ.perm π) P (P'.perm π) ∧ ∀ b ∈ (μ.perm π).bn, b ∉ T := by
  have hwf := h.isWellFormed
  have hdisj : ∀ b ∈ μ.bn, b ∉ P.fn ∪ F ∪ μ.fn := by
    intro b hb hmem
    have h' := ((Action.isWellFormed_iff μ P.fn).mp hwf).2 b hb
    simp only [Finset.mem_union] at hmem
    rcases hmem with (h1 | h2) | h3
    · exact h'.2 h1
    · exact hF b hb h2
    · exact h'.1 h3
  obtain ⟨π, hfix, hfresh⟩ :=
    exists_perm_fix_finset_disjoint (P.fn ∪ F ∪ μ.fn) T hwf.nodup hdisj
  have hfixP : ∀ x ∈ P.fn, π x = x := fun x hx => hfix x (by simp [hx])
  refine ⟨π, hfixP, fun x hx => hfix x (by simp [hx]), fun x hx => hfix x (by simp [hx]),
    Step.alpha (Proc.EquivAlpha.perm_of_eqOn_fn hfixP).symm (h.perm henv π), fun y hy => ?_⟩
  rw [Action.perm_bn, List.mem_map] at hy; rcases hy with ⟨b, hb, rfl⟩; exact hfresh b hb

private theorem resList_par_step_inv [Infinite Name] (henv : env.IsClosed)
    {cs : List Name} {A B P₁ P₂ Q₁ Q₂ A' : Proc Name Const} {μ : Action Name}
    (hA : A.EquivAlpha (Proc.resList cs (.par P₁ Q₁)))
    (hB : B.EquivAlpha (Proc.resList cs (.par P₂ Q₂)))
    (hs : Step env μ A A') (hfr : ∀ b ∈ μ.bn, b ∉ B.fn) :
    ∃ (cs' : List Name) (π : Equiv.Perm Name) (W : Proc Name Const),
      (∀ c ∈ cs', c ∉ μ.names) ∧
      B.EquivAlpha (Proc.resList cs' (.par (P₂.perm π) (Q₂.perm π))) ∧
      (∀ b ∈ μ.bn, b ∉ (P₂.perm π).fn ∧ b ∉ (Q₂.perm π).fn) ∧
      Step env μ (.par (P₁.perm π) (Q₁.perm π)) W ∧
      A'.EquivAlpha (Proc.resList cs' W) := by
  obtain ⟨cs', π, hcs', hα1, hα2⟩ :=
    exists_resList_fresh_pair cs (.par P₁ Q₁) (.par P₂ Q₂) μ.names
  have hA' : A.EquivAlpha (Proc.resList cs' (.par (P₁.perm π) (Q₁.perm π))) := by
    simpa [Proc.perm_par] using hA.trans hα1
  have hB' : B.EquivAlpha (Proc.resList cs' (.par (P₂.perm π) (Q₂.perm π))) := by
    simpa [Proc.perm_par] using hB.trans hα2
  have hfr2 : ∀ b ∈ μ.bn, b ∉ (P₂.perm π).fn ∧ b ∉ (Q₂.perm π).fn := by
    intro b hb
    have hnot : b ∉ (Proc.resList cs' (.par (P₂.perm π) (Q₂.perm π))).fn :=
      hB'.fn_eq ▸ hfr b hb
    have hbcs : b ∉ cs' := fun h => hcs' b h (Action.names_def μ ▸ Finset.mem_union_right _
      (List.mem_toFinset.mpr hb))
    simp only [Proc.fn_resList, Proc.fn_par, Finset.mem_sdiff, Finset.mem_union,
      List.mem_toFinset, not_and] at hnot
    exact ⟨fun h => (hnot (Or.inl h)) hbcs, fun h => (hnot (Or.inr h)) hbcs⟩
  obtain ⟨W, hW, hA'W⟩ := Step.resList_inv_of_notMem henv (Step.alpha hA'.symm hs) hcs'
  exact ⟨cs', π, W, hcs', hB', hfr2, hW, hA'W⟩

private theorem piStrongBisim_of_upTo_strongBisim [Infinite Name] (henv : env.IsClosed)
    (R : SetRel (Proc Name Const) (Proc Name Const))
    (hsym : R.IsSymm)
    (hequiv : ∀ (π : Equiv.Perm Name) {A B : Proc Name Const},
      (A, B) ∈ R → (A.perm π, B.perm π) ∈ R)
    (hstep : ∀ {A B : Proc Name Const}, (A, B) ∈ R →
      ∀ {μ : Action Name} {A' : Proc Name Const},
        Step env μ A A' → (∀ b ∈ μ.bn, b ∉ B.fn) →
        ∃ B', Step env μ B B' ∧ ∃ A₁ B₁,
          PiStrongBisim env A' A₁ ∧ (A₁, B₁) ∈ R ∧ PiStrongBisim env B₁ B')
    {P Q : Proc Name Const} (hPQ : (P, Q) ∈ R) :
    PiStrongBisim env P Q := by
  let S : SetRel (Proc Name Const) (Proc Name Const) :=
    {p | ∃ A₀ B₀, PiStrongBisim env p.1 A₀ ∧ (A₀, B₀) ∈ R ∧ PiStrongBisim env B₀ p.2}
  refine (piStrongBisim_iff env P Q).mpr ⟨S, (isPiStrongBisimulation_iff ..).mpr ⟨⟨by
    rintro A B ⟨A₀, B₀, h1, h2, h3⟩
    exact ⟨B₀, A₀, h3.symm, hsym.symm _ _ h2, h1.symm⟩⟩, ?_⟩,
    ⟨P, Q, PiStrongBisim.refl env P, hPQ, PiStrongBisim.refl env Q⟩⟩
  rintro A B ⟨A₀, B₀, hAA₀, hR₀, hB₀B⟩ μ A' hs hfr
  obtain ⟨π, _, hfixB, _, hs', hfresh⟩ :=
    step_fresh_bn_avoid henv hs B.fn (A₀.fn ∪ B₀.fn ∪ B.fn) hfr
  have hfrA₀ : ∀ b ∈ (μ.perm π).bn, b ∉ A₀.fn := fun b hb hm =>
    hfresh b hb (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
  have hfrB₀ : ∀ b ∈ (μ.perm π).bn, b ∉ B₀.fn := fun b hb hm =>
    hfresh b hb (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
  have hfrB : ∀ b ∈ (μ.perm π).bn, b ∉ B.fn := fun b hb hm =>
    hfresh b hb (Finset.mem_union_right _ hm)
  rcases (piStrongBisim_iff env A A₀).mp hAA₀ with ⟨R₁, hR₁, h1⟩
  obtain ⟨A₀', hA₀', hr₁⟩ := hR₁.step h1 hs' hfrA₀
  have hA'A₀' : PiStrongBisim env (A'.perm π) A₀' := (piStrongBisim_iff ..).mpr ⟨R₁, hR₁, hr₁⟩
  obtain ⟨B₀', hB₀', A₁, B₁, hA₀'A₁, hR₁', hB₁B₀'⟩ := hstep hR₀ hA₀' hfrB₀
  rcases (piStrongBisim_iff env B₀ B).mp hB₀B with ⟨R₂, hR₂, h2⟩
  obtain ⟨B', hB', hr₂⟩ := hR₂.step h2 hB₀' hfrB
  have hB₀'B' : PiStrongBisim env B₀' B' := (piStrongBisim_iff ..).mpr ⟨R₂, hR₂, hr₂⟩
  have hfixB' : ∀ x ∈ B.fn, π⁻¹ x = x := fun x hx =>
    Equiv.Perm.inv_eq_iff_eq.mpr (hfixB x hx).symm
  have hstepB : Step env μ B (B'.perm π⁻¹) :=
    Step.alpha (Proc.EquivAlpha.perm_of_eqOn_fn hfixB').symm
      (by simpa using hB'.perm henv π⁻¹)
  refine ⟨B'.perm π⁻¹, hstepB, A₁.perm π⁻¹, B₁.perm π⁻¹, ?_, hequiv π⁻¹ hR₁', ?_⟩
  · simpa using PiStrongBisim.perm henv π⁻¹ (hA'A₀'.trans henv hA₀'A₁)
  · exact PiStrongBisim.perm henv π⁻¹ (hB₁B₀'.trans henv hB₀'B')

private theorem res_equivAlpha_cancel
    {c : Name} {M₁ M₂ : Proc Name Const} (h : (Proc.res c M₁).EquivAlpha (Proc.res c M₂)) :
    M₁.EquivAlpha M₂ := by
  rcases (Proc.EquivAlpha.res_iff ..).mp h with ⟨π, hπc, hπfix, hbody⟩
  have hfix_all : ∀ x ∈ M₁.fn, π x = x := fun x hx =>
    if hxc : x = c then hxc ▸ hπc else hπfix x (Finset.mem_erase.mpr ⟨hxc, hx⟩)
  exact (Proc.EquivAlpha.perm_of_eqOn_fn hfix_all).symm.trans hbody

private theorem resList_par_map [Infinite Name]
    (F : Proc Name Const → Proc Name Const → Proc Name Const) (Q : Proc Name Const)
    (hF_congr : ∀ {X₁ X₂ Y₁ Y₂ : Proc Name Const},
      X₁.EquivAlpha X₂ → Y₁.EquivAlpha Y₂ → (F X₁ Y₁).EquivAlpha (F X₂ Y₂))
    (hF_perm : ∀ (π : Equiv.Perm Name) (X Y : Proc Name Const),
      (∀ z ∈ Q.fn, π z = z) → ((F X Y).perm π).EquivAlpha (F (X.perm π) (Y.perm π)))
    (hF_fn : ∀ (X Y : Proc Name Const), (F X Y).fn ⊆ X.fn ∪ Y.fn ∪ Q.fn)
    {bs₁ bs₂ : List Name} {P P' R R' : Proc Name Const}
    (h : (Proc.resList bs₁ (.par P R)).EquivAlpha (Proc.resList bs₂ (.par P' R')))
    (hQ₁ : ∀ b ∈ bs₁, b ∉ Q.fn) (hQ₂ : ∀ b ∈ bs₂, b ∉ Q.fn) :
    (Proc.resList bs₁ (F P R)).EquivAlpha (Proc.resList bs₂ (F P' R')) := by
  induction hn : bs₁.length generalizing bs₁ bs₂ P R P' R' with
  | zero =>
    cases bs₁ with
    | nil =>
      cases bs₂ with
      | nil =>
        rw [Proc.resList_nil, Proc.resList_nil] at h ⊢
        rcases (Proc.EquivAlpha.par_iff ..).mp h with ⟨hP, hR⟩
        exact hF_congr hP hR
      | cons b bs₂ =>
        rw [Proc.resList_nil, Proc.resList_cons] at h
        cases h
    | cons _ _ => simp at hn
  | succ n ih =>
    cases bs₁ with
    | nil => simp at hn
    | cons a bs₁ =>
      cases bs₂ with
      | nil =>
        rw [Proc.resList_cons, Proc.resList_nil] at h
        cases h
      | cons b bs₂ =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hn
        rw [Proc.resList_cons, Proc.resList_cons] at h ⊢
        obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
          (P.fn ∪ R.fn ∪ Q.fn ∪ P'.fn ∪ R'.fn ∪ bs₁.toFinset ∪ bs₂.toFinset ∪ {a, b})
        have hcQ : c ∉ Q.fn := fun hm => hc (by simp [hm])
        have haQ : a ∉ Q.fn := hQ₁ a (List.mem_cons_self ..)
        have hbQ : b ∉ Q.fn := hQ₂ b (List.mem_cons_self ..)
        have hc₁ : c ∉ (Proc.resList bs₁ (.par P R)).fn := by
          rw [Proc.fn_resList, Proc.fn_par, Finset.mem_sdiff, Finset.mem_union]
          rintro ⟨h1 | h2, _⟩
          · exact hc (by simp [h1])
          · exact hc (by simp [h2])
        have hc₂ : c ∉ (Proc.resList bs₂ (.par P' R')).fn := by
          rw [Proc.fn_resList, Proc.fn_par, Finset.mem_sdiff, Finset.mem_union]
          rintro ⟨h1 | h2, _⟩
          · exact hc (by simp [h1])
          · exact hc (by simp [h2])
        have hbody := res_equivAlpha_cancel
          (((Proc.EquivAlpha.res_swap_fresh hc₁).symm.trans h).trans
            (Proc.EquivAlpha.res_swap_fresh hc₂))
        rw [Proc.perm_resList, Proc.perm_par, Proc.perm_resList, Proc.perm_par] at hbody
        have hQ₁' : ∀ x ∈ bs₁.map (Equiv.swap a c), x ∉ Q.fn := by
          intro x hx hm
          rw [List.mem_map] at hx
          rcases hx with ⟨z, hz, rfl⟩
          by_cases hza : z = a
          · subst hza; rw [Equiv.swap_apply_left] at hm; exact hcQ hm
          · have hzc : z ≠ c := fun h => hc (by simp [h.symm, List.mem_toFinset.mpr hz])
            rw [Equiv.swap_apply_of_ne_of_ne hza hzc] at hm
            exact hQ₁ z (List.mem_cons_of_mem a hz) hm
        have hQ₂' : ∀ x ∈ bs₂.map (Equiv.swap b c), x ∉ Q.fn := by
          intro x hx hm
          rw [List.mem_map] at hx
          rcases hx with ⟨z, hz, rfl⟩
          by_cases hzb : z = b
          · subst hzb; rw [Equiv.swap_apply_left] at hm; exact hcQ hm
          · have hzc : z ≠ c := fun h => hc (by simp [h.symm, List.mem_toFinset.mpr hz])
            rw [Equiv.swap_apply_of_ne_of_ne hzb hzc] at hm
            exact hQ₂ z (List.mem_cons_of_mem b hz) hm
        have hstep := ih hbody hQ₁' hQ₂' (by simp [hn])
        have hfix_ac : ∀ z ∈ Q.fn, Equiv.swap a c z = z := fun z hz =>
          Equiv.swap_apply_of_ne_of_ne (fun h => haQ (h ▸ hz)) (fun h => hcQ (h ▸ hz))
        have hfix_bc : ∀ z ∈ Q.fn, Equiv.swap b c z = z := fun z hz =>
          Equiv.swap_apply_of_ne_of_ne (fun h => hbQ (h ▸ hz)) (fun h => hcQ (h ▸ hz))
        have hstep' :
            ((Proc.resList bs₁ (F P R)).perm (Equiv.swap a c)).EquivAlpha
              ((Proc.resList bs₂ (F P' R')).perm (Equiv.swap b c)) := by
          rw [Proc.perm_resList, Proc.perm_resList]
          exact ((Proc.EquivAlpha.resList _ (hF_perm (Equiv.swap a c) P R hfix_ac)).trans
            hstep).trans (Proc.EquivAlpha.resList _ (hF_perm (Equiv.swap b c) P' R' hfix_bc).symm)
        have hc₁' : c ∉ (Proc.resList bs₁ (F P R)).fn := by
          rw [Proc.fn_resList, Finset.mem_sdiff]
          rintro ⟨hmem, _⟩
          have hmem' := hF_fn P R hmem
          simp only [Finset.mem_union] at hmem'
          rcases hmem' with (h1 | h2) | h3
          · exact hc (by simp [h1])
          · exact hc (by simp [h2])
          · exact hc (by simp [h3])
        have hc₂' : c ∉ (Proc.resList bs₂ (F P' R')).fn := by
          rw [Proc.fn_resList, Finset.mem_sdiff]
          rintro ⟨hmem, _⟩
          have hmem' := hF_fn P' R' hmem
          simp only [Finset.mem_union] at hmem'
          rcases hmem' with (h1 | h2) | h3
          · exact hc (by simp [h1])
          · exact hc (by simp [h2])
          · exact hc (by simp [h3])
        exact ((Proc.EquivAlpha.res_swap_fresh hc₁').trans
          (.res 1 rfl (fun _ _ => rfl) (by simpa using hstep'))).trans
          (Proc.EquivAlpha.res_swap_fresh hc₂').symm

end Helpers

/-! ### Structural Strong Bisimilarities and Strict Inclusion `PiExpands ⊂ PiWeakBisim` -/

section StructuralAndStrictInclusion

variable {Name : Type u} {Const : Type v} [DecidableEq Name]

/-- `0 | P` is strongly bisimilar to `P`. -/
theorem PiStrongBisim.par_nil_left (env : ConstEnv Name Const) (P : Proc Name Const) :
    PiStrongBisim env (.par .nil P) P := by
  let R : SetRel (Proc Name Const) (Proc Name Const) :=
    {p | (∃ Q, p.1.EquivAlpha (.par .nil Q) ∧ p.2.EquivAlpha Q) ∨
         (∃ Q, p.1.EquivAlpha Q ∧ p.2.EquivAlpha (.par .nil Q))}
  refine (piStrongBisim_iff ..).mpr ⟨R, (isPiStrongBisimulation_iff ..).mpr ⟨⟨by
    rintro A B (⟨Q, h1, h2⟩ | ⟨Q, h1, h2⟩)
    · exact Or.inr ⟨Q, h2, h1⟩
    · exact Or.inl ⟨Q, h2, h1⟩⟩, ?_⟩, Or.inl ⟨P, .refl _, .refl _⟩⟩
  rintro A B (⟨Q, hA, hB⟩ | ⟨Q, hA, hB⟩) μ A' hs _
  · rcases Step.par_inv (Step.alpha hA.symm hs) with
      ⟨U, hU, _, _⟩ | ⟨Q', hQ', _, hA'α⟩ | ⟨_, _, U, _, _, hU, _, _⟩
    · exact (Step.not_nil hU).elim
    · exact ⟨Q', Step.alpha hB hQ', Or.inl ⟨Q', hA'α, .refl _⟩⟩
    · exact (Step.not_nil hU).elim
  · have hstepB : Step env μ B (.par .nil A') :=
      Step.alpha hB (Step.parR (Step.alpha hA.symm hs) (by simp))
    exact ⟨.par .nil A', hstepB, Or.inr ⟨A', .refl _, .refl _⟩⟩

/-- `P | 0` is strongly bisimilar to `P`. -/
theorem PiStrongBisim.par_nil_right (env : ConstEnv Name Const) (P : Proc Name Const) :
    PiStrongBisim env (.par P .nil) P := by
  let R : SetRel (Proc Name Const) (Proc Name Const) :=
    {p | (∃ Q, p.1.EquivAlpha (.par Q .nil) ∧ p.2.EquivAlpha Q) ∨
         (∃ Q, p.1.EquivAlpha Q ∧ p.2.EquivAlpha (.par Q .nil))}
  refine (piStrongBisim_iff ..).mpr ⟨R, (isPiStrongBisimulation_iff ..).mpr ⟨⟨by
    rintro A B (⟨Q, h1, h2⟩ | ⟨Q, h1, h2⟩)
    · exact Or.inr ⟨Q, h2, h1⟩
    · exact Or.inl ⟨Q, h2, h1⟩⟩, ?_⟩, Or.inl ⟨P, .refl _, .refl _⟩⟩
  rintro A B (⟨Q, hA, hB⟩ | ⟨Q, hA, hB⟩) μ A' hs _
  · rcases Step.par_inv (Step.alpha hA.symm hs) with
      ⟨P', hP', _, hA'α⟩ | ⟨V, hV, _, _⟩ | ⟨_, _, _, V, _, _, hV, _⟩
    · exact ⟨P', Step.alpha hB hP', Or.inl ⟨P', hA'α, .refl _⟩⟩
    · exact (Step.not_nil hV).elim
    · exact (Step.not_nil hV).elim
  · have hstepB : Step env μ B (.par A' .nil) :=
      Step.alpha hB (Step.parL (Step.alpha hA.symm hs) (by simp))
    exact ⟨.par A' .nil, hstepB, Or.inr ⟨A', .refl _, .refl _⟩⟩

/-- Parallel composition is commutative up to strong bisimilarity. -/
theorem PiStrongBisim.par_comm [Infinite Name] {env : ConstEnv Name Const} (henv : env.IsClosed)
    (P Q : Proc Name Const) : PiStrongBisim env (.par P Q) (.par Q P) := by
  let R : SetRel (Proc Name Const) (Proc Name Const) :=
    {p | ∃ cs U V,
      p.1.EquivAlpha (Proc.resList cs (.par U V)) ∧
      p.2.EquivAlpha (Proc.resList cs (.par V U))}
  refine (piStrongBisim_iff ..).mpr ⟨R, (isPiStrongBisimulation_iff ..).mpr ⟨⟨by
    rintro A B ⟨cs, U, V, hA, hB⟩; exact ⟨cs, V, U, hB, hA⟩⟩, ?_⟩,
    ⟨[], P, Q, by simp [Proc.EquivAlpha.refl], by simp [Proc.EquivAlpha.refl]⟩⟩
  rintro A B ⟨cs, U, V, hA, hB⟩ μ A' hs hfr
  dsimp only at *
  obtain ⟨cs', π, M, hcs', hB', hfr2, hM, hA'M⟩ := resList_par_step_inv henv hA hB hs hfr
  set U₁ := U.perm π; set V₁ := V.perm π
  have hfrVU : ∀ b ∈ μ.bn, b ∉ V₁.fn ∧ b ∉ U₁.fn := fun b hb => hfr2 b hb
  rcases Step.par_inv (by simpa [Proc.perm_par] using hM) with
    ⟨U₁', hU₁', _, hMU⟩ | ⟨V₁', hV₁', _, hMV⟩ | ⟨rfl, ν, U₁', V₁', hio, hU₁', hV₁', rfl⟩
  · have hstepB : Step env μ B (Proc.resList cs' (.par V₁ U₁')) :=
      Step.alpha (by simpa [Proc.perm_par] using hB')
        (Step.resList (Step.parR hU₁' (fun b hb => (hfrVU b hb).1)) hcs')
    exact ⟨_, hstepB, cs', U₁', V₁, hA'M.trans (Proc.EquivAlpha.resList cs' hMU), .refl _⟩
  · have hstepB : Step env μ B (Proc.resList cs' (.par V₁' U₁)) :=
      Step.alpha (by simpa [Proc.perm_par] using hB')
        (Step.resList (Step.parL hV₁' (fun b hb => (hfrVU b hb).2)) hcs')
    exact ⟨_, hstepB, cs', U₁, V₁', hA'M.trans (Proc.EquivAlpha.resList cs' hMV), .refl _⟩
  · have hstepB : Step env .tau B (Proc.resList (cs' ++ ν.comp.bn) (.par V₁' U₁')) := by
      rw [Proc.resList_append]
      exact Step.alpha (by simpa [Proc.perm_par] using hB')
        (Step.resList (Step.com hV₁' (by simpa using hU₁') ((Action.comp_isIO ν).mpr hio))
          (by simp))
    refine ⟨_, hstepB, cs' ++ ν.comp.bn, U₁', V₁', ?_, .refl _⟩
    simpa [Proc.resList_append] using hA'M

/-- `(ν x) 0` is strongly bisimilar to `0`. -/
theorem PiStrongBisim.res_nil {env : ConstEnv Name Const} (_henv : env.IsClosed) (x : Name) :
    PiStrongBisim env (.res x .nil) .nil := by
  let R : SetRel (Proc Name Const) (Proc Name Const) :=
    {p | (∃ y, p.1.EquivAlpha (.res y .nil) ∧ p.2 = .nil) ∨
         (∃ y, p.1 = .nil ∧ p.2.EquivAlpha (.res y .nil))}
  refine (piStrongBisim_iff ..).mpr ⟨R, (isPiStrongBisimulation_iff ..).mpr ⟨⟨by
    rintro A B (⟨y, h1, rfl⟩ | ⟨y, rfl, h2⟩)
    · exact Or.inr ⟨y, rfl, h1⟩
    · exact Or.inl ⟨y, h2, rfl⟩⟩, ?_⟩, Or.inl ⟨x, .refl _, rfl⟩⟩
  rintro A B (⟨y, hA, rfl⟩ | ⟨y, rfl, _⟩) μ A' hs _
  · dsimp only at *
    obtain ⟨z, P₀, _, _, _, hstep, _⟩ := Step.res_inv (Step.alpha hA.symm hs)
    have hP₀ : P₀ = .nil := by
      have hα := Step.res_inv (Step.alpha hA.symm hs)
      rcases hα with ⟨_, P₀', _, hα', _, hstep', _⟩
      rcases (Proc.EquivAlpha.res_iff ..).mp hα' with ⟨_, _, _, hbody⟩
      cases P₀' with
      | nil => exact (Step.not_nil hstep').elim
      | inp _ _ _ | bout _ _ _ | res _ _ | par _ _ | rep _ _ _ | conApp _ _ =>
        simp only [Proc.perm_inp, Proc.perm_bout, Proc.perm_res, Proc.perm_par,
          Proc.perm_rep, Proc.perm_conApp] at hbody
        cases hbody
    subst hP₀
    exact (Step.not_nil hstep).elim
  · exact (Step.not_nil hs).elim

/-- Adjacent restrictions commute up to strong bisimilarity. -/
theorem PiStrongBisim.res_swap [Infinite Name] {env : ConstEnv Name Const} (henv : env.IsClosed)
    (x y : Name) (P : Proc Name Const) :
    PiStrongBisim env (.res x (.res y P)) (.res y (.res x P)) := by
  by_cases hxy : x = y
  · subst hxy; exact PiStrongBisim.refl env _
  let R : SetRel (Proc Name Const) (Proc Name Const) :=
    {p | ∃ a b Q, a ≠ b ∧
      p.1.EquivAlpha (.res a (.res b Q)) ∧ p.2.EquivAlpha (.res b (.res a Q))}
  refine (piStrongBisim_iff ..).mpr ⟨R, (isPiStrongBisimulation_iff ..).mpr ⟨⟨by
    rintro A B ⟨a, b, Q, hab, hA, hB⟩; exact ⟨b, a, Q, hab.symm, hB, hA⟩⟩, ?_⟩,
    ⟨x, y, P, hxy, .refl _, .refl _⟩⟩
  have hren : ∀ {c d c' d' : Name} {M : Proc Name Const},
      c ≠ d → c' ∉ M.fn → d' ∉ M.fn → c' ≠ d → d' ≠ c → d' ≠ c' →
      (Proc.res c (.res d M)).EquivAlpha
        (.res c' (.res d' (M.perm (Equiv.swap d d' * Equiv.swap c c')))) := by
    intro c d c' d' M hcd hc'M hd'M hc'd hd'c hd'c'
    have hc'res : c' ∉ (Proc.res d M).fn := by
      rw [Proc.fn_res, Finset.mem_erase]; exact fun h => hc'M h.2
    have h1 : (Proc.res c (.res d M)).EquivAlpha
        (.res c' (.res d (M.perm (Equiv.swap c c')))) := by
      have h := @Proc.EquivAlpha.res_swap_fresh _ _ _ c c' (.res d M) hc'res
      rw [Proc.perm_res, Equiv.swap_apply_of_ne_of_ne hcd.symm hc'd.symm] at h
      exact h
    have hd'perm : d' ∉ (M.perm (Equiv.swap c c')).fn := by
      rw [Proc.fn_perm, Finset.mem_image]
      rintro ⟨z, hz, hzd'⟩
      have hfix : Equiv.swap c c' d' = d' := Equiv.swap_apply_of_ne_of_ne hd'c hd'c'
      have : z = d' := (Equiv.swap c c').injective (hzd'.trans hfix.symm)
      exact hd'M (this ▸ hz)
    have h2 : (Proc.res d (M.perm (Equiv.swap c c'))).EquivAlpha
        (.res d' (M.perm (Equiv.swap d d' * Equiv.swap c c'))) := by
      have h := @Proc.EquivAlpha.res_swap_fresh _ _ _ d d' (M.perm (Equiv.swap c c')) hd'perm
      simpa [Proc.perm_mul] using h
    exact h1.trans (.res 1 rfl (fun _ _ => rfl) (by simpa using h2))
  rintro A B ⟨a, b, Q, hab, hA, hB⟩ μ A' hs _
  dsimp only at *
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset (μ.names ∪ Q.fn ∪ {a, b})
  have huμ : u ∉ μ.names := fun h => hu (by simp [h])
  have huQ : u ∉ Q.fn := fun h => hu (by simp [h])
  have hua : u ≠ a := fun h => hu (by simp [h])
  have hub : u ≠ b := fun h => hu (by simp [h])
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (μ.names ∪ Q.fn ∪ {a, b, u})
  have hvμ : v ∉ μ.names := fun h => hv (by simp [h])
  have hvQ : v ∉ Q.fn := fun h => hv (by simp [h])
  have hva : v ≠ a := fun h => hv (by simp [h])
  have hvb : v ≠ b := fun h => hv (by simp [h])
  have hvu : v ≠ u := fun h => hv (by simp [h])
  have hcomm : Equiv.swap a u * Equiv.swap b v = Equiv.swap b v * Equiv.swap a u := by
    ext z
    simp only [Equiv.Perm.mul_apply]
    by_cases hza : z = a
    · subst hza
      rw [Equiv.swap_apply_of_ne_of_ne hab hva.symm, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hub hvu.symm]
    · by_cases hzu : z = u
      · subst hzu
        rw [Equiv.swap_apply_of_ne_of_ne hub hvu.symm, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hab hva.symm]
      · by_cases hzb : z = b
        · subst hzb
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hva hvu,
            Equiv.swap_apply_of_ne_of_ne hza hzu, Equiv.swap_apply_left]
        · by_cases hzv : z = v
          · subst hzv
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab.symm hub.symm,
              Equiv.swap_apply_of_ne_of_ne hva hvu, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne hzb hzv, Equiv.swap_apply_of_ne_of_ne hza hzu,
              Equiv.swap_apply_of_ne_of_ne hzb hzv]
  let π : Equiv.Perm Name := Equiv.swap b v * Equiv.swap a u
  have hA' : A.EquivAlpha (.res u (.res v (Q.perm π))) :=
    hA.trans (hren hab huQ hvQ hub hva hvu)
  have hB' : B.EquivAlpha (.res v (.res u (Q.perm π))) := by
    have h := hren hab.symm hvQ huQ hva hub hvu.symm
    rw [hcomm] at h
    exact hB.trans h
  obtain ⟨M, hM, hA'M⟩ := Step.res_inv_of_notMem henv (Step.alpha hA'.symm hs) huμ
  obtain ⟨Q', hQ', hMQ'⟩ := Step.res_inv_of_notMem henv hM hvμ
  have hstepB : Step env μ B (.res v (.res u Q')) :=
    Step.alpha hB' (Step.res (Step.res hQ' huμ) hvμ)
  exact ⟨.res v (.res u Q'), hstepB, u, v, Q', hvu.symm,
    hA'M.trans (.res 1 rfl (fun _ _ => rfl) (by simpa using hMQ')), .refl _⟩

private theorem PiStrongBisim.res_resList_swap [Infinite Name] {env : ConstEnv Name Const}
    (henv : env.IsClosed) (w : Name) (bs : List Name) (M : Proc Name Const) :
    PiStrongBisim env (.res w (Proc.resList bs M)) (Proc.resList bs (.res w M)) := by
  induction bs with
  | nil => rw [Proc.resList_nil, Proc.resList_nil]
  | cons b bs ih =>
    rw [Proc.resList_cons, Proc.resList_cons]
    exact (PiStrongBisim.res_swap henv w b (Proc.resList bs M)).trans henv
      (PiStrongBisim.res henv b ih)

/-- Scope extrusion on the left: `(ν x)(P | Q)` is strongly bisimilar to `(ν x) P | Q` when
`x ∉ Q.fn`. -/
theorem PiStrongBisim.res_par_left [Infinite Name] {env : ConstEnv Name Const} (henv : env.IsClosed)
    {x : Name} {P Q : Proc Name Const} (hx : x ∉ Q.fn) :
    PiStrongBisim env (.res x (.par P Q)) (.par (.res x P) Q) := by
  let R : SetRel (Proc Name Const) (Proc Name Const) :=
    {p | (∃ cs y U V, y ∉ V.fn ∧
        p.1.EquivAlpha (Proc.resList cs (.res y (.par U V))) ∧
        p.2.EquivAlpha (Proc.resList cs (.par (.res y U) V))) ∨
      (∃ cs y U V, y ∉ V.fn ∧
        p.1.EquivAlpha (Proc.resList cs (.par (.res y U) V)) ∧
        p.2.EquivAlpha (Proc.resList cs (.res y (.par U V))))}
  have hsym : R.IsSymm := ⟨by
    rintro A B (⟨cs, y, U, V, hy, hA, hB⟩ | ⟨cs, y, U, V, hy, hA, hB⟩)
    · exact Or.inr ⟨cs, y, U, V, hy, hB, hA⟩
    · exact Or.inl ⟨cs, y, U, V, hy, hB, hA⟩⟩
  have hequiv : ∀ (π : Equiv.Perm Name) {A B : Proc Name Const},
      (A, B) ∈ R → (A.perm π, B.perm π) ∈ R := by
    rintro π A B (⟨cs, y, U, V, hy, hA, hB⟩ | ⟨cs, y, U, V, hy, hA, hB⟩)
    · exact Or.inl ⟨cs.map π, π y, U.perm π, V.perm π, by simpa [Proc.fn_perm] using hy,
        by simpa [Proc.perm_resList, Proc.perm_res, Proc.perm_par] using hA.perm π,
        by simpa [Proc.perm_resList, Proc.perm_res, Proc.perm_par] using hB.perm π⟩
    · exact Or.inr ⟨cs.map π, π y, U.perm π, V.perm π, by simpa [Proc.fn_perm] using hy,
        by simpa [Proc.perm_resList, Proc.perm_res, Proc.perm_par] using hA.perm π,
        by simpa [Proc.perm_resList, Proc.perm_res, Proc.perm_par] using hB.perm π⟩
  refine piStrongBisim_of_upTo_strongBisim henv R hsym hequiv ?_
    (Or.inl ⟨[], x, P, Q, hx, by simp [Proc.EquivAlpha.refl], by simp [Proc.EquivAlpha.refl]⟩)
  have step_fwd : ∀ {cs : List Name} {y : Name} {A B U V A' : Proc Name Const} {μ : Action Name},
      y ∉ V.fn →
      A.EquivAlpha (Proc.resList cs (.res y (.par U V))) →
      B.EquivAlpha (Proc.resList cs (.par (.res y U) V)) →
      Step env μ A A' → (∀ b ∈ μ.bn, b ∉ B.fn) →
      ∃ B', Step env μ B B' ∧ ∃ A₁ B₁,
        PiStrongBisim env A' A₁ ∧ (A₁, B₁) ∈ R ∧ PiStrongBisim env B₁ B' := by
    intro cs y A B U V A' μ hy hA hB hs hfr
    obtain ⟨cs', π, hcs', hα1, hα2⟩ :=
      exists_resList_fresh_pair cs (.res y (.par U V)) (.par (.res y U) V) μ.names
    have hA' : A.EquivAlpha (Proc.resList cs' (.res (π y) (.par (U.perm π) (V.perm π)))) := by
      simpa [Proc.perm_res, Proc.perm_par] using hA.trans hα1
    have hB' : B.EquivAlpha (Proc.resList cs' (.par (.res (π y) (U.perm π)) (V.perm π))) := by
      simpa [Proc.perm_res, Proc.perm_par] using hB.trans hα2
    set y₀ := π y; set U₀ := U.perm π; set V₀ := V.perm π
    have hy₀ : y₀ ∉ V₀.fn := by simpa [y₀, V₀, Proc.fn_perm] using hy
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset
      (μ.names ∪ U₀.fn ∪ V₀.fn ∪ cs'.toFinset ∪ {y₀})
    have hwμ : w ∉ μ.names := fun h => hw (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
    have hwU₀ : w ∉ U₀.fn := fun h => hw (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))))
    have hwV₀ : w ∉ V₀.fn := fun h => hw (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    let τ : Equiv.Perm Name := Equiv.swap y₀ w
    set U₁ := U₀.perm τ
    have hV₀τ : (V₀.perm τ).EquivAlpha V₀ := Proc.EquivAlpha.perm_of_eqOn_fn fun z hz =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hy₀ (h ▸ hz)) (fun h => hwV₀ (h ▸ hz))
    have hres_swap : (Proc.res y₀ (.par U₀ V₀)).EquivAlpha (.res w (.par U₁ V₀)) := by
      refine .res τ (by simp [τ]) (fun z hz => ?_) ?_
      · rw [Finset.mem_erase, Proc.fn_par, Finset.mem_union] at hz
        exact Equiv.swap_apply_of_ne_of_ne hz.1 (fun hzw =>
          hz.2.elim (fun h => hwU₀ (hzw ▸ h)) (fun h => hwV₀ (hzw ▸ h)))
      · simp [U₁, Proc.perm_par, hV₀τ, Proc.EquivAlpha.refl]
    have hresU_swap : (Proc.res y₀ U₀).EquivAlpha (.res w U₁) :=
      @Proc.EquivAlpha.res_swap_fresh _ _ _ y₀ w U₀ hwU₀
    have hA'' : A.EquivAlpha (Proc.resList cs' (.res w (.par U₁ V₀))) :=
      hA'.trans (Proc.EquivAlpha.resList cs' hres_swap)
    have hB'' : B.EquivAlpha (Proc.resList cs' (.par (.res w U₁) V₀)) :=
      hB'.trans (Proc.EquivAlpha.resList cs' (.par hresU_swap (.refl _)))
    have hfr2 : ∀ b ∈ μ.bn, b ∉ (Proc.res w U₁).fn ∧ b ∉ V₀.fn := by
      intro b hb
      have hbB : b ∉ (Proc.resList cs' (.par (.res w U₁) V₀)).fn := hB''.fn_eq ▸ hfr b hb
      have hbcs' : b ∉ cs' := fun h => hcs' b h (Action.names_def μ ▸ Finset.mem_union_right _
        (List.mem_toFinset.mpr hb))
      simp only [Proc.fn_resList, Proc.fn_par, Finset.mem_sdiff, Finset.mem_union,
        List.mem_toFinset, not_and] at hbB
      exact ⟨fun h => (hbB (Or.inl h)) hbcs', fun h => (hbB (Or.inr h)) hbcs'⟩
    obtain ⟨M, hM, hA'M⟩ := Step.resList_inv_of_notMem henv (Step.alpha hA''.symm hs) hcs'
    obtain ⟨W, hW, hMW⟩ := Step.res_inv_of_notMem henv hM hwμ
    have hA'W : A'.EquivAlpha (Proc.resList cs' (.res w W)) :=
      hA'M.trans (Proc.EquivAlpha.resList cs' hMW)
    rcases Step.par_inv hW with
      ⟨U₁', hU₁', _, hWU⟩ | ⟨V₀', hV₀', _, hWV⟩ | ⟨rfl, ν, U₁', V₀', hio, hU₁', hV₀', rfl⟩
    · have hstepB : Step env μ B (Proc.resList cs' (.par (.res w U₁') V₀)) :=
        Step.alpha hB''
          (Step.resList (Step.parL (Step.res hU₁' hwμ) (fun b hb => (hfr2 b hb).2)) hcs')
      exact ⟨_, hstepB, _, _,
        (hA'W.trans (Proc.EquivAlpha.resList cs'
          (.res 1 rfl (fun _ _ => rfl) (by simpa using hWU)))).piStrongBisim env,
        Or.inl ⟨cs', w, U₁', V₀, hwV₀, .refl _, .refl _⟩, PiStrongBisim.refl env _⟩
    · have hwV₀' : w ∉ V₀'.fn := fun hm =>
        (Finset.mem_union.mp (Step.fn_subset henv hV₀' hm)).elim hwV₀
          (fun h => hwμ (Action.names_def μ ▸ Finset.mem_union_right _ h))
      have hstepB : Step env μ B (Proc.resList cs' (.par (.res w U₁) V₀')) :=
        Step.alpha hB'' (Step.resList (Step.parR hV₀' (fun b hb => (hfr2 b hb).1)) hcs')
      exact ⟨_, hstepB, _, _,
        (hA'W.trans (Proc.EquivAlpha.resList cs'
          (.res 1 rfl (fun _ _ => rfl) (by simpa using hWV)))).piStrongBisim env,
        Or.inl ⟨cs', w, U₁, V₀', hwV₀', .refl _, .refl _⟩, PiStrongBisim.refl env _⟩
    · obtain ⟨ν', U₁', V₀', hio', hU₁', hV₀', hν'fr, hcomα⟩ :=
        step_com_fresh henv hU₁' hV₀' hio (U₁.fn ∪ V₀.fn ∪ {w})
      have hwν' : w ∉ ν'.bn := fun h => hν'fr w h (by simp)
      have hwν'names : w ∉ ν'.names := by
        rw [Action.names_def, Finset.mem_union, List.mem_toFinset]
        rintro (hfn | hbn)
        · exact hwV₀ (Step.fn_action_subset henv hV₀' (by simpa using hfn))
        · exact hwν' hbn
      have hwV₀' : w ∉ V₀'.fn := fun hm =>
        (Finset.mem_union.mp (Step.fn_subset henv hV₀' hm)).elim hwV₀
          (fun h => hwν' (by simpa using List.mem_toFinset.mp h))
      have hstepB : Step env .tau B (Proc.resList (cs' ++ ν'.bn) (.par (.res w U₁') V₀')) := by
        rw [Proc.resList_append]
        exact Step.alpha hB''
          (Step.resList (Step.com (Step.res hU₁' hwν'names) hV₀' hio') (by simp))
      have hA'α : A'.EquivAlpha (Proc.resList cs' (.res w (Proc.resList ν'.bn (.par U₁' V₀')))) :=
        hA'W.trans (Proc.EquivAlpha.resList cs'
          (Proc.EquivAlpha.res 1 rfl (fun _ _ => rfl) (by simpa using hcomα)))
      have hA'bisim :
          PiStrongBisim env A' (Proc.resList (cs' ++ ν'.bn) (.res w (.par U₁' V₀'))) := by
        rw [Proc.resList_append]
        exact (hA'α.piStrongBisim env).trans henv
          (PiStrongBisim.resList henv cs'
            (PiStrongBisim.res_resList_swap henv w ν'.bn (.par U₁' V₀')))
      exact ⟨_, hstepB, _, _, hA'bisim,
        Or.inl ⟨cs' ++ ν'.bn, w, U₁', V₀', hwV₀', .refl _, .refl _⟩, PiStrongBisim.refl env _⟩
  have step_bwd : ∀ {cs : List Name} {y : Name} {A B U V A' : Proc Name Const} {μ : Action Name},
      y ∉ V.fn →
      A.EquivAlpha (Proc.resList cs (.par (.res y U) V)) →
      B.EquivAlpha (Proc.resList cs (.res y (.par U V))) →
      Step env μ A A' → (∀ b ∈ μ.bn, b ∉ B.fn) →
      ∃ B', Step env μ B B' ∧ ∃ A₁ B₁,
        PiStrongBisim env A' A₁ ∧ (A₁, B₁) ∈ R ∧ PiStrongBisim env B₁ B' := by
    intro cs y A B U V A' μ hy hA hB hs hfr
    obtain ⟨cs', π, hcs', hα1, hα2⟩ :=
      exists_resList_fresh_pair cs (.par (.res y U) V) (.res y (.par U V)) μ.names
    have hA' : A.EquivAlpha (Proc.resList cs' (.par (.res (π y) (U.perm π)) (V.perm π))) := by
      simpa [Proc.perm_res, Proc.perm_par] using hA.trans hα1
    have hB' : B.EquivAlpha (Proc.resList cs' (.res (π y) (.par (U.perm π) (V.perm π)))) := by
      simpa [Proc.perm_res, Proc.perm_par] using hB.trans hα2
    set y₀ := π y; set U₀ := U.perm π; set V₀ := V.perm π
    have hy₀ : y₀ ∉ V₀.fn := by simpa [y₀, V₀, Proc.fn_perm] using hy
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset
      (μ.names ∪ U₀.fn ∪ V₀.fn ∪ cs'.toFinset ∪ {y₀})
    have hwμ : w ∉ μ.names := fun h => hw (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
    have hwU₀ : w ∉ U₀.fn := fun h => hw (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))))
    have hwV₀ : w ∉ V₀.fn := fun h => hw (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    let τ : Equiv.Perm Name := Equiv.swap y₀ w
    set U₁ := U₀.perm τ
    have hV₀τ : (V₀.perm τ).EquivAlpha V₀ := Proc.EquivAlpha.perm_of_eqOn_fn fun z hz =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hy₀ (h ▸ hz)) (fun h => hwV₀ (h ▸ hz))
    have hres_swap : (Proc.res y₀ (.par U₀ V₀)).EquivAlpha (.res w (.par U₁ V₀)) := by
      refine .res τ (by simp [τ]) (fun z hz => ?_) ?_
      · rw [Finset.mem_erase, Proc.fn_par, Finset.mem_union] at hz
        exact Equiv.swap_apply_of_ne_of_ne hz.1 (fun hzw =>
          hz.2.elim (fun h => hwU₀ (hzw ▸ h)) (fun h => hwV₀ (hzw ▸ h)))
      · simp [U₁, Proc.perm_par, hV₀τ, Proc.EquivAlpha.refl]
    have hresU_swap : (Proc.res y₀ U₀).EquivAlpha (.res w U₁) :=
      @Proc.EquivAlpha.res_swap_fresh _ _ _ y₀ w U₀ hwU₀
    have hA'' : A.EquivAlpha (Proc.resList cs' (.par (.res w U₁) V₀)) :=
      hA'.trans (Proc.EquivAlpha.resList cs' (.par hresU_swap (.refl _)))
    have hB'' : B.EquivAlpha (Proc.resList cs' (.res w (.par U₁ V₀))) :=
      hB'.trans (Proc.EquivAlpha.resList cs' hres_swap)
    have hfr2 : ∀ b ∈ μ.bn, b ∉ U₁.fn ∧ b ∉ V₀.fn := by
      intro b hb
      have hbB : b ∉ (Proc.resList cs' (.res w (.par U₁ V₀))).fn := hB''.fn_eq ▸ hfr b hb
      have hbcs' : b ∉ cs' := fun h => hcs' b h (Action.names_def μ ▸ Finset.mem_union_right _
        (List.mem_toFinset.mpr hb))
      have hbw : b ≠ w := fun h => hwμ (h ▸ Action.names_def μ ▸ Finset.mem_union_right _
        (List.mem_toFinset.mpr hb))
      simp only [Proc.fn_resList, Proc.fn_res, Proc.fn_par, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_union, List.mem_toFinset, not_and] at hbB
      exact ⟨fun h => (hbB ⟨hbw, Or.inl h⟩) hbcs', fun h => (hbB ⟨hbw, Or.inr h⟩) hbcs'⟩
    obtain ⟨W, hW, hA'W⟩ := Step.resList_inv_of_notMem henv (Step.alpha hA''.symm hs) hcs'
    rcases Step.par_inv hW with
      ⟨RU', hRU', _, hWU⟩ | ⟨V₀', hV₀', _, hWV⟩ | ⟨rfl, ν, RU', V₀', hio, hRU', hV₀', rfl⟩
    · obtain ⟨U₁', hU₁', hRU'α⟩ := Step.res_inv_of_notMem henv hRU' hwμ
      have hstepB : Step env μ B (Proc.resList cs' (.res w (.par U₁' V₀))) :=
        Step.alpha hB''
          (Step.resList (Step.res (Step.parL hU₁' (fun b hb => (hfr2 b hb).2)) hwμ) hcs')
      exact ⟨_, hstepB, _, _,
        (hA'W.trans (Proc.EquivAlpha.resList cs' (hWU.trans (.par hRU'α (.refl _))))).piStrongBisim
          env,
        Or.inr ⟨cs', w, U₁', V₀, hwV₀, .refl _, .refl _⟩, PiStrongBisim.refl env _⟩
    · have hwV₀' : w ∉ V₀'.fn := fun hm =>
        (Finset.mem_union.mp (Step.fn_subset henv hV₀' hm)).elim hwV₀
          (fun h => hwμ (Action.names_def μ ▸ Finset.mem_union_right _ h))
      have hstepB : Step env μ B (Proc.resList cs' (.res w (.par U₁ V₀'))) :=
        Step.alpha hB''
          (Step.resList (Step.res (Step.parR hV₀' (fun b hb => (hfr2 b hb).1)) hwμ) hcs')
      exact ⟨_, hstepB, _, _,
        (hA'W.trans (Proc.EquivAlpha.resList cs' hWV)).piStrongBisim env,
        Or.inr ⟨cs', w, U₁, V₀', hwV₀', .refl _, .refl _⟩, PiStrongBisim.refl env _⟩
    · obtain ⟨ν', RU₁', V₀'', hio', hRU₁', hV₀'', hν'fr, hcomα⟩ :=
        step_com_fresh henv hRU' hV₀' hio ((Proc.res w U₁).fn ∪ V₀.fn ∪ {w})
      have hwν' : w ∉ ν'.bn := fun h => hν'fr w h (by simp)
      have hwν'names : w ∉ ν'.names := by
        rw [Action.names_def, Finset.mem_union, List.mem_toFinset]
        rintro (hfn | hbn)
        · exact hwV₀ (Step.fn_action_subset henv hV₀'' (by simpa using hfn))
        · exact hwν' hbn
      obtain ⟨U₁', hU₁', hRU'α⟩ := Step.res_inv_of_notMem henv hRU₁' hwν'names
      have hwV₀' : w ∉ V₀''.fn := fun hm =>
        (Finset.mem_union.mp (Step.fn_subset henv hV₀'' hm)).elim hwV₀
          (fun h => hwν' (by simpa using List.mem_toFinset.mp h))
      have hstepB : Step env .tau B
          (Proc.resList cs' (.res w (Proc.resList ν'.bn (.par U₁' V₀'')))) :=
        Step.alpha hB''
          (Step.resList (Step.res (Step.com hU₁' hV₀'' hio') (by simp)) (by simp))
      have hA'α :
          A'.EquivAlpha (Proc.resList (cs' ++ ν'.bn) (.par (.res w U₁') V₀'')) := by
        rw [Proc.resList_append]
        exact hA'W.trans (Proc.EquivAlpha.resList cs'
          (hcomα.trans (Proc.EquivAlpha.resList ν'.bn (.par hRU'α (.refl _)))))
      have hB'bisim :
          PiStrongBisim env (Proc.resList (cs' ++ ν'.bn) (.res w (.par U₁' V₀'')))
            (Proc.resList cs' (.res w (Proc.resList ν'.bn (.par U₁' V₀'')))) := by
        rw [Proc.resList_append]
        exact (PiStrongBisim.resList henv cs'
          (PiStrongBisim.res_resList_swap henv w ν'.bn (.par U₁' V₀''))).symm
      exact ⟨_, hstepB, _, _, hA'α.piStrongBisim env,
        Or.inr ⟨cs' ++ ν'.bn, w, U₁', V₀'', hwV₀', .refl _, .refl _⟩, hB'bisim⟩
  rintro A B (⟨cs, y, U, V, hy, hA, hB⟩ | ⟨cs, y, U, V, hy, hA, hB⟩) μ A' hs hfr
  · dsimp only at *; exact step_fwd hy hA hB hs hfr
  · dsimp only at *; exact step_bwd hy hA hB hs hfr

/-- Scope extrusion on the right: `(ν x)(P | Q)` is strongly bisimilar to `P | (ν x) Q` when
`x ∉ P.fn`. -/
theorem PiStrongBisim.res_par_right [Infinite Name] {env : ConstEnv Name Const}
    (henv : env.IsClosed) {x : Name} {P Q : Proc Name Const} (hx : x ∉ P.fn) :
    PiStrongBisim env (.res x (.par P Q)) (.par P (.res x Q)) :=
  (PiStrongBisim.res henv x (PiStrongBisim.par_comm henv P Q)).trans henv
    ((PiStrongBisim.res_par_left henv hx).trans henv
      (PiStrongBisim.par_comm henv (.res x Q) P))

/-- Unused restriction elimination: `(ν x) P` is strongly bisimilar to `P` when `x ∉ P.fn`. -/
theorem PiStrongBisim.res_unused [Infinite Name] {env : ConstEnv Name Const} (henv : env.IsClosed)
    {x : Name} {P : Proc Name Const} (hx : x ∉ P.fn) :
    PiStrongBisim env (.res x P) P := by
  let R : SetRel (Proc Name Const) (Proc Name Const) :=
    {p | (∃ y Q, y ∉ Q.fn ∧ p.1.EquivAlpha (.res y Q) ∧ p.2.EquivAlpha Q) ∨
         (∃ y Q, y ∉ Q.fn ∧ p.1.EquivAlpha Q ∧ p.2.EquivAlpha (.res y Q))}
  refine (piStrongBisim_iff ..).mpr ⟨R, (isPiStrongBisimulation_iff ..).mpr ⟨⟨by
    rintro A B (⟨y, Q, hy, hA, hB⟩ | ⟨y, Q, hy, hA, hB⟩)
    · exact Or.inr ⟨y, Q, hy, hB, hA⟩
    · exact Or.inl ⟨y, Q, hy, hB, hA⟩⟩, ?_⟩, Or.inl ⟨x, P, hx, .refl _, .refl _⟩⟩
  rintro A B (⟨y, Q, hy, hA, hB⟩ | ⟨y, Q, hy, hA, hB⟩) μ A' hs _
  · dsimp only at *
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (μ.names ∪ Q.fn ∪ {y})
    have hwμ : w ∉ μ.names :=
      fun h => hw (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hwQ : w ∉ Q.fn :=
      fun h => hw (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    let τ : Equiv.Perm Name := Equiv.swap y w
    have hQτ : (Q.perm τ).EquivAlpha Q := Proc.EquivAlpha.perm_of_eqOn_fn fun z hz =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hy (h ▸ hz)) (fun h => hwQ (h ▸ hz))
    have hswap : (Proc.res y Q).EquivAlpha (.res w Q) :=
      (@Proc.EquivAlpha.res_swap_fresh _ _ _ y w Q hwQ).trans
        (.res 1 rfl (fun _ _ => rfl) (by simpa using hQτ))
    obtain ⟨Q', hQ', hA'Q'⟩ :=
      Step.res_inv_of_notMem henv (Step.alpha (hA.trans hswap).symm hs) hwμ
    have hwQ' : w ∉ Q'.fn := fun hm =>
      (Finset.mem_union.mp (Step.fn_subset henv hQ' hm)).elim hwQ
        (fun h => hwμ (Action.names_def μ ▸ Finset.mem_union_right _ h))
    exact ⟨Q', Step.alpha hB hQ', Or.inl ⟨w, Q', hwQ', hA'Q', .refl _⟩⟩
  · obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (μ.names ∪ Q.fn ∪ B.fn ∪ {y})
    have hwμ : w ∉ μ.names := fun h => hw (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    have hwQ : w ∉ Q.fn := fun h => hw (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    let τ : Equiv.Perm Name := Equiv.swap y w
    have hQτ : (Q.perm τ).EquivAlpha Q := Proc.EquivAlpha.perm_of_eqOn_fn fun z hz =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hy (h ▸ hz)) (fun h => hwQ (h ▸ hz))
    have hswap : (Proc.res y Q).EquivAlpha (.res w Q) :=
      (@Proc.EquivAlpha.res_swap_fresh _ _ _ y w Q hwQ).trans
        (.res 1 rfl (fun _ _ => rfl) (by simpa using hQτ))
    have hQ' : Step env μ Q A' := Step.alpha hA.symm hs
    have hwA' : w ∉ A'.fn := fun hm =>
      (Finset.mem_union.mp (Step.fn_subset henv hQ' hm)).elim hwQ
        (fun h => hwμ (Action.names_def μ ▸ Finset.mem_union_right _ h))
    exact ⟨.res w A', Step.alpha (hB.trans hswap) (Step.res hQ' hwμ),
      Or.inr ⟨w, A', hwA', .refl _, .refl _⟩⟩

private theorem PiStrongBisim.resList_par_left [Infinite Name] {env : ConstEnv Name Const}
    (henv : env.IsClosed) (cs : List Name) {P Q : Proc Name Const} (hcs : ∀ c ∈ cs, c ∉ Q.fn) :
    PiStrongBisim env (Proc.resList cs (.par P Q)) (.par (Proc.resList cs P) Q) := by
  induction cs with
  | nil => rw [Proc.resList_nil, Proc.resList_nil]
  | cons c cs ih =>
    rw [Proc.resList_cons, Proc.resList_cons]
    exact (PiStrongBisim.res henv c (ih fun x hx => hcs x (List.mem_cons_of_mem c hx))).trans henv
      (PiStrongBisim.res_par_left henv (hcs c (List.mem_cons_self ..)))

private theorem PiStrongBisim.resList_par_right [Infinite Name] {env : ConstEnv Name Const}
    (henv : env.IsClosed) (cs : List Name) {P Q : Proc Name Const} (hcs : ∀ c ∈ cs, c ∉ P.fn) :
    PiStrongBisim env (Proc.resList cs (.par P Q)) (.par P (Proc.resList cs Q)) := by
  induction cs with
  | nil => rw [Proc.resList_nil, Proc.resList_nil]
  | cons c cs ih =>
    rw [Proc.resList_cons, Proc.resList_cons]
    exact (PiStrongBisim.res henv c (ih fun x hx => hcs x (List.mem_cons_of_mem c hx))).trans henv
      (PiStrongBisim.res_par_right henv (hcs c (List.mem_cons_self ..)))

private theorem par_assoc_step_fwd [Infinite Name] {env : ConstEnv Name Const}
    (henv : env.IsClosed) {cs : List Name} {A B U V W A' : Proc Name Const} {μ : Action Name}
    (hA : A.EquivAlpha (Proc.resList cs (.par (.par U V) W)))
    (hB : B.EquivAlpha (Proc.resList cs (.par U (.par V W))))
    (hs : Step env μ A A') (hfr : ∀ b ∈ μ.bn, b ∉ B.fn) :
    ∃ B', Step env μ B B' ∧ ∃ cs' U' V' W',
      PiStrongBisim env A' (Proc.resList cs' (.par (.par U' V') W')) ∧
      PiStrongBisim env (Proc.resList cs' (.par U' (.par V' W'))) B' := by
  obtain ⟨cs', π, M, hcs', hB', hfr2, hM, hA'M⟩ := resList_par_step_inv henv hA hB hs hfr
  set U₁ := U.perm π; set V₁ := V.perm π; set W₁ := W.perm π
  have hfrUVW : ∀ b ∈ μ.bn, b ∉ U₁.fn ∧ b ∉ V₁.fn ∧ b ∉ W₁.fn := by
    intro b hb; have h := hfr2 b hb
    simp only [Proc.perm_par, Proc.fn_par, Finset.mem_union, not_or] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2⟩
  rcases Step.par_inv (by simpa [Proc.perm_par] using hM) with
    ⟨UV', hUV', _, hMα⟩ | ⟨W₁', hW₁', _, hMW⟩ | ⟨rfl, ν, UV', W₁', hio, hUV', hW₁', rfl⟩
  · rcases Step.par_inv hUV' with
      ⟨U₁', hU₁', _, hUVα⟩ | ⟨V₁', hV₁', _, hUVα⟩ | ⟨rfl, ν, U₁', V₁', hio, hU₁', hV₁', rfl⟩
    · have hstepB : Step env μ B (Proc.resList cs' (.par U₁' (.par V₁ W₁))) :=
        Step.alpha (by simpa [Proc.perm_par] using hB')
          (Step.resList (Step.parL hU₁' (fun b hb => by
            simp [Proc.fn_par, (hfrUVW b hb).2.1, (hfrUVW b hb).2.2])) hcs')
      exact ⟨_, hstepB, cs', U₁', V₁, W₁,
        (hA'M.trans (Proc.EquivAlpha.resList cs'
          (hMα.trans (.par hUVα (.refl _))))).piStrongBisim env,
        PiStrongBisim.refl env _⟩
    · have hstepB : Step env μ B (Proc.resList cs' (.par U₁ (.par V₁' W₁))) :=
        Step.alpha (by simpa [Proc.perm_par] using hB')
          (Step.resList (Step.parR (Step.parL hV₁' (fun b hb => (hfrUVW b hb).2.2))
            (fun b hb => (hfrUVW b hb).1)) hcs')
      exact ⟨_, hstepB, cs', U₁, V₁', W₁,
        (hA'M.trans (Proc.EquivAlpha.resList cs'
          (hMα.trans (.par hUVα (.refl _))))).piStrongBisim env,
        PiStrongBisim.refl env _⟩
    · obtain ⟨ν', U₁'', V₁'', hio', hU₁'', hV₁'', hν'fr, hcomα⟩ :=
        step_com_fresh henv hU₁' hV₁' hio (U₁.fn ∪ V₁.fn ∪ W₁.fn)
      have hstepB : Step env .tau B
          (Proc.resList (cs' ++ ν'.bn) (.par U₁'' (.par V₁'' W₁))) := by
        rw [Proc.resList_append]
        exact Step.alpha (by simpa [Proc.perm_par] using hB')
          (Step.resList (Step.com hU₁'' (Step.parL hV₁'' (fun b hb hm =>
            hν'fr b (by simpa using hb) (Finset.mem_union_right _ hm))) hio') (by simp))
      have hW₁ : ∀ b ∈ ν'.bn, b ∉ W₁.fn := fun b hb hm =>
        hν'fr b hb (Finset.mem_union_right _ hm)
      have hA'bisim :
          PiStrongBisim env A' (Proc.resList (cs' ++ ν'.bn) (.par (.par U₁'' V₁'') W₁)) := by
        rw [Proc.resList_append]
        exact ((hA'M.trans (Proc.EquivAlpha.resList cs'
          (hMα.trans (.par hcomα (.refl _))))).piStrongBisim env).trans henv
          (PiStrongBisim.resList henv cs' (PiStrongBisim.resList_par_left henv ν'.bn hW₁).symm)
      exact ⟨_, hstepB, cs' ++ ν'.bn, U₁'', V₁'', W₁, hA'bisim, PiStrongBisim.refl env _⟩
  · have hstepB : Step env μ B (Proc.resList cs' (.par U₁ (.par V₁ W₁'))) :=
      Step.alpha (by simpa [Proc.perm_par] using hB')
        (Step.resList (Step.parR (Step.parR hW₁' (fun b hb => (hfrUVW b hb).2.1))
          (fun b hb => (hfrUVW b hb).1)) hcs')
    exact ⟨_, hstepB, cs', U₁, V₁, W₁',
      (hA'M.trans (Proc.EquivAlpha.resList cs' hMW)).piStrongBisim env, PiStrongBisim.refl env _⟩
  · rcases Step.par_inv hUV' with
      ⟨U₁', hU₁', _, hUVα⟩ | ⟨V₁', hV₁', _, hUVα⟩ | ⟨hτ, _, _, _, _, _, _, _⟩
    · obtain ⟨ν', U₁'', W₁'', hio', hU₁'', hW₁'', hν'fr, hcomα⟩ :=
        step_com_fresh henv hU₁' hW₁' hio (U₁.fn ∪ V₁.fn ∪ W₁.fn)
      have hstepB : Step env .tau B
          (Proc.resList (cs' ++ ν'.bn) (.par U₁'' (.par V₁ W₁''))) := by
        rw [Proc.resList_append]
        exact Step.alpha (by simpa [Proc.perm_par] using hB')
          (Step.resList (Step.com hU₁'' (Step.parR hW₁'' (fun b hb hm =>
            hν'fr b (by simpa using hb)
              (Finset.mem_union_left _ (Finset.mem_union_right _ hm)))) hio') (by simp))
      have hV₁ : ∀ b ∈ ν'.bn, b ∉ V₁.fn := fun b hb hm =>
        hν'fr b hb (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
      have hV₁₀ : ∀ b ∈ ν.bn, b ∉ V₁.fn := fun b hb hm => by
        have hwf := (Action.isWellFormed_iff ν (Proc.par U₁ V₁).fn).mp hUV'.isWellFormed
        exact (hwf.2 b hb).2 (Proc.fn_par U₁ V₁ ▸ Finset.mem_union_right _ hm)
      have hA'α :
          A'.EquivAlpha (Proc.resList (cs' ++ ν'.bn) (.par (.par U₁'' V₁) W₁'')) := by
        rw [Proc.resList_append]
        refine hA'M.trans (Proc.EquivAlpha.resList cs'
          ((Proc.EquivAlpha.resList ν.bn (.par hUVα (.refl _))).trans ?_))
        exact resList_par_map (fun X Y => .par (.par X V₁) Y) V₁
          (fun hX hY => .par (.par hX (.refl _)) hY)
          (fun σ X Y hfix => by
            rw [Proc.perm_par, Proc.perm_par]
            exact .par (.par (.refl _) (Proc.EquivAlpha.perm_of_eqOn_fn hfix)) (.refl _))
          (fun X Y x hx => by
            simp only [Proc.fn_par, Finset.mem_union] at hx ⊢
            rcases hx with (h | h) | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
            · exact Or.inl (Or.inr h))
          hcomα hV₁₀ hV₁
      exact ⟨_, hstepB, cs' ++ ν'.bn, U₁'', V₁, W₁'', hA'α.piStrongBisim env,
        PiStrongBisim.refl env _⟩
    · obtain ⟨ν', V₁'', W₁'', hio', hV₁'', hW₁'', hν'fr, hcomα⟩ :=
        step_com_fresh henv hV₁' hW₁' hio (U₁.fn ∪ V₁.fn ∪ W₁.fn)
      have hstepB : Step env .tau B
          (Proc.resList cs' (.par U₁ (Proc.resList ν'.bn (.par V₁'' W₁'')))) :=
        Step.alpha (by simpa [Proc.perm_par] using hB')
          (Step.resList (Step.parR (Step.com hV₁'' hW₁'' hio') (by simp)) (by simp))
      have hU₁ : ∀ b ∈ ν'.bn, b ∉ U₁.fn := fun b hb hm =>
        hν'fr b hb (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
      have hU₁₀ : ∀ b ∈ ν.bn, b ∉ U₁.fn := fun b hb hm => by
        have hwf := (Action.isWellFormed_iff ν (Proc.par U₁ V₁).fn).mp hUV'.isWellFormed
        exact (hwf.2 b hb).2 (Proc.fn_par U₁ V₁ ▸ Finset.mem_union_left _ hm)
      have hA'α :
          A'.EquivAlpha (Proc.resList (cs' ++ ν'.bn) (.par (.par U₁ V₁'') W₁'')) := by
        rw [Proc.resList_append]
        refine hA'M.trans (Proc.EquivAlpha.resList cs'
          ((Proc.EquivAlpha.resList ν.bn (.par hUVα (.refl _))).trans ?_))
        exact resList_par_map (fun X Y => .par (.par U₁ X) Y) U₁
          (fun hX hY => .par (.par (.refl _) hX) hY)
          (fun σ X Y hfix => by
            rw [Proc.perm_par, Proc.perm_par]
            exact .par (.par (Proc.EquivAlpha.perm_of_eqOn_fn hfix) (.refl _)) (.refl _))
          (fun X Y x hx => by
            simp only [Proc.fn_par, Finset.mem_union] at hx ⊢
            rcases hx with (h | h) | h
            · exact Or.inr h
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h))
          hcomα hU₁₀ hU₁
      have hB'bisim :
          PiStrongBisim env (Proc.resList (cs' ++ ν'.bn) (.par U₁ (.par V₁'' W₁'')))
            (Proc.resList cs' (.par U₁ (Proc.resList ν'.bn (.par V₁'' W₁'')))) := by
        rw [Proc.resList_append]
        exact PiStrongBisim.resList henv cs' (PiStrongBisim.resList_par_right henv ν'.bn hU₁)
      exact ⟨_, hstepB, cs' ++ ν'.bn, U₁, V₁'', W₁'', hA'α.piStrongBisim env, hB'bisim⟩
    · simp [hτ] at hio

private theorem par_assoc_step_bwd [Infinite Name] {env : ConstEnv Name Const}
    (henv : env.IsClosed) {cs : List Name} {A B U V W A' : Proc Name Const} {μ : Action Name}
    (hA : A.EquivAlpha (Proc.resList cs (.par U (.par V W))))
    (hB : B.EquivAlpha (Proc.resList cs (.par (.par U V) W)))
    (hs : Step env μ A A') (hfr : ∀ b ∈ μ.bn, b ∉ B.fn) :
    ∃ B', Step env μ B B' ∧ ∃ cs' U' V' W',
      PiStrongBisim env A' (Proc.resList cs' (.par U' (.par V' W'))) ∧
      PiStrongBisim env (Proc.resList cs' (.par (.par U' V') W')) B' := by
  obtain ⟨cs', π, M, hcs', hB', hfr2, hM, hA'M⟩ := resList_par_step_inv henv hA hB hs hfr
  set U₁ := U.perm π; set V₁ := V.perm π; set W₁ := W.perm π
  have hfrUVW : ∀ b ∈ μ.bn, b ∉ U₁.fn ∧ b ∉ V₁.fn ∧ b ∉ W₁.fn := by
    intro b hb; have h := hfr2 b hb
    simp only [Proc.perm_par, Proc.fn_par, Finset.mem_union, not_or] at h ⊢
    exact ⟨h.1.1, h.1.2, h.2⟩
  rcases Step.par_inv (by simpa [Proc.perm_par] using hM) with
    ⟨U₁', hU₁', _, hMW⟩ | ⟨VW', hVW', _, hMα⟩ | ⟨rfl, ν, U₁', VW', hio, hU₁', hVW', rfl⟩
  · have hstepB : Step env μ B (Proc.resList cs' (.par (.par U₁' V₁) W₁)) :=
      Step.alpha (by simpa [Proc.perm_par] using hB')
        (Step.resList (Step.parL (Step.parL hU₁' (fun b hb => (hfrUVW b hb).2.1))
          (fun b hb => (hfrUVW b hb).2.2)) hcs')
    exact ⟨_, hstepB, cs', U₁', V₁, W₁,
      (hA'M.trans (Proc.EquivAlpha.resList cs' hMW)).piStrongBisim env, PiStrongBisim.refl env _⟩
  · rcases Step.par_inv hVW' with
      ⟨V₁', hV₁', _, hVWα⟩ | ⟨W₁', hW₁', _, hVWα⟩ | ⟨rfl, ν, V₁', W₁', hio, hV₁', hW₁', rfl⟩
    · have hstepB : Step env μ B (Proc.resList cs' (.par (.par U₁ V₁') W₁)) :=
        Step.alpha (by simpa [Proc.perm_par] using hB')
          (Step.resList (Step.parL (Step.parR hV₁' (fun b hb => (hfrUVW b hb).1))
            (fun b hb => (hfrUVW b hb).2.2)) hcs')
      exact ⟨_, hstepB, cs', U₁, V₁', W₁,
        (hA'M.trans (Proc.EquivAlpha.resList cs'
          (hMα.trans (.par (.refl _) hVWα)))).piStrongBisim env,
        PiStrongBisim.refl env _⟩
    · have hstepB : Step env μ B (Proc.resList cs' (.par (.par U₁ V₁) W₁')) :=
        Step.alpha (by simpa [Proc.perm_par] using hB')
          (Step.resList (Step.parR hW₁' (fun b hb => by
            simp [Proc.fn_par, (hfrUVW b hb).1, (hfrUVW b hb).2.1])) hcs')
      exact ⟨_, hstepB, cs', U₁, V₁, W₁',
        (hA'M.trans (Proc.EquivAlpha.resList cs'
          (hMα.trans (.par (.refl _) hVWα)))).piStrongBisim env,
        PiStrongBisim.refl env _⟩
    · obtain ⟨ν', V₁'', W₁'', hio', hV₁'', hW₁'', hν'fr, hcomα⟩ :=
        step_com_fresh henv hV₁' hW₁' hio (U₁.fn ∪ V₁.fn ∪ W₁.fn)
      have hstepB : Step env .tau B
          (Proc.resList (cs' ++ ν'.bn) (.par (.par U₁ V₁'') W₁'')) := by
        rw [Proc.resList_append]
        exact Step.alpha (by simpa [Proc.perm_par] using hB')
          (Step.resList (Step.com (Step.parR hV₁'' (fun b hb hm =>
            hν'fr b hb (Finset.mem_union_left _ (Finset.mem_union_left _ hm))))
            hW₁'' hio') (by simp))
      have hU₁ : ∀ b ∈ ν'.bn, b ∉ U₁.fn := fun b hb hm =>
        hν'fr b hb (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
      have hA'bisim :
          PiStrongBisim env A' (Proc.resList (cs' ++ ν'.bn) (.par U₁ (.par V₁'' W₁''))) := by
        rw [Proc.resList_append]
        exact ((hA'M.trans (Proc.EquivAlpha.resList cs'
          (hMα.trans (.par (.refl _) hcomα)))).piStrongBisim env).trans henv
          (PiStrongBisim.resList henv cs'
            (PiStrongBisim.resList_par_right henv ν'.bn hU₁).symm)
      exact ⟨_, hstepB, cs' ++ ν'.bn, U₁, V₁'', W₁'', hA'bisim, PiStrongBisim.refl env _⟩
  · rcases Step.par_inv hVW' with
      ⟨V₁', hV₁', _, hVWα⟩ | ⟨W₁', hW₁', _, hVWα⟩ | ⟨hτ, _, _, _, _, _, _, _⟩
    · obtain ⟨ν', U₁'', V₁'', hio', hU₁'', hV₁'', hν'fr, hcomα⟩ :=
        step_com_fresh henv hU₁' hV₁' hio (U₁.fn ∪ V₁.fn ∪ W₁.fn)
      have hstepB : Step env .tau B
          (Proc.resList cs' (.par (Proc.resList ν'.bn (.par U₁'' V₁'')) W₁)) :=
        Step.alpha (by simpa [Proc.perm_par] using hB')
          (Step.resList (Step.parL (Step.com hU₁'' hV₁'' hio') (by simp)) (by simp))
      have hW₁ : ∀ b ∈ ν'.bn, b ∉ W₁.fn := fun b hb hm =>
        hν'fr b hb (Finset.mem_union_right _ hm)
      have hW₁₀ : ∀ b ∈ ν.bn, b ∉ W₁.fn := fun b hb hm => by
        have hwf := (Action.isWellFormed_iff ν.comp (Proc.par V₁ W₁).fn).mp hVW'.isWellFormed
        exact (hwf.2 b (by simpa using hb)).2 (Proc.fn_par V₁ W₁ ▸ Finset.mem_union_right _ hm)
      have hA'α :
          A'.EquivAlpha (Proc.resList (cs' ++ ν'.bn) (.par U₁'' (.par V₁'' W₁))) := by
        rw [Proc.resList_append]
        refine hA'M.trans (Proc.EquivAlpha.resList cs'
          ((Proc.EquivAlpha.resList ν.bn (.par (.refl _) hVWα)).trans ?_))
        exact resList_par_map (fun X Y => .par X (.par Y W₁)) W₁
          (fun hX hY => .par hX (.par hY (.refl _)))
          (fun σ X Y hfix => by
            rw [Proc.perm_par, Proc.perm_par]
            exact .par (.refl _) (.par (.refl _) (Proc.EquivAlpha.perm_of_eqOn_fn hfix)))
          (fun X Y x hx => by
            simp only [Proc.fn_par, Finset.mem_union] at hx ⊢
            rcases hx with h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr h)
          hcomα hW₁₀ hW₁
      have hB'bisim :
          PiStrongBisim env (Proc.resList (cs' ++ ν'.bn) (.par (.par U₁'' V₁'') W₁))
            (Proc.resList cs' (.par (Proc.resList ν'.bn (.par U₁'' V₁'')) W₁)) := by
        rw [Proc.resList_append]
        exact PiStrongBisim.resList henv cs' (PiStrongBisim.resList_par_left henv ν'.bn hW₁)
      exact ⟨_, hstepB, cs' ++ ν'.bn, U₁'', V₁'', W₁, hA'α.piStrongBisim env, hB'bisim⟩
    · obtain ⟨ν', U₁'', W₁'', hio', hU₁'', hW₁'', hν'fr, hcomα⟩ :=
        step_com_fresh henv hU₁' hW₁' hio (U₁.fn ∪ V₁.fn ∪ W₁.fn)
      have hstepB : Step env .tau B
          (Proc.resList (cs' ++ ν'.bn) (.par (.par U₁'' V₁) W₁'')) := by
        rw [Proc.resList_append]
        exact Step.alpha (by simpa [Proc.perm_par] using hB')
          (Step.resList (Step.com (Step.parL hU₁'' (fun b hb hm =>
            hν'fr b hb (Finset.mem_union_left _ (Finset.mem_union_right _ hm))))
            hW₁'' hio') (by simp))
      have hV₁ : ∀ b ∈ ν'.bn, b ∉ V₁.fn := fun b hb hm =>
        hν'fr b hb (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
      have hV₁₀ : ∀ b ∈ ν.bn, b ∉ V₁.fn := fun b hb hm => by
        have hwf := (Action.isWellFormed_iff ν.comp (Proc.par V₁ W₁).fn).mp hVW'.isWellFormed
        exact (hwf.2 b (by simpa using hb)).2 (Proc.fn_par V₁ W₁ ▸ Finset.mem_union_left _ hm)
      have hA'α :
          A'.EquivAlpha (Proc.resList (cs' ++ ν'.bn) (.par U₁'' (.par V₁ W₁''))) := by
        rw [Proc.resList_append]
        refine hA'M.trans (Proc.EquivAlpha.resList cs'
          ((Proc.EquivAlpha.resList ν.bn (.par (.refl _) hVWα)).trans ?_))
        exact resList_par_map (fun X Y => .par X (.par V₁ Y)) V₁
          (fun hX hY => .par hX (.par (.refl _) hY))
          (fun σ X Y hfix => by
            rw [Proc.perm_par, Proc.perm_par]
            exact .par (.refl _) (.par (Proc.EquivAlpha.perm_of_eqOn_fn hfix) (.refl _)))
          (fun X Y x hx => by
            simp only [Proc.fn_par, Finset.mem_union] at hx ⊢
            rcases hx with h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
            · exact Or.inl (Or.inr h))
          hcomα hV₁₀ hV₁
      exact ⟨_, hstepB, cs' ++ ν'.bn, U₁'', V₁, W₁'', hA'α.piStrongBisim env,
        PiStrongBisim.refl env _⟩
    · have hio' := (Action.comp_isIO ν).mpr hio
      simp [hτ] at hio'

/-- Parallel composition is associative up to strong bisimilarity. -/
theorem PiStrongBisim.par_assoc [Infinite Name] {env : ConstEnv Name Const} (henv : env.IsClosed)
    (P Q R : Proc Name Const) :
    PiStrongBisim env (.par (.par P Q) R) (.par P (.par Q R)) := by
  let S : SetRel (Proc Name Const) (Proc Name Const) :=
    {p | (∃ cs U V W,
        p.1.EquivAlpha (Proc.resList cs (.par (.par U V) W)) ∧
        p.2.EquivAlpha (Proc.resList cs (.par U (.par V W)))) ∨
      (∃ cs U V W,
        p.1.EquivAlpha (Proc.resList cs (.par U (.par V W))) ∧
        p.2.EquivAlpha (Proc.resList cs (.par (.par U V) W)))}
  have hsym : S.IsSymm := ⟨by
    rintro A B (⟨cs, U, V, W, hA, hB⟩ | ⟨cs, U, V, W, hA, hB⟩)
    · exact Or.inr ⟨cs, U, V, W, hB, hA⟩
    · exact Or.inl ⟨cs, U, V, W, hB, hA⟩⟩
  have hequiv : ∀ (π : Equiv.Perm Name) {A B : Proc Name Const},
      (A, B) ∈ S → (A.perm π, B.perm π) ∈ S := by
    rintro π A B (⟨cs, U, V, W, hA, hB⟩ | ⟨cs, U, V, W, hA, hB⟩)
    · exact Or.inl ⟨cs.map π, U.perm π, V.perm π, W.perm π,
        by simpa [Proc.perm_resList, Proc.perm_par] using hA.perm π,
        by simpa [Proc.perm_resList, Proc.perm_par] using hB.perm π⟩
    · exact Or.inr ⟨cs.map π, U.perm π, V.perm π, W.perm π,
        by simpa [Proc.perm_resList, Proc.perm_par] using hA.perm π,
        by simpa [Proc.perm_resList, Proc.perm_par] using hB.perm π⟩
  refine piStrongBisim_of_upTo_strongBisim henv S hsym hequiv ?_
    (Or.inl ⟨[], P, Q, R, by simp [Proc.EquivAlpha.refl], by simp [Proc.EquivAlpha.refl]⟩)
  rintro A B (⟨cs, U, V, W, hA, hB⟩ | ⟨cs, U, V, W, hA, hB⟩) μ A' hs hfr
  · dsimp only at *
    obtain ⟨B', hB', cs', U', V', W', h1, h2⟩ := par_assoc_step_fwd henv hA hB hs hfr
    exact ⟨B', hB', _, _, h1, Or.inl ⟨cs', U', V', W', .refl _, .refl _⟩, h2⟩
  · dsimp only at *
    obtain ⟨B', hB', cs', U', V', W', h1, h2⟩ := par_assoc_step_bwd henv hA hB hs hfr
    exact ⟨B', hB', _, _, h1, Or.inr ⟨cs', U', V', W', .refl _, .refl _⟩, h2⟩

/-- Strict inclusion `PiExpands ⊂ PiWeakBisim`: there exist a closed environment and processes
`P, Q` such that `PiWeakBisim env P Q` and `PiExpands env Q P`, while `¬ PiExpands env P Q`. -/
theorem exists_piWeakBisim_not_piExpands :
    ∃ (env : ConstEnv ℕ Empty) (P Q : Proc ℕ Empty),
      env.IsClosed ∧ PiWeakBisim env P Q ∧ PiExpands env Q P ∧ ¬ PiExpands env P Q := by
  let env : ConstEnv ℕ Empty := Empty.elim
  let P : Proc ℕ Empty := .res 0 (.par (.bout 0 [] .nil) (.inp 0 [] .nil))
  let Q : Proc ℕ Empty := .nil
  have henv : env.IsClosed := (ConstEnv.isClosed_iff env).mpr fun k => k.elim
  have htauP : Step env .tau P (.res 0 (.par .nil .nil)) := by
    have hbout : Step env (.bout 0 []) (.bout 0 [] .nil) .nil :=
      Step.bout List.nodup_nil List.not_mem_nil
    have hinp : Step env (Action.bout 0 ([] : List ℕ)).comp (.inp 0 [] .nil) .nil := by
      rw [Action.comp_bout]
      exact Step.inp List.nodup_nil List.not_mem_nil
    have hstep := Step.com hbout hinp (by simp)
    rw [Action.bn_bout, Proc.resList_nil] at hstep
    exact Step.res hstep (by simp)
  have hP_inv : ∀ {μ : Action ℕ} {P' : Proc ℕ Empty}, Step env μ P P' →
      μ = .tau ∧ P'.EquivAlpha (.res 0 (.par .nil .nil)) := by
    intro μ P' hs
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (μ.names ∪ {0})
    have hwμ : w ∉ μ.names := fun h => hw (Finset.mem_union_left _ h)
    have hw0 : w ≠ 0 := fun h => hw (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
    let τ : Equiv.Perm ℕ := Equiv.swap 0 w
    have hswap : P.EquivAlpha (.res w (.par (.bout w [] .nil) (.inp w [] .nil))) := by
      have h := @Proc.EquivAlpha.res_swap_fresh ℕ Empty _ 0 w
        (.par (.bout 0 [] .nil) (.inp 0 [] .nil)) (by simp [hw0])
      simpa [P, τ] using h
    obtain ⟨M, hM, hP'α⟩ := Step.res_inv_of_notMem henv (Step.alpha hswap.symm hs) hwμ
    rcases Step.par_inv hM with
      ⟨U, hU, _, _⟩ | ⟨V, hV, _, _⟩ | ⟨rfl, ν, U, V, hio, hU, hV, rfl⟩
    · obtain ⟨_, _, rfl, _, _, _, _⟩ := Step.bout_inv hU
      simp at hwμ
    · obtain ⟨_, _, rfl, _, _, _, _⟩ := Step.inp_inv hV
      simp at hwμ
    · refine ⟨rfl, ?_⟩
      rcases (Action.isIO_iff ν).mp hio with hin | hout
      · rcases (Action.isInput_iff ν).mp hin with ⟨a, bs, rfl⟩
        obtain ⟨_, _, h1, _, _, _, _⟩ := Step.bout_inv hU
        cases h1
      · rcases (Action.isOutput_iff ν).mp hout with ⟨a, bs, rfl⟩
        rcases Step.bout_inv hU with ⟨bs₁, U', h1, _, _, habs1, rfl⟩
        cases h1
        rw [Action.comp_bout] at hV
        rcases Step.inp_inv hV with ⟨bs₂, V', h2, _, _, habs2, rfl⟩
        cases h2
        rcases AbsEquivAlpha.iff.mp habs1 with ⟨_, hmap1, _, hU'⟩
        rcases AbsEquivAlpha.iff.mp habs2 with ⟨_, hmap2, _, hV'⟩
        have hbs₁ : bs = [] :=
          List.eq_nil_of_length_eq_zero (by simpa using (congrArg List.length hmap1).symm)
        have hbs₂ : bs = [] :=
          List.eq_nil_of_length_eq_zero (by simpa using (congrArg List.length hmap2).symm)
        subst hbs₁
        have hUnil : U = .nil := by rw [Proc.perm_nil] at hU'; cases hU'; rfl
        have hVnil : V = .nil := by rw [Proc.perm_nil] at hV'; cases hV'; rfl
        subst hUnil
        subst hVnil
        rw [Action.bn_bout, Proc.resList_nil] at hP'α
        have hres0 :
            (Proc.res w (Proc.par (.nil : Proc ℕ Empty) .nil)).EquivAlpha
              (Proc.res 0 (Proc.par .nil .nil)) := by
          have h1 := @Proc.EquivAlpha.res_swap_fresh ℕ Empty _ w 0 (Proc.par .nil .nil) (by simp)
          simpa [Proc.perm_par, Proc.perm_nil] using h1
        exact hP'α.trans hres0
  have hnil_no_step : ∀ {μ : Action ℕ} {R : Proc ℕ Empty}, ¬ Step env μ .nil R :=
    fun h => Step.not_nil h
  have hQP : PiExpands env Q P := by
    let R : SetRel (Proc ℕ Empty) (Proc ℕ Empty) :=
      {p | p = (Q, P) ∨ Proc.EquivAlpha p.1 Q ∧ Proc.EquivAlpha p.2 (.res 0 (.par .nil .nil))}
    refine (piExpands_iff ..).mpr ⟨R, ?_, Or.inl rfl⟩
    rw [isPiExpansion_iff]
    rintro A B (hAB | ⟨hA, hB⟩)
    · cases hAB
      refine ⟨fun _ _ hs _ => (hnil_no_step hs).elim, fun μ B' hs _ => ?_⟩
      obtain ⟨rfl, hB'⟩ := hP_inv hs
      exact ⟨Q, SetRel.mem_optStep_tau_refl _ _ Q, Or.inr ⟨.refl Q, hB'⟩⟩
    · refine ⟨fun μ A' hs _ => (hnil_no_step (Step.alpha hA.symm hs)).elim, fun μ B' hs _ => ?_⟩
      obtain ⟨y, M₀, N₀, hM₀α, _, hstep, _⟩ := Step.res_inv (Step.alpha hB.symm hs)
      rcases (Proc.EquivAlpha.res_iff ..).mp hM₀α with ⟨π, _, _, hbody⟩
      have hbody' : (M₀.perm π).EquivAlpha (.par .nil .nil) := by simpa using hbody
      have hstep' : Step env (μ.perm π) (.par .nil .nil) (N₀.perm π) :=
        Step.alpha hbody'.symm (hstep.perm henv π)
      rcases Step.par_inv hstep' with
        ⟨U, hU, _, _⟩ | ⟨V, hV, _, _⟩ | ⟨_, _, U, _, _, hU, _, _⟩
      · exact (hnil_no_step hU).elim
      · exact (hnil_no_step hV).elim
      · exact (hnil_no_step hU).elim
  refine ⟨env, P, Q, henv, ?_, hQP, ?_⟩
  · rcases (piWeakBisim_iff ..).mp hQP.piWeakBisim with ⟨R, hR, h⟩
    exact (piWeakBisim_iff ..).mpr ⟨R, hR, hR.symm h⟩
  · intro hPQ
    rcases (piExpands_iff ..).mp hPQ with ⟨R, hR, h⟩
    obtain ⟨Q', hQ', _⟩ := hR.step_left h htauP (by simp)
    rcases SetRel.mem_strictWeakStep_iff.mp hQ' with ⟨Q₁, _, htau, hstep, _⟩
    rw [SetRel.mem_tauStar_iff] at htau
    rcases Relation.ReflTransGen.cases_head htau with rfl | ⟨_, hs1, _⟩
    · exact hnil_no_step ((mem_procLTS_iff ..).mp hstep)
    · exact hnil_no_step ((mem_procLTS_iff ..).mp hs1)

end StructuralAndStrictInclusion

end InternalPi

end
