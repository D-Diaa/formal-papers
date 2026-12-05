module

public import PaperLib.Logic.FirstOrder.GentzenCutHerbrandCraig.GentzenCutElimination

import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Union
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.Filter
import Mathlib.Tactic.Tauto

/-!
# Herbrand's Theorem, Maehara's Lemma, Craig–Lyndon Interpolation, and Beth Definability

Building on cut-free derivations in `GentzenCutElimination`, this module establishes Herbrand's
existential disjunction theorem, Maehara's partitioned-sequent interpolation lemma with Lyndon
polarity and free-variable bounds, Craig–Lyndon interpolation, Beth's definability theorem, and
concrete classical-versus-intuitionistic separation witnesses under standard Lean axioms.

## Main definitions

* `PaperLib.Logic.KripkeJoyalGentzenBuchi.freeVarTuple`: canonical tuple of distinct free
  variables `x_0, ..., x_{l-1}`.

## Main results

* `PaperLib.Logic.KripkeJoyalGentzenBuchi.herbrand_existentialDisjunction_cutFree`: Herbrand's
  existential disjunction theorem from cut-free `LK`.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.maeharaLemma_craigLyndon_interpolation`: Maehara's
  lemma, Craig–Lyndon interpolation, and Beth definability.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.lk_excluded_middle` and
  `PaperLib.Logic.KripkeJoyalGentzenBuchi.not_lj_excluded_middle_atomic`: classical vs.
  intuitionistic separation witnesses.

## References

* J. Herbrand, *Recherches sur la théorie de la démonstration*, Travaux de la Société des
  Sciences et des Lettres de Varsovie 33 (1930).
* S. Maehara, *On the interpolation theorem of Craig*, Sûgaku 12 (1960/61), 235–237.
* G. Takeuti, *Proof Theory*, 2nd ed., North-Holland, 1987.
-/

public section

namespace PaperLib.Logic.KripkeJoyalGentzenBuchi

open FirstOrder FirstOrder.Language SeqFormula

universe u v

variable {L : FirstOrder.Language.{u, v}}

private abbrev SF (L : FirstOrder.Language.{u, v}) := SeqFormula L

private abbrev MS (L : FirstOrder.Language.{u, v}) := Multiset (SeqFormula L)

private abbrev OS (L : FirstOrder.Language.{u, v}) := Option (SeqFormula L)

private abbrev TM (L : FirstOrder.Language.{u, v}) := L.Term ℕ

private abbrev RPair (L : FirstOrder.Language.{u, v}) := Σ n, L.Relations n

private abbrev FV (M : MS L) := msFreeVars M

private abbrev LKT (Γ Δ : MS L) := LKDeriv false Γ Δ

private abbrev LKD (Γ Δ : MS L) := LKDerivable false Γ Δ

private abbrev LJT (Γ : MS L) (Δ : OS L) := LJDeriv false Γ Δ

private theorem lmap2 {α β γ} (f : α → β → γ) (a : Nonempty α) (b : Nonempty β) : Nonempty γ :=
  a.elim fun x => b.map (f x)

private theorem mhead {α} {P : α → Prop} {A : α} {M : Multiset α} (h : ∀ F ∈ A ::ₘ M, P F) :
    P A := h A (Multiset.mem_cons_self _ _)

private theorem pC {α} {P : α → Prop} {A : α} {M : Multiset α} (hA : P A) (hM : ∀ F ∈ M, P F) :
    ∀ F ∈ A ::ₘ M, P F := fun _ h => (Multiset.mem_cons.mp h).elim (· ▸ hA) (hM _)

private theorem pT {α} {P : α → Prop} {A : α} {M : Multiset α} (h : ∀ F ∈ A ::ₘ M, P F) :
    ∀ F ∈ M, P F := fun F hF => h F (Multiset.mem_cons_of_mem hF)

private noncomputable def eraseAll (A : SF L) (M : MS L) : MS L := by
  classical exact M.filter (· ≠ A)

private theorem mem_eraseAll {A B : SF L} {M : MS L} : B ∈ eraseAll A M ↔ B ∈ M ∧ B ≠ A := by
  classical unfold eraseAll; exact Multiset.mem_filter

private theorem ms_add_zero {α} {M₁ M₂ : Multiset α} (h : M₁ + M₂ = 0) : M₁ = 0 ∧ M₂ = 0 := by
  have hc := congrArg Multiset.card h; simp only [Multiset.card_add, Multiset.card_zero] at hc
  exact ⟨Multiset.card_eq_zero.mp (by omega), Multiset.card_eq_zero.mp (by omega)⟩

private theorem ms_sub {α} {P : Multiset α → Prop} (hW : ∀ a M, P M → P (a ::ₘ M))
    (hC : ∀ a M, P (a ::ₘ a ::ₘ M) → P (a ::ₘ M)) {M₁ M₂ : Multiset α}
    (hsub : ∀ a ∈ M₁, a ∈ M₂) (h : P M₁) : P M₂ := by
  have hAdd : ∀ K M, P M → P (M + K) := fun K => Multiset.induction_on K (fun _ h => by simpa)
    fun a _ i M hM => by rw [Multiset.add_cons]; exact hW a _ (i M hM)
  suffices ∀ M N, (∀ a ∈ M, a ∈ M₂) → P (M + N) →
    P (M₂ + N) by simpa using this M₁ 0 hsub (by simpa)
  intro M; induction M using Multiset.induction_on with
  | empty => exact fun N _ h0 => by simpa [add_comm] using hAdd M₂ N (by simpa using h0)
  | cons a M ih => intro N hM h0; rcases Multiset.exists_cons_of_mem (hM a (by simp)) with ⟨G', hG⟩
                   have h1 := ih (a ::ₘ N) (fun b hb => hM b (by simp [hb]))
                     (by simpa [Multiset.cons_add, Multiset.add_cons] using h0)
                   rw [hG, Multiset.cons_add] at h1 ⊢
                   exact hC a _ (by simpa [Multiset.add_cons, Multiset.cons_swap] using h1)

private theorem lk_subR {b : Bool} {Γ Δ₁ Δ₂ : MS L} (s : ∀ A ∈ Δ₁, A ∈ Δ₂)
    (h : LKDerivable b Γ Δ₁) : LKDerivable b Γ Δ₂ :=
  ms_sub (P := LKDerivable b Γ) (fun A _ h => h.map (.weakR A)) (fun A _ h => h.map (.contrR A)) s h

private theorem lk_sub {b : Bool} {Γ₁ Γ₂ Δ₁ Δ₂ : MS L} (hL : ∀ A ∈ Γ₁, A ∈ Γ₂)
    (hR : ∀ A ∈ Δ₁, A ∈ Δ₂) (h : LKDerivable b Γ₁ Δ₁) : LKDerivable b Γ₂ Δ₂ :=
  ms_sub (P := fun M => LKDerivable b M Δ₂) (fun A _ h => h.map (.weakL A))
    (fun A _ h => h.map (.contrL A)) hL (lk_subR hR h)

private theorem lk_a {b : Bool} {Γ₁ Γ₂ Δ₁ Δ₂ : MS L} (h : LKDerivable b Γ₁ Δ₁)
    (hL : ∀ A ∈ Γ₁, A ∈ Γ₂ := by first
      | exact fun _ h => h
      | (intro _ hZ; simp only [Multiset.mem_add, Multiset.mem_cons, mem_eraseAll] at hZ ⊢; tauto))
    (hR : ∀ A ∈ Δ₁, A ∈ Δ₂ := by first
      | exact fun _ h => h
      | (intro _ h; simp only [Multiset.mem_add, Multiset.mem_cons, mem_eraseAll] at h ⊢; tauto)) :
    LKDerivable b Γ₂ Δ₂ := lk_sub hL hR h

/-! ### Section 4: Herbrand's Theorem from Cut-Free `LK` -/

private inductive SeqFormula.IsPureEx : SF L → Prop
  | qf {A : SF L} : A.IsQF → SeqFormula.IsPureEx A
  | ex {A : SF L} : SeqFormula.IsPureEx A → SeqFormula.IsPureEx A.ex

private inductive HerbrandInst : SF L → SF L → Prop
  | qf {A : SF L} : A.IsQF → HerbrandInst A A
  | ex {A B : SF L} (t : TM L) : HerbrandInst (A.openBVar t) B → HerbrandInst A.ex B

private theorem hInst_qf {A B : SF L} (hA : A.IsQF) (h : HerbrandInst A B) : B = A := by
  cases h with | qf _ => rfl | ex _ _ => exact False.elim hA

private theorem isQF_openBVarAt {A : SF L} (h : A.IsQF) (k : ℕ) (t : TM L) :
    (A.openBVarAt k t).IsQF := by
  induction A generalizing k with
  | bot | top | rel _ _ => trivial
  | all _ | ex _ => exact False.elim h
  | and _ _ i₁ i₂ | or _ _ i₁ i₂ | imp _ _ i₁ i₂ => exact ⟨i₁ h.1 k, i₂ h.2 k⟩

private theorem isPureEx_open {A : SF L} (h : A.IsPureEx) (k : ℕ) (t : TM L) :
    (A.openBVarAt k t).IsPureEx := by
  induction h generalizing k with
  | qf h => exact .qf (isQF_openBVarAt h k t)
  | ex _ i => exact .ex (i _)

private theorem isPureEx_exMany {A : SF L} (hA : A.IsQF) (k : ℕ) : (exMany k A).IsPureEx := by
  induction k with | zero => exact .qf hA | succ _ ih => exact .ex ih

private theorem openBVarAt_exMany (k j : ℕ) (t : TM L) (A : SF L) :
    (exMany k A).openBVarAt j t = exMany k (A.openBVarAt (j + k) t) := by
  induction k generalizing j with | zero => rfl | succ k ih =>
    simpa [exMany, openBVarAt, mapTerm, Nat.add_right_comm, Nat.add_assoc] using ih (j + 1)

private theorem hInst_exMany {k : ℕ} {A G : SF L} (hA : A.IsQF) (h : HerbrandInst (exMany k A) G) :
    ∃ σ : Fin k → TM L, G = A.openBVarMany σ := by induction k generalizing A with
  | zero => exact ⟨Fin.elim0, hInst_qf hA h⟩
  | succ k ih =>
    cases h with | qf hq => exact False.elim hq | ex t h' =>
      rw [openBVar_eq_openBVarAt, openBVarAt_exMany, Nat.zero_add] at h'
      rcases ih (isQF_openBVarAt hA k t) h' with ⟨σ, rfl⟩
      exact ⟨Fin.snoc σ t, by simp [openBVarMany]⟩

private theorem herb_erase {A : SF L} {Δ D : MS L} (hA : A.IsQF)
    (hH : ∀ G ∈ D, ∃ F ∈ A ::ₘ Δ, HerbrandInst F G) :
    ∀ G ∈ eraseAll A D, ∃ F ∈ Δ, HerbrandInst F G := fun G hG => by
  rcases mem_eraseAll.mp hG with ⟨hGD, hne⟩; rcases hH G hGD with ⟨F, hF, hFG⟩
  exact (Multiset.mem_cons.mp hF).elim
    (fun e => False.elim (hne (hInst_qf hA (e ▸ hFG)))) (⟨F, ·, hFG⟩)

private theorem herb_erR {Γ D M : MS L} (A : SF L) (h : LKD Γ D) :
    LKD Γ (A ::ₘ (eraseAll A D + M)) :=
  lk_subR (fun Z hZ => by by_cases hZA : Z = A <;> simp [hZA, hZ, mem_eraseAll]) h

private theorem herb_cons {P : SF L} {Δ D' : MS L} (hP : P.IsQF)
    (hH : ∀ G ∈ D', ∃ F ∈ Δ, HerbrandInst F G) :
    ∀ G ∈ P ::ₘ D', ∃ F ∈ P ::ₘ Δ, HerbrandInst F G := fun G hG =>
  (Multiset.mem_cons.mp hG).elim (fun e => ⟨P, by simp, e.symm ▸ .qf hP⟩) fun hG' =>
    let ⟨F, hF, h⟩ := hH G hG'; ⟨F, Multiset.mem_cons_of_mem hF, h⟩

private theorem herbrand_general {Γ Δ : MS L} (d : LKT Γ Δ)
    (hΓ : ∀ F ∈ Γ, F.IsQF) (hΔ : ∀ F ∈ Δ, F.IsPureEx) :
    ∃ Δ' : MS L, LKD Γ Δ' ∧ ∀ G ∈ Δ', ∃ F ∈ Δ, HerbrandInst F G := by induction d with
  | cut _ h _ _ => cases h | allL _ _ | exL _ _ _ => exact False.elim (mhead hΓ)
  | allR _ _ _ => exact False.elim (by cases mhead hΔ with | qf h => exact h)
  | botL => exact ⟨0, ⟨.botL⟩, fun _ h => by simp at h⟩
  | ax A => exact ⟨{A}, ⟨.ax A⟩, fun _ hG =>
      (Multiset.mem_singleton.mp hG).symm ▸ ⟨A, by simp, .qf (hΓ A (by simp))⟩⟩
  | topR => exact ⟨{.top}, ⟨.topR⟩, fun _ hG =>
      (Multiset.mem_singleton.mp hG).symm ▸ ⟨.top, by simp, .qf trivial⟩⟩
  | andL _ ih => let ⟨D, hd, hH⟩ := ih (pC (mhead hΓ).1 (pC (mhead hΓ).2 (pT hΓ))) hΔ
                 exact ⟨D, hd.map .andL, hH⟩
  | orL _ _ i₁ i₂ =>
    rcases i₁ (pC (mhead hΓ).1 (pT hΓ)) hΔ with ⟨D₁, d₁, h₁⟩
    rcases i₂ (pC (mhead hΓ).2 (pT hΓ)) hΔ with ⟨D₂, d₂, h₂⟩
    exact ⟨D₁ + D₂, lmap2 .orL (lk_a d₁) (lk_a d₂),
      fun G hG => (Multiset.mem_add.mp hG).elim (h₁ G) (h₂ G)⟩
  | @impL _ _ A B _ _ i₁ i₂ =>
    have h := mhead hΓ; rcases i₁ (pT hΓ) (pC (.qf h.1) hΔ) with ⟨D₁, d₁, h₁⟩
    rcases i₂ (pC h.2 (pT hΓ)) hΔ with ⟨D₂, d₂, h₂⟩
    exact ⟨eraseAll A D₁ + D₂, lmap2 .impL (herb_erR (M := D₂) A d₁) (lk_a d₂),
      fun G hG => (Multiset.mem_add.mp hG).elim (herb_erase h.1 h₁ G) (h₂ G)⟩
  | @andR _ _ A B _ _ i₁ i₂ =>
    have h : (A.and B).IsQF := by cases mhead hΔ with | qf h => exact h
    rcases i₁ hΓ (pC (.qf h.1) (pT hΔ)) with ⟨D₁, d₁, h₁⟩
    rcases i₂ hΓ (pC (.qf h.2) (pT hΔ)) with ⟨D₂, d₂, h₂⟩
    exact ⟨A.and B ::ₘ (eraseAll A D₁ + eraseAll B D₂),
      lmap2 .andR (herb_erR (M := eraseAll B D₂) A d₁)
        (show LKD _ (B ::ₘ (eraseAll A D₁ + eraseAll B D₂)) by
          simpa [add_comm] using herb_erR (M := eraseAll A D₁) B d₂),
      herb_cons h fun G hG =>
        (Multiset.mem_add.mp hG).elim (herb_erase h.1 h₁ G) (herb_erase h.2 h₂ G)⟩
  | @orR _ _ A B _ ih =>
    have h : (A.or B).IsQF := by cases mhead hΔ with | qf h => exact h
    rcases ih hΓ (pC (.qf h.1) (pC (.qf h.2) (pT hΔ))) with ⟨D, hd, hH⟩
    exact ⟨A.or B ::ₘ eraseAll A (eraseAll B D),
      (lk_subR (Δ₂ := A ::ₘ B ::ₘ eraseAll A (eraseAll B D)) (fun Z hZ => by
        by_cases hZA : Z = A <;> by_cases hZB : Z = B <;> simp [hZA, hZB, hZ, mem_eraseAll])
        hd).map .orR, herb_cons h fun G hG => by
      rcases mem_eraseAll.mp hG with ⟨hB, hneA⟩; rcases mem_eraseAll.mp hB with ⟨hGD, hneB⟩
      rcases herb_erase h.1 hH G (mem_eraseAll.mpr ⟨hGD, hneA⟩) with ⟨F, hF, hFG⟩
      exact (Multiset.mem_cons.mp hF).elim
        (fun e => False.elim (hneB (hInst_qf h.2 (e ▸ hFG)))) (⟨F, ·, hFG⟩)⟩
  | @impR _ _ A B _ ih =>
    have h : (A.imp B).IsQF := by cases mhead hΔ with | qf h => exact h
    rcases ih (pC h.1 hΓ) (pC (.qf h.2) (pT hΔ)) with ⟨D, hd, hH⟩
    exact ⟨A.imp B ::ₘ eraseAll B D, (show LKD _ (B ::ₘ eraseAll B D) by
      simpa using herb_erR (M := 0) B hd).map .impR, herb_cons h (herb_erase h.2 hH)⟩
  | @exR _ _ A t _ ih =>
    have hA : A.IsPureEx := by cases mhead hΔ with | qf h => exact False.elim h | ex h => exact h
    rcases ih hΓ (pC (isPureEx_open hA 0 t) (pT hΔ)) with ⟨D, hd, hH⟩
    exact ⟨D, hd, fun G hG => let ⟨F, hF, hFG⟩ := hH G hG
      (Multiset.mem_cons.mp hF).elim (fun e => ⟨A.ex, by simp, .ex t (e ▸ hFG)⟩)
        (⟨F, Multiset.mem_cons_of_mem ·, hFG⟩)⟩
  | weakL A _ ih => let ⟨D, hd, hH⟩ := ih (pT hΓ) hΔ; exact ⟨D, hd.map (.weakL A), hH⟩
  | weakR _ _ ih => let ⟨D, hd, hH⟩ := ih hΓ (pT hΔ)
                    exact ⟨D, hd, fun G hG => let ⟨F, hF, h⟩ := hH G hG; ⟨F, by simp [hF], h⟩⟩
  | contrL A _ ih => let ⟨D, hd, hH⟩ := ih (pC (mhead hΓ) hΓ) hΔ; exact ⟨D, hd.map (.contrL A), hH⟩
  | contrR _ _ ih => let ⟨D, hd, hH⟩ := ih hΓ (pC (mhead hΔ) hΔ)
                     exact ⟨D, hd, fun G hG => let ⟨F, hF, h⟩ := hH G hG
                       ⟨F, (Multiset.mem_cons.mp hF).elim (· ▸ Multiset.mem_cons_self _ _) id, h⟩⟩

private theorem lk_bigOr_right : ∀ (l : List (SF L)) (Δ : MS L), l ≠ [] →
    LKD 0 ((l : MS L) + Δ) → LKD 0 (bigOr l ::ₘ Δ)
  | [], _, hl, _ => False.elim (hl rfl) | [A], _, _, h => by simpa [bigOr] using h
  | A :: B :: r, Δ, _, h => (show LKD 0 (A ::ₘ bigOr (B :: r) ::ₘ Δ) by
      simpa [Multiset.cons_swap] using lk_bigOr_right (B :: r) (A ::ₘ Δ) (by simp)
        (by simpa [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons] using h)).map .orR

/-- Herbrand's theorem from cut-free `LK`: existential witness multiset and disjunction. -/
theorem herbrand_existentialDisjunction_cutFree {L : FirstOrder.Language.{u, v}}
    {k : ℕ} {A : SeqFormula L} (hA : A.IsQF)
    (h : LKDerivable true (0 : Multiset (SeqFormula L)) {exMany k A}) :
    ∃ ts : List (Fin k → L.Term ℕ), ts ≠ [] ∧
      LKDerivable false 0 (ts.map (fun σ => A.openBVarMany σ) : Multiset (SeqFormula L)) ∧
      LKDerivable false 0 {bigOr (ts.map (fun σ => A.openBVarMany σ))} := by
  rcases h with ⟨d⟩; rcases d.cutElim with ⟨d'⟩
  rcases herbrand_general d' (fun _ h0 => by simp at h0)
    (fun _ hF => (Multiset.mem_singleton.mp hF) ▸ isPureEx_exMany hA k) with ⟨Δ', hD, hH⟩
  rcases Quot.exists_rep Δ' with ⟨l, rfl⟩
  have hEx : ∀ l' : List (SF L), (∀ G ∈ l', HerbrandInst (exMany k A) G) →
      ∃ ts : List (Fin k → TM L), l' = ts.map (fun σ => A.openBVarMany σ) := fun l' =>
    List.rec (fun _ => ⟨[], rfl⟩) (fun G r ih hall =>
      let ⟨σ, hσ⟩ := hInst_exMany hA (hall G (by simp))
      let ⟨ts, hts⟩ := ih fun x hx => hall x (by simp [hx]); ⟨σ :: ts, by simp [hσ, hts]⟩) l'
  rcases hEx l (fun G hG => let ⟨_, hF, hFG⟩ := hH G hG; (Multiset.mem_singleton.mp hF) ▸ hFG)
    with ⟨ts, rfl⟩
  have hne : ts ≠ [] := fun h0 => by
    subst h0; let ⟨d0⟩ := hD; exact d0.not_cutFree_bot_multiset rfl (by simp)
  exact ⟨ts, hne, hD, by simpa using lk_bigOr_right _ 0 (by simp [hne]) (by simpa using hD)⟩

/-! ### Section 5: Maehara's Lemma, Craig–Lyndon Interpolation, and Beth Definability -/

private theorem ms_cons_eq_add {α} {a : α} {M M₁ M₂ : Multiset α} (h : a ::ₘ M = M₁ + M₂) :
    (∃ M₁', M₁ = a ::ₘ M₁' ∧ M = M₁' + M₂) ∨ (∃ M₂', M₂ = a ::ₘ M₂' ∧ M = M₁ + M₂') := by
  rcases Multiset.mem_add.mp (h ▸ Multiset.mem_cons_self a M) with h1 | h2
  · rcases Multiset.exists_cons_of_mem h1 with ⟨_, rfl⟩
    exact Or.inl ⟨_, rfl, (Multiset.cons_inj_right a).mp (by rwa [← Multiset.cons_add])⟩
  · rcases Multiset.exists_cons_of_mem h2 with ⟨_, rfl⟩
    exact Or.inr ⟨_, rfl, (Multiset.cons_inj_right a).mp (by rwa [← Multiset.add_cons])⟩

private theorem ms_sng_add {α} {a : α} {M₁ M₂ : Multiset α} (h : ({a} : Multiset α) = M₁ + M₂) :
    (M₁ = {a} ∧ M₂ = 0) ∨ (M₁ = 0 ∧ M₂ = {a}) := by
  rw [← Multiset.cons_zero] at h; rcases ms_cons_eq_add h with ⟨_, rfl, h0⟩ | ⟨_, rfl, h0⟩ <;>
    (rcases ms_add_zero h0.symm with ⟨rfl, rfl⟩; simp)

private def partPol (pol : Bool) (G D : MS L) : Set (RPair L) :=
  (⋃ A ∈ G, A.relsPol pol) ∪ (⋃ A ∈ D, A.relsPol (!pol))

private theorem partPol_consL (p : Bool) (A : SF L) (G D : MS L) :
    partPol p (A ::ₘ G) D = A.relsPol p ∪ partPol p G D := by ext; simp [partPol, or_assoc]

private theorem partPol_consR (p : Bool) (A : SF L) (G D : MS L) :
    partPol p G (A ::ₘ D) = A.relsPol (!p) ∪ partPol p G D := by ext; simp [partPol, or_left_comm]

private def MInt (Γ₁ Δ₁ Γ₂ Δ₂ : MS L) (C : SF L) : Prop :=
  C.IsLC 0 ∧ LKD Γ₁ (C ::ₘ Δ₁) ∧ LKD (C ::ₘ Γ₂) Δ₂ ∧
  ∀ pol : Bool, C.relsPol pol ⊆ partPol pol Γ₁ Δ₁ ∩ partPol (!pol) Γ₂ Δ₂

private theorem mint_bot {G₁ D₁ : MS L} (h : LKD G₁ (.bot ::ₘ D₁)) : MInt G₁ D₁ 0 0 .bot :=
  ⟨trivial, h, ⟨.botL⟩, fun _ => by simp [relsPol]⟩

private theorem mint_top {G₂ D₂ : MS L} (h : LKD (.top ::ₘ G₂) D₂) : MInt 0 0 G₂ D₂ .top :=
  ⟨trivial, ⟨.topR⟩, h, fun _ => by simp [relsPol]⟩

private theorem mint_swap {Γ₁ Δ₁ Γ₂ Δ₂ : MS L} {C : SF L} (h : MInt Γ₁ Δ₁ Γ₂ Δ₂ C) :
    MInt Γ₂ Δ₂ Γ₁ Δ₁ (C.imp .bot) :=
  let hb : LKD (.bot ::ₘ Γ₁) Δ₁ :=
    lk_sub (fun _ hZ => by simp_all) (fun _ hZ => by simp at hZ) ⟨.botL⟩
  ⟨⟨h.1, trivial⟩, h.2.2.1.map fun e => .impR (.weakR .bot e), lmap2 .impL h.2.1 hb,
    fun p => by simpa [relsPol, Bool.not_not, Set.inter_comm] using h.2.2.2 (!p)⟩

private theorem mintL {G₁ D₁ G₂ D₂ G₁' D₁' : MS L} {C : SF L} (h : MInt G₁ D₁ G₂ D₂ C)
    (d₁ : LKD G₁' (C ::ₘ D₁')) (p1 : ∀ p, partPol p G₁ D₁ ⊆ partPol p G₁' D₁' := by
      intro _ _ hp; simp only [partPol_consL, partPol_consR, relsPol, Bool.not_not, openBVar,
        openBVarAt, relsPol_mapTerm, Set.mem_union] at hp ⊢; tauto) : MInt G₁' D₁' G₂ D₂ C :=
  ⟨h.1, d₁, h.2.2.1, fun p => (h.2.2.2 p).trans (Set.inter_subset_inter_left _ (p1 p))⟩

private theorem mint_or2 {G₁a D₁a G₁b D₁b G₁' D₁' G₂ D₂ : MS L} {C₁ C₂ : SF L}
    (h₁ : MInt G₁a D₁a G₂ D₂ C₁) (h₂ : MInt G₁b D₁b G₂ D₂ C₂)
    (f : ∀ X, LKD G₁a (X ::ₘ D₁a) → LKD G₁b (X ::ₘ D₁b) → LKD G₁' (X ::ₘ D₁'))
    (p1 : ∀ p, partPol p G₁a D₁a ∪ partPol p G₁b D₁b ⊆ partPol p G₁' D₁' := by
      intro _ _ hp; simp only [partPol_consL, partPol_consR, relsPol, Bool.not_not,
        Set.mem_union] at hp ⊢; tauto) : MInt G₁' D₁' G₂ D₂ (C₁.or C₂) :=
  ⟨⟨h₁.1, h₂.1⟩, f (C₁.or C₂) ((lk_a (Δ₂ := C₁ ::ₘ C₂ ::ₘ D₁a) h₁.2.1).map .orR)
      ((lk_a (Δ₂ := C₁ ::ₘ C₂ ::ₘ D₁b) h₂.2.1).map .orR),
    lmap2 .orL h₁.2.2.1 h₂.2.2.1, fun p => Set.union_subset
      ((h₁.2.2.2 p).trans (Set.inter_subset_inter_left _ (Set.subset_union_left.trans (p1 p))))
      ((h₂.2.2.2 p).trans (Set.inter_subset_inter_left _ (Set.subset_union_right.trans (p1 p))))⟩

private theorem swR {G D : MS L} {X Y : SF L} (h : LKD G (X ::ₘ Y ::ₘ D)) :
    LKD G (Y ::ₘ X ::ₘ D) := by rwa [Multiset.cons_swap]

private theorem swR2 {G D : MS L} {C A B : SF L} (h : LKD G (C ::ₘ A ::ₘ B ::ₘ D)) :
    LKD G (A ::ₘ B ::ₘ C ::ₘ D) := by rwa [Multiset.cons_swap C A, Multiset.cons_swap C B] at h

private theorem splitL {P : SF L} {Γ Δ Γ₁ Γ₂ Δ₁ Δ₂ : MS L} (hΓ : P ::ₘ Γ = Γ₁ + Γ₂)
    (hΔ : Δ = Δ₁ + Δ₂) (go : ∀ {G₁ G₂ D₁ D₂}, Γ = G₁ + G₂ → Δ = D₁ + D₂ →
      ∃ C, MInt (P ::ₘ G₁) D₁ G₂ D₂ C) : ∃ C, MInt Γ₁ Δ₁ Γ₂ Δ₂ C :=
  (ms_cons_eq_add hΓ).elim (fun ⟨_, e₁, e₂⟩ => e₁ ▸ go e₂ hΔ) fun ⟨_, e₁, e₂⟩ =>
    let ⟨_, hC⟩ := go (D₁ := Δ₂) (D₂ := Δ₁) (e₂.trans (add_comm _ _)) (hΔ.trans (add_comm _ _))
    e₁ ▸ ⟨_, mint_swap hC⟩

private theorem splitR {P : SF L} {Γ Δ Γ₁ Γ₂ Δ₁ Δ₂ : MS L} (hΓ : Γ = Γ₁ + Γ₂)
    (hΔ : P ::ₘ Δ = Δ₁ + Δ₂) (go : ∀ {G₁ G₂ D₁ D₂}, Γ = G₁ + G₂ → Δ = D₁ + D₂ →
      ∃ C, MInt G₁ (P ::ₘ D₁) G₂ D₂ C) : ∃ C, MInt Γ₁ Δ₁ Γ₂ Δ₂ C :=
  (ms_cons_eq_add hΔ).elim (fun ⟨_, e₁, e₂⟩ => e₁ ▸ go hΓ e₂) fun ⟨_, e₁, e₂⟩ =>
    let ⟨_, hC⟩ := go (G₁ := Γ₂) (G₂ := Γ₁) (hΓ.trans (add_comm _ _)) (e₂.trans (add_comm _ _))
    e₁ ▸ ⟨_, mint_swap hC⟩

private theorem mint_close {Γ₁ Δ₁ Γ₂ Δ₂ : MS L} {C : SF L} {x : ℕ} (h : MInt Γ₁ Δ₁ Γ₂ Δ₂ C) :
    (x ∉ FV Γ₁ ∪ FV Δ₁ → MInt Γ₁ Δ₁ Γ₂ Δ₂ (C.closeFVar x).all) ∧
    (x ∉ FV Γ₂ ∪ FV Δ₂ → MInt Γ₁ Δ₁ Γ₂ Δ₂ (C.closeFVar x).ex) := by
  rcases h with ⟨hLC, ⟨d₁⟩, ⟨d₂⟩, hP⟩; have hOp := openBVarAt_closeFVarAt (x := x) hLC
  have hfr : ∀ {s : Finset ℕ}, x ∉ s → x ∉ s ∪ (C.closeFVar x).freeVars := fun hx => by
    simp [closeFVar, freeVars_closeFVarAt, hx]
  exact ⟨fun hx => ⟨isLC_closeFVarAt hLC,
      ⟨.allR x (hfr hx) (by rwa [openBVar_eq_openBVarAt, closeFVar_eq_closeFVarAt, hOp])⟩,
      ⟨.allL (.var x) (by rwa [openBVar_eq_openBVarAt, closeFVar_eq_closeFVarAt, hOp])⟩,
      fun p => by simpa [relsPol, relsPol_closeFVar] using hP p⟩,
    fun hx => ⟨isLC_closeFVarAt hLC,
      ⟨.exR (.var x) (by rwa [openBVar_eq_openBVarAt, closeFVar_eq_closeFVarAt, hOp])⟩,
      ⟨.exL x (hfr hx) (by rwa [openBVar_eq_openBVarAt, closeFVar_eq_closeFVarAt, hOp])⟩,
      fun p => by simpa [relsPol, relsPol_closeFVar] using hP p⟩⟩

private theorem fresh_ex_close {G₁ D₁ : MS L} {A C : SF L} {x : ℕ}
    (hx : x ∉ FV G₁ ∪ FV D₁ ∪ A.freeVars) :
    x ∉ FV G₁ ∪ FV ((C.closeFVar x).ex ::ₘ D₁) ∪ A.freeVars := by
  simp [freeVars, closeFVar_eq_closeFVarAt, freeVars_closeFVarAt] at hx ⊢; tauto

private theorem maehara_raw {Γ Δ : MS L} (d : LKT Γ Δ) {Γ₁ Γ₂ Δ₁ Δ₂ : MS L}
    (hΓ : Γ = Γ₁ + Γ₂) (hΔ : Δ = Δ₁ + Δ₂) (hL : ∀ F ∈ Γ, F.IsLC 0) (hR : ∀ F ∈ Δ, F.IsLC 0) :
    ∃ C : SF L, MInt Γ₁ Δ₁ Γ₂ Δ₂ C := by induction d generalizing Γ₁ Γ₂ Δ₁ Δ₂ with
  | cut _ h _ _ => cases h
  | ax A =>
    rcases ms_sng_add hΓ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases ms_sng_add hΔ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.bot, mint_bot ⟨.weakR .bot (.ax A)⟩⟩
    · exact ⟨A, hL A (by simp), ⟨.ax A⟩, ⟨.ax A⟩, fun _ _ hp => by simp [partPol, hp]⟩
    · exact ⟨_, mint_swap ⟨hL A (by simp), ⟨.ax A⟩, ⟨.ax A⟩, fun _ _ hp => by simp [partPol, hp]⟩⟩
    · exact ⟨.top, mint_top ⟨.weakL .top (.ax A)⟩⟩
  | botL => rcases ms_add_zero hΔ.symm with ⟨rfl, rfl⟩
            rcases ms_sng_add hΓ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              [exact ⟨.bot, mint_bot ⟨.ax .bot⟩⟩; exact ⟨.top, mint_top ⟨.weakL .top .botL⟩⟩]
  | topR => rcases ms_add_zero hΓ.symm with ⟨rfl, rfl⟩
            rcases ms_sng_add hΔ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              [exact ⟨.bot, mint_bot ⟨.weakR .bot .topR⟩⟩; exact ⟨.top, mint_top ⟨.ax .top⟩⟩]
  | @andL _ _ A B _ ih => refine splitL hΓ hΔ fun {G₁ G₂ _ _} h1 h2 =>
      let ⟨_, hM⟩ := ih (Γ₁ := A ::ₘ B ::ₘ G₁) (Γ₂ := G₂) (by simp [h1]) h2
        (pC (mhead hL).1 (pC (mhead hL).2 (pT hL))) hR; ⟨_, mintL hM (hM.2.1.map .andL)⟩
  | @orR _ _ A B _ ih => refine splitR hΓ hΔ fun {_ _ D₁ D₂} h1 h2 =>
      let ⟨_, hM⟩ := ih h1 (Δ₁ := A ::ₘ B ::ₘ D₁) (Δ₂ := D₂) (by simp [h2]) hL
        (pC (mhead hR).1 (pC (mhead hR).2 (pT hR))); ⟨_, mintL hM (swR ((swR2 hM.2.1).map .orR))⟩
  | @impR _ _ A B _ ih => refine splitR hΓ hΔ fun {G₁ G₂ D₁ D₂} h1 h2 =>
      let ⟨_, hM⟩ := ih (Γ₁ := A ::ₘ G₁) (Γ₂ := G₂) (Δ₁ := B ::ₘ D₁) (Δ₂ := D₂) (by simp [h1])
        (by simp [h2]) (pC (mhead hR).1 hL) (pC (mhead hR).2 (pT hR))
      ⟨_, mintL hM (swR ((swR hM.2.1).map .impR))⟩
  | @andR _ _ A B _ _ i₁ i₂ => refine splitR hΓ hΔ fun {_ _ D₁ D₂} h1 h2 =>
      let ⟨_, h₁⟩ := i₁ h1 (Δ₁ := A ::ₘ D₁) (Δ₂ := D₂) (by simp [h2]) hL (pC (mhead hR).1 (pT hR))
      let ⟨_, h₂⟩ := i₂ h1 (Δ₁ := B ::ₘ D₁) (Δ₂ := D₂) (by simp [h2]) hL (pC (mhead hR).2 (pT hR))
      ⟨_, mint_or2 h₁ h₂ fun _ a b => swR (lmap2 .andR (swR a) (swR b))⟩
  | @orL _ _ A B _ _ i₁ i₂ => refine splitL hΓ hΔ fun {G₁ G₂ _ _} h1 h2 =>
      let ⟨_, h₁⟩ := i₁ (Γ₁ := A ::ₘ G₁) (Γ₂ := G₂) (by simp [h1]) h2 (pC (mhead hL).1 (pT hL)) hR
      let ⟨_, h₂⟩ := i₂ (Γ₁ := B ::ₘ G₁) (Γ₂ := G₂) (by simp [h1]) h2 (pC (mhead hL).2 (pT hL)) hR
      ⟨_, mint_or2 h₁ h₂ fun _ => lmap2 .orL⟩
  | @impL _ _ A B _ _ i₁ i₂ => refine splitL hΓ hΔ fun {G₁ G₂ D₁ D₂} h1 h2 =>
      let ⟨_, h₁⟩ := i₁ h1 (Δ₁ := A ::ₘ D₁) (Δ₂ := D₂) (by simp [h2]) (pT hL) (pC (mhead hL).1 hR)
      let ⟨_, h₂⟩ := i₂ (Γ₁ := B ::ₘ G₁) (Γ₂ := G₂) (by simp [h1]) h2 (pC (mhead hL).2 (pT hL)) hR
      ⟨_, mint_or2 h₁ h₂ fun _ a => lmap2 .impL (swR a)⟩
  | @allL _ _ A t _ ih => refine splitL hΓ hΔ fun {G₁ G₂ _ _} h1 h2 =>
      let ⟨_, hM⟩ := ih (Γ₁ := A.openBVar t ::ₘ G₁) (Γ₂ := G₂) (by simp [h1]) h2
        (pC (isLC_openBVarAt (hL A.all (by simp))) (pT hL)) hR
      ⟨_, mintL hM (hM.2.1.map (.allL t))⟩
  | @exR _ _ A t _ ih => refine splitR hΓ hΔ fun {_ _ D₁ D₂} h1 h2 =>
      let ⟨_, hM⟩ := ih h1 (Δ₁ := A.openBVar t ::ₘ D₁) (Δ₂ := D₂) (by simp [h2]) hL
        (pC (isLC_openBVarAt (hR A.ex (by simp))) (pT hR))
      ⟨_, mintL hM (swR ((swR hM.2.1).map (.exR t)))⟩
  | @allR _ _ A x hx _ ih => refine splitR hΓ hΔ fun {_ _ D₁ D₂} h1 h2 =>
      let ⟨C, hM⟩ := ih h1 (Δ₁ := A.openBVar (.var x) ::ₘ D₁) (Δ₂ := D₂) (by simp [h2]) hL
        (pC (isLC_openBVarAt (hR A.all (by simp))) (pT hR))
      let hM' := (mint_close hM).2 fun h => hx (by simp [h1, h2] at h ⊢; tauto)
      ⟨_, mintL hM' (swR ((swR hM'.2.1).map
        (.allR x (fresh_ex_close (C := C) fun h => hx (by simp [h1, h2] at h ⊢; tauto)))))⟩
  | @exL _ _ A x hx _ ih => refine splitL hΓ hΔ fun {G₁ G₂ _ _} h1 h2 =>
      let ⟨C, hM⟩ := ih (Γ₁ := A.openBVar (.var x) ::ₘ G₁) (Γ₂ := G₂) (by simp [h1]) h2
        (pC (isLC_openBVarAt (hL A.ex (by simp))) (pT hL)) hR
      let hM' := (mint_close hM).2 fun h => hx (by simp [h1, h2] at h ⊢; tauto)
      ⟨_, mintL hM' (hM'.2.1.map
        (.exL x (fresh_ex_close (C := C) fun h => hx (by simp [h1, h2] at h ⊢; tauto))))⟩
  | weakL A _ ih => refine splitL hΓ hΔ fun h1 h2 =>
      let ⟨_, hM⟩ := ih h1 h2 (pT hL) hR; ⟨_, mintL hM (hM.2.1.map (.weakL A))⟩
  | weakR A _ ih => refine splitR hΓ hΔ fun h1 h2 =>
      let ⟨_, hM⟩ := ih h1 h2 hL (pT hR); ⟨_, mintL hM (swR (hM.2.1.map (.weakR A)))⟩
  | contrL A _ ih => refine splitL hΓ hΔ fun {G₁ G₂ _ _} h1 h2 =>
      let ⟨_, hM⟩ := ih (Γ₁ := A ::ₘ A ::ₘ G₁) (Γ₂ := G₂) (by simp [h1]) h2
        (pC (mhead hL) hL) hR; ⟨_, mintL hM (hM.2.1.map (.contrL A))⟩
  | contrR A _ ih => refine splitR hΓ hΔ fun {_ _ D₁ D₂} h1 h2 =>
      let ⟨_, hM⟩ := ih h1 (Δ₁ := A ::ₘ A ::ₘ D₁) (Δ₂ := D₂) (by simp [h2]) hL (pC (mhead hR) hR)
      ⟨_, mintL hM (swR ((swR2 hM.2.1).map (.contrR A)))⟩

private theorem maehara_close_fvars {Γ₁ Δ₁ Γ₂ Δ₂ : MS L} {C : SF L} (hM : MInt Γ₁ Δ₁ Γ₂ Δ₂ C) :
    ∃ C' : SF L, MInt Γ₁ Δ₁ Γ₂ Δ₂ C' ∧ C'.freeVars ⊆ (FV Γ₁ ∪ FV Δ₁) ∩ (FV Γ₂ ∪ FV Δ₂) := by
  let K := (FV Γ₁ ∪ FV Δ₁) ∩ (FV Γ₂ ∪ FV Δ₂)
  suffices ∀ s : Finset ℕ, ∀ C : SF L, MInt Γ₁ Δ₁ Γ₂ Δ₂ C → C.freeVars \ K ⊆ s →
      ∃ C', MInt Γ₁ Δ₁ Γ₂ Δ₂ C' ∧ C'.freeVars ⊆ K from this (C.freeVars \ K) C hM Finset.Subset.rfl
  intro s; induction s using Finset.induction_on with
  | empty => exact fun C hC hs => ⟨C, hC, fun x hx => by
      by_contra hK; exact Finset.notMem_empty x (hs (Finset.mem_sdiff.mpr ⟨hx, hK⟩))⟩
  | insert x s _ ih =>
    intro C hC hs
    have hS {D : SF L} (hD : D.freeVars = C.freeVars.erase x) : D.freeVars \ K ⊆ s := fun y hy => by
      rw [Finset.mem_sdiff, hD, Finset.mem_erase] at hy
      exact (Finset.mem_insert.mp (hs (Finset.mem_sdiff.mpr ⟨hy.1.2, hy.2⟩))).resolve_left hy.1.1
    have hF := hS (freeVars_closeFVarAt 0 x C)
    if hx1 : x ∉ FV Γ₁ ∪ FV Δ₁ then exact ih _ (mint_close hC |>.1 hx1) hF
    else if hx2 : x ∉ FV Γ₂ ∪ FV Δ₂ then exact ih _ (mint_close hC |>.2 hx2) hF
    else exact ih C hC fun y hy => (Finset.mem_insert.mp (hs hy)).resolve_left fun e =>
      (Finset.mem_sdiff.mp hy).2 (e ▸ Finset.mem_inter.mpr ⟨of_not_not hx1, of_not_not hx2⟩)

/-- Canonical `l`-tuple of distinct free variables `x₀, ..., x_{l-1}` for Beth definability. -/
def freeVarTuple (l : ℕ) : Fin l → L.Term (ℕ ⊕ ℕ) := fun i => Term.var (.inl i.1)

private theorem beth_definability {Γ : MS L} (hΓ : ∀ F ∈ Γ, F.IsLC 0) {l : ℕ} {R R' : L.Relations l}
    (hRR' : R' ≠ R) (hR' : ∀ F ∈ Γ, (⟨l, R'⟩ : RPair L) ∉ F.rels)
    (hImpl : LKDerivable true (Γ + Γ.map (renameRel (replaceRel R R')))
      {(SeqFormula.rel R (freeVarTuple l)).imp (SeqFormula.rel R' (freeVarTuple l))}) :
    ∃ D : SF L, D.IsLC 0 ∧ (⟨l, R⟩ : RPair L) ∉ D.rels ∧ (⟨l, R'⟩ : RPair L) ∉ D.rels ∧
      LKD Γ {((SeqFormula.rel R (freeVarTuple l)).imp D).and
               (D.imp (SeqFormula.rel R (freeVarTuple l)))} := by
  let vs := freeVarTuple (L := L) l; let Γ' := Γ.map (renameRel (replaceRel R R'))
  let A : SF L := .rel R vs; let B : SF L := .rel R' vs; rcases hImpl with ⟨dI⟩
  rcases (LKDeriv.cut (A.imp B) rfl dI (.impL (Γ := {A}) (Δ := {B})
    (by simpa [← Multiset.cons_zero, Multiset.cons_swap] using LKDeriv.weakR B (.ax A))
    (by simpa [← Multiset.cons_zero, Multiset.cons_swap] using LKDeriv.weakL A (.ax B)))).cutElim
    with ⟨dCF⟩
  rcases maehara_raw dCF (show (Γ + Γ') + {A} = (A ::ₘ Γ) + Γ' by
      simp only [← Multiset.singleton_add]; ac_rfl) rfl (fun F hF => by
    simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_map] at hF
    exact hF.elim (fun h => h.elim (hΓ F) fun ⟨G, hG, e⟩ => e ▸ isLC_renameRel _ (hΓ G hG))
      (· ▸ fun _ => trivial)) (fun F hF => by
    simp only [zero_add, Multiset.mem_singleton] at hF; exact hF ▸ fun _ => trivial) with
    ⟨D, hDLC, ⟨d₁⟩, ⟨d₂⟩, hP⟩
  have hNoR : (⟨l, R⟩ : RPair L) ∉ D.rels := fun hm => by
    rcases (hm.elim (⟨true, ·⟩) (⟨false, ·⟩) : ∃ pol, _ ∈ D.relsPol pol) with ⟨pol, hp⟩
    rcases (hP pol hp).2 with hA | hB
    · simp only [Γ', Set.mem_iUnion, Multiset.mem_map] at hA; rcases hA with ⟨_, ⟨_, _, rfl⟩, hG⟩
      rw [relsPol_renameRel] at hG; rcases hG with ⟨⟨m, S⟩, _, hEq⟩
      cases (congrArg Sigma.fst hEq : m = l); rcases eq_of_heq (Sigma.mk.inj hEq).2 with hEq
      by_cases hSR : S = R; · subst hSR; rw [replaceRel_self] at hEq; exact hRR' hEq
      · exact hSR (replaceRel_ne (R := R) (R' := R') (S := S)
          (fun e => hSR (eq_of_heq (Sigma.mk.inj e).2)) ▸ hEq)
    · simp only [Set.mem_iUnion, Multiset.mem_singleton] at hB
      rcases hB with ⟨_, rfl, hB⟩; cases pol <;> simp [B, relsPol, hRR'.symm] at hB
  have hNoR' : (⟨l, R'⟩ : RPair L) ∉ D.rels := fun hm => by
    rcases (hm.elim (⟨true, ·⟩) (⟨false, ·⟩) : ∃ pol, _ ∈ D.relsPol pol) with ⟨pol, hp⟩
    rcases (hP pol hp).1 with hA | hB
    · simp only [Set.mem_iUnion, Multiset.mem_cons] at hA; rcases hA with ⟨F, rfl | hF, hFp⟩
      · cases pol <;> simp [A, relsPol, hRR'] at hFp
      · exact hR' F hF (by cases pol <;> [exact Or.inr hFp; exact Or.inl hFp])
    · simp at hB
  have d₂' := d₂.renameRel (replaceRel R' R)
  simp only [Multiset.map_cons, Multiset.map_singleton] at d₂'
  have hDfix : D.renameRel (replaceRel R' R) = D := by
    simpa [renameRel_id] using renameRel_inv (f := fun S => S) (g := replaceRel R' R) (A := D)
      fun S hS => replaceRel_ne (R := R') (R' := R) (S := S) (fun e => hNoR' (e ▸ hS))
  have hΓfix : Γ'.map (renameRel (replaceRel R' R)) = Γ := by
    rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id Γ]
    refine Multiset.map_congr rfl fun F hF => renameRel_inv fun {m} S hS => ?_
    by_cases hSR : (⟨m, S⟩ : RPair L) = ⟨l, R⟩
    · cases (congrArg Sigma.fst hSR : m = l); rcases eq_of_heq (Sigma.mk.inj hSR).2 with rfl
      rw [replaceRel_self, replaceRel_self]
    · rw [replaceRel_ne (R := R) (R' := R') (S := S) hSR,
        replaceRel_ne (R := R') (R' := R) (S := S) (fun e => hR' F hF (e ▸ hS))]
  have hBA : B.renameRel (replaceRel R' R) = A := by simp [A, B, renameRel, replaceRel_self]
  rw [hDfix, hΓfix, hBA] at d₂'; let ⟨e₂⟩ := d₂'
  exact ⟨D, hDLC, hNoR, hNoR', ⟨.andR (.impR d₁) (.impR e₂)⟩⟩

/-- Maehara's partitioned-sequent interpolation lemma, Craig–Lyndon, and Beth definability. -/
theorem maeharaLemma_craigLyndon_interpolation (L : FirstOrder.Language.{u, v}) :
    (∀ {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (SeqFormula L)},
      (∀ F ∈ Γ₁ + Γ₂ + (Δ₁ + Δ₂), F.IsLC 0) → LKDerivable false (Γ₁ + Γ₂) (Δ₁ + Δ₂) →
      ∃ C : SeqFormula L, C.IsLC 0 ∧
        LKDerivable false Γ₁ (C ::ₘ Δ₁) ∧ LKDerivable false (C ::ₘ Γ₂) Δ₂ ∧
        C.posRels ⊆ (msPosRels Γ₁ ∪ msNegRels Δ₁) ∩ (msNegRels Γ₂ ∪ msPosRels Δ₂) ∧
        C.negRels ⊆ (msNegRels Γ₁ ∪ msPosRels Δ₁) ∩ (msPosRels Γ₂ ∪ msNegRels Δ₂) ∧
        C.freeVars ⊆ (msFreeVars Γ₁ ∪ msFreeVars Δ₁) ∩ (msFreeVars Γ₂ ∪ msFreeVars Δ₂)) ∧
    (∀ {A B : SeqFormula L}, A.IsLC 0 → B.IsLC 0 → LKDerivable true {A} {B} →
      ∃ C : SeqFormula L, C.IsLC 0 ∧
        LKDerivable false {A} {C} ∧ LKDerivable false {C} {B} ∧
        C.posRels ⊆ A.posRels ∩ B.posRels ∧ C.negRels ⊆ A.negRels ∩ B.negRels ∧
        C.freeVars ⊆ A.freeVars ∩ B.freeVars) ∧
    (∀ {Γ : Multiset (SeqFormula L)}, (∀ F ∈ Γ, F.IsLC 0) →
      ∀ {l : ℕ} {R R' : L.Relations l}, R' ≠ R →
      (∀ F ∈ Γ, (⟨l, R'⟩ : Σ n, L.Relations n) ∉ F.rels) →
      LKDerivable true (Γ + Γ.map (renameRel (replaceRel R R')))
        {(SeqFormula.rel R (freeVarTuple l)).imp (SeqFormula.rel R' (freeVarTuple l))} →
      ∃ D : SeqFormula L, D.IsLC 0 ∧
        (⟨l, R⟩ : Σ n, L.Relations n) ∉ D.rels ∧ (⟨l, R'⟩ : Σ n, L.Relations n) ∉ D.rels ∧
        LKDerivable false Γ
          {((SeqFormula.rel R (freeVarTuple l)).imp D).and
            (D.imp (SeqFormula.rel R (freeVarTuple l)))}) :=
  ⟨fun hLC ⟨d⟩ =>
      let ⟨_, hM⟩ := maehara_raw d rfl rfl (fun F h => hLC F (Multiset.mem_add.mpr (Or.inl h)))
        (fun F h => hLC F (Multiset.mem_add.mpr (Or.inr h)))
      let ⟨C', ⟨h1, h2, h3, hP⟩, hFV⟩ := maehara_close_fvars hM
      ⟨C', h1, h2, h3, hP true, hP false, hFV⟩,
    fun {A B} hA hB ⟨d⟩ => let ⟨d'⟩ := d.cutElim
      let ⟨_, hM⟩ := maehara_raw d' (Γ₁ := {A}) (Γ₂ := 0) (Δ₁ := 0) (Δ₂ := {B}) (by simp) (by simp)
        (fun _ h => (Multiset.mem_singleton.mp h) ▸ hA)
        (fun _ h => (Multiset.mem_singleton.mp h) ▸ hB)
      let ⟨C', ⟨h1, h2, h3, hP⟩, hFV⟩ := maehara_close_fvars hM
      ⟨C', h1, h2, h3, by simpa [partPol, posRels] using hP true,
        by simpa [partPol, negRels] using hP false, by simpa using hFV⟩,
    fun {_} hΓ {_ _ _} => beth_definability hΓ⟩

/-! ### Section 6: Non-Vacuity and Classical vs Intuitionistic Separation Witnesses -/

/-- The law of excluded middle `A ∨ (A → ⊥)` is cut-free derivable in `LK` for every formula. -/
theorem lk_excluded_middle (A : SeqFormula L) : LKDerivable false 0 {A.or (A.imp .bot)} :=
  ⟨.orR (by rw [Multiset.cons_swap]; exact .impR (.weakR .bot (.ax A)))⟩

private theorem lj_not_atomic_bot {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (ℕ ⊕ ℕ))
    {Γ : MS L} {Δ : OS L} (d : LJT Γ Δ) (hΓ : ∀ F ∈ Γ, F = .rel R ts)
    (hΔ : Δ = none ∨ Δ = some .bot) : False := by induction d with
  | cut _ h _ _ => cases h | botL => cases hΓ .bot (by simp)
  | ax A => have h1 := hΓ A (by simp); rcases hΔ with h0 | h0 <;> simp [h1] at h0
  | weakL _ _ ih => exact ih (pT hΓ) hΔ | weakR _ _ ih => exact ih hΓ (Or.inl rfl)
  | contrL A _ ih => exact ih (pC (hΓ A (by simp)) hΓ) hΔ
  | andL _ | orL _ _ | impL _ _ | allL _ _ | exL _ _ _ =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hΓ; cases hΓ.1
  | _ => rcases hΔ with h0 | h0 <;> simp at h0

/-- The law of excluded middle `P ∨ (P → ⊥)` is not derivable in `LJ` for any atomic formula `P`. -/
theorem not_lj_excluded_middle_atomic {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (ℕ ⊕ ℕ)) :
    ¬ LJDerivable true (0 : Multiset (SeqFormula L))
      (some ((SeqFormula.rel R ts).or ((SeqFormula.rel R ts).imp .bot))) := fun h =>
  have h1 : ∀ {Γ Δ} (_ : LJT Γ Δ), Γ = 0 →
      Δ = some (SeqFormula.rel R ts) ∨ Δ = some ((SeqFormula.rel R ts).imp .bot) → False :=
    fun d hΓ hΔ => by cases d with
    | cut _ h _ _ => cases h | weakR _ d₀ => exact d₀.not_cutFree_none_bot hΓ (Or.inl rfl)
    | impR d₃ => subst hΓ; rcases hΔ with h0 | h0 <;> cases h0
                 exact lj_not_atomic_bot R ts d₃ (fun _ => Multiset.mem_singleton.mp) (Or.inr rfl)
    | _ => rcases hΔ with h0 | h0 <;> simp at hΓ h0
  ((gentzenLJ_cutElimination_disjunctionWitness L).2.2.2.1 _ _ h).elim
    (fun ⟨d⟩ => h1 d rfl (Or.inl rfl)) (fun ⟨d⟩ => h1 d rfl (Or.inr rfl))

private theorem herbrand_concrete_witness {l : ℕ} (R : L.Relations l) :
    let P : SeqFormula L := .rel R (fun _ => Term.var (.inr 0))
    ∃ ts : List (Fin 1 → L.Term ℕ), ts ≠ [] ∧
      LKDerivable false 0 (ts.map (fun σ => (P.imp P).openBVarMany σ) : Multiset (SeqFormula L)) :=
  let P : SeqFormula L := .rel R (fun _ => Term.var (.inr 0))
  let ⟨ts, hne, hM, _⟩ := herbrand_existentialDisjunction_cutFree (k := 1) (A := P.imp P)
    ⟨trivial, trivial⟩ ⟨(LKDeriv.exR (.var 0) (.impR (.ax (P.openBVar (.var 0))))).weakenCut⟩
  ⟨ts, hne, hM⟩

private theorem craigLyndon_concrete_witness {A B C : SeqFormula L}
    (hA : A.IsLC 0) (hB : B.IsLC 0) (hC : C.IsLC 0) :
    ∃ I : SeqFormula L, I.IsLC 0 ∧ LKDerivable false {A.and B} {I} ∧
      LKDerivable false {I} {B.or C} ∧ I.posRels ⊆ (A.and B).posRels ∩ (B.or C).posRels ∧
      I.negRels ⊆ (A.and B).negRels ∩ (B.or C).negRels :=
  let ⟨I, hI, d₁, d₂, hP, hN, _⟩ := (maeharaLemma_craigLyndon_interpolation L).2.1
    (A := A.and B) (B := B.or C) ⟨hA, hB⟩ ⟨hB, hC⟩
    ⟨(LKDeriv.andL (.orR (by
      rw [Multiset.cons_swap B C]; exact .weakL A (.weakR C (.ax B))))).weakenCut⟩
  ⟨I, hI, d₁, d₂, hP, hN⟩

end PaperLib.Logic.KripkeJoyalGentzenBuchi
