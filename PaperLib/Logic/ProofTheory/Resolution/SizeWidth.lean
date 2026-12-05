module

public import PaperLib.Logic.ProofTheory.Resolution.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ben-Sasson–Wigderson Size–Width Theorem and Resolution Benchmarks

Tautology pruning, fat-clause reduction, the Ben-Sasson–Wigderson size–width theorem
`PropositionalResolution.benSasson_wigderson_size_width`, and explicit satisfiable and
unsatisfiable benchmarks (`completeCNF`, `exampleSatCNF`) built on top of
`PaperLib.Logic.ProofTheory.Resolution.Basic` under standard Lean axioms.

## Main declarations

* `PropositionalResolution.exists_tautologyFree_refutation`: pruning tautological clauses from
  Resolution refutations without increasing size or width.
* `PropositionalResolution.width_le_of_fatClauses_lt`: inductive Ben-Sasson–Wigderson width
  bound via fat-clause counting.
* `PropositionalResolution.benSasson_wigderson_size_width`: the exponential size–width lower bound
  $\exp(\max(w(F \vdash \bot) - w(F) - 2, 0)^2 / (18 |\alpha|)) \le S(F \vdash \bot)$.
* `PropositionalResolution.completeCNF`, `PropositionalResolution.completeCNF_not_isTautology`,
  `PropositionalResolution.completeCNF_unsat`, `PropositionalResolution.completeCNF_refutation`,
  `PropositionalResolution.exampleSatCNF`, `PropositionalResolution.exampleSatCNF_def`,
  `PropositionalResolution.exampleSatCNF_satisfiable`,
  `PropositionalResolution.exampleSatCNF_isEmpty_refutation`: non-degenerate unsatisfiable and
  satisfiable benchmarks.
-/

public section

universe u

namespace PropositionalResolution

/-! ### Tautology Pruning and the Ben-Sasson–Wigderson Size–Width Theorem -/

section SizeWidth

variable {α : Type u}

private def Derivation.snoc [DecidableEq α] {F : CNFFormula α} (π : Derivation F) (C : Clause α)
    (hC : C ∈ F ∨ ∃ (j k : Fin π.steps.length) (v : α),
      IsResolvent π.steps[j] π.steps[k] v C) : Derivation F where
  steps := π.steps ++ [C]
  valid i := by
    by_cases hi : i.1 < π.steps.length
    · rw [show (π.steps ++ [C])[i] = π.steps[i.1]'hi from List.getElem_append_left hi]
      rcases π.valid ⟨i.1, hi⟩ with h | ⟨j, k, v, hj, hk, hres⟩
      · exact Or.inl h
      · refine Or.inr ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 (by simp)⟩,
          ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩, v, hj, hk, ?_⟩
        simpa [List.getElem_append_left j.2, List.getElem_append_left k.2] using hres
    · have hlen : i.1 < π.steps.length + 1 := by simpa using i.2
      have hi_eq : i.1 = π.steps.length := by omega
      rw [show (π.steps ++ [C])[i] = C by change (π.steps ++ [C])[i.1]'i.2 = C; simp [hi_eq]]
      rcases hC with h | ⟨j, k, v, hres⟩
      · exact Or.inl h
      · refine Or.inr ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 (by simp)⟩,
          ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩, v,
          by dsimp only; omega, by dsimp only; omega, ?_⟩
        simpa [List.getElem_append_left j.2, List.getElem_append_left k.2] using hres

private theorem width_snoc_le [DecidableEq α] {F : CNFFormula α} {π : Derivation F} {C : Clause α}
    {hC : C ∈ F ∨ ∃ (j k : Fin π.steps.length) (v : α), IsResolvent π.steps[j] π.steps[k] v C}
    {w : ℕ} (hπ : π.width ≤ w) (hCw : C.card ≤ w) : (π.snoc C hC).width ≤ w :=
  (Derivation.width_le_iff _).mpr fun E hE ↦ by
    simp only [Derivation.snoc, List.mem_append, List.mem_singleton] at hE
    rcases hE with hE | rfl
    · exact (π.card_le_width_of_mem hE).trans hπ
    · exact hCw

private theorem subclause_resolvent_case [DecidableEq α] {C₁ C₂ D₁ D₂ R : Clause α} {v : α}
    (hD₁ : D₁ ⊆ C₁) (hD₂ : D₂ ⊆ C₂) (hR : IsResolvent C₁ C₂ v R) :
    D₁ ⊆ R ∨ D₂ ⊆ R ∨
      (IsResolvent D₁ D₂ v (resolvent D₁ D₂ v) ∧ resolvent D₁ D₂ v ⊆ R) := by
  rw [isResolvent_iff] at hR; rcases hR with ⟨_, _, rfl⟩
  rw [resolvent_apply]
  by_cases h1 : (⟨v, true⟩ : Literal α) ∈ D₁
  · by_cases h2 : (⟨v, false⟩ : Literal α) ∈ D₂
    · refine Or.inr (Or.inr ⟨(isResolvent_iff D₁ D₂ v (resolvent D₁ D₂ v)).mpr ⟨h1, h2, rfl⟩, ?_⟩)
      rw [resolvent_apply]
      exact Finset.union_subset_union (Finset.erase_subset_erase _ hD₁)
        (Finset.erase_subset_erase _ hD₂)
    · exact Or.inr (Or.inl fun l hl ↦
        Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h ↦ h2 (h ▸ hl), hD₂ hl⟩))
  · exact Or.inl fun l hl ↦
      Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h ↦ h1 (h ▸ hl), hD₁ hl⟩)

private theorem subset_resolvent_of_tautology [DecidableEq α] {C₁ C₂ R : Clause α} {v : α}
    (hR : IsResolvent C₁ C₂ v R) (hRnt : ¬ IsTautology R) :
    (IsTautology C₁ → C₂ ⊆ R) ∧ (IsTautology C₂ → C₁ ⊆ R) := by
  rw [isResolvent_iff] at hR; rcases hR with ⟨_, _, rfl⟩
  simp only [isTautology_iff, resolvent_apply] at hRnt ⊢
  constructor <;> rintro ⟨y, hy1, hy2⟩
  · by_cases hyv : y = v
    · subst hyv; intro l hl
      by_cases hlf : l = ⟨y, false⟩
      · subst hlf; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by simp, hy2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hlf, hl⟩)
    · exact absurd ⟨y,
        Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h ↦ hyv (congrArg Literal.var h), hy1⟩),
        Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h ↦ hyv (congrArg Literal.var h), hy2⟩)⟩
        hRnt
  · by_cases hyv : y = v
    · subst hyv; intro l hl
      by_cases hlt : l = ⟨y, true⟩
      · subst hlt; exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨by simp, hy1⟩)
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hlt, hl⟩)
    · exact absurd ⟨y,
        Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h ↦ hyv (congrArg Literal.var h), hy1⟩),
        Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h ↦ hyv (congrArg Literal.var h), hy2⟩)⟩
        hRnt

/-- Unified prefix-transformation theorem with injective witnesses: transforms a refutation `π`
of `F` into a tautology-free refutation `π'` of `G` with bounded size, width, and fat-clause
count. -/
private theorem transform_refutation [DecidableEq α] {F G : CNFFormula α}
    (π : Refutation F) (skip : Clause α → Prop) [DecidablePred skip] (φ : Clause α → Clause α)
    (hφ_sub : ∀ C, φ C ⊆ C) (hskip_empty : ¬ skip ∅)
    (hax : ∀ C ∈ F, ¬ skip C → φ C ∈ G ∧ ¬ IsTautology (φ C))
    (hres_ok : ∀ {C₁ C₂ R : Clause α} {v : α}, IsResolvent C₁ C₂ v R → ¬ skip R →
      ¬ IsTautology (φ R) ∧
      ((¬ skip C₁ ∧ φ C₁ ⊆ φ R) ∨ (¬ skip C₂ ∧ φ C₂ ⊆ φ R) ∨
        (¬ skip C₁ ∧ ¬ skip C₂ ∧ IsResolvent (φ C₁) (φ C₂) v (φ R)))) (t : ℕ) :
    ∃ π' : Refutation G,
      π'.size ≤ π.size ∧ π'.width ≤ π.width ∧ (∀ D ∈ π'.steps, ¬ IsTautology D) ∧
      (∀ D ∈ π'.steps, ∃ C ∈ π.steps, D ⊆ φ C) ∧
      (π'.steps.toFinset.filter (fun D ↦ t < D.card)).card ≤
        (π.steps.toFinset.filter (fun C ↦ t < C.card ∧ ¬ skip C)).card := by
  suffices h : ∀ (n : ℕ) (hn : n ≤ π.steps.length),
      ∃ (π' : Derivation G) (wit : Clause α → Clause α),
        π'.steps.length ≤ n ∧ π'.width ≤ π.width ∧ (∀ D ∈ π'.steps, ¬ IsTautology D) ∧
        (∀ D ∈ π'.steps, wit D ∈ π.steps ∧ ¬ skip (wit D) ∧ D ⊆ φ (wit D)) ∧
        Set.InjOn wit (π'.steps.toFinset : Set (Clause α)) ∧
        (∀ i (hi : i < n), skip (π.steps[i]'(lt_of_lt_of_le hi hn)) ∨
          ∃ D ∈ π'.steps, D ⊆ φ (π.steps[i]'(lt_of_lt_of_le hi hn))) by
    rcases h π.steps.length le_rfl with ⟨π', wit, hlen, hw, hnt, hwit, hinj, hcov⟩
    rcases List.getElem_of_mem π.empty_mem with ⟨i₀, hi₀, hi₀_eq⟩
    rcases hcov i₀ hi₀ with hsk | ⟨D, hDm, hDs⟩
    · exact absurd (hi₀_eq ▸ hsk) hskip_empty
    · have hD0 : D = ∅ :=
        Finset.subset_empty.mp (hDs.trans ((hφ_sub _).trans (by simp [hi₀_eq])))
      subst hD0
      refine ⟨⟨π', hDm⟩, by simpa [Derivation.size_eq_length] using hlen, hw, hnt,
        fun D hD ↦ ⟨wit D, (hwit D hD).1, (hwit D hD).2.2⟩, ?_⟩
      have hsub : (π'.steps.toFinset.filter (fun D ↦ t < D.card)).image wit ⊆
          π.steps.toFinset.filter (fun C ↦ t < C.card ∧ ¬ skip C) := by
        intro C hC; rcases Finset.mem_image.mp hC with ⟨D, hD, rfl⟩
        rcases Finset.mem_filter.mp hD with ⟨hDm', hDt⟩
        rcases hwit D (List.mem_toFinset.mp hDm') with ⟨hwm, hwsk, hwsub⟩
        have := Finset.card_le_card (hwsub.trans (hφ_sub _))
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hwm, by omega, hwsk⟩
      exact (Finset.card_image_of_injOn (hinj.mono fun _ hD ↦ (Finset.mem_filter.mp hD).1)).symm
        |>.trans_le (Finset.card_le_card hsub)
  intro n; induction n with
  | zero =>
    intro _; exact ⟨⟨[], fun i ↦ Fin.elim0 i⟩, id, le_rfl,
      by simp [Derivation.width_eq_zero_of_steps_nil], by simp,
      by simp, by simp, fun _ hi ↦ absurd hi (by omega)⟩
  | succ n ih =>
    intro hn; rcases ih (Nat.le_of_succ_le hn) with ⟨π', wit, hlen, hw, hnt, hwit, hinj, hcov⟩
    have hn_lt : n < π.steps.length := hn; let C := π.steps[n]'hn_lt
    by_cases hCskip : skip C
    · exact ⟨π', wit, by omega, hw, hnt, hwit, hinj, fun i hi ↦ by
        by_cases hin : i < n
        · exact hcov i hin
        · have : i = n := by omega
          subst this; exact Or.inl hCskip⟩
    · by_cases hcovC : ∃ D ∈ π'.steps, D ⊆ φ C
      · exact ⟨π', wit, by omega, hw, hnt, hwit, hinj, fun i hi ↦ by
          by_cases hin : i < n
          · exact hcov i hin
          · have : i = n := by omega
            subst this; exact Or.inr hcovC⟩
      · have addStep : ∀ (Dnew : Clause α), Dnew ⊆ φ C → ¬ IsTautology Dnew →
            (Dnew ∈ G ∨ ∃ (j₀ k₀ : Fin π'.steps.length) (v₀ : α),
              IsResolvent π'.steps[j₀] π'.steps[k₀] v₀ Dnew) →
            ∃ (π'' : Derivation G) (wit' : Clause α → Clause α),
              π''.steps.length ≤ n + 1 ∧ π''.width ≤ π.width ∧
              (∀ D ∈ π''.steps, ¬ IsTautology D) ∧
              (∀ D ∈ π''.steps, wit' D ∈ π.steps ∧ ¬ skip (wit' D) ∧ D ⊆ φ (wit' D)) ∧
              Set.InjOn wit' (π''.steps.toFinset : Set (Clause α)) ∧
              (∀ i (hi : i < n + 1), skip (π.steps[i]'(lt_of_lt_of_le hi hn)) ∨
                ∃ D ∈ π''.steps, D ⊆ φ (π.steps[i]'(lt_of_lt_of_le hi hn))) := by
          intro Dnew hDsub hDnt hDvalid
          have hDnew_notMem : Dnew ∉ π'.steps := fun hm ↦ hcovC ⟨Dnew, hm, hDsub⟩
          have hC_ne_wit : ∀ D ∈ π'.steps, wit D ≠ C := fun D hDm hEq ↦
            hcovC ⟨D, hDm, hEq ▸ (hwit D hDm).2.2⟩
          let π'' := π'.snoc Dnew hDvalid; let wit' := Function.update wit Dnew C
          have hDw : Dnew.card ≤ π.width := (Finset.card_le_card (hDsub.trans (hφ_sub C))).trans
            (π.card_le_width_of_mem (List.getElem_mem hn_lt))
          refine ⟨π'', wit', by simp [π'', Derivation.snoc]; omega, width_snoc_le hw hDw,
            fun D hD ↦ ?_, fun D hD ↦ ?_, fun D₁ hD₁ D₂ hD₂ heq ↦ ?_, fun i hi ↦ ?_⟩
          · simp only [π'', Derivation.snoc, List.mem_append, List.mem_singleton] at hD
            rcases hD with hD | rfl
            · exact hnt D hD
            · exact hDnt
          · simp only [π'', Derivation.snoc, List.mem_append, List.mem_singleton] at hD
            rcases hD with hD | rfl
            · have hne : D ≠ Dnew := fun h ↦ hDnew_notMem (h ▸ hD)
              simpa [wit', hne] using hwit D hD
            · simp [wit', List.getElem_mem hn_lt, C, hCskip, hDsub]
          · have h1 : D₁ ∈ π'.steps ∨ D₁ = Dnew := by
              simpa [π'', Derivation.snoc] using List.mem_toFinset.mp hD₁
            have h2 : D₂ ∈ π'.steps ∨ D₂ = Dnew := by
              simpa [π'', Derivation.snoc] using List.mem_toFinset.mp hD₂
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · have hne1 : D₁ ≠ Dnew := fun h ↦ hDnew_notMem (h ▸ h1)
              have hne2 : D₂ ≠ Dnew := fun h ↦ hDnew_notMem (h ▸ h2)
              simp only [wit', Function.update_of_ne hne1, Function.update_of_ne hne2] at heq
              exact hinj (List.mem_toFinset.mpr h1) (List.mem_toFinset.mpr h2) heq
            · have hne1 : D₁ ≠ Dnew := fun h ↦ hDnew_notMem (h ▸ h1)
              simp only [wit', Function.update_of_ne hne1] at heq
              rw [h2, Function.update_self] at heq
              exact absurd heq (hC_ne_wit D₁ h1)
            · have hne2 : D₂ ≠ Dnew := fun h ↦ hDnew_notMem (h ▸ h2)
              simp only [wit', Function.update_of_ne hne2] at heq
              rw [h1, Function.update_self] at heq
              exact absurd heq.symm (hC_ne_wit D₂ h2)
            · exact h1.trans h2.symm
          · by_cases hin : i < n
            · rcases hcov i hin with hsk | ⟨D, hDm, hDs⟩
              · exact Or.inl hsk
              · exact Or.inr ⟨D, by simp [π'', Derivation.snoc, hDm], hDs⟩
            · have : i = n := by omega
              subst this; exact Or.inr ⟨Dnew, by simp [π'', Derivation.snoc], hDsub⟩
        rcases π.valid ⟨n, hn_lt⟩ with hC_in | ⟨j, k, v, hj, hk, hres⟩
        · exact addStep (φ C) Finset.Subset.rfl (hax C hC_in hCskip).2
            (Or.inl (hax C hC_in hCskip).1)
        · rcases hres_ok hres hCskip with ⟨hφCnt, ⟨hns1, hsub1⟩ | ⟨hns2, hsub2⟩ |
              ⟨hns1, hns2, hresφ⟩⟩
          · rcases hcov j.1 hj with h1 | ⟨D₁, hD₁m, hD₁s⟩
            · exact absurd h1 hns1
            · exact absurd ⟨D₁, hD₁m, hD₁s.trans hsub1⟩ hcovC
          · rcases hcov k.1 hk with h2 | ⟨D₂, hD₂m, hD₂s⟩
            · exact absurd h2 hns2
            · exact absurd ⟨D₂, hD₂m, hD₂s.trans hsub2⟩ hcovC
          · rcases hcov j.1 hj with h1 | ⟨D₁, hD₁m, hD₁s⟩
            · exact absurd h1 hns1
            · rcases hcov k.1 hk with h2 | ⟨D₂, hD₂m, hD₂s⟩
              · exact absurd h2 hns2
              · rcases subclause_resolvent_case hD₁s hD₂s hresφ with h1 | h2 | ⟨hresD, hRsub⟩
                · exact absurd ⟨D₁, hD₁m, h1⟩ hcovC
                · exact absurd ⟨D₂, hD₂m, h2⟩ hcovC
                · rcases List.getElem_of_mem hD₁m with ⟨j', hj', hj'_eq⟩
                  rcases List.getElem_of_mem hD₂m with ⟨k', hk', hk'_eq⟩
                  rw [isResolvent_iff] at hresD
                  exact addStep (resolvent D₁ D₂ v) hRsub
                    (fun hT ↦ by
                      rcases (isTautology_iff _).mp hT with ⟨y, hy1, hy2⟩
                      exact hφCnt ((isTautology_iff _).mpr ⟨y, hRsub hy1, hRsub hy2⟩))
                    (Or.inr ⟨⟨j', hj'⟩, ⟨k', hk'⟩, v, (isResolvent_iff _ _ _ _).mpr
                      ⟨hj'_eq.symm ▸ hresD.1, hk'_eq.symm ▸ hresD.2.1, by
                        change resolvent D₁ D₂ v =
                          resolvent (π'.steps[j']'hj') (π'.steps[k']'hk') v
                        rw [hj'_eq, hk'_eq]⟩⟩)

/-- Any Resolution refutation of a tautology-free CNF formula `F` can be pruned to a tautology-free
refutation of `F` without increasing size or width. -/
theorem exists_tautologyFree_refutation [DecidableEq α] {F : CNFFormula α}
    (hNT : ∀ C ∈ F, ¬ IsTautology C) (π : Refutation F) :
    ∃ π' : Refutation F,
      π'.size ≤ π.size ∧ π'.width ≤ π.width ∧ ∀ C ∈ π'.steps, ¬ IsTautology C := by
  classical
  have hres_ok : ∀ {C₁ C₂ R : Clause α} {v : α}, IsResolvent C₁ C₂ v R → ¬ IsTautology R →
      ¬ IsTautology R ∧ ((¬ IsTautology C₁ ∧ C₁ ⊆ R) ∨ (¬ IsTautology C₂ ∧ C₂ ⊆ R) ∨
        (¬ IsTautology C₁ ∧ ¬ IsTautology C₂ ∧ IsResolvent C₁ C₂ v R)) := by
    intro C₁ C₂ R v hR hRnt; refine ⟨hRnt, ?_⟩
    by_cases h1 : IsTautology C₁
    · by_cases h2 : IsTautology C₂
      · exfalso; have hsub := (subset_resolvent_of_tautology hR hRnt).1 h1
        rcases (isTautology_iff _).mp h2 with ⟨y, hy1, hy2⟩
        exact hRnt ((isTautology_iff _).mpr ⟨y, hsub hy1, hsub hy2⟩)
      · exact Or.inr (Or.inl ⟨h2, (subset_resolvent_of_tautology hR hRnt).1 h1⟩)
    · by_cases h2 : IsTautology C₂
      · exact Or.inl ⟨h1, (subset_resolvent_of_tautology hR hRnt).2 h2⟩
      · exact Or.inr (Or.inr ⟨h1, h2, hR⟩)
  rcases transform_refutation (G := F) π IsTautology id (fun _ ↦ Finset.Subset.rfl)
    not_isTautology_empty (fun C hC _ ↦ ⟨hC, hNT C hC⟩) hres_ok 0 with ⟨π', hs, hw, hnt, _, _⟩
  exact ⟨π', hs, hw, hnt⟩

private theorem restrict_refutation_fat [DecidableEq α] {F : CNFFormula α}
    (π : Refutation F) (x : α) (b : Bool) (t : ℕ) :
    ∃ π' : Refutation (restrictCNF F x b),
      (∀ D ∈ π'.steps, ¬ IsTautology D) ∧
      (π'.steps.toFinset.filter (fun D ↦ t < D.card)).card ≤
        (π.steps.toFinset.filter (fun C ↦ t < C.card ∧ (⟨x, b⟩ : Literal α) ∉ C)).card := by
  classical
  let skip : Clause α → Prop := fun C ↦ IsTautology C ∨ (⟨x, b⟩ : Literal α) ∈ C
  have hres_ok : ∀ {C₁ C₂ R : Clause α} {v : α}, IsResolvent C₁ C₂ v R → ¬ skip R →
      ¬ IsTautology (R.erase ⟨x, !b⟩) ∧
      ((¬ skip C₁ ∧ C₁.erase ⟨x, !b⟩ ⊆ R.erase ⟨x, !b⟩) ∨
        (¬ skip C₂ ∧ C₂.erase ⟨x, !b⟩ ⊆ R.erase ⟨x, !b⟩) ∨
        (¬ skip C₁ ∧ ¬ skip C₂ ∧
          IsResolvent (C₁.erase ⟨x, !b⟩) (C₂.erase ⟨x, !b⟩) v (R.erase ⟨x, !b⟩))) := by
    intro C₁ C₂ R v hres hRsk
    have hRnt : ¬ IsTautology R := fun h ↦ hRsk (Or.inl h)
    have hRxb : (⟨x, b⟩ : Literal α) ∉ R := fun h ↦ hRsk (Or.inr h)
    refine ⟨fun hT ↦ by
      rcases (isTautology_iff _).mp hT with ⟨y, hy1, hy2⟩
      exact hRnt ((isTautology_iff _).mpr
        ⟨y, Finset.mem_of_mem_erase hy1, Finset.mem_of_mem_erase hy2⟩), ?_⟩
    by_cases h1t : IsTautology C₁
    · have hsub := (subset_resolvent_of_tautology hres hRnt).1 h1t
      by_cases h2t : IsTautology C₂
      · exfalso; rcases (isTautology_iff _).mp h2t with ⟨y, hy1, hy2⟩
        exact hRnt ((isTautology_iff _).mpr ⟨y, hsub hy1, hsub hy2⟩)
      · exact Or.inr (Or.inl ⟨fun h ↦ h.elim h2t (fun hm ↦ hRxb (hsub hm)),
          Finset.erase_subset_erase _ hsub⟩)
    · by_cases h2t : IsTautology C₂
      · have hsub := (subset_resolvent_of_tautology hres hRnt).2 h2t
        exact Or.inl ⟨fun h ↦ h.elim h1t (fun hm ↦ hRxb (hsub hm)),
          Finset.erase_subset_erase _ hsub⟩
      · rw [isResolvent_iff] at hres; rcases hres with ⟨h1v, h2v, rfl⟩
        rw [resolvent_apply] at hRxb ⊢
        by_cases hvx : v = x
        · subst hvx; cases b
          · refine Or.inl ⟨fun h ↦ h.elim h1t
              (fun hm ↦ h1t ((isTautology_iff _).mpr ⟨v, h1v, hm⟩)), fun l hl ↦ ?_⟩
            rw [Bool.not_false] at hl ⊢
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hl).1, Finset.mem_union_left _ hl⟩
          · refine Or.inr (Or.inl ⟨fun h ↦ h.elim h2t
              (fun hm ↦ h2t ((isTautology_iff _).mpr ⟨v, hm, h2v⟩)), fun l hl ↦ ?_⟩)
            rw [Bool.not_true] at hl ⊢
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hl).1, Finset.mem_union_right _ hl⟩
        · have h1xb : (⟨x, b⟩ : Literal α) ∉ C₁ := fun hm ↦ hRxb (Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨fun h ↦ hvx (congrArg Literal.var h).symm, hm⟩))
          have h2xb : (⟨x, b⟩ : Literal α) ∉ C₂ := fun hm ↦ hRxb (Finset.mem_union_right _
            (Finset.mem_erase.mpr ⟨fun h ↦ hvx (congrArg Literal.var h).symm, hm⟩))
          refine Or.inr (Or.inr ⟨fun h ↦ h.elim h1t h1xb, fun h ↦ h.elim h2t h2xb,
            (isResolvent_iff _ _ _ _).mpr
              ⟨Finset.mem_erase.mpr ⟨fun h ↦ hvx (congrArg Literal.var h), h1v⟩,
               Finset.mem_erase.mpr ⟨fun h ↦ hvx (congrArg Literal.var h), h2v⟩, ?_⟩⟩)
          rw [resolvent_apply]; ext l; simp only [Finset.mem_erase, Finset.mem_union]; tauto
  rcases transform_refutation π skip (fun C ↦ C.erase ⟨x, !b⟩) (fun C ↦ Finset.erase_subset _ C)
    (by simp [skip])
    (fun C hC hsk ↦ ⟨mem_restrictCNF.mpr ⟨C, hC, fun hm ↦ hsk (Or.inr hm), rfl⟩, fun hT ↦ by
      rcases (isTautology_iff _).mp hT with ⟨y, hy1, hy2⟩
      exact hsk (Or.inl ((isTautology_iff _).mpr
        ⟨y, Finset.mem_of_mem_erase hy1, Finset.mem_of_mem_erase hy2⟩))⟩) hres_ok t
    with ⟨π', _, _, hnt, _, hfat⟩
  refine ⟨π', hnt, hfat.trans (Finset.card_le_card fun C hC ↦ ?_)⟩
  rcases Finset.mem_filter.mp hC with ⟨hm, ht, hsk⟩
  exact Finset.mem_filter.mpr ⟨hm, ht, fun hxb ↦ hsk (Or.inr hxb)⟩

private theorem restrict_refutation_to_vars [DecidableEq α] {F : CNFFormula α} {V : Finset α}
    (hFV : ∀ C ∈ F, clauseVars C ⊆ V) (π : Refutation F) (t : ℕ) :
    ∃ π' : Refutation F,
      (∀ D ∈ π'.steps, ¬ IsTautology D) ∧ (∀ D ∈ π'.steps, clauseVars D ⊆ V) ∧
      (π'.steps.toFinset.filter (fun D ↦ t < D.card)).card ≤
        (π.steps.toFinset.filter (fun C ↦ t < C.card)).card := by
  classical
  let keepV : Clause α → Clause α := fun C ↦ C.filter (fun l ↦ l.var ∈ V)
  have hkeepV_mono : ∀ {A B : Clause α}, A ⊆ B → keepV A ⊆ keepV B := fun h l hl ↦
    Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp hl).1, (Finset.mem_filter.mp hl).2⟩
  have hres_ok : ∀ {C₁ C₂ R : Clause α} {v : α}, IsResolvent C₁ C₂ v R → ¬ IsTautology R →
      ¬ IsTautology (keepV R) ∧
      ((¬ IsTautology C₁ ∧ keepV C₁ ⊆ keepV R) ∨ (¬ IsTautology C₂ ∧ keepV C₂ ⊆ keepV R) ∨
        (¬ IsTautology C₁ ∧ ¬ IsTautology C₂ ∧
          IsResolvent (keepV C₁) (keepV C₂) v (keepV R))) := by
    intro C₁ C₂ R v hres hRnt
    refine ⟨fun hT ↦ by
      rcases (isTautology_iff _).mp hT with ⟨y, hy1, hy2⟩
      exact hRnt ((isTautology_iff _).mpr
        ⟨y, (Finset.mem_filter.mp hy1).1, (Finset.mem_filter.mp hy2).1⟩), ?_⟩
    by_cases h1t : IsTautology C₁
    · have hsub := (subset_resolvent_of_tautology hres hRnt).1 h1t
      by_cases h2t : IsTautology C₂
      · exfalso; rcases (isTautology_iff _).mp h2t with ⟨y, hy1, hy2⟩
        exact hRnt ((isTautology_iff _).mpr ⟨y, hsub hy1, hsub hy2⟩)
      · exact Or.inr (Or.inl ⟨h2t, hkeepV_mono hsub⟩)
    · by_cases h2t : IsTautology C₂
      · exact Or.inl ⟨h1t, hkeepV_mono ((subset_resolvent_of_tautology hres hRnt).2 h2t)⟩
      · rw [isResolvent_iff] at hres; rcases hres with ⟨h1v, h2v, rfl⟩
        rw [resolvent_apply]
        by_cases hvV : v ∈ V
        · refine Or.inr (Or.inr ⟨h1t, h2t, (isResolvent_iff _ _ _ _).mpr
            ⟨Finset.mem_filter.mpr ⟨h1v, hvV⟩, Finset.mem_filter.mpr ⟨h2v, hvV⟩, ?_⟩⟩)
          rw [resolvent_apply]; ext l
          simp only [keepV, Finset.mem_filter, Finset.mem_union, Finset.mem_erase]; tauto
        · refine Or.inl ⟨h1t, fun l hl ↦ ?_⟩
          rcases Finset.mem_filter.mp hl with ⟨hl1, hlv⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨fun h ↦ hvV ?_, hl1⟩), hlv⟩
          have heqv := congrArg Literal.var h; simp only at heqv; exact heqv ▸ hlv
  rcases transform_refutation (G := F) π IsTautology keepV (fun C ↦ Finset.filter_subset _ C)
    not_isTautology_empty (fun C hC hnt ↦ by
      have heq : keepV C = C := by
        ext l; simp only [keepV, Finset.mem_filter, and_iff_left_iff_imp]
        exact fun hl ↦ hFV C hC (mem_clauseVars.mpr ⟨l, hl, rfl⟩)
      rw [heq]; exact ⟨hC, hnt⟩) hres_ok t with ⟨π', _, _, hnt, hdom, hfat⟩
  refine ⟨π', hnt, fun D hD v hv ↦ ?_, hfat.trans (Finset.card_le_card fun C hC ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hC).1, (Finset.mem_filter.mp hC).2.1⟩)⟩
  rcases hdom D hD with ⟨C, _, hDsub⟩; rcases mem_clauseVars.mp hv with ⟨l, hl, rfl⟩
  exact (Finset.mem_filter.mp (hDsub hl)).2

/-- Inductive Ben-Sasson–Wigderson size–width lemma: if `F` is a tautology-free CNF formula
supported on `V` (`V.card = n ≥ 1`) with `maxClauseWidth F ≤ k` and `π` is a tautology-free
refutation of `F` with `|{C ∈ π | k + b < |C|}| * (1 - b / (2n))^d < 1`, then `F` admits a
refutation of width at most `k + b + d`. -/
theorem width_le_of_fatClauses_lt [DecidableEq α] :
    ∀ (m : ℕ) (n d k b : ℕ) (V : Finset α) (F : CNFFormula α),
      n + d = m → V.card = n → 1 ≤ n →
      (∀ C ∈ F, clauseVars C ⊆ V) → (∀ C ∈ F, ¬ IsTautology C) → maxClauseWidth F ≤ k →
      ∀ (π : Refutation F), (∀ C ∈ π.steps, ¬ IsTautology C) →
        ((π.steps.toFinset.filter (fun C ↦ k + b < C.card)).card : ℝ) *
            (1 - (b : ℝ) / (2 * (n : ℝ))) ^ d < 1 →
        ∃ π' : Refutation F, π'.width ≤ k + b + d := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n d k b V F hnd hVcard hn1 hFV hNT hmax π _ hfat
    rcases restrict_refutation_to_vars hFV π (k + b) with ⟨π₁, hπ₁NT, hπ₁V, hπ₁fat⟩
    let S := π₁.steps.toFinset.filter (fun C ↦ k + b < C.card)
    by_cases hSempty : S = ∅
    · refine ⟨π₁, (Derivation.width_le_iff π₁.toDerivation).mpr fun C hC ↦ ?_⟩
      by_contra hgt; push Not at hgt
      have : C ∈ S := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hC, by omega⟩
      simp [hSempty] at this
    · rcases Finset.nonempty_iff_ne_empty.mpr hSempty with ⟨C₀, hC₀S⟩
      have hC₀_lt : k + b < C₀.card := (Finset.mem_filter.mp hC₀S).2
      have hC₀_mem : C₀ ∈ π₁.steps := List.mem_toFinset.mp (Finset.mem_filter.mp hC₀S).1
      have hC₀_le_n : C₀.card ≤ n := by
        rw [card_eq_card_clauseVars_of_not_isTautology (hπ₁NT C₀ hC₀_mem), ← hVcard]
        exact Finset.card_le_card (hπ₁V C₀ hC₀_mem)
      have hb_lt_n : b < n := by omega
      have hfac_pos : (0 : ℝ) < 1 - (b : ℝ) / (2 * (n : ℝ)) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hbn : (b : ℝ) < (n : ℝ) := by exact_mod_cast hb_lt_n
        have : (b : ℝ) / (2 * (n : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
        linarith
      have hS_bound : (S.card : ℝ) * (1 - (b : ℝ) / (2 * (n : ℝ))) ^ d < 1 :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hπ₁fat)
          (pow_nonneg hfac_pos.le d)).trans_lt hfat
      have hSc : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨C₀, hC₀S⟩
      have hb1 : 1 ≤ b := by
        by_contra hb0; have : b = 0 := by omega
        subst this
        have h1 : (S.card : ℝ) < 1 := by simpa using hS_bound
        linarith
      have hd1 : 1 ≤ d := by
        by_contra hd0; have : d = 0 := by omega
        subst this
        have h1 : (S.card : ℝ) < 1 := by simpa using hS_bound
        linarith
      let L : Finset (Literal α) :=
        V.biUnion (fun v ↦ ({⟨v, true⟩, ⟨v, false⟩} : Finset (Literal α)))
      have hLcard : L.card = 2 * n := by
        rw [Finset.card_biUnion]
        · rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.card_pair (by simp)), Finset.sum_const,
            smul_eq_mul, hVcard, mul_comm]
        · intro v₁ _ v₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]; intro l hl₁ hl₂
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl₁ hl₂
          rcases hl₁ with rfl | rfl <;> rcases hl₂ with h | h <;>
            exact hne (congrArg Literal.var h)
      have hsum_ge : b * S.card ≤ ∑ l ∈ L, (S.filter (fun C ↦ l ∈ C)).card := by
        have hsum_eq : ∑ l ∈ L, (S.filter (fun C ↦ l ∈ C)).card = ∑ C ∈ S, C.card := by
          calc ∑ l ∈ L, (S.filter (fun C ↦ l ∈ C)).card
              = ∑ l ∈ L, ∑ C ∈ S, if l ∈ C then 1 else 0 :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
            _ = ∑ C ∈ S, ∑ l ∈ L, if l ∈ C then 1 else 0 := Finset.sum_comm
            _ = ∑ C ∈ S, (L.filter (fun l ↦ l ∈ C)).card :=
                Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
            _ = ∑ C ∈ S, C.card := Finset.sum_congr rfl fun C hC ↦ by
                congr 1; ext l; simp only [Finset.mem_filter, and_iff_right_iff_imp]; intro hl
                refine Finset.mem_biUnion.mpr ⟨l.var, hπ₁V C
                  (List.mem_toFinset.mp (Finset.mem_filter.mp hC).1)
                  (mem_clauseVars.mpr ⟨l, hl, rfl⟩), ?_⟩
                rcases l with ⟨_, _ | _⟩ <;> simp
        rw [hsum_eq, show b * S.card = ∑ _C ∈ S, b by rw [Finset.sum_const, smul_eq_mul, mul_comm]]
        exact Finset.sum_le_sum fun C hC ↦ by have := (Finset.mem_filter.mp hC).2; omega
      have hex_lit : ∃ l ∈ L, b * S.card ≤ (2 * n) * (S.filter (fun C ↦ l ∈ C)).card := by
        by_contra hlt; push Not at hlt
        have hsum_lt := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) hlt
        rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hLcard] at hsum_lt
        have := Nat.mul_le_mul_left (2 * n) hsum_ge; omega
      rcases hex_lit with ⟨⟨x, pol⟩, hxl, hcount⟩
      have hxV : x ∈ V := by
        rcases Finset.mem_biUnion.mp hxl with ⟨v, hv, hm⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · have heqv := congrArg Literal.var h; simp only at heqv; exact heqv ▸ hv
        · have heqv := congrArg Literal.var h; simp only at heqv; exact heqv ▸ hv
      rcases restrict_refutation_fat π₁ x pol (k + b) with ⟨π_pol, hπ_pol_NT, hπ_pol_fat⟩
      rcases restrict_refutation_fat π₁ x (!pol) (k + b) with ⟨π_npol, hπ_npol_NT, hπ_npol_fat⟩
      have hS_split : (S.filter (fun C ↦ (⟨x, pol⟩ : Literal α) ∉ C)).card +
          (S.filter (fun C ↦ (⟨x, pol⟩ : Literal α) ∈ C)).card = S.card := by
        have := Finset.card_filter_add_card_filter_not (s := S)
          (p := fun C ↦ (⟨x, pol⟩ : Literal α) ∈ C); omega
      have hfat_pol_le :
          ((π_pol.steps.toFinset.filter (fun D ↦ k + b < D.card)).card : ℝ) ≤
            (S.card : ℝ) * (1 - (b : ℝ) / (2 * (n : ℝ))) := by
        have h1 : (π_pol.steps.toFinset.filter (fun D ↦ k + b < D.card)).card ≤
            (S.filter (fun C ↦ (⟨x, pol⟩ : Literal α) ∉ C)).card :=
          hπ_pol_fat.trans (le_of_eq (by
            congr 1; ext C; simp only [S, Finset.mem_filter, and_assoc]))
        have h1R : ((π_pol.steps.toFinset.filter (fun D ↦ k + b < D.card)).card : ℝ) ≤
            ((S.filter (fun C ↦ (⟨x, pol⟩ : Literal α) ∉ C)).card : ℝ) := by
          exact_mod_cast h1
        have hsplitR : ((S.filter (fun C ↦ (⟨x, pol⟩ : Literal α) ∉ C)).card : ℝ) +
            ((S.filter (fun C ↦ (⟨x, pol⟩ : Literal α) ∈ C)).card : ℝ) = (S.card : ℝ) := by
          exact_mod_cast hS_split
        have hcountR : (b : ℝ) * (S.card : ℝ) ≤
            (2 * (n : ℝ)) * ((S.filter (fun C ↦ (⟨x, pol⟩ : Literal α) ∈ C)).card : ℝ) := by
          exact_mod_cast hcount
        have : (b : ℝ) / (2 * (n : ℝ)) * (S.card : ℝ) ≤
            ((S.filter (fun C ↦ (⟨x, pol⟩ : Literal α) ∈ C)).card : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
        linarith
      have hn1_pos : 1 ≤ n - 1 := by omega
      have hp1 : (0 : ℝ) < 2 * ((n - 1 : ℕ) : ℝ) := by
        have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn1_pos
        linarith
      have hmono_fac : 1 - (b : ℝ) / (2 * ((n - 1 : ℕ) : ℝ)) ≤
          1 - (b : ℝ) / (2 * (n : ℝ)) := by
        have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        have := div_le_div_of_nonneg_left (Nat.cast_nonneg b) hp1
          (by linarith : 2 * _ ≤ 2 * (n : ℝ))
        linarith
      have hfac_n1_nonneg : (0 : ℝ) ≤ 1 - (b : ℝ) / (2 * ((n - 1 : ℕ) : ℝ)) := by
        have hbn1 : (b : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : b ≤ n - 1)
        have : (b : ℝ) / (2 * ((n - 1 : ℕ) : ℝ)) ≤ 1 := by rw [div_le_one hp1]; linarith
        linarith
      have hV_er_card : (V.erase x).card = n - 1 := by rw [Finset.card_erase_of_mem hxV, hVcard]
      have hfat_pol_ih :
          ((π_pol.steps.toFinset.filter (fun D ↦ k + b < D.card)).card : ℝ) *
            (1 - (b : ℝ) / (2 * ((n - 1 : ℕ) : ℝ))) ^ (d - 1) < 1 := by
        calc _ ≤ ((S.card : ℝ) * (1 - (b : ℝ) / (2 * (n : ℝ)))) *
                (1 - (b : ℝ) / (2 * (n : ℝ))) ^ (d - 1) :=
              mul_le_mul hfat_pol_le (pow_le_pow_left₀ hfac_n1_nonneg hmono_fac (d - 1))
                (pow_nonneg hfac_n1_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hfac_pos.le)
          _ = (S.card : ℝ) * (1 - (b : ℝ) / (2 * (n : ℝ))) ^ d := by
              rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hd1]
          _ < 1 := hS_bound
      rcases ih ((n - 1) + (d - 1)) (by omega) (n - 1) (d - 1) k b (V.erase x)
          (restrictCNF F x pol) rfl hV_er_card hn1_pos
          (clauseVars_restrictCNF_subset hFV x pol) (not_isTautology_restrictCNF hNT x pol)
          ((maxClauseWidth_restrictCNF_le F x pol).trans hmax)
          π_pol hπ_pol_NT hfat_pol_ih with ⟨π₁', hπ₁'_w⟩
      have hfat_npol_le :
          ((π_npol.steps.toFinset.filter (fun D ↦ k + b < D.card)).card : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast hπ_npol_fat.trans (Finset.card_le_card fun C hC ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hC).1, (Finset.mem_filter.mp hC).2.1⟩)
      have hfat_npol_ih :
          ((π_npol.steps.toFinset.filter (fun D ↦ k + b < D.card)).card : ℝ) *
            (1 - (b : ℝ) / (2 * ((n - 1 : ℕ) : ℝ))) ^ d < 1 :=
        (mul_le_mul hfat_npol_le (pow_le_pow_left₀ hfac_n1_nonneg hmono_fac d)
          (pow_nonneg hfac_n1_nonneg _) (Nat.cast_nonneg _)).trans_lt hS_bound
      rcases ih ((n - 1) + d) (by omega) (n - 1) d k b (V.erase x)
          (restrictCNF F x (!pol)) rfl hV_er_card hn1_pos
          (clauseVars_restrictCNF_subset hFV x (!pol)) (not_isTautology_restrictCNF hNT x (!pol))
          ((maxClauseWidth_restrictCNF_le F x (!pol)).trans hmax)
          π_npol hπ_npol_NT hfat_npol_ih with ⟨π₀', hπ₀'_w⟩
      exact combine_restrict_refutations (by omega) π₁' (by omega) π₀' hπ₀'_w

/-- The Ben-Sasson–Wigderson size–width theorem (2001): for any tautology-free unsatisfiable CNF
formula `F` over a nonempty finite variable type `α`,
$$\exp\!\left(\frac{\max(w(F \vdash \bot) - w(F) - 2,\, 0)^2}{18\,|\alpha|}\right)
  \le S(F \vdash \bot).$$ -/
theorem benSasson_wigderson_size_width [Fintype α] [DecidableEq α]
    (hcard : 1 ≤ Fintype.card α) {F : CNFFormula α}
    (hNT : ∀ C ∈ F, ¬ IsTautology C) (hRef : Nonempty (Refutation F)) :
    Real.exp ((max ((minRefutationWidth F : ℝ) - (maxClauseWidth F : ℝ) - 2) 0) ^ 2 /
      (18 * (Fintype.card α : ℝ))) ≤ (minRefutationSize F : ℝ) := by
  let N := Fintype.card α; let S := minRefutationSize F
  let k := maxClauseWidth F; let W := minRefutationWidth F
  have hS1 : 1 ≤ S := one_le_minRefutationSize hRef
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hcard
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS1
  rcases exists_refutation_size_eq hRef with ⟨π₀, hπ₀_size⟩
  rcases exists_tautologyFree_refutation hNT π₀ with ⟨π, hπ_size, _, hπNT⟩
  by_cases hSeq1 : S = 1
  · have hlen1 : π.steps.length = 1 := by
      have := List.length_pos_of_mem π.empty_mem
      have : π.steps.length ≤ 1 := by
        rw [← Derivation.size_eq_length]; exact (hπ_size.trans (hπ₀_size.trans hSeq1).le)
      omega
    have hπw0 : π.width = 0 := (Nat.le_zero.mp ((Derivation.width_le_iff _).mpr fun C hC ↦ by
      rcases List.getElem_of_mem hC with ⟨i, hi, rfl⟩
      rcases List.getElem_of_mem π.empty_mem with ⟨j, hj, hj_eq⟩
      have : i = j := by omega
      subst this; simp [hj_eq]))
    have hW0 : W = 0 := Nat.eq_zero_of_le_zero (hπw0 ▸ minRefutationWidth_le π)
    have hmax0 : max ((W : ℝ) - (k : ℝ) - 2) 0 = 0 := by
      rw [hW0]; exact max_eq_right (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])
    change Real.exp ((max ((W : ℝ) - (k : ℝ) - 2) 0) ^ 2 / (18 * (N : ℝ))) ≤ (S : ℝ)
    rw [hmax0, hSeq1]; simp
  · have hlog_pos : 0 < Real.log (S : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 2 ≤ S))
    let L : ℝ := Real.sqrt (2 * (N : ℝ) * Real.log (S : ℝ))
    have hL_pos : 0 < L := Real.sqrt_pos.mpr (by positivity)
    have hL_sq : L ^ 2 = 2 * (N : ℝ) * Real.log (S : ℝ) := Real.sq_sqrt (by positivity)
    let b : ℕ := Nat.ceil L; let d : ℕ := Nat.floor (2 * L) + 1
    have hb_ge : L ≤ (b : ℝ) := Nat.le_ceil L
    have hb_lt : (b : ℝ) < L + 1 := Nat.ceil_lt_add_one hL_pos.le
    have hd_gt : 2 * L < (d : ℝ) := by
      have := Nat.lt_floor_add_one (2 * L); push_cast [d]; linarith
    have hd_le : (d : ℝ) ≤ 2 * L + 1 := by
      have := Nat.floor_le (show 0 ≤ 2 * L by positivity); push_cast [d]; linarith
    have hW_le : W ≤ k + b + d := by
      by_cases hbN : N ≤ b
      · have hπw : π.width ≤ N := (Derivation.width_le_iff π.toDerivation).mpr fun C hC ↦ by
          rw [card_eq_card_clauseVars_of_not_isTautology (hπNT C hC)]
          exact (clauseVars C).card_le_univ
        exact (minRefutationWidth_le π).trans (by omega)
      · have hfac_nonneg : (0 : ℝ) ≤ 1 - (b : ℝ) / (2 * (N : ℝ)) := by
          have : (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : b ≤ N)
          have : (b : ℝ) / (2 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          linarith
        have hbd_gt : Real.log (S : ℝ) < (b : ℝ) * (d : ℝ) / (2 * (N : ℝ)) := by
          rw [lt_div_iff₀ (by positivity)]; nlinarith [hL_sq]
        have hpow_le : (1 - (b : ℝ) / (2 * (N : ℝ))) ^ d ≤
            Real.exp (-((b : ℝ) * (d : ℝ) / (2 * (N : ℝ)))) := by
          have h1 : 1 - (b : ℝ) / (2 * (N : ℝ)) ≤ Real.exp (-((b : ℝ) / (2 * (N : ℝ)))) := by
            have := Real.add_one_le_exp (-((b : ℝ) / (2 * (N : ℝ)))); linarith
          calc _ ≤ (Real.exp (-((b : ℝ) / (2 * (N : ℝ))))) ^ d :=
                pow_le_pow_left₀ hfac_nonneg h1 d
            _ = Real.exp ((d : ℝ) * -((b : ℝ) / (2 * (N : ℝ)))) := (Real.exp_nat_mul _ d).symm
            _ = Real.exp (-((b : ℝ) * (d : ℝ) / (2 * (N : ℝ)))) := by congr 1; ring
        have hfat_card_le :
            ((π.steps.toFinset.filter (fun C ↦ k + b < C.card)).card : ℝ) ≤ (S : ℝ) := by
          have h1 := (Finset.card_filter_le π.steps.toFinset
            (fun C : Clause α ↦ k + b < C.card)).trans (List.toFinset_card_le π.steps)
          have h2 : π.steps.length ≤ S := by
            rw [← Derivation.size_eq_length]; exact hπ_size.trans hπ₀_size.le
          exact_mod_cast h1.trans h2
        have hfat_lt :
            ((π.steps.toFinset.filter (fun C ↦ k + b < C.card)).card : ℝ) *
              (1 - (b : ℝ) / (2 * (N : ℝ))) ^ d < 1 := by
          calc _ ≤ (S : ℝ) * Real.exp (-((b : ℝ) * (d : ℝ) / (2 * (N : ℝ)))) :=
                mul_le_mul hfat_card_le hpow_le (pow_nonneg hfac_nonneg d) hSpos.le
            _ < (S : ℝ) * Real.exp (-Real.log (S : ℝ)) :=
                mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hSpos
            _ = 1 := by rw [Real.exp_neg, Real.exp_log hSpos, mul_inv_cancel₀ hSpos.ne']
        rcases width_le_of_fatClauses_lt (N + d) N d k b Finset.univ F rfl
            Finset.card_univ hcard (fun _ _ _ _ ↦ Finset.mem_univ _) hNT le_rfl
            π hπNT hfat_lt with ⟨π', hπ'w⟩
        exact (minRefutationWidth_le π').trans hπ'w
    have hdiff_le : max ((W : ℝ) - (k : ℝ) - 2) 0 ≤ 3 * L := by
      have hWR : (W : ℝ) ≤ (k : ℝ) + (b : ℝ) + (d : ℝ) := by exact_mod_cast hW_le
      exact max_le (by linarith) (by positivity)
    have hexp_arg :
        (max ((W : ℝ) - (k : ℝ) - 2) 0) ^ 2 / (18 * (N : ℝ)) ≤ Real.log (S : ℝ) := by
      have : 0 ≤ max ((W : ℝ) - (k : ℝ) - 2) 0 := le_max_right _ _
      rw [div_le_iff₀ (by positivity)]; nlinarith [hL_sq]
    exact (Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_log hSpos)

end SizeWidth

/-! ### Non-Degenerate Benchmarks -/

section Benchmarks

variable {α : Type u}

private def refutationOfMemEmpty [DecidableEq α] {F : CNFFormula α}
    (h : (∅ : Clause α) ∈ F) : Refutation F where
  steps := [∅]; valid _ := Or.inl (by simp [h]); empty_mem := by simp

private def Derivation.append [DecidableEq α] {F : CNFFormula α}
    (π₁ π₂ : Derivation F) : Derivation F where
  steps := π₁.steps ++ π₂.steps
  valid i := by
    by_cases hi : i.1 < π₁.steps.length
    · rw [show (π₁.steps ++ π₂.steps)[i] = π₁.steps[i.1]'hi from List.getElem_append_left hi]
      rcases π₁.valid ⟨i.1, hi⟩ with h | ⟨j, k, v, hj, hk, hres⟩
      · exact Or.inl h
      · refine Or.inr ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 (by simp)⟩,
          ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩, v, hj, hk, ?_⟩
        simpa [List.getElem_append_left j.2, List.getElem_append_left k.2] using hres
    · have hlen : i.1 < π₁.steps.length + π₂.steps.length := by simpa using i.2
      have hi' : i.1 - π₁.steps.length < π₂.steps.length := by omega
      rw [show (π₁.steps ++ π₂.steps)[i] = π₂.steps[i.1 - π₁.steps.length]'hi' from
        List.getElem_append_right (Nat.not_lt.mp hi)]
      rcases π₂.valid ⟨i.1 - π₁.steps.length, hi'⟩ with h | ⟨j, k, v, hj, hk, hres⟩
      · exact Or.inl h
      · have hj' : π₁.steps.length + j.1 < (π₁.steps ++ π₂.steps).length := by
          rw [List.length_append]; exact Nat.add_lt_add_left j.2 _
        have hk' : π₁.steps.length + k.1 < (π₁.steps ++ π₂.steps).length := by
          rw [List.length_append]; exact Nat.add_lt_add_left k.2 _
        refine Or.inr ⟨⟨π₁.steps.length + j.1, hj'⟩, ⟨π₁.steps.length + k.1, hk'⟩, v,
          by dsimp only at hj ⊢; omega,
          by dsimp only at hk ⊢; omega, ?_⟩
        simpa [List.getElem_append_right (Nat.le_add_right _ _)] using hres

/-- The complete CNF formula on `Fin k` (all `2^k` full-width clauses over `Fin k`). -/
def completeCNF (k : ℕ) : CNFFormula (Fin k) :=
  Finset.univ.image fun (σ : Fin k → Bool) ↦
    Finset.univ.image fun (i : Fin k) ↦ (⟨i, !σ i⟩ : Literal (Fin k))

/-- Definitional unfolding of `PropositionalResolution.completeCNF`. -/
theorem completeCNF_def (k : ℕ) :
    completeCNF k =
      Finset.univ.image fun (σ : Fin k → Bool) ↦
        Finset.univ.image fun (i : Fin k) ↦ (⟨i, !σ i⟩ : Literal (Fin k)) := by rfl

/-- Every clause in `completeCNF k` is non-tautological. -/
theorem completeCNF_not_isTautology (k : ℕ) : ∀ C ∈ completeCNF k, ¬ IsTautology C := by
  intro C hC hT
  rcases (isTautology_iff C).mp hT with ⟨v, hv1, hv2⟩
  rcases Finset.mem_image.mp hC with ⟨σ, _, rfl⟩
  rcases Finset.mem_image.mp hv1 with ⟨i₁, _, hi₁⟩
  rcases Finset.mem_image.mp hv2 with ⟨i₂, _, hi₂⟩
  have h1 : i₁ = v := congrArg Literal.var hi₁
  have h2 : i₂ = v := congrArg Literal.var hi₂
  have p1 : (!σ i₁ : Bool) = true := congrArg Literal.polarity hi₁
  have p2 : (!σ i₂ : Bool) = false := congrArg Literal.polarity hi₂
  subst h1; subst h2; exact Bool.noConfusion (p1.symm.trans p2)

/-- `completeCNF k` is unsatisfiable for every `k : ℕ`. -/
theorem completeCNF_unsat (k : ℕ) : ¬ IsSatisfiable (completeCNF k) := by
  intro hsat
  rcases (isSatisfiable_iff _).mp hsat with ⟨σ, hσ⟩
  let Cσ : Clause (Fin k) := Finset.univ.image fun i : Fin k ↦ (⟨i, !σ i⟩ : Literal (Fin k))
  rcases (evalClause_eq_true_iff Cσ σ).mp
      ((satisfies_iff _ _).mp hσ Cσ (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩)) with
    ⟨l, hl, hval⟩
  rcases Finset.mem_image.mp hl with ⟨i, _, rfl⟩
  cases h : σ i <;> simp [Literal.eval_apply, h] at hval

private def liftFinDeriv {k : ℕ} {F : CNFFormula (Fin k)} (π : Derivation F) (pol : Bool)
    {G : CNFFormula (Fin (k + 1))}
    (hmap : ∀ C ∈ F,
      insert (⟨Fin.last k, pol⟩ : Literal (Fin (k + 1)))
        (C.image (fun l ↦ ⟨l.var.castSucc, l.polarity⟩)) ∈ G) :
    Derivation G where
  steps := π.steps.map fun C ↦
    insert (⟨Fin.last k, pol⟩ : Literal (Fin (k + 1)))
      (C.image (fun l ↦ ⟨l.var.castSucc, l.polarity⟩))
  valid i := by
    let g : Clause (Fin k) → Clause (Fin (k + 1)) := fun C ↦
      insert (⟨Fin.last k, pol⟩ : Literal (Fin (k + 1)))
        (C.image (fun l ↦ ⟨l.var.castSucc, l.polarity⟩))
    have hi : i.1 < π.steps.length := by simpa using i.2
    change (π.steps.map g)[i.1]'i.2 ∈ G ∨ _
    rw [List.getElem_map]
    rcases π.valid ⟨i.1, hi⟩ with hmem | ⟨j, k', v, hj, hk', hres⟩
    · exact Or.inl (hmap _ hmem)
    · refine Or.inr ⟨⟨j.1, by rw [List.length_map]; exact j.2⟩,
        ⟨k'.1, by rw [List.length_map]; exact k'.2⟩, v.castSucc, hj, hk', ?_⟩
      rw [isResolvent_iff] at hres; rcases hres with ⟨hjv, hkv, hReq⟩
      change IsResolvent ((π.steps.map g)[j.1]'_) ((π.steps.map g)[k'.1]'_) v.castSucc
        ((π.steps.map g)[i.1]'i.2)
      rw [List.getElem_map, List.getElem_map, List.getElem_map, isResolvent_iff]
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨v, true⟩, hjv, rfl⟩),
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨v, false⟩, hkv, rfl⟩), ?_⟩
      have hReq' : π.steps[i.1]'hi = resolvent (π.steps[j.1]'j.2) (π.steps[k'.1]'k'.2) v := hReq
      rw [hReq', resolvent_apply, resolvent_apply]; ext l
      simp only [g, Finset.mem_insert, Finset.mem_image, Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨m, (⟨hm1, hm2⟩ | ⟨hm1, hm2⟩), rfl⟩)
        · exact Or.inl ⟨fun h ↦ Fin.castSucc_ne_last v (congrArg Literal.var h).symm, Or.inl rfl⟩
        · refine Or.inl ⟨fun h ↦ hm1 ?_, Or.inr ⟨m, hm2, rfl⟩⟩
          cases m; simp only [Literal.mk.injEq, Fin.castSucc_inj] at h ⊢; exact h
        · refine Or.inr ⟨fun h ↦ hm1 ?_, Or.inr ⟨m, hm2, rfl⟩⟩
          cases m; simp only [Literal.mk.injEq, Fin.castSucc_inj] at h ⊢; exact h
      · rintro (⟨hlne, rfl | ⟨m, hm, rfl⟩⟩ | ⟨hlne, rfl | ⟨m, hm, rfl⟩⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨m, Or.inl ⟨fun h ↦ hlne (h ▸ rfl), hm⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨m, Or.inr ⟨fun h ↦ hlne (h ▸ rfl), hm⟩, rfl⟩

/-- Explicit Resolution refutation of `completeCNF k` of width `k` and size `2 ^ (k + 1) - 1`. -/
theorem completeCNF_refutation (k : ℕ) :
    ∃ π : Refutation (completeCNF k), π.width = k ∧ π.size = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero =>
    have hempty : (∅ : Clause (Fin 0)) ∈ completeCNF 0 :=
      Finset.mem_image.mpr ⟨Fin.elim0, Finset.mem_univ _, by ext l; exact Fin.elim0 l.var⟩
    exact ⟨refutationOfMemEmpty hempty, by simp [Derivation.width_apply, refutationOfMemEmpty],
      by simp [refutationOfMemEmpty]⟩
  | succ k ih =>
    rcases ih with ⟨π, hπw, hπs⟩
    let f : Literal (Fin k) → Literal (Fin (k + 1)) := fun l ↦ ⟨l.var.castSucc, l.polarity⟩
    have hmap : ∀ (pol : Bool) (C : Clause (Fin k)), C ∈ completeCNF k →
        insert (⟨Fin.last k, pol⟩ : Literal (Fin (k + 1))) (C.image f) ∈ completeCNF (k + 1) := by
      intro pol C hC; rcases Finset.mem_image.mp hC with ⟨σ, _, rfl⟩
      refine Finset.mem_image.mpr ⟨Fin.snoc σ (!pol), Finset.mem_univ _, ?_⟩
      ext l; simp only [f, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨i, rfl⟩
        exact Fin.lastCases (Or.inl (by simp)) (fun j ↦ Or.inr ⟨⟨j, !σ j⟩, ⟨j, rfl⟩, by simp⟩) i
      · rintro (rfl | ⟨_, ⟨j, rfl⟩, rfl⟩)
        · exact ⟨Fin.last k, by simp⟩
        · exact ⟨j.castSucc, by simp⟩
    let π_both := (liftFinDeriv π.toDerivation true (hmap true)).append
      (liftFinDeriv π.toDerivation false (hmap false))
    have ht_mem : ({⟨Fin.last k, true⟩} : Clause (Fin (k + 1))) ∈ π_both.steps := by
      simp only [π_both, Derivation.append, liftFinDeriv, List.mem_append, List.mem_map]
      exact Or.inl ⟨∅, π.empty_mem, by simp⟩
    have hf_mem : ({⟨Fin.last k, false⟩} : Clause (Fin (k + 1))) ∈ π_both.steps := by
      simp only [π_both, Derivation.append, liftFinDeriv, List.mem_append, List.mem_map]
      exact Or.inr ⟨∅, π.empty_mem, by simp⟩
    rcases List.getElem_of_mem ht_mem with ⟨jt, hjt, hjt_eq⟩
    rcases List.getElem_of_mem hf_mem with ⟨jf, hjf, hjf_eq⟩
    let π' : Refutation (completeCNF (k + 1)) :=
      ⟨π_both.snoc ∅ (Or.inr ⟨⟨jt, hjt⟩, ⟨jf, hjf⟩, Fin.last k,
        (isResolvent_iff _ _ _ _).mpr
          ⟨by simp [hjt_eq], by simp [hjf_eq], by rw [resolvent_apply]; simp [hjt_eq, hjf_eq]⟩⟩),
        by simp [Derivation.snoc]⟩
    refine ⟨π', le_antisymm ?_ ?_, ?_⟩
    · rw [Derivation.width_le_iff]; intro D hD
      simp only [π', Derivation.snoc, π_both, Derivation.append, liftFinDeriv,
        List.mem_append, List.mem_map, List.mem_singleton] at hD
      rcases hD with ((⟨C, hC, rfl⟩ | ⟨C, hC, rfl⟩) | rfl)
      · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          (Finset.card_image_le.trans ((π.card_le_width_of_mem hC).trans_eq hπw)) 1)
      · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          (Finset.card_image_le.trans ((π.card_le_width_of_mem hC).trans_eq hπw)) 1)
      · simp
    · have hexk : ∃ C ∈ π.steps, C.card = k := by
        by_cases hk0 : k = 0
        · subst hk0; exact ⟨∅, π.empty_mem, rfl⟩
        · by_contra hno; push Not at hno
          have hle : π.width ≤ k - 1 := (Derivation.width_le_iff π.toDerivation).mpr fun C hC ↦ by
            have h1 := π.card_le_width_of_mem hC; have h2 := hno C hC; omega
          omega
      rcases hexk with ⟨C, hCm, hCc⟩
      let D : Clause (Fin (k + 1)) := insert ⟨Fin.last k, true⟩ (C.image f)
      have hDm : D ∈ π'.steps := by
        simp only [π', Derivation.snoc, π_both, Derivation.append, liftFinDeriv,
          List.mem_append, List.mem_map]
        exact Or.inl (Or.inl ⟨C, hCm, rfl⟩)
      have hnotMem : (⟨Fin.last k, true⟩ : Literal (Fin (k + 1))) ∉ C.image f := by
        rintro hm; rcases Finset.mem_image.mp hm with ⟨l, _, hl⟩
        exact Fin.castSucc_ne_last l.var (congrArg Literal.var hl)
      have hinj : Function.Injective f := by
        rintro ⟨v₁, p₁⟩ ⟨v₂, p₂⟩ h
        simp only [f, Literal.mk.injEq, Fin.castSucc_inj] at h ⊢; exact h
      have hDcard : D.card = k + 1 := by
        rw [Finset.card_insert_of_notMem hnotMem, Finset.card_image_of_injective _ hinj, hCc]
      exact hDcard.symm.trans_le (π'.card_le_width_of_mem hDm)
    · have hlen : π'.size = 2 * π.size + 1 := by
        simp [π', Derivation.size_eq_length, Derivation.snoc, π_both, Derivation.append,
          liftFinDeriv]
        omega
      rw [hlen, hπs]
      have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
      omega

/-- A non-empty satisfiable 2-CNF benchmark formula over `Fin 2`:
$(x_0 \lor \neg x_1) \land (\neg x_0 \lor x_1)$. -/
def exampleSatCNF : CNFFormula (Fin 2) :=
  {{⟨0, true⟩, ⟨1, false⟩}, {⟨0, false⟩, ⟨1, true⟩}}

/-- Definitional unfolding of `PropositionalResolution.exampleSatCNF`. -/
theorem exampleSatCNF_def :
    exampleSatCNF = {{⟨0, true⟩, ⟨1, false⟩}, {⟨0, false⟩, ⟨1, true⟩}} := by rfl

/-- `exampleSatCNF` is satisfiable (witnessed by the all-`true` assignment). -/
theorem exampleSatCNF_satisfiable : IsSatisfiable exampleSatCNF := by
  refine (isSatisfiable_iff _).mpr ⟨fun _ ↦ true, (satisfies_iff _ _).mpr fun C hC ↦ ?_⟩
  simp only [exampleSatCNF, Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl
  · exact (evalClause_eq_true_iff _ _).mpr
      ⟨⟨0, true⟩, by simp, (Literal.eval_eq_true_iff _ _).mpr rfl⟩
  · exact (evalClause_eq_true_iff _ _).mpr
      ⟨⟨1, true⟩, by simp, (Literal.eval_eq_true_iff _ _).mpr rfl⟩

/-- Because `exampleSatCNF` is satisfiable, it admits no Resolution refutation. -/
theorem exampleSatCNF_isEmpty_refutation : IsEmpty (Refutation exampleSatCNF) :=
  ⟨fun π ↦ not_isSatisfiable_of_refutation π exampleSatCNF_satisfiable⟩

end Benchmarks

end PropositionalResolution
