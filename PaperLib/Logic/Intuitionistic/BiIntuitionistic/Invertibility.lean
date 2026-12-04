module

public import PaperLib.Logic.Intuitionistic.BiIntuitionistic.Sequent

import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Function.Basic

/-!
# Height-Preserving Invertibility and Contraction for Bi-Intuitionistic Labelled Sequents

Height-preserving rule invertibility and left/right contraction for the labelled nested sequent
calculus `BiIntDeriv` ($\mathbf{LNS}_{\mathrm{BiInt}}$), proved by simultaneous lexicographic
induction on formula complexity and derivation height:

- `BiIntProvesAt.invAndL`, `BiIntProvesAt.invAndR`, `BiIntProvesAt.invOrL`,
  `BiIntProvesAt.invOrR`, `BiIntProvesAt.invImpR`, `BiIntProvesAt.invExclL`: height-preserving
  invertibility for conjunction, disjunction, implication right, and exclusion left.
- `BiIntProvesAt.contractLeft`, `BiIntProves.contractLeft`, `BiIntProvesAt.contractRight`,
  `BiIntProves.contractRight`: height-preserving left and right contraction.

## Main declarations

- `PaperLib.BiIntLogic.BiIntProvesAt.invAndL`, `PaperLib.BiIntLogic.BiIntProvesAt.invAndR`,
  `PaperLib.BiIntLogic.BiIntProvesAt.invOrL`, `PaperLib.BiIntLogic.BiIntProvesAt.invOrR`,
  `PaperLib.BiIntLogic.BiIntProvesAt.invImpR`, `PaperLib.BiIntLogic.BiIntProvesAt.invExclL`,
  `PaperLib.BiIntLogic.BiIntProvesAt.contractLeft`,
  `PaperLib.BiIntLogic.BiIntProves.contractLeft`,
  `PaperLib.BiIntLogic.BiIntProvesAt.contractRight`,
  `PaperLib.BiIntLogic.BiIntProves.contractRight`.

## References

- R. Goré, L. Postniece, and A. Tiu, *Cut-Elimination and Proof Search for Bi-Intuitionistic Tense
  Logic* (2010), DOI: 10.48550/arxiv.1006.4793.
- S. Negri and J. von Plato, *Structural Proof Theory*, Cambridge University Press, 2001,
  ISBN 978-0-521-79307-0.
-/

public section

namespace PaperLib.BiIntLogic

universe u w w₁ w₂

private lemma map_formula_cons_subset_of_notMem {L₁ : Type w₁} {L₂ : Type w₂} {V : Type u}
    [DecidableEq L₁] {f : L₁ → L₂} {y : L₁} {y' : L₂} {φ : BiIntFormula V}
    {Γ₁ : List (LabelledBiIntFormula L₁ V)} {Γ₂ : List (LabelledBiIntFormula L₂ V)}
    (hy : ∀ lf ∈ Γ₁, lf.label ≠ y) (hΓ : Γ₁.map (LabelledBiIntFormula.map f) ⊆ Γ₂) :
    (⟨y, φ⟩ :: Γ₁).map (LabelledBiIntFormula.map (Function.update f y y')) ⊆ ⟨y', φ⟩ :: Γ₂ := by
  intro lf hlf
  rcases List.mem_cons.mp hlf with rfl | hmem
  · simp [LabelledBiIntFormula.map_mk]
  · obtain ⟨lf₀, hlf₀, rfl⟩ := List.mem_map.mp hmem
    have hne : lf₀.label ≠ y := hy lf₀ hlf₀
    have heq : lf₀.map (Function.update f y y') = lf₀.map f := by
      cases lf₀
      simp [LabelledBiIntFormula.map_mk, Function.update_of_ne hne]
    rw [heq]
    exact List.mem_cons_of_mem _ (hΓ (List.mem_map_of_mem hlf₀))

private lemma map_id_self_subset {L : Type w} {V : Type u}
    (Γ : List (LabelledBiIntFormula L V)) : Γ.map (LabelledBiIntFormula.map id) ⊆ Γ := by
  intro lf hlf
  obtain ⟨lf₀, hlf₀, rfl⟩ := List.mem_map.mp hlf
  exact hlf₀

private theorem reach_mem_of_mem_left {L : Type w} {V : Type u} [DecidableEq L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)} {u y : L}
    (hu : u ∈ biIntSeqLabels R Γ Δ) (hreach : BiIntRelReach R u y) :
    y ∈ biIntSeqLabels R Γ Δ := by
  induction hreach with
  | refl => exact hu
  | tail _ hstep _ => exact dst_mem_biIntSeqLabels hstep

private theorem reach_mem_of_mem_right {L : Type w} {V : Type u} [DecidableEq L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)} {w u : L}
    (hu : u ∈ biIntSeqLabels R Γ Δ) (hreach : BiIntRelReach R w u) :
    w ∈ biIntSeqLabels R Γ Δ := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact hu
  | head hstep _ _ => exact src_mem_biIntSeqLabels hstep

private theorem rename_premise_aux {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {u z z' : L} {C D : BiIntFormula V}
    (hu : u ∈ biIntSeqLabels R Γ Δ) (hz : z ∉ biIntSeqLabels R Γ Δ)
    (e e' : BiIntRelAtom L) (he : (e = ⟨u, z⟩ ∧ e' = ⟨u, z'⟩) ∨ (e = ⟨z, u⟩ ∧ e' = ⟨z', u⟩))
    (d : BiIntDeriv (e :: R) (⟨z, C⟩ :: Γ) (⟨z, D⟩ :: Δ)) :
    BiIntProvesAt d.height (e' :: R) (⟨z', C⟩ :: Γ) (⟨z', D⟩ :: Δ) := by
  have huz : u ≠ z := fun h ↦ by subst h; exact hz hu
  have hzΓ : ∀ lf ∈ Γ, lf.label ≠ z :=
    fun lf hlf h ↦ by subst h; exact hz (label_mem_biIntSeqLabels_left hlf)
  have hzΔ : ∀ lf ∈ Δ, lf.label ≠ z :=
    fun lf hlf h ↦ by subst h; exact hz (label_mem_biIntSeqLabels_right hlf)
  have hΓ0 := map_formula_cons_subset_of_notMem (f := id) (y' := z') (φ := C)
    hzΓ (map_id_self_subset Γ)
  have hΔ0 := map_formula_cons_subset_of_notMem (f := id) (y' := z') (φ := D)
    hzΔ (map_id_self_subset Δ)
  have hΓ' : (⟨z, C⟩ :: Γ).map (LabelledBiIntFormula.map (Function.update id z z')) ⊆
      ⟨z', C⟩ :: Γ := by simpa using hΓ0
  have hΔ' : (⟨z, D⟩ :: Δ).map (LabelledBiIntFormula.map (Function.update id z z')) ⊆
      ⟨z', D⟩ :: Δ := by simpa using hΔ0
  refine d.substRelReach (Function.update id z z') (fun a ha ↦ ?_) hΓ' hΔ'
  rcases List.mem_cons.mp ha with rfl | haR
  · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [Function.update_self, Function.update_of_ne huz]
      exact BiIntRelReach.single List.mem_cons_self
  · have hs : a.src ≠ z := fun h ↦ by subst h; exact hz (src_mem_biIntSeqLabels haR)
    have hd : a.dst ≠ z := fun h ↦ by subst h; exact hz (dst_mem_biIntSeqLabels haR)
    simp only [Function.update_of_ne hs, Function.update_of_ne hd, id_eq]
    exact BiIntRelReach.single (List.mem_cons_of_mem _ haR)

private structure InvContractBundle (L : Type w) (V : Type u) [DecidableEq L] (s : ℕ) : Prop where
  invAndL : ∀ {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x : L} {A B : BiIntFormula V}, (A.and B).size = s →
    BiIntProvesAt h R (⟨x, A.and B⟩ :: Γ) Δ → BiIntProvesAt h R (⟨x, A⟩ :: ⟨x, B⟩ :: Γ) Δ
  invAndR : ∀ (b : Bool) {h : ℕ} {R : List (BiIntRelAtom L)}
    {Γ Δ : List (LabelledBiIntFormula L V)} {x : L} {A B : BiIntFormula V},
    (A.and B).size = s → BiIntProvesAt h R Γ (⟨x, A.and B⟩ :: Δ) →
    BiIntProvesAt h R Γ ((if b then ⟨x, A⟩ else ⟨x, B⟩) :: Δ)
  invOrL : ∀ (b : Bool) {h : ℕ} {R : List (BiIntRelAtom L)}
    {Γ Δ : List (LabelledBiIntFormula L V)} {x : L} {A B : BiIntFormula V},
    (A.or B).size = s → BiIntProvesAt h R (⟨x, A.or B⟩ :: Γ) Δ →
    BiIntProvesAt h R ((if b then ⟨x, A⟩ else ⟨x, B⟩) :: Γ) Δ
  invOrR : ∀ {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x : L} {A B : BiIntFormula V}, (A.or B).size = s →
    BiIntProvesAt h R Γ (⟨x, A.or B⟩ :: Δ) → BiIntProvesAt h R Γ (⟨x, A⟩ :: ⟨x, B⟩ :: Δ)
  invImpR : ∀ {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x y : L} {A B : BiIntFormula V}, (A.imp B).size = s →
    y ∉ biIntSeqLabels R Γ (⟨x, A.imp B⟩ :: Δ) →
    BiIntProvesAt h R Γ (⟨x, A.imp B⟩ :: Δ) →
    BiIntProvesAt h (⟨x, y⟩ :: R) (⟨y, A⟩ :: Γ) (⟨y, B⟩ :: Δ)
  invExclL : ∀ {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x y : L} {A B : BiIntFormula V}, (A.excl B).size = s →
    y ∉ biIntSeqLabels R (⟨x, A.excl B⟩ :: Γ) Δ →
    BiIntProvesAt h R (⟨x, A.excl B⟩ :: Γ) Δ →
    BiIntProvesAt h (⟨y, x⟩ :: R) (⟨y, A⟩ :: Γ) (⟨y, B⟩ :: Δ)
  contractL : ∀ {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x : L} {C : BiIntFormula V}, C.size = s →
    BiIntProvesAt h R (⟨x, C⟩ :: ⟨x, C⟩ :: Γ) Δ → BiIntProvesAt h R (⟨x, C⟩ :: Γ) Δ
  contractR : ∀ {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x : L} {C : BiIntFormula V}, C.size = s →
    BiIntProvesAt h R Γ (⟨x, C⟩ :: ⟨x, C⟩ :: Δ) → BiIntProvesAt h R Γ (⟨x, C⟩ :: Δ)

private lemma mem_cons_swap {α : Type*} (a b : α) (l : List α) : a :: b :: l ⊆ b :: a :: l := by
  intro z hz; simp only [List.mem_cons] at hz ⊢; tauto

private lemma mem_cons2_swap {α : Type*} (a b c : α) (l : List α) :
    a :: b :: c :: l ⊆ c :: a :: b :: l := by
  intro z hz; simp only [List.mem_cons] at hz ⊢; tauto

private lemma subset_cons_append {α : Type*} (a : α) (l₁ l₂ : List α) :
    l₁ ++ a :: l₂ ⊆ a :: (l₁ ++ l₂) := by
  intro z hz; simp only [List.mem_cons, List.mem_append] at hz ⊢; tauto

private lemma provesAt_andL {L : Type w} {V : Type u} [DecidableEq L]
    {h₁ h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x : L} {A B : BiIntFormula V} (hx : ⟨x, A.and B⟩ ∈ Γ)
    (hp : BiIntProvesAt h₁ R (⟨x, A⟩ :: ⟨x, B⟩ :: Γ) Δ) (hle : h₁ + 1 ≤ h) :
    BiIntProvesAt h R Γ Δ :=
  let ⟨d, hd⟩ := hp; ⟨BiIntDeriv.andL hx d, le_trans (Nat.succ_le_succ hd) hle⟩

private lemma provesAt_andR {L : Type w} {V : Type u} [DecidableEq L]
    {h₁ h₂ h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x : L} {A B : BiIntFormula V} (hy : ⟨x, A.and B⟩ ∈ Δ)
    (hp₁ : BiIntProvesAt h₁ R Γ (⟨x, A⟩ :: Δ)) (hp₂ : BiIntProvesAt h₂ R Γ (⟨x, B⟩ :: Δ))
    (hle : max h₁ h₂ + 1 ≤ h) : BiIntProvesAt h R Γ Δ :=
  let ⟨d₁, hd₁⟩ := hp₁; let ⟨d₂, hd₂⟩ := hp₂
  ⟨BiIntDeriv.andR hy d₁ d₂,
    le_trans (Nat.succ_le_succ (max_le (le_trans hd₁ (le_max_left _ _))
      (le_trans hd₂ (le_max_right _ _)))) hle⟩

private lemma provesAt_orL {L : Type w} {V : Type u} [DecidableEq L]
    {h₁ h₂ h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x : L} {A B : BiIntFormula V} (hx : ⟨x, A.or B⟩ ∈ Γ)
    (hp₁ : BiIntProvesAt h₁ R (⟨x, A⟩ :: Γ) Δ) (hp₂ : BiIntProvesAt h₂ R (⟨x, B⟩ :: Γ) Δ)
    (hle : max h₁ h₂ + 1 ≤ h) : BiIntProvesAt h R Γ Δ :=
  let ⟨d₁, hd₁⟩ := hp₁; let ⟨d₂, hd₂⟩ := hp₂
  ⟨BiIntDeriv.orL hx d₁ d₂,
    le_trans (Nat.succ_le_succ (max_le (le_trans hd₁ (le_max_left _ _))
      (le_trans hd₂ (le_max_right _ _)))) hle⟩

private lemma provesAt_orR {L : Type w} {V : Type u} [DecidableEq L]
    {h₁ h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x : L} {A B : BiIntFormula V} (hy : ⟨x, A.or B⟩ ∈ Δ)
    (hp : BiIntProvesAt h₁ R Γ (⟨x, A⟩ :: ⟨x, B⟩ :: Δ)) (hle : h₁ + 1 ≤ h) :
    BiIntProvesAt h R Γ Δ :=
  let ⟨d, hd⟩ := hp; ⟨BiIntDeriv.orR hy d, le_trans (Nat.succ_le_succ hd) hle⟩

private lemma provesAt_impL {L : Type w} {V : Type u} [DecidableEq L]
    {h₁ h₂ h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x y : L} {A B : BiIntFormula V} (hx : ⟨x, A.imp B⟩ ∈ Γ) (hr : BiIntRelReach R x y)
    (hp₁ : BiIntProvesAt h₁ R Γ (⟨y, A⟩ :: Δ)) (hp₂ : BiIntProvesAt h₂ R (⟨y, B⟩ :: Γ) Δ)
    (hle : max h₁ h₂ + 1 ≤ h) : BiIntProvesAt h R Γ Δ :=
  let ⟨d₁, hd₁⟩ := hp₁; let ⟨d₂, hd₂⟩ := hp₂
  ⟨BiIntDeriv.impL hx hr d₁ d₂,
    le_trans (Nat.succ_le_succ (max_le (le_trans hd₁ (le_max_left _ _))
      (le_trans hd₂ (le_max_right _ _)))) hle⟩

private lemma provesAt_impR {L : Type w} {V : Type u} [DecidableEq L]
    {h₁ h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x y : L} {A B : BiIntFormula V} (hy : ⟨x, A.imp B⟩ ∈ Δ)
    (hf : y ∉ biIntSeqLabels R Γ Δ)
    (hp : BiIntProvesAt h₁ (⟨x, y⟩ :: R) (⟨y, A⟩ :: Γ) (⟨y, B⟩ :: Δ)) (hle : h₁ + 1 ≤ h) :
    BiIntProvesAt h R Γ Δ :=
  let ⟨d, hd⟩ := hp; ⟨BiIntDeriv.impR hy hf d, le_trans (Nat.succ_le_succ hd) hle⟩

private lemma provesAt_exclL {L : Type w} {V : Type u} [DecidableEq L]
    {h₁ h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x y : L} {A B : BiIntFormula V} (hx : ⟨x, A.excl B⟩ ∈ Γ)
    (hf : y ∉ biIntSeqLabels R Γ Δ)
    (hp : BiIntProvesAt h₁ (⟨y, x⟩ :: R) (⟨y, A⟩ :: Γ) (⟨y, B⟩ :: Δ)) (hle : h₁ + 1 ≤ h) :
    BiIntProvesAt h R Γ Δ :=
  let ⟨d, hd⟩ := hp; ⟨BiIntDeriv.exclL hx hf d, le_trans (Nat.succ_le_succ hd) hle⟩

private lemma provesAt_exclR {L : Type w} {V : Type u} [DecidableEq L]
    {h₁ h₂ h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x y : L} {A B : BiIntFormula V} (hy : ⟨x, A.excl B⟩ ∈ Δ) (hr : BiIntRelReach R y x)
    (hp₁ : BiIntProvesAt h₁ R Γ (⟨y, A⟩ :: Δ)) (hp₂ : BiIntProvesAt h₂ R (⟨y, B⟩ :: Γ) Δ)
    (hle : max h₁ h₂ + 1 ≤ h) : BiIntProvesAt h R Γ Δ :=
  let ⟨d₁, hd₁⟩ := hp₁; let ⟨d₂, hd₂⟩ := hp₂
  ⟨BiIntDeriv.exclR hy hr d₁ d₂,
    le_trans (Nat.succ_le_succ (max_le (le_trans hd₁ (le_max_left _ _))
      (le_trans hd₂ (le_max_right _ _)))) hle⟩

private def seqFresh {L : Type w} {V : Type u} [DecidableEq L]
    (avoid : Option L) (R : List (BiIntRelAtom L))
    (Γ Δ : List (LabelledBiIntFormula L V)) : Prop :=
  ∀ y ∈ avoid, y ∉ biIntSeqLabels R Γ Δ

private lemma seqFresh_cons_left_head {L : Type w} {V : Type u} [DecidableEq L]
    {avoid : Option L} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {u : L} {φ : BiIntFormula V} (h : seqFresh avoid R Γ Δ) (hu : ∀ y ∈ avoid, u ≠ y) :
    seqFresh avoid R (⟨u, φ⟩ :: Γ) Δ := fun y hy hmem ↦ by
  simp only [biIntSeqLabels_cons_left, Finset.mem_insert] at hmem
  rcases hmem with rfl | hmem'
  · exact hu y hy rfl
  · exact h y hy hmem'

private lemma seqFresh_cons_right_head {L : Type w} {V : Type u} [DecidableEq L]
    {avoid : Option L} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {u : L} {φ : BiIntFormula V} (h : seqFresh avoid R Γ Δ) (hu : ∀ y ∈ avoid, u ≠ y) :
    seqFresh avoid R Γ (⟨u, φ⟩ :: Δ) := fun y hy hmem ↦ by
  simp only [biIntSeqLabels_cons_right, Finset.mem_insert] at hmem
  rcases hmem with rfl | hmem'
  · exact hu y hy rfl
  · exact h y hy hmem'

private lemma seqFresh_cons_left_ins {L : Type w} {V : Type u} [DecidableEq L]
    {avoid : Option L} {R : List (BiIntRelAtom L)} {φ₀ : LabelledBiIntFormula L V}
    {Γ Δ : List (LabelledBiIntFormula L V)} {u : L} {φ : BiIntFormula V}
    (h : seqFresh avoid R (φ₀ :: Γ) Δ) (hu : ∀ y ∈ avoid, u ≠ y) :
    seqFresh avoid R (φ₀ :: ⟨u, φ⟩ :: Γ) Δ := fun y hy hmem ↦ by
  have hy0 := h y hy
  simp only [biIntSeqLabels_cons_left, Finset.mem_insert] at hy0 hmem
  rcases hmem with h1 | h1 | h1
  · exact hy0 (Or.inl h1)
  · exact hu y hy h1.symm
  · exact hy0 (Or.inr h1)

private lemma seqFresh_cons_left_ins₂ {L : Type w} {V : Type u} [DecidableEq L]
    {avoid : Option L} {R : List (BiIntRelAtom L)} {φ₀ : LabelledBiIntFormula L V}
    {Γ Δ : List (LabelledBiIntFormula L V)} {u : L} {A B : BiIntFormula V}
    (h : seqFresh avoid R (φ₀ :: Γ) Δ) (hu : ∀ y ∈ avoid, u ≠ y) :
    seqFresh avoid R (φ₀ :: ⟨u, A⟩ :: ⟨u, B⟩ :: Γ) Δ :=
  seqFresh_cons_left_ins (seqFresh_cons_left_ins h hu) hu

private lemma seqFresh_cons_right_ins {L : Type w} {V : Type u} [DecidableEq L]
    {avoid : Option L} {R : List (BiIntRelAtom L)} {φ₀ : LabelledBiIntFormula L V}
    {Γ Δ : List (LabelledBiIntFormula L V)} {u : L} {φ : BiIntFormula V}
    (h : seqFresh avoid R Γ (φ₀ :: Δ)) (hu : ∀ y ∈ avoid, u ≠ y) :
    seqFresh avoid R Γ (φ₀ :: ⟨u, φ⟩ :: Δ) := fun y hy hmem ↦ by
  have hy0 := h y hy
  simp only [biIntSeqLabels_cons_right, Finset.mem_insert] at hy0 hmem
  rcases hmem with h1 | h1 | h1
  · exact hy0 (Or.inl h1)
  · exact hu y hy h1.symm
  · exact hy0 (Or.inr h1)

private lemma seqFresh_cons_right_ins₂ {L : Type w} {V : Type u} [DecidableEq L]
    {avoid : Option L} {R : List (BiIntRelAtom L)} {φ₀ : LabelledBiIntFormula L V}
    {Γ Δ : List (LabelledBiIntFormula L V)} {u : L} {A B : BiIntFormula V}
    (h : seqFresh avoid R Γ (φ₀ :: Δ)) (hu : ∀ y ∈ avoid, u ≠ y) :
    seqFresh avoid R Γ (φ₀ :: ⟨u, A⟩ :: ⟨u, B⟩ :: Δ) :=
  seqFresh_cons_right_ins (seqFresh_cons_right_ins h hu) hu

private lemma seqFresh_cons_rel {L : Type w} {V : Type u} [DecidableEq L]
    {avoid : Option L} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {u v : L} (h : seqFresh avoid R Γ Δ) (hu : ∀ y ∈ avoid, u ≠ y) (hv : ∀ y ∈ avoid, v ≠ y) :
    seqFresh avoid (⟨u, v⟩ :: R) Γ Δ := fun y hy hmem ↦ by
  simp only [biIntSeqLabels_cons_rel, Finset.mem_insert] at hmem
  rcases hmem with rfl | rfl | hmem'
  · exact hu y hy rfl
  · exact hv y hy rfl
  · exact h y hy hmem'

private theorem exists_fresh_avoid {L : Type w} [Infinite L]
    (avoid : Option L) (S₁ S₂ : Finset L) :
    ∃ z' : L, (∀ y ∈ avoid, z' ≠ y) ∧ z' ∉ S₁ ∧ z' ∉ S₂ := by
  classical
  obtain ⟨z', hz'⟩ := Infinite.exists_notMem_finset (avoid.elim ∅ singleton ∪ S₁ ∪ S₂)
  refine ⟨z', ?_, fun h1 ↦ hz' (Finset.mem_union_left _ (Finset.mem_union_right _ h1)),
    fun h1 ↦ hz' (Finset.mem_union_right _ h1)⟩
  rcases avoid with _ | y
  · simp
  · intro y' hy' h1
    rcases Option.mem_some_iff.mp hy' with rfl
    exact hz' (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_singleton.mpr h1)))

private theorem nonprin_left_ext_step {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    (avoid : Option L) (φ₀ : LabelledBiIntFormula L V) (R_add : List (BiIntRelAtom L))
    (Γ_repl Δ_add : List (LabelledBiIntFormula L V))
    (hP : seqFresh avoid R (φ₀ :: Γ) Δ)
    (ih : ∀ {h' : ℕ} {R' : List (BiIntRelAtom L)} {Γ' Δ' : List (LabelledBiIntFormula L V)},
      h' < h → seqFresh avoid R' (φ₀ :: Γ') Δ' → BiIntProvesAt h' R' (φ₀ :: Γ') Δ' →
      BiIntProvesAt h' (R_add ++ R') (Γ_repl ++ Γ') (Δ_add ++ Δ'))
    (d : BiIntDeriv R (φ₀ :: Γ) Δ) (hd : d.height ≤ h)
    (hid : ∀ {u v}, ⟨u, .var v⟩ ∈ φ₀ :: Γ → ⟨u, .var v⟩ ∈ Γ_repl ++ Γ)
    (hbot : ∀ {u}, ⟨u, .bot⟩ ∈ φ₀ :: Γ → ⟨u, .bot⟩ ∈ Γ_repl ++ Γ)
    (handL : ∀ {u A B}, ⟨u, A.and B⟩ ∈ φ₀ :: Γ →
      ∀ d₁ : BiIntDeriv R (⟨u, A⟩ :: ⟨u, B⟩ :: φ₀ :: Γ) Δ, d₁.height < h →
      ⟨u, A.and B⟩ = φ₀ → BiIntProvesAt h (R_add ++ R) (Γ_repl ++ Γ) (Δ_add ++ Δ))
    (horL : ∀ {u A B}, ⟨u, A.or B⟩ ∈ φ₀ :: Γ →
      ∀ (d₁ : BiIntDeriv R (⟨u, A⟩ :: φ₀ :: Γ) Δ)
        (d₂ : BiIntDeriv R (⟨u, B⟩ :: φ₀ :: Γ) Δ), d₁.height < h → d₂.height < h →
      ⟨u, A.or B⟩ = φ₀ → BiIntProvesAt h (R_add ++ R) (Γ_repl ++ Γ) (Δ_add ++ Δ))
    (himpL : ∀ {u w A B}, ⟨u, A.imp B⟩ ∈ φ₀ :: Γ → BiIntRelReach R u w →
      ∀ (d₁ : BiIntDeriv R (φ₀ :: Γ) (⟨w, A⟩ :: Δ))
        (d₂ : BiIntDeriv R (⟨w, B⟩ :: φ₀ :: Γ) Δ), d₁.height < h → d₂.height < h →
      ⟨u, A.imp B⟩ = φ₀ → BiIntProvesAt h (R_add ++ R) (Γ_repl ++ Γ) (Δ_add ++ Δ))
    (hexclL : ∀ {u z A B}, ⟨u, A.excl B⟩ ∈ φ₀ :: Γ → z ∉ biIntSeqLabels R (φ₀ :: Γ) Δ →
      ∀ d₁ : BiIntDeriv (⟨z, u⟩ :: R) (⟨z, A⟩ :: φ₀ :: Γ) (⟨z, B⟩ :: Δ), d₁.height < h →
      ⟨u, A.excl B⟩ = φ₀ → BiIntProvesAt h (R_add ++ R) (Γ_repl ++ Γ) (Δ_add ++ Δ)) :
    BiIntProvesAt h (R_add ++ R) (Γ_repl ++ Γ) (Δ_add ++ Δ) := by
  cases d with
  | id hx hy hreach =>
    exact ⟨BiIntDeriv.id (hid hx) (List.mem_append_right _ hy)
      (BiIntRelReach.mono (List.subset_append_right R_add R) hreach), Nat.zero_le _⟩
  | botL hx => exact ⟨BiIntDeriv.botL (hbot hx), Nat.zero_le _⟩
  | topR hy => exact ⟨BiIntDeriv.topR (List.mem_append_right _ hy), Nat.zero_le _⟩
  | @andL _ _ _ u A B hx d₁ =>
    rcases List.mem_cons.mp hx with h_eq | hxΓ
    · exact handL hx d₁ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hd) h_eq
    · have hu : ∀ y ∈ avoid, u ≠ y := fun y hy h1 ↦
        hP y hy (h1 ▸ label_mem_biIntSeqLabels_left (List.mem_cons_of_mem _ hxΓ))
      exact provesAt_andL (List.mem_append_right _ hxΓ) ((ih (Γ' := ⟨u, A⟩ :: ⟨u, B⟩ :: Γ)
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hd)
        (seqFresh_cons_left_ins₂ hP hu)
        (BiIntProvesAt.weaken (List.Subset.refl _) (mem_cons2_swap ⟨u, A⟩ ⟨u, B⟩ φ₀ Γ)
          (List.Subset.refl _) ⟨d₁, le_rfl⟩)).weaken (List.Subset.refl _)
        (List.Subset.trans (subset_cons_append ⟨u, A⟩ Γ_repl (⟨u, B⟩ :: Γ))
          (List.cons_subset_cons _ (subset_cons_append ⟨u, B⟩ Γ_repl Γ)))
        (List.Subset.refl _)) hd
  | @andR _ _ _ u A B hy d₁ d₂ =>
    have hu : ∀ y ∈ avoid, u ≠ y := fun y hy' h1 ↦
      hP y hy' (h1 ▸ label_mem_biIntSeqLabels_right hy)
    exact provesAt_andR (List.mem_append_right _ hy)
      ((ih (Δ' := ⟨u, A⟩ :: Δ) (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_left _ _)) hd)
        (seqFresh_cons_right_head hP hu) ⟨d₁, le_rfl⟩).weaken (List.Subset.refl _)
        (List.Subset.refl _) (subset_cons_append ⟨u, A⟩ Δ_add Δ))
      ((ih (Δ' := ⟨u, B⟩ :: Δ) (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_right _ _)) hd)
        (seqFresh_cons_right_head hP hu) ⟨d₂, le_rfl⟩).weaken (List.Subset.refl _)
        (List.Subset.refl _) (subset_cons_append ⟨u, B⟩ Δ_add Δ)) hd
  | @orL _ _ _ u A B hx d₁ d₂ =>
    rcases List.mem_cons.mp hx with h_eq | hxΓ
    · exact horL hx d₁ d₂ (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_left _ _)) hd)
        (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_right _ _)) hd) h_eq
    · have hu : ∀ y ∈ avoid, u ≠ y := fun y hy h1 ↦
        hP y hy (h1 ▸ label_mem_biIntSeqLabels_left (List.mem_cons_of_mem _ hxΓ))
      exact provesAt_orL (List.mem_append_right _ hxΓ)
        ((ih (Γ' := ⟨u, A⟩ :: Γ) (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_left _ _)) hd)
          (seqFresh_cons_left_ins hP hu) (BiIntProvesAt.weaken (List.Subset.refl _)
            (mem_cons_swap ⟨u, A⟩ φ₀ Γ) (List.Subset.refl _) ⟨d₁, le_rfl⟩)).weaken
          (List.Subset.refl _) (subset_cons_append ⟨u, A⟩ Γ_repl Γ) (List.Subset.refl _))
        ((ih (Γ' := ⟨u, B⟩ :: Γ) (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_right _ _)) hd)
          (seqFresh_cons_left_ins hP hu) (BiIntProvesAt.weaken (List.Subset.refl _)
            (mem_cons_swap ⟨u, B⟩ φ₀ Γ) (List.Subset.refl _) ⟨d₂, le_rfl⟩)).weaken
          (List.Subset.refl _) (subset_cons_append ⟨u, B⟩ Γ_repl Γ) (List.Subset.refl _)) hd
  | @orR _ _ _ u A B hy d₁ =>
    have hu : ∀ y ∈ avoid, u ≠ y := fun y hy' h1 ↦
      hP y hy' (h1 ▸ label_mem_biIntSeqLabels_right hy)
    exact provesAt_orR (List.mem_append_right _ hy) ((ih (Δ' := ⟨u, A⟩ :: ⟨u, B⟩ :: Δ)
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hd)
      (seqFresh_cons_right_head (seqFresh_cons_right_head hP hu) hu) ⟨d₁, le_rfl⟩).weaken
      (List.Subset.refl _) (List.Subset.refl _)
      (List.Subset.trans (subset_cons_append ⟨u, A⟩ Δ_add (⟨u, B⟩ :: Δ))
        (List.cons_subset_cons _ (subset_cons_append ⟨u, B⟩ Δ_add Δ)))) hd
  | @impL _ _ _ u w A B hx hreach d₁ d₂ =>
    rcases List.mem_cons.mp hx with h_eq | hxΓ
    · exact himpL hx hreach d₁ d₂ (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_left _ _)) hd)
        (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_right _ _)) hd) h_eq
    · have hw : ∀ y ∈ avoid, w ≠ y := fun y hy h1 ↦
        hP y hy (h1 ▸ reach_mem_of_mem_left
          (label_mem_biIntSeqLabels_left (List.mem_cons_of_mem _ hxΓ)) hreach)
      exact provesAt_impL (List.mem_append_right _ hxΓ)
        (BiIntRelReach.mono (List.subset_append_right R_add R) hreach)
        ((ih (Δ' := ⟨w, A⟩ :: Δ) (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_left _ _)) hd)
          (seqFresh_cons_right_head hP hw) ⟨d₁, le_rfl⟩).weaken (List.Subset.refl _)
          (List.Subset.refl _) (subset_cons_append ⟨w, A⟩ Δ_add Δ))
        ((ih (Γ' := ⟨w, B⟩ :: Γ) (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_right _ _)) hd)
          (seqFresh_cons_left_ins hP hw) (BiIntProvesAt.weaken (List.Subset.refl _)
            (mem_cons_swap ⟨w, B⟩ φ₀ Γ) (List.Subset.refl _) ⟨d₂, le_rfl⟩)).weaken
          (List.Subset.refl _) (subset_cons_append ⟨w, B⟩ Γ_repl Γ) (List.Subset.refl _)) hd
  | @impR _ _ _ u z A B hy hz d₁ =>
    obtain ⟨z', hz'a, _, hz'1⟩ := exists_fresh_avoid avoid (biIntSeqLabels R (φ₀ :: Γ) Δ)
      (biIntSeqLabels (R_add ++ R) (Γ_repl ++ Γ) (Δ_add ++ Δ))
    have hu : ∀ y ∈ avoid, u ≠ y := fun y hy' h1 ↦
      hP y hy' (h1 ▸ label_mem_biIntSeqLabels_right hy)
    have h1 := rename_premise_aux (label_mem_biIntSeqLabels_right hy) hz
      ⟨u, z⟩ ⟨u, z'⟩ (.inl ⟨rfl, rfl⟩) d₁
    exact provesAt_impR (List.mem_append_right _ hy) hz'1
      ((ih (R' := ⟨u, z'⟩ :: R) (Γ' := ⟨z', A⟩ :: Γ) (Δ' := ⟨z', B⟩ :: Δ)
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hd)
        (seqFresh_cons_right_head (seqFresh_cons_left_ins (seqFresh_cons_rel hP hu hz'a) hz'a)
          hz'a)
        (BiIntProvesAt.weaken (List.Subset.refl _) (mem_cons_swap ⟨z', A⟩ φ₀ Γ)
          (List.Subset.refl _) h1)).weaken (subset_cons_append ⟨u, z'⟩ R_add R)
        (subset_cons_append ⟨z', A⟩ Γ_repl Γ) (subset_cons_append ⟨z', B⟩ Δ_add Δ)) hd
  | @exclL _ _ _ u z A B hx hz d₁ =>
    rcases List.mem_cons.mp hx with h_eq | hxΓ
    · exact hexclL hx hz d₁ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hd) h_eq
    · obtain ⟨z', hz'a, _, hz'1⟩ := exists_fresh_avoid avoid (biIntSeqLabels R (φ₀ :: Γ) Δ)
        (biIntSeqLabels (R_add ++ R) (Γ_repl ++ Γ) (Δ_add ++ Δ))
      have hu : ∀ y ∈ avoid, u ≠ y := fun y hy' h1 ↦
        hP y hy' (h1 ▸ label_mem_biIntSeqLabels_left (List.mem_cons_of_mem _ hxΓ))
      have h1 := rename_premise_aux (label_mem_biIntSeqLabels_left (List.mem_cons_of_mem _ hxΓ)) hz
        ⟨z, u⟩ ⟨z', u⟩ (.inr ⟨rfl, rfl⟩) d₁
      exact provesAt_exclL (List.mem_append_right _ hxΓ) hz'1
        ((ih (R' := ⟨z', u⟩ :: R) (Γ' := ⟨z', A⟩ :: Γ) (Δ' := ⟨z', B⟩ :: Δ)
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hd)
          (seqFresh_cons_right_head (seqFresh_cons_left_ins (seqFresh_cons_rel hP hz'a hu) hz'a)
            hz'a)
          (BiIntProvesAt.weaken (List.Subset.refl _) (mem_cons_swap ⟨z', A⟩ φ₀ Γ)
            (List.Subset.refl _) h1)).weaken (subset_cons_append ⟨z', u⟩ R_add R)
          (subset_cons_append ⟨z', A⟩ Γ_repl Γ) (subset_cons_append ⟨z', B⟩ Δ_add Δ)) hd
  | @exclR _ _ _ u w A B hy hreach d₁ d₂ =>
    have hw : ∀ y ∈ avoid, w ≠ y := fun y hy' h1 ↦
      hP y hy' (h1 ▸ reach_mem_of_mem_right (label_mem_biIntSeqLabels_right hy) hreach)
    exact provesAt_exclR (List.mem_append_right _ hy)
      (BiIntRelReach.mono (List.subset_append_right R_add R) hreach)
      ((ih (Δ' := ⟨w, A⟩ :: Δ) (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_left _ _)) hd)
        (seqFresh_cons_right_head hP hw) ⟨d₁, le_rfl⟩).weaken (List.Subset.refl _)
        (List.Subset.refl _) (subset_cons_append ⟨w, A⟩ Δ_add Δ))
      ((ih (Γ' := ⟨w, B⟩ :: Γ) (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_right _ _)) hd)
        (seqFresh_cons_left_ins hP hw) (BiIntProvesAt.weaken (List.Subset.refl _)
          (mem_cons_swap ⟨w, B⟩ φ₀ Γ) (List.Subset.refl _) ⟨d₂, le_rfl⟩)).weaken
        (List.Subset.refl _) (subset_cons_append ⟨w, B⟩ Γ_repl Γ) (List.Subset.refl _)) hd

private theorem nonprin_right_ext_step {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    (avoid : Option L) (φ₀ : LabelledBiIntFormula L V) (R_add : List (BiIntRelAtom L))
    (Γ_add Δ_repl : List (LabelledBiIntFormula L V))
    (hP : seqFresh avoid R Γ (φ₀ :: Δ))
    (ih : ∀ {h' : ℕ} {R' : List (BiIntRelAtom L)} {Γ' Δ' : List (LabelledBiIntFormula L V)},
      h' < h → seqFresh avoid R' Γ' (φ₀ :: Δ') → BiIntProvesAt h' R' Γ' (φ₀ :: Δ') →
      BiIntProvesAt h' (R_add ++ R') (Γ_add ++ Γ') (Δ_repl ++ Δ'))
    (d : BiIntDeriv R Γ (φ₀ :: Δ)) (hd : d.height ≤ h)
    (hid : ∀ {u v}, ⟨u, .var v⟩ ∈ φ₀ :: Δ → ⟨u, .var v⟩ ∈ Δ_repl ++ Δ)
    (htop : ∀ {u}, ⟨u, .top⟩ ∈ φ₀ :: Δ → ⟨u, .top⟩ ∈ Δ_repl ++ Δ)
    (handR : ∀ {u A B}, ⟨u, A.and B⟩ ∈ φ₀ :: Δ →
      ∀ (d₁ : BiIntDeriv R Γ (⟨u, A⟩ :: φ₀ :: Δ))
        (d₂ : BiIntDeriv R Γ (⟨u, B⟩ :: φ₀ :: Δ)), d₁.height < h → d₂.height < h →
      ⟨u, A.and B⟩ = φ₀ → BiIntProvesAt h (R_add ++ R) (Γ_add ++ Γ) (Δ_repl ++ Δ))
    (horR : ∀ {u A B}, ⟨u, A.or B⟩ ∈ φ₀ :: Δ →
      ∀ d₁ : BiIntDeriv R Γ (⟨u, A⟩ :: ⟨u, B⟩ :: φ₀ :: Δ), d₁.height < h →
      ⟨u, A.or B⟩ = φ₀ → BiIntProvesAt h (R_add ++ R) (Γ_add ++ Γ) (Δ_repl ++ Δ))
    (himpR : ∀ {u z A B}, ⟨u, A.imp B⟩ ∈ φ₀ :: Δ → z ∉ biIntSeqLabels R Γ (φ₀ :: Δ) →
      ∀ d₁ : BiIntDeriv (⟨u, z⟩ :: R) (⟨z, A⟩ :: Γ) (⟨z, B⟩ :: φ₀ :: Δ), d₁.height < h →
      ⟨u, A.imp B⟩ = φ₀ → BiIntProvesAt h (R_add ++ R) (Γ_add ++ Γ) (Δ_repl ++ Δ))
    (hexclR : ∀ {u w A B}, ⟨u, A.excl B⟩ ∈ φ₀ :: Δ → BiIntRelReach R w u →
      ∀ (d₁ : BiIntDeriv R Γ (⟨w, A⟩ :: φ₀ :: Δ))
        (d₂ : BiIntDeriv R (⟨w, B⟩ :: Γ) (φ₀ :: Δ)), d₁.height < h → d₂.height < h →
      ⟨u, A.excl B⟩ = φ₀ → BiIntProvesAt h (R_add ++ R) (Γ_add ++ Γ) (Δ_repl ++ Δ)) :
    BiIntProvesAt h (R_add ++ R) (Γ_add ++ Γ) (Δ_repl ++ Δ) := by
  cases d with
  | id hx hy hreach =>
    exact ⟨BiIntDeriv.id (List.mem_append_right _ hx) (hid hy)
      (BiIntRelReach.mono (List.subset_append_right R_add R) hreach), Nat.zero_le _⟩
  | botL hx => exact ⟨BiIntDeriv.botL (List.mem_append_right _ hx), Nat.zero_le _⟩
  | topR hy => exact ⟨BiIntDeriv.topR (htop hy), Nat.zero_le _⟩
  | @andL _ _ _ u A B hx d₁ =>
    have hu : ∀ y ∈ avoid, u ≠ y := fun y hy' h1 ↦
      hP y hy' (h1 ▸ label_mem_biIntSeqLabels_left hx)
    exact provesAt_andL (List.mem_append_right _ hx) ((ih (Γ' := ⟨u, A⟩ :: ⟨u, B⟩ :: Γ)
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hd)
      (seqFresh_cons_left_head (seqFresh_cons_left_head hP hu) hu) ⟨d₁, le_rfl⟩).weaken
      (List.Subset.refl _) (List.Subset.trans (subset_cons_append ⟨u, A⟩ Γ_add (⟨u, B⟩ :: Γ))
        (List.cons_subset_cons _ (subset_cons_append ⟨u, B⟩ Γ_add Γ))) (List.Subset.refl _)) hd
  | @andR _ _ _ u A B hy d₁ d₂ =>
    rcases List.mem_cons.mp hy with h_eq | hyΔ
    · exact handR hy d₁ d₂ (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_left _ _)) hd)
        (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_right _ _)) hd) h_eq
    · have hu : ∀ y ∈ avoid, u ≠ y := fun y hy' h1 ↦
        hP y hy' (h1 ▸ label_mem_biIntSeqLabels_right (List.mem_cons_of_mem _ hyΔ))
      exact provesAt_andR (List.mem_append_right _ hyΔ)
        ((ih (Δ' := ⟨u, A⟩ :: Δ) (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_left _ _)) hd)
          (seqFresh_cons_right_ins hP hu) (BiIntProvesAt.weaken (List.Subset.refl _)
            (List.Subset.refl _) (mem_cons_swap ⟨u, A⟩ φ₀ Δ) ⟨d₁, le_rfl⟩)).weaken
          (List.Subset.refl _) (List.Subset.refl _) (subset_cons_append ⟨u, A⟩ Δ_repl Δ))
        ((ih (Δ' := ⟨u, B⟩ :: Δ) (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_right _ _)) hd)
          (seqFresh_cons_right_ins hP hu) (BiIntProvesAt.weaken (List.Subset.refl _)
            (List.Subset.refl _) (mem_cons_swap ⟨u, B⟩ φ₀ Δ) ⟨d₂, le_rfl⟩)).weaken
          (List.Subset.refl _) (List.Subset.refl _) (subset_cons_append ⟨u, B⟩ Δ_repl Δ)) hd
  | @orL _ _ _ u A B hx d₁ d₂ =>
    have hu : ∀ y ∈ avoid, u ≠ y := fun y hy' h1 ↦
      hP y hy' (h1 ▸ label_mem_biIntSeqLabels_left hx)
    exact provesAt_orL (List.mem_append_right _ hx)
      ((ih (Γ' := ⟨u, A⟩ :: Γ) (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_left _ _)) hd)
        (seqFresh_cons_left_head hP hu) ⟨d₁, le_rfl⟩).weaken (List.Subset.refl _)
        (subset_cons_append ⟨u, A⟩ Γ_add Γ) (List.Subset.refl _))
      ((ih (Γ' := ⟨u, B⟩ :: Γ) (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_right _ _)) hd)
        (seqFresh_cons_left_head hP hu) ⟨d₂, le_rfl⟩).weaken (List.Subset.refl _)
        (subset_cons_append ⟨u, B⟩ Γ_add Γ) (List.Subset.refl _)) hd
  | @orR _ _ _ u A B hy d₁ =>
    rcases List.mem_cons.mp hy with h_eq | hyΔ
    · exact horR hy d₁ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hd) h_eq
    · have hu : ∀ y ∈ avoid, u ≠ y := fun y hy' h1 ↦
        hP y hy' (h1 ▸ label_mem_biIntSeqLabels_right (List.mem_cons_of_mem _ hyΔ))
      exact provesAt_orR (List.mem_append_right _ hyΔ) ((ih (Δ' := ⟨u, A⟩ :: ⟨u, B⟩ :: Δ)
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hd)
        (seqFresh_cons_right_ins₂ hP hu)
        (BiIntProvesAt.weaken (List.Subset.refl _) (List.Subset.refl _)
          (mem_cons2_swap ⟨u, A⟩ ⟨u, B⟩ φ₀ Δ) ⟨d₁, le_rfl⟩)).weaken
        (List.Subset.refl _) (List.Subset.refl _)
        (List.Subset.trans (subset_cons_append ⟨u, A⟩ Δ_repl (⟨u, B⟩ :: Δ))
          (List.cons_subset_cons _ (subset_cons_append ⟨u, B⟩ Δ_repl Δ)))) hd
  | @impL _ _ _ u w A B hx hreach d₁ d₂ =>
    have hw : ∀ y ∈ avoid, w ≠ y := fun y hy' h1 ↦
      hP y hy' (h1 ▸ reach_mem_of_mem_left (label_mem_biIntSeqLabels_left hx) hreach)
    exact provesAt_impL (List.mem_append_right _ hx)
      (BiIntRelReach.mono (List.subset_append_right R_add R) hreach)
      ((ih (Δ' := ⟨w, A⟩ :: Δ) (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_left _ _)) hd)
        (seqFresh_cons_right_ins hP hw) (BiIntProvesAt.weaken (List.Subset.refl _)
          (List.Subset.refl _) (mem_cons_swap ⟨w, A⟩ φ₀ Δ) ⟨d₁, le_rfl⟩)).weaken
        (List.Subset.refl _) (List.Subset.refl _) (subset_cons_append ⟨w, A⟩ Δ_repl Δ))
      ((ih (Γ' := ⟨w, B⟩ :: Γ) (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_right _ _)) hd)
        (seqFresh_cons_left_head hP hw) ⟨d₂, le_rfl⟩).weaken (List.Subset.refl _)
        (subset_cons_append ⟨w, B⟩ Γ_add Γ) (List.Subset.refl _)) hd
  | @impR _ _ _ u z A B hy hz d₁ =>
    rcases List.mem_cons.mp hy with h_eq | hyΔ
    · exact himpR hy hz d₁ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hd) h_eq
    · obtain ⟨z', hz'a, _, hz'1⟩ := exists_fresh_avoid avoid (biIntSeqLabels R Γ (φ₀ :: Δ))
        (biIntSeqLabels (R_add ++ R) (Γ_add ++ Γ) (Δ_repl ++ Δ))
      have hu : ∀ y ∈ avoid, u ≠ y := fun y hy' h1 ↦
        hP y hy' (h1 ▸ label_mem_biIntSeqLabels_right (List.mem_cons_of_mem _ hyΔ))
      have h1 := rename_premise_aux (label_mem_biIntSeqLabels_right (List.mem_cons_of_mem _ hyΔ)) hz
        ⟨u, z⟩ ⟨u, z'⟩ (.inl ⟨rfl, rfl⟩) d₁
      exact provesAt_impR (List.mem_append_right _ hyΔ) hz'1
        ((ih (R' := ⟨u, z'⟩ :: R) (Γ' := ⟨z', A⟩ :: Γ) (Δ' := ⟨z', B⟩ :: Δ)
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hd)
          (seqFresh_cons_right_ins (seqFresh_cons_left_head (seqFresh_cons_rel hP hu hz'a) hz'a)
            hz'a)
          (BiIntProvesAt.weaken (List.Subset.refl _) (List.Subset.refl _)
            (mem_cons_swap ⟨z', B⟩ φ₀ Δ) h1)).weaken (subset_cons_append ⟨u, z'⟩ R_add R)
          (subset_cons_append ⟨z', A⟩ Γ_add Γ) (subset_cons_append ⟨z', B⟩ Δ_repl Δ)) hd
  | @exclL _ _ _ u z A B hx hz d₁ =>
    obtain ⟨z', hz'a, _, hz'1⟩ := exists_fresh_avoid avoid (biIntSeqLabels R Γ (φ₀ :: Δ))
      (biIntSeqLabels (R_add ++ R) (Γ_add ++ Γ) (Δ_repl ++ Δ))
    have hu : ∀ y ∈ avoid, u ≠ y := fun y hy' h1 ↦
      hP y hy' (h1 ▸ label_mem_biIntSeqLabels_left hx)
    have h1 := rename_premise_aux (label_mem_biIntSeqLabels_left hx) hz
      ⟨z, u⟩ ⟨z', u⟩ (.inr ⟨rfl, rfl⟩) d₁
    exact provesAt_exclL (List.mem_append_right _ hx) hz'1
      ((ih (R' := ⟨z', u⟩ :: R) (Γ' := ⟨z', A⟩ :: Γ) (Δ' := ⟨z', B⟩ :: Δ)
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hd)
        (seqFresh_cons_right_ins (seqFresh_cons_left_head (seqFresh_cons_rel hP hz'a hu) hz'a)
          hz'a)
        (BiIntProvesAt.weaken (List.Subset.refl _) (List.Subset.refl _)
          (mem_cons_swap ⟨z', B⟩ φ₀ Δ) h1)).weaken (subset_cons_append ⟨z', u⟩ R_add R)
        (subset_cons_append ⟨z', A⟩ Γ_add Γ) (subset_cons_append ⟨z', B⟩ Δ_repl Δ)) hd
  | @exclR _ _ _ u w A B hy hreach d₁ d₂ =>
    rcases List.mem_cons.mp hy with h_eq | hyΔ
    · exact hexclR hy hreach d₁ d₂ (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_left _ _)) hd)
        (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_right _ _)) hd) h_eq
    · have hw : ∀ y ∈ avoid, w ≠ y := fun y hy' h1 ↦
        hP y hy' (h1 ▸ reach_mem_of_mem_right
          (label_mem_biIntSeqLabels_right (List.mem_cons_of_mem _ hyΔ)) hreach)
      exact provesAt_exclR (List.mem_append_right _ hyΔ)
        (BiIntRelReach.mono (List.subset_append_right R_add R) hreach)
        ((ih (Δ' := ⟨w, A⟩ :: Δ) (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_left _ _)) hd)
          (seqFresh_cons_right_ins hP hw) (BiIntProvesAt.weaken (List.Subset.refl _)
            (List.Subset.refl _) (mem_cons_swap ⟨w, A⟩ φ₀ Δ) ⟨d₁, le_rfl⟩)).weaken
          (List.Subset.refl _) (List.Subset.refl _) (subset_cons_append ⟨w, A⟩ Δ_repl Δ))
        ((ih (Γ' := ⟨w, B⟩ :: Γ) (Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_right _ _)) hd)
          (seqFresh_cons_left_head hP hw) ⟨d₂, le_rfl⟩).weaken (List.Subset.refl _)
          (subset_cons_append ⟨w, B⟩ Γ_add Γ) (List.Subset.refl _)) hd

private lemma mem_dup2 {α : Type*} (a b : α) (l : List α) :
    a :: b :: a :: b :: l ⊆ a :: a :: b :: b :: l := by
  intro z hz
  simp only [List.mem_cons] at hz ⊢
  tauto

private lemma mem_rot_dup {α : Type*} (a b : α) (l : List α) :
    a :: b :: b :: l ⊆ b :: b :: a :: l := by
  intro z hz
  simp only [List.mem_cons] at hz ⊢
  tauto

private theorem invAndL_step {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    (s : ℕ) (ih_lt : ∀ s' < s, InvContractBundle L V s')
    {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x : L} {A B : BiIntFormula V} (hs : (A.and B).size = s)
    (hp : BiIntProvesAt h R (⟨x, A.and B⟩ :: Γ) Δ) :
    BiIntProvesAt h R (⟨x, A⟩ :: ⟨x, B⟩ :: Γ) Δ := by
  induction h using Nat.strong_induction_on generalizing R Γ Δ x A B with
  | ind h ih_h =>
    obtain ⟨d, hd⟩ := hp
    refine nonprin_left_ext_step none ⟨x, A.and B⟩ [] [⟨x, A⟩, ⟨x, B⟩] []
      (by simp [seqFresh]) (fun hlt _ hp' ↦ ih_h _ hlt hs hp') d hd
      (by intro u v h1; rcases List.mem_cons.mp h1 with h2 | h2
          · cases h2
          · exact List.mem_append_right _ h2)
      (by intro u h1; rcases List.mem_cons.mp h1 with h2 | h2
          · cases h2
          · exact List.mem_append_right _ h2)
      (fun _ d₁ hd₁ h_eq ↦ ?_) (fun _ _ _ _ _ h1 ↦ by cases h1)
      (fun _ _ _ _ _ _ h1 ↦ by cases h1) (fun _ _ _ _ h1 ↦ by cases h1)
    cases h_eq
    have h1 := (ih_h d₁.height hd₁ hs (BiIntProvesAt.weaken (List.Subset.refl _)
      (mem_cons2_swap ⟨x, A⟩ ⟨x, B⟩ ⟨x, A.and B⟩ Γ) (List.Subset.refl _) ⟨d₁, le_rfl⟩)).weaken
      (List.Subset.refl _) (mem_dup2 ⟨x, A⟩ ⟨x, B⟩ Γ) (List.Subset.refl _)
    have h2 := (ih_lt A.size
      (by subst hs; exact Nat.lt_succ_of_le (Nat.le_add_right _ _))).contractL rfl h1
    have h3 := (ih_lt B.size
      (by subst hs; exact Nat.lt_succ_of_le (Nat.le_add_left _ _))).contractL rfl
      (BiIntProvesAt.weaken (List.Subset.refl _) (mem_rot_dup ⟨x, A⟩ ⟨x, B⟩ Γ)
        (List.Subset.refl _) h2)
    exact (BiIntProvesAt.weaken (List.Subset.refl _)
      (mem_cons_swap ⟨x, B⟩ ⟨x, A⟩ Γ) (List.Subset.refl _) h3).mono_height (Nat.le_of_lt hd₁)

private theorem invAndR_step {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    (s : ℕ) (ih_lt : ∀ s' < s, InvContractBundle L V s')
    (b : Bool) {h : ℕ} {R : List (BiIntRelAtom L)}
    {Γ Δ : List (LabelledBiIntFormula L V)} {x : L} {A B : BiIntFormula V}
    (hs : (A.and B).size = s) (hp : BiIntProvesAt h R Γ (⟨x, A.and B⟩ :: Δ)) :
    BiIntProvesAt h R Γ ((if b then ⟨x, A⟩ else ⟨x, B⟩) :: Δ) := by
  induction h using Nat.strong_induction_on generalizing R Γ Δ x A B with
  | ind h ih_h =>
    obtain ⟨d, hd⟩ := hp
    refine nonprin_right_ext_step none ⟨x, A.and B⟩ [] [] [if b then ⟨x, A⟩ else ⟨x, B⟩]
      (by simp [seqFresh]) (fun hlt _ hp' ↦ ih_h _ hlt hs hp') d hd
      (by intro u v h1; rcases List.mem_cons.mp h1 with h2 | h2
          · cases h2
          · exact List.mem_append_right _ h2)
      (by intro u h1; rcases List.mem_cons.mp h1 with h2 | h2
          · cases h2
          · exact List.mem_append_right _ h2)
      (fun _ d₁ d₂ hd₁ hd₂ h_eq ↦ ?_) (fun _ _ _ h1 ↦ by cases h1)
      (fun _ _ _ _ h1 ↦ by cases h1) (fun _ _ _ _ _ _ h1 ↦ by cases h1)
    cases h_eq
    cases b
    · exact ((ih_lt B.size
        (by subst hs; exact Nat.lt_succ_of_le (Nat.le_add_left _ _))).contractR rfl
        (ih_h d₂.height hd₂ hs (BiIntProvesAt.weaken (List.Subset.refl _) (List.Subset.refl _)
          (mem_cons_swap ⟨x, B⟩ ⟨x, A.and B⟩ Δ) ⟨d₂, le_rfl⟩))).mono_height
        (Nat.le_of_lt hd₂)
    · exact ((ih_lt A.size
        (by subst hs; exact Nat.lt_succ_of_le (Nat.le_add_right _ _))).contractR rfl
        (ih_h d₁.height hd₁ hs (BiIntProvesAt.weaken (List.Subset.refl _) (List.Subset.refl _)
          (mem_cons_swap ⟨x, A⟩ ⟨x, A.and B⟩ Δ) ⟨d₁, le_rfl⟩))).mono_height
        (Nat.le_of_lt hd₁)

private theorem invOrL_step {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    (s : ℕ) (ih_lt : ∀ s' < s, InvContractBundle L V s')
    (b : Bool) {h : ℕ} {R : List (BiIntRelAtom L)}
    {Γ Δ : List (LabelledBiIntFormula L V)} {x : L} {A B : BiIntFormula V}
    (hs : (A.or B).size = s) (hp : BiIntProvesAt h R (⟨x, A.or B⟩ :: Γ) Δ) :
    BiIntProvesAt h R ((if b then ⟨x, A⟩ else ⟨x, B⟩) :: Γ) Δ := by
  induction h using Nat.strong_induction_on generalizing R Γ Δ x A B with
  | ind h ih_h =>
    obtain ⟨d, hd⟩ := hp
    refine nonprin_left_ext_step none ⟨x, A.or B⟩ [] [if b then ⟨x, A⟩ else ⟨x, B⟩] []
      (by simp [seqFresh]) (fun hlt _ hp' ↦ ih_h _ hlt hs hp') d hd
      (by intro u v h1; rcases List.mem_cons.mp h1 with h2 | h2
          · cases h2
          · exact List.mem_append_right _ h2)
      (by intro u h1; rcases List.mem_cons.mp h1 with h2 | h2
          · cases h2
          · exact List.mem_append_right _ h2)
      (fun _ _ _ h1 ↦ by cases h1) (fun _ d₁ d₂ hd₁ hd₂ h_eq ↦ ?_)
      (fun _ _ _ _ _ _ h1 ↦ by cases h1) (fun _ _ _ _ h1 ↦ by cases h1)
    cases h_eq
    cases b
    · exact ((ih_lt B.size
        (by subst hs; exact Nat.lt_succ_of_le (Nat.le_add_left _ _))).contractL rfl
        (ih_h d₂.height hd₂ hs (BiIntProvesAt.weaken (List.Subset.refl _)
          (mem_cons_swap ⟨x, B⟩ ⟨x, A.or B⟩ Γ) (List.Subset.refl _) ⟨d₂, le_rfl⟩))).mono_height
        (Nat.le_of_lt hd₂)
    · exact ((ih_lt A.size
        (by subst hs; exact Nat.lt_succ_of_le (Nat.le_add_right _ _))).contractL rfl
        (ih_h d₁.height hd₁ hs (BiIntProvesAt.weaken (List.Subset.refl _)
          (mem_cons_swap ⟨x, A⟩ ⟨x, A.or B⟩ Γ) (List.Subset.refl _) ⟨d₁, le_rfl⟩))).mono_height
        (Nat.le_of_lt hd₁)

private theorem invOrR_step {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    (s : ℕ) (ih_lt : ∀ s' < s, InvContractBundle L V s')
    {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x : L} {A B : BiIntFormula V} (hs : (A.or B).size = s)
    (hp : BiIntProvesAt h R Γ (⟨x, A.or B⟩ :: Δ)) :
    BiIntProvesAt h R Γ (⟨x, A⟩ :: ⟨x, B⟩ :: Δ) := by
  induction h using Nat.strong_induction_on generalizing R Γ Δ x A B with
  | ind h ih_h =>
    obtain ⟨d, hd⟩ := hp
    refine nonprin_right_ext_step none ⟨x, A.or B⟩ [] [] [⟨x, A⟩, ⟨x, B⟩]
      (by simp [seqFresh]) (fun hlt _ hp' ↦ ih_h _ hlt hs hp') d hd
      (by intro u v h1; rcases List.mem_cons.mp h1 with h2 | h2
          · cases h2
          · exact List.mem_append_right _ h2)
      (by intro u h1; rcases List.mem_cons.mp h1 with h2 | h2
          · cases h2
          · exact List.mem_append_right _ h2)
      (fun _ _ _ _ _ h1 ↦ by cases h1) (fun _ d₁ hd₁ h_eq ↦ ?_)
      (fun _ _ _ _ h1 ↦ by cases h1) (fun _ _ _ _ _ _ h1 ↦ by cases h1)
    cases h_eq
    have h1 := (ih_h d₁.height hd₁ hs (BiIntProvesAt.weaken (List.Subset.refl _)
      (List.Subset.refl _) (mem_cons2_swap ⟨x, A⟩ ⟨x, B⟩ ⟨x, A.or B⟩ Δ) ⟨d₁, le_rfl⟩)).weaken
      (List.Subset.refl _) (List.Subset.refl _) (mem_dup2 ⟨x, A⟩ ⟨x, B⟩ Δ)
    have h2 := (ih_lt A.size
      (by subst hs; exact Nat.lt_succ_of_le (Nat.le_add_right _ _))).contractR rfl h1
    have h3 := (ih_lt B.size
      (by subst hs; exact Nat.lt_succ_of_le (Nat.le_add_left _ _))).contractR rfl
      (BiIntProvesAt.weaken (List.Subset.refl _) (List.Subset.refl _)
        (mem_rot_dup ⟨x, A⟩ ⟨x, B⟩ Δ) h2)
    exact (BiIntProvesAt.weaken (List.Subset.refl _) (List.Subset.refl _)
      (mem_cons_swap ⟨x, B⟩ ⟨x, A⟩ Δ) h3).mono_height (Nat.le_of_lt hd₁)

private theorem invImpR_step {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    (s : ℕ) (ih_lt : ∀ s' < s, InvContractBundle L V s')
    {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x y : L} {A B : BiIntFormula V} (hs : (A.imp B).size = s)
    (hy : y ∉ biIntSeqLabels R Γ (⟨x, A.imp B⟩ :: Δ))
    (hp : BiIntProvesAt h R Γ (⟨x, A.imp B⟩ :: Δ)) :
    BiIntProvesAt h (⟨x, y⟩ :: R) (⟨y, A⟩ :: Γ) (⟨y, B⟩ :: Δ) := by
  induction h using Nat.strong_induction_on generalizing R Γ Δ x y A B with
  | ind h ih_h =>
    obtain ⟨d, hd⟩ := hp
    refine nonprin_right_ext_step (some y) ⟨x, A.imp B⟩ [⟨x, y⟩] [⟨y, A⟩] [⟨y, B⟩]
      (by simpa [seqFresh] using hy) (fun hlt hy' hp' ↦ ih_h _ hlt hs (hy' y rfl) hp') d hd
      (by intro u v h1; rcases List.mem_cons.mp h1 with h2 | h2
          · cases h2
          · exact List.mem_append_right _ h2)
      (by intro u h1; rcases List.mem_cons.mp h1 with h2 | h2
          · cases h2
          · exact List.mem_append_right _ h2)
      (fun _ _ _ _ _ h1 ↦ by cases h1) (fun _ _ _ h1 ↦ by cases h1)
      (fun {u z C D} _ hz d₁ hd₁ h_eq ↦ ?_) (fun _ _ _ _ _ _ h1 ↦ by cases h1)
    cases h_eq
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset
      (biIntSeqLabels (⟨x, z⟩ :: R) (⟨z, A⟩ :: Γ) (⟨x, A.imp B⟩ :: ⟨z, B⟩ :: Δ))
    have hw' : w ∉ biIntSeqLabels (⟨x, z⟩ :: R) (⟨z, A⟩ :: Γ) (⟨z, B⟩ :: Δ) := fun h1 ↦
      hw (by rw [biIntSeqLabels_cons_right]; exact Finset.mem_insert_of_mem h1)
    have h1 := ih_h d₁.height hd₁ (x := x) hs hw (BiIntProvesAt.weaken (List.Subset.refl _)
      (List.Subset.refl _) (mem_cons_swap ⟨z, B⟩ ⟨x, A.imp B⟩ Δ) ⟨d₁, le_rfl⟩)
    have h2 := BiIntProvesAt.bridgeSubstForward hw'
      (BiIntRelReach.single List.mem_cons_self) h1
    have h3 := (ih_lt B.size
      (by subst hs; exact Nat.lt_succ_of_le (Nat.le_add_left _ _))).contractR rfl
      ((ih_lt A.size
        (by subst hs; exact Nat.lt_succ_of_le (Nat.le_add_right _ _))).contractL rfl h2)
    by_cases hzy : z = y
    · subst hzy; exact h3.mono_height (Nat.le_of_lt hd₁)
    · have hz_fresh : z ∉ biIntSeqLabels (⟨x, y⟩ :: R) Γ Δ := by
        have hzx : z ≠ x := fun h1 ↦ by
          subst h1; exact hz (by simp only [biIntSeqLabels_cons_right, Finset.mem_insert, true_or])
        have hzΔ : z ∉ biIntSeqLabels R Γ Δ := fun h1 ↦
          hz (by rw [biIntSeqLabels_cons_right]; exact Finset.mem_insert_of_mem h1)
        simp only [biIntSeqLabels_cons_rel, Finset.mem_insert, not_or]
        exact ⟨hzx, hzy, hzΔ⟩
      exact (BiIntProvesAt.bridgeSubstForward hz_fresh (BiIntRelReach.single List.mem_cons_self)
        (h3.weaken (List.cons_subset_cons _ (List.subset_cons_self ⟨x, y⟩ R))
          (List.Subset.refl _) (List.Subset.refl _))).mono_height (Nat.le_of_lt hd₁)

private theorem invExclL_step {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    (s : ℕ) (ih_lt : ∀ s' < s, InvContractBundle L V s')
    {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x y : L} {A B : BiIntFormula V} (hs : (A.excl B).size = s)
    (hy : y ∉ biIntSeqLabels R (⟨x, A.excl B⟩ :: Γ) Δ)
    (hp : BiIntProvesAt h R (⟨x, A.excl B⟩ :: Γ) Δ) :
    BiIntProvesAt h (⟨y, x⟩ :: R) (⟨y, A⟩ :: Γ) (⟨y, B⟩ :: Δ) := by
  induction h using Nat.strong_induction_on generalizing R Γ Δ x y A B with
  | ind h ih_h =>
    obtain ⟨d, hd⟩ := hp
    refine nonprin_left_ext_step (some y) ⟨x, A.excl B⟩ [⟨y, x⟩] [⟨y, A⟩] [⟨y, B⟩]
      (by simpa [seqFresh] using hy) (fun hlt hy' hp' ↦ ih_h _ hlt hs (hy' y rfl) hp') d hd
      (by intro u v h1; rcases List.mem_cons.mp h1 with h2 | h2
          · cases h2
          · exact List.mem_append_right _ h2)
      (by intro u h1; rcases List.mem_cons.mp h1 with h2 | h2
          · cases h2
          · exact List.mem_append_right _ h2)
      (fun _ _ _ h1 ↦ by cases h1) (fun _ _ _ _ _ h1 ↦ by cases h1)
      (fun _ _ _ _ _ _ h1 ↦ by cases h1) (fun {u z C D} _ hz d₁ hd₁ h_eq ↦ ?_)
    cases h_eq
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset
      (biIntSeqLabels (⟨z, x⟩ :: R) (⟨x, A.excl B⟩ :: ⟨z, A⟩ :: Γ) (⟨z, B⟩ :: Δ))
    have hw' : w ∉ biIntSeqLabels (⟨z, x⟩ :: R) (⟨z, A⟩ :: Γ) (⟨z, B⟩ :: Δ) := fun h1 ↦
      hw (by rw [biIntSeqLabels_cons_left]; exact Finset.mem_insert_of_mem h1)
    have h1 := ih_h d₁.height hd₁ (x := x) hs hw (BiIntProvesAt.weaken (List.Subset.refl _)
      (mem_cons_swap ⟨z, A⟩ ⟨x, A.excl B⟩ Γ) (List.Subset.refl _) ⟨d₁, le_rfl⟩)
    have h2 := BiIntProvesAt.bridgeSubstBackward hw'
      (BiIntRelReach.single List.mem_cons_self) h1
    have h3 := (ih_lt B.size
      (by subst hs; exact Nat.lt_succ_of_le (Nat.le_add_left _ _))).contractR rfl
      ((ih_lt A.size
        (by subst hs; exact Nat.lt_succ_of_le (Nat.le_add_right _ _))).contractL rfl h2)
    by_cases hzy : z = y
    · subst hzy; exact h3.mono_height (Nat.le_of_lt hd₁)
    · have hz_fresh : z ∉ biIntSeqLabels (⟨y, x⟩ :: R) Γ Δ := by
        have hzx : z ≠ x := fun h1 ↦ by
          subst h1; exact hz (by simp only [biIntSeqLabels_cons_left, Finset.mem_insert, true_or])
        have hzΔ : z ∉ biIntSeqLabels R Γ Δ := fun h1 ↦
          hz (by rw [biIntSeqLabels_cons_left]; exact Finset.mem_insert_of_mem h1)
        simp only [biIntSeqLabels_cons_rel, Finset.mem_insert, not_or]
        exact ⟨hzy, hzx, hzΔ⟩
      exact (BiIntProvesAt.bridgeSubstBackward hz_fresh (BiIntRelReach.single List.mem_cons_self)
        (h3.weaken (List.cons_subset_cons _ (List.subset_cons_self ⟨y, x⟩ R))
          (List.Subset.refl _) (List.Subset.refl _))).mono_height (Nat.le_of_lt hd₁)

private lemma mem_dedup_head {α : Type*} {z a : α} {l : List α} (h : z ∈ a :: a :: l) :
    z ∈ a :: l := by
  rcases List.mem_cons.mp h with rfl | h
  · exact List.mem_cons_self
  · exact h

private lemma mem_ins2_dup {α : Type*} (u v a : α) (l : List α) :
    u :: v :: a :: a :: l ⊆ a :: a :: u :: v :: l := by
  intro z hz; simp only [List.mem_cons] at hz ⊢; tauto

private lemma mem_unins2 {α : Type*} (a u v : α) (l : List α) :
    a :: u :: v :: l ⊆ u :: v :: a :: l := by
  intro z hz; simp only [List.mem_cons] at hz ⊢; tauto

private theorem contractL_step {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    (s : ℕ) (ih_lt : ∀ s' < s, InvContractBundle L V s')
    {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x : L} {C : BiIntFormula V} (hs : C.size = s)
    (hp : BiIntProvesAt h R (⟨x, C⟩ :: ⟨x, C⟩ :: Γ) Δ) :
    BiIntProvesAt h R (⟨x, C⟩ :: Γ) Δ := by
  induction h using Nat.strong_induction_on generalizing R Γ Δ x C with
  | ind h ih_h =>
    obtain ⟨d, hd⟩ := hp
    cases d with
    | id hx hy hreach => exact ⟨.id (mem_dedup_head hx) hy hreach, Nat.zero_le _⟩
    | botL hx => exact ⟨.botL (mem_dedup_head hx), Nat.zero_le _⟩
    | topR hy => exact ⟨.topR hy, Nat.zero_le _⟩
    | @andL _ _ _ u A B hx d₁ =>
      have hd₁ : d₁.height < h := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hd
      rcases List.mem_cons.mp (mem_dedup_head hx) with h_eq | hxΓ
      · cases h_eq
        have h1 := (invAndL_step s ih_lt hs (BiIntProvesAt.weaken (List.Subset.refl _)
          (mem_cons2_swap ⟨x, A⟩ ⟨x, B⟩ ⟨x, A.and B⟩ (⟨x, A.and B⟩ :: Γ))
          (List.Subset.refl _) ⟨d₁, le_rfl⟩)).weaken (List.Subset.refl _)
          (mem_dup2 ⟨x, A⟩ ⟨x, B⟩ (⟨x, A.and B⟩ :: Γ)) (List.Subset.refl _)
        have h2 := (ih_lt A.size
          (by subst hs; exact Nat.lt_succ_of_le (Nat.le_add_right _ _))).contractL rfl h1
        have h3 := (ih_lt B.size
          (by subst hs; exact Nat.lt_succ_of_le (Nat.le_add_left _ _))).contractL rfl
          (BiIntProvesAt.weaken (List.Subset.refl _)
            (mem_rot_dup ⟨x, A⟩ ⟨x, B⟩ (⟨x, A.and B⟩ :: Γ)) (List.Subset.refl _) h2)
        exact provesAt_andL List.mem_cons_self
          (h3.weaken (List.Subset.refl _) (mem_cons_swap ⟨x, B⟩ ⟨x, A⟩ (⟨x, A.and B⟩ :: Γ))
            (List.Subset.refl _)) hd
      · exact provesAt_andL (List.mem_cons_of_mem _ hxΓ)
          ((ih_h d₁.height hd₁ hs (BiIntProvesAt.weaken (List.Subset.refl _)
            (mem_ins2_dup ⟨u, A⟩ ⟨u, B⟩ ⟨x, C⟩ Γ) (List.Subset.refl _) ⟨d₁, le_rfl⟩)).weaken
            (List.Subset.refl _) (mem_unins2 ⟨x, C⟩ ⟨u, A⟩ ⟨u, B⟩ Γ) (List.Subset.refl _)) hd
    | @andR _ _ _ u A B hy d₁ d₂ =>
      have hd₁ : d₁.height < h := Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_left _ _)) hd
      have hd₂ : d₂.height < h := Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_right _ _)) hd
      exact provesAt_andR hy (ih_h d₁.height hd₁ hs ⟨d₁, le_rfl⟩)
        (ih_h d₂.height hd₂ hs ⟨d₂, le_rfl⟩) hd
    | @orL _ _ _ u A B hx d₁ d₂ =>
      have hd₁ : d₁.height < h := Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_left _ _)) hd
      have hd₂ : d₂.height < h := Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_right _ _)) hd
      rcases List.mem_cons.mp (mem_dedup_head hx) with h_eq | hxΓ
      · cases h_eq
        have h1 := (ih_lt A.size
          (by subst hs; exact Nat.lt_succ_of_le (Nat.le_add_right _ _))).contractL rfl
          (invOrL_step s ih_lt true hs (BiIntProvesAt.weaken (List.Subset.refl _)
            (mem_cons_swap ⟨x, A⟩ ⟨x, A.or B⟩ (⟨x, A.or B⟩ :: Γ))
            (List.Subset.refl _) ⟨d₁, le_rfl⟩))
        have h2 := (ih_lt B.size
          (by subst hs; exact Nat.lt_succ_of_le (Nat.le_add_left _ _))).contractL rfl
          (invOrL_step s ih_lt false hs (BiIntProvesAt.weaken (List.Subset.refl _)
            (mem_cons_swap ⟨x, B⟩ ⟨x, A.or B⟩ (⟨x, A.or B⟩ :: Γ))
            (List.Subset.refl _) ⟨d₂, le_rfl⟩))
        exact provesAt_orL List.mem_cons_self h1 h2 hd
      · exact provesAt_orL (List.mem_cons_of_mem _ hxΓ)
          ((ih_h d₁.height hd₁ hs (BiIntProvesAt.weaken (List.Subset.refl _)
            (mem_rot_dup ⟨u, A⟩ ⟨x, C⟩ Γ) (List.Subset.refl _) ⟨d₁, le_rfl⟩)).weaken
            (List.Subset.refl _) (mem_cons_swap ⟨x, C⟩ ⟨u, A⟩ Γ) (List.Subset.refl _))
          ((ih_h d₂.height hd₂ hs (BiIntProvesAt.weaken (List.Subset.refl _)
            (mem_rot_dup ⟨u, B⟩ ⟨x, C⟩ Γ) (List.Subset.refl _) ⟨d₂, le_rfl⟩)).weaken
            (List.Subset.refl _) (mem_cons_swap ⟨x, C⟩ ⟨u, B⟩ Γ) (List.Subset.refl _)) hd
    | @orR _ _ _ u A B hy d₁ =>
      have hd₁ : d₁.height < h := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hd
      exact provesAt_orR hy (ih_h d₁.height hd₁ hs ⟨d₁, le_rfl⟩) hd
    | @impL _ _ _ u w A B hx hreach d₁ d₂ =>
      have hd₁ : d₁.height < h := Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_left _ _)) hd
      have hd₂ : d₂.height < h := Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_right _ _)) hd
      rcases List.mem_cons.mp (mem_dedup_head hx) with h_eq | hxΓ
      · cases h_eq
        have h1 := ih_h d₁.height hd₁ hs ⟨d₁, le_rfl⟩
        have h2 := (ih_h d₂.height hd₂ hs (BiIntProvesAt.weaken (List.Subset.refl _)
          (mem_rot_dup ⟨w, B⟩ ⟨x, A.imp B⟩ Γ) (List.Subset.refl _) ⟨d₂, le_rfl⟩)).weaken
          (List.Subset.refl _) (mem_cons_swap ⟨x, A.imp B⟩ ⟨w, B⟩ Γ) (List.Subset.refl _)
        exact provesAt_impL List.mem_cons_self hreach h1 h2 hd
      · exact provesAt_impL (List.mem_cons_of_mem _ hxΓ) hreach
          (ih_h d₁.height hd₁ hs ⟨d₁, le_rfl⟩)
          ((ih_h d₂.height hd₂ hs (BiIntProvesAt.weaken (List.Subset.refl _)
            (mem_rot_dup ⟨w, B⟩ ⟨x, C⟩ Γ) (List.Subset.refl _) ⟨d₂, le_rfl⟩)).weaken
            (List.Subset.refl _) (mem_cons_swap ⟨x, C⟩ ⟨w, B⟩ Γ) (List.Subset.refl _)) hd
    | @impR _ _ _ u z A B hy hz d₁ =>
      have hd₁ : d₁.height < h := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hd
      have hz' : z ∉ biIntSeqLabels R (⟨x, C⟩ :: Γ) Δ := fun h1 ↦
        hz (by simpa only [biIntSeqLabels_cons_left, Finset.insert_idem] using h1)
      exact provesAt_impR hy hz'
        ((ih_h d₁.height hd₁ hs (BiIntProvesAt.weaken (List.Subset.refl _)
          (mem_rot_dup ⟨z, A⟩ ⟨x, C⟩ Γ) (List.Subset.refl _) ⟨d₁, le_rfl⟩)).weaken
          (List.Subset.refl _) (mem_cons_swap ⟨x, C⟩ ⟨z, A⟩ Γ) (List.Subset.refl _)) hd
    | @exclL _ _ _ u z A B hx hz d₁ =>
      have hd₁ : d₁.height < h := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hd
      have hz' : z ∉ biIntSeqLabels R (⟨x, C⟩ :: Γ) Δ := fun h1 ↦
        hz (by simpa only [biIntSeqLabels_cons_left, Finset.insert_idem] using h1)
      have hprem := (ih_h d₁.height hd₁ hs (BiIntProvesAt.weaken (List.Subset.refl _)
        (mem_rot_dup ⟨z, A⟩ ⟨x, C⟩ Γ) (List.Subset.refl _) ⟨d₁, le_rfl⟩)).weaken
        (List.Subset.refl _) (mem_cons_swap ⟨x, C⟩ ⟨z, A⟩ Γ) (List.Subset.refl _)
      exact provesAt_exclL (mem_dedup_head hx) hz' hprem hd
    | @exclR _ _ _ u w A B hy hreach d₁ d₂ =>
      have hd₁ : d₁.height < h := Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_left _ _)) hd
      have hd₂ : d₂.height < h := Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_right _ _)) hd
      exact provesAt_exclR hy hreach (ih_h d₁.height hd₁ hs ⟨d₁, le_rfl⟩)
        ((ih_h d₂.height hd₂ hs (BiIntProvesAt.weaken (List.Subset.refl _)
          (mem_rot_dup ⟨w, B⟩ ⟨x, C⟩ Γ) (List.Subset.refl _) ⟨d₂, le_rfl⟩)).weaken
          (List.Subset.refl _) (mem_cons_swap ⟨x, C⟩ ⟨w, B⟩ Γ) (List.Subset.refl _)) hd

private theorem contractR_step {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    (s : ℕ) (ih_lt : ∀ s' < s, InvContractBundle L V s')
    {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x : L} {C : BiIntFormula V} (hs : C.size = s)
    (hp : BiIntProvesAt h R Γ (⟨x, C⟩ :: ⟨x, C⟩ :: Δ)) :
    BiIntProvesAt h R Γ (⟨x, C⟩ :: Δ) := by
  induction h using Nat.strong_induction_on generalizing R Γ Δ x C with
  | ind h ih_h =>
    obtain ⟨d, hd⟩ := hp
    cases d with
    | id hx hy hreach => exact ⟨.id hx (mem_dedup_head hy) hreach, Nat.zero_le _⟩
    | botL hx => exact ⟨.botL hx, Nat.zero_le _⟩
    | topR hy => exact ⟨.topR (mem_dedup_head hy), Nat.zero_le _⟩
    | @andL _ _ _ u A B hx d₁ =>
      have hd₁ : d₁.height < h := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hd
      exact provesAt_andL hx (ih_h d₁.height hd₁ hs ⟨d₁, le_rfl⟩) hd
    | @andR _ _ _ u A B hy d₁ d₂ =>
      have hd₁ : d₁.height < h := Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_left _ _)) hd
      have hd₂ : d₂.height < h := Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_right _ _)) hd
      rcases List.mem_cons.mp (mem_dedup_head hy) with h_eq | hyΔ
      · cases h_eq
        have h1 := (ih_lt A.size
          (by subst hs; exact Nat.lt_succ_of_le (Nat.le_add_right _ _))).contractR rfl
          (invAndR_step s ih_lt true hs (BiIntProvesAt.weaken (List.Subset.refl _)
            (List.Subset.refl _) (mem_cons_swap ⟨x, A⟩ ⟨x, A.and B⟩ (⟨x, A.and B⟩ :: Δ))
            ⟨d₁, le_rfl⟩))
        have h2 := (ih_lt B.size
          (by subst hs; exact Nat.lt_succ_of_le (Nat.le_add_left _ _))).contractR rfl
          (invAndR_step s ih_lt false hs (BiIntProvesAt.weaken (List.Subset.refl _)
            (List.Subset.refl _) (mem_cons_swap ⟨x, B⟩ ⟨x, A.and B⟩ (⟨x, A.and B⟩ :: Δ))
            ⟨d₂, le_rfl⟩))
        exact provesAt_andR List.mem_cons_self h1 h2 hd
      · exact provesAt_andR (List.mem_cons_of_mem _ hyΔ)
          ((ih_h d₁.height hd₁ hs (BiIntProvesAt.weaken (List.Subset.refl _) (List.Subset.refl _)
            (mem_rot_dup ⟨u, A⟩ ⟨x, C⟩ Δ) ⟨d₁, le_rfl⟩)).weaken
            (List.Subset.refl _) (List.Subset.refl _) (mem_cons_swap ⟨x, C⟩ ⟨u, A⟩ Δ))
          ((ih_h d₂.height hd₂ hs (BiIntProvesAt.weaken (List.Subset.refl _) (List.Subset.refl _)
            (mem_rot_dup ⟨u, B⟩ ⟨x, C⟩ Δ) ⟨d₂, le_rfl⟩)).weaken
            (List.Subset.refl _) (List.Subset.refl _) (mem_cons_swap ⟨x, C⟩ ⟨u, B⟩ Δ)) hd
    | @orL _ _ _ u A B hx d₁ d₂ =>
      have hd₁ : d₁.height < h := Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_left _ _)) hd
      have hd₂ : d₂.height < h := Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_right _ _)) hd
      exact provesAt_orL hx (ih_h d₁.height hd₁ hs ⟨d₁, le_rfl⟩)
        (ih_h d₂.height hd₂ hs ⟨d₂, le_rfl⟩) hd
    | @orR _ _ _ u A B hy d₁ =>
      have hd₁ : d₁.height < h := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hd
      rcases List.mem_cons.mp (mem_dedup_head hy) with h_eq | hyΔ
      · cases h_eq
        have h1 := (invOrR_step s ih_lt hs (BiIntProvesAt.weaken (List.Subset.refl _)
          (List.Subset.refl _)
          (mem_cons2_swap ⟨x, A⟩ ⟨x, B⟩ ⟨x, A.or B⟩ (⟨x, A.or B⟩ :: Δ)) ⟨d₁, le_rfl⟩)).weaken
          (List.Subset.refl _) (List.Subset.refl _) (mem_dup2 ⟨x, A⟩ ⟨x, B⟩ (⟨x, A.or B⟩ :: Δ))
        have h2 := (ih_lt A.size
          (by subst hs; exact Nat.lt_succ_of_le (Nat.le_add_right _ _))).contractR rfl h1
        have h3 := (ih_lt B.size
          (by subst hs; exact Nat.lt_succ_of_le (Nat.le_add_left _ _))).contractR rfl
          (BiIntProvesAt.weaken (List.Subset.refl _) (List.Subset.refl _)
            (mem_rot_dup ⟨x, A⟩ ⟨x, B⟩ (⟨x, A.or B⟩ :: Δ)) h2)
        exact provesAt_orR List.mem_cons_self
          (h3.weaken (List.Subset.refl _) (List.Subset.refl _)
            (mem_cons_swap ⟨x, B⟩ ⟨x, A⟩ (⟨x, A.or B⟩ :: Δ))) hd
      · exact provesAt_orR (List.mem_cons_of_mem _ hyΔ)
          ((ih_h d₁.height hd₁ hs (BiIntProvesAt.weaken (List.Subset.refl _) (List.Subset.refl _)
            (mem_ins2_dup ⟨u, A⟩ ⟨u, B⟩ ⟨x, C⟩ Δ) ⟨d₁, le_rfl⟩)).weaken
            (List.Subset.refl _) (List.Subset.refl _) (mem_unins2 ⟨x, C⟩ ⟨u, A⟩ ⟨u, B⟩ Δ)) hd
    | @impL _ _ _ u w A B hx hreach d₁ d₂ =>
      have hd₁ : d₁.height < h := Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_left _ _)) hd
      have hd₂ : d₂.height < h := Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_right _ _)) hd
      exact provesAt_impL hx hreach
        ((ih_h d₁.height hd₁ hs (BiIntProvesAt.weaken (List.Subset.refl _) (List.Subset.refl _)
          (mem_rot_dup ⟨w, A⟩ ⟨x, C⟩ Δ) ⟨d₁, le_rfl⟩)).weaken
          (List.Subset.refl _) (List.Subset.refl _) (mem_cons_swap ⟨x, C⟩ ⟨w, A⟩ Δ))
        (ih_h d₂.height hd₂ hs ⟨d₂, le_rfl⟩) hd
    | @impR _ _ _ u z A B hy hz d₁ =>
      have hd₁ : d₁.height < h := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hd
      have hz' : z ∉ biIntSeqLabels R Γ (⟨x, C⟩ :: Δ) := fun h1 ↦
        hz (by simpa only [biIntSeqLabels_cons_right, Finset.insert_idem] using h1)
      have hprem := (ih_h d₁.height hd₁ hs (BiIntProvesAt.weaken (List.Subset.refl _)
        (List.Subset.refl _) (mem_rot_dup ⟨z, B⟩ ⟨x, C⟩ Δ) ⟨d₁, le_rfl⟩)).weaken
        (List.Subset.refl _) (List.Subset.refl _) (mem_cons_swap ⟨x, C⟩ ⟨z, B⟩ Δ)
      exact provesAt_impR (mem_dedup_head hy) hz' hprem hd
    | @exclL _ _ _ u z A B hx hz d₁ =>
      have hd₁ : d₁.height < h := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hd
      have hz' : z ∉ biIntSeqLabels R Γ (⟨x, C⟩ :: Δ) := fun h1 ↦
        hz (by simpa only [biIntSeqLabels_cons_right, Finset.insert_idem] using h1)
      exact provesAt_exclL hx hz'
        ((ih_h d₁.height hd₁ hs (BiIntProvesAt.weaken (List.Subset.refl _) (List.Subset.refl _)
          (mem_rot_dup ⟨z, B⟩ ⟨x, C⟩ Δ) ⟨d₁, le_rfl⟩)).weaken
          (List.Subset.refl _) (List.Subset.refl _) (mem_cons_swap ⟨x, C⟩ ⟨z, B⟩ Δ)) hd
    | @exclR _ _ _ u w A B hy hreach d₁ d₂ =>
      have hd₁ : d₁.height < h := Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_left _ _)) hd
      have hd₂ : d₂.height < h := Nat.lt_of_lt_of_le (Nat.succ_le_succ (le_max_right _ _)) hd
      exact provesAt_exclR (mem_dedup_head hy) hreach
        ((ih_h d₁.height hd₁ hs (BiIntProvesAt.weaken (List.Subset.refl _) (List.Subset.refl _)
          (mem_rot_dup ⟨w, A⟩ ⟨x, C⟩ Δ) ⟨d₁, le_rfl⟩)).weaken
          (List.Subset.refl _) (List.Subset.refl _) (mem_cons_swap ⟨x, C⟩ ⟨w, A⟩ Δ))
        (ih_h d₂.height hd₂ hs ⟨d₂, le_rfl⟩) hd

private theorem inv_contract_step {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    (s : ℕ) (ih_lt : ∀ s' < s, InvContractBundle L V s') : InvContractBundle L V s :=
  ⟨invAndL_step s ih_lt, invAndR_step s ih_lt, invOrL_step s ih_lt, invOrR_step s ih_lt,
    invImpR_step s ih_lt, invExclL_step s ih_lt, contractL_step s ih_lt, contractR_step s ih_lt⟩

private theorem inv_contract_bundle {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    (s : ℕ) : InvContractBundle L V s := by
  induction s using Nat.strong_induction_on with
  | ind s ih => exact inv_contract_step s ih

namespace BiIntProvesAt

/-- Height-preserving left inversion for `(∧_L)`. -/
theorem invAndL {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x : L} {A B : BiIntFormula V}
    (hp : BiIntProvesAt h R (⟨x, A.and B⟩ :: Γ) Δ) :
    BiIntProvesAt h R (⟨x, A⟩ :: ⟨x, B⟩ :: Γ) Δ :=
  (inv_contract_bundle (L := L) (V := V) (A.and B).size).invAndL rfl hp

/-- Height-preserving right inversion for `(∧_R)`. -/
theorem invAndR {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    (b : Bool) {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x : L} {A B : BiIntFormula V}
    (hp : BiIntProvesAt h R Γ (⟨x, A.and B⟩ :: Δ)) :
    BiIntProvesAt h R Γ ((if b then ⟨x, A⟩ else ⟨x, B⟩) :: Δ) :=
  (inv_contract_bundle (L := L) (V := V) (A.and B).size).invAndR b rfl hp

/-- Height-preserving left inversion for `(∨_L)`. -/
theorem invOrL {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    (b : Bool) {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x : L} {A B : BiIntFormula V}
    (hp : BiIntProvesAt h R (⟨x, A.or B⟩ :: Γ) Δ) :
    BiIntProvesAt h R ((if b then ⟨x, A⟩ else ⟨x, B⟩) :: Γ) Δ :=
  (inv_contract_bundle (L := L) (V := V) (A.or B).size).invOrL b rfl hp

/-- Height-preserving right inversion for `(∨_R)`. -/
theorem invOrR {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x : L} {A B : BiIntFormula V}
    (hp : BiIntProvesAt h R Γ (⟨x, A.or B⟩ :: Δ)) :
    BiIntProvesAt h R Γ (⟨x, A⟩ :: ⟨x, B⟩ :: Δ) :=
  (inv_contract_bundle (L := L) (V := V) (A.or B).size).invOrR rfl hp

/-- Height-preserving right inversion for `(→_R)` with a fresh world label `y`. -/
theorem invImpR {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x y : L} {A B : BiIntFormula V}
    (hy : y ∉ biIntSeqLabels R Γ (⟨x, A.imp B⟩ :: Δ))
    (hp : BiIntProvesAt h R Γ (⟨x, A.imp B⟩ :: Δ)) :
    BiIntProvesAt h (⟨x, y⟩ :: R) (⟨y, A⟩ :: Γ) (⟨y, B⟩ :: Δ) :=
  (inv_contract_bundle (L := L) (V := V) (A.imp B).size).invImpR rfl hy hp

/-- Height-preserving left inversion for `(⥽_L)` with a fresh world label `y`. -/
theorem invExclL {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x y : L} {A B : BiIntFormula V}
    (hy : y ∉ biIntSeqLabels R (⟨x, A.excl B⟩ :: Γ) Δ)
    (hp : BiIntProvesAt h R (⟨x, A.excl B⟩ :: Γ) Δ) :
    BiIntProvesAt h (⟨y, x⟩ :: R) (⟨y, A⟩ :: Γ) (⟨y, B⟩ :: Δ) :=
  (inv_contract_bundle (L := L) (V := V) (A.excl B).size).invExclL rfl hy hp

/-- Height-preserving left contraction. -/
theorem contractLeft {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x : L} {C : BiIntFormula V}
    (hp : BiIntProvesAt h R (⟨x, C⟩ :: ⟨x, C⟩ :: Γ) Δ) :
    BiIntProvesAt h R (⟨x, C⟩ :: Γ) Δ :=
  (inv_contract_bundle (L := L) (V := V) C.size).contractL rfl hp

/-- Height-preserving right contraction. -/
theorem contractRight {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {h : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x : L} {C : BiIntFormula V}
    (hp : BiIntProvesAt h R Γ (⟨x, C⟩ :: ⟨x, C⟩ :: Δ)) :
    BiIntProvesAt h R Γ (⟨x, C⟩ :: Δ) :=
  (inv_contract_bundle (L := L) (V := V) C.size).contractR rfl hp

end BiIntProvesAt

/-- Left contraction for cut-free labelled sequent derivability. -/
theorem BiIntProves.contractLeft {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x : L} {C : BiIntFormula V}
    (hp : BiIntProves R (⟨x, C⟩ :: ⟨x, C⟩ :: Γ) Δ) :
    BiIntProves R (⟨x, C⟩ :: Γ) Δ :=
  let ⟨d⟩ := hp
  (BiIntProvesAt.contractLeft ⟨d, le_rfl⟩).toBiIntProves

/-- Right contraction for cut-free labelled sequent derivability. -/
theorem BiIntProves.contractRight {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x : L} {C : BiIntFormula V}
    (hp : BiIntProves R Γ (⟨x, C⟩ :: ⟨x, C⟩ :: Δ)) :
    BiIntProves R Γ (⟨x, C⟩ :: Δ) :=
  let ⟨d⟩ := hp
  (BiIntProvesAt.contractRight ⟨d, le_rfl⟩).toBiIntProves

end PaperLib.BiIntLogic

