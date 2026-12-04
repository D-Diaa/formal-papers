module

public import PaperLib.Logic.Intuitionistic.BiIntuitionistic.Invertibility

import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Zorn

/-!
# Syntactic Cut Admissibility and Completeness Equivalence for Bi-Intuitionistic Logic

Syntactic cut elimination, Kripke soundness, Rauszer prime-theory completeness, and equivalence
between Rauszer's Hilbert calculus `BiIntProvable` and the cut-free labelled nested sequent
calculus `BiIntProves` ($\mathbf{LNS}_{\mathrm{BiInt}}$) over arbitrary universe-polymorphic
propositional variable carriers `V : Type u` and infinite world-label carriers `L : Type w`:

1. **Atomic Persistence, Syntactic Cut Admissibility, and Full Persistence (`BiIntProvesAt.cut`,
   `BiIntProves.cut`, `BiIntProves.monLeft`, `BiIntProves.monRight`)**: height-preserving atomic
   persistence and constant erasure, followed by syntactic cut admissibility proved by strong
   induction on cut-formula complexity and structural induction on derivations, yielding full
   left and right formula persistence along `BiIntRelReach`.
2. **Labelled Sequent Kripke Soundness (`BiIntProves.sound`)**: soundness of cut-free labelled
   sequent derivations with respect to `BiIntSequentValid` on all preorder Kripke frames.
3. **Hilbert Translation, Prime-Theory Completeness, and Calculus Equivalence
   (`BiIntProvable.toBiIntProves`, `BiIntProvable.of_valid`, `biIntProvable_iff_valid`,
   `BiIntProves.toBiIntProvable`, `biIntProves_singleton_iff_biIntProvable`)**: simulation of
   Rauszer's Hilbert calculus inside `BiIntProves` via syntactic cut, Birkhoff-Lindenbaum prime
   extension and canonical prime-theory Kripke completeness under standard Lean axioms, and full
   equivalence of Hilbert provability, Kripke validity, and singleton labelled sequent
   derivability.

## Main declarations

- `PaperLib.BiIntLogic.BiIntProvesAt.cut`, `PaperLib.BiIntLogic.BiIntProves.cut`: syntactic cut
  admissibility for labelled sequent derivations.
- `PaperLib.BiIntLogic.BiIntProves.monLeft`, `PaperLib.BiIntLogic.BiIntProves.monRight`: left and
  right formula persistence along reflexive-transitive reachability `BiIntRelReach`.
- `PaperLib.BiIntLogic.BiIntProves.sound`: Kripke soundness of `BiIntProves` with respect to
  `BiIntSequentValid`.
- `PaperLib.BiIntLogic.BiIntProvable.toBiIntProves`, `PaperLib.BiIntLogic.BiIntProvable.of_valid`,
  `PaperLib.BiIntLogic.biIntProvable_iff_valid`, `PaperLib.BiIntLogic.BiIntProves.toBiIntProvable`,
  `PaperLib.BiIntLogic.biIntProves_singleton_iff_biIntProvable`: equivalence among Hilbert
  provability, Kripke validity, and cut-free labelled sequent derivability.
- `PaperLib.BiIntLogic.not_biIntProves_em_nat`,
  `PaperLib.BiIntLogic.biIntProves_excl_imp_coNeg_imp`: separation and derivability witnesses for
  cut-free labelled sequents.

## References

- R. Goré, L. Postniece, and A. Tiu, *Cut-Elimination and Proof Search for Bi-Intuitionistic Tense
  Logic* (2010), DOI: 10.48550/arxiv.1006.4793.
- C. Rauszer, *Semi-Boolean algebras and their applications to intuitionistic logic with dual
  operations*, Fundamenta Mathematicae **83** (1974), no. 3, 219–249,
  DOI: 10.4064/fm-83-3-219-249.
- T. Lyon, A. Tiu, R. Goré, and R. Clouston, *Syntactic Interpolation for Tense Logics and
  Bi-Intuitionistic Logic via Nested Sequents*, 28th EACSL Annual Conference on Computer Science
  Logic (CSL 2020), DOI: 10.4230/lipics.csl.2020.28.
- S. Negri and J. von Plato, *Structural Proof Theory*, Cambridge University Press, 2001,
  ISBN 978-0-521-79307-0.
-/

public section

namespace PaperLib.BiIntLogic

universe u w

/-! ### Height-Preserving Atomic Persistence and Constant Erasure -/

section PrivateCutHelpers

variable {L : Type w} {V : Type u} [DecidableEq L]

private lemma labels_mono_left {R₁ R₂ : List (BiIntRelAtom L)}
    {Γ₁ Γ₂ Δ₁ Δ₂ : List (LabelledBiIntFormula L V)} (lf : LabelledBiIntFormula L V)
    (hlab : biIntSeqLabels R₁ Γ₁ Δ₁ ⊆ biIntSeqLabels R₂ Γ₂ Δ₂) :
    biIntSeqLabels R₁ (lf :: Γ₁) Δ₁ ⊆ biIntSeqLabels R₂ (lf :: Γ₂) Δ₂ := by
  simp only [biIntSeqLabels_cons_left]; exact Finset.insert_subset_insert lf.label hlab

private lemma labels_mono_right {R₁ R₂ : List (BiIntRelAtom L)}
    {Γ₁ Γ₂ Δ₁ Δ₂ : List (LabelledBiIntFormula L V)} (lf : LabelledBiIntFormula L V)
    (hlab : biIntSeqLabels R₁ Γ₁ Δ₁ ⊆ biIntSeqLabels R₂ Γ₂ Δ₂) :
    biIntSeqLabels R₁ Γ₁ (lf :: Δ₁) ⊆ biIntSeqLabels R₂ Γ₂ (lf :: Δ₂) := by
  simp only [biIntSeqLabels_cons_right]; exact Finset.insert_subset_insert lf.label hlab

private lemma labels_mono_rel {R₁ R₂ : List (BiIntRelAtom L)}
    {Γ₁ Γ₂ Δ₁ Δ₂ : List (LabelledBiIntFormula L V)} (a : BiIntRelAtom L)
    (hlab : biIntSeqLabels R₁ Γ₁ Δ₁ ⊆ biIntSeqLabels R₂ Γ₂ Δ₂) :
    biIntSeqLabels (a :: R₁) Γ₁ Δ₁ ⊆ biIntSeqLabels (a :: R₂) Γ₂ Δ₂ := by
  simp only [biIntSeqLabels_cons_rel]
  exact Finset.insert_subset_insert a.src (Finset.insert_subset_insert a.dst hlab)

private lemma sub_cons_lift {α : Type*} {p : α → Prop} {l₀ l' : List α} (a : α)
    (hsub : ∀ z ∈ l', p z ∨ z ∈ l₀) : ∀ z ∈ a :: l', p z ∨ z ∈ a :: l₀ := fun z hz ↦
  (List.mem_cons.mp hz).elim (fun h ↦ h ▸ Or.inr List.mem_cons_self) fun hz' ↦
    (hsub z hz').imp_right (List.mem_cons_of_mem a)

private lemma max_height_step {a₁ a₂ b₁ b₂ : ℕ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    max a₁ a₂ + 1 ≤ max b₁ b₂ + 1 :=
  Nat.succ_le_succ (max_le (le_trans h₁ (le_max_left _ _)) (le_trans h₂ (le_max_right _ _)))

private theorem filterLeft_aux (P : LabelledBiIntFormula L V → Prop)
    (hP_noncomp : ∀ lf, P lf → lf.formula = .top ∨ ∃ v, lf.formula = .var v)
    {R : List (BiIntRelAtom L)} {Γ' Δ : List (LabelledBiIntFormula L V)}
    (d : BiIntDeriv R Γ' Δ) {Γ₀ : List (LabelledBiIntFormula L V)}
    (hid : ∀ {u v}, P ⟨u, .var v⟩ → ∃ x₀, ⟨x₀, .var v⟩ ∈ Γ₀ ∧ BiIntRelReach R x₀ u)
    (hsub : ∀ lf ∈ Γ', P lf ∨ lf ∈ Γ₀)
    (hlab : biIntSeqLabels R Γ₀ Δ ⊆ biIntSeqLabels R Γ' Δ) :
    BiIntProvesAt d.height R Γ₀ Δ := by
  have noP : ∀ {u φ}, φ ≠ .top → (∀ v, φ ≠ .var v) → ¬ P ⟨u, φ⟩ := fun h1 h2 hp ↦
    (hP_noncomp _ hp).elim h1 fun ⟨v, hv⟩ ↦ h2 v hv
  induction d generalizing Γ₀ with
  | id h1 h2 hr =>
    rcases hsub _ h1 with hP | h1₀
    · obtain ⟨x₀, hx₀, hrx⟩ := hid hP; exact ⟨.id hx₀ h2 (hrx.trans hr), le_rfl⟩
    · exact ⟨.id h1₀ h2 hr, le_rfl⟩
  | botL h1 => exact ⟨.botL ((hsub _ h1).resolve_left (noP nofun fun _ ↦ nofun)), le_rfl⟩
  | topR h2 => exact ⟨.topR h2, le_rfl⟩
  | andL h1 _ ih =>
    obtain ⟨d₁', hd₁'⟩ := ih
      (fun hP ↦ let ⟨x₀, hx₀, hr₀⟩ := hid hP
        ⟨x₀, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx₀), hr₀⟩)
      (sub_cons_lift _ (sub_cons_lift _ hsub)) (labels_mono_left _ (labels_mono_left _ hlab))
    exact ⟨.andL ((hsub _ h1).resolve_left (noP nofun fun _ ↦ nofun)) d₁', Nat.succ_le_succ hd₁'⟩
  | andR h2 _ _ ih₁ ih₂ =>
    obtain ⟨d₁', hd₁'⟩ := ih₁ hid hsub (labels_mono_right _ hlab)
    obtain ⟨d₂', hd₂'⟩ := ih₂ hid hsub (labels_mono_right _ hlab)
    exact ⟨.andR h2 d₁' d₂', max_height_step hd₁' hd₂'⟩
  | orL h1 _ _ ih₁ ih₂ =>
    have hid' : ∀ {a u v}, P ⟨u, .var v⟩ → ∃ x₀, ⟨x₀, .var v⟩ ∈ a :: Γ₀ ∧ BiIntRelReach _ x₀ u :=
      fun hP ↦ let ⟨x₀, hx₀, hr₀⟩ := hid hP; ⟨x₀, List.mem_cons_of_mem _ hx₀, hr₀⟩
    obtain ⟨d₁', hd₁'⟩ := ih₁ hid' (sub_cons_lift _ hsub) (labels_mono_left _ hlab)
    obtain ⟨d₂', hd₂'⟩ := ih₂ hid' (sub_cons_lift _ hsub) (labels_mono_left _ hlab)
    exact ⟨.orL ((hsub _ h1).resolve_left (noP nofun fun _ ↦ nofun)) d₁' d₂',
      max_height_step hd₁' hd₂'⟩
  | orR h2 _ ih =>
    obtain ⟨d₁', hd₁'⟩ := ih hid hsub (labels_mono_right _ (labels_mono_right _ hlab))
    exact ⟨.orR h2 d₁', Nat.succ_le_succ hd₁'⟩
  | impL h1 hr _ _ ih₁ ih₂ =>
    obtain ⟨d₁', hd₁'⟩ := ih₁ hid hsub (labels_mono_right _ hlab)
    obtain ⟨d₂', hd₂'⟩ := ih₂
      (fun hP ↦ let ⟨x₀, hx₀, hr₀⟩ := hid hP; ⟨x₀, List.mem_cons_of_mem _ hx₀, hr₀⟩)
      (sub_cons_lift _ hsub) (labels_mono_left _ hlab)
    exact ⟨.impL ((hsub _ h1).resolve_left (noP nofun fun _ ↦ nofun)) hr d₁' d₂',
      max_height_step hd₁' hd₂'⟩
  | impR h2 hz _ ih =>
    obtain ⟨d₁', hd₁'⟩ := ih
      (fun hP ↦ let ⟨x₀, hx₀, hr₀⟩ := hid hP
        ⟨x₀, List.mem_cons_of_mem _ hx₀, BiIntRelReach.mono (List.subset_cons_self _ _) hr₀⟩)
      (sub_cons_lift _ hsub) (labels_mono_left _ (labels_mono_right _ (labels_mono_rel _ hlab)))
    exact ⟨.impR h2 (fun hmem ↦ hz (hlab hmem)) d₁', Nat.succ_le_succ hd₁'⟩
  | exclL h1 hz _ ih =>
    obtain ⟨d₁', hd₁'⟩ := ih
      (fun hP ↦ let ⟨x₀, hx₀, hr₀⟩ := hid hP
        ⟨x₀, List.mem_cons_of_mem _ hx₀, BiIntRelReach.mono (List.subset_cons_self _ _) hr₀⟩)
      (sub_cons_lift _ hsub) (labels_mono_left _ (labels_mono_right _ (labels_mono_rel _ hlab)))
    exact ⟨.exclL ((hsub _ h1).resolve_left (noP nofun fun _ ↦ nofun))
      (fun hmem ↦ hz (hlab hmem)) d₁', Nat.succ_le_succ hd₁'⟩
  | exclR h2 hr _ _ ih₁ ih₂ =>
    obtain ⟨d₁', hd₁'⟩ := ih₁ hid hsub (labels_mono_right _ hlab)
    obtain ⟨d₂', hd₂'⟩ := ih₂
      (fun hP ↦ let ⟨x₀, hx₀, hr₀⟩ := hid hP; ⟨x₀, List.mem_cons_of_mem _ hx₀, hr₀⟩)
      (sub_cons_lift _ hsub) (labels_mono_left _ hlab)
    exact ⟨.exclR h2 hr d₁' d₂', max_height_step hd₁' hd₂'⟩

private theorem monLeft_var {h : ℕ} {R : List (BiIntRelAtom L)}
    {Γ Δ : List (LabelledBiIntFormula L V)} {x y : L} {v : V}
    (hreach : BiIntRelReach R x y) (hx : ⟨x, .var v⟩ ∈ Γ)
    (hp : BiIntProvesAt h R (⟨y, .var v⟩ :: Γ) Δ) : BiIntProvesAt h R Γ Δ := by
  obtain ⟨d, hd⟩ := hp
  refine (filterLeft_aux (· = ⟨y, .var v⟩) (fun _ h1 ↦ h1 ▸ Or.inr ⟨v, rfl⟩) d
    (fun h1 ↦ by cases h1; exact ⟨x, hx, hreach⟩)
    (fun lf hlf ↦ List.mem_cons.mp hlf) ?_).mono_height hd
  rw [biIntSeqLabels_cons_left]; exact Finset.subset_insert _ _

private theorem eraseTopLeft {h : ℕ} {R : List (BiIntRelAtom L)}
    {Γ Δ : List (LabelledBiIntFormula L V)} {x : L}
    (hp : BiIntProvesAt h R (⟨x, .top⟩ :: Γ) Δ) : BiIntProvesAt h R Γ Δ := by
  obtain ⟨d, hd⟩ := hp
  refine (filterLeft_aux (fun lf ↦ lf.formula = .top) (fun _ h1 ↦ Or.inl h1) d
    (fun h1 ↦ by cases h1)
    (fun lf hlf ↦ (List.mem_cons.mp hlf).elim (fun h ↦ Or.inl (h ▸ rfl)) Or.inr) ?_).mono_height hd
  rw [biIntSeqLabels_cons_left]; exact Finset.subset_insert _ _

private theorem filterRight_aux (P : LabelledBiIntFormula L V → Prop)
    (hP_noncomp : ∀ lf, P lf → lf.formula = .bot ∨ ∃ v, lf.formula = .var v)
    {R : List (BiIntRelAtom L)} {Γ Δ' : List (LabelledBiIntFormula L V)}
    (d : BiIntDeriv R Γ Δ') {Δ₀ : List (LabelledBiIntFormula L V)}
    (hid : ∀ {u v}, P ⟨u, .var v⟩ → ∃ y₀, ⟨y₀, .var v⟩ ∈ Δ₀ ∧ BiIntRelReach R u y₀)
    (hsub : ∀ lf ∈ Δ', P lf ∨ lf ∈ Δ₀)
    (hlab : biIntSeqLabels R Γ Δ₀ ⊆ biIntSeqLabels R Γ Δ') :
    BiIntProvesAt d.height R Γ Δ₀ := by
  have noP : ∀ {u φ}, φ ≠ .bot → (∀ v, φ ≠ .var v) → ¬ P ⟨u, φ⟩ := fun h1 h2 hp ↦
    (hP_noncomp _ hp).elim h1 fun ⟨v, hv⟩ ↦ h2 v hv
  induction d generalizing Δ₀ with
  | id h1 h2 hr =>
    rcases hsub _ h2 with hP | h2₀
    · obtain ⟨y₀, hy₀, hry⟩ := hid hP; exact ⟨.id h1 hy₀ (hr.trans hry), le_rfl⟩
    · exact ⟨.id h1 h2₀ hr, le_rfl⟩
  | botL h1 => exact ⟨.botL h1, le_rfl⟩
  | topR h2 => exact ⟨.topR ((hsub _ h2).resolve_left (noP nofun fun _ ↦ nofun)), le_rfl⟩
  | andL h1 _ ih =>
    obtain ⟨d₁', hd₁'⟩ := ih hid hsub (labels_mono_left _ (labels_mono_left _ hlab))
    exact ⟨.andL h1 d₁', Nat.succ_le_succ hd₁'⟩
  | andR h2 _ _ ih₁ ih₂ =>
    have hid' : ∀ {a u v}, P ⟨u, .var v⟩ → ∃ y₀, ⟨y₀, .var v⟩ ∈ a :: Δ₀ ∧ BiIntRelReach _ u y₀ :=
      fun hP ↦ let ⟨y₀, hy₀, hr₀⟩ := hid hP; ⟨y₀, List.mem_cons_of_mem _ hy₀, hr₀⟩
    obtain ⟨d₁', hd₁'⟩ := ih₁ hid' (sub_cons_lift _ hsub) (labels_mono_right _ hlab)
    obtain ⟨d₂', hd₂'⟩ := ih₂ hid' (sub_cons_lift _ hsub) (labels_mono_right _ hlab)
    exact ⟨.andR ((hsub _ h2).resolve_left (noP nofun fun _ ↦ nofun)) d₁' d₂',
      max_height_step hd₁' hd₂'⟩
  | orL h1 _ _ ih₁ ih₂ =>
    obtain ⟨d₁', hd₁'⟩ := ih₁ hid hsub (labels_mono_left _ hlab)
    obtain ⟨d₂', hd₂'⟩ := ih₂ hid hsub (labels_mono_left _ hlab)
    exact ⟨.orL h1 d₁' d₂', max_height_step hd₁' hd₂'⟩
  | orR h2 _ ih =>
    obtain ⟨d₁', hd₁'⟩ := ih
      (fun hP ↦ let ⟨y₀, hy₀, hr₀⟩ := hid hP
        ⟨y₀, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy₀), hr₀⟩)
      (sub_cons_lift _ (sub_cons_lift _ hsub)) (labels_mono_right _ (labels_mono_right _ hlab))
    exact ⟨.orR ((hsub _ h2).resolve_left (noP nofun fun _ ↦ nofun)) d₁', Nat.succ_le_succ hd₁'⟩
  | impL h1 hr _ _ ih₁ ih₂ =>
    obtain ⟨d₁', hd₁'⟩ := ih₁
      (fun hP ↦ let ⟨y₀, hy₀, hr₀⟩ := hid hP; ⟨y₀, List.mem_cons_of_mem _ hy₀, hr₀⟩)
      (sub_cons_lift _ hsub) (labels_mono_right _ hlab)
    obtain ⟨d₂', hd₂'⟩ := ih₂ hid hsub (labels_mono_left _ hlab)
    exact ⟨.impL h1 hr d₁' d₂', max_height_step hd₁' hd₂'⟩
  | impR h2 hz _ ih =>
    obtain ⟨d₁', hd₁'⟩ := ih
      (fun hP ↦ let ⟨y₀, hy₀, hr₀⟩ := hid hP
        ⟨y₀, List.mem_cons_of_mem _ hy₀, BiIntRelReach.mono (List.subset_cons_self _ _) hr₀⟩)
      (sub_cons_lift _ hsub) (labels_mono_left _ (labels_mono_right _ (labels_mono_rel _ hlab)))
    exact ⟨.impR ((hsub _ h2).resolve_left (noP nofun fun _ ↦ nofun))
      (fun hmem ↦ hz (hlab hmem)) d₁', Nat.succ_le_succ hd₁'⟩
  | exclL h1 hz _ ih =>
    obtain ⟨d₁', hd₁'⟩ := ih
      (fun hP ↦ let ⟨y₀, hy₀, hr₀⟩ := hid hP
        ⟨y₀, List.mem_cons_of_mem _ hy₀, BiIntRelReach.mono (List.subset_cons_self _ _) hr₀⟩)
      (sub_cons_lift _ hsub) (labels_mono_left _ (labels_mono_right _ (labels_mono_rel _ hlab)))
    exact ⟨.exclL h1 (fun hmem ↦ hz (hlab hmem)) d₁', Nat.succ_le_succ hd₁'⟩
  | exclR h2 hr _ _ ih₁ ih₂ =>
    obtain ⟨d₁', hd₁'⟩ := ih₁
      (fun hP ↦ let ⟨y₀, hy₀, hr₀⟩ := hid hP; ⟨y₀, List.mem_cons_of_mem _ hy₀, hr₀⟩)
      (sub_cons_lift _ hsub) (labels_mono_right _ hlab)
    obtain ⟨d₂', hd₂'⟩ := ih₂ hid hsub (labels_mono_left _ hlab)
    exact ⟨.exclR ((hsub _ h2).resolve_left (noP nofun fun _ ↦ nofun)) hr d₁' d₂',
      max_height_step hd₁' hd₂'⟩

private theorem monRight_var {h : ℕ} {R : List (BiIntRelAtom L)}
    {Γ Δ : List (LabelledBiIntFormula L V)} {x y : L} {v : V}
    (hreach : BiIntRelReach R x y) (hy : ⟨y, .var v⟩ ∈ Δ)
    (hp : BiIntProvesAt h R Γ (⟨x, .var v⟩ :: Δ)) : BiIntProvesAt h R Γ Δ := by
  obtain ⟨d, hd⟩ := hp
  refine (filterRight_aux (· = ⟨x, .var v⟩) (fun _ h1 ↦ h1 ▸ Or.inr ⟨v, rfl⟩) d
    (fun h1 ↦ by cases h1; exact ⟨y, hy, hreach⟩)
    (fun lf hlf ↦ List.mem_cons.mp hlf) ?_).mono_height hd
  rw [biIntSeqLabels_cons_right]; exact Finset.subset_insert _ _

private theorem eraseBotRight {h : ℕ} {R : List (BiIntRelAtom L)}
    {Γ Δ : List (LabelledBiIntFormula L V)} {x : L}
    (hp : BiIntProvesAt h R Γ (⟨x, .bot⟩ :: Δ)) : BiIntProvesAt h R Γ Δ := by
  obtain ⟨d, hd⟩ := hp
  refine (filterRight_aux (fun lf ↦ lf.formula = .bot) (fun _ h1 ↦ Or.inl h1) d
    (fun h1 ↦ by cases h1)
    (fun lf hlf ↦ (List.mem_cons.mp hlf).elim (fun h ↦ Or.inl (h ▸ rfl)) Or.inr) ?_).mono_height hd
  rw [biIntSeqLabels_cons_right]; exact Finset.subset_insert _ _

/-! ### Syntactic Cut Admissibility and Full Persistence -/

private lemma subset_ins1 {α : Type*} {x a : α} {l : List α} : x :: l ⊆ x :: a :: l :=
  List.cons_subset_cons x (List.subset_cons_self a l)

private lemma subset_ins2 {α : Type*} {x a b : α} {l : List α} : x :: l ⊆ x :: a :: b :: l :=
  List.cons_subset_cons x (List.Subset.trans (List.subset_cons_self b l)
    (List.subset_cons_self a (b :: l)))

variable [Infinite L]

private theorem invImpR_bridge {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x y : L} {A B : BiIntFormula V}
    (hr : BiIntRelReach R x y) (hp : BiIntProves R Γ (⟨x, A.imp B⟩ :: Δ)) :
    BiIntProves R (⟨y, A⟩ :: Γ) (⟨y, B⟩ :: Δ) := by
  obtain ⟨d⟩ := hp
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (biIntSeqLabels R Γ (⟨x, A.imp B⟩ :: Δ))
  have hz₀ : z ∉ biIntSeqLabels R Γ Δ := fun hmem ↦ hz (by
    rw [biIntSeqLabels_cons_right]; exact Finset.mem_insert_of_mem hmem)
  exact ((BiIntProvesAt.invImpR hz ⟨d, le_rfl⟩).bridgeSubstForward hz₀ hr).toBiIntProves

private theorem invExclL_bridge {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x y : L} {A B : BiIntFormula V}
    (hr : BiIntRelReach R y x) (hp : BiIntProves R (⟨x, A.excl B⟩ :: Γ) Δ) :
    BiIntProves R (⟨y, A⟩ :: Γ) (⟨y, B⟩ :: Δ) := by
  obtain ⟨d⟩ := hp
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (biIntSeqLabels R (⟨x, A.excl B⟩ :: Γ) Δ)
  have hz₀ : z ∉ biIntSeqLabels R Γ Δ := fun hmem ↦ hz (by
    rw [biIntSeqLabels_cons_left]; exact Finset.mem_insert_of_mem hmem)
  exact ((BiIntProvesAt.invExclL hz ⟨d, le_rfl⟩).bridgeSubstBackward hz₀ hr).toBiIntProves

private theorem cut_imp_aux {A B : BiIntFormula V}
    (cutA : ∀ {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)} {y : L},
      BiIntProves R Γ (⟨y, A⟩ :: Δ) → BiIntProves R (⟨y, A⟩ :: Γ) Δ → BiIntProves R Γ Δ)
    (cutB : ∀ {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)} {y : L},
      BiIntProves R Γ (⟨y, B⟩ :: Δ) → BiIntProves R (⟨y, B⟩ :: Γ) Δ → BiIntProves R Γ Δ)
    {R : List (BiIntRelAtom L)} {Γ' Δ : List (LabelledBiIntFormula L V)}
    (d₂ : BiIntDeriv R Γ' Δ) {x : L} {Γ₀ : List (LabelledBiIntFormula L V)}
    (hp₁ : BiIntProves R Γ₀ (⟨x, A.imp B⟩ :: Δ))
    (hsub : ∀ lf ∈ Γ', lf = ⟨x, A.imp B⟩ ∨ lf ∈ Γ₀)
    (hlab : biIntSeqLabels R Γ₀ Δ ⊆ biIntSeqLabels R Γ' Δ) :
    BiIntProves R Γ₀ Δ := by
  induction d₂ generalizing Γ₀ with
  | id h1 h2 hr => exact ⟨.id ((hsub _ h1).resolve_left nofun) h2 hr⟩
  | botL h1 => exact ⟨.botL ((hsub _ h1).resolve_left nofun)⟩
  | topR h2 => exact ⟨.topR h2⟩
  | andL h1 _ ih =>
    obtain ⟨d'⟩ := ih (hp₁.weaken (List.Subset.refl _)
        (List.Subset.trans (List.subset_cons_self _ _) (List.subset_cons_self _ _))
        (List.Subset.refl _))
      (sub_cons_lift _ (sub_cons_lift _ hsub)) (labels_mono_left _ (labels_mono_left _ hlab))
    exact ⟨.andL ((hsub _ h1).resolve_left nofun) d'⟩
  | andR h2 _ _ ih₁ ih₂ =>
    obtain ⟨d_a'⟩ := ih₁ (hp₁.weaken (List.Subset.refl _) (List.Subset.refl _) subset_ins1)
      hsub (labels_mono_right _ hlab)
    obtain ⟨d_b'⟩ := ih₂ (hp₁.weaken (List.Subset.refl _) (List.Subset.refl _) subset_ins1)
      hsub (labels_mono_right _ hlab)
    exact ⟨.andR h2 d_a' d_b'⟩
  | orL h1 _ _ ih₁ ih₂ =>
    obtain ⟨d_a'⟩ := ih₁
      (hp₁.weaken (List.Subset.refl _) (List.subset_cons_self _ _) (List.Subset.refl _))
      (sub_cons_lift _ hsub) (labels_mono_left _ hlab)
    obtain ⟨d_b'⟩ := ih₂
      (hp₁.weaken (List.Subset.refl _) (List.subset_cons_self _ _) (List.Subset.refl _))
      (sub_cons_lift _ hsub) (labels_mono_left _ hlab)
    exact ⟨.orL ((hsub _ h1).resolve_left nofun) d_a' d_b'⟩
  | orR h2 _ ih =>
    obtain ⟨d'⟩ := ih (hp₁.weaken (List.Subset.refl _) (List.Subset.refl _) subset_ins2)
      hsub (labels_mono_right _ (labels_mono_right _ hlab))
    exact ⟨.orR h2 d'⟩
  | impL h1 hr _ _ ih₁ ih₂ =>
    have pA := ih₁ (hp₁.weaken (List.Subset.refl _) (List.Subset.refl _) subset_ins1)
      hsub (labels_mono_right _ hlab)
    have pB := ih₂
      (hp₁.weaken (List.Subset.refl _) (List.subset_cons_self _ _) (List.Subset.refl _))
      (sub_cons_lift _ hsub) (labels_mono_left _ hlab)
    rcases hsub _ h1 with h_eq | h1₀
    · cases h_eq
      exact cutB (cutA
        (pA.weaken (List.Subset.refl _) (List.Subset.refl _) subset_ins1)
        (invImpR_bridge hr hp₁)) pB
    · obtain ⟨d_a'⟩ := pA; obtain ⟨d_b'⟩ := pB; exact ⟨.impL h1₀ hr d_a' d_b'⟩
  | impR h2 hz _ ih =>
    obtain ⟨d'⟩ := ih
      (hp₁.weaken (List.subset_cons_self _ _) (List.subset_cons_self _ _) subset_ins1)
      (sub_cons_lift _ hsub) (labels_mono_left _ (labels_mono_right _ (labels_mono_rel _ hlab)))
    exact ⟨.impR h2 (fun hmem ↦ hz (hlab hmem)) d'⟩
  | exclL h1 hz _ ih =>
    obtain ⟨d'⟩ := ih
      (hp₁.weaken (List.subset_cons_self _ _) (List.subset_cons_self _ _) subset_ins1)
      (sub_cons_lift _ hsub) (labels_mono_left _ (labels_mono_right _ (labels_mono_rel _ hlab)))
    exact ⟨.exclL ((hsub _ h1).resolve_left nofun) (fun hmem ↦ hz (hlab hmem)) d'⟩
  | exclR h2 hr _ _ ih₁ ih₂ =>
    obtain ⟨d_a'⟩ := ih₁ (hp₁.weaken (List.Subset.refl _) (List.Subset.refl _) subset_ins1)
      hsub (labels_mono_right _ hlab)
    obtain ⟨d_b'⟩ := ih₂
      (hp₁.weaken (List.Subset.refl _) (List.subset_cons_self _ _) (List.Subset.refl _))
      (sub_cons_lift _ hsub) (labels_mono_left _ hlab)
    exact ⟨.exclR h2 hr d_a' d_b'⟩

private theorem cut_right_aux {F : BiIntFormula V}
    (hF : (∃ v, F = .var v) ∨ ∃ A B, F = .excl A B)
    (hExcl : ∀ {A B : BiIntFormula V} {R : List (BiIntRelAtom L)}
      {Γ Δ₀ : List (LabelledBiIntFormula L V)} {x y : L},
      F = A.excl B → BiIntRelReach R y x → BiIntProves R (⟨x, F⟩ :: Γ) Δ₀ →
      BiIntProves R Γ (⟨y, A⟩ :: Δ₀) → BiIntProves R (⟨y, B⟩ :: Γ) Δ₀ → BiIntProves R Γ Δ₀)
    {R : List (BiIntRelAtom L)} {Γ Δ' : List (LabelledBiIntFormula L V)}
    (d₁ : BiIntDeriv R Γ Δ') {x : L} {Δ₀ : List (LabelledBiIntFormula L V)}
    (hp₂ : BiIntProves R (⟨x, F⟩ :: Γ) Δ₀)
    (hsub : ∀ lf ∈ Δ', lf = ⟨x, F⟩ ∨ lf ∈ Δ₀)
    (hlab : biIntSeqLabels R Γ Δ₀ ⊆ biIntSeqLabels R Γ Δ') :
    BiIntProves R Γ Δ₀ := by
  have noF : ∀ {u φ}, (∀ v, φ ≠ .var v) → (∀ A B, φ ≠ .excl A B) → ⟨u, φ⟩ ≠ (⟨x, F⟩ :
      LabelledBiIntFormula L V) := fun h1 h2 h_eq ↦ by
    cases h_eq; rcases hF with ⟨v, rfl⟩ | ⟨A, B, rfl⟩
    · exact h1 v rfl
    · exact h2 A B rfl
  induction d₁ generalizing Δ₀ with
  | id h1 h2 hr =>
    rcases hsub _ h2 with h_eq | h2₀
    · cases h_eq; obtain ⟨d₂⟩ := hp₂; exact (monLeft_var hr h1 ⟨d₂, le_rfl⟩).toBiIntProves
    · exact ⟨.id h1 h2₀ hr⟩
  | botL h1 => exact ⟨.botL h1⟩
  | topR h2 => exact ⟨.topR ((hsub _ h2).resolve_left (noF (fun _ ↦ nofun) fun _ _ ↦ nofun))⟩
  | andL h1 _ ih =>
    obtain ⟨d'⟩ := ih (hp₂.weaken (List.Subset.refl _) subset_ins2 (List.Subset.refl _))
      hsub (labels_mono_left _ (labels_mono_left _ hlab))
    exact ⟨.andL h1 d'⟩
  | andR h2 _ _ ih₁ ih₂ =>
    obtain ⟨d_a'⟩ := ih₁
      (hp₂.weaken (List.Subset.refl _) (List.Subset.refl _) (List.subset_cons_self _ _))
      (sub_cons_lift _ hsub) (labels_mono_right _ hlab)
    obtain ⟨d_b'⟩ := ih₂
      (hp₂.weaken (List.Subset.refl _) (List.Subset.refl _) (List.subset_cons_self _ _))
      (sub_cons_lift _ hsub) (labels_mono_right _ hlab)
    exact ⟨.andR ((hsub _ h2).resolve_left (noF (fun _ ↦ nofun) fun _ _ ↦ nofun)) d_a' d_b'⟩
  | orL h1 _ _ ih₁ ih₂ =>
    obtain ⟨d_a'⟩ := ih₁ (hp₂.weaken (List.Subset.refl _) subset_ins1 (List.Subset.refl _))
      hsub (labels_mono_left _ hlab)
    obtain ⟨d_b'⟩ := ih₂ (hp₂.weaken (List.Subset.refl _) subset_ins1 (List.Subset.refl _))
      hsub (labels_mono_left _ hlab)
    exact ⟨.orL h1 d_a' d_b'⟩
  | orR h2 _ ih =>
    obtain ⟨d'⟩ := ih (hp₂.weaken (List.Subset.refl _) (List.Subset.refl _)
        (List.Subset.trans (List.subset_cons_self _ _) (List.subset_cons_self _ _)))
      (sub_cons_lift _ (sub_cons_lift _ hsub)) (labels_mono_right _ (labels_mono_right _ hlab))
    exact ⟨.orR ((hsub _ h2).resolve_left (noF (fun _ ↦ nofun) fun _ _ ↦ nofun)) d'⟩
  | impL h1 hr _ _ ih₁ ih₂ =>
    obtain ⟨d_a'⟩ := ih₁
      (hp₂.weaken (List.Subset.refl _) (List.Subset.refl _) (List.subset_cons_self _ _))
      (sub_cons_lift _ hsub) (labels_mono_right _ hlab)
    obtain ⟨d_b'⟩ := ih₂ (hp₂.weaken (List.Subset.refl _) subset_ins1 (List.Subset.refl _))
      hsub (labels_mono_left _ hlab)
    exact ⟨.impL h1 hr d_a' d_b'⟩
  | impR h2 hz _ ih =>
    obtain ⟨d'⟩ := ih
      (hp₂.weaken (List.subset_cons_self _ _) subset_ins1 (List.subset_cons_self _ _))
      (sub_cons_lift _ hsub) (labels_mono_left _ (labels_mono_right _ (labels_mono_rel _ hlab)))
    exact ⟨.impR ((hsub _ h2).resolve_left (noF (fun _ ↦ nofun) fun _ _ ↦ nofun))
      (fun hmem ↦ hz (hlab hmem)) d'⟩
  | exclL h1 hz _ ih =>
    obtain ⟨d'⟩ := ih
      (hp₂.weaken (List.subset_cons_self _ _) subset_ins1 (List.subset_cons_self _ _))
      (sub_cons_lift _ hsub) (labels_mono_left _ (labels_mono_right _ (labels_mono_rel _ hlab)))
    exact ⟨.exclL h1 (fun hmem ↦ hz (hlab hmem)) d'⟩
  | exclR h2 hr _ _ ih₁ ih₂ =>
    have pA := ih₁
      (hp₂.weaken (List.Subset.refl _) (List.Subset.refl _) (List.subset_cons_self _ _))
      (sub_cons_lift _ hsub) (labels_mono_right _ hlab)
    have pB := ih₂ (hp₂.weaken (List.Subset.refl _) subset_ins1 (List.Subset.refl _))
      hsub (labels_mono_left _ hlab)
    rcases hsub _ h2 with h_eq | h2₀
    · cases h_eq; exact hExcl rfl hr hp₂ pA pB
    · obtain ⟨d_a'⟩ := pA; obtain ⟨d_b'⟩ := pB; exact ⟨.exclR h2₀ hr d_a' d_b'⟩

private theorem cut_by_size (s : ℕ) {C : BiIntFormula V} (hs : C.size = s)
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)} {x : L}
    (hp₁ : BiIntProves R Γ (⟨x, C⟩ :: Δ)) (hp₂ : BiIntProves R (⟨x, C⟩ :: Γ) Δ) :
    BiIntProves R Γ Δ := by
  induction s using Nat.strong_induction_on generalizing C R Γ Δ x with
  | ind s ih =>
    cases C with
    | var v =>
      obtain ⟨d₁⟩ := hp₁
      refine cut_right_aux (Or.inl ⟨v, rfl⟩) (fun h1 ↦ by cases h1) d₁ hp₂
        (fun lf hlf ↦ List.mem_cons.mp hlf) ?_
      rw [biIntSeqLabels_cons_right]; exact Finset.subset_insert _ _
    | top =>
      obtain ⟨_⟩ := hp₁; obtain ⟨d₂⟩ := hp₂; exact (eraseTopLeft ⟨d₂, le_rfl⟩).toBiIntProves
    | bot =>
      obtain ⟨d₁⟩ := hp₁; obtain ⟨_⟩ := hp₂; exact (eraseBotRight ⟨d₁, le_rfl⟩).toBiIntProves
    | and A B =>
      obtain ⟨d₁⟩ := hp₁; obtain ⟨d₂⟩ := hp₂
      have pA := (BiIntProvesAt.invAndR true ⟨d₁, le_rfl⟩).toBiIntProves
      have pB := (BiIntProvesAt.invAndR false ⟨d₁, le_rfl⟩).toBiIntProves
      have pAB := (BiIntProvesAt.invAndL ⟨d₂, le_rfl⟩).toBiIntProves
      have hA : A.size < s := by subst hs; simp; omega
      have hB : B.size < s := by subst hs; simp; omega
      exact ih B.size hB rfl pB (ih A.size hA rfl
        (pA.weaken (List.Subset.refl _) (List.subset_cons_self _ _) (List.Subset.refl _)) pAB)
    | or A B =>
      obtain ⟨d₁⟩ := hp₁; obtain ⟨d₂⟩ := hp₂
      have pAB := (BiIntProvesAt.invOrR ⟨d₁, le_rfl⟩).toBiIntProves
      have pA := (BiIntProvesAt.invOrL true ⟨d₂, le_rfl⟩).toBiIntProves
      have pB := (BiIntProvesAt.invOrL false ⟨d₂, le_rfl⟩).toBiIntProves
      have hA : A.size < s := by subst hs; simp; omega
      have hB : B.size < s := by subst hs; simp; omega
      exact ih B.size hB rfl (ih A.size hA rfl pAB
        (pA.weaken (List.Subset.refl _) (List.Subset.refl _) (List.subset_cons_self _ _))) pB
    | imp A B =>
      obtain ⟨d₂⟩ := hp₂
      have hA : A.size < s := by subst hs; simp; omega
      have hB : B.size < s := by subst hs; simp; omega
      refine cut_imp_aux (fun h1 h2 ↦ ih A.size hA rfl h1 h2)
        (fun h1 h2 ↦ ih B.size hB rfl h1 h2) d₂ hp₁ (fun lf hlf ↦ List.mem_cons.mp hlf) ?_
      rw [biIntSeqLabels_cons_left]; exact Finset.subset_insert _ _
    | excl A B =>
      obtain ⟨d₁⟩ := hp₁
      have hA : A.size < s := by subst hs; simp; omega
      have hB : B.size < s := by subst hs; simp; omega
      refine cut_right_aux (Or.inr ⟨A, B, rfl⟩) (fun h_eq hr hp₂' pA pB ↦ ?_) d₁ hp₂
        (fun lf hlf ↦ List.mem_cons.mp hlf) ?_
      · cases h_eq
        exact ih B.size hB rfl (ih A.size hA rfl
          (pA.weaken (List.Subset.refl _) (List.Subset.refl _) subset_ins1)
          (invExclL_bridge hr hp₂')) pB
      · rw [biIntSeqLabels_cons_right]; exact Finset.subset_insert _ _

end PrivateCutHelpers

/-- Syntactic cut admissibility for `BiIntProves`: from `R, Γ ⇒ x : C, Δ` and `R, x : C, Γ ⇒ Δ`,
the cut-free labelled sequent calculus derives `R, Γ ⇒ Δ`. -/
theorem BiIntProves.cut {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x : L} {C : BiIntFormula V}
    (hp₁ : BiIntProves R Γ (⟨x, C⟩ :: Δ)) (hp₂ : BiIntProves R (⟨x, C⟩ :: Γ) Δ) :
    BiIntProves R Γ Δ :=
  cut_by_size C.size rfl hp₁ hp₂

/-- Syntactic cut admissibility from height-bounded derivations `BiIntProvesAt`. -/
theorem BiIntProvesAt.cut {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {h₁ h₂ : ℕ} {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x : L} {C : BiIntFormula V}
    (hp₁ : BiIntProvesAt h₁ R Γ (⟨x, C⟩ :: Δ))
    (hp₂ : BiIntProvesAt h₂ R (⟨x, C⟩ :: Γ) Δ) :
    BiIntProves R Γ Δ :=
  BiIntProves.cut hp₁.toBiIntProves hp₂.toBiIntProves

/-- Left formula persistence along `BiIntRelReach`: if `BiIntRelReach R x y` and `⟨x, A⟩ ∈ Γ`,
then `⟨y, A⟩` may be absorbed into `Γ` in `BiIntProves`. -/
theorem BiIntProves.monLeft {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x y : L} {A : BiIntFormula V}
    (hreach : BiIntRelReach R x y) (hx : ⟨x, A⟩ ∈ Γ)
    (hp : BiIntProves R (⟨y, A⟩ :: Γ) Δ) :
    BiIntProves R Γ Δ :=
  BiIntProves.cut (BiIntProves.genId hreach hx List.mem_cons_self) hp

/-- Right formula persistence along `BiIntRelReach`: if `BiIntRelReach R x y` and `⟨y, A⟩ ∈ Δ`,
then `⟨x, A⟩` may be absorbed into `Δ` in `BiIntProves`. -/
theorem BiIntProves.monRight {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    {x y : L} {A : BiIntFormula V}
    (hreach : BiIntRelReach R x y) (hy : ⟨y, A⟩ ∈ Δ)
    (hp : BiIntProves R Γ (⟨x, A⟩ :: Δ)) :
    BiIntProves R Γ Δ :=
  BiIntProves.cut hp (BiIntProves.genId hreach List.mem_cons_self hy)

/-! ### Kripke Soundness of Labelled Sequent Derivability -/

private lemma sound_fresh {L : Type w} {V : Type u} [DecidableEq L] {W : Type*}
    {le : W → W → Prop} {val : V → W → Prop} {R' : List (BiIntRelAtom L)}
    {Γ' Δ' : List (LabelledBiIntFormula L V)} {y : L} {A B : BiIntFormula V}
    {ρ : L → W} {w : W} (hz : y ∉ biIntSeqLabels R' Γ' Δ')
    (hR : ∀ a ∈ R', le (ρ a.src) (ρ a.dst))
    (hΓ : ∀ lf ∈ Γ', BiIntFormula.Forces le val (ρ lf.label) lf.formula)
    (hwA : BiIntFormula.Forces le val w A) (hnwB : ¬ BiIntFormula.Forces le val w B)
    {a₀ : BiIntRelAtom L}
    (ha₀ : le (Function.update ρ y w a₀.src) (Function.update ρ y w a₀.dst))
    (ih : ∀ ρ' : L → W, (∀ a ∈ a₀ :: R', le (ρ' a.src) (ρ' a.dst)) →
      (∀ lf ∈ ⟨y, A⟩ :: Γ', BiIntFormula.Forces le val (ρ' lf.label) lf.formula) →
      ∃ lf ∈ ⟨y, B⟩ :: Δ', BiIntFormula.Forces le val (ρ' lf.label) lf.formula) :
    ∃ lf ∈ Δ', BiIntFormula.Forces le val (ρ lf.label) lf.formula := by
  let ρ' : L → W := Function.update ρ y w
  have hR' : ∀ a ∈ a₀ :: R', le (ρ' a.src) (ρ' a.dst) := fun a ha ↦ by
    rcases List.mem_cons.mp ha with rfl | haR
    · exact ha₀
    · have hs : a.src ≠ y := fun h ↦ hz (h ▸ src_mem_biIntSeqLabels haR)
      have hd : a.dst ≠ y := fun h ↦ hz (h ▸ dst_mem_biIntSeqLabels haR)
      simpa [ρ', Function.update_of_ne hs, Function.update_of_ne hd] using hR a haR
  have hΓ' : ∀ lf ∈ ⟨y, A⟩ :: Γ', BiIntFormula.Forces le val (ρ' lf.label) lf.formula := by
    intro lf hlf; rcases List.mem_cons.mp hlf with rfl | hlfΓ
    · simp [ρ', hwA]
    · have hl : lf.label ≠ y := fun h ↦ hz (h ▸ label_mem_biIntSeqLabels_left hlfΓ)
      simpa [ρ', Function.update_of_ne hl] using hΓ lf hlfΓ
  obtain ⟨lf, hlf, hf⟩ := ih ρ' hR' hΓ'
  rcases List.mem_cons.mp hlf with rfl | hlfΔ
  · exact (hnwB (by simpa [ρ'] using hf)).elim
  · have hl : lf.label ≠ y := fun h ↦ hz (h ▸ label_mem_biIntSeqLabels_right hlfΔ)
    exact ⟨lf, hlfΔ, by simpa [ρ', Function.update_of_ne hl] using hf⟩

/-- Kripke soundness of `BiIntProves`: every cut-free derivable labelled sequent `R, Γ ⇒ Δ` is
valid on all preorder Kripke frames with upward-closed atomic valuations. -/
theorem BiIntProves.sound {L : Type w} {V : Type u} [DecidableEq L]
    {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
    (hp : BiIntProves R Γ Δ) : BiIntSequentValid R Γ Δ := by
  classical
  obtain ⟨d⟩ := hp
  rw [biIntSequentValid_iff]
  intro W le hrefl htrans val hval ρ hR hΓ
  induction d generalizing ρ with
  | id hx hy hreach => exact ⟨_, hy, (hΓ _ hx).mono hval (hreach.map_le le ρ hR)⟩
  | botL hx => exact False.elim (hΓ _ hx)
  | topR hy => exact ⟨_, hy, trivial⟩
  | andL hx _ ih =>
    obtain ⟨hA, hB⟩ := hΓ _ hx
    exact ih ρ hR fun lf hlf ↦ (List.mem_cons.mp hlf).elim (fun h ↦ h ▸ hA) fun h₁ ↦
      (List.mem_cons.mp h₁).elim (fun h ↦ h ▸ hB) (hΓ lf)
  | andR hy _ _ ih₁ ih₂ =>
    obtain ⟨lf₁, hlf₁, hf₁⟩ := ih₁ ρ hR hΓ
    rcases List.mem_cons.mp hlf₁ with rfl | hΔ₁
    · obtain ⟨lf₂, hlf₂, hf₂⟩ := ih₂ ρ hR hΓ
      rcases List.mem_cons.mp hlf₂ with rfl | hΔ₂
      · exact ⟨_, hy, ⟨hf₁, hf₂⟩⟩
      · exact ⟨lf₂, hΔ₂, hf₂⟩
    · exact ⟨lf₁, hΔ₁, hf₁⟩
  | orL hx _ _ ih₁ ih₂ =>
    exact (hΓ _ hx).elim
      (fun hA ↦ ih₁ ρ hR fun lf hlf ↦ (List.mem_cons.mp hlf).elim (fun h ↦ h ▸ hA) (hΓ lf))
      (fun hB ↦ ih₂ ρ hR fun lf hlf ↦ (List.mem_cons.mp hlf).elim (fun h ↦ h ▸ hB) (hΓ lf))
  | orR hy _ ih =>
    obtain ⟨lf, hlf, hf⟩ := ih ρ hR hΓ
    rcases List.mem_cons.mp hlf with rfl | h₁
    · exact ⟨_, hy, Or.inl hf⟩
    · rcases List.mem_cons.mp h₁ with rfl | h₂
      · exact ⟨_, hy, Or.inr hf⟩
      · exact ⟨lf, h₂, hf⟩
  | impL hx hreach _ _ ih₁ ih₂ =>
    obtain ⟨lf₁, hlf₁, hf₁⟩ := ih₁ ρ hR hΓ
    rcases List.mem_cons.mp hlf₁ with rfl | hΔ₁
    · have hB := hΓ _ hx _ (hreach.map_le le ρ hR) hf₁
      exact ih₂ ρ hR fun lf hlf ↦ (List.mem_cons.mp hlf).elim (fun h ↦ h ▸ hB) (hΓ lf)
    · exact ⟨lf₁, hΔ₁, hf₁⟩
  | @impR R' Γ' Δ' x y A B hy hz _ ih =>
    by_contra hnot
    have hnImp : ¬ BiIntFormula.Forces le val (ρ x) (A.imp B) := fun h ↦ hnot ⟨_, hy, h⟩
    rw [BiIntFormula.forces_imp] at hnImp; push Not at hnImp
    obtain ⟨w, hxw, hwA, hnwB⟩ := hnImp
    have hxy : x ≠ y := fun h ↦ hz (h ▸ label_mem_biIntSeqLabels_right hy)
    exact hnot (sound_fresh hz hR hΓ hwA hnwB
      (a₀ := ⟨x, y⟩) (by simp [Function.update_of_ne hxy, hxw]) ih)
  | @exclL R' Γ' Δ' x y A B hx hz _ ih =>
    obtain ⟨w, hwx, hwA, hnwB⟩ := hΓ _ hx
    have hxy : x ≠ y := fun h ↦ hz (h ▸ label_mem_biIntSeqLabels_left hx)
    exact sound_fresh hz hR hΓ hwA hnwB
      (a₀ := ⟨y, x⟩) (by simp [Function.update_of_ne hxy, hwx]) ih
  | @exclR R' Γ' Δ' x y A B hy hreach _ _ ih₁ ih₂ =>
    obtain ⟨lf₁, hlf₁, hf₁⟩ := ih₁ ρ hR hΓ
    rcases List.mem_cons.mp hlf₁ with rfl | hΔ₁
    · by_cases hB : BiIntFormula.Forces le val (ρ y) B
      · exact ih₂ ρ hR fun lf hlf ↦ (List.mem_cons.mp hlf).elim (fun h ↦ h ▸ hB) (hΓ lf)
      · exact ⟨_, hy, ⟨ρ y, hreach.map_le le ρ hR, hf₁, hB⟩⟩
    · exact ⟨lf₁, hΔ₁, hf₁⟩

/-! ### Translation from Rauszer's Hilbert Calculus into `BiIntProves` -/

section PrivateHilbertHelpers

variable {L : Type w} {V : Type u} [DecidableEq L]
  {R : List (BiIntRelAtom L)} {Γ Δ : List (LabelledBiIntFormula L V)}
  {x y : L} {A B : BiIntFormula V}

private theorem proves_impR [Infinite L] (hy : ⟨x, A.imp B⟩ ∈ Δ)
    (hf : ∀ z ∉ biIntSeqLabels R Γ Δ, BiIntProves (⟨x, z⟩ :: R) (⟨z, A⟩ :: Γ) (⟨z, B⟩ :: Δ)) :
    BiIntProves R Γ Δ :=
  let ⟨z, hz⟩ := Infinite.exists_notMem_finset (biIntSeqLabels R Γ Δ)
  let ⟨d⟩ := hf z hz; ⟨.impR hy hz d⟩

private theorem proves_exclL [Infinite L] (hx : ⟨x, A.excl B⟩ ∈ Γ)
    (hf : ∀ z ∉ biIntSeqLabels R Γ Δ, BiIntProves (⟨z, x⟩ :: R) (⟨z, A⟩ :: Γ) (⟨z, B⟩ :: Δ)) :
    BiIntProves R Γ Δ :=
  let ⟨z, hz⟩ := Infinite.exists_notMem_finset (biIntSeqLabels R Γ Δ)
  let ⟨d⟩ := hf z hz; ⟨.exclL hx hz d⟩

private theorem proves_impL (hx : ⟨x, A.imp B⟩ ∈ Γ) (hr : BiIntRelReach R x y)
    (hp₁ : BiIntProves R Γ (⟨y, A⟩ :: Δ)) (hp₂ : BiIntProves R (⟨y, B⟩ :: Γ) Δ) :
    BiIntProves R Γ Δ := let ⟨d₁⟩ := hp₁; let ⟨d₂⟩ := hp₂; ⟨.impL hx hr d₁ d₂⟩

private theorem proves_andL (hx : ⟨x, A.and B⟩ ∈ Γ)
    (hp : BiIntProves R (⟨x, A⟩ :: ⟨x, B⟩ :: Γ) Δ) : BiIntProves R Γ Δ :=
  let ⟨d⟩ := hp; ⟨.andL hx d⟩

private theorem proves_andR (hy : ⟨x, A.and B⟩ ∈ Δ)
    (hp₁ : BiIntProves R Γ (⟨x, A⟩ :: Δ)) (hp₂ : BiIntProves R Γ (⟨x, B⟩ :: Δ)) :
    BiIntProves R Γ Δ := let ⟨d₁⟩ := hp₁; let ⟨d₂⟩ := hp₂; ⟨.andR hy d₁ d₂⟩

private theorem proves_orL (hx : ⟨x, A.or B⟩ ∈ Γ)
    (hp₁ : BiIntProves R (⟨x, A⟩ :: Γ) Δ) (hp₂ : BiIntProves R (⟨x, B⟩ :: Γ) Δ) :
    BiIntProves R Γ Δ := let ⟨d₁⟩ := hp₁; let ⟨d₂⟩ := hp₂; ⟨.orL hx d₁ d₂⟩

private theorem proves_orR (hy : ⟨x, A.or B⟩ ∈ Δ)
    (hp : BiIntProves R Γ (⟨x, A⟩ :: ⟨x, B⟩ :: Δ)) : BiIntProves R Γ Δ :=
  let ⟨d⟩ := hp; ⟨.orR hy d⟩

private theorem proves_exclR (hy : ⟨x, A.excl B⟩ ∈ Δ) (hr : BiIntRelReach R y x)
    (hp₁ : BiIntProves R Γ (⟨y, A⟩ :: Δ)) (hp₂ : BiIntProves R (⟨y, B⟩ :: Γ) Δ) :
    BiIntProves R Γ Δ := let ⟨d₁⟩ := hp₁; let ⟨d₂⟩ := hp₂; ⟨.exclR hy hr d₁ d₂⟩

end PrivateHilbertHelpers

/-- Every theorem `BiIntProvable φ` of Rauszer's Hilbert calculus is cut-free derivable in
`BiIntProves` at any root world label `x₀ : L`. -/
theorem BiIntProvable.toBiIntProves {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    (x₀ : L) {φ : BiIntFormula V} (h : BiIntProvable φ) :
    BiIntProves ([] : List (BiIntRelAtom L)) [] [⟨x₀, φ⟩] := by
  induction h generalizing x₀ with
  | mp _ _ ih₁ ih₂ =>
    exact BiIntProves.cut
      ((ih₂ x₀).weaken (List.Subset.refl _) (List.Subset.refl _) subset_ins1)
      (invImpR_bridge (BiIntRelReach.refl [] x₀) (ih₁ x₀))
  | @res φ ψ χ _ ih =>
    refine proves_impR List.mem_cons_self fun y _ ↦ proves_exclL List.mem_cons_self fun z _ ↦ ?_
    obtain ⟨d₀⟩ := invImpR_bridge (BiIntRelReach.refl [] z) (ih z)
    have p_wk : BiIntProves [⟨z, y⟩, ⟨x₀, y⟩] [⟨z, φ⟩, ⟨y, φ.excl ψ⟩]
        [⟨z, χ⟩, ⟨z, ψ⟩, ⟨y, χ⟩, ⟨x₀, (φ.excl ψ).imp χ⟩] :=
      (BiIntProvesAt.invOrR ⟨d₀, le_rfl⟩).toBiIntProves.weaken (by intro _ ha; cases ha)
        (by intro lf hlf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
            subst hlf; exact List.mem_cons_self)
        (by intro lf hlf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf ⊢; tauto)
    exact BiIntProves.monRight (BiIntRelReach.single List.mem_cons_self)
      (List.mem_cons_of_mem _ List.mem_cons_self) p_wk
  | coNec _ ih =>
    rw [BiIntFormula.neg_def]
    refine proves_impR List.mem_cons_self fun y _ ↦ proves_exclL List.mem_cons_self fun z _ ↦ ?_
    exact (ih z).weaken (by intro _ ha; cases ha) (by intro _ hlf; cases hlf)
      (by intro lf hlf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
          subst hlf; exact List.mem_cons_self)
  | axTop => exact ⟨.topR List.mem_cons_self⟩
  | axI1 _ _ =>
    refine proves_impR List.mem_cons_self fun y _ ↦ proves_impR List.mem_cons_self fun z _ ↦ ?_
    exact BiIntProves.genId (BiIntRelReach.single List.mem_cons_self)
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  | axI2 _ _ _ =>
    refine proves_impR List.mem_cons_self fun y _ ↦ proves_impR List.mem_cons_self fun z _ ↦
      proves_impR List.mem_cons_self fun w _ ↦ ?_
    have hzw : BiIntRelReach [⟨z, w⟩, ⟨y, z⟩, ⟨x₀, y⟩] z w :=
      BiIntRelReach.single List.mem_cons_self
    have hyw := BiIntRelReach.trans
      (BiIntRelReach.single (List.mem_cons_of_mem _ List.mem_cons_self)) hzw
    refine proves_impL (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hyw
      (BiIntProves.genId (BiIntRelReach.refl _ w) List.mem_cons_self List.mem_cons_self) ?_
    refine proves_impL (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hzw
      (BiIntProves.genId (BiIntRelReach.refl _ w)
        (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self) ?_
    exact proves_impL (List.mem_cons_of_mem _ List.mem_cons_self) (BiIntRelReach.refl _ w)
      (BiIntProves.genId (BiIntRelReach.refl _ w) List.mem_cons_self List.mem_cons_self)
      (BiIntProves.genId (BiIntRelReach.refl _ w) List.mem_cons_self List.mem_cons_self)
  | axC1 _ _ =>
    refine proves_impR List.mem_cons_self fun y _ ↦ proves_andL List.mem_cons_self ?_
    exact BiIntProves.genId (BiIntRelReach.refl _ y) List.mem_cons_self List.mem_cons_self
  | axC2 _ _ =>
    refine proves_impR List.mem_cons_self fun y _ ↦ proves_andL List.mem_cons_self ?_
    exact BiIntProves.genId (BiIntRelReach.refl _ y)
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  | axC3 _ _ =>
    refine proves_impR List.mem_cons_self fun y _ ↦ proves_impR List.mem_cons_self fun z _ ↦ ?_
    exact proves_andR List.mem_cons_self
      (BiIntProves.genId (BiIntRelReach.single List.mem_cons_self)
        (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
      (BiIntProves.genId (BiIntRelReach.refl _ z) List.mem_cons_self List.mem_cons_self)
  | axD1 _ _ =>
    refine proves_impR List.mem_cons_self fun y _ ↦ proves_orR List.mem_cons_self ?_
    exact BiIntProves.genId (BiIntRelReach.refl _ y) List.mem_cons_self List.mem_cons_self
  | axD2 _ _ =>
    refine proves_impR List.mem_cons_self fun y _ ↦ proves_orR List.mem_cons_self ?_
    exact BiIntProves.genId (BiIntRelReach.refl _ y)
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  | axD3 _ _ _ =>
    refine proves_impR List.mem_cons_self fun y _ ↦ proves_impR List.mem_cons_self fun z _ ↦
      proves_impR List.mem_cons_self fun w _ ↦ proves_orL List.mem_cons_self ?_ ?_
    · have hyw : BiIntRelReach [⟨z, w⟩, ⟨y, z⟩, ⟨x₀, y⟩] y w := BiIntRelReach.trans
        (BiIntRelReach.single (List.mem_cons_of_mem _ List.mem_cons_self))
        (BiIntRelReach.single List.mem_cons_self)
      exact proves_impL (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        hyw (BiIntProves.genId (BiIntRelReach.refl _ w) List.mem_cons_self List.mem_cons_self)
        (BiIntProves.genId (BiIntRelReach.refl _ w) List.mem_cons_self List.mem_cons_self)
    · exact proves_impL (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (BiIntRelReach.single List.mem_cons_self)
        (BiIntProves.genId (BiIntRelReach.refl _ w) List.mem_cons_self List.mem_cons_self)
        (BiIntProves.genId (BiIntRelReach.refl _ w) List.mem_cons_self List.mem_cons_self)
  | axEFQ _ => exact proves_impR List.mem_cons_self fun _ _ ↦ ⟨.botL List.mem_cons_self⟩
  | axE1 _ _ =>
    refine proves_impR List.mem_cons_self fun y _ ↦ proves_orR List.mem_cons_self ?_
    exact proves_exclR (List.mem_cons_of_mem _ List.mem_cons_self) (BiIntRelReach.refl _ y)
      (BiIntProves.genId (BiIntRelReach.refl _ y) List.mem_cons_self List.mem_cons_self)
      (BiIntProves.genId (BiIntRelReach.refl _ y) List.mem_cons_self List.mem_cons_self)
  | axE2 _ _ =>
    refine proves_impR List.mem_cons_self fun y _ ↦ proves_exclL List.mem_cons_self fun z _ ↦ ?_
    exact BiIntProves.genId (BiIntRelReach.single List.mem_cons_self)
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  | axE3 _ =>
    rw [BiIntFormula.neg_def]
    refine proves_impR List.mem_cons_self fun y _ ↦ proves_exclL List.mem_cons_self fun z _ ↦ ?_
    exact BiIntProves.genId (BiIntRelReach.refl _ z) List.mem_cons_self List.mem_cons_self

/-! ### Rauszer Prime-Theory Completeness and Calculus Equivalence -/

section PrivateCompletenessHelpers

variable {V : Type u}

private theorem conjList_imp_mem {l : List (BiIntFormula V)} {a : BiIntFormula V} (ha : a ∈ l) :
    BiIntProvable ((BiIntFormula.conjList l).imp a) := by
  induction l with
  | nil => cases ha
  | cons φ tl ih =>
    rcases tl with _ | ⟨_, _⟩
    · simp only [List.mem_singleton] at ha; subst ha; exact .imp_refl a
    · exact (List.mem_cons.mp ha).elim (fun h ↦ h ▸ .axC1 a _) fun htl ↦
        .imp_trans (.axC2 φ _) (ih htl)

private theorem imp_conjList {χ : BiIntFormula V} {l : List (BiIntFormula V)}
    (h : ∀ a ∈ l, BiIntProvable (χ.imp a)) : BiIntProvable (χ.imp (BiIntFormula.conjList l)) := by
  induction l with
  | nil => exact .imp_top χ
  | cons φ tl ih =>
    rcases tl with _ | ⟨_, _⟩
    · exact h φ List.mem_cons_self
    · exact .mp (.mp (.axI2 χ _ _) (.imp_trans (h φ List.mem_cons_self) (.axC3 φ _)))
        (ih fun a ha ↦ h a (List.mem_cons_of_mem _ ha))

private theorem mem_imp_disjList {l : List (BiIntFormula V)} {b : BiIntFormula V} (hb : b ∈ l) :
    BiIntProvable (b.imp (BiIntFormula.disjList l)) := by
  induction l with
  | nil => cases hb
  | cons φ tl ih =>
    rcases tl with _ | ⟨_, _⟩
    · simp only [List.mem_singleton] at hb; subst hb; exact .imp_refl b
    · exact (List.mem_cons.mp hb).elim (fun h ↦ h ▸ .axD1 b _) fun htl ↦
        .imp_trans (ih htl) (.axD2 φ _)

private theorem disjList_imp {χ : BiIntFormula V} {l : List (BiIntFormula V)}
    (h : ∀ b ∈ l, BiIntProvable (b.imp χ)) : BiIntProvable ((BiIntFormula.disjList l).imp χ) := by
  induction l with
  | nil => exact .axEFQ χ
  | cons φ tl ih =>
    rcases tl with _ | ⟨_, _⟩
    · exact h φ List.mem_cons_self
    · exact .mp (.mp (.axD3 φ _ χ) (h φ List.mem_cons_self))
        (ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb))

private def SetPairDerivable (T Δ : Set (BiIntFormula V)) : Prop :=
  ∃ L₁ L₂ : List (BiIntFormula V), (∀ a ∈ L₁, a ∈ T) ∧ (∀ b ∈ L₂, b ∈ Δ) ∧
    BiIntProvable ((BiIntFormula.conjList L₁).imp (BiIntFormula.disjList L₂))

private theorem uninsert_left {U Δ : Set (BiIntFormula V)} {φ : BiIntFormula V}
    (h : SetPairDerivable (insert φ U) Δ) :
    ∃ M₁ L₂ : List (BiIntFormula V), (∀ a ∈ M₁, a ∈ U) ∧ (∀ b ∈ L₂, b ∈ Δ) ∧
      BiIntProvable ((BiIntFormula.conjList M₁).imp (φ.imp (BiIntFormula.disjList L₂))) := by
  classical
  obtain ⟨L₁, L₂, hL₁, hL₂, hp⟩ := h
  let M₁ := L₁.filter (· ≠ φ)
  have hM₁ : ∀ a ∈ M₁, a ∈ U := fun a ha ↦ by
    obtain ⟨ha₁, hne⟩ := List.mem_filter.mp ha
    exact (Set.mem_insert_iff.mp (hL₁ a ha₁)).resolve_left (of_decide_eq_true hne)
  have hand : BiIntProvable ((φ.and (BiIntFormula.conjList M₁)).imp (BiIntFormula.conjList L₁)) :=
    imp_conjList fun a ha ↦ by
      by_cases hφ : a = φ
      · subst hφ; exact .axC1 a _
      · exact .imp_trans (.axC2 φ _)
          (conjList_imp_mem (List.mem_filter.mpr ⟨ha, decide_eq_true hφ⟩))
  have hcur := BiIntProvable.imp_trans (.mp (.imp_swap φ (BiIntFormula.conjList M₁) _)
    (.axC3 φ (BiIntFormula.conjList M₁))) (.imp_suffix φ (.imp_trans hand hp))
  exact ⟨M₁, L₂, hM₁, hL₂, hcur⟩

private theorem uninsert_right {U Δ : Set (BiIntFormula V)} {φ : BiIntFormula V}
    (h : SetPairDerivable U (insert φ Δ)) :
    ∃ L₁ M₂ : List (BiIntFormula V), (∀ a ∈ L₁, a ∈ U) ∧ (∀ b ∈ M₂, b ∈ Δ) ∧
      BiIntProvable ((BiIntFormula.conjList L₁).imp (φ.or (BiIntFormula.disjList M₂))) := by
  classical
  obtain ⟨L₁, L₂, hL₁, hL₂, hp⟩ := h
  let M₂ := L₂.filter (· ≠ φ)
  have hM₂ : ∀ b ∈ M₂, b ∈ Δ := fun b hb ↦ by
    obtain ⟨hb₂, hne⟩ := List.mem_filter.mp hb
    exact (Set.mem_insert_iff.mp (hL₂ b hb₂)).resolve_left (of_decide_eq_true hne)
  have hor : BiIntProvable ((BiIntFormula.disjList L₂).imp (φ.or (BiIntFormula.disjList M₂))) :=
    disjList_imp fun b hb ↦ by
      by_cases hφ : b = φ
      · subst hφ; exact .axD1 b _
      · exact .imp_trans (mem_imp_disjList (List.mem_filter.mpr ⟨hb, decide_eq_true hφ⟩))
          (.axD2 φ _)
  exact ⟨L₁, M₂, hL₁, hM₂, .imp_trans hp hor⟩

private structure PrimeTheory (V : Type u) : Type u where
  carrier : Set (BiIntFormula V)
  not_bot : .bot ∉ carrier
  mem_top : .top ∈ carrier
  closed_imp : ∀ {φ ψ : BiIntFormula V}, BiIntProvable (φ.imp ψ) → φ ∈ carrier → ψ ∈ carrier
  closed_and : ∀ {φ ψ : BiIntFormula V}, φ ∈ carrier → ψ ∈ carrier → φ.and ψ ∈ carrier
  prime_or : ∀ {φ ψ : BiIntFormula V}, φ.or ψ ∈ carrier → φ ∈ carrier ∨ ψ ∈ carrier

private theorem chain_list_mem {α : Type*} {c : Set (Set α)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    ∀ l : List α, (∀ a ∈ l, a ∈ ⋃₀ c) → ∃ U ∈ c, ∀ a ∈ l, a ∈ U
  | [], _ => let ⟨U, hU⟩ := hne; ⟨U, hU, fun _ h ↦ nomatch h⟩
  | a :: tl, hl => by
    obtain ⟨U₁, hU₁, ha⟩ := Set.mem_sUnion.mp (hl a List.mem_cons_self)
    obtain ⟨U₂, hU₂, htl⟩ := chain_list_mem hc hne tl fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)
    rcases hc.total hU₁ hU₂ with h12 | h21
    · exact ⟨U₂, hU₂, fun b hb ↦ (List.mem_cons.mp hb).elim (fun h ↦ h ▸ h12 ha) (htl b)⟩
    · exact ⟨U₁, hU₁, fun b hb ↦ (List.mem_cons.mp hb).elim (fun h ↦ h ▸ ha) fun h ↦ h21 (htl b h)⟩

private theorem prime_extension {T Δ : Set (BiIntFormula V)} (hnd : ¬ SetPairDerivable T Δ) :
    ∃ u : PrimeTheory V, T ⊆ u.carrier ∧ Disjoint u.carrier Δ := by
  let S : Set (Set (BiIntFormula V)) := {U | T ⊆ U ∧ ¬ SetPairDerivable U Δ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc hne
    refine ⟨⋃₀ c, ⟨?_, fun ⟨L₁, L₂, hL₁, hL₂, hp⟩ ↦ ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨U₀, hU₀⟩ := hne
      exact Set.Subset.trans (hcS hU₀).1 (Set.subset_sUnion_of_mem hU₀)
    · obtain ⟨U, hU, hLU⟩ := chain_list_mem hc hne L₁ hL₁
      exact (hcS hU).2 ⟨L₁, L₂, hLU, hL₂, hp⟩
  obtain ⟨M, hTM, hmax⟩ := zorn_subset_nonempty S hchain T ⟨Set.Subset.rfl, hnd⟩
  have hMnd : ¬ SetPairDerivable M Δ := hmax.prop.2
  have mem_of_not_der : ∀ {φ}, ¬ SetPairDerivable (insert φ M) Δ → φ ∈ M := fun {φ} h1 ↦ by
    have heq := hmax.eq_of_le ⟨Set.Subset.trans hTM (Set.subset_insert φ M), h1⟩
      (Set.subset_insert φ M)
    exact heq ▸ Set.mem_insert φ M
  have closed_list : ∀ {L₁ : List (BiIntFormula V)} {ψ}, (∀ a ∈ L₁, a ∈ M) →
      BiIntProvable ((BiIntFormula.conjList L₁).imp ψ) → ψ ∈ M := fun {L₁ ψ} hL₁ hp ↦
    mem_of_not_der fun h1 ↦ by
      obtain ⟨M₁, L₂, hM₁, hL₂, hcur⟩ := uninsert_left h1
      have hsub₁ : BiIntProvable
          ((BiIntFormula.conjList (L₁ ++ M₁)).imp (BiIntFormula.conjList L₁)) :=
        imp_conjList fun a ha ↦ conjList_imp_mem (List.mem_append_left M₁ ha)
      have hsub₂ : BiIntProvable
          ((BiIntFormula.conjList (L₁ ++ M₁)).imp (BiIntFormula.conjList M₁)) :=
        imp_conjList fun a ha ↦ conjList_imp_mem (List.mem_append_right L₁ ha)
      exact hMnd ⟨L₁ ++ M₁, L₂, fun a ha ↦ (List.mem_append.mp ha).elim (hL₁ a) (hM₁ a), hL₂,
        .mp (.mp (.axI2 _ ψ _) (.imp_trans hsub₂ hcur)) (.imp_trans hsub₁ hp)⟩
  refine ⟨⟨M, fun hb ↦ hMnd ⟨[.bot], [], by simp [hb], by simp, .imp_refl .bot⟩,
    closed_list (L₁ := []) (by simp) (.imp_refl .top),
    fun hp hφ ↦ closed_list (L₁ := [_]) (by simp [hφ]) hp,
    fun hφ hψ ↦ closed_list (L₁ := [_, _])
      (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> assumption) (.imp_refl _),
    fun {φ ψ} hor ↦ ?_⟩, hTM, Set.disjoint_left.mpr fun φ hM hΔ ↦
      hMnd ⟨[φ], [φ], by simp [hM], by simp [hΔ], .imp_refl φ⟩⟩
  by_contra hnot; push Not at hnot; obtain ⟨hnφ, hnψ⟩ := hnot
  obtain ⟨M₁, L₂, hM₁, hL₂, h₁⟩ := uninsert_left (Classical.not_not.mp (mt mem_of_not_der hnφ))
  obtain ⟨M₂, K₂, hM₂, hK₂, h₂⟩ := uninsert_left (Classical.not_not.mp (mt mem_of_not_der hnψ))
  let N₁ := (φ.or ψ) :: (M₁ ++ M₂)
  let N₂ := L₂ ++ K₂
  have hN₁ : ∀ a ∈ N₁, a ∈ M := fun a ha ↦ (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hor) fun hm ↦
    (List.mem_append.mp hm).elim (hM₁ a) (hM₂ a)
  have hN₂ : ∀ b ∈ N₂, b ∈ Δ := fun b hb ↦ (List.mem_append.mp hb).elim (hL₂ b) (hK₂ b)
  have wk₁ : BiIntProvable ((BiIntFormula.conjList N₁).imp (φ.imp (BiIntFormula.disjList N₂))) :=
    .imp_trans (.imp_trans (imp_conjList fun a ha ↦ conjList_imp_mem
      (List.mem_cons_of_mem _ (List.mem_append_left M₂ ha))) h₁)
      (.imp_suffix φ (disjList_imp fun b hb ↦ mem_imp_disjList (List.mem_append_left K₂ hb)))
  have wk₂ : BiIntProvable ((BiIntFormula.conjList N₁).imp (ψ.imp (BiIntFormula.disjList N₂))) :=
    .imp_trans (.imp_trans (imp_conjList fun a ha ↦ conjList_imp_mem
      (List.mem_cons_of_mem _ (List.mem_append_right M₁ ha))) h₂)
      (.imp_suffix ψ (disjList_imp fun b hb ↦ mem_imp_disjList (List.mem_append_right L₂ hb)))
  have hd3 := BiIntProvable.mp (.mp (.axI2 _ _ _) (.imp_trans wk₁ (.axD3 φ ψ _))) wk₂
  exact hMnd ⟨N₁, N₂, hN₁, hN₂,
    .mp (.mp (.axI2 _ (φ.or ψ) _) hd3) (conjList_imp_mem List.mem_cons_self)⟩

private theorem mem_conjList_prime (w : PrimeTheory V) :
    ∀ {l : List (BiIntFormula V)}, (∀ a ∈ l, a ∈ w.carrier) → BiIntFormula.conjList l ∈ w.carrier
  | [], _ => w.mem_top
  | [φ], hl => hl φ List.mem_cons_self
  | φ :: _ :: _, hl =>
    w.closed_and (hl φ List.mem_cons_self)
      (mem_conjList_prime w fun a ha ↦ hl a (List.mem_cons_of_mem _ ha))

private theorem exists_of_disjList_prime (w : PrimeTheory V) :
    ∀ {l : List (BiIntFormula V)}, BiIntFormula.disjList l ∈ w.carrier → ∃ b ∈ l, b ∈ w.carrier
  | [], h => (w.not_bot h).elim
  | [φ], h => ⟨φ, List.mem_cons_self, h⟩
  | φ :: _ :: _, h => by
    rcases w.prime_or h with hφ | htl
    · exact ⟨φ, List.mem_cons_self, hφ⟩
    · obtain ⟨b, hb, hbw⟩ := exists_of_disjList_prime w htl
      exact ⟨b, List.mem_cons_of_mem _ hb, hbw⟩

private theorem can_truth_iff (w : PrimeTheory V) (ψ : BiIntFormula V) :
    BiIntFormula.Forces (fun u₁ u₂ : PrimeTheory V ↦ u₁.carrier ⊆ u₂.carrier)
      (fun v u ↦ .var v ∈ u.carrier) w ψ ↔ ψ ∈ w.carrier := by
  induction ψ generalizing w with
  | var _ => rfl
  | top => exact ⟨fun _ ↦ w.mem_top, fun _ ↦ trivial⟩
  | bot => exact ⟨False.elim, fun h ↦ (w.not_bot h).elim⟩
  | and A B ihA ihB =>
    exact ⟨fun ⟨hA, hB⟩ ↦ w.closed_and ((ihA w).mp hA) ((ihB w).mp hB),
      fun h ↦ ⟨(ihA w).mpr (w.closed_imp (.axC1 A B) h),
        (ihB w).mpr (w.closed_imp (.axC2 A B) h)⟩⟩
  | or A B ihA ihB =>
    exact ⟨fun h ↦ h.elim (fun hA ↦ w.closed_imp (.axD1 A B) ((ihA w).mp hA))
      (fun hB ↦ w.closed_imp (.axD2 A B) ((ihB w).mp hB)),
      fun h ↦ (w.prime_or h).imp (ihA w).mpr (ihB w).mpr⟩
  | imp A B ihA ihB =>
    refine ⟨fun h ↦ ?_, fun h u hwu hA ↦ ?_⟩
    · by_contra hnAB
      have hnd : ¬ SetPairDerivable (insert A w.carrier) {B} := fun hder ↦ by
        obtain ⟨M₁, L₂, hM₁, hL₂, hcur⟩ := uninsert_left hder
        have hB : BiIntProvable ((BiIntFormula.disjList L₂).imp B) :=
          disjList_imp fun b hb ↦ (Set.mem_singleton_iff.mp (hL₂ b hb)) ▸ .imp_refl B
        exact hnAB (w.closed_imp (.imp_trans hcur (.imp_suffix A hB)) (mem_conjList_prime w hM₁))
      obtain ⟨u, hwu, hdisj⟩ := prime_extension hnd
      have hAu : A ∈ u.carrier := hwu (Set.mem_insert A w.carrier)
      have hnBu : B ∉ u.carrier := Set.disjoint_right.mp hdisj (Set.mem_singleton B)
      exact hnBu ((ihB u).mp (h u (Set.Subset.trans (Set.subset_insert A w.carrier) hwu)
        ((ihA u).mpr hAu)))
    · have hmp : BiIntProvable (((A.imp B).and A).imp B) :=
        .mp (.mp (.axI2 _ A B) (.axC1 (A.imp B) A)) (.axC2 (A.imp B) A)
      exact (ihB u).mpr (u.closed_imp hmp (u.closed_and (hwu h) ((ihA u).mp hA)))
  | excl A B ihA ihB =>
    refine ⟨fun ⟨u, huw, hA, hnB⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases u.prime_or (u.closed_imp (.axE1 A B) ((ihA u).mp hA)) with hB | hex
      · exact (hnB ((ihB u).mpr hB)).elim
      · exact huw hex
    · have hnd : ¬ SetPairDerivable {A} (insert B w.carrierᶜ) := fun hder ↦ by
        obtain ⟨L₁, M₂, hL₁, hM₂, hor⟩ := uninsert_right hder
        have hA_imp : BiIntProvable (A.imp (BiIntFormula.conjList L₁)) :=
          imp_conjList fun a ha ↦ (Set.mem_singleton_iff.mp (hL₁ a ha)) ▸ .imp_refl A
        have hres : BiIntProvable ((A.excl B).imp (BiIntFormula.disjList M₂)) :=
          .res (.imp_trans hA_imp hor)
        obtain ⟨c, hcM, hcw⟩ := exists_of_disjList_prime w (w.closed_imp hres h)
        exact hM₂ c hcM hcw
      obtain ⟨u, hAu, hdisj⟩ := prime_extension hnd
      have huw : u.carrier ⊆ w.carrier := fun χ hχ ↦ by
        by_contra hnw; exact Set.disjoint_left.mp hdisj hχ (Set.mem_insert_of_mem B hnw)
      have hnBu : B ∉ u.carrier := fun hBu ↦
        Set.disjoint_left.mp hdisj hBu (Set.mem_insert B w.carrierᶜ)
      exact ⟨u, huw, (ihA u).mpr (hAu (Set.mem_singleton A)), fun hB ↦ hnBu ((ihB u).mp hB)⟩

end PrivateCompletenessHelpers

/-- Rauszer Kripke completeness: every globally Kripke-valid bi-intuitionistic formula `φ.Valid`
is provable in Rauszer's Hilbert calculus `BiIntProvable`. -/
theorem BiIntProvable.of_valid {V : Type u} {φ : BiIntFormula V} (h : φ.Valid) :
    BiIntProvable φ := by
  by_contra hn
  have hnd : ¬ SetPairDerivable ∅ {φ} := fun ⟨L₁, L₂, hL₁, hL₂, hp⟩ ↦ by
    have hL₁_nil : L₁ = [] := by
      cases L₁ with
      | nil => rfl
      | cons a _ => exact (hL₁ a List.mem_cons_self).elim
    subst hL₁_nil
    have hφ : BiIntProvable ((BiIntFormula.disjList L₂).imp φ) :=
      disjList_imp fun b hb ↦ (Set.mem_singleton_iff.mp (hL₂ b hb)) ▸ .imp_refl φ
    exact hn (.mp (.imp_trans hp hφ) .axTop)
  obtain ⟨w, _, hdisj⟩ := prime_extension hnd
  have hnw : φ ∉ w.carrier := Set.disjoint_right.mp hdisj (Set.mem_singleton φ)
  have hrefl : ∀ u : PrimeTheory V, u.carrier ⊆ u.carrier := fun _ ↦ Set.Subset.rfl
  have htrans : ∀ u₁ u₂ u₃ : PrimeTheory V,
      u₁.carrier ⊆ u₂.carrier → u₂.carrier ⊆ u₃.carrier → u₁.carrier ⊆ u₃.carrier :=
    fun _ _ _ ↦ Set.Subset.trans
  have hforc := h.forces (fun u₁ u₂ : PrimeTheory V ↦ u₁.carrier ⊆ u₂.carrier) hrefl htrans
    (fun v u ↦ .var v ∈ u.carrier) (fun _ _ _ h12 hv ↦ h12 hv) w
  exact hnw ((can_truth_iff w φ).mp hforc)

/-- Equivalence between Rauszer Hilbert provability `BiIntProvable φ` and global Kripke validity
`φ.Valid`. -/
theorem biIntProvable_iff_valid {V : Type u} {φ : BiIntFormula V} :
    BiIntProvable φ ↔ φ.Valid :=
  ⟨BiIntProvable.sound, BiIntProvable.of_valid⟩

private theorem forces_ulift_gen_iff {V : Type u} {W : Type u}
    (le : W → W → Prop) (val : V → W → Prop) (x : ULift.{w, u} W) (φ : BiIntFormula V) :
    BiIntFormula.Forces (fun a b : ULift.{w, u} W ↦ le a.down b.down)
      (fun v a ↦ val v a.down) x φ ↔ BiIntFormula.Forces le val x.down φ := by
  induction φ generalizing x with
  | var _ | top | bot => rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ x) (ih₂ x)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ x) (ih₂ x)
  | imp _ _ ih₁ ih₂ =>
    exact ⟨fun h v hxv hvφ ↦ (ih₂ ⟨v⟩).mp (h ⟨v⟩ hxv ((ih₁ ⟨v⟩).mpr hvφ)),
      fun h v hxv hvφ ↦ (ih₂ v).mpr (h v.down hxv ((ih₁ v).mp hvφ))⟩
  | excl _ _ ih₁ ih₂ =>
    exact ⟨fun ⟨v, hvx, hvφ, hnψ⟩ ↦ ⟨v.down, hvx, (ih₁ v).mp hvφ, fun h ↦ hnψ ((ih₂ v).mpr h)⟩,
      fun ⟨v, hvx, hvφ, hnψ⟩ ↦ ⟨⟨v⟩, hvx, (ih₁ ⟨v⟩).mpr hvφ, fun h ↦ hnψ ((ih₂ ⟨v⟩).mp h)⟩⟩

/-- Every singleton-succedent cut-free labelled sequent theorem `∅, ∅ ⇒ [x₀ : φ]` is provable in
Rauszer's Hilbert calculus `BiIntProvable`. -/
theorem BiIntProves.toBiIntProvable {L : Type w} {V : Type u} [DecidableEq L]
    {x₀ : L} {φ : BiIntFormula V}
    (h : BiIntProves ([] : List (BiIntRelAtom L)) [] [⟨x₀, φ⟩]) :
    BiIntProvable φ := by
  refine BiIntProvable.of_valid (BiIntFormula.valid_iff.mpr ?_)
  intro W le hrefl htrans val hval w₀
  let le' : ULift.{w, u} W → ULift.{w, u} W → Prop := fun a b ↦ le a.down b.down
  have hrefl' : Std.Refl le' := ⟨fun a ↦ Std.Refl.refl a.down⟩
  have htrans' : IsTrans (ULift.{w, u} W) le' :=
    ⟨fun _ _ _ hab hbc ↦ IsTrans.trans _ _ _ hab hbc⟩
  have hval' : ∀ v x y, le' x y → val v x.down → val v y.down := fun v _ _ ↦ hval v _ _
  obtain ⟨lf, hmem, hforc⟩ := (biIntSequentValid_iff.mp h.sound) (ULift.{w, u} W) le'
    (fun v a ↦ val v a.down) hval' (fun _ ↦ ⟨w₀⟩) (fun _ ha ↦ nomatch ha)
    (fun _ hlf ↦ nomatch hlf)
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact (forces_ulift_gen_iff le val ⟨w₀⟩ φ).mp hforc

/-- Equivalence between singleton-succedent cut-free labelled sequent derivability and Rauszer
Hilbert provability over any infinite world-label carrier `L`. -/
theorem biIntProves_singleton_iff_biIntProvable {L : Type w} {V : Type u}
    [DecidableEq L] [Infinite L] {x₀ : L} {φ : BiIntFormula V} :
    BiIntProves ([] : List (BiIntRelAtom L)) [] [⟨x₀, φ⟩] ↔ BiIntProvable φ :=
  ⟨BiIntProves.toBiIntProvable, BiIntProvable.toBiIntProves x₀⟩

/-! ### Separation and Derivability Witnesses -/

/-- Non-classicality witness for `BiIntProves`: excluded middle `var v ∨ ¬ var v` is not cut-free
derivable at root label `0 : ℕ`. -/
theorem not_biIntProves_em_nat {V : Type u} (v : V) :
    ¬ BiIntProves ([] : List (BiIntRelAtom ℕ)) []
      [⟨0, (BiIntFormula.var v).or (BiIntFormula.var v).neg⟩] :=
  fun h ↦ not_biIntProvable_em v h.toBiIntProvable

/-- Co-intuitionistic bridge witness for `BiIntProves`: `(A ⥽ B) → ∼(A → B)` is cut-free
derivable at any root world label `x₀ : L`. -/
theorem biIntProves_excl_imp_coNeg_imp {L : Type w} {V : Type u} [DecidableEq L] [Infinite L]
    (x₀ : L) (A B : BiIntFormula V) :
    BiIntProves ([] : List (BiIntRelAtom L)) [] [⟨x₀, (A.excl B).imp (A.imp B).coNeg⟩] :=
  (BiIntProvable.excl_imp_coNeg_imp A B).toBiIntProves x₀

end PaperLib.BiIntLogic
