module

public import Mathlib.Data.Finset.Basic
public import Mathlib.ModelTheory.ElementaryMaps

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.ModelTheory.Satisfiability

/-!
# Self-Contained Omega-Chain Type-Realizing Elementary Extensions

This module provides a self-contained construction, using standard Lean axioms, of an elementary
extension of any nonempty first-order structure that realizes every finitely satisfiable finitary
type over the image of the base structure together with any finite set of additional parameters.

## Main definitions

* `PaperLib.FirstOrder.Language.RealizesTypesOverBaseUnionFinite`: Predicate expressing that an
  `L`-structure realizes every finitely satisfiable `m`-type over `B ∪ F` for every finite subset
  `F`.

## Main results

* `PaperLib.FirstOrder.Language.RealizesTypesOverBaseUnionFinite.realize_of_subset`: Realization
  of finitely satisfiable types over any subset of `B ∪ F` indexed by an arbitrary finite variable
  type.
* `PaperLib.FirstOrder.Language.RealizesTypesOverBaseUnionFinite.reduct`: Preservation under
  language reducts.
* `PaperLib.FirstOrder.Language.exists_elementaryEmbedding_realize_over_base_union_finite`: Every
  nonempty `L`-structure in `Type (max u v)` admits an elementary embedding into an `L`-structure
  in the same universe realizing all finitely satisfiable finitary types over the image of the base
  structure union any finite set.

## References

* C. C. Chang and H. J. Keisler, *Model Theory*, 3rd ed., North-Holland, 1990, Chapter 5.
-/

public section

open FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

universe u v u' v' w

/-- An `L`-structure `M` satisfies `RealizesTypesOverBaseUnionFinite L B` if for every finite
subset `F ⊆ M` and every `m : ℕ`, every finitely satisfiable set of `L[[B ∪ F]]`-formulas in
`Fin m` is realized in `M`. -/
def RealizesTypesOverBaseUnionFinite (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (B : Set M) : Prop :=
  ∀ (F : Finset M) (m : ℕ) (Φ : Set (L[[(B ∪ (F : Set M) : Set M)]].Formula (Fin m))),
    (∀ Δ : Finset (L[[(B ∪ (F : Set M) : Set M)]].Formula (Fin m)),
      (Δ : Set _) ⊆ Φ → ∃ x : Fin m → M, ∀ φ ∈ Δ, φ.Realize x) →
    ∃ x : Fin m → M, ∀ φ ∈ Φ, φ.Realize x

/-- Definitional equality unfolding `RealizesTypesOverBaseUnionFinite`. -/
theorem realizesTypesOverBaseUnionFinite_def (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (B : Set M) :
    RealizesTypesOverBaseUnionFinite L B =
      ∀ (F : Finset M) (m : ℕ) (Φ : Set (L[[(B ∪ (F : Set M) : Set M)]].Formula (Fin m))),
        (∀ Δ : Finset (L[[(B ∪ (F : Set M) : Set M)]].Formula (Fin m)),
          (Δ : Set _) ⊆ Φ → ∃ x : Fin m → M, ∀ φ ∈ Δ, φ.Realize x) →
        ∃ x : Fin m → M, ∀ φ ∈ Φ, φ.Realize x := by
  rfl

/-- Equivalence characterization of `RealizesTypesOverBaseUnionFinite`. -/
@[grind =]
theorem realizesTypesOverBaseUnionFinite_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {B : Set M} :
    RealizesTypesOverBaseUnionFinite L B ↔
      ∀ (F : Finset M) (m : ℕ) (Φ : Set (L[[(B ∪ (F : Set M) : Set M)]].Formula (Fin m))),
        (∀ Δ : Finset (L[[(B ∪ (F : Set M) : Set M)]].Formula (Fin m)),
          (Δ : Set _) ⊆ Φ → ∃ x : Fin m → M, ∀ φ ∈ Δ, φ.Realize x) →
        ∃ x : Fin m → M, ∀ φ ∈ Φ, φ.Realize x := by
  rfl

/-- If `M` realizes all finitely satisfiable finitary types over `B ∪ F`, then it realizes every
finitely satisfiable type in any finite variable type `α` over any subset `A ⊆ B ∪ F`. -/
theorem RealizesTypesOverBaseUnionFinite.realize_of_subset
    {L : Language.{u, v}} {M : Type w} [L.Structure M] {B : Set M}
    (h : RealizesTypesOverBaseUnionFinite L B)
    {A : Set M} {F : Finset M} (hsub : A ⊆ B ∪ (F : Set M))
    {α : Type*} [Finite α] (Φ : Set (L[[A]].Formula α))
    (hfin : ∀ Δ : Finset (L[[A]].Formula α), (Δ : Set _) ⊆ Φ →
      ∃ x : α → M, ∀ φ ∈ Δ, φ.Realize x) :
    ∃ x : α → M, ∀ φ ∈ Φ, φ.Realize x := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let lift : L[[A]].Formula α →
      L[[(B ∪ (F : Set M) : Set M)]].Formula (Fin (Fintype.card α)) :=
    fun φ => ((L.lhomWithConstantsMap (Set.inclusion hsub)).onFormula φ).relabel e
  have hlift : ∀ (φ : L[[A]].Formula α) (y : Fin (Fintype.card α) → M),
      (lift φ).Realize y ↔ φ.Realize (y ∘ e) := by
    intro φ y
    simp only [lift, Formula.realize_relabel, LHom.realize_onFormula]
  have hΨ : ∀ Δ : Finset (L[[(B ∪ (F : Set M) : Set M)]].Formula (Fin (Fintype.card α))),
      (Δ : Set _) ⊆ lift '' Φ → ∃ y : Fin (Fintype.card α) → M, ∀ ψ ∈ Δ, ψ.Realize y := by
    intro Δ hΔ
    let pick : {ψ // ψ ∈ Δ} → L[[A]].Formula α := fun ψ =>
      Classical.choose (hΔ ψ.2)
    let Δ₀ : Finset (L[[A]].Formula α) := Δ.attach.image pick
    have hΔ₀ : (Δ₀ : Set _) ⊆ Φ := by
      intro φ hφ
      rcases Finset.mem_image.mp hφ with ⟨ψ, _, rfl⟩
      exact (Classical.choose_spec (hΔ ψ.2)).1
    obtain ⟨x, hx⟩ := hfin Δ₀ hΔ₀
    refine ⟨x ∘ e.symm, fun ψ hψ => ?_⟩
    have hspec := Classical.choose_spec (hΔ hψ)
    rw [← hspec.2, hlift]
    have hcomp : (x ∘ e.symm) ∘ e = x := by
      funext a
      simp
    rw [hcomp]
    exact hx (pick ⟨ψ, hψ⟩) (Finset.mem_image.mpr ⟨⟨ψ, hψ⟩, Finset.mem_attach _ _, rfl⟩)
  obtain ⟨y, hy⟩ := (realizesTypesOverBaseUnionFinite_iff.mp h) F (Fintype.card α) (lift '' Φ) hΨ
  exact ⟨y ∘ e, fun φ hφ => (hlift φ y).mp (hy (lift φ) ⟨φ, hφ, rfl⟩)⟩

/-- Realizing finitely satisfiable finitary types over `B ∪ F` is preserved under language
reducts. -/
theorem RealizesTypesOverBaseUnionFinite.reduct
    {L : Language.{u, v}} {L' : Language.{u', v'}}
    {M : Type w} [L'.Structure M] {B : Set M}
    (h : RealizesTypesOverBaseUnionFinite L' B) (f : L →ᴸ L') :
    @RealizesTypesOverBaseUnionFinite L M (f.reduct M) B := by
  classical
  let _ : L.Structure M := f.reduct M
  rw [realizesTypesOverBaseUnionFinite_iff]
  intro F m Φ hfin
  let A : Set M := B ∪ (F : Set M)
  let g : L[[A]] →ᴸ L'[[A]] := f.addConstants A
  have hreal : ∀ (φ : L[[A]].Formula (Fin m)) (x : Fin m → M),
      (g.onFormula φ).Realize x ↔ φ.Realize x :=
    fun φ _ => LHom.realize_onFormula g φ
  have hΨ : ∀ Δ : Finset (L'[[A]].Formula (Fin m)), (Δ : Set _) ⊆ g.onFormula '' Φ →
      ∃ x : Fin m → M, ∀ ψ ∈ Δ, ψ.Realize x := by
    intro Δ hΔ
    let pick : {ψ // ψ ∈ Δ} → L[[A]].Formula (Fin m) := fun ψ =>
      Classical.choose (hΔ ψ.2)
    let Δ₀ : Finset (L[[A]].Formula (Fin m)) := Δ.attach.image pick
    have hΔ₀ : (Δ₀ : Set _) ⊆ Φ := by
      intro φ hφ
      rcases Finset.mem_image.mp hφ with ⟨ψ, _, rfl⟩
      exact (Classical.choose_spec (hΔ ψ.2)).1
    obtain ⟨x, hx⟩ := hfin Δ₀ hΔ₀
    refine ⟨x, fun ψ hψ => ?_⟩
    have hspec := Classical.choose_spec (hΔ hψ)
    rw [← hspec.2, hreal]
    exact hx (pick ⟨ψ, hψ⟩) (Finset.mem_image.mpr ⟨⟨ψ, hψ⟩, Finset.mem_attach _ _, rfl⟩)
  obtain ⟨x, hx⟩ := (realizesTypesOverBaseUnionFinite_iff.mp h) F m (g.onFormula '' Φ) hΨ
  exact ⟨x, fun φ hφ => (hreal φ x).mp (hx (g.onFormula φ) ⟨φ, hφ, rfl⟩)⟩

/-! ### Step 1: One-Step Compactness Realization -/

private abbrev FinSatType (L : Language.{u, v}) (M : Type (max u v)) [L.Structure M] :
    Type (max u v) :=
  Σ (m : ℕ),
    { Φ : Set (L[[M]].Formula (Fin m)) //
      ∀ Δ : Finset (L[[M]].Formula (Fin m)),
        (Δ : Set _) ⊆ Φ → ∃ x : Fin m → M, ∀ φ ∈ Δ, φ.Realize x }

private abbrev WitnessIdx (L : Language.{u, v}) (M : Type (max u v)) [L.Structure M] :
    Type (max u v) :=
  Σ i : FinSatType L M, Fin i.1

private abbrev ExtLang (L : Language.{u, v}) (M : Type (max u v)) [L.Structure M] :
    Language.{max u v, v} :=
  L[[M]][[WitnessIdx L M]]

private def typeSentence (L : Language.{u, v}) (M : Type (max u v)) [L.Structure M]
    (i : FinSatType L M) (φ : L[[M]].Formula (Fin i.1)) : (ExtLang L M).Sentence :=
  ((L[[M]].lhomWithConstants (WitnessIdx L M)).onFormula φ).subst
    (fun k : Fin i.1 => (L[[M]].con (⟨i, k⟩ : WitnessIdx L M)).term)

private theorem realize_typeSentence (L : Language.{u, v}) (M : Type (max u v)) [L.Structure M]
    {N : Type*} [L[[M]].Structure N] [(ExtLang L M).Structure N]
    [(L[[M]].lhomWithConstants (WitnessIdx L M)).IsExpansionOn N]
    (i : FinSatType L M) (φ : L[[M]].Formula (Fin i.1)) :
    N ⊨ typeSentence L M i φ ↔
      φ.Realize (fun k : Fin i.1 => (L[[M]].con (⟨i, k⟩ : WitnessIdx L M) : N)) := by
  simp only [Sentence.Realize, typeSentence, Formula.Realize, BoundedFormula.realize_subst,
    Term.realize_constants]
  exact LHom.realize_onFormula (L[[M]].lhomWithConstants (WitnessIdx L M)) φ

private def extTheory (L : Language.{u, v}) (M : Type (max u v)) [L.Structure M] :
    (ExtLang L M).Theory :=
  (L[[M]].lhomWithConstants (WitnessIdx L M)).onTheory (L.elementaryDiagram M) ∪
    { ψ | ∃ (i : FinSatType L M) (φ : L[[M]].Formula (Fin i.1)),
      φ ∈ i.2.1 ∧ ψ = typeSentence L M i φ }

private theorem extTheory_isSatisfiable (L : Language.{u, v}) (M : Type (max u v))
    [L.Structure M] [Nonempty M] :
    (extTheory L M).IsSatisfiable := by
  classical
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro Δ hΔ
  have hwit : ∀ i : FinSatType L M, ∃ x : Fin i.1 → M,
      ∀ ψ ∈ Δ, ∀ φ ∈ i.2.1, ψ = typeSentence L M i φ → φ.Realize x := by
    intro i
    let P : (ExtLang L M).Sentence → Prop := fun ψ =>
      ∃ φ ∈ i.2.1, ψ = typeSentence L M i φ
    let Δi := Δ.filter P
    let pick : {ψ // ψ ∈ Δi} → L[[M]].Formula (Fin i.1) := fun ψ =>
      Classical.choose (Finset.mem_filter.mp ψ.2).2
    let Φi : Finset (L[[M]].Formula (Fin i.1)) := Δi.attach.image pick
    have hΦi : (Φi : Set _) ⊆ i.2.1 := by
      intro φ hφ
      rcases Finset.mem_image.mp hφ with ⟨ψ, _, rfl⟩
      exact (Classical.choose_spec (Finset.mem_filter.mp ψ.2).2).1
    obtain ⟨x, hx⟩ := i.2.2 Φi hΦi
    refine ⟨x, fun ψ hψ φ hφ heq => ?_⟩
    have hmem : ψ ∈ Δi := Finset.mem_filter.mpr ⟨hψ, φ, hφ, heq⟩
    have hspec := Classical.choose_spec (Finset.mem_filter.mp hmem).2
    have hreal_pick : (pick ⟨ψ, hmem⟩).Realize x :=
      hx _ (Finset.mem_image.mpr ⟨⟨ψ, hmem⟩, Finset.mem_attach _ _, rfl⟩)
    let _ : (constantsOn (WitnessIdx L M)).Structure M :=
      constantsOn.structure (fun ⟨j, k⟩ => if hj : j = i then x (hj ▸ k) else Classical.arbitrary M)
    have hcon_i : ∀ k : Fin i.1, (L[[M]].con (⟨i, k⟩ : WitnessIdx L M) : M) = x k := by
      intro k
      change (if hj : i = i then x (hj ▸ k) else Classical.arbitrary M) = x k
      simp
    have h1 : M ⊨ typeSentence L M i (pick ⟨ψ, hmem⟩) := by
      rw [realize_typeSentence]
      simpa [hcon_i] using hreal_pick
    have h2 : M ⊨ typeSentence L M i φ := by
      rwa [← heq, hspec.2]
    rw [realize_typeSentence] at h2
    simpa [hcon_i] using h2
  let c : WitnessIdx L M → M := fun ⟨i, k⟩ => (Classical.choose (hwit i)) k
  let _ : (constantsOn (WitnessIdx L M)).Structure M := constantsOn.structure c
  have hmod : M ⊨ (Δ : (ExtLang L M).Theory) := by
    refine ⟨fun ψ hψ => ?_⟩
    rcases hΔ hψ with hdiag | htype
    · rcases (LHom.mem_onTheory).mp hdiag with ⟨σ, hσ, rfl⟩
      rw [LHom.realize_onSentence]
      exact hσ
    · rcases htype with ⟨i, φ, hφ, rfl⟩
      rw [realize_typeSentence]
      have hcon : (fun k : Fin i.1 => (L[[M]].con (⟨i, k⟩ : WitnessIdx L M) : M)) =
          Classical.choose (hwit i) := by
        funext k
        rfl
      rw [hcon]
      exact Classical.choose_spec (hwit i) (typeSentence L M i φ) hψ φ hφ rfl
  exact Theory.Model.isSatisfiable M

private structure OneStepData (L : Language.{u, v}) (M : Type (max u v)) [L.Structure M] where
  carrier : Type (max u v)
  [struc : L.Structure carrier]
  [nonempty : Nonempty carrier]
  emb : M ↪ₑ[L] carrier
  realizes : ∀ (m : ℕ) (Φ : Set (L[[M]].Formula (Fin m))),
    (∀ Δ : Finset (L[[M]].Formula (Fin m)),
      (Δ : Set _) ⊆ Φ → ∃ x : Fin m → M, ∀ φ ∈ Δ, φ.Realize x) →
    ∃ x : Fin m → carrier, ∀ φ ∈ Φ,
      (BoundedFormula.constantsVarsEquiv φ).Realize (Sum.elim emb x) default

private noncomputable def oneStep (L : Language.{u, v}) (M : Type (max u v))
    [L.Structure M] [Nonempty M] : OneStepData L M := by
  let Mmod : Theory.ModelType.{max u v, v, max u v} (extTheory L M) :=
    (extTheory_isSatisfiable L M).some
  let N : Type (max u v) := Mmod.Carrier
  let _ : (ExtLang L M).Structure N := Mmod.struc
  let _ : Nonempty N := Mmod.nonempty'
  let _ : N ⊨ extTheory L M := Mmod.is_model
  let instLM : L[[M]].Structure N :=
    (L[[M]].lhomWithConstants (WitnessIdx L M)).reduct N
  let instL : L.Structure N := (L.lhomWithConstants M).reduct N
  have hdiag : N ⊨ L.elementaryDiagram M := by
    refine ⟨fun σ hσ => ?_⟩
    have hmem : (L[[M]].lhomWithConstants (WitnessIdx L M)).onSentence σ ∈ extTheory L M :=
      Or.inl ⟨σ, hσ, rfl⟩
    have hsat : N ⊨ (L[[M]].lhomWithConstants (WitnessIdx L M)).onSentence σ :=
      Theory.realize_sentence_of_mem (extTheory L M) hmem
    rwa [LHom.realize_onSentence] at hsat
  let e : M ↪ₑ[L] N := ElementaryEmbedding.ofModelsElementaryDiagram L M N
  refine ⟨N, e, ?_⟩
  intro m Φ hfin
  let idx : FinSatType L M := ⟨m, ⟨Φ, hfin⟩⟩
  refine ⟨fun k => (L[[M]].con (⟨idx, k⟩ : WitnessIdx L M) : N), fun φ hφ => ?_⟩
  have hmem : typeSentence L M idx φ ∈ extTheory L M :=
    Or.inr ⟨idx, φ, hφ, rfl⟩
  have hsat : N ⊨ typeSentence L M idx φ :=
    Theory.realize_sentence_of_mem (extTheory L M) hmem
  have hreal : φ.Realize (fun k : Fin m => (L[[M]].con (⟨idx, k⟩ : WitnessIdx L M) : N)) :=
    (realize_typeSentence L M idx φ).mp hsat
  have hcv := (BoundedFormula.realize_constantsVarsEquiv (L := L) (α := M) (M := N)
    (φ := φ) (v := fun k : Fin m => (L[[M]].con (⟨idx, k⟩ : WitnessIdx L M) : N))
    (xs := default)).mpr hreal
  have hcon_eq : (fun a : M => (L.con a : N)) = e := by
    funext a
    rfl
  rwa [hcon_eq] at hcv

/-! ### Step 2: Countable Omega-Chain Colimit -/

private structure ChainStage (L : Language.{u, v}) where
  carrier : Type (max u v)
  struc : L.Structure carrier
  nonempty : Nonempty carrier

private local instance instOmegaChainStageStructure {L : Language.{u, v}} (s : ChainStage L) :
    L.Structure s.carrier :=
  s.struc

private local instance instOmegaChainStageNonempty {L : Language.{u, v}} (s : ChainStage L) :
    Nonempty s.carrier :=
  s.nonempty

private noncomputable def chainStage (L : Language.{u, v}) (M₀ : Type (max u v))
    [L.Structure M₀] [Nonempty M₀] : ℕ → ChainStage L
  | 0 => ⟨M₀, inferInstance, inferInstance⟩
  | k + 1 =>
    let r := oneStep L (chainStage L M₀ k).carrier
    ⟨r.carrier, r.struc, r.nonempty⟩

private noncomputable def chainStep (L : Language.{u, v}) (M₀ : Type (max u v))
    [L.Structure M₀] [Nonempty M₀] (k : ℕ) :
    (chainStage L M₀ k).carrier ↪ₑ[L] (chainStage L M₀ (k + 1)).carrier :=
  (oneStep L (chainStage L M₀ k).carrier).emb

private noncomputable def transEmb {L : Language.{u, v}} {M₀ : Type (max u v)}
    [L.Structure M₀] [Nonempty M₀] :
    ∀ {i j : ℕ}, i ≤ j → (chainStage L M₀ i).carrier ↪ₑ[L] (chainStage L M₀ j).carrier
  | _, 0, h => (Nat.le_zero.mp h) ▸ ElementaryEmbedding.refl L _
  | i, j + 1, h =>
    if h' : i = j + 1 then
      h' ▸ ElementaryEmbedding.refl L _
    else
      (chainStep L M₀ j).comp (transEmb (Nat.le_of_lt_succ (lt_of_le_of_ne h h')))

private theorem transEmb_refl {L : Language.{u, v}} {M₀ : Type (max u v)}
    [L.Structure M₀] [Nonempty M₀] (i : ℕ) :
    transEmb (L := L) (M₀ := M₀) (le_refl i) = ElementaryEmbedding.refl L _ := by
  cases i with
  | zero => rfl
  | succ j =>
    simp [transEmb]

private theorem transEmb_succ_right {L : Language.{u, v}} {M₀ : Type (max u v)}
    [L.Structure M₀] [Nonempty M₀] {i j : ℕ} (h : i ≤ j) :
    transEmb (L := L) (M₀ := M₀) (Nat.le_succ_of_le h) =
      (chainStep L M₀ j).comp (transEmb h) := by
  have hne : i ≠ j + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le h)
  simp [transEmb, hne]

private theorem transEmb_step {L : Language.{u, v}} {M₀ : Type (max u v)}
    [L.Structure M₀] [Nonempty M₀] (k : ℕ) :
    transEmb (L := L) (M₀ := M₀) (Nat.le_succ k) = chainStep L M₀ k := by
  ext x
  rw [transEmb_succ_right (le_refl k), ElementaryEmbedding.comp_apply, transEmb_refl,
    ElementaryEmbedding.refl_apply]

private theorem transEmb_comp {L : Language.{u, v}} {M₀ : Type (max u v)}
    [L.Structure M₀] [Nonempty M₀] {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (transEmb (L := L) (M₀ := M₀) hjk).comp (transEmb hij) = transEmb (hij.trans hjk) := by
  induction k, hjk using Nat.le_induction with
  | base =>
    ext x
    simp [transEmb_refl]
  | succ m hjm ih =>
    rw [transEmb_succ_right hjm, transEmb_succ_right (hij.trans hjm),
      ElementaryEmbedding.comp_assoc, ih]

private def chainRel (L : Language.{u, v}) (M₀ : Type (max u v))
    [L.Structure M₀] [Nonempty M₀]
    (x y : Σ k : ℕ, (chainStage L M₀ k).carrier) : Prop :=
  ∃ (k : ℕ) (hx : x.1 ≤ k) (hy : y.1 ≤ k),
    transEmb hx x.2 = transEmb hy y.2

private def chainSetoid (L : Language.{u, v}) (M₀ : Type (max u v))
    [L.Structure M₀] [Nonempty M₀] : Setoid (Σ k : ℕ, (chainStage L M₀ k).carrier) where
  r := chainRel L M₀
  iseqv :=
    { refl := fun x => ⟨x.1, le_refl _, le_refl _, rfl⟩
      symm := fun ⟨k, hx, hy, h⟩ => ⟨k, hy, hx, h.symm⟩
      trans := by
        rintro x y z ⟨k₁, hx, hy₁, h₁⟩ ⟨k₂, hy₂, hz, h₂⟩
        refine ⟨max k₁ k₂, hx.trans (le_max_left _ _), hz.trans (le_max_right _ _), ?_⟩
        have e1 : transEmb (hx.trans (le_max_left k₁ k₂)) x.2 =
            transEmb (le_max_left k₁ k₂) (transEmb hx x.2) := by
          rw [← ElementaryEmbedding.comp_apply, transEmb_comp]
        have e2 : transEmb (le_max_left k₁ k₂) (transEmb hy₁ y.2) =
            transEmb (hy₁.trans (le_max_left k₁ k₂)) y.2 := by
          rw [← ElementaryEmbedding.comp_apply, transEmb_comp]
        have e3 : transEmb (hy₂.trans (le_max_right k₁ k₂)) y.2 =
            transEmb (le_max_right k₁ k₂) (transEmb hy₂ y.2) := by
          rw [← ElementaryEmbedding.comp_apply, transEmb_comp]
        have e4 : transEmb (le_max_right k₁ k₂) (transEmb hz z.2) =
            transEmb (hz.trans (le_max_right k₁ k₂)) z.2 := by
          rw [← ElementaryEmbedding.comp_apply, transEmb_comp]
        rw [e1, h₁, e2, e3, h₂, e4] }

private def Colim (L : Language.{u, v}) (M₀ : Type (max u v))
    [L.Structure M₀] [Nonempty M₀] : Type (max u v) :=
  Quotient (chainSetoid L M₀)

private def toColim {L : Language.{u, v}} {M₀ : Type (max u v)}
    [L.Structure M₀] [Nonempty M₀] (k : ℕ) (a : (chainStage L M₀ k).carrier) :
    Colim L M₀ :=
  Quotient.mk (chainSetoid L M₀) ⟨k, a⟩

private theorem toColim_transEmb {L : Language.{u, v}} {M₀ : Type (max u v)}
    [L.Structure M₀] [Nonempty M₀] {i j : ℕ} (h : i ≤ j) (a : (chainStage L M₀ i).carrier) :
    toColim j (transEmb h a) = toColim i a :=
  Quotient.sound ⟨j, le_refl j, h, by rw [transEmb_refl, ElementaryEmbedding.refl_apply]⟩

private theorem toColim_step {L : Language.{u, v}} {M₀ : Type (max u v)}
    [L.Structure M₀] [Nonempty M₀] (k : ℕ) (a : (chainStage L M₀ k).carrier) :
    toColim (k + 1) (chainStep L M₀ k a) = toColim k a := by
  rw [← transEmb_step k]
  exact toColim_transEmb (Nat.le_succ k) a

private theorem toColim_injective {L : Language.{u, v}} {M₀ : Type (max u v)}
    [L.Structure M₀] [Nonempty M₀] (k : ℕ) :
    Function.Injective (toColim (L := L) (M₀ := M₀) k) := by
  intro a b hab
  rcases Quotient.exact hab with ⟨m, h₁, h₂, heq⟩
  exact (transEmb h₁).injective heq

private theorem exists_common_stage {L : Language.{u, v}} {M₀ : Type (max u v)}
    [L.Structure M₀] [Nonempty M₀] {n : ℕ} (v : Fin n → Colim L M₀) :
    ∃ (k : ℕ) (w : Fin n → (chainStage L M₀ k).carrier), v = toColim k ∘ w := by
  have hrep : ∀ r : Fin n, ∃ p : Σ k : ℕ, (chainStage L M₀ k).carrier,
      Quotient.mk (chainSetoid L M₀) p = v r :=
    fun r => Quotient.exists_rep (v r)
  let p : Fin n → Σ k : ℕ, (chainStage L M₀ k).carrier := fun r => Classical.choose (hrep r)
  let k : ℕ := Finset.univ.sup (fun r : Fin n => (p r).1)
  have hk : ∀ r : Fin n, (p r).1 ≤ k := fun r =>
    Finset.le_sup (s := Finset.univ) (f := fun r : Fin n => (p r).1) (Finset.mem_univ r)
  refine ⟨k, fun r => transEmb (hk r) (p r).2, ?_⟩
  funext r
  simp only [Function.comp_apply]
  rw [toColim_transEmb]
  exact (Classical.choose_spec (hrep r)).symm

private theorem lift_agree {L : Language.{u, v}} {M₀ : Type (max u v)}
    [L.Structure M₀] [Nonempty M₀] {n k₁ k₂ : ℕ}
    {w₁ : Fin n → (chainStage L M₀ k₁).carrier}
    {w₂ : Fin n → (chainStage L M₀ k₂).carrier}
    (h : toColim k₁ ∘ w₁ = toColim k₂ ∘ w₂) :
    transEmb (le_max_left k₁ k₂) ∘ w₁ = transEmb (le_max_right k₁ k₂) ∘ w₂ := by
  funext r
  apply toColim_injective (max k₁ k₂)
  rw [Function.comp_apply, Function.comp_apply, toColim_transEmb, toColim_transEmb]
  exact congr_fun h r

@[instance_reducible]
private noncomputable def colimStructure (L : Language.{u, v}) (M₀ : Type (max u v))
    [L.Structure M₀] [Nonempty M₀] : L.Structure (Colim L M₀) where
  funMap f xs :=
    let k := Classical.choose (exists_common_stage xs)
    let w := Classical.choose (Classical.choose_spec (exists_common_stage xs))
    toColim k (Structure.funMap f w)
  RelMap {n} R xs :=
    ∃ (k : ℕ) (w : Fin n → (chainStage L M₀ k).carrier),
      xs = toColim k ∘ w ∧ Structure.RelMap R w

private theorem colim_funMap {L : Language.{u, v}} {M₀ : Type (max u v)}
    [L.Structure M₀] [Nonempty M₀] {n : ℕ} (f : L.Functions n)
    (k₁ : ℕ) (w₁ : Fin n → (chainStage L M₀ k₁).carrier) :
    @Structure.funMap L (Colim L M₀) (colimStructure L M₀) n f (toColim k₁ ∘ w₁) =
      toColim k₁ (Structure.funMap f w₁) := by
  let xs := toColim k₁ ∘ w₁
  let k₂ := Classical.choose (exists_common_stage xs)
  let w₂ := Classical.choose (Classical.choose_spec (exists_common_stage xs))
  have h₂ : xs = toColim k₂ ∘ w₂ :=
    Classical.choose_spec (Classical.choose_spec (exists_common_stage xs))
  have hagree : transEmb (le_max_left k₁ k₂) ∘ w₁ = transEmb (le_max_right k₁ k₂) ∘ w₂ :=
    lift_agree h₂
  change toColim k₂ (Structure.funMap f w₂) = toColim k₁ (Structure.funMap f w₁)
  rw [← toColim_transEmb (le_max_right k₁ k₂), ← toColim_transEmb (le_max_left k₁ k₂),
    ElementaryEmbedding.map_fun, ElementaryEmbedding.map_fun, hagree]

private theorem colim_relMap {L : Language.{u, v}} {M₀ : Type (max u v)}
    [L.Structure M₀] [Nonempty M₀] {n : ℕ} (R : L.Relations n)
    (k₁ : ℕ) (w₁ : Fin n → (chainStage L M₀ k₁).carrier) :
    @Structure.RelMap L (Colim L M₀) (colimStructure L M₀) n R (toColim k₁ ∘ w₁) ↔
      Structure.RelMap R w₁ := by
  constructor
  · rintro ⟨k₂, w₂, h₂, hR₂⟩
    have hagree : transEmb (le_max_left k₁ k₂) ∘ w₁ = transEmb (le_max_right k₁ k₂) ∘ w₂ :=
      lift_agree h₂
    rw [← (transEmb (le_max_left k₁ k₂)).map_rel R w₁, hagree,
      (transEmb (le_max_right k₁ k₂)).map_rel R w₂]
    exact hR₂
  · intro hR₁
    exact ⟨k₁, w₁, rfl, hR₁⟩

private theorem colim_realize_term {L : Language.{u, v}} {M₀ : Type (max u v)}
    [L.Structure M₀] [Nonempty M₀] {α : Type*} (k : ℕ)
    (t : L.Term α) (v : α → (chainStage L M₀ k).carrier) :
    @Term.realize L (Colim L M₀) (colimStructure L M₀) α (toColim k ∘ v) t =
      toColim k (t.realize v) := by
  let _ : L.Structure (Colim L M₀) := colimStructure L M₀
  induction t with
  | var a => rfl
  | func f ts ih =>
    have hts : (fun i => Term.realize (toColim k ∘ v) (ts i)) =
        toColim k ∘ fun i => (ts i).realize v := by
      funext i
      exact ih i
    simp only [Term.realize, hts]
    exact colim_funMap f k (fun i => (ts i).realize v)

private theorem colim_realize_boundedFormula {L : Language.{u, v}} {M₀ : Type (max u v)}
    [L.Structure M₀] [Nonempty M₀] {α : Type*} {n : ℕ}
    (φ : L.BoundedFormula α n) :
    ∀ (k : ℕ) (v : α → (chainStage L M₀ k).carrier)
      (xs : Fin n → (chainStage L M₀ k).carrier),
      @BoundedFormula.Realize L (Colim L M₀) (colimStructure L M₀) α n φ
        (toColim k ∘ v) (toColim k ∘ xs) ↔ φ.Realize v xs := by
  let _ : L.Structure (Colim L M₀) := colimStructure L M₀
  induction φ with
  | falsum =>
    intro _ _ _
    exact Iff.rfl
  | equal t₁ t₂ =>
    intro k v xs
    have helim : Sum.elim (toColim k ∘ v) (toColim k ∘ xs) = toColim k ∘ Sum.elim v xs :=
      (Sum.comp_elim _ _ _).symm
    simp only [BoundedFormula.Realize, helim, colim_realize_term]
    exact (toColim_injective k).eq_iff
  | rel R ts =>
    intro k v xs
    have helim : Sum.elim (toColim k ∘ v) (toColim k ∘ xs) = toColim k ∘ Sum.elim v xs :=
      (Sum.comp_elim _ _ _).symm
    have hts : (fun i => Term.realize (toColim k ∘ Sum.elim v xs) (ts i)) =
        toColim k ∘ fun i => (ts i).realize (Sum.elim v xs) := by
      funext i
      exact colim_realize_term k (ts i) (Sum.elim v xs)
    simp only [BoundedFormula.Realize, helim, hts]
    exact colim_relMap R k (fun i => (ts i).realize (Sum.elim v xs))
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro k v xs
    simp only [BoundedFormula.Realize, ih₁ k v xs, ih₂ k v xs]
  | all φ ih =>
    intro k v xs
    simp only [BoundedFormula.Realize]
    constructor
    · intro h a
      have hsnoc : Fin.snoc (toColim k ∘ xs) (toColim k a) = toColim k ∘ Fin.snoc xs a := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j
          simp
      rw [← ih k v (Fin.snoc xs a), ← hsnoc]
      exact h (toColim k a)
    · intro h a
      obtain ⟨⟨m, b⟩, rfl⟩ := Quotient.exists_rep a
      let r := max k m
      have hkr : k ≤ r := le_max_left k m
      have hmr : m ≤ r := le_max_right k m
      let v' := transEmb hkr ∘ v
      let xs' := transEmb hkr ∘ xs
      let b' := transEmb hmr b
      have hv : toColim k ∘ v = toColim r ∘ v' := by
        funext x
        exact (toColim_transEmb hkr (v x)).symm
      have hxs : toColim k ∘ xs = toColim r ∘ xs' := by
        funext i
        exact (toColim_transEmb hkr (xs i)).symm
      have ha : Quotient.mk (chainSetoid L M₀) ⟨m, b⟩ = toColim r b' :=
        (toColim_transEmb hmr b).symm
      have hsnoc : Fin.snoc (toColim r ∘ xs') (toColim r b') = toColim r ∘ Fin.snoc xs' b' := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j
          simp
      rw [hv, hxs, ha, hsnoc, ih r v' (Fin.snoc xs' b')]
      have hall : φ.all.Realize v xs := h
      have hall' : φ.all.Realize v' xs' :=
        ((transEmb hkr).map_boundedFormula φ.all v xs).mpr hall
      exact hall' b'

private noncomputable def colimEmb (L : Language.{u, v}) (M₀ : Type (max u v))
    [L.Structure M₀] [Nonempty M₀] (k : ℕ) :
    @ElementaryEmbedding L (chainStage L M₀ k).carrier (Colim L M₀) _ (colimStructure L M₀) :=
  let _ : L.Structure (Colim L M₀) := colimStructure L M₀
  ⟨toColim k, fun _ φ v => by
    have hdef : toColim k ∘ (default : Fin 0 → (chainStage L M₀ k).carrier) = default :=
      Subsingleton.elim _ _
    simpa [Formula.Realize, hdef] using colim_realize_boundedFormula φ k v default⟩

private theorem colimEmb_apply (L : Language.{u, v}) (M₀ : Type (max u v))
    [L.Structure M₀] [Nonempty M₀] (k : ℕ) (a : (chainStage L M₀ k).carrier) :
    colimEmb L M₀ k a = toColim k a :=
  rfl

private theorem colim_realize_of_subset_stage {L : Language.{u, v}} {M₀ : Type (max u v)}
    [L.Structure M₀] [Nonempty M₀] (k : ℕ) (A : Set (Colim L M₀))
    (hrange : ∀ c : A, ∃ a : (chainStage L M₀ k).carrier, colimEmb L M₀ k a = c.1)
    (m : ℕ) (Φ : Set (@withConstants L A |>.Formula (Fin m)))
    (hfin : ∀ Δ : Finset (L[[A]].Formula (Fin m)), (Δ : Set _) ⊆ Φ →
      ∃ x : Fin m → Colim L M₀, ∀ φ ∈ Δ,
        @Formula.Realize L[[A]] (Colim L M₀)
          (@withConstantsStructure L (Colim L M₀) (colimStructure L M₀) A _) (Fin m) φ x) :
    ∃ x : Fin m → Colim L M₀, ∀ φ ∈ Φ,
      @Formula.Realize L[[A]] (Colim L M₀)
        (@withConstantsStructure L (Colim L M₀) (colimStructure L M₀) A _) (Fin m) φ x := by
  classical
  let _ : L.Structure (Colim L M₀) := colimStructure L M₀
  let a : A → (chainStage L M₀ k).carrier := fun c => Classical.choose (hrange c)
  have ha : ∀ c : A, colimEmb L M₀ k (a c) = c.1 := fun c => Classical.choose_spec (hrange c)
  let tr : L[[A]].Formula (Fin m) → L[[(chainStage L M₀ k).carrier]].Formula (Fin m) :=
    fun ψ => BoundedFormula.constantsVarsEquiv.symm
      (Formula.relabel (Sum.map a id) (BoundedFormula.constantsVarsEquiv ψ))
  have htr_cv : ∀ ψ : L[[A]].Formula (Fin m),
      BoundedFormula.constantsVarsEquiv (tr ψ) =
        Formula.relabel (Sum.map a id) (BoundedFormula.constantsVarsEquiv ψ) :=
    fun ψ => BoundedFormula.constantsVarsEquiv.apply_symm_apply
      (Formula.relabel (Sum.map a id) (BoundedFormula.constantsVarsEquiv ψ))
  have htr_stage : ∀ (ψ : L[[A]].Formula (Fin m))
      (w : Fin m → (chainStage L M₀ k).carrier),
      (tr ψ).Realize w ↔
        Formula.Realize (BoundedFormula.constantsVarsEquiv ψ) (Sum.elim a w) := by
    intro ψ w
    have hcv := (BoundedFormula.realize_constantsVarsEquiv (L := L)
      (α := (chainStage L M₀ k).carrier) (M := (chainStage L M₀ k).carrier)
      (φ := tr ψ) (v := w) (xs := default)).symm
    have hcomp : Sum.elim id w ∘ Sum.map a id = Sum.elim a w := by
      funext s
      cases s <;> rfl
    change (tr ψ).Realize w ↔
      Formula.Realize (BoundedFormula.constantsVarsEquiv (tr ψ)) (Sum.elim id w) at hcv
    rw [hcv, htr_cv ψ, Formula.realize_relabel, hcomp]
  have hΨ_fin : ∀ Δk : Finset (L[[(chainStage L M₀ k).carrier]].Formula (Fin m)),
      (Δk : Set _) ⊆ tr '' Φ →
      ∃ w : Fin m → (chainStage L M₀ k).carrier, ∀ φ ∈ Δk, φ.Realize w := by
    intro Δk hΔk
    let pick : {φ // φ ∈ Δk} → L[[A]].Formula (Fin m) := fun φ => Classical.choose (hΔk φ.2)
    let Δ : Finset (L[[A]].Formula (Fin m)) := Δk.attach.image pick
    have hΔ : (Δ : Set (L[[A]].Formula (Fin m))) ⊆ Φ := by
      intro ψ hψ
      rcases Finset.mem_image.mp hψ with ⟨φ, _, rfl⟩
      exact (Classical.choose_spec (hΔk φ.2)).1
    obtain ⟨x, hx⟩ := hfin Δ hΔ
    let θ : L.Formula A :=
      (Formula.iInf (fun ψ : Δ => BoundedFormula.constantsVarsEquiv ψ.1)).iExs (Fin m)
    have hθ_colim : θ.Realize (colimEmb L M₀ k ∘ a) := by
      rw [Formula.realize_iExs]
      refine ⟨x, ?_⟩
      rw [Formula.realize_iInf]
      intro ψ
      have helim : Sum.elim (colimEmb L M₀ k ∘ a) x =
          Sum.elim (fun c : A => (L.con c : Colim L M₀)) x := by
        funext s
        cases s with
        | inl c => simp [ha c]
        | inr j => rfl
      rw [helim]
      exact (BoundedFormula.realize_constantsVarsEquiv (L := L) (α := A) (M := Colim L M₀)
        (φ := ψ.1) (v := x) (xs := default)).mpr (hx ψ.1 ψ.2)
    have hθ_k : θ.Realize a := ((colimEmb L M₀ k).map_formula θ a).mp hθ_colim
    rw [Formula.realize_iExs] at hθ_k
    obtain ⟨w, hw⟩ := hθ_k
    rw [Formula.realize_iInf] at hw
    refine ⟨w, fun φ hφ => ?_⟩
    have hspec := Classical.choose_spec (hΔk hφ)
    rw [← hspec.2, htr_stage]
    exact hw ⟨pick ⟨φ, hφ⟩, Finset.mem_image.mpr ⟨⟨φ, hφ⟩, Finset.mem_attach _ _, rfl⟩⟩
  obtain ⟨y₀, hy⟩ := (oneStep L (chainStage L M₀ k).carrier).realizes m (tr '' Φ) hΨ_fin
  let y : Fin m → (chainStage L M₀ (k + 1)).carrier := y₀
  refine ⟨colimEmb L M₀ (k + 1) ∘ y, fun ψ hψ => ?_⟩
  have h1 : Formula.Realize (BoundedFormula.constantsVarsEquiv (tr ψ))
      (Sum.elim (chainStep L M₀ k) y) := hy (tr ψ) ⟨ψ, hψ, rfl⟩
  have hcomp₁ : Sum.elim (chainStep L M₀ k) y ∘ Sum.map a id =
      Sum.elim (chainStep L M₀ k ∘ a) y := by
    funext s
    cases s <;> rfl
  rw [htr_cv ψ, Formula.realize_relabel, hcomp₁] at h1
  have h3 : Formula.Realize (BoundedFormula.constantsVarsEquiv ψ)
      (colimEmb L M₀ (k + 1) ∘ Sum.elim (chainStep L M₀ k ∘ a) y) :=
    ((colimEmb L M₀ (k + 1)).map_formula
      (BoundedFormula.constantsVarsEquiv ψ) (Sum.elim (chainStep L M₀ k ∘ a) y)).mpr h1
  have hcomp₂ : colimEmb L M₀ (k + 1) ∘ Sum.elim (chainStep L M₀ k ∘ a) y =
      Sum.elim (fun c : A => (L.con c : Colim L M₀)) (colimEmb L M₀ (k + 1) ∘ y) := by
    funext s
    cases s with
    | inl c =>
      simp only [Function.comp_apply, Sum.elim_inl, coe_con]
      rw [colimEmb_apply, toColim_step]
      exact ha c
    | inr j => rfl
  rw [hcomp₂] at h3
  exact (BoundedFormula.realize_constantsVarsEquiv (L := L) (α := A) (M := Colim L M₀)
    (φ := ψ) (v := colimEmb L M₀ (k + 1) ∘ y) (xs := default)).mp h3

/-- Every nonempty `L`-structure `M₀ : Type (max u v)` admits an elementary embedding into an
`L`-structure `N : Type (max u v)` that realizes every finitely satisfiable finitary type over
the range of the embedding together with any finite set of additional parameters. -/
theorem exists_elementaryEmbedding_realize_over_base_union_finite
    (L : Language.{u, v}) (M₀ : Type (max u v)) [L.Structure M₀] [Nonempty M₀] :
    ∃ (N : Type (max u v)) (_ : L.Structure N) (e : M₀ ↪ₑ[L] N),
      RealizesTypesOverBaseUnionFinite L (Set.range e) := by
  classical
  let _ : L.Structure (Colim L M₀) := colimStructure L M₀
  refine ⟨Colim L M₀, colimStructure L M₀, colimEmb L M₀ 0, ?_⟩
  rw [realizesTypesOverBaseUnionFinite_iff]
  intro F m Φ hfin
  have hrep : ∀ x : F, ∃ p : Σ k : ℕ, (chainStage L M₀ k).carrier,
      Quotient.mk (chainSetoid L M₀) p = x.1 :=
    fun x => Quotient.exists_rep x.1
  let p : F → Σ k : ℕ, (chainStage L M₀ k).carrier := fun x => Classical.choose (hrep x)
  let k : ℕ := F.attach.sup (fun x => (p x).1)
  have hrange : ∀ c : (Set.range (colimEmb L M₀ 0) ∪ (F : Set (Colim L M₀)) : Set (Colim L M₀)),
      ∃ a : (chainStage L M₀ k).carrier, colimEmb L M₀ k a = c.1 := by
    intro c
    rcases c.2 with ⟨a₀, ha₀⟩ | hcF
    · refine ⟨transEmb (Nat.zero_le k) a₀, ?_⟩
      rw [colimEmb_apply, toColim_transEmb]
      exact ha₀
    · have hle : (p ⟨c.1, hcF⟩).1 ≤ k :=
        Finset.le_sup (f := fun x : F => (p x).1) (Finset.mem_attach F ⟨c.1, hcF⟩)
      refine ⟨transEmb hle (p ⟨c.1, hcF⟩).2, ?_⟩
      rw [colimEmb_apply, toColim_transEmb]
      exact Classical.choose_spec (hrep ⟨c.1, hcF⟩)
  exact colim_realize_of_subset_stage k
    (Set.range (colimEmb L M₀ 0) ∪ (F : Set (Colim L M₀))) hrange m Φ hfin

end PaperLib.FirstOrder.Language

end
