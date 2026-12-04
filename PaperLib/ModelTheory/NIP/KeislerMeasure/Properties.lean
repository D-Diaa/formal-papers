module

public import PaperLib.ModelTheory.NIP.KeislerMeasure.Topology

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Separation

/-!
# Model-Theoretic Properties of Keisler Measures and Morley Products

This module develops the core model-theoretic classes of global Keisler measures
`μ : L.KeislerMeasure (Set.univ : Set M) α` and the Borel-definable Morley product:

1. **Fiber Decomposition and Language Reducts**:
   `PaperLib.FirstOrder.Language.DefinableSet.exists_ofFiber_fin` expresses every global definable
   set as a fiber `PaperLib.FirstOrder.Language.DefinableSet.ofFiber φ b` for a finite tuple
   `b : Fin d → M`. Given a language homomorphism `ι : L' →ᴸ L` with `[ι.IsExpansionOn M]`,
   `PaperLib.FirstOrder.Language.DefinableSet.ofExpansionHom ι` embeds `L'`-definable sets into
   `L`-definable sets and `PaperLib.FirstOrder.Language.KeislerMeasure.reduct ι` pulls Keisler
   measures back to `L'`.
2. **Invariance (`PaperLib.FirstOrder.Language.KeislerMeasure.IsInvariantOver`)**:
   `A`-invariance on parameter fibers, monotonicity in `A`, automorphism invariance
   (`PaperLib.FirstOrder.Language.KeislerMeasure.IsInvariantOver.autPushforward_eq`), and
   equivalence with `Aut(M/A)`-invariance under strong `κ`-homogeneity
   (`PaperLib.FirstOrder.Language.KeislerMeasure.isInvariantOver_iff_forall_autPushforward`).
3. **Smoothness (`PaperLib.FirstOrder.Language.KeislerMeasure.IsSmoothOver`,
   `PaperLib.FirstOrder.Language.KeislerMeasure.IsSmoothOn`)**:
   unique global extension over `A`, monotonicity, invariance of smooth measures, and smoothness
   of realized Dirac measures over `A`.
4. **Finite Satisfiability
   (`PaperLib.FirstOrder.Language.KeislerMeasure.IsFinitelySatisfiableIn`)**:
   every positive-measure definable set meets `A^α`, monotonicity, automatic `A`-invariance
   (`PaperLib.FirstOrder.Language.KeislerMeasure.IsFinitelySatisfiableIn.isInvariantOver`), and
   preservation under language reducts.
5. **Definability and Generic Stability
   (`PaperLib.FirstOrder.Language.KeislerMeasure.IsDefinableOver`,
   `PaperLib.FirstOrder.Language.KeislerMeasure.IsGenericallyStableOver`)**:
   continuous fiber maps `F_{μ, A}^φ : C(S_d(A), ℝ)`
   (`PaperLib.FirstOrder.Language.KeislerMeasure.IsDefinableOver.fiberFunc`), uniqueness by
   density of realized types, generic stability (definable and finitely satisfiable), and
   **reduct preservation of generic stability**
   (`PaperLib.FirstOrder.Language.KeislerMeasure.IsGenericallyStableOver.reduct`) under standard
   Lean axioms.
6. **Borel-Definable Morley Product
   (`PaperLib.FirstOrder.Language.KeislerMeasure.IsBorelDefinableOver`,
   `PaperLib.FirstOrder.Language.KeislerMeasure.morleyProd`)**:
   integration of the fiber function `q ↦ μ(D_b)` (`b ⊨ q`) against `(ν|_N).toBorelMeasure` for
   `μ` Borel-definable over a small set `A` in a `κ`-saturated structure `M`, establishing well-
   definedness, marginals `projLeft = μ` and `projRight = ν`, and the separated-amalgam property.

## Main definitions

- `PaperLib.FirstOrder.Language.DefinableSet.ofExpansion`,
  `PaperLib.FirstOrder.Language.DefinableSet.ofExpansionHom`,
  `PaperLib.FirstOrder.Language.DefinableSet.completeTypeComap`,
  `PaperLib.FirstOrder.Language.DefinableSet.completeTypeReduct`,
  `PaperLib.FirstOrder.Language.DefinableSet.completeTypeRestrict`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.DefinableSet.sectionRight`
- `PaperLib.FirstOrder.Language.KeislerMeasure.reduct`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.IsInvariantOver`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.IsSmoothOver`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.IsSmoothOn`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.IsFinitelySatisfiableIn`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.IsDefinableOver`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.IsDefinableOver.fiberFunc`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.IsGenericallyStableOver`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.IsBorelDefinableOver`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.morleyProd`

## Main results

- `PaperLib.FirstOrder.Language.DefinableSet.exists_ofFiber_fin`,
  `PaperLib.FirstOrder.Language.DefinableSet.surjective_completeTypeReduct`,
  `PaperLib.FirstOrder.Language.DefinableSet.dense_range_typeOf`
- `PaperLib.FirstOrder.Language.KeislerMeasure.IsInvariantOver.autPushforward_eq`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.isInvariantOver_iff_forall_autPushforward`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.IsSmoothOver.isInvariantOver`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.isSmoothOver_dirac_of_mem`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.IsFinitelySatisfiableIn.isInvariantOver`
- `PaperLib.FirstOrder.Language.KeislerMeasure.IsGenericallyStableOver.reduct`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.IsDefinableOver.isBorelDefinableOver`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.morleyProd_apply_eq_integral`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.projLeft_morleyProd`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.projRight_morleyProd`,
  `PaperLib.FirstOrder.Language.KeislerMeasure.isSeparatedAmalgam_morleyProd`

## References

- P. Simon, *A Guide to NIP Theories*, Lecture Notes in Logic **44**, Cambridge University Press,
  2015, doi:10.1017/CBO9781107415133.
- W. Hodges, *Model Theory*, Encyclopedia of Mathematics and its Applications **42**, Cambridge
  University Press, 1993, doi:10.1017/CBO9780511551574.
- E. Hrushovski and A. Pillay, *On NIP and invariant measures*, J. Eur. Math. Soc. (JEMS) **13**
  (2011), 1005–1061, doi:10.4171/JEMS/274.
- E. Hrushovski, A. Pillay, and P. Simon, *Generically stable and smooth measures in NIP theories*,
  Trans. Amer. Math. Soc. **365** (2013), 2341–2366, doi:10.1090/S0002-9947-2012-05626-1.
-/

public section

universe u v u' v' w u₁ u₂

open FirstOrder FirstOrder.Language Cardinal Set Topology MeasureTheory
open PaperLib.FirstOrder.Language
open scoped PaperLib.FirstOrder

namespace PaperLib.FirstOrder.Language

/-! ### 1. Finite-Parameter Fiber Representation and Language Reducts -/

namespace DefinableSet

section FiberAndReduct

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {M : Type w}
variable [Language.Structure L M] [Language.Structure L' M]
variable {A : Set M} {α : Type u₁}

/-- Every global definable set `D : L.DefinableSet Set.univ α` is cut out as a parameter fiber
`DefinableSet.ofFiber φ b` for some `d : ℕ`, `φ : L.Formula (α ⊕ Fin d)`, and `b : Fin d → M`. -/
theorem exists_ofFiber_fin (D : L.DefinableSet (Set.univ : Set M) α) :
    ∃ (d : ℕ) (φ : L.Formula (α ⊕ Fin d)) (b : Fin d → M),
      D = DefinableSet.ofFiber φ b := by
  classical
  have hdef : (Set.univ : Set M).Definable L (D : Set (α → M)) := D.2
  rw [Set.definable_iff_exists_formula_sum] at hdef
  rcases hdef with ⟨ψ, hψ⟩
  let S : Finset ↥(Set.univ : Set M) := ψ.freeVarFinset.toLeft
  let d : ℕ := S.card
  let e : S ≃ Fin d := S.equivFin
  let b : Fin d → M := fun j ↦ (e.symm j).1.1
  let f : ↥ψ.freeVarFinset → α ⊕ Fin d := fun z ↦
    match hz : z.1 with
    | Sum.inl c => Sum.inr (e ⟨c, Finset.mem_toLeft.mpr (hz ▸ z.2)⟩)
    | Sum.inr i => Sum.inl i
  refine ⟨d, ψ.restrictFreeVar f, b, ?_⟩
  ext a
  simp only [mem_ofFiber_iff]
  have hmem : a ∈ D ↔ ψ.Realize (Sum.elim Subtype.val a) := Set.ext_iff.mp hψ a
  rw [hmem]
  refine (BoundedFormula.realize_restrictFreeVar (L := L) (φ := ψ) (f := f)
    (v := Sum.elim a b) (v' := Sum.elim Subtype.val a) ?_).symm
  rintro ⟨c | i, hci⟩ <;> simp [f, b]

/-- Pulls an `L'`-definable set forward into `L` along a language expansion `ι : L' →ᴸ L`. -/
@[expose] def ofExpansion (ι : L' →ᴸ L) [ι.IsExpansionOn M] (D : L'.DefinableSet A α) :
    L.DefinableSet A α :=
  ⟨D.1, D.2.map_expansion ι⟩

/-- Membership in `DefinableSet.ofExpansion`. -/
@[simp, grind =]
theorem mem_ofExpansion_iff (ι : L' →ᴸ L) [ι.IsExpansionOn M] (D : L'.DefinableSet A α)
    (a : α → M) : a ∈ ofExpansion ι D ↔ a ∈ D := Iff.rfl

/-- Language expansion on definable sets as a bounded lattice homomorphism. -/
def ofExpansionHom (ι : L' →ᴸ L) [ι.IsExpansionOn M] (A : Set M) (α : Type u₁) :
    BoundedLatticeHom (L'.DefinableSet A α) (L.DefinableSet A α) where
  toFun := ofExpansion ι
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

/-- Evaluation of `DefinableSet.ofExpansionHom`. -/
@[simp, grind =]
theorem ofExpansionHom_apply (ι : L' →ᴸ L) [ι.IsExpansionOn M] (D : L'.DefinableSet A α) :
    ofExpansionHom ι A α D = ofExpansion ι D := by rfl

/-- Pulls a complete type back along any language expansion `φ : L₁ →ᴸ L₂` on `M`. -/
def completeTypeComap {L₁ : Language.{u', v'}} {L₂ : Language.{u, v}}
    [Language.Structure L₁ M] [Language.Structure L₂ M] (φ : L₁ →ᴸ L₂) [φ.IsExpansionOn M]
    (α : Type u₁) (p : (L₂.completeTheory M).CompleteType α) :
    (L₁.completeTheory M).CompleteType α where
  toTheory := {σ | (φ.addConstants α).onSentence σ ∈ p}
  subset' := by
    intro σ hσ
    rcases hσ with ⟨τ, hτ, rfl⟩
    have hcomm : (φ.addConstants α).comp (L₁.lhomWithConstants α) =
        (L₂.lhomWithConstants α).comp φ := by
      ext n f <;> rfl
    have heq : (φ.addConstants α).onSentence ((L₁.lhomWithConstants α).onSentence τ) =
        (L₂.lhomWithConstants α).onSentence (φ.onSentence τ) := by
      change ((φ.addConstants α).onBoundedFormula ∘ (L₁.lhomWithConstants α).onBoundedFormula) τ =
        ((L₂.lhomWithConstants α).onBoundedFormula ∘ φ.onBoundedFormula) τ
      rw [← LHom.comp_onBoundedFormula, ← LHom.comp_onBoundedFormula, hcomm]
    rw [Set.mem_ofPred_eq, heq]
    refine p.subset ⟨φ.onSentence τ, ?_, rfl⟩
    rw [FirstOrder.Language.mem_completeTheory] at hτ ⊢
    exact (φ.realize_onSentence M τ).mpr hτ
  isMaximal' := by
    refine ⟨?_, fun σ ↦ ?_⟩
    · obtain ⟨N⟩ := p.isMaximal.1
      let : L₁[[α]].Structure N := (φ.addConstants α).reduct N
      have hmod : (N : Type _) ⊨ {σ | (φ.addConstants α).onSentence σ ∈ p} := by
        rw [Theory.model_iff]
        intro σ hσ
        exact ((φ.addConstants α).realize_onSentence N σ).mp
          (Theory.realize_sentence_of_mem (p : L₂[[α]].Theory) hσ)
      exact Theory.Model.isSatisfiable N
    · exact p.mem_or_not_mem ((φ.addConstants α).onSentence σ)

/-- Membership in `completeTypeComap`. -/
@[simp, grind =]
theorem mem_completeTypeComap_iff {L₁ : Language.{u', v'}} {L₂ : Language.{u, v}}
    [Language.Structure L₁ M] [Language.Structure L₂ M] (φ : L₁ →ᴸ L₂) [φ.IsExpansionOn M]
    (α : Type u₁) (p : (L₂.completeTheory M).CompleteType α) (σ : L₁[[α]].Sentence) :
    σ ∈ completeTypeComap (M := M) φ α p ↔ (φ.addConstants α).onSentence σ ∈ p := Iff.rfl

/-- `completeTypeComap` preserves realized types `typeOf b`. -/
@[simp]
theorem completeTypeComap_typeOf [Nonempty M] {L₁ : Language.{u', v'}} {L₂ : Language.{u, v}}
    [Language.Structure L₁ M] [Language.Structure L₂ M] (φ : L₁ →ᴸ L₂) [φ.IsExpansionOn M]
    (α : Type u₁) (b : α → M) :
    completeTypeComap (M := M) φ α ((L₂.completeTheory M).typeOf b) =
      (L₁.completeTheory M).typeOf b := by
  let : (constantsOn α).Structure M := constantsOn.structure b
  have : (φ.addConstants α).IsExpansionOn M := LHom.sumMap_isExpansionOn _ _ M
  refine SetLike.ext fun σ ↦ ?_
  change (φ.addConstants α).onSentence σ ∈ L₂[[α]].completeTheory M ↔ σ ∈ L₁[[α]].completeTheory M
  rw [FirstOrder.Language.mem_completeTheory, FirstOrder.Language.mem_completeTheory]
  exact (φ.addConstants α).realize_onSentence M σ

/-- `completeTypeComap` is continuous. -/
theorem continuous_completeTypeComap {L₁ : Language.{u', v'}} {L₂ : Language.{u, v}}
    [Language.Structure L₁ M] [Language.Structure L₂ M] (φ : L₁ →ᴸ L₂) [φ.IsExpansionOn M]
    (α : Type u₁) :
    Continuous (completeTypeComap (M := M) φ α) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro _ ⟨σ, rfl⟩
  have heq : completeTypeComap (M := M) φ α ⁻¹' (L₁.completeTheory M).typesWith σ =
      (L₂.completeTheory M).typesWith ((φ.addConstants α).onSentence σ) := by
    ext p; rfl
  rw [heq]
  exact CompleteType.isOpen_typesWith _

/-- Continuous reduct restriction map on complete types `S_α^L(A) → S_α^{L'}(A)` induced by a
language expansion `ι : L' →ᴸ L`. -/
def completeTypeReduct (ι : L' →ᴸ L) [ι.IsExpansionOn M] (A : Set M) (α : Type u₁)
    (p : (L[[A]].completeTheory M).CompleteType α) :
    (L'[[A]].completeTheory M).CompleteType α :=
  completeTypeComap (M := M) (ι.addConstants A) α p

/-- `completeTypeReduct` preserves realized types `typeOf b`. -/
@[simp]
theorem completeTypeReduct_typeOf [Nonempty M] (ι : L' →ᴸ L) [ι.IsExpansionOn M] (A : Set M)
    (α : Type u₁) (b : α → M) :
    completeTypeReduct ι A α ((L[[A]].completeTheory M).typeOf b) =
      (L'[[A]].completeTheory M).typeOf b :=
  completeTypeComap_typeOf (M := M) (ι.addConstants A) α b

/-- `completeTypeReduct` is continuous. -/
theorem continuous_completeTypeReduct (ι : L' →ᴸ L) [ι.IsExpansionOn M] (A : Set M) (α : Type u₁) :
    Continuous (completeTypeReduct (M := M) ι A α) :=
  continuous_completeTypeComap (M := M) (ι.addConstants A) α

/-- `completeTypeReduct` is surjective in a `κ`-saturated structure (`ℵ₀ ≤ κ`, `#A < κ`,
`[Finite α]`). -/
theorem surjective_completeTypeReduct [Nonempty M] (ι : L' →ᴸ L) [ι.IsExpansionOn M] (A : Set M)
    (α : Type u₁) [Finite α] {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) (hA : #A < κ)
    (hM : L.IsTypeSaturated M κ) :
    Function.Surjective (completeTypeReduct (M := M) ι A α) := by
  intro q
  let Φ : Set (L[[A]].Formula α) :=
    {ψ | ∃ φ : L'[[A]].Formula α, Formula.equivSentence φ ∈ q ∧
      ψ = (ι.addConstants A).onFormula φ}
  have hfin : ∀ Δ : Finset (L[[A]].Formula α), (Δ : Set _) ⊆ Φ →
      ∃ b : α → M, ∀ ψ ∈ Δ, ψ.Realize b := by
    classical
    intro Δ hΔ
    let pick : Δ → L'[[A]].Formula α := fun ψ ↦ Classical.choose (hΔ ψ.2)
    have hpick_mem : ∀ ψ : Δ, Formula.equivSentence (pick ψ) ∈ q :=
      fun ψ ↦ (Classical.choose_spec (hΔ ψ.2)).1
    have hpick_eq : ∀ ψ : Δ, ψ.1 = (ι.addConstants A).onFormula (pick ψ) :=
      fun ψ ↦ (Classical.choose_spec (hΔ ψ.2)).2
    let conj : L'[[A]].Formula α := Formula.iInf pick
    have hconj_mem : Formula.equivSentence conj ∈ q := by
      obtain ⟨N, bN, hbN⟩ := (L'[[A]].completeTheory M).exists_modelType_is_realized_in q
      rw [← hbN, Theory.CompleteType.formula_mem_typeOf, Formula.realize_iInf]
      intro ψ
      have := hpick_mem ψ
      rwa [← hbN, Theory.CompleteType.formula_mem_typeOf] at this
    have hex_M : ∃ b : α → M, conj.Realize b := by
      by_contra hno; push Not at hno
      let notConj : L'[[A]].Formula α := ∼conj
      let σAll : L'[[A]].Sentence :=
        (Formula.relabel Sum.inr notConj : L'[[A]].Formula (Empty ⊕ α)).iAlls α
      have hM_not : M ⊨ σAll := by
        rw [Sentence.Realize, Formula.realize_iAlls]
        intro b
        simp only [Formula.realize_relabel, notConj, Formula.realize_not]
        exact hno b
      obtain ⟨N, bN, hbN⟩ := (L'[[A]].completeTheory M).exists_modelType_is_realized_in q
      have hN_not : N ⊨ σAll :=
        Theory.realize_sentence_of_mem (L'[[A]].completeTheory M)
          (FirstOrder.Language.mem_completeTheory.mpr hM_not)
      rw [Sentence.Realize, Formula.realize_iAlls] at hN_not
      have hnb : ¬ conj.Realize bN := by simpa [notConj] using hN_not bN
      rw [← hbN, Theory.CompleteType.formula_mem_typeOf] at hconj_mem
      exact hnb hconj_mem
    obtain ⟨b, hb⟩ := hex_M
    refine ⟨b, fun ψ hψ ↦ ?_⟩
    rw [show ψ = (ι.addConstants A).onFormula (pick ⟨ψ, hψ⟩) from hpick_eq ⟨ψ, hψ⟩,
      LHom.realize_onFormula]
    exact Formula.realize_iInf.mp hb ⟨ψ, hψ⟩
  obtain ⟨b, hb⟩ := hM.realize_finite hκ hA hfin
  refine ⟨(L[[A]].completeTheory M).typeOf b, ?_⟩
  rw [completeTypeReduct_typeOf]
  refine SetLike.ext fun σ ↦ ?_
  let φ : L'[[A]].Formula α := Formula.equivSentence.symm σ
  have hσ : σ = Formula.equivSentence φ := (Formula.equivSentence.apply_symm_apply σ).symm
  rw [hσ, Theory.CompleteType.formula_mem_typeOf]
  constructor
  · intro hreal
    by_contra hnot
    have hneg : Formula.equivSentence (∼φ) ∈ q := (q.not_mem_iff (Formula.equivSentence φ)).mpr hnot
    have hmem : (ι.addConstants A).onFormula (∼φ) ∈ Φ := ⟨∼φ, hneg, rfl⟩
    have hreal' := hb _ hmem
    rw [LHom.realize_onFormula, Formula.realize_not] at hreal'
    exact hreal' hreal
  · intro hmemq
    have hmem : (ι.addConstants A).onFormula φ ∈ Φ := ⟨φ, hmemq, rfl⟩
    have hreal' := hb _ hmem
    rwa [LHom.realize_onFormula] at hreal'

/-- Restriction map on complete types `S_α(B) → S_α(A)` for `A ⊆ B`. -/
def completeTypeRestrict {B : Set M} (hAB : A ⊆ B) (α : Type u₁)
    (p : (L[[B]].completeTheory M).CompleteType α) :
    (L[[A]].completeTheory M).CompleteType α :=
  let : (L.lhomWithConstantsMap (Set.inclusion hAB)).IsExpansionOn M :=
    LHom.sumMap_isExpansionOn _ _ M
  completeTypeComap (M := M) (L.lhomWithConstantsMap (Set.inclusion hAB)) α p

/-- `completeTypeRestrict` preserves realized types `typeOf b`. -/
@[simp]
theorem completeTypeRestrict_typeOf [Nonempty M] {B : Set M} (hAB : A ⊆ B) (α : Type u₁)
    (b : α → M) :
    completeTypeRestrict hAB α ((L[[B]].completeTheory M).typeOf b) =
      (L[[A]].completeTheory M).typeOf b := by
  let : (L.lhomWithConstantsMap (Set.inclusion hAB)).IsExpansionOn M :=
    LHom.sumMap_isExpansionOn _ _ M
  exact completeTypeComap_typeOf (M := M) (L.lhomWithConstantsMap (Set.inclusion hAB)) α b

/-- `completeTypeRestrict` is continuous. -/
theorem continuous_completeTypeRestrict {B : Set M} (hAB : A ⊆ B) (α : Type u₁) :
    Continuous (completeTypeRestrict (L := L) (M := M) hAB α) := by
  let : (L.lhomWithConstantsMap (Set.inclusion hAB)).IsExpansionOn M :=
    LHom.sumMap_isExpansionOn _ _ M
  exact continuous_completeTypeComap (M := M) (L.lhomWithConstantsMap (Set.inclusion hAB)) α

/-- The realized types `Set.range (typeOf)` are dense in `(L[[A]].completeTheory M).CompleteType α`.
-/
theorem dense_range_typeOf [Nonempty M] (A : Set M) (α : Type u₁) :
    Dense (Set.range ((L[[A]].completeTheory M).typeOf : (α → M) →
      (L[[A]].completeTheory M).CompleteType α)) := by
  rw [CompleteType.isTopologicalBasis_range_typesWith.dense_iff]
  rintro _ ⟨φ, rfl⟩ ⟨p, hp⟩
  rw [DefinableSet.typesWith_eq_typeSet] at hp ⊢
  let D : L.DefinableSet A α := DefinableSet.ofFormula (Formula.equivSentence.symm φ)
  have hDne : D ≠ ⊥ := fun h0 ↦ by
    have : p ∈ DefinableSet.typeSet (⊥ : L.DefinableSet A α) := h0 ▸ hp
    rw [DefinableSet.typeSet_bot] at this
    exact this
  have hne : (D : Set (α → M)).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h0 ↦ hDne (Subtype.ext h0)
  obtain ⟨a, ha⟩ := hne
  exact ⟨(L[[A]].completeTheory M).typeOf a, (DefinableSet.memCompleteType_typeOf D a).mpr ha,
    ⟨a, rfl⟩⟩

/-- Preimage of a clopen `typeSet` under `completeTypeRestrict` is the `typeSet` of the widened
definable set `DefinableSet.mono hAB D`. -/
@[simp]
theorem preimage_completeTypeRestrict_typeSet [Nonempty M] {B : Set M} (hAB : A ⊆ B)
    (D : L.DefinableSet A α) :
    completeTypeRestrict hAB α ⁻¹' DefinableSet.typeSet D =
      DefinableSet.typeSet (DefinableSet.mono hAB D) := by
  have hcl₁ : IsClopen (completeTypeRestrict hAB α ⁻¹' DefinableSet.typeSet D) :=
    (DefinableSet.isClopen_typeSet D).preimage (continuous_completeTypeRestrict hAB α)
  have hcl₂ : IsClopen (DefinableSet.typeSet (DefinableSet.mono hAB D)) :=
    DefinableSet.isClopen_typeSet (DefinableSet.mono hAB D)
  have hsub : ∀ U V : Set ((L[[B]].completeTheory M).CompleteType α),
      IsOpen U → IsClosed V →
      (∀ b : α → M, (L[[B]].completeTheory M).typeOf b ∈ U →
        (L[[B]].completeTheory M).typeOf b ∈ V) → U ⊆ V := by
    intro U V hU hV hagree p hp
    by_contra hpV
    have hopen : IsOpen (U ∩ Vᶜ) := hU.inter hV.isOpen_compl
    obtain ⟨_, ⟨b, rfl⟩, hpU, hpVc⟩ :=
      (dense_range_typeOf (L := L) B α).exists_mem_open hopen ⟨p, hp, hpV⟩
    exact hpVc (hagree b hpU)
  refine Set.Subset.antisymm (hsub _ _ hcl₁.isOpen hcl₂.isClosed fun b hb ↦ ?_)
    (hsub _ _ hcl₂.isOpen hcl₁.isClosed fun b hb ↦ ?_)
  · simp only [Set.mem_preimage, completeTypeRestrict_typeOf] at hb ⊢
    exact (DefinableSet.memCompleteType_typeOf (DefinableSet.mono hAB D) b).mpr
      ((DefinableSet.memCompleteType_typeOf D b).mp hb)
  · simp only [Set.mem_preimage, completeTypeRestrict_typeOf] at hb ⊢
    exact (DefinableSet.memCompleteType_typeOf D b).mpr
      ((DefinableSet.memCompleteType_typeOf (DefinableSet.mono hAB D) b).mp hb)

end FiberAndReduct

end DefinableSet

/-! ### 2. Reducts, Invariance, Smoothness, Finite Satisfiability, and Definability -/

namespace KeislerMeasure

section Properties

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {M : Type w}
variable [Language.Structure L M] [Language.Structure L' M]
variable {A B : Set M} {α : Type u₁} {β : Type u₂}

/-- Language reduct of a Keisler measure `μ : L.KeislerMeasure A α` along an expansion
`ι : L' →ᴸ L`. -/
noncomputable def reduct (ι : L' →ᴸ L) [ι.IsExpansionOn M] (μ : L.KeislerMeasure A α) :
    L'.KeislerMeasure A α :=
  comap (DefinableSet.ofExpansionHom ι A α) μ

/-- Evaluation of `KeislerMeasure.reduct`. -/
@[simp, grind =]
theorem reduct_apply (ι : L' →ᴸ L) [ι.IsExpansionOn M] (μ : L.KeislerMeasure A α)
    (D : L'.DefinableSet A α) : reduct ι μ D = μ (DefinableSet.ofExpansion ι D) := by
  simp [reduct]

/-- `reduct` commutes with `restrict`. -/
@[simp]
theorem restrict_reduct (ι : L' →ᴸ L) [ι.IsExpansionOn M] (hBA : B ⊆ A)
    (μ : L.KeislerMeasure A α) :
    restrict hBA (reduct ι μ) = reduct ι (restrict hBA μ) := by
  refine FirstOrder.Language.KeislerMeasure.ext fun D ↦ ?_
  simp [reduct_apply, restrict_apply]
  rfl

/-- A global Keisler measure `μ : L.KeislerMeasure Set.univ α` is **`A`-invariant** if
`μ(φ(x, b)) = μ(φ(x, c))` whenever `b, c : Fin d → M` have the same `L`-type over `A`. -/
@[expose] def IsInvariantOver (μ : L.KeislerMeasure (Set.univ : Set M) α) (A : Set M) : Prop :=
  ∀ (d : ℕ) (φ : L.Formula (α ⊕ Fin d)) (b c : Fin d → M),
    L.SameTupleTypeOver A b c → μ (DefinableSet.ofFiber φ b) = μ (DefinableSet.ofFiber φ c)

/-- Definitional equality for `KeislerMeasure.IsInvariantOver`. -/
theorem isInvariantOver_def (μ : L.KeislerMeasure (Set.univ : Set M) α) (A : Set M) :
    IsInvariantOver μ A =
      (∀ (d : ℕ) (φ : L.Formula (α ⊕ Fin d)) (b c : Fin d → M),
        L.SameTupleTypeOver A b c →
          μ (DefinableSet.ofFiber φ b) = μ (DefinableSet.ofFiber φ c)) := rfl

/-- Unfolding equivalence for `KeislerMeasure.IsInvariantOver`. -/
@[grind =]
theorem isInvariantOver_iff {μ : L.KeislerMeasure (Set.univ : Set M) α} {A : Set M} :
    IsInvariantOver μ A ↔
      ∀ (d : ℕ) (φ : L.Formula (α ⊕ Fin d)) (b c : Fin d → M),
        L.SameTupleTypeOver A b c → μ (DefinableSet.ofFiber φ b) = μ (DefinableSet.ofFiber φ c) :=
  Iff.rfl

/-- `A`-invariance is monotone in the parameter set `A`. -/
theorem IsInvariantOver.mono {μ : L.KeislerMeasure (Set.univ : Set M) α} {A B : Set M}
    (hAB : A ⊆ B) (hμ : IsInvariantOver μ A) : IsInvariantOver μ B :=
  fun d φ b c htp ↦ hμ d φ b c (htp.mono hAB)

/-- Every `A`-invariant global Keisler measure is fixed by every `L`-automorphism fixing `A`
pointwise. -/
theorem IsInvariantOver.autPushforward_eq {μ : L.KeislerMeasure (Set.univ : Set M) α}
    (hμ : IsInvariantOver μ A) {σ : M ≃[L] M} (hσ : σ.FixesPointwise A) :
    autPushforward σ μ = μ := by
  refine FirstOrder.Language.KeislerMeasure.ext fun D ↦ ?_
  obtain ⟨d, φ, b, rfl⟩ := DefinableSet.exists_ofFiber_fin D
  rw [autPushforward_apply_fiber]
  exact hμ d φ (σ.symm ∘ b) b (hσ.symm.sameTupleTypeOver b).symm

/-- Under strong `κ`-homogeneity (`ℵ₀ ≤ κ`, `#A < κ`), `μ` is `A`-invariant iff `σ_* μ = μ` for
every `σ ∈ Aut(M/A)`. -/
theorem isInvariantOver_iff_forall_autPushforward {μ : L.KeislerMeasure (Set.univ : Set M) α}
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) (hA : #A < κ) (hM : L.IsStronglyHomogeneous M κ) :
    IsInvariantOver μ A ↔ ∀ σ : M ≃[L] M, σ.FixesPointwise A → autPushforward σ μ = μ := by
  refine ⟨fun hμ _ hσ ↦ hμ.autPushforward_eq hσ, fun haut d φ b c htp ↦ ?_⟩
  obtain ⟨σ, hσA, hσbc⟩ :=
    (L.sameTupleTypeOver_iff_exists_equiv_of_finite hκ hM hA).mp htp
  have h1 := congrArg (fun ν : L.KeislerMeasure Set.univ α ↦ ν (DefinableSet.ofFiber φ c))
    (haut σ hσA)
  rw [autPushforward_apply_fiber] at h1
  have hcomp : σ.symm ∘ c = b := by ext j; simp [← hσbc]
  rwa [hcomp] at h1

/-- A global Keisler measure `μ` is **smooth over `A`** if it is the unique global extension of
`μ|_A`. -/
@[expose] def IsSmoothOver (μ : L.KeislerMeasure (Set.univ : Set M) α) (A : Set M) : Prop :=
  ∀ ν : L.KeislerMeasure (Set.univ : Set M) α,
    restrict (Set.subset_univ A) ν = restrict (Set.subset_univ A) μ → ν = μ

/-- Definitional equality for `KeislerMeasure.IsSmoothOver`. -/
theorem isSmoothOver_def (μ : L.KeislerMeasure (Set.univ : Set M) α) (A : Set M) :
    IsSmoothOver μ A =
      (∀ ν : L.KeislerMeasure (Set.univ : Set M) α,
        restrict (Set.subset_univ A) ν = restrict (Set.subset_univ A) μ → ν = μ) := rfl

/-- Unfolding equivalence for `KeislerMeasure.IsSmoothOver`. -/
@[grind =]
theorem isSmoothOver_iff {μ : L.KeislerMeasure (Set.univ : Set M) α} {A : Set M} :
    IsSmoothOver μ A ↔
      ∀ ν : L.KeislerMeasure (Set.univ : Set M) α,
        restrict (Set.subset_univ A) ν = restrict (Set.subset_univ A) μ → ν = μ := Iff.rfl

/-- Smoothness is monotone in the parameter set `A`. -/
theorem IsSmoothOver.mono {μ : L.KeislerMeasure (Set.univ : Set M) α} {A B : Set M}
    (hAB : A ⊆ B) (hμ : IsSmoothOver μ A) : IsSmoothOver μ B := fun ν hν ↦
  hμ ν (by rw [← restrict_restrict hAB (Set.subset_univ B), hν, restrict_restrict])

/-- Every global Keisler measure smooth over `A` is fixed by every `L`-automorphism fixing `A`
pointwise. -/
theorem IsSmoothOver.autPushforward_eq {μ : L.KeislerMeasure (Set.univ : Set M) α}
    (hμ : IsSmoothOver μ A) {σ : M ≃[L] M} (hσ : σ.FixesPointwise A) :
    autPushforward σ μ = μ := by
  refine hμ (autPushforward σ μ) ?_
  refine FirstOrder.Language.KeislerMeasure.ext fun D ↦ ?_
  rw [restrict_apply, autPushforward_apply, DefinableSet.mapEquiv_mono_of_fixesPointwise hσ.symm D,
    restrict_apply]

/-- Under strong `κ`-homogeneity (`ℵ₀ ≤ κ`, `#A < κ`), every global Keisler measure smooth over
`A` is `A`-invariant. -/
theorem IsSmoothOver.isInvariantOver {μ : L.KeislerMeasure (Set.univ : Set M) α}
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) (hA : #A < κ) (hM : L.IsStronglyHomogeneous M κ)
    (hμ : IsSmoothOver μ A) : IsInvariantOver μ A :=
  (isInvariantOver_iff_forall_autPushforward hκ hA hM).mpr fun _ hσ ↦ hμ.autPushforward_eq hσ

/-- A local measure `η : L.KeislerMeasure A α` is **smooth over `A`** if it admits a unique global
extension to `Set.univ`. -/
@[expose] def IsSmoothOn (η : L.KeislerMeasure A α) : Prop :=
  ∃! μ : L.KeislerMeasure (Set.univ : Set M) α, restrict (Set.subset_univ A) μ = η

/-- Every realized Dirac measure `dirac L Set.univ α a` with `∀ i, a i ∈ A` is smooth over `A`
(when `[Finite α]`). -/
theorem isSmoothOver_dirac_of_mem [Finite α] {a : α → M} (ha : ∀ i, a i ∈ A) :
    IsSmoothOver (FirstOrder.Language.KeislerMeasure.dirac L (Set.univ : Set M) α a) A := by
  intro ν hν
  let singA : L.DefinableSet A α :=
    ⟨{x : α → M | x = a}, by
      have hcoord : ∀ i : α, A.Definable L {x : α → M | x i = a i} := fun i ↦
        ⟨(Term.var i).equal (L.con (⟨a i, ha i⟩ : ↥A)).term, by ext x; simp⟩
      convert Set.definable_iInter_of_finite hcoord using 1
      ext x; simp [funext_iff]⟩
  have h1 : ν (DefinableSet.mono (Set.subset_univ A) singA) = 1 := by
    have h := congrArg (fun η : L.KeislerMeasure A α ↦ η singA) hν
    rw [restrict_apply, restrict_apply, FirstOrder.Language.KeislerMeasure.dirac_apply_of_mem] at h
    · exact h
    · exact rfl
  refine FirstOrder.Language.KeislerMeasure.ext fun D ↦ ?_
  by_cases haD : a ∈ D
  · rw [FirstOrder.Language.KeislerMeasure.dirac_apply_of_mem a haD]
    have hle : DefinableSet.mono (Set.subset_univ A) singA ≤ D := by
      rintro x hx; change x = a at hx; rwa [hx]
    exact le_antisymm (ν.le_one D) (h1 ▸ ν.mono hle)
  · rw [FirstOrder.Language.KeislerMeasure.dirac_apply_of_notMem a haD]
    have hle : DefinableSet.mono (Set.subset_univ A) singA ≤ Dᶜ := by
      rintro x hx; change x = a at hx; rwa [hx]
    have hDc : ν Dᶜ = 1 := le_antisymm (ν.le_one Dᶜ) (h1 ▸ ν.mono hle)
    rw [ν.map_compl] at hDc; linarith

/-- A global Keisler measure `μ : L.KeislerMeasure Set.univ α` is **finitely satisfiable in `A`**
if every global definable set of positive `μ`-measure contains a tuple from `A`. -/
@[expose] def IsFinitelySatisfiableIn (μ : L.KeislerMeasure (Set.univ : Set M) α) (A : Set M) :
    Prop :=
  ∀ D : L.DefinableSet (Set.univ : Set M) α, 0 < μ D → ∃ a : α → M, (∀ i, a i ∈ A) ∧ a ∈ D

/-- Definitional equality for `KeislerMeasure.IsFinitelySatisfiableIn`. -/
theorem isFinitelySatisfiableIn_def (μ : L.KeislerMeasure (Set.univ : Set M) α) (A : Set M) :
    IsFinitelySatisfiableIn μ A =
      (∀ D : L.DefinableSet (Set.univ : Set M) α,
        0 < μ D → ∃ a : α → M, (∀ i, a i ∈ A) ∧ a ∈ D) := rfl

/-- Unfolding equivalence for `KeislerMeasure.IsFinitelySatisfiableIn`. -/
@[grind =]
theorem isFinitelySatisfiableIn_iff {μ : L.KeislerMeasure (Set.univ : Set M) α} {A : Set M} :
    IsFinitelySatisfiableIn μ A ↔
      ∀ D : L.DefinableSet (Set.univ : Set M) α,
        0 < μ D → ∃ a : α → M, (∀ i, a i ∈ A) ∧ a ∈ D := Iff.rfl

/-- Finite satisfiability is monotone in the parameter set `A`. -/
theorem IsFinitelySatisfiableIn.mono {μ : L.KeislerMeasure (Set.univ : Set M) α} {A B : Set M}
    (hAB : A ⊆ B) (hμ : IsFinitelySatisfiableIn μ A) : IsFinitelySatisfiableIn μ B :=
  fun D hD ↦ let ⟨a, haA, haD⟩ := hμ D hD; ⟨a, fun i ↦ hAB (haA i), haD⟩

/-- Every global Keisler measure finitely satisfiable in `A` is `A`-invariant. -/
theorem IsFinitelySatisfiableIn.isInvariantOver {μ : L.KeislerMeasure (Set.univ : Set M) α}
    (hfs : IsFinitelySatisfiableIn μ A) : IsInvariantOver μ A := by
  intro d φ b c htp
  let Db : L.DefinableSet (Set.univ : Set M) α := DefinableSet.ofFiber φ b
  let Dc : L.DefinableSet (Set.univ : Set M) α := DefinableSet.ofFiber φ c
  have hsym0 : ∀ a : α → M, (∀ i, a i ∈ A) → ¬ a ∈ (Db \ Dc) ⊔ (Dc \ Db) := by
    intro a haA hmem
    let ψ : L[[A]].Formula (Fin d) :=
      ((L.lhomWithConstants A).onFormula φ).subst
        (Sum.elim (fun i ↦ (L.con (⟨a i, haA i⟩ : ↥A)).term) Term.var)
    have hψ : ∀ e : Fin d → M, ψ.Realize e ↔ φ.Realize (Sum.elim a e) := fun e ↦ by
      rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize, LHom.realize_onFormula]
      refine Eq.to_iff (congrArg φ.Realize ?_); ext (_ | _) <;> simp
    have hbc : φ.Realize (Sum.elim a b) ↔ φ.Realize (Sum.elim a c) :=
      (hψ b).symm.trans ((sameTupleTypeOver_iff.mp htp ψ).trans (hψ c))
    rcases hmem with ⟨hb, hnc⟩ | ⟨hc, hnb⟩
    · exact hnc (hbc.mp hb)
    · exact hnb (hbc.mpr hc)
  have hzero : μ ((Db \ Dc) ⊔ (Dc \ Db)) = 0 := by
    by_contra hne
    have hpos : 0 < μ ((Db \ Dc) ⊔ (Dc \ Db)) :=
      lt_of_le_of_ne (μ.apply_nonneg _) (Ne.symm hne)
    obtain ⟨a, haA, ha⟩ := hfs _ hpos
    exact hsym0 a haA ha
  have hlip : |μ Db - μ Dc| ≤ μ ((Db \ Dc) ⊔ (Dc \ Db)) := by
    simpa only [toCharge_apply] using (toCharge μ).abs_sub_le_symmDiff Db Dc
  rw [hzero] at hlip
  have habs0 : |μ Db - μ Dc| = 0 := le_antisymm hlip (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp habs0)

/-- Finite satisfiability is preserved under language reducts. -/
theorem IsFinitelySatisfiableIn.reduct (ι : L' →ᴸ L) [ι.IsExpansionOn M]
    {μ : L.KeislerMeasure (Set.univ : Set M) α} (hfs : IsFinitelySatisfiableIn μ A) :
    IsFinitelySatisfiableIn (reduct ι μ) A := fun D hD ↦ by
  rw [reduct_apply] at hD
  exact hfs (DefinableSet.ofExpansion ι D) hD

/-- Realization of every complete `β`-type over `A` in a `κ`-saturated structure (`ℵ₀ ≤ κ`,
`#A < κ`, `[Finite β]`). -/
theorem exists_typeOf_eq_of_isTypeSaturated [Nonempty M] [Finite β] {κ : Cardinal.{w}}
    (hκ : ℵ₀ ≤ κ) (hA : #A < κ) (hM : L.IsTypeSaturated M κ)
    (q : (L[[A]].completeTheory M).CompleteType β) :
    ∃ b : β → M, (L[[A]].completeTheory M).typeOf b = q := by
  let Φ : Set (L[[A]].Formula β) := {ψ | Formula.equivSentence ψ ∈ q}
  have hfin : ∀ Δ : Finset (L[[A]].Formula β), (Δ : Set _) ⊆ Φ →
      ∃ b : β → M, ∀ ψ ∈ Δ, ψ.Realize b := fun Δ hΔ ↦ by
    let conj : L[[A]].Formula β := Formula.iInf fun ψ : Δ ↦ ψ.1
    have hconj : Formula.equivSentence conj ∈ q := by
      obtain ⟨N, bN, hbN⟩ := (L[[A]].completeTheory M).exists_modelType_is_realized_in q
      rw [← hbN, Theory.CompleteType.formula_mem_typeOf, Formula.realize_iInf]
      intro ψ
      have hψq : Formula.equivSentence ψ.1 ∈ q := hΔ ψ.2
      rwa [← hbN, Theory.CompleteType.formula_mem_typeOf] at hψq
    have hex_M : ∃ b : β → M, conj.Realize b := by
      by_contra hno; push Not at hno
      let notConj : L[[A]].Formula β := ∼conj
      let σAll : L[[A]].Sentence :=
        (Formula.relabel Sum.inr notConj : L[[A]].Formula (Empty ⊕ β)).iAlls β
      have hM_not : M ⊨ σAll := by
        rw [Sentence.Realize, Formula.realize_iAlls]
        intro b; simp only [Formula.realize_relabel, notConj, Formula.realize_not]; exact hno b
      obtain ⟨N, bN, hbN⟩ := (L[[A]].completeTheory M).exists_modelType_is_realized_in q
      have hN_not : N ⊨ σAll :=
        Theory.realize_sentence_of_mem (L[[A]].completeTheory M)
          (FirstOrder.Language.mem_completeTheory.mpr hM_not)
      rw [Sentence.Realize, Formula.realize_iAlls] at hN_not
      have hnb : ¬ conj.Realize bN := by simpa [notConj] using hN_not bN
      rw [← hbN, Theory.CompleteType.formula_mem_typeOf] at hconj
      exact hnb hconj
    obtain ⟨b, hb⟩ := hex_M
    exact ⟨b, fun ψ hψ ↦ Formula.realize_iInf.mp hb ⟨ψ, hψ⟩⟩
  obtain ⟨b, hb⟩ := hM.realize_finite hκ hA hfin
  refine ⟨b, SetLike.ext fun σ ↦ ?_⟩
  let ψ : L[[A]].Formula β := Formula.equivSentence.symm σ
  rw [show σ = Formula.equivSentence ψ from (Formula.equivSentence.apply_symm_apply σ).symm,
    Theory.CompleteType.formula_mem_typeOf]
  constructor
  · intro hreal
    by_contra hnot
    have hneg : Formula.equivSentence (∼ψ) ∈ q := (q.not_mem_iff _).mpr hnot
    exact (Formula.realize_not.mp (hb (∼ψ) hneg)) hreal
  · exact fun hmem ↦ hb ψ hmem

/-- A global Keisler measure `μ : L.KeislerMeasure Set.univ α` is **definable over `A`** if it is
`A`-invariant and for every `d : ℕ` and `φ : L.Formula (α ⊕ Fin d)`, the fiber map
`b ↦ μ(φ(x, b))` extends to a continuous function `F_{μ, A}^φ : S_d(A) → ℝ`. -/
@[expose] def IsDefinableOver [Nonempty M] (μ : L.KeislerMeasure (Set.univ : Set M) α)
    (A : Set M) : Prop :=
  IsInvariantOver μ A ∧ ∀ (d : ℕ) (φ : L.Formula (α ⊕ Fin d)),
    ∃ F : (L[[A]].completeTheory M).CompleteType (Fin d) → ℝ,
      Continuous F ∧ ∀ b : Fin d → M,
        F ((L[[A]].completeTheory M).typeOf b) = μ (DefinableSet.ofFiber φ b)

/-- Definitional equality for `KeislerMeasure.IsDefinableOver`. -/
theorem isDefinableOver_def [Nonempty M] (μ : L.KeislerMeasure (Set.univ : Set M) α) (A : Set M) :
    IsDefinableOver μ A =
      (IsInvariantOver μ A ∧ ∀ (d : ℕ) (φ : L.Formula (α ⊕ Fin d)),
        ∃ F : (L[[A]].completeTheory M).CompleteType (Fin d) → ℝ,
          Continuous F ∧ ∀ b : Fin d → M,
            F ((L[[A]].completeTheory M).typeOf b) = μ (DefinableSet.ofFiber φ b)) := rfl

/-- Unfolding equivalence for `KeislerMeasure.IsDefinableOver`. -/
@[grind =]
theorem isDefinableOver_iff [Nonempty M] {μ : L.KeislerMeasure (Set.univ : Set M) α} {A : Set M} :
    IsDefinableOver μ A ↔
      IsInvariantOver μ A ∧ ∀ (d : ℕ) (φ : L.Formula (α ⊕ Fin d)),
        ∃ F : (L[[A]].completeTheory M).CompleteType (Fin d) → ℝ,
          Continuous F ∧ ∀ b : Fin d → M,
            F ((L[[A]].completeTheory M).typeOf b) = μ (DefinableSet.ofFiber φ b) := Iff.rfl

/-- Definability is monotone in the parameter set `A`. -/
theorem IsDefinableOver.mono [Nonempty M] {μ : L.KeislerMeasure (Set.univ : Set M) α}
    {A B : Set M} (hAB : A ⊆ B) (hμ : IsDefinableOver μ A) : IsDefinableOver μ B := by
  refine ⟨hμ.1.mono hAB, fun d φ ↦ ?_⟩
  obtain ⟨F, hFcont, hFval⟩ := hμ.2 d φ
  refine ⟨F ∘ DefinableSet.completeTypeRestrict hAB (Fin d),
    hFcont.comp (DefinableSet.continuous_completeTypeRestrict hAB (Fin d)), fun b ↦ ?_⟩
  simp only [Function.comp_apply, DefinableSet.completeTypeRestrict_typeOf, hFval]

/-- The unique continuous fiber map `F_{μ, A}^φ : C(S_d(A), ℝ)` of an `A`-definable measure `μ`. -/
noncomputable def IsDefinableOver.fiberFunc [Nonempty M]
    {μ : L.KeislerMeasure (Set.univ : Set M) α}
    (hμ : IsDefinableOver μ A) (d : ℕ) (φ : L.Formula (α ⊕ Fin d)) :
    C((L[[A]].completeTheory M).CompleteType (Fin d), ℝ) :=
  ⟨(hμ.2 d φ).choose, (hμ.2 d φ).choose_spec.1⟩

/-- Evaluation of `IsDefinableOver.fiberFunc` on realized types `typeOf b`. -/
@[simp]
theorem IsDefinableOver.fiberFunc_typeOf [Nonempty M]
    {μ : L.KeislerMeasure (Set.univ : Set M) α}
    (hμ : IsDefinableOver μ A) (d : ℕ) (φ : L.Formula (α ⊕ Fin d)) (b : Fin d → M) :
    hμ.fiberFunc d φ ((L[[A]].completeTheory M).typeOf b) = μ (DefinableSet.ofFiber φ b) :=
  (hμ.2 d φ).choose_spec.2 b

/-- Uniqueness of the continuous fiber map `F_{μ, A}^φ` (by density of realized types). -/
theorem IsDefinableOver.fiberFunc_unique [Nonempty M]
    {μ : L.KeislerMeasure (Set.univ : Set M) α} (hμ : IsDefinableOver μ A)
    (d : ℕ) (φ : L.Formula (α ⊕ Fin d))
    {G : (L[[A]].completeTheory M).CompleteType (Fin d) → ℝ} (hGcont : Continuous G)
    (hGval : ∀ b : Fin d → M,
      G ((L[[A]].completeTheory M).typeOf b) = μ (DefinableSet.ofFiber φ b)) :
    G = hμ.fiberFunc d φ :=
  DenseRange.equalizer (DefinableSet.dense_range_typeOf (L := L) (M := M) A (Fin d))
    hGcont (hμ.fiberFunc d φ).continuous (funext fun b ↦ by simp [hGval])

/-- A global Keisler measure `μ` is **generically stable over `A`** if it is both definable over `A`
and finitely satisfiable in `A`. -/
@[expose] def IsGenericallyStableOver [Nonempty M] (μ : L.KeislerMeasure (Set.univ : Set M) α)
    (A : Set M) : Prop :=
  IsDefinableOver μ A ∧ IsFinitelySatisfiableIn μ A

/-- Definitional equality for `KeislerMeasure.IsGenericallyStableOver`. -/
theorem isGenericallyStableOver_def [Nonempty M] (μ : L.KeislerMeasure (Set.univ : Set M) α)
    (A : Set M) :
    IsGenericallyStableOver μ A = (IsDefinableOver μ A ∧ IsFinitelySatisfiableIn μ A) := rfl

/-- Unfolding equivalence for `KeislerMeasure.IsGenericallyStableOver`. -/
@[simp, grind =]
theorem isGenericallyStableOver_iff [Nonempty M] {μ : L.KeislerMeasure (Set.univ : Set M) α}
    {A : Set M} :
    IsGenericallyStableOver μ A ↔ IsDefinableOver μ A ∧ IsFinitelySatisfiableIn μ A := Iff.rfl

/-- **Reduct Preservation of Generic Stability**: in a `κ`-saturated structure `M` (`ℵ₀ ≤ κ`,
`#A < κ`), if `μ : L.KeislerMeasure Set.univ α` is generically stable over `A`, then its
`L'`-reduct `reduct ι μ` along any expansion `ι : L' →ᴸ L` is generically stable over `A`. -/
theorem IsGenericallyStableOver.reduct [Nonempty M] (ι : L' →ᴸ L) [ι.IsExpansionOn M]
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) (hA : #A < κ) (hM : L.IsTypeSaturated M κ)
    {μ : L.KeislerMeasure (Set.univ : Set M) α} (hgs : IsGenericallyStableOver μ A) :
    IsGenericallyStableOver (KeislerMeasure.reduct ι μ) A := by
  have hfs' : IsFinitelySatisfiableIn (KeislerMeasure.reduct ι μ) A := hgs.2.reduct ι
  have hinv' : IsInvariantOver (KeislerMeasure.reduct ι μ) A := hfs'.isInvariantOver
  refine ⟨⟨hinv', fun d φ' ↦ ?_⟩, hfs'⟩
  let φ : L.Formula (α ⊕ Fin d) := ι.onFormula φ'
  have hfiber_eq : ∀ b : Fin d → M,
      DefinableSet.ofExpansion ι (DefinableSet.ofFiber φ' b) = DefinableSet.ofFiber φ b :=
    fun b ↦ by
      refine DefinableSet.ext fun a ↦ ?_
      simp [φ, LHom.realize_onFormula]
  let F := hgs.1.fiberFunc d φ
  let s := DefinableSet.completeTypeReduct (M := M) ι A (Fin d)
  have hs_cont : Continuous s := DefinableSet.continuous_completeTypeReduct ι A (Fin d)
  have hs_surj : Function.Surjective s :=
    DefinableSet.surjective_completeTypeReduct ι A (Fin d) hκ hA hM
  have hfactors : ∀ q₁ q₂, s q₁ = s q₂ → F q₁ = F q₂ := by
    intro q₁ q₂ hs12
    obtain ⟨b₁, rfl⟩ := exists_typeOf_eq_of_isTypeSaturated hκ hA hM q₁
    obtain ⟨b₂, rfl⟩ := exists_typeOf_eq_of_isTypeSaturated hκ hA hM q₂
    change DefinableSet.completeTypeReduct ι A (Fin d) _ =
      DefinableSet.completeTypeReduct ι A (Fin d) _ at hs12
    rw [DefinableSet.completeTypeReduct_typeOf, DefinableSet.completeTypeReduct_typeOf] at hs12
    have htp' : L'.SameTupleTypeOver A b₁ b₂ :=
      (L'.sameTupleTypeOver_iff_typeOf_eq).mpr hs12
    simp only [F, IsDefinableOver.fiberFunc_typeOf, ← hfiber_eq]
    simpa only [reduct_apply] using hinv' d φ' b₁ b₂ htp'
  let F' : (L'[[A]].completeTheory M).CompleteType (Fin d) → ℝ :=
    fun q' ↦ F (hs_surj q').choose
  have hF'comp : ∀ q, F' (s q) = F q := fun q ↦
    hfactors _ _ (hs_surj (s q)).choose_spec
  have hF'cont : Continuous F' := by
    rw [continuous_iff_isClosed]
    intro C hC
    have hpre : F' ⁻¹' C = s '' (F ⁻¹' C) := by
      ext q'
      constructor
      · intro hq'
        obtain ⟨q, rfl⟩ := hs_surj q'
        exact ⟨q, by simpa only [Set.mem_preimage, hF'comp] using hq', rfl⟩
      · rintro ⟨q, hq, rfl⟩
        simpa only [Set.mem_preimage, hF'comp] using hq
    rw [hpre]
    exact ((hC.preimage F.continuous).isCompact.image hs_cont).isClosed
  refine ⟨F', hF'cont, fun b ↦ ?_⟩
  rw [← DefinableSet.completeTypeReduct_typeOf ι A (Fin d) b, hF'comp]
  simp [F, hfiber_eq]

/-! ### 3. Borel-Definability and Morley Product -/

/-- A global Keisler measure `μ : L.KeislerMeasure Set.univ α` is **Borel-definable over `A`** if
it is `A`-invariant and every fiber function `b ↦ μ(φ(x, b))` extends to a Borel-measurable
function on `S_d(A)`. -/
@[expose] def IsBorelDefinableOver [Nonempty M] (μ : L.KeislerMeasure (Set.univ : Set M) α)
    (A : Set M) : Prop :=
  IsInvariantOver μ A ∧ ∀ (d : ℕ) (φ : L.Formula (α ⊕ Fin d)),
    let : MeasurableSpace ((L[[A]].completeTheory M).CompleteType (Fin d)) := borel _
    ∃ F : (L[[A]].completeTheory M).CompleteType (Fin d) → ℝ,
      Measurable F ∧ ∀ b : Fin d → M,
        F ((L[[A]].completeTheory M).typeOf b) = μ (DefinableSet.ofFiber φ b)

/-- Every `A`-definable Keisler measure is Borel-definable over `A`. -/
theorem IsDefinableOver.isBorelDefinableOver [Nonempty M]
    {μ : L.KeislerMeasure (Set.univ : Set M) α}
    (hμ : IsDefinableOver μ A) : IsBorelDefinableOver μ A := by
  refine ⟨hμ.1, fun d φ ↦ ?_⟩
  let : MeasurableSpace ((L[[A]].completeTheory M).CompleteType (Fin d)) := borel _
  have : BorelSpace ((L[[A]].completeTheory M).CompleteType (Fin d)) := ⟨rfl⟩
  obtain ⟨F, hFcont, hFval⟩ := hμ.2 d φ
  exact ⟨F, hFcont.measurable, hFval⟩

/-- Pushforward of the regular Borel probability measure `(ν|_B).toBorelMeasure` along the
type-restriction map `S_β(B) → S_β(A)` equals `(ν|_A).toBorelMeasure`. -/
theorem map_toBorelMeasure_completeTypeRestrict [Nonempty M] {A B : Set M} (hAB : A ⊆ B)
    (ν : L.KeislerMeasure B β) :
    let : MeasurableSpace ((L[[B]].completeTheory M).CompleteType β) := borel _
    let : MeasurableSpace ((L[[A]].completeTheory M).CompleteType β) := borel _
    Measure.map (DefinableSet.completeTypeRestrict hAB β) (toBorelMeasure ν) =
      toBorelMeasure (restrict hAB ν) := by
  let : MeasurableSpace ((L[[B]].completeTheory M).CompleteType β) := borel _
  let : MeasurableSpace ((L[[A]].completeTheory M).CompleteType β) := borel _
  have : BorelSpace ((L[[B]].completeTheory M).CompleteType β) := ⟨rfl⟩
  have : BorelSpace ((L[[A]].completeTheory M).CompleteType β) := ⟨rfl⟩
  have : IsProbabilityMeasure (toBorelMeasure ν) := toBorelMeasure_isProbabilityMeasure ν
  have : IsProbabilityMeasure (toBorelMeasure (restrict hAB ν)) :=
    toBorelMeasure_isProbabilityMeasure (restrict hAB ν)
  have hcont := DefinableSet.continuous_completeTypeRestrict (L := L) (M := M) hAB β
  have hmeas : Measurable (DefinableSet.completeTypeRestrict (L := L) (M := M) hAB β) :=
    hcont.measurable
  have hprob : IsProbabilityMeasure
      (Measure.map (DefinableSet.completeTypeRestrict hAB β) (toBorelMeasure ν)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hreg :
      (Measure.map (DefinableSet.completeTypeRestrict hAB β) (toBorelMeasure ν)).Regular := by
    have : (toBorelMeasure ν).Regular := toBorelMeasure_regular ν
    let f := DefinableSet.completeTypeRestrict (L := L) (M := M) hAB β
    have hinner_meas : Measure.InnerRegularWRT (Measure.map f (toBorelMeasure ν))
        IsCompact MeasurableSet := by
      intro s hs r hr
      rw [Measure.map_apply hmeas hs] at hr
      obtain ⟨K, hKs, hKcomp, hKr⟩ :=
        Measure.InnerRegularCompactLTTop.innerRegular ⟨hmeas hs, measure_ne_top _ _⟩ r hr
      refine ⟨f '' K, Set.image_subset_iff.mpr hKs, hKcomp.image hcont, ?_⟩
      rw [Measure.map_apply hmeas (hKcomp.image hcont).isClosed.measurableSet]
      exact hKr.trans_le (measure_mono (Set.subset_preimage_image f K))
    have : (Measure.map f (toBorelMeasure ν)).OuterRegular := by
      refine ⟨fun s hs r hr ↦ ?_⟩
      by_cases hrtop : r = ⊤
      · subst hrtop
        exact ⟨Set.univ, Set.subset_univ s, isOpen_univ, measure_lt_top _ _⟩
      · have hs_le : Measure.map f (toBorelMeasure ν) s ≤ 1 := by
          simpa only [measure_univ] using
            measure_mono (μ := Measure.map f (toBorelMeasure ν)) (Set.subset_univ s)
        have hlt1 : Measure.map f (toBorelMeasure ν) s < ⊤ :=
          hs_le.trans_lt ENNReal.one_lt_top
        by_cases hr1 : 1 < r
        · exact ⟨Set.univ, Set.subset_univ s, isOpen_univ, by simpa only [measure_univ] using hr1⟩
        · have hr_le1 : r ≤ 1 := not_lt.mp hr1
          have hsc : Measure.map f (toBorelMeasure ν) sᶜ =
              1 - Measure.map f (toBorelMeasure ν) s := by
            rw [measure_compl hs hlt1.ne, measure_univ]
          have hsub_lt : 1 - r < Measure.map f (toBorelMeasure ν) sᶜ := by
            rw [hsc, ← ENNReal.toReal_lt_toReal (ENNReal.sub_ne_top ENNReal.one_ne_top)
              (ENNReal.sub_ne_top ENNReal.one_ne_top),
              ENNReal.toReal_sub_of_le hr_le1 ENNReal.one_ne_top,
              ENNReal.toReal_sub_of_le hs_le ENNReal.one_ne_top]
            have hlt_real : (Measure.map f (toBorelMeasure ν) s).toReal < r.toReal :=
              (ENNReal.toReal_lt_toReal hlt1.ne hrtop).mpr hr
            linarith
          obtain ⟨K, hKsc, hKcomp, hKr⟩ := hinner_meas hs.compl (1 - r) hsub_lt
          refine ⟨Kᶜ, Set.subset_compl_comm.mp hKsc, hKcomp.isClosed.isOpen_compl, ?_⟩
          rw [measure_compl hKcomp.isClosed.measurableSet (measure_ne_top _ _), measure_univ]
          have hK_le1 : Measure.map f (toBorelMeasure ν) K ≤ 1 := by
            simpa only [measure_univ] using
              measure_mono (μ := Measure.map f (toBorelMeasure ν)) (Set.subset_univ K)
          rw [← ENNReal.toReal_lt_toReal (ENNReal.sub_ne_top ENNReal.one_ne_top) hrtop,
            ENNReal.toReal_sub_of_le hK_le1 ENNReal.one_ne_top]
          have hKr_real : (1 - r).toReal < (Measure.map f (toBorelMeasure ν) K).toReal :=
            (ENNReal.toReal_lt_toReal (ENNReal.sub_ne_top ENNReal.one_ne_top)
              (measure_ne_top _ _)).mpr hKr
          rw [ENNReal.toReal_sub_of_le hr_le1 ENNReal.one_ne_top] at hKr_real
          linarith
    exact ⟨fun _ hU r hr ↦ hinner_meas hU.measurableSet r hr⟩
  refine borelMeasure_eq_of_forall_typeSet_eq _ _ hreg (toBorelMeasure_regular (restrict hAB ν))
    fun D ↦ ?_
  rw [Measure.map_apply hmeas (DefinableSet.isClosed_typeSet D).measurableSet,
    DefinableSet.preimage_completeTypeRestrict_typeSet]
  have hreal : (toBorelMeasure ν).real (DefinableSet.typeSet (DefinableSet.mono hAB D)) =
      (toBorelMeasure (restrict hAB ν)).real (DefinableSet.typeSet D) := by
    rw [toBorelMeasure_real_typeSet, toBorelMeasure_real_typeSet, restrict_apply]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

/-- Section of a global definable set `S : L.DefinableSet Set.univ (α ⊕ β)` at `b : β → M`. -/
def DefinableSet.sectionRight (S : L.DefinableSet (Set.univ : Set M) (α ⊕ β)) (b : β → M) :
    L.DefinableSet (Set.univ : Set M) α :=
  ⟨{a : α → M | Sum.elim a b ∈ S}, by
    obtain ⟨d, φ, c, hS⟩ := DefinableSet.exists_ofFiber_fin S
    let φ' : L.Formula (α ⊕ (β ⊕ Fin d)) :=
      φ.relabel (Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr))
    have heq : {a : α → M | Sum.elim a b ∈ S} = φ'.fiber M (Sum.elim b c) := by
      ext a
      simp only [Set.mem_ofPred_eq, Formula.mem_fiber_iff, φ', Formula.realize_relabel]
      have hmem : Sum.elim a b ∈ S ↔ φ.Realize (Sum.elim (Sum.elim a b) c) := by
        rw [hS, DefinableSet.mem_ofFiber_iff]
      rw [hmem]
      refine Eq.to_iff (congrArg φ.Realize ?_)
      ext ((i | j) | k) <;> rfl
    rw [heq]
    exact φ'.definable_fiber (Sum.elim b c)⟩

/-- Membership in `DefinableSet.sectionRight`. -/
@[simp, grind =]
theorem DefinableSet.mem_sectionRight_iff (S : L.DefinableSet (Set.univ : Set M) (α ⊕ β))
    (b : β → M) (a : α → M) :
    a ∈ DefinableSet.sectionRight S b ↔ Sum.elim a b ∈ S := Iff.rfl

/-- Existence of a small parameter set `B ⊇ A` and Borel-measurable fiber function
`F : S_β(B) → ℝ` computing `b ↦ μ (DefinableSet.sectionRight S b)` for a Borel-definable measure
`μ`. -/
theorem exists_borel_sectionFunc [Nonempty M] [Finite β]
    {μ : L.KeislerMeasure (Set.univ : Set M) α} (hμ : IsBorelDefinableOver μ A)
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) (hA : #A < κ) (hM : L.IsTypeSaturated M κ)
    (S : L.DefinableSet (Set.univ : Set M) (α ⊕ β)) :
    ∃ (B : Set M), A ⊆ B ∧ #B < κ ∧
      let : MeasurableSpace ((L[[B]].completeTheory M).CompleteType β) := borel _
      ∃ F : (L[[B]].completeTheory M).CompleteType β → ℝ,
        Measurable F ∧ ∀ b : β → M,
          F ((L[[B]].completeTheory M).typeOf b) = μ (DefinableSet.sectionRight S b) := by
  classical
  obtain ⟨k, φ, c, hS⟩ := DefinableSet.exists_ofFiber_fin S
  let B₀ : Set M := A ∪ Set.range c
  have hAB₀ : A ⊆ B₀ := Set.subset_union_left
  have hB₀ : #B₀ < κ := by
    have : Finite (Set.range c) := Set.finite_range c
    exact (Cardinal.mk_union_le A (Set.range c)).trans_lt
      (Cardinal.add_lt_of_lt hκ hA ((Cardinal.lt_aleph0_of_finite _).trans_le hκ))
  obtain ⟨nβ, ⟨eβ⟩⟩ := Finite.exists_equiv_fin β
  let eAll : β ⊕ Fin k ≃ Fin (nβ + k) :=
    (_root_.Equiv.sumCongr eβ (_root_.Equiv.refl (Fin k))).trans finSumFinEquiv
  let φ' : L.Formula (α ⊕ Fin (nβ + k)) :=
    φ.relabel (Sum.elim (Sum.elim Sum.inl (fun j ↦ Sum.inr (eAll (Sum.inl j))))
      (fun l ↦ Sum.inr (eAll (Sum.inr l))))
  have hφ'_sec : ∀ b : β → M,
      DefinableSet.sectionRight S b =
        DefinableSet.ofFiber φ' (Sum.elim b c ∘ eAll.symm) := fun b ↦ by
    refine DefinableSet.ext fun a ↦ ?_
    simp only [DefinableSet.mem_sectionRight_iff, DefinableSet.mem_ofFiber_iff, φ',
      Formula.realize_relabel]
    rw [hS, DefinableSet.mem_ofFiber_iff]
    refine Eq.to_iff (congrArg φ.Realize ?_)
    ext ((i | j) | l) <;> simp
  obtain ⟨F₀_raw, hF₀_meas, hF₀_val⟩ := hμ.2 (nβ + k) φ'
  let embedType : (L[[B₀]].completeTheory M).CompleteType β →
      (L[[A]].completeTheory M).CompleteType (Fin (nβ + k)) := fun q ↦
    let b := (exists_typeOf_eq_of_isTypeSaturated hκ hB₀ hM q).choose
    (L[[A]].completeTheory M).typeOf (Sum.elim b c ∘ eAll.symm)
  have hembed_typeOf : ∀ b : β → M,
      embedType ((L[[B₀]].completeTheory M).typeOf b) =
        (L[[A]].completeTheory M).typeOf (Sum.elim b c ∘ eAll.symm) := by
    intro b
    let b' := (exists_typeOf_eq_of_isTypeSaturated hκ hB₀ hM
      ((L[[B₀]].completeTheory M).typeOf b)).choose
    have hb' : (L[[B₀]].completeTheory M).typeOf b' = (L[[B₀]].completeTheory M).typeOf b :=
      (exists_typeOf_eq_of_isTypeSaturated hκ hB₀ hM _).choose_spec
    have htpB₀ : L.SameTupleTypeOver B₀ b' b := (L.sameTupleTypeOver_iff_typeOf_eq).mpr hb'
    rw [← L.sameTupleTypeOver_iff_typeOf_eq]
    rw [sameTupleTypeOver_iff] at htpB₀ ⊢
    intro ψ
    let ψ_B₀ : L[[B₀]].Formula β :=
      ((L.lhomWithConstantsMap (Set.inclusion hAB₀)).onFormula ψ).subst fun idx ↦
        match eAll.symm idx with
        | Sum.inl j => Term.var j
        | Sum.inr l => (L.con (⟨c l, Or.inr ⟨l, rfl⟩⟩ : ↥B₀)).term
    have hsub : ∀ u : β → M, ψ_B₀.Realize u ↔ ψ.Realize (Sum.elim u c ∘ eAll.symm) := fun u ↦ by
      have : (L.lhomWithConstantsMap (Set.inclusion hAB₀)).IsExpansionOn M :=
        LHom.sumMap_isExpansionOn _ _ M
      rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize, LHom.realize_onFormula]
      refine Eq.to_iff (congrArg ψ.Realize ?_)
      ext idx
      simp only [Function.comp_apply]
      cases hidx : eAll.symm idx <;> simp
    exact (hsub b').symm.trans ((htpB₀ ψ_B₀).trans (hsub b))
  have hembed_cont : Continuous embedType := by
    refine continuous_generateFrom_iff.mpr ?_
    rintro _ ⟨σ, rfl⟩
    let ψ : L[[A]].Formula (Fin (nβ + k)) := Formula.equivSentence.symm σ
    let ψ_B₀ : L[[B₀]].Formula β :=
      ((L.lhomWithConstantsMap (Set.inclusion hAB₀)).onFormula ψ).subst fun idx ↦
        match eAll.symm idx with
        | Sum.inl j => Term.var j
        | Sum.inr l => (L.con (⟨c l, Or.inr ⟨l, rfl⟩⟩ : ↥B₀)).term
    have hpre : embedType ⁻¹' (L[[A]].completeTheory M).typesWith σ =
        (L[[B₀]].completeTheory M).typesWith (Formula.equivSentence ψ_B₀) := by
      ext q
      obtain ⟨b, rfl⟩ := exists_typeOf_eq_of_isTypeSaturated hκ hB₀ hM q
      simp only [Set.mem_preimage, Theory.CompleteType.mem_typesWith_iff, hembed_typeOf]
      rw [show σ = Formula.equivSentence ψ from (Formula.equivSentence.apply_symm_apply σ).symm,
        Theory.CompleteType.formula_mem_typeOf, Theory.CompleteType.formula_mem_typeOf]
      have : (L.lhomWithConstantsMap (Set.inclusion hAB₀)).IsExpansionOn M :=
        LHom.sumMap_isExpansionOn _ _ M
      symm
      rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize, LHom.realize_onFormula]
      refine Eq.to_iff (congrArg ψ.Realize ?_)
      ext idx
      simp only [Function.comp_apply]
      cases hidx : eAll.symm idx <;> simp
    rw [hpre]
    exact CompleteType.isOpen_typesWith _
  let : MeasurableSpace ((L[[B₀]].completeTheory M).CompleteType β) := borel _
  have : BorelSpace ((L[[B₀]].completeTheory M).CompleteType β) := ⟨rfl⟩
  let : MeasurableSpace ((L[[A]].completeTheory M).CompleteType (Fin (nβ + k))) := borel _
  have : BorelSpace ((L[[A]].completeTheory M).CompleteType (Fin (nβ + k))) := ⟨rfl⟩
  exact ⟨B₀, hAB₀, hB₀, F₀_raw ∘ embedType, hF₀_meas.comp hembed_cont.measurable, fun b ↦ by
    simp only [Function.comp_apply, hembed_typeOf, hF₀_val, hφ'_sec]⟩

/-- **Morley Product Integral Formula**: for `μ : L.KeislerMeasure Set.univ α` that is
Borel-definable over `A` in a `κ`-saturated structure `M` (`ℵ₀ ≤ κ`, `#A < κ`) and
`ν : L.KeislerMeasure Set.univ β` (`[Finite β]`), every global definable set
`S : L.DefinableSet Set.univ (α ⊕ β)` has a unique integral value across all small parameter sets
`B ⊇ A` admitting a Borel-measurable fiber function `F : S_β(B) → ℝ`. -/
theorem existsUnique_morleyProdVal [Nonempty M] [Finite β]
    {μ : L.KeislerMeasure (Set.univ : Set M) α} (hμ : IsBorelDefinableOver μ A)
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) (hA : #A < κ) (hM : L.IsTypeSaturated M κ)
    (ν : L.KeislerMeasure (Set.univ : Set M) β) (S : L.DefinableSet (Set.univ : Set M) (α ⊕ β)) :
    ∃! r : ℝ, ∀ (B : Set M) (_ : A ⊆ B) (_ : #B < κ),
      let : MeasurableSpace ((L[[B]].completeTheory M).CompleteType β) := borel _
      ∀ (F : (L[[B]].completeTheory M).CompleteType β → ℝ),
        Measurable F →
        (∀ b : β → M, F ((L[[B]].completeTheory M).typeOf b) =
          μ (DefinableSet.sectionRight S b)) →
        r = ∫ q, F q ∂(toBorelMeasure (restrict (Set.subset_univ B) ν)) := by
  obtain ⟨B₀, hAB₀, hB₀, F₀, hF₀_m, hF₀_v⟩ := exists_borel_sectionFunc hμ hκ hA hM S
  let : MeasurableSpace ((L[[B₀]].completeTheory M).CompleteType β) := borel _
  have hint_eq : ∀ (B₁ B₂ : Set M) (_ : A ⊆ B₁) (_ : A ⊆ B₂) (_ : #B₁ < κ) (_ : #B₂ < κ),
      let : MeasurableSpace ((L[[B₁]].completeTheory M).CompleteType β) := borel _
      let : MeasurableSpace ((L[[B₂]].completeTheory M).CompleteType β) := borel _
      ∀ (F₁ : (L[[B₁]].completeTheory M).CompleteType β → ℝ)
        (F₂ : (L[[B₂]].completeTheory M).CompleteType β → ℝ),
        Measurable F₁ → Measurable F₂ →
        (∀ b : β → M, F₁ ((L[[B₁]].completeTheory M).typeOf b) =
          μ (DefinableSet.sectionRight S b)) →
        (∀ b : β → M, F₂ ((L[[B₂]].completeTheory M).typeOf b) =
          μ (DefinableSet.sectionRight S b)) →
        ∫ q, F₁ q ∂(toBorelMeasure (restrict (Set.subset_univ B₁) ν)) =
          ∫ q, F₂ q ∂(toBorelMeasure (restrict (Set.subset_univ B₂) ν)) := by
    intro B₁ B₂ _ _ hc₁ hc₂ _ _ F₁ F₂ hF₁m hF₂m hF₁v hF₂v
    let B₁₂ : Set M := B₁ ∪ B₂
    have hB₁₂ : #B₁₂ < κ := (Cardinal.mk_union_le B₁ B₂).trans_lt (Cardinal.add_lt_of_lt hκ hc₁ hc₂)
    let : MeasurableSpace ((L[[B₁₂]].completeTheory M).CompleteType β) := borel _
    have : BorelSpace ((L[[B₁₂]].completeTheory M).CompleteType β) := ⟨rfl⟩
    let : MeasurableSpace ((L[[B₁]].completeTheory M).CompleteType β) := borel _
    have : BorelSpace ((L[[B₁]].completeTheory M).CompleteType β) := ⟨rfl⟩
    let : MeasurableSpace ((L[[B₂]].completeTheory M).CompleteType β) := borel _
    have : BorelSpace ((L[[B₂]].completeTheory M).CompleteType β) := ⟨rfl⟩
    have hmap₁ := map_toBorelMeasure_completeTypeRestrict (Set.subset_union_left : B₁ ⊆ B₁₂)
      (restrict (Set.subset_univ B₁₂) ν)
    have hmap₂ := map_toBorelMeasure_completeTypeRestrict (Set.subset_union_right : B₂ ⊆ B₁₂)
      (restrict (Set.subset_univ B₁₂) ν)
    rw [restrict_restrict] at hmap₁ hmap₂
    rw [← hmap₁, ← hmap₂,
      integral_map (DefinableSet.continuous_completeTypeRestrict _ _).measurable.aemeasurable
        hF₁m.aestronglyMeasurable,
      integral_map (DefinableSet.continuous_completeTypeRestrict _ _).measurable.aemeasurable
        hF₂m.aestronglyMeasurable]
    congr 1
    ext q
    obtain ⟨b, rfl⟩ := exists_typeOf_eq_of_isTypeSaturated hκ hB₁₂ hM q
    rw [DefinableSet.completeTypeRestrict_typeOf, DefinableSet.completeTypeRestrict_typeOf,
      hF₁v, hF₂v]
  refine ⟨∫ q, F₀ q ∂(toBorelMeasure (restrict (Set.subset_univ B₀) ν)),
    fun B hAB hB F hFm hFv ↦ hint_eq B₀ B hAB₀ hAB hB₀ hB F₀ F hF₀_m hFm hF₀_v hFv,
    fun r' hr' ↦ hr' B₀ hAB₀ hB₀ F₀ hF₀_m hF₀_v⟩

/-- **Morley Product** `μ ⊗ ν` of a Borel-definable global Keisler measure `μ` (over a small set
`A` in a `κ`-saturated structure `M`) with any global Keisler measure `ν` in finite variables `β`.
-/
noncomputable def morleyProd [Nonempty M] [Finite β]
    {μ : L.KeislerMeasure (Set.univ : Set M) α} (hμ : IsBorelDefinableOver μ A)
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) (hA : #A < κ) (hM : L.IsTypeSaturated M κ)
    (ν : L.KeislerMeasure (Set.univ : Set M) β) :
    L.KeislerMeasure (Set.univ : Set M) (α ⊕ β) where
  toFun S := (existsUnique_morleyProdVal hμ hκ hA hM ν S).choose
  map_bot' := by
    let : MeasurableSpace ((L[[A]].completeTheory M).CompleteType β) := borel _
    have hspec := (existsUnique_morleyProdVal hμ hκ hA hM ν ⊥).choose_spec.1 A Subset.rfl hA
      (fun _ ↦ 0) measurable_const (fun b ↦ by
        have hbot : DefinableSet.sectionRight (⊥ : L.DefinableSet Set.univ (α ⊕ β)) b = ⊥ := by
          refine DefinableSet.ext fun a ↦ ?_
          simp
        rw [hbot, μ.map_bot])
    simpa only [integral_zero] using hspec
  map_top' := by
    let : MeasurableSpace ((L[[A]].completeTheory M).CompleteType β) := borel _
    have : IsProbabilityMeasure (toBorelMeasure (restrict (Set.subset_univ A) ν)) :=
      toBorelMeasure_isProbabilityMeasure (restrict (Set.subset_univ A) ν)
    have hspec := (existsUnique_morleyProdVal hμ hκ hA hM ν ⊤).choose_spec.1 A Subset.rfl hA
      (fun _ ↦ 1) measurable_const (fun b ↦ by
        have htop : DefinableSet.sectionRight (⊤ : L.DefinableSet Set.univ (α ⊕ β)) b = ⊤ := by
          refine DefinableSet.ext fun a ↦ ?_
          simp
        rw [htop, μ.map_top])
    simpa only [integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ,
      ENNReal.toReal_one] using hspec
  nonneg' S := by
    obtain ⟨B, hAB, hB, F, hFm, hFv⟩ := exists_borel_sectionFunc hμ hκ hA hM S
    let : MeasurableSpace ((L[[B]].completeTheory M).CompleteType β) := borel _
    have hspec := (existsUnique_morleyProdVal hμ hκ hA hM ν S).choose_spec.1 B hAB hB F hFm hFv
    rw [hspec]
    refine integral_nonneg fun q ↦ ?_
    obtain ⟨b, rfl⟩ := exists_typeOf_eq_of_isTypeSaturated hκ hB hM q
    rw [hFv b]
    exact μ.apply_nonneg _
  map_sup_disjoint' S₁ S₂ hdisj := by
    obtain ⟨B₁, hAB₁, hB₁, F₁, hF₁m, hF₁v⟩ := exists_borel_sectionFunc hμ hκ hA hM S₁
    obtain ⟨B₂, _, hB₂, F₂, hF₂m, hF₂v⟩ := exists_borel_sectionFunc hμ hκ hA hM S₂
    let B : Set M := B₁ ∪ B₂
    have hAB : A ⊆ B := hAB₁.trans Set.subset_union_left
    have hB : #B < κ := (Cardinal.mk_union_le B₁ B₂).trans_lt (Cardinal.add_lt_of_lt hκ hB₁ hB₂)
    let : MeasurableSpace ((L[[B]].completeTheory M).CompleteType β) := borel _
    have : BorelSpace ((L[[B]].completeTheory M).CompleteType β) := ⟨rfl⟩
    let : MeasurableSpace ((L[[B₁]].completeTheory M).CompleteType β) := borel _
    have : BorelSpace ((L[[B₁]].completeTheory M).CompleteType β) := ⟨rfl⟩
    let : MeasurableSpace ((L[[B₂]].completeTheory M).CompleteType β) := borel _
    have : BorelSpace ((L[[B₂]].completeTheory M).CompleteType β) := ⟨rfl⟩
    have : IsProbabilityMeasure (toBorelMeasure (restrict (Set.subset_univ B) ν)) :=
      toBorelMeasure_isProbabilityMeasure (restrict (Set.subset_univ B) ν)
    let G₁ := F₁ ∘ DefinableSet.completeTypeRestrict (L := L) (M := M)
      (Set.subset_union_left : B₁ ⊆ B) β
    let G₂ := F₂ ∘ DefinableSet.completeTypeRestrict (L := L) (M := M)
      (Set.subset_union_right : B₂ ⊆ B) β
    have hG₁m : Measurable G₁ :=
      hF₁m.comp (DefinableSet.continuous_completeTypeRestrict _ _).measurable
    have hG₂m : Measurable G₂ :=
      hF₂m.comp (DefinableSet.continuous_completeTypeRestrict _ _).measurable
    have hG₁v : ∀ b : β → M, G₁ ((L[[B]].completeTheory M).typeOf b) =
        μ (DefinableSet.sectionRight S₁ b) := fun b ↦ by
      change F₁ (DefinableSet.completeTypeRestrict (Set.subset_union_left : B₁ ⊆ B) β
        ((L[[B]].completeTheory M).typeOf b)) = _
      rw [DefinableSet.completeTypeRestrict_typeOf, hF₁v]
    have hG₂v : ∀ b : β → M, G₂ ((L[[B]].completeTheory M).typeOf b) =
        μ (DefinableSet.sectionRight S₂ b) := fun b ↦ by
      change F₂ (DefinableSet.completeTypeRestrict (Set.subset_union_right : B₂ ⊆ B) β
        ((L[[B]].completeTheory M).typeOf b)) = _
      rw [DefinableSet.completeTypeRestrict_typeOf, hF₂v]
    have hG₁int : Integrable G₁ (toBorelMeasure (restrict (Set.subset_univ B) ν)) := by
      refine Integrable.of_mem_Icc 0 1 hG₁m.aemeasurable
        (Filter.Eventually.of_forall fun q ↦ ?_)
      obtain ⟨b, rfl⟩ := exists_typeOf_eq_of_isTypeSaturated hκ hB hM q
      rw [hG₁v b]
      exact ⟨μ.apply_nonneg _, μ.le_one _⟩
    have hG₂int : Integrable G₂ (toBorelMeasure (restrict (Set.subset_univ B) ν)) := by
      refine Integrable.of_mem_Icc 0 1 hG₂m.aemeasurable
        (Filter.Eventually.of_forall fun q ↦ ?_)
      obtain ⟨b, rfl⟩ := exists_typeOf_eq_of_isTypeSaturated hκ hB hM q
      rw [hG₂v b]
      exact ⟨μ.apply_nonneg _, μ.le_one _⟩
    have h1 := (existsUnique_morleyProdVal hμ hκ hA hM ν S₁).choose_spec.1 B hAB hB G₁ hG₁m hG₁v
    have h2 := (existsUnique_morleyProdVal hμ hκ hA hM ν S₂).choose_spec.1 B hAB hB G₂ hG₂m hG₂v
    have h12 := (existsUnique_morleyProdVal hμ hκ hA hM ν (S₁ ⊔ S₂)).choose_spec.1 B hAB hB
      (fun q ↦ G₁ q + G₂ q) (hG₁m.add hG₂m) fun b ↦ by
        rw [hG₁v b, hG₂v b]
        have hsec_sup : DefinableSet.sectionRight (S₁ ⊔ S₂) b =
            DefinableSet.sectionRight S₁ b ⊔ DefinableSet.sectionRight S₂ b := by
          refine DefinableSet.ext fun a ↦ ?_
          rfl
        have hsec_disj : Disjoint (DefinableSet.sectionRight S₁ b)
            (DefinableSet.sectionRight S₂ b) := by
          rw [disjoint_iff]
          refine DefinableSet.ext fun a ↦ ?_
          simp only [FirstOrder.Language.DefinableSet.mem_inf, DefinableSet.mem_sectionRight_iff,
            FirstOrder.Language.DefinableSet.notMem_bot, iff_false]
          rintro ⟨h1a, h2a⟩
          have hmem : Sum.elim a b ∈ S₁ ⊓ S₂ := ⟨h1a, h2a⟩
          rw [disjoint_iff.mp hdisj] at hmem
          exact FirstOrder.Language.DefinableSet.notMem_bot hmem
        rw [hsec_sup, μ.map_sup_disjoint hsec_disj]
    rw [h12, h1, h2]
    exact integral_add hG₁int hG₂int

/-- Evaluation of the Morley product `μ ⊗ ν` as a Borel integral against `(ν|_B).toBorelMeasure`.
-/
theorem morleyProd_apply_eq_integral [Nonempty M] [Finite β]
    {μ : L.KeislerMeasure (Set.univ : Set M) α} (hμ : IsBorelDefinableOver μ A)
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) (hA : #A < κ) (hM : L.IsTypeSaturated M κ)
    (ν : L.KeislerMeasure (Set.univ : Set M) β) (S : L.DefinableSet (Set.univ : Set M) (α ⊕ β))
    {B : Set M} (hAB : A ⊆ B) (hB : #B < κ)
    (F : (L[[B]].completeTheory M).CompleteType β → ℝ)
    (hFm : @Measurable _ _ (borel _) _ F)
    (hFv : ∀ b : β → M, F ((L[[B]].completeTheory M).typeOf b) =
      μ (DefinableSet.sectionRight S b)) :
    let : MeasurableSpace ((L[[B]].completeTheory M).CompleteType β) := borel _
    morleyProd hμ hκ hA hM ν S =
      ∫ q, F q ∂(toBorelMeasure (restrict (Set.subset_univ B) ν)) :=
  (existsUnique_morleyProdVal hμ hκ hA hM ν S).choose_spec.1 B hAB hB F hFm hFv

/-- Left marginal of the Morley product: `π_x(μ ⊗ ν) = μ`. -/
@[simp]
theorem projLeft_morleyProd [Nonempty M] [Finite β]
    {μ : L.KeislerMeasure (Set.univ : Set M) α} (hμ : IsBorelDefinableOver μ A)
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) (hA : #A < κ) (hM : L.IsTypeSaturated M κ)
    (ν : L.KeislerMeasure (Set.univ : Set M) β) :
    projLeft (morleyProd hμ hκ hA hM ν) = μ := by
  refine FirstOrder.Language.KeislerMeasure.ext fun D ↦ ?_
  let : MeasurableSpace ((L[[A]].completeTheory M).CompleteType β) := borel _
  have : IsProbabilityMeasure (toBorelMeasure (restrict (Set.subset_univ A) ν)) :=
    toBorelMeasure_isProbabilityMeasure (restrict (Set.subset_univ A) ν)
  have hval := morleyProd_apply_eq_integral hμ hκ hA hM ν (DefinableSet.cylLeft β D) Subset.rfl hA
    (fun _ ↦ μ D) measurable_const fun b ↦ by
      have hsec : DefinableSet.sectionRight (DefinableSet.cylLeft β D) b = D := by
        refine DefinableSet.ext fun a ↦ ?_
        simp
      rw [hsec]
  rw [projLeft_apply, hval]
  simp only [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_mul]

/-- Right marginal of the Morley product: `π_y(μ ⊗ ν) = ν`. -/
@[simp]
theorem projRight_morleyProd [Nonempty M] [Finite β]
    {μ : L.KeislerMeasure (Set.univ : Set M) α} (hμ : IsBorelDefinableOver μ A)
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) (hA : #A < κ) (hM : L.IsTypeSaturated M κ)
    (ν : L.KeislerMeasure (Set.univ : Set M) β) :
    projRight (morleyProd hμ hκ hA hM ν) = ν := by
  classical
  refine FirstOrder.Language.KeislerMeasure.ext fun E ↦ ?_
  obtain ⟨k, φ, c, hE⟩ := DefinableSet.exists_ofFiber_fin E
  let B : Set M := A ∪ Set.range c
  have hAB : A ⊆ B := Set.subset_union_left
  have hB : #B < κ := by
    have : Finite (Set.range c) := Set.finite_range c
    exact (Cardinal.mk_union_le A (Set.range c)).trans_lt
      (Cardinal.add_lt_of_lt hκ hA ((Cardinal.lt_aleph0_of_finite _).trans_le hκ))
  let EB : L.DefinableSet B β := DefinableSet.ofFiberOver φ fun l ↦ Or.inr ⟨l, rfl⟩
  have hEB_mono : DefinableSet.mono (Set.subset_univ B) EB = E := by
    rw [hE]; refine DefinableSet.ext fun b ↦ Iff.rfl
  let : MeasurableSpace ((L[[B]].completeTheory M).CompleteType β) := borel _
  have : BorelSpace ((L[[B]].completeTheory M).CompleteType β) := ⟨rfl⟩
  have hval := morleyProd_apply_eq_integral hμ hκ hA hM ν (DefinableSet.cylRight α E) hAB hB
    (clopenIndicator EB) (clopenIndicator EB).continuous.measurable fun b ↦ by
      rw [clopenIndicator_apply, DefinableSet.memCompleteType_typeOf]
      by_cases hb : b ∈ EB
      · have hbE : b ∈ E := by rw [← hEB_mono]; exact hb
        have hsec : DefinableSet.sectionRight (DefinableSet.cylRight α E) b = ⊤ := by
          refine DefinableSet.ext fun a ↦ ?_
          simp [hbE]
        simp [hb, hsec]
      · have hbE : b ∉ E := by rw [← hEB_mono]; exact hb
        have hsec : DefinableSet.sectionRight (DefinableSet.cylRight α E) b = ⊥ := by
          refine DefinableSet.ext fun a ↦ ?_
          simp [hbE]
        simp [hb, hsec]
  rw [projRight_apply, hval, integral_toBorelMeasure, integralLinearMap_clopenIndicator,
    restrict_apply, hEB_mono]

/-- The Morley product `μ ⊗ ν` is always a separated amalgam. -/
theorem isSeparatedAmalgam_morleyProd [Nonempty M] [Finite β]
    {μ : L.KeislerMeasure (Set.univ : Set M) α} (hμ : IsBorelDefinableOver μ A)
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) (hA : #A < κ) (hM : L.IsTypeSaturated M κ)
    (ν : L.KeislerMeasure (Set.univ : Set M) β) :
    IsSeparatedAmalgam (morleyProd hμ hκ hA hM ν) := by
  classical
  rw [isSeparatedAmalgam_iff]
  intro D E
  rw [projLeft_morleyProd, projRight_morleyProd]
  obtain ⟨k, φ, c, hE⟩ := DefinableSet.exists_ofFiber_fin E
  let B : Set M := A ∪ Set.range c
  have hAB : A ⊆ B := Set.subset_union_left
  have hB : #B < κ := by
    have : Finite (Set.range c) := Set.finite_range c
    exact (Cardinal.mk_union_le A (Set.range c)).trans_lt
      (Cardinal.add_lt_of_lt hκ hA ((Cardinal.lt_aleph0_of_finite _).trans_le hκ))
  let EB : L.DefinableSet B β := DefinableSet.ofFiberOver φ fun l ↦ Or.inr ⟨l, rfl⟩
  have hEB_mono : DefinableSet.mono (Set.subset_univ B) EB = E := by
    rw [hE]; refine DefinableSet.ext fun b ↦ Iff.rfl
  let : MeasurableSpace ((L[[B]].completeTheory M).CompleteType β) := borel _
  have : BorelSpace ((L[[B]].completeTheory M).CompleteType β) := ⟨rfl⟩
  let gC : C((L[[B]].completeTheory M).CompleteType β, ℝ) := μ D • clopenIndicator EB
  have hval := morleyProd_apply_eq_integral hμ hκ hA hM ν
    (DefinableSet.cylLeft β D ⊓ DefinableSet.cylRight α E) hAB hB
    gC gC.continuous.measurable fun b ↦ by
      change μ D * clopenIndicator EB ((L[[B]].completeTheory M).typeOf b) = _
      rw [clopenIndicator_apply, DefinableSet.memCompleteType_typeOf]
      by_cases hb : b ∈ EB
      · have hbE : b ∈ E := by rw [← hEB_mono]; exact hb
        have hsec : DefinableSet.sectionRight
            (DefinableSet.cylLeft β D ⊓ DefinableSet.cylRight α E) b = D := by
          refine DefinableSet.ext fun a ↦ ?_
          simp [hbE]
        simp [hb, hsec]
      · have hbE : b ∉ E := by rw [← hEB_mono]; exact hb
        have hsec : DefinableSet.sectionRight
            (DefinableSet.cylLeft β D ⊓ DefinableSet.cylRight α E) b = ⊥ := by
          refine DefinableSet.ext fun a ↦ ?_
          simp [hbE]
        simp [hb, hsec]
  rw [hval, integral_toBorelMeasure, map_smul, smul_eq_mul, integralLinearMap_clopenIndicator,
    restrict_apply, hEB_mono]

end Properties

/-! ### 4. Nontrivial Separation Witnesses -/

section Witnesses

/-- Positive witness: on `ℤ` in `Language.empty`, the realized Dirac measure at `0` is smooth over
`{0}`, hence `{0}`-invariant and finitely satisfiable in `{0}`. -/
theorem exists_nontrivial_isSmoothOver :
    let _ : Language.empty.Structure ℤ := Language.emptyStructure
    ∃ μ : Language.empty.KeislerMeasure (Set.univ : Set ℤ) Unit,
      IsSmoothOver μ ({0} : Set ℤ) ∧ IsFinitelySatisfiableIn μ ({0} : Set ℤ) := by
  let _ : Language.empty.Structure ℤ := Language.emptyStructure
  refine ⟨FirstOrder.Language.KeislerMeasure.dirac Language.empty (Set.univ : Set ℤ) Unit
      (fun _ ↦ (0 : ℤ)),
    isSmoothOver_dirac_of_mem fun _ ↦ Set.mem_singleton 0, fun D hD ↦ ?_⟩
  refine ⟨fun _ ↦ 0, fun _ ↦ Set.mem_singleton 0, ?_⟩
  by_contra hnot
  rw [FirstOrder.Language.KeislerMeasure.dirac_apply_of_notMem _ hnot] at hD
  exact lt_irrefl 0 hD

/-- Negative witness: on `ℤ` in `Language.empty`, the Dirac measure at `1` is not finitely
satisfiable in `{0}` and not smooth over `∅`. -/
theorem exists_nontrivial_not_isFinitelySatisfiableIn :
    let _ : Language.empty.Structure ℤ := Language.emptyStructure
    ∃ μ : Language.empty.KeislerMeasure (Set.univ : Set ℤ) Unit,
      ¬ IsFinitelySatisfiableIn μ ({0} : Set ℤ) ∧ ¬ IsSmoothOver μ (∅ : Set ℤ) := by
  let _ : Language.empty.Structure ℤ := Language.emptyStructure
  refine ⟨FirstOrder.Language.KeislerMeasure.dirac Language.empty (Set.univ : Set ℤ) Unit
      (fun _ ↦ (1 : ℤ)), ?_, ?_⟩
  · intro hfs
    let D₁ : Language.empty.DefinableSet (Set.univ : Set ℤ) Unit :=
      ⟨{v : Unit → ℤ | v () = 1},
        ⟨(Term.var ()).equal (Language.empty.con (⟨1, Set.mem_univ 1⟩ : ↥(Set.univ : Set ℤ))).term,
          by ext v; simp⟩⟩
    have hpos : 0 < FirstOrder.Language.KeislerMeasure.dirac Language.empty (Set.univ : Set ℤ) Unit
        (fun _ ↦ (1 : ℤ)) D₁ := by
      rw [FirstOrder.Language.KeislerMeasure.dirac_apply_of_mem _ rfl]; norm_num
    obtain ⟨a, ha0, ha1⟩ := hfs D₁ hpos
    have h0 : a () = 0 := Set.mem_singleton_iff.mp (ha0 ())
    change a () = 1 at ha1
    omega
  · intro hsm
    have heq : restrict (Set.subset_univ (∅ : Set ℤ))
          (FirstOrder.Language.KeislerMeasure.dirac Language.empty (Set.univ : Set ℤ) Unit
            (fun _ ↦ (0 : ℤ))) =
        restrict (Set.subset_univ (∅ : Set ℤ))
          (FirstOrder.Language.KeislerMeasure.dirac Language.empty (Set.univ : Set ℤ) Unit
            (fun _ ↦ (1 : ℤ))) := by
      refine FirstOrder.Language.KeislerMeasure.ext fun D ↦ ?_
      rw [restrict_apply, restrict_apply, FirstOrder.Language.KeislerMeasure.dirac_apply,
        FirstOrder.Language.KeislerMeasure.dirac_apply]
      let σ : ℤ ≃[Language.empty] ℤ :=
        { toEquiv := _root_.Equiv.swap (0 : ℤ) 1
          map_fun' := fun fn ↦ fn.elim
          map_rel' := fun rl ↦ rl.elim }
      have hfix : σ.FixesPointwise (∅ : Set ℤ) := fun _ hx ↦ hx.elim
      have hinv := DefinableSet.mapEquiv_mono_of_fixesPointwise hfix D
      have hiff : (fun _ : Unit ↦ (0 : ℤ)) ∈ DefinableSet.mono (Set.subset_univ _) D ↔
          (fun _ : Unit ↦ (1 : ℤ)) ∈ DefinableSet.mono (Set.subset_univ _) D := by
        have h1 := congrArg (fun S : Language.empty.DefinableSet Set.univ Unit ↦
          (fun _ : Unit ↦ (0 : ℤ)) ∈ S) hinv
        simp only [DefinableSet.mem_mapEquiv_iff] at h1
        have hcomp : σ.symm ∘ (fun _ : Unit ↦ (0 : ℤ)) = (fun _ : Unit ↦ (1 : ℤ)) := by
          ext _
          change (_root_.Equiv.swap (0 : ℤ) 1).symm 0 = 1
          simp
        rw [hcomp] at h1
        exact Iff.of_eq h1.symm
      by_cases h0 : (fun _ : Unit ↦ (0 : ℤ)) ∈ DefinableSet.mono (Set.subset_univ _) D
      · simp [h0, hiff.mp h0]
      · simp [h0, mt hiff.mpr h0]
    have hdirac_eq := hsm _ heq
    let D₁ : Language.empty.DefinableSet (Set.univ : Set ℤ) Unit :=
      ⟨{v : Unit → ℤ | v () = 1},
        ⟨(Term.var ()).equal (Language.empty.con (⟨1, Set.mem_univ 1⟩ : ↥(Set.univ : Set ℤ))).term,
          by ext v; simp⟩⟩
    have h := congrArg (fun η : Language.empty.KeislerMeasure Set.univ Unit ↦ η D₁) hdirac_eq
    rw [FirstOrder.Language.KeislerMeasure.dirac_apply_of_notMem _ (by change (0 : ℤ) ≠ 1; omega),
      FirstOrder.Language.KeislerMeasure.dirac_apply_of_mem _ rfl] at h
    norm_num at h

end Witnesses

end KeislerMeasure

end PaperLib.FirstOrder.Language

