module

public import PaperLib.ModelTheory.Classification.Basic
public import PaperLib.ModelTheory.Classification.Nip
public import PaperLib.ModelTheory.Classification.Stability
public import PaperLib.ModelTheory.Geometric.OMinimal.Basic
public import PaperLib.ModelTheory.OMinimality.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.List.TFAE
public import Mathlib.ModelTheory.Graph
public import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty

import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import PaperLib.ModelTheory.LinearOrder.DenseOrder
import PaperLib.ModelTheory.LinearOrder.QuantifierElimination
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.TFAE

/-!
# NIP Formulas, VC-Dimension, Sauer–Shelah–Perles, and Indiscernible Alternation

Combinatorial and model-theoretic theory of NIP (not the independence property) first-order
formulas `φ : L.Formula (α ⊕ β)` under standard Lean axioms: shattering, IP/NIP and swap
invariance; VC-dimension, dual VC-dimension, and Sauer–Shelah–Perles (`isNIPFormulaIn_tfae`);
closure under finite Boolean combinations (`isNIP_booleanCombination`); indiscernible alternation
bounds and Shelah's Ramsey–compactness characterization (`indiscernibleAlternationBound_of_isNIP`,
`isNIPFormula_iff_bounded_indiscernibleAlternation`); and canonical examples/separations (stable
theories, o-minimal structures, `Language.order.dlo`, and the Rado random graph).
-/

public section

universe u v u₁ u₂ u₃ w

namespace ModelTheory.TypesNIPSimple

open FirstOrder FirstOrder.Language

/-! ### 1. Shattering, Independence Property, and NIP Formulas -/

section ShatteringAndNIP
variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
/-- A finite set `S` of `α`-tuples in `M` is shattered by `φ(x; y)` iff `φ` shatters `(S : Set _)`
(transparent alias for `Formula.Shatters`). -/
abbrev FormulaShatters (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β))
    (S : Finset (α → M)) : Prop := φ.Shatters M (S : Set (α → M))

/-- Finset-level unfolding characterization for `FormulaShatters`. -/
theorem formulaShatters_iff {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)}
    {S : Finset (α → M)} : FormulaShatters M φ S ↔
    ∀ U : Finset (α → M), U ⊆ S → ∃ b : β → M, ∀ a ∈ S, φ.Realize (Sum.elim a b) ↔ a ∈ U := by
  classical
  rw [FormulaShatters, Formula.shatters_iff]
  refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · obtain ⟨b, hb⟩ := h (U : Set (α → M)) (Finset.coe_subset.mpr hU)
    refine ⟨b, fun a haS ↦ ?_⟩
    have hm := congr_arg (a ∈ ·) hb
    simp only [Set.mem_inter_iff, Finset.mem_coe, Formula.mem_fiber_iff, haS, true_and] at hm
    exact hm.to_iff
  · obtain ⟨b, hb⟩ := h (S.filter (· ∈ U)) (Finset.filter_subset _ _)
    refine ⟨b, Set.ext fun a ↦ ?_⟩
    simp only [Set.mem_inter_iff, Finset.mem_coe, Formula.mem_fiber_iff]
    refine ⟨fun ⟨haS, hφ⟩ ↦ (Finset.mem_filter.mp ((hb a haS).mp hφ)).2, fun haU ↦ ?_⟩
    have haS : a ∈ S := Finset.mem_coe.mp (hU haU)
    exact ⟨haS, (hb a haS).mpr (Finset.mem_filter.mpr ⟨haS, haU⟩)⟩

/-- Downward monotonicity of `FormulaShatters` under subset inclusion. -/
theorem FormulaShatters.mono {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)}
    {S₁ S₂ : Finset (α → M)} (hsub : S₁ ⊆ S₂) (h : FormulaShatters M φ S₂) :
    FormulaShatters M φ S₁ :=
  Formula.Shatters.mono (Finset.coe_subset.mpr hsub) h

/-- Semantic equivalence preserves `FormulaShatters`. -/
theorem formulaShatters_congr {M : Type w} [L.Structure M] {φ ψ : L.Formula (α ⊕ β)}
    (h : ∀ v : α ⊕ β → M, φ.Realize v ↔ ψ.Realize v) {S : Finset (α → M)} :
    FormulaShatters M φ S ↔ FormulaShatters M ψ S := by
  rw [formulaShatters_iff, formulaShatters_iff]
  exact forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ forall₂_congr fun _ _ ↦ by rw [h]

/-- `φ(x; y)` shatters some `d`-element set in `M` (alias for `Formula.HasShatteredSetOfCard`). -/
abbrev HasShatteredFinsetOfCard (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β))
    (d : ℕ) : Prop := φ.HasShatteredSetOfCard M d

/-- In any nonempty structure, every formula shatters the empty finset. -/
theorem hasShatteredFinsetOfCard_zero (M : Type w) [L.Structure M] [Nonempty M]
    (φ : L.Formula (α ⊕ β)) : HasShatteredFinsetOfCard M φ 0 :=
  ⟨∅, Finset.card_empty, formulaShatters_iff.mpr fun _ _ ↦
    ⟨fun _ ↦ Classical.arbitrary M, fun a ha ↦ absurd ha (Finset.notMem_empty a)⟩⟩

/-- `φ` shatters arbitrarily large finite sets in `M` (alias for `Formula.HasIPIn`). -/
abbrev HasIndependencePropertyIn (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β)) : Prop :=
  φ.HasIPIn M

/-- `φ` fails to shatter sets of some finite cardinality in `M` (alias for `Formula.IsNIPIn`). -/
abbrev IsNIPFormulaIn (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β)) : Prop :=
  φ.IsNIPIn M

/-- `T` has IP for `φ` across models in the Löwenheim–Skolem universe (alias for `Theory.HasIP`). -/
abbrev HasIndependenceProperty := @FirstOrder.Language.Theory.HasIP

/-- `φ(x; y)` is NIP in `T` when it does not have IP in `T` (alias for `Theory.IsNIPFormula`). -/
abbrev IsNIPFormula := @FirstOrder.Language.Theory.IsNIPFormula

/-- `T` is NIP if every partitioned formula in finite tuples is NIP (alias for `Theory.IsNIP`). -/
abbrev IsNIPTheory := @FirstOrder.Language.Theory.IsNIP

/-- Semantic equivalence over `T` preserves `IsNIPFormula`. -/
theorem isNIPFormula_congr {T : L.Theory} {φ ψ : L.Formula (α ⊕ β)}
    (h : ∀ (M : Type (max u v u₁ u₂)) [L.Structure M] [Nonempty M] [M ⊨ T] (v : α ⊕ β → M),
      φ.Realize v ↔ ψ.Realize v) : IsNIPFormula T φ ↔ IsNIPFormula T ψ := by
  refine not_congr (forall_congr' fun _ ↦ exists_congr fun M ↦ exists_congr fun hStr ↦ ?_)
  let _ : L.Structure M := hStr; refine exists_congr fun hNe ↦ exists_congr fun hMod ↦ ?_
  have _ : Nonempty M := hNe; have _ : M ⊨ T := hMod
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ formulaShatters_congr (h M)

private lemma realize_subst_con {L : Language.{u, v}} {γ C : Type*} {K : Type*}
    {sK : L.Structure K} [sC : L[[C]].Structure K]
    [@LHom.IsExpansionOn _ _ (L.lhomWithConstants C) K sK sC]
    (ψ : L.Formula γ) (f : γ → C) :
    K ⊨ ((L.lhomWithConstants C).onFormula ψ).subst (fun z ↦ (L.con (f z)).term) ↔
      @Formula.Realize L K sK γ ψ (fun z ↦ (L.con (f z) : K)) := by
  let _ : L.Structure K := sK
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst, LHom.onFormula,
    LHom.realize_onBoundedFormula]
  exact iff_of_eq (congrArg (fun v ↦ BoundedFormula.Realize ψ v default) (funext fun _ ↦ by simp))

private lemma hasShatteredFinsetOfCard_transfer {T : L.Theory} {φ : L.Formula (α ⊕ β)} {d : ℕ}
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] (h : HasShatteredFinsetOfCard M φ d) :
    ∃ (N : Type (max u v u₁ u₂)) (_ : L.Structure N) (_ : Nonempty N) (_ : N ⊨ T),
      HasShatteredFinsetOfCard N φ d := by
  classical
  obtain ⟨S, hcard, hshat⟩ := h; have hshat := formulaShatters_iff.mp hshat
  let a : Fin d → α → M := fun i ↦ (S.equivFinOfCardEq hcard).symm i
  have ha_inj : Function.Injective a :=
    Subtype.val_injective.comp (S.equivFinOfCardEq hcard).symm.injective
  have hbit (ε : Fin d → Bool) : ∃ b : β → M, ∀ i : Fin d, φ.Realize (Sum.elim (a i) b) ↔
      ε i = true := by
    obtain ⟨b, hb⟩ := hshat ((Finset.univ.filter fun i : Fin d ↦ ε i = true).image a) fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩; exact ((S.equivFinOfCardEq hcard).symm i).2
    refine ⟨b, fun i ↦ (hb (a i) ((S.equivFinOfCardEq hcard).symm i).2).trans ?_⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj, hji⟩ ↦ ha_inj hji ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩
  choose b hb using hbit
  let Const := (Fin d × α) ⊕ ((Fin d → Bool) × β)
  let atom (i : Fin d) (ε : Fin d → Bool) : L[[Const]].Sentence :=
    ((L.lhomWithConstants Const).onFormula φ).subst (fun z ↦ (L.con (Sum.elim
      (fun x ↦ (Sum.inl (i, x) : Const)) (fun y ↦ (Sum.inr (ε, y) : Const)) z)).term)
  let signed (p : Fin d × (Fin d → Bool)) : L[[Const]].Sentence :=
    if p.2 p.1 then atom p.1 p.2 else ∼(atom p.1 p.2)
  let _ : (constantsOn Const).Structure M :=
    constantsOn.structure (Sum.elim (Function.uncurry a) (Function.uncurry b))
  have _ : M ⊨ (L.lhomWithConstants Const).onTheory T ∪ Set.range signed :=
    ((LHom.onTheory_model _ T).mpr inferInstance).union (by
      rw [Theory.model_iff]; rintro _ ⟨⟨i, ε⟩, rfl⟩
      have hatom : M ⊨ atom i ε ↔ φ.Realize (Sum.elim (a i) (b ε)) :=
        (realize_subst_con φ _).trans
          (iff_of_eq (congrArg φ.Realize (funext fun z ↦ by cases z <;> rfl)))
      dsimp only [signed]; by_cases hε : ε i = true <;> simp [hatom, hε, hb ε i])
  obtain ⟨N⟩ := Theory.Model.isSatisfiable
    (T := (L.lhomWithConstants Const).onTheory T ∪ Set.range signed) M
  let _ : L.Structure N := (L.lhomWithConstants Const).reduct N
  have hTN : (N : Type _) ⊨ T :=
    (LHom.onTheory_model _ T).mp (N.is_model.mono Set.subset_union_left)
  have _ : (N : Type _) ⊨ Set.range signed := N.is_model.mono Set.subset_union_right
  let aN (i : Fin d) (x : α) : N := (L.con (Sum.inl (i, x) : Const) : N)
  let bN (ε : Fin d → Bool) (y : β) : N := (L.con (Sum.inr (ε, y) : Const) : N)
  have hN (i : Fin d) (ε : Fin d → Bool) : φ.Realize (Sum.elim (aN i) (bN ε)) ↔ ε i = true := by
    have hs := Theory.realize_sentence_of_mem (M := N) (Set.range signed) ⟨(i, ε), rfl⟩
    have hatom : (N : Type _) ⊨ atom i ε ↔ φ.Realize (Sum.elim (aN i) (bN ε)) :=
      (realize_subst_con φ _).trans
        (iff_of_eq (congrArg φ.Realize (funext fun z ↦ by cases z <;> rfl)))
    dsimp only [signed] at hs; by_cases hε : ε i = true <;> simp_all
  have haN_inj : Function.Injective aN := fun i j hij ↦ by
    by_contra hne
    have h1 := (hN i (fun k ↦ decide (k = i))).mpr (by simp)
    exact (by rw [hN j _]; simp [Ne.symm hne] :
      ¬ φ.Realize (Sum.elim (aN j) (bN fun k ↦ decide (k = i)))) (hij ▸ h1)
  refine ⟨N, inferInstance, inferInstance, hTN, Finset.univ.image aN,
    by rw [Finset.card_image_of_injective _ haN_inj, Finset.card_fin],
    formulaShatters_iff.mpr fun U _ ↦ ⟨bN fun i ↦ decide (aN i ∈ U), fun x hx ↦ ?_⟩⟩
  rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩; rw [hN i _]; exact decide_eq_true_iff

end ShatteringAndNIP

/-! ### 2. VC-Dimension, Dual VC-Dimension, and Sauer–Shelah–Perles -/

section VCDimensionAndSauerShelah
variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
/-- The finite family of traces `{a ∈ X | M ⊨ φ(a; b)}` induced on `X : Finset (α → M)` as the
parameter `b : β → M` varies. -/
noncomputable def formulaTraceFinset (M : Type w) [L.Structure M]
    (φ : L.Formula (α ⊕ β)) (X : Finset (α → M)) : Finset (Finset (α → M)) :=
  @Finset.filter _ (fun U ↦ ∃ b : β → M, ∀ a ∈ X, φ.Realize (Sum.elim a b) ↔ a ∈ U)
    (Classical.decPred _) X.powerset

/-- Definitional equality for `formulaTraceFinset`. -/
theorem formulaTraceFinset_def (M : Type w) [L.Structure M]
    (φ : L.Formula (α ⊕ β)) (X : Finset (α → M)) : formulaTraceFinset M φ X =
    @Finset.filter _ (fun U ↦ ∃ b : β → M, ∀ a ∈ X, φ.Realize (Sum.elim a b) ↔ a ∈ U)
      (Classical.decPred _) X.powerset := by rfl

/-- Membership characterization for `formulaTraceFinset`. -/
@[simp, grind =] theorem mem_formulaTraceFinset_iff {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {X U : Finset (α → M)} : U ∈ formulaTraceFinset M φ X ↔
    U ⊆ X ∧ ∃ b : β → M, ∀ a ∈ X, φ.Realize (Sum.elim a b) ↔ a ∈ U := by
  simp [formulaTraceFinset]

/-- Alternative membership characterization via `Finset.filter`. -/
theorem mem_formulaTraceFinset_iff_filter {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)}
    {X U : Finset (α → M)} : U ∈ formulaTraceFinset M φ X ↔ ∃ b : β → M,
      @Finset.filter _ (fun a ↦ φ.Realize (Sum.elim a b)) (Classical.decPred _) X = U := by
  classical
  rw [mem_formulaTraceFinset_iff]
  refine ⟨fun ⟨hUX, b, hb⟩ ↦ ⟨b, Finset.ext fun a ↦ by
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨haX, hφ⟩ ↦ (hb a haX).mp hφ, fun haU ↦ ⟨hUX haU, (hb a (hUX haU)).mpr haU⟩⟩⟩,
    fun ⟨b, hb⟩ ↦ hb ▸ ⟨Finset.filter_subset _ _, b, fun a haX ↦ by simp [haX]⟩⟩

/-- Every trace of `φ` on `X` is a subset of `X`. -/
theorem formulaTraceFinset_subset_powerset (M : Type w) [L.Structure M]
    (φ : L.Formula (α ⊕ β)) (X : Finset (α → M)) : formulaTraceFinset M φ X ⊆ X.powerset := by
  classical rw [formulaTraceFinset_def]; exact Finset.filter_subset _ _

/-- `φ` shatters `X` iff its trace family on `X` is `X.powerset`. -/
theorem formulaShatters_iff_traceFinset_eq_powerset {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {X : Finset (α → M)} :
    FormulaShatters M φ X ↔ formulaTraceFinset M φ X = X.powerset := by
  rw [formulaShatters_iff, Finset.ext_iff]
  refine ⟨fun h U ↦ ?_, fun h U hU ↦
      (mem_formulaTraceFinset_iff.mp ((h U).mpr (Finset.mem_powerset.mpr hU))).2⟩
  simp only [mem_formulaTraceFinset_iff, Finset.mem_powerset]
  exact ⟨And.left, fun hU ↦ ⟨hU, h U hU⟩⟩

/-- `φ` shatters `X` iff its trace family on `X` has cardinality `2 ^ X.card`. -/
theorem formulaShatters_iff_card_traceFinset_eq_two_pow {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {X : Finset (α → M)} :
    FormulaShatters M φ X ↔ (formulaTraceFinset M φ X).card = 2 ^ X.card := by
  rw [formulaShatters_iff_traceFinset_eq_powerset, ← Finset.card_powerset]
  exact ⟨congrArg Finset.card,
    Finset.eq_of_subset_of_card_le (formulaTraceFinset_subset_powerset M φ X) ∘ le_of_eq ∘ Eq.symm⟩

/-- Dual trace family of `φ(x; y)` on `B : Finset (β → M)` (complete `φ`-types over `B`). -/
noncomputable def formulaDualTraceFinset (M : Type w) [L.Structure M]
    (φ : L.Formula (α ⊕ β)) (B : Finset (β → M)) : Finset (Finset (β → M)) :=
  formulaTraceFinset M (φ.relabel Sum.swap) B

/-- Definitional equality for `formulaDualTraceFinset`. -/
theorem formulaDualTraceFinset_def (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β))
    (B : Finset (β → M)) :
    formulaDualTraceFinset M φ B = formulaTraceFinset M (φ.relabel Sum.swap) B := by rfl

/-- Membership characterization for `formulaDualTraceFinset`. -/
@[simp, grind =] theorem mem_formulaDualTraceFinset_iff {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {B V : Finset (β → M)} : V ∈ formulaDualTraceFinset M φ B ↔
    V ⊆ B ∧ ∃ a : α → M, ∀ b ∈ B, φ.Realize (Sum.elim a b) ↔ b ∈ V := by
  simp only [formulaDualTraceFinset, mem_formulaTraceFinset_iff, Formula.realize_relabel]
  refine and_congr_right fun _ ↦ exists_congr fun a ↦ forall₂_congr fun b _ ↦ ?_
  rw [show Sum.elim b a ∘ Sum.swap = Sum.elim a b from funext fun z ↦ by cases z <;> rfl]

/-- The Vapnik–Chervonenkis (VC) dimension of `φ(x; y)` in `M`, taking values in `ℕ∞`. -/
noncomputable def formulaVCDim (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β)) : ℕ∞ :=
  ⨆ (d : ℕ) (_ : HasShatteredFinsetOfCard M φ d), (d : ℕ∞)

/-- Definitional equality for `formulaVCDim`. -/
theorem formulaVCDim_def (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β)) :
    formulaVCDim M φ = ⨆ (d : ℕ) (_ : HasShatteredFinsetOfCard M φ d), (d : ℕ∞) := by rfl

/-- The dual VC-dimension of `φ(x; y)` in `M`, i.e., `formulaVCDim M (φ.relabel Sum.swap)`. -/
noncomputable def formulaDualVCDim (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β)) : ℕ∞ :=
  formulaVCDim M (φ.relabel Sum.swap)

/-- Definitional equality for `formulaDualVCDim`. -/
theorem formulaDualVCDim_def (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β)) :
    formulaDualVCDim M φ = formulaVCDim M (φ.relabel Sum.swap) := by rfl

/-- Shattering a `d`-element finset yields `d ≤ formulaVCDim M φ`. -/
theorem coe_le_formulaVCDim_of_hasShatteredFinsetOfCard {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {d : ℕ} (h : HasShatteredFinsetOfCard M φ d) :
    (d : ℕ∞) ≤ formulaVCDim M φ := le_iSup₂_of_le d h le_rfl

/-- `formulaVCDim M φ ≤ d` iff `φ` shatters no finset of cardinality `d + 1` in `M`. -/
theorem formulaVCDim_le_coe_iff {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)} {d : ℕ} :
    formulaVCDim M φ ≤ (d : ℕ∞) ↔ ¬ HasShatteredFinsetOfCard M φ (d + 1) :=
  ⟨fun hle hshat ↦ Nat.not_succ_le_self d
    (Nat.cast_le.mp ((coe_le_formulaVCDim_of_hasShatteredFinsetOfCard hshat).trans hle)),
    fun hno ↦ iSup₂_le fun n hn ↦ by
      by_contra hlt; have : ¬ n ≤ d := fun h ↦ hlt (Nat.cast_le.mpr h)
      exact hno (Formula.HasShatteredSetOfCard.mono (by omega) hn)⟩

/-- `formulaDualVCDim M φ ≤ d` iff `φ.relabel Sum.swap` shatters no `(d + 1)`-finset in `M`. -/
theorem formulaDualVCDim_le_coe_iff {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)} {d : ℕ} :
    formulaDualVCDim M φ ≤ (d : ℕ∞) ↔ ¬ HasShatteredFinsetOfCard M (φ.relabel Sum.swap) (d + 1) :=
  formulaVCDim_le_coe_iff

/-- Swapping variables exchanges `formulaDualVCDim` and `formulaVCDim`. -/
theorem formulaDualVCDim_swap (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β)) :
    formulaDualVCDim M (φ.relabel Sum.swap) = formulaVCDim M φ := by
  have hswap : (φ.relabel Sum.swap).relabel Sum.swap = φ := Formula.opp_opp φ
  rw [formulaDualVCDim_def, hswap]

/-- **Sauer–Shelah–Perles Shattering Bound**: if `formulaVCDim M φ ≤ d`, then for every finite set
`X : Finset (α → M)`, `(formulaTraceFinset M φ X).card ≤ ∑ k ∈ Finset.Iic d, X.card.choose k`. -/
theorem card_formulaTraceFinset_le_sum_choose {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {d : ℕ} (hvc : formulaVCDim M φ ≤ (d : ℕ∞)) (X : Finset (α → M)) :
    (formulaTraceFinset M φ X).card ≤ ∑ k ∈ Finset.Iic d, X.card.choose k := by
  classical
  have hno : ¬ HasShatteredFinsetOfCard M φ (d + 1) := formulaVCDim_le_coe_iff.mp hvc
  let toSub (U : Finset (α → M)) : Finset ↥X := Finset.univ.filter fun x : ↥X ↦ x.1 ∈ U
  let 𝒜 : Finset (Finset ↥X) := (formulaTraceFinset M φ X).image toSub
  have hinj : Set.InjOn toSub (formulaTraceFinset M φ X : Set (Finset (α → M))) := by
    intro U₁ hU₁ U₂ hU₂ hEq; ext a; by_cases ha : a ∈ X
    · simpa [toSub] using Finset.ext_iff.mp hEq ⟨a, ha⟩
    · exact iff_of_false (fun h ↦ ha ((mem_formulaTraceFinset_iff.mp (Finset.mem_coe.mp hU₁)).1 h))
        (fun h ↦ ha ((mem_formulaTraceFinset_iff.mp (Finset.mem_coe.mp hU₂)).1 h))
  have h𝒜_vc : 𝒜.vcDim ≤ d := by
    by_contra hlt
    have hge : d + 1 ≤ 𝒜.shatterer.sup Finset.card := by
      change ¬ (𝒜.shatterer.sup Finset.card ≤ d) at hlt; omega
    obtain ⟨s, hs_mem, hs_card⟩ := (Finset.le_sup_iff (Nat.succ_pos d)).mp hge
    obtain ⟨s', hs'_sub, hs'_card⟩ := Finset.exists_subset_card_eq hs_card
    refine hno ⟨s'.map ⟨Subtype.val, Subtype.val_injective⟩, by simpa using hs'_card,
      formulaShatters_iff.mpr fun U _ ↦ ?_⟩
    obtain ⟨v, hv𝒜, hsv⟩ := ((Finset.mem_shatterer.mp hs_mem).mono_right hs'_sub)
      (t := s'.filter fun x : ↥X ↦ x.1 ∈ U) (Finset.filter_subset _ _)
    rcases Finset.mem_image.mp hv𝒜 with ⟨W, hW_mem, rfl⟩
    obtain ⟨-, b, hb⟩ := mem_formulaTraceFinset_iff.mp hW_mem
    refine ⟨b, fun a ha ↦ ?_⟩; rcases Finset.mem_map.mp ha with ⟨x, hx_s', rfl⟩
    have hxW : x ∈ toSub W ↔ x.1 ∈ W := by simp [toSub]
    have hxI : x ∈ s' ∩ toSub W ↔ x.1 ∈ U := by
      rw [hsv, Finset.mem_filter]; exact ⟨And.right, fun h ↦ ⟨hx_s', h⟩⟩
    change φ.Realize (Sum.elim x.1 b) ↔ x.1 ∈ U; rw [hb x.1 x.2, ← hxW]
    exact ⟨fun hx ↦ hxI.mp (Finset.mem_inter.mpr ⟨hx_s', hx⟩),
      fun hx ↦ (Finset.mem_inter.mp (hxI.mpr hx)).2⟩
  rw [← Finset.card_image_of_injOn hinj, ← Fintype.card_coe X]
  exact (Finset.card_le_card_shatterer 𝒜).trans (Finset.card_shatterer_le_sum_vcDim.trans
    (Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr h𝒜_vc)))

/-- **Dual Sauer–Shelah–Perles Bound**: if `formulaDualVCDim M φ ≤ d`, then the number of distinct
`φ`-types realized over `B : Finset (β → M)` is at most `∑ k ∈ Finset.Iic d, B.card.choose k`. -/
theorem card_formulaDualTraceFinset_le_sum_choose {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {d : ℕ} (hdvc : formulaDualVCDim M φ ≤ (d : ℕ∞))
    (B : Finset (β → M)) :
    (formulaDualTraceFinset M φ B).card ≤ ∑ k ∈ Finset.Iic d, B.card.choose k :=
  card_formulaTraceFinset_le_sum_choose hdvc B

/-- Exact characterization of `formulaVCDim M φ ≤ d` by the polynomial trace bound of degree `d`. -/
theorem formulaVCDim_le_coe_iff_polynomial_trace_bound {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {d : ℕ} : formulaVCDim M φ ≤ (d : ℕ∞) ↔
      ∀ X : Finset (α → M),
        (formulaTraceFinset M φ X).card ≤ ∑ k ∈ Finset.Iic d, X.card.choose k := by
  refine ⟨fun hvc X ↦ card_formulaTraceFinset_le_sum_choose hvc X, fun hbound ↦ ?_⟩
  rw [formulaVCDim_le_coe_iff]; rintro ⟨X, hcard, hshat⟩
  have hle := hbound X
  rw [formulaShatters_iff_card_traceFinset_eq_two_pow.mp hshat, hcard,
    show Finset.Iic d = Finset.range (d + 1) from
      Finset.ext fun _ ↦ by simp only [Finset.mem_Iic, Finset.mem_range]; omega] at hle
  have hsum : ∑ k ∈ Finset.range (d + 1), (d + 1).choose k + (d + 1).choose (d + 1) =
      2 ^ (d + 1) := by rw [← Finset.sum_range_succ, Nat.sum_range_choose]
  rw [Nat.choose_self] at hsum; omega

/-- Model-level NIP is equivalent to finite VC-dimension (`formulaVCDim M φ < ⊤`). -/
theorem isNIPFormulaIn_iff_vcDim_lt_top {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)} :
    IsNIPFormulaIn M φ ↔ formulaVCDim M φ < ⊤ :=
  ⟨fun ⟨d, hd⟩ ↦ (formulaVCDim_le_coe_iff.mpr fun h ↦
      hd (Formula.HasShatteredSetOfCard.mono (Nat.le_succ d) h)).trans_lt (ENat.natCast_lt_top d),
    fun hlt ↦ let ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hlt.ne
      ⟨d + 1, formulaVCDim_le_coe_iff.mp (hd ▸ le_rfl)⟩⟩

/-- Model-level NIP is equivalent to finite dual VC-dimension (`formulaDualVCDim M φ < ⊤`). -/
theorem isNIPFormulaIn_iff_dualVCDim_lt_top {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} : IsNIPFormulaIn M φ ↔ formulaDualVCDim M φ < ⊤ :=
  Formula.isNIPIn_opp_iff.symm.trans isNIPFormulaIn_iff_vcDim_lt_top

/-- Model-level NIP is equivalent to a uniform Sauer–Shelah–Perles polynomial trace bound. -/
theorem isNIPFormulaIn_iff_polynomial_trace_bound {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} : IsNIPFormulaIn M φ ↔ ∃ d : ℕ, ∀ X : Finset (α → M),
      (formulaTraceFinset M φ X).card ≤ ∑ k ∈ Finset.Iic d, X.card.choose k := by
  rw [isNIPFormulaIn_iff_vcDim_lt_top]
  exact ⟨fun hlt ↦ let ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hlt.ne
      ⟨d, formulaVCDim_le_coe_iff_polynomial_trace_bound.mp (hd ▸ le_rfl)⟩,
    fun ⟨d, hd⟩ ↦ (formulaVCDim_le_coe_iff_polynomial_trace_bound.mpr hd).trans_lt
      (ENat.natCast_lt_top d)⟩

/-- **Four-Way Characterization of Model-Level NIP**: NIP, finite VC-dimension, finite dual
VC-dimension, and the Sauer–Shelah–Perles polynomial trace bound are equivalent. -/
theorem isNIPFormulaIn_tfae (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β)) :
    [IsNIPFormulaIn M φ, formulaVCDim M φ < ⊤, formulaDualVCDim M φ < ⊤,
     ∃ d : ℕ, ∀ X : Finset (α → M),
       (formulaTraceFinset M φ X).card ≤ ∑ k ∈ Finset.Iic d, X.card.choose k].TFAE := by
  tfae_have 1 ↔ 2 := isNIPFormulaIn_iff_vcDim_lt_top
  tfae_have 1 ↔ 3 := isNIPFormulaIn_iff_dualVCDim_lt_top
  tfae_have 1 ↔ 4 := isNIPFormulaIn_iff_polynomial_trace_bound; tfae_finish

end VCDimensionAndSauerShelah

/-! ### 3. Closure of NIP Formulas Under Boolean Combinations -/

section BooleanCombinations
variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂} {γ : Type*}
/-- Finite Boolean combinations generated by a set `S` of `L`-formulas. -/
inductive BooleanCombination (S : Set (L.Formula γ)) : L.Formula γ → Prop
  | mem {φ : L.Formula γ} : φ ∈ S → BooleanCombination S φ
  | bot : BooleanCombination S ⊥
  | top : BooleanCombination S ⊤
  | not {φ} : BooleanCombination S φ → BooleanCombination S (∼φ)
  | inf {φ ψ} : BooleanCombination S φ → BooleanCombination S ψ → BooleanCombination S (φ ⊓ ψ)
  | sup {φ ψ} : BooleanCombination S φ → BooleanCombination S ψ → BooleanCombination S (φ ⊔ ψ)
  | imp {φ ψ} : BooleanCombination S φ → BooleanCombination S ψ → BooleanCombination S (φ ⟹ ψ)
  | iff {φ ψ} : BooleanCombination S φ → BooleanCombination S ψ → BooleanCombination S (φ ⇔ ψ)

/-- Every quantifier-free formula is a finite Boolean combination of atomic formulas. -/
theorem BooleanCombination.of_isQF {φ : L.Formula γ} (hφ : φ.IsQF) :
    BooleanCombination {θ : L.Formula γ | θ.IsAtomic} φ := by
  induction hφ with
  | falsum => exact BooleanCombination.bot
  | of_isAtomic h => exact BooleanCombination.mem h
  | imp _ _ ih₁ ih₂ => exact BooleanCombination.imp ih₁ ih₂

/-- The false formula `⊥` is NIP in every structure `M`. -/
theorem isNIPFormulaIn_bot (M : Type w) [L.Structure M] :
    IsNIPFormulaIn M (⊥ : L.Formula (α ⊕ β)) := ⟨1, fun ⟨S, _, hshat⟩ ↦ by
  obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨b, hb⟩ := (formulaShatters_iff.mp hshat) S Finset.Subset.rfl
  exact (Formula.realize_bot (L := L) (M := M)).mp ((hb a haS).mpr haS)⟩

/-- The true formula `⊤` is NIP in every structure `M`. -/
theorem isNIPFormulaIn_top (M : Type w) [L.Structure M] :
    IsNIPFormulaIn M (⊤ : L.Formula (α ⊕ β)) := ⟨1, fun ⟨S, _, hshat⟩ ↦ by
  obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨b, hb⟩ := (formulaShatters_iff.mp hshat) ∅ (Finset.empty_subset S)
  exact Finset.notMem_empty a ((hb a haS).mp ((Formula.realize_top (L := L) (M := M)).mpr trivial))⟩

/-- Implication closure of model-level NIP. -/
theorem isNIPFormulaIn_imp {M : Type w} [L.Structure M] {φ₁ φ₂ : L.Formula (α ⊕ β)}
    (h₁ : IsNIPFormulaIn M φ₁) (h₂ : IsNIPFormulaIn M φ₂) : IsNIPFormulaIn M (φ₁ ⟹ φ₂) := by
  obtain ⟨d, hd⟩ := (Formula.isNIPIn_not_iff.mpr h₁).sup h₂
  exact ⟨d, fun ⟨S, hcard, hshat⟩ ↦
    hd ⟨S, hcard, (formulaShatters_congr fun v ↦ by simp [imp_iff_not_or]).mp hshat⟩⟩

/-- Bi-implication closure of model-level NIP. -/
theorem isNIPFormulaIn_biimp {M : Type w} [L.Structure M] {φ₁ φ₂ : L.Formula (α ⊕ β)}
    (h₁ : IsNIPFormulaIn M φ₁) (h₂ : IsNIPFormulaIn M φ₂) : IsNIPFormulaIn M (φ₁ ⇔ φ₂) :=
  (isNIPFormulaIn_imp h₁ h₂).inf (isNIPFormulaIn_imp h₂ h₁)

/-- Any finite Boolean combination of formulas that are NIP in `M` is NIP in `M`. -/
theorem isNIPFormulaIn_booleanCombination {M : Type w} [L.Structure M]
    {S : Set (L.Formula (α ⊕ β))} (hS : ∀ ψ ∈ S, IsNIPFormulaIn M ψ)
    {φ : L.Formula (α ⊕ β)} (hφ : BooleanCombination S φ) : IsNIPFormulaIn M φ := by
  induction hφ with
  | mem h => exact hS _ h
  | bot => exact isNIPFormulaIn_bot M
  | top => exact isNIPFormulaIn_top M
  | not _ ih => exact Formula.isNIPIn_not_iff.mpr ih
  | inf _ _ ih₁ ih₂ => exact ih₁.inf ih₂
  | sup _ _ ih₁ ih₂ => exact ih₁.sup ih₂
  | imp _ _ ih₁ ih₂ => exact isNIPFormulaIn_imp ih₁ ih₂
  | iff _ _ ih₁ ih₂ => exact isNIPFormulaIn_biimp ih₁ ih₂

/-- The false formula `⊥` is NIP in every theory `T`. -/
theorem isNIPFormula_bot (T : L.Theory) : IsNIPFormula T (⊥ : L.Formula (α ⊕ β)) := fun hip ↦ by
  obtain ⟨M, hStr, _, _, S, _, hshat⟩ := hip 1; let _ : L.Structure M := hStr
  obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨b, hb⟩ := (formulaShatters_iff.mp hshat) S Finset.Subset.rfl
  exact (Formula.realize_bot (L := L) (M := M)).mp ((hb a haS).mpr haS)

/-- The true formula `⊤` is NIP in every theory `T`. -/
theorem isNIPFormula_top (T : L.Theory) : IsNIPFormula T (⊤ : L.Formula (α ⊕ β)) :=
  (isNIPFormula_congr (ψ := ∼(⊥ : L.Formula (α ⊕ β))) fun _ _ _ _ _ ↦ by simp).mpr
    (Theory.isNIPFormula_not_iff.mpr (isNIPFormula_bot T))

/-- Implication closure of theory-level NIP. -/
theorem isNIPFormula_imp {T : L.Theory} {φ₁ φ₂ : L.Formula (α ⊕ β)}
    (h₁ : IsNIPFormula T φ₁) (h₂ : IsNIPFormula T φ₂) : IsNIPFormula T (φ₁ ⟹ φ₂) :=
  (isNIPFormula_congr fun _ _ _ _ v ↦ by simp [imp_iff_not_or]).mpr
    ((Theory.isNIPFormula_not_iff.mpr h₁).sup h₂)

/-- Bi-implication closure of theory-level NIP. -/
theorem isNIPFormula_biimp {T : L.Theory} {φ₁ φ₂ : L.Formula (α ⊕ β)}
    (h₁ : IsNIPFormula T φ₁) (h₂ : IsNIPFormula T φ₂) : IsNIPFormula T (φ₁ ⇔ φ₂) :=
  (isNIPFormula_imp h₁ h₂).inf (isNIPFormula_imp h₂ h₁)

/-- **Boolean Combination Closure of NIP Formulas**: any finite Boolean combination of formulas
that are NIP in a theory `T` is NIP in `T`. -/
theorem isNIP_booleanCombination {T : L.Theory} {S : Set (L.Formula (α ⊕ β))}
    (hS : ∀ ψ ∈ S, IsNIPFormula T ψ) {φ : L.Formula (α ⊕ β)}
    (hφ : BooleanCombination S φ) : IsNIPFormula T φ := by
  induction hφ with
  | mem h => exact hS _ h
  | bot => exact isNIPFormula_bot T
  | top => exact isNIPFormula_top T
  | not _ ih => exact Theory.isNIPFormula_not_iff.mpr ih
  | inf _ _ ih₁ ih₂ => exact ih₁.inf ih₂
  | sup _ _ ih₁ ih₂ => exact ih₁.sup ih₂
  | imp _ _ ih₁ ih₂ => exact isNIPFormula_imp ih₁ ih₂
  | iff _ _ ih₁ ih₂ => exact isNIPFormula_biimp ih₁ ih₂

end BooleanCombinations

/-! ### 4. Order-Indiscernible Sequences and Alternation Bounds -/

section IndiscernibleAlternation
variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
/-- A sequence `b : I → β → M` is order-indiscernible over `A ⊆ M` if strictly increasing
tuples share `L[[A]]`-types (alias for `FirstOrder.Language.IsIndiscernibleSeq`). -/
abbrev IsOrderIndiscernible (M : Type w) [L.Structure M] (A : Set M)
    {I : Type u₃} [LinearOrder I] (b : I → β → M) : Prop := L.IsIndiscernibleSeq A b

/-- `φ(a; b_i)` has at least `k` truth-value alternations along `b : I → β → M`. -/
def HasAlternationAt (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β))
    {I : Type u₃} [LinearOrder I] (b : I → β → M) (a : α → M) (k : ℕ) : Prop :=
  ∃ f : Fin (k + 1) → I, StrictMono f ∧ ∀ r : Fin k,
    φ.Realize (Sum.elim a (b (f r.castSucc))) ↔ ¬ φ.Realize (Sum.elim a (b (f r.succ)))

/-- Definitional equality for `HasAlternationAt`. -/
theorem hasAlternationAt_def (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β))
    {I : Type u₃} [LinearOrder I] (b : I → β → M) (a : α → M) (k : ℕ) :
    HasAlternationAt M φ b a k = (∃ f : Fin (k + 1) → I, StrictMono f ∧ ∀ r : Fin k,
      φ.Realize (Sum.elim a (b (f r.castSucc))) ↔ ¬ φ.Realize (Sum.elim a (b (f r.succ)))) := by
  rfl

/-- Unfolding equivalence for `HasAlternationAt`. -/
@[simp, grind =] theorem hasAlternationAt_iff {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)}
    {I : Type u₃} [LinearOrder I] {b : I → β → M} {a : α → M} {k : ℕ} :
    HasAlternationAt M φ b a k ↔ ∃ f : Fin (k + 1) → I, StrictMono f ∧ ∀ r : Fin k,
      φ.Realize (Sum.elim a (b (f r.castSucc))) ↔ ¬ φ.Realize (Sum.elim a (b (f r.succ))) := by
  rfl

/-- Downward monotonicity of `HasAlternationAt` in the number of alternations. -/
theorem HasAlternationAt.mono {M : Type w} [L.Structure M] {φ : L.Formula (α ⊕ β)}
    {I : Type u₃} [LinearOrder I] {b : I → β → M} {a : α → M} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : HasAlternationAt M φ b a k₂) : HasAlternationAt M φ b a k₁ :=
  let ⟨f, hf_mono, hf_alt⟩ := h
  ⟨fun i ↦ f (Fin.castLE (Nat.succ_le_succ hk) i), fun _ _ hij ↦ hf_mono hij,
    fun r ↦ hf_alt (Fin.castLE hk r)⟩

/-- **Dual-Side Indiscernible Alternation Bound**: if `α` is finite and `formulaDualVCDim M φ ≤ d`,
then along any `∅`-order-indiscernible sequence `b : I → β → M` (for any linear order `I`) and for
every `a : α → M`, `φ(a; b_i)` has at most `2 * d` alternations (hence not `2 * d + 1`). -/
theorem not_hasAlternationAt_of_dualVCDim_le [Finite α] {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {d : ℕ} (hdvc : formulaDualVCDim M φ ≤ (d : ℕ∞))
    {I : Type u₃} [LinearOrder I] {b : I → β → M}
    (hb : IsOrderIndiscernible (L := L) M ∅ b) (a : α → M) :
    ¬ HasAlternationAt M φ b a (2 * d + 1) := by
  classical
  rintro ⟨f, hf_mono, hf_alt⟩
  have hshat : ¬ HasShatteredFinsetOfCard M (φ.relabel Sum.swap) (d + 1) :=
    formulaDualVCDim_le_coe_iff.mp hdvc
  let f₀ : Fin (d + 1) → I := fun j ↦ f ⟨2 * j.val, by omega⟩
  have hf₀_mono : StrictMono f₀ := fun _ _ hj ↦ hf_mono (Fin.mk_lt_mk.mpr (by omega))
  let ψ (ε : Fin (d + 1) → Bool) : L[[(∅ : Set M)]].Formula (Fin (d + 1) × β) :=
    (L.lhomWithConstants (∅ : Set M)).onFormula ((Formula.iInf fun j ↦
      (if ε j then φ.relabel Sum.swap else ∼(φ.relabel Sum.swap)).relabel
        (Sum.map (fun y : β ↦ (j, y)) id)).iExs α)
  have hψ_iff (ε : Fin (d + 1) → Bool) (w : Fin (d + 1) × β → M) : (ψ ε).Realize w ↔
      ∃ x : α → M, ∀ j : Fin (d + 1), φ.Realize (Sum.elim x (fun y ↦ w (j, y))) ↔ ε j = true := by
    simp only [ψ, LHom.realize_onFormula, Formula.realize_iExs, Formula.realize_iInf,
      Formula.realize_relabel]
    refine exists_congr fun x ↦ forall_congr' fun j ↦ ?_
    have hmap : φ.Realize ((Sum.elim w x ∘ Sum.map (fun y : β ↦ (j, y)) id) ∘ Sum.swap) ↔
        φ.Realize (Sum.elim x (fun y ↦ w (j, y))) :=
      iff_of_eq (congrArg φ.Realize (funext fun z ↦ by rcases z with _ | _ <;> rfl))
    cases hε : ε j
    · simp only [Bool.false_eq_true, ↓reduceIte, Formula.realize_not, Formula.realize_relabel]
      rw [hmap]; simp
    · simp only [↓reduceIte, Formula.realize_relabel]; rw [hmap]; simp
  have hex_a (ε : Fin (d + 1) → Bool) : ∃ x : α → M, ∀ j : Fin (d + 1),
      φ.Realize (Sum.elim x (b (f₀ j))) ↔ ε j = true := by
    let g_raw : Fin (d + 1) → Fin (2 * d + 2) := fun j ↦
      if φ.Realize (Sum.elim a (b (f ⟨2 * j.val, by omega⟩))) ↔ ε j = true
      then ⟨2 * j.val, by omega⟩ else ⟨2 * j.val + 1, by omega⟩
    have hg_mono : StrictMono (f ∘ g_raw) := fun _ _ hj ↦ hf_mono (by
      change (g_raw _).val < (g_raw _).val; dsimp only [g_raw]
      split_ifs <;> simp only [] <;> omega)
    have hψ_f₀ := (isIndiscernibleSeq_iff.mp hb (d + 1) (f ∘ g_raw) f₀ hg_mono hf₀_mono (ψ ε)).mp
      ((hψ_iff ε _).mpr ⟨a, fun j ↦ by
        dsimp only [Function.comp_apply, g_raw]; split_ifs with h
        · exact h
        · have hflip := hf_alt ⟨2 * j.val, by omega⟩
          change (φ.Realize (Sum.elim a (b (f ⟨2 * j.val, by omega⟩))) ↔
            ¬ φ.Realize (Sum.elim a (b (f ⟨2 * j.val + 1, by omega⟩)))) at hflip
          cases hε : ε j <;> simp_all⟩)
    exact (hψ_iff ε _).mp hψ_f₀
  choose a_fam ha_fam using hex_a
  let b₀ : Fin (d + 1) → β → M := fun j ↦ b (f₀ j)
  have hb₀_inj : Function.Injective b₀ := fun j₁ j₂ hEq ↦ by
    by_contra hne
    have h1 := (ha_fam (fun k ↦ decide (k = j₁)) j₁).mpr (by simp)
    have h2 : ¬ φ.Realize (Sum.elim (a_fam fun k ↦ decide (k = j₁)) (b₀ j₂)) := by
      rw [ha_fam _ j₂]; simp [Ne.symm hne]
    exact h2 (hEq ▸ h1)
  refine hshat ⟨Finset.univ.image b₀,
    by rw [Finset.card_image_of_injective _ hb₀_inj, Finset.card_fin],
    formulaShatters_iff.mpr fun U _ ↦ ⟨a_fam fun j ↦ decide (b₀ j ∈ U), fun y hy ↦ ?_⟩⟩
  rcases Finset.mem_image.mp hy with ⟨j, -, rfl⟩
  rw [Formula.realize_relabel, show Sum.elim (b₀ j) _ ∘ Sum.swap = Sum.elim _ (b₀ j) from
    funext fun z ↦ by cases z <;> rfl, ha_fam]
  exact decide_eq_true_iff

/-- **Primal-Side Indiscernible Alternation Bound**: if `β` is finite and `formulaVCDim M φ ≤ d`,
then along any `∅`-order-indiscernible sequence `a : I → α → M` (for any linear order `I`) and for
every `b : β → M`, `φ(a_i; b)` has at most `2 * d` alternations (hence not `2 * d + 1`). -/
theorem not_hasAlternationAt_primal_of_vcDim_le [Finite β] {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {d : ℕ} (hvc : formulaVCDim M φ ≤ (d : ℕ∞))
    {I : Type u₃} [LinearOrder I] {a : I → α → M}
    (ha : IsOrderIndiscernible (L := L) M ∅ a) (b : β → M) :
    ¬ HasAlternationAt M (φ.relabel Sum.swap) a b (2 * d + 1) :=
  not_hasAlternationAt_of_dualVCDim_le (by rwa [formulaDualVCDim_swap]) ha b

/-- **Uniform Indiscernible Alternation Bound for NIP Formulas**: if `α` is finite and `φ(x; y)` is
NIP in `T`, then there is a uniform `N : ℕ` bounding the alternations of `φ(a; b_i)` along every
`∅`-order-indiscernible sequence `b` (for any linear order `I`) in every nonempty model `M ⊨ T`. -/
theorem indiscernibleAlternationBound_of_isNIP [Finite α] {T : L.Theory}
    {φ : L.Formula (α ⊕ β)} (hnip : IsNIPFormula T φ) :
    ∃ N : ℕ, ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T]
      {I : Type u₃} [LinearOrder I] (b : I → β → M),
      IsOrderIndiscernible (L := L) M ∅ b → ∀ a : α → M, ¬ HasAlternationAt M φ b a (N + 1) := by
  have hdual : ¬ HasIndependenceProperty T (φ.relabel Sum.swap) :=
    Theory.isNIPFormula_opp_iff.mpr hnip
  rw [HasIndependenceProperty, Theory.hasIP_iff, not_forall] at hdual
  obtain ⟨d, hd⟩ := hdual
  refine ⟨2 * d, fun M _ _ _ I _ b hb a ↦ ?_⟩
  have hdvc : formulaDualVCDim M φ ≤ (d : ℕ∞) := formulaDualVCDim_le_coe_iff.mpr fun hshat ↦
    hd (hasShatteredFinsetOfCard_transfer
      (Formula.HasShatteredSetOfCard.mono (Nat.le_succ d) hshat))
  exact not_hasAlternationAt_of_dualVCDim_le hdvc hb a

private lemma exists_ramsey_homogeneous_seq (Ψ : List (Σ k : ℕ, L.Formula (Fin k × β))) (m : ℕ) :
    ∃ R : ℕ, ∀ (M : Type w) [L.Structure M] (c : Fin R → β → M),
      ∃ e : Fin m → Fin R, StrictMono e ∧
        ∀ p ∈ Ψ, ∀ f g : Fin p.1 → Fin m, StrictMono f → StrictMono g →
          (p.2.Realize (fun q ↦ c (e (f q.1)) q.2) ↔
            p.2.Realize (fun q ↦ c (e (g q.1)) q.2)) := by
  classical
  induction Ψ with
  | nil => exact ⟨m, fun _ _ _ ↦ ⟨id, strictMono_id, fun _ hp ↦ (List.not_mem_nil hp).elim⟩⟩
  | cons hd tl ih =>
    rcases hd with ⟨k, ψ⟩; obtain ⟨R', hR'⟩ := ih
    obtain ⟨R, hRamsey⟩ := Finset.exists_isHypergraphRamsey₂ k R' R'
    refine ⟨R, fun M _ c ↦ ?_⟩
    let col : {s : Finset (Fin R) // s.card = k} → Fin 2 := fun s ↦
      if ψ.Realize (fun q ↦ c (s.1.orderEmbOfFin s.2 q.1) q.2) then 0 else 1
    obtain ⟨col0, H, hHcard, hHmono⟩ : ∃ (col0 : Fin 2) (H : Finset (Fin R)),
        H.card = R' ∧ Finset.IsUniformMono k col col0 H :=
      (Finset.isHypergraphRamsey₂_iff.mp hRamsey col).elim (fun ⟨H, h1, h2⟩ ↦ ⟨0, H, h1, h2⟩)
        fun ⟨H, h1, h2⟩ ↦ ⟨1, H, h1, h2⟩
    let embH : Fin R' ↪o Fin R := H.orderEmbOfFin hHcard
    obtain ⟨e', he'_mono, he'_hom⟩ := hR' M (fun i ↦ c (embH i))
    let e : Fin m → Fin R := embH ∘ e'
    have he_mono : StrictMono e := embH.strictMono.comp he'_mono
    refine ⟨e, he_mono, fun p hp f g hf hg ↦ ?_⟩
    rcases List.mem_cons.mp hp with rfl | hptl
    · have heval (h : Fin k → Fin m) (hh : StrictMono h) :
          (if ψ.Realize (fun q ↦ c (e (h q.1)) q.2) then (0 : Fin 2) else 1) = col0 := by
        let sh : Finset (Fin R) := Finset.univ.image (e ∘ h)
        have hsh_card : sh.card = k := by
          rw [Finset.card_image_of_injective _ (he_mono.comp hh).injective, Finset.card_fin]
        have hcol_h := Finset.isUniformMono_iff.mp hHmono sh hsh_card fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
          exact Finset.orderEmbOfFin_mem H hHcard (e' (h i))
        have hpt (i : Fin k) : sh.orderEmbOfFin hsh_card i = e (h i) :=
          (congrArg (fun u : Fin k ↪o Fin R ↦ u i) (Finset.orderEmbOfFin_unique' hsh_card
            (f := OrderEmbedding.ofStrictMono (e ∘ h) (he_mono.comp hh))
            fun j ↦ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)).symm
        simpa only [col, hpt] using hcol_h
      have hcol_eq := (heval f hf).trans (heval g hg).symm
      by_cases h1 : ψ.Realize (fun q ↦ c (e (f q.1)) q.2) <;>
        by_cases h2 : ψ.Realize (fun q ↦ c (e (g q.1)) q.2) <;> simp [h1, h2] at hcol_eq ⊢
    · exact he'_hom p hptl f g hf hg

private lemma formula_of_empty_constants_realize {M : Type w} [L.Structure M]
    {γ : Type*} (ψ : L[[(∅ : Set M)]].Formula γ) :
    ∃ ψ₀ : L.Formula γ, ∀ v : γ → M, ψ.Realize v ↔ ψ₀.Realize v := by
  have hterm : ∀ {n : ℕ} (t : L[[(∅ : Set M)]].Term (γ ⊕ Fin n)), ∃ t₀ : L.Term (γ ⊕ Fin n),
      ∀ (v : γ → M) (xs : Fin n → M), t.realize (Sum.elim v xs) = t₀.realize (Sum.elim v xs) := by
    intro n t; induction t with
    | var x => exact ⟨Term.var x, fun _ _ ↦ rfl⟩
    | @func l f ts ih =>
      rcases f with f₀ | c
      · choose ts₀ hts₀ using ih
        exact ⟨Term.func f₀ ts₀,
          fun v xs ↦ congrArg (Structure.funMap f₀) (funext fun i ↦ hts₀ i v xs)⟩
      · cases l with
        | zero => exact (Set.notMem_empty c.1 c.2).elim
        | succ _ => exact c.elim
  have hbf : ∀ {n : ℕ} (χ : L[[(∅ : Set M)]].BoundedFormula γ n), ∃ χ₀ : L.BoundedFormula γ n,
      ∀ (v : γ → M) (xs : Fin n → M), χ.Realize v xs ↔ χ₀.Realize v xs := by
    intro n χ; induction χ with
    | falsum => exact ⟨⊥, fun _ _ ↦ Iff.rfl⟩
    | equal t₁ t₂ =>
      obtain ⟨t₁₀, ht₁⟩ := hterm t₁; obtain ⟨t₂₀, ht₂⟩ := hterm t₂
      exact ⟨t₁₀.bdEqual t₂₀, fun v xs ↦ by simp [BoundedFormula.Realize, ht₁, ht₂]⟩
    | rel R ts =>
      rcases R with R₀ | r
      · choose ts₀ hts₀ using fun i ↦ hterm (ts i)
        exact ⟨Relations.boundedFormula R₀ ts₀,
          fun v xs ↦ iff_of_eq (congrArg (Structure.RelMap R₀) (funext fun i ↦ hts₀ i v xs))⟩
      · exact r.elim
    | imp _ _ ih₁ ih₂ =>
      obtain ⟨χ₁, h₁⟩ := ih₁; obtain ⟨χ₂, h₂⟩ := ih₂
      exact ⟨χ₁.imp χ₂, fun v xs ↦ by simp [BoundedFormula.realize_imp, h₁, h₂]⟩
    | all _ ih =>
      obtain ⟨χ₀, h₀⟩ := ih; exact ⟨χ₀.all, fun v xs ↦ forall_congr' fun a ↦ h₀ v (Fin.snoc xs a)⟩
  obtain ⟨ψ₀, hψ₀⟩ := hbf ψ; exact ⟨ψ₀, fun v ↦ hψ₀ v default⟩

private lemma exists_alternating_indiscernible_of_hasIndependenceProperty
    {T : L.Theory} {φ : L.Formula (α ⊕ β)} (hip : HasIndependenceProperty T φ) :
    ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T)
      (b : ℕ → β → M) (a : α → M),
      IsOrderIndiscernible (L := L) M ∅ b ∧ ∀ n : ℕ, φ.Realize (Sum.elim a (b n)) ↔ Even n := by
  classical
  have hip_swap : HasIndependenceProperty T (φ.relabel Sum.swap) := by
    by_contra h; exact (Theory.isNIPFormula_opp_iff.mp h) hip
  let Const : Type (max u₁ u₂) := α ⊕ (ℕ × β)
  let altAtom (n : ℕ) : L[[Const]].Sentence := ((L.lhomWithConstants Const).onFormula φ).subst
    (fun z ↦ (L.con (Sum.elim (fun x ↦ (Sum.inl x : Const))
      (fun y ↦ (Sum.inr (n, y) : Const)) z)).term)
  let altSent (n : ℕ) : L[[Const]].Sentence := if Even n then altAtom n else ∼(altAtom n)
  let evalAt {k : ℕ} (ψ : L.Formula (Fin k × β)) (f : Fin k → ℕ) : L[[Const]].Sentence :=
    ((L.lhomWithConstants Const).onFormula ψ).subst
      (fun q ↦ (L.con (Sum.inr (f q.1, q.2) : Const)).term)
  let IndIdx := Σ (k : ℕ), L.Formula (Fin k × β) × {f : Fin k → ℕ // StrictMono f} ×
    {g : Fin k → ℕ // StrictMono g}
  let indiscSent (p : IndIdx) : L[[Const]].Sentence :=
    (evalAt p.2.1 p.2.2.1.1) ⇔ (evalAt p.2.1 p.2.2.2.1)
  let T_ind : L[[Const]].Theory :=
    (L.lhomWithConstants Const).onTheory T ∪ Set.range altSent ∪ Set.range indiscSent
  have hreal_alt : ∀ {K : Type (max u v u₁ u₂)} [L.Structure K] [L[[Const]].Structure K]
      [(L.lhomWithConstants Const).IsExpansionOn K] (n : ℕ),
      K ⊨ altSent n ↔ (φ.Realize (Sum.elim (fun x ↦ (L.con (Sum.inl x : Const) : K))
        (fun y ↦ (L.con (Sum.inr (n, y) : Const) : K))) ↔ Even n) := by
    intro K _ _ _ n
    have hatom : K ⊨ altAtom n ↔ φ.Realize (Sum.elim (fun x ↦ (L.con (Sum.inl x : Const) : K))
        (fun y ↦ (L.con (Sum.inr (n, y) : Const) : K))) := (realize_subst_con φ _).trans
      (iff_of_eq (congrArg φ.Realize (funext fun z ↦ by cases z <;> rfl)))
    dsimp only [altSent]; by_cases hn : Even n <;> simp [hatom, hn]
  have hsat : T_ind.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro Δ hΔ
    let Δ_alt : Finset ℕ := (Δ.filter (· ∈ Set.range altSent)).image fun σ ↦
      if h : σ ∈ Set.range altSent then Classical.choose h else 0
    let pickInd (σ : L[[Const]].Sentence) : Option IndIdx :=
      if h : σ ∈ Set.range indiscSent then some (Classical.choose h) else none
    let indList := (Δ.filter (· ∈ Set.range indiscSent)).toList.filterMap pickInd
    let maxIdxF (p : IndIdx) : ℕ := max (Finset.univ.sup p.2.2.1.1) (Finset.univ.sup p.2.2.2.1)
    let m : ℕ := max (Δ_alt.sup id) ((indList.map maxIdxF).foldr max 0) + 1
    let Ψ : List (Σ k : ℕ, L.Formula (Fin k × β)) := indList.map fun p ↦ ⟨p.1, p.2.1⟩
    obtain ⟨R, hR⟩ := exists_ramsey_homogeneous_seq.{u, v, u₂, max u v u₁ u₂} (L := L) (β := β) Ψ m
    obtain ⟨M, hStr, hNe, hMod, S, hScard, hSshat⟩ := hip_swap R
    let _ : L.Structure M := hStr; have _ : Nonempty M := hNe; have _ : M ⊨ T := hMod
    let c : Fin R → β → M := fun i ↦ (S.equivFinOfCardEq hScard).symm i
    have hc_inj := Subtype.val_injective.comp (S.equivFinOfCardEq hScard).symm.injective
    obtain ⟨e, he_mono, he_hom⟩ := hR M c
    let U := (Finset.univ.filter fun r : Fin m ↦ Even r.val).image (c ∘ e)
    obtain ⟨a, ha⟩ := (formulaShatters_iff.mp hSshat) U fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨r, -, rfl⟩
      exact ((S.equivFinOfCardEq hScard).symm (e r)).2
    have ha_even (r : Fin m) : φ.Realize (Sum.elim a (c (e r))) ↔ Even r.val := by
      have h1 := ha (c (e r)) ((S.equivFinOfCardEq hScard).symm (e r)).2
      rw [Formula.realize_relabel, show Sum.elim (c (e r)) a ∘ Sum.swap = Sum.elim a (c (e r)) from
        funext fun z ↦ by cases z <;> rfl] at h1
      rw [h1]; simp only [U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply]
      exact ⟨fun ⟨r', hr', hEq⟩ ↦ he_mono.injective (hc_inj hEq) ▸ hr', fun hr ↦ ⟨r, hr, rfl⟩⟩
    let bDef (n : ℕ) (y : β) : M := if h : n < m then c (e ⟨n, h⟩) y else Classical.arbitrary M
    let _ : (constantsOn Const).Structure M :=
      constantsOn.structure (Sum.elim a (Function.uncurry bDef))
    have _ : M ⊨ (Δ : L[[Const]].Theory) := by
      rw [Theory.model_iff]; intro σ hσ
      rcases hΔ (Finset.mem_coe.mpr hσ) with (hTσ | hAltσ) | hIndσ
      · exact ((LHom.onTheory_model _ T).mpr hMod).realize_of_mem _ hTσ
      · let n := Classical.choose hAltσ
        have hn_le : n ≤ Δ_alt.sup id := Finset.le_sup (f := id) (Finset.mem_image.mpr
          ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hσ, hAltσ⟩,
            by simp only [hAltσ, dite_true]; rfl⟩)
        have hn_lt : n < m := (hn_le.trans (le_max_left _ _)).trans_lt (Nat.lt_succ_self _)
        rw [← Classical.choose_spec hAltσ, hreal_alt n]
        have hb_eq : (fun y ↦ (L.con (Sum.inr (n, y) : Const) : M)) = c (e ⟨n, hn_lt⟩) :=
          funext fun y ↦ by change bDef n y = _; simp [bDef, hn_lt]
        rw [show (fun x ↦ (L.con (Sum.inl x : Const) : M)) = a from rfl, hb_eq]
        exact ha_even ⟨n, hn_lt⟩
      · let p := Classical.choose hIndσ
        have hp_mem : p ∈ indList := List.mem_filterMap.mpr
          ⟨σ, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hσ, hIndσ⟩),
            by simp only [pickInd, hIndσ, dite_true]; rfl⟩
        have hfold : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0 := fun l ↦ by
          induction l with
          | nil => intro _ hx; exact (List.not_mem_nil hx).elim
          | cons y ys ih =>
            intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
            · exact le_max_left _ _
            · exact (ih x hx').trans (le_max_right _ _)
        have hp_max : maxIdxF p < m := ((hfold _ _ (List.mem_map.mpr ⟨p, hp_mem, rfl⟩)).trans
          (le_max_right _ _)).trans_lt (Nat.lt_succ_self _)
        have hf_lt (i : Fin p.1) : p.2.2.1.1 i < m :=
          ((Finset.le_sup (f := p.2.2.1.1) (Finset.mem_univ i)).trans (le_max_left _ _)).trans_lt
            hp_max
        have hg_lt (i : Fin p.1) : p.2.2.2.1 i < m :=
          ((Finset.le_sup (f := p.2.2.2.1) (Finset.mem_univ i)).trans (le_max_right _ _)).trans_lt
            hp_max
        let f' : Fin p.1 → Fin m := fun i ↦ ⟨p.2.2.1.1 i, hf_lt i⟩
        let g' : Fin p.1 → Fin m := fun i ↦ ⟨p.2.2.2.1 i, hg_lt i⟩
        have hhom := he_hom ⟨p.1, p.2.1⟩ (List.mem_map.mpr ⟨p, hp_mem, rfl⟩) f' g'
          (fun _ _ h ↦ p.2.2.1.2 h) (fun _ _ h ↦ p.2.2.2.2 h)
        rw [← Classical.choose_spec hIndσ]
        simp only [indiscSent, Sentence.Realize, Formula.Realize, BoundedFormula.realize_iff]
        change (M ⊨ evalAt p.2.1 p.2.2.1.1) ↔ (M ⊨ evalAt p.2.1 p.2.2.2.1)
        rw [realize_subst_con, realize_subst_con]
        have hfeq : (fun q : Fin p.1 × β ↦ (L.con (Sum.inr (p.2.2.1.1 q.1, q.2) : Const) : M)) =
            (fun q : Fin p.1 × β ↦ c (e (f' q.1)) q.2) := funext fun q ↦ by
          change bDef (p.2.2.1.1 q.1) q.2 = c (e (f' q.1)) q.2; simp [bDef, hf_lt q.1, f']
        have hgeq : (fun q : Fin p.1 × β ↦ (L.con (Sum.inr (p.2.2.2.1 q.1, q.2) : Const) : M)) =
            (fun q : Fin p.1 × β ↦ c (e (g' q.1)) q.2) := funext fun q ↦ by
          change bDef (p.2.2.2.1 q.1) q.2 = c (e (g' q.1)) q.2; simp [bDef, hg_lt q.1, g']
        rwa [hfeq, hgeq]
    exact Theory.Model.isSatisfiable (T := (Δ : L[[Const]].Theory)) M
  obtain ⟨N⟩ := hsat; let _ : L.Structure N := (L.lhomWithConstants Const).reduct N
  have hTN : (N : Type (max u v u₁ u₂)) ⊨ T := (LHom.onTheory_model _ T).mp
    (N.is_model.mono (Set.subset_union_left.trans Set.subset_union_left))
  have _ : (N : Type (max u v u₁ u₂)) ⊨ Set.range altSent :=
    N.is_model.mono (Set.subset_union_right.trans Set.subset_union_left)
  have _ : (N : Type (max u v u₁ u₂)) ⊨ Set.range indiscSent :=
    N.is_model.mono Set.subset_union_right
  refine ⟨N, inferInstance, inferInstance, hTN, fun n y ↦ (L.con (Sum.inr (n, y) : Const) : N),
    fun x ↦ (L.con (Sum.inl x : Const) : N), ?_, fun n ↦
      (hreal_alt n).mp (Theory.realize_sentence_of_mem (M := N) (Set.range altSent) ⟨n, rfl⟩)⟩
  intro k f g hf hg ψ; obtain ⟨ψ₀, hψ₀⟩ := formula_of_empty_constants_realize ψ; rw [hψ₀, hψ₀]
  have hmem := Theory.realize_sentence_of_mem (M := N) (Set.range indiscSent)
    ⟨⟨k, ψ₀, ⟨f, hf⟩, ⟨g, hg⟩⟩, rfl⟩
  simp only [indiscSent, Sentence.Realize, Formula.Realize, BoundedFormula.realize_iff] at hmem
  change (N ⊨ evalAt ψ₀ f) ↔ (N ⊨ evalAt ψ₀ g) at hmem
  exact (realize_subst_con ψ₀ _).symm.trans (hmem.trans (realize_subst_con ψ₀ _))

/-- **Shelah's Indiscernible Alternation Characterization of NIP**: for finite `α`, `φ(x; y)` is
NIP in `T` iff there is a uniform bound `N : ℕ` on the alternations of `φ(a; b_i)` along every
`∅`-order-indiscernible sequence `b : ℕ → β → M` in every nonempty model `M ⊨ T`. -/
theorem isNIPFormula_iff_bounded_indiscernibleAlternation [Finite α]
    (T : L.Theory) (φ : L.Formula (α ⊕ β)) :
    IsNIPFormula T φ ↔
      ∃ N : ℕ, ∀ (M : Type (max u v u₁ u₂)) [L.Structure M] [Nonempty M] [M ⊨ T]
        (b : ℕ → β → M), IsOrderIndiscernible (L := L) M ∅ b →
          ∀ a : α → M, ¬ HasAlternationAt M φ b a (N + 1) := by
  refine ⟨fun hnip ↦ ?_, fun ⟨N, hN⟩ hip ↦ ?_⟩
  · obtain ⟨N, hN⟩ := indiscernibleAlternationBound_of_isNIP hnip
    exact ⟨N, fun M _ _ _ b hb a ↦ hN M b hb a⟩
  · obtain ⟨M, hStr, hNe, hMod, b, a, hind, halt⟩ :=
      exists_alternating_indiscernible_of_hasIndependenceProperty hip
    let _ : L.Structure M := hStr; have _ : Nonempty M := hNe; have _ : M ⊨ T := hMod
    refine hN M b hind a ⟨fun r : Fin (N + 2) ↦ r.val, fun _ _ h ↦ h, fun r ↦ ?_⟩
    rw [halt, halt]; simp [Nat.even_add_one]

end IndiscernibleAlternation

/-! ### 5. Stability, o-Minimality, DLO, and the Rado Random Graph -/

section ExamplesAndSeparations
variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
/-- `φ(x; y)` has the `k`-order property in `M` (alias for `Formula.HasOrderPropertyAt`). -/
abbrev HasOrderPropertyAt (M : Type w) [L.Structure M] (φ : L.Formula (α ⊕ β)) (k : ℕ) : Prop :=
  φ.HasOrderPropertyAt M k

/-- Unfolding equivalence for `HasOrderPropertyAt`. -/
theorem hasOrderPropertyAt_iff {M : Type w} [L.Structure M]
    {φ : L.Formula (α ⊕ β)} {k : ℕ} : HasOrderPropertyAt M φ k ↔ ∃ (a : Fin k → α → M)
      (b : Fin k → β → M), ∀ i j : Fin k, φ.Realize (Sum.elim (a i) (b j)) ↔ i < j :=
  Formula.hasOrderPropertyAt_iff φ M

/-- `T` gives `φ` the infinite order property (alias for `Theory.HasOrderProperty`). -/
abbrev HasOrderProperty := @FirstOrder.Language.Theory.HasOrderProperty

/-- Compactness equivalence for `HasOrderProperty`. -/
theorem hasOrderProperty_iff {T : L.Theory} {φ : L.Formula (α ⊕ β)} :
    HasOrderProperty T φ ↔ ∀ k : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M)
      (_ : Nonempty M) (_ : M ⊨ T), HasOrderPropertyAt M φ k :=
  Theory.hasOrderProperty_iff_forall_nat

/-- `φ(x; y)` is stable in `T` if it lacks the order property (`Theory.IsStableFormula`). -/
abbrev IsStableFormula := @FirstOrder.Language.Theory.IsStableFormula

/-- Unfolding equivalence for `IsStableFormula`. -/
theorem isStableFormula_iff {T : L.Theory} {φ : L.Formula (α ⊕ β)} :
    IsStableFormula T φ ↔ ¬ HasOrderProperty T φ := Theory.isStableFormula_iff

/-- `T` is stable if every formula in finite tuples is stable (`Theory.IsStable`). -/
abbrev IsStableTheory := @FirstOrder.Language.Theory.IsStable

/-- Unfolding equivalence for `IsStableTheory`. -/
theorem isStableTheory_iff {T : L.Theory} :
    IsStableTheory T ↔ ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), IsStableFormula T φ :=
  Theory.isStable_iff

/-- Every stable first-order theory is NIP. -/
theorem isNIPTheory_of_isStable {T : L.Theory} (h : IsStableTheory T) : IsNIPTheory T :=
  Theory.IsStable.isNIP h

/-- `φ(x; y)` has uniform interval complexity in `M`
(alias for `Formula.HasUniformIntervalComplexityIn`). -/
abbrev HasUniformIntervalComplexity (M : Type w) [LinearOrder M] [L.Structure M]
    (φ : L.Formula (Fin 1 ⊕ β)) : Prop := (φ.relabel Sum.swap).HasUniformIntervalComplexityIn M

private lemma exists_finset_ordConnected_of_hasIntervalComplexityLe {M : Type w}
    [LinearOrder M] {D : Set M} {k : ℕ} (hD : D.HasIntervalComplexityLe k) :
    ∃ ℐ : Finset (Set M), ℐ.card ≤ 2 * k ∧ (∀ I ∈ ℐ, I.OrdConnected) ∧
      D = ⋃₀ (ℐ : Set (Set M)) := by
  classical
  rcases hD with ⟨P, ℐ₀, hP, hℐ₀, hI₀, rfl⟩
  have hPf : P.Finite := Set.finite_of_encard_le_coe hP
  have hℐf : ℐ₀.Finite := Set.finite_of_encard_le_coe hℐ₀
  have hPc : hPf.toFinset.card ≤ k := by exact_mod_cast hPf.encard_eq_coe_toFinset_card ▸ hP
  have hℐc : hℐf.toFinset.card ≤ k := by exact_mod_cast hℐf.encard_eq_coe_toFinset_card ▸ hℐ₀
  refine ⟨(hPf.toFinset.image fun p ↦ ({p} : Set M)) ∪ hℐf.toFinset,
    (Finset.card_union_le _ _).trans ((add_le_add Finset.card_image_le hℐc).trans (by omega)),
    fun I hI ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp hI with hIP | hIℐ
    · rcases Finset.mem_image.mp hIP with ⟨p, _, rfl⟩; exact Set.ordConnected_singleton
    · exact (hI₀ I (hℐf.mem_toFinset.mp hIℐ)).ordConnected
  · ext x; simp only [Set.mem_union, Set.mem_sUnion, Finset.mem_coe, Finset.mem_union,
      Finset.mem_image, Set.Finite.mem_toFinset]
    exact ⟨fun h ↦ h.elim (fun hxP ↦ ⟨{x}, Or.inl ⟨x, hxP, rfl⟩, Set.mem_singleton x⟩)
        (fun ⟨I, hI, hxI⟩ ↦ ⟨I, Or.inr hI, hxI⟩),
      fun ⟨I, hI, hxI⟩ ↦ hI.elim
        (fun ⟨p, hp, hEq⟩ ↦ Or.inl (Set.mem_singleton_iff.mp (hEq ▸ hxI) ▸ hp))
        (fun hI ↦ Or.inr ⟨I, hI, hxI⟩)⟩

private lemma not_alternating_of_union_ordConnected {M : Type w} [LinearOrder M] {D : Set M}
    {k : ℕ} {ℐ : Finset (Set M)} (hcard : ℐ.card ≤ k) (hord : ∀ I ∈ ℐ, I.OrdConnected)
    (hD : D = ⋃₀ (ℐ : Set (Set M))) {x : Fin (2 * k + 1) → M} (hx : StrictMono x)
    (hmem : ∀ r : Fin (2 * k + 1), x r ∈ D ↔ Even r.val) : False := by
  have heven_in : ∀ i : Fin (k + 1), ∃ I ∈ ℐ, x ⟨2 * i.val, by omega⟩ ∈ I := fun i ↦ by
    obtain ⟨I, hI, hxI⟩ :=
      Set.mem_sUnion.mp (hD ▸ (hmem ⟨2 * i.val, by omega⟩).mpr (even_two_mul _))
    exact ⟨I, Finset.mem_coe.mp hI, hxI⟩
  choose f hf_mem hf_in using heven_in
  obtain ⟨i, -, j, -, hij, hfeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [Finset.card_fin]; omega : ℐ.card < (Finset.univ : Finset (Fin (k + 1))).card)
    (fun i _ ↦ hf_mem i)
  wlog hlt_ij : i < j generalizing i j
  · exact this j i hij.symm hfeq.symm (lt_of_le_of_ne (not_lt.mp hlt_ij) hij.symm)
  have h1 : x ⟨2 * i.val, by omega⟩ ≤ x ⟨2 * i.val + 1, by omega⟩ :=
    (hx (show (⟨2 * i.val, by omega⟩ : Fin (2 * k + 1)) < ⟨2 * i.val + 1, by omega⟩ from
      Nat.lt_succ_self _)).le
  have h2 : x ⟨2 * i.val + 1, by omega⟩ ≤ x ⟨2 * j.val, by omega⟩ :=
    (hx (show (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k + 1)) < ⟨2 * j.val, by omega⟩ by
      change 2 * i.val + 1 < 2 * j.val; omega)).le
  exact (Nat.not_even_iff_odd.mpr ⟨i.val, rfl⟩) ((hmem ⟨2 * i.val + 1, by omega⟩).mp
    (hD ▸ Set.mem_sUnion.mpr ⟨f i, Finset.mem_coe.mpr (hf_mem i),
      (hord (f i) (hf_mem i)).out (hf_in i) (hfeq ▸ hf_in j) ⟨h1, h2⟩⟩))

private lemma exists_strictMono_even_of_hasShatteredFinsetOfCard {M : Type w} [LinearOrder M]
    [L.Structure M] {φ : L.Formula (Fin 1 ⊕ β)} {m : ℕ} (h : HasShatteredFinsetOfCard M φ m) :
    ∃ (emb : Fin m ↪o M) (d : β → M),
      ∀ r : Fin m, φ.Realize (Sum.elim ![emb r] d) ↔ Even r.val := by
  classical
  obtain ⟨S, hScard, hSshat⟩ := h
  let S₀ : Finset M := S.image (fun a : Fin 1 → M ↦ a 0)
  have hinj : Set.InjOn (fun a : Fin 1 → M ↦ a 0) (S : Set (Fin 1 → M)) := fun _ _ _ _ hEq ↦
    funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hEq
  let emb : Fin m ↪o M := S₀.orderEmbOfFin (by rw [Finset.card_image_of_injOn hinj, hScard])
  have hmem_S (r : Fin m) : (![emb r] : Fin 1 → M) ∈ S := by
    rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem S₀ _ r) with ⟨a, haS, ha0⟩
    rwa [show a = ![emb r] from funext fun i ↦ by rw [Subsingleton.elim i 0]; exact ha0] at haS
  let U := (Finset.univ.filter fun r : Fin m ↦ Even r.val).image fun r ↦ ![emb r]
  obtain ⟨d, hd⟩ := (formulaShatters_iff.mp hSshat) U fun a ha ↦ by
    rcases Finset.mem_image.mp ha with ⟨r, -, rfl⟩; exact hmem_S r
  refine ⟨emb, d, fun r ↦ (hd ![emb r] (hmem_S r)).trans ?_⟩
  simp only [U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨r', hr', hEq⟩ ↦ emb.injective (congrFun hEq 0) ▸ hr', fun hr ↦ ⟨r, hr, rfl⟩⟩

/-- A 1-variable formula whose fibers all have interval complexity `≤ k` has VC-dimension at most
`4 * k`. -/
theorem formulaVCDim_le_of_hasUniformIntervalComplexity {M : Type w} [LinearOrder M]
    [L.Structure M] {φ : L.Formula (Fin 1 ⊕ β)} {k : ℕ}
    (h : ∀ b : β → M, {x : M | φ.Realize (Sum.elim ![x] b)}.HasIntervalComplexityLe k) :
    formulaVCDim M φ ≤ ((4 * k : ℕ) : ℕ∞) := by
  rw [formulaVCDim_le_coe_iff]; intro hshat
  obtain ⟨emb, b, hb⟩ := exists_strictMono_even_of_hasShatteredFinsetOfCard hshat
  obtain ⟨ℐ, hℐcard, hℐord, hℐeq⟩ := exists_finset_ordConnected_of_hasIntervalComplexityLe (h b)
  exact not_alternating_of_union_ordConnected hℐcard hℐord hℐeq
    (fun _ _ hr ↦ emb.strictMono hr) fun r ↦ hb ⟨r.val, by omega⟩

/-- Every 1-variable formula with uniform interval complexity in a linear order is NIP. -/
theorem isNIPFormulaIn_of_hasUniformIntervalComplexity {M : Type w} [LinearOrder M]
    [L.Structure M] {φ : L.Formula (Fin 1 ⊕ β)}
    (h : HasUniformIntervalComplexity M φ) : IsNIPFormulaIn M φ := by
  obtain ⟨k, hk⟩ := Formula.hasUniformIntervalComplexityIn_iff.mp h
  have hk' (b : β → M) : {x : M | φ.Realize (Sum.elim ![x] b)}.HasIntervalComplexityLe k := by
    have hEq : {x : M | φ.Realize (Sum.elim ![x] b)} =
        {x : M | (φ.relabel Sum.swap).Realize (Sum.elim b ![x])} := by
      ext x; simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
      exact iff_of_eq (congrArg φ.Realize (funext fun z ↦ by rcases z with _ | _ <;> rfl))
    exact hEq ▸ hk b
  exact isNIPFormulaIn_iff_vcDim_lt_top.mpr
    ((formulaVCDim_le_of_hasUniformIntervalComplexity hk').trans_lt (ENat.natCast_lt_top (4 * k)))

/-- Every `L`-theory extending `L.linearOrderTheory` (with `[L.IsOrdered]`) whose linearly ordered
`OrderedStructure` models in the canonical universe are all o-minimal (`L.IsOMinimal`) makes every
1-variable formula `φ : L.Formula (Fin 1 ⊕ β)` NIP. -/
theorem isNIPFormula_of_isOMinimal [L.IsOrdered] {T : L.Theory}
    (hLO : ∀ (M : Type (max u v u₂)) [L.Structure M] [Nonempty M],
      M ⊨ T → M ⊨ L.linearOrderTheory)
    (hOM : ∀ (M : Type (max u v u₂)) [LinearOrder M] [L.Structure M] [L.OrderedStructure M]
      [Nonempty M], M ⊨ T → L.IsOMinimal M)
    (φ : L.Formula (Fin 1 ⊕ β)) : IsNIPFormula T φ := by
  classical
  intro hip
  let Const : Type u₂ := ULift.{u₂} ℕ ⊕ β
  let cTerm (n : ℕ) : L[[Const]].Term Empty := (L.con (Sum.inl (ULift.up n) : Const)).term
  let ltSent (n : ℕ) : L[[Const]].Sentence := ((L.lhomWithConstants Const).onFormula
    (Term.lt (L := L) (α := Fin 2) (n := 0) (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)))).subst
    ![cTerm n, cTerm (n + 1)]
  let altAtom (n : ℕ) : L[[Const]].Sentence := ((L.lhomWithConstants Const).onFormula φ).subst
    (fun z ↦ (L.con (Sum.elim (fun _ ↦ (Sum.inl (ULift.up n) : Const))
      (fun y ↦ (Sum.inr y : Const)) z)).term)
  let altSent (n : ℕ) : L[[Const]].Sentence := if Even n then altAtom n else ∼(altAtom n)
  let T_alt : L[[Const]].Theory :=
    (L.lhomWithConstants Const).onTheory T ∪ Set.range ltSent ∪ Set.range altSent
  have hreal_lt : ∀ {K : Type (max u v u₂)} [LinearOrder K] [L.Structure K] [L.OrderedStructure K]
      [L[[Const]].Structure K] [(L.lhomWithConstants Const).IsExpansionOn K] (n : ℕ),
      K ⊨ ltSent n ↔ (L.con (Sum.inl (ULift.up n) : Const) : K) <
        (L.con (Sum.inl (ULift.up (n + 1)) : Const) : K) := fun n ↦ by
    simp only [ltSent, Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst,
      LHom.onFormula, LHom.realize_onBoundedFormula, Term.realize_lt]; simp [cTerm]
  have hreal_alt : ∀ {K : Type (max u v u₂)} [L.Structure K] [L[[Const]].Structure K]
      [(L.lhomWithConstants Const).IsExpansionOn K] (n : ℕ),
      K ⊨ altSent n ↔ (φ.Realize (Sum.elim ![(L.con (Sum.inl (ULift.up n) : Const) : K)]
        (fun y ↦ (L.con (Sum.inr y : Const) : K))) ↔ Even n) := by
    intro K _ _ _ n
    have hatom : K ⊨ altAtom n ↔ φ.Realize (Sum.elim ![(L.con (Sum.inl (ULift.up n) : Const) : K)]
        (fun y ↦ (L.con (Sum.inr y : Const) : K))) :=
      (realize_subst_con φ _).trans (iff_of_eq (congrArg φ.Realize (funext fun z ↦
        Sum.casesOn z (fun i ↦ by rw [Subsingleton.elim i 0]; rfl) (fun _ ↦ rfl))))
    dsimp only [altSent]; by_cases hn : Even n <;> simp [hatom, hn]
  have hsat : T_alt.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro Δ hΔ
    let idxLt : Finset ℕ := (Δ.filter (· ∈ Set.range ltSent)).image fun σ ↦
      if h : σ ∈ Set.range ltSent then Classical.choose h else 0
    let idxAlt : Finset ℕ := (Δ.filter (· ∈ Set.range altSent)).image fun σ ↦
      if h : σ ∈ Set.range altSent then Classical.choose h else 0
    let m : ℕ := max (idxLt.sup id) (idxAlt.sup id) + 2
    obtain ⟨M, hStr, hNe, hMod, hshat⟩ := hip m
    let _ : L.Structure M := hStr; have _ : Nonempty M := hNe; have _ : M ⊨ T := hMod
    have _ : M ⊨ L.linearOrderTheory := hLO M hMod
    let _ : LinearOrder M := L.linearOrderOfModels M; have _ : L.OrderedStructure M := inferInstance
    obtain ⟨emb, d, hd_even⟩ := exists_strictMono_even_of_hasShatteredFinsetOfCard hshat
    let cVal (n : ULift.{u₂} ℕ) : M :=
      if h : n.down < m then emb ⟨n.down, h⟩ else Classical.arbitrary M
    let _ : (constantsOn Const).Structure M := constantsOn.structure (Sum.elim cVal d)
    have _ : M ⊨ (Δ : L[[Const]].Theory) := by
      rw [Theory.model_iff]; intro σ hσ
      rcases hΔ (Finset.mem_coe.mpr hσ) with (hTσ | hLtσ) | hAltσ
      · exact ((LHom.onTheory_model _ T).mpr hMod).realize_of_mem _ hTσ
      · let n := Classical.choose hLtσ
        have hn1 : n + 1 < m := Nat.succ_lt_succ (Nat.lt_succ_of_le
          ((Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨σ, Finset.mem_filter.mpr
            ⟨Finset.mem_coe.mp hσ, hLtσ⟩, by simp only [hLtσ, dite_true]; rfl⟩)).trans
            (le_max_left _ _)))
        rw [← Classical.choose_spec hLtσ, hreal_lt n]
        change cVal (ULift.up n) < cVal (ULift.up (n + 1))
        simp only [cVal, show n < m by omega, hn1,
          dite_true]; exact emb.strictMono (Nat.lt_succ_self n)
      · let n := Classical.choose hAltσ
        have hn_lt : n < m := ((Finset.le_sup (f := id) (Finset.mem_image.mpr
          ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hσ, hAltσ⟩,
            by simp only [hAltσ, dite_true]; rfl⟩)).trans (le_max_right _ _)).trans_lt
          (Nat.lt_add_of_pos_right (by decide))
        have hc : (L.con (Sum.inl (ULift.up n) : Const) : M) = emb ⟨n, hn_lt⟩ := by
          change cVal (ULift.up n) = _; simp [cVal, hn_lt]
        rw [← Classical.choose_spec hAltσ, hreal_alt n, hc]
        exact hd_even ⟨n, hn_lt⟩
    exact Theory.Model.isSatisfiable (T := (Δ : L[[Const]].Theory)) M
  obtain ⟨N⟩ := hsat; let _ : L.Structure N := (L.lhomWithConstants Const).reduct N
  have hTN : (N : Type (max u v u₂)) ⊨ T := (LHom.onTheory_model _ T).mp
    (N.is_model.mono (Set.subset_union_left.trans Set.subset_union_left))
  have _ : (N : Type (max u v u₂)) ⊨ L.linearOrderTheory := hLO N hTN
  let _ : LinearOrder N := L.linearOrderOfModels N; have _ : L.OrderedStructure N := inferInstance
  have _ : (N : Type (max u v u₂)) ⊨ Set.range ltSent :=
    N.is_model.mono (Set.subset_union_right.trans Set.subset_union_left)
  have _ : (N : Type (max u v u₂)) ⊨ Set.range altSent := N.is_model.mono Set.subset_union_right
  let cN (n : ℕ) : N := (L.con (Sum.inl (ULift.up n) : Const) : N)
  let dN (y : β) : N := (L.con (Sum.inr y : Const) : N)
  have hcN_mono : StrictMono cN := strictMono_nat_of_lt_succ fun n ↦
    (hreal_lt n).mp (Theory.realize_sentence_of_mem (M := N) (Set.range ltSent) ⟨n, rfl⟩)
  have haltN (n : ℕ) : φ.Realize (Sum.elim ![cN n] dN) ↔ Even n :=
    (hreal_alt n).mp (Theory.realize_sentence_of_mem (M := N) (Set.range altSent) ⟨n, rfl⟩)
  have hdef : (Set.univ : Set N).Definable₁ L {x : N | φ.Realize (Sum.elim ![x] dN)} := by
    have heq : {x : Fin 1 → N | x 0 ∈ {y : N | φ.Realize (Sum.elim ![y] dN)}} = φ.fiber N dN := by
      ext x; have hx : ![x 0] = x := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
      simp only [Set.mem_ofPred_eq, Formula.mem_fiber_iff, hx]
    simpa only [Set.Definable₁, heq] using φ.definable_fiber dN
  obtain ⟨k, hk⟩ := Set.exists_hasIntervalComplexityLe_iff_isFiniteUnionOfPointsAndIntervals.mpr
    ((hOM N hTN).isFiniteUnionOfPointsAndIntervals_of_definable₁ hdef)
  obtain ⟨ℐ, hℐcard, hℐord, hℐeq⟩ := exists_finset_ordConnected_of_hasIntervalComplexityLe hk
  exact not_alternating_of_union_ordConnected hℐcard hℐord hℐeq
    (fun _ _ hij ↦ hcN_mono hij) fun r ↦ haltN r.val

/-- Every strongly o-minimal `L`-theory extending `L.linearOrderTheory` makes every 1-variable
formula `φ : L.Formula (Fin 1 ⊕ β)` NIP. -/
theorem isNIPFormula_of_isStronglyOMinimal [L.IsOrdered] {T : L.Theory}
    (hLO : ∀ (M : Type (max u v u₂)) [L.Structure M] [Nonempty M],
      M ⊨ T → M ⊨ L.linearOrderTheory)
    (hOM : Theory.IsStronglyOMinimal.{u, v, u₂} T) (φ : L.Formula (Fin 1 ⊕ β)) :
    IsNIPFormula T φ :=
  isNIPFormula_of_isOMinimal hLO (fun M _ _ _ _ hM ↦ hOM M hM) φ

private lemma not_hasShatteredFinsetOfCard_two_of_order_atomic
    {M : Type w} [LinearOrder M] [Language.order.Structure M] [Language.order.OrderedStructure M]
    {m n : ℕ} (θ : Language.order.Formula (Fin m ⊕ Fin n)) (hθ : θ.IsAtomic) :
    ¬ HasShatteredFinsetOfCard M θ 2 := by
  classical
  have hvar (t : Language.order.Term ((Fin m ⊕ Fin n) ⊕ Fin 0)) :
      ∃ z : Fin m ⊕ Fin n, t = Term.var (Sum.inl z) := by
    cases t with
    | var x => exact Sum.casesOn x (fun z ↦ ⟨z, rfl⟩) (fun i ↦ Fin.elim0 i)
    | func f _ => exact f.elim
  have htwo (P : (Fin m → M) → (Fin n → M) → Prop)
      (hP : ∀ a₀ a₁, (∀ b, P a₀ b → P a₁ b) ∨ (∀ b, P a₁ b → P a₀ b) ∨
        (∀ b, ¬ (P a₀ b ∧ P a₁ b)))
      (hθP : ∀ a b, θ.Realize (Sum.elim a b) ↔ P a b) : ¬ HasShatteredFinsetOfCard M θ 2 := by
    rintro ⟨S, hScard, hSshat⟩; have hshat := formulaShatters_iff.mp hSshat
    obtain ⟨a₀, a₁, hne, rfl⟩ := Finset.card_eq_two.mp hScard
    have h0 : a₀ ∈ ({a₀, a₁} : Finset _) := Finset.mem_insert_self a₀ {a₁}
    have h1 : a₁ ∈ ({a₀, a₁} : Finset _) := Finset.mem_insert_of_mem (Finset.mem_singleton_self a₁)
    rcases hP a₀ a₁ with h01 | h10 | hdisj
    · obtain ⟨b, hb⟩ := hshat {a₀} (Finset.singleton_subset_iff.mpr h0)
      exact hne.symm (Finset.mem_singleton.mp ((hb a₁ h1).mp
        ((hθP a₁ b).mpr (h01 b ((hθP a₀ b).mp ((hb a₀ h0).mpr (Finset.mem_singleton_self a₀)))))))
    · obtain ⟨b, hb⟩ := hshat {a₁} (Finset.singleton_subset_iff.mpr h1)
      exact hne (Finset.mem_singleton.mp ((hb a₀ h0).mp
        ((hθP a₀ b).mpr (h10 b ((hθP a₁ b).mp ((hb a₁ h1).mpr (Finset.mem_singleton_self a₁)))))))
    · obtain ⟨b, hb⟩ := hshat {a₀, a₁} Finset.Subset.rfl
      exact hdisj b ⟨(hθP a₀ b).mp ((hb a₀ h0).mpr h0), (hθP a₁ b).mp ((hb a₁ h1).mpr h1)⟩
  have hrel (R : M → M → Prop)
      (hL : ∀ x y : M, (∀ z, R x z → R y z) ∨ (∀ z, R y z → R x z) ∨ (∀ z, ¬ (R x z ∧ R y z)))
      (hR : ∀ x y : M, (∀ z, R z x → R z y) ∨ (∀ z, R z y → R z x) ∨ (∀ z, ¬ (R z x ∧ R z y)))
      (z₁ z₂ : Fin m ⊕ Fin n)
      (hreal : ∀ a b, θ.Realize (Sum.elim a b) ↔ R (Sum.elim a b z₁) (Sum.elim a b z₂)) :
      ¬ HasShatteredFinsetOfCard M θ 2 := by
    rcases z₁ with i₁ | j₁ <;> rcases z₂ with i₂ | j₂
    · exact htwo (fun a _ ↦ R (a i₁) (a i₂)) (fun a₀ _ ↦ if h0 : R (a₀ i₁) (a₀ i₂) then
        Or.inr (Or.inl fun _ _ ↦ h0) else Or.inl fun _ h ↦ absurd h h0) hreal
    · exact htwo (fun a b ↦ R (a i₁) (b j₂)) (fun a₀ a₁ ↦ (hL (a₀ i₁) (a₁ i₁)).elim
        (fun h ↦ Or.inl fun b ↦ h (b j₂)) fun h ↦ h.elim (fun h ↦ Or.inr (Or.inl fun b ↦ h (b j₂)))
          fun h ↦ Or.inr (Or.inr fun b ↦ h (b j₂))) hreal
    · exact htwo (fun a b ↦ R (b j₁) (a i₂)) (fun a₀ a₁ ↦ (hR (a₀ i₂) (a₁ i₂)).elim
        (fun h ↦ Or.inl fun b ↦ h (b j₁)) fun h ↦ h.elim (fun h ↦ Or.inr (Or.inl fun b ↦ h (b j₁)))
          fun h ↦ Or.inr (Or.inr fun b ↦ h (b j₁))) hreal
    · exact htwo (fun _ b ↦ R (b j₁) (b j₂)) (fun _ _ ↦ Or.inl fun _ h ↦ h) hreal
  cases hθ with
  | equal t₁ t₂ =>
    obtain ⟨z₁, rfl⟩ := hvar t₁; obtain ⟨z₂, rfl⟩ := hvar t₂
    exact hrel (· = ·) (fun x y ↦ if h : x = y then Or.inl fun _ h' ↦ h ▸ h' else
      Or.inr (Or.inr fun _ ⟨h1, h2⟩ ↦ h (h1.trans h2.symm))) (fun x y ↦ if h : x = y then
        Or.inl fun _ h' ↦ h ▸ h' else Or.inr (Or.inr fun _ ⟨h1, h2⟩ ↦ h (h1.symm.trans h2)))
      z₁ z₂ fun a b ↦ by simp [Formula.Realize]
  | rel R ts =>
    cases R with
    | le =>
      obtain ⟨z₁, hz₁⟩ := hvar (ts 0); obtain ⟨z₂, hz₂⟩ := hvar (ts 1)
      refine hrel (· ≤ ·)
        (fun x y ↦ (le_total x y).elim (fun h ↦ Or.inr (Or.inl fun _ h' ↦ h.trans h'))
          (fun h ↦ Or.inl fun _ h' ↦ h.trans h'))
        (fun x y ↦ (le_total x y).elim (fun h ↦ Or.inl fun _ h' ↦ h'.trans h)
          (fun h ↦ Or.inr (Or.inl fun _ h' ↦ h'.trans h))) z₁ z₂ fun a b ↦ ?_
      have hts : (fun i : Fin 2 ↦ (ts i).realize (Sum.elim (Sum.elim a b) default)) =
          ![Sum.elim a b z₁, Sum.elim a b z₂] := by funext i; fin_cases i <;> simp [hz₁, hz₂]
      change Structure.RelMap (leSymb : Language.order.Relations 2)
        (fun i : Fin 2 ↦ (ts i).realize (Sum.elim (Sum.elim a b) default)) ↔ _
      rw [hts]; exact OrderedStructure.relMap_leSymb _

/-- Every atomic formula in `Language.order` has VC-dimension at most `1` in every model of
`Language.order.linearOrderTheory`. -/
theorem formulaVCDim_le_one_of_isAtomic_order {M : Type w} [LinearOrder M]
    [Language.order.Structure M] [Language.order.OrderedStructure M]
    {m n : ℕ} {θ : Language.order.Formula (Fin m ⊕ Fin n)} (hθ : θ.IsAtomic) :
    formulaVCDim M θ ≤ (1 : ℕ∞) :=
  formulaVCDim_le_coe_iff.mpr (not_hasShatteredFinsetOfCard_two_of_order_atomic θ hθ)

/-- **DLO is NIP**: `Language.order.dlo` is an NIP theory (via quantifier elimination, Boolean
combination closure, and VC-dimension `≤ 1` of atomic order formulas). -/
theorem isNIPTheory_dlo : IsNIPTheory Language.order.dlo := by
  classical
  intro m n φ
  obtain ⟨ψ, hψ_qf, hiff⟩ := dlo.hasQuantifierElimination.exists_isQF φ
  refine (isNIPFormula_congr fun M _ _ _ v ↦ BoundedFormula.realize_iff.mp
    (hiff (Theory.ModelType.of Language.order.dlo M) v default)).mpr (isNIP_booleanCombination
    (S := {θ : Language.order.Formula (Fin m ⊕ Fin n) | θ.IsAtomic}) (fun θ hθ hip ↦ ?_)
    (BooleanCombination.of_isQF hψ_qf))
  obtain ⟨M, hStr, hNe, hMod, hshat⟩ := hip 2
  let _ : Language.order.Structure M := hStr; have _ : Nonempty M := hNe
  have _ : M ⊨ Language.order.dlo := hMod; have _ : M ⊨ Language.order.linearOrderTheory :=
    inferInstance
  let _ : LinearOrder M := Language.order.linearOrderOfModels M
  have _ : Language.order.OrderedStructure M := inferInstance
  exact not_hasShatteredFinsetOfCard_two_of_order_atomic θ hθ hshat

/-- The binary graph adjacency formula `x ~ y` in `Language.graph`. -/
def graphAdjFormula : Language.graph.Formula (Unit ⊕ Unit) := Relations.boundedFormula₂ Language.adj
  (Term.var (Sum.inl (Sum.inl ()))) (Term.var (Sum.inl (Sum.inr ())))

/-- Definitional equality for `graphAdjFormula`. -/
theorem graphAdjFormula_def : graphAdjFormula = Relations.boundedFormula₂ Language.adj
    (Term.var (Sum.inl (Sum.inl ()))) (Term.var (Sum.inl (Sum.inr ()))) := by rfl

/-- Realization of `graphAdjFormula` in any simple graph structure. -/
theorem realize_graphAdjFormula {V : Type w} (G : SimpleGraph V) (a b : Unit → V) :
    @Formula.Realize Language.graph V G.structure (Unit ⊕ Unit) graphAdjFormula (Sum.elim a b) ↔
      G.Adj (a ()) (b ()) := by let _ : Language.graph.Structure V := G.structure; rfl

/-- For every `d : ℕ`, the adjacency formula shatters a `d`-element set in the Rado graph. -/
theorem hasShatteredFinsetOfCard_radoGraph_adj (d : ℕ) :
    @HasShatteredFinsetOfCard Language.graph Unit Unit ℕ TauCeti.radoGraph.structure
      graphAdjFormula d := by
  let _ : Language.graph.Structure ℕ := TauCeti.radoGraph.structure
  let emb : ℕ ↪ Unit → ℕ := ⟨fun i _ ↦ i, fun _ _ h ↦ congrFun h ()⟩
  refine ⟨(Finset.range d).map emb, by simp, formulaShatters_iff.mpr fun U _ ↦ ?_⟩
  obtain ⟨x, -, hx⟩ := TauCeti.hasExtensionProperty_radoGraph.exists_adj_iff
    (fun i : Fin d ↦ (i : ℕ)) (fun i ↦ (fun _ : Unit ↦ (i : ℕ)) ∈ U)
    (fun _ _ h ↦ by cases Fin.ext h; rfl)
  refine ⟨fun _ ↦ x, fun a ha ↦ ?_⟩; rcases Finset.mem_map.mp ha with ⟨i, hi, rfl⟩
  rw [realize_graphAdjFormula TauCeti.radoGraph (emb i) (fun _ ↦ x), TauCeti.radoGraph.adj_comm]
  exact hx ⟨i, Finset.mem_range.mp hi⟩

/-- **The Rado Graph Has IP**: the adjacency formula has IP in `TauCeti.radoGraph`. -/
theorem hasIndependencePropertyIn_radoGraph_adj :
    @HasIndependencePropertyIn Language.graph Unit Unit ℕ TauCeti.radoGraph.structure
      graphAdjFormula := hasShatteredFinsetOfCard_radoGraph_adj

/-- The adjacency formula is not NIP in the Rado random graph. -/
theorem not_isNIPFormulaIn_radoGraph_adj :
    ¬ @IsNIPFormulaIn Language.graph Unit Unit ℕ TauCeti.radoGraph.structure graphAdjFormula := by
  let _ : Language.graph.Structure ℕ := TauCeti.radoGraph.structure
  exact Formula.isNIPIn_iff_not_hasIPIn.not.mpr
    (not_not.mpr hasIndependencePropertyIn_radoGraph_adj)

private lemma not_isNIPTheory_of_radoGraph_model {T : Language.graph.Theory}
    (hMod : @Theory.Model Language.graph ℕ TauCeti.radoGraph.structure T) : ¬ IsNIPTheory T := by
  classical
  intro hnip; let _ : Language.graph.Structure ℕ := TauCeti.radoGraph.structure; have _ : ℕ ⊨ T :=
    hMod
  let φ : Language.graph.Formula (Fin 1 ⊕ Fin 1) :=
    graphAdjFormula.relabel (Sum.map (fun _ ↦ (0 : Fin 1)) (fun _ ↦ (0 : Fin 1)))
  refine hnip 1 1 φ (Theory.HasIP.of_model (M := ℕ) fun d ↦ ?_)
  obtain ⟨S, hScard, hSshat⟩ := hasShatteredFinsetOfCard_radoGraph_adj d
  let lift : (Unit → ℕ) ↪ (Fin 1 → ℕ) :=
    ⟨fun a _ ↦ a (), fun _ _ h ↦ funext fun u ↦ by cases u; exact congrFun h 0⟩
  refine ⟨S.map lift, by simp [hScard], formulaShatters_iff.mpr fun U _ ↦ ?_⟩
  obtain ⟨b, hb⟩ := (formulaShatters_iff.mp hSshat) (S.filter fun a ↦ lift a ∈ U)
    (Finset.filter_subset _ _)
  refine ⟨lift b, fun a ha ↦ ?_⟩; rcases Finset.mem_map.mp ha with ⟨a₀, ha₀S, rfl⟩
  have hreal : φ.Realize (Sum.elim (lift a₀) (lift b)) ↔
    graphAdjFormula.Realize (Sum.elim a₀ b) := by
    simp only [φ, Formula.realize_relabel]
    exact iff_of_eq (congrArg graphAdjFormula.Realize
      (funext fun z ↦ by rcases z with u | u <;> cases u <;> rfl))
  rw [hreal, hb a₀ ha₀S]; simp [ha₀S]

/-- The complete theory of the Rado random graph is not NIP. -/
theorem not_isNIPTheory_radoGraph :
    ¬ IsNIPTheory (@Language.completeTheory Language.graph ℕ TauCeti.radoGraph.structure) := by
  let _ : Language.graph.Structure ℕ := TauCeti.radoGraph.structure
  exact not_isNIPTheory_of_radoGraph_model ⟨fun _ h ↦ h⟩

/-- The theory `Language.Theory.simpleGraph` of simple graphs is not NIP. -/
theorem not_isNIPTheory_simpleGraph : ¬ IsNIPTheory Language.Theory.simpleGraph :=
  not_isNIPTheory_of_radoGraph_model (Language.simpleGraph_model TauCeti.radoGraph)

/-! ### 6. Non-Degenerate Positive Witnesses -/

private lemma realize_eq_of_eqPattern_empty {M : Type w} [Language.empty.Structure M]
    {γ : Type*} [Finite γ] (φ : Language.empty.Formula γ) {u v : γ → M}
    (hpat : ∀ z₁ z₂ : γ, u z₁ = u z₂ ↔ v z₁ = v z₂) : φ.Realize u ↔ φ.Realize v := by
  classical
  let _ : Fintype γ := Fintype.ofFinite γ
  let S : Finset M := Finset.univ.image u; let T : Finset M := Finset.univ.image v
  let U : Finset M := S ∪ T
  let g (x : ↥S) : γ := Classical.choose (Finset.mem_image.mp x.2)
  have hg (x : ↥S) : u (g x) = x.1 := (Classical.choose_spec (Finset.mem_image.mp x.2)).2
  let f : ↥S → ↥T := fun x ↦ ⟨v (g x), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun x₁ x₂ hEq ↦ Subtype.ext ((hg x₁).symm.trans (((hpat _ _).mpr
      (Subtype.ext_iff.mp hEq)).trans (hg x₂))),
     fun y ↦ let ⟨z, _, hz⟩ := Finset.mem_image.mp y.2
       ⟨⟨u z, Finset.mem_image_of_mem _ (Finset.mem_univ z)⟩,
        Subtype.ext (((hpat _ z).mp (hg _)).trans hz)⟩⟩
  let e₁ : ↥S ≃ ↥T := _root_.Equiv.ofBijective f hf_bij
  have he₁ (z : γ) : (e₁ ⟨u z, Finset.mem_image_of_mem _ (Finset.mem_univ z)⟩).1 = v z :=
    (hpat _ z).mp (hg _)
  have hScard : S.card = T.card := by
    rw [← Fintype.card_coe S, ← Fintype.card_coe T]; exact Fintype.card_congr e₁
  have hdiff : (U \ S).card = (U \ T).card := Nat.add_right_cancel (by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_union_left (s₁ := S) (s₂ := T)),
      ← Finset.card_sdiff_add_card_eq_card (Finset.subset_union_right (s₁ := S) (s₂ := T)), hScard])
  let e₂ : ↥(U \ S) ≃ ↥(U \ T) := Fintype.equivOfCardEq (by simpa using hdiff)
  let toFun (x : M) : M := if hxS : x ∈ S then (e₁ ⟨x, hxS⟩).1
    else if hxU : x ∈ U then (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxS⟩⟩).1 else x
  let invFun (y : M) : M := if hyT : y ∈ T then (e₁.symm ⟨y, hyT⟩).1
    else if hyU : y ∈ U then (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyU, hyT⟩⟩).1 else y
  let e₀ : M ≃ M := ⟨toFun, invFun, fun x ↦ by
    by_cases hxS : x ∈ S
    · simp only [toFun, invFun, hxS, (e₁ ⟨x, hxS⟩).2, ↓reduceDIte]
      exact congrArg Subtype.val (e₁.symm_apply_apply ⟨x, hxS⟩)
    · by_cases hxU : x ∈ U
      · have hm := Finset.mem_sdiff.mp (e₂ ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxS⟩⟩).2
        simp only [toFun, invFun, hxS, hxU, hm.1, hm.2, ↓reduceDIte]
        exact congrArg Subtype.val (e₂.symm_apply_apply ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxS⟩⟩)
      · simp [toFun, invFun, hxS, hxU, show x ∉ T from fun h ↦ hxU (Finset.subset_union_right h)],
    fun y ↦ by
    by_cases hyT : y ∈ T
    · simp only [toFun, invFun, hyT, (e₁.symm ⟨y, hyT⟩).2, ↓reduceDIte]
      exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hyT⟩)
    · by_cases hyU : y ∈ U
      · have hm := Finset.mem_sdiff.mp (e₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨hyU, hyT⟩⟩).2
        simp only [toFun, invFun, hyT, hyU, hm.1, hm.2, ↓reduceDIte]
        exact congrArg Subtype.val (e₂.apply_symm_apply ⟨y, Finset.mem_sdiff.mpr ⟨hyU, hyT⟩⟩)
      · simp [toFun, invFun, hyT, hyU, show y ∉ S from fun h ↦ hyU (Finset.subset_union_left h)]⟩
  let σ : M ≃[Language.empty] M := ⟨e₀, fun f ↦ Empty.elim f, fun r ↦ Empty.elim r⟩
  have hcomp : v = σ ∘ u := funext fun z ↦ by
    have hzS : u z ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ z)
    change v z = toFun (u z); simp only [toFun, hzS, ↓reduceDIte]; exact (he₁ z).symm
  rw [hcomp]; exact (StrongHomClass.realize_formula (φ := φ) σ).symm

private lemma not_hasOrderPropertyAt_empty (m n : ℕ) :
    ∃ K : ℕ, ∀ (M : Type w) [Language.empty.Structure M]
      (φ : Language.empty.Formula (Fin m ⊕ Fin n)), ¬ HasOrderPropertyAt M φ K := by
  classical
  let Color := (Fin m → Fin m → Bool) × (Fin n → Fin n → Bool) ×
    (Fin m → Fin n → Bool) × (Fin m → Fin n → Bool)
  obtain ⟨K, hK⟩ := Finset.exists_isHypergraphRamsey 2 (fun _ : Color ↦ 4)
  refine ⟨K, fun M _ φ ⟨a, b, hab⟩ ↦ ?_⟩
  let c : {e : Finset (Fin K) // e.card = 2} → Color := fun e ↦
    let s := e.1.orderEmbOfFin e.2; let i := s 0; let j := s 1
    (fun p₁ p₂ ↦ decide (a i p₁ = a i p₂), fun q₁ q₂ ↦ decide (b i q₁ = b i q₂),
     fun p q ↦ decide (a i p = b j q), fun p q ↦ decide (a j p = b i q))
  obtain ⟨col0, H, hHcard, hHmono⟩ := Finset.isHypergraphRamsey_iff.mp hK c
  let idx : Fin 4 ↪o Fin K := H.orderEmbOfFin hHcard
  have hc_lt {r s : Fin 4} (hrs : r < s) :
      (fun p₁ p₂ ↦ decide (a (idx r) p₁ = a (idx r) p₂),
       fun q₁ q₂ ↦ decide (b (idx r) q₁ = b (idx r) q₂),
       fun p q ↦ decide (a (idx r) p = b (idx s) q),
       fun p q ↦ decide (a (idx s) p = b (idx r) q)) = col0 := by
    have hcard : ({idx r, idx s} : Finset (Fin K)).card = 2 :=
      Finset.card_pair (idx.strictMono hrs).ne
    have hp := (Finset.isUniformMono_iff.mp hHmono) {idx r, idx s} hcard fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.orderEmbOfFin_mem H hHcard r
      · rw [Finset.mem_singleton.mp hx']; exact Finset.orderEmbOfFin_mem H hHcard s
    have ho : ({idx r, idx s} : Finset (Fin K)).orderEmbOfFin hcard =
        OrderEmbedding.ofStrictMono ![idx r, idx s] fun u v huv ↦ by
          fin_cases u <;> fin_cases v <;>
            first | exact absurd huv (by decide) | exact idx.strictMono hrs :=
      (Finset.orderEmbOfFin_unique' hcard fun i ↦ by
        fin_cases i
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)).symm
    dsimp only [c] at hp
    rwa [show (({idx r, idx s} : Finset (Fin K)).orderEmbOfFin hcard) 0 =
      idx r from by rw [ho]; rfl,
      show (({idx r, idx s} : Finset (Fin K)).orderEmbOfFin hcard) 1 = idx s from by
        rw [ho]; rfl] at hp
  have eq_lt {r s r' s' : Fin 4} (hrs : r < s) (hrs' : r' < s') p q :
      a (idx r) p = b (idx s) q ↔ a (idx r') p = b (idx s') q := by
    simpa [decide_eq_decide] using congrArg (fun x : Color ↦ x.2.2.1 p q)
      ((hc_lt hrs).trans (hc_lt hrs').symm)
  have eq_gt {r s r' s' : Fin 4} (hrs : r < s) (hrs' : r' < s') p q :
      a (idx s) p = b (idx r) q ↔ a (idx s') p = b (idx r') q := by
    simpa [decide_eq_decide] using congrArg (fun x : Color ↦ x.2.2.2 p q)
      ((hc_lt hrs).trans (hc_lt hrs').symm)
  have h12 := hc_lt (by decide : (1 : Fin 4) < 2); have h23 := hc_lt (by decide : (2 : Fin 4) < 3)
  have hpat : ∀ z₁ z₂ : Fin m ⊕ Fin n,
      Sum.elim (a (idx 1)) (b (idx 2)) z₁ = Sum.elim (a (idx 1)) (b (idx 2)) z₂ ↔
      Sum.elim (a (idx 2)) (b (idx 1)) z₁ = Sum.elim (a (idx 2)) (b (idx 1)) z₂ := by
    have hcross (p : Fin m) (q : Fin n) : a (idx 1) p = b (idx 2) q ↔ a (idx 2) p = b (idx 1) q :=
      ⟨fun h ↦ ((eq_lt (by decide) (by decide : (2 : Fin 4) < 3) p q).mp h).trans
        (((eq_lt (by decide) (by decide : (1 : Fin 4) < 3) p q).mp h).symm.trans (h.trans
          (((eq_lt (by decide) (by decide : (0 : Fin 4) < 2) p q).mp h).symm.trans
            ((eq_lt (by decide) (by decide : (0 : Fin 4) < 1) p q).mp h)))),
       fun h ↦ ((eq_gt (by decide) (by decide : (0 : Fin 4) < 1) p q).mp h).trans
        (((eq_gt (by decide) (by decide : (0 : Fin 4) < 2) p q).mp h).symm.trans (h.trans
          (((eq_gt (by decide) (by decide : (1 : Fin 4) < 3) p q).mp h).symm.trans
            ((eq_gt (by decide) (by decide : (2 : Fin 4) < 3) p q).mp h))))⟩
    rintro (p₁ | q₁) (p₂ | q₂)
    · simpa [decide_eq_decide] using congrArg (fun x : Color ↦ x.1 p₁ p₂) (h12.trans h23.symm)
    · exact hcross p₁ q₂
    · exact eq_comm.trans ((hcross p₂ q₁).trans eq_comm)
    · simpa [decide_eq_decide] using congrArg (fun x : Color ↦ x.2.1 q₁ q₂) (h23.trans h12.symm)
  exact ((hab (idx 2) (idx 1)).not.mpr (idx.strictMono (by decide : (1 : Fin 4) < 2)).not_gt)
    ((realize_eq_of_eqPattern_empty φ hpat).mp
      ((hab (idx 1) (idx 2)).mpr (idx.strictMono (by decide : (1 : Fin 4) < 2))))

/-- Every theory in `Language.empty` is stable. -/
theorem isStableTheory_empty (T : Language.empty.Theory) : IsStableTheory T := by
  rw [isStableTheory_iff]; intro m n φ hop
  obtain ⟨K, hK⟩ := not_hasOrderPropertyAt_empty m n
  obtain ⟨M, hStr, _, _, hOP⟩ := (hasOrderProperty_iff.mp hop) K
  let _ : Language.empty.Structure M := hStr; exact hK M φ hOP

/-- Positive infinite complete witness for `IsStableTheory`: `Language.empty.completeTheory ℤ`. -/
theorem isStableTheory_completeTheory_empty_int :
    @IsStableTheory Language.empty
      (@Language.completeTheory Language.empty ℤ (@Language.emptyStructure ℤ)) :=
  isStableTheory_empty _

/-- Positive infinite complete witness for `IsNIPTheory` via stability. -/
theorem isNIPTheory_completeTheory_empty_int :
    @IsNIPTheory Language.empty
      (@Language.completeTheory Language.empty ℤ (@Language.emptyStructure ℤ)) :=
  isNIPTheory_of_isStable isStableTheory_completeTheory_empty_int

/-- Positive `[Nontrivial]` witness for `IsOrderIndiscernible` on `ℤ` in `Language.empty`. -/
theorem exists_nontrivial_isOrderIndiscernible :
    ∃ (L : Language.{0, 0}) (_ : L.Structure ℤ) (a : ℕ → Unit → ℤ),
      Nontrivial ℤ ∧ Function.Injective a ∧ @IsOrderIndiscernible L Unit ℤ _ ∅ ℕ _ a := by
  let _ : Language.empty.Structure ℤ := Language.emptyStructure
  exact ⟨Language.empty, Language.emptyStructure, fun n _ ↦ (n : ℤ), inferInstance,
    fun _ _ h ↦ Nat.cast_injective (congrFun h ()), isIndiscernibleSeq_empty_int_natCast⟩

/-- Positive witness for `HasAlternationAt` of arbitrary length `k` on `TauCeti.radoGraph`. -/
theorem exists_hasAlternationAt_radoGraph (k : ℕ) :
    ∃ a : Unit → ℕ,
      @HasAlternationAt Language.graph Unit Unit ℕ TauCeti.radoGraph.structure
        graphAdjFormula ℕ _ (fun n _ ↦ n) a k := by
  let _ : Language.graph.Structure ℕ := TauCeti.radoGraph.structure
  obtain ⟨x, -, hx⟩ := TauCeti.hasExtensionProperty_radoGraph.exists_adj_iff
    (fun i : Fin (k + 1) ↦ (i : ℕ)) (fun i ↦ Even i.val) (fun _ _ h ↦ by cases Fin.ext h; rfl)
  refine ⟨fun _ ↦ x, fun r ↦ r.val, fun _ _ h ↦ h, fun r ↦ ?_⟩
  rw [realize_graphAdjFormula TauCeti.radoGraph, realize_graphAdjFormula TauCeti.radoGraph]
  dsimp only; rw [hx r.castSucc, hx r.succ]; simp [Nat.even_add_one]

/-- Positive witness for `HasOrderPropertyAt` on `(ℚ, ≤)` for every finite length `k`. -/
theorem hasOrderPropertyAt_rat_leFormula (k : ℕ) :
    @HasOrderPropertyAt Language.order Unit Unit ℚ (Language.orderStructure ℚ) leFormula k := by
  let _ := Language.orderStructure ℚ; have _ := Language.orderedStructure_orderStructure ℚ
  refine ⟨fun i _ ↦ (i.val : ℚ), fun j _ ↦ (j.val : ℚ) - 1 / 2, fun i j ↦ ?_⟩
  have hreal : leFormula.Realize (Sum.elim (fun _ : Unit ↦ (i.val : ℚ))
      (fun _ : Unit ↦ (j.val : ℚ) - 1 / 2)) ↔ (i.val : ℚ) ≤ (j.val : ℚ) - 1 / 2 :=
    OrderedStructure.relMap_leSymb _
  rw [hreal]; refine ⟨fun h ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hge; have hji : (j.val : ℚ) ≤ (i.val : ℚ) := Nat.cast_le.mpr (not_lt.mp hge)
    linarith
  · have hij : (i.val : ℚ) + 1 ≤ (j.val : ℚ) := by exact_mod_cast (show i.val + 1 ≤ j.val from hlt)
    linarith

/-- Positive witness for `HasOrderProperty` on `Language.order.dlo` via `leFormula`. -/
theorem hasOrderProperty_dlo_leFormula : HasOrderProperty Language.order.dlo leFormula := by
  let _ := Language.orderStructure ℚ; have _ := Rat.model_dlo_order
  rw [hasOrderProperty_iff]
  exact fun k ↦ ⟨ℚ, Language.orderStructure ℚ, inferInstance, Rat.model_dlo_order,
    hasOrderPropertyAt_rat_leFormula k⟩

/-- Positive witness for `HasUniformIntervalComplexity` on `(ℚ, ≤)` via `leFormula`. -/
theorem hasUniformIntervalComplexity_rat_leFormula :
    let _ := Language.orderStructure ℚ
    HasUniformIntervalComplexity ℚ
      (leFormula.relabel (Sum.map (fun _ : Unit ↦ (0 : Fin 1)) id)) := by
  let _ := Language.orderStructure ℚ; have _ := Language.orderedStructure_orderStructure ℚ
  refine ⟨1, fun b ↦ ⟨{b ()}, {Set.Iio (b ())}, by simp, by simp,
    fun _ h ↦ h.symm ▸ .Iio (b ()), Set.ext fun y ↦ ?_⟩⟩
  have hreal : ((leFormula.relabel (Sum.map (fun _ : Unit ↦ (0 : Fin 1)) id)).relabel
      Sum.swap).Realize (Sum.elim b ![y]) ↔ y ≤ b () := by
    simp only [Formula.realize_relabel]; exact OrderedStructure.relMap_leSymb _
  simp only [Set.mem_ofPred_eq, hreal, Set.mem_union, Set.mem_singleton_iff, Set.mem_sUnion,
    Set.mem_Iio, exists_eq_left, le_iff_eq_or_lt]

/-- Witness for `FirstOrder.Language.IsOMinimal` on `(ℚ, Language.order)`. -/
theorem exists_nontrivial_isOMinimal_rat_order :
    ∃ (L : Language.{0, 0}) (_ : L.IsOrdered) (M : Type) (_ : LinearOrder M)
      (_ : L.Structure M) (_ : L.OrderedStructure M), Nontrivial M ∧ L.IsOMinimal M :=
  ⟨Language.order, inferInstance, ℚ, inferInstance, Language.orderStructure ℚ,
    Language.orderedStructure_orderStructure ℚ, inferInstance, isOMinimal_rat_order⟩

end ExamplesAndSeparations
end ModelTheory.TypesNIPSimple
