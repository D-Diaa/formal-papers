module

public import PaperLib.ModelTheory.Classification.Basic
public import PaperLib.ModelTheory.Classification.Stability
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.BitIndices
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Shattering, VC-Dimension, NIP Formulas, and Keisler Measures

Shelah's combinatorial and measure-theoretic local `NIP` theory for partitioned formulas
`φ : L.Formula (α ⊕ β)`: formula shattering, definable trace families, local/theory-level `IP` and
`NIP`, Keisler measures on `L.DefinableSet A α`, the Sauer–Shelah trace bound, Assouad's dual
shatter bound, stability inclusion, Boolean closure, Shelah's indiscernible alternation bound,
Keisler measure convergence, and `[Nontrivial]` separation witnesses on `(ℤ, ≤)` and `(ℕ, bit)`.

## Main declarations

* `FirstOrder.Language.Formula.Shatters`, `FirstOrder.Language.Formula.traceFamily`,
  `FirstOrder.Language.Formula.HasShatteredSetOfCard`, `FirstOrder.Language.Formula.HasIPIn`,
  `FirstOrder.Language.Formula.IsNIPIn`: formula shattering, traces, local `IP`, and local `NIP`.
* `FirstOrder.Language.Theory.HasIP`, `FirstOrder.Language.Theory.IsNIPFormula`,
  `FirstOrder.Language.Theory.IsNIP`: theory-level `IP` and `NIP`.
* `FirstOrder.Language.KeislerMeasure`, `FirstOrder.Language.KeislerMeasure.dirac`: finitely
  additive `[0, 1]`-valued Keisler probability measures and Dirac point masses.
* `FirstOrder.Language.Formula.ncard_traceFamily_le_sum_choose`,
  `FirstOrder.Language.Formula.not_hasShatteredSetOfCard_opp_two_pow`,
  `FirstOrder.Language.Theory.IsStable.isNIP`, `FirstOrder.Language.Formula.IsNIPIn.inf`,
  `FirstOrder.Language.Theory.IsNIPFormula.inf`: Sauer–Shelah, dual VC, stability, Boolean closure.
* `FirstOrder.Language.KeislerMeasure.sum_abs_sub_le_of_alternation_bound`,
  `FirstOrder.Language.Formula.not_forall_alternating_of_not_hasShatteredSetOfCard`,
  `FirstOrder.Language.KeislerMeasure.bounded_variation_and_tendsto_fiber_of_isNIPIn`: total
  variation, Shelah's alternation bound, and convergence of global Keisler measures.
* `FirstOrder.Language.bitLanguage`, `FirstOrder.Language.bitFormula`: binary bit-membership `IP`.
-/

@[expose] public section

universe u v u₁ u₂ u₃ w

namespace FirstOrder.Language

open FirstOrder

/-! ### 1. Formula Shattering, Trace Families, IP/NIP, and Keisler Measures -/

namespace Formula
section Shattering
variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
variable (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]
/-- `φ(x; y)` shatters `S ⊆ M^α` in `M` when every `U ⊆ S` equals `S ∩ φ.fiber M b` for some `b`. -/
def Shatters (S : Set (α → M)) : Prop := ∀ U ⊆ S, ∃ b : β → M, S ∩ φ.fiber M b = U

/-- Definitional equality for `Formula.Shatters`. -/
theorem shatters_def (S : Set (α → M)) :
    φ.Shatters M S = ∀ U ⊆ S, ∃ b : β → M, S ∩ φ.fiber M b = U := rfl

/-- The family `{S ∩ φ.fiber M b | b : β → M}` of definable traces cut out on `S ⊆ M^α` in `M`. -/
def traceFamily (S : Set (α → M)) : Set (Set (α → M)) := {T | ∃ b : β → M, T = S ∩ φ.fiber M b}

/-- Definitional equality for `Formula.traceFamily`. -/
theorem traceFamily_def (S : Set (α → M)) :
    φ.traceFamily M S = {T | ∃ b : β → M, T = S ∩ φ.fiber M b} := rfl

/-- `φ(x; y)` shatters a `d`-set in `M` when it shatters some `S : Finset (α → M)` of card `d`. -/
def HasShatteredSetOfCard (d : ℕ) : Prop :=
  ∃ S : Finset (α → M), S.card = d ∧ φ.Shatters M (S : Set (α → M))

/-- Definitional equality for `Formula.HasShatteredSetOfCard`. -/
theorem hasShatteredSetOfCard_def (d : ℕ) : φ.HasShatteredSetOfCard M d =
    ∃ S : Finset (α → M), S.card = d ∧ φ.Shatters M (S : Set (α → M)) := rfl

/-- `φ(x; y)` has the independence property (`IP`) in `M` if it shatters a `d`-set for all `d`. -/
def HasIPIn : Prop := ∀ d : ℕ, φ.HasShatteredSetOfCard M d

/-- Definitional equality for `Formula.HasIPIn`. -/
theorem hasIPIn_def : φ.HasIPIn M = ∀ d : ℕ, φ.HasShatteredSetOfCard M d := rfl

/-- `φ(x; y)` is `NIP` (dependent) in `M` if it fails to shatter a `d`-set for some `d : ℕ`. -/
def IsNIPIn : Prop := ∃ d : ℕ, ¬ φ.HasShatteredSetOfCard M d

/-- Definitional equality for `Formula.IsNIPIn`. -/
theorem isNIPIn_def : φ.IsNIPIn M = ∃ d : ℕ, ¬ φ.HasShatteredSetOfCard M d := rfl
variable {φ M}
/-- Unfolding equivalence for `Formula.Shatters`. -/
@[simp, grind =] theorem shatters_iff {S : Set (α → M)} :
    φ.Shatters M S ↔ ∀ U ⊆ S, ∃ b : β → M, S ∩ φ.fiber M b = U := Iff.rfl

/-- Downward monotonicity of `Formula.Shatters` under subset inclusion `S₁ ⊆ S₂`. -/
theorem Shatters.mono {S₁ S₂ : Set (α → M)} (hS : S₁ ⊆ S₂) (h : φ.Shatters M S₂) :
    φ.Shatters M S₁ := fun U hU ↦ let ⟨b, hb⟩ := h U (hU.trans hS)
  ⟨b, Set.ext fun _ ↦ ⟨fun ⟨hx₁, hxf⟩ ↦ hb ▸ ⟨hS hx₁, hxf⟩, fun hxU ↦ ⟨hU hxU, (hb.symm ▸ hxU).2⟩⟩⟩

/-- Membership characterization for `Formula.traceFamily`. -/
@[simp, grind =] theorem mem_traceFamily_iff {S T : Set (α → M)} :
    T ∈ φ.traceFamily M S ↔ ∃ b : β → M, T = S ∩ φ.fiber M b := Iff.rfl

private lemma traceFamily_subset_powerset (S : Set (α → M)) : φ.traceFamily M S ⊆ 𝒫 S := by
  rintro _ ⟨_, rfl⟩; exact Set.inter_subset_left

private lemma shatters_iff_traceFamily_eq_powerset {S : Set (α → M)} :
    φ.Shatters M S ↔ φ.traceFamily M S = 𝒫 S :=
  ⟨fun h ↦ Set.Subset.antisymm (traceFamily_subset_powerset S) fun U hU ↦
      let ⟨b, hb⟩ := h U hU; ⟨b, hb.symm⟩,
    fun h U hU ↦ let ⟨b, hb⟩ := (h.symm ▸ hU : U ∈ φ.traceFamily M S); ⟨b, hb.symm⟩⟩

/-- Unfolding equivalence for `Formula.HasShatteredSetOfCard`. -/
@[simp, grind =] theorem hasShatteredSetOfCard_iff {d : ℕ} : φ.HasShatteredSetOfCard M d ↔
    ∃ S : Finset (α → M), S.card = d ∧ φ.Shatters M (S : Set (α → M)) := Iff.rfl

/-- Downward monotonicity of `HasShatteredSetOfCard` in the cardinality `d`. -/
theorem HasShatteredSetOfCard.mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : φ.HasShatteredSetOfCard M d₂) : φ.HasShatteredSetOfCard M d₁ :=
  let ⟨_, hc, hs⟩ := h; let ⟨S₁, hsub, hc₁⟩ := Finset.exists_subset_card_eq (hc ▸ hd)
  ⟨S₁, hc₁, hs.mono (Finset.coe_subset.mpr hsub)⟩

/-- Unfolding equivalence for `Formula.HasIPIn`. -/
@[simp, grind =] theorem hasIPIn_iff : φ.HasIPIn M ↔ ∀ d : ℕ, φ.HasShatteredSetOfCard M d := Iff.rfl

/-- Unfolding equivalence for `Formula.IsNIPIn`. -/
@[simp, grind =] theorem isNIPIn_iff : φ.IsNIPIn M ↔ ∃ d, ¬ φ.HasShatteredSetOfCard M d := Iff.rfl

/-- `φ` is `NIP` in `M` if and only if `φ` does not have `IP` in `M`. -/
theorem isNIPIn_iff_not_hasIPIn : φ.IsNIPIn M ↔ ¬ φ.HasIPIn M := not_forall.symm
end Shattering
end Formula

section ShatterTransfer
variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
private lemma exists_bit_family_of_hasShatteredSetOfCard {φ : L.Formula (α ⊕ β)} {M : Type w}
    [L.Structure M] {d : ℕ} (h : φ.HasShatteredSetOfCard M d) :
    ∃ (a : Fin d → α → M) (b : (Fin d → Bool) → β → M),
      ∀ (i : Fin d) (ε : Fin d → Bool), φ.Realize (Sum.elim (a i) (b ε)) ↔ ε i = true := by
  classical
  rcases h with ⟨S, hcard, hshat⟩
  let e : Fin d ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  have ha_inj : Function.Injective (fun i : Fin d ↦ (e i).1) :=
    fun _ _ hij ↦ e.injective (Subtype.ext hij)
  choose b hb using fun ε : Fin d → Bool ↦ hshat
    {x : α → M | ∃ i : Fin d, ε i = true ∧ (e i).1 = x} (by rintro _ ⟨i, -, rfl⟩; exact (e i).2)
  refine ⟨fun i ↦ (e i).1, b, fun i ε ↦ ?_⟩
  have hmem : (e i).1 ∈ (S : Set (α → M)) ∩ φ.fiber M (b ε) ↔ (e i).1 ∈ φ.fiber M (b ε) :=
    and_iff_right (e i).2
  rw [← Formula.mem_fiber_iff, ← hmem, hb ε]
  exact ⟨fun ⟨j, hj, hja⟩ ↦ ha_inj hja ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩

private lemma hasShatteredSetOfCard_of_bit_family {φ : L.Formula (α ⊕ β)} {M : Type w}
    [L.Structure M] {d : ℕ} (a : Fin d → α → M) (b : (Fin d → Bool) → β → M)
    (hab : ∀ (i : Fin d) (ε : Fin d → Bool), φ.Realize (Sum.elim (a i) (b ε)) ↔ ε i = true) :
    φ.HasShatteredSetOfCard M d := by
  classical
  have ha_inj : Function.Injective a := fun i j hij ↦ by
    by_contra hne
    have h1 := (hab i fun k ↦ decide (k = i)).mpr (decide_eq_true rfl)
    have h2 : ¬ φ.Realize (Sum.elim (a j) (b fun k ↦ decide (k = i))) := by
      rw [hab j _]; exact decide_eq_false (Ne.symm hne) ▸ Bool.false_ne_true
    exact h2 (hij ▸ h1)
  refine ⟨Finset.univ.image a, by rw [Finset.card_image_of_injective _ ha_inj, Finset.card_fin],
    fun U hU ↦ ⟨b fun i ↦ decide (a i ∈ U), Set.ext fun x ↦ ?_⟩⟩
  simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
    Formula.mem_fiber_iff]
  refine ⟨?_, fun hxU ↦ ?_⟩
  · rintro ⟨⟨i, rfl⟩, hx⟩; exact of_decide_eq_true ((hab i _).mp hx)
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp (hU hxU)) with ⟨i, -, rfl⟩
    exact ⟨⟨i, rfl⟩, (hab i _).mpr (decide_eq_true hxU)⟩

private abbrev ShatterConst (d) (α : Type u₁) (β : Type u₂) := (Fin d × α) ⊕ ((Fin d → Bool) × β)

private abbrev shatInl (d) (α : Type u₁) (β : Type u₂) (i : Fin d) (x : α) : ShatterConst d α β :=
  Sum.inl (i, x)

private abbrev shatInr (d) (α : Type u₁) (β : Type u₂) (ε : Fin d → Bool) (y : β) :
    ShatterConst d α β := Sum.inr (ε, y)

private def shatterAtom (φ : L.Formula (α ⊕ β)) {d : ℕ} (i : Fin d) (ε : Fin d → Bool) :
    L[[ShatterConst d α β]].Sentence :=
  ((L.lhomWithConstants (ShatterConst d α β)).onFormula φ).subst
    (Sum.elim (fun x ↦ (L.con (shatInl d α β i x)).term)
      (fun y ↦ (L.con (shatInr d α β ε y)).term))

private def shatterSigned (φ : L.Formula (α ⊕ β)) {d : ℕ} (p : Fin d × (Fin d → Bool)) :
    L[[ShatterConst d α β]].Sentence :=
  if p.2 p.1 then shatterAtom φ p.1 p.2 else ∼(shatterAtom φ p.1 p.2)

private lemma realize_shatterSigned {M : Type w} [L.Structure M] {d : ℕ}
    [L[[ShatterConst d α β]].Structure M]
    [(L.lhomWithConstants (ShatterConst d α β)).IsExpansionOn M]
    (φ : L.Formula (α ⊕ β)) (i : Fin d) (ε : Fin d → Bool) :
    M ⊨ shatterSigned φ (i, ε) ↔ (φ.Realize (Sum.elim (fun x ↦ (L.con (shatInl d α β i x) : M))
      (fun y ↦ (L.con (shatInr d α β ε y) : M))) ↔ ε i = true) := by
  have hatom : M ⊨ shatterAtom φ i ε ↔ φ.Realize (Sum.elim
      (fun x ↦ (L.con (shatInl d α β i x) : M)) (fun y ↦ (L.con (shatInr d α β ε y) : M))) := by
    simp only [shatterAtom, Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst,
      LHom.onFormula, LHom.realize_onBoundedFormula]
    exact iff_of_eq (congrArg (fun v ↦ BoundedFormula.Realize φ v default)
      (funext fun z ↦ by cases z <;> simp))
  dsimp only [shatterSigned]; by_cases hε : ε i = true <;> simp [hatom, hε]

private lemma exists_hasShatteredSetOfCard_model {T : L.Theory} {φ : L.Formula (α ⊕ β)} {d : ℕ}
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] (h : φ.HasShatteredSetOfCard M d) :
    ∃ (N : Type (max u v u₁ u₂)) (_ : L.Structure N) (_ : Nonempty N) (_ : N ⊨ T),
      φ.HasShatteredSetOfCard N d := by
  obtain ⟨a, b, hab⟩ := exists_bit_family_of_hasShatteredSetOfCard h
  let _ : (constantsOn (ShatterConst d α β)).Structure M :=
    constantsOn.structure (Sum.elim (Function.uncurry a) (Function.uncurry b))
  let T' : L[[ShatterConst d α β]].Theory :=
    (L.lhomWithConstants (ShatterConst d α β)).onTheory T ∪ Set.range (shatterSigned φ (d := d))
  have _ : M ⊨ T' := ((LHom.onTheory_model _ T).mpr inferInstance).union (by
    rw [Theory.model_iff]; rintro _ ⟨⟨i, ε⟩, rfl⟩
    exact (realize_shatterSigned φ i ε).mpr (hab i ε))
  obtain ⟨N⟩ := Theory.Model.isSatisfiable (T := T') M
  let _ : L.Structure N := (L.lhomWithConstants (ShatterConst d α β)).reduct N
  have hTN : (N : Type _) ⊨ T :=
    (LHom.onTheory_model _ T).mp (N.is_model.mono Set.subset_union_left)
  have _ : (N : Type _) ⊨ Set.range (shatterSigned φ (d := d)) :=
    N.is_model.mono Set.subset_union_right
  exact ⟨N, inferInstance, inferInstance, hTN, hasShatteredSetOfCard_of_bit_family
    (fun i x ↦ (L.con (shatInl d α β i x) : N)) (fun ε y ↦ (L.con (shatInr d α β ε y) : N))
    fun i ε ↦ (realize_shatterSigned φ i ε).mp
      (Theory.realize_sentence_of_mem (Set.range (shatterSigned φ (d := d))) ⟨(i, ε), rfl⟩)⟩
end ShatterTransfer

namespace Theory
section NIP
variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
/-- Relative to `T`, `φ(x; y)` has `IP` if for every `d : ℕ` some nonempty model of `T` admits a
`d`-element subset shattered by `φ` (in the Löwenheim–Skolem universe `max u v u₁ u₂`). -/
def HasIP (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∀ d : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasShatteredSetOfCard M d

/-- Definitional equality for `Theory.HasIP`. -/
theorem hasIP_def (T : L.Theory) (φ : L.Formula (α ⊕ β)) : T.HasIP φ =
    ∀ d : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
      φ.HasShatteredSetOfCard M d := rfl

/-- Unfolding equivalence for `Theory.HasIP`. -/
@[simp, grind =] theorem hasIP_iff {T : L.Theory} {φ : L.Formula (α ⊕ β)} : T.HasIP φ ↔
    ∀ d : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
      φ.HasShatteredSetOfCard M d := Iff.rfl

/-- Universe-polymorphic introduction rule for `Theory.HasIP` from any nonempty model `M ⊨ T`. -/
theorem HasIP.of_model {T : L.Theory} {φ : L.Formula (α ⊕ β)}
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] (h : φ.HasIPIn M) : T.HasIP φ :=
  fun d ↦ exists_hasShatteredSetOfCard_model (h d)

/-- A partitioned formula `φ(x; y)` is `NIP` in a theory `T` when `φ` does not have `IP` in `T`. -/
def IsNIPFormula (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop := ¬ T.HasIP φ

/-- Definitional equality for `Theory.IsNIPFormula`. -/
theorem isNIPFormula_def (T : L.Theory) (φ : L.Formula (α ⊕ β)) : T.IsNIPFormula φ = ¬ T.HasIP φ :=
  rfl

/-- Unfolding equivalence for `Theory.IsNIPFormula`. -/
@[simp, grind =] theorem isNIPFormula_iff {T : L.Theory} {φ : L.Formula (α ⊕ β)} :
    T.IsNIPFormula φ ↔ ¬ T.HasIP φ := Iff.rfl

/-- `T` is `NIP` when every partitioned `L`-formula in finite variable tuples is `NIP` in `T`. -/
def IsNIP (T : L.Theory) : Prop := ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), T.IsNIPFormula φ

/-- Definitional equality for `Theory.IsNIP`. -/
theorem isNIP_def (T : L.Theory) :
    T.IsNIP = ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), T.IsNIPFormula φ := rfl

/-- Unfolding equivalence for `Theory.IsNIP`. -/
@[simp, grind =] theorem isNIP_iff {T : L.Theory} :
    T.IsNIP ↔ ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), T.IsNIPFormula φ := Iff.rfl
end NIP
end Theory

/-- A Keisler measure on `L.DefinableSet A α`: a finitely additive `[0, 1]`-valued probability
content sending `⊥` to `0` and `⊤` to `1`. -/
structure KeislerMeasure (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (A : Set M) (α : Type u₁) where
  /-- The underlying real-valued function on `A`-definable subsets of `M^α`. -/
  toFun : L.DefinableSet A α → ℝ
  /-- The empty definable set has measure `0`. -/
  map_bot' : toFun ⊥ = 0
  /-- The ambient definable set `M^α` has measure `1`. -/
  map_top' : toFun ⊤ = 1
  /-- Every definable set has nonnegative measure. -/
  nonneg' : ∀ D : L.DefinableSet A α, 0 ≤ toFun D
  /-- Finite additivity on disjoint definable sets. -/
  map_sup_disjoint' :
    ∀ D E : L.DefinableSet A α, Disjoint D E → toFun (D ⊔ E) = toFun D + toFun E

namespace KeislerMeasure
section Basic
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {A : Set M} {α : Type u₁}
/-- Coercion of a `KeislerMeasure` to a function `L.DefinableSet A α → ℝ`. -/
instance instFunLike : FunLike (L.KeislerMeasure A α) (L.DefinableSet A α) ℝ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Two Keisler measures are equal if they agree on every `A`-definable set. -/
@[ext] theorem ext {μ ν : L.KeislerMeasure A α} (h : ∀ D : L.DefinableSet A α, μ D = ν D) :
    μ = ν := DFunLike.ext μ ν h

/-- A Keisler measure assigns `0` to the empty definable set `⊥`. -/
@[simp, grind =] theorem map_bot (μ : L.KeislerMeasure A α) : μ ⊥ = 0 := μ.map_bot'

/-- A Keisler measure assigns `1` to the ambient definable set `⊤`. -/
@[simp, grind =] theorem map_top (μ : L.KeislerMeasure A α) : μ ⊤ = 1 := μ.map_top'

/-- Every Keisler measure takes nonnegative values on all definable sets. -/
theorem apply_nonneg (μ : L.KeislerMeasure A α) (D : L.DefinableSet A α) : 0 ≤ μ D := μ.nonneg' D

/-- Finite additivity of a Keisler measure on disjoint definable sets. -/
theorem map_sup_disjoint (μ : L.KeislerMeasure A α) {D E : L.DefinableSet A α}
    (h : Disjoint D E) : μ (D ⊔ E) = μ D + μ E := μ.map_sup_disjoint' D E h

variable (L A α) in
/-- The Dirac Keisler measure `δ_a` concentrated at `a : α → M`. -/
noncomputable def dirac (a : α → M) : L.KeislerMeasure A α where
  toFun D := (D : Set (α → M)).indicator 1 a
  map_bot' := by simp
  map_top' := by simp
  nonneg' _ := by simp only [Set.indicator]; split_ifs <;> norm_num
  map_sup_disjoint' D E h := by
    have hdisj : Disjoint (D : Set (α → M)) (E : Set (α → M)) :=
      Set.disjoint_iff.mpr fun _ ⟨hxD, hxE⟩ ↦ DefinableSet.notMem_bot (h.le_bot ⟨hxD, hxE⟩)
    simpa using congrFun (Set.indicator_union_of_disjoint hdisj (1 : (α → M) → ℝ)) a

variable (L A α) in
/-- Definitional equality for `KeislerMeasure.dirac`. -/
theorem dirac_def (a : α → M) :
    (dirac L A α a).toFun = fun (D : L.DefinableSet A α) ↦ (D : Set (α → M)).indicator 1 a := rfl

/-- Evaluation of `KeislerMeasure.dirac` as the indicator function of `D` at `a`. -/
@[simp, grind =] theorem dirac_apply (a : α → M) (D : L.DefinableSet A α) :
    dirac L A α a D = (D : Set (α → M)).indicator 1 a := rfl

/-- Evaluating `KeislerMeasure.dirac` at a definable set containing `a` gives `1`. -/
theorem dirac_apply_of_mem (a : α → M) {D : L.DefinableSet A α} (ha : a ∈ D) :
    dirac L A α a D = 1 := Set.indicator_of_mem ha 1

/-- Evaluating `KeislerMeasure.dirac` at a definable set not containing `a` gives `0`. -/
theorem dirac_apply_of_notMem (a : α → M) {D : L.DefinableSet A α} (ha : a ∉ D) :
    dirac L A α a D = 0 := Set.indicator_of_notMem ha 1
end Basic
end KeislerMeasure

/-! ### 2. Sauer–Shelah Trace Bound, Dual VC Bound, Stability Inclusion, and Boolean Closure -/

section SauerDualityBoolean
variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
/-- For every finite subset `S ⊆ M^α`, the trace family `φ.traceFamily M S` is finite. -/
theorem Formula.finite_traceFamily (φ : L.Formula (α ⊕ β)) {M : Type w} [L.Structure M]
    {S : Set (α → M)} (hS : S.Finite) : (φ.traceFamily M S).Finite :=
  hS.powerset.subset (Formula.traceFamily_subset_powerset S)

/-- **Sauer–Shelah Trace Bound**: if `1 ≤ d` and `φ(x; y)` shatters no `d`-set in `M`, then for
every finite `S ⊆ M^α`, `(φ.traceFamily M S).ncard ≤ ∑ i ∈ Finset.range d, S.ncard.choose i`. -/
theorem Formula.ncard_traceFamily_le_sum_choose {φ : L.Formula (α ⊕ β)} {M : Type w}
    [L.Structure M] {d : ℕ} (hd : 1 ≤ d) (hshat : ¬ φ.HasShatteredSetOfCard M d)
    {S : Set (α → M)} (hS : S.Finite) :
    (φ.traceFamily M S).ncard ≤ ∑ i ∈ Finset.range d, S.ncard.choose i := by
  classical
  let S₀ : Finset (α → M) := hS.toFinset; let F := φ.finite_traceFamily hS
  let toSub : Set (α → M) → Finset ↥S₀ := fun T ↦
    @Finset.filter ↥S₀ (fun x ↦ x.1 ∈ T) (fun _ ↦ Classical.propDecidable _) Finset.univ
  let 𝒜 : Finset (Finset ↥S₀) := F.toFinset.image toSub
  have mem_toSub (T : Set (α → M)) (x : ↥S₀) : x ∈ toSub T ↔ x.1 ∈ T := by simp [toSub]
  have hinj : Set.InjOn toSub (F.toFinset : Set (Set (α → M))) := fun T₁ hT₁ T₂ hT₂ hEq ↦ by
    have h₁ := Formula.traceFamily_subset_powerset S (F.mem_toFinset.mp (Finset.mem_coe.mp hT₁))
    have h₂ := Formula.traceFamily_subset_powerset S (F.mem_toFinset.mp (Finset.mem_coe.mp hT₂))
    ext a; by_cases ha : a ∈ S
    · have hiff := Finset.ext_iff.mp hEq ⟨a, hS.mem_toFinset.mpr ha⟩
      rwa [mem_toSub, mem_toSub] at hiff
    · exact iff_of_false (fun h ↦ ha (h₁ h)) (fun h ↦ ha (h₂ h))
  have hvc : 𝒜.vcDim ≤ d - 1 := by
    by_contra hlt
    have hge : d ≤ 𝒜.shatterer.sup Finset.card := by
      change ¬ (𝒜.shatterer.sup Finset.card ≤ d - 1) at hlt; omega
    obtain ⟨s, hs_mem, hs_card⟩ := (Finset.le_sup_iff (by omega : 0 < d)).mp hge
    obtain ⟨s', hs'_sub, hs'_card⟩ := Finset.exists_subset_card_eq hs_card
    have hs'_shat : 𝒜.Shatters s' := (Finset.mem_shatterer.mp hs_mem).mono_right hs'_sub
    let emb : ↥S₀ ↪ α → M := ⟨Subtype.val, Subtype.val_injective⟩
    refine hshat ⟨s'.map emb, by simpa using hs'_card, fun U hU ↦ ?_⟩
    obtain ⟨v, hv𝒜, hsv⟩ := hs'_shat (t := s'.filter fun x : ↥S₀ ↦ x.1 ∈ U) (s'.filter_subset _)
    rcases Finset.mem_image.mp hv𝒜 with ⟨T, hTF, rfl⟩
    rcases F.mem_toFinset.mp hTF with ⟨b, rfl⟩
    refine ⟨b, Set.ext fun a ↦ ⟨fun ⟨ha_map, hab⟩ ↦ ?_, fun haU ↦ ?_⟩⟩
    · rcases Finset.mem_map.mp (Finset.mem_coe.mp ha_map) with ⟨x, hx_s', rfl⟩
      have hx : x ∈ s' ∩ toSub (S ∩ φ.fiber M b) :=
        Finset.mem_inter.mpr ⟨hx_s', (mem_toSub _ x).mpr ⟨hS.coe_toFinset ▸ x.2, hab⟩⟩
      rw [hsv, Finset.mem_filter] at hx; exact hx.2
    · rcases Finset.mem_map.mp (Finset.mem_coe.mp (hU haU)) with ⟨x, hx_s', rfl⟩
      have hx : x ∈ s' ∩ toSub (S ∩ φ.fiber M b) := hsv.symm ▸ Finset.mem_filter.mpr ⟨hx_s', haU⟩
      exact ⟨hU haU, ((mem_toSub _ x).mp (Finset.mem_inter.mp hx).2).2⟩
  have hrange : Finset.Iic (d - 1) = Finset.range d := by
    ext i; simp only [Finset.mem_Iic, Finset.mem_range]; omega
  rw [Set.ncard_eq_toFinset_card _ F, ← Finset.card_image_of_injOn hinj,
    Set.ncard_eq_toFinset_card S hS, ← Fintype.card_coe S₀, ← hrange]
  exact (Finset.card_le_card_shatterer 𝒜).trans (Finset.card_shatterer_le_sum_vcDim.trans
    (Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hvc)))

private lemma of_opp_two_pow {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] {d : ℕ}
    (h : φ.opp.HasShatteredSetOfCard M (2 ^ d)) : φ.HasShatteredSetOfCard M d := by
  classical
  obtain ⟨b₀, a₀, hba⟩ := exists_bit_family_of_hasShatteredSetOfCard h
  let eqv : (Fin d → Bool) ≃ Fin (2 ^ d) := Fintype.equivOfCardEq (by simp)
  exact hasShatteredSetOfCard_of_bit_family (fun r ↦ a₀ fun j ↦ (eqv.symm j) r)
    (fun ε ↦ b₀ (eqv ε)) fun r ε ↦ by rw [← Formula.realize_opp, hba (eqv ε) _]; simp

/-- **Assouad Dual Shatter Bound**: if `φ(x; y)` shatters no `d`-set in `M`, then `φ.opp(y; x)`
shatters no `2 ^ d`-set in `M`. -/
theorem Formula.not_hasShatteredSetOfCard_opp_two_pow {φ : L.Formula (α ⊕ β)} {M : Type w}
    [L.Structure M] {d : ℕ} (h : ¬ φ.HasShatteredSetOfCard M d) :
    ¬ φ.opp.HasShatteredSetOfCard M (2 ^ d) := fun hopp ↦ h (of_opp_two_pow hopp)

/-- Variable-swap symmetry of `Formula.IsNIPIn`. -/
theorem Formula.isNIPIn_opp_iff {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] :
    φ.opp.IsNIPIn M ↔ φ.IsNIPIn M := by
  rw [Formula.isNIPIn_iff_not_hasIPIn, Formula.isNIPIn_iff_not_hasIPIn]
  refine not_congr ⟨fun h d ↦ of_opp_two_pow (h (2 ^ d)), fun h d ↦ ?_⟩
  have hd : φ.opp.opp.HasShatteredSetOfCard M (2 ^ d) := by rw [Formula.opp_opp]; exact h (2 ^ d)
  exact of_opp_two_pow hd

private lemma hasIP_opp {T : L.Theory} {φ : L.Formula (α ⊕ β)} (h : T.HasIP φ) : T.HasIP φ.opp := by
  intro d; obtain ⟨M, hStr, hNe, hMod, hd⟩ := h (2 ^ d)
  let _ : L.Structure M := hStr; have _ : Nonempty M := hNe; have _ : M ⊨ T := hMod
  have hd' : φ.opp.opp.HasShatteredSetOfCard M (2 ^ d) := by rwa [Formula.opp_opp]
  exact exists_hasShatteredSetOfCard_model (of_opp_two_pow hd')

/-- Variable-swap symmetry of `Theory.IsNIPFormula`. -/
theorem Theory.isNIPFormula_opp_iff {T : L.Theory} {φ : L.Formula (α ⊕ β)} :
    T.IsNIPFormula φ.opp ↔ T.IsNIPFormula φ :=
  not_congr ⟨fun h ↦ by simpa using hasIP_opp h, hasIP_opp⟩

/-- Shattering a `d`-element set in `M` implies the `d`-order property in `M`. -/
theorem Formula.HasShatteredSetOfCard.hasOrderPropertyAt {φ : L.Formula (α ⊕ β)} {M : Type w}
    [L.Structure M] {d : ℕ} (h : φ.HasShatteredSetOfCard M d) : φ.HasOrderPropertyAt M d := by
  obtain ⟨a, b, hab⟩ := exists_bit_family_of_hasShatteredSetOfCard h
  rw [Formula.hasOrderPropertyAt_iff]
  exact ⟨a, fun j ↦ b fun i ↦ decide (i < j), fun i j ↦ by rw [hab]; exact decide_eq_true_iff⟩

/-- Every formula stable in `T` is `NIP` in `T`. -/
theorem Theory.IsStableFormula.isNIPFormula {T : L.Theory} {φ : L.Formula (α ⊕ β)}
    (h : T.IsStableFormula φ) : T.IsNIPFormula φ := by
  rw [Theory.isStableFormula_iff] at h; rw [Theory.isNIPFormula_iff]
  refine fun hip ↦ h (Theory.hasOrderProperty_iff_forall_nat.mpr fun k ↦ ?_)
  obtain ⟨M, hStr, hNe, hMod, hk⟩ := hip k; let _ : L.Structure M := hStr
  exact ⟨M, hStr, hNe, hMod, hk.hasOrderPropertyAt⟩

/-- Every stable first-order theory is `NIP`. -/
theorem Theory.IsStable.isNIP {T : L.Theory} (h : T.IsStable) : T.IsNIP := by
  rw [Theory.isStable_iff] at h; rw [Theory.isNIP_iff]; exact fun m n φ ↦ (h m n φ).isNIPFormula

private lemma shatters_not {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    {S : Set (α → M)} (h : φ.Shatters M S) : Formula.Shatters (∼φ) M S := by
  intro U hU; obtain ⟨b, hb⟩ := h (S \ U) Set.sdiff_subset; refine ⟨b, ?_⟩
  rw [Formula.fiber_not]
  refine Set.ext fun x ↦ ⟨fun ⟨hxS, hxf⟩ ↦ ?_, fun hxU ↦ ⟨hU hxU, fun hxf ↦ ?_⟩⟩
  · by_contra hxU; have hx_diff : x ∈ S \ U := ⟨hxS, hxU⟩; rw [← hb] at hx_diff; exact hxf hx_diff.2
  · have hx_in : x ∈ S ∩ φ.fiber M b := ⟨hU hxU, hxf⟩; rw [hb] at hx_in; exact hx_in.2 hxU

private lemma hasShatteredSetOfCard_not_iff {φ : L.Formula (α ⊕ β)} {M : Type w}
    [L.Structure M] {d : ℕ} :
    Formula.HasShatteredSetOfCard (∼φ) M d ↔ φ.HasShatteredSetOfCard M d := by
  refine exists_congr fun _ ↦ and_congr_right fun _ ↦ ⟨fun h U hU ↦ ?_, shatters_not⟩
  obtain ⟨b, hb⟩ := shatters_not h U hU
  rw [Formula.fiber_not, Formula.fiber_not, compl_compl] at hb; exact ⟨b, hb⟩

/-- Negation invariance of `Formula.IsNIPIn`. -/
theorem Formula.isNIPIn_not_iff {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] :
    Formula.IsNIPIn (∼φ) M ↔ φ.IsNIPIn M :=
  exists_congr fun _ ↦ not_congr hasShatteredSetOfCard_not_iff

/-- Negation invariance of `Theory.IsNIPFormula`. -/
theorem Theory.isNIPFormula_not_iff {T : L.Theory} {φ : L.Formula (α ⊕ β)} :
    T.IsNIPFormula (∼φ) ↔ T.IsNIPFormula φ :=
  not_congr <| forall_congr' fun _ ↦ exists_congr fun M ↦ exists_congr fun hStr ↦ by
    let _ : L.Structure M := hStr
    exact exists_congr fun _ ↦ exists_congr fun _ ↦ hasShatteredSetOfCard_not_iff

private lemma mul_succ_le_two_pow_succ : ∀ n : ℕ, (n + 1) * n ≤ 2 ^ (n + 1)
  | 0 | 1 | 2 => by decide
  | n + 3 => by
      have ih := mul_succ_le_two_pow_succ (n + 2)
      have hle : 2 * (n + 3) ≤ (n + 3) * (n + 2) := by
        rw [Nat.mul_comm (n + 3) (n + 2)]; exact Nat.mul_le_mul_right (n + 3) (by omega)
      calc (n + 4) * (n + 3) = (n + 3) * (n + 2) + 2 * (n + 3) := by ring
        _ ≤ (n + 3) * (n + 2) + (n + 3) * (n + 2) := Nat.add_le_add_left hle _
        _ ≤ 2 * 2 ^ (n + 3) := by rw [← two_mul]; exact Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 4) := by ring

private lemma sum_range_choose_le_mul_pow {d D : ℕ} (hD : 1 ≤ D) :
    ∑ i ∈ Finset.range d, D.choose i ≤ d * D ^ d := by
  calc ∑ i ∈ Finset.range d, D.choose i ≤ ∑ _i ∈ Finset.range d, D ^ d :=
        Finset.sum_le_sum fun i hi ↦ ((by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos i) : D.choose i ≤ D.descFactorial i)
          |>.trans (Nat.descFactorial_le_pow D i)).trans
          (Nat.pow_le_pow_right hD (Finset.mem_range.mp hi).le)
    _ = d * D ^ d := by simp

private def nipInfBound (d₁ d₂ : ℕ) := 2 ^ ((max d₁ 1 + max d₂ 1) + max d₁ 1 * max d₂ 1 + 2)

private lemma not_hasShatteredSetOfCard_inf {φ₁ φ₂ : L.Formula (α ⊕ β)} {M : Type w}
    [L.Structure M] {d₁ d₂ : ℕ} (h₁ : ¬ φ₁.HasShatteredSetOfCard M d₁)
    (h₂ : ¬ φ₂.HasShatteredSetOfCard M d₂) :
    ¬ (φ₁ ⊓ φ₂).HasShatteredSetOfCard M (nipInfBound d₁ d₂) := by
  classical
  let m := max d₁ 1 + max d₂ 1; let K := max d₁ 1 * max d₂ 1; let n := m + K + 1; let k := n + 1
  have hD_eq : nipInfBound d₁ d₂ = 2 ^ k := rfl
  have hD1 : 1 ≤ nipInfBound d₁ d₂ := hD_eq ▸ Nat.one_le_two_pow
  have hlt : (∑ i ∈ Finset.range (max d₁ 1), (nipInfBound d₁ d₂).choose i) *
      (∑ j ∈ Finset.range (max d₂ 1), (nipInfBound d₁ d₂).choose j) < 2 ^ nipInfBound d₁ d₂ := by
    have hprod := (Nat.mul_le_mul (sum_range_choose_le_mul_pow (d := max d₁ 1) hD1)
      (sum_range_choose_le_mul_pow (d := max d₂ 1) hD1)).trans_eq
      (by dsimp only [K, m]; rw [pow_add]; ring : _ = K * (nipInfBound d₁ d₂) ^ m)
    have hlt1 := Nat.mul_lt_mul_of_pos_right K.lt_two_pow_self
      (pow_pos (by omega : 0 < nipInfBound d₁ d₂) m)
    have hexp_eq : 2 ^ K * (nipInfBound d₁ d₂) ^ m = 2 ^ (K + k * m) := by
      rw [hD_eq, ← pow_mul, ← pow_add]
    have hexp_le : K + k * m ≤ 2 ^ k :=
      (((Nat.add_le_add_right (by omega : K ≤ k) _).trans_eq (by ring : k + k * m = k * (m + 1)))
        |>.trans (Nat.mul_le_mul_left (n + 1) (by omega : m + 1 ≤ n))).trans
        (mul_succ_le_two_pow_succ n)
    exact hprod.trans_lt (hlt1.trans_le (hexp_eq ▸ Nat.pow_le_pow_right (by omega) hexp_le))
  rintro ⟨S, hcard, hshat⟩
  have hpow_ncard : ((φ₁ ⊓ φ₂).traceFamily M (S : Set (α → M))).ncard =
      2 ^ nipInfBound d₁ d₂ := by
    rw [Formula.shatters_iff_traceFamily_eq_powerset.mp hshat]
    have hpow_eq : (𝒫 (S : Set (α → M))) =
        ((↑) : Finset (α → M) → Set (α → M)) '' (S.powerset : Set (Finset (α → M))) := by
      ext U; simp only [Set.mem_powerset_iff, Set.mem_image, Finset.mem_coe, Finset.mem_powerset]
      exact ⟨fun hU ↦ ⟨S.filter (· ∈ U), S.filter_subset _, Set.ext fun x ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter]
        exact ⟨And.right, fun hx ↦ ⟨Finset.mem_coe.mp (hU hx), hx⟩⟩⟩,
        fun ⟨t, ht, hEq⟩ ↦ hEq ▸ Finset.coe_subset.mpr ht⟩
    rw [hpow_eq, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset,
      Finset.card_powerset, hcard]
  let F₁ := φ₁.finite_traceFamily S.finite_toSet; let F₂ := φ₂.finite_traceFamily S.finite_toSet
  let F := (φ₁ ⊓ φ₂).finite_traceFamily S.finite_toSet
  have hsub : F.toFinset ⊆ (F₁.toFinset ×ˢ F₂.toFinset).image fun p ↦ p.1 ∩ p.2 := by
    intro T hT; rcases F.mem_toFinset.mp hT with ⟨b, rfl⟩; rw [Formula.fiber_inf]
    refine Finset.mem_image.mpr ⟨((S : Set (α → M)) ∩ φ₁.fiber M b,
      (S : Set (α → M)) ∩ φ₂.fiber M b), Finset.mem_product.mpr ⟨F₁.mem_toFinset.mpr ⟨b, rfl⟩,
        F₂.mem_toFinset.mpr ⟨b, rfl⟩⟩, Set.ext fun x ↦ by simp only [Set.mem_inter_iff]; tauto⟩
  have hprod_le : ((φ₁ ⊓ φ₂).traceFamily M (S : Set (α → M))).ncard ≤
      (φ₁.traceFamily M (S : Set (α → M))).ncard *
        (φ₂.traceFamily M (S : Set (α → M))).ncard := by
    rw [Set.ncard_eq_toFinset_card _ F, Set.ncard_eq_toFinset_card _ F₁,
      Set.ncard_eq_toFinset_card _ F₂]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_product _ _).le)
  have hb₁ := φ₁.ncard_traceFamily_le_sum_choose (le_max_right d₁ 1)
    (fun h ↦ h₁ (h.mono (le_max_left d₁ 1))) S.finite_toSet
  have hb₂ := φ₂.ncard_traceFamily_le_sum_choose (le_max_right d₂ 1)
    (fun h ↦ h₂ (h.mono (le_max_left d₂ 1))) S.finite_toSet
  rw [Set.ncard_coe_finset, hcard] at hb₁ hb₂
  exact hlt.not_ge (hpow_ncard ▸ hprod_le.trans (Nat.mul_le_mul hb₁ hb₂))

/-- Conjunction closure of `Formula.IsNIPIn`: if `φ₁` and `φ₂` are `NIP` in `M`, so is `φ₁ ⊓ φ₂`. -/
theorem Formula.IsNIPIn.inf {φ₁ φ₂ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (h₁ : φ₁.IsNIPIn M) (h₂ : φ₂.IsNIPIn M) : (φ₁ ⊓ φ₂).IsNIPIn M :=
  let ⟨d₁, hd₁⟩ := h₁; let ⟨d₂, hd₂⟩ := h₂
  ⟨nipInfBound d₁ d₂, not_hasShatteredSetOfCard_inf hd₁ hd₂⟩

private lemma shatters_sup_iff_not_inf_not {φ₁ φ₂ : L.Formula (α ⊕ β)} {M : Type w}
    [L.Structure M] {S : Set (α → M)} :
    (φ₁ ⊔ φ₂).Shatters M S ↔ Formula.Shatters (∼(∼φ₁ ⊓ ∼φ₂)) M S := by
  have hfib : ∀ b : β → M, (φ₁ ⊔ φ₂).fiber M b = Formula.fiber (∼(∼φ₁ ⊓ ∼φ₂)) M b :=
    fun b ↦ by ext x; simp
  simp only [Formula.shatters_iff, hfib]

/-- Disjunction closure of `Formula.IsNIPIn`: if `φ₁` and `φ₂` are `NIP` in `M`, so is `φ₁ ⊔ φ₂`. -/
theorem Formula.IsNIPIn.sup {φ₁ φ₂ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (h₁ : φ₁.IsNIPIn M) (h₂ : φ₂.IsNIPIn M) : (φ₁ ⊔ φ₂).IsNIPIn M :=
  let ⟨d, hd⟩ := Formula.isNIPIn_not_iff.mpr
    ((Formula.isNIPIn_not_iff.mpr h₁).inf (Formula.isNIPIn_not_iff.mpr h₂))
  ⟨d, fun ⟨S, hc, hs⟩ ↦ hd ⟨S, hc, shatters_sup_iff_not_inf_not.mp hs⟩⟩

/-- Conjunction closure of `Theory.IsNIPFormula`. -/
theorem Theory.IsNIPFormula.inf {T : L.Theory} {φ₁ φ₂ : L.Formula (α ⊕ β)}
    (h₁ : T.IsNIPFormula φ₁) (h₂ : T.IsNIPFormula φ₂) : T.IsNIPFormula (φ₁ ⊓ φ₂) := by
  rw [Theory.isNIPFormula_iff, Theory.hasIP_iff, not_forall] at h₁ h₂ ⊢
  rcases h₁ with ⟨d₁, hd₁⟩; rcases h₂ with ⟨d₂, hd₂⟩
  refine ⟨nipInfBound d₁ d₂, fun ⟨M, hStr, hNe, hMod, hshat⟩ ↦ ?_⟩; let _ : L.Structure M := hStr
  exact not_hasShatteredSetOfCard_inf
    (fun h ↦ hd₁ ⟨M, hStr, hNe, hMod, h⟩) (fun h ↦ hd₂ ⟨M, hStr, hNe, hMod, h⟩) hshat

/-- Disjunction closure of `Theory.IsNIPFormula`. -/
theorem Theory.IsNIPFormula.sup {T : L.Theory} {φ₁ φ₂ : L.Formula (α ⊕ β)}
    (h₁ : T.IsNIPFormula φ₁) (h₂ : T.IsNIPFormula φ₂) : T.IsNIPFormula (φ₁ ⊔ φ₂) := by
  have hdm : T.IsNIPFormula (∼(∼φ₁ ⊓ ∼φ₂)) := Theory.isNIPFormula_not_iff.mpr
    ((Theory.isNIPFormula_not_iff.mpr h₁).inf (Theory.isNIPFormula_not_iff.mpr h₂))
  rw [Theory.isNIPFormula_iff] at hdm ⊢
  refine fun hip ↦ hdm fun d ↦ ?_
  obtain ⟨M, hStr, hNe, hMod, S, hc, hs⟩ := hip d; let _ : L.Structure M := hStr
  exact ⟨M, hStr, hNe, hMod, S, hc, shatters_sup_iff_not_inf_not.mp hs⟩
end SauerDualityBoolean

/-! ### 3. Keisler Calculus, Indiscernible Alternation Bound, and Convergence -/

namespace KeislerMeasure
section Calculus
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {A : Set M} {α : Type u₁}
/-- Complement rule for a Keisler measure: `μ Dᶜ = 1 - μ D`. -/
theorem map_compl (μ : L.KeislerMeasure A α) (D : L.DefinableSet A α) : μ Dᶜ = 1 - μ D := by
  have h := μ.map_sup_disjoint (D := D) (E := Dᶜ) disjoint_compl_right
  rw [sup_compl_eq_top, μ.map_top] at h; linarith

/-- Every Keisler measure is bounded above by `1`. -/
theorem le_one (μ : L.KeislerMeasure A α) (D : L.DefinableSet A α) : μ D ≤ 1 := by
  have h := μ.apply_nonneg Dᶜ; rw [μ.map_compl] at h; linarith

/-- Monotonicity of a Keisler measure with respect to `≤` on definable sets. -/
theorem mono (μ : L.KeislerMeasure A α) {D E : L.DefinableSet A α} (h : D ≤ E) : μ D ≤ μ E := by
  have hsup : D ⊔ (E \ D) = E := SetLike.ext fun a ↦ by
    classical
    simp only [DefinableSet.mem_sup, DefinableSet.mem_sdiff]
    exact ⟨fun ha ↦ ha.elim (fun hD ↦ h hD) And.left,
      fun hE ↦ if hD : a ∈ D then Or.inl hD else Or.inr ⟨hE, hD⟩⟩
  have hadd := μ.map_sup_disjoint (D := D) (E := E \ D) disjoint_sdiff_self_right
  rw [hsup] at hadd; linarith [μ.apply_nonneg (E \ D)]

/-- Symmetric-difference Lipschitz bound: `|μ D - μ E| ≤ μ ((D \ E) ⊔ (E \ D))`. -/
theorem abs_sub_le_symmDiff (μ : L.KeislerMeasure A α) (D E : L.DefinableSet A α) :
    |μ D - μ E| ≤ μ ((D \ E) ⊔ (E \ D)) := by
  have hdecomp : ∀ X Y : L.DefinableSet A α, μ X = μ (X ⊓ Y) + μ (X \ Y) := fun X Y ↦ by
    have hsup : (X ⊓ Y) ⊔ (X \ Y) = X := SetLike.ext fun a ↦ by
      classical
      simp only [DefinableSet.mem_sup, DefinableSet.mem_inf, DefinableSet.mem_sdiff]; tauto
    have hdisj : Disjoint (X ⊓ Y) (X \ Y) :=
      disjoint_iff_inf_le.mpr fun _ ⟨h₁, h₂⟩ ↦ False.elim (h₂.2 h₁.2)
    rw [← μ.map_sup_disjoint hdisj, hsup]
  have hD := hdecomp D E; have hE := hdecomp E D; rw [inf_comm] at hE
  have hsymm := μ.map_sup_disjoint (D := D \ E) (E := E \ D) disjoint_sdiff_sdiff
  rw [abs_le]; constructor <;> linarith [μ.apply_nonneg (D \ E), μ.apply_nonneg (E \ D)]

private lemma mem_finset_inf_iff {ι : Type*} (s : Finset ι)
    (g : ι → L.DefinableSet A α) (a : α → M) : a ∈ s.inf g ↔ ∀ i ∈ s, a ∈ g i := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ _ ih => simp [ih]

private lemma mem_finset_sup_iff {ι : Type*} (s : Finset ι)
    (g : ι → L.DefinableSet A α) (a : α → M) : a ∈ s.sup g ↔ ∃ i ∈ s, a ∈ g i := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ _ ih => simp [ih]

private lemma map_finset_sup_disjoint {ι : Type*} (μ : L.KeislerMeasure A α)
    (s : Finset ι) (g : ι → L.DefinableSet A α) (hdisj : (s : Set ι).PairwiseDisjoint g) :
    μ (s.sup g) = ∑ i ∈ s, μ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    have hdisj_i₀ : Disjoint (g i₀) (s.sup g) := Finset.disjoint_sup_right.mpr fun j hj ↦
      hdisj (Finset.mem_insert_self i₀ s) (Finset.mem_insert_of_mem hj)
        (ne_of_mem_of_not_mem hj hi₀).symm
    rw [Finset.sup_insert, μ.map_sup_disjoint hdisj_i₀, Finset.sum_insert hi₀,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert i₀ s)))]

/-- **Bounded-Alternation Total Variation Bound**: if `D : Fin (k + 1) → L.DefinableSet A α` has at
most `N` symmetric-difference memberships at every `a : α → M`, then both
`∑ r, |μ (D r.castSucc) - μ (D r.succ)|` and
`∑ r, μ ((D r.castSucc \ D r.succ) ⊔ (D r.succ \ D r.castSucc))` are bounded above by `N`. -/
theorem sum_abs_sub_le_of_alternation_bound (μ : L.KeislerMeasure A α) {k N : ℕ}
    (D : Fin (k + 1) → L.DefinableSet A α)
    (halt : ∀ a : α → M,
      {r : Fin k | a ∈ (D r.castSucc \ D r.succ) ⊔ (D r.succ \ D r.castSucc)}.ncard ≤ N) :
    ∑ r : Fin k, |μ (D r.castSucc) - μ (D r.succ)| ≤
        ∑ r : Fin k, μ ((D r.castSucc \ D r.succ) ⊔ (D r.succ \ D r.castSucc)) ∧
      ∑ r : Fin k, μ ((D r.castSucc \ D r.succ) ⊔ (D r.succ \ D r.castSucc)) ≤ (N : ℝ) := by
  refine ⟨Finset.sum_le_sum fun r _ ↦ μ.abs_sub_le_symmDiff (D r.castSucc) (D r.succ), ?_⟩
  classical
  let atom : (Fin (k + 1) → Bool) → L.DefinableSet A α :=
    fun ε ↦ Finset.univ.inf fun s ↦ if ε s then D s else (D s)ᶜ
  have mem_atom : ∀ (ε : Fin (k + 1) → Bool) (a : α → M),
      a ∈ atom ε ↔ ∀ s : Fin (k + 1), (a ∈ D s ↔ ε s = true) := fun ε a ↦ by
    rw [mem_finset_inf_iff]; refine forall_congr' fun s ↦ ?_
    simp only [Finset.mem_univ, forall_true_left]; cases ε s <;> simp
  have hdisj : ((Finset.univ : Finset (Fin (k + 1) → Bool)) : Set _).PairwiseDisjoint atom := by
    intro ε₁ _ ε₂ _ hne; change Disjoint (atom ε₁) (atom ε₂); rw [disjoint_iff_inf_le]
    intro a ⟨ha₁, ha₂⟩; refine False.elim (hne (funext fun s ↦ ?_))
    have h₁ := (mem_atom ε₁ a).mp ha₁ s; have h₂ := (mem_atom ε₂ a).mp ha₂ s
    cases hε₁ : ε₁ s <;> cases hε₂ : ε₂ s <;> simp_all
  have hsum_atoms : ∑ ε : Fin (k + 1) → Bool, μ (atom ε) = 1 := by
    rw [← map_finset_sup_disjoint μ Finset.univ atom hdisj,
      show (Finset.univ : Finset (Fin (k + 1) → Bool)).sup atom = ⊤ from SetLike.ext fun a ↦ by
        simp only [DefinableSet.mem_top, iff_true, mem_finset_sup_iff, Finset.mem_univ, true_and]
        exact ⟨fun s ↦ decide (a ∈ D s), (mem_atom _ a).mpr fun _ ↦ decide_eq_true_iff.symm⟩,
      μ.map_top]
  let Δ : Fin k → L.DefinableSet A α :=
    fun r ↦ (D r.castSucc \ D r.succ) ⊔ (D r.succ \ D r.castSucc)
  have hΔ_decomp : ∀ r : Fin k, μ (Δ r) = ∑ ε : Fin (k + 1) → Bool,
      if ε r.castSucc ≠ ε r.succ then μ (atom ε) else 0 := fun r ↦ by
    let S_r : Finset (Fin (k + 1) → Bool) := Finset.univ.filter fun ε ↦ ε r.castSucc ≠ ε r.succ
    have hsup_eq : S_r.sup atom = Δ r := SetLike.ext fun a ↦ by
      rw [mem_finset_sup_iff]
      simp only [S_r, Finset.mem_filter, Finset.mem_univ, true_and, Δ, DefinableSet.mem_sup,
        DefinableSet.mem_sdiff]
      refine ⟨fun ⟨ε, hne, ha⟩ ↦ ?_, fun haΔ ↦ ?_⟩
      · have hc := (mem_atom ε a).mp ha r.castSucc; have hs := (mem_atom ε a).mp ha r.succ
        cases h₁ : ε r.castSucc <;> cases h₂ : ε r.succ <;> simp_all
      · refine ⟨fun s ↦ decide (a ∈ D s), ?_,
          (mem_atom _ a).mpr fun _ ↦ decide_eq_true_iff.symm⟩
        rcases haΔ with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩ <;> simp [h₁, h₂]
    rw [← hsup_eq,
      map_finset_sup_disjoint μ S_r atom (hdisj.subset (Finset.coe_subset.mpr S_r.subset_univ)),
      Finset.sum_filter]
  have hterm_bound : ∀ ε : Fin (k + 1) → Bool,
      μ (atom ε) * ((Finset.univ.filter fun r : Fin k ↦ ε r.castSucc ≠ ε r.succ).card : ℝ) ≤
        μ (atom ε) * (N : ℝ) := fun ε ↦ by
    by_cases hempty : atom ε = ⊥
    · simp [hempty]
    · obtain ⟨a, ha⟩ : (atom ε : Set (α → M)).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hEq ↦
        hempty (SetLike.ext fun x ↦ by simpa using Set.ext_iff.mp hEq x)
      have hset_eq : {r : Fin k | a ∈ Δ r} =
          ((Finset.univ.filter fun r : Fin k ↦ ε r.castSucc ≠ ε r.succ) : Set (Fin k)) := by
        ext r; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
          true_and, Δ, DefinableSet.mem_sup, DefinableSet.mem_sdiff]
        have hc := (mem_atom ε a).mp ha r.castSucc; have hs := (mem_atom ε a).mp ha r.succ
        cases h₁ : ε r.castSucc <;> cases h₂ : ε r.succ <;> simp_all
      have hcard_le : (Finset.univ.filter fun r : Fin k ↦ ε r.castSucc ≠ ε r.succ).card ≤ N := by
        rw [← Set.ncard_coe_finset, ← hset_eq]; exact halt a
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard_le) (μ.apply_nonneg (atom ε))
  rw [Finset.sum_congr rfl fun r _ ↦ hΔ_decomp r, Finset.sum_comm]
  refine (Finset.sum_le_sum fun ε _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, hsum_atoms, one_mul])
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; exact hterm_bound ε
end Calculus
end KeislerMeasure

section AlternationAndConvergence
variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}
private def parityTarget (η : Bool) (r : ℕ) : Bool := if r % 2 = 0 then η else !η

private lemma parityTarget_succ (η : Bool) (r : ℕ) :
    parityTarget η (r + 1) = !(parityTarget η r) := by
  dsimp only [parityTarget]; by_cases h : r % 2 = 0
  · simp [h, show (r + 1) % 2 ≠ 0 by omega]
  · simp [h, show (r + 1) % 2 = 0 by omega]

private def spacerBlocks (η : Bool) (u : ℕ → Bool) : ℕ → List ℕ
  | 0 => []
  | m + 1 =>
    let prev := spacerBlocks η u m
    if parityTarget η prev.length = u m then prev ++ [2 * m + 1] else prev ++ [2 * m, 2 * m + 1]

private lemma spacerBlocks_spec (η : Bool) (u : ℕ → Bool) :
    ∀ m : ℕ, m ≤ (spacerBlocks η u m).length ∧ (spacerBlocks η u m).length ≤ 2 * m ∧
      (∀ x ∈ spacerBlocks η u m, x < 2 * m) ∧ (spacerBlocks η u m).Pairwise (· < ·)
  | 0 => by simp [spacerBlocks]
  | m + 1 => by
      obtain ⟨hlo, hhi, hlt, hp⟩ := spacerBlocks_spec η u m
      dsimp only [spacerBlocks]; split_ifs
      · refine ⟨by simp; omega, by simp; omega, fun x hx ↦ ?_, List.pairwise_append.mpr
          ⟨hp, List.pairwise_singleton _ _, fun x hx y hy ↦ by
            rw [List.mem_singleton.mp hy]; have := hlt x hx; omega⟩⟩
        rcases List.mem_append.mp hx with hx | hx
        · have := hlt x hx; omega
        · rw [List.mem_singleton.mp hx]; omega
      · refine ⟨by simp; omega, by simp; omega, fun x hx ↦ ?_, List.pairwise_append.mpr
          ⟨hp, by simp, fun x hx y hy ↦ ?_⟩⟩
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with hx | rfl | rfl <;> [have := hlt x hx; skip; skip] <;> omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          have := hlt x hx; rcases hy with rfl | rfl <;> omega

private lemma exists_spacer_selection (η : Bool) (d : ℕ) (u : ℕ → Bool) :
    ∃ g : Fin (2 * d) → Fin (4 * d), StrictMono g ∧
      ∀ m : Fin d, ∃ r : Fin (2 * d),
        (g r).val = 2 * m.val + 1 ∧ parityTarget η r.val = u m.val := by
  have hpref_le : ∀ {k m : ℕ}, k ≤ m → spacerBlocks η u k <+: spacerBlocks η u m := by
    intro k m hkm; induction hkm with
    | refl => exact List.prefix_rfl
    | @step _ _ ih => refine ih.trans ?_; dsimp only [spacerBlocks]; split_ifs <;> simp
  let L := spacerBlocks η u (2 * d)
  obtain ⟨hlen, -, hltL, hpL⟩ := spacerBlocks_spec η u (2 * d)
  let g : Fin (2 * d) → Fin (4 * d) := fun r ↦ ⟨L[r.val]'(r.isLt.trans_le hlen),
    (hltL _ (List.getElem_mem (r.isLt.trans_le hlen))).trans_eq (by ring)⟩
  refine ⟨g, fun r₁ r₂ hr ↦ List.pairwise_iff_getElem.mp hpL r₁.val r₂.val
    (r₁.isLt.trans_le hlen) (r₂.isLt.trans_le hlen) hr, fun m ↦ ?_⟩
  let prev := spacerBlocks η u m.val
  have hprev_hi : prev.length ≤ 2 * m.val := (spacerBlocks_spec η u m.val).2.1
  have hpref : spacerBlocks η u (m.val + 1) <+: L := hpref_le (by omega)
  by_cases hpar : parityTarget η prev.length = u m.val
  · have hstep : spacerBlocks η u (m.val + 1) = prev ++ [2 * m.val + 1] := by
      simp [spacerBlocks, prev, hpar]
    exact ⟨⟨prev.length, by omega⟩, by
      dsimp only [g]; rw [← hpref.getElem (by rw [hstep]; simp)]; simp [hstep], hpar⟩
  · have hpar' : parityTarget η (prev.length + 1) = u m.val := by
      rw [parityTarget_succ]
      cases hp : parityTarget η prev.length <;> cases hu : u m.val <;> simp_all
    have hstep : spacerBlocks η u (m.val + 1) = prev ++ [2 * m.val, 2 * m.val + 1] := by
      simp [spacerBlocks, prev, hpar]
    exact ⟨⟨prev.length + 1, by omega⟩, by
      dsimp only [g]; rw [← hpref.getElem (by rw [hstep]; simp)]; simp [hstep], hpar'⟩

/-- **Shelah's Indiscernible Alternation Bound**: if `β` is finite, `1 ≤ d`, and `φ(x; y)` shatters
no `d`-set in `M`, then along any `∅`-indiscernible sequence `a : I → α → M` indexed by an infinite
linear order `I`, no `b : β → M` and strictly monotone `f : Fin (2 * d) → I` can alternate
`φ(a (f r); b)` across all `2 * d - 1` adjacent steps. -/
theorem Formula.not_forall_alternating_of_not_hasShatteredSetOfCard [Finite β]
    {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] {d : ℕ} (hd : 1 ≤ d)
    (hshat : ¬ φ.HasShatteredSetOfCard M d) {I : Type u₃} [LinearOrder I] [Infinite I]
    {a : I → α → M} (ha : L.IsIndiscernibleSeq (∅ : Set M) a) (b : β → M)
    {f : Fin (2 * d) → I} (hf : StrictMono f) :
    ¬ ∀ (r : ℕ) (hr : r + 1 < 2 * d),
      (φ.Realize (Sum.elim (a (f ⟨r, by omega⟩)) b) ↔
        ¬ φ.Realize (Sum.elim (a (f ⟨r + 1, hr⟩)) b)) := by
  classical
  intro halt
  let η : Bool := decide (φ.Realize (Sum.elim (a (f ⟨0, by omega⟩)) b))
  have hpar_f : ∀ (r : ℕ) (hr : r < 2 * d),
      φ.Realize (Sum.elim (a (f ⟨r, hr⟩)) b) ↔ parityTarget η r = true := by
    intro r; induction r with
    | zero => intro _; simp [parityTarget, η]
    | succ r ih =>
      intro hr1; have hflip := halt r hr1; have ih_r := ih (by omega); rw [parityTarget_succ]
      cases hp : parityTarget η r
      · rw [hp] at ih_r; simp only [Bool.not_false, iff_true]
        exact Decidable.byContradiction fun hn ↦ Bool.false_ne_true (ih_r.mp (hflip.mpr hn))
      · rw [hp] at ih_r; simp only [Bool.not_true, Bool.false_eq_true, iff_false]
        exact hflip.mp (ih_r.mpr rfl)
  let emb : Fin (4 * d) ↪o I :=
    ((Finset.range (4 * d)).map (Infinite.natEmbedding I)).orderEmbOfFin (by simp)
  let oddElem : Fin d → α → M := fun m ↦ a (emb ⟨2 * m.val + 1, by omega⟩)
  let θ : Fin (2 * d) → L.Formula ((Fin (2 * d) × α) ⊕ β) := fun r ↦
    (if parityTarget η r.val then φ else ∼φ).relabel (Sum.map (fun x : α ↦ (r, x)) id)
  let ψ : L[[(∅ : Set M)]].Formula (Fin (2 * d) × α) :=
    (L.lhomWithConstants (∅ : Set M)).onFormula ((Formula.iInf θ).iExs β)
  have hψ_iff : ∀ w : Fin (2 * d) × α → M,
      ψ.Realize w ↔ ∃ y : β → M, ∀ r : Fin (2 * d),
        (φ.Realize (Sum.elim (fun x ↦ w (r, x)) y) ↔ parityTarget η r.val = true) := fun w ↦ by
    simp only [ψ, LHom.realize_onFormula, Formula.realize_iExs, Formula.realize_iInf, θ,
      Formula.realize_relabel]
    refine exists_congr fun y ↦ forall_congr' fun r ↦ ?_
    have hmap : Sum.elim w y ∘ Sum.map (fun x : α ↦ (r, x)) id =
        Sum.elim (fun x ↦ w (r, x)) y := by ext (x | z) <;> rfl
    rw [hmap]; cases parityTarget η r.val <;> simp
  have hψ_f : ψ.Realize (fun p ↦ a (f p.1) p.2) :=
    (hψ_iff _).mpr ⟨b, fun r ↦ hpar_f r.val r.isLt⟩
  have hex_b : ∀ ε : Fin d → Bool, ∃ y : β → M,
      ∀ m : Fin d, φ.Realize (Sum.elim (oddElem m) y) ↔ ε m = true := fun ε ↦ by
    obtain ⟨g, hg_mono, hg_pos⟩ :=
      exists_spacer_selection η d fun m ↦ if hm : m < d then ε ⟨m, hm⟩ else false
    have hψ_tg :=
      (isIndiscernibleSeq_iff.mp ha (2 * d) f (emb ∘ g) hf (emb.strictMono.comp hg_mono) ψ).mp hψ_f
    obtain ⟨y, hy⟩ := (hψ_iff _).mp hψ_tg; refine ⟨y, fun m ↦ ?_⟩
    obtain ⟨r, hgr, hpr⟩ := hg_pos m
    rw [show oddElem m = a (emb (g r)) from congrArg (fun idx ↦ a (emb idx)) (Fin.ext hgr).symm]
    exact (hy r).trans (by rw [hpr]; simp [m.isLt])
  choose b_fam hb_fam using hex_b
  exact hshat (hasShatteredSetOfCard_of_bit_family oddElem b_fam fun m ε ↦ hb_fam ε m)

private lemma exists_alternating_subseq_of_flip_card (P : ℕ → Prop) [DecidablePred P] :
    ∀ (k m : ℕ), m ≤ ((Finset.range k).filter fun r ↦ decide (¬ (P r ↔ P (r + 1)))).card →
      ∃ f : Fin (m + 1) → ℕ, StrictMono f ∧ f (Fin.last m) ≤ k ∧ (P (f (Fin.last m)) ↔ P k) ∧
        ∀ (r : ℕ) (hr : r + 1 < m + 1), (P (f ⟨r, by omega⟩) ↔ ¬ P (f ⟨r + 1, hr⟩))
  | 0, m, hm => by
      simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.le_zero] at hm
      subst hm; exact ⟨fun _ ↦ 0, fun _ _ hij ↦ absurd (Fin.ext (by omega)) hij.ne, le_rfl,
        Iff.rfl, fun _ hr ↦ by omega⟩
  | k + 1, m, hm => by
      have hk_notMem : k ∉ (Finset.range k).filter fun r ↦ decide (¬ (P r ↔ P (r + 1))) :=
        fun hkF ↦ (Finset.mem_range.mp (Finset.mem_filter.mp hkF).1).false
      by_cases hflip : ¬ (P k ↔ P (k + 1))
      · rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left (decide_eq_true hflip),
          Finset.card_insert_of_notMem hk_notMem] at hm
        cases m with
        | zero => exact ⟨fun _ ↦ k + 1, fun _ _ hij ↦ absurd (Fin.ext (by omega)) hij.ne, le_rfl,
            Iff.rfl, fun _ hr ↦ by omega⟩
        | succ m' =>
          obtain ⟨f', hf'_mono, hf'_le, hf'_last, hf'_alt⟩ :=
            exists_alternating_subseq_of_flip_card P k m' (Nat.le_of_succ_le_succ hm)
          let f : Fin (m' + 2) → ℕ := Fin.snoc f' (k + 1)
          refine ⟨f, fun i j ↦ Fin.lastCases (fun hij ↦ absurd (Fin.le_last j) hij.not_ge)
            (fun i₀ ↦ Fin.lastCases (fun _ ↦ by
              simp only [f, Fin.snoc_castSucc, Fin.snoc_last]
              exact (hf'_mono.monotone (Fin.le_last i₀)).trans_lt (Nat.lt_succ_of_le hf'_le))
              (fun _ hij ↦ by
                simp only [f, Fin.snoc_castSucc]
                exact hf'_mono (Fin.castSucc_lt_castSucc_iff.mp hij)) j) i,
            by simp [f], by simp [f], fun r hr ↦ ?_⟩
          by_cases hrm : r < m'
          · have h1 : (⟨r, by omega⟩ : Fin (m' + 2)) = Fin.castSucc ⟨r, by omega⟩ := rfl
            have h2 : (⟨r + 1, hr⟩ : Fin (m' + 2)) = Fin.castSucc ⟨r + 1, by omega⟩ := rfl
            rw [h1, h2]; simp only [f, Fin.snoc_castSucc]; exact hf'_alt r (by omega)
          · obtain rfl : r = m' := by omega
            have h1 : (⟨r, by omega⟩ : Fin (r + 2)) = Fin.castSucc (Fin.last r) := rfl
            have h2 : (⟨r + 1, hr⟩ : Fin (r + 2)) = Fin.last (r + 1) := rfl
            rw [h1, h2]; simp only [f, Fin.snoc_castSucc, Fin.snoc_last]
            exact ⟨fun hp hp1 ↦ hflip ⟨fun _ ↦ hp1, fun _ ↦ hf'_last.mp hp⟩,
              fun hnp1 ↦ hf'_last.mpr (Decidable.byContradiction fun hnk ↦
                hflip ⟨fun hk ↦ absurd hk hnk, fun hk1 ↦ absurd hk1 hnp1⟩)⟩
      · rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right (by simp [hflip])] at hm
        obtain ⟨f, hf_mono, hf_le, hf_last, hf_alt⟩ :=
          exists_alternating_subseq_of_flip_card P k m hm
        exact ⟨f, hf_mono, hf_le.trans (Nat.le_succ k),
          hf_last.trans (Decidable.of_not_not hflip), hf_alt⟩

/-- **Bounded Total Variation and Convergence of Global Keisler Measures**: if `α` is finite and
`φ(x; y)` is `NIP` in `M`, then for every global Keisler measure `μ` on
`L.DefinableSet Set.univ α` and every `∅`-indiscernible sequence `b : ℕ → β → M`, the sequence
`n ↦ μ ⟨φ.fiber M (b n), φ.definable_fiber (b n)⟩` has uniformly bounded total variation and
converges to a limit in `Set.Icc (0 : ℝ) 1`. -/
theorem KeislerMeasure.bounded_variation_and_tendsto_fiber_of_isNIPIn [Finite α]
    {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] (hnip : φ.IsNIPIn M)
    (μ : L.KeislerMeasure (Set.univ : Set M) α) {b : ℕ → β → M}
    (hb : L.IsIndiscernibleSeq (∅ : Set M) b) :
    (∃ B : ℝ, ∀ k : ℕ, ∑ r ∈ Finset.range k,
        |μ ⟨φ.fiber M (b r), φ.definable_fiber (b r)⟩ -
          μ ⟨φ.fiber M (b (r + 1)), φ.definable_fiber (b (r + 1))⟩| ≤ B) ∧
    (∃ c ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun n ↦ μ ⟨φ.fiber M (b n), φ.definable_fiber (b n)⟩)
        Filter.atTop (nhds c)) := by
  classical
  have hbv : ∃ B : ℝ, ∀ k : ℕ, ∑ r ∈ Finset.range k,
      |μ ⟨φ.fiber M (b r), φ.definable_fiber (b r)⟩ -
        μ ⟨φ.fiber M (b (r + 1)), φ.definable_fiber (b (r + 1))⟩| ≤ B := by
    rcases hnip with ⟨d₀, hd₀⟩; let d := 2 ^ max d₀ 1
    have hd_ge_two : 2 ≤ d := by
      simpa [d] using Nat.pow_le_pow_right (by omega) (le_max_right d₀ 1)
    have hopp_shat : ¬ φ.opp.HasShatteredSetOfCard M d :=
      Formula.not_hasShatteredSetOfCard_opp_two_pow fun h ↦ hd₀ (h.mono (le_max_left d₀ 1))
    refine ⟨((2 * d - 2 : ℕ) : ℝ), fun k ↦ ?_⟩
    let D : Fin (k + 1) → L.DefinableSet (Set.univ : Set M) α :=
      fun i ↦ ⟨φ.fiber M (b i.val), φ.definable_fiber (b i.val)⟩
    have halt_bound : ∀ a : α → M,
        {r : Fin k | a ∈ (D r.castSucc \ D r.succ) ⊔ (D r.succ \ D r.castSucc)}.ncard ≤
          2 * d - 2 := fun a ↦ by
      by_contra hgt
      have hge : 2 * d - 1 ≤
          {r : Fin k | a ∈ (D r.castSucc \ D r.succ) ⊔ (D r.succ \ D r.castSucc)}.ncard := by omega
      let P : ℕ → Prop := fun n ↦ φ.opp.Realize (Sum.elim (b n) a)
      have hmem_D : ∀ n : Fin (k + 1), a ∈ D n ↔ P n.val := fun n ↦ by
        change a ∈ φ.fiber M (b n.val) ↔ φ.opp.Realize (Sum.elim (b n.val) a)
        rw [Formula.realize_opp, Formula.mem_fiber_iff]
      let S_fin : Finset (Fin k) := Finset.univ.filter fun r : Fin k ↦
        a ∈ (D r.castSucc \ D r.succ) ⊔ (D r.succ \ D r.castSucc)
      have hmap_eq : S_fin.map ⟨Fin.val, Fin.val_injective⟩ =
          (Finset.range k).filter fun r ↦ decide (¬ (P r ↔ P (r + 1))) := by
        ext r; simp only [Finset.mem_map, S_fin, Finset.mem_filter, Finset.mem_univ, true_and,
          DefinableSet.mem_sup, DefinableSet.mem_sdiff, hmem_D, Fin.val_castSucc, Fin.val_succ,
          Function.Embedding.coeFn_mk, Finset.mem_range, decide_eq_true_iff]
        exact ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ ⟨i.isLt, by tauto⟩,
          fun ⟨hrk, hfl⟩ ↦ ⟨⟨r, hrk⟩, by tauto, rfl⟩⟩
      rw [show {r : Fin k | a ∈ (D r.castSucc \ D r.succ) ⊔ (D r.succ \ D r.castSucc)} =
          (S_fin : Set (Fin k)) by ext r; simp [S_fin], Set.ncard_coe_finset,
        ← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap_eq] at hge
      obtain ⟨f, hf_mono, -, -, hf_alt⟩ :=
        exists_alternating_subseq_of_flip_card P k (2 * d - 1) hge
      exact φ.opp.not_forall_alternating_of_not_hasShatteredSetOfCard (by omega : 1 ≤ d)
        hopp_shat hb a (f := fun i ↦ f ⟨i.val, by omega⟩)
        (fun i j hij ↦ hf_mono (show (⟨i.val, by omega⟩ : Fin _) < ⟨j.val, by omega⟩ from hij))
        fun r hr ↦ hf_alt r (by omega)
    have hbound := μ.sum_abs_sub_le_of_alternation_bound D halt_bound
    rw [show (∑ r ∈ Finset.range k,
        |μ ⟨φ.fiber M (b r), φ.definable_fiber (b r)⟩ -
          μ ⟨φ.fiber M (b (r + 1)), φ.definable_fiber (b (r + 1))⟩|) =
        ∑ r : Fin k, |μ (D r.castSucc) - μ (D r.succ)| from (Fin.sum_univ_eq_sum_range _ k).symm]
    exact hbound.1.trans hbound.2
  refine ⟨hbv, ?_⟩
  rcases hbv with ⟨B, hB⟩
  let x : ℕ → ℝ := fun n ↦ μ ⟨φ.fiber M (b n), φ.definable_fiber (b n)⟩
  have hsum_diff : Summable (fun r : ℕ ↦ x (r + 1) - x r) :=
    (summable_of_sum_range_le (c := B) (fun _ ↦ abs_nonneg _) fun k ↦ by
      simpa [x, abs_sub_comm] using hB k).of_abs
  let c : ℝ := x 0 + ∑' r : ℕ, (x (r + 1) - x r)
  have htend : Filter.Tendsto x Filter.atTop (nhds c) := by
    have htel := tendsto_const_nhds (x := x 0).add hsum_diff.hasSum.tendsto_sum_nat
    have heq : (fun k : ℕ ↦ x 0 + ∑ r ∈ Finset.range k, (x (r + 1) - x r)) = x :=
      funext fun k ↦ by rw [Finset.sum_range_sub, add_sub_cancel]
    rwa [heq] at htel
  exact ⟨c, isClosed_Icc.mem_of_tendsto htend
    (Filter.Eventually.of_forall fun _ ↦ ⟨μ.apply_nonneg _, μ.le_one _⟩), htend⟩
end AlternationAndConvergence

/-! ### 4. Separation Witnesses -/

section SeparationWitnesses
/-- In `(ℤ, ≤)`, the order formula `x ≤ y` shatters no `2`-element subset. -/
theorem not_hasShatteredSetOfCard_leFormula_int_two :
    ¬ @Formula.HasShatteredSetOfCard Language.order Unit Unit leFormula ℤ
      (Language.orderStructure ℤ) 2 := by
  let _ : Language.order.Structure ℤ := Language.orderStructure ℤ
  rintro ⟨S, hcard, hshat⟩
  obtain ⟨u₀, u₁, hne, rfl⟩ := Finset.card_eq_two.mp hcard
  have hne_val : u₀ () ≠ u₁ () := fun h ↦ hne (funext fun _ ↦ h)
  have cut_impossible : ∀ {x y : Unit → ℤ}, x ∈ ({u₀, u₁} : Finset (Unit → ℤ)) →
      y ∈ ({u₀, u₁} : Finset (Unit → ℤ)) → x () < y () → False := fun hx hy hlt ↦ by
    obtain ⟨b, hb⟩ := hshat { _ } (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr hy))
    have hy_in : _ ∈ (({u₀, u₁} : Finset (Unit → ℤ)) : Set (Unit → ℤ)) ∩
        leFormula.fiber ℤ b := hb.symm ▸ Set.mem_singleton _
    have hy_le := (realize_leFormula_int _).mp ((Formula.mem_fiber_iff leFormula b).mp hy_in.2)
    have hx_in : _ ∈ (({u₀, u₁} : Finset (Unit → ℤ)) : Set (Unit → ℤ)) ∩
        leFormula.fiber ℤ b :=
      ⟨Finset.mem_coe.mpr hx, (Formula.mem_fiber_iff leFormula b).mpr
        ((realize_leFormula_int _).mpr (hlt.le.trans hy_le))⟩
    rw [hb, Set.mem_singleton_iff] at hx_in; exact hlt.ne (congrFun hx_in ())
  rcases lt_or_gt_of_ne hne_val with hlt | hgt
  · exact cut_impossible (x := u₀) (y := u₁) (by simp) (by simp) hlt
  · exact cut_impossible (x := u₁) (y := u₀) (by simp) (by simp) hgt

/-- In `(ℤ, ≤)`, the order formula `x ≤ y` is `NIP` (yet unstable). -/
theorem isNIPIn_leFormula_int :
    @Formula.IsNIPIn Language.order Unit Unit leFormula ℤ (Language.orderStructure ℤ) :=
  ⟨2, not_hasShatteredSetOfCard_leFormula_int_two⟩

/-- Nontrivial separation witness: on `ℤ`, `leFormula` (`x ≤ y`) is `NIP` yet unstable. -/
theorem exists_nontrivial_isNIPIn_and_not_isStableIn :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.order.Structure M)
      (φ : Language.order.Formula (Unit ⊕ Unit)), φ.IsNIPIn M ∧ ¬ φ.IsStableIn M :=
  ⟨ℤ, inferInstance, Language.orderStructure ℤ, leFormula,
    isNIPIn_leFormula_int, not_isStableIn_leFormula_int⟩

/-- Relation symbol family for `bitLanguage`, consisting of a single binary relation `bit`. -/
inductive BitRel : ℕ → Type
  /-- The unique binary relation symbol of `bitLanguage`. -/
  | bit : BitRel 2
  deriving DecidableEq

/-- The relational first-order language with a single binary relation symbol `BitRel.bit`. -/
def bitLanguage : Language.{0, 0} := ⟨fun _ ↦ Empty, BitRel⟩

/-- Definitional equality for `bitLanguage`. -/
theorem bitLanguage_def : bitLanguage = ⟨fun _ ↦ Empty, BitRel⟩ := rfl

/-- The `bitLanguage`-structure on `ℕ` interpreting `BitRel.bit(x, y)` as `(y / 2 ^ x) % 2 = 1`. -/
@[instance_reducible]
def natBitStructure : bitLanguage.Structure ℕ where
  funMap f := Empty.elim f
  RelMap {n} r v := match n, r with | 2, .bit => (v 1 / 2 ^ v 0) % 2 = 1

/-- The partitioned binary bit-membership formula `BitRel.bit(x; y)` in `bitLanguage`. -/
def bitFormula : bitLanguage.Formula (Unit ⊕ Unit) :=
  Relations.boundedFormula₂ BitRel.bit (Term.var (Sum.inl (Sum.inl ())))
    (Term.var (Sum.inl (Sum.inr ())))

/-- Definitional equality for `bitFormula`. -/
theorem bitFormula_def :
    bitFormula = Relations.boundedFormula₂ BitRel.bit (Term.var (Sum.inl (Sum.inl ())))
      (Term.var (Sum.inl (Sum.inr ()))) := rfl

/-- Realization of `bitFormula` in `(ℕ, bit)` tests the `x`-th binary bit of `y`. -/
@[simp, grind =] theorem realize_bitFormula_nat (v : Unit ⊕ Unit → ℕ) :
    @Formula.Realize bitLanguage ℕ natBitStructure (Unit ⊕ Unit) bitFormula v ↔
      (v (Sum.inr ()) / 2 ^ v (Sum.inl ())) % 2 = 1 := by
  let _ : bitLanguage.Structure ℕ := natBitStructure; exact Iff.rfl

/-- On `(ℕ, bit)`, `bitFormula` shatters `{0, …, d - 1}` for every `d : ℕ`. -/
theorem shatters_bitFormula_nat (d : ℕ) :
    @Formula.Shatters bitLanguage Unit Unit bitFormula ℕ natBitStructure
      (((Finset.range d).image fun i (_ : Unit) ↦ i) : Set (Unit → ℕ)) := by
  classical
  let _ : bitLanguage.Structure ℕ := natBitStructure
  intro U hU
  let idxSet : Finset ℕ := (Finset.range d).filter fun i ↦ (fun _ : Unit ↦ i) ∈ U
  let L : List ℕ := idxSet.sort (· ≤ ·)
  have hsum_eq : (L.map fun j ↦ 2 ^ j).sum = ∑ j ∈ idxSet, 2 ^ j := by
    rw [← idxSet.sort_toFinset (· ≤ ·), List.sum_toFinset _ (idxSet.sort_nodup (· ≤ ·))]
  have hbit_iff : ∀ i : ℕ, ((∑ j ∈ idxSet, 2 ^ j) / 2 ^ i) % 2 = 1 ↔ i ∈ idxSet := fun i ↦ by
    have htb : Nat.testBit (∑ j ∈ idxSet, 2 ^ j) i = true ↔
        ((∑ j ∈ idxSet, 2 ^ j) / 2 ^ i) % 2 = 1 := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    rw [← htb, ← Nat.mem_bitIndices, ← hsum_eq,
      Nat.bitIndices_sum_map_two_pow idxSet.sortedLT_sort, idxSet.mem_sort]
  refine ⟨fun _ ↦ ∑ j ∈ idxSet, 2 ^ j, Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_range,
    Formula.mem_fiber_iff, realize_bitFormula_nat, Sum.elim_inl, Sum.elim_inr, hbit_iff, idxSet,
    Finset.mem_filter]
  refine ⟨?_, fun hxU ↦ ?_⟩
  · rintro ⟨⟨i, _, rfl⟩, _, hxU⟩; exact hxU
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp (hU hxU)) with ⟨i, hi_mem, rfl⟩
    exact ⟨⟨i, Finset.mem_range.mp hi_mem, rfl⟩, Finset.mem_range.mp hi_mem, hxU⟩

/-- On `(ℕ, bit)`, `bitFormula` has the independence property (`IP`). -/
theorem hasIPIn_bitFormula_nat :
    @Formula.HasIPIn bitLanguage Unit Unit bitFormula ℕ natBitStructure := fun d ↦ by
  let _ : bitLanguage.Structure ℕ := natBitStructure
  refine ⟨(Finset.range d).image fun i (_ : Unit) ↦ i, ?_, shatters_bitFormula_nat d⟩
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrFun h ()), Finset.card_range]

/-- On `(ℕ, bit)`, `bitFormula` is not `NIP`. -/
theorem not_isNIPIn_bitFormula_nat :
    ¬ @Formula.IsNIPIn bitLanguage Unit Unit bitFormula ℕ natBitStructure := by
  let _ : bitLanguage.Structure ℕ := natBitStructure
  rw [Formula.isNIPIn_iff_not_hasIPIn, not_not]; exact hasIPIn_bitFormula_nat

/-- Negative `[Nontrivial]` witness: on `ℕ`, `bitFormula` has `IP` (is not `NIP`). -/
theorem exists_nontrivial_not_isNIPIn :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nontrivial M) (_ : L.Structure M)
      (φ : L.Formula (Unit ⊕ Unit)), ¬ φ.IsNIPIn M :=
  ⟨bitLanguage, ℕ, inferInstance, natBitStructure, bitFormula, not_isNIPIn_bitFormula_nat⟩
end SeparationWitnesses

end FirstOrder.Language
