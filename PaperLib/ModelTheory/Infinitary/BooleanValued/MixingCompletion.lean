module

public import PaperLib.ModelTheory.Infinitary.BooleanValued.Semantics

import Mathlib.Basic.Finite.Sum

/-!
# Universe Lifting, Partitions of Unity, and the Mixing Completion of Boolean-Valued Models

This module develops universe lifting for Tarski and Boolean-valued structures, Boolean partitions
of unity with finite refinements, and the mixing completion (sheafification) of Boolean-valued
models over relational $\omega$-signatures:

1. **Universe lifting (`TarskiStructure.uliftM`, `BVStructure.uliftB`, `BVStructure.uliftM`,
   `BVStructure.ulift`)**: lifting `B` along `ULift.{v'}` and `M` along `ULift.{w'}` preserves
   formula/sentence evaluation, `HasMixing`, `IsFullFor`, and `IsFull`, yielding universe transport
   for `IsWeaklyBVSatisfiable`, `IsBVSatisfiable`, `IsShSatisfiable`, `IsTarskiSatisfiable`,
   `ModelsBVM`, `ModelsSh`, `EquivBVM`, and `EquivSh`.
2. **Partitions of unity (`PartitionOfUnity`)**: pairwise disjoint subsets `parts : Set B` of
   nonzero elements with `sSup parts = ⊤`, including `PartitionOfUnity.top`, binary and finite
   refinements (`PartitionOfUnity.refine`, `PartitionOfUnity.refineFin`), and partition
   distributivity `⨆ a : P.parts, (a : B) ⊓ f a = ⨅ a : P.parts, (a : B) ⇨ f a`.
3. **Mixing completion (`MixElem`, `BVStructure.MixCompletion`)**: for `hL : L.IsOmegaSig` and
   `ℳ : BVStructure L B M`, `BVStructure.MixCompletion hL ℳ` on `MixElem B M` satisfies `HasMixing`
   (hence `IsFull`), embeds `M` via `BVStructure.MixCompletion.of ℳ`, and preserves truth values of
   all $\mathrm{L}_{\infty\omega}$-formulas and sentences (`MixCompletion.eval_of`,
   `MixCompletion.evalSentence_eq`).
4. **Concrete separating witness**: `twoCoordNonMixingBV` over `natBinRelSig` valued in
   `Fin 2 → Bool` fails `HasMixing`, while its `MixCompletion` satisfies `HasMixing` and preserves
   all $\mathrm{L}_{\infty\omega}$-sentence truth values.
5. **Open non-mixing conjecture (`NonMixingSatisfiableTheoryConjecture`)**: canonical `Prop`
   asserting the existence of a relational $\omega$-signature `L` and a Boolean-satisfiable
   $\mathrm{L}_{\infty\infty}$-theory `T` that admits no mixing model, together with
   `NonMixingSatisfiableTheoryConjecture.exists_not_isInLInfOmega` showing any witness must leave
   $\mathrm{L}_{\infty\omega}$.

## Main declarations

- `InfinitaryLogic.instBooleanAlgebraULift`, `InfinitaryLogic.instCompleteBooleanAlgebraULift`
- `InfinitaryLogic.TarskiStructure.uliftM`, `InfinitaryLogic.BVStructure.uliftB`,
  `InfinitaryLogic.BVStructure.uliftM`, `InfinitaryLogic.BVStructure.ulift`
- `InfinitaryLogic.IsWeaklyBVSatisfiable.ulift`, `InfinitaryLogic.IsBVSatisfiable.ulift`,
  `InfinitaryLogic.IsShSatisfiable.ulift`, `InfinitaryLogic.IsTarskiSatisfiable.ulift`,
  `InfinitaryLogic.ModelsBVM.of_ulift`, `InfinitaryLogic.ModelsSh.of_ulift`
- `InfinitaryLogic.PartitionOfUnity`, `InfinitaryLogic.PartitionOfUnity.top`,
  `InfinitaryLogic.PartitionOfUnity.refine`, `InfinitaryLogic.PartitionOfUnity.refineFin`,
  `InfinitaryLogic.PartitionOfUnity.iSup_inf_eq_iInf_himp`
- `InfinitaryLogic.MixElem`, `InfinitaryLogic.BVStructure.MixCompletion`,
  `InfinitaryLogic.BVStructure.MixCompletion.of`,
  `InfinitaryLogic.BVStructure.MixCompletion.hasMixing`,
  `InfinitaryLogic.BVStructure.MixCompletion.eval_of`,
  `InfinitaryLogic.BVStructure.MixCompletion.evalSentence_eq`
- `InfinitaryLogic.IsBVSatisfiable.isShSatisfiable_of_isOmegaSig`,
  `InfinitaryLogic.modelsBVM_iff_modelsSh_of_isOmegaSig`
- `InfinitaryLogic.twoCoordNonMixingBV`, `InfinitaryLogic.not_hasMixing_twoCoordNonMixingBV`,
  `InfinitaryLogic.hasMixing_mixCompletion_twoCoordNonMixingBV`
- `InfinitaryLogic.NonMixingSatisfiableTheoryConjecture`,
  `InfinitaryLogic.nonMixingSatisfiableTheoryConjecture_def`,
  `InfinitaryLogic.nonMixingSatisfiableTheoryConjecture_iff`,
  `InfinitaryLogic.NonMixingSatisfiableTheoryConjecture.exists_not_isInLInfOmega`

## Source correspondence

- Literature: John L. Bell, *Set Theory: Boolean-Valued Models and Independence Proofs*
  (Oxford University Press, 2005); Michael P. Fourman and Dana S. Scott, "Sheaves and logic", in
  *Applications of Sheaves*, Lecture Notes in Mathematics 753 (Springer, 1979), 302–401.
-/

@[expose] public section

universe u v v' w w'

namespace InfinitaryLogic

/-! ### Scoped complete Boolean algebra instances on `ULift` -/

/-- Coordinatewise Heyting implication on `ULift.{v'} B`. -/
scoped instance instHImpULift {B : Type v} [HImp B] : HImp (ULift.{v'} B) where
  himp x y := ULift.up (x.down ⇨ y.down)

@[scoped simp] theorem up_himp_ulift {B : Type v} [HImp B] (a b : B) :
    ULift.up.{v'} (a ⇨ b) = ULift.up a ⇨ ULift.up b := rfl

@[scoped simp] theorem down_himp_ulift {B : Type v} [HImp B] (a b : ULift.{v'} B) :
    (a ⇨ b).down = a.down ⇨ b.down := rfl

/-- Coordinatewise `BooleanAlgebra` structure on `ULift.{v'} B` without diamonds. -/
scoped instance instBooleanAlgebraULift {B : Type v} [BooleanAlgebra B] :
    BooleanAlgebra (ULift.{v'} B) :=
  ULift.down_injective.booleanAlgebra _ .rfl .rfl ULift.down_sup ULift.down_inf
    ULift.down_top ULift.down_bot ULift.down_compl ULift.down_sdiff down_himp_ulift

/-- Coordinatewise `CompleteBooleanAlgebra` structure on `ULift.{v'} B` without diamonds. -/
scoped instance instCompleteBooleanAlgebraULift {B : Type v} [CompleteBooleanAlgebra B] :
    CompleteBooleanAlgebra (ULift.{v'} B) where
  __ := ULift.instCompleteLattice
  __ := instBooleanAlgebraULift

/-- Nontriviality lifts along `ULift.{v'}`. -/
scoped instance instNontrivialULift {α : Type v} [Nontrivial α] : Nontrivial (ULift.{v'} α) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne α
  ⟨⟨ULift.up x, ULift.up y, fun h ↦ hxy (congrArg ULift.down h)⟩⟩

/-! ### Part 1: Universe lifting and transport for `TarskiStructure` and `BVStructure` -/

namespace TarskiStructure

variable {L : RelSignature.{u}} {M : Type w}

/-- Lift the carrier of a `TarskiStructure` from `M : Type w` to `ULift.{w'} M`. -/
def uliftM (ℳ : TarskiStructure L M) : TarskiStructure L (ULift.{w'} M) where
  nonempty := let ⟨m⟩ := ℳ.nonempty; ⟨ULift.up m⟩
  relMap R xs := ℳ.relMap R (fun i ↦ (xs i).down)
  constMap c := ULift.up (ℳ.constMap c)

@[simp, grind =] theorem uliftM_relMap (ℳ : TarskiStructure L M) (R : L.Rel)
    (xs : L.arity R → ULift.{w'} M) :
    (ℳ.uliftM : TarskiStructure L (ULift.{w'} M)).relMap R xs ↔
      ℳ.relMap R (fun i ↦ (xs i).down) := Iff.rfl

@[simp, grind =] theorem uliftM_constMap (ℳ : TarskiStructure L M) (c : L.Const) :
    (ℳ.uliftM : TarskiStructure L (ULift.{w'} M)).constMap c = ULift.up (ℳ.constMap c) := rfl

@[simp, grind =] theorem evalTerm_uliftM (ℳ : TarskiStructure L M) {V : Type u}
    (ρ : V → ULift.{w'} M) (t : InfTerm L V) :
    (ℳ.uliftM : TarskiStructure L (ULift.{w'} M)).evalTerm ρ t =
      ULift.up (ℳ.evalTerm (fun v ↦ (ρ v).down) t) := by cases t <;> rfl

/-- Tarski satisfaction in `ℳ.uliftM` agrees with satisfaction in `ℳ` via `ULift.down`. -/
@[simp] theorem realize_uliftM_iff (ℳ : TarskiStructure L M) {V : Type u} (φ : InfFormula L V)
    (ρ : V → ULift.{w'} M) :
    (ℳ.uliftM : TarskiStructure L (ULift.{w'} M)).Realize φ ρ ↔
      ℳ.Realize φ (fun v ↦ (ρ v).down) := by
  induction φ with
  | equal t₁ t₂ =>
    change (ℳ.uliftM : TarskiStructure L (ULift.{w'} M)).evalTerm ρ t₁ =
        (ℳ.uliftM : TarskiStructure L (ULift.{w'} M)).evalTerm ρ t₂ ↔
      ℳ.evalTerm (fun v ↦ (ρ v).down) t₁ = ℳ.evalTerm (fun v ↦ (ρ v).down) t₂
    simp
  | rel R ts =>
    change (ℳ.uliftM : TarskiStructure L (ULift.{w'} M)).relMap R
        (fun a ↦ (ℳ.uliftM : TarskiStructure L (ULift.{w'} M)).evalTerm ρ (ts a)) ↔
      ℳ.relMap R (fun a ↦ ℳ.evalTerm (fun v ↦ (ρ v).down) (ts a))
    simp
  | neg _ ih => exact not_congr (ih ρ)
  | conj _ _ ih => exact forall_congr' fun i ↦ ih i ρ
  | disj _ _ ih => exact exists_congr fun i ↦ ih i ρ
  | all B_ ψ ih =>
    change (∀ f : B_ → ULift.{w'} M,
        (ℳ.uliftM : TarskiStructure L (ULift.{w'} M)).Realize ψ (Sum.elim ρ f)) ↔
      ∀ f : B_ → M, ℳ.Realize ψ (Sum.elim (fun v ↦ (ρ v).down) f)
    refine ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
    · convert (ih (Sum.elim ρ (fun b ↦ ULift.up (f b)))).mp (h fun b ↦ ULift.up (f b)) using 1
      funext x; cases x <;> rfl
    · refine (ih (Sum.elim ρ f)).mpr ?_
      convert h (fun b ↦ (f b).down) using 1
      funext x; cases x <;> rfl
  | ex B_ ψ ih =>
    change (∃ f : B_ → ULift.{w'} M,
        (ℳ.uliftM : TarskiStructure L (ULift.{w'} M)).Realize ψ (Sum.elim ρ f)) ↔
      ∃ f : B_ → M, ℳ.Realize ψ (Sum.elim (fun v ↦ (ρ v).down) f)
    refine ⟨fun ⟨f, hf⟩ ↦ ⟨fun b ↦ (f b).down, ?_⟩, fun ⟨f, hf⟩ ↦ ⟨fun b ↦ ULift.up (f b), ?_⟩⟩
    · convert (ih (Sum.elim ρ f)).mp hf using 1
      funext x; cases x <;> rfl
    · refine (ih (Sum.elim ρ (fun b ↦ ULift.up (f b)))).mpr ?_
      convert hf using 1
      funext x; cases x <;> rfl

/-- Tarski sentence satisfaction is invariant under `TarskiStructure.uliftM`. -/
@[simp] theorem realizeSentence_uliftM_iff (ℳ : TarskiStructure L M) (φ : InfSentence L) :
    (ℳ.uliftM : TarskiStructure L (ULift.{w'} M)).RealizeSentence φ ↔ ℳ.RealizeSentence φ := by
  change (ℳ.uliftM : TarskiStructure L (ULift.{w'} M)).Realize φ PEmpty.elim ↔
    ℳ.Realize φ PEmpty.elim
  have h := realize_uliftM_iff.{u, w, w'} ℳ φ PEmpty.elim
  have hemp : (fun v : PEmpty.{u + 1} ↦ (PEmpty.elim v : ULift.{w'} M).down) = PEmpty.elim :=
    funext fun v ↦ v.elim
  rwa [hemp] at h

end TarskiStructure

namespace BVStructure

variable {L : RelSignature.{u}} {B : Type v} [CompleteBooleanAlgebra B] {M : Type w}

/-- Lift the Boolean algebra of truth values of a `BVStructure` from `B` to `ULift.{v'} B`. -/
def uliftB (ℳ : BVStructure L B M) : BVStructure L (ULift.{v'} B) M where
  nonempty := ℳ.nonempty
  eqVal x y := ULift.up (ℳ.eqVal x y)
  eqVal_refl x := ULift.down_injective (ℳ.eqVal_refl x)
  eqVal_symm x y := ULift.down_injective (ℳ.eqVal_symm x y)
  eqVal_trans x y z := ℳ.eqVal_trans x y z
  relVal R xs := ULift.up (ℳ.relVal R xs)
  relVal_congr R x y := by
    change ((⨅ i, ULift.up.{v'} (ℳ.eqVal (x i) (y i))).down) ⊓ ℳ.relVal R x ≤ ℳ.relVal R y
    rw [ULift.down_iInf]; exact ℳ.relVal_congr R x y
  constVal := ℳ.constVal

@[simp, grind =] theorem uliftB_eqVal (ℳ : BVStructure L B M) (x y : M) :
    (ℳ.uliftB : BVStructure L (ULift.{v'} B) M).eqVal x y = ULift.up (ℳ.eqVal x y) := rfl

@[simp, grind =] theorem uliftB_relVal (ℳ : BVStructure L B M) (R : L.Rel) (xs : L.arity R → M) :
    (ℳ.uliftB : BVStructure L (ULift.{v'} B) M).relVal R xs = ULift.up (ℳ.relVal R xs) := rfl

@[simp, grind =] theorem uliftB_constVal (ℳ : BVStructure L B M) (c : L.Const) :
    (ℳ.uliftB : BVStructure L (ULift.{v'} B) M).constVal c = ℳ.constVal c := rfl

@[simp, grind =] theorem evalTerm_uliftB (ℳ : BVStructure L B M) {V : Type u} (ρ : V → M)
    (t : InfTerm L V) :
    (ℳ.uliftB : BVStructure L (ULift.{v'} B) M).evalTerm ρ t = ℳ.evalTerm ρ t := by cases t <;> rfl

/-- Formula evaluation in `ℳ.uliftB` equals `ULift.up` of evaluation in `ℳ`. -/
@[simp] theorem eval_uliftB (ℳ : BVStructure L B M) {V : Type u} (φ : InfFormula L V) (ρ : V → M) :
    (ℳ.uliftB : BVStructure L (ULift.{v'} B) M).eval φ ρ = ULift.up (ℳ.eval φ ρ) := by
  induction φ with
  | equal _ _ => simp
  | rel _ _ => simp
  | neg _ ih => simp [ih]
  | conj _ _ ih => simp [ih, ULift.up_iInf]
  | disj _ _ ih => simp [ih, ULift.up_iSup]
  | all _ _ ih => simp [ih, ULift.up_iInf]
  | ex _ _ ih => simp [ih, ULift.up_iSup]

/-- Sentence evaluation in `ℳ.uliftB` equals `ULift.up` of sentence evaluation in `ℳ`. -/
@[simp] theorem evalSentence_uliftB (ℳ : BVStructure L B M) (φ : InfSentence L) :
    (ℳ.uliftB : BVStructure L (ULift.{v'} B) M).evalSentence φ = ULift.up (ℳ.evalSentence φ) :=
  ℳ.eval_uliftB φ PEmpty.elim

/-- `BVStructure.uliftB` preserves and reflects `HasMixing`. -/
@[simp] theorem hasMixing_uliftB_iff (ℳ : BVStructure L B M) :
    (ℳ.uliftB : BVStructure L (ULift.{v'} B) M).HasMixing ↔ ℳ.HasMixing := by
  refine ⟨fun h A hA τ ↦ ?_, fun h A hA τ ↦ ?_⟩
  · let A' : Set (ULift.{v'} B) := ULift.up '' A
    have hA' : A'.Pairwise Disjoint := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact disjoint_iff.mpr (ULift.down_injective
        (disjoint_iff.mp (hA ha hb fun h' ↦ hne (congrArg ULift.up h'))))
    have hmem : ∀ u : A', u.1.down ∈ A := by rintro ⟨_, a, ha, rfl⟩; exact ha
    obtain ⟨x, hx⟩ := h A' hA' (fun u ↦ τ ⟨u.1.down, hmem u⟩)
    exact ⟨x, fun a ↦ hx ⟨ULift.up a.1, a.1, a.2, rfl⟩⟩
  · let A' : Set B := ULift.down '' A
    have hA' : A'.Pairwise Disjoint := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact disjoint_iff.mpr (congrArg ULift.down
        (disjoint_iff.mp (hA ha hb fun h' ↦ hne (congrArg ULift.down h'))))
    have hmem : ∀ b : A', ULift.up.{v'} b.1 ∈ A := by rintro ⟨_, a, ha, rfl⟩; exact ha
    obtain ⟨x, hx⟩ := h A' hA' (fun b ↦ τ ⟨ULift.up b.1, hmem b⟩)
    exact ⟨x, fun a ↦ hx ⟨a.1.down, a.1, a.2, rfl⟩⟩

/-- `BVStructure.uliftB` preserves and reflects `IsFullFor`. -/
@[simp] theorem isFullFor_uliftB_iff (ℳ : BVStructure L B M) (κ lam : Cardinal.{u}) :
    (ℳ.uliftB : BVStructure L (ULift.{v'} B) M).IsFullFor κ lam ↔ ℳ.IsFullFor κ lam := by
  refine ⟨fun h _ _ φ hφ ρ ↦ ?_, fun h _ _ φ hφ ρ ↦ ?_⟩
  · obtain ⟨g, hg⟩ := h φ hφ ρ; rw [eval_uliftB, eval_uliftB] at hg
    exact ⟨g, congrArg ULift.down hg⟩
  · obtain ⟨g, hg⟩ := h φ hφ ρ; exact ⟨g, by rw [eval_uliftB, eval_uliftB, hg]⟩

/-- `BVStructure.uliftB` preserves and reflects `IsFull`. -/
@[simp] theorem isFull_uliftB_iff (ℳ : BVStructure L B M) :
    (ℳ.uliftB : BVStructure L (ULift.{v'} B) M).IsFull ↔ ℳ.IsFull := by
  refine ⟨fun h _ _ φ ρ ↦ ?_, fun h _ _ φ ρ ↦ ?_⟩
  · obtain ⟨g, hg⟩ := h φ ρ; rw [eval_uliftB, eval_uliftB] at hg
    exact ⟨g, congrArg ULift.down hg⟩
  · obtain ⟨g, hg⟩ := h φ ρ; exact ⟨g, by rw [eval_uliftB, eval_uliftB, hg]⟩

/-- Lift the carrier of a `BVStructure` from `M : Type w` to `ULift.{w'} M`. -/
def uliftM (ℳ : BVStructure L B M) : BVStructure L B (ULift.{w'} M) where
  nonempty := let ⟨m⟩ := ℳ.nonempty; ⟨ULift.up m⟩
  eqVal x y := ℳ.eqVal x.down y.down
  eqVal_refl x := ℳ.eqVal_refl x.down
  eqVal_symm x y := ℳ.eqVal_symm x.down y.down
  eqVal_trans x y z := ℳ.eqVal_trans x.down y.down z.down
  relVal R xs := ℳ.relVal R (fun i ↦ (xs i).down)
  relVal_congr R x y := ℳ.relVal_congr R (fun i ↦ (x i).down) (fun i ↦ (y i).down)
  constVal c := ULift.up (ℳ.constVal c)

@[simp, grind =] theorem uliftM_eqVal (ℳ : BVStructure L B M) (x y : ULift.{w'} M) :
    (ℳ.uliftM : BVStructure L B (ULift.{w'} M)).eqVal x y = ℳ.eqVal x.down y.down := rfl

@[simp, grind =] theorem uliftM_relVal (ℳ : BVStructure L B M) (R : L.Rel)
    (xs : L.arity R → ULift.{w'} M) :
    (ℳ.uliftM : BVStructure L B (ULift.{w'} M)).relVal R xs =
      ℳ.relVal R (fun i ↦ (xs i).down) := rfl

@[simp, grind =] theorem uliftM_constVal (ℳ : BVStructure L B M) (c : L.Const) :
    (ℳ.uliftM : BVStructure L B (ULift.{w'} M)).constVal c = ULift.up (ℳ.constVal c) := rfl

@[simp, grind =] theorem evalTerm_uliftM (ℳ : BVStructure L B M) {V : Type u}
    (ρ : V → ULift.{w'} M) (t : InfTerm L V) :
    (ℳ.uliftM : BVStructure L B (ULift.{w'} M)).evalTerm ρ t =
      ULift.up (ℳ.evalTerm (fun v ↦ (ρ v).down) t) := by cases t <;> rfl

/-- Formula evaluation in `ℳ.uliftM` coincides with evaluation in `ℳ` via `ULift.down`. -/
@[simp] theorem eval_uliftM (ℳ : BVStructure L B M) {V : Type u} (φ : InfFormula L V)
    (ρ : V → ULift.{w'} M) :
    (ℳ.uliftM : BVStructure L B (ULift.{w'} M)).eval φ ρ =
      ℳ.eval φ (fun v ↦ (ρ v).down) := by
  induction φ with
  | equal _ _ => simp
  | rel _ _ => simp
  | neg _ ih => simp [ih]
  | conj _ _ ih => simp [ih]
  | disj _ _ ih => simp [ih]
  | all _ _ ih =>
    simp only [eval_all, ih]
    refine le_antisymm (le_iInf fun f ↦ ?_) (le_iInf fun f ↦ ?_)
    · exact (iInf_le _ (fun b ↦ ULift.up (f b))).trans_eq (by congr 1; funext x; cases x <;> rfl)
    · exact (iInf_le _ (fun b ↦ (f b).down)).trans_eq (by congr 1; funext x; cases x <;> rfl)
  | ex _ _ ih =>
    simp only [eval_ex, ih]
    refine le_antisymm (iSup_le fun f ↦ ?_) (iSup_le fun f ↦ ?_)
    · exact le_iSup_of_le (fun b ↦ (f b).down) (le_of_eq (by congr 1; funext x; cases x <;> rfl))
    · exact le_iSup_of_le (fun b ↦ ULift.up (f b))
        (le_of_eq (by congr 1; funext x; cases x <;> rfl))

/-- Sentence evaluation is unchanged under `BVStructure.uliftM`. -/
@[simp] theorem evalSentence_uliftM (ℳ : BVStructure L B M) (φ : InfSentence L) :
    (ℳ.uliftM : BVStructure L B (ULift.{w'} M)).evalSentence φ = ℳ.evalSentence φ := by
  have h := eval_uliftM.{u, v, w, w'} ℳ φ PEmpty.elim
  have hemp : (fun v : PEmpty.{u + 1} ↦ (PEmpty.elim v : ULift.{w'} M).down) = PEmpty.elim :=
    funext fun v ↦ v.elim
  rw [evalSentence_def, evalSentence_def, h, hemp]

/-- `BVStructure.uliftM` preserves and reflects `HasMixing`. -/
@[simp] theorem hasMixing_uliftM_iff (ℳ : BVStructure L B M) :
    (ℳ.uliftM : BVStructure L B (ULift.{w'} M)).HasMixing ↔ ℳ.HasMixing :=
  ⟨fun h A hA τ ↦ let ⟨x, hx⟩ := h A hA (fun a ↦ ULift.up (τ a)); ⟨x.down, hx⟩,
    fun h A hA τ ↦ let ⟨x, hx⟩ := h A hA (fun a ↦ (τ a).down); ⟨ULift.up x, hx⟩⟩

/-- `BVStructure.uliftM` preserves and reflects `IsFullFor`. -/
@[simp] theorem isFullFor_uliftM_iff (ℳ : BVStructure L B M) (κ lam : Cardinal.{u}) :
    (ℳ.uliftM : BVStructure L B (ULift.{w'} M)).IsFullFor κ lam ↔ ℳ.IsFullFor κ lam := by
  refine ⟨fun h _ _ φ hφ ρ ↦ ?_, fun h _ _ φ hφ ρ ↦ ?_⟩
  · obtain ⟨g, hg⟩ := h φ hφ (fun v ↦ ULift.up (ρ v))
    rw [eval_uliftM, eval_uliftM] at hg
    refine ⟨fun b ↦ (g b).down, ?_⟩; convert hg using 2; funext x; cases x <;> rfl
  · obtain ⟨g, hg⟩ := h φ hφ (fun v ↦ (ρ v).down)
    refine ⟨fun b ↦ ULift.up (g b), ?_⟩
    rw [eval_uliftM, eval_uliftM, hg]; congr 1; funext x; cases x <;> rfl

/-- `BVStructure.uliftM` preserves and reflects `IsFull`. -/
@[simp] theorem isFull_uliftM_iff (ℳ : BVStructure L B M) :
    (ℳ.uliftM : BVStructure L B (ULift.{w'} M)).IsFull ↔ ℳ.IsFull := by
  refine ⟨fun h _ _ φ ρ ↦ ?_, fun h _ _ φ ρ ↦ ?_⟩
  · obtain ⟨g, hg⟩ := h φ (fun v ↦ ULift.up (ρ v))
    rw [eval_uliftM, eval_uliftM] at hg
    refine ⟨fun b ↦ (g b).down, ?_⟩; convert hg using 2; funext x; cases x <;> rfl
  · obtain ⟨g, hg⟩ := h φ (fun v ↦ (ρ v).down)
    refine ⟨fun b ↦ ULift.up (g b), ?_⟩
    rw [eval_uliftM, eval_uliftM, hg]; congr 1; funext x; cases x <;> rfl

/-- Simultaneous universe lift of both `B` to `ULift.{v'} B` and `M` to `ULift.{w'} M`. -/
def ulift (ℳ : BVStructure L B M) : BVStructure L (ULift.{v'} B) (ULift.{w'} M) :=
  (ℳ.uliftB : BVStructure L (ULift.{v'} B) M).uliftM

@[simp] theorem eval_ulift (ℳ : BVStructure L B M) {V : Type u} (φ : InfFormula L V)
    (ρ : V → ULift.{w'} M) :
    (ℳ.ulift : BVStructure L (ULift.{v'} B) (ULift.{w'} M)).eval φ ρ =
      ULift.up (ℳ.eval φ (fun v ↦ (ρ v).down)) := by simp [ulift]

@[simp] theorem evalSentence_ulift (ℳ : BVStructure L B M) (φ : InfSentence L) :
    (ℳ.ulift : BVStructure L (ULift.{v'} B) (ULift.{w'} M)).evalSentence φ =
      ULift.up (ℳ.evalSentence φ) := by simp [ulift]

@[simp] theorem hasMixing_ulift_iff (ℳ : BVStructure L B M) :
    (ℳ.ulift : BVStructure L (ULift.{v'} B) (ULift.{w'} M)).HasMixing ↔ ℳ.HasMixing := by
  simp [ulift]

@[simp] theorem isFullFor_ulift_iff (ℳ : BVStructure L B M) (κ lam : Cardinal.{u}) :
    (ℳ.ulift : BVStructure L (ULift.{v'} B) (ULift.{w'} M)).IsFullFor κ lam ↔
      ℳ.IsFullFor κ lam := by simp [ulift]

@[simp] theorem isFull_ulift_iff (ℳ : BVStructure L B M) :
    (ℳ.ulift : BVStructure L (ULift.{v'} B) (ULift.{w'} M)).IsFull ↔ ℳ.IsFull := by simp [ulift]

end BVStructure

section UniverseTransport

variable {L : RelSignature.{u}}

/-- Upward universe transport for `IsWeaklyBVSatisfiable` along `max v v'` and `max w w'`. -/
theorem IsWeaklyBVSatisfiable.ulift {Γ : Set (InfSentence L)}
    (h : IsWeaklyBVSatisfiable.{u, v, w} Γ) :
    IsWeaklyBVSatisfiable.{u, max v v', max w w'} Γ := by
  obtain ⟨B, _, M, ℳ, hℳ⟩ := h
  exact ⟨ULift.{v'} B, inferInstance, ULift.{w'} M, ℳ.ulift,
    fun φ hφ ↦ by rw [BVStructure.evalSentence_ulift]; exact hℳ φ hφ⟩

/-- Upward universe transport for `IsBVSatisfiable` along `max v v'` and `max w w'`. -/
theorem IsBVSatisfiable.ulift {Γ : Set (InfSentence L)}
    (h : IsBVSatisfiable.{u, v, w} Γ) :
    IsBVSatisfiable.{u, max v v', max w w'} Γ := by
  obtain ⟨B, _, _, M, ℳ, hℳ⟩ := h
  exact ⟨ULift.{v'} B, inferInstance, inferInstance, ULift.{w'} M, ℳ.ulift,
    fun φ hφ ↦ by rw [BVStructure.evalSentence_ulift, hℳ φ hφ]; rfl⟩

/-- Upward universe transport for `IsShSatisfiable` along `max v v'` and `max w w'`. -/
theorem IsShSatisfiable.ulift {Γ : Set (InfSentence L)}
    (h : IsShSatisfiable.{u, v, w} Γ) :
    IsShSatisfiable.{u, max v v', max w w'} Γ := by
  obtain ⟨B, _, _, M, ℳ, hmix, hℳ⟩ := h
  exact ⟨ULift.{v'} B, inferInstance, inferInstance, ULift.{w'} M, ℳ.ulift,
    (BVStructure.hasMixing_ulift_iff ℳ).mpr hmix,
    fun φ hφ ↦ by rw [BVStructure.evalSentence_ulift, hℳ φ hφ]; rfl⟩

/-- Upward universe transport for `IsTarskiSatisfiable` along `max w w'`. -/
theorem IsTarskiSatisfiable.ulift {Γ : Set (InfSentence L)}
    (h : IsTarskiSatisfiable.{u, w} Γ) :
    IsTarskiSatisfiable.{u, max w w'} Γ :=
  let ⟨M, ℳ, hℳ⟩ := h
  ⟨ULift.{w'} M, ℳ.uliftM, fun φ hφ ↦ (ℳ.realizeSentence_uliftM_iff φ).mpr (hℳ φ hφ)⟩

/-- Downward universe transport for `ModelsBVM` from `(max v v', max w w')` to `(v, w)`. -/
theorem ModelsBVM.of_ulift {Γ Δ : Set (InfSentence L)}
    (h : ModelsBVM.{u, max v v', max w w'} Γ Δ) :
    ModelsBVM.{u, v, w} Γ Δ := by
  intro B _ M ℳ
  have hle := h (ULift.{v'} B) (ULift.{w'} M) ℳ.ulift
  change (⨅ φ ∈ Γ, (ℳ.ulift : BVStructure L (ULift.{v'} B) (ULift.{w'} M)).evalSentence φ).down ≤
    (⨆ ψ ∈ Δ, (ℳ.ulift : BVStructure L (ULift.{v'} B) (ULift.{w'} M)).evalSentence ψ).down at hle
  simpa only [BVStructure.evalSentence_ulift, ULift.down_iInf, ULift.down_iSup] using hle

/-- Downward universe transport for `ModelsSh` from `(max v v', max w w')` to `(v, w)`. -/
theorem ModelsSh.of_ulift {Γ Δ : Set (InfSentence L)}
    (h : ModelsSh.{u, max v v', max w w'} Γ Δ) :
    ModelsSh.{u, v, w} Γ Δ := by
  intro B _ M ℳ hmix
  have hle := h (ULift.{v'} B) (ULift.{w'} M) ℳ.ulift
    ((BVStructure.hasMixing_ulift_iff ℳ).mpr hmix)
  change (⨅ φ ∈ Γ, (ℳ.ulift : BVStructure L (ULift.{v'} B) (ULift.{w'} M)).evalSentence φ).down ≤
    (⨆ ψ ∈ Δ, (ℳ.ulift : BVStructure L (ULift.{v'} B) (ULift.{w'} M)).evalSentence ψ).down at hle
  simpa only [BVStructure.evalSentence_ulift, ULift.down_iInf, ULift.down_iSup] using hle

/-- Downward universe transport for `EquivBVM` from `(max v v', max w w')` to `(v, w)`. -/
theorem EquivBVM.of_ulift {Γ Δ : Set (InfSentence L)}
    (h : EquivBVM.{u, max v v', max w w'} Γ Δ) :
    EquivBVM.{u, v, w} Γ Δ :=
  ⟨ModelsBVM.of_ulift.{u, v, v', w, w'} h.1, ModelsBVM.of_ulift.{u, v, v', w, w'} h.2⟩

/-- Downward universe transport for `EquivSh` from `(max v v', max w w')` to `(v, w)`. -/
theorem EquivSh.of_ulift {Γ Δ : Set (InfSentence L)}
    (h : EquivSh.{u, max v v', max w w'} Γ Δ) :
    EquivSh.{u, v, w} Γ Δ :=
  ⟨ModelsSh.of_ulift.{u, v, v', w, w'} h.1, ModelsSh.of_ulift.{u, v, v', w, w'} h.2⟩

end UniverseTransport

/-! ### Part 2: Boolean partitions of unity and finite refinements -/

/-- A **partition of unity** in a complete Boolean algebra `B` is a pairwise disjoint subset
`parts : Set B` of nonzero elements whose supremum is `⊤`. -/
@[ext]
structure PartitionOfUnity (B : Type v) [CompleteBooleanAlgebra B] where
  /-- The underlying set of partition pieces. -/
  parts : Set B
  /-- Distinct elements of `parts` are disjoint. -/
  pairwise_disjoint : parts.Pairwise Disjoint
  /-- Bottom is excluded from `parts`. -/
  bot_notMem : (⊥ : B) ∉ parts
  /-- The supremum of `parts` equals `⊤`. -/
  sSup_eq_top : sSup parts = ⊤

namespace PartitionOfUnity

section Basic

variable {B : Type v} [CompleteBooleanAlgebra B]

/-- Coercion of an element of `P.parts` to `B`. -/
abbrev coe (P : PartitionOfUnity B) (a : P.parts) : B := a.1

@[simp, grind =] theorem coe_eq (P : PartitionOfUnity B) (a : P.parts) : P.coe a = (a : B) := rfl

theorem ne_bot (P : PartitionOfUnity B) (a : P.parts) : (a : B) ≠ ⊥ :=
  fun h ↦ P.bot_notMem (h ▸ a.2)

theorem disjoint_of_ne (P : PartitionOfUnity B) {a b : P.parts} (h : a ≠ b) :
    Disjoint (a : B) (b : B) := P.pairwise_disjoint a.2 b.2 (fun hv ↦ h (Subtype.ext hv))

theorem inf_eq_bot_of_ne (P : PartitionOfUnity B) {a b : P.parts} (h : a ≠ b) :
    (a : B) ⊓ (b : B) = ⊥ := disjoint_iff.mp (P.disjoint_of_ne h)

theorem eq_of_inf_ne_bot (P : PartitionOfUnity B) {a b : P.parts} (h : (a : B) ⊓ (b : B) ≠ ⊥) :
    a = b := by by_contra hne; exact h (P.inf_eq_bot_of_ne hne)

@[simp] theorem iSup_parts (P : PartitionOfUnity B) : (⨆ a : P.parts, (a : B)) = ⊤ := by
  rw [← sSup_eq_iSup', P.sSup_eq_top]

end Basic

/-- Singleton top partition `{x : B | x = ⊤ ∧ x ≠ ⊥}` (equals `{⊤}` when `B` is nontrivial and
`∅` when `B` is trivial, satisfying `sSup = ⊤` in both cases). -/
def top (B : Type v) [CompleteBooleanAlgebra B] : PartitionOfUnity B where
  parts := {x : B | x = ⊤ ∧ x ≠ ⊥}
  pairwise_disjoint _ ha _ hb hne := False.elim (hne (ha.1.trans hb.1.symm))
  bot_notMem h := h.2 rfl
  sSup_eq_top := by
    by_cases htb : (⊤ : B) = ⊥
    · have hemp : {x : B | x = ⊤ ∧ x ≠ ⊥} = ∅ := by ext x; simp [htb]
      rw [hemp, sSup_empty, htb]
    · have hsing : {x : B | x = ⊤ ∧ x ≠ ⊥} = {⊤} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, and_iff_left_iff_imp]
        rintro rfl; exact htb
      rw [hsing, sSup_singleton]

section Refinements

variable {B : Type v} [CompleteBooleanAlgebra B]

@[simp, grind =] theorem top_parts : (top B).parts = {x : B | x = ⊤ ∧ x ≠ ⊥} := rfl

theorem coe_top_eq (a : (top B).parts) : (a : B) = ⊤ := a.2.1

/-- Any two pieces of `PartitionOfUnity.top B` are equal. -/
instance instSubsingletonTopParts : Subsingleton (top B).parts :=
  ⟨fun a b ↦ Subtype.ext (a.2.1.trans b.2.1.symm)⟩

/-- Binary common refinement of two partitions of unity `P` and `Q`, consisting of all nonzero
meets `(a : B) ⊓ (b : B)` for `a ∈ P.parts` and `b ∈ Q.parts`. -/
def refine (P Q : PartitionOfUnity B) : PartitionOfUnity B where
  parts := {x : B | x ≠ ⊥ ∧ ∃ (a : P.parts) (b : Q.parts), x = (a : B) ⊓ (b : B)}
  pairwise_disjoint := by
    rintro x ⟨_, a₁, b₁, rfl⟩ y ⟨_, a₂, b₂, rfl⟩ hne
    rw [disjoint_iff]; refine le_bot_iff.mp ?_
    by_cases ha : a₁ = a₂
    · subst ha
      exact (inf_le_inf inf_le_right inf_le_right).trans_eq
        (Q.inf_eq_bot_of_ne fun hb ↦ hne (hb ▸ rfl))
    · exact (inf_le_inf inf_le_left inf_le_left).trans_eq (P.inf_eq_bot_of_ne ha)
  bot_notMem h := h.1 rfl
  sSup_eq_top := by
    rw [eq_top_iff, ← P.iSup_parts]; refine iSup_le fun a ↦ ?_
    calc (a : B) = (a : B) ⊓ ⨆ b : Q.parts, (b : B) := by rw [Q.iSup_parts, inf_top_eq]
      _ = ⨆ b : Q.parts, (a : B) ⊓ (b : B) := inf_iSup_eq _ _
      _ ≤ sSup {x : B | x ≠ ⊥ ∧ ∃ (a' : P.parts) (b' : Q.parts), x = (a' : B) ⊓ (b' : B)} := by
        classical
        refine iSup_le fun b ↦ ?_
        by_cases hb : (a : B) ⊓ (b : B) = ⊥
        · rw [hb]; exact bot_le
        · exact le_sSup ⟨hb, a, b, rfl⟩

/-- Finite common refinement of a family `P : ι → PartitionOfUnity B` indexed by a finite type
`ι`, consisting of all nonzero finite meets `⨅ i, (f i : B)`. -/
def refineFin {ι : Type*} [Finite ι] (P : ι → PartitionOfUnity B) : PartitionOfUnity B where
  parts := {x : B | x ≠ ⊥ ∧ ∃ f : (i : ι) → (P i).parts, x = ⨅ i, ((f i : (P i).parts) : B)}
  pairwise_disjoint := by
    rintro x ⟨_, f, rfl⟩ y ⟨_, g, rfl⟩ hne
    rw [disjoint_iff]
    have ⟨i, hi⟩ : ∃ i, f i ≠ g i := by
      by_contra hall; push Not at hall
      exact hne (congrArg (fun h : (i : ι) → (P i).parts ↦ ⨅ i, ((h i : _) : B)) (funext hall))
    exact le_bot_iff.mp <|
      (inf_le_inf (iInf_le _ i) (iInf_le _ i)).trans_eq ((P i).inf_eq_bot_of_ne hi)
  bot_notMem h := h.1 rfl
  sSup_eq_top := by
    classical
    cases nonempty_fintype ι
    suffices hfin : ∀ s : Finset ι,
        (⨆ f : (i : ι) → (P i).parts, s.inf (fun i ↦ ((f i : _) : B))) = ⊤ by
      rw [eq_top_iff, ← hfin Finset.univ]; refine iSup_le fun f ↦ ?_
      have heq : (Finset.univ.inf fun i : ι ↦ ((f i : _) : B)) = ⨅ i, ((f i : _) : B) := by
        rw [Finset.inf_eq_iInf]; simp
      rw [heq]
      by_cases hb : (⨅ i, ((f i : _) : B)) = ⊥
      · rw [hb]; exact bot_le
      · exact le_sSup ⟨hb, f, rfl⟩
    intro s
    induction s using Finset.induction_on with
    | empty =>
      by_cases hne : Nonempty ((i : ι) → (P i).parts)
      · obtain ⟨f₀⟩ := hne; exact eq_top_iff.mpr (le_iSup_of_le f₀ (by simp))
      · rw [not_nonempty_iff] at hne
        have ⟨i₀, hi₀⟩ : ∃ i, IsEmpty (P i).parts := by
          by_contra hall; push Not at hall; exact hne.false (fun i ↦ Classical.choice (hall i))
        have htop_bot : (⊤ : B) = ⊥ := by rw [← (P i₀).iSup_parts]; exact iSup_of_empty _
        rw [iSup_of_empty, htop_bot]
    | @insert a s ha ih =>
      rw [eq_top_iff, ← (P a).iSup_parts]; refine iSup_le fun pa ↦ ?_
      calc (pa : B) = (pa : B) ⊓ ⨆ f : (i : ι) → (P i).parts, s.inf (fun i ↦ ((f i : _) : B)) := by
            rw [ih, inf_top_eq]
        _ = ⨆ f : (i : ι) → (P i).parts, (pa : B) ⊓ s.inf (fun i ↦ ((f i : _) : B)) :=
          inf_iSup_eq _ _
        _ ≤ ⨆ g : (i : ι) → (P i).parts, (insert a s).inf (fun i ↦ ((g i : _) : B)) := by
          refine iSup_le fun f ↦ le_iSup_of_le (Function.update f a pa) ?_
          rw [Finset.inf_insert, Function.update_self]
          have hgs : s.inf (fun i ↦ ((Function.update f a pa i : _) : B)) =
              s.inf (fun i ↦ ((f i : _) : B)) :=
            Finset.inf_congr rfl fun i hi ↦ by
              have hia : i ≠ a := fun h ↦ ha (h ▸ hi); simp [hia]
          rw [hgs]

/-- For a finite family of partitions `P`, the indexed meets `⨅ i, (f i : B)` have supremum `⊤`. -/
theorem iSup_iInf_parts_eq_top {ι : Type*} [Finite ι] (P : ι → PartitionOfUnity B) :
    (⨆ f : (i : ι) → (P i).parts, ⨅ i, ((f i : _) : B)) = ⊤ := by
  rw [eq_top_iff, ← (refineFin P).sSup_eq_top]
  exact sSup_le fun _ ⟨_, f, hf⟩ ↦
    hf ▸ le_iSup (fun g : (i : ι) → (P i).parts ↦ ⨅ i, ((g i : _) : B)) f

theorem iInf_parts_inf_eq_bot_of_ne {ι : Type*} (P : ι → PartitionOfUnity B)
    {f g : (i : ι) → (P i).parts} (hne : f ≠ g) :
    (⨅ i, ((f i : _) : B)) ⊓ (⨅ i, ((g i : _) : B)) = ⊥ := by
  have ⟨i, hi⟩ : ∃ i, f i ≠ g i := by by_contra hall; push Not at hall; exact hne (funext hall)
  exact le_bot_iff.mp <|
    (inf_le_inf (iInf_le _ i) (iInf_le _ i)).trans_eq ((P i).inf_eq_bot_of_ne hi)

/-- **Partition Distributivity**: over any partition of unity `P`,
`⨆ a : P.parts, (a : B) ⊓ f a = ⨅ a : P.parts, (a : B) ⇨ f a`. -/
theorem iSup_inf_eq_iInf_himp (P : PartitionOfUnity B) (f : P.parts → B) :
    (⨆ a : P.parts, (a : B) ⊓ f a) = ⨅ a : P.parts, (a : B) ⇨ f a := by
  refine le_antisymm (iSup_le fun a ↦ le_iInf fun b ↦ le_himp_iff.mpr ?_) ?_
  · by_cases hab : a = b
    · subst hab; exact inf_le_left.trans inf_le_right
    · exact ((inf_le_inf_right _ inf_le_left).trans_eq (P.inf_eq_bot_of_ne hab)).trans bot_le
  · calc (⨅ a : P.parts, (a : B) ⇨ f a)
        = (⨆ b : P.parts, (b : B)) ⊓ ⨅ a : P.parts, (a : B) ⇨ f a := by
          rw [P.iSup_parts, top_inf_eq]
      _ = ⨆ b : P.parts, (b : B) ⊓ ⨅ a : P.parts, (a : B) ⇨ f a := iSup_inf_eq _ _
      _ ≤ ⨆ b : P.parts, (b : B) ⊓ f b := iSup_mono fun b ↦
          le_inf inf_le_left ((inf_le_inf_left _ (iInf_le _ b)).trans inf_himp_le)

/-- Over a finite family of partitions `P`, `p f = ⨅ i, (f i : B)` commutes with complementation.
-/
theorem compl_iSup_iInf_parts {ι : Type*} [Finite ι] (P : ι → PartitionOfUnity B)
    (g : ((i : ι) → (P i).parts) → B) :
    (⨆ f : (i : ι) → (P i).parts, (⨅ i, ((f i : _) : B)) ⊓ g f)ᶜ =
      ⨆ f : (i : ι) → (P i).parts, (⨅ i, ((f i : _) : B)) ⊓ (g f)ᶜ := by
  let p : ((i : ι) → (P i).parts) → B := fun f ↦ ⨅ i, ((f i : _) : B)
  refine le_antisymm ?_ ?_
  · calc (⨆ f, p f ⊓ g f)ᶜ = (⨆ f, p f) ⊓ (⨆ h, p h ⊓ g h)ᶜ := by
          rw [iSup_iInf_parts_eq_top P, top_inf_eq]
      _ = ⨆ f, p f ⊓ (⨆ h, p h ⊓ g h)ᶜ := iSup_inf_eq _ _
      _ ≤ ⨆ f, p f ⊓ (g f)ᶜ := by
        refine iSup_mono fun f ↦ le_inf inf_le_left ?_
        rw [compl_iSup]
        calc p f ⊓ ⨅ h, (p h ⊓ g h)ᶜ ≤ p f ⊓ (p f ⊓ g f)ᶜ := inf_le_inf_left _ (iInf_le _ f)
          _ = (p f ⊓ (p f)ᶜ) ⊔ (p f ⊓ (g f)ᶜ) := by rw [compl_inf, inf_sup_left]
          _ ≤ (g f)ᶜ := by rw [inf_compl_eq_bot, bot_sup_eq]; exact inf_le_right
  · refine iSup_le fun f ↦ le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr ?_)
    rw [iSup_inf_eq]
    refine iSup_eq_bot.mpr fun h ↦ le_bot_iff.mp ?_
    by_cases hfh : h = f
    · subst hfh; exact (inf_le_inf inf_le_right inf_le_right).trans_eq inf_compl_eq_bot
    · exact (inf_le_inf inf_le_left inf_le_left).trans_eq (iInf_parts_inf_eq_bot_of_ne P hfh)

/-- Over a finite family of partitions `P`, `p f = ⨅ i, (f i : B)` commutes with arbitrary infima.
-/
theorem iInf_iSup_iInf_parts {ι : Type*} [Finite ι] {J : Sort*} (P : ι → PartitionOfUnity B)
    (g : J → ((i : ι) → (P i).parts) → B) :
    (⨅ j : J, ⨆ f : (i : ι) → (P i).parts, (⨅ i, ((f i : _) : B)) ⊓ g j f) =
      ⨆ f : (i : ι) → (P i).parts, (⨅ i, ((f i : _) : B)) ⊓ ⨅ j : J, g j f := by
  let p : ((i : ι) → (P i).parts) → B := fun f ↦ ⨅ i, ((f i : _) : B)
  refine le_antisymm ?_ (iSup_le fun f ↦ le_iInf fun j ↦
    le_iSup_of_le f (inf_le_inf_left _ (iInf_le _ j)))
  calc (⨅ j, ⨆ f, p f ⊓ g j f)
      = (⨆ f, p f) ⊓ ⨅ j, ⨆ h, p h ⊓ g j h := by rw [iSup_iInf_parts_eq_top P, top_inf_eq]
    _ = ⨆ f, p f ⊓ ⨅ j, ⨆ h, p h ⊓ g j h := iSup_inf_eq _ _
    _ ≤ ⨆ f, p f ⊓ ⨅ j, g j f := by
      refine iSup_mono fun f ↦ le_inf inf_le_left (le_iInf fun j ↦ ?_)
      calc p f ⊓ ⨅ k, ⨆ h, p h ⊓ g k h
          ≤ p f ⊓ ⨆ h, p h ⊓ g j h := inf_le_inf_left _ (iInf_le _ j)
        _ = ⨆ h, p f ⊓ (p h ⊓ g j h) := inf_iSup_eq _ _
        _ ≤ g j f := iSup_le fun h ↦ by
          by_cases hfh : f = h
          · subst hfh; exact inf_le_right.trans inf_le_right
          · exact ((inf_le_inf_left _ inf_le_left).trans_eq
              (iInf_parts_inf_eq_bot_of_ne P hfh)).trans bot_le

end Refinements

end PartitionOfUnity

/-! ### Part 3: Mixing completion of Boolean-valued models over relational $\omega$-signatures -/

/-- Elements of the mixing completion of `M` over `B`: pairs `(P, τ)` consisting of a partition of
unity `P : PartitionOfUnity B` and a family `τ : P.parts → M`. -/
abbrev MixElem (B : Type v) [CompleteBooleanAlgebra B] (M : Type w) : Type (max v w) :=
  (partition : PartitionOfUnity B) × (partition.parts → M)

namespace BVStructure

section MixCompletion

variable {L : RelSignature.{u}} {B : Type v} [CompleteBooleanAlgebra B] {M : Type w}

/-- Canonical embedding of `M` into `MixElem B M` as a constant family over `PartitionOfUnity.top`.
-/
def MixCompletion.of (_ℳ : BVStructure L B M) (m : M) : MixElem B M :=
  ⟨PartitionOfUnity.top B, fun _ ↦ m⟩

@[simp, grind =] theorem MixCompletion.of_fst (ℳ : BVStructure L B M) (m : M) :
    (MixCompletion.of ℳ m).1 = PartitionOfUnity.top B := rfl

@[simp, grind =] theorem MixCompletion.of_snd (ℳ : BVStructure L B M) (m : M)
    (a : (PartitionOfUnity.top B).parts) : (MixCompletion.of ℳ m).2 a = m := rfl

private lemma fin_iInf_iSup_eq {ι : Type*} [Finite ι] {J : ι → Type*}
    (g : (i : ι) → J i → B) :
    (⨅ i : ι, ⨆ j : J i, g i j) = ⨆ f : (i : ι) → J i, ⨅ i : ι, g i (f i) := by
  classical
  cases nonempty_fintype ι
  refine le_antisymm ?_ (iSup_le fun f ↦ le_iInf fun i ↦ (iInf_le _ i).trans (le_iSup (g i) (f i)))
  refine Fintype.induction_empty_option
    (P := fun α _ ↦ ∀ (K : α → Type _) (G : (i : α) → K i → B),
      (⨅ i : α, ⨆ j : K i, G i j) ≤ ⨆ f : (i : α) → K i, ⨅ i : α, G i (f i)) ?_ ?_ ?_ ι J g
  · intro α β _ e ih K G
    calc (⨅ b : β, ⨆ j : K b, G b j)
        = ⨅ a : α, ⨆ j : K (e a), G (e a) j := (e.iInf_comp (g := fun b ↦ ⨆ j : K b, G b j)).symm
      _ ≤ ⨆ f : (a : α) → K (e a), ⨅ a : α, G (e a) (f a) := ih _ _
      _ ≤ ⨆ f : (b : β) → K b, ⨅ b : β, G b (f b) := iSup_le fun f ↦ le_iSup_of_le
          (fun b ↦ Equiv.apply_symm_apply e b ▸ f (e.symm b)) (le_iInf fun b ↦
            (iInf_le _ (e.symm b)).trans_eq <| by
              have htr : ∀ {b₁ b₂ : β} (hb : b₁ = b₂) (j : K b₁), G b₁ j = G b₂ (hb ▸ j) := by
                rintro _ _ rfl _; rfl
              exact htr (e.apply_symm_apply b) (f (e.symm b)))
  · intro K G; rw [iInf_of_empty]; exact le_iSup_of_le (fun i ↦ PEmpty.elim i) (by simp)
  · intro α _ ih K G; rw [iInf_option]
    calc (⨆ j : K none, G none j) ⊓ (⨅ a : α, ⨆ j : K (some a), G (some a) j)
        ≤ (⨆ j : K none, G none j) ⊓ ⨆ f : (a : α) → K (some a), ⨅ a : α, G (some a) (f a) :=
          inf_le_inf_left _ (ih _ _)
      _ = ⨆ j : K none, G none j ⊓ ⨆ f : (a : α) → K (some a), ⨅ a : α, G (some a) (f a) :=
          iSup_inf_eq _ _
      _ = ⨆ (j : K none) (f : (a : α) → K (some a)), G none j ⊓ ⨅ a : α, G (some a) (f a) :=
          iSup_congr fun _ ↦ inf_iSup_eq _ _
      _ ≤ ⨆ h : (o : Option α) → K o, ⨅ o : Option α, G o (h o) := iSup_le fun j ↦ iSup_le fun f ↦
          le_iSup_of_le (fun o ↦ Option.casesOn o j f) (by rw [iInf_option])

/-- The **mixing completion** (sheafification) of a `B`-valued model `ℳ` over a relational
$\omega$-signature `L` (`hL : L.IsOmegaSig`), valued in `B` with carrier `MixElem B M`. -/
noncomputable def MixCompletion (hL : L.IsOmegaSig) (ℳ : BVStructure L B M) :
    BVStructure L B (MixElem B M) where
  nonempty := let ⟨m⟩ := ℳ.nonempty; ⟨MixCompletion.of ℳ m⟩
  eqVal p q := ⨆ (a : p.1.parts) (b : q.1.parts), a.1 ⊓ b.1 ⊓ ℳ.eqVal (p.2 a) (q.2 b)
  eqVal_refl p := by
    rw [eq_top_iff, ← p.1.iSup_parts]
    exact iSup_le fun a ↦ le_iSup_of_le a (le_iSup_of_le a (by simp [ℳ.eqVal_refl]))
  eqVal_symm p q := by
    rw [iSup_comm]
    exact iSup_congr fun b ↦ iSup_congr fun a ↦ by rw [ℳ.eqVal_symm, inf_comm a.1 b.1]
  eqVal_trans p q r := by
    rw [iSup_inf_eq]; refine iSup_le fun a ↦ ?_; rw [iSup_inf_eq]; refine iSup_le fun b ↦ ?_
    rw [inf_iSup_eq]; refine iSup_le fun b' ↦ ?_; rw [inf_iSup_eq]; refine iSup_le fun c ↦ ?_
    by_cases hbb : b = b'
    · subst hbb; exact le_iSup_of_le a (le_iSup_of_le c (le_inf
        (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
          (inf_le_right.trans (inf_le_left.trans inf_le_right)))
        ((inf_le_inf inf_le_right inf_le_right).trans (ℳ.eqVal_trans _ _ _))))
    · exact ((inf_le_inf (inf_le_left.trans inf_le_right)
        (inf_le_left.trans inf_le_left)).trans_eq (q.1.inf_eq_bot_of_ne hbb)).trans bot_le
  relVal R xs := ⨆ f : (i : L.arity R) → (xs i).1.parts,
    (⨅ i, (xs i).1.coe (f i)) ⊓ ℳ.relVal R (fun i ↦ (xs i).2 (f i))
  relVal_congr R x y := by
    have : Finite (L.arity R) := hL R
    have hpair : ∀ i : L.arity R,
        (⨆ (a : (x i).1.parts) (b : (y i).1.parts),
          a.1 ⊓ b.1 ⊓ ℳ.eqVal ((x i).2 a) ((y i).2 b)) =
        ⨆ ab : (x i).1.parts × (y i).1.parts,
          ab.1.1 ⊓ ab.2.1 ⊓ ℳ.eqVal ((x i).2 ab.1) ((y i).2 ab.2) :=
      fun i ↦ (iSup_prod (f := fun ab : (x i).1.parts × (y i).1.parts ↦
        ab.1.1 ⊓ ab.2.1 ⊓ ℳ.eqVal ((x i).2 ab.1) ((y i).2 ab.2))).symm
    simp only [hpair]; rw [fin_iInf_iSup_eq, iSup_inf_eq]; refine iSup_le fun ab ↦ ?_
    rw [inf_iSup_eq]; refine iSup_le fun f ↦ ?_
    by_cases hfa : (fun i ↦ (ab i).1) = f
    · subst hfa; exact le_iSup_of_le (fun i ↦ (ab i).2) (le_inf
        (inf_le_left.trans (le_iInf fun i ↦ (iInf_le _ i).trans (inf_le_left.trans inf_le_right)))
        ((inf_le_inf (le_iInf fun i ↦ (iInf_le _ i).trans inf_le_right) inf_le_right).trans
          (ℳ.relVal_congr R (fun i ↦ (x i).2 (ab i).1) (fun i ↦ (y i).2 (ab i).2))))
    · have ⟨i, hi⟩ : ∃ i, (ab i).1 ≠ f i := by by_contra h; push Not at h; exact hfa (funext h)
      exact ((inf_le_inf ((iInf_le _ i).trans (inf_le_left.trans inf_le_left))
        (inf_le_left.trans (iInf_le _ i))).trans_eq ((x i).1.inf_eq_bot_of_ne hi)).trans bot_le
  constVal c := MixCompletion.of ℳ (ℳ.constVal c)

@[simp, grind =] theorem MixCompletion.eqVal_apply (hL : L.IsOmegaSig) (ℳ : BVStructure L B M)
    (p q : MixElem B M) :
    (MixCompletion hL ℳ).eqVal p q =
      ⨆ (a : p.1.parts) (b : q.1.parts), a.1 ⊓ b.1 ⊓ ℳ.eqVal (p.2 a) (q.2 b) := rfl

@[simp, grind =] theorem MixCompletion.relVal_apply (hL : L.IsOmegaSig) (ℳ : BVStructure L B M)
    (R : L.Rel) (xs : L.arity R → MixElem B M) :
    (MixCompletion hL ℳ).relVal R xs =
      ⨆ f : (i : L.arity R) → (xs i).1.parts,
        (⨅ i, (xs i).1.coe (f i)) ⊓ ℳ.relVal R (fun i ↦ (xs i).2 (f i)) := rfl

@[simp, grind =] theorem MixCompletion.constVal_apply (hL : L.IsOmegaSig) (ℳ : BVStructure L B M)
    (c : L.Const) : (MixCompletion hL ℳ).constVal c = MixCompletion.of ℳ (ℳ.constVal c) := rfl

/-- The mixing completion `MixCompletion hL ℳ` satisfies the mixing property (`HasMixing`). -/
theorem MixCompletion.hasMixing (hL : L.IsOmegaSig) (ℳ : BVStructure L B M) :
    (MixCompletion hL ℳ).HasMixing := by
  classical
  intro D hD μ; obtain ⟨m₀⟩ := ℳ.nonempty
  let d₀ : B := (sSup D)ᶜ
  let partsSet : Set B :=
    {x : B | x ≠ ⊥ ∧ ((∃ (d : D) (a : (μ d).1.parts), x = (d : B) ⊓ (a : B)) ∨ x = d₀)}
  have hdisj_d0 : ∀ (d : D) (a : (μ d).1.parts), ((d : B) ⊓ (a : B)) ⊓ d₀ = ⊥ := fun d a ↦
    le_bot_iff.mp <| (inf_le_inf_right _ (inf_le_left.trans (le_sSup d.2))).trans_eq
      inf_compl_eq_bot
  have hpair_uniq : ∀ {d₁ d₂ : D} {a₁ : (μ d₁).1.parts} {a₂ : (μ d₂).1.parts},
      ((d₁ : B) ⊓ (a₁ : B)) ⊓ ((d₂ : B) ⊓ (a₂ : B)) ≠ ⊥ →
      ∃ hd : d₁ = d₂, hd ▸ a₁ = a₂ := by
    intro d₁ d₂ a₁ a₂ hne
    have hd : d₁ = d₂ := by
      by_contra hdd
      exact hne (le_bot_iff.mp ((inf_le_inf inf_le_left inf_le_left).trans_eq
        (disjoint_iff.mp (hD d₁.2 d₂.2 (fun h ↦ hdd (Subtype.ext h))))))
    subst hd
    exact ⟨rfl, (μ d₁).1.eq_of_inf_ne_bot fun ha ↦
      hne (le_bot_iff.mp ((inf_le_inf inf_le_right inf_le_right).trans_eq ha))⟩
  let P : PartitionOfUnity B :=
    { parts := partsSet
      pairwise_disjoint := by
        rintro x ⟨_, hxc⟩ y ⟨_, hyc⟩ hxy; rw [disjoint_iff]
        rcases hxc with ⟨d₁, a₁, rfl⟩ | rfl <;> rcases hyc with ⟨d₂, a₂, rfl⟩ | rfl
        · by_contra hne; obtain ⟨hd, ha⟩ := hpair_uniq hne; subst hd; subst ha; exact hxy rfl
        · exact hdisj_d0 d₁ a₁
        · rw [inf_comm]; exact hdisj_d0 d₂ a₂
        · exact False.elim (hxy rfl)
      bot_notMem := fun h ↦ h.1 rfl
      sSup_eq_top := by
        rw [eq_top_iff, ← sup_compl_eq_top (x := sSup D)]
        refine sup_le ?_ (if hb : d₀ = ⊥ then show d₀ ≤ sSup partsSet from hb ▸ bot_le
          else le_sSup ⟨hb, Or.inr rfl⟩)
        rw [sSup_eq_iSup']; refine iSup_le fun d ↦ ?_
        calc (d : B) = (d : B) ⊓ ⨆ a : (μ d).1.parts, (a : B) := by
              rw [(μ d).1.iSup_parts, inf_top_eq]
          _ = ⨆ a : (μ d).1.parts, (d : B) ⊓ (a : B) := inf_iSup_eq _ _
          _ ≤ sSup partsSet := iSup_le fun a ↦
              if hb : (d : B) ⊓ (a : B) = ⊥ then hb ▸ bot_le else le_sSup ⟨hb, Or.inl ⟨d, a, rfl⟩⟩ }
  let τ : P.parts → M := fun u ↦
    if h : ∃ (d : D) (a : (μ d).1.parts), (u : B) = (d : B) ⊓ (a : B) then
      (μ h.choose).2 h.choose_spec.choose
    else m₀
  refine ⟨⟨P, τ⟩, fun d ↦ ?_⟩
  calc (d : B) = (d : B) ⊓ ⨆ a : (μ d).1.parts, (a : B) := by rw [(μ d).1.iSup_parts, inf_top_eq]
    _ = ⨆ a : (μ d).1.parts, (d : B) ⊓ (a : B) := inf_iSup_eq _ _
    _ ≤ (MixCompletion hL ℳ).eqVal ⟨P, τ⟩ (μ d) := by
      refine iSup_le fun a ↦ ?_
      by_cases hb : (d : B) ⊓ (a : B) = ⊥
      · rw [hb]; exact bot_le
      · let u : P.parts := ⟨(d : B) ⊓ (a : B), hb, Or.inl ⟨d, a, rfl⟩⟩
        have hval : τ u = (μ d).2 a := by
          dsimp only [τ]; split_ifs with hex
          · have hne : ((hex.choose : B) ⊓ (hex.choose_spec.choose : B)) ⊓
                ((d : B) ⊓ (a : B)) ≠ ⊥ := by
              rw [← hex.choose_spec.choose_spec]
              change (d : B) ⊓ (a : B) ⊓ ((d : B) ⊓ (a : B)) ≠ ⊥; rwa [inf_idem]
            obtain ⟨hd_eq, ha_eq⟩ := hpair_uniq hne
            have hchoose : ∀ {d₁ d₂ : D} {a₁ : (μ d₁).1.parts} {a₂ : (μ d₂).1.parts}
                (hd : d₁ = d₂), hd ▸ a₁ = a₂ → (μ d₁).2 a₁ = (μ d₂).2 a₂ := by
              rintro _ _ _ _ rfl rfl; rfl
            exact hchoose hd_eq ha_eq
          · exact False.elim (hex ⟨d, a, rfl⟩)
        refine le_iSup_of_le u (le_iSup_of_le a ?_)
        change (d : B) ⊓ (a : B) ≤ (u : B) ⊓ (a : B) ⊓ ℳ.eqVal (τ u) ((μ d).2 a)
        rw [hval, ℳ.eqVal_refl, inf_top_eq]; exact le_inf le_rfl inf_le_right

/-- Every mixing completion is full for $\mathrm{L}_{\infty\infty}$. -/
theorem MixCompletion.isFull (hL : L.IsOmegaSig) (ℳ : BVStructure L B M) :
    (MixCompletion hL ℳ).IsFull :=
  (MixCompletion.hasMixing hL ℳ).isFull

private lemma evalTerm_mix_compat (hL : L.IsOmegaSig) (ℳ : BVStructure L B M)
    {W : Type u} (μ : W → MixElem B M) (f : (v : W) → (μ v).1.parts)
    (t : InfTerm L W) (a : ((MixCompletion hL ℳ).evalTerm μ t).1.parts) :
    ((⨅ v, ((f v : _) : B)) ⊓ (a : B) = ⊥) ∨
      ((MixCompletion hL ℳ).evalTerm μ t).2 a = ℳ.evalTerm (fun v ↦ (μ v).2 (f v)) t := by
  cases t with
  | var v =>
    change ((⨅ w, ((f w : _) : B)) ⊓ (a : B) = ⊥) ∨ (μ v).2 a = (μ v).2 (f v)
    by_cases hfv : a = f v
    · exact Or.inr (congrArg ((μ v).2) hfv)
    · exact Or.inl <| le_bot_iff.mp <|
        (inf_le_inf_right _ (iInf_le _ v)).trans_eq ((μ v).1.inf_eq_bot_of_ne (Ne.symm hfv))
  | const _ => exact Or.inr rfl

private lemma evalTerm_mix_witness (hL : L.IsOmegaSig) (ℳ : BVStructure L B M)
    {W : Type u} (μ : W → MixElem B M) (f : (v : W) → (μ v).1.parts)
    (c₀ : (PartitionOfUnity.top B).parts) (t : InfTerm L W) :
    ∃ a : ((MixCompletion hL ℳ).evalTerm μ t).1.parts,
      (⨅ v, ((f v : _) : B)) ≤ (a : B) ∧
      ((MixCompletion hL ℳ).evalTerm μ t).2 a = ℳ.evalTerm (fun v ↦ (μ v).2 (f v)) t := by
  cases t with
  | var v => exact ⟨f v, iInf_le _ v, rfl⟩
  | const _ => exact ⟨c₀, by rw [PartitionOfUnity.coe_top_eq c₀]; exact le_top, rfl⟩

private lemma eval_equal_mix (hL : L.IsOmegaSig) (ℳ : BVStructure L B M)
    {W : Type u} [Finite W] (t₁ t₂ : InfTerm L W) (μ : W → MixElem B M) :
    (MixCompletion hL ℳ).eval (.equal t₁ t₂) μ =
      ⨆ f : (v : W) → (μ v).1.parts,
        (⨅ v, ((f v : _) : B)) ⊓ ℳ.eval (.equal t₁ t₂) (fun v ↦ (μ v).2 (f v)) := by
  let p : ((v : W) → (μ v).1.parts) → B := fun f ↦ ⨅ v, ((f v : _) : B)
  refine le_antisymm ?_ ?_
  · rw [eval_equal, MixCompletion.eqVal_apply]; refine iSup_le fun a ↦ iSup_le fun b ↦ ?_
    calc a.1 ⊓ b.1 ⊓ ℳ.eqVal (((MixCompletion hL ℳ).evalTerm μ t₁).2 a)
            (((MixCompletion hL ℳ).evalTerm μ t₂).2 b)
        = (⨆ f, p f) ⊓ (a.1 ⊓ b.1 ⊓ ℳ.eqVal (((MixCompletion hL ℳ).evalTerm μ t₁).2 a)
            (((MixCompletion hL ℳ).evalTerm μ t₂).2 b)) := by
          rw [PartitionOfUnity.iSup_iInf_parts_eq_top (fun v ↦ (μ v).1), top_inf_eq]
      _ = ⨆ f, p f ⊓ (a.1 ⊓ b.1 ⊓ ℳ.eqVal (((MixCompletion hL ℳ).evalTerm μ t₁).2 a)
            (((MixCompletion hL ℳ).evalTerm μ t₂).2 b)) := iSup_inf_eq _ _
      _ ≤ ⨆ f, p f ⊓ ℳ.eval (.equal t₁ t₂) (fun v ↦ (μ v).2 (f v)) := iSup_mono fun f ↦
        le_inf inf_le_left <| by
          rcases evalTerm_mix_compat hL ℳ μ f t₁ a with hb₁ | heq₁
          · exact ((inf_le_inf_left _ (inf_le_left.trans inf_le_left)).trans_eq hb₁).trans bot_le
          · rcases evalTerm_mix_compat hL ℳ μ f t₂ b with hb₂ | heq₂
            · exact ((inf_le_inf_left _ (inf_le_left.trans inf_le_right)).trans_eq hb₂).trans
                bot_le
            · rw [eval_equal, ← heq₁, ← heq₂]; exact inf_le_right.trans inf_le_right
  · refine iSup_le fun f ↦ ?_; rw [eval_equal, eval_equal, MixCompletion.eqVal_apply]
    calc p f ⊓ ℳ.eqVal (ℳ.evalTerm (fun v ↦ (μ v).2 (f v)) t₁)
            (ℳ.evalTerm (fun v ↦ (μ v).2 (f v)) t₂)
        = (⨆ c₀ : (PartitionOfUnity.top B).parts, (c₀ : B)) ⊓
            (p f ⊓ ℳ.eqVal (ℳ.evalTerm (fun v ↦ (μ v).2 (f v)) t₁)
              (ℳ.evalTerm (fun v ↦ (μ v).2 (f v)) t₂)) := by
          rw [(PartitionOfUnity.top B).iSup_parts, top_inf_eq]
      _ = ⨆ c₀ : (PartitionOfUnity.top B).parts, (c₀ : B) ⊓
            (p f ⊓ ℳ.eqVal (ℳ.evalTerm (fun v ↦ (μ v).2 (f v)) t₁)
              (ℳ.evalTerm (fun v ↦ (μ v).2 (f v)) t₂)) := iSup_inf_eq _ _
      _ ≤ _ := iSup_le fun c₀ ↦ by
        obtain ⟨a, ha_le, ha_eq⟩ := evalTerm_mix_witness hL ℳ μ f c₀ t₁
        obtain ⟨b, hb_le, hb_eq⟩ := evalTerm_mix_witness hL ℳ μ f c₀ t₂
        refine le_iSup_of_le a (le_iSup_of_le b ?_); rw [ha_eq, hb_eq]
        exact le_inf (le_inf (inf_le_right.trans (inf_le_left.trans ha_le))
          (inf_le_right.trans (inf_le_left.trans hb_le))) (inf_le_right.trans inf_le_right)

private lemma eval_rel_mix (hL : L.IsOmegaSig) (ℳ : BVStructure L B M)
    {W : Type u} [Finite W] (R : L.Rel) (ts : L.arity R → InfTerm L W) (μ : W → MixElem B M) :
    (MixCompletion hL ℳ).eval (.rel R ts) μ =
      ⨆ f : (v : W) → (μ v).1.parts,
        (⨅ v, ((f v : _) : B)) ⊓ ℳ.eval (.rel R ts) (fun v ↦ (μ v).2 (f v)) := by
  have : Finite (L.arity R) := hL R
  let p : ((v : W) → (μ v).1.parts) → B := fun f ↦ ⨅ v, ((f v : _) : B)
  refine le_antisymm ?_ ?_
  · rw [eval_rel, MixCompletion.relVal_apply]; refine iSup_le fun g ↦ ?_
    calc (⨅ i, (((MixCompletion hL ℳ).evalTerm μ (ts i)).1.coe (g i))) ⊓
            ℳ.relVal R (fun i ↦ ((MixCompletion hL ℳ).evalTerm μ (ts i)).2 (g i))
        = (⨆ f, p f) ⊓ ((⨅ i, (((MixCompletion hL ℳ).evalTerm μ (ts i)).1.coe (g i))) ⊓
            ℳ.relVal R (fun i ↦ ((MixCompletion hL ℳ).evalTerm μ (ts i)).2 (g i))) := by
          rw [PartitionOfUnity.iSup_iInf_parts_eq_top (fun v ↦ (μ v).1), top_inf_eq]
      _ = ⨆ f, p f ⊓ ((⨅ i, (((MixCompletion hL ℳ).evalTerm μ (ts i)).1.coe (g i))) ⊓
            ℳ.relVal R (fun i ↦ ((MixCompletion hL ℳ).evalTerm μ (ts i)).2 (g i))) :=
          iSup_inf_eq _ _
      _ ≤ ⨆ f, p f ⊓ ℳ.eval (.rel R ts) (fun v ↦ (μ v).2 (f v)) := iSup_mono fun f ↦
        le_inf inf_le_left <| by
          by_cases hc : ∀ i : L.arity R, ((MixCompletion hL ℳ).evalTerm μ (ts i)).2 (g i) =
              ℳ.evalTerm (fun v ↦ (μ v).2 (f v)) (ts i)
          · rw [eval_rel, ← funext hc]; exact inf_le_right.trans inf_le_right
          · push Not at hc; obtain ⟨i, hi⟩ := hc
            rcases evalTerm_mix_compat hL ℳ μ f (ts i) (g i) with hbot | heq
            · exact ((inf_le_inf_left _ (inf_le_left.trans (iInf_le _ i))).trans_eq hbot).trans
                bot_le
            · exact False.elim (hi heq)
  · refine iSup_le fun f ↦ ?_; rw [eval_rel, eval_rel, MixCompletion.relVal_apply]
    calc p f ⊓ ℳ.relVal R (fun i ↦ ℳ.evalTerm (fun v ↦ (μ v).2 (f v)) (ts i))
        = (⨆ c₀ : (PartitionOfUnity.top B).parts, (c₀ : B)) ⊓
            (p f ⊓ ℳ.relVal R (fun i ↦ ℳ.evalTerm (fun v ↦ (μ v).2 (f v)) (ts i))) := by
          rw [(PartitionOfUnity.top B).iSup_parts, top_inf_eq]
      _ = ⨆ c₀ : (PartitionOfUnity.top B).parts, (c₀ : B) ⊓
            (p f ⊓ ℳ.relVal R (fun i ↦ ℳ.evalTerm (fun v ↦ (μ v).2 (f v)) (ts i))) :=
          iSup_inf_eq _ _
      _ ≤ _ := iSup_le fun c₀ ↦ by
        choose g hg_le hg_eq using fun i ↦ evalTerm_mix_witness hL ℳ μ f c₀ (ts i)
        refine le_iSup_of_le g (le_inf
          (le_iInf fun i ↦ inf_le_right.trans (inf_le_left.trans (hg_le i))) ?_)
        rw [funext hg_eq]; exact inf_le_right.trans inf_le_right

private lemma eval_all_mix (hL : L.IsOmegaSig) (ℳ : BVStructure L B M)
    {W B_ : Type u} [Finite W] [Finite B_] (ψ : InfFormula L (W ⊕ B_))
    (ih : ∀ ν : W ⊕ B_ → MixElem B M, (MixCompletion hL ℳ).eval ψ ν =
      ⨆ f : (x : W ⊕ B_) → (ν x).1.parts,
        (⨅ x, ((f x : _) : B)) ⊓ ℳ.eval ψ (fun x ↦ (ν x).2 (f x)))
    (μ : W → MixElem B M) :
    (MixCompletion hL ℳ).eval (.all B_ ψ) μ =
      ⨆ f : (v : W) → (μ v).1.parts,
        (⨅ v, ((f v : _) : B)) ⊓ ℳ.eval (.all B_ ψ) (fun v ↦ (μ v).2 (f v)) := by
  let p : ((v : W) → (μ v).1.parts) → B := fun f ↦ ⨅ v, ((f v : _) : B)
  rw [eval_all]; refine le_antisymm ?_ ?_
  · calc (⨅ ν : B_ → MixElem B M, (MixCompletion hL ℳ).eval ψ (Sum.elim μ ν))
        = (⨆ f, p f) ⊓ ⨅ ν : B_ → MixElem B M, (MixCompletion hL ℳ).eval ψ (Sum.elim μ ν) := by
          rw [PartitionOfUnity.iSup_iInf_parts_eq_top (fun v ↦ (μ v).1), top_inf_eq]
      _ = ⨆ f, p f ⊓ ⨅ ν : B_ → MixElem B M, (MixCompletion hL ℳ).eval ψ (Sum.elim μ ν) :=
          iSup_inf_eq _ _
      _ ≤ ⨆ f, p f ⊓ ⨅ g : B_ → M, ℳ.eval ψ (Sum.elim (fun v ↦ (μ v).2 (f v)) g) :=
        iSup_mono fun f ↦ le_inf inf_le_left (le_iInf fun g ↦ by
          calc p f ⊓ ⨅ ν : B_ → MixElem B M, (MixCompletion hL ℳ).eval ψ (Sum.elim μ ν)
              ≤ p f ⊓ (MixCompletion hL ℳ).eval ψ (Sum.elim μ (MixCompletion.of ℳ ∘ g)) :=
                inf_le_inf_left _ (iInf_le _ (MixCompletion.of ℳ ∘ g))
            _ = (⨆ c₀ : (PartitionOfUnity.top B).parts, (c₀ : B)) ⊓ (p f ⊓
                  (MixCompletion hL ℳ).eval ψ (Sum.elim μ (MixCompletion.of ℳ ∘ g))) := by
                rw [(PartitionOfUnity.top B).iSup_parts, top_inf_eq]
            _ = ⨆ c₀ : (PartitionOfUnity.top B).parts, (c₀ : B) ⊓ (p f ⊓
                  (MixCompletion hL ℳ).eval ψ (Sum.elim μ (MixCompletion.of ℳ ∘ g))) :=
                iSup_inf_eq _ _
            _ ≤ ℳ.eval ψ (Sum.elim (fun v ↦ (μ v).2 (f v)) g) := by
              rw [ih (Sum.elim μ (MixCompletion.of ℳ ∘ g))]
              refine iSup_le fun c₀ ↦ ?_; rw [inf_iSup_eq, inf_iSup_eq]; refine iSup_le fun h ↦ ?_
              let h₀ : (x : W ⊕ B_) → (Sum.elim μ (MixCompletion.of ℳ ∘ g) x).1.parts :=
                fun x ↦ match x with | Sum.inl v => f v | Sum.inr _ => c₀
              by_cases heq : h = h₀
              · subst heq
                have hval : (fun x ↦ (Sum.elim μ (MixCompletion.of ℳ ∘ g) x).2 (h₀ x)) =
                    Sum.elim (fun v ↦ (μ v).2 (f v)) g := by funext x; cases x <;> rfl
                rw [hval]; exact inf_le_right.trans (inf_le_right.trans inf_le_right)
              · have hbot := PartitionOfUnity.iInf_parts_inf_eq_bot_of_ne
                  (fun x ↦ (Sum.elim μ (MixCompletion.of ℳ ∘ g) x).1) (Ne.symm heq)
                have hle₀ : (c₀ : B) ⊓ p f ≤ ⨅ x, ((h₀ x : _) : B) := le_iInf fun x ↦ by
                  cases x with
                  | inl v => exact inf_le_right.trans (iInf_le _ v) | inr _ => exact inf_le_left
                exact ((le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans hle₀)
                  (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans_eq hbot).trans
                  bot_le)
  · refine iSup_le fun f ↦ le_iInf fun ν ↦ ?_; rw [ih (Sum.elim μ ν)]
    calc p f ⊓ ℳ.eval (.all B_ ψ) (fun v ↦ (μ v).2 (f v))
        = (⨆ c : (b : B_) → (ν b).1.parts, ⨅ b, ((c b : _) : B)) ⊓
            (p f ⊓ ℳ.eval (.all B_ ψ) (fun v ↦ (μ v).2 (f v))) := by
          rw [PartitionOfUnity.iSup_iInf_parts_eq_top (fun b ↦ (ν b).1), top_inf_eq]
      _ = ⨆ c : (b : B_) → (ν b).1.parts, (⨅ b, ((c b : _) : B)) ⊓
            (p f ⊓ ℳ.eval (.all B_ ψ) (fun v ↦ (μ v).2 (f v))) := iSup_inf_eq _ _
      _ ≤ _ := iSup_le fun c ↦ by
        let h : (x : W ⊕ B_) → (Sum.elim μ ν x).1.parts :=
          fun x ↦ match x with | Sum.inl v => f v | Sum.inr b => c b
        refine le_iSup_of_le h (le_inf (le_iInf fun x ↦ by cases x with
          | inl v => exact inf_le_right.trans (inf_le_left.trans (iInf_le _ v))
          | inr b => exact inf_le_left.trans (iInf_le _ b)) ?_)
        have hval : (fun x ↦ (Sum.elim μ ν x).2 (h x)) =
            Sum.elim (fun v ↦ (μ v).2 (f v)) (fun b ↦ (ν b).2 (c b)) := by
          funext x; cases x <;> rfl
        rw [hval, eval_all]; exact inf_le_right.trans (inf_le_right.trans (iInf_le _ _))

private lemma eval_ex_mix (hL : L.IsOmegaSig) (ℳ : BVStructure L B M)
    {W B_ : Type u} (ψ : InfFormula L (W ⊕ B_))
    (ih : ∀ ν : W ⊕ B_ → MixElem B M, (MixCompletion hL ℳ).eval ψ ν =
      ⨆ f : (x : W ⊕ B_) → (ν x).1.parts,
        (⨅ x, ((f x : _) : B)) ⊓ ℳ.eval ψ (fun x ↦ (ν x).2 (f x)))
    (μ : W → MixElem B M) :
    (MixCompletion hL ℳ).eval (.ex B_ ψ) μ =
      ⨆ f : (v : W) → (μ v).1.parts,
        (⨅ v, ((f v : _) : B)) ⊓ ℳ.eval (.ex B_ ψ) (fun v ↦ (μ v).2 (f v)) := by
  rw [eval_ex]; refine le_antisymm ?_ ?_
  · refine iSup_le fun ν ↦ ?_; rw [ih (Sum.elim μ ν)]; refine iSup_le fun h ↦ ?_
    let f : (v : W) → (μ v).1.parts := fun v ↦ h (Sum.inl v)
    let g : B_ → M := fun b ↦ (ν b).2 (h (Sum.inr b))
    refine le_iSup_of_le f (le_inf (inf_le_left.trans (le_iInf fun v ↦ iInf_le _ (Sum.inl v))) ?_)
    rw [eval_ex]; refine inf_le_right.trans (le_iSup_of_le g ?_)
    have hval : (fun x ↦ (Sum.elim μ ν x).2 (h x)) = Sum.elim (fun v ↦ (μ v).2 (f v)) g := by
      funext x; cases x <;> rfl
    rw [hval]
  · refine iSup_le fun f ↦ ?_; rw [eval_ex, inf_iSup_eq]
    refine iSup_le fun g ↦ le_iSup_of_le (MixCompletion.of ℳ ∘ g) ?_
    rw [ih (Sum.elim μ (MixCompletion.of ℳ ∘ g))]
    calc (⨅ v, ((f v : _) : B)) ⊓ ℳ.eval ψ (Sum.elim (fun v ↦ (μ v).2 (f v)) g)
        = (⨆ c₀ : (PartitionOfUnity.top B).parts, (c₀ : B)) ⊓
            ((⨅ v, ((f v : _) : B)) ⊓ ℳ.eval ψ (Sum.elim (fun v ↦ (μ v).2 (f v)) g)) := by
          rw [(PartitionOfUnity.top B).iSup_parts, top_inf_eq]
      _ = ⨆ c₀ : (PartitionOfUnity.top B).parts, (c₀ : B) ⊓
            ((⨅ v, ((f v : _) : B)) ⊓ ℳ.eval ψ (Sum.elim (fun v ↦ (μ v).2 (f v)) g)) :=
          iSup_inf_eq _ _
      _ ≤ _ := iSup_le fun c₀ ↦ by
        let h : (x : W ⊕ B_) → (Sum.elim μ (MixCompletion.of ℳ ∘ g) x).1.parts :=
          fun x ↦ match x with | Sum.inl v => f v | Sum.inr _ => c₀
        refine le_iSup_of_le h (le_inf (le_iInf fun x ↦ by cases x with
          | inl v => exact inf_le_right.trans (inf_le_left.trans (iInf_le _ v))
          | inr _ => exact inf_le_left) ?_)
        have hval : (fun x ↦ (Sum.elim μ (MixCompletion.of ℳ ∘ g) x).2 (h x)) =
            Sum.elim (fun v ↦ (μ v).2 (f v)) g := by funext x; cases x <;> rfl
        rw [hval]; exact inf_le_right.trans inf_le_right

/-- Partition-refinement evaluation formula for `MixCompletion`: on any finite free-variable type
`V` and $\mathrm{L}_{\infty\omega}$-formula `φ`, evaluation under `μ : V → MixElem B M` equals the
supremum over `f : (v : V) → (μ v).1.parts` of
`(⨅ v, (f v : B)) ⊓ ℳ.eval φ (fun v ↦ (μ v).2 (f v))`. -/
theorem MixCompletion.eval_eq_iSup (hL : L.IsOmegaSig) (ℳ : BVStructure L B M)
    {V : Type u} [Finite V] {φ : InfFormula L V} (hφ : φ.IsInLInfOmega)
    (μ : V → MixElem B M) :
    (MixCompletion hL ℳ).eval φ μ =
      ⨆ f : (v : V) → (μ v).1.parts,
        (⨅ v, ((f v : _) : B)) ⊓ ℳ.eval φ (fun v ↦ (μ v).2 (f v)) := by
  have hmain : ∀ {W : Type u} (ψ : InfFormula L W), Finite W → ψ.IsInLInfOmega →
      ∀ ν : W → MixElem B M, (MixCompletion hL ℳ).eval ψ ν =
        ⨆ f : (v : W) → (ν v).1.parts,
          (⨅ v, ((f v : _) : B)) ⊓ ℳ.eval ψ (fun v ↦ (ν v).2 (f v)) := by
    intro W ψ; induction ψ with
    | equal t₁ t₂ => exact fun _ _ ↦ eval_equal_mix hL ℳ t₁ t₂
    | rel R ts => exact fun _ _ ↦ eval_rel_mix hL ℳ R ts
    | neg _ ih =>
      intro hfin hφ μ; rw [eval_neg, ih hfin hφ μ, PartitionOfUnity.compl_iSup_iInf_parts]; rfl
    | conj _ _ ih =>
      intro hfin hφ μ; simp only [eval_conj, ih _ hfin (hφ _) μ]
      exact PartitionOfUnity.iInf_iSup_iInf_parts (fun v ↦ (μ v).1) _
    | disj _ _ ih =>
      intro hfin hφ μ; simp only [eval_disj, ih _ hfin (hφ _) μ]; rw [iSup_comm]
      exact iSup_congr fun _ ↦ (inf_iSup_eq _ _).symm
    | all B_ ψ ih =>
      intro hfin hφ μ; have : Finite B_ := hφ.1
      exact eval_all_mix hL ℳ ψ (fun ν ↦ ih inferInstance hφ.2 ν) μ
    | ex B_ ψ ih =>
      intro hfin hφ μ; have : Finite B_ := hφ.1
      exact eval_ex_mix hL ℳ ψ (fun ν ↦ ih inferInstance hφ.2 ν) μ
  exact hmain φ ‹Finite V› hφ μ

private theorem MixCompletion.eval_of_finite (hL : L.IsOmegaSig) (ℳ : BVStructure L B M)
    {V : Type u} [Finite V] {φ : InfFormula L V} (hφ : φ.IsInLInfOmega) (ρ : V → M) :
    (MixCompletion hL ℳ).eval φ (MixCompletion.of ℳ ∘ ρ) = ℳ.eval φ ρ := by
  rw [MixCompletion.eval_eq_iSup hL ℳ hφ (MixCompletion.of ℳ ∘ ρ)]
  have heq : (⨆ f : V → (PartitionOfUnity.top B).parts, (⨅ v, ((f v : _) : B)) ⊓ ℳ.eval φ ρ) =
      (⨆ f : V → (PartitionOfUnity.top B).parts, ⨅ v, ((f v : _) : B)) ⊓ ℳ.eval φ ρ :=
    (iSup_inf_eq _ _).symm
  change (⨆ f : V → (PartitionOfUnity.top B).parts, (⨅ v, ((f v : _) : B)) ⊓ ℳ.eval φ ρ) = _
  rw [heq, PartitionOfUnity.iSup_iInf_parts_eq_top (fun _ : V ↦ PartitionOfUnity.top B), top_inf_eq]

/-- **Truth-Value Preservation for `MixCompletion` (`MixCompletion.eval_of`)**: for **every**
$\mathrm{L}_{\infty\omega}$-formula `φ : InfFormula L V` (over arbitrary `V : Type u`) and every
assignment `ρ : V → M`, `(MixCompletion hL ℳ).eval φ (MixCompletion.of ℳ ∘ ρ) = ℳ.eval φ ρ`. -/
theorem MixCompletion.eval_of (hL : L.IsOmegaSig) (ℳ : BVStructure L B M)
    {V : Type u} {φ : InfFormula L V} (hφ : φ.IsInLInfOmega) (ρ : V → M) :
    (MixCompletion hL ℳ).eval φ (MixCompletion.of ℳ ∘ ρ) = ℳ.eval φ ρ := by
  let L' := L.withConstants V
  have hL' : L'.IsOmegaSig := L.withConstants_isOmegaSig hL V
  let σ : V → InfTerm L' PEmpty.{u + 1} := fun v ↦ .const (Sum.inr v)
  let ψ : InfFormula L' PEmpty.{u + 1} :=
    (φ.mapHom (RelSignature.Hom.withConstantsInl L V)).subst σ
  have hψ : ψ.IsInLInfOmega := (hφ.mapHom (RelSignature.Hom.withConstantsInl L V)).subst σ
  let ℳ' : BVStructure L' B M := ℳ.expandConstants ρ
  let 𝒩' : BVStructure L' B (MixElem B M) :=
    (MixCompletion hL ℳ).expandConstants (MixCompletion.of ℳ ∘ ρ)
  have h𝒩_const : (MixCompletion hL' ℳ').constVal = 𝒩'.constVal := funext fun c ↦ by cases c <;> rfl
  have h𝒩_eval : 𝒩'.eval ψ PEmpty.elim = (MixCompletion hL' ℳ').eval ψ PEmpty.elim := by
    have hupd : 𝒩' = (MixCompletion hL' ℳ').updateConst 𝒩'.constVal := rfl
    rw [hupd]
    exact eval_congr_constVal (MixCompletion hL' ℳ') 𝒩'.constVal ψ PEmpty.elim
      fun c _ ↦ congrFun h𝒩_const c
  have hev₁ : ℳ'.eval ψ PEmpty.elim = ℳ.eval φ ρ := by
    rw [eval_subst]
    have hsub : (fun v ↦ ℳ'.evalTerm PEmpty.elim (σ v)) = ρ := rfl
    rw [hsub, ← eval_reduct, reduct_expandConstants]
  have hev₂ : 𝒩'.eval ψ PEmpty.elim = (MixCompletion hL ℳ).eval φ (MixCompletion.of ℳ ∘ ρ) := by
    rw [eval_subst]
    have hsub : (fun v ↦ 𝒩'.evalTerm PEmpty.elim (σ v)) = MixCompletion.of ℳ ∘ ρ := rfl
    rw [hsub, ← eval_reduct, reduct_expandConstants]
  have hemp : MixCompletion.of ℳ' ∘ (PEmpty.elim : PEmpty.{u + 1} → M) = PEmpty.elim :=
    funext fun x ↦ x.elim
  calc (MixCompletion hL ℳ).eval φ (MixCompletion.of ℳ ∘ ρ)
      = 𝒩'.eval ψ PEmpty.elim := hev₂.symm
    _ = (MixCompletion hL' ℳ').eval ψ (MixCompletion.of ℳ' ∘ PEmpty.elim) := by rw [hemp, h𝒩_eval]
    _ = ℳ'.eval ψ PEmpty.elim := MixCompletion.eval_of_finite hL' ℳ' hψ PEmpty.elim
    _ = ℳ.eval φ ρ := hev₁

/-- **Sentence Truth-Value Preservation for `MixCompletion`**: for every
$\mathrm{L}_{\infty\omega}$-sentence `φ : InfSentence L`,
`(MixCompletion hL ℳ).evalSentence φ = ℳ.evalSentence φ`. -/
theorem MixCompletion.evalSentence_eq (hL : L.IsOmegaSig) (ℳ : BVStructure L B M)
    {φ : InfSentence L} (hφ : φ.IsInLInfOmega) :
    (MixCompletion hL ℳ).evalSentence φ = ℳ.evalSentence φ := by
  rw [evalSentence_def, evalSentence_def]
  have hemp : MixCompletion.of ℳ ∘ (PEmpty.elim : PEmpty.{u + 1} → M) = PEmpty.elim :=
    funext fun x ↦ x.elim
  rw [← hemp]; exact MixCompletion.eval_of hL ℳ hφ PEmpty.elim

end MixCompletion

end BVStructure

section MixingCompletionCorollaries

variable {L : RelSignature.{u}}

/-- Over a relational $\omega$-signature, every Boolean-satisfiable $\mathrm{L}_{\infty\omega}$
theory is $\mathrm{Sh}$-satisfiable (in carrier universe `max v w`). -/
theorem IsBVSatisfiable.isShSatisfiable_of_isOmegaSig (hL : L.IsOmegaSig)
    {Γ : Set (InfSentence L)} (hΓ : ∀ φ ∈ Γ, φ.IsInLInfOmega)
    (h : IsBVSatisfiable.{u, v, w} Γ) :
    IsShSatisfiable.{u, v, max v w} Γ := by
  obtain ⟨B, _, _, M, ℳ, hℳ⟩ := h
  refine ⟨B, inferInstance, inferInstance, MixElem B M,
    BVStructure.MixCompletion hL ℳ, BVStructure.MixCompletion.hasMixing hL ℳ, fun φ hφ ↦ ?_⟩
  rw [BVStructure.MixCompletion.evalSentence_eq hL ℳ (hΓ φ hφ)]; exact hℳ φ hφ

/-- Over a relational $\omega$-signature, `ModelsBVM` and `ModelsSh` coincide at universes
`(v, max v w)` for all $\mathrm{L}_{\infty\omega}$-theories `Γ` and `Δ`. -/
theorem modelsBVM_iff_modelsSh_of_isOmegaSig (hL : L.IsOmegaSig)
    {Γ Δ : Set (InfSentence L)} (hΓ : ∀ φ ∈ Γ, φ.IsInLInfOmega)
    (hΔ : ∀ ψ ∈ Δ, ψ.IsInLInfOmega) :
    ModelsBVM.{u, v, max v w} Γ Δ ↔ ModelsSh.{u, v, max v w} Γ Δ := by
  refine ⟨ModelsBVM.modelsSh, fun h B _ M ℳ ↦ ?_⟩
  have hle := h B (MixElem B M) (BVStructure.MixCompletion hL ℳ)
    (BVStructure.MixCompletion.hasMixing hL ℳ)
  have h₁ : (⨅ φ ∈ Γ, (BVStructure.MixCompletion hL ℳ).evalSentence φ) =
      ⨅ φ ∈ Γ, ℳ.evalSentence φ :=
    iInf_congr fun φ ↦ iInf_congr fun hφ ↦ BVStructure.MixCompletion.evalSentence_eq hL ℳ (hΓ φ hφ)
  have h₂ : (⨆ ψ ∈ Δ, (BVStructure.MixCompletion hL ℳ).evalSentence ψ) =
      ⨆ ψ ∈ Δ, ℳ.evalSentence ψ :=
    iSup_congr fun ψ ↦ iSup_congr fun hψ ↦ BVStructure.MixCompletion.evalSentence_eq hL ℳ (hΔ ψ hψ)
  rwa [h₁, h₂] at hle

end MixingCompletionCorollaries

/-! ### Part 4: Concrete separating witness on `(Fin 2 → Bool)` over `natBinRelSig` -/

section SeparatingWitness

/-- A concrete `(Fin 2 → Bool)`-valued `BVStructure` on `Bool` over `natBinRelSig` with discrete
Boolean equality, failing the mixing property (`HasMixing`). -/
def twoCoordNonMixingBV : BVStructure natBinRelSig (Fin 2 → Bool) Bool where
  nonempty := ⟨false⟩
  eqVal x y := fun _ ↦ x == y
  eqVal_refl x := by funext _; simp
  eqVal_symm x y := by funext _; exact Bool.beq_comm
  eqVal_trans x y z := by
    intro _; change ((x == y) && (y == z)) ≤ (x == z); cases x <;> cases y <;> cases z <;> decide
  relVal _ xs := fun _ ↦ (xs (0 : Fin 2)) && !(xs (1 : Fin 2))
  relVal_congr R x y := by
    by_cases hxy : x = y
    · subst hxy; exact inf_le_right
    · have ⟨j, hj⟩ : ∃ j : natBinRelSig.arity R, x j ≠ y j := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      have hbot : (⨅ k : natBinRelSig.arity R, (fun _ : Fin 2 ↦ x k == y k)) = ⊥ :=
        le_bot_iff.mp ((iInf_le (fun k : natBinRelSig.arity R ↦ (fun _ : Fin 2 ↦ x k == y k))
          j).trans_eq (funext fun _ ↦ beq_eq_false_iff_ne.mpr hj))
      rw [hbot, bot_inf_eq]; exact bot_le
  constVal _ := false

/-- First coordinate atom `(true, false)` in `Fin 2 → Bool`. -/
def firstCoordAtom : Fin 2 → Bool := ![true, false]

/-- Second coordinate atom `(false, true)` in `Fin 2 → Bool`. -/
def secondCoordAtom : Fin 2 → Bool := ![false, true]

/-- `twoCoordNonMixingBV` does NOT satisfy `HasMixing`: no element of `Bool` glues `false` on
`firstCoordAtom` with `true` on `secondCoordAtom`. -/
theorem not_hasMixing_twoCoordNonMixingBV : ¬ twoCoordNonMixingBV.HasMixing := by
  intro hmix
  let A : Set (Fin 2 → Bool) := {firstCoordAtom, secondCoordAtom}
  have hA : A.Pairwise Disjoint := by
    rintro x (rfl | rfl) y (rfl | rfl) hne
    · exact False.elim (hne rfl)
    · rw [disjoint_iff]; funext i; fin_cases i <;> rfl
    · rw [disjoint_iff]; funext i; fin_cases i <;> rfl
    · exact False.elim (hne rfl)
  let τ : A → Bool := fun a ↦ decide (a.1 = secondCoordAtom)
  obtain ⟨m, hm⟩ := hmix A hA τ
  have hm0 := hm ⟨firstCoordAtom, Or.inl rfl⟩ 0
  have hm1 := hm ⟨secondCoordAtom, Or.inr rfl⟩ 1
  have hne12 : firstCoordAtom ≠ secondCoordAtom := fun h ↦ by
    have := congrFun h 0; simp [firstCoordAtom, secondCoordAtom] at this
  simp only [τ, hne12, decide_false, decide_true, twoCoordNonMixingBV] at hm0 hm1
  change true ≤ (m == false) at hm0
  change true ≤ (m == true) at hm1
  cases m
  · exact Bool.false_ne_true (le_antisymm (by decide) hm1)
  · exact Bool.false_ne_true (le_antisymm (by decide) hm0)

/-- Its mixing completion `BVStructure.MixCompletion isOmegaSig_natBinRelSig twoCoordNonMixingBV`
satisfies `HasMixing` while preserving the Boolean truth value of every
$\mathrm{L}_{\infty\omega}$-sentence over `natBinRelSig`. -/
theorem hasMixing_mixCompletion_twoCoordNonMixingBV :
    (BVStructure.MixCompletion isOmegaSig_natBinRelSig twoCoordNonMixingBV).HasMixing ∧
    ∀ φ : InfSentence natBinRelSig, φ.IsInLInfOmega →
      (BVStructure.MixCompletion isOmegaSig_natBinRelSig twoCoordNonMixingBV).evalSentence φ =
        twoCoordNonMixingBV.evalSentence φ :=
  ⟨BVStructure.MixCompletion.hasMixing isOmegaSig_natBinRelSig twoCoordNonMixingBV,
    fun _ hφ ↦ BVStructure.MixCompletion.evalSentence_eq
      isOmegaSig_natBinRelSig twoCoordNonMixingBV hφ⟩

end SeparatingWitness

/-! ### Part 5: Open conjecture on non-mixing $\mathrm{L}_{\infty\infty}$-theories -/

section OpenConjecture

/-- **Santiago–Viale Non-Mixing $\mathrm{L}_{\infty\infty}$ Conjecture**: there exists a relational
$\omega$-signature `L` and a Boolean-satisfiable set `T` of $\mathrm{L}_{\infty\infty}$-sentences
over `L` (`IsBVSatisfiable.{u, v, v} T`) that admits no Boolean-valued model with the mixing
property (`¬ IsShSatisfiable.{u, v, v} T`). By contrast,
`IsBVSatisfiable.isShSatisfiable_of_isOmegaSig` establishes that no such theory can consist solely
of $\mathrm{L}_{\infty\omega}$-sentences.

Literature: Juan M. Santiago and Matteo Viale, "Boolean valued semantics for infinitary logics",
*Annals of Pure and Applied Logic* 175 (2024), 103333, DOI `10.1016/j.apal.2023.103333`. -/
def NonMixingSatisfiableTheoryConjecture : Prop :=
  ∃ (L : RelSignature.{u}), L.IsOmegaSig ∧
    ∃ T : Set (InfSentence L), IsBVSatisfiable.{u, v, v} T ∧ ¬ IsShSatisfiable.{u, v, v} T

theorem nonMixingSatisfiableTheoryConjecture_def :
    NonMixingSatisfiableTheoryConjecture.{u, v} =
      (∃ (L : RelSignature.{u}), L.IsOmegaSig ∧
        ∃ T : Set (InfSentence L), IsBVSatisfiable.{u, v, v} T ∧ ¬ IsShSatisfiable.{u, v, v} T) :=
  rfl

@[simp, grind =]
theorem nonMixingSatisfiableTheoryConjecture_iff :
    NonMixingSatisfiableTheoryConjecture.{u, v} ↔
      ∃ (L : RelSignature.{u}), L.IsOmegaSig ∧
        ∃ T : Set (InfSentence L), IsBVSatisfiable.{u, v, v} T ∧ ¬ IsShSatisfiable.{u, v, v} T :=
  Iff.rfl

/-- Under `NonMixingSatisfiableTheoryConjecture`, any witnessing Boolean-satisfiable theory `T`
over a relational $\omega$-signature necessarily contains at least one sentence outside
$\mathrm{L}_{\infty\omega}$ (`¬ φ.IsInLInfOmega`), since `MixCompletion` upgrades every
Boolean-valued model of an $\mathrm{L}_{\infty\omega}$-theory to a mixing model. -/
theorem NonMixingSatisfiableTheoryConjecture.exists_not_isInLInfOmega
    (h : NonMixingSatisfiableTheoryConjecture.{u, v}) :
    ∃ (L : RelSignature.{u}), L.IsOmegaSig ∧
      ∃ T : Set (InfSentence L), IsBVSatisfiable.{u, v, v} T ∧ ¬ IsShSatisfiable.{u, v, v} T ∧
        ∃ φ ∈ T, ¬ φ.IsInLInfOmega := by
  obtain ⟨L, hL, T, hBV, hNotSh⟩ := h
  refine ⟨L, hL, T, hBV, hNotSh, ?_⟩
  by_contra hall
  push Not at hall
  exact hNotSh (hBV.isShSatisfiable_of_isOmegaSig hL hall)

end OpenConjecture

end InfinitaryLogic
