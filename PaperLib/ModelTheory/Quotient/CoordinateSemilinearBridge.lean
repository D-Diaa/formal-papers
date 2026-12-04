module

public import PaperLib.ModelTheory.Interpretation.CoordinateInterpretation
public import PaperLib.ModelTheory.Arithmetic.HybridLinear
public import PaperLib.ModelTheory.QuantifierElimination.CooperPresburger

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Image
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.ModelTheory.Arithmetic.Presburger.Definability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coordinate Interpretations, Integer Differences, Modular Quotients, and Semilinearity

This module bridges first-order coordinate interpretations
(`FirstOrder.Language.CoordinateInterpretation`) with Presburger definability and hybrid linear
sets (`Presburger.HybridLinearRep`, `Presburger.LinearSetRep`, `IsSemilinearSet`). All results
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.ModelTheory.Quotient.coordPullback`,
  `PaperLib.ModelTheory.Quotient.coordPullbackFin`:
  coordinate-tuple pullbacks along a `d`-dimensional coordinate interpretation with Boolean,
  kernel-saturation, quotient-factoring, and semilinear pullback preservation theorems
  (`coordInterp_preserves_presburgerDef`, `coordInterp_preserves_orderedPresburgerDef`).
- `PaperLib.ModelTheory.Quotient.intInNatPairInterp`,
  `PaperLib.ModelTheory.Quotient.intPairQuotOrderedEquiv`,
  `PaperLib.ModelTheory.Quotient.intPairKernelLinearRep`,
  `PaperLib.ModelTheory.Quotient.intPairOrderLinearRep`,
  `PaperLib.ModelTheory.Quotient.intPairStrictOrderHybridRep`,
  `PaperLib.ModelTheory.Quotient.intInNatPair_coordInterp_kernelQuot`:
  canonical `2`-coordinate difference interpretation `(a, b) ↦ (a : ℤ) - (b : ℤ)` of
  `⟨ℤ; 0, 1, +, ≤⟩` inside `⟨ℕ; 0, 1, +, ≤⟩`, quotient equivalence `Q ≃[orderedPresburger] ℤ`,
  full `IsDeltaToDeltaInterpretation Set.univ Set.univ` syntactic translation (including `<`),
  explicit linear/hybrid representations of `=`, `≤`, `<`, and semilinear pullbacks.
- `PaperLib.ModelTheory.Quotient.modularGroupCoordInterp`,
  `PaperLib.ModelTheory.Quotient.modularKernelHybridRep`,
  `PaperLib.ModelTheory.Quotient.modularCosetLinearRep`,
  `PaperLib.ModelTheory.Quotient.modQuotPresburgerEquiv`,
  `PaperLib.ModelTheory.Quotient.modularGroup_coordInterp_presburger`:
  canonical `1`-coordinate congruence-quotient interpretation `x ↦ (x : ZMod m)` of
  `(ZMod m, 0, 1, +)` in `(ℕ, 0, 1, +)` for `[NeZero m]`, quotient equivalence
  `Q ≃[presburger] ZMod m`, hybrid linear kernel representation, full
  `IsDeltaToDeltaInterpretation`, semilinear pullbacks, and `m = 0` failure witnesses.
-/

universe u v u' v' w w'

open FirstOrder FirstOrder.Language FirstOrder.OrderedPresburger
open PaperLib.FirstOrder.Presburger Presburger Set Pointwise

namespace PaperLib.ModelTheory.Quotient

public section

/-! ### 1. Coordinate Pullbacks and Semilinear Preservation -/

section CoordPullback

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} {d : ℕ} {α : Type*}

/-- Pullback of `S : Set (α → N)` along `I : L.CoordinateInterpretation M N d`, consisting of
flattened tuples `x : α × Fin d → M` whose `α`-blocks lie in `I.domain` and map into `S`. -/
def coordPullback (I : L.CoordinateInterpretation M N d) (S : Set (α → N)) :
    Set (α × Fin d → M) :=
  {x | (∀ i : α, (fun j ↦ x (i, j)) ∈ I.domain) ∧
       (fun i : α ↦ I.interpFun (fun j ↦ x (i, j))) ∈ S}

/-- Definitional unfolding of `coordPullback`. -/
theorem coordPullback_def (I : L.CoordinateInterpretation M N d) (S : Set (α → N)) :
    coordPullback I S =
      {x | (∀ i : α, (fun j ↦ x (i, j)) ∈ I.domain) ∧
           (fun i : α ↦ I.interpFun (fun j ↦ x (i, j))) ∈ S} := by rfl

/-- Membership criterion for `coordPullback`. -/
@[grind =] theorem mem_coordPullback_iff (I : L.CoordinateInterpretation M N d)
    (S : Set (α → N)) (x : α × Fin d → M) :
    x ∈ coordPullback I S ↔
      (∀ i : α, (fun j ↦ x (i, j)) ∈ I.domain) ∧
        (fun i : α ↦ I.interpFun (fun j ↦ x (i, j))) ∈ S := by rfl

/-- The coordinate pullback of `Set.univ` isolates tuples whose blocks lie in `I.domain`. -/
@[simp, grind =] theorem coordPullback_univ (I : L.CoordinateInterpretation M N d) :
    coordPullback I (Set.univ : Set (α → N)) =
      {x : α × Fin d → M | ∀ i : α, (fun j ↦ x (i, j)) ∈ I.domain} := by
  ext x; simp [mem_coordPullback_iff]

/-- The coordinate pullback of `∅` is `∅`. -/
@[simp, grind =] theorem coordPullback_empty (I : L.CoordinateInterpretation M N d) :
    coordPullback I (∅ : Set (α → N)) = ∅ := by
  ext x; simp [mem_coordPullback_iff]

/-- Coordinate pullback is monotone in the target set `S`. -/
theorem coordPullback_mono (I : L.CoordinateInterpretation M N d) {S T : Set (α → N)}
    (hST : S ⊆ T) : coordPullback I S ⊆ coordPullback I T := fun _ hx ↦ ⟨hx.1, hST hx.2⟩

/-- Coordinate pullback distributes over intersections. -/
@[simp] theorem coordPullback_inter (I : L.CoordinateInterpretation M N d) (S T : Set (α → N)) :
    coordPullback I (S ∩ T) = coordPullback I S ∩ coordPullback I T := by
  ext x; simp only [mem_coordPullback_iff, mem_inter_iff]; tauto

/-- Coordinate pullback distributes over unions. -/
@[simp] theorem coordPullback_union (I : L.CoordinateInterpretation M N d) (S T : Set (α → N)) :
    coordPullback I (S ∪ T) = coordPullback I S ∪ coordPullback I T := by
  ext x; simp only [mem_coordPullback_iff, mem_union]; tauto

/-- Coordinate pullback distributes over set differences. -/
@[simp] theorem coordPullback_sdiff (I : L.CoordinateInterpretation M N d) (S T : Set (α → N)) :
    coordPullback I (S \ T) = coordPullback I S \ coordPullback I T := by
  ext x; simp only [mem_coordPullback_iff, mem_sdiff]; tauto

/-- Coordinate pullback of a complement is the relative complement inside the domain pullback. -/
theorem coordPullback_compl (I : L.CoordinateInterpretation M N d) (S : Set (α → N)) :
    coordPullback I Sᶜ = coordPullback I (Set.univ : Set (α → N)) \ coordPullback I S := by
  ext x; simp only [mem_coordPullback_iff, mem_compl_iff, mem_sdiff, mem_univ]; tauto

/-- When `I.domain = Set.univ`, `coordPullback` commutes directly with complement. -/
theorem coordPullback_compl_of_domain_univ (I : L.CoordinateInterpretation M N d)
    (hdom : I.domain = Set.univ) (S : Set (α → N)) :
    coordPullback I Sᶜ = (coordPullback I S)ᶜ := by
  ext x; simp [mem_coordPullback_iff, hdom]

/-- Membership in `coordPullback` is invariant under coordinatewise `I.kernelSetoid` equivalence. -/
theorem coordPullback_kernelSetoid_invariant (I : L.CoordinateInterpretation M N d)
    (S : Set (α → N)) {x y : α × Fin d → M}
    (hx : ∀ i : α, (fun j ↦ x (i, j)) ∈ I.domain)
    (hy : ∀ i : α, (fun j ↦ y (i, j)) ∈ I.domain)
    (hker : ∀ i : α, I.kernelSetoid.r ⟨fun j ↦ x (i, j), hx i⟩ ⟨fun j ↦ y (i, j), hy i⟩) :
    x ∈ coordPullback I S ↔ y ∈ coordPullback I S := by
  have heq : (fun i : α ↦ I.interpFun (fun j ↦ x (i, j))) =
      (fun i : α ↦ I.interpFun (fun j ↦ y (i, j))) :=
    funext fun i ↦ (I.kernelSetoid_rel_iff _ _).1 (hker i)
  simp only [mem_coordPullback_iff, hx, hy, heq]

/-- Under `I.IsSurjectiveOnDomain`, `coordPullback` factors through `I.quotientEquiv`. -/
theorem mem_coordPullback_iff_quotientEquiv (I : L.CoordinateInterpretation M N d)
    (hsurj : I.IsSurjectiveOnDomain) (S : Set (α → N)) (x : α × Fin d → M) :
    x ∈ coordPullback I S ↔
      ∃ hx : ∀ i : α, (fun j ↦ x (i, j)) ∈ I.domain,
        (fun i : α ↦ I.quotientEquiv hsurj
          (Quotient.mk I.kernelSetoid ⟨fun j ↦ x (i, j), hx i⟩)) ∈ S := by
  constructor
  · rintro ⟨hx, hS⟩
    exact ⟨hx, by simpa only [CoordinateInterpretation.quotientEquiv_apply] using hS⟩
  · rintro ⟨hx, hS⟩
    exact ⟨hx, by simpa only [CoordinateInterpretation.quotientEquiv_apply] using hS⟩

/-- Under `I.IsSurjectiveOnDomain`, the interpreted image of `coordPullback I S` equals `S`. -/
theorem image_coordPullback_eq_of_isSurjectiveOnDomain (I : L.CoordinateInterpretation M N d)
    (hsurj : I.IsSurjectiveOnDomain) (S : Set (α → N)) :
    (fun (x : α × Fin d → M) (i : α) ↦ I.interpFun (fun j ↦ x (i, j))) ''
      coordPullback I S = S := by
  ext g; constructor
  · rintro ⟨x, hx, rfl⟩; exact hx.2
  · intro hg; choose a ha_dom ha_eq using fun i : α ↦ hsurj (g i)
    refine ⟨Function.uncurry a, ⟨ha_dom, ?_⟩, funext ha_eq⟩
    simpa only [Function.uncurry_apply_pair, ha_eq] using hg

/-- Finite-arity flat version of `coordPullback` mapping `S : Set (Fin k → N)` to
`Set (Fin (k * d) → M)` via `finProdFinEquiv`. -/
def coordPullbackFin {k d : ℕ} (I : L.CoordinateInterpretation M N d)
    (S : Set (Fin k → N)) : Set (Fin (k * d) → M) :=
  {x | (x ∘ finProdFinEquiv) ∈ coordPullback I S}

/-- Definitional unfolding of `coordPullbackFin`. -/
theorem coordPullbackFin_def {k d : ℕ} (I : L.CoordinateInterpretation M N d)
    (S : Set (Fin k → N)) :
    coordPullbackFin I S = {x | (x ∘ finProdFinEquiv) ∈ coordPullback I S} := by rfl

/-- Membership criterion for `coordPullbackFin`. -/
@[grind =] theorem mem_coordPullbackFin_iff {k d : ℕ}
    (I : L.CoordinateInterpretation M N d) (S : Set (Fin k → N)) (x : Fin (k * d) → M) :
    x ∈ coordPullbackFin I S ↔
      (∀ i : Fin k, (fun j : Fin d ↦ x (finProdFinEquiv (i, j))) ∈ I.domain) ∧
        (fun i : Fin k ↦ I.interpFun (fun j : Fin d ↦ x (finProdFinEquiv (i, j)))) ∈ S := by rfl

/-- `coordPullbackFin` distributes over intersections. -/
@[simp] theorem coordPullbackFin_inter {k d : ℕ} (I : L.CoordinateInterpretation M N d)
    (S T : Set (Fin k → N)) :
    coordPullbackFin I (S ∩ T) = coordPullbackFin I S ∩ coordPullbackFin I T := by
  ext x; simp only [mem_coordPullbackFin_iff, mem_inter_iff]; tauto

/-- `coordPullbackFin` distributes over unions. -/
@[simp] theorem coordPullbackFin_union {k d : ℕ} (I : L.CoordinateInterpretation M N d)
    (S T : Set (Fin k → N)) :
    coordPullbackFin I (S ∪ T) = coordPullbackFin I S ∪ coordPullbackFin I T := by
  ext x; simp only [mem_coordPullbackFin_iff, mem_union]; tauto

/-- `coordPullbackFin` distributes over set differences. -/
@[simp] theorem coordPullbackFin_sdiff {k d : ℕ} (I : L.CoordinateInterpretation M N d)
    (S T : Set (Fin k → N)) :
    coordPullbackFin I (S \ T) = coordPullbackFin I S \ coordPullbackFin I T := by
  ext x; simp only [mem_coordPullbackFin_iff, mem_sdiff]; tauto

/-- Under `I.IsSurjectiveOnDomain`, the interpreted image of `coordPullbackFin I S` equals `S`. -/
theorem image_coordPullbackFin_eq_of_isSurjectiveOnDomain {k d : ℕ}
    (I : L.CoordinateInterpretation M N d) (hsurj : I.IsSurjectiveOnDomain)
    (S : Set (Fin k → N)) :
    (fun (x : Fin (k * d) → M) (i : Fin k) ↦
      I.interpFun (fun j ↦ x (finProdFinEquiv (i, j)))) '' coordPullbackFin I S = S := by
  ext g; constructor
  · rintro ⟨x, hx, rfl⟩; exact hx.2
  · intro hg; choose a ha_dom ha_eq using fun i : Fin k ↦ hsurj (g i)
    refine ⟨(Function.uncurry a) ∘ finProdFinEquiv.symm, ⟨?_, ?_⟩, ?_⟩
    · intro i; simpa only [Function.comp_apply, Equiv.symm_apply_apply,
        Function.uncurry_apply_pair] using ha_dom i
    · simpa only [Function.comp_apply, Equiv.symm_apply_apply, Function.uncurry_apply_pair,
        ha_eq] using hg
    · funext i; simp only [Function.comp_apply, Equiv.symm_apply_apply,
        Function.uncurry_apply_pair]; exact ha_eq i

private theorem coordPullbackFin_eq_image_comp {k d : ℕ}
    (I : L.CoordinateInterpretation ℕ N d) (S : Set (Fin k → N)) :
    (fun g : Fin k × Fin d → ℕ ↦ g ∘ finProdFinEquiv.symm) '' coordPullback I S =
      coordPullbackFin I S := by
  ext x; simp only [mem_image, coordPullbackFin_def, mem_ofPred_eq]; constructor
  · rintro ⟨g, hg, rfl⟩
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using hg
  · intro hx; refine ⟨x ∘ finProdFinEquiv, hx, ?_⟩
    ext i; simp only [Function.comp_apply, Equiv.apply_symm_apply]

/-- If `I.domain` is semilinear in `Fin d → ℕ` and `α` is finite, then `coordPullback I Set.univ`
is semilinear in `α × Fin d → ℕ`. -/
theorem isSemilinearSet_coordPullback_domain {d : ℕ} {L : Language.{u, v}} {N : Type w'}
    [Finite α] (I : L.CoordinateInterpretation ℕ N d) (hdom : IsSemilinearSet I.domain) :
    IsSemilinearSet (coordPullback I (Set.univ : Set (α → N))) := by
  have hdefAll : (∅ : Set ℕ).Definable Language.presburger
      (⋂ i : α, (fun g : α × Fin d → ℕ ↦ g ∘ fun j : Fin d ↦ (i, j)) ⁻¹' I.domain) :=
    Set.definable_iInter_of_finite fun i ↦ hdom.definable.preimage_comp (fun j : Fin d ↦ (i, j))
  have heq : (⋂ i : α, (fun g : α × Fin d → ℕ ↦ g ∘ fun j : Fin d ↦ (i, j)) ⁻¹' I.domain) =
      coordPullback I (Set.univ : Set (α → N)) := by
    ext x; simp only [mem_iInter, mem_preimage, coordPullback_univ, mem_ofPred_eq]; rfl
  rw [heq] at hdefAll; exact Language.presburger.definable_iff_isSemilinearSet.mp hdefAll

/-- Finite-arity flat version of `isSemilinearSet_coordPullback_domain`. -/
theorem isSemilinearSet_coordPullbackFin_domain {k d : ℕ} {L : Language.{u, v}} {N : Type w'}
    (I : L.CoordinateInterpretation ℕ N d) (hdom : IsSemilinearSet I.domain) :
    IsSemilinearSet (coordPullbackFin I (Set.univ : Set (Fin k → N))) := by
  have hdef : (∅ : Set ℕ).Definable Language.presburger
      (coordPullback I (Set.univ : Set (Fin k → N))) :=
    (isSemilinearSet_coordPullback_domain I hdom).definable
  have himg := hdef.image_comp_equiv finProdFinEquiv.symm
  rw [coordPullbackFin_eq_image_comp] at himg
  exact Language.presburger.definable_iff_isSemilinearSet.mp himg

/-- Abstract parameter-lift definability preservation: if `I` is a `Δ`-to-`Δ'` interpretation
for all formulas, `S` is `B`-definable in `L'`, and `coordPullback I Set.univ` is definable in `L`
over `Set.univ : Set M`, then `coordPullback I S` is definable in `L` over `Set.univ : Set M`. -/
theorem coordPullback_definable_of_isDeltaToDelta {L' : Language.{u', v'}}
    [L.Structure M] [L'.Structure N] {γ : Type*}
    (I : L.CoordinateInterpretation M N d) (B : Set N) (S : Set (α → N))
    (hdom : (Set.univ : Set M).Definable L (coordPullback I (Set.univ : Set (α → N))))
    (hinterp : I.IsDeltaToDeltaInterpretation
      (Set.univ : Set (L.Formula ((α × Fin d) ⊕ γ)))
      (Set.univ : Set (L'.Formula (α ⊕ B))))
    (hS : B.Definable L' S) :
    (Set.univ : Set M).Definable L (coordPullback I S) := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hS
  let φ' : L'.Formula (α ⊕ B) := φ.relabel (Equiv.sumComm B α)
  obtain ⟨φ_star, -, htrans⟩ := hinterp.2 φ' (Set.mem_univ φ')
  obtain ⟨c, hc⟩ := htrans (Subtype.val : B → N)
  let S_star : Set (α × Fin d → M) := {x | φ_star.Realize (Sum.elim x c)}
  have hdefStar : (Set.univ : Set M).Definable L S_star := by
    refine Set.definable_iff_exists_formula_sum.mpr ?_
    refine ⟨φ_star.relabel (Sum.elim Sum.inr (fun g : γ ↦ Sum.inl ⟨c g, Set.mem_univ _⟩)), ?_⟩
    ext x; simp only [S_star, mem_ofPred_eq, Formula.realize_relabel]
    exact iff_of_eq (congrArg φ_star.Realize (by ext (_ | _) <;> rfl))
  have heq : coordPullback I S = coordPullback I (Set.univ : Set (α → N)) ∩ S_star := by
    ext x
    simp only [mem_coordPullback_iff, mem_inter_iff, coordPullback_univ, mem_ofPred_eq, S_star]
    constructor
    · rintro ⟨hx, hmem⟩; refine ⟨hx, ?_⟩
      have hiff := hc (Function.curry x) hx
      change (φ_star.Realize (Sum.elim x c) ↔ _) at hiff; rw [hiff]
      have hmem' : φ.Realize (Sum.elim Subtype.val (fun i ↦ I.interpFun (fun j ↦ x (i, j)))) := by
        simpa only [hφ, mem_ofPred_eq] using hmem
      exact (Formula.realize_relabel.trans (iff_of_eq (congrArg φ.Realize (by
        funext z; cases z <;> rfl)))).mpr hmem'
    · rintro ⟨hx, hreal⟩; refine ⟨hx, ?_⟩
      have hiff := hc (Function.curry x) hx
      change (φ_star.Realize (Sum.elim x c) ↔ _) at hiff
      have hmem' : φ.Realize (Sum.elim Subtype.val (fun i ↦ I.interpFun (fun j ↦ x (i, j)))) :=
        (Formula.realize_relabel.trans (iff_of_eq (congrArg φ.Realize (by
          funext z; cases z <;> rfl)))).mp (hiff.mp hreal)
      simpa only [hφ, mem_ofPred_eq] using hmem'
  rw [heq]; exact hdom.inter hdefStar

/-- Coordinate interpretations from `Language.presburger` on `ℕ` preserve Presburger definability
and semilinearity under coordinate pullback. -/
theorem coordInterp_preserves_presburgerDef {L' : Language.{u', v'}}
    [L'.Structure N] [Finite α] {γ : Type*}
    (I : Language.presburger.CoordinateInterpretation ℕ N d) (B : Set N) (S : Set (α → N))
    (hdom : IsSemilinearSet I.domain)
    (hinterp : I.IsDeltaToDeltaInterpretation
      (Set.univ : Set (Language.presburger.Formula ((α × Fin d) ⊕ γ)))
      (Set.univ : Set (L'.Formula (α ⊕ B))))
    (hS : B.Definable L' S) :
    IsSemilinearSet (coordPullback I S) ∧
      ∀ A : Set ℕ, A.Definable Language.presburger (coordPullback I S) := by
  have hsem : IsSemilinearSet (coordPullback I S) :=
    Language.presburger.definable_iff_isSemilinearSet.mp
      (coordPullback_definable_of_isDeltaToDelta I B S
        (isSemilinearSet_coordPullback_domain I hdom).definable hinterp hS)
  exact ⟨hsem, fun _ ↦ Language.presburger.definable_iff_isSemilinearSet.mpr hsem⟩

/-- Coordinate interpretations from `Language.orderedPresburger` on `ℕ` preserve Presburger
definability and semilinearity under coordinate pullback. -/
theorem coordInterp_preserves_orderedPresburgerDef {L' : Language.{u', v'}}
    [L'.Structure N] [Finite α] {γ : Type*}
    (I : Language.orderedPresburger.CoordinateInterpretation ℕ N d) (B : Set N) (S : Set (α → N))
    (hdom : IsSemilinearSet I.domain)
    (hinterp : I.IsDeltaToDeltaInterpretation
      (Set.univ : Set (Language.orderedPresburger.Formula ((α × Fin d) ⊕ γ)))
      (Set.univ : Set (L'.Formula (α ⊕ B))))
    (hS : B.Definable L' S) :
    IsSemilinearSet (coordPullback I S) ∧
      ∀ A : Set ℕ, A.Definable Language.orderedPresburger (coordPullback I S) := by
  have hsem : IsSemilinearSet (coordPullback I S) :=
    definable_orderedPresburger_iff_isSemilinearSet.mp
      (coordPullback_definable_of_isDeltaToDelta I B S
        (definable_orderedPresburger_iff_isSemilinearSet.mpr
          (isSemilinearSet_coordPullback_domain I hdom)) hinterp hS)
  exact ⟨hsem, fun _ ↦ definable_orderedPresburger_iff_isSemilinearSet.mpr hsem⟩

/-- Finite-arity flat semilinearity preservation for `Language.presburger` coordinate
interpretations. -/
theorem coordInterp_preserves_presburgerDef_fin {k d : ℕ} {L' : Language.{u', v'}}
    [L'.Structure N] {γ : Type*}
    (I : Language.presburger.CoordinateInterpretation ℕ N d) (B : Set N) (S : Set (Fin k → N))
    (hdom : IsSemilinearSet I.domain)
    (hinterp : I.IsDeltaToDeltaInterpretation
      (Set.univ : Set (Language.presburger.Formula ((Fin k × Fin d) ⊕ γ)))
      (Set.univ : Set (L'.Formula (Fin k ⊕ B))))
    (hS : B.Definable L' S) :
    IsSemilinearSet (coordPullbackFin I S) ∧
      ∀ A : Set ℕ, A.Definable Language.presburger (coordPullbackFin I S) := by
  obtain ⟨_, hpullDef⟩ := coordInterp_preserves_presburgerDef I B S hdom hinterp hS
  have himg := (hpullDef ∅).image_comp_equiv finProdFinEquiv.symm
  rw [coordPullbackFin_eq_image_comp] at himg
  have hsem : IsSemilinearSet (coordPullbackFin I S) :=
    Language.presburger.definable_iff_isSemilinearSet.mp himg
  exact ⟨hsem, fun _ ↦ Language.presburger.definable_iff_isSemilinearSet.mpr hsem⟩

/-- Finite-arity flat semilinearity preservation for `Language.orderedPresburger` coordinate
interpretations. -/
theorem coordInterp_preserves_orderedPresburgerDef_fin {k d : ℕ} {L' : Language.{u', v'}}
    [L'.Structure N] {γ : Type*}
    (I : Language.orderedPresburger.CoordinateInterpretation ℕ N d)
    (B : Set N) (S : Set (Fin k → N)) (hdom : IsSemilinearSet I.domain)
    (hinterp : I.IsDeltaToDeltaInterpretation
      (Set.univ : Set (Language.orderedPresburger.Formula ((Fin k × Fin d) ⊕ γ)))
      (Set.univ : Set (L'.Formula (Fin k ⊕ B))))
    (hS : B.Definable L' S) :
    IsSemilinearSet (coordPullbackFin I S) ∧
      ∀ A : Set ℕ, A.Definable Language.orderedPresburger (coordPullbackFin I S) := by
  obtain ⟨_, hpullDef⟩ := coordInterp_preserves_orderedPresburgerDef I B S hdom hinterp hS
  have himg := (hpullDef ∅).image_comp_equiv finProdFinEquiv.symm
  rw [coordPullbackFin_eq_image_comp] at himg
  have hsem : IsSemilinearSet (coordPullbackFin I S) :=
    definable_orderedPresburger_iff_isSemilinearSet.mp himg
  exact ⟨hsem, fun _ ↦ definable_orderedPresburger_iff_isSemilinearSet.mpr hsem⟩

end CoordPullback

/-! ### 2. 2-Coordinate Difference Interpretation of `(ℤ, 0, 1, +, ≤)` in `(ℕ, 0, 1, +, ≤)` -/

section IntDiffInterpretation

/-- The canonical `2`-coordinate difference interpretation of `ℤ` in `ℕ`: pairs `(a, b)`
represent `a - b : ℤ` on `Set.univ`. -/
def intInNatPairInterp : Language.orderedPresburger.CoordinateInterpretation ℕ ℤ 2 where
  domain := Set.univ
  interpFun x := (x 0 : ℤ) - (x 1 : ℤ)

/-- Definitional unfolding of `intInNatPairInterp`. -/
theorem intInNatPairInterp_def :
    intInNatPairInterp = ⟨Set.univ, fun x : Fin 2 → ℕ ↦ (x 0 : ℤ) - (x 1 : ℤ)⟩ := by rfl

/-- The domain of `intInNatPairInterp` is `Set.univ`. -/
@[simp, grind =] theorem intInNatPairInterp_domain :
    intInNatPairInterp.domain = Set.univ := by rfl

/-- `intInNatPairInterp.interpFun` evaluates to `(x 0 : ℤ) - (x 1 : ℤ)`. -/
@[simp, grind =] theorem intInNatPairInterp_interpFun (x : Fin 2 → ℕ) :
    intInNatPairInterp.interpFun x = (x 0 : ℤ) - (x 1 : ℤ) := by rfl

/-- `intInNatPairInterp` is surjective on its domain. -/
theorem intInNatPairInterp_isSurjectiveOnDomain : intInNatPairInterp.IsSurjectiveOnDomain := by
  intro z; refine ⟨![z.toNat, (-z).toNat], Set.mem_univ _, ?_⟩
  simp only [intInNatPairInterp_interpFun, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; omega

/-- Kernel equivalence of `intInNatPairInterp` reduces to cross-addition equality in `ℕ`. -/
@[grind =] theorem intInNatPair_kernelSetoid_iff (x y : intInNatPairInterp.domain) :
    intInNatPairInterp.kernelSetoid.r x y ↔ x.1 0 + y.1 1 = y.1 0 + x.1 1 := by
  rw [CoordinateInterpretation.kernelSetoid_rel_iff]
  simp only [intInNatPairInterp_interpFun]; omega

/-- Zero class on `Quotient intInNatPairInterp.kernelSetoid`. -/
def intPairQuotZero : Quotient intInNatPairInterp.kernelSetoid :=
  Quotient.mk intInNatPairInterp.kernelSetoid ⟨![0, 0], Set.mem_univ _⟩

/-- Unit class on `Quotient intInNatPairInterp.kernelSetoid`. -/
def intPairQuotOne : Quotient intInNatPairInterp.kernelSetoid :=
  Quotient.mk intInNatPairInterp.kernelSetoid ⟨![1, 0], Set.mem_univ _⟩

/-- Coordinatewise addition on `Quotient intInNatPairInterp.kernelSetoid`. -/
def intPairQuotAdd :
    Quotient intInNatPairInterp.kernelSetoid →
    Quotient intInNatPairInterp.kernelSetoid →
    Quotient intInNatPairInterp.kernelSetoid :=
  Quotient.lift₂
    (fun x y ↦ Quotient.mk intInNatPairInterp.kernelSetoid
      ⟨![x.1 0 + y.1 0, x.1 1 + y.1 1], Set.mem_univ _⟩)
    (fun x₁ y₁ x₂ y₂ hx hy ↦ Quotient.sound <| by
      change intInNatPairInterp.kernelSetoid.r x₁ x₂ at hx
      change intInNatPairInterp.kernelSetoid.r y₁ y₂ at hy
      change intInNatPairInterp.kernelSetoid.r _ _
      rw [intInNatPair_kernelSetoid_iff] at hx hy ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; omega)

/-- Coordinate-swapping negation on `Quotient intInNatPairInterp.kernelSetoid`. -/
def intPairQuotNeg :
    Quotient intInNatPairInterp.kernelSetoid → Quotient intInNatPairInterp.kernelSetoid :=
  Quotient.lift
    (fun x ↦ Quotient.mk intInNatPairInterp.kernelSetoid ⟨![x.1 1, x.1 0], Set.mem_univ _⟩)
    (fun x y hxy ↦ Quotient.sound <| by
      change intInNatPairInterp.kernelSetoid.r x y at hxy
      change intInNatPairInterp.kernelSetoid.r _ _
      rw [intInNatPair_kernelSetoid_iff] at hxy ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; omega)

/-- Cross-addition order relation on `Quotient intInNatPairInterp.kernelSetoid`. -/
def intPairQuotLE :
    Quotient intInNatPairInterp.kernelSetoid →
    Quotient intInNatPairInterp.kernelSetoid → Prop :=
  Quotient.lift₂
    (fun x y ↦ x.1 0 + y.1 1 ≤ y.1 0 + x.1 1)
    (fun x₁ y₁ x₂ y₂ hx hy ↦ propext <| by
      change intInNatPairInterp.kernelSetoid.r x₁ x₂ at hx
      change intInNatPairInterp.kernelSetoid.r y₁ y₂ at hy
      rw [intInNatPair_kernelSetoid_iff] at hx hy; omega)

/-- Explicit `Language.orderedPresburger.Structure` on `Quotient intInNatPairInterp.kernelSetoid`.
-/
@[instance_reducible] def intPairQuotOrderedStructure :
    Language.orderedPresburger.Structure (Quotient intInNatPairInterp.kernelSetoid) where
  funMap {n} f x :=
    match n, f with
    | 0, Sum.inl .zero => intPairQuotZero
    | 0, Sum.inl .one => intPairQuotOne
    | 2, Sum.inl .add => intPairQuotAdd (x 0) (x 1)
    | _, Sum.inr e => isEmptyElim e
  RelMap {n} r x :=
    match n, r with
    | _, Sum.inl e => isEmptyElim e
    | 2, Sum.inr .le => intPairQuotLE (x 0) (x 1)

/-- `quotientEquiv` sends `intPairQuotZero` to `0 : ℤ`. -/
@[simp] theorem intPairQuotEquiv_zero :
    intInNatPairInterp.quotientEquiv intInNatPairInterp_isSurjectiveOnDomain intPairQuotZero =
      (0 : ℤ) := by simp [intPairQuotZero, CoordinateInterpretation.quotientEquiv_apply]

/-- `quotientEquiv` sends `intPairQuotOne` to `1 : ℤ`. -/
@[simp] theorem intPairQuotEquiv_one :
    intInNatPairInterp.quotientEquiv intInNatPairInterp_isSurjectiveOnDomain intPairQuotOne =
      (1 : ℤ) := by simp [intPairQuotOne, CoordinateInterpretation.quotientEquiv_apply]

/-- `quotientEquiv` preserves addition `intPairQuotAdd`. -/
@[simp] theorem intPairQuotEquiv_add (q₁ q₂ : Quotient intInNatPairInterp.kernelSetoid) :
    intInNatPairInterp.quotientEquiv intInNatPairInterp_isSurjectiveOnDomain
        (intPairQuotAdd q₁ q₂) =
      intInNatPairInterp.quotientEquiv intInNatPairInterp_isSurjectiveOnDomain q₁ +
        intInNatPairInterp.quotientEquiv intInNatPairInterp_isSurjectiveOnDomain q₂ := by
  induction q₁ using Quotient.inductionOn with
  | h x => induction q₂ using Quotient.inductionOn with
    | h y =>
      simp only [intPairQuotAdd, Quotient.lift₂_mk, CoordinateInterpretation.quotientEquiv_apply,
        intInNatPairInterp_interpFun, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Int.natCast_add]; ring

/-- `quotientEquiv` preserves negation `intPairQuotNeg`. -/
@[simp] theorem intPairQuotEquiv_neg (q : Quotient intInNatPairInterp.kernelSetoid) :
    intInNatPairInterp.quotientEquiv intInNatPairInterp_isSurjectiveOnDomain (intPairQuotNeg q) =
      -(intInNatPairInterp.quotientEquiv intInNatPairInterp_isSurjectiveOnDomain q) := by
  induction q using Quotient.inductionOn with
  | h x =>
    simp only [intPairQuotNeg, Quotient.lift_mk, CoordinateInterpretation.quotientEquiv_apply,
      intInNatPairInterp_interpFun, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring

/-- `quotientEquiv` preserves the order relation `intPairQuotLE`. -/
@[simp] theorem intPairQuotEquiv_le (q₁ q₂ : Quotient intInNatPairInterp.kernelSetoid) :
    intPairQuotLE q₁ q₂ ↔
      intInNatPairInterp.quotientEquiv intInNatPairInterp_isSurjectiveOnDomain q₁ ≤
        intInNatPairInterp.quotientEquiv intInNatPairInterp_isSurjectiveOnDomain q₂ := by
  induction q₁ using Quotient.inductionOn with
  | h x => induction q₂ using Quotient.inductionOn with
    | h y =>
      simp only [intPairQuotLE, Quotient.lift₂_mk,
        CoordinateInterpretation.quotientEquiv_apply, intInNatPairInterp_interpFun]; omega

/-- Explicit `Language.orderedPresburger`-equivalence between
`Quotient intInNatPairInterp.kernelSetoid` and `ℤ` (equipped with
`compatibleOrderedPresburgerOf ℤ`). -/
noncomputable def intPairQuotOrderedEquiv :
    @Language.Equiv Language.orderedPresburger
      (Quotient intInNatPairInterp.kernelSetoid) ℤ
      intPairQuotOrderedStructure (compatibleOrderedPresburgerOf ℤ).toStructure :=
  let _ : Language.orderedPresburger.Structure (Quotient intInNatPairInterp.kernelSetoid) :=
    intPairQuotOrderedStructure
  let _ : CompatibleOrderedPresburger ℤ := compatibleOrderedPresburgerOf ℤ
  { toEquiv := intInNatPairInterp.quotientEquiv intInNatPairInterp_isSurjectiveOnDomain
    map_fun' := by
      intro n f x; match n, f with
      | 0, Sum.inl .zero =>
        change intInNatPairInterp.quotientEquiv _ intPairQuotZero =
          Structure.funMap (L := Language.orderedPresburger) (M := ℤ) zeroFunc _
        rw [intPairQuotEquiv_zero, CompatibleOrderedPresburger.funMap_zero]
      | 0, Sum.inl .one =>
        change intInNatPairInterp.quotientEquiv _ intPairQuotOne =
          Structure.funMap (L := Language.orderedPresburger) (M := ℤ) oneFunc _
        rw [intPairQuotEquiv_one, CompatibleOrderedPresburger.funMap_one]
      | 2, Sum.inl .add =>
        change intInNatPairInterp.quotientEquiv _ (intPairQuotAdd (x 0) (x 1)) =
          Structure.funMap (L := Language.orderedPresburger) (M := ℤ) addFunc _
        rw [intPairQuotEquiv_add, CompatibleOrderedPresburger.funMap_add]; rfl
      | _, Sum.inr e => exact isEmptyElim e
    map_rel' := by
      intro n r x; match n, r with
      | _, Sum.inl e => exact isEmptyElim e
      | 2, Sum.inr .le =>
        have hRel := CompatibleOrderedPresburger.relMap_le (M := ℤ)
          ((intInNatPairInterp.quotientEquiv intInNatPairInterp_isSurjectiveOnDomain).toFun ∘ x)
        change (Structure.RelMap (L := Language.orderedPresburger) (M := ℤ)
          (Sum.inr orderRel.le : Language.orderedPresburger.Relations 2) _ ↔ _) at hRel
        rw [hRel]; exact (intPairQuotEquiv_le (x 0) (x 1)).symm }

/-- The `4`-generator Hilbert basis for the integer-difference kernel `v 0 + v 3 = v 2 + v 1` in
`Fin 4 → ℕ`. -/
def intPairKernelPeriods : Finset (Fin 4 → ℕ) :=
  {![1, 1, 0, 0], ![0, 0, 1, 1], ![1, 0, 1, 0], ![0, 1, 0, 1]}

/-- Explicit homogeneous `LinearSetRep (Fin 4 → ℕ)` for the kernel of `intInNatPairInterp`. -/
def intPairKernelLinearRep : LinearSetRep (Fin 4 → ℕ) := ⟨0, intPairKernelPeriods⟩

private lemma add_closure_fin4_mem (P : Finset (Fin 4 → ℕ)) {x : Fin 4 → ℕ}
    (hx : x ∈ AddSubmonoid.closure (P : Set (Fin 4 → ℕ)))
    (H : ∀ p ∈ P, p 0 + p 3 = p 2 + p 1) : x 0 + x 3 = x 2 + x 1 := by
  induction hx using AddSubmonoid.closure_induction with
  | mem p hp => exact H p hp | zero => simp | add _ _ _ _ ha hb => simp only [Pi.add_apply]; omega

private lemma add_closure_fin4_le (P : Finset (Fin 4 → ℕ)) {x : Fin 4 → ℕ}
    (hx : x ∈ AddSubmonoid.closure (P : Set (Fin 4 → ℕ)))
    (H : ∀ p ∈ P, p 0 + p 3 ≤ p 2 + p 1) : x 0 + x 3 ≤ x 2 + x 1 := by
  induction hx using AddSubmonoid.closure_induction with
  | mem p hp => exact H p hp | zero => simp | add _ _ _ _ ha hb => simp only [Pi.add_apply]; omega

/-- Explicit membership characterization of `intPairKernelLinearRep.toSet`. -/
theorem mem_intPairKernelLinearRep_iff (v : Fin 4 → ℕ) :
    v ∈ intPairKernelLinearRep.toSet ↔ v 0 + v 3 = v 2 + v 1 := by
  simp only [intPairKernelLinearRep, LinearSetRep.mem_toSet_iff, mem_linearSet_iff, zero_add,
    exists_eq_right]
  have memP : ∀ p ∈ intPairKernelPeriods,
      p ∈ AddSubmonoid.closure (intPairKernelPeriods : Set (Fin 4 → ℕ)) :=
    fun _ hp ↦ AddSubmonoid.subset_closure hp
  constructor
  · intro hv; refine add_closure_fin4_mem intPairKernelPeriods hv fun p hp ↦ ?_
    simp only [intPairKernelPeriods, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  · intro heq; by_cases h01 : v 0 ≤ v 1
    · have hdecomp : v = v 0 • ![1, 1, 0, 0] + v 2 • ![0, 0, 1, 1] +
          (v 1 - v 0) • ![0, 1, 0, 1] := by ext i; fin_cases i <;> simp <;> omega
      rw [hdecomp]; exact AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _
        (AddSubmonoid.nsmul_mem _ (memP _ (by simp [intPairKernelPeriods])) _)
        (AddSubmonoid.nsmul_mem _ (memP _ (by simp [intPairKernelPeriods])) _))
        (AddSubmonoid.nsmul_mem _ (memP _ (by simp [intPairKernelPeriods])) _)
    · have hdecomp : v = v 1 • ![1, 1, 0, 0] + v 3 • ![0, 0, 1, 1] +
          (v 0 - v 1) • ![1, 0, 1, 0] := by ext i; fin_cases i <;> simp <;> omega
      rw [hdecomp]; exact AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _
        (AddSubmonoid.nsmul_mem _ (memP _ (by simp [intPairKernelPeriods])) _)
        (AddSubmonoid.nsmul_mem _ (memP _ (by simp [intPairKernelPeriods])) _))
        (AddSubmonoid.nsmul_mem _ (memP _ (by simp [intPairKernelPeriods])) _)

private lemma finProdFinEquiv_2_2 :
    finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = (0 : Fin 4) ∧
    finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = (1 : Fin 4) ∧
    finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = (2 : Fin 4) ∧
    finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = (3 : Fin 4) := by decide

/-- The flattened `Fin 4 → ℕ` pullback of equality on `ℤ` equals `intPairKernelLinearRep.toSet`.
-/
theorem coordPullbackFin_intInNatPair_eq_kernelLinearRep :
    coordPullbackFin intInNatPairInterp {p : Fin 2 → ℤ | p 0 = p 1} =
      intPairKernelLinearRep.toSet := by
  ext v; rw [mem_intPairKernelLinearRep_iff]
  simp only [mem_coordPullbackFin_iff, intInNatPairInterp_domain, mem_univ, implies_true,
    intInNatPairInterp_interpFun, mem_ofPred_eq, true_and]
  rw [finProdFinEquiv_2_2.1, finProdFinEquiv_2_2.2.1, finProdFinEquiv_2_2.2.2.1,
    finProdFinEquiv_2_2.2.2.2]; omega

/-- Generator set for the integer difference order `v 0 + v 3 ≤ v 2 + v 1` in `Fin 4 → ℕ`. -/
def intPairOrderPeriods : Finset (Fin 4 → ℕ) :=
  insert ![0, 0, 1, 0] (insert ![0, 1, 0, 0] intPairKernelPeriods)

/-- Explicit homogeneous `LinearSetRep (Fin 4 → ℕ)` for the order relation pullback of
`intInNatPairInterp`. -/
def intPairOrderLinearRep : LinearSetRep (Fin 4 → ℕ) := ⟨0, intPairOrderPeriods⟩

/-- Explicit membership characterization of `intPairOrderLinearRep.toSet`. -/
theorem mem_intPairOrderLinearRep_iff (v : Fin 4 → ℕ) :
    v ∈ intPairOrderLinearRep.toSet ↔ v 0 + v 3 ≤ v 2 + v 1 := by
  simp only [intPairOrderLinearRep, LinearSetRep.mem_toSet_iff, mem_linearSet_iff, zero_add,
    exists_eq_right]
  have hsub : intPairKernelPeriods ⊆ intPairOrderPeriods :=
    fun _ hp ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)
  have hkerClosure : ∀ w : Fin 4 → ℕ, w 0 + w 3 = w 2 + w 1 →
      w ∈ AddSubmonoid.closure (intPairOrderPeriods : Set (Fin 4 → ℕ)) := by
    intro w hw
    have hw0 : w ∈ AddSubmonoid.closure (intPairKernelPeriods : Set (Fin 4 → ℕ)) := by
      simpa only [intPairKernelLinearRep, LinearSetRep.mem_toSet_iff, mem_linearSet_iff, zero_add,
        exists_eq_right, SetLike.mem_coe] using (mem_intPairKernelLinearRep_iff w).mpr hw
    exact AddSubmonoid.closure_mono (Finset.coe_subset.mpr hsub) hw0
  have memO : ∀ p ∈ intPairOrderPeriods,
      p ∈ AddSubmonoid.closure (intPairOrderPeriods : Set (Fin 4 → ℕ)) :=
    fun _ hp ↦ AddSubmonoid.subset_closure hp
  constructor
  · intro hv; refine add_closure_fin4_le intPairOrderPeriods hv fun p hp ↦ ?_
    simp only [intPairOrderPeriods, intPairKernelPeriods, Finset.mem_insert,
      Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro hle
    let r : ℕ := v 2 + v 1 - (v 0 + v 3); let r1 : ℕ := min r (v 2); let r2 : ℕ := r - r1
    let w : Fin 4 → ℕ := ![v 0, v 1 - r2, v 2 - r1, v 3]
    have hwEq : w 0 + w 3 = w 2 + w 1 := by dsimp [w, r1, r2, r]; omega
    have hvDecomp : v = w + r1 • ![0, 0, 1, 0] + r2 • ![0, 1, 0, 0] := by
      ext i; fin_cases i <;> simp [w, r1, r2, r]; omega
    rw [hvDecomp]; exact AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ (hkerClosure w hwEq)
      (AddSubmonoid.nsmul_mem _ (memO _ (by simp [intPairOrderPeriods])) _))
      (AddSubmonoid.nsmul_mem _ (memO _ (by simp [intPairOrderPeriods])) _)

/-- The flattened `Fin 4 → ℕ` pullback of `≤` on `ℤ` equals `intPairOrderLinearRep.toSet`. -/
theorem coordPullbackFin_intInNatPair_le_eq_orderLinearRep :
    coordPullbackFin intInNatPairInterp {p : Fin 2 → ℤ | p 0 ≤ p 1} =
      intPairOrderLinearRep.toSet := by
  ext v; rw [mem_intPairOrderLinearRep_iff]
  simp only [mem_coordPullbackFin_iff, intInNatPairInterp_domain, mem_univ, implies_true,
    intInNatPairInterp_interpFun, mem_ofPred_eq, true_and]
  rw [finProdFinEquiv_2_2.1, finProdFinEquiv_2_2.2.1, finProdFinEquiv_2_2.2.2.1,
    finProdFinEquiv_2_2.2.2.2]; omega

/-- Explicit `2`-base `HybridLinearRep (Fin 4 → ℕ)` for strict order `v 0 + v 3 < v 2 + v 1`. -/
def intPairStrictOrderHybridRep : HybridLinearRep (Fin 4 → ℕ) :=
  ⟨{![0, 0, 1, 0], ![0, 1, 0, 0]}, intPairOrderPeriods⟩

/-- Explicit membership characterization of `intPairStrictOrderHybridRep.toSet`. -/
theorem mem_intPairStrictOrderHybridRep_iff (v : Fin 4 → ℕ) :
    v ∈ intPairStrictOrderHybridRep.toSet ↔ v 0 + v 3 < v 2 + v 1 := by
  rw [HybridLinearRep.mem_toSet_iff]
  simp only [intPairStrictOrderHybridRep, Finset.mem_insert, Finset.mem_singleton,
    exists_eq_or_imp, exists_eq_left, mem_linearSet_iff]
  have memOrder : ∀ y : Fin 4 → ℕ,
      y ∈ AddSubmonoid.closure (intPairOrderPeriods : Set (Fin 4 → ℕ)) ↔
        y 0 + y 3 ≤ y 2 + y 1 := fun y ↦ by
    simpa only [intPairOrderLinearRep, LinearSetRep.mem_toSet_iff, mem_linearSet_iff, zero_add,
      exists_eq_right, SetLike.mem_coe] using mem_intPairOrderLinearRep_iff y
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · have hle := (memOrder y).mp hy; simp; omega
    · have hle := (memOrder y).mp hy; simp; omega
  · intro hlt; by_cases hv2 : 1 ≤ v 2
    · left; refine ⟨![v 0, v 1, v 2 - 1, v 3], (memOrder _).mpr (by simp; omega), ?_⟩
      ext i; fin_cases i <;> simp; omega
    · right; refine ⟨![v 0, v 1 - 1, v 2, v 3], (memOrder _).mpr (by simp; omega), ?_⟩
      ext i; fin_cases i <;> simp; omega

/-- The flattened `Fin 4 → ℕ` pullback of `<` on `ℤ` equals `intPairStrictOrderHybridRep.toSet`. -/
theorem coordPullbackFin_intInNatPair_lt_eq_hybridRep :
    coordPullbackFin intInNatPairInterp {p : Fin 2 → ℤ | p 0 < p 1} =
      intPairStrictOrderHybridRep.toSet := by
  ext v; rw [mem_intPairStrictOrderHybridRep_iff]
  simp only [mem_coordPullbackFin_iff, intInNatPairInterp_domain, mem_univ, implies_true,
    intInNatPairInterp_interpFun, mem_ofPred_eq, true_and]
  rw [finProdFinEquiv_2_2.1, finProdFinEquiv_2_2.2.1, finProdFinEquiv_2_2.2.2.1,
    finProdFinEquiv_2_2.2.2.2]; omega

/-- Even bound-variable index `2 * i` in `Fin (2 * k)`. -/
def intEvenIdx (k : ℕ) (i : Fin k) : Fin (2 * k) := ⟨2 * i.1, by omega⟩

/-- Odd bound-variable index `2 * i + 1` in `Fin (2 * k)`. -/
def intOddIdx (k : ℕ) (i : Fin k) : Fin (2 * k) := ⟨2 * i.1 + 1, by omega⟩

/-- Decodes `2 * k` bound natural-number variables into `k` integers by difference pairs. -/
def decodeIntPairs {k : ℕ} (ys : Fin (2 * k) → ℕ) (i : Fin k) : ℤ :=
  (ys (intEvenIdx k i) : ℤ) - (ys (intOddIdx k i) : ℤ)

private lemma decodeIntPairs_snoc_snoc {k : ℕ} (ys : Fin (2 * k) → ℕ) (a0 a1 : ℕ) :
    decodeIntPairs (Fin.snoc (Fin.snoc ys a0) a1) =
      Fin.snoc (decodeIntPairs ys) ((a0 : ℤ) - (a1 : ℤ)) := by
  funext i; cases i using Fin.lastCases with
  | last =>
    have he : intEvenIdx (k + 1) (Fin.last k) = (Fin.last (2 * k)).castSucc := by
      ext; simp [intEvenIdx]
    have ho : intOddIdx (k + 1) (Fin.last k) = Fin.last (2 * k + 1) := by
      ext; simp [intOddIdx]
    simp [decodeIntPairs, he, ho]
  | cast j =>
    have he : intEvenIdx (k + 1) j.castSucc = (intEvenIdx k j).castSucc.castSucc := by
      ext; simp [intEvenIdx]
    have ho : intOddIdx (k + 1) j.castSucc = (intOddIdx k j).castSucc.castSucc := by
      ext; simp [intOddIdx]
    simp [decodeIntPairs, he, ho]

/-- Translates a `Language.orderedPresburger` term over `(α ⊕ β) ⊕ Fin k` into a pair `(t⁺, t⁻)`
of `Language.orderedPresburger` terms over `((α × Fin 2) ⊕ (β × Fin 2)) ⊕ Fin (2 * k)`. -/
def translateIntTermPair {α β : Type*} {k : ℕ} :
    Language.orderedPresburger.Term ((α ⊕ β) ⊕ Fin k) →
      Language.orderedPresburger.Term (((α × Fin 2) ⊕ (β × Fin 2)) ⊕ Fin (2 * k)) ×
      Language.orderedPresburger.Term (((α × Fin 2) ⊕ (β × Fin 2)) ⊕ Fin (2 * k))
  | .var (Sum.inl (Sum.inl a)) =>
    (.var (Sum.inl (Sum.inl (a, 0))), .var (Sum.inl (Sum.inl (a, 1))))
  | .var (Sum.inl (Sum.inr b)) =>
    (.var (Sum.inl (Sum.inr (b, 0))), .var (Sum.inl (Sum.inr (b, 1))))
  | .var (Sum.inr i) =>
    (.var (Sum.inr (intEvenIdx k i)), .var (Sum.inr (intOddIdx k i)))
  | .func (l := 0) (Sum.inl .zero) _ => (0, 0)
  | .func (l := 0) (Sum.inl .one) _ => (1, 0)
  | .func (l := 2) (Sum.inl .add) ts =>
    let p0 := translateIntTermPair (ts 0); let p1 := translateIntTermPair (ts 1)
    (p0.1 + p1.1, p0.2 + p1.2)
  | .func (Sum.inr e) _ => isEmptyElim e

private lemma realize_translateIntTermPair {α β : Type*}
    {k : ℕ} (t : Language.orderedPresburger.Term ((α ⊕ β) ⊕ Fin k))
    (a : α → Fin 2 → ℕ) (b : β → Fin 2 → ℕ) (ys : Fin (2 * k) → ℕ) :
    let _ : CompatibleOrderedPresburger ℤ := compatibleOrderedPresburgerOf ℤ
    (((translateIntTermPair t).1.realize (M := ℕ)
        (Sum.elim (Sum.elim (Function.uncurry a) (Function.uncurry b)) ys) : ℕ) : ℤ) -
      (((translateIntTermPair t).2.realize (M := ℕ)
        (Sum.elim (Sum.elim (Function.uncurry a) (Function.uncurry b)) ys) : ℕ) : ℤ) =
      t.realize (M := ℤ) (Sum.elim (Sum.elim (fun x ↦ intInNatPairInterp.interpFun (a x))
        (fun y ↦ intInNatPairInterp.interpFun (b y))) (decodeIntPairs ys)) := by
  dsimp only
  let _ : CompatibleOrderedPresburger ℤ := compatibleOrderedPresburgerOf ℤ
  induction t with
  | var v =>
    rcases v with ((x | y) | i)
    · simp only [translateIntTermPair, Term.realize_var, Sum.elim_inl,
        Function.uncurry_apply_pair, intInNatPairInterp_interpFun]
    · simp only [translateIntTermPair, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        Function.uncurry_apply_pair, intInNatPairInterp_interpFun]
    · simp only [translateIntTermPair, Term.realize_var, Sum.elim_inr, decodeIntPairs]
  | @func l f ts ih =>
    match l, f with
    | 0, Sum.inl .zero =>
      have hR : (Term.func (Sum.inl .zero : Language.orderedPresburger.Functions 0) ts).realize
          (M := ℤ) (Sum.elim (Sum.elim (fun x ↦ intInNatPairInterp.interpFun (a x))
            (fun y ↦ intInNatPairInterp.interpFun (b y))) (decodeIntPairs ys)) = 0 :=
        CompatibleOrderedPresburger.funMap_zero _
      rw [hR]; simp [translateIntTermPair]
    | 0, Sum.inl .one =>
      have hR : (Term.func (Sum.inl .one : Language.orderedPresburger.Functions 0) ts).realize
          (M := ℤ) (Sum.elim (Sum.elim (fun x ↦ intInNatPairInterp.interpFun (a x))
            (fun y ↦ intInNatPairInterp.interpFun (b y))) (decodeIntPairs ys)) = 1 :=
        CompatibleOrderedPresburger.funMap_one _
      rw [hR]; simp [translateIntTermPair]
    | 2, Sum.inl .add =>
      have hL : translateIntTermPair (k := k) (.func (Sum.inl .add) ts) =
          ((translateIntTermPair (ts 0)).1 + (translateIntTermPair (ts 1)).1,
            (translateIntTermPair (ts 0)).2 + (translateIntTermPair (ts 1)).2) := rfl
      have hR : ∀ ρℤ,
          (Term.func (Sum.inl .add : Language.orderedPresburger.Functions 2) ts).realize
            (M := ℤ) ρℤ = (ts 0).realize (M := ℤ) ρℤ + (ts 1).realize (M := ℤ) ρℤ := fun _ ↦ by
        change Structure.funMap (L := Language.orderedPresburger) (M := ℤ) addFunc _ = _
        rw [CompatibleOrderedPresburger.funMap_add]
      rw [hL, hR]; simp only [realize_add, Nat.cast_add]
      have ih0 := ih 0; have ih1 := ih 1; omega
    | _, Sum.inr e => exact isEmptyElim e

/-- Translates any `Language.orderedPresburger` bounded formula over `(α ⊕ β)` at depth `k` into a
`Language.orderedPresburger` bounded formula over `(α × Fin 2) ⊕ (β × Fin 2)` at depth `2 * k`.
-/
def translateIntBoundedFormula {α β : Type*} :
    ∀ {k : ℕ}, Language.orderedPresburger.BoundedFormula (α ⊕ β) k →
      Language.orderedPresburger.BoundedFormula ((α × Fin 2) ⊕ (β × Fin 2)) (2 * k)
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ =>
    let p₁ := translateIntTermPair t₁; let p₂ := translateIntTermPair t₂
    .equal (p₁.1 + p₂.2) (p₂.1 + p₁.2)
  | _, .rel (Sum.inl r) _ => isEmptyElim r
  | _, .rel (l := 2) (Sum.inr .le) ts =>
    let p₀ := translateIntTermPair (ts 0); let p₁ := translateIntTermPair (ts 1)
    (p₀.1 + p₁.2).le (p₁.1 + p₀.2)
  | _, .imp φ ψ => (translateIntBoundedFormula φ).imp (translateIntBoundedFormula ψ)
  | _, .all θ => (translateIntBoundedFormula θ).all.all

/-- Realization equivalence for `translateIntBoundedFormula` over `ℕ` and `ℤ`. -/
theorem realize_translateIntBoundedFormula {α β : Type*}
    {k : ℕ} (φ : Language.orderedPresburger.BoundedFormula (α ⊕ β) k)
    (a : α → Fin 2 → ℕ) (b : β → Fin 2 → ℕ) (ys : Fin (2 * k) → ℕ) :
    let _ : CompatibleOrderedPresburger ℤ := compatibleOrderedPresburgerOf ℤ
    (translateIntBoundedFormula φ).Realize
        (Sum.elim (Function.uncurry a) (Function.uncurry b)) ys ↔
      φ.Realize (Sum.elim (fun x ↦ intInNatPairInterp.interpFun (a x))
        (fun y ↦ intInNatPairInterp.interpFun (b y))) (decodeIntPairs ys) := by
  dsimp only
  let _ : CompatibleOrderedPresburger ℤ := compatibleOrderedPresburgerOf ℤ
  induction φ with
  | falsum => simp only [translateIntBoundedFormula, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simp only [translateIntBoundedFormula, BoundedFormula.Realize, realize_add]
    have h₁ := realize_translateIntTermPair t₁ a b ys
    have h₂ := realize_translateIntTermPair t₂ a b ys
    rw [← Int.ofNat_inj]; push_cast; omega
  | @rel n l R ts =>
    match l, R with
    | _, Sum.inl r => exact isEmptyElim r
    | 2, Sum.inr r =>
      cases r
      have hL : translateIntBoundedFormula
          (BoundedFormula.rel (Sum.inr orderRel.le) ts) =
          ((translateIntTermPair (ts 0)).1 + (translateIntTermPair (ts 1)).2).le
            ((translateIntTermPair (ts 1)).1 + (translateIntTermPair (ts 0)).2) := rfl
      rw [hL, Term.realize_le]; simp only [BoundedFormula.Realize]
      have hRel := CompatibleOrderedPresburger.relMap_le (M := ℤ) (fun i ↦ (ts i).realize
        (M := ℤ) (Sum.elim (Sum.elim (fun x ↦ intInNatPairInterp.interpFun (a x))
          (fun y ↦ intInNatPairInterp.interpFun (b y))) (decodeIntPairs ys)))
      change (Structure.RelMap (L := Language.orderedPresburger) (M := ℤ)
        (Sum.inr orderRel.le : Language.orderedPresburger.Relations 2) _ ↔ _) at hRel
      rw [hRel]; simp only [realize_add]
      have h₀ := realize_translateIntTermPair (ts 0) a b ys
      have h₁ := realize_translateIntTermPair (ts 1) a b ys
      rw [← Int.ofNat_le]; push_cast; omega
  | imp φ ψ ihφ ihψ =>
    simp only [translateIntBoundedFormula, BoundedFormula.Realize, ihφ ys, ihψ ys]
  | all θ ih =>
    simp only [translateIntBoundedFormula, BoundedFormula.realize_all]
    constructor
    · intro h z; obtain ⟨p, -, hp⟩ := intInNatPairInterp_isSurjectiveOnDomain z
      have h' := (ih (Fin.snoc (Fin.snoc ys (p 0)) (p 1))).mp (h (p 0) (p 1))
      rw [decodeIntPairs_snoc_snoc] at h'
      have hpz : (p 0 : ℤ) - (p 1 : ℤ) = z := hp
      simpa only [hpz] using h'
    · intro h a0 a1
      refine (ih (Fin.snoc (Fin.snoc ys a0) a1)).mpr ?_
      rw [decodeIntPairs_snoc_snoc]; exact h ((a0 : ℤ) - (a1 : ℤ))

/-- Top-level `Formula` translation specialized from `translateIntBoundedFormula` at depth `0`. -/
def translateIntFormula {α β : Type*}
    (φ : Language.orderedPresburger.Formula (α ⊕ β)) :
    Language.orderedPresburger.Formula ((α × Fin 2) ⊕ (β × Fin 2)) :=
  translateIntBoundedFormula φ

/-- Definitional unfolding of `translateIntFormula`. -/
theorem translateIntFormula_def {α β : Type*}
    (φ : Language.orderedPresburger.Formula (α ⊕ β)) :
    translateIntFormula φ = translateIntBoundedFormula φ := by rfl

/-- Strict order `<` on `ℤ` (`t₁.lt t₂`) translates equivalently via `translateIntBoundedFormula`
and coincides over `ℤ` with `t₁⁺ + t₂⁻ + 1 ≤ t₂⁺ + t₁⁻`. -/
theorem realize_translateIntFormula_lt {α β : Type*}
    (t₁ t₂ : Language.orderedPresburger.Term ((α ⊕ β) ⊕ Fin 0))
    (a : α → Fin 2 → ℕ) (b : β → Fin 2 → ℕ) :
    let _ : CompatibleOrderedPresburger ℤ := compatibleOrderedPresburgerOf ℤ
    (translateIntFormula (t₁.lt t₂)).Realize
        (Sum.elim (Function.uncurry a) (Function.uncurry b)) ↔
      (translateIntTermPair t₁).1.realize
          (Sum.elim (Sum.elim (Function.uncurry a) (Function.uncurry b)) default) +
        (translateIntTermPair t₂).2.realize
          (Sum.elim (Sum.elim (Function.uncurry a) (Function.uncurry b)) default) + 1 ≤
      (translateIntTermPair t₂).1.realize
          (Sum.elim (Sum.elim (Function.uncurry a) (Function.uncurry b)) default) +
        (translateIntTermPair t₁).2.realize
          (Sum.elim (Sum.elim (Function.uncurry a) (Function.uncurry b)) default) := by
  dsimp only
  let _ : CompatibleOrderedPresburger ℤ := compatibleOrderedPresburgerOf ℤ
  let d0 : Fin (2 * 0) → ℕ := @default (Fin 0 → ℕ) Unique.instInhabited
  have hreal := realize_translateIntBoundedFormula (t₁.lt t₂) a b d0
  dsimp only at hreal
  have hd : decodeIntPairs d0 = (@default (Fin 0 → ℤ) Unique.instInhabited) :=
    funext fun i ↦ Fin.elim0 i
  change ((translateIntFormula (t₁.lt t₂)).Realize
    (Sum.elim (Function.uncurry a) (Function.uncurry b)) ↔ _) at hreal
  rw [hd] at hreal
  have hd0 : (@default (Fin (2 * 0) → ℕ) Pi.instInhabited) = d0 := funext fun i ↦ Fin.elim0 i
  rw [hreal, Term.realize_lt, hd0]
  have h₁ := realize_translateIntTermPair t₁ a b d0; rw [hd] at h₁
  have h₂ := realize_translateIntTermPair t₂ a b d0; rw [hd] at h₂
  rw [← Int.ofNat_le]; push_cast; omega

/-- Full syntactic `IsDeltaToDeltaInterpretation Set.univ Set.univ` theorem for
`intInNatPairInterp` in `Language.orderedPresburger` over `ℕ` and `ℤ`. -/
theorem intInNatPairInterp_isDeltaToDeltaInterpretation {α β : Type*} :
    let _ : CompatibleOrderedPresburger ℤ := compatibleOrderedPresburgerOf ℤ
    intInNatPairInterp.IsDeltaToDeltaInterpretation
      (Set.univ : Set (Language.orderedPresburger.Formula ((α × Fin 2) ⊕ (β × Fin 2))))
      (Set.univ : Set (Language.orderedPresburger.Formula (α ⊕ β))) := by
  dsimp only
  let _ : CompatibleOrderedPresburger ℤ := compatibleOrderedPresburgerOf ℤ
  refine CoordinateInterpretation.IsDeltaToDeltaInterpretation.of_coordLift
    intInNatPairInterp intInNatPairInterp_isSurjectiveOnDomain ?_
  intro φ _; refine ⟨translateIntFormula φ, Set.mem_univ _, fun a b _ _ ↦ ?_⟩
  let d0 : Fin (2 * 0) → ℕ := @default (Fin 0 → ℕ) Unique.instInhabited
  have hreal := realize_translateIntBoundedFormula φ a b d0
  dsimp only at hreal
  have hd : decodeIntPairs d0 = (@default (Fin 0 → ℤ) Unique.instInhabited) :=
    funext fun i ↦ Fin.elim0 i
  rw [hd] at hreal; exact hreal

/-- Combined bridge theorem for `intInNatPairInterp`: surjectivity, quotient isomorphism
`Quotient intInNatPairInterp.kernelSetoid ≃[orderedPresburger] ℤ`, full
`IsDeltaToDeltaInterpretation Set.univ Set.univ` translation, semilinear pullbacks, and explicit
linear/hybrid representations of `=`, `≤`, and `<`. -/
theorem intInNatPair_coordInterp_kernelQuot :
    let _ : CompatibleOrderedPresburger ℤ := compatibleOrderedPresburgerOf ℤ
    intInNatPairInterp.IsSurjectiveOnDomain ∧
      Nonempty (@Language.Equiv Language.orderedPresburger
        (Quotient intInNatPairInterp.kernelSetoid) ℤ
        intPairQuotOrderedStructure (compatibleOrderedPresburgerOf ℤ).toStructure) ∧
      (∀ (α β : Type*),
        intInNatPairInterp.IsDeltaToDeltaInterpretation
          (Set.univ : Set (Language.orderedPresburger.Formula ((α × Fin 2) ⊕ (β × Fin 2))))
          (Set.univ : Set (Language.orderedPresburger.Formula (α ⊕ β)))) ∧
      (∀ (n : ℕ) (B : Set ℤ) (S : Set (Fin n → ℤ)),
        B.Definable Language.orderedPresburger S →
          IsSemilinearSet (coordPullback intInNatPairInterp S) ∧
          IsSemilinearSet (coordPullbackFin intInNatPairInterp S)) ∧
      coordPullbackFin intInNatPairInterp {p : Fin 2 → ℤ | p 0 = p 1} =
        intPairKernelLinearRep.toSet ∧
      coordPullbackFin intInNatPairInterp {p : Fin 2 → ℤ | p 0 ≤ p 1} =
        intPairOrderLinearRep.toSet ∧
      coordPullbackFin intInNatPairInterp {p : Fin 2 → ℤ | p 0 < p 1} =
        intPairStrictOrderHybridRep.toSet := by
  dsimp only
  let _ : CompatibleOrderedPresburger ℤ := compatibleOrderedPresburgerOf ℤ
  refine ⟨intInNatPairInterp_isSurjectiveOnDomain, ⟨intPairQuotOrderedEquiv⟩,
    fun α β ↦ intInNatPairInterp_isDeltaToDeltaInterpretation, ?_,
    coordPullbackFin_intInNatPair_eq_kernelLinearRep,
    coordPullbackFin_intInNatPair_le_eq_orderLinearRep,
    coordPullbackFin_intInNatPair_lt_eq_hybridRep⟩
  intro n B S hS
  have hinterp := intInNatPairInterp_isDeltaToDeltaInterpretation (α := Fin n) (β := B)
  exact ⟨(coordInterp_preserves_orderedPresburgerDef intInNatPairInterp B S
      IsSemilinearSet.univ hinterp hS).1,
    (coordInterp_preserves_orderedPresburgerDef_fin intInNatPairInterp B S
      IsSemilinearSet.univ hinterp hS).1⟩

end IntDiffInterpretation

/-! ### 3. 1-Coordinate Modular Quotient Interpretation of `(ZMod m, +)` in `(ℕ, +)` -/

section ModularInterpretation

/-- The canonical `1`-coordinate congruence-quotient interpretation of `ZMod m` in `ℕ`. -/
def modularGroupCoordInterp (m : ℕ) :
    Language.presburger.CoordinateInterpretation ℕ (ZMod m) 1 where
  domain := Set.univ
  interpFun x := (x 0 : ZMod m)

/-- Definitional unfolding of `modularGroupCoordInterp`. -/
theorem modularGroupCoordInterp_def (m : ℕ) :
    modularGroupCoordInterp m = ⟨Set.univ, fun x : Fin 1 → ℕ ↦ (x 0 : ZMod m)⟩ := by rfl

/-- The domain of `modularGroupCoordInterp m` is `Set.univ`. -/
@[simp, grind =] theorem modularGroupCoordInterp_domain (m : ℕ) :
    (modularGroupCoordInterp m).domain = Set.univ := by rfl

/-- `modularGroupCoordInterp m` evaluates a `1`-tuple `x` to `(x 0 : ZMod m)`. -/
@[simp, grind =] theorem modularGroupCoordInterp_interpFun (m : ℕ) (x : Fin 1 → ℕ) :
    (modularGroupCoordInterp m).interpFun x = (x 0 : ZMod m) := by rfl

/-- For `[NeZero m]`, `modularGroupCoordInterp m` is surjective on its domain. -/
theorem modularGroupCoordInterp_isSurjectiveOnDomain (m : ℕ) [NeZero m] :
    (modularGroupCoordInterp m).IsSurjectiveOnDomain := fun z ↦
  ⟨fun _ ↦ z.val, Set.mem_univ _, by simp only [modularGroupCoordInterp_interpFun,
    ZMod.natCast_zmod_val]⟩

/-- For `m = 0`, `modularGroupCoordInterp 0` fails surjectivity on domain. -/
theorem not_modularGroupCoordInterp_zero_isSurjectiveOnDomain :
    ¬ (modularGroupCoordInterp 0).IsSurjectiveOnDomain := by
  intro hsurj; obtain ⟨x, -, hx⟩ := hsurj (-1 : ZMod 0)
  have hcast : ((x 0 : ℕ) : ℤ) = (-1 : ℤ) := hx; omega

/-- Negative witness: `modularGroupCoordInterp 0` is not a `Δ`-to-`Δ'` interpretation. -/
theorem not_modularGroupCoordInterp_zero_isDeltaToDeltaInterpretation {α β γ : Type*}
    (Δ : Set (Language.presburger.Formula ((α × Fin 1) ⊕ γ)))
    (Δ' : Set (Language.presburger.Formula (α ⊕ β))) :
    ¬ (modularGroupCoordInterp 0).IsDeltaToDeltaInterpretation Δ Δ' :=
  fun h ↦ not_modularGroupCoordInterp_zero_isSurjectiveOnDomain h.1

/-- Explicit `HybridLinearRep (Fin 2 → ℕ)` for `(x 0 : ZMod m) = (x 1 : ZMod m)` for all
`m : ℕ`. -/
def modularKernelHybridRep (m : ℕ) : HybridLinearRep (Fin 2 → ℕ) :=
  if m = 0 then ⟨{0}, {![1, 1]}⟩
  else ⟨(Finset.range m).image (fun r ↦ ![r, r]), {![m, 0], ![0, m]}⟩

/-- Explicit membership characterization of `modularKernelHybridRep m`. -/
theorem mem_modularKernelHybridRep_iff (m : ℕ) (v : Fin 2 → ℕ) :
    v ∈ (modularKernelHybridRep m).toSet ↔ (v 0 : ZMod m) = (v 1 : ZMod m) := by
  by_cases hm : m = 0
  · subst hm
    simp only [modularKernelHybridRep, ite_true, HybridLinearRep.mem_toSet_iff,
      Finset.mem_singleton, exists_eq_left, mem_linearSet_iff, zero_add,
      Finset.coe_singleton, AddSubmonoid.mem_closure_singleton]
    have hZ0 : ((v 0 : ZMod 0) = (v 1 : ZMod 0)) ↔ v 0 = v 1 := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.modEq_zero_iff]
    rw [hZ0]; constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_one]
    · intro heq; refine ⟨v, ⟨v 0, ?_⟩, rfl⟩; ext i; fin_cases i <;> simp [heq]
  · have hmPos : 0 < m := Nat.pos_of_ne_zero hm
    simp only [modularKernelHybridRep, hm, ite_false, HybridLinearRep.mem_toSet_iff,
      Finset.mem_image, Finset.mem_range, exists_exists_and_eq_and]
    rw [ZMod.natCast_eq_natCast_iff']; constructor
    · rintro ⟨r, _, hmem⟩
      rw [mem_linearSet_iff] at hmem; rcases hmem with ⟨y, hy, rfl⟩
      have hp1 : ∀ q ∈ AddSubmonoid.closure (({![m, 0], ![0, m]} : Finset (Fin 2 → ℕ)) :
          Set (Fin 2 → ℕ)), m ∣ q 0 ∧ m ∣ q 1 := by
        intro q hq; induction hq using AddSubmonoid.closure_induction with
        | mem p hp =>
          simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
            mem_singleton_iff] at hp
          rcases hp with rfl | rfl
          · exact ⟨dvd_refl m, dvd_zero m⟩
          · exact ⟨dvd_zero m, dvd_refl m⟩
        | zero => exact ⟨dvd_zero m, dvd_zero m⟩
        | add _ _ _ _ ha hb => exact ⟨dvd_add ha.1 hb.1, dvd_add ha.2 hb.2⟩
      obtain ⟨⟨k0, hk0⟩, ⟨k1, hk1⟩⟩ := hp1 y hy
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hk0, hk1]
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
    · intro hmod; refine ⟨v 0 % m, Nat.mod_lt (v 0) hmPos, ?_⟩; rw [mem_linearSet_iff]
      have hm1 : (![m, 0] : Fin 2 → ℕ) ∈ AddSubmonoid.closure
          (({![m, 0], ![0, m]} : Finset (Fin 2 → ℕ)) : Set (Fin 2 → ℕ)) :=
        AddSubmonoid.subset_closure (by simp only [Finset.coe_insert, Finset.coe_singleton,
          mem_insert_iff, mem_singleton_iff, true_or])
      have hm2 : (![0, m] : Fin 2 → ℕ) ∈ AddSubmonoid.closure
          (({![m, 0], ![0, m]} : Finset (Fin 2 → ℕ)) : Set (Fin 2 → ℕ)) :=
        AddSubmonoid.subset_closure (by simp only [Finset.coe_insert, Finset.coe_singleton,
          mem_insert_iff, mem_singleton_iff, or_true])
      refine ⟨(v 0 / m) • ![m, 0] + (v 1 / m) • ![0, m],
        AddSubmonoid.add_mem _ (AddSubmonoid.nsmul_mem _ hm1 _)
          (AddSubmonoid.nsmul_mem _ hm2 _), ?_⟩
      ext i; fin_cases i
      · simp [mul_comm, Nat.mod_add_div]
      · simp [hmod, mul_comm, Nat.mod_add_div]

/-- The flattened `Fin 2 → ℕ` pullback of equality on `ZMod m` equals
`(modularKernelHybridRep m).toSet`. -/
theorem coordPullbackFin_modular_eq_kernelHybridRep (m : ℕ) :
    coordPullbackFin (modularGroupCoordInterp m) {p : Fin 2 → ZMod m | p 0 = p 1} =
      (modularKernelHybridRep m).toSet := by
  ext v; rw [mem_modularKernelHybridRep_iff]
  simp only [mem_coordPullbackFin_iff, modularGroupCoordInterp_domain, mem_univ, implies_true,
    modularGroupCoordInterp_interpFun, mem_ofPred_eq, true_and]
  have hf0 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 1)) = (0 : Fin 2) := by decide
  have hf1 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 1)) = (1 : Fin 2) := by decide
  rw [hf0, hf1]

/-- Explicit `LinearSetRep (Fin 1 → ℕ)` for a congruence coset fiber `{x | (x 0 : ZMod m) = z}`
when `[NeZero m]`. -/
def modularCosetLinearRep (m : ℕ) (z : ZMod m) : LinearSetRep (Fin 1 → ℕ) :=
  ⟨fun _ ↦ z.val, {fun _ ↦ m}⟩

/-- Explicit membership characterization of `(modularCosetLinearRep m z).toSet` for `[NeZero m]`. -/
theorem coordPullbackFin_modular_singleton_eq_linearRep (m : ℕ) [NeZero m] (z : ZMod m) :
    coordPullbackFin (modularGroupCoordInterp m) {f : Fin 1 → ZMod m | f 0 = z} =
      (modularCosetLinearRep m z).toSet := by
  ext x
  simp only [mem_coordPullbackFin_iff, modularGroupCoordInterp_domain, mem_univ, implies_true,
    modularGroupCoordInterp_interpFun, mem_ofPred_eq, true_and, modularCosetLinearRep,
    LinearSetRep.mem_toSet_iff, mem_linearSet_iff, Finset.coe_singleton,
    AddSubmonoid.mem_closure_singleton]
  have hf0 : finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) = (0 : Fin 1) := by decide
  rw [hf0]; constructor
  · intro hx
    have hmod : x 0 % m = z.val := by rw [← ZMod.val_natCast m (x 0), hx]
    refine ⟨(x 0 / m) • (fun _ ↦ m), ⟨x 0 / m, rfl⟩, ?_⟩
    ext i; have hi : i = (0 : Fin (1 * 1)) := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [hi]; change z.val + (x 0 / m) * m = x 0
    rw [← hmod, Nat.mul_comm (x 0 / m) m, Nat.mod_add_div]
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, add_zero]

/-- Zero class on `Quotient (modularGroupCoordInterp m).kernelSetoid`. -/
def modQuotZero (m : ℕ) : Quotient (modularGroupCoordInterp m).kernelSetoid :=
  Quotient.mk (modularGroupCoordInterp m).kernelSetoid ⟨fun _ ↦ 0, Set.mem_univ _⟩

/-- Unit class on `Quotient (modularGroupCoordInterp m).kernelSetoid`. -/
def modQuotOne (m : ℕ) : Quotient (modularGroupCoordInterp m).kernelSetoid :=
  Quotient.mk (modularGroupCoordInterp m).kernelSetoid ⟨fun _ ↦ 1, Set.mem_univ _⟩

/-- Addition on `Quotient (modularGroupCoordInterp m).kernelSetoid`. -/
def modQuotAdd (m : ℕ) :
    Quotient (modularGroupCoordInterp m).kernelSetoid →
    Quotient (modularGroupCoordInterp m).kernelSetoid →
    Quotient (modularGroupCoordInterp m).kernelSetoid :=
  Quotient.lift₂
    (fun x y ↦ Quotient.mk (modularGroupCoordInterp m).kernelSetoid
      ⟨fun _ ↦ x.1 0 + y.1 0, Set.mem_univ _⟩)
    (fun x₁ y₁ x₂ y₂ hx hy ↦ Quotient.sound <| by
      change (modularGroupCoordInterp m).kernelSetoid.r x₁ x₂ at hx
      change (modularGroupCoordInterp m).kernelSetoid.r y₁ y₂ at hy
      change (modularGroupCoordInterp m).kernelSetoid.r _ _
      rw [CoordinateInterpretation.kernelSetoid_rel_iff] at hx hy ⊢
      simp only [modularGroupCoordInterp_interpFun, Nat.cast_add] at hx hy ⊢; rw [hx, hy])

/-- Explicit `Language.presburger.Structure` on
`Quotient (modularGroupCoordInterp m).kernelSetoid`. -/
@[instance_reducible] def modQuotPresburgerStructure (m : ℕ) :
    Language.presburger.Structure (Quotient (modularGroupCoordInterp m).kernelSetoid) where
  funMap {n} f x :=
    match n, f with
    | 0, .zero => modQuotZero m
    | 0, .one => modQuotOne m
    | 2, .add => modQuotAdd m (x 0) (x 1)
  RelMap r := isEmptyElim r

/-- `quotientEquiv` preserves `modQuotZero`. -/
@[simp] theorem modQuotEquiv_zero (m : ℕ) [NeZero m] :
    (modularGroupCoordInterp m).quotientEquiv
        (modularGroupCoordInterp_isSurjectiveOnDomain m) (modQuotZero m) = (0 : ZMod m) := by
  simp [modQuotZero, CoordinateInterpretation.quotientEquiv_apply]

/-- `quotientEquiv` preserves `modQuotOne`. -/
@[simp] theorem modQuotEquiv_one (m : ℕ) [NeZero m] :
    (modularGroupCoordInterp m).quotientEquiv
        (modularGroupCoordInterp_isSurjectiveOnDomain m) (modQuotOne m) = (1 : ZMod m) := by
  simp [modQuotOne, CoordinateInterpretation.quotientEquiv_apply]

/-- `quotientEquiv` preserves `modQuotAdd`. -/
@[simp] theorem modQuotEquiv_add (m : ℕ) [NeZero m]
    (q₁ q₂ : Quotient (modularGroupCoordInterp m).kernelSetoid) :
    (modularGroupCoordInterp m).quotientEquiv
        (modularGroupCoordInterp_isSurjectiveOnDomain m) (modQuotAdd m q₁ q₂) =
      (modularGroupCoordInterp m).quotientEquiv
          (modularGroupCoordInterp_isSurjectiveOnDomain m) q₁ +
        (modularGroupCoordInterp m).quotientEquiv
          (modularGroupCoordInterp_isSurjectiveOnDomain m) q₂ := by
  induction q₁ using Quotient.inductionOn with
  | h x => induction q₂ using Quotient.inductionOn with
    | h y => simp [modQuotAdd, CoordinateInterpretation.quotientEquiv_apply]

/-- Explicit `Language.presburger`-equivalence between
`Quotient (modularGroupCoordInterp m).kernelSetoid` and `ZMod m` for `[NeZero m]`. -/
noncomputable def modQuotPresburgerEquiv (m : ℕ) [NeZero m] :
    @Language.Equiv Language.presburger
      (Quotient (modularGroupCoordInterp m).kernelSetoid) (ZMod m)
      (modQuotPresburgerStructure m) inferInstance :=
  let _ : Language.presburger.Structure (Quotient (modularGroupCoordInterp m).kernelSetoid) :=
    modQuotPresburgerStructure m
  { toEquiv := (modularGroupCoordInterp m).quotientEquiv
      (modularGroupCoordInterp_isSurjectiveOnDomain m)
    map_fun' := by
      intro n f x; match n, f with
      | 0, .zero =>
        change (modularGroupCoordInterp m).quotientEquiv _ (modQuotZero m) =
          Structure.funMap (L := Language.presburger) (M := ZMod m) presburgerFunc.zero _
        rw [modQuotEquiv_zero, Language.presburger.funMap_zero]
      | 0, .one =>
        change (modularGroupCoordInterp m).quotientEquiv _ (modQuotOne m) =
          Structure.funMap (L := Language.presburger) (M := ZMod m) presburgerFunc.one _
        rw [modQuotEquiv_one, Language.presburger.funMap_one]
      | 2, .add =>
        change (modularGroupCoordInterp m).quotientEquiv _ (modQuotAdd m (x 0) (x 1)) =
          Structure.funMap (L := Language.presburger) (M := ZMod m) presburgerFunc.add _
        rw [modQuotEquiv_add, Language.presburger.funMap_add]; rfl
    map_rel' := fun r _ ↦ isEmptyElim r }

private def modRelabelTerm {α β : Type*} {k : ℕ}
    (t : Language.presburger.Term ((α ⊕ β) ⊕ Fin k)) :
    Language.presburger.Term (((α × Fin 1) ⊕ (β × Fin 1)) ⊕ Fin k) :=
  t.relabel (Sum.map (Sum.map (fun x : α ↦ (x, (0 : Fin 1)))
    (fun y : β ↦ (y, (0 : Fin 1)))) _root_.id)

private lemma realize_modRelabelTerm {α β : Type*} {k : ℕ} (m : ℕ)
    (t : Language.presburger.Term ((α ⊕ β) ⊕ Fin k))
    (a : α → Fin 1 → ℕ) (b : β → Fin 1 → ℕ) (ys : Fin k → ℕ) :
    ((modRelabelTerm t).realize (M := ℕ)
        (Sum.elim (Sum.elim (Function.uncurry a) (Function.uncurry b)) ys) : ZMod m) =
      t.realize (M := ZMod m) (Sum.elim (Sum.elim
        (fun x ↦ (modularGroupCoordInterp m).interpFun (a x))
        (fun y ↦ (modularGroupCoordInterp m).interpFun (b y))) (fun i ↦ (ys i : ZMod m))) := by
  induction t with
  | var v => rcases v with ((x | y) | i) <;> simp [modRelabelTerm]
  | @func l f ts ih =>
    match l, f with
    | 0, presburgerFunc.zero =>
      simp only [modRelabelTerm, Term.relabel, Term.realize, Language.presburger.funMap_zero,
        Nat.cast_zero]
    | 0, presburgerFunc.one =>
      simp only [modRelabelTerm, Term.relabel, Term.realize, Language.presburger.funMap_one,
        Nat.cast_one]
    | 2, presburgerFunc.add =>
      have hL : ∀ ρ, (modRelabelTerm (Term.func presburgerFunc.add ts)).realize (M := ℕ) ρ =
          (modRelabelTerm (ts 0)).realize (M := ℕ) ρ +
          (modRelabelTerm (ts 1)).realize (M := ℕ) ρ := fun _ ↦ by
        simp only [modRelabelTerm, Term.relabel, Term.realize, Language.presburger.funMap_add]
      have hR : ∀ ρ, (Term.func presburgerFunc.add ts).realize (M := ZMod m) ρ =
          (ts 0).realize (M := ZMod m) ρ + (ts 1).realize (M := ZMod m) ρ := fun _ ↦ by
        simp only [Term.realize, Language.presburger.funMap_add]
      rw [hL, hR, Nat.cast_add, ih 0, ih 1]

/-- First-order `Language.presburger` formula expressing congruence `t₁ ≡ t₂ [MOD m]` over `ℕ`
using one existential witness `∃ q, t₁ = t₂ + m • q ∨ t₂ = t₁ + m • q`. -/
def modCongrEqFormula (m : ℕ) {δ : Type*} {k : ℕ}
    (t₁ t₂ : Language.presburger.Term (δ ⊕ Fin k)) : Language.presburger.BoundedFormula δ k :=
  let u₁ := t₁.relabel (Sum.map _root_.id Fin.castSucc)
  let u₂ := t₂.relabel (Sum.map _root_.id Fin.castSucc)
  let q : Language.presburger.Term (δ ⊕ Fin (k + 1)) := Term.var (Sum.inr (Fin.last k))
  BoundedFormula.ex ((u₁.bdEqual (u₂ + m • q)) ⊔ (u₂.bdEqual (u₁ + m • q)))

/-- Realization of `modCongrEqFormula` over `ℕ` is equivalent to equality in `ZMod m`. -/
theorem realize_modCongrEqFormula (m : ℕ) {δ : Type*} {k : ℕ}
    (t₁ t₂ : Language.presburger.Term (δ ⊕ Fin k)) (v : δ → ℕ) (xs : Fin k → ℕ) :
    (modCongrEqFormula m t₁ t₂).Realize v xs ↔
      (t₁.realize (M := ℕ) (Sum.elim v xs) : ZMod m) =
        (t₂.realize (M := ℕ) (Sum.elim v xs) : ZMod m) := by
  simp only [modCongrEqFormula, BoundedFormula.realize_ex, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, Language.presburger.realize_add,
    Language.presburger.realize_nsmul, smul_eq_mul]
  have hsub : ∀ (t : Language.presburger.Term (δ ⊕ Fin k)) (a : ℕ),
      (t.relabel (Sum.map _root_.id Fin.castSucc)).realize (M := ℕ)
        (Sum.elim v (Fin.snoc xs a)) = t.realize (M := ℕ) (Sum.elim v xs) := fun t a ↦ by
    rw [Term.realize_relabel]
    exact congrArg (t.realize (M := ℕ)) (funext fun i ↦ by cases i <;> simp)
  have hq : ∀ a : ℕ, (Term.var (Sum.inr (Fin.last k)) :
      Language.presburger.Term (δ ⊕ Fin (k + 1))).realize (M := ℕ)
      (Sum.elim v (Fin.snoc xs a)) = a := fun _ ↦ by simp
  simp_rw [hsub t₁, hsub t₂, hq]; constructor
  · rintro ⟨a, ha | ha⟩
    · have h := congrArg (Nat.cast : ℕ → ZMod m) ha
      simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] using h
    · have h := congrArg (Nat.cast : ℕ → ZMod m) ha
      simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] using h.symm
  · intro hZ; rw [ZMod.natCast_eq_natCast_iff] at hZ
    by_cases hle : t₂.realize (M := ℕ) (Sum.elim v xs) ≤ t₁.realize (M := ℕ) (Sum.elim v xs)
    · obtain ⟨k', hk'⟩ := (Nat.modEq_iff_dvd' hle).mp hZ.symm; exact ⟨k', Or.inl (by omega)⟩
    · obtain ⟨k', hk'⟩ := (Nat.modEq_iff_dvd' (Nat.le_of_not_le hle)).mp hZ
      exact ⟨k', Or.inr (by omega)⟩

/-- Translates a `Language.presburger` bounded formula over `α ⊕ β` modulo `m`. -/
def translateModBoundedFormula (m : ℕ) {α β : Type*} :
    ∀ {k : ℕ}, Language.presburger.BoundedFormula (α ⊕ β) k →
      Language.presburger.BoundedFormula ((α × Fin 1) ⊕ (β × Fin 1)) k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => modCongrEqFormula m (modRelabelTerm t₁) (modRelabelTerm t₂)
  | _, .rel r _ => isEmptyElim r
  | _, .imp φ ψ => (translateModBoundedFormula m φ).imp (translateModBoundedFormula m ψ)
  | _, .all θ => (translateModBoundedFormula m θ).all

/-- Realization equivalence for `translateModBoundedFormula` when `[NeZero m]`. -/
theorem realize_translateModBoundedFormula (m : ℕ) [NeZero m] {α β : Type*} :
    ∀ {k : ℕ} (φ : Language.presburger.BoundedFormula (α ⊕ β) k)
      (a : α → Fin 1 → ℕ) (b : β → Fin 1 → ℕ) (ys : Fin k → ℕ),
      (translateModBoundedFormula m φ).Realize
          (Sum.elim (Function.uncurry a) (Function.uncurry b)) ys ↔
        φ.Realize (Sum.elim (fun x ↦ (modularGroupCoordInterp m).interpFun (a x))
          (fun y ↦ (modularGroupCoordInterp m).interpFun (b y))) (fun i ↦ (ys i : ZMod m)) := by
  intro k φ a b ys; induction φ with
  | falsum => simp only [translateModBoundedFormula, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simp only [translateModBoundedFormula, BoundedFormula.Realize]
    rw [realize_modCongrEqFormula, realize_modRelabelTerm, realize_modRelabelTerm]
  | rel r _ => exact isEmptyElim r
  | imp φ ψ ihφ ihψ =>
    simp only [translateModBoundedFormula, BoundedFormula.Realize, ihφ ys, ihψ ys]
  | @all n θ ih =>
    simp only [translateModBoundedFormula, BoundedFormula.realize_all]; constructor
    · intro h z; let ys' : Fin (n + 1) → ℕ := Fin.snoc ys z.val
      have h' := (ih ys').mp (h z.val)
      have hsnoc : (fun i : Fin (n + 1) ↦ (ys' i : ZMod m)) =
          Fin.snoc (fun i : Fin n ↦ (ys i : ZMod m)) z := by
        funext i; cases i using Fin.lastCases <;> simp [ys']
      simpa only [hsnoc] using h'
    · intro h k0; let ys' : Fin (n + 1) → ℕ := Fin.snoc ys k0
      refine (ih ys').mpr ?_
      have hsnoc : (fun i : Fin (n + 1) ↦ (ys' i : ZMod m)) =
          Fin.snoc (fun i : Fin n ↦ (ys i : ZMod m)) (k0 : ZMod m) := by
        funext i; cases i using Fin.lastCases <;> simp [ys']
      simpa only [hsnoc] using h (k0 : ZMod m)

/-- Top-level `Formula` translation for `modularGroupCoordInterp m`. -/
def translateModFormula (m : ℕ) {α β : Type*} (φ : Language.presburger.Formula (α ⊕ β)) :
    Language.presburger.Formula ((α × Fin 1) ⊕ (β × Fin 1)) :=
  translateModBoundedFormula m φ

/-- Definitional unfolding of `translateModFormula`. -/
theorem translateModFormula_def (m : ℕ) {α β : Type*}
    (φ : Language.presburger.Formula (α ⊕ β)) :
    translateModFormula m φ = translateModBoundedFormula m φ := by rfl

/-- Full syntactic `IsDeltaToDeltaInterpretation Set.univ Set.univ` theorem for
`modularGroupCoordInterp m` in `Language.presburger` when `[NeZero m]`. -/
theorem modularGroupCoordInterp_isDeltaToDeltaInterpretation (m : ℕ) [NeZero m] {α β : Type*} :
    (modularGroupCoordInterp m).IsDeltaToDeltaInterpretation
      (Set.univ : Set (Language.presburger.Formula ((α × Fin 1) ⊕ (β × Fin 1))))
      (Set.univ : Set (Language.presburger.Formula (α ⊕ β))) := by
  refine CoordinateInterpretation.IsDeltaToDeltaInterpretation.of_coordLift
    (modularGroupCoordInterp m) (modularGroupCoordInterp_isSurjectiveOnDomain m) ?_
  intro φ _; refine ⟨translateModFormula m φ, Set.mem_univ _, fun a b _ _ ↦ ?_⟩
  let d0 : Fin 0 → ℕ := @default (Fin 0 → ℕ) Unique.instInhabited
  have hreal := realize_translateModBoundedFormula m φ a b d0
  have hd : (fun i : Fin 0 ↦ (d0 i : ZMod m)) =
      (@default (Fin 0 → ZMod m) Unique.instInhabited) := funext fun i ↦ Fin.elim0 i
  rw [hd] at hreal; exact hreal

/-- Combined bridge theorem for `modularGroupCoordInterp m` (`[NeZero m]`): surjectivity, quotient
Presburger isomorphism `Quotient (modularGroupCoordInterp m).kernelSetoid ≃[presburger] ZMod m`,
full `IsDeltaToDeltaInterpretation Set.univ Set.univ` translation, semilinear pullback
preservation, and explicit hybrid/linear representations of kernel and residue cosets. -/
theorem modularGroup_coordInterp_presburger (m : ℕ) [NeZero m] :
    (modularGroupCoordInterp m).IsSurjectiveOnDomain ∧
      Nonempty (@Language.Equiv Language.presburger
        (Quotient (modularGroupCoordInterp m).kernelSetoid) (ZMod m)
        (modQuotPresburgerStructure m) inferInstance) ∧
      (∀ (α β : Type*),
        (modularGroupCoordInterp m).IsDeltaToDeltaInterpretation
          (Set.univ : Set (Language.presburger.Formula ((α × Fin 1) ⊕ (β × Fin 1))))
          (Set.univ : Set (Language.presburger.Formula (α ⊕ β)))) ∧
      (∀ (n : ℕ) (B : Set (ZMod m)) (S : Set (Fin n → ZMod m)),
        B.Definable Language.presburger S →
          IsSemilinearSet (coordPullback (modularGroupCoordInterp m) S) ∧
          IsSemilinearSet (coordPullbackFin (modularGroupCoordInterp m) S)) ∧
      coordPullbackFin (modularGroupCoordInterp m) {p : Fin 2 → ZMod m | p 0 = p 1} =
        (modularKernelHybridRep m).toSet ∧
      (∀ z : ZMod m,
        coordPullbackFin (modularGroupCoordInterp m) {f : Fin 1 → ZMod m | f 0 = z} =
          (modularCosetLinearRep m z).toSet) := by
  refine ⟨modularGroupCoordInterp_isSurjectiveOnDomain m, ⟨modQuotPresburgerEquiv m⟩,
    fun α β ↦ modularGroupCoordInterp_isDeltaToDeltaInterpretation m, ?_,
    coordPullbackFin_modular_eq_kernelHybridRep m,
    fun z ↦ coordPullbackFin_modular_singleton_eq_linearRep m z⟩
  intro n B S hS
  have hinterp := modularGroupCoordInterp_isDeltaToDeltaInterpretation m (α := Fin n) (β := B)
  exact ⟨(coordInterp_preserves_presburgerDef (modularGroupCoordInterp m) B S
      IsSemilinearSet.univ hinterp hS).1,
    (coordInterp_preserves_presburgerDef_fin (modularGroupCoordInterp m) B S
      IsSemilinearSet.univ hinterp hS).1⟩

end ModularInterpretation

/-! ### 4. Non-Vacuity Witnesses and Concrete Positive/Negative Separation -/

section Witnesses

/-- Non-vacuity and separation witness uniting `intInNatPairInterp` (kernel membership for `-3`
represented by `(1, 4)` and `(2, 5)`) with `modularGroupCoordInterp` (positive witness at `m = 3`
and negative non-surjectivity witness at `m = 0`). -/
theorem exists_coordInterp_presburger_positive_and_negative :
    (intInNatPairInterp.interpFun ![1, 4] = (-3 : ℤ) ∧
      ![1, 4, 2, 5] ∈ intPairKernelLinearRep.toSet ∧
      ![1, 4, 3, 5] ∈ intPairStrictOrderHybridRep.toSet) ∧
    ((modularGroupCoordInterp 3).IsSurjectiveOnDomain ∧
      ![4, 1] ∈ (modularKernelHybridRep 3).toSet ∧
      ![4, 2] ∉ (modularKernelHybridRep 3).toSet) ∧
    (¬ (modularGroupCoordInterp 0).IsSurjectiveOnDomain ∧
      ![3, 3] ∈ (modularKernelHybridRep 0).toSet ∧
      ![4, 1] ∉ (modularKernelHybridRep 0).toSet) := by
  refine ⟨⟨by norm_num, ?_, ?_⟩, ⟨modularGroupCoordInterp_isSurjectiveOnDomain 3, ?_, ?_⟩,
    ⟨not_modularGroupCoordInterp_zero_isSurjectiveOnDomain, ?_, ?_⟩⟩
  all_goals first
    | (rw [mem_intPairKernelLinearRep_iff]; decide)
    | (rw [mem_intPairStrictOrderHybridRep_iff]; decide)
    | (rw [mem_modularKernelHybridRep_iff]; decide)

end Witnesses

end

end PaperLib.ModelTheory.Quotient
