/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Quotient

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted Geometric Expansion and Definite Unitary Base-Change Comparison

Formalization of Arthur's `(G, M)`-families, weighted orbital integrals, twisted `(G, M, θ)`-
families, coarse and fine geometric expansions of the invariant and twisted trace formulas, and
the definite unitary geometric comparison `J_geom^{U(V)}(f) = J_geom^{GL_n, θ}(φ)`.

## Main definitions

* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.GMFamily`, `arthurWeight`,
  `arthurLeviWeight`, and `GMOrthogonalSet`: parabolic `(G, M)`-families, Arthur weights, and
  orthogonal sets.
* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.OrbitalWeightMeasure`,
  `ThreePlaceFactor`, `weightedOrbitalIntegral`, `leviWeightedOrbitalIntegral`, and
  `parabolicConstTerm`: weighted orbital integrals and parabolic constant terms.
* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.WallInvolution`,
  `WallInvolution.Orbit`, `WallInvolution.foldGMFamily`, and `twistedWeightedOrbitalIntegral`:
  base-change wall involutions, `θ`-folding, and twisted weighted orbital integrals.
* `PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.weylSymmetryFactor`,
  `coarseGeometricSide`, `fineGeometricSide`, and `anisotropicStableOrbital`: coarse/fine
  geometric expansions and stable orbital integrals on definite unitary groups.

## Main results

* `GMFamily.poleCancellation`, `arthurLeviWeight_mul`, `arthurWeight_mul`,
  `arthurWeight_centralTwist`, and `GMOrthogonalSet.arthurWeight_expFamily`.
* `weightedOrbitalIntegral_splitting`, `weightedOrbitalIntegral_threePlace_collapse`,
  `WallInvolution.foldGMFamily_mul`, and `twistedWeightedOrbitalIntegral_simple_proper_vanish`.
* `coarseGeometricSide_eq_fineGeometricSide`, `fineGeometricSide_enlarge_spherical`,
  `fineGeometricSide_enlarge_descent`, and `twistedFineGeometric_eq_regElliptic_of_simple`.
* `anisotropic_fineGeometric_eq_orbitalSum`, `anisotropicGeometric_eq_stableSum`,
  `globalTransferProduct_eq_one_match`, `definiteUnitary_eq_twistedGeometric`, and
  `definiteUnitary_twistedGeometric_bridge`.

## Implementation notes

All proofs use strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* J. Arthur, *The trace formula in invariant form*, Ann. of Math. (2) **114** (1981), 1--74,
  MR0630771.
* J. Arthur, *The invariant trace formula. II. Global theory*, J. Amer. Math. Soc. **1** (1988),
  501--554, MR0933321.
* J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Annals of Mathematics Studies **120**, Princeton Univ. Press, 1989, MR1007299.
* R. E. Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. **275** (1986),
  365--399, MR0858284.
* J.-P. Labesse, *Changement de base CM et séries discrètes*, in *On the Stabilization of the
  Trace Formula*, Int. Press, 2011, Ch. 3--5, MR2856380.
* L. Clozel, M. Harris, and J.-P. Labesse, *Construction of automorphic Galois representations,
  I*, in *On the Stabilization of the Trace Formula*, Int. Press, 2011, MR2856383.
-/

public noncomputable section

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Parabolic `(G, M)`-Families and Arthur's Weights `c_M` -/

section GMFamilies

variable {S : Type*} {K : Type*}

/-- Sign `±1` assigned to a Boolean chamber orientation across a single parabolic wall. -/
def chamberSign [One K] [Neg K] (b : Bool) : K :=
  if b then 1 else -1

/-- Chamber orientation obtained by reflecting across a single wall `α`. -/
def flipWall [DecidableEq S] (ε : S → Bool) (α : S) : S → Bool :=
  fun β => if β = α then !ε β else ε β

/-- Reflecting across wall `α` negates the total chamber orientation sign. -/
theorem prod_chamberSign_flipWall [Fintype S] [DecidableEq S] [CommRing K]
    (ε : S → Bool) (α : S) :
    (∏ β : S, (chamberSign (flipWall ε α β) : K)) = -(∏ β : S, (chamberSign (ε β) : K)) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α)]
  have hrest : ∏ β ∈ Finset.univ.erase α, (chamberSign (flipWall ε α β) : K) =
      ∏ β ∈ Finset.univ.erase α, (chamberSign (ε β) : K) :=
    Finset.prod_congr rfl fun _ hβ => by simp only [flipWall, Finset.ne_of_mem_erase hβ, ↓reduceIte]
  rw [hrest]
  cases hε : ε α <;> simp only [flipWall, ↓reduceIte, hε, Bool.not_false, Bool.not_true,
    chamberSign, Bool.false_eq_true, one_mul, neg_one_mul, neg_neg]

/-- A parabolic `(G, M)`-family over a wall set `S` with coefficients in `K`, represented by its
chamber-indexed squarefree Taylor jets `coeff ε A` satisfying Arthur's wall compatibility. -/
@[ext]
structure GMFamily (S : Type*) (K : Type*) where
  /-- The squarefree Taylor jet coefficient for chamber `ε` and wall subset `A`. -/
  coeff : (S → Bool) → Finset S → K
  /-- Wall compatibility: chambers adjacent across a wall `α ∉ A` have equal `A`-coefficients. -/
  wall_compat : ∀ (ε ε' : S → Bool) (α : S) (A : Finset S),
    (∀ β, β ≠ α → ε' β = ε β) → α ∉ A → coeff ε' A = coeff ε A

/-- Chamber-wall independence over a finite wall set: `c.coeff ε A` depends only on `ε|_A`. -/
theorem GMFamily.eval_eq_of_eqOn [Finite S] (c : GMFamily S K)
    {ε ε' : S → Bool} {A : Finset S} (heq : ∀ α ∈ A, ε' α = ε α) :
    c.coeff ε' A = c.coeff ε A := by
  classical
  let _ := Fintype.ofFinite S
  have hind : ∀ (T : Finset S) (δ' : S → Bool),
      (∀ α ∈ T, α ∉ A) → (∀ α, α ∉ T → δ' α = ε α) → c.coeff δ' A = c.coeff ε A := by
    intro T; induction T using Finset.induction_on with
    | empty => intro δ' _ h; rw [show δ' = ε from funext fun α => h α (Finset.notMem_empty α)]
    | @insert α T _ ih =>
      intro δ' hdisj h
      rw [← c.wall_compat δ' (Function.update δ' α (ε α)) α A
        (fun _ hne => Function.update_of_ne hne (ε α) δ') (hdisj α (Finset.mem_insert_self α T))]
      refine ih _ (fun β hβ => hdisj β (Finset.mem_insert_of_mem hβ)) fun β hβT => ?_
      by_cases hβα : β = α
      · subst hβα; exact Function.update_self β (ε β) δ'
      · rw [Function.update_of_ne hβα (ε α) δ']
        exact h β (by simp only [Finset.mem_insert, hβα, hβT, or_self, not_false_eq_true])
  exact hind (Finset.univ.filter fun α : S => ε' α ≠ ε α) ε'
    (fun α hα hαA => (Finset.mem_filter.mp hα).2 (heq α hαA))
    (fun α hα => by by_contra hne; exact hα (Finset.mem_filter.mpr ⟨Finset.mem_univ α, hne⟩))

/-- Unit `(G, M)`-family `1` (concentrated in degree `0`). -/
def GMFamily.one [Zero K] [One K] : GMFamily S K where
  coeff _ A := if A.Nonempty then 0 else 1
  wall_compat _ _ _ _ _ _ := rfl

/-- Pointwise sum of two `(G, M)`-families. -/
def GMFamily.add [Add K] (c d : GMFamily S K) : GMFamily S K where
  coeff ε A := c.coeff ε A + d.coeff ε A
  wall_compat ε ε' α A h hα := by rw [c.wall_compat ε ε' α A h hα, d.wall_compat ε ε' α A h hα]

/-- Scalar multiple of a `(G, M)`-family. -/
def GMFamily.smul [Mul K] (r : K) (c : GMFamily S K) : GMFamily S K where
  coeff ε A := r * c.coeff ε A
  wall_compat ε ε' α A h hα := by rw [c.wall_compat ε ε' α A h hα]

/-- Leibniz subset-convolution product of two `(G, M)`-families. -/
def GMFamily.mul [DecidableEq S] [CommSemiring K] (c d : GMFamily S K) : GMFamily S K where
  coeff ε A := ∑ B ∈ A.powerset, c.coeff ε B * d.coeff ε (A \ B)
  wall_compat ε ε' α A h hα :=
    Finset.sum_congr rfl fun B hB => by
      have hBA : B ⊆ A := Finset.mem_powerset.mp hB
      rw [c.wall_compat ε ε' α B h (fun h1 => hα (hBA h1)),
        d.wall_compat ε ε' α (A \ B) h (fun h1 => hα (Finset.mem_sdiff.mp h1).1)]

/-- **Pole Cancellation (Regularity at `λ = 0`)**: for any `(G, M)`-family `c` and any proper
subset `A ⊂neq S`, the alternating chamber sum of `c.coeff ε A` vanishes identically. -/
theorem GMFamily.poleCancellation [Fintype S] [DecidableEq S] [CommRing K]
    (c : GMFamily S K) {A : Finset S} (hA : A ≠ Finset.univ) :
    ∑ ε : S → Bool, (∏ β : S, (chamberSign (ε β) : K)) * c.coeff ε A = 0 := by
  have ⟨α, hα⟩ : ∃ α : S, α ∉ A := by
    by_contra hall; push Not at hall; exact hA (Finset.eq_univ_of_forall hall)
  have hinv : ∀ ε : S → Bool, flipWall (flipWall ε α) α = ε := fun ε => funext fun β => by
    by_cases h : β = α
    · subst h; simp only [flipWall, ↓reduceIte, Bool.not_not]
    · simp only [flipWall, h, ↓reduceIte]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ε : S → Bool => ε α = true)]
  have hneg : ∑ ε ∈ Finset.univ.filter (fun ε : S → Bool => ¬ε α = true),
        (∏ β : S, (chamberSign (ε β) : K)) * c.coeff ε A =
      -(∑ ε ∈ Finset.univ.filter (fun ε : S → Bool => ε α = true),
        (∏ β : S, (chamberSign (ε β) : K)) * c.coeff ε A) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_bij (fun ε _ => flipWall ε α)
      (fun ε hε => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [flipWall, ↓reduceIte, Bool.eq_false_iff.mpr (Finset.mem_filter.mp hε).2]; rfl⟩)
      (fun _ _ _ _ heq => by simpa only [hinv] using congrArg (flipWall · α) heq)
      (fun ε hε => ⟨flipWall ε α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [flipWall, ↓reduceIte, (Finset.mem_filter.mp hε).2, Bool.not_true,
          Bool.false_eq_true, not_false_eq_true]⟩, hinv ε⟩)
      (fun ε _ => by rw [prod_chamberSign_flipWall, c.wall_compat ε (flipWall ε α) α A
        (fun _ hne => by simp only [flipWall, hne, ↓reduceIte]) hα, neg_mul, neg_neg])
  rw [hneg, add_neg_cancel]

/-- Arthur's scalar weight `c_M` attached to a `(G, M)`-family `c` with wall covolumes `κ`. -/
def arthurWeight [Fintype S] [DecidableEq S] [Field K] (κ : S → K) (c : GMFamily S K) : K :=
  (∏ α : S, κ α)⁻¹ * ∑ ε : S → Bool, (∏ α : S, (chamberSign (ε α) : K)) * c.coeff ε Finset.univ

/-- When `M = G` (`S` empty), Arthur's weight reduces to the degree-0 value `c(∅)`. -/
theorem arthurWeight_empty [Fintype S] [DecidableEq S] [IsEmpty S] [Field K]
    (κ : S → K) (c : GMFamily S K) (ε₀ : S → Bool) :
    arthurWeight κ c = c.coeff ε₀ ∅ := by
  simp only [arthurWeight, Finset.univ_eq_empty, Finset.prod_empty, inv_one, one_mul]
  rw [Finset.sum_eq_single ε₀]
  · intro _ _ hne; exact absurd (funext fun x => IsEmpty.elim ‹IsEmpty S› x) hne
  · intro hmem; exact absurd (Finset.mem_univ ε₀) hmem

/-- Additivity of Arthur's weight functional. -/
theorem arthurWeight_add [Fintype S] [DecidableEq S] [Field K] (κ : S → K) (c d : GMFamily S K) :
    arthurWeight κ (c.add d) = arthurWeight κ c + arthurWeight κ d := by
  simp only [arthurWeight, GMFamily.add, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of Arthur's weight functional. -/
theorem arthurWeight_smul [Fintype S] [DecidableEq S] [Field K]
    (κ : S → K) (r : K) (c : GMFamily S K) : arthurWeight κ (c.smul r) = r * arthurWeight κ c := by
  simp only [arthurWeight, GMFamily.smul, show ∀ ε : S → Bool,
    (∏ α : S, (chamberSign (ε α) : K)) * (r * c.coeff ε Finset.univ) =
    r * ((∏ α : S, (chamberSign (ε α) : K)) * c.coeff ε Finset.univ) from fun _ => by ring,
    ← Finset.mul_sum]; ring

/-- Arthur's weight of the unit family vanishes for every proper Levi (`Nonempty S`). -/
theorem arthurWeight_one_of_nonempty [Fintype S] [DecidableEq S] [Nonempty S] [Field K]
    (κ : S → K) : arthurWeight κ (GMFamily.one : GMFamily S K) = 0 := by
  simp only [arthurWeight, GMFamily.one, Finset.univ_nonempty, ↓reduceIte, mul_zero,
    Finset.sum_const_zero]

/-- Extension of a chamber orientation on a Levi wall subset `B` using an ambient parabolic `τ`. -/
def extendChamber [DecidableEq S] (B : Finset S) (τ : S → Bool) (ε₁ : B → Bool) : S → Bool :=
  fun α => if h : α ∈ B then ε₁ ⟨α, h⟩ else τ α

/-- Restriction of a `(G, M)`-family to a Levi subgroup `L ∈ 𝓛(M)` (indexed by `B ⊆ S`). -/
def GMFamily.leviRestrict [DecidableEq S] (c : GMFamily S K)
    (B : Finset S) (τ : S → Bool) : GMFamily B K where
  coeff ε₁ A := c.coeff (extendChamber B τ ε₁) (A.map (Function.Embedding.subtype (· ∈ B)))
  wall_compat ε₁ ε₁' α A hagree hα := by
    refine c.wall_compat _ _ α.1 _ (fun β hne => ?_) fun hmem => ?_
    · by_cases hβ : β ∈ B
      · simp only [extendChamber, hβ, ↓reduceDIte]
        exact hagree ⟨β, hβ⟩ (fun heq => hne (congrArg Subtype.val heq))
      · simp only [extendChamber, hβ, ↓reduceDIte]
    · rcases Finset.mem_map.mp hmem with ⟨x, hxA, hxval⟩
      exact hα (Subtype.ext hxval ▸ hxA)

/-- Parabolic independence of Levi-restricted Arthur weights: `c_M^L` does not depend on `τ`. -/
theorem arthurWeight_leviRestrict_indep [Finite S] [DecidableEq S] [Field K]
    (κ : S → K) (c : GMFamily S K) (B : Finset S) (τ₁ τ₂ : S → Bool) :
    arthurWeight (fun α : B => κ α.1) (c.leviRestrict B τ₁) =
      arthurWeight (fun α : B => κ α.1) (c.leviRestrict B τ₂) := by
  simp only [arthurWeight, GMFamily.leviRestrict]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => congrArg _ (c.eval_eq_of_eqOn fun _ hα => ?_)
  rcases Finset.mem_map.mp hα with ⟨x, _, rfl⟩
  simp only [extendChamber, Function.Embedding.coe_subtype, x.2, ↓reduceDIte]

/-- Canonical Levi-restricted Arthur weight `c_M^L` for a Levi `L` indexed by `B ⊆ S`. -/
def arthurLeviWeight [DecidableEq S] [Field K]
    (κ : S → K) (c : GMFamily S K) (B : Finset S) : K :=
  arthurWeight (fun α : B => κ α.1) (c.leviRestrict B (fun _ => true))

/-- Explicit chamber-sum expression for `arthurLeviWeight` with any ambient orientation `τ`. -/
theorem arthurLeviWeight_eq_sum [Finite S] [DecidableEq S] [Field K]
    (κ : S → K) (c : GMFamily S K) (B : Finset S) (τ : S → Bool) :
    arthurLeviWeight κ c B =
      (∏ α ∈ B, κ α)⁻¹ *
        ∑ ε : B → Bool, (∏ x : B, (chamberSign (ε x) : K)) * c.coeff (extendChamber B τ ε) B := by
  rw [arthurLeviWeight, arthurWeight_leviRestrict_indep κ c B (fun _ => true) τ]
  simp only [arthurWeight, GMFamily.leviRestrict, Finset.prod_coe_sort]
  have hmap : Finset.univ.map (Function.Embedding.subtype (· ∈ B)) = B := by
    ext α; simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coe_subtype, true_and,
      Subtype.exists, exists_prop, exists_eq_right]
  rw [hmap]

/-- At `L = G` (`B = univ`), `arthurLeviWeight` coincides with `arthurWeight`. -/
theorem arthurLeviWeight_univ [Fintype S] [DecidableEq S] [Field K]
    (κ : S → K) (c : GMFamily S K) : arthurLeviWeight κ c Finset.univ = arthurWeight κ c := by
  rw [arthurLeviWeight_eq_sum κ c Finset.univ (fun _ => true), arthurWeight]
  congr 1
  let eS : ↥(Finset.univ : Finset S) ≃ S :=
    ⟨Subtype.val, fun x => ⟨x, Finset.mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩
  refine Fintype.sum_equiv (Equiv.arrowCongr eS (Equiv.refl Bool)) _ _ fun ε₁ => ?_
  have hsgn : (∏ x : ↥(Finset.univ : Finset S), (chamberSign (ε₁ x) : K)) =
      ∏ α : S, (chamberSign (Equiv.arrowCongr eS (Equiv.refl Bool) ε₁ α) : K) :=
    Fintype.prod_equiv eS _ _ fun _ => rfl
  have hext : extendChamber Finset.univ (fun _ => true) ε₁ =
      Equiv.arrowCongr eS (Equiv.refl Bool) ε₁ :=
    funext fun _ => by simp only [extendChamber, Finset.mem_univ, ↓reduceDIte]; rfl
  rw [hsgn, hext]

/-- At `L = M` (`B = ∅`), `arthurLeviWeight` evaluates the degree-0 coefficient `c(∅)`. -/
theorem arthurLeviWeight_empty [Finite S] [DecidableEq S] [Field K]
    (κ : S → K) (c : GMFamily S K) (ε : S → Bool) : arthurLeviWeight κ c ∅ = c.coeff ε ∅ := by
  rw [arthurLeviWeight_eq_sum κ c ∅ ε, Finset.prod_empty, inv_one, one_mul]
  let ε₀ : ↥(∅ : Finset S) → Bool := fun x => False.elim (Finset.notMem_empty x.1 x.2)
  rw [Finset.sum_eq_single ε₀]
  · rw [show (∏ x : ↥(∅ : Finset S), (chamberSign (ε₀ x) : K)) = 1 from Finset.prod_empty,
      one_mul, show extendChamber ∅ ε ε₀ = ε from
      funext fun _ => by simp only [extendChamber, Finset.notMem_empty, ↓reduceDIte]]
  · intro _ _ hne; exact absurd (funext fun x => False.elim (Finset.notMem_empty x.1 x.2)) hne
  · intro hmem; exact absurd (Finset.mem_univ ε₀) hmem

/-- Arthur's Levi complementarity coefficient `d_M^G(L₁, L₂)`, equal to `1` when `L₁, L₂ ∈ 𝓛(M)`
satisfy `𝔞_M^{L₁} ⊕ 𝔞_M^{L₂} = 𝔞_M^G` and `0` otherwise. -/
def arthurLeviDescentCoeff [Fintype S] [DecidableEq S] [Zero K] [One K]
    (B₁ B₂ : Finset S) : K :=
  if Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = Finset.univ then 1 else 0

private theorem disjoint_and_union_eq_univ_iff [Fintype S] [DecidableEq S] (B₁ B₂ : Finset S) :
    (Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = Finset.univ) ↔ B₂ = B₁ᶜ := by
  constructor
  · rintro ⟨hd, hu⟩; ext α; simp only [Finset.mem_compl]
    exact ⟨fun h2 h1 => Finset.disjoint_left.mp hd h1 h2,
      fun h1 => (Finset.mem_union.mp (hu ▸ Finset.mem_univ α)).resolve_left h1⟩
  · rintro rfl; exact ⟨disjoint_compl_right, Finset.union_compl B₁⟩

private def chamberSplitSubsetEquiv [DecidableEq S] {B B₁ : Finset S} (hsub : B₁ ⊆ B) :
    (B → Bool) ≃ ((B₁ → Bool) × (↥(B \ B₁) → Bool)) where
  toFun ε := (fun x => ε ⟨x.1, hsub x.2⟩, fun y => ε ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)
  invFun p x :=
    if h : x.1 ∈ B₁ then p.1 ⟨x.1, h⟩ else p.2 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, h⟩⟩
  left_inv _ := funext fun x => by by_cases h : x.1 ∈ B₁ <;> simp only [h, ↓reduceDIte]
  right_inv p := by
    rcases p with ⟨_, _⟩; ext x
    · simp only [x.2, ↓reduceDIte]
    · simp only [(Finset.mem_sdiff.mp x.2).2, ↓reduceDIte]

/-- **Levi-Restricted Arthur Product Formula**: for any intermediate Levi `L ∈ 𝓛(M)` indexed by
`B ⊆ S`, `(c · d)_M^L = ∑_{B₁ ⊆ B} c_M^{L₁} d_M^{L₂}` where `L₂` corresponds to `B \ B₁`. -/
theorem arthurLeviWeight_mul [Finite S] [DecidableEq S] [Field K]
    (κ : S → K) (c d : GMFamily S K) (B : Finset S) :
    arthurLeviWeight κ (c.mul d) B =
      ∑ B₁ ∈ B.powerset, arthurLeviWeight κ c B₁ * arthurLeviWeight κ d (B \ B₁) := by
  rw [arthurLeviWeight_eq_sum κ (c.mul d) B (fun _ => true)]
  simp only [GMFamily.mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B₁ hB₁ => ?_
  have hsub : B₁ ⊆ B := Finset.mem_powerset.mp hB₁
  have hκ : (∏ α ∈ B, κ α)⁻¹ = (∏ α ∈ B₁, κ α)⁻¹ * (∏ α ∈ B \ B₁, κ α)⁻¹ := by
    rw [← Finset.prod_sdiff hsub, _root_.mul_comm, mul_inv]
  have hinner : ∑ ε : B → Bool, (∏ x : B, (chamberSign (ε x) : K)) *
        (c.coeff (extendChamber B (fun _ => true) ε) B₁ *
          d.coeff (extendChamber B (fun _ => true) ε) (B \ B₁)) =
      (∑ ε₁ : B₁ → Bool, (∏ x : B₁, (chamberSign (ε₁ x) : K)) *
          c.coeff (extendChamber B₁ (fun _ => true) ε₁) B₁) *
        (∑ ε₂ : ↥(B \ B₁) → Bool, (∏ y : ↥(B \ B₁), (chamberSign (ε₂ y) : K)) *
          d.coeff (extendChamber (B \ B₁) (fun _ => true) ε₂) (B \ B₁)) := by
    rw [Fintype.sum_equiv (chamberSplitSubsetEquiv hsub) _ (fun p =>
      ((∏ x : B₁, (chamberSign (p.1 x) : K)) * c.coeff (extendChamber B₁ (fun _ => true) p.1) B₁) *
      ((∏ y : ↥(B \ B₁), (chamberSign (p.2 y) : K)) *
        d.coeff (extendChamber (B \ B₁) (fun _ => true) p.2) (B \ B₁)))]
    · rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    · intro ε
      have hsgn : (∏ x : B, (chamberSign (ε x) : K)) =
          (∏ x : B₁, (chamberSign (ε ⟨x.1, hsub x.2⟩) : K)) *
            (∏ y : ↥(B \ B₁), (chamberSign (ε ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩) : K)) := by
        rw [show (∏ x : B, (chamberSign (ε x) : K)) =
            ∏ α ∈ B, (chamberSign (extendChamber B (fun _ => true) ε α) : K) by
          rw [← Finset.prod_coe_sort B]; exact Finset.prod_congr rfl fun x _ => by
            simp only [extendChamber, x.2, ↓reduceDIte],
          ← Finset.prod_sdiff hsub, _root_.mul_comm, ← Finset.prod_coe_sort B₁,
          ← Finset.prod_coe_sort (B \ B₁)]
        exact congrArg₂ (· * ·)
          (Finset.prod_congr rfl fun x _ => by simp only [extendChamber, hsub x.2, ↓reduceDIte])
          (Finset.prod_congr rfl fun y _ => by
            simp only [extendChamber, (Finset.mem_sdiff.mp y.2).1, ↓reduceDIte])
      rw [hsgn, c.eval_eq_of_eqOn (ε := extendChamber B₁ (fun _ => true)
            (chamberSplitSubsetEquiv hsub ε).1) (A := B₁) fun _ hα => by
            simp only [extendChamber, hα, hsub hα, ↓reduceDIte, chamberSplitSubsetEquiv,
              Equiv.coe_fn_mk],
        d.eval_eq_of_eqOn (ε := extendChamber (B \ B₁) (fun _ => true)
            (chamberSplitSubsetEquiv hsub ε).2) (A := B \ B₁) fun _ hα => by
            simp only [extendChamber, hα, (Finset.mem_sdiff.mp hα).1, ↓reduceDIte,
              chamberSplitSubsetEquiv, Equiv.coe_fn_mk]]
      simp only [chamberSplitSubsetEquiv, Equiv.coe_fn_mk]; ring
  rw [← Finset.mul_sum, hinner, hκ, arthurLeviWeight_eq_sum κ c B₁ (fun _ => true),
    arthurLeviWeight_eq_sum κ d (B \ B₁) (fun _ => true)]; ring

/-- **Arthur's Product Formula** (Arthur 1981, Lemma 6.3): the Arthur weight of a product of two
`(G, M)`-families decomposes over complementary Levi pairs `(L₁, L₂)` in `𝓛(M)`. -/
theorem arthurWeight_mul [Fintype S] [DecidableEq S] [Field K]
    (κ : S → K) (c d : GMFamily S K) :
    arthurWeight κ (c.mul d) =
      ∑ B₁ : Finset S, ∑ B₂ : Finset S,
        arthurLeviDescentCoeff (K := K) B₁ B₂ *
          arthurLeviWeight κ c B₁ * arthurLeviWeight κ d B₂ := by
  rw [← arthurLeviWeight_univ, arthurLeviWeight_mul]
  rw [show (Finset.univ : Finset S).powerset = Finset.univ from
    Finset.eq_univ_iff_forall.mpr fun B => Finset.mem_powerset.mpr (Finset.subset_univ B)]
  refine Finset.sum_congr rfl fun B₁ _ => ?_
  rw [Finset.sum_eq_single B₁ᶜ]
  · simp only [arthurLeviDescentCoeff, disjoint_and_union_eq_univ_iff, ↓reduceIte, one_mul,
      Finset.compl_eq_univ_sdiff]
  · intro _ _ hne
    simp only [arthurLeviDescentCoeff, disjoint_and_union_eq_univ_iff, hne, ↓reduceIte, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ B₁ᶜ) hmem

/-- A `(G, M)`-family is central (chamber-independent) if its coefficients do not depend on `ε`. -/
def GMFamily.IsCentral (z : GMFamily S K) : Prop :=
  ∀ (ε ε' : S → Bool) (A : Finset S), z.coeff ε A = z.coeff ε' A

/-- **Central Twist Invariance**: multiplying by a central family `z` scales `c_M` by `z(0)`. -/
theorem arthurWeight_central_mul [Fintype S] [DecidableEq S] [Field K]
    (κ : S → K) (c : GMFamily S K) {z : GMFamily S K} (hz : z.IsCentral) (ε₀ : S → Bool) :
    arthurWeight κ (c.mul z) = arthurWeight κ c * z.coeff ε₀ ∅ := by
  have hz0 : ∀ B : Finset S, B.Nonempty → arthurLeviWeight κ z B = 0 := fun B ⟨α, hα⟩ => by
    rw [arthurLeviWeight_eq_sum κ z B (fun _ => true)]
    simp only [show ∀ ε : B → Bool, z.coeff (extendChamber B (fun _ => true) ε) B =
      z.coeff (fun _ => true) B from fun _ => hz _ _ _, ← Finset.sum_mul]
    let c₁ : GMFamily B K := ⟨fun _ _ => 1, fun _ _ _ _ _ _ => rfl⟩
    rw [show ∑ ε : B → Bool, (∏ x : B, (chamberSign (ε x) : K)) = 0 by
      simpa only [c₁, mul_one] using c₁.poleCancellation (A := ∅) fun heq =>
        Finset.notMem_empty (⟨α, hα⟩ : B) (heq ▸ Finset.mem_univ _), zero_mul, mul_zero]
  rw [arthurWeight_mul, Finset.sum_eq_single Finset.univ]
  · rw [Finset.sum_eq_single ∅]
    · simp only [arthurLeviDescentCoeff, Finset.disjoint_empty_right, Finset.union_empty,
        and_self, ↓reduceIte, one_mul, arthurLeviWeight_univ, arthurLeviWeight_empty κ z ε₀]
    · intro B₂ _ hB₂ne; rw [hz0 B₂ (Finset.nonempty_iff_ne_empty.mpr hB₂ne), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ ∅) hmem
  · intro B₁ _ hB₁ne; refine Finset.sum_eq_zero fun B₂ _ => ?_
    by_cases hB₂ : B₂ = ∅
    · subst hB₂; simp only [arthurLeviDescentCoeff, Finset.disjoint_empty_right,
        Finset.union_empty, true_and, hB₁ne, ↓reduceIte, zero_mul]
    · rw [hz0 B₂ (Finset.nonempty_iff_ne_empty.mpr hB₂), mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ Finset.univ) hmem

/-- Normalized central twist invariance: if `z` is central with `z(0) = 1`, then `(c · z)_M = c_M`.
-/
theorem arthurWeight_centralTwist [Fintype S] [DecidableEq S] [Field K]
    (κ : S → K) (c : GMFamily S K) {z : GMFamily S K}
    (hz : z.IsCentral) {ε₀ : S → Bool} (h1 : z.coeff ε₀ ∅ = 1) :
    arthurWeight κ (c.mul z) = arthurWeight κ c := by
  rw [arthurWeight_central_mul κ c hz ε₀, h1, mul_one]

/-- Parabolic descent of a `(G, M)`-family `c` to a `(G, L)`-family on `Bᶜ`. -/
def GMFamily.parabolicDescent [Fintype S] [DecidableEq S]
    (c : GMFamily S K) (B : Finset S) : GMFamily (↥Bᶜ) K :=
  c.leviRestrict Bᶜ (fun _ => true)

/-- Parabolic descent computes the Levi-restricted Arthur weight on `Bᶜ`. -/
theorem arthurWeight_parabolicDescent [Fintype S] [DecidableEq S] [Field K]
    (κ : S → K) (c : GMFamily S K) (B : Finset S) :
    arthurWeight (fun α : ↥Bᶜ => κ α.1) (c.parabolicDescent B) = arthurLeviWeight κ c Bᶜ := by
  simp only [GMFamily.parabolicDescent, arthurLeviWeight]

/-- A `(G, M)`-orthogonal set of chamber vertices `Y(ε) ∈ K^S`: adjacent chambers across wall `β`
differ only along the `β`-coordinate. -/
@[ext]
structure GMOrthogonalSet (S : Type*) (K : Type*) where
  /-- Coordinate `α` of the vertex attached to chamber `ε`. -/
  vertex : (S → Bool) → S → K
  /-- Orthogonality across walls: crossing wall `β` leaves all coordinates `α ≠ β` unchanged. -/
  orthog : ∀ (ε ε' : S → Bool) (α β : S),
    (∀ γ, γ ≠ β → ε' γ = ε γ) → α ≠ β → vertex ε' α = vertex ε α

/-- In a `(G, M)`-orthogonal set, the `α`-coordinate depends only on `ε α`. -/
theorem GMOrthogonalSet.vertex_eq_of_apply_eq [Finite S]
    (Y : GMOrthogonalSet S K) {ε ε' : S → Bool} {α : S} (h : ε' α = ε α) :
    Y.vertex ε' α = Y.vertex ε α := by
  classical
  let cα : GMFamily S (Option K) :=
    ⟨fun δ A => if α ∈ A then some (Y.vertex δ α) else none, fun δ δ' β A hagree hβ => by
      by_cases hαA : α ∈ A
      · simp only [hαA, ↓reduceIte, Y.orthog δ δ' α β hagree (fun heq => hβ (heq ▸ hαA))]
      · simp only [hαA, ↓reduceIte]⟩
  have heq := cα.eval_eq_of_eqOn (A := {α}) fun _ hβ => (Finset.mem_singleton.mp hβ) ▸ h
  simp only [cα, Finset.mem_singleton_self, ↓reduceIte, Option.some.injEq] at heq; exact heq

/-- Exponential `(G, M)`-family `v_P(λ) = exp⟨λ, Y_P⟩` attached to a `(G, M)`-orthogonal set `Y`.
-/
def GMOrthogonalSet.expFamily [CommSemiring K] (Y : GMOrthogonalSet S K) : GMFamily S K where
  coeff ε A := ∏ α ∈ A, Y.vertex ε α
  wall_compat ε ε' β _ hagree hβ :=
    Finset.prod_congr rfl fun α hα => Y.orthog ε ε' α β hagree (fun heq => hβ (heq ▸ hα))

/-- **Arthur Polytope Volume Formula**: the Arthur weight of `Y.expFamily` equals the signed box
volume `∏_{α ∈ S} (Y_α⁺ - Y_α⁻) / κ_α`. -/
theorem GMOrthogonalSet.arthurWeight_expFamily [Fintype S] [DecidableEq S] [Field K]
    (κ : S → K) (Y : GMOrthogonalSet S K) :
    arthurWeight κ Y.expFamily =
      ∏ α : S, (Y.vertex (fun _ => true) α - Y.vertex (fun _ => false) α) / κ α := by
  simp only [arthurWeight, GMOrthogonalSet.expFamily]
  have hcomb : ∀ ε : S → Bool,
      (∏ α : S, (chamberSign (ε α) : K)) * (∏ α : S, Y.vertex ε α) =
        ∏ α : S, (chamberSign (ε α) : K) * Y.vertex (fun _ => ε α) α := fun ε => by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun α _ => by
      rw [Y.vertex_eq_of_apply_eq (ε' := ε) (ε := fun _ => ε α) rfl]
  simp only [hcomb]
  rw [← Fintype.prod_sum (fun (α : S) (b : Bool) => (chamberSign b : K) * Y.vertex (fun _ => b) α),
    Finset.prod_div_distrib, div_eq_inv_mul]
  congr 1
  refine Finset.prod_congr rfl fun α _ => ?_
  simp only [Fintype.sum_bool, chamberSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
  ring

end GMFamilies

/-! ### 2. Weighted Orbital Integrals and Parabolic Splitting Formula -/

section WeightedOrbitalIntegrals

variable {S : Type*} {X X₁ X₂ X₃ : Type*} {K : Type*}

/-- Local orbital measure and `(G, M)`-weight package `(μ, v, D)` on a finite orbital space `X`
over a wall set `S`. -/
structure OrbitalWeightMeasure (S : Type*) (X : Type*) (K : Type*) where
  /-- Local Haar measure weight on `X`. -/
  haar : X → K
  /-- Harish-Chandra `(G, M)`-family weighting each orbital point. -/
  weight : X → GMFamily S K
  /-- Weyl discriminant normalization factor `|D(γ)|^{1/2}`. -/
  disc : K

/-- Product orbital weight measure on a two-place product `X₁ × X₂`. -/
def OrbitalWeightMeasure.prod [DecidableEq S] [CommSemiring K]
    (M₁ : OrbitalWeightMeasure S X₁ K) (M₂ : OrbitalWeightMeasure S X₂ K) :
    OrbitalWeightMeasure S (X₁ × X₂) K where
  haar p := M₁.haar p.1 * M₂.haar p.2
  weight p := (M₁.weight p.1).mul (M₂.weight p.2)
  disc := M₁.disc * M₂.disc

/-- Factorizable test function `(f₁ ⊗ f₂)(x₁, x₂) = f₁(x₁) f₂(x₂)`. -/
def factorTest [Mul K] (f₁ : X₁ → K) (f₂ : X₂ → K) : X₁ × X₂ → K :=
  fun p => f₁ p.1 * f₂ p.2

/-- Unweighted orbital integral `O_γ(f) = D · ∑_{x ∈ X} μ(x) f(x)`. -/
def unweightedOrbitalIntegral [Fintype X] [CommSemiring K]
    (μ : X → K) (D : K) (f : X → K) : K :=
  D * ∑ x : X, μ x * f x

/-- Weighted orbital integral `J_M(γ, f) = D · ∑_{x ∈ X} μ(x) f(x) v_M(x)`. -/
def weightedOrbitalIntegral [Fintype S] [DecidableEq S] [Fintype X] [Field K]
    (κ : S → K) (M : OrbitalWeightMeasure S X K) (f : X → K) : K :=
  M.disc * ∑ x : X, M.haar x * f x * arthurWeight κ (M.weight x)

/-- Levi-restricted weighted orbital integral `J_M^L(γ, f)` for a Levi `L` indexed by `B ⊆ S`. -/
def leviWeightedOrbitalIntegral [DecidableEq S] [Fintype X] [Field K]
    (κ : S → K) (M : OrbitalWeightMeasure S X K) (B : Finset S) (f : X → K) : K :=
  M.disc * ∑ x : X, M.haar x * f x * arthurLeviWeight κ (M.weight x) B

/-- A three-place factorizable orbital package `(M₁, f₁) ⊗ (M₂, f₂) ⊗ (M₃, f₃)` separating two
distinguished places from the remaining places `X₃`. -/
structure ThreePlaceFactor (S X₁ X₂ X₃ K : Type*) where
  /-- Orbital measure at the first distinguished place (e.g. supercuspidal). -/
  M₁ : OrbitalWeightMeasure S X₁ K
  /-- Orbital measure at the second distinguished place (e.g. pseudo-coefficient). -/
  M₂ : OrbitalWeightMeasure S X₂ K
  /-- Orbital measure at the remaining places. -/
  M₃ : OrbitalWeightMeasure S X₃ K
  /-- Test function at the first place. -/
  f₁ : X₁ → K
  /-- Test function at the second place. -/
  f₂ : X₂ → K
  /-- Test function at the remaining places. -/
  f₃ : X₃ → K

/-- Product orbital weight measure of a three-place factorizable package. -/
def ThreePlaceFactor.totalMeasure [DecidableEq S] [CommSemiring K]
    (F : ThreePlaceFactor S X₁ X₂ X₃ K) : OrbitalWeightMeasure S ((X₁ × X₂) × X₃) K :=
  (F.M₁.prod F.M₂).prod F.M₃

/-- Product test function `f₁ ⊗ f₂ ⊗ f₃` of a three-place factorizable package. -/
def ThreePlaceFactor.totalTest [Mul K] (F : ThreePlaceFactor S X₁ X₂ X₃ K) :
    (X₁ × X₂) × X₃ → K :=
  factorTest (factorTest F.f₁ F.f₂) F.f₃

/-- Product of the three local unweighted orbital integrals `O₁(f₁) O₂(f₂) O₃(f₃)`. -/
def ThreePlaceFactor.unweightedProd [Fintype X₁] [Fintype X₂] [Fintype X₃] [CommSemiring K]
    (F : ThreePlaceFactor S X₁ X₂ X₃ K) : K :=
  unweightedOrbitalIntegral F.M₁.haar F.M₁.disc F.f₁ *
    unweightedOrbitalIntegral F.M₂.haar F.M₂.disc F.f₂ *
    unweightedOrbitalIntegral F.M₃.haar F.M₃.disc F.f₃

/-- At `M = G` (`S` empty), normalized weighted orbital integrals equal unweighted ones. -/
theorem weightedOrbitalIntegral_empty [Fintype S] [DecidableEq S] [IsEmpty S] [Fintype X] [Field K]
    (κ : S → K) (M : OrbitalWeightMeasure S X K) (f : X → K)
    (hunit : ∀ x : X, (M.weight x).coeff (fun _ => true) ∅ = 1) :
    weightedOrbitalIntegral κ M f = unweightedOrbitalIntegral M.haar M.disc f := by
  simp only [weightedOrbitalIntegral, unweightedOrbitalIntegral]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => by
    rw [arthurWeight_empty κ (M.weight x) (fun _ => true), hunit x, mul_one])

/-- Scalar homogeneity of weighted orbital integrals in `f`. -/
theorem weightedOrbitalIntegral_smul [Fintype S] [DecidableEq S] [Fintype X] [Field K]
    (κ : S → K) (M : OrbitalWeightMeasure S X K) (r : K) (f : X → K) :
    weightedOrbitalIntegral κ M (fun x => r * f x) = r * weightedOrbitalIntegral κ M f := by
  simp only [weightedOrbitalIntegral]
  have h : ∀ x : X, M.haar x * (r * f x) * arthurWeight κ (M.weight x) =
      r * (M.haar x * f x * arthurWeight κ (M.weight x)) := fun _ => by ring
  simp only [h, ← Finset.mul_sum]; ring

/-- Central-action invariance of `J_M(γ, f)` under normalized central twists of `M.weight`. -/
theorem weightedOrbitalIntegral_centralInvariance [Fintype S] [DecidableEq S] [Fintype X] [Field K]
    (κ : S → K) (M : OrbitalWeightMeasure S X K) (f : X → K)
    (τ : X ≃ X) (z : X → GMFamily S K)
    (hμ : ∀ x, M.haar (τ x) = M.haar x) (hvc : ∀ x, M.weight (τ x) = (M.weight x).mul (z x))
    (hz : ∀ x, (z x).IsCentral) (hz1 : ∀ x, (z x).coeff (fun _ => true) ∅ = 1) :
    weightedOrbitalIntegral κ M (fun x => f (τ x)) = weightedOrbitalIntegral κ M f := by
  simp only [weightedOrbitalIntegral]
  exact congrArg _ (Fintype.sum_equiv τ _ _ fun x => by
    rw [hμ x, hvc x, arthurWeight_centralTwist κ (M.weight x) (hz x) (hz1 x)])

/-- Central-character equivariance: if `f` transforms by `ω ≠ 1` under a central shift, then
`J_M(γ, f) = 0`. -/
theorem weightedOrbitalIntegral_eq_zero_of_centralChar_ne_one
    [Fintype S] [DecidableEq S] [Fintype X] [Field K]
    (κ : S → K) (M : OrbitalWeightMeasure S X K) (ω : K) (f : X → K)
    (τ : X ≃ X) (z : X → GMFamily S K)
    (hμ : ∀ x, M.haar (τ x) = M.haar x) (hvc : ∀ x, M.weight (τ x) = (M.weight x).mul (z x))
    (hz : ∀ x, (z x).IsCentral) (hz1 : ∀ x, (z x).coeff (fun _ => true) ∅ = 1)
    (hchar : ∀ x, f (τ x) = ω * f x) (hω : ω ≠ 1) :
    weightedOrbitalIntegral κ M f = 0 := by
  have h1 := weightedOrbitalIntegral_centralInvariance κ M f τ z hμ hvc hz hz1
  rw [show (fun x => f (τ x)) = (fun x => ω * f x) from funext hchar,
    weightedOrbitalIntegral_smul] at h1
  exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, h1, sub_self])).resolve_left (sub_ne_zero.mpr hω)

/-- Parabolic constant term `f_Q(x_L) = ∑_{x_N} μ_N(x_N) f(x_L, x_N)`. -/
def parabolicConstTerm {XL XN : Type*} [Fintype XN] [CommSemiring K]
    (μN : XN → K) (f : XL × XN → K) : XL → K :=
  fun xL => ∑ xN : XN, μN xN * f (xL, xN)

/-- Parabolic descent of Levi-weighted orbital integrals: when `v_M^L` depends only on `x_L`,
`J_M^L(γ, f)` collapses to `J_M^L(γ, f_Q)`. -/
theorem leviWeightedOrbitalIntegral_eq_constTerm {XL XN : Type*}
    [DecidableEq S] [Fintype XL] [Fintype XN] [Field K]
    (κ : S → K) (ML : OrbitalWeightMeasure S XL K) (μN : XN → K)
    (M : OrbitalWeightMeasure S (XL × XN) K) (B : Finset S) (f : XL × XN → K)
    (hdisc : M.disc = ML.disc) (hhaar : ∀ xL xN, M.haar (xL, xN) = ML.haar xL * μN xN)
    (hv : ∀ xL xN, arthurLeviWeight κ (M.weight (xL, xN)) B = arthurLeviWeight κ (ML.weight xL) B) :
    leviWeightedOrbitalIntegral κ M B f =
      leviWeightedOrbitalIntegral κ ML B (parabolicConstTerm μN f) := by
  simp only [leviWeightedOrbitalIntegral, parabolicConstTerm, hdisc]
  congr 1; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [hhaar, hv, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Levi-Restricted Parabolic Splitting Formula**:
`J_M^L(γ, f₁ ⊗ f₂) = ∑_{B₁ ⊆ B} J_M^{L₁}(γ, f₁) J_M^{L₂}(γ, f₂)`. -/
theorem leviWeightedOrbitalIntegral_splitting
    [Finite S] [DecidableEq S] [Fintype X₁] [Fintype X₂] [Field K]
    (κ : S → K) (M₁ : OrbitalWeightMeasure S X₁ K) (M₂ : OrbitalWeightMeasure S X₂ K)
    (B : Finset S) (f₁ : X₁ → K) (f₂ : X₂ → K) :
    leviWeightedOrbitalIntegral κ (M₁.prod M₂) B (factorTest f₁ f₂) =
      ∑ B₁ ∈ B.powerset,
        leviWeightedOrbitalIntegral κ M₁ B₁ f₁ * leviWeightedOrbitalIntegral κ M₂ (B \ B₁) f₂ := by
  simp only [leviWeightedOrbitalIntegral, OrbitalWeightMeasure.prod, factorTest]
  rw [show (M₁.disc * M₂.disc) * ∑ p : X₁ × X₂, (M₁.haar p.1 * M₂.haar p.2) * (f₁ p.1 * f₂ p.2) *
      arthurLeviWeight κ ((M₁.weight p.1).mul (M₂.weight p.2)) B =
    ∑ p : X₁ × X₂, ∑ B₁ ∈ B.powerset,
      (M₁.disc * (M₁.haar p.1 * f₁ p.1 * arthurLeviWeight κ (M₁.weight p.1) B₁)) *
      (M₂.disc * (M₂.haar p.2 * f₂ p.2 * arthurLeviWeight κ (M₂.weight p.2) (B \ B₁))) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by
      rw [arthurLeviWeight_mul κ (M₁.weight p.1) (M₂.weight p.2) B, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_comm]
  refine Finset.sum_congr rfl fun B₁ _ => by
    rw [Fintype.sum_prod_type]
    simpa only [Finset.mul_sum] using (Finset.sum_mul_sum
      (s := (Finset.univ : Finset X₁)) (t := (Finset.univ : Finset X₂))
      (f := fun x₁ => M₁.disc * (M₁.haar x₁ * f₁ x₁ * arthurLeviWeight κ (M₁.weight x₁) B₁))
      (g := fun x₂ =>
        M₂.disc * (M₂.haar x₂ * f₂ x₂ * arthurLeviWeight κ (M₂.weight x₂) (B \ B₁)))).symm

/-- **Arthur's Parabolic Splitting Formula** (Arthur 1981, Prop. 9.1; Arthur 1988, §1):
`J_M(γ, f₁ ⊗ f₂) = ∑_{L₁, L₂} d_M^G(L₁, L₂) J_M^{L₁}(γ, f₁) J_M^{L₂}(γ, f₂)`. -/
theorem weightedOrbitalIntegral_splitting
    [Fintype S] [DecidableEq S] [Fintype X₁] [Fintype X₂] [Field K]
    (κ : S → K) (M₁ : OrbitalWeightMeasure S X₁ K) (M₂ : OrbitalWeightMeasure S X₂ K)
    (f₁ : X₁ → K) (f₂ : X₂ → K) :
    weightedOrbitalIntegral κ (M₁.prod M₂) (factorTest f₁ f₂) =
      ∑ B₁ : Finset S, ∑ B₂ : Finset S,
        arthurLeviDescentCoeff (K := K) B₁ B₂ *
          leviWeightedOrbitalIntegral κ M₁ B₁ f₁ * leviWeightedOrbitalIntegral κ M₂ B₂ f₂ := by
  have huniv_eq : weightedOrbitalIntegral κ (M₁.prod M₂) (factorTest f₁ f₂) =
      leviWeightedOrbitalIntegral κ (M₁.prod M₂) Finset.univ (factorTest f₁ f₂) := by
    simp only [leviWeightedOrbitalIntegral, weightedOrbitalIntegral, arthurLeviWeight_univ]
  rw [huniv_eq, leviWeightedOrbitalIntegral_splitting,
    show (Finset.univ : Finset S).powerset = Finset.univ from
      Finset.eq_univ_iff_forall.mpr fun B => Finset.mem_powerset.mpr (Finset.subset_univ B)]
  refine Finset.sum_congr rfl fun B₁ _ => ?_
  rw [Finset.sum_eq_single B₁ᶜ]
  · simp only [arthurLeviDescentCoeff, disjoint_and_union_eq_univ_iff, ↓reduceIte, one_mul,
      Finset.compl_eq_univ_sdiff]
  · intro _ _ hne
    simp only [arthurLeviDescentCoeff, disjoint_and_union_eq_univ_iff, hne, ↓reduceIte, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ B₁ᶜ) hmem

/-- Single-place cuspidal reduction: if `f₁` vanishes on all proper Levis `L₁ ⊂neq G`, only
`(L₁, L₂) = (G, M)` survives in the splitting formula. -/
theorem weightedOrbitalIntegral_oneCuspidal
    [Fintype S] [DecidableEq S] [Fintype X₁] [Fintype X₂] [Field K]
    (κ : S → K) (M₁ : OrbitalWeightMeasure S X₁ K) (M₂ : OrbitalWeightMeasure S X₂ K)
    (f₁ : X₁ → K) (f₂ : X₂ → K)
    (hcusp₁ : ∀ B₁ : Finset S, B₁ ≠ Finset.univ → leviWeightedOrbitalIntegral κ M₁ B₁ f₁ = 0) :
    weightedOrbitalIntegral κ (M₁.prod M₂) (factorTest f₁ f₂) =
      weightedOrbitalIntegral κ M₁ f₁ * leviWeightedOrbitalIntegral κ M₂ ∅ f₂ := by
  rw [weightedOrbitalIntegral_splitting, Finset.sum_eq_single Finset.univ]
  · rw [Finset.sum_eq_single ∅]
    · simp only [arthurLeviDescentCoeff, Finset.disjoint_empty_right, Finset.union_empty,
        and_self, ↓reduceIte, one_mul, leviWeightedOrbitalIntegral, weightedOrbitalIntegral,
        arthurLeviWeight_univ]
    · intro B₂ _ hB₂ne
      have hnot : B₂ ≠ (Finset.univ : Finset S)ᶜ := by rwa [Finset.compl_univ]
      simp only [arthurLeviDescentCoeff, disjoint_and_union_eq_univ_iff, hnot, ↓reduceIte, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ ∅) hmem
  · intro B₁ _ hB₁ne
    exact Finset.sum_eq_zero fun _ _ => by rw [hcusp₁ B₁ hB₁ne, mul_zero, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ Finset.univ) hmem

/-- **Three-Place Arthur Simple Collapse**: for `f₁ ⊗ f₂ ⊗ f₃` with two cuspidal / elliptic-
supported places and arbitrary remaining factor `f₃`, `J_M(γ, f₁ ⊗ f₂ ⊗ f₃) = 0` for every proper
Levi `M ⊂neq G`. -/
theorem weightedOrbitalIntegral_threePlace_collapse
    [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype X₁] [Fintype X₂] [Fintype X₃] [Field K]
    (κ : S → K) (F : ThreePlaceFactor S X₁ X₂ X₃ K)
    (hcusp₁ : ∀ B₁ : Finset S, B₁ ≠ Finset.univ → leviWeightedOrbitalIntegral κ F.M₁ B₁ F.f₁ = 0)
    (hcusp₂ : ∀ B₂ : Finset S, B₂ ≠ Finset.univ → leviWeightedOrbitalIntegral κ F.M₂ B₂ F.f₂ = 0) :
    weightedOrbitalIntegral κ F.totalMeasure F.totalTest = 0 := by
  rw [ThreePlaceFactor.totalMeasure, ThreePlaceFactor.totalTest, weightedOrbitalIntegral_splitting]
  refine Finset.sum_eq_zero fun B _ => Finset.sum_eq_zero fun _ _ => ?_
  have hBzero : leviWeightedOrbitalIntegral κ (F.M₁.prod F.M₂) B (factorTest F.f₁ F.f₂) = 0 := by
    rw [leviWeightedOrbitalIntegral_splitting]
    refine Finset.sum_eq_zero fun B₁ hB₁ => ?_
    by_cases hB₁univ : B₁ = Finset.univ
    · subst hB₁univ
      have hBuniv : B = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun x => Finset.mem_powerset.mp hB₁ (Finset.mem_univ x)
      subst hBuniv
      rw [Finset.sdiff_self, hcusp₂ ∅ (fun heq =>
        let ⟨α⟩ := ‹Nonempty S›; Finset.notMem_empty α (heq ▸ Finset.mem_univ α)), mul_zero]
    · rw [hcusp₁ B₁ hB₁univ, zero_mul]
  rw [hBzero, mul_zero, zero_mul]

/-- At `M = G` (`S` empty), a normalized 3-place weighted orbital integral factors into
`O₁(f₁) O₂(f₂) O₃(f₃)`. -/
theorem weightedOrbitalIntegral_threePlace_empty
    [Fintype S] [DecidableEq S] [IsEmpty S]
    [Fintype X₁] [Fintype X₂] [Fintype X₃] [Field K]
    (κ : S → K) (F : ThreePlaceFactor S X₁ X₂ X₃ K)
    (h1 : ∀ x₁, (F.M₁.weight x₁).coeff (fun _ => true) ∅ = 1)
    (h2 : ∀ x₂, (F.M₂.weight x₂).coeff (fun _ => true) ∅ = 1)
    (h3 : ∀ x₃, (F.M₃.weight x₃).coeff (fun _ => true) ∅ = 1) :
    weightedOrbitalIntegral κ F.totalMeasure F.totalTest = F.unweightedProd := by
  rw [weightedOrbitalIntegral_empty κ F.totalMeasure F.totalTest fun p => by
    simp only [ThreePlaceFactor.totalMeasure, OrbitalWeightMeasure.prod, GMFamily.mul,
      Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_empty, h1, h2, h3, mul_one]]
  simp only [ThreePlaceFactor.totalMeasure, ThreePlaceFactor.totalTest,
    ThreePlaceFactor.unweightedProd, unweightedOrbitalIntegral, OrbitalWeightMeasure.prod,
    factorTest, Fintype.sum_prod_type]
  have h12 : ∀ x₁ : X₁, ∀ x₂ : X₂,
      ∑ x₃ : X₃, F.M₁.haar x₁ * F.M₂.haar x₂ * F.M₃.haar x₃ * (F.f₁ x₁ * F.f₂ x₂ * F.f₃ x₃) =
        (F.M₁.haar x₁ * F.f₁ x₁) * (F.M₂.haar x₂ * F.f₂ x₂) *
          (∑ x₃ : X₃, F.M₃.haar x₃ * F.f₃ x₃) := fun x₁ x₂ => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [h12, ← Finset.sum_mul, ← Finset.mul_sum]; ring

end WeightedOrbitalIntegrals

/-! ### 3. Twisted `(G, M, θ)`-Families and Simple Twisted Geometric Collapse -/

section TwistedGMFamilies

variable {S : Type*} {X X₁ X₂ X₃ : Type*} {K : Type*}

/-- An involutive automorphism `θ` acting on a set of parabolic walls `S`, modeling the
base-change outer involution on simple roots of `GL_n(E)`. -/
@[ext]
structure WallInvolution (S : Type*) where
  /-- Underlying involutive map on parabolic walls. -/
  act : S → S
  /-- Involution property `θ(θ(α)) = α`. -/
  involutive : Function.Involutive act

/-- Orbit equivalence relation generated by a wall involution `θ`. -/
@[expose] def WallInvolution.setoid (θ : WallInvolution S) : Setoid S where
  r α β := α = β ∨ α = θ.act β
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun h1 => Or.inl h1.symm)
        (fun h2 => Or.inr (by rw [h2, θ.involutive]))
      trans := fun h1 h2 => by
        rcases h1 with rfl | rfl
        · exact h2
        · rcases h2 with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (θ.involutive _) }

/-- The space of `θ`-orbits on `S`, representing the restricted wall set of `i(𝔞_M^θ)^*`. -/
@[expose] def WallInvolution.Orbit (θ : WallInvolution S) : Type _ :=
  Quotient θ.setoid

/-- Canonical projection from walls to `θ`-orbits. -/
def WallInvolution.mkOrbit (θ : WallInvolution S) (α : S) : θ.Orbit :=
  Quotient.mk θ.setoid α

/-- `θ`-invariance of the orbit projection. -/
theorem WallInvolution.mkOrbit_act (θ : WallInvolution S) (α : S) :
    θ.mkOrbit (θ.act α) = θ.mkOrbit α :=
  Quotient.sound (Or.inr rfl)

/-- Equality of `θ`-orbits characterizes membership in the same `θ`-orbit. -/
theorem WallInvolution.mkOrbit_eq_iff (θ : WallInvolution S) (α β : S) :
    θ.mkOrbit α = θ.mkOrbit β ↔ α = β ∨ α = θ.act β :=
  Quotient.eq (r := θ.setoid)

/-- Decidable equality on `θ.Orbit` induced from `DecidableEq S`. -/
instance WallInvolution.instDecidableEqOrbit [DecidableEq S] (θ : WallInvolution S) :
    DecidableEq θ.Orbit :=
  @Quotient.decidableEq S θ.setoid
    (fun α β => inferInstanceAs (Decidable (α = β ∨ α = θ.act β)))

/-- Finiteness of `θ.Orbit` induced from `[Fintype S] [DecidableEq S]`. -/
instance WallInvolution.instFintypeOrbit [Fintype S] [DecidableEq S] (θ : WallInvolution S) :
    Fintype θ.Orbit :=
  @Quotient.fintype S _ θ.setoid
    (fun α β => inferInstanceAs (Decidable (α = β ∨ α = θ.act β)))

/-- Empty wall set implies empty orbit space (`M = G`). -/
theorem WallInvolution.isEmpty_orbit_of_isEmpty [IsEmpty S] (θ : WallInvolution S) :
    IsEmpty θ.Orbit :=
  ⟨fun o => Quotient.inductionOn o fun α => IsEmpty.elim ‹IsEmpty S› α⟩

/-- Nonempty wall set implies nonempty orbit space. -/
theorem WallInvolution.nonempty_orbit_of_nonempty [Nonempty S] (θ : WallInvolution S) :
    Nonempty θ.Orbit :=
  let ⟨α⟩ := ‹Nonempty S›; ⟨θ.mkOrbit α⟩

/-- A Levi wall subset `B ⊆ S` is `θ`-stable if `θ(B) = B`. -/
def WallInvolution.IsStableSubset (θ : WallInvolution S) (B : Finset S) : Prop :=
  ∀ α ∈ B, θ.act α ∈ B

/-- Bijection between `θ`-stable Levi wall subsets of `S` and arbitrary subsets of `θ.Orbit`. -/
def WallInvolution.stableSubsetsEquiv [Fintype S] [DecidableEq S] (θ : WallInvolution S) :
    {B : Finset S // θ.IsStableSubset B} ≃ Finset θ.Orbit where
  toFun B := B.1.image θ.mkOrbit
  invFun Bbar :=
    ⟨Finset.univ.filter (fun α => θ.mkOrbit α ∈ Bbar), fun α hα =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [θ.mkOrbit_act]; exact (Finset.mem_filter.mp hα).2⟩⟩
  left_inv B := by
    ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨β, hβ, heq⟩ => ((θ.mkOrbit_eq_iff β α).mp heq).elim (fun h => h ▸ hβ)
      (fun h => (show α = θ.act β by rw [h, θ.involutive]) ▸ B.2 β hβ),
      fun hα => ⟨α, hα, rfl⟩⟩
  right_inv Bbar := by
    ext o; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hα, rfl⟩; exact hα
    · intro ho
      rcases Quotient.mk_surjective (s := θ.setoid) o with ⟨α, hα⟩
      have hα' : θ.mkOrbit α = o := hα
      exact ⟨α, hα'.symm ▸ ho, hα'⟩

/-- Transversals of `Abar ⊆ θ.Orbit`: subsets `A ⊆ S` selecting one wall per orbit `o ∈ Abar`. -/
def WallInvolution.transversals [Fintype S] [DecidableEq S]
    (θ : WallInvolution S) (Abar : Finset θ.Orbit) : Finset (Finset S) :=
  Finset.univ.filter fun A : Finset S =>
    (∀ o ∈ Abar, (A.filter fun α => θ.mkOrbit α = o).card = 1) ∧
    (∀ α ∈ A, θ.mkOrbit α ∈ Abar)

/-- **Algebraic `θ`-Folding of `(G, M)`-Families**: restricting `λ ∈ 𝔞_M^*` to `(𝔞_M^θ)^*` maps
any `(G, M)`-family on `S` to a twisted `(G, M, θ)`-family on `θ.Orbit` via transversal sums. -/
def WallInvolution.foldGMFamily [Fintype S] [DecidableEq S] [CommSemiring K]
    (θ : WallInvolution S) (c : GMFamily S K) : GMFamily θ.Orbit K where
  coeff εbar Abar := ∑ A ∈ θ.transversals Abar, c.coeff (fun α => εbar (θ.mkOrbit α)) A
  wall_compat _ _ _ _ hagree ho₀ :=
    Finset.sum_congr rfl fun _ hA =>
      c.eval_eq_of_eqOn fun α hα =>
        hagree (θ.mkOrbit α) (fun heq => ho₀ (heq ▸ (Finset.mem_filter.mp hA).2.2 α hα))

/-- **Multiplicativity of `θ`-Folding**: folding is a `K`-algebra homomorphism from `(G, M)`-
families to twisted `(G, M, θ)`-families. -/
theorem WallInvolution.foldGMFamily_mul [Fintype S] [DecidableEq S] [CommSemiring K]
    (θ : WallInvolution S) (c d : GMFamily S K) :
    θ.foldGMFamily (c.mul d) = (θ.foldGMFamily c).mul (θ.foldGMFamily d) := by
  ext εbar Abar
  simp only [WallInvolution.foldGMFamily, GMFamily.mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', show
    (∑ Bbar ∈ Abar.powerset, ∑ C ∈ θ.transversals (Abar \ Bbar), ∑ B ∈ θ.transversals Bbar,
      c.coeff (fun α => εbar (θ.mkOrbit α)) B * d.coeff (fun α => εbar (θ.mkOrbit α)) C) =
    ∑ q ∈ (Abar.powerset.sigma fun Bbar =>
      (θ.transversals Bbar).product (θ.transversals (Abar \ Bbar))),
      c.coeff (fun α => εbar (θ.mkOrbit α)) q.2.1 * d.coeff (fun α => εbar (θ.mkOrbit α)) q.2.2 by
    rw [Finset.sum_sigma (s := Abar.powerset)]
    refine Finset.sum_congr rfl fun Bbar _ => by
      rw [Finset.sum_comm]
      exact (Finset.sum_product (s := θ.transversals Bbar) (t := θ.transversals (Abar \ Bbar))
        (f := fun p => c.coeff (fun α => εbar (θ.mkOrbit α)) p.1 *
          d.coeff (fun α => εbar (θ.mkOrbit α)) p.2)).symm]
  refine Finset.sum_bij (fun p _ => ⟨p.2.image θ.mkOrbit, (p.2, p.1 \ p.2)⟩) ?_ ?_ ?_ fun _ _ => rfl
  · intro p hp
    have hp1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2
    have hp2 : p.2 ⊆ p.1 := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).2
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr fun _ ho => by
        rcases Finset.mem_image.mp ho with ⟨α, hα, rfl⟩; exact hp1.2 α (hp2 hα),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ho => by
        rcases Finset.mem_image.mp ho with ⟨α, hαB, rfl⟩
        exact le_antisymm ((Finset.card_le_card (Finset.filter_subset_filter _ hp2)).trans
          (le_of_eq (hp1.1 (θ.mkOrbit α) (hp1.2 α (hp2 hαB)))))
          (Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hαB, rfl⟩⟩),
        fun _ hα => Finset.mem_image_of_mem _ hα⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun o ho => by
        rw [show (p.1 \ p.2).filter (fun α => θ.mkOrbit α = o) =
            p.1.filter (fun α => θ.mkOrbit α = o) by
          ext α; simp only [Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ =>
            ⟨⟨h1, fun hα2 => (Finset.mem_sdiff.mp ho).2 (Finset.mem_image.mpr ⟨α, hα2, h2⟩)⟩, h2⟩⟩]
        exact hp1.1 o (Finset.mem_sdiff.mp ho).1, fun α hα =>
        Finset.mem_sdiff.mpr ⟨hp1.2 α (Finset.mem_sdiff.mp hα).1, fun hmem => by
          rcases Finset.mem_image.mp hmem with ⟨β, hβ2, hβo⟩
          exact (Finset.mem_sdiff.mp hα).2 ((Finset.card_le_one.mp
            (le_of_eq (hp1.1 (θ.mkOrbit α) (hp1.2 α (Finset.mem_sdiff.mp hα).1)))
            β (Finset.mem_filter.mpr ⟨hp2 hβ2, hβo⟩)
            α (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hα).1, rfl⟩)) ▸ hβ2)⟩⟩⟩⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hpair : (p₁.2, p₁.1 \ p₁.2) = (p₂.2, p₂.1 \ p₂.2) := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have h2 : p₁.2 = p₂.2 := congrArg Prod.fst hpair
    have h1 : p₁.1 = p₂.1 := by
      rw [← Finset.sdiff_union_of_subset (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₁).2),
        ← Finset.sdiff_union_of_subset (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₂).2),
        show p₁.1 \ p₁.2 = p₂.1 \ p₂.2 from congrArg Prod.snd hpair, h2]
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro q hq
    have hBbar : q.1 ⊆ Abar := Finset.mem_powerset.mp (Finset.mem_sigma.mp hq).1
    have hB := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hq).2).1).2
    have hC := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hq).2).2).2
    have hdisj : Disjoint q.2.1 q.2.2 := Finset.disjoint_left.mpr fun α h1 h2 =>
      (Finset.mem_sdiff.mp (hC.2 α h2)).2 (hB.2 α h1)
    refine ⟨⟨q.2.1 ∪ q.2.2, q.2.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun o ho => by
        rw [Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
        by_cases hoB : o ∈ q.1
        · have hC0 : (q.2.2.filter fun α => θ.mkOrbit α = o) = ∅ :=
            Finset.eq_empty_of_forall_notMem fun α hα =>
              (Finset.mem_sdiff.mp (hC.2 α (Finset.mem_filter.mp hα).1)).2
                ((Finset.mem_filter.mp hα).2 ▸ hoB)
          rw [hC0, Finset.card_empty, add_zero, hB.1 o hoB]
        · have hB0 : (q.2.1.filter fun α => θ.mkOrbit α = o) = ∅ :=
            Finset.eq_empty_of_forall_notMem fun α hα =>
              hoB ((Finset.mem_filter.mp hα).2 ▸ hB.2 α (Finset.mem_filter.mp hα).1)
          rw [hB0, Finset.card_empty, zero_add, hC.1 o (Finset.mem_sdiff.mpr ⟨ho, hoB⟩)],
      fun α hα => (Finset.mem_union.mp hα).elim (fun h1 => hBbar (hB.2 α h1))
        (fun h2 => (Finset.mem_sdiff.mp (hC.2 α h2)).1)⟩,
      Finset.mem_powerset.mpr Finset.subset_union_left⟩, Sigma.ext (by
        ext o; simp only [Finset.mem_image]
        refine ⟨fun ⟨α, hα, h⟩ => h ▸ hB.2 α hα, fun ho => ?_⟩
        rcases Finset.card_pos.mp (by rw [hB.1 o ho]; exact Nat.zero_lt_one) with ⟨α, hα⟩
        exact ⟨α, (Finset.mem_filter.mp hα).1, (Finset.mem_filter.mp hα).2⟩)
      (heq_of_eq (by simp only [Finset.union_sdiff_cancel_left hdisj]))⟩

/-- Twisted weighted orbital integral `J_M^θ(δ, φ)` attached to a `θ`-involution on walls `S`. -/
def twistedWeightedOrbitalIntegral [Fintype S] [DecidableEq S] [Fintype X] [Field K]
    (θ : WallInvolution S) (κθ : θ.Orbit → K)
    (M : OrbitalWeightMeasure θ.Orbit X K) (φ : X → K) : K :=
  weightedOrbitalIntegral κθ M φ

/-- Twisted Levi-restricted weighted orbital integral `J_M^{L, θ}(δ, φ)`. -/
def twistedLeviWeightedOrbitalIntegral [DecidableEq S] [Fintype X] [Field K]
    (θ : WallInvolution S) (κθ : θ.Orbit → K)
    (M : OrbitalWeightMeasure θ.Orbit X K) (Bbar : Finset θ.Orbit) (φ : X → K) : K :=
  leviWeightedOrbitalIntegral κθ M Bbar φ

/-- Collapse of twisted weighted orbital integrals when `M = G` (`S` empty). -/
theorem twistedWeightedOrbitalIntegral_empty
    [Fintype S] [DecidableEq S] [IsEmpty S] [Fintype X] [Field K]
    (θ : WallInvolution S) (κθ : θ.Orbit → K)
    (M : OrbitalWeightMeasure θ.Orbit X K) (φ : X → K)
    (hunit : ∀ x : X, (M.weight x).coeff (fun _ => true) ∅ = 1) :
    twistedWeightedOrbitalIntegral θ κθ M φ = unweightedOrbitalIntegral M.haar M.disc φ := by
  let _ : IsEmpty θ.Orbit := θ.isEmpty_orbit_of_isEmpty
  exact weightedOrbitalIntegral_empty κθ M φ hunit

/-- **Twisted Parabolic Splitting Formula** (Arthur--Clozel 1989, Ch. 1--2; Labesse 2011, Ch. 3).
-/
theorem twistedWeightedOrbitalIntegral_splitting
    [Fintype S] [DecidableEq S] [Fintype X₁] [Fintype X₂] [Field K]
    (θ : WallInvolution S) (κθ : θ.Orbit → K)
    (M₁ : OrbitalWeightMeasure θ.Orbit X₁ K) (M₂ : OrbitalWeightMeasure θ.Orbit X₂ K)
    (φ₁ : X₁ → K) (φ₂ : X₂ → K) :
    twistedWeightedOrbitalIntegral θ κθ (M₁.prod M₂) (factorTest φ₁ φ₂) =
      ∑ B₁ : Finset θ.Orbit, ∑ B₂ : Finset θ.Orbit,
        arthurLeviDescentCoeff (K := K) B₁ B₂ *
          twistedLeviWeightedOrbitalIntegral θ κθ M₁ B₁ φ₁ *
          twistedLeviWeightedOrbitalIntegral θ κθ M₂ B₂ φ₂ :=
  weightedOrbitalIntegral_splitting κθ M₁ M₂ φ₁ φ₂

/-- **Arthur--Labesse Simple Twisted Geometric Collapse** (Labesse 2011, Prop. 4.2.1): if `F` has
one `θ`-cuspidal place and one pseudo-coefficient / regular-elliptic-supported place, then
`J_M^θ(δ, φ) = 0` for every proper `θ`-stable Levi `M ⊂neq G` (`Nonempty S`). -/
theorem twistedWeightedOrbitalIntegral_simple_proper_vanish
    [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype X₁] [Fintype X₂] [Fintype X₃] [Field K]
    (θ : WallInvolution S) (κθ : θ.Orbit → K)
    (F : ThreePlaceFactor θ.Orbit X₁ X₂ X₃ K)
    (hcusp₁ : ∀ B₁ : Finset θ.Orbit, B₁ ≠ Finset.univ →
      twistedLeviWeightedOrbitalIntegral θ κθ F.M₁ B₁ F.f₁ = 0)
    (hcusp₂ : ∀ B₂ : Finset θ.Orbit, B₂ ≠ Finset.univ →
      twistedLeviWeightedOrbitalIntegral θ κθ F.M₂ B₂ F.f₂ = 0) :
    twistedWeightedOrbitalIntegral θ κθ F.totalMeasure F.totalTest = 0 := by
  let _ : Nonempty θ.Orbit := θ.nonempty_orbit_of_nonempty
  exact weightedOrbitalIntegral_threePlace_collapse κθ F hcusp₁ hcusp₂

/-- At `M = G` (`S` empty), a normalized simple twisted 3-place weighted orbital integral factors
into `O₁^θ(φ₁) O₂^θ(φ₂) O₃^θ(φ₃)`. -/
theorem twistedWeightedOrbitalIntegral_simple_top
    [Fintype S] [DecidableEq S] [IsEmpty S]
    [Fintype X₁] [Fintype X₂] [Fintype X₃] [Field K]
    (θ : WallInvolution S) (κθ : θ.Orbit → K) (F : ThreePlaceFactor θ.Orbit X₁ X₂ X₃ K)
    (h1 : ∀ x₁, (F.M₁.weight x₁).coeff (fun _ => true) ∅ = 1)
    (h2 : ∀ x₂, (F.M₂.weight x₂).coeff (fun _ => true) ∅ = 1)
    (h3 : ∀ x₃, (F.M₃.weight x₃).coeff (fun _ => true) ∅ = 1) :
    twistedWeightedOrbitalIntegral θ κθ F.totalMeasure F.totalTest = F.unweightedProd := by
  let _ : IsEmpty θ.Orbit := θ.isEmpty_orbit_of_isEmpty
  exact weightedOrbitalIntegral_threePlace_empty κθ F h1 h2 h3

end TwistedGMFamilies

/-! ### 4. Coarse and Fine Geometric Expansion of Invariant and Twisted Trace Formulas -/

section CoarseFineExpansion

variable {L O : Type*} {Γ Γ' : L → Type*} {K : Type*}

/-- Arthur's Weyl symmetry factor `|W_0^M| / |W_0^G|`. -/
def weylSymmetryFactor [Field K] (w : L → ℕ) (topL M : L) : K :=
  (w M : K) / (w topL : K)

/-- Coarse geometric contribution `J_o(f)` attached to a single semisimple class `o ∈ O`. -/
def coarseClassTerm [Fintype L] [∀ M, Fintype (Γ M)] [DecidableEq O] [Field K]
    (topL : L) (weylOrder : L → ℕ) (coarseOf : ∀ M : L, Γ M → O)
    (arthurCoeff orbital : ∀ M : L, Γ M → K) (o : O) : K :=
  ∑ M : L, weylSymmetryFactor (K := K) weylOrder topL M *
    ∑ γ : Γ M, if coarseOf M γ = o then arthurCoeff M γ * orbital M γ else 0

/-- Coarse geometric expansion `J_geom^{coarse}(f) = ∑_{o ∈ O} J_o(f)`. -/
def coarseGeometricSide [Fintype L] [∀ M, Fintype (Γ M)] [Fintype O] [DecidableEq O] [Field K]
    (topL : L) (weylOrder : L → ℕ) (coarseOf : ∀ M : L, Γ M → O)
    (arthurCoeff orbital : ∀ M : L, Γ M → K) : K :=
  ∑ o : O, coarseClassTerm topL weylOrder coarseOf arthurCoeff orbital o

/-- Fine Arthur geometric expansion
`J_geom^{fine}(S, f) = ∑_M (|W_0^M|/|W_0^G|) ∑_γ a^M(S, γ) J_M(γ, f)`. -/
def fineGeometricSide [Fintype L] [∀ M, Fintype (Γ M)] [Field K]
    (topL : L) (weylOrder : L → ℕ) (arthurCoeff orbital : ∀ M : L, Γ M → K) : K :=
  ∑ M : L, weylSymmetryFactor (K := K) weylOrder topL M *
    ∑ γ : Γ M, arthurCoeff M γ * orbital M γ

/-- **Coarse-to-Fine Geometric Expansion Identity** (Arthur 1981; Arthur 1988, §1--2):
`J_geom^{coarse}(f) = J_geom^{fine}(S, f)` for both invariant and twisted trace formulas. -/
theorem coarseGeometricSide_eq_fineGeometricSide
    [Fintype L] [∀ M, Fintype (Γ M)] [Fintype O] [DecidableEq O] [Field K]
    (topL : L) (weylOrder : L → ℕ) (coarseOf : ∀ M : L, Γ M → O)
    (arthurCoeff orbital : ∀ M : L, Γ M → K) :
    coarseGeometricSide topL weylOrder coarseOf arthurCoeff orbital =
      fineGeometricSide topL weylOrder arthurCoeff orbital := by
  simp only [coarseGeometricSide, coarseClassTerm, fineGeometricSide]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  exact congrArg _ (Finset.sum_congr rfl fun γ _ => by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte])

/-- Finite `K`-linearity of the fine geometric expansion in the orbital integrals. -/
theorem fineGeometricSide_linearComb {ι : Type*} (I : Finset ι)
    [Fintype L] [∀ M, Fintype (Γ M)] [Field K]
    (topL : L) (weylOrder : L → ℕ) (arthurCoeff : ∀ M : L, Γ M → K)
    (c : ι → K) (J : ι → ∀ M : L, Γ M → K) :
    fineGeometricSide topL weylOrder arthurCoeff (fun M γ => ∑ i ∈ I, c i * J i M γ) =
      ∑ i ∈ I, c i * fineGeometricSide topL weylOrder arthurCoeff (J i) := by
  simp only [fineGeometricSide]
  have hrhs : ∑ i ∈ I, c i * ∑ M : L, weylSymmetryFactor (K := K) weylOrder topL M *
        ∑ γ : Γ M, arthurCoeff M γ * J i M γ =
      ∑ M : L, ∑ i ∈ I, c i * (weylSymmetryFactor (K := K) weylOrder topL M *
        ∑ γ : Γ M, arthurCoeff M γ * J i M γ) := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hrhs]
  refine Finset.sum_congr rfl fun M _ => ?_
  have h1 : ∀ γ : Γ M, weylSymmetryFactor (K := K) weylOrder topL M *
      (arthurCoeff M γ * ∑ i ∈ I, c i * J i M γ) =
      ∑ i ∈ I, c i * (weylSymmetryFactor (K := K) weylOrder topL M *
        (arthurCoeff M γ * J i M γ)) := fun γ => by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.mul_sum]
  simp only [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum, Finset.mul_sum]

/-- **Ramified-Set Enlargement Invariance (Spherical Extension)**: enlarging `S` to `S' = S ⊔ T`
by an unramified spherical factor with unit orbital integral preserves `J_geom^{fine}`. -/
theorem fineGeometricSide_enlarge_spherical
    [Fintype L] [∀ M, Fintype (Γ M)] [∀ M, Fintype (Γ' M)] [Field K]
    (topL : L) (weylOrder : L → ℕ)
    (arthurCoeff orbital : ∀ M : L, Γ M → K)
    (arthurCoeff' orbital' : ∀ M : L, Γ' M → K)
    (ι : ∀ M : L, Γ M ↪ Γ' M)
    (hcoeff_in : ∀ M γ, arthurCoeff' M (ι M γ) = arthurCoeff M γ)
    (hcoeff_out : ∀ M γ', (∀ γ, ι M γ ≠ γ') → arthurCoeff' M γ' = 0)
    (horb : ∀ M γ, orbital' M (ι M γ) = orbital M γ) :
    fineGeometricSide topL weylOrder arthurCoeff' orbital' =
      fineGeometricSide topL weylOrder arthurCoeff orbital := by
  classical
  simp only [fineGeometricSide]
  refine Finset.sum_congr rfl fun M _ => congrArg _ ?_
  have hsub :
      ∑ γ' : Γ' M, arthurCoeff' M γ' * orbital' M γ' =
        ∑ γ' ∈ Finset.univ.map (ι M), arthurCoeff' M γ' * orbital' M γ' := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun γ' _ hnot => ?_).symm
    rw [hcoeff_out M γ' fun γ h => hnot (Finset.mem_map.mpr ⟨γ, Finset.mem_univ γ, h⟩), zero_mul]
  rw [hsub, Finset.sum_map]
  exact Finset.sum_congr rfl fun γ _ => by rw [hcoeff_in M γ, horb M γ]

/-- **General Levi-Descent Ramified-Set Enlargement Invariance** (Arthur 1988, §2): refining
`a^M(S, γ)` to `a^{L'}(S', γ')` via a Weyl-weighted Levi transition kernel `ker` preserves
`J_geom^{fine}`. -/
theorem fineGeometricSide_enlarge_descent
    [Fintype L] [∀ M, Fintype (Γ M)] [∀ M, Fintype (Γ' M)] [Field K]
    (topL : L) (weylOrder : L → ℕ)
    (arthurCoeff orbital : ∀ M : L, Γ M → K)
    (arthurCoeff' orbital' : ∀ M : L, Γ' M → K)
    (ker : ∀ M L' : L, Γ M → Γ' L' → K)
    (hweyl_nz : ∀ M : L, (weylOrder M : K) ≠ 0)
    (horb_split : ∀ M γ, orbital M γ = ∑ L' : L, ∑ γ' : Γ' L',
      ((weylOrder L' : K) / (weylOrder M : K)) * ker M L' γ γ' * orbital' L' γ')
    (hcoeff_ref : ∀ L' γ', arthurCoeff' L' γ' =
      ∑ M : L, ∑ γ : Γ M, arthurCoeff M γ * ker M L' γ γ') :
    fineGeometricSide topL weylOrder arthurCoeff orbital =
      fineGeometricSide topL weylOrder arthurCoeff' orbital' := by
  simp only [fineGeometricSide, weylSymmetryFactor]
  have hlhs : ∑ M : L, ((weylOrder M : K) / (weylOrder topL : K)) *
        ∑ γ : Γ M, arthurCoeff M γ * orbital M γ =
      ∑ M : L, ∑ L' : L, ∑ γ : Γ M, ∑ γ' : Γ' L', ((weylOrder L' : K) /
        (weylOrder topL : K)) * (arthurCoeff M γ * ker M L' γ γ' * orbital' L' γ') := by
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [Finset.mul_sum]
    have h1 : ∀ γ : Γ M, ((weylOrder M : K) / (weylOrder topL : K)) *
          (arthurCoeff M γ * orbital M γ) = ∑ L' : L, ∑ γ' : Γ' L', ((weylOrder L' : K) /
          (weylOrder topL : K)) * (arthurCoeff M γ * ker M L' γ γ' * orbital' L' γ') :=
      fun γ => by
        rw [horb_split M γ, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun L' _ => by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ' _ => ?_
          have hc : ((weylOrder M : K) / (weylOrder topL : K)) *
              ((weylOrder L' : K) / (weylOrder M : K)) =
              (weylOrder L' : K) / (weylOrder topL : K) := by
            rw [div_mul_div_comm, _root_.mul_comm (weylOrder M : K),
              mul_div_mul_right _ _ (hweyl_nz M)]
          rw [← hc]; ring
    simp only [h1]; rw [Finset.sum_comm]
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun L' _ => ?_
  have hr : ∀ M : L, ∑ γ : Γ M, ∑ γ' : Γ' L', ((weylOrder L' : K) / (weylOrder topL : K)) *
        (arthurCoeff M γ * ker M L' γ γ' * orbital' L' γ') =
      ∑ γ' : Γ' L', ((weylOrder L' : K) / (weylOrder topL : K)) *
        ((∑ γ : Γ M, arthurCoeff M γ * ker M L' γ γ') * orbital' L' γ') := fun M => by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp only [hr]; rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun γ' _ => by
    rw [hcoeff_ref L' γ', ← Finset.mul_sum, ← Finset.sum_mul]

/-- **Reduction to Elliptic Semisimple Orbital Sums**: when all proper Levi weighted orbital
integrals vanish (`M ≠ G`), `J_geom^{fine}` collapses to the `M = G` sum. -/
theorem fineGeometricSide_eq_top_of_proper_vanish
    [Fintype L] [∀ M, Fintype (Γ M)] [Field K]
    (topL : L) (weylOrder : L → ℕ) (arthurCoeff orbital : ∀ M : L, Γ M → K)
    (hG : (weylOrder topL : K) ≠ 0)
    (hproper : ∀ M : L, M ≠ topL → ∀ γ : Γ M, orbital M γ = 0) :
    fineGeometricSide topL weylOrder arthurCoeff orbital =
      ∑ γ : Γ topL, arthurCoeff topL γ * orbital topL γ := by
  simp only [fineGeometricSide]
  rw [Finset.sum_eq_single topL]
  · simp only [weylSymmetryFactor, div_self hG, one_mul]
  · intro M _ hne
    rw [Finset.sum_eq_zero fun γ _ => by rw [hproper M hne γ, mul_zero], mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ topL) hmem

/-- **Simple Twisted Fine Geometric Collapse** (Arthur--Clozel 1989; Labesse 2011, Ch. 4):
any twisted fine geometric expansion on a simple 3-place test function (`θ`-cuspidal at place 1,
`θ`-regular-elliptic-supported at place 2) collapses to the `θ`-regular elliptic sum at `M = G`. -/
theorem twistedFineGeometric_eq_regElliptic_of_simple
    [Fintype L] [∀ M, Fintype (Γ M)] [Field K]
    {W : L → Type*} [∀ M, Fintype (W M)] [∀ M, DecidableEq (W M)]
    {X₁ X₂ X₃ : ∀ M, Γ M → Type*}
    [∀ M δ, Fintype (X₁ M δ)] [∀ M δ, Fintype (X₂ M δ)] [∀ M δ, Fintype (X₃ M δ)]
    (topL : L) (weylOrder : L → ℕ) (arthurCoeff orbital : ∀ M : L, Γ M → K)
    (hG : (weylOrder topL : K) ≠ 0)
    (θ : ∀ M : L, WallInvolution (W M)) (κθ : ∀ M : L, (θ M).Orbit → K)
    (F : ∀ M δ, ThreePlaceFactor (θ M).Orbit (X₁ M δ) (X₂ M δ) (X₃ M δ) K)
    (hOrb : ∀ M δ, orbital M δ =
      twistedWeightedOrbitalIntegral (θ M) (κθ M) (F M δ).totalMeasure (F M δ).totalTest)
    (hEmptyTop : IsEmpty (W topL)) (hNonemptyProper : ∀ M, M ≠ topL → Nonempty (W M))
    (hcusp₁ : ∀ M, M ≠ topL → ∀ δ B₁, B₁ ≠ Finset.univ →
      twistedLeviWeightedOrbitalIntegral (θ M) (κθ M) (F M δ).M₁ B₁ (F M δ).f₁ = 0)
    (hcusp₂ : ∀ M, M ≠ topL → ∀ δ B₂, B₂ ≠ Finset.univ →
      twistedLeviWeightedOrbitalIntegral (θ M) (κθ M) (F M δ).M₂ B₂ (F M δ).f₂ = 0)
    (hu₁ : ∀ δ x₁, ((F topL δ).M₁.weight x₁).coeff (fun _ => true) ∅ = 1)
    (hu₂ : ∀ δ x₂, ((F topL δ).M₂.weight x₂).coeff (fun _ => true) ∅ = 1)
    (hu₃ : ∀ δ x₃, ((F topL δ).M₃.weight x₃).coeff (fun _ => true) ∅ = 1)
    (regEll : Finset (Γ topL))
    (hreg : ∀ δ, δ ∉ regEll →
      unweightedOrbitalIntegral (F topL δ).M₂.haar (F topL δ).M₂.disc (F topL δ).f₂ = 0) :
    fineGeometricSide topL weylOrder arthurCoeff orbital =
      ∑ δ ∈ regEll, arthurCoeff topL δ * (F topL δ).unweightedProd := by
  rw [fineGeometricSide_eq_top_of_proper_vanish topL weylOrder arthurCoeff orbital hG
    fun M hne δ => by
      let _ : Nonempty (W M) := hNonemptyProper M hne
      rw [hOrb M δ]
      exact twistedWeightedOrbitalIntegral_simple_proper_vanish (θ M) (κθ M) (F M δ)
        (hcusp₁ M hne δ) (hcusp₂ M hne δ)]
  rw [← Finset.sum_subset (Finset.subset_univ regEll) fun δ _ hnot => by
    rw [hOrb topL δ, twistedWeightedOrbitalIntegral_simple_top (θ topL)
      (κθ topL) (F topL δ) (hu₁ δ) (hu₂ δ) (hu₃ δ),
      ThreePlaceFactor.unweightedProd, hreg δ hnot, mul_zero, zero_mul, mul_zero]]
  exact Finset.sum_congr rfl fun δ _ => by
    rw [hOrb topL δ, twistedWeightedOrbitalIntegral_simple_top (θ topL) (κθ topL)
      (F topL δ) (hu₁ δ) (hu₂ δ) (hu₃ δ)]

end CoarseFineExpansion

/-! ### 5. Definite Unitary Geometric Simplification and Elliptic Transfer Bridge -/

section DefiniteUnitaryBridge

variable {K : Type*}

/-- **Anisotropic / Definite Unitary Geometric Simplification** (Labesse 2011, Ch. 4): on an
anisotropic definite unitary group `U(V)`, there are no proper rational Levi subgroups (`L = Unit`,
empty wall set `PEmpty`), so Arthur's fine geometric expansion collapses unconditionally to
`∑_γ vol(H_γ) O_γ(f)`. -/
theorem anisotropic_fineGeometric_eq_orbitalSum
    {ΓH : Unit → Type*} [Fintype (ΓH ())] [Field K] {XH : ΓH () → Type*} [∀ γ, Fintype (XH γ)]
    (weylOrder : Unit → ℕ) (arthurCoeff orbital : ∀ u : Unit, ΓH u → K)
    (hW : (weylOrder () : K) ≠ 0) (κU : PEmpty → K)
    (MU : ∀ γ : ΓH (), OrbitalWeightMeasure PEmpty (XH γ) K) (f : ∀ γ : ΓH (), XH γ → K)
    (hOrb : ∀ γ, orbital () γ = weightedOrbitalIntegral κU (MU γ) (f γ))
    (hunit : ∀ γ x, ((MU γ).weight x).coeff (fun _ => true) ∅ = 1) :
    fineGeometricSide () weylOrder arthurCoeff orbital =
      ∑ γ : ΓH (), arthurCoeff () γ * unweightedOrbitalIntegral (MU γ).haar (MU γ).disc (f γ) := by
  simp only [fineGeometricSide, Fintype.sum_unique, PUnit.default_eq_unit, weylSymmetryFactor]
  rw [div_self hW, one_mul]
  exact Finset.sum_congr rfl fun γ _ => by
    rw [hOrb γ, weightedOrbitalIntegral_empty κU (MU γ) (f γ) (hunit γ)]

/-- Stable orbital integral `SO_s(f) = ∑_{stClass(γ) = s} O_γ(f)` obtained by summing rational
orbital integrals over a stable conjugacy class `s` of a definite unitary group. -/
def anisotropicStableOrbital {ΓH Γst : Type*} [Fintype ΓH] [DecidableEq Γst] [AddCommMonoid K]
    (stClass : ΓH → Γst) (orb : ΓH → K) (s : Γst) : K :=
  ∑ γ : ΓH, if stClass γ = s then orb γ else 0

/-- Grouping rational conjugacy classes into stable conjugacy classes (Kottwitz 1986; Labesse
2011, Ch. 4): when centralizer volumes depend only on the stable class,
`∑_γ vol(H_γ) O_γ(f) = ∑_s vol_st(s) SO_s(f)`. -/
theorem anisotropicGeometric_eq_stableSum
    {ΓH Γst : Type*} [Fintype ΓH] [Fintype Γst] [DecidableEq Γst] [CommSemiring K]
    (stClass : ΓH → Γst) (volH : ΓH → K) (volSt : Γst → K) (orb : ΓH → K)
    (hvol : ∀ γ, volH γ = volSt (stClass γ)) :
    ∑ γ : ΓH, volH γ * orb γ = ∑ s : Γst, volSt s * anisotropicStableOrbital stClass orb s := by
  simp only [anisotropicStableOrbital, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hite : ∀ s : Γst, volSt s * (if stClass γ = s then orb γ else 0) =
      if stClass γ = s then volSt s * orb γ else 0 := fun s => by
    by_cases h : stClass γ = s <;> simp only [h, ↓reduceIte, mul_zero]
  simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hvol γ]

/-- **Kottwitz--Labesse Global Transfer Factor Product Formula**: if local twisted orbital
integrals across a finite place set `V` match local stable orbital integrals up to transfer
factors `Δ_v(s)` satisfying `∏_{v ∈ V} Δ_v(s) = 1`, then the global orbital products coincide. -/
theorem globalTransferProduct_eq_one_match
    {V ΓH Γst : Type*} [Fintype V] [Fintype ΓH] [DecidableEq Γst] [CommRing K]
    {XH : V → ΓH → Type*} [∀ v γ, Fintype (XH v γ)] (stClass : ΓH → Γst)
    (haar : ∀ v γ, XH v γ → K) (disc : V → ΓH → K) (f : ∀ v γ, XH v γ → K)
    (O_θ_loc Δ : V → Γst → K)
    (hloc : ∀ v s, O_θ_loc v s = Δ v s * anisotropicStableOrbital stClass
      (fun γ => unweightedOrbitalIntegral (haar v γ) (disc v γ) (f v γ)) s)
    (hprod : ∀ s, ∏ v : V, Δ v s = 1) (s : Γst) :
    ∏ v : V, O_θ_loc v s = ∏ v : V, anisotropicStableOrbital stClass
      (fun γ => unweightedOrbitalIntegral (haar v γ) (disc v γ) (f v γ)) s := by
  rw [Finset.prod_congr rfl fun v _ => hloc v s, Finset.prod_mul_distrib, hprod s, one_mul]

/-- **Exact Definite Unitary vs. Twisted `GL_n` Geometric Comparison**: under an injective
base-change norm correspondence `normMap : Γ_st ↪ Γ_G`, vanishing of non-norm twisted orbital
integrals, norm-class matching `O_{𝒩(s)}^θ(φ) = SO_s(f)`, and matching stabilizer volumes, the
definite unitary geometric sum equals the twisted elliptic geometric sum identically. -/
theorem definiteUnitary_eq_twistedGeometric
    {ΓH Γst ΓG : Type*} [Fintype ΓH] [Finite Γst] [DecidableEq Γst] [Fintype ΓG] [CommRing K]
    (stClass : ΓH → Γst) (normMap : Γst → ΓG) (hinj : Function.Injective normMap)
    (volH : ΓH → K) (volSt : Γst → K) (aG : ΓG → K) (orbH : ΓH → K) (orbG : ΓG → K)
    (hvol : ∀ γ, volH γ = volSt (stClass γ))
    (hvol_match : ∀ s, aG (normMap s) = volSt s)
    (horb_match : ∀ s, orbG (normMap s) = anisotropicStableOrbital stClass orbH s)
    (hnon_norm : ∀ δ : ΓG, (∀ s : Γst, normMap s ≠ δ) → orbG δ = 0) :
    ∑ γ : ΓH, volH γ * orbH γ = ∑ δ : ΓG, aG δ * orbG δ := by
  classical
  let _ := Fintype.ofFinite Γst
  rw [anisotropicGeometric_eq_stableSum stClass volH volSt orbH hvol]
  have hsub : ∑ δ : ΓG, aG δ * orbG δ = ∑ δ ∈ Finset.univ.image normMap, aG δ * orbG δ :=
    (Finset.sum_subset (Finset.subset_univ _) fun δ _ hnot => by
      rw [hnon_norm δ fun s hs => hnot (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩),
        mul_zero]).symm
  rw [hsub, Finset.sum_image fun _ _ _ _ h => hinj h]
  exact Finset.sum_congr rfl fun s _ => by rw [hvol_match s, horb_match s]

/-- **End-to-End Definite Unitary / Twisted `GL_n` Trace Formula Bridge** (Labesse 2011, Ch. 4--5;
Clozel--Harris--Labesse 2011): starting from Arthur's full fine geometric expansion on an
anisotropic definite unitary group `U(V)` and on `(GL_n(E), θ)` with matching 3-place simple test
functions (`Δ₁ Δ₂ Δ₃ = 1`, vanishing on non-norm classes, injective norm correspondence), we deduce
the exact identity `J_geom^{U(V)}(f) = J_geom^{GL_n, θ}(φ)`. -/
theorem definiteUnitary_twistedGeometric_bridge
    {ΓU : Unit → Type*} [Fintype (ΓU ())] {Γst : Type*} [Finite Γst] [DecidableEq Γst]
    {LG : Type*} [Fintype LG] {ΓG : LG → Type*} [∀ M, Fintype (ΓG M)] [Field K]
    {WG : LG → Type*} [∀ M, Fintype (WG M)] [∀ M, DecidableEq (WG M)]
    {XU₁ XU₂ XU₃ : ΓU () → Type*} [∀ γ, Fintype (XU₁ γ)] [∀ γ, Fintype (XU₂ γ)]
    [∀ γ, Fintype (XU₃ γ)] {XG₁ XG₂ XG₃ : ∀ M, ΓG M → Type*} [∀ M δ, Fintype (XG₁ M δ)]
    [∀ M δ, Fintype (XG₂ M δ)] [∀ M δ, Fintype (XG₃ M δ)]
    (weylU : Unit → ℕ) (arthurU orbU : ∀ u : Unit, ΓU u → K) (topG : LG) (weylG : LG → ℕ)
    (arthurG orbG : ∀ M : LG, ΓG M → K) (hWU : (weylU () : K) ≠ 0) (hWG : (weylG topG : K) ≠ 0)
    (κU : PEmpty → K) (FU : ∀ γ : ΓU (), ThreePlaceFactor PEmpty (XU₁ γ) (XU₂ γ) (XU₃ γ) K)
    (hOrbU : ∀ γ, orbU () γ = weightedOrbitalIntegral κU (FU γ).totalMeasure (FU γ).totalTest)
    (huU₁ : ∀ γ x, ((FU γ).M₁.weight x).coeff (fun _ => true) ∅ = 1)
    (huU₂ : ∀ γ x, ((FU γ).M₂.weight x).coeff (fun _ => true) ∅ = 1)
    (huU₃ : ∀ γ x, ((FU γ).M₃.weight x).coeff (fun _ => true) ∅ = 1)
    (θ : ∀ M : LG, WallInvolution (WG M)) (κθ : ∀ M : LG, (θ M).Orbit → K)
    (FG : ∀ M δ, ThreePlaceFactor (θ M).Orbit (XG₁ M δ) (XG₂ M δ) (XG₃ M δ) K)
    (hOrbG : ∀ M δ, orbG M δ =
      twistedWeightedOrbitalIntegral (θ M) (κθ M) (FG M δ).totalMeasure (FG M δ).totalTest)
    (hEmptyTop : IsEmpty (WG topG)) (hNonemptyProper : ∀ M, M ≠ topG → Nonempty (WG M))
    (hcusp₁ : ∀ M, M ≠ topG → ∀ δ B₁, B₁ ≠ Finset.univ →
      twistedLeviWeightedOrbitalIntegral (θ M) (κθ M) (FG M δ).M₁ B₁ (FG M δ).f₁ = 0)
    (hcusp₂ : ∀ M, M ≠ topG → ∀ δ B₂, B₂ ≠ Finset.univ →
      twistedLeviWeightedOrbitalIntegral (θ M) (κθ M) (FG M δ).M₂ B₂ (FG M δ).f₂ = 0)
    (huG₁ : ∀ δ x, ((FG topG δ).M₁.weight x).coeff (fun _ => true) ∅ = 1)
    (huG₂ : ∀ δ x, ((FG topG δ).M₂.weight x).coeff (fun _ => true) ∅ = 1)
    (huG₃ : ∀ δ x, ((FG topG δ).M₃.weight x).coeff (fun _ => true) ∅ = 1)
    (regEll : Finset (ΓG topG))
    (hreg : ∀ δ, δ ∉ regEll →
      unweightedOrbitalIntegral (FG topG δ).M₂.haar (FG topG δ).M₂.disc (FG topG δ).f₂ = 0)
    (stClass : ΓU () → Γst) (normMap : Γst → ΓG topG) (hinj : Function.Injective normMap)
    (volSt Δ₁ Δ₂ Δ₃ : Γst → K) (hvolU : ∀ γ, arthurU () γ = volSt (stClass γ))
    (hvolG : ∀ s, arthurG topG (normMap s) = volSt s) (hΔ : ∀ s, Δ₁ s * Δ₂ s * Δ₃ s = 1)
    (hmatch : ∀ s, (FG topG (normMap s)).unweightedProd = (Δ₁ s * Δ₂ s * Δ₃ s) *
      anisotropicStableOrbital stClass (fun γ => (FU γ).unweightedProd) s)
    (hnon_norm : ∀ δ ∈ regEll, (∀ s, normMap s ≠ δ) → (FG topG δ).unweightedProd = 0) :
    fineGeometricSide () weylU arthurU orbU = fineGeometricSide topG weylG arthurG orbG := by
  have hU : fineGeometricSide () weylU arthurU orbU =
      ∑ γ : ΓU (), arthurU () γ * (FU γ).unweightedProd := by
    simp only [fineGeometricSide, Fintype.sum_unique, PUnit.default_eq_unit, weylSymmetryFactor]
    rw [div_self hWU, one_mul]
    exact Finset.sum_congr rfl fun γ _ => by
      rw [hOrbU γ, weightedOrbitalIntegral_threePlace_empty κU (FU γ) (huU₁ γ) (huU₂ γ) (huU₃ γ)]
  rw [hU, twistedFineGeometric_eq_regElliptic_of_simple topG weylG arthurG orbG hWG θ κθ FG hOrbG
    hEmptyTop hNonemptyProper hcusp₁ hcusp₂ huG₁ huG₂ huG₃ regEll hreg,
    Finset.sum_subset (Finset.subset_univ regEll) fun δ _ hnot => by
      simp only [ThreePlaceFactor.unweightedProd, hreg δ hnot, mul_zero, zero_mul]]
  exact definiteUnitary_eq_twistedGeometric stClass normMap hinj (arthurU ()) volSt
    (arthurG topG) (fun γ => (FU γ).unweightedProd)
    (fun δ => (FG topG δ).unweightedProd) hvolU hvolG
    (fun s => by rw [hmatch s, hΔ s, one_mul])
    (fun δ hnn => by
      by_cases hδ : δ ∈ regEll
      · exact hnon_norm δ hδ hnn
      · simp only [ThreePlaceFactor.unweightedProd, hreg δ hδ, mul_zero, zero_mul])

/-- Linear-combination extension: exact geometric matching extends to arbitrary finite `K`-linear
combinations of matching test functions (used for Hecke-multiplier spectral isolation). -/
theorem definiteUnitary_eq_twistedGeometric_linearComb
    {ι : Type*} (I : Finset ι) {LU LG : Type*} [Fintype LU] [Fintype LG]
    {ΓU : LU → Type*} {ΓG : LG → Type*} [∀ M, Fintype (ΓU M)] [∀ M, Fintype (ΓG M)] [Field K]
    (topU : LU) (weylU : LU → ℕ) (arthurU : ∀ M, ΓU M → K)
    (topG : LG) (weylG : LG → ℕ) (arthurG : ∀ M, ΓG M → K)
    (c : ι → K) (JU : ι → ∀ M, ΓU M → K) (JG : ι → ∀ M, ΓG M → K)
    (hmatch : ∀ i ∈ I, fineGeometricSide topU weylU arthurU (JU i) =
      fineGeometricSide topG weylG arthurG (JG i)) :
    fineGeometricSide topU weylU arthurU (fun M γ => ∑ i ∈ I, c i * JU i M γ) =
      fineGeometricSide topG weylG arthurG (fun M δ => ∑ i ∈ I, c i * JG i M δ) := by
  rw [fineGeometricSide_linearComb I topU weylU arthurU c JU,
    fineGeometricSide_linearComb I topG weylG arthurG c JG]
  exact Finset.sum_congr rfl fun i hi => by rw [hmatch i hi]

/-! #### Private Non-Vacuity and Sharpness Checks -/

private example :
    let Y : GMOrthogonalSet (Fin 2) ℚ :=
      ⟨fun ε i => if ε i then (i.1 : ℚ) + 3 else (i.1 : ℚ) + 1,
        fun _ _ _ _ hagree hne => by rw [hagree _ hne]⟩
    arthurWeight (fun _ : Fin 2 => (2 : ℚ)) Y.expFamily = 1 := by
  intro Y; rw [GMOrthogonalSet.arthurWeight_expFamily]; norm_num [Fin.prod_univ_two, Y]

private example :
    let c₁ : GMFamily (Fin 1) ℚ :=
      ⟨fun ε A => if A = Finset.univ then (if ε 0 then 3 else 1) else 0,
        fun _ _ α A _ hα => by simp only [show A ≠ Finset.univ from
          fun h => hα (h ▸ Finset.mem_univ α), ↓reduceIte]⟩
    let M₁ : OrbitalWeightMeasure (Fin 1) Unit ℚ := ⟨fun _ => 1, fun _ => c₁, 1⟩
    let M₂ : OrbitalWeightMeasure (Fin 1) Unit ℚ := ⟨fun _ => 1, fun _ => GMFamily.one, 1⟩
    weightedOrbitalIntegral (fun _ : Fin 1 => (1 : ℚ)) (M₁.prod M₂)
      (factorTest (fun _ => (1 : ℚ)) (fun _ => (1 : ℚ))) = 2 := by
  intro c₁ M₁ M₂
  rw [weightedOrbitalIntegral_oneCuspidal (fun _ : Fin 1 => (1 : ℚ)) M₁ M₂ _ _ fun B₁ hB₁ => by
    simp only [leviWeightedOrbitalIntegral, Fintype.sum_unique, M₁]
    rw [arthurLeviWeight_eq_sum (fun _ : Fin 1 => (1 : ℚ)) c₁ B₁ (fun _ => true)]
    simp only [c₁, hB₁, ↓reduceIte, mul_zero, Finset.sum_const_zero]]
  have h1 : weightedOrbitalIntegral (fun _ : Fin 1 => (1 : ℚ)) M₁ (fun _ => 1) = 2 := by
    simp only [weightedOrbitalIntegral, arthurWeight, Fintype.sum_unique, M₁, c₁, ↓reduceIte,
      Finset.prod_const_one, inv_one, one_mul, mul_one]
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ (fun b : Bool =>
      (chamberSign b : ℚ) * (if b then 3 else 1)) fun _ => by
        simp only [Fin.prod_univ_one, Equiv.funUnique_apply, Fin.default_eq_zero]]
    norm_num [Fintype.sum_bool, chamberSign]
  have h2 : leviWeightedOrbitalIntegral (fun _ : Fin 1 => (1 : ℚ)) M₂ ∅ (fun _ => 1) = 1 := by
    simp only [leviWeightedOrbitalIntegral, Fintype.sum_unique, M₂]
    rw [arthurLeviWeight_empty (fun _ : Fin 1 => (1 : ℚ)) GMFamily.one (fun _ => true)]
    norm_num [GMFamily.one]
  rw [h1, h2]; norm_num

private example :
    let θ : WallInvolution (Fin 2) := ⟨Fin.rev, Fin.rev_involutive⟩
    θ.mkOrbit (0 : Fin 2) = θ.mkOrbit (1 : Fin 2) ∧
      ∏ v : Fin 3, (if v.1 < 2 then (-1 : ℚ) else 1) = 1 := by
  intro θ; refine ⟨?_, by norm_num [Fin.prod_univ_three]⟩
  rw [θ.mkOrbit_eq_iff]; right; rfl

end DefiniteUnitaryBridge

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
