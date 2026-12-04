module

public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import TauCeti.AlgebraicGeometry.WeilDivisor.Action
public import TauCeti.AlgebraicGeometry.WeilDivisor.LinearSystem.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Sheaf

import TauCeti.AlgebraicGeometry.WeilDivisor.LinearSystem.Addition

/-!
# Linear Systems, Moving and Fixed Parts, and Involution Parity

Given a family `Λ : Set (WeilDivisor X)` of formal Weil divisors on a point type `X`, its *fixed
part* `WeilDivisor.fixedPart Λ` is the coefficientwise greatest lower bound of `Λ` whenever `Λ` is
nonempty and bounded below (and `0` otherwise). Subtracting `fixedPart Λ` from a reference divisor
`D` and from each member of `Λ` yields the *moving part* `WeilDivisor.movingPart D Λ = D -
fixedPart Λ` and the *canonical moving system* `WeilDivisor.movingSystem Λ = (· - fixedPart Λ) ''
Λ`. Relative to any `WeilDivisor.OrderSystem X G`, every nonempty linear system `Λ ⊆
S.completeLinearSystem D` admits a unique decomposition `D = M + Z` into a moving divisor `M` and
an effective fixed divisor `Z` whose residual family `(· - Z) '' Λ` is mobile (free of fixed
components). On an integral Noetherian scheme `X` whose codimension-one local rings are discrete
valuation rings, mobility of a linear system `Λ ⊆ (OrderSystem.ofScheme X).completeLinearSystem D`
implies that at each codimension-one point `y` some nonzero global section `s ∈
SchemeWeilDivisor.sections D ⊤` attains exact order `-D(y)`.

In parallel, for a permutation `σ : Equiv.Perm X`, we study `σ`-balanced divisors (`coeff D (σ x) =
coeff D x`, equivalently `σ • D = D`), their additive subgroup `WeilDivisor.balancedSubgroup σ`, and
the symmetrization homomorphism `WeilDivisor.symmetrize σ : D ↦ D + σ • D`. When `σ` is an
involution with no fixed points on the support, partitioning the support into two-element `σ`-orbits
forces every `σ`-invariant finitely supported sum `f : X →₀ M` (and hence the unweighted degree of
every `σ`-balanced Weil divisor) to be even. Concrete witnesses on `ℕ` and `ℤ` separate mobile from
non-mobile linear systems, exhibit decompositions with simultaneously nonzero moving and fixed
parts, and show that the fixed-point-free hypothesis in the involution parity theorem is sharp.

## Main declarations

- `WeilDivisor.IsEffectiveSystem`: predicate for nonempty families of effective Weil divisors.
- `WeilDivisor.fixedPart`, `WeilDivisor.residualSystem`, `WeilDivisor.movingSystem`,
  `WeilDivisor.movingPart`, `WeilDivisor.IsMobileSystem`: canonical fixed part, residual translate,
  canonical moving system, moving divisor, and mobility (freedom from fixed components).
- `WeilDivisor.OrderSystem.IsLinearSystem`, `WeilDivisor.OrderSystem.IsMovingFixedDecomposition`:
  linear subsystems `Λ ⊆ S.completeLinearSystem D` and moving-and-fixed decompositions `D = M + Z`.
- `WeilDivisor.OrderSystem.isMovingFixedDecomposition_movingPart_fixedPart`,
  `WeilDivisor.OrderSystem.IsMovingFixedDecomposition.unique`,
  `WeilDivisor.OrderSystem.fixedPart_completeLinearSystem_add_le`,
  `WeilDivisor.OrderSystem.add_movingPart_completeLinearSystem_le`: existence and uniqueness of
  moving-and-fixed decompositions, subadditivity of fixed parts, and superadditivity of moving parts
  for complete linear systems.
- `SchemeWeilDivisor.exists_mem_sections_top_ord_add_coeff_eq_zero`: codimension-one base-component
  vanishing via global sections of `𝒪_X(D)` for mobile linear systems on integral Noetherian schemes
  regular in codimension one.
- `WeilDivisor.IsBalanced`, `WeilDivisor.balancedSubgroup`, `WeilDivisor.symmetrize`:
  permutation-balanced Weil divisors, their additive subgroup, and symmetrization `D + σ • D`.
- `Finsupp.even_sum_of_involutive`, `WeilDivisor.IsBalanced.even_degree_of_involutive`,
  `WeilDivisor.IsBalanced.two_dvd_degree_of_involutive`: orbit-pair even parity for finitely
  supported sums and `σ`-balanced Weil divisors under involutions free on the support.
- `WeilDivisor.natSwapOrderSystem`, `WeilDivisor.intReflectPerm`: concrete `[Nontrivial]` witnesses
  on `ℕ` and `ℤ` for mobile vs. non-mobile systems, nonzero moving and fixed parts, and sharpness
  of fixed-point freeness for involution degree parity.
-/

@[expose] public section

open AlgebraicGeometry

namespace Finsupp

section OrbitParity

variable {X M : Type*} [AddCommMonoid M]

/-- **Orbit-pair parity theorem for finitely supported sums.** If `σ : Equiv.Perm X` is an
involution with no fixed points in the support of `f : X →₀ M` and `f (σ x) = f x` for every
`x : X`, then the total sum `f.sum fun _ a ↦ a` is even in `M`. -/
theorem even_sum_of_involutive {σ : Equiv.Perm X} (hσ : Function.Involutive σ) (f : X →₀ M)
    (hfree : ∀ x ∈ f.support, σ x ≠ x) (hbal : ∀ x, f (σ x) = f x) :
    Even (f.sum fun _ a ↦ a) := by
  classical
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  rw [Finsupp.sum, ← Finset.sum_filter_add_sum_filter_not f.support (fun x ↦ x < σ x)]
  have hbij : (∑ x ∈ f.support.filter (fun x ↦ ¬ x < σ x), f x) =
      ∑ x ∈ f.support.filter (fun x ↦ x < σ x), f x := by
    refine Finset.sum_bij (fun x _ ↦ σ x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
      (fun y hy ↦ ?_) (fun x _ ↦ (hbal x).symm)
    · rw [Finset.mem_filter, Finsupp.mem_support_iff] at hx ⊢
      have hne : σ x ≠ x := hfree x (Finsupp.mem_support_iff.mpr hx.1)
      refine ⟨(hbal x).symm ▸ hx.1, ?_⟩
      simpa [hσ x] using lt_of_le_of_ne (not_lt.mp hx.2) hne
    · rw [Finset.mem_filter, Finsupp.mem_support_iff] at hy
      refine ⟨σ y, ?_, hσ y⟩
      rw [Finset.mem_filter, Finsupp.mem_support_iff, hbal y, hσ y]
      exact ⟨hy.1, not_lt_of_gt hy.2⟩
  rw [hbij]
  exact ⟨∑ x ∈ f.support.filter (fun x ↦ x < σ x), f x, rfl⟩

/-- If `σ : Equiv.Perm X` is a fixed-point-free involution (`∀ x, σ x ≠ x`), then every `σ`-balanced
finitely supported function `f : X →₀ M` has an even total sum. -/
theorem even_sum_of_involutive_of_forall_ne {σ : Equiv.Perm X} (hσ : Function.Involutive σ)
    (hfree : ∀ x, σ x ≠ x) {f : X →₀ M} (hbal : ∀ x, f (σ x) = f x) :
    Even (f.sum fun _ a ↦ a) :=
  even_sum_of_involutive hσ f (fun x _ ↦ hfree x) hbal

end OrbitParity

end Finsupp

namespace TauCeti.AlgebraicGeometry.WeilDivisor

section MovingAndFixed

variable {X : Type*}

/-- A divisor family `Λ : Set (WeilDivisor X)` is an *effective divisor system* when `Λ` is nonempty
and every member `E ∈ Λ` is effective (`0 ≤ E`). -/
def IsEffectiveSystem (Λ : Set (WeilDivisor X)) : Prop :=
  Λ.Nonempty ∧ ∀ E ∈ Λ, 0 ≤ E

/-- Definitional unfolding of `isEffectiveSystem`. -/
lemma isEffectiveSystem_def (Λ : Set (WeilDivisor X)) :
    IsEffectiveSystem Λ = (Λ.Nonempty ∧ ∀ E ∈ Λ, 0 ≤ E) := rfl

/-- Characterization of `IsEffectiveSystem` via nonemptiness and effectivity of all members. -/
@[grind =]
lemma isEffectiveSystem_iff {Λ : Set (WeilDivisor X)} :
    IsEffectiveSystem Λ ↔ Λ.Nonempty ∧ ∀ E ∈ Λ, 0 ≤ E := Iff.rfl

/-- Every effective divisor system is bounded below by `0` in the coefficientwise divisor order. -/
lemma IsEffectiveSystem.bddBelow {Λ : Set (WeilDivisor X)} (hΛ : IsEffectiveSystem Λ) :
    BddBelow Λ :=
  ⟨0, hΛ.2⟩

/-- Pointwise infimum of coefficients of a nonempty bounded-below divisor family has finite
support, bounded by the union of the supports of any member and any lower bound. -/
lemma finite_support_sInf_coeff {Λ : Set (WeilDivisor X)}
    (hΛ : Λ.Nonempty) (hbdd : BddBelow Λ) :
    (Function.support fun x : X ↦ sInf ((fun E : WeilDivisor X ↦ coeff E x) '' Λ)).Finite := by
  obtain ⟨E₀, hE₀⟩ := hΛ
  obtain ⟨B, hB⟩ := hbdd
  refine (E₀.support.finite_toSet.union B.support.finite_toSet).subset ?_
  intro x hx
  by_contra hnot
  rw [Set.mem_union, Finset.mem_coe, Finset.mem_coe, mem_support_iff, mem_support_iff,
    not_or, not_not, not_not] at hnot
  have hne : ((fun E : WeilDivisor X ↦ coeff E x) '' Λ).Nonempty := ⟨coeff E₀ x, E₀, hE₀, rfl⟩
  have hbddx : BddBelow ((fun E : WeilDivisor X ↦ coeff E x) '' Λ) :=
    ⟨coeff B x, by rintro _ ⟨E, hE, rfl⟩; exact coeff_le_coeff (hB hE) x⟩
  have hle : sInf ((fun E : WeilDivisor X ↦ coeff E x) '' Λ) ≤ 0 :=
    hnot.1 ▸ csInf_le hbddx ⟨E₀, hE₀, rfl⟩
  have hge : 0 ≤ sInf ((fun E : WeilDivisor X ↦ coeff E x) '' Λ) :=
    le_csInf hne (by rintro _ ⟨E, hE, rfl⟩; exact hnot.2 ▸ coeff_le_coeff (hB hE) x)
  exact hx (le_antisymm hle hge)

/-- The *fixed part* `Fix(Λ)` of a divisor family `Λ : Set (WeilDivisor X)`: when `Λ` is nonempty
and bounded below, its coefficient at `x` is `sInf ((fun E ↦ coeff E x) '' Λ)`; otherwise it is
`0`. -/
noncomputable def fixedPart (Λ : Set (WeilDivisor X)) : WeilDivisor X := by
  classical
  exact if h : Λ.Nonempty ∧ BddBelow Λ then
    Finsupp.ofSupportFinite (fun x ↦ sInf ((fun E : WeilDivisor X ↦ coeff E x) '' Λ))
      (finite_support_sInf_coeff h.1 h.2)
  else 0

/-- Unguarded definitional characterization of `WeilDivisor.fixedPart`. -/
lemma fixedPart_def (Λ : Set (WeilDivisor X)) :
    fixedPart Λ = by
      classical
      exact if h : Λ.Nonempty ∧ BddBelow Λ then
        Finsupp.ofSupportFinite (fun x ↦ sInf ((fun E : WeilDivisor X ↦ coeff E x) '' Λ))
          (finite_support_sInf_coeff h.1 h.2)
      else 0 := rfl

/-- When `Λ` is nonempty and bounded below, the coefficient of `fixedPart Λ` at `x` is the greatest
lower bound of `{coeff E x | E ∈ Λ}`. -/
@[simp, grind =]
lemma coeff_fixedPart {Λ : Set (WeilDivisor X)} (hΛ : Λ.Nonempty) (hbdd : BddBelow Λ) (x : X) :
    coeff (fixedPart Λ) x = sInf ((fun E : WeilDivisor X ↦ coeff E x) '' Λ) := by
  classical simp [fixedPart, hΛ, hbdd, coeff]

/-- On an effective divisor system `Λ`, the coefficient of `fixedPart Λ` at `x` is the greatest
lower bound of `{coeff E x | E ∈ Λ}`. -/
lemma coeff_fixedPart_of_isEffectiveSystem {Λ : Set (WeilDivisor X)}
    (hΛ : IsEffectiveSystem Λ) (x : X) :
    coeff (fixedPart Λ) x = sInf ((fun E : WeilDivisor X ↦ coeff E x) '' Λ) :=
  coeff_fixedPart hΛ.1 hΛ.bddBelow x

/-- Outside nonemptiness, `fixedPart Λ` defaults to `0`. -/
lemma fixedPart_of_not_nonempty {Λ : Set (WeilDivisor X)} (hΛ : ¬ Λ.Nonempty) :
    fixedPart Λ = 0 := by classical simp [fixedPart, hΛ]

/-- When `Λ` is not bounded below, `fixedPart Λ` defaults to `0`. -/
lemma fixedPart_of_not_bddBelow {Λ : Set (WeilDivisor X)} (hbdd : ¬ BddBelow Λ) :
    fixedPart Λ = 0 := by classical simp [fixedPart, hbdd]

/-- For every member `E` of a bounded-below divisor family `Λ`, `fixedPart Λ ≤ E`. -/
lemma fixedPart_le {Λ : Set (WeilDivisor X)} (hbdd : BddBelow Λ) {E : WeilDivisor X}
    (hE : E ∈ Λ) : fixedPart Λ ≤ E := by
  rw [le_iff]
  intro x
  rw [coeff_fixedPart ⟨E, hE⟩ hbdd]
  obtain ⟨B, hB⟩ := hbdd
  exact csInf_le ⟨coeff B x, by rintro _ ⟨E', hE', rfl⟩; exact coeff_le_coeff (hB hE') x⟩
    ⟨E, hE, rfl⟩

/-- **Greatest lower bound universal property of `fixedPart`.** For a nonempty bounded-below family
`Λ`, a divisor `Z` satisfies `Z ≤ fixedPart Λ` if and only if `Z ≤ E` for all `E ∈ Λ`. -/
lemma le_fixedPart_iff {Λ : Set (WeilDivisor X)} (hΛ : Λ.Nonempty) (hbdd : BddBelow Λ)
    {Z : WeilDivisor X} : Z ≤ fixedPart Λ ↔ ∀ E ∈ Λ, Z ≤ E := by
  refine ⟨fun hZ E hE ↦ hZ.trans (fixedPart_le hbdd hE), fun hZ ↦ le_iff.mpr fun x ↦ ?_⟩
  rw [coeff_fixedPart hΛ hbdd]
  obtain ⟨E₀, hE₀⟩ := hΛ
  exact le_csInf ⟨coeff E₀ x, E₀, hE₀, rfl⟩
    (by rintro _ ⟨E, hE, rfl⟩; exact coeff_le_coeff (hZ E hE) x)

/-- At every point `x : X`, the coefficient of `fixedPart Λ` for a nonempty bounded-below family `Λ`
is attained by some divisor `E ∈ Λ`. -/
lemma exists_coeff_eq_coeff_fixedPart {Λ : Set (WeilDivisor X)} (hΛ : Λ.Nonempty)
    (hbdd : BddBelow Λ) (x : X) :
    ∃ E ∈ Λ, coeff E x = coeff (fixedPart Λ) x := by
  rw [coeff_fixedPart hΛ hbdd]
  obtain ⟨B, hB⟩ := hbdd
  exact Int.csInf_mem (s := (fun E : WeilDivisor X ↦ coeff E x) '' Λ) (hΛ.image _)
    ⟨coeff B x, by rintro _ ⟨E, hE, rfl⟩; exact coeff_le_coeff (hB hE) x⟩

/-- The fixed part of an effective divisor system is effective (`0 ≤ fixedPart Λ`). -/
lemma fixedPart_nonneg {Λ : Set (WeilDivisor X)} (hΛ : IsEffectiveSystem Λ) :
    0 ≤ fixedPart Λ :=
  (le_fixedPart_iff hΛ.1 hΛ.bddBelow).mpr hΛ.2

/-- The fixed part of a singleton family `{D}` is `D`. -/
@[simp, grind =]
lemma fixedPart_singleton (D : WeilDivisor X) :
    fixedPart ({D} : Set (WeilDivisor X)) = D := by
  have hbdd : BddBelow ({D} : Set (WeilDivisor X)) := ⟨D, fun _ hE ↦ le_of_eq hE.symm⟩
  exact le_antisymm (fixedPart_le hbdd (Set.mem_singleton D))
    ((le_fixedPart_iff (Set.singleton_nonempty D) hbdd).mpr fun _ hE ↦ le_of_eq hE.symm)

/-- The fixed part of a two-divisor family `{D₁, D₂}` is the lattice infimum `D₁ ⊓ D₂`. -/
@[simp, grind =]
lemma fixedPart_pair (D₁ D₂ : WeilDivisor X) :
    fixedPart ({D₁, D₂} : Set (WeilDivisor X)) = D₁ ⊓ D₂ := by
  have hle : ∀ E ∈ ({D₁, D₂} : Set (WeilDivisor X)), D₁ ⊓ D₂ ≤ E := by
    rintro _ (rfl | rfl) <;> [exact inf_le_left; exact inf_le_right]
  have hbdd : BddBelow ({D₁, D₂} : Set (WeilDivisor X)) := ⟨D₁ ⊓ D₂, hle⟩
  exact le_antisymm (le_inf (fixedPart_le hbdd (by simp)) (fixedPart_le hbdd (by simp)))
    ((le_fixedPart_iff ⟨D₁, by simp⟩ hbdd).mpr hle)

/-- Antitonicity of `fixedPart`: enlarging a nonempty family inside a bounded-below family decreases
its fixed part. -/
lemma fixedPart_antitone {Λ₁ Λ₂ : Set (WeilDivisor X)} (hΛ₁ : Λ₁.Nonempty) (hbdd₂ : BddBelow Λ₂)
    (hsub : Λ₁ ⊆ Λ₂) : fixedPart Λ₂ ≤ fixedPart Λ₁ :=
  (le_fixedPart_iff hΛ₁ (hbdd₂.mono hsub)).mpr fun _ hE ↦ fixedPart_le hbdd₂ (hsub hE)

/-- The *residual divisor family* `(· - Z) '' Λ` obtained by subtracting `Z` from every member of
`Λ`. -/
noncomputable def residualSystem (Λ : Set (WeilDivisor X)) (Z : WeilDivisor X) :
    Set (WeilDivisor X) :=
  (· - Z) '' Λ

/-- Definitional unfolding of `residualSystem`. -/
lemma residualSystem_def (Λ : Set (WeilDivisor X)) (Z : WeilDivisor X) :
    residualSystem Λ Z = (· - Z) '' Λ := rfl

/-- Membership characterization of the residual divisor family `residualSystem Λ Z`. -/
@[grind =]
lemma mem_residualSystem_iff {Λ : Set (WeilDivisor X)} {Z M : WeilDivisor X} :
    M ∈ residualSystem Λ Z ↔ ∃ E ∈ Λ, E - Z = M := Iff.rfl

/-- Translation equivariance of `fixedPart`: subtracting `Z` from every member of a nonempty
bounded-below family subtracts `Z` from its fixed part. -/
lemma fixedPart_residualSystem {Λ : Set (WeilDivisor X)} (hΛ : Λ.Nonempty) (hbdd : BddBelow Λ)
    (Z : WeilDivisor X) : fixedPart (residualSystem Λ Z) = fixedPart Λ - Z := by
  obtain ⟨B, hB⟩ := hbdd
  have hbdd' : BddBelow (residualSystem Λ Z) :=
    ⟨B - Z, by rintro _ ⟨E, hE, rfl⟩; exact sub_le_sub_right (hB hE) Z⟩
  apply le_antisymm
  · rw [le_sub_iff_add_le, le_fixedPart_iff hΛ ⟨B, hB⟩]
    exact fun E hE ↦ add_le_of_le_sub_right (fixedPart_le hbdd' (E := E - Z) ⟨E, hE, rfl⟩)
  · refine (le_fixedPart_iff (hΛ.image _) hbdd').mpr ?_
    rintro _ ⟨E, hE, rfl⟩
    exact sub_le_sub_right (fixedPart_le ⟨B, hB⟩ hE) Z

/-- Image-form translation equivariance `fixedPart ((· - Z) '' Λ) = fixedPart Λ - Z` for nonempty
bounded-below families `Λ`. -/
lemma fixedPart_image_sub {Λ : Set (WeilDivisor X)} (hΛ : Λ.Nonempty) (hbdd : BddBelow Λ)
    (Z : WeilDivisor X) : fixedPart ((· - Z) '' Λ) = fixedPart Λ - Z :=
  fixedPart_residualSystem hΛ hbdd Z

/-- The *canonical moving system* `Λ - fixedPart Λ` obtained by removing the fixed part from every
member of `Λ`. -/
noncomputable def movingSystem (Λ : Set (WeilDivisor X)) : Set (WeilDivisor X) :=
  residualSystem Λ (fixedPart Λ)

/-- Definitional unfolding of `movingSystem`. -/
lemma movingSystem_def (Λ : Set (WeilDivisor X)) :
    movingSystem Λ = residualSystem Λ (fixedPart Λ) := rfl

/-- Membership characterization of the canonical moving system `movingSystem Λ`. -/
@[grind =]
lemma mem_movingSystem_iff {Λ : Set (WeilDivisor X)} {M : WeilDivisor X} :
    M ∈ movingSystem Λ ↔ ∃ E ∈ Λ, E - fixedPart Λ = M := Iff.rfl

/-- The *moving part* `D - fixedPart Λ` of a divisor `D` relative to a divisor family `Λ`. -/
noncomputable def movingPart (D : WeilDivisor X) (Λ : Set (WeilDivisor X)) : WeilDivisor X :=
  D - fixedPart Λ

/-- Definitional unfolding of `movingPart`. -/
lemma movingPart_def (D : WeilDivisor X) (Λ : Set (WeilDivisor X)) :
    movingPart D Λ = D - fixedPart Λ := rfl

/-- Coefficientwise formula for `movingPart D Λ` at a point `x : X`. -/
@[simp, grind =]
lemma coeff_movingPart (D : WeilDivisor X) (Λ : Set (WeilDivisor X)) (x : X) :
    coeff (movingPart D Λ) x = coeff D x - coeff (fixedPart Λ) x := rfl

/-- A divisor family `Λ` is *mobile* (free of fixed components) when it is an effective divisor
system whose fixed part vanishes (`fixedPart Λ = 0`). -/
def IsMobileSystem (Λ : Set (WeilDivisor X)) : Prop :=
  IsEffectiveSystem Λ ∧ fixedPart Λ = 0

/-- Definitional unfolding of `isMobileSystem`. -/
lemma isMobileSystem_def (Λ : Set (WeilDivisor X)) :
    IsMobileSystem Λ = (IsEffectiveSystem Λ ∧ fixedPart Λ = 0) := rfl

/-- Characterization of `IsMobileSystem` as an effective divisor system with zero fixed part. -/
@[simp, grind =]
lemma isMobileSystem_iff {Λ : Set (WeilDivisor X)} :
    IsMobileSystem Λ ↔ IsEffectiveSystem Λ ∧ fixedPart Λ = 0 := Iff.rfl

/-- **Pointwise base-component characterization of mobility.** A divisor family `Λ` is mobile if and
only if it is an effective system and at every point `x : X` some member `E ∈ Λ` vanishes at `x`. -/
theorem isMobileSystem_iff_forall_exists_coeff_eq_zero {Λ : Set (WeilDivisor X)} :
    IsMobileSystem Λ ↔ IsEffectiveSystem Λ ∧ ∀ x : X, ∃ E ∈ Λ, coeff E x = 0 := by
  constructor
  · rintro ⟨hΛ, hfix⟩
    refine ⟨hΛ, fun x ↦ ?_⟩
    obtain ⟨E, hE, hx⟩ := exists_coeff_eq_coeff_fixedPart hΛ.1 hΛ.bddBelow x
    rw [hfix, coeff_zero] at hx
    exact ⟨E, hE, hx⟩
  · rintro ⟨hΛ, hzero⟩
    refine ⟨hΛ, le_antisymm (le_iff.mpr fun x ↦ ?_) (fixedPart_nonneg hΛ)⟩
    obtain ⟨E, hE, hx⟩ := hzero x
    have hle := coeff_le_coeff (fixedPart_le hΛ.bddBelow hE) x
    rw [coeff_zero]
    rwa [hx] at hle

/-- Removing the fixed part from an effective divisor system yields an effective divisor system. -/
lemma isEffectiveSystem_movingSystem {Λ : Set (WeilDivisor X)} (hΛ : IsEffectiveSystem Λ) :
    IsEffectiveSystem (movingSystem Λ) :=
  ⟨hΛ.1.image _, by rintro _ ⟨E, hE, rfl⟩; exact sub_nonneg.mpr (fixedPart_le hΛ.bddBelow hE)⟩

/-- For any nonempty bounded-below family `Λ`, the canonical moving system `movingSystem Λ` has zero
fixed part. -/
@[simp, grind =]
lemma fixedPart_movingSystem {Λ : Set (WeilDivisor X)} (hΛ : Λ.Nonempty) (hbdd : BddBelow Λ) :
    fixedPart (movingSystem Λ) = 0 := by
  rw [movingSystem_def, fixedPart_residualSystem hΛ hbdd, sub_self]

/-- For every effective divisor system `Λ`, its canonical moving system `movingSystem Λ` is
mobile. -/
theorem isMobileSystem_movingSystem {Λ : Set (WeilDivisor X)} (hΛ : IsEffectiveSystem Λ) :
    IsMobileSystem (movingSystem Λ) :=
  ⟨isEffectiveSystem_movingSystem hΛ, fixedPart_movingSystem hΛ.1 hΛ.bddBelow⟩

end MovingAndFixed

namespace OrderSystem

section Decomposition

variable {X G : Type*} [AddCommGroup G] (S : OrderSystem X G)

/-- Every nonempty subset `Λ ⊆ S.completeLinearSystem D` is an effective divisor system. -/
lemma isEffectiveSystem_of_subset_completeLinearSystem {D : WeilDivisor X}
    {Λ : Set (WeilDivisor X)} (hΛ : Λ.Nonempty) (hsub : Λ ⊆ S.completeLinearSystem D) :
    IsEffectiveSystem Λ :=
  ⟨hΛ, fun _ hE ↦ S.nonneg_of_mem_completeLinearSystem (hsub hE)⟩

/-- Every subset `Λ ⊆ S.completeLinearSystem D` is bounded below (by `0`). -/
lemma bddBelow_of_subset_completeLinearSystem {D : WeilDivisor X} {Λ : Set (WeilDivisor X)}
    (hsub : Λ ⊆ S.completeLinearSystem D) : BddBelow Λ :=
  ⟨0, fun _ hE ↦ S.nonneg_of_mem_completeLinearSystem (hsub hE)⟩

/-- A subset `Λ : Set (WeilDivisor X)` is a *linear system* for `D` relative to `S` when `Λ` is
nonempty and `Λ ⊆ S.completeLinearSystem D`. -/
def IsLinearSystem (D : WeilDivisor X) (Λ : Set (WeilDivisor X)) : Prop :=
  Λ.Nonempty ∧ Λ ⊆ S.completeLinearSystem D

/-- Definitional unfolding of `isLinearSystem`. -/
lemma isLinearSystem_def (D : WeilDivisor X) (Λ : Set (WeilDivisor X)) :
    S.IsLinearSystem D Λ = (Λ.Nonempty ∧ Λ ⊆ S.completeLinearSystem D) := rfl

/-- Characterization of `OrderSystem.IsLinearSystem` as a nonempty subset of
`S.completeLinearSystem D`. -/
@[simp, grind =]
lemma isLinearSystem_iff {D : WeilDivisor X} {Λ : Set (WeilDivisor X)} :
    S.IsLinearSystem D Λ ↔ Λ.Nonempty ∧ Λ ⊆ S.completeLinearSystem D := Iff.rfl

/-- For an effective divisor `D`, the complete linear system `S.completeLinearSystem D` is a linear
system for `D`. -/
lemma isLinearSystem_completeLinearSystem_of_nonneg {D : WeilDivisor X} (hD : 0 ≤ D) :
    S.IsLinearSystem D (S.completeLinearSystem D) :=
  ⟨⟨D, S.self_mem_completeLinearSystem hD⟩, Set.Subset.rfl⟩

variable {S}

/-- Every linear system `Λ` for `D` is an effective divisor system. -/
lemma IsLinearSystem.isEffectiveSystem {D : WeilDivisor X} {Λ : Set (WeilDivisor X)}
    (hΛ : S.IsLinearSystem D Λ) : IsEffectiveSystem Λ :=
  S.isEffectiveSystem_of_subset_completeLinearSystem hΛ.1 hΛ.2

/-- Every linear system `Λ` for `D` is bounded below. -/
lemma IsLinearSystem.bddBelow {D : WeilDivisor X} {Λ : Set (WeilDivisor X)}
    (hΛ : S.IsLinearSystem D Λ) : BddBelow Λ :=
  hΛ.isEffectiveSystem.bddBelow

variable (S)

/-- A *moving-and-fixed decomposition* of `D` relative to `(S, Λ)` is a pair of divisors `(M, Z)`
such that `Λ` is a linear system for `D`, `M + Z = D`, `0 ≤ Z`, and the residual family
`residualSystem Λ Z` is mobile. -/
def IsMovingFixedDecomposition (D : WeilDivisor X) (Λ : Set (WeilDivisor X))
    (M Z : WeilDivisor X) : Prop :=
  S.IsLinearSystem D Λ ∧ M + Z = D ∧ 0 ≤ Z ∧ IsMobileSystem (residualSystem Λ Z)

/-- Definitional unfolding of `isMovingFixedDecomposition`. -/
lemma isMovingFixedDecomposition_def (D : WeilDivisor X) (Λ : Set (WeilDivisor X))
    (M Z : WeilDivisor X) :
    S.IsMovingFixedDecomposition D Λ M Z =
      (S.IsLinearSystem D Λ ∧ M + Z = D ∧ 0 ≤ Z ∧ IsMobileSystem (residualSystem Λ Z)) := rfl

/-- Characterization of `OrderSystem.IsMovingFixedDecomposition` in terms of its four defining
conditions. -/
@[simp, grind =]
lemma isMovingFixedDecomposition_iff {D : WeilDivisor X} {Λ : Set (WeilDivisor X)}
    {M Z : WeilDivisor X} :
    S.IsMovingFixedDecomposition D Λ M Z ↔
      S.IsLinearSystem D Λ ∧ M + Z = D ∧ 0 ≤ Z ∧ IsMobileSystem (residualSystem Λ Z) := Iff.rfl

variable {S}

/-- **Existence of the moving-and-fixed decomposition.** For any linear system `Λ` of `D`, the pair
`(movingPart D Λ, fixedPart Λ)` is a moving-and-fixed decomposition of `D` relative to `(S, Λ)`. -/
theorem isMovingFixedDecomposition_movingPart_fixedPart {D : WeilDivisor X}
    {Λ : Set (WeilDivisor X)} (hΛ : S.IsLinearSystem D Λ) :
    S.IsMovingFixedDecomposition D Λ (movingPart D Λ) (fixedPart Λ) :=
  ⟨hΛ, sub_add_cancel D (fixedPart Λ), fixedPart_nonneg hΛ.isEffectiveSystem,
    isMobileSystem_movingSystem hΛ.isEffectiveSystem⟩

/-- For any linear system `Λ` of `D`, the residual system `residualSystem Λ (fixedPart Λ)` (that is,
`movingSystem Λ`) is a linear system for `movingPart D Λ`. -/
theorem isLinearSystem_movingSystem {D : WeilDivisor X} {Λ : Set (WeilDivisor X)}
    (hΛ : S.IsLinearSystem D Λ) :
    S.IsLinearSystem (movingPart D Λ) (residualSystem Λ (fixedPart Λ)) := by
  refine ⟨hΛ.1.image _, ?_⟩
  rintro _ ⟨E, hE, rfl⟩
  rw [S.mem_completeLinearSystem]
  refine ⟨sub_nonneg.mpr (fixedPart_le hΛ.bddBelow hE), ?_⟩
  rw [movingPart_def]
  have hlin := S.linearlyEquivalent_of_mem_completeLinearSystem (hΛ.2 hE)
  simpa [sub_eq_add_neg] using LinearlyEquivalent.add_right S hlin (-fixedPart Λ)

/-- In any moving-and-fixed decomposition `(M, Z)` of `(D, Λ)`, every member `E ∈ Λ` satisfies
`Z ≤ E`. -/
lemma IsMovingFixedDecomposition.le_of_mem {D : WeilDivisor X} {Λ : Set (WeilDivisor X)}
    {M Z E : WeilDivisor X} (h : S.IsMovingFixedDecomposition D Λ M Z) (hE : E ∈ Λ) :
    Z ≤ E :=
  sub_nonneg.mp (h.2.2.2.1.2 (E - Z) ⟨E, hE, rfl⟩)

/-- **Uniqueness of the fixed part.** In any moving-and-fixed decomposition `(M, Z)` of `(D, Λ)`,
`Z = fixedPart Λ`. -/
theorem IsMovingFixedDecomposition.fixed_eq_fixedPart {D : WeilDivisor X}
    {Λ : Set (WeilDivisor X)} {M Z : WeilDivisor X}
    (h : S.IsMovingFixedDecomposition D Λ M Z) : Z = fixedPart Λ := by
  have heff := h.1.isEffectiveSystem
  have hzero := h.2.2.2.2
  rw [fixedPart_residualSystem heff.1 heff.bddBelow, sub_eq_zero] at hzero
  exact hzero.symm

/-- **Uniqueness of the moving part.** In any moving-and-fixed decomposition `(M, Z)` of `(D, Λ)`,
`M = movingPart D Λ`. -/
theorem IsMovingFixedDecomposition.moving_eq_movingPart {D : WeilDivisor X}
    {Λ : Set (WeilDivisor X)} {M Z : WeilDivisor X}
    (h : S.IsMovingFixedDecomposition D Λ M Z) : M = movingPart D Λ := by
  rw [movingPart_def, ← h.fixed_eq_fixedPart, ← h.2.1, add_sub_cancel_right]

/-- In any moving-and-fixed decomposition `(M, Z)` of `(D, Λ)`, the residual family
`residualSystem Λ Z` is a linear system for `M`. -/
lemma IsMovingFixedDecomposition.isLinearSystem_residualSystem {D : WeilDivisor X}
    {Λ : Set (WeilDivisor X)} {M Z : WeilDivisor X}
    (h : S.IsMovingFixedDecomposition D Λ M Z) :
    S.IsLinearSystem M (residualSystem Λ Z) := by
  rw [h.moving_eq_movingPart, h.fixed_eq_fixedPart]
  exact isLinearSystem_movingSystem h.1

/-- In any moving-and-fixed decomposition `(M, Z)` of `(D, Λ)`, `M ≤ D`. -/
lemma IsMovingFixedDecomposition.moving_le {D : WeilDivisor X} {Λ : Set (WeilDivisor X)}
    {M Z : WeilDivisor X} (h : S.IsMovingFixedDecomposition D Λ M Z) : M ≤ D :=
  calc M ≤ M + Z := le_add_of_nonneg_right h.2.2.1
    _ = D := h.2.1

/-- When `D ∈ Λ`, the moving part `M` in any moving-and-fixed decomposition `(M, Z)` of `(D, Λ)` is
effective (`0 ≤ M`). -/
lemma IsMovingFixedDecomposition.moving_nonneg_of_mem {D : WeilDivisor X}
    {Λ : Set (WeilDivisor X)} {M Z : WeilDivisor X}
    (h : S.IsMovingFixedDecomposition D Λ M Z) (hD : D ∈ Λ) : 0 ≤ M := by
  have hM : M = D - Z := eq_sub_of_add_eq h.2.1
  exact hM ▸ h.2.2.2.1.2 (D - Z) ⟨D, hD, rfl⟩

/-- Any two moving-and-fixed decompositions of `(D, Λ)` coincide. -/
theorem IsMovingFixedDecomposition.unique {D : WeilDivisor X} {Λ : Set (WeilDivisor X)}
    {M₁ Z₁ M₂ Z₂ : WeilDivisor X} (h₁ : S.IsMovingFixedDecomposition D Λ M₁ Z₁)
    (h₂ : S.IsMovingFixedDecomposition D Λ M₂ Z₂) : M₁ = M₂ ∧ Z₁ = Z₂ :=
  ⟨h₁.moving_eq_movingPart.trans h₂.moving_eq_movingPart.symm,
    h₁.fixed_eq_fixedPart.trans h₂.fixed_eq_fixedPart.symm⟩

/-- Full characterization of moving-and-fixed decompositions for a linear system `Λ` of `D`. -/
theorem isMovingFixedDecomposition_iff_eq {D : WeilDivisor X} {Λ : Set (WeilDivisor X)}
    {M Z : WeilDivisor X} :
    S.IsMovingFixedDecomposition D Λ M Z ↔
      S.IsLinearSystem D Λ ∧ M = movingPart D Λ ∧ Z = fixedPart Λ := by
  refine ⟨fun h ↦ ⟨h.1, h.moving_eq_movingPart, h.fixed_eq_fixedPart⟩, ?_⟩
  rintro ⟨hΛ, rfl, rfl⟩
  exact isMovingFixedDecomposition_movingPart_fixedPart hΛ

variable (S)

/-- **Subadditivity of fixed parts of complete linear systems.** When both `|D₁|` and `|D₂|` are
nonempty, `fixedPart |D₁ + D₂| ≤ fixedPart |D₁| + fixedPart |D₂|`. -/
theorem fixedPart_completeLinearSystem_add_le {D₁ D₂ : WeilDivisor X}
    (h₁ : (S.completeLinearSystem D₁).Nonempty) (h₂ : (S.completeLinearSystem D₂).Nonempty) :
    fixedPart (S.completeLinearSystem (D₁ + D₂)) ≤
      fixedPart (S.completeLinearSystem D₁) + fixedPart (S.completeLinearSystem D₂) := by
  have heff₁ := S.isEffectiveSystem_of_subset_completeLinearSystem h₁ Set.Subset.rfl
  have heff₂ := S.isEffectiveSystem_of_subset_completeLinearSystem h₂ Set.Subset.rfl
  have hbdd₁₂ := S.bddBelow_of_subset_completeLinearSystem (D := D₁ + D₂) Set.Subset.rfl
  rw [le_iff]
  intro x
  obtain ⟨E₁, hE₁, hx₁⟩ := exists_coeff_eq_coeff_fixedPart heff₁.1 heff₁.bddBelow x
  obtain ⟨E₂, hE₂, hx₂⟩ := exists_coeff_eq_coeff_fixedPart heff₂.1 heff₂.bddBelow x
  have hle := coeff_le_coeff (fixedPart_le hbdd₁₂ (S.add_mem_completeLinearSystem hE₁ hE₂)) x
  rw [coeff_add, hx₁, hx₂] at hle
  rwa [coeff_add]

/-- **Superadditivity of moving parts of complete linear systems.** When both `|D₁|` and `|D₂|` are
nonempty, `movingPart D₁ |D₁| + movingPart D₂ |D₂| ≤ movingPart (D₁ + D₂) |D₁ + D₂|`. -/
theorem add_movingPart_completeLinearSystem_le {D₁ D₂ : WeilDivisor X}
    (h₁ : (S.completeLinearSystem D₁).Nonempty) (h₂ : (S.completeLinearSystem D₂).Nonempty) :
    movingPart D₁ (S.completeLinearSystem D₁) + movingPart D₂ (S.completeLinearSystem D₂) ≤
      movingPart (D₁ + D₂) (S.completeLinearSystem (D₁ + D₂)) := by
  rw [le_iff]
  intro x
  have hfix := coeff_le_coeff (S.fixedPart_completeLinearSystem_add_le h₁ h₂) x
  simp only [coeff_add, coeff_movingPart] at hfix ⊢
  omega

end Decomposition

end OrderSystem

end TauCeti.AlgebraicGeometry.WeilDivisor

namespace TauCeti.AlgebraicGeometry.SchemeWeilDivisor

section MobileCodimensionOne

universe u

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]

/-- If a member `E ∈ (OrderSystem.ofScheme X).completeLinearSystem D` has multiplicity zero at a
codimension-one point `y`, then there exists a nonzero global section `s ∈ sections D ⊤` whose order
of vanishing at `y` satisfies `ord_y(s) + D(y) = 0`. -/
theorem exists_mem_sections_top_ord_add_coeff_eq_zero_of_mem {D E : SchemeWeilDivisor X}
    (hE : E ∈ (WeilDivisor.OrderSystem.ofScheme X).completeLinearSystem D)
    (y : CodimensionOnePoint X) (hy : WeilDivisor.coeff E y = 0) :
    ∃ s ∈ sections D ⊤,
      Scheme.rationalFunctionsEquiv ⊤ s ≠ 0 ∧
        X.ord (Scheme.rationalFunctionsEquiv ⊤ s) y + WeilDivisor.coeff D y = 0 := by
  obtain ⟨hEeff, g, rfl⟩ :=
    (WeilDivisor.OrderSystem.ofScheme X).mem_completeLinearSystem_iff_exists_principalDivisor.mp hE
  have hord : ∀ x : CodimensionOnePoint X,
      -WeilDivisor.coeff D x ≤
        X.ord ((Additive.toMul g : X.functionFieldˣ) : X.functionField) x :=
    (add_principalDivisor_nonneg_iff D g).mp hEeff
  refine ⟨(Scheme.rationalFunctionsEquiv ⊤).symm
      ((Additive.toMul g : X.functionFieldˣ) : X.functionField),
    rationalFunctionsEquiv_symm_mem_sections fun x _ ↦ hord x, ?_, ?_⟩
  · rw [LinearEquiv.apply_symm_apply]
    exact Units.ne_zero _
  · rw [LinearEquiv.apply_symm_apply]
    rw [WeilDivisor.coeff_add, WeilDivisor.OrderSystem.coeff_principalDivisor,
      WeilDivisor.OrderSystem.ofScheme_ord, orderAt_apply] at hy
    omega

/-- **Codimension-one base-component theorem for mobile linear systems on schemes.** On an integral
Noetherian scheme `X` whose codimension-one local rings are discrete valuation rings, for any mobile
linear system `Λ ⊆ (OrderSystem.ofScheme X).completeLinearSystem D` and any codimension-one point
`y : CodimensionOnePoint X`, there exists a nonzero global section `s ∈ sections D ⊤` with
`X.ord (Scheme.rationalFunctionsEquiv ⊤ s) y + WeilDivisor.coeff D y = 0`. -/
theorem exists_mem_sections_top_ord_add_coeff_eq_zero {D : SchemeWeilDivisor X}
    {Λ : Set (SchemeWeilDivisor X)} (hmob : WeilDivisor.IsMobileSystem Λ)
    (hsub : Λ ⊆ (WeilDivisor.OrderSystem.ofScheme X).completeLinearSystem D)
    (y : CodimensionOnePoint X) :
    ∃ s ∈ sections D ⊤,
      Scheme.rationalFunctionsEquiv ⊤ s ≠ 0 ∧
        X.ord (Scheme.rationalFunctionsEquiv ⊤ s) y + WeilDivisor.coeff D y = 0 := by
  obtain ⟨E, hE, hy⟩ := (WeilDivisor.isMobileSystem_iff_forall_exists_coeff_eq_zero.mp hmob).2 y
  exact exists_mem_sections_top_ord_add_coeff_eq_zero_of_mem (hsub hE) y hy

end MobileCodimensionOne

end TauCeti.AlgebraicGeometry.SchemeWeilDivisor

namespace TauCeti.AlgebraicGeometry.WeilDivisor

open scoped TauCeti.AlgebraicGeometry.WeilDivisor

section InvolutionBalanced

variable {X : Type*}

/-- A Weil divisor `D : WeilDivisor X` is *`σ`-balanced* for a permutation `σ : Equiv.Perm X` when
`coeff D (σ x) = coeff D x` for every point `x : X`. -/
def IsBalanced (σ : Equiv.Perm X) (D : WeilDivisor X) : Prop :=
  ∀ x, coeff D (σ x) = coeff D x

/-- Definitional unfolding of `isBalanced`. -/
lemma isBalanced_def (σ : Equiv.Perm X) (D : WeilDivisor X) :
    IsBalanced σ D = ∀ x, coeff D (σ x) = coeff D x := rfl

/-- Pointwise characterization of `WeilDivisor.IsBalanced`. -/
@[simp, grind =]
lemma isBalanced_iff {σ : Equiv.Perm X} {D : WeilDivisor X} :
    IsBalanced σ D ↔ ∀ x, coeff D (σ x) = coeff D x := Iff.rfl

/-- A Weil divisor `D` is `σ`-balanced if and only if it is invariant under the pushforward action
`σ • D = D`. -/
theorem isBalanced_iff_smul_eq (σ : Equiv.Perm X) (D : WeilDivisor X) :
    IsBalanced σ D ↔ σ • D = D := by
  rw [isBalanced_iff, WeilDivisor.ext_iff]
  exact ⟨fun h x ↦ by simpa [coeff_smul] using (h (σ⁻¹ x)).symm,
    fun h x ↦ by simpa [coeff_smul] using (h (σ x)).symm⟩

/-- The zero Weil divisor is `σ`-balanced for every permutation `σ`. -/
lemma IsBalanced.zero (σ : Equiv.Perm X) : IsBalanced σ (0 : WeilDivisor X) :=
  fun _ ↦ rfl

/-- Sums of `σ`-balanced Weil divisors are `σ`-balanced. -/
lemma IsBalanced.add {σ : Equiv.Perm X} {D₁ D₂ : WeilDivisor X}
    (h₁ : IsBalanced σ D₁) (h₂ : IsBalanced σ D₂) : IsBalanced σ (D₁ + D₂) :=
  fun x ↦ by rw [coeff_add, coeff_add, h₁ x, h₂ x]

/-- Negations of `σ`-balanced Weil divisors are `σ`-balanced. -/
lemma IsBalanced.neg {σ : Equiv.Perm X} {D : WeilDivisor X} (h : IsBalanced σ D) :
    IsBalanced σ (-D) :=
  fun x ↦ by rw [coeff_neg, coeff_neg, h x]

/-- Differences of `σ`-balanced Weil divisors are `σ`-balanced. -/
lemma IsBalanced.sub {σ : Equiv.Perm X} {D₁ D₂ : WeilDivisor X}
    (h₁ : IsBalanced σ D₁) (h₂ : IsBalanced σ D₂) : IsBalanced σ (D₁ - D₂) :=
  fun x ↦ by rw [coeff_sub, coeff_sub, h₁ x, h₂ x]

/-- Integer multiples of `σ`-balanced Weil divisors are `σ`-balanced. -/
lemma IsBalanced.zsmul {σ : Equiv.Perm X} {D : WeilDivisor X} (n : ℤ) (h : IsBalanced σ D) :
    IsBalanced σ (n • D) :=
  fun x ↦ by rw [coeff_zsmul, coeff_zsmul, h x]

/-- The additive subgroup of `σ`-balanced Weil divisors in `WeilDivisor X`. -/
def balancedSubgroup (σ : Equiv.Perm X) : AddSubgroup (WeilDivisor X) where
  carrier := {D | IsBalanced σ D}
  zero_mem' := IsBalanced.zero σ
  add_mem' h₁ h₂ := h₁.add h₂
  neg_mem' h := h.neg

/-- Membership in `balancedSubgroup σ` is equivalent to `IsBalanced σ D`. -/
@[simp, grind =]
lemma mem_balancedSubgroup_iff {σ : Equiv.Perm X} {D : WeilDivisor X} :
    D ∈ balancedSubgroup σ ↔ IsBalanced σ D := Iff.rfl

/-- Membership in `balancedSubgroup σ` is equivalent to invariance `σ • D = D`. -/
lemma mem_balancedSubgroup_iff_smul_eq {σ : Equiv.Perm X} {D : WeilDivisor X} :
    D ∈ balancedSubgroup σ ↔ σ • D = D :=
  isBalanced_iff_smul_eq σ D

/-- The *symmetrization* additive homomorphism `D ↦ D + σ • D` on `WeilDivisor X` associated to a
permutation `σ : Equiv.Perm X`. -/
noncomputable def symmetrize (σ : Equiv.Perm X) : WeilDivisor X →+ WeilDivisor X :=
  AddMonoidHom.id (WeilDivisor X) + pushforward (σ • ·)

/-- Definitional unfolding of `WeilDivisor.symmetrize` as a sum of additive homomorphisms. -/
lemma symmetrize_def (σ : Equiv.Perm X) :
    symmetrize σ =
      AddMonoidHom.id (WeilDivisor X) + pushforward (σ • ·) :=
  rfl

/-- Evaluation of `symmetrize σ` on a Weil divisor `D`. -/
@[simp, grind =]
lemma symmetrize_apply (σ : Equiv.Perm X) (D : WeilDivisor X) :
    symmetrize σ D = D + σ • D := by
  rw [symmetrize_def, AddMonoidHom.add_apply, AddMonoidHom.id_apply, ← smul_def]

/-- Coefficientwise formula for `symmetrize σ D` at `x : X`. -/
lemma coeff_symmetrize (σ : Equiv.Perm X) (D : WeilDivisor X) (x : X) :
    coeff (symmetrize σ D) x = coeff D x + coeff D (σ⁻¹ x) := by
  rw [symmetrize_apply, coeff_add, coeff_smul, Equiv.Perm.smul_def]

/-- Symmetrizing a `σ`-balanced divisor doubles it (`symmetrize σ D = 2 • D`). -/
theorem IsBalanced.symmetrize_eq_two_smul {σ : Equiv.Perm X} {D : WeilDivisor X}
    (hD : IsBalanced σ D) : symmetrize σ D = 2 • D := by
  rw [symmetrize_apply, (isBalanced_iff_smul_eq σ D).mp hD, two_smul]

/-- If `σ` is an involution (`Function.Involutive σ`), then `symmetrize σ D` is `σ`-balanced for
every `D : WeilDivisor X`. -/
theorem isBalanced_symmetrize_of_involutive {σ : Equiv.Perm X} (hσ : Function.Involutive σ)
    (D : WeilDivisor X) : IsBalanced σ (symmetrize σ D) := by
  have hinv : ∀ x, σ⁻¹ x = σ x := fun x ↦ σ.injective (by simpa using (hσ x).symm)
  intro x
  rw [coeff_symmetrize, coeff_symmetrize, hinv (σ x), hσ x, hinv x, add_comm]

/-- For every permutation `σ : Equiv.Perm X` and divisor `D : WeilDivisor X`, the unweighted degree
of `symmetrize σ D` equals `2 * degree D`. -/
@[grind =]
theorem degree_symmetrize (σ : Equiv.Perm X) (D : WeilDivisor X) :
    degree (symmetrize σ D) = 2 * degree D := by
  rw [symmetrize_apply, degree_add, degree_smul, two_mul]

/-- **Even-degree theorem for `σ`-balanced Weil divisors.** If `σ : Equiv.Perm X` is an involution
with no fixed points in `D.support` and `D` is `σ`-balanced, then `Even (degree D)`. -/
theorem IsBalanced.even_degree_of_involutive {σ : Equiv.Perm X} (hσ : Function.Involutive σ)
    {D : WeilDivisor X} (hD : IsBalanced σ D) (hfree : ∀ x ∈ D.support, σ x ≠ x) :
    Even (degree D) := by
  have hdeg : degree D = D.sum fun _ a ↦ a := by
    rw [← weightedDegree_one_eq_degree, weightedDegree_apply]
    simp [Finsupp.sum]
  rw [hdeg]
  exact Finsupp.even_sum_of_involutive hσ D hfree hD

/-- Under an involution `σ` with no fixed points in `D.support`, `2 ∣ degree D` for every
`σ`-balanced Weil divisor `D`. -/
theorem IsBalanced.two_dvd_degree_of_involutive {σ : Equiv.Perm X} (hσ : Function.Involutive σ)
    {D : WeilDivisor X} (hD : IsBalanced σ D) (hfree : ∀ x ∈ D.support, σ x ≠ x) :
    2 ∣ degree D :=
  even_iff_two_dvd.mp (hD.even_degree_of_involutive hσ hfree)

/-- If `σ : Equiv.Perm X` is a fixed-point-free involution (`∀ x, σ x ≠ x`), then every `σ`-balanced
Weil divisor `D` has even unweighted degree. -/
theorem IsBalanced.even_degree_of_involutive_of_forall_ne {σ : Equiv.Perm X}
    (hσ : Function.Involutive σ) (hfree : ∀ x, σ x ≠ x) {D : WeilDivisor X}
    (hD : IsBalanced σ D) : Even (degree D) :=
  hD.even_degree_of_involutive hσ fun x _ ↦ hfree x

/-- If `σ : Equiv.Perm X` is a fixed-point-free involution (`∀ x, σ x ≠ x`), then `2 ∣ degree D` for
every `σ`-balanced Weil divisor `D`. -/
theorem IsBalanced.two_dvd_degree_of_involutive_of_forall_ne {σ : Equiv.Perm X}
    (hσ : Function.Involutive σ) (hfree : ∀ x, σ x ≠ x) {D : WeilDivisor X}
    (hD : IsBalanced σ D) : 2 ∣ degree D :=
  even_iff_two_dvd.mp (hD.even_degree_of_involutive_of_forall_ne hσ hfree)

end InvolutionBalanced

section Witnesses

/-- Concrete `OrderSystem ℕ ℤ` whose principal divisor at `n : ℤ` is `n • [0] - n • [1]`. -/
def natSwapOrderSystem : OrderSystem ℕ ℤ where
  ord k := if k = 0 then AddMonoidHom.id ℤ else if k = 1 then -AddMonoidHom.id ℤ else 0
  finite_support n := by
    refine (({0, 1} : Finset ℕ).finite_toSet).subset fun k hk ↦ ?_
    rw [Function.mem_support] at hk
    by_contra hnot
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hnot
    simp [hnot.1, hnot.2] at hk

/-- Principal divisor formula for `natSwapOrderSystem` at `n : ℤ`. -/
@[simp]
lemma principalDivisor_natSwapOrderSystem (n : ℤ) :
    natSwapOrderSystem.principalDivisor n = n • ofPoint (0 : ℕ) - n • ofPoint (1 : ℕ) := by
  ext k
  rw [OrderSystem.coeff_principalDivisor, coeff_sub, coeff_zsmul, coeff_zsmul]
  rcases eq_or_ne k 0 with rfl | hk0; · simp [natSwapOrderSystem]
  rcases eq_or_ne k 1 with rfl | hk1 <;> simp [natSwapOrderSystem, *]

private lemma mem_completeLinearSystem_natSwap_add_iff {A E : WeilDivisor ℕ}
    (hA0 : coeff A 0 = 0) (hA1 : coeff A 1 = 0) (hA : 0 ≤ A) :
    E ∈ natSwapOrderSystem.completeLinearSystem (ofPoint (0 : ℕ) + A) ↔
      E = ofPoint (0 : ℕ) + A ∨ E = ofPoint (1 : ℕ) + A := by
  rw [OrderSystem.mem_completeLinearSystem_iff_exists_principalDivisor]
  constructor
  · rintro ⟨hE, n, rfl⟩
    rw [principalDivisor_natSwapOrderSystem] at hE ⊢
    have h0 : 0 ≤ 1 + n := by simpa [hA0] using coeff_nonneg hE 0
    have h1 : 0 ≤ -n := by simpa [hA1] using coeff_nonneg hE 1
    obtain rfl | rfl : n = 0 ∨ n = -1 := by omega
    · left; simp
    · right; abel
  · rintro (rfl | rfl)
    · exact ⟨add_nonneg (ofPoint_nonneg 0) hA, 0, by simp⟩
    · refine ⟨add_nonneg (ofPoint_nonneg 1) hA, -1, ?_⟩
      rw [principalDivisor_natSwapOrderSystem]
      abel

/-- Under `natSwapOrderSystem`, the complete linear system of `[0]` is `{[0], [1]}`. -/
theorem completeLinearSystem_natSwap_ofPoint_zero :
    natSwapOrderSystem.completeLinearSystem (ofPoint (0 : ℕ)) =
      {ofPoint (0 : ℕ), ofPoint (1 : ℕ)} :=
  Set.ext fun E ↦ by
    simpa using mem_completeLinearSystem_natSwap_add_iff (A := 0) (E := E) rfl rfl le_rfl

/-- The complete linear system `|[0]| = {[0], [1]}` under `natSwapOrderSystem` is mobile. -/
theorem isMobileSystem_completeLinearSystem_natSwap_ofPoint_zero :
    IsMobileSystem (natSwapOrderSystem.completeLinearSystem (ofPoint (0 : ℕ))) := by
  refine ⟨(natSwapOrderSystem.isLinearSystem_completeLinearSystem_of_nonneg
    (ofPoint_nonneg 0)).isEffectiveSystem, ?_⟩
  rw [completeLinearSystem_natSwap_ofPoint_zero, fixedPart_pair]
  ext k
  rw [coeff_inf, coeff_zero]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · simp [hk0, coeff_nonneg (ofPoint_nonneg 1) k]

/-- The singleton effective system `{[0]}` on `ℕ` is not mobile (`fixedPart {[0]} = [0] ≠ 0`). -/
theorem not_isMobileSystem_singleton_ofPoint_zero :
    ¬ IsMobileSystem ({ofPoint (0 : ℕ)} : Set (WeilDivisor ℕ)) := by
  rw [isMobileSystem_iff, fixedPart_singleton]
  rintro ⟨_, h0⟩
  simpa using congrArg (fun D : WeilDivisor ℕ ↦ coeff D 0) h0

/-- The singleton `{[0] - [1]}` on `ℕ` is not an effective divisor system. -/
theorem not_isEffectiveSystem_singleton_pointDifference :
    ¬ IsEffectiveSystem ({pointDifference (0 : ℕ) 1} : Set (WeilDivisor ℕ)) :=
  fun h ↦ by simpa using coeff_nonneg (h.2 _ (Set.mem_singleton _)) 1

/-- The singleton `{[0] - [1]}` on `ℕ` is not a linear system for `[0]` under
`natSwapOrderSystem`. -/
theorem not_isLinearSystem_singleton_pointDifference :
    ¬ natSwapOrderSystem.IsLinearSystem (ofPoint (0 : ℕ))
        ({pointDifference (0 : ℕ) 1} : Set (WeilDivisor ℕ)) :=
  fun h ↦ not_isEffectiveSystem_singleton_pointDifference h.isEffectiveSystem

private lemma completeLinearSystem_natSwap_mixed :
    natSwapOrderSystem.completeLinearSystem (ofPoint (0 : ℕ) + ofPoint (2 : ℕ)) =
      {ofPoint (0 : ℕ) + ofPoint (2 : ℕ), ofPoint (1 : ℕ) + ofPoint (2 : ℕ)} :=
  Set.ext fun E ↦ by
    simpa using mem_completeLinearSystem_natSwap_add_iff (A := ofPoint 2) (E := E)
      (by simp) (by simp) (ofPoint_nonneg 2)

/-- Under `natSwapOrderSystem`, `|[0] + [2]|` has fixed part `[2]`. -/
theorem fixedPart_completeLinearSystem_natSwap_mixed :
    fixedPart (natSwapOrderSystem.completeLinearSystem (ofPoint (0 : ℕ) + ofPoint (2 : ℕ))) =
      ofPoint (2 : ℕ) := by
  rw [completeLinearSystem_natSwap_mixed, fixedPart_pair]
  ext k
  rw [coeff_inf, coeff_add, coeff_add]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · simp [hk0, coeff_nonneg (ofPoint_nonneg 1) k]

/-- Under `natSwapOrderSystem`, `[0] + [2]` has moving part `[0]` relative to `|[0] + [2]|`. -/
theorem movingPart_completeLinearSystem_natSwap_mixed :
    movingPart (ofPoint (0 : ℕ) + ofPoint (2 : ℕ))
        (natSwapOrderSystem.completeLinearSystem (ofPoint (0 : ℕ) + ofPoint (2 : ℕ))) =
      ofPoint (0 : ℕ) := by
  rw [movingPart_def, fixedPart_completeLinearSystem_natSwap_mixed, add_sub_cancel_right]

/-- Positive `[Nontrivial]` witness: there exists a mobile linear system of a nonzero divisor on
`ℕ`. -/
theorem exists_isMobileSystem_nontrivial :
    ∃ (X : Type) (_ : Nontrivial X) (S : OrderSystem X ℤ) (D : WeilDivisor X)
      (Λ : Set (WeilDivisor X)),
      D ≠ 0 ∧ S.IsLinearSystem D Λ ∧ IsMobileSystem Λ := by
  refine ⟨ℕ, inferInstance, natSwapOrderSystem, ofPoint 0,
    natSwapOrderSystem.completeLinearSystem (ofPoint 0), ?_,
    natSwapOrderSystem.isLinearSystem_completeLinearSystem_of_nonneg (ofPoint_nonneg 0),
    isMobileSystem_completeLinearSystem_natSwap_ofPoint_zero⟩
  exact fun h0 ↦ by simpa using congrArg (fun D : WeilDivisor ℕ ↦ coeff D 0) h0

/-- Negative `[Nontrivial]` witness: there exists an effective linear system on `ℕ` that is not
mobile. -/
theorem exists_not_isMobileSystem_nontrivial :
    ∃ (X : Type) (_ : Nontrivial X) (S : OrderSystem X ℤ) (D : WeilDivisor X)
      (Λ : Set (WeilDivisor X)),
      S.IsLinearSystem D Λ ∧ ¬ IsMobileSystem Λ :=
  ⟨ℕ, inferInstance, natSwapOrderSystem, ofPoint 0, {ofPoint 0},
    ⟨Set.singleton_nonempty _, Set.singleton_subset_iff.mpr
      (natSwapOrderSystem.self_mem_completeLinearSystem (ofPoint_nonneg 0))⟩,
    not_isMobileSystem_singleton_ofPoint_zero⟩

/-- `[Nontrivial]` witness of a moving-and-fixed decomposition whose moving and fixed parts are both
nonzero. -/
theorem exists_isMovingFixedDecomposition_nonzero_parts :
    ∃ (X : Type) (_ : Nontrivial X) (S : OrderSystem X ℤ) (D M Z : WeilDivisor X)
      (Λ : Set (WeilDivisor X)),
      M ≠ 0 ∧ Z ≠ 0 ∧ S.IsMovingFixedDecomposition D Λ M Z := by
  refine ⟨ℕ, inferInstance, natSwapOrderSystem, ofPoint 0 + ofPoint 2, ofPoint 0, ofPoint 2,
    natSwapOrderSystem.completeLinearSystem (ofPoint 0 + ofPoint 2), ?_, ?_, ?_⟩
  · exact fun h0 ↦ by simpa using congrArg (fun D : WeilDivisor ℕ ↦ coeff D 0) h0
  · exact fun h2 ↦ by simpa using congrArg (fun D : WeilDivisor ℕ ↦ coeff D 2) h2
  · have hlin := natSwapOrderSystem.isLinearSystem_completeLinearSystem_of_nonneg
      (add_nonneg (ofPoint_nonneg (0 : ℕ)) (ofPoint_nonneg (2 : ℕ)))
    have hdec := OrderSystem.isMovingFixedDecomposition_movingPart_fixedPart hlin
    rwa [movingPart_completeLinearSystem_natSwap_mixed,
      fixedPart_completeLinearSystem_natSwap_mixed] at hdec

/-- The affine reflection `x ↦ -1 - x` on `ℤ`, a fixed-point-free involution on an infinite
carrier. -/
def intReflectPerm : Equiv.Perm ℤ where
  toFun x := -1 - x
  invFun x := -1 - x
  left_inv x := sub_sub_cancel (-1) x
  right_inv x := sub_sub_cancel (-1) x

/-- Pointwise evaluation of `intReflectPerm`. -/
@[simp, grind =]
lemma intReflectPerm_apply (x : ℤ) : intReflectPerm x = -1 - x := rfl

/-- `intReflectPerm` is an involution (`Function.Involutive`). -/
lemma intReflectPerm_involutive : Function.Involutive intReflectPerm :=
  fun x ↦ sub_sub_cancel (-1) x

/-- `intReflectPerm` has no fixed points (`∀ x : ℤ, intReflectPerm x ≠ x`). -/
lemma intReflectPerm_ne_self (x : ℤ) : intReflectPerm x ≠ x := by rw [intReflectPerm_apply]; omega

/-- Positive `[Nontrivial]` witness for `IsBalanced`: under `intReflectPerm` on `ℤ`, `symmetrize
intReflectPerm [0] = [0] + [-1]` is nonzero, `intReflectPerm`-balanced, and has even degree `2`. -/
theorem exists_isBalanced_involutive_free_nontrivial :
    ∃ (X : Type) (_ : Nontrivial X) (σ : Equiv.Perm X) (D : WeilDivisor X),
      Function.Involutive σ ∧ (∀ x, σ x ≠ x) ∧ D ≠ 0 ∧ IsBalanced σ D ∧ degree D = 2 := by
  refine ⟨ℤ, inferInstance, intReflectPerm, symmetrize intReflectPerm (ofPoint (0 : ℤ)),
    intReflectPerm_involutive, intReflectPerm_ne_self, ?_,
    isBalanced_symmetrize_of_involutive intReflectPerm_involutive (ofPoint 0), ?_⟩
  · intro h0
    simpa [degree_symmetrize] using congrArg degree h0
  · rw [degree_symmetrize, degree_ofPoint, mul_one]

/-- Negative `[Nontrivial]` witness for `IsBalanced`: `[0]` on `ℤ` is not balanced under
`intReflectPerm`. -/
theorem exists_not_isBalanced_nontrivial :
    ∃ (X : Type) (_ : Nontrivial X) (σ : Equiv.Perm X) (D : WeilDivisor X),
      ¬ IsBalanced σ D :=
  ⟨ℤ, inferInstance, intReflectPerm, ofPoint 0, fun h ↦ by simpa using h 0⟩

/-- **Sharpness of fixed-point freeness for involution degree parity.** Under the sign involution
`Equiv.neg ℤ` (`x ↦ -x`, which fixes `0`), the point divisor `[0]` is balanced yet has odd degree
`1`. -/
theorem exists_isBalanced_involutive_not_even_degree :
    ∃ (X : Type) (_ : Nontrivial X) (σ : Equiv.Perm X) (D : WeilDivisor X),
      Function.Involutive σ ∧ IsBalanced σ D ∧ ¬ Even (degree D) := by
  refine ⟨ℤ, inferInstance, Equiv.neg ℤ, ofPoint (0 : ℤ), neg_involutive, fun x ↦ ?_, by simp⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · simp [hx0, neg_ne_zero.mpr hx0]

end Witnesses

end TauCeti.AlgebraicGeometry.WeilDivisor
