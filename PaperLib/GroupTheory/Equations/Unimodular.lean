module

public import PaperLib.GroupTheory.Equations.Nonsingular
public import PaperLib.GroupTheory.Solvable.DerivedLength

import Mathlib.Algebra.Group.Shrink
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Small.List
import Mathlib.Logic.Small.Set
import Mathlib.Tactic.Group

/-!
# Unimodular Equations over Groups and the Kervaire--Laudenbach Conjecture

A single-variable equation word `w ∈ G[x] = G ∗ F(Unit)` over a group `G` has an integer variable
exponent sum `TauCeti.GroupAlgGeom.varExponentSum w : ℤ` (agreeing with `exponentSum w ()`)
obtained by killing the coefficient group `G` and summing the signed exponents of the variable `x`.
When `varExponentSum w = ±1`, the singleton system `fun _ : Unit ↦ w` is unimodular in the sense of
`TauCeti.GroupAlgGeom.IsUnimodular` (`PaperLib.GroupTheory.Equations.Nonsingular`).

This module develops four reusable foundations over `PaperLib.GroupTheory.Equations.Nonsingular`
and `PaperLib.GroupTheory.Solvable.DerivedLength`:

1. **Single-variable exponent sum and unimodularity API**: `TauCeti.GroupAlgGeom.varExponentSumHom`,
   `TauCeti.GroupAlgGeom.varExponentSumAddHom`, `TauCeti.GroupAlgGeom.varExponentSum`,
   `varExponentSum_eq_exponentSum`, `isUnimodular_unit_iff_varExponentSum`,
   `isUnimodular_unit_iff_natAbs`, and single-variable closure lemmas (`IsUnimodular.unit_inv`,
   `IsUnimodular.unit_map`, `IsUnimodular.unit_conj`, `IsUnimodular.unit_inl_mul`,
   `IsUnimodular.unit_mul_inl`, `isUnimodular_unit_inr_of`, `isUnimodular_unit_inr_of_inv`).
2. **Solvability in overgroups of given or bounded derived length**:
   `TauCeti.GroupAlgGeom.IsSolvableInOvergroupOfDerivedLength` and
   `TauCeti.GroupAlgGeom.IsSolvableInOvergroupOfDerivedLengthLe`, monotonicity, universal
   obstruction criteria (`not_isSolvableInOvergroupOfDerivedLength_of_forall_not`,
   `not_isSolvableInOvergroupOfDerivedLengthLe_of_forall_not`), and universe-polymorphic
   cardinality reduction via `Shrink` on generated subgroups
   (`exists_same_universe_overgroup`, `exists_same_universe_overgroup_of_derivedLengthLe`,
   `forall_not_mem_V_of_not_isSolvableInOvergroup`,
   `forall_not_mem_V_of_not_isSolvableInOvergroupOfDerivedLengthLe`,
   `not_isSolvableInOvergroupOfDerivedLength_of_forall_ulift`,
   `not_isSolvableInOvergroupOfDerivedLengthLe_of_forall_ulift`).
3. **Abelian unimodular solvability**: over any commutative group `G`, evaluation factors as
   `eval (.id G) (fun _ ↦ x) w = x ^ varExponentSum w * eval (.id G) (fun _ ↦ 1) w`
   (`eval_eq_zpow_mul_eval_one_of_isMulCommutative`), yielding an explicit solution in `G` itself
   for every unimodular word (`exists_sol_of_isUnimodular_of_isMulCommutative`,
   `isSolvableInOvergroupOfDerivedLengthLe_one_of_isUnimodular_of_isMulCommutative`).
4. **The Kervaire--Laudenbach Conjecture and concrete witnesses**: the canonical open-conjecture
   predicate `TauCeti.GroupAlgGeom.KervaireLaudenbachConjecture` (Kervaire 1965, Laudenbach 1974),
   its overgroup characterization (`kervaireLaudenbachConjecture_iff_exists_overgroup`), and
   positive/negative witnesses (`isUnimodular_witness_example`,
   `not_isUnimodular_sq_mul_inv_four`, `not_isUnimodular_sq_mul_inv_zmod_four`,
   `not_isUnimodular_sq_mul_inv`, `not_isUnimodular_conj_mul`).

## Main declarations

* `TauCeti.GroupAlgGeom.varExponentSumHom`, `TauCeti.GroupAlgGeom.varExponentSumAddHom`,
  `TauCeti.GroupAlgGeom.varExponentSum`, `TauCeti.GroupAlgGeom.varExponentSum_def`,
  `TauCeti.GroupAlgGeom.varExponentSum_eq_exponentSum`,
  `TauCeti.GroupAlgGeom.varExponentSum_inl`, `TauCeti.GroupAlgGeom.varExponentSum_inr`,
  `TauCeti.GroupAlgGeom.varExponentSum_inr_eq_freeGroupUnitEquivInt`,
  `TauCeti.GroupAlgGeom.varExponentSum_inr_of`, `TauCeti.GroupAlgGeom.varExponentSum_one`,
  `TauCeti.GroupAlgGeom.varExponentSum_mul`, `TauCeti.GroupAlgGeom.varExponentSum_inv`,
  `TauCeti.GroupAlgGeom.varExponentSum_div`, `TauCeti.GroupAlgGeom.varExponentSum_pow`,
  `TauCeti.GroupAlgGeom.varExponentSum_zpow`, `TauCeti.GroupAlgGeom.varExponentSum_map`
* `TauCeti.GroupAlgGeom.isUnimodular_unit_iff_varExponentSum`,
  `TauCeti.GroupAlgGeom.isUnimodular_unit_iff_natAbs`,
  `TauCeti.GroupAlgGeom.IsUnimodular.unit_inv`, `TauCeti.GroupAlgGeom.IsUnimodular.unit_map`,
  `TauCeti.GroupAlgGeom.IsUnimodular.unit_conj`, `TauCeti.GroupAlgGeom.IsUnimodular.unit_inl_mul`,
  `TauCeti.GroupAlgGeom.IsUnimodular.unit_mul_inl`,
  `TauCeti.GroupAlgGeom.isUnimodular_unit_inr_of`,
  `TauCeti.GroupAlgGeom.isUnimodular_unit_inr_of_inv`
* `TauCeti.GroupAlgGeom.IsSolvableInOvergroupOfDerivedLength`,
  `TauCeti.GroupAlgGeom.isSolvableInOvergroupOfDerivedLength_def`,
  `TauCeti.GroupAlgGeom.isSolvableInOvergroupOfDerivedLength_iff`,
  `TauCeti.GroupAlgGeom.IsSolvableInOvergroupOfDerivedLengthLe`,
  `TauCeti.GroupAlgGeom.isSolvableInOvergroupOfDerivedLengthLe_def`,
  `TauCeti.GroupAlgGeom.isSolvableInOvergroupOfDerivedLengthLe_iff`,
  `TauCeti.GroupAlgGeom.IsSolvableInOvergroupOfDerivedLength.isSolvableInOvergroup`,
  `TauCeti.GroupAlgGeom.IsSolvableInOvergroupOfDerivedLengthLe.isSolvableInOvergroup`,
  `IsSolvableInOvergroupOfDerivedLength.isSolvableInOvergroupOfDerivedLengthLe`,
  `TauCeti.GroupAlgGeom.IsSolvableInOvergroupOfDerivedLength.mono`,
  `TauCeti.GroupAlgGeom.IsSolvableInOvergroupOfDerivedLengthLe.mono`,
  `TauCeti.GroupAlgGeom.IsSolvableInOvergroupOfDerivedLengthLe.mono_derivedLength`,
  `TauCeti.GroupAlgGeom.isSolvableInOvergroupOfDerivedLengthLe_iff_exists_le`,
  `TauCeti.GroupAlgGeom.isSolvableInOvergroupOfDerivedLengthLe_empty`,
  `TauCeti.GroupAlgGeom.subsingleton_of_isSolvableInOvergroupOfDerivedLength_zero`,
  `TauCeti.GroupAlgGeom.not_isSolvableInOvergroupOfDerivedLength_of_forall_not`,
  `TauCeti.GroupAlgGeom.not_isSolvableInOvergroupOfDerivedLengthLe_of_forall_not`,
  `TauCeti.GroupAlgGeom.exists_same_universe_overgroup`,
  `TauCeti.GroupAlgGeom.exists_same_universe_overgroup_of_derivedLengthLe`,
  `TauCeti.GroupAlgGeom.forall_not_mem_V_of_not_isSolvableInOvergroup`,
  `TauCeti.GroupAlgGeom.forall_not_mem_V_of_not_isSolvableInOvergroupOfDerivedLengthLe`,
  `TauCeti.GroupAlgGeom.not_isSolvableInOvergroupOfDerivedLength_of_forall_ulift`,
  `TauCeti.GroupAlgGeom.not_isSolvableInOvergroupOfDerivedLengthLe_of_forall_ulift`
* `TauCeti.GroupAlgGeom.eval_inr_eq_zpow_varExponentSum`,
  `TauCeti.GroupAlgGeom.eval_eq_zpow_mul_eval_one_of_isMulCommutative_hom`,
  `TauCeti.GroupAlgGeom.eval_eq_zpow_mul_eval_one_of_isMulCommutative`,
  `TauCeti.GroupAlgGeom.exists_sol_of_isUnimodular_of_isMulCommutative`,
  `isSolvableInOvergroupOfDerivedLengthLe_one_of_isUnimodular_of_isMulCommutative`
* `TauCeti.GroupAlgGeom.KervaireLaudenbachConjecture`,
  `TauCeti.GroupAlgGeom.kervaireLaudenbachConjecture_def`,
  `TauCeti.GroupAlgGeom.kervaireLaudenbachConjecture_iff`,
  `TauCeti.GroupAlgGeom.kervaireLaudenbachConjecture_iff_exists_overgroup`,
  `TauCeti.GroupAlgGeom.kervaireLaudenbachConjecture_of_forall_exists_overgroup`
* `TauCeti.GroupAlgGeom.isUnimodular_witness_example`,
  `TauCeti.GroupAlgGeom.isUnimodular_witness_freeGroup_fin_two`,
  `TauCeti.GroupAlgGeom.exists_sol_witness_multiplicative_int`,
  `TauCeti.GroupAlgGeom.not_isUnimodular_sq_mul_inv_four`,
  `TauCeti.GroupAlgGeom.not_isUnimodular_sq_mul_inv_zmod_four`,
  `TauCeti.GroupAlgGeom.not_isUnimodular_sq_mul_inv`,
  `TauCeti.GroupAlgGeom.not_isUnimodular_conj_mul`,
  `TauCeti.GroupAlgGeom.not_isSolvableInOvergroupOfDerivedLengthLe_conj_zmod_four`
-/

@[expose] public section

open Monoid.Coprod Subgroup

universe u v

namespace TauCeti.GroupAlgGeom

/-! ### 1. Variable Exponent Sum and Unimodular Words -/

section VariableExponentSum

/-- Multiplicative variable-exponent homomorphism `G[x] →* Multiplicative ℤ` sending all
coefficients in `G` to `1` and the single variable `()` to `Multiplicative.ofAdd 1`. -/
def varExponentSumHom {G : Type*} [Group G] : GX G Unit →* Multiplicative ℤ :=
  Monoid.Coprod.lift (1 : G →* Multiplicative ℤ)
    (FreeGroup.lift fun _ : Unit ↦ Multiplicative.ofAdd (1 : ℤ))

/-- Additive variable-exponent homomorphism `Additive (G[x]) →+ ℤ` associated to
`TauCeti.GroupAlgGeom.varExponentSumHom`. -/
def varExponentSumAddHom {G : Type*} [Group G] : Additive (GX G Unit) →+ ℤ :=
  varExponentSumHom.toAdditiveLeft

/-- The variable exponent sum `ε_x : G[x] → ℤ` of a single-variable equation word `w ∈ G[x]`,
sending coefficients in `G` to `0` and summing the signed exponents of the variable `x`. -/
def varExponentSum {G : Type*} [Group G] (w : GX G Unit) : ℤ :=
  Multiplicative.toAdd (varExponentSumHom w)

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.varExponentSum`. -/
theorem varExponentSum_def {G : Type*} [Group G] (w : GX G Unit) :
    varExponentSum w =
      Multiplicative.toAdd (Monoid.Coprod.lift (1 : G →* Multiplicative ℤ)
        (FreeGroup.lift fun _ : Unit ↦ Multiplicative.ofAdd (1 : ℤ)) w) :=
  rfl

@[simp, grind =]
theorem varExponentSum_one {G : Type*} [Group G] :
    varExponentSum (1 : GX G Unit) = 0 := by
  simp [varExponentSum]

@[simp, grind =]
theorem varExponentSum_mul {G : Type*} [Group G] (w₁ w₂ : GX G Unit) :
    varExponentSum (w₁ * w₂) = varExponentSum w₁ + varExponentSum w₂ := by
  simp [varExponentSum]

@[simp, grind =]
theorem varExponentSum_inv {G : Type*} [Group G] (w : GX G Unit) :
    varExponentSum w⁻¹ = -varExponentSum w := by
  simp [varExponentSum]

@[simp, grind =]
theorem varExponentSum_div {G : Type*} [Group G] (w₁ w₂ : GX G Unit) :
    varExponentSum (w₁ / w₂) = varExponentSum w₁ - varExponentSum w₂ := by
  simp [div_eq_mul_inv, sub_eq_add_neg]

@[simp, grind =]
theorem varExponentSum_pow {G : Type*} [Group G] (w : GX G Unit) (n : ℕ) :
    varExponentSum (w ^ n) = (n : ℤ) * varExponentSum w := by
  simp [varExponentSum]

@[simp, grind =]
theorem varExponentSum_zpow {G : Type*} [Group G] (w : GX G Unit) (n : ℤ) :
    varExponentSum (w ^ n) = n * varExponentSum w := by
  simp [varExponentSum]

@[simp, grind =]
theorem varExponentSum_inl {G : Type*} [Group G] (g : G) :
    varExponentSum (inl g : GX G Unit) = 0 := by
  simp [varExponentSum, varExponentSumHom]

@[simp, grind =]
theorem varExponentSum_inr {G : Type*} [Group G] (u : FreeGroup Unit) :
    varExponentSum (inr u : GX G Unit) = (FreeGroup.map (fun _ : Unit ↦ (1 : ℤ)) u).sum := by
  induction u using FreeGroup.induction_on with
  | one => simp
  | of _ => simp [varExponentSum, varExponentSumHom]
  | inv_of _ _ =>
    rw [map_inv, varExponentSum_inv]
    simp [varExponentSum, varExponentSumHom]
  | mul x y hx hy =>
    rw [map_mul, varExponentSum_mul, hx, hy, map_mul, FreeGroup.sum.map_mul]

/-- Agreement of `TauCeti.GroupAlgGeom.varExponentSum` on variable words with
`FreeGroup.freeGroupUnitEquivInt`. -/
theorem varExponentSum_inr_eq_freeGroupUnitEquivInt {G : Type*} [Group G] (u : FreeGroup Unit) :
    varExponentSum (inr u : GX G Unit) = FreeGroup.freeGroupUnitEquivInt u := by
  rw [varExponentSum_inr]
  rfl

@[grind =]
theorem varExponentSum_inr_of {G : Type*} [Group G] :
    varExponentSum (inr (FreeGroup.of ()) : GX G Unit) = 1 := by
  simp

/-- Pushing coefficients forward along a group homomorphism `f : G →* H` preserves
`TauCeti.GroupAlgGeom.varExponentSum`. -/
theorem varExponentSum_map {G H : Type*} [Group G] [Group H] (f : G →* H) (w : GX G Unit) :
    varExponentSum (Monoid.Coprod.map f (.id _) w) = varExponentSum w := by
  have hcomp : (varExponentSumHom (G := H)).comp (Monoid.Coprod.map f (.id _)) =
      varExponentSumHom (G := G) := by
    refine Monoid.Coprod.hom_ext ?_ ?_
    · ext g
      simp [varExponentSumHom]
    · apply FreeGroup.ext_hom
      intro u
      simp [varExponentSumHom]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hcomp w)

/-- Agreement of `TauCeti.GroupAlgGeom.varExponentSum` with `TauCeti.GroupAlgGeom.exponentSum`
evaluated at `()`. -/
theorem varExponentSum_eq_exponentSum {G : Type*} [Group G] (w : GX G Unit) :
    varExponentSum w = exponentSum w () := by
  induction w using Monoid.Coprod.induction_on with
  | inl g => simp
  | inr u =>
    induction u using FreeGroup.induction_on with
    | one => simp
    | of x =>
      cases x
      simp
    | inv_of x _ =>
      cases x
      rw [map_inv (inr : FreeGroup Unit →* GX G Unit), varExponentSum_inv, exponentSum_inv]
      simp
    | mul u₁ u₂ ih₁ ih₂ =>
      rw [map_mul (inr : FreeGroup Unit →* GX G Unit), varExponentSum_mul, exponentSum_mul,
        Finsupp.add_apply, ih₁, ih₂]
  | mul w₁ w₂ ih₁ ih₂ =>
    rw [varExponentSum_mul, exponentSum_mul, Finsupp.add_apply, ih₁, ih₂]

/-- A single-variable word `w ∈ G[x]` defines a unimodular singleton system
`fun _ : Unit ↦ w` if and only if `varExponentSum w = 1 ∨ varExponentSum w = -1`. -/
theorem isUnimodular_unit_iff_varExponentSum {G : Type*} [Group G] (w : GX G Unit) :
    IsUnimodular (fun _ : Unit ↦ w) ↔ varExponentSum w = 1 ∨ varExponentSum w = -1 := by
  rw [isUnimodular_unit_iff, varExponentSum_eq_exponentSum]

/-- A single-variable word `w ∈ G[x]` defines a unimodular singleton system
`fun _ : Unit ↦ w` if and only if `(varExponentSum w).natAbs = 1`. -/
theorem isUnimodular_unit_iff_natAbs {G : Type*} [Group G] (w : GX G Unit) :
    IsUnimodular (fun _ : Unit ↦ w) ↔ (varExponentSum w).natAbs = 1 := by
  rw [isUnimodular_unit_iff_varExponentSum, Int.natAbs_eq_iff]
  norm_num

/-- Inversion preserves single-variable unimodularity. -/
theorem IsUnimodular.unit_inv {G : Type*} [Group G] {w : GX G Unit}
    (hw : IsUnimodular (fun _ : Unit ↦ w)) :
    IsUnimodular (fun _ : Unit ↦ w⁻¹) := by
  rw [isUnimodular_unit_iff_varExponentSum] at hw ⊢
  rcases hw with h | h <;> simp [h]

/-- Pushing coefficients forward along a group homomorphism preserves single-variable
unimodularity. -/
theorem IsUnimodular.unit_map {G H : Type*} [Group G] [Group H] (f : G →* H) {w : GX G Unit}
    (hw : IsUnimodular (fun _ : Unit ↦ w)) :
    IsUnimodular (fun _ : Unit ↦ Monoid.Coprod.map f (.id _) w) := by
  rw [isUnimodular_unit_iff_varExponentSum, varExponentSum_map]
  rwa [isUnimodular_unit_iff_varExponentSum] at hw

/-- Conjugation in `G[x]` preserves single-variable unimodularity. -/
theorem IsUnimodular.unit_conj {G : Type*} [Group G] {w : GX G Unit}
    (hw : IsUnimodular (fun _ : Unit ↦ w)) (u : GX G Unit) :
    IsUnimodular (fun _ : Unit ↦ u * w * u⁻¹) := by
  simpa [isUnimodular_unit_iff_varExponentSum] using hw

/-- Left multiplication by a coefficient `inl g` preserves single-variable unimodularity. -/
theorem IsUnimodular.unit_inl_mul {G : Type*} [Group G] {w : GX G Unit}
    (hw : IsUnimodular (fun _ : Unit ↦ w)) (g : G) :
    IsUnimodular (fun _ : Unit ↦ inl g * w) := by
  simpa [isUnimodular_unit_iff_varExponentSum] using hw

/-- Right multiplication by a coefficient `inl g` preserves single-variable unimodularity. -/
theorem IsUnimodular.unit_mul_inl {G : Type*} [Group G] {w : GX G Unit}
    (hw : IsUnimodular (fun _ : Unit ↦ w)) (g : G) :
    IsUnimodular (fun _ : Unit ↦ w * inl g) := by
  simpa [isUnimodular_unit_iff_varExponentSum] using hw

/-- The generator word `x` is unimodular. -/
theorem isUnimodular_unit_inr_of {G : Type*} [Group G] :
    IsUnimodular (fun _ : Unit ↦ (inr (FreeGroup.of ()) : GX G Unit)) := by
  rw [isUnimodular_unit_iff_varExponentSum]
  simp

/-- The inverse generator word `x⁻¹` is unimodular. -/
theorem isUnimodular_unit_inr_of_inv {G : Type*} [Group G] :
    IsUnimodular (fun _ : Unit ↦ (inr (FreeGroup.of ()) : GX G Unit)⁻¹) := by
  rw [isUnimodular_unit_iff_varExponentSum]
  simp

end VariableExponentSum

/-! ### 2. Solvability in Overgroups of Given or Bounded Derived Length -/

section SolvableOvergroupDerivedLength

section SameUniverse

variable {G : Type u} [Group G] {X : Type u}

/-- A system of formal equations `S ⊆ G[X]` is solvable in a solvable overgroup of derived length
`n` if `G` embeds via an injective group homomorphism `ι : G →* H` into a solvable group `H` in
the same universe with `Group.derivedLength H = n` carrying a solution `v ∈ V ι S`. -/
def IsSolvableInOvergroupOfDerivedLength (S : Set (GX G X)) (n : ℕ) : Prop :=
  ∃ (H : Type u) (_ : Group H) (ι : G →* H) (v : X → H),
    Function.Injective ι ∧ Group.IsSolvable H ∧ Group.derivedLength H = n ∧ v ∈ V ι S

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.IsSolvableInOvergroupOfDerivedLength`. -/
theorem isSolvableInOvergroupOfDerivedLength_def (S : Set (GX G X)) (n : ℕ) :
    IsSolvableInOvergroupOfDerivedLength S n =
      ∃ (H : Type u) (_ : Group H) (ι : G →* H) (v : X → H),
        Function.Injective ι ∧ Group.IsSolvable H ∧ Group.derivedLength H = n ∧ v ∈ V ι S :=
  rfl

@[simp, grind =]
theorem isSolvableInOvergroupOfDerivedLength_iff {S : Set (GX G X)} {n : ℕ} :
    IsSolvableInOvergroupOfDerivedLength S n ↔
      ∃ (H : Type u) (_ : Group H) (ι : G →* H) (v : X → H),
        Function.Injective ι ∧ Group.IsSolvable H ∧ Group.derivedLength H = n ∧ v ∈ V ι S :=
  Iff.rfl

/-- A system of formal equations `S ⊆ G[X]` is solvable in a solvable overgroup of derived length
at most `n` if `G` embeds via an injective group homomorphism `ι : G →* H` into a solvable group
`H` in the same universe with `Group.derivedLength H ≤ n` carrying a solution `v ∈ V ι S`. -/
def IsSolvableInOvergroupOfDerivedLengthLe (S : Set (GX G X)) (n : ℕ) : Prop :=
  ∃ (H : Type u) (_ : Group H) (ι : G →* H) (v : X → H),
    Function.Injective ι ∧ Group.IsSolvable H ∧ Group.derivedLength H ≤ n ∧ v ∈ V ι S

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.IsSolvableInOvergroupOfDerivedLengthLe`. -/
theorem isSolvableInOvergroupOfDerivedLengthLe_def (S : Set (GX G X)) (n : ℕ) :
    IsSolvableInOvergroupOfDerivedLengthLe S n =
      ∃ (H : Type u) (_ : Group H) (ι : G →* H) (v : X → H),
        Function.Injective ι ∧ Group.IsSolvable H ∧ Group.derivedLength H ≤ n ∧ v ∈ V ι S :=
  rfl

@[simp, grind =]
theorem isSolvableInOvergroupOfDerivedLengthLe_iff {S : Set (GX G X)} {n : ℕ} :
    IsSolvableInOvergroupOfDerivedLengthLe S n ↔
      ∃ (H : Type u) (_ : Group H) (ι : G →* H) (v : X → H),
        Function.Injective ι ∧ Group.IsSolvable H ∧ Group.derivedLength H ≤ n ∧ v ∈ V ι S :=
  Iff.rfl

/-- Solvability in an overgroup of derived length `n` implies solvability in an overgroup. -/
theorem IsSolvableInOvergroupOfDerivedLength.isSolvableInOvergroup {S : Set (GX G X)} {n : ℕ}
    (h : IsSolvableInOvergroupOfDerivedLength S n) : IsSolvableInOvergroup S := by
  rw [isSolvableInOvergroup_iff]
  obtain ⟨H, instH, ι, v, hι, _, _, hv⟩ := h
  exact ⟨H, instH, ι, v, hι, hv⟩

/-- Solvability in an overgroup of derived length at most `n` implies solvability in an
overgroup. -/
theorem IsSolvableInOvergroupOfDerivedLengthLe.isSolvableInOvergroup {S : Set (GX G X)} {n : ℕ}
    (h : IsSolvableInOvergroupOfDerivedLengthLe S n) : IsSolvableInOvergroup S := by
  rw [isSolvableInOvergroup_iff]
  obtain ⟨H, instH, ι, v, hι, _, _, hv⟩ := h
  exact ⟨H, instH, ι, v, hι, hv⟩

/-- Solvability in an overgroup of exact derived length `n` implies solvability in an overgroup
of derived length at most `n`. -/
theorem IsSolvableInOvergroupOfDerivedLength.isSolvableInOvergroupOfDerivedLengthLe
    {S : Set (GX G X)} {n : ℕ} (h : IsSolvableInOvergroupOfDerivedLength S n) :
    IsSolvableInOvergroupOfDerivedLengthLe S n := by
  obtain ⟨H, instH, ι, v, hι, hsol, hlen, hv⟩ := h
  exact ⟨H, instH, ι, v, hι, hsol, hlen.le, hv⟩

/-- Solvability in an overgroup of exact derived length `n` passes to subsystems. -/
theorem IsSolvableInOvergroupOfDerivedLength.mono {S T : Set (GX G X)} (hST : S ⊆ T) {n : ℕ}
    (hT : IsSolvableInOvergroupOfDerivedLength T n) :
    IsSolvableInOvergroupOfDerivedLength S n := by
  obtain ⟨H, instH, ι, v, hι, hsol, hlen, hv⟩ := hT
  exact ⟨H, instH, ι, v, hι, hsol, hlen, V_antitone ι hST hv⟩

/-- Solvability in an overgroup of derived length at most `n` passes to subsystems. -/
theorem IsSolvableInOvergroupOfDerivedLengthLe.mono {S T : Set (GX G X)} (hST : S ⊆ T) {n : ℕ}
    (hT : IsSolvableInOvergroupOfDerivedLengthLe T n) :
    IsSolvableInOvergroupOfDerivedLengthLe S n := by
  obtain ⟨H, instH, ι, v, hι, hsol, hlen, hv⟩ := hT
  exact ⟨H, instH, ι, v, hι, hsol, hlen, V_antitone ι hST hv⟩

/-- Solvability in an overgroup of derived length at most `m` is monotone in the derived-length
bound `m ≤ n`. -/
theorem IsSolvableInOvergroupOfDerivedLengthLe.mono_derivedLength {S : Set (GX G X)} {m n : ℕ}
    (hmn : m ≤ n) (hm : IsSolvableInOvergroupOfDerivedLengthLe S m) :
    IsSolvableInOvergroupOfDerivedLengthLe S n := by
  obtain ⟨H, instH, ι, v, hι, hsol, hlen, hv⟩ := hm
  exact ⟨H, instH, ι, v, hι, hsol, hlen.trans hmn, hv⟩

/-- Solvability in an overgroup of derived length at most `n` is equivalent to solvability in an
overgroup of exact derived length `m` for some `m ≤ n`. -/
theorem isSolvableInOvergroupOfDerivedLengthLe_iff_exists_le {S : Set (GX G X)} {n : ℕ} :
    IsSolvableInOvergroupOfDerivedLengthLe S n ↔
      ∃ m ≤ n, IsSolvableInOvergroupOfDerivedLength S m := by
  refine ⟨fun ⟨H, instH, ι, v, hι, hsol, hlen, hv⟩ ↦
      ⟨Group.derivedLength H, hlen, H, instH, ι, v, hι, hsol, rfl, hv⟩,
    fun ⟨_, hmn, hm⟩ ↦ hm.isSolvableInOvergroupOfDerivedLengthLe.mono_derivedLength hmn⟩

/-- When `G` is solvable with `Group.derivedLength G ≤ n`, the empty system over `G` is solvable
in `G` itself as an overgroup of derived length at most `n`. -/
theorem isSolvableInOvergroupOfDerivedLengthLe_empty [Group.IsSolvable G] {n : ℕ}
    (hn : Group.derivedLength G ≤ n) :
    IsSolvableInOvergroupOfDerivedLengthLe (∅ : Set (GX G X)) n :=
  ⟨G, inferInstance, .id G, fun _ ↦ 1, Function.injective_id, inferInstance, hn, by simp⟩

/-- If a system `S ⊆ G[X]` is solvable in an overgroup of derived length `0`, then `G` is a
subsingleton. -/
theorem subsingleton_of_isSolvableInOvergroupOfDerivedLength_zero {S : Set (GX G X)}
    (h : IsSolvableInOvergroupOfDerivedLength S 0) : Subsingleton G := by
  obtain ⟨_, _, ι, _, hι, _, hlen, _⟩ := h
  have hH : Subsingleton _ := Group.derivedLength_eq_zero_iff.mp hlen
  exact hι.subsingleton

/-- Obstruction criterion for exact derived length `n`: if no injective homomorphism `ι : G →* H`
into a solvable group `H` of derived length `n` admits a solution of `S`, then
`¬ IsSolvableInOvergroupOfDerivedLength S n`. -/
theorem not_isSolvableInOvergroupOfDerivedLength_of_forall_not {S : Set (GX G X)} {n : ℕ}
    (h : ∀ (H : Type u) [Group H] (ι : G →* H) (v : X → H),
      Function.Injective ι → Group.IsSolvable H → Group.derivedLength H = n → v ∉ V ι S) :
    ¬ IsSolvableInOvergroupOfDerivedLength S n := by
  rintro ⟨H, instH, ι, v, hι, hsol, hlen, hv⟩
  exact h H ι v hι hsol hlen hv

/-- Obstruction criterion for bounded derived length `≤ n`: if no injective homomorphism
`ι : G →* H` into a solvable group `H` of derived length at most `n` admits a solution of `S`,
then `¬ IsSolvableInOvergroupOfDerivedLengthLe S n`. -/
theorem not_isSolvableInOvergroupOfDerivedLengthLe_of_forall_not {S : Set (GX G X)} {n : ℕ}
    (h : ∀ (H : Type u) [Group H] (ι : G →* H) (v : X → H),
      Function.Injective ι → Group.IsSolvable H → Group.derivedLength H ≤ n → v ∉ V ι S) :
    ¬ IsSolvableInOvergroupOfDerivedLengthLe S n := by
  rintro ⟨H, instH, ι, v, hι, hsol, hlen, hv⟩
  exact h H ι v hι hsol hlen hv

end SameUniverse

section UniverseTransfer

private theorem exists_shrink_subgroup_overgroup {G : Type u} [Group G] {X : Type u}
    {S : Set (GX G X)} {H : Type v} [Group H] (ι : G →* H) (val : X → H)
    (hι : Function.Injective ι) (hval : val ∈ V ι S) :
    ∃ (H' : Type u) (_ : Group H') (_ : H' ≃* Subgroup.closure (Set.range ι ∪ Set.range val))
      (ι' : G →* H') (val' : X → H'),
      Function.Injective ι' ∧ val' ∈ V ι' S := by
  let s : Set H := Set.range ι ∪ Set.range val
  let H₀ : Subgroup H := Subgroup.closure s
  have hmk_surj : Function.Surjective (@FreeGroup.mk s) := fun x ↦
    Quot.inductionOn x fun L ↦ ⟨L, rfl⟩
  have hFG_small : Small.{u} (FreeGroup s) := small_of_surjective hmk_surj
  let φ : FreeGroup s →* H₀ := (FreeGroup.lift ((↑) : s → H)).codRestrict H₀ fun x ↦
    FreeGroup.range_lift_le (by simp [H₀]) ⟨x, rfl⟩
  have hφ_surj : Function.Surjective φ := fun ⟨y, hy⟩ ↦ by
    have hy' : y ∈ (FreeGroup.lift ((↑) : s → H)).range := by
      rwa [FreeGroup.range_lift_eq_closure, Subtype.range_coe]
    obtain ⟨x, hx⟩ := hy'
    exact ⟨x, Subtype.ext hx⟩
  have hH₀_small : Small.{u} H₀ := small_of_surjective hφ_surj
  let H' : Type u := Shrink.{u} H₀
  let e : H' ≃* H₀ := Shrink.mulEquiv
  let ι₀ : G →* H₀ := ι.codRestrict H₀ fun g ↦ Subgroup.subset_closure (Or.inl ⟨g, rfl⟩)
  let ι' : G →* H' := e.symm.toMonoidHom.comp ι₀
  let val' : X → H' := fun x ↦ e.symm ⟨val x, Subgroup.subset_closure (Or.inr ⟨x, rfl⟩)⟩
  let ψ : H' →* H := H₀.subtype.comp e.toMonoidHom
  have hψ_inj : Function.Injective ψ := H₀.subtype_injective.comp e.injective
  have hψι : ψ.comp ι' = ι := by
    ext g
    simp [ψ, ι', ι₀]
  have hψval : ψ ∘ val' = val := by
    funext x
    simp [ψ, val']
  refine ⟨H', inferInstance, e, ι', val', ?_, mem_V.mpr fun w hw ↦ hψ_inj ?_⟩
  · intro g₁ g₂ hg
    apply hι
    calc ι g₁ = ψ (ι' g₁) := (DFunLike.congr_fun hψι g₁).symm
      _ = ψ (ι' g₂) := congrArg ψ hg
      _ = ι g₂ := DFunLike.congr_fun hψι g₂
  · rw [map_one, ← MonoidHom.comp_apply, MonoidHom.comp_eval, hψι, hψval]
    exact mem_V.mp hval w hw

/-- Downward universe reduction for overgroup solvability: if `S ⊆ G[X]` is solvable over an
injective homomorphism `ι : G →* H` into a group `H` in any universe `v`, then `S` is solvable in
an overgroup in the same universe `u` as `G` and `X` (via `Shrink` on the subgroup generated by
`Set.range ι ∪ Set.range val`). -/
theorem exists_same_universe_overgroup {G : Type u} [Group G] {X : Type u} {S : Set (GX G X)}
    (h : ∃ (H : Type v) (_ : Group H) (ι : G →* H) (val : X → H),
      Function.Injective ι ∧ val ∈ V ι S) :
    IsSolvableInOvergroup S := by
  rw [isSolvableInOvergroup_iff]
  obtain ⟨H, _, ι, val, hι, hval⟩ := h
  obtain ⟨H', instH', _, ι', val', hι', hval'⟩ := exists_shrink_subgroup_overgroup ι val hι hval
  exact ⟨H', instH', ι', val', hι', hval'⟩

/-- Downward universe reduction for bounded-derived-length overgroup solvability: if `S ⊆ G[X]` is
solvable over an injective homomorphism `ι : G →* H` into a solvable group `H` in any universe `v`
with `Group.derivedLength H ≤ n`, then `IsSolvableInOvergroupOfDerivedLengthLe S n` holds in the
universe `u` of `G` and `X`. -/
theorem exists_same_universe_overgroup_of_derivedLengthLe {G : Type u} [Group G] {X : Type u}
    {S : Set (GX G X)} {n : ℕ}
    (h : ∃ (H : Type v) (_ : Group H) (ι : G →* H) (val : X → H),
      Function.Injective ι ∧ Group.IsSolvable H ∧ Group.derivedLength H ≤ n ∧ val ∈ V ι S) :
    IsSolvableInOvergroupOfDerivedLengthLe S n := by
  obtain ⟨H, _, ι, val, hι, _, hlen, hval⟩ := h
  obtain ⟨H', instH', e, ι', val', hι', hval'⟩ := exists_shrink_subgroup_overgroup ι val hι hval
  have hsolH' : Group.IsSolvable H' :=
    Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  have hlenH' : Group.derivedLength H' ≤ n :=
    e.derivedLength_eq.le.trans ((Group.derivedLength_subgroup_le _).trans hlen)
  exact ⟨H', instH', ι', val', hι', hsolH', hlenH', hval'⟩

/-- Arbitrary-universe transfer of overgroup non-solvability: if `¬ IsSolvableInOvergroup S`, then
no group `H` in any universe `v` receiving `G` injectively admits a solution of `S`. -/
theorem forall_not_mem_V_of_not_isSolvableInOvergroup {G : Type u} [Group G] {X : Type u}
    {S : Set (GX G X)} (h : ¬ IsSolvableInOvergroup S)
    (H : Type v) [Group H] (ι : G →* H) (val : X → H) (hι : Function.Injective ι) :
    val ∉ V ι S := fun hval ↦
  h (exists_same_universe_overgroup ⟨H, inferInstance, ι, val, hι, hval⟩)

/-- Arbitrary-universe transfer of bounded-derived-length non-solvability: if
`¬ IsSolvableInOvergroupOfDerivedLengthLe S n`, then no solvable group `H` in any universe `v` with
`Group.derivedLength H ≤ n` receiving `G` injectively admits a solution of `S`. -/
theorem forall_not_mem_V_of_not_isSolvableInOvergroupOfDerivedLengthLe {G : Type u} [Group G]
    {X : Type u} {S : Set (GX G X)} {n : ℕ} (h : ¬ IsSolvableInOvergroupOfDerivedLengthLe S n)
    (H : Type v) [Group H] (ι : G →* H) (val : X → H) (hι : Function.Injective ι)
    (hsol : Group.IsSolvable H) (hlen : Group.derivedLength H ≤ n) :
    val ∉ V ι S := fun hval ↦
  h (exists_same_universe_overgroup_of_derivedLengthLe
    ⟨H, inferInstance, ι, val, hι, hsol, hlen, hval⟩)

/-- Upward universe obstruction criterion for exact derived length `n`: if no group `H` in
`Type (max u v)` of derived length `n` admits an injective embedding of `G` solving `S`, then
`¬ IsSolvableInOvergroupOfDerivedLength S n`. -/
theorem not_isSolvableInOvergroupOfDerivedLength_of_forall_ulift {G : Type u} [Group G]
    {X : Type u} {S : Set (GX G X)} {n : ℕ}
    (h : ∀ (H : Type (max u v)) [Group H] (ι : G →* H) (val : X → H),
      Function.Injective ι → Group.IsSolvable H → Group.derivedLength H = n → val ∉ V ι S) :
    ¬ IsSolvableInOvergroupOfDerivedLength S n := by
  rintro ⟨H, _, ι, val, hι, _, hlen, hval⟩
  let e : ULift.{v} H ≃* H := MulEquiv.ulift
  let ι' : G →* ULift.{v} H := e.symm.toMonoidHom.comp ι
  let val' : X → ULift.{v} H := fun x ↦ e.symm (val x)
  have hsol' : Group.IsSolvable (ULift.{v} H) :=
    Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  have hlen' : Group.derivedLength (ULift.{v} H) = n := e.derivedLength_eq.trans hlen
  refine h (ULift.{v} H) ι' val' (e.symm.injective.comp hι) hsol' hlen' (mem_V.mpr fun w hw ↦ ?_)
  apply e.injective
  rw [map_one, ← MulEquiv.coe_toMonoidHom, ← MonoidHom.comp_apply, MonoidHom.comp_eval]
  have h1 : e.toMonoidHom.comp ι' = ι := by
    ext g
    simp [ι']
  have h2 : e.toMonoidHom ∘ val' = val := by
    funext x
    simp [val']
  rw [h1, h2]
  exact mem_V.mp hval w hw

/-- Upward universe obstruction criterion for bounded derived length `≤ n`: if no group `H` in
`Type (max u v)` of derived length at most `n` admits an injective embedding of `G` solving `S`,
then `¬ IsSolvableInOvergroupOfDerivedLengthLe S n`. -/
theorem not_isSolvableInOvergroupOfDerivedLengthLe_of_forall_ulift {G : Type u} [Group G]
    {X : Type u} {S : Set (GX G X)} {n : ℕ}
    (h : ∀ (H : Type (max u v)) [Group H] (ι : G →* H) (val : X → H),
      Function.Injective ι → Group.IsSolvable H → Group.derivedLength H ≤ n → val ∉ V ι S) :
    ¬ IsSolvableInOvergroupOfDerivedLengthLe S n := by
  rw [isSolvableInOvergroupOfDerivedLengthLe_iff_exists_le]
  rintro ⟨m, hmn, hm⟩
  exact not_isSolvableInOvergroupOfDerivedLength_of_forall_ulift.{u, v}
    (fun H _ ι val hι hsol hlen ↦ h H ι val hι hsol (hlen.le.trans hmn)) hm

end UniverseTransfer

end SolvableOvergroupDerivedLength

/-! ### 3. Abelian Unimodular Solvability -/

section AbelianUnimodular

/-- Evaluating a pure variable word `inr u` (`u : FreeGroup Unit`) at a constant value `x : H`
yields `x ^ varExponentSum (inr u)` in any group `H`. -/
theorem eval_inr_eq_zpow_varExponentSum {G H : Type*} [Group G] [Group H] (ι : G →* H) (x : H)
    (u : FreeGroup Unit) :
    eval ι (fun _ ↦ x) (inr u : GX G Unit) = x ^ varExponentSum (inr u : GX G Unit) := by
  induction u using FreeGroup.induction_on with
  | one => simp
  | of _ => simp
  | inv_of _ _ => simp
  | mul u₁ u₂ ih₁ ih₂ =>
    rw [map_mul, map_mul, ih₁, ih₂, ← zpow_add]
    simp

/-- Over a commutative target group `H`, evaluating a single-variable word `w ∈ G[x]` at `x : H`
factors as `x ^ varExponentSum w * eval ι (fun _ ↦ 1) w`. -/
theorem eval_eq_zpow_mul_eval_one_of_isMulCommutative_hom {G H : Type*} [Group G] [Group H]
    [IsMulCommutative H] (ι : G →* H) (x : H) (w : GX G Unit) :
    eval ι (fun _ ↦ x) w = x ^ varExponentSum w * eval ι (fun _ ↦ 1) w := by
  induction w using Monoid.Coprod.induction_on with
  | inl g => simp
  | inr u =>
    rw [eval_inr_eq_zpow_varExponentSum ι x u, eval_inr_eq_zpow_varExponentSum ι 1 u, one_zpow,
      mul_one]
  | mul w₁ w₂ ih₁ ih₂ =>
    rw [map_mul, ih₁, ih₂, map_mul, varExponentSum_mul, zpow_add]
    calc (x ^ varExponentSum w₁ * eval ι (fun _ ↦ 1) w₁) *
          (x ^ varExponentSum w₂ * eval ι (fun _ ↦ 1) w₂)
        = x ^ varExponentSum w₁ * (eval ι (fun _ ↦ 1) w₁ * x ^ varExponentSum w₂) *
            eval ι (fun _ ↦ 1) w₂ := by group
      _ = x ^ varExponentSum w₁ * (x ^ varExponentSum w₂ * eval ι (fun _ ↦ 1) w₁) *
            eval ι (fun _ ↦ 1) w₂ := by rw [mul_comm' (eval ι (fun _ ↦ 1) w₁)]
      _ = (x ^ varExponentSum w₁ * x ^ varExponentSum w₂) *
            (eval ι (fun _ ↦ 1) w₁ * eval ι (fun _ ↦ 1) w₂) := by group

/-- Over a commutative group `G`, evaluating a single-variable word `w ∈ G[x]` at `x : G` factors
as `x ^ varExponentSum w * eval (.id G) (fun _ ↦ 1) w`. -/
theorem eval_eq_zpow_mul_eval_one_of_isMulCommutative {G : Type*} [Group G] [IsMulCommutative G]
    (x : G) (w : GX G Unit) :
    eval (.id G) (fun _ ↦ x) w = x ^ varExponentSum w * eval (.id G) (fun _ ↦ 1) w :=
  eval_eq_zpow_mul_eval_one_of_isMulCommutative_hom (.id G) x w

/-- Every unimodular equation `w = 1` over a commutative group `G` admits an explicit solution
inside `G` itself: `(eval (.id G) (fun _ ↦ 1) w)⁻¹` when `varExponentSum w = 1`, and
`eval (.id G) (fun _ ↦ 1) w` when `varExponentSum w = -1`. -/
theorem exists_sol_of_isUnimodular_of_isMulCommutative {G : Type*} [Group G] [IsMulCommutative G]
    {w : GX G Unit} (hw : IsUnimodular (fun _ : Unit ↦ w)) :
    ∃ x : G, eval (.id G) (fun _ ↦ x) w = 1 := by
  rw [isUnimodular_unit_iff_varExponentSum] at hw
  rcases hw with hpos | hneg
  · refine ⟨(eval (.id G) (fun _ ↦ 1) w)⁻¹, ?_⟩
    rw [eval_eq_zpow_mul_eval_one_of_isMulCommutative, hpos, zpow_one, inv_mul_cancel]
  · refine ⟨eval (.id G) (fun _ ↦ 1) w, ?_⟩
    rw [eval_eq_zpow_mul_eval_one_of_isMulCommutative, hneg, zpow_neg_one, inv_mul_cancel]

/-- Every unimodular equation over a commutative group `G` is solvable in an overgroup of derived
length at most `1` (namely `G` itself). -/
theorem isSolvableInOvergroupOfDerivedLengthLe_one_of_isUnimodular_of_isMulCommutative
    {G : Type u} [Group G] [IsMulCommutative G] {w : GX G Unit}
    (hw : IsUnimodular (fun _ : Unit ↦ w)) :
    IsSolvableInOvergroupOfDerivedLengthLe
      {Monoid.Coprod.map (.id G)
        (FreeGroup.map (⟨fun _ ↦ (), fun _ ↦ PUnit.unit, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
          PUnit.{u + 1} ≃ Unit).symm) w} 1 := by
  obtain ⟨x, hx⟩ := exists_sol_of_isUnimodular_of_isMulCommutative hw
  refine ⟨G, inferInstance, .id G, fun _ ↦ x, Function.injective_id, inferInstance,
    Group.derivedLength_le_one_iff_isMulCommutative.mpr inferInstance, mem_V.mpr fun s hs ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hs, eval_map]
  exact hx

end AbelianUnimodular

/-! ### 4. The Kervaire--Laudenbach Conjecture and Concrete Witnesses -/

section KervaireLaudenbach

/-- **The Kervaire--Laudenbach Conjecture** (Kervaire 1965, Laudenbach 1974): every single-variable
unimodular equation `w = 1` over an arbitrary group `G` (`IsUnimodular (fun _ : Unit ↦ w)`) is
solvable in some overgroup of `G`. -/
def KervaireLaudenbachConjecture : Prop :=
  ∀ (G : Type u) [Group G] (w : GX G Unit), IsUnimodular (fun _ : Unit ↦ w) →
    IsSolvableInOvergroup
      {Monoid.Coprod.map (.id G)
        (FreeGroup.map (⟨fun _ ↦ (), fun _ ↦ PUnit.unit, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
          PUnit.{u + 1} ≃ Unit).symm) w}

/-- Definitional unfolding of `TauCeti.GroupAlgGeom.KervaireLaudenbachConjecture`. -/
theorem kervaireLaudenbachConjecture_def :
    KervaireLaudenbachConjecture.{u} =
      ∀ (G : Type u) [Group G] (w : GX G Unit), IsUnimodular (fun _ : Unit ↦ w) →
        IsSolvableInOvergroup
          {Monoid.Coprod.map (.id G)
            (FreeGroup.map (⟨fun _ ↦ (), fun _ ↦ PUnit.unit, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
              PUnit.{u + 1} ≃ Unit).symm) w} :=
  rfl

@[simp, grind =]
theorem kervaireLaudenbachConjecture_iff :
    KervaireLaudenbachConjecture.{u} ↔
      ∀ (G : Type u) [Group G] (w : GX G Unit), IsUnimodular (fun _ : Unit ↦ w) →
        IsSolvableInOvergroup
          {Monoid.Coprod.map (.id G)
            (FreeGroup.map (⟨fun _ ↦ (), fun _ ↦ PUnit.unit, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
              PUnit.{u + 1} ≃ Unit).symm) w} :=
  Iff.rfl

/-- Elementary overgroup-element formulation of `TauCeti.GroupAlgGeom.KervaireLaudenbachConjecture`:
for every group `G` and every unimodular word `w ∈ G[x]`, there exist a group `H`, an injective
homomorphism `ι : G →* H`, and an element `x : H` with `eval ι (fun _ ↦ x) w = 1`. -/
theorem kervaireLaudenbachConjecture_iff_exists_overgroup :
    KervaireLaudenbachConjecture.{u} ↔
      ∀ (G : Type u) [Group G] (w : GX G Unit), IsUnimodular (fun _ : Unit ↦ w) →
        ∃ (H : Type u) (_ : Group H) (ι : G →* H) (x : H),
          Function.Injective ι ∧ eval ι (fun _ ↦ x) w = 1 := by
  rw [kervaireLaudenbachConjecture_iff]
  refine forall₄_congr fun G _ w _ ↦ ?_
  rw [isSolvableInOvergroup_iff]
  constructor
  · rintro ⟨H, instH, ι, val, hι, hval⟩
    refine ⟨H, instH, ι, val PUnit.unit, hι, ?_⟩
    have h1 := mem_V.mp hval _ rfl
    have hcomp : (val ∘ (⟨fun _ ↦ (), fun _ ↦ PUnit.unit, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        PUnit.{u + 1} ≃ Unit).symm) = fun _ ↦ val PUnit.unit := rfl
    rw [eval_map, MonoidHom.comp_id, hcomp] at h1
    exact h1
  · rintro ⟨H, instH, ι, x, hι, hx⟩
    refine ⟨H, instH, ι, fun _ ↦ x, hι, mem_V.mpr fun s hs ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hs, eval_map]
    exact hx

/-- To establish `KervaireLaudenbachConjecture.{u}`, it suffices to find an overgroup `H` in any
universe `v` solving each unimodular equation `w ∈ G[x]`. -/
theorem kervaireLaudenbachConjecture_of_forall_exists_overgroup
    (h : ∀ (G : Type u) [Group G] (w : GX G Unit), IsUnimodular (fun _ : Unit ↦ w) →
      ∃ (H : Type v) (_ : Group H) (ι : G →* H) (x : H),
        Function.Injective ι ∧ eval ι (fun _ ↦ x) w = 1) :
    KervaireLaudenbachConjecture.{u} := by
  rw [kervaireLaudenbachConjecture_iff]
  intro G _ w hw
  obtain ⟨H, instH, ι, x, hι, hx⟩ := h G w hw
  refine exists_same_universe_overgroup ⟨H, instH, ι, fun _ ↦ x, hι, mem_V.mpr fun s hs ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hs, eval_map]
  exact hx

end KervaireLaudenbach

section ConcreteWitnesses

/-- Concrete mixed-exponent unimodular witnesses in `G[x]`: `a x² b x⁻¹` has variable exponent sum
`1`, and `a x b x⁻¹ c x⁻¹` has variable exponent sum `-1`. -/
theorem isUnimodular_witness_example {G : Type*} [Group G] (a b c : G) :
    IsUnimodular (fun _ : Unit ↦ (inl a : GX G Unit) * inr (FreeGroup.of ()) ^ 2 * inl b *
      (inr (FreeGroup.of ()))⁻¹) ∧
    IsUnimodular (fun _ : Unit ↦ (inl a : GX G Unit) * inr (FreeGroup.of ()) * inl b *
      (inr (FreeGroup.of ()))⁻¹ * inl c * (inr (FreeGroup.of ()))⁻¹) := by
  simp [-isUnimodular_iff, isUnimodular_unit_iff_varExponentSum]

/-- The pure-variable word `x² (x⁴)⁻¹` has variable exponent sum `-2`, so it is not unimodular. -/
theorem not_isUnimodular_sq_mul_inv_four {G : Type*} [Group G] :
    ¬ IsUnimodular (fun _ : Unit ↦ (inr (FreeGroup.of ()) : GX G Unit) ^ 2 *
      ((inr (FreeGroup.of ())) ^ 4)⁻¹) := by
  simp [-isUnimodular_iff, isUnimodular_unit_iff_varExponentSum]

/-- Over `Multiplicative (ZMod 4)`, the root word `x² a⁻¹` (`a = ofAdd 1`) has variable exponent
sum `2`, so it is not unimodular (even though it is solvable in an overgroup). -/
theorem not_isUnimodular_sq_mul_inv_zmod_four :
    ¬ IsUnimodular (fun _ : Unit ↦ (inr (FreeGroup.of ()) : GX (Multiplicative (ZMod 4)) Unit) ^ 2 *
      (inl (Multiplicative.ofAdd (1 : ZMod 4)))⁻¹) := by
  simp [-isUnimodular_iff, isUnimodular_unit_iff_varExponentSum]

/-- For any group `G` and `g : G`, the square-root word `x² g⁻¹` has variable exponent sum `2`, so
it is not unimodular. -/
theorem not_isUnimodular_sq_mul_inv {G : Type*} [Group G] (g : G) :
    ¬ IsUnimodular (fun _ : Unit ↦ (inr (FreeGroup.of ()) : GX G Unit) ^ 2 * (inl g)⁻¹) := by
  simp [-isUnimodular_iff, isUnimodular_unit_iff_varExponentSum]

/-- For any group `G` and `g₁, g₂ : G`, the conjugacy equation word `x g₁ x⁻¹ g₂⁻¹` has variable
exponent sum `0`, so it is not unimodular. -/
theorem not_isUnimodular_conj_mul {G : Type*} [Group G] (g₁ g₂ : G) :
    ¬ IsUnimodular (fun _ : Unit ↦ (inr (FreeGroup.of ()) : GX G Unit) * inl g₁ *
      (inr (FreeGroup.of ()))⁻¹ * (inl g₂)⁻¹) := by
  simp [-isUnimodular_iff, isUnimodular_unit_iff_varExponentSum]

/-- Non-abelian benchmark witness over `FreeGroup (Fin 2)`: the mixed-exponent word `a x² b x⁻¹`
is unimodular with variable exponent sum `1`. -/
theorem isUnimodular_witness_freeGroup_fin_two :
    let a : FreeGroup (Fin 2) := FreeGroup.of 0
    let b : FreeGroup (Fin 2) := FreeGroup.of 1
    let w : GX (FreeGroup (Fin 2)) Unit :=
      inl a * inr (FreeGroup.of ()) ^ 2 * inl b * (inr (FreeGroup.of ()))⁻¹
    varExponentSum w = 1 ∧ IsUnimodular (fun _ : Unit ↦ w) := by
  simp [-isUnimodular_iff, isUnimodular_unit_iff_varExponentSum]

/-- Abelian benchmark witness over `Multiplicative ℤ`: for `a = ofAdd 3` and `b = ofAdd (-5)`,
the unimodular word `a x² b x⁻¹` has explicit solution `x = ofAdd 2`. -/
theorem exists_sol_witness_multiplicative_int :
    let a : Multiplicative ℤ := Multiplicative.ofAdd 3
    let b : Multiplicative ℤ := Multiplicative.ofAdd (-5)
    let w : GX (Multiplicative ℤ) Unit :=
      inl a * inr (FreeGroup.of ()) ^ 2 * inl b * (inr (FreeGroup.of ()))⁻¹
    eval (.id (Multiplicative ℤ)) (fun _ ↦ Multiplicative.ofAdd 2) w = 1 := by
  simp only [Int.reduceNeg, ofAdd_neg, map_inv, map_mul, eval_inl, MonoidHom.id_apply, map_pow,
    eval_inr, FreeGroup.lift_apply_of]
  decide

/-- Over `Multiplicative (ZMod 4)`, the conjugacy equation `x a x⁻¹ = a²` (`a = ofAdd 1`) is
neither unimodular nor solvable in any solvable overgroup of derived length at most `n`. -/
theorem not_isSolvableInOvergroupOfDerivedLengthLe_conj_zmod_four (n : ℕ) :
    ¬ IsSolvableInOvergroupOfDerivedLengthLe
      {conjEquationWord (Multiplicative.ofAdd (1 : ZMod 4))
        (Multiplicative.ofAdd (2 : ZMod 4))} n :=
  fun h ↦ not_isSolvableInOvergroup_conjEquationWord_zmod_four h.isSolvableInOvergroup

end ConcreteWitnesses

end TauCeti.GroupAlgGeom
