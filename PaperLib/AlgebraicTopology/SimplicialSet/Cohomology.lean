module

public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.SingleObj

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic

/-!
# Simplicial Cochains, Normalized Cohomology, and the Algebraic Fundamental Group

This module develops explicit simplex-valued simplicial cochains, normalized cochains and
cohomology, the nerve characterization of simplicial maps into `nerve (SingleObj G)`, and the
algebraic fundamental group `SSet.pi1 X` with its adjunction to `nerve (SingleObj G)`.

## Main declarations

* `SSet.Cochain`, `SSet.coboundary`, `SSet.coboundary_coboundary`, `SSet.cochainPullback`:
  simplex-valued simplicial cochains `X _⦋n⦌ → A`, the alternating-face coboundary homomorphism
  satisfying `d ∘ d = 0`, and contravariant pullback along morphisms of simplicial sets.
* `SSet.cocycleSubgroup`, `SSet.coboundarySubgroup`, `SSet.coboundaryRangeInCocycle`,
  `SSet.Cohomology`, `SSet.cohomologyMk`, `SSet.cohomologyPullback`:
  cocycles, coboundaries, explicit quotient cohomology groups `Hⁿ(X; A)`, and functorial pullback.
* `SSet.IsNormalizedCochain`, `SSet.isNormalizedCochain_iff_sigma`,
  `SSet.isNormalizedCochain_two_iff`, `SSet.isNormalizedCochain_coboundary`,
  `SSet.normalizedCochainSubgroup`, `SSet.normalizedCocycleSubgroup`,
  `SSet.normalizedCoboundarySubgroup`, `SSet.NormalizedCohomology`,
  `SSet.normalizedCohomologyPullback`:
  normalized cochains vanishing on degenerate simplices, stability under coboundary, and normalized
  cohomology groups.
* `SSet.nerveHomEquiv`, `SSet.nerveHomMulOppositeEquiv`, `SSet.nerveHomMultiplicativeEquiv`:
  bijective characterization of morphisms `X ⟶ nerve (SingleObj G)` via normalized `1`-simplicial
  edge assignments satisfying the `SingleObj` composition identity `f (X.δ 0 τ) * f (X.δ 2 τ) =
  f (X.δ 1 τ)`, its `MulOpposite` dual `f (X.δ 2 τ) * f (X.δ 0 τ) = f (X.δ 1 τ)`, and the
  identification with normalized `1`-cocycles for `Multiplicative A`.
* `SSet.pi1`, `SSet.pi1.of`, `SSet.pi1.of_σ_zero`, `SSet.pi1.of_δ_zero_mul_δ_two`,
  `SSet.pi1.map`, `SSet.pi1NerveAdjunctionEquiv`, `SSet.pi1NerveSingleObjEquiv`,
  `SSet.instNontrivialPi1NerveSingleObjInt`, `SSet.instNontrivialCohomologyOneNerveZModTwo`:
  the algebraic fundamental group `π₁(X)` presented on `X _⦋1⦌`, the canonical adjunction
  `(SSet.pi1 X →* G) ≃ (X ⟶ nerve (SingleObj G))`, functoriality, recovery
  `SSet.pi1 (nerve (SingleObj G)) ≃* G`, and nontrivial witnesses.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v

namespace SSet

section Cochains

/-- The type of simplicial `n`-cochains on a simplicial set `X` with values in `A`, defined as
functions `X _⦋n⦌ → A`. -/
abbrev Cochain (X : SSet.{u}) (A : Type v) (n : ℕ) : Type max u v := X _⦋n⦌ → A

section Coboundary

variable {X : SSet.{u}} {A : Type v} [AddCommGroup A]

/-- The simplicial coboundary homomorphism `dⁿ : Cochain X A n →+ Cochain X A (n + 1)` given by
the alternating sum over codimension-`1` faces,
`coboundary c σ = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • c (X.δ i σ)`. -/
def coboundary {n : ℕ} : Cochain X A n →+ Cochain X A (n + 1) where
  toFun c σ := ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • c (X.δ i σ)
  map_zero' := by funext σ; simp
  map_add' c₁ c₂ := by funext σ; simp [Finset.sum_add_distrib]

lemma coboundary_def {n : ℕ} (c : Cochain X A n) :
    coboundary c = fun σ ↦ ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • c (X.δ i σ) := rfl

@[simp, grind =]
lemma coboundary_apply {n : ℕ} (c : Cochain X A n) (σ : X _⦋n + 1⦌) :
    coboundary c σ = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • c (X.δ i σ) := rfl

/-- Explicit expansion of the degree-`0` coboundary on an edge `e : X _⦋1⦌`. -/
lemma coboundary_zero_apply (c : Cochain X A 0) (e : X _⦋1⦌) :
    coboundary c e = c (X.δ 0 e) - c (X.δ 1 e) := by
  simp [coboundary_apply, Fin.sum_univ_two, sub_eq_add_neg]

/-- Explicit expansion of the degree-`1` coboundary on a `2`-simplex `τ : X _⦋2⦌`. -/
lemma coboundary_one_apply (c : Cochain X A 1) (τ : X _⦋2⦌) :
    coboundary c τ = c (X.δ 0 τ) - c (X.δ 1 τ) + c (X.δ 2 τ) := by
  simp [coboundary_apply, Fin.sum_univ_three, sub_eq_add_neg]

/-- The simplicial coboundary squares to zero: `coboundary (coboundary c) = 0`. -/
@[simp]
theorem coboundary_coboundary {n : ℕ} (c : Cochain X A n) :
    coboundary (coboundary c) = 0 := by
  let X' : SSet.{max u v} := SSet.uliftFunctor.{v, u}.obj X
  let k := ULift.{max u v} ℤ
  let M : ModuleCat.{max u v} k := ModuleCat.of k (ULift.{u, v} A)
  let c' : X' _⦋n⦌ → M := fun x ↦ ULift.up (c x.down)
  let φ := (TauCeti.cochainValuesEquiv k M X' n).symm c'
  have hcomp :
      (X'.chainComplex (ModuleCat.of k k)).d (n + 2) (n + 1) ≫
        ((X'.chainComplex (ModuleCat.of k k)).d (n + 1) n ≫ φ) = 0 := by
    rw [← Category.assoc, HomologicalComplex.d_comp_d, Limits.zero_comp]
  funext σ
  let σ' : X' _⦋n + 2⦌ := ULift.up σ
  have hval :
      TauCeti.cochainValuesEquiv k M X' (n + 2)
        ((X'.chainComplex (ModuleCat.of k k)).d (n + 2) (n + 1) ≫
          ((X'.chainComplex (ModuleCat.of k k)).d (n + 1) n ≫ φ)) σ' = 0 := by
    rw [hcomp, map_zero]; rfl
  rw [TauCeti.cochainValuesEquiv_d] at hval
  simp only [TauCeti.cochainValuesEquiv_d, φ, LinearEquiv.apply_symm_apply] at hval
  let downHom : ULift.{u, v} A →+ A :=
    { toFun := ULift.down, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hdown := congrArg downHom hval
  simp only [map_sum, map_zsmul, map_zero, downHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    c', σ'] at hdown
  exact hdown

/-- Contravariant pullback of simplicial `n`-cochains along a morphism `f : X ⟶ Y`. -/
def cochainPullback {Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    Cochain Y A n →+ Cochain X A n where
  toFun c σ := c (f.app (op ⦋n⦌) σ)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma cochainPullback_def {Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) (c : Cochain Y A n) :
    cochainPullback f n c = fun σ ↦ c (f.app (op ⦋n⦌) σ) := rfl

@[simp, grind =]
lemma cochainPullback_apply {Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ)
    (c : Cochain Y A n) (σ : X _⦋n⦌) :
    cochainPullback f n c σ = c (f.app (op ⦋n⦌) σ) := rfl

lemma cochainPullback_comp {Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (c : Cochain Z A n) :
    cochainPullback (f ≫ g) n c = cochainPullback f n (cochainPullback g n c) := rfl

/-- Cochain pullback commutes with the simplicial coboundary. -/
@[simp]
lemma cochainPullback_coboundary {Y : SSet.{u}} (f : X ⟶ Y) {n : ℕ} (c : Cochain Y A n) :
    cochainPullback f (n + 1) (coboundary c) = coboundary (cochainPullback f n c) := by
  funext σ
  simp [cochainPullback_apply, coboundary_apply, SSet.δ_naturality_apply]

end Coboundary

section CohomologyDefs

@[simp]
lemma cochainPullback_id (X : SSet.{u}) (A : Type v) [AddCommGroup A] (n : ℕ) :
    cochainPullback (A := A) (𝟙 X) n = AddMonoidHom.id _ := rfl

/-- The subgroup of simplicial `n`-cocycles on `X` with coefficients in `A`. -/
def cocycleSubgroup (X : SSet.{u}) (A : Type v) [AddCommGroup A] (n : ℕ) :
    AddSubgroup (Cochain X A n) :=
  (coboundary (X := X) (A := A) (n := n)).ker

lemma cocycleSubgroup_def (X : SSet.{u}) (A : Type v) [AddCommGroup A] (n : ℕ) :
    cocycleSubgroup X A n = (coboundary (X := X) (A := A) (n := n)).ker := rfl

@[simp, grind =]
lemma mem_cocycleSubgroup_iff {X : SSet.{u}} {A : Type v} [AddCommGroup A] {n : ℕ}
    {c : Cochain X A n} : c ∈ cocycleSubgroup X A n ↔ coboundary c = 0 := Iff.rfl

/-- Every coboundary is a cocycle. -/
lemma coboundary_mem_cocycleSubgroup {X : SSet.{u}} {A : Type v} [AddCommGroup A] {n : ℕ}
    (c : Cochain X A n) : coboundary c ∈ cocycleSubgroup X A (n + 1) :=
  coboundary_coboundary c

/-- The subgroup of simplicial `n`-coboundaries on `X` with coefficients in `A` (`⊥` in degree `0`,
and the range of `coboundary` in degree `n + 1`). -/
def coboundarySubgroup (X : SSet.{u}) (A : Type v) [AddCommGroup A] :
    (n : ℕ) → AddSubgroup (Cochain X A n)
  | 0 => ⊥
  | n + 1 => (coboundary (X := X) (A := A) (n := n)).range

@[simp]
lemma coboundarySubgroup_zero (X : SSet.{u}) (A : Type v) [AddCommGroup A] :
    coboundarySubgroup X A 0 = ⊥ := rfl

@[simp]
lemma coboundarySubgroup_succ (X : SSet.{u}) (A : Type v) [AddCommGroup A] (n : ℕ) :
    coboundarySubgroup X A (n + 1) = (coboundary (X := X) (A := A) (n := n)).range := rfl

lemma mem_coboundarySubgroup_succ_iff {X : SSet.{u}} {A : Type v} [AddCommGroup A] {n : ℕ}
    {c : Cochain X A (n + 1)} :
    c ∈ coboundarySubgroup X A (n + 1) ↔ ∃ b : Cochain X A n, coboundary b = c := Iff.rfl

lemma coboundarySubgroup_le_cocycleSubgroup (X : SSet.{u}) (A : Type v) [AddCommGroup A] :
    ∀ n : ℕ, coboundarySubgroup X A n ≤ cocycleSubgroup X A n
  | 0 => bot_le
  | _ + 1 => fun _ ⟨b, hb⟩ ↦ hb ▸ coboundary_mem_cocycleSubgroup b

/-- The subgroup of `cocycleSubgroup X A n` consisting of coboundaries. -/
def coboundaryRangeInCocycle (X : SSet.{u}) (A : Type v) [AddCommGroup A] (n : ℕ) :
    AddSubgroup (cocycleSubgroup X A n) :=
  (coboundarySubgroup X A n).comap (cocycleSubgroup X A n).subtype

lemma mem_coboundaryRangeInCocycle_iff {X : SSet.{u}} {A : Type v} [AddCommGroup A] {n : ℕ}
    (c : cocycleSubgroup X A n) :
    c ∈ coboundaryRangeInCocycle X A n ↔ (c : Cochain X A n) ∈ coboundarySubgroup X A n := Iff.rfl

/-- The `n`-th simplicial cohomology group `Hⁿ(X; A)` of `X` with coefficients in `A`, defined as
the quotient of `n`-cocycles by `n`-coboundaries. -/
def Cohomology (X : SSet.{u}) (A : Type v) [AddCommGroup A] (n : ℕ) : Type max u v :=
  cocycleSubgroup X A n ⧸ coboundaryRangeInCocycle X A n

instance instAddCommGroupCohomology (X : SSet.{u}) (A : Type v) [AddCommGroup A] (n : ℕ) :
    AddCommGroup (Cohomology X A n) :=
  QuotientAddGroup.Quotient.addCommGroup _

/-- The cohomology class `[c] ∈ Cohomology X A n` of a cocycle `c : cocycleSubgroup X A n`. -/
def cohomologyMk {X : SSet.{u}} {A : Type v} [AddCommGroup A] {n : ℕ} :
    cocycleSubgroup X A n →+ Cohomology X A n :=
  QuotientAddGroup.mk' (coboundaryRangeInCocycle X A n)

lemma cohomologyMk_surjective {X : SSet.{u}} {A : Type v} [AddCommGroup A] (n : ℕ) :
    Function.Surjective (cohomologyMk (X := X) (A := A) (n := n)) :=
  QuotientAddGroup.mk'_surjective _

lemma cohomologyMk_eq_zero_iff {X : SSet.{u}} {A : Type v} [AddCommGroup A] {n : ℕ}
    (c : cocycleSubgroup X A n) :
    cohomologyMk c = 0 ↔ (c : Cochain X A n) ∈ coboundarySubgroup X A n :=
  QuotientAddGroup.eq_zero_iff c

lemma cohomologyMk_eq_iff {X : SSet.{u}} {A : Type v} [AddCommGroup A] {n : ℕ}
    (c₁ c₂ : cocycleSubgroup X A n) :
    cohomologyMk c₁ = cohomologyMk c₂ ↔
      ((c₁ : Cochain X A n) - c₂) ∈ coboundarySubgroup X A n := by
  rw [← sub_eq_zero, ← map_sub, cohomologyMk_eq_zero_iff]; rfl

/-- Pullback of cocycles along a morphism of simplicial sets `f : X ⟶ Y`. -/
def cocyclePullback {X Y : SSet.{u}} {A : Type v} [AddCommGroup A] (f : X ⟶ Y) (n : ℕ) :
    cocycleSubgroup Y A n →+ cocycleSubgroup X A n where
  toFun c := ⟨cochainPullback f n c.1, by
    rw [mem_cocycleSubgroup_iff, ← cochainPullback_coboundary, c.2, map_zero]⟩
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

@[simp]
lemma coe_cocyclePullback_apply {X Y : SSet.{u}} {A : Type v} [AddCommGroup A] (f : X ⟶ Y)
    (n : ℕ) (c : cocycleSubgroup Y A n) :
    ((cocyclePullback f n c : cocycleSubgroup X A n) : Cochain X A n) =
      cochainPullback f n c.1 := rfl

/-- The contravariant homomorphism `f* : Cohomology Y A n →+ Cohomology X A n` induced on
simplicial cohomology by `f : X ⟶ Y`. -/
def cohomologyPullback {X Y : SSet.{u}} {A : Type v} [AddCommGroup A] (f : X ⟶ Y) (n : ℕ) :
    Cohomology Y A n →+ Cohomology X A n :=
  QuotientAddGroup.map (coboundaryRangeInCocycle Y A n) (coboundaryRangeInCocycle X A n)
    (cocyclePullback f n) (by
      cases n with
      | zero =>
          intro c hc
          rw [mem_coboundaryRangeInCocycle_iff, coboundarySubgroup_zero, AddSubgroup.mem_bot] at hc
          change cochainPullback f 0 c.1 ∈ coboundarySubgroup X A 0
          rw [hc, map_zero]; exact zero_mem _
      | succ n =>
          rintro c ⟨b, hb⟩
          exact ⟨cochainPullback f n b, by rw [← cochainPullback_coboundary, hb]; rfl⟩)

@[simp]
lemma cohomologyPullback_mk {X Y : SSet.{u}} {A : Type v} [AddCommGroup A] (f : X ⟶ Y) (n : ℕ)
    (c : cocycleSubgroup Y A n) :
    cohomologyPullback f n (cohomologyMk c) = cohomologyMk (cocyclePullback f n c) := rfl

@[simp]
lemma cohomologyPullback_id (X : SSet.{u}) (A : Type v) [AddCommGroup A] (n : ℕ) :
    cohomologyPullback (A := A) (𝟙 X) n = AddMonoidHom.id _ := by
  ext x; obtain ⟨c, rfl⟩ := cohomologyMk_surjective (X := X) (A := A) n x; rfl

lemma cohomologyPullback_comp {X Y Z : SSet.{u}} {A : Type v} [AddCommGroup A]
    (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (x : Cohomology Z A n) :
    cohomologyPullback (f ≫ g) n x = cohomologyPullback f n (cohomologyPullback g n x) := by
  obtain ⟨c, rfl⟩ := cohomologyMk_surjective (X := Z) (A := A) n x; rfl

end CohomologyDefs

section Normalized

/-- A simplicial `n`-cochain `c : Cochain X A n` is *normalized* if it vanishes on every degenerate
`n`-simplex of `X`. -/
def IsNormalizedCochain {X : SSet.{u}} {A : Type v} [AddCommGroup A] {n : ℕ}
    (c : Cochain X A n) : Prop :=
  ∀ σ ∈ X.degenerate n, c σ = 0

lemma isNormalizedCochain_def {X : SSet.{u}} {A : Type v} [AddCommGroup A] {n : ℕ}
    (c : Cochain X A n) : IsNormalizedCochain c ↔ ∀ σ ∈ X.degenerate n, c σ = 0 := Iff.rfl

@[simp]
lemma isNormalizedCochain_zero_dim {X : SSet.{u}} {A : Type v} [AddCommGroup A]
    (c : Cochain X A 0) : IsNormalizedCochain c := by
  intro σ hσ; simp at hσ

lemma isNormalizedCochain_iff_sigma {X : SSet.{u}} {A : Type v} [AddCommGroup A] {n : ℕ}
    (c : Cochain X A (n + 1)) :
    IsNormalizedCochain c ↔ ∀ (i : Fin (n + 1)) (x : X _⦋n⦌), c (X.σ i x) = 0 := by
  simp only [IsNormalizedCochain, SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion, Set.mem_range]
  exact ⟨fun hc i x ↦ hc _ ⟨i, x, rfl⟩, fun hc _ ⟨i, x, hx⟩ ↦ hx ▸ hc i x⟩

/-- Characterization of normalized `1`-cochains: they vanish on all degenerate edges `X.σ 0 v`. -/
lemma isNormalizedCochain_one_iff {X : SSet.{u}} {A : Type v} [AddCommGroup A]
    (c : Cochain X A 1) :
    IsNormalizedCochain c ↔ ∀ v : X _⦋0⦌, c (X.σ 0 v) = 0 := by
  rw [isNormalizedCochain_iff_sigma]
  exact ⟨fun h v ↦ h 0 v, fun h i v ↦ by fin_cases i; exact h v⟩

/-- Characterization of normalized `2`-cochains: they vanish on `X.σ 0 e` and `X.σ 1 e`. -/
lemma isNormalizedCochain_two_iff {X : SSet.{u}} {A : Type v} [AddCommGroup A]
    (c : Cochain X A 2) :
    IsNormalizedCochain c ↔
      (∀ e : X _⦋1⦌, c (X.σ 0 e) = 0) ∧ (∀ e : X _⦋1⦌, c (X.σ 1 e) = 0) := by
  rw [isNormalizedCochain_iff_sigma]
  refine ⟨fun h ↦ ⟨fun e ↦ h 0 e, fun e ↦ h 1 e⟩, fun ⟨h0, h1⟩ i e ↦ ?_⟩
  fin_cases i
  · exact h0 e
  · exact h1 e

lemma isNormalizedCochain_zero {X : SSet.{u}} {A : Type v} [AddCommGroup A] {n : ℕ} :
    IsNormalizedCochain (0 : Cochain X A n) := fun _ _ ↦ rfl

lemma isNormalizedCochain_add {X : SSet.{u}} {A : Type v} [AddCommGroup A] {n : ℕ}
    {c₁ c₂ : Cochain X A n} (h₁ : IsNormalizedCochain c₁) (h₂ : IsNormalizedCochain c₂) :
    IsNormalizedCochain (c₁ + c₂) := fun σ hσ ↦ by simp [h₁ σ hσ, h₂ σ hσ]

lemma isNormalizedCochain_neg {X : SSet.{u}} {A : Type v} [AddCommGroup A] {n : ℕ}
    {c : Cochain X A n} (h : IsNormalizedCochain c) :
    IsNormalizedCochain (-c) := fun σ hσ ↦ by simp [h σ hσ]

/-- Pullback along any simplicial map preserves normalized cochains. -/
lemma isNormalizedCochain_cochainPullback {X Y : SSet.{u}} {A : Type v} [AddCommGroup A]
    (f : X ⟶ Y) {n : ℕ} {c : Cochain Y A n} (hc : IsNormalizedCochain c) :
    IsNormalizedCochain (cochainPullback f n c) := by
  cases n with
  | zero => exact isNormalizedCochain_zero_dim _
  | succ n =>
      rw [isNormalizedCochain_iff_sigma] at hc ⊢
      intro i x; rw [cochainPullback_apply, SSet.σ_naturality_apply]; exact hc i (f.app _ x)

/-- The coboundary of a normalized `n`-cochain is a normalized `(n + 1)`-cochain. -/
theorem isNormalizedCochain_coboundary {X : SSet.{u}} {A : Type v} [AddCommGroup A] {n : ℕ}
    {c : Cochain X A n} (hc : IsNormalizedCochain c) :
    IsNormalizedCochain (coboundary c) := by
  rw [isNormalizedCochain_iff_sigma]
  intro j x
  rw [coboundary_apply]
  have hterm : ∀ i : Fin (n + 2),
      i ≠ j.castSucc → i ≠ j.succ → c (X.δ i (X.σ j x)) = 0 := by
    intro i h₁ h₂
    rcases lt_or_gt_of_ne h₁ with hi | hi
    · have hi' : i.val < j.val := hi
      cases n with
      | zero => omega
      | succ m =>
          let j' : Fin (m + 1) := j.pred (by intro hj; subst hj; simp at hi')
          let i' : Fin (m + 2) := i.castLT (by omega)
          have hi'le : i' ≤ j'.castSucc := by
            rw [Fin.le_def]; simp only [Fin.val_castLT, Fin.val_castSucc, Fin.val_pred, i', j']
            omega
          have hδσ := X.δ_comp_σ_of_le_apply hi'le x
          rw [show i'.castSucc = i from Fin.ext rfl, Fin.succ_pred] at hδσ
          rw [hδσ]; exact hc _ (X.σ_mem_degenerate j' _)
    · have hi' : j.val < i.val := hi
      have hne2 : i.val ≠ j.val + 1 := fun h ↦ h₂ (Fin.ext h)
      have hgt : j.succ < i := by rw [Fin.lt_def]; simp only [Fin.val_succ]; omega
      cases n with
      | zero => omega
      | succ m => rw [X.δ_comp_σ_of_gt'_apply hgt x]; exact hc _ (X.σ_mem_degenerate _ _)
  have hne : j.castSucc ≠ j.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
  have hsum : ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • c (X.δ i (X.σ j x)) =
      (-1 : ℤ) ^ j.castSucc.val • c (X.δ j.castSucc (X.σ j x)) +
        (-1 : ℤ) ^ j.succ.val • c (X.δ j.succ (X.σ j x)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j.castSucc),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j.succ⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase j.castSucc).erase j.succ,
        (-1 : ℤ) ^ i.val • c (X.δ i (X.σ j x)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hi; rw [hterm i hi.2.1 hi.1, smul_zero]
    rw [hrest, add_zero]
  rw [hsum, X.δ_comp_σ_self_apply, X.δ_comp_σ_succ_apply]
  simp only [Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

/-- The subgroup of normalized `n`-cochains on `X` with coefficients in `A`. -/
def normalizedCochainSubgroup (X : SSet.{u}) (A : Type v) [AddCommGroup A] (n : ℕ) :
    AddSubgroup (Cochain X A n) where
  carrier := {c | IsNormalizedCochain c}
  zero_mem' := isNormalizedCochain_zero
  add_mem' := isNormalizedCochain_add
  neg_mem' := isNormalizedCochain_neg

@[simp, grind =]
lemma mem_normalizedCochainSubgroup_iff {X : SSet.{u}} {A : Type v} [AddCommGroup A] {n : ℕ}
    {c : Cochain X A n} : c ∈ normalizedCochainSubgroup X A n ↔ IsNormalizedCochain c := Iff.rfl

/-- The coboundary restricted to normalized cochains. -/
def normalizedCoboundary {X : SSet.{u}} {A : Type v} [AddCommGroup A] {n : ℕ} :
    normalizedCochainSubgroup X A n →+ normalizedCochainSubgroup X A (n + 1) where
  toFun c := ⟨coboundary c.1, isNormalizedCochain_coboundary c.2⟩
  map_zero' := Subtype.ext (map_zero coboundary)
  map_add' _ _ := Subtype.ext (map_add coboundary _ _)

@[simp]
lemma coe_normalizedCoboundary_apply {X : SSet.{u}} {A : Type v} [AddCommGroup A] {n : ℕ}
    (c : normalizedCochainSubgroup X A n) :
    ((normalizedCoboundary c : normalizedCochainSubgroup X A (n + 1)) : Cochain X A (n + 1)) =
      coboundary c.1 := rfl

/-- The subgroup of normalized `n`-cocycles on `X` with coefficients in `A`. -/
def normalizedCocycleSubgroup (X : SSet.{u}) (A : Type v) [AddCommGroup A] (n : ℕ) :
    AddSubgroup (normalizedCochainSubgroup X A n) :=
  (normalizedCoboundary (X := X) (A := A) (n := n)).ker

@[simp, grind =]
lemma mem_normalizedCocycleSubgroup_iff {X : SSet.{u}} {A : Type v} [AddCommGroup A] {n : ℕ}
    {c : normalizedCochainSubgroup X A n} :
    c ∈ normalizedCocycleSubgroup X A n ↔ coboundary c.1 = 0 := Subtype.ext_iff

/-- The subgroup of normalized `n`-coboundaries inside normalized `n`-cochains. -/
def normalizedCoboundarySubgroup (X : SSet.{u}) (A : Type v) [AddCommGroup A] :
    (n : ℕ) → AddSubgroup (normalizedCochainSubgroup X A n)
  | 0 => ⊥
  | n + 1 => (normalizedCoboundary (X := X) (A := A) (n := n)).range

/-- The subgroup of normalized `n`-coboundaries inside normalized `n`-cocycles. -/
def normalizedCoboundaryRangeInCocycle (X : SSet.{u}) (A : Type v) [AddCommGroup A] (n : ℕ) :
    AddSubgroup (normalizedCocycleSubgroup X A n) :=
  (normalizedCoboundarySubgroup X A n).comap (normalizedCocycleSubgroup X A n).subtype

/-- The `n`-th normalized simplicial cohomology group of `X` with coefficients in `A`. -/
def NormalizedCohomology (X : SSet.{u}) (A : Type v) [AddCommGroup A] (n : ℕ) : Type max u v :=
  normalizedCocycleSubgroup X A n ⧸ normalizedCoboundaryRangeInCocycle X A n

instance instAddCommGroupNormalizedCohomology (X : SSet.{u}) (A : Type v) [AddCommGroup A]
    (n : ℕ) : AddCommGroup (NormalizedCohomology X A n) :=
  QuotientAddGroup.Quotient.addCommGroup _

/-- The normalized cohomology class of a normalized cocycle. -/
def normalizedCohomologyMk {X : SSet.{u}} {A : Type v} [AddCommGroup A] {n : ℕ} :
    normalizedCocycleSubgroup X A n →+ NormalizedCohomology X A n :=
  QuotientAddGroup.mk' (normalizedCoboundaryRangeInCocycle X A n)

lemma normalizedCohomologyMk_surjective {X : SSet.{u}} {A : Type v} [AddCommGroup A] (n : ℕ) :
    Function.Surjective (normalizedCohomologyMk (X := X) (A := A) (n := n)) :=
  QuotientAddGroup.mk'_surjective _

lemma normalizedCohomologyMk_eq_zero_iff {X : SSet.{u}} {A : Type v} [AddCommGroup A] {n : ℕ}
    (c : normalizedCocycleSubgroup X A n) :
    normalizedCohomologyMk c = 0 ↔ c.1 ∈ normalizedCoboundarySubgroup X A n :=
  QuotientAddGroup.eq_zero_iff c

/-- Pullback of normalized cocycles along a morphism of simplicial sets `f : X ⟶ Y`. -/
def normalizedCocyclePullback {X Y : SSet.{u}} {A : Type v} [AddCommGroup A]
    (f : X ⟶ Y) (n : ℕ) :
    normalizedCocycleSubgroup Y A n →+ normalizedCocycleSubgroup X A n where
  toFun c :=
    ⟨⟨cochainPullback f n c.1.1, isNormalizedCochain_cochainPullback f c.1.2⟩, by
      rw [mem_normalizedCocycleSubgroup_iff, ← cochainPullback_coboundary,
        (mem_normalizedCocycleSubgroup_iff).mp c.2, map_zero]⟩
  map_zero' := Subtype.ext (Subtype.ext rfl)
  map_add' _ _ := Subtype.ext (Subtype.ext rfl)

/-- The contravariant homomorphism `NormalizedCohomology Y A n →+ NormalizedCohomology X A n`
induced by `f : X ⟶ Y`. -/
def normalizedCohomologyPullback {X Y : SSet.{u}} {A : Type v} [AddCommGroup A]
    (f : X ⟶ Y) (n : ℕ) :
    NormalizedCohomology Y A n →+ NormalizedCohomology X A n :=
  QuotientAddGroup.map (normalizedCoboundaryRangeInCocycle Y A n)
    (normalizedCoboundaryRangeInCocycle X A n) (normalizedCocyclePullback f n) (by
      cases n with
      | zero =>
          intro c hc
          have hval : c.1.1 = 0 := congrArg Subtype.val ((AddSubgroup.mem_bot).mp hc)
          change (normalizedCocyclePullback f 0 c).1 ∈ (⊥ : AddSubgroup _)
          rw [AddSubgroup.mem_bot]; apply Subtype.ext
          change cochainPullback f 0 c.1.1 = 0; rw [hval, map_zero]
      | succ n =>
          rintro c ⟨b, hb⟩
          refine ⟨⟨cochainPullback f n b.1, isNormalizedCochain_cochainPullback f b.2⟩,
            Subtype.ext ?_⟩
          change coboundary (cochainPullback f n b.1) = cochainPullback f (n + 1) c.1.1
          rw [← cochainPullback_coboundary]
          exact congrArg (cochainPullback f (n + 1)) (congrArg Subtype.val hb))

@[simp]
lemma normalizedCohomologyPullback_mk {X Y : SSet.{u}} {A : Type v} [AddCommGroup A]
    (f : X ⟶ Y) (n : ℕ) (c : normalizedCocycleSubgroup Y A n) :
    normalizedCohomologyPullback f n (normalizedCohomologyMk c) =
      normalizedCohomologyMk (normalizedCocyclePullback f n c) := rfl

/-- The canonical forgetful homomorphism from normalized cohomology to unnormalized cohomology. -/
def normalizedCohomologyToCohomology (X : SSet.{u}) (A : Type v) [AddCommGroup A] (n : ℕ) :
    NormalizedCohomology X A n →+ Cohomology X A n :=
  QuotientAddGroup.map (normalizedCoboundaryRangeInCocycle X A n)
    (coboundaryRangeInCocycle X A n)
    { toFun := fun c ↦ ⟨c.1.1, (mem_normalizedCocycleSubgroup_iff).mp c.2⟩
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl }
    (by
      cases n with
      | zero => intro c hc; exact congrArg Subtype.val ((AddSubgroup.mem_bot).mp hc)
      | succ n => rintro c ⟨b, hb⟩; exact ⟨b.1, congrArg Subtype.val hb⟩)

end Normalized

end Cochains

section NerveHom

variable {X : SSet.{u}} {M : Type u} [Monoid M]

/-- Simplex-level assignment underlying `SSet.homToNerveSingleObj`. -/
def homToNerveSingleObjApp (f : X _⦋1⦌ → M)
    (hσ : ∀ v : X _⦋0⦌, f (X.σ 0 v) = 1)
    (hδ : ∀ τ : X _⦋2⦌, f (X.δ 0 τ) * f (X.δ 2 τ) = f (X.δ 1 τ))
    (n : SimplexCategoryᵒᵖ) (x : X.obj n) : (nerve (SingleObj M)).obj n where
  obj _ := SingleObj.star M
  map {i j} hij := f (X.map (SimplexCategory.mkOfLe i j hij.le).op x)
  map_id i := by
    have hfac : SimplexCategory.mkOfLe i i le_rfl =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ n.unop i := by
      ext a; fin_cases a <;> rfl
    rw [hfac, op_comp, Functor.map_comp]
    exact hσ (X.map (SimplexCategory.const ⦋0⦌ n.unop i).op x)
  map_comp {i j k} hij hjk := by
    let θ : ⦋2⦌ ⟶ n.unop := SimplexCategory.mkOfLeComp i j k hij.le hjk.le
    have h0 : SimplexCategory.δ (0 : Fin 3) ≫ θ = SimplexCategory.mkOfLe j k hjk.le := by
      ext a; fin_cases a <;> rfl
    have h1 : SimplexCategory.δ (1 : Fin 3) ≫ θ =
        SimplexCategory.mkOfLe i k (hij.le.trans hjk.le) := by ext a; fin_cases a <;> rfl
    have h2 : SimplexCategory.δ (2 : Fin 3) ≫ θ = SimplexCategory.mkOfLe i j hij.le := by
      ext a; fin_cases a <;> rfl
    have hτ := hδ (X.map θ.op x)
    have hδ0 : X.δ 0 (X.map θ.op x) = X.map (SimplexCategory.mkOfLe j k hjk.le).op x := by
      rw [← h0, op_comp, Functor.map_comp]; rfl
    have hδ1 : X.δ 1 (X.map θ.op x) =
        X.map (SimplexCategory.mkOfLe i k (hij.le.trans hjk.le)).op x := by
      rw [← h1, op_comp, Functor.map_comp]; rfl
    have hδ2 : X.δ 2 (X.map θ.op x) = X.map (SimplexCategory.mkOfLe i j hij.le).op x := by
      rw [← h2, op_comp, Functor.map_comp]; rfl
    rw [hδ0, hδ1, hδ2] at hτ
    exact hτ.symm

/-- Construct a simplicial map `X ⟶ nerve (SingleObj M)` directly from an edge labeling
`f : X _⦋1⦌ → M` sending degenerate edges to `1` and satisfying
`f (X.δ 0 τ) * f (X.δ 2 τ) = f (X.δ 1 τ)` on every `2`-simplex `τ`. -/
def homToNerveSingleObj (f : X _⦋1⦌ → M)
    (hσ : ∀ v : X _⦋0⦌, f (X.σ 0 v) = 1)
    (hδ : ∀ τ : X _⦋2⦌, f (X.δ 0 τ) * f (X.δ 2 τ) = f (X.δ 1 τ)) :
    X ⟶ nerve (SingleObj M) where
  app n := ↾homToNerveSingleObjApp f hσ hδ n
  naturality n m φ := by
    ext x
    refine ComposableArrows.ext (fun _ ↦ rfl) (fun i hi ↦ ?_)
    have hcomp :
        SimplexCategory.mkOfLe ⟨i, Nat.lt_succ_of_lt hi⟩ ⟨i + 1, Nat.succ_lt_succ hi⟩
            (Nat.le_succ i) ≫ φ.unop =
          SimplexCategory.mkOfLe
            (φ.unop.toOrderHom ⟨i, Nat.lt_succ_of_lt hi⟩)
            (φ.unop.toOrderHom ⟨i + 1, Nat.succ_lt_succ hi⟩)
            (φ.unop.toOrderHom.monotone (Nat.le_succ i)) := by ext a; fin_cases a <;> rfl
    have hmap : X.map (SimplexCategory.mkOfLe ⟨i, Nat.lt_succ_of_lt hi⟩
        ⟨i + 1, Nat.succ_lt_succ hi⟩ (Nat.le_succ i)).op (X.map φ x) =
        X.map (SimplexCategory.mkOfLe (φ.unop.toOrderHom ⟨i, Nat.lt_succ_of_lt hi⟩)
          (φ.unop.toOrderHom ⟨i + 1, Nat.succ_lt_succ hi⟩)
          (φ.unop.toOrderHom.monotone (Nat.le_succ i))).op x := by
      have h1 := ConcreteCategory.congr_hom
        (X.map_comp φ (SimplexCategory.mkOfLe ⟨i, Nat.lt_succ_of_lt hi⟩
          ⟨i + 1, Nat.succ_lt_succ hi⟩ (Nat.le_succ i)).op).symm x
      have h2 : φ ≫ (SimplexCategory.mkOfLe ⟨i, Nat.lt_succ_of_lt hi⟩
          ⟨i + 1, Nat.succ_lt_succ hi⟩ (Nat.le_succ i)).op =
          (SimplexCategory.mkOfLe (φ.unop.toOrderHom ⟨i, Nat.lt_succ_of_lt hi⟩)
            (φ.unop.toOrderHom ⟨i + 1, Nat.succ_lt_succ hi⟩)
            (φ.unop.toOrderHom.monotone (Nat.le_succ i))).op := Quiver.Hom.unop_inj hcomp
      rw [h2] at h1; exact h1
    change f (X.map (SimplexCategory.mkOfLe ⟨i, Nat.lt_succ_of_lt hi⟩
        ⟨i + 1, Nat.succ_lt_succ hi⟩ (Nat.le_succ i)).op (X.map φ x)) =
      𝟙 (SingleObj.star M) ≫ f (X.map (SimplexCategory.mkOfLe
          (φ.unop.toOrderHom ⟨i, Nat.lt_succ_of_lt hi⟩)
          (φ.unop.toOrderHom ⟨i + 1, Nat.succ_lt_succ hi⟩)
          (φ.unop.toOrderHom.monotone (Nat.le_succ i))).op x) ≫ 𝟙 (SingleObj.star M)
    rw [Category.id_comp, Category.comp_id]; exact congrArg f hmap

@[simp]
lemma edgeElem_homToNerveSingleObj_app (f : X _⦋1⦌ → M)
    (hσ : ∀ v : X _⦋0⦌, f (X.σ 0 v) = 1)
    (hδ : ∀ τ : X _⦋2⦌, f (X.δ 0 τ) * f (X.δ 2 τ) = f (X.δ 1 τ)) (e : X _⦋1⦌) :
    nerve.edgeElem ((homToNerveSingleObj f hσ hδ).app (op ⦋1⦌) e) = f e := by
  have hid : SimplexCategory.mkOfLe (0 : Fin 2) (1 : Fin 2) (by decide) = 𝟙 ⦋1⦌ := by
    ext a; fin_cases a <;> rfl
  have h1 : nerve.edgeElem ((homToNerveSingleObj f hσ hδ).app (op ⦋1⦌) e) =
      f (X.map (SimplexCategory.mkOfLe (0 : Fin 2) 1 (by decide)).op e) := rfl
  rw [h1, hid, op_id, X.map_id]; rfl

/-- Two morphisms `X ⟶ nerve (SingleObj M)` are equal if and only if they agree on all `1`-simplices
via `CategoryTheory.nerve.edgeElem`. -/
lemma hom_nerve_singleObj_ext {φ ψ : X ⟶ nerve (SingleObj M)}
    (h : ∀ e : X _⦋1⦌, nerve.edgeElem (φ.app (op ⦋1⦌) e) = nerve.edgeElem (ψ.app (op ⦋1⦌) e)) :
    φ = ψ := by
  ext n x
  rcases n with ⟨n⟩
  refine ComposableArrows.ext (fun _ ↦ Subsingleton.elim _ _) (fun i hi ↦ ?_)
  let α : ⦋1⦌ ⟶ n :=
    SimplexCategory.mkOfLe ⟨i, Nat.lt_succ_of_lt hi⟩ ⟨i + 1, Nat.succ_lt_succ hi⟩ (Nat.le_succ i)
  have hφ : (φ.app (op n) x).map' i (i + 1) =
      nerve.edgeElem (φ.app (op ⦋1⦌) (X.map α.op x)) :=
    congrArg (fun F : ComposableArrows (SingleObj M) 1 ↦ F.hom)
      (ConcreteCategory.congr_hom (φ.naturality α.op) x).symm
  have hψ : (ψ.app (op n) x).map' i (i + 1) =
      nerve.edgeElem (ψ.app (op ⦋1⦌) (X.map α.op x)) :=
    congrArg (fun F : ComposableArrows (SingleObj M) 1 ↦ F.hom)
      (ConcreteCategory.congr_hom (ψ.naturality α.op) x).symm
  exact (hφ.trans ((h (X.map α.op x)).trans hψ.symm)).trans (by simp [eqToHom_refl])

/-- For a monoid `M`, morphisms `X ⟶ nerve (SingleObj M)` correspond bijectively to edge labels
`f : X _⦋1⦌ → M` sending degenerate edges `X.σ 0 v` to `1` and satisfying the `SingleObj`
composition law `f (X.δ 0 τ) * f (X.δ 2 τ) = f (X.δ 1 τ)` on every `2`-simplex `τ` (matching
`SingleObj.comp_as_mul`: `(a : 0 ⟶ 1) ≫ (b : 1 ⟶ 2) = b * a`). -/
def nerveHomEquiv :
    (X ⟶ nerve (SingleObj M)) ≃
      {f : X _⦋1⦌ → M //
        (∀ v : X _⦋0⦌, f (X.σ 0 v) = 1) ∧
        ∀ τ : X _⦋2⦌, f (X.δ 0 τ) * f (X.δ 2 τ) = f (X.δ 1 τ)} where
  toFun φ :=
    ⟨fun e ↦ nerve.edgeElem (φ.app (op ⦋1⦌) e),
      fun v ↦ by
        have hnat := SSet.σ_naturality_apply φ (0 : Fin 1) v
        change nerve.edgeElem (φ.app (op ⦋1⦌) (X.σ 0 v)) = 1
        rw [hnat]; exact nerve.edgeElem_map (φ.app (op ⦋0⦌) v) (SimplexCategory.σ 0),
      fun τ ↦ (nerve.edgeElem_app_δ_one φ τ).symm⟩
  invFun f := homToNerveSingleObj f.1 f.2.1 f.2.2
  left_inv φ := hom_nerve_singleObj_ext fun e ↦ edgeElem_homToNerveSingleObj_app _ _ _ e
  right_inv f := Subtype.ext (funext fun e ↦ edgeElem_homToNerveSingleObj_app f.1 f.2.1 f.2.2 e)

@[simp]
lemma nerveHomEquiv_apply (φ : X ⟶ nerve (SingleObj M)) (e : X _⦋1⦌) :
    (nerveHomEquiv φ).1 e = nerve.edgeElem (φ.app (op ⦋1⦌) e) := rfl

@[simp]
lemma edgeElem_nerveHomEquiv_symm (f : {f : X _⦋1⦌ → M //
    (∀ v : X _⦋0⦌, f (X.σ 0 v) = 1) ∧ ∀ τ : X _⦋2⦌, f (X.δ 0 τ) * f (X.δ 2 τ) = f (X.δ 1 τ)})
    (e : X _⦋1⦌) :
    nerve.edgeElem ((nerveHomEquiv.symm f).app (op ⦋1⦌) e) = f.1 e :=
  edgeElem_homToNerveSingleObj_app f.1 f.2.1 f.2.2 e

/-- The `MulOpposite` form of `SSet.nerveHomEquiv`: morphisms `X ⟶ nerve (SingleObj Mᵐᵒᵖ)`
correspond bijectively to normalized edge labels `f : X _⦋1⦌ → M` satisfying the left-to-right
composition law `f (X.δ 2 τ) * f (X.δ 0 τ) = f (X.δ 1 τ)` on every `2`-simplex `τ`. -/
def nerveHomMulOppositeEquiv :
    (X ⟶ nerve (SingleObj Mᵐᵒᵖ)) ≃
      {f : X _⦋1⦌ → M //
        (∀ v : X _⦋0⦌, f (X.σ 0 v) = 1) ∧
        ∀ τ : X _⦋2⦌, f (X.δ 2 τ) * f (X.δ 0 τ) = f (X.δ 1 τ)} :=
  nerveHomEquiv.trans
    { toFun := fun f ↦
        ⟨fun e ↦ (f.1 e).unop, fun v ↦ congrArg MulOpposite.unop (f.2.1 v),
          fun τ ↦ by simpa [MulOpposite.unop_mul] using congrArg MulOpposite.unop (f.2.2 τ)⟩
      invFun := fun f ↦
        ⟨fun e ↦ MulOpposite.op (f.1 e), fun v ↦ congrArg MulOpposite.op (f.2.1 v),
          fun τ ↦ by simpa [MulOpposite.op_mul] using congrArg MulOpposite.op (f.2.2 τ)⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }

/-- For an additive abelian group `A`, simplicial maps `X ⟶ nerve (SingleObj (Multiplicative A))`
correspond bijectively to normalized `1`-cocycles on `X` with values in `A`. -/
def nerveHomMultiplicativeEquiv {A : Type u} [AddCommGroup A] :
    (X ⟶ nerve (SingleObj (Multiplicative A))) ≃
      {c : Cochain X A 1 // IsNormalizedCochain c ∧ coboundary c = 0} :=
  nerveHomEquiv.trans
    { toFun := fun f ↦
        ⟨fun e ↦ Multiplicative.toAdd (f.1 e),
          (isNormalizedCochain_one_iff _).mpr fun v ↦ congrArg Multiplicative.toAdd (f.2.1 v),
          by
            funext τ; rw [coboundary_one_apply]
            have h := congrArg Multiplicative.toAdd (f.2.2 τ)
            simp only [toAdd_mul] at h
            change Multiplicative.toAdd (f.1 (X.δ 0 τ)) -
              Multiplicative.toAdd (f.1 (X.δ 1 τ)) +
              Multiplicative.toAdd (f.1 (X.δ 2 τ)) = 0
            rw [← h]; abel⟩
      invFun := fun c ↦
        ⟨fun e ↦ Multiplicative.ofAdd (c.1 e),
          fun v ↦ congrArg Multiplicative.ofAdd ((isNormalizedCochain_one_iff c.1).mp c.2.1 v),
          fun τ ↦ by
            have h := congrFun c.2.2 τ; rw [coboundary_one_apply] at h
            change c.1 (X.δ 0 τ) - c.1 (X.δ 1 τ) + c.1 (X.δ 2 τ) = 0 at h
            have hsum : c.1 (X.δ 0 τ) + c.1 (X.δ 2 τ) = c.1 (X.δ 1 τ) := by
              rw [sub_add_eq_add_sub, sub_eq_zero] at h; exact h
            simpa [← ofAdd_add] using congrArg Multiplicative.ofAdd hsum⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }

end NerveHom

section Pi1

/-- The defining relators of the algebraic fundamental group `SSet.pi1 X` in `FreeGroup (X _⦋1⦌)`:
for each `2`-simplex `τ : X _⦋2⦌`, the relator
`of (X.δ 0 τ) * of (X.δ 2 τ) * (of (X.δ 1 τ))⁻¹`, matching `CategoryTheory.nerve.edgeElem_app_δ_one`
in `SingleObj G`. -/
def pi1Rels (X : SSet.{u}) : Set (FreeGroup (X _⦋1⦌)) :=
  Set.range fun τ : X _⦋2⦌ ↦
    FreeGroup.of (X.δ 0 τ) * FreeGroup.of (X.δ 2 τ) * (FreeGroup.of (X.δ 1 τ))⁻¹

/-- The algebraic fundamental group `π₁(X)` of a simplicial set `X`, defined as the presented group
generated by edges `X _⦋1⦌` modulo the `2`-simplex composition relations
`of (X.δ 0 τ) * of (X.δ 2 τ) = of (X.δ 1 τ)`. -/
def pi1 (X : SSet.{u}) : Type u :=
  PresentedGroup (pi1Rels X)

instance instGroupPi1 (X : SSet.{u}) : Group (pi1 X) :=
  inferInstanceAs (Group (PresentedGroup (pi1Rels X)))

namespace pi1

/-- The generator of `SSet.pi1 X` associated to a `1`-simplex `e : X _⦋1⦌`. -/
def of {X : SSet.{u}} (e : X _⦋1⦌) : pi1 X :=
  PresentedGroup.of (rels := pi1Rels X) e

/-- Every `2`-simplex `τ : X _⦋2⦌` imposes the relation
`of (X.δ 0 τ) * of (X.δ 2 τ) = of (X.δ 1 τ)` in `SSet.pi1 X`. -/
lemma of_δ_zero_mul_δ_two {X : SSet.{u}} (τ : X _⦋2⦌) :
    of (X.δ 0 τ) * of (X.δ 2 τ) = of (X.δ 1 τ) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨τ, rfl⟩

/-- Every degenerate `1`-simplex `X.σ 0 v` represents `1` in `SSet.pi1 X`, proved via the
degenerate `2`-simplex `X.σ 0 (X.σ 0 v)`. -/
@[simp]
lemma of_σ_zero {X : SSet.{u}} (v : X _⦋0⦌) : of (X.σ 0 v) = 1 := by
  have hτ := of_δ_zero_mul_δ_two (X := X) (X.σ 0 (X.σ 0 v))
  have h0 : X.δ 0 (X.σ 0 (X.σ 0 v)) = X.σ 0 v := X.δ_comp_σ_self_apply (0 : Fin 2) (X.σ 0 v)
  have h1 : X.δ 1 (X.σ 0 (X.σ 0 v)) = X.σ 0 v := X.δ_comp_σ_succ_apply (0 : Fin 2) (X.σ 0 v)
  have h2 : X.δ 2 (X.σ 0 (X.σ 0 v)) = X.σ 0 v := by
    have hσ := X.σ_comp_σ_apply (i := (0 : Fin 1)) (j := (0 : Fin 1)) le_rfl v
    change X.σ 0 (X.σ 0 v) = X.σ 1 (X.σ 0 v) at hσ
    rw [hσ]; exact X.δ_comp_σ_succ_apply (1 : Fin 2) (X.σ 0 v)
  rw [h0, h1, h2] at hτ
  exact mul_left_cancel (hτ.trans (mul_one _).symm)

@[ext]
lemma hom_ext {X : SSet.{u}} {G : Type v} [Group G] {φ ψ : pi1 X →* G}
    (h : ∀ e : X _⦋1⦌, φ (of e) = ψ (of e)) : φ = ψ :=
  PresentedGroup.ext h

/-- Construct a group homomorphism `SSet.pi1 X →* G` from an edge map `f : X _⦋1⦌ → G` satisfying
`f (X.δ 0 τ) * f (X.δ 2 τ) = f (X.δ 1 τ)` on every `2`-simplex `τ`. -/
def lift {X : SSet.{u}} {G : Type v} [Group G] (f : X _⦋1⦌ → G)
    (hf : ∀ τ : X _⦋2⦌, f (X.δ 0 τ) * f (X.δ 2 τ) = f (X.δ 1 τ)) : pi1 X →* G :=
  PresentedGroup.toGroup (f := f) fun _ ⟨τ, hτ⟩ ↦ by
    subst hτ; simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hf τ, mul_inv_cancel]

@[simp]
lemma lift_of {X : SSet.{u}} {G : Type v} [Group G] (f : X _⦋1⦌ → G)
    (hf : ∀ τ : X _⦋2⦌, f (X.δ 0 τ) * f (X.δ 2 τ) = f (X.δ 1 τ)) (e : X _⦋1⦌) :
    lift f hf (of e) = f e :=
  PresentedGroup.toGroup.of _

/-- Functorial action of a morphism of simplicial sets `f : X ⟶ Y` on algebraic fundamental
groups `SSet.pi1 X →* SSet.pi1 Y`. -/
def map {X Y : SSet.{u}} (f : X ⟶ Y) : pi1 X →* pi1 Y :=
  lift (fun e ↦ of (f.app (op ⦋1⦌) e)) fun τ ↦ by
    simp only [SSet.δ_naturality_apply]; exact of_δ_zero_mul_δ_two (f.app (op ⦋2⦌) τ)

@[simp]
lemma map_of {X Y : SSet.{u}} (f : X ⟶ Y) (e : X _⦋1⦌) :
    map f (of e) = of (f.app (op ⦋1⦌) e) := lift_of _ _ e

@[simp]
lemma map_id (X : SSet.{u}) : map (𝟙 X) = MonoidHom.id (pi1 X) := by ext e; simp

lemma map_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    map (f ≫ g) = (map g).comp (map f) := by ext e; simp

end pi1

/-- The canonical adjunction equivalence `(SSet.pi1 X →* G) ≃ (X ⟶ nerve (SingleObj G))` between
the algebraic fundamental group `SSet.pi1` and the nerve functor `G ↦ nerve (SingleObj G)`. -/
def pi1NerveAdjunctionEquiv (X : SSet.{u}) (G : Type u) [Group G] :
    (pi1 X →* G) ≃ (X ⟶ nerve (SingleObj G)) where
  toFun φ :=
    nerveHomEquiv.symm
      ⟨fun e ↦ φ (pi1.of e),
        fun v ↦ by dsimp; rw [pi1.of_σ_zero, map_one],
        fun τ ↦ by dsimp; rw [← map_mul, pi1.of_δ_zero_mul_δ_two]⟩
  invFun ψ :=
    pi1.lift (fun e ↦ nerve.edgeElem (ψ.app (op ⦋1⦌) e))
      fun τ ↦ (nerve.edgeElem_app_δ_one ψ τ).symm
  left_inv φ := by ext e; simp [pi1.lift_of, edgeElem_nerveHomEquiv_symm]
  right_inv ψ :=
    hom_nerve_singleObj_ext fun e ↦ by simp [edgeElem_nerveHomEquiv_symm, pi1.lift_of]

@[simp]
lemma edgeElem_pi1NerveAdjunctionEquiv_apply {X : SSet.{u}} {G : Type u} [Group G]
    (φ : pi1 X →* G) (e : X _⦋1⦌) :
    nerve.edgeElem ((pi1NerveAdjunctionEquiv X G φ).app (op ⦋1⦌) e) = φ (pi1.of e) :=
  edgeElem_nerveHomEquiv_symm _ e

@[simp]
lemma pi1NerveAdjunctionEquiv_symm_of {X : SSet.{u}} {G : Type u} [Group G]
    (ψ : X ⟶ nerve (SingleObj G)) (e : X _⦋1⦌) :
    (pi1NerveAdjunctionEquiv X G).symm ψ (pi1.of e) = nerve.edgeElem (ψ.app (op ⦋1⦌) e) :=
  pi1.lift_of _ (fun τ ↦ (nerve.edgeElem_app_δ_one ψ τ).symm) e

/-- Naturality of `SSet.pi1NerveAdjunctionEquiv` in the simplicial set `X`. -/
lemma pi1NerveAdjunctionEquiv_naturality_left {X Y : SSet.{u}} {G : Type u} [Group G]
    (f : X ⟶ Y) (φ : pi1 Y →* G) :
    pi1NerveAdjunctionEquiv X G (φ.comp (pi1.map f)) = f ≫ pi1NerveAdjunctionEquiv Y G φ :=
  hom_nerve_singleObj_ext fun e ↦ by simp

/-- Naturality of `SSet.pi1NerveAdjunctionEquiv` in the group `G`. -/
lemma pi1NerveAdjunctionEquiv_naturality_right {X : SSet.{u}} {G H : Type u} [Group G] [Group H]
    (φ : pi1 X →* G) (ψ : G →* H) :
    pi1NerveAdjunctionEquiv X H (ψ.comp φ) =
      pi1NerveAdjunctionEquiv X G φ ≫ nerveMap ψ.toFunctor :=
  hom_nerve_singleObj_ext fun e ↦ by
    simp only [MonoidHom.comp_apply, edgeElem_pi1NerveAdjunctionEquiv_apply, comp_app,
      types_comp_apply]
    have hmap : nerve.edgeElem
        ((nerveMap ψ.toFunctor).app (op ⦋1⦌) ((pi1NerveAdjunctionEquiv X G φ).app (op ⦋1⦌) e)) =
        ψ (nerve.edgeElem ((pi1NerveAdjunctionEquiv X G φ).app (op ⦋1⦌) e)) := rfl
    rw [hmap, edgeElem_pi1NerveAdjunctionEquiv_apply]

/-- The algebraic fundamental group of the nerve of a group `G` is canonically isomorphic to `G`. -/
def pi1NerveSingleObjEquiv (G : Type u) [Group G] :
    pi1 (nerve (SingleObj G)) ≃* G :=
  MonoidHom.toMulEquiv
    ((pi1NerveAdjunctionEquiv (nerve (SingleObj G)) G).symm (𝟙 _))
    { toFun := fun g ↦
        pi1.of (X := nerve (SingleObj G))
          (ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) g)
      map_one' := by
        have hσ : (nerve (SingleObj G)).σ 0 (ComposableArrows.mk₀ (SingleObj.star G)) =
            ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) (1 : G) :=
          nerve.σ₀_mk₀_eq (SingleObj.star G)
        rw [← hσ]; exact pi1.of_σ_zero _
      map_mul' := fun g h ↦ by
        let τ : (nerve (SingleObj G)) _⦋2⦌ :=
          ComposableArrows.mk₂ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G)
            (X₂ := SingleObj.star G) h g
        have hrel := pi1.of_δ_zero_mul_δ_two τ
        have h0 : (nerve (SingleObj G)).δ 0 τ = ComposableArrows.mk₁ (X₀ := SingleObj.star G)
            (X₁ := SingleObj.star G) g := nerve.δ₀_mk₂_eq _ _
        have h2 : (nerve (SingleObj G)).δ 2 τ = ComposableArrows.mk₁ (X₀ := SingleObj.star G)
            (X₁ := SingleObj.star G) h := nerve.δ₂_mk₂_eq _ _
        have h1 : (nerve (SingleObj G)).δ 1 τ = ComposableArrows.mk₁ (X₀ := SingleObj.star G)
            (X₁ := SingleObj.star G) (g * h : G) := nerve.δ₁_mk₂_eq _ _
        rw [h0, h1, h2] at hrel; exact hrel.symm }
    (by
      ext e
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, pi1NerveAdjunctionEquiv_symm_of,
        id_app, types_id_apply, MonoidHom.coe_mk, OneHom.coe_mk]
      exact congrArg pi1.of (ComposableArrows.mk₁_hom e))
    (by
      ext g
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MonoidHom.coe_mk, OneHom.coe_mk]
      exact (pi1NerveAdjunctionEquiv_symm_of (X := nerve (SingleObj G)) (G := G)
        (𝟙 _) (ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) g)).trans rfl)

@[simp]
lemma pi1NerveSingleObjEquiv_of {G : Type u} [Group G] (e : (nerve (SingleObj G)) _⦋1⦌) :
    pi1NerveSingleObjEquiv G (pi1.of e) = nerve.edgeElem e :=
  (pi1NerveAdjunctionEquiv_symm_of (𝟙 (nerve (SingleObj G))) e).trans rfl

@[simp]
lemma pi1NerveSingleObjEquiv_symm_apply {G : Type u} [Group G] (g : G) :
    (pi1NerveSingleObjEquiv G).symm g =
      pi1.of (X := nerve (SingleObj G))
        (ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) g) := rfl

end Pi1

section Witnesses

/-- Non-vacuity witness: `SSet.pi1 (nerve (SingleObj (Multiplicative ℤ)))` is nontrivial. -/
instance instNontrivialPi1NerveSingleObjInt :
    Nontrivial (pi1 (nerve (SingleObj (Multiplicative ℤ)))) :=
  (pi1NerveSingleObjEquiv (Multiplicative ℤ)).symm.injective.nontrivial

/-- Non-vacuity witness for `SSet.Cohomology`: the first cohomology group
`Cohomology (nerve (SingleObj (Multiplicative (ZMod 2)))) (ZMod 2) 1` is nontrivial, witnessed by
the identity cocycle on edges. -/
instance instNontrivialCohomologyOneNerveZModTwo :
    Nontrivial (Cohomology (nerve (SingleObj (Multiplicative (ZMod 2)))) (ZMod 2) 1) := by
  let X := nerve (SingleObj (Multiplicative (ZMod 2)))
  let c : Cochain X (ZMod 2) 1 := fun e ↦ Multiplicative.toAdd (nerve.edgeElem e)
  have hc : c ∈ cocycleSubgroup X (ZMod 2) 1 := by
    rw [mem_cocycleSubgroup_iff]; funext τ; rw [coboundary_one_apply]
    have hmul := congrArg Multiplicative.toAdd (nerve.edgeElem_app_δ_one (𝟙 X) τ)
    simp only [id_app, types_id_apply, toAdd_mul] at hmul
    change Multiplicative.toAdd (nerve.edgeElem (X.δ 0 τ)) -
      Multiplicative.toAdd (nerve.edgeElem (X.δ 1 τ)) +
      Multiplicative.toAdd (nerve.edgeElem (X.δ 2 τ)) = 0
    rw [hmul]; abel
  refine ⟨⟨cohomologyMk ⟨c, hc⟩, 0, fun hzero ↦ ?_⟩⟩
  rw [cohomologyMk_eq_zero_iff, mem_coboundarySubgroup_succ_iff] at hzero
  obtain ⟨b, hb⟩ := hzero
  let e₁ : X _⦋1⦌ := ComposableArrows.mk₁ (X₀ := SingleObj.star (Multiplicative (ZMod 2)))
    (X₁ := SingleObj.star (Multiplicative (ZMod 2))) (Multiplicative.ofAdd (1 : ZMod 2))
  have hev := congrFun hb e₁
  rw [coboundary_zero_apply, show X.δ 0 e₁ = X.δ 1 e₁ from ComposableArrows.ext₀ rfl,
    sub_self] at hev
  exact zero_ne_one (show (0 : ZMod 2) = 1 from hev)

/-- Negative witness for `SSet.IsNormalizedCochain`: the constant `1`-cochain with value
`1 : ZMod 2` on `nerve (SingleObj (Multiplicative (ZMod 2)))` is not normalized. -/
theorem not_isNormalizedCochain_const_one_nerve_zmod_two :
    ¬ IsNormalizedCochain (X := nerve (SingleObj (Multiplicative (ZMod 2))))
        (fun _ : (nerve (SingleObj (Multiplicative (ZMod 2)))) _⦋1⦌ ↦ (1 : ZMod 2)) := by
  intro h
  exact one_ne_zero ((isNormalizedCochain_one_iff _).mp h
    (ComposableArrows.mk₀ (SingleObj.star (Multiplicative (ZMod 2)))))

end Witnesses

end SSet
