/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.LocallyConstant.Basic
public import PaperLib.RepresentationTheory.ClassicalGroups.HermitianWeilRoot

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Heisenberg Groups, Schrödinger–Weil Operators, and Rao–Perrin Metaplectic 2-Cocycles

Algebraic and representation-theoretic foundations of the metaplectic central extension and
Schrödinger–Weil representation over commutative rings with `2` invertible and over finite
polarized symplectic modules, proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.UnitaryDualPairWeil.HeisenbergGroup`, `BruhatSchwartzSpace`, `polarizedSympForm`,
  `schrodingerRep`, `schrodingerRepUnits`: Heisenberg group, Bruhat–Schwartz space, and polarized
  Schrödinger representation.
* `PaperLib.UnitaryDualPairWeil.weilSiegelLevi`, `weilSiegelUnipotent`, `weilWeylInversion`,
  `finiteWeilIndex`: explicit Schrödinger–Weil operators and finite-field Weil index `γ_F(ψ, q)`.
* `PaperLib.UnitaryDualPairWeil.TwoCocycle`, `MetaplecticExt`, `projectiveRepCocycle`,
  `projectiveRepLift`, `schrodingerWeilCocycle`, `hilbertCupCocycle`, `raoPerrinHilbertCocycle`,
  `hilbertCupCocycleDiagSplitting`: normalized 2-cocycles, metaplectic extensions, projective
  lifts, and Rao–Perrin Hilbert-symbol cocycles with Perrin–Kudla splitting.

## Main results

* `PaperLib.UnitaryDualPairWeil.heisenberg_commutator`, `mem_center_heisenbergGroup_iff`,
  `schrodingerRep_irreducible`, `schrodinger_intertwiner_unique`,
  `schrodinger_intertwiner_unique_units`.
* `PaperLib.UnitaryDualPairWeil.weilSiegelLevi_intertwines`, `weilSiegelUnipotent_intertwines`,
  `weilWeylInversion_intertwines`, `weilWeylInversion_comp_self`,
  `weilWeylInversion_comp_unipotent_comp_inversion`, `norm_finiteWeilIndex_eq_one`,
  `finiteWeilIndex_prod`, `finiteWeilIndex_neg`, `finiteWeilIndex_hyperbolic`.
* `PaperLib.UnitaryDualPairWeil.mpSplitting_iff`, `mpCoboundaryIso`,
  `binaryNormWeil_mul_eq_hilbertSymbol_mul`, `hilbertCupCocycle_diag_eq_coboundary`.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211.
* P. Perrin, *Représentations de Schrödinger, indice de Maslov et groupe métaplectique*,
  Lecture Notes in Math. 880, Springer (1981), 370–407.
* S. Gelbart, I. Piatetski-Shapiro, S. Rallis, *Explicit Constructions of Automorphic L-Functions*,
  Lecture Notes in Math. 1254, Springer (1987).
* R. Ranga Rao, *On some explicit formulas in the theory of Weil representation*, Pacific J. Math.
  157 (1993), 335–371.
* S. S. Kudla, *Splitting metaplectic covers of dual reductive pairs*, Israel J. Math. 87 (1994),
  361–401.
-/

public section

namespace PaperLib
namespace UnitaryDualPairWeil

open scoped BigOperators
open RepresentationTheory.ClassicalGroups.HermitianWeilRoot

/-! ### 1. Heisenberg Group -/

/-- The Heisenberg group `H(M, ω)` attached to a bilinear form `ω : LinearMap.BilinForm F M`. -/
@[ext]
structure HeisenbergGroup {F M : Type*} [CommRing F] [AddCommGroup M] [Module F M]
    (ω : LinearMap.BilinForm F M) where
  /-- The underlying vector in `M`. -/
  vec : M
  /-- The central coordinate in `F`. -/
  center : F

section HeisenbergGroup

variable {F M : Type*} [CommRing F] [AddCommGroup M] [Module F M]
  {ω : LinearMap.BilinForm F M}

private theorem isAlt_skew (hAlt : ω.IsAlt) (x y : M) : ω y x = -ω x y := by
  have h := hAlt (x + y)
  simp only [map_add, LinearMap.add_apply, hAlt x, hAlt y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Canonical group structure on `HeisenbergGroup ω` for any bilinear form `ω` when `2` is
invertible in `F`. -/
instance instGroupHeisenbergGroup [Invertible (2 : F)] : Group (HeisenbergGroup ω) where
  one := ⟨0, 0⟩
  mul h₁ h₂ := ⟨h₁.vec + h₂.vec, h₁.center + h₂.center + ⅟2 * ω h₁.vec h₂.vec⟩
  inv h := ⟨-h.vec, -h.center + ⅟2 * ω h.vec h.vec⟩
  mul_assoc h₁ h₂ h₃ := HeisenbergGroup.ext (add_assoc _ _ _) <| by
    change h₁.center + h₂.center + ⅟2 * ω h₁.vec h₂.vec + h₃.center +
        ⅟2 * ω (h₁.vec + h₂.vec) h₃.vec =
      h₁.center + (h₂.center + h₃.center + ⅟2 * ω h₂.vec h₃.vec) +
        ⅟2 * ω h₁.vec (h₂.vec + h₃.vec)
    simp only [map_add, LinearMap.add_apply]; ring
  one_mul h := HeisenbergGroup.ext (zero_add _) <| by
    change 0 + h.center + ⅟2 * ω 0 h.vec = h.center; simp
  mul_one h := HeisenbergGroup.ext (add_zero _) <| by
    change h.center + 0 + ⅟2 * ω h.vec 0 = h.center; simp
  inv_mul_cancel h := HeisenbergGroup.ext (neg_add_cancel _) <| by
    change -h.center + ⅟2 * ω h.vec h.vec + h.center + ⅟2 * ω (-h.vec) h.vec = 0
    simp only [map_neg, LinearMap.neg_apply]; ring

variable [Invertible (2 : F)]

/-- Vector coordinate of `1 : HeisenbergGroup ω`. -/
@[simp] theorem heisenbergGroup_one_vec : (1 : HeisenbergGroup ω).vec = 0 := by rfl

/-- Central coordinate of `1 : HeisenbergGroup ω`. -/
@[simp] theorem heisenbergGroup_one_center : (1 : HeisenbergGroup ω).center = 0 := by rfl

/-- Vector coordinate of a product in `HeisenbergGroup ω`. -/
@[simp] theorem heisenbergGroup_mul_vec (h₁ h₂ : HeisenbergGroup ω) :
    (h₁ * h₂).vec = h₁.vec + h₂.vec := by rfl

/-- Central coordinate of a product in `HeisenbergGroup ω`. -/
@[simp] theorem heisenbergGroup_mul_center (h₁ h₂ : HeisenbergGroup ω) :
    (h₁ * h₂).center = h₁.center + h₂.center + ⅟2 * ω h₁.vec h₂.vec := by rfl

/-- Vector coordinate of an inverse in `HeisenbergGroup ω`. -/
@[simp] theorem heisenbergGroup_inv_vec (h : HeisenbergGroup ω) : h⁻¹.vec = -h.vec := by rfl

/-- Central coordinate of an inverse in `HeisenbergGroup ω`. -/
@[simp] theorem heisenbergGroup_inv_center (h : HeisenbergGroup ω) :
    h⁻¹.center = -h.center + ⅟2 * ω h.vec h.vec := by rfl

/-- For alternating `ω`, inversion in `HeisenbergGroup ω` negates the central coordinate. -/
theorem heisenbergGroup_inv_center_of_isAlt (hAlt : ω.IsAlt) (h : HeisenbergGroup ω) :
    h⁻¹.center = -h.center := by simp [hAlt h.vec]

private theorem invOf_two_add_invOf_two (x : F) : ⅟(2 : F) * x + ⅟(2 : F) * x = x := by
  calc ⅟(2 : F) * x + ⅟(2 : F) * x = (2 * ⅟(2 : F)) * x := by ring
    _ = x := by rw [mul_invOf_self, one_mul]

/-- Commutator identity `h₁ * h₂ * h₁⁻¹ * h₂⁻¹ = ⟨0, ω h₁.vec h₂.vec⟩` for alternating `ω`. -/
theorem heisenberg_commutator (hAlt : ω.IsAlt) (h₁ h₂ : HeisenbergGroup ω) :
    h₁ * h₂ * h₁⁻¹ * h₂⁻¹ = (⟨0, ω h₁.vec h₂.vec⟩ : HeisenbergGroup ω) := by
  refine HeisenbergGroup.ext (by simp [add_assoc]) ?_
  simp only [heisenbergGroup_mul_center, heisenbergGroup_mul_vec,
    heisenbergGroup_inv_center_of_isAlt hAlt, heisenbergGroup_inv_vec, map_add, map_neg,
    LinearMap.add_apply, LinearMap.neg_apply, hAlt h₁.vec, hAlt h₂.vec,
    isAlt_skew hAlt h₁.vec h₂.vec]
  linear_combination invOf_two_add_invOf_two (ω h₁.vec h₂.vec)

/-- When `ω` is alternating and nondegenerate, `h` is central in `HeisenbergGroup ω` iff
`h.vec = 0`. -/
theorem mem_center_heisenbergGroup_iff (hAlt : ω.IsAlt) (hNond : ω.Nondegenerate)
    (h : HeisenbergGroup ω) : h ∈ Subgroup.center (HeisenbergGroup ω) ↔ h.vec = 0 := by
  rw [Subgroup.mem_center_iff]
  refine ⟨fun hc ↦ hNond.1 h.vec fun v ↦ ?_, fun hv _ ↦ HeisenbergGroup.ext (by simp [hv])
    (by simp [hv]; ring)⟩
  have heq := congrArg HeisenbergGroup.center (hc ⟨v, 0⟩)
  simp only [heisenbergGroup_mul_center, isAlt_skew hAlt h.vec v] at heq
  have hsum : ⅟(2 : F) * ω h.vec v + ⅟(2 : F) * ω h.vec v = 0 := by linear_combination -heq
  rwa [invOf_two_add_invOf_two] at hsum

/-- Set-level characterization of the center of `HeisenbergGroup ω`. -/
theorem center_heisenbergGroup (hAlt : ω.IsAlt) (hNond : ω.Nondegenerate) :
    (Subgroup.center (HeisenbergGroup ω) : Set (HeisenbergGroup ω)) = {h | h.vec = 0} :=
  Set.ext (mem_center_heisenbergGroup_iff hAlt hNond)

/-- Canonical central inclusion `Multiplicative F →* HeisenbergGroup ω`. -/
def heisenbergCenterIncl (ω : LinearMap.BilinForm F M) :
    Multiplicative F →* HeisenbergGroup ω where
  toFun t := ⟨0, Multiplicative.toAdd t⟩
  map_one' := rfl
  map_mul' _ _ := by apply HeisenbergGroup.ext <;> simp

/-- Evaluation of `heisenbergCenterIncl`. -/
theorem heisenbergCenterIncl_apply (t : Multiplicative F) :
    heisenbergCenterIncl ω t = ⟨0, Multiplicative.toAdd t⟩ := by rfl

/-- The central inclusion `heisenbergCenterIncl ω` is injective. -/
theorem heisenbergCenterIncl_injective : Function.Injective (heisenbergCenterIncl ω) :=
  fun _ _ h ↦ Multiplicative.toAdd.injective (congrArg HeisenbergGroup.center h)

/-- Every element in the image of `heisenbergCenterIncl ω` is central in `HeisenbergGroup ω`. -/
theorem heisenbergCenterIncl_mem_center (t : Multiplicative F) :
    heisenbergCenterIncl ω t ∈ Subgroup.center (HeisenbergGroup ω) :=
  Subgroup.mem_center_iff.mpr fun _ ↦ HeisenbergGroup.ext (by simp [heisenbergCenterIncl_apply])
    (by simp [heisenbergCenterIncl_apply, add_comm])

/-- Canonical lift of a symplectic automorphism of `(M, ω)` to `HeisenbergGroup ω`. -/
def heisenbergSympAut (ω : LinearMap.BilinForm F M)
    (g : M ≃ₗ[F] M) (hg : ∀ x y, ω (g x) (g y) = ω x y) :
    HeisenbergGroup ω ≃* HeisenbergGroup ω where
  toFun h := ⟨g h.vec, h.center⟩
  invFun h := ⟨g.symm h.vec, h.center⟩
  left_inv _ := by apply HeisenbergGroup.ext <;> simp
  right_inv _ := by apply HeisenbergGroup.ext <;> simp
  map_mul' _ _ := HeisenbergGroup.ext (by simp [map_add]) (by simp [hg])

/-- Vector coordinate of `heisenbergSympAut`. -/
@[simp] theorem heisenbergSympAut_vec (g : M ≃ₗ[F] M) (hg : ∀ x y, ω (g x) (g y) = ω x y)
    (h : HeisenbergGroup ω) : (heisenbergSympAut ω g hg h).vec = g h.vec := by rfl

/-- Central coordinate of `heisenbergSympAut`. -/
@[simp] theorem heisenbergSympAut_center (g : M ≃ₗ[F] M) (hg : ∀ x y, ω (g x) (g y) = ω x y)
    (h : HeisenbergGroup ω) : (heisenbergSympAut ω g hg h).center = h.center := by rfl

/-- Composition compatibility for `heisenbergSympAut`. -/
theorem heisenbergSympAut_trans (g₁ g₂ : M ≃ₗ[F] M)
    (hg₁ : ∀ x y, ω (g₁ x) (g₁ y) = ω x y) (hg₂ : ∀ x y, ω (g₂ x) (g₂ y) = ω x y) :
    (heisenbergSympAut ω g₁ hg₁).trans (heisenbergSympAut ω g₂ hg₂) =
      heisenbergSympAut ω (g₁.trans g₂) (fun x y ↦ by simp [hg₂, hg₁]) := by ext _ <;> rfl

end HeisenbergGroup

/-! ### 2. Bruhat–Schwartz Space and Polarized Schrödinger Representation -/

section BruhatSchwartz

/-- The Bruhat–Schwartz space `𝓢(X)` of locally constant, compactly supported `ℂ`-valued functions
on a topological space `X`. -/
def BruhatSchwartzSpace (X : Type*) [TopologicalSpace X] : Submodule ℂ (X → ℂ) where
  carrier := {f | IsLocallyConstant f ∧ HasCompactSupport f}
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c _ hf := ⟨(IsLocallyConstant.const c).mul hf.1, hf.2.smul_left⟩

/-- Membership criterion for `BruhatSchwartzSpace X`. -/
theorem mem_bruhatSchwartzSpace_iff {X : Type*} [TopologicalSpace X] {f : X → ℂ} :
    f ∈ BruhatSchwartzSpace X ↔ IsLocallyConstant f ∧ HasCompactSupport f := by rfl

/-- On a finite discrete space, every function belongs to `BruhatSchwartzSpace X`. -/
theorem bruhatSchwartzSpace_eq_top_of_discrete_finite (X : Type*)
    [TopologicalSpace X] [DiscreteTopology X] [Finite X] :
    BruhatSchwartzSpace X = ⊤ :=
  eq_top_iff.mpr fun f _ ↦ ⟨IsLocallyConstant.of_discrete f, HasCompactSupport.of_compactSpace f⟩

/-- Canonical `ℂ`-linear equivalence `BruhatSchwartzSpace X ≃ₗ[ℂ] (X → ℂ)` on a finite discrete
space. -/
def bruhatSchwartzEquivOfDiscreteFinite (X : Type*)
    [TopologicalSpace X] [DiscreteTopology X] [Finite X] :
    BruhatSchwartzSpace X ≃ₗ[ℂ] (X → ℂ) :=
  (LinearEquiv.ofEq _ _ (bruhatSchwartzSpace_eq_top_of_discrete_finite X)).trans Submodule.topEquiv

end BruhatSchwartz

section PolarizedSchrodinger

variable {F X Y : Type*} [CommRing F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]

/-- Canonical alternating bilinear form `((x₁, y₁), (x₂, y₂)) ↦ β x₁ y₂ - β x₂ y₁` on `X × Y`. -/
def polarizedSympForm (β : X →ₗ[F] Y →ₗ[F] F) : LinearMap.BilinForm F (X × Y) :=
  LinearMap.mk₂ F (fun u v ↦ β u.1 v.2 - β v.1 u.2)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
      smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
      smul_eq_mul]; ring)

/-- Evaluation of `polarizedSympForm β`. -/
theorem polarizedSympForm_apply (β : X →ₗ[F] Y →ₗ[F] F) (u v : X × Y) :
    polarizedSympForm β u v = β u.1 v.2 - β v.1 u.2 := by rfl

/-- `polarizedSympForm β` is alternating. -/
theorem isAlt_polarizedSympForm (β : X →ₗ[F] Y →ₗ[F] F) : (polarizedSympForm β).IsAlt :=
  fun u ↦ sub_self (β u.1 u.2)

/-- `polarizedSympForm β` is nondegenerate whenever `β` is separating in both variables. -/
theorem nondegenerate_polarizedSympForm (β : X →ₗ[F] Y →ₗ[F] F)
    (hL : ∀ x : X, (∀ y : Y, β x y = 0) → x = 0) (hR : ∀ y : Y, (∀ x : X, β x y = 0) → y = 0) :
    (polarizedSympForm β).Nondegenerate :=
  ⟨fun u hu ↦ Prod.ext
      (hL u.1 fun y ↦ by simpa [polarizedSympForm_apply] using hu (0, y))
      (hR u.2 fun x ↦ neg_eq_zero.mp (by simpa [polarizedSympForm_apply] using hu (x, 0))),
   fun v hv ↦ Prod.ext
      (hL v.1 fun y ↦ neg_eq_zero.mp (by simpa [polarizedSympForm_apply] using hv (0, y)))
      (hR v.2 fun x ↦ by simpa [polarizedSympForm_apply] using hv (x, 0))⟩

variable [Invertible (2 : F)]

/-- Polarized Schrödinger representation of `HeisenbergGroup (polarizedSympForm β)` on `X → ℂ`. -/
def schrodingerRep (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ) :
    HeisenbergGroup (polarizedSympForm β) →* Module.End ℂ (X → ℂ) where
  toFun h :=
    { toFun := fun f x ↦ ψ (h.center + β x h.vec.2 + ⅟2 * β h.vec.1 h.vec.2) * f (x + h.vec.1)
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_left_comm] }
  map_one' := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp
  map_mul' h₁ h₂ := LinearMap.ext fun _ ↦ funext fun x ↦ by
    simp only [mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk, heisenbergGroup_mul_vec,
      heisenbergGroup_mul_center, polarizedSympForm_apply, Prod.fst_add, Prod.snd_add]
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, ← add_assoc x h₁.vec.1 h₂.vec.1]
    congr 2; simp only [map_add, LinearMap.add_apply]
    linear_combination invOf_two_add_invOf_two (β h₁.vec.1 h₂.vec.2)

/-- Pointwise evaluation of the polarized Schrödinger representation. -/
theorem schrodingerRep_apply (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ)
    (h : HeisenbergGroup (polarizedSympForm β)) (f : X → ℂ) (x : X) :
    schrodingerRep β ψ h f x =
      ψ (h.center + β x h.vec.2 + ⅟2 * β h.vec.1 h.vec.2) * f (x + h.vec.1) := by rfl

/-- The Schrödinger representation acts on the center by the additive character `ψ`. -/
theorem schrodingerRep_center (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ)
    (t : F) (f : X → ℂ) : schrodingerRep β ψ ⟨(0, 0), t⟩ f = ψ t • f :=
  funext fun _ ↦ by simp [schrodingerRep_apply]

/-- Polarized Schrödinger representation valued in `ℂ`-linear automorphisms. -/
def schrodingerRepUnits (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ) :
    HeisenbergGroup (polarizedSympForm β) →* (X → ℂ) ≃ₗ[ℂ] (X → ℂ) where
  toFun h :=
    { toLinearMap := schrodingerRep β ψ h
      invFun := schrodingerRep β ψ h⁻¹
      left_inv := fun f ↦ by
        change (schrodingerRep β ψ h⁻¹ * schrodingerRep β ψ h) f = f
        rw [← map_mul, inv_mul_cancel, map_one]; rfl
      right_inv := fun f ↦ by
        change (schrodingerRep β ψ h * schrodingerRep β ψ h⁻¹) f = f
        rw [← map_mul, mul_inv_cancel, map_one]; rfl }
  map_one' := by ext _ _; simp
  map_mul' h₁ h₂ := by
    ext f x; change schrodingerRep β ψ (h₁ * h₂) f x =
      schrodingerRep β ψ h₁ (schrodingerRep β ψ h₂ f) x; rw [map_mul]; rfl

/-- Underlying linear map of `schrodingerRepUnits`. -/
@[simp] theorem schrodingerRepUnits_toLinearMap (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ)
    (h : HeisenbergGroup (polarizedSympForm β)) :
    (schrodingerRepUnits β ψ h).toLinearMap = schrodingerRep β ψ h := by rfl

/-- When `x ↦ ψ (β x h.vec.2)` is locally constant, `schrodingerRep β ψ h` preserves
`BruhatSchwartzSpace X`. -/
theorem schrodingerRep_mem_bruhatSchwartz [TopologicalSpace X] [IsTopologicalAddGroup X]
    (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ) (h : HeisenbergGroup (polarizedSympForm β))
    (hψ : IsLocallyConstant (fun x : X ↦ ψ (β x h.vec.2)))
    {f : X → ℂ} (hf : f ∈ BruhatSchwartzSpace X) :
    schrodingerRep β ψ h f ∈ BruhatSchwartzSpace X := by
  rw [mem_bruhatSchwartzSpace_iff] at hf ⊢
  refine ⟨?_, (hf.2.comp_homeomorph (Homeomorph.addRight h.vec.1)).mul_left⟩
  have hfn : (fun x : X ↦ ψ (h.center + β x h.vec.2 + ⅟2 * β h.vec.1 h.vec.2) * f (x + h.vec.1)) =
      fun x : X ↦ (ψ (h.center + ⅟2 * β h.vec.1 h.vec.2) * ψ (β x h.vec.2)) * f (x + h.vec.1) := by
    funext x; congr 1; rw [← AddChar.map_add_eq_mul]; congr 1; ring
  change IsLocallyConstant (fun x : X ↦
    ψ (h.center + β x h.vec.2 + ⅟2 * β h.vec.1 h.vec.2) * f (x + h.vec.1))
  rw [hfn]
  exact ((IsLocallyConstant.const _).mul hψ).mul
    (hf.1.comp_continuous (continuous_id.add continuous_const))

end PolarizedSchrodinger

/-! ### 3. Stone–von Neumann Theorem (Finite Polarized Case) -/

section StoneVonNeumann

variable {F X Y : Type*} [CommRing F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]

/-- Character orthogonality for a nondegenerate additive pairing `ψ ∘ β` over a finite `Y`. -/
theorem sum_addChar_pairing_eq [Fintype Y] [DecidableEq X]
    (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ)
    (hL : ∀ x : X, x ≠ 0 → ∃ y : Y, ψ (β x y) ≠ 1) (x : X) :
    ∑ y : Y, ψ (β x y) = if x = 0 then (Fintype.card Y : ℂ) else 0 := by
  split_ifs with hx
  · subst hx; simp
  · obtain ⟨y₀, hy₀⟩ := hL x hx
    have hshift : ∑ y : Y, ψ (β x y) = ψ (β x y₀) * ∑ y : Y, ψ (β x y) := by
      calc ∑ y : Y, ψ (β x y) = ∑ y : Y, ψ (β x (y₀ + y)) :=
            (Fintype.sum_equiv (Equiv.addLeft y₀) _ _ fun _ ↦ rfl).symm
        _ = ∑ y : Y, ψ (β x y₀) * ψ (β x y) :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, AddChar.map_add_eq_mul]
        _ = ψ (β x y₀) * ∑ y : Y, ψ (β x y) := (Finset.mul_sum _ _ _).symm
    have hmul : (ψ (β x y₀) - 1) * ∑ y : Y, ψ (β x y) = 0 := by linear_combination -hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hy₀)

variable [Invertible (2 : F)]

omit [AddCommGroup X] in
private theorem eq_sum_single [Fintype X] [DecidableEq X] (f : X → ℂ) :
    f = ∑ x₀ : X, f x₀ • Pi.single x₀ (1 : ℂ) := by
  funext z; simp [Finset.sum_apply, Pi.single_apply]

private theorem schrodingerRep_trans_single [DecidableEq X]
    (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ) (x₀ x₁ : X) :
    schrodingerRep β ψ ⟨(x₀ - x₁, 0), 0⟩ (Pi.single x₀ (1 : ℂ)) = Pi.single x₁ (1 : ℂ) := by
  funext x
  simp only [schrodingerRep_apply, map_zero, add_zero, mul_zero, AddChar.map_zero_eq_one, one_mul]
  by_cases hxx : x = x₁
  · subst hxx; simp [add_sub_cancel]
  · have hne' : x + (x₀ - x₁) ≠ x₀ := fun he ↦ hxx <| sub_eq_zero.mp <| by
      calc x - x₁ = x + (x₀ - x₁) - x₀ := by abel
        _ = 0 := by rw [he, sub_self]
    simp [Pi.single_eq_of_ne hne', Pi.single_eq_of_ne hxx]

/-- Irreducibility of the polarized Schrödinger representation over finite `X, Y`. -/
theorem schrodingerRep_irreducible [Finite X] [Finite Y]
    (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ)
    (hL : ∀ x : X, x ≠ 0 → ∃ y : Y, ψ (β x y) ≠ 1)
    (W : Submodule ℂ (X → ℂ)) (hinv : ∀ h, ∀ f ∈ W, schrodingerRep β ψ h f ∈ W)
    (hne : W ≠ ⊥) : W = ⊤ := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  obtain ⟨f, hfW, hf0⟩ : ∃ f ∈ W, f ≠ 0 := by
    by_contra h; push Not at h; exact hne ((Submodule.eq_bot_iff W).mpr h)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, f x₀ ≠ 0 := by
    by_contra h; push Not at h; exact hf0 (funext h)
  let g : X → ℂ := ∑ y : Y, ψ (-β x₀ y) • schrodingerRep β ψ ⟨(0, y), 0⟩ f
  have hgW : g ∈ W := W.sum_mem fun y _ ↦ W.smul_mem _ (hinv ⟨(0, y), 0⟩ f hfW)
  have hg_eval : ∀ x : X, g x = if x = x₀ then (Fintype.card Y : ℂ) * f x₀ else 0 := fun x ↦ by
    simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, schrodingerRep_apply,
      map_zero, LinearMap.zero_apply, zero_add, mul_zero, add_zero]
    simp_rw [show ∀ y : Y, ψ (-β x₀ y) * (ψ (β x y) * f x) = ψ (β (x - x₀) y) * f x from fun y ↦ by
      rw [← mul_assoc, ← AddChar.map_add_eq_mul, map_sub, LinearMap.sub_apply, sub_eq_add_neg,
        add_comm], ← Finset.sum_mul, sum_addChar_pairing_eq β ψ hL (x - x₀)]
    by_cases hxx : x = x₀
    · subst hxx; simp
    · simp [hxx, sub_ne_zero.mpr hxx]
  have hsingle0 : Pi.single x₀ (1 : ℂ) ∈ W := by
    rw [show Pi.single x₀ (1 : ℂ) = ((Fintype.card Y : ℂ) * f x₀)⁻¹ • g by
      funext x; simp only [Pi.smul_apply, smul_eq_mul, hg_eval]
      by_cases hxx : x = x₀
      · subst hxx; simp only [↓reduceIte, Pi.single_eq_same]
        exact (inv_mul_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hx₀)).symm
      · simp [hxx]]
    exact W.smul_mem _ hgW
  have hsingle : ∀ x₁ : X, Pi.single x₁ (1 : ℂ) ∈ W := fun x₁ ↦ by
    rw [← schrodingerRep_trans_single β ψ x₀ x₁]; exact hinv _ _ hsingle0
  refine eq_top_iff.mpr fun u _ ↦ ?_
  rw [eq_sum_single u]; exact W.sum_mem fun x₁ _ ↦ W.smul_mem _ (hsingle x₁)

/-- Schur's lemma for the finite polarized Schrödinger representation. -/
theorem schrodinger_intertwiner_unique [Finite X] [Finite Y]
    (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ)
    (hL : ∀ x : X, x ≠ 0 → ∃ y : Y, ψ (β x y) ≠ 1)
    (T : (X → ℂ) →ₗ[ℂ] (X → ℂ))
    (hT : ∀ h, T.comp (schrodingerRep β ψ h) = (schrodingerRep β ψ h).comp T) :
    ∃ c : ℂ, T = c • LinearMap.id := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  have hdiag : ∀ x₀ x : X, x ≠ x₀ → T (Pi.single x₀ (1 : ℂ)) x = 0 := fun x₀ x hne ↦ by
    obtain ⟨y, hy⟩ := hL (x - x₀) (sub_ne_zero.mpr hne)
    have hcomm := congrFun (LinearMap.congr_fun (hT ⟨(0, y), 0⟩) (Pi.single x₀ (1 : ℂ))) x
    have hact : schrodingerRep β ψ ⟨(0, y), 0⟩ (Pi.single x₀ (1 : ℂ)) =
        ψ (β x₀ y) • Pi.single x₀ (1 : ℂ) := funext fun z ↦ by
      simp only [schrodingerRep_apply, map_zero, LinearMap.zero_apply, zero_add, mul_zero,
        add_zero, Pi.smul_apply, smul_eq_mul]
      by_cases hz : z = x₀
      · subst hz; simp
      · simp [Pi.single_eq_of_ne hz]
    simp only [LinearMap.comp_apply, hact, map_smul, Pi.smul_apply, smul_eq_mul,
      schrodingerRep_apply, map_zero, LinearMap.zero_apply, zero_add, mul_zero, add_zero] at hcomm
    have hpsi_ne : ψ (β x y) ≠ ψ (β x₀ y) := fun heq ↦ hy <| by
      have hprod : ψ (β x₀ y) * ψ (-β x₀ y) = 1 := by
        rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      rw [map_sub, LinearMap.sub_apply, sub_eq_add_neg, AddChar.map_add_eq_mul, heq, hprod]
    exact (mul_eq_zero.mp (by linear_combination -hcomm :
      (ψ (β x y) - ψ (β x₀ y)) * T (Pi.single x₀ (1 : ℂ)) x = 0)).resolve_left
      (sub_ne_zero.mpr hpsi_ne)
  have hconst : ∀ x₀ : X, T (Pi.single x₀ (1 : ℂ)) x₀ = T (Pi.single 0 (1 : ℂ)) 0 := fun x₀ ↦ by
    have htrans := schrodingerRep_trans_single β ψ x₀ 0
    rw [sub_zero] at htrans
    have hcomm := congrFun (LinearMap.congr_fun (hT ⟨(x₀, 0), 0⟩) (Pi.single x₀ (1 : ℂ))) 0
    simp only [LinearMap.comp_apply, htrans, schrodingerRep_apply, map_zero, zero_add, mul_zero,
      add_zero, AddChar.map_zero_eq_one, one_mul] at hcomm
    exact hcomm.symm
  refine ⟨T (Pi.single 0 (1 : ℂ)) 0, LinearMap.ext fun f ↦ funext fun x ↦ ?_⟩
  conv_lhs => rw [eq_sum_single f]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    LinearMap.smul_apply, LinearMap.id_apply]
  rw [Finset.sum_eq_single x]
  · rw [hconst x, mul_comm]
  · intro x₀ _ hx₀; rw [hdiag x₀ x hx₀.symm, mul_zero]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Stone–von Neumann intertwiner uniqueness up to a nonzero complex scalar. -/
theorem schrodinger_intertwiner_unique_units [Finite X] [Finite Y]
    (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ)
    (hL : ∀ x : X, x ≠ 0 → ∃ y : Y, ψ (β x y) ≠ 1)
    (α : HeisenbergGroup (polarizedSympForm β) →* HeisenbergGroup (polarizedSympForm β))
    (A B : (X → ℂ) ≃ₗ[ℂ] (X → ℂ))
    (hA : ∀ h, A.toLinearMap.comp (schrodingerRep β ψ h) =
      (schrodingerRep β ψ (α h)).comp A.toLinearMap)
    (hB : ∀ h, B.toLinearMap.comp (schrodingerRep β ψ h) =
      (schrodingerRep β ψ (α h)).comp B.toLinearMap) :
    ∃ c : ℂˣ, A.toLinearMap = (c : ℂ) • B.toLinearMap := by
  let T : (X → ℂ) →ₗ[ℂ] (X → ℂ) := B.symm.toLinearMap.comp A.toLinearMap
  have hT : ∀ h, T.comp (schrodingerRep β ψ h) = (schrodingerRep β ψ h).comp T := fun h ↦
    LinearMap.ext fun f ↦ funext fun x ↦ by
      have hAf := LinearMap.congr_fun (hA h) f
      have hBf := LinearMap.congr_fun (hB h) (B.symm (A f))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hAf hBf
      change B.symm (A (schrodingerRep β ψ h f)) x = schrodingerRep β ψ h (B.symm (A f)) x
      rw [hAf, ← hBf, LinearEquiv.symm_apply_apply]
  obtain ⟨c, hc⟩ := schrodinger_intertwiner_unique β ψ hL T hT
  have hAB : A.toLinearMap = c • B.toLinearMap := LinearMap.ext fun f ↦ funext fun x ↦ by
    have hTf := LinearMap.congr_fun hc f
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply,
      LinearMap.id_apply] at hTf
    simpa using congrArg (fun g ↦ B g x) hTf
  have hc0 : c ≠ 0 := fun h0 ↦ by
    have hA0 : A (fun _ ↦ 1) = 0 := by simpa [h0] using LinearMap.congr_fun hAB (fun _ ↦ 1)
    exact one_ne_zero (congrFun (A.injective (hA0.trans (map_zero A).symm)) 0)
  exact ⟨Units.mk0 c hc0, hAB⟩

end StoneVonNeumann

/-! ### 4. Explicit Schrödinger–Weil Generators and Finite-Field Weil Index -/

section WeilOperators

variable {F X Y : Type*} [CommRing F]
  [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]

/-- Symplectic Siegel Levi automorphism `(x, y) ↦ (a x, a_adj y)` on `X × Y`. -/
def siegelLeviEquiv (a : X ≃ₗ[F] X) (a_adj : Y ≃ₗ[F] Y) : (X × Y) ≃ₗ[F] (X × Y) :=
  a.prodCongr a_adj

/-- `siegelLeviEquiv a a_adj` preserves `polarizedSympForm β`. -/
theorem siegelLevi_preserves_symp (β : X →ₗ[F] Y →ₗ[F] F)
    (a : X ≃ₗ[F] X) (a_adj : Y ≃ₗ[F] Y) (ha : ∀ x y, β (a x) (a_adj y) = β x y)
    (u v : X × Y) :
    polarizedSympForm β (siegelLeviEquiv a a_adj u) (siegelLeviEquiv a a_adj v) =
      polarizedSympForm β u v := by
  simp [siegelLeviEquiv, polarizedSympForm_apply, ha]

/-- Symplectic Siegel unipotent automorphism `(x, y) ↦ (x, y + b x)` on `X × Y`. -/
def siegelUnipEquiv (b : X →ₗ[F] Y) : (X × Y) ≃ₗ[F] (X × Y) where
  toFun u := (u.1, u.2 + b u.1)
  invFun u := (u.1, u.2 - b u.1)
  map_add' _ _ := by ext <;> simp [map_add, add_assoc, add_left_comm, add_comm]
  map_smul' _ _ := by ext <;> simp [map_smul, smul_add]
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp

/-- `siegelUnipEquiv b` preserves `polarizedSympForm β` whenever `β · (b ·)` is symmetric. -/
theorem siegelUnip_preserves_symp (β : X →ₗ[F] Y →ₗ[F] F)
    (b : X →ₗ[F] Y) (hb : ∀ x₁ x₂, β x₁ (b x₂) = β x₂ (b x₁)) (u v : X × Y) :
    polarizedSympForm β (siegelUnipEquiv b u) (siegelUnipEquiv b v) =
      polarizedSympForm β u v := by
  simp only [siegelUnipEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    polarizedSympForm_apply, map_add]
  rw [hb u.1 v.1]; ring

/-- Symplectic Weyl inversion `(x, y) ↦ (-J.symm y, J x)` on `X × Y`. -/
def weylInvEquiv (J : X ≃ₗ[F] Y) : (X × Y) ≃ₗ[F] (X × Y) where
  toFun u := (-J.symm u.2, J u.1)
  invFun u := (J.symm u.2, -J u.1)
  map_add' _ _ := by ext <;> simp [map_add, add_comm]
  map_smul' _ _ := by ext <;> simp [map_smul]
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp

/-- `weylInvEquiv J` preserves `polarizedSympForm β` whenever `β · (J ·)` is symmetric. -/
theorem weylInv_preserves_symp (β : X →ₗ[F] Y →ₗ[F] F)
    (J : X ≃ₗ[F] Y) (hJ : ∀ x₁ x₂, β x₁ (J x₂) = β x₂ (J x₁)) (u v : X × Y) :
    polarizedSympForm β (weylInvEquiv J u) (weylInvEquiv J v) =
      polarizedSympForm β u v := by
  simp only [weylInvEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    polarizedSympForm_apply, map_neg, LinearMap.neg_apply]
  rw [show β (J.symm u.2) (J v.1) = β v.1 u.2 by rw [hJ, J.apply_symm_apply],
    show β (J.symm v.2) (J u.1) = β u.1 v.2 by rw [hJ, J.apply_symm_apply]]
  ring

/-- Explicit Schrödinger–Weil Siegel Levi operator `(L_{a,s} f)(x) = s * f (a.symm x)`. -/
def weilSiegelLevi (a : X ≃ₗ[F] X) (scale : ℂ) : (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun f x := scale * f (a.symm x)
  map_add' _ _ := funext fun _ ↦ by simp [mul_add]
  map_smul' _ _ := funext fun _ ↦ by simp [mul_left_comm]

/-- Pointwise evaluation of `weilSiegelLevi`. -/
theorem weilSiegelLevi_apply (a : X ≃ₗ[F] X) (scale : ℂ) (f : X → ℂ) (x : X) :
    weilSiegelLevi a scale f x = scale * f (a.symm x) := by rfl

/-- Composition law for `weilSiegelLevi`. -/
theorem weilSiegelLevi_comp (a₁ a₂ : X ≃ₗ[F] X) (s₁ s₂ : ℂ) :
    (weilSiegelLevi a₁ s₁).comp (weilSiegelLevi a₂ s₂) =
      weilSiegelLevi (a₂.trans a₁) (s₁ * s₂) :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [weilSiegelLevi_apply, mul_assoc]

/-- Explicit finite-space Schrödinger–Weil Weyl inversion operator (normalized partial Fourier
transform). -/
noncomputable def weilWeylInversion [Fintype X] (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ)
    (J : X ≃ₗ[F] Y) (γ : ℂ) : (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun f x := γ * ((Real.sqrt (Fintype.card X) : ℂ)⁻¹ * ∑ x' : X, ψ (-β x (J x')) * f x')
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := funext fun x ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [show ∑ x' : X, ψ (-β x (J x')) * (c * f x') = c * ∑ x' : X, ψ (-β x (J x')) * f x' by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    ring

/-- Pointwise evaluation of `weilWeylInversion`. -/
theorem weilWeylInversion_apply [Fintype X] (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ)
    (J : X ≃ₗ[F] Y) (γ : ℂ) (f : X → ℂ) (x : X) :
    weilWeylInversion β ψ J γ f x =
      γ * ((Real.sqrt (Fintype.card X) : ℂ)⁻¹ * ∑ x' : X, ψ (-β x (J x')) * f x') := by rfl

/-- Double Weyl inversion identity `(W_γ ∘ W_γ)(f)(x) = γ^2 * f (-x)`. -/
theorem weilWeylInversion_comp_self [Fintype X] [Finite Y]
    (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ)
    (hL : ∀ x : X, x ≠ 0 → ∃ y : Y, ψ (β x y) ≠ 1)
    (J : X ≃ₗ[F] Y) (hJ : ∀ x₁ x₂, β x₁ (J x₂) = β x₂ (J x₁))
    (γ : ℂ) (f : X → ℂ) (x : X) :
    weilWeylInversion β ψ J γ (weilWeylInversion β ψ J γ f) x = γ ^ 2 * f (-x) := by
  classical
  let _ : Fintype Y := Fintype.ofFinite Y
  simp only [weilWeylInversion_apply]
  have hpull : ∑ x' : X, ψ (-β x (J x')) *
      (γ * ((Real.sqrt (Fintype.card X) : ℂ)⁻¹ * ∑ x'' : X, ψ (-β x' (J x'')) * f x'')) =
      γ * ((Real.sqrt (Fintype.card X) : ℂ)⁻¹ *
        ∑ x'' : X, (∑ x' : X, ψ (-β (x + x'') (J x'))) * f x'') := by
    rw [Finset.mul_sum, Finset.mul_sum]
    conv_rhs => arg 2; ext x''; rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x'' _ ↦ ?_
    have hexp : ψ (-β x (J x')) * ψ (-β x' (J x'')) = ψ (-β (x + x'') (J x')) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; rw [map_add, LinearMap.add_apply, hJ x' x'']; ring
    rw [← hexp]; ring
  rw [hpull]
  simp_rw [show ∀ x'' : X, ∑ x' : X, ψ (-β (x + x'') (J x')) =
      if x + x'' = 0 then (Fintype.card Y : ℂ) else 0 from fun x'' ↦ by
    rw [Fintype.sum_equiv (J.toEquiv.trans (Equiv.neg Y)) _ (fun y : Y ↦ ψ (β (x + x'') y))
      (fun _ ↦ by simp [map_neg]), sum_addChar_pairing_eq β ψ hL (x + x'')]]
  rw [Finset.sum_eq_single (-x)]
  · simp only [add_neg_cancel, ↓reduceIte, Fintype.card_congr J.symm.toEquiv]
    have hpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsq : ((Real.sqrt (Fintype.card X) : ℂ)) ^ 2 = (Fintype.card X : ℂ) := by
      exact_mod_cast Real.sq_sqrt hpos.le
    have hsqrt : ((Real.sqrt (Fintype.card X) : ℂ)⁻¹) *
        ((Real.sqrt (Fintype.card X) : ℂ)⁻¹ * (Fintype.card X : ℂ)) = 1 := by
      rw [← hsq]; field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)]
    linear_combination γ ^ 2 * f (-x) * hsqrt
  · intro x'' _ hx''; simp [show x + x'' ≠ 0 from fun h ↦ hx'' (eq_neg_of_add_eq_zero_right h)]
  · intro hx; exact absurd (Finset.mem_univ (-x)) hx

/-- The hyperbolic quadratic form `(x, y) ↦ 2 * β x y` on `X × Y`. -/
def hyperbolicQuadForm (β : X →ₗ[F] Y →ₗ[F] F) : QuadraticForm F (X × Y) where
  toFun u := 2 * β u.1 u.2
  toFun_smul _ _ := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  exists_companion' :=
    ⟨LinearMap.mk₂ F (fun u v : X × Y ↦ 2 * β u.1 v.2 + 2 * β v.1 u.2)
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
        smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
        smul_eq_mul]; ring),
      fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, LinearMap.mk₂_apply]
        ring⟩

/-- Evaluation of `hyperbolicQuadForm β`. -/
theorem hyperbolicQuadForm_apply (β : X →ₗ[F] Y →ₗ[F] F) (u : X × Y) :
    hyperbolicQuadForm β u = 2 * β u.1 u.2 := by rfl

/-- The quadratic form `x ↦ β x (J x)` on `X` associated to `J : X ≃ₗ[F] Y`. -/
def quadFormOfSymEquiv (β : X →ₗ[F] Y →ₗ[F] F) (J : X ≃ₗ[F] Y) : QuadraticForm F X where
  toFun x := β x (J x)
  toFun_smul _ _ := by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  exists_companion' :=
    ⟨LinearMap.mk₂ F (fun x₁ x₂ : X ↦ β x₁ (J x₂) + β x₂ (J x₁))
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring),
      fun _ _ ↦ by simp only [map_add, LinearMap.add_apply, LinearMap.mk₂_apply]; ring⟩

/-- Evaluation of `quadFormOfSymEquiv`. -/
theorem quadFormOfSymEquiv_apply (β : X →ₗ[F] Y →ₗ[F] F) (J : X ≃ₗ[F] Y) (x : X) :
    quadFormOfSymEquiv β J x = β x (J x) := by rfl

variable [Invertible (2 : F)]

/-- Lift of the Siegel Levi automorphism to `HeisenbergGroup (polarizedSympForm β)`. -/
def siegelLeviSymp (β : X →ₗ[F] Y →ₗ[F] F)
    (a : X ≃ₗ[F] X) (a_adj : Y ≃ₗ[F] Y) (ha : ∀ x y, β (a x) (a_adj y) = β x y) :
    HeisenbergGroup (polarizedSympForm β) ≃* HeisenbergGroup (polarizedSympForm β) :=
  heisenbergSympAut _ (siegelLeviEquiv a a_adj) (siegelLevi_preserves_symp β a a_adj ha)

/-- Lift of the Siegel unipotent automorphism to `HeisenbergGroup (polarizedSympForm β)`. -/
def siegelUnipSymp (β : X →ₗ[F] Y →ₗ[F] F)
    (b : X →ₗ[F] Y) (hb : ∀ x₁ x₂, β x₁ (b x₂) = β x₂ (b x₁)) :
    HeisenbergGroup (polarizedSympForm β) ≃* HeisenbergGroup (polarizedSympForm β) :=
  heisenbergSympAut _ (siegelUnipEquiv b) (siegelUnip_preserves_symp β b hb)

/-- Lift of the Weyl inversion automorphism to `HeisenbergGroup (polarizedSympForm β)`. -/
def weylInvSymp (β : X →ₗ[F] Y →ₗ[F] F)
    (J : X ≃ₗ[F] Y) (hJ : ∀ x₁ x₂, β x₁ (J x₂) = β x₂ (J x₁)) :
    HeisenbergGroup (polarizedSympForm β) ≃* HeisenbergGroup (polarizedSympForm β) :=
  heisenbergSympAut _ (weylInvEquiv J) (weylInv_preserves_symp β J hJ)

/-- Exact Heisenberg intertwining for `weilSiegelLevi`. -/
theorem weilSiegelLevi_intertwines (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ)
    (a : X ≃ₗ[F] X) (a_adj : Y ≃ₗ[F] Y) (ha : ∀ x y, β (a x) (a_adj y) = β x y)
    (scale : ℂ) (h : HeisenbergGroup (polarizedSympForm β)) :
    (weilSiegelLevi a scale).comp (schrodingerRep β ψ h) =
      (schrodingerRep β ψ (siegelLeviSymp β a a_adj ha h)).comp (weilSiegelLevi a scale) := by
  apply LinearMap.ext; intro f; funext x
  simp only [LinearMap.comp_apply, weilSiegelLevi_apply, schrodingerRep_apply,
    siegelLeviSymp, heisenbergSympAut_vec, heisenbergSympAut_center, siegelLeviEquiv,
    LinearEquiv.prodCongr_apply]
  rw [show β x (a_adj h.vec.2) = β (a.symm x) h.vec.2 by
      rw [← ha (a.symm x) h.vec.2, a.apply_symm_apply],
    ha, show a.symm (x + a h.vec.1) = a.symm x + h.vec.1 by rw [map_add, a.symm_apply_apply]]
  ring

/-- Explicit Schrödinger–Weil Siegel unipotent operator `(U_b f)(x) = ψ (⅟2 * β x (b x)) * f x`. -/
def weilSiegelUnipotent (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ) (b : X →ₗ[F] Y) :
    (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun f x := ψ (⅟2 * β x (b x)) * f x
  map_add' _ _ := funext fun _ ↦ by simp [mul_add]
  map_smul' _ _ := funext fun _ ↦ by simp [mul_left_comm]

/-- Pointwise evaluation of `weilSiegelUnipotent`. -/
theorem weilSiegelUnipotent_apply (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ) (b : X →ₗ[F] Y)
    (f : X → ℂ) (x : X) :
    weilSiegelUnipotent β ψ b f x = ψ (⅟2 * β x (b x)) * f x := by rfl

/-- Additive homomorphism law for `weilSiegelUnipotent`. -/
theorem weilSiegelUnipotent_add (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ)
    (b₁ b₂ : X →ₗ[F] Y) :
    weilSiegelUnipotent β ψ (b₁ + b₂) =
      (weilSiegelUnipotent β ψ b₁).comp (weilSiegelUnipotent β ψ b₂) :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ by
    simp only [LinearMap.comp_apply, weilSiegelUnipotent_apply, LinearMap.add_apply, map_add,
      mul_add, AddChar.map_add_eq_mul, mul_assoc]

/-- Identity law for `weilSiegelUnipotent 0`. -/
theorem weilSiegelUnipotent_zero (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ) :
    weilSiegelUnipotent β ψ 0 = LinearMap.id :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [weilSiegelUnipotent_apply]

/-- Levi–unipotent conjugation law: `L_a ∘ U_b = U_{a_adj ∘ b ∘ a⁻¹} ∘ L_a`. -/
theorem weilSiegelLevi_comp_unipotent (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ)
    (a : X ≃ₗ[F] X) (a_adj : Y ≃ₗ[F] Y) (ha : ∀ x y, β (a x) (a_adj y) = β x y)
    (scale : ℂ) (b : X →ₗ[F] Y) :
    (weilSiegelLevi a scale).comp (weilSiegelUnipotent β ψ b) =
      (weilSiegelUnipotent β ψ (a_adj.toLinearMap.comp (b.comp a.symm.toLinearMap))).comp
        (weilSiegelLevi a scale) :=
  LinearMap.ext fun _ ↦ funext fun x ↦ by
    simp only [LinearMap.comp_apply, weilSiegelLevi_apply, weilSiegelUnipotent_apply,
      LinearEquiv.coe_coe]
    rw [show β x (a_adj (b (a.symm x))) = β (a.symm x) (b (a.symm x)) by
      rw [← ha (a.symm x) (b (a.symm x)), a.apply_symm_apply]]
    ring

/-- Exact Heisenberg intertwining for `weilSiegelUnipotent β ψ b` with `siegelUnipSymp β (-b)`. -/
theorem weilSiegelUnipotent_intertwines (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ)
    (b : X →ₗ[F] Y) (hb : ∀ x₁ x₂, β x₁ (b x₂) = β x₂ (b x₁))
    (h : HeisenbergGroup (polarizedSympForm β)) :
    (weilSiegelUnipotent β ψ b).comp (schrodingerRep β ψ h) =
      (schrodingerRep β ψ (siegelUnipSymp β (-b)
        (fun x₁ x₂ ↦ by simp [hb x₁ x₂]) h)).comp (weilSiegelUnipotent β ψ b) := by
  apply LinearMap.ext; intro f; funext x
  simp only [LinearMap.comp_apply, weilSiegelUnipotent_apply, schrodingerRep_apply,
    siegelUnipSymp, heisenbergSympAut_vec, heisenbergSympAut_center, siegelUnipEquiv,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply]
  rw [← mul_assoc, ← mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 2
  simp only [map_add, map_neg, LinearMap.add_apply]
  rw [hb h.vec.1 x]
  have h2 := invOf_two_add_invOf_two (β x (b h.vec.1))
  linear_combination -h2

/-- Equivalent Heisenberg intertwining form: `U_b ∘ ρ(siegelUnipSymp b h) = ρ(h) ∘ U_b`. -/
theorem weilSiegelUnipotent_intertwines_symm (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ)
    (b : X →ₗ[F] Y) (hb : ∀ x₁ x₂, β x₁ (b x₂) = β x₂ (b x₁))
    (h : HeisenbergGroup (polarizedSympForm β)) :
    (weilSiegelUnipotent β ψ b).comp (schrodingerRep β ψ (siegelUnipSymp β b hb h)) =
      (schrodingerRep β ψ h).comp (weilSiegelUnipotent β ψ b) := by
  have hcomp : siegelUnipSymp β (-b) (fun x₁ x₂ ↦ by simp [hb x₁ x₂])
      (siegelUnipSymp β b hb h) = h :=
    HeisenbergGroup.ext (by ext <;> simp [siegelUnipSymp,
      siegelUnipEquiv]) (by simp [siegelUnipSymp])
  simpa [hcomp] using weilSiegelUnipotent_intertwines β ψ b hb (siegelUnipSymp β b hb h)

/-- Exact Heisenberg intertwining for `weilWeylInversion` with `weylInvSymp β J hJ`. -/
theorem weilWeylInversion_intertwines [Fintype X] (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ)
    (J : X ≃ₗ[F] Y) (hJ : ∀ x₁ x₂, β x₁ (J x₂) = β x₂ (J x₁))
    (γ : ℂ) (h : HeisenbergGroup (polarizedSympForm β)) :
    (weilWeylInversion β ψ J γ).comp (schrodingerRep β ψ h) =
      (schrodingerRep β ψ (weylInvSymp β J hJ h)).comp (weilWeylInversion β ψ J γ) := by
  apply LinearMap.ext; intro f; funext x
  simp only [LinearMap.comp_apply, weilWeylInversion_apply, schrodingerRep_apply, weylInvSymp,
    heisenbergSympAut_vec, heisenbergSympAut_center, weylInvEquiv, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fintype.sum_equiv (Equiv.addRight h.vec.1) _ (fun u : X ↦ ψ (-β x (J (u - h.vec.1))) *
      (ψ (h.center + β (u - h.vec.1) h.vec.2 + ⅟2 * β h.vec.1 h.vec.2) * f u))
      (fun _ ↦ by simp [add_sub_cancel_right]),
    show ψ (h.center + β x (J h.vec.1) + ⅟2 * β (-J.symm h.vec.2) (J h.vec.1)) * (γ *
        ((Real.sqrt (Fintype.card X) : ℂ)⁻¹ * ∑ x' : X, ψ (-β (x +
          -J.symm h.vec.2) (J x')) * f x')) =
      γ * ((Real.sqrt (Fintype.card X) : ℂ)⁻¹ * ∑ u : X, (ψ (h.center + β x (J h.vec.1) +
        ⅟2 * β (-J.symm h.vec.2) (J h.vec.1)) * ψ (-β (x + -J.symm h.vec.2) (J u))) * f u) by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1; congr 1
  have hJu : β (J.symm h.vec.2) (J u) = β u h.vec.2 := by rw [hJ, J.apply_symm_apply]
  have hJx1 : β (J.symm h.vec.2) (J h.vec.1) = β h.vec.1 h.vec.2 := by rw [hJ, J.apply_symm_apply]
  simp only [map_add, map_sub, map_neg, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.neg_apply, hJu, hJx1]
  linear_combination invOf_two_add_invOf_two (β h.vec.1 h.vec.2)

/-- Finite-field Weil index `γ_F(ψ, q) = |X|^{-1/2} ∑_{x ∈ X} ψ(⅟2 * q(x))`. -/
noncomputable def finiteWeilIndex [Fintype X] (ψ : AddChar F ℂ) (q : QuadraticForm F X) : ℂ :=
  (Real.sqrt (Fintype.card X) : ℂ)⁻¹ * ∑ x : X, ψ (⅟2 * q x)

private theorem star_addChar_half_quad [Finite X] (ψ : AddChar F ℂ) (q : QuadraticForm F X)
    (x : X) : star (ψ (⅟2 * q x)) = ψ (-(⅟2 * q x)) := by
  let _ : Fintype X := Fintype.ofFinite X
  let N : ℕ := Fintype.card X
  have hNx : N • x = 0 := by
    obtain ⟨k, hk⟩ := addOrderOf_dvd_card (x := x)
    rw [show N = addOrderOf x * k from hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  have hqN : ((N ^ 2 : ℕ) : F) * q x = 0 := by
    have h1 : q (N • x) = 0 := by rw [hNx, map_zero]
    rw [← Nat.cast_smul_eq_nsmul F N x, QuadraticMap.map_smul, smul_eq_mul] at h1
    simpa [pow_two] using h1
  have hpow : (ψ (⅟2 * q x)) ^ (N ^ 2) = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, ← Nat.cast_smul_eq_nsmul F (N ^ 2), smul_eq_mul,
      show ((N ^ 2 : ℕ) : F) * (⅟2 * q x) = ⅟2 * (((N ^ 2 : ℕ) : F) * q x) by ring,
      hqN, mul_zero, AddChar.map_zero_eq_one]
  have hnorm : ‖ψ (⅟2 * q x)‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (sq_pos_of_pos Fintype.card_pos).ne').mp
      (by rw [← norm_pow, hpow, norm_one])
  have hmul : ψ (⅟2 * q x) * star (ψ (⅟2 * q x)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hnorm]; norm_num
  have hinv : ψ (⅟2 * q x) * ψ (-(⅟2 * q x)) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  exact mul_left_cancel₀ (fun h0 ↦ one_ne_zero (by rw [← hmul, h0,
    zero_mul])) (hmul.trans hinv.symm)

/-- Unit-modulus theorem for the finite-field Weil index of a nondegenerate quadratic form. -/
theorem norm_finiteWeilIndex_eq_one [Fintype X] (ψ : AddChar F ℂ) (q : QuadraticForm F X)
    (hNondeg : ∀ h : X, h ≠ 0 → ∃ x : X, ψ (QuadraticMap.associated q x h) ≠ 1) :
    ‖finiteWeilIndex ψ q‖ = 1 := by
  classical
  let S : ℂ := ∑ x : X, ψ (⅟2 * q x)
  have hSS : S * star S = (Fintype.card X : ℂ) := by
    have hstar : star S = ∑ x : X, ψ (-(⅟2 * q x)) := by
      change star (∑ x : X, ψ (⅟2 * q x)) = _
      rw [Complex.star_def, map_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [← Complex.star_def]; exact star_addChar_half_quad ψ q x
    rw [hstar, Finset.sum_mul_sum]
    have hre : ∑ x : X, ∑ y : X, ψ (⅟2 * q x) * ψ (-(⅟2 * q y)) =
        ∑ h : X, ψ (⅟2 * q h) * ∑ x : X, ψ (QuadraticMap.associated q x h) := by
      have hshift : ∑ x : X, ∑ y : X, ψ (⅟2 * q y) * ψ (-(⅟2 * q x)) =
          ∑ x : X, ∑ h : X, ψ (⅟2 * q (x + h)) * ψ (-(⅟2 * q x)) :=
        Finset.sum_congr rfl fun x _ ↦ (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl).symm
      rw [Finset.sum_comm, hshift, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1
      simp [QuadraticMap.associated_apply, smul_eq_mul]; ring
    rw [hre]
    calc ∑ h : X, ψ (⅟2 * q h) * ∑ x : X, ψ (QuadraticMap.associated q x h)
        = ∑ h : X, ψ (⅟2 * q h) * (if h = 0 then (Fintype.card X : ℂ) else 0) :=
          Finset.sum_congr rfl fun h _ ↦ congrArg _ <| by
            simpa [LinearMap.flip_apply] using
              sum_addChar_pairing_eq (QuadraticMap.associated q).flip ψ hNondeg h
      _ = (Fintype.card X : ℂ) := by
          rw [Finset.sum_eq_single 0] <;> simp_all
  have hnormS_sq : ‖S‖ ^ 2 = (Fintype.card X : ℝ) := by
    exact_mod_cast (show ((‖S‖ ^ 2 : ℝ) : ℂ) = (Fintype.card X : ℂ) by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, hSS])
  have hpos : (0 : ℝ) < Real.sqrt (Fintype.card X) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [finiteWeilIndex, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    show ‖S‖ = Real.sqrt (Fintype.card X) by rw [← hnormS_sq, Real.sqrt_sq (norm_nonneg S)],
    inv_mul_cancel₀ hpos.ne']

/-- Multiplicativity of `finiteWeilIndex` under orthogonal direct sums `q₁.prod q₂`. -/
theorem finiteWeilIndex_prod {X₁ X₂ : Type*} [AddCommGroup X₁] [Module F X₁] [Fintype X₁]
    [AddCommGroup X₂] [Module F X₂] [Fintype X₂]
    (ψ : AddChar F ℂ) (q₁ : QuadraticForm F X₁) (q₂ : QuadraticForm F X₂) :
    finiteWeilIndex ψ (q₁.prod q₂) = finiteWeilIndex ψ q₁ * finiteWeilIndex ψ q₂ := by
  simp only [finiteWeilIndex, Fintype.card_prod, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, mul_inv]
  rw [show ∑ p : X₁ × X₂, ψ (⅟2 * (q₁.prod q₂) p) =
      (∑ x₁ : X₁, ψ (⅟2 * q₁ x₁)) * (∑ x₂ : X₂, ψ (⅟2 * q₂ x₂)) by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp [QuadraticMap.prod_apply, mul_add, AddChar.map_add_eq_mul]]
  ring

/-- Negating the quadratic form conjugates the finite-field Weil index. -/
theorem finiteWeilIndex_neg [Fintype X] (ψ : AddChar F ℂ) (q : QuadraticForm F X) :
    finiteWeilIndex ψ (-q) = star (finiteWeilIndex ψ q) := by
  simp only [finiteWeilIndex, map_mul, map_inv₀, Complex.star_def, Complex.conj_ofReal, map_sum,
    neg_apply, mul_neg]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [← Complex.star_def]; exact (star_addChar_half_quad ψ q x).symm

/-- The finite-field Weil index of a hyperbolic form equals `1`. -/
theorem finiteWeilIndex_hyperbolic [Fintype X] [Fintype Y]
    (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ)
    (hcard : Fintype.card X = Fintype.card Y)
    (hL : ∀ x : X, x ≠ 0 → ∃ y : Y, ψ (β x y) ≠ 1) :
    finiteWeilIndex ψ (hyperbolicQuadForm β) = 1 := by
  classical
  simp only [finiteWeilIndex, hyperbolicQuadForm_apply, Fintype.card_prod, hcard, Nat.cast_mul,
    Real.sqrt_mul_self (Nat.cast_nonneg _), Fintype.sum_prod_type]
  rw [show ∑ x : X, ∑ y : Y, ψ (⅟2 * (2 * β x y)) = (Fintype.card Y : ℂ) by
    simp_rw [show ∀ x : X, ∀ y : Y, ⅟(2 : F) * (2 * β x y) = β x y from
      fun _ _ ↦ by rw [← mul_assoc, invOf_mul_self, one_mul], sum_addChar_pairing_eq β ψ hL]; simp]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Explicit Weil braid / Gauss-sum relation:
`W_γ ∘ U_J ∘ W_γ = (γ * γ_F(ψ, q_J)) • (U_{-J} ∘ W_γ ∘ U_{-J})`. -/
theorem weilWeylInversion_comp_unipotent_comp_inversion [Fintype X]
    (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ)
    (J : X ≃ₗ[F] Y) (hJ : ∀ x₁ x₂, β x₁ (J x₂) = β x₂ (J x₁)) (γ : ℂ) :
    (weilWeylInversion β ψ J γ).comp
        ((weilSiegelUnipotent β ψ J.toLinearMap).comp (weilWeylInversion β ψ J γ)) =
      (γ * finiteWeilIndex ψ (quadFormOfSymEquiv β J)) •
        (weilSiegelUnipotent β ψ (-J.toLinearMap)).comp
          ((weilWeylInversion β ψ J γ).comp (weilSiegelUnipotent β ψ (-J.toLinearMap))) := by
  apply LinearMap.ext; intro f; funext x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    weilWeylInversion_apply, weilSiegelUnipotent_apply, LinearMap.neg_apply,
    LinearEquiv.coe_coe, finiteWeilIndex, quadFormOfSymEquiv_apply]
  have hLHS : ∑ x' : X, ψ (-β x (J x')) * (ψ (⅟2 * β x' (J x')) *
        (γ * ((Real.sqrt (Fintype.card X) : ℂ)⁻¹ * ∑ x'' : X, ψ (-β x' (J x'')) * f x''))) =
      γ * ((Real.sqrt (Fintype.card X) : ℂ)⁻¹ *
        ∑ x'' : X, (∑ x' : X, ψ (⅟2 * β x' (J x') - β x (J x') - β x' (J x''))) * f x'') := by
    rw [Finset.mul_sum, Finset.mul_sum]
    conv_rhs => arg 2; ext x''; rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x'' _ ↦ ?_
    have hexp : ψ (-β x (J x')) * ψ (⅟2 * β x' (J x')) * ψ (-β x' (J x'')) =
        ψ (⅟2 * β x' (J x') - β x (J x') - β x' (J x'')) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
    rw [← hexp]; ring
  rw [hLHS]
  have hcomplete : ∀ x'' : X, ∑ x' : X, ψ (⅟2 * β x' (J x') - β x (J x') - β x' (J x'')) =
      (∑ u : X, ψ (⅟2 * β u (J u))) *
        (ψ (⅟2 * β x (-J x)) * (ψ (-β x (J x'')) * ψ (⅟2 * β x'' (-J x'')))) := fun x'' ↦ by
    rw [Finset.sum_mul]
    refine (Fintype.sum_equiv (Equiv.addRight (x + x'')) _ _ fun u ↦ ?_).symm
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1
    dsimp only [Equiv.coe_addRight]; simp only [map_add, map_neg, LinearMap.add_apply]
    rw [hJ x u, hJ x'' u, hJ x'' x]
    have h2a := invOf_two_add_invOf_two (β u (J x))
    have h2b := invOf_two_add_invOf_two (β u (J x''))
    have h2c := invOf_two_add_invOf_two (β x (J x''))
    have h2x := invOf_two_add_invOf_two (β x (J x))
    have h2y := invOf_two_add_invOf_two (β x'' (J x''))
    linear_combination -h2a - h2b - h2c - h2x - h2y
  simp_rw [hcomplete]
  rw [show ∑ x'' : X, ((∑ u : X, ψ (⅟2 * β u (J u))) * (ψ (⅟2 * β x (-J x)) *
        (ψ (-β x (J x'')) * ψ (⅟2 * β x'' (-J x''))))) * f x'' =
      (∑ u : X, ψ (⅟2 * β u (J u))) * (ψ (⅟2 * β x (-J x)) *
        ∑ x'' : X, ψ (-β x (J x'')) * (ψ (⅟2 * β x'' (-J x'')) * f x'')) by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

end WeilOperators

/-! ### 5. Normalized 2-Cocycles, Metaplectic Central Extensions, and Rao–Perrin Cocycles -/

section TwoCocycles

/-- Predicate asserting that `c : G → G → ℂˣ` is a normalized `ℂˣ`-valued 2-cocycle on `G`. -/
def IsNormalizedTwoCocycle {G : Type*} [Group G] (c : G → G → ℂˣ) : Prop :=
  (∀ g, c 1 g = 1) ∧ (∀ g, c g 1 = 1) ∧
    (∀ g₁ g₂ g₃, c g₁ g₂ * c (g₁ * g₂) g₃ = c g₁ (g₂ * g₃) * c g₂ g₃)

/-- Coboundary 2-cocycle `(g₁, g₂) ↦ β g₁ * β g₂ * (β (g₁ * g₂))⁻¹` attached to `β : G → ℂˣ`. -/
def coboundaryCocycle {G : Type*} [Group G] (β : G → ℂˣ) (g₁ g₂ : G) : ℂˣ :=
  β g₁ * β g₂ * (β (g₁ * g₂))⁻¹

/-- Every normalized cochain `β : G → ℂˣ` with `β 1 = 1` generates a normalized 2-cocycle. -/
theorem isNormalizedTwoCocycle_coboundaryCocycle {G : Type*} [Group G]
    {β : G → ℂˣ} (h1 : β 1 = 1) : IsNormalizedTwoCocycle (coboundaryCocycle β) := by
  refine ⟨fun _ ↦ by simp [coboundaryCocycle, h1], fun _ ↦ by simp [coboundaryCocycle, h1],
    fun g₁ g₂ g₃ ↦ ?_⟩
  simp only [coboundaryCocycle, mul_assoc]
  calc β g₁ * (β g₂ * ((β (g₁ * g₂))⁻¹ * (β (g₁ * g₂) * (β g₃ * (β (g₁ * (g₂ * g₃)))⁻¹))))
      = β g₁ * β g₂ * β g₃ * (β (g₁ * (g₂ * g₃)))⁻¹ *
          ((β (g₁ * g₂))⁻¹ * β (g₁ * g₂)) := by ac_rfl
    _ = β g₁ * β g₂ * β g₃ * (β (g₁ * (g₂ * g₃)))⁻¹ * (β (g₂ * g₃) * (β (g₂ * g₃))⁻¹) := by simp
    _ = _ := by ac_rfl

/-- The pointwise product of two normalized 2-cocycles is a normalized 2-cocycle. -/
theorem isNormalizedTwoCocycle_mul {G : Type*} [Group G] {c₁ c₂ : G → G → ℂˣ}
    (h₁ : IsNormalizedTwoCocycle c₁) (h₂ : IsNormalizedTwoCocycle c₂) :
    IsNormalizedTwoCocycle (fun g₁ g₂ ↦ c₁ g₁ g₂ * c₂ g₁ g₂) :=
  ⟨fun _ ↦ by simp [h₁.1, h₂.1], fun _ ↦ by simp [h₁.2.1, h₂.2.1], fun g₁ g₂ g₃ ↦ by
    calc c₁ g₁ g₂ * c₂ g₁ g₂ * (c₁ (g₁ * g₂) g₃ * c₂ (g₁ * g₂) g₃)
        = (c₁ g₁ g₂ * c₁ (g₁ * g₂) g₃) * (c₂ g₁ g₂ * c₂ (g₁ * g₂) g₃) := by ac_rfl
      _ = (c₁ g₁ (g₂ * g₃) * c₁ g₂ g₃) * (c₂ g₁ (g₂ * g₃) * c₂ g₂ g₃) := by rw [h₁.2.2, h₂.2.2]
      _ = _ := by dsimp only; ac_rfl⟩

/-- The pointwise inverse of a normalized 2-cocycle is a normalized 2-cocycle. -/
theorem isNormalizedTwoCocycle_inv {G : Type*} [Group G] {c : G → G → ℂˣ}
    (h : IsNormalizedTwoCocycle c) : IsNormalizedTwoCocycle (fun g₁ g₂ ↦ (c g₁ g₂)⁻¹) :=
  ⟨fun _ ↦ by simp [h.1], fun _ ↦ by simp [h.2.1],
   fun _ _ _ ↦ by rw [← mul_inv, ← mul_inv, h.2.2]⟩

/-- Pullback of a normalized 2-cocycle along a group homomorphism. -/
theorem isNormalizedTwoCocycle_pullback {H G : Type*} [Group H] [Group G]
    (f : H →* G) {c : G → G → ℂˣ} (hc : IsNormalizedTwoCocycle c) :
    IsNormalizedTwoCocycle (fun h₁ h₂ ↦ c (f h₁) (f h₂)) :=
  ⟨fun _ ↦ by simp [hc.1], fun _ ↦ by simp [hc.2.1],
   fun h₁ h₂ h₃ ↦ by simpa [map_mul] using hc.2.2 (f h₁) (f h₂) (f h₃)⟩

/-- A bundled normalized `ℂˣ`-valued 2-cocycle on a group `G`. -/
@[ext]
structure TwoCocycle (G : Type*) [Group G] where
  /-- Underlying 2-cocycle function `G → G → ℂˣ`. -/
  toFun : G → G → ℂˣ
  /-- Left normalization `c 1 g = 1`. -/
  one_left' : ∀ g, toFun 1 g = 1
  /-- Right normalization `c g 1 = 1`. -/
  one_right' : ∀ g, toFun g 1 = 1
  /-- The 2-cocycle identity. -/
  cocycle' : ∀ g₁ g₂ g₃, toFun g₁ g₂ * toFun (g₁ * g₂) g₃ = toFun g₁ (g₂ * g₃) * toFun g₂ g₃

instance instCoeFunTwoCocycle {G : Type*} [Group G] :
    CoeFun (TwoCocycle G) (fun _ ↦ G → G → ℂˣ) := ⟨TwoCocycle.toFun⟩

namespace TwoCocycle
variable {G : Type*} [Group G]

/-- Left normalization for a bundled `TwoCocycle`. -/
@[simp] theorem one_left (c : TwoCocycle G) (g : G) : c 1 g = 1 := c.one_left' g
/-- Right normalization for a bundled `TwoCocycle`. -/
@[simp] theorem one_right (c : TwoCocycle G) (g : G) : c g 1 = 1 := c.one_right' g
/-- Cocycle identity for a bundled `TwoCocycle`. -/
theorem cocycle (c : TwoCocycle G) (g₁ g₂ g₃ : G) :
    c g₁ g₂ * c (g₁ * g₂) g₃ = c g₁ (g₂ * g₃) * c g₂ g₃ := c.cocycle' g₁ g₂ g₃
/-- Every bundled `TwoCocycle` satisfies `IsNormalizedTwoCocycle`. -/
theorem isNormalizedTwoCocycle (c : TwoCocycle G) : IsNormalizedTwoCocycle c :=
  ⟨c.one_left', c.one_right', c.cocycle'⟩

/-- Symmetry of a normalized 2-cocycle on inverse pairs: `c g⁻¹ g = c g g⁻¹`. -/
theorem inv_symm (c : TwoCocycle G) (g : G) : c g⁻¹ g = c g g⁻¹ := by
  have h := c.cocycle g g⁻¹ g; simp at h; exact h.symm

/-- Pointwise commutative group structure on `TwoCocycle G`. -/
instance instCommGroupTwoCocycle : CommGroup (TwoCocycle G) where
  one := ⟨fun _ _ ↦ 1, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  mul c₁ c₂ := ⟨fun g₁ g₂ ↦ c₁ g₁ g₂ * c₂ g₁ g₂, fun _ ↦ by simp, fun _ ↦ by simp,
    fun g₁ g₂ g₃ ↦ by
      have h := isNormalizedTwoCocycle_mul c₁.isNormalizedTwoCocycle c₂.isNormalizedTwoCocycle
      exact h.2.2 g₁ g₂ g₃⟩
  inv c := ⟨fun g₁ g₂ ↦ (c g₁ g₂)⁻¹, fun _ ↦ by simp, fun _ ↦ by simp, fun g₁ g₂ g₃ ↦ by
    have h := isNormalizedTwoCocycle_inv c.isNormalizedTwoCocycle; exact h.2.2 g₁ g₂ g₃⟩
  mul_assoc c₁ c₂ c₃ := TwoCocycle.ext <| funext fun g₁ ↦ funext fun g₂ ↦ mul_assoc _ _ _
  one_mul c := TwoCocycle.ext <| funext fun g₁ ↦ funext fun g₂ ↦ one_mul (c g₁ g₂)
  mul_one c := TwoCocycle.ext <| funext fun g₁ ↦ funext fun g₂ ↦ mul_one (c g₁ g₂)
  inv_mul_cancel c := TwoCocycle.ext <| funext fun g₁ ↦ funext fun g₂ ↦ inv_mul_cancel (c g₁ g₂)
  mul_comm c₁ c₂ := TwoCocycle.ext <| funext fun g₁ ↦ funext fun g₂ ↦ mul_comm _ _

/-- Evaluation of the trivial `TwoCocycle`. -/
@[simp] theorem one_apply (g₁ g₂ : G) : (1 : TwoCocycle G) g₁ g₂ = 1 := by rfl
/-- Evaluation of the product of two `TwoCocycle`s. -/
@[simp] theorem mul_apply (c₁ c₂ : TwoCocycle G) (g₁ g₂ : G) :
    (c₁ * c₂) g₁ g₂ = c₁ g₁ g₂ * c₂ g₁ g₂ := by rfl
/-- Evaluation of the inverse of a `TwoCocycle`. -/
@[simp] theorem inv_apply (c : TwoCocycle G) (g₁ g₂ : G) : (c⁻¹) g₁ g₂ = (c g₁ g₂)⁻¹ := by rfl

/-- Bundled coboundary `TwoCocycle` of a normalized cochain `β : G → ℂˣ` with `β 1 = 1`. -/
def coboundary (β : G → ℂˣ) (h1 : β 1 = 1) : TwoCocycle G :=
  ⟨coboundaryCocycle β, (isNormalizedTwoCocycle_coboundaryCocycle h1).1,
   (isNormalizedTwoCocycle_coboundaryCocycle h1).2.1,
   (isNormalizedTwoCocycle_coboundaryCocycle h1).2.2⟩

/-- Evaluation of `TwoCocycle.coboundary`. -/
theorem coboundary_apply (β : G → ℂˣ) (h1 : β 1 = 1) (g₁ g₂ : G) :
    coboundary β h1 g₁ g₂ = β g₁ * β g₂ * (β (g₁ * g₂))⁻¹ := by rfl

/-- Pullback of a `TwoCocycle` along a group homomorphism `f : H →* G`. -/
def comap {H : Type*} [Group H] (f : H →* G) (c : TwoCocycle G) : TwoCocycle H :=
  ⟨fun h₁ h₂ ↦ c (f h₁) (f h₂), fun _ ↦ by simp, fun _ ↦ by simp,
   fun h₁ h₂ h₃ ↦ by simpa [map_mul] using c.cocycle (f h₁) (f h₂) (f h₃)⟩

/-- Evaluation of `TwoCocycle.comap`. -/
@[simp] theorem comap_apply {H : Type*} [Group H] (f : H →* G) (c : TwoCocycle G) (h₁ h₂ : H) :
    c.comap f h₁ h₂ = c (f h₁) (f h₂) := by rfl

end TwoCocycle
end TwoCocycles

/-- The metaplectic central extension `Mp_c(G) = G ×_c ℂˣ` determined by `c : TwoCocycle G`. -/
@[ext]
structure MetaplecticExt {G : Type*} [Group G] (c : TwoCocycle G) where
  /-- The projected element in `G`. -/
  base : G
  /-- The central phase coordinate in `ℂˣ`. -/
  phase : ℂˣ

section MetaplecticExt
variable {G : Type*} [Group G] {c : TwoCocycle G}

/-- Canonical group structure on `MetaplecticExt c`. -/
instance instGroupMetaplecticExt : Group (MetaplecticExt c) where
  one := ⟨1, 1⟩
  mul x y := ⟨x.base * y.base, x.phase * y.phase * c x.base y.base⟩
  inv x := ⟨x.base⁻¹, x.phase⁻¹ * (c x.base x.base⁻¹)⁻¹⟩
  mul_assoc x y z := MetaplecticExt.ext (mul_assoc _ _ _) <| by
    change x.phase * y.phase * c x.base y.base * z.phase * c (x.base * y.base) z.base =
      x.phase * (y.phase * z.phase * c y.base z.base) * c x.base (y.base * z.base)
    calc _ = (x.phase * y.phase * z.phase) * (c x.base y.base * c (x.base * y.base) z.base) := by
            ac_rfl
      _ = (x.phase * y.phase * z.phase) * (c x.base (y.base * z.base) * c y.base z.base) := by
            rw [c.cocycle]
      _ = _ := by ac_rfl
  one_mul x := MetaplecticExt.ext (one_mul _) <| by change 1 * x.phase * c 1 x.base = x.phase; simp
  mul_one x := MetaplecticExt.ext (mul_one _) <| by change x.phase * 1 * c x.base 1 = x.phase; simp
  inv_mul_cancel x := MetaplecticExt.ext (inv_mul_cancel _) <| by
    change x.phase⁻¹ * (c x.base x.base⁻¹)⁻¹ * x.phase * c x.base⁻¹ x.base = 1
    rw [c.inv_symm]
    calc _ = (x.phase⁻¹ * x.phase) * ((c x.base x.base⁻¹)⁻¹ * c x.base x.base⁻¹) := by ac_rfl
      _ = 1 := by simp

/-- Base coordinate of `1 : MetaplecticExt c`. -/
@[simp] theorem metaplecticExt_one_base : (1 : MetaplecticExt c).base = 1 := by rfl
/-- Phase coordinate of `1 : MetaplecticExt c`. -/
@[simp] theorem metaplecticExt_one_phase : (1 : MetaplecticExt c).phase = 1 := by rfl
/-- Base coordinate of a product in `MetaplecticExt c`. -/
@[simp] theorem metaplecticExt_mul_base (x y : MetaplecticExt c) :
    (x * y).base = x.base * y.base := by rfl
/-- Phase coordinate of a product in `MetaplecticExt c`. -/
@[simp] theorem metaplecticExt_mul_phase (x y : MetaplecticExt c) :
    (x * y).phase = x.phase * y.phase * c x.base y.base := by rfl
/-- Base coordinate of an inverse in `MetaplecticExt c`. -/
@[simp] theorem metaplecticExt_inv_base (x : MetaplecticExt c) : x⁻¹.base = x.base⁻¹ := by rfl
/-- Phase coordinate of an inverse in `MetaplecticExt c`. -/
@[simp] theorem metaplecticExt_inv_phase (x : MetaplecticExt c) :
    x⁻¹.phase = x.phase⁻¹ * (c x.base x.base⁻¹)⁻¹ := by rfl

/-- Central inclusion `ℂˣ →* MetaplecticExt c`. -/
def mpPhaseIncl (c : TwoCocycle G) : ℂˣ →* MetaplecticExt c where
  toFun z := ⟨1, z⟩
  map_one' := rfl
  map_mul' _ _ := by apply MetaplecticExt.ext <;> simp

/-- Projection homomorphism `MetaplecticExt c →* G`. -/
def mpProj (c : TwoCocycle G) : MetaplecticExt c →* G where
  toFun x := x.base
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `mpPhaseIncl`. -/
@[simp] theorem mpPhaseIncl_apply (c : TwoCocycle G) (z : ℂˣ) : mpPhaseIncl c z = ⟨1, z⟩ := by rfl
/-- Evaluation of `mpProj`. -/
@[simp] theorem mpProj_apply (c : TwoCocycle G) (x : MetaplecticExt c) : mpProj c x = x.base := by
  rfl
/-- `mpPhaseIncl c` is injective. -/
theorem mpPhaseIncl_injective (c : TwoCocycle G) : Function.Injective (mpPhaseIncl c) :=
  fun _ _ h ↦ congrArg MetaplecticExt.phase h
/-- `mpProj c` is surjective. -/
theorem mpProj_surjective (c : TwoCocycle G) : Function.Surjective (mpProj c) :=
  fun g ↦ ⟨⟨g, 1⟩, rfl⟩
/-- Exactness composition `(mpProj c).comp (mpPhaseIncl c) = 1`. -/
theorem mpProj_comp_mpPhaseIncl (c : TwoCocycle G) : (mpProj c).comp (mpPhaseIncl c) = 1 := by
  ext _; rfl
/-- Kernel characterization of `mpProj c`: `ker (mpProj c) = range (mpPhaseIncl c)`. -/
theorem mem_ker_mpProj_iff (c : TwoCocycle G) (x : MetaplecticExt c) :
    x ∈ (mpProj c).ker ↔ ∃ z : ℂˣ, mpPhaseIncl c z = x :=
  ⟨fun hx ↦ ⟨x.phase, MetaplecticExt.ext hx.symm rfl⟩, fun ⟨_, hz⟩ ↦ hz ▸ rfl⟩
/-- The image of `mpPhaseIncl c` is central in `MetaplecticExt c`. -/
theorem mpPhaseIncl_mem_center (c : TwoCocycle G) (z : ℂˣ) :
    mpPhaseIncl c z ∈ Subgroup.center (MetaplecticExt c) :=
  Subgroup.mem_center_iff.mpr fun _ ↦ MetaplecticExt.ext (by simp) (by simp [mul_comm])

/-- Splitting homomorphism `s : G →* MetaplecticExt c` sending `g ↦ ⟨g, β g⟩`. -/
def mpSplittingHom (c : TwoCocycle G) (β : G → ℂˣ)
    (hβ : ∀ g₁ g₂, β (g₁ * g₂) = β g₁ * β g₂ * c g₁ g₂) : G →* MetaplecticExt c where
  toFun g := ⟨g, β g⟩
  map_one' := MetaplecticExt.ext rfl <|
    mul_left_cancel ((by simpa using hβ 1 1 : β 1 = β 1 * β 1).symm.trans (mul_one (β 1)).symm)
  map_mul' g₁ g₂ := MetaplecticExt.ext rfl (hβ g₁ g₂)

/-- `mpSplittingHom` is a section of `mpProj c`. -/
theorem mpProj_comp_mpSplittingHom (c : TwoCocycle G) (β : G → ℂˣ)
    (hβ : ∀ g₁ g₂, β (g₁ * g₂) = β g₁ * β g₂ * c g₁ g₂) :
    (mpProj c).comp (mpSplittingHom c β hβ) = MonoidHom.id G := by ext _; rfl

/-- Characterization of section splittings `g ↦ ⟨g, β g⟩` of `MetaplecticExt c`. -/
theorem mpSplitting_iff (c : TwoCocycle G) (β : G → ℂˣ) :
    (∃ s : G →* MetaplecticExt c, ∀ g, s g = ⟨g, β g⟩) ↔
      ∀ g₁ g₂, β (g₁ * g₂) = β g₁ * β g₂ * c g₁ g₂ :=
  ⟨fun ⟨s, hs⟩ g₁ g₂ ↦ by simpa [hs] using congrArg MetaplecticExt.phase (s.map_mul g₁ g₂),
   fun hβ ↦ ⟨mpSplittingHom c β hβ, fun _ ↦ rfl⟩⟩

/-- Cohomologous 2-cocycles `c` and `c * coboundary β` yield isomorphic metaplectic extensions. -/
def mpCoboundaryIso (c : TwoCocycle G) (β : G → ℂˣ) (h1 : β 1 = 1) :
    MetaplecticExt c ≃* MetaplecticExt (c * TwoCocycle.coboundary β h1) where
  toFun x := ⟨x.base, x.phase * (β x.base)⁻¹⟩
  invFun y := ⟨y.base, y.phase * β y.base⟩
  left_inv _ := by apply MetaplecticExt.ext <;> simp
  right_inv _ := by apply MetaplecticExt.ext <;> simp
  map_mul' x y := MetaplecticExt.ext rfl <| by
    simp only [metaplecticExt_mul_phase, metaplecticExt_mul_base, TwoCocycle.mul_apply,
      TwoCocycle.coboundary_apply]
    calc _ = (x.phase * y.phase * c x.base y.base * (β (x.base * y.base))⁻¹) *
            (((β x.base)⁻¹ * β x.base) * ((β y.base)⁻¹ * β y.base)) := by simp
      _ = _ := by ac_rfl

end MetaplecticExt

section ProjectiveRep

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

private theorem units_eq_of_smul_equiv_eq [Nontrivial V] {e : V ≃ₗ[ℂ] V} {u₁ u₂ : ℂˣ}
    (h : (u₁ : ℂ) • e.toLinearMap = (u₂ : ℂ) • e.toLinearMap) : u₁ = u₂ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hval := LinearMap.congr_fun h (e.symm v)
  simp only [LinearMap.smul_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hval
  exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, hval,
    sub_self])).resolve_right hv))

/-- Normalized 2-cocycle extracted from a projective representation `ω : G → (V ≃ₗ[ℂ] V)` on a
nontrivial `ℂ`-vector space `V`. -/
noncomputable def projectiveRepCocycle [Nontrivial V] (ω : G → (V ≃ₗ[ℂ] V))
    (h1 : ω 1 = LinearEquiv.refl ℂ V)
    (hproj : ∀ g₁ g₂ : G, ∃ c : ℂˣ, (ω g₁ * ω g₂).toLinearMap =
      (c : ℂ) • (ω (g₁ * g₂)).toLinearMap) :
    TwoCocycle G where
  toFun g₁ g₂ := Classical.choose (hproj g₁ g₂)
  one_left' g := units_eq_of_smul_equiv_eq (e := ω g) <| LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun (Classical.choose_spec (hproj 1 g)) v
    simp only [LinearEquiv.coe_coe, mul_apply_eq_comp, h1, LinearEquiv.refl_apply, one_mul,
      LinearMap.smul_apply, Units.val_one, one_smul] at hv ⊢
    exact hv.symm
  one_right' g := units_eq_of_smul_equiv_eq (e := ω g) <| LinearMap.ext fun v ↦ by
    have hv := LinearMap.congr_fun (Classical.choose_spec (hproj g 1)) v
    simp only [LinearEquiv.coe_coe, mul_apply_eq_comp, h1, LinearEquiv.refl_apply, mul_one,
      LinearMap.smul_apply, Units.val_one, one_smul] at hv ⊢
    exact hv.symm
  cocycle' g₁ g₂ g₃ := by
    set c12 := Classical.choose (hproj g₁ g₂); set c12_3 := Classical.choose (hproj (g₁ * g₂) g₃)
    set c23 := Classical.choose (hproj g₂ g₃); set c1_23 := Classical.choose (hproj g₁ (g₂ * g₃))
    have hL : ((ω g₁ * ω g₂) * ω g₃).toLinearMap =
        ((c12 * c12_3 : ℂˣ) : ℂ) • (ω ((g₁ * g₂) * g₃)).toLinearMap := LinearMap.ext fun v ↦ by
      have a1 := LinearMap.congr_fun (Classical.choose_spec (hproj g₁ g₂)) (ω g₃ v)
      have a2 := LinearMap.congr_fun (Classical.choose_spec (hproj (g₁ * g₂) g₃)) v
      simp only [LinearEquiv.coe_coe, mul_apply_eq_comp, LinearMap.smul_apply] at a1 a2 ⊢
      rw [a1, a2, Units.val_mul, mul_smul]
    have hR : (ω g₁ * (ω g₂ * ω g₃)).toLinearMap =
        ((c1_23 * c23 : ℂˣ) : ℂ) • (ω (g₁ * (g₂ * g₃))).toLinearMap := LinearMap.ext fun v ↦ by
      have b1 := LinearMap.congr_fun (Classical.choose_spec (hproj g₂ g₃)) v
      have b2 := LinearMap.congr_fun (Classical.choose_spec (hproj g₁ (g₂ * g₃))) v
      simp only [LinearEquiv.coe_coe, mul_apply_eq_comp, LinearMap.smul_apply] at b1 b2 ⊢
      rw [b1, map_smul, b2, Units.val_mul, mul_comm, mul_smul]
    rw [mul_assoc, mul_assoc] at hL; exact units_eq_of_smul_equiv_eq (hL.symm.trans hR)

/-- Defining specification of `projectiveRepCocycle`. -/
theorem projectiveRepCocycle_spec [Nontrivial V] (ω : G → (V ≃ₗ[ℂ] V))
    (h1 : ω 1 = LinearEquiv.refl ℂ V)
    (hproj : ∀ g₁ g₂ : G, ∃ c : ℂˣ, (ω g₁ * ω g₂).toLinearMap = (c : ℂ) • (ω (g₁ * g₂)).toLinearMap)
    (g₁ g₂ : G) :
    (ω g₁ * ω g₂).toLinearMap =
      ((projectiveRepCocycle ω h1 hproj g₁ g₂ : ℂˣ) : ℂ) • (ω (g₁ * g₂)).toLinearMap :=
  Classical.choose_spec (hproj g₁ g₂)

/-- Genuine linear representation `MetaplecticExt (projectiveRepCocycle ...) →* Module.End ℂ V`. -/
noncomputable def projectiveRepLift [Nontrivial V] (ω : G → (V ≃ₗ[ℂ] V))
    (h1 : ω 1 = LinearEquiv.refl ℂ V)
    (hproj : ∀ g₁ g₂ : G, ∃ c : ℂˣ, (ω g₁ * ω g₂).toLinearMap =
      (c : ℂ) • (ω (g₁ * g₂)).toLinearMap) :
    MetaplecticExt (projectiveRepCocycle ω h1 hproj) →* Module.End ℂ V where
  toFun x := (x.phase : ℂ) • (ω x.base).toLinearMap
  map_one' := by
    simp only [metaplecticExt_one_phase, metaplecticExt_one_base, Units.val_one, one_smul, h1]; rfl
  map_mul' x y := LinearMap.ext fun v ↦ by
    have hspec := LinearMap.congr_fun (projectiveRepCocycle_spec ω h1 hproj x.base y.base) v
    simp only [LinearEquiv.coe_coe, mul_apply_eq_comp, LinearMap.smul_apply] at hspec
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, LinearEquiv.coe_coe,
      metaplecticExt_mul_phase, metaplecticExt_mul_base, Units.val_mul, map_smul, hspec]
    rw [smul_smul, smul_smul]; congr 1; ring

/-- Evaluation of `projectiveRepLift`. -/
theorem projectiveRepLift_apply [Nontrivial V] (ω : G → (V ≃ₗ[ℂ] V))
    (h1 : ω 1 = LinearEquiv.refl ℂ V)
    (hproj : ∀ g₁ g₂ : G, ∃ c : ℂˣ, (ω g₁ * ω g₂).toLinearMap = (c : ℂ) • (ω (g₁ * g₂)).toLinearMap)
    (x : MetaplecticExt (projectiveRepCocycle ω h1 hproj)) (v : V) :
    projectiveRepLift ω h1 hproj x v = (x.phase : ℂ) • ω x.base v := by rfl

/-- Stone–von Neumann projective Weil 2-cocycle from invertible Heisenberg intertwiners. -/
noncomputable def schrodingerWeilCocycle {F X Y : Type*} [CommRing F] [Invertible (2 : F)]
    [AddCommGroup X] [Module F X] [Finite X] [AddCommGroup Y] [Module F Y] [Finite Y]
    (β : X →ₗ[F] Y →ₗ[F] F) (ψ : AddChar F ℂ) (hL : ∀ x : X, x ≠ 0 → ∃ y : Y, ψ (β x y) ≠ 1)
    (α : G →* MulAut (HeisenbergGroup (polarizedSympForm β))) (ω : G → ((X → ℂ) ≃ₗ[ℂ] (X → ℂ)))
    (h1 : ω 1 = LinearEquiv.refl ℂ (X → ℂ))
    (hinter : ∀ g h, (ω g).toLinearMap.comp (schrodingerRep β ψ h) =
      (schrodingerRep β ψ (α g h)).comp (ω g).toLinearMap) : TwoCocycle G :=
  projectiveRepCocycle ω h1 fun g₁ g₂ ↦
    schrodinger_intertwiner_unique_units β ψ hL (α (g₁ * g₂)).toMonoidHom
      (ω g₁ * ω g₂) (ω (g₁ * g₂))
      (fun h ↦ LinearMap.ext fun f ↦ funext fun x ↦ by
        have h2 := LinearMap.congr_fun (hinter g₂ h) f
        have h1' := LinearMap.congr_fun (hinter g₁ (α g₂ h)) (ω g₂ f)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h2 h1'
        change ω g₁ (ω g₂ (schrodingerRep β ψ h f)) x =
          schrodingerRep β ψ (α (g₁ * g₂) h) (ω g₁ (ω g₂ f)) x
        rw [h2, h1', map_mul]; rfl)
      (hinter (g₁ * g₂))

end ProjectiveRep

section RaoPerrinHilbertCocycle

variable {F G : Type*} [Field F] [Group G]

/-- The Hilbert symbol `(a, b)_F` viewed as a unit in `ℂˣ`. -/
noncomputable def hilbertSymbolUnit (W : LocalWeilFactor F) (hQ : IsQuadraticNormCharacter W)
    (a b : Fˣ) : ℂˣ :=
  Units.mk0 (W.hilbertSymbol a b) (by rcases hQ.1 a b a.ne_zero b.ne_zero with h | h <;> simp [h])

/-- Coercion of `hilbertSymbolUnit` to `ℂ`. -/
@[simp] theorem coe_hilbertSymbolUnit (W : LocalWeilFactor F) (hQ : IsQuadraticNormCharacter W)
    (a b : Fˣ) : (hilbertSymbolUnit W hQ a b : ℂ) = W.hilbertSymbol a b := by rfl

private theorem hilbertSymbol_one_right (W : LocalWeilFactor F) (hQ : IsQuadraticNormCharacter W)
    (a : Fˣ) : W.hilbertSymbol a 1 = 1 := by
  have h1 : W.hilbertSymbol a 1 = W.hilbertSymbol a 1 * W.hilbertSymbol a 1 := by
    have := hQ.2.1 1 1 a one_ne_zero one_ne_zero a.ne_zero
    rw [mul_one, hQ.2.2.1 1 a one_ne_zero a.ne_zero] at this; exact this
  rcases hQ.1 a 1 a.ne_zero one_ne_zero with h | h
  · exact h
  · rw [h] at h1; norm_num at h1

private theorem hilbertSymbol_one_left (W : LocalWeilFactor F) (hQ : IsQuadraticNormCharacter W)
    (b : Fˣ) : W.hilbertSymbol 1 b = 1 := by
  rw [hQ.2.2.1 1 b one_ne_zero b.ne_zero]; exact hilbertSymbol_one_right W hQ b

/-- Bimultiplicativity of `hilbertSymbolUnit` in the first argument. -/
theorem hilbertSymbolUnit_mul_left (W : LocalWeilFactor F) (hQ : IsQuadraticNormCharacter W)
    (a₁ a₂ b : Fˣ) :
    hilbertSymbolUnit W hQ (a₁ * a₂) b =
      hilbertSymbolUnit W hQ a₁ b * hilbertSymbolUnit W hQ a₂ b :=
  Units.ext (hQ.2.1 a₁ a₂ b a₁.ne_zero a₂.ne_zero b.ne_zero)

/-- Bimultiplicativity of `hilbertSymbolUnit` in the second argument. -/
theorem hilbertSymbolUnit_mul_right (W : LocalWeilFactor F) (hQ : IsQuadraticNormCharacter W)
    (a b₁ b₂ : Fˣ) :
    hilbertSymbolUnit W hQ a (b₁ * b₂) =
      hilbertSymbolUnit W hQ a b₁ * hilbertSymbolUnit W hQ a b₂ := by
  apply Units.ext; simp only [coe_hilbertSymbolUnit, Units.val_mul]
  rw [hQ.2.2.1 a (b₁ * b₂ : F) a.ne_zero (mul_ne_zero b₁.ne_zero b₂.ne_zero),
    hQ.2.1 b₁ b₂ a b₁.ne_zero b₂.ne_zero a.ne_zero,
    hQ.2.2.1 b₁ a b₁.ne_zero a.ne_zero, hQ.2.2.1 b₂ a b₂.ne_zero a.ne_zero]

/-- Symmetry of `hilbertSymbolUnit`. -/
theorem hilbertSymbolUnit_comm (W : LocalWeilFactor F) (hQ : IsQuadraticNormCharacter W)
    (a b : Fˣ) : hilbertSymbolUnit W hQ a b = hilbertSymbolUnit W hQ b a :=
  Units.ext (hQ.2.2.1 a b a.ne_zero b.ne_zero)

/-- Hilbert-symbol cup-product 2-cocycle `(g₁, g₂) ↦ (χ₁ g₁, χ₂ g₂)_F`. -/
noncomputable def hilbertCupCocycle (W : LocalWeilFactor F) (hQ : IsQuadraticNormCharacter W)
    (χ₁ χ₂ : G →* Fˣ) : TwoCocycle G where
  toFun g₁ g₂ := hilbertSymbolUnit W hQ (χ₁ g₁) (χ₂ g₂)
  one_left' g := Units.ext (by simpa using hilbertSymbol_one_left W hQ (χ₂ g))
  one_right' g := Units.ext (by simpa using hilbertSymbol_one_right W hQ (χ₁ g))
  cocycle' _ _ _ := by
    simp only [map_mul, hilbertSymbolUnit_mul_left, hilbertSymbolUnit_mul_right, mul_assoc]

/-- Evaluation of `hilbertCupCocycle`. -/
theorem hilbertCupCocycle_apply (W : LocalWeilFactor F) (hQ : IsQuadraticNormCharacter W)
    (χ₁ χ₂ : G →* Fˣ) (g₁ g₂ : G) :
    hilbertCupCocycle W hQ χ₁ χ₂ g₁ g₂ = hilbertSymbolUnit W hQ (χ₁ g₁) (χ₂ g₂) := by rfl

/-- Rao–Perrin Hilbert-symbol metaplectic 2-cocycle
`(g₁, g₂) ↦ (x g₁, x g₂)_F * ((-1)^{j g₁}, x g₂)_F`. -/
noncomputable def raoPerrinHilbertCocycle (W : LocalWeilFactor F) (hQ : IsQuadraticNormCharacter W)
    (x : G →* Fˣ) (j : G →* Multiplicative ℤ) : TwoCocycle G :=
  hilbertCupCocycle W hQ x x *
    hilbertCupCocycle W hQ ⟨⟨fun g ↦ (-1 : Fˣ) ^ (Multiplicative.toAdd (j g)), by simp⟩,
      fun _ _ ↦ by simp [zpow_add]⟩ x

/-- Evaluation of `raoPerrinHilbertCocycle`. -/
theorem raoPerrinHilbertCocycle_apply (W : LocalWeilFactor F) (hQ : IsQuadraticNormCharacter W)
    (x : G →* Fˣ) (j : G →* Multiplicative ℤ) (g₁ g₂ : G) :
    raoPerrinHilbertCocycle W hQ x j g₁ g₂ =
      hilbertSymbolUnit W hQ (x g₁) (x g₂) *
        hilbertSymbolUnit W hQ ((-1 : Fˣ) ^ (Multiplicative.toAdd (j g₁))) (x g₂) := by rfl

private theorem unaryWeil_ne_zero {W : LocalWeilFactor F} (hW : IsLocalWeilFactor W)
    {c : F} (hc : c ≠ 0) : W.unaryWeil c ≠ 0 := by
  obtain ⟨k, hk⟩ := hW.2.1 c hc
  have hk' : (weilEighthRoot (Multiplicative.ofAdd k) : ℂ) = weilEighthRootMod k :=
    coe_weilEighthRoot (Multiplicative.ofAdd k)
  rw [hk, ← hk']
  exact (weilEighthRoot (Multiplicative.ofAdd k)).ne_zero

private theorem binaryNormWeil_eq (W : LocalWeilFactor F) (c : F) :
    W.binaryNormWeil c = W.unaryWeil 1 * W.unaryWeil (-c) := rfl

/-- Perrin–Kudla coboundary identity: `γ_F(a, ψ) * γ_F(b, ψ) = (a, b)_F * γ_F(a * b, ψ)`. -/
theorem binaryNormWeil_mul_eq_hilbertSymbol_mul [CharZero F]
    {W : LocalWeilFactor F} (hW : IsLocalWeilFactor W) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    W.binaryNormWeil a * W.binaryNormWeil b = W.hilbertSymbol a b * W.binaryNormWeil (a * b) := by
  have hbn_ne : W.binaryNormWeil a ≠ 0 :=
    mul_ne_zero (unaryWeil_ne_zero hW one_ne_zero) (unaryWeil_ne_zero hW (neg_ne_zero.mpr ha))
  have h4 := hW.2.2.2.2 (-b) a (neg_ne_zero.mpr hb) ha
  rw [show -a * (-b) = a * b by ring] at h4
  have h4' := (div_eq_iff hbn_ne).mp h4
  have hstep1 : W.binaryNormWeil b =
      W.hilbertSymbol (-b) a * W.binaryNormWeil a * W.binaryNormWeil (a * b) := by
    have hmul1 := hW.2.2.2.1 (a * b) (mul_ne_zero ha hb)
    calc W.binaryNormWeil b
        = W.unaryWeil 1 * W.unaryWeil (-b) * (W.unaryWeil (a * b) * W.unaryWeil (-(a * b))) := by
            rw [hmul1, mul_one, binaryNormWeil_eq]
      _ = W.unaryWeil 1 * (W.unaryWeil (-b) * W.unaryWeil (a * b)) * W.unaryWeil (-(a * b)) := by
            ring
      _ = W.hilbertSymbol (-b) a * W.binaryNormWeil a * W.binaryNormWeil (a * b) := by
            rw [h4', binaryNormWeil_eq W (a * b)]; ring
  have hhilb_split : W.hilbertSymbol (-b) a = W.hilbertSymbol (-1) a * W.hilbertSymbol b a := by
    rw [show -b = (-1 : F) * b by ring]
    exact hW.1.2.1 (-1) b a (neg_ne_zero.mpr one_ne_zero) hb ha
  have hhilb_sq : W.hilbertSymbol (-1) a * W.hilbertSymbol (-1) a = 1 := by
    rcases hW.1.1 (-1) a (neg_ne_zero.mpr one_ne_zero) ha with h | h <;> simp [h]
  calc W.binaryNormWeil a * W.binaryNormWeil b
      = (W.hilbertSymbol (-1) a * W.hilbertSymbol (-1) a) * W.hilbertSymbol a b *
          W.binaryNormWeil (a * b) := by
        rw [hstep1, show W.binaryNormWeil a * (W.hilbertSymbol (-b) a * W.binaryNormWeil a *
          W.binaryNormWeil (a * b)) = W.hilbertSymbol (-b) a * W.binaryNormWeil a ^ 2 *
          W.binaryNormWeil (a * b) by ring, hhilb_split,
          binaryNormWeil_sq_eq_hilbertSymbol hW ha, hW.1.2.2.1 b a hb ha]; ring
    _ = W.hilbertSymbol a b * W.binaryNormWeil (a * b) := by rw [hhilb_sq, one_mul]

/-- The binary norm Weil factor `W.binaryNormWeil a` as a unit in `ℂˣ` for `a : Fˣ`. -/
noncomputable def binaryNormWeilUnit {W : LocalWeilFactor F} (hW : IsLocalWeilFactor W)
    (a : Fˣ) : ℂˣ :=
  Units.mk0 (W.binaryNormWeil a) (mul_ne_zero (unaryWeil_ne_zero hW one_ne_zero)
    (unaryWeil_ne_zero hW (neg_ne_zero.mpr a.ne_zero)))

/-- Coercion of `binaryNormWeilUnit` to `ℂ`. -/
@[simp] theorem coe_binaryNormWeilUnit {W : LocalWeilFactor F} (hW : IsLocalWeilFactor W) (a : Fˣ) :
    (binaryNormWeilUnit hW a : ℂ) = W.binaryNormWeil a := by rfl

/-- The diagonal Hilbert-symbol 2-cocycle `(χ g₁, χ g₂)_F` equals the coboundary of
`g ↦ binaryNormWeilUnit hW (χ g)`. -/
theorem hilbertCupCocycle_diag_eq_coboundary [CharZero F]
    {W : LocalWeilFactor F} (hW : IsLocalWeilFactor W) (χ : G →* Fˣ) :
    hilbertCupCocycle W hW.1 χ χ =
      TwoCocycle.coboundary (fun g ↦ binaryNormWeilUnit hW (χ g)) (Units.ext (by
        simpa [binaryNormWeil_eq] using hW.2.2.2.1 1 one_ne_zero)) := by
  ext g₁ g₂
  have h := binaryNormWeil_mul_eq_hilbertSymbol_mul hW (χ g₁).ne_zero (χ g₂).ne_zero
  simp only [hilbertCupCocycle_apply, TwoCocycle.coboundary_apply, Units.val_mul,
    coe_hilbertSymbolUnit, coe_binaryNormWeilUnit, map_mul]
  rw [Units.val_inv_eq_inv_val (binaryNormWeilUnit hW (χ g₁ * χ g₂)), coe_binaryNormWeilUnit,
    Units.val_mul, h]
  have hne : W.binaryNormWeil ((χ g₁ : F) * (χ g₂ : F)) ≠ 0 := by
    simpa [coe_binaryNormWeilUnit, Units.val_mul] using
      (binaryNormWeilUnit hW (χ g₁ * χ g₂)).ne_zero
  field_simp [hne]

/-- Explicit Perrin–Kudla splitting homomorphism
`G →* MetaplecticExt (hilbertCupCocycle W hW.1 χ χ)`. -/
noncomputable def hilbertCupCocycleDiagSplitting [CharZero F]
    {W : LocalWeilFactor F} (hW : IsLocalWeilFactor W) (χ : G →* Fˣ) :
    G →* MetaplecticExt (hilbertCupCocycle W hW.1 χ χ) :=
  mpSplittingHom (hilbertCupCocycle W hW.1 χ χ) (fun g ↦ (binaryNormWeilUnit hW (χ g))⁻¹)
    fun g₁ g₂ ↦ by
      have hcob := congrFun (congrFun (congrArg TwoCocycle.toFun
        (hilbertCupCocycle_diag_eq_coboundary hW χ)) g₁) g₂
      let u₁ := binaryNormWeilUnit hW (χ g₁); let u₂ := binaryNormWeilUnit hW (χ g₂)
      let u₁₂ := binaryNormWeilUnit hW (χ (g₁ * g₂))
      change u₁₂⁻¹ = u₁⁻¹ * u₂⁻¹ * hilbertCupCocycle W hW.1 χ χ g₁ g₂
      rw [show hilbertCupCocycle W hW.1 χ χ g₁ g₂ = u₁ * u₂ * u₁₂⁻¹ from hcob]
      calc u₁₂⁻¹ = u₁₂⁻¹ * ((u₁⁻¹ * u₁) * (u₂⁻¹ * u₂)) := by simp
        _ = u₁⁻¹ * u₂⁻¹ * (u₁ * u₂ * u₁₂⁻¹) := by ac_rfl

/-- `hilbertCupCocycleDiagSplitting` is a genuine section of `mpProj`. -/
theorem mpProj_comp_hilbertCupCocycleDiagSplitting [CharZero F]
    {W : LocalWeilFactor F} (hW : IsLocalWeilFactor W) (χ : G →* Fˣ) :
    (mpProj _).comp (hilbertCupCocycleDiagSplitting hW χ) = MonoidHom.id G :=
  mpProj_comp_mpSplittingHom _ _ _

end RaoPerrinHilbertCocycle

end UnitaryDualPairWeil
end PaperLib
