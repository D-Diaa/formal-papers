/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.UnitaryShimura.HermitianSpace
public import PaperLib.NumberTheory.UnitaryShimura.LocalEulerFactor
public import PaperLib.NumberTheory.UnitaryShimura.SpaceVolumeFactor
public import PaperLib.NumberTheory.UnitaryShimura.ZeroLocusLattice
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
public import Mathlib.NumberTheory.Padics.PadicIntegers

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Units

/-!
# Local Hermitian Representation Densities, Adelic Genera, and Automorphism Weights

This module develops the local and global foundational carriers for Hermitian lattice genera,
unit-norm local Euler representation factors, space-dependent volume-factor recurrences, and
concrete definite vs. indefinite unitary lattice automorphism groups over imaginary quadratic
fields:

1. **Positive-definiteness, signature splittings, and unitary lattice automorphisms**:
   `PaperLib.UnitaryShimura.HermitianSpace.IsPosDef`,
   `PaperLib.UnitaryShimura.HermitianSpace.HasSignature`,
   `PaperLib.UnitaryShimura.LatticeAut`, and global lattice isometry
   `PaperLib.UnitaryShimura.IsLatticeIsometric`
   with automorphism-group transport.
2. **$p$-adic base lattices, Hermitian genus classes, and rational genus mass**:
   `PaperLib.UnitaryShimura.padicBaseLattice`, `PaperLib.UnitaryShimura.InSameHermitianGenus`,
   `PaperLib.UnitaryShimura.HermitianGenusClass`, `PaperLib.UnitaryShimura.genusClassAutCard`,
   and the rational
   genus mass $\mathrm{Mass}(L) = \sum_{[L'] \in \mathrm{gen}(L)} |\mathrm{Aut}(L')|^{-1}$
   (`PaperLib.UnitaryShimura.hermitianGenusMass`).
3. **Unit-norm local Hermitian representation densities and rank-step telescoping**:
   unit-norm (`m = 1`) specializations of `localEulerFactorEven` and `localEulerFactorOdd` at
   unramified and ramified primes, `PaperLib.UnitaryShimura.spaceLocalInvFun`,
   `PaperLib.UnitaryShimura.genusMassStepRatio`, and `m`-step telescoping of `volFactorAProd`.
4. **Concrete definite and indefinite lattice automorphism groups over $\mathbb{Q}(\sqrt{-3})$**:
   `PaperLib.UnitaryShimura.stdLattice_full_and_selfDual`, rank-$0$ genus mass $= 1$, rank-$1$
   Eisenstein
   automorphism cardinality $= 6$
   (`PaperLib.UnitaryShimura.natCard_latticeAut_posDefRank1Neg3`), and
   infinitude of `LatticeAut` on the signature-$(1, 1)$ space `sig11Space`
   (`PaperLib.UnitaryShimura.infinite_latticeAut_sig11Space`).

## Main declarations

* `PaperLib.UnitaryShimura.HermitianSpace.IsPosDef`,
  `PaperLib.UnitaryShimura.HermitianSpace.HasSignature`,
  `PaperLib.UnitaryShimura.LatticeAut`, `PaperLib.UnitaryShimura.IsLatticeIsometric`.
* `PaperLib.UnitaryShimura.padicBaseLattice`,
  `PaperLib.UnitaryShimura.InSameHermitianGenus`,
  `PaperLib.UnitaryShimura.HermitianGenusClass`, `PaperLib.UnitaryShimura.hermitianGenusMass`,
  `PaperLib.UnitaryShimura.hermitianGenusMass_eq_inv_of_forall_isometric`.
* `PaperLib.UnitaryShimura.localEulerFactorEven_unit_eq`,
  `PaperLib.UnitaryShimura.localEulerFactorOdd_unit_unram`,
  `PaperLib.UnitaryShimura.spaceLocalInvFun`, `PaperLib.UnitaryShimura.genusMassStepRatio`,
  `PaperLib.UnitaryShimura.volFactorAProd_zero_div_eq_stepRatio`,
  `PaperLib.UnitaryShimura.volFactorAProd_zero_telescope`.
* `PaperLib.UnitaryShimura.stdLattice_full_and_selfDual`,
  `PaperLib.UnitaryShimura.hermitianGenusMass_fin_zero_eq_one`,
  `PaperLib.UnitaryShimura.natCard_latticeAut_posDefRank1Neg3`,
  `PaperLib.UnitaryShimura.infinite_latticeAut_sig11Space`.
-/

public section

open Complex Finset UnitaryShimura
open scoped NumberField Real TensorProduct

namespace PaperLib.UnitaryShimura

/-! ### 1. Positive-Definiteness, Signatures, and Unitary Lattice Automorphisms -/

section SignaturesAndAut

variable {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- A Hermitian space `(V, H)` over `(K, σ)` is **positive definite** if its underlying rational
trace quadratic form `H.quadForm` is strictly positive on every nonzero vector. -/
def HermitianSpace.IsPosDef [Module ℚ V] [IsScalarTower ℚ K V]
    (H : HermitianSpace K σ V) : Prop :=
  ∀ x : V, x ≠ 0 → 0 < H.quadForm x

/-- Defining formula for `PaperLib.UnitaryShimura.HermitianSpace.IsPosDef`. -/
theorem HermitianSpace.isPosDef_def [Module ℚ V] [IsScalarTower ℚ K V]
    (H : HermitianSpace K σ V) :
    HermitianSpace.IsPosDef H = ∀ x : V, x ≠ 0 → 0 < H.quadForm x := by
  rfl

/-- Characterization of `PaperLib.UnitaryShimura.HermitianSpace.IsPosDef`. -/
theorem HermitianSpace.isPosDef_iff [Module ℚ V] [IsScalarTower ℚ K V]
    (H : HermitianSpace K σ V) :
    HermitianSpace.IsPosDef H ↔ ∀ x : V, x ≠ 0 → 0 < H.quadForm x := by
  rfl

/-- A Hermitian space `(V, H)` has **signature `(p, q)`** if `V` splits as an `H`-orthogonal
direct sum `V₊ ⊕ V₋` of `K`-subspaces of dimensions `p` and `q` on which `H.quadForm` is
respectively positive definite and negative definite. -/
def HermitianSpace.HasSignature [Module ℚ V] [IsScalarTower ℚ K V]
    (H : HermitianSpace K σ V) (p q : ℕ) : Prop :=
  ∃ Vpos Vneg : Submodule K V,
    IsCompl Vpos Vneg ∧
    (∀ x ∈ Vpos, ∀ y ∈ Vneg, H.form x y = 0) ∧
    Module.finrank K Vpos = p ∧
    Module.finrank K Vneg = q ∧
    (∀ x ∈ Vpos, x ≠ 0 → 0 < H.quadForm x) ∧
    (∀ y ∈ Vneg, y ≠ 0 → H.quadForm y < 0)

/-- Defining formula for `PaperLib.UnitaryShimura.HermitianSpace.HasSignature`. -/
theorem HermitianSpace.hasSignature_def [Module ℚ V] [IsScalarTower ℚ K V]
    (H : HermitianSpace K σ V) (p q : ℕ) :
    HermitianSpace.HasSignature H p q =
      ∃ Vpos Vneg : Submodule K V,
        IsCompl Vpos Vneg ∧
        (∀ x ∈ Vpos, ∀ y ∈ Vneg, H.form x y = 0) ∧
        Module.finrank K Vpos = p ∧
        Module.finrank K Vneg = q ∧
        (∀ x ∈ Vpos, x ≠ 0 → 0 < H.quadForm x) ∧
        (∀ y ∈ Vneg, y ≠ 0 → H.quadForm y < 0) := by
  rfl

/-- If `H` has signature `(p, q)` on a finite-dimensional `K`-space `V`, `finrank K V = p + q`. -/
theorem HermitianSpace.HasSignature.finrank_eq_add [FiniteDimensional K V]
    [Module ℚ V] [IsScalarTower ℚ K V] {H : HermitianSpace K σ V} {p q : ℕ}
    (hsig : HermitianSpace.HasSignature H p q) :
    Module.finrank K V = p + q := by
  obtain ⟨Vpos, Vneg, hcompl, _, hp, hq, _, _⟩ := hsig
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq Vpos Vneg
  rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hp, hq] at hsup
  exact hsup

/-- On a finite-dimensional space `V`, `H.HasSignature (finrank K V) 0` holds iff `H.IsPosDef`. -/
theorem HermitianSpace.hasSignature_zero_right_iff [FiniteDimensional K V]
    [Module ℚ V] [IsScalarTower ℚ K V] (H : HermitianSpace K σ V) :
    HermitianSpace.HasSignature H (Module.finrank K V) 0 ↔ HermitianSpace.IsPosDef H := by
  constructor
  · rintro ⟨Vpos, Vneg, hcompl, _, _, hq, hpos, _⟩ x hx
    have hbot : Vneg = ⊥ := Submodule.finrank_eq_zero.mp hq
    have htop : Vpos = ⊤ := by
      have hsup := hcompl.sup_eq_top
      rwa [hbot, sup_bot_eq] at hsup
    exact hpos x (htop ▸ Submodule.mem_top) hx
  · intro hpos
    refine ⟨⊤, ⊥, isCompl_top_bot, ?_, finrank_top K V, finrank_bot K V, ?_, ?_⟩
    · intro x _ y hy
      rw [(Submodule.mem_bot K).mp hy, map_zero]
    · intro x _ hx
      exact hpos x hx
    · intro y hy hy0
      exact False.elim (hy0 ((Submodule.mem_bot K).mp hy))

/-- The unitary automorphism group `Aut(H, L)` of an `𝓞 K`-lattice `L ⊆ V`, realized as the
subgroup of `K`-linear equivalences of `V` preserving `H.form` and stabilizing `L`. -/
def LatticeAut [Module (𝓞 K) V]
    (H : HermitianSpace K σ V) (L : Submodule (𝓞 K) V) : Subgroup (V ≃ₗ[K] V) where
  carrier := {f : V ≃ₗ[K] V | (∀ x y : V, H.form (f x) (f y) = H.form x y) ∧
    ∀ v : V, f v ∈ L ↔ v ∈ L}
  one_mem' := ⟨fun _ _ ↦ rfl, fun _ ↦ Iff.rfl⟩
  mul_mem' {f g} hf hg :=
    ⟨fun x y ↦ (hf.1 (g x) (g y)).trans (hg.1 x y),
      fun v ↦ (hf.2 (g v)).trans (hg.2 v)⟩
  inv_mem' {f} hf :=
    ⟨fun x y ↦ by
        change H.form (f.symm x) (f.symm y) = H.form x y
        calc H.form (f.symm x) (f.symm y)
            = H.form (f (f.symm x)) (f (f.symm y)) := (hf.1 (f.symm x) (f.symm y)).symm
          _ = H.form x y := by rw [f.apply_symm_apply, f.apply_symm_apply],
      fun v ↦ by
        change f.symm v ∈ L ↔ v ∈ L
        have hv := hf.2 (f.symm v)
        rw [f.apply_symm_apply] at hv
        exact hv.symm⟩

/-- Defining carrier equation for `PaperLib.UnitaryShimura.LatticeAut`. -/
theorem latticeAut_def [Module (𝓞 K) V]
    (H : HermitianSpace K σ V) (L : Submodule (𝓞 K) V) :
    (LatticeAut H L : Set (V ≃ₗ[K] V)) =
      {f : V ≃ₗ[K] V | (∀ x y : V, H.form (f x) (f y) = H.form x y) ∧
        ∀ v : V, f v ∈ L ↔ v ∈ L} := by
  rfl

/-- Membership criterion for `PaperLib.UnitaryShimura.LatticeAut`. -/
theorem mem_latticeAut_iff [Module (𝓞 K) V]
    {H : HermitianSpace K σ V} {L : Submodule (𝓞 K) V} {f : V ≃ₗ[K] V} :
    f ∈ LatticeAut H L ↔
      (∀ x y : V, H.form (f x) (f y) = H.form x y) ∧ ∀ v : V, f v ∈ L ↔ v ∈ L := by
  rfl

/-- Two `𝓞 K`-lattices `L₁, L₂ ⊆ V` are **globally isometric** in `(V, H)` if a `K`-linear
unitary automorphism of `(V, H)` carries `L₁` onto `L₂`. -/
def IsLatticeIsometric [Module (𝓞 K) V]
    (H : HermitianSpace K σ V) (L₁ L₂ : Submodule (𝓞 K) V) : Prop :=
  ∃ f : V ≃ₗ[K] V, (∀ x y : V, H.form (f x) (f y) = H.form x y) ∧
    ∀ v : V, f v ∈ L₂ ↔ v ∈ L₁

/-- Defining formula for `PaperLib.UnitaryShimura.IsLatticeIsometric`. -/
theorem isLatticeIsometric_def [Module (𝓞 K) V]
    (H : HermitianSpace K σ V) (L₁ L₂ : Submodule (𝓞 K) V) :
    IsLatticeIsometric H L₁ L₂ =
      ∃ f : V ≃ₗ[K] V, (∀ x y : V, H.form (f x) (f y) = H.form x y) ∧
        ∀ v : V, f v ∈ L₂ ↔ v ∈ L₁ := by
  rfl

/-- Reflexivity of `IsLatticeIsometric`. -/
theorem IsLatticeIsometric.refl [Module (𝓞 K) V]
    (H : HermitianSpace K σ V) (L : Submodule (𝓞 K) V) :
    IsLatticeIsometric H L L :=
  ⟨LinearEquiv.refl K V, fun _ _ ↦ rfl, fun _ ↦ Iff.rfl⟩

/-- Symmetry of `IsLatticeIsometric`. -/
theorem IsLatticeIsometric.symm [Module (𝓞 K) V]
    {H : HermitianSpace K σ V} {L₁ L₂ : Submodule (𝓞 K) V}
    (h : IsLatticeIsometric H L₁ L₂) :
    IsLatticeIsometric H L₂ L₁ := by
  obtain ⟨f, hform, hlat⟩ := h
  refine ⟨f.symm, fun x y ↦ ?_, fun v ↦ ?_⟩
  · calc H.form (f.symm x) (f.symm y)
        = H.form (f (f.symm x)) (f (f.symm y)) := (hform (f.symm x) (f.symm y)).symm
      _ = H.form x y := by rw [f.apply_symm_apply, f.apply_symm_apply]
  · have hv := hlat (f.symm v)
    rw [f.apply_symm_apply] at hv
    exact hv.symm

/-- Transitivity of `IsLatticeIsometric`. -/
theorem IsLatticeIsometric.trans [Module (𝓞 K) V]
    {H : HermitianSpace K σ V} {L₁ L₂ L₃ : Submodule (𝓞 K) V}
    (h₁₂ : IsLatticeIsometric H L₁ L₂) (h₂₃ : IsLatticeIsometric H L₂ L₃) :
    IsLatticeIsometric H L₁ L₃ := by
  obtain ⟨f, hf_form, hf_lat⟩ := h₁₂
  obtain ⟨g, hg_form, hg_lat⟩ := h₂₃
  exact ⟨f.trans g, fun x y ↦ (hg_form (f x) (f y)).trans (hf_form x y),
    fun v ↦ (hg_lat (f v)).trans (hf_lat v)⟩

/-- Globally isometric lattices have isomorphic unitary automorphism groups. -/
noncomputable def IsLatticeIsometric.latticeAutMulEquiv [Module (𝓞 K) V]
    {H : HermitianSpace K σ V} {L₁ L₂ : Submodule (𝓞 K) V}
    (h : IsLatticeIsometric H L₁ L₂) :
    LatticeAut H L₁ ≃* LatticeAut H L₂ := by
  let f := h.choose
  have hf_form := h.choose_spec.1
  have hf_lat := h.choose_spec.2
  have hf_symm : ∀ x y : V, H.form (f.symm x) (f.symm y) = H.form x y := fun x y ↦ by
    calc H.form (f.symm x) (f.symm y)
        = H.form (f (f.symm x)) (f (f.symm y)) := (hf_form (f.symm x) (f.symm y)).symm
      _ = H.form x y := by rw [f.apply_symm_apply, f.apply_symm_apply]
  refine
    { toFun := fun g ↦ ⟨f * g.1 * f⁻¹, ?_⟩
      invFun := fun g ↦ ⟨f⁻¹ * g.1 * f, ?_⟩
      left_inv := fun g ↦ Subtype.ext <| LinearEquiv.ext fun v ↦ by
        change f.symm (f (g.1 (f.symm (f v)))) = g.1 v
        simp
      right_inv := fun g ↦ Subtype.ext <| LinearEquiv.ext fun v ↦ by
        change f (f.symm (g.1 (f (f.symm v)))) = g.1 v
        simp
      map_mul' := fun g₁ g₂ ↦ Subtype.ext <| LinearEquiv.ext fun v ↦ by
        change f (g₁.1 (g₂.1 (f.symm v))) = f (g₁.1 (f.symm (f (g₂.1 (f.symm v)))))
        simp }
  · rw [mem_latticeAut_iff]
    refine ⟨fun x y ↦ ?_, fun v ↦ ?_⟩
    · change H.form (f (g.1 (f.symm x))) (f (g.1 (f.symm y))) = H.form x y
      rw [hf_form, g.2.1, hf_symm]
    · change f (g.1 (f.symm v)) ∈ L₂ ↔ v ∈ L₂
      rw [hf_lat, g.2.2]
      have hv := hf_lat (f.symm v)
      rw [f.apply_symm_apply] at hv
      exact hv.symm
  · rw [mem_latticeAut_iff]
    refine ⟨fun x y ↦ ?_, fun v ↦ ?_⟩
    · change H.form (f.symm (g.1 (f x))) (f.symm (g.1 (f y))) = H.form x y
      rw [hf_symm, g.2.1, hf_form]
    · change f.symm (g.1 (f v)) ∈ L₁ ↔ v ∈ L₁
      have hv := hf_lat (f.symm (g.1 (f v)))
      rw [f.apply_symm_apply] at hv
      rw [← hv, g.2.2, hf_lat]

/-- Globally isometric lattices have equal unitary automorphism group cardinalities. -/
theorem IsLatticeIsometric.natCard_latticeAut_eq [Module (𝓞 K) V]
    {H : HermitianSpace K σ V} {L₁ L₂ : Submodule (𝓞 K) V}
    (h : IsLatticeIsometric H L₁ L₂) :
    Nat.card (LatticeAut H L₁) = Nat.card (LatticeAut H L₂) :=
  Nat.card_congr h.latticeAutMulEquiv.toEquiv

end SignaturesAndAut

/-! ### 2. $p$-adic Base Lattices, Hermitian Genus Classes, and Rational Genus Mass -/

section PadicGenusAndMass

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module (𝓞 K) V]

/-- The `ℤ_[p]`-lattice spanned by `1 ⊗ L` inside `ℚ_[p] ⊗[ℚ] V`. -/
noncomputable def padicBaseLattice (p : ℕ) [Fact p.Prime] (L : Submodule (𝓞 K) V) :
    Submodule ℤ_[p] (ℚ_[p] ⊗[ℚ] V) :=
  Submodule.span ℤ_[p] ((fun v : V ↦ (1 : ℚ_[p]) ⊗ₜ[ℚ] v) '' (L : Set V))

/-- Defining formula for `PaperLib.UnitaryShimura.padicBaseLattice`. -/
theorem padicBaseLattice_def (p : ℕ) [Fact p.Prime] (L : Submodule (𝓞 K) V) :
    padicBaseLattice p L =
      Submodule.span ℤ_[p] ((fun v : V ↦ (1 : ℚ_[p]) ⊗ₜ[ℚ] v) '' (L : Set V)) := by
  rfl

variable [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K} [Module K V] [IsScalarTower ℚ K V]

/-- Two `𝓞 K`-lattices `L₁, L₂ ⊆ V` lie in the **same Hermitian genus** (`gen(L₁) = gen(L₂)`) if
at every rational prime `p`, a `K`-equivariant `ℚ_[p]`-linear isometry of `H.quadForm.baseChange`
carries `padicBaseLattice p L₁` onto `padicBaseLattice p L₂`. -/
def InSameHermitianGenus (H : HermitianSpace K σ V) (L₁ L₂ : Submodule (𝓞 K) V) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∃ fp : (ℚ_[p] ⊗[ℚ] V) ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℚ] V),
      (∀ a : K,
        fp.toLinearMap ∘ₗ ((LinearMap.lsmul K V a).restrictScalars ℚ).baseChange ℚ_[p] =
          ((LinearMap.lsmul K V a).restrictScalars ℚ).baseChange ℚ_[p] ∘ₗ fp.toLinearMap) ∧
      (∀ z : ℚ_[p] ⊗[ℚ] V, H.quadForm.baseChange ℚ_[p] (fp z) =
        H.quadForm.baseChange ℚ_[p] z) ∧
      ∀ z : ℚ_[p] ⊗[ℚ] V, fp z ∈ padicBaseLattice p L₂ ↔ z ∈ padicBaseLattice p L₁

/-- Defining formula for `PaperLib.UnitaryShimura.InSameHermitianGenus`. -/
theorem inSameHermitianGenus_def (H : HermitianSpace K σ V) (L₁ L₂ : Submodule (𝓞 K) V) :
    InSameHermitianGenus H L₁ L₂ =
      ∀ (p : ℕ) [Fact p.Prime],
        ∃ fp : (ℚ_[p] ⊗[ℚ] V) ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℚ] V),
          (∀ a : K,
            fp.toLinearMap ∘ₗ ((LinearMap.lsmul K V a).restrictScalars ℚ).baseChange ℚ_[p] =
              ((LinearMap.lsmul K V a).restrictScalars ℚ).baseChange ℚ_[p] ∘ₗ fp.toLinearMap) ∧
          (∀ z : ℚ_[p] ⊗[ℚ] V, H.quadForm.baseChange ℚ_[p] (fp z) =
            H.quadForm.baseChange ℚ_[p] z) ∧
          ∀ z : ℚ_[p] ⊗[ℚ] V, fp z ∈ padicBaseLattice p L₂ ↔ z ∈ padicBaseLattice p L₁ := by
  rfl

/-- Reflexivity of `InSameHermitianGenus`. -/
theorem InSameHermitianGenus.refl (H : HermitianSpace K σ V) (L : Submodule (𝓞 K) V) :
    InSameHermitianGenus H L L := by
  rw [inSameHermitianGenus_def]
  intro p _
  exact ⟨LinearEquiv.refl _ _, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ Iff.rfl⟩

/-- Symmetry of `InSameHermitianGenus`. -/
theorem InSameHermitianGenus.symm {H : HermitianSpace K σ V} {L₁ L₂ : Submodule (𝓞 K) V}
    (h : InSameHermitianGenus H L₁ L₂) :
    InSameHermitianGenus H L₂ L₁ := by
  rw [inSameHermitianGenus_def] at h ⊢
  intro p _
  obtain ⟨fp, hcomm, hquad, hlat⟩ := h p
  refine ⟨fp.symm, fun a ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · apply LinearMap.ext
    intro z
    apply fp.injective
    have hz := LinearMap.congr_fun (hcomm a) (fp.symm z)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, fp.apply_symm_apply] at hz ⊢
    exact hz.symm
  · calc H.quadForm.baseChange ℚ_[p] (fp.symm z)
        = H.quadForm.baseChange ℚ_[p] (fp (fp.symm z)) := (hquad (fp.symm z)).symm
      _ = H.quadForm.baseChange ℚ_[p] z := by rw [fp.apply_symm_apply]
  · have hz := hlat (fp.symm z)
    rw [fp.apply_symm_apply] at hz
    exact hz.symm

/-- Transitivity of `InSameHermitianGenus`. -/
theorem InSameHermitianGenus.trans {H : HermitianSpace K σ V}
    {L₁ L₂ L₃ : Submodule (𝓞 K) V}
    (h₁₂ : InSameHermitianGenus H L₁ L₂) (h₂₃ : InSameHermitianGenus H L₂ L₃) :
    InSameHermitianGenus H L₁ L₃ := by
  rw [inSameHermitianGenus_def] at h₁₂ h₂₃ ⊢
  intro p _
  obtain ⟨f, hf_comm, hf_quad, hf_lat⟩ := h₁₂ p
  obtain ⟨g, hg_comm, hg_quad, hg_lat⟩ := h₂₃ p
  refine ⟨f.trans g, fun a ↦ ?_, fun z ↦ (hg_quad (f z)).trans (hf_quad z),
    fun z ↦ (hg_lat (f z)).trans (hf_lat z)⟩
  apply LinearMap.ext
  intro z
  have hg := LinearMap.congr_fun (hg_comm a) (f z)
  have hf := LinearMap.congr_fun (hf_comm a) z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hg hf ⊢
  exact (congrArg g hf).trans hg

/-- Global lattice isometry implies local `p`-adic equivalence at all primes. -/
theorem IsLatticeIsometric.inSameHermitianGenus {H : HermitianSpace K σ V}
    {L₁ L₂ : Submodule (𝓞 K) V} (h : IsLatticeIsometric H L₁ L₂) :
    InSameHermitianGenus H L₁ L₂ := by
  obtain ⟨f, hf_form, hf_lat⟩ := h
  rw [inSameHermitianGenus_def]
  intro p _
  let fq : V ≃ₗ[ℚ] V := f.restrictScalars ℚ
  let fp : (ℚ_[p] ⊗[ℚ] V) ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℚ] V) := fq.baseChange ℚ ℚ_[p] V V
  have hfq_quad : ∀ x : V, H.quadForm (fq x) = H.quadForm x := fun x ↦ by
    simp [HermitianSpace.quadForm_apply, fq, hf_form x x]
  have hcomp_quad :
      (H.quadForm.baseChange ℚ_[p]).comp fp.toLinearMap = H.quadForm.baseChange ℚ_[p] := by
    apply _root_.baseChange_ext
    intro v
    change H.quadForm.baseChange ℚ_[p] (fp ((1 : ℚ_[p]) ⊗ₜ[ℚ] v)) =
      H.quadForm.baseChange ℚ_[p] ((1 : ℚ_[p]) ⊗ₜ[ℚ] v)
    simp [fp, LinearEquiv.baseChange, hfq_quad v]
  have hmap_le : ∀ (g : V ≃ₗ[K] V) (M₁ M₂ : Submodule (𝓞 K) V),
      (∀ v : V, v ∈ M₁ → g v ∈ M₂) →
      ∀ z ∈ padicBaseLattice p M₁,
        ((g.restrictScalars ℚ).baseChange ℚ ℚ_[p] V V) z ∈ padicBaseLattice p M₂ := by
    intro g M₁ M₂ hg z hz
    let gzp : (ℚ_[p] ⊗[ℚ] V) →ₗ[ℤ_[p]] (ℚ_[p] ⊗[ℚ] V) :=
      (((g.restrictScalars ℚ).baseChange ℚ ℚ_[p] V V).restrictScalars ℤ_[p]).toLinearMap
    have hspan : padicBaseLattice p M₁ ≤ (padicBaseLattice p M₂).comap gzp := by
      rw [padicBaseLattice_def, Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      exact Submodule.subset_span ⟨g v, hg v hv, rfl⟩
    exact hspan hz
  refine ⟨fp, fun a ↦ ?_, fun z ↦ QuadraticMap.congr_fun hcomp_quad z, fun z ↦ ?_⟩
  · apply LinearMap.restrictScalars_injective ℚ
    apply TensorProduct.ext'
    intro r v
    change fp (((LinearMap.lsmul K V a).restrictScalars ℚ).baseChange ℚ_[p] (r ⊗ₜ[ℚ] v)) =
      ((LinearMap.lsmul K V a).restrictScalars ℚ).baseChange ℚ_[p] (fp (r ⊗ₜ[ℚ] v))
    simp [fp, fq, LinearEquiv.baseChange]
  · constructor
    · intro hfz
      have hsym := hmap_le f.symm L₂ L₁ (fun v hv ↦ by
        have hfv := hf_lat (f.symm v)
        rw [f.apply_symm_apply] at hfv
        exact hfv.mp hv) (fp z) hfz
      rwa [show ((f.symm.restrictScalars ℚ).baseChange ℚ ℚ_[p] V V) (fp z) = z from
        fp.symm_apply_apply z] at hsym
    · exact hmap_le f L₁ L₂ (fun v hv ↦ (hf_lat v).mpr hv) z

/-- The subtype of `𝓞 K`-lattices in `V` belonging to the Hermitian genus of `L`. -/
abbrev HermitianGenus (H : HermitianSpace K σ V) (L : Submodule (𝓞 K) V) : Type _ :=
  {L' : Submodule (𝓞 K) V // InSameHermitianGenus H L L'}

/-- Global-isometry setoid on `HermitianGenus H L`. -/
abbrev hermitianGenusSetoid (H : HermitianSpace K σ V) (L : Submodule (𝓞 K) V) :
    Setoid (HermitianGenus H L) where
  r L₁ L₂ := IsLatticeIsometric H L₁.1 L₂.1
  iseqv := ⟨fun x ↦ IsLatticeIsometric.refl H x.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Global isometry classes `[L'] ∈ gen(L)` inside the Hermitian genus of `L`. -/
abbrev HermitianGenusClass (H : HermitianSpace K σ V) (L : Submodule (𝓞 K) V) : Type _ :=
  Quotient (hermitianGenusSetoid H L)

/-- The distinguished base global isometry class `[L]` in `HermitianGenusClass H L`. -/
def baseGenusClass (H : HermitianSpace K σ V) (L : Submodule (𝓞 K) V) :
    HermitianGenusClass H L :=
  Quotient.mk (hermitianGenusSetoid H L) ⟨L, InSameHermitianGenus.refl H L⟩

instance instNonemptyHermitianGenusClass (H : HermitianSpace K σ V)
    (L : Submodule (𝓞 K) V) : Nonempty (HermitianGenusClass H L) :=
  ⟨baseGenusClass H L⟩

/-- Unitary automorphism group cardinality `|Aut(L')|` on genus classes `[L'] ∈ gen(L)`. -/
noncomputable def genusClassAutCard (H : HermitianSpace K σ V) (L : Submodule (𝓞 K) V) :
    HermitianGenusClass H L → ℕ :=
  Quotient.lift (fun L' : HermitianGenus H L ↦ Nat.card (LatticeAut H L'.1))
    (fun _ _ h ↦ IsLatticeIsometric.natCard_latticeAut_eq h)

/-- Defining formula for `PaperLib.UnitaryShimura.genusClassAutCard`. -/
theorem genusClassAutCard_def (H : HermitianSpace K σ V) (L : Submodule (𝓞 K) V) :
    genusClassAutCard H L =
      Quotient.lift (fun L' : HermitianGenus H L ↦ Nat.card (LatticeAut H L'.1))
        (fun _ _ h ↦ IsLatticeIsometric.natCard_latticeAut_eq h) := by
  rfl

/-- Evaluation of `genusClassAutCard` on a representative lattice `L'`. -/
@[simp]
theorem genusClassAutCard_mk (H : HermitianSpace K σ V) (L : Submodule (𝓞 K) V)
    (L' : HermitianGenus H L) :
    genusClassAutCard H L (Quotient.mk (hermitianGenusSetoid H L) L') =
      Nat.card (LatticeAut H L'.1) := by
  rw [genusClassAutCard_def]
  rfl

/-- The **Hermitian genus mass** $\mathrm{Mass}(L) = \sum_{[L'] \in \mathrm{gen}(L)}
|\mathrm{Aut}(L')|^{-1} \in \mathbb{Q}$. -/
noncomputable def hermitianGenusMass (H : HermitianSpace K σ V)
    (L : Submodule (𝓞 K) V) : ℚ :=
  ∑ᶠ c : HermitianGenusClass H L, (genusClassAutCard H L c : ℚ)⁻¹

/-- Defining formula for `PaperLib.UnitaryShimura.hermitianGenusMass`. -/
theorem hermitianGenusMass_def (H : HermitianSpace K σ V) (L : Submodule (𝓞 K) V) :
    hermitianGenusMass H L =
      ∑ᶠ c : HermitianGenusClass H L, (genusClassAutCard H L c : ℚ)⁻¹ := by
  rfl

/-- Finite-sum evaluation of `hermitianGenusMass` when `HermitianGenusClass H L` is finite. -/
theorem hermitianGenusMass_eq_sum_of_fintype (H : HermitianSpace K σ V)
    (L : Submodule (𝓞 K) V) [Fintype (HermitianGenusClass H L)] :
    hermitianGenusMass H L =
      ∑ c : HermitianGenusClass H L, (genusClassAutCard H L c : ℚ)⁻¹ := by
  rw [hermitianGenusMass_def, finsum_eq_sum_of_fintype]

/-- **Single-class genus mass reduction**: if every lattice in `gen(L)` is globally isometric to
`L`, then `hermitianGenusMass H L = (Nat.card (LatticeAut H L) : ℚ)⁻¹`. -/
theorem hermitianGenusMass_eq_inv_of_forall_isometric (H : HermitianSpace K σ V)
    (L : Submodule (𝓞 K) V)
    (hsingle : ∀ L' : Submodule (𝓞 K) V, InSameHermitianGenus H L L' → IsLatticeIsometric H L L') :
    hermitianGenusMass H L = (Nat.card (LatticeAut H L) : ℚ)⁻¹ := by
  have hall : ∀ c : HermitianGenusClass H L, c = baseGenusClass H L := fun c ↦ by
    obtain ⟨L', rfl⟩ := Quotient.exists_rep c
    exact Quotient.sound (hsingle L'.1 L'.2).symm
  have _ : Subsingleton (HermitianGenusClass H L) :=
    ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
  let _ : Fintype (HermitianGenusClass H L) := Fintype.ofSubsingleton (baseGenusClass H L)
  have huniv : (Finset.univ : Finset (HermitianGenusClass H L)) = {baseGenusClass H L} := by
    ext c
    simp [hall c]
  rw [hermitianGenusMass_eq_sum_of_fintype, huniv, Finset.sum_singleton]
  exact congrArg (fun n : ℕ ↦ (n : ℚ)⁻¹)
    (genusClassAutCard_mk H L ⟨L, InSameHermitianGenus.refl H L⟩)

end PadicGenusAndMass

/-! ### 3. Unit-Norm Local Representation Densities and Rank-Step Volume Telescoping -/

section LocalDensitiesAndTelescoping

/-- Unit-norm (`m = 1`) evaluation of `localEulerFactorEven` at `s = 0` for any prime `p`:
unramified factor `1 - p^{n - 1}` when `p ∤ D`, and ramified sign factor when `p ∣ D`. -/
theorem localEulerFactorEven_unit_eq {n : ℕ} (D : ℕ) (u : Fin n → ℤ) (p : ℕ) [Fact p.Prime]
    (s : ℂ) :
    localEulerFactorEven D u 1 p s =
      if ¬ p ∣ D then
        1 - (p : ℂ) ^ ((n : ℂ) - s - 1)
      else
        1 - (legendreSym p (-1) : ℂ) ^ (n / 2) * (diagLocalInv p u : ℂ) *
          (p : ℂ) ^ ((n / 2 : ℕ) : ℂ) * (p : ℂ) ^ ((n : ℂ) - 1 - s) := by
  have hndvd : ¬ p ∣ (1 : ℤ).natAbs := (Fact.out : p.Prime).not_dvd_one
  exact localEulerFactorEven_eq_of_not_dvd_m D u hndvd s

/-- Unit-norm (`m = 1`) evaluation of `localEulerFactorOdd` at any unramified prime `p ∤ D`:
equals the local $L$-factor inverse `1 - χ_{-D}(p) p^{n - s - 1}`. -/
theorem localEulerFactorOdd_unit_unram {n : ℕ} {D p : ℕ} [Fact p.Prime] (hpD : ¬ p ∣ D)
    (u : Fin n → ℤ) (s : ℂ) :
    localEulerFactorOdd D u 1 p s =
      1 - (TauCeti.kroneckerSym (-(D : ℤ)) p : ℂ) * (p : ℂ) ^ ((n : ℂ) - s - 1) := by
  have hval : padicValInt p 1 = 0 := padicValInt.one
  rw [localEulerFactorOdd_of_not_dvd hpD u 1 s, hval]
  simp

section SpaceLocalInv

variable {K : Type*} [Field K] [Algebra ℚ K] [Algebra.IsQuadraticExtension ℚ K] {σ : K ≃ₐ[ℚ] K}
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Canonical integer-valued local Hilbert-symbol sign function `ℓ ↦ inv_ℓ(H) ∈ {±1}`. -/
noncomputable def spaceLocalInvFun (H : HermitianSpace K σ V) (hσ : σ ≠ 1)
    (D : ℕ) (hD : D ≠ 0) : ℕ → ℤ :=
  fun ℓ ↦
    if hℓ : ℓ.Prime then
      have : Fact ℓ.Prime := ⟨hℓ⟩
      (localInv H hσ D hD ℓ : ℤ)
    else 1

/-- Defining formula for `PaperLib.UnitaryShimura.spaceLocalInvFun`. -/
theorem spaceLocalInvFun_def (H : HermitianSpace K σ V) (hσ : σ ≠ 1)
    (D : ℕ) (hD : D ≠ 0) (ℓ : ℕ) :
    spaceLocalInvFun H hσ D hD ℓ =
      if hℓ : ℓ.Prime then
        have : Fact ℓ.Prime := ⟨hℓ⟩
        (localInv H hσ D hD ℓ : ℤ)
      else 1 := by
  rfl

/-- At any prime `ℓ`, `spaceLocalInvFun` agrees with `(localInv H hσ D hD ℓ : ℤ)`. -/
@[simp]
theorem spaceLocalInvFun_of_prime (H : HermitianSpace K σ V) (hσ : σ ≠ 1)
    (D : ℕ) (hD : D ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] :
    spaceLocalInvFun H hσ D hD ℓ = (localInv H hσ D hD ℓ : ℤ) := by
  rw [spaceLocalInvFun_def, dite_eq_left (Fact.out : ℓ.Prime)]

/-- Every value of `spaceLocalInvFun` lies in `{1, -1}`. -/
theorem spaceLocalInvFun_mem_pm_one (H : HermitianSpace K σ V) (hσ : σ ≠ 1)
    (D : ℕ) (hD : D ≠ 0) (ℓ : ℕ) :
    spaceLocalInvFun H hσ D hD ℓ = 1 ∨ spaceLocalInvFun H hσ D hD ℓ = -1 := by
  rw [spaceLocalInvFun_def]
  by_cases hℓ : ℓ.Prime
  · rw [dite_eq_left hℓ]
    let u : ℤˣ := @localInv K _ _ _ σ V _ _ _ H hσ D hD ℓ ⟨hℓ⟩
    change (u : ℤ) = 1 ∨ (u : ℤ) = -1
    rcases Int.units_eq_one_or u with h | h
    · exact Or.inl (by rw [h, Units.val_one])
    · exact Or.inr (by rw [h, Units.val_neg, Units.val_one])
  · rw [dite_eq_right hℓ]
    exact Or.inl rfl

end SpaceLocalInv

/-- The consecutive rank-step volume ratio $\mathbf{b}_{V, k}(0)$. -/
noncomputable def genusMassStepRatio (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (inv : ℕ → ℤ) (k : ℕ) : ℂ :=
  volFactorB D hD inv k 0

/-- Defining formula for `PaperLib.UnitaryShimura.genusMassStepRatio`. -/
theorem genusMassStepRatio_def (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (inv : ℕ → ℤ) (k : ℕ) :
    genusMassStepRatio D hD inv k = volFactorB D hD inv k 0 := by
  rfl

/-- At `k = 1`, `genusMassStepRatio D hD inv 1 = volFactorA D hD 1 0`. -/
@[simp]
theorem genusMassStepRatio_one (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (inv : ℕ → ℤ) :
    genusMassStepRatio D hD inv 1 = volFactorA D hD 1 0 := by
  rw [genusMassStepRatio_def, volFactorB_one]

/-- Nonvanishing of `volFactorAProd D hD inv n 0` for `n ≥ 1` and sign-valued `inv`. -/
theorem volFactorAProd_zero_ne_zero (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) {inv : ℕ → ℤ} (hinv : ∀ ℓ ∈ D.primeFactors, inv ℓ = 1 ∨ inv ℓ = -1)
    {n : ℕ} (hn : 1 ≤ n) :
    volFactorAProd D hD inv n 0 ≠ 0 := by
  obtain ⟨q, hq_pos, hq_eq⟩ := volFactorAProd_zero_pos_rat D hD hodd hinv hn
  rw [hq_eq]
  exact Rat.cast_ne_zero.mpr hq_pos.ne'

/-- Rank-step quotient $\mathbf{A}_V^{(n+1)}(0) / \mathbf{A}_V^{(n)}(0) = \mathbf{b}_{V,n+1}(0)$. -/
theorem volFactorAProd_zero_div_eq_stepRatio (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) {inv : ℕ → ℤ} (hinv : ∀ ℓ ∈ D.primeFactors, inv ℓ = 1 ∨ inv ℓ = -1)
    {n : ℕ} (hn : 1 ≤ n) :
    volFactorAProd D hD inv (n + 1) 0 / volFactorAProd D hD inv n 0 =
      genusMassStepRatio D hD inv (n + 1) := by
  have hne := volFactorAProd_zero_ne_zero D hD hodd hinv hn
  rw [volFactorAProd_succ D hD hodd hinv hn (by norm_num), mul_div_cancel_left₀ _ hne,
    genusMassStepRatio_def]

/-- Exact `m`-step telescoping identity for `volFactorAProd` from rank `n ≥ 1` to `n + m`. -/
theorem volFactorAProd_zero_telescope (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (hodd : Odd D) {inv : ℕ → ℤ} (hinv : ∀ ℓ ∈ D.primeFactors, inv ℓ = 1 ∨ inv ℓ = -1)
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    volFactorAProd D hD inv (n + m) 0 =
      volFactorAProd D hD inv n 0 *
        ∏ j ∈ Finset.range m, genusMassStepRatio D hD inv (n + j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, volFactorAProd_succ D hD hodd hinv (by omega : 1 ≤ n + m) (by norm_num),
      ih, Finset.prod_range_succ, ← genusMassStepRatio_def, mul_assoc]

end LocalDensitiesAndTelescoping

/-! ### 4. Concrete Definite and Indefinite Lattice Automorphisms over $\mathbb{Q}(\sqrt{-3})$ -/

section ConcreteAutomorphisms

/-- For any diagonal unit-sign Hermitian space `diagHermitianSpace σ hσ sgn`, the standard
lattice `stdLattice K n` is both full and self-dual. -/
theorem stdLattice_full_and_selfDual {K : Type*} [Field K] [NumberField K]
    {σ : K ≃ₐ[ℚ] K} (hσ : Function.Involutive σ) {n : ℕ} (sgn : Fin n → ℤˣ) :
    IsFullLattice (K := K) (stdLattice K n) ∧
      IsSelfDual (diagHermitianSpace σ hσ sgn) (stdLattice K n) := by
  let L := stdLattice K n
  have hfull : IsFullLattice (K := K) L := by
    constructor
    · rw [eq_top_iff]
      intro v _
      have hv : v = ∑ i : Fin n, v i • (Pi.single i (1 : K) : Fin n → K) := by
        funext j
        simp [Pi.single_apply]
      rw [hv]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (v i) (Submodule.subset_span ?_)
      intro j
      by_cases hji : j = i
      · subst hji
        exact ⟨1, by simp⟩
      · exact ⟨0, by simp [Pi.single_eq_of_ne hji]⟩
    · let eL : (Fin n → 𝓞 K) ≃ₗ[𝓞 K] ↥L :=
        { toFun := fun f ↦ ⟨fun i ↦ algebraMap (𝓞 K) K (f i), fun i ↦ ⟨f i, rfl⟩⟩
          invFun := fun v i ↦ (v.2 i).choose
          map_add' := fun _ _ ↦ Subtype.ext (funext fun i ↦ map_add _ _ _)
          map_smul' := fun c f ↦ Subtype.ext (funext fun i ↦ by
            change algebraMap (𝓞 K) K (c * f i) = c • algebraMap (𝓞 K) K (f i)
            rw [map_mul, Algebra.smul_def])
          left_inv := fun f ↦ funext fun i ↦ by
            have hf : ∃ a : 𝓞 K, algebraMap (𝓞 K) K a = algebraMap (𝓞 K) K (f i) := ⟨f i, rfl⟩
            exact FaithfulSMul.algebraMap_injective (𝓞 K) K hf.choose_spec
          right_inv := fun v ↦ Subtype.ext (funext fun i ↦ (v.2 i).choose_spec) }
      exact Module.Finite.equiv eL
  have hsd : IsSelfDual (diagHermitianSpace σ hσ sgn) L := by
    apply le_antisymm
    · intro x hx i
      have hsingle : (Pi.single i (1 : K) : Fin n → K) ∈ L := fun j ↦ by
        by_cases hji : j = i
        · subst hji
          exact ⟨1, by simp⟩
        · exact ⟨0, by simp [Pi.single_eq_of_ne hji]⟩
      obtain ⟨c, hc⟩ := hx (Pi.single i (1 : K)) hsingle
      have heval :
          (diagHermitianSpace σ hσ sgn).form x (Pi.single i (1 : K)) =
            ((sgn i : ℤ) : K) * x i := by
        rw [diagHermitianSpace_form, Finset.sum_eq_single i]
        · rw [Pi.single_eq_same, map_one, mul_one]
        · intro j _ hji
          rw [Pi.single_eq_of_ne hji, map_zero, mul_zero]
        · intro h
          exact False.elim (h (Finset.mem_univ i))
      rw [heval] at hc
      refine ⟨(sgn i : ℤ) * c, ?_⟩
      rw [map_mul, map_intCast, hc, ← mul_assoc]
      rcases Int.units_eq_one_or (sgn i) with h | h
      · rw [h]
        simp
      · rw [h]
        simp
    · intro x hx y hy
      let σO : 𝓞 K ≃+* 𝓞 K := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
      have hterm : ∀ i : Fin n, ∃ c : 𝓞 K,
          algebraMap (𝓞 K) K c = ((sgn i : ℤ) : K) * x i * σ (y i) := fun i ↦ by
        obtain ⟨a, ha⟩ := hx i
        obtain ⟨b, hb⟩ := hy i
        refine ⟨(sgn i : ℤ) * a * σO b, ?_⟩
        have hσOb : algebraMap (𝓞 K) K (σO b) = σ (algebraMap (𝓞 K) K b) := rfl
        rw [map_mul, map_mul, map_intCast, ha, hσOb, hb]
      choose f hf using hterm
      refine ⟨∑ i : Fin n, f i, ?_⟩
      rw [map_sum, diagHermitianSpace_form]
      exact Finset.sum_congr rfl fun i _ ↦ hf i
  exact ⟨hfull, hsd⟩

/-- **Rank `0` Hermitian Genus Mass `= 1`**: on `Fin 0 → K`, `stdLattice K 0` is the unique
lattice in its genus and `hermitianGenusMass = 1`. -/
theorem hermitianGenusMass_fin_zero_eq_one {K : Type*} [Field K] [NumberField K]
    {σ : K ≃ₐ[ℚ] K} (hσ : Function.Involutive σ) :
    hermitianGenusMass (diagHermitianSpace σ hσ ![]) (stdLattice K 0) = 1 := by
  have hsingle : ∀ L' : Submodule (𝓞 K) (Fin 0 → K),
      InSameHermitianGenus (diagHermitianSpace σ hσ ![]) (stdLattice K 0) L' →
        IsLatticeIsometric (diagHermitianSpace σ hσ ![]) (stdLattice K 0) L' := fun L' _ ↦ by
    rw [Subsingleton.elim L' (stdLattice K 0)]
    exact IsLatticeIsometric.refl _ _
  rw [hermitianGenusMass_eq_inv_of_forall_isometric _ _ hsingle]
  have hsub : Subsingleton (LatticeAut (diagHermitianSpace σ hσ ![]) (stdLattice K 0)) :=
    ⟨fun _ _ ↦ Subtype.ext <| LinearEquiv.ext fun _ ↦ funext fun i ↦ Fin.elim0 i⟩
  have _ : Unique (LatticeAut (diagHermitianSpace σ hσ ![]) (stdLattice K 0)) :=
    ⟨⟨1⟩, fun f ↦ hsub.elim f 1⟩
  rw [Nat.card_unique]
  norm_num

/-- The rank-`1` positive-definite diagonal Hermitian space $x_0 \overline{y_0}$ over
`QuadNeg3 = ℚ(√-3)`. -/
noncomputable def posDefRank1Neg3 : HermitianSpace QuadNeg3 conjNeg3 (Fin 1 → QuadNeg3) :=
  diagHermitianSpace conjNeg3 (involutive_of_ne_one conjNeg3_ne_one) ![1]

/-- Defining formula for `PaperLib.UnitaryShimura.posDefRank1Neg3`. -/
theorem posDefRank1Neg3_def :
    posDefRank1Neg3 =
      diagHermitianSpace conjNeg3 (involutive_of_ne_one conjNeg3_ne_one) ![1] := by
  rfl

/-- Field discriminant of `QuadNeg3 = ℚ(√-3)` equals `-3`. -/
theorem discr_quadNeg3_eq_neg_three : NumberField.discr QuadNeg3 = -3 :=
  QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := -3) Int.prime_three.squarefree.neg
    (by norm_num)

/-- `QuadNeg3` has `6` integral units (the Eisenstein sixth roots of unity). -/
theorem natCard_units_quadNeg3_eq_six : Nat.card (𝓞 QuadNeg3)ˣ = 6 := by
  have hK : Module.finrank ℚ QuadNeg3 = 2 :=
    Algebra.IsQuadraticExtension.finrank_eq_two ℚ QuadNeg3
  have hc := NumberField.InfinitePlace.nrComplexPlaces_eq_one_of_discr_lt_zero
    (K := QuadNeg3) (by rw [discr_quadNeg3_eq_neg_three]; omega) (by omega)
  have _ : NumberField.IsTotallyComplex QuadNeg3 :=
    NumberField.nrRealPlaces_eq_zero_iff.mp
      (by have := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank QuadNeg3; omega)
  have hcard := TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr (K := QuadNeg3) hK
  rw [discr_quadNeg3_eq_neg_three] at hcard
  simpa using hcard

private lemma conjNeg3_eq_mk (z : QuadNeg3) :
    conjNeg3 z = ⟨z.re, -z.im⟩ := by
  let θ := NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -3))
  have hθ : (θ : QuadNeg3) = QuadraticAlgebra.omega := NumberField.algebraMap_integralSqrt _
  have hσδ : conjNeg3 QuadraticAlgebra.omega = -QuadraticAlgebra.omega := by
    rw [← hθ]
    exact NumberField.quadraticConj_gen (QuadraticAlgebra.minpoly_integralSqrt_omega (d := -3))
      (QuadraticAlgebra.adjoin_integralSqrt_omega (d := -3))
  have hz : z = algebraMap ℚ QuadNeg3 z.re +
      algebraMap ℚ QuadNeg3 z.im * QuadraticAlgebra.omega := by
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
      ring
    · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
      ring
  conv_lhs => rw [hz]
  rw [map_add, map_mul, conjNeg3.commutes, conjNeg3.commutes, hσδ]
  apply QuadraticAlgebra.ext
  · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im,
      QuadraticAlgebra.re_omega]
    ring
  · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_neg,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im,
      QuadraticAlgebra.im_omega]
    ring

/-- `posDefRank1Neg3` is positive definite (`IsPosDef`). -/
theorem isPosDef_posDefRank1Neg3 : HermitianSpace.IsPosDef posDefRank1Neg3 := by
  rw [HermitianSpace.isPosDef_iff]
  intro x hx
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ Fin.eq_zero i ▸ h0)
  have hprod : posDefRank1Neg3.form x x =
      algebraMap ℚ QuadNeg3 ((x 0).re ^ 2 + 3 * (x 0).im ^ 2) := by
    rw [posDefRank1Neg3_def, diagHermitianSpace_form, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, Units.val_one, Int.cast_one, one_mul]
    rw [conjNeg3_eq_mk (x 0)]
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re]
      push_cast
      ring
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_im]
      ring
  have hq : posDefRank1Neg3.quadForm x = (x 0).re ^ 2 + 3 * (x 0).im ^ 2 :=
    (algebraMap ℚ QuadNeg3).injective <| by
      rw [posDefRank1Neg3.algebraMap_quadForm conjNeg3_ne_one x, hprod]
  rw [hq]
  by_cases hre0 : (x 0).re = 0
  · have him0 : (x 0).im ≠ 0 := fun him ↦
      hx0 (QuadraticAlgebra.ext (by simp [hre0]) (by simp [him]))
    linarith [sq_pos_of_ne_zero him0, sq_nonneg (x 0).re]
  · linarith [sq_pos_of_ne_zero hre0, sq_nonneg (x 0).im]

private lemma norm_unit_quadNeg3_eq_one (u : (𝓞 QuadNeg3)ˣ) :
    algebraMap (𝓞 QuadNeg3) QuadNeg3 u * conjNeg3 (algebraMap (𝓞 QuadNeg3) QuadNeg3 u) = 1 := by
  let e := QuadraticAlgebra.ringOfIntegersEquivHalf (d := -3)
    Int.prime_three.squarefree.neg (by norm_num)
  have hnorm_unit : IsUnit (Algebra.norm ℤ (u : 𝓞 QuadNeg3)) := by
    refine ⟨Units.map (Algebra.norm ℤ) u, rfl⟩
  have hnorm_eq : Algebra.norm ℤ (u : 𝓞 QuadNeg3) =
      (e u).re ^ 2 + (e u).re * (e u).im + (e u).im ^ 2 := by
    have hsym := QuadraticAlgebra.norm_ringOfIntegersEquivHalf_symm (d := -3)
      Int.prime_three.squarefree.neg (by norm_num) (e u)
    rw [e.symm_apply_apply] at hsym
    rw [hsym]
    ring
  have hnonneg : 0 ≤ Algebra.norm ℤ (u : 𝓞 QuadNeg3) := by
    rw [hnorm_eq]
    have h4 : 0 ≤ (2 * (e u).re + (e u).im) ^ 2 + 3 * (e u).im ^ 2 := by positivity
    linarith
  have hnorm1 : Algebra.norm ℤ (u : 𝓞 QuadNeg3) = 1 := by
    rcases Int.isUnit_iff.mp hnorm_unit with h1 | hm1
    · exact h1
    · omega
  have hQ : Algebra.norm ℚ (algebraMap (𝓞 QuadNeg3) QuadNeg3 u) = 1 := by
    have hcoe := Algebra.coe_norm_int (u : 𝓞 QuadNeg3)
    change (Algebra.norm ℤ (u : 𝓞 QuadNeg3) : ℚ) =
      Algebra.norm ℚ (algebraMap (𝓞 QuadNeg3) QuadNeg3 u) at hcoe
    rw [← hcoe, hnorm1, Int.cast_one]
  have halg := algebraMap_norm_eq_mul_conj (K := QuadNeg3) conjNeg3_ne_one
    (algebraMap (𝓞 QuadNeg3) QuadNeg3 u)
  rw [hQ, map_one] at halg
  exact halg.symm

/-- Canonical group isomorphism
`LatticeAut posDefRank1Neg3 (stdLattice QuadNeg3 1) ≃* (𝓞 QuadNeg3)ˣ`. -/
noncomputable def latticeAutPosDefRank1Neg3EquivUnits :
    LatticeAut posDefRank1Neg3 (stdLattice QuadNeg3 1) ≃* (𝓞 QuadNeg3)ˣ where
  toFun g :=
    let e0 : Fin 1 → QuadNeg3 := fun _ ↦ 1
    have vec_eq_smul : ∀ w : Fin 1 → QuadNeg3, w = (w 0) • e0 := fun w ↦ funext fun i ↦ by
      rw [Fin.eq_zero i]
      simp [e0]
    have he0 : e0 ∈ stdLattice QuadNeg3 1 := fun _ ↦ ⟨1, map_one _⟩
    have hg0 : g.1 e0 ∈ stdLattice QuadNeg3 1 := (g.2.2 e0).mpr he0
    have hginv0 : g.1.symm e0 ∈ stdLattice QuadNeg3 1 :=
      (g.1.apply_symm_apply e0 ▸ g.2.2 (g.1.symm e0)).mp he0
    { val := (hg0 0).choose
      inv := (hginv0 0).choose
      val_inv := by
        apply FaithfulSMul.algebraMap_injective (𝓞 QuadNeg3) QuadNeg3
        rw [map_mul, map_one, (hg0 0).choose_spec, (hginv0 0).choose_spec]
        have hlin : g.1 (g.1.symm e0) = (g.1.symm e0 0) • g.1 e0 := by
          rw [← g.1.map_smul, ← vec_eq_smul]
        have heval := congrFun hlin 0
        rw [g.1.apply_symm_apply] at heval
        calc g.1 e0 0 * g.1.symm e0 0
            = g.1.symm e0 0 * g.1 e0 0 := mul_comm _ _
          _ = 1 := heval.symm
      inv_val := by
        apply FaithfulSMul.algebraMap_injective (𝓞 QuadNeg3) QuadNeg3
        rw [map_mul, map_one, (hg0 0).choose_spec, (hginv0 0).choose_spec]
        have hlin : g.1.symm (g.1 e0) = (g.1 e0 0) • g.1.symm e0 := by
          rw [← g.1.symm.map_smul, ← vec_eq_smul]
        have heval := congrFun hlin 0
        rw [g.1.symm_apply_apply] at heval
        calc g.1.symm e0 0 * g.1 e0 0
            = g.1 e0 0 * g.1.symm e0 0 := mul_comm _ _
          _ = 1 := heval.symm }
  invFun u :=
    ⟨{ toFun := fun v i ↦ algebraMap (𝓞 QuadNeg3) QuadNeg3 u * v i
       invFun := fun v i ↦ algebraMap (𝓞 QuadNeg3) QuadNeg3 (↑u⁻¹ : 𝓞 QuadNeg3) * v i
       map_add' := fun v₁ v₂ ↦ funext fun i ↦ mul_add _ (v₁ i) (v₂ i)
       map_smul' := fun c v ↦ funext fun i ↦ by
         change algebraMap (𝓞 QuadNeg3) QuadNeg3 u * (c * v i) =
           c * (algebraMap (𝓞 QuadNeg3) QuadNeg3 u * v i)
         ring
       left_inv := fun v ↦ funext fun i ↦ by
         change algebraMap (𝓞 QuadNeg3) QuadNeg3 (↑u⁻¹ : 𝓞 QuadNeg3) *
           (algebraMap (𝓞 QuadNeg3) QuadNeg3 u * v i) = v i
         rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
       right_inv := fun v ↦ funext fun i ↦ by
         change algebraMap (𝓞 QuadNeg3) QuadNeg3 u *
           (algebraMap (𝓞 QuadNeg3) QuadNeg3 (↑u⁻¹ : 𝓞 QuadNeg3) * v i) = v i
         rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul] }, by
      rw [mem_latticeAut_iff]
      refine ⟨fun x y ↦ ?_, fun v ↦ ?_⟩
      · simp only [posDefRank1Neg3_def, diagHermitianSpace_form, Fin.sum_univ_one,
          Matrix.cons_val_zero, Units.val_one, Int.cast_one, one_mul]
        change (algebraMap (𝓞 QuadNeg3) QuadNeg3 u * x 0) *
            conjNeg3 (algebraMap (𝓞 QuadNeg3) QuadNeg3 u * y 0) = x 0 * conjNeg3 (y 0)
        rw [map_mul]
        calc (algebraMap (𝓞 QuadNeg3) QuadNeg3 u * x 0) *
              (conjNeg3 (algebraMap (𝓞 QuadNeg3) QuadNeg3 u) * conjNeg3 (y 0))
            = (algebraMap (𝓞 QuadNeg3) QuadNeg3 u *
                conjNeg3 (algebraMap (𝓞 QuadNeg3) QuadNeg3 u)) *
                (x 0 * conjNeg3 (y 0)) := by ring
          _ = x 0 * conjNeg3 (y 0) := by rw [norm_unit_quadNeg3_eq_one u, one_mul]
      · simp only [mem_stdLattice_iff]
        refine ⟨fun huv i ↦ ?_, fun hv i ↦ ?_⟩
        · obtain ⟨c, hc⟩ := huv i
          refine ⟨↑u⁻¹ * c, ?_⟩
          rw [map_mul, hc]
          change algebraMap (𝓞 QuadNeg3) QuadNeg3 (↑u⁻¹ : 𝓞 QuadNeg3) *
            (algebraMap (𝓞 QuadNeg3) QuadNeg3 u * v i) = v i
          rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
        · obtain ⟨c, hc⟩ := hv i
          exact ⟨u * c, by rw [map_mul, hc]; rfl⟩⟩
  left_inv g := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    funext i
    rw [Fin.eq_zero i]
    let e0 : Fin 1 → QuadNeg3 := fun _ ↦ 1
    have hg0 : g.1 e0 ∈ stdLattice QuadNeg3 1 := (g.2.2 e0).mpr fun _ ↦ ⟨1, map_one _⟩
    have hv_eq : v = (v 0) • e0 := funext fun j ↦ by
      rw [Fin.eq_zero j]
      change v 0 = v 0 * 1
      rw [mul_one]
    have hmap := congrFun (g.1.map_smul (v 0) e0) 0
    rw [← hv_eq] at hmap
    change algebraMap (𝓞 QuadNeg3) QuadNeg3 (hg0 0).choose * v 0 = g.1 v 0
    rw [(hg0 0).choose_spec, hmap]
    exact mul_comm _ _
  right_inv u := by
    apply Units.ext
    apply FaithfulSMul.algebraMap_injective (𝓞 QuadNeg3) QuadNeg3
    let e0 : Fin 1 → QuadNeg3 := fun _ ↦ 1
    have hmem : (fun i : Fin 1 ↦ algebraMap (𝓞 QuadNeg3) QuadNeg3 u * e0 i) ∈
        stdLattice QuadNeg3 1 := fun _ ↦ ⟨u, by simp [e0]⟩
    exact (hmem 0).choose_spec.trans (mul_one _)
  map_mul' g₁ g₂ := by
    apply Units.ext
    apply FaithfulSMul.algebraMap_injective (𝓞 QuadNeg3) QuadNeg3
    rw [Units.val_mul, map_mul]
    dsimp only
    let e0 : Fin 1 → QuadNeg3 := fun _ ↦ 1
    have he0 : e0 ∈ stdLattice QuadNeg3 1 := fun _ ↦ ⟨1, map_one _⟩
    have hg1 : g₁.1 e0 ∈ stdLattice QuadNeg3 1 := (g₁.2.2 e0).mpr he0
    have hg2 : g₂.1 e0 ∈ stdLattice QuadNeg3 1 := (g₂.2.2 e0).mpr he0
    have hg12 : (g₁ * g₂).1 e0 ∈ stdLattice QuadNeg3 1 := ((g₁ * g₂).2.2 e0).mpr he0
    rw [(hg12 0).choose_spec, (hg1 0).choose_spec, (hg2 0).choose_spec]
    have hlin : g₁.1 (g₂.1 e0) = (g₂.1 e0 0) • g₁.1 e0 := by
      rw [← g₁.1.map_smul]
      congr 1
      funext i
      rw [Fin.eq_zero i]
      change g₂.1 e0 0 = g₂.1 e0 0 * 1
      rw [mul_one]
    have heval := congrFun hlin 0
    change g₁.1 (g₂.1 e0) 0 = g₁.1 e0 0 * g₂.1 e0 0
    rw [heval]
    exact mul_comm _ _

/-- **Rank-`1` Eisenstein Automorphism Cardinality `= 6`**: under standard Lean axioms,
`|Aut(posDefRank1Neg3, 𝓞_{ℚ(√-3)}^1)| = 6`, with single-class genus mass `= 1 / 6`. -/
theorem natCard_latticeAut_posDefRank1Neg3 :
    Nat.card (LatticeAut posDefRank1Neg3 (stdLattice QuadNeg3 1)) = 6 ∧
      ((∀ L' : Submodule (𝓞 QuadNeg3) (Fin 1 → QuadNeg3),
          InSameHermitianGenus posDefRank1Neg3 (stdLattice QuadNeg3 1) L' →
            IsLatticeIsometric posDefRank1Neg3 (stdLattice QuadNeg3 1) L') →
        hermitianGenusMass posDefRank1Neg3 (stdLattice QuadNeg3 1) = 1 / 6) := by
  have hcard : Nat.card (LatticeAut posDefRank1Neg3 (stdLattice QuadNeg3 1)) = 6 := by
    rw [Nat.card_congr latticeAutPosDefRank1Neg3EquivUnits.toEquiv, natCard_units_quadNeg3_eq_six]
  refine ⟨hcard, fun hsingle ↦ ?_⟩
  rw [hermitianGenusMass_eq_inv_of_forall_isometric _ _ hsingle, hcard]
  norm_num

/-- `sig11Space` (`x₀ ȳ₀ - x₁ ȳ₁`) is NOT positive definite (`![1, 1]` is isotropic). -/
theorem not_isPosDef_sig11Space : ¬ HermitianSpace.IsPosDef sig11Space := by
  rw [HermitianSpace.isPosDef_iff]
  intro hpos
  have hne : (![1, 1] : Fin 2 → QuadNeg3) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hlt := hpos ![1, 1] hne
  have hf0 : sig11Space.form ![1, 1] ![1, 1] = 0 := by
    rw [sig11Space_def, diagHermitianSpace_form, Fin.sum_univ_two]
    simp
  have hz : sig11Space.quadForm ![1, 1] = 0 := by
    rw [HermitianSpace.quadForm_apply, hf0, map_zero, mul_zero]
  linarith

/-- **Indefinite Sharpness Counterexample**: on `sig11Space`, `stdLattice QuadNeg3 2` is full and
self-dual, yet `LatticeAut sig11Space (stdLattice QuadNeg3 2)` is **infinite**. -/
theorem infinite_latticeAut_sig11Space :
    IsFullLattice (K := QuadNeg3) (stdLattice QuadNeg3 2) ∧
      IsSelfDual sig11Space (stdLattice QuadNeg3 2) ∧
      Infinite (LatticeAut sig11Space (stdLattice QuadNeg3 2)) := by
  obtain ⟨hfull, hsd⟩ := stdLattice_full_and_selfDual (K := QuadNeg3) (n := 2)
    (involutive_of_ne_one conjNeg3_ne_one) (![1, -1] : Fin 2 → ℤˣ)
  rw [← sig11Space_def] at hsd
  let θO : 𝓞 QuadNeg3 :=
    NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -3))
  let θ : QuadNeg3 := algebraMap (𝓞 QuadNeg3) QuadNeg3 θO
  have hθ2 : θ ^ 2 = -3 := by
    have hsq := NumberField.coe_gen_sq_ratCast
      (QuadraticAlgebra.minpoly_integralSqrt_omega (d := -3))
    change (θO : QuadNeg3) ^ 2 = algebraMap ℚ QuadNeg3 ((-3 : ℤ) : ℚ) at hsq
    simpa [θ] using hsq
  have hσθ : conjNeg3 θ = -θ :=
    NumberField.quadraticConj_gen (QuadraticAlgebra.minpoly_integralSqrt_omega (d := -3))
      (QuadraticAlgebra.adjoin_integralSqrt_omega (d := -3))
  let pell : (Fin 2 → QuadNeg3) ≃ₗ[QuadNeg3] (Fin 2 → QuadNeg3) :=
    { toFun := fun x ↦ ![2 * x 0 + θ * x 1, -θ * x 0 + 2 * x 1]
      invFun := fun x ↦ ![2 * x 0 - θ * x 1, θ * x 0 + 2 * x 1]
      map_add' := fun x y ↦ funext <| Fin.forall_fin_two.mpr ⟨by
        dsimp only [Pi.add_apply, Matrix.cons_val_zero]
        ring, by
        dsimp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
        ring⟩
      map_smul' := fun c x ↦ funext <| Fin.forall_fin_two.mpr ⟨by
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.cons_val_zero]
        ring, by
        dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        ring⟩
      left_inv := fun x ↦ funext <| Fin.forall_fin_two.mpr ⟨by
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination x 0 * hθ2, by
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination x 1 * hθ2⟩
      right_inv := fun x ↦ funext <| Fin.forall_fin_two.mpr ⟨by
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination x 0 * hθ2, by
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination x 1 * hθ2⟩ }
  let pellAut : LatticeAut sig11Space (stdLattice QuadNeg3 2) :=
    ⟨pell, by
      rw [mem_latticeAut_iff]
      refine ⟨fun x y ↦ ?_, fun v ↦ ?_⟩
      · rw [sig11Space_def, diagHermitianSpace_form, diagHermitianSpace_form,
          Fin.sum_univ_two, Fin.sum_univ_two]
        dsimp only [pell, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg,
          one_mul, neg_one_mul, map_add, map_mul, map_neg, map_ofNat, hσθ]
        linear_combination (x 0 * conjNeg3 (y 0) - x 1 * conjNeg3 (y 1)) * hθ2
      · simp only [mem_stdLattice_iff]
        have hmem_map : ∀ (s : ℤ) (w : Fin 2 → QuadNeg3),
            (∀ i, w i ∈ Set.range (algebraMap (𝓞 QuadNeg3) QuadNeg3)) →
            ∀ i : Fin 2, (![2 * w 0 + (s : QuadNeg3) * θ * w 1,
                -(s : QuadNeg3) * θ * w 0 + 2 * w 1] : Fin 2 → QuadNeg3) i ∈
              Set.range (algebraMap (𝓞 QuadNeg3) QuadNeg3) := fun s w hw ↦ by
          obtain ⟨c0, hc0⟩ := hw 0
          obtain ⟨c1, hc1⟩ := hw 1
          refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
          · refine ⟨2 * c0 + (s : 𝓞 QuadNeg3) * θO * c1, ?_⟩
            dsimp only [Matrix.cons_val_zero]
            simp only [map_add, map_mul, map_ofNat, map_intCast, hc0, hc1, θ]
          · refine ⟨-(s : 𝓞 QuadNeg3) * θO * c0 + 2 * c1, ?_⟩
            dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
            simp only [map_add, map_mul, map_neg, map_ofNat, map_intCast, hc0, hc1, θ]
        refine ⟨fun hpv i ↦ ?_, fun hv i ↦ ?_⟩
        · have hinv := hmem_map (-1) (pell v) hpv i
          have hcan : (![2 * (pell v) 0 + ((-1 : ℤ) : QuadNeg3) * θ * (pell v) 1,
              -((-1 : ℤ) : QuadNeg3) * θ * (pell v) 0 + 2 * (pell v) 1] :
                Fin 2 → QuadNeg3) = pell.symm (pell v) :=
            funext <| Fin.forall_fin_two.mpr ⟨by
              dsimp only [pell, LinearEquiv.coe_symm_mk, Matrix.cons_val_zero]
              push_cast
              ring, by
              dsimp only [pell, LinearEquiv.coe_symm_mk, Matrix.cons_val_one, Matrix.cons_val_zero]
              push_cast
              ring⟩
          rw [congrFun hcan i, pell.symm_apply_apply] at hinv
          exact hinv
        · have hf := hmem_map 1 v hv i
          have hcan : (![2 * v 0 + ((1 : ℤ) : QuadNeg3) * θ * v 1,
              -((1 : ℤ) : QuadNeg3) * θ * v 0 + 2 * v 1] : Fin 2 → QuadNeg3) = pell v :=
            funext <| Fin.forall_fin_two.mpr ⟨by
              dsimp only [pell, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
                Matrix.cons_val_zero]
              push_cast
              ring, by
              dsimp only [pell, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
                Matrix.cons_val_one, Matrix.cons_val_zero]
              push_cast
              ring⟩
          rwa [congrFun hcan i] at hf⟩
  let seq : ℕ → ℕ × ℕ := Nat.rec (1, 0) fun _ ab ↦ (2 * ab.1 + 3 * ab.2, ab.1 + 2 * ab.2)
  have hseq_eval : ∀ n : ℕ,
      (pellAut ^ n).1 ![1, 0] =
        ![((seq n).1 : QuadNeg3), -(((seq n).2 : QuadNeg3) * θ)] := by
    intro n
    induction n with
    | zero =>
      exact funext <| Fin.forall_fin_two.mpr ⟨by simp [seq], by simp [seq]⟩
    | succ n ih =>
      have hmul : (pellAut ^ (n + 1)).1 ![1, 0] = pellAut.1 ((pellAut ^ n).1 ![1, 0]) := by
        rw [pow_succ']
        rfl
      rw [hmul, ih]
      have hstep : seq (n + 1) = (2 * (seq n).1 + 3 * (seq n).2, (seq n).1 + 2 * (seq n).2) := rfl
      rw [hstep]
      refine funext <| Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · dsimp only [pellAut, pell, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        push_cast
        linear_combination -((seq n).2 : QuadNeg3) * hθ2
      · dsimp only [pellAut, pell, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        push_cast
        ring
  have hseq_pos : ∀ n : ℕ, 1 ≤ (seq n).1 := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      change 1 ≤ 2 * (seq n).1 + 3 * (seq n).2
      omega
  have hseq_strict : StrictMono (fun n : ℕ ↦ (seq n).1) :=
    strictMono_nat_of_lt_succ fun n ↦ by
      have hp := hseq_pos n
      change (seq n).1 < 2 * (seq n).1 + 3 * (seq n).2
      omega
  have hinj : Function.Injective (fun n : ℕ ↦ pellAut ^ n) := by
    intro m n hmn
    have h0 := congrFun (congrArg (fun g : LatticeAut _ _ ↦ g.1 ![1, 0]) hmn) 0
    rw [hseq_eval m, hseq_eval n] at h0
    simp only [Matrix.cons_val_zero] at h0
    have hre := congrArg QuadraticAlgebra.re h0
    simp only [QuadraticAlgebra.re_natCast] at hre
    exact hseq_strict.injective (Nat.cast_injective hre)
  exact ⟨hfull, hsd, Infinite.of_injective _ hinj⟩

end ConcreteAutomorphisms

end PaperLib.UnitaryShimura
