/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.BurnsideRing.Multiplication
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Burnside Ring Table of Marks, Mackey Product Formula, and Ghost Cokernel

This module develops the structural theory of the Burnside ring `BurnsideRing G` of a finite
group `G` built on the canonical `_root_.BurnsideRing` and `OrbitType` carriers, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Mackey's double-coset product decomposition**: for subgroups `H, K ≤ G` and any section `r`
   of double-coset representatives `H \ G / K`, the diagonal `G`-set `(G ⧸ H) × (G ⧸ K)`
   decomposes equivariantly into the disjoint union of transitive `G`-sets
   `G ⧸ (H ⊓ MulAut.conj (r D) • K)`, yielding the Burnside ring product formula.
2. **Table-of-marks (ghost) homomorphism**: the injective ring homomorphism into the ghost ring
   `OrbitType G → ℤ`, upper-triangular with respect to the subconjugacy partial order with
   diagonal entries `oH.weylCard = [N_G(H) : H]`.
3. **Rational algebra isomorphism**: after base change to `ℚ`, the ghost map induces a `ℚ`-algebra
   isomorphism `ℚ ⊗[ℤ] BurnsideRing G ≃ₐ[ℚ] (OrbitType G → ℚ)`.
4. **Exact finite cokernel order**: the cokernel
   `(OrbitType G → ℤ) ⧸ (burnsideGhostHom G).toAddMonoidHom.range` is finite of exact
   cardinality `∏_{[H]} [N_G(H) : H]`, specialized to `2` on `Multiplicative (ZMod 2)`.

## Main definitions

* `PaperLib.RepresentationTheory.Action.BurnsideRing`,
  `PaperLib.RepresentationTheory.Action.burnsideBasis`,
  `PaperLib.RepresentationTheory.Action.burnsideOfMulAction`: Burnside ring of a group,
  orbit-type basis `[G/H]`, and class `[X]` of a finite `G`-set.
* `PaperLib.RepresentationTheory.Action.mackeyCosetProdEquiv`: Mackey's explicit
  `G`-equivariant double-coset bijection `(G ⧸ H) × (G ⧸ K) ≃ Σ D, G ⧸ (H ⊓ r(D) K r(D)⁻¹)`.
* `PaperLib.RepresentationTheory.Action.burnsideGhostHom`: Burnside's table-of-marks (ghost) ring
  homomorphism `BurnsideRing G →+* (OrbitType G → ℤ)`.
* `PaperLib.RepresentationTheory.Action.burnsideGhostRatAlgHom`,
  `PaperLib.RepresentationTheory.Action.burnsideGhostRatAlgEquiv`: rational scalar-extension
  algebra isomorphism `ℚ ⊗[ℤ] BurnsideRing G ≃ₐ[ℚ] (OrbitType G → ℚ)`.
* `PaperLib.RepresentationTheory.Action.burnsideGhostCokernelEquiv`: explicit bijection between
  `∀ o : OrbitType G, Fin o.weylCard` and the ghost cokernel.

## Main results

* `PaperLib.RepresentationTheory.Action.burnsideOfMulAction_eq_sum_orbitCount_smul_basis`:
  orbit-type basis decomposition `[X] = ∑ o, n_o(X) • [G/H_o]` for any `G`-set `X`.
* `PaperLib.RepresentationTheory.Action.burnsideBasis_mul_eq_sum_doubleCoset`: Mackey product
  formula `[G/H] * [G/K] = ∑ D, [G / (H ⊓ r(D) K r(D)⁻¹)]` in `BurnsideRing G`.
* `PaperLib.RepresentationTheory.Action.burnsideGhostHom_basis_eq_zero_of_not_le`,
  `PaperLib.RepresentationTheory.Action.burnsideGhostHom_basis_self`,
  `PaperLib.RepresentationTheory.Action.weylCard_eq_index_normalizer`,
  `PaperLib.RepresentationTheory.Action.burnsideGhostHom_injective`: upper-triangularity, Weyl
  diagonal formula `[N_G(H) : H]`, and injectivity of the ghost homomorphism.
* `PaperLib.RepresentationTheory.Action.burnsideGhostRatAlgHom_bijective`: bijectivity of the
  rational ghost homomorphism.
* `PaperLib.RepresentationTheory.Action.finite_burnsideGhostCokernel`,
  `PaperLib.RepresentationTheory.Action.natCard_burnsideGhostCokernel_eq_prod_weylCard`,
  `PaperLib.RepresentationTheory.Action.natCard_burnsideGhostCokernel_eq_prod_normalizer_index`,
  `PaperLib.RepresentationTheory.Action.natCard_burnsideGhostCokernel_zmod2`: finiteness and
  exact cardinality `∏_{[H]} [N_G(H) : H]` of the ghost cokernel, and order `2` for `ZMod 2`.

## References

* T. tom Dieck, *Transformation Groups* (1987), De Gruyter Studies in Mathematics 8, Walter de
  Gruyter, Berlin, Chapter IV, ISBN 3-11-009745-1.
* S. Bouc, *Biset Functors for Finite Groups* (2010), Lecture Notes in Mathematics 1990,
  Springer-Verlag, Berlin, Chapter 2, doi:10.1007/978-3-642-11297-3, ISBN 978-3-642-11296-6.
* W. Burnside, *Theory of Groups of Finite Order* (1911), 2nd ed., Cambridge University Press,
  Chapter XII, Sections 180–181.

## Tags

Burnside ring, table of marks, ghost map, Mackey product formula, Weyl group, cokernel
-/

public section

namespace PaperLib.RepresentationTheory.Action

open scoped TensorProduct Pointwise

/-! ### Canonical Burnside ring aliases and basic API -/

/-- The Burnside ring of a group `G`, reusing the canonical `_root_.BurnsideRing` carrier. -/
public abbrev BurnsideRing (G : Type*) [Group G] : Type _ :=
  _root_.BurnsideRing G

/-- The canonical basis element `[G/H]` of `BurnsideRing G` indexed by an orbit type `o`. -/
noncomputable def burnsideBasis {G : Type*} [Group G] (o : OrbitType G) : BurnsideRing G :=
  _root_.BurnsideRing.basis o

/-- Definitional characterization of `burnsideBasis` via `_root_.BurnsideRing.basis`. -/
theorem burnsideBasis_def {G : Type*} [Group G] (o : OrbitType G) :
    burnsideBasis o = _root_.BurnsideRing.basis o := by
  unfold burnsideBasis
  rfl

/-- The coefficient of `burnsideBasis o` at its own orbit type `o` is `1`. -/
@[simp, grind =]
theorem coeff_burnsideBasis_self {G : Type*} [Group G] (o : OrbitType G) :
    (burnsideBasis o).coeff o = 1 :=
  _root_.BurnsideRing.coeff_basis_self o

/-- The coefficient of `burnsideBasis o` at any distinct orbit type `o' ≠ o` is `0`. -/
theorem coeff_burnsideBasis_of_ne {G : Type*} [Group G] {o o' : OrbitType G} (h : o ≠ o') :
    (burnsideBasis o).coeff o' = 0 :=
  _root_.BurnsideRing.coeff_basis_of_ne h

/-- The basis map `burnsideBasis` from `OrbitType G` to `BurnsideRing G` is injective. -/
theorem burnsideBasis_injective (G : Type*) [Group G] :
    Function.Injective (burnsideBasis (G := G)) :=
  _root_.BurnsideRing.basis_injective

/-- Every basis element `burnsideBasis o` in `BurnsideRing G` is nonzero. -/
theorem burnsideBasis_ne_zero {G : Type*} [Group G] (o : OrbitType G) :
    burnsideBasis o ≠ 0 :=
  _root_.BurnsideRing.basis_ne_zero o

/-- The basis element at the top orbit type `⊤ = [G]` equals the multiplicative identity `1`. -/
@[simp, grind =]
theorem burnsideBasis_top_eq_one (G : Type*) [Group G] :
    burnsideBasis (⊤ : OrbitType G) = 1 :=
  (_root_.BurnsideRing.one_def).symm

/-- Every element `a` of `BurnsideRing G` expands as `∑ o, a.coeff o • burnsideBasis o`. -/
theorem sum_coeff_smul_burnsideBasis {G : Type*} [Group G] [Finite G] (a : BurnsideRing G) :
    ∑ o : OrbitType G, a.coeff o • burnsideBasis o = a :=
  _root_.BurnsideRing.sum_coeff_smul_basis a

/-- The class `[X]` in `BurnsideRing G` of a `G`-set `X`. -/
noncomputable def burnsideOfMulAction {G : Type*} [Group G] [Finite G] (X : Type*) [MulAction G X] :
    BurnsideRing G :=
  _root_.BurnsideRing.ofMulAction X

/-- Definitional characterization of `burnsideOfMulAction` via `_root_.BurnsideRing.ofMulAction`. -/
theorem burnsideOfMulAction_def {G : Type*} [Group G] [Finite G] (X : Type*) [MulAction G X] :
    burnsideOfMulAction (G := G) X = _root_.BurnsideRing.ofMulAction X := by
  unfold burnsideOfMulAction
  rfl

/-- The Burnside class of the homogeneous `G`-set `G ⧸ H` is `burnsideBasis (OrbitType.mk H)`. -/
@[simp]
theorem burnsideOfMulAction_quotient {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    burnsideOfMulAction (G := G) (G ⧸ H) = burnsideBasis (OrbitType.mk H) :=
  _root_.BurnsideRing.ofMulAction_quotient H

/-- The Burnside class of a product `X × Y` of finite `G`-sets is `[X] * [Y]`. -/
@[simp, grind =]
theorem burnsideOfMulAction_prod {G : Type*} [Group G] [Finite G]
    (X Y : Type*) [MulAction G X] [MulAction G Y] [Finite X] [Finite Y] :
    burnsideOfMulAction (G := G) (X × Y) =
      burnsideOfMulAction (G := G) X * burnsideOfMulAction (G := G) Y :=
  _root_.BurnsideRing.ofMulAction_prod X Y

/-- The Burnside class of a disjoint union `X ⊕ Y` of finite `G`-sets is `[X] + [Y]`. -/
@[simp, grind =]
theorem burnsideOfMulAction_sum {G : Type*} [Group G] [Finite G]
    (X Y : Type*) [MulAction G X] [MulAction G Y] [Finite X] [Finite Y] :
    burnsideOfMulAction (G := G) (X ⊕ Y) =
      burnsideOfMulAction (G := G) X + burnsideOfMulAction (G := G) Y :=
  _root_.BurnsideRing.ofMulAction_sum X Y

/-- `G`-equivariant bijections between finite `G`-sets induce equal Burnside classes. -/
theorem burnsideOfMulAction_congr {G : Type*} [Group G] [Finite G]
    {X Y : Type*} [MulAction G X] [MulAction G Y] [Finite X] [Finite Y]
    (e : X ≃ Y) (he : MulAction.IsEquivariant G e) :
    burnsideOfMulAction (G := G) X = burnsideOfMulAction (G := G) Y :=
  _root_.BurnsideRing.ofMulAction_congr e he

/-- The Burnside class of an empty `G`-set is `0`. -/
@[simp, grind =]
theorem burnsideOfMulAction_isEmpty {G : Type*} [Group G] [Finite G]
    (X : Type*) [MulAction G X] [IsEmpty X] :
    burnsideOfMulAction (G := G) X = 0 :=
  _root_.BurnsideRing.ofMulAction_of_isEmpty X

/-- The Burnside class of a singleton `G`-set is `1`. -/
@[simp, grind =]
theorem burnsideOfMulAction_unique {G : Type*} [Group G] [Finite G]
    (X : Type*) [MulAction G X] [Unique X] :
    burnsideOfMulAction (G := G) X = 1 :=
  _root_.BurnsideRing.ofMulAction_of_unique X

/-- For a finite group `G`, the Burnside class `[X]` of any `G`-set `X` decomposes in the
standard orbit-type basis as
`∑ o : OrbitType G, (MulAction.orbitCount X o : ℤ) • burnsideBasis o`. -/
theorem burnsideOfMulAction_eq_sum_orbitCount_smul_basis {G : Type*} [Group G] [Finite G]
    (X : Type*) [MulAction G X] :
    burnsideOfMulAction (G := G) X =
      ∑ o : OrbitType G, (MulAction.orbitCount X o : ℤ) • burnsideBasis o := by
  simpa only [burnsideOfMulAction_def, _root_.BurnsideRing.coeff_ofMulAction] using
    (sum_coeff_smul_burnsideBasis (burnsideOfMulAction (G := G) X)).symm

/-! ### Mackey double-coset product decomposition -/

private def mackeyCosetProdInv {G : Type*} [Group G] (H K : Subgroup G)
    (r : DoubleCoset.Quotient (H : Set G) (K : Set G) → G) :
    (Σ D : DoubleCoset.Quotient (H : Set G) (K : Set G),
      G ⧸ (H ⊓ MulAut.conj (r D) • K)) → (G ⧸ H) × (G ⧸ K) :=
  fun p ↦
    Quotient.liftOn' p.2 (fun z : G ↦ ((z : G ⧸ H), ((z * r p.1 : G) : G ⧸ K))) fun z₁ z₂ h ↦ by
      rw [QuotientGroup.leftRel_apply] at h
      rcases h with ⟨hH, hK⟩
      have h1 : (z₁ : G ⧸ H) = (z₂ : G ⧸ H) :=
        QuotientGroup.eq.mpr hH
      have hK' : (z₁ * r p.1)⁻¹ * (z₂ * r p.1) ∈ K := by
        change z₁⁻¹ * z₂ ∈ MulAut.conj (r p.1) • K at hK
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hK
        have : (MulAut.conj (r p.1))⁻¹ (z₁⁻¹ * z₂) = (z₁ * r p.1)⁻¹ * (z₂ * r p.1) := by
          simp [MulAut.conj_symm_apply, mul_assoc]
        rwa [← this]
      have h2 : ((z₁ * r p.1 : G) : G ⧸ K) = ((z₂ * r p.1 : G) : G ⧸ K) :=
        QuotientGroup.eq.mpr hK'
      exact Prod.ext h1 h2

private theorem mackeyCosetProdInv_mk {G : Type*} [Group G] (H K : Subgroup G)
    (r : DoubleCoset.Quotient (H : Set G) (K : Set G) → G)
    (D : DoubleCoset.Quotient (H : Set G) (K : Set G)) (z : G) :
    mackeyCosetProdInv H K r ⟨D, (z : G ⧸ (H ⊓ MulAut.conj (r D) • K))⟩ =
      ((z : G ⧸ H), ((z * r D : G) : G ⧸ K)) := rfl

private theorem mackeyCosetProdInv_smul {G : Type*} [Group G] (H K : Subgroup G)
    (r : DoubleCoset.Quotient (H : Set G) (K : Set G) → G)
    (g : G) (D : DoubleCoset.Quotient (H : Set G) (K : Set G))
    (q : G ⧸ (H ⊓ MulAut.conj (r D) • K)) :
    mackeyCosetProdInv H K r ⟨D, g • q⟩ = g • mackeyCosetProdInv H K r ⟨D, q⟩ := by
  refine Quotient.inductionOn' q fun z ↦ ?_
  change mackeyCosetProdInv H K r ⟨D, ((g * z : G) : G ⧸ (H ⊓ MulAut.conj (r D) • K))⟩ =
    g • mackeyCosetProdInv H K r ⟨D, (z : G ⧸ (H ⊓ MulAut.conj (r D) • K))⟩
  simp only [mackeyCosetProdInv_mk, Prod.smul_mk]
  ext <;> simp [mul_assoc]

private theorem mackeyCosetProdInv_bijective {G : Type*} [Group G] (H K : Subgroup G)
    (r : DoubleCoset.Quotient (H : Set G) (K : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk H K (r D) = D) :
    Function.Bijective (mackeyCosetProdInv H K r) := by
  constructor
  · -- Step 1: Injectivity via double-coset recovery and `H ⊓ r(D) K r(D)⁻¹`.
    rintro ⟨D₁, q₁⟩ ⟨D₂, q₂⟩ h
    refine Quotient.inductionOn' q₁ (fun z₁ h ↦ ?_) h
    refine Quotient.inductionOn' q₂ (fun z₂ h ↦ ?_) h
    simp only [mackeyCosetProdInv_mk, Prod.mk.injEq] at h
    have hH : z₁⁻¹ * z₂ ∈ H := QuotientGroup.eq.mp h.1
    have hK : (z₁ * r D₁)⁻¹ * (z₂ * r D₂) ∈ K := QuotientGroup.eq.mp h.2
    have hD : D₁ = D₂ := by
      have hmem : r D₂ ∈ DoubleCoset.doubleCoset (r D₁) (H : Set G) (K : Set G) := by
        rw [DoubleCoset.mem_doubleCoset]
        refine ⟨(z₁⁻¹ * z₂)⁻¹, H.inv_mem hH, (z₁ * r D₁)⁻¹ * (z₂ * r D₂), hK, ?_⟩
        group
      have hmk : DoubleCoset.mk H K (r D₂) = DoubleCoset.mk H K (r D₁) :=
        DoubleCoset.mk_eq_of_doubleCoset_eq (DoubleCoset.doubleCoset_eq_of_mem hmem)
      rw [hr D₂, hr D₁] at hmk
      exact hmk.symm
    subst hD
    congr 1
    apply QuotientGroup.eq.mpr
    refine ⟨hH, ?_⟩
    change z₁⁻¹ * z₂ ∈ MulAut.conj (r D₁) • K
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    have hEq : (MulAut.conj (r D₁))⁻¹ (z₁⁻¹ * z₂) = (z₁ * r D₁)⁻¹ * (z₂ * r D₁) := by
      simp [MulAut.conj_symm_apply, mul_assoc]
    change (MulAut.conj (r D₁))⁻¹ (z₁⁻¹ * z₂) ∈ K
    rwa [hEq]
  · -- Step 2: Surjectivity by factoring `x⁻¹ * y = h * r(D) * k` in `D = H x⁻¹ y K`.
    rintro ⟨qH, qK⟩
    refine Quotient.inductionOn' qH fun x ↦ ?_
    refine Quotient.inductionOn' qK fun y ↦ ?_
    let D : DoubleCoset.Quotient (H : Set G) (K : Set G) :=
      DoubleCoset.mk H K (x⁻¹ * y)
    have hmk : DoubleCoset.mk H K (r D) = DoubleCoset.mk H K (x⁻¹ * y) := hr D
    rcases DoubleCoset.rel_iff.mp (Quotient.exact' hmk) with ⟨h, hh, k, hk, hxy⟩
    refine ⟨⟨D, ((x * h : G) : G ⧸ (H ⊓ MulAut.conj (r D) • K))⟩, ?_⟩
    rw [mackeyCosetProdInv_mk]
    apply Prod.ext
    · apply QuotientGroup.eq.mpr
      have : (x * h)⁻¹ * x = h⁻¹ := by group
      rw [this]
      exact H.inv_mem hh
    · apply QuotientGroup.eq.mpr
      have : (x * h * r D)⁻¹ * y = k := by
        calc
          (x * h * r D)⁻¹ * y = (r D)⁻¹ * h⁻¹ * (x⁻¹ * y) := by group
          _ = (r D)⁻¹ * h⁻¹ * (h * r D * k) := by rw [hxy]
          _ = k := by group
      rw [this]
      exact hk

/-- Mackey's explicit double-coset bijection decomposing the diagonal `G`-set `(G ⧸ H) × (G ⧸ K)`
into transitive `G`-sets indexed by `H \ G / K`. -/
noncomputable def mackeyCosetProdEquiv {G : Type*} [Group G] (H K : Subgroup G)
    (r : DoubleCoset.Quotient (H : Set G) (K : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk H K (r D) = D) :
    (G ⧸ H) × (G ⧸ K) ≃
      Σ D : DoubleCoset.Quotient (H : Set G) (K : Set G),
        G ⧸ (H ⊓ MulAut.conj (r D) • K) :=
  (Equiv.ofBijective (mackeyCosetProdInv H K r) (mackeyCosetProdInv_bijective H K r hr)).symm

/-- Evaluation of `(mackeyCosetProdEquiv H K r hr).symm` on a coset representative. -/
@[simp, grind =]
theorem mackeyCosetProdEquiv_symm_apply_mk {G : Type*} [Group G] (H K : Subgroup G)
    (r : DoubleCoset.Quotient (H : Set G) (K : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk H K (r D) = D)
    (D : DoubleCoset.Quotient (H : Set G) (K : Set G)) (z : G) :
    (mackeyCosetProdEquiv H K r hr).symm ⟨D, (z : G ⧸ (H ⊓ MulAut.conj (r D) • K))⟩ =
      ((z : G ⧸ H), ((z * r D : G) : G ⧸ K)) := by
  unfold mackeyCosetProdEquiv
  rfl

/-- Left `G`-equivariance of `(mackeyCosetProdEquiv H K r hr).symm`. -/
@[simp, grind =]
theorem mackeyCosetProdEquiv_symm_smul {G : Type*} [Group G] (H K : Subgroup G)
    (r : DoubleCoset.Quotient (H : Set G) (K : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk H K (r D) = D)
    (g : G) (D : DoubleCoset.Quotient (H : Set G) (K : Set G))
    (q : G ⧸ (H ⊓ MulAut.conj (r D) • K)) :
    (mackeyCosetProdEquiv H K r hr).symm ⟨D, g • q⟩ =
      g • (mackeyCosetProdEquiv H K r hr).symm ⟨D, q⟩ :=
  mackeyCosetProdInv_smul H K r g D q

/-- Left `G`-equivariance of Mackey's double-coset product bijection (stated fiberwise without
introducing an orphan global `MulAction` instance on `Sigma`). -/
@[simp, grind =]
theorem mackeyCosetProdEquiv_smul {G : Type*} [Group G] (H K : Subgroup G)
    (r : DoubleCoset.Quotient (H : Set G) (K : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk H K (r D) = D)
    (g : G) (p : (G ⧸ H) × (G ⧸ K)) :
    mackeyCosetProdEquiv H K r hr (g • p) =
      ⟨(mackeyCosetProdEquiv H K r hr p).1, g • (mackeyCosetProdEquiv H K r hr p).2⟩ := by
  apply (mackeyCosetProdEquiv H K r hr).symm.injective
  rw [Equiv.symm_apply_apply]
  rcases hq : mackeyCosetProdEquiv H K r hr p with ⟨D, q⟩
  simp only [mackeyCosetProdEquiv_symm_smul]
  have hp : (mackeyCosetProdEquiv H K r hr).symm ⟨D, q⟩ = p := by
    rw [← hq, Equiv.symm_apply_apply]
  rw [hp]

private noncomputable def mackeyFixedPointsEquiv {G : Type*} [Group G] (L H K : Subgroup G)
    (r : DoubleCoset.Quotient (H : Set G) (K : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk H K (r D) = D) :
    MulAction.fixedPointsSet L ((G ⧸ H) × (G ⧸ K)) ≃
      Σ D : DoubleCoset.Quotient (H : Set G) (K : Set G),
        MulAction.fixedPointsSet L (G ⧸ (H ⊓ MulAut.conj (r D) • K)) where
  toFun x :=
    ⟨(mackeyCosetProdEquiv H K r hr x.1).1,
      ⟨(mackeyCosetProdEquiv H K r hr x.1).2, by
        intro g hg
        have hfix : g • x.1 = x.1 := x.2 g hg
        have hsmul := mackeyCosetProdEquiv_smul H K r hr g x.1
        rw [hfix] at hsmul
        exact eq_of_heq (Sigma.ext_iff.mp hsmul.symm).2⟩⟩
  invFun y :=
    ⟨(mackeyCosetProdEquiv H K r hr).symm ⟨y.1, y.2.1⟩, by
      intro g hg
      rw [← mackeyCosetProdEquiv_symm_smul H K r hr g y.1 y.2.1, y.2.2 g hg]⟩
  left_inv x := by
    ext1
    exact (mackeyCosetProdEquiv H K r hr).symm_apply_apply x.1
  right_inv y := by
    rcases y with ⟨D, ⟨q, hq⟩⟩
    dsimp only
    have hEq : mackeyCosetProdEquiv H K r hr
        ((mackeyCosetProdEquiv H K r hr).symm ⟨D, q⟩) = ⟨D, q⟩ :=
      (mackeyCosetProdEquiv H K r hr).apply_symm_apply ⟨D, q⟩
    have haux : ∀ (p : Σ D : DoubleCoset.Quotient (H : Set G) (K : Set G),
        G ⧸ (H ⊓ MulAut.conj (r D) • K))
        (hp : p.2 ∈ MulAction.fixedPointsSet L (G ⧸ (H ⊓ MulAut.conj (r p.1) • K))),
        p = ⟨D, q⟩ →
        (⟨p.1, ⟨p.2, hp⟩⟩ : Σ D : DoubleCoset.Quotient (H : Set G) (K : Set G),
          MulAction.fixedPointsSet L (G ⧸ (H ⊓ MulAut.conj (r D) • K))) = ⟨D, ⟨q, hq⟩⟩ := by
      rintro _ _ rfl
      rfl
    exact haux _ _ hEq

/-- Mackey's product formula in the Burnside ring: the product of transitive basis elements
`[G/H] * [G/K]` decomposes as the sum over double cosets `D ∈ H \ G / K` of
`[G / (H ⊓ r(D) K r(D)⁻¹)]`. -/
theorem burnsideBasis_mul_eq_sum_doubleCoset {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G)
    [Fintype (DoubleCoset.Quotient (H : Set G) (K : Set G))]
    (r : DoubleCoset.Quotient (H : Set G) (K : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk H K (r D) = D) :
    burnsideBasis (OrbitType.mk H) * burnsideBasis (OrbitType.mk K) =
      ∑ D : DoubleCoset.Quotient (H : Set G) (K : Set G),
        burnsideBasis (OrbitType.mk (H ⊓ MulAut.conj (r D) • K)) := by
  -- Step 1: Reduce equality in `BurnsideRing G` to equality of `L`-marks for every `L ≤ G`.
  apply _root_.BurnsideRing.mark_injective
  intro oL
  refine OrbitType.ind (fun L ↦ ?_) oL
  rw [burnsideBasis_def, burnsideBasis_def, _root_.BurnsideRing.mark_mul,
    ← _root_.BurnsideRing.ofMulAction_quotient H, ← _root_.BurnsideRing.ofMulAction_quotient K,
    ← _root_.BurnsideRing.mark_mul, ← _root_.BurnsideRing.ofMulAction_prod,
    _root_.BurnsideRing.mark_ofMulAction]
  -- Step 2: Match the sum of `L`-fixed-point cardinalities via `mackeyFixedPointsEquiv`.
  rw [map_sum]
  have hRHS :
      ∑ D : DoubleCoset.Quotient (H : Set G) (K : Set G),
        _root_.BurnsideRing.mark (OrbitType.mk L)
          (burnsideBasis (OrbitType.mk (H ⊓ MulAut.conj (r D) • K))) =
      ∑ D : DoubleCoset.Quotient (H : Set G) (K : Set G),
        (Nat.card (MulAction.fixedPointsSet L (G ⧸ (H ⊓ MulAut.conj (r D) • K))) : ℤ) := by
    refine Finset.sum_congr rfl fun D _ ↦ ?_
    rw [burnsideBasis_def, ← _root_.BurnsideRing.ofMulAction_quotient,
      _root_.BurnsideRing.mark_ofMulAction]
  rw [hRHS, ← Nat.cast_sum]
  congr 1
  rw [Nat.card_congr (mackeyFixedPointsEquiv L H K r hr), Nat.card_sigma]

/-! ### Burnside's table-of-marks (ghost) ring homomorphism -/

/-- The table-of-marks (ghost) ring homomorphism from `BurnsideRing G` to `OrbitType G → ℤ`. -/
noncomputable def burnsideGhostHom (G : Type*) [Group G] [Finite G] :
    BurnsideRing G →+* (OrbitType G → ℤ) :=
  _root_.BurnsideRing.totalMarkRingHom

/-- Definitional characterization of `burnsideGhostHom` via
`_root_.BurnsideRing.totalMarkRingHom`. -/
theorem burnsideGhostHom_def (G : Type*) [Group G] [Finite G] :
    burnsideGhostHom G = _root_.BurnsideRing.totalMarkRingHom := by
  unfold burnsideGhostHom
  rfl

/-- Evaluating `burnsideGhostHom G a` at `oL` yields `_root_.BurnsideRing.mark oL a`. -/
@[grind =]
theorem burnsideGhostHom_apply {G : Type*} [Group G] [Finite G]
    (a : BurnsideRing G) (oL : OrbitType G) :
    burnsideGhostHom G a oL = _root_.BurnsideRing.mark oL a :=
  _root_.BurnsideRing.totalMarkRingHom_apply a oL

/-- The ghost component of `[X]` at `OrbitType.mk L` equals `Nat.card (X^L)`. -/
@[grind =]
theorem burnsideGhostHom_ofMulAction {G : Type*} [Group G] [Finite G]
    (X : Type*) [MulAction G X] [Finite X] (L : Subgroup G) :
    burnsideGhostHom G (burnsideOfMulAction X) (OrbitType.mk L) =
      (Nat.card (MulAction.fixedPointsSet L X) : ℤ) := by
  rw [burnsideGhostHom_apply, burnsideOfMulAction_def, _root_.BurnsideRing.mark_ofMulAction]

/-- Evaluating the ghost map on `[X]` at `oL` yields `MulAction.orbitTypeMark oL X`. -/
@[simp, grind =]
theorem burnsideGhostHom_ofMulAction_orbitType {G : Type*} [Group G] [Finite G]
    (X : Type*) [MulAction G X] [Finite X] (oL : OrbitType G) :
    burnsideGhostHom G (burnsideOfMulAction X) oL = (MulAction.orbitTypeMark oL X : ℤ) := by
  rw [burnsideGhostHom_apply, burnsideOfMulAction_def,
    _root_.BurnsideRing.mark_ofMulAction_orbitType]

/-- Evaluation of the ghost homomorphism on a basis element `burnsideBasis oH` at `oL`. -/
theorem burnsideGhostHom_basis {G : Type*} [Group G] [Finite G] (oL oH : OrbitType G) :
    burnsideGhostHom G (burnsideBasis oH) oL =
      (OrbitType.subconjugateCount oL oH : ℤ) * (oH.weylCard : ℤ) := by
  rw [burnsideGhostHom_apply, burnsideBasis_def, _root_.BurnsideRing.mark_basis]

/-- Upper-triangularity of the table of marks: the `oL`-mark of `[G/H]` vanishes unless
`oL ≤ oH` in the subconjugacy partial order. -/
theorem burnsideGhostHom_basis_eq_zero_of_not_le {G : Type*} [Group G] [Finite G]
    {oL oH : OrbitType G} (h : ¬ oL ≤ oH) :
    burnsideGhostHom G (burnsideBasis oH) oL = 0 := by
  rw [burnsideGhostHom_basis, OrbitType.subconjugateCount_eq_zero_of_not_le h]
  simp

/-- Diagonal entries of the table of marks equal the Weyl group cardinality `|N_G(H) / H|`. -/
@[simp, grind =]
theorem burnsideGhostHom_basis_self {G : Type*} [Group G] [Finite G] (oH : OrbitType G) :
    burnsideGhostHom G (burnsideBasis oH) oH = (oH.weylCard : ℤ) := by
  rw [burnsideGhostHom_basis, OrbitType.subconjugateCount_self]
  simp

/-- Every diagonal entry of the table of marks is strictly positive. -/
theorem burnsideGhostHom_basis_self_pos {G : Type*} [Group G] [Finite G] (oH : OrbitType G) :
    0 < burnsideGhostHom G (burnsideBasis oH) oH := by
  rw [burnsideGhostHom_basis_self]
  exact_mod_cast oH.weylCard_pos

/-- The Weyl cardinality `(OrbitType.mk H).weylCard` equals the relative index `[N_G(H) : H]`. -/
theorem weylCard_eq_index_normalizer {G : Type*} [Group G] (H : Subgroup G) :
    (OrbitType.mk H).weylCard = H.relIndex (Subgroup.normalizer (H : Set G)) := by
  rw [OrbitType.weylCard_mk]
  rfl

/-- The Weyl cardinality `o.weylCard` equals the relative index `[N_G(o.out) : o.out]`. -/
theorem weylCard_out_eq_relIndex_normalizer {G : Type*} [Group G] (o : OrbitType G) :
    o.weylCard = o.out.relIndex (Subgroup.normalizer (o.out : Set G)) := by
  have h := weylCard_eq_index_normalizer o.out
  rwa [OrbitType.mk_out] at h

/-- Burnside's ghost homomorphism is injective for every finite group `G`. -/
theorem burnsideGhostHom_injective (G : Type*) [Group G] [Finite G] :
    Function.Injective (burnsideGhostHom G) :=
  _root_.BurnsideRing.totalMarkRingHom_injective

/-! ### Upper-triangular induction helpers over `OrbitType G` -/

private lemma orbitType_downward_ind {G : Type*} [Group G] [Finite G]
    {P : OrbitType G → Prop}
    (h : ∀ o : OrbitType G, (∀ oK : OrbitType G, o < oK → P oK) → P o)
    (o : OrbitType G) : P o := by
  suffices hstrong : ∀ k : ℕ, ∀ o' : OrbitType G, Nat.card G - o'.card ≤ k → P o' from
    hstrong (Nat.card G) o (Nat.sub_le _ _)
  intro k
  induction k with
  | zero =>
    intro o' _
    refine h o' fun oK hlt ↦ False.elim ?_
    have hlt_card := OrbitType.card_lt_of_lt hlt
    have hleG := oK.card_le_card_group
    omega
  | succ k ih =>
    intro o' _
    refine h o' fun oK hlt ↦ ih oK ?_
    have hlt_card := OrbitType.card_lt_of_lt hlt
    have hleG := oK.card_le_card_group
    omega

private lemma orbitType_upward_ind {G : Type*} [Group G] [Finite G]
    {P : OrbitType G → Prop}
    (h : ∀ o : OrbitType G, (∀ oL : OrbitType G, oL < o → P oL) → P o)
    (o : OrbitType G) : P o := by
  suffices hstrong : ∀ k : ℕ, ∀ o' : OrbitType G, o'.card ≤ k → P o' from
    hstrong (Nat.card G) o o.card_le_card_group
  intro k
  induction k with
  | zero =>
    intro o' ho'
    have hpos := o'.card_pos
    omega
  | succ k ih =>
    intro o' ho'
    refine h o' fun oL hlt ↦ ih oL ?_
    have hlt_card := OrbitType.card_lt_of_lt hlt
    omega

private lemma sum_eq_single_of_upperTriangular {G M : Type*} [Group G] [Finite G]
    [AddCommMonoid M] (o : OrbitType G) (F : OrbitType G → M)
    (hgt : ∀ oK : OrbitType G, o < oK → F oK = 0)
    (hnotle : ∀ oK : OrbitType G, ¬ o ≤ oK → F oK = 0) :
    ∑ oK : OrbitType G, F oK = F o := by
  refine Finset.sum_eq_single o (fun oK _ hne ↦ ?_) (by simp)
  by_cases hle : o ≤ oK
  · exact hgt oK (lt_of_le_of_ne hle hne.symm)
  · exact hnotle oK hle

/-! ### Rational algebra isomorphism after tensoring with `ℚ` -/

/-- The `ℚ`-algebra homomorphism `ℚ ⊗[ℤ] BurnsideRing G →ₐ[ℚ] (OrbitType G → ℚ)` obtained by
base-changing the ghost ring homomorphism to `ℚ`. -/
noncomputable def burnsideGhostRatAlgHom (G : Type*) [Group G] [Finite G] :
    (ℚ ⊗[ℤ] BurnsideRing G) →ₐ[ℚ] (OrbitType G → ℚ) :=
  Algebra.TensorProduct.lift
    (Algebra.ofId ℚ (OrbitType G → ℚ))
    (((RingHom.pi fun o : OrbitType G ↦
        (Int.castRingHom ℚ).comp (Pi.evalRingHom (fun _ : OrbitType G ↦ ℤ) o)).comp
      (burnsideGhostHom G)).toIntAlgHom)
    (fun _ _ ↦ Commute.all _ _)

/-- Evaluation of `burnsideGhostRatAlgHom` on a pure tensor `q ⊗ₜ[ℤ] a`. -/
@[simp, grind =]
theorem burnsideGhostRatAlgHom_tmul {G : Type*} [Group G] [Finite G]
    (q : ℚ) (a : BurnsideRing G) (o : OrbitType G) :
    burnsideGhostRatAlgHom G (q ⊗ₜ[ℤ] a) o = q * (burnsideGhostHom G a o : ℚ) := by
  rw [burnsideGhostRatAlgHom, Algebra.TensorProduct.lift_tmul]
  simp [Algebra.ofId, Pi.algebraMap_apply]

private theorem exists_sum_tmul_burnsideBasis {G : Type*} [Group G] [Finite G]
    (x : ℚ ⊗[ℤ] BurnsideRing G) :
    ∃ c : OrbitType G → ℚ, x = ∑ o : OrbitType G, c o ⊗ₜ[ℤ] burnsideBasis o := by
  induction x using TensorProduct.inductionOn with
  | tmul q a =>
    refine ⟨fun o ↦ q * (a.coeff o : ℚ), ?_⟩
    conv_lhs => rw [← sum_coeff_smul_burnsideBasis a]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [← TensorProduct.smul_tmul, zsmul_eq_mul, mul_comm]
  | add x y ihx ihy =>
    rcases ihx with ⟨cx, rfl⟩
    rcases ihy with ⟨cy, rfl⟩
    refine ⟨cx + cy, ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    simp [TensorProduct.add_tmul]

/-- The rationalized ghost algebra homomorphism `burnsideGhostRatAlgHom G` is injective. -/
theorem burnsideGhostRatAlgHom_injective (G : Type*) [Group G] [Finite G] :
    Function.Injective (burnsideGhostRatAlgHom G) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rcases exists_sum_tmul_burnsideBasis x with ⟨c, rfl⟩
  suffices hc : ∀ o : OrbitType G, c o = 0 by
    simp [hc]
  -- Step 1: Vanishing of coefficients by downward upper-triangular induction on orbit types.
  refine orbitType_downward_ind fun o ih ↦ ?_
  have heval : burnsideGhostRatAlgHom G (∑ oK : OrbitType G, c oK ⊗ₜ[ℤ] burnsideBasis oK) o = 0 :=
    congrFun hx o
  rw [map_sum, Finset.sum_apply, sum_eq_single_of_upperTriangular o] at heval
  · rw [burnsideGhostRatAlgHom_tmul, burnsideGhostHom_basis_self] at heval
    have hw : (o.weylCard : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt o.weylCard_pos)
    exact (mul_eq_zero.mp heval).resolve_right hw
  · intro oK hlt
    rw [burnsideGhostRatAlgHom_tmul, ih oK hlt, zero_mul]
  · intro oK hnotle
    rw [burnsideGhostRatAlgHom_tmul, burnsideGhostHom_basis_eq_zero_of_not_le hnotle,
      Int.cast_zero, mul_zero]

private theorem exists_burnsideGhostRatAlgHom_eq_single {G : Type*} [Group G] [Finite G]
    [DecidableEq (OrbitType G)] (o : OrbitType G) :
    ∃ x : ℚ ⊗[ℤ] BurnsideRing G, burnsideGhostRatAlgHom G x = Pi.single o (1 : ℚ) := by
  classical
  refine orbitType_upward_ind
    (P := fun o' ↦ ∃ x : ℚ ⊗[ℤ] BurnsideRing G, burnsideGhostRatAlgHom G x = Pi.single o' (1 : ℚ))
    (fun o ih ↦ ?_) o
  let S : Finset (OrbitType G) := Finset.univ.filter (fun oL : OrbitType G ↦ oL < o)
  have hbelow : ∀ oL ∈ S,
      ∃ x : ℚ ⊗[ℤ] BurnsideRing G, burnsideGhostRatAlgHom G x = Pi.single oL (1 : ℚ) :=
    fun oL hoL ↦ ih oL (Finset.mem_filter.mp hoL).2
  choose pre hpre using hbelow
  let v : ℚ ⊗[ℤ] BurnsideRing G := (o.weylCard : ℚ)⁻¹ ⊗ₜ[ℤ] burnsideBasis o
  refine ⟨v - ∑ oL ∈ S.attach, (burnsideGhostRatAlgHom G v oL.1) • pre oL.1 oL.2, ?_⟩
  ext o'
  rw [map_sub, Pi.sub_apply, map_sum, Finset.sum_apply]
  have hsum :
      ∑ oL ∈ S.attach,
        burnsideGhostRatAlgHom G ((burnsideGhostRatAlgHom G v oL.1) • pre oL.1 oL.2) o' =
      if o' ∈ S then burnsideGhostRatAlgHom G v o' else 0 := by
    have hrew :
        ∀ oL ∈ S.attach,
          burnsideGhostRatAlgHom G ((burnsideGhostRatAlgHom G v oL.1) • pre oL.1 oL.2) o' =
            burnsideGhostRatAlgHom G v oL.1 *
              (Pi.single (M := fun _ : OrbitType G ↦ ℚ) oL.1 (1 : ℚ)) o' := by
      intro oL _
      rw [map_smul, Pi.smul_apply, smul_eq_mul, hpre oL.1 oL.2]
    rw [Finset.sum_congr rfl hrew]
    split_ifs with ho'
    · rw [Finset.sum_eq_single ⟨o', ho'⟩]
      · simp
      · rintro ⟨oL, hoL⟩ _ hne
        have hne' : o' ≠ oL := fun h ↦ hne (Subtype.ext h.symm)
        simp [Pi.single_eq_of_ne hne']
      · intro hmem
        exact (hmem (Finset.mem_attach _ _)).elim
    · refine Finset.sum_eq_zero fun oL _ ↦ ?_
      have hne' : o' ≠ oL.1 := fun h ↦ ho' (h ▸ oL.2)
      simp [Pi.single_eq_of_ne hne']
  rw [hsum]
  by_cases hEq : o' = o
  · subst hEq
    have hnotmem : o' ∉ S := by simp [S]
    simp only [hnotmem, ↓reduceIte, sub_zero, Pi.single_eq_same, v,
      burnsideGhostRatAlgHom_tmul, burnsideGhostHom_basis_self]
    have hw : (o'.weylCard : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt o'.weylCard_pos)
    exact inv_mul_cancel₀ hw
  · rw [Pi.single_eq_of_ne hEq]
    by_cases hlt' : o' < o
    · have hmem : o' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩
      simp [hmem]
    · have hnotmem : o' ∉ S := by simp [S, hlt']
      have hnotle : ¬ o' ≤ o := fun hle' ↦ hlt' (lt_of_le_of_ne hle' hEq)
      simp [hnotmem, v, burnsideGhostHom_basis_eq_zero_of_not_le hnotle]

/-- The rationalized ghost algebra homomorphism `burnsideGhostRatAlgHom G` is surjective. -/
theorem burnsideGhostRatAlgHom_surjective (G : Type*) [Group G] [Finite G] :
    Function.Surjective (burnsideGhostRatAlgHom G) := by
  classical
  intro f
  choose pre hpre using fun o : OrbitType G ↦ exists_burnsideGhostRatAlgHom_eq_single o
  refine ⟨∑ o : OrbitType G, f o • pre o, ?_⟩
  ext o'
  rw [map_sum, Finset.sum_apply]
  have hrew : ∀ o ∈ (Finset.univ : Finset (OrbitType G)),
      burnsideGhostRatAlgHom G (f o • pre o) o' =
        f o * (Pi.single (M := fun _ : OrbitType G ↦ ℚ) o (1 : ℚ)) o' := by
    intro o _
    rw [map_smul, Pi.smul_apply, smul_eq_mul, hpre o]
  rw [Finset.sum_congr rfl hrew, Finset.sum_eq_single o']
  · simp
  · intro o _ hne
    simp [Pi.single_eq_of_ne hne.symm]
  · simp

/-- The rationalized ghost algebra homomorphism `burnsideGhostRatAlgHom G` is bijective. -/
theorem burnsideGhostRatAlgHom_bijective (G : Type*) [Group G] [Finite G] :
    Function.Bijective (burnsideGhostRatAlgHom G) :=
  ⟨burnsideGhostRatAlgHom_injective G, burnsideGhostRatAlgHom_surjective G⟩

/-- Burnside's rational algebra isomorphism `ℚ ⊗[ℤ] BurnsideRing G ≃ₐ[ℚ] (OrbitType G → ℚ)`. -/
noncomputable def burnsideGhostRatAlgEquiv (G : Type*) [Group G] [Finite G] :
    (ℚ ⊗[ℤ] BurnsideRing G) ≃ₐ[ℚ] (OrbitType G → ℚ) :=
  AlgEquiv.ofBijective (burnsideGhostRatAlgHom G) (burnsideGhostRatAlgHom_bijective G)

/-- The underlying `ℚ`-algebra homomorphism of `burnsideGhostRatAlgEquiv G` is
`burnsideGhostRatAlgHom G`. -/
@[simp, grind =]
theorem toAlgHom_burnsideGhostRatAlgEquiv (G : Type*) [Group G] [Finite G] :
    (burnsideGhostRatAlgEquiv G).toAlgHom = burnsideGhostRatAlgHom G := by
  unfold burnsideGhostRatAlgEquiv
  rfl

/-- Applying `burnsideGhostRatAlgEquiv G` coincides with `burnsideGhostRatAlgHom G`. -/
@[grind =]
theorem burnsideGhostRatAlgEquiv_apply {G : Type*} [Group G] [Finite G]
    (x : ℚ ⊗[ℤ] BurnsideRing G) :
    burnsideGhostRatAlgEquiv G x = burnsideGhostRatAlgHom G x := by
  unfold burnsideGhostRatAlgEquiv
  rfl

/-- Evaluation of `burnsideGhostRatAlgEquiv G` on a pure tensor `q ⊗ₜ[ℤ] a`. -/
@[simp, grind =]
theorem burnsideGhostRatAlgEquiv_tmul {G : Type*} [Group G] [Finite G]
    (q : ℚ) (a : BurnsideRing G) (o : OrbitType G) :
    burnsideGhostRatAlgEquiv G (q ⊗ₜ[ℤ] a) o = q * (burnsideGhostHom G a o : ℚ) :=
  burnsideGhostRatAlgHom_tmul q a o

/-! ### Exact finite cokernel order `∏_{[H]} [N_G(H) : H]` -/

private noncomputable def burnsideGhostCokernelMap (G : Type*) [Group G] [Finite G] :
    (∀ o : OrbitType G, Fin o.weylCard) →
      (OrbitType G → ℤ) ⧸ (burnsideGhostHom G).toAddMonoidHom.range :=
  fun f ↦ QuotientAddGroup.mk (fun o ↦ (f o : ℤ))

private theorem burnsideGhostCokernelMap_injective (G : Type*) [Group G] [Finite G] :
    Function.Injective (burnsideGhostCokernelMap G) := by
  intro f₁ f₂ hEq
  -- Step 1: Express the difference of residue tuples as `burnsideGhostHom G a`.
  have hmem :
      -(fun o : OrbitType G ↦ (f₁ o : ℤ)) + (fun o : OrbitType G ↦ (f₂ o : ℤ)) ∈
        (burnsideGhostHom G).toAddMonoidHom.range :=
    QuotientAddGroup.eq.mp hEq
  rcases hmem with ⟨a, ha⟩
  -- Step 2: Show `a.coeff o = 0` for all `o` by upper-triangular downward induction.
  have hcoeff : ∀ o : OrbitType G, a.coeff o = 0 := by
    refine orbitType_downward_ind fun o ih ↦ ?_
    have heval : burnsideGhostHom G a o = (f₂ o : ℤ) - (f₁ o : ℤ) := by
      have hcongr := congrFun ha o
      simpa [sub_eq_add_neg, add_comm] using hcongr
    rw [burnsideGhostHom_apply, _root_.BurnsideRing.mark_apply,
      sum_eq_single_of_upperTriangular o] at heval
    · rw [OrbitType.subconjugateCount_self, Nat.cast_one, mul_one] at heval
      have h1 : (0 : ℤ) ≤ (f₁ o : ℤ) ∧ (f₁ o : ℤ) < (o.weylCard : ℤ) :=
        ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (f₁ o).isLt⟩
      have h2 : (0 : ℤ) ≤ (f₂ o : ℤ) ∧ (f₂ o : ℤ) < (o.weylCard : ℤ) :=
        ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (f₂ o).isLt⟩
      have hw : (0 : ℤ) < (o.weylCard : ℤ) := Nat.cast_pos.mpr o.weylCard_pos
      nlinarith
    · intro oK hlt
      rw [ih oK hlt, zero_mul, zero_mul]
    · intro oK hnotle
      rw [OrbitType.subconjugateCount_eq_zero_of_not_le hnotle, Nat.cast_zero, mul_zero, zero_mul]
  -- Step 3: Conclude `a = 0` and hence `f₁ = f₂`.
  have ha0 : a = 0 := by
    apply _root_.BurnsideRing.ext_coeff
    intro o
    rw [_root_.BurnsideRing.coeff_zero]
    exact hcoeff o
  subst ha0
  funext o
  have ho := congrFun ha o
  simp only [RingHom.toAddMonoidHom_eq_coe, map_zero, Pi.zero_apply,
    Pi.add_apply, Pi.neg_apply] at ho
  exact Fin.ext (by omega)

private theorem exists_burnsideGhost_emod_below {G : Type*} [Group G] [Finite G]
    (m : OrbitType G → ℤ) :
    ∀ k : ℕ, ∃ a : BurnsideRing G, ∀ o : OrbitType G, Nat.card G - o.card < k →
      0 ≤ (m - burnsideGhostHom G a) o ∧ (m - burnsideGhostHom G a) o < (o.weylCard : ℤ) := by
  classical
  intro k
  induction k with
  | zero => exact ⟨0, fun _ ho ↦ (Nat.not_lt_zero _ ho).elim⟩
  | succ k ih =>
    rcases ih with ⟨a₀, ha₀⟩
    let m' : OrbitType G → ℤ := m - burnsideGhostHom G a₀
    let S : Finset (OrbitType G) :=
      Finset.univ.filter (fun o : OrbitType G ↦ Nat.card G - o.card = k)
    let δ : BurnsideRing G := ∑ o ∈ S, (m' o / (o.weylCard : ℤ)) • burnsideBasis o
    refine ⟨a₀ + δ, fun oL hoL ↦ ?_⟩
    have hsub : (m - burnsideGhostHom G (a₀ + δ)) oL = m' oL - burnsideGhostHom G δ oL := by
      simp [m', map_add, sub_sub]
    rw [hsub]
    by_cases hlt : Nat.card G - oL.card < k
    · -- Step 1: Entries at strictly higher levels `< k` are untouched by upper-triangularity.
      have hδ0 : burnsideGhostHom G δ oL = 0 := by
        simp only [δ, map_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun o ho ↦ ?_
        have hcard : Nat.card G - o.card = k := (Finset.mem_filter.mp ho).2
        have hnotle : ¬ oL ≤ o := by
          intro hle
          have hleG := o.card_le_card_group
          have hleG' := oL.card_le_card_group
          rcases eq_or_lt_of_le hle with rfl | hlt'
          · omega
          · have := OrbitType.card_lt_of_lt hlt'
            omega
        rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul,
          burnsideGhostHom_basis_eq_zero_of_not_le hnotle, mul_zero]
      rw [hδ0, sub_zero]
      exact ha₀ oL hlt
    · -- Step 2: Reduce every entry at level `k` into `[0, oL.weylCard)` via Euclidean division.
      have hEq : Nat.card G - oL.card = k := by omega
      have hmem : oL ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩
      have hδ : burnsideGhostHom G δ oL = (m' oL / (oL.weylCard : ℤ)) * (oL.weylCard : ℤ) := by
        simp only [δ, map_sum, Finset.sum_apply]
        rw [Finset.sum_eq_single oL]
        · rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, burnsideGhostHom_basis_self]
          simp
        · intro o ho hne
          have hcard : Nat.card G - o.card = k := (Finset.mem_filter.mp ho).2
          have hnotle : ¬ oL ≤ o := by
            intro hle
            have hlt' := lt_of_le_of_ne hle hne.symm
            have := OrbitType.card_lt_of_lt hlt'
            have := o.card_le_card_group
            have := oL.card_le_card_group
            omega
          rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul,
            burnsideGhostHom_basis_eq_zero_of_not_le hnotle, mul_zero]
        · intro hnot
          exact (hnot hmem).elim
      rw [hδ]
      have hw : (0 : ℤ) < (oL.weylCard : ℤ) := Nat.cast_pos.mpr oL.weylCard_pos
      have hrem : m' oL - (m' oL / (oL.weylCard : ℤ)) * (oL.weylCard : ℤ) =
          m' oL % (oL.weylCard : ℤ) := by
        have := Int.emod_add_mul_ediv (m' oL) (oL.weylCard : ℤ)
        linarith
      rw [hrem]
      exact ⟨Int.emod_nonneg _ (ne_of_gt hw), Int.emod_lt_of_pos _ hw⟩

private theorem burnsideGhostCokernelMap_surjective (G : Type*) [Group G] [Finite G] :
    Function.Surjective (burnsideGhostCokernelMap G) := by
  intro q
  refine QuotientAddGroup.induction_on q fun m ↦ ?_
  rcases exists_burnsideGhost_emod_below m (Nat.card G + 1) with ⟨a, ha⟩
  let r : OrbitType G → ℤ := m - burnsideGhostHom G a
  have hr : ∀ o : OrbitType G, 0 ≤ r o ∧ r o < (o.weylCard : ℤ) :=
    fun o ↦ ha o (Nat.lt_succ_of_le (Nat.sub_le _ _))
  refine ⟨fun o ↦ ⟨(r o).toNat, by
    have h := hr o
    omega⟩, ?_⟩
  change QuotientAddGroup.mk (fun o ↦ ((r o).toNat : ℤ)) = QuotientAddGroup.mk m
  have hr_eq : (fun o ↦ ((r o).toNat : ℤ)) = r := by
    funext o
    exact Int.toNat_of_nonneg (hr o).1
  rw [hr_eq]
  apply QuotientAddGroup.eq.mpr
  refine ⟨a, ?_⟩
  change burnsideGhostHom G a = -r + m
  simp [r]

/-- Explicit bijection between `∀ o : OrbitType G, Fin o.weylCard` and the cokernel of the
Burnside ghost homomorphism. -/
noncomputable def burnsideGhostCokernelEquiv (G : Type*) [Group G] [Finite G] :
    (∀ o : OrbitType G, Fin o.weylCard) ≃
      ((OrbitType G → ℤ) ⧸ (burnsideGhostHom G).toAddMonoidHom.range) :=
  Equiv.ofBijective (burnsideGhostCokernelMap G)
    ⟨burnsideGhostCokernelMap_injective G, burnsideGhostCokernelMap_surjective G⟩

/-- Evaluating `burnsideGhostCokernelEquiv G` on a Weyl-residue tuple `f`. -/
@[grind =]
theorem burnsideGhostCokernelEquiv_apply {G : Type*} [Group G] [Finite G]
    (f : ∀ o : OrbitType G, Fin o.weylCard) :
    burnsideGhostCokernelEquiv G f = QuotientAddGroup.mk (fun o ↦ (f o : ℤ)) := by
  unfold burnsideGhostCokernelEquiv
  rfl

/-- The cokernel of the Burnside ghost homomorphism is finite for every finite group `G`. -/
theorem finite_burnsideGhostCokernel (G : Type*) [Group G] [Finite G] :
    Finite ((OrbitType G → ℤ) ⧸ (burnsideGhostHom G).toAddMonoidHom.range) :=
  Finite.of_equiv (∀ o : OrbitType G, Fin o.weylCard) (burnsideGhostCokernelEquiv G)

/-- The exact cardinality of the Burnside ghost cokernel equals the product of the Weyl group
cardinalities over all orbit types. -/
theorem natCard_burnsideGhostCokernel_eq_prod_weylCard (G : Type*) [Group G] [Finite G] :
    Nat.card ((OrbitType G → ℤ) ⧸ (burnsideGhostHom G).toAddMonoidHom.range) =
      ∏ o : OrbitType G, o.weylCard := by
  classical
  rw [← Nat.card_congr (burnsideGhostCokernelEquiv G)]
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  refine Finset.prod_congr rfl fun o _ ↦ ?_
  exact Fintype.card_fin o.weylCard

/-- The exact cardinality of the Burnside ghost cokernel equals `∏_{[H]} [N_G(H) : H]`. -/
theorem natCard_burnsideGhostCokernel_eq_prod_normalizer_index (G : Type*) [Group G] [Finite G] :
    Nat.card ((OrbitType G → ℤ) ⧸ (burnsideGhostHom G).toAddMonoidHom.range) =
      ∏ o : OrbitType G, o.out.relIndex (Subgroup.normalizer (o.out : Set G)) := by
  rw [natCard_burnsideGhostCokernel_eq_prod_weylCard]
  refine Finset.prod_congr rfl fun o _ ↦ ?_
  exact weylCard_out_eq_relIndex_normalizer o

/-! ### Concrete evaluations and internal checks on `ZMod 2` and `S_3` -/

private theorem orbitType_zmod2_eq_bot_or_top (o : OrbitType (Multiplicative (ZMod 2))) :
    o = ⊥ ∨ o = ⊤ := by
  refine OrbitType.ind (fun H ↦ ?_) o
  have hdvd : Nat.card H ∣ 2 := by
    have h := Subgroup.card_subgroup_dvd_card H
    simpa [Nat.card_eq_fintype_card] using h
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · left
    have hbot : H = ⊥ := by
      ext x
      rw [Subgroup.mem_bot]
      constructor
      · intro hxH
        have hsub : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h1).1
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hxH⟩ : H) 1)
      · rintro rfl
        exact H.one_mem
    rw [hbot, OrbitType.bot_def]
  · right
    have htop : H = ⊤ := by
      have hcard : Nat.card H = Nat.card (Multiplicative (ZMod 2)) := by
        simpa [Nat.card_eq_fintype_card] using h2
      exact Subgroup.eq_top_of_card_eq H (by simpa [Nat.card_eq_fintype_card] using hcard)
    rw [htop, OrbitType.top_def]

/-- For the cyclic group of order `2`, the Burnside ghost cokernel has exact cardinality `2`. -/
theorem natCard_burnsideGhostCokernel_zmod2 :
    Nat.card ((OrbitType (Multiplicative (ZMod 2)) → ℤ) ⧸
      (burnsideGhostHom (Multiplicative (ZMod 2))).toAddMonoidHom.range) = 2 := by
  classical
  rw [natCard_burnsideGhostCokernel_eq_prod_weylCard]
  have huniv :
      (Finset.univ : Finset (OrbitType (Multiplicative (ZMod 2)))) = {⊥, ⊤} := by
    ext o
    simp [orbitType_zmod2_eq_bot_or_top o]
  have hne : (⊥ : OrbitType (Multiplicative (ZMod 2))) ≠ ⊤ := bot_ne_top
  rw [huniv, Finset.prod_pair hne, OrbitType.weylCard_bot, OrbitType.weylCard_top]
  simp [Nat.card_eq_fintype_card]

private theorem burnsideGhost_zmod2_witness :
    burnsideBasis (⊥ : OrbitType (Multiplicative (ZMod 2))) * burnsideBasis ⊥ =
        (2 : ℤ) • burnsideBasis ⊥ ∧
      burnsideGhostHom (Multiplicative (ZMod 2)) (burnsideBasis ⊥) ⊥ = 2 ∧
      burnsideGhostHom (Multiplicative (ZMod 2)) (burnsideBasis ⊥) ⊤ = 0 ∧
      burnsideGhostRatAlgEquiv (Multiplicative (ZMod 2))
        ((1 / 2 : ℚ) ⊗ₜ[ℤ] burnsideBasis ⊥) ⊥ = 1 := by
  have hbot_card : (⊥ : OrbitType (Multiplicative (ZMod 2))).weylCard = 2 := by
    rw [OrbitType.weylCard_bot]
    simp [Nat.card_eq_fintype_card]
  have hmul :
      burnsideBasis (⊥ : OrbitType (Multiplicative (ZMod 2))) * burnsideBasis ⊥ =
        (2 : ℤ) • burnsideBasis ⊥ := by
    apply burnsideGhostHom_injective
    funext o
    rcases orbitType_zmod2_eq_bot_or_top o with rfl | rfl
    · rw [map_mul, map_zsmul, Pi.mul_apply, Pi.smul_apply, zsmul_eq_mul,
        burnsideGhostHom_basis_self, hbot_card]
      norm_num
    · have hnotle : ¬ (⊤ : OrbitType (Multiplicative (ZMod 2))) ≤ ⊥ :=
        not_le_of_gt bot_lt_top
      rw [map_mul, map_zsmul, Pi.mul_apply, Pi.smul_apply, zsmul_eq_mul,
        burnsideGhostHom_basis_eq_zero_of_not_le hnotle]
      simp
  refine ⟨hmul, ?_, ?_, ?_⟩
  · rw [burnsideGhostHom_basis_self, hbot_card]
    norm_num
  · exact burnsideGhostHom_basis_eq_zero_of_not_le (not_le_of_gt bot_lt_top)
  · rw [burnsideGhostRatAlgEquiv_tmul, burnsideGhostHom_basis_self, hbot_card]
    norm_num

private theorem burnsideGhost_perm_fin3_witness :
    burnsideBasis (⊥ : OrbitType (Equiv.Perm (Fin 3))) * burnsideBasis ⊥ =
        (6 : ℤ) • burnsideBasis ⊥ ∧
      burnsideGhostHom (Equiv.Perm (Fin 3)) (burnsideBasis ⊥) ⊥ = 6 ∧
      burnsideGhostHom (Equiv.Perm (Fin 3)) (burnsideBasis ⊥) ⊤ = 0 ∧
      burnsideGhostHom (Equiv.Perm (Fin 3)) (burnsideBasis ⊤) ⊥ = 1 ∧
      burnsideGhostRatAlgEquiv (Equiv.Perm (Fin 3))
        ((1 / 6 : ℚ) ⊗ₜ[ℤ] burnsideBasis ⊥) ⊥ = 1 := by
  have hbot_card : (⊥ : OrbitType (Equiv.Perm (Fin 3))).weylCard = 6 := by
    rw [OrbitType.weylCard_bot, Nat.card_eq_fintype_card]
    decide
  have hmul :
      burnsideBasis (⊥ : OrbitType (Equiv.Perm (Fin 3))) * burnsideBasis ⊥ =
        (6 : ℤ) • burnsideBasis ⊥ := by
    apply burnsideGhostHom_injective
    funext o
    by_cases ho : o = ⊥
    · subst ho
      rw [map_mul, map_zsmul, Pi.mul_apply, Pi.smul_apply, zsmul_eq_mul,
        burnsideGhostHom_basis_self, hbot_card]
      norm_num
    · have hnotle : ¬ o ≤ (⊥ : OrbitType (Equiv.Perm (Fin 3))) := by
        intro hle
        exact ho (le_bot_iff.mp hle)
      rw [map_mul, map_zsmul, Pi.mul_apply, Pi.smul_apply, zsmul_eq_mul,
        burnsideGhostHom_basis_eq_zero_of_not_le hnotle]
      simp
  refine ⟨hmul, ?_, ?_, ?_, ?_⟩
  · rw [burnsideGhostHom_basis_self, hbot_card]
    norm_num
  · exact burnsideGhostHom_basis_eq_zero_of_not_le (not_le_of_gt bot_lt_top)
  · rw [burnsideGhostHom_apply, burnsideBasis_def, _root_.BurnsideRing.mark_basis_top]
  · rw [burnsideGhostRatAlgEquiv_tmul, burnsideGhostHom_basis_self, hbot_card]
    norm_num

end PaperLib.RepresentationTheory.Action
