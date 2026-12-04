/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ChowGroup.HomotopyInvariance
public import PaperLib.AlgebraicGeometry.Variety.AffineProper

import all PaperLib.AlgebraicGeometry.ProjectiveSpace.Charts
import PaperLib.AlgebraicGeometry.Cohomology.ClosedProjIso
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

/-!
# Chow Groups of Affine Spaces and Cellular Schemes (Fulton Example 1.9.1)

Following Fulton (*Intersection Theory*, Example 1.9.1 and Theorem 3.3), this module computes the
integral and rational Chow groups of affine spaces over an arbitrary field `κ`, constructs the
coordinate hyperplane closed immersions and standard affine charts of `ℙⁿ_R`, and establishes
finite generation by closed-subscheme fundamental classes for cellular schemes under standard Lean
axioms:

1. **Chow groups of affine spaces**: homotopy invariance over `Spec κ` yields
   `CH_r(𝔸(I; Spec κ)) ≃ₗ[ℤ] ℤ` (sending `1` to `[𝔸(I; Spec κ)]`),
   `CH_r(𝔸(I; Spec κ))_ℚ ≃ₗ[ℚ] ℚ`, and vanishing `CH_m(𝔸(I; Spec κ)) = 0` for all `m ≠ r`,
   together with `Spec κ[X₀, …, X_{r-1}]` variants.
2. **Coordinate hyperplanes and standard affine cells in `ℙⁿ_R`**: transports `coordHyperplaneι`
   to `projectiveHyperplaneι R n i : projectiveSpace R n ⟶ projectiveSpace R (n + 1)` over
   `Spec R`, identifies its image with `(D₊(Zᵢ))ᶜ`, proves `D₊(Zⱼ) ≅ 𝔸ᵐ_R` over `Spec R`, and
   computes `ι_{n,i}^* [𝒪_{ℙ^{n+1}_R}(1)] = [𝒪_{ℙⁿ_R}(1)]` in `Pic(ℙⁿ_R)`.
3. **Cellular decompositions and Chow generation**: defines `IsCellularOver κ X`, proves invariance
   under `κ`-isomorphisms and binary coproducts, proves cellularity of affine spaces, projective
   spaces, and coordinate projective spaces, and proves that `CH_k(X)` is generated over `ℤ` by
   finitely many fundamental classes `[W_a]_X` of integral closed subschemes of dimension `k`
   (and is hence a finitely generated `ℤ`-module, with finite-dimensional `ℚ`-rationalization).

## Main definitions

- `PaperLib.AlgebraicGeometry.Chow.chowGroupAffineSpaceTopEquivInt`,
  `PaperLib.AlgebraicGeometry.Chow.rationalChowGroupAffineSpaceTopEquivRat`,
  `PaperLib.AlgebraicGeometry.Chow.chowGroupAffineSpaceFinTopEquivInt`,
  `PaperLib.AlgebraicGeometry.Chow.rationalChowGroupAffineSpaceFinTopEquivRat`,
  `PaperLib.AlgebraicGeometry.Chow.chowGroupMvPolynomialTopEquivInt`.
- `PaperLib.AlgebraicGeometry.projectiveHyperplaneι`,
  `PaperLib.AlgebraicGeometry.projectiveSpaceBasicOpenIsoAffineSpace`.
- `PaperLib.AlgebraicGeometry.Chow.IsCellularOver`.

## Main results

- `PaperLib.AlgebraicGeometry.Chow.chowGroupAffineSpaceTopEquivInt_symm_one`,
  `PaperLib.AlgebraicGeometry.Chow.subsingleton_chowGroup_affineSpace_of_ne`,
  `PaperLib.AlgebraicGeometry.Chow.subsingleton_rationalChowGroup_affineSpace_of_ne`,
  `PaperLib.AlgebraicGeometry.Chow.subsingleton_chowGroup_mvPolynomial_of_ne`.
- `PaperLib.AlgebraicGeometry.range_projectiveHyperplaneι_eq_compl_basicOpen`,
  `PaperLib.AlgebraicGeometry.isCompl_range_projectiveHyperplaneι_chartι`,
  `PaperLib.AlgebraicGeometry.projectiveHyperplaneι_pullback_twistingOne`.
- `PaperLib.AlgebraicGeometry.Chow`: `IsCellularOver.of_iso`, `IsCellularOver.coprod`,
  `IsCellularOver.affineSpace`, `IsCellularOver.projectiveSpace`,
  `IsCellularOver.coordProjectiveSpace`,
  `range_pushforwardLinear_eq_top_of_isCompl_affineSpace_ne`,
  `exists_closedSubschemeClass_span_eq_top_of_isCompl_affineSpace`,
  `finite_chowGroup_of_isCellularOver`, `finite_rationalChowGroup_of_isCellularOver`,
  `exists_finset_closedSubschemeClass_span_eq_top_of_isCellularOver`.

## References

- W. Fulton, *Intersection Theory*, 2nd ed., Springer, 1998, Example 1.9.1 and Theorem 3.3,
  `doi:10.1007/978-1-4612-1700-8`.
- D. Eisenbud and J. Harris, *3264 and All That: A Second Course in Algebraic Geometry*,
  Cambridge University Press, 2016, `doi:10.1017/cbo9781139062046`.
- R. Hartshorne, *Algebraic Geometry*, Springer, 1977, `doi:10.1007/978-1-4757-3849-0`.
- A. Białynicki-Birula, "Some Theorems on Actions of Algebraic Groups", *Ann. of Math.* 98 (1973),
  480–497, `doi:10.2307/1970915`.
- M. Rost, "Chow groups with coefficients", *Doc. Math.* 1 (1996), 319–393,
  `doi:10.4171/dm/16`.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Chow CategoryTheory Limits Order Topology TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open PaperLib.AlgebraicGeometry.HigherChow
open scoped TensorProduct Polynomial

universe u

/-! ### 1. Chow Groups of Affine Spaces -/

namespace PaperLib.AlgebraicGeometry.Chow

section AffineSpaceChow

private lemma topologicalKrullDim_spec_field (κ : Type u) [Field κ] :
    topologicalKrullDim (Spec (.of κ)) = (0 : ℕ) := by
  change topologicalKrullDim (PrimeSpectrum κ) = 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]

private lemma topologicalKrullDim_affineSpace_spec (κ : Type u) [Field κ]
    (n : Type u) [Finite n] {r : ℕ} (hn : Nat.card n = r) :
    topologicalKrullDim 𝔸(n; Spec (.of κ)) = r := by
  have : IsLocallyNoetherian (Spec (.of κ)) := inferInstance
  rw [AffineSpace.topologicalKrullDim_eq, topologicalKrullDim_spec_field κ, hn]
  simp

private lemma isIntegral_affineSpace_spec (κ : Type u) [Field κ] (n : Type u) :
    IsIntegral 𝔸(n; Spec (.of κ)) := by
  have : IsIntegral (Spec (.of (MvPolynomial n κ))) := inferInstance
  exact IsIntegral.of_isIso (AffineSpace.SpecIso n (.of κ)).symm.hom

private lemma isNoetherian_affineSpace_spec (κ : Type u) [Field κ] (n : Type u) [Finite n] :
    AlgebraicGeometry.IsNoetherian 𝔸(n; Spec (.of κ)) :=
  (AffineSpace.isNoetherian_iff_of_finite n (Spec (.of κ))).mpr inferInstance

private lemma genericPoint_map_of_isOpenImmersion {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (f : X ⟶ Y) [IsOpenImmersion f] :
    f (genericPoint X) = genericPoint Y := by
  refine TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax ?_
  rw [← Order.coheight_eq_zero, coheight_eq_of_isOpenImmersion f, Order.coheight_eq_zero]
  exact TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint

private lemma mem_pointsOfDimension_of_topologicalKrullDim_eq (κ : Type u) [Field κ]
    {X : Scheme.{u}} [IsIntegral X] [Scheme.Over X (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] {r : ℕ} (hr : topologicalKrullDim X = r)
    (x : X) (hx : coheight x = 0) : x ∈ pointsOfDimension X (r : ℤ) := by
  rw [TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (coheight_eq_zero.mp hx)]
  exact (mem_pointsOfDimension_iff_eq_genericPoint κ hr).mpr rfl

private lemma equivIntOfUnique_symm_one_spec (κ : Type u) [Field κ] :
    (ChowGroup.equivIntOfUnique (Spec (.of κ))).symm 1 =
      fundamentalClass (Spec (.of κ)) mem_pointsOfDimension_zero_of_unique := by
  apply (ChowGroup.equivIntOfUnique (Spec (.of κ))).injective
  rw [AddEquiv.apply_symm_apply, fundamentalClass_eq_primeCycle_of_isIntegral,
    ChowGroup.equivIntOfUnique_cycleClass]
  change 1 = (AlgebraicCycle.primeCycle (genericPoint (Spec (.of κ)))) default
  rw [Unique.eq_default (genericPoint (Spec (.of κ))), AlgebraicCycle.primeCycle_apply_self]

private lemma homotopyEquivAffineSpace_fundamentalClass (κ : Type u) [Field κ] (n : Type u)
    [Finite n] {r : ℕ} (hn : Nat.card n = r) (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X]
    [IsIntegral X] [IsIntegral 𝔸(n; X)]
    [Scheme.Over X (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
    {m : ℤ} (hX : ∀ x : X, Order.coheight x = 0 → x ∈ pointsOfDimension X m)
    (hA : ∀ a : 𝔸(n; X), Order.coheight a = 0 → a ∈ pointsOfDimension 𝔸(n; X) (m + r)) :
    homotopyEquivAffineSpace κ n hn X m (fundamentalClass X hX) = fundamentalClass 𝔸(n; X) hA := by
  have _ : PureRelativeDimension r (𝔸(n; X) ↘ X) := pureRelativeDimension_affineSpace n hn X
  have _ : LocallyOfFiniteType (𝔸(n; X) ↘ Spec (.of κ)) :=
    locallyOfFiniteType_affineSpace_toBase κ n hn X
  rw [homotopyEquivAffineSpace_apply κ n hn X m]
  exact flatPullback_fundamentalClass_of_isIntegral κ r (𝔸(n; X) ↘ X) hX hA

/-- **Top-dimension Chow group of an affine space:** `CH_r(𝔸(n; Spec κ)) ≃ₗ[ℤ] ℤ` when
`Nat.card n = r`. -/
noncomputable def chowGroupAffineSpaceTopEquivInt (κ : Type u) [Field κ] (n : Type u)
    [Finite n] {r : ℕ} (hn : Nat.card n = r) :
    ChowGroup 𝔸(n; Spec (.of κ)) r ≃ₗ[ℤ] ℤ :=
  ((chowGroupCongr (by omega : (0 : ℤ) + r = r)).symm.trans
    (homotopyEquivAffineSpace κ n hn (Spec (.of κ)) 0).symm).trans
    (ChowGroup.equivIntOfUnique (Spec (.of κ))).toIntLinearEquiv

/-- Definitional unfolding of `chowGroupAffineSpaceTopEquivInt`. -/
theorem chowGroupAffineSpaceTopEquivInt_def (κ : Type u) [Field κ] (n : Type u)
    [Finite n] {r : ℕ} (hn : Nat.card n = r) :
    chowGroupAffineSpaceTopEquivInt κ n hn =
      ((chowGroupCongr (by omega : (0 : ℤ) + r = r)).symm.trans
        (homotopyEquivAffineSpace κ n hn (Spec (.of κ)) 0).symm).trans
        (ChowGroup.equivIntOfUnique (Spec (.of κ))).toIntLinearEquiv := by
  rfl

/-- `(chowGroupAffineSpaceTopEquivInt κ n hn).symm 1` equals the fundamental class
`[𝔸(n; Spec κ)]`. -/
@[simp, grind =]
theorem chowGroupAffineSpaceTopEquivInt_symm_one (κ : Type u) [Field κ] (n : Type u)
    [Finite n] {r : ℕ} (hn : Nat.card n = r)
    (hdim : ∀ x : 𝔸(n; Spec (.of κ)), Order.coheight x = 0 →
      x ∈ pointsOfDimension 𝔸(n; Spec (.of κ)) (r : ℤ)) :
    (chowGroupAffineSpaceTopEquivInt κ n hn).symm 1 =
      fundamentalClass 𝔸(n; Spec (.of κ)) hdim := by
  have _ : IsIntegral 𝔸(n; Spec (.of κ)) := isIntegral_affineSpace_spec κ n
  have _ : AlgebraicGeometry.IsNoetherian 𝔸(n; Spec (.of κ)) := isNoetherian_affineSpace_spec κ n
  apply (chowGroupAffineSpaceTopEquivInt κ n hn).injective
  rw [LinearEquiv.apply_symm_apply]
  symm
  change (ChowGroup.equivIntOfUnique (Spec (.of κ)))
      ((homotopyEquivAffineSpace κ n hn (Spec (.of κ)) 0).symm
        ((chowGroupCongr (by omega : (0 : ℤ) + r = r)).symm
          (fundamentalClass 𝔸(n; Spec (.of κ)) hdim))) = 1
  have hdim' : ∀ x : 𝔸(n; Spec (.of κ)), Order.coheight x = 0 →
      x ∈ pointsOfDimension 𝔸(n; Spec (.of κ)) ((0 : ℤ) + r) := by
    simpa only [zero_add] using hdim
  have hfund := homotopyEquivAffineSpace_fundamentalClass κ n hn (Spec (.of κ))
    mem_pointsOfDimension_zero_of_unique hdim'
  have hcongr : (chowGroupCongr (by omega : (0 : ℤ) + r = r)).symm
      (fundamentalClass 𝔸(n; Spec (.of κ)) hdim) =
      homotopyEquivAffineSpace κ n hn (Spec (.of κ)) 0
        (fundamentalClass (Spec (.of κ)) mem_pointsOfDimension_zero_of_unique) := by
    rw [hfund, fundamentalClass_eq_primeCycle_of_isIntegral,
      fundamentalClass_eq_primeCycle_of_isIntegral, chowGroupCongr_symm, chowGroupCongr_cycleClass]
    congr 1; apply Subtype.ext; rw [coe_cyclesOfDimensionCongr]
  rw [hcongr, LinearEquiv.symm_apply_apply, ← equivIntOfUnique_symm_one_spec κ,
    AddEquiv.apply_symm_apply]

/-- **Rational top-dimension Chow group of an affine space:** `CH_r(𝔸(n; Spec κ))_ℚ ≃ₗ[ℚ] ℚ`. -/
noncomputable def rationalChowGroupAffineSpaceTopEquivRat (κ : Type u) [Field κ] (n : Type u)
    [Finite n] {r : ℕ} (hn : Nat.card n = r) :
    rationalChowGroup 𝔸(n; Spec (.of κ)) r ≃ₗ[ℚ] ℚ :=
  let _ : AlgebraicGeometry.IsNoetherian 𝔸(n; Spec (.of κ)) :=
    (AffineSpace.isNoetherian_iff_of_finite n (Spec (.of κ))).mpr inferInstance
  (LinearEquiv.baseChange ℤ ℚ _ _ (chowGroupAffineSpaceTopEquivInt κ n hn)).trans
    (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ)

/-- Definitional unfolding of `rationalChowGroupAffineSpaceTopEquivRat`. -/
theorem rationalChowGroupAffineSpaceTopEquivRat_def (κ : Type u) [Field κ] (n : Type u)
    [Finite n] {r : ℕ} (hn : Nat.card n = r) :
    rationalChowGroupAffineSpaceTopEquivRat κ n hn =
      (let _ : AlgebraicGeometry.IsNoetherian 𝔸(n; Spec (.of κ)) :=
         (AffineSpace.isNoetherian_iff_of_finite n (Spec (.of κ))).mpr inferInstance
       (LinearEquiv.baseChange ℤ ℚ _ _ (chowGroupAffineSpaceTopEquivInt κ n hn)).trans
         (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ)) := by
  rfl

/-- Evaluation of `rationalChowGroupAffineSpaceTopEquivRat` on pure tensors `q ⊗ₜ[ℤ] α`. -/
@[simp, grind =]
theorem rationalChowGroupAffineSpaceTopEquivRat_tmul (κ : Type u) [Field κ] (n : Type u)
    [Finite n] {r : ℕ} (hn : Nat.card n = r) (q : ℚ)
    (α : ChowGroup 𝔸(n; Spec (.of κ)) r) :
    rationalChowGroupAffineSpaceTopEquivRat κ n hn (q ⊗ₜ[ℤ] α) =
      q * (chowGroupAffineSpaceTopEquivInt κ n hn α : ℚ) := by
  let _ := isNoetherian_affineSpace_spec κ n
  change (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ)
    ((LinearEquiv.baseChange ℤ ℚ _ _ (chowGroupAffineSpaceTopEquivInt κ n hn))
      (q ⊗ₜ[ℤ] α)) = _
  rw [LinearEquiv.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul, zsmul_eq_mul,
    mul_comm]

/-- `(rationalChowGroupAffineSpaceTopEquivRat κ n hn).symm 1` equals `1 ⊗ₜ [𝔸(n; Spec κ)]`. -/
@[simp, grind =]
theorem rationalChowGroupAffineSpaceTopEquivRat_symm_one (κ : Type u) [Field κ] (n : Type u)
    [Finite n] {r : ℕ} (hn : Nat.card n = r)
    (hdim : ∀ x : 𝔸(n; Spec (.of κ)), Order.coheight x = 0 →
      x ∈ pointsOfDimension 𝔸(n; Spec (.of κ)) (r : ℤ)) :
    (rationalChowGroupAffineSpaceTopEquivRat κ n hn).symm 1 =
      (1 : ℚ) ⊗ₜ[ℤ] fundamentalClass 𝔸(n; Spec (.of κ)) hdim := by
  let _ := isNoetherian_affineSpace_spec κ n
  apply (rationalChowGroupAffineSpaceTopEquivRat κ n hn).injective
  rw [LinearEquiv.apply_symm_apply, rationalChowGroupAffineSpaceTopEquivRat_tmul,
    ← chowGroupAffineSpaceTopEquivInt_symm_one κ n hn hdim, LinearEquiv.apply_symm_apply]
  simp

/-- **Top-dimension Chow group of `𝔸^r_κ`:** `CH_r(𝔸(ULift.{u} (Fin r); Spec κ)) ≃ₗ[ℤ] ℤ`. -/
noncomputable def chowGroupAffineSpaceFinTopEquivInt (κ : Type u) [Field κ] (r : ℕ) :
    ChowGroup 𝔸(ULift.{u} (Fin r); Spec (.of κ)) r ≃ₗ[ℤ] ℤ :=
  chowGroupAffineSpaceTopEquivInt κ (ULift.{u} (Fin r))
    ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin r))

/-- Definitional unfolding of `chowGroupAffineSpaceFinTopEquivInt`. -/
theorem chowGroupAffineSpaceFinTopEquivInt_def (κ : Type u) [Field κ] (r : ℕ) :
    chowGroupAffineSpaceFinTopEquivInt κ r =
      chowGroupAffineSpaceTopEquivInt κ (ULift.{u} (Fin r))
        ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin r)) := by
  rfl

/-- `(chowGroupAffineSpaceFinTopEquivInt κ r).symm 1` equals `[𝔸(ULift.{u} (Fin r); Spec κ)]`. -/
@[simp, grind =]
theorem chowGroupAffineSpaceFinTopEquivInt_symm_one (κ : Type u) [Field κ] (r : ℕ)
    (hdim : ∀ x : 𝔸(ULift.{u} (Fin r); Spec (.of κ)), Order.coheight x = 0 →
      x ∈ pointsOfDimension 𝔸(ULift.{u} (Fin r); Spec (.of κ)) (r : ℤ)) :
    (chowGroupAffineSpaceFinTopEquivInt κ r).symm 1 =
      fundamentalClass 𝔸(ULift.{u} (Fin r); Spec (.of κ)) hdim :=
  chowGroupAffineSpaceTopEquivInt_symm_one κ (ULift.{u} (Fin r))
    ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin r)) hdim

/-- **Rational top-dimension Chow group of `𝔸^r_κ`:**
`CH_r(𝔸(ULift.{u} (Fin r); Spec κ))_ℚ ≃ₗ[ℚ] ℚ`. -/
noncomputable def rationalChowGroupAffineSpaceFinTopEquivRat (κ : Type u) [Field κ] (r : ℕ) :
    rationalChowGroup 𝔸(ULift.{u} (Fin r); Spec (.of κ)) r ≃ₗ[ℚ] ℚ :=
  rationalChowGroupAffineSpaceTopEquivRat κ (ULift.{u} (Fin r))
    ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin r))

/-- Definitional unfolding of `rationalChowGroupAffineSpaceFinTopEquivRat`. -/
theorem rationalChowGroupAffineSpaceFinTopEquivRat_def (κ : Type u) [Field κ] (r : ℕ) :
    rationalChowGroupAffineSpaceFinTopEquivRat κ r =
      rationalChowGroupAffineSpaceTopEquivRat κ (ULift.{u} (Fin r))
        ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin r)) := by
  rfl

/-- `(rationalChowGroupAffineSpaceFinTopEquivRat κ r).symm 1` equals
`1 ⊗ₜ [𝔸(ULift.{u} (Fin r); Spec κ)]`. -/
@[simp, grind =]
theorem rationalChowGroupAffineSpaceFinTopEquivRat_symm_one (κ : Type u) [Field κ] (r : ℕ)
    (hdim : ∀ x : 𝔸(ULift.{u} (Fin r); Spec (.of κ)), Order.coheight x = 0 →
      x ∈ pointsOfDimension 𝔸(ULift.{u} (Fin r); Spec (.of κ)) (r : ℤ)) :
    (rationalChowGroupAffineSpaceFinTopEquivRat κ r).symm 1 =
      (1 : ℚ) ⊗ₜ[ℤ] fundamentalClass 𝔸(ULift.{u} (Fin r); Spec (.of κ)) hdim :=
  rationalChowGroupAffineSpaceTopEquivRat_symm_one κ (ULift.{u} (Fin r))
    ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin r)) hdim

private theorem subsingleton_chowGroup_spec_field_of_ne (κ : Type u) [Field κ] {k : ℤ}
    (hk : k ≠ 0) : Subsingleton (ChowGroup (Spec (.of κ)) k) := by
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · exact ChowGroup.subsingleton_of_neg (Spec (.of κ)) hlt
  · have hdim : topologicalKrullDim (Spec (.of κ)) < k.toNat := by
      rw [topologicalKrullDim_spec_field κ]
      exact WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr (by omega))
    have hsub : Subsingleton (ChowGroup (Spec (.of κ)) (k.toNat : ℤ)) :=
      ChowGroup.subsingleton_of_topologicalKrullDim_lt hdim
    have heq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hgt.le
    exact heq ▸ hsub

/-- For `m ≠ Nat.card n`, `CH_m(𝔸(n; Spec κ))` vanishes (`Subsingleton`). -/
theorem subsingleton_chowGroup_affineSpace_of_ne (κ : Type u) [Field κ] (n : Type u)
    [Finite n] {r : ℕ} (hn : Nat.card n = r) {m : ℤ} (hm : m ≠ r) :
    Subsingleton (ChowGroup 𝔸(n; Spec (.of κ)) m) := by
  have _ := isNoetherian_affineSpace_spec κ n
  let e : ChowGroup (Spec (.of κ)) (m - r) ≃ₗ[ℤ] ChowGroup 𝔸(n; Spec (.of κ)) m :=
    (homotopyEquivAffineSpace κ n hn (Spec (.of κ)) (m - r)).trans
      (chowGroupCongr (by omega : m - r + r = m))
  have _ : Subsingleton (ChowGroup (Spec (.of κ)) (m - r)) :=
    subsingleton_chowGroup_spec_field_of_ne κ (sub_ne_zero.mpr hm)
  exact e.symm.injective.subsingleton

/-- For `m ≠ Nat.card n`, `CH_m(𝔸(n; Spec κ))_ℚ` vanishes (`Subsingleton`). -/
theorem subsingleton_rationalChowGroup_affineSpace_of_ne (κ : Type u) [Field κ] (n : Type u)
    [Finite n] {r : ℕ} (hn : Nat.card n = r) {m : ℤ} (hm : m ≠ r) :
    Subsingleton (rationalChowGroup 𝔸(n; Spec (.of κ)) m) :=
  have _ := isNoetherian_affineSpace_spec κ n
  have _ := subsingleton_chowGroup_affineSpace_of_ne κ n hn hm
  rationalChowGroup_subsingleton_of_subsingleton 𝔸(n; Spec (.of κ))

/-- **Top-dimension Chow group of polynomial affine space:**
`CH_r(Spec κ[X₀, …, X_{r-1}]) ≃ₗ[ℤ] ℤ`. -/
noncomputable def chowGroupMvPolynomialTopEquivInt (κ : Type u) [Field κ] (r : ℕ) :
    ChowGroup (Spec (.of (MvPolynomial (Fin r) κ))) r ≃ₗ[ℤ] ℤ :=
  (equivOfIsoLinear (Spec.mvPolynomialIsoAffineSpace κ r) r).trans
    (chowGroupAffineSpaceFinTopEquivInt κ r)

/-- Definitional unfolding of `chowGroupMvPolynomialTopEquivInt`. -/
theorem chowGroupMvPolynomialTopEquivInt_def (κ : Type u) [Field κ] (r : ℕ) :
    chowGroupMvPolynomialTopEquivInt κ r =
      (equivOfIsoLinear (Spec.mvPolynomialIsoAffineSpace κ r) r).trans
        (chowGroupAffineSpaceFinTopEquivInt κ r) := by
  rfl

/-- `(chowGroupMvPolynomialTopEquivInt κ r).symm 1` equals `[Spec κ[X₀, …, X_{r-1}]]`. -/
@[simp, grind =]
theorem chowGroupMvPolynomialTopEquivInt_symm_one (κ : Type u) [Field κ] (r : ℕ)
    (hdim : ∀ x : Spec (.of (MvPolynomial (Fin r) κ)), Order.coheight x = 0 →
      x ∈ pointsOfDimension (Spec (.of (MvPolynomial (Fin r) κ))) (r : ℤ)) :
    (chowGroupMvPolynomialTopEquivInt κ r).symm 1 =
      fundamentalClass (Spec (.of (MvPolynomial (Fin r) κ))) hdim := by
  have _ : AlgebraicGeometry.IsNoetherian 𝔸(ULift.{u} (Fin r); Spec (.of κ)) :=
    isNoetherian_affineSpace_spec κ (ULift.{u} (Fin r))
  have _ : IsIntegral 𝔸(ULift.{u} (Fin r); Spec (.of κ)) :=
    isIntegral_affineSpace_spec κ (ULift.{u} (Fin r))
  have hdimA : ∀ x : 𝔸(ULift.{u} (Fin r); Spec (.of κ)), Order.coheight x = 0 →
      x ∈ pointsOfDimension 𝔸(ULift.{u} (Fin r); Spec (.of κ)) (r : ℤ) :=
    mem_pointsOfDimension_of_topologicalKrullDim_eq κ
      (topologicalKrullDim_affineSpace_spec κ (ULift.{u} (Fin r))
        ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin r)))
  rw [chowGroupMvPolynomialTopEquivInt_def, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    chowGroupAffineSpaceFinTopEquivInt_symm_one κ r hdimA, equivOfIsoLinear_symm_apply,
    fundamentalClass_eq_primeCycle_of_isIntegral _ hdimA,
    fundamentalClass_eq_primeCycle_of_isIntegral _ hdim, ChowGroup.pushforward_cycleClass]
  congr 1; apply Subtype.ext
  rw [coe_cyclesPushforward, AlgebraicCycle.map_height_primeCycle_of_isClosedImmersion,
    genericPoint_map_of_isOpenImmersion (Spec.mvPolynomialIsoAffineSpace κ r).inv]

/-- For `m ≠ r`, `CH_m(Spec κ[X₀, …, X_{r-1}])` vanishes (`Subsingleton`). -/
theorem subsingleton_chowGroup_mvPolynomial_of_ne (κ : Type u) [Field κ] (r : ℕ) {m : ℤ}
    (hm : m ≠ r) :
    Subsingleton (ChowGroup (Spec (.of (MvPolynomial (Fin r) κ))) m) := by
  have _ : Subsingleton (ChowGroup 𝔸(ULift.{u} (Fin r); Spec (.of κ)) m) :=
    subsingleton_chowGroup_affineSpace_of_ne κ (ULift.{u} (Fin r))
      ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin r)) hm
  exact (equivOfIsoLinear (Spec.mvPolynomialIsoAffineSpace κ r) m).injective.subsingleton

end AffineSpaceChow

end PaperLib.AlgebraicGeometry.Chow

/-! ### 2. Coordinate Hyperplanes and Standard Affine Cells in `projectiveSpace R n` -/

namespace PaperLib.AlgebraicGeometry

section ProjectiveHyperplane

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R]

/-- The `i`-th coordinate hyperplane closed immersion
`ι_{n, i} : projectiveSpace R n ⟶ projectiveSpace R (n + 1)` over `Spec R`, obtained by
transporting `coordHyperplaneι R n i` across `coordProjectiveSpaceFinIsoProjectiveSpace`. -/
@[expose] noncomputable def projectiveHyperplaneι (n : ℕ) (i : Fin (n + 2)) :
    projectiveSpace R n ⟶ projectiveSpace R (n + 1) :=
  (coordProjectiveSpaceFinIsoProjectiveSpace R n).inv ≫
    coordHyperplaneι R n i ≫
    (coordProjectiveSpaceFinIsoProjectiveSpace R (n + 1)).hom

/-- Definitional unfolding of `projectiveHyperplaneι`. -/
theorem projectiveHyperplaneι_def (n : ℕ) (i : Fin (n + 2)) :
    projectiveHyperplaneι R n i =
      (coordProjectiveSpaceFinIsoProjectiveSpace R n).inv ≫
        coordHyperplaneι R n i ≫
        (coordProjectiveSpaceFinIsoProjectiveSpace R (n + 1)).hom := rfl

/-- Every coordinate hyperplane immersion `projectiveHyperplaneι R n i` is a closed immersion. -/
instance instIsClosedImmersionProjectiveHyperplaneι (n : ℕ) (i : Fin (n + 2)) :
    IsClosedImmersion (projectiveHyperplaneι R n i) := by
  rw [projectiveHyperplaneι_def]
  infer_instance

/-- Every coordinate hyperplane immersion `projectiveHyperplaneι R n i` is over `Spec R`. -/
instance instIsOverProjectiveHyperplaneι (n : ℕ) (i : Fin (n + 2)) :
    Scheme.Hom.IsOver (projectiveHyperplaneι R n i) (Spec (.of R)) := by
  rw [projectiveHyperplaneι_def]
  infer_instance

private lemma coordFinIso_hom_preimage_basicOpen (m : ℕ) (j : Fin (m + 1)) :
    (coordProjectiveSpaceFinIsoProjectiveSpace R m).hom ⁻¹ᵁ projectiveSpaceBasicOpen R m j =
      coordBasicOpen R (Fin (m + 1)) j := by
  let f := quotBotToMvGradedHom R m
  let hf := HomogeneousIdeal.irrelevant_le_map_of_surjective f
    (Function.RightInverse.surjective
      (AlgEquiv.quotientBot R (MvPolynomial (Fin (m + 1)) R)).apply_symm_apply)
  have he : (coordProjectiveSpaceFinIsoProjectiveSpace R m).hom =
      (Proj.map f hf : coordProjectiveSpace R (Fin (m + 1)) ⟶ projectiveSpace R m) :=
    Proj.mapIso_hom f (mvToQuotBotGradedHom R m) _ _
  rw [he, projectiveSpaceBasicOpen_def, coordBasicOpen_def]
  exact Proj.map_preimage_basicOpen f hf _

private lemma coordFinIso_inv_preimage_coordBasicOpen (m : ℕ) (j : Fin (m + 1)) :
    (coordProjectiveSpaceFinIsoProjectiveSpace R m).inv ⁻¹ᵁ coordBasicOpen R (Fin (m + 1)) j =
      projectiveSpaceBasicOpen R m j := by
  rw [← coordFinIso_hom_preimage_basicOpen R m j, ← Scheme.Hom.comp_preimage, Iso.inv_hom_id,
    Scheme.Hom.id_preimage]

/-- Set-theoretically, the image of `projectiveHyperplaneι R n i` is the complement of the
`i`-th standard affine chart `projectiveSpaceBasicOpen R (n + 1) i`. -/
theorem range_projectiveHyperplaneι_eq_compl_basicOpen (n : ℕ) (i : Fin (n + 2)) :
    Set.range (projectiveHyperplaneι R n i) =
      (projectiveSpaceBasicOpen R (n + 1) i : Set (projectiveSpace R (n + 1)))ᶜ := by
  let e₀ := coordProjectiveSpaceFinIsoProjectiveSpace R n
  let e₁ := coordProjectiveSpaceFinIsoProjectiveSpace R (n + 1)
  have heq : Set.range (projectiveHyperplaneι R n i) =
      e₁.hom '' Set.range (coordHyperplaneι R n i) := by
    rw [projectiveHyperplaneι_def]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨coordHyperplaneι R n i (e₀.inv y), ⟨e₀.inv y, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨z, rfl⟩, rfl⟩
      refine ⟨e₀.hom z, ?_⟩
      change e₁.hom (coordHyperplaneι R n i ((e₀.hom ≫ e₀.inv) z)) = _
      rw [e₀.hom_inv_id]; rfl
  rw [heq, range_coordHyperplaneι_eq_compl_coordBasicOpen]
  ext x
  have hmem : e₁.inv x ∈ (coordBasicOpen R (Fin (n + 2)) i :
      Set (coordProjectiveSpace R (Fin (n + 2)))) ↔
      x ∈ (projectiveSpaceBasicOpen R (n + 1) i : Set (projectiveSpace R (n + 1))) := by
    change e₁.inv x ∈ coordBasicOpen R (Fin (n + 2)) i ↔
      x ∈ projectiveSpaceBasicOpen R (n + 1) i
    rw [← Scheme.Hom.mem_preimage, coordFinIso_inv_preimage_coordBasicOpen]
  constructor
  · rintro ⟨w, hw, rfl⟩ hx
    apply hw
    have hw_eq : e₁.inv (e₁.hom w) = w := by
      change (e₁.hom ≫ e₁.inv) w = w; rw [e₁.hom_inv_id]; rfl
    rwa [← hw_eq, hmem]
  · intro hx
    refine ⟨e₁.inv x, fun h ↦ hx (hmem.mp h), ?_⟩
    change (e₁.inv ≫ e₁.hom) x = x; rw [e₁.inv_hom_id]; rfl

/-- `projectiveHyperplaneι R n i` and `projectiveSpaceChartι R (n + 1) i` form a complementary
closed–open pair in `projectiveSpace R (n + 1)`. -/
theorem isCompl_range_projectiveHyperplaneι_chartι (n : ℕ) (i : Fin (n + 2)) :
    IsCompl (Set.range (projectiveHyperplaneι R n i))
      (Set.range (projectiveSpaceChartι R (n + 1) i)) := by
  rw [range_projectiveHyperplaneι_eq_compl_basicOpen]
  have hchart : Set.range (projectiveSpaceChartι R (n + 1) i) =
      (projectiveSpaceBasicOpen R (n + 1) i : Set (projectiveSpace R (n + 1))) := by
    change ((projectiveSpaceChartι R (n + 1) i).opensRange :
      Set (projectiveSpace R (n + 1))) = _
    rw [opensRange_projectiveSpaceChartι]
  rw [hchart]
  exact isCompl_compl.symm

/-- Canonical `Spec R`-isomorphism identifying the `j`-th standard affine open `D₊(Zⱼ)` of
`projectiveSpace R m` with `𝔸(ULift.{u} (Fin m); Spec (.of R))`. -/
noncomputable def projectiveSpaceBasicOpenIsoAffineSpace (m : ℕ) (j : Fin (m + 1)) :
    (projectiveSpaceBasicOpen R m j : Scheme.{u}) ≅ 𝔸(ULift.{u} (Fin m); Spec (.of R)) :=
  (projectiveSpaceChartIsoSpec R m j) ≪≫
    Scheme.Spec.mapIso
      (MvPolynomial.renameEquiv R (Equiv.ulift (α := Fin m))).toRingEquiv.toCommRingCatIso.op ≪≫
    (AffineSpace.SpecIso (ULift.{u} (Fin m)) (.of R)).symm

/-- Definitional unfolding of `projectiveSpaceBasicOpenIsoAffineSpace`. -/
theorem projectiveSpaceBasicOpenIsoAffineSpace_def (m : ℕ) (j : Fin (m + 1)) :
    projectiveSpaceBasicOpenIsoAffineSpace R m j =
      (projectiveSpaceChartIsoSpec R m j) ≪≫
        Scheme.Spec.mapIso
          (MvPolynomial.renameEquiv R (Equiv.ulift (α := Fin m))).toRingEquiv.toCommRingCatIso.op
          ≪≫
        (AffineSpace.SpecIso (ULift.{u} (Fin m)) (.of R)).symm := by
  rfl

/-- The forward morphism of `projectiveSpaceBasicOpenIsoAffineSpace` is over `Spec R`. -/
instance instIsOverProjectiveSpaceBasicOpenIsoAffineSpaceHom (m : ℕ) (j : Fin (m + 1)) :
    Scheme.Hom.IsOver (projectiveSpaceBasicOpenIsoAffineSpace R m j).hom (Spec (.of R)) where
  comp_over := by
    simp only [projectiveSpaceBasicOpenIsoAffineSpace, Iso.trans_hom, Functor.mapIso_hom,
      Iso.op_hom, Scheme.Spec_map, Quiver.Hom.unop_op, Iso.symm_hom, Category.assoc,
      AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom MvPolynomial.C ≫
        (MvPolynomial.renameEquiv R (Equiv.ulift (α := Fin m))).toRingEquiv.toCommRingCatIso.hom =
        CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin m) R)) := by
      rw [RingEquiv.toCommRingCatIso_hom, ← CommRingCat.ofHom_comp]
      congr 1; apply RingHom.ext; intro r
      simp [MvPolynomial.algebraMap_eq]
    rw [hcomp, ← specOverSpec_over]
    exact comp_over (projectiveSpaceChartIsoSpec R m j).hom (Spec (.of R))

/-- The inverse morphism of `projectiveSpaceBasicOpenIsoAffineSpace` is over `Spec R`. -/
instance instIsOverProjectiveSpaceBasicOpenIsoAffineSpaceInv (m : ℕ) (j : Fin (m + 1)) :
    Scheme.Hom.IsOver (projectiveSpaceBasicOpenIsoAffineSpace R m j).inv (Spec (.of R)) where
  comp_over := by
    rw [Iso.inv_comp_eq,
      ← comp_over (projectiveSpaceBasicOpenIsoAffineSpace R m j).hom (Spec (.of R))]

private lemma iSup_coordBasicOpen_ulift (m : ℕ) :
    ⨆ i : ULift.{u} (Fin (m + 1)),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)
        (MvPolynomial.X i.down) = ⊤ := by
  have htop : ⨆ i : Fin (m + 1),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)
        (MvPolynomial.X i) = ⊤ := iSup_coordBasicOpen R (Fin (m + 1))
  rw [← htop]
  exact le_antisymm
    (iSup_le fun i ↦ le_iSup (fun j : Fin (m + 1) ↦
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)
        (MvPolynomial.X j)) i.down)
    (iSup_le fun i ↦ le_iSup (fun j : ULift.{u} (Fin (m + 1)) ↦
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R)
        (MvPolynomial.X j.down)) ⟨i⟩)

private noncomputable def coordProjTwistingOne (m : ℕ) :
    InvertibleSheaf (coordProjectiveSpace R (Fin (m + 1))) :=
  ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) 1,
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top
      (fun j : ULift.{u} (Fin (m + 1)) ↦ (MvPolynomial.X j.down : MvPolynomial (Fin (m + 1)) R))
      (fun j ↦ X_mem_homogeneousSubmodule_one R (Fin (m + 1)) j.down)
      (iSup_coordBasicOpen_ulift R m) 1⟩

private lemma pullback_projectiveSpaceTwistingOne_coordFinIso_hom (m : ℕ) :
    TauCeti.AlgebraicGeometry.LineBundleClass.pullback
        (coordProjectiveSpaceFinIsoProjectiveSpace R m).hom
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk (projectiveSpaceTwistingOne R m)) =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk (coordProjTwistingOne R m) := by
  let I := (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R))
  let f := quotBotToMvGradedHom R m
  let hf := HomogeneousIdeal.irrelevant_le_map_of_surjective f
    (Function.RightInverse.surjective
      (AlgEquiv.quotientBot R (MvPolynomial (Fin (m + 1)) R)).apply_symm_apply)
  let L : InvertibleSheaf (projectiveSpace R m) := projQuotientTwisting I 1
  let fMap : coordProjectiveSpace R (Fin (m + 1)) ⟶ projectiveSpace R m := Proj.map f hf
  have he : (coordProjectiveSpaceFinIsoProjectiveSpace R m).hom = fMap :=
    Proj.mapIso_hom f (mvToQuotBotGradedHom R m) _ _
  rw [lineBundleClass_projectiveSpaceTwistingOne_eq_projQuotientTwisting]
  change TauCeti.AlgebraicGeometry.LineBundleClass.pullback
      (coordProjectiveSpaceFinIsoProjectiveSpace R m).hom
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) =
    TauCeti.AlgebraicGeometry.LineBundleClass.mk (coordProjTwistingOne R m)
  rw [he, TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
    TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff]
  refine ⟨eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj fMap L) ≪≫ ?_⟩
  exact Proj.pullbackTwistingSheafIso f hf
    (fun j : Fin (m + 1) ↦ Ideal.Quotient.mk I.toIdeal (MvPolynomial.X j))
    I.mk_X_mem_quotientGrading I.iSup_basicOpen_eq_top 1

/-- In `Pic(ℙⁿ_R)`, pulling back `[𝒪_{ℙ^{n+1}_R}(1)]` along `projectiveHyperplaneι R n i` recovers
`[𝒪_{ℙⁿ_R}(1)]`. -/
theorem projectiveHyperplaneι_pullback_twistingOne (n : ℕ) (i : Fin (n + 2)) :
    TauCeti.AlgebraicGeometry.LineBundleClass.pullback (projectiveHyperplaneι R n i)
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk (projectiveSpaceTwistingOne R (n + 1))) =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk (projectiveSpaceTwistingOne R n) := by
  let e₀ := coordProjectiveSpaceFinIsoProjectiveSpace R n
  have hmid :
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback (coordHyperplaneι R n i)
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk (coordProjTwistingOne R (n + 1))) =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk (coordProjTwistingOne R n) := by
    rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
      TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff]
    refine ⟨eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj _ _) ≪≫ ?_⟩
    exact coordHyperplanePullbackTwistingSheafIso R n i 1
  have h0 :
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback e₀.inv
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk (coordProjTwistingOne R n)) =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk (projectiveSpaceTwistingOne R n) := by
    rw [← pullback_projectiveSpaceTwistingOne_coordFinIso_hom R n,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp, e₀.inv_hom_id,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_id]
  rw [projectiveHyperplaneι_def,
    ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp,
    ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp,
    pullback_projectiveSpaceTwistingOne_coordFinIso_hom R (n + 1), hmid, h0]

end ProjectiveHyperplane

end PaperLib.AlgebraicGeometry

/-! ### 3. Cellular Schemes and Chow Generation (Fulton Example 1.9.1) -/

namespace PaperLib.AlgebraicGeometry.Chow

section CellularSchemes

private lemma range_scheme_id (X : Scheme.{u}) : Set.range (𝟙 X : X ⟶ X) = Set.univ := by
  ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩

/-- A `κ`-scheme `X` is **cellular over `κ`** if it belongs to the smallest class of
`κ`-schemes containing all empty `κ`-schemes and closed under attaching a complementary affine
open cell `U ≅ 𝔸(ULift.{u} (Fin r); Spec (.of κ))` over `Spec κ`. -/
inductive IsCellularOver (κ : Type u) [Field κ] :
    ∀ (X : Scheme.{u}) [Scheme.Over X (Spec (.of κ))], Prop
  | of_isEmpty (X : Scheme.{u}) [Scheme.Over X (Spec (.of κ))] [IsEmpty X] :
      IsCellularOver κ X
  | of_step (X : Scheme.{u}) [Scheme.Over X (Spec (.of κ))]
      {Z U : Scheme.{u}} [Scheme.Over Z (Spec (.of κ))] [Scheme.Over U (Spec (.of κ))]
      (i : Z ⟶ X) [IsClosedImmersion i] [Scheme.Hom.IsOver i (Spec (.of κ))]
      (j : U ⟶ X) [IsOpenImmersion j] [Scheme.Hom.IsOver j (Spec (.of κ))]
      (hij : IsCompl (Set.range i) (Set.range j))
      (r : ℕ) (hU : ∃ φ : U ≅ 𝔸(ULift.{u} (Fin r); Spec (.of κ)),
        Scheme.Hom.IsOver φ.hom (Spec (.of κ)))
      (hZ : IsCellularOver κ Z) : IsCellularOver κ X

private lemma isCompl_image_iso {X Y : Scheme.{u}} (e : X ≅ Y) {A B : Set X}
    (hAB : IsCompl A B) : IsCompl (e.hom '' A) (e.hom '' B) := by
  have he : Function.Bijective e.hom := e.hom.homeomorph.bijective
  rw [isCompl_iff, Set.disjoint_iff, codisjoint_iff, Set.top_eq_univ] at hAB ⊢
  refine ⟨?_, ?_⟩
  · rintro y ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, heq⟩⟩
    obtain rfl := he.1 heq
    exact hAB.1 ⟨hx₁, hx₂⟩
  · rw [← Set.image_union, Set.eq_univ_iff_forall]
    intro y
    obtain ⟨x, rfl⟩ := he.2 y
    have hx : x ∈ A ∪ B := by rw [hAB.2]; trivial
    exact ⟨x, hx, rfl⟩

/-- Cellularity over `κ` is preserved along `Spec κ`-isomorphisms. -/
theorem IsCellularOver.of_iso {κ : Type u} [Field κ] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of κ))] [Scheme.Over Y (Spec (.of κ))]
    (e : X ≅ Y) [Scheme.Hom.IsOver e.hom (Spec (.of κ))]
    (hX : IsCellularOver κ X) : IsCellularOver κ Y := by
  cases hX with
  | of_isEmpty =>
    have : IsEmpty Y := Function.isEmpty e.inv
    exact .of_isEmpty Y
  | of_step _ i j hij r hU hZ =>
    let _ : Scheme.Hom.IsOver (i ≫ e.hom) (Spec (.of κ)) := inferInstance
    let _ : Scheme.Hom.IsOver (j ≫ e.hom) (Spec (.of κ)) := inferInstance
    have hr1 : Set.range (i ≫ e.hom) = e.hom '' Set.range i := by ext y; simp
    have hr2 : Set.range (j ≫ e.hom) = e.hom '' Set.range j := by ext y; simp
    refine .of_step Y (i ≫ e.hom) (j ≫ e.hom) ?_ r hU hZ
    rw [hr1, hr2]
    exact isCompl_image_iso e hij

private lemma isClosedImmersion_coprod_map {X₁ X₂ Y₁ Y₂ : Scheme.{u}}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) [IsClosedImmersion f] [IsClosedImmersion g] :
    IsClosedImmersion (coprod.map f g) :=
  IsZariskiLocalAtTarget.coprodMap f g ‹_› ‹_›

private lemma isCompl_range_coprod_map_inr {U X Z Y : Scheme.{u}} {i : Z ⟶ Y} {j : U ⟶ Y}
    (h : IsCompl (Set.range i) (Set.range j)) :
    IsCompl (Set.range (coprod.map (𝟙 X) i : X ⨿ Z ⟶ X ⨿ Y))
      (Set.range (j ≫ coprod.inr : U ⟶ X ⨿ Y)) := by
  have hc := isCompl_range_inl_inr X Y
  rw [isCompl_iff, Set.disjoint_iff, codisjoint_iff, Set.top_eq_univ] at h hc ⊢
  refine ⟨?_, ?_⟩
  · rintro w ⟨⟨s, hw1⟩, ⟨u, hw2⟩⟩
    obtain ⟨(x | z), rfl⟩ := (coprodMk X Z).surjective s
    · have hw1' : w = (coprod.inl : X ⟶ X ⨿ Y) x := by
        rw [← hw1, coprodMk_inl, ← Scheme.Hom.comp_apply, coprod.inl_map, Category.id_comp]
      have hw2' : w = (coprod.inr : Y ⟶ X ⨿ Y) (j u) := by
        rw [← hw2, Scheme.Hom.comp_apply]
      exact hc.1 ⟨⟨x, hw1'.symm⟩, ⟨j u, hw2'.symm⟩⟩
    · have hw1' : w = (coprod.inr : Y ⟶ X ⨿ Y) (i z) := by
        rw [← hw1, coprodMk_inr, ← Scheme.Hom.comp_apply, coprod.inr_map, Scheme.Hom.comp_apply]
      have hzu : (coprod.inr : Y ⟶ X ⨿ Y) (i z) = (coprod.inr : Y ⟶ X ⨿ Y) (j u) :=
        hw1'.symm.trans (hw2.symm.trans (Scheme.Hom.comp_apply j coprod.inr u))
      exact h.1 ⟨⟨z, rfl⟩, ⟨u, ((coprod.inr : Y ⟶ X ⨿ Y).isOpenEmbedding.injective hzu).symm⟩⟩
  · rw [Set.eq_univ_iff_forall]
    intro w
    obtain ⟨(x | y), rfl⟩ := (coprodMk X Y).surjective w
    · left; refine ⟨(coprod.inl : X ⟶ X ⨿ Z) x, ?_⟩
      rw [coprodMk_inl, ← Scheme.Hom.comp_apply, coprod.inl_map, Category.id_comp]
    · have hy : y ∈ Set.range i ∪ Set.range j := by rw [h.2]; trivial
      rcases hy with ⟨z, rfl⟩ | ⟨u, rfl⟩
      · left; refine ⟨(coprod.inr : Z ⟶ X ⨿ Z) z, ?_⟩
        rw [coprodMk_inr, ← Scheme.Hom.comp_apply, coprod.inr_map, Scheme.Hom.comp_apply]
      · right; refine ⟨u, ?_⟩
        rw [coprodMk_inr, Scheme.Hom.comp_apply]

private lemma isCellularOver_of_over_eq {κ : Type u} [Field κ] {X : Scheme.{u}}
    (o₁ o₂ : Scheme.Over X (Spec (.of κ))) (h : o₁.hom = o₂.hom)
    (hX : @IsCellularOver κ _ X o₁) : @IsCellularOver κ _ X o₂ := by
  cases o₁; cases o₂; simp only at h; subst h; exact hX

private lemma isCellularOver_coprod_step {κ : Type u} [Field κ] (X Y₀ Z U : Scheme.{u})
    [Scheme.Over X (Spec (.of κ))] [Scheme.Over Y₀ (Spec (.of κ))]
    [Scheme.Over Z (Spec (.of κ))] [Scheme.Over U (Spec (.of κ))]
    (i : Z ⟶ Y₀) [IsClosedImmersion i] [Scheme.Hom.IsOver i (Spec (.of κ))]
    (j : U ⟶ Y₀) [IsOpenImmersion j] [Scheme.Hom.IsOver j (Spec (.of κ))]
    (hij : IsCompl (Set.range i) (Set.range j))
    (r : ℕ) (hU : ∃ φ : U ≅ 𝔸(ULift.{u} (Fin r); Spec (.of κ)),
      Scheme.Hom.IsOver φ.hom (Spec (.of κ)))
    (ih : @IsCellularOver κ _ (X ⨿ Z) ⟨coprod.desc (X ↘ Spec (.of κ)) (Z ↘ Spec (.of κ))⟩) :
    @IsCellularOver κ _ (X ⨿ Y₀) ⟨coprod.desc (X ↘ Spec (.of κ)) (Y₀ ↘ Spec (.of κ))⟩ := by
  let _ : Scheme.Over (X ⨿ Z) (Spec (.of κ)) :=
    ⟨coprod.desc (X ↘ Spec (.of κ)) (Z ↘ Spec (.of κ))⟩
  let _ : Scheme.Over (X ⨿ Y₀) (Spec (.of κ)) :=
    ⟨coprod.desc (X ↘ Spec (.of κ)) (Y₀ ↘ Spec (.of κ))⟩
  have hinl_Z : Scheme.Hom.IsOver (coprod.inl : X ⟶ X ⨿ Z) (Spec (.of κ)) :=
    ⟨coprod.inl_desc _ _⟩
  have hinr_Z : Scheme.Hom.IsOver (coprod.inr : Z ⟶ X ⨿ Z) (Spec (.of κ)) :=
    ⟨coprod.inr_desc _ _⟩
  have hinl_Y : Scheme.Hom.IsOver (coprod.inl : X ⟶ X ⨿ Y₀) (Spec (.of κ)) :=
    ⟨coprod.inl_desc _ _⟩
  have hinr_Y : Scheme.Hom.IsOver (coprod.inr : Y₀ ⟶ X ⨿ Y₀) (Spec (.of κ)) :=
    ⟨coprod.inr_desc _ _⟩
  let i' : X ⨿ Z ⟶ X ⨿ Y₀ := coprod.map (𝟙 X) i
  let j' : U ⟶ X ⨿ Y₀ := j ≫ coprod.inr
  have : IsClosedImmersion i' := isClosedImmersion_coprod_map (𝟙 X) i
  have : Scheme.Hom.IsOver i' (Spec (.of κ)) := ⟨by
    dsimp only [i']
    apply coprod.hom_ext
    · rw [coprod.inl_map_assoc, Category.id_comp, comp_over (coprod.inl : X ⟶ X ⨿ Y₀),
        comp_over (coprod.inl : X ⟶ X ⨿ Z)]
    · rw [coprod.inr_map_assoc, comp_over (coprod.inr : Y₀ ⟶ X ⨿ Y₀),
        comp_over i, comp_over (coprod.inr : Z ⟶ X ⨿ Z)]⟩
  have : IsOpenImmersion j' := inferInstance
  have : Scheme.Hom.IsOver j' (Spec (.of κ)) := inferInstance
  exact .of_step (X ⨿ Y₀) i' j' (isCompl_range_coprod_map_inr hij) r hU ih

private lemma isCellularOver_coprod_aux {κ : Type u} [Field κ] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of κ))] (hX : IsCellularOver κ X)
    (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of κ))] (hY : IsCellularOver κ Y) :
    @IsCellularOver κ _ (X ⨿ Y) ⟨coprod.desc (X ↘ Spec (.of κ)) (Y ↘ Spec (.of κ))⟩ := by
  induction hY with
  | of_isEmpty Y₀ =>
    let _ : Scheme.Over (X ⨿ Y₀) (Spec (.of κ)) :=
      ⟨coprod.desc (X ↘ Spec (.of κ)) (Y₀ ↘ Spec (.of κ))⟩
    let hinl : X ⟶ X ⨿ Y₀ := coprod.inl
    have hinl_over : Scheme.Hom.IsOver hinl (Spec (.of κ)) := ⟨coprod.inl_desc _ _⟩
    have hrange : Set.range hinl = Set.range (𝟙 (X ⨿ Y₀) : X ⨿ Y₀ ⟶ X ⨿ Y₀) := by
      have hr : Set.range (coprod.inr : Y₀ ⟶ X ⨿ Y₀) = ∅ :=
        Set.range_eq_empty_iff.mpr inferInstance
      have hc := isCompl_range_inl_inr X Y₀
      rw [hr] at hc
      rw [range_scheme_id (X ⨿ Y₀), ← Set.compl_empty, ← hc.compl_eq, compl_compl]
    let e : X ≅ X ⨿ Y₀ := IsOpenImmersion.isoOfRangeEq hinl (𝟙 (X ⨿ Y₀)) hrange
    have he : e.hom = hinl := by
      simpa using IsOpenImmersion.isoOfRangeEq_hom_fac hinl (𝟙 (X ⨿ Y₀)) hrange
    have : Scheme.Hom.IsOver e.hom (Spec (.of κ)) := by rw [he]; exact hinl_over
    exact IsCellularOver.of_iso e hX
  | of_step Y₀ i j hij r hU _ ih =>
    exact isCellularOver_coprod_step X Y₀ _ _ i j hij r hU ih

/-- Binary disjoint unions (categorical coproducts) preserve cellularity over `κ`. -/
theorem IsCellularOver.coprod {κ : Type u} [Field κ] (X Y : Scheme.{u})
    [Scheme.Over X (Spec (.of κ))] [Scheme.Over Y (Spec (.of κ))]
    [Scheme.Over (X ⨿ Y) (Spec (.of κ))]
    [Scheme.Hom.IsOver (coprod.inl : X ⟶ X ⨿ Y) (Spec (.of κ))]
    [Scheme.Hom.IsOver (coprod.inr : Y ⟶ X ⨿ Y) (Spec (.of κ))]
    (hX : IsCellularOver κ X) (hY : IsCellularOver κ Y) :
    IsCellularOver κ (X ⨿ Y) := by
  have hOver : (⟨coprod.desc (X ↘ Spec (.of κ)) (Y ↘ Spec (.of κ))⟩ :
      Scheme.Over (X ⨿ Y) (Spec (.of κ))).hom = ((X ⨿ Y) ↘ Spec (.of κ)) := by
    change coprod.desc (X ↘ Spec (.of κ)) (Y ↘ Spec (.of κ)) = ((X ⨿ Y) ↘ Spec (.of κ))
    apply coprod.hom_ext
    · rw [coprod.inl_desc, comp_over (coprod.inl : X ⟶ X ⨿ Y)]
    · rw [coprod.inr_desc, comp_over (coprod.inr : Y ⟶ X ⨿ Y)]
  exact isCellularOver_of_over_eq _ _ hOver (isCellularOver_coprod_aux X hX Y hY)

private lemma isClosedImmersion_of_isEmpty_source {X Y : Scheme.{u}} [IsEmpty X] (f : X ⟶ Y) :
    IsClosedImmersion f where
  isClosedEmbedding :=
    { toIsInducing := ⟨TopologicalSpace.ext (funext fun s ↦ by
        rw [Set.eq_empty_of_isEmpty s]; simp)⟩
      injective := fun x ↦ isEmptyElim x
      isClosed_range := (Set.range_eq_empty_iff.mpr ‹_›).symm ▸ isClosed_empty }
  stalkMap_surjective x := isEmptyElim x

/-- Every finite-dimensional affine space `𝔸(n; Spec κ)` is cellular over `κ`. -/
theorem IsCellularOver.affineSpace (κ : Type u) [Field κ] (n : Type u) [Finite n] :
    IsCellularOver κ 𝔸(n; Spec (.of κ)) := by
  let A := 𝔸(n; Spec (.of κ))
  let r := Nat.card n
  let eIdx : n ≃ ULift.{u} (Fin r) :=
    (Finite.equivFinOfCardEq (rfl : Nat.card n = r)).trans Equiv.ulift.symm
  let φ : A ≅ 𝔸(ULift.{u} (Fin r); Spec (.of κ)) :=
    PaperLib.AlgebraicGeometry.AffineSpace.reindexIso eIdx (Spec (.of κ))
  have hφ : Scheme.Hom.IsOver φ.hom (Spec (.of κ)) :=
    ⟨PaperLib.AlgebraicGeometry.AffineSpace.reindexIso_hom_over eIdx _⟩
  let Z : Scheme.{u} := ((⊥ : A.Opens) : Scheme.{u})
  let i : Z ⟶ A := (⊥ : A.Opens).ι
  have : IsEmpty Z := ⟨fun z ↦ z.2⟩
  let _ : Scheme.Over Z (Spec (.of κ)) := ⟨i ≫ (A ↘ Spec (.of κ))⟩
  have : i.IsOver (Spec (.of κ)) := ⟨rfl⟩
  have : IsClosedImmersion i := isClosedImmersion_of_isEmpty_source i
  have hij : IsCompl (Set.range i) (Set.range (𝟙 A : A ⟶ A)) := by
    rw [Set.range_eq_empty_iff.mpr ‹IsEmpty Z›, range_scheme_id A]
    exact isCompl_bot_top
  exact .of_step A i (𝟙 A) hij r ⟨φ, hφ⟩ (.of_isEmpty Z)

/-- Every projective space `projectiveSpace κ n` (`n : ℕ`) is cellular over `κ`. -/
theorem IsCellularOver.projectiveSpace (κ : Type u) [Field κ] (n : ℕ) :
    IsCellularOver κ (projectiveSpace κ n) := by
  induction n with
  | zero =>
    let j₀ := projectiveSpaceChartι κ 0 0
    have htop0 : projectiveSpaceBasicOpen κ 0 0 = ⊤ := by
      have hsup := iSup_projectiveSpaceBasicOpen κ 0
      let _ : Unique (Fin 1) := inferInstance
      rw [ciSup_unique] at hsup
      exact Subsingleton.elim (0 : Fin 1) default ▸ hsup
    let P₀ := _root_.AlgebraicGeometry.projectiveSpace κ 0
    have hj₀ : Set.range j₀ = Set.range (𝟙 P₀ : P₀ ⟶ P₀) := by
      change (j₀.opensRange : Set P₀) = _
      rw [opensRange_projectiveSpaceChartι, htop0, range_scheme_id P₀]
      rfl
    let e₀ := IsOpenImmersion.isoOfRangeEq j₀ (𝟙 P₀) hj₀
    have he₀ : e₀.hom = j₀ := by
      simpa using IsOpenImmersion.isoOfRangeEq_hom_fac j₀ (𝟙 P₀) hj₀
    have : Scheme.Hom.IsOver e₀.hom (Spec (.of κ)) := by rw [he₀]; infer_instance
    have : Scheme.Hom.IsOver e₀.inv (Spec (.of κ)) :=
      ⟨by rw [Iso.inv_comp_eq, ← comp_over e₀.hom (Spec (.of κ))]⟩
    let φ : 𝔸(ULift.{u} (Fin 0); Spec (.of κ)) ≅ P₀ :=
      (projectiveSpaceBasicOpenIsoAffineSpace κ 0 0).symm ≪≫ e₀
    have : Scheme.Hom.IsOver φ.hom (Spec (.of κ)) := ⟨by
      dsimp only [φ, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, comp_over e₀.hom (Spec (.of κ)),
        comp_over (projectiveSpaceBasicOpenIsoAffineSpace κ 0 0).inv (Spec (.of κ))]⟩
    exact IsCellularOver.of_iso φ (IsCellularOver.affineSpace κ (ULift.{u} (Fin 0)))
  | succ n ih =>
    exact .of_step (_root_.AlgebraicGeometry.projectiveSpace κ (n + 1))
      (projectiveHyperplaneι κ n 0) (projectiveSpaceChartι κ (n + 1) 0)
      (isCompl_range_projectiveHyperplaneι_chartι κ n 0)
      (n + 1) ⟨projectiveSpaceBasicOpenIsoAffineSpace κ (n + 1) 0, inferInstance⟩ ih

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Every finite-dimensional coordinate projective space `coordProjectiveSpace κ ι` is cellular
over `κ`. -/
theorem IsCellularOver.coordProjectiveSpace (κ : Type u) [Field κ] (ι : Type u) [Finite ι] :
    IsCellularOver κ (coordProjectiveSpace κ ι) := by
  by_cases hne : Nonempty ι
  · have hpos : 0 < Nat.card ι := Nat.card_pos
    let m := Nat.card ι - 1
    have hm : Nat.card ι = m + 1 := (Nat.sub_add_cancel hpos).symm
    let eFin : ι ≃ Fin (m + 1) := Finite.equivFinOfCardEq hm
    let f : MvPolynomial.homogeneousSubmodule ι κ →+*ᵍ
        MvPolynomial.homogeneousSubmodule (Fin (m + 1)) κ :=
      { toRingHom := (MvPolynomial.renameEquiv κ eFin).toRingHom
        map_mem := fun {_ _} hx ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hx).rename_isHomogeneous }
    let g : MvPolynomial.homogeneousSubmodule (Fin (m + 1)) κ →+*ᵍ
        MvPolynomial.homogeneousSubmodule ι κ :=
      { toRingHom := (MvPolynomial.renameEquiv κ eFin.symm).toRingHom
        map_mem := fun {_ _} hx ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hx).rename_isHomogeneous }
    let e₂ : _root_.AlgebraicGeometry.coordProjectiveSpace κ (Fin (m + 1)) ≅
        _root_.AlgebraicGeometry.coordProjectiveSpace κ ι :=
      Proj.mapIso f g (MvPolynomial.renameEquiv κ eFin).apply_symm_apply
        (MvPolynomial.renameEquiv κ eFin).symm_apply_apply
    have he₂_hom : e₂.hom =
        (Proj.map f (HomogeneousIdeal.irrelevant_le_map_of_surjective f
          (Function.RightInverse.surjective (MvPolynomial.renameEquiv κ eFin).apply_symm_apply)) :
          _root_.AlgebraicGeometry.coordProjectiveSpace κ (Fin (m + 1)) ⟶
            _root_.AlgebraicGeometry.coordProjectiveSpace κ ι) :=
      Proj.mapIso_hom f g _ _
    have he₂ : Scheme.Hom.IsOver e₂.hom (Spec (.of κ)) := ⟨by
      rw [over_coordProjectiveSpace, over_coordProjectiveSpace, coordProjectiveSpaceToSpec_def,
        coordProjectiveSpaceToSpec_def, he₂_hom]
      exact Proj.map_toSpecCoeff _ f _ fun r ↦ Subtype.ext
        ((MvPolynomial.renameEquiv κ eFin).commutes r)⟩
    let e : _root_.AlgebraicGeometry.projectiveSpace κ m ≅
        _root_.AlgebraicGeometry.coordProjectiveSpace κ ι :=
      (coordProjectiveSpaceFinIsoProjectiveSpace κ m).symm ≪≫ e₂
    have : Scheme.Hom.IsOver e.hom (Spec (.of κ)) := ⟨by
      dsimp only [e, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, comp_over e₂.hom (Spec (.of κ)),
        comp_over (coordProjectiveSpaceFinIsoProjectiveSpace κ m).inv (Spec (.of κ))]⟩
    exact IsCellularOver.of_iso e (IsCellularOver.projectiveSpace κ m)
  · have : IsEmpty (_root_.AlgebraicGeometry.coordProjectiveSpace κ ι) := by
      rw [← not_nonempty_iff, nonempty_coordProjectiveSpace_iff]
      rintro ⟨h1, _⟩; exact hne h1
    exact .of_isEmpty _

/-- If `X` is a Noetherian `κ`-scheme locally of finite type decomposed into a complementary
closed subscheme `i : Z ⟶ X` and open cell `j : U ⟶ X` with `U ≅ 𝔸^r_κ`, then
`i_* : CH_k(Z) →ₗ[ℤ] CH_k(X)` is surjective for every `k ≠ r`. -/
theorem range_pushforwardLinear_eq_top_of_isCompl_affineSpace_ne (κ : Type u) [Field κ]
    {Z U X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X] [IsLocallyNoetherian Z]
    [Scheme.Over X (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
    [Scheme.Over U (Spec (.of κ))] (i : Z ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [IsOpenImmersion j] [Scheme.Hom.IsOver j (Spec (.of κ))]
    (hij : IsCompl (Set.range i) (Set.range j))
    {r : ℕ} (φ : U ≅ 𝔸(ULift.{u} (Fin r); Spec (.of κ))) {k : ℤ} (hk : k ≠ r) :
    LinearMap.range (pushforwardLinear i k) = ⊤ := by
  have _ : LocallyOfFiniteType (U ↘ Spec (.of κ)) := by
    rw [← comp_over j (Spec (.of κ))]
    exact MorphismProperty.comp_mem _ j _ inferInstance inferInstance
  have _ : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (U ↘ Spec (.of κ))
  have _ : AlgebraicGeometry.IsNoetherian 𝔸(ULift.{u} (Fin r); Spec (.of κ)) :=
    isNoetherian_affineSpace_spec κ _
  have _ : Subsingleton (ChowGroup 𝔸(ULift.{u} (Fin r); Spec (.of κ)) k) :=
    subsingleton_chowGroup_affineSpace_of_ne κ (ULift.{u} (Fin r))
      ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin r)) hk
  have _ : Subsingleton (ChowGroup U k) := (equivOfIsoLinear φ k).injective.subsingleton
  rw [eq_top_iff]
  intro c _
  have hker : c ∈ LinearMap.ker (openPullbackLinear κ j k) := by
    rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
  rwa [ker_openPullbackLinear_eq_range_pushforwardLinear κ i j hij k] at hker

private lemma topologicalKrullDim_eq_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) :
    topologicalKrullDim X = topologicalKrullDim Y :=
  le_antisymm e.hom.isOpenEmbedding.isInducing.topologicalKrullDim_le
    e.inv.isOpenEmbedding.isInducing.topologicalKrullDim_le

/-- In the situation of `range_pushforwardLinear_eq_top_of_isCompl_affineSpace_ne` with `k = r`,
the reduced closure `W = \overline{j(U)} ↪ X` is a Noetherian integral closed subscheme of
dimension `r` whose fundamental class `[W]_X` together with `range(i_*)` spans `CH_r(X)` over
`ℤ`. -/
theorem exists_closedSubschemeClass_span_eq_top_of_isCompl_affineSpace (κ : Type u) [Field κ]
    {Z U X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X] [IsLocallyNoetherian Z]
    [Scheme.Over X (Spec (.of κ))] [LocallyOfFiniteType (X ↘ Spec (.of κ))]
    [Scheme.Over U (Spec (.of κ))] (i : Z ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [IsOpenImmersion j] [Scheme.Hom.IsOver j (Spec (.of κ))]
    (hij : IsCompl (Set.range i) (Set.range j))
    {r : ℕ} (φ : U ≅ 𝔸(ULift.{u} (Fin r); Spec (.of κ))) :
    ∃ (W : Scheme.{u}) (_ : AlgebraicGeometry.IsNoetherian W) (_ : IsIntegral W)
      (ιW : W ⟶ X) (_ : IsClosedImmersion ιW)
      (hW : ∀ w : W, Order.coheight w = 0 → w ∈ pointsOfDimension W (r : ℤ)),
      Set.range ιW = closure (Set.range j) ∧
      (LinearMap.range (pushforwardLinear i (r : ℤ)) ⊔
        Submodule.span ℤ {closedSubschemeClass ιW hW}) = ⊤ := by
  have _ : LocallyOfFiniteType (U ↘ Spec (.of κ)) := by
    rw [← comp_over j (Spec (.of κ))]
    exact MorphismProperty.comp_mem _ j _ inferInstance inferInstance
  have _ : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (U ↘ Spec (.of κ))
  -- Step 1: construct the reduced schematic closure `W = \overline{j(U)} ↪ X`
  have _ : IsIntegral 𝔸(ULift.{u} (Fin r); Spec (.of κ)) := isIntegral_affineSpace_spec κ _
  have _ : AlgebraicGeometry.IsNoetherian 𝔸(ULift.{u} (Fin r); Spec (.of κ)) :=
    isNoetherian_affineSpace_spec κ _
  have _ : IsIntegral U := IsIntegral.of_isIso φ.inv
  have hdimA : topologicalKrullDim 𝔸(ULift.{u} (Fin r); Spec (.of κ)) = r :=
    topologicalKrullDim_affineSpace_spec κ _ ((Nat.card_congr Equiv.ulift).trans (Nat.card_fin r))
  have hdimU : topologicalKrullDim U = r := (topologicalKrullDim_eq_of_iso φ).trans hdimA
  let ηU : U := genericPoint U
  let C : Closeds X := ⟨closure {j ηU}, isClosed_closure⟩
  let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal C
  let W : Scheme.{u} := I.subscheme
  let ιW : W ⟶ X := I.subschemeι
  have _ : IsIntegral W :=
    Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure_singleton (j ηU)
  have _ : AlgebraicGeometry.IsNoetherian W := isNoetherian_of_isClosedImmersion ιW
  let _ : Scheme.Over W (Spec (.of κ)) := ⟨ιW ≫ (X ↘ Spec (.of κ))⟩
  have _ : Scheme.Hom.IsOver ιW (Spec (.of κ)) := ⟨rfl⟩
  have _ : LocallyOfFiniteType (W ↘ Spec (.of κ)) :=
    MorphismProperty.comp_mem _ ιW (X ↘ Spec (.of κ)) inferInstance inferInstance
  have hgen_ιW : ιW (genericPoint W) = j ηU :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton (j ηU)
  -- Step 2: identify the open preimage `V = ιW⁻¹(U) ⊆ W` with `U` to compute `dim W = r`
  let V : W.Opens := ιW ⁻¹ᵁ j.opensRange
  let p : (V : Scheme.{u}) ⟶ U := (ιW ∣_ j.opensRange) ≫ j.isoOpensRange.inv
  have hpb : IsPullback V.ι p ιW j :=
    (isPullback_morphismRestrict ιW j.opensRange).flip.of_iso (Iso.refl _) (Iso.refl _)
      j.isoOpensRange.symm (Iso.refl _) rfl rfl (by simp) (by simp)
  have _ : IsClosedImmersion p := MorphismProperty.of_isPullback hpb inferInstance
  have _ : Surjective p := ⟨fun u ↦ by
    have hmem : j u ∈ Set.range ιW := by
      rw [Scheme.IdealSheafData.range_subschemeι,
        Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact ((genericPoint_specializes u).map j.continuous).mem_closed isClosed_closure
        (subset_closure (Set.mem_singleton (j ηU)))
    obtain ⟨w, hw⟩ := hmem
    have hwV : w ∈ V := ⟨u, hw.symm⟩
    refine ⟨⟨w, hwV⟩, j.isOpenEmbedding.injective ?_⟩
    exact (congrArg (· ⟨w, hwV⟩) hpb.w).symm.trans hw⟩
  have _ : IsIso p := isIso_of_isClosedImmersion_of_surjective p
  have hgenV : genericPoint W ∈ V := ⟨ηU, hgen_ιW.symm⟩
  let V_S : Scheme.{u} := V
  let _ : Nonempty V_S := ⟨⟨genericPoint W, hgenV⟩⟩
  have _ : IsIntegral V_S := isIntegral_of_isOpenImmersion V.ι
  let _ : Scheme.Over V_S (Spec (.of κ)) := ⟨V.ι ≫ (W ↘ Spec (.of κ))⟩
  have _ : Scheme.Hom.IsOver V.ι (Spec (.of κ)) := ⟨rfl⟩
  have _ : LocallyOfFiniteType (V_S ↘ Spec (.of κ)) :=
    MorphismProperty.comp_mem _ V.ι (W ↘ Spec (.of κ)) inferInstance inferInstance
  have _ : Scheme.Hom.IsOver p (Spec (.of κ)) := ⟨by
    rw [← comp_over j (Spec (.of κ)), ← Category.assoc p j, ← hpb.w, Category.assoc V.ι ιW,
      comp_over ιW (Spec (.of κ))]
    rfl⟩
  let ηV : V_S := ⟨genericPoint W, hgenV⟩
  have hV_gen : ηV = genericPoint V_S := by
    refine TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax ?_
    rw [← Order.coheight_eq_zero, ← coheight_eq_of_isOpenImmersion V.ι, Order.coheight_eq_zero]
    exact TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
  have hp_gen : p (genericPoint V_S) = ηU := genericPoint_map_of_isOpenImmersion p
  have hhtU : Order.height ηU = r := by
    have hc := coheight_add_height_eq_topologicalKrullDim κ ηU
    rw [Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint,
      WithBot.coe_zero, zero_add, hdimU] at hc
    exact WithBot.coe_injective hc
  have hhtW : Order.height (genericPoint W) = r := by
    have hV1 : Order.height (V.ι ηV) = Order.height ηV :=
      height_apply_eq_height_of_isOpenImmersion κ V.ι ηV
    have hV2 : Order.height ηV = Order.height (genericPoint V_S) :=
      congrArg Order.height hV_gen
    have hV3 : Order.height (genericPoint V_S) = Order.height (p (genericPoint V_S)) :=
      (height_apply_eq_height_of_isOpenImmersion κ p _).symm
    exact hV1.trans (hV2.trans (hV3.trans ((congrArg Order.height hp_gen).trans hhtU)))
  have hW : ∀ w : W, Order.coheight w = 0 → w ∈ pointsOfDimension W (r : ℤ) := fun w hw ↦ by
    rw [TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax (coheight_eq_zero.mp hw)]
    exact mem_pointsOfDimension.mpr ⟨r, hhtW, rfl⟩
  -- Step 3: show `j^* [W]_X = [U]` generates `CH_r(U) ≃ ℤ` and identify `range ιW`
  let hU_dim : ∀ u : U, Order.coheight u = 0 → u ∈ pointsOfDimension U (r : ℤ) :=
    mem_pointsOfDimension_of_topologicalKrullDim_eq κ hdimU
  let hA_dim : ∀ a : 𝔸(ULift.{u} (Fin r); Spec (.of κ)),
      Order.coheight a = 0 → a ∈ pointsOfDimension 𝔸(ULift.{u} (Fin r); Spec (.of κ)) (r : ℤ) :=
    mem_pointsOfDimension_of_topologicalKrullDim_eq κ hdimA
  let cW : ChowGroup X (r : ℤ) := closedSubschemeClass ιW hW
  have hpull_cW : openPullbackLinear κ j (r : ℤ) cW = fundamentalClass U hU_dim := by
    classical
    have h_eq : cW = ChowGroup.pushforward ιW (fundamentalClass W hW) := by
      rw [← closedSubschemeClass_id W hW, ← closedSubschemeClass_comp (𝟙 W) ιW hW]
      simp only [cW, Category.id_comp]
    rw [h_eq, fundamentalClass_eq_primeCycle_of_isIntegral W hW, ChowGroup.pushforward_cycleClass,
      openPullbackLinear_apply, ChowGroup.openPullback_cycleClass,
      fundamentalClass_eq_primeCycle_of_isIntegral U hU_dim]
    congr 1; apply Subtype.ext; ext u
    rw [cyclesOpenPullback_apply, coe_cyclesPushforward,
      AlgebraicCycle.map_height_primeCycle_of_isClosedImmersion, hgen_ιW,
      AlgebraicCycle.primeCycle_apply, AlgebraicCycle.primeCycle_apply,
      j.isOpenEmbedding.injective.eq_iff]
  let eU : ChowGroup U (r : ℤ) ≃ₗ[ℤ] ℤ :=
    (equivOfIsoLinear φ (r : ℤ)).trans (chowGroupAffineSpaceFinTopEquivInt κ r)
  have heU_symm_one : eU.symm 1 = fundamentalClass U hU_dim := by
    change (equivOfIsoLinear φ (r : ℤ)).symm
      ((chowGroupAffineSpaceFinTopEquivInt κ r).symm 1) = fundamentalClass U hU_dim
    rw [chowGroupAffineSpaceFinTopEquivInt, chowGroupAffineSpaceTopEquivInt_symm_one κ _ _ hA_dim,
      equivOfIsoLinear_symm_apply, fundamentalClass_eq_primeCycle_of_isIntegral _ hA_dim,
      fundamentalClass_eq_primeCycle_of_isIntegral _ hU_dim, ChowGroup.pushforward_cycleClass]
    congr 1; apply Subtype.ext
    rw [coe_cyclesPushforward, AlgebraicCycle.map_height_primeCycle_of_isClosedImmersion,
      genericPoint_map_of_isOpenImmersion φ.inv]
  have hrange_eq : Set.range ιW = closure (Set.range j) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    refine le_antisymm
      (closure_minimal (Set.singleton_subset_iff.mpr (subset_closure (Set.mem_range_self ηU)))
        isClosed_closure) ?_
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨u, rfl⟩
    exact ((genericPoint_specializes u).map j.continuous).mem_closed isClosed_closure
      (subset_closure (Set.mem_singleton (j ηU)))
  -- Step 4: conclude by Chow localization exactness
  refine ⟨W, inferInstance, inferInstance, ιW, inferInstance, hW, hrange_eq, ?_⟩
  rw [eq_top_iff]
  intro c _
  let m : ℤ := eU (openPullbackLinear κ j (r : ℤ) c)
  have hpull_eq : openPullbackLinear κ j (r : ℤ) (c - m • cW) = 0 := by
    have hm : openPullbackLinear κ j (r : ℤ) c = m • fundamentalClass U hU_dim := by
      calc openPullbackLinear κ j (r : ℤ) c
        _ = eU.symm m := (eU.symm_apply_apply _).symm
        _ = eU.symm (m • (1 : ℤ)) := by rw [smul_eq_mul, mul_one]
        _ = m • eU.symm 1 := map_zsmul eU.symm m 1
        _ = m • fundamentalClass U hU_dim := by rw [heU_symm_one]
    rw [map_sub, map_zsmul, hpull_cW, hm, sub_self]
  have hker : c - m • cW ∈ LinearMap.range (pushforwardLinear i (r : ℤ)) := by
    rw [← ker_openPullbackLinear_eq_range_pushforwardLinear κ i j hij (r : ℤ), LinearMap.mem_ker]
    exact hpull_eq
  have hdecomp : c = (c - m • cW) + m • cW := (sub_add_cancel c (m • cW)).symm
  rw [hdecomp]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hker)
    (Submodule.mem_sup_right (Submodule.smul_mem _ m (Submodule.subset_span rfl)))

/-- **Cellular Chow generation by closed-subscheme fundamental classes (Fulton Example 1.9.1):**
for every cellular Noetherian `κ`-scheme `X` locally of finite type over `Spec κ` and every
`k : ℤ`, `CH_k(X)` is generated over `ℤ` by finitely many fundamental classes `[W_a]_X` of
Noetherian integral closed subschemes `W_a ↪ X` of dimension `k`. -/
theorem exists_finset_closedSubschemeClass_span_eq_top_of_isCellularOver (κ : Type u) [Field κ]
    {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X] [Scheme.Over X (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] (hX : IsCellularOver κ X) (k : ℤ) :
    ∃ S : Finset (ChowGroup X k),
      (∀ c ∈ S, ∃ (W : Scheme.{u}) (_ : AlgebraicGeometry.IsNoetherian W) (_ : IsIntegral W)
        (ιW : W ⟶ X) (_ : IsClosedImmersion ιW)
        (hW : ∀ w : W, Order.coheight w = 0 → w ∈ pointsOfDimension W k),
        c = closedSubschemeClass ιW hW) ∧
      Submodule.span ℤ (S : Set (ChowGroup X k)) = ⊤ := by
  classical
  have hmain : ∀ (X : Scheme.{u}) [Scheme.Over X (Spec (.of κ))], IsCellularOver κ X →
      ∀ [AlgebraicGeometry.IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of κ))],
        ∃ S : Finset (ChowGroup X k),
          (∀ c ∈ S, ∃ (W : Scheme.{u}) (_ : AlgebraicGeometry.IsNoetherian W) (_ : IsIntegral W)
            (ιW : W ⟶ X) (_ : IsClosedImmersion ιW)
            (hW : ∀ w : W, Order.coheight w = 0 → w ∈ pointsOfDimension W k),
            c = closedSubschemeClass ιW hW) ∧
          Submodule.span ℤ (S : Set (ChowGroup X k)) = ⊤ := by
    intro Y _ hcell
    induction hcell with
    | of_isEmpty Y =>
      intro _ _
      refine ⟨∅, fun _ hc ↦ absurd hc (Finset.notMem_empty _), ?_⟩
      rw [eq_top_iff]
      intro c _
      rw [Subsingleton.elim c 0]
      exact Submodule.zero_mem _
    | @of_step Y _ Z U _ _ i _ _ j _ _ hij r hU _ ih =>
      intro _ _
      have _ : AlgebraicGeometry.IsNoetherian Z := isNoetherian_of_isClosedImmersion i
      have _ : LocallyOfFiniteType (Z ↘ Spec (.of κ)) := by
        rw [← comp_over i (Spec (.of κ))]
        exact MorphismProperty.comp_mem _ i _ inferInstance inferInstance
      obtain ⟨SZ, hSZ_mem, hSZ_span⟩ := ih
      obtain ⟨φ, _⟩ := hU
      let SZ' : Finset (ChowGroup Y k) := SZ.image (pushforwardLinear i k)
      have hSZ'_mem : ∀ c ∈ SZ', ∃ (W : Scheme.{u}) (_ : AlgebraicGeometry.IsNoetherian W)
          (_ : IsIntegral W) (ιW : W ⟶ Y) (_ : IsClosedImmersion ιW)
          (hW : ∀ w : W, Order.coheight w = 0 → w ∈ pointsOfDimension W k),
          c = closedSubschemeClass ιW hW := by
        intro c hc
        rw [Finset.mem_image] at hc
        obtain ⟨cZ, hcZ, rfl⟩ := hc
        obtain ⟨W, hWn, hWi, ιW, hιW, hW, rfl⟩ := hSZ_mem cZ hcZ
        refine ⟨W, hWn, hWi, ιW ≫ i, inferInstance, hW, ?_⟩
        rw [pushforwardLinear_apply, closedSubschemeClass_comp ιW i hW]
      have hrange_le : LinearMap.range (pushforwardLinear i k) ≤
          Submodule.span ℤ (SZ' : Set (ChowGroup Y k)) := by
        rw [← Submodule.map_top, ← hSZ_span, Submodule.map_span, ← Finset.coe_image]
      by_cases hk : k = r
      · subst hk
        obtain ⟨W, hWn, hWi, ιW, hιW, hW, -, hspan⟩ :=
          exists_closedSubschemeClass_span_eq_top_of_isCompl_affineSpace κ i j hij φ
        refine ⟨insert (closedSubschemeClass ιW hW) SZ', fun c hc ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hc with rfl | hc'
          · exact ⟨W, hWn, hWi, ιW, hιW, hW, rfl⟩
          · exact hSZ'_mem c hc'
        · rw [eq_top_iff, ← hspan]
          exact sup_le (hrange_le.trans (Submodule.span_mono (Finset.coe_subset.mpr
              (fun _ hx ↦ Finset.mem_insert_of_mem hx))))
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
              (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ SZ')))))
      · refine ⟨SZ', hSZ'_mem, eq_top_iff.mpr ?_⟩
        rw [← range_pushforwardLinear_eq_top_of_isCompl_affineSpace_ne κ i j hij φ hk]
        exact hrange_le
  exact hmain X hX

/-- For every cellular Noetherian `κ`-scheme `X` locally of finite type over `Spec κ` and every
`k : ℤ`, the integral Chow group `CH_k(X)` is a finitely generated `ℤ`-module. -/
theorem finite_chowGroup_of_isCellularOver (κ : Type u) [Field κ] {X : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] [Scheme.Over X (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] (hX : IsCellularOver κ X) (k : ℤ) :
    Module.Finite ℤ (ChowGroup X k) := by
  obtain ⟨S, -, hS⟩ := exists_finset_closedSubschemeClass_span_eq_top_of_isCellularOver κ hX k
  exact Module.finite_def.mpr ⟨S, hS⟩

/-- For every cellular Noetherian `κ`-scheme `X` locally of finite type over `Spec κ` and every
`k : ℤ`, the rational Chow group `CH_k(X)_ℚ` is a finite-dimensional `ℚ`-vector space. -/
theorem finite_rationalChowGroup_of_isCellularOver (κ : Type u) [Field κ] {X : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] [Scheme.Over X (Spec (.of κ))]
    [LocallyOfFiniteType (X ↘ Spec (.of κ))] (hX : IsCellularOver κ X) (k : ℤ) :
    Module.Finite ℚ (rationalChowGroup X k) := by
  classical
  obtain ⟨S, -, hS⟩ := exists_finset_closedSubschemeClass_span_eq_top_of_isCellularOver κ hX k
  let f : (S → ℚ) →ₗ[ℚ] rationalChowGroup X k :=
    Fintype.linearCombination ℚ (fun s : S ↦ (1 : ℚ) ⊗ₜ[ℤ] (s : ChowGroup X k))
  refine Module.Finite.of_surjective f fun z ↦ ?_
  let f₀ : (S → ℚ) →ₗ[ℚ] (ℚ ⊗[ℤ] ChowGroup X k) := f
  have hsurj : ∀ w : ℚ ⊗[ℤ] ChowGroup X k, ∃ v : S → ℚ, f₀ v = w := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul q c =>
      have hc : c ∈ Submodule.span ℤ (S : Set (ChowGroup X k)) := hS.symm ▸ Submodule.mem_top
      refine Submodule.span_induction (fun x hx ↦ ?_) ?_ (fun _ _ _ _ ha hb ↦ ?_)
        (fun a _ _ hx ↦ ?_) hc
      · refine ⟨Function.update 0 ⟨x, hx⟩ q, ?_⟩
        change Fintype.linearCombination ℚ (fun s : S ↦ (1 : ℚ) ⊗ₜ[ℤ] (s : ChowGroup X k))
          (Function.update 0 ⟨x, hx⟩ q) = q ⊗ₜ[ℤ] x
        rw [Fintype.linearCombination_apply,
          Finset.sum_eq_single ⟨x, hx⟩ (fun y _ hy ↦ by simp [Function.update_of_ne hy])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [TensorProduct.smul_tmul', smul_eq_mul]
      · exact ⟨0, by rw [TensorProduct.tmul_zero, map_zero]⟩
      · obtain ⟨v₁, hv₁⟩ := ha; obtain ⟨v₂, hv₂⟩ := hb
        exact ⟨v₁ + v₂, by rw [map_add, hv₁, hv₂, TensorProduct.tmul_add]⟩
      · obtain ⟨v, hv⟩ := hx
        exact ⟨(a : ℤ) • v, by rw [map_zsmul, hv, TensorProduct.tmul_smul]⟩
    | add _ _ ha hb =>
      obtain ⟨v₁, hv₁⟩ := ha; obtain ⟨v₂, hv₂⟩ := hb
      exact ⟨v₁ + v₂, by rw [map_add, hv₁, hv₂]⟩
  exact hsurj z

end CellularSchemes

end PaperLib.AlgebraicGeometry.Chow

end
