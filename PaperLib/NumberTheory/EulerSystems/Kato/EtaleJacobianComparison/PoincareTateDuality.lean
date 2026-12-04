/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.EtaleCohomology.EtalePoincareTrace
public import PaperLib.NumberTheory.EulerSystems.Kato.EtaleJacobianComparison.KummerPicardTorsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.WeilPairing
public import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Poincaré–Weil Duality, Contragredient Tate-Module Comparison, and Rosati Compatibility

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module constructs the
rational $p$-adic Poincaré–Weil duality bridge between the first étale cohomology
$H^1_{\text{ét}}(X_{\overline{K}}, \mathbb{Q}_p)$ of a smooth proper curve $X / K$ and the rational
Tate module $V_p(J(X)) = \mathbb{Q}_p \otimes_{\mathbb{Z}_p} T_p(J(X))$ of its Jacobian:

1. **Rational Tate modules, Kummer base change, and contragredient representations**:
   - `RationalTateModule`, `RationalEtaleH1ZpTwist`, `kummerQpTwistEquivJacobianRationalTate`:
     base-change of the integral Kummer isomorphism from `KummerPicardTorsion` to $\mathbb{Q}_p$,
     yielding $H^1_{\text{ét}}(X_{\overline{K}}, \mathbb{Q}_p(1)) \simeq_{\mathbb{Q}_p}
     V_p(J(X))$.
   - `contragredientRep`, `contragredientRep_apply`, `contragredientRep_toMatrix_dualBasis`:
     canonical contragredient dual representation $\rho^*(g)(\varphi) = \varphi \circ \rho(g^{-1})$
     on `Module.Dual K V`.
2. **Poincaré–Weil duality pairing and $G_K$-equivariant isomorphism**:
   - `CurvePoincareWeilPairing`: packages a two-sided nondegenerate $G$-invariant $\mathbb{Q}_p$-
     bilinear pairing $H^1_{\text{ét}}(X_{\overline{K}}, \mathbb{Q}_p) \times V_p(J(X)) \to
     \mathbb{Q}_p$ (and constructor `CurvePoincareWeilPairing.ofKummerPairing` directly from a
     pairing with $H^1_{\text{ét}}(X_{\overline{K}}, \mathbb{Q}_p(1))$).
   - `CurvePoincareWeilPairing.finrank_eq`, `CurvePoincareWeilPairing.dualityEquiv`,
     `CurvePoincareWeilPairing.dualityEquiv_equivariant`: canonical $G_K$-equivariant isomorphism
     $H^1_{\text{ét}}(X_{\overline{K}}, \mathbb{Q}_p) \simeq_{\mathbb{Q}_p}
     \mathrm{Hom}_{\mathbb{Q}_p}(V_p(J(X)), \mathbb{Q}_p)$.
   - `SymplecticWeilPairing`, `SymplecticWeilPairing.toCurvePoincareWeilPairing`,
     `ellipticSymplecticWeilPairing`, `SymplecticWeilPairing.standardGenusSymplecticPairing`:
     symplectic Weil pairings
     $V_p(J) \times V_p(J) \to \mathbb{Q}_p(1)$, concrete realization from
     `WeierstrassCurve.tateModuleWeilPairing`, and standard genus-$g$ symplectic models matching
     `EtalePoincareTrace.smoothCurvePoincare`.
3. **Crystallinity and Hodge–Tate weight duality**:
   - `CurvePoincareWeilPairing.isPotentiallyCrystalline_iff`,
     `CurvePoincareWeilPairing.isCrystalline_iff`: mutual transfer of crystallinity via
     `PaperLib.Period.IsAdmissible.of_pairing`.
   - `CurvePoincareWeilPairing.jump_eq_neg`, `SymplecticWeilPairing.jump_eq_neg_sub_one`,
     `CurvePoincareWeilPairing.hasJumps_zero_one_iff_neg_one_zero`: exact sign/shift laws on
     Hodge–Tate jumps via `PaperLib.Period.jump_eq_of_pairing` (`{0, 1}` on $H^1$ iff `{-1, 0}` on
     $V_p(J)$).
4. **Poincaré adjoint, Rosati involution, and Hecke correspondence transpose compatibility**:
   - `CurvePoincareWeilPairing.adjointOfJac`, `CurvePoincareWeilPairing.adjointOfCohom`,
     `CurvePoincareWeilPairing.dualityEquiv_adjointOfJac`: anti-multiplicative adjoint transpose
     intertwining with `Module.Dual.transpose`.
   - `SymplecticWeilPairing.rosati`, `SymplecticWeilPairing.rosati_comp`,
     `SymplecticWeilPairing.rosati_rosati`: the Rosati anti-involution $f^\dagger$ attached to a
     symplectic Weil polarization pairing.
   - `HeckeRosatiOperators`, `HeckeRosatiOperators.diamond_rosati_eq_inv`,
     `HeckeRosatiOperators.hecke_rosati_eq_inv_diamond_mul`,
     `HeckeRosatiOperators.hecke_cohom_dual_compat`: exact Rosati unitarity
     $\langle d \rangle^\dagger = \langle d \rangle^{-1}$ and Hecke transpose relation
     $T_\ell^\dagger = \langle \ell \rangle^{-1} T_\ell$ for modular correspondences.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory LinearMap Matrix Module PaperLib TauCeti
open TauCeti.AlgebraicGeometry TensorProduct
open scoped TensorProduct

namespace PaperLib.NumberTheory.EulerSystems.Kato.EtaleJacobianComparison

universe u

/-! ### 1. Rational Tate Modules, Rational Kummer Bridge, and Contragredient Representations -/

section RationalTateAndContragredient

/-- The rational `p`-adic Tate module `V_p(A) = ℚ_[p] ⊗_{ℤ_[p]} T_p(A)` of an abelian group `A`.
-/
abbrev RationalTateModule (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A] : Type _ :=
  ℚ_[p] ⊗[ℤ_[p]] TateModule p A

/-- The rational `p`-adic twisted étale cohomology
`H¹(X_ét, ℚ_p(1)) = ℚ_[p] ⊗_{ℤ_[p]} H¹(X_ét, ℤ_p(1))`. -/
abbrev RationalEtaleH1ZpTwist (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) : Type u :=
  ℚ_[p] ⊗[ℤ_[p]] EtaleH1ZpTwist p X

/-- **Rational Kummer–Jacobian isomorphism `H¹(X_ét, ℚ_p(1)) ≃ₗ[ℚ_p] V_p(J(X))`**:
obtained by extending scalars of `kummerZpTwistEquivJacobianTateModule` from `ℤ_[p]` to `ℚ_[p]`. -/
def kummerQpTwistEquivJacobianRationalTate {L : Type u} [Field L] [IsAlgClosed L]
    (X : Scheme.{u}) [X.Over (Spec (.of L))] [IsProper (X ↘ Spec (.of L))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))] (p : ℕ) [Fact p.Prime] (hp : (p : L) ≠ 0)
    (h90 : EtaleH1Gm X ≃+ Additive (LineBundleClass X))
    {J : Type*} [AddCommGroup J]
    (eJ : LineBundleClass.picZeroOfHom (X ↘ Spec (.of L)) ≃+ J) :
    RationalEtaleH1ZpTwist p X ≃ₗ[ℚ_[p]] RationalTateModule p J :=
  (kummerZpTwistEquivJacobianTateModule X p hp h90 eJ).baseChange ℤ_[p] ℚ_[p] _ _

/-- **Contragredient dual representation** `ρ^*(g)(φ) = φ ∘ ρ(g⁻¹)` on `Module.Dual K V`. -/
@[expose] def contragredientRep {K G V : Type*} [CommRing K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) : Representation K G (Module.Dual K V) where
  toFun g := (ρ g⁻¹).dualMap
  map_one' := by
    ext φ v
    simp
  map_mul' g h := by
    ext φ v
    simp [_root_.mul_inv_rev]

/-- Pointwise evaluation of `contragredientRep ρ g φ v = φ (ρ g⁻¹ v)`. -/
@[simp]
theorem contragredientRep_apply {K G V : Type*} [CommRing K] [Group G] [AddCommGroup V]
    [Module K V] (ρ : Representation K G V) (g : G) (φ : Module.Dual K V) (v : V) :
    contragredientRep ρ g φ v = φ (ρ g⁻¹ v) := rfl

/-- Matrix of `contragredientRep ρ g` in the dual basis `e.dualBasis` equals the transpose of
the matrix of `ρ g⁻¹` in `e`. -/
theorem contragredientRep_toMatrix_dualBasis {K G V ι : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
    (ρ : Representation K G V) (e : Basis ι K V) (g : G) :
    (contragredientRep ρ g).toMatrix e.dualBasis e.dualBasis =
      ((ρ g⁻¹).toMatrix e e)ᵀ := by
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply,
    e.dualBasis_repr, contragredientRep_apply, ← e.sum_repr (ρ g⁻¹ (e i)), map_sum]
  simp [Finsupp.single_apply]

end RationalTateAndContragredient

/-! ### 2. Poincaré–Weil Duality Pairing and Canonical `G_K`-Equivariant Isomorphism -/

section PoincareWeilPairing

/-- **Poincaré–Weil Duality Pairing on `H¹(X_{K̄}, ℚ_p) × V_p(J(X)) → ℚ_p`**:
packages finite-dimensional `ℚ_[p]`-vector spaces `H1` (`H¹(X_{K̄}, ℚ_p)`) and `VpJ`
(`V_p(J(X)) ≃ H¹(X_{K̄}, ℚ_p(1))`) with `G`-representations `ρH1` and `ρVpJ`, together with a
two-sided nondegenerate `G`-invariant `ℚ_[p]`-bilinear pairing `H1 × VpJ → ℚ_[p]`. -/
structure CurvePoincareWeilPairing (p : ℕ) [Fact p.Prime] {G : Type*} [Group G]
    (H1 VpJ : Type*) [AddCommGroup H1] [Module ℚ_[p] H1]
    [AddCommGroup VpJ] [Module ℚ_[p] VpJ]
    (ρH1 : Representation ℚ_[p] G H1) (ρVpJ : Representation ℚ_[p] G VpJ) where
  /-- Finite-dimensionality of `H¹(X_{K̄}, ℚ_p)` over `ℚ_[p]`. -/
  finH1 : FiniteDimensional ℚ_[p] H1
  /-- Finite-dimensionality of `V_p(J(X))` over `ℚ_[p]`. -/
  finVpJ : FiniteDimensional ℚ_[p] VpJ
  /-- Canonical bilinear pairing `⟨·, ·⟩ : H¹(X_{K̄}, ℚ_p) × V_p(J(X)) → ℚ_[p]`. -/
  pairing : H1 →ₗ[ℚ_[p]] VpJ →ₗ[ℚ_[p]] ℚ_[p]
  /-- Left nondegeneracy: `⟨x, y⟩ = 0` for all `y` forces `x = 0`. -/
  nondeg_left : ∀ x : H1, (∀ y : VpJ, pairing x y = 0) → x = 0
  /-- Right nondegeneracy: `⟨x, y⟩ = 0` for all `x` forces `y = 0`. -/
  nondeg_right : ∀ y : VpJ, (∀ x : H1, pairing x y = 0) → y = 0
  /-- `G`-invariance: `⟨g · x, g · y⟩ = ⟨x, y⟩`. -/
  galois_invariant : ∀ (g : G) (x : H1) (y : VpJ), pairing (ρH1 g x) (ρVpJ g y) = pairing x y

namespace CurvePoincareWeilPairing

variable {p : ℕ} [Fact p.Prime] {G H1 VpJ : Type*} [Group G]
  [AddCommGroup H1] [Module ℚ_[p] H1] [AddCommGroup VpJ] [Module ℚ_[p] VpJ]
  {ρH1 : Representation ℚ_[p] G H1} {ρVpJ : Representation ℚ_[p] G VpJ}

/-- Injectivity of the left transpose `H1 →ₗ[ℚ_p] Dual ℚ_p VpJ`. -/
theorem injective_pairing (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ) :
    Function.Injective P.pairing := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  exact P.nondeg_left x fun y ↦ congrArg (fun f : Module.Dual ℚ_[p] VpJ ↦ f y) hx

/-- Injectivity of the right transpose `VpJ →ₗ[ℚ_p] Dual ℚ_p H1`. -/
theorem injective_pairing_flip (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ) :
    Function.Injective P.pairing.flip := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  exact P.nondeg_right y fun x ↦ congrArg (fun f : Module.Dual ℚ_[p] H1 ↦ f x) hy

/-- **Dimension Equality under Poincaré–Weil Duality**: `dim_{ℚ_p} H¹ = dim_{ℚ_p} V_p(J)`. -/
theorem finrank_eq (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ) :
    Module.finrank ℚ_[p] H1 = Module.finrank ℚ_[p] VpJ := by
  have := P.finH1
  have := P.finVpJ
  have hle1 : Module.finrank ℚ_[p] H1 ≤ Module.finrank ℚ_[p] VpJ := by
    calc Module.finrank ℚ_[p] H1
        ≤ Module.finrank ℚ_[p] (Module.Dual ℚ_[p] VpJ) :=
          LinearMap.finrank_le_finrank_of_injective P.injective_pairing
      _ = Module.finrank ℚ_[p] VpJ := Subspace.dual_finrank_eq
  have hle2 : Module.finrank ℚ_[p] VpJ ≤ Module.finrank ℚ_[p] H1 := by
    calc Module.finrank ℚ_[p] VpJ
        ≤ Module.finrank ℚ_[p] (Module.Dual ℚ_[p] H1) :=
          LinearMap.finrank_le_finrank_of_injective P.injective_pairing_flip
      _ = Module.finrank ℚ_[p] H1 := Subspace.dual_finrank_eq
  exact le_antisymm hle1 hle2

/-- **Canonical Poincaré–Weil Duality Isomorphism `H¹(X_{K̄}, ℚ_p) ≃ₗ[ℚ_p] Dual ℚ_p (V_p(J))`**.
-/
def dualityEquiv (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ) :
    H1 ≃ₗ[ℚ_[p]] Module.Dual ℚ_[p] VpJ := by
  have : FiniteDimensional ℚ_[p] H1 := P.finH1
  have : FiniteDimensional ℚ_[p] VpJ := P.finVpJ
  have hdim : Module.finrank ℚ_[p] H1 = Module.finrank ℚ_[p] (Module.Dual ℚ_[p] VpJ) :=
    P.finrank_eq.trans Subspace.dual_finrank_eq.symm
  have hsurj : Function.Surjective P.pairing :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp P.injective_pairing
  exact LinearEquiv.ofBijective P.pairing ⟨P.injective_pairing, hsurj⟩

/-- Evaluation formula `P.dualityEquiv x y = P.pairing x y`. -/
@[simp]
theorem dualityEquiv_apply (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ) (x : H1) (y : VpJ) :
    P.dualityEquiv x y = P.pairing x y := by rfl

/-- Right Poincaré–Weil duality isomorphism `V_p(J) ≃ₗ[ℚ_p] Hom_{ℚ_p}(H¹(X_{K̄}, ℚ_p), ℚ_p)`. -/
def rightDualityEquiv (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ) :
    VpJ ≃ₗ[ℚ_[p]] Module.Dual ℚ_[p] H1 := by
  have : FiniteDimensional ℚ_[p] H1 := P.finH1
  have : FiniteDimensional ℚ_[p] VpJ := P.finVpJ
  have hdim : Module.finrank ℚ_[p] VpJ = Module.finrank ℚ_[p] (Module.Dual ℚ_[p] H1) :=
    P.finrank_eq.symm.trans Subspace.dual_finrank_eq.symm
  have hsurj : Function.Surjective P.pairing.flip :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp P.injective_pairing_flip
  exact LinearEquiv.ofBijective P.pairing.flip ⟨P.injective_pairing_flip, hsurj⟩

/-- Evaluation formula `P.rightDualityEquiv y x = P.pairing x y`. -/
@[simp]
theorem rightDualityEquiv_apply (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ)
    (y : VpJ) (x : H1) :
    P.rightDualityEquiv y x = P.pairing x y := by rfl

/-- **`G_K`-Equivariance of the Canonical Poincaré–Weil Duality Isomorphism**:
`P.dualityEquiv (ρH1 g x) = contragredientRep ρVpJ g (P.dualityEquiv x)`. -/
theorem dualityEquiv_equivariant (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ)
    (g : G) (x : H1) :
    P.dualityEquiv (ρH1 g x) = contragredientRep ρVpJ g (P.dualityEquiv x) := by
  ext y
  rw [dualityEquiv_apply, contragredientRep_apply, dualityEquiv_apply]
  have hinv := P.galois_invariant g x (ρVpJ g⁻¹ y)
  have hcancel : ρVpJ g (ρVpJ g⁻¹ y) = y := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rw [hcancel] at hinv
  exact hinv

/-- Construct `CurvePoincareWeilPairing` directly from a pairing
`H¹(X_{K̄}, ℚ_p) × H¹(X_{K̄}, ℚ_p(1)) → ℚ_p` by transporting along the Kummer–Jacobian isomorphism
`kummerQpTwistEquivJacobianRationalTate`. -/
def ofKummerPairing {L : Type u} [Field L] [IsAlgClosed L]
    (X : Scheme.{u}) [X.Over (Spec (.of L))] [IsProper (X ↘ Spec (.of L))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [GeometricallyConnected (X ↘ Spec (.of L))] (hp : (p : L) ≠ 0)
    (h90 : EtaleH1Gm X ≃+ Additive (LineBundleClass X))
    {J : Type*} [AddCommGroup J]
    (eJ : LineBundleClass.picZeroOfHom (X ↘ Spec (.of L)) ≃+ J)
    {ρH1 : Representation ℚ_[p] G H1}
    {ρEt1 : Representation ℚ_[p] G (RationalEtaleH1ZpTwist p X)}
    {ρVpJ : Representation ℚ_[p] G (RationalTateModule p J)}
    (hKummer_eq : ∀ (g : G) (y : RationalEtaleH1ZpTwist p X),
      kummerQpTwistEquivJacobianRationalTate X p hp h90 eJ (ρEt1 g y) =
        ρVpJ g (kummerQpTwistEquivJacobianRationalTate X p hp h90 eJ y))
    (finH1 : FiniteDimensional ℚ_[p] H1)
    (finEt1 : FiniteDimensional ℚ_[p] (RationalEtaleH1ZpTwist p X))
    (cupPair : H1 →ₗ[ℚ_[p]] RationalEtaleH1ZpTwist p X →ₗ[ℚ_[p]] ℚ_[p])
    (hleft : ∀ x : H1, (∀ y : RationalEtaleH1ZpTwist p X, cupPair x y = 0) → x = 0)
    (hright : ∀ y : RationalEtaleH1ZpTwist p X, (∀ x : H1, cupPair x y = 0) → y = 0)
    (hgal : ∀ (g : G) (x : H1) (y : RationalEtaleH1ZpTwist p X),
      cupPair (ρH1 g x) (ρEt1 g y) = cupPair x y) :
    CurvePoincareWeilPairing p H1 (RationalTateModule p J) ρH1 ρVpJ :=
  let e := kummerQpTwistEquivJacobianRationalTate X p hp h90 eJ
  { finH1 := finH1
    finVpJ := Module.Finite.equiv e
    pairing :=
      { toFun x := (cupPair x).comp e.symm.toLinearMap
        map_add' x₁ x₂ := by
          ext y
          simp
        map_smul' c x := by
          ext y
          simp }
    nondeg_left x hx := hleft x fun y ↦ by
      have h := hx (e y)
      simpa using h
    nondeg_right y hy := by
      have h0 : e.symm y = 0 := hright (e.symm y) hy
      exact e.symm.injective (h0.trans (map_zero e.symm).symm)
    galois_invariant g x y := by
      change cupPair (ρH1 g x) (e.symm (ρVpJ g y)) = cupPair x (e.symm y)
      have hsymm : e.symm (ρVpJ g y) = ρEt1 g (e.symm y) := by
        apply e.injective
        rw [e.apply_symm_apply, hKummer_eq, e.apply_symm_apply]
      rw [hsymm, hgal] }

end CurvePoincareWeilPairing

/-- **Symplectic Weil Polarization Pairing `V_p(J) × V_p(J) → ℚ_p(1)`**:
packages a finite-dimensional `ℚ_[p]`-vector space `VpJ` with `G`-representation `ρVpJ`,
a cyclotomic character `χ : G →* ℤ_[p]ˣ`, and an alternating nondegenerate pairing
`weil : VpJ × VpJ → ℚ_[p]` satisfying `weil (g · u) (g · v) = χ(g) • weil u v`. -/
structure SymplecticWeilPairing (p : ℕ) [Fact p.Prime] {G : Type*} [Group G]
    (VpJ : Type*) [AddCommGroup VpJ] [Module ℚ_[p] VpJ]
    (ρVpJ : Representation ℚ_[p] G VpJ) (χ : G →* ℤ_[p]ˣ) where
  /-- Finite-dimensionality of `VpJ` over `ℚ_[p]`. -/
  finVpJ : FiniteDimensional ℚ_[p] VpJ
  /-- Alternating Weil pairing `⟨·, ·⟩_Weil : VpJ × VpJ → ℚ_[p]`. -/
  weil : VpJ →ₗ[ℚ_[p]] VpJ →ₗ[ℚ_[p]] ℚ_[p]
  /-- Alternating property `⟨u, u⟩_Weil = 0`. -/
  alt : ∀ u : VpJ, weil u u = 0
  /-- Left nondegeneracy. -/
  nondeg_left : ∀ u : VpJ, (∀ v : VpJ, weil u v = 0) → u = 0
  /-- Cyclotomic equivariance `⟨g · u, g · v⟩_Weil = χ(g) • ⟨u, v⟩_Weil`. -/
  weil_equivariant : ∀ (g : G) (u v : VpJ),
    weil (ρVpJ g u) (ρVpJ g v) = ((χ g : ℤ_[p]) : ℚ_[p]) * weil u v

namespace SymplecticWeilPairing

variable {p : ℕ} [Fact p.Prime] {G VpJ : Type*} [Group G]
  [AddCommGroup VpJ] [Module ℚ_[p] VpJ]
  {ρVpJ : Representation ℚ_[p] G VpJ} {χ : G →* ℤ_[p]ˣ}

/-- Skew-symmetry `⟨v, u⟩_Weil = -⟨u, v⟩_Weil` deduced from the alternating axiom. -/
theorem skew (W : SymplecticWeilPairing p VpJ ρVpJ χ) (u v : VpJ) :
    W.weil v u = -W.weil u v := by
  have h0 : W.weil (u + v) (u + v) = 0 := W.alt (u + v)
  simp only [map_add, LinearMap.add_apply, W.alt u, W.alt v, zero_add, add_zero] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- Right nondegeneracy of a symplectic Weil pairing, deduced from skew-symmetry and left
nondegeneracy. -/
theorem nondeg_right (W : SymplecticWeilPairing p VpJ ρVpJ χ) (v : VpJ)
    (hv : ∀ u : VpJ, W.weil u v = 0) : v = 0 :=
  W.nondeg_left v fun u ↦ by
    rw [W.skew u v, hv u, neg_zero]

/-- Twisted representation `V_p(J)(-1)` where `g` acts by `χ(g)⁻¹ • ρVpJ(g)`. -/
@[expose] def twistedRep (ρVpJ : Representation ℚ_[p] G VpJ) (χ : G →* ℤ_[p]ˣ) :
    Representation ℚ_[p] G VpJ where
  toFun g := ((χ g⁻¹ : ℤ_[p]) : ℚ_[p]) • ρVpJ g
  map_one' := by
    simp
  map_mul' g h := by
    ext v
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, map_mul, map_smul, smul_smul,
      _root_.mul_inv_rev, Units.val_mul, PadicInt.coe_mul, mul_comm]

/-- Untwisted `CurvePoincareWeilPairing` obtained from `SymplecticWeilPairing` on `V_p(J)(-1) ×
V_p(J) → ℚ_[p]`, yielding the canonical `G`-equivariant isomorphism
`V_p(J)(-1) ≃ₗ[ℚ_p] Hom_{ℚ_p}(V_p(J), ℚ_p)`. -/
@[expose] def toCurvePoincareWeilPairing (W : SymplecticWeilPairing p VpJ ρVpJ χ) :
    CurvePoincareWeilPairing p VpJ VpJ (twistedRep ρVpJ χ) ρVpJ where
  finH1 := W.finVpJ
  finVpJ := W.finVpJ
  pairing := W.weil
  nondeg_left := W.nondeg_left
  nondeg_right := W.nondeg_right
  galois_invariant g u v := by
    change W.weil (((χ g⁻¹ : ℤ_[p]) : ℚ_[p]) • ρVpJ g u) (ρVpJ g v) = W.weil u v
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, W.weil_equivariant, ← mul_assoc]
    have h1 : ((χ g⁻¹ : ℤ_[p]) : ℚ_[p]) * ((χ g : ℤ_[p]) : ℚ_[p]) = 1 := by
      rw [← PadicInt.coe_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
        PadicInt.coe_one]
    rw [h1, one_mul]

end SymplecticWeilPairing

/-- **Standard Genus-`g` Symplectic Curve Pairing** on `(Fin g → ℚ_[p]) × (Fin g → ℚ_[p])`
matching `EtalePoincareTrace.smoothCurvePoincare` (`∑ s, (a_s b'_s - b_s a'_s)`). -/
@[expose] def SymplecticWeilPairing.standardSymplecticPair (p g : ℕ) [Fact p.Prime] :
    ((Fin g → ℚ_[p]) × (Fin g → ℚ_[p])) →ₗ[ℚ_[p]]
      ((Fin g → ℚ_[p]) × (Fin g → ℚ_[p])) →ₗ[ℚ_[p]] ℚ_[p] where
  toFun x :=
    { toFun y := ∑ s : Fin g, (x.1 s * y.2 s - x.2 s * y.1 s)
      map_add' y₁ y₂ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        ring
      map_smul' c y := by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        ring }
  map_add' x₁ x₂ := by
    apply LinearMap.ext
    intro y
    change (∑ s : Fin g, ((x₁.1 s + x₂.1 s) * y.2 s - (x₁.2 s + x₂.2 s) * y.1 s)) =
      (∑ s : Fin g, (x₁.1 s * y.2 s - x₁.2 s * y.1 s)) +
        ∑ s : Fin g, (x₂.1 s * y.2 s - x₂.2 s * y.1 s)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    change (∑ s : Fin g, ((c * x.1 s) * y.2 s - (c * x.2 s) * y.1 s)) =
      c * ∑ s : Fin g, (x.1 s * y.2 s - x.2 s * y.1 s)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring

/-- The standard genus-`g` symplectic form is alternating and nondegenerate, furnishing a
canonical `SymplecticWeilPairing` for the trivial action (and matching
`EtalePoincareTrace.smoothCurvePoincare`). -/
@[expose] def SymplecticWeilPairing.standardGenusSymplecticPairing (p g : ℕ) [Fact p.Prime] :
    SymplecticWeilPairing p ((Fin g → ℚ_[p]) × (Fin g → ℚ_[p]))
      (Representation.trivial ℚ_[p] PUnit _) 1 where
  finVpJ := inferInstance
  weil := SymplecticWeilPairing.standardSymplecticPair p g
  alt u := by
    change ∑ s : Fin g, (u.1 s * u.2 s - u.2 s * u.1 s) = 0
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    ring
  nondeg_left u hu := by
    ext s
    · classical
      let e : Fin g → ℚ_[p] := Pi.single s (1 : ℚ_[p])
      have h := hu (0, e)
      change ∑ t : Fin g, (u.1 t * e t - u.2 t * 0) = 0 at h
      simp only [mul_zero, sub_zero] at h
      rw [Fintype.sum_eq_single s (fun t ht ↦ by simp [e, Pi.single_eq_of_ne ht])] at h
      simpa [e] using h
    · classical
      let e : Fin g → ℚ_[p] := Pi.single s (1 : ℚ_[p])
      have h := hu (e, 0)
      change ∑ t : Fin g, (u.1 t * 0 - u.2 t * e t) = 0 at h
      simp only [mul_zero, zero_sub, Finset.sum_neg_distrib, neg_eq_zero] at h
      rw [Fintype.sum_eq_single s (fun t ht ↦ by simp [e, Pi.single_eq_of_ne ht])] at h
      simpa [e] using h
  weil_equivariant _ u v := by
    simp

section EllipticWeil

attribute [local instance 10] Classical.propDecidable

private def ellipticWeilInt {K L : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    (W : WeierstrassCurve K) [W.IsElliptic] (p : ℕ) [Fact p.Prime] (hp : (p : L) ≠ 0)
    (eT : PadicTateTwist p L ≃ₗ[ℤ_[p]] ℤ_[p]) :
    TateModule p (W.baseChange L).toAffine.Point →ₗ[ℤ_[p]]
      TateModule p (W.baseChange L).toAffine.Point →ₗ[ℤ_[p]] ℤ_[p] where
  toFun x := eT.toLinearMap.comp ((W.baseChange L).tateModuleWeilPairing hp x)
  map_add' x₁ x₂ := by
    ext y
    simp
  map_smul' r x := by
    ext y
    simp

private def ellipticWeilInner {K L : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    (W : WeierstrassCurve K) [W.IsElliptic] (p : ℕ) [Fact p.Prime] (hp : (p : L) ≠ 0)
    (eT : PadicTateTwist p L ≃ₗ[ℤ_[p]] ℤ_[p])
    (x : TateModule p (W.baseChange L).toAffine.Point) :
    RationalTateModule p (W.baseChange L).toAffine.Point →ₗ[ℚ_[p]] ℚ_[p] :=
  AlgebraTensorModule.lift
    { toFun q₂ :=
        { toFun y := q₂ * (ellipticWeilInt W p hp eT x y : ℚ_[p])
          map_add' y₁ y₂ := by simp [mul_add]
          map_smul' r y := by
            rw [RingHom.id_apply, map_smul, smul_eq_mul, PadicInt.coe_mul, Algebra.smul_def,
              mul_left_comm]
            rfl }
      map_add' q₂ q₂' := by
        apply LinearMap.ext
        intro y
        simp [add_mul]
      map_smul' c q₂ := by
        apply LinearMap.ext
        intro y
        simp [smul_eq_mul, mul_assoc] }

private theorem ellipticWeilInner_tmul {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] (W : WeierstrassCurve K) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (hp : (p : L) ≠ 0) (eT : PadicTateTwist p L ≃ₗ[ℤ_[p]] ℤ_[p])
    (x : TateModule p (W.baseChange L).toAffine.Point) (q₂ : ℚ_[p])
    (y : TateModule p (W.baseChange L).toAffine.Point) :
    ellipticWeilInner W p hp eT x (q₂ ⊗ₜ[ℤ_[p]] y) =
      q₂ * (ellipticWeilInt W p hp eT x y : ℚ_[p]) := by
  rfl

private def ellipticWeilBilinear {K L : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    (W : WeierstrassCurve K) [W.IsElliptic] (p : ℕ) [Fact p.Prime] (hp : (p : L) ≠ 0)
    (eT : PadicTateTwist p L ≃ₗ[ℤ_[p]] ℤ_[p]) :
    RationalTateModule p (W.baseChange L).toAffine.Point →ₗ[ℚ_[p]]
      RationalTateModule p (W.baseChange L).toAffine.Point →ₗ[ℚ_[p]] ℚ_[p] :=
  AlgebraTensorModule.lift
    { toFun q₁ :=
        { toFun x := q₁ • ellipticWeilInner W p hp eT x
          map_add' x₁ x₂ := by
            apply LinearMap.ext
            intro y
            induction y using TensorProduct.inductionOn with
            | tmul q₂ y =>
              simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
                ellipticWeilInner_tmul, map_add, PadicInt.coe_add]
              ring
            | add y₁ y₂ h₁ h₂ =>
              simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add] at h₁ h₂ ⊢
              linear_combination h₁ + h₂
          map_smul' r x := by
            apply LinearMap.ext
            intro y
            induction y using TensorProduct.inductionOn with
            | tmul q₂ y =>
              simp only [LinearMap.smul_apply, smul_eq_mul, ellipticWeilInner_tmul, map_smul,
                Algebra.smul_def, PadicInt.coe_mul, RingHom.id_apply]
              change q₁ * (q₂ * ((r : ℚ_[p]) * (ellipticWeilInt W p hp eT x y : ℚ_[p]))) =
                (r : ℚ_[p]) * (q₁ * (q₂ * (ellipticWeilInt W p hp eT x y : ℚ_[p])))
              ring
            | add y₁ y₂ h₁ h₂ =>
              simp only [LinearMap.smul_apply, map_add] at h₁ h₂ ⊢
              linear_combination h₁ + h₂ }
      map_add' q₁ q₁' := by
        apply LinearMap.ext
        intro x
        apply LinearMap.ext
        intro y
        simp [add_smul]
      map_smul' c q₁ := by
        apply LinearMap.ext
        intro x
        apply LinearMap.ext
        intro y
        simp [mul_smul] }

private theorem ellipticWeilBilinear_tmul {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] (W : WeierstrassCurve K) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (hp : (p : L) ≠ 0) (eT : PadicTateTwist p L ≃ₗ[ℤ_[p]] ℤ_[p])
    (q₁ q₂ : ℚ_[p]) (x y : TateModule p (W.baseChange L).toAffine.Point) :
    ellipticWeilBilinear W p hp eT (q₁ ⊗ₜ x) (q₂ ⊗ₜ y) =
      q₁ * q₂ * (ellipticWeilInt W p hp eT x y : ℚ_[p]) := by
  change q₁ * (q₂ * (ellipticWeilInt W p hp eT x y : ℚ_[p])) =
    q₁ * q₂ * (ellipticWeilInt W p hp eT x y : ℚ_[p])
  ring

private theorem ellipticWeilBilinear_alt {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] (W : WeierstrassCurve K) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (hp : (p : L) ≠ 0) (eT : PadicTateTwist p L ≃ₗ[ℤ_[p]] ℤ_[p])
    (u : RationalTateModule p (W.baseChange L).toAffine.Point) :
    ellipticWeilBilinear W p hp eT u u = 0 := by
  let WL := W.baseChange L
  have : WL.IsElliptic := inferInstance
  induction u using TensorProduct.inductionOn with
  | tmul q x =>
    rw [ellipticWeilBilinear_tmul]
    have h0 : ellipticWeilInt W p hp eT x x = 0 := by
      change eT (WL.tateModuleWeilPairing hp x x) = 0
      rw [WL.tateModuleWeilPairing_self hp x, map_zero]
    simp [h0]
  | add u₁ u₂ h₁ h₂ =>
    have hskew : ∀ a b : RationalTateModule p WL.toAffine.Point,
        ellipticWeilBilinear W p hp eT a b + ellipticWeilBilinear W p hp eT b a = 0 := by
      intro a b
      induction a using TensorProduct.inductionOn with
      | tmul q₁ x =>
        induction b using TensorProduct.inductionOn with
        | tmul q₂ y =>
          rw [ellipticWeilBilinear_tmul, ellipticWeilBilinear_tmul]
          have hneg : ellipticWeilInt W p hp eT y x = -ellipticWeilInt W p hp eT x y := by
            change eT (WL.tateModuleWeilPairing hp y x) = -eT (WL.tateModuleWeilPairing hp x y)
            rw [← map_neg, WL.neg_tateModuleWeilPairing hp x y]
          rw [hneg, PadicInt.coe_neg]
          ring
        | add b₁ b₂ hb₁ hb₂ =>
          rw [map_add, map_add, LinearMap.add_apply]
          linear_combination hb₁ + hb₂
      | add a₁ a₂ ha₁ ha₂ =>
        rw [map_add, LinearMap.add_apply, map_add]
        linear_combination ha₁ + ha₂
    simp only [map_add, LinearMap.add_apply, h₁, h₂, zero_add, add_zero]
    exact hskew u₂ u₁

private theorem ellipticWeilBilinear_nondeg_left {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] (W : WeierstrassCurve K) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (hp : (p : L) ≠ 0) (eT : PadicTateTwist p L ≃ₗ[ℤ_[p]] ℤ_[p])
    (u : RationalTateModule p (W.baseChange L).toAffine.Point)
    (hu : ∀ v : RationalTateModule p (W.baseChange L).toAffine.Point,
      ellipticWeilBilinear W p hp eT u v = 0) : u = 0 := by
  let WL := W.baseChange L
  have : WL.IsElliptic := inferInstance
  obtain ⟨n, x, hx⟩ : ∃ (n : ℕ) (x : TateModule p WL.toAffine.Point),
      ((p : ℚ_[p]) ^ n) • u = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] x := by
    clear hu
    induction u using TensorProduct.inductionOn with
    | tmul q x =>
      obtain ⟨a, b, hb_ne, rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[p]) q
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb_ne
      obtain ⟨n, u_unit, hb_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0
        (PadicInt.prime_p (p := p)).irreducible
      refine ⟨n, (↑u_unit⁻¹ * a) • x, ?_⟩
      have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      have hu_ne : (u_unit : ℚ_[p]) ≠ 0 :=
        (PadicInt.coe_eq_zero.not.mpr u_unit.ne_zero)
      have hb_rat : (b : ℚ_[p]) = (u_unit : ℚ_[p]) * (p : ℚ_[p]) ^ n := by
        have := congrArg (algebraMap ℤ_[p] ℚ_[p]) hb_eq
        simpa using this
      have hmul : (p : ℚ_[p]) ^ n * ((a : ℚ_[p]) / (b : ℚ_[p])) =
          ((↑u_unit⁻¹ : ℤ_[p]) : ℚ_[p]) * (a : ℚ_[p]) := by
        rw [hb_rat]
        have hinv : ((↑u_unit⁻¹ : ℤ_[p]) : ℚ_[p]) * (u_unit : ℚ_[p]) = 1 := by
          rw [← PadicInt.coe_mul, Units.inv_mul, PadicInt.coe_one]
        field_simp [hp_ne, hu_ne]
        linear_combination (a : ℚ_[p]) * hinv.symm
      rw [TensorProduct.smul_tmul', smul_eq_mul, ← TensorProduct.smul_tmul, Algebra.smul_def,
        mul_one]
      change ((p : ℚ_[p]) ^ n * ((a : ℚ_[p]) / (b : ℚ_[p]))) ⊗ₜ[ℤ_[p]] x =
        (((↑u_unit⁻¹ * a : ℤ_[p]) : ℚ_[p])) ⊗ₜ[ℤ_[p]] x
      rw [PadicInt.coe_mul, hmul]
    | add u₁ u₂ ih₁ ih₂ =>
      obtain ⟨n₁, x₁, hx₁⟩ := ih₁
      obtain ⟨n₂, x₂, hx₂⟩ := ih₂
      refine ⟨n₁ + n₂, (p ^ n₂ : ℤ_[p]) • x₁ + (p ^ n₁ : ℤ_[p]) • x₂, ?_⟩
      rw [smul_add, pow_add, mul_smul, mul_smul,
        smul_comm ((p : ℚ_[p]) ^ n₁) ((p : ℚ_[p]) ^ n₂) u₁, hx₁, hx₂, TensorProduct.tmul_add]
      have hscale (k : ℕ) (z : TateModule p WL.toAffine.Point) :
          ((p : ℚ_[p]) ^ k) • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] z) =
            (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] ((p ^ k : ℤ_[p]) • z) := by
        rw [TensorProduct.smul_tmul', ← TensorProduct.smul_tmul, smul_eq_mul, mul_one,
          Algebra.smul_def, mul_one]
        simp
      rw [hscale, hscale]
  have hx0 : x = 0 := by
    refine WL.tateModuleWeilPairing_nondegenerate hp fun y ↦ ?_
    apply eT.injective
    rw [map_zero]
    apply PadicInt.coe_inj.mp
    rw [PadicInt.coe_zero]
    have hy := hu ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] y)
    have hmul := congrArg (((p : ℚ_[p]) ^ n) * ·) hy
    rw [mul_zero, ← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, hx,
      ellipticWeilBilinear_tmul, one_mul, one_mul] at hmul
    exact hmul
  rw [hx0, TensorProduct.tmul_zero] at hx
  have hpn_ne : (p : ℚ_[p]) ^ n ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  exact (smul_eq_zero.mp hx).resolve_left hpn_ne

private theorem ellipticWeilBilinear_equivariant {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] (W : WeierstrassCurve K) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (hp : (p : L) ≠ 0) (eT : PadicTateTwist p L ≃ₗ[ℤ_[p]] ℤ_[p]) (σ : L ≃ₐ[K] L)
    (u v : RationalTateModule p (W.baseChange L).toAffine.Point) :
    ellipticWeilBilinear W p hp eT
        ((W.tateModuleGaloisRepresentation p σ).baseChange ℚ_[p] u)
        ((W.tateModuleGaloisRepresentation p σ).baseChange ℚ_[p] v) =
      ((cyclotomicCharacter L p (MulSemiringAction.toRingAut (L ≃ₐ[K] L) L σ) : ℤ_[p]) :
        ℚ_[p]) * ellipticWeilBilinear W p hp eT u v := by
  let WL := W.baseChange L
  have : WL.IsElliptic := inferInstance
  induction u using TensorProduct.inductionOn with
  | tmul q₁ x =>
    induction v using TensorProduct.inductionOn with
    | tmul q₂ y =>
      have hgal := W.tateModuleWeilPairing_galoisRepresentation hp σ x y
      have heT_gal : ellipticWeilInt W p hp eT (W.tateModuleGaloisRepresentation p σ x)
          (W.tateModuleGaloisRepresentation p σ y) =
          (cyclotomicCharacter L p σ.toRingEquiv : ℤ_[p]) * ellipticWeilInt W p hp eT x y := by
        change eT (WL.tateModuleWeilPairing hp (W.tateModuleGaloisRepresentation p σ x)
          (W.tateModuleGaloisRepresentation p σ y)) = _
        rw [hgal, PadicTateTwist.galoisRepresentation_apply_eq_smul, map_smul, smul_eq_mul]
        rfl
      have hσ_aut : MulSemiringAction.toRingAut (L ≃ₐ[K] L) L σ = σ.toRingEquiv :=
        RingEquiv.ext fun _ ↦ rfl
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, ellipticWeilBilinear_tmul,
        ellipticWeilBilinear_tmul, hσ_aut, heT_gal, PadicInt.coe_mul]
      ring
    | add v₁ v₂ h₁ h₂ =>
      simp only [map_add, mul_add, h₁, h₂]
  | add u₁ u₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, mul_add, h₁, h₂]

/-- **Elliptic-Curve `ℚ_[p]`-Linear Symplectic Weil Pairing from `TauCeti`**:
for any elliptic curve `W / K` over an algebraically closed field `L / K` with `(p : L) ≠ 0`,
extending `WeierstrassCurve.tateModuleWeilPairing` to `V_p(W) = ℚ_[p] ⊗_{ℤ_[p]} T_p(W)` along any
trivialization `eT : PadicTateTwist p L ≃ₗ[ℤ_[p]] ℤ_[p]` yields a genuine alternating,
nondegenerate, cyclotomic-equivariant `SymplecticWeilPairing`. -/
def ellipticSymplecticWeilPairing {K L : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    (W : WeierstrassCurve K) [W.IsElliptic] (p : ℕ) [Fact p.Prime] (hp : (p : L) ≠ 0)
    (eT : PadicTateTwist p L ≃ₗ[ℤ_[p]] ℤ_[p]) :
    SymplecticWeilPairing p (RationalTateModule p (W.baseChange L).toAffine.Point)
      { toFun σ :=
          ((W.tateModuleGaloisRepresentation p σ).baseChange ℚ_[p])
        map_one' := by
          ext x
          simp
        map_mul' σ τ := by
          ext x
          simp [map_mul] }
      ((cyclotomicCharacter L p).comp (MulSemiringAction.toRingAut (L ≃ₐ[K] L) L)) where
  finVpJ := by
    have : Module.Finite ℤ_[p] (TateModule p (W.baseChange L).toAffine.Point) :=
      (W.baseChange L).finite_tateModule hp
    exact inferInstance
  weil := ellipticWeilBilinear W p hp eT
  alt := ellipticWeilBilinear_alt W p hp eT
  nondeg_left := ellipticWeilBilinear_nondeg_left W p hp eT
  weil_equivariant := ellipticWeilBilinear_equivariant W p hp eT

end EllipticWeil

end PoincareWeilPairing

/-! ### 3. Crystallinity and Hodge–Tate Weight Duality Across Poincaré–Weil Pairings -/


/-! ### 4. Poincaré Adjoint, Rosati Involution, and Hecke Correspondence Transpose Compatibility -/

section RosatiAndHeckeTranspose

variable {p : ℕ} [Fact p.Prime] {G H1 VpJ : Type*} [Group G]
  [AddCommGroup H1] [Module ℚ_[p] H1] [AddCommGroup VpJ] [Module ℚ_[p] VpJ]
  {ρH1 : Representation ℚ_[p] G H1} {ρVpJ : Representation ℚ_[p] G VpJ}

namespace CurvePoincareWeilPairing

/-- **Poincaré-adjoint operator on `H¹`** attached to `T : End_{ℚ_p}(V_p(J))`, characterized by
`⟨T^{PD} x, y⟩ = ⟨x, T y⟩`. -/
def adjointOfJac (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ)
    (T : Module.End ℚ_[p] VpJ) : Module.End ℚ_[p] H1 :=
  P.dualityEquiv.symm.toLinearMap.comp (T.dualMap.comp P.dualityEquiv.toLinearMap)

/-- **Adjointness identity**: `⟨adjointOfJac T x, y⟩ = ⟨x, T y⟩`. -/
@[simp]
theorem pairing_adjointOfJac (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ)
    (T : Module.End ℚ_[p] VpJ) (x : H1) (y : VpJ) :
    P.pairing (P.adjointOfJac T x) y = P.pairing x (T y) := by
  change P.dualityEquiv (P.adjointOfJac T x) y = P.pairing x (T y)
  simp [adjointOfJac]

/-- Uniqueness of the Poincaré-adjoint operator `adjointOfJac`. -/
theorem adjointOfJac_unique (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ)
    (T : Module.End ℚ_[p] VpJ) (S : Module.End ℚ_[p] H1)
    (hS : ∀ (x : H1) (y : VpJ), P.pairing (S x) y = P.pairing x (T y)) :
    S = P.adjointOfJac T := by
  ext x
  apply sub_eq_zero.mp
  apply P.nondeg_left
  intro y
  rw [map_sub, LinearMap.sub_apply, hS x y, P.pairing_adjointOfJac T x y, sub_self]

/-- **Transpose intertwining under `dualityEquiv`**:
`P.dualityEquiv (P.adjointOfJac T x) = T.dualMap (P.dualityEquiv x)`. -/
@[simp]
theorem dualityEquiv_adjointOfJac (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ)
    (T : Module.End ℚ_[p] VpJ) (x : H1) :
    P.dualityEquiv (P.adjointOfJac T x) = T.dualMap (P.dualityEquiv x) := by
  simp [adjointOfJac]

/-- Anti-multiplicativity of `adjointOfJac`: `(T₁ * T₂)^{PD} = T₂^{PD} * T₁^{PD}`. -/
theorem adjointOfJac_mul (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ)
    (T₁ T₂ : Module.End ℚ_[p] VpJ) :
    P.adjointOfJac (T₁ * T₂) = P.adjointOfJac T₂ * P.adjointOfJac T₁ := by
  refine (P.adjointOfJac_unique (T₁ * T₂) (P.adjointOfJac T₂ * P.adjointOfJac T₁) fun x y ↦ ?_).symm
  rw [mul_apply_eq_comp, P.pairing_adjointOfJac, P.pairing_adjointOfJac, mul_apply_eq_comp]

/-- `adjointOfJac` sends `1` to `1`. -/
@[simp]
theorem adjointOfJac_one (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ) :
    P.adjointOfJac 1 = 1 :=
  (P.adjointOfJac_unique 1 1 fun _ _ ↦ rfl).symm

/-- `adjointOfJac` is `ℚ_[p]`-linear. -/
theorem adjointOfJac_add (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ)
    (T₁ T₂ : Module.End ℚ_[p] VpJ) :
    P.adjointOfJac (T₁ + T₂) = P.adjointOfJac T₁ + P.adjointOfJac T₂ := by
  refine (P.adjointOfJac_unique (T₁ + T₂) (P.adjointOfJac T₁ + P.adjointOfJac T₂) fun x y ↦ ?_).symm
  simp only [LinearMap.add_apply, map_add, P.pairing_adjointOfJac]

/-- `adjointOfJac` preserves scalar multiplication. -/
theorem adjointOfJac_smul (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ)
    (c : ℚ_[p]) (T : Module.End ℚ_[p] VpJ) :
    P.adjointOfJac (c • T) = c • P.adjointOfJac T := by
  refine (P.adjointOfJac_unique (c • T) (c • P.adjointOfJac T) fun x y ↦ ?_).symm
  simp only [LinearMap.smul_apply, map_smul, P.pairing_adjointOfJac]

/-- Inverse Poincaré-adjoint operator on `V_p(J)` attached to `S : End_{ℚ_p}(H¹)`. -/
def adjointOfCohom (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ)
    (S : Module.End ℚ_[p] H1) : Module.End ℚ_[p] VpJ :=
  P.rightDualityEquiv.symm.toLinearMap.comp (S.dualMap.comp P.rightDualityEquiv.toLinearMap)

/-- Adjointness identity for `adjointOfCohom`: `⟨S x, y⟩ = ⟨x, adjointOfCohom S y⟩`. -/
@[simp]
theorem pairing_adjointOfCohom (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ)
    (S : Module.End ℚ_[p] H1) (x : H1) (y : VpJ) :
    P.pairing x (P.adjointOfCohom S y) = P.pairing (S x) y := by
  change P.rightDualityEquiv (P.adjointOfCohom S y) x = P.pairing (S x) y
  simp [adjointOfCohom]

/-- Left/right inverse identities between `adjointOfJac` and `adjointOfCohom`. -/
theorem adjointOfJac_adjointOfCohom (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ)
    (S : Module.End ℚ_[p] H1) :
    P.adjointOfJac (P.adjointOfCohom S) = S := by
  refine (P.adjointOfJac_unique (P.adjointOfCohom S) S fun x y ↦ ?_).symm
  exact (P.pairing_adjointOfCohom S x y).symm

/-- Right inverse identity `adjointOfCohom (adjointOfJac T) = T`. -/
theorem adjointOfCohom_adjointOfJac (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ)
    (T : Module.End ℚ_[p] VpJ) :
    P.adjointOfCohom (P.adjointOfJac T) = T := by
  ext y
  apply sub_eq_zero.mp
  apply P.nondeg_right
  intro x
  rw [map_sub, P.pairing_adjointOfCohom, P.pairing_adjointOfJac, sub_self]

/-- **Galois-equivariance preservation**: if `T` commutes with `ρVpJ`, then `adjointOfJac T`
commutes with `ρH1`. -/
theorem adjointOfJac_comm_galois (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ)
    (T : Module.End ℚ_[p] VpJ) (hT : ∀ (g : G) (y : VpJ), T (ρVpJ g y) = ρVpJ g (T y))
    (g : G) (x : H1) :
    P.adjointOfJac T (ρH1 g x) = ρH1 g (P.adjointOfJac T x) := by
  apply sub_eq_zero.mp
  apply P.nondeg_left
  intro y
  rw [map_sub, LinearMap.sub_apply, P.pairing_adjointOfJac]
  have h1 : P.pairing (ρH1 g (P.adjointOfJac T x)) y =
      P.pairing (P.adjointOfJac T x) (ρVpJ g⁻¹ y) := by
    have hinv := P.galois_invariant g (P.adjointOfJac T x) (ρVpJ g⁻¹ y)
    have hcancel : ρVpJ g (ρVpJ g⁻¹ y) = y := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    rwa [hcancel] at hinv
  have h2 : P.pairing (ρH1 g x) (T y) = P.pairing x (ρVpJ g⁻¹ (T y)) := by
    have hinv := P.galois_invariant g x (ρVpJ g⁻¹ (T y))
    have hcancel : ρVpJ g (ρVpJ g⁻¹ (T y)) = T y := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    rwa [hcancel] at hinv
  rw [h1, h2, P.pairing_adjointOfJac, hT g⁻¹ y, sub_self]

end CurvePoincareWeilPairing

namespace SymplecticWeilPairing

variable {χ : G →* ℤ_[p]ˣ}

/-- **Rosati Involution `f†`** attached to a symplectic Weil polarization pairing `W`:
characterized uniquely by `⟨f u, v⟩_Weil = ⟨u, f† v⟩_Weil`. -/
def rosati (W : SymplecticWeilPairing p VpJ ρVpJ χ) (f : Module.End ℚ_[p] VpJ) :
    Module.End ℚ_[p] VpJ :=
  W.toCurvePoincareWeilPairing.adjointOfCohom f

/-- **Characterization of the Rosati involution**: `⟨f u, v⟩_Weil = ⟨u, f† v⟩_Weil`. -/
@[simp]
theorem weil_rosati (W : SymplecticWeilPairing p VpJ ρVpJ χ)
    (f : Module.End ℚ_[p] VpJ) (u v : VpJ) :
    W.weil u (W.rosati f v) = W.weil (f u) v :=
  W.toCurvePoincareWeilPairing.pairing_adjointOfCohom f u v

/-- Uniqueness of the Rosati adjoint. -/
theorem rosati_unique (W : SymplecticWeilPairing p VpJ ρVpJ χ)
    (f g : Module.End ℚ_[p] VpJ)
    (hg : ∀ u v : VpJ, W.weil u (g v) = W.weil (f u) v) :
    g = W.rosati f := by
  ext v
  apply sub_eq_zero.mp
  apply W.nondeg_right
  intro u
  rw [map_sub, hg u v, W.weil_rosati f u v, sub_self]

/-- The Rosati involution fixes `1`. -/
@[simp]
theorem rosati_one (W : SymplecticWeilPairing p VpJ ρVpJ χ) :
    W.rosati 1 = 1 :=
  (W.rosati_unique 1 1 fun _ _ ↦ rfl).symm

/-- **Anti-multiplicativity of the Rosati involution**: `(f * g)† = g† * f†`. -/
theorem rosati_mul (W : SymplecticWeilPairing p VpJ ρVpJ χ)
    (f g : Module.End ℚ_[p] VpJ) :
    W.rosati (f * g) = W.rosati g * W.rosati f := by
  refine (W.rosati_unique (f * g) (W.rosati g * W.rosati f) fun u v ↦ ?_).symm
  rw [mul_apply_eq_comp, W.weil_rosati, W.weil_rosati, mul_apply_eq_comp]

/-- **Involutivity of the Rosati involution**: `(f†)† = f`. -/
@[simp]
theorem rosati_rosati (W : SymplecticWeilPairing p VpJ ρVpJ χ)
    (f : Module.End ℚ_[p] VpJ) :
    W.rosati (W.rosati f) = f := by
  refine (W.rosati_unique (W.rosati f) f fun u v ↦ ?_).symm
  rw [W.skew (f v) u, W.skew v (W.rosati f u), W.weil_rosati]

/-- Additivity of the Rosati involution. -/
theorem rosati_add (W : SymplecticWeilPairing p VpJ ρVpJ χ)
    (f g : Module.End ℚ_[p] VpJ) :
    W.rosati (f + g) = W.rosati f + W.rosati g := by
  refine (W.rosati_unique (f + g) (W.rosati f + W.rosati g) fun u v ↦ ?_).symm
  simp only [LinearMap.add_apply, map_add, W.weil_rosati]

/-- `ℚ_[p]`-linearity of the Rosati involution. -/
theorem rosati_smul (W : SymplecticWeilPairing p VpJ ρVpJ χ)
    (c : ℚ_[p]) (f : Module.End ℚ_[p] VpJ) :
    W.rosati (c • f) = c • W.rosati f := by
  refine (W.rosati_unique (c • f) (c • W.rosati f) fun u v ↦ ?_).symm
  simp only [LinearMap.smul_apply, map_smul, W.weil_rosati]

/-- **Unitarity criterion**: any automorphism preserving the Weil pairing satisfies `α† = α⁻¹`. -/
theorem rosati_eq_inv_of_isometry (W : SymplecticWeilPairing p VpJ ρVpJ χ)
    (α : (Module.End ℚ_[p] VpJ)ˣ)
    (hiso : ∀ u v : VpJ, W.weil (α.1 u) (α.1 v) = W.weil u v) :
    W.rosati α.1 = α⁻¹.1 := by
  refine (W.rosati_unique α.1 α⁻¹.1 fun u v ↦ ?_).symm
  have h := hiso u (α⁻¹.1 v)
  have hcancel : α.1 (α⁻¹.1 v) = v := by
    rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
  rw [hcancel] at h
  exact h.symm

end SymplecticWeilPairing

end RosatiAndHeckeTranspose

section ModularHeckeRosati

/-- **Modular Hecke–Rosati Operators on `V_p(J)`**:
packages the diamond automorphisms `⟨d⟩` (`d ∈ (ZMod L)ˣ`) acting by Weil-pairing isometries and
good-prime Hecke operators `T_ℓ` (`ℓ ∤ L`) commuting with diamond operators and satisfying the
canonical modular Rosati adjointness relation `T_ℓ† = ⟨ℓ⟩⁻¹ T_ℓ` (equivalently
`⟨T_ℓ u, v⟩_Weil = ⟨u, ⟨ℓ⁻¹⟩ T_ℓ v⟩_Weil`). -/
structure HeckeRosatiOperators (p L : ℕ) [Fact p.Prime] [NeZero L] {G VpJ : Type*} [Group G]
    [AddCommGroup VpJ] [Module ℚ_[p] VpJ]
    {ρVpJ : Representation ℚ_[p] G VpJ} {χ : G →* ℤ_[p]ˣ}
    (W : SymplecticWeilPairing p VpJ ρVpJ χ) where
  /-- Diamond automorphisms `⟨d⟩` for `d ∈ (ZMod L)ˣ`. -/
  diamond : (ZMod L)ˣ →* (Module.End ℚ_[p] VpJ)ˣ
  /-- Diamond automorphisms preserve the Weil pairing (degree-`1` curve automorphisms). -/
  diamond_isometry : ∀ (d : (ZMod L)ˣ) (u v : VpJ),
    W.weil ((diamond d).1 u) ((diamond d).1 v) = W.weil u v
  /-- Good-prime Hecke endomorphisms `T_ℓ` on `V_p(J)` for primes `ℓ ∤ L`. -/
  hecke : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ L → Module.End ℚ_[p] VpJ
  /-- Hecke operators commute with diamond automorphisms. -/
  hecke_comm_diamond : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓL : ¬ ℓ ∣ L) (d : (ZMod L)ˣ),
    hecke ℓ hℓ hℓL * (diamond d).1 = (diamond d).1 * hecke ℓ hℓ hℓL
  /-- **Modular Rosati transpose law**: `⟨T_ℓ u, v⟩_Weil = ⟨u, ⟨ℓ⟩⁻¹ T_ℓ v⟩_Weil`. -/
  hecke_rosati_pairing : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓL : ¬ ℓ ∣ L) (u v : VpJ),
    W.weil (hecke ℓ hℓ hℓL u) v =
      W.weil u ((diamond (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓL))⁻¹).1
        (hecke ℓ hℓ hℓL v))

namespace HeckeRosatiOperators

variable {p L : ℕ} [Fact p.Prime] [NeZero L] {G VpJ : Type*} [Group G]
  [AddCommGroup VpJ] [Module ℚ_[p] VpJ]
  {ρVpJ : Representation ℚ_[p] G VpJ} {χ : G →* ℤ_[p]ˣ}
  {W : SymplecticWeilPairing p VpJ ρVpJ χ}

/-- **Rosati Unitarity of Diamond Operators**: `⟨d⟩† = ⟨d⁻¹⟩`. -/
theorem diamond_rosati_eq_inv (H : HeckeRosatiOperators p L W) (d : (ZMod L)ˣ) :
    W.rosati (H.diamond d).1 = (H.diamond d⁻¹).1 := by
  rw [map_inv]
  exact W.rosati_eq_inv_of_isometry (H.diamond d) (H.diamond_isometry d)

/-- **Rosati Adjoint Formula for Hecke Operators**: `T_ℓ† = ⟨ℓ⟩⁻¹ * T_ℓ`. -/
theorem hecke_rosati_eq_inv_diamond_mul (H : HeckeRosatiOperators p L W)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓL : ¬ ℓ ∣ L) :
    W.rosati (H.hecke ℓ hℓ hℓL) =
      (H.diamond (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓL))⁻¹).1 *
        H.hecke ℓ hℓ hℓL :=
  (W.rosati_unique _ _ fun u v ↦ (H.hecke_rosati_pairing ℓ hℓ hℓL u v).symm).symm

/-- **Double-Rosati / Commutativity Consistency**: `(T_ℓ†)† = T_ℓ` implies `T_ℓ` commutes with its
Rosati adjoint `T_ℓ†` (normality of good Hecke operators!). -/
theorem hecke_comm_rosati (H : HeckeRosatiOperators p L W)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓL : ¬ ℓ ∣ L) :
    H.hecke ℓ hℓ hℓL * W.rosati (H.hecke ℓ hℓ hℓL) =
      W.rosati (H.hecke ℓ hℓ hℓL) * H.hecke ℓ hℓ hℓL := by
  let u := (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓL))⁻¹
  rw [H.hecke_rosati_eq_inv_diamond_mul ℓ hℓ hℓL, ← mul_assoc, H.hecke_comm_diamond ℓ hℓ hℓL u,
    mul_assoc]

/-- **Cohomology-Dual Compatibility for Hecke and Diamond Operators**:
on any `CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ`, the Poincaré-adjoint operators
`T_ℓ^{PD} := P.adjointOfJac (H.hecke ℓ hℓ hℓL)` and `⟨d⟩^{PD} := P.adjointOfJac (H.diamond d).1`
commute and intertwine `P.dualityEquiv` with `Module.Dual.transpose`. -/
theorem hecke_cohom_dual_compat {H1 : Type*} [AddCommGroup H1] [Module ℚ_[p] H1]
    {ρH1 : Representation ℚ_[p] G H1}
    (P : CurvePoincareWeilPairing p H1 VpJ ρH1 ρVpJ) (H : HeckeRosatiOperators p L W)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓL : ¬ ℓ ∣ L) (d : (ZMod L)ˣ) :
    P.adjointOfJac (H.hecke ℓ hℓ hℓL) * P.adjointOfJac (H.diamond d).1 =
      P.adjointOfJac (H.diamond d).1 * P.adjointOfJac (H.hecke ℓ hℓ hℓL) ∧
    (∀ x : H1, P.dualityEquiv (P.adjointOfJac (H.hecke ℓ hℓ hℓL) x) =
      (H.hecke ℓ hℓ hℓL).dualMap (P.dualityEquiv x)) ∧
    (∀ x : H1, P.dualityEquiv (P.adjointOfJac (H.diamond d).1 x) =
      (H.diamond d).1.dualMap (P.dualityEquiv x)) := by
  refine ⟨?_, P.dualityEquiv_adjointOfJac _, P.dualityEquiv_adjointOfJac _⟩
  rw [← P.adjointOfJac_mul, ← P.adjointOfJac_mul, H.hecke_comm_diamond]

end HeckeRosatiOperators

end ModularHeckeRosati

end PaperLib.NumberTheory.EulerSystems.Kato.EtaleJacobianComparison
end
