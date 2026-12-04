module

public import PaperLib.Algebra.Bialgebra.SweedlerFour
public import PaperLib.Analysis.LocallyCompactQuantumGroups.CompactHaar.Basic
public import PaperLib.RepresentationTheory.PositiveDefinite.GroupAlgebraState
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

import PaperLib.Analysis.LocallyCompactQuantumGroups.CompactHaar.KacTraciality
import TauCeti.Algebra.HopfAlgebra.Cointegral.MonoidAlgebra

/-!
# Discrete Group Haar States and Non-Unimodular Separation Witnesses

This module constructs positive witnesses for algebraic compact quantum groups and Kac-type Haar
states on discrete group Hopf $*$-algebras $\mathbb{C}[G]$ (including the non-abelian witness
$G = S_3$), together with negative separation witnesses on Sweedler's four-dimensional Hopf algebra
$H_4(\mathbb{C})$ demonstrating failure of $S^2 = \mathrm{id}$ and nonexistence of normalized
invariant integrals.

## Main declarations

* `MonoidAlgebra.instGroupStarCoalgebra`, `MonoidAlgebra.haarState`,
  `MonoidAlgebra.isHaarState_haarState`, `MonoidAlgebra.hasHaarState`,
  `MonoidAlgebra.isKacAntipode`, `MonoidAlgebra.haarState_mul_comm`.
* `MonoidAlgebra.hasHaarState_permFin3`, `MonoidAlgebra.isKacAntipode_permFin3`,
  `MonoidAlgebra.exists_isHaarState_permFin3`, `MonoidAlgebra.exists_not_isHaarState_permFin3`.
* `HopfAlgebra.SweedlerFour.not_isKacAntipode`,
  `HopfAlgebra.SweedlerFour.apply_one_eq_zero_of_isRightInvariantIntegral`,
  `HopfAlgebra.SweedlerFour.apply_one_eq_zero_of_isLeftInvariantIntegral`,
  `HopfAlgebra.SweedlerFour.not_exists_isTwoSidedInvariantIntegral_map_one_eq_one`.
-/

@[expose] public section

open scoped ComplexOrder

namespace MonoidAlgebra

open scoped MonoidAlgebra

/-- Under the canonical group `⋆`-involution `g^* = g⁻¹` (`MonoidAlgebra.groupStarRing`), the
complex group algebra `ℂ[G]` of any discrete group `G` is a `⋆`-coalgebra (`Δ(a^*) = Δ(a)^*`). -/
scoped instance instGroupStarCoalgebra (G : Type*) [Group G] :
    TauCeti.StarCoalgebra ℂ (MonoidAlgebra ℂ G) where
  comul_star a := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single g c => simp [MonoidAlgebra.star_single_group]

/-- The canonical tracial Haar state `φ(∑ c_g g) = c_1` on the complex group Hopf `⋆`-algebra
`ℂ[G]` of any discrete group `G`. -/
noncomputable def haarState (G : Type*) [Group G] :
    TauCeti.StarPositiveFunctional (MonoidAlgebra ℂ G) where
  toLinearMap := MonoidAlgebra.groupLinear (Group.diracIndicator G)
  square_nonneg a :=
    (MonoidAlgebra.isTracialState_diracIndicator (Γ := G)).isPositiveFunctional
      |>.map_star_mul_self_nonneg a

/-- Definitional unfolding of `MonoidAlgebra.haarState`. -/
theorem haarState_def (G : Type*) [Group G] :
    haarState G =
      { toLinearMap := MonoidAlgebra.groupLinear (Group.diracIndicator G)
        square_nonneg := fun a ↦
          (MonoidAlgebra.isTracialState_diracIndicator (Γ := G)).isPositiveFunctional
            |>.map_star_mul_self_nonneg a } := rfl

/-- `MonoidAlgebra.haarState G` extracts the identity coefficient `a.coeff 1`. -/
@[simp, grind =]
theorem haarState_apply (G : Type*) [Group G] (a : MonoidAlgebra ℂ G) :
    haarState G a = a.coeff 1 := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [haarState_def]
  | add x y hx hy => simp [hx, hy]
  | single g c =>
    by_cases hg : g = 1
    · subst hg; simp [haarState_def]
    · simp [haarState_def, Group.diracIndicator_of_ne_one hg, Ne.symm hg]

/-- The underlying `ℂ`-linear map of `MonoidAlgebra.haarState G` is the identity-coordinate
functional `(MonoidAlgebra.basis G ℂ).coord 1`. -/
theorem haarState_toLinearMap (G : Type*) [Group G] :
    (haarState G).toLinearMap = (MonoidAlgebra.basis G ℂ).coord 1 := by
  apply (MonoidAlgebra.basis G ℂ).ext; intro g; classical
  change haarState G (MonoidAlgebra.basis G ℂ g) =
    (MonoidAlgebra.basis G ℂ).repr (MonoidAlgebra.basis G ℂ g) 1
  rw [Module.Basis.repr_self, MonoidAlgebra.basis_apply, haarState_apply, coeff_single]

/-- For every discrete group `G`, `MonoidAlgebra.haarState G` is a Woronowicz Haar state on
`ℂ[G]`. -/
theorem isHaarState_haarState (G : Type*) [Group G] : (haarState G).IsHaarState := by
  refine ⟨by simp [one_def], ?_⟩
  rw [LinearMap.isTwoSidedInvariantIntegral_iff, haarState_toLinearMap,
    LinearMap.isLeftInvariantIntegral_iff, LinearMap.isRightInvariantIntegral_iff,
    ← TauCeti.isLeftCointegral_def, ← TauCeti.isRightCointegral_def]
  exact ⟨TauCeti.isLeftCointegral_monoidAlgebra_coord_one,
    TauCeti.isRightCointegral_monoidAlgebra_coord_one⟩

/-- Every complex group Hopf `⋆`-algebra `ℂ[G]` is an algebraic compact quantum group. -/
theorem hasHaarState (G : Type*) [Group G] : HopfAlgebra.HasHaarState (MonoidAlgebra ℂ G) :=
  ⟨haarState G, isHaarState_haarState G⟩

/-- Every complex group Hopf algebra `ℂ[G]` has an involutive Kac antipode (`S² = id`). -/
theorem isKacAntipode (G : Type*) [Group G] : HopfAlgebra.IsKacAntipode ℂ (MonoidAlgebra ℂ G) := by
  rw [HopfAlgebra.isKacAntipode_iff]; intro a
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single g c => simp

/-- Traciality of `MonoidAlgebra.haarState G` on `ℂ[G]` for any discrete group `G`. -/
theorem haarState_mul_comm (G : Type*) [Group G] (a b : MonoidAlgebra ℂ G) :
    haarState G (a * b) = haarState G (b * a) :=
  (isHaarState_haarState G).map_mul_comm_of_isKacAntipode (isKacAntipode G) a b

/-- Nontrivial non-abelian positive witness: `ℂ[Equiv.Perm (Fin 3)]` is an algebraic compact
quantum group. -/
theorem hasHaarState_permFin3 :
    HopfAlgebra.HasHaarState (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
  hasHaarState (Equiv.Perm (Fin 3))

/-- Nontrivial non-abelian positive witness: `ℂ[Equiv.Perm (Fin 3)]` is of Kac type (`S² = id`). -/
theorem isKacAntipode_permFin3 :
    HopfAlgebra.IsKacAntipode ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
  isKacAntipode (Equiv.Perm (Fin 3))

/-- Positive non-vacuity witness for `IsHaarState` on `ℂ[Equiv.Perm (Fin 3)]`. -/
theorem exists_isHaarState_permFin3 :
    ∃ φ : TauCeti.StarPositiveFunctional (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))),
      φ.IsHaarState :=
  hasHaarState_permFin3

/-- Negative non-tautology witness for `IsHaarState` on `ℂ[Equiv.Perm (Fin 3)]`. -/
theorem exists_not_isHaarState_permFin3 :
    ∃ φ : TauCeti.StarPositiveFunctional (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))),
      ¬ φ.IsHaarState :=
  ⟨⟨0, fun _ ↦ le_rfl⟩, fun h ↦ zero_ne_one h.map_one⟩

end MonoidAlgebra

namespace HopfAlgebra.SweedlerFour

/-- Negative non-tautology witness for `HopfAlgebra.IsKacAntipode`: Sweedler's four-dimensional
complex Hopf algebra `H₄(ℂ)` fails `S² = id` (`S(S(x)) = -x ≠ x`). -/
theorem not_isKacAntipode : ¬ HopfAlgebra.IsKacAntipode ℂ (SweedlerFour ℂ) := by
  intro hK
  have hx := hK.antipode_antipode x
  rw [antipode_sq_x] at hx
  have hcx := congrArg cx hx
  simp only [neg_cx, x_cx] at hcx
  norm_num at hcx

/-- Every right-invariant linear functional on Sweedler's four-dimensional Hopf algebra `H₄(ℂ)`
vanishes at `1` (hence `H₄(ℂ)` admits no normalized right-invariant integral). -/
theorem apply_one_eq_zero_of_isRightInvariantIntegral
    {h : SweedlerFour ℂ →ₗ[ℂ] ℂ} (hR : h.IsRightInvariantIntegral) : h 1 = 0 := by
  have hgx := LinearMap.isRightInvariantIntegral_iff.mp hR gx
  rw [comul_gx, map_add] at hgx
  simp only [LinearMap.rTensor_tmul, map_add, TensorProduct.lid_tmul] at hgx
  exact by simpa using congrArg cgx hgx

/-- Every left-invariant linear functional on Sweedler's four-dimensional Hopf algebra `H₄(ℂ)`
vanishes at `1` (hence `H₄(ℂ)` admits no normalized left-invariant integral). -/
theorem apply_one_eq_zero_of_isLeftInvariantIntegral
    {h : SweedlerFour ℂ →ₗ[ℂ] ℂ} (hL : h.IsLeftInvariantIntegral) : h 1 = 0 := by
  have hx := LinearMap.isLeftInvariantIntegral_iff.mp hL x
  rw [comul_x, map_add] at hx
  simp only [LinearMap.lTensor_tmul, map_add, TensorProduct.rid_tmul] at hx
  exact by simpa using congrArg cx hx

/-- Sweedler's four-dimensional Hopf algebra `H₄(ℂ)` admits no normalized two-sided invariant
integral. -/
theorem not_exists_isTwoSidedInvariantIntegral_map_one_eq_one :
    ¬ ∃ h : SweedlerFour ℂ →ₗ[ℂ] ℂ, h 1 = 1 ∧ h.IsTwoSidedInvariantIntegral :=
  fun ⟨_, h1, h2⟩ ↦ one_ne_zero (h1.symm.trans (apply_one_eq_zero_of_isRightInvariantIntegral h2.2))

end HopfAlgebra.SweedlerFour

end
