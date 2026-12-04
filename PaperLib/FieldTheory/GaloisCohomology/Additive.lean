module

public import Mathlib.FieldTheory.Galois.NormalBasis
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.FieldTheory.KrullTopology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
public import TauCeti.RepresentationTheory.Induction.TrivialSubgroup

import Mathlib.Algebra.Field.ULift
import Mathlib.RingTheory.Trace.Basic
import TauCeti.Algebra.Algebra.ULift
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Acyclic
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.AllDegreeColimit
import TauCeti.RepresentationTheory.Homological.TateCohomology.Coinduced

/-!
# Additive Galois Cohomology and All-Degree Tate and Continuous Vanishing

For a finite Galois extension `L / K` with Galois group `G = Gal(L/K)`, the normal basis theorem
identifies `L` `K[G]`-linearly (and hence `ℤ[G]`-linearly) with the coinduced module
`Coind_{⊥}^G(K) = Map(G, K)` from the trivial subgroup via inverted normal-basis coordinates. By
Shapiro's lemma for coinduction from the trivial subgroup, all positive-degree group cohomology
groups `H^{n+1}(Gal(L/K), L)` and all Tate cohomology groups `Ĥ^r(Gal(L/K), L)` (`r : ℤ`) vanish,
yielding a cohomological proof of surjectivity of the Galois trace sum from degree `r = 0`. Passing
to the filtered colimit over open normal subgroups `U ◁_o Gal(L/K)` extends positive-degree
continuous additive vanishing `H^{n+1}_cont(Gal(L/K), L) = 0` to arbitrary (possibly infinite)
Galois extensions `L / K` in full `Type u` generality, as well as to every closed subgroup
`H ≤ G_K` of the absolute Galois group acting on `SeparableClosure K`.

## Main declarations

* `TauCeti.galoisLinearRep`, `TauCeti.galoisLinearRep_ρ_apply`: the `K`-linear Galois
  representation of `Gal(L/K)` on `L` via `σ • x = σ x`.
* `TauCeti.normalBasisCoindLinearEquiv`, `TauCeti.normalBasisCoindIso`: the explicit `K`-linear
  `Gal(L/K)`-equivariant normal-basis coinduction isomorphism
  `galoisLinearRep K L ≅ Rep.coindBot K Gal(L/K) K`.
* `TauCeti.ofAlgebraAutCoindLinearEquiv`, `TauCeti.ofAlgebraAutCoindIso`: the `ℤ`-linear
  `Gal(L/K)`-equivariant normal-basis coinduction isomorphism
  `Rep.ofAlgebraAut K L ≅ Rep.coindBot ℤ Gal(L/K) K`.
* `TauCeti.isZero_groupCohomology_galoisLinearRep_succ`,
  `TauCeti.isZero_groupCohomology_ofAlgebraAut_succ`: positive-degree group cohomology vanishing
  `H^{n+1}(Gal(L/K), L) = 0` over `K` and over `ℤ`.
* `TauCeti.isZero_tateCohomology_galoisLinearRep`,
  `TauCeti.isZero_tateCohomology_ofAlgebraAut`: all-degree Tate cohomology vanishing
  `Ĥ^r(Gal(L/K), L) = 0` (`r : ℤ`) over `K` and over `ℤ`.
* `TauCeti.exists_sum_gal_eq_algebraMap`: cohomological surjectivity of Galois trace sums across
  arbitrary universes deduced from `Ĥ^0(Gal(L/K), L) = 0`.
* `TauCeti.locallyCompactSpace_gal`: local compactness of `Gal(L/K)` with the Krull topology for
  any Galois extension `L / K`.
* `TauCeti.subsingleton_continuousCohomology_succ_forcedDiscrete`,
  `TauCeti.isZero_continuousCohomology_succ_forcedDiscrete`: all-degree continuous additive
  vanishing `H^{n+1}_cont(Gal(L/K), L) = 0` for arbitrary Galois extensions `L / K`.
* `TauCeti.subsingleton_H2_forcedDiscrete`, `TauCeti.exists_continuous_d1_eq_of_isCocycle₂`:
  vanishing of explicit `H^2_cont(Gal(L/K), L)` and continuous `1`-cochain primitives for
  continuous `2`-cocycles.
* `TauCeti.subsingleton_continuousCohomology_succ_forcedDiscrete_of_isClosed`,
  `TauCeti.isZero_continuousCohomology_succ_forcedDiscrete_of_isClosed`,
  `TauCeti.subsingleton_continuousCohomology_succ_separableClosure`,
  `TauCeti.isZero_continuousCohomology_succ_separableClosure`: all-degree continuous additive
  vanishing for closed subgroups `H ≤ AbsoluteGaloisGroup K` and for `AbsoluteGaloisGroup K` acting
  on `SeparableClosure K`.
* `TauCeti.nontrivial_continuousCohomology_zero_forcedDiscrete`,
  `TauCeti.nontrivial_gal_complex_real`,
  `TauCeti.nontrivial_continuousCohomology_zero_complex`: boundary non-vacuity witnesses showing
  that degree-`0` continuous additive cohomology `H^0_cont(Gal(L/K), L)` (and specifically
  `H^0_cont(Gal(ℂ/ℝ), ℂ)`) is nontrivial while all positive degrees `n + 1 ≥ 1` vanish.
-/

@[expose] public section

open CategoryTheory Limits

namespace TauCeti

open ContCohomology

universe u v

/-! ### 1. Normal-Basis Coinduction Isomorphisms -/

section GaloisLinearRep

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- The `K`-linear representation of the Galois group `Gal(L/K)` on the extension field `L` given
by `σ • x = σ x`. -/
noncomputable def galoisLinearRep : Rep K Gal(L/K) :=
  Rep.ofDistribMulAction K Gal(L/K) L

/-- Definitional unfolding of `TauCeti.galoisLinearRep` as `Rep.ofDistribMulAction K Gal(L/K) L`. -/
theorem galoisLinearRep_def :
    galoisLinearRep K L = Rep.ofDistribMulAction K Gal(L/K) L := rfl

/-- Evaluation of `TauCeti.galoisLinearRep K L` at `σ : Gal(L/K)` and `x : L`. -/
@[simp, grind =]
theorem galoisLinearRep_ρ_apply (σ : Gal(L/K)) (x : L) :
    (galoisLinearRep K L).ρ σ x = σ x := rfl

end GaloisLinearRep

section NormalBasisEquivariance

variable (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

/-- A Galois automorphism `σ ∈ Gal(L/K)` permutes the canonical normal basis of `L / K` by left
multiplication on the index: `σ (normalBasis K L τ) = normalBasis K L (σ * τ)`. -/
@[simp, grind =]
theorem normalBasis_smul (σ τ : Gal(L/K)) :
    σ (IsGalois.normalBasis K L τ) = IsGalois.normalBasis K L (σ * τ) := by
  rw [IsGalois.normalBasis_apply τ, IsGalois.normalBasis_apply (σ * τ), AlgEquiv.mul_apply]

/-- Normal-basis coordinates transform contravariantly under `σ ∈ Gal(L/K)`: the `τ`-coordinate of
`σ x` equals the `(σ⁻¹ * τ)`-coordinate of `x`. -/
@[simp, grind =]
theorem normalBasis_repr_smul (σ : Gal(L/K)) (x : L) (τ : Gal(L/K)) :
    (IsGalois.normalBasis K L).repr (σ x) τ = (IsGalois.normalBasis K L).repr x (σ⁻¹ * τ) := by
  classical
  have hx : σ x = ∑ ρ : Gal(L/K), (IsGalois.normalBasis K L).repr x (σ⁻¹ * ρ) •
      IsGalois.normalBasis K L ρ := by
    conv_lhs => rw [← (IsGalois.normalBasis K L).sum_repr x]
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun ρ ↦ ?_
    simp [normalBasis_smul]
  rw [hx, (IsGalois.normalBasis K L).repr_sum_self]

end NormalBasisEquivariance

private theorem normalBasisCoind_equivariant (R K L : Type u) [CommRing R] [Field K] [Field L]
    [Algebra R K] [Algebra K L] [Module R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [IsGalois K L]
    (e : L ≃ₗ[R] Rep.coindBot R Gal(L/K) K)
    (he : ∀ (x : L) (τ : Gal(L/K)), (e x).1 τ = (IsGalois.normalBasis K L).repr x τ⁻¹)
    (σ : Gal(L/K)) :
    e.toLinearMap ∘ₗ (Rep.ofDistribMulAction R Gal(L/K) L).ρ σ =
      (Rep.coindBot R Gal(L/K) K).ρ σ ∘ₗ e.toLinearMap := by
  ext x τ
  let y : L := x
  change (e (σ y)).1 τ = (((Rep.coindBot R Gal(L/K) K).ρ σ) (e y)).1 τ
  rw [he, Representation.coind_apply_coe_apply, he, mul_inv_rev, normalBasis_repr_smul]

section NormalBasisCoind

variable (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- Underlying `K`-linear equivalence between a finite Galois extension `L` and the representation
`Rep.coindBot K Gal(L/K) K` coinduced from the trivial subgroup, sending `x : L` to the function
`τ ↦ (IsGalois.normalBasis K L).repr x τ⁻¹`. -/
noncomputable def normalBasisCoindLinearEquiv :
    L ≃ₗ[K] Rep.coindBot K Gal(L/K) K where
  toFun x := (Rep.coindBotEquivPi K Gal(L/K) K).symm
    (fun τ ↦ (IsGalois.normalBasis K L).repr x τ⁻¹)
  map_add' x y := by
    apply (Rep.coindBotEquivPi K Gal(L/K) K).injective
    ext τ
    simp
  map_smul' c x := by
    apply (Rep.coindBotEquivPi K Gal(L/K) K).injective
    ext τ
    simp
  invFun φ := ∑ τ : Gal(L/K), Rep.coindBotEquivPi K Gal(L/K) K φ τ⁻¹ • IsGalois.normalBasis K L τ
  left_inv x := by
    simp only [Rep.coindBotEquivPi_apply, Rep.coindBotEquivPi_symm_apply_coe, inv_inv,
      Module.Basis.sum_repr]
  right_inv φ := by
    apply (Rep.coindBotEquivPi K Gal(L/K) K).injective
    ext τ
    simp only [Rep.coindBotEquivPi_apply, Rep.coindBotEquivPi_symm_apply_coe]
    rw [(IsGalois.normalBasis K L).repr_sum_self, inv_inv]

/-- Definitional unfolding of `TauCeti.normalBasisCoindLinearEquiv` on elements. -/
theorem normalBasisCoindLinearEquiv_def (x : L) :
    normalBasisCoindLinearEquiv K L x =
      (Rep.coindBotEquivPi K Gal(L/K) K).symm
        (fun τ ↦ (IsGalois.normalBasis K L).repr x τ⁻¹) := rfl

/-- Pointwise coordinate formula for `TauCeti.normalBasisCoindLinearEquiv K L`. -/
@[simp, grind =]
theorem normalBasisCoindLinearEquiv_apply (x : L) (τ : Gal(L/K)) :
    (normalBasisCoindLinearEquiv K L x).1 τ = (IsGalois.normalBasis K L).repr x τ⁻¹ := by
  rw [normalBasisCoindLinearEquiv_def, Rep.coindBotEquivPi_symm_apply_coe]

/-- Explicit normal-basis expansion for the inverse of `TauCeti.normalBasisCoindLinearEquiv K L`. -/
@[simp, grind =]
theorem normalBasisCoindLinearEquiv_symm_apply (φ : Rep.coindBot K Gal(L/K) K) :
    (normalBasisCoindLinearEquiv K L).symm φ =
      ∑ τ : Gal(L/K), Rep.coindBotEquivPi K Gal(L/K) K φ τ⁻¹ • IsGalois.normalBasis K L τ := rfl

/-- The explicit `K`-linear `Gal(L/K)`-equivariant normal-basis isomorphism between
`galoisLinearRep K L` and the coinduced representation `Rep.coindBot K Gal(L/K) K` from the trivial
subgroup, sending `x : L` to `(Rep.coindBotEquivPi K Gal(L/K) K).symm
(fun τ ↦ (IsGalois.normalBasis K L).repr x τ⁻¹)`. -/
noncomputable def normalBasisCoindIso :
    galoisLinearRep K L ≅ Rep.coindBot K Gal(L/K) K :=
  Rep.mkIso <| Representation.Equiv.mk (normalBasisCoindLinearEquiv K L) fun σ ↦ by
    exact normalBasisCoind_equivariant K K L (normalBasisCoindLinearEquiv K L)
      (normalBasisCoindLinearEquiv_apply K L) σ

/-- Characterization of the underlying `K`-linear equivalence of `TauCeti.normalBasisCoindIso`. -/
theorem normalBasisCoindIso_def :
    (normalBasisCoindIso K L).hom.hom.toLinearMap =
      (normalBasisCoindLinearEquiv K L).toLinearMap := rfl

/-- Forward evaluation of `TauCeti.normalBasisCoindIso` via `Rep.coindBotEquivPi.symm`. -/
theorem normalBasisCoindIso_hom_hom_apply (x : L) :
    (normalBasisCoindIso K L).hom.hom x =
      (Rep.coindBotEquivPi K Gal(L/K) K).symm
        (fun τ ↦ (IsGalois.normalBasis K L).repr x τ⁻¹) := rfl

/-- Inverse evaluation of `TauCeti.normalBasisCoindIso` as a normal-basis sum. -/
@[grind =]
theorem normalBasisCoindIso_inv_hom_apply (φ : Rep.coindBot K Gal(L/K) K) :
    (normalBasisCoindIso K L).inv.hom φ =
      ∑ τ : Gal(L/K), Rep.coindBotEquivPi K Gal(L/K) K φ τ⁻¹ • IsGalois.normalBasis K L τ := rfl

/-- Pointwise evaluation of `TauCeti.normalBasisCoindIso` at `τ : Gal(L/K)`. -/
@[grind =]
theorem normalBasisCoindIso_hom_hom_apply_coe (x : L) (τ : Gal(L/K)) :
    (((normalBasisCoindIso K L).hom.hom x).1 τ) =
      (IsGalois.normalBasis K L).repr x τ⁻¹ := by
  rw [normalBasisCoindIso_hom_hom_apply, Rep.coindBotEquivPi_symm_apply_coe]

/-- Evaluation of `TauCeti.normalBasisCoindIso` on `b_ρ` at `ρ⁻¹` yields `1`. -/
@[grind =]
theorem normalBasisCoindIso_hom_hom_apply_normalBasis_self (ρ : Gal(L/K)) :
    (((normalBasisCoindIso K L).hom.hom (IsGalois.normalBasis K L ρ)).1 ρ⁻¹) = 1 := by
  classical
  rw [normalBasisCoindIso_hom_hom_apply_coe, inv_inv, Module.Basis.repr_self,
    Finsupp.single_eq_same]

/-- Evaluation of `TauCeti.normalBasisCoindIso` on a normal-basis generator `b_ρ` at an arbitrary
group element `τ`. -/
theorem normalBasisCoindIso_hom_hom_apply_normalBasis [DecidableEq Gal(L/K)] (ρ τ : Gal(L/K)) :
    (((normalBasisCoindIso K L).hom.hom (IsGalois.normalBasis K L ρ)).1 τ) =
      if τ⁻¹ = ρ then 1 else 0 := by
  rw [normalBasisCoindIso_hom_hom_apply_coe, Module.Basis.repr_self, Finsupp.single_apply]
  exact ite_congr (propext eq_comm) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Inverse evaluation of `TauCeti.normalBasisCoindIso` on a single-coordinate function. -/
@[grind =]
theorem normalBasisCoindIso_inv_hom_single [DecidableEq Gal(L/K)] (ρ : Gal(L/K)) (c : K) :
    (normalBasisCoindIso K L).inv.hom
      ((Rep.coindBotEquivPi K Gal(L/K) K).symm (Pi.single ρ c)) =
      c • IsGalois.normalBasis K L ρ⁻¹ := by
  rw [normalBasisCoindIso_inv_hom_apply]
  simp only [LinearEquiv.apply_symm_apply, Pi.single_apply]
  rw [Finset.sum_eq_single ρ⁻¹]
  · simp only [inv_inv, ↓reduceIte]
    rfl
  · intro τ _ hτ
    rw [ite_eq_right_iff.mpr fun h ↦ (hτ (inv_eq_iff_eq_inv.mp h)).elim, zero_smul]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-! ### 2. All-Degree Group and Tate Additive Cohomology Vanishing -/

/-- For a finite Galois extension `L / K` and every `n : ℕ`, the positive-degree group cohomology
`H^{n+1}(Gal(L/K), L)` of the `K`-linear Galois representation vanishes. -/
theorem isZero_groupCohomology_galoisLinearRep_succ (n : ℕ) :
    IsZero (groupCohomology (galoisLinearRep K L) (n + 1)) :=
  (groupCohomology.isZero_coindBot_succ K n).of_iso
    ((groupCohomology.functor K Gal(L/K) (n + 1)).mapIso (normalBasisCoindIso K L))

/-- Subsingleton instance for positive-degree `K`-linear group cohomology of a finite Galois
extension `L / K`. -/
instance subsingleton_groupCohomology_galoisLinearRep_succ (n : ℕ) :
    Subsingleton (groupCohomology (galoisLinearRep K L) (n + 1)) :=
  ModuleCat.subsingleton_of_isZero (isZero_groupCohomology_galoisLinearRep_succ K L n)

/-- For a finite Galois extension `L / K` and every integer `r : ℤ`, the Tate cohomology group
`Ĥ^r(Gal(L/K), L)` of the `K`-linear Galois representation vanishes. -/
theorem isZero_tateCohomology_galoisLinearRep (r : ℤ) :
    IsZero (tateCohomology (galoisLinearRep K L) r) :=
  (TauCeti.TateCohomology.isZero_coindBot K r).of_iso
    ((tateCohomologyFunctor r).mapIso (normalBasisCoindIso K L))

/-- Subsingleton instance for all-degree `K`-linear Tate cohomology of a finite Galois extension
`L / K`. -/
instance subsingleton_tateCohomology_galoisLinearRep (r : ℤ) :
    Subsingleton (tateCohomology (galoisLinearRep K L) r) :=
  ModuleCat.subsingleton_of_isZero (isZero_tateCohomology_galoisLinearRep K L r)

end NormalBasisCoind

section IntCoind

variable (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- Underlying `ℤ`-linear equivalence between a finite Galois extension `L` and the integral
coinduced module `Rep.coindBot ℤ Gal(L/K) K` via inverted normal-basis coordinates. -/
noncomputable def ofAlgebraAutCoindLinearEquiv :
    L ≃ₗ[ℤ] Rep.coindBot ℤ Gal(L/K) K :=
  ((normalBasisCoindLinearEquiv K L).restrictScalars ℤ).trans <|
    ((Rep.coindBotEquivPi K Gal(L/K) K).restrictScalars ℤ).trans
      (Rep.coindBotEquivPi ℤ Gal(L/K) K).symm

/-- Definitional unfolding of `TauCeti.ofAlgebraAutCoindLinearEquiv` on elements. -/
theorem ofAlgebraAutCoindLinearEquiv_def (x : L) :
    ofAlgebraAutCoindLinearEquiv K L x =
      (Rep.coindBotEquivPi ℤ Gal(L/K) K).symm
        (fun τ ↦ (IsGalois.normalBasis K L).repr x τ⁻¹) := by
  simp only [ofAlgebraAutCoindLinearEquiv, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply]
  rw [normalBasisCoindLinearEquiv_def, LinearEquiv.apply_symm_apply]

/-- Pointwise coordinate formula for `TauCeti.ofAlgebraAutCoindLinearEquiv K L`. -/
@[simp, grind =]
theorem ofAlgebraAutCoindLinearEquiv_apply (x : L) (τ : Gal(L/K)) :
    (ofAlgebraAutCoindLinearEquiv K L x).1 τ = (IsGalois.normalBasis K L).repr x τ⁻¹ := by
  rw [ofAlgebraAutCoindLinearEquiv_def, Rep.coindBotEquivPi_symm_apply_coe]

/-- Normal-basis expansion for the inverse of `TauCeti.ofAlgebraAutCoindLinearEquiv K L`. -/
@[simp, grind =]
theorem ofAlgebraAutCoindLinearEquiv_symm_apply (φ : Rep.coindBot ℤ Gal(L/K) K) :
    (ofAlgebraAutCoindLinearEquiv K L).symm φ =
      ∑ τ : Gal(L/K), Rep.coindBotEquivPi ℤ Gal(L/K) K φ τ⁻¹ • IsGalois.normalBasis K L τ := by
  simp only [ofAlgebraAutCoindLinearEquiv, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, LinearEquiv.restrictScalars_symm_apply]
  rw [normalBasisCoindLinearEquiv_symm_apply]
  simp only [LinearEquiv.apply_symm_apply]

/-- The `ℤ`-linear `Gal(L/K)`-equivariant normal-basis isomorphism between `Rep.ofAlgebraAut K L`
and `Rep.coindBot ℤ Gal(L/K) K`. -/
noncomputable def ofAlgebraAutCoindIso :
    Rep.ofAlgebraAut K L ≅ Rep.coindBot ℤ Gal(L/K) K :=
  Rep.mkIso <| Representation.Equiv.mk (ofAlgebraAutCoindLinearEquiv K L) fun σ ↦ by
    exact normalBasisCoind_equivariant ℤ K L (ofAlgebraAutCoindLinearEquiv K L)
      (ofAlgebraAutCoindLinearEquiv_apply K L) σ

/-- Characterization of the underlying `ℤ`-linear map of `TauCeti.ofAlgebraAutCoindIso`. -/
theorem ofAlgebraAutCoindIso_def :
    (ofAlgebraAutCoindIso K L).hom.hom.toLinearMap =
      (ofAlgebraAutCoindLinearEquiv K L).toLinearMap := rfl

/-- Forward evaluation of `TauCeti.ofAlgebraAutCoindIso` via `Rep.coindBotEquivPi.symm`. -/
theorem ofAlgebraAutCoindIso_hom_hom_apply (x : L) :
    (ofAlgebraAutCoindIso K L).hom.hom x =
      (Rep.coindBotEquivPi ℤ Gal(L/K) K).symm
        (fun τ ↦ (IsGalois.normalBasis K L).repr x τ⁻¹) :=
  ofAlgebraAutCoindLinearEquiv_def K L x

/-- Inverse evaluation of `TauCeti.ofAlgebraAutCoindIso` as a normal-basis sum. -/
@[grind =]
theorem ofAlgebraAutCoindIso_inv_hom_apply (φ : Rep.coindBot ℤ Gal(L/K) K) :
    (ofAlgebraAutCoindIso K L).inv.hom φ =
      ∑ τ : Gal(L/K), Rep.coindBotEquivPi ℤ Gal(L/K) K φ τ⁻¹ • IsGalois.normalBasis K L τ :=
  ofAlgebraAutCoindLinearEquiv_symm_apply K L φ

/-- Pointwise evaluation of `TauCeti.ofAlgebraAutCoindIso` at `τ : Gal(L/K)`. -/
@[grind =]
theorem ofAlgebraAutCoindIso_hom_hom_apply_coe (x : L) (τ : Gal(L/K)) :
    (((ofAlgebraAutCoindIso K L).hom.hom x).1 τ) =
      (IsGalois.normalBasis K L).repr x τ⁻¹ := by
  rw [ofAlgebraAutCoindIso_hom_hom_apply, Rep.coindBotEquivPi_symm_apply_coe]

/-- Positive-degree integral group cohomology `H^{n+1}(Gal(L/K), L)` vanishes for every finite
Galois extension `L / K` and every `n : ℕ`. -/
theorem isZero_groupCohomology_ofAlgebraAut_succ (n : ℕ) :
    IsZero (groupCohomology (Rep.ofAlgebraAut K L) (n + 1)) :=
  (groupCohomology.isZero_coindBot_succ K n).of_iso
    ((groupCohomology.functor ℤ Gal(L/K) (n + 1)).mapIso (ofAlgebraAutCoindIso K L))

/-- Subsingleton instance for positive-degree integral group cohomology `H^{n+1}(Gal(L/K), L)` of a
finite Galois extension `L / K`. -/
instance subsingleton_groupCohomology_ofAlgebraAut_succ (n : ℕ) :
    Subsingleton (groupCohomology (Rep.ofAlgebraAut K L) (n + 1)) :=
  ModuleCat.subsingleton_of_isZero (isZero_groupCohomology_ofAlgebraAut_succ K L n)

/-- All-degree integral Tate cohomology `Ĥ^r(Gal(L/K), L)` vanishes for every finite Galois
extension `L / K` and every `r : ℤ`. -/
theorem isZero_tateCohomology_ofAlgebraAut (r : ℤ) :
    IsZero (tateCohomology (Rep.ofAlgebraAut K L) r) :=
  (TauCeti.TateCohomology.isZero_coindBot K r).of_iso
    ((tateCohomologyFunctor r).mapIso (ofAlgebraAutCoindIso K L))

/-- Subsingleton instance for all-degree integral Tate cohomology `Ĥ^r(Gal(L/K), L)` of a finite
Galois extension `L / K`. -/
instance subsingleton_tateCohomology_ofAlgebraAut (r : ℤ) :
    Subsingleton (tateCohomology (Rep.ofAlgebraAut K L) r) :=
  ModuleCat.subsingleton_of_isZero (isZero_tateCohomology_ofAlgebraAut K L r)

end IntCoind

section TraceSurjectivity

variable (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

/-- For every finite Galois extension `L / K` across arbitrary universes and every `a : K`, there
exists `x : L` whose Galois orbit sum `∑ σ : Gal(L/K), σ x` equals `algebraMap K L a`, deduced
cohomologically from degree-`0` Tate cohomology vanishing `isZero_tateCohomology_galoisLinearRep`
via simultaneous `ULift`. -/
theorem exists_sum_gal_eq_algebraMap (a : K) :
    ∃ x : L, ∑ σ : Gal(L/K), σ x = algebraMap K L a := by
  let _ : Algebra (ULift.{v} K) (ULift.{u} L) := ULift.algebra' K (ULift.{u} L)
  let eK : K ≃+* ULift.{v} K := (ULift.ringEquiv (R := K)).symm
  let eL : L ≃+* ULift.{u} L := (ULift.ringEquiv (R := L)).symm
  have hcomm : (algebraMap (ULift.{v} K) (ULift.{u} L)).comp (eK : K →+* ULift.{v} K) =
      (eL : L →+* ULift.{u} L).comp (algebraMap K L) :=
    ULift.algebraMap_comp_ringEquiv_symm
  have _ : FiniteDimensional (ULift.{v} K) (ULift.{u} L) :=
    Module.Finite.of_equiv_equiv eK eL hcomm
  have _ : IsGalois (ULift.{v} K) (ULift.{u} L) :=
    IsGalois.of_equiv_equiv (f := eK) (g := eL) hcomm
  have hx' : ∃ x' : ULift.{u} L,
      ∑ σ : Gal(ULift.{u} L/ULift.{v} K), σ x' =
        algebraMap (ULift.{v} K) (ULift.{u} L) (ULift.up a) := by
    let y : (galoisLinearRep (ULift.{v} K) (ULift.{u} L)).ρ.invariants :=
      ⟨algebraMap (ULift.{v} K) (ULift.{u} L) (ULift.up a), fun σ ↦ by
        change σ (algebraMap (ULift.{v} K) (ULift.{u} L) (ULift.up a)) =
          algebraMap (ULift.{v} K) (ULift.{u} L) (ULift.up a)
        exact σ.commutes (ULift.up a)⟩
    have hzero : TauCeti.TateCohomology.H0π (galoisLinearRep (ULift.{v} K) (ULift.{u} L)) y = 0 :=
      Subsingleton.elim _ _
    obtain ⟨x', hx'⟩ := (TauCeti.TateCohomology.H0π_eq_zero_iff (y := y)).mp hzero
    refine ⟨x', ?_⟩
    have hx'' : (galoisLinearRep (ULift.{v} K) (ULift.{u} L)).ρ.norm x' =
        algebraMap (ULift.{v} K) (ULift.{u} L) (ULift.up a) := hx'
    rw [Representation.norm, LinearMap.sum_apply] at hx''
    exact hx''
  obtain ⟨x', hx'⟩ := hx'
  refine ⟨x'.down, ?_⟩
  have htr : Algebra.trace K L x'.down =
      eK.symm (Algebra.trace (ULift.{v} K) (ULift.{u} L) x') :=
    Algebra.trace_eq_of_equiv_equiv eK eL hcomm x'.down
  have htr' : algebraMap (ULift.{v} K) (ULift.{u} L)
      (Algebra.trace (ULift.{v} K) (ULift.{u} L) x') =
      algebraMap (ULift.{v} K) (ULift.{u} L) (ULift.up a) := by
    rw [trace_eq_sum_automorphisms, hx']
  have heq : Algebra.trace K L x'.down = a := by
    rw [htr, (algebraMap (ULift.{v} K) (ULift.{u} L)).injective htr']
    rfl
  exact (trace_eq_sum_automorphisms x'.down).symm.trans (congrArg (algebraMap K L) heq)

end TraceSurjectivity

/-! ### 3. All-Degree Continuous Additive Galois Cohomology Vanishing -/

/-- For any Galois extension `L / K`, the Galois group `Gal(L/K)` equipped with the Krull topology
is locally compact (being compact and Hausdorff). -/
theorem locallyCompactSpace_gal (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [IsGalois K L] : LocallyCompactSpace Gal(L/K) := by
  have : R1Space Gal(L/K) := @T2Space.r1Space _ _ krullTopology_t2
  have : WeaklyLocallyCompactSpace Gal(L/K) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  exact WeaklyLocallyCompactSpace.locallyCompactSpace

section ContinuousVanishing

variable (K L : Type u) [Field K] [Field L] [Algebra K L] [IsGalois K L]

private theorem subsingleton_continuousCohomology_succ_quotient_fixedPoints
    (U : OpenNormalSubgroup Gal(L/K)) (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ (Gal(L/K) ⧸ U.toSubgroup)
        (FixedPoints.addSubgroup U.toSubgroup (ForcedDiscrete L)))) := by
  let H : ClosedSubgroup Gal(L/K) := ⟨U.toSubgroup, U.toOpenSubgroup.isClosed⟩
  let F := IntermediateField.fixedField U.toSubgroup
  have : FiniteDimensional K F := by
    refine (InfiniteGalois.isOpen_iff_finite F).1 ?_
    rw [InfiniteGalois.fixingSubgroup_fixedField H]
    exact U.isOpen
  have : DiscreteTopology (Gal(L/K) ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  let _ : DistribMulAction (⊥ : Subgroup Gal(F/K)) K :=
    { smul := fun _ x ↦ x
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl
      smul_zero := fun _ ↦ rfl
      smul_add := fun _ _ _ ↦ rfl }
  let eTop : Gal(L/K) ⧸ U.toSubgroup ≃ₜ* Gal(F/K) :=
    { InfiniteGalois.normalAutEquivQuotient H with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let fAdd : DiscreteCoind Gal(F/K) ⊥ K ≃+
      FixedPoints.addSubgroup U.toSubgroup (ForcedDiscrete L) :=
    { toFun := fun φ ↦
        ⟨ForcedDiscrete.addEquiv L
          ((∑ τ : Gal(F/K), φ τ⁻¹ • IsGalois.normalBasis K F τ : F) : L),
         fun u ↦ by
           have hmem := ((∑ τ : Gal(F/K), φ τ⁻¹ • IsGalois.normalBasis K F τ : F)).2
           have hfix := (IntermediateField.mem_fixedField_iff _ _).1 hmem u.1 u.2
           simpa only [Subgroup.smul_def, ForcedDiscrete.smul_addEquiv, AlgEquiv.smul_def] using
             congrArg (ForcedDiscrete.addEquiv L) hfix⟩
      invFun := fun m ↦
        DiscreteCoind.mk Gal(F/K) ⊥ K
          (fun τ ↦ (IsGalois.normalBasis K F).repr
            ⟨(ForcedDiscrete.addEquiv L).symm m.1,
              (IntermediateField.mem_fixedField_iff _ _).2 fun σ hσ ↦ m.2 ⟨σ, hσ⟩⟩ τ⁻¹)
          (IsLocallyConstant.of_discrete _)
          (fun b τ ↦ by rw [Subsingleton.elim b 1, one_smul, OneMemClass.coe_one, one_mul])
      left_inv := fun φ ↦ by
        ext τ
        simp only [DiscreteCoind.mk_apply, AddEquiv.symm_apply_apply, Subtype.coe_eta]
        rw [(IsGalois.normalBasis K F).repr_sum_self, inv_inv]
      right_inv := fun m ↦ by
        apply Subtype.ext
        simp only [DiscreteCoind.mk_apply, inv_inv, Module.Basis.sum_repr, Subtype.coe_mk,
          AddEquiv.apply_symm_apply]
      map_add' := fun φ ψ ↦ by
        apply Subtype.ext
        simp only [DiscreteCoind.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        rfl }
  have hf : ∀ (q : Gal(L/K) ⧸ U.toSubgroup) (φ : DiscreteCoind Gal(F/K) ⊥ K),
      fAdd (eTop q • φ) = q • fAdd φ := by
    intro q φ
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
    apply Subtype.ext
    have hsmul := U.toSubgroup.fixedPoints_subtype_mk'_smul σ (fAdd φ)
    simp only [QuotientGroup.mk'_apply, AddSubgroup.coe_subtype] at hsmul
    rw [hsmul]
    change ForcedDiscrete.addEquiv L
        ((∑ τ : Gal(F/K), (eTop σ • φ) τ⁻¹ • IsGalois.normalBasis K F τ : F) : L) =
      ForcedDiscrete.addEquiv L
        (σ ((∑ τ : Gal(F/K), φ τ⁻¹ • IsGalois.normalBasis K F τ : F) : L))
    congr 1
    have he (x : F) : ((eTop σ x : F) : L) = σ x := by
      change ((InfiniteGalois.normalAutEquivQuotient H σ x : F) : L) = σ x
      rw [InfiniteGalois.normalAutEquivQuotient_apply]
      exact AlgEquiv.restrictNormal_commutes σ F x
    rw [← he]
    congr 1
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (eTop σ)⁻¹) _ _ fun τ ↦ ?_
    simp only [Equiv.coe_mulLeft, DiscreteCoind.coe_smul, map_smul, normalBasis_smul,
      mul_inv_cancel_left]
    rw [mul_inv_rev, inv_inv]
  exact
    ContinuousCohomology.subsingleton_continuousCohomology_ofDiscreteModule_of_continuousMulEquiv
      eTop fAdd.toIntLinearEquiv hf (n + 1)

/-- For any Galois extension `L / K` (finite or infinite) and every `n : ℕ`, the positive-degree
canonical continuous cohomology `H^{n+1}_cont(Gal(L/K), L)` with discrete additive coefficients
`ForcedDiscrete L` is a subsingleton. -/
instance subsingleton_continuousCohomology_succ_forcedDiscrete (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ Gal(L/K) (ForcedDiscrete L))) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨U, y, rfl⟩ := exists_continuousFiniteQuotientComparisonApp_eq x
  have := subsingleton_continuousCohomology_succ_quotient_fixedPoints K L U n
  rw [Subsingleton.elim y 0, map_zero]

/-- Categorical zero-object form of all-degree continuous additive Galois cohomology vanishing:
`H^{n+1}_cont(Gal(L/K), L) = 0` in `TopModuleCat ℤ` for every Galois extension `L / K` and every
`n : ℕ`. -/
theorem isZero_continuousCohomology_succ_forcedDiscrete (n : ℕ) :
    IsZero (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ Gal(L/K) (ForcedDiscrete L))) :=
  TopModuleCat.isZero_of_subsingleton _

/-- For any Galois extension `L / K`, the explicit continuous second cohomology group
`H^2_cont(Gal(L/K), L)` with discrete additive coefficients `ForcedDiscrete L` vanishes. -/
instance subsingleton_H2_forcedDiscrete :
    Subsingleton (H2 Gal(L/K) (ForcedDiscrete L)) := by
  have := locallyCompactSpace_gal K L
  exact (explicitH2AddEquivContinuousCohomology Gal(L/K) (ForcedDiscrete L)).subsingleton

variable {K L} in
/-- Every continuous inhomogeneous `2`-cocycle `c : Gal(L/K) × Gal(L/K) → L` into `L` with the
discrete topology is the coboundary of a continuous `1`-cochain `b : Gal(L/K) → L`, i.e.
`σ (b τ) - b (σ * τ) + b σ = c (σ, τ)` for all `σ, τ : Gal(L/K)`. -/
theorem exists_continuous_d1_eq_of_isCocycle₂ {c : Gal(L/K) × Gal(L/K) → L}
    (hcont : Continuous fun p : Gal(L/K) × Gal(L/K) ↦ ForcedDiscrete.addEquiv L (c p))
    (hcoc : groupCohomology.IsCocycle₂ c) :
    ∃ b : Gal(L/K) → L,
      Continuous (fun σ : Gal(L/K) ↦ ForcedDiscrete.addEquiv L (b σ)) ∧
        ∀ σ τ : Gal(L/K), σ (b τ) - b (σ * τ) + b σ = c (σ, τ) := by
  have hz : (fun p : Gal(L/K) × Gal(L/K) ↦ ForcedDiscrete.addEquiv L (c p)) ∈
      Z2 Gal(L/K) (ForcedDiscrete L) := by
    refine mem_Z2_iff.2 ⟨hcont, fun g h j ↦ ?_⟩
    simpa only [ForcedDiscrete.smul_addEquiv, ← map_add, AlgEquiv.smul_def] using
      congrArg (ForcedDiscrete.addEquiv L) (hcoc g h j)
  have hzero : (⟨_, hz⟩ : Z2 Gal(L/K) (ForcedDiscrete L)) = (0 : H2 Gal(L/K) (ForcedDiscrete L)) :=
    Subsingleton.elim _ _
  obtain ⟨b', hb'cont, hb'⟩ := mem_B2_iff'.1 (H2pi_eq_zero_iff.1 hzero)
  refine ⟨fun σ ↦ (ForcedDiscrete.addEquiv L).symm (b' σ), ?_, fun σ τ ↦ ?_⟩
  · simpa only [AddEquiv.apply_symm_apply] using hb'cont
  · apply (ForcedDiscrete.addEquiv L).injective
    simpa only [map_add, map_sub, ← AlgEquiv.smul_def, ← ForcedDiscrete.smul_addEquiv,
      AddEquiv.apply_symm_apply] using hb' σ τ

end ContinuousVanishing

section AbsoluteGaloisGroup

variable (K : Type u) [Field K]

/-- For every field `K`, every closed subgroup `H ≤ AbsoluteGaloisGroup K`, and every `n : ℕ`, the
positive-degree continuous cohomology `H^{n+1}_cont(H, K^sep)` vanishes. -/
theorem subsingleton_continuousCohomology_succ_forcedDiscrete_of_isClosed
    (H : Subgroup (AbsoluteGaloisGroup K)) (hH : IsClosed (H : Set (AbsoluteGaloisGroup K)))
    (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ H (ForcedDiscrete (SeparableClosure K)))) := by
  let E := IntermediateField.fixedField H
  have hfix : E.val.fieldRange.fixingSubgroup = H := by
    rw [IntermediateField.fieldRange_val]
    exact InfiniteGalois.fixingSubgroup_fixedField ⟨H, hH⟩
  let eSub : ↥E.val.fieldRange.fixingSubgroup ≃ₜ* H :=
    { MulEquiv.subgroupCongr hfix with
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let eTop : H ≃ₜ* AbsoluteGaloisGroup E :=
    eSub.symm.trans (absoluteGaloisGroupEquivFixingSubgroup K E E.val).symm
  let fAdd : ForcedDiscrete (SeparableClosure E) ≃+ ForcedDiscrete (SeparableClosure K) :=
    (ForcedDiscrete.addEquiv (SeparableClosure E)).symm.trans
      ((separableClosureRingEquiv K E E.val).toAddEquiv.trans
        (ForcedDiscrete.addEquiv (SeparableClosure K)))
  have hf : ∀ (h : H) (m : ForcedDiscrete (SeparableClosure E)),
      fAdd (eTop h • m) = h • fAdd m := by
    intro h m
    obtain ⟨x, rfl⟩ := (ForcedDiscrete.addEquiv (SeparableClosure E)).surjective m
    change ForcedDiscrete.addEquiv (SeparableClosure K)
        (separableClosureRingEquiv K E E.val
          ((absoluteGaloisGroupEquivFixingSubgroup K E E.val).symm (eSub.symm h) x)) =
      ForcedDiscrete.addEquiv (SeparableClosure K)
        ((h : AbsoluteGaloisGroup K) (separableClosureRingEquiv K E E.val x))
    rw [absoluteGaloisGroupEquivFixingSubgroup_symm_apply, RingEquiv.apply_symm_apply]
    rfl
  exact
    ContinuousCohomology.subsingleton_continuousCohomology_ofDiscreteModule_of_continuousMulEquiv
      eTop fAdd.toIntLinearEquiv hf (n + 1)

/-- Categorical zero-object form of positive-degree continuous additive cohomology vanishing on
closed subgroups `H ≤ AbsoluteGaloisGroup K`. -/
theorem isZero_continuousCohomology_succ_forcedDiscrete_of_isClosed
    (H : Subgroup (AbsoluteGaloisGroup K)) (hH : IsClosed (H : Set (AbsoluteGaloisGroup K)))
    (n : ℕ) :
    IsZero (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ H (ForcedDiscrete (SeparableClosure K)))) := by
  have := subsingleton_continuousCohomology_succ_forcedDiscrete_of_isClosed K H hH n
  exact TopModuleCat.isZero_of_subsingleton _

/-- All-degree additive Hilbert 90 for the absolute Galois group: `H^{n+1}_cont(G_K, K^sep)` is a
subsingleton for every `n : ℕ`. -/
instance subsingleton_continuousCohomology_succ_separableClosure (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (ForcedDiscrete (SeparableClosure K)))) :=
  subsingleton_continuousCohomology_succ_forcedDiscrete K (SeparableClosure K) n

/-- All-degree additive Hilbert 90 for the absolute Galois group in `TopModuleCat ℤ`, extending
`TauCeti.additiveHilbert90` from degree `1` to all positive degrees `n + 1 ≥ 1`. -/
theorem isZero_continuousCohomology_succ_separableClosure (n : ℕ) :
    IsZero (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (ForcedDiscrete (SeparableClosure K)))) :=
  isZero_continuousCohomology_succ_forcedDiscrete K (SeparableClosure K) n

end AbsoluteGaloisGroup

/-! ### 4. Boundary Non-Vacuity Witnesses -/

section NonVacuity

/-- Boundary witness in degree `0`: for any field extension `L / K`, degree-`0` continuous additive
Galois cohomology `H^0_cont(Gal(L/K), L)` is nontrivial (`0 ≠ 1` in `L^{Gal(L/K)}`), contrasting
sharply with vanishing in all positive degrees `n + 1 ≥ 1`. -/
instance nontrivial_continuousCohomology_zero_forcedDiscrete (K L : Type u) [Field K] [Field L]
    [Algebra K L] :
    Nontrivial (continuousCohomology 0
      (ofDiscreteModule ℤ Gal(L/K) (ForcedDiscrete L))) := by
  let X := ofDiscreteModule ℤ Gal(L/K) (ForcedDiscrete L)
  have h0 : ∀ σ : Gal(L/K), X.ρ σ (ForcedDiscrete.addEquiv L 0) = ForcedDiscrete.addEquiv L 0 :=
    fun σ ↦ by
      change σ • ForcedDiscrete.addEquiv L 0 = ForcedDiscrete.addEquiv L 0
      rw [ForcedDiscrete.smul_addEquiv, AlgEquiv.smul_def, map_zero]
  have h1 : ∀ σ : Gal(L/K), X.ρ σ (ForcedDiscrete.addEquiv L 1) = ForcedDiscrete.addEquiv L 1 :=
    fun σ ↦ by
      change σ • ForcedDiscrete.addEquiv L 1 = ForcedDiscrete.addEquiv L 1
      rw [ForcedDiscrete.smul_addEquiv, AlgEquiv.smul_def, map_one]
  refine ⟨⟨TauCeti.ContinuousCohomology.degreeZeroClass X (ForcedDiscrete.addEquiv L 0) h0,
    TauCeti.ContinuousCohomology.degreeZeroClass X (ForcedDiscrete.addEquiv L 1) h1, ?_⟩⟩
  intro heq
  have heval := congrArg (fun z ↦ (((ContinuousCohomology.zeroIso X).hom z) : X.V)) heq
  have heval0 := TauCeti.ContinuousCohomology.coe_zeroIso_hom_degreeZeroClass
    (X := X) (ForcedDiscrete.addEquiv L 0) h0
  have heval1 := TauCeti.ContinuousCohomology.coe_zeroIso_hom_degreeZeroClass
    (X := X) (ForcedDiscrete.addEquiv L 1) h1
  exact zero_ne_one ((ForcedDiscrete.addEquiv L).injective (heval0.symm.trans (heval.trans heval1)))

/-- Non-vacuity witness that `Gal(ℂ/ℝ)` is a nontrivial Galois group (`1 ≠ Complex.conjAe`). -/
theorem nontrivial_gal_complex_real : Nontrivial Gal(ℂ/ℝ) :=
  ⟨⟨1, Complex.conjAe, fun h ↦ by
    have hI := congrArg (fun σ : Gal(ℂ/ℝ) ↦ σ Complex.I) h
    simp only [AlgEquiv.one_apply, Complex.conjAe_coe, Complex.conj_I] at hI
    exact Complex.I_ne_zero <| (mul_eq_zero.mp (by linear_combination hI : (2 : ℂ) * Complex.I = 0))
      |>.resolve_left two_ne_zero⟩⟩

/-- Concrete boundary witness over `ℂ / ℝ`: `H^0_cont(Gal(ℂ/ℝ), ℂ)` is nontrivial, whereas
`isZero_continuousCohomology_succ_forcedDiscrete ℝ ℂ n` vanishes for every `n : ℕ`. -/
theorem nontrivial_continuousCohomology_zero_complex :
    Nontrivial (continuousCohomology 0 (ofDiscreteModule ℤ Gal(ℂ/ℝ) (ForcedDiscrete ℂ))) :=
  inferInstance

end NonVacuity

end TauCeti
