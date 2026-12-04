module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.Nilpotent.Basic

import Mathlib.Algebra.Ring.Rat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Principal One-Units, Square-Zero Logarithms, and Formal-Torus Coordinate Pairings

This module develops reusable local-ring, bilinear-algebra, and multivariate power-series
foundations for formal-torus coordinate pairings:

1. **Principal one-units (`1 + m_R`) and square-zero exponential/logarithm**: for a commutative
   local ring `R`, the subgroup `principalUnits R ≤ Rˣ` of units reducing to `1` in the residue
   field, functorial pushforward `principalUnitsMap` along local ring homomorphisms, nilpotent
   one-units `nilpotentOneUnit`, and the canonical first-order exponential `sqZeroExpEquiv` and
   logarithm `sqZeroLogEquiv` on `TrivSqZeroExt K M`.
2. **Multiplicative bilinear pairings and local base change**: multiplicative evaluation
   `mulPairingEval` and local-hom pushforward `baseChangePairing` for biadditive pairings valued
   in `Additive (principalUnits R)`.
3. **Coordinate matrices, rank formulas, and power-series coordinates**: `pairingMatrixEquiv`
   identifying bilinear pairings on `Fin g → Λ` with `Matrix (Fin g) (Fin g) M`, exact rank
   `finrank_coord_pairing_sq` (`g ^ 2`), universal multiplicative formal-torus comultiplication
   `torusComulHom` on `MvPowerSeries (Fin g × Fin g) W`, nilpotent matrix evaluation
   `evalTorusSeries`, and injective parametrization `nilpotentMatrixPairing`.
4. **Symmetry, upper-triangular rank, and pullback compatibility**: transpose characterization
   `IsSymmetricPairing`, upper-triangular coordinate equivalence `symmPairingUpperEquiv`, exact
   symmetric rank `finrank_symmPairing_eq` (`g * (g + 1) / 2`), bilinear pullback compatibility
   `pullbackRight q₁ β = pullbackLeft q₂ α`, and `n`-torsion evaluation criteria.

The geometric classification of connected-étale Barsotti-Tate group extensions is developed
separately in `PaperLib.NumberTheory.AbelianVariety.SerreTate`.
-/

public section

namespace PaperLib.AlgebraicGeometry.AbelianVarieties.OrdinaryPairingLift

/-! ### 1. Formal Multiplicative Group `1 + m_R` and Square-Zero Exponential/Logarithm -/

section FormalMultiplicativeGroup

variable {R S T : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
  [CommRing T] [IsLocalRing T]

variable (R) in
/-- The formal multiplicative group `1 + m_R` of principal one-units of a local ring `R`. -/
noncomputable def principalUnits : Subgroup Rˣ :=
  (Units.map (IsLocalRing.residue R).toMonoidHom).ker

variable (R) in
/-- Unfolding identity for `principalUnits`. -/
theorem principalUnits_def :
    principalUnits R = (Units.map (IsLocalRing.residue R).toMonoidHom).ker := by rfl

/-- A unit `u : Rˣ` belongs to `principalUnits R` iff its residue class equals `1`. -/
theorem mem_principalUnits_res_iff (u : Rˣ) :
    u ∈ principalUnits R ↔ IsLocalRing.residue R (u : R) = 1 := by
  change Units.map (IsLocalRing.residue R).toMonoidHom u = 1 ↔ _
  rw [Units.ext_iff]
  rfl

/-- Maximal-ideal characterization: `u ∈ principalUnits R ↔ (u : R) - 1 ∈ maximalIdeal R`. -/
@[scoped simp]
theorem mem_principalUnits_iff (u : Rˣ) :
    u ∈ principalUnits R ↔ (u : R) - 1 ∈ IsLocalRing.maximalIdeal R := by
  rw [mem_principalUnits_res_iff, ← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]

/-- Over a field `K`, the formal multiplicative group `principalUnits K` is trivial. -/
theorem principalUnits_field_eq_bot (K : Type*) [Field K] : principalUnits K = ⊥ := by
  ext u
  simp only [mem_principalUnits_iff, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot,
    sub_eq_zero, Subgroup.mem_bot]
  rw [Units.ext_iff]
  rfl

/-- Functorial pushforward `principalUnits R →* principalUnits S` along a local ring hom `f`. -/
noncomputable def principalUnitsMap (f : R →+* S) [IsLocalHom f] :
    principalUnits R →* principalUnits S where
  toFun u :=
    ⟨Units.map f.toMonoidHom u.1, by
      rw [mem_principalUnits_iff]
      have hu := (mem_principalUnits_iff u.1).mp u.2
      simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        map_sub, map_one] using map_nonunit f ((u.1 : R) - 1) hu⟩
  map_one' := Subtype.ext (Units.ext (map_one f))
  map_mul' u v := Subtype.ext (Units.ext (map_mul f (u.1 : R) (v.1 : R)))

/-- Underlying ring evaluation of `principalUnitsMap f u`. -/
@[scoped simp]
theorem coe_principalUnitsMap (f : R →+* S) [IsLocalHom f] (u : principalUnits R) :
    ((principalUnitsMap f u : Sˣ) : S) = f (u.1 : R) := by rfl

variable (R) in
/-- Pushforward of `principalUnits` along the identity ring homomorphism is the identity. -/
@[scoped simp]
theorem principalUnitsMap_id :
    principalUnitsMap (RingHom.id R) = MonoidHom.id (principalUnits R) :=
  MonoidHom.ext fun _ ↦ rfl

/-- Pushforward of `principalUnits` respects composition of local ring homomorphisms. -/
theorem principalUnitsMap_comp (f : R →+* S) (g : S →+* T) [IsLocalHom f] [IsLocalHom g] :
    principalUnitsMap (g.comp f) = (principalUnitsMap g).comp (principalUnitsMap f) :=
  MonoidHom.ext fun _ ↦ rfl

/-- Additive pushforward `Additive (principalUnits R) →+ Additive (principalUnits S)`. -/
noncomputable def principalUnitsAddMap (f : R →+* S) [IsLocalHom f] :
    Additive (principalUnits R) →+ Additive (principalUnits S) :=
  MonoidHom.toAdditive (principalUnitsMap f)

/-- Evaluation of `principalUnitsAddMap` in multiplicative coordinates. -/
@[scoped simp]
theorem toMul_principalUnitsAddMap (f : R →+* S) [IsLocalHom f]
    (u : Additive (principalUnits R)) :
    Additive.toMul (principalUnitsAddMap f u) = principalUnitsMap f (Additive.toMul u) := by rfl

/-- Constructs `1 + x ∈ principalUnits R` from `x ∈ maximalIdeal R` with `IsNilpotent x`. -/
noncomputable def nilpotentOneUnit (x : R) (hx : x ∈ IsLocalRing.maximalIdeal R)
    (hnil : IsNilpotent x) : principalUnits R :=
  ⟨hnil.isUnit_one_add.unit, by
    rw [mem_principalUnits_iff, IsUnit.unit_spec, add_sub_cancel_left]
    exact hx⟩

/-- Underlying ring value of `nilpotentOneUnit x hx hnil` equals `1 + x`. -/
@[scoped simp]
theorem coe_nilpotentOneUnit (x : R) (hx : x ∈ IsLocalRing.maximalIdeal R)
    (hnil : IsNilpotent x) :
    ((nilpotentOneUnit x hx hnil : Rˣ) : R) = 1 + x := hnil.isUnit_one_add.unit_spec

variable (R) in
/-- At `x = 0`, the nilpotent one-unit constructor produces `1`. -/
@[scoped simp]
theorem nilpotentOneUnit_zero :
    nilpotentOneUnit (0 : R) (Ideal.zero_mem _) IsNilpotent.zero = 1 :=
  Subtype.ext (Units.ext (by simp [coe_nilpotentOneUnit]))

/-- When `x * y = 0`, nilpotent principal one-units satisfy `(1 + x) * (1 + y) = 1 + (x + y)`. -/
theorem nilpotentOneUnit_mul_sqZero {x y : R}
    (hx : x ∈ IsLocalRing.maximalIdeal R) (hnx : IsNilpotent x)
    (hy : y ∈ IsLocalRing.maximalIdeal R) (hny : IsNilpotent y) (hxy : x * y = 0) :
    nilpotentOneUnit x hx hnx * nilpotentOneUnit y hy hny =
      nilpotentOneUnit (x + y) (Ideal.add_mem _ hx hy)
        ((Commute.all x y).isNilpotent_add hnx hny) := by
  ext
  simp only [Subgroup.coe_mul, Units.val_mul, coe_nilpotentOneUnit]
  calc
    (1 + x) * (1 + y) = 1 + (x + y) + x * y := by
      simp only [add_mul, mul_add, one_mul, mul_one, add_assoc]
    _ = 1 + (x + y) := by rw [hxy, add_zero]

/-- Naturality of `nilpotentOneUnit` under local ring homomorphisms. -/
theorem principalUnitsMap_nilpotent (f : R →+* S) [IsLocalHom f] (x : R)
    (hx : x ∈ IsLocalRing.maximalIdeal R) (hnil : IsNilpotent x) :
    principalUnitsMap f (nilpotentOneUnit x hx hnil) =
      nilpotentOneUnit (f x) (map_nonunit f x hx) (hnil.map f) :=
  Subtype.ext (Units.ext (by simp [coe_principalUnitsMap, coe_nilpotentOneUnit]))

end FormalMultiplicativeGroup

section SquareZeroUnits

/-- The augmentation projection `TrivSqZeroExt R M →+* R` is a local ring homomorphism. -/
scoped instance instLocalHomFst (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] :
    IsLocalHom (TrivSqZeroExt.fstHom R R M).toRingHom :=
  ⟨fun _ hx ↦ TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr hx⟩

/-- For a local ring `R` and central `R`-module `M`, `TrivSqZeroExt R M` is a local ring. -/
scoped instance instLocalTrivSqZero (R M : Type*) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] :
    IsLocalRing (TrivSqZeroExt R M) :=
  RingHom.domain_isLocalRing (TrivSqZeroExt.fstHom R R M).toRingHom

/-- Square-zero formal group law `(1 + inr m₁) * (1 + inr m₂) = 1 + inr (m₁ + m₂)`. -/
@[scoped simp]
theorem tsze_one_add_inr_mul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module Rᵐᵒᵖ M] (m₁ m₂ : M) :
    (1 + TrivSqZeroExt.inr m₁ : TrivSqZeroExt R M) * (1 + TrivSqZeroExt.inr m₂) =
      1 + TrivSqZeroExt.inr (m₁ + m₂) :=
  TrivSqZeroExt.ext (by simp) (by simp [add_comm])

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
  [Module Kᵐᵒᵖ M] [IsCentralScalar K M]

/-- Over a field `K`, `x ∈ maximalIdeal (TrivSqZeroExt K M)` iff `x.fst = 0`. -/
theorem mem_maxIdeal_tsze_iff (x : TrivSqZeroExt K M) :
    x ∈ IsLocalRing.maximalIdeal (TrivSqZeroExt K M) ↔ x.fst = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst,
    isUnit_iff_ne_zero, not_not]

/-- Over a field `K`, `u ∈ principalUnits (TrivSqZeroExt K M)` iff `(u : _).fst = 1`. -/
theorem mem_principalUnits_tsze_iff (u : (TrivSqZeroExt K M)ˣ) :
    u ∈ principalUnits (TrivSqZeroExt K M) ↔ (u : TrivSqZeroExt K M).fst = 1 := by
  rw [mem_principalUnits_iff, mem_maxIdeal_tsze_iff, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one,
    sub_eq_zero]

/-- First-order exponential isomorphism `Multiplicative M ≃* principalUnits (TrivSqZeroExt K M)`. -/
noncomputable def sqZeroExpEquiv : Multiplicative M ≃* principalUnits (TrivSqZeroExt K M) where
  toFun m :=
    ⟨⟨1 + TrivSqZeroExt.inr (Multiplicative.toAdd m),
      1 + TrivSqZeroExt.inr (-Multiplicative.toAdd m),
      TrivSqZeroExt.ext (by simp) (by simp), TrivSqZeroExt.ext (by simp) (by simp)⟩,
      (mem_principalUnits_tsze_iff _).mpr (by simp)⟩
  invFun u := Multiplicative.ofAdd (u.1 : TrivSqZeroExt K M).snd
  left_inv m := by
    change Multiplicative.ofAdd
      ((1 : TrivSqZeroExt K M) + TrivSqZeroExt.inr (Multiplicative.toAdd m)).snd = m
    simp
  right_inv u :=
    Subtype.ext (Units.ext
      (TrivSqZeroExt.ext (by simp [(mem_principalUnits_tsze_iff u.1).mp u.2]) (by simp)))
  map_mul' m₁ m₂ :=
    Subtype.ext (Units.ext
      (tsze_one_add_inr_mul (Multiplicative.toAdd m₁) (Multiplicative.toAdd m₂)).symm)

/-- Underlying ring evaluation of `sqZeroExpEquiv`. -/
@[scoped simp]
theorem coe_sqZeroExpEquiv (m : Multiplicative M) :
    (((sqZeroExpEquiv (K := K) m : principalUnits (TrivSqZeroExt K M)) :
      (TrivSqZeroExt K M)ˣ) : TrivSqZeroExt K M) =
      1 + TrivSqZeroExt.inr (Multiplicative.toAdd m) := by rfl

/-- Evaluation of `(sqZeroExpEquiv).symm` as extraction of the `M`-component. -/
@[scoped simp]
theorem sqZeroExpEquiv_symm_apply (u : principalUnits (TrivSqZeroExt K M)) :
    (sqZeroExpEquiv (K := K) (M := M)).symm u =
      Multiplicative.ofAdd (u.1 : TrivSqZeroExt K M).snd := by rfl

variable (K M) in
/-- First-order logarithm `ℤ`-linear isomorphism to `M` on `TrivSqZeroExt K M` one-units. -/
noncomputable def sqZeroLogEquiv : Additive (principalUnits (TrivSqZeroExt K M)) ≃ₗ[ℤ] M :=
  AddEquiv.toIntLinearEquiv
    { toFun := fun u ↦ ((Additive.toMul u).1 : TrivSqZeroExt K M).snd
      invFun := fun m ↦ Additive.ofMul (sqZeroExpEquiv (K := K) (Multiplicative.ofAdd m))
      left_inv := fun u ↦
        congr_arg Additive.ofMul ((sqZeroExpEquiv (K := K) (M := M)).apply_symm_apply _)
      right_inv := fun m ↦ by
        change ((1 : TrivSqZeroExt K M) + TrivSqZeroExt.inr m).snd = m
        simp
      map_add' := fun u₁ u₂ ↦ by
        have hu₁ := (mem_principalUnits_tsze_iff (Additive.toMul u₁).1).mp (Additive.toMul u₁).2
        have hu₂ := (mem_principalUnits_tsze_iff (Additive.toMul u₂).1).mp (Additive.toMul u₂).2
        change (((Additive.toMul u₁).1 : TrivSqZeroExt K M) * (Additive.toMul u₂).1).snd =
          ((Additive.toMul u₁).1 : TrivSqZeroExt K M).snd +
            ((Additive.toMul u₂).1 : TrivSqZeroExt K M).snd
        simp [hu₁, hu₂, add_comm] }

/-- Pointwise evaluation of `sqZeroLogEquiv` on an additive principal one-unit. -/
@[scoped simp]
theorem sqZeroLogEquiv_apply (u : Additive (principalUnits (TrivSqZeroExt K M))) :
    sqZeroLogEquiv K M u = ((Additive.toMul u).1 : TrivSqZeroExt K M).snd := by rfl

end SquareZeroUnits

/-! ### 2. Multiplicative Bilinear Pairings and Local Base Change -/

section MultiplicativePairing

variable {R S T Tdual : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
  [AddCommGroup T] [AddCommGroup Tdual]

/-- Multiplicative evaluation `q(x, y) ∈ principalUnits R` of an additive pairing `q`. -/
noncomputable def mulPairingEval
    (q : T →ₗ[ℤ] Tdual →ₗ[ℤ] Additive (principalUnits R)) (x : T) (y : Tdual) :
    principalUnits R := Additive.toMul (q x y)

/-- Multiplicative left-additivity of `mulPairingEval` in `principalUnits R`. -/
@[scoped simp]
theorem mulPairingEval_add_left
    (q : T →ₗ[ℤ] Tdual →ₗ[ℤ] Additive (principalUnits R)) (x₁ x₂ : T) (y : Tdual) :
    mulPairingEval q (x₁ + x₂) y = mulPairingEval q x₁ y * mulPairingEval q x₂ y := by
  simp [mulPairingEval, map_add]

/-- Multiplicative right-additivity of `mulPairingEval` in `principalUnits R`. -/
@[scoped simp]
theorem mulPairingEval_add_right
    (q : T →ₗ[ℤ] Tdual →ₗ[ℤ] Additive (principalUnits R)) (x : T) (y₁ y₂ : Tdual) :
    mulPairingEval q x (y₁ + y₂) = mulPairingEval q x y₁ * mulPairingEval q x y₂ := by
  simp [mulPairingEval, map_add]

/-- Natural-number bilinearity of `mulPairingEval` as powers in `principalUnits R`. -/
theorem mulPairingEval_nsmul
    (q : T →ₗ[ℤ] Tdual →ₗ[ℤ] Additive (principalUnits R)) (n : ℕ) (x : T) (y : Tdual) :
    mulPairingEval q (n • x) y = (mulPairingEval q x y) ^ n ∧
      mulPairingEval q x (n • y) = (mulPairingEval q x y) ^ n :=
  ⟨by simp [mulPairingEval], by simp [mulPairingEval]⟩

/-- Integer-scalar bilinearity of `mulPairingEval` as exponentiation in `principalUnits R`. -/
theorem mulPairingEval_zsmul
    (q : T →ₗ[ℤ] Tdual →ₗ[ℤ] Additive (principalUnits R)) (n : ℤ) (x : T) (y : Tdual) :
    mulPairingEval q (n • x) y = (mulPairingEval q x y) ^ n ∧
      mulPairingEval q x (n • y) = (mulPairingEval q x y) ^ n :=
  ⟨by simp [mulPairingEval], by simp [mulPairingEval]⟩

/-- Functorial base change of a multiplicative pairing along a local ring homomorphism `f`. -/
noncomputable def baseChangePairing (f : R →+* S) [IsLocalHom f]
    (q : T →ₗ[ℤ] Tdual →ₗ[ℤ] Additive (principalUnits R)) :
    T →ₗ[ℤ] Tdual →ₗ[ℤ] Additive (principalUnits S) :=
  ((LinearMap.llcomp ℤ Tdual (Additive (principalUnits R)) (Additive (principalUnits S)))
    (principalUnitsAddMap f).toIntLinearMap).comp q

/-- Multiplicative evaluation of `baseChangePairing f q` pushes forward via `principalUnitsMap`. -/
@[scoped simp]
theorem mulEval_baseChangePairing (f : R →+* S) [IsLocalHom f]
    (q : T →ₗ[ℤ] Tdual →ₗ[ℤ] Additive (principalUnits R)) (x : T) (y : Tdual) :
    mulPairingEval (baseChangePairing f q) x y = principalUnitsMap f (mulPairingEval q x y) := by
  rfl

end MultiplicativePairing

/-! ### 3. Coordinate Matrices, Rank `g^2`, and Formal-Torus Power-Series Coordinates -/

section CoordinateMatrixRank

variable {Λ M : Type*} [CommSemiring Λ] [AddCommMonoid M] [Module Λ M]

/-- Coordinate matrix `Λ`-linear equivalence evaluating a bilinear pairing on basis vectors. -/
def pairingMatrixEquiv (g : ℕ) :
    ((Fin g → Λ) →ₗ[Λ] (Fin g → Λ) →ₗ[Λ] M) ≃ₗ[Λ] Matrix (Fin g) (Fin g) M where
  toFun q := Matrix.of fun i j ↦ q (Pi.single i 1) (Pi.single j 1)
  invFun A :=
    LinearMap.mk₂ Λ (fun v w ↦ ∑ i : Fin g, ∑ j : Fin g, (v i * w j) • A i j)
      (fun _ _ _ ↦ by simp_rw [Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib])
      (fun _ _ _ ↦ by simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_smul, ← Finset.smul_sum])
      (fun _ _ _ ↦ by simp_rw [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib])
      (fun _ _ _ ↦ by
        simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_smul, ← Finset.smul_sum])
  left_inv q := by
    refine LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
    change (∑ i : Fin g, ∑ j : Fin g,
      (v i * w j) • q (Pi.single i 1) (Pi.single j 1)) = q v w
    have hv : v = ∑ i : Fin g, v i • Pi.single i (1 : Λ) := funext fun k ↦ by simp [Pi.single_apply]
    have hw : w = ∑ j : Fin g, w j • Pi.single j (1 : Λ) := funext fun k ↦ by simp [Pi.single_apply]
    conv_rhs => rw [hv, hw]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [mul_comm (w _)]
  right_inv A := by
    ext i j
    simp only [Matrix.of_apply, LinearMap.mk₂_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb, mul_zero, zero_smul]
      · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [Pi.single_eq_of_ne ha, zero_mul, zero_smul]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  map_add' _ _ := Matrix.ext fun _ _ ↦ rfl
  map_smul' _ _ := Matrix.ext fun _ _ ↦ rfl

/-- Entry `(i, j)` of `pairingMatrixEquiv g q` equals `q (Pi.single i 1) (Pi.single j 1)`. -/
@[scoped simp]
theorem pairingMatrixEquiv_apply (g : ℕ) (q : (Fin g → Λ) →ₗ[Λ] (Fin g → Λ) →ₗ[Λ] M)
    (i j : Fin g) :
    pairingMatrixEquiv g q i j = q (Pi.single i 1) (Pi.single j 1) := by rfl

/-- Explicit bilinear expansion of `(pairingMatrixEquiv g).symm A`. -/
theorem pairingMatrixEquiv_symm_apply (g : ℕ) (A : Matrix (Fin g) (Fin g) M) (v w : Fin g → Λ) :
    (pairingMatrixEquiv g).symm A v w = ∑ i : Fin g, ∑ j : Fin g, (v i * w j) • A i j := by rfl

/-- Over any field `K` and `g : ℕ`, the bilinear coordinate pairing space
`(Fin g → K) →ₗ[K] (Fin g → K) →ₗ[K] K` has exact dimension `g ^ 2`. -/
theorem finrank_coord_pairing_sq (K : Type*) [Field K] (g : ℕ) :
    Module.finrank K ((Fin g → K) →ₗ[K] (Fin g → K) →ₗ[K] K) = g ^ 2 := by
  rw [(pairingMatrixEquiv (Λ := K) (M := K) g).finrank_eq]
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]

end CoordinateMatrixRank

section PowerSeriesCoordinates

variable {W R : Type*} [CommRing W] [CommRing R] [Algebra W R]

variable (W) in
/-- Formal multiplicative comultiplication series `X_{i,j} + Y_{i,j} + X_{i,j} Y_{i,j}`. -/
noncomputable def torusComulSeries (g : ℕ) (i j : Fin g) :
    MvPowerSeries (Bool × Fin g × Fin g) W :=
  MvPowerSeries.X (false, i, j) + MvPowerSeries.X (true, i, j) +
    MvPowerSeries.X (false, i, j) * MvPowerSeries.X (true, i, j)

variable (W) in
/-- Multiplicative formal group law `(1 + X_{i,j})(1 + Y_{i,j}) - 1 = torusComulSeries W g i j`. -/
theorem torusComul_mul_sub_one (g : ℕ) (i j : Fin g) :
    (1 + MvPowerSeries.X (false, i, j) : MvPowerSeries (Bool × Fin g × Fin g) W) *
        (1 + MvPowerSeries.X (true, i, j)) - 1 = torusComulSeries W g i j := by
  simp only [torusComulSeries, add_mul, mul_add, one_mul, mul_one]
  abel

variable (W) in
/-- Universal formal-torus comultiplication `W`-algebra homomorphism. -/
noncomputable def torusComulHom (g : ℕ) :
    MvPowerSeries (Fin g × Fin g) W →ₐ[W] MvPowerSeries (Bool × Fin g × Fin g) W :=
  MvPowerSeries.substAlgHom (R := W)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero
      (a := fun p : Fin g × Fin g ↦ torusComulSeries W g p.1 p.2)
      (fun p ↦ by simp [torusComulSeries]))

variable (W) in
/-- Comultiplication sends `MvPowerSeries.X (i, j)` to `torusComulSeries W g i j`. -/
@[scoped simp]
theorem torusComulHom_var (g : ℕ) (i j : Fin g) :
    torusComulHom W g (MvPowerSeries.X (i, j)) = torusComulSeries W g i j :=
  MvPowerSeries.substAlgHom_X _ (i, j)

variable (W) in
/-- Comultiplication is multiplicative on group-like coordinates `1 + X_{i,j}`. -/
theorem torusComulHom_one_add (g : ℕ) (i j : Fin g) :
    torusComulHom W g (1 + MvPowerSeries.X (i, j)) =
      (1 + MvPowerSeries.X (false, i, j)) * (1 + MvPowerSeries.X (true, i, j)) := by
  rw [map_add, map_one, torusComulHom_var, ← torusComul_mul_sub_one, add_sub_cancel]

/-- Universal formal-torus coordinate evaluation `MvPowerSeries (Fin g × Fin g) W →ₐ[W] R`
associated to a matrix `M : Matrix (Fin g) (Fin g) R` of nilpotent elements. -/
noncomputable def evalTorusSeries (g : ℕ) (M : Matrix (Fin g) (Fin g) R)
    (hM : ∀ i j, IsNilpotent (M i j)) : MvPowerSeries (Fin g × Fin g) W →ₐ[W] R :=
  have ha : MvPowerSeries.HasSubst
      (fun p : Fin g × Fin g ↦ MvPowerSeries.C (σ := Fin g × Fin g) (M p.1 p.2)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_nilpotent (fun p ↦ by simp [hM p.1 p.2])
  { toRingHom :=
      (MvPowerSeries.constantCoeff (σ := Fin g × Fin g) (R := R)).comp
        (MvPowerSeries.substAlgHom (R := W) ha).toRingHom
    commutes' := fun w ↦ by
      change MvPowerSeries.constantCoeff
        (MvPowerSeries.substAlgHom (R := W) ha (algebraMap W _ w)) = algebraMap W R w
      rw [AlgHom.commutes]
      rfl }

/-- Evaluating `evalTorusSeries` on `MvPowerSeries.X (i, j)` yields `M i j`. -/
@[scoped simp]
theorem evalTorusSeries_var (g : ℕ) (M : Matrix (Fin g) (Fin g) R)
    (hM : ∀ i j, IsNilpotent (M i j)) (i j : Fin g) :
    evalTorusSeries (W := W) g M hM (MvPowerSeries.X (i, j)) = M i j := by
  unfold evalTorusSeries
  simp only [AlgHom.coe_mk, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  rw [MvPowerSeries.substAlgHom_X]
  simp

/-- Evaluating `evalTorusSeries` on `1 + X_{i,j}` produces `1 + M i j`. -/
theorem evalTorusSeries_one_add (g : ℕ) (M : Matrix (Fin g) (Fin g) R)
    (hM : ∀ i j, IsNilpotent (M i j)) (i j : Fin g) :
    evalTorusSeries (W := W) g M hM (1 + MvPowerSeries.X (i, j)) = 1 + M i j := by
  rw [map_add, map_one, evalTorusSeries_var]

/-- Constructs a formal-torus coordinate pairing from nilpotent maximal-ideal entries. -/
noncomputable def nilpotentMatrixPairing [IsLocalRing R] (g : ℕ) (M : Matrix (Fin g) (Fin g) R)
    (hmax : ∀ i j, M i j ∈ IsLocalRing.maximalIdeal R) (hnil : ∀ i j, IsNilpotent (M i j)) :
    (Fin g → ℤ) →ₗ[ℤ] (Fin g → ℤ) →ₗ[ℤ] Additive (principalUnits R) :=
  (pairingMatrixEquiv (Λ := ℤ) g).symm
    (Matrix.of fun i j ↦ Additive.ofMul (nilpotentOneUnit (M i j) (hmax i j) (hnil i j)))

/-- Multiplicative evaluation of `nilpotentMatrixPairing` on `(e_i, e_j)` equals `1 + M i j`. -/
theorem mulEval_nilpotentMatrix [IsLocalRing R] (g : ℕ) (M : Matrix (Fin g) (Fin g) R)
    (hmax : ∀ i j, M i j ∈ IsLocalRing.maximalIdeal R) (hnil : ∀ i j, IsNilpotent (M i j))
    (i j : Fin g) :
    ((mulPairingEval (nilpotentMatrixPairing g M hmax hnil)
        (Pi.single i 1) (Pi.single j 1) : Rˣ) : R) =
      evalTorusSeries (W := ℤ) g M hnil (1 + MvPowerSeries.X (i, j)) := by
  have hentry : nilpotentMatrixPairing g M hmax hnil (Pi.single i 1) (Pi.single j 1) =
      Additive.ofMul (nilpotentOneUnit (M i j) (hmax i j) (hnil i j)) := by
    rw [← pairingMatrixEquiv_apply, nilpotentMatrixPairing, LinearEquiv.apply_symm_apply]
    rfl
  rw [mulPairingEval, hentry, toMul_ofMul, coe_nilpotentOneUnit, evalTorusSeries_one_add]

/-- Injectivity of nilpotent formal-torus coordinate parametrization. -/
theorem nilpotentMatrixPairing_inj [IsLocalRing R] (g : ℕ) {M₁ M₂ : Matrix (Fin g) (Fin g) R}
    (hmax₁ : ∀ i j, M₁ i j ∈ IsLocalRing.maximalIdeal R) (hnil₁ : ∀ i j, IsNilpotent (M₁ i j))
    (hmax₂ : ∀ i j, M₂ i j ∈ IsLocalRing.maximalIdeal R) (hnil₂ : ∀ i j, IsNilpotent (M₂ i j)) :
    nilpotentMatrixPairing g M₁ hmax₁ hnil₁ = nilpotentMatrixPairing g M₂ hmax₂ hnil₂ ↔
      M₁ = M₂ := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hij := congr_arg
    (fun q ↦ (((mulPairingEval q (Pi.single i 1) (Pi.single j 1) : principalUnits R) : Rˣ) : R)) h
  have h₁ := (mulEval_nilpotentMatrix g M₁ hmax₁ hnil₁ i j).trans
    (evalTorusSeries_one_add (W := ℤ) g M₁ hnil₁ i j)
  have h₂ := (mulEval_nilpotentMatrix g M₂ hmax₂ hnil₂ i j).trans
    (evalTorusSeries_one_add (W := ℤ) g M₂ hnil₂ i j)
  exact add_left_cancel (h₁.symm.trans (hij.trans h₂))

end PowerSeriesCoordinates

/-! ### 4. Symmetry, Upper-Triangular Rank, Pullback Compatibility, and Torsion Criteria -/

section DualAndSymmetry

variable {Λ T Tdual M : Type*} [CommSemiring Λ]
  [AddCommMonoid T] [Module Λ T] [AddCommMonoid Tdual] [Module Λ Tdual]
  [AddCommMonoid M] [Module Λ M]

/-- In standard coordinates on `Fin g → Λ`, argument flip corresponds to matrix transpose. -/
theorem pairingMatrixEquiv_flip (g : ℕ) (q : (Fin g → Λ) →ₗ[Λ] (Fin g → Λ) →ₗ[Λ] M) :
    pairingMatrixEquiv g q.flip = (pairingMatrixEquiv g q).transpose :=
  Matrix.ext fun _ _ ↦ rfl

/-- Symmetry predicate `q.flip = q` for a bilinear pairing on `T`. -/
def IsSymmetricPairing (q : T →ₗ[Λ] T →ₗ[Λ] M) : Prop := q.flip = q

/-- Pointwise symmetry characterization of `IsSymmetricPairing`. -/
theorem isSymmetricPairing_iff (q : T →ₗ[Λ] T →ₗ[Λ] M) :
    IsSymmetricPairing q ↔ ∀ x y : T, q x y = q y x := by
  rw [IsSymmetricPairing, LinearMap.ext_iff]
  exact ⟨fun h x y ↦ LinearMap.congr_fun (h y) x,
    fun h y ↦ LinearMap.ext fun x ↦ h x y⟩

/-- Coordinate matrix characterization: `IsSymmetricPairing q ↔ (pairingMatrixEquiv g q).IsSymm`. -/
theorem isSymmetricPairing_iff_symm (g : ℕ) (q : (Fin g → Λ) →ₗ[Λ] (Fin g → Λ) →ₗ[Λ] M) :
    IsSymmetricPairing q ↔ (pairingMatrixEquiv g q).IsSymm := by
  rw [IsSymmetricPairing, Matrix.IsSymm, ← pairingMatrixEquiv_flip,
    (pairingMatrixEquiv g).injective.eq_iff]

end DualAndSymmetry

section SymmetricModuliRank

variable {Λ M : Type*} [CommRing Λ] [AddCommGroup M] [Module Λ M]

variable (Λ M) in
/-- Submodule of symmetric bilinear pairings on `Fin g → Λ`. -/
def symmPairingSubmodule (g : ℕ) : Submodule Λ ((Fin g → Λ) →ₗ[Λ] (Fin g → Λ) →ₗ[Λ] M) where
  carrier := {q | IsSymmetricPairing q}
  zero_mem' := rfl
  add_mem' {q₁ q₂} h₁ h₂ := by
    change q₁.flip + q₂.flip = q₁ + q₂
    rw [h₁, h₂]
  smul_mem' c {q} hq := by
    change c • q.flip = c • q
    rw [hq]

/-- Membership characterization for `symmPairingSubmodule`. -/
@[scoped simp]
theorem mem_symmPairingSubmodule_iff (g : ℕ) (q : (Fin g → Λ) →ₗ[Λ] (Fin g → Λ) →ₗ[Λ] M) :
    q ∈ symmPairingSubmodule Λ M g ↔ IsSymmetricPairing q := Iff.rfl

variable (Λ M) in
/-- `Λ`-linear isomorphism between `symmPairingSubmodule Λ M g` and upper-triangular entries. -/
def symmPairingUpperEquiv (g : ℕ) :
    symmPairingSubmodule Λ M g ≃ₗ[Λ] ({p : Fin g × Fin g // p.1 ≤ p.2} → M) where
  toFun q p := pairingMatrixEquiv g q.1 p.1.1 p.1.2
  invFun f :=
    ⟨(pairingMatrixEquiv g).symm
        (Matrix.of fun i j ↦
          if hij : i ≤ j then f ⟨(i, j), hij⟩ else f ⟨(j, i), le_of_not_ge hij⟩),
      by
        rw [mem_symmPairingSubmodule_iff, isSymmetricPairing_iff_symm, LinearEquiv.apply_symm_apply]
        ext i j
        simp only [Matrix.transpose_apply, Matrix.of_apply]
        by_cases hij : j ≤ i
        · by_cases hji : i ≤ j
          · have heq : i = j := le_antisymm hji hij
            subst heq
            simp
          · simp [hij, hji]
        · simp [hij, le_of_not_ge hij]⟩
  left_inv q := by
    ext1
    apply (pairingMatrixEquiv g).injective
    rw [LinearEquiv.apply_symm_apply]
    ext i j
    simp only [Matrix.of_apply]
    split_ifs with hij
    · rfl
    · exact congr_fun (congr_fun ((isSymmetricPairing_iff_symm g q.1).mp q.2) i) j
  right_inv f := by
    ext ⟨⟨i, j⟩, hij⟩
    change pairingMatrixEquiv g ((pairingMatrixEquiv g).symm
      (Matrix.of fun a b ↦
        if hab : a ≤ b then f ⟨(a, b), hab⟩ else f ⟨(b, a), le_of_not_ge hab⟩)) i j =
      f ⟨(i, j), hij⟩
    rw [LinearEquiv.apply_symm_apply]
    simp only [Matrix.of_apply, hij, ↓reduceDIte]
  map_add' _ _ := funext fun _ ↦ rfl
  map_smul' _ _ := funext fun _ ↦ rfl

/-- Upper-triangular coordinate evaluation of `symmPairingUpperEquiv`. -/
@[scoped simp]
theorem symmPairingUpperEquiv_apply (g : ℕ) (q : symmPairingSubmodule Λ M g)
    (p : {p : Fin g × Fin g // p.1 ≤ p.2}) :
    symmPairingUpperEquiv Λ M g q p = q.1 (Pi.single p.1.1 1) (Pi.single p.1.2 1) := by rfl

private theorem card_upper_tri (g : ℕ) :
    Fintype.card {p : Fin g × Fin g // p.1 ≤ p.2} = g * (g + 1) / 2 := by
  let U : Finset (Fin g × Fin g) := Finset.univ.filter (fun p ↦ p.1 ≤ p.2)
  let L : Finset (Fin g × Fin g) := Finset.univ.filter (fun p ↦ p.2 ≤ p.1)
  have hcard : Fintype.card {p : Fin g × Fin g // p.1 ≤ p.2} = U.card :=
    Fintype.card_of_subtype U (fun _ ↦ Finset.mem_filter_univ _)
  have hunion : U ∪ L = Finset.univ := by
    ext p
    simp only [U, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_total p.1 p.2
  have hinter : U ∩ L = Finset.univ.image (fun i : Fin g ↦ (i, i)) := by
    ext ⟨i, j⟩
    simp only [U, L, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨hij, hji⟩ ↦ ⟨i, rfl, le_antisymm hij hji⟩,
      fun ⟨_, hk₁, hk₂⟩ ↦ ⟨hk₁ ▸ hk₂ ▸ le_rfl, hk₁ ▸ hk₂ ▸ le_rfl⟩⟩
  have hswap : L = U.image Prod.swap := by
    ext ⟨i, j⟩
    simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.swap,
      Prod.exists, Prod.mk.injEq]
    exact ⟨fun hji ↦ ⟨j, i, hji, rfl, rfl⟩, fun ⟨_, _, hab, rfl, rfl⟩ ↦ hab⟩
  have hLcard : L.card = U.card := by
    rw [hswap, Finset.card_image_of_injective _ Prod.swap_injective]
  have hDcard : (U ∩ L).card = g := by
    rw [hinter, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  have hUunionL : (U ∪ L).card = g * g := by
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have htwo : 2 * U.card = g * (g + 1) := by
    have hsum := Finset.card_union_add_card_inter U L
    rw [hUunionL, hDcard, hLcard] at hsum
    linarith
  rw [hcard, ← htwo, Nat.mul_div_right _ zero_lt_two]

/-- Over any field `K` and `g : ℕ`, the symmetric bilinear pairing space
`symmPairingSubmodule K K g` has exact dimension `g * (g + 1) / 2`. -/
theorem finrank_symmPairing_eq (K : Type*) [Field K] (g : ℕ) :
    Module.finrank K (symmPairingSubmodule K K g) = g * (g + 1) / 2 := by
  rw [(symmPairingUpperEquiv K K g).finrank_eq, Module.finrank_fintype_fun_eq_card]
  exact card_upper_tri g

end SymmetricModuliRank

section PullbackCompatibility

variable {Λ T₁ T₁dual T₂ T₂dual T₃ T₃dual M : Type*} [CommSemiring Λ]
  [AddCommMonoid T₁] [Module Λ T₁] [AddCommMonoid T₁dual] [Module Λ T₁dual]
  [AddCommMonoid T₂] [Module Λ T₂] [AddCommMonoid T₂dual] [Module Λ T₂dual]
  [AddCommMonoid T₃] [Module Λ T₃] [AddCommMonoid T₃dual] [Module Λ T₃dual]
  [AddCommMonoid M] [Module Λ M]

/-- Left pullback of a bilinear pairing `q₂` along `α : T₁ →ₗ[Λ] T₂`. -/
def pullbackLeft (q₂ : T₂ →ₗ[Λ] T₂dual →ₗ[Λ] M) (α : T₁ →ₗ[Λ] T₂) :
    T₁ →ₗ[Λ] T₂dual →ₗ[Λ] M := q₂.comp α

/-- Evaluation of `pullbackLeft q₂ α`. -/
@[scoped simp]
theorem pullbackLeft_apply (q₂ : T₂ →ₗ[Λ] T₂dual →ₗ[Λ] M) (α : T₁ →ₗ[Λ] T₂)
    (x : T₁) (y : T₂dual) : pullbackLeft q₂ α x y = q₂ (α x) y := by rfl

/-- Right pullback of a bilinear pairing `q₁` along `β : T₂dual →ₗ[Λ] T₁dual`. -/
def pullbackRight (q₁ : T₁ →ₗ[Λ] T₁dual →ₗ[Λ] M) (β : T₂dual →ₗ[Λ] T₁dual) :
    T₁ →ₗ[Λ] T₂dual →ₗ[Λ] M := q₁.compl₂ β

/-- Evaluation of `pullbackRight q₁ β`. -/
@[scoped simp]
theorem pullbackRight_apply (q₁ : T₁ →ₗ[Λ] T₁dual →ₗ[Λ] M) (β : T₂dual →ₗ[Λ] T₁dual)
    (x : T₁) (y : T₂dual) : pullbackRight q₁ β x y = q₁ x (β y) := by rfl

/-- Pointwise adjoint compatibility criterion for bilinear pullbacks. -/
theorem pullbackRight_eq_pullbackLeft_iff (α : T₁ →ₗ[Λ] T₂) (β : T₂dual →ₗ[Λ] T₁dual)
    (q₁ : T₁ →ₗ[Λ] T₁dual →ₗ[Λ] M) (q₂ : T₂ →ₗ[Λ] T₂dual →ₗ[Λ] M) :
    pullbackRight q₁ β = pullbackLeft q₂ α ↔
      ∀ (x : T₁) (y : T₂dual), q₁ x (β y) = q₂ (α x) y := by
  simp only [LinearMap.ext_iff, pullbackRight_apply, pullbackLeft_apply]

/-- Multiplicative `principalUnits R` form of bilinear pullback compatibility. -/
theorem pullbackRight_eq_pullbackLeft_mul_iff {R S₁ S₁dual S₂ S₂dual : Type*}
    [CommRing R] [IsLocalRing R]
    [AddCommGroup S₁] [AddCommGroup S₁dual] [AddCommGroup S₂] [AddCommGroup S₂dual]
    (α : S₁ →ₗ[ℤ] S₂) (β : S₂dual →ₗ[ℤ] S₁dual)
    (q₁ : S₁ →ₗ[ℤ] S₁dual →ₗ[ℤ] Additive (principalUnits R))
    (q₂ : S₂ →ₗ[ℤ] S₂dual →ₗ[ℤ] Additive (principalUnits R)) :
    pullbackRight q₁ β = pullbackLeft q₂ α ↔
      ∀ (x : S₁) (y : S₂dual), mulPairingEval q₁ x (β y) = mulPairingEval q₂ (α x) y := by
  rw [pullbackRight_eq_pullbackLeft_iff]
  exact forall₂_congr fun _ _ ↦ Additive.toMul.injective.eq_iff.symm

/-- The identity maps are compatible with every bilinear pairing `q`. -/
theorem pullbackRight_eq_pullbackLeft_id (q : T₁ →ₗ[Λ] T₁dual →ₗ[Λ] M) :
    pullbackRight q LinearMap.id = pullbackLeft q LinearMap.id :=
  (pullbackRight_eq_pullbackLeft_iff _ _ _ _).mpr fun _ _ ↦ rfl

/-- Pullback compatibility is closed under composition of linear map pairs. -/
theorem pullbackRight_eq_pullbackLeft_comp
    {α₁ : T₁ →ₗ[Λ] T₂} {β₁ : T₂dual →ₗ[Λ] T₁dual}
    {α₂ : T₂ →ₗ[Λ] T₃} {β₂ : T₃dual →ₗ[Λ] T₂dual}
    {q₁ : T₁ →ₗ[Λ] T₁dual →ₗ[Λ] M} {q₂ : T₂ →ₗ[Λ] T₂dual →ₗ[Λ] M}
    {q₃ : T₃ →ₗ[Λ] T₃dual →ₗ[Λ] M}
    (h₁ : pullbackRight q₁ β₁ = pullbackLeft q₂ α₁)
    (h₂ : pullbackRight q₂ β₂ = pullbackLeft q₃ α₂) :
    pullbackRight q₁ (β₁.comp β₂) = pullbackLeft q₃ (α₂.comp α₁) := by
  rw [pullbackRight_eq_pullbackLeft_iff] at h₁ h₂ ⊢
  intro x z
  exact (h₁ x (β₂ z)).trans (h₂ (α₁ x) z)

/-- Flip symmetry of bilinear pullback compatibility. -/
theorem pullbackRight_eq_pullbackLeft_flip (α : T₁ →ₗ[Λ] T₂) (β : T₂dual →ₗ[Λ] T₁dual)
    (q₁ : T₁ →ₗ[Λ] T₁dual →ₗ[Λ] M) (q₂ : T₂ →ₗ[Λ] T₂dual →ₗ[Λ] M) :
    pullbackRight q₂.flip α = pullbackLeft q₁.flip β ↔
      pullbackRight q₁ β = pullbackLeft q₂ α := by
  simp only [pullbackRight_eq_pullbackLeft_iff, LinearMap.flip_apply]
  exact ⟨fun h x y ↦ (h y x).symm, fun h y x ↦ (h x y).symm⟩

/-- Mixed pullback compatibility between `pullbackLeft q₀ α` and `pullbackRight q₀ β`. -/
theorem pullbackRight_pullbackLeft (α : T₁ →ₗ[Λ] T₂) (β : T₂dual →ₗ[Λ] T₁dual)
    (q₀ : T₂ →ₗ[Λ] T₁dual →ₗ[Λ] M) :
    pullbackRight (pullbackLeft q₀ α) β = pullbackLeft (pullbackRight q₀ β) α :=
  (pullbackRight_eq_pullbackLeft_iff _ _ _ _).mpr fun _ _ ↦ rfl

/-- Zero bilinear pairings satisfy pullback compatibility for every pair `(α, β)`. -/
theorem pullbackRight_zero_eq_pullbackLeft_zero (α : T₁ →ₗ[Λ] T₂) (β : T₂dual →ₗ[Λ] T₁dual) :
    pullbackRight (0 : T₁ →ₗ[Λ] T₁dual →ₗ[Λ] M) β =
      pullbackLeft (0 : T₂ →ₗ[Λ] T₂dual →ₗ[Λ] M) α :=
  (pullbackRight_eq_pullbackLeft_iff _ _ _ _).mpr fun _ _ ↦ by simp

/-- Multiplicative `n`-torsion point vanishing criterion for `principalUnits R`-valued pairings. -/
theorem torsion_point_mulPairingEval_eq_one_iff {R S Sdual : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup S] [AddCommGroup Sdual] (n : ℕ)
    (q : S →ₗ[ℤ] Sdual →ₗ[ℤ] Additive (principalUnits R)) (x : S) :
    (∀ y : Sdual, mulPairingEval q (n • x) y = 1) ↔
      ∀ y : Sdual, (mulPairingEval q x y) ^ n = 1 := by
  refine forall_congr' fun y ↦ ?_
  rw [(mulPairingEval_nsmul q n x y).1]

/-- Global `n`-torsion vanishing criterion for bilinear pairings. -/
theorem nsmul_pairing_eq_zero_iff (n : ℕ) (q : T₁ →ₗ[Λ] T₁dual →ₗ[Λ] M) :
    (∀ (x : T₁) (y : T₁dual), q (n • x) y = 0) ↔ n • q = 0 := by
  constructor
  · intro h
    ext x y
    simpa [map_nsmul] using h x y
  · intro h x y
    have hxy := LinearMap.congr_fun (LinearMap.congr_fun h x) y
    simpa [map_nsmul] using hxy

end PullbackCompatibility

/-! ### 5. Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private theorem exists_nonVacuous_principalUnits_witness :
    ∃ u v : principalUnits (TrivSqZeroExt ℚ ℚ),
      u ≠ v ∧
        sqZeroLogEquiv ℚ ℚ (Additive.ofMul u) = 1 ∧
        sqZeroLogEquiv ℚ ℚ (Additive.ofMul (u * v)) = 3 := by
  refine ⟨sqZeroExpEquiv (K := ℚ) (M := ℚ) (Multiplicative.ofAdd (1 : ℚ)),
    sqZeroExpEquiv (K := ℚ) (M := ℚ) (Multiplicative.ofAdd (2 : ℚ)), ?_,
    by simp [coe_sqZeroExpEquiv], ?_⟩
  · intro h
    have heq := congr_arg (fun w ↦ (w.1 : TrivSqZeroExt ℚ ℚ).snd) h
    simp [coe_sqZeroExpEquiv] at heq
  · rw [sqZeroLogEquiv_apply, toMul_ofMul]
    simp [coe_sqZeroExpEquiv]
    norm_num

private theorem exists_nonVacuous_pairing_witness :
    ∃ (q_sym q_asym : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ]
        Additive (principalUnits (TrivSqZeroExt ℚ ℚ)))
      (α β : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ)),
      IsSymmetricPairing q_sym ∧
        ¬ IsSymmetricPairing q_asym ∧
        pullbackRight q_sym β ≠ pullbackLeft q_sym α := by
  let expQ (c : ℚ) : Additive (principalUnits (TrivSqZeroExt ℚ ℚ)) :=
    Additive.ofMul (sqZeroExpEquiv (K := ℚ) (M := ℚ) (Multiplicative.ofAdd c))
  let q_sym := (pairingMatrixEquiv (Λ := ℤ) 2).symm
    (Matrix.of fun i j : Fin 2 ↦ expQ (if i = j then 1 else 2))
  let q_asym := (pairingMatrixEquiv (Λ := ℤ) 2).symm
    (Matrix.of fun i j : Fin 2 ↦ expQ (if i = 0 ∧ j = 1 then 1 else 0))
  let α : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
    Matrix.mulVecLin (Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else 0)
  let β : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
    Matrix.mulVecLin
      (Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else if i = j then 1 else 0)
  refine ⟨q_sym, q_asym, α, β, ?_, ?_, ?_⟩
  · rw [isSymmetricPairing_iff_symm, LinearEquiv.apply_symm_apply]
    apply Matrix.ext
    intro i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, eq_comm]
  · intro hsym
    have h01 := (isSymmetricPairing_iff q_asym).mp hsym (Pi.single 0 1) (Pi.single 1 1)
    have hlog := congr_arg (sqZeroLogEquiv ℚ ℚ) h01
    have hl : sqZeroLogEquiv ℚ ℚ (q_asym (Pi.single 0 1) (Pi.single 1 1)) = 1 := by
      have h' : q_asym (Pi.single 0 1) (Pi.single 1 1) = expQ 1 := by
        rw [← pairingMatrixEquiv_apply, LinearEquiv.apply_symm_apply]; rfl
      rw [h', sqZeroLogEquiv_apply, toMul_ofMul]; simp [coe_sqZeroExpEquiv]
    have hr : sqZeroLogEquiv ℚ ℚ (q_asym (Pi.single 1 1) (Pi.single 0 1)) = 0 := by
      have h' : q_asym (Pi.single 1 1) (Pi.single 0 1) = expQ 0 := by
        rw [← pairingMatrixEquiv_apply, LinearEquiv.apply_symm_apply]; rfl
      rw [h', sqZeroLogEquiv_apply, toMul_ofMul]; simp
    linarith
  · intro heq
    have h00 := congr_arg (sqZeroLogEquiv ℚ ℚ)
      (LinearMap.congr_fun (LinearMap.congr_fun heq (Pi.single 0 1)) (Pi.single 0 1))
    simp only [pullbackRight_apply, pullbackLeft_apply] at h00
    have hα : α (Pi.single 0 1) = Pi.single 0 1 := by
      ext i; fin_cases i <;> simp [α, Matrix.mulVec, dotProduct]
    have hβ : β (Pi.single 0 1) = Pi.single 0 1 + Pi.single 1 1 := by
      ext i; fin_cases i <;> simp [β, Matrix.mulVec, dotProduct]
    rw [hα, hβ, map_add] at h00
    have h00_val : sqZeroLogEquiv ℚ ℚ (q_sym (Pi.single 0 1) (Pi.single 0 1)) = 1 := by
      have h' : q_sym (Pi.single 0 1) (Pi.single 0 1) = expQ 1 := by
        rw [← pairingMatrixEquiv_apply, LinearEquiv.apply_symm_apply]; rfl
      rw [h', sqZeroLogEquiv_apply, toMul_ofMul]; simp [coe_sqZeroExpEquiv]
    have h01_val : sqZeroLogEquiv ℚ ℚ (q_sym (Pi.single 0 1) (Pi.single 1 1)) = 2 := by
      have h' : q_sym (Pi.single 0 1) (Pi.single 1 1) = expQ 2 := by
        rw [← pairingMatrixEquiv_apply, LinearEquiv.apply_symm_apply]; rfl
      rw [h', sqZeroLogEquiv_apply, toMul_ofMul]; simp [coe_sqZeroExpEquiv]
    rw [map_add, h00_val, h01_val] at h00
    norm_num at h00

end NonVacuityWitnesses

end PaperLib.AlgebraicGeometry.AbelianVarieties.OrdinaryPairingLift
