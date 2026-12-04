module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCuspAlgebra
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularJLine
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularRigidifier
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularTateEquivariance
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Tate Cusp Galois Invariants and Punctured Formal Disc Descent for `Y₁(L)`

This module develops the formal-algebraic descent at the cusp `j = ∞` of the modular curve
`Y₁(L)` from the punctured formal `q^{1/L}`-disc `S_L = R⟦X⟧[X⁻¹]` down to the punctured formal
`t`-disc `R⟦t⟧[t⁻¹]` (`t = 1/j`):

1. **Formal coordinate `t = 1/j` and rank-`L` free basis**:
   * `tateRecipJEquiv : R⟦X⟧ ≃ₐ[R] R⟦X⟧` sending `X ↦ tateReciprocalJ`, and
     `tateBasePSHom : R⟦X⟧ →ₐ[R] R⟦X⟧` sending `X ↦ tateRecipJPS R L = tateReciprocalJ(X^L)`.
   * `TateBaseLaurent R` (`R⟦t⟧[t⁻¹]`) equipped with `j ↦ t⁻¹` (`Algebra R[X] (TateBaseLaurent R)`)
     and `tateBaseSLHom : TateLaurentRing R →+* TateLaurentRing R`, making `TateJBase R L` a free
     rank-`L` `TateBaseLaurent R`-module with basis `1, X, ..., X^{L-1}` on which
     `Multiplicative (ZMod L)` acts diagonally by powers of `ζ`.
2. **Cusp Galois invariants and orbit decomposition**:
   * `tateCuspInvariantsPS`: the `G`-invariant subring `(TateIndex L → R⟦X⟧)^G`, isomorphic to a
     finite product of copies of `R⟦X⟧` indexed by the `tateShear`-orbits on `TateIndex L`, and
     finite over `R⟦t⟧` when `R` is Noetherian.
   * `tateBaseLaurentTensorY1CoordRingEquiv`: descent of
     `exists_y1CoordRing_tensor_tateLaurent_equiv` to a ring isomorphism
     `TateBaseLaurent R ⊗[R[X]] Y1CoordRing R L ≃+* (TateIndex L → S_L)^G`.

## References

* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Math. **349**, Springer (1973), VII.2.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Math. Studies **108**,
  Princeton Univ. Press (1985), §§8.8–8.11 and Chapter 10.
-/

public section

open Polynomial PowerSeries TensorProduct
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveCover
open PaperLib.GaloisRepresentation.ModularNewform.ModularRigidifier
open PaperLib.GaloisRepresentation.ModularNewform.ModularJLine
open PaperLib.GaloisRepresentation.ModularNewform.ModularTateCusp
open PaperLib.GaloisRepresentation.ModularNewform.ModularTateSplitting
open PaperLib.GaloisRepresentation.ModularNewform.ModularTateSections
open PaperLib.GaloisRepresentation.ModularNewform.ModularTateEquivariance
open PaperLib.GaloisRepresentation.ModularNewform.ModularCuspAlgebra

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularCuspInvariants

universe u

/-! ### 1. Formal Coordinate `t = 1/j`, `TateBaseLaurent`, and Rank-`L` Free Basis -/

section TateBaseCoordinate

/-- The formal coordinate `t = 1/j(q) = q - 744 q^2 + ⋯` over any commutative ring `R`. -/
noncomputable def tateRecipJCoord (R : Type u) [CommRing R] : TauCeti.FormalCoordinate R where
  toPowerSeries := PowerSeries.map (Int.castRingHom R) TauCeti.tateReciprocalJ
  constantCoeff_toPowerSeries := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.constantCoeff_tateReciprocalJ,
      map_zero]
  isUnit_coeff_one := by
    rw [PowerSeries.coeff_map, TauCeti.coeff_one_tateReciprocalJ, map_one]
    exact isUnit_one

/-- Substitution equivalence `R⟦t⟧ ≃ₐ[R] R⟦q⟧` sending `t ↦ 1/j(q)`. -/
noncomputable def tateRecipJEquiv (R : Type u) [CommRing R] : R⟦X⟧ ≃ₐ[R] R⟦X⟧ :=
  (tateRecipJCoord R).substAlgEquiv

@[simp]
theorem tateRecipJEquiv_X (R : Type u) [CommRing R] :
    tateRecipJEquiv R PowerSeries.X =
      PowerSeries.map (Int.castRingHom R) TauCeti.tateReciprocalJ :=
  (tateRecipJCoord R).substAlgEquiv_X

/-- The base power-series homomorphism `R⟦t⟧ →ₐ[R] R⟦X⟧` sending `t ↦ tateRecipJPS R L`. -/
noncomputable def tateBasePSHom (R : Type u) [CommRing R] (L : ℕ) [NeZero L] : R⟦X⟧ →ₐ[R] R⟦X⟧ :=
  (PowerSeries.substAlgHom (PowerSeries.HasSubst.X_pow (NeZero.ne L))).comp
    (tateRecipJEquiv R).toAlgHom

theorem tateBasePSHom_apply (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (f : R⟦X⟧) :
    tateBasePSHom R L f = PowerSeries.subst (PowerSeries.X ^ L) (tateRecipJEquiv R f) := by
  dsimp only [tateBasePSHom]
  rw [AlgHom.comp_apply, PowerSeries.coe_substAlgHom]
  rfl

theorem tateBasePSHom_X (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    tateBasePSHom R L PowerSeries.X = tateRecipJPS R L := by
  rw [tateBasePSHom_apply, tateRecipJEquiv_X, tateRecipJPS_eq_subst]

/-- `tateRecipJPS R L = X^L * u` for a unit `u ∈ R⟦X⟧ˣ`. -/
theorem tateRecipJPS_eq_X_pow_mul_unit (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    ∃ u : R⟦X⟧ˣ, tateRecipJPS R L = PowerSeries.X ^ L * (u : R⟦X⟧) := by
  let g : R⟦X⟧ := PowerSeries.mk fun n ↦
    PowerSeries.coeff (n + 1) (PowerSeries.map (Int.castRingHom R) TauCeti.tateReciprocalJ)
  have hg_unit : IsUnit g := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_mk,
      PowerSeries.coeff_map, TauCeti.coeff_one_tateReciprocalJ, map_one]
    exact isUnit_one
  have hXg : PowerSeries.map (Int.castRingHom R) TauCeti.tateReciprocalJ = PowerSeries.X * g := by
    ext n
    cases n with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff, TauCeti.constantCoeff_tateReciprocalJ]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
  let hsub : PowerSeries.HasSubst (PowerSeries.X ^ L : R⟦X⟧) :=
    PowerSeries.HasSubst.X_pow (NeZero.ne L)
  have hu : IsUnit (PowerSeries.substAlgHom hsub g) := hg_unit.map (PowerSeries.substAlgHom hsub)
  refine ⟨hu.unit, ?_⟩
  rw [tateRecipJPS_eq_subst, ← PowerSeries.coe_substAlgHom hsub, hXg, map_mul]
  have hX : PowerSeries.substAlgHom hsub (PowerSeries.X : R⟦X⟧) = PowerSeries.X ^ L := by
    rw [PowerSeries.coe_substAlgHom]; exact PowerSeries.subst_X hsub
  simp [hX]

/-- `tateBasePSHom R L` is fixed by the Galois rescaling action `tateGaloisActPS`. -/
theorem tateGaloisActPS_comp_tateBasePSHom {R : Type u} [CommRing R] {L : ℕ} [NeZero L]
    (ζ : R) (hζ : IsPrimitiveRoot ζ L)
    (g : Multiplicative (ZMod L)) (f : R⟦X⟧) :
    tateGaloisActPS ζ hζ g (tateBasePSHom R L f) = tateBasePSHom R L f := by
  rw [tateGaloisActPS_apply, tateBasePSHom_apply]
  set h : R⟦X⟧ := tateRecipJEquiv R f
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_subst_X_pow (NeZero.ne L)]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have hpow : (ζ ^ g.toAdd.val) ^ (L * k) = 1 := by
      rw [← pow_mul, show g.toAdd.val * (L * k) = L * (g.toAdd.val * k) by ring, pow_mul,
        hζ.pow_eq_one, one_pow]
    rw [hpow, one_mul]
  · rw [mul_zero]

/-- Explicit decomposition of `R⟦X⟧` as a free rank-`L` module over `R⟦t⟧` (via `tateBasePSHom R L`)
with basis `1, X, ..., X^{L-1}`. -/
noncomputable def powerSeriesBaseEquiv (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    (Fin L → R⟦X⟧) ≃+ R⟦X⟧ :=
  let fwd : (Fin L → R⟦X⟧) →+ R⟦X⟧ :=
    { toFun := fun c ↦ ∑ r : Fin L, PowerSeries.X ^ r.1 * tateBasePSHom R L (c r)
      map_zero' := by simp
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib] }
  let bwd : R⟦X⟧ → (Fin L → R⟦X⟧) := fun f r ↦
    (tateRecipJEquiv R).symm (PowerSeries.mk fun k ↦ PowerSeries.coeff (L * k + r.1) f)
  have hleft : Function.LeftInverse bwd fwd := fun c ↦ by
    funext r
    apply (tateRecipJEquiv R).injective
    dsimp only [bwd, fwd]
    rw [AlgEquiv.apply_symm_apply]
    ext k
    rw [PowerSeries.coeff_mk]
    change PowerSeries.coeff (L * k + r.1)
      (∑ j : Fin L, PowerSeries.X ^ j.1 * tateBasePSHom R L (c j)) = _
    rw [map_sum]
    have hterm : ∀ j : Fin L,
        PowerSeries.coeff (L * k + r.1) (PowerSeries.X ^ j.1 * tateBasePSHom R L (c j)) =
          if j = r then PowerSeries.coeff k (tateRecipJEquiv R (c r)) else 0 := fun j ↦ by
      rw [tateBasePSHom_apply, PowerSeries.coeff_X_pow_mul']
      split_ifs with hle hj hj
      · subst hj
        rw [Nat.add_sub_cancel, PowerSeries.coeff_subst_X_pow (NeZero.ne L),
          ite_eq_left_iff.mpr fun h ↦ (h (dvd_mul_right L k)).elim,
          Nat.mul_div_right k (Nat.pos_of_ne_zero (NeZero.ne L))]
        simp [Algebra.algebraMap_self]
      · rw [PowerSeries.coeff_subst_X_pow (NeZero.ne L)]
        split_ifs with hdvd
        · exfalso
          have hmod : (L * k + r.1 - j.1) % L = 0 := Nat.mod_eq_zero_of_dvd hdvd
          have hadd : (L * k + r.1 - j.1) + j.1 = L * k + r.1 := Nat.sub_add_cancel hle
          have hmod2 : (L * k + r.1) % L = r.1 := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
          have hmod3 : ((L * k + r.1 - j.1) + j.1) % L = j.1 := by
            rw [Nat.add_mod, hmod, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.2]
          exact hj (Fin.ext (hmod3.symm.trans ((congrArg (· % L) hadd).trans hmod2)))
        · rfl
      · exfalso
        have hlt : L * k + r.1 < j.1 := not_le.mp hle
        rw [hj] at hlt
        omega
      · rfl
    simp [hterm]
  have hright : Function.RightInverse bwd fwd := fun f ↦ by
    ext n
    change PowerSeries.coeff n
      (∑ j : Fin L, PowerSeries.X ^ j.1 * tateBasePSHom R L ((tateRecipJEquiv R).symm
        (PowerSeries.mk fun k ↦ PowerSeries.coeff (L * k + j.1) f))) = PowerSeries.coeff n f
    rw [map_sum]
    let r₀ : Fin L := ⟨n % L, Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne L))⟩
    have hterm : ∀ j : Fin L,
        PowerSeries.coeff n (PowerSeries.X ^ j.1 *
            tateBasePSHom R L ((tateRecipJEquiv R).symm
              (PowerSeries.mk fun k ↦ PowerSeries.coeff (L * k + j.1) f))) =
          if j = r₀ then PowerSeries.coeff n f else 0 := fun j ↦ by
      rw [tateBasePSHom_apply, AlgEquiv.apply_symm_apply, PowerSeries.coeff_X_pow_mul']
      split_ifs with hle hj hj
      · subst hj
        rw [PowerSeries.coeff_subst_X_pow (NeZero.ne L)]
        have hdiv : L ∣ n - n % L := ⟨n / L, by have := Nat.div_add_mod n L; omega⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h hdiv).elim]
        simp only [Algebra.algebraMap_self_apply, PowerSeries.coeff_mk]
        have hq : (n - n % L) / L = n / L := by
          have h1 : n - n % L = L * (n / L) := by have := Nat.div_add_mod n L; omega
          rw [h1, Nat.mul_div_right _ (Nat.pos_of_ne_zero (NeZero.ne L))]
        change PowerSeries.coeff (L * ((n - n % L) / L) + n % L) f = PowerSeries.coeff n f
        rw [hq, Nat.div_add_mod n L]
      · rw [PowerSeries.coeff_subst_X_pow (NeZero.ne L)]
        split_ifs with hdvd
        · exfalso
          have hmod : (n - j.1) % L = 0 := Nat.mod_eq_zero_of_dvd hdvd
          have h1 : n % L = ((n - j.1) + j.1) % L := by rw [Nat.sub_add_cancel hle]
          rw [Nat.add_mod, hmod, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.2] at h1
          exact hj (Fin.ext h1.symm)
        · rfl
      · exfalso
        have hlt : n < n % L := by
          have := not_le.mp hle
          rwa [hj] at this
        exact (not_lt.mpr (Nat.mod_le n L)) hlt
      · rfl
    simp [hterm]
  AddEquiv.ofBijective fwd ⟨hleft.injective, hright.surjective⟩

theorem powerSeriesBaseEquiv_apply (R : Type u) [CommRing R] (L : ℕ) [NeZero L]
    (c : Fin L → R⟦X⟧) :
    powerSeriesBaseEquiv R L c = ∑ r : Fin L, PowerSeries.X ^ r.1 * tateBasePSHom R L (c r) := by
  dsimp only [powerSeriesBaseEquiv]
  rfl

/-- The base Laurent-series homomorphism `R⟦t⟧[t⁻¹] →+* TateLaurentRing R` lifting
`tateBasePSHom R L` (sending `t ↦ tateRecipJPS R L` and `t⁻¹ ↦ (tateCurveSL R L).j`). -/
noncomputable def tateBaseSLHom (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    TateLaurentRing R →+* TateLaurentRing R :=
  IsLocalization.Away.lift (PowerSeries.X : R⟦X⟧)
    (g := (algebraMap R⟦X⟧ (TateLaurentRing R)).comp (tateBasePSHom R L).toRingHom)
    (by
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, tateBasePSHom_X]
      exact isUnit_iff_exists_inv.mpr ⟨(tateCurveSL R L).j, tateRecipJPS_mul_j_eq_one R L⟩)

theorem tateBaseSLHom_algebraMap (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (f : R⟦X⟧) :
    tateBaseSLHom R L (algebraMap R⟦X⟧ (TateLaurentRing R) f) =
      algebraMap R⟦X⟧ (TateLaurentRing R) (tateBasePSHom R L f) :=
  IsLocalization.Away.lift_eq (PowerSeries.X : R⟦X⟧) _ f

theorem tateBaseSLHom_invSelf (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    tateBaseSLHom R L (IsLocalization.Away.invSelf (PowerSeries.X : R⟦X⟧)) =
      (tateCurveSL R L).j := by
  have hu : IsUnit (algebraMap R⟦X⟧ (TateLaurentRing R) (tateRecipJPS R L)) :=
    isUnit_iff_exists_inv.mpr ⟨(tateCurveSL R L).j, tateRecipJPS_mul_j_eq_one R L⟩
  apply hu.mul_left_cancel
  rw [← tateBasePSHom_X R L, ← tateBaseSLHom_algebraMap, ← map_mul,
    IsLocalization.Away.mul_invSelf, map_one, tateBaseSLHom_algebraMap, tateBasePSHom_X,
    tateRecipJPS_mul_j_eq_one]

theorem tateGaloisActSL_comp_tateBaseSLHom {R : Type u} [CommRing R] {L : ℕ} [NeZero L]
    (ζ : R) (hζ : IsPrimitiveRoot ζ L)
    (g : Multiplicative (ZMod L)) (s : TateLaurentRing R) :
    tateGaloisActSL ζ hζ g (tateBaseSLHom R L s) = tateBaseSLHom R L s := by
  have heq : (tateGaloisActSL ζ hζ g).toRingHom.comp (tateBaseSLHom R L) = tateBaseSLHom R L := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : R⟦X⟧))
    ext f
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      tateBaseSLHom_algebraMap, tateGaloisActSL_algebraMap]
    have hfix := tateGaloisActPS_comp_tateBasePSHom ζ hζ g f
    rw [tateGaloisActPS_apply] at hfix
    exact congrArg (algebraMap R⟦X⟧ (TateLaurentRing R)) hfix
  exact RingHom.congr_fun heq s

/-- Type wrapper around `TateLaurentRing R` (`R⟦t⟧[t⁻¹]`) carrying the `R[j]`-algebra structure
`j ↦ t⁻¹` and serving as the base ring of `TateJBase R L` (`S_L`). -/
def TateBaseLaurent (R : Type u) [CommRing R] : Type u := TateLaurentRing R

noncomputable instance instCommRingTateBaseLaurent (R : Type u) [CommRing R] :
    CommRing (TateBaseLaurent R) := inferInstanceAs (CommRing (TateLaurentRing R))

/-- Underlying ring isomorphism `TateBaseLaurent R ≃+* TateLaurentRing R`. -/
noncomputable def tateBaseLaurentEquiv (R : Type u) [CommRing R] :
    TateBaseLaurent R ≃+* TateLaurentRing R := RingEquiv.refl _

noncomputable instance instAlgebraRTateBaseLaurent (R : Type u) [CommRing R] :
    Algebra R (TateBaseLaurent R) :=
  ((tateBaseLaurentEquiv R).symm.toRingHom.comp (algebraMap R (TateLaurentRing R))).toAlgebra

noncomputable instance instAlgebraPolyTateBaseLaurent (R : Type u) [CommRing R] :
    Algebra R[X] (TateBaseLaurent R) :=
  ((tateBaseLaurentEquiv R).symm.toRingHom.comp
    (Polynomial.aeval (R := R)
      (IsLocalization.Away.invSelf (S := TateLaurentRing R)
        (PowerSeries.X : R⟦X⟧))).toRingHom).toAlgebra

theorem tateBaseLaurentEquiv_algebraMap_R (R : Type u) [CommRing R] (r : R) :
    tateBaseLaurentEquiv R (algebraMap R (TateBaseLaurent R) r) =
      algebraMap R (TateLaurentRing R) r :=
  (tateBaseLaurentEquiv R).apply_symm_apply _

theorem tateBaseLaurentEquiv_algebraMap_poly (R : Type u) [CommRing R] (f : R[X]) :
    tateBaseLaurentEquiv R (algebraMap R[X] (TateBaseLaurent R) f) =
      Polynomial.aeval (R := R)
        (IsLocalization.Away.invSelf (S := TateLaurentRing R) (PowerSeries.X : R⟦X⟧)) f :=
  (tateBaseLaurentEquiv R).apply_symm_apply _

noncomputable instance instAlgebraTateBaseLaurentJBase (R : Type u) [CommRing R]
    (L : ℕ) [NeZero L] : Algebra (TateBaseLaurent R) (TateJBase R L) :=
  ((tateJBaseEquiv R L).symm.toRingHom.comp
    ((tateBaseSLHom R L).comp (tateBaseLaurentEquiv R).toRingHom)).toAlgebra

theorem algebraMap_tateBaseLaurent_jBase (R : Type u) [CommRing R] (L : ℕ) [NeZero L]
    (a : TateBaseLaurent R) :
    tateJBaseEquiv R L (algebraMap (TateBaseLaurent R) (TateJBase R L) a) =
      tateBaseSLHom R L (tateBaseLaurentEquiv R a) :=
  (tateJBaseEquiv R L).apply_symm_apply _

instance instIsScalarTowerPolyBaseJBase (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    IsScalarTower R[X] (TateBaseLaurent R) (TateJBase R L) :=
  IsScalarTower.of_algebraMap_eq fun f ↦ by
    apply (tateJBaseEquiv R L).injective
    rw [algebraMap_tateBaseLaurent_jBase, algebraMap_tateJBase]
    have hcomp : (tateBaseSLHom R L).comp
        ((tateBaseLaurentEquiv R).toRingHom.comp (algebraMap R[X] (TateBaseLaurent R))) =
        (Polynomial.aeval (R := R) (tateCurveSL R L).j).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
          tateBaseLaurentEquiv_algebraMap_poly, Polynomial.aeval_C, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom]
        change tateBaseSLHom R L (algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.C r)) =
          algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.C r)
        rw [tateBaseSLHom_algebraMap]
        exact congrArg (algebraMap R⟦X⟧ (TateLaurentRing R))
          (AlgHom.commutes (tateBasePSHom R L) r)
      · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
          tateBaseLaurentEquiv_algebraMap_poly, Polynomial.aeval_X, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom]
        exact tateBaseSLHom_invSelf R L
    exact (RingHom.congr_fun hcomp f).symm

/-- `TateJBase R L` as a free rank-`L` module over `TateBaseLaurent R` (`R⟦t⟧[t⁻¹]`) with basis
`r ↦ algebraMap (X ^ r.1)`. -/
noncomputable def tateLaurentBaseLinearEquiv (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    (Fin L → TateBaseLaurent R) ≃ₗ[TateBaseLaurent R] TateJBase R L := by
  let fwd : (Fin L → TateBaseLaurent R) →ₗ[TateBaseLaurent R] TateJBase R L :=
    { toFun := fun c ↦
        (tateJBaseEquiv R L).symm
          (∑ r : Fin L, algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ r.1) *
            tateBaseSLHom R L (tateBaseLaurentEquiv R (c r)))
      map_add' := fun c₁ c₂ ↦ by
        rw [← map_add]
        congr 1
        simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun s c ↦ by
        apply (tateJBaseEquiv R L).injective
        simp only [RingEquiv.apply_symm_apply, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
          map_mul]
        rw [Algebra.smul_def, map_mul, algebraMap_tateBaseLaurent_jBase,
          RingEquiv.apply_symm_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring }
  have hinj_R : Function.Injective (algebraMap R⟦X⟧ (TateLaurentRing R)) :=
    IsLocalization.injective (M := Submonoid.powers (PowerSeries.X : R⟦X⟧)) (TateLaurentRing R) (by
      rintro _ ⟨k, rfl⟩
      rw [mem_nonZeroDivisors_iff]
      have hreg := (powerSeries_isSMulRegular_X R).pow k
      exact ⟨fun x hx ↦ hreg (by simpa [smul_eq_mul] using hx),
        fun x hx ↦ hreg (by simpa [smul_eq_mul, mul_comm] using hx)⟩)
  have hinj : Function.Injective fwd := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hc' : ∑ r : Fin L, algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ r.1) *
        tateBaseSLHom R L (tateBaseLaurentEquiv R (c r)) = 0 := by
      simpa [fwd] using congrArg (tateJBaseEquiv R L) hc
    have hclear : ∀ r : Fin L, ∃ (m : ℕ) (g : R⟦X⟧),
        tateBaseLaurentEquiv R (c r) * algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ m) =
          algebraMap R⟦X⟧ (TateLaurentRing R) g := fun r ↦ by
      obtain ⟨⟨g, ⟨s, ⟨m, hm⟩⟩⟩, hmk⟩ :=
        IsLocalization.surj (Submonoid.powers (PowerSeries.X : R⟦X⟧))
          (tateBaseLaurentEquiv R (c r))
      exact ⟨m, g, by simpa [hm] using hmk⟩
    choose m g hm using hclear
    let M := Finset.univ.sup m
    let g' : Fin L → R⟦X⟧ := fun r ↦ g r * PowerSeries.X ^ (M - m r)
    have hM : ∀ r : Fin L,
        tateBaseLaurentEquiv R (c r) * algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ M) =
          algebraMap R⟦X⟧ (TateLaurentRing R) (g' r) := fun r ↦ by
      have hle : m r ≤ M := Finset.le_sup (Finset.mem_univ r)
      have hpow : (PowerSeries.X : R⟦X⟧) ^ M =
          PowerSeries.X ^ m r * PowerSeries.X ^ (M - m r) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hpow, map_mul, ← mul_assoc, hm r, ← map_mul]
    have hsum0 : algebraMap R⟦X⟧ (TateLaurentRing R) (powerSeriesBaseEquiv R L g') = 0 := by
      have hmul := congrArg (· * tateBaseSLHom R L
        (algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ M))) hc'
      rw [zero_mul] at hmul
      rw [← hmul, powerSeriesBaseEquiv_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul, ← tateBaseSLHom_algebraMap, ← hM r, map_mul, mul_assoc]
    have hg'0 : g' = 0 := (powerSeriesBaseEquiv R L).injective
      ((hinj_R (hsum0.trans (map_zero _).symm)).trans (map_zero _).symm)
    ext r
    apply (tateBaseLaurentEquiv R).injective
    have hXu : IsUnit (algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ M)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧)).pow M
    apply hXu.mul_right_cancel
    rw [hM r, congrFun hg'0 r, Pi.zero_apply, Pi.zero_apply, map_zero, map_zero, zero_mul]
  have hsurj : Function.Surjective fwd := by
    obtain ⟨u, hu⟩ := tateRecipJPS_eq_X_pow_mul_unit R L
    intro z0
    set z := tateJBaseEquiv R L z0
    obtain ⟨⟨f, ⟨s, ⟨k, hk⟩⟩⟩, hmk⟩ :=
      IsLocalization.surj (Submonoid.powers (PowerSeries.X : R⟦X⟧)) z
    have hzk : z * algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ k) =
        algebraMap R⟦X⟧ (TateLaurentRing R) f := by simpa [hk] using hmk
    let m := k
    have hle : k ≤ L * m := Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero (NeZero.ne L))
    let f' : R⟦X⟧ := f * PowerSeries.X ^ (L * m - k) * (u : R⟦X⟧) ^ m
    let c₀ : Fin L → R⟦X⟧ := (powerSeriesBaseEquiv R L).symm f'
    let invt : TateLaurentRing R := IsLocalization.Away.invSelf (PowerSeries.X : R⟦X⟧)
    refine ⟨fun r ↦ (tateBaseLaurentEquiv R).symm
      (algebraMap R⟦X⟧ (TateLaurentRing R) (c₀ r) * invt ^ m), ?_⟩
    apply (tateJBaseEquiv R L).injective
    have ht_unit : IsUnit (tateBaseSLHom R L
        (algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ m))) := by
      rw [tateBaseSLHom_algebraMap, map_pow, tateBasePSHom_X, map_pow]
      exact (isUnit_iff_exists_inv.mpr ⟨_, tateRecipJPS_mul_j_eq_one R L⟩).pow m
    apply ht_unit.mul_right_cancel
    simp only [fwd, LinearMap.coe_mk, AddHom.coe_mk, RingEquiv.apply_symm_apply, Finset.sum_mul]
    have hinv_cancel : ∀ r : Fin L,
        tateBaseSLHom R L (algebraMap R⟦X⟧ (TateLaurentRing R) (c₀ r) * invt ^ m) *
          tateBaseSLHom R L (algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ m)) =
        algebraMap R⟦X⟧ (TateLaurentRing R) (tateBasePSHom R L (c₀ r)) := fun r ↦ by
      rw [← map_mul, mul_assoc, map_pow, ← mul_pow, mul_comm invt,
        IsLocalization.Away.mul_invSelf, one_pow, mul_one, tateBaseSLHom_algebraMap]
    have hLHS : ∑ r : Fin L, algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ r.1) *
          tateBaseSLHom R L (algebraMap R⟦X⟧ (TateLaurentRing R) (c₀ r) * invt ^ m) *
          tateBaseSLHom R L (algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ m)) =
        algebraMap R⟦X⟧ (TateLaurentRing R) f' := by
      have hf' : powerSeriesBaseEquiv R L c₀ = f' := (powerSeriesBaseEquiv R L).apply_symm_apply f'
      rw [← hf', powerSeriesBaseEquiv_apply, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_assoc, hinv_cancel r, ← map_mul]
    rw [hLHS, tateBaseSLHom_algebraMap, map_pow, tateBasePSHom_X, hu, mul_pow, ← pow_mul]
    have hpow : (PowerSeries.X : R⟦X⟧) ^ (L * m) =
        PowerSeries.X ^ k * PowerSeries.X ^ (L * m - k) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hpow]
    change algebraMap R⟦X⟧ (TateLaurentRing R) (f * PowerSeries.X ^ (L * m - k) * (u : R⟦X⟧) ^ m) =
      z * algebraMap R⟦X⟧ (TateLaurentRing R)
        (PowerSeries.X ^ k * PowerSeries.X ^ (L * m - k) * (u : R⟦X⟧) ^ m)
    simp only [map_mul]
    rw [← hzk]
    ring
  exact LinearEquiv.ofBijective fwd ⟨hinj, hsurj⟩

theorem tateLaurentBaseLinearEquiv_apply (R : Type u) [CommRing R] (L : ℕ) [NeZero L]
    (c : Fin L → TateBaseLaurent R) :
    tateJBaseEquiv R L (tateLaurentBaseLinearEquiv R L c) =
      ∑ r : Fin L, algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ r.1) *
        tateBaseSLHom R L (tateBaseLaurentEquiv R (c r)) := by
  dsimp only [tateLaurentBaseLinearEquiv]
  exact (tateJBaseEquiv R L).apply_symm_apply _

/-- `tateGaloisActSL ζ hζ g` transported to `TateJBase R L` as a `TateBaseLaurent R`-linear map. -/
noncomputable def tateGaloisActJBLinear {R : Type u} [CommRing R] {L : ℕ} [NeZero L]
    (ζ : R) (hζ : IsPrimitiveRoot ζ L)
    (g : Multiplicative (ZMod L)) :
    TateJBase R L →ₗ[TateBaseLaurent R] TateJBase R L where
  toFun s := (tateJBaseEquiv R L).symm (tateGaloisActSL ζ hζ g (tateJBaseEquiv R L s))
  map_add' s₁ s₂ := by simp only [map_add]
  map_smul' a s := by
    apply (tateJBaseEquiv R L).injective
    rw [RingEquiv.apply_symm_apply, RingHom.id_apply, Algebra.smul_def, Algebra.smul_def,
      map_mul, map_mul, map_mul, algebraMap_tateBaseLaurent_jBase,
      tateGaloisActSL_comp_tateBaseSLHom, RingEquiv.apply_symm_apply]

/-- **Galois-invariant descent for modules over `TateBaseLaurent R` (`R⟦t⟧[t⁻¹]`)**: for any
`TateBaseLaurent R`-module `M`, the map `m ↦ 1 ⊗ m` identifies `M` with the
`Multiplicative (ZMod L)`-invariants of `TateJBase R L ⊗[TateBaseLaurent R] M`. -/
theorem tateGalois_tensor_invariants_bijective {R : Type u} [CommRing R] {L : ℕ} [NeZero L]
    [IsDomain R] (ζ : R) (hLR : IsUnit (L : R)) (hζ : IsPrimitiveRoot ζ L)
    (M : Type u) [AddCommGroup M] [Module (TateBaseLaurent R) M] :
    (Function.Injective fun m : M ↦ (1 : TateJBase R L) ⊗ₜ[TateBaseLaurent R] m) ∧
      ∀ z : TateJBase R L ⊗[TateBaseLaurent R] M,
        (∀ g : Multiplicative (ZMod L),
          LinearMap.rTensor M (tateGaloisActJBLinear ζ hζ g) z = z) →
        ∃ m : M, (1 : TateJBase R L) ⊗ₜ[TateBaseLaurent R] m = z := by
  let A := TateBaseLaurent R
  let eSL := tateLaurentBaseLinearEquiv R L
  let step1 : (Fin L → M) ≃ₗ[A] (M ⊗[A] (Fin L → A)) :=
    (TensorProduct.piScalarRight A A M (Fin L)).symm
  let step2 : (M ⊗[A] (Fin L → A)) ≃ₗ[A] ((Fin L → A) ⊗[A] M) :=
    TensorProduct.comm A M (Fin L → A)
  let step3 : ((Fin L → A) ⊗[A] M) ≃ₗ[A] (TateJBase R L ⊗[A] M) :=
    LinearEquiv.rTensor M eSL
  let eM : (Fin L → M) ≃ₗ[A] (TateJBase R L ⊗[A] M) := (step1.trans step2).trans step3
  let xPow (r : Fin L) : TateJBase R L :=
    (tateJBaseEquiv R L).symm (algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ r.1))
  have heM_apply : ∀ v : Fin L → M,
      eM v = ∑ r : Fin L, xPow r ⊗ₜ[A] v r := by
    intro v
    have hv : v = ∑ r : Fin L, (Pi.single r (v r) : Fin L → M) := by ext r; simp
    conv_lhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change step3 (step2 (step1 (Pi.single r (v r) : Fin L → M))) = _
    have h1 : step1 (Pi.single r (v r) : Fin L → M) =
        v r ⊗ₜ[A] (Pi.single r (1 : A) : Fin L → A) :=
      TensorProduct.piScalarRight_symm_single A A M (Fin L) (v r) r
    rw [h1]
    change (eSL (Pi.single r (1 : A) : Fin L → A)) ⊗ₜ[A] v r = xPow r ⊗ₜ[A] v r
    congr 1
    apply (tateJBaseEquiv R L).injective
    rw [tateLaurentBaseLinearEquiv_apply, RingEquiv.apply_symm_apply]
    have hterm : ∀ j : Fin L,
        algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ j.1) *
          tateBaseSLHom R L (tateBaseLaurentEquiv R ((Pi.single r (1 : A) : Fin L → A) j)) =
        if j = r then algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ r.1) else 0 := fun j ↦ by
      by_cases hj : j = r
      · subst hj; simp
      · simp [hj]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let r₀ : Fin L := ⟨0, Nat.pos_of_ne_zero (NeZero.ne L)⟩
  have hxPow0 : xPow r₀ = 1 := by
    apply (tateJBaseEquiv R L).injective
    simp [xPow, r₀]
  have heM_single0 : ∀ m : M,
      eM (Pi.single r₀ m : Fin L → M) = (1 : TateJBase R L) ⊗ₜ[A] m := fun m ↦ by
    rw [heM_apply]
    have hterm : ∀ r : Fin L,
        xPow r ⊗ₜ[A] (Pi.single r₀ m : Fin L → M) r =
          if r = r₀ then (1 : TateJBase R L) ⊗ₜ[A] m else 0 := fun r ↦ by
      by_cases hr : r = r₀
      · subst hr; simp [hxPow0]
      · simp [hr]
    simp [hterm]
  constructor
  · intro m₁ m₂ hm
    have h1 := eM.injective ((heM_single0 m₁).trans (hm.trans (heM_single0 m₂).symm))
    simpa using congrFun h1 r₀
  · intro z hz
    let v : Fin L → M := eM.symm z
    have hvz : eM v = z := eM.apply_symm_apply z
    let g₁ : Multiplicative (ZMod L) := Multiplicative.ofAdd (1 : ZMod L)
    have hact_X : ∀ r : Fin L,
        tateGaloisActJBLinear ζ hζ g₁ (xPow r) =
          (algebraMap R A (ζ ^ r.1)) • xPow r := fun r ↦ by
      apply (tateJBaseEquiv R L).injective
      change tateJBaseEquiv R L ((tateJBaseEquiv R L).symm
          (tateGaloisActSL ζ hζ g₁ (tateJBaseEquiv R L (xPow r)))) = _
      rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, Algebra.smul_def, map_mul,
        algebraMap_tateBaseLaurent_jBase, RingEquiv.apply_symm_apply,
        tateGaloisActSL_algebraMap, map_pow, PowerSeries.rescale_X, mul_pow, map_mul,
        ← map_pow PowerSeries.C]
      have hζ1 : ζ ^ g₁.toAdd.val = ζ := by
        have h1val : g₁.toAdd.val = 1 % L := by
          rw [show g₁.toAdd = ((1 : ℕ) : ZMod L) by simp [g₁], ZMod.val_natCast]
        rw [h1val]
        by_cases hL1 : L = 1
        · subst hL1
          have := hζ.pow_eq_one
          simp only [pow_one] at this
          simp [this]
        · have h1lt : 1 < L := Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero (NeZero.ne L)) (Ne.symm hL1)
          rw [Nat.mod_eq_of_lt h1lt, pow_one]
      rw [hζ1]
      congr 1
      rw [tateBaseLaurentEquiv_algebraMap_R]
      change algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.C (ζ ^ r.1)) =
        tateBaseSLHom R L (algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.C (ζ ^ r.1)))
      rw [tateBaseSLHom_algebraMap]
      congr 1
      exact (AlgHom.commutes (tateBasePSHom R L) (ζ ^ r.1)).symm
    have hgv : eM (fun r ↦ (algebraMap R A (ζ ^ r.1)) • v r) = eM v := by
      calc eM (fun r ↦ (algebraMap R A (ζ ^ r.1)) • v r)
          = ∑ r : Fin L, xPow r ⊗ₜ[A] ((algebraMap R A (ζ ^ r.1)) • v r) := heM_apply _
        _ = ∑ r : Fin L, ((algebraMap R A (ζ ^ r.1)) • xPow r) ⊗ₜ[A] v r := by
              refine Finset.sum_congr rfl fun r _ ↦ (TensorProduct.smul_tmul _ _ _).symm
        _ = ∑ r : Fin L, tateGaloisActJBLinear ζ hζ g₁ (xPow r) ⊗ₜ[A] v r := by
              refine Finset.sum_congr rfl fun r _ ↦ by rw [hact_X r]
        _ = LinearMap.rTensor M (tateGaloisActJBLinear ζ hζ g₁) (eM v) := by
              rw [heM_apply, map_sum]
              refine Finset.sum_congr rfl fun r _ ↦ (LinearMap.rTensor_tmul _ _ _ _).symm
        _ = eM v := by rw [hvz, hz g₁]
    have hv_eq := eM.injective hgv
    have hv_zero : ∀ r : Fin L, r ≠ r₀ → v r = 0 := fun r hr ↦ by
      have hne0 : r.1 ≠ 0 := fun h0 ↦ hr (Fin.ext h0)
      have hndvd : ¬ (L ∣ r.1) := fun hd ↦ hne0 (Nat.eq_zero_of_dvd_of_lt hd r.2)
      have hu : IsUnit (1 - ζ ^ r.1) :=
        isUnit_one_sub_pow_of_isPrimitiveRoot (Nat.pos_of_ne_zero (NeZero.ne L)) hLR hζ hndvd
      have huA : IsUnit (algebraMap R A (1 - ζ ^ r.1)) := hu.map (algebraMap R A)
      have hkill : algebraMap R A (1 - ζ ^ r.1) • v r = 0 := by
        rw [map_sub, map_one, sub_smul, one_smul, congrFun hv_eq r, sub_self]
      have hmul := congrArg ((((huA.unit)⁻¹ : Aˣ) : A) • ·) hkill
      rw [smul_zero, smul_smul, show (((huA.unit)⁻¹ : Aˣ) : A) * algebraMap R A (1 - ζ ^ r.1) = 1
        from huA.unit.inv_mul, one_smul] at hmul
      exact hmul
    refine ⟨v r₀, ?_⟩
    rw [← hvz, ← heM_single0 (v r₀)]
    congr 1
    ext r
    by_cases hr : r = r₀
    · subst hr; simp
    · simp [Pi.single_eq_of_ne hr, hv_zero r hr]

end TateBaseCoordinate

/-! ### 2. Cusp Galois Invariants, Orbit Decomposition, and Punctured Formal Disc Descent -/

section CuspInvariants

variable {R : Type u} [CommRing R] {L : ℕ} [NeZero L]

/-- The `MulAction` of `Multiplicative (ZMod L)` on `TateIndex L` via `tateShear`. -/
@[instance_reducible] noncomputable def tateShearMulAction (h4 : 4 ≤ L) :
    MulAction (Multiplicative (ZMod L)) (TateIndex L) where
  smul g p := tateShear h4 g p
  one_smul p := tateShear_one h4 p
  mul_smul g₁ g₂ p := tateShear_mul h4 g₁ g₂ p

/-- The subring of `Multiplicative (ZMod L)`-invariant tuples in `TateIndex L → R⟦X⟧`, where `g`
acts by `(g • f) p = tateGaloisActPS g (f (tateShear g⁻¹ p))`. -/
noncomputable def tateCuspInvariantsPS (ζ : R) (h4 : 4 ≤ L) (hζ : IsPrimitiveRoot ζ L) :
    Subring (TateIndex L → R⟦X⟧) where
  carrier := {f | ∀ (g : Multiplicative (ZMod L)) (p : TateIndex L),
    tateGaloisActPS ζ hζ g (f (tateShear h4 g⁻¹ p)) = f p}
  mul_mem' {a b} ha hb g p := by
    simp only [Pi.mul_apply, map_mul, ha g p, hb g p]
  one_mem' g p := by simp
  add_mem' {a b} ha hb g p := by
    simp only [Pi.add_apply, map_add, ha g p, hb g p]
  zero_mem' g p := by simp
  neg_mem' {a} ha g p := by
    simp only [Pi.neg_apply, map_neg, ha g p]

theorem mem_tateCuspInvariantsPS {ζ : R} {h4 : 4 ≤ L} {hζ : IsPrimitiveRoot ζ L}
    {f : TateIndex L → R⟦X⟧} :
    f ∈ tateCuspInvariantsPS ζ h4 hζ ↔
      ∀ (g : Multiplicative (ZMod L)) (p : TateIndex L),
        tateGaloisActPS ζ hζ g (f (tateShear h4 g⁻¹ p)) = f p := Iff.rfl

/-- The subring of `Multiplicative (ZMod L)`-invariant tuples in
`TateIndex L → TateLaurentRing R`. -/
noncomputable def tateCuspInvariantsSL (ζ : R) (h4 : 4 ≤ L) (hζ : IsPrimitiveRoot ζ L) :
    Subring (TateIndex L → TateLaurentRing R) where
  carrier := {f | ∀ (g : Multiplicative (ZMod L)) (p : TateIndex L),
    tateGaloisActSL ζ hζ g (f (tateShear h4 g⁻¹ p)) = f p}
  mul_mem' {a b} ha hb g p := by
    simp only [Pi.mul_apply, map_mul, ha g p, hb g p]
  one_mem' g p := by simp
  add_mem' {a b} ha hb g p := by
    simp only [Pi.add_apply, map_add, ha g p, hb g p]
  zero_mem' g p := by simp
  neg_mem' {a} ha g p := by
    simp only [Pi.neg_apply, map_neg, ha g p]

theorem mem_tateCuspInvariantsSL {ζ : R} {h4 : 4 ≤ L} {hζ : IsPrimitiveRoot ζ L}
    {f : TateIndex L → TateLaurentRing R} :
    f ∈ tateCuspInvariantsSL ζ h4 hζ ↔
      ∀ (g : Multiplicative (ZMod L)) (p : TateIndex L),
        tateGaloisActSL ζ hζ g (f (tateShear h4 g⁻¹ p)) = f p := Iff.rfl

/-- The diagonal embedding `R⟦t⟧ →+* tateCuspInvariantsPS` via `tateBasePSHom R L`. -/
noncomputable def tateBaseToCuspInvariantsPS (ζ : R) (h4 : 4 ≤ L) (hζ : IsPrimitiveRoot ζ L) :
    R⟦X⟧ →+* tateCuspInvariantsPS ζ h4 hζ where
  toFun f := ⟨fun _ ↦ tateBasePSHom R L f, fun g _ ↦ tateGaloisActPS_comp_tateBasePSHom ζ hζ g f⟩
  map_one' := Subtype.ext (funext fun _ ↦ map_one _)
  map_mul' f₁ f₂ := Subtype.ext (funext fun _ ↦ map_mul _ f₁ f₂)
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' f₁ f₂ := Subtype.ext (funext fun _ ↦ map_add _ f₁ f₂)

theorem tateBaseToCuspInvariantsPS_apply (ζ : R) (h4 : 4 ≤ L) (hζ : IsPrimitiveRoot ζ L)
    (f : R⟦X⟧) (p : TateIndex L) :
    (tateBaseToCuspInvariantsPS ζ h4 hζ f).1 p = tateBasePSHom R L f := by
  rfl

/-- The canonical inclusion `tateCuspInvariantsPS →+* tateCuspInvariantsSL`. -/
noncomputable def tateCuspInvariantsPSToSL (ζ : R) (h4 : 4 ≤ L) (hζ : IsPrimitiveRoot ζ L) :
    tateCuspInvariantsPS ζ h4 hζ →+* tateCuspInvariantsSL ζ h4 hζ where
  toFun f := ⟨fun p ↦ algebraMap R⟦X⟧ (TateLaurentRing R) (f.1 p), fun g p ↦ by
    rw [tateGaloisActSL_algebraMap]
    have hf := f.2 g p
    rw [tateGaloisActPS_apply] at hf
    exact congrArg (algebraMap R⟦X⟧ (TateLaurentRing R)) hf⟩
  map_one' := Subtype.ext (funext fun _ ↦ map_one _)
  map_mul' f₁ f₂ := Subtype.ext (funext fun _ ↦ map_mul _ _ _)
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' f₁ f₂ := Subtype.ext (funext fun _ ↦ map_add _ _ _)

theorem tateCuspInvariantsPSToSL_apply (ζ : R) (h4 : 4 ≤ L) (hζ : IsPrimitiveRoot ζ L)
    (f : tateCuspInvariantsPS ζ h4 hζ) (p : TateIndex L) :
    (tateCuspInvariantsPSToSL ζ h4 hζ f).1 p =
      algebraMap R⟦X⟧ (TateLaurentRing R) (f.1 p) := by
  rfl

/-- **Orbit decomposition of cusp invariants**: over an integral domain `R` with `IsUnit (L : R)`
and primitive `L`-th root of unity `ζ`, `tateCuspInvariantsPS ζ h4 hζ` is isomorphic to a finite
product of copies of `R⟦X⟧`, indexed by a finite type `ι`, compatibly with `R`. -/
theorem exists_tateCuspInvariantsPS_equiv_pi_powerSeries [IsDomain R]
    (ζ : R) (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) (hζ : IsPrimitiveRoot ζ L) :
    ∃ (ι : Type) (_ : Fintype ι) (e : tateCuspInvariantsPS ζ h4 hζ ≃+* (ι → R⟦X⟧)),
      ∀ (r : R) (i : ι),
        e (tateBaseToCuspInvariantsPS ζ h4 hζ (PowerSeries.C r)) i = PowerSeries.C r := by
  classical
  let : MulAction (Multiplicative (ZMod L)) (TateIndex L) := tateShearMulAction h4
  let G := Multiplicative (ZMod L)
  let Orb := MulAction.orbitRel.Quotient G (TateIndex L)
  choose rep hrep using fun O : Orb ↦ Quotient.exists_rep O
  let H (O : Orb) : Subgroup G := MulAction.stabilizer G (rep O)
  have hfix : ∀ O : Orb, ∃ (m : ℕ) (_ : 0 < m) (_ : m ∣ L)
      (eO : R⟦X⟧ ≃+* powerSeriesFixedSubring ζ (H O)),
      ∀ g : R⟦X⟧, (eO g : R⟦X⟧) = PowerSeries.subst (PowerSeries.X ^ m) g := fun O ↦
    powerSeries_fixed_by_subgroup_equiv hLR hζ (H O)
  choose m hm_pos _hm_dvd eO heO using hfix
  let evalOrb : tateCuspInvariantsPS ζ h4 hζ →+* (∀ O : Orb, powerSeriesFixedSubring ζ (H O)) :=
    { toFun := fun f O ↦ ⟨f.1 (rep O), mem_powerSeriesFixedSubring.mpr fun h hh ↦ by
        have hstab : tateShear h4 h⁻¹ (rep O) = rep O :=
          MulAction.mem_stabilizer_iff.mp ((H O).inv_mem hh)
        simpa [hstab, tateGaloisActPS_apply] using f.2 h (rep O)⟩
      map_one' := funext fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ funext fun _ ↦ Subtype.ext rfl
      map_zero' := funext fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext rfl }
  have heval_inj : Function.Injective evalOrb := by
    intro f₁ f₂ hEq
    apply Subtype.ext
    ext p
    let O : Orb := ⟦p⟧
    obtain ⟨g, hg⟩ : MulAction.orbitRel G (TateIndex L) p (rep O) :=
      Quotient.exact (hrep O).symm
    have hgp : tateShear h4 g (rep O) = p := hg
    have hf1 := f₁.2 g p
    have hf2 := f₂.2 g p
    have hinv : tateShear h4 g⁻¹ p = rep O := by
      rw [← hgp, ← tateShear_mul, inv_mul_cancel, tateShear_one]
    rw [hinv] at hf1 hf2
    have heqO : f₁.1 (rep O) = f₂.1 (rep O) := congrArg Subtype.val (congrFun hEq O)
    rw [← hf1, ← hf2, heqO]
  have heval_surj : Function.Surjective evalOrb := by
    intro w
    have hreach : ∀ p : TateIndex L, ∃ g : G, tateShear h4 g (rep ⟦p⟧) = p := fun p ↦
      Quotient.exact (hrep ⟦p⟧).symm
    choose gOf hgOf using hreach
    have hcomp_ps : ∀ (a b : G) (s : R⟦X⟧),
        tateGaloisActPS ζ hζ a (tateGaloisActPS ζ hζ b s) = tateGaloisActPS ζ hζ (a * b) s := by
      intro a b s
      ext n
      simp only [tateGaloisActPS_apply, PowerSeries.coeff_rescale, ← mul_assoc, ← mul_pow]
      congr 2
      have hmod : (a.toAdd.val + b.toAdd.val) % L = (a * b).toAdd.val := by
        rw [toAdd_mul, ZMod.val_add]
      rw [← pow_add, ← Nat.div_add_mod (a.toAdd.val + b.toAdd.val) L, hmod, pow_add, pow_mul,
        hζ.pow_eq_one, one_pow, one_mul]
    have hwelldef : ∀ (p : TateIndex L) (g₁ g₂ : G),
        tateShear h4 g₁ (rep ⟦p⟧) = p → tateShear h4 g₂ (rep ⟦p⟧) = p →
        tateGaloisActPS ζ hζ g₁ (w ⟦p⟧).1 = tateGaloisActPS ζ hζ g₂ (w ⟦p⟧).1 := by
      intro p g₁ g₂ h₁ h₂
      have hstab : g₂⁻¹ * g₁ ∈ H ⟦p⟧ := by
        change tateShear h4 (g₂⁻¹ * g₁) (rep ⟦p⟧) = rep ⟦p⟧
        have h2' : tateShear h4 g₂⁻¹ p = rep ⟦p⟧ := by
          have h := congrArg (tateShear h4 g₂⁻¹) h₂.symm
          rwa [← tateShear_mul, inv_mul_cancel, tateShear_one] at h
        rw [tateShear_mul, h₁, h2']
      have hfix1 : tateGaloisActPS ζ hζ (g₂⁻¹ * g₁) (w ⟦p⟧).1 = (w ⟦p⟧).1 := by
        rw [tateGaloisActPS_apply]
        exact mem_powerSeriesFixedSubring.mp (w ⟦p⟧).2 _ hstab
      calc tateGaloisActPS ζ hζ g₁ (w ⟦p⟧).1
          = tateGaloisActPS ζ hζ (g₂ * (g₂⁻¹ * g₁)) (w ⟦p⟧).1 := by rw [mul_inv_cancel_left]
        _ = tateGaloisActPS ζ hζ g₂ (tateGaloisActPS ζ hζ (g₂⁻¹ * g₁) (w ⟦p⟧).1) :=
            (hcomp_ps g₂ (g₂⁻¹ * g₁) _).symm
        _ = tateGaloisActPS ζ hζ g₂ (w ⟦p⟧).1 := by rw [hfix1]
    let f : tateCuspInvariantsPS ζ h4 hζ :=
      ⟨fun p ↦ tateGaloisActPS ζ hζ (gOf p) (w ⟦p⟧).1, fun g p ↦ by
        dsimp only
        have horb : (⟦tateShear h4 g⁻¹ p⟧ : Orb) = ⟦p⟧ := Quotient.sound ⟨g⁻¹, rfl⟩
        have hsh : tateShear h4 (g⁻¹ * gOf p) (rep ⟦tateShear h4 g⁻¹ p⟧) =
            tateShear h4 g⁻¹ p := by
          rw [horb, tateShear_mul, hgOf p]
        have h1 : tateGaloisActPS ζ hζ (gOf (tateShear h4 g⁻¹ p)) (w ⟦tateShear h4 g⁻¹ p⟧).1 =
            tateGaloisActPS ζ hζ (g⁻¹ * gOf p) (w ⟦p⟧).1 := by
          rw [hwelldef (tateShear h4 g⁻¹ p) (gOf (tateShear h4 g⁻¹ p)) (g⁻¹ * gOf p)
            (hgOf _) hsh, horb]
        rw [h1, hcomp_ps, mul_inv_cancel_left]⟩
    refine ⟨f, funext fun O ↦ Subtype.ext ?_⟩
    have hO : (⟦rep O⟧ : Orb) = O := hrep O
    have h1 : tateGaloisActPS ζ hζ (gOf (rep O)) (w ⟦rep O⟧).1 =
        tateGaloisActPS ζ hζ 1 (w ⟦rep O⟧).1 :=
      hwelldef (rep O) (gOf (rep O)) 1 (hgOf (rep O)) (by rw [hO, tateShear_one])
    have hone : tateGaloisActPS ζ hζ 1 (w ⟦rep O⟧).1 = (w ⟦rep O⟧).1 := by
      ext n; simp [tateGaloisActPS_apply]
    change tateGaloisActPS ζ hζ (gOf (rep O)) (w ⟦rep O⟧).1 = (w O).1
    rw [h1, hone, hO]
  let e1 : tateCuspInvariantsPS ζ h4 hζ ≃+* (∀ O : Orb, powerSeriesFixedSubring ζ (H O)) :=
    RingEquiv.ofBijective evalOrb ⟨heval_inj, heval_surj⟩
  let e2 : (∀ O : Orb, powerSeriesFixedSubring ζ (H O)) ≃+* (Orb → R⟦X⟧) :=
    RingEquiv.piCongrRight fun O ↦ (eO O).symm
  refine ⟨Orb, inferInstance, e1.trans e2, fun r O ↦ ?_⟩
  apply (eO O).injective
  apply Subtype.ext
  change ((eO O ((eO O).symm
      (evalOrb (tateBaseToCuspInvariantsPS ζ h4 hζ (PowerSeries.C r)) O))) : R⟦X⟧) =
    (eO O (PowerSeries.C r) : R⟦X⟧)
  rw [RingEquiv.apply_symm_apply, heO O (PowerSeries.C r)]
  change tateBasePSHom R L (algebraMap R R⟦X⟧ r) =
    PowerSeries.subst (PowerSeries.X ^ m O) (PowerSeries.C r)
  have hsubC :
      PowerSeries.subst (PowerSeries.X ^ m O) (PowerSeries.C r) = algebraMap R R⟦X⟧ r := by
    rw [← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X_pow (hm_pos O).ne')]
    exact AlgHom.commutes (PowerSeries.substAlgHom (PowerSeries.HasSubst.X_pow (hm_pos O).ne')) r
  rw [AlgHom.commutes (tateBasePSHom R L) r, hsubC]

/-- `tateCuspInvariantsSL` is the localization of `tateCuspInvariantsPS` away from
`t = tateRecipJPS`. -/
theorem isLocalization_away_tateCuspInvariantsSL (ζ : R) (h4 : 4 ≤ L) (hζ : IsPrimitiveRoot ζ L)
    [Algebra (tateCuspInvariantsPS ζ h4 hζ) (tateCuspInvariantsSL ζ h4 hζ)]
    (hAlg : algebraMap (tateCuspInvariantsPS ζ h4 hζ) (tateCuspInvariantsSL ζ h4 hζ) =
      tateCuspInvariantsPSToSL ζ h4 hζ) :
    IsLocalization.Away (tateBaseToCuspInvariantsPS ζ h4 hζ PowerSeries.X)
      (tateCuspInvariantsSL ζ h4 hζ) := by
  classical
  have hinj_R : Function.Injective (algebraMap R⟦X⟧ (TateLaurentRing R)) :=
    IsLocalization.injective (M := Submonoid.powers (PowerSeries.X : R⟦X⟧)) (TateLaurentRing R) (by
      rintro _ ⟨k, rfl⟩
      rw [mem_nonZeroDivisors_iff]
      have hreg := (powerSeries_isSMulRegular_X R).pow k
      exact ⟨fun x hx ↦ hreg (by simpa [smul_eq_mul] using hx),
        fun x hx ↦ hreg (by simpa [smul_eq_mul, mul_comm] using hx)⟩)
  obtain ⟨u, hu⟩ := tateRecipJPS_eq_X_pow_mul_unit R L
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, k, rfl⟩
    have hunit1 : IsUnit (tateCuspInvariantsPSToSL ζ h4 hζ
        (tateBaseToCuspInvariantsPS ζ h4 hζ PowerSeries.X)) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨fun _ ↦ (tateCurveSL R L).j, fun g _ ↦ by
        have hjeq : ∀ (W₁ W₂ : WeierstrassCurve (TateLaurentRing R))
            [W₁.IsElliptic] [W₂.IsElliptic], W₁ = W₂ → W₁.j = W₂.j := by
          rintro W₁ _ _ _ rfl; rfl
        have h := hjeq _ (tateCurveSL R L) (tateCurveSL_map_tateGaloisActSL ζ hζ g)
        rwa [WeierstrassCurve.map_j] at h⟩, ?_⟩
      apply Subtype.ext
      ext p
      change algebraMap R⟦X⟧ (TateLaurentRing R) (tateBasePSHom R L PowerSeries.X) *
          (tateCurveSL R L).j = 1
      rw [tateBasePSHom_X, tateRecipJPS_mul_j_eq_one]
    rw [hAlg]
    simpa [map_pow] using hunit1.pow k
  · intro f
    have hclear : ∀ p : TateIndex L, ∃ (m : ℕ) (a : R⟦X⟧),
        f.1 p * algebraMap R⟦X⟧ (TateLaurentRing R) (PowerSeries.X ^ m) =
          algebraMap R⟦X⟧ (TateLaurentRing R) a := fun p ↦ by
      obtain ⟨⟨a, ⟨s, ⟨m, hm⟩⟩⟩, hmk⟩ :=
        IsLocalization.surj (Submonoid.powers (PowerSeries.X : R⟦X⟧)) (f.1 p)
      exact ⟨m, a, by simpa [hm] using hmk⟩
    choose m a hm using hclear
    let M := Finset.univ.sup m
    have hle : ∀ p : TateIndex L, m p ≤ L * M := fun p ↦
      (Finset.le_sup (Finset.mem_univ p)).trans
        (Nat.le_mul_of_pos_left M (Nat.pos_of_ne_zero (NeZero.ne L)))
    let b : TateIndex L → R⟦X⟧ := fun p ↦ a p * PowerSeries.X ^ (L * M - m p) * (u : R⟦X⟧) ^ M
    have hbf : ∀ p : TateIndex L,
        f.1 p * algebraMap R⟦X⟧ (TateLaurentRing R) (tateRecipJPS R L ^ M) =
          algebraMap R⟦X⟧ (TateLaurentRing R) (b p) := fun p ↦ by
      rw [hu, mul_pow, ← pow_mul]
      have hpow : (PowerSeries.X : R⟦X⟧) ^ (L * M) =
          PowerSeries.X ^ m p * PowerSeries.X ^ (L * M - m p) := by
        rw [← pow_add, Nat.add_sub_of_le (hle p)]
      rw [hpow, map_mul, map_mul, ← mul_assoc, ← mul_assoc, hm p, ← map_mul, ← map_mul]
    have hb_inv : b ∈ tateCuspInvariantsPS ζ h4 hζ := fun g p ↦ by
      apply hinj_R
      rw [tateGaloisActPS_apply, ← tateGaloisActSL_algebraMap ζ hζ g, ← hbf (tateShear h4 g⁻¹ p),
        map_mul, f.2 g p, ← hbf p]
      congr 1
      rw [tateGaloisActSL_algebraMap ζ hζ g, map_pow]
      have hfix : PowerSeries.rescale (ζ ^ g.toAdd.val) (tateRecipJPS R L) = tateRecipJPS R L := by
        simpa [tateBasePSHom_X, tateGaloisActPS_apply] using
          tateGaloisActPS_comp_tateBasePSHom ζ hζ g PowerSeries.X
      rw [hfix]
    refine ⟨⟨⟨b, hb_inv⟩, ⟨tateBaseToCuspInvariantsPS ζ h4 hζ PowerSeries.X ^ M, M, rfl⟩⟩, ?_⟩
    rw [hAlg]
    apply Subtype.ext
    funext p
    simp only [Subring.coe_mul, Pi.mul_apply, map_pow]
    change f.1 p * (algebraMap R⟦X⟧ (TateLaurentRing R) (tateBasePSHom R L PowerSeries.X)) ^ M =
      algebraMap R⟦X⟧ (TateLaurentRing R) (b p)
    rw [tateBasePSHom_X, ← map_pow, hbf p]
  · intro x y hxy
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_one, one_mul]
    rw [hAlg] at hxy
    apply Subtype.ext
    funext p
    exact hinj_R (congrFun (congrArg Subtype.val hxy) p)

end CuspInvariants

/-- Helper wrapper on `R⟦X⟧` carrying the `R⟦t⟧`-module structure via `tateBasePSHom R L` without
colliding with `Algebra.id R⟦X⟧`. -/
private structure TateBaseMod (R : Type u) [CommRing R] (L : ℕ) [NeZero L] where
  val : R⟦X⟧

private noncomputable instance (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    AddCommGroup (TateBaseMod R L) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc _ _ _ := congrArg TateBaseMod.mk (add_assoc _ _ _)
  zero_add _ := congrArg TateBaseMod.mk (zero_add _)
  add_zero _ := congrArg TateBaseMod.mk (add_zero _)
  nsmul_zero _ := congrArg TateBaseMod.mk (zero_nsmul _)
  nsmul_succ _ _ := congrArg TateBaseMod.mk (succ_nsmul _ _)
  zsmul_zero' _ := congrArg TateBaseMod.mk (zero_zsmul _)
  zsmul_succ' _ _ := congrArg TateBaseMod.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg TateBaseMod.mk (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := congrArg TateBaseMod.mk (neg_add_cancel _)
  add_comm _ _ := congrArg TateBaseMod.mk (add_comm _ _)

private noncomputable instance (R : Type u) [CommRing R] (L : ℕ) [NeZero L] :
    Module R⟦X⟧ (TateBaseMod R L) where
  smul s a := ⟨tateBasePSHom R L s * a.val⟩
  one_smul a := congrArg TateBaseMod.mk (by rw [map_one, one_mul])
  mul_smul s t a := by
    change (⟨tateBasePSHom R L (s * t) * a.val⟩ : TateBaseMod R L) =
      ⟨tateBasePSHom R L s * (tateBasePSHom R L t * a.val)⟩
    congr 1; rw [map_mul, mul_assoc]
  smul_zero s := congrArg TateBaseMod.mk (mul_zero _)
  smul_add s a b := congrArg TateBaseMod.mk (mul_add _ _ _)
  add_smul s t a := by
    change (⟨tateBasePSHom R L (s + t) * a.val⟩ : TateBaseMod R L) =
      ⟨tateBasePSHom R L s * a.val + tateBasePSHom R L t * a.val⟩
    congr 1; rw [map_add, add_mul]
  zero_smul a := congrArg TateBaseMod.mk (by rw [map_zero, zero_mul])

section CuspInvariants

variable {R : Type u} [CommRing R] {L : ℕ} [NeZero L]

/-- Over a Noetherian ring `R`, `tateCuspInvariantsPS ζ h4 hζ` is a finite `R⟦t⟧`-module via
`tateBaseToCuspInvariantsPS`. -/
theorem finite_tateCuspInvariantsPS [IsNoetherianRing R] (ζ : R) (h4 : 4 ≤ L)
    (hζ : IsPrimitiveRoot ζ L)
    [Algebra R⟦X⟧ (tateCuspInvariantsPS ζ h4 hζ)]
    (hAlg : algebraMap R⟦X⟧ (tateCuspInvariantsPS ζ h4 hζ) =
      tateBaseToCuspInvariantsPS ζ h4 hζ) :
    Module.Finite R⟦X⟧ (tateCuspInvariantsPS ζ h4 hζ) := by
  classical
  let eLin : (Fin L → R⟦X⟧) ≃ₗ[R⟦X⟧] TateBaseMod R L :=
    { toFun := fun c ↦ ⟨powerSeriesBaseEquiv R L c⟩
      invFun := fun a ↦ (powerSeriesBaseEquiv R L).symm a.val
      left_inv := fun c ↦ (powerSeriesBaseEquiv R L).symm_apply_apply c
      right_inv := fun ⟨a⟩ ↦ congrArg TateBaseMod.mk ((powerSeriesBaseEquiv R L).apply_symm_apply a)
      map_add' := fun c₁ c₂ ↦ congrArg TateBaseMod.mk (map_add _ c₁ c₂)
      map_smul' := fun s c ↦ congrArg TateBaseMod.mk (by
        rw [powerSeriesBaseEquiv_apply, powerSeriesBaseEquiv_apply, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, map_mul]
        ring) }
  have : Module.Finite R⟦X⟧ (TateBaseMod R L) := Module.Finite.equiv eLin
  have : Module.Finite R⟦X⟧ (TateIndex L → TateBaseMod R L) := inferInstance
  have : IsNoetherianRing R⟦X⟧ := inferInstance
  let emb : tateCuspInvariantsPS ζ h4 hζ →ₗ[R⟦X⟧] (TateIndex L → TateBaseMod R L) :=
    { toFun := fun f p ↦ ⟨f.1 p⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun s f ↦ funext fun p ↦ congrArg TateBaseMod.mk (by
        rw [Algebra.smul_def, RingHom.id_apply, hAlg]
        rfl) }
  have hemb_inj : Function.Injective emb := fun f₁ f₂ h ↦
    Subtype.ext (funext fun p ↦ congrArg TateBaseMod.val (congrFun h p))
  have hfg : (LinearMap.range emb).FG := IsNoetherian.noetherian (LinearMap.range emb)
  have : Module.Finite R⟦X⟧ (LinearMap.range emb) := Module.Finite.iff_fg.mpr hfg
  exact Module.Finite.equiv (LinearEquiv.ofInjective emb hemb_inj).symm

/-- **Punctured formal disc descent at `j = ∞`**: over any integral domain `R` with `4 ≤ L`,
`IsUnit (L : R)`, and a primitive `L`-th root of unity `ζ ∈ R`, the canonical map
`TateBaseLaurent R ⊗[R[X]] Y1CoordRing R L →+* (TateIndex L → TateLaurentRing R)^G`
is a ring isomorphism. -/
noncomputable def tateBaseLaurentTensorY1CoordRingEquiv [IsDomain R]
    (ζ : R) (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) (hζ : IsPrimitiveRoot ζ L)
    [Algebra R[X] (Y1CoordRing R L)]
    (hY1 : algebraMap R[X] (Y1CoordRing R L) = (y1JAlgHom R L h4).toRingHom) :
    (TateBaseLaurent R ⊗[R[X]] Y1CoordRing R L) ≃+* tateCuspInvariantsSL ζ h4 hζ := by
  let A := TateBaseLaurent R
  let M := A ⊗[R[X]] Y1CoordRing R L
  let ψJB : M →ₐ[A] (TateIndex L → TateJBase R L) :=
    Algebra.TensorProduct.lift
      (Algebra.ofId A (TateIndex L → TateJBase R L))
      { toRingHom := RingHom.pi fun p ↦
          (tateJBaseEquiv R L).symm.toRingHom.comp (tateY1RingHom ζ h4 hLR hζ p)
        commutes' := fun f ↦ by
          funext p
          apply (tateJBaseEquiv R L).injective
          change tateJBaseEquiv R L ((tateJBaseEquiv R L).symm
              (tateY1RingHom ζ h4 hLR hζ p (algebraMap R[X] (Y1CoordRing R L) f))) =
            tateJBaseEquiv R L (algebraMap R[X] (TateJBase R L) f)
          rw [RingEquiv.apply_symm_apply, hY1, algebraMap_tateJBase]
          exact RingHom.congr_fun (tateY1RingHom_comp_y1JAlgHom ζ h4 hLR hζ p) f }
      (fun _ _ ↦ Commute.all _ _)
  let ψRaw : M →+* (TateIndex L → TateLaurentRing R) :=
    (RingEquiv.piCongrRight fun _ : TateIndex L ↦ tateJBaseEquiv R L).toRingHom.comp ψJB.toRingHom
  have hψRaw_tmul : ∀ (a : A) (y : Y1CoordRing R L) (p : TateIndex L),
      ψRaw (a ⊗ₜ[R[X]] y) p =
        tateBaseSLHom R L (tateBaseLaurentEquiv R a) * tateY1RingHom ζ h4 hLR hζ p y :=
    fun a y p ↦ by
      change tateJBaseEquiv R L (algebraMap A (TateJBase R L) a *
          (tateJBaseEquiv R L).symm (tateY1RingHom ζ h4 hLR hζ p y)) = _
      rw [map_mul, algebraMap_tateBaseLaurent_jBase, RingEquiv.apply_symm_apply]
  have hψ_mem : ∀ m : M, ψRaw m ∈ tateCuspInvariantsSL ζ h4 hζ := by
    intro m
    induction m using TensorProduct.inductionOn with
    | add m₁ m₂ h₁ h₂ =>
      rw [map_add]
      exact (tateCuspInvariantsSL ζ h4 hζ).add_mem h₁ h₂
    | tmul a y =>
      intro g p
      rw [hψRaw_tmul, hψRaw_tmul, map_mul, tateGaloisActSL_comp_tateBaseSLHom,
        tateGaloisActSL_tateY1RingHom, ← tateShear_mul, mul_inv_cancel, tateShear_one]
  let ψ : M →+* tateCuspInvariantsSL ζ h4 hζ :=
    ψRaw.codRestrict (tateCuspInvariantsSL ζ h4 hζ) hψ_mem
  have hbij : Function.Bijective ψ := by
    let eCancel : (TateJBase R L ⊗[A] M) ≃ₐ[TateJBase R L]
        (TateJBase R L ⊗[R[X]] Y1CoordRing R L) :=
      Algebra.TensorProduct.cancelBaseChange R[X] A (TateJBase R L) (TateJBase R L)
        (Y1CoordRing R L)
    let Φraw : (TateJBase R L ⊗[A] M) →+* (TateIndex L → TateLaurentRing R) :=
      (RingEquiv.piCongrRight fun _ : TateIndex L ↦ tateJBaseEquiv R L).toRingHom.comp
        ((AlgHom.pi (tateSectionSL ζ h4 hLR hζ hY1)).toRingHom.comp eCancel.toRingHom)
    have hΦ_bij : Function.Bijective Φraw :=
      (RingEquiv.piCongrRight _).bijective.comp
        ((exists_y1CoordRing_tensor_tateLaurent_equiv ζ h4 hLR hζ hY1).comp eCancel.bijective)
    have hΦ_tmul : ∀ (s : TateJBase R L) (a : A) (y : Y1CoordRing R L) (p : TateIndex L),
        Φraw (s ⊗ₜ[A] (a ⊗ₜ[R[X]] y)) p =
          tateJBaseEquiv R L s *
            (tateBaseSLHom R L (tateBaseLaurentEquiv R a) * tateY1RingHom ζ h4 hLR hζ p y) := by
      intro s a y p
      have hc : eCancel (s ⊗ₜ[A] (a ⊗ₜ[R[X]] y)) = (a • s) ⊗ₜ[R[X]] y :=
        Algebra.TensorProduct.cancelBaseChange_tmul R[X] A (TateJBase R L)
          (TateJBase R L) (Y1CoordRing R L) s a y
      change tateJBaseEquiv R L (tateSectionSL ζ h4 hLR hζ hY1 p
          (eCancel (s ⊗ₜ[A] (a ⊗ₜ[R[X]] y)))) = _
      rw [hc, tateSectionSL_tmul, Algebra.smul_def, map_mul, map_mul,
        algebraMap_tateBaseLaurent_jBase, RingEquiv.apply_symm_apply]
      ring
    have hΦ_equiv : ∀ (g : Multiplicative (ZMod L)) (z : TateJBase R L ⊗[A] M) (p : TateIndex L),
        Φraw (LinearMap.rTensor M (tateGaloisActJBLinear ζ hζ g) z) p =
          tateGaloisActSL ζ hζ g (Φraw z (tateShear h4 g⁻¹ p)) := by
      intro g z p
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
      | tmul s m =>
        rw [LinearMap.rTensor_tmul]
        induction m using TensorProduct.inductionOn with
        | add m₁ m₂ h₁ h₂ =>
          rw [tmul_add, tmul_add, map_add, map_add, Pi.add_apply, Pi.add_apply, map_add, h₁, h₂]
        | tmul a y =>
          rw [hΦ_tmul, hΦ_tmul, map_mul, map_mul, tateGaloisActSL_comp_tateBaseSLHom,
            tateGaloisActSL_tateY1RingHom, ← tateShear_mul, mul_inv_cancel, tateShear_one]
          congr 1
          exact (tateJBaseEquiv R L).apply_symm_apply _
    have hΦ_one : ∀ (m : M) (p : TateIndex L),
        Φraw ((1 : TateJBase R L) ⊗ₜ[A] m) p = (ψ m).1 p := by
      intro m p
      induction m using TensorProduct.inductionOn with
      | add m₁ m₂ h₁ h₂ =>
        rw [tmul_add, map_add, map_add, Subring.coe_add, Pi.add_apply, Pi.add_apply, h₁, h₂]
      | tmul a y =>
        rw [hΦ_tmul, map_one, one_mul]
        exact (hψRaw_tmul a y p).symm
    obtain ⟨h1_inj, h1_inv⟩ := tateGalois_tensor_invariants_bijective ζ hLR hζ M
    refine ⟨?_, ?_⟩
    · intro m₁ m₂ hm
      apply h1_inj
      apply hΦ_bij.1
      ext p
      rw [hΦ_one, hΦ_one, hm]
    · intro f
      obtain ⟨z, hz⟩ := hΦ_bij.2 f.1
      have hz_inv : ∀ g : Multiplicative (ZMod L),
          LinearMap.rTensor M (tateGaloisActJBLinear ζ hζ g) z = z := fun g ↦ by
        apply hΦ_bij.1
        ext p
        rw [hΦ_equiv, hz, f.2 g p]
      obtain ⟨m, hm⟩ := h1_inv z hz_inv
      refine ⟨m, Subtype.ext (funext fun p ↦ ?_)⟩
      rw [← hΦ_one, hm, hz]
  exact RingEquiv.ofBijective ψ hbij

theorem tateBaseLaurentTensorY1CoordRingEquiv_tmul [IsDomain R]
    (ζ : R) (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) (hζ : IsPrimitiveRoot ζ L)
    [Algebra R[X] (Y1CoordRing R L)]
    (hY1 : algebraMap R[X] (Y1CoordRing R L) = (y1JAlgHom R L h4).toRingHom)
    (a : TateBaseLaurent R) (y : Y1CoordRing R L) (p : TateIndex L) :
    (tateBaseLaurentTensorY1CoordRingEquiv ζ h4 hLR hζ hY1 (a ⊗ₜ[R[X]] y)).1 p =
      tateBaseSLHom R L (tateBaseLaurentEquiv R a) * tateY1RingHom ζ h4 hLR hζ p y := by
  change tateJBaseEquiv R L (algebraMap (TateBaseLaurent R) (TateJBase R L) a *
      (tateJBaseEquiv R L).symm (tateY1RingHom ζ h4 hLR hζ p y)) = _
  rw [map_mul, algebraMap_tateBaseLaurent_jBase, RingEquiv.apply_symm_apply]

end CuspInvariants

end PaperLib.GaloisRepresentation.ModularNewform.ModularCuspInvariants
