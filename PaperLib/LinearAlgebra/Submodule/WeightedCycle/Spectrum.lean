module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.GroupTheory.Perm.Cycle.Coeff
public import TauCeti.LinearAlgebra.WeightedCycle.Basic

import PaperLib.FieldTheory.Minpoly.Charpoly
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.WeightedCycle.Family.Basic

/-!
# Iterates, Invertibility, Nilpotency, Eigenspaces, and Spectral Invariants of Weighted Cycles

This module develops the iterate, invertibility, nilpotency, eigenspace, and spectral theory of
the weighted cyclic shift `TauCeti.WeightedCycle.linearMap` on `Fin (n + 1) → M` and of finite
families of weighted cycles on a module basis.

Over an arbitrary commutative semiring `A` and `A`-module `M`, iterating `linearMap a` `k` times
shifts coordinates along `(finRotate (n + 1)) ^ k` while scaling by the cycle coefficients
`(finRotate (n + 1)).cycleCoeff a i k`. Because `(finRotate (n + 1)) ^ (n + 1) = 1` and the full
cycle coefficient equals the monodromy `∏ i, a i`, the `(n + 1)`-st iterate collapses to scalar
multiplication `(∏ i, a i) • 1`. From this periodicity identity we obtain:

* characterization of nilpotency `IsNilpotent (linearMap a (M := A)) ↔ IsNilpotent (∏ i, a i)`
  over every commutative semiring `A` (and `↔ ∏ i, a i = 0` when `A` is reduced);
* explicit linear automorphism `PaperLib.WeightedCycle.linearEquivOfIsUnit` when
  `IsUnit (∏ i, a i)` with inverse `(h.unit⁻¹ : Aˣ) • (linearMap a) ^ n` acting
  coordinatewise by `u⁻¹ • v (finRotate (n + 1) i)`, and equivalence of bijectivity,
  surjectivity, unit monodromy, and unit weights on `Fin (n + 1) → A`;
* annihilation of `linearMap a` by `X ^ (n + 1) - C (∏ i, a i)` and an explicit `A`-linear
  equivalence `PaperLib.WeightedCycle.eigenspaceEquivTorsion` identifying the `(u : A)`-eigenspace
  for any unit `u : Aˣ` with `Submodule.torsionBy A M ((∏ i, a i) - (u : A) ^ (n + 1))`;
* closed formulas for `LinearMap.toMatrix'`, `LinearMap.trace`, `LinearMap.det`, and
  `LinearMap.charpoly` of `linearMap a`, together with
  `PaperLib.Module.Basis.det_of_weightedCycleFamily` and
  `PaperLib.Module.Basis.charpoly_of_weightedCycleFamily` for endomorphisms decomposing a finite
  basis into weighted cycles; and
* concrete non-vacuity witnesses on `Fin 2 → ℤ` and `Fin 2 → ZMod 4`.

## Main declarations

* `PaperLib.WeightedCycle.linearMap_single`, `PaperLib.WeightedCycle.linearMap_zero`,
  `PaperLib.WeightedCycle.linearMap_smul`, `PaperLib.WeightedCycle.linearMap_fin_one`:
  action on single-coordinate tuples, zero-weight vanishing, scalar homogeneity, and length-one
  scalar identity.
* `PaperLib.WeightedCycle.finRotate_pow_apply`, `PaperLib.WeightedCycle.finRotate_pow_card`,
  `PaperLib.WeightedCycle.cycleCoeff_finRotate_card`, `PaperLib.WeightedCycle.monodromy_finRotate`,
  `PaperLib.WeightedCycle.linearMap_pow_apply_rotate_pow`,
  `PaperLib.WeightedCycle.linearMap_pow_single`, `PaperLib.WeightedCycle.linearMap_pow_card`,
  `PaperLib.WeightedCycle.linearMap_pow_card_mul`,
  `PaperLib.WeightedCycle.linearMap_pow_card_mul_add`:
  cycle-coefficient iterate formulas and full-period monodromy periodicity.
* `PaperLib.WeightedCycle.linearMap_pow_card_eq_zero_of_prod_eq_zero`,
  `PaperLib.WeightedCycle.isNilpotent_linearMap_of_isNilpotent_prod`,
  `PaperLib.WeightedCycle.isNilpotent_linearMap_iff`,
  `PaperLib.WeightedCycle.isNilpotent_linearMap_iff_prod_eq_zero`,
  `PaperLib.WeightedCycle.linearEquivOfIsUnit`,
  `PaperLib.WeightedCycle.surjective_linearMap_iff`,
  `PaperLib.WeightedCycle.bijective_linearMap_iff`,
  `PaperLib.WeightedCycle.bijective_linearMap_iff_forall_isUnit`:
  nilpotency and invertibility dichotomy over commutative semirings.
* `PaperLib.WeightedCycle.aeval_linearMap_X_pow_sub_C`,
  `PaperLib.WeightedCycle.eigenspace_linearMap_unit_eq`,
  `PaperLib.WeightedCycle.eigenspaceEquivTorsion`:
  binomial annihilation and torsion classification of unit-eigenvalue eigenspaces.
* `PaperLib.WeightedCycle.toMatrix'_linearMap`, `PaperLib.WeightedCycle.trace_linearMap`,
  `PaperLib.WeightedCycle.det_linearMap`, `PaperLib.WeightedCycle.charpoly_linearMap`,
  `PaperLib.Module.Basis.det_of_weightedCycleFamily`,
  `PaperLib.Module.Basis.charpoly_of_weightedCycleFamily`:
  standard matrix, trace, determinant, and characteristic polynomial for single cycles and finite
  basis-cycle families.
* `PaperLib.WeightedCycle.exists_ne_zero_isNilpotent_linearMap_int`,
  `PaperLib.WeightedCycle.exists_pow_card_ne_zero_isNilpotent_linearMap_zmod_four`,
  `PaperLib.WeightedCycle.exists_bijective_not_isNilpotent_linearMap_int`:
  concrete non-vacuity witnesses over `ℤ` and `ZMod 4`.

## References

* N. Bourbaki, *Algebra. I. Chapters 1–3*, Springer-Verlag, Berlin, 1998, ISBN: `3-540-64243-9`.
* S. Lang, *Algebra*, 3rd ed., Springer, 2002, DOI: `10.1007/978-1-4613-0041-0`.
* T. Zaslavsky, *Biased graphs. I. Bias, balance, and gains*, J. Combin. Theory Ser. B (1989),
  DOI: `10.1016/0095-8956(89)90063-4`.
-/

public section

open scoped BigOperators Polynomial

namespace PaperLib.WeightedCycle

open TauCeti.WeightedCycle

section FinRotate

variable {n : ℕ}

/-- Raising `finRotate (n + 1)` to the natural value of `k : Fin (n + 1)` adds `k` in
`Fin (n + 1)`. -/
theorem finRotate_pow_apply (i k : Fin (n + 1)) :
    ((finRotate (n + 1) ^ (k : ℕ)) i) = i + k :=
  Fin.ext ((Fin.coe_finRotate_pow (k : ℕ) i).trans (Fin.val_add i k).symm)

/-- The `(n + 1)`-st power of the cyclic rotation `finRotate (n + 1)` is the identity
permutation. -/
@[simp]
theorem finRotate_pow_card : (finRotate (n + 1)) ^ (n + 1) = 1 := by
  have h := pow_orderOf_eq_one (finRotate (n + 1))
  rwa [TauCeti.orderOf_finRotate (Nat.add_one_ne_zero n)] at h

private theorem finRotate_ne_self {m : ℕ} (i : Fin (m + 2)) :
    finRotate (m + 2) i ≠ i :=
  Equiv.Perm.mem_support.mp (by rw [support_finRotate]; exact Finset.mem_univ i)

/-- Every element of `Fin (n + 1)` has minimal period `n + 1` under `finRotate (n + 1)`. -/
@[simp]
theorem minimalPeriod_finRotate (i : Fin (n + 1)) :
    Function.minimalPeriod (finRotate (n + 1)) i = n + 1 := by
  cases n with
  | zero => simp
  | succ m =>
    have hper : Function.IsPeriodicPt (finRotate (m + 2)) (m + 2) i := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, finRotate_pow_card,
        Equiv.Perm.one_apply]
    refine le_antisymm (hper.minimalPeriod_le (Nat.succ_pos _)) ?_
    have hm : (finRotate (m + 2) ^ Function.minimalPeriod (finRotate (m + 2)) i) i = i := by
      have h := Function.isPeriodicPt_minimalPeriod (finRotate (m + 2)) i
      rwa [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow] at h
    have hpow : finRotate (m + 2) ^ Function.minimalPeriod (finRotate (m + 2)) i = 1 :=
      (Equiv.Perm.IsCycle.pow_eq_one_iff' isCycle_finRotate (finRotate_ne_self i)).mpr hm
    have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hpow
    rw [TauCeti.orderOf_finRotate (Nat.add_one_ne_zero _)] at hdvd
    exact Nat.le_of_dvd (hper.minimalPeriod_pos (Nat.succ_pos _)) hdvd

end FinRotate

section CommMonoid

variable {A : Type*} {n : ℕ} [CommMonoid A]

/-- Over a full period `n + 1`, the cycle coefficient of `finRotate (n + 1)` at any starting
index `i` equals the product of all weights `∏ j, a j`. -/
@[simp, grind =]
theorem cycleCoeff_finRotate_card (a : Fin (n + 1) → A) (i : Fin (n + 1)) :
    (finRotate (n + 1)).cycleCoeff a i (n + 1) = ∏ j, a j := by
  rw [Equiv.Perm.cycleCoeff_def, ← Fin.prod_univ_eq_prod_range]
  simp_rw [finRotate_pow_apply]
  exact Equiv.prod_comp (Equiv.addLeft i) a

/-- The permutation monodromy of `finRotate (n + 1)` at any index `i` equals `∏ j, a j`. -/
@[simp, grind =]
theorem monodromy_finRotate (a : Fin (n + 1) → A) (i : Fin (n + 1)) :
    (finRotate (n + 1)).monodromy a i = ∏ j, a j := by
  rw [Equiv.Perm.monodromy_def, minimalPeriod_finRotate, cycleCoeff_finRotate_card]

end CommMonoid

section CommSemiring

variable {A M : Type*} {n : ℕ} [CommSemiring A] [AddCommMonoid M] [Module A M]

/-- On a single-coordinate tuple `Pi.single i m`, `linearMap a` shifts the support to
`finRotate (n + 1) i` and scales the value by `a i`. -/
@[simp, grind =]
theorem linearMap_single (a : Fin (n + 1) → A) (i : Fin (n + 1)) (m : M) :
    linearMap a (Pi.single i m) = Pi.single (finRotate (n + 1) i) (a i • m) := by
  ext j
  obtain ⟨k, rfl⟩ := (finRotate (n + 1)).surjective j
  rw [linearMap_apply_rotate]
  by_cases hik : k = i
  · subst hik
    simp
  · simp [hik]

/-- The weighted cyclic shift associated with the zero weight tuple is the zero linear map. -/
@[simp, grind =]
theorem linearMap_zero :
    linearMap (0 : Fin (n + 1) → A) =
      (0 : (Fin (n + 1) → M) →ₗ[A] (Fin (n + 1) → M)) := by
  refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
  rw [LinearMap.zero_apply, Pi.zero_apply, linearMap_apply, Pi.zero_apply, zero_smul]

/-- Scaling the weight tuple `a` by `c : A` scales `linearMap a` by `c`. -/
theorem linearMap_smul (c : A) (a : Fin (n + 1) → A) :
    linearMap (c • a) = c • linearMap a (M := M) := by
  refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
  simp only [linearMap_apply, Pi.smul_apply, LinearMap.smul_apply, smul_assoc]

/-- On tuples of length one (`n = 0`), `linearMap a` is scalar multiplication by `a 0`. -/
theorem linearMap_fin_one (a : Fin 1 → A) :
    linearMap a = a 0 • (LinearMap.id : (Fin 1 → M) →ₗ[A] (Fin 1 → M)) := by
  refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
  rw [Fin.eq_zero j, linearMap_apply, Fin.eq_zero ((finRotate 1).symm 0)]
  rfl

/-- At coordinate `((finRotate (n + 1)) ^ k) i`, the `k`-th iterate of `linearMap a` multiplies
`v i` by the cycle coefficient `(finRotate (n + 1)).cycleCoeff a i k`. -/
theorem linearMap_pow_apply_rotate_pow (a : Fin (n + 1) → A) (v : Fin (n + 1) → M)
    (i : Fin (n + 1)) (k : ℕ) :
    (((linearMap a) ^ k) v) (((finRotate (n + 1)) ^ k) i) =
      (finRotate (n + 1)).cycleCoeff a i k • v i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', Equiv.Perm.mul_apply,
      linearMap_apply_rotate, ih, Equiv.Perm.cycleCoeff_succ, mul_comm, mul_smul]

/-- Iterating `linearMap a` `k` times on `Pi.single i m` shifts its support to
`((finRotate (n + 1)) ^ k) i` and scales its value by `(finRotate (n + 1)).cycleCoeff a i k`. -/
@[simp, grind =]
theorem linearMap_pow_single (a : Fin (n + 1) → A) (i : Fin (n + 1)) (m : M) (k : ℕ) :
    ((linearMap a) ^ k) (Pi.single i m) =
      Pi.single (((finRotate (n + 1)) ^ k) i) ((finRotate (n + 1)).cycleCoeff a i k • m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, linearMap_single, pow_succ',
      Equiv.Perm.mul_apply, Equiv.Perm.cycleCoeff_succ, mul_comm, mul_smul]

/-- Over one full period `n + 1`, `(linearMap a) ^ (n + 1)` acts on `Fin (n + 1) → M` as scalar
multiplication by the monodromy `∏ i, a i`. -/
theorem linearMap_pow_card (a : Fin (n + 1) → A) :
    (linearMap a (M := M)) ^ (n + 1) = (∏ i, a i) • (1 : Module.End A (Fin (n + 1) → M)) := by
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  have h := linearMap_pow_apply_rotate_pow a v i (n + 1)
  rw [finRotate_pow_card, Equiv.Perm.one_apply, cycleCoeff_finRotate_card] at h
  simpa using h

/-- On multiples `(n + 1) * q` of the cycle length, `linearMap a` acts as scalar multiplication by
`(∏ i, a i) ^ q`. -/
theorem linearMap_pow_card_mul (a : Fin (n + 1) → A) (q : ℕ) :
    (linearMap a (M := M)) ^ ((n + 1) * q) =
      (∏ i, a i) ^ q • (1 : Module.End A (Fin (n + 1) → M)) := by
  rw [pow_mul, linearMap_pow_card, smul_pow, one_pow]

/-- Euclidean periodicity of iterates of `linearMap a`: advancing by `q` full periods multiplies
`(linearMap a) ^ r` by `(∏ i, a i) ^ q`. -/
theorem linearMap_pow_card_mul_add (a : Fin (n + 1) → A) (q r : ℕ) :
    (linearMap a (M := M)) ^ ((n + 1) * q + r) =
      (∏ i, a i) ^ q • (linearMap a (M := M)) ^ r := by
  rw [pow_add, linearMap_pow_card_mul, smul_mul_assoc, one_mul]

/-- If the monodromy `∏ i, a i` is zero, then `(linearMap a) ^ (n + 1) = 0` on every `A`-module
`M`. -/
theorem linearMap_pow_card_eq_zero_of_prod_eq_zero {a : Fin (n + 1) → A} (h : ∏ i, a i = 0) :
    (linearMap a (M := M)) ^ (n + 1) = 0 := by
  rw [linearMap_pow_card, h, zero_smul]

/-- If the monodromy `∏ i, a i` is nilpotent in `A`, then `linearMap a` is nilpotent on every
`A`-module `M`. -/
theorem isNilpotent_linearMap_of_isNilpotent_prod {a : Fin (n + 1) → A}
    (h : IsNilpotent (∏ i, a i)) :
    IsNilpotent (linearMap a (M := M)) := by
  obtain ⟨q, hq⟩ := h
  exact ⟨(n + 1) * q, by rw [linearMap_pow_card_mul, hq, zero_smul]⟩

/-- When the monodromy `∏ i, a i` is a unit in `A`, `linearMap a` upgrades to an `A`-linear
automorphism of `Fin (n + 1) → M` with explicit inverse
`(h.unit⁻¹ : Aˣ) • (linearMap a) ^ n`. -/
noncomputable def linearEquivOfIsUnit (a : Fin (n + 1) → A) (h : IsUnit (∏ i, a i)) :
    (Fin (n + 1) → M) ≃ₗ[A] (Fin (n + 1) → M) :=
  LinearEquiv.ofLinearMap (linearMap a) ((h.unit⁻¹ : Aˣ) • (linearMap a (M := M)) ^ n)
    (by
      change linearMap a * ((h.unit⁻¹ : Aˣ) • (linearMap a (M := M)) ^ n) = 1
      rw [mul_smul_comm, ← pow_succ', linearMap_pow_card, Units.smul_def, smul_smul,
        Units.inv_mul_of_eq h.unit_spec, one_smul])
    (by
      change ((h.unit⁻¹ : Aˣ) • (linearMap a (M := M)) ^ n) * linearMap a = 1
      rw [smul_mul_assoc, ← pow_succ, linearMap_pow_card, Units.smul_def, smul_smul,
        Units.inv_mul_of_eq h.unit_spec, one_smul])

/-- The underlying linear map of `linearEquivOfIsUnit a h` is `linearMap a`. -/
theorem linearEquivOfIsUnit_def (a : Fin (n + 1) → A) (h : IsUnit (∏ i, a i)) :
    (linearEquivOfIsUnit (M := M) a h).toLinearMap = linearMap a := by
  ext v i
  simp [linearEquivOfIsUnit]

/-- Applying `linearEquivOfIsUnit a h` agrees with `linearMap a`. -/
@[simp, grind =]
theorem linearEquivOfIsUnit_apply (a : Fin (n + 1) → A) (h : IsUnit (∏ i, a i))
    (v : Fin (n + 1) → M) :
    linearEquivOfIsUnit a h v = linearMap a v := by
  simp [linearEquivOfIsUnit]

/-- The inverse of `linearEquivOfIsUnit a h` acts as `(h.unit⁻¹ : Aˣ) • (linearMap a) ^ n`. -/
@[simp, grind =]
theorem linearEquivOfIsUnit_symm_apply (a : Fin (n + 1) → A) (h : IsUnit (∏ i, a i))
    (v : Fin (n + 1) → M) :
    (linearEquivOfIsUnit a h).symm v = (h.unit⁻¹ : Aˣ) • ((linearMap a) ^ n) v := by
  simp [linearEquivOfIsUnit]

/-- Coordinatewise formula for the inverse of `linearEquivOfIsUnit`: if `u : Aˣ` represents the
weight `a i`, then `(linearEquivOfIsUnit a h).symm v i = u⁻¹ • v (finRotate (n + 1) i)`. -/
theorem linearEquivOfIsUnit_symm_apply_coord (a : Fin (n + 1) → A) (h : IsUnit (∏ i, a i))
    (v : Fin (n + 1) → M) (i : Fin (n + 1)) {u : Aˣ} (hu : (u : A) = a i) :
    (linearEquivOfIsUnit a h).symm v i = u⁻¹ • v (finRotate (n + 1) i) := by
  have hi : ∀ k, IsUnit (a k) := fun k ↦ (IsUnit.prod_univ_iff.mp h) k
  let w : Fin (n + 1) → M := fun k ↦ ((hi k).unit⁻¹ : Aˣ) • v (finRotate (n + 1) k)
  have hw : linearEquivOfIsUnit a h w = v := by
    ext j
    obtain ⟨k, rfl⟩ := (finRotate (n + 1)).surjective j
    simp only [linearEquivOfIsUnit_apply, linearMap_apply_rotate, w, Units.smul_def, smul_smul]
    have hcancel : a k * (((hi k).unit⁻¹ : Aˣ) : A) = 1 := by
      nth_rw 1 [← (hi k).unit_spec]
      exact Units.mul_inv (hi k).unit
    rw [hcancel, one_smul]
  have hsymm : (linearEquivOfIsUnit a h).symm v = w :=
    (linearEquivOfIsUnit a h).symm_apply_eq.mpr hw.symm
  rw [hsymm]
  have hu_eq : (hi i).unit = u := Units.ext ((hi i).unit_spec.trans hu.symm)
  simp [w, hu_eq]

end CommSemiring

section FreeCoordSemiring

variable {A : Type*} {n : ℕ} [CommSemiring A]

/-- Over any commutative semiring `A`, `linearMap a` on `Fin (n + 1) → A` is nilpotent if and only
if the monodromy `∏ i, a i` is nilpotent in `A`. -/
theorem isNilpotent_linearMap_iff (a : Fin (n + 1) → A) :
    IsNilpotent (linearMap a (M := A)) ↔ IsNilpotent (∏ i, a i) := by
  refine ⟨?_, isNilpotent_linearMap_of_isNilpotent_prod⟩
  rintro ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hpow : (linearMap a (M := A)) ^ ((n + 1) * q) = 0 := by
    rw [mul_comm, pow_mul, hq, zero_pow (Nat.succ_ne_zero n)]
  have heval := congr_fun (DFunLike.congr_fun hpow (Pi.single 0 (1 : A))) 0
  simpa [linearMap_pow_card_mul] using heval

/-- Over a reduced commutative semiring `A`, `linearMap a` on `Fin (n + 1) → A` is nilpotent if
and only if `∏ i, a i = 0`. -/
theorem isNilpotent_linearMap_iff_prod_eq_zero [IsReduced A] (a : Fin (n + 1) → A) :
    IsNilpotent (linearMap a (M := A)) ↔ ∏ i, a i = 0 := by
  rw [isNilpotent_linearMap_iff, isNilpotent_iff_eq_zero]

/-- On `Fin (n + 1) → A` over any commutative semiring `A`, `linearMap a` is surjective if and
only if its monodromy `∏ i, a i` is a unit in `A`. -/
theorem surjective_linearMap_iff (a : Fin (n + 1) → A) :
    Function.Surjective (linearMap a (M := A)) ↔ IsUnit (∏ i, a i) := by
  refine ⟨fun hsurj ↦ ?_, fun h ↦ ?_⟩
  · have hiter : Function.Surjective ⇑((linearMap a (M := A)) ^ (n + 1)) := by
      rw [FunLike.coe_pow_eq_iterate]
      exact hsurj.iterate (n + 1)
    obtain ⟨u, hu⟩ := hiter (Pi.single 0 (1 : A))
    have h0 := congr_fun hu 0
    rw [linearMap_pow_card, LinearMap.smul_apply, one_apply_eq_self, Pi.smul_apply,
      smul_eq_mul, Pi.single_eq_same] at h0
    exact isUnit_iff_exists_inv.mpr ⟨u 0, h0⟩
  · have hcoe : ⇑(linearEquivOfIsUnit (M := A) a h) = ⇑(linearMap a (M := A)) :=
      funext (linearEquivOfIsUnit_apply a h)
    rw [← hcoe]
    exact (linearEquivOfIsUnit (M := A) a h).surjective

/-- On `Fin (n + 1) → A` over any commutative semiring `A`, `linearMap a` is bijective if and only
if its monodromy `∏ i, a i` is a unit in `A`. -/
theorem bijective_linearMap_iff (a : Fin (n + 1) → A) :
    Function.Bijective (linearMap a (M := A)) ↔ IsUnit (∏ i, a i) := by
  refine ⟨fun h ↦ (surjective_linearMap_iff a).mp h.surjective, fun h ↦ ?_⟩
  have hcoe : ⇑(linearEquivOfIsUnit (M := A) a h) = ⇑(linearMap a (M := A)) :=
    funext (linearEquivOfIsUnit_apply a h)
  rw [← hcoe]
  exact (linearEquivOfIsUnit (M := A) a h).bijective

/-- On `Fin (n + 1) → A` over any commutative semiring `A`, `linearMap a` is bijective if and only
if every weight `a i` is a unit in `A`. -/
theorem bijective_linearMap_iff_forall_isUnit (a : Fin (n + 1) → A) :
    Function.Bijective (linearMap a (M := A)) ↔ ∀ i, IsUnit (a i) := by
  rw [bijective_linearMap_iff, IsUnit.prod_univ_iff]

/-- In the standard basis of `Fin (n + 1) → A`, `LinearMap.toMatrix' (linearMap a)` is the
weighted cyclic shift matrix whose `(j, i)`-entry is `a i` if `j = finRotate (n + 1) i` and `0`
otherwise. -/
@[simp, grind =]
theorem toMatrix'_linearMap (a : Fin (n + 1) → A) :
    LinearMap.toMatrix' (linearMap a) =
      Matrix.of fun j i ↦ if j = finRotate (n + 1) i then a i else 0 := by
  ext j i
  rw [LinearMap.toMatrix'_apply, linearMap_single, Pi.single_apply, Matrix.of_apply]
  split_ifs with h <;> simp

/-- Entrywise formula for the standard matrix of `linearMap a` on `Fin (n + 1) → A`. -/
theorem toMatrix'_linearMap_apply (a : Fin (n + 1) → A) (j i : Fin (n + 1)) :
    LinearMap.toMatrix' (linearMap a) j i =
      if j = finRotate (n + 1) i then a i else 0 := by
  rw [toMatrix'_linearMap, Matrix.of_apply]

/-- The trace of `linearMap a` on `Fin (n + 1) → A` equals `a 0` when `n = 0` and vanishes for
every `n ≥ 1`. -/
@[simp, grind =]
theorem trace_linearMap (a : Fin (n + 1) → A) :
    LinearMap.trace A (Fin (n + 1) → A) (linearMap a) = if n = 0 then a 0 else 0 := by
  conv_lhs => rw [← Matrix.toLin'_toMatrix' (linearMap a)]
  rw [Matrix.trace_toLin'_eq, toMatrix'_linearMap, Matrix.trace]
  cases n with
  | zero =>
    simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : i ≠ finRotate (m + 2) i := (finRotate_ne_self i).symm
    simp only [Matrix.diag, Matrix.of_apply, hne, ↓reduceIte]

end FreeCoordSemiring

section Eigenspace

variable {A M : Type*} {n : ℕ} [CommRing A] [AddCommGroup M] [Module A M]

/-- The monic binomial `X ^ (n + 1) - C (∏ i, a i)` annihilates `linearMap a` on any `A`-module
`M`. -/
theorem aeval_linearMap_X_pow_sub_C (a : Fin (n + 1) → A) :
    Polynomial.aeval (linearMap a (M := M))
      (Polynomial.X ^ (n + 1) - Polynomial.C (∏ i, a i)) = 0 := by
  rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    linearMap_pow_card, sub_self]

/-- For any unit `u : Aˣ`, the `(u : A)`-eigenspace of `linearMap a` coincides with the fixed
submodule of `linearMap ((u⁻¹ : Aˣ) • a)`. -/
theorem eigenspace_linearMap_unit_eq (a : Fin (n + 1) → A) (u : Aˣ) :
    Module.End.eigenspace (linearMap a (M := M)) (u : A) =
      (linearMap ((u⁻¹ : Aˣ) • a)).fixedSubmodule := by
  ext v
  rw [Module.End.mem_eigenspace_iff, LinearMap.mem_fixedSubmodule_iff, Units.smul_def,
    linearMap_smul, LinearMap.smul_apply]
  constructor
  · intro hv
    rw [hv, smul_smul, Units.inv_mul, one_smul]
  · intro hv
    calc
      linearMap a v = (u : A) • (((u⁻¹ : Aˣ) : A) • linearMap a v) := by
        rw [smul_smul, Units.mul_inv, one_smul]
      _ = (u : A) • v := by rw [hv]

/-- Rescaling weights by `u⁻¹` identifies `((∏ i, (u⁻¹ • a) i) - 1)`-torsion with
`((∏ i, a i) - u ^ (n + 1))`-torsion. -/
theorem torsionBy_units_inv_smul_prod_sub_one_eq (a : Fin (n + 1) → A) (u : Aˣ) :
    Submodule.torsionBy A M ((∏ i, ((u⁻¹ : Aˣ) • a) i) - 1) =
      Submodule.torsionBy A M ((∏ i, a i) - (u : A) ^ (n + 1)) := by
  have hprod : ∏ i, ((u⁻¹ : Aˣ) • a) i = ((u⁻¹ : Aˣ) : A) ^ (n + 1) * ∏ i, a i := by
    simp [Units.smul_def, Finset.prod_mul_distrib]
  have hmul₁ : (u : A) ^ (n + 1) * (((u⁻¹ : Aˣ) : A) ^ (n + 1) * (∏ i, a i) - 1) =
      (∏ i, a i) - (u : A) ^ (n + 1) := by
    rw [mul_sub, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul, mul_one]
  have hmul₂ : ((u⁻¹ : Aˣ) : A) ^ (n + 1) * ((∏ i, a i) - (u : A) ^ (n + 1)) =
      ((u⁻¹ : Aˣ) : A) ^ (n + 1) * (∏ i, a i) - 1 := by
    rw [mul_sub, ← mul_pow, Units.inv_mul, one_pow]
  ext m
  simp only [Submodule.mem_torsionBy_iff, hprod]
  constructor
  · intro hm
    rw [← hmul₁, mul_smul, hm, smul_zero]
  · intro hm
    rw [← hmul₂, mul_smul, hm, smul_zero]

private theorem partialProd_init_units_smul (a : Fin (n + 1) → A) (u : Aˣ) (i : Fin (n + 1)) :
    Fin.partialProd (Fin.init ((u⁻¹ : Aˣ) • a)) i =
      ((u⁻¹ : Aˣ) : A) ^ (i : ℕ) * Fin.partialProd (Fin.init a) i := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [Fin.val_castSucc] at ih
    rw [Fin.partialProd_succ, Fin.partialProd_succ, ih, Fin.val_succ, pow_succ]
    simp only [Fin.init, Pi.smul_apply, Units.smul_def]
    ring

/-- Evaluation at coordinate `0` identifies the `(u : A)`-eigenspace of `linearMap a` for a unit
`u : Aˣ` with the `((∏ i, a i) - (u : A) ^ (n + 1))`-torsion submodule of `M`. -/
def eigenspaceEquivTorsion (a : Fin (n + 1) → A) (u : Aˣ) :
    Module.End.eigenspace (linearMap a (M := M)) (u : A) ≃ₗ[A]
      Submodule.torsionBy A M ((∏ i, a i) - (u : A) ^ (n + 1)) :=
  (LinearEquiv.ofEq _ _ (eigenspace_linearMap_unit_eq a u)).trans <|
    (fixedEquivTorsion ((u⁻¹ : Aˣ) • a)).trans <|
      LinearEquiv.ofEq _ _ (torsionBy_units_inv_smul_prod_sub_one_eq a u)

/-- Explicit composite definition of `eigenspaceEquivTorsion a u` via `fixedEquivTorsion`. -/
theorem eigenspaceEquivTorsion_def (a : Fin (n + 1) → A) (u : Aˣ) :
    eigenspaceEquivTorsion (M := M) a u =
      ((LinearEquiv.ofEq _ _ (eigenspace_linearMap_unit_eq a u)).trans
        ((fixedEquivTorsion ((u⁻¹ : Aˣ) • a)).trans
          (LinearEquiv.ofEq _ _ (torsionBy_units_inv_smul_prod_sub_one_eq a u)))) := by
  rfl

/-- `eigenspaceEquivTorsion a u` evaluates an eigenvector tuple at coordinate `0`. -/
@[simp, grind =]
theorem eigenspaceEquivTorsion_apply (a : Fin (n + 1) → A) (u : Aˣ)
    (v : Module.End.eigenspace (linearMap a (M := M)) (u : A)) :
    (eigenspaceEquivTorsion a u v : M) = v.val 0 := by
  simp [eigenspaceEquivTorsion]

/-- The inverse of `eigenspaceEquivTorsion a u` reconstructs coordinates via `u⁻ⁱ` times prefix
products. -/
@[simp, grind =]
theorem eigenspaceEquivTorsion_symm_apply (a : Fin (n + 1) → A) (u : Aˣ)
    (t : Submodule.torsionBy A M ((∏ i, a i) - (u : A) ^ (n + 1))) (i : Fin (n + 1)) :
    ((eigenspaceEquivTorsion a u).symm t).val i =
      (((u⁻¹ : Aˣ) : A) ^ (i : ℕ) * Fin.partialProd (Fin.init a) i) • t.val := by
  simp [eigenspaceEquivTorsion, partialProd_init_units_smul]

end Eigenspace

section CharpolyDet

variable {A : Type*} {n : ℕ} [CommRing A]

private theorem eq_one_or_eq_finRotate_of_forall {m : ℕ} (σ : Equiv.Perm (Fin (m + 2)))
    (hσ : ∀ i, σ i = i ∨ σ i = finRotate (m + 2) i) :
    σ = 1 ∨ σ = finRotate (m + 2) := by
  by_cases hrot : σ = finRotate (m + 2)
  · exact Or.inr hrot
  left
  have hex : ∃ x, σ x ≠ finRotate (m + 2) x := by
    by_contra! hall
    exact hrot (Equiv.ext hall)
  obtain ⟨x, hx⟩ := hex
  have hx_fix : σ x = x := (hσ x).resolve_right hx
  have hstep :
      ∀ y, σ y = y → σ ((finRotate (m + 2)).symm y) = (finRotate (m + 2)).symm y := by
    intro y hy
    rcases hσ ((finRotate (m + 2)).symm y) with hfix | hmov
    · exact hfix
    · rw [Equiv.apply_symm_apply] at hmov
      have heq : (finRotate (m + 2)).symm y = y := σ.injective (hmov.trans hy.symm)
      exact absurd ((Equiv.eq_symm_apply (finRotate (m + 2))).mp heq.symm)
        (finRotate_ne_self y)
  have hpow :
      ∀ r : ℕ, σ (((finRotate (m + 2)).symm ^ r) x) = ((finRotate (m + 2)).symm ^ r) x := by
    intro r
    induction r with
    | zero => simpa using hx_fix
    | succ r ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hstep _ ih
  refine Equiv.ext fun i ↦ ?_
  have hreach : ((finRotate (m + 2)).symm ^ ((x - i : Fin (m + 2)) : ℕ)) x = i := by
    apply ((finRotate (m + 2)) ^ ((x - i : Fin (m + 2)) : ℕ)).injective
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.inv_def, inv_pow, mul_inv_cancel,
      Equiv.Perm.one_apply, finRotate_pow_apply, add_sub_cancel]
  simpa [hreach] using hpow ((x - i : Fin (m + 2)) : ℕ)

/-- The determinant of `linearMap a` on `Fin (n + 1) → A` over any commutative ring `A` is
`(-1) ^ n * ∏ i, a i`. -/
@[simp, grind =]
theorem det_linearMap (a : Fin (n + 1) → A) :
    (linearMap a (M := A)).det = (-1) ^ n * ∏ i, a i := by
  rw [← LinearMap.det_toMatrix', toMatrix'_linearMap, Matrix.det_apply]
  rw [Finset.sum_eq_single (finRotate (n + 1))]
  · simp [sign_finRotate, Units.smul_def]
  · intro σ _ hσ
    have hex : ∃ i, σ i ≠ finRotate (n + 1) i := by
      by_contra! hall
      exact hσ (Equiv.ext hall)
    obtain ⟨i, hi⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ i), smul_zero]
    simp only [Matrix.of_apply, hi, ↓reduceIte]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- The characteristic polynomial of `linearMap a` on `Fin (n + 1) → A` over any commutative ring
`A` is `X ^ (n + 1) - C (∏ i, a i)`. -/
@[simp, grind =]
theorem charpoly_linearMap (a : Fin (n + 1) → A) :
    (linearMap a (M := A)).charpoly = Polynomial.X ^ (n + 1) - Polynomial.C (∏ i, a i) := by
  conv_lhs => rw [← Matrix.toLin'_toMatrix' (linearMap a)]
  rw [Matrix.charpoly_toLin', Matrix.charpoly]
  cases n with
  | zero =>
    rw [Matrix.det_eq_elem_of_card_eq_one (by simp) 0]
    simp
  | succ m =>
    let M := LinearMap.toMatrix' (linearMap a)
    change (Matrix.charmatrix M).det = _
    rw [Matrix.det_apply]
    have hne1 : (1 : Equiv.Perm (Fin (m + 2))) ≠ finRotate (m + 2) := by
      intro heq
      have := Equiv.Perm.ext_iff.mp heq 0
      exact (finRotate_ne_self (0 : Fin (m + 2))) this.symm
    rw [Finset.sum_eq_add (1 : Equiv.Perm (Fin (m + 2))) (finRotate (m + 2)) hne1]
    · have hterm1 : (Equiv.Perm.sign (1 : Equiv.Perm (Fin (m + 2)))) •
          (∏ i : Fin (m + 2), Matrix.charmatrix M ((1 : Equiv.Perm (Fin (m + 2))) i) i) =
          Polynomial.X ^ (m + 2) := by
        have hdiag : ∀ i : Fin (m + 2),
            Matrix.charmatrix M ((1 : Equiv.Perm (Fin (m + 2))) i) i = Polynomial.X := by
          intro i
          simp [M]
        rw [Equiv.Perm.sign_one, one_smul, Finset.prod_congr rfl fun i _ ↦ hdiag i,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hterm2 : (Equiv.Perm.sign (finRotate (m + 2))) •
          (∏ i : Fin (m + 2), Matrix.charmatrix M (finRotate (m + 2) i) i) =
          -Polynomial.C (∏ i, a i) := by
        have hoff : ∀ i : Fin (m + 2),
            Matrix.charmatrix M (finRotate (m + 2) i) i = -Polynomial.C (a i) := by
          intro i
          rw [Matrix.charmatrix_apply_ne _ _ _ (finRotate_ne_self i)]
          simp [M]
        rw [Finset.prod_congr rfl fun i _ ↦ hoff i, Finset.prod_neg, Finset.card_univ,
          Fintype.card_fin, ← map_prod, sign_finRotate, show m + 2 - 1 = m + 1 by omega,
          Units.smul_def, zsmul_eq_mul]
        push_cast
        have hsign : ((-1 : A[X]) ^ (m + 1)) * ((-1 : A[X]) ^ (m + 2)) = -1 := by
          rw [← pow_add, show (m + 1) + (m + 2) = 2 * (m + 1) + 1 by omega, pow_add, pow_mul,
            neg_one_sq, one_pow, one_mul, pow_one]
        calc
          (-1 : A[X]) ^ (m + 1) * ((-1 : A[X]) ^ (m + 2) * Polynomial.C (∏ i, a i))
              = ((-1 : A[X]) ^ (m + 1) * (-1 : A[X]) ^ (m + 2)) * Polynomial.C (∏ i, a i) := by
                ring
          _ = -Polynomial.C (∏ i, a i) := by rw [hsign, neg_one_mul]
      rw [hterm1, hterm2, sub_eq_add_neg]
    · rintro σ _ ⟨hσ1, hσrot⟩
      have hex : ∃ i, σ i ≠ i ∧ σ i ≠ finRotate (m + 2) i := by
        by_contra! hall
        rcases eq_one_or_eq_finRotate_of_forall σ
            (fun i ↦ or_iff_not_imp_left.mpr (hall i)) with rfl | rfl
        · exact hσ1 rfl
        · exact hσrot rfl
      obtain ⟨i, hi1, hi2⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ i), smul_zero]
      rw [Matrix.charmatrix_apply_ne _ _ _ hi1]
      dsimp only [M]
      rw [toMatrix'_linearMap_apply]
      simp only [hi2, ↓reduceIte, map_zero, neg_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

end CharpolyDet

section Witnesses

/-- Concrete length-two nilpotent witness on `Fin 2 → ℤ`: the weight tuple `![1, 0]` has
monodromy `0` and defines a nonzero weighted cyclic shift with `T_a ^ 2 = 0` that is nilpotent and
not bijective. -/
theorem linearMap_one_zero_fin_two_int :
    let a : Fin 2 → ℤ := ![1, 0]
    (∏ i, a i = 0) ∧
      linearMap a (M := ℤ) ≠ 0 ∧
        (linearMap a (M := ℤ)) ^ 2 = 0 ∧
          IsNilpotent (linearMap a (M := ℤ)) ∧
            ¬ Function.Bijective (linearMap a (M := ℤ)) := by
  let a : Fin 2 → ℤ := ![1, 0]
  have hprod : ∏ i, a i = 0 := by simp [a, Fin.prod_univ_two]
  refine ⟨hprod, ?_, linearMap_pow_card_eq_zero_of_prod_eq_zero hprod, ?_, ?_⟩
  · intro hzero
    have h1 := congr_fun (DFunLike.congr_fun hzero (Pi.single 0 (1 : ℤ))) 1
    simp at h1
  · rw [isNilpotent_linearMap_iff_prod_eq_zero]
    exact hprod
  · rw [bijective_linearMap_iff, hprod]
    exact not_isUnit_zero

/-- Non-vacuity witness on `Fin 2 → ℤ`: there exists a weight tuple defining a nonzero nilpotent
weighted cyclic shift of nilpotency index `2` that is not bijective. -/
theorem exists_ne_zero_isNilpotent_linearMap_int :
    ∃ a : Fin 2 → ℤ,
      linearMap a (M := ℤ) ≠ 0 ∧
        (linearMap a (M := ℤ)) ^ 2 = 0 ∧
          IsNilpotent (linearMap a (M := ℤ)) ∧
            ¬ Function.Bijective (linearMap a (M := ℤ)) :=
  ⟨![1, 0], linearMap_one_zero_fin_two_int.2⟩

/-- Concrete length-two non-reduced nilpotent witness on `Fin 2 → ZMod 4`: the weight tuple
`![2, 1]` has monodromy `2 ≠ 0` and satisfies `T_a ^ 2 = 2 • 1 ≠ 0`, yet `T_a ^ 4 = 0` so
`T_a` is nilpotent. -/
theorem linearMap_two_one_fin_two_zmod_four :
    let a : Fin 2 → ZMod 4 := ![2, 1]
    (∏ i, a i = (2 : ZMod 4)) ∧
      ∏ i, a i ≠ 0 ∧
        (linearMap a (M := ZMod 4)) ^ 2 = (2 : ZMod 4) • (1 : Module.End (ZMod 4) _) ∧
          (linearMap a (M := ZMod 4)) ^ 2 ≠ 0 ∧
            (linearMap a (M := ZMod 4)) ^ 4 = 0 ∧
              IsNilpotent (linearMap a (M := ZMod 4)) := by
  let a : Fin 2 → ZMod 4 := ![2, 1]
  have hprod : ∏ i, a i = (2 : ZMod 4) := by
    simp [a, Fin.prod_univ_two]
  have h2ne0 : (2 : ZMod 4) ≠ 0 := by decide
  have h2sq : (2 : ZMod 4) ^ 2 = 0 := by decide
  have hpow2 : (linearMap a (M := ZMod 4)) ^ 2 = (2 : ZMod 4) • (1 : Module.End (ZMod 4) _) := by
    rw [linearMap_pow_card, hprod]
  have hpow4 : (linearMap a (M := ZMod 4)) ^ 4 = 0 := by
    have h := linearMap_pow_card_mul (M := ZMod 4) a 2
    simpa [hprod, h2sq] using h
  refine ⟨hprod, ?_, hpow2, ?_, hpow4, ⟨4, hpow4⟩⟩
  · rw [hprod]
    exact h2ne0
  · intro hpow2_zero
    have hval := congr_fun (DFunLike.congr_fun hpow2_zero (Pi.single 0 (1 : ZMod 4))) 0
    rw [hpow2] at hval
    simp only [LinearMap.smul_apply, one_apply_eq_self, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_same, mul_one, LinearMap.zero_apply, Pi.zero_apply] at hval
    exact h2ne0 hval

/-- Non-vacuity witness on `Fin 2 → ZMod 4`: there exists a weight tuple with nonzero monodromy
and nonzero square whose `4`-th power vanishes. -/
theorem exists_pow_card_ne_zero_isNilpotent_linearMap_zmod_four :
    ∃ a : Fin 2 → ZMod 4,
      ∏ i, a i ≠ 0 ∧
        (linearMap a (M := ZMod 4)) ^ 2 ≠ 0 ∧
          (linearMap a (M := ZMod 4)) ^ 4 = 0 ∧
            IsNilpotent (linearMap a (M := ZMod 4)) := by
  obtain ⟨_, h1, _, h3, h4, h5⟩ := linearMap_two_one_fin_two_zmod_four
  exact ⟨![2, 1], h1, h3, h4, h5⟩

/-- Concrete length-two invertible witness on `Fin 2 → ℤ`: the signed weight tuple `![-1, 1]`
has monodromy `-1` and defines a bijective, non-nilpotent shift of determinant `1` and
characteristic polynomial `X ^ 2 + 1`. -/
theorem linearMap_neg_one_one_fin_two_int :
    let b : Fin 2 → ℤ := ![-1, 1]
    (∏ i, b i = -1) ∧
      Function.Bijective (linearMap b (M := ℤ)) ∧
        ¬ IsNilpotent (linearMap b (M := ℤ)) ∧
          (linearMap b (M := ℤ)).det = 1 ∧
            (linearMap b (M := ℤ)).charpoly = Polynomial.X ^ 2 + 1 := by
  let b : Fin 2 → ℤ := ![-1, 1]
  have hprod : ∏ i, b i = (-1 : ℤ) := by simp [b, Fin.prod_univ_two]
  refine ⟨hprod, ?_, ?_, ?_, ?_⟩
  · rw [bijective_linearMap_iff, hprod]
    exact isUnit_neg_one
  · rw [isNilpotent_linearMap_iff_prod_eq_zero, hprod]
    decide
  · rw [det_linearMap, hprod]
    norm_num
  · rw [charpoly_linearMap, hprod]
    simp [sub_neg_eq_add]

/-- Non-vacuity witness on `Fin 2 → ℤ`: there exists a weight tuple defining a bijective,
non-nilpotent weighted cyclic shift of determinant `1` and characteristic polynomial `X ^ 2 + 1`. -/
theorem exists_bijective_not_isNilpotent_linearMap_int :
    ∃ a : Fin 2 → ℤ,
      Function.Bijective (linearMap a (M := ℤ)) ∧
        ¬ IsNilpotent (linearMap a (M := ℤ)) ∧
          (linearMap a (M := ℤ)).det = 1 ∧
            (linearMap a (M := ℤ)).charpoly = Polynomial.X ^ 2 + 1 :=
  ⟨![-1, 1], linearMap_neg_one_one_fin_two_int.2⟩

end Witnesses

end PaperLib.WeightedCycle

namespace PaperLib.Module.Basis

open TauCeti.WeightedCycle PaperLib.WeightedCycle

section FamilyDetCharpoly

private theorem conj_equivFun_piCurry_eq_piMap {A V ι J : Type*} {n : J → ℕ} [CommSemiring A]
    [AddCommMonoid V] [Module A V] [Finite J] (b : _root_.Module.Basis ι A V)
    (e : (Σ j : J, Fin (n j + 1)) ≃ ι) (a : ∀ j, Fin (n j + 1) → A) (f : V →ₗ[A] V)
    (h : ∀ j i, f (b (e ⟨j, i⟩)) = a j i • b (e ⟨j, finRotate (n j + 1) i⟩)) :
    (((b.reindex e.symm).equivFun.trans
      (LinearEquiv.piCurry A fun j (_ : Fin (n j + 1)) ↦ A)).conj f) =
        LinearMap.piMap fun j ↦ TauCeti.WeightedCycle.linearMap (a j) := by
  let Φ := (b.reindex e.symm).equivFun.trans
    (LinearEquiv.piCurry A fun j (_ : Fin (n j + 1)) ↦ A)
  have hinter : Φ.toLinearMap ∘ₗ f =
      (LinearMap.piMap fun j ↦ TauCeti.WeightedCycle.linearMap (a j)) ∘ₗ Φ.toLinearMap :=
    b.equivFun_comp_eq_piMap_comp e a f h
  ext w j i
  have hw := DFunLike.congr_fun hinter (Φ.symm w)
  simpa [Φ, LinearEquiv.conj_apply] using congr_fun (congr_fun hw j) i

/-- For an endomorphism `f : V →ₗ[A] V` permuting a basis `b` partitioned by `e` into a finite
family of weighted cycles of lengths `n j + 1` with weights `a j`, the determinant of `f` is
`∏ j, (-1) ^ n j * ∏ i, a j i`. -/
theorem det_of_weightedCycleFamily {A V ι J : Type*} {n : J → ℕ} [CommRing A] [AddCommGroup V]
    [Module A V] [Fintype J] (b : _root_.Module.Basis ι A V)
    (e : (Σ j : J, Fin (n j + 1)) ≃ ι) (a : ∀ j, Fin (n j + 1) → A) (f : V →ₗ[A] V)
    (h : ∀ j i, f (b (e ⟨j, i⟩)) = a j i • b (e ⟨j, finRotate (n j + 1) i⟩)) :
    f.det = ∏ j, (-1) ^ n j * ∏ i, a j i := by
  let Φ := (b.reindex e.symm).equivFun.trans
    (LinearEquiv.piCurry A fun j (_ : Fin (n j + 1)) ↦ A)
  rw [← LinearMap.det_conj f Φ, ← LinearMap.comp_assoc, ← LinearEquiv.conj_apply,
    conj_equivFun_piCurry_eq_piMap b e a f h, LinearMap.det_piMap]
  exact Finset.prod_congr rfl fun j _ ↦ PaperLib.WeightedCycle.det_linearMap (a j)

/-- For an endomorphism `f : V →ₗ[A] V` of a finite free `A`-module `V` permuting a basis `b`
partitioned by `e` into a finite family of weighted cycles of lengths `n j + 1` with weights `a j`,
the characteristic polynomial of `f` is `∏ j, (X ^ (n j + 1) - C (∏ i, a j i))`. -/
theorem charpoly_of_weightedCycleFamily {A V ι J : Type*} {n : J → ℕ} [CommRing A]
    [AddCommGroup V] [Module A V] [Module.Free A V] [Module.Finite A V] [Fintype J]
    (b : _root_.Module.Basis ι A V) (e : (Σ j : J, Fin (n j + 1)) ≃ ι)
    (a : ∀ j, Fin (n j + 1) → A) (f : V →ₗ[A] V)
    (h : ∀ j i, f (b (e ⟨j, i⟩)) = a j i • b (e ⟨j, finRotate (n j + 1) i⟩)) :
    f.charpoly = ∏ j, (Polynomial.X ^ (n j + 1) - Polynomial.C (∏ i, a j i)) := by
  classical
  let Φ := (b.reindex e.symm).equivFun.trans
    (LinearEquiv.piCurry A fun j (_ : Fin (n j + 1)) ↦ A)
  let c : ∀ j : J, _root_.Module.Basis (Fin (n j + 1)) A (Fin (n j + 1) → A) :=
    fun j ↦ Pi.basisFun A (Fin (n j + 1))
  let g : ∀ j : J, (Fin (n j + 1) → A) →ₗ[A] (Fin (n j + 1) → A) :=
    fun j ↦ TauCeti.WeightedCycle.linearMap (a j)
  rw [← LinearEquiv.charpoly_conj Φ f, conj_equivFun_piCurry_eq_piMap b e a f h,
    ← LinearMap.charpoly_toMatrix (LinearMap.piMap g) (Pi.basis c),
    LinearMap.toMatrix_piMap c c g, Matrix.charpoly_blockDiagonal']
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [LinearMap.charpoly_toMatrix (g j) (c j)]
  exact PaperLib.WeightedCycle.charpoly_linearMap (a j)

end FamilyDetCharpoly

end PaperLib.Module.Basis
