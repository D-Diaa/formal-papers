module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Data.Fintype.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Canonical Serre-Tate Bilinear Pairing and Drinfeld Infinitesimal Deformations
Algebraic theory of Nicholas Katz's canonical Serre-Tate bilinear pairing and Vladimir Drinfeld's
infinitesimal deformation classification over Artin local rings and nilpotent thickenings:
unipotent multiplicative subgroups `1 + I ≤ Rˣ`, square-zero and first-order exponential
isomorphisms, Baer-sum groups of Drinfeld liftings, `ℤ`-bilinear Serre-Tate pairings, Katz's
equivalence and symmetry criterion for lattice polarizations, ring base change, odd-prime
`GL(Fin g, ZMod (p ^ m))` congruence decomposition, rank-`2`/`3` non-diagonal ground producers,
and sharpness obstructions.
## References
* N. M. Katz, *Serre-Tate local moduli*, Lecture Notes in Mathematics, Vol. 868, Springer, 1981,
  pp. 138-202, Theorem 2.1.
* B. Moonen, *Serre-Tate theory for moduli spaces of PEL type*, Ann. Sci. École Norm. Sup. (4)
  37 (2004), no. 2, 223-269, Sections 2-3.
-/

@[expose] public section

namespace AlgebraicGeometry.AbelianVarieties.KatzDrinfeldPair

/-! ### 1. Unipotent Formal Multiplicative Group `1 + I` and Nilpotent Units -/
/-- Truncated alternating geometric sum `∑_{k < N} (-x)^k` inverting `1 + x` when `x^N = 0`. -/
def geomSeriesAlt {R : Type*} [CommRing R] (x : R) (N : ℕ) : R :=
  ∑ k ∈ Finset.range N, (-x) ^ k
/-- At truncation length `0`, the alternating geometric sum vanishes. -/
@[scoped simp]
theorem geomSeriesAlt_zero {R : Type*} [CommRing R] (x : R) : geomSeriesAlt x 0 = 0 := by
  simp [geomSeriesAlt]
/-- At truncation length `2`, the alternating geometric sum equals `1 - x`. -/
theorem geomSeriesAlt_two {R : Type*} [CommRing R] (x : R) : geomSeriesAlt x 2 = 1 - x := by
  rw [geomSeriesAlt, Finset.sum_range_succ, Finset.sum_range_one]
  ring
/-- Right multiplication of `1 + x` by `geomSeriesAlt x N` telescopes to `1 - (-x)^N`. -/
theorem one_add_mul_geomSeriesAlt {R : Type*} [CommRing R] (x : R) (N : ℕ) :
    (1 + x) * geomSeriesAlt x N = 1 - (-x) ^ N := by
  have h1 : 1 + x = 1 - (-x) := by ring
  rw [h1, geomSeriesAlt]
  exact mul_neg_geom_sum (-x) N
/-- Explicit unipotent unit `1 + x ∈ Rˣ` associated to a nilpotent element `x` with `x^N = 0`. -/
def nilpotentUnit {R : Type*} [CommRing R] (x : R) (N : ℕ) (hx : x ^ N = 0) : Rˣ where
  val := 1 + x
  inv := geomSeriesAlt x N
  val_inv := by
    have hneg : (-x) ^ N = 0 := by rw [neg_pow, hx, mul_zero]
    rw [one_add_mul_geomSeriesAlt, hneg, sub_zero]
  inv_val := by
    have hneg : (-x) ^ N = 0 := by rw [neg_pow, hx, mul_zero]
    rw [mul_comm, one_add_mul_geomSeriesAlt, hneg, sub_zero]
/-- Underlying ring value of `nilpotentUnit x N hx` equals `1 + x`. -/
@[scoped simp] theorem val_nilpotentUnit {R : Type*} [CommRing R] (x : R) (N : ℕ) (hx : x ^ N = 0) :
    (nilpotentUnit x N hx).val = 1 + x := rfl
/-- Underlying ring value of `(nilpotentUnit x N hx)⁻¹` equals `geomSeriesAlt x N`. -/
@[scoped simp]
theorem val_inv_nilpotentUnit {R : Type*} [CommRing R] (x : R) (N : ℕ) (hx : x ^ N = 0) :
    (nilpotentUnit x N hx)⁻¹.val = geomSeriesAlt x N := rfl
/-- Orthogonal square-zero increments multiply additively under `nilpotentUnit`. -/
theorem nilpotentUnit_mul_orthog {R : Type*} [CommRing R] {x y : R}
    (hx : x ^ 2 = 0) (hy : y ^ 2 = 0) (hxy : x * y = 0) (hsum : (x + y) ^ 2 = 0) :
    nilpotentUnit x 2 hx * nilpotentUnit y 2 hy = nilpotentUnit (x + y) 2 hsum := by
  apply Units.ext
  change (1 + x) * (1 + y) = 1 + (x + y)
  calc
    (1 + x) * (1 + y) = 1 + (x + y) + x * y := by ring
    _ = 1 + (x + y) := by rw [hxy, add_zero]
/-- Unipotent unit `1 + m ∈ Rˣ` attached to `m` in the maximal ideal of a local ring `R`. -/
noncomputable def localUnit {R : Type*} [CommRing R] [IsLocalRing R]
    (m : IsLocalRing.maximalIdeal R) : Rˣ :=
  (show IsUnit (1 + m.val) by
    by_contra hnu
    have hmem : 1 + m.val ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalRing.mem_maximalIdeal (1 + m.val)).mpr hnu
    have hone : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      have hsub := (IsLocalRing.maximalIdeal R).sub_mem hmem m.property
      rwa [add_sub_cancel_right] at hsub
    exact (IsLocalRing.mem_maximalIdeal (1 : R)).mp hone isUnit_one).unit
/-- Underlying ring value of `localUnit m` equals `1 + m`. -/
@[scoped simp] theorem val_localUnit {R : Type*} [CommRing R] [IsLocalRing R]
    (m : IsLocalRing.maximalIdeal R) : (localUnit m).val = 1 + m.val :=
  IsUnit.unit_spec _
/-- Predicate expressing that `u ∈ Rˣ` reduces to `1` modulo an ideal `I`. -/
def IsUnipotentMod {R : Type*} [CommRing R] (I : Ideal R) (u : Rˣ) : Prop :=
  Ideal.Quotient.mk I u.val = 1
/-- A unit `u ∈ Rˣ` is unipotent modulo `I` if and only if `u.val - 1 ∈ I`. -/
theorem isUnipotentMod_iff_sub_mem {R : Type*} [CommRing R] {I : Ideal R} {u : Rˣ} :
    IsUnipotentMod I u ↔ u.val - 1 ∈ I := by
  rw [IsUnipotentMod, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
/-- The identity unit `1 ∈ Rˣ` is unipotent modulo every ideal `I`. -/
theorem isUnipotentMod_one {R : Type*} [CommRing R] (I : Ideal R) : IsUnipotentMod I 1 := by
  rw [isUnipotentMod_iff_sub_mem, Units.val_one, sub_self]
  exact I.zero_mem
/-- Every `nilpotentUnit x N hx` with `x ∈ I` satisfies `IsUnipotentMod I`. -/
theorem isUnipotentMod_nilpotentUnit {R : Type*} [CommRing R] {I : Ideal R} {x : R}
    (hxI : x ∈ I) (N : ℕ) (hx : x ^ N = 0) : IsUnipotentMod I (nilpotentUnit x N hx) := by
  rw [isUnipotentMod_iff_sub_mem, val_nilpotentUnit, add_sub_cancel_left]
  exact hxI
/-- In any local commutative ring `R`, `localUnit m` is unipotent modulo `maximalIdeal R`. -/
theorem isUnipotentMod_localUnit {R : Type*} [CommRing R] [IsLocalRing R]
    (m : IsLocalRing.maximalIdeal R) :
    IsUnipotentMod (IsLocalRing.maximalIdeal R) (localUnit m) := by
  rw [isUnipotentMod_iff_sub_mem, val_localUnit, add_sub_cancel_left]
  exact m.property
/-- The unipotent multiplicative subgroup `1 + I ≤ Rˣ` of units congruent to `1` modulo `I`. -/
def unipotentSubgroup {R : Type*} [CommRing R] (I : Ideal R) : Subgroup Rˣ :=
  ⟨⟨⟨{ u : Rˣ | IsUnipotentMod I u }, fun {u v} hu hv => by
      change Ideal.Quotient.mk I (u * v).val = 1
      rw [Units.val_mul, map_mul]
      change Ideal.Quotient.mk I u.val = 1 at hu
      change Ideal.Quotient.mk I v.val = 1 at hv
      rw [hu, hv, mul_one]⟩,
    isUnipotentMod_one I⟩,
   fun {u} hu => by
      change Ideal.Quotient.mk I u⁻¹.val = 1
      change Ideal.Quotient.mk I u.val = 1 at hu
      have hprod : Ideal.Quotient.mk I u.val * Ideal.Quotient.mk I u⁻¹.val = 1 := by
        rw [← map_mul, u.mul_inv, map_one]
      rwa [hu, one_mul] at hprod⟩
/-- Membership in `unipotentSubgroup I` coincides with `IsUnipotentMod I`. -/
@[scoped simp] theorem mem_unipotentSubgroup {R : Type*} [CommRing R] {I : Ideal R} {u : Rˣ} :
    u ∈ unipotentSubgroup I ↔ IsUnipotentMod I u := Iff.rfl
/-- Covariant group homomorphism `(1 + I) →* (1 + J)` along `φ : R →+* S` with `I.map φ ≤ J`. -/
def unipotentMap {R S : Type*} [CommRing R] [CommRing S] {I : Ideal R} {J : Ideal S}
    (φ : R →+* S) (hφ : Ideal.map φ I ≤ J) : unipotentSubgroup I →* unipotentSubgroup J where
  toFun u :=
    ⟨Units.map (φ : R →* S) u.val, by
      rw [mem_unipotentSubgroup, isUnipotentMod_iff_sub_mem]
      have hu := isUnipotentMod_iff_sub_mem.mp u.property
      have hmap : φ (u.val.val - 1) ∈ J := hφ (Ideal.mem_map_of_mem φ hu)
      rwa [map_sub, map_one] at hmap⟩
  map_one' := by
    ext
    simp
  map_mul' u v := by
    ext
    simp
/-- Underlying ring value of `unipotentMap φ hφ u` equals `φ u`. -/
@[scoped simp]
theorem coe_unipotentMap {R S : Type*} [CommRing R] [CommRing S] {I : Ideal R} {J : Ideal S}
    (φ : R →+* S) (hφ : Ideal.map φ I ≤ J) (u : unipotentSubgroup I) :
    (unipotentMap φ hφ u).val.val = φ u.val.val := rfl
/-- Identity and composition functoriality of `unipotentMap`. -/
theorem unipotentMap_id_and_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {I : Ideal R} {J : Ideal S} {K : Ideal T} (φ : R →+* S) (ψ : S →+* T)
    (hφ : Ideal.map φ I ≤ J) (hψ : Ideal.map ψ J ≤ K) (hψφ : Ideal.map (ψ.comp φ) I ≤ K) :
    unipotentMap (RingHom.id R) (le_of_eq (Ideal.map_id I)) = MonoidHom.id (unipotentSubgroup I) ∧
      unipotentMap (ψ.comp φ) hψφ = (unipotentMap ψ hψ).comp (unipotentMap φ hφ) := by
  refine ⟨?_, ?_⟩
  · ext u
    rfl
  · ext u
    rfl
/-- Augmentation ideal of formal power series `MvPowerSeries (Fin g) R` with zero constant term. -/
noncomputable def powerSeriesIdeal (g : ℕ) (R : Type*) [CommRing R] :
    Ideal (MvPowerSeries (Fin g) R) :=
  RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin g) (R := R))
/-- A power-series unit lies in `1 + powerSeriesIdeal g R` iff its constant coefficient is `1`. -/
theorem isUnipotentMod_powerSeriesIdeal_iff {g : ℕ} {R : Type*} [CommRing R]
    (u : (MvPowerSeries (Fin g) R)ˣ) :
    IsUnipotentMod (powerSeriesIdeal g R) u ↔
      MvPowerSeries.constantCoeff (σ := Fin g) (R := R) u.val = 1 := by
  rw [isUnipotentMod_iff_sub_mem, powerSeriesIdeal, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]

/-! ### 2. Square-Zero Ideals (`I ^ 2 = ⊥`) and First-Order Tangent Isomorphism -/
private theorem mul_eq_zero_of_sq_eq_bot {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I ^ 2 = ⊥) {a b : R} (ha : a ∈ I) (hb : b ∈ I) : a * b = 0 := by
  have hab : a * b ∈ I ^ 2 := by
    rw [sq]
    exact Ideal.mul_mem_mul ha hb
  rwa [hI] at hab
private theorem prod_one_add_of_sq_eq_bot {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I ^ 2 = ⊥) {ι : Type*} (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, f i ∈ I) : (∏ i ∈ s, (1 + f i)) = 1 + ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat]
    have ht : ∀ i ∈ t, f i ∈ I := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [ih ht]
    have hmul := mul_eq_zero_of_sq_eq_bot hI (hf a (Finset.mem_insert_self a t)) (I.sum_mem ht)
    calc
      (1 + f a) * (1 + ∑ i ∈ t, f i) = 1 + (f a + ∑ i ∈ t, f i) + f a * (∑ i ∈ t, f i) := by ring
      _ = 1 + (f a + ∑ i ∈ t, f i) := by rw [hmul, add_zero]
/-- Truncated logarithm `u ↦ u - 1` on `unipotentSubgroup I` landing in `I`. -/
def squareZeroLog {R : Type*} [CommRing R] {I : Ideal R} (_ : I ^ 2 = ⊥)
    (u : unipotentSubgroup I) : I :=
  ⟨u.val.val - 1, isUnipotentMod_iff_sub_mem.mp u.property⟩
/-- Underlying ring value of `squareZeroLog hI u` equals `u - 1`. -/
@[scoped simp] theorem coe_squareZeroLog {R : Type*} [CommRing R] {I : Ideal R} (hI : I ^ 2 = ⊥)
    (u : unipotentSubgroup I) : (squareZeroLog hI u).val = u.val.val - 1 := rfl
/-- Canonical multiplicative isomorphism `a ↦ 1 + a` from `Multiplicative I` onto `1 + I ≤ Rˣ`
whenever `I ^ 2 = ⊥`. -/
def squareZeroExp {R : Type*} [CommRing R] {I : Ideal R} (hI : I ^ 2 = ⊥) :
    Multiplicative I ≃* unipotentSubgroup I where
  toFun a :=
    ⟨nilpotentUnit (Multiplicative.toAdd a).val 2
      (by
        have hmem : (Multiplicative.toAdd a).val * (Multiplicative.toAdd a).val ∈ I ^ 2 := by
          rw [sq]
          exact Ideal.mul_mem_mul (Multiplicative.toAdd a).property
            (Multiplicative.toAdd a).property
        rw [hI] at hmem
        rw [sq]
        exact hmem),
      isUnipotentMod_nilpotentUnit (Multiplicative.toAdd a).property 2 _⟩
  invFun u := Multiplicative.ofAdd (squareZeroLog hI u)
  left_inv a := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change (1 + (Multiplicative.toAdd a).val) - 1 = (Multiplicative.toAdd a).val
    ring
  right_inv u := by
    apply Subtype.ext
    apply Units.ext
    change 1 + (u.val.val - 1) = u.val.val
    ring
  map_mul' a b := by
    apply Subtype.ext
    apply Units.ext
    change 1 + ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) =
      (1 + (Multiplicative.toAdd a).val) * (1 + (Multiplicative.toAdd b).val)
    have hmul := mul_eq_zero_of_sq_eq_bot hI (Multiplicative.toAdd a).property
      (Multiplicative.toAdd b).property
    calc
      1 + ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val)
          = 1 + ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) +
              (Multiplicative.toAdd a).val * (Multiplicative.toAdd b).val := by rw [hmul, add_zero]
      _ = (1 + (Multiplicative.toAdd a).val) * (1 + (Multiplicative.toAdd b).val) := by ring
/-- Underlying ring value of `squareZeroExp hI (ofAdd a)` equals `1 + a`. -/
@[scoped simp]
theorem coe_squareZeroExp {R : Type*} [CommRing R] {I : Ideal R} (hI : I ^ 2 = ⊥) (a : I) :
    (squareZeroExp hI (Multiplicative.ofAdd a)).val.val = 1 + a.val := rfl
/-- Logarithm converts unipotent multiplication into ideal addition when `I ^ 2 = ⊥`. -/
theorem squareZeroLog_mul {R : Type*} [CommRing R] {I : Ideal R} (hI : I ^ 2 = ⊥)
    (u v : unipotentSubgroup I) :
    squareZeroLog hI (u * v) = squareZeroLog hI u + squareZeroLog hI v :=
  congrArg Multiplicative.toAdd (map_mul (squareZeroExp hI).symm u v)
/-- Integer powers `(1 + a)^n` in `unipotentSubgroup I` equal `1 + n * a` when `I ^ 2 = ⊥`. -/
theorem squareZeroExp_zpow {R : Type*} [CommRing R] {I : Ideal R} (hI : I ^ 2 = ⊥)
    (a : I) (n : ℤ) :
    ((squareZeroExp hI (Multiplicative.ofAdd a) ^ n).val).val = 1 + (n : R) * a.val := by
  rw [← map_zpow (squareZeroExp hI) (Multiplicative.ofAdd a) n, ← ofAdd_zsmul, coe_squareZeroExp]
  have hsmul : (n • a).val = (n : R) * a.val := by
    change I.subtype (n • a) = (n : R) * a.val
    rw [map_zsmul, zsmul_eq_mul]
    rfl
  rw [hsmul]
/-- Image ideal `I / I^2` inside the first-order infinitesimal thickening `R ⧸ I^2`. -/
def tangentIdeal {R : Type*} [CommRing R] (I : Ideal R) : Ideal (R ⧸ I ^ 2) :=
  Ideal.map (Ideal.Quotient.mk (I ^ 2)) I
/-- The cotangent ideal `tangentIdeal I` inside `R ⧸ I^2` has square `⊥`. -/
theorem tangentIdeal_sq_eq_bot {R : Type*} [CommRing R] (I : Ideal R) :
    tangentIdeal I ^ 2 = ⊥ := by
  rw [tangentIdeal, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
/-- Canonical first-order exponential isomorphism `I / I^2 ≃* 1 + (I / I^2)` in `(R ⧸ I^2)ˣ`. -/
def firstOrderExp {R : Type*} [CommRing R] (I : Ideal R) :
    Multiplicative (tangentIdeal I) ≃* unipotentSubgroup (tangentIdeal I) :=
  squareZeroExp (tangentIdeal_sq_eq_bot I)
/-- Underlying value in `R ⧸ I^2` of `firstOrderExp I (ofAdd a)` equals `1 + a`. -/
theorem coe_firstOrderExp {R : Type*} [CommRing R] (I : Ideal R) (a : tangentIdeal I) :
    (firstOrderExp I (Multiplicative.ofAdd a)).val.val = 1 + a.val := rfl

/-! ### 3. Drinfeld Liftings, Serre-Tate Pairings, and the Katz Equivalence -/
/-- Standard basis element `e_i` of the rank-`g` physical Tate lattice `Fin g → ℤ`. -/
def tateBasis (g : ℕ) (i : Fin g) : Fin g → ℤ := Pi.single i 1
/-- Coordinate evaluation of `tateBasis g i` at `j`. -/
@[scoped simp] theorem tateBasis_apply (g : ℕ) (i j : Fin g) :
    tateBasis g i j = if j = i then 1 else 0 := by simp [tateBasis, Pi.single_apply]
/-- Unique basis expansion of any Tate lattice vector `x : Fin g → ℤ`. -/
theorem sum_zsmul_tateBasis {g : ℕ} (x : Fin g → ℤ) :
    (∑ i : Fin g, x i • tateBasis g i) = x := by
  ext j
  simp [tateBasis, Pi.single_apply]
/-- Higher-rank nondegeneracy of the Tate lattice for `2 ≤ g`. -/
theorem tateBasis_ne_and_rank_bounds {g : ℕ} (hg : 2 ≤ g) {i j : Fin g} (hij : i ≠ j) :
    tateBasis g i ≠ tateBasis g j ∧ 4 ≤ g * g ∧ 4 ≤ 2 * g := by
  refine ⟨?_, Nat.mul_le_mul hg hg, Nat.mul_le_mul_left 2 hg⟩
  intro heq
  have hval : tateBasis g i i = tateBasis g j i := congrFun heq i
  simp [hij] at hval
/-- Drinfeld infinitesimal deformation lifting of rank `g` over `R`, modeled as a lattice-to-torus
homomorphism `(Fin g → ℤ) →+ (Fin g → Additive Rˣ)`. -/
structure DrinfeldLift (g : ℕ) (R : Type*) [CommRing R] where
  /-- Lattice-to-torus extension homomorphism `(Fin g → ℤ) →+ (Fin g → Additive Rˣ)`. -/
  torusHom : (Fin g → ℤ) →+ (Fin g → Additive Rˣ)
/-- Extensionality for `DrinfeldLift` via `torusHom`. -/
@[scoped ext] theorem drinfeldLift_ext {g : ℕ} {R : Type*} [CommRing R] {D₁ D₂ : DrinfeldLift g R}
    (h : D₁.torusHom = D₂.torusHom) : D₁ = D₂ := by
  cases D₁ with | mk f₁ => cases D₂ with | mk f₂ => exact congrArg DrinfeldLift.mk h
/-- Multiplicative torus coordinate evaluation `D(y)_i ∈ Rˣ` of a Drinfeld lifting `D`. -/
def liftEval {g : ℕ} {R : Type*} [CommRing R] (D : DrinfeldLift g R)
    (y : Fin g → ℤ) (i : Fin g) : Rˣ :=
  Additive.toMul (D.torusHom y i)
/-- Pointwise evaluation extensionality for `DrinfeldLift`. -/
theorem drinfeldLift_ext_eval {g : ℕ} {R : Type*} [CommRing R] {D₁ D₂ : DrinfeldLift g R}
    (h : ∀ y i, liftEval D₁ y i = liftEval D₂ y i) : D₁ = D₂ := by
  apply drinfeldLift_ext
  apply AddMonoidHom.ext
  intro y
  funext i
  exact Additive.toMul.injective (h y i)
/-- Additive group structure on `DrinfeldLift g R` representing Baer sum of deformations. -/
scoped instance instAddCommGroupDrinfeldLift (g : ℕ) (R : Type*) [CommRing R] :
    AddCommGroup (DrinfeldLift g R) where
  zero := ⟨0⟩
  add D₁ D₂ := ⟨D₁.torusHom + D₂.torusHom⟩
  neg D := ⟨-D.torusHom⟩
  sub D₁ D₂ := ⟨D₁.torusHom - D₂.torusHom⟩
  nsmul n D := ⟨n • D.torusHom⟩
  zsmul n D := ⟨n • D.torusHom⟩
  add_assoc D₁ D₂ D₃ := drinfeldLift_ext (add_assoc D₁.torusHom D₂.torusHom D₃.torusHom)
  zero_add D := drinfeldLift_ext (zero_add D.torusHom)
  add_zero D := drinfeldLift_ext (add_zero D.torusHom)
  neg_add_cancel D := drinfeldLift_ext (neg_add_cancel D.torusHom)
  add_comm D₁ D₂ := drinfeldLift_ext (add_comm D₁.torusHom D₂.torusHom)
  sub_eq_add_neg D₁ D₂ := drinfeldLift_ext (sub_eq_add_neg D₁.torusHom D₂.torusHom)
  nsmul_zero D := drinfeldLift_ext (zero_nsmul D.torusHom)
  nsmul_succ n D := drinfeldLift_ext (succ_nsmul D.torusHom n)
  zsmul_zero' D := drinfeldLift_ext (zero_zsmul D.torusHom)
  zsmul_succ' n D := drinfeldLift_ext (SubNegMonoid.zsmul_succ' n D.torusHom)
  zsmul_neg' n D := drinfeldLift_ext (SubNegMonoid.zsmul_neg' n D.torusHom)
/-- Zero Drinfeld deformation evaluates identically to `1 ∈ Rˣ`. -/
@[scoped simp] theorem liftEval_zero {g : ℕ} {R : Type*} [CommRing R] (y : Fin g → ℤ) (i : Fin g) :
    liftEval (0 : DrinfeldLift g R) y i = 1 := rfl
/-- Baer addition of Drinfeld liftings multiplies their torus evaluations in `Rˣ`. -/
@[scoped simp] theorem liftEval_add {g : ℕ} {R : Type*} [CommRing R] (D₁ D₂ : DrinfeldLift g R)
    (y : Fin g → ℤ) (i : Fin g) :
    liftEval (D₁ + D₂) y i = liftEval D₁ y i * liftEval D₂ y i := rfl
/-- Baer negation of a Drinfeld lifting inverts its torus evaluations in `Rˣ`. -/
@[scoped simp] theorem liftEval_neg {g : ℕ} {R : Type*} [CommRing R] (D : DrinfeldLift g R)
    (y : Fin g → ℤ) (i : Fin g) : liftEval (-D) y i = (liftEval D y i)⁻¹ := rfl
/-- Multiplicativity of `liftEval D` in the lattice argument `y`. -/
theorem liftEval_map_add {g : ℕ} {R : Type*} [CommRing R] (D : DrinfeldLift g R)
    (y₁ y₂ : Fin g → ℤ) (i : Fin g) :
    liftEval D (y₁ + y₂) i = liftEval D y₁ i * liftEval D y₂ i := by
  rw [liftEval, D.torusHom.map_add, Pi.add_apply, toMul_add]
  rfl
/-- Integer-scalar compatibility `liftEval D (n • y) i = (liftEval D y i)^n`. -/
theorem liftEval_map_zsmul {g : ℕ} {R : Type*} [CommRing R] (D : DrinfeldLift g R)
    (n : ℤ) (y : Fin g → ℤ) (i : Fin g) :
    liftEval D (n • y) i = (liftEval D y i) ^ n := by
  rw [liftEval, map_zsmul D.torusHom n y, Pi.smul_apply, toMul_zsmul]
  rfl
/-- Predicate characterizing the Serre-Tate canonical lift (trivial Baer extension class). -/
def IsCanonicalLift {g : ℕ} {R : Type*} [CommRing R] (D : DrinfeldLift g R) : Prop := D = 0
/-- Adding a Drinfeld deformation to its Baer inverse produces the canonical lift. -/
theorem isCanonicalLift_add_neg {g : ℕ} {R : Type*} [CommRing R] (D : DrinfeldLift g R) :
    IsCanonicalLift (D + -D) := by rw [IsCanonicalLift, add_neg_cancel]
/-- Canonical `ℤ`-bilinear multiplicative Serre-Tate pairing `(Fin g → ℤ) × (Fin g → ℤ) → Rˣ`
bundled via `(Fin g → ℤ) →+ (Fin g → ℤ) →+ Additive Rˣ`. -/
structure SerreTatePair (g : ℕ) (R : Type*) [CommRing R] where
  /-- Underlying `ℤ`-bilinear homomorphism into `Additive Rˣ`. -/
  bilinHom : (Fin g → ℤ) →+ (Fin g → ℤ) →+ Additive Rˣ
/-- Extensionality for `SerreTatePair` via `bilinHom`. -/
@[scoped ext] theorem serreTatePair_ext {g : ℕ} {R : Type*} [CommRing R] {q₁ q₂ : SerreTatePair g R}
    (h : q₁.bilinHom = q₂.bilinHom) : q₁ = q₂ := by
  cases q₁ with | mk f₁ => cases q₂ with | mk f₂ => exact congrArg SerreTatePair.mk h
/-- Multiplicative evaluation `q(x, y) ∈ Rˣ` of a Serre-Tate pairing on Tate lattice vectors. -/
def pairEval {g : ℕ} {R : Type*} [CommRing R] (q : SerreTatePair g R)
    (x y : Fin g → ℤ) : Rˣ := Additive.toMul (q.bilinHom x y)
/-- Pointwise evaluation extensionality for `SerreTatePair`. -/
theorem serreTatePair_ext_eval {g : ℕ} {R : Type*} [CommRing R] {q₁ q₂ : SerreTatePair g R}
    (h : ∀ x y, pairEval q₁ x y = pairEval q₂ x y) : q₁ = q₂ := by
  apply serreTatePair_ext
  apply AddMonoidHom.ext
  intro x
  apply AddMonoidHom.ext
  intro y
  exact Additive.toMul.injective (h x y)
/-- Constructor building a `SerreTatePair g R` from a bi-multiplicative map into `Rˣ`. -/
def ofBimul {g : ℕ} {R : Type*} [CommRing R]
    (f : (Fin g → ℤ) → (Fin g → ℤ) → Rˣ)
    (hL : ∀ x₁ x₂ y, f (x₁ + x₂) y = f x₁ y * f x₂ y)
    (hR : ∀ x y₁ y₂, f x (y₁ + y₂) = f x y₁ * f x y₂) : SerreTatePair g R where
  bilinHom :=
    AddMonoidHom.mk'
      (fun x => AddMonoidHom.mk' (fun y => Additive.ofMul (f x y))
        (fun y₁ y₂ => by rw [hR, ofMul_mul]))
      (fun x₁ x₂ => by
        apply AddMonoidHom.ext
        intro y
        change Additive.ofMul (f (x₁ + x₂) y) = Additive.ofMul (f x₁ y) + Additive.ofMul (f x₂ y)
        rw [hL, ofMul_mul])
/-- Evaluating `ofBimul f hL hR` recovers `f x y`. -/
@[scoped simp] theorem pairEval_ofBimul {g : ℕ} {R : Type*} [CommRing R]
    (f : (Fin g → ℤ) → (Fin g → ℤ) → Rˣ)
    (hL : ∀ x₁ x₂ y, f (x₁ + x₂) y = f x₁ y * f x₂ y)
    (hR : ∀ x y₁ y₂, f x (y₁ + y₂) = f x y₁ * f x y₂)
    (x y : Fin g → ℤ) : pairEval (ofBimul f hL hR) x y = f x y := rfl
/-- Commutative multiplicative group structure on `SerreTatePair g R` via pointwise unit product. -/
scoped instance instCommGroupSerreTatePair (g : ℕ) (R : Type*) [CommRing R] :
    CommGroup (SerreTatePair g R) where
  one := ⟨0⟩
  mul q₁ q₂ := ⟨q₁.bilinHom + q₂.bilinHom⟩
  inv q := ⟨-q.bilinHom⟩
  div q₁ q₂ := ⟨q₁.bilinHom - q₂.bilinHom⟩
  npow n q := ⟨n • q.bilinHom⟩
  zpow n q := ⟨n • q.bilinHom⟩
  mul_assoc q₁ q₂ q₃ := serreTatePair_ext (add_assoc q₁.bilinHom q₂.bilinHom q₃.bilinHom)
  one_mul q := serreTatePair_ext (zero_add q.bilinHom)
  mul_one q := serreTatePair_ext (add_zero q.bilinHom)
  inv_mul_cancel q := serreTatePair_ext (neg_add_cancel q.bilinHom)
  mul_comm q₁ q₂ := serreTatePair_ext (add_comm q₁.bilinHom q₂.bilinHom)
  div_eq_mul_inv q₁ q₂ := serreTatePair_ext (sub_eq_add_neg q₁.bilinHom q₂.bilinHom)
  npow_zero q := serreTatePair_ext (zero_nsmul q.bilinHom)
  npow_succ n q := serreTatePair_ext (succ_nsmul q.bilinHom n)
  zpow_zero' q := serreTatePair_ext (zero_zsmul q.bilinHom)
  zpow_succ' n q := serreTatePair_ext (SubNegMonoid.zsmul_succ' n q.bilinHom)
  zpow_neg' n q := serreTatePair_ext (SubNegMonoid.zsmul_neg' n q.bilinHom)
/-- Pointwise evaluation of the identity Serre-Tate pairing `1`. -/
@[scoped simp] theorem pairEval_one {g : ℕ} {R : Type*} [CommRing R] (x y : Fin g → ℤ) :
    pairEval (1 : SerreTatePair g R) x y = 1 := rfl
/-- Pointwise evaluation of a product of Serre-Tate pairings multiplies values in `Rˣ`. -/
@[scoped simp] theorem pairEval_mul {g : ℕ} {R : Type*} [CommRing R] (q₁ q₂ : SerreTatePair g R)
    (x y : Fin g → ℤ) : pairEval (q₁ * q₂) x y = pairEval q₁ x y * pairEval q₂ x y := rfl
/-- Pointwise evaluation of the inverse Serre-Tate pairing inverts values in `Rˣ`. -/
@[scoped simp] theorem pairEval_inv {g : ℕ} {R : Type*} [CommRing R] (q : SerreTatePair g R)
    (x y : Fin g → ℤ) : pairEval q⁻¹ x y = (pairEval q x y)⁻¹ := rfl
/-- Bi-multiplicativity of `pairEval` in the left Tate lattice argument. -/
theorem pairEval_add_left {g : ℕ} {R : Type*} [CommRing R] (q : SerreTatePair g R)
    (x₁ x₂ y : Fin g → ℤ) : pairEval q (x₁ + x₂) y = pairEval q x₁ y * pairEval q x₂ y := by
  rw [pairEval, q.bilinHom.map_add, AddMonoidHom.add_apply, toMul_add]
  rfl
/-- Bi-multiplicativity of `pairEval` in the right dual Tate lattice argument. -/
theorem pairEval_add_right {g : ℕ} {R : Type*} [CommRing R] (q : SerreTatePair g R)
    (x y₁ y₂ : Fin g → ℤ) : pairEval q x (y₁ + y₂) = pairEval q x y₁ * pairEval q x y₂ := by
  rw [pairEval, (q.bilinHom x).map_add, toMul_add]
  rfl
/-- Left `ℤ`-linearity of `pairEval` into multiplicative `zpow` in `Rˣ`. -/
theorem pairEval_zsmul_left {g : ℕ} {R : Type*} [CommRing R] (q : SerreTatePair g R)
    (n : ℤ) (x y : Fin g → ℤ) : pairEval q (n • x) y = (pairEval q x y) ^ n := by
  rw [pairEval, map_zsmul q.bilinHom n x]
  change Additive.toMul (n • q.bilinHom x y) = (pairEval q x y) ^ n
  rw [toMul_zsmul]
  rfl
/-- Right `ℤ`-linearity of `pairEval` into multiplicative `zpow` in `Rˣ`. -/
theorem pairEval_zsmul_right {g : ℕ} {R : Type*} [CommRing R] (q : SerreTatePair g R)
    (n : ℤ) (x y : Fin g → ℤ) : pairEval q x (n • y) = (pairEval q x y) ^ n := by
  rw [pairEval, map_zsmul (q.bilinHom x) n y, toMul_zsmul]
  rfl
/-- Katz's construction associating to a Drinfeld lifting `D` its canonical `ℤ`-bilinear
Serre-Tate pairing `q_D(x, y) = ∏_i D(y)_i^{x_i}`. -/
def liftToPair {g : ℕ} {R : Type*} [CommRing R] (D : DrinfeldLift g R) : SerreTatePair g R :=
  ofBimul (fun x y => ∏ i : Fin g, (liftEval D y i) ^ (x i))
    (fun x₁ x₂ y => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => zpow_add (liftEval D y i) (x₁ i) (x₂ i))
    (fun x y₁ y₂ => by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [liftEval_map_add, mul_zpow])
/-- Inverse Drinfeld reconstruction recovering `DrinfeldLift g R` from `SerreTatePair g R`. -/
def pairToLift {g : ℕ} {R : Type*} [CommRing R] (q : SerreTatePair g R) : DrinfeldLift g R where
  torusHom :=
    AddMonoidHom.mk' (fun y i => Additive.ofMul (pairEval q (tateBasis g i) y))
      (fun y₁ y₂ => by
        funext i
        change Additive.ofMul (pairEval q (tateBasis g i) (y₁ + y₂)) =
          Additive.ofMul (pairEval q (tateBasis g i) y₁) +
            Additive.ofMul (pairEval q (tateBasis g i) y₂)
        rw [pairEval_add_right, ofMul_mul])
/-- Evaluating `liftToPair D` on `(tateBasis g i, y)` recovers `liftEval D y i`. -/
@[scoped simp] theorem pairEval_liftToPair_basis {g : ℕ} {R : Type*} [CommRing R]
    (D : DrinfeldLift g R) (i : Fin g) (y : Fin g → ℤ) :
    pairEval (liftToPair D) (tateBasis g i) y = liftEval D y i := by
  change (∏ j : Fin g, (liftEval D y j) ^ (tateBasis g i j)) = liftEval D y i
  rw [Finset.prod_eq_single i (fun j _ hji => by simp [hji])
    (fun hi => absurd (Finset.mem_univ i) hi)]
  simp
/-- Left round-trip identity `pairToLift (liftToPair D) = D`. -/
@[scoped simp] theorem pairToLift_liftToPair {g : ℕ} {R : Type*} [CommRing R]
    (D : DrinfeldLift g R) : pairToLift (liftToPair D) = D :=
  drinfeldLift_ext_eval fun y i => pairEval_liftToPair_basis D i y
private theorem pairEval_sum_left {g : ℕ} {R : Type*} [CommRing R] (q : SerreTatePair g R)
    {ι : Type*} (s : Finset ι) (f : ι → Fin g → ℤ) (y : Fin g → ℤ) :
    pairEval q (∑ i ∈ s, f i) y = ∏ i ∈ s, pairEval q (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairEval]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, pairEval_add_left, Finset.prod_insert hat, ih]
/-- Right round-trip identity `liftToPair (pairToLift q) = q`. -/
@[scoped simp]
theorem liftToPair_pairToLift {g : ℕ} {R : Type*} [CommRing R] (q : SerreTatePair g R) :
    liftToPair (pairToLift q) = q := by
  apply serreTatePair_ext_eval
  intro x y
  conv_rhs => rw [← sum_zsmul_tateBasis x]
  rw [pairEval_sum_left]
  change (∏ i : Fin g, (pairEval q (tateBasis g i) y) ^ (x i)) =
    ∏ i : Fin g, pairEval q (x i • tateBasis g i) y
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pairEval_zsmul_left]
/-- Baer sum of Drinfeld deformations corresponds to pointwise multiplication of Serre-Tate
pairings (Katz LNM 868, Theorem 2.1(2)). -/
theorem pairEval_liftToPair_add {g : ℕ} {R : Type*} [CommRing R]
    (D₁ D₂ : DrinfeldLift g R) (x y : Fin g → ℤ) :
    pairEval (liftToPair (D₁ + D₂)) x y =
      pairEval (liftToPair D₁) x y * pairEval (liftToPair D₂) x y := by
  change (∏ i : Fin g, (liftEval (D₁ + D₂) y i) ^ (x i)) =
    (∏ i : Fin g, (liftEval D₁ y i) ^ (x i)) * (∏ i : Fin g, (liftEval D₂ y i) ^ (x i))
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [liftEval_add, mul_zpow]
/-- Baer negation of a Drinfeld deformation inverts its Serre-Tate pairing in `Rˣ`. -/
theorem pairEval_liftToPair_neg {g : ℕ} {R : Type*} [CommRing R]
    (D : DrinfeldLift g R) (x y : Fin g → ℤ) :
    pairEval (liftToPair (-D)) x y = (pairEval (liftToPair D) x y)⁻¹ := by
  have hsum := pairEval_liftToPair_add D (-D) x y
  have hzero : pairEval (liftToPair (0 : DrinfeldLift g R)) x y = 1 := by
    change (∏ i : Fin g, (liftEval (0 : DrinfeldLift g R) y i) ^ (x i)) = 1
    simp
  rw [add_neg_cancel, hzero] at hsum
  exact eq_inv_of_mul_eq_one_right hsum.symm
/-- Katz's canonical multiplicative group isomorphism between the Baer-sum group
`Multiplicative (DrinfeldLift g R)` and `SerreTatePair g R` (Katz 1981, Theorem 2.1). -/
def katzEquiv (g : ℕ) (R : Type*) [CommRing R] :
    Multiplicative (DrinfeldLift g R) ≃* SerreTatePair g R where
  toFun D := liftToPair (Multiplicative.toAdd D)
  invFun q := Multiplicative.ofAdd (pairToLift q)
  left_inv D := by simp
  right_inv q := by simp
  map_mul' D₁ D₂ :=
    serreTatePair_ext_eval fun x y =>
      pairEval_liftToPair_add (Multiplicative.toAdd D₁) (Multiplicative.toAdd D₂) x y
/-- Evaluating `katzEquiv g R` on `ofAdd D` produces `liftToPair D`. -/
@[scoped simp] theorem katzEquiv_apply {g : ℕ} {R : Type*} [CommRing R] (D : DrinfeldLift g R) :
    katzEquiv g R (Multiplicative.ofAdd D) = liftToPair D := rfl
/-- Serre-Tate canonical lift characterization: `IsCanonicalLift D` holds iff `q_D(x, y) = 1`
identically for all `x, y`. -/
theorem isCanonicalLift_iff_pairEval_eq_one {g : ℕ} {R : Type*} [CommRing R]
    (D : DrinfeldLift g R) :
    IsCanonicalLift D ↔ ∀ x y : Fin g → ℤ, pairEval (liftToPair D) x y = 1 := by
  rw [IsCanonicalLift]
  constructor
  · intro hD x y
    rw [hD]
    change (∏ i : Fin g, (liftEval (0 : DrinfeldLift g R) y i) ^ (x i)) = 1
    simp
  · intro h1
    apply drinfeldLift_ext_eval
    intro y i
    rw [← pairEval_liftToPair_basis D i y, h1 (tateBasis g i) y, liftEval_zero]

/-! ### 4. Serre-Tate Coordinate Matrices and Square-Zero Unipotent Charts -/
/-- The `g × g` matrix of Serre-Tate unit parameters `Q_{i, j} = q(e_i, e_j) ∈ Rˣ`. -/
def pairMatrix {g : ℕ} {R : Type*} [CommRing R] (q : SerreTatePair g R) :
    Matrix (Fin g) (Fin g) Rˣ :=
  Matrix.of fun i j => pairEval q (tateBasis g i) (tateBasis g j)
/-- Reconstructs `SerreTatePair g R` from a unit matrix `Q` via `∏_{i, j} Q_{i, j}^{x_i y_j}`. -/
def matrixPair {g : ℕ} {R : Type*} [CommRing R] (Q : Matrix (Fin g) (Fin g) Rˣ) :
    SerreTatePair g R :=
  ofBimul (fun x y => ∏ i : Fin g, ∏ j : Fin g, (Q i j) ^ (x i * y j))
    (fun x₁ x₂ y => by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Pi.add_apply, add_mul, zpow_add])
    (fun x y₁ y₂ => by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Pi.add_apply, mul_add, zpow_add])
private theorem pairEval_sum_right {g : ℕ} {R : Type*} [CommRing R] (q : SerreTatePair g R)
    (x : Fin g → ℤ) {ι : Type*} (s : Finset ι) (f : ι → Fin g → ℤ) :
    pairEval q x (∑ j ∈ s, f j) = ∏ j ∈ s, pairEval q x (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairEval]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, pairEval_add_right, Finset.prod_insert hat, ih]
/-- Double-product coordinate expansion `q(x, y) = ∏_i ∏_j (pairMatrix q i j)^{x_i y_j}`. -/
theorem pairEval_eq_prod_pairMatrix {g : ℕ} {R : Type*} [CommRing R]
    (q : SerreTatePair g R) (x y : Fin g → ℤ) :
    pairEval q x y = ∏ i : Fin g, ∏ j : Fin g, (pairMatrix q i j) ^ (x i * y j) := by
  conv_lhs => rw [← sum_zsmul_tateBasis x, ← sum_zsmul_tateBasis y]
  rw [pairEval_sum_left]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pairEval_zsmul_left, pairEval_sum_right, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [pairEval_zsmul_right, ← zpow_mul, mul_comm (y j) (x i), pairMatrix, Matrix.of_apply]
/-- Recovering `pairMatrix (matrixPair Q)` returns `Q`. -/
@[scoped simp] theorem pairMatrix_matrixPair {g : ℕ} {R : Type*} [CommRing R]
    (Q : Matrix (Fin g) (Fin g) Rˣ) : pairMatrix (matrixPair Q) = Q := by
  ext i j : 2
  change (∏ r : Fin g, ∏ s : Fin g, (Q r s) ^ (tateBasis g i r * tateBasis g j s)).val = (Q i j).val
  congr 1
  rw [Finset.prod_eq_single i
    (fun r _ hri => Finset.prod_eq_one fun s _ => by simp [hri])
    (fun hi => absurd (Finset.mem_univ i) hi)]
  rw [Finset.prod_eq_single j (fun s _ hsj => by simp [hsj])
    (fun hj => absurd (Finset.mem_univ j) hj)]
  simp
/-- Coordinate equivalence between `SerreTatePair g R` and `g × g` unit matrices. -/
def coordEquiv (g : ℕ) (R : Type*) [CommRing R] :
    SerreTatePair g R ≃ Matrix (Fin g) (Fin g) Rˣ where
  toFun := pairMatrix
  invFun := matrixPair
  left_inv q := serreTatePair_ext_eval fun x y => (pairEval_eq_prod_pairMatrix q x y).symm
  right_inv := pairMatrix_matrixPair
/-- Evaluating `coordEquiv g R` on `q` produces `pairMatrix q`. -/
@[scoped simp] theorem coordEquiv_apply {g : ℕ} {R : Type*} [CommRing R] (q : SerreTatePair g R) :
    coordEquiv g R q = pairMatrix q := rfl
/-- Entrywise multiplicativity of `pairMatrix` under product of Serre-Tate pairings. -/
@[scoped simp] theorem pairMatrix_mul {g : ℕ} {R : Type*} [CommRing R] (q₁ q₂ : SerreTatePair g R)
    (i j : Fin g) : pairMatrix (q₁ * q₂) i j = pairMatrix q₁ i j * pairMatrix q₂ i j := rfl
/-- Unipotent tangent coordinate chart of rank `g` valued in an ideal `I` of `R`. -/
structure UnipotentChart (g : ℕ) {R : Type*} [CommRing R] (I : Ideal R) where
  /-- Matrix of ideal-valued infinitesimal deformation coordinates `M_{i, j} ∈ I`. -/
  mat : Matrix (Fin g) (Fin g) I
/-- Extensionality for `UnipotentChart`. -/
@[scoped ext] theorem unipotentChart_ext {g : ℕ} {R : Type*} [CommRing R] {I : Ideal R}
    {M₁ M₂ : UnipotentChart g I} (h : M₁.mat = M₂.mat) : M₁ = M₂ := by
  cases M₁ with | mk f₁ => cases M₂ with | mk f₂ => exact congrArg UnipotentChart.mk h
/-- Additive group structure on `UnipotentChart g I` via entrywise ideal addition. -/
scoped instance instAddCommGroupUnipotentChart (g : ℕ) {R : Type*} [CommRing R] (I : Ideal R) :
    AddCommGroup (UnipotentChart g I) where
  zero := ⟨0⟩
  add M₁ M₂ := ⟨M₁.mat + M₂.mat⟩
  neg M := ⟨-M.mat⟩
  sub M₁ M₂ := ⟨M₁.mat - M₂.mat⟩
  nsmul n M := ⟨n • M.mat⟩
  zsmul n M := ⟨n • M.mat⟩
  add_assoc M₁ M₂ M₃ := unipotentChart_ext (add_assoc M₁.mat M₂.mat M₃.mat)
  zero_add M := unipotentChart_ext (zero_add M.mat)
  add_zero M := unipotentChart_ext (add_zero M.mat)
  neg_add_cancel M := unipotentChart_ext (neg_add_cancel M.mat)
  add_comm M₁ M₂ := unipotentChart_ext (add_comm M₁.mat M₂.mat)
  sub_eq_add_neg M₁ M₂ := unipotentChart_ext (sub_eq_add_neg M₁.mat M₂.mat)
  nsmul_zero M := unipotentChart_ext (zero_nsmul M.mat)
  nsmul_succ n M := unipotentChart_ext (succ_nsmul M.mat n)
  zsmul_zero' M := unipotentChart_ext (zero_zsmul M.mat)
  zsmul_succ' n M := unipotentChart_ext (SubNegMonoid.zsmul_succ' n M.mat)
  zsmul_neg' n M := unipotentChart_ext (SubNegMonoid.zsmul_neg' n M.mat)
/-- Unipotent Serre-Tate pairing `q_M` attached to a square-zero chart `M : UnipotentChart g I`. -/
def chartPair {g : ℕ} {R : Type*} [CommRing R] {I : Ideal R} (hI : I ^ 2 = ⊥)
    (M : UnipotentChart g I) : SerreTatePair g R :=
  matrixPair (Matrix.of fun i j => (squareZeroExp hI (Multiplicative.ofAdd (M.mat i j))).val)
/-- Drinfeld deformation lifting attached to a square-zero chart `M : UnipotentChart g I`. -/
def chartLift {g : ℕ} {R : Type*} [CommRing R] {I : Ideal R} (hI : I ^ 2 = ⊥)
    (M : UnipotentChart g I) : DrinfeldLift g R :=
  pairToLift (chartPair hI M)
/-- Every coordinate entry of `chartPair hI M` is unipotent modulo `I`. -/
theorem isUnipotentMod_chartPair_entry {g : ℕ} {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I ^ 2 = ⊥) (M : UnipotentChart g I) (i j : Fin g) :
    IsUnipotentMod I (pairMatrix (chartPair hI M) i j) := by
  rw [chartPair, pairMatrix_matrixPair, Matrix.of_apply]
  exact (squareZeroExp hI (Multiplicative.ofAdd (M.mat i j))).property
/-- Exact first-order bilinear expansion of `chartPair hI M` in `R`: for `I ^ 2 = ⊥`,
`(q_M(x, y)).val = 1 + ∑_i ∑_j x_i y_j M_{i, j}`. -/
theorem val_pairEval_chartPair {g : ℕ} {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I ^ 2 = ⊥) (M : UnipotentChart g I) (x y : Fin g → ℤ) :
    (pairEval (chartPair hI M) x y).val =
      1 + ∑ i : Fin g, ∑ j : Fin g, (x i : R) * (y j : R) * (M.mat i j).val := by
  change (Units.coeHom R
      (∏ i : Fin g, ∏ j : Fin g,
        (squareZeroExp hI (Multiplicative.ofAdd (M.mat i j))).val ^ (x i * y j))) = _
  rw [map_prod]
  have hinner : ∀ i : Fin g,
      Units.coeHom R
        (∏ j : Fin g,
          (squareZeroExp hI (Multiplicative.ofAdd (M.mat i j))).val ^ (x i * y j)) =
        1 + ∑ j : Fin g, (x i : R) * (y j : R) * (M.mat i j).val := by
    intro i
    rw [map_prod]
    have hterm : ∀ j : Fin g,
        Units.coeHom R
          ((squareZeroExp hI (Multiplicative.ofAdd (M.mat i j))).val ^ (x i * y j)) =
          1 + (x i : R) * (y j : R) * (M.mat i j).val := by
      intro j
      have hz := squareZeroExp_zpow hI (M.mat i j) (x i * y j)
      change (((squareZeroExp hI (Multiplicative.ofAdd (M.mat i j))) ^ (x i * y j)).val).val = _
      rw [hz, Int.cast_mul, mul_assoc]
    simp_rw [hterm]
    exact prod_one_add_of_sq_eq_bot hI Finset.univ
      (fun j => (x i : R) * (y j : R) * (M.mat i j).val)
      (fun j _ => I.mul_mem_left ((x i : R) * (y j : R)) (M.mat i j).property)
  simp_rw [hinner]
  exact prod_one_add_of_sq_eq_bot hI Finset.univ
    (fun i => ∑ j : Fin g, (x i : R) * (y j : R) * (M.mat i j).val)
    (fun i _ => I.sum_mem fun j _ => I.mul_mem_left ((x i : R) * (y j : R)) (M.mat i j).property)
/-- Addition of square-zero unipotent charts corresponds to Baer sum of Drinfeld liftings. -/
theorem chartLift_add {g : ℕ} {R : Type*} [CommRing R] {I : Ideal R} (hI : I ^ 2 = ⊥)
    (M₁ M₂ : UnipotentChart g I) :
    chartLift hI (M₁ + M₂) = chartLift hI M₁ + chartLift hI M₂ := by
  have hp : chartPair hI (M₁ + M₂) = chartPair hI M₁ * chartPair hI M₂ := by
    apply (coordEquiv g R).injective
    ext i j : 2
    change (pairMatrix (chartPair hI (M₁ + M₂)) i j).val =
      (pairMatrix (chartPair hI M₁) i j * pairMatrix (chartPair hI M₂) i j).val
    rw [chartPair, chartPair, chartPair, pairMatrix_matrixPair, pairMatrix_matrixPair,
      pairMatrix_matrixPair, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
    change (squareZeroExp hI (Multiplicative.ofAdd (M₁.mat i j + M₂.mat i j))).val.val = _
    rw [ofAdd_add, map_mul]
    rfl
  have heq : Multiplicative.ofAdd (chartLift hI (M₁ + M₂)) =
      Multiplicative.ofAdd (chartLift hI M₁ + chartLift hI M₂) := by
    rw [ofAdd_add, chartLift, chartLift, chartLift]
    exact (congrArg (katzEquiv g R).symm hp).trans
      (map_mul (katzEquiv g R).symm (chartPair hI M₁) (chartPair hI M₂))
  exact Multiplicative.ofAdd.injective heq

/-! ### 5. Duality, Lattice Polarizations, and Katz Symmetry Theorem -/
/-- Dual Serre-Tate pairing `q^∨(x, y) = q(y, x)` corresponding to the dual abelian deformation. -/
def dualPair {g : ℕ} {R : Type*} [CommRing R] (q : SerreTatePair g R) : SerreTatePair g R :=
  ofBimul (fun x y => pairEval q y x)
    (fun x₁ x₂ y => pairEval_add_right q y x₁ x₂)
    (fun x y₁ y₂ => pairEval_add_left q y₁ y₂ x)
/-- Evaluating `dualPair q` swaps the two Tate lattice arguments. -/
@[scoped simp] theorem pairEval_dualPair {g : ℕ} {R : Type*} [CommRing R] (q : SerreTatePair g R)
    (x y : Fin g → ℤ) : pairEval (dualPair q) x y = pairEval q y x := rfl
/-- Passing to `dualPair` transposes `pairMatrix`, and `dualPair` is involutive. -/
theorem pairMatrix_dualPair_and_involutive {g : ℕ} {R : Type*} [CommRing R]
    (q : SerreTatePair g R) :
    pairMatrix (dualPair q) = (pairMatrix q).transpose ∧ dualPair (dualPair q) = q :=
  ⟨rfl, serreTatePair_ext_eval fun _ _ => rfl⟩
/-- Dual Drinfeld deformation `D^∨` induced via the Katz equivalence by `dualPair`. -/
def dualLift {g : ℕ} {R : Type*} [CommRing R] (D : DrinfeldLift g R) : DrinfeldLift g R :=
  pairToLift (dualPair (liftToPair D))
/-- Involutivity `(D^∨)^∨ = D` of Drinfeld deformation duality. -/
@[scoped simp] theorem dualLift_dualLift {g : ℕ} {R : Type*} [CommRing R] (D : DrinfeldLift g R) :
    dualLift (dualLift D) = D := by
  rw [dualLift, dualLift, liftToPair_pairToLift, (pairMatrix_dualPair_and_involutive _).2,
    pairToLift_liftToPair]
/-- Compatibility of `dualLift` with Baer sum `D₁ + D₂`. -/
theorem dualLift_add {g : ℕ} {R : Type*} [CommRing R] (D₁ D₂ : DrinfeldLift g R) :
    dualLift (D₁ + D₂) = dualLift D₁ + dualLift D₂ := by
  apply (Multiplicative.ofAdd.trans (katzEquiv g R).toEquiv).injective
  simp only [Equiv.trans_apply, katzEquiv, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
    MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd]
  apply serreTatePair_ext_eval
  intro x y
  rw [pairEval_liftToPair_add, dualLift, dualLift, dualLift]
  simp [pairEval_liftToPair_add]
/-- Katz's isogeny liftability condition (LNM 868, Theorem 2.1(4)): `F` lifts from `D₁` to `D₂`
when `q_{D₁}(x, Fᵀ y) = q_{D₂}(F x, y)` for all `x, y`. -/
def LiftsIsogeny {g : ℕ} {R : Type*} [CommRing R] (D₁ D₂ : DrinfeldLift g R)
    (F : Matrix (Fin g) (Fin g) ℤ) : Prop :=
  ∀ x y : Fin g → ℤ,
    pairEval (liftToPair D₁) x (F.transpose.mulVec y) =
      pairEval (liftToPair D₂) (F.mulVec x) y
/-- Every lattice endomorphism `F` lifts between the zero canonical deformations. -/
theorem liftsIsogeny_zero {g : ℕ} {R : Type*} [CommRing R] (F : Matrix (Fin g) (Fin g) ℤ) :
    LiftsIsogeny (0 : DrinfeldLift g R) 0 F := by
  intro x y
  have h0 : liftToPair (0 : DrinfeldLift g R) = 1 := map_one (katzEquiv g R)
  rw [h0, pairEval_one, pairEval_one]
/-- Nondegenerate symmetric lattice polarization `Φ : Matrix (Fin g) (Fin g) ℤ` (`Φᵀ = Φ`,
`det Φ ≠ 0`). -/
def IsPolarization {g : ℕ} (Φ : Matrix (Fin g) (Fin g) ℤ) : Prop :=
  Φ.transpose = Φ ∧ Φ.det ≠ 0
/-- The principal polarization matrix `1 : Matrix (Fin g) (Fin g) ℤ` satisfies `IsPolarization`. -/
theorem isPolarization_one (g : ℕ) : IsPolarization (1 : Matrix (Fin g) (Fin g) ℤ) :=
  ⟨Matrix.transpose_one, by simp⟩
/-- A polarization matrix `Φ` lifts to `D` when `Φ` lifts as an isogeny from `D` to `dualLift D`. -/
def LiftsPolarization {g : ℕ} {R : Type*} [CommRing R] (D : DrinfeldLift g R)
    (Φ : Matrix (Fin g) (Fin g) ℤ) : Prop :=
  LiftsIsogeny D (dualLift D) Φ
/-- Polarized deformations with respect to `Φ` are closed under Baer addition. -/
theorem liftsPolarization_add {g : ℕ} {R : Type*} [CommRing R]
    {D₁ D₂ : DrinfeldLift g R} {Φ : Matrix (Fin g) (Fin g) ℤ}
    (h₁ : LiftsPolarization D₁ Φ) (h₂ : LiftsPolarization D₂ Φ) :
    LiftsPolarization (D₁ + D₂) Φ := by
  intro x y
  rw [dualLift_add, pairEval_liftToPair_add, pairEval_liftToPair_add, h₁ x y, h₂ x y]
/-- Induced bilinear pairing `(x, y) ↦ q(x, Φ y)` twisted by a lattice matrix `Φ`. -/
def polarizedPair {g : ℕ} {R : Type*} [CommRing R] (q : SerreTatePair g R)
    (Φ : Matrix (Fin g) (Fin g) ℤ) : SerreTatePair g R :=
  ofBimul (fun x y => pairEval q x (Φ.mulVec y))
    (fun x₁ x₂ y => pairEval_add_left q x₁ x₂ (Φ.mulVec y))
    (fun x y₁ y₂ => by rw [Matrix.mulVec_add, pairEval_add_right])
/-- Symmetry predicate `dualPair q = q` for a `ℤ`-bilinear Serre-Tate pairing. -/
def IsSymmetricPair {g : ℕ} {R : Type*} [CommRing R] (q : SerreTatePair g R) : Prop :=
  dualPair q = q
/-- Katz's Polarization Liftability Criterion (LNM 868, Theorem 2.1(4)): a symmetric lattice
polarization `Φ` lifts to `D` iff `q_D(x, Φ y) = q_D(y, Φ x)` for all `x, y`, equivalently iff
`polarizedPair (liftToPair D) Φ` satisfies `IsSymmetricPair`. -/
theorem liftsPolarization_iff_symm_and_pair {g : ℕ} {R : Type*} [CommRing R]
    (D : DrinfeldLift g R) {Φ : Matrix (Fin g) (Fin g) ℤ} (hΦ : IsPolarization Φ) :
    (LiftsPolarization D Φ ↔
      ∀ x y : Fin g → ℤ,
        pairEval (liftToPair D) x (Φ.mulVec y) = pairEval (liftToPair D) y (Φ.mulVec x)) ∧
    (LiftsPolarization D Φ ↔ IsSymmetricPair (polarizedPair (liftToPair D) Φ)) := by
  have h1 : LiftsPolarization D Φ ↔
      ∀ x y : Fin g → ℤ,
        pairEval (liftToPair D) x (Φ.mulVec y) = pairEval (liftToPair D) y (Φ.mulVec x) := by
    unfold LiftsPolarization LiftsIsogeny
    rw [hΦ.1, dualLift, liftToPair_pairToLift]
    rfl
  refine ⟨h1, h1.trans ?_⟩
  rw [IsSymmetricPair]
  constructor
  · intro h
    exact serreTatePair_ext_eval fun x y => (h x y).symm
  · intro h x y
    have hev : pairEval (dualPair (polarizedPair (liftToPair D) Φ)) y x =
        pairEval (polarizedPair (liftToPair D) Φ) y x := by rw [h]
    exact hev
/-- Square-zero coordinate characterization of polarization liftability: for `I ^ 2 = ⊥` and a
symmetric polarization `Φ`, `LiftsPolarization (chartLift hI M) Φ` holds if and only if
`(M_R * Φ_R)ᵀ = M_R * Φ_R`. -/
theorem liftsPolarization_chartLift_iff {g : ℕ} {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I ^ 2 = ⊥) (M : UnipotentChart g I) {Φ : Matrix (Fin g) (Fin g) ℤ}
    (hΦ : IsPolarization Φ) :
    LiftsPolarization (chartLift hI M) Φ ↔
      (M.mat.map Subtype.val * Φ.map (Int.castRingHom R)).transpose =
        M.mat.map Subtype.val * Φ.map (Int.castRingHom R) := by
  rw [(liftsPolarization_iff_symm_and_pair (chartLift hI M) hΦ).1, chartLift, liftToPair_pairToLift]
  have hexp : ∀ x y : Fin g → ℤ,
      (pairEval (chartPair hI M) x (Φ.mulVec y)).val =
        1 + ∑ i : Fin g, ∑ j : Fin g,
          (x i : R) * (y j : R) *
            ((M.mat.map Subtype.val * Φ.map (Int.castRingHom R)) i j) := by
    intro x y
    rw [val_pairEval_chartPair hI M x (Φ.mulVec y)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmulv : ∀ s : Fin g, ((Φ.mulVec y s : ℤ) : R) =
        ∑ j : Fin g, (Φ s j : R) * (y j : R) := fun s => by simp [Matrix.mulVec, dotProduct]
    simp_rw [hmulv, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  constructor
  · intro h
    ext i j
    have hij := congrArg Units.val (h (tateBasis g j) (tateBasis g i))
    rw [hexp, hexp] at hij
    have hbasis : ∀ (A : Matrix (Fin g) (Fin g) R) (a b : Fin g),
        (∑ r : Fin g, ∑ s : Fin g,
          (tateBasis g a r : R) * (tateBasis g b s : R) * A r s) = A a b := by
      intro A a b
      simp [tateBasis_apply]
    rw [hbasis _ j i, hbasis _ i j] at hij
    exact add_left_cancel hij
  · intro hsym x y
    apply Units.ext
    rw [hexp, hexp]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hentry : (M.mat.map Subtype.val * Φ.map (Int.castRingHom R)) j i =
        (M.mat.map Subtype.val * Φ.map (Int.castRingHom R)) i j := by
      change (M.mat.map Subtype.val * Φ.map (Int.castRingHom R)).transpose i j = _
      rw [hsym]
    rw [hentry]
    ring

/-! ### 6. Ring Base Change and Prime-to-`p` Level Action in `GL(Fin g, ZMod (p ^ m))` -/
/-- Covariant base-change group homomorphism on Serre-Tate pairings along `φ : R →+* S`. -/
def baseChangePair {g : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    SerreTatePair g R →* SerreTatePair g S where
  toFun q :=
    ofBimul (fun x y => Units.map (φ : R →* S) (pairEval q x y))
      (fun x₁ x₂ y => by rw [pairEval_add_left, map_mul])
      (fun x y₁ y₂ => by rw [pairEval_add_right, map_mul])
  map_one' := serreTatePair_ext_eval fun _ _ => by simp
  map_mul' q₁ q₂ := serreTatePair_ext_eval fun _ _ => by simp
/-- Covariant base-change Baer-group homomorphism on Drinfeld liftings along `φ : R →+* S`. -/
def baseChangeLift {g : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    DrinfeldLift g R →+ DrinfeldLift g S where
  toFun D := pairToLift (baseChangePair φ (liftToPair D))
  map_zero' := by
    have h0 : liftToPair (0 : DrinfeldLift g R) = 1 := map_one (katzEquiv g R)
    rw [h0, map_one]
    exact congrArg Multiplicative.toAdd (map_one (katzEquiv g S).symm)
  map_add' D₁ D₂ := by
    have hmul : liftToPair (D₁ + D₂) = liftToPair D₁ * liftToPair D₂ :=
      map_mul (katzEquiv g R) (Multiplicative.ofAdd D₁) (Multiplicative.ofAdd D₂)
    rw [hmul, map_mul]
    exact congrArg Multiplicative.toAdd
      (map_mul (katzEquiv g S).symm (baseChangePair φ (liftToPair D₁))
        (baseChangePair φ (liftToPair D₂)))
/-- Base change commutes with `liftToPair` and satisfies identity and composition laws. -/
theorem baseChange_functorial {g : ℕ} {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (φ : R →+* S) (ψ : S →+* T) (D : DrinfeldLift g R) :
    liftToPair (baseChangeLift φ D) = baseChangePair φ (liftToPair D) ∧
      baseChangePair (RingHom.id R) = MonoidHom.id (SerreTatePair g R) ∧
      baseChangePair (g := g) (ψ.comp φ) = (baseChangePair ψ).comp (baseChangePair φ) := by
  refine ⟨by simp [baseChangeLift], ?_, ?_⟩
  · ext q : 1
    exact serreTatePair_ext_eval fun _ _ => rfl
  · ext q : 1
    exact serreTatePair_ext_eval fun _ _ => rfl
/-- Polarization liftability is preserved under arbitrary ring base change `φ : R →+* S`. -/
theorem liftsPolarization_baseChangeLift {g : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {D : DrinfeldLift g R} {Φ : Matrix (Fin g) (Fin g) ℤ}
    (hΦ : IsPolarization Φ) (hD : LiftsPolarization D Φ) :
    LiftsPolarization (baseChangeLift φ D) Φ := by
  rw [(liftsPolarization_iff_symm_and_pair _ hΦ).1]
  have hsym := (liftsPolarization_iff_symm_and_pair D hΦ).1.mp hD
  intro x y
  rw [(baseChange_functorial φ (RingHom.id S) D).1]
  change Units.map (φ : R →* S) (pairEval (liftToPair D) x (Φ.mulVec y)) =
    Units.map (φ : R →* S) (pairEval (liftToPair D) y (Φ.mulVec x))
  rw [hsym x y]
/-- Congruence action `γ · B · γᵀ` of `γ ∈ GL(Fin g, A)` on `g × g` coordinate matrices. -/
def glCongr {g : ℕ} {A : Type*} [CommRing A]
    (γ : Matrix.GeneralLinearGroup (Fin g) A) (B : Matrix (Fin g) (Fin g) A) :
    Matrix (Fin g) (Fin g) A :=
  γ.val * B * γ.val.transpose
/-- Group-action and transpose-commutation laws of `glCongr`. -/
theorem glCongr_laws {g : ℕ} {A : Type*} [CommRing A]
    (γ₁ γ₂ : Matrix.GeneralLinearGroup (Fin g) A) (B : Matrix (Fin g) (Fin g) A) :
    glCongr 1 B = B ∧
      glCongr (γ₁ * γ₂) B = glCongr γ₁ (glCongr γ₂ B) ∧
      (glCongr γ₁ B).transpose = glCongr γ₁ B.transpose := by
  refine ⟨by simp [glCongr], ?_, ?_⟩
  · simp [glCongr, Matrix.transpose_mul, Matrix.mul_assoc]
  · simp [glCongr, Matrix.transpose_mul, Matrix.mul_assoc]
/-- Multiplicative inverse unit of `2` in `ZMod (p ^ m)` for any odd prime `p ≥ 3`. -/
noncomputable def oddHalfUnit (p m : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) : (ZMod (p ^ m))ˣ :=
  (show IsUnit (2 : ZMod (p ^ m)) by
    have hcast : ((2 : ℕ) : ZMod (p ^ m)) = (2 : ZMod (p ^ m)) := Nat.cast_ofNat
    rw [← hcast, ZMod.isUnit_iff_coprime]
    apply Nat.Coprime.pow_right
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro hdvd
    have heq : p = 2 := (Nat.Prime.dvd_iff_eq hp (by decide)).mp hdvd
    omega).unit⁻¹
/-- Verification that `2` is a unit in `ZMod (p ^ m)` inverted by `oddHalfUnit` for prime `p ≥ 3`
and `1 ≤ m` (without `Fact`). -/
theorem two_mul_oddHalfUnit (p m : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (_ : 1 ≤ m) :
    (2 : ZMod (p ^ m)) * (oddHalfUnit p m hp hp3).val = 1 ∧ IsUnit (2 : ZMod (p ^ m)) := by
  have hu : IsUnit (2 : ZMod (p ^ m)) := by
    have hcast : ((2 : ℕ) : ZMod (p ^ m)) = (2 : ZMod (p ^ m)) := Nat.cast_ofNat
    rw [← hcast, ZMod.isUnit_iff_coprime]
    apply Nat.Coprime.pow_right
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro hdvd
    have heq : p = 2 := (Nat.Prime.dvd_iff_eq hp (by decide)).mp hdvd
    omega
  refine ⟨?_, hu⟩
  have hspec : hu.unit.val = (2 : ZMod (p ^ m)) := IsUnit.unit_spec hu
  have hinv : (hu.unit⁻¹).val = (oddHalfUnit p m hp hp3).val := rfl
  have hprod : hu.unit.val * (oddHalfUnit p m hp hp3).val = 1 := by
    rw [← hinv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  rwa [hspec] at hprod
/-- Symmetric part `2⁻¹ (B + Bᵀ)` of a level-`p^m` Serre-Tate matrix for odd prime `p ≥ 3`. -/
noncomputable def symmPartMod {g : ℕ} (p m : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (B : Matrix (Fin g) (Fin g) (ZMod (p ^ m))) : Matrix (Fin g) (Fin g) (ZMod (p ^ m)) :=
  (oddHalfUnit p m hp hp3).val • (B + B.transpose)
/-- Skew-symmetric obstruction part `2⁻¹ (B - Bᵀ)` of a level-`p^m` Serre-Tate matrix for odd
prime `p ≥ 3`. -/
noncomputable def skewPartMod {g : ℕ} (p m : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (B : Matrix (Fin g) (Fin g) (ZMod (p ^ m))) : Matrix (Fin g) (Fin g) (ZMod (p ^ m)) :=
  (oddHalfUnit p m hp hp3).val • (B - B.transpose)
/-- Canonical `GL(Fin g, ZMod (p ^ m))`-equivariant decomposition of a level-`p^m` Serre-Tate
matrix into symmetric and skew-symmetric parts for prime `p ≥ 3` and `1 ≤ m`. -/
theorem symmPartMod_add_skewPartMod {g : ℕ} (p m : ℕ) (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) (hm : 1 ≤ m) (γ : Matrix.GeneralLinearGroup (Fin g) (ZMod (p ^ m)))
    (B : Matrix (Fin g) (Fin g) (ZMod (p ^ m))) :
    symmPartMod p m hp hp3 B + skewPartMod p m hp hp3 B = B ∧
      glCongr γ (symmPartMod p m hp hp3 B) = symmPartMod p m hp hp3 (glCongr γ B) ∧
      glCongr γ (skewPartMod p m hp hp3 B) = skewPartMod p m hp hp3 (glCongr γ B) := by
  have h2 := (two_mul_oddHalfUnit p m hp hp3 hm).1
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [symmPartMod, skewPartMod, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul]
    calc
      (oddHalfUnit p m hp hp3).val * (B i j + B j i) +
          (oddHalfUnit p m hp hp3).val * (B i j - B j i)
          = ((2 : ZMod (p ^ m)) * (oddHalfUnit p m hp hp3).val) * B i j := by ring
      _ = B i j := by rw [h2, one_mul]
  · simp [symmPartMod, glCongr, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul,
      Matrix.mul_assoc]
  · simp [skewPartMod, glCongr, Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul,
      Matrix.mul_assoc]

/-! ### 7. Closed Non-Diagonal Ground Producers (`g = 2`, `g = 3`) and Sharpness Obstructions -/
/-- Square-zero maximal ideal `(3)` of `ZMod 9`. -/
def idealNine : Ideal (ZMod 9) := Ideal.span {(3 : ZMod 9)}
/-- Square-zero maximal ideal `(5)` of `ZMod 25`. -/
def idealTwentyFive : Ideal (ZMod 25) := Ideal.span {(5 : ZMod 25)}
/-- Both `idealNine` in `ZMod 9` and `idealTwentyFive` in `ZMod 25` have square `⊥`. -/
theorem idealNine_and_idealTwentyFive_sq_eq_bot :
    idealNine ^ 2 = ⊥ ∧ idealTwentyFive ^ 2 = ⊥ := by
  constructor
  · rw [idealNine, Ideal.span_singleton_pow]
    have h9 : (3 : ZMod 9) ^ 2 = 0 := by decide
    rw [h9]
    exact Ideal.span_singleton_eq_bot.mpr rfl
  · rw [idealTwentyFive, Ideal.span_singleton_pow]
    have h25 : (5 : ZMod 25) ^ 2 = 0 := by decide
    rw [h25]
    exact Ideal.span_singleton_eq_bot.mpr rfl
/-- Element constructor `3 * k` in `idealNine`. -/
def threeMult (k : ZMod 9) : idealNine :=
  ⟨3 * k, Ideal.mul_mem_right k _ (Ideal.subset_span rfl)⟩
/-- Element constructor `5 * k` in `idealTwentyFive`. -/
def fiveMult (k : ZMod 25) : idealTwentyFive :=
  ⟨5 * k, Ideal.mul_mem_right k _ (Ideal.subset_span rfl)⟩
/-- First non-diagonal rank-`2` unipotent chart `![![3, 6], ![6, 3]]` over `ZMod 9`. -/
def chartTwoA : UnipotentChart 2 idealNine where
  mat := Matrix.of ![![threeMult 1, threeMult 2], ![threeMult 2, threeMult 1]]
/-- Second distinct non-diagonal rank-`2` unipotent chart `![![6, 3], ![3, 6]]` over `ZMod 9`. -/
def chartTwoB : UnipotentChart 2 idealNine where
  mat := Matrix.of ![![threeMult 2, threeMult 1], ![threeMult 1, threeMult 2]]
/-- Non-diagonal rank-`3` unipotent chart over `ZMod 25` with coordinate-varied off-diagonal
entries `(20, 10, 5)`. -/
def chartThree : UnipotentChart 3 idealTwentyFive where
  mat := Matrix.of
    ![![fiveMult 4, fiveMult 4, fiveMult 2],
      ![fiveMult 4, fiveMult 1, fiveMult 4],
      ![fiveMult 2, fiveMult 4, fiveMult 4]]
/-- First closed non-diagonal rank-`2` Serre-Tate pairing over `ZMod 9`. -/
def pairTwoA : SerreTatePair 2 (ZMod 9) :=
  chartPair idealNine_and_idealTwentyFive_sq_eq_bot.1 chartTwoA
/-- Second closed non-diagonal rank-`2` Serre-Tate pairing over `ZMod 9`. -/
def pairTwoB : SerreTatePair 2 (ZMod 9) :=
  chartPair idealNine_and_idealTwentyFive_sq_eq_bot.1 chartTwoB
/-- Closed non-diagonal rank-`3` Serre-Tate pairing over `ZMod 25`. -/
def pairThree : SerreTatePair 3 (ZMod 25) :=
  chartPair idealNine_and_idealTwentyFive_sq_eq_bot.2 chartThree
/-- First closed non-diagonal rank-`2` Drinfeld deformation over `ZMod 9`. -/
def liftTwoA : DrinfeldLift 2 (ZMod 9) :=
  chartLift idealNine_and_idealTwentyFive_sq_eq_bot.1 chartTwoA
/-- Second closed non-diagonal rank-`2` Drinfeld deformation over `ZMod 9`. -/
def liftTwoB : DrinfeldLift 2 (ZMod 9) :=
  chartLift idealNine_and_idealTwentyFive_sq_eq_bot.1 chartTwoB
/-- Closed non-diagonal rank-`3` Drinfeld deformation over `ZMod 25`. -/
def liftThree : DrinfeldLift 3 (ZMod 25) :=
  chartLift idealNine_and_idealTwentyFive_sq_eq_bot.2 chartThree
/-- Non-diagonal symmetric lattice polarization of determinant `3` in rank `2`. -/
def polarTwo : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 1], ![1, 2]]
/-- Non-diagonal symmetric Cartan polarization of determinant `4` in rank `3`. -/
def polarThree : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![2, 1, 0], ![1, 2, 1], ![0, 1, 2]]
/-- Non-constant formal power-series unipotent unit `1 + 3 X₀ + 6 X₁` in
`(MvPowerSeries (Fin 2) (ZMod 9))ˣ`. -/
noncomputable def seriesUnitTwo : (MvPowerSeries (Fin 2) (ZMod 9))ˣ :=
  nilpotentUnit
    ((3 : MvPowerSeries (Fin 2) (ZMod 9)) * MvPowerSeries.X 0 + 6 * MvPowerSeries.X 1) 2
    (by
      have hexpand :
          ((3 : MvPowerSeries (Fin 2) (ZMod 9)) * MvPowerSeries.X 0 + 6 * MvPowerSeries.X 1) ^ 2 =
          ((9 : ℕ) : MvPowerSeries (Fin 2) (ZMod 9)) *
            (MvPowerSeries.X 0 ^ 2 + 4 * (MvPowerSeries.X 0) * MvPowerSeries.X 1 +
              4 * MvPowerSeries.X 1 ^ 2) := by
        push_cast
        ring
      rw [hexpand]
      have h9 : ((9 : ℕ) : MvPowerSeries (Fin 2) (ZMod 9)) = 0 := by
        rw [← map_natCast (MvPowerSeries.C (σ := Fin 2) (R := ZMod 9)) 9]
        have hz : ((9 : ℕ) : ZMod 9) = 0 := by decide
        rw [hz, map_zero]
      rw [h9, zero_mul])
/-- Ground producer confirming `IsUnipotentMod` for `seriesUnitTwo`. -/
theorem isUnipotentMod_seriesUnitTwo :
    IsUnipotentMod (powerSeriesIdeal 2 (ZMod 9)) seriesUnitTwo := by
  rw [isUnipotentMod_powerSeriesIdeal_iff, seriesUnitTwo, val_nilpotentUnit]
  simp
private theorem mat_ext_fin2 {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h : (A 0 0 = B 0 0 ∧ A 0 1 = B 0 1) ∧ (A 1 0 = B 1 0 ∧ A 1 1 = B 1 1)) : A = B := by
  rw [← Matrix.ext_iff]
  intro i
  rw [Fin.forall_fin_two]
  revert i
  rw [Fin.forall_fin_two]
  exact h
private theorem mat_ext_fin3 {α : Type*} {A B : Matrix (Fin 3) (Fin 3) α}
    (h : ∀ i : Fin 3, A i 0 = B i 0 ∧ A i 1 = B i 1 ∧ A i 2 = B i 2) : A = B := by
  ext i j
  fin_cases j
  · exact (h i).1
  · exact (h i).2.1
  · exact (h i).2.2
private theorem isSymmetricPair_chartPair_of_symm {g : ℕ} {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I ^ 2 = ⊥) (M : UnipotentChart g I) (hM : M.mat.transpose = M.mat) :
    IsSymmetricPair (chartPair hI M) := by
  rw [IsSymmetricPair]
  apply (coordEquiv g R).injective
  change (pairMatrix (chartPair hI M)).transpose = pairMatrix (chartPair hI M)
  rw [chartPair, pairMatrix_matrixPair]
  ext i j : 2
  have hij : M.mat j i = M.mat i j := congrFun (congrFun hM i) j
  simp [hij]
/-- Ground producer confirming `IsPolarization polarTwo` in rank `2` (`det = 3`). -/
theorem isPolarization_polarTwo : IsPolarization polarTwo := by
  refine ⟨mat_ext_fin2 (by decide), ?_⟩
  rw [polarTwo, Matrix.det_fin_two_of]
  decide
/-- Ground producer confirming `IsPolarization polarThree` in rank `3` (`det = 4`). -/
theorem isPolarization_polarThree : IsPolarization polarThree := by
  refine ⟨mat_ext_fin3 (by decide), ?_⟩
  rw [polarThree, Matrix.det_fin_three]
  decide
/-- Ground producer confirming `LiftsPolarization liftTwoA polarTwo` in rank `2` over `ZMod 9`. -/
theorem liftsPolarization_liftTwoA : LiftsPolarization liftTwoA polarTwo := by
  rw [liftTwoA, liftsPolarization_chartLift_iff idealNine_and_idealTwentyFive_sq_eq_bot.1
    chartTwoA isPolarization_polarTwo]
  exact mat_ext_fin2 (by decide)
/-- Ground producer confirming `LiftsPolarization liftThree polarThree` in rank `3`
over `ZMod 25`. -/
theorem liftsPolarization_liftThree : LiftsPolarization liftThree polarThree := by
  rw [liftThree, liftsPolarization_chartLift_iff idealNine_and_idealTwentyFive_sq_eq_bot.2
    chartThree isPolarization_polarThree]
  exact mat_ext_fin3 (by decide)
/-- Ground producer confirming `IsSymmetricPair pairTwoA` in rank `2` over `ZMod 9`. -/
theorem isSymmetricPair_pairTwoA : IsSymmetricPair pairTwoA :=
  isSymmetricPair_chartPair_of_symm idealNine_and_idealTwentyFive_sq_eq_bot.1 chartTwoA
    (mat_ext_fin2 (by decide))
/-- Pairwise distinctness and non-trivial off-diagonal coordinates of the closed rank-`2` and
rank-`3` ground producers. -/
theorem ground_producers_distinct_and_nondiag :
    chartTwoA ≠ chartTwoB ∧
      pairTwoA ≠ pairTwoB ∧
      liftTwoA ≠ liftTwoB ∧
      (pairMatrix pairThree 0 2).val = (fiveMult 2).val + 1 := by
  have hmat : (pairMatrix pairTwoA 0 0).val ≠ (pairMatrix pairTwoB 0 0).val := by
    rw [pairTwoA, pairTwoB, chartPair, chartPair, pairMatrix_matrixPair, pairMatrix_matrixPair]
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hc
    exact hmat (by rw [pairTwoA, pairTwoB, hc])
  · intro hp
    exact hmat (by rw [hp])
  · intro hl
    have hp : pairTwoA = pairTwoB := by
      rw [← liftToPair_pairToLift pairTwoA, ← liftToPair_pairToLift pairTwoB]
      exact congrArg liftToPair hl
    exact hmat (by rw [hp])
  · rw [pairThree, chartPair, pairMatrix_matrixPair]
    decide
/-- Coordinate-varied evaluation of `pairTwoA`, plus `chartThree` and `liftThree` identities. -/
theorem val_pairEval_pairTwoA_and_liftThree :
    (pairEval pairTwoA ![2, 1] ![1, 2]).val = 1 + (threeMult 2).val ∧
      chartThree ≠ 0 ∧
      liftToPair liftThree = pairThree := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pairTwoA, val_pairEval_chartPair, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    decide
  · intro hc
    have hv : (chartThree.mat 0 2).val = ((0 : UnipotentChart 3 idealTwentyFive).mat 0 2).val :=
      congrArg (fun M => (M.mat 0 2).val) hc
    exact absurd hv (by decide)
  · rw [liftThree, chartLift, liftToPair_pairToLift, pairThree]

/-! #### Sharpness Obstruction I: Asymmetric Serre-Tate Matrix Obstruction -/
/-- Symmetric tangent projection `(2 : Kˣ)⁻¹ * (B_{i, j} + B_{j, i})` in characteristic zero. -/
noncomputable def symmPart {g : ℕ} {K : Type*} [Field K] [CharZero K]
    (B : Matrix (Fin g) (Fin g) K) : Matrix (Fin g) (Fin g) K :=
  fun i j => ((Units.mk0 (2 : K) two_ne_zero)⁻¹).val * (B i j + B j i)
/-- Antisymmetric Serre-Tate polarization obstruction `(2 : Kˣ)⁻¹ * (B_{i, j} - B_{j, i})` over a
characteristic-zero field `K`. -/
noncomputable def skewObstr {g : ℕ} {K : Type*} [Field K] [CharZero K]
    (B : Matrix (Fin g) (Fin g) K) : Matrix (Fin g) (Fin g) K :=
  fun i j => ((Units.mk0 (2 : K) two_ne_zero)⁻¹).val * (B i j - B j i)
/-- Exact decomposition `symmPart B + skewObstr B = B` and vanishing criterion
`skewObstr B = 0 ↔ Bᵀ = B` over any characteristic-zero field `K`. -/
theorem symmPart_add_skewObstr_and_zero_iff {g : ℕ} {K : Type*} [Field K] [CharZero K]
    (B : Matrix (Fin g) (Fin g) K) :
    symmPart B + skewObstr B = B ∧ (skewObstr B = 0 ↔ B.transpose = B) := by
  have hhalf : (2 : K) * ((Units.mk0 (2 : K) two_ne_zero)⁻¹).val = 1 :=
    Units.mul_inv (Units.mk0 (2 : K) two_ne_zero)
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [symmPart, skewObstr, Matrix.add_apply]
    calc
      ((Units.mk0 (2 : K) two_ne_zero)⁻¹).val * (B i j + B j i) +
          ((Units.mk0 (2 : K) two_ne_zero)⁻¹).val * (B i j - B j i)
          = ((2 : K) * ((Units.mk0 (2 : K) two_ne_zero)⁻¹).val) * B i j := by ring
      _ = B i j := by rw [hhalf, one_mul]
  · constructor
    · intro h0
      ext i j
      have hij : ((Units.mk0 (2 : K) two_ne_zero)⁻¹).val * (B j i - B i j) = 0 :=
        congrFun (congrFun h0 j) i
      have hmul : B j i - B i j = 0 := by
        calc
          B j i - B i j
              = ((2 : K) * ((Units.mk0 (2 : K) two_ne_zero)⁻¹).val) * (B j i - B i j) := by
                rw [hhalf, one_mul]
          _ = (2 : K) * (((Units.mk0 (2 : K) two_ne_zero)⁻¹).val * (B j i - B i j)) := by ring
          _ = 0 := by rw [hij, mul_zero]
      exact sub_eq_zero.mp hmul
    · intro hsym
      ext i j
      have hij : B j i = B i j := congrFun (congrFun hsym i) j
      simp [skewObstr, hij]
/-- Explicit asymmetric `2 × 2` rational tangent matrix `![![1, 3], ![-1, 2]]`. -/
def asymRatMat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 3], ![-1, 2]]
/-- Nonvanishing antisymmetric obstruction `(B_{0,1} - B_{1,0}) / 2 = 2 ≠ 0` on `asymRatMat`. -/
theorem skewObstr_asymRatMat_ne_zero :
    skewObstr asymRatMat 0 1 = 2 ∧ asymRatMat.transpose ≠ asymRatMat := by
  refine ⟨by norm_num [skewObstr, asymRatMat], fun hsym => ?_⟩
  have hval := congrFun (congrFun ((symmPart_add_skewObstr_and_zero_iff asymRatMat).2.mpr hsym) 0) 1
  norm_num [skewObstr, asymRatMat] at hval
/-- Asymmetric rank-`2` unipotent chart `![![3, 6], ![0, 3]]` over `ZMod 9`. -/
def asymChart : UnipotentChart 2 idealNine where
  mat := Matrix.of ![![threeMult 1, threeMult 2], ![threeMult 0, threeMult 1]]
/-- Asymmetric Drinfeld deformation lifting over `ZMod 9` induced by `asymChart`. -/
def asymLift : DrinfeldLift 2 (ZMod 9) :=
  chartLift idealNine_and_idealTwentyFive_sq_eq_bot.1 asymChart
/-- Non-diagonality of `asymChart` and off-diagonal coordinate of `asymLift` over `ZMod 9`. -/
theorem asymChart_and_asymLift_entries :
    asymChart ≠ 0 ∧ (pairMatrix (liftToPair asymLift) 0 1).val = 7 := by
  refine ⟨fun hc => absurd (congrArg (fun M => (M.mat 0 1).val) hc) (by decide), ?_⟩
  rw [asymLift, chartLift, liftToPair_pairToLift, chartPair, pairMatrix_matrixPair]
  decide
/-- Sharpness of Katz's symmetry condition: `asymLift` fails to lift `polarTwo` over `ZMod 9`. -/
theorem not_liftsPolarization_asymLift :
    ¬ LiftsPolarization asymLift polarTwo ∧
      asymChart ≠ chartTwoA ∧
      pairEval (liftToPair asymLift) (tateBasis 2 0) (polarTwo.mulVec (tateBasis 2 1)) ≠
        pairEval (liftToPair asymLift) (tateBasis 2 1) (polarTwo.mulVec (tateBasis 2 0)) := by
  have hL : (pairEval (liftToPair asymLift) (tateBasis 2 0)
      (polarTwo.mulVec (tateBasis 2 1))).val = 7 := by
    rw [asymLift, chartLift, liftToPair_pairToLift, val_pairEval_chartPair,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    decide
  have hR : (pairEval (liftToPair asymLift) (tateBasis 2 1)
      (polarTwo.mulVec (tateBasis 2 0))).val = 4 := by
    rw [asymLift, chartLift, liftToPair_pairToLift, val_pairEval_chartPair,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    decide
  have hneq :
      pairEval (liftToPair asymLift) (tateBasis 2 0) (polarTwo.mulVec (tateBasis 2 1)) ≠
        pairEval (liftToPair asymLift) (tateBasis 2 1) (polarTwo.mulVec (tateBasis 2 0)) :=
    fun heq => absurd (hL.symm.trans ((congrArg Units.val heq).trans hR)) (by decide)
  have hchart : asymChart ≠ chartTwoA :=
    fun hc => absurd (congrArg (fun M => (M.mat 1 0).val) hc) (by decide)
  exact ⟨fun hlift => hneq ((liftsPolarization_iff_symm_and_pair asymLift
    isPolarization_polarTwo).1.mp hlift (tateBasis 2 0) (tateBasis 2 1)), hchart, hneq⟩

/-! #### Sharpness Obstruction II: Non-Square-Zero Multiplicative Correction & Non-Local Failure -/
/-- Multiplicative nonlinearity defect `(1 + a)(1 + b) - (1 + a + b)` measuring the failure of
`a ↦ 1 + a` to be an additive-to-multiplicative homomorphism when `I ^ 2 ≠ ⊥`. -/
def mulDefect {R : Type*} [CommRing R] (a b : R) : R :=
  (1 + a) * (1 + b) - (1 + a + b)
/-- Algebraic identity `mulDefect a b = a * b` and vanishing iff `a * b = 0`. -/
theorem mulDefect_eq_mul_and_zero_iff {R : Type*} [CommRing R] (a b : R) :
    mulDefect a b = a * b ∧ (mulDefect a b = 0 ↔ a * b = 0) := by
  have hmul : mulDefect a b = a * b := by
    unfold mulDefect
    ring
  exact ⟨hmul, by rw [hmul]⟩
/-- Sharpness of `I ^ 2 = ⊥` and locality: in `ZMod 27`, nilpotent elements `3, 6 ∈ (3)` satisfy
`mulDefect 3 6 = 18 ≠ 0`, while in the non-local ring `ℤ`, `3 ∈ (3)` fails unit invertibility
`¬ IsUnit (1 + 3)`. -/
theorem mulDefect_zmod_and_int_obstr :
    mulDefect (3 : ZMod 27) 6 = 18 ∧
      mulDefect (3 : ZMod 27) 6 ≠ 0 ∧
      ¬ IsUnit (1 + (3 : ℤ)) := by
  refine ⟨by decide, by decide, fun hu => ?_⟩
  rcases Int.isUnit_iff.mp hu with h1 | hm1
  · omega
  · omega

end AlgebraicGeometry.AbelianVarieties.KatzDrinfeldPair
