/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.RingTheory.ZMod.LocalRing
public import TauCeti.RingTheory.RootsOfUnity.Henselian
public import TauCeti.RingTheory.RootsOfUnity.Map
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.RootsOfUnity.Congruence
import TauCeti.RingTheory.TwoSidedIdeal.Span

/-!
# Local Reduction, Henselian Lifting, and Minkowski–Serre Congruence Rigidity

For a local commutative ring `(R, 𝔪)` with residue field `κ(R)` and an associative unital ring `A`
(not necessarily commutative), this module establishes:

1. **Bidirectional primitivity & principal-unit torsion**: Reduction modulo `𝔪` reflects primitive
   roots among `n`-th roots of unity (`PaperLib.IsPrimitiveRoot.of_map_residue`), characterizes
   primitivity bidirectionally at invertible `n`, and forces principal-unit torsion to equal `1` in
   residue characteristic zero or lie in `pPowerRootsOfUnity p R` in prime characteristic `p`.
2. **Unique Henselian lifting**: Over Henselian `R`, primitive roots at invertible `n` lift
   uniquely (`PaperLib.HenselianLocalRing.primitiveRootLift`,
   `PaperLib.HenselianLocalRing.primitiveRootsResidueEquiv`), and `p`-power towers lift
   isomorphically (`PaperLib.HenselianLocalRing.pPowerRootsOfUnityEquivResidueField`) when `p` is
   invertible in `R`.
3. **Sharp dyadic Minkowski–Serre congruence rigidity**: When `2` is left-regular and `2`-adically
   separated in `A`, finite-order elements congruent to `1` modulo `2` satisfy `a ^ 2 = 1`
   (`a = 1` for odd order). For `G : Subgroup Aˣ`, the normal subgroup
   `PaperLib.Units.congruenceKernel G m` is `⊥` for `m = p ^ k ≥ 3` on torsion `G` and elementary
   `2`-abelian at `m = 2`, with sharpness witnessed by `-1 : Matrix (Fin n) (Fin n) ℤ` and
   `PaperLib.Units.diagSignSubgroup` of order `4`.

## Main definitions

* `PaperLib.HenselianLocalRing.primitiveRootLift`: canonical Henselian lift in `R` of a primitive
  `n`-th root of unity in `ResidueField R` when `IsUnit (n : R)`.
* `PaperLib.HenselianLocalRing.primitiveRootsResidueEquiv`: equivalence
  `primitiveRoots n R ≃ primitiveRoots n (ResidueField R)` over a Henselian local domain `R`.
* `PaperLib.HenselianLocalRing.pPowerRootsOfUnityEquivResidueField`: multiplicative isomorphism
  `pPowerRootsOfUnity p R ≃* pPowerRootsOfUnity p (ResidueField R)` when `IsUnit (p : R)`.
* `PaperLib.Units.congruenceKernel`: mod-`m` congruence kernel of a subgroup `G : Subgroup Aˣ`.
* `PaperLib.Units.commGroupCongruenceKernelTwo`,
  `PaperLib.Units.commGroupCongruenceKernelTwoOfFinite`: commutative group structures on
  `↥(PaperLib.Units.congruenceKernel G 2)` for torsion and finite subgroups `G`.
* `PaperLib.Units.diagSignSubgroup`: Klein-four subgroup of diagonal `±1` matrices in
  `(Matrix (Fin 2) (Fin 2) ℤ)ˣ`.
* `PaperLib.ZMod.instHenselianLocalRingZModPow`, `PaperLib.ZMod.instCharPResidueFieldZModPow`:
  scoped Henselian local ring and residue-field characteristic instances on `ZMod (p ^ r)`.

## Main results

* `PaperLib.IsPrimitiveRoot.of_map_residue`,
  `PaperLib.IsLocalRing.isPrimitiveRoot_residue_iff_of_pow_eq_one`,
  `PaperLib.IsLocalRing.isPrimitiveRoot_rootsOfUnityResidue_iff`,
  `PaperLib.IsLocalRing.residue_coe_eq_one_iff_sub_one_mem_maximalIdeal`,
  `PaperLib.IsLocalRing.eq_one_of_isOfFinOrder_of_residue_eq_one`,
  `PaperLib.IsLocalRing.eq_one_of_isOfFinOrder_of_sub_one_mem_maximalIdeal`,
  `PaperLib.IsLocalRing.mem_pPowerRootsOfUnity_of_isOfFinOrder_of_residue_eq_one`,
  `PaperLib.IsLocalRing.exists_pow_prime_pow_eq_one_of_isOfFinOrder_of_sub_one_mem_maximalIdeal`,
  `PaperLib.IsLocalRing.exists_ne_one_mem_pPowerRootsOfUnity_zmod_nine`: local primitivity
  reflection, principal-unit torsion dichotomy, and `ZMod 9` witness.
* `PaperLib.HenselianLocalRing.primitiveRootLift_pow`,
  `PaperLib.HenselianLocalRing.residue_primitiveRootLift`,
  `PaperLib.HenselianLocalRing.isPrimitiveRoot_primitiveRootLift`,
  `PaperLib.HenselianLocalRing.eq_primitiveRootLift_of_pow_eq_one`,
  `PaperLib.HenselianLocalRing.existsUnique_pow_eq_one_and_residue_eq_of_isPrimitiveRoot`,
  `PaperLib.HenselianLocalRing.pPowerRootsOfUnityMap_residue_bijective`,
  `PaperLib.HenselianLocalRing.primitiveRootLift_neg_one_zmod_nine`: unique Henselian lifting of
  primitive roots and `p`-power towers.
* `PaperLib.IsOfFinOrder.sq_eq_one_of_two_dvd_sub_one`,
  `PaperLib.IsOfFinOrder.eq_one_of_odd_orderOf_of_two_dvd_sub_one`,
  `PaperLib.TwoSidedIdeal.mem_span_natCast_iff_dvd`,
  `PaperLib.Units.congruenceKernel_pow_eq_bot`,
  `PaperLib.Units.congruenceKernel_pow_eq_bot_of_finite`,
  `PaperLib.Units.map_comp_subtype_injective_of_pow_dvd`,
  `PaperLib.Units.natCard_dvd_natCard_of_pow_dvd`,
  `PaperLib.Units.map_mkRingHom_twoSidedIdeal_span_injective`,
  `PaperLib.Units.natCard_dvd_natCard_quotient_twoSidedIdeal_span`,
  `PaperLib.Units.map_quotientMk_ideal_span_injective`,
  `PaperLib.Units.natCard_dvd_natCard_quotient_ideal_span`,
  `PaperLib.Units.sq_eq_one_of_mem_congruenceKernel_two`,
  `PaperLib.Units.mul_comm_of_mem_congruenceKernel_two`: sharp dyadic Minkowski–Serre congruence
  rigidity over associative and commutative rings.
* `PaperLib.Matrix.isLeftRegular_natCast_int`, `PaperLib.Matrix.eq_zero_of_forall_pow_dvd_int`,
  `PaperLib.Matrix.two_dvd_neg_one_sub_one_int`, `PaperLib.Matrix.neg_one_ne_one_int`,
  `PaperLib.Matrix.orderOf_neg_one_int`, `PaperLib.Units.map_mapMatrix_zmod_pow_injective`,
  `PaperLib.Units.natCard_dvd_natCard_matrix_zmod_pow`,
  `PaperLib.Units.mem_diagSignSubgroup_of_eq_diagonal`,
  `PaperLib.Units.sq_eq_one_of_mem_diagSignSubgroup`, `PaperLib.Units.natCard_diagSignSubgroup`,
  `PaperLib.Units.congruenceKernel_diagSignSubgroup_two`,
  `PaperLib.Units.natCard_congruenceKernel_diagSignSubgroup_two`,
  `PaperLib.Units.congruenceKernel_diagSignSubgroup_four`: sharpness on integer matrices and the
  diagonal sign subgroup.

## References

* H. Minkowski, *Zur Theorie der positiven quadratischen Formen* (1887), Journal für die reine und
  angewandte Mathematik 101, 196–202.
* J.-P. Serre, *Rigidité du foncteur de Jacobi d'échelon n ≥ 3* (1961), Séminaire Henri Cartan 13,
  Exposé 17, Appendix.
* [J.-P. Serre, *Corps locaux*][serre1968] (1968), Publications de l'Université de Nancago VIII, Ch.
  II, §4, MR354618.
* [N. M. Katz and B. Mazur, *Arithmetic moduli of elliptic curves*][katz_mazur] (1985), Annals of
  Mathematics Studies 108, Ch. 2, §2.7, doi:10.1515/9781400881710, ISBN 0-691-08349-5, MR772569.

## Tags

local ring, Henselian local ring, roots of unity, congruence kernel, Minkowski-Serre lemma
-/

public section

open TauCeti IsLocalRing

namespace PaperLib

/-- If `(n : R)` is a unit in a nontrivial semiring `R`, then `n ≠ 0`. -/
theorem neZero_of_isUnit_natCast {R : Type*} [Semiring R] [Nontrivial R] {n : ℕ}
    (hn : IsUnit (n : R)) : NeZero n :=
  ⟨by rintro rfl; simp only [Nat.cast_zero] at hn; exact not_isUnit_zero hn⟩

/-! ### 1. Local primitivity reflection and principal-unit torsion dichotomy -/

namespace IsPrimitiveRoot

/-- If a monoid homomorphism `f : M →* N` maps an `n`-th root of unity `ζ : M` to a primitive
`n`-th root of unity in `N`, then `ζ` is a primitive `n`-th root of unity in `M`. -/
theorem of_map {M N : Type*} [CommMonoid M] [CommMonoid N] (f : M →* N) {n : ℕ} {ζ : M}
    (hζ : ζ ^ n = 1) (hf : IsPrimitiveRoot (f ζ) n) : IsPrimitiveRoot ζ n := by
  refine ⟨hζ, fun l hl ↦ hf.dvd_of_pow_eq_one l ?_⟩
  rw [← map_pow, hl, map_one]

section LocalRing

variable {R : Type*} [CommRing R] [_root_.IsLocalRing R]

/-- Over a local commutative ring `R`, an `n`-th root of unity `ζ : R` whose residue is primitive
is itself a primitive `n`-th root of unity in `R`. -/
theorem of_map_residue {n : ℕ} {ζ : R} (hζ : ζ ^ n = 1)
    (hres : IsPrimitiveRoot (residue R ζ) n) : IsPrimitiveRoot ζ n :=
  of_map (residue R).toMonoidHom hζ hres

end LocalRing

end IsPrimitiveRoot

namespace IsLocalRing

section LocalRing

variable {R : Type*} [CommRing R] [_root_.IsLocalRing R]

/-- Over a local commutative ring `R` with `IsUnit (n : R)`, an `n`-th root of unity `ζ : R` has
primitive residue if and only if `ζ` is primitive in `R`. -/
theorem isPrimitiveRoot_residue_iff_of_pow_eq_one {n : ℕ} (hn : IsUnit (n : R)) {ζ : R}
    (hζ : ζ ^ n = 1) : IsPrimitiveRoot (residue R ζ) n ↔ IsPrimitiveRoot ζ n :=
  ⟨IsPrimitiveRoot.of_map_residue hζ, _root_.IsPrimitiveRoot.map_residue hn⟩

/-- For `ζ : rootsOfUnity n R` with `IsUnit (n : R)`, `rootsOfUnityResidue n ζ` is primitive in
`(ResidueField R)ˣ` if and only if `ζ` is primitive in `Rˣ`. -/
theorem isPrimitiveRoot_rootsOfUnityResidue_iff {n : ℕ} (hn : IsUnit (n : R))
    (ζ : rootsOfUnity n R) :
    IsPrimitiveRoot (rootsOfUnityResidue n ζ : (ResidueField R)ˣ) n ↔
      IsPrimitiveRoot (ζ : Rˣ) n := by
  have hpow : ((ζ : Rˣ) : R) ^ n = 1 := (mem_rootsOfUnity' n _).mp ζ.2
  rw [← _root_.IsPrimitiveRoot.coe_units_iff, coe_rootsOfUnityResidue,
    isPrimitiveRoot_residue_iff_of_pow_eq_one hn hpow, _root_.IsPrimitiveRoot.coe_units_iff]

/-- An element `x : R` of a local commutative ring `R` has residue `1` in `ResidueField R` if and
only if `x - 1` belongs to `maximalIdeal R`. -/
theorem residue_eq_one_iff_sub_one_mem_maximalIdeal (x : R) :
    residue R x = 1 ↔ x - 1 ∈ maximalIdeal R := by
  rw [← residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]

/-- A unit `u : Rˣ` of a local commutative ring `R` has residue `1` in `ResidueField R` if and only
if `(u : R) - 1` belongs to `maximalIdeal R`. -/
theorem residue_coe_eq_one_iff_sub_one_mem_maximalIdeal (u : Rˣ) :
    residue R (u : R) = 1 ↔ (u : R) - 1 ∈ maximalIdeal R :=
  residue_eq_one_iff_sub_one_mem_maximalIdeal (u : R)

/-- Over a local commutative ring `R` with `[CharZero (ResidueField R)]`, every finite-order unit
`u : Rˣ` satisfying `residue R u = 1` equals `1`. -/
theorem eq_one_of_isOfFinOrder_of_residue_eq_one [CharZero (ResidueField R)] {u : Rˣ}
    (hfin : IsOfFinOrder u) (hres : residue R (u : R) = 1) : u = 1 := by
  have hd_unit : IsUnit ((orderOf u : ℕ) : R) := by
    rw [← residue_ne_zero_iff_isUnit, map_natCast]
    exact Nat.cast_ne_zero.mpr hfin.orderOf_pos.ne'
  have hu_pow : (u : R) ^ orderOf u = 1 := by
    rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  exact Units.ext
    (eq_of_residue_eq_of_pow_eq_one hd_unit hu_pow (one_pow _) (hres.trans (map_one _).symm))

/-- Over a local commutative ring `R` with `[CharZero (ResidueField R)]`, every finite-order
element `x : R` with `x - 1 ∈ maximalIdeal R` equals `1`. -/
theorem eq_one_of_isOfFinOrder_of_sub_one_mem_maximalIdeal [CharZero (ResidueField R)] {x : R}
    (hfin : IsOfFinOrder x) (hmem : x - 1 ∈ maximalIdeal R) : x = 1 := by
  obtain ⟨u, rfl⟩ := hfin.isUnit
  exact congrArg Units.val (eq_one_of_isOfFinOrder_of_residue_eq_one
    (Units.isOfFinOrder_val.mp hfin) ((residue_coe_eq_one_iff_sub_one_mem_maximalIdeal u).mpr hmem))

/-- Over a local commutative ring `R` with `[CharP (ResidueField R) p]` (`p` prime), every
finite-order unit `u : Rˣ` with `residue R u = 1` lies in `pPowerRootsOfUnity p R`. -/
theorem mem_pPowerRootsOfUnity_of_isOfFinOrder_of_residue_eq_one {p : ℕ} [Fact p.Prime]
    [CharP (ResidueField R) p] {u : Rˣ} (hfin : IsOfFinOrder u)
    (hres : residue R (u : R) = 1) : u ∈ pPowerRootsOfUnity p R := by
  set d := orderOf u
  set k := d.factorization p
  set m := d / p ^ k
  have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl Fact.out hfin.orderOf_pos.ne'
  have hm_unit : IsUnit (m : R) := by
    rw [← residue_ne_zero_iff_isUnit, map_natCast]
    exact fun hm0 ↦ hpm ((CharP.cast_eq_zero_iff (ResidueField R) p m).mp hm0)
  have hv_pow : ((u ^ p ^ k : Rˣ) : R) ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, Nat.ordProj_mul_ordCompl_eq_self d p,
      pow_orderOf_eq_one, Units.val_one]
  have hv_res : residue R ((u ^ p ^ k : Rˣ) : R) = residue R (1 : R) := by
    rw [Units.val_pow_eq_pow_val, map_pow, hres, one_pow, map_one]
  have hv_eq : u ^ p ^ k = 1 :=
    Units.ext (eq_of_residue_eq_of_pow_eq_one hm_unit hv_pow (one_pow m) hv_res)
  exact (mem_pPowerRootsOfUnity_iff p R u).mpr ⟨k, hv_eq⟩

/-- Over a local commutative ring `R` with `[CharP (ResidueField R) p]` (`p` prime), every
finite-order `x : R` with `x - 1 ∈ maximalIdeal R` satisfies `∃ k, x ^ p ^ k = 1`. -/
theorem exists_pow_prime_pow_eq_one_of_isOfFinOrder_of_sub_one_mem_maximalIdeal {p : ℕ}
    [Fact p.Prime] [CharP (ResidueField R) p] {x : R} (hfin : IsOfFinOrder x)
    (hmem : x - 1 ∈ maximalIdeal R) : ∃ k : ℕ, x ^ p ^ k = 1 := by
  obtain ⟨u, rfl⟩ := hfin.isUnit
  obtain ⟨k, hk⟩ := (mem_pPowerRootsOfUnity_iff p R u).mp
    (mem_pPowerRootsOfUnity_of_isOfFinOrder_of_residue_eq_one (Units.isOfFinOrder_val.mp hfin)
      ((residue_coe_eq_one_iff_sub_one_mem_maximalIdeal u).mpr hmem))
  exact ⟨k, by rw [← Units.val_pow_eq_pow_val, hk, Units.val_one]⟩

end LocalRing

end IsLocalRing

/-! ### 2. Unique Henselian lifting of primitive roots and primary towers -/

namespace HenselianLocalRing

section Henselian

variable {R : Type*} [CommRing R] [_root_.HenselianLocalRing R]

/-- The canonical Henselian lift in `R` of a primitive `n`-th root of unity `ζbar` in
`ResidueField R` when `n` is invertible in `R`. -/
noncomputable def primitiveRootLift {n : ℕ} (hn : IsUnit (n : R))
    {ζbar : ResidueField R} (hζbar : IsPrimitiveRoot ζbar n) : R :=
  have := neZero_of_isUnit_natCast hn
  (((rootsOfUnityEquivResidueField hn).symm
    (rootsOfUnity.mkOfPowEq ζbar hζbar.pow_eq_one) : Rˣ) : R)

/-- Definitional formula for `PaperLib.HenselianLocalRing.primitiveRootLift` via
`rootsOfUnityEquivResidueField`. -/
theorem primitiveRootLift_def {n : ℕ} (hn : IsUnit (n : R)) {ζbar : ResidueField R}
    (hζbar : IsPrimitiveRoot ζbar n) :
    have : NeZero n := neZero_of_isUnit_natCast hn
    primitiveRootLift hn hζbar =
      (((rootsOfUnityEquivResidueField hn).symm
        (rootsOfUnity.mkOfPowEq ζbar hζbar.pow_eq_one) : Rˣ) : R) := by
  rfl

/-- The Henselian lift `PaperLib.HenselianLocalRing.primitiveRootLift hn hζbar` is an `n`-th root
of unity in `R`. -/
@[simp, grind =]
theorem primitiveRootLift_pow {n : ℕ} (hn : IsUnit (n : R)) {ζbar : ResidueField R}
    (hζbar : IsPrimitiveRoot ζbar n) :
    (primitiveRootLift hn hζbar) ^ n = 1 := by
  have := neZero_of_isUnit_natCast hn
  exact (mem_rootsOfUnity' n _).mp
    ((rootsOfUnityEquivResidueField hn).symm
      (rootsOfUnity.mkOfPowEq ζbar hζbar.pow_eq_one)).2

/-- Reduction modulo `maximalIdeal R` sends `PaperLib.HenselianLocalRing.primitiveRootLift hn hζbar`
to `ζbar`. -/
@[simp, grind =]
theorem residue_primitiveRootLift {n : ℕ} (hn : IsUnit (n : R)) {ζbar : ResidueField R}
    (hζbar : IsPrimitiveRoot ζbar n) :
    residue R (primitiveRootLift hn hζbar) = ζbar := by
  have := neZero_of_isUnit_natCast hn
  have h := coe_rootsOfUnityEquivResidueField hn
    ((rootsOfUnityEquivResidueField hn).symm (rootsOfUnity.mkOfPowEq ζbar hζbar.pow_eq_one))
  rwa [MulEquiv.apply_symm_apply, eq_comm] at h

/-- The Henselian lift `PaperLib.HenselianLocalRing.primitiveRootLift hn hζbar` is a primitive
`n`-th root of unity in `R`. -/
theorem isPrimitiveRoot_primitiveRootLift {n : ℕ} (hn : IsUnit (n : R))
    {ζbar : ResidueField R} (hζbar : IsPrimitiveRoot ζbar n) :
    IsPrimitiveRoot (primitiveRootLift hn hζbar) n :=
  IsPrimitiveRoot.of_map_residue (primitiveRootLift_pow hn hζbar)
    (by rwa [residue_primitiveRootLift])

/-- Uniqueness of `PaperLib.HenselianLocalRing.primitiveRootLift`: any `n`-th root of unity `ζ : R`
with residue `ζbar` equals `primitiveRootLift hn hζbar`. -/
theorem eq_primitiveRootLift_of_pow_eq_one {n : ℕ} (hn : IsUnit (n : R))
    {ζbar : ResidueField R} (hζbar : IsPrimitiveRoot ζbar n) {ζ : R} (hζ : ζ ^ n = 1)
    (hres : residue R ζ = ζbar) :
    ζ = primitiveRootLift hn hζbar :=
  eq_of_residue_eq_of_pow_eq_one hn hζ (primitiveRootLift_pow hn hζbar)
    (by rw [hres, residue_primitiveRootLift])

/-- Over a Henselian local ring `R` with `IsUnit (n : R)`, every primitive `n`-th root `ζbar` in
`ResidueField R` lifts uniquely to `ζ : R` with `ζ ^ n = 1` and `residue R ζ = ζbar`. -/
theorem existsUnique_pow_eq_one_and_residue_eq_of_isPrimitiveRoot {n : ℕ} (hn : IsUnit (n : R))
    {ζbar : ResidueField R} (hζbar : IsPrimitiveRoot ζbar n) :
    ∃! ζ : R, ζ ^ n = 1 ∧ residue R ζ = ζbar :=
  ⟨primitiveRootLift hn hζbar,
    ⟨primitiveRootLift_pow hn hζbar, residue_primitiveRootLift hn hζbar⟩,
    fun _ ⟨hpow, hres⟩ ↦ eq_primitiveRootLift_of_pow_eq_one hn hζbar hpow hres⟩

/-- Over a Henselian local domain `R` in which `n` is invertible, reduction modulo the maximal ideal
induces an equivalence between `primitiveRoots n R` and `primitiveRoots n (ResidueField R)`. -/
noncomputable def primitiveRootsResidueEquiv [IsDomain R] {n : ℕ} (hn : IsUnit (n : R)) :
    primitiveRoots n R ≃ primitiveRoots n (ResidueField R) where
  toFun ζ := ⟨residue R ζ.1, by
    have hn_pos : 0 < n := (neZero_of_isUnit_natCast hn).pos
    exact (mem_primitiveRoots hn_pos).mpr
      ((isPrimitiveRoot_of_mem_primitiveRoots ζ.2).map_residue hn)⟩
  invFun ζbar :=
    ⟨primitiveRootLift hn (isPrimitiveRoot_of_mem_primitiveRoots ζbar.2), by
      have hn_pos : 0 < n := (neZero_of_isUnit_natCast hn).pos
      exact (mem_primitiveRoots hn_pos).mpr
        (isPrimitiveRoot_primitiveRootLift hn
          (isPrimitiveRoot_of_mem_primitiveRoots ζbar.2))⟩
  left_inv ζ := Subtype.ext <| (eq_primitiveRootLift_of_pow_eq_one hn
    ((isPrimitiveRoot_of_mem_primitiveRoots ζ.2).map_residue hn)
    (isPrimitiveRoot_of_mem_primitiveRoots ζ.2).pow_eq_one rfl).symm
  right_inv ζbar := Subtype.ext <| residue_primitiveRootLift hn
    (isPrimitiveRoot_of_mem_primitiveRoots ζbar.2)

/-- Applying `PaperLib.HenselianLocalRing.primitiveRootsResidueEquiv` reduces the primitive root
modulo the maximal ideal. -/
@[simp, grind =]
theorem coe_primitiveRootsResidueEquiv_apply [IsDomain R] {n : ℕ} (hn : IsUnit (n : R))
    (ζ : primitiveRoots n R) :
    (primitiveRootsResidueEquiv hn ζ : ResidueField R) = residue R (ζ : R) := by
  rfl

/-- Applying `residue R` to `(PaperLib.HenselianLocalRing.primitiveRootsResidueEquiv hn).symm ζbar`
recovers `ζbar`. -/
@[simp, grind =]
theorem residue_coe_primitiveRootsResidueEquiv_symm [IsDomain R] {n : ℕ} (hn : IsUnit (n : R))
    (ζbar : primitiveRoots n (ResidueField R)) :
    residue R ((primitiveRootsResidueEquiv hn).symm ζbar : R) = (ζbar : ResidueField R) :=
  residue_primitiveRootLift hn (isPrimitiveRoot_of_mem_primitiveRoots ζbar.2)

/-- Over a Henselian local ring `R` with `IsUnit (p : R)`, the reduction homomorphism
`pPowerRootsOfUnityMap p (residue R).toMonoidHom` is bijective. -/
theorem pPowerRootsOfUnityMap_residue_bijective {p : ℕ} (hp : IsUnit (p : R)) :
    Function.Bijective (pPowerRootsOfUnityMap p (residue R).toMonoidHom) := by
  constructor
  · refine (injective_iff_map_eq_one _).mpr fun x hx ↦ ?_
    obtain ⟨k, hk⟩ := (mem_pPowerRootsOfUnity_iff p R x.1).mp x.2
    have hpk : IsUnit ((p ^ k : ℕ) : R) := by rw [Nat.cast_pow]; exact hp.pow k
    have hx_pow : ((x.1 : Rˣ) : R) ^ p ^ k = 1 := by
      rw [← Units.val_pow_eq_pow_val, hk, Units.val_one]
    have hx_res : residue R ((x.1 : Rˣ) : R) = residue R (1 : R) := by
      simpa using congrArg (fun y : pPowerRootsOfUnity p (ResidueField R) ↦
        ((y : (ResidueField R)ˣ) : ResidueField R)) hx
    exact Subtype.ext (Units.ext (eq_of_residue_eq_of_pow_eq_one hpk hx_pow (one_pow _) hx_res))
  · intro y
    obtain ⟨k, hk⟩ := (mem_pPowerRootsOfUnity_iff p (ResidueField R) y.1).mp y.2
    obtain ⟨u, hu⟩ := rootsOfUnityResidue_surjective (R := R) ⟨y.1, (mem_rootsOfUnity _ _).mpr hk⟩
    refine ⟨⟨u.1, (mem_pPowerRootsOfUnity_iff p R u.1).mpr ⟨k, (mem_rootsOfUnity _ _).mp u.2⟩⟩,
      Subtype.ext (Units.ext ?_)⟩
    simpa using congrArg (fun z : rootsOfUnity (p ^ k) (ResidueField R) ↦
      ((z : (ResidueField R)ˣ) : ResidueField R)) hu

/-- Multiplicative isomorphism `pPowerRootsOfUnity p R ≃* pPowerRootsOfUnity p (ResidueField R)`
over a Henselian local ring `R` when `IsUnit (p : R)`. -/
noncomputable def pPowerRootsOfUnityEquivResidueField {p : ℕ} (hp : IsUnit (p : R)) :
    pPowerRootsOfUnity p R ≃* pPowerRootsOfUnity p (ResidueField R) :=
  MulEquiv.ofBijective (pPowerRootsOfUnityMap p (residue R).toMonoidHom)
    (pPowerRootsOfUnityMap_residue_bijective hp)

/-- Definitional characterization of
`PaperLib.HenselianLocalRing.pPowerRootsOfUnityEquivResidueField`. -/
theorem pPowerRootsOfUnityEquivResidueField_def {p : ℕ} (hp : IsUnit (p : R)) :
    (pPowerRootsOfUnityEquivResidueField hp).toMonoidHom =
      pPowerRootsOfUnityMap p (residue R).toMonoidHom := by
  rfl

/-- Applying `PaperLib.HenselianLocalRing.pPowerRootsOfUnityEquivResidueField` reduces the
underlying ring element modulo the maximal ideal. -/
@[simp, grind =]
theorem coe_pPowerRootsOfUnityEquivResidueField_apply {p : ℕ} (hp : IsUnit (p : R))
    (ζ : pPowerRootsOfUnity p R) :
    (((pPowerRootsOfUnityEquivResidueField hp ζ : pPowerRootsOfUnity p (ResidueField R)) :
      (ResidueField R)ˣ) : ResidueField R) =
      residue R (((ζ : pPowerRootsOfUnity p R) : Rˣ) : R) := by
  simp [pPowerRootsOfUnityEquivResidueField]

/-- Applying `residue R` to
`(PaperLib.HenselianLocalRing.pPowerRootsOfUnityEquivResidueField hp).symm ζbar` recovers the
underlying residue-field element of `ζbar`. -/
@[simp, grind =]
theorem residue_coe_pPowerRootsOfUnityEquivResidueField_symm {p : ℕ} (hp : IsUnit (p : R))
    (ζbar : pPowerRootsOfUnity p (ResidueField R)) :
    residue R ((((pPowerRootsOfUnityEquivResidueField hp).symm ζbar : pPowerRootsOfUnity p R) :
      Rˣ) : R) = (((ζbar : pPowerRootsOfUnity p (ResidueField R)) : (ResidueField R)ˣ) :
        ResidueField R) := by
  have h := coe_pPowerRootsOfUnityEquivResidueField_apply hp
    ((pPowerRootsOfUnityEquivResidueField hp).symm ζbar)
  rwa [MulEquiv.apply_symm_apply, eq_comm] at h

end Henselian

end HenselianLocalRing

/-! ### 3. Dyadic Minkowski–Serre congruence rigidity over associative rings -/

namespace IsOfFinOrder

section AssociativeRing

variable {A : Type*} [Ring A]

/-- Over an associative ring `A` where `2` is left-regular and `2`-adically separated, every
finite-order `a : A` satisfying `(2 : A) ∣ a - 1` satisfies `a ^ 2 = 1`. -/
theorem sq_eq_one_of_two_dvd_sub_one (hreg : IsLeftRegular (2 : A))
    (hsep : ∀ x : A, (∀ j : ℕ, (2 : A) ^ j ∣ x) → x = 0) {a : A} (ha : IsOfFinOrder a)
    (hdvd : (2 : A) ∣ a - 1) : a ^ 2 = 1 := by
  obtain ⟨c, hc⟩ := hdvd
  have ha_eq : a = 1 + (2 : A) * c := eq_add_of_sub_eq' hc
  have hdvd4 : (2 : A) ^ 2 ∣ a ^ 2 - 1 := by
    refine ⟨c + c * c, ?_⟩
    rw [ha_eq]
    noncomm_ring
  have ha2_fin : IsOfFinOrder (a ^ 2) := by
    rw [isOfFinOrder_iff_pow_eq_one] at ha ⊢
    obtain ⟨m, hm_pos, hm⟩ := ha
    exact ⟨m, hm_pos, by rw [← pow_mul, mul_comm, pow_mul, hm, one_pow]⟩
  exact eq_one_of_isOfFinOrder_of_pow_dvd_sub_one Nat.prime_two hreg hsep
    (by norm_num : 3 ≤ 2 ^ 2) ha2_fin hdvd4

/-- Over an associative ring `A` where `2` is left-regular and `2`-adically separated, every
finite-order `a : A` of odd `orderOf a` satisfying `(2 : A) ∣ a - 1` equals `1`. -/
theorem eq_one_of_odd_orderOf_of_two_dvd_sub_one (hreg : IsLeftRegular (2 : A))
    (hsep : ∀ x : A, (∀ j : ℕ, (2 : A) ^ j ∣ x) → x = 0) {a : A} (ha : IsOfFinOrder a)
    (hodd : Odd (orderOf a)) (hdvd : (2 : A) ∣ a - 1) : a = 1 := by
  have hsq : a ^ 2 = 1 := sq_eq_one_of_two_dvd_sub_one hreg hsep ha hdvd
  obtain ⟨r, hr⟩ := hodd
  calc a = (a ^ 2) ^ r * a := by rw [hsq, one_pow, one_mul]
    _ = a ^ (2 * r + 1) := by rw [← pow_mul, pow_succ]
    _ = a ^ orderOf a := by rw [hr]
    _ = 1 := pow_orderOf_eq_one a

end AssociativeRing

end IsOfFinOrder

namespace TwoSidedIdeal

/-- In any associative unital ring `A`, membership in the two-sided ideal generated by `(m : A)` is
equivalent to divisibility by `(m : A)` because `(m : A)` is central in `A`. -/
theorem mem_span_natCast_iff_dvd {A : Type*} [Ring A] (m : ℕ) (x : A) :
    x ∈ _root_.TwoSidedIdeal.span {(m : A)} ↔ (m : A) ∣ x := by
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ _root_.TwoSidedIdeal.mul_mem_right _ _ c
    (_root_.TwoSidedIdeal.subset_span (Set.mem_singleton _))⟩
  let H : AddSubgroup A :=
    { carrier := {z : A | (m : A) ∣ z}
      add_mem' := fun ha hb ↦ dvd_add ha hb
      zero_mem' := dvd_zero (m : A)
      neg_mem' := fun ha ↦ ha.neg_right }
  refine (TauCeti.TwoSidedIdeal.coe_span_subset_addSubgroup_iff (H := H).mpr ?_) hx
  rintro a _ ⟨rfl⟩ b
  exact ⟨a * b, by rw [← Nat.cast_comm m a, mul_assoc]⟩

end TwoSidedIdeal

namespace Units

section AssociativeRing

variable {A : Type*} [Ring A]

/-- The mod-`m` congruence kernel `G(m) = {g ∈ G | (m : A) ∣ (g : A) - 1}` of a subgroup
`G : Subgroup Aˣ` of the unit group of an associative unital ring `A`. -/
def congruenceKernel (G : Subgroup Aˣ) (m : ℕ) : Subgroup G where
  carrier := {g : G | (m : A) ∣ ((g : Aˣ) : A) - 1}
  one_mem' := by simp
  mul_mem' {g h} := fun ⟨c, hc⟩ ⟨d, hd⟩ ↦ ⟨c * ((h : Aˣ) : A) + d, by
    simp only [Subgroup.coe_mul, Units.val_mul]
    rw [show ((g : Aˣ) : A) * ((h : Aˣ) : A) - 1 =
      (((g : Aˣ) : A) - 1) * ((h : Aˣ) : A) + (((h : Aˣ) : A) - 1) by
        rw [sub_mul, one_mul, sub_add_sub_cancel], hc, hd, mul_assoc, mul_add]⟩
  inv_mem' {g} := fun ⟨c, hc⟩ ↦ ⟨-(c * (((g⁻¹ : G) : Aˣ) : A)), by
    have hmul : ((g : Aˣ) : A) * (((g⁻¹ : G) : Aˣ) : A) = 1 := by
      rw [Subgroup.coe_inv, Units.mul_inv]
    rw [show (((g⁻¹ : G) : Aˣ) : A) - 1 =
      -((((g : Aˣ) : A) - 1) * (((g⁻¹ : G) : Aˣ) : A)) by
        rw [sub_mul, hmul, one_mul, neg_sub], hc, mul_assoc, mul_neg]⟩

/-- Carrier definition of `PaperLib.Units.congruenceKernel G m`. -/
theorem congruenceKernel_def (G : Subgroup Aˣ) (m : ℕ) :
    (congruenceKernel G m : Set G) = {g : G | (m : A) ∣ ((g : Aˣ) : A) - 1} := by
  rfl

/-- An element `g : G` belongs to `PaperLib.Units.congruenceKernel G m` if and only if `(m : A)`
divides `((g : Aˣ) : A) - 1` in `A`. -/
@[simp, grind =]
theorem mem_congruenceKernel_iff {G : Subgroup Aˣ} {m : ℕ} {g : G} :
    g ∈ congruenceKernel G m ↔ (m : A) ∣ ((g : Aˣ) : A) - 1 :=
  Iff.rfl

/-- The congruence kernel `PaperLib.Units.congruenceKernel G m` is a normal subgroup of `G`, since
`(m : A)` is central in `A`. -/
instance instNormalCongruenceKernel (G : Subgroup Aˣ) (m : ℕ) :
    (congruenceKernel G m).Normal where
  conj_mem g hg u := by
    rw [mem_congruenceKernel_iff] at hg ⊢
    obtain ⟨c, hc⟩ := hg
    refine ⟨((u : Aˣ) : A) * c * (((u⁻¹ : G) : Aˣ) : A), ?_⟩
    have hu : ((u : Aˣ) : A) * (((u⁻¹ : G) : Aˣ) : A) = 1 := by
      rw [Subgroup.coe_inv, Units.mul_inv]
    calc (((u * g * u⁻¹ : G) : Aˣ) : A) - 1
        = ((u : Aˣ) : A) * (((g : Aˣ) : A) - 1) * (((u⁻¹ : G) : Aˣ) : A) := by
          simp only [Subgroup.coe_mul, Units.val_mul]
          rw [mul_sub, mul_one, sub_mul, hu]
      _ = ((u : Aˣ) : A) * ((m : A) * c) * (((u⁻¹ : G) : Aˣ) : A) := by rw [hc]
      _ = (m : A) * (((u : Aˣ) : A) * c * (((u⁻¹ : G) : Aˣ) : A)) := by
          rw [← mul_assoc ((u : Aˣ) : A), ← Nat.cast_comm m ((u : Aˣ) : A),
            mul_assoc (m : A), mul_assoc (m : A)]

/-- For any torsion subgroup `G : Subgroup Aˣ` and prime power `3 ≤ p ^ k` with `p` left-regular
and `p`-adically separated in `A`, `PaperLib.Units.congruenceKernel G (p ^ k) = ⊥`. -/
theorem congruenceKernel_pow_eq_bot {G : Subgroup Aˣ} (hfin : ∀ g : G, IsOfFinOrder g) {p : ℕ}
    (hp : p.Prime) (hreg : IsLeftRegular (p : A))
    (hsep : ∀ x : A, (∀ j : ℕ, (p : A) ^ j ∣ x) → x = 0) {k : ℕ} (hk : 3 ≤ p ^ k) :
    congruenceKernel G (p ^ k) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ ?_
  rw [mem_congruenceKernel_iff, Nat.cast_pow] at hg
  exact Subtype.ext (Units.ext
    (eq_one_of_isOfFinOrder_of_pow_dvd_sub_one hp hreg hsep hk
      (Units.isOfFinOrder_val.mpr (Submonoid.isOfFinOrder_coe.mpr (hfin g))) hg))

/-- For any finite subgroup `G : Subgroup Aˣ` and prime power `3 ≤ p ^ k` with `p` left-regular
and `p`-adically separated in `A`, `PaperLib.Units.congruenceKernel G (p ^ k) = ⊥`. -/
theorem congruenceKernel_pow_eq_bot_of_finite {G : Subgroup Aˣ} [Finite G] {p : ℕ} (hp : p.Prime)
    (hreg : IsLeftRegular (p : A))
    (hsep : ∀ x : A, (∀ j : ℕ, (p : A) ^ j ∣ x) → x = 0) {k : ℕ} (hk : 3 ≤ p ^ k) :
    congruenceKernel G (p ^ k) = ⊥ :=
  congruenceKernel_pow_eq_bot isOfFinOrder_of_finite hp hreg hsep hk

/-- Under Serre's congruence hypotheses with `3 ≤ p ^ k`, any `φ : A →+* B` whose kernel is
divisible by `(p ^ k : A)` induces an injective map `G →* Bˣ` on torsion `G : Subgroup Aˣ`. -/
theorem map_comp_subtype_injective_of_pow_dvd {B : Type*} [Ring B] {G : Subgroup Aˣ}
    (hfin : ∀ g : G, IsOfFinOrder g) {p : ℕ} (hp : p.Prime) (hreg : IsLeftRegular (p : A))
    (hsep : ∀ x : A, (∀ j : ℕ, (p : A) ^ j ∣ x) → x = 0) {k : ℕ} (hk : 3 ≤ p ^ k)
    (φ : A →+* B) (hφ : ∀ x : A, φ x = 0 → ((p ^ k : ℕ) : A) ∣ x) :
    Function.Injective ((Units.map φ.toMonoidHom).comp G.subtype) := by
  refine (injective_iff_map_eq_one ((Units.map φ.toMonoidHom).comp G.subtype)).mpr fun g hg ↦ ?_
  have hφg : φ (((g : Aˣ) : A) - 1) = 0 := by
    have hval : φ ((g : Aˣ) : A) = 1 := congrArg Units.val hg
    rw [map_sub, map_one, hval, sub_self]
  have hdvd : (p : A) ^ k ∣ ((g : Aˣ) : A) - 1 := by
    simpa only [Nat.cast_pow] using hφ _ hφg
  exact Subtype.ext (Units.ext
    (eq_one_of_isOfFinOrder_of_pow_dvd_sub_one hp hreg hsep hk
      (Units.isOfFinOrder_val.mpr (Submonoid.isOfFinOrder_coe.mpr (hfin g))) hdvd))

/-- Under Serre's congruence hypotheses with `3 ≤ p ^ k`, `Nat.card G ∣ Nat.card Bˣ` for any
finite `G : Subgroup Aˣ` and `φ : A →+* B` with kernel divisible by `(p ^ k : A)`. -/
theorem natCard_dvd_natCard_of_pow_dvd {B : Type*} [Ring B] {G : Subgroup Aˣ} [Finite G]
    {p : ℕ} (hp : p.Prime) (hreg : IsLeftRegular (p : A))
    (hsep : ∀ x : A, (∀ j : ℕ, (p : A) ^ j ∣ x) → x = 0) {k : ℕ} (hk : 3 ≤ p ^ k)
    (φ : A →+* B) (hφ : ∀ x : A, φ x = 0 → ((p ^ k : ℕ) : A) ∣ x) :
    Nat.card G ∣ Nat.card Bˣ :=
  Subgroup.card_dvd_of_injective ((Units.map φ.toMonoidHom).comp G.subtype)
    (map_comp_subtype_injective_of_pow_dvd isOfFinOrder_of_finite hp hreg hsep hk φ hφ)

/-- Under Serre's congruence hypotheses with `3 ≤ p ^ k`, reduction modulo
`TwoSidedIdeal.span {((p ^ k : ℕ) : A)}` is injective on torsion `G : Subgroup Aˣ`. -/
theorem map_mkRingHom_twoSidedIdeal_span_injective {G : Subgroup Aˣ}
    (hfin : ∀ g : G, IsOfFinOrder g) {p : ℕ} (hp : p.Prime) (hreg : IsLeftRegular (p : A))
    (hsep : ∀ x : A, (∀ j : ℕ, (p : A) ^ j ∣ x) → x = 0) {k : ℕ} (hk : 3 ≤ p ^ k) :
    Function.Injective ((Units.map
      (_root_.TwoSidedIdeal.Quotient.mkRingHom
        (_root_.TwoSidedIdeal.span {((p ^ k : ℕ) : A)})).toMonoidHom).comp G.subtype) := by
  refine map_comp_subtype_injective_of_pow_dvd hfin hp hreg hsep hk _ fun x hx ↦ ?_
  rwa [_root_.TwoSidedIdeal.Quotient.coe_mkRingHom,
    _root_.TwoSidedIdeal.Quotient.eq_zero_iff_mem,
    TwoSidedIdeal.mem_span_natCast_iff_dvd] at hx

/-- Under Serre's congruence hypotheses with `3 ≤ p ^ k`, `Nat.card G` divides
`Nat.card (A ⧸ TwoSidedIdeal.span {((p ^ k : ℕ) : A)})ˣ` for finite `G : Subgroup Aˣ`. -/
theorem natCard_dvd_natCard_quotient_twoSidedIdeal_span {G : Subgroup Aˣ} [Finite G]
    {p : ℕ} (hp : p.Prime) (hreg : IsLeftRegular (p : A))
    (hsep : ∀ x : A, (∀ j : ℕ, (p : A) ^ j ∣ x) → x = 0) {k : ℕ} (hk : 3 ≤ p ^ k) :
    Nat.card G ∣ Nat.card (A ⧸ _root_.TwoSidedIdeal.span {((p ^ k : ℕ) : A)})ˣ :=
  Subgroup.card_dvd_of_injective _
    (map_mkRingHom_twoSidedIdeal_span_injective isOfFinOrder_of_finite hp hreg hsep hk)

/-- **Elementary `2`-group property of `G(2)` (torsion form).** In any torsion unit subgroup
`G : Subgroup Aˣ`, every element `g ∈ PaperLib.Units.congruenceKernel G 2` satisfies `g ^ 2 = 1`. -/
theorem sq_eq_one_of_mem_congruenceKernel_two {G : Subgroup Aˣ} (hfin : ∀ g : G, IsOfFinOrder g)
    (hreg : IsLeftRegular (2 : A)) (hsep : ∀ x : A, (∀ j : ℕ, (2 : A) ^ j ∣ x) → x = 0)
    {g : G} (hg : g ∈ congruenceKernel G 2) : g ^ 2 = 1 := by
  rw [mem_congruenceKernel_iff, Nat.cast_two] at hg
  refine Subtype.ext (Units.ext ?_)
  simpa using IsOfFinOrder.sq_eq_one_of_two_dvd_sub_one hreg hsep
    (Units.isOfFinOrder_val.mpr (Submonoid.isOfFinOrder_coe.mpr (hfin g))) hg

/-- **Elementary `2`-group property of `G(2)` (finite subgroup form).** In any finite unit subgroup
`G : Subgroup Aˣ`, every element `g ∈ PaperLib.Units.congruenceKernel G 2` satisfies `g ^ 2 = 1`. -/
theorem sq_eq_one_of_mem_congruenceKernel_two_of_finite {G : Subgroup Aˣ} [Finite G]
    (hreg : IsLeftRegular (2 : A)) (hsep : ∀ x : A, (∀ j : ℕ, (2 : A) ^ j ∣ x) → x = 0)
    {g : G} (hg : g ∈ congruenceKernel G 2) : g ^ 2 = 1 :=
  sq_eq_one_of_mem_congruenceKernel_two isOfFinOrder_of_finite hreg hsep hg

/-- **Commutativity of the mod-`2` congruence kernel `G(2)` (torsion form).** Any two elements
`x, y ∈ PaperLib.Units.congruenceKernel G 2` of a torsion unit subgroup `G : Subgroup Aˣ`
commute. -/
theorem mul_comm_of_mem_congruenceKernel_two {G : Subgroup Aˣ} (hfin : ∀ g : G, IsOfFinOrder g)
    (hreg : IsLeftRegular (2 : A)) (hsep : ∀ x : A, (∀ j : ℕ, (2 : A) ^ j ∣ x) → x = 0)
    {x y : G} (hx : x ∈ congruenceKernel G 2) (hy : y ∈ congruenceKernel G 2) :
    x * y = y * x := by
  have hx2 : x ^ 2 = 1 := sq_eq_one_of_mem_congruenceKernel_two hfin hreg hsep hx
  have hy2 : y ^ 2 = 1 := sq_eq_one_of_mem_congruenceKernel_two hfin hreg hsep hy
  have hxy2 : (x * y) ^ 2 = 1 :=
    sq_eq_one_of_mem_congruenceKernel_two hfin hreg hsep ((congruenceKernel G 2).mul_mem hx hy)
  have hx_inv : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by simpa [sq] using hx2)
  have hy_inv : y⁻¹ = y := inv_eq_of_mul_eq_one_right (by simpa [sq] using hy2)
  have hxy_inv : (x * y)⁻¹ = x * y := inv_eq_of_mul_eq_one_right (by simpa [sq] using hxy2)
  rw [← hxy_inv, mul_inv_rev, hy_inv, hx_inv]

/-- **Commutativity of the mod-`2` congruence kernel `G(2)` (finite subgroup form).** Any two
elements `x, y ∈ PaperLib.Units.congruenceKernel G 2` of a finite unit subgroup `G : Subgroup Aˣ`
commute. -/
theorem mul_comm_of_mem_congruenceKernel_two_of_finite {G : Subgroup Aˣ} [Finite G]
    (hreg : IsLeftRegular (2 : A)) (hsep : ∀ x : A, (∀ j : ℕ, (2 : A) ^ j ∣ x) → x = 0)
    {x y : G} (hx : x ∈ congruenceKernel G 2) (hy : y ∈ congruenceKernel G 2) :
    x * y = y * x :=
  mul_comm_of_mem_congruenceKernel_two isOfFinOrder_of_finite hreg hsep hx hy

/-- Commutative group structure on `↥(PaperLib.Units.congruenceKernel G 2)` for a torsion unit
subgroup `G : Subgroup Aˣ`. -/
@[expose, instance_reducible]
def commGroupCongruenceKernelTwo {G : Subgroup Aˣ} (hfin : ∀ g : G, IsOfFinOrder g)
    (hreg : IsLeftRegular (2 : A)) (hsep : ∀ x : A, (∀ j : ℕ, (2 : A) ^ j ∣ x) → x = 0) :
    CommGroup ↥(congruenceKernel G 2) where
  mul_comm a b := Subtype.ext <|
    mul_comm_of_mem_congruenceKernel_two hfin hreg hsep a.2 b.2

/-- Commutative group structure on `↥(PaperLib.Units.congruenceKernel G 2)` for a finite unit
subgroup `G : Subgroup Aˣ`. -/
@[expose, instance_reducible]
def commGroupCongruenceKernelTwoOfFinite {G : Subgroup Aˣ} [Finite G]
    (hreg : IsLeftRegular (2 : A)) (hsep : ∀ x : A, (∀ j : ℕ, (2 : A) ^ j ∣ x) → x = 0) :
    CommGroup ↥(congruenceKernel G 2) where
  mul_comm a b := Subtype.ext <|
    mul_comm_of_mem_congruenceKernel_two_of_finite hreg hsep a.2 b.2

end AssociativeRing

section CommRingCongruence

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R` satisfying Serre's hypotheses with `3 ≤ p ^ k`, reduction modulo
`Ideal.span {((p ^ k : ℕ) : R)}` is injective on torsion `G : Subgroup Rˣ`. -/
theorem map_quotientMk_ideal_span_injective {G : Subgroup Rˣ}
    (hfin : ∀ g : G, IsOfFinOrder g) {p : ℕ} (hp : p.Prime) (hreg : IsLeftRegular (p : R))
    (hsep : ∀ x : R, (∀ j : ℕ, (p : R) ^ j ∣ x) → x = 0) {k : ℕ} (hk : 3 ≤ p ^ k) :
    Function.Injective ((Units.map
      (Ideal.Quotient.mk (Ideal.span {((p ^ k : ℕ) : R)})).toMonoidHom).comp G.subtype) := by
  refine map_comp_subtype_injective_of_pow_dvd hfin hp hreg hsep hk _ fun x hx ↦ ?_
  rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx

/-- Over a commutative ring `R` satisfying Serre's hypotheses with `3 ≤ p ^ k`, `Nat.card G`
divides `Nat.card (R ⧸ Ideal.span {((p ^ k : ℕ) : R)})ˣ` for finite `G : Subgroup Rˣ`. -/
theorem natCard_dvd_natCard_quotient_ideal_span {G : Subgroup Rˣ} [Finite G]
    {p : ℕ} (hp : p.Prime) (hreg : IsLeftRegular (p : R))
    (hsep : ∀ x : R, (∀ j : ℕ, (p : R) ^ j ∣ x) → x = 0) {k : ℕ} (hk : 3 ≤ p ^ k) :
    Nat.card G ∣ Nat.card (R ⧸ Ideal.span {((p ^ k : ℕ) : R)})ˣ :=
  Subgroup.card_dvd_of_injective _
    (map_quotientMk_ideal_span_injective isOfFinOrder_of_finite hp hreg hsep hk)

end CommRingCongruence

end Units

/-! ### 4. Sharpness on integer matrices and non-vacuity witnesses -/

namespace Matrix

/-- Every nonzero natural number `m` is left-regular in the matrix ring `Matrix ι ι ℤ`. -/
theorem isLeftRegular_natCast_int {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (hm : m ≠ 0) : IsLeftRegular (m : _root_.Matrix ι ι ℤ) := by
  intro X Y hXY
  have hmul : (m : _root_.Matrix ι ι ℤ) * X = (m : _root_.Matrix ι ι ℤ) * Y := hXY
  ext i j
  have h := congrFun (congrFun hmul i) j
  rw [← _root_.Matrix.diagonal_natCast, _root_.Matrix.diagonal_mul,
    _root_.Matrix.diagonal_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm) h

/-- For every `p ≥ 2`, the integer matrix ring `Matrix ι ι ℤ` is `p`-adically separated: any
matrix divisible by `(p : Matrix ι ι ℤ) ^ j` for all `j : ℕ` is `0`. -/
theorem eq_zero_of_forall_pow_dvd_int {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (hp : 2 ≤ p) {M : _root_.Matrix ι ι ℤ}
    (hM : ∀ j : ℕ, (p : _root_.Matrix ι ι ℤ) ^ j ∣ M) : M = 0 := by
  ext i k
  obtain ⟨C, hC⟩ := hM (M i k).natAbs
  have hentry := congrFun (congrFun hC i) k
  rw [← Nat.cast_pow, ← _root_.Matrix.diagonal_natCast, _root_.Matrix.diagonal_mul,
    Nat.cast_pow] at hentry
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨C i k, hentry⟩ ?_
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  exact (Nat.lt_two_pow_self (n := (M i k).natAbs)).trans_le (Nat.pow_le_pow_left hp _)

/-- In `Matrix (Fin n) (Fin n) ℤ`, `-1` is congruent to `1` modulo `2`:
`(2 : Matrix (Fin n) (Fin n) ℤ)` divides `-1 - 1`. -/
theorem two_dvd_neg_one_sub_one_int (n : ℕ) :
    (2 : _root_.Matrix (Fin n) (Fin n) ℤ) ∣ (-1 - 1 : _root_.Matrix (Fin n) (Fin n) ℤ) := by
  refine ⟨-1, ?_⟩
  rw [mul_neg, mul_one, sub_eq_add_neg, ← neg_add, one_add_one_eq_two]

/-- For `n ≥ 1`, `-1 ≠ 1` in `Matrix (Fin n) (Fin n) ℤ`. -/
theorem neg_one_ne_one_int (n : ℕ) [NeZero n] :
    (-1 : _root_.Matrix (Fin n) (Fin n) ℤ) ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun h ⟨0, NeZero.pos n⟩) ⟨0, NeZero.pos n⟩
  simp at h00

/-- For `n ≥ 1`, `-1 : Matrix (Fin n) (Fin n) ℤ` has multiplicative order `2`. -/
theorem orderOf_neg_one_int (n : ℕ) [NeZero n] :
    orderOf (-1 : _root_.Matrix (Fin n) (Fin n) ℤ) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by simp) (neg_one_ne_one_int n)

end Matrix

namespace Units

private theorem mapMatrix_zmod_eq_zero_imp_dvd {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {M : _root_.Matrix ι ι ℤ}
    (hzero : RingHom.mapMatrix (Int.castRingHom (_root_.ZMod m)) M = 0) :
    (m : _root_.Matrix ι ι ℤ) ∣ M := by
  have hdvd : ∀ i j : ι, (m : ℤ) ∣ M i j := by
    intro i j
    have hentry := congrFun (congrFun hzero i) j
    rw [RingHom.mapMatrix_apply, _root_.Matrix.map_apply, _root_.Matrix.zero_apply,
      Int.coe_castRingHom] at hentry
    exact (_root_.ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hentry
  choose c hc using fun i j ↦ hdvd i j
  refine ⟨_root_.Matrix.of c, ?_⟩
  ext i j
  rw [← _root_.Matrix.diagonal_natCast, _root_.Matrix.diagonal_mul, _root_.Matrix.of_apply]
  exact hc i j

/-- For any torsion `G : Subgroup (Matrix (Fin n) (Fin n) ℤ)ˣ` and prime power `3 ≤ p ^ k`,
entrywise reduction `RingHom.mapMatrix (Int.castRingHom (ZMod (p ^ k)))` is injective on `G`. -/
theorem map_mapMatrix_zmod_pow_injective {n : ℕ}
    {G : Subgroup (_root_.Matrix (Fin n) (Fin n) ℤ)ˣ} (hfin : ∀ g : G, IsOfFinOrder g) {p : ℕ}
    (hp : p.Prime) {k : ℕ} (hk : 3 ≤ p ^ k) :
    Function.Injective ((Units.map
      (RingHom.mapMatrix (Int.castRingHom (_root_.ZMod (p ^ k)))).toMonoidHom).comp G.subtype) := by
  refine map_comp_subtype_injective_of_pow_dvd hfin hp
    (Matrix.isLeftRegular_natCast_int hp.ne_zero)
    (fun X hX ↦ Matrix.eq_zero_of_forall_pow_dvd_int hp.two_le hX)
    hk (RingHom.mapMatrix (Int.castRingHom (_root_.ZMod (p ^ k)))) ?_
  intro X hX
  exact mapMatrix_zmod_eq_zero_imp_dvd hX

/-- For any finite `G : Subgroup (Matrix (Fin n) (Fin n) ℤ)ˣ` and prime power `3 ≤ p ^ k`,
`Nat.card G` divides `Nat.card (Matrix (Fin n) (Fin n) (ZMod (p ^ k)))ˣ`. -/
theorem natCard_dvd_natCard_matrix_zmod_pow {n : ℕ}
    {G : Subgroup (_root_.Matrix (Fin n) (Fin n) ℤ)ˣ} [Finite G] {p : ℕ}
    (hp : p.Prime) {k : ℕ} (hk : 3 ≤ p ^ k) :
    Nat.card G ∣ Nat.card (_root_.Matrix (Fin n) (Fin n) (_root_.ZMod (p ^ k)))ˣ := by
  exact Subgroup.card_dvd_of_injective _
    (map_mapMatrix_zmod_pow_injective (fun g : G ↦ isOfFinOrder_of_finite (G := G) g) hp hk)

/-- The Klein-four subgroup of diagonal `±1` matrices in `(Matrix (Fin 2) (Fin 2) ℤ)ˣ`. -/
def diagSignSubgroup : Subgroup (_root_.Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
  ((Units.map (_root_.Matrix.diagonalRingHom (Fin 2) ℤ).toMonoidHom).comp
    MulEquiv.piUnits.symm.toMonoidHom).range

/-- Definitional characterization of `PaperLib.Units.diagSignSubgroup` as the range of diagonal
unit embedding. -/
theorem diagSignSubgroup_def :
    diagSignSubgroup =
      ((Units.map (_root_.Matrix.diagonalRingHom (Fin 2) ℤ).toMonoidHom).comp
        MulEquiv.piUnits.symm.toMonoidHom).range := by
  rfl

/-- A matrix unit belongs to `PaperLib.Units.diagSignSubgroup` if and only if its underlying matrix
is `Matrix.diagonal (fun i ↦ (ε i : ℤ))` for some `ε : Fin 2 → ℤˣ`. -/
theorem mem_diagSignSubgroup_iff {u : (_root_.Matrix (Fin 2) (Fin 2) ℤ)ˣ} :
    u ∈ diagSignSubgroup ↔
      ∃ ε : Fin 2 → ℤˣ,
        (u : _root_.Matrix (Fin 2) (Fin 2) ℤ) = _root_.Matrix.diagonal fun i ↦ (ε i : ℤ) := by
  simp only [diagSignSubgroup_def, MonoidHom.mem_range, Units.ext_iff]
  exact exists_congr fun _ ↦ eq_comm

/-- A matrix unit whose underlying matrix equals `Matrix.diagonal (fun i ↦ (ε i : ℤ))` for some
`ε : Fin 2 → ℤˣ` belongs to `PaperLib.Units.diagSignSubgroup`. -/
theorem mem_diagSignSubgroup_of_eq_diagonal {u : (_root_.Matrix (Fin 2) (Fin 2) ℤ)ˣ}
    {ε : Fin 2 → ℤˣ}
    (hε : (u : _root_.Matrix (Fin 2) (Fin 2) ℤ) = _root_.Matrix.diagonal fun i ↦ (ε i : ℤ)) :
    u ∈ diagSignSubgroup :=
  mem_diagSignSubgroup_iff.mpr ⟨ε, hε⟩

/-- The diagonal sign subgroup `PaperLib.Units.diagSignSubgroup` is finite. -/
instance instFiniteDiagSignSubgroup : Finite diagSignSubgroup := by
  rw [diagSignSubgroup_def]
  infer_instance

/-- The diagonal sign subgroup `PaperLib.Units.diagSignSubgroup` has cardinality `4`. -/
@[grind =]
theorem natCard_diagSignSubgroup : Nat.card diagSignSubgroup = 4 := by
  let f : (Fin 2 → ℤˣ) →* (_root_.Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
    (Units.map (_root_.Matrix.diagonalRingHom (Fin 2) ℤ).toMonoidHom).comp
      MulEquiv.piUnits.symm.toMonoidHom
  have hf : Function.Injective f := fun a b hab ↦ funext fun i ↦ Units.ext <| by
    have hmat : ((f a : (_root_.Matrix (Fin 2) (Fin 2) ℤ)ˣ) : _root_.Matrix (Fin 2) (Fin 2) ℤ) =
        ((f b : (_root_.Matrix (Fin 2) (Fin 2) ℤ)ˣ) : _root_.Matrix (Fin 2) (Fin 2) ℤ) :=
      congrArg Units.val hab
    simpa [f] using congrFun (congrFun hmat i) i
  have heq : Nat.card diagSignSubgroup = Nat.card (Fin 2 → ℤˣ) :=
    (Nat.card_congr (Equiv.ofInjective f hf)).symm
  rw [heq, Nat.card_fun, Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int, Nat.card_fin]
  norm_num

/-- Every element of `PaperLib.Units.diagSignSubgroup` is congruent to `1` modulo `2`, so
`PaperLib.Units.congruenceKernel PaperLib.Units.diagSignSubgroup 2 = ⊤`. -/
@[simp, grind =]
theorem congruenceKernel_diagSignSubgroup_two :
    congruenceKernel diagSignSubgroup 2 = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨u, hu⟩ -
  obtain ⟨ε, hε⟩ := mem_diagSignSubgroup_iff.mp hu
  rw [mem_congruenceKernel_iff]
  have hdvd (i : Fin 2) : (2 : ℤ) ∣ (ε i : ℤ) - 1 := by
    rcases Int.units_eq_one_or (ε i) with h1 | hneg1
    · simp [h1]
    · exact ⟨-1, by simp [hneg1]⟩
  choose c hc using hdvd
  refine ⟨_root_.Matrix.diagonal c, ?_⟩
  change (u : _root_.Matrix (Fin 2) (Fin 2) ℤ) - 1 = _
  rw [hε]
  change _root_.Matrix.diagonalRingHom (Fin 2) ℤ (fun i ↦ (ε i : ℤ)) - 1 =
    _root_.Matrix.diagonalRingHom (Fin 2) ℤ (fun _ ↦ (2 : ℤ)) *
      _root_.Matrix.diagonalRingHom (Fin 2) ℤ c
  rw [← map_one (_root_.Matrix.diagonalRingHom (Fin 2) ℤ), ← map_sub, ← map_mul]
  exact congrArg _ (funext hc)

/-- Every element of `PaperLib.Units.diagSignSubgroup` has square `1`. -/
theorem sq_eq_one_of_mem_diagSignSubgroup {u : (_root_.Matrix (Fin 2) (Fin 2) ℤ)ˣ}
    (hu : u ∈ diagSignSubgroup) : u ^ 2 = 1 := by
  have hu2 : (⟨u, hu⟩ : diagSignSubgroup) ∈ congruenceKernel diagSignSubgroup 2 := by
    rw [congruenceKernel_diagSignSubgroup_two]
    trivial
  exact congrArg Subtype.val <|
    sq_eq_one_of_mem_congruenceKernel_two_of_finite
      (Matrix.isLeftRegular_natCast_int (by norm_num : (2 : ℕ) ≠ 0))
      (fun M hM ↦ Matrix.eq_zero_of_forall_pow_dvd_int (by norm_num : 2 ≤ 2) hM) hu2

/-- The mod-`2` congruence kernel of `PaperLib.Units.diagSignSubgroup` has cardinality `4` (showing
`#G(2)` can exceed `2`). -/
theorem natCard_congruenceKernel_diagSignSubgroup_two :
    Nat.card ↥(congruenceKernel diagSignSubgroup 2) = 4 := by
  rw [congruenceKernel_diagSignSubgroup_two]
  exact (Nat.card_congr Subgroup.topEquiv.toEquiv).trans natCard_diagSignSubgroup

/-- The mod-`4` congruence kernel of `PaperLib.Units.diagSignSubgroup` is trivial
(`PaperLib.Units.congruenceKernel PaperLib.Units.diagSignSubgroup 4 = ⊥`). -/
@[simp, grind =]
theorem congruenceKernel_diagSignSubgroup_four :
    congruenceKernel diagSignSubgroup 4 = ⊥ := by
  change congruenceKernel diagSignSubgroup (2 ^ 2) = ⊥
  exact congruenceKernel_pow_eq_bot_of_finite Nat.prime_two
    (Matrix.isLeftRegular_natCast_int (by norm_num : (2 : ℕ) ≠ 0))
    (fun M hM ↦ Matrix.eq_zero_of_forall_pow_dvd_int (by norm_num : 2 ≤ 2) hM)
    (by norm_num : 3 ≤ 2 ^ 2)

end Units

namespace ZMod

/-- The Artinian local ring `ZMod (p ^ r)` (`p` prime, `r ≠ 0`) is a Henselian local ring. -/
scoped instance instHenselianLocalRingZModPow (p r : ℕ) [Fact p.Prime] [NeZero r] :
    _root_.HenselianLocalRing (_root_.ZMod (p ^ r)) :=
  TauCeti.IsAdicComplete.henselianLocalRing (_root_.ZMod (p ^ r))

/-- The residue field of `ZMod (p ^ r)` (`p` prime, `r ≠ 0`) has characteristic `p`. -/
scoped instance instCharPResidueFieldZModPow (p r : ℕ) [Fact p.Prime] [NeZero r] :
    CharP (ResidueField (_root_.ZMod (p ^ r))) p := by
  have : IsLocalHom (_root_.ZMod.castHom (dvd_pow_self p (NeZero.ne r)) (_root_.ZMod p)) :=
    _root_.ZMod.isLocalHom_castHom_pow (NeZero.ne r)
  let φ : ResidueField (_root_.ZMod (p ^ r)) →+* _root_.ZMod p :=
    ResidueField.lift (S := _root_.ZMod p)
      (_root_.ZMod.castHom (dvd_pow_self p (NeZero.ne r)) (_root_.ZMod p))
  exact (φ.charP_iff_charP p).mpr inferInstance

end ZMod

section LocalWitnesses

open scoped _root_.PaperLib.ZMod

/-- Concrete non-vacuity witness in `ZMod (3 ^ 2)`: the principal unit `4 ∈ (ZMod 9)ˣ` has finite
order, reduces to `1` in the residue field, is distinct from `1`, and belongs to
`pPowerRootsOfUnity 3 (ZMod (3 ^ 2))`. -/
theorem IsLocalRing.exists_ne_one_mem_pPowerRootsOfUnity_zmod_nine :
    ∃ u : (_root_.ZMod (3 ^ 2))ˣ, IsOfFinOrder u ∧
      residue (_root_.ZMod (3 ^ 2)) (u : _root_.ZMod (3 ^ 2)) = 1 ∧
      u ≠ 1 ∧ u ∈ pPowerRootsOfUnity 3 (_root_.ZMod (3 ^ 2)) := by
  let u : (_root_.ZMod (3 ^ 2))ˣ := ⟨4, 7, by decide, by decide⟩
  have hmem : (u : _root_.ZMod (3 ^ 2)) - 1 ∈ maximalIdeal (_root_.ZMod (3 ^ 2)) := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    exact (_root_.ZMod.isUnit_iff_coprime 3 9).not.mpr (by decide)
  have hres : residue (_root_.ZMod (3 ^ 2)) (u : _root_.ZMod (3 ^ 2)) = 1 :=
    (IsLocalRing.residue_coe_eq_one_iff_sub_one_mem_maximalIdeal u).mpr hmem
  exact ⟨u, isOfFinOrder_of_finite u, hres, by decide,
    IsLocalRing.mem_pPowerRootsOfUnity_of_isOfFinOrder_of_residue_eq_one
      (isOfFinOrder_of_finite u) hres⟩

/-- Concrete Henselian lifting witness in the non-field Artinian Henselian local ring
`ZMod (3 ^ 2)` at the invertible order `n = 2`: `-1` is a primitive square root of unity whose
residue is primitive and whose canonical Henselian lift
`PaperLib.HenselianLocalRing.primitiveRootLift` equals `-1`. -/
theorem HenselianLocalRing.primitiveRootLift_neg_one_zmod_nine :
    ∃ (hn : IsUnit (2 : _root_.ZMod (3 ^ 2)))
      (hres : IsPrimitiveRoot (residue (_root_.ZMod (3 ^ 2)) (-1 : _root_.ZMod (3 ^ 2))) 2),
      primitiveRootLift hn hres = (-1 : _root_.ZMod (3 ^ 2)) ∧
      IsPrimitiveRoot (primitiveRootLift hn hres) 2 := by
  have hn : IsUnit (2 : _root_.ZMod (3 ^ 2)) := (_root_.ZMod.isUnit_iff_coprime 2 9).mpr (by decide)
  have hprim : IsPrimitiveRoot (-1 : _root_.ZMod (3 ^ 2)) 2 :=
    _root_.IsPrimitiveRoot.neg_one_of_two_ne_zero (by decide : (2 : _root_.ZMod (3 ^ 2)) ≠ 0)
  have hres : IsPrimitiveRoot (residue (_root_.ZMod (3 ^ 2)) (-1 : _root_.ZMod (3 ^ 2))) 2 :=
    hprim.map_residue hn
  refine ⟨hn, hres, ?_, isPrimitiveRoot_primitiveRootLift hn hres⟩
  exact (eq_primitiveRootLift_of_pow_eq_one hn hres hprim.pow_eq_one rfl).symm

end LocalWitnesses

end PaperLib

end
