module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.DualNumber
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.Pullback
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.RingTheory.LocalRing.Residue

import PaperLib.RingTheory.LocalRing.Noncommutative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Fiber Products of Local Rings, Length Additivity, and Artinian–Noetherian Permanence

Given unital ring homomorphisms `f : R →+* T` and `g : S →+* T`, their fiber product `f.pullback g`
is the subring `{(r, s) ∈ R × S | f r = g s} ⊆ R × S` with projections `f.pullbackFst g` and
`f.pullbackSnd g`. Building on `Mathlib.RingTheory.LocalRing.Pullback` and
`TauCeti.RingTheory.LocalRing.Residue`, this module establishes:

1. **Units, locality equivalence, and Jacobson radical**:
   instances `RingHom.instIsLocalRingPullback`, `AlgHom.instIsLocalHomPullbackFst`,
   `AlgHom.instIsLocalHomPullbackSnd`, and `AlgHom.instIsLocalRingPullback`; unit reflection
   (`RingHom.isUnit_pullback_iff_fst`, `RingHom.isUnit_pullback_iff_snd`); two-way locality
   `IsLocalRing (f.pullback g) ↔ IsLocalRing R` along surjective local `g`
   (`RingHom.isLocalRing_pullback_iff`); and Jacobson radical preimage formulas
   (`RingHom.jacobson_pullback_eq_comap_fst`, `RingHom.mem_jacobson_pullback_iff_fst`).
2. **Maximal ideals and residue field isomorphism**:
   maximal ideal preimages (`RingHom.maximalIdeal_pullback_eq_comap_fst`,
   `RingHom.mem_maximalIdeal_pullback_iff_fst`, `RingHom.mem_maximalIdeal_pullback_iff_and`) and
   `RingHom.pullbackResidueFieldEquiv : IsLocalRing.ResidueField (f.pullback g) ≃+*
   IsLocalRing.ResidueField R` for surjective local `g`.
3. **Kernel equivalences, Jordan–Hölder length additivity, and chain-condition permanence**:
   `RingHom.kerPullbackFstAddEquiv`, `(f.pullbackSnd g)`-semilinear
   `RingHom.kerPullbackFstSemilinearMap`, and `AlgHom.kerPullbackFstLinearEquiv`; unconditional
   `R₀`-module length identities `AlgHom.length_pullback_eq_add_ker` and
   `AlgHom.length_pullback_add_length_eq` for surjective `g`; and two-way Noetherian/Artinian
   permanence `RingHom.isNoetherianRing_pullback_iff` and `RingHom.isArtinianRing_pullback_iff`
   (with local corollaries) when both `f` and `g` are surjective.
4. **Cuspidal gluing and non-surjective permanence failure**:
   the first-order Taylor quotient `PowerSeries.toDualNumber : R⟦X⟧ →+* R[ε]` and cuspidal subring
   `PowerSeries.cuspidalSubring R` (`R + X^2 R⟦X⟧`) with `PowerSeries.cuspidalPullbackEquiv`,
   proving `ℚ ×_{ℚ[ε]} ℚ⟦X⟧` is a local domain that is not a field (witnessed by `(0, X^2)`); and
   `RatFunc.subspaceToPullbackIdealOrderEmb`, proving `ℚ ×_{ℚ(X)} (ℚ(X)[ε])` is a local ring
   between Artinian local rings `ℚ` and `ℚ(X)[ε]` with surjective right leg that is neither
   Noetherian nor Artinian.

## Main declarations

- `RingHom.instIsLocalRingPullback`, `AlgHom.instIsLocalHomPullbackFst`,
  `AlgHom.instIsLocalHomPullbackSnd`, `AlgHom.instIsLocalRingPullback`,
  `RingHom.isUnit_pullback_iff_fst`, `RingHom.isUnit_pullback_iff_snd`,
  `RingHom.isLocalRing_pullback_iff`, `RingHom.jacobson_pullback_eq_comap_fst`,
  `RingHom.maximalIdeal_pullback_eq_comap_fst`, `RingHom.mem_maximalIdeal_pullback_iff_and`,
  `RingHom.pullbackResidueFieldEquiv`.
- `RingHom.kerPullbackFstAddEquiv`, `RingHom.kerPullbackFstSemilinearMap`,
  `AlgHom.kerPullbackFstLinearEquiv`, `AlgHom.length_pullback_eq_add_ker`,
  `AlgHom.length_pullback_add_length_eq`, `RingHom.isNoetherianRing_pullback_iff`,
  `RingHom.isArtinianRing_pullback_iff`, `RingHom.isLocalRing_and_isNoetherianRing_pullback`,
  `RingHom.isLocalRing_and_isArtinianRing_pullback`.
- `PowerSeries.toDualNumber`, `PowerSeries.cuspidalSubring`, `PowerSeries.cuspidalPullbackEquiv`,
  `PowerSeries.isLocalRing_cuspidalPullback_rat`, `PowerSeries.isDomain_cuspidalPullback_rat`,
  `PowerSeries.not_isField_cuspidalPullback_rat`, `RatFunc.dualNumberFstHom`,
  `RatFunc.subspaceToPullbackIdealOrderEmb`, `RatFunc.isLocalRing_pullback_dualNumber_rat`,
  `RatFunc.not_isNoetherianRing_pullback_dualNumber_rat`,
  `RatFunc.not_isArtinianRing_pullback_dualNumber_rat`.
-/

@[expose] public section

open scoped PowerSeries DualNumber

/-! ### 1. Unit reflection, locality equivalence, and Jacobson radical of fiber products -/

namespace RingHom

section UnitsAndLocality

variable {R S T : Type*} [Ring R] [Ring S] [Semiring T] (f : R →+* T) (g : S →+* T)

/-- When `R` is a local ring and `g : S →+* T` is a local homomorphism, `f.pullback g` is local. -/
instance instIsLocalRingPullback [IsLocalRing R] [IsLocalHom g] : IsLocalRing (f.pullback g) :=
  f.isLocalRing_pullback g

/-- The first projection `f.pullbackFst g` extracts the first coordinate `x.1.1`. -/
@[simp, grind =] theorem pullbackFst_apply_coe (x : f.pullback g) : f.pullbackFst g x = x.1.1 := rfl

/-- The second projection `f.pullbackSnd g` extracts the second coordinate `x.1.2`. -/
@[simp, grind =] theorem pullbackSnd_apply_coe (x : f.pullback g) : f.pullbackSnd g x = x.1.2 := rfl

/-- An element `x` of `f.pullback g` is a unit iff both `x.1.1` and `x.1.2` are units. -/
theorem isUnit_pullback_iff (x : f.pullback g) :
    IsUnit x ↔ IsUnit (f.pullbackFst g x) ∧ IsUnit (f.pullbackSnd g x) :=
  f.isUnit_pullback_mk_iff g x.2

/-- **Unit reflection along the first projection**: if `g : S →+* T` is a local homomorphism, an
element `x : f.pullback g` is a unit iff `f.pullbackFst g x` is a unit in `R`. -/
theorem isUnit_pullback_iff_fst [IsLocalHom g] (x : f.pullback g) :
    IsUnit x ↔ IsUnit (f.pullbackFst g x) :=
  (isUnit_map_iff (f.pullbackFst g) x).symm

/-- **Unit reflection along the second projection**: if `f : R →+* T` is a local homomorphism, an
element `x : f.pullback g` is a unit iff `f.pullbackSnd g x` is a unit in `S`. -/
theorem isUnit_pullback_iff_snd [IsLocalHom f] (x : f.pullback g) :
    IsUnit x ↔ IsUnit (f.pullbackSnd g x) :=
  (isUnit_map_iff (f.pullbackSnd g) x).symm

/-- **Two-way locality equivalence**: if `g : S →+* T` is a surjective local homomorphism, then
`f.pullback g` is a local ring if and only if `R` is a local ring. -/
theorem isLocalRing_pullback_iff (hg : Function.Surjective g) [IsLocalHom g] :
    IsLocalRing (f.pullback g) ↔ IsLocalRing R := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ f.isLocalRing_pullback g⟩
  have hsurj : Function.Surjective (f.pullbackFst g) := f.surjective_pullbackFst_of_surjective g hg
  have : Nontrivial R := ⟨0, 1, fun h01 ↦
    not_isUnit_zero ((f.isUnit_pullback_iff_fst g 0).mpr (by rw [map_zero, h01]; exact isUnit_one))⟩
  exact IsLocalRing.of_surjective (f.pullbackFst g) hsurj

/-- Symmetric two-way locality equivalence when `f : R →+* T` is a surjective local homomorphism. -/
theorem isLocalRing_pullback_iff_snd (hf : Function.Surjective f) [IsLocalHom f] :
    IsLocalRing (f.pullback g) ↔ IsLocalRing S := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ (f.pullbackSnd g).domain_isLocalRing⟩
  have hsurj : Function.Surjective (f.pullbackSnd g) := f.surjective_pullbackSnd_of_surjective g hf
  have : Nontrivial S := ⟨0, 1, fun h01 ↦
    not_isUnit_zero ((f.isUnit_pullback_iff_snd g 0).mpr (by rw [map_zero, h01]; exact isUnit_one))⟩
  exact IsLocalRing.of_surjective (f.pullbackSnd g) hsurj

/-- **Jacobson radical of a local pullback**: when `R` is local and `g : S →+* T` is local,
`Ring.jacobson (f.pullback g)` is the preimage of `Ring.jacobson R` along `f.pullbackFst g`. -/
theorem jacobson_pullback_eq_comap_fst [IsLocalRing R] [IsLocalHom g] :
    Ring.jacobson (f.pullback g) = (Ring.jacobson R).comap (f.pullbackFst g) :=
  (IsLocalRing.comap_jacobson_eq_of_isLocalHom (f.pullbackFst g)).symm

/-- When `R` is local and `g : S →+* T` is local, `x ∈ Ring.jacobson (f.pullback g)` holds if and
only if `x.1.1 ∈ Ring.jacobson R`. -/
@[simp, grind =]
theorem mem_jacobson_pullback_iff_fst [IsLocalRing R] [IsLocalHom g] {x : f.pullback g} :
    x ∈ Ring.jacobson (f.pullback g) ↔ x.1.1 ∈ Ring.jacobson R := by
  rw [f.jacobson_pullback_eq_comap_fst g, Ideal.mem_comap, pullbackFst_apply_coe]

/-- Symmetric Jacobson radical preimage formula when `S` is local and `f : R →+* T` is local. -/
theorem jacobson_pullback_eq_comap_snd [IsLocalRing S] [IsLocalHom f] :
    Ring.jacobson (f.pullback g) = (Ring.jacobson S).comap (f.pullbackSnd g) :=
  have : IsLocalRing (f.pullback g) := (f.pullbackSnd g).domain_isLocalRing
  (IsLocalRing.comap_jacobson_eq_of_isLocalHom (f.pullbackSnd g)).symm

/-- Symmetric Jacobson radical membership criterion when `S` is local and `f : R →+* T` is local. -/
theorem mem_jacobson_pullback_iff_snd [IsLocalRing S] [IsLocalHom f] {x : f.pullback g} :
    x ∈ Ring.jacobson (f.pullback g) ↔ x.1.2 ∈ Ring.jacobson S := by
  rw [f.jacobson_pullback_eq_comap_snd g, Ideal.mem_comap, pullbackSnd_apply_coe]

/-- Joint Jacobson radical membership criterion when both `R, S` and `f, g` are local. -/
theorem mem_jacobson_pullback_iff_and [IsLocalRing R] [IsLocalRing S]
    [IsLocalHom f] [IsLocalHom g] {x : f.pullback g} :
    x ∈ Ring.jacobson (f.pullback g) ↔
      x.1.1 ∈ Ring.jacobson R ∧ x.1.2 ∈ Ring.jacobson S :=
  ⟨fun hx ↦ ⟨(f.mem_jacobson_pullback_iff_fst g).mp hx, (f.mem_jacobson_pullback_iff_snd g).mp hx⟩,
    fun hx ↦ (f.mem_jacobson_pullback_iff_fst g).mpr hx.1⟩

end UnitsAndLocality

end RingHom

namespace AlgHom

section UnitsAndLocality

variable {R₀ A B C : Type*} [CommSemiring R₀]
  [Ring A] [Algebra R₀ A] [Ring B] [Algebra R₀ B] [Semiring C] [Algebra R₀ C]
  (f : A →ₐ[R₀] C) (g : B →ₐ[R₀] C)

/-- The first algebra projection `f.pullbackFst g` extracts the first coordinate `x.1.1`. -/
@[simp, grind =] theorem pullbackFst_apply_coe (x : f.pullback g) : f.pullbackFst g x = x.1.1 := rfl

/-- The second algebra projection `f.pullbackSnd g` extracts the second coordinate `x.1.2`. -/
@[simp, grind =] theorem pullbackSnd_apply_coe (x : f.pullback g) : f.pullbackSnd g x = x.1.2 := rfl

/-- If `g : B →ₐ[R₀] C` is a local homomorphism, `f.pullbackFst g` is a local homomorphism. -/
instance instIsLocalHomPullbackFst [IsLocalHom g] : IsLocalHom (f.pullbackFst g) where
  map_nonunit := (RingHom.isLocalHom_pullbackFst (f : A →+* C) (g : B →+* C)).map_nonunit

/-- If `f : A →ₐ[R₀] C` is a local homomorphism, `f.pullbackSnd g` is a local homomorphism. -/
instance instIsLocalHomPullbackSnd [IsLocalHom f] : IsLocalHom (f.pullbackSnd g) where
  map_nonunit := (RingHom.isLocalHom_pullbackSnd (f : A →+* C) (g : B →+* C)).map_nonunit

/-- When `A` is local and `g : B →ₐ[R₀] C` is local, `f.pullback g` is a local ring. -/
instance instIsLocalRingPullback [IsLocalRing A] [IsLocalHom g] : IsLocalRing (f.pullback g) :=
  f.isLocalRing_pullback g

/-- Unit reflection along `AlgHom.pullbackFst` when `g` is a local homomorphism. -/
theorem isUnit_pullback_iff_fst [IsLocalHom g] (x : f.pullback g) :
    IsUnit x ↔ IsUnit (f.pullbackFst g x) :=
  (isUnit_map_iff (f.pullbackFst g) x).symm

/-- Unit reflection along `AlgHom.pullbackSnd` when `f` is a local homomorphism. -/
theorem isUnit_pullback_iff_snd [IsLocalHom f] (x : f.pullback g) :
    IsUnit x ↔ IsUnit (f.pullbackSnd g x) :=
  (isUnit_map_iff (f.pullbackSnd g) x).symm

/-- Two-way locality equivalence for `AlgHom.pullback` when `g : B →ₐ[R₀] C` is surjective local. -/
theorem isLocalRing_pullback_iff (hg : Function.Surjective g) [IsLocalHom g] :
    IsLocalRing (f.pullback g) ↔ IsLocalRing A :=
  RingHom.isLocalRing_pullback_iff (f : A →+* C) (g : B →+* C) hg

end UnitsAndLocality

end AlgHom

/-! ### 2. Maximal ideals and residue field isomorphism of commutative local pullbacks -/

namespace RingHom

section CommLocalPullback

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (f : R →+* T) (g : S →+* T)

/-- **Maximal ideal of a commutative local pullback**: when `R` is local and `g : S →+* T` is local,
`maximalIdeal (f.pullback g) = (maximalIdeal R).comap (f.pullbackFst g)`. -/
theorem maximalIdeal_pullback_eq_comap_fst [IsLocalRing R] [IsLocalHom g] :
    IsLocalRing.maximalIdeal (f.pullback g) =
      (IsLocalRing.maximalIdeal R).comap (f.pullbackFst g) :=
  (IsLocalRing.maximalIdeal_comap (f.pullbackFst g)).symm

/-- When `R` is local and `g : S →+* T` is local, `x ∈ IsLocalRing.maximalIdeal (f.pullback g)`
holds if and only if `x.1.1 ∈ IsLocalRing.maximalIdeal R`. -/
@[grind =]
theorem mem_maximalIdeal_pullback_iff_fst [IsLocalRing R] [IsLocalHom g] {x : f.pullback g} :
    x ∈ IsLocalRing.maximalIdeal (f.pullback g) ↔ x.1.1 ∈ IsLocalRing.maximalIdeal R := by
  rw [f.maximalIdeal_pullback_eq_comap_fst g, Ideal.mem_comap, pullbackFst_apply_coe]

/-- Symmetric maximal-ideal preimage formula when both `R, S` and `f, g` are local. -/
theorem maximalIdeal_pullback_eq_comap_snd [IsLocalRing R] [IsLocalRing S]
    [IsLocalHom f] [IsLocalHom g] :
    IsLocalRing.maximalIdeal (f.pullback g) =
      (IsLocalRing.maximalIdeal S).comap (f.pullbackSnd g) :=
  (IsLocalRing.maximalIdeal_comap (f.pullbackSnd g)).symm

/-- Symmetric elementwise maximal-ideal criterion via the second coordinate. -/
theorem mem_maximalIdeal_pullback_iff_snd [IsLocalRing R] [IsLocalRing S]
    [IsLocalHom f] [IsLocalHom g] {x : f.pullback g} :
    x ∈ IsLocalRing.maximalIdeal (f.pullback g) ↔ x.1.2 ∈ IsLocalRing.maximalIdeal S := by
  rw [f.maximalIdeal_pullback_eq_comap_snd g, Ideal.mem_comap, pullbackSnd_apply_coe]

/-- **Joint maximal-ideal characterization**: when `R, S` are local and `f, g` are local,
`x ∈ maximalIdeal (f.pullback g)` iff `x.1.1 ∈ maximalIdeal R ∧ x.1.2 ∈ maximalIdeal S`. -/
theorem mem_maximalIdeal_pullback_iff_and [IsLocalRing R] [IsLocalRing S]
    [IsLocalHom f] [IsLocalHom g] {x : f.pullback g} :
    x ∈ IsLocalRing.maximalIdeal (f.pullback g) ↔
      x.1.1 ∈ IsLocalRing.maximalIdeal R ∧ x.1.2 ∈ IsLocalRing.maximalIdeal S :=
  ⟨fun hx ↦ ⟨(f.mem_maximalIdeal_pullback_iff_fst g).mp hx,
      (f.mem_maximalIdeal_pullback_iff_snd g).mp hx⟩,
    fun hx ↦ (f.mem_maximalIdeal_pullback_iff_fst g).mpr hx.1⟩

/-- **Residue field isomorphism of a commutative local pullback**: when `R` is local and
`g : S →+* T` is a surjective local homomorphism, `IsLocalRing.ResidueField.map (f.pullbackFst g)`
is a ring isomorphism `IsLocalRing.ResidueField (f.pullback g) ≃+* IsLocalRing.ResidueField R`. -/
noncomputable def pullbackResidueFieldEquiv [IsLocalRing R] [IsLocalHom g]
    (hg : Function.Surjective g) :
    IsLocalRing.ResidueField (f.pullback g) ≃+* IsLocalRing.ResidueField R :=
  RingEquiv.ofBijective (IsLocalRing.ResidueField.map (f.pullbackFst g))
    ⟨RingHom.injective (IsLocalRing.ResidueField.map (f.pullbackFst g)), fun y ↦ by
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y
      obtain ⟨x, rfl⟩ := f.surjective_pullbackFst_of_surjective g hg r
      exact ⟨IsLocalRing.residue (f.pullback g) x, IsLocalRing.ResidueField.map_residue _ x⟩⟩

/-- Underlying map of `RingHom.pullbackResidueFieldEquiv` as `IsLocalRing.ResidueField.map`. -/
theorem pullbackResidueFieldEquiv_def [IsLocalRing R] [IsLocalHom g]
    (hg : Function.Surjective g) (z : IsLocalRing.ResidueField (f.pullback g)) :
    f.pullbackResidueFieldEquiv g hg z = IsLocalRing.ResidueField.map (f.pullbackFst g) z :=
  rfl

/-- `RingHom.pullbackResidueFieldEquiv` maps `residue _ x` to `residue R x.1.1`. -/
@[simp, grind =] theorem pullbackResidueFieldEquiv_residue [IsLocalRing R] [IsLocalHom g]
    (hg : Function.Surjective g) (x : f.pullback g) :
    f.pullbackResidueFieldEquiv g hg (IsLocalRing.residue (f.pullback g) x) =
      IsLocalRing.residue R x.1.1 :=
  rfl

/-- `(RingHom.pullbackResidueFieldEquiv ...).symm` maps `residue R x.1.1` to `residue _ x`. -/
@[simp, grind =] theorem pullbackResidueFieldEquiv_symm_residue [IsLocalRing R] [IsLocalHom g]
    (hg : Function.Surjective g) (x : f.pullback g) :
    (f.pullbackResidueFieldEquiv g hg).symm (IsLocalRing.residue R x.1.1) =
      IsLocalRing.residue (f.pullback g) x :=
  (f.pullbackResidueFieldEquiv g hg).symm_apply_apply (IsLocalRing.residue (f.pullback g) x)

/-- Inverse of `RingHom.pullbackResidueFieldEquiv` on `residue R r` for any pair `(r, s)` with
`f r = g s`. -/
theorem pullbackResidueFieldEquiv_symm_residue_mk [IsLocalRing R] [IsLocalHom g]
    (hg : Function.Surjective g) {r : R} {s : S} (h : f r = g s) :
    (f.pullbackResidueFieldEquiv g hg).symm (IsLocalRing.residue R r) =
      IsLocalRing.residue (f.pullback g) ⟨(r, s), h⟩ :=
  (f.pullbackResidueFieldEquiv g hg).symm_apply_apply
    (IsLocalRing.residue (f.pullback g) ⟨(r, s), h⟩)

end CommLocalPullback

/-! ### 3. Kernel equivalences, Jordan–Hölder length additivity, and chain-condition permanence -/

section KernelEquiv

variable {R S T : Type*} [Ring R] [Ring S] [Semiring T] (f : R →+* T) (g : S →+* T)

/-- **Additive kernel isomorphism of a fiber product**: `(0, s) ↦ s` identifies
`RingHom.ker (f.pullbackFst g)` with `RingHom.ker g` (inverse `s ↦ (0, s)`). -/
def kerPullbackFstAddEquiv : RingHom.ker (f.pullbackFst g) ≃+ RingHom.ker g where
  toFun x := ⟨f.pullbackSnd g x.1, by
    have hx : f x.1.1.1 = g x.1.1.2 := x.1.2
    have hx0 : x.1.1.1 = 0 := x.2
    rw [hx0, map_zero] at hx; exact hx.symm⟩
  invFun y := ⟨⟨(0, y.1), by change f 0 = g y.1; rw [map_zero]; exact (y.2 : g y.1 = 0).symm⟩, rfl⟩
  left_inv x := by ext : 2; exact Prod.ext x.2.symm rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := rfl

/-- Explicit coordinate formula for `RingHom.kerPullbackFstAddEquiv`. -/
@[simp, grind =] theorem coe_kerPullbackFstAddEquiv_apply (x : RingHom.ker (f.pullbackFst g)) :
    (f.kerPullbackFstAddEquiv g x : S) = x.1.1.2 := rfl

/-- Explicit coordinate formula for the inverse of `RingHom.kerPullbackFstAddEquiv`. -/
@[simp, grind =] theorem coe_kerPullbackFstAddEquiv_symm_apply (y : RingHom.ker g) :
    (((f.kerPullbackFstAddEquiv g).symm y : RingHom.ker (f.pullbackFst g)) : f.pullback g).1 =
      (0, (y : S)) := rfl

/-- **Compatibility of `RingHom.kerPullbackFstAddEquiv` with `(f.pullback g)`-scalar action**:
scaling by `p : f.pullback g` intertwines with scaling by `f.pullbackSnd g p` in `RingHom.ker g`. -/
@[grind =]
theorem kerPullbackFstAddEquiv_smul (p : f.pullback g) (x : RingHom.ker (f.pullbackFst g)) :
    f.kerPullbackFstAddEquiv g (p • x) = f.pullbackSnd g p • f.kerPullbackFstAddEquiv g x := by
  ext; rfl

/-- Multiplication form of `(f.pullback g)`-compatibility on `x ∈ RingHom.ker (f.pullbackFst g)`. -/
theorem kerPullbackFstAddEquiv_mul_mem (p : f.pullback g) {x : f.pullback g}
    (hx : x ∈ RingHom.ker (f.pullbackFst g)) :
    f.kerPullbackFstAddEquiv g ⟨p * x, Ideal.mul_mem_left _ p hx⟩ =
      f.pullbackSnd g p • f.kerPullbackFstAddEquiv g ⟨x, hx⟩ := by
  ext; rfl

/-- **Bijective `(f.pullbackSnd g)`-semilinear kernel equivalence**: packages
`RingHom.kerPullbackFstAddEquiv` as a semilinear map `ker (f.pullbackFst g) →ₛₗ[f.pullbackSnd g]
ker g` without overriding the canonical `S`-module structure on `RingHom.ker g`. -/
def kerPullbackFstSemilinearMap :
    RingHom.ker (f.pullbackFst g) →ₛₗ[f.pullbackSnd g] RingHom.ker g where
  toAddHom := (f.kerPullbackFstAddEquiv g).toAddHom
  map_smul' p x := f.kerPullbackFstAddEquiv_smul g p x

/-- Explicit coordinate formula for `RingHom.kerPullbackFstSemilinearMap`. -/
@[simp, grind =] theorem coe_kerPullbackFstSemilinearMap_apply (x : RingHom.ker (f.pullbackFst g)) :
    (f.kerPullbackFstSemilinearMap g x : S) = x.1.1.2 := rfl

/-- `RingHom.kerPullbackFstSemilinearMap f g` is bijective. -/
theorem kerPullbackFstSemilinearMap_bijective :
    Function.Bijective (f.kerPullbackFstSemilinearMap g) :=
  (f.kerPullbackFstAddEquiv g).bijective

end KernelEquiv

end RingHom

namespace AlgHom

section LengthAdditivity

variable {R₀ A B C : Type*} [CommRing R₀]
  [Ring A] [Algebra R₀ A] [Ring B] [Algebra R₀ B] [Ring C] [Algebra R₀ C]
  (f : A →ₐ[R₀] C) (g : B →ₐ[R₀] C)

/-- **`R₀`-linear kernel isomorphism of an algebra pullback**: restricting `f.pullbackSnd g` gives
`LinearMap.ker (f.pullbackFst g).toLinearMap ≃ₗ[R₀] LinearMap.ker g.toLinearMap`. -/
def kerPullbackFstLinearEquiv :
    LinearMap.ker (f.pullbackFst g).toLinearMap ≃ₗ[R₀] LinearMap.ker g.toLinearMap :=
  { (f : A →+* C).kerPullbackFstAddEquiv (g : B →+* C) with
    map_smul' := fun _ _ ↦ rfl }

/-- Explicit coordinate formula for `AlgHom.kerPullbackFstLinearEquiv`. -/
@[grind =]
theorem coe_kerPullbackFstLinearEquiv_apply (x : LinearMap.ker (f.pullbackFst g).toLinearMap) :
    (f.kerPullbackFstLinearEquiv g x : B) = x.1.1.2 := rfl

/-- Explicit coordinate formula for the inverse of `AlgHom.kerPullbackFstLinearEquiv`. -/
@[grind =]
theorem coe_kerPullbackFstLinearEquiv_symm_apply (y : LinearMap.ker g.toLinearMap) :
    (((f.kerPullbackFstLinearEquiv g).symm y :
      LinearMap.ker (f.pullbackFst g).toLinearMap) : f.pullback g).1 = (0, (y : B)) := rfl

/-- **Unconditional Jordan–Hölder length decomposition of an algebra pullback**: for `R₀`-algebra
homomorphisms `f : A →ₐ[R₀] C` and surjective `g : B →ₐ[R₀] C`, `Module.length R₀ (f.pullback g) =
Module.length R₀ A + Module.length R₀ (LinearMap.ker g.toLinearMap)` in `ℕ∞`. -/
theorem length_pullback_eq_add_ker (hg : Function.Surjective g) :
    Module.length R₀ (f.pullback g) =
      Module.length R₀ A + Module.length R₀ (LinearMap.ker g.toLinearMap) := by
  have hex : Module.length R₀ (f.pullback g) =
      Module.length R₀ (LinearMap.ker (f.pullbackFst g).toLinearMap) + Module.length R₀ A :=
    Module.length_eq_add_of_exact
      (LinearMap.ker (f.pullbackFst g).toLinearMap).subtype (f.pullbackFst g).toLinearMap
      (Submodule.subtype_injective _) (f.surjective_pullbackFst_of_surjective g hg)
      (LinearMap.exact_subtype_ker_map _)
  rw [hex, (f.kerPullbackFstLinearEquiv g).length_eq, add_comm]

/-- **Unconditional Jordan–Hölder length additivity of an algebra pullback**: for `R₀`-algebra
homomorphisms `f : A →ₐ[R₀] C` and surjective `g : B →ₐ[R₀] C`,
`Module.length R₀ (f.pullback g) + Module.length R₀ C = Module.length R₀ A + Module.length R₀ B`. -/
theorem length_pullback_add_length_eq (hg : Function.Surjective g) :
    Module.length R₀ (f.pullback g) + Module.length R₀ C =
      Module.length R₀ A + Module.length R₀ B := by
  have hB : Module.length R₀ B =
      Module.length R₀ (LinearMap.ker g.toLinearMap) + Module.length R₀ C :=
    Module.length_eq_add_of_exact
      (LinearMap.ker g.toLinearMap).subtype g.toLinearMap
      (Submodule.subtype_injective _) hg (LinearMap.exact_subtype_ker_map _)
  rw [f.length_pullback_eq_add_ker g hg, hB, add_assoc]

end LengthAdditivity

end AlgHom

namespace RingHom

/-- When `R` and `S` are associative local rings, `T` is a nontrivial associative ring, and
`g : S →+* T` is surjective, `f.pullback g` is a local ring (`g` is automatically local). -/
theorem isLocalRing_pullback_of_surjective {R S T : Type*} [Ring R] [Ring S] [Ring T]
    (f : R →+* T) (g : S →+* T) [IsLocalRing R] [IsLocalRing S] [Nontrivial T]
    (hg : Function.Surjective g) : IsLocalRing (f.pullback g) :=
  have : IsLocalHom g := IsLocalHom.of_surjective_ring hg
  f.isLocalRing_pullback g

section Permanence

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (f : R →+* T) (g : S →+* T)

private noncomputable def quotientKerPullbackFstSemilinearMap
    (hsurj₁ : Function.Surjective (f.pullbackFst g)) :
    (f.pullback g ⧸ RingHom.ker (f.pullbackFst g)) →ₛₗ[f.pullbackFst g] R where
  toFun := RingHom.quotientKerEquivOfSurjective hsurj₁
  map_add' := map_add _
  map_smul' p x := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact map_mul (RingHom.quotientKerEquivOfSurjective hsurj₁)
      (Ideal.Quotient.mk _ p) (Ideal.Quotient.mk _ y)

private theorem quotientKerPullbackFstSemilinearMap_bijective
    (hsurj₁ : Function.Surjective (f.pullbackFst g)) :
    Function.Bijective (quotientKerPullbackFstSemilinearMap f g hsurj₁) :=
  (RingHom.quotientKerEquivOfSurjective hsurj₁).bijective

/-- **Two-way Noetherian permanence for surjective fiber products**: when `f : R →+* T` and
`g : S →+* T` are surjective, `IsNoetherianRing (f.pullback g) ↔ IsNoetherianRing R ∧
IsNoetherianRing S`. -/
theorem isNoetherianRing_pullback_iff (hf : Function.Surjective f) (hg : Function.Surjective g) :
    IsNoetherianRing (f.pullback g) ↔ IsNoetherianRing R ∧ IsNoetherianRing S := by
  have hsurj₁ : Function.Surjective (f.pullbackFst g) := f.surjective_pullbackFst_of_surjective g hg
  have hsurj₂ : Function.Surjective (f.pullbackSnd g) := f.surjective_pullbackSnd_of_surjective g hf
  have : RingHomSurjective (f.pullbackFst g) := ⟨hsurj₁⟩
  have : RingHomSurjective (f.pullbackSnd g) := ⟨hsurj₂⟩
  refine ⟨fun _ ↦ ⟨isNoetherianRing_of_surjective _ _ _ hsurj₁,
    isNoetherianRing_of_surjective _ _ _ hsurj₂⟩, fun ⟨hR, _⟩ ↦ ?_⟩
  rw [isNoetherianRing_iff, isNoetherian_iff_submodule_quotient (RingHom.ker (f.pullbackFst g))]
  refine ⟨?_, ?_⟩
  · rw [LinearMap.isNoetherian_iff_of_bijective (f.kerPullbackFstSemilinearMap g)
      (f.kerPullbackFstSemilinearMap_bijective g)]
    infer_instance
  · rw [LinearMap.isNoetherian_iff_of_bijective (quotientKerPullbackFstSemilinearMap f g hsurj₁)
      (quotientKerPullbackFstSemilinearMap_bijective f g hsurj₁)]
    exact isNoetherianRing_iff.mp hR

/-- **Two-way Artinian permanence for surjective fiber products**: when `f : R →+* T` and
`g : S →+* T` are surjective, `IsArtinianRing (f.pullback g) ↔ IsArtinianRing R ∧
IsArtinianRing S`. -/
theorem isArtinianRing_pullback_iff (hf : Function.Surjective f) (hg : Function.Surjective g) :
    IsArtinianRing (f.pullback g) ↔ IsArtinianRing R ∧ IsArtinianRing S := by
  have hsurj₁ : Function.Surjective (f.pullbackFst g) := f.surjective_pullbackFst_of_surjective g hg
  have hsurj₂ : Function.Surjective (f.pullbackSnd g) := f.surjective_pullbackSnd_of_surjective g hf
  have : RingHomSurjective (f.pullbackFst g) := ⟨hsurj₁⟩
  have : RingHomSurjective (f.pullbackSnd g) := ⟨hsurj₂⟩
  refine ⟨fun _ ↦ ⟨hsurj₁.isArtinianRing, hsurj₂.isArtinianRing⟩, fun ⟨hR, _⟩ ↦ ?_⟩
  change IsArtinian (f.pullback g) (f.pullback g)
  rw [isArtinian_iff_submodule_quotient (RingHom.ker (f.pullbackFst g))]
  refine ⟨?_, ?_⟩
  · rw [LinearMap.isArtinian_iff_of_bijective (f.kerPullbackFstSemilinearMap g)
      (f.kerPullbackFstSemilinearMap_bijective g)]
    infer_instance
  · rw [LinearMap.isArtinian_iff_of_bijective (quotientKerPullbackFstSemilinearMap f g hsurj₁)
      (quotientKerPullbackFstSemilinearMap_bijective f g hsurj₁)]
    exact hR

/-- **Noetherian local pullback permanence**: if `R` and `S` are Noetherian commutative local rings,
`T` is nontrivial, and `f, g` are surjective, then `f.pullback g` is a Noetherian local ring. -/
theorem isLocalRing_and_isNoetherianRing_pullback [IsLocalRing R] [IsLocalRing S]
    [IsNoetherianRing R] [IsNoetherianRing S] [Nontrivial T]
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    IsLocalRing (f.pullback g) ∧ IsNoetherianRing (f.pullback g) :=
  ⟨f.isLocalRing_pullback_of_surjective g hg,
    (f.isNoetherianRing_pullback_iff g hf hg).mpr ⟨inferInstance, inferInstance⟩⟩

/-- **Artinian local pullback permanence**: if `R` and `S` are Artinian commutative local rings,
`T` is nontrivial, and `f, g` are surjective, then `f.pullback g` is an Artinian local ring. -/
theorem isLocalRing_and_isArtinianRing_pullback [IsLocalRing R] [IsLocalRing S]
    [IsArtinianRing R] [IsArtinianRing S] [Nontrivial T]
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    IsLocalRing (f.pullback g) ∧ IsArtinianRing (f.pullback g) :=
  ⟨f.isLocalRing_pullback_of_surjective g hg,
    (f.isArtinianRing_pullback_iff g hf hg).mpr ⟨inferInstance, inferInstance⟩⟩

end Permanence

end RingHom

/-! ### 4. Cuspidal gluing and non-surjective permanence failure witnesses -/

namespace PowerSeries

section CuspidalGluing

/-- **First-order Taylor quotient**: `R⟦X⟧ →+* R[ε]` sending `∑ a_n X^n ↦ a_0 + a_1 ε`. -/
noncomputable def toDualNumber {R : Type*} [CommSemiring R] : R⟦X⟧ →+* R[ε] where
  toFun φ := TrivSqZeroExt.inl (constantCoeff φ) + TrivSqZeroExt.inr (coeff 1 φ)
  map_one' := by ext <;> simp [coeff_one]
  map_mul' φ ψ := by ext <;> simp [coeff_one_mul, mul_comm, add_comm]
  map_zero' := by ext <;> simp
  map_add' φ ψ := by ext <;> simp

/-- Explicit decomposition of `PowerSeries.toDualNumber` into scalar and infinitesimal parts. -/
theorem toDualNumber_def {R : Type*} [CommSemiring R] (φ : R⟦X⟧) :
    toDualNumber φ = TrivSqZeroExt.inl (constantCoeff φ) + TrivSqZeroExt.inr (coeff 1 φ) := rfl

/-- The scalar part of `PowerSeries.toDualNumber φ` is `constantCoeff φ`. -/
@[simp, grind =] theorem fst_toDualNumber {R : Type*} [CommSemiring R] (φ : R⟦X⟧) :
    (toDualNumber φ).fst = constantCoeff φ := by simp [toDualNumber_def]

/-- The infinitesimal part of `PowerSeries.toDualNumber φ` is `coeff 1 φ`. -/
@[simp, grind =] theorem snd_toDualNumber {R : Type*} [CommSemiring R] (φ : R⟦X⟧) :
    (toDualNumber φ).snd = coeff 1 φ := by simp [toDualNumber_def]

/-- `PowerSeries.toDualNumber` is surjective over every commutative semiring `R`. -/
theorem toDualNumber_surjective {R : Type*} [CommSemiring R] :
    Function.Surjective (toDualNumber : R⟦X⟧ →+* R[ε]) := fun z ↦
  ⟨C z.fst + C z.snd * X, by ext <;> simp [coeff_X]⟩

/-- **Cuspidal power-series subring**: `R + X^2 R⟦X⟧ = {φ ∈ R⟦X⟧ | coeff 1 φ = 0}`. -/
def cuspidalSubring (R : Type*) [CommRing R] : Subring R⟦X⟧ where
  carrier := {φ | coeff 1 φ = 0}
  mul_mem' {φ ψ} hφ hψ := by
    change coeff 1 (φ * ψ) = 0; rw [coeff_one_mul, hφ, hψ, zero_mul, zero_mul, add_zero]
  one_mem' := by change coeff 1 (1 : R⟦X⟧) = 0; simp [coeff_one]
  add_mem' {φ ψ} hφ hψ := by change coeff 1 (φ + ψ) = 0; rw [map_add, hφ, hψ, add_zero]
  zero_mem' := map_zero _
  neg_mem' {φ} hφ := by change coeff 1 (-φ) = 0; rw [map_neg, hφ, neg_zero]

/-- Carrier set of `PowerSeries.cuspidalSubring R`. -/
theorem cuspidalSubring_def (R : Type*) [CommRing R] :
    (cuspidalSubring R : Set R⟦X⟧) = {φ | coeff 1 φ = 0} := rfl

/-- A power series `φ` belongs to `PowerSeries.cuspidalSubring R` iff `coeff 1 φ = 0`. -/
@[simp, grind =] theorem mem_cuspidalSubring_iff {R : Type*} [CommRing R] {φ : R⟦X⟧} :
    φ ∈ cuspidalSubring R ↔ coeff 1 φ = 0 := Iff.rfl

/-- Additive decomposition characterization `R + X^2 R⟦X⟧` of `PowerSeries.cuspidalSubring R`. -/
theorem mem_cuspidalSubring_iff_exists {R : Type*} [CommRing R] {φ : R⟦X⟧} :
    φ ∈ cuspidalSubring R ↔ ∃ (c : R) (g : R⟦X⟧), φ = C c + X ^ 2 * g := by
  rw [mem_cuspidalSubring_iff]
  refine ⟨fun hφ ↦ ⟨constantCoeff φ, mk fun n ↦ coeff (n + 2) φ, ?_⟩, ?_⟩
  · ext n; match n with
    | 0 => simp
    | 1 => simpa [coeff_X_pow_mul'] using hφ
    | n + 2 => simp [coeff_X_pow_mul']
  · rintro ⟨c, g, rfl⟩; simp [coeff_X_pow_mul']

/-- **Isomorphism between the cuspidal fiber product `R ×_{R[ε]} R⟦X⟧` and `R + X^2 R⟦X⟧`**
induced by the second projection. -/
noncomputable def cuspidalPullbackEquiv (R : Type*) [CommRing R] :
    (algebraMap R R[ε]).pullback (toDualNumber : R⟦X⟧ →+* R[ε]) ≃+* cuspidalSubring R where
  toFun x := ⟨x.1.2, by
    rw [mem_cuspidalSubring_iff]
    have hx : algebraMap R R[ε] x.1.1 = toDualNumber x.1.2 := x.2
    have hsnd := congrArg TrivSqZeroExt.snd hx
    rwa [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl,
      snd_toDualNumber, eq_comm] at hsnd⟩
  invFun φ := ⟨(constantCoeff φ.1, φ.1), by
    change algebraMap R R[ε] (constantCoeff φ.1) = toDualNumber φ.1
    ext
    · rw [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl, fst_toDualNumber]
    · rw [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl, snd_toDualNumber]
      exact φ.2.symm⟩
  left_inv x := by
    ext : 1; refine Prod.ext ?_ rfl
    have hx : algebraMap R R[ε] x.1.1 = toDualNumber x.1.2 := x.2
    have hfst := congrArg TrivSqZeroExt.fst hx
    rwa [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl,
      fst_toDualNumber, eq_comm] at hfst
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Forward evaluation of `PowerSeries.cuspidalPullbackEquiv R` extracts the second coordinate. -/
@[simp, grind =] theorem coe_cuspidalPullbackEquiv_apply {R : Type*} [CommRing R]
    (x : (algebraMap R R[ε]).pullback (toDualNumber : R⟦X⟧ →+* R[ε])) :
    (cuspidalPullbackEquiv R x : R⟦X⟧) = x.1.2 := rfl

/-- Inverse evaluation of `PowerSeries.cuspidalPullbackEquiv R` sends `φ` to
`(constantCoeff φ.1, φ.1)`. -/
@[simp, grind =]
theorem coe_cuspidalPullbackEquiv_symm_apply {R : Type*} [CommRing R] (φ : cuspidalSubring R) :
    ((cuspidalPullbackEquiv R).symm φ :
      (algebraMap R R[ε]).pullback (toDualNumber : R⟦X⟧ →+* R[ε])).1 =
      (constantCoeff φ.1, φ.1) := rfl

/-- Over any field `K`, the cuspidal fiber product `K ×_{K[ε]} K⟦X⟧` is a local ring. -/
theorem isLocalRing_cuspidalPullback (K : Type*) [Field K] :
    IsLocalRing ((algebraMap K K[ε]).pullback (toDualNumber : K⟦X⟧ →+* K[ε])) :=
  (algebraMap K K[ε]).isLocalRing_pullback_of_surjective toDualNumber toDualNumber_surjective

/-- Over any field `K`, the cuspidal fiber product `K ×_{K[ε]} K⟦X⟧` is an integral domain. -/
theorem isDomain_cuspidalPullback (K : Type*) [Field K] :
    IsDomain ((algebraMap K K[ε]).pullback (toDualNumber : K⟦X⟧ →+* K[ε])) :=
  (cuspidalPullbackEquiv K).toMulEquiv.isDomain (cuspidalSubring K)

/-- The nonzero nonunit cuspidal element `(0, X^2)` inside `R ×_{R[ε]} R⟦X⟧`. -/
noncomputable def cuspidalXSqWitness (R : Type*) [CommRing R] :
    (algebraMap R R[ε]).pullback (toDualNumber : R⟦X⟧ →+* R[ε]) :=
  ⟨(0, X ^ 2), by change algebraMap R R[ε] 0 = toDualNumber (X ^ 2); ext <;> simp⟩

/-- Underlying pair of `PowerSeries.cuspidalXSqWitness R` is `(0, X ^ 2)`. -/
@[simp, grind =] theorem coe_cuspidalXSqWitness (R : Type*) [CommRing R] :
    (cuspidalXSqWitness R).1 = ((0 : R), (X : R⟦X⟧) ^ 2) := rfl

/-- Over any nontrivial domain `R`, `(0, X^2)` is nonzero in `R ×_{R[ε]} R⟦X⟧`. -/
theorem cuspidalXSqWitness_ne_zero (R : Type*) [CommRing R] [IsDomain R] :
    cuspidalXSqWitness R ≠ 0 := fun hw0 ↦
  pow_ne_zero 2 X_ne_zero (congrArg (fun z ↦ z.1.2) hw0)

/-- Over any nontrivial ring `R`, `(0, X^2)` is not a unit in `R ×_{R[ε]} R⟦X⟧`. -/
theorem not_isUnit_cuspidalXSqWitness (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsUnit (cuspidalXSqWitness R) := fun hu ↦
  not_isUnit_zero (M₀ := R) (hu.map ((algebraMap R R[ε]).pullbackFst toDualNumber))

/-- Over any field `K`, the local integral domain `K ×_{K[ε]} K⟦X⟧` is not a field, witnessed by
the nonzero nonunit `(0, X^2)` (`PowerSeries.cuspidalXSqWitness K`). -/
theorem not_isField_cuspidalPullback (K : Type*) [Field K] :
    ¬ IsField ((algebraMap K K[ε]).pullback (toDualNumber : K⟦X⟧ →+* K[ε])) := fun hF ↦ by
  obtain ⟨u, hu⟩ := hF.mul_inv_cancel (cuspidalXSqWitness_ne_zero K)
  exact not_isUnit_cuspidalXSqWitness K (IsUnit.of_mul_eq_one u hu)

/-- **Cuspidal local ring over `ℚ`**: `ℚ ×_{ℚ[ε]} ℚ⟦X⟧` is a local ring. -/
theorem isLocalRing_cuspidalPullback_rat :
    IsLocalRing ((algebraMap ℚ ℚ[ε]).pullback (toDualNumber : ℚ⟦X⟧ →+* ℚ[ε])) :=
  isLocalRing_cuspidalPullback ℚ

/-- **Cuspidal integral domain over `ℚ`**: `ℚ ×_{ℚ[ε]} ℚ⟦X⟧` is an integral domain. -/
theorem isDomain_cuspidalPullback_rat :
    IsDomain ((algebraMap ℚ ℚ[ε]).pullback (toDualNumber : ℚ⟦X⟧ →+* ℚ[ε])) :=
  isDomain_cuspidalPullback ℚ

/-- **Cuspidal non-field witness over `ℚ`**: `ℚ ×_{ℚ[ε]} ℚ⟦X⟧` is not a field. -/
theorem not_isField_cuspidalPullback_rat :
    ¬ IsField ((algebraMap ℚ ℚ[ε]).pullback (toDualNumber : ℚ⟦X⟧ →+* ℚ[ε])) :=
  not_isField_cuspidalPullback ℚ

end CuspidalGluing

end PowerSeries

namespace RatFunc

section NonSurjectivePermanenceFailure

/-- Constant-term augmentation `(RatFunc K)[ε] →+* RatFunc K` sending `u + v ε ↦ u`. -/
noncomputable abbrev dualNumberFstHom (K : Type*) [Field K] : (RatFunc K)[ε] →+* RatFunc K :=
  TrivSqZeroExt.fstHom (RatFunc K) (RatFunc K) (RatFunc K)

/-- The augmentation `RatFunc.dualNumberFstHom K : (RatFunc K)[ε] →+* RatFunc K` is surjective. -/
theorem dualNumberFstHom_surjective (K : Type*) [Field K] :
    Function.Surjective (dualNumberFstHom K) := fun u ↦
  ⟨TrivSqZeroExt.inl u, TrivSqZeroExt.fst_inl (M := RatFunc K) u⟩

/-- **Order embedding of `K`-subspaces of `K(X)` into ideals of `K ×_{K(X)} (K(X)[ε])`**:
maps `W ⊆ K(X)` to `I_W = {(0, w ε) | w ∈ W}`, recovering `W = {w ∈ K(X) | (0, w ε) ∈ I_W}`. -/
noncomputable def subspaceToPullbackIdealOrderEmb (K : Type*) [Field K] :
    Submodule K (RatFunc K) ↪o
      Ideal ((algebraMap K (RatFunc K)).pullback (dualNumberFstHom K)) where
  toFun W :=
    { carrier := {x | x.1.1 = 0 ∧ x.1.2.snd ∈ W}
      add_mem' := fun hx hy ↦ ⟨by simp [hx.1, hy.1], by simpa using W.add_mem hx.2 hy.2⟩
      zero_mem' := ⟨rfl, W.zero_mem⟩
      smul_mem' := fun p x hx ↦ by
        refine ⟨by change p.1.1 * x.1.1 = 0; rw [hx.1, mul_zero], ?_⟩
        change p.1.2.fst * x.1.2.snd + p.1.2.snd * x.1.2.fst ∈ W
        have hp : algebraMap K (RatFunc K) p.1.1 = p.1.2.fst := p.2
        have hx_fst : x.1.2.fst = 0 := by
          have hx_eq : algebraMap K (RatFunc K) x.1.1 = x.1.2.fst := x.2
          rw [hx.1, map_zero] at hx_eq; exact hx_eq.symm
        rw [← hp, hx_fst, mul_zero, add_zero, ← Algebra.smul_def]
        exact W.smul_mem p.1.1 hx.2 }
  inj' W₁ W₂ hW := by
    ext v
    let xv : (algebraMap K (RatFunc K)).pullback (dualNumberFstHom K) :=
      ⟨(0, TrivSqZeroExt.inr v), by
        change algebraMap K (RatFunc K) 0 = (TrivSqZeroExt.inr v : (RatFunc K)[ε]).fst; simp⟩
    simpa [xv] using (SetLike.ext_iff.mp hW xv)
  map_rel_iff' {W₁ W₂} := by
    refine ⟨fun h v hv ↦ ?_, fun h x hx ↦ ⟨hx.1, h hx.2⟩⟩
    let xv : (algebraMap K (RatFunc K)).pullback (dualNumberFstHom K) :=
      ⟨(0, TrivSqZeroExt.inr v), by
        change algebraMap K (RatFunc K) 0 = (TrivSqZeroExt.inr v : (RatFunc K)[ε]).fst; simp⟩
    exact (h ⟨rfl, hv⟩ : xv ∈ _).2

/-- Membership criterion for the ideal `RatFunc.subspaceToPullbackIdealOrderEmb K W`. -/
@[grind =] theorem mem_subspaceToPullbackIdealOrderEmb_iff {K : Type*} [Field K]
    {W : Submodule K (RatFunc K)}
    {x : (algebraMap K (RatFunc K)).pullback (dualNumberFstHom K)} :
    x ∈ subspaceToPullbackIdealOrderEmb K W ↔ x.1.1 = 0 ∧ x.1.2.snd ∈ W := Iff.rfl

/-- Over any field `K`, the fiber product `K ×_{K(X)} (K(X)[ε])` is a local ring. -/
theorem isLocalRing_pullback_dualNumber (K : Type*) [Field K] :
    IsLocalRing ((algebraMap K (RatFunc K)).pullback (dualNumberFstHom K)) :=
  (algebraMap K (RatFunc K)).isLocalRing_pullback_of_surjective (dualNumberFstHom K)
    (dualNumberFstHom_surjective K)

/-- Over any field `K`, the local pullback `K ×_{K(X)} (K(X)[ε])` is not a Noetherian ring. -/
theorem not_isNoetherianRing_pullback_dualNumber (K : Type*) [Field K] :
    ¬ IsNoetherianRing ((algebraMap K (RatFunc K)).pullback (dualNumberFstHom K)) := fun hnoeth ↦ by
  have : IsNoetherian K (RatFunc K) :=
    isNoetherian_iff.mpr ((subspaceToPullbackIdealOrderEmb K).dual.wellFounded hnoeth.wf)
  have : IsNoetherian K (Polynomial K) := isNoetherian_of_injective
    (IsScalarTower.toAlgHom K (Polynomial K) (RatFunc K)).toLinearMap
    (FaithfulSMul.algebraMap_injective (Polynomial K) (RatFunc K))
  exact Polynomial.not_finite (Module.IsNoetherian.finite K (Polynomial K))

/-- Over any field `K`, the local pullback `K ×_{K(X)} (K(X)[ε])` is not an Artinian ring. -/
theorem not_isArtinianRing_pullback_dualNumber (K : Type*) [Field K] :
    ¬ IsArtinianRing ((algebraMap K (RatFunc K)).pullback (dualNumberFstHom K)) := fun hart ↦ by
  have : IsArtinian K (RatFunc K) := (subspaceToPullbackIdealOrderEmb K).wellFounded hart
  have : IsArtinian K (Polynomial K) := isArtinian_of_injective
    (IsScalarTower.toAlgHom K (Polynomial K) (RatFunc K)).toLinearMap
    (FaithfulSMul.algebraMap_injective (Polynomial K) (RatFunc K))
  let chain : ℕ →o (Submodule K (Polynomial K))ᵒᵈ :=
    { toFun := fun n ↦ OrderDual.toDual ((Ideal.span {Polynomial.X ^ n}).restrictScalars K)
      monotone' := fun m n hmn ↦ fun _ hp ↦
        Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow Polynomial.X hmn) hp }
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes chain
  have heq : (Ideal.span {Polynomial.X ^ n} : Ideal (Polynomial K)).restrictScalars K =
      (Ideal.span {Polynomial.X ^ (n + 1)} : Ideal (Polynomial K)).restrictScalars K :=
    congrArg OrderDual.ofDual (hn (n + 1) (Nat.le_succ n))
  have hmem : (Polynomial.X : Polynomial K) ^ n ∈
      (Ideal.span {Polynomial.X ^ (n + 1)} : Ideal (Polynomial K)) := by
    change (Polynomial.X : Polynomial K) ^ n ∈
      ((Ideal.span {Polynomial.X ^ (n + 1)} : Ideal (Polynomial K)).restrictScalars K)
    rw [← heq]; exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
  have hq' : (Polynomial.X : Polynomial K) ^ n * 1 =
      (Polynomial.X : Polynomial K) ^ n * (Polynomial.X * q) := by
    rw [mul_one, ← mul_assoc, ← pow_succ, hq]
  exact Polynomial.not_isUnit_X
    (IsUnit.of_mul_eq_one q (mul_left_cancel₀ (pow_ne_zero n Polynomial.X_ne_zero) hq').symm)

/-- `ℚ` is a local ring. -/
theorem isLocalRing_rat : IsLocalRing ℚ := inferInstance

/-- `ℚ` is an Artinian ring. -/
theorem isArtinianRing_rat : IsArtinianRing ℚ := inferInstance

/-- `(RatFunc ℚ)[ε]` is a local ring. -/
theorem isLocalRing_dualNumber_rat : IsLocalRing (RatFunc ℚ)[ε] := inferInstance

/-- `(RatFunc ℚ)[ε]` is an Artinian ring. -/
theorem isArtinianRing_dualNumber_rat : IsArtinianRing (RatFunc ℚ)[ε] := inferInstance

/-- `RatFunc.dualNumberFstHom ℚ : (RatFunc ℚ)[ε] →+* RatFunc ℚ` is surjective. -/
theorem dualNumberFstHom_surjective_rat : Function.Surjective (dualNumberFstHom ℚ) :=
  dualNumberFstHom_surjective ℚ

private theorem algebraMap_rat_ratFunc_eq :
    (algebraMap ℚ (RatFunc ℚ)) =
      (@algebraMap ℚ (RatFunc ℚ) _ _ (instAlgebraOfPolynomial ℚ ℚ)) :=
  RingHom.ext fun q ↦ by simp

/-- `ℚ ×_{ℚ(X)} (ℚ(X)[ε])` is a local ring. -/
theorem isLocalRing_pullback_dualNumber_rat :
    IsLocalRing ((algebraMap ℚ (RatFunc ℚ)).pullback (dualNumberFstHom ℚ)) := by
  rw [algebraMap_rat_ratFunc_eq]
  exact isLocalRing_pullback_dualNumber ℚ

/-- **Non-surjective Noetherian permanence failure**: although `ℚ` and `(RatFunc ℚ)[ε]` are
Artinian (hence Noetherian) local rings and `dualNumberFstHom ℚ` is surjective, the local pullback
`ℚ ×_{ℚ(X)} (ℚ(X)[ε])` along `ℚ →+* RatFunc ℚ` is not Noetherian. -/
theorem not_isNoetherianRing_pullback_dualNumber_rat :
    ¬ IsNoetherianRing ((algebraMap ℚ (RatFunc ℚ)).pullback (dualNumberFstHom ℚ)) := by
  rw [algebraMap_rat_ratFunc_eq]
  exact not_isNoetherianRing_pullback_dualNumber ℚ

/-- **Non-surjective Artinian permanence failure**: although `ℚ` and `(RatFunc ℚ)[ε]` are Artinian
local rings and `dualNumberFstHom ℚ` is surjective, the local pullback `ℚ ×_{ℚ(X)} (ℚ(X)[ε])` along
`ℚ →+* RatFunc ℚ` is not Artinian. -/
theorem not_isArtinianRing_pullback_dualNumber_rat :
    ¬ IsArtinianRing ((algebraMap ℚ (RatFunc ℚ)).pullback (dualNumberFstHom ℚ)) := by
  rw [algebraMap_rat_ratFunc_eq]
  exact not_isArtinianRing_pullback_dualNumber ℚ

end NonSurjectivePermanenceFailure

end RatFunc
