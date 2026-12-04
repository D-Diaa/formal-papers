module

public import TauCeti.RingTheory.Perfectoid.UniformTilt.CharP
public import PaperLib.RingTheory.WittVector.CuntzDeninger

import TauCeti.RingTheory.Perfectoid.UniformTilt.Pair
import TauCeti.RingTheory.Perfectoid.UniformTilt.Tate
import TauCeti.RingTheory.Perfectoid.UniformTilt.OfHom
import TauCeti.RingTheory.Perfectoid.Padic
import TauCeti.RingTheory.Perfectoid.PerfectRing
import TauCeti.RingTheory.Perfectoid.Basic
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.CharP.Subring

/-!
# Integral Closedness of the Integral Tilt and the Dwork–Cuntz–Deninger Witt Bridge

This module develops the interoperability bridge between the integral tilt `uniformTilt.plusSubring`
of a complete Hausdorff uniform Tate ring and the Dwork / Cuntz–Deninger ghost descriptions of
`p`-typical Witt vectors.

## Main results

### 1. Integral Closedness of `uniformTilt.plusSubring`
* `RingTheory.UniformTiltWittInterop.plusSubring_isIntegrallyClosed_in_tilt`:
  `IsIntegrallyClosedIn (uniformTilt.plusSubring p h) (uniformTilt p B)` when `uniformTilt p B` is
  a Tate ring.
* `RingTheory.UniformTiltWittInterop.integralClosure_plusSubring_eq_bot`,
  `RingTheory.UniformTiltWittInterop.integralClosure_plusSubring_toSubring_eq`, and
  `RingTheory.UniformTiltWittInterop.mem_plusSubring_of_isIntegral`: triviality of the
  integral closure of `uniformTilt.plusSubring p h` in `uniformTilt p B`.
* `RingTheory.UniformTiltWittInterop.mem_plusSubring_of_pow_mem_tilt`: unconditional
  root-closedness of `uniformTilt.plusSubring p h` without requiring `uniformTilt p B` to be Tate.
* `RingTheory.UniformTiltWittInterop.plusSubring_isIntegrallyClosed_of_sharp` and
  `RingTheory.UniformTiltWittInterop.isRingOfIntegralElements_plusSubring_of_sharp`: integral
  closedness and ring-of-integral-elements structure from a compatible pseudouniformizer.
* `RingTheory.UniformTiltWittInterop.plusSubring_powerBounded_eq_powerBoundedSubring`:
  identification of the integral tilt of `B°` with `(B♭)°`.
* `RingTheory.UniformTiltWittInterop.plusSubring_isIntegrallyClosed_of_charP`: direct transport of
  integral closedness in characteristic `p` along `uniformTilt.equivOfCharP`.
* `RingTheory.UniformTiltWittInterop.map_mem_plusSubring_of_isIntegral`: functorial integral
  closedness along continuous plus-preserving ring homomorphisms.

### 2. Dwork Ghost Subring, Frobenius-Lift Compatibility, and Cuntz–Deninger Bridge
* `RingTheory.UniformTiltWittInterop.dworkSubringEquivOfFrobeniusLift` and
  `RingTheory.UniformTiltWittInterop.dworkRingEquiv_frobeniusLift_compat`: canonical ring
  isomorphism between Dwork ghost subrings for distinct mod-`p` Frobenius lifts and compatibility
  with `WittVector.dworkRingEquiv`.
* `RingTheory.UniformTiltWittInterop.piMap_mem_dworkSubring`,
  `RingTheory.UniformTiltWittInterop.dworkSubringMap`, and
  `RingTheory.UniformTiltWittInterop.dworkSubringMapEquiv`: unconditional functoriality of Dwork
  ghost subrings along arbitrary ring homomorphisms via Dwork's ghost image theorem.
* `RingTheory.UniformTiltWittInterop.dworkSubring_toAddSubgroup_eq_cuntzDeningerX` and
  `RingTheory.UniformTiltWittInterop.dworkSubringEquivCuntzDeningerX`: additive identification of
  `WittVector.dworkSubring p σ` with `WittVector.cuntzDeningerX p R`.
* `RingTheory.UniformTiltWittInterop.isModPFrobeniusLift_iff_ghostMap_subset_dworkSubring` and
  `RingTheory.UniformTiltWittInterop.isModPFrobeniusLift_iff_teichmuller_mem_dworkSubring`: exact
  bidirectional Dwork characterizations of mod-`p` Frobenius lifts.

### 3. Canonical Frobenius Lifts and `p`-Regularity on Perfection Witt Rings
* `RingTheory.UniformTiltWittInterop.isSMulRegular_p_wittVector_of_perfectRing`: injectivity of
  multiplication by `p` on `WittVector p R` for any perfect ring `R` of characteristic `p`.
* `RingTheory.UniformTiltWittInterop.wittUniformTiltDworkEquiv`,
  `RingTheory.UniformTiltWittInterop.wittPlusSubringDworkEquiv`, and
  `RingTheory.UniformTiltWittInterop.wittPlusSubringDworkEquiv_congr_plusEquiv`: canonical Dwork
  isomorphisms for iterated Witt rings over `uniformTilt p B` and `uniformTilt.plusSubring p h`,
  compatible with `uniformTilt.plusEquiv`.

### 4. Counterexample for Non-Frobenius Endomorphisms
* `RingTheory.UniformTiltWittInterop.not_mem_dworkSubring_teichmuller_polynomial_zmod`:
  necessity of the mod-`p` Frobenius-lift hypothesis for `WittVector.dworkSubring`.
-/

public section

open TauCeti.Huber TauCeti.Perfectoid

namespace RingTheory.UniformTiltWittInterop

/-! ### 1. Integral Closedness of `plusSubring` Inside `uniformTilt` -/

section TiltPlusIntegralClosure

variable {p : ℕ} [hp : Fact p.Prime] {B : Type*} [CommRing B] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))]
  {Bplus : Subring B}

/-- When `uniformTilt p B` is a Tate ring, the integral tilt `uniformTilt.plusSubring p h` is
integrally closed in `uniformTilt p B`. -/
theorem plusSubring_isIntegrallyClosed_in_tilt [IsTateRing (uniformTilt p B)]
    (h : IsRingOfIntegralElements Bplus) :
    IsIntegrallyClosedIn (uniformTilt.plusSubring p h) (uniformTilt p B) :=
  uniformTilt.isIntegrallyClosedIn_plusSubring h

/-- When `uniformTilt p B` is a Tate ring, the integral closure of `uniformTilt.plusSubring p h` in
`uniformTilt p B` is `⊥`. -/
theorem integralClosure_plusSubring_eq_bot [IsTateRing (uniformTilt p B)]
    (h : IsRingOfIntegralElements Bplus) :
    integralClosure (uniformTilt.plusSubring p h) (uniformTilt p B) = ⊥ :=
  (IsIntegrallyClosedIn.integralClosure_eq_bot_iff (uniformTilt p B)
    (uniformTilt.plusSubring p h).subtype_injective).mpr
    (plusSubring_isIntegrallyClosed_in_tilt h)

/-- When `uniformTilt p B` is a Tate ring, the underlying subring of the integral closure of
`uniformTilt.plusSubring p h` in `uniformTilt p B` equals `uniformTilt.plusSubring p h`. -/
theorem integralClosure_plusSubring_toSubring_eq [IsTateRing (uniformTilt p B)]
    (h : IsRingOfIntegralElements Bplus) :
    (integralClosure (uniformTilt.plusSubring p h) (uniformTilt p B)).toSubring =
      uniformTilt.plusSubring p h := by
  rw [integralClosure_plusSubring_eq_bot h]
  ext x
  simp

/-- Any element of `uniformTilt p B` that is integral over `uniformTilt.plusSubring p h` lies in
`uniformTilt.plusSubring p h`, provided `uniformTilt p B` is a Tate ring. -/
theorem mem_plusSubring_of_isIntegral [IsTateRing (uniformTilt p B)]
    {h : IsRingOfIntegralElements Bplus} {x : uniformTilt p B}
    (hx : IsIntegral (uniformTilt.plusSubring p h) x) :
    x ∈ uniformTilt.plusSubring p h :=
  Subring.isIntegrallyClosedIn_iff.mp (plusSubring_isIntegrallyClosed_in_tilt h) hx

/-- Characterization of integrality over `uniformTilt.plusSubring p h` via the zeroth coordinate in
`Bplus`. -/
@[scoped simp]
theorem isIntegral_plusSubring_iff [IsTateRing (uniformTilt p B)]
    {h : IsRingOfIntegralElements Bplus} {x : uniformTilt p B} :
    IsIntegral (uniformTilt.plusSubring p h) x ↔ uniformTilt.coeff p B 0 x ∈ Bplus := by
  refine ⟨fun hx ↦ uniformTilt.mem_plusSubring_iff_coeff_zero.mp
    (mem_plusSubring_of_isIntegral hx), fun hx ↦ ?_⟩
  have hmem : x ∈ uniformTilt.plusSubring p h :=
    uniformTilt.mem_plusSubring_iff_coeff_zero.mpr hx
  exact isIntegral_algebraMap (x := (⟨x, hmem⟩ : uniformTilt.plusSubring p h))

/-- Unconditional root-closedness of the integral tilt: if `x ^ n ∈ uniformTilt.plusSubring p h`
for some `n > 0`, then `x ∈ uniformTilt.plusSubring p h`, without requiring `uniformTilt p B` to be
a Tate ring. -/
theorem mem_plusSubring_of_pow_mem_tilt {h : IsRingOfIntegralElements Bplus}
    {x : uniformTilt p B} {n : ℕ} (hn : 0 < n) (hx : x ^ n ∈ uniformTilt.plusSubring p h) :
    x ∈ uniformTilt.plusSubring p h := by
  rw [uniformTilt.mem_plusSubring_iff_coeff_zero] at hx ⊢
  rw [map_pow] at hx
  exact h.mem_of_pow_mem hn hx

/-- A compatible system `ϖ : uniformTilt p B` whose zeroth coordinate is a pseudouniformizer of
`B` endows `uniformTilt p B` with a Tate ring structure. -/
theorem isTateRing_uniformTilt_of_sharp {ϖ : uniformTilt p B}
    (hϖ : IsPseudoUniformizer (uniformTilt.coeff p B 0 ϖ)) :
    IsTateRing (uniformTilt p B) :=
  uniformTilt.isTateRing_of_sharp hϖ

/-- If `uniformTilt p B` admits an element `ϖ` whose zeroth coordinate is a pseudouniformizer of
`B`, then `uniformTilt p B` is a Tate ring and `uniformTilt.plusSubring p h` is integrally closed in
`uniformTilt p B`. -/
theorem plusSubring_isIntegrallyClosed_of_sharp (h : IsRingOfIntegralElements Bplus)
    {ϖ : uniformTilt p B} (hϖ : IsPseudoUniformizer (uniformTilt.coeff p B 0 ϖ)) :
    IsIntegrallyClosedIn (uniformTilt.plusSubring p h) (uniformTilt p B) := by
  have : IsTateRing (uniformTilt p B) := isTateRing_uniformTilt_of_sharp hϖ
  exact plusSubring_isIntegrallyClosed_in_tilt h

/-- If `uniformTilt p B` admits an element `ϖ` whose zeroth coordinate is a pseudouniformizer of
`B`, then `uniformTilt.plusSubring p h` is a ring of integral elements of `uniformTilt p B`. -/
theorem isRingOfIntegralElements_plusSubring_of_sharp (h : IsRingOfIntegralElements Bplus)
    {ϖ : uniformTilt p B} (hϖ : IsPseudoUniformizer (uniformTilt.coeff p B 0 ϖ)) :
    let := isTateRing_uniformTilt_of_sharp hϖ
    IsRingOfIntegralElements (uniformTilt.plusSubring p h) := by
  have : IsTateRing (uniformTilt p B) := isTateRing_uniformTilt_of_sharp hϖ
  exact uniformTilt.isRingOfIntegralElements_plusSubring h

/-- When `uniformTilt p B` is a Tate ring, the integral tilt of the power-bounded subring `B°`
coincides with the power-bounded subring of `uniformTilt p B`. -/
@[scoped simp]
theorem plusSubring_powerBounded_eq_powerBoundedSubring [IsTateRing (uniformTilt p B)] :
    uniformTilt.plusSubring p (isRingOfIntegralElements_powerBoundedSubring B) =
      powerBoundedSubring (uniformTilt p B) :=
  le_antisymm (uniformTilt.plusSubring_le_powerBoundedSubring _)
    uniformTilt.powerBoundedSubring_le_plusSubring

/-- In characteristic `p`, when `B` is perfect, `uniformTilt.plusSubring p h` is integrally closed
in `uniformTilt p B` by transporting `h.isIntegrallyClosedIn` along `uniformTilt.equivOfCharP p B`,
without requiring `[IsTateRing (uniformTilt p B)]`. -/
theorem plusSubring_isIntegrallyClosed_of_charP [CharP B p] [PerfectRing B p]
    (h : IsRingOfIntegralElements Bplus) :
    IsIntegrallyClosedIn (uniformTilt.plusSubring p h) (uniformTilt p B) :=
  h.isIntegrallyClosedIn.of_ringEquiv
    (uniformTilt.plusEquivOfCharP p h).symm
    (uniformTilt.equivOfCharP p B).symm
    fun r ↦ (uniformTilt.coe_plusEquivOfCharP_symm p h r).symm

/-- If `g : B →+* C` is continuous and maps `Bplus` into `Cplus`, and `uniformTilt p C` is Tate,
then any element of `uniformTilt p C` integral over the image of `uniformTilt.plusSubring p hB`
belongs to `uniformTilt.plusSubring p hC`. -/
theorem mem_plusSubring_of_isIntegral_map
    {C : Type*} [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
    [IsTateRing C] [CompleteSpace C] [T2Space C] [IsUniform C]
    [Fact (IsTopologicallyNilpotent (p : C))] [IsTateRing (uniformTilt p C)]
    {Cplus : Subring C} (hB : IsRingOfIntegralElements Bplus)
    (hC : IsRingOfIntegralElements Cplus)
    (g : B →+* C) (hg : Continuous g) (hgplus : ∀ b ∈ Bplus, g b ∈ Cplus)
    {c : uniformTilt p C}
    (hc : IsIntegral ((uniformTilt.plusSubring p hB).map (uniformTilt.map g hg)) c) :
    c ∈ uniformTilt.plusSubring p hC := by
  have hle : (uniformTilt.plusSubring p hB).map (uniformTilt.map g hg) ≤
      uniformTilt.plusSubring p hC := by
    rintro _ ⟨x, hx, rfl⟩
    rw [uniformTilt.mem_plusSubring_iff_coeff_zero, uniformTilt.coeff_map]
    exact hgplus _ (uniformTilt.mem_plusSubring_iff_coeff_zero.mp hx)
  exact mem_plusSubring_of_isIntegral
    (RingHom.IsIntegralElem.of_comp (f := Subring.inclusion hle) hc)

/-- Functorial integral closedness along continuous plus-preserving ring homomorphisms: if
`g : B →+* C` is continuous and maps `Bplus` into `Cplus`, and `uniformTilt p C` is Tate, then for
any `x : uniformTilt p B` integral over `uniformTilt.plusSubring p hB`, its tilt image
`uniformTilt.map g hg x` lies in `uniformTilt.plusSubring p hC`. -/
theorem map_mem_plusSubring_of_isIntegral
    {C : Type*} [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
    [IsTateRing C] [CompleteSpace C] [T2Space C] [IsUniform C]
    [Fact (IsTopologicallyNilpotent (p : C))] [IsTateRing (uniformTilt p C)]
    {Cplus : Subring C} (hB : IsRingOfIntegralElements Bplus)
    (hC : IsRingOfIntegralElements Cplus)
    (g : B →+* C) (hg : Continuous g) (hgplus : ∀ b ∈ Bplus, g b ∈ Cplus)
    {x : uniformTilt p B} (hx : IsIntegral (uniformTilt.plusSubring p hB) x) :
    uniformTilt.map g hg x ∈ uniformTilt.plusSubring p hC := by
  obtain ⟨P, hP_monic, hP_eval⟩ := hx
  let φ : uniformTilt.plusSubring p hB →+* uniformTilt.plusSubring p hC :=
    (uniformTilt.map g hg).restrict (uniformTilt.plusSubring p hB) (uniformTilt.plusSubring p hC)
      fun y hy ↦ by
        rw [uniformTilt.mem_plusSubring_iff_coeff_zero, uniformTilt.coeff_map]
        exact hgplus _ (uniformTilt.mem_plusSubring_iff_coeff_zero.mp hy)
  refine mem_plusSubring_of_isIntegral ⟨P.map φ, hP_monic.map φ, ?_⟩
  rw [Polynomial.eval₂_map]
  have hcomp : (algebraMap (uniformTilt.plusSubring p hC) (uniformTilt p C)).comp φ =
      (uniformTilt.map g hg).comp (algebraMap (uniformTilt.plusSubring p hB) (uniformTilt p B)) :=
    rfl
  rw [hcomp, ← Polynomial.hom_eval₂, hP_eval, map_zero]

end TiltPlusIntegralClosure

/-! ### 2. Dwork Ghost Subring, Frobenius-Lift Compatibility & Cuntz–Deninger Bridge -/

section DworkCuntzBridge

variable {p : ℕ} [hp : Fact p.Prime]

/-- Canonical ring isomorphism `WittVector.dworkSubring p σ ≃+* WittVector.dworkSubring p τ`
between the Dwork ghost subrings attached to any two mod-`p` Frobenius lifts `σ, τ` on `R`. -/
@[expose]
def dworkSubringEquivOfFrobeniusLift {R : Type*} [CommRing R] (σ τ : R →+* R)
    [WittVector.IsModPFrobeniusLift p σ] [WittVector.IsModPFrobeniusLift p τ] :
    WittVector.dworkSubring p σ ≃+* WittVector.dworkSubring p τ where
  toFun g := ⟨g.1, (WittVector.dworkSubring_eq_of_isModPFrobeniusLift (p := p) σ τ) ▸ g.2⟩
  invFun g := ⟨g.1, (WittVector.dworkSubring_eq_of_isModPFrobeniusLift (p := p) τ σ) ▸ g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `dworkSubringEquivOfFrobeniusLift`. -/
theorem dworkSubringEquivOfFrobeniusLift_def {R : Type*} [CommRing R] (σ τ : R →+* R)
    [WittVector.IsModPFrobeniusLift p σ] [WittVector.IsModPFrobeniusLift p τ]
    (g : WittVector.dworkSubring p σ) :
    (dworkSubringEquivOfFrobeniusLift σ τ g : ℕ → R) = g :=
  rfl

@[simp, grind =]
theorem dworkSubringEquivOfFrobeniusLift_apply {R : Type*} [CommRing R] (σ τ : R →+* R)
    [WittVector.IsModPFrobeniusLift p σ] [WittVector.IsModPFrobeniusLift p τ]
    (g : WittVector.dworkSubring p σ) :
    (dworkSubringEquivOfFrobeniusLift σ τ g : ℕ → R) = g :=
  rfl

@[simp, grind =]
theorem dworkSubringEquivOfFrobeniusLift_symm_apply {R : Type*} [CommRing R] (σ τ : R →+* R)
    [WittVector.IsModPFrobeniusLift p σ] [WittVector.IsModPFrobeniusLift p τ]
    (g : WittVector.dworkSubring p τ) :
    ((dworkSubringEquivOfFrobeniusLift σ τ).symm g : ℕ → R) = g :=
  rfl

@[simp, grind =]
theorem dworkSubringEquivOfFrobeniusLift_toDworkSubring {R : Type*} [CommRing R] (σ τ : R →+* R)
    [WittVector.IsModPFrobeniusLift p σ] [WittVector.IsModPFrobeniusLift p τ]
    (x : WittVector p R) :
    dworkSubringEquivOfFrobeniusLift σ τ (WittVector.toDworkSubring p σ x) =
      WittVector.toDworkSubring p τ x :=
  Subtype.ext rfl

/-- Compatibility of `WittVector.dworkRingEquiv` with change of mod-`p` Frobenius lift `σ ↦ τ`
on a `p`-regular commutative ring `R`. -/
@[simp, grind =]
theorem dworkRingEquiv_frobeniusLift_compat {R : Type*} [CommRing R] (σ τ : R →+* R)
    [WittVector.IsModPFrobeniusLift p σ] [WittVector.IsModPFrobeniusLift p τ]
    (hreg : IsSMulRegular R (p : R)) (x : WittVector p R) :
    dworkSubringEquivOfFrobeniusLift σ τ (WittVector.dworkRingEquiv (σ := σ) hreg x) =
      WittVector.dworkRingEquiv (σ := τ) hreg x :=
  Subtype.ext rfl

/-- Inverse compatibility of `(WittVector.dworkRingEquiv).symm` with change of mod-`p` Frobenius
lift `σ ↦ τ` on a `p`-regular commutative ring `R`. -/
@[simp, grind =]
theorem dworkRingEquiv_symm_frobeniusLift_compat {R : Type*} [CommRing R] (σ τ : R →+* R)
    [WittVector.IsModPFrobeniusLift p σ] [WittVector.IsModPFrobeniusLift p τ]
    (hreg : IsSMulRegular R (p : R)) (g : WittVector.dworkSubring p σ) :
    (WittVector.dworkRingEquiv (σ := τ) hreg).symm (dworkSubringEquivOfFrobeniusLift σ τ g) =
      (WittVector.dworkRingEquiv (σ := σ) hreg).symm g := by
  apply (WittVector.dworkRingEquiv (σ := τ) hreg).injective
  rw [RingEquiv.apply_symm_apply, ← dworkRingEquiv_frobeniusLift_compat σ τ hreg,
    RingEquiv.apply_symm_apply]

/-- For any ring homomorphism `f : R →+* S` and any mod-`p` Frobenius lifts `σ` on `R` and `τ` on
`S`, the coordinatewise map `WittVector.piMap f` carries `WittVector.dworkSubring p σ` into
`WittVector.dworkSubring p τ`. -/
theorem piMap_mem_dworkSubring {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (σ : R →+* R) (τ : S →+* S)
    [WittVector.IsModPFrobeniusLift p σ] [WittVector.IsModPFrobeniusLift p τ]
    {g : ℕ → R} (hg : g ∈ WittVector.dworkSubring p σ) :
    WittVector.piMap f g ∈ WittVector.dworkSubring p τ := by
  obtain ⟨x, hx⟩ := (WittVector.mem_range_ghostMap_iff (σ := σ)).mpr hg
  have hpi : WittVector.piMap f g = WittVector.ghostMap (WittVector.map f x) := by
    ext n
    rw [WittVector.piMap_apply, ← hx, WittVector.ghostMap_apply, WittVector.ghostMap_apply,
      WittVector.ghostComponent_apply, WittVector.ghostComponent_apply,
      aeval_wittPolynomial, aeval_wittPolynomial, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow, map_natCast, map_pow, WittVector.map_coeff]
  rw [hpi]
  exact WittVector.ghostMap_mem_dworkSubring (WittVector.map f x)

/-- Functorial ring homomorphism `WittVector.dworkSubring p σ →+* WittVector.dworkSubring p τ`
induced by any ring homomorphism `f : R →+* S` and any mod-`p` Frobenius lifts `σ` on `R` and `τ`
on `S`. -/
@[expose]
def dworkSubringMap {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (σ : R →+* R) (τ : S →+* S)
    [WittVector.IsModPFrobeniusLift p σ] [WittVector.IsModPFrobeniusLift p τ] :
    WittVector.dworkSubring p σ →+* WittVector.dworkSubring p τ where
  toFun g := ⟨WittVector.piMap f g.1, piMap_mem_dworkSubring f σ τ g.2⟩
  map_one' := Subtype.ext (funext fun _ ↦ map_one f)
  map_mul' _ _ := Subtype.ext (funext fun _ ↦ map_mul f _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- Definitional unfolding of `dworkSubringMap`. -/
theorem dworkSubringMap_def {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (σ : R →+* R) (τ : S →+* S)
    [WittVector.IsModPFrobeniusLift p σ] [WittVector.IsModPFrobeniusLift p τ]
    (g : WittVector.dworkSubring p σ) :
    (dworkSubringMap f σ τ g : ℕ → S) = WittVector.piMap f g :=
  rfl

@[simp, grind =]
theorem dworkSubringMap_apply {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (σ : R →+* R) (τ : S →+* S)
    [WittVector.IsModPFrobeniusLift p σ] [WittVector.IsModPFrobeniusLift p τ]
    (g : WittVector.dworkSubring p σ) :
    (dworkSubringMap f σ τ g : ℕ → S) = WittVector.piMap f g :=
  rfl

@[simp, grind =]
theorem dworkSubringMap_id {R : Type*} [CommRing R]
    (σ : R →+* R) [WittVector.IsModPFrobeniusLift p σ] :
    dworkSubringMap (RingHom.id R) σ σ = RingHom.id (WittVector.dworkSubring p σ) := by
  ext g n
  rfl

@[simp, grind =]
theorem dworkSubringMap_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (g : S →+* T) (f : R →+* S) (σ : R →+* R) (τ : S →+* S) (υ : T →+* T)
    [WittVector.IsModPFrobeniusLift p σ] [WittVector.IsModPFrobeniusLift p τ]
    [WittVector.IsModPFrobeniusLift p υ] :
    (dworkSubringMap (p := p) g τ υ).comp (dworkSubringMap (p := p) f σ τ) =
      dworkSubringMap (p := p) (g.comp f) σ υ := by
  ext x n
  rfl

@[simp, grind =]
theorem dworkSubringMap_toDworkSubring {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (σ : R →+* R) (τ : S →+* S)
    [WittVector.IsModPFrobeniusLift p σ] [WittVector.IsModPFrobeniusLift p τ]
    (x : WittVector p R) :
    dworkSubringMap f σ τ (WittVector.toDworkSubring p σ x) =
      WittVector.toDworkSubring p τ (WittVector.map f x) := by
  ext n
  simp [WittVector.ghostMap_apply, WittVector.ghostComponent_apply, aeval_wittPolynomial]

@[simp, grind =]
theorem dworkSubringMap_dworkRingEquiv {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (σ : R →+* R) (τ : S →+* S)
    [WittVector.IsModPFrobeniusLift p σ] [WittVector.IsModPFrobeniusLift p τ]
    (hregR : IsSMulRegular R (p : R)) (hregS : IsSMulRegular S (p : S)) (x : WittVector p R) :
    dworkSubringMap f σ τ (WittVector.dworkRingEquiv (σ := σ) hregR x) =
      WittVector.dworkRingEquiv (σ := τ) hregS (WittVector.map f x) := by
  ext n
  simp [WittVector.ghostMap_apply, WittVector.ghostComponent_apply, aeval_wittPolynomial]

/-- Functorial ring isomorphism `WittVector.dworkSubring p σ ≃+* WittVector.dworkSubring p τ`
induced by a ring isomorphism `e : R ≃+* S` and any mod-`p` Frobenius lifts `σ` on `R` and `τ`
on `S`. -/
@[expose]
def dworkSubringMapEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (σ : R →+* R) (τ : S →+* S)
    [WittVector.IsModPFrobeniusLift p σ] [WittVector.IsModPFrobeniusLift p τ] :
    WittVector.dworkSubring p σ ≃+* WittVector.dworkSubring p τ where
  toFun g := ⟨WittVector.piMap (e : R →+* S) g.1, piMap_mem_dworkSubring (e : R →+* S) σ τ g.2⟩
  invFun g :=
    ⟨WittVector.piMap (e.symm : S →+* R) g.1, piMap_mem_dworkSubring (e.symm : S →+* R) τ σ g.2⟩
  left_inv g := Subtype.ext (funext fun n ↦ e.symm_apply_apply (g.1 n))
  right_inv g := Subtype.ext (funext fun n ↦ e.apply_symm_apply (g.1 n))
  map_mul' _ _ := Subtype.ext (funext fun _ ↦ map_mul e _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- Definitional unfolding of `dworkSubringMapEquiv`. -/
theorem dworkSubringMapEquiv_def {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (σ : R →+* R) (τ : S →+* S)
    [WittVector.IsModPFrobeniusLift p σ] [WittVector.IsModPFrobeniusLift p τ]
    (g : WittVector.dworkSubring p σ) :
    (dworkSubringMapEquiv e σ τ g : ℕ → S) = WittVector.piMap (e : R →+* S) g :=
  rfl

@[simp, grind =]
theorem dworkSubringMapEquiv_apply {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (σ : R →+* R) (τ : S →+* S)
    [WittVector.IsModPFrobeniusLift p σ] [WittVector.IsModPFrobeniusLift p τ]
    (g : WittVector.dworkSubring p σ) :
    (dworkSubringMapEquiv e σ τ g : ℕ → S) = WittVector.piMap (e : R →+* S) g :=
  rfl

@[simp, grind =]
theorem dworkSubringMapEquiv_symm_apply {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (σ : R →+* R) (τ : S →+* S)
    [WittVector.IsModPFrobeniusLift p σ] [WittVector.IsModPFrobeniusLift p τ]
    (g : WittVector.dworkSubring p τ) :
    ((dworkSubringMapEquiv e σ τ).symm g : ℕ → R) = WittVector.piMap (e.symm : S →+* R) g :=
  rfl

@[simp, grind =]
theorem dworkSubringMapEquiv_refl {R : Type*} [CommRing R]
    (σ : R →+* R) [WittVector.IsModPFrobeniusLift p σ] :
    dworkSubringMapEquiv (RingEquiv.refl R) σ σ =
      RingEquiv.refl (WittVector.dworkSubring p σ) := by
  ext g n
  rfl

@[simp, grind =]
theorem dworkSubringMapEquiv_trans {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (e₁ : R ≃+* S) (e₂ : S ≃+* T) (σ : R →+* R) (τ : S →+* S) (υ : T →+* T)
    [WittVector.IsModPFrobeniusLift p σ] [WittVector.IsModPFrobeniusLift p τ]
    [WittVector.IsModPFrobeniusLift p υ] :
    (dworkSubringMapEquiv (p := p) e₁ σ τ).trans (dworkSubringMapEquiv (p := p) e₂ τ υ) =
      dworkSubringMapEquiv (p := p) (e₁.trans e₂) σ υ := by
  ext g n
  rfl

@[simp, grind =]
theorem dworkSubringMapEquiv_toDworkSubring {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (σ : R →+* R) (τ : S →+* S)
    [WittVector.IsModPFrobeniusLift p σ] [WittVector.IsModPFrobeniusLift p τ]
    (x : WittVector p R) :
    dworkSubringMapEquiv e σ τ (WittVector.toDworkSubring p σ x) =
      WittVector.toDworkSubring p τ (WittVector.map (e : R →+* S) x) :=
  dworkSubringMap_toDworkSubring (e : R →+* S) σ τ x

@[simp, grind =]
theorem dworkSubringMapEquiv_dworkRingEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (σ : R →+* R) (τ : S →+* S)
    [WittVector.IsModPFrobeniusLift p σ] [WittVector.IsModPFrobeniusLift p τ]
    (hregR : IsSMulRegular R (p : R)) (hregS : IsSMulRegular S (p : S)) (x : WittVector p R) :
    dworkSubringMapEquiv e σ τ (WittVector.dworkRingEquiv (σ := σ) hregR x) =
      WittVector.dworkRingEquiv (σ := τ) hregS (WittVector.map (e : R →+* S) x) :=
  dworkSubringMap_dworkRingEquiv (e : R →+* S) σ τ hregR hregS x

/-- For any mod-`p` Frobenius lift `σ` on `R`, the underlying additive subgroup of
`WittVector.dworkSubring p σ` coincides with the Cuntz–Deninger ghost subgroup
`WittVector.cuntzDeningerX p R`. -/
theorem dworkSubring_toAddSubgroup_eq_cuntzDeningerX {R : Type*} [CommRing R] (σ : R →+* R)
    [WittVector.IsModPFrobeniusLift p σ] :
    (WittVector.dworkSubring p σ).toAddSubgroup = WittVector.cuntzDeningerX p R := by
  rw [← WittVector.ghostMap_range_eq_dworkSubring (p := p) (σ := σ),
    ← WittVector.cuntzDeningerX_eq_range_ghostMap]

/-- A sequence `g : ℕ → R` belongs to `WittVector.dworkSubring p σ` if and only if it belongs to
`WittVector.cuntzDeningerX p R`. -/
theorem mem_dworkSubring_iff_mem_cuntzDeningerX {R : Type*} [CommRing R] (σ : R →+* R)
    [WittVector.IsModPFrobeniusLift p σ] {g : ℕ → R} :
    g ∈ WittVector.dworkSubring p σ ↔ g ∈ WittVector.cuntzDeningerX p R := by
  rw [← Subring.mem_toAddSubgroup, dworkSubring_toAddSubgroup_eq_cuntzDeningerX σ]

/-- Canonical additive isomorphism `WittVector.dworkSubring p σ ≃+ WittVector.cuntzDeningerX p R`
identifying the Dwork ghost subring with the Cuntz–Deninger ghost subgroup. -/
@[expose]
def dworkSubringEquivCuntzDeningerX {R : Type*} [CommRing R] (σ : R →+* R)
    [WittVector.IsModPFrobeniusLift p σ] :
    WittVector.dworkSubring p σ ≃+ WittVector.cuntzDeningerX p R where
  toFun g := ⟨g.1, (mem_dworkSubring_iff_mem_cuntzDeningerX σ).mp g.2⟩
  invFun g := ⟨g.1, (mem_dworkSubring_iff_mem_cuntzDeningerX σ).mpr g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `dworkSubringEquivCuntzDeningerX`. -/
theorem dworkSubringEquivCuntzDeningerX_def {R : Type*} [CommRing R] (σ : R →+* R)
    [WittVector.IsModPFrobeniusLift p σ] (g : WittVector.dworkSubring p σ) :
    (dworkSubringEquivCuntzDeningerX σ g : ℕ → R) = g :=
  rfl

@[simp, grind =]
theorem dworkSubringEquivCuntzDeningerX_apply {R : Type*} [CommRing R] (σ : R →+* R)
    [WittVector.IsModPFrobeniusLift p σ] (g : WittVector.dworkSubring p σ) :
    (dworkSubringEquivCuntzDeningerX σ g : ℕ → R) = g :=
  rfl

@[simp, grind =]
theorem dworkSubringEquivCuntzDeningerX_symm_apply {R : Type*} [CommRing R] (σ : R →+* R)
    [WittVector.IsModPFrobeniusLift p σ] (g : WittVector.cuntzDeningerX p R) :
    ((dworkSubringEquivCuntzDeningerX σ).symm g : ℕ → R) = g :=
  rfl

@[simp, grind =]
theorem dworkSubringEquivCuntzDeningerX_toDworkSubring {R : Type*} [CommRing R] (σ : R →+* R)
    [WittVector.IsModPFrobeniusLift p σ] (x : WittVector p R) :
    dworkSubringEquivCuntzDeningerX σ (WittVector.toDworkSubring p σ x) =
      WittVector.ghostToCuntzDeningerX p R x :=
  Subtype.ext rfl

@[simp, grind =]
theorem dworkSubringEquivCuntzDeningerX_dworkRingEquiv {R : Type*} [CommRing R] (σ : R →+* R)
    [WittVector.IsModPFrobeniusLift p σ] (hreg : IsSMulRegular R (p : R)) (x : WittVector p R) :
    dworkSubringEquivCuntzDeningerX σ (WittVector.dworkRingEquiv (σ := σ) hreg x) =
      WittVector.ghostToCuntzDeningerXEquiv p hreg x :=
  Subtype.ext rfl

@[simp, grind =]
theorem dworkSubringEquivCuntzDeningerX_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (σ : R →+* R) (τ : S →+* S)
    [WittVector.IsModPFrobeniusLift p σ] [WittVector.IsModPFrobeniusLift p τ]
    (g : WittVector.dworkSubring p σ) :
    dworkSubringEquivCuntzDeningerX τ (dworkSubringMap f σ τ g) =
      WittVector.cuntzDeningerX.map f (dworkSubringEquivCuntzDeningerX σ g) :=
  Subtype.ext rfl

/-- The Cuntz–Deninger Verschiebung operator `WittVector.cuntzDeningerV p R` preserves
`WittVector.dworkSubring p σ`. -/
theorem cuntzDeningerV_mem_dworkSubring {R : Type*} [CommRing R] (σ : R →+* R)
    [WittVector.IsModPFrobeniusLift p σ] {g : ℕ → R} (hg : g ∈ WittVector.dworkSubring p σ) :
    WittVector.cuntzDeningerV p R g ∈ WittVector.dworkSubring p σ := by
  rw [mem_dworkSubring_iff_mem_cuntzDeningerX σ] at hg ⊢
  exact WittVector.cuntzDeningerV_mem_cuntzDeningerX hg

/-- Every Cuntz–Deninger Teichmüller sequence `WittVector.cuntzDeningerTeich p r` belongs to
`WittVector.dworkSubring p σ`. -/
theorem cuntzDeningerTeich_mem_dworkSubring {R : Type*} [CommRing R] (σ : R →+* R)
    [WittVector.IsModPFrobeniusLift p σ] (r : R) :
    WittVector.cuntzDeningerTeich p r ∈ WittVector.dworkSubring p σ := by
  rw [mem_dworkSubring_iff_mem_cuntzDeningerX σ]
  exact (WittVector.cuntzDeningerX.teich p R r).2

/-- Bidirectional Dwork characterization of mod-`p` Frobenius lifts via ghost images: a ring
endomorphism `σ : R →+* R` is a Frobenius lift modulo `p` if and only if every Witt ghost sequence
`WittVector.ghostMap x` belongs to `WittVector.dworkSubring p σ`. -/
theorem isModPFrobeniusLift_iff_ghostMap_subset_dworkSubring {R : Type*} [CommRing R]
    {σ : R →+* R} :
    WittVector.IsModPFrobeniusLift p σ ↔
      ∀ x : WittVector p R, WittVector.ghostMap x ∈ WittVector.dworkSubring p σ := by
  refine ⟨fun _ x ↦ WittVector.ghostMap_mem_dworkSubring x, fun h ↦ ⟨fun r ↦ ?_⟩⟩
  have hr := (WittVector.mem_dworkSubring_iff.mp (h (WittVector.teichmuller p r))) 0
  simp only [Nat.zero_add, pow_one, WittVector.ghostMap_apply,
    WittVector.ghostComponent_teichmuller, pow_zero] at hr
  exact dvd_sub_comm.mp hr

/-- Bidirectional Dwork characterization of mod-`p` Frobenius lifts via Teichmüller sequences: a
ring endomorphism `σ : R →+* R` is a Frobenius lift modulo `p` if and only if every
Cuntz–Deninger Teichmüller sequence `WittVector.cuntzDeningerTeich p r` belongs to
`WittVector.dworkSubring p σ`. -/
theorem isModPFrobeniusLift_iff_teichmuller_mem_dworkSubring {R : Type*} [CommRing R]
    {σ : R →+* R} :
    WittVector.IsModPFrobeniusLift p σ ↔
      ∀ r : R, WittVector.cuntzDeningerTeich p r ∈ WittVector.dworkSubring p σ := by
  refine ⟨fun _ r ↦ cuntzDeningerTeich_mem_dworkSubring σ r, fun h ↦ ⟨fun r ↦ ?_⟩⟩
  have hr := (WittVector.mem_dworkSubring_iff.mp (h r)) 0
  simp only [Nat.zero_add, pow_one, WittVector.cuntzDeningerTeich_apply, pow_zero] at hr
  exact dvd_sub_comm.mp hr

end DworkCuntzBridge

/-! ### 3. Canonical Frobenius Lifts & `p`-Regularity on Perfection Witt Rings -/

section PerfectionWittDwork

/-- For any perfect ring `R` of characteristic `p`, multiplication by `p` is injective on
`WittVector p R`. -/
theorem isSMulRegular_p_wittVector_of_perfectRing (p : ℕ) [Fact p.Prime]
    (R : Type*) [CommRing R] [CharP R p] [PerfectRing R p] :
    IsSMulRegular (WittVector p R) (p : WittVector p R) := by
  intro x y hxy
  have hmul : x * (p : WittVector p R) = y * (p : WittVector p R) := by
    simpa only [smul_eq_mul, mul_comm] using hxy
  rw [← WittVector.verschiebung_frobenius, ← WittVector.verschiebung_frobenius] at hmul
  exact (WittVector.frobenius_bijective (p := p) (R := R)).injective
    (WittVector.verschiebung_injective p R hmul)

/-- For any perfect ring `R` of characteristic `p`, `WittVector.frobenius` is both a mod-`p`
Frobenius lift on `WittVector p R` and bijective. -/
theorem isModPFrobeniusLift_wittFrobenius_bijective_of_perfectRing (p : ℕ) [Fact p.Prime]
    (R : Type*) [CommRing R] [CharP R p] [PerfectRing R p] :
    WittVector.IsModPFrobeniusLift p (WittVector.frobenius (p := p) (R := R)) ∧
      Function.Bijective (WittVector.frobenius (p := p) (R := R)) :=
  ⟨inferInstance, WittVector.frobenius_bijective (p := p) (R := R)⟩

section TiltInstances

variable (p : ℕ) [hp : Fact p.Prime] (B : Type*) [CommRing B] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))]

/-- The Witt Frobenius endomorphism on `WittVector p (uniformTilt p B)` is a mod-`p` Frobenius
lift. -/
theorem isModPFrobeniusLift_wittFrobenius_uniformTilt :
    WittVector.IsModPFrobeniusLift p (WittVector.frobenius (p := p) (R := uniformTilt p B)) :=
  inferInstance

/-- For nontrivial `B`, `uniformTilt p B` is a perfect ring of characteristic `p`, so the `p`-th
power Frobenius endomorphism `frobenius (uniformTilt p B) p` is a mod-`p` Frobenius lift. -/
theorem isModPFrobeniusLift_frobenius_uniformTilt [Nontrivial B] :
    WittVector.IsModPFrobeniusLift p (frobenius (uniformTilt p B) p) :=
  inferInstance

/-- For nontrivial `B`, multiplication by `p` is injective on `WittVector p (uniformTilt p B)`. -/
theorem isSMulRegular_p_wittVector_uniformTilt [Nontrivial B] :
    IsSMulRegular (WittVector p (uniformTilt p B)) (p : WittVector p (uniformTilt p B)) :=
  isSMulRegular_p_wittVector_of_perfectRing p (uniformTilt p B)

/-- Canonical Dwork ring isomorphism for `WittVector p (WittVector p (uniformTilt p B))` with
respect to Witt Frobenius when `B` is nontrivial. -/
@[expose]
noncomputable def wittUniformTiltDworkEquiv [Nontrivial B] :
    WittVector p (WittVector p (uniformTilt p B)) ≃+*
      WittVector.dworkSubring p (WittVector.frobenius (p := p) (R := uniformTilt p B)) :=
  WittVector.dworkRingEquiv (σ := WittVector.frobenius (p := p) (R := uniformTilt p B))
    (isSMulRegular_p_wittVector_uniformTilt p B)

/-- Definitional unfolding of `wittUniformTiltDworkEquiv`. -/
theorem wittUniformTiltDworkEquiv_def [Nontrivial B]
    (x : WittVector p (WittVector p (uniformTilt p B))) :
    (wittUniformTiltDworkEquiv p B x : ℕ → WittVector p (uniformTilt p B)) =
      WittVector.ghostMap x :=
  rfl

@[simp, grind =]
theorem wittUniformTiltDworkEquiv_apply [Nontrivial B]
    (x : WittVector p (WittVector p (uniformTilt p B))) :
    (wittUniformTiltDworkEquiv p B x : ℕ → WittVector p (uniformTilt p B)) =
      WittVector.ghostMap x :=
  rfl

@[simp, grind =]
theorem wittUniformTiltDworkEquiv_ghostMap_symm [Nontrivial B]
    (g : WittVector.dworkSubring p (WittVector.frobenius (p := p) (R := uniformTilt p B))) :
    WittVector.ghostMap ((wittUniformTiltDworkEquiv p B).symm g) =
      (g : ℕ → WittVector p (uniformTilt p B)) :=
  WittVector.ghostMap_dworkRingEquiv_symm _ g

variable {B} {Bplus : Subring B}

/-- The integral tilt `uniformTilt.plusSubring p h` is a perfect ring of exponent `p`
unconditionally (without requiring `uniformTilt p B` to be Tate or `B` to be nontrivial). -/
theorem perfectRing_plusSubring (h : IsRingOfIntegralElements Bplus) :
    PerfectRing (uniformTilt.plusSubring p h) p where
  bijective_frobenius := by
    have hbij := PerfectRing.bijective_frobenius (R := uniformTilt p B) (p := p)
    refine ⟨fun x y hxy ↦ Subtype.ext (hbij.1 (congrArg Subtype.val hxy)), fun x ↦ ?_⟩
    obtain ⟨z, hzpow⟩ := hbij.2 (x : uniformTilt p B)
    have hzpow' : z ^ p = (x : uniformTilt p B) := hzpow
    have hzmem : z ∈ uniformTilt.plusSubring p h :=
      mem_plusSubring_of_pow_mem_tilt hp.out.pos (by rw [hzpow']; exact x.2)
    exact ⟨⟨z, hzmem⟩, Subtype.ext hzpow'⟩

/-- The Witt Frobenius endomorphism on `WittVector p (uniformTilt.plusSubring p h)` is a mod-`p`
Frobenius lift. -/
theorem isModPFrobeniusLift_wittFrobenius_plusSubring (h : IsRingOfIntegralElements Bplus) :
    WittVector.IsModPFrobeniusLift p
      (WittVector.frobenius (p := p) (R := uniformTilt.plusSubring p h)) :=
  inferInstance

/-- For nontrivial `B`, multiplication by `p` is injective on
`WittVector p (uniformTilt.plusSubring p h)`. -/
theorem isSMulRegular_p_wittVector_plusSubring [Nontrivial B]
    (h : IsRingOfIntegralElements Bplus) :
    IsSMulRegular (WittVector p (uniformTilt.plusSubring p h))
      (p : WittVector p (uniformTilt.plusSubring p h)) := by
  have : PerfectRing (uniformTilt.plusSubring p h) p := perfectRing_plusSubring p h
  exact isSMulRegular_p_wittVector_of_perfectRing p (uniformTilt.plusSubring p h)

/-- Canonical Dwork ring isomorphism for `WittVector p (WittVector p (uniformTilt.plusSubring p h))`
with respect to Witt Frobenius when `B` is nontrivial. -/
@[expose]
noncomputable def wittPlusSubringDworkEquiv [Nontrivial B]
    (h : IsRingOfIntegralElements Bplus) :
    WittVector p (WittVector p (uniformTilt.plusSubring p h)) ≃+*
      WittVector.dworkSubring p
        (WittVector.frobenius (p := p) (R := uniformTilt.plusSubring p h)) :=
  WittVector.dworkRingEquiv
    (σ := WittVector.frobenius (p := p) (R := uniformTilt.plusSubring p h))
    (isSMulRegular_p_wittVector_plusSubring p h)

/-- Definitional unfolding of `wittPlusSubringDworkEquiv`. -/
theorem wittPlusSubringDworkEquiv_def [Nontrivial B]
    (h : IsRingOfIntegralElements Bplus)
    (x : WittVector p (WittVector p (uniformTilt.plusSubring p h))) :
    (wittPlusSubringDworkEquiv p h x : ℕ → WittVector p (uniformTilt.plusSubring p h)) =
      WittVector.ghostMap x :=
  rfl

@[simp, grind =]
theorem wittPlusSubringDworkEquiv_apply [Nontrivial B]
    (h : IsRingOfIntegralElements Bplus)
    (x : WittVector p (WittVector p (uniformTilt.plusSubring p h))) :
    (wittPlusSubringDworkEquiv p h x : ℕ → WittVector p (uniformTilt.plusSubring p h)) =
      WittVector.ghostMap x :=
  rfl

@[simp, grind =]
theorem wittPlusSubringDworkEquiv_ghostMap_symm [Nontrivial B]
    (h : IsRingOfIntegralElements Bplus)
    (g : WittVector.dworkSubring p
      (WittVector.frobenius (p := p) (R := uniformTilt.plusSubring p h))) :
    WittVector.ghostMap ((wittPlusSubringDworkEquiv p h).symm g) =
      (g : ℕ → WittVector p (uniformTilt.plusSubring p h)) :=
  WittVector.ghostMap_dworkRingEquiv_symm _ g

/-- Compatibility of `wittPlusSubringDworkEquiv` with the integral-tilt perfection isomorphism
`uniformTilt.plusEquiv h I : uniformTilt.plusSubring p h ≃+* Perfection (Bplus ⧸ I) p` via
`dworkSubringMap` and `WittVector.map`. -/
theorem wittPlusSubringDworkEquiv_congr_plusEquiv [Nontrivial B]
    (h : IsRingOfIntegralElements Bplus)
    (I : Ideal Bplus) [CharP (Bplus ⧸ I) p] [IsAdicComplete I Bplus]
    (x : WittVector p (WittVector p (uniformTilt.plusSubring p h))) :
    dworkSubringMap (WittVector.map (uniformTilt.plusEquiv h I).toRingHom)
        (WittVector.frobenius (p := p) (R := uniformTilt.plusSubring p h))
        (WittVector.frobenius (p := p) (R := Perfection (Bplus ⧸ I) p))
        (wittPlusSubringDworkEquiv p h x) =
      WittVector.dworkRingEquiv
        (σ := WittVector.frobenius (p := p) (R := Perfection (Bplus ⧸ I) p))
        (isSMulRegular_p_wittVector_of_perfectRing p (Perfection (Bplus ⧸ I) p))
        (WittVector.map (WittVector.map (uniformTilt.plusEquiv h I).toRingHom) x) :=
  dworkSubringMap_dworkRingEquiv
    (WittVector.map (uniformTilt.plusEquiv h I).toRingHom)
    (WittVector.frobenius (p := p) (R := uniformTilt.plusSubring p h))
    (WittVector.frobenius (p := p) (R := Perfection (Bplus ⧸ I) p))
    (isSMulRegular_p_wittVector_plusSubring p h)
    (isSMulRegular_p_wittVector_of_perfectRing p (Perfection (Bplus ⧸ I) p))
    x

end TiltInstances

end PerfectionWittDwork

/-! ### 4. Non-Vacuity & Negative Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness over `ℂ_[p]`: there exists a nontrivial complete Hausdorff uniform Tate
ring `B` with `p` topologically nilpotent whose tilt `uniformTilt p B` is a Tate ring, together
with a ring of integral elements `Bplus` such that `uniformTilt.plusSubring p h` is integrally
closed in `uniformTilt p B`, multiplication by `p` is regular on
`WittVector p (uniformTilt.plusSubring p h)`, Witt Frobenius is a mod-`p` Frobenius lift, and
`WittVector.dworkRingEquiv` is bijective. -/
theorem exists_nontrivial_tiltPlus_integrallyClosed_dwork_witness (p : ℕ) [hp : Fact p.Prime] :
    ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
      (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
      (_ : IsUniform B) (_ : Fact (IsTopologicallyNilpotent (p : B)))
      (_ : Nontrivial B) (_ : IsTateRing (uniformTilt p B))
      (Bplus : Subring B) (h : IsRingOfIntegralElements Bplus),
      IsIntegrallyClosedIn (uniformTilt.plusSubring p h) (uniformTilt p B) ∧
        IsSMulRegular (WittVector p (uniformTilt.plusSubring p h))
          (p : WittVector p (uniformTilt.plusSubring p h)) ∧
        WittVector.IsModPFrobeniusLift p
          (WittVector.frobenius (p := p) (R := uniformTilt.plusSubring p h)) ∧
        Function.Bijective
          (WittVector.dworkRingEquiv
            (σ := WittVector.frobenius (p := p) (R := uniformTilt.plusSubring p h))
            (isSMulRegular_p_wittVector_plusSubring p h)) := by
  have : IsUniform ℂ_[p] := IsPerfectoidTateRing.isUniform (p := p) (R := ℂ_[p])
  have : Fact (IsTopologicallyNilpotent (p : ℂ_[p])) :=
    ⟨(isPseudoUniformizer_natCast_padicComplex p).isTopologicallyNilpotent⟩
  have : IsTateRing (uniformTilt p ℂ_[p]) :=
    RingHom.isTateRing_uniformTilt (RingHom.id ℂ_[p]) continuous_id
  let h0 : IsRingOfIntegralElements (powerBoundedSubring ℂ_[p]) :=
    isRingOfIntegralElements_powerBoundedSubring ℂ_[p]
  refine ⟨ℂ_[p], inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    powerBoundedSubring ℂ_[p], h0, ?_⟩
  exact ⟨plusSubring_isIntegrallyClosed_in_tilt h0,
    isSMulRegular_p_wittVector_plusSubring p h0,
    isModPFrobeniusLift_wittFrobenius_plusSubring p h0,
    (WittVector.dworkRingEquiv
      (σ := WittVector.frobenius (p := p) (R := uniformTilt.plusSubring p h0))
      (isSMulRegular_p_wittVector_plusSubring p h0)).bijective⟩

/-- Positive `[Nontrivial]` witness over `ℤ`: transporting `WittVector.dworkIntShiftedPow p` across
`WittVector.dworkIntRingEquiv` and `dworkSubringEquivCuntzDeningerX` yields a nonzero element of
`WittVector.cuntzDeningerX p ℤ` whose `n`-th coordinate equals `1 + (p : ℤ) ^ (n + 1)`. -/
theorem dworkSubringEquivCuntzDeningerX_witness_int (p : ℕ) [hp : Fact p.Prime] :
    let y : WittVector.cuntzDeningerX p ℤ :=
      dworkSubringEquivCuntzDeningerX (RingHom.id ℤ)
        (WittVector.dworkIntRingEquiv (WittVector.dworkIntShiftedPow p))
    y ≠ 0 ∧ ∀ n : ℕ, (y : ℕ → ℤ) n = 1 + (p : ℤ) ^ (n + 1) := by
  intro y
  have hcoord : ∀ n : ℕ, (y : ℕ → ℤ) n = 1 + (p : ℤ) ^ (n + 1) := fun n ↦ by
    change (dworkSubringEquivCuntzDeningerX (RingHom.id ℤ)
      (WittVector.dworkIntRingEquiv (WittVector.dworkIntShiftedPow p)) : ℕ → ℤ) n = _
    rw [dworkSubringEquivCuntzDeningerX_apply, WittVector.coe_dworkIntRingEquiv_apply,
      WittVector.ghostMap_apply, WittVector.ghostComponent_dworkIntShiftedPow]
  refine ⟨fun hy ↦ ?_, hcoord⟩
  have h0 := hcoord 0
  rw [hy] at h0
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply, zero_add, pow_one] at h0
  have hp_pos : (0 : ℤ) < p := Nat.cast_pos.mpr hp.out.pos
  omega

/-- Negative `[Nontrivial]` sharpness witness: over `Polynomial (ZMod p)` with `σ = RingHom.id _`,
the Cuntz–Deninger Teichmüller sequence `WittVector.cuntzDeningerTeich p Polynomial.X` does not
belong to `WittVector.dworkSubring p (RingHom.id _)`. -/
theorem not_mem_dworkSubring_teichmuller_polynomial_zmod (p : ℕ) [hp : Fact p.Prime] :
    ∃ (R : Type) (_ : CommRing R) (_ : CharP R p) (r : R),
      WittVector.cuntzDeningerTeich p r ∉ WittVector.dworkSubring p (RingHom.id R) := by
  refine ⟨Polynomial (ZMod p), inferInstance, inferInstance, Polynomial.X, fun hmem ↦ ?_⟩
  have hdvd := (WittVector.mem_dworkSubring_iff.mp hmem) 0
  simp only [Nat.zero_add, pow_one, WittVector.cuntzDeningerTeich_apply, pow_zero,
    RingHom.id_apply, CharP.cast_eq_zero (Polynomial (ZMod p)) p, zero_dvd_iff,
    sub_eq_zero] at hdvd
  have hcoeff := congrArg (fun f : Polynomial (ZMod p) ↦ f.coeff 1) hdvd
  rw [Polynomial.coeff_X_pow, Polynomial.coeff_X_one,
    ite_eq_right_iff.mpr fun h1 ↦ (hp.out.ne_one h1.symm).elim] at hcoeff
  exact zero_ne_one hcoeff

end Witnesses

end RingTheory.UniformTiltWittInterop
