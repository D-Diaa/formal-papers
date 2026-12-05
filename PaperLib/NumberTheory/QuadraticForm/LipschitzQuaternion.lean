module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.Int.ModEq

/-!
# Lipschitz Integer Quaternions, Functoriality, and Dyadic Norm Congruences

This module develops covariant functoriality of the Hamilton quaternion ring `ℍ[R]` with respect to
ring homomorphisms and ring isomorphisms, polymorphic standard basis units and coordinate sign-flip
involutions, the Lipschitz integer quaternion subring `Quaternion.lipschitzSubring A` inside `ℍ[A]`
and its eight-element unit group in `ℍ[ℤ]`, homogeneous coordinate parity (`D₄` sublattice), and
dyadic reduced-norm congruences on `ℍ[ℤ]` modulo `2`, `4`, and `8`.

## Main declarations

* `QuaternionAlgebra.instDecidableEq`: decidable equality on `QuaternionAlgebra R c₁ c₂ c₃` over
  any base type `R` with decidable equality.
* `Quaternion.basisI`, `Quaternion.basisJ`, `Quaternion.basisK`, `Quaternion.coordSum`,
  `Quaternion.signFlip`: polymorphic standard imaginary units, the `R`-linear coordinate-sum form,
  and coordinatewise sign-flip involutions preserving `Quaternion.normSq`.
* `Quaternion.mapRingHom`, `Quaternion.mapRingEquiv`: covariant functoriality of `ℍ[R]` under ring
  homomorphisms `R →+* S` and ring equivalences `R ≃+* S`, compatible with `star` and
  `Quaternion.normSq`.
* `Quaternion.isUnit_iff_isUnit_normSq`: two-sided invertibility criterion `IsUnit q ↔
  IsUnit q.normSq` in `ℍ[R]`.
* `Quaternion.lipschitzSubring`, `Quaternion.lipschitzSubringEquiv`,
  `Quaternion.lipschitzUnitFinset`, `Quaternion.isUnit_iff_normSq_eq_one`,
  `Quaternion.isUnit_iff_mem_lipschitzUnitFinset`, `Quaternion.isUnit_tfae`: the Lipschitz subring
  in `ℍ[A]`, its canonical isomorphism `ℍ[ℤ] ≃+* lipschitzSubring A` in characteristic zero, and
  classification of the `8` units `{±1, ±i, ±j, ±k}` of `ℍ[ℤ]`.
* `Int.sum_sq_modEq_two_sum`, `Quaternion.normSq_modEq_coordSum_two`,
  `Quaternion.even_normSq_iff_even_coordSum`: modulo-`2` congruence between `q.normSq` and
  `coordSum ℤ q`.
* `Quaternion.HasHomogeneousParity`, `Quaternion.hasHomogeneousParity_tfae`,
  `Quaternion.four_dvd_normSq_iff_hasHomogeneousParity`, `Quaternion.modFourTwoCount`,
  `Quaternion.normSq_modEq_four_eight_of_forall_odd`,
  `Quaternion.normSq_modEq_four_mul_modFourTwoCount_eight_of_forall_even`,
  `Quaternion.eight_dvd_normSq_iff_forall_even_and_modFourTwoCount_mem`: homogeneous coordinate
  parity and modulo-`4` and modulo-`8` reduced-norm criteria on `ℍ[ℤ]`.
* `Quaternion.modFourNegOneCount`, `Quaternion.modFourNegOneCount_signFlip_update_of_odd`,
  `Quaternion.even_modFourNegOneCount_signFlip_update_iff_odd_of_odd`: count of coordinates
  congruent to `-1` modulo `4` and its parity reversal under single-coordinate sign flips at odd
  coordinates.
-/

@[expose] public section

open scoped Quaternion

namespace QuaternionAlgebra

/-- Decidable equality on `QuaternionAlgebra R c₁ c₂ c₃` induced by decidable equality on `R`. -/
@[instance_reducible]
def instDecidableEq {R : Type*} {c₁ c₂ c₃ : R} [DecidableEq R] :
    DecidableEq ℍ[R, c₁, c₂, c₃]
  | ⟨a₁, a₂, a₃, a₄⟩, ⟨b₁, b₂, b₃, b₄⟩ =>
    if h₁ : a₁ = b₁ then
      if h₂ : a₂ = b₂ then
        if h₃ : a₃ = b₃ then
          if h₄ : a₄ = b₄ then isTrue (by subst h₁ h₂ h₃ h₄; rfl)
          else isFalse fun h ↦ h₄ (congrArg QuaternionAlgebra.imK h)
        else isFalse fun h ↦ h₃ (congrArg QuaternionAlgebra.imJ h)
      else isFalse fun h ↦ h₂ (congrArg QuaternionAlgebra.imI h)
    else isFalse fun h ↦ h₁ (congrArg QuaternionAlgebra.re h)

attribute [instance] QuaternionAlgebra.instDecidableEq

end QuaternionAlgebra

namespace Quaternion

/-! ### Standard basis units and coordinate sign flips -/

section BasisAndSignFlip

variable {R : Type*} [Zero R] [One R] [Neg R]

variable (R) in
/-- The standard imaginary unit `i = ⟨0, 1, 0, 0⟩` in `ℍ[R]`. -/
def basisI : ℍ[R] := ⟨0, 1, 0, 0⟩

variable (R) in
/-- Defining formula for `Quaternion.basisI`. -/
theorem basisI_def : basisI R = ⟨0, 1, 0, 0⟩ := rfl

variable (R) in
/-- The standard imaginary unit `j = ⟨0, 0, 1, 0⟩` in `ℍ[R]`. -/
def basisJ : ℍ[R] := ⟨0, 0, 1, 0⟩

variable (R) in
/-- Defining formula for `Quaternion.basisJ`. -/
theorem basisJ_def : basisJ R = ⟨0, 0, 1, 0⟩ := rfl

variable (R) in
/-- The standard imaginary unit `k = ⟨0, 0, 0, 1⟩` in `ℍ[R]`. -/
def basisK : ℍ[R] := ⟨0, 0, 0, 1⟩

variable (R) in
/-- Defining formula for `Quaternion.basisK`. -/
theorem basisK_def : basisK R = ⟨0, 0, 0, 1⟩ := rfl

/-- Real coordinate of `basisI R`. -/
@[simp, grind =] theorem re_basisI : (basisI R).re = 0 := rfl

/-- `i`-coordinate of `basisI R`. -/
@[simp, grind =] theorem imI_basisI : (basisI R).imI = 1 := rfl

/-- `j`-coordinate of `basisI R`. -/
@[simp, grind =] theorem imJ_basisI : (basisI R).imJ = 0 := rfl

/-- `k`-coordinate of `basisI R`. -/
@[simp, grind =] theorem imK_basisI : (basisI R).imK = 0 := rfl

/-- Real coordinate of `basisJ R`. -/
@[simp, grind =] theorem re_basisJ : (basisJ R).re = 0 := rfl

/-- `i`-coordinate of `basisJ R`. -/
@[simp, grind =] theorem imI_basisJ : (basisJ R).imI = 0 := rfl

/-- `j`-coordinate of `basisJ R`. -/
@[simp, grind =] theorem imJ_basisJ : (basisJ R).imJ = 1 := rfl

/-- `k`-coordinate of `basisJ R`. -/
@[simp, grind =] theorem imK_basisJ : (basisJ R).imK = 0 := rfl

/-- Real coordinate of `basisK R`. -/
@[simp, grind =] theorem re_basisK : (basisK R).re = 0 := rfl

/-- `i`-coordinate of `basisK R`. -/
@[simp, grind =] theorem imI_basisK : (basisK R).imI = 0 := rfl

/-- `j`-coordinate of `basisK R`. -/
@[simp, grind =] theorem imJ_basisK : (basisK R).imJ = 0 := rfl

/-- `k`-coordinate of `basisK R`. -/
@[simp, grind =] theorem imK_basisK : (basisK R).imK = 1 := rfl

/-- Coordinatewise sign-flip map on `ℍ[R]` negating coordinate `i : Fin 4` precisely when `s i` is
`true`. -/
def signFlip (s : Fin 4 → Bool) (q : ℍ[R]) : ℍ[R] :=
  ⟨if s 0 then -q.re else q.re, if s 1 then -q.imI else q.imI,
    if s 2 then -q.imJ else q.imJ, if s 3 then -q.imK else q.imK⟩

/-- Defining formula for `Quaternion.signFlip`. -/
theorem signFlip_def (s : Fin 4 → Bool) (q : ℍ[R]) :
    signFlip s q =
      ⟨if s 0 then -q.re else q.re, if s 1 then -q.imI else q.imI,
        if s 2 then -q.imJ else q.imJ, if s 3 then -q.imK else q.imK⟩ := rfl

/-- Real coordinate of `signFlip s q`. -/
@[simp, grind =] theorem re_signFlip (s : Fin 4 → Bool) (q : ℍ[R]) :
    (signFlip s q).re = if s 0 then -q.re else q.re := rfl

/-- `i`-coordinate of `signFlip s q`. -/
@[simp, grind =] theorem imI_signFlip (s : Fin 4 → Bool) (q : ℍ[R]) :
    (signFlip s q).imI = if s 1 then -q.imI else q.imI := rfl

/-- `j`-coordinate of `signFlip s q`. -/
@[simp, grind =] theorem imJ_signFlip (s : Fin 4 → Bool) (q : ℍ[R]) :
    (signFlip s q).imJ = if s 2 then -q.imJ else q.imJ := rfl

/-- `k`-coordinate of `signFlip s q`. -/
@[simp, grind =] theorem imK_signFlip (s : Fin 4 → Bool) (q : ℍ[R]) :
    (signFlip s q).imK = if s 3 then -q.imK else q.imK := rfl

/-- The all-`false` sign flip acts as the identity on `ℍ[R]`. -/
@[simp, grind =]
theorem signFlip_false (q : ℍ[R]) : signFlip (fun _ ↦ false) q = q := by cases q; rfl

/-- The all-`true` sign flip acts as negation on `ℍ[R]`. -/
@[simp, grind =]
theorem signFlip_true (q : ℍ[R]) : signFlip (fun _ ↦ true) q = -q := by cases q; rfl

/-- Under `Quaternion.equivTuple`, `signFlip s q` negates coordinate `i` when `s i = true` and
fixes it otherwise. -/
theorem equivTuple_signFlip (s : Fin 4 → Bool) (q : ℍ[R]) (i : Fin 4) :
    equivTuple R (signFlip s q) i = if s i then -(equivTuple R q i) else equivTuple R q i := by
  fin_cases i <;> rfl

/-- Each coordinate of `signFlip s q` belongs to `{q_i, -q_i}`. -/
theorem equivTuple_signFlip_mem (s : Fin 4 → Bool) (q : ℍ[R]) (i : Fin 4) :
    equivTuple R (signFlip s q) i ∈ ({equivTuple R q i, -(equivTuple R q i)} : Set R) := by
  rw [equivTuple_signFlip]; cases s i <;> simp

/-- If `s 0 = false`, `signFlip s` fixes the real part of `q`. -/
theorem re_signFlip_of_apply_zero_eq_false {s : Fin 4 → Bool} (hs : s 0 = false) (q : ℍ[R]) :
    (signFlip s q).re = q.re := by rw [re_signFlip, hs]; rfl

/-- Single-coordinate sign flip via `Function.update (fun _ ↦ false) i true` negates coordinate `i`
and fixes all other coordinates. -/
theorem equivTuple_signFlip_update (i : Fin 4) (q : ℍ[R]) (j : Fin 4) :
    equivTuple R (signFlip (Function.update (fun _ ↦ false) i true) q) j =
      if j = i then -(equivTuple R q i) else equivTuple R q j := by
  rw [equivTuple_signFlip]; by_cases h : j = i <;> simp [h]

/-- A single-coordinate sign flip at index `i` negates coordinate `i`. -/
@[simp, grind =] theorem equivTuple_signFlip_update_self (i : Fin 4) (q : ℍ[R]) :
    equivTuple R (signFlip (Function.update (fun _ ↦ false) i true) q) i =
      -(equivTuple R q i) := by
  rw [equivTuple_signFlip, Function.update_self]; rfl

/-- A single-coordinate sign flip at index `i` leaves every coordinate `j ≠ i` unchanged. -/
theorem equivTuple_signFlip_update_of_ne {i j : Fin 4} (h : j ≠ i) (q : ℍ[R]) :
    equivTuple R (signFlip (Function.update (fun _ ↦ false) i true) q) j = equivTuple R q j := by
  rw [equivTuple_signFlip, Function.update_of_ne h]; rfl

/-- Negating a single imaginary coordinate (`i ≠ 0`) preserves the real part of `q`. -/
theorem re_signFlip_update_of_ne_zero {i : Fin 4} (hi : i ≠ 0) (q : ℍ[R]) :
    (signFlip (Function.update (fun _ ↦ false) i true) q).re = q.re :=
  re_signFlip_of_apply_zero_eq_false (by simp [Function.update_of_ne hi.symm]) q

end BasisAndSignFlip

section SignFlipInvolutive

variable {R : Type*} [Zero R] [One R] [InvolutiveNeg R]

/-- Applying `signFlip s` twice along the same mask `s` recovers the original quaternion. -/
@[simp, grind =] theorem signFlip_signFlip (s : Fin 4 → Bool) (q : ℍ[R]) :
    signFlip s (signFlip s q) = q := by
  cases q; simp only [signFlip]
  congr 1 <;> [cases s 0; cases s 1; cases s 2; cases s 3] <;> simp

/-- Every coordinate sign-flip map `signFlip s` is an involution on `ℍ[R]`. -/
theorem involutive_signFlip (s : Fin 4 → Bool) : Function.Involutive (signFlip s : ℍ[R] → ℍ[R]) :=
  signFlip_signFlip s

end SignFlipInvolutive

/-! ### Covariant functoriality of Hamilton quaternion rings -/

section Functoriality

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Covariant ring homomorphism `ℍ[R] →+* ℍ[S]` induced coordinatewise by `f : R →+* S`. -/
def mapRingHom (f : R →+* S) : ℍ[R] →+* ℍ[S] where
  toFun q := ⟨f q.re, f q.imI, f q.imJ, f q.imK⟩
  map_one' := by ext <;> simp
  map_mul' p q := by
    ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, map_sub, map_add, map_mul]
  map_zero' := by ext <;> simp
  map_add' p q := by ext <;> simp

/-- Defining formula for `Quaternion.mapRingHom`. -/
theorem mapRingHom_def (f : R →+* S) (q : ℍ[R]) :
    mapRingHom f q = ⟨f q.re, f q.imI, f q.imJ, f q.imK⟩ := rfl

/-- Evaluating `Quaternion.mapRingHom f` on a quaternion constructor `⟨a₀, a₁, a₂, a₃⟩`. -/
@[simp, grind =] theorem mapRingHom_mk (f : R →+* S) (a₀ a₁ a₂ a₃ : R) :
    mapRingHom f ⟨a₀, a₁, a₂, a₃⟩ = ⟨f a₀, f a₁, f a₂, f a₃⟩ := rfl

/-- Real coordinate of `mapRingHom f q`. -/
@[simp, grind =]
theorem re_mapRingHom (f : R →+* S) (q : ℍ[R]) : (mapRingHom f q).re = f q.re := rfl

/-- `i`-coordinate of `mapRingHom f q`. -/
@[simp, grind =]
theorem imI_mapRingHom (f : R →+* S) (q : ℍ[R]) : (mapRingHom f q).imI = f q.imI := rfl

/-- `j`-coordinate of `mapRingHom f q`. -/
@[simp, grind =]
theorem imJ_mapRingHom (f : R →+* S) (q : ℍ[R]) : (mapRingHom f q).imJ = f q.imJ := rfl

/-- `k`-coordinate of `mapRingHom f q`. -/
@[simp, grind =]
theorem imK_mapRingHom (f : R →+* S) (q : ℍ[R]) : (mapRingHom f q).imK = f q.imK := rfl

/-- Coordinatewise action of `Quaternion.mapRingHom f` under `Quaternion.equivTuple`. -/
@[simp, grind =] theorem equivTuple_mapRingHom (f : R →+* S) (q : ℍ[R]) (i : Fin 4) :
    equivTuple S (mapRingHom f q) i = f (equivTuple R q i) := by
  fin_cases i <;> rfl

/-- `Quaternion.mapRingHom` preserves identity ring homomorphisms. -/
@[simp, grind =]
theorem mapRingHom_id : mapRingHom (RingHom.id R) = RingHom.id ℍ[R] := by ext q <;> rfl

/-- `Quaternion.mapRingHom` preserves composition of ring homomorphisms. -/
theorem mapRingHom_comp (g : S →+* T) (f : R →+* S) :
    mapRingHom (g.comp f) = (mapRingHom g).comp (mapRingHom f) := by ext q <;> rfl

/-- Pointwise composition law for `Quaternion.mapRingHom`. -/
@[simp, grind =] theorem mapRingHom_comp_apply (g : S →+* T) (f : R →+* S) (q : ℍ[R]) :
    mapRingHom g (mapRingHom f q) = mapRingHom (g.comp f) q := rfl

/-- `Quaternion.mapRingHom f` sends scalar quaternions `(r : ℍ[R])` to `(f r : ℍ[S])`. -/
@[simp, grind =] theorem mapRingHom_apply_coe (f : R →+* S) (r : R) :
    mapRingHom f (r : ℍ[R]) = (f r : ℍ[S]) := by ext <;> simp

/-- `Quaternion.mapRingHom f` intertwines scalar multiplication by `r : R` with `f r : S`. -/
@[simp, grind =] theorem mapRingHom_smul (f : R →+* S) (r : R) (q : ℍ[R]) :
    mapRingHom f (r • q) = f r • mapRingHom f q := by ext <;> simp

/-- `Quaternion.mapRingHom f` maps `basisI R` to `basisI S`. -/
@[simp, grind =]
theorem mapRingHom_basisI (f : R →+* S) : mapRingHom f (basisI R) = basisI S := by ext <;> simp

/-- `Quaternion.mapRingHom f` maps `basisJ R` to `basisJ S`. -/
@[simp, grind =]
theorem mapRingHom_basisJ (f : R →+* S) : mapRingHom f (basisJ R) = basisJ S := by ext <;> simp

/-- `Quaternion.mapRingHom f` maps `basisK R` to `basisK S`. -/
@[simp, grind =]
theorem mapRingHom_basisK (f : R →+* S) : mapRingHom f (basisK R) = basisK S := by ext <;> simp

/-- `Quaternion.mapRingHom` commutes with quaternion conjugation `star`. -/
@[simp, grind =] theorem mapRingHom_star (f : R →+* S) (q : ℍ[R]) :
    mapRingHom f (star q) = star (mapRingHom f q) := by ext <;> simp

/-- `Quaternion.mapRingHom` commutes with coordinatewise sign flips. -/
@[simp, grind =] theorem mapRingHom_signFlip (f : R →+* S) (s : Fin 4 → Bool) (q : ℍ[R]) :
    mapRingHom f (signFlip s q) = signFlip s (mapRingHom f q) := by
  ext <;> simp only [re_mapRingHom, imI_mapRingHom, imJ_mapRingHom, imK_mapRingHom,
    re_signFlip, imI_signFlip, imJ_signFlip, imK_signFlip] <;>
    split_ifs <;> simp

/-- `Quaternion.mapRingHom` intertwines the reduced norm `Quaternion.normSq` with `f`. -/
@[simp, grind =] theorem normSq_mapRingHom (f : R →+* S) (q : ℍ[R]) :
    (mapRingHom f q).normSq = f q.normSq := by simp [normSq_def']

/-- `Quaternion.mapRingHom` preserves injectivity. -/
theorem mapRingHom_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (mapRingHom f) := fun _ _ hpq ↦
  QuaternionAlgebra.ext (hf (congrArg QuaternionAlgebra.re hpq))
    (hf (congrArg QuaternionAlgebra.imI hpq))
    (hf (congrArg QuaternionAlgebra.imJ hpq))
    (hf (congrArg QuaternionAlgebra.imK hpq))

/-- `Quaternion.mapRingHom` preserves surjectivity. -/
theorem mapRingHom_surjective {f : R →+* S} (hf : Function.Surjective f) :
    Function.Surjective (mapRingHom f) := fun q ↦ by
  obtain ⟨a₀, ha₀⟩ := hf q.re
  obtain ⟨a₁, ha₁⟩ := hf q.imI
  obtain ⟨a₂, ha₂⟩ := hf q.imJ
  obtain ⟨a₃, ha₃⟩ := hf q.imK
  exact ⟨⟨a₀, a₁, a₂, a₃⟩, by ext <;> assumption⟩

/-- Ring equivalence `ℍ[R] ≃+* ℍ[S]` induced coordinatewise by `e : R ≃+* S`. -/
def mapRingEquiv (e : R ≃+* S) : ℍ[R] ≃+* ℍ[S] :=
  RingEquiv.ofRingHom (mapRingHom e.toRingHom) (mapRingHom e.symm.toRingHom)
    (by rw [← mapRingHom_comp, e.toRingHom_comp_symm_toRingHom, mapRingHom_id])
    (by rw [← mapRingHom_comp, e.symm_toRingHom_comp_toRingHom, mapRingHom_id])

/-- Defining formula for `Quaternion.mapRingEquiv`. -/
theorem mapRingEquiv_def (e : R ≃+* S) (q : ℍ[R]) :
    mapRingEquiv e q = ⟨e q.re, e q.imI, e q.imJ, e q.imK⟩ := rfl

/-- Applying `Quaternion.mapRingEquiv e` agrees with `Quaternion.mapRingHom e.toRingHom`. -/
theorem mapRingEquiv_apply (e : R ≃+* S) (q : ℍ[R]) :
    mapRingEquiv e q = mapRingHom e.toRingHom q := rfl

/-- Real coordinate of `mapRingEquiv e q`. -/
@[simp, grind =]
theorem re_mapRingEquiv (e : R ≃+* S) (q : ℍ[R]) : (mapRingEquiv e q).re = e q.re := rfl

/-- `i`-coordinate of `mapRingEquiv e q`. -/
@[simp, grind =]
theorem imI_mapRingEquiv (e : R ≃+* S) (q : ℍ[R]) : (mapRingEquiv e q).imI = e q.imI := rfl

/-- `j`-coordinate of `mapRingEquiv e q`. -/
@[simp, grind =]
theorem imJ_mapRingEquiv (e : R ≃+* S) (q : ℍ[R]) : (mapRingEquiv e q).imJ = e q.imJ := rfl

/-- `k`-coordinate of `mapRingEquiv e q`. -/
@[simp, grind =]
theorem imK_mapRingEquiv (e : R ≃+* S) (q : ℍ[R]) : (mapRingEquiv e q).imK = e q.imK := rfl

/-- `Quaternion.mapRingEquiv` sends `RingEquiv.refl R` to `RingEquiv.refl ℍ[R]`. -/
@[simp, grind =]
theorem mapRingEquiv_refl : mapRingEquiv (RingEquiv.refl R) = RingEquiv.refl ℍ[R] := by
  ext q <;> rfl

/-- `Quaternion.mapRingEquiv` commutes with `RingEquiv.symm`. -/
@[simp, grind =] theorem mapRingEquiv_symm (e : R ≃+* S) :
    (mapRingEquiv e).symm = mapRingEquiv e.symm := rfl

/-- `Quaternion.mapRingEquiv` commutes with `RingEquiv.trans`. -/
theorem mapRingEquiv_trans (e₁ : R ≃+* S) (e₂ : S ≃+* T) :
    (mapRingEquiv e₁).trans (mapRingEquiv e₂) = mapRingEquiv (e₁.trans e₂) := by
  ext q <;> rfl

/-- `Quaternion.mapRingEquiv e` sends scalar quaternions `(r : ℍ[R])` to `(e r : ℍ[S])`. -/
@[simp, grind =] theorem mapRingEquiv_apply_coe (e : R ≃+* S) (r : R) :
    mapRingEquiv e (r : ℍ[R]) = (e r : ℍ[S]) :=
  mapRingHom_apply_coe e.toRingHom r

/-- `Quaternion.mapRingEquiv e` commutes with quaternion conjugation `star`. -/
@[simp, grind =] theorem mapRingEquiv_star (e : R ≃+* S) (q : ℍ[R]) :
    mapRingEquiv e (star q) = star (mapRingEquiv e q) :=
  mapRingHom_star e.toRingHom q

/-- `Quaternion.mapRingEquiv e` intertwines the reduced norm `Quaternion.normSq` with `e`. -/
@[simp, grind =] theorem normSq_mapRingEquiv (e : R ≃+* S) (q : ℍ[R]) :
    (mapRingEquiv e q).normSq = e q.normSq :=
  normSq_mapRingHom e.toRingHom q

end Functoriality

/-! ### Basis algebra, linear coordinate sum, and two-sided invertibility -/

section BasisAndUnits

variable {R : Type*} [CommRing R]

/-- Hamilton relation `i * i = -1` in `ℍ[R]`. -/
@[simp, grind =] theorem basisI_mul_basisI : basisI R * basisI R = (-1 : ℍ[R]) := by ext <;> simp

/-- Hamilton relation `j * j = -1` in `ℍ[R]`. -/
@[simp, grind =] theorem basisJ_mul_basisJ : basisJ R * basisJ R = (-1 : ℍ[R]) := by ext <;> simp

/-- Hamilton relation `k * k = -1` in `ℍ[R]`. -/
@[simp, grind =] theorem basisK_mul_basisK : basisK R * basisK R = (-1 : ℍ[R]) := by ext <;> simp

/-- Hamilton relation `i ^ 2 = -1` in `ℍ[R]`. -/
@[simp, grind =] theorem basisI_sq : basisI R ^ 2 = (-1 : ℍ[R]) := by rw [sq, basisI_mul_basisI]

/-- Hamilton relation `j ^ 2 = -1` in `ℍ[R]`. -/
@[simp, grind =] theorem basisJ_sq : basisJ R ^ 2 = (-1 : ℍ[R]) := by rw [sq, basisJ_mul_basisJ]

/-- Hamilton relation `k ^ 2 = -1` in `ℍ[R]`. -/
@[simp, grind =] theorem basisK_sq : basisK R ^ 2 = (-1 : ℍ[R]) := by rw [sq, basisK_mul_basisK]

/-- Hamilton relation `i * j = k` in `ℍ[R]`. -/
@[simp, grind =] theorem basisI_mul_basisJ : basisI R * basisJ R = basisK R := by ext <;> simp

/-- Hamilton relation `j * i = -k` in `ℍ[R]`. -/
@[simp, grind =] theorem basisJ_mul_basisI : basisJ R * basisI R = -basisK R := by ext <;> simp

/-- Hamilton relation `j * k = i` in `ℍ[R]`. -/
@[simp, grind =] theorem basisJ_mul_basisK : basisJ R * basisK R = basisI R := by ext <;> simp

/-- Hamilton relation `k * j = -i` in `ℍ[R]`. -/
@[simp, grind =] theorem basisK_mul_basisJ : basisK R * basisJ R = -basisI R := by ext <;> simp

/-- Hamilton relation `k * i = j` in `ℍ[R]`. -/
@[simp, grind =] theorem basisK_mul_basisI : basisK R * basisI R = basisJ R := by ext <;> simp

/-- Hamilton relation `i * k = -j` in `ℍ[R]`. -/
@[simp, grind =] theorem basisI_mul_basisK : basisI R * basisK R = -basisJ R := by ext <;> simp

/-- Hamilton's relation `i * j * k = -1` in `ℍ[R]`. -/
theorem basisI_mul_basisJ_mul_basisK : basisI R * basisJ R * basisK R = (-1 : ℍ[R]) := by
  rw [basisI_mul_basisJ, basisK_mul_basisK]

/-- Conjugation negates the imaginary unit `i` in `ℍ[R]`. -/
@[simp, grind =] theorem star_basisI : star (basisI R) = -basisI R := by ext <;> simp

/-- Conjugation negates the imaginary unit `j` in `ℍ[R]`. -/
@[simp, grind =] theorem star_basisJ : star (basisJ R) = -basisJ R := by ext <;> simp

/-- Conjugation negates the imaginary unit `k` in `ℍ[R]`. -/
@[simp, grind =] theorem star_basisK : star (basisK R) = -basisK R := by ext <;> simp

/-- The reduced norm of `basisI R` is `1`. -/
@[simp, grind =] theorem normSq_basisI : (basisI R).normSq = 1 := by simp [normSq_def']

/-- The reduced norm of `basisJ R` is `1`. -/
@[simp, grind =] theorem normSq_basisJ : (basisJ R).normSq = 1 := by simp [normSq_def']

/-- The reduced norm of `basisK R` is `1`. -/
@[simp, grind =] theorem normSq_basisK : (basisK R).normSq = 1 := by simp [normSq_def']

/-- Standard basis expansion `q = q.re + q.imI • i + q.imJ • j + q.imK • k` in `ℍ[R]`. -/
theorem eq_coe_re_add_smul_basis (q : ℍ[R]) :
    q = q.re + q.imI • basisI R + q.imJ • basisJ R + q.imK • basisK R := by ext <;> simp

/-- Multiplicative standard basis expansion in `ℍ[R]`. -/
theorem eq_coe_re_add_mul_basis (q : ℍ[R]) :
    q = q.re + (q.imI : ℍ[R]) * basisI R + (q.imJ : ℍ[R]) * basisJ R +
      (q.imK : ℍ[R]) * basisK R := by
  simp only [coe_mul_eq_smul]; exact eq_coe_re_add_smul_basis q

/-- Uniqueness of coordinates in the standard basis `(1, i, j, k)` of `ℍ[R]`. -/
theorem eq_coe_add_smul_basis_iff (q : ℍ[R]) (a₀ a₁ a₂ a₃ : R) :
    q = a₀ + a₁ • basisI R + a₂ • basisJ R + a₃ • basisK R ↔
      q.re = a₀ ∧ q.imI = a₁ ∧ q.imJ = a₂ ∧ q.imK = a₃ := by
  rw [Quaternion.ext_iff]; simp

variable (R) in
/-- The `R`-linear coordinate-sum functional `q ↦ q.re + q.imI + q.imJ + q.imK` on `ℍ[R]`. -/
def coordSum : ℍ[R] →ₗ[R] R where
  toFun q := q.re + q.imI + q.imJ + q.imK
  map_add' p q := by simp only [re_add, imI_add, imJ_add, imK_add]; ring
  map_smul' r q := by
    simp only [re_smul, imI_smul, imJ_smul, imK_smul, smul_eq_mul, RingHom.id_apply]; ring

variable (R) in
/-- Defining formula for `Quaternion.coordSum`. -/
theorem coordSum_def (q : ℍ[R]) : coordSum R q = q.re + q.imI + q.imJ + q.imK := rfl

/-- Evaluation formula for `Quaternion.coordSum`. -/
@[simp, grind =]
theorem coordSum_apply (q : ℍ[R]) : coordSum R q = q.re + q.imI + q.imJ + q.imK := rfl

/-- The coordinate sum of `1 : ℍ[R]` is `1`. -/
@[grind =] theorem coordSum_one : coordSum R 1 = 1 := by simp

/-- The coordinate sum of `basisI R` is `1`. -/
@[grind =] theorem coordSum_basisI : coordSum R (basisI R) = 1 := by simp

/-- The coordinate sum of `basisJ R` is `1`. -/
@[grind =] theorem coordSum_basisJ : coordSum R (basisJ R) = 1 := by simp

/-- The coordinate sum of `basisK R` is `1`. -/
@[grind =] theorem coordSum_basisK : coordSum R (basisK R) = 1 := by simp

/-- The coordinate sum of a scalar quaternion `(r : ℍ[R])` is `r`. -/
@[grind =] theorem coordSum_coe (r : R) : coordSum R (r : ℍ[R]) = r := by simp

/-- Summing `Quaternion.equivTuple R q` over `Fin 4` yields `coordSum R q`. -/
theorem sum_equivTuple_eq_coordSum (q : ℍ[R]) :
    ∑ i : Fin 4, equivTuple R q i = coordSum R q := by rw [Fin.sum_univ_four]; rfl

/-- Summing the squares of `Quaternion.equivTuple R q` over `Fin 4` yields `q.normSq`. -/
private lemma sum_sq_equivTuple_eq_normSq (q : ℍ[R]) :
    ∑ i : Fin 4, (equivTuple R q i) ^ 2 = q.normSq := by rw [Fin.sum_univ_four, normSq_def']; rfl

/-- Every coordinate sign-flip map preserves the reduced norm `Quaternion.normSq`. -/
@[simp, grind =] theorem normSq_signFlip (s : Fin 4 → Bool) (q : ℍ[R]) :
    (signFlip s q).normSq = q.normSq := by
  have hsq (b : Bool) (x : R) : (if b then -x else x) ^ 2 = x ^ 2 := by cases b <;> simp
  simp only [normSq_def', re_signFlip, imI_signFlip, imJ_signFlip, imK_signFlip, hsq]

/-- An element `q : ℍ[R]` is a two-sided unit if and only if `q.normSq` is a unit in `R`. -/
theorem isUnit_iff_isUnit_normSq (q : ℍ[R]) : IsUnit q ↔ IsUnit q.normSq := by
  refine ⟨fun h ↦ h.map normSq, ?_⟩
  rintro ⟨u, hu⟩
  refine isUnit_iff_exists.mpr ⟨(↑u⁻¹ : R) • star q, ?_, ?_⟩
  · rw [Algebra.mul_smul_comm, self_mul_star, smul_coe, ← hu, u.inv_mul, coe_one]
  · rw [Algebra.smul_mul_assoc, star_mul_self, smul_coe, ← hu, u.inv_mul, coe_one]

end BasisAndUnits

/-! ### The Lipschitz subring and classification of Lipschitz units -/

section LipschitzSubring

variable {A : Type*} [CommRing A]

variable (A) in
/-- The Lipschitz quaternion subring `ℤ + ℤi + ℤj + ℤk ⊆ ℍ[A]`, defined as the range of
`Quaternion.mapRingHom (Int.castRingHom A)`. -/
def lipschitzSubring : Subring ℍ[A] := (mapRingHom (Int.castRingHom A)).range

variable (A) in
/-- Defining formula for `Quaternion.lipschitzSubring`. -/
theorem lipschitzSubring_def : lipschitzSubring A = (mapRingHom (Int.castRingHom A)).range := rfl

/-- Membership in `lipschitzSubring A` means lying in the image of `ℍ[ℤ]` under
`mapRingHom (Int.castRingHom A)`. -/
theorem mem_lipschitzSubring_iff_exists_mapRingHom {x : ℍ[A]} :
    x ∈ lipschitzSubring A ↔ ∃ q : ℍ[ℤ], mapRingHom (Int.castRingHom A) q = x := Iff.rfl

/-- Membership in `lipschitzSubring A` is equivalent to having integer coordinates along
`(1, i, j, k)`. -/
@[simp, grind =] theorem mem_lipschitzSubring_iff {x : ℍ[A]} :
    x ∈ lipschitzSubring A ↔
      ∃ a₀ a₁ a₂ a₃ : ℤ,
        x = a₀ + a₁ • basisI A + a₂ • basisJ A + a₃ • basisK A := by
  rw [mem_lipschitzSubring_iff_exists_mapRingHom]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨q.re, q.imI, q.imJ, q.imK, by subst hq; ext <;> simp⟩,
    fun ⟨a₀, a₁, a₂, a₃, hx⟩ ↦ ⟨⟨a₀, a₁, a₂, a₃⟩, by subst hx; ext <;> simp⟩⟩

/-- The imaginary unit `basisI A` belongs to `lipschitzSubring A`. -/
theorem basisI_mem_lipschitzSubring : basisI A ∈ lipschitzSubring A :=
  ⟨basisI ℤ, mapRingHom_basisI (Int.castRingHom A)⟩

/-- The imaginary unit `basisJ A` belongs to `lipschitzSubring A`. -/
theorem basisJ_mem_lipschitzSubring : basisJ A ∈ lipschitzSubring A :=
  ⟨basisJ ℤ, mapRingHom_basisJ (Int.castRingHom A)⟩

/-- The imaginary unit `basisK A` belongs to `lipschitzSubring A`. -/
theorem basisK_mem_lipschitzSubring : basisK A ∈ lipschitzSubring A :=
  ⟨basisK ℤ, mapRingHom_basisK (Int.castRingHom A)⟩

/-- `lipschitzSubring A` is closed under quaternion conjugation `star`. -/
theorem star_mem_lipschitzSubring {x : ℍ[A]} (hx : x ∈ lipschitzSubring A) :
    star x ∈ lipschitzSubring A := by
  rcases hx with ⟨q, rfl⟩
  exact ⟨star q, mapRingHom_star (Int.castRingHom A) q⟩

/-- An element `x : ℍ[A]` has `star x ∈ lipschitzSubring A` if and only if
`x ∈ lipschitzSubring A`. -/
@[grind =] theorem star_mem_lipschitzSubring_iff {x : ℍ[A]} :
    star x ∈ lipschitzSubring A ↔ x ∈ lipschitzSubring A :=
  ⟨fun h ↦ star_star x ▸ star_mem_lipschitzSubring h, star_mem_lipschitzSubring⟩

end LipschitzSubring

section LipschitzSubringCharZero

variable (A : Type*) [CommRing A] [CharZero A]

/-- In characteristic zero, the canonical map `ℍ[ℤ] →+* ℍ[A]` is injective. -/
theorem mapRingHom_intCastRingHom_injective :
    Function.Injective (mapRingHom (Int.castRingHom A)) :=
  mapRingHom_injective Int.cast_injective

/-- In characteristic zero, `ℍ[ℤ]` is canonically isomorphic as a ring to `lipschitzSubring A`. -/
noncomputable def lipschitzSubringEquiv : ℍ[ℤ] ≃+* lipschitzSubring A :=
  RingEquiv.ofBijective (mapRingHom (Int.castRingHom A)).rangeRestrict
    ⟨fun _ _ h ↦ mapRingHom_intCastRingHom_injective A (congrArg Subtype.val h),
      (mapRingHom (Int.castRingHom A)).rangeRestrict_surjective⟩

/-- Underlying value of `lipschitzSubringEquiv A q` in `ℍ[A]`. -/
@[simp, grind =] theorem lipschitzSubringEquiv_apply (q : ℍ[ℤ]) :
    (lipschitzSubringEquiv A q : ℍ[A]) = mapRingHom (Int.castRingHom A) q := rfl

/-- Left inverse formula for `(lipschitzSubringEquiv A).symm` on elements in the image of `ℍ[ℤ]`. -/
@[simp, grind =] theorem lipschitzSubringEquiv_symm_apply (q : ℍ[ℤ])
    (hq : mapRingHom (Int.castRingHom A) q ∈ lipschitzSubring A) :
    (lipschitzSubringEquiv A).symm ⟨mapRingHom (Int.castRingHom A) q, hq⟩ = q := by
  apply (lipschitzSubringEquiv A).injective
  exact Subtype.ext (congrArg Subtype.val ((lipschitzSubringEquiv A).apply_symm_apply ⟨_, hq⟩))

/-- Applying `mapRingHom (Int.castRingHom A)` to `(lipschitzSubringEquiv A).symm x` recovers
`(x : ℍ[A])`. -/
@[simp, grind =] theorem mapRingHom_lipschitzSubringEquiv_symm (x : lipschitzSubring A) :
    mapRingHom (Int.castRingHom A) ((lipschitzSubringEquiv A).symm x) = (x : ℍ[A]) :=
  congrArg Subtype.val ((lipschitzSubringEquiv A).apply_symm_apply x)

end LipschitzSubringCharZero

section LipschitzUnits

/-- A Lipschitz quaternion `q : ℍ[ℤ]` is a unit if and only if `q.normSq = 1`. -/
theorem isUnit_iff_normSq_eq_one (q : ℍ[ℤ]) : IsUnit q ↔ q.normSq = 1 := by
  rw [isUnit_iff_isUnit_normSq, Int.isUnit_iff]
  have hnn : 0 ≤ q.normSq := normSq_nonneg
  omega

/-- The `8`-element finite set `{±1, ±i, ±j, ±k}` of units in `ℍ[ℤ]`. -/
def lipschitzUnitFinset : Finset ℍ[ℤ] :=
  {1, -1, basisI ℤ, -basisI ℤ, basisJ ℤ, -basisJ ℤ, basisK ℤ, -basisK ℤ}

/-- Defining formula for `Quaternion.lipschitzUnitFinset`. -/
theorem lipschitzUnitFinset_def :
    lipschitzUnitFinset =
      {1, -1, basisI ℤ, -basisI ℤ, basisJ ℤ, -basisJ ℤ, basisK ℤ, -basisK ℤ} := rfl

/-- There are exactly `8` Lipschitz quaternion units. -/
@[simp, grind =] theorem card_lipschitzUnitFinset : lipschitzUnitFinset.card = 8 := by decide

private lemma int_eq_zero_or_one_or_neg_one_of_sq_le_one {x : ℤ} (hx : x ^ 2 ≤ 1) :
    x = 0 ∨ x = 1 ∨ x = -1 := by
  have : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega

/-- A Lipschitz quaternion belongs to `lipschitzUnitFinset` if and only if its reduced norm is
`1`. -/
theorem mem_lipschitzUnitFinset_iff_normSq_eq_one (q : ℍ[ℤ]) :
    q ∈ lipschitzUnitFinset ↔ q.normSq = 1 := by
  constructor
  · intro hq
    simp only [lipschitzUnitFinset, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rcases q with ⟨a, b, c, d⟩
    rw [normSq_def']; dsimp; intro hq
    have ha2 : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hb2 : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]
    have hc2 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]
    have hd2 : d ^ 2 ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    simp only [lipschitzUnitFinset, Finset.mem_insert, Finset.mem_singleton]
    rcases int_eq_zero_or_one_or_neg_one_of_sq_le_one ha2 with rfl | rfl | rfl
    · rcases int_eq_zero_or_one_or_neg_one_of_sq_le_one hb2 with rfl | rfl | rfl
      · rcases int_eq_zero_or_one_or_neg_one_of_sq_le_one hc2 with rfl | rfl | rfl
        · rcases int_eq_zero_or_one_or_neg_one_of_sq_le_one hd2 with rfl | rfl | rfl
          · norm_num at hq
          · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl
          · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr rfl
        · obtain rfl : d = 0 := by nlinarith
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl
        · obtain rfl : d = 0 := by nlinarith
          exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl
      · obtain ⟨rfl, rfl⟩ : c = 0 ∧ d = 0 :=
          ⟨by nlinarith [sq_nonneg d], by nlinarith [sq_nonneg c]⟩
        exact Or.inr <| Or.inr <| Or.inl rfl
      · obtain ⟨rfl, rfl⟩ : c = 0 ∧ d = 0 :=
          ⟨by nlinarith [sq_nonneg d], by nlinarith [sq_nonneg c]⟩
        exact Or.inr <| Or.inr <| Or.inr <| Or.inl rfl
    · obtain ⟨rfl, rfl, rfl⟩ : b = 0 ∧ c = 0 ∧ d = 0 :=
        ⟨by nlinarith [sq_nonneg c, sq_nonneg d], by nlinarith [sq_nonneg b, sq_nonneg d],
          by nlinarith [sq_nonneg b, sq_nonneg c]⟩
      exact Or.inl rfl
    · obtain ⟨rfl, rfl, rfl⟩ : b = 0 ∧ c = 0 ∧ d = 0 :=
        ⟨by nlinarith [sq_nonneg c, sq_nonneg d], by nlinarith [sq_nonneg b, sq_nonneg d],
          by nlinarith [sq_nonneg b, sq_nonneg c]⟩
      exact Or.inr <| Or.inl rfl

/-- A Lipschitz quaternion is a unit if and only if it belongs to `lipschitzUnitFinset`. -/
theorem isUnit_iff_mem_lipschitzUnitFinset (q : ℍ[ℤ]) : IsUnit q ↔ q ∈ lipschitzUnitFinset :=
  (isUnit_iff_normSq_eq_one q).trans (mem_lipschitzUnitFinset_iff_normSq_eq_one q).symm

/-- Equivalence of two-sided invertibility, unit norm, and membership in `lipschitzUnitFinset` on
`ℍ[ℤ]`. -/
theorem isUnit_tfae (q : ℍ[ℤ]) : [IsUnit q, q.normSq = 1, q ∈ lipschitzUnitFinset].TFAE := by
  refine List.tfae_of_forall (b := q.normSq = 1) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact isUnit_iff_normSq_eq_one q
  · exact Iff.rfl
  · exact mem_lipschitzUnitFinset_iff_normSq_eq_one q

end LipschitzUnits

end Quaternion

/-! ### Dyadic parity and congruences modulo `2`, `4`, and `8` -/

namespace Int

/-- Over any finite indexing set `s`, `∑ i ∈ s, (a i) ^ 2 ≡ ∑ i ∈ s, a i [ZMOD 2]`. -/
theorem sum_sq_modEq_two_sum {ι : Type*} (s : Finset ι) (a : ι → ℤ) :
    (∑ i ∈ s, (a i) ^ 2) ≡ (∑ i ∈ s, a i) [ZMOD 2] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Int.ModEq.refl]
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact Int.ModEq.add (Int.sq_emod_two (a j)) ih

end Int

namespace Quaternion

private lemma even_sq_emod_eight {x : ℤ} (hx : Even x) :
    x ^ 2 % 8 = if x % 4 = 2 then 4 else 0 := by
  rcases hx with ⟨m, rfl⟩
  rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h1 : (r + r + (r + r)) % 4 = 0 := by omega
    have h2 : (r + r + (r + r)) ^ 2 = 8 * (2 * r ^ 2) := by ring
    omega
  · have h1 : (2 * r + 1 + (2 * r + 1)) % 4 = 2 := by omega
    have h2 : (2 * r + 1 + (2 * r + 1)) ^ 2 = 8 * (2 * r ^ 2 + 2 * r) + 4 := by ring
    omega

/-- For every `q : ℍ[ℤ]`, `q.normSq ≡ coordSum ℤ q [ZMOD 2]`. -/
theorem normSq_modEq_coordSum_two (q : ℍ[ℤ]) : q.normSq ≡ coordSum ℤ q [ZMOD 2] := by
  rw [← sum_sq_equivTuple_eq_normSq, ← sum_equivTuple_eq_coordSum]
  exact Int.sum_sq_modEq_two_sum Finset.univ (equivTuple ℤ q)

/-- For every `q : ℍ[ℤ]`, `q.normSq` is even if and only if `coordSum ℤ q` is even. -/
theorem even_normSq_iff_even_coordSum (q : ℍ[ℤ]) : Even q.normSq ↔ Even (coordSum ℤ q) := by
  have h : q.normSq % 2 = coordSum ℤ q % 2 := normSq_modEq_coordSum_two q
  rw [Int.even_iff, Int.even_iff, h]

/-- A Lipschitz quaternion `q : ℍ[ℤ]` has homogeneous coordinate parity (`D₄` sublattice) if any
two of its four coordinates are congruent modulo `2`. -/
def HasHomogeneousParity (q : ℍ[ℤ]) : Prop :=
  ∀ i j : Fin 4, equivTuple ℤ q i ≡ equivTuple ℤ q j [ZMOD 2]

/-- Defining formula for `Quaternion.HasHomogeneousParity`. -/
theorem hasHomogeneousParity_def (q : ℍ[ℤ]) :
    q.HasHomogeneousParity = ∀ i j : Fin 4, equivTuple ℤ q i ≡ equivTuple ℤ q j [ZMOD 2] := rfl

/-- Unfolding characterization of `Quaternion.HasHomogeneousParity`. -/
@[simp, grind =] theorem hasHomogeneousParity_iff (q : ℍ[ℤ]) :
    q.HasHomogeneousParity ↔ ∀ i j : Fin 4, equivTuple ℤ q i ≡ equivTuple ℤ q j [ZMOD 2] :=
  Iff.rfl

/-- Homogeneous coordinate parity is equivalent to matching the parity of `q.re` across all three
imaginary coordinates. -/
theorem hasHomogeneousParity_iff_re_modEq (q : ℍ[ℤ]) :
    q.HasHomogeneousParity ↔
      q.re ≡ q.imI [ZMOD 2] ∧ q.re ≡ q.imJ [ZMOD 2] ∧ q.re ≡ q.imK [ZMOD 2] := by
  rw [hasHomogeneousParity_iff]
  refine ⟨fun h ↦ ⟨h 0 1, h 0 2, h 0 3⟩, ?_⟩
  rintro ⟨h1, h2, h3⟩ i j
  rw [Int.ModEq] at h1 h2 h3 ⊢
  fin_cases i <;> fin_cases j <;> dsimp <;> omega

/-- Homogeneous coordinate parity holds if and only if either all four coordinates are even or all
four coordinates are odd. -/
theorem hasHomogeneousParity_iff_forall_even_or_forall_odd (q : ℍ[ℤ]) :
    q.HasHomogeneousParity ↔
      (∀ i : Fin 4, Even (equivTuple ℤ q i)) ∨ (∀ i : Fin 4, Odd (equivTuple ℤ q i)) := by
  rw [hasHomogeneousParity_iff]
  constructor
  · intro h
    rcases Int.even_or_odd (equivTuple ℤ q 0) with h0 | h0
    · refine Or.inl fun i ↦ ?_
      have hi : equivTuple ℤ q i % 2 = equivTuple ℤ q 0 % 2 := h i 0
      rw [Int.even_iff] at h0 ⊢; omega
    · refine Or.inr fun i ↦ ?_
      have hi : equivTuple ℤ q i % 2 = equivTuple ℤ q 0 % 2 := h i 0
      rw [Int.odd_iff] at h0 ⊢; omega
  · rintro (heven | hodd) i j
    · rw [Int.ModEq, Int.even_iff.mp (heven i), Int.even_iff.mp (heven j)]
    · rw [Int.ModEq, Int.odd_iff.mp (hodd i), Int.odd_iff.mp (hodd j)]

/-- Three-way equivalence (`List.TFAE`) for `Quaternion.HasHomogeneousParity`. -/
theorem hasHomogeneousParity_tfae (q : ℍ[ℤ]) :
    [q.HasHomogeneousParity,
      q.re ≡ q.imI [ZMOD 2] ∧ q.re ≡ q.imJ [ZMOD 2] ∧ q.re ≡ q.imK [ZMOD 2],
      (∀ i : Fin 4, Even (equivTuple ℤ q i)) ∨
        (∀ i : Fin 4, Odd (equivTuple ℤ q i))].TFAE := by
  refine List.tfae_of_forall (b := q.HasHomogeneousParity) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact (hasHomogeneousParity_iff_re_modEq q).symm
  · exact (hasHomogeneousParity_iff_forall_even_or_forall_odd q).symm

/-- `0 : ℍ[ℤ]` has homogeneous coordinate parity. -/
theorem hasHomogeneousParity_zero : HasHomogeneousParity (0 : ℍ[ℤ]) := by
  rw [hasHomogeneousParity_iff_re_modEq]; exact ⟨rfl, rfl, rfl⟩

/-- Homogeneous coordinate parity is closed under addition. -/
theorem HasHomogeneousParity.add {p q : ℍ[ℤ]}
    (hp : p.HasHomogeneousParity) (hq : q.HasHomogeneousParity) :
    (p + q).HasHomogeneousParity := by
  rw [hasHomogeneousParity_iff_re_modEq] at hp hq ⊢
  exact ⟨hp.1.add hq.1, hp.2.1.add hq.2.1, hp.2.2.add hq.2.2⟩

/-- Homogeneous coordinate parity is closed under negation. -/
theorem HasHomogeneousParity.neg {q : ℍ[ℤ]} (hq : q.HasHomogeneousParity) :
    (-q).HasHomogeneousParity := by
  rw [hasHomogeneousParity_iff_re_modEq] at hq ⊢
  exact ⟨hq.1.neg, hq.2.1.neg, hq.2.2.neg⟩

/-- Homogeneous coordinate parity is closed under subtraction. -/
theorem HasHomogeneousParity.sub {p q : ℍ[ℤ]}
    (hp : p.HasHomogeneousParity) (hq : q.HasHomogeneousParity) :
    (p - q).HasHomogeneousParity := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

/-- Homogeneous coordinate parity is closed under quaternion conjugation `star`. -/
theorem HasHomogeneousParity.star {q : ℍ[ℤ]} (hq : q.HasHomogeneousParity) :
    (star q).HasHomogeneousParity := by
  rw [hasHomogeneousParity_iff_re_modEq] at hq ⊢
  rcases hq with ⟨h1, h2, h3⟩
  rw [Int.ModEq] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> rw [Int.ModEq] <;>
    simp only [re_star, imI_star, imJ_star, imK_star] <;> omega

/-- Homogeneous coordinate parity is preserved by every coordinate sign flip. -/
theorem HasHomogeneousParity.signFlip {q : ℍ[ℤ]} (s : Fin 4 → Bool)
    (hq : q.HasHomogeneousParity) :
    (Quaternion.signFlip s q).HasHomogeneousParity := by
  rw [hasHomogeneousParity_iff] at hq ⊢
  intro i j
  have hij : equivTuple ℤ q i % 2 = equivTuple ℤ q j % 2 := hq i j
  rw [equivTuple_signFlip, equivTuple_signFlip, Int.ModEq]
  cases s i <;> cases s j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- A coordinate sign flip preserves `HasHomogeneousParity` in both directions. -/
@[grind =] theorem hasHomogeneousParity_signFlip_iff (s : Fin 4 → Bool) (q : ℍ[ℤ]) :
    (signFlip s q).HasHomogeneousParity ↔ q.HasHomogeneousParity :=
  ⟨fun h ↦ signFlip_signFlip s q ▸ h.signFlip s, fun h ↦ h.signFlip s⟩

/-- Sign flips preserve the property that all four coordinates of `q : ℍ[ℤ]` are even. -/
theorem signFlip_forall_even_of_forall_even (s : Fin 4 → Bool) {q : ℍ[ℤ]}
    (hq : ∀ i : Fin 4, Even (equivTuple ℤ q i)) :
    ∀ i : Fin 4, Even (equivTuple ℤ (signFlip s q) i) := fun i ↦ by
  rw [equivTuple_signFlip]
  cases s i
  · exact hq i
  · exact even_neg.mpr (hq i)

/-- Sign flips preserve the property that all four coordinates of `q : ℍ[ℤ]` are odd. -/
theorem signFlip_forall_odd_of_forall_odd (s : Fin 4 → Bool) {q : ℍ[ℤ]}
    (hq : ∀ i : Fin 4, Odd (equivTuple ℤ q i)) :
    ∀ i : Fin 4, Odd (equivTuple ℤ (signFlip s q) i) := fun i ↦ by
  rw [equivTuple_signFlip]
  cases s i
  · exact hq i
  · exact odd_neg.mpr (hq i)

/-- Positive non-vacuity witness: a nonzero Lipschitz quaternion with homogeneous coordinate
parity. -/
theorem exists_hasHomogeneousParity : ∃ q : ℍ[ℤ], q ≠ 0 ∧ q.HasHomogeneousParity :=
  ⟨⟨1, 1, 1, 1⟩, by decide, (hasHomogeneousParity_iff_re_modEq _).mpr ⟨rfl, rfl, rfl⟩⟩

/-- Negative non-tautology witness: a Lipschitz quaternion without homogeneous coordinate parity. -/
theorem exists_not_hasHomogeneousParity : ∃ q : ℍ[ℤ], ¬ q.HasHomogeneousParity := by
  refine ⟨1, fun h ↦ ?_⟩
  have h01 : (1 : ℤ) % 2 = (0 : ℤ) % 2 := ((hasHomogeneousParity_iff_re_modEq 1).mp h).1
  omega

/-- Modulo-`4` norm criterion: `4 ∣ q.normSq` if and only if `q` has homogeneous coordinate
parity. -/
theorem four_dvd_normSq_iff_hasHomogeneousParity (q : ℍ[ℤ]) :
    (4 : ℤ) ∣ q.normSq ↔ q.HasHomogeneousParity := by
  have h0 := Int.sq_emod_four q.re
  have h1 := Int.sq_emod_four q.imI
  have h2 := Int.sq_emod_four q.imJ
  have h3 := Int.sq_emod_four q.imK
  rw [hasHomogeneousParity_iff_re_modEq, Int.ModEq, Int.ModEq, Int.ModEq, normSq_def']
  omega

/-- Modulo-`4` congruence form of the homogeneous-parity norm criterion:
`q.normSq ≡ 0 [ZMOD 4]` if and only if `q.HasHomogeneousParity`. -/
theorem normSq_modEq_zero_four_iff_hasHomogeneousParity (q : ℍ[ℤ]) :
    q.normSq ≡ 0 [ZMOD 4] ↔ q.HasHomogeneousParity := by
  rw [Int.modEq_zero_iff_dvd, four_dvd_normSq_iff_hasHomogeneousParity]

/-- Number of coordinates `i : Fin 4` of `q : ℍ[ℤ]` satisfying `q_i ≡ 2 [ZMOD 4]`. -/
def modFourTwoCount (q : ℍ[ℤ]) : ℕ :=
  (Finset.univ.filter fun i : Fin 4 ↦ equivTuple ℤ q i ≡ 2 [ZMOD 4]).card

/-- Defining formula for `Quaternion.modFourTwoCount`. -/
theorem modFourTwoCount_def (q : ℍ[ℤ]) :
    q.modFourTwoCount =
      (Finset.univ.filter fun i : Fin 4 ↦ equivTuple ℤ q i ≡ 2 [ZMOD 4]).card := rfl

/-- Expression of `Quaternion.modFourTwoCount` using Euclidean remainder `q_i % 4 = 2`. -/
theorem modFourTwoCount_eq_card_emod_eq_two (q : ℍ[ℤ]) :
    q.modFourTwoCount =
      (Finset.univ.filter fun i : Fin 4 ↦ equivTuple ℤ q i % 4 = 2).card := rfl

/-- The `modFourTwoCount` of `0 : ℍ[ℤ]` is `0`. -/
@[simp, grind =] theorem modFourTwoCount_zero : (0 : ℍ[ℤ]).modFourTwoCount = 0 := by decide

/-- For every `q : ℍ[ℤ]`, `q.modFourTwoCount ≤ 4`. -/
theorem modFourTwoCount_le_four (q : ℍ[ℤ]) : q.modFourTwoCount ≤ 4 :=
  (Finset.card_filter_le Finset.univ _).trans (by simp)

/-- When all four coordinates of `q : ℍ[ℤ]` are odd, `q.normSq ≡ 4 [ZMOD 8]`. -/
theorem normSq_modEq_four_eight_of_forall_odd {q : ℍ[ℤ]}
    (hq : ∀ i : Fin 4, Odd (equivTuple ℤ q i)) :
    q.normSq ≡ 4 [ZMOD 8] := by
  have h0 : (8 : ℤ) ∣ q.re ^ 2 - 1 := Int.eight_dvd_sq_sub_one_of_odd (hq 0)
  have h1 : (8 : ℤ) ∣ q.imI ^ 2 - 1 := Int.eight_dvd_sq_sub_one_of_odd (hq 1)
  have h2 : (8 : ℤ) ∣ q.imJ ^ 2 - 1 := Int.eight_dvd_sq_sub_one_of_odd (hq 2)
  have h3 : (8 : ℤ) ∣ q.imK ^ 2 - 1 := Int.eight_dvd_sq_sub_one_of_odd (hq 3)
  rw [Int.ModEq, normSq_def']; omega

/-- When all four coordinates of `q : ℍ[ℤ]` are even,
`q.normSq ≡ 4 * q.modFourTwoCount [ZMOD 8]`. -/
theorem normSq_modEq_four_mul_modFourTwoCount_eight_of_forall_even {q : ℍ[ℤ]}
    (hq : ∀ i : Fin 4, Even (equivTuple ℤ q i)) :
    q.normSq ≡ 4 * (q.modFourTwoCount : ℤ) [ZMOD 8] := by
  have h0 : q.re ^ 2 % 8 = if q.re % 4 = 2 then 4 else 0 := even_sq_emod_eight (hq 0)
  have h1 : q.imI ^ 2 % 8 = if q.imI % 4 = 2 then 4 else 0 := even_sq_emod_eight (hq 1)
  have h2 : q.imJ ^ 2 % 8 = if q.imJ % 4 = 2 then 4 else 0 := even_sq_emod_eight (hq 2)
  have h3 : q.imK ^ 2 % 8 = if q.imK % 4 = 2 then 4 else 0 := even_sq_emod_eight (hq 3)
  have hcard : (q.modFourTwoCount : ℤ) =
      (if q.re % 4 = 2 then 1 else 0) + (if q.imI % 4 = 2 then 1 else 0) +
        (if q.imJ % 4 = 2 then 1 else 0) + (if q.imK % 4 = 2 then 1 else 0) := by
    rw [modFourTwoCount_eq_card_emod_eq_two, Finset.card_filter, Nat.cast_sum, Fin.sum_univ_four]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; rfl
  rw [Int.ModEq, normSq_def', hcard]; omega

/-- When all four coordinates of `q : ℍ[ℤ]` are even, `q.normSq ≡ 0 [ZMOD 8]` if and only if
`q.modFourTwoCount ∈ {0, 2, 4}`. -/
theorem normSq_modEq_zero_eight_iff_modFourTwoCount_mem {q : ℍ[ℤ]}
    (hq : ∀ i : Fin 4, Even (equivTuple ℤ q i)) :
    q.normSq ≡ 0 [ZMOD 8] ↔ q.modFourTwoCount ∈ ({0, 2, 4} : Finset ℕ) := by
  have hmod : q.normSq % 8 = (4 * (q.modFourTwoCount : ℤ)) % 8 :=
    normSq_modEq_four_mul_modFourTwoCount_eight_of_forall_even hq
  have hle : q.modFourTwoCount ≤ 4 := modFourTwoCount_le_four q
  rw [Int.ModEq, hmod]
  simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- When all four coordinates of `q : ℍ[ℤ]` are even, `q.normSq ≡ 4 [ZMOD 8]` if and only if
`q.modFourTwoCount ∈ {1, 3}`. -/
theorem normSq_modEq_four_eight_iff_modFourTwoCount_mem {q : ℍ[ℤ]}
    (hq : ∀ i : Fin 4, Even (equivTuple ℤ q i)) :
    q.normSq ≡ 4 [ZMOD 8] ↔ q.modFourTwoCount ∈ ({1, 3} : Finset ℕ) := by
  have hmod : q.normSq % 8 = (4 * (q.modFourTwoCount : ℤ)) % 8 :=
    normSq_modEq_four_mul_modFourTwoCount_eight_of_forall_even hq
  have hle : q.modFourTwoCount ≤ 4 := modFourTwoCount_le_four q
  rw [Int.ModEq, hmod]
  simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- Modulo-`8` norm divisibility criterion: `8 ∣ q.normSq` if and only if all four coordinates of
`q` are even and `q.modFourTwoCount ∈ {0, 2, 4}`. -/
theorem eight_dvd_normSq_iff_forall_even_and_modFourTwoCount_mem (q : ℍ[ℤ]) :
    (8 : ℤ) ∣ q.normSq ↔
      (∀ i : Fin 4, Even (equivTuple ℤ q i)) ∧ q.modFourTwoCount ∈ ({0, 2, 4} : Finset ℕ) := by
  constructor
  · intro h8
    have h4 : (4 : ℤ) ∣ q.normSq := dvd_trans (by decide : (4 : ℤ) ∣ 8) h8
    rcases (hasHomogeneousParity_iff_forall_even_or_forall_odd q).mp
        ((four_dvd_normSq_iff_hasHomogeneousParity q).mp h4) with heven | hodd
    · exact ⟨heven,
        (normSq_modEq_zero_eight_iff_modFourTwoCount_mem heven).mp (Int.modEq_zero_iff_dvd.mpr h8)⟩
    · exfalso
      have hmod4 : q.normSq % 8 = 4 % 8 := normSq_modEq_four_eight_of_forall_odd hodd
      omega
  · rintro ⟨heven, hk⟩
    exact Int.modEq_zero_iff_dvd.mp
      ((normSq_modEq_zero_eight_iff_modFourTwoCount_mem heven).mpr hk)

/-! ### Count of `-1 mod 4` coordinates under single-coordinate sign flips -/

/-- Number of coordinates `i : Fin 4` of `q : ℍ[ℤ]` satisfying `q_i ≡ -1 [ZMOD 4]`. -/
def modFourNegOneCount (q : ℍ[ℤ]) : ℕ :=
  (Finset.univ.filter fun i : Fin 4 ↦ equivTuple ℤ q i ≡ -1 [ZMOD 4]).card

/-- Defining formula for `Quaternion.modFourNegOneCount`. -/
theorem modFourNegOneCount_def (q : ℍ[ℤ]) :
    q.modFourNegOneCount =
      (Finset.univ.filter fun i : Fin 4 ↦ equivTuple ℤ q i ≡ -1 [ZMOD 4]).card := rfl

/-- Expression of `Quaternion.modFourNegOneCount` using Euclidean remainder `q_i % 4 = 3`. -/
theorem modFourNegOneCount_eq_card_emod_eq_three (q : ℍ[ℤ]) :
    q.modFourNegOneCount =
      (Finset.univ.filter fun i : Fin 4 ↦ equivTuple ℤ q i % 4 = 3).card := rfl

/-- The `modFourNegOneCount` of `0 : ℍ[ℤ]` is `0`. -/
@[simp, grind =] theorem modFourNegOneCount_zero : (0 : ℍ[ℤ]).modFourNegOneCount = 0 := by decide

/-- Expression of `Quaternion.modFourNegOneCount` as an indicator sum over `Fin 4`. -/
theorem modFourNegOneCount_eq_sum (q : ℍ[ℤ]) :
    q.modFourNegOneCount = ∑ i : Fin 4, if equivTuple ℤ q i % 4 = 3 then 1 else 0 := by
  rw [modFourNegOneCount_eq_card_emod_eq_three, Finset.card_filter]

/-- For every `q : ℍ[ℤ]`, `q.modFourNegOneCount ≤ 4`. -/
theorem modFourNegOneCount_le_four (q : ℍ[ℤ]) : q.modFourNegOneCount ≤ 4 :=
  (Finset.card_filter_le Finset.univ _).trans (by simp)

private lemma modFourNegOneCount_split_at (i : Fin 4) (q : ℍ[ℤ]) :
    q.modFourNegOneCount =
      (if equivTuple ℤ q i % 4 = 3 then 1 else 0) +
        ∑ j ∈ Finset.univ.erase i, if equivTuple ℤ q j % 4 = 3 then 1 else 0 := by
  rw [modFourNegOneCount_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]

private lemma sum_erase_modFourNegOne_signFlip_update (i : Fin 4) (q : ℍ[ℤ]) :
    (∑ j ∈ Finset.univ.erase i,
      if equivTuple ℤ (signFlip (Function.update (fun _ ↦ false) i true) q) j % 4 = 3 then 1
      else 0) =
    ∑ j ∈ Finset.univ.erase i, if equivTuple ℤ q j % 4 = 3 then 1 else 0 := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [equivTuple_signFlip_update_of_ne (Finset.ne_of_mem_erase hj)]

/-- If `q_i ≡ -1 [ZMOD 4]`, flipping coordinate `i` decreases `modFourNegOneCount` by `1`. -/
theorem modFourNegOneCount_signFlip_update_add_one_of_modEq_neg_one {i : Fin 4} {q : ℍ[ℤ]}
    (hi : equivTuple ℤ q i ≡ -1 [ZMOD 4]) :
    (signFlip (Function.update (fun _ ↦ false) i true) q).modFourNegOneCount + 1 =
      q.modFourNegOneCount := by
  have h1 := modFourNegOneCount_split_at i (signFlip (Function.update (fun _ ↦ false) i true) q)
  have h2 := modFourNegOneCount_split_at i q
  rw [sum_erase_modFourNegOne_signFlip_update, equivTuple_signFlip_update_self] at h1
  rw [Int.ModEq] at hi
  split_ifs at h1 h2 <;> omega

/-- If `q_i ≡ 1 [ZMOD 4]`, flipping coordinate `i` increases `modFourNegOneCount` by `1`. -/
theorem modFourNegOneCount_signFlip_update_of_modEq_one {i : Fin 4} {q : ℍ[ℤ]}
    (hi : equivTuple ℤ q i ≡ 1 [ZMOD 4]) :
    (signFlip (Function.update (fun _ ↦ false) i true) q).modFourNegOneCount =
      q.modFourNegOneCount + 1 := by
  have h1 := modFourNegOneCount_split_at i (signFlip (Function.update (fun _ ↦ false) i true) q)
  have h2 := modFourNegOneCount_split_at i q
  rw [sum_erase_modFourNegOne_signFlip_update, equivTuple_signFlip_update_self] at h1
  rw [Int.ModEq] at hi
  split_ifs at h1 h2 <;> omega

/-- At any odd coordinate `q_i`, flipping coordinate `i` shifts `modFourNegOneCount` by `-1` when
`q_i ≡ -1 [ZMOD 4]` and by `+1` when `q_i ≡ 1 [ZMOD 4]`. -/
theorem modFourNegOneCount_signFlip_update_of_odd {i : Fin 4} {q : ℍ[ℤ]}
    (hi : Odd (equivTuple ℤ q i)) :
    (signFlip (Function.update (fun _ ↦ false) i true) q).modFourNegOneCount =
      if equivTuple ℤ q i ≡ -1 [ZMOD 4] then q.modFourNegOneCount - 1
      else q.modFourNegOneCount + 1 := by
  split_ifs with hmod
  · have hdec := modFourNegOneCount_signFlip_update_add_one_of_modEq_neg_one hmod
    omega
  · refine modFourNegOneCount_signFlip_update_of_modEq_one ?_
    rcases hi with ⟨m, hm⟩
    rw [Int.ModEq] at hmod ⊢; omega

/-- Flipping any odd coordinate `q_i` reverses the parity of `modFourNegOneCount`. -/
theorem even_modFourNegOneCount_signFlip_update_iff_odd_of_odd {i : Fin 4} {q : ℍ[ℤ]}
    (hi : Odd (equivTuple ℤ q i)) :
    Even (signFlip (Function.update (fun _ ↦ false) i true) q).modFourNegOneCount ↔
      Odd q.modFourNegOneCount := by
  have hstep := modFourNegOneCount_signFlip_update_of_odd hi
  rw [Nat.even_iff, Nat.odd_iff]
  split_ifs at hstep with hmod
  · have hdec := modFourNegOneCount_signFlip_update_add_one_of_modEq_neg_one hmod
    omega
  · omega

/-- Flipping an odd coordinate `q_i` exchanges `modFourNegOneCount ∈ {0, 2, 4}` with
`modFourNegOneCount ∈ {1, 3}`. -/
theorem modFourNegOneCount_signFlip_update_mem_iff_of_odd {i : Fin 4} {q : ℍ[ℤ]}
    (hi : Odd (equivTuple ℤ q i)) :
    (signFlip (Function.update (fun _ ↦ false) i true) q).modFourNegOneCount ∈ ({1, 3} : Set ℕ) ↔
      q.modFourNegOneCount ∈ ({0, 2, 4} : Set ℕ) := by
  have hstep := modFourNegOneCount_signFlip_update_of_odd hi
  have hle := modFourNegOneCount_le_four q
  have hle' := modFourNegOneCount_le_four (signFlip (Function.update (fun _ ↦ false) i true) q)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  split_ifs at hstep with hmod
  · have hdec := modFourNegOneCount_signFlip_update_add_one_of_modEq_neg_one hmod
    omega
  · omega

end Quaternion
