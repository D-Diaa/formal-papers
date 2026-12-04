module

public import TauCeti.Algebra.DualNumber.Grading
public import TauCeti.Algebra.DualNumber.Map
public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.Algebra.Module.GradedModule.Trivial
public import TauCeti.LinearAlgebra.Graded.Shift

import TauCeti.Algebra.DualNumber.Basic

/-!
# Internal Gradings, Homogeneous Maps, Koszul Twists, and the Degree-One Grading on Dual Numbers

This module bridges `TauCeti.Algebra.DualNumber.Grading` (where scalars sit in degree `0` and the
infinitesimal generator `ε` sits in degree `2`) with the bundled internal-grading, homogeneous-map,
shift, and Koszul-twist infrastructure of `TauCeti.LinearAlgebra.Graded` and
`TauCeti.Algebra.Module.GradedModule.Internal`, and complements it with the standard degree-one
grading `DualNumber.unitGrade` in which `deg 1 = 0` and `deg ε = 1`.

Comparing the Koszul twists of the two integer gradings highlights their parity difference: in the
even degree-two grading `TauCeti.dualNumberIntegerInternalGrading`, every nonzero piece sits in even
degree so `koszulTwist` is the identity for all `q : ℤ`, whereas in the degree-one grading
`DualNumber.unitIntegerInternalGrading`, `koszulTwist` scales `ε` by `(-1) ^ q` and acts at `q = 1`
as the dual-conjugation involution `a + b ε ↦ a - b ε`.

## Main declarations

* `TauCeti.dualNumberInternalGrading`, `TauCeti.dualNumberIntegerInternalGrading`: bundled `ℕ`- and
  `ℤ`-indexed `TauCeti.InternalGrading` structures for the degree-two grading on `DualNumber R`.
* `TauCeti.isHomogeneous_mulLeft_eps_dualNumberGrade`,
  `TauCeti.isHomogeneous_mulLeft_eps_dualNumberIntegerGrade`,
  `TauCeti.isHomogeneous_fstHom_dualNumberIntegerGrade`,
  `TauCeti.isHomogeneous_sndHom_dualNumberIntegerGrade`,
  `TauCeti.isHomogeneous_inl_comp_fst_dualNumberGrade`,
  `TauCeti.isHomogeneous_inr_comp_snd_dualNumberGrade`,
  `TauCeti.isHomogeneous_dualNumberMap_dualNumberGrade`,
  `TauCeti.isHomogeneous_dualNumberMap_dualNumberIntegerGrade`: degrees and homogeneity of canonical
  multiplication, projection, inclusion, and functorial maps in the degree-two grading.
* `TauCeti.koszulTwist_dualNumberIntegerInternalGrading`: in the degree-two integer grading over a
  commutative ring, `InternalGrading.koszulTwist` is `LinearMap.id` for every parameter `q : ℤ`.
* `DualNumber.unitGrade`, `DualNumber.unitIntegerGrade`: the degree-one `ℕ`- and `ℤ`-gradings on
  `R[ε]` placing scalars in degree `0` and `R · ε` in degree `1`.
* `DualNumber.unitGradedMonoid`, `DualNumber.isInternal_unitGrade`, `DualNumber.unitGradedAlgebra`,
  `DualNumber.unitIntegerGradedAlgebra`, `DualNumber.unitInternalGrading`,
  `DualNumber.unitIntegerInternalGrading`: graded monoid, internal direct sum, `GradedAlgebra`, and
  `InternalGrading` structures for the degree-one grading.
* `DualNumber.koszulTwist_unitIntegerInternalGrading_eps`,
  `DualNumber.fst_koszulTwist_unitIntegerInternalGrading`,
  `DualNumber.snd_koszulTwist_unitIntegerInternalGrading`,
  `DualNumber.koszulTwist_one_unitIntegerInternalGrading_apply`: action of `koszulTwist` in the
  degree-one grading and realization of `q = 1` as dual conjugation.
* `DualNumber.exists_mem_and_not_mem_unitGrade_int`,
  `DualNumber.koszulTwist_one_unitIntegerInternalGrading_int_ne_id`,
  `DualNumber.koszulTwist_even_vs_unit_int`: concrete witnesses over `ℤ[ε]`.
-/

public section

universe u v

namespace TauCeti

section DegreeTwoSemiring

variable (R : Type u) [CommSemiring R]

/-- The integer-extended degree-two grading on `DualNumber R` forms an internal direct sum. -/
theorem isInternal_dualNumberIntegerGrade :
    DirectSum.IsInternal (dualNumberIntegerGrade R) := by
  let _ := dualNumberIntegerGradedAlgebra R
  exact DirectSum.Decomposition.isInternal (dualNumberIntegerGrade R)

/-- Bundled `ℕ`-indexed internal grading on `DualNumber R` placing scalars in degree `0` and `ε` in
degree `2`. -/
noncomputable def dualNumberInternalGrading : InternalGrading R (DualNumber R) ℕ :=
  ⟨dualNumberGrade R, isInternal_dualNumberGrade R⟩

/-- Structural definition of `TauCeti.dualNumberInternalGrading`. -/
theorem dualNumberInternalGrading_def :
    dualNumberInternalGrading R = ⟨dualNumberGrade R, isInternal_dualNumberGrade R⟩ :=
  by rfl

/-- Homogeneous pieces of `TauCeti.dualNumberInternalGrading`. -/
@[simp, grind =]
theorem dualNumberInternalGrading_piece :
    (dualNumberInternalGrading R).piece = dualNumberGrade R :=
  by rfl

/-- Bundled `ℤ`-indexed internal grading on `DualNumber R` placing scalars in degree `0` and `ε` in
degree `2`. -/
noncomputable def dualNumberIntegerInternalGrading : InternalGrading R (DualNumber R) ℤ :=
  ⟨dualNumberIntegerGrade R, isInternal_dualNumberIntegerGrade R⟩

/-- Structural definition of `TauCeti.dualNumberIntegerInternalGrading`. -/
theorem dualNumberIntegerInternalGrading_def :
    dualNumberIntegerInternalGrading R =
      ⟨dualNumberIntegerGrade R, isInternal_dualNumberIntegerGrade R⟩ :=
  by rfl

/-- Homogeneous pieces of `TauCeti.dualNumberIntegerInternalGrading`. -/
@[simp, grind =]
theorem dualNumberIntegerInternalGrading_piece :
    (dualNumberIntegerInternalGrading R).piece = dualNumberIntegerGrade R :=
  by rfl

variable {R}

/-- Membership in integer degree `0` of `dualNumberIntegerGrade` is vanishing of `snd`. -/
@[simp, grind =]
theorem mem_dualNumberIntegerGrade_zero {x : DualNumber R} :
    x ∈ dualNumberIntegerGrade R 0 ↔ x.snd = 0 := by
  rw [← Nat.cast_zero, dualNumberIntegerGrade_ofNat, mem_dualNumberGrade_zero]

/-- Membership in integer degree `2` of `dualNumberIntegerGrade` is vanishing of `fst`. -/
@[simp, grind =]
theorem mem_dualNumberIntegerGrade_two {x : DualNumber R} :
    x ∈ dualNumberIntegerGrade R 2 ↔ x.fst = 0 := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, dualNumberIntegerGrade_ofNat,
    mem_dualNumberGrade_two]

variable (R)

/-- Every integer piece of `dualNumberIntegerGrade` away from degrees `0` and `2` vanishes. -/
theorem dualNumberIntegerGrade_eq_bot {d : ℤ} (h0 : d ≠ 0) (h2 : d ≠ 2) :
    dualNumberIntegerGrade R d = ⊥ := by
  rcases lt_or_ge d 0 with hd | hd
  · exact dualNumberIntegerGrade_eq_bot_of_neg R hd
  · lift d to ℕ using hd
    rw [dualNumberIntegerGrade_ofNat]
    exact dualNumberGrade_eq_bot R (by omega) (by omega)

/-- Multiplication adds signed degrees in `dualNumberIntegerGrade`. -/
theorem mul_mem_dualNumberIntegerGrade {m n : ℤ} {x y : DualNumber R}
    (hx : x ∈ dualNumberIntegerGrade R m) (hy : y ∈ dualNumberIntegerGrade R n) :
    x * y ∈ dualNumberIntegerGrade R (m + n) := by
  let _ := dualNumberIntegerGradedAlgebra R
  exact SetLike.GradedMul.mul_mem hx hy

/-- Left multiplication by `ε` is homogeneous of degree `2` in `dualNumberGrade`. -/
theorem isHomogeneous_mulLeft_eps_dualNumberGrade :
    LinearMap.IsHomogeneous (_root_.LinearMap.mulLeft R (DualNumber.eps : DualNumber R))
      (dualNumberGrade R) (dualNumberGrade R) 2 := by
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  rw [_root_.LinearMap.mulLeft_apply, add_comm]
  exact mul_mem_dualNumberGrade R (eps_mem_dualNumberGrade_two R) hx

/-- Left multiplication by `ε` is homogeneous of integer degree `2` in `dualNumberIntegerGrade`. -/
theorem isHomogeneous_mulLeft_eps_dualNumberIntegerGrade :
    LinearMap.IsHomogeneous (_root_.LinearMap.mulLeft R (DualNumber.eps : DualNumber R))
      (dualNumberIntegerGrade R) (dualNumberIntegerGrade R) 2 := by
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  rw [_root_.LinearMap.mulLeft_apply, add_comm]
  exact mul_mem_dualNumberIntegerGrade R (eps_mem_dualNumberIntegerGrade_two R) hx

/-- The scalar projection `fstHom` is homogeneous of degree `0` into `trivialGrading R R`. -/
theorem isHomogeneous_fstHom_dualNumberIntegerGrade :
    LinearMap.IsHomogeneous (TrivSqZeroExt.fstHom R R R).toLinearMap
      (dualNumberIntegerGrade R) (trivialGrading R R) 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  rw [add_zero, mem_trivialGrading_iff]
  rcases eq_or_ne p 0 with rfl | hp0
  · exact Or.inl rfl
  · rcases eq_or_ne p 2 with rfl | hp2
    · exact Or.inr (mem_dualNumberIntegerGrade_two.mp hx)
    · rw [dualNumberIntegerGrade_eq_bot R hp0 hp2, Submodule.mem_bot] at hx
      simp [hx]

/-- The infinitesimal projection `sndHom` is homogeneous of degree `-2` into
`trivialGrading R R`. -/
theorem isHomogeneous_sndHom_dualNumberIntegerGrade :
    LinearMap.IsHomogeneous (TrivSqZeroExt.sndHom R R)
      (dualNumberIntegerGrade R) (trivialGrading R R) (-2) := by
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  rw [mem_trivialGrading_iff]
  rcases eq_or_ne p 2 with rfl | hp2
  · exact Or.inl (by omega)
  · rcases eq_or_ne p 0 with rfl | hp0
    · exact Or.inr (mem_dualNumberIntegerGrade_zero.mp hx)
    · rw [dualNumberIntegerGrade_eq_bot R hp0 hp2, Submodule.mem_bot] at hx
      simp [hx]

/-- Equivalently, `sndHom` is homogeneous of degree `0` into the `(-2)`-shifted trivial grading on
`R`. -/
theorem isHomogeneous_sndHom_shift_dualNumberIntegerGrade :
    LinearMap.IsHomogeneous (TrivSqZeroExt.sndHom R R)
      (dualNumberIntegerGrade R) (Graded.shift (trivialGrading R R) (-2)) 0 := by
  rw [LinearMap.isHomogeneous_shift_target_iff, zero_add]
  exact isHomogeneous_sndHom_dualNumberIntegerGrade R

/-- Scalar inclusion `inlAlgHom` is homogeneous of degree `0` from `trivialGrading R R` into
`dualNumberIntegerGrade R`. -/
theorem isHomogeneous_inlAlgHom_dualNumberIntegerGrade :
    LinearMap.IsHomogeneous (TrivSqZeroExt.inlAlgHom R R R).toLinearMap
      (trivialGrading R R) (dualNumberIntegerGrade R) 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro p r hr
  rcases (mem_trivialGrading_iff R R).mp hr with rfl | rfl <;> simp

/-- Infinitesimal inclusion `inrHom` is homogeneous of degree `2` from `trivialGrading R R` into
`dualNumberIntegerGrade R`. -/
theorem isHomogeneous_inrHom_dualNumberIntegerGrade :
    LinearMap.IsHomogeneous (TrivSqZeroExt.inrHom R R)
      (trivialGrading R R) (dualNumberIntegerGrade R) 2 := by
  rw [LinearMap.isHomogeneous_def]
  intro p r hr
  rcases (mem_trivialGrading_iff R R).mp hr with rfl | rfl <;> simp

/-- Scalar component projection `inl ∘ fst` is homogeneous of degree `0` in `dualNumberGrade`. -/
theorem isHomogeneous_inl_comp_fst_dualNumberGrade :
    LinearMap.IsHomogeneous
      ((TrivSqZeroExt.inlAlgHom R R R).toLinearMap.comp
        (TrivSqZeroExt.fstHom R R R).toLinearMap)
      (dualNumberGrade R) (dualNumberGrade R) 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  rw [add_zero]
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · rcases eq_or_ne p 2 with rfl | hp2
    · have hfst : x.fst = 0 := (mem_dualNumberGrade_two R).mp hx
      simp [hfst]
    · rw [dualNumberGrade_eq_bot R hp0 hp2, Submodule.mem_bot] at hx
      simp [hx]

/-- Infinitesimal component projection `inr ∘ snd` is homogeneous of degree `0` in
`dualNumberGrade`. -/
theorem isHomogeneous_inr_comp_snd_dualNumberGrade :
    LinearMap.IsHomogeneous
      ((TrivSqZeroExt.inrHom R R).comp (TrivSqZeroExt.sndHom R R))
      (dualNumberGrade R) (dualNumberGrade R) 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  rw [add_zero]
  rcases eq_or_ne p 0 with rfl | hp0
  · have hsnd : x.snd = 0 := (mem_dualNumberGrade_zero R).mp hx
    simp [hsnd]
  · rcases eq_or_ne p 2 with rfl | hp2
    · simp
    · rw [dualNumberGrade_eq_bot R hp0 hp2, Submodule.mem_bot] at hx
      simp [hx]

/-- Scalar component projection `inl ∘ fst` is homogeneous of degree `0` in
`dualNumberIntegerGrade`. -/
theorem isHomogeneous_inl_comp_fst_dualNumberIntegerGrade :
    LinearMap.IsHomogeneous
      ((TrivSqZeroExt.inlAlgHom R R R).toLinearMap.comp
        (TrivSqZeroExt.fstHom R R R).toLinearMap)
      (dualNumberIntegerGrade R) (dualNumberIntegerGrade R) 0 := by
  simpa using (isHomogeneous_inlAlgHom_dualNumberIntegerGrade R).comp
    (isHomogeneous_fstHom_dualNumberIntegerGrade R)

/-- Infinitesimal component projection `inr ∘ snd` is homogeneous of degree `0` in
`dualNumberIntegerGrade`. -/
theorem isHomogeneous_inr_comp_snd_dualNumberIntegerGrade :
    LinearMap.IsHomogeneous
      ((TrivSqZeroExt.inrHom R R).comp (TrivSqZeroExt.sndHom R R))
      (dualNumberIntegerGrade R) (dualNumberIntegerGrade R) 0 := by
  simpa using (isHomogeneous_inrHom_dualNumberIntegerGrade R).comp
    (isHomogeneous_sndHom_dualNumberIntegerGrade R)

end DegreeTwoSemiring

section DualNumberMap

variable {R : Type*} {A : Type u} {B : Type v} [CommSemiring R] [CommSemiring A] [CommSemiring B]
  [Algebra R A] [Algebra R B]

/-- For any `R`-algebra homomorphism `f : A →ₐ[R] B`, the induced map `f.dualNumberMap` preserves
homogeneous pieces of the degree-two `ℕ`-grading. -/
theorem isHomogeneous_dualNumberMap_dualNumberGrade (f : A →ₐ[R] B) :
    LinearMap.IsHomogeneous f.dualNumberMap.toLinearMap
      (dualNumberGrade A) (dualNumberGrade B) 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  rw [add_zero]
  rcases eq_or_ne p 0 with rfl | hp0
  · have hsnd : x.snd = 0 := (mem_dualNumberGrade_zero A).mp hx
    simp [hsnd]
  · rcases eq_or_ne p 2 with rfl | hp2
    · have hfst : x.fst = 0 := (mem_dualNumberGrade_two A).mp hx
      simp [hfst]
    · rw [dualNumberGrade_eq_bot A hp0 hp2, Submodule.mem_bot] at hx
      simp [hx]

/-- For any `R`-algebra homomorphism `f : A →ₐ[R] B`, the induced map `f.dualNumberMap` preserves
homogeneous pieces of the degree-two `ℤ`-grading. -/
theorem isHomogeneous_dualNumberMap_dualNumberIntegerGrade (f : A →ₐ[R] B) :
    LinearMap.IsHomogeneous f.dualNumberMap.toLinearMap
      (dualNumberIntegerGrade A) (dualNumberIntegerGrade B) 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  rw [add_zero]
  rcases eq_or_ne p 0 with rfl | hp0
  · have hsnd : x.snd = 0 := mem_dualNumberIntegerGrade_zero.mp hx
    simp [hsnd]
  · rcases eq_or_ne p 2 with rfl | hp2
    · have hfst : x.fst = 0 := mem_dualNumberIntegerGrade_two.mp hx
      simp [hfst]
    · rw [dualNumberIntegerGrade_eq_bot A hp0 hp2, Submodule.mem_bot] at hx
      simp [hx]

end DualNumberMap

section DegreeTwoKoszulTwist

variable (R : Type u) [CommRing R]

/-- In the degree-two integer grading on `DualNumber R`, every nonzero piece sits in even degree
(`0` and `2`), so the Koszul twist of every parameter `q : ℤ` is the identity map. -/
theorem koszulTwist_dualNumberIntegerInternalGrading (q : ℤ) :
    (dualNumberIntegerInternalGrading R).koszulTwist q = _root_.LinearMap.id := by
  apply dualNumber_linearMap_ext
  · have h1 : (1 : DualNumber R) ∈ (dualNumberIntegerInternalGrading R).piece 0 := by
      rw [dualNumberIntegerInternalGrading_piece]
      exact one_mem_dualNumberIntegerGrade_zero R
    simpa using (dualNumberIntegerInternalGrading R).koszulTwist_apply_of_mem_zero h1 q
  · have hε : (DualNumber.eps : DualNumber R) ∈ (dualNumberIntegerInternalGrading R).piece 2 := by
      rw [dualNumberIntegerInternalGrading_piece]
      exact eps_mem_dualNumberIntegerGrade_two R
    rw [(dualNumberIntegerInternalGrading R).koszulTwist_apply_of_mem hε q,
      mul_comm q 2, Int.negOnePow_two_mul]
    simp

/-- Pointwise evaluation of `koszulTwist` in the degree-two integer grading on `DualNumber R`. -/
@[simp]
theorem koszulTwist_dualNumberIntegerInternalGrading_apply (q : ℤ) (z : DualNumber R) :
    (dualNumberIntegerInternalGrading R).koszulTwist q z = z := by
  rw [koszulTwist_dualNumberIntegerInternalGrading, _root_.LinearMap.id_apply]

end DegreeTwoKoszulTwist

end TauCeti

namespace DualNumber

open TrivSqZeroExt

section UnitGradeSemiring

variable (R : Type u) [CommSemiring R]

/-- The degree-one `ℕ`-grading on the dual numbers `R[ε]`: scalars sit in degree `0`, multiples of
`ε` sit in degree `1`, and every higher degree vanishes. -/
def unitGrade (n : ℕ) : Submodule R R[ε] :=
  if n = 0 then LinearMap.ker (sndHom R R)
  else if n = 1 then LinearMap.ker (fstHom R R R).toLinearMap
  else ⊥

/-- Structural definition of `DualNumber.unitGrade`. -/
theorem unitGrade_def (n : ℕ) :
    unitGrade R n =
      if n = 0 then LinearMap.ker (sndHom R R)
      else if n = 1 then LinearMap.ker (fstHom R R R).toLinearMap
      else ⊥ :=
  by rfl

/-- Degree zero of `unitGrade` consists of dual numbers with vanishing infinitesimal part. -/
theorem unitGrade_zero :
    unitGrade R 0 = LinearMap.ker (sndHom R R) := by
  simp [unitGrade]

/-- Degree one of `unitGrade` consists of dual numbers with vanishing scalar part. -/
theorem unitGrade_one :
    unitGrade R 1 = LinearMap.ker (fstHom R R R).toLinearMap := by
  simp [unitGrade]

/-- Every piece of `unitGrade` outside degrees `0` and `1` vanishes. -/
theorem unitGrade_eq_bot {n : ℕ} (h0 : n ≠ 0) (h1 : n ≠ 1) :
    unitGrade R n = ⊥ := by
  simp [unitGrade, h0, h1]

/-- Membership in degree `0` of `unitGrade` is vanishing of `snd`. -/
@[simp, grind =]
theorem mem_unitGrade_zero {x : R[ε]} :
    x ∈ unitGrade R 0 ↔ x.snd = 0 := by
  simp [unitGrade_zero]

/-- Membership in degree `1` of `unitGrade` is vanishing of `fst`. -/
@[simp, grind =]
theorem mem_unitGrade_one {x : R[ε]} :
    x ∈ unitGrade R 1 ↔ x.fst = 0 := by
  simp [unitGrade_one]

/-- Scalar inclusion lands in degree `0` of `unitGrade`. -/
theorem inl_mem_unitGrade_zero (r : R) :
    inl r ∈ unitGrade R 0 := by
  simp

/-- Infinitesimal inclusion lands in degree `1` of `unitGrade`. -/
theorem inr_mem_unitGrade_one (r : R) :
    inr r ∈ unitGrade R 1 := by
  simp

/-- The infinitesimal generator `ε` has degree `1` in `unitGrade`. -/
theorem eps_mem_unitGrade_one :
    (ε : R[ε]) ∈ unitGrade R 1 := by
  simpa only [DualNumber.eps] using inr_mem_unitGrade_one R 1

/-- Multiplication adds degrees in `unitGrade`; in particular `(unitGrade R 1) ^ 2 = 0` lands in
`unitGrade R 2 = ⊥`. -/
theorem mul_mem_unitGrade {m n : ℕ} {x y : R[ε]}
    (hx : x ∈ unitGrade R m) (hy : y ∈ unitGrade R n) :
    x * y ∈ unitGrade R (m + n) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp only [mem_unitGrade_zero] at hx hy ⊢
      simp [hx, hy]
    · rcases eq_or_ne n 1 with rfl | hn1
      · simp only [mem_unitGrade_one] at hy ⊢
        simp [hy]
      · rw [unitGrade_eq_bot R hn0 hn1, Submodule.mem_bot] at hy
        simp [hy]
  · rcases eq_or_ne m 1 with rfl | hm1
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp only [mem_unitGrade_one] at hx ⊢
        simp [hx]
      · rcases eq_or_ne n 1 with rfl | hn1
        · have hxfst : x.fst = 0 := (mem_unitGrade_one R).mp hx
          have hyfst : y.fst = 0 := (mem_unitGrade_one R).mp hy
          have hxy : x * y = 0 := by ext <;> simp [hxfst, hyfst]
          rw [hxy]
          exact (unitGrade R (1 + 1)).zero_mem
        · rw [unitGrade_eq_bot R hn0 hn1, Submodule.mem_bot] at hy
          simp [hy]
    · rw [unitGrade_eq_bot R hm0 hm1, Submodule.mem_bot] at hx
      simp [hx]

/-- `unitGrade R` equips `R[ε]` with a `SetLike.GradedMonoid` structure. -/
theorem unitGradedMonoid : SetLike.GradedMonoid (unitGrade R) where
  one_mem := by simp
  mul_mem _ _ _ _ := mul_mem_unitGrade R

namespace UnitGrading

private def degreeZeroPart : R[ε] →ₗ[R] unitGrade R 0 :=
  ((inlAlgHom R R R).toLinearMap.comp (fstHom R R R).toLinearMap).codRestrict
    (unitGrade R 0) fun _ ↦ by simp

private def degreeOnePart : R[ε] →ₗ[R] unitGrade R 1 :=
  ((inrHom R R).comp (sndHom R R)).codRestrict (unitGrade R 1) fun _ ↦ by simp

@[simp]
private theorem coe_degreeZeroPart_apply (x : R[ε]) :
    (degreeZeroPart R x : R[ε]) = inl x.fst :=
  by rfl

@[simp]
private theorem coe_degreeOnePart_apply (x : R[ε]) :
    (degreeOnePart R x : R[ε]) = inr x.snd :=
  by rfl

private noncomputable def decompose :
    R[ε] →ₗ[R] DirectSum ℕ (fun n ↦ unitGrade R n) :=
  (DirectSum.lof R ℕ (fun n ↦ unitGrade R n) 0).comp (degreeZeroPart R) +
    (DirectSum.lof R ℕ (fun n ↦ unitGrade R n) 1).comp (degreeOnePart R)

private theorem coeAddMonoidHom_decompose (x : R[ε]) :
    DirectSum.coeAddMonoidHom (unitGrade R) (decompose R x) = x := by
  simpa [decompose, DirectSum.lof_eq_of] using inl_fst_add_inr_snd_eq x

private theorem decompose_coeAddMonoidHom (x : DirectSum ℕ (fun n ↦ unitGrade R n)) :
    decompose R (DirectSum.coeAddMonoidHom (unitGrade R) x) = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | of n x =>
    rcases eq_or_ne n 0 with rfl | hn0
    · have hx : (x : R[ε]).snd = 0 := (mem_unitGrade_zero R).mp x.property
      have hzero : degreeZeroPart R x = x := Subtype.ext (TrivSqZeroExt.ext rfl (by simp [hx]))
      have hone : degreeOnePart R x = 0 := Subtype.ext (by simp [hx])
      simp [decompose, hzero, hone, DirectSum.lof_eq_of]
    · rcases eq_or_ne n 1 with rfl | hn1
      · have hx : (x : R[ε]).fst = 0 := (mem_unitGrade_one R).mp x.property
        have hzero : degreeZeroPart R x = 0 := Subtype.ext (by simp [hx])
        have hone : degreeOnePart R x = x := Subtype.ext (TrivSqZeroExt.ext (by simp [hx]) rfl)
        simp [decompose, hzero, hone, DirectSum.lof_eq_of]
      · obtain rfl : x = 0 := Subtype.ext (by simpa [unitGrade_eq_bot R hn0 hn1] using x.property)
        simp

@[instance_reducible]
private noncomputable def decomposition : DirectSum.Decomposition (unitGrade R) where
  decompose' := decompose R
  left_inv := coeAddMonoidHom_decompose R
  right_inv := decompose_coeAddMonoidHom R

end UnitGrading

/-- The dual numbers decompose internally into degree `0` (scalars) and degree `1` (`R · ε`). -/
theorem isInternal_unitGrade : DirectSum.IsInternal (unitGrade R) :=
  let _ := UnitGrading.decomposition R
  DirectSum.Decomposition.isInternal (unitGrade R)

/-- The degree-one `ℕ`-grading makes `R[ε]` an internally graded `R`-algebra. -/
@[instance_reducible]
noncomputable def unitGradedAlgebra : GradedAlgebra (unitGrade R) :=
  { UnitGrading.decomposition R, unitGradedMonoid R with }

/-- Bundled `ℕ`-indexed `InternalGrading` on `R[ε]` for the degree-one grading. -/
noncomputable def unitInternalGrading : TauCeti.InternalGrading R R[ε] ℕ :=
  ⟨unitGrade R, isInternal_unitGrade R⟩

/-- Structural definition of `DualNumber.unitInternalGrading`. -/
theorem unitInternalGrading_def :
    unitInternalGrading R = ⟨unitGrade R, isInternal_unitGrade R⟩ :=
  by rfl

/-- Homogeneous pieces of `DualNumber.unitInternalGrading`. -/
@[simp, grind =]
theorem unitInternalGrading_piece :
    (unitInternalGrading R).piece = unitGrade R :=
  by rfl

/-- Extension by zero of `DualNumber.unitGrade` from `ℕ` to `ℤ`. -/
def unitIntegerGrade (d : ℤ) : Submodule R R[ε] :=
  TauCeti.Graded.extendByZero (unitGrade R) d

/-- Structural definition of `DualNumber.unitIntegerGrade`. -/
theorem unitIntegerGrade_def (d : ℤ) :
    unitIntegerGrade R d = TauCeti.Graded.extendByZero (unitGrade R) d :=
  by rfl

/-- On natural degrees, `unitIntegerGrade` agrees with `unitGrade`. -/
@[simp, grind =]
theorem unitIntegerGrade_ofNat (n : ℕ) :
    unitIntegerGrade R n = unitGrade R n :=
  TauCeti.Graded.extendByZero_natCast (unitGrade R) n

/-- Negative-degree pieces of `unitIntegerGrade` vanish. -/
@[simp]
theorem unitIntegerGrade_eq_bot_of_neg {d : ℤ} (hd : d < 0) :
    unitIntegerGrade R d = ⊥ :=
  TauCeti.Graded.extendByZero_of_neg (unitGrade R) hd

/-- Membership in integer degree `0` of `unitIntegerGrade` is vanishing of `snd`. -/
@[simp, grind =]
theorem mem_unitIntegerGrade_zero {x : R[ε]} :
    x ∈ unitIntegerGrade R 0 ↔ x.snd = 0 := by
  rw [← Nat.cast_zero, unitIntegerGrade_ofNat, mem_unitGrade_zero]

/-- Membership in integer degree `1` of `unitIntegerGrade` is vanishing of `fst`. -/
@[simp, grind =]
theorem mem_unitIntegerGrade_one {x : R[ε]} :
    x ∈ unitIntegerGrade R 1 ↔ x.fst = 0 := by
  rw [← Nat.cast_one, unitIntegerGrade_ofNat, mem_unitGrade_one]

/-- Every integer piece of `unitIntegerGrade` outside degrees `0` and `1` vanishes. -/
theorem unitIntegerGrade_eq_bot {d : ℤ} (h0 : d ≠ 0) (h1 : d ≠ 1) :
    unitIntegerGrade R d = ⊥ := by
  rcases lt_or_ge d 0 with hd | hd
  · exact unitIntegerGrade_eq_bot_of_neg R hd
  · lift d to ℕ using hd
    rw [unitIntegerGrade_ofNat]
    exact unitGrade_eq_bot R (by omega) (by omega)

/-- `1` sits in integer degree `0` of `unitIntegerGrade`. -/
theorem one_mem_unitIntegerGrade_zero :
    (1 : R[ε]) ∈ unitIntegerGrade R 0 := by
  simp

/-- `ε` sits in integer degree `1` of `unitIntegerGrade`. -/
theorem eps_mem_unitIntegerGrade_one :
    (ε : R[ε]) ∈ unitIntegerGrade R 1 := by
  simp

/-- `unitIntegerGrade R` forms an internal direct sum of `R`-submodules of `R[ε]`. -/
theorem isInternal_unitIntegerGrade : DirectSum.IsInternal (unitIntegerGrade R) :=
  TauCeti.Graded.isInternal_extendByZero_iff.mpr (isInternal_unitGrade R)

/-- The degree-one `ℤ`-grading makes `R[ε]` an internally integer-graded `R`-algebra. -/
@[instance_reducible]
noncomputable def unitIntegerGradedAlgebra : GradedAlgebra (unitIntegerGrade R) :=
  let _ := unitGradedAlgebra R
  TauCeti.Graded.gradedAlgebraExtendByZero (unitGrade R)

/-- Bundled `ℤ`-indexed `InternalGrading` on `R[ε]` for the degree-one grading. -/
noncomputable def unitIntegerInternalGrading : TauCeti.InternalGrading R R[ε] ℤ :=
  ⟨unitIntegerGrade R, isInternal_unitIntegerGrade R⟩

/-- Structural definition of `DualNumber.unitIntegerInternalGrading`. -/
theorem unitIntegerInternalGrading_def :
    unitIntegerInternalGrading R = ⟨unitIntegerGrade R, isInternal_unitIntegerGrade R⟩ :=
  by rfl

/-- Homogeneous pieces of `DualNumber.unitIntegerInternalGrading`. -/
@[simp, grind =]
theorem unitIntegerInternalGrading_piece :
    (unitIntegerInternalGrading R).piece = unitIntegerGrade R :=
  by rfl

/-- Left multiplication by `ε` is homogeneous of degree `1` in `unitGrade`. -/
theorem isHomogeneous_mulLeft_eps_unitGrade :
    TauCeti.LinearMap.IsHomogeneous (LinearMap.mulLeft R (ε : R[ε]))
      (unitGrade R) (unitGrade R) 1 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro p x hx
  rw [LinearMap.mulLeft_apply, add_comm]
  exact mul_mem_unitGrade R (eps_mem_unitGrade_one R) hx

/-- Left multiplication by `ε` is homogeneous of integer degree `1` in `unitIntegerGrade`. -/
theorem isHomogeneous_mulLeft_eps_unitIntegerGrade :
    TauCeti.LinearMap.IsHomogeneous (LinearMap.mulLeft R (ε : R[ε]))
      (unitIntegerGrade R) (unitIntegerGrade R) 1 := by
  let _ := unitIntegerGradedAlgebra R
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro p x hx
  rw [LinearMap.mulLeft_apply, add_comm]
  exact SetLike.GradedMul.mul_mem (eps_mem_unitIntegerGrade_one R) hx

end UnitGradeSemiring

section UnitGradeMap

variable {R : Type*} {A : Type u} {B : Type v} [CommSemiring R] [CommSemiring A] [CommSemiring B]
  [Algebra R A] [Algebra R B]

/-- `AlgHom.dualNumberMap` preserves homogeneous pieces of the degree-one `ℕ`-grading. -/
theorem isHomogeneous_dualNumberMap_unitGrade (f : A →ₐ[R] B) :
    TauCeti.LinearMap.IsHomogeneous f.dualNumberMap.toLinearMap
      (unitGrade A) (unitGrade B) 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro p x hx
  rw [add_zero]
  rcases eq_or_ne p 0 with rfl | hp0
  · have hsnd : x.snd = 0 := (mem_unitGrade_zero A).mp hx
    simp [hsnd]
  · rcases eq_or_ne p 1 with rfl | hp1
    · have hfst : x.fst = 0 := (mem_unitGrade_one A).mp hx
      simp [hfst]
    · rw [unitGrade_eq_bot A hp0 hp1, Submodule.mem_bot] at hx
      simp [hx]

/-- `AlgHom.dualNumberMap` preserves homogeneous pieces of the degree-one `ℤ`-grading. -/
theorem isHomogeneous_dualNumberMap_unitIntegerGrade (f : A →ₐ[R] B) :
    TauCeti.LinearMap.IsHomogeneous f.dualNumberMap.toLinearMap
      (unitIntegerGrade A) (unitIntegerGrade B) 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro p x hx
  rw [add_zero]
  rcases eq_or_ne p 0 with rfl | hp0
  · have hsnd : x.snd = 0 := (mem_unitIntegerGrade_zero A).mp hx
    simp [hsnd]
  · rcases eq_or_ne p 1 with rfl | hp1
    · have hfst : x.fst = 0 := (mem_unitIntegerGrade_one A).mp hx
      simp [hfst]
    · rw [unitIntegerGrade_eq_bot A hp0 hp1, Submodule.mem_bot] at hx
      simp [hx]

end UnitGradeMap

section UnitGradeKoszulTwist

variable (R : Type u) [CommRing R]

/-- In the degree-one integer grading, `koszulTwist` of parameter `q` scales `ε` by `(-1) ^ q`. -/
@[simp]
theorem koszulTwist_unitIntegerInternalGrading_eps (q : ℤ) :
    (unitIntegerInternalGrading R).koszulTwist q (ε : R[ε]) =
      ((q.negOnePow : ℤ) : R) • (ε : R[ε]) := by
  have hε : (ε : R[ε]) ∈ (unitIntegerInternalGrading R).piece 1 := by
    rw [unitIntegerInternalGrading_piece]
    exact eps_mem_unitIntegerGrade_one R
  rw [(unitIntegerInternalGrading R).koszulTwist_apply_of_mem hε q, mul_one]

/-- In the degree-one integer grading, `koszulTwist` fixes the scalar coordinate for every `q`. -/
@[simp]
theorem fst_koszulTwist_unitIntegerInternalGrading (q : ℤ) (z : R[ε]) :
    ((unitIntegerInternalGrading R).koszulTwist q z).fst = z.fst := by
  have hz : z = inl z.fst + z.snd • (ε : R[ε]) := by
    rw [← inr_eq_smul_eps, inl_fst_add_inr_snd_eq]
  have hinl : inl z.fst ∈ (unitIntegerInternalGrading R).piece 0 := by simp
  conv_lhs => rw [hz]
  rw [map_add, map_smul,
    (unitIntegerInternalGrading R).koszulTwist_apply_of_mem_zero hinl q,
    koszulTwist_unitIntegerInternalGrading_eps]
  simp

/-- In the degree-one integer grading, `koszulTwist` of parameter `q` multiplies the infinitesimal
coordinate by `(-1) ^ q`. -/
@[simp]
theorem snd_koszulTwist_unitIntegerInternalGrading (q : ℤ) (z : R[ε]) :
    ((unitIntegerInternalGrading R).koszulTwist q z).snd =
      ((q.negOnePow : ℤ) : R) * z.snd := by
  have hz : z = inl z.fst + z.snd • (ε : R[ε]) := by
    rw [← inr_eq_smul_eps, inl_fst_add_inr_snd_eq]
  have hinl : inl z.fst ∈ (unitIntegerInternalGrading R).piece 0 := by simp
  conv_lhs => rw [hz]
  rw [map_add, map_smul,
    (unitIntegerInternalGrading R).koszulTwist_apply_of_mem_zero hinl q,
    koszulTwist_unitIntegerInternalGrading_eps]
  simp only [snd_add, snd_inl, snd_smul, snd_eps, smul_eq_mul, zero_add, mul_one]
  ring

/-- At `q = 1`, `koszulTwist` in the degree-one grading negates `ε`. -/
theorem koszulTwist_one_unitIntegerInternalGrading_eps :
    (unitIntegerInternalGrading R).koszulTwist 1 (ε : R[ε]) = -ε := by
  simp

/-- At `q = 1`, `koszulTwist` in the degree-one grading fixes the scalar coordinate. -/
theorem fst_koszulTwist_one_unitIntegerInternalGrading (z : R[ε]) :
    ((unitIntegerInternalGrading R).koszulTwist 1 z).fst = z.fst :=
  fst_koszulTwist_unitIntegerInternalGrading R 1 z

/-- At `q = 1`, `koszulTwist` in the degree-one grading negates the infinitesimal coordinate. -/
theorem snd_koszulTwist_one_unitIntegerInternalGrading (z : R[ε]) :
    ((unitIntegerInternalGrading R).koszulTwist 1 z).snd = -z.snd := by
  simp

/-- At `q = 1`, `koszulTwist` in the degree-one grading acts as dual conjugation
`a + b ε ↦ a - b ε`. -/
theorem koszulTwist_one_unitIntegerInternalGrading_apply (z : R[ε]) :
    (unitIntegerInternalGrading R).koszulTwist 1 z = inl z.fst - inr z.snd := by
  ext <;> simp

end UnitGradeKoszulTwist

section Witnesses

/-- Concrete witness on `ℤ[ε]`: `ε` sits in degree `1` and not in degree `0` of `unitGrade ℤ`,
whereas `1` sits in degree `0` and not in degree `1`. -/
theorem exists_mem_and_not_mem_unitGrade_int :
    (∃ x : ℤ[ε], x ∈ unitGrade ℤ 1 ∧ x ∉ unitGrade ℤ 0) ∧
      (∃ y : ℤ[ε], y ∈ unitGrade ℤ 0 ∧ y ∉ unitGrade ℤ 1) :=
  ⟨⟨ε, by simp, by simp⟩, ⟨1, by simp, by simp⟩⟩

/-- Concrete witness on `ℤ[ε]`: in the degree-one grading, `koszulTwist` at `q = 1` is not the
identity map. -/
theorem koszulTwist_one_unitIntegerInternalGrading_int_ne_id :
    (unitIntegerInternalGrading ℤ).koszulTwist 1 ≠ LinearMap.id := by
  intro h
  have hε := congrArg TrivSqZeroExt.snd (LinearMap.congr_fun h (ε : ℤ[ε]))
  simp at hε

/-- Parity contrast on `ℤ[ε]`: at `q = 1`, `koszulTwist` is the identity in the degree-two grading
yet nontrivial in the degree-one grading. -/
theorem koszulTwist_even_vs_unit_int :
    (TauCeti.dualNumberIntegerInternalGrading ℤ).koszulTwist 1 = LinearMap.id ∧
      (unitIntegerInternalGrading ℤ).koszulTwist 1 ≠ LinearMap.id :=
  ⟨TauCeti.koszulTwist_dualNumberIntegerInternalGrading ℤ 1,
    koszulTwist_one_unitIntegerInternalGrading_int_ne_id⟩

end Witnesses

end DualNumber
