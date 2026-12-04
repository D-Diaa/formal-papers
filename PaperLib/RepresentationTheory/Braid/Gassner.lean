module

public import PaperLib.GroupTheory.Braid.ArtinRepresentation
public import PaperLib.GroupTheory.FreeGroup.FoxCalculus
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.KnotTheory.Burau.Basic


/-!
# Fox–Magnus–Gassner Cocycles and the Colored Pure Braid Representation

This module constructs the multivariable colored Gassner crossed `1`-cocycle on `TauCeti.BraidGroup`
and its restriction to `TauCeti.BraidGroup.pureSubgroup` via transposed Fox–Magnus Jacobians of
`TauCeti.BraidGroup.artinRep`, establishing the diagonal Burau gauge equivalence, strand
stabilization, two-strand pure full-twist nontriviality, and the reduced Gassner hyperplane.

## Main declarations

- `TauCeti.BraidGroup.coloredSpecGroupHom`, `TauCeti.BraidGroup.coloredSpecRingHom`,
  `TauCeti.BraidGroup.coloredSpecGroupHom_artinRep`,
  `TauCeti.BraidGroup.coloredSpecRingHom_mapDomain_artinRep`: colored strand specialization and
  equivariance along `artinRep` and `permHom`.
- `TauCeti.BraidGroup.magnusMatrix`, `TauCeti.BraidGroup.gassnerCocycle`,
  `TauCeti.BraidGroup.gassnerCocycle_mul`, `TauCeti.BraidGroup.gassnerCocycleGL`,
  `TauCeti.BraidGroup.gassnerRep`, `TauCeti.BraidGroup.gassnerModuleRep`: Fox–Magnus matrix,
  Gassner crossed `1`-cocycle, `GL` lift, and pure-braid representations.
- `TauCeti.BraidGroup.gassnerGenMatrix`, `TauCeti.BraidGroup.gassnerGenInvMatrix`,
  `TauCeti.BraidGroup.gassnerCocycle_sigma`, `TauCeti.BraidGroup.det_gassnerGenMatrix`,
  `TauCeti.BraidGroup.gassnerCovector`, `TauCeti.BraidGroup.gassnerMonodromyVec`: elementary
  crossing matrices, determinant `-s (strand i)`, and dual equivariant vectors.
- `TauCeti.BraidGroup.uniformGassnerHom`, `TauCeti.BraidGroup.burauDiagGauge`,
  `TauCeti.BraidGroup.burauDiagGauge_inv_mul_uniformGassnerHom_mul`,
  `TauCeti.BraidGroup.submatrix_gassnerCocycle_castSuccHom`, `TauCeti.BraidGroup.pureSigmaSqTwo`,
  `TauCeti.BraidGroup.reducedGassnerSpace`, `TauCeti.BraidGroup.reducedGassnerSubrep`,
  `TauCeti.BraidGroup.reducedGassnerSpaceEquiv`: uniform Burau gauge, strand stabilization,
  two-strand pure full twist, and reduced Gassner module.
-/

public section

open Matrix

namespace TauCeti.BraidGroup

/-! ### 1. Colored Specialization and Artin Equivariance -/

section ColoredSpecialization

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Multiplicative colored specialization `FreeGroup (Fin n) →* Rˣ` sending `FreeGroup.of k` to
`t k`. -/
def coloredSpecGroupHom (t : Fin n → Rˣ) : FreeGroup (Fin n) →* Rˣ := FreeGroup.lift t

/-- Definitional unfolding of `coloredSpecGroupHom`. -/
lemma coloredSpecGroupHom_def (t : Fin n → Rˣ) : coloredSpecGroupHom t = FreeGroup.lift t := (rfl)

/-- Evaluating `coloredSpecGroupHom t` on a free generator `FreeGroup.of k` yields `t k`. -/
@[simp, grind =] theorem coloredSpecGroupHom_of (t : Fin n → Rˣ) (k : Fin n) :
    coloredSpecGroupHom t (FreeGroup.of k) = t k := by
  rw [coloredSpecGroupHom_def, FreeGroup.lift_apply_of]

/-- Evaluating `coloredSpecGroupHom t` on an inverse free generator `(FreeGroup.of k)⁻¹` yields
`(t k)⁻¹`. -/
@[grind =] theorem coloredSpecGroupHom_inv_of (t : Fin n → Rˣ) (k : Fin n) :
    coloredSpecGroupHom t (FreeGroup.of k)⁻¹ = (t k)⁻¹ := by rw [map_inv, coloredSpecGroupHom_of]

/-- Colored specialization ring homomorphism `MonoidAlgebra ℤ (FreeGroup (Fin n)) →+* R` induced
by `coloredSpecGroupHom t`. -/
noncomputable def coloredSpecRingHom (t : Fin n → Rˣ) :
    MonoidAlgebra ℤ (FreeGroup (Fin n)) →+* R :=
  MonoidAlgebra.liftNCRingHom (Int.castRingHom R)
    ((Units.coeHom R).comp (coloredSpecGroupHom t)) (fun _ _ ↦ Commute.all _ _)

/-- Definitional unfolding of `coloredSpecRingHom`. -/
lemma coloredSpecRingHom_def (t : Fin n → Rˣ) :
    coloredSpecRingHom t = MonoidAlgebra.liftNCRingHom (Int.castRingHom R)
      ((Units.coeHom R).comp (coloredSpecGroupHom t)) (fun _ _ ↦ Commute.all _ _) := (rfl)

/-- Evaluating `coloredSpecRingHom t` on a monomial `MonoidAlgebra.single w c`. -/
@[simp, grind =] theorem coloredSpecRingHom_single (t : Fin n → Rˣ) (w : FreeGroup (Fin n))
    (c : ℤ) :
    coloredSpecRingHom t (MonoidAlgebra.single w c) = (c : R) * (coloredSpecGroupHom t w : R) := by
  rw [coloredSpecRingHom_def, MonoidAlgebra.liftNCRingHom_single, Int.coe_castRingHom,
    MonoidHom.comp_apply, Units.coeHom_apply]

/-- Evaluating `coloredSpecRingHom t` on a group-ring basis element `MonoidAlgebra.of ℤ _ w`. -/
@[grind =] theorem coloredSpecRingHom_of (t : Fin n → Rˣ) (w : FreeGroup (Fin n)) :
    coloredSpecRingHom t (MonoidAlgebra.of ℤ (FreeGroup (Fin n)) w) =
      (coloredSpecGroupHom t w : R) := by
  rw [MonoidAlgebra.of_apply, coloredSpecRingHom_single, Int.cast_one, one_mul]

/-- Evaluating `coloredSpecRingHom t` on `FreeGroup.of k` returns `(t k : R)`. -/
@[grind =] theorem coloredSpecRingHom_of_gen (t : Fin n → Rˣ) (k : Fin n) :
    coloredSpecRingHom t (MonoidAlgebra.of ℤ (FreeGroup (Fin n)) (FreeGroup.of k)) = (t k : R) := by
  rw [coloredSpecRingHom_of, coloredSpecGroupHom_of]

/-- Evaluating `coloredSpecRingHom t` on `(FreeGroup.of k)⁻¹` returns `(((t k)⁻¹ : Rˣ) : R)`. -/
@[grind =] theorem coloredSpecRingHom_of_gen_inv (t : Fin n → Rˣ) (k : Fin n) :
    coloredSpecRingHom t (MonoidAlgebra.of ℤ (FreeGroup (Fin n)) (FreeGroup.of k)⁻¹) =
      (((t k)⁻¹ : Rˣ) : R) := by rw [coloredSpecRingHom_of, map_inv, coloredSpecGroupHom_of]

/-- Specialization equivariance on `FreeGroup (Fin n)` along `artinRep n b`. -/
@[simp, grind =] theorem coloredSpecGroupHom_artinRep (t : Fin n → Rˣ) (b : BraidGroup n)
    (w : FreeGroup (Fin n)) :
    coloredSpecGroupHom t (artinRep n b w) = coloredSpecGroupHom (t ∘ permHom n b) w := by
  suffices (coloredSpecGroupHom t).comp (artinRep n b).toMonoidHom =
      coloredSpecGroupHom (t ∘ permHom n b) from DFunLike.congr_fun this w
  ext k; obtain ⟨u, hu⟩ := exists_conj_artinRep_of n b k
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hu, map_mul, map_inv,
    coloredSpecGroupHom_of, Function.comp_apply]
  rw [mul_comm (coloredSpecGroupHom t u), mul_inv_cancel_right]

/-- Specialization equivariance on `MonoidAlgebra ℤ (FreeGroup (Fin n))` along `artinRep n b`. -/
@[simp, grind =] theorem coloredSpecRingHom_mapDomain_artinRep (t : Fin n → Rˣ) (b : BraidGroup n)
    (u : MonoidAlgebra ℤ (FreeGroup (Fin n))) :
    coloredSpecRingHom t (MonoidAlgebra.mapDomain (artinRep n b) u) =
      coloredSpecRingHom (t ∘ permHom n b) u := by
  change ((coloredSpecRingHom t).comp
    (MonoidAlgebra.mapDomainRingHom ℤ (artinRep n b).toMonoidHom)) u =
    coloredSpecRingHom (t ∘ permHom n b) u
  refine RingHom.congr_fun (MonoidAlgebra.ringHom_ext (fun c ↦ ?_) (fun w ↦ ?_)) u <;> simp

/-- Equivariance of `coloredSpecRingHom t` along `MonoidAlgebra.mapDomainRingHom` of
`artinRep n b`. -/
@[grind =] theorem coloredSpecRingHom_mapDomainRingHom_artinRep (t : Fin n → Rˣ)
    (b : BraidGroup n) (u : MonoidAlgebra ℤ (FreeGroup (Fin n))) :
    coloredSpecRingHom t (MonoidAlgebra.mapDomainRingHom ℤ (artinRep n b).toMonoidHom u) =
      coloredSpecRingHom (t ∘ permHom n b) u :=
  coloredSpecRingHom_mapDomain_artinRep t b u

private lemma coloredSpecRingHom_foxGroupDeriv_of (t : Fin n → Rˣ) (a c : Fin n) :
    coloredSpecRingHom t (FreeGroup.foxGroupDeriv a (FreeGroup.of c)) =
      if a = c then 1 else 0 := by
  rw [FreeGroup.foxGroupDeriv_of]
  rcases eq_or_ne a c with rfl | hac
  · simp
  · simp [hac, hac.symm]

end ColoredSpecialization

/-! ### 2. Magnus Matrix, Colored Gassner Cocycle, and Pure Braid Representation -/

section GassnerCocycleAndRep

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Transposed Fox–Magnus Jacobian matrix of `φ : FreeGroup (Fin n) →* FreeGroup (Fin n)` at `t`. -/
noncomputable def magnusMatrix (t : Fin n → Rˣ) (φ : FreeGroup (Fin n) →* FreeGroup (Fin n)) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun a c ↦ coloredSpecRingHom t (FreeGroup.foxGroupDeriv a (φ (FreeGroup.of c)))

/-- Definitional unfolding of `magnusMatrix`. -/
lemma magnusMatrix_def (t : Fin n → Rˣ) (φ : FreeGroup (Fin n) →* FreeGroup (Fin n)) :
    magnusMatrix t φ =
      Matrix.of fun a c ↦ coloredSpecRingHom t (FreeGroup.foxGroupDeriv a (φ (FreeGroup.of c))) :=
  (rfl)

/-- Entrywise evaluation of `magnusMatrix t φ`. -/
@[simp, grind =] theorem magnusMatrix_apply (t : Fin n → Rˣ)
    (φ : FreeGroup (Fin n) →* FreeGroup (Fin n)) (a c : Fin n) :
    magnusMatrix t φ a c =
      coloredSpecRingHom t (FreeGroup.foxGroupDeriv a (φ (FreeGroup.of c))) := (rfl)

/-- Bridge expressing `magnusMatrix` via the `ℤ`-linear Fox derivative `FreeGroup.foxDeriv`. -/
theorem magnusMatrix_apply_eq_foxDeriv (t : Fin n → Rˣ)
    (φ : FreeGroup (Fin n) →* FreeGroup (Fin n)) (a c : Fin n) :
    magnusMatrix t φ a c =
      coloredSpecRingHom t
        (FreeGroup.foxDeriv a (MonoidAlgebra.of ℤ (FreeGroup (Fin n)) (φ (FreeGroup.of c)))) := by
  rw [magnusMatrix_apply, FreeGroup.foxDeriv_of]

/-- The Fox–Magnus matrix of the identity endomorphism of `FreeGroup (Fin n)` is `1`. -/
@[simp, grind =] theorem magnusMatrix_id (t : Fin n → Rˣ) :
    magnusMatrix t (MonoidHom.id (FreeGroup (Fin n))) = 1 := by
  ext a c
  rw [magnusMatrix_apply, MonoidHom.id_apply, coloredSpecRingHom_foxGroupDeriv_of, Matrix.one_apply]

/-- Colored Gassner cocycle matrix `G_t(b) ∈ M_n(R)` of `b : BraidGroup n`. -/
noncomputable def gassnerCocycle (t : Fin n → Rˣ) (b : BraidGroup n) : Matrix (Fin n) (Fin n) R :=
  magnusMatrix t (artinRep n b).toMonoidHom

/-- Definitional unfolding of `gassnerCocycle`. -/
lemma gassnerCocycle_def (t : Fin n → Rˣ) (b : BraidGroup n) :
    gassnerCocycle t b = magnusMatrix t (artinRep n b).toMonoidHom := (rfl)

/-- Entrywise evaluation of `gassnerCocycle t b`. -/
@[simp, grind =] theorem gassnerCocycle_apply (t : Fin n → Rˣ) (b : BraidGroup n) (a c : Fin n) :
    gassnerCocycle t b a c =
      coloredSpecRingHom t (FreeGroup.foxGroupDeriv a (artinRep n b (FreeGroup.of c))) := (rfl)

/-- The colored Gassner cocycle at the trivial braid `1` is the identity matrix. -/
@[simp, grind =] theorem gassnerCocycle_one (t : Fin n → Rˣ) : gassnerCocycle t 1 = 1 := by
  ext a c; simp [coloredSpecRingHom_foxGroupDeriv_of, Matrix.one_apply]

/-- **Twisted Cocycle Identity**: `G_t(b₁ * b₂) = G_t(b₁) * G_{t ∘ π_n(b₁)}(b₂)`. -/
theorem gassnerCocycle_mul (t : Fin n → Rˣ) (b₁ b₂ : BraidGroup n) :
    gassnerCocycle t (b₁ * b₂) =
      gassnerCocycle t b₁ * gassnerCocycle (t ∘ permHom n b₁) b₂ := by
  ext a c
  have hlift : (artinRep n b₁).toMonoidHom =
      FreeGroup.lift (fun k : Fin n ↦ artinRep n b₁ (FreeGroup.of k)) := by ext k; simp
  have happly : artinRep n (b₁ * b₂) (FreeGroup.of c) =
      FreeGroup.lift (fun k : Fin n ↦ artinRep n b₁ (FreeGroup.of k))
        (artinRep n b₂ (FreeGroup.of c)) := by
    rw [← hlift, map_mul, MulAut.mul_apply, MulEquiv.coe_toMonoidHom]
  rw [gassnerCocycle_apply, happly, FreeGroup.foxGroupDeriv_lift, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, ← hlift, coloredSpecRingHom_mapDomainRingHom_artinRep, mul_comm]; rfl

/-- Right inverse identity `G_t(b) * G_{t ∘ π_n(b)}(b⁻¹) = 1`. -/
theorem gassnerCocycle_mul_inv (t : Fin n → Rˣ) (b : BraidGroup n) :
    gassnerCocycle t b * gassnerCocycle (t ∘ permHom n b) b⁻¹ = 1 := by
  rw [← gassnerCocycle_mul, mul_inv_cancel, gassnerCocycle_one]

/-- Left inverse identity `G_{t ∘ π_n(b)}(b⁻¹) * G_t(b) = 1`. -/
theorem gassnerCocycle_inv_mul (t : Fin n → Rˣ) (b : BraidGroup n) :
    gassnerCocycle (t ∘ permHom n b) b⁻¹ * gassnerCocycle t b = 1 := by
  have hcomp : (t ∘ permHom n b) ∘ permHom n b⁻¹ = t := by funext k; simp [Function.comp_apply]
  have h := gassnerCocycle_mul (t ∘ permHom n b) b⁻¹ b
  rw [inv_mul_cancel, gassnerCocycle_one, hcomp] at h; exact h.symm

/-- Matrix inverse of `gassnerCocycle t b` equals `gassnerCocycle (t ∘ permHom n b) b⁻¹`. -/
@[simp, grind =] theorem inv_gassnerCocycle (t : Fin n → Rˣ) (b : BraidGroup n) :
    (gassnerCocycle t b)⁻¹ = gassnerCocycle (t ∘ permHom n b) b⁻¹ :=
  Matrix.inv_eq_right_inv (gassnerCocycle_mul_inv t b)

/-- Lift of `gassnerCocycle t b` to `Matrix.GeneralLinearGroup (Fin n) R`. -/
noncomputable def gassnerCocycleGL (t : Fin n → Rˣ) (b : BraidGroup n) :
    Matrix.GeneralLinearGroup (Fin n) R where
  val := gassnerCocycle t b
  inv := gassnerCocycle (t ∘ permHom n b) b⁻¹
  val_inv := gassnerCocycle_mul_inv t b
  inv_val := gassnerCocycle_inv_mul t b

/-- Definitional unfolding of `gassnerCocycleGL`. -/
lemma gassnerCocycleGL_def (t : Fin n → Rˣ) (b : BraidGroup n) :
    gassnerCocycleGL t b =
      ⟨gassnerCocycle t b, gassnerCocycle (t ∘ permHom n b) b⁻¹,
        gassnerCocycle_mul_inv t b, gassnerCocycle_inv_mul t b⟩ := (rfl)

/-- Underlying matrix of `gassnerCocycleGL t b` is `gassnerCocycle t b`. -/
@[simp, grind =] theorem coe_gassnerCocycleGL (t : Fin n → Rˣ) (b : BraidGroup n) :
    (gassnerCocycleGL t b : Matrix (Fin n) (Fin n) R) = gassnerCocycle t b := (rfl)

/-- Underlying matrix of `(gassnerCocycleGL t b)⁻¹` is
`gassnerCocycle (t ∘ permHom n b) b⁻¹`. -/
@[grind =] theorem coe_gassnerCocycleGL_inv (t : Fin n → Rˣ) (b : BraidGroup n) :
    (((gassnerCocycleGL t b)⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R) = gassnerCocycle (t ∘ permHom n b) b⁻¹ := (rfl)

/-- Evaluating `gassnerCocycleGL t` at `1` yields `1`. -/
@[simp, grind =] theorem gassnerCocycleGL_one (t : Fin n → Rˣ) : gassnerCocycleGL t 1 = 1 :=
  Units.ext (gassnerCocycle_one t)

/-- Crossed `1`-cocycle multiplication law in `Matrix.GeneralLinearGroup (Fin n) R`. -/
theorem gassnerCocycleGL_mul (t : Fin n → Rˣ) (b₁ b₂ : BraidGroup n) :
    gassnerCocycleGL t (b₁ * b₂) =
      gassnerCocycleGL t b₁ * gassnerCocycleGL (t ∘ permHom n b₁) b₂ :=
  Units.ext (gassnerCocycle_mul t b₁ b₂)

/-- **Unreduced Gassner Representation** of `pureSubgroup n` into `GL (Fin n) R`. -/
noncomputable def gassnerRep (n : ℕ) (t : Fin n → Rˣ) :
    pureSubgroup n →* Matrix.GeneralLinearGroup (Fin n) R where
  toFun p := gassnerCocycleGL t p.1
  map_one' := gassnerCocycleGL_one t
  map_mul' p₁ p₂ := by
    have hp₁ : t ∘ permHom n p₁.1 = t := by rw [mem_pureSubgroup.mp p₁.2]; rfl
    rw [Subgroup.coe_mul, gassnerCocycleGL_mul, hp₁]

/-- Definitional unfolding of `gassnerRep`. -/
lemma gassnerRep_def (n : ℕ) (t : Fin n → Rˣ) (p : pureSubgroup n) :
    gassnerRep n t p = gassnerCocycleGL t p.1 := (rfl)

/-- Application formula for `gassnerRep n t` on a pure braid `p`. -/
@[simp, grind =] theorem gassnerRep_apply (n : ℕ) (t : Fin n → Rˣ) (p : pureSubgroup n) :
    gassnerRep n t p = gassnerCocycleGL t p.1 := (rfl)

/-- Underlying matrix of `gassnerRep n t p` is `gassnerCocycle t p.1`. -/
@[grind =] theorem coe_gassnerRep (n : ℕ) (t : Fin n → Rˣ) (p : pureSubgroup n) :
    (gassnerRep n t p : Matrix (Fin n) (Fin n) R) = gassnerCocycle t p.1 := (rfl)

/-- Module-theoretic unreduced Gassner representation of `pureSubgroup n` on `Fin n → R`. -/
noncomputable def gassnerModuleRep (n : ℕ) (t : Fin n → Rˣ) :
    Representation R (pureSubgroup n) (Fin n → R) where
  toFun p := Matrix.mulVecLin (gassnerRep n t p : Matrix (Fin n) (Fin n) R)
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' p₁ p₂ := by rw [map_mul, Units.val_mul, Matrix.mulVecLin_mul, Module.End.mul_eq_comp]

/-- Definitional unfolding of `gassnerModuleRep`. -/
lemma gassnerModuleRep_def (n : ℕ) (t : Fin n → Rˣ) (p : pureSubgroup n) :
    gassnerModuleRep n t p = Matrix.mulVecLin (gassnerRep n t p : Matrix (Fin n) (Fin n) R) := (rfl)

/-- Vector evaluation of `gassnerModuleRep n t p` via left matrix-vector multiplication. -/
@[simp, grind =] theorem gassnerModuleRep_apply (n : ℕ) (t : Fin n → Rˣ) (p : pureSubgroup n)
    (x : Fin n → R) : gassnerModuleRep n t p x = gassnerCocycle t p.1 *ᵥ x := (rfl)

end GassnerCocycleAndRep

/-! ### 3. Elementary Gassner Matrices, Determinant, and Dual Invariant Vectors -/

section ElementaryAndInvariants

/-- Elementary Gassner matrix `Γ_i(s) ∈ M_n(R)` with `2 × 2` block
`[[1 - s (strandSucc i), 1], [s (strand i), 0]]` on `{strand i, strandSucc i}` and `1` outside. -/
def gassnerGenMatrix {R : Type*} [Ring R] {n : ℕ} (s : Fin n → R) (i : Fin (n - 1)) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun a c ↦
    if a = strand i then
      if c = strand i then 1 - s (strandSucc i) else if c = strandSucc i then 1 else 0
    else if a = strandSucc i then if c = strand i then s (strand i) else 0
    else if a = c then 1 else 0

/-- Definitional unfolding of `gassnerGenMatrix`. -/
lemma gassnerGenMatrix_def {R : Type*} [Ring R] {n : ℕ} (s : Fin n → R) (i : Fin (n - 1)) :
    gassnerGenMatrix s i = Matrix.of fun a c ↦
      if a = strand i then
        if c = strand i then 1 - s (strandSucc i) else if c = strandSucc i then 1 else 0
      else if a = strandSucc i then if c = strand i then s (strand i) else 0
      else if a = c then 1 else 0 := (rfl)

/-- Entrywise evaluation of `gassnerGenMatrix s i`. -/
theorem gassnerGenMatrix_apply {R : Type*} [Ring R] {n : ℕ} (s : Fin n → R) (i : Fin (n - 1))
    (a c : Fin n) :
    gassnerGenMatrix s i a c =
      if a = strand i then
        if c = strand i then 1 - s (strandSucc i) else if c = strandSucc i then 1 else 0
      else if a = strandSucc i then if c = strand i then s (strand i) else 0
      else if a = c then 1 else 0 := (rfl)

/-- The `(i, i)` entry of `gassnerGenMatrix s i` is `1 - s (strandSucc i)`. -/
@[simp, grind =] theorem gassnerGenMatrix_strand_strand {R : Type*} [Ring R] {n : ℕ} (s : Fin n → R)
    (i : Fin (n - 1)) : gassnerGenMatrix s i (strand i) (strand i) = 1 - s (strandSucc i) := by
  simp [gassnerGenMatrix_apply]

/-- The `(i, i + 1)` entry of `gassnerGenMatrix s i` is `1`. -/
@[simp, grind =] theorem gassnerGenMatrix_strand_strandSucc {R : Type*} [Ring R] {n : ℕ}
    (s : Fin n → R) (i : Fin (n - 1)) : gassnerGenMatrix s i (strand i) (strandSucc i) = 1 := by
  simp [gassnerGenMatrix_apply, (strand_ne_strandSucc i).symm]

/-- The `(i + 1, i)` entry of `gassnerGenMatrix s i` is `s (strand i)`. -/
@[simp, grind =] theorem gassnerGenMatrix_strandSucc_strand {R : Type*} [Ring R] {n : ℕ}
    (s : Fin n → R) (i : Fin (n - 1)) :
    gassnerGenMatrix s i (strandSucc i) (strand i) = s (strand i) := by
  simp [gassnerGenMatrix_apply, (strand_ne_strandSucc i).symm]

/-- The `(i + 1, i + 1)` entry of `gassnerGenMatrix s i` is `0`. -/
@[simp, grind =] theorem gassnerGenMatrix_strandSucc_strandSucc {R : Type*} [Ring R] {n : ℕ}
    (s : Fin n → R) (i : Fin (n - 1)) : gassnerGenMatrix s i (strandSucc i) (strandSucc i) = 0 := by
  simp [gassnerGenMatrix_apply, (strand_ne_strandSucc i).symm]

/-- Outside rows `strand i` and `strandSucc i`, `gassnerGenMatrix s i` agrees with the identity
matrix. -/
@[simp, grind =] theorem gassnerGenMatrix_apply_of_ne_row {R : Type*} [Ring R] {n : ℕ}
    (s : Fin n → R) (i : Fin (n - 1)) {a : Fin n} (ha₁ : a ≠ strand i) (ha₂ : a ≠ strandSucc i)
    (c : Fin n) : gassnerGenMatrix s i a c = if a = c then 1 else 0 := by
  simp [gassnerGenMatrix_apply, ha₁, ha₂]

/-- Outside columns `strand i` and `strandSucc i`, `gassnerGenMatrix s i` agrees with the identity
matrix. -/
theorem gassnerGenMatrix_apply_of_ne_col {R : Type*} [Ring R] {n : ℕ} (s : Fin n → R)
    (i : Fin (n - 1)) (a : Fin n) {c : Fin n} (hc₁ : c ≠ strand i) (hc₂ : c ≠ strandSucc i) :
    gassnerGenMatrix s i a c = if a = c then 1 else 0 := by
  rw [gassnerGenMatrix_apply]
  rcases eq_or_ne a (strand i) with rfl | ha₁
  · simp [hc₁, hc₂, hc₁.symm]
  · rcases eq_or_ne a (strandSucc i) with rfl | ha₂
    · simp [ha₁, hc₁, hc₂.symm]
    · simp [ha₁, ha₂]

/-- Colored Gassner covector `λ(s) = (s_0 - 1, …, s_{n - 1} - 1)`. -/
def gassnerCovector {R : Type*} [Ring R] {n : ℕ} (s : Fin n → R) : Fin n → R := fun k ↦ s k - 1

/-- Definitional unfolding of `gassnerCovector`. -/
lemma gassnerCovector_def {R : Type*} [Ring R] {n : ℕ} (s : Fin n → R) :
    gassnerCovector s = fun k ↦ s k - 1 := (rfl)

/-- Coordinate evaluation of `gassnerCovector s` at index `k`. -/
@[simp, grind =] theorem gassnerCovector_apply {R : Type*} [Ring R] {n : ℕ} (s : Fin n → R)
    (k : Fin n) : gassnerCovector s k = s k - 1 := (rfl)

/-- Colored Gassner partial-product monodromy vector `ϖ(s)_k = ∏_{r < k} s_r`. -/
def gassnerMonodromyVec {R : Type*} [CommMonoid R] {n : ℕ} (s : Fin n → R) : Fin n → R :=
  fun k : Fin n ↦ ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ (r : ℕ) < (k : ℕ)), s r

/-- Definitional unfolding of `gassnerMonodromyVec`. -/
lemma gassnerMonodromyVec_def {R : Type*} [CommMonoid R] {n : ℕ} (s : Fin n → R) :
    gassnerMonodromyVec s =
      fun k : Fin n ↦ ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ (r : ℕ) < (k : ℕ)), s r := (rfl)

/-- Coordinate evaluation of `gassnerMonodromyVec s` at index `k`. -/
@[simp, grind =] theorem gassnerMonodromyVec_apply {R : Type*} [CommMonoid R] {n : ℕ}
    (s : Fin n → R) (k : Fin n) : gassnerMonodromyVec s k =
      ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ (r : ℕ) < (k : ℕ)), s r := (rfl)

/-- The initial coordinate of `gassnerMonodromyVec s` on `m + 1` strands is `1`. -/
@[grind =] theorem gassnerMonodromyVec_zero {R : Type*} [CommMonoid R] {m : ℕ}
    (s : Fin (m + 1) → R) : gassnerMonodromyVec s 0 = 1 := by simp [gassnerMonodromyVec_apply]

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Evaluating `gassnerCocycle t` on `sigma i` recovers `gassnerGenMatrix`. -/
@[simp, grind =] theorem gassnerCocycle_sigma (t : Fin n → Rˣ) (i : Fin (n - 1)) :
    gassnerCocycle t (sigma i) = gassnerGenMatrix (fun k ↦ (t k : R)) i := by
  ext a c; rw [gassnerCocycle_apply]
  rcases eq_or_ne c (strand i) with rfl | hc₁
  · rw [artinRep_sigma_strand, FreeGroup.foxGroupDeriv_conj, map_add, map_mul, map_sub, map_one,
      coloredSpecRingHom_of, map_mul, map_mul, map_inv, coloredSpecGroupHom_of,
      coloredSpecGroupHom_of, mul_comm (t (strand i)), mul_inv_cancel_right, map_mul,
      coloredSpecRingHom_of_gen, coloredSpecRingHom_foxGroupDeriv_of,
      coloredSpecRingHom_foxGroupDeriv_of]
    rcases eq_or_ne a (strand i) with rfl | ha₁
    · simp [strand_ne_strandSucc i]
    · rcases eq_or_ne a (strandSucc i) with rfl | ha₂ <;> simp [*]
  · rcases eq_or_ne c (strandSucc i) with rfl | hc₂
    · rw [artinRep_sigma_strandSucc, coloredSpecRingHom_foxGroupDeriv_of]
      rcases eq_or_ne a (strand i) with rfl | ha₁
      · simp
      · rcases eq_or_ne a (strandSucc i) with rfl | ha₂ <;> simp [*]
    · rw [artinRep_sigma_of_ne i hc₁ hc₂, coloredSpecRingHom_foxGroupDeriv_of,
        gassnerGenMatrix_apply_of_ne_col _ i a hc₁ hc₂]

/-- Explicit inverse matrix `G_{t ∘ s_i}(σ_i⁻¹) ∈ M_n(R)` of `gassnerGenMatrix (fun k ↦ t k) i`. -/
def gassnerGenInvMatrix (t : Fin n → Rˣ) (i : Fin (n - 1)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun a c ↦
    if a = strand i then if c = strandSucc i then (((t (strand i))⁻¹ : Rˣ) : R) else 0
    else if a = strandSucc i then
      if c = strand i then 1
      else if c = strandSucc i then ((t (strandSucc i) : R) - 1) * (((t (strand i))⁻¹ : Rˣ) : R)
      else 0
    else if a = c then 1 else 0

/-- Definitional unfolding of `gassnerGenInvMatrix`. -/
lemma gassnerGenInvMatrix_def (t : Fin n → Rˣ) (i : Fin (n - 1)) :
    gassnerGenInvMatrix t i = Matrix.of fun a c ↦
      if a = strand i then if c = strandSucc i then (((t (strand i))⁻¹ : Rˣ) : R) else 0
      else if a = strandSucc i then
        if c = strand i then 1
        else if c = strandSucc i then ((t (strandSucc i) : R) - 1) * (((t (strand i))⁻¹ : Rˣ) : R)
        else 0
      else if a = c then 1 else 0 := (rfl)

/-- Entrywise evaluation of `gassnerGenInvMatrix t i`. -/
theorem gassnerGenInvMatrix_apply (t : Fin n → Rˣ) (i : Fin (n - 1)) (a c : Fin n) :
    gassnerGenInvMatrix t i a c =
      if a = strand i then if c = strandSucc i then (((t (strand i))⁻¹ : Rˣ) : R) else 0
      else if a = strandSucc i then
        if c = strand i then 1
        else if c = strandSucc i then ((t (strandSucc i) : R) - 1) * (((t (strand i))⁻¹ : Rˣ) : R)
        else 0
      else if a = c then 1 else 0 := (rfl)

/-- The `(i, i)` entry of `gassnerGenInvMatrix t i` is `0`. -/
@[simp, grind =] theorem gassnerGenInvMatrix_strand_strand (t : Fin n → Rˣ) (i : Fin (n - 1)) :
    gassnerGenInvMatrix t i (strand i) (strand i) = 0 := by
  simp [gassnerGenInvMatrix_apply, strand_ne_strandSucc i]

/-- The `(i, i + 1)` entry of `gassnerGenInvMatrix t i` is `(t (strand i))⁻¹`. -/
@[simp, grind =] theorem gassnerGenInvMatrix_strand_strandSucc (t : Fin n → Rˣ) (i : Fin (n - 1)) :
    gassnerGenInvMatrix t i (strand i) (strandSucc i) = (((t (strand i))⁻¹ : Rˣ) : R) := by
  simp [gassnerGenInvMatrix_apply]

/-- The `(i + 1, i)` entry of `gassnerGenInvMatrix t i` is `1`. -/
@[simp, grind =] theorem gassnerGenInvMatrix_strandSucc_strand (t : Fin n → Rˣ) (i : Fin (n - 1)) :
    gassnerGenInvMatrix t i (strandSucc i) (strand i) = 1 := by
  simp [gassnerGenInvMatrix_apply, (strand_ne_strandSucc i).symm]

/-- The `(i + 1, i + 1)` entry of `gassnerGenInvMatrix t i` is
`(t (strandSucc i) - 1) * (t (strand i))⁻¹`. -/
@[simp, grind =] theorem gassnerGenInvMatrix_strandSucc_strandSucc (t : Fin n → Rˣ)
    (i : Fin (n - 1)) : gassnerGenInvMatrix t i (strandSucc i) (strandSucc i) =
      ((t (strandSucc i) : R) - 1) * (((t (strand i))⁻¹ : Rˣ) : R) := by
  simp [gassnerGenInvMatrix_apply, (strand_ne_strandSucc i).symm]

/-- Outside rows `strand i` and `strandSucc i`, `gassnerGenInvMatrix t i` agrees with the identity
matrix. -/
@[simp, grind =] theorem gassnerGenInvMatrix_apply_of_ne_row (t : Fin n → Rˣ) (i : Fin (n - 1))
    {a : Fin n} (ha₁ : a ≠ strand i) (ha₂ : a ≠ strandSucc i) (c : Fin n) :
    gassnerGenInvMatrix t i a c = if a = c then 1 else 0 := by
  simp [gassnerGenInvMatrix_apply, ha₁, ha₂]

/-- Evaluating `gassnerCocycle t` on `(sigma i)⁻¹` gives
`gassnerGenInvMatrix (t ∘ transposition i) i`. -/
@[simp, grind =] theorem gassnerCocycle_sigma_inv (t : Fin n → Rˣ) (i : Fin (n - 1)) :
    gassnerCocycle t (sigma i)⁻¹ = gassnerGenInvMatrix (t ∘ transposition i) i := by
  ext a c; rw [gassnerCocycle_apply]
  rcases eq_or_ne c (strand i) with rfl | hc₁
  · rw [artinRep_inv_sigma_strand, coloredSpecRingHom_foxGroupDeriv_of]
    rcases eq_or_ne a (strand i) with rfl | ha₁
    · simp [strand_ne_strandSucc i]
    · rcases eq_or_ne a (strandSucc i) with rfl | ha₂ <;> simp [*]
  · rcases eq_or_ne c (strandSucc i) with rfl | hc₂
    · rw [artinRep_inv_sigma_strandSucc, FreeGroup.foxGroupDeriv_mul, FreeGroup.foxGroupDeriv_mul,
        FreeGroup.foxGroupDeriv_inv]
      simp only [map_add, map_mul, map_neg, coloredSpecRingHom_of, map_inv, coloredSpecGroupHom_of,
        coloredSpecRingHom_foxGroupDeriv_of]
      rcases eq_or_ne a (strand i) with rfl | ha₁
      · simp [strand_ne_strandSucc i]
      · rcases eq_or_ne a (strandSucc i) with rfl | ha₂
        · simp only [ha₁, ↓reduceIte, mul_one, mul_zero, add_zero,
            gassnerGenInvMatrix_strandSucc_strandSucc, Function.comp_apply,
            transposition_apply_strandSucc, transposition_apply_strand]; ring
        · simp [ha₁, ha₂]
    · rw [artinRep_inv_sigma_of_ne i hc₁ hc₂, coloredSpecRingHom_foxGroupDeriv_of,
        gassnerGenInvMatrix_apply]
      rcases eq_or_ne a (strand i) with rfl | ha₁
      · simp [hc₁.symm, hc₂]
      · rcases eq_or_ne a (strandSucc i) with rfl | ha₂
        · simp [ha₁, hc₁, hc₂, hc₂.symm]
        · simp [ha₁, ha₂]

/-- Explicit inverse formula `G_{t ∘ s_i}(σ_i⁻¹) = gassnerGenInvMatrix t i`. -/
theorem gassnerCocycle_sigma_inv_transposition (t : Fin n → Rˣ) (i : Fin (n - 1)) :
    gassnerCocycle (t ∘ transposition i) (sigma i)⁻¹ = gassnerGenInvMatrix t i := by
  have hinv : (t ∘ transposition i) ∘ transposition i = t := by
    funext k; simp [Function.comp_apply, transposition_eq_swap]
  rw [gassnerCocycle_sigma_inv, hinv]

/-- Right inverse identity for `gassnerGenMatrix` and `gassnerGenInvMatrix`. -/
theorem gassnerGenMatrix_mul_inv (t : Fin n → Rˣ) (i : Fin (n - 1)) :
    gassnerGenMatrix (fun k ↦ (t k : R)) i * gassnerGenInvMatrix t i = 1 := by
  rw [← gassnerCocycle_sigma, ← gassnerCocycle_sigma_inv_transposition, ← permHom_sigma]
  exact gassnerCocycle_mul_inv t (sigma i)

/-- Left inverse identity for `gassnerGenInvMatrix` and `gassnerGenMatrix`. -/
theorem gassnerGenInvMatrix_mul (t : Fin n → Rˣ) (i : Fin (n - 1)) :
    gassnerGenInvMatrix t i * gassnerGenMatrix (fun k ↦ (t k : R)) i = 1 := by
  rw [← gassnerCocycle_sigma, ← gassnerCocycle_sigma_inv_transposition, ← permHom_sigma]
  exact gassnerCocycle_inv_mul t (sigma i)

/-- Nonsingular inverse of `gassnerGenMatrix (fun k ↦ t k) i`. -/
theorem inv_gassnerGenMatrix (t : Fin n → Rˣ) (i : Fin (n - 1)) :
    (gassnerGenMatrix (fun k ↦ (t k : R)) i)⁻¹ = gassnerGenInvMatrix t i :=
  Matrix.inv_eq_right_inv (gassnerGenMatrix_mul_inv t i)

/-- **Determinant of an Elementary Gassner Matrix**:
`(gassnerGenMatrix s i).det = -s (strand i)`. -/
@[simp, grind =] theorem det_gassnerGenMatrix (s : Fin n → R) (i : Fin (n - 1)) :
    (gassnerGenMatrix s i).det = -s (strand i) := by
  let A : Matrix (Fin n) (Fin n) R := (gassnerGenMatrix s i).submatrix id (transposition i)
  have htri : A.IsUpperTriangular := by
    intro a c hca
    have hlt : (c : ℕ) < (a : ℕ) := hca
    have hvc := val_transposition_apply i c
    change gassnerGenMatrix s i a (transposition i c) = 0
    rw [gassnerGenMatrix_apply]
    split_ifs <;> first | rfl | (
      exfalso; simp only [Fin.ext_iff, val_strand, val_strandSucc] at *; split_ifs at hvc <;> omega)
  have hdetA : A.det = s (strand i) := by
    rw [Matrix.det_of_isUpperTriangular htri]
    have hdiag : ∀ k : Fin n, A k k = if k = strandSucc i then s (strand i) else 1 := fun k ↦ by
      change gassnerGenMatrix s i k (transposition i k) = _
      rcases eq_or_ne k (strandSucc i) with rfl | hk₂
      · simp
      · rcases eq_or_ne k (strand i) with rfl | hk₁
        · simp [strand_ne_strandSucc i]
        · rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hk₁ hk₂,
            gassnerGenMatrix_apply_of_ne_row s i hk₁ hk₂]; simp [hk₂]
    simp_rw [hdiag]
    rw [Finset.prod_ite_eq' Finset.univ (strandSucc i) (fun _ ↦ s (strand i))]; simp
  have hperm : A.det = Equiv.Perm.sign (transposition i) * (gassnerGenMatrix s i).det := by
    simpa [A] using Matrix.det_permute' (transposition i) (gassnerGenMatrix s i)
  have hsign : Equiv.Perm.sign (transposition i) = -1 := by
    rw [transposition_eq_swap, Equiv.Perm.sign_swap (strand_ne_strandSucc i)]
  rw [hdetA, hsign] at hperm
  simpa using congrArg Neg.neg hperm.symm

/-- **Left Covector Equivariance**: `λ(t) G_t(b) = λ(t ∘ π_n(b))`. -/
@[simp, grind =] theorem vecMul_gassnerCocycle (t : Fin n → Rˣ) (b : BraidGroup n) :
    gassnerCovector (fun k ↦ (t k : R)) ᵥ* gassnerCocycle t b =
      gassnerCovector (fun k ↦ (t (permHom n b k) : R)) := by
  funext c
  have hfox := FreeGroup.sum_map_foxGroupDeriv_mul_sub_one (coloredSpecRingHom t)
    (artinRep n b (FreeGroup.of c))
  simp only [coloredSpecRingHom_of, coloredSpecGroupHom_of, coloredSpecGroupHom_artinRep,
    Function.comp_apply] at hfox
  change ∑ a : Fin n, gassnerCovector (fun k ↦ (t k : R)) a * gassnerCocycle t b a c =
    (t (permHom n b c) : R) - 1
  rw [← hfox]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [gassnerCovector_apply, gassnerCocycle_apply, mul_comm]

private lemma gassnerMonodromyVec_strandSucc (s : Fin n → R) (i : Fin (n - 1)) :
    gassnerMonodromyVec s (strandSucc i) = s (strand i) * gassnerMonodromyVec s (strand i) := by
  rw [gassnerMonodromyVec_apply, gassnerMonodromyVec_apply]
  have hset : Finset.univ.filter (fun r : Fin n ↦ (r : ℕ) < (strandSucc i : ℕ)) =
      insert (strand i) (Finset.univ.filter (fun r : Fin n ↦ (r : ℕ) < (strand i : ℕ))) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      val_strandSucc, val_strand, Fin.ext_iff]; omega
  rw [hset, Finset.prod_insert (by simp)]

private lemma gassnerMonodromyVec_transposition_of_ne (s : Fin n → R) (i : Fin (n - 1)) {k : Fin n}
    (hk : k ≠ strandSucc i) :
    gassnerMonodromyVec (s ∘ transposition i) k = gassnerMonodromyVec s k := by
  rw [gassnerMonodromyVec_apply, gassnerMonodromyVec_apply]
  by_cases hle : (k : ℕ) ≤ i
  · refine Finset.prod_congr rfl fun r hr ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [Function.comp_apply, transposition_eq_swap]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega))]
  · have hne : (k : ℕ) ≠ (i : ℕ) + 1 := fun hv ↦ hk (Fin.ext (by simpa using hv))
    refine Finset.prod_bijective (transposition i) (transposition i).bijective (fun r ↦ ?_)
      (fun r _ ↦ rfl)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, val_transposition_apply]
    split_ifs <;> omega

private lemma gassnerGenMatrix_mulVec_monodromyVec (s : Fin n → R) (i : Fin (n - 1)) :
    gassnerGenMatrix s i *ᵥ gassnerMonodromyVec (s ∘ transposition i) = gassnerMonodromyVec s := by
  funext a
  change ∑ c : Fin n, gassnerGenMatrix s i a c * gassnerMonodromyVec (s ∘ transposition i) c =
    gassnerMonodromyVec s a
  have h_strand : gassnerMonodromyVec (s ∘ transposition i) (strand i) =
      gassnerMonodromyVec s (strand i) :=
    gassnerMonodromyVec_transposition_of_ne s i (strand_ne_strandSucc i)
  have h_succ : gassnerMonodromyVec (s ∘ transposition i) (strandSucc i) =
      s (strandSucc i) * gassnerMonodromyVec s (strand i) := by
    rw [gassnerMonodromyVec_strandSucc, h_strand, Function.comp_apply, transposition_apply_strand]
  rcases eq_or_ne a (strand i) with rfl | ha₁
  · rw [Fintype.sum_eq_add (strand i) (strandSucc i) (strand_ne_strandSucc i) fun c hc ↦ by
      rw [gassnerGenMatrix_apply_of_ne_col s i (strand i) hc.1 hc.2]; simp [hc.1.symm]]
    rw [gassnerGenMatrix_strand_strand, gassnerGenMatrix_strand_strandSucc, h_strand, h_succ]; ring
  · rcases eq_or_ne a (strandSucc i) with rfl | ha₂
    · rw [Fintype.sum_eq_single (strand i) fun c hc ↦ by
        rw [gassnerGenMatrix_apply]; simp [ha₁, hc]]
      rw [gassnerGenMatrix_strandSucc_strand, h_strand, gassnerMonodromyVec_strandSucc]
    · rw [Fintype.sum_eq_single a fun c hca ↦ by
        rw [gassnerGenMatrix_apply_of_ne_row s i ha₁ ha₂]; simp [hca.symm]]
      rw [gassnerMonodromyVec_transposition_of_ne s i ha₂]; simp [ha₁, ha₂]

/-- **Right Monodromy Vector Equivariance**: `G_t(b) ϖ(t ∘ π_n(b)) = ϖ(t)`. -/
@[simp, grind =] theorem gassnerCocycle_mulVec_monodromyVec (t : Fin n → Rˣ) (b : BraidGroup n) :
    gassnerCocycle t b *ᵥ gassnerMonodromyVec (fun k ↦ (t (permHom n b k) : R)) =
      gassnerMonodromyVec (fun k ↦ (t k : R)) := by
  induction b using sigma_induction_on generalizing t with
  | sigma i =>
    rw [gassnerCocycle_sigma, permHom_sigma]
    exact gassnerGenMatrix_mulVec_monodromyVec (fun k ↦ (t k : R)) i
  | one => simp
  | mul b₁ b₂ ih₁ ih₂ =>
    rw [gassnerCocycle_mul, ← Matrix.mulVec_mulVec]
    have hperm : (fun k ↦ (t (permHom n (b₁ * b₂) k) : R)) =
        fun k ↦ ((t ∘ permHom n b₁) (permHom n b₂ k) : R) := by funext k; simp
    rw [hperm, ih₂ (t ∘ permHom n b₁)]; exact ih₁ t
  | inv b ih =>
    let t' : Fin n → Rˣ := t ∘ permHom n b⁻¹
    have ht' : (fun k ↦ (t' (permHom n b k) : R)) = fun k ↦ (t k : R) := by funext k; simp [t']
    have hstep := ih t'; rw [ht'] at hstep
    change gassnerCocycle t b⁻¹ *ᵥ gassnerMonodromyVec (fun k ↦ (t' k : R)) = _
    rw [← hstep, Matrix.mulVec_mulVec, ← gassnerCocycle_mul, inv_mul_cancel, gassnerCocycle_one,
      Matrix.one_mulVec]

/-- Every pure braid fixes `gassnerCovector` on the left under `gassnerRep`. -/
@[grind =] theorem vecMul_gassnerRep (t : Fin n → Rˣ) (p : pureSubgroup n) :
    gassnerCovector (fun k ↦ (t k : R)) ᵥ* (gassnerRep n t p : Matrix (Fin n) (Fin n) R) =
      gassnerCovector (fun k ↦ (t k : R)) := by
  have hp : permHom n p.1 = 1 := mem_pureSubgroup.mp p.2; simp [hp]

/-- Every pure braid fixes `gassnerMonodromyVec` on the right under `gassnerRep`. -/
@[grind =] theorem gassnerRep_mulVec_monodromyVec (t : Fin n → Rˣ) (p : pureSubgroup n) :
    (gassnerRep n t p : Matrix (Fin n) (Fin n) R) *ᵥ gassnerMonodromyVec (fun k ↦ (t k : R)) =
      gassnerMonodromyVec (fun k ↦ (t k : R)) := by
  have hp : permHom n p.1 = 1 := mem_pureSubgroup.mp p.2
  simpa [hp] using gassnerCocycle_mulVec_monodromyVec t p.1

end ElementaryAndInvariants

/-! ### 4. Uniform Burau Gauge, Strand Stabilization, Two-Strand Twist, and Reduced Space -/

section BurauGaugeAndReduced

variable {R : Type*} [CommRing R]

/-- Uniform Gassner homomorphism `BraidGroup n →* GL (Fin n) R` at a constant unit `t₀ : Rˣ`. -/
noncomputable def uniformGassnerHom (n : ℕ) (t₀ : Rˣ) :
    BraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R where
  toFun b := gassnerCocycleGL (fun _ ↦ t₀) b
  map_one' := gassnerCocycleGL_one _
  map_mul' b₁ b₂ := gassnerCocycleGL_mul (fun _ ↦ t₀) b₁ b₂

/-- Definitional unfolding of `uniformGassnerHom`. -/
lemma uniformGassnerHom_def (n : ℕ) (t₀ : Rˣ) (b : BraidGroup n) :
    uniformGassnerHom n t₀ b = gassnerCocycleGL (fun _ ↦ t₀) b := (rfl)

/-- Application formula for `uniformGassnerHom n t₀`. -/
@[simp, grind =] theorem uniformGassnerHom_apply (n : ℕ) (t₀ : Rˣ) (b : BraidGroup n) :
    uniformGassnerHom n t₀ b = gassnerCocycleGL (fun _ ↦ t₀) b := (rfl)

/-- Underlying matrix of `uniformGassnerHom n t₀ b` is `gassnerCocycle (fun _ ↦ t₀) b`. -/
@[grind =] theorem coe_uniformGassnerHom (n : ℕ) (t₀ : Rˣ) (b : BraidGroup n) :
    (uniformGassnerHom n t₀ b : Matrix (Fin n) (Fin n) R) = gassnerCocycle (fun _ ↦ t₀) b := (rfl)

/-- Geometric diagonal gauge `diag(1, t₀, …, t₀^{n - 1}) ∈ GL (Fin n) R` intertwining the uniform
Gassner homomorphism with `TauCeti.KnotTheory.burau`. -/
def burauDiagGauge (n : ℕ) (t₀ : Rˣ) : Matrix.GeneralLinearGroup (Fin n) R where
  val := Matrix.diagonal fun k : Fin n ↦ (t₀ : R) ^ (k : ℕ)
  inv := Matrix.diagonal fun k : Fin n ↦ ((t₀⁻¹ : Rˣ) : R) ^ (k : ℕ)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2; ext k; rw [← mul_pow, Units.mul_inv, one_pow]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2; ext k; rw [← mul_pow, Units.inv_mul, one_pow]

/-- Definitional unfolding of `burauDiagGauge`. -/
lemma burauDiagGauge_def (n : ℕ) (t₀ : Rˣ) :
    (burauDiagGauge n t₀ : Matrix (Fin n) (Fin n) R) =
      Matrix.diagonal fun k : Fin n ↦ (t₀ : R) ^ (k : ℕ) := (rfl)

/-- Underlying matrix of `burauDiagGauge n t₀` is `Matrix.diagonal (fun k ↦ t₀ ^ k)`. -/
@[simp, grind =] theorem coe_burauDiagGauge (n : ℕ) (t₀ : Rˣ) :
    (burauDiagGauge n t₀ : Matrix (Fin n) (Fin n) R) =
      Matrix.diagonal fun k : Fin n ↦ (t₀ : R) ^ (k : ℕ) := (rfl)

/-- Underlying matrix of `(burauDiagGauge n t₀)⁻¹` is `Matrix.diagonal (fun k ↦ t₀⁻¹ ^ k)`. -/
@[grind =] theorem coe_burauDiagGauge_inv (n : ℕ) (t₀ : Rˣ) :
    (((burauDiagGauge n t₀)⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R) =
      Matrix.diagonal fun k : Fin n ↦ ((t₀⁻¹ : Rˣ) : R) ^ (k : ℕ) := (rfl)

/-- **Diagonal Burau Gauge Equivalence**: conjugating `uniformGassnerHom n t₀ b` by
`burauDiagGauge n t₀` recovers `TauCeti.KnotTheory.burau n t₀ b`. -/
theorem burauDiagGauge_inv_mul_uniformGassnerHom_mul (n : ℕ) (t₀ : Rˣ) (b : BraidGroup n) :
    (burauDiagGauge n t₀)⁻¹ * uniformGassnerHom n t₀ b * burauDiagGauge n t₀ =
      KnotTheory.burau n t₀ b := by
  let φ : BraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R :=
    ((MulAut.conj (burauDiagGauge n t₀)⁻¹).toMonoidHom).comp (uniformGassnerHom n t₀)
  have hφ : φ b = (burauDiagGauge n t₀)⁻¹ * uniformGassnerHom n t₀ b * burauDiagGauge n t₀ := by
    simp [φ]
  rw [← hφ]; suffices φ = KnotTheory.burau n t₀ from DFunLike.congr_fun this b
  refine hom_ext fun i ↦ Units.ext ?_
  simp only [φ, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv, Units.val_mul, coe_burauDiagGauge_inv, uniformGassnerHom_apply,
    coe_gassnerCocycleGL, gassnerCocycle_sigma, coe_burauDiagGauge, KnotTheory.burau_sigma,
    KnotTheory.coe_burauGL]
  have hpow : ∀ m : ℕ, ((t₀⁻¹ : Rˣ) : R) ^ m * (t₀ : R) ^ m = 1 := fun m ↦ by
    rw [← mul_pow, Units.inv_mul, one_pow]
  refine Matrix.ext fun a c ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases eq_or_ne a (strand i) with rfl | ha₁
  · rcases eq_or_ne c (strand i) with rfl | hc₁
    · rw [gassnerGenMatrix_strand_strand, KnotTheory.burauMatrix_apply_strand_strand,
        mul_right_comm, hpow, one_mul]
    · rcases eq_or_ne c (strandSucc i) with rfl | hc₂
      · rw [gassnerGenMatrix_strand_strandSucc, KnotTheory.burauMatrix_apply_strand_strandSucc,
          mul_one, val_strand, val_strandSucc, pow_succ, ← mul_assoc, hpow, one_mul]
      · rw [gassnerGenMatrix_apply_of_ne_col _ i (strand i) hc₁ hc₂, KnotTheory.burauMatrix_apply,
          KnotTheory.burauRow_apply]; simp [hc₁, hc₁.symm, hc₂]
  · rcases eq_or_ne a (strandSucc i) with rfl | ha₂
    · rcases eq_or_ne c (strand i) with rfl | hc₁
      · rw [gassnerGenMatrix_strandSucc_strand, KnotTheory.burauMatrix_apply_strandSucc_strand,
          val_strand, val_strandSucc, pow_succ]
        calc (((t₀⁻¹ : Rˣ) : R) ^ (i : ℕ) * (t₀⁻¹ : Rˣ)) * (t₀ : R) * (t₀ : R) ^ (i : ℕ)
          _ = (((t₀⁻¹ : Rˣ) : R) * (t₀ : R)) * (((t₀⁻¹ : Rˣ) : R) ^ (i : ℕ) * (t₀ : R) ^ (i : ℕ)) :=
              by ring
          _ = 1 := by rw [Units.inv_mul, hpow, one_mul]
      · rcases eq_or_ne c (strandSucc i) with rfl | hc₂
        · simp
        · rw [gassnerGenMatrix_apply_of_ne_col _ i (strandSucc i) hc₁ hc₂,
            KnotTheory.burauMatrix_apply, KnotTheory.burauRow_apply]; simp [hc₁, hc₂, hc₂.symm]
    · rw [gassnerGenMatrix_apply_of_ne_row _ i ha₁ ha₂,
        KnotTheory.burauMatrix_apply_of_ne _ i ha₁ ha₂]
      rcases eq_or_ne a c with rfl | hac
      · simp [hpow]
      · simp [hac]

/-- **Determinant of Uniform Gassner Matrices**: `det(G_{\underline{t₀}}(b)) = (-t₀)^{e(b)}`. -/
theorem det_uniformGassnerHom (n : ℕ) (t₀ : Rˣ) (b : BraidGroup n) :
    Matrix.GeneralLinearGroup.det (uniformGassnerHom n t₀ b) =
      (-t₀) ^ Multiplicative.toAdd (ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) b) := by
  have h := congrArg Matrix.GeneralLinearGroup.det
    (burauDiagGauge_inv_mul_uniformGassnerHom_mul n t₀ b)
  rw [map_mul, map_mul, map_inv, mul_comm (Matrix.GeneralLinearGroup.det (burauDiagGauge n t₀))⁻¹,
    mul_assoc, inv_mul_cancel, mul_one, KnotTheory.det_burau] at h; exact h

/-- **Specialization at `t = 1`**: `gassnerCocycle 1 b = Matrix.permMatrixHom (permHom n b)`. -/
@[simp, grind =] theorem gassnerCocycle_const_one {n : ℕ} (b : BraidGroup n) :
    gassnerCocycle (1 : Fin n → Rˣ) b = Matrix.permMatrixHom (R := R) (permHom n b) := by
  have h1 : burauDiagGauge n (1 : Rˣ) = 1 := by ext a c; simp [Matrix.diagonal_one]
  have h := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) R ↦ (g : Matrix (Fin n) (Fin n) R))
    (burauDiagGauge_inv_mul_uniformGassnerHom_mul n (1 : Rˣ) b)
  rw [h1, inv_one, one_mul, mul_one, KnotTheory.coe_burau_one_eq_permMatrix] at h; exact h

/-- **Triviality of `gassnerRep` at `t = 1`**: `gassnerRep n 1 = 1`. -/
@[simp, grind =] theorem gassnerRep_const_one (n : ℕ) : gassnerRep n (1 : Fin n → Rˣ) = 1 := by
  ext p a c
  rw [MonoidHom.one_apply, Units.val_one, coe_gassnerRep, gassnerCocycle_const_one,
    mem_pureSubgroup.mp p.2, map_one]

private lemma coloredSpecRingHom_snoc_mapDomain_castSucc {n : ℕ} (t : Fin n → Rˣ) (u : Rˣ)
    (x : MonoidAlgebra ℤ (FreeGroup (Fin n))) :
    coloredSpecRingHom (Fin.snoc t u)
        (MonoidAlgebra.mapDomainRingHom ℤ (FreeGroup.map Fin.castSucc) x) =
      coloredSpecRingHom t x := by
  change ((coloredSpecRingHom (Fin.snoc t u)).comp
    (MonoidAlgebra.mapDomainRingHom ℤ (FreeGroup.map Fin.castSucc))) x = coloredSpecRingHom t x
  refine RingHom.congr_fun (MonoidAlgebra.ringHom_ext (fun c ↦ by simp) (fun w ↦ ?_)) x
  simp only [RingHom.comp_apply, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single, coloredSpecRingHom_single, Int.cast_one, one_mul]
  congr 1
  suffices (coloredSpecGroupHom (Fin.snoc t u)).comp (FreeGroup.map Fin.castSucc) =
      coloredSpecGroupHom t from DFunLike.congr_fun this w
  ext k; simp

/-- **Strand Stabilization (Principal Block)**: adding an uncrossed last strand via `castSuccHom n`
with parameter `(t, u) = Fin.snoc t u` preserves the upper-left `n × n` Gassner block. -/
@[simp, grind =] theorem submatrix_gassnerCocycle_castSuccHom {n : ℕ} (t : Fin n → Rˣ) (u : Rˣ)
    (b : BraidGroup n) :
    (gassnerCocycle (Fin.snoc t u) (castSuccHom n b)).submatrix Fin.castSucc Fin.castSucc =
      gassnerCocycle t b := by
  ext a c
  rw [Matrix.submatrix_apply, gassnerCocycle_apply, ← FreeGroup.map.of,
    artinRep_castSuccHom_map_castSucc, FreeGroup.foxGroupDeriv_castSucc_self,
    coloredSpecRingHom_snoc_mapDomain_castSucc, gassnerCocycle_apply]

/-- **Strand Stabilization (Last Column)**: the last column of
`gassnerCocycle (Fin.snoc t u) (castSuccHom n b)` is `Pi.single (Fin.last n) 1`. -/
@[simp, grind =] theorem col_gassnerCocycle_castSuccHom_last {n : ℕ} (t : Fin n → Rˣ) (u : Rˣ)
    (b : BraidGroup n) :
    (gassnerCocycle (Fin.snoc t u) (castSuccHom n b)).col (Fin.last n) =
      Pi.single (Fin.last n) 1 := by
  ext a
  rw [Matrix.col_apply, gassnerCocycle_apply, artinRep_castSuccHom_of_last,
    coloredSpecRingHom_foxGroupDeriv_of, Pi.single_apply]

/-- **Strand Stabilization (Bottom-Left Row)**: the last row vanishes on old strands
`c.castSucc`. -/
@[grind =] theorem gassnerCocycle_castSuccHom_last_castSucc {n : ℕ} (t : Fin n → Rˣ) (u : Rˣ)
    (b : BraidGroup n) (c : Fin n) :
    gassnerCocycle (Fin.snoc t u) (castSuccHom n b) (Fin.last n) c.castSucc = 0 := by
  rw [gassnerCocycle_apply, ← FreeGroup.map.of, artinRep_castSuccHom_map_castSucc,
    FreeGroup.foxGroupDeriv_castSucc_last, map_zero]

/-- Two-strand pure full twist `σ_0^2 ∈ pureSubgroup 2`. -/
def pureSigmaSqTwo : pureSubgroup 2 := ⟨sigma 0 ^ 2, sigma_sq_mem_pureSubgroup 0⟩

/-- Definitional unfolding of `pureSigmaSqTwo`. -/
lemma pureSigmaSqTwo_def : pureSigmaSqTwo = ⟨sigma 0 ^ 2, sigma_sq_mem_pureSubgroup 0⟩ := (rfl)

/-- Coercion of `pureSigmaSqTwo` to `BraidGroup 2` is `sigma 0 ^ 2`. -/
@[simp, grind =] theorem coe_pureSigmaSqTwo : (pureSigmaSqTwo : BraidGroup 2) = sigma 0 ^ 2 := (rfl)

/-- Explicit `2 × 2` Gassner matrix of the pure full twist `pureSigmaSqTwo` at `t : Fin 2 → Rˣ`. -/
theorem coe_gassnerRep_pureSigmaSqTwo (t : Fin 2 → Rˣ) :
    (gassnerRep 2 t pureSigmaSqTwo : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of ![![(1 - (t 1 : R)) * (1 - (t 0 : R)) + (t 1 : R), 1 - (t 1 : R)],
        ![(t 0 : R) * (1 - (t 0 : R)), (t 0 : R)]] := by
  rw [coe_gassnerRep, coe_pureSigmaSqTwo, sq, gassnerCocycle_mul, gassnerCocycle_sigma,
    gassnerCocycle_sigma, permHom_sigma]
  have hs0 : strand (n := 2) 0 = 0 := Fin.ext (by simp)
  have hs1 : strandSucc (n := 2) 0 = 1 := Fin.ext (by simp)
  have ht0 : transposition (n := 2) 0 0 = 1 := by rw [← hs0, transposition_apply_strand, hs1]
  have ht1 : transposition (n := 2) 0 1 = 0 := by rw [← hs1, transposition_apply_strandSucc, hs0]
  ext a c; rw [Matrix.mul_apply, Fin.sum_univ_two]
  refine Fin.cases ?_ (fun a' ↦ Fin.cases ?_ (fun d' ↦ absurd d'.isLt (by omega)) a') a <;>
    refine Fin.cases ?_ (fun c' ↦ Fin.cases ?_ (fun d' ↦ absurd d'.isLt (by omega)) c') c <;>
    simp [gassnerGenMatrix_apply, hs0, hs1, ht0, ht1]

/-- Over `ℚ` at parameters `(2, 3)`, the pure full twist `pureSigmaSqTwo` acts nontrivially. -/
theorem gassnerRep_two_pureSigmaSqTwo_ne_one :
    gassnerRep 2 ![Units.mk0 (2 : ℚ) (by norm_num), Units.mk0 (3 : ℚ) (by norm_num)]
      pureSigmaSqTwo ≠ 1 := by
  intro h
  have h01 := congrArg
    (fun g : Matrix.GeneralLinearGroup (Fin 2) ℚ ↦ (g : Matrix (Fin 2) (Fin 2) ℚ) 0 1) h
  rw [coe_gassnerRep_pureSigmaSqTwo, Units.val_one] at h01
  norm_num [Matrix.one_apply] at h01

/-- Over `ℚ` at parameter `1`, the pure full twist `pureSigmaSqTwo` acts trivially. -/
theorem gassnerRep_two_const_one_pureSigmaSqTwo :
    gassnerRep 2 (1 : Fin 2 → ℚˣ) pureSigmaSqTwo = 1 := by simp

/-- Linear functional `x ↦ ∑ a, (t a - 1) * x a` associated to `gassnerCovector t`. -/
def gassnerCovectorLin {n : ℕ} (t : Fin n → R) : (Fin n → R) →ₗ[R] R :=
  dotProductBilin R R (gassnerCovector t)

/-- Definitional unfolding of `gassnerCovectorLin`. -/
lemma gassnerCovectorLin_def {n : ℕ} (t : Fin n → R) :
    gassnerCovectorLin t = dotProductBilin R R (gassnerCovector t) := (rfl)

/-- Coordinate evaluation of `gassnerCovectorLin t x`. -/
@[simp, grind =] theorem gassnerCovectorLin_apply {n : ℕ} (t : Fin n → R) (x : Fin n → R) :
    gassnerCovectorLin t x = ∑ a : Fin n, (t a - 1) * x a := by
  simp [gassnerCovectorLin_def, dotProduct]

/-- **Invariant Gassner Hyperplane** `W_Gass(n, t) = ker(x ↦ ∑ a, (t a - 1) * x a)`. -/
def reducedGassnerSpace {n : ℕ} (t : Fin n → R) : Submodule R (Fin n → R) :=
  LinearMap.ker (gassnerCovectorLin t)

/-- Definitional unfolding of `reducedGassnerSpace`. -/
lemma reducedGassnerSpace_def {n : ℕ} (t : Fin n → R) :
    reducedGassnerSpace t = LinearMap.ker (gassnerCovectorLin t) := (rfl)

/-- Membership characterization for `reducedGassnerSpace t`. -/
@[simp, grind =] theorem mem_reducedGassnerSpace_iff {n : ℕ} (t : Fin n → R) (x : Fin n → R) :
    x ∈ reducedGassnerSpace t ↔ ∑ a : Fin n, (t a - 1) * x a = 0 := by
  rw [reducedGassnerSpace_def, LinearMap.mem_ker, gassnerCovectorLin_apply]

/-- `reducedGassnerSpace` is invariant under `gassnerModuleRep n t p` for every pure braid `p`. -/
theorem reducedGassnerSpace_invariant (n : ℕ) (t : Fin n → Rˣ) (p : pureSubgroup n) :
    reducedGassnerSpace (fun k ↦ (t k : R)) ≤
      (reducedGassnerSpace (fun k ↦ (t k : R))).comap (gassnerModuleRep n t p) := by
  intro x hx; rw [Submodule.mem_comap]; rw [mem_reducedGassnerSpace_iff] at hx ⊢
  change gassnerCovector (fun k ↦ (t k : R)) ⬝ᵥ (gassnerCocycle t p.1 *ᵥ x) = 0
  rw [Matrix.dotProduct_mulVec, ← coe_gassnerRep, vecMul_gassnerRep]; exact hx

/-- **Reduced Gassner Subrepresentation** of `pureSubgroup n` on `reducedGassnerSpace`. -/
noncomputable def reducedGassnerSubrep (n : ℕ) (t : Fin n → Rˣ) :
    Representation R (pureSubgroup n) (reducedGassnerSpace (fun k ↦ (t k : R))) :=
  (gassnerModuleRep n t).subrepresentation (reducedGassnerSpace (fun k ↦ (t k : R)))
    (reducedGassnerSpace_invariant n t)

/-- Definitional unfolding of `reducedGassnerSubrep`. -/
lemma reducedGassnerSubrep_def (n : ℕ) (t : Fin n → Rˣ) :
    reducedGassnerSubrep n t =
      (gassnerModuleRep n t).subrepresentation (reducedGassnerSpace (fun k ↦ (t k : R)))
        (reducedGassnerSpace_invariant n t) := (rfl)

/-- Ambient-space evaluation of `reducedGassnerSubrep n t p x`. -/
@[simp, grind =] theorem coe_reducedGassnerSubrep_apply (n : ℕ) (t : Fin n → Rˣ)
    (p : pureSubgroup n) (x : reducedGassnerSpace (fun k ↦ (t k : R))) :
    (reducedGassnerSubrep n t p x : Fin n → R) = gassnerCocycle t p.1 *ᵥ x.1 := by
  rw [reducedGassnerSubrep_def, Representation.subrepresentation_apply]
  exact gassnerModuleRep_apply n t p x.1

/-- Explicit `R`-linear coordinate equivalence `(Fin m → R) ≃ₗ[R] reducedGassnerSpace t` on
`m + 1` strands whenever `IsUnit (t 0 - 1)`, inverse to tail projection `Fin.tail`. -/
noncomputable def reducedGassnerSpaceEquiv {m : ℕ} (t : Fin (m + 1) → R)
    (hu : IsUnit (t 0 - 1)) : (Fin m → R) ≃ₗ[R] reducedGassnerSpace t where
  toFun x :=
    ⟨Fin.cons (-(((hu.unit⁻¹ : Rˣ) : R) * ∑ j : Fin m, (t j.succ - 1) * x j)) x, by
      rw [mem_reducedGassnerSpace_iff, Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
      have hinv : (t 0 - 1) * ((hu.unit⁻¹ : Rˣ) : R) = 1 := by
        conv_lhs => lhs; rw [← hu.unit_spec]
        exact Units.mul_inv hu.unit
      rw [mul_neg, ← mul_assoc, hinv, one_mul, neg_add_cancel]⟩
  invFun y := Fin.tail y.1
  left_inv x := by funext j; simp
  right_inv y := by
    apply Subtype.ext; funext i; refine Fin.cases ?_ (fun j ↦ by simp [Fin.tail]) i
    have hy := (mem_reducedGassnerSpace_iff t y.1).mp y.2; rw [Fin.sum_univ_succ] at hy
    have hinv' : ((hu.unit⁻¹ : Rˣ) : R) * (t 0 - 1) = 1 := by
      conv_lhs => rhs; rw [← hu.unit_spec]
      exact Units.inv_mul hu.unit
    have hmul := congrArg (fun r : R ↦ ((hu.unit⁻¹ : Rˣ) : R) * r) hy
    rw [mul_add, ← mul_assoc, hinv', one_mul, mul_zero] at hmul
    simpa [Fin.tail] using (eq_neg_of_add_eq_zero_left hmul).symm
  map_add' x y := by
    apply Subtype.ext; funext i; refine Fin.cases ?_ (fun j ↦ by simp) i
    simp only [Fin.cons_zero, Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    apply Subtype.ext; funext i; refine Fin.cases ?_ (fun j ↦ by simp) i
    simp only [Fin.cons_zero, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    have hsum : (∑ j : Fin m, (t j.succ - 1) * (c * x j)) =
        c * ∑ j : Fin m, (t j.succ - 1) * x j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]; ring

/-- Ambient vector formula for `reducedGassnerSpaceEquiv t hu x`. -/
@[simp, grind =] theorem reducedGassnerSpaceEquiv_apply_coe {m : ℕ} (t : Fin (m + 1) → R)
    (hu : IsUnit (t 0 - 1)) (x : Fin m → R) :
    (reducedGassnerSpaceEquiv t hu x : Fin (m + 1) → R) =
      Fin.cons (-(((hu.unit⁻¹ : Rˣ) : R) * ∑ j : Fin m, (t j.succ - 1) * x j)) x := (rfl)

/-- Inverse of `reducedGassnerSpaceEquiv t hu` drops the initial coordinate via `Fin.tail`. -/
@[simp, grind =] theorem reducedGassnerSpaceEquiv_symm_apply {m : ℕ} (t : Fin (m + 1) → R)
    (hu : IsUnit (t 0 - 1)) (y : reducedGassnerSpace t) :
    (reducedGassnerSpaceEquiv t hu).symm y = Fin.tail y.1 := (rfl)

/-- Over `ℚ` on `3` strands at `![2, 3, 5]`, `reducedGassnerSpace` contains the nonzero vector
`![-2, 1, 0]`. -/
theorem exists_nontrivial_mem_reducedGassnerSpace :
    ∃ x : Fin 3 → ℚ, x ≠ 0 ∧ x ∈ reducedGassnerSpace ![2, 3, 5] := by
  refine ⟨![-2, 1, 0], fun h ↦ by have h1 := congrFun h 1; norm_num at h1, ?_⟩
  rw [mem_reducedGassnerSpace_iff, Fin.sum_univ_three]
  norm_num

/-- Over `ℚ` on `3` strands at `![2, 3, 5]`, the basis vector `Pi.single 0 1` lies outside
`reducedGassnerSpace ![2, 3, 5]`. -/
theorem exists_not_mem_reducedGassnerSpace :
    ∃ x : Fin 3 → ℚ, x ∉ reducedGassnerSpace ![2, 3, 5] := by
  refine ⟨Pi.single 0 1, ?_⟩
  rw [mem_reducedGassnerSpace_iff, Fin.sum_univ_three]
  norm_num

end BurauGaugeAndReduced

end TauCeti.BraidGroup
