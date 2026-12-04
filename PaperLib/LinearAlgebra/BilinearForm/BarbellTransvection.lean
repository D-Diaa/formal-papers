module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Transvection.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Isometry

import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Rank-Two Barbell Transvections and Cyclic Cover Shifts

Coordinate-free theory of rank-two alternating ("barbell") transvections on `R`-modules over a
commutative ring, direct-sum splitting obstructions, left-shift group modules, and cyclic-cover
pairing obstructions excluding symmetric pair vectors from meridian spans.

## Main declarations

- `LinearMap.IsCuffOrthogonal`, `LinearMap.barbellTubingMap`,
  `LinearMap.barbellTransvectionEquiv`, `LinearMap.barbellTransvectionHom`,
  `LinearMap.barbellTransvectionIntHom`, `LinearMap.det_barbellTransvectionEquiv`: cuff-orthogonal
  pairs, rank-two barbell transvections `x ↦ x + φ₂ x • c₁ - φ₁ x • c₂`, one-parameter subgroup
  laws, rank-one factorization, and determinant `1`.
- `LinearMap.barbellTransvection_isometry_of_isSymm`,
  `LinearMap.barbellTransvectionEquiv_mem_isometryGroup`,
  `LinearMap.barbellTransvectionEquiv_mem_specialIsometryGroup`: symmetric bilinear form isometry.
- `LinearMap.apply_inl_not_mem_range_inl_of_snd_ne_zero`,
  `LinearMap.ne_prodCongr_of_snd_apply_inl_ne_zero`,
  `LinearMap.barbellTransvectionEquiv_apply_inl_not_mem_range_inl`,
  `LinearMap.barbellTransvectionEquiv_ne_prodCongr_of_inl`: direct-sum splitting obstructions.
- `LinearMap.not_mem_span_singleton_of_dual_pair`, `Finsupp.shiftLeftEquiv`,
  `Finsupp.shiftLeftHom`, `Finsupp.barbellShiftVec`, `Finsupp.barbellShiftCombo`,
  `Finsupp.barbellShiftEquiv`: left-shift group action and barbell-shifted vector independence.
- `Finsupp.cyclicPairVec`, `Finsupp.cyclicPairVec_not_mem_span_meridian`,
  `Finsupp.cyclicPairVec_add_not_mem_span_meridian`,
  `Finsupp.cyclicPairVec_sub_not_mem_span_meridian`, `Finsupp.support_cyclicPairVec`,
  `Finsupp.support_cyclicPairVec_add`, `Finsupp.cyclicPairVec_two_mul_eq_zero_of_charTwo`:
  cyclic symmetric pair vectors, meridian span exclusion, support detection, and char-`2` sharpness.
- `LinearMap.stdSplitSymmFinFour`, `LinearMap.barbellWitnessFinFour`,
  `LinearMap.barbellWitnessProdFinTwo`: `[Nontrivial R]` and `[CharZero R]` witnesses. -/

@[expose] public section

namespace LinearMap

open Module Submodule

section BarbellTransvection

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']

/-- Vectors `c₁, c₂ : M` and duals `φ₁, φ₂ : Module.Dual R M` are *cuff-orthogonal* when both
functionals annihilate both vectors. -/
def IsCuffOrthogonal (c₁ c₂ : M) (φ₁ φ₂ : Module.Dual R M) : Prop :=
  φ₁ c₁ = 0 ∧ φ₁ c₂ = 0 ∧ φ₂ c₁ = 0 ∧ φ₂ c₂ = 0

@[simp, grind =] theorem isCuffOrthogonal_iff (c₁ c₂ : M) (φ₁ φ₂ : Module.Dual R M) :
    IsCuffOrthogonal c₁ c₂ φ₁ φ₂ ↔ φ₁ c₁ = 0 ∧ φ₁ c₂ = 0 ∧ φ₂ c₁ = 0 ∧ φ₂ c₂ = 0 := Iff.rfl

/-- Scaling both dual functionals preserves `IsCuffOrthogonal`. -/
theorem IsCuffOrthogonal.smul {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) (a : R) :
    IsCuffOrthogonal c₁ c₂ (a • φ₁) (a • φ₂) := by simp [h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- Negating both dual functionals preserves `IsCuffOrthogonal`. -/
theorem IsCuffOrthogonal.neg {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) : IsCuffOrthogonal c₁ c₂ (-φ₁) (-φ₂) := by
  simp [h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- Adding cuff-orthogonal functional pairs on the same vectors preserves `IsCuffOrthogonal`. -/
theorem IsCuffOrthogonal.add {c₁ c₂ : M} {φ₁ φ₂ ψ₁ ψ₂ : Module.Dual R M}
    (hφ : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) (hψ : IsCuffOrthogonal c₁ c₂ ψ₁ ψ₂) :
    IsCuffOrthogonal c₁ c₂ (φ₁ + ψ₁) (φ₂ + ψ₂) := by
  simp [hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2, hψ.1, hψ.2.1, hψ.2.2.1, hψ.2.2.2]

/-- Swapping `(c₁, φ₁)` and `(c₂, φ₂)` preserves `IsCuffOrthogonal`. -/
theorem IsCuffOrthogonal.swap {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) : IsCuffOrthogonal c₂ c₁ φ₂ φ₁ :=
  ⟨h.2.2.2, h.2.2.1, h.2.1, h.1⟩

/-- Transporting a cuff-orthogonal pair along a linear equivalence `e : M ≃ₗ[R] M'`. -/
theorem IsCuffOrthogonal.congr {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) (e : M ≃ₗ[R] M') :
    IsCuffOrthogonal (e c₁) (e c₂) (φ₁.comp (e.symm : M' →ₗ[R] M))
      (φ₂.comp (e.symm : M' →ₗ[R] M)) := by simp [h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- The rank-two alternating ("barbell tubing") endomorphism `x ↦ x + φ₂ x • c₁ - φ₁ x • c₂`. -/
def barbellTubingMap (c₁ c₂ : M) (φ₁ φ₂ : Module.Dual R M) : M →ₗ[R] M :=
  LinearMap.id + φ₂.smulRight c₁ - φ₁.smulRight c₂

theorem barbellTubingMap_def (c₁ c₂ : M) (φ₁ φ₂ : Module.Dual R M) :
    barbellTubingMap c₁ c₂ φ₁ φ₂ = LinearMap.id + φ₂.smulRight c₁ - φ₁.smulRight c₂ := rfl

@[simp, grind =] theorem barbellTubingMap_apply (c₁ c₂ : M) (φ₁ φ₂ : Module.Dual R M) (x : M) :
    barbellTubingMap c₁ c₂ φ₁ φ₂ x = x + φ₂ x • c₁ - φ₁ x • c₂ := rfl

@[simp, grind =] theorem barbellTubingMap_zero_right (c₁ c₂ : M) :
    barbellTubingMap (R := R) c₁ c₂ 0 0 = LinearMap.id := by ext x; simp

@[simp, grind =] theorem barbellTubingMap_zero_left (φ₁ φ₂ : Module.Dual R M) :
    barbellTubingMap (0 : M) (0 : M) φ₁ φ₂ = LinearMap.id := by ext x; simp

/-- A cuff-orthogonal barbell tubing map fixes `c₁`. -/
theorem barbellTubingMap_apply_left {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) : barbellTubingMap c₁ c₂ φ₁ φ₂ c₁ = c₁ := by
  simp [h.1, h.2.2.1]

/-- A cuff-orthogonal barbell tubing map fixes `c₂`. -/
theorem barbellTubingMap_apply_right {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) : barbellTubingMap c₁ c₂ φ₁ φ₂ c₂ = c₂ := by
  simp [h.2.1, h.2.2.2]

/-- Under cuff-orthogonality, `φ₁` is invariant under `barbellTubingMap`. -/
theorem barbellTubingMap_dual_left {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) (x : M) :
    φ₁ (barbellTubingMap c₁ c₂ φ₁ φ₂ x) = φ₁ x := by simp [h.1, h.2.1]

/-- Under cuff-orthogonality, `φ₂` is invariant under `barbellTubingMap`. -/
theorem barbellTubingMap_dual_right {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) (x : M) :
    φ₂ (barbellTubingMap c₁ c₂ φ₁ φ₂ x) = φ₂ x := by simp [h.2.2.1, h.2.2.2]

/-- Composing barbell tubing maps on the same vectors adds their dual functionals whenever the
outer pair is cuff-orthogonal. -/
theorem barbellTubingMap_comp_barbellTubingMap {c₁ c₂ : M}
    {φ₁ φ₂ ψ₁ ψ₂ : Module.Dual R M} (hφ : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) :
    (barbellTubingMap c₁ c₂ φ₁ φ₂).comp (barbellTubingMap c₁ c₂ ψ₁ ψ₂) =
      barbellTubingMap c₁ c₂ (φ₁ + ψ₁) (φ₂ + ψ₂) := by
  ext x; rw [comp_apply, barbellTubingMap_apply, barbellTubingMap_apply, barbellTubingMap_apply]
  simp only [map_sub, map_add, map_smul, LinearMap.add_apply, hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2,
    smul_zero, add_zero, sub_zero, add_smul]; abel

/-- Under cuff-orthogonality, `barbellTubingMap - id` is square-zero. -/
theorem barbellTubingMap_sub_id_comp_self {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) :
    (barbellTubingMap c₁ c₂ φ₁ φ₂ - LinearMap.id).comp
      (barbellTubingMap c₁ c₂ φ₁ φ₂ - LinearMap.id) = 0 := by
  ext x; simp [h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- For a cuff-orthogonal pair `(c₁, c₂; φ₁, φ₂)`, `barbellTransvectionEquiv h` is the `R`-linear
automorphism `x ↦ x + φ₂ x • c₁ - φ₁ x • c₂` with inverse `barbellTubingMap c₁ c₂ (-φ₁) (-φ₂)`. -/
def barbellTransvectionEquiv {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) : M ≃ₗ[R] M :=
  LinearEquiv.ofLinearMap (barbellTubingMap c₁ c₂ φ₁ φ₂) (barbellTubingMap c₁ c₂ (-φ₁) (-φ₂))
    (by rw [barbellTubingMap_comp_barbellTubingMap h, add_neg_cancel, add_neg_cancel,
      barbellTubingMap_zero_right])
    (by rw [barbellTubingMap_comp_barbellTubingMap h.neg, neg_add_cancel, neg_add_cancel,
      barbellTubingMap_zero_right])

@[simp, grind =] theorem toLinearMap_barbellTransvectionEquiv {c₁ c₂ : M}
    {φ₁ φ₂ : Module.Dual R M} (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) :
    (barbellTransvectionEquiv h : M →ₗ[R] M) = barbellTubingMap c₁ c₂ φ₁ φ₂ := rfl

@[simp, grind =] theorem barbellTransvectionEquiv_apply {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) (x : M) :
    barbellTransvectionEquiv h x = x + φ₂ x • c₁ - φ₁ x • c₂ := rfl

@[simp, grind =] theorem barbellTransvectionEquiv_symm_apply {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) (x : M) :
    (barbellTransvectionEquiv h).symm x = x - φ₂ x • c₁ + φ₁ x • c₂ := by
  change x + (-φ₂) x • c₁ - (-φ₁) x • c₂ = x - φ₂ x • c₁ + φ₁ x • c₂
  simp only [LinearMap.neg_apply, neg_smul]; abel

theorem barbellTransvectionEquiv_symm {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) :
    (barbellTransvectionEquiv h).symm = barbellTransvectionEquiv h.neg := by
  ext x; simp [sub_eq_add_neg]

@[simp, grind =] theorem barbellTransvectionEquiv_inv {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) :
    (barbellTransvectionEquiv h)⁻¹ = barbellTransvectionEquiv h.neg :=
  barbellTransvectionEquiv_symm h

theorem barbellTransvectionEquiv_apply_left {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) : barbellTransvectionEquiv h c₁ = c₁ :=
  barbellTubingMap_apply_left h

theorem barbellTransvectionEquiv_apply_right {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) : barbellTransvectionEquiv h c₂ = c₂ :=
  barbellTubingMap_apply_right h

@[simp] theorem barbellTransvectionEquiv_mul {c₁ c₂ : M} {φ₁ φ₂ ψ₁ ψ₂ : Module.Dual R M}
    (hφ : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) (hψ : IsCuffOrthogonal c₁ c₂ ψ₁ ψ₂) :
    barbellTransvectionEquiv hφ * barbellTransvectionEquiv hψ =
      barbellTransvectionEquiv (hφ.add hψ) := by
  rw [← LinearEquiv.toLinearMap_inj]; exact barbellTubingMap_comp_barbellTubingMap hφ

theorem barbellTransvectionEquiv_smul_zero {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) : barbellTransvectionEquiv (h.smul (0 : R)) = 1 := by
  ext x; simp

/-- Multiplying two scaled barbell transvections adds their scalar parameters. -/
theorem barbellTransvectionEquiv_smul_mul {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) (a b : R) :
    barbellTransvectionEquiv (h.smul a) * barbellTransvectionEquiv (h.smul b) =
      barbellTransvectionEquiv (h.smul (a + b)) := by
  rw [barbellTransvectionEquiv_mul]; ext x
  simp only [barbellTransvectionEquiv_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, add_mul]

/-- Natural-number powers of `barbellTransvectionEquiv h` scale its duals by `(n : R)`. -/
theorem barbellTransvectionEquiv_pow {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) (n : ℕ) :
    (barbellTransvectionEquiv h) ^ n = barbellTransvectionEquiv (h.smul (n : R)) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    rw [pow_succ, ih]
    have h1 : barbellTransvectionEquiv h = barbellTransvectionEquiv (h.smul (1 : R)) := by
      ext x; simp
    rw [h1, barbellTransvectionEquiv_smul_mul h]; ext x; simp

@[simp] theorem barbellTransvectionEquiv_pow_apply {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) (n : ℕ) (x : M) :
    ((barbellTransvectionEquiv h) ^ n) x = x + ((n : R) * φ₂ x) • c₁ - ((n : R) * φ₁ x) • c₂ := by
  rw [barbellTransvectionEquiv_pow]; simp

/-- Integer powers of `barbellTransvectionEquiv h` scale its duals by `(k : R)`. -/
theorem barbellTransvectionEquiv_zpow {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) (k : ℤ) :
    (barbellTransvectionEquiv h) ^ k = barbellTransvectionEquiv (h.smul (k : R)) := by
  cases k with
  | ofNat n => simp [barbellTransvectionEquiv_pow]
  | negSucc n =>
    rw [zpow_negSucc, barbellTransvectionEquiv_pow, barbellTransvectionEquiv_inv]
    ext x; rw [barbellTransvectionEquiv_apply, barbellTransvectionEquiv_apply]
    simp only [LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, Int.cast_negSucc,
      Nat.cast_add, Nat.cast_one, neg_mul]

@[simp] theorem barbellTransvectionEquiv_zpow_apply {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) (k : ℤ) (x : M) :
    ((barbellTransvectionEquiv h) ^ k) x = x + ((k : R) * φ₂ x) • c₁ - ((k : R) * φ₁ x) • c₂ := by
  rw [barbellTransvectionEquiv_zpow]; simp

/-- One-parameter additive subgroup homomorphism `Multiplicative R →* (M ≃ₗ[R] M)`. -/
def barbellTransvectionHom {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) : Multiplicative R →* (M ≃ₗ[R] M) where
  toFun a := barbellTransvectionEquiv (h.smul (Multiplicative.toAdd a))
  map_one' := barbellTransvectionEquiv_smul_zero h
  map_mul' _ _ := (barbellTransvectionEquiv_smul_mul h _ _).symm

@[simp, grind =] theorem barbellTransvectionHom_apply {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) (a : Multiplicative R) :
    barbellTransvectionHom h a = barbellTransvectionEquiv (h.smul (Multiplicative.toAdd a)) := rfl

/-- Integer one-parameter subgroup homomorphism `Multiplicative ℤ →* (M ≃ₗ[R] M)`. -/
def barbellTransvectionIntHom {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) : Multiplicative ℤ →* (M ≃ₗ[R] M) where
  toFun k := (barbellTransvectionEquiv h) ^ (Multiplicative.toAdd k)
  map_one' := by simp
  map_mul' k ℓ := by simp [zpow_add]

@[simp, grind =] theorem barbellTransvectionIntHom_apply {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) (k : Multiplicative ℤ) :
    barbellTransvectionIntHom h k = (barbellTransvectionEquiv h) ^ (Multiplicative.toAdd k) := rfl

/-- Factorization of a rank-two barbell transvection into two commuting rank-one transvections. -/
theorem barbellTransvectionEquiv_eq_mul_transvection {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) :
    barbellTransvectionEquiv h =
      LinearEquiv.transvection (f := -φ₁) (v := c₂) (by simp [h.2.1]) *
        LinearEquiv.transvection (f := φ₂) (v := c₁) h.2.2.1 := by
  ext x
  rw [barbellTransvectionEquiv_apply, mul_apply_eq_comp, LinearEquiv.transvection.apply,
    LinearEquiv.transvection.apply]
  simp only [LinearMap.neg_apply, map_add, map_smul, smul_eq_mul, h.1, neg_zero, mul_zero,
    add_zero, neg_smul, sub_eq_add_neg]

/-- Every rank-two barbell transvection has determinant `1`. -/
@[simp, grind =] theorem det_barbellTransvectionEquiv {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) : LinearEquiv.det (barbellTransvectionEquiv h) = 1 := by
  rw [barbellTransvectionEquiv_eq_mul_transvection h, map_mul,
    LinearEquiv.transvection.det_eq_one, LinearEquiv.transvection.det_eq_one, mul_one]

/-- Conjugating a rank-two barbell transvection by `e : M ≃ₗ[R] M'` transports the pair. -/
theorem autCongr_barbellTransvectionEquiv {c₁ c₂ : M} {φ₁ φ₂ : Module.Dual R M}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) (e : M ≃ₗ[R] M') :
    LinearEquiv.autCongr e (barbellTransvectionEquiv h) =
      barbellTransvectionEquiv (h.congr e) := by ext y; simp [LinearEquiv.autCongr_apply_apply]

end BarbellTransvection

section SymmetricIsometry

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Mutually orthogonal isotropic vectors of a symmetric bilinear form `B` form a cuff-orthogonal
pair with duals `B c₁` and `B c₂`. -/
theorem isCuffOrthogonal_of_isSymm {B : LinearMap.BilinForm R M} (hB : B.IsSymm)
    {c₁ c₂ : M} (hc : B c₁ c₁ = 0 ∧ B c₁ c₂ = 0 ∧ B c₂ c₂ = 0) :
    IsCuffOrthogonal c₁ c₂ (B c₁) (B c₂) :=
  ⟨hc.1, hc.2.1, (hB.eq c₁ c₂).symm.trans hc.2.1, hc.2.2⟩

/-- For a symmetric bilinear form `B` and mutually orthogonal isotropic vectors `c₁, c₂`, the
associated rank-two barbell transvection preserves `B`. -/
theorem barbellTransvection_isometry_of_isSymm {B : LinearMap.BilinForm R M} (hB : B.IsSymm)
    {c₁ c₂ : M} (hc : B c₁ c₁ = 0 ∧ B c₁ c₂ = 0 ∧ B c₂ c₂ = 0) (x y : M) :
    B (barbellTransvectionEquiv (isCuffOrthogonal_of_isSymm hB hc) x)
      (barbellTransvectionEquiv (isCuffOrthogonal_of_isSymm hB hc) y) = B x y := by
  have hc21 : B c₂ c₁ = 0 := (hB.eq c₁ c₂).symm.trans hc.2.1
  rw [barbellTransvectionEquiv_apply, barbellTransvectionEquiv_apply]
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hc.1, hc.2.1, hc21, hc.2.2, mul_zero, add_zero, sub_zero]
  rw [hB.eq x c₁, hB.eq x c₂]; ring

/-- A symmetric-form rank-two barbell transvection belongs to `B.isometryGroup`. -/
theorem barbellTransvectionEquiv_mem_isometryGroup {B : LinearMap.BilinForm R M} (hB : B.IsSymm)
    {c₁ c₂ : M} (hc : B c₁ c₁ = 0 ∧ B c₁ c₂ = 0 ∧ B c₂ c₂ = 0) :
    barbellTransvectionEquiv (isCuffOrthogonal_of_isSymm hB hc) ∈ B.isometryGroup :=
  B.mem_isometryGroup_iff.mpr (barbellTransvection_isometry_of_isSymm hB hc)

/-- A symmetric-form rank-two barbell transvection belongs to `B.specialIsometryGroup`. -/
theorem barbellTransvectionEquiv_mem_specialIsometryGroup {B : LinearMap.BilinForm R M}
    (hB : B.IsSymm) {c₁ c₂ : M} (hc : B c₁ c₁ = 0 ∧ B c₁ c₂ = 0 ∧ B c₂ c₂ = 0) :
    barbellTransvectionEquiv (isCuffOrthogonal_of_isSymm hB hc) ∈ B.specialIsometryGroup :=
  B.mem_specialIsometryGroup_iff.mpr
    ⟨barbellTransvectionEquiv_mem_isometryGroup hB hc, det_barbellTransvectionEquiv _⟩

/-- Every integer power of a symmetric-form barbell transvection belongs to `B.isometryGroup`. -/
theorem barbellTransvectionEquiv_zpow_mem_isometryGroup {B : LinearMap.BilinForm R M}
    (hB : B.IsSymm) {c₁ c₂ : M} (hc : B c₁ c₁ = 0 ∧ B c₁ c₂ = 0 ∧ B c₂ c₂ = 0) (k : ℤ) :
    (barbellTransvectionEquiv (isCuffOrthogonal_of_isSymm hB hc)) ^ k ∈ B.isometryGroup :=
  zpow_mem (barbellTransvectionEquiv_mem_isometryGroup hB hc) k

end SymmetricIsometry

section SplittingObstruction

variable {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂]

/-- If `(f (x, 0)).2 ≠ 0`, then `f (x, 0) ∉ LinearMap.range (LinearMap.inl R M₁ M₂)`. -/
theorem apply_inl_not_mem_range_inl_of_snd_ne_zero (f : (M₁ × M₂) →ₗ[R] (M₁ × M₂)) {x : M₁}
    (h : (f (x, 0)).2 ≠ 0) : f (x, 0) ∉ LinearMap.range (LinearMap.inl R M₁ M₂) := by
  rintro ⟨y, hy⟩; exact h (by simpa using (congrArg Prod.snd hy).symm)

/-- If `(f (x, 0)).2 ≠ 0`, then `f ≠ e₁.prodCongr e₂` for all `e₁, e₂`. -/
theorem ne_prodCongr_of_snd_apply_inl_ne_zero (f : (M₁ × M₂) ≃ₗ[R] (M₁ × M₂)) {x : M₁}
    (h : (f (x, 0)).2 ≠ 0) (e₁ : M₁ ≃ₗ[R] M₁) (e₂ : M₂ ≃ₗ[R] M₂) : f ≠ e₁.prodCongr e₂ := by
  intro hf; exact h (by simpa using congrArg Prod.snd (DFunLike.congr_fun hf (x, 0)))

/-- If `(f (0, y)).1 ≠ 0`, then `f (0, y) ∉ LinearMap.range (LinearMap.inr R M₁ M₂)`. -/
theorem apply_inr_not_mem_range_inr_of_fst_ne_zero (f : (M₁ × M₂) →ₗ[R] (M₁ × M₂)) {y : M₂}
    (h : (f (0, y)).1 ≠ 0) : f (0, y) ∉ LinearMap.range (LinearMap.inr R M₁ M₂) := by
  rintro ⟨z, hz⟩; exact h (by simpa using (congrArg Prod.fst hz).symm)

/-- If `(f (0, y)).1 ≠ 0`, then `f ≠ e₁.prodCongr e₂` for all `e₁, e₂`. -/
theorem ne_prodCongr_of_fst_apply_inr_ne_zero (f : (M₁ × M₂) ≃ₗ[R] (M₁ × M₂)) {y : M₂}
    (h : (f (0, y)).1 ≠ 0) (e₁ : M₁ ≃ₗ[R] M₁) (e₂ : M₂ ≃ₗ[R] M₂) : f ≠ e₁.prodCongr e₂ := by
  intro hf; exact h (by simpa using congrArg Prod.fst (DFunLike.congr_fun hf (0, y)))

/-- Splitting obstruction for `barbellTransvectionEquiv` on `(x, 0)`. -/
theorem barbellTransvectionEquiv_apply_inl_not_mem_range_inl
    {c₁ c₂ : M₁ × M₂} {φ₁ φ₂ : Module.Dual R (M₁ × M₂)}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) {x : M₁}
    (hx : φ₂ (x, 0) • c₁.2 - φ₁ (x, 0) • c₂.2 ≠ 0) :
    barbellTransvectionEquiv h (x, 0) ∉ LinearMap.range (LinearMap.inl R M₁ M₂) :=
  apply_inl_not_mem_range_inl_of_snd_ne_zero (barbellTransvectionEquiv h).toLinearMap (by
    simpa [barbellTransvectionEquiv_apply] using hx)

/-- A rank-two barbell transvection with nonzero cross-summand image on `(x, 0)` does not split.
-/
theorem barbellTransvectionEquiv_ne_prodCongr_of_inl
    {c₁ c₂ : M₁ × M₂} {φ₁ φ₂ : Module.Dual R (M₁ × M₂)}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) {x : M₁}
    (hx : φ₂ (x, 0) • c₁.2 - φ₁ (x, 0) • c₂.2 ≠ 0)
    (e₁ : M₁ ≃ₗ[R] M₁) (e₂ : M₂ ≃ₗ[R] M₂) : barbellTransvectionEquiv h ≠ e₁.prodCongr e₂ :=
  ne_prodCongr_of_snd_apply_inl_ne_zero (barbellTransvectionEquiv h) (by
    simpa [barbellTransvectionEquiv_apply] using hx) e₁ e₂

/-- Splitting obstruction for integer powers of `barbellTransvectionEquiv` on `(0, y)`. -/
theorem barbellTransvectionEquiv_zpow_apply_inr_not_mem_range_inr
    {c₁ c₂ : M₁ × M₂} {φ₁ φ₂ : Module.Dual R (M₁ × M₂)}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) (k : ℤ) {y : M₂}
    (hy : ((k : R) * φ₂ (0, y)) • c₁.1 - ((k : R) * φ₁ (0, y)) • c₂.1 ≠ 0) :
    ((barbellTransvectionEquiv h) ^ k) (0, y) ∉ LinearMap.range (LinearMap.inr R M₁ M₂) :=
  apply_inr_not_mem_range_inr_of_fst_ne_zero ((barbellTransvectionEquiv h) ^ k).toLinearMap (by
    simpa [barbellTransvectionEquiv_zpow_apply] using hy)

/-- An integer power of `barbellTransvectionEquiv` with nonzero cross-summand image on `(0, y)`
does not split. -/
theorem barbellTransvectionEquiv_zpow_ne_prodCongr_of_inr
    {c₁ c₂ : M₁ × M₂} {φ₁ φ₂ : Module.Dual R (M₁ × M₂)}
    (h : IsCuffOrthogonal c₁ c₂ φ₁ φ₂) (k : ℤ) {y : M₂}
    (hy : ((k : R) * φ₂ (0, y)) • c₁.1 - ((k : R) * φ₁ (0, y)) • c₂.1 ≠ 0)
    (e₁ : M₁ ≃ₗ[R] M₁) (e₂ : M₂ ≃ₗ[R] M₂) : (barbellTransvectionEquiv h) ^ k ≠ e₁.prodCongr e₂ :=
  ne_prodCongr_of_fst_apply_inr_ne_zero ((barbellTransvectionEquiv h) ^ k) (by
    simpa [barbellTransvectionEquiv_zpow_apply] using hy) e₁ e₂

end SplittingObstruction

section DualSpanExclusion

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Abstract dual-pairing span exclusion: if `∀ c, c * φ₀ μ = 0 → c = 0`, `φ₀ v = 0`, and
`φ₁ v ≠ 0`, then `v ∉ Submodule.span R {μ}`. -/
theorem not_mem_span_singleton_of_dual_pair {μ v : V} (φ₀ φ₁ : Module.Dual R V)
    (hμ : ∀ c : R, c * φ₀ μ = 0 → c = 0) (hv₀ : φ₀ v = 0) (hv₁ : φ₁ v ≠ 0) :
    v ∉ Submodule.span R ({μ} : Set V) := by
  intro hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have hc : c = 0 := hμ c (by simpa [map_smul, smul_eq_mul] using hv₀)
  subst hc; simp at hv₁

/-- Normalized dual-pairing span exclusion when `φ₀ μ = 1`, `φ₀ v = 0`, and `φ₁ v ≠ 0`. -/
theorem not_mem_span_singleton_of_dual_eq_one {μ v : V} (φ₀ φ₁ : Module.Dual R V)
    (hμ : φ₀ μ = 1) (hv₀ : φ₀ v = 0) (hv₁ : φ₁ v ≠ 0) :
    v ∉ Submodule.span R ({μ} : Set V) :=
  not_mem_span_singleton_of_dual_pair φ₀ φ₁ (fun c hc ↦ by simpa [hμ] using hc) hv₀ hv₁

end DualSpanExclusion

end LinearMap

namespace Finsupp

section CyclicCoverShift

variable {R G : Type*} [CommRing R] [Group G]

/-- Left-shift `R`-linear automorphism of `G →₀ R` induced by left multiplication `h ↦ g * h`. -/
noncomputable def shiftLeftEquiv (g : G) : (G →₀ R) ≃ₗ[R] (G →₀ R) :=
  Finsupp.mapDomain.linearEquiv R R (Equiv.mulLeft g)

theorem shiftLeftEquiv_def (g : G) :
    shiftLeftEquiv (R := R) g = Finsupp.mapDomain.linearEquiv R R (Equiv.mulLeft g) := rfl

@[simp, grind =] theorem shiftLeftEquiv_apply_eval (g : G) (f : G →₀ R) (h : G) :
    shiftLeftEquiv g f h = f (g⁻¹ * h) :=
  Finsupp.mapDomain_equiv_apply (f := Equiv.mulLeft g) f h

@[simp, grind =] theorem shiftLeftEquiv_single (g h : G) (r : R) :
    shiftLeftEquiv g (Finsupp.single h r) = Finsupp.single (g * h) r := Finsupp.mapDomain_single

@[simp, grind =] theorem shiftLeftEquiv_one : shiftLeftEquiv (R := R) (1 : G) = 1 := by
  ext f h; simp

@[simp, grind =] theorem shiftLeftEquiv_symm (g : G) :
    (shiftLeftEquiv (R := R) g).symm = shiftLeftEquiv g⁻¹ := by
  ext f h
  rw [shiftLeftEquiv_def, Finsupp.mapDomain.linearEquiv_symm]
  change Finsupp.mapDomain (Equiv.mulLeft g).symm f h = shiftLeftEquiv g⁻¹ f h
  rw [Finsupp.mapDomain_equiv_apply (f := (Equiv.mulLeft g).symm) f h]; simp

@[simp, grind =] theorem shiftLeftEquiv_mul (g₁ g₂ : G) :
    shiftLeftEquiv (R := R) (g₁ * g₂) = shiftLeftEquiv g₁ * shiftLeftEquiv g₂ := by
  ext f h; simp [mul_assoc]

/-- Left-shift group representation `G →* ((G →₀ R) ≃ₗ[R] (G →₀ R))`. -/
noncomputable def shiftLeftHom : G →* ((G →₀ R) ≃ₗ[R] (G →₀ R)) where
  toFun := shiftLeftEquiv (R := R)
  map_one' := shiftLeftEquiv_one
  map_mul' := shiftLeftEquiv_mul

@[simp, grind =] theorem shiftLeftHom_apply (g : G) :
    shiftLeftHom (R := R) g = shiftLeftEquiv g := rfl

/-- The shifted generators `g ↦ shiftLeftEquiv g (Finsupp.single 1 1)` are `R`-linearly
independent in `G →₀ R`. -/
theorem linearIndependent_shiftLeft_single_one :
    LinearIndependent R (fun g : G ↦ shiftLeftEquiv g (Finsupp.single (1 : G) (1 : R))) := by
  simpa only [shiftLeftEquiv_single, mul_one] using
    (Finsupp.linearIndependent_single_one (ι := G) (R := R))

/-- Over any nontrivial commutative ring `R`, the shifted generators are pairwise distinct. -/
theorem shiftLeft_single_one_injective [Nontrivial R] :
    Function.Injective (fun g : G ↦ shiftLeftEquiv g (Finsupp.single (1 : G) (1 : R))) := by
  intro g₁ g₂ h
  have h1 := DFunLike.congr_fun h g₁
  simp only [shiftLeftEquiv_single, mul_one, Finsupp.single_eq_same] at h1
  by_contra hne; rw [Finsupp.single_eq_of_ne hne] at h1; exact one_ne_zero h1

/-- Barbell-shifted vector `(1, shiftLeftEquiv g (single 1 1), -shiftLeftEquiv g⁻¹ (single 1 1))`
in `R × (G →₀ R) × (G →₀ R)`. -/
noncomputable def barbellShiftVec (g : G) : R × (G →₀ R) × (G →₀ R) :=
  (1, shiftLeftEquiv g (Finsupp.single (1 : G) (1 : R)),
    -shiftLeftEquiv g⁻¹ (Finsupp.single (1 : G) (1 : R)))

@[simp, grind =] theorem barbellShiftVec_fst (g : G) : (barbellShiftVec (R := R) g).1 = 1 := rfl

@[simp, grind =] theorem barbellShiftVec_snd_fst (g : G) :
    (barbellShiftVec (R := R) g).2.1 = Finsupp.single g (1 : R) := by simp [barbellShiftVec]

@[simp, grind =] theorem barbellShiftVec_snd_snd (g : G) :
    (barbellShiftVec (R := R) g).2.2 = -Finsupp.single g⁻¹ (1 : R) := by simp [barbellShiftVec]

/-- The family `g ↦ barbellShiftVec g` in `R × (G →₀ R) × (G →₀ R)` is `R`-linearly independent.
-/
theorem linearIndependent_barbellShiftVec :
    LinearIndependent R (barbellShiftVec (R := R) (G := G)) := by
  let proj : R × (G →₀ R) × (G →₀ R) →ₗ[R] (G →₀ R) :=
    (LinearMap.fst R (G →₀ R) (G →₀ R)).comp (LinearMap.snd R R ((G →₀ R) × (G →₀ R)))
  refine LinearIndependent.of_comp proj ?_
  have hcomp : proj ∘ barbellShiftVec (R := R) (G := G) =
      fun g : G ↦ shiftLeftEquiv g (Finsupp.single (1 : G) (1 : R)) := by ext g h; simp [proj]
  rw [hcomp]; exact linearIndependent_shiftLeft_single_one

/-- Over any nontrivial commutative ring `R`, `barbellShiftVec` is injective. -/
theorem barbellShiftVec_injective [Nontrivial R] :
    Function.Injective (barbellShiftVec (R := R) (G := G)) := by
  intro g₁ g₂ h
  have h2 := congrArg (fun v : R × (G →₀ R) × (G →₀ R) ↦ v.2.1) h
  simp only [barbellShiftVec_snd_fst] at h2
  exact shiftLeft_single_one_injective (R := R) (by simpa using h2)

/-- Over any nontrivial commutative ring `R`, `barbellShiftVec g` avoids the first summand. -/
theorem barbellShiftVec_not_mem_range_inl [Nontrivial R] (g : G) :
    barbellShiftVec (R := R) g ∉
      LinearMap.range (LinearMap.inl R R ((G →₀ R) × (G →₀ R))) := by
  rintro ⟨r, hr⟩
  have h2 := congrArg (fun v : R × (G →₀ R) × (G →₀ R) ↦ v.2.1 g) hr; simp at h2

/-- Combined barbell-shifted vector `(1, a, -a.mapDomain (·⁻¹))` in `R × (G →₀ R) × (G →₀ R)`. -/
noncomputable def barbellShiftCombo (a : G →₀ R) : R × (G →₀ R) × (G →₀ R) :=
  (1, a, -Finsupp.mapDomain (·⁻¹) a)

@[simp, grind =] theorem barbellShiftCombo_fst (a : G →₀ R) : (barbellShiftCombo a).1 = 1 := rfl

@[simp, grind =] theorem barbellShiftCombo_snd_fst (a : G →₀ R) : (barbellShiftCombo a).2.1 = a :=
  rfl

@[simp, grind =] theorem barbellShiftCombo_snd_snd (a : G →₀ R) :
    (barbellShiftCombo a).2.2 = -Finsupp.mapDomain (·⁻¹) a := rfl

@[simp] theorem barbellShiftCombo_single_one (g : G) :
    barbellShiftCombo (Finsupp.single g (1 : R)) = barbellShiftVec g := by
  ext <;> simp [barbellShiftCombo, barbellShiftVec]

/-- Two combined barbell-shifted vectors agree iff their weight combinations agree. -/
theorem barbellShiftCombo_injective :
    Function.Injective (barbellShiftCombo (R := R) (G := G)) := fun _ _ h ↦
  congrArg (fun v : R × (G →₀ R) × (G →₀ R) ↦ v.2.1) h

/-- `barbellShiftCombo a` lies in the first summand `R × {0} × {0}` if and only if `a = 0`. -/
theorem barbellShiftCombo_mem_range_inl_iff (a : G →₀ R) :
    barbellShiftCombo a ∈ LinearMap.range (LinearMap.inl R R ((G →₀ R) × (G →₀ R))) ↔ a = 0 := by
  constructor
  · rintro ⟨r, hr⟩
    simpa using (congrArg (fun v : R × (G →₀ R) × (G →₀ R) ↦ v.2.1) hr).symm
  · rintro rfl; exact ⟨1, by ext <;> simp [barbellShiftCombo]⟩

/-- Lifted barbell transvection on `R × (G →₀ R) × (G →₀ R)` sending
`(r, u, v) ↦ (r, u + r • a, v - r • a.mapDomain (·⁻¹))`. -/
noncomputable def barbellShiftEquiv (a : G →₀ R) :
    (R × (G →₀ R) × (G →₀ R)) ≃ₗ[R] (R × (G →₀ R) × (G →₀ R)) :=
  LinearMap.barbellTransvectionEquiv
    (c₁ := (0, a, 0)) (c₂ := (0, 0, Finsupp.mapDomain (·⁻¹) a))
    (φ₁ := LinearMap.fst R R ((G →₀ R) × (G →₀ R)))
    (φ₂ := LinearMap.fst R R ((G →₀ R) × (G →₀ R))) (by simp)

@[simp, grind =] theorem barbellShiftEquiv_apply (a : G →₀ R) (r : R) (u v : G →₀ R) :
    barbellShiftEquiv a (r, u, v) = (r, u + r • a, v - r • Finsupp.mapDomain (·⁻¹) a) := by
  ext <;> simp [barbellShiftEquiv]

/-- Applying `barbellShiftEquiv a` to `(1, 0, 0)` yields `barbellShiftCombo a`. -/
theorem barbellShiftEquiv_apply_base (a : G →₀ R) :
    barbellShiftEquiv a (1, 0, 0) = barbellShiftCombo a := by ext <;> simp [barbellShiftCombo]

@[simp] theorem barbellShiftEquiv_mul (a b : G →₀ R) :
    barbellShiftEquiv a * barbellShiftEquiv b = barbellShiftEquiv (a + b) := by
  ext ⟨r, u, v⟩ <;> simp [mapDomain_add, smul_add] <;> abel

/-- For `a ≠ 0`, `barbellShiftEquiv a` does not split across `R × ((G →₀ R) × (G →₀ R))`. -/
theorem barbellShiftEquiv_ne_prodCongr {a : G →₀ R} (ha : a ≠ 0)
    (e₁ : R ≃ₗ[R] R) (e₂ : ((G →₀ R) × (G →₀ R)) ≃ₗ[R] ((G →₀ R) × (G →₀ R))) :
    barbellShiftEquiv a ≠ e₁.prodCongr e₂ :=
  LinearMap.ne_prodCongr_of_snd_apply_inl_ne_zero (barbellShiftEquiv a) (x := (1 : R)) (by
    intro h0
    have h1 : (barbellShiftEquiv a (1, 0, 0)).2.1 = 0 := congrArg Prod.fst h0
    exact ha (by simpa using h1)) e₁ e₂

end CyclicCoverShift

section CyclicPairVectors

variable {R : Type*} [CommRing R]

/-- Symmetric pair vector `Finsupp.single k 1 + Finsupp.single (-k) 1` in `ZMod m →₀ R`. -/
noncomputable def cyclicPairVec (m : ℕ) (k : ZMod m) : ZMod m →₀ R :=
  Finsupp.single k (1 : R) + Finsupp.single (-k) (1 : R)

theorem cyclicPairVec_def (m : ℕ) (k : ZMod m) :
    cyclicPairVec (R := R) m k = Finsupp.single k (1 : R) + Finsupp.single (-k) (1 : R) := rfl

@[simp, grind =] theorem cyclicPairVec_apply (m : ℕ) (k i : ZMod m) :
    cyclicPairVec (R := R) m k i =
      Finsupp.single k (1 : R) i + Finsupp.single (-k) (1 : R) i := rfl

@[simp] theorem cyclicPairVec_neg (m : ℕ) (k : ZMod m) :
    cyclicPairVec (R := R) m (-k) = cyclicPairVec m k := by simp [cyclicPairVec, add_comm]

/-- If `k ≠ 0` in `ZMod m`, then `cyclicPairVec m k` vanishes at `0`. -/
theorem cyclicPairVec_apply_zero_of_ne_zero {m : ℕ} {k : ZMod m} (hk : k ≠ 0) :
    cyclicPairVec (R := R) m k 0 = 0 := by
  have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
  simp [cyclicPairVec_apply, Finsupp.single_eq_of_ne hk.symm, Finsupp.single_eq_of_ne hnk.symm]

/-- If `2 * k ≠ 0` in `ZMod m`, then `cyclicPairVec m k` evaluates to `1` at `k`. -/
theorem cyclicPairVec_apply_self_of_two_mul_ne_zero {m : ℕ} {k : ZMod m} (hk : 2 * k ≠ 0) :
    cyclicPairVec (R := R) m k k = 1 := by
  have hne : k ≠ -k := fun h ↦ hk (by simpa [two_mul] using neg_eq_iff_add_eq_zero.mp h.symm)
  simp [cyclicPairVec_apply, Finsupp.single_eq_of_ne hne]

private lemma zmod_natCast_ne_zero_of_pos_lt {m n : ℕ} (hpos : 0 < n) (hlt : n < m) :
    (n : ZMod m) ≠ 0 := fun h ↦
  Nat.not_lt.mpr (Nat.le_of_dvd hpos ((ZMod.natCast_eq_zero_iff n m).mp h)) hlt

private lemma zmod_two_mul_natCast_ne_zero {m k : ℕ} (hk : 0 < k) (hkm : 2 * k < m) :
    (2 : ZMod m) * (k : ZMod m) ≠ 0 := by
  have hcast : (2 : ZMod m) * (k : ZMod m) = ((2 * k : ℕ) : ZMod m) := by push_cast; rfl
  rw [hcast]; exact zmod_natCast_ne_zero_of_pos_lt (by omega) hkm

private lemma zmod_natCast_ne_of_lt {m k ℓ : ℕ} (hkl : k ≠ ℓ) (hkm : k < m) (hℓm : ℓ < m) :
    (k : ZMod m) ≠ (ℓ : ZMod m) := by
  intro h; have : NeZero m := ⟨by omega⟩
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hkm, ZMod.val_natCast_of_lt hℓm] at hval; exact hkl hval

private lemma zmod_natCast_ne_neg_natCast {m k ℓ : ℕ} (hpos : 0 < k + ℓ) (hsum : k + ℓ < m) :
    (k : ZMod m) ≠ -(ℓ : ZMod m) := fun h ↦
  zmod_natCast_ne_zero_of_pos_lt hpos hsum (by push_cast; rw [h, neg_add_cancel])

/-- When `0 < k` and `2 * k < m`, `cyclicPairVec m k` vanishes at `0`. -/
theorem cyclicPairVec_natCast_apply_zero (m : ℕ) {k : ℕ} (hk : 0 < k) (hkm : 2 * k < m) :
    cyclicPairVec (R := R) m (k : ZMod m) 0 = 0 :=
  cyclicPairVec_apply_zero_of_ne_zero (zmod_natCast_ne_zero_of_pos_lt hk (by omega))

/-- When `0 < k` and `2 * k < m`, `cyclicPairVec m k` evaluates to `1` at `(k : ZMod m)`. -/
theorem cyclicPairVec_natCast_apply_self (m : ℕ) {k : ℕ} (hk : 0 < k) (hkm : 2 * k < m) :
    cyclicPairVec (R := R) m (k : ZMod m) (k : ZMod m) = 1 :=
  cyclicPairVec_apply_self_of_two_mul_ne_zero (zmod_two_mul_natCast_ne_zero hk hkm)

/-- Single-pair meridian span exclusion: if `0 < k` and `2 * k < m`, then `cyclicPairVec m k`
does not lie in the `R`-span of `Finsupp.single (0 : ZMod m) 1`. -/
theorem cyclicPairVec_not_mem_span_meridian [Nontrivial R] {m k : ℕ}
    (hk : 0 < k) (hkm : 2 * k < m) :
    cyclicPairVec (R := R) m (k : ZMod m) ∉
      Submodule.span R ({Finsupp.single (0 : ZMod m) (1 : R)} : Set (ZMod m →₀ R)) :=
  LinearMap.not_mem_span_singleton_of_dual_eq_one
    (Finsupp.lapply (0 : ZMod m)) (Finsupp.lapply (k : ZMod m)) (by simp)
    (by simpa using cyclicPairVec_natCast_apply_zero (R := R) m hk hkm)
    (by simp [cyclicPairVec_natCast_apply_self (R := R) m hk hkm])

private lemma cyclicPairVec_natCast_apply_ne (m : ℕ) {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hkl : k ≠ ℓ) (hm : 2 * k + 2 * ℓ < m) :
    cyclicPairVec (R := R) m (ℓ : ZMod m) (k : ZMod m) = 0 := by
  have hkℓ : (k : ZMod m) ≠ (ℓ : ZMod m) := zmod_natCast_ne_of_lt hkl (by omega) (by omega)
  have hknℓ : (k : ZMod m) ≠ -(ℓ : ZMod m) := zmod_natCast_ne_neg_natCast (by omega) (by omega)
  simp [cyclicPairVec_apply, Finsupp.single_eq_of_ne hkℓ, Finsupp.single_eq_of_ne hknℓ]

/-- `cyclicPairVec m k + cyclicPairVec m ℓ` vanishes at `0` when `0 < k`, `0 < ℓ`,
`2 * k + 2 * ℓ < m`. -/
theorem cyclicPairVec_add_apply_zero (m : ℕ) {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hm : 2 * k + 2 * ℓ < m) :
    (cyclicPairVec (R := R) m (k : ZMod m) + cyclicPairVec (R := R) m (ℓ : ZMod m)) 0 = 0 := by
  simp [cyclicPairVec_natCast_apply_zero m hk (by omega),
    cyclicPairVec_natCast_apply_zero m hℓ (by omega)]

/-- `cyclicPairVec m k + cyclicPairVec m ℓ` evaluates to `1` at `k`. -/
theorem cyclicPairVec_add_apply_left (m : ℕ) {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hkl : k ≠ ℓ) (hm : 2 * k + 2 * ℓ < m) :
    (cyclicPairVec (R := R) m (k : ZMod m) + cyclicPairVec (R := R) m (ℓ : ZMod m))
      (k : ZMod m) = 1 := by
  simp only [Finsupp.add_apply, cyclicPairVec_natCast_apply_self m hk (by omega),
    cyclicPairVec_natCast_apply_ne m hk hℓ hkl hm, add_zero]

/-- `cyclicPairVec m k - cyclicPairVec m ℓ` vanishes at `0` when `0 < k`, `0 < ℓ`,
`2 * k + 2 * ℓ < m`. -/
theorem cyclicPairVec_sub_apply_zero (m : ℕ) {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hm : 2 * k + 2 * ℓ < m) :
    (cyclicPairVec (R := R) m (k : ZMod m) - cyclicPairVec (R := R) m (ℓ : ZMod m)) 0 = 0 := by
  simp [cyclicPairVec_natCast_apply_zero m hk (by omega),
    cyclicPairVec_natCast_apply_zero m hℓ (by omega)]

/-- `cyclicPairVec m k - cyclicPairVec m ℓ` evaluates to `1` at `k`. -/
theorem cyclicPairVec_sub_apply_left (m : ℕ) {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hkl : k ≠ ℓ) (hm : 2 * k + 2 * ℓ < m) :
    (cyclicPairVec (R := R) m (k : ZMod m) - cyclicPairVec (R := R) m (ℓ : ZMod m))
      (k : ZMod m) = 1 := by
  simp only [Finsupp.sub_apply, cyclicPairVec_natCast_apply_self m hk (by omega),
    cyclicPairVec_natCast_apply_ne m hk hℓ hkl hm, sub_zero]

/-- Cyclic-cover meridian span exclusion for the sum of two symmetric pair vectors over any
nontrivial commutative ring `R` (in particular `ZMod 2`). -/
theorem cyclicPairVec_add_not_mem_span_meridian [Nontrivial R] {m k ℓ : ℕ}
    (hk : 0 < k) (hℓ : 0 < ℓ) (hkl : k ≠ ℓ) (hm : 2 * k + 2 * ℓ < m) :
    cyclicPairVec (R := R) m (k : ZMod m) + cyclicPairVec m (ℓ : ZMod m) ∉
      Submodule.span R ({Finsupp.single (0 : ZMod m) (1 : R)} : Set (ZMod m →₀ R)) :=
  LinearMap.not_mem_span_singleton_of_dual_eq_one
    (Finsupp.lapply (0 : ZMod m)) (Finsupp.lapply (k : ZMod m)) (by simp)
    (by simpa using cyclicPairVec_add_apply_zero (R := R) m hk hℓ hm)
    (by simp [cyclicPairVec_add_apply_left (R := R) m hk hℓ hkl hm])

/-- Cyclic-cover meridian span exclusion for the difference of two symmetric pair vectors. -/
theorem cyclicPairVec_sub_not_mem_span_meridian [Nontrivial R] {m k ℓ : ℕ}
    (hk : 0 < k) (hℓ : 0 < ℓ) (hkl : k ≠ ℓ) (hm : 2 * k + 2 * ℓ < m) :
    cyclicPairVec (R := R) m (k : ZMod m) - cyclicPairVec m (ℓ : ZMod m) ∉
      Submodule.span R ({Finsupp.single (0 : ZMod m) (1 : R)} : Set (ZMod m →₀ R)) :=
  LinearMap.not_mem_span_singleton_of_dual_eq_one
    (Finsupp.lapply (0 : ZMod m)) (Finsupp.lapply (k : ZMod m)) (by simp)
    (by simpa using cyclicPairVec_sub_apply_zero (R := R) m hk hℓ hm)
    (by simp [cyclicPairVec_sub_apply_left (R := R) m hk hℓ hkl hm])

/-- Support detection for a single symmetric pair vector when `0 < k` and `2 * k < m`. -/
theorem support_cyclicPairVec [Nontrivial R] {m k : ℕ} (hk : 0 < k) (hkm : 2 * k < m) :
    (cyclicPairVec (R := R) m (k : ZMod m)).support = {(k : ZMod m), -(k : ZMod m)} := by
  ext i; simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hi; by_contra hnot; push Not at hnot
    exact hi (by simp [cyclicPairVec_apply, Finsupp.single_eq_of_ne hnot.1,
      Finsupp.single_eq_of_ne hnot.2])
  · rintro (rfl | rfl)
    · rw [cyclicPairVec_natCast_apply_self m hk hkm]; exact one_ne_zero
    · have hne : -(k : ZMod m) ≠ (k : ZMod m) := fun h ↦
        zmod_two_mul_natCast_ne_zero hk hkm (by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp h)
      simp [cyclicPairVec_apply, Finsupp.single_eq_of_ne hne]

/-- Support detection for the sum of two symmetric pair vectors when `0 < k`, `0 < ℓ`, `k ≠ ℓ`,
and `2 * k + 2 * ℓ < m`. -/
theorem support_cyclicPairVec_add [Nontrivial R] {m k ℓ : ℕ}
    (hk : 0 < k) (hℓ : 0 < ℓ) (hkl : k ≠ ℓ) (hm : 2 * k + 2 * ℓ < m) :
    (cyclicPairVec (R := R) m (k : ZMod m) + cyclicPairVec m (ℓ : ZMod m)).support =
      {(k : ZMod m), -(k : ZMod m), (ℓ : ZMod m), -(ℓ : ZMod m)} := by
  have hnk_k : -(k : ZMod m) ≠ (k : ZMod m) := fun h ↦
    zmod_two_mul_natCast_ne_zero (m := m) hk (by omega)
      (by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp h)
  have hnℓ_ℓ : -(ℓ : ZMod m) ≠ (ℓ : ZMod m) := fun h ↦
    zmod_two_mul_natCast_ne_zero (m := m) hℓ (by omega)
      (by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp h)
  have hk_ℓ := zmod_natCast_ne_of_lt (m := m) hkl (by omega) (by omega)
  have hk_nℓ := zmod_natCast_ne_neg_natCast (m := m) (k := k) (ℓ := ℓ) (by omega) (by omega)
  have hnk_ℓ : -(k : ZMod m) ≠ (ℓ : ZMod m) := fun h ↦ hk_nℓ (neg_eq_iff_eq_neg.mp h)
  have hnk_nℓ : -(k : ZMod m) ≠ -(ℓ : ZMod m) := fun h ↦ hk_ℓ (neg_inj.mp h)
  ext i; simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hi; by_contra hnot; push Not at hnot; rcases hnot with ⟨h1, h2, h3, h4⟩
    exact hi (by simp [Finsupp.add_apply, cyclicPairVec_apply, Finsupp.single_eq_of_ne h1,
      Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h3, Finsupp.single_eq_of_ne h4])
  · rintro (rfl | rfl | rfl | rfl)
    · rw [cyclicPairVec_add_apply_left m hk hℓ hkl hm]; exact one_ne_zero
    · simp [Finsupp.add_apply, cyclicPairVec_apply, Finsupp.single_eq_of_ne hnk_k,
        Finsupp.single_eq_of_ne hnk_ℓ, Finsupp.single_eq_of_ne hnk_nℓ]
    · rw [add_comm, cyclicPairVec_add_apply_left m hℓ hk hkl.symm (by omega)]; exact one_ne_zero
    · simp [Finsupp.add_apply, cyclicPairVec_apply, Finsupp.single_eq_of_ne hk_nℓ.symm,
        Finsupp.single_eq_of_ne hnk_nℓ.symm, Finsupp.single_eq_of_ne hnℓ_ℓ]

/-- Sharpness in characteristic `2`: at `m = 2 * k`, `cyclicPairVec m k = 0` over `ZMod 2`. -/
theorem cyclicPairVec_two_mul_eq_zero_of_charTwo (k : ℕ) :
    cyclicPairVec (R := ZMod 2) (2 * k) (k : ZMod (2 * k)) = 0 := by
  have hneg : -(k : ZMod (2 * k)) = (k : ZMod (2 * k)) := neg_eq_iff_add_eq_zero.mpr (by
    rw [show (k : ZMod (2 * k)) + (k : ZMod (2 * k)) = ((2 * k : ℕ) : ZMod (2 * k)) by
      push_cast; ring, ZMod.natCast_self])
  ext i; simp only [cyclicPairVec_apply, hneg, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hi : i = (k : ZMod (2 * k))
  · subst hi; simp only [Finsupp.single_eq_same]; decide
  · simp [Finsupp.single_eq_of_ne hi]

end CyclicPairVectors

end Finsupp

namespace LinearMap

section Witnesses

variable {R : Type*} [CommRing R]

/-- Split symmetric hyperbolic bilinear form `x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2` on
`Fin 4 → R`. -/
def stdSplitSymmFinFour : LinearMap.BilinForm R (Fin 4 → R) :=
  Matrix.toBilin' (Matrix.of fun i j : Fin 4 ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then (1 : R) else 0)

@[simp, grind =] theorem stdSplitSymmFinFour_apply (x y : Fin 4 → R) :
    stdSplitSymmFinFour x y = x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 := by
  simp [stdSplitSymmFinFour, Matrix.toBilin'_apply, Fin.sum_univ_four]

/-- `stdSplitSymmFinFour` is symmetric over every commutative ring `R`. -/
theorem isSymm_stdSplitSymmFinFour : (stdSplitSymmFinFour (R := R)).IsSymm :=
  ⟨fun x y ↦ by rw [stdSplitSymmFinFour_apply, stdSplitSymmFinFour_apply]; ring⟩

/-- Explicit cuff-orthogonal witness on `Fin 4 → R` for `stdSplitSymmFinFour`. -/
theorem isCuffOrthogonal_stdSplitSymmFinFour :
    IsCuffOrthogonal (![(1 : R), 0, 0, 0]) (![(0 : R), 0, 1, 0])
      (stdSplitSymmFinFour ![1, 0, 0, 0]) (stdSplitSymmFinFour ![0, 0, 1, 0]) :=
  isCuffOrthogonal_of_isSymm isSymm_stdSplitSymmFinFour (by simp)

/-- Negative non-tautology witness on `Fin 4 → R`: a hyperbolic pair is not cuff-orthogonal. -/
theorem not_isCuffOrthogonal_stdSplitSymmFinFour [Nontrivial R] :
    ¬ IsCuffOrthogonal (![(1 : R), 0, 0, 0]) (![(0 : R), 1, 0, 0])
      (stdSplitSymmFinFour ![1, 0, 0, 0]) (stdSplitSymmFinFour ![0, 1, 0, 0]) := by
  intro h; have h12 := h.2.1; simp at h12

/-- Explicit rank-two barbell transvection on `Fin 4 → R` preserving `stdSplitSymmFinFour`. -/
def barbellWitnessFinFour : (Fin 4 → R) ≃ₗ[R] (Fin 4 → R) :=
  barbellTransvectionEquiv isCuffOrthogonal_stdSplitSymmFinFour

@[simp, grind =] theorem barbellWitnessFinFour_apply (x : Fin 4 → R) :
    barbellWitnessFinFour x = ![x 0 + x 3, x 1, x 2 - x 1, x 3] := by
  ext i
  rw [show barbellWitnessFinFour = barbellTransvectionEquiv isCuffOrthogonal_stdSplitSymmFinFour
    from rfl, barbellTransvectionEquiv_apply]
  fin_cases i <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, stdSplitSymmFinFour_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]; ring)

/-- `barbellWitnessFinFour` belongs to `stdSplitSymmFinFour.specialIsometryGroup`. -/
theorem barbellWitnessFinFour_mem_specialIsometryGroup :
    barbellWitnessFinFour (R := R) ∈ (stdSplitSymmFinFour (R := R)).specialIsometryGroup :=
  barbellTransvectionEquiv_mem_specialIsometryGroup isSymm_stdSplitSymmFinFour (by simp)

/-- Over any nontrivial commutative ring `R`, `barbellWitnessFinFour ≠ LinearEquiv.refl R _`. -/
theorem barbellWitnessFinFour_ne_refl [Nontrivial R] :
    barbellWitnessFinFour (R := R) ≠ LinearEquiv.refl R (Fin 4 → R) := by
  intro h; have h0 := congrFun (DFunLike.congr_fun h ![0, 0, 0, 1]) 0; simp at h0

/-- Over any characteristic-zero commutative ring `R`, `barbellWitnessFinFour` has infinite order.
-/
theorem not_isOfFinOrder_barbellWitnessFinFour [CharZero R] :
    ¬ IsOfFinOrder (barbellWitnessFinFour (R := R)) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hpow⟩
  have h0 := congrFun (DFunLike.congr_fun hpow ![0, 0, 0, 1]) 0
  rw [show barbellWitnessFinFour = barbellTransvectionEquiv isCuffOrthogonal_stdSplitSymmFinFour
    from rfl, barbellTransvectionEquiv_pow_apply] at h0
  simp only [stdSplitSymmFinFour_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    FunLike.coe_one_eq_id, id_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_zero,
    add_zero, zero_add, mul_one, sub_zero] at h0
  exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn) h0

/-- Explicit cuff-orthogonal witness on `(Fin 2 → R) × (Fin 2 → R)`. -/
theorem isCuffOrthogonal_prodFinTwo :
    IsCuffOrthogonal ((![(1 : R), 0], (0 : Fin 2 → R))) (((0 : Fin 2 → R), ![(1 : R), 0]))
      ((LinearMap.proj (R := R) (1 : Fin 2)).comp (LinearMap.fst R (Fin 2 → R) (Fin 2 → R)))
      ((LinearMap.proj (R := R) (1 : Fin 2)).comp (LinearMap.snd R (Fin 2 → R) (Fin 2 → R))) := by
  simp

/-- Explicit rank-two barbell transvection on `(Fin 2 → R) × (Fin 2 → R)` mixing its summands. -/
def barbellWitnessProdFinTwo :
    ((Fin 2 → R) × (Fin 2 → R)) ≃ₗ[R] ((Fin 2 → R) × (Fin 2 → R)) :=
  barbellTransvectionEquiv isCuffOrthogonal_prodFinTwo

@[simp, grind =] theorem barbellWitnessProdFinTwo_apply (u v : Fin 2 → R) :
    barbellWitnessProdFinTwo (u, v) = (u + v 1 • ![1, 0], v - u 1 • ![1, 0]) := by
  rw [show barbellWitnessProdFinTwo = barbellTransvectionEquiv isCuffOrthogonal_prodFinTwo from rfl,
    barbellTransvectionEquiv_apply]
  apply Prod.ext <;> simp

/-- Over any nontrivial commutative ring `R`, `barbellWitnessProdFinTwo` is not the identity. -/
theorem barbellWitnessProdFinTwo_ne_refl [Nontrivial R] :
    barbellWitnessProdFinTwo (R := R) ≠ LinearEquiv.refl R ((Fin 2 → R) × (Fin 2 → R)) := by
  intro h
  have h0 := congrFun (congrArg Prod.snd (DFunLike.congr_fun h (![0, 1], 0))) 0; simp at h0

/-- Over any nontrivial commutative ring `R`, `barbellWitnessProdFinTwo` does not split as
`e₁.prodCongr e₂`. -/
theorem barbellWitnessProdFinTwo_ne_prodCongr [Nontrivial R]
    (e₁ e₂ : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R)) :
    barbellWitnessProdFinTwo (R := R) ≠ e₁.prodCongr e₂ :=
  barbellTransvectionEquiv_ne_prodCongr_of_inl isCuffOrthogonal_prodFinTwo (x := ![0, 1]) (by
    intro h0; have h1 := congrFun h0 0; simp at h1) e₁ e₂

/-- Over any characteristic-zero commutative ring `R`, every nonzero integer power of
`barbellWitnessProdFinTwo` fails to split as `e₁.prodCongr e₂`. -/
theorem barbellWitnessProdFinTwo_zpow_ne_prodCongr [CharZero R] {k : ℤ} (hk : k ≠ 0)
    (e₁ e₂ : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R)) :
    (barbellWitnessProdFinTwo (R := R)) ^ k ≠ e₁.prodCongr e₂ :=
  barbellTransvectionEquiv_zpow_ne_prodCongr_of_inr isCuffOrthogonal_prodFinTwo k (y := ![0, 1])
    (by
      intro h0; have h1 := congrFun h0 0
      simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
        LinearMap.proj_apply, Pi.zero_apply, Matrix.cons_val_one, mul_zero, mul_one, zero_smul,
        sub_zero, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul] at h1
      exact Int.cast_ne_zero.mpr hk h1) e₁ e₂

/-- Over any characteristic-zero commutative ring `R`, `barbellWitnessProdFinTwo` has infinite
order. -/
theorem not_isOfFinOrder_barbellWitnessProdFinTwo [CharZero R] :
    ¬ IsOfFinOrder (barbellWitnessProdFinTwo (R := R)) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hpow⟩
  have h0 := congrFun (congrArg Prod.fst (DFunLike.congr_fun hpow (0, ![0, 1]))) 0
  rw [show barbellWitnessProdFinTwo = barbellTransvectionEquiv isCuffOrthogonal_prodFinTwo from rfl,
    barbellTransvectionEquiv_pow_apply] at h0
  simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply,
    Pi.zero_apply, Matrix.cons_val_one, mul_zero, mul_one, zero_smul, sub_zero,
    FunLike.coe_one_eq_id, id_eq, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
    Matrix.cons_val_zero, smul_eq_mul, zero_add] at h0
  exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn) h0

end Witnesses

end LinearMap
