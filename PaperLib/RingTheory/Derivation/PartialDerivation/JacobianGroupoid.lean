module

public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import PaperLib.RingTheory.Derivation.Simple

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Localization.FractionRing
import PaperLib.FieldTheory.DifferentialGalois.System
import PaperLib.RingTheory.Derivation.Ideal
import TauCeti.RingTheory.Derivation.Determinant
import TauCeti.RingTheory.Derivation.Matrix

/-!
# Commuting Partial Derivation Systems, Jacobian Groupoid, and Logarithmic Derivatives

This module develops the algebraic theory of commuting systems of partial derivations
`d : ι → Derivation R A A` on a commutative `R`-algebra `A` (and field `F`), linear matrix
changes of derivations, the Jacobian-compatible matrix groupoid `GL^∂(ι, F)`, and matrix
logarithmic derivatives with their Maurer--Cartan integrability criterion:

1. **Commuting derivation systems and joint constants** (`PaperLib.Derivation.IsCommutingSystem`,
   `PaperLib.Derivation.jointConstantSubring`, `PaperLib.Derivation.jointConstantSubfield`,
   `PaperLib.Derivation.linearIndependent_deriv_iff`): pairwise commutativity of a family of
   derivations, their joint constant subring and subfield `⨅ i, (d i).constantSubring` /
   `⨅ i, (d i).constantSubfield`, and the evaluation criterion for `F`-linear independence.
2. **Linear matrix transformations of derivation systems**
   (`PaperLib.Derivation.transformDerivSystem`): the linear change of variables
   `M ↦ (i ↦ ∑ j, M i j • d j)`, identity and multiplication laws, invariance of
   `jointConstantSubfield` and `LinearIndependent F` under `Matrix.GeneralLinearGroup`.
3. **Jacobian compatibility and the Jacobian groupoid `GL^∂(ι, F)`**
   (`PaperLib.Derivation.IsJacobianCompatible`,
   `PaperLib.Derivation.isCommutingSystem_transformDerivSystem_inv_iff`,
   `PaperLib.Derivation.isJacobianCompatible_inv_mul_iff`,
   `PaperLib.Derivation.isJacobianCompatible_mul`, `PaperLib.Derivation.isJacobianCompatible_inv`):
   exact commutator identity relating `d i (g j k) - d j (g i k)` to the commutators `[δ s, δ k]`,
   characterization of when `g⁻¹ d` remains a commuting system, and closure of the Jacobian
   groupoid under composition and inversion.
4. **Logarithmic derivative matrices and Maurer--Cartan integrability**
   (`PaperLib.Derivation.logDerivMatrix`,
   `PaperLib.Derivation.apply_det_eq_det_mul_trace_logDerivMatrix`,
   `PaperLib.Derivation.isJacobianCompatible_iff_logDerivMatrix_row_symm`,
   `PaperLib.Derivation.maurerCartan_logDerivMatrix`, `PaperLib.Derivation.HasLogDerivSolutions`,
   `PaperLib.Derivation.exists_jacobianCompatible_logDerivMatrix_iff`,
   `PaperLib.Derivation.logDerivMatrix_pair_eq_iff_const`): the logarithmic derivative `D(g) * g⁻¹`,
   its cocycle and constant-ratio uniqueness laws, the Jacobi trace identity
   `D(det g) = det g * tr(D(g) * g⁻¹)`, row-symmetry characterization of `IsJacobianCompatible`,
   the Maurer--Cartan curvature identity, and the necessary and sufficient integrability criterion
   in two variables.

## Main definitions

- `PaperLib.Derivation.IsCommutingSystem`: pairwise commutativity predicate for a family of
  derivations.
- `PaperLib.Derivation.jointConstantSubring`, `PaperLib.Derivation.jointConstantSubfield`: joint
  constant subring and subfield of a derivation family.
- `PaperLib.Derivation.transformDerivSystem`: linear matrix transformation of a derivation system.
- `PaperLib.Derivation.IsJacobianCompatible`: Jacobian compatibility condition defining the
  groupoid `GL^∂(ι, F)`.
- `PaperLib.Derivation.logDerivMatrix`: right logarithmic derivative matrix `D(g) * g⁻¹`.
- `PaperLib.Derivation.HasLogDerivSolutions`: solvability hypothesis for two-variable matrix
  logarithmic derivative equations.

## Main results

- `PaperLib.Derivation.linearIndependent_deriv_iff`: evaluation criterion for `F`-linear
  independence of a finite derivation system.
- `PaperLib.Derivation.transformDerivSystem_one`, `PaperLib.Derivation.transformDerivSystem_mul`,
  `PaperLib.Derivation.transformDerivSystem_inv_cancel`,
  `PaperLib.Derivation.jointConstantSubfield_transformDerivSystem`,
  `PaperLib.Derivation.linearIndependent_transformDerivSystem_iff`: matrix transformation laws and
  preservation of joint constants and linear independence.
- `PaperLib.Derivation.isJacobianCompatible_coordMatrix`,
  `PaperLib.Derivation.commutator_transformDerivSystem_inv`,
  `PaperLib.Derivation.isCommutingSystem_transformDerivSystem_inv_iff`,
  `PaperLib.Derivation.isJacobianCompatible_inv_mul_iff`,
  `PaperLib.Derivation.isJacobianCompatible_mul`, `PaperLib.Derivation.isJacobianCompatible_inv`:
  commutator identity, commutativity characterization, and Jacobian groupoid laws.
- `PaperLib.Derivation.logDerivMatrix_mul`,
  `PaperLib.Derivation.logDerivMatrix_eq_iff_const_right`,
  `PaperLib.Derivation.apply_det_eq_det_mul_trace_logDerivMatrix`,
  `PaperLib.Derivation.isJacobianCompatible_iff_logDerivMatrix_row_symm`,
  `PaperLib.Derivation.maurerCartan_logDerivMatrix`,
  `PaperLib.Derivation.exists_jacobianCompatible_logDerivMatrix_iff`,
  `PaperLib.Derivation.logDerivMatrix_pair_eq_iff_const`: logarithmic derivative cocycle and
  uniqueness laws, Jacobi trace identity, row-symmetry characterization, and Maurer--Cartan
  integrability.

## References

- I. Kaplansky, *An Introduction to Differential Algebra*, Hermann, 1957.
- M. van der Put and M. F. Singer, *Galois Theory of Linear Differential Equations*,
  Grundlehren der mathematischen Wissenschaften, Springer Berlin Heidelberg, 2003,
  doi:10.1007/978-3-642-55750-7.
- M. Fels and P. J. Olver, *Moving Coframes: II. Regularization and Theoretical Foundations*,
  Acta Applicandae Mathematica (1999), doi:10.1023/a:1006195823000.
-/

public section

open scoped Matrix

namespace PaperLib.Derivation

/-! ### Commuting derivation systems and joint constants -/

section CommutingSystem

variable {R A ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- A family `d : ι → Derivation R A A` is a commuting derivation system if every pair `d i, d j`
commutes pointwise on `A`. -/
def IsCommutingSystem (d : ι → Derivation R A A) : Prop :=
  ∀ i j a, d i (d j a) = d j (d i a)

/-- Pointwise commutativity characterization of `PaperLib.Derivation.IsCommutingSystem`. -/
@[grind =]
theorem isCommutingSystem_iff {d : ι → Derivation R A A} :
    IsCommutingSystem d ↔ ∀ i j a, d i (d j a) = d j (d i a) := Iff.rfl

/-- Pointwise commutativity of two derivations in a commuting system. -/
theorem IsCommutingSystem.apply_comm {d : ι → Derivation R A A} (hd : IsCommutingSystem d)
    (i j : ι) (a : A) : d i (d j a) = d j (d i a) :=
  hd i j a

end CommutingSystem

section JointConstantsRing

variable {R A ι : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

/-- The joint constant subring `⨅ i, (d i).constantSubring` of a family of derivations
`d : ι → Derivation R A A`. -/
def jointConstantSubring (d : ι → Derivation R A A) : Subring A :=
  ⨅ i, (d i).constantSubring

/-- Definitional unfolding of `PaperLib.Derivation.jointConstantSubring`. -/
theorem jointConstantSubring_def (d : ι → Derivation R A A) :
    jointConstantSubring d = ⨅ i, (d i).constantSubring := by rfl

@[grind =]
theorem mem_jointConstantSubring_iff {d : ι → Derivation R A A} {a : A} :
    a ∈ jointConstantSubring d ↔ ∀ i, d i a = 0 := by
  simp [jointConstantSubring_def, Subring.mem_iInf]

end JointConstantsRing

section JointConstantsField

variable {R F ι : Type*} [CommSemiring R] [Field F] [Algebra R F]

/-- The joint constant subfield `⨅ i, (d i).constantSubfield` of a family of derivations
`d : ι → Derivation R F F`. -/
def jointConstantSubfield (d : ι → Derivation R F F) : Subfield F :=
  ⨅ i, (d i).constantSubfield

/-- Definitional unfolding of `PaperLib.Derivation.jointConstantSubfield`. -/
theorem jointConstantSubfield_def (d : ι → Derivation R F F) :
    jointConstantSubfield d = ⨅ i, (d i).constantSubfield := by rfl

@[grind =]
theorem mem_jointConstantSubfield_iff {d : ι → Derivation R F F} {a : F} :
    a ∈ jointConstantSubfield d ↔ ∀ i, d i a = 0 := by
  simp [jointConstantSubfield_def, Subfield.mem_iInf]

/-- A finite family of derivations `d : ι → Derivation R F F` is `F`-linearly independent if and
only if no nonzero `F`-linear combination vanishes identically on `F`. -/
theorem linearIndependent_deriv_iff [Fintype ι] {d : ι → Derivation R F F} :
    LinearIndependent F d ↔ ∀ c : ι → F, (∀ a : F, ∑ i, c i * d i a = 0) → c = 0 := by
  rw [Fintype.linearIndependent_iffₛ]
  constructor
  · intro h c hc
    ext i
    refine h c 0 ?_ i
    apply _root_.Derivation.ext
    intro a
    simpa [smul_eq_mul] using hc a
  · intro h f g hfg i
    have h0 : f - g = 0 := h (f - g) fun a ↦ by
      have ha := congrArg (fun D : Derivation R F F ↦ D a) hfg
      have hl : (∑ j, f j • d j) a = ∑ j, f j * d j a := by simp [smul_eq_mul]
      have hr : (∑ j, g j • d j) a = ∑ j, g j * d j a := by simp [smul_eq_mul]
      rw [hl, hr] at ha
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, ha, sub_self]
    exact sub_eq_zero.mp (congrFun h0 i)

end JointConstantsField

/-! ### Linear matrix transformations of derivation systems -/

section TransformSemiring

variable {R A ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Fintype ι]

/-- Transform a family of derivations `d : ι → Derivation R A A` by a square matrix
`M : Matrix ι ι A` via `(transformDerivSystem M d) i = ∑ j, M i j • d j`. -/
def transformDerivSystem (M : Matrix ι ι A) (d : ι → Derivation R A A) :
    ι → Derivation R A A :=
  fun i ↦ ∑ j, M i j • d j

/-- Definitional unfolding of `PaperLib.Derivation.transformDerivSystem`. -/
theorem transformDerivSystem_def (M : Matrix ι ι A) (d : ι → Derivation R A A) :
    transformDerivSystem M d = fun i ↦ ∑ j, M i j • d j := by rfl

@[simp, grind =]
theorem transformDerivSystem_apply (M : Matrix ι ι A) (d : ι → Derivation R A A) (i : ι) (a : A) :
    transformDerivSystem M d i a = ∑ j, M i j * d j a := by
  simp [transformDerivSystem_def, smul_eq_mul]

/-- The identity matrix acts trivially on derivation systems. -/
@[simp]
theorem transformDerivSystem_one [DecidableEq ι] (d : ι → Derivation R A A) :
    transformDerivSystem (1 : Matrix ι ι A) d = d := by
  ext i a
  simp [Matrix.one_apply]

/-- Matrix multiplication corresponds to composition of `transformDerivSystem`. -/
theorem transformDerivSystem_mul (M N : Matrix ι ι A) (d : ι → Derivation R A A) :
    transformDerivSystem (M * N) d = transformDerivSystem M (transformDerivSystem N d) := by
  ext i a
  simp only [transformDerivSystem_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

end TransformSemiring

section TransformRing

variable {R A ι : Type*} [CommSemiring R] [CommRing A] [Algebra R A] [Fintype ι] [DecidableEq ι]

/-- Applying `g` after `g⁻¹` recovers the original derivation system. -/
theorem transformDerivSystem_inv_cancel (g : Matrix.GeneralLinearGroup ι A)
    (d : ι → Derivation R A A) :
    transformDerivSystem (g : Matrix ι ι A)
      (transformDerivSystem (↑g⁻¹ : Matrix ι ι A) d) = d := by
  rw [← transformDerivSystem_mul, Units.mul_inv, transformDerivSystem_one]

/-- Applying `g⁻¹` after `g` recovers the original derivation system. -/
theorem transformDerivSystem_cancel_inv (g : Matrix.GeneralLinearGroup ι A)
    (d : ι → Derivation R A A) :
    transformDerivSystem (↑g⁻¹ : Matrix ι ι A)
      (transformDerivSystem (g : Matrix ι ι A) d) = d := by
  rw [← transformDerivSystem_mul, Units.inv_mul, transformDerivSystem_one]

end TransformRing

section TransformField

variable {R F ι : Type*} [CommSemiring R] [Field F] [Algebra R F] [Fintype ι] [DecidableEq ι]

/-- An invertible linear change of derivations preserves the joint constant subfield. -/
theorem jointConstantSubfield_transformDerivSystem (g : Matrix.GeneralLinearGroup ι F)
    (d : ι → Derivation R F F) :
    jointConstantSubfield (transformDerivSystem (g : Matrix ι ι F) d) =
      jointConstantSubfield d := by
  ext a
  simp only [mem_jointConstantSubfield_iff]
  constructor
  · intro h i
    have hback := congrArg (fun D : ι → Derivation R F F ↦ D i a)
      (transformDerivSystem_cancel_inv g d)
    rw [← hback, transformDerivSystem_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [h j, mul_zero]
  · intro h i
    rw [transformDerivSystem_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [h j, mul_zero]

/-- An invertible matrix transformation preserves `F`-linear independence of a derivation system. -/
theorem linearIndependent_transformDerivSystem_iff (g : Matrix.GeneralLinearGroup ι F)
    (d : ι → Derivation R F F) :
    LinearIndependent F (transformDerivSystem (g : Matrix ι ι F) d) ↔
      LinearIndependent F d := by
  have hfwd : ∀ (h : Matrix.GeneralLinearGroup ι F) (e : ι → Derivation R F F),
      LinearIndependent F e →
        LinearIndependent F (transformDerivSystem (h : Matrix ι ι F) e) := by
    intro h e he
    rw [linearIndependent_deriv_iff] at he ⊢
    intro c hc
    have hc' : ∀ a : F, ∑ j, (∑ i, c i * (h : Matrix ι ι F) i j) * e j a = 0 := by
      intro a
      have h1 := hc a
      simp only [transformDerivSystem_apply, Finset.mul_sum] at h1
      rw [Finset.sum_comm] at h1
      simpa only [Finset.sum_mul, mul_assoc] using h1
    have hvec : (fun j ↦ ∑ i, c i * (h : Matrix ι ι F) i j) = 0 := he _ hc'
    have hmul : Matrix.vecMul c (h : Matrix ι ι F) = 0 := by
      ext j
      simpa [Matrix.vecMul, dotProduct] using congrFun hvec j
    have hc0 := congrArg (fun v ↦ Matrix.vecMul v (↑h⁻¹ : Matrix ι ι F)) hmul
    simpa [Matrix.vecMul_vecMul, Units.mul_inv] using hc0
  refine ⟨fun h ↦ ?_, hfwd g d⟩
  have h' := hfwd g⁻¹ (transformDerivSystem (g : Matrix ι ι F) d) h
  rwa [transformDerivSystem_cancel_inv] at h'

end TransformField

/-! ### Jacobian compatibility `GL^∂(ι, F)` and groupoid closure -/

section JacobianRing

variable {R A ι : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

/-- A matrix `g : Matrix ι ι A` is Jacobian-compatible with respect to `d : ι → Derivation R A A`
when `d i (g j k) = d j (g i k)` for all `i, j, k : ι`. -/
def IsJacobianCompatible (d : ι → Derivation R A A) (g : Matrix ι ι A) : Prop :=
  ∀ i j k, d i (g j k) = d j (g i k)

/-- Entrywise symmetry characterization of `PaperLib.Derivation.IsJacobianCompatible`. -/
@[grind =]
theorem isJacobianCompatible_iff {d : ι → Derivation R A A} {g : Matrix ι ι A} :
    IsJacobianCompatible d g ↔ ∀ i j k, d i (g j k) = d j (g i k) := Iff.rfl

/-- Every matrix whose entries are joint constants of `d` is Jacobian-compatible. -/
theorem isJacobianCompatible_of_const {d : ι → Derivation R A A} {g : Matrix ι ι A}
    (hg : ∀ i j k, d i (g j k) = 0) : IsJacobianCompatible d g :=
  fun i j k ↦ by rw [hg i j k, hg j i k]

/-- The identity matrix is Jacobian-compatible with respect to any derivation system. -/
@[simp]
theorem isJacobianCompatible_one [DecidableEq ι] (d : ι → Derivation R A A) :
    IsJacobianCompatible d (1 : Matrix ι ι A) :=
  isJacobianCompatible_of_const fun i j k ↦ by
    by_cases hjk : j = k <;> simp [Matrix.one_apply, hjk]

/-- For a commuting derivation system `d` and any coordinate tuple `u : ι → A`, the coordinate
Jacobian matrix `(i, j) ↦ d i (u j)` is Jacobian-compatible. -/
theorem isJacobianCompatible_coordMatrix {d : ι → Derivation R A A} (hd : IsCommutingSystem d)
    (u : ι → A) : IsJacobianCompatible d (Matrix.of fun i j ↦ d i (u j)) :=
  fun i j k ↦ hd i j (u k)

end JacobianRing

section JacobianField

variable {R F ι : Type*} [CommSemiring R] [Field F] [Algebra R F] [Fintype ι] [DecidableEq ι]

private theorem apply_apply_eq_sum_transformDerivSystem
    (d : ι → Derivation R F F) (g : Matrix.GeneralLinearGroup ι F) (i j : ι) (a : F) :
    let δ := transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d
    d i (d j a) =
      ∑ k, d i ((g : Matrix ι ι F) j k) * δ k a +
        ∑ k, ∑ s, (g : Matrix ι ι F) j k * (g : Matrix ι ι F) i s * δ s (δ k a) := by
  intro δ
  have hd_eq : d = transformDerivSystem (g : Matrix ι ι F) δ :=
    (transformDerivSystem_inv_cancel g d).symm
  have hdj : d j a = ∑ k, (g : Matrix ι ι F) j k * δ k a := by
    conv_lhs => rw [hd_eq]
    rw [transformDerivSystem_apply]
  rw [hdj, map_sum]
  have hterm : ∀ k : ι,
      d i ((g : Matrix ι ι F) j k * δ k a) =
        d i ((g : Matrix ι ι F) j k) * δ k a +
          ∑ s, (g : Matrix ι ι F) j k * (g : Matrix ι ι F) i s * δ s (δ k a) := by
    intro k
    rw [(d i).leibniz, smul_eq_mul, smul_eq_mul]
    have hdi : d i (δ k a) = ∑ s, (g : Matrix ι ι F) i s * δ s (δ k a) := by
      conv_lhs => rw [hd_eq]
      rw [transformDerivSystem_apply]
    rw [hdi, Finset.mul_sum, mul_comm (δ k a), add_comm]
    congr 1
    exact Finset.sum_congr rfl fun s _ ↦ (mul_assoc _ _ _).symm
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]

/-- **Commutator identity for matrix-transformed derivations**: for a commuting system `d`,
an invertible matrix `g : Matrix.GeneralLinearGroup ι F`, and `δ = g⁻¹ d`,
`∑ k, (d i (g j k) - d j (g i k)) * δ k a` equals
`∑ k, ∑ s, g j k * g i s * (δ k (δ s a) - δ s (δ k a))`. -/
theorem commutator_transformDerivSystem_inv {d : ι → Derivation R F F} (hd : IsCommutingSystem d)
    (g : Matrix.GeneralLinearGroup ι F) (i j : ι) (a : F) :
    let δ := transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d
    ∑ k, (d i ((g : Matrix ι ι F) j k) - d j ((g : Matrix ι ι F) i k)) * δ k a =
      ∑ k, ∑ s, (g : Matrix ι ι F) j k * (g : Matrix ι ι F) i s *
        (δ k (δ s a) - δ s (δ k a)) := by
  dsimp only
  set δ := transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d
  have h1 : d i (d j a) =
      ∑ k, d i ((g : Matrix ι ι F) j k) * δ k a +
        ∑ k, ∑ s, (g : Matrix ι ι F) j k * (g : Matrix ι ι F) i s * δ s (δ k a) :=
    apply_apply_eq_sum_transformDerivSystem d g i j a
  have h2 : d j (d i a) =
      ∑ k, d j ((g : Matrix ι ι F) i k) * δ k a +
        ∑ k, ∑ s, (g : Matrix ι ι F) i k * (g : Matrix ι ι F) j s * δ s (δ k a) :=
    apply_apply_eq_sum_transformDerivSystem d g j i a
  have hcomm : d i (d j a) = d j (d i a) := hd i j a
  rw [h1, h2] at hcomm
  have hswap :
      ∑ k, ∑ s, (g : Matrix ι ι F) i k * (g : Matrix ι ι F) j s * δ s (δ k a) =
        ∑ k, ∑ s, (g : Matrix ι ι F) j k * (g : Matrix ι ι F) i s * δ k (δ s a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [hswap] at hcomm
  have hsub :
      (∑ k, d i ((g : Matrix ι ι F) j k) * δ k a) -
          (∑ k, d j ((g : Matrix ι ι F) i k) * δ k a) =
        (∑ k, ∑ s, (g : Matrix ι ι F) j k * (g : Matrix ι ι F) i s * δ k (δ s a)) -
          (∑ k, ∑ s, (g : Matrix ι ι F) j k * (g : Matrix ι ι F) i s * δ s (δ k a)) := by
    rw [sub_eq_sub_iff_add_eq_add]
    linear_combination hcomm
  calc
    ∑ k, (d i ((g : Matrix ι ι F) j k) - d j ((g : Matrix ι ι F) i k)) * δ k a
      = (∑ k, d i ((g : Matrix ι ι F) j k) * δ k a) -
          (∑ k, d j ((g : Matrix ι ι F) i k) * δ k a) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
    _ = (∑ k, ∑ s, (g : Matrix ι ι F) j k * (g : Matrix ι ι F) i s * δ k (δ s a)) -
          (∑ k, ∑ s, (g : Matrix ι ι F) j k * (g : Matrix ι ι F) i s * δ s (δ k a)) := hsub
    _ = ∑ k, ∑ s, (g : Matrix ι ι F) j k * (g : Matrix ι ι F) i s *
          (δ k (δ s a) - δ s (δ k a)) := by
        simp_rw [← Finset.sum_sub_distrib, mul_sub]

/-- **Jacobian commutativity criterion**: if `d` is a commuting `F`-linearly independent system
of derivations and `g : Matrix.GeneralLinearGroup ι F`, then `g⁻¹ d` is a commuting system if and
only if `g` is Jacobian-compatible with respect to `d`. -/
theorem isCommutingSystem_transformDerivSystem_inv_iff {d : ι → Derivation R F F}
    (hd : IsCommutingSystem d) (hlin : LinearIndependent F d)
    (g : Matrix.GeneralLinearGroup ι F) :
    IsCommutingSystem (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) ↔
      IsJacobianCompatible d (g : Matrix ι ι F) := by
  set δ := transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d
  have hδlin : LinearIndependent F δ :=
    (linearIndependent_transformDerivSystem_iff g⁻¹ d).mpr hlin
  constructor
  · intro hδ i j k
    have hsum : ∀ a : F,
        ∑ r, (d i ((g : Matrix ι ι F) j r) - d j ((g : Matrix ι ι F) i r)) * δ r a = 0 := by
      intro a
      rw [commutator_transformDerivSystem_inv hd g i j a]
      exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ by
        rw [hδ r s a, sub_self, mul_zero]
    have hcoeff := (linearIndependent_deriv_iff.mp hδlin)
      (fun r ↦ d i ((g : Matrix ι ι F) j r) - d j ((g : Matrix ι ι F) i r)) hsum
    exact sub_eq_zero.mp (congrFun hcoeff k)
  · intro hg k s a
    let C : Matrix ι ι F := Matrix.of fun p q ↦ δ p (δ q a) - δ q (δ p a)
    have hM : (g : Matrix ι ι F) * C * (g : Matrix ι ι F)ᵀ = 0 := by
      ext j i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply, C]
      have hlhs :
          ∑ q, (∑ p, (g : Matrix ι ι F) j p * (δ p (δ q a) - δ q (δ p a))) *
              (g : Matrix ι ι F) i q =
            ∑ p, ∑ q, (g : Matrix ι ι F) j p * (g : Matrix ι ι F) i q *
              (δ p (δ q a) - δ q (δ p a)) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        ring
      rw [hlhs, ← commutator_transformDerivSystem_inv hd g i j a]
      exact Finset.sum_eq_zero fun r _ ↦ by rw [hg i j r, sub_self, zero_mul]
    have hC0 : C = 0 := by
      have h1 := congrArg (fun M ↦ (↑g⁻¹ : Matrix ι ι F) * M * (↑g⁻¹ : Matrix ι ι F)ᵀ) hM
      have htr : (g : Matrix ι ι F)ᵀ * (↑g⁻¹ : Matrix ι ι F)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
      have h2 : (↑g⁻¹ : Matrix ι ι F) * ((g : Matrix ι ι F) * C * (g : Matrix ι ι F)ᵀ) *
          (↑g⁻¹ : Matrix ι ι F)ᵀ = C := by
        calc
          (↑g⁻¹ : Matrix ι ι F) * ((g : Matrix ι ι F) * C * (g : Matrix ι ι F)ᵀ) *
              (↑g⁻¹ : Matrix ι ι F)ᵀ
            = ((↑g⁻¹ : Matrix ι ι F) * (g : Matrix ι ι F)) * C *
                ((g : Matrix ι ι F)ᵀ * (↑g⁻¹ : Matrix ι ι F)ᵀ) := by
              simp only [Matrix.mul_assoc]
          _ = C := by rw [Units.inv_mul, htr, Matrix.one_mul, Matrix.mul_one]
      rw [h2, Matrix.mul_zero, Matrix.zero_mul] at h1
      exact h1
    exact sub_eq_zero.mp (by simpa [C] using congrFun (congrFun hC0 k) s)

/-- **Groupoid left-translation law**: if `d` is commuting and `F`-linearly independent and
`g ∈ GL^∂(ι, F)`, then `h : Matrix.GeneralLinearGroup ι F` is Jacobian-compatible with respect to
`g⁻¹ d` if and only if `g * h` is Jacobian-compatible with respect to `d`. -/
theorem isJacobianCompatible_inv_mul_iff {d : ι → Derivation R F F} (hd : IsCommutingSystem d)
    (hlin : LinearIndependent F d) {g : Matrix.GeneralLinearGroup ι F}
    (hg : IsJacobianCompatible d (g : Matrix ι ι F)) (h : Matrix.GeneralLinearGroup ι F) :
    IsJacobianCompatible (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) (h : Matrix ι ι F) ↔
      IsJacobianCompatible d ((g * h : Matrix.GeneralLinearGroup ι F) : Matrix ι ι F) := by
  have hδ : IsCommutingSystem (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) :=
    (isCommutingSystem_transformDerivSystem_inv_iff hd hlin g).mpr hg
  have hδlin : LinearIndependent F (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d) :=
    (linearIndependent_transformDerivSystem_iff g⁻¹ d).mpr hlin
  rw [← isCommutingSystem_transformDerivSystem_inv_iff hδ hδlin h,
    ← isCommutingSystem_transformDerivSystem_inv_iff hd hlin (g * h),
    ← transformDerivSystem_mul, mul_inv_rev, Units.val_mul]

/-- **Groupoid composition closure**: if `g` is Jacobian-compatible with respect to `d` and `h` is
Jacobian-compatible with respect to `g⁻¹ d`, then `g * h` is Jacobian-compatible with respect to
`d`. -/
theorem isJacobianCompatible_mul {d : ι → Derivation R F F} (hd : IsCommutingSystem d)
    (hlin : LinearIndependent F d) {g h : Matrix.GeneralLinearGroup ι F}
    (hg : IsJacobianCompatible d (g : Matrix ι ι F))
    (hh : IsJacobianCompatible (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d)
      (h : Matrix ι ι F)) :
    IsJacobianCompatible d ((g * h : Matrix.GeneralLinearGroup ι F) : Matrix ι ι F) :=
  (isJacobianCompatible_inv_mul_iff hd hlin hg h).mp hh

/-- **Groupoid inverse closure**: if `g` is Jacobian-compatible with respect to `d`, then `g⁻¹` is
Jacobian-compatible with respect to `g⁻¹ d`. -/
theorem isJacobianCompatible_inv {d : ι → Derivation R F F} (hd : IsCommutingSystem d)
    (hlin : LinearIndependent F d) {g : Matrix.GeneralLinearGroup ι F}
    (hg : IsJacobianCompatible d (g : Matrix ι ι F)) :
    IsJacobianCompatible (transformDerivSystem (↑g⁻¹ : Matrix ι ι F) d)
      (↑g⁻¹ : Matrix ι ι F) := by
  rw [isJacobianCompatible_inv_mul_iff hd hlin hg g⁻¹, mul_inv_cancel, Units.val_one]
  exact isJacobianCompatible_one d

end JacobianField

/-! ### Logarithmic derivatives and Maurer--Cartan integrability -/

section LogDerivRing

variable {R A ι : Type*} [CommSemiring R] [CommRing A] [Algebra R A] [Fintype ι] [DecidableEq ι]

/-- The right logarithmic derivative matrix `D(g) * g⁻¹` of an invertible matrix
`g : Matrix.GeneralLinearGroup ι A` with respect to a derivation `D : Derivation R A A`. -/
def logDerivMatrix (D : Derivation R A A) (g : Matrix.GeneralLinearGroup ι A) :
    Matrix ι ι A :=
  (g : Matrix ι ι A).map D * (↑g⁻¹ : Matrix ι ι A)

/-- Definitional unfolding of `PaperLib.Derivation.logDerivMatrix`. -/
theorem logDerivMatrix_def (D : Derivation R A A) (g : Matrix.GeneralLinearGroup ι A) :
    logDerivMatrix D g = (g : Matrix ι ι A).map D * (↑g⁻¹ : Matrix ι ι A) := by rfl

/-- The logarithmic derivative of the identity matrix vanishes. -/
@[simp]
theorem logDerivMatrix_one (D : Derivation R A A) :
    logDerivMatrix D (1 : Matrix.GeneralLinearGroup ι A) = 0 := by
  rw [logDerivMatrix_def, inv_one, Units.val_one, Matrix.mul_one]
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Product (cocycle) rule for the logarithmic derivative:
`D(g * h) * (g * h)⁻¹ = D(g) * g⁻¹ + g * (D(h) * h⁻¹) * g⁻¹`. -/
theorem logDerivMatrix_mul (D : Derivation R A A) (g h : Matrix.GeneralLinearGroup ι A) :
    logDerivMatrix D (g * h) =
      logDerivMatrix D g +
        (g : Matrix ι ι A) * logDerivMatrix D h * (↑g⁻¹ : Matrix ι ι A) := by
  rw [logDerivMatrix_def, logDerivMatrix_def, logDerivMatrix_def, Units.val_mul, mul_inv_rev,
    Units.val_mul, D.map_matrix_mul, Matrix.add_mul]
  congr 1
  · calc
      (g : Matrix ι ι A).map D * (h : Matrix ι ι A) *
          ((↑h⁻¹ : Matrix ι ι A) * (↑g⁻¹ : Matrix ι ι A))
        = (g : Matrix ι ι A).map D * ((h : Matrix ι ι A) * (↑h⁻¹ : Matrix ι ι A)) *
            (↑g⁻¹ : Matrix ι ι A) := by simp only [Matrix.mul_assoc]
      _ = (g : Matrix ι ι A).map D * (↑g⁻¹ : Matrix ι ι A) := by
          rw [Units.mul_inv, Matrix.mul_one]
  · simp only [Matrix.mul_assoc]

/-- Two invertible matrices have the same logarithmic derivative with respect to `D` if and only if
their ratio `g₁⁻¹ * g₂` has entries killed by `D`. -/
theorem logDerivMatrix_eq_iff_const_right (D : Derivation R A A)
    (g₁ g₂ : Matrix.GeneralLinearGroup ι A) :
    logDerivMatrix D g₁ = logDerivMatrix D g₂ ↔
      ((↑(g₁⁻¹ * g₂) : Matrix ι ι A)).map D = 0 := by
  have hmul := logDerivMatrix_mul D g₁ (g₁⁻¹ * g₂)
  rw [mul_inv_cancel_left] at hmul
  constructor
  · intro h
    have hzero :
        (g₁ : Matrix ι ι A) * logDerivMatrix D (g₁⁻¹ * g₂) * (↑g₁⁻¹ : Matrix ι ι A) = 0 := by
      have h0 : logDerivMatrix D g₁ +
          (g₁ : Matrix ι ι A) * logDerivMatrix D (g₁⁻¹ * g₂) * (↑g₁⁻¹ : Matrix ι ι A) =
          logDerivMatrix D g₁ + 0 := by rw [← hmul, h, add_zero]
      exact add_left_cancel h0
    have hlog0 : logDerivMatrix D (g₁⁻¹ * g₂) = 0 := by
      have h1 := congrArg (fun M ↦ (↑g₁⁻¹ : Matrix ι ι A) * M * (g₁ : Matrix ι ι A)) hzero
      have h2 : (↑g₁⁻¹ : Matrix ι ι A) *
            ((g₁ : Matrix ι ι A) * logDerivMatrix D (g₁⁻¹ * g₂) * (↑g₁⁻¹ : Matrix ι ι A)) *
            (g₁ : Matrix ι ι A) = logDerivMatrix D (g₁⁻¹ * g₂) := by
        calc
          (↑g₁⁻¹ : Matrix ι ι A) *
              ((g₁ : Matrix ι ι A) * logDerivMatrix D (g₁⁻¹ * g₂) * (↑g₁⁻¹ : Matrix ι ι A)) *
              (g₁ : Matrix ι ι A)
            = ((↑g₁⁻¹ : Matrix ι ι A) * (g₁ : Matrix ι ι A)) * logDerivMatrix D (g₁⁻¹ * g₂) *
                ((↑g₁⁻¹ : Matrix ι ι A) * (g₁ : Matrix ι ι A)) := by
              simp only [Matrix.mul_assoc]
          _ = logDerivMatrix D (g₁⁻¹ * g₂) := by
              rw [Units.inv_mul, Matrix.one_mul, Matrix.mul_one]
      rw [h2, Matrix.mul_zero, Matrix.zero_mul] at h1
      exact h1
    rw [logDerivMatrix_def] at hlog0
    have h3 := congrArg (fun M ↦ M * (↑(g₁⁻¹ * g₂) : Matrix ι ι A)) hlog0
    simpa [Matrix.mul_assoc, Units.inv_mul] using h3
  · intro h
    have hlog0 : logDerivMatrix D (g₁⁻¹ * g₂) = 0 := by
      rw [logDerivMatrix_def, h, Matrix.zero_mul]
    rw [hmul, hlog0, Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- **Jacobi determinant trace identity**: for any invertible matrix `g`,
`D (det g) = det g * tr (logDerivMatrix D g)`. -/
theorem apply_det_eq_det_mul_trace_logDerivMatrix (D : Derivation R A A)
    (g : Matrix.GeneralLinearGroup ι A) :
    D (g : Matrix ι ι A).det = (g : Matrix ι ι A).det * (logDerivMatrix D g).trace := by
  have hadj : (g : Matrix ι ι A).adjugate =
      (g : Matrix ι ι A).det • (↑g⁻¹ : Matrix ι ι A) :=
    Matrix.adjugate_eq_det_smul_of_mul_eq_one g.mul_inv
  rw [D.leibniz_det, hadj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_mul_comm, logDerivMatrix_def]

/-- **Maurer--Cartan curvature identity**: for any commuting derivations `D₁, D₂` and invertible
matrix `g`, setting `N₁ = logDerivMatrix D₁ g` and `N₂ = logDerivMatrix D₂ g`, we have
`D₁(N₂) + N₂ * N₁ = D₂(N₁) + N₁ * N₂`. -/
theorem maurerCartan_logDerivMatrix {D₁ D₂ : Derivation R A A}
    (hcomm : ∀ a : A, D₁ (D₂ a) = D₂ (D₁ a)) (g : Matrix.GeneralLinearGroup ι A) :
    (logDerivMatrix D₂ g).map D₁ + logDerivMatrix D₂ g * logDerivMatrix D₁ g =
      (logDerivMatrix D₁ g).map D₂ + logDerivMatrix D₁ g * logDerivMatrix D₂ g := by
  have h12 :
      (logDerivMatrix D₂ g).map D₁ =
        ((g : Matrix ι ι A).map D₂).map D₁ * (↑g⁻¹ : Matrix ι ι A) -
          logDerivMatrix D₂ g * logDerivMatrix D₁ g := by
    rw [logDerivMatrix_def, D₁.map_matrix_mul, D₁.map_generalLinearGroup_inv, logDerivMatrix_def]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  have h21 :
      (logDerivMatrix D₁ g).map D₂ =
        ((g : Matrix ι ι A).map D₁).map D₂ * (↑g⁻¹ : Matrix ι ι A) -
          logDerivMatrix D₁ g * logDerivMatrix D₂ g := by
    rw [logDerivMatrix_def, D₂.map_matrix_mul, D₂.map_generalLinearGroup_inv, logDerivMatrix_def]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  have hmap : ((g : Matrix ι ι A).map D₂).map D₁ = ((g : Matrix ι ι A).map D₁).map D₂ := by
    ext i j
    simp [hcomm]
  rw [h12, h21, hmap, sub_add_cancel, sub_add_cancel]

end LogDerivRing

section LogDerivField

variable {R F ι : Type*} [CommSemiring R] [Field F] [Algebra R F] [Fintype ι] [DecidableEq ι]

/-- An invertible matrix `g` is Jacobian-compatible with respect to `d` if and only if the rows
of its logarithmic derivative matrices satisfy the symmetry
`logDerivMatrix (d i) g j k = logDerivMatrix (d j) g i k`. -/
theorem isJacobianCompatible_iff_logDerivMatrix_row_symm (d : ι → Derivation R F F)
    (g : Matrix.GeneralLinearGroup ι F) :
    IsJacobianCompatible d (g : Matrix ι ι F) ↔
      ∀ i j k, logDerivMatrix (d i) g j k = logDerivMatrix (d j) g i k := by
  constructor
  · intro hg i j k
    simp only [logDerivMatrix_def, Matrix.mul_apply, Matrix.map_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hg i j s]
  · intro h i j k
    have hrow : ∀ r, logDerivMatrix (d i) g j r = logDerivMatrix (d j) g i r := h i j
    have h1 :
        ∑ r, logDerivMatrix (d i) g j r * (g : Matrix ι ι F) r k =
          ∑ r, logDerivMatrix (d j) g i r * (g : Matrix ι ι F) r k :=
      Finset.sum_congr rfl fun r _ ↦ by rw [hrow r]
    have hcancel : ∀ (D : Derivation R F F) (m : ι),
        ∑ r, logDerivMatrix D g m r * (g : Matrix ι ι F) r k = D ((g : Matrix ι ι F) m k) := by
      intro D m
      have hmul : logDerivMatrix D g * (g : Matrix ι ι F) = (g : Matrix ι ι F).map D := by
        rw [logDerivMatrix_def, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
      simpa [Matrix.mul_apply] using congrFun (congrFun hmul m) k
    rw [hcancel (d i) j, hcancel (d j) i] at h1
    exact h1

/-- Solvability hypothesis for two-variable matrix logarithmic derivative equations over
`(F, d 0, d 1)`:
1. Every `2 × 2` matrix equation `(d 0)(g) * g⁻¹ = N` admits a solution `g ∈ GL₂(F)`.
2. Whenever `N` is `d 0`-constant, `(d 1)(g) * g⁻¹ = N` admits a `d 0`-constant solution
   `g ∈ GL₂(F)`. -/
def HasLogDerivSolutions (d : Fin 2 → Derivation R F F) : Prop :=
  (∀ N : Matrix (Fin 2) (Fin 2) F,
      ∃ g : Matrix.GeneralLinearGroup (Fin 2) F, logDerivMatrix (d 0) g = N) ∧
    (∀ N : Matrix (Fin 2) (Fin 2) F, N.map (d 0) = 0 →
      ∃ g : Matrix.GeneralLinearGroup (Fin 2) F,
        (g : Matrix (Fin 2) (Fin 2) F).map (d 0) = 0 ∧ logDerivMatrix (d 1) g = N)

/-- Characterization of `PaperLib.Derivation.HasLogDerivSolutions`. -/
@[grind =]
theorem hasLogDerivSolutions_iff {d : Fin 2 → Derivation R F F} :
    HasLogDerivSolutions d ↔
      (∀ N : Matrix (Fin 2) (Fin 2) F,
          ∃ g : Matrix.GeneralLinearGroup (Fin 2) F, logDerivMatrix (d 0) g = N) ∧
        (∀ N : Matrix (Fin 2) (Fin 2) F, N.map (d 0) = 0 →
          ∃ g : Matrix.GeneralLinearGroup (Fin 2) F,
            (g : Matrix (Fin 2) (Fin 2) F).map (d 0) = 0 ∧ logDerivMatrix (d 1) g = N) := Iff.rfl

private theorem map_conj_sub_const_of_maurerCartan {d : Fin 2 → Derivation R F F}
    (hd : IsCommutingSystem d) {N₁ N₂ : Matrix (Fin 2) (Fin 2) F}
    (hMC : N₂.map (d 0) + N₂ * N₁ = N₁.map (d 1) + N₁ * N₂)
    {g₁ : Matrix.GeneralLinearGroup (Fin 2) F} (hg₁ : logDerivMatrix (d 0) g₁ = N₁) :
    ((↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F) * N₂ * (g₁ : Matrix (Fin 2) (Fin 2) F) -
      (↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F) * (g₁ : Matrix (Fin 2) (Fin 2) F).map (d 1)).map (d 0) =
      0 := by
  have hdg₁ : (g₁ : Matrix (Fin 2) (Fin 2) F).map (d 0) = N₁ * (g₁ : Matrix (Fin 2) (Fin 2) F) := by
    rw [← hg₁, logDerivMatrix_def, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have hdinv : (↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F).map (d 0) =
      -(↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F) * N₁ := by
    rw [(d 0).map_generalLinearGroup_inv, hdg₁]
    calc
      -(↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F) * (N₁ * (g₁ : Matrix (Fin 2) (Fin 2) F)) *
          (↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F)
        = -(↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F) * N₁ *
            ((g₁ : Matrix (Fin 2) (Fin 2) F) * (↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F)) := by
          simp only [Matrix.mul_assoc]
      _ = -(↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F) * N₁ := by rw [Units.mul_inv, Matrix.mul_one]
  have hcomm_g₁ :
      ((g₁ : Matrix (Fin 2) (Fin 2) F).map (d 1)).map (d 0) =
        N₁.map (d 1) * (g₁ : Matrix (Fin 2) (Fin 2) F) +
          N₁ * (g₁ : Matrix (Fin 2) (Fin 2) F).map (d 1) := by
    have hsw : ((g₁ : Matrix (Fin 2) (Fin 2) F).map (d 1)).map (d 0) =
        ((g₁ : Matrix (Fin 2) (Fin 2) F).map (d 0)).map (d 1) := by
      ext i j; simp [hd 0 1]
    rw [hsw, hdg₁, (d 1).map_matrix_mul]
  have hmap_sub : ∀ A B : Matrix (Fin 2) (Fin 2) F,
      (A - B).map (d 0) = A.map (d 0) - B.map (d 0) := by
    intro A B; ext i j; simp
  rw [hmap_sub, (d 0).map_matrix_mul, (d 0).map_matrix_mul, (d 0).map_matrix_mul,
    hdinv, hdg₁, hcomm_g₁]
  have h1 :
      (-(↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F) * N₁ * N₂ +
          (↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F) * N₂.map (d 0)) * (g₁ : Matrix (Fin 2) (Fin 2) F) +
        (↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F) * N₂ * (N₁ * (g₁ : Matrix (Fin 2) (Fin 2) F)) -
      (-(↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F) * N₁ * (g₁ : Matrix (Fin 2) (Fin 2) F).map (d 1) +
        (↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F) *
          (N₁.map (d 1) * (g₁ : Matrix (Fin 2) (Fin 2) F) +
            N₁ * (g₁ : Matrix (Fin 2) (Fin 2) F).map (d 1))) =
      (↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F) *
        ((N₂.map (d 0) + N₂ * N₁) - (N₁.map (d 1) + N₁ * N₂)) *
        (g₁ : Matrix (Fin 2) (Fin 2) F) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.neg_mul, Matrix.mul_assoc]
    abel
  rw [h1, hMC, sub_self, Matrix.mul_zero, Matrix.zero_mul]

/-- **Maurer--Cartan integrability criterion in two variables**: under `HasLogDerivSolutions d`
for a commuting derivation pair `d : Fin 2 → Derivation R F F`, a pair of `2 × 2` matrices
`(N₁, N₂)` arises as `(logDerivMatrix (d 0) g, logDerivMatrix (d 1) g)` for some
Jacobian-compatible `g : Matrix.GeneralLinearGroup (Fin 2) F` if and only if
`N₂.map (d 0) + N₂ * N₁ = N₁.map (d 1) + N₁ * N₂` and `∀ k, N₂ 0 k = N₁ 1 k`. -/
theorem exists_jacobianCompatible_logDerivMatrix_iff {d : Fin 2 → Derivation R F F}
    (hd : IsCommutingSystem d) (hsol : HasLogDerivSolutions d)
    (N₁ N₂ : Matrix (Fin 2) (Fin 2) F) :
    (∃ g : Matrix.GeneralLinearGroup (Fin 2) F,
      IsJacobianCompatible d (g : Matrix (Fin 2) (Fin 2) F) ∧
      logDerivMatrix (d 0) g = N₁ ∧ logDerivMatrix (d 1) g = N₂) ↔
      (N₂.map (d 0) + N₂ * N₁ = N₁.map (d 1) + N₁ * N₂ ∧ ∀ k : Fin 2, N₂ 0 k = N₁ 1 k) := by
  constructor
  · rintro ⟨g, hg, rfl, rfl⟩
    refine ⟨maurerCartan_logDerivMatrix (hd 0 1) g, fun k ↦ ?_⟩
    exact ((isJacobianCompatible_iff_logDerivMatrix_row_symm d g).mp hg 1 0 k)
  · rintro ⟨hMC, hrow⟩
    obtain ⟨g₁, hg₁⟩ := hsol.1 N₁
    let M : Matrix (Fin 2) (Fin 2) F :=
      (↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F) * N₂ * (g₁ : Matrix (Fin 2) (Fin 2) F) -
        (↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F) * (g₁ : Matrix (Fin 2) (Fin 2) F).map (d 1)
    have hM0 : M.map (d 0) = 0 := map_conj_sub_const_of_maurerCartan hd hMC hg₁
    obtain ⟨g₂, hg₂0, hg₂1⟩ := hsol.2 M hM0
    refine ⟨g₁ * g₂, ?_, ?_, ?_⟩
    · have h0 : logDerivMatrix (d 0) (g₁ * g₂) = N₁ := by
        rw [logDerivMatrix_mul, hg₁, logDerivMatrix_def, hg₂0, Matrix.zero_mul,
          Matrix.mul_zero, Matrix.zero_mul, add_zero]
      have h1 : logDerivMatrix (d 1) (g₁ * g₂) = N₂ := by
        rw [logDerivMatrix_mul, hg₂1]
        simp only [M, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        have ha : (g₁ : Matrix (Fin 2) (Fin 2) F) *
            ((↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F) *
              (N₂ * ((g₁ : Matrix (Fin 2) (Fin 2) F) * (↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F)))) =
            N₂ := by
          rw [Units.mul_inv, Matrix.mul_one, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
        have hb : (g₁ : Matrix (Fin 2) (Fin 2) F) *
            ((↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F) *
              ((g₁ : Matrix (Fin 2) (Fin 2) F).map (d 1) * (↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F))) =
            logDerivMatrix (d 1) g₁ := by
          rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, logDerivMatrix_def]
        rw [ha, hb, add_sub_cancel]
      rw [isJacobianCompatible_iff_logDerivMatrix_row_symm]
      intro i j k
      fin_cases i <;> fin_cases j
      · rfl
      · simpa [h0, h1] using (hrow k).symm
      · simpa [h0, h1] using hrow k
      · rfl
    · rw [logDerivMatrix_mul, hg₁, logDerivMatrix_def, hg₂0, Matrix.zero_mul,
        Matrix.mul_zero, Matrix.zero_mul, add_zero]
    · rw [logDerivMatrix_mul, hg₂1]
      simp only [M, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      have ha : (g₁ : Matrix (Fin 2) (Fin 2) F) *
          ((↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F) *
            (N₂ * ((g₁ : Matrix (Fin 2) (Fin 2) F) * (↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F)))) =
          N₂ := by
        rw [Units.mul_inv, Matrix.mul_one, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
      have hb : (g₁ : Matrix (Fin 2) (Fin 2) F) *
          ((↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F) *
            ((g₁ : Matrix (Fin 2) (Fin 2) F).map (d 1) * (↑g₁⁻¹ : Matrix (Fin 2) (Fin 2) F))) =
          logDerivMatrix (d 1) g₁ := by
        rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, logDerivMatrix_def]
      rw [ha, hb, add_sub_cancel]

/-- Two invertible matrices share the same logarithmic derivative with respect to every `d i` in a
family `d : ι → Derivation R F F` if and only if every entry of `g₁⁻¹ * g₂` belongs to
`jointConstantSubfield d`. -/
theorem logDerivMatrix_pair_eq_iff_const (d : ι → Derivation R F F)
    (g₁ g₂ : Matrix.GeneralLinearGroup ι F) :
    (∀ i, logDerivMatrix (d i) g₁ = logDerivMatrix (d i) g₂) ↔
      ∀ r s, (↑(g₁⁻¹ * g₂) : Matrix ι ι F) r s ∈ jointConstantSubfield d := by
  simp_rw [logDerivMatrix_eq_iff_const_right, mem_jointConstantSubfield_iff]
  constructor
  · intro h r s i
    simpa [Matrix.map_apply] using congrFun (congrFun (h i) r) s
  · intro h i
    ext r s
    simpa [Matrix.map_apply] using h r s i

end LogDerivField

/-! ### Nontrivial concrete witnesses on `FractionRing (MvPolynomial (Fin 2) ℚ)` -/

section Witnesses

/-- Standard partial derivations `∂/∂X₀, ∂/∂X₁` extended to the fraction field
`FractionRing (MvPolynomial (Fin 2) ℚ)`. -/
private noncomputable def witnessPDerivFrac :
    Fin 2 →
      Derivation ℚ (FractionRing (MvPolynomial (Fin 2) ℚ))
        (FractionRing (MvPolynomial (Fin 2) ℚ)) :=
  fun i ↦ (MvPolynomial.pderiv (R := ℚ) i).localization
    (nonZeroDivisors (MvPolynomial (Fin 2) ℚ)) (FractionRing (MvPolynomial (Fin 2) ℚ))

/-- Definitional unfolding of `witnessPDerivFrac`. -/
private theorem witnessPDerivFrac_def (i : Fin 2) :
    witnessPDerivFrac i =
      (MvPolynomial.pderiv (R := ℚ) i).localization
        (nonZeroDivisors (MvPolynomial (Fin 2) ℚ))
        (FractionRing (MvPolynomial (Fin 2) ℚ)) := by rfl

private theorem witnessPDerivFrac_algebraMap (i : Fin 2) (p : MvPolynomial (Fin 2) ℚ) :
    witnessPDerivFrac i (algebraMap (MvPolynomial (Fin 2) ℚ)
      (FractionRing (MvPolynomial (Fin 2) ℚ)) p) =
      algebraMap (MvPolynomial (Fin 2) ℚ)
        (FractionRing (MvPolynomial (Fin 2) ℚ)) (MvPolynomial.pderiv i p) :=
  (MvPolynomial.pderiv (R := ℚ) i).localization_algebraMap
    (nonZeroDivisors (MvPolynomial (Fin 2) ℚ)) (FractionRing (MvPolynomial (Fin 2) ℚ)) p

/-- The localized partial derivations `∂/∂X₀, ∂/∂X₁` on `FractionRing (MvPolynomial (Fin 2) ℚ)`
form a commuting derivation system. -/
private theorem isCommutingSystem_witnessPDerivFrac : IsCommutingSystem witnessPDerivFrac := by
  intro i j x
  have hlie : ⁅witnessPDerivFrac i, witnessPDerivFrac j⁆ = 0 := by
    rw [witnessPDerivFrac_def, witnessPDerivFrac_def, ← _root_.Derivation.localization_lie]
    have hzero : ⁅MvPolynomial.pderiv (R := ℚ) i, MvPolynomial.pderiv (R := ℚ) j⁆ = 0 := by
      apply _root_.Derivation.ext
      intro p
      simp only [_root_.Derivation.commutator_apply, zero_apply]
      rw [MvPolynomial.pderiv_comm, sub_self]
    rw [hzero, _root_.Derivation.localization_zero]
  have hx := congrArg (fun D : Derivation ℚ _ _ ↦ D x) hlie
  exact sub_eq_zero.mp (by simpa [_root_.Derivation.commutator_apply] using hx)

/-- The localized partial derivations `∂/∂X₀, ∂/∂X₁` on `FractionRing (MvPolynomial (Fin 2) ℚ)`
are linearly independent over the fraction field. -/
private theorem linearIndependent_witnessPDerivFrac :
    LinearIndependent (FractionRing (MvPolynomial (Fin 2) ℚ)) witnessPDerivFrac := by
  rw [linearIndependent_deriv_iff]
  intro c hc
  ext j
  have hx := hc (algebraMap (MvPolynomial (Fin 2) ℚ)
    (FractionRing (MvPolynomial (Fin 2) ℚ)) (MvPolynomial.X j))
  fin_cases j
  · simpa [Fin.sum_univ_two, witnessPDerivFrac_algebraMap] using hx
  · simpa [Fin.sum_univ_two, witnessPDerivFrac_algebraMap] using hx

/-- Concrete non-constant invertible matrix `[[1, 0], [X₁, 1]]` over
`FractionRing (MvPolynomial (Fin 2) ℚ)`, whose entries satisfy `∂₀(X₁) = 0 = ∂₁(1)` and hence
form a Jacobian-compatible element of `GL^∂(2, ℚ(X₀, X₁))`. -/
private noncomputable def witnessJacobianMat :
    Matrix.GeneralLinearGroup (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ)) :=
  let x₁ : FractionRing (MvPolynomial (Fin 2) ℚ) :=
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1)
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (1 : FractionRing (MvPolynomial (Fin 2) ℚ)) else 0)
      else (if j = 0 then x₁ else 1))
    (by simp [Matrix.det_fin_two])

/-- Definitional unfolding of the underlying matrix of `witnessJacobianMat`. -/
private theorem witnessJacobianMat_coe :
    (witnessJacobianMat :
      Matrix (Fin 2) (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ))) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (1 : FractionRing (MvPolynomial (Fin 2) ℚ)) else 0)
        else (if j = 0 then
          algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1) else 1) := by rfl

/-- `witnessJacobianMat` is a non-constant Jacobian-compatible invertible matrix for
`witnessPDerivFrac`. -/
private theorem isJacobianCompatible_witnessJacobianMat :
    IsJacobianCompatible witnessPDerivFrac
      (witnessJacobianMat :
        Matrix (Fin 2) (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ))) := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [witnessJacobianMat_coe, witnessPDerivFrac_algebraMap]

/-- `witnessJacobianMat` is not constant: `∂₁` of its `(1, 0)` entry equals `1 ≠ 0`. -/
private theorem witnessJacobianMat_not_const :
    witnessPDerivFrac 1 ((witnessJacobianMat :
      Matrix (Fin 2) (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ))) 1 0) ≠ 0 := by
  simp [witnessJacobianMat_coe, witnessPDerivFrac_algebraMap]

/-- Concrete invertible matrix `[[1, 0], [X₀, 1]]` over `FractionRing (MvPolynomial (Fin 2) ℚ)`,
which fails Jacobian compatibility since `∂₀(X₀) = 1 ≠ 0 = ∂₁(1)`. -/
private noncomputable def witnessNonJacobianMat :
    Matrix.GeneralLinearGroup (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ)) :=
  let x₀ : FractionRing (MvPolynomial (Fin 2) ℚ) :=
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0)
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (1 : FractionRing (MvPolynomial (Fin 2) ℚ)) else 0)
      else (if j = 0 then x₀ else 1))
    (by simp [Matrix.det_fin_two])

/-- Definitional unfolding of the underlying matrix of `witnessNonJacobianMat`. -/
private theorem witnessNonJacobianMat_coe :
    (witnessNonJacobianMat :
      Matrix (Fin 2) (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ))) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (1 : FractionRing (MvPolynomial (Fin 2) ℚ)) else 0)
        else (if j = 0 then
          algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0) else 1) := by rfl

/-- `witnessNonJacobianMat` fails Jacobian compatibility for `witnessPDerivFrac`, witnessing
sharpness of `IsJacobianCompatible` and `isCommutingSystem_transformDerivSystem_inv_iff`. -/
private theorem not_isJacobianCompatible_witnessNonJacobianMat :
    ¬ IsJacobianCompatible witnessPDerivFrac
      (witnessNonJacobianMat :
        Matrix (Fin 2) (Fin 2) (FractionRing (MvPolynomial (Fin 2) ℚ))) := by
  intro h
  have h01 := h 0 1 0
  simp [witnessNonJacobianMat_coe, witnessPDerivFrac_algebraMap] at h01

end Witnesses

end PaperLib.Derivation
