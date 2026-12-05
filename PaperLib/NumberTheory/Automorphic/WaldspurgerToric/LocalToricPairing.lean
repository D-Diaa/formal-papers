module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Haar.Unique

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Local Toric Matrix-Coefficient Pairings, Bochner Positivity, and Multiplicity-One Factorization
Measure-theoretic and Hilbert-space foundations for local toric periods on unitary representations
following Waldspurger (*Compos. Math.* 54, 1985, Lemme 2 & Prop. 6) and Yuan--Zhang--Zhang
(*Ann. of Math. Studies* 184, 2013, Section 1.6):
* **Local toric pairing** (`Automorphic.LocalPairing.toricMatrixIntegral`): sesquilinearity,
  Hermitian symmetry, $T$-biequivariance, central scalar vanishing, and counting-measure sums;
* **Isotypic Bochner projector & positivity** (`Automorphic.LocalPairing.isotypicProjector`):
  $T$-equivariance, $\mu(T)\,\alpha_\chi(v_1, v_2) = \langle P_\chi v_1, P_\chi v_2 \rangle$,
  Bochner nonnegativity (`toricMatrixIntegral_self_nonneg`), and strict positivity;
* **Gross--Prasad test-vector criterion**: equivalence between $\mathrm{Re}\,\alpha_\chi(v, v) > 0$
  and nontriviality of $\mathrm{Hom}_T(V, \mathbb{C}_\chi)$ (`ToricLinearSpace`);
* **Multiplicity-one rank-1 factorization (Waldspurger, Lemme 2)** & **$G$-conjugation invariance**:
  unique rank-1 factorization under `finrank = 1`, plus invariance under `conjEmbedding g₀ ι`;
* **Concrete witnesses & sharpness**: explicit 2-dimensional unitary models on $Q_8$ and $S^1$,
  sharpness in multiplicity two (`finrank = 2`), and central-character obstruction on $Q_8$.
-/

@[expose] public noncomputable section

open Complex Finset MeasureTheory

namespace Automorphic.LocalPairing

/-! ### 1. Unitary representations, character orthogonality, and local toric pairings -/

private lemma circle_star_coeHom (z : Circle) : star (Circle.coeHom z) = Circle.coeHom z⁻¹ := by
  change star (z : ℂ) = ((z⁻¹ : Circle) : ℂ)
  rw [Complex.star_def, ← Circle.coe_inv_eq_conj]

private lemma circle_star_mul_coeHom (z : Circle) : star (Circle.coeHom z) * Circle.coeHom z = 1 :=
  by rw [circle_star_coeHom, ← map_mul, inv_mul_cancel, map_one]

/-- A unitary representation of a group `G` on a complex inner product space `V`. -/
abbrev UnitaryRep (G V : Type*) [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] : Type _ :=
  G →* (V ≃ₗᵢ[ℂ] V)
section BasicUnitary
variable {G T V : Type*} [Group G] [Group T] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
/-- Unitary adjointness of `ρ g`: moving `ρ g` across the complex inner product inverts `g`. -/
theorem unitaryRep_inner_act_left (ρ : UnitaryRep G V) (g : G) (v₁ v₂ : V) : inner ℂ (ρ g v₁) v₂ =
    inner ℂ v₁ (ρ g⁻¹ v₂) := by
  have h1 : ρ g (ρ g⁻¹ v₂) = v₂ := by
    change (ρ g * ρ g⁻¹) v₂ = v₂
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  conv_lhs => rw [← h1]
  exact (ρ g).inner_map_map v₁ (ρ g⁻¹ v₂)

/-- Pointwise Cauchy--Schwarz bound on the toric matrix-coefficient integrand. -/
theorem norm_matrixCoeff_mul_char_le (ρ : UnitaryRep G V) (ι : T →* G) (χ : T →* Circle) (v₁ v₂ :
    V) (t : T) : ‖inner ℂ (ρ (ι t) v₁) v₂ * Circle.coeHom (χ t)‖ ≤ ‖v₁‖ * ‖v₂‖ := by
  have hn1 : ‖Circle.coeHom (χ t)‖ = 1 := Circle.norm_coe (χ t)
  rw [norm_mul, hn1, mul_one]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [(ρ (ι t)).norm_map])
end BasicUnitary
section ToricIntegral
variable {G T V : Type*} [Group G] [Group T] [MeasurableSpace T] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V]
/-- **Character orthogonality**: the integral of a nontrivial unitary character vanishes. -/
theorem integral_unitaryChar_eq_zero_of_ne_one [MeasurableMul T] (μ : Measure T)
    [μ.IsMulLeftInvariant] {ψ : T →* Circle} (hψ : ψ ≠ 1) : ∫ t, Circle.coeHom (ψ t) ∂μ = 0 := by
  obtain ⟨s, hs⟩ : ∃ s : T, ψ s ≠ 1 := DFunLike.ne_iff.mp hψ
  have hshift : ∫ t, Circle.coeHom (ψ (s * t)) ∂μ = ∫ t, Circle.coeHom (ψ t) ∂μ :=
    integral_mul_left_eq_self (fun t ↦ Circle.coeHom (ψ t)) s
  have hmul : (fun t ↦ Circle.coeHom (ψ (s * t))) =
      fun t ↦ Circle.coeHom (ψ s) * Circle.coeHom (ψ t) := funext fun t ↦ by rw [map_mul, map_mul]
  rw [hmul, integral_const_mul] at hshift
  have hsub : (Circle.coeHom (ψ s) - 1) * ∫ t, Circle.coeHom (ψ t) ∂μ = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left fun h0 ↦ hs (Circle.ext (sub_eq_zero.mp h0))

/-- **Local toric matrix-coefficient pairing** $\alpha_\chi(v_1, v_2)$, conjugate-linear in `v₁`
and `ℂ`-linear in `v₂` following Mathlib's `InnerProductSpace ℂ V` convention. -/
def toricMatrixIntegral (ρ : UnitaryRep G V) (ι : T →* G) (μ : Measure T) (χ : T →* Circle)
    (v₁ v₂ : V) : ℂ := ∫ t, inner ℂ (ρ (ι t) v₁) v₂ * Circle.coeHom (χ t) ∂μ

/-- Definitional unfolding of `Automorphic.LocalPairing.toricMatrixIntegral`. -/
theorem toricMatrixIntegral_def (ρ : UnitaryRep G V) (ι : T →* G) (μ : Measure T) (χ : T →* Circle)
    (v₁ v₂ : V) : toricMatrixIntegral ρ ι μ χ v₁ v₂ = ∫ t, inner ℂ (ρ (ι t) v₁) v₂ * (χ t : ℂ) ∂μ :=
  rfl

/-- `toricMatrixIntegral` vanishes when the first vector is zero. -/
@[simp] theorem toricMatrixIntegral_zero_left (ρ : UnitaryRep G V) (ι : T →* G) (μ : Measure T) (χ
    : T →* Circle) (v₂ : V) : toricMatrixIntegral ρ ι μ χ 0 v₂ = 0 := by
  simp [toricMatrixIntegral]

/-- `toricMatrixIntegral` vanishes when the second vector is zero. -/
@[simp] theorem toricMatrixIntegral_zero_right (ρ : UnitaryRep G V) (ι : T →* G) (μ : Measure T) (χ
    : T →* Circle) (v₁ : V) : toricMatrixIntegral ρ ι μ χ v₁ 0 = 0 := by
  simp [toricMatrixIntegral]

/-- `toricMatrixIntegral` vanishes with respect to the zero measure. -/
@[simp] theorem toricMatrixIntegral_zero_measure (ρ : UnitaryRep G V) (ι : T →* G) (χ : T →*
    Circle) (v₁ v₂ : V) : toricMatrixIntegral ρ ι (0 : Measure T) χ v₁ v₂ = 0 := by
  simp [toricMatrixIntegral]

/-- Conjugate-linearity of `toricMatrixIntegral` in the first vector argument. -/
theorem toricMatrixIntegral_smul_left (ρ : UnitaryRep G V) (ι : T →* G) (μ : Measure T) (χ : T →*
    Circle) (c : ℂ) (v₁ v₂ : V) : toricMatrixIntegral ρ ι μ χ (c • v₁) v₂ = star c *
    toricMatrixIntegral ρ ι μ χ v₁ v₂ := by
  unfold toricMatrixIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [map_smul, inner_smul_left, ← Complex.star_def, mul_assoc]

/-- Complex linearity of `toricMatrixIntegral` in the second vector argument. -/
theorem toricMatrixIntegral_smul_right (ρ : UnitaryRep G V) (ι : T →* G) (μ : Measure T) (χ : T →*
    Circle) (c : ℂ) (v₁ v₂ : V) : toricMatrixIntegral ρ ι μ χ v₁ (c • v₂) = c * toricMatrixIntegral
    ρ ι μ χ v₁ v₂ := by
  unfold toricMatrixIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [inner_smul_right, mul_assoc]

/-- Negating the first argument negates `toricMatrixIntegral`. -/
@[simp] theorem toricMatrixIntegral_neg_left (ρ : UnitaryRep G V) (ι : T →* G) (μ : Measure T) (χ :
    T →* Circle) (v₁ v₂ : V) : toricMatrixIntegral ρ ι μ χ (-v₁) v₂ = -toricMatrixIntegral ρ ι μ χ
    v₁ v₂ := by
  simpa using toricMatrixIntegral_smul_left ρ ι μ χ (-1 : ℂ) v₁ v₂

/-- Negating the second argument negates `toricMatrixIntegral`. -/
@[simp] theorem toricMatrixIntegral_neg_right (ρ : UnitaryRep G V) (ι : T →* G) (μ : Measure T) (χ
    : T →* Circle) (v₁ v₂ : V) : toricMatrixIntegral ρ ι μ χ v₁ (-v₂) = -toricMatrixIntegral ρ ι μ
    χ v₁ v₂ := by
  simpa using toricMatrixIntegral_smul_right ρ ι μ χ (-1 : ℂ) v₁ v₂

/-- Additivity of `toricMatrixIntegral` in the first vector argument. -/
theorem toricMatrixIntegral_add_left (ρ : UnitaryRep G V) (ι : T →* G) (μ : Measure T) (χ : T →*
    Circle) (u₁ u₂ v₂ : V) (hi₁ : Integrable (fun t ↦ inner ℂ (ρ (ι t) u₁) v₂ * Circle.coeHom (χ
    t)) μ) (hi₂ : Integrable (fun t ↦ inner ℂ (ρ (ι t) u₂) v₂ * Circle.coeHom (χ t)) μ) :
    toricMatrixIntegral ρ ι μ χ (u₁ + u₂) v₂ = toricMatrixIntegral ρ ι μ χ u₁ v₂ +
    toricMatrixIntegral ρ ι μ χ u₂ v₂ := by
  unfold toricMatrixIntegral
  rw [← integral_add hi₁ hi₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [map_add, inner_add_left, add_mul]

/-- Additivity of `toricMatrixIntegral` in the second vector argument. -/
theorem toricMatrixIntegral_add_right (ρ : UnitaryRep G V) (ι : T →* G) (μ : Measure T) (χ : T →*
    Circle) (v₁ w₁ w₂ : V) (hi₁ : Integrable (fun t ↦ inner ℂ (ρ (ι t) v₁) w₁ * Circle.coeHom (χ
    t)) μ) (hi₂ : Integrable (fun t ↦ inner ℂ (ρ (ι t) v₁) w₂ * Circle.coeHom (χ t)) μ) :
    toricMatrixIntegral ρ ι μ χ v₁ (w₁ + w₂) = toricMatrixIntegral ρ ι μ χ v₁ w₁ +
    toricMatrixIntegral ρ ι μ χ v₁ w₂ := by
  unfold toricMatrixIntegral
  rw [← integral_add hi₁ hi₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [inner_add_right, add_mul]

/-- **Hermitian symmetry** of `toricMatrixIntegral` under an inversion-invariant measure on `T`. -/
theorem star_toricMatrixIntegral [MeasurableInv T] (ρ : UnitaryRep G V) (ι : T →* G) (μ : Measure
    T) [μ.IsInvInvariant] (χ : T →* Circle) (v₁ v₂ : V) : star (toricMatrixIntegral ρ ι μ χ v₁ v₂)
    = toricMatrixIntegral ρ ι μ χ v₂ v₁ := by
  unfold toricMatrixIntegral
  change Complex.conjCLE (∫ t, inner ℂ (ρ (ι t) v₁) v₂ * Circle.coeHom (χ t) ∂μ) = _
  rw [← ContinuousLinearEquiv.integral_comp_comm Complex.conjCLE,
    ← integral_inv_eq_self (fun t ↦ inner ℂ (ρ (ι t) v₂) v₁ * Circle.coeHom (χ t)) μ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  change starRingEnd ℂ (inner ℂ (ρ (ι t) v₁) v₂ * Circle.coeHom (χ t)) =
    inner ℂ (ρ (ι t⁻¹) v₂) v₁ * Circle.coeHom (χ t⁻¹)
  rw [map_mul, inner_conj_symm, ← Complex.star_def, circle_star_coeHom, ← map_inv χ, map_inv ι]
  have h := (unitaryRep_inner_act_left ρ (ι t)⁻¹ v₂ v₁).symm
  rw [inv_inv] at h
  rw [h]

/-- **First-slot $T$-equivariance**: translating `v₁` by `ρ (ι s)` multiplies by `star (χ s)`. -/
theorem toricMatrixIntegral_act_left [MeasurableMul T] (ρ : UnitaryRep G V) (ι : T →* G) (μ :
    Measure T) [μ.IsMulRightInvariant] (χ : T →* Circle) (s : T) (v₁ v₂ : V) : toricMatrixIntegral
    ρ ι μ χ (ρ (ι s) v₁) v₂ = star (Circle.coeHom (χ s)) * toricMatrixIntegral ρ ι μ χ v₁ v₂ := by
  unfold toricMatrixIntegral
  rw [← integral_const_mul, ← integral_mul_right_eq_self (μ := μ)
    (fun t ↦ star (Circle.coeHom (χ s)) * (inner ℂ (ρ (ι t) v₁) v₂ * Circle.coeHom (χ t))) s]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have hact : ρ (ι t) (ρ (ι s) v₁) = ρ (ι (t * s)) v₁ := by
    rw [map_mul ι, map_mul ρ]
    rfl
  have hchar : star (Circle.coeHom (χ s)) * Circle.coeHom (χ (t * s)) = Circle.coeHom (χ t) := by
    rw [map_mul χ, map_mul Circle.coeHom, mul_comm (Circle.coeHom (χ t)), ← mul_assoc,
      circle_star_mul_coeHom, one_mul]
  rw [hact, ← hchar]
  ring

/-- **Second-slot $T$-equivariance**: translating `v₂` by `ρ (ι s)` multiplies by `χ s`. -/
theorem toricMatrixIntegral_act_right [MeasurableMul T] (ρ : UnitaryRep G V) (ι : T →* G) (μ :
    Measure T) [μ.IsMulLeftInvariant] (χ : T →* Circle) (s : T) (v₁ v₂ : V) : toricMatrixIntegral ρ
    ι μ χ v₁ (ρ (ι s) v₂) = Circle.coeHom (χ s) * toricMatrixIntegral ρ ι μ χ v₁ v₂ := by
  unfold toricMatrixIntegral
  rw [← integral_mul_left_eq_self (μ := μ)
    (fun t ↦ inner ℂ (ρ (ι t) v₁) (ρ (ι s) v₂) * Circle.coeHom (χ t)) s, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have hact : ρ (ι (s * t)) v₁ = ρ (ι s) (ρ (ι t) v₁) := by
    rw [map_mul ι, map_mul ρ]
    rfl
  rw [hact, (ρ (ι s)).inner_map_map, map_mul χ, map_mul Circle.coeHom]
  ring

/-- **Central / scalar character obstruction**: scalar mismatch forces `toricMatrixIntegral = 0`.
-/
theorem toricMatrixIntegral_eq_zero_of_scalar_mismatch [MeasurableMul T] (ρ : UnitaryRep G V) (ι :
    T →* G) (μ : Measure T) [μ.IsMulRightInvariant] (χ : T →* Circle) {z : T} {c : ℂ} (hz : ∀ v :
    V, ρ (ι z) v = c • v) (hne : c ≠ Circle.coeHom (χ z)) (v₁ v₂ : V) : toricMatrixIntegral ρ ι μ χ
    v₁ v₂ = 0 := by
  have h1 := toricMatrixIntegral_act_left ρ ι μ χ z v₁ v₂
  rw [hz v₁, toricMatrixIntegral_smul_left] at h1
  have hdiff : (star c - star (Circle.coeHom (χ z))) * toricMatrixIntegral ρ ι μ χ v₁ v₂ = 0 := by
    rw [sub_mul, h1, sub_self]
  rcases mul_eq_zero.mp hdiff with hsc | hzero
  · exact False.elim (hne (by simpa using congrArg star (sub_eq_zero.mp hsc)))
  · exact hzero

/-- **Counting-measure formula**: finite character sum of matrix coefficients on `Measure.count`.
-/
theorem toricMatrixIntegral_count [Fintype T] [MeasurableSingletonClass T] (ρ : UnitaryRep G V) (ι
    : T →* G) (χ : T →* Circle) (v₁ v₂ : V) : toricMatrixIntegral ρ ι Measure.count χ v₁ v₂ = ∑ t :
    T, inner ℂ (ρ (ι t) v₁) v₂ * Circle.coeHom (χ t) := by
  unfold toricMatrixIntegral
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h1 : (Measure.count : Measure T).real {t} = 1 := by simp [Measure.real]
  rw [h1, one_smul]
end ToricIntegral

/-! ### 2. Isotypic Bochner projector, inner-product factorization, and positivity -/

section IsotypicProjector
variable {G T V : Type*} [Group G] [Group T] [MeasurableSpace T] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V]
/-- **Isotypic Bochner operator** $P_\chi(v) := \int_T \overline{\chi(t)} \bullet \rho(\iota(t)) v
\, d\mu(t)$. -/
def isotypicProjector (ρ : UnitaryRep G V) (ι : T →* G) (μ : Measure T) (χ : T →* Circle) (v : V) :
    V := ∫ t, star (Circle.coeHom (χ t)) • ρ (ι t) v ∂μ

/-- Definitional unfolding of `Automorphic.LocalPairing.isotypicProjector`. -/
theorem isotypicProjector_def (ρ : UnitaryRep G V) (ι : T →* G) (μ : Measure T) (χ : T →* Circle)
    (v : V) : isotypicProjector ρ ι μ χ v = ∫ t, star (χ t : ℂ) • ρ (ι t) v ∂μ := rfl

/-- `isotypicProjector` maps the zero vector to zero. -/
@[simp] theorem isotypicProjector_zero (ρ : UnitaryRep G V) (ι : T →* G) (μ : Measure T) (χ : T →*
    Circle) : isotypicProjector ρ ι μ χ 0 = 0 := by simp [isotypicProjector]

/-- `isotypicProjector` with respect to the zero measure vanishes identically. -/
@[simp] theorem isotypicProjector_zero_measure (ρ : UnitaryRep G V) (ι : T →* G) (χ : T →* Circle)
    (v : V) : isotypicProjector ρ ι (0 : Measure T) χ v = 0 := by simp [isotypicProjector]

/-- **$T$-equivariance of `isotypicProjector`** under a left-invariant measure on `T`. -/
theorem act_isotypicProjector [MeasurableMul T] (ρ : UnitaryRep G V) (ι : T →* G) (μ : Measure T)
    [μ.IsMulLeftInvariant] (χ : T →* Circle) (s : T) (v : V) : ρ (ι s) (isotypicProjector ρ ι μ χ
    v) = Circle.coeHom (χ s) • isotypicProjector ρ ι μ χ v := by
  unfold isotypicProjector
  change (ρ (ι s)).toContinuousLinearEquiv (∫ t, star (Circle.coeHom (χ t)) • ρ (ι t) v ∂μ) = _
  rw [← ContinuousLinearEquiv.integral_comp_comm (ρ (ι s)).toContinuousLinearEquiv,
    ← integral_smul, ← integral_mul_left_eq_self (μ := μ)
    (fun t ↦ Circle.coeHom (χ s) • (star (Circle.coeHom (χ t)) • ρ (ι t) v)) s]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  change ρ (ι s) (star (Circle.coeHom (χ t)) • ρ (ι t) v) =
    Circle.coeHom (χ s) • (star (Circle.coeHom (χ (s * t))) • ρ (ι (s * t)) v)
  have hact : ρ (ι (s * t)) v = ρ (ι s) (ρ (ι t) v) := by
    rw [map_mul ι, map_mul ρ]
    rfl
  have hchar : Circle.coeHom (χ s) * star (Circle.coeHom (χ (s * t))) =
      star (Circle.coeHom (χ t)) := by
    rw [map_mul χ, map_mul Circle.coeHom, star_mul', mul_comm (star (Circle.coeHom (χ s))),
      mul_comm (Circle.coeHom (χ s)), mul_assoc, circle_star_mul_coeHom, mul_one]
  rw [map_smul, hact, ← mul_smul, hchar]

/-- Explicit finite-sum formula for `isotypicProjector` on `Measure.count`. -/
theorem isotypicProjector_count [CompleteSpace V] [Fintype T] [MeasurableSingletonClass T] (ρ :
    UnitaryRep G V) (ι : T →* G) (χ : T →* Circle) (v : V) : isotypicProjector ρ ι Measure.count χ
    v = ∑ t : T, star (Circle.coeHom (χ t)) • ρ (ι t) v := by
  unfold isotypicProjector
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h1 : (Measure.count : Measure T).real {t} = 1 := by simp [Measure.real]
  rw [h1, one_smul]

/-- **Left adjoint identity**: inner product against `isotypicProjector` recovers
`toricMatrixIntegral`. -/
theorem inner_isotypicProjector_left [CompleteSpace V] (ρ : UnitaryRep G V) (ι : T →* G) (μ :
    Measure T) (χ : T →* Circle) {v₁ : V} (v₂ : V) (hi₁ : Integrable (fun t ↦ star (Circle.coeHom
    (χ t)) • ρ (ι t) v₁) μ) : inner ℂ (isotypicProjector ρ ι μ χ v₁) v₂ = toricMatrixIntegral ρ ι μ
    χ v₁ v₂ := by
  rw [← inner_conj_symm]
  unfold isotypicProjector toricMatrixIntegral
  change Complex.conjCLE (innerSL ℂ v₂ (∫ t, star (Circle.coeHom (χ t)) • ρ (ι t) v₁ ∂μ)) = _
  rw [← (innerSL ℂ v₂).integral_comp_comm hi₁,
    ← ContinuousLinearEquiv.integral_comp_comm Complex.conjCLE]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  change starRingEnd ℂ (inner ℂ v₂ (star (Circle.coeHom (χ t)) • ρ (ι t) v₁)) =
    inner ℂ (ρ (ι t) v₁) v₂ * Circle.coeHom (χ t)
  rw [inner_smul_right, map_mul, ← Complex.star_def, star_star, Complex.star_def,
    inner_conj_symm, mul_comm]

/-- **Volume-scaled projector factorization**: `(μ.real Set.univ : ℂ) * toricMatrixIntegral` equals
the inner product of `isotypicProjector` images. -/
theorem measureReal_univ_mul_toricMatrixIntegral [CompleteSpace V] [MeasurableMul T] (ρ :
    UnitaryRep G V) (ι : T →* G) (μ : Measure T) [μ.IsMulLeftInvariant] (χ : T →* Circle) {v₁ v₂ :
    V} (hi₁ : Integrable (fun t ↦ star (Circle.coeHom (χ t)) • ρ (ι t) v₁) μ) (hi₂ : Integrable
    (fun t ↦ star (Circle.coeHom (χ t)) • ρ (ι t) v₂) μ) : (μ.real Set.univ : ℂ) *
    toricMatrixIntegral ρ ι μ χ v₁ v₂ = inner ℂ (isotypicProjector ρ ι μ χ v₁) (isotypicProjector ρ
    ι μ χ v₂) := by
  symm
  change innerSL ℂ (isotypicProjector ρ ι μ χ v₁)
      (∫ s, star (Circle.coeHom (χ s)) • ρ (ι s) v₂ ∂μ) = _
  rw [← (innerSL ℂ (isotypicProjector ρ ι μ χ v₁)).integral_comp_comm hi₂]
  have hInt : (fun s ↦ innerSL ℂ (isotypicProjector ρ ι μ χ v₁)
      (star (Circle.coeHom (χ s)) • ρ (ι s) v₂)) = fun _ ↦ toricMatrixIntegral ρ ι μ χ v₁ v₂ := by
    ext s
    change inner ℂ (isotypicProjector ρ ι μ χ v₁) (star (Circle.coeHom (χ s)) • ρ (ι s) v₂) = _
    rw [inner_smul_right, inner_isotypicProjector_left ρ ι μ χ (ρ (ι s) v₂) hi₁,
      toricMatrixIntegral_act_right ρ ι μ χ s v₁ v₂, ← mul_assoc, circle_star_mul_coeHom, one_mul]
  rw [hInt, integral_const, Complex.real_smul]

/-- **Isotypic projector factorization theorem**: when `0 < μ.real Set.univ`, `toricMatrixIntegral`
equals `(μ.real Set.univ)⁻¹ * ⟪P_χ v₁, P_χ v₂⟫_ℂ`. -/
theorem toricMatrixIntegral_eq_inv_mul_inner [CompleteSpace V] [MeasurableMul T] (ρ : UnitaryRep G
    V) (ι : T →* G) (μ : Measure T) [μ.IsMulLeftInvariant] (χ : T →* Circle) {v₁ v₂ : V} (hμ : 0 <
    μ.real Set.univ) (hi₁ : Integrable (fun t ↦ star (Circle.coeHom (χ t)) • ρ (ι t) v₁) μ) (hi₂ :
    Integrable (fun t ↦ star (Circle.coeHom (χ t)) • ρ (ι t) v₂) μ) : toricMatrixIntegral ρ ι μ χ
    v₁ v₂ = ((μ.real Set.univ)⁻¹ : ℂ) * inner ℂ (isotypicProjector ρ ι μ χ v₁) (isotypicProjector ρ
    ι μ χ v₂) := by
  rw [← measureReal_univ_mul_toricMatrixIntegral ρ ι μ χ hi₁ hi₂, ← mul_assoc,
    inv_mul_cancel₀ (ofReal_ne_zero.mpr hμ.ne'), one_mul]

/-- Diagonal norm-square formula for `toricMatrixIntegral ρ ι μ χ v v`. -/
theorem toricMatrixIntegral_self_eq_inv_mul_norm_sq [CompleteSpace V] [MeasurableMul T] (ρ :
    UnitaryRep G V) (ι : T →* G) (μ : Measure T) [μ.IsMulLeftInvariant] (χ : T →* Circle) {v : V}
    (hμ : 0 < μ.real Set.univ) (hiv : Integrable (fun t ↦ star (Circle.coeHom (χ t)) • ρ (ι t) v)
    μ) : toricMatrixIntegral ρ ι μ χ v v = (((μ.real Set.univ)⁻¹ * ‖isotypicProjector ρ ι μ χ v‖ ^
    2 : ℝ) : ℂ) := by
  rw [toricMatrixIntegral_eq_inv_mul_inner ρ ι μ χ hμ hiv hiv, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- **Bochner positivity theorem** (`toricMatrixIntegral_self_nonneg`): for any finite
left-invariant measure `μ`, `toricMatrixIntegral ρ ι μ χ v v` is real and nonnegative. -/
theorem toricMatrixIntegral_self_nonneg [CompleteSpace V] [MeasurableMul T] (ρ : UnitaryRep G V) (ι
    : T →* G) (μ : Measure T) [μ.IsMulLeftInvariant] [IsFiniteMeasure μ] (χ : T →* Circle) {v : V}
    (hiv : Integrable (fun t ↦ star (Circle.coeHom (χ t)) • ρ (ι t) v) μ) : (toricMatrixIntegral ρ
    ι μ χ v v).im = 0 ∧ 0 ≤ (toricMatrixIntegral ρ ι μ χ v v).re := by
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ μ.real Set.univ) with hzero | hpos
  · have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp
      ((measureReal_eq_zero_iff (μ := μ) (s := Set.univ)).mp hzero.symm)
    subst hμ0
    simp
  · rw [toricMatrixIntegral_self_eq_inv_mul_norm_sq ρ ι μ χ hpos hiv, ofReal_im, ofReal_re]
    exact ⟨rfl, mul_nonneg (inv_nonneg.mpr hpos.le) (sq_nonneg _)⟩

/-- **Strict positivity characterization**: `0 < (toricMatrixIntegral ρ ι μ χ v v).re` iff
`isotypicProjector ρ ι μ χ v ≠ 0`. -/
theorem toricMatrixIntegral_self_re_pos_iff [CompleteSpace V] [MeasurableMul T] (ρ : UnitaryRep G
    V) (ι : T →* G) (μ : Measure T) [μ.IsMulLeftInvariant] (χ : T →* Circle) {v : V} (hμ : 0 <
    μ.real Set.univ) (hiv : Integrable (fun t ↦ star (Circle.coeHom (χ t)) • ρ (ι t) v) μ) : 0 <
    (toricMatrixIntegral ρ ι μ χ v v).re ↔ isotypicProjector ρ ι μ χ v ≠ 0 := by
  rw [toricMatrixIntegral_self_eq_inv_mul_norm_sq ρ ι μ χ hμ hiv, ofReal_re,
    mul_pos_iff_of_pos_left (inv_pos.mpr hμ), sq_pos_iff, norm_ne_zero_iff]

/-- Strict positivity criterion on finite discrete tori with counting measure. -/
theorem toricMatrixIntegral_count_self_re_pos_iff [CompleteSpace V] [Finite T]
    [DiscreteMeasurableSpace T] (ρ : UnitaryRep G V) (ι : T →* G) (χ : T →* Circle) (v : V) : 0 <
    (toricMatrixIntegral ρ ι Measure.count χ v v).re ↔ isotypicProjector ρ ι Measure.count χ v ≠ 0
    := by
  cases nonempty_fintype T
  have hpos : 0 < (Measure.count : Measure T).real Set.univ := by
    have hcard : 0 < Fintype.card T := Fintype.card_pos_iff.mpr ⟨1⟩
    simpa [Measure.real] using hcard
  exact toricMatrixIntegral_self_re_pos_iff ρ ι Measure.count χ hpos Integrable.of_finite
end IsotypicProjector

/-! ### 3. Toric linear functionals and the Gross--Prasad test-vector criterion -/

section ToricLinearAlgebraic
variable {G T V : Type*} [Group G] [Group T] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
/-- **Space of $T$-equivariant linear functionals** $\mathrm{Hom}_T(V, \mathbb{C}_\chi)$. -/
def ToricLinearSpace (ρ : UnitaryRep G V) (ι : T →* G) (χ : T →* Circle) : Submodule ℂ (V →ₗ[ℂ] ℂ)
    where
  carrier := { ℓ : V →ₗ[ℂ] ℂ | ∀ (t : T) (v : V), ℓ (ρ (ι t) v) = Circle.coeHom (χ t) * ℓ v }
  add_mem' {ℓ₁ ℓ₂} h₁ h₂ t v := by simp only [LinearMap.add_apply, h₁ t v, h₂ t v, mul_add]
  zero_mem' _ _ := by simp
  smul_mem' c {ℓ} hℓ t v := by
    simp only [LinearMap.smul_apply, smul_eq_mul, hℓ t v]
    ring

/-- Membership characterization in `Automorphic.LocalPairing.ToricLinearSpace`. -/
theorem mem_toricLinearSpace_iff {ρ : UnitaryRep G V} {ι : T →* G} {χ : T →* Circle}
    {ℓ : V →ₗ[ℂ] ℂ} : ℓ ∈ ToricLinearSpace ρ ι χ ↔
      ∀ (t : T) (v : V), ℓ (ρ (ι t) v) = Circle.coeHom (χ t) * ℓ v := Iff.rfl

/-- Riesz construction of a `T`-equivariant linear functional `v ↦ ⟪w, v⟫_ℂ` from a `χ`-eigenvector
`w ∈ V`. -/
def toricLinearFormOfEigenvec (ρ : UnitaryRep G V) (ι : T →* G) (χ : T →* Circle) (w : V)
    (hw : ∀ t : T, ρ (ι t) w = Circle.coeHom (χ t) • w) : ToricLinearSpace ρ ι χ :=
  ⟨(innerSL ℂ w).toLinearMap, fun t v ↦ by
    change inner ℂ w (ρ (ι t) v) = Circle.coeHom (χ t) * inner ℂ w v
    have hinv : ρ (ι t)⁻¹ w = star (Circle.coeHom (χ t)) • w := by
      have h1 : ρ (ι t⁻¹) w = Circle.coeHom (χ t⁻¹) • w := hw t⁻¹
      rw [map_inv ι, map_inv χ, ← circle_star_coeHom] at h1
      exact h1
    have hadj : inner ℂ w (ρ (ι t) v) = inner ℂ (ρ (ι t)⁻¹ w) v := by
      have h := (unitaryRep_inner_act_left ρ (ι t)⁻¹ w v).symm
      rw [inv_inv] at h
      exact h
    rw [hadj, hinv, inner_smul_left, ← Complex.star_def, star_star]⟩

/-- A nonzero `χ`-eigenvector produces a nonzero `T`-equivariant linear functional. -/
theorem toricLinearFormOfEigenvec_ne_zero (ρ : UnitaryRep G V) (ι : T →* G) (χ : T →* Circle)
    {w : V} (hw : ∀ t : T, ρ (ι t) w = Circle.coeHom (χ t) • w) (hne : w ≠ 0) :
    (toricLinearFormOfEigenvec ρ ι χ w hw : V →ₗ[ℂ] ℂ) ≠ 0 := fun hzero ↦ by
  have hval : (toricLinearFormOfEigenvec ρ ι χ w hw : V →ₗ[ℂ] ℂ) w = 0 := by
    rw [hzero, LinearMap.zero_apply]
  exact hne (inner_self_eq_zero.mp hval)

/-- Vanishing of `ToricLinearSpace` under a central/scalar character mismatch. -/
theorem toricLinearSpace_eq_bot_of_scalar_mismatch (ρ : UnitaryRep G V) (ι : T →* G) (χ : T →*
    Circle) {z : T} {c : ℂ} (hz : ∀ v : V, ρ (ι z) v = c • v) (hne : c ≠ Circle.coeHom (χ z)) :
    ToricLinearSpace ρ ι χ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ℓ hℓ
  ext v
  have h1 : ℓ (ρ (ι z) v) = Circle.coeHom (χ z) * ℓ v := hℓ z v
  rw [hz v, map_smul, smul_eq_mul] at h1
  have hsub : (c - Circle.coeHom (χ z)) * ℓ v = 0 := by rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
end ToricLinearAlgebraic
section TestVectorCriterion
variable {G T V : Type*} [Group G] [Group T] [MeasurableSpace T] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V]
/-- **Continuous Hilbert-space Gross--Prasad test-vector criterion**: `∃ v, 0 < Re α_χ(v, v)` iff
there exists a nonzero continuous `T`-equivariant linear functional `ℓ : V →L[ℂ] ℂ`. -/
theorem exists_pos_toricMatrixIntegral_iff_continuousLinear [CompleteSpace V] [MeasurableMul T] (ρ
    : UnitaryRep G V) (ι : T →* G) (μ : Measure T) [μ.IsMulLeftInvariant] (χ : T →* Circle) (hμ : 0
    < μ.real Set.univ) (horb : ∀ v : V, Integrable (fun t ↦ star (Circle.coeHom (χ t)) • ρ (ι t) v)
    μ) : (∃ v : V, 0 < (toricMatrixIntegral ρ ι μ χ v v).re) ↔ ∃ ℓ : V →L[ℂ] ℂ, ℓ ≠ 0 ∧ ∀ (t : T)
    (v : V), ℓ (ρ (ι t) v) = Circle.coeHom (χ t) * ℓ v := by
  constructor
  · rintro ⟨v, hv⟩
    have hpne : isotypicProjector ρ ι μ χ v ≠ 0 :=
      (toricMatrixIntegral_self_re_pos_iff ρ ι μ χ hμ (horb v)).mp hv
    let w := isotypicProjector ρ ι μ χ v
    have hw : ∀ t : T, ρ (ι t) w = Circle.coeHom (χ t) • w :=
      fun t ↦ act_isotypicProjector ρ ι μ χ t v
    refine ⟨innerSL ℂ w, fun h0 ↦ ?_, fun t u ↦ (toricLinearFormOfEigenvec ρ ι χ w hw).2 t u⟩
    have hww : inner ℂ w w = 0 := by
      change innerSL ℂ w w = 0
      rw [h0]
      rfl
    exact hpne (inner_self_eq_zero.mp hww)
  · rintro ⟨ℓ, hℓne, hℓeq⟩
    obtain ⟨v, hv⟩ : ∃ v : V, ℓ v ≠ 0 := DFunLike.ne_iff.mp hℓne
    refine ⟨v, (toricMatrixIntegral_self_re_pos_iff ρ ι μ χ hμ (horb v)).mpr fun hp0 ↦ ?_⟩
    have hval : ℓ (isotypicProjector ρ ι μ χ v) = (μ.real Set.univ : ℂ) * ℓ v := by
      unfold isotypicProjector
      rw [← ℓ.integral_comp_comm (horb v)]
      have hfun : (fun t : T ↦ ℓ (star (Circle.coeHom (χ t)) • ρ (ι t) v)) = fun _ ↦ ℓ v := by
        ext t
        rw [map_smul, smul_eq_mul, hℓeq t v, ← mul_assoc, circle_star_mul_coeHom, one_mul]
      rw [hfun, integral_const, Complex.real_smul]
    rw [hp0, map_zero] at hval
    exact mul_ne_zero (ofReal_ne_zero.mpr hμ.ne') hv hval.symm

/-- **Finite-dimensional Gross--Prasad test-vector criterion**: `∃ v, 0 < Re α_χ(v, v)` iff there
exists a nonzero algebraic `T`-equivariant linear functional `ℓ : V →ₗ[ℂ] ℂ`. -/
theorem exists_pos_toricMatrixIntegral_iff_toricLinear [FiniteDimensional ℂ V] [MeasurableMul T] (ρ
    : UnitaryRep G V) (ι : T →* G) (μ : Measure T) [μ.IsMulLeftInvariant] (χ : T →* Circle) (hμ : 0
    < μ.real Set.univ) (horb : ∀ v : V, Integrable (fun t ↦ star (Circle.coeHom (χ t)) • ρ (ι t) v)
    μ) : (∃ v : V, 0 < (toricMatrixIntegral ρ ι μ χ v v).re) ↔ ∃ ℓ : V →ₗ[ℂ] ℂ, ℓ ≠ 0 ∧ ∀ (t : T)
    (v : V), ℓ (ρ (ι t) v) = Circle.coeHom (χ t) * ℓ v := by
  rw [@exists_pos_toricMatrixIntegral_iff_continuousLinear G T V _ _ _ _ _
    (FiniteDimensional.completeSpace ℂ V) _ ρ ι μ _ χ hμ horb]
  exact ⟨fun ⟨ℓ, hne, heq⟩ ↦ ⟨ℓ.toLinearMap, fun h0 ↦ hne (ContinuousLinearMap.ext
      fun v ↦ LinearMap.congr_fun h0 v), heq⟩,
    fun ⟨ℓ, hne, heq⟩ ↦ ⟨ℓ.toContinuousLinearMap, fun h0 ↦ hne (LinearMap.ext
      fun v ↦ DFunLike.congr_fun h0 v), fun t v ↦ heq t v⟩⟩

/-- **Discrete finite-torus test-vector criterion** for `Measure.count` on any complete `V`. -/
theorem exists_pos_toricMatrixIntegral_count_iff [CompleteSpace V] [Finite T]
    [DiscreteMeasurableSpace T] (ρ : UnitaryRep G V) (ι : T →* G) (χ : T →* Circle) : (∃ v : V, 0 <
    (toricMatrixIntegral ρ ι Measure.count χ v v).re) ↔ ∃ ℓ : V →ₗ[ℂ] ℂ, ℓ ≠ 0 ∧ ∀ (t : T) (v : V),
    ℓ (ρ (ι t) v) = Circle.coeHom (χ t) * ℓ v := by
  cases nonempty_fintype T
  constructor
  · rintro ⟨v, hv⟩
    have hpne := (toricMatrixIntegral_count_self_re_pos_iff ρ ι χ v).mp hv
    have hw : ∀ t : T, ρ (ι t) (isotypicProjector ρ ι Measure.count χ v) =
        Circle.coeHom (χ t) • isotypicProjector ρ ι Measure.count χ v :=
      fun t ↦ act_isotypicProjector ρ ι Measure.count χ t v
    exact ⟨(toricLinearFormOfEigenvec ρ ι χ _ hw).1,
      toricLinearFormOfEigenvec_ne_zero ρ ι χ hw hpne, (toricLinearFormOfEigenvec ρ ι χ _ hw).2⟩
  · rintro ⟨ℓ, hℓne, hℓeq⟩
    obtain ⟨v, hv⟩ : ∃ v : V, ℓ v ≠ 0 := DFunLike.ne_iff.mp hℓne
    refine ⟨v, (toricMatrixIntegral_count_self_re_pos_iff ρ ι χ v).mpr fun hp0 ↦ ?_⟩
    have hsum : ℓ (isotypicProjector ρ ι Measure.count χ v) = (Fintype.card T : ℂ) * ℓ v := by
      rw [isotypicProjector_count, map_sum]
      have hterm : ∑ t : T, ℓ (star (Circle.coeHom (χ t)) • ρ (ι t) v) = ∑ _ : T, ℓ v :=
        Finset.sum_congr rfl fun t _ ↦ by
          rw [map_smul, smul_eq_mul, hℓeq t v, ← mul_assoc, circle_star_mul_coeHom, one_mul]
      rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hp0, map_zero] at hsum
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := T))) hv hsum.symm
end TestVectorCriterion

/-! ### 4. Multiplicity-one rank-1 factorization (Waldspurger, Lemme 2) -/

section MultiplicityOneAlgebraic
variable {G T V : Type*} [Group G] [Group T] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
/-- **Space of $T$-biequivariant sesquilinear forms** `B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ`. -/
def ToricEquivariantSesquilinear (ρ : UnitaryRep G V) (ι : T →* G) (χ : T →* Circle) : Submodule ℂ
    (V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) where
  carrier := { B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ |
    (∀ (t : T) (v₁ v₂ : V), B (ρ (ι t) v₁) v₂ = Circle.coeHom (χ t) * B v₁ v₂) ∧
      (∀ (t : T) (v₁ v₂ : V), B v₁ (ρ (ι t) v₂) = star (Circle.coeHom (χ t)) * B v₁ v₂) }
  add_mem' {B₁ B₂} h₁ h₂ :=
    ⟨fun t v₁ v₂ ↦ by simp [h₁.1 t v₁ v₂, h₂.1 t v₁ v₂, mul_add],
     fun t v₁ v₂ ↦ by simp [h₁.2 t v₁ v₂, h₂.2 t v₁ v₂, mul_add]⟩
  zero_mem' := ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  smul_mem' c {B} hB :=
    ⟨fun t v₁ v₂ ↦ by
      simp only [LinearMap.smul_apply, smul_eq_mul, hB.1 t v₁ v₂]
      ring,
     fun t v₁ v₂ ↦ by
      simp only [LinearMap.smul_apply, smul_eq_mul, hB.2 t v₁ v₂]
      ring⟩

/-- Membership characterization in `Automorphic.LocalPairing.ToricEquivariantSesquilinear`. -/
theorem mem_toricEquivariantSesquilinear_iff {ρ : UnitaryRep G V} {ι : T →* G} {χ : T →* Circle}
    {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} : B ∈ ToricEquivariantSesquilinear ρ ι χ ↔
      (∀ (t : T) (v₁ v₂ : V), B (ρ (ι t) v₁) v₂ = Circle.coeHom (χ t) * B v₁ v₂) ∧
      (∀ (t : T) (v₁ v₂ : V), B v₁ (ρ (ι t) v₂) = star (Circle.coeHom (χ t)) * B v₁ v₂) := Iff.rfl

/-- **Waldspurger multiplicity-one proportionality (generator form)**: unique rank-1 factorization
`B v₁ v₂ = c * ℓ₀ v₁ * star (ℓ₀ v₂)` when `ToricLinearSpace ρ ι χ` is spanned by `ℓ₀ ≠ 0`. -/
theorem existsUnique_scalar_of_span_singleton {ρ : UnitaryRep G V} {ι : T →* G} {χ : T →* Circle}
    (ℓ₀ : ToricLinearSpace ρ ι χ) (hℓ₀ : ℓ₀.1 ≠ 0) (hspan : ∀ ℓ : ToricLinearSpace ρ ι χ, ∃ c : ℂ,
    c • ℓ₀ = ℓ) (B : ToricEquivariantSesquilinear ρ ι χ) : ∃! c : ℂ, ∀ v₁ v₂ : V, B.1 v₁ v₂ = c *
    ℓ₀.1 v₁ * star (ℓ₀.1 v₂) := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, ℓ₀.1 v₀ ≠ 0 := DFunLike.ne_iff.mp hℓ₀
  have hslice₁ : ∀ v₂ : V, ∃ a : ℂ, ∀ v₁ : V, B.1 v₁ v₂ = a * ℓ₀.1 v₁ := fun v₂ ↦ by
    let L₁ : ToricLinearSpace ρ ι χ :=
      ⟨{ toFun := fun v₁ ↦ B.1 v₁ v₂, map_add' := fun _ _ ↦ by simp,
         map_smul' := fun _ _ ↦ by simp }, fun t v₁ ↦ B.2.1 t v₁ v₂⟩
    obtain ⟨a, ha⟩ := hspan L₁
    exact ⟨a, fun v₁ ↦ by simpa [L₁] using (LinearMap.congr_fun (congrArg Subtype.val ha) v₁).symm⟩
  let L₂ : ToricLinearSpace ρ ι χ :=
    ⟨{ toFun := fun v₂ ↦ star ((ℓ₀.1 v₀)⁻¹ * B.1 v₀ v₂)
       map_add' := fun w₁ w₂ ↦ by rw [map_add, mul_add, star_add]
       map_smul' := fun c w ↦ by
         rw [LinearMap.map_smulₛₗ, smul_eq_mul, RingHom.id_apply, ← Complex.star_def, star_mul',
           star_mul', star_mul', star_star]
         ring },
     fun t v₂ ↦ by
       change star ((ℓ₀.1 v₀)⁻¹ * B.1 v₀ (ρ (ι t) v₂)) =
         Circle.coeHom (χ t) * star ((ℓ₀.1 v₀)⁻¹ * B.1 v₀ v₂)
       rw [B.2.2 t v₀ v₂, star_mul', star_mul', star_mul', star_star]
       ring⟩
  obtain ⟨d, hd⟩ := hspan L₂
  have hfac : ∀ v₁ v₂ : V, B.1 v₁ v₂ = star d * ℓ₀.1 v₁ * star (ℓ₀.1 v₂) := fun v₁ v₂ ↦ by
    obtain ⟨a, ha⟩ := hslice₁ v₂
    have ha_eq : a = (ℓ₀.1 v₀)⁻¹ * B.1 v₀ v₂ := by
      rw [ha v₀, mul_comm a (ℓ₀.1 v₀), inv_mul_cancel_left₀ hv₀]
    have hd_v₂ : d * ℓ₀.1 v₂ = star ((ℓ₀.1 v₀)⁻¹ * B.1 v₀ v₂) := by
      simpa [L₂] using LinearMap.congr_fun (congrArg Subtype.val hd) v₂
    have hst := congrArg star hd_v₂
    rw [star_star, star_mul'] at hst
    rw [ha v₁, ha_eq, ← hst]
    ring
  refine ⟨star d, hfac, fun c' hc' ↦ mul_right_cancel₀ (mul_ne_zero hv₀ (star_ne_zero.mpr hv₀)) ?_⟩
  linear_combination (hc' v₀ v₀).symm.trans (hfac v₀ v₀)

/-- **Waldspurger multiplicity-one theorem (`finrank = 1` form)**: unique rank-1 factorization `B
v₁ v₂ = c * ℓ₀ v₁ * star (ℓ₀ v₂)` whenever `Module.finrank ℂ (ToricLinearSpace ρ ι χ) = 1`. -/
theorem existsUnique_scalar_of_finrank_eq_one {ρ : UnitaryRep G V} {ι : T →* G} {χ : T →* Circle}
    [FiniteDimensional ℂ (ToricLinearSpace ρ ι χ)] (hdim : Module.finrank ℂ (ToricLinearSpace ρ ι
    χ) = 1) (ℓ₀ : ToricLinearSpace ρ ι χ) (hℓ₀ : ℓ₀.1 ≠ 0) (B : ToricEquivariantSesquilinear ρ ι χ)
    : ∃! c : ℂ, ∀ v₁ v₂ : V, B.1 v₁ v₂ = c * ℓ₀.1 v₁ * star (ℓ₀.1 v₂) := by
  have hℓ₀_sub : ℓ₀ ≠ 0 := fun h0 ↦ hℓ₀ (congrArg Subtype.val h0)
  have hspan_top : Submodule.span ℂ ({ℓ₀} : Set (ToricLinearSpace ρ ι χ)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hdim, finrank_span_singleton hℓ₀_sub]
  exact existsUnique_scalar_of_span_singleton ℓ₀ hℓ₀
    (fun ℓ ↦ Submodule.mem_span_singleton.mp (hspan_top.symm ▸ Submodule.mem_top)) B

/-- **Nonnegativity of the multiplicity-one proportionality constant** under diagonal positivity.
-/
theorem proportionality_scalar_nonneg {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {ℓ₀ : V →ₗ[ℂ] ℂ} {c : ℂ} (hℓ₀ : ℓ₀ ≠
    0) (hfac : ∀ v₁ v₂ : V, B v₁ v₂ = c * ℓ₀ v₁ * star (ℓ₀ v₂)) (hpos : ∀ v : V, (B v v).im = 0 ∧ 0
    ≤ (B v v).re) : c.im = 0 ∧ 0 ≤ c.re := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, ℓ₀ v₀ ≠ 0 := DFunLike.ne_iff.mp hℓ₀
  let r : ℝ := Complex.normSq (ℓ₀ v₀)
  have hr_pos : 0 < r := Complex.normSq_pos.mpr hv₀
  have hdiag : B v₀ v₀ = c * (r : ℂ) := by
    rw [hfac v₀ v₀, mul_assoc, Complex.star_def, Complex.mul_conj]
  obtain ⟨him, hre⟩ := hpos v₀
  rw [hdiag, Complex.mul_im, ofReal_re, ofReal_im, mul_zero, zero_add] at him
  rw [hdiag, Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at hre
  exact ⟨(mul_eq_zero.mp him).resolve_right hr_pos.ne', nonneg_of_mul_nonneg_left hre hr_pos⟩
end MultiplicityOneAlgebraic
section MultiplicityOneMeasure
variable {G T V : Type*} [Group G] [Group T] [MeasurableSpace T] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V]
/-- Bundling `(v₁, v₂) ↦ toricMatrixIntegral ρ ι μ χ v₂ v₁` in `ToricEquivariantSesquilinear`. -/
def toricSesquilinearForm [MeasurableMul T] (ρ : UnitaryRep G V) (ι : T →* G) (μ : Measure T)
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (χ : T →* Circle)
    (hint : ∀ u w : V, Integrable (fun t ↦ inner ℂ (ρ (ι t) u) w * Circle.coeHom (χ t)) μ) :
    ToricEquivariantSesquilinear ρ ι χ :=
  ⟨{ toFun := fun v₁ ↦
       { toFun := fun v₂ ↦ toricMatrixIntegral ρ ι μ χ v₂ v₁
         map_add' := fun w₁ w₂ ↦ toricMatrixIntegral_add_left ρ ι μ χ w₁ w₂ v₁
           (hint w₁ v₁) (hint w₂ v₁)
         map_smul' := fun c w ↦ by simpa using toricMatrixIntegral_smul_left ρ ι μ χ c w v₁ }
     map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v₂ ↦
       toricMatrixIntegral_add_right ρ ι μ χ v₂ u₁ u₂ (hint v₂ u₁) (hint v₂ u₂)
     map_smul' := fun c u ↦ LinearMap.ext fun v₂ ↦ by
       simpa using toricMatrixIntegral_smul_right ρ ι μ χ c v₂ u },
   ⟨fun t v₁ v₂ ↦ toricMatrixIntegral_act_right ρ ι μ χ t v₂ v₁,
    fun t v₁ v₂ ↦ toricMatrixIntegral_act_left ρ ι μ χ t v₂ v₁⟩⟩

/-- **Rank-1 factorization of `toricMatrixIntegral`** under multiplicity one (`finrank = 1`). -/
theorem toricMatrixIntegral_rank_one_of_finrank_eq_one [CompleteSpace V] [MeasurableMul T] (ρ :
    UnitaryRep G V) (ι : T →* G) (μ : Measure T) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    [IsFiniteMeasure μ] (χ : T →* Circle) [FiniteDimensional ℂ (ToricLinearSpace ρ ι χ)] (hdim :
    Module.finrank ℂ (ToricLinearSpace ρ ι χ) = 1) (ℓ₀ : ToricLinearSpace ρ ι χ) (hℓ₀ : ℓ₀.1 ≠ 0)
    (hint : ∀ u w : V, Integrable (fun t ↦ inner ℂ (ρ (ι t) u) w * Circle.coeHom (χ t)) μ) (horb :
    ∀ v : V, Integrable (fun t ↦ star (Circle.coeHom (χ t)) • ρ (ι t) v) μ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ v₁
    v₂ : V, toricMatrixIntegral ρ ι μ χ v₁ v₂ = (c : ℂ) * star (ℓ₀.1 v₁) * ℓ₀.1 v₂ := by
  obtain ⟨z, hz, _⟩ := existsUnique_scalar_of_finrank_eq_one hdim ℓ₀ hℓ₀
    (toricSesquilinearForm ρ ι μ χ hint)
  obtain ⟨hz_im, hz_re⟩ := proportionality_scalar_nonneg hℓ₀ hz
    fun v ↦ toricMatrixIntegral_self_nonneg ρ ι μ χ (horb v)
  let r : ℝ := z.re
  have hz_eq : z = (r : ℂ) := Complex.ext rfl (by simpa using hz_im)
  refine ⟨r, hz_re, fun v₁ v₂ ↦ ?_⟩
  have hzv : toricMatrixIntegral ρ ι μ χ v₁ v₂ = z * ℓ₀.1 v₂ * star (ℓ₀.1 v₁) := hz v₂ v₁
  rw [hzv, hz_eq]
  ring
end MultiplicityOneMeasure

/-! ### 5. $G$-conjugation invariance of torus embeddings and normalized toric ratios -/

section ConjugationAlgebraic
variable {G T V : Type*} [Group G] [Group T] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
/-- **Conjugated torus embedding** `t ↦ g₀ * ι t * g₀⁻¹`. -/
def conjEmbedding (g₀ : G) (ι : T →* G) : T →* G := (MulAut.conj g₀).toMonoidHom.comp ι

/-- Pointwise formula `conjEmbedding g₀ ι t = g₀ * ι t * g₀⁻¹`. -/
@[simp] theorem conjEmbedding_apply (g₀ : G) (ι : T →* G) (t : T) : conjEmbedding g₀ ι t = g₀ * ι t
    * g₀⁻¹ := rfl

/-- Conjugating by the identity element leaves the torus embedding unchanged. -/
@[simp] theorem conjEmbedding_one (ι : T →* G) : conjEmbedding (1 : G) ι = ι := by
  ext t
  simp [conjEmbedding]

/-- Canonical `ℂ`-linear isomorphism `ToricLinearSpace ρ (conjEmbedding g₀ ι) χ ≃ₗ[ℂ]
ToricLinearSpace ρ ι χ` induced by precomposition with `ρ g₀`. -/
def conjToricLinearEquiv (ρ : UnitaryRep G V) (g₀ : G) (ι : T →* G) (χ : T →* Circle) :
    ToricLinearSpace ρ (conjEmbedding g₀ ι) χ ≃ₗ[ℂ] ToricLinearSpace ρ ι χ where
  toFun ℓ :=
    ⟨ℓ.1.comp (ρ g₀).toLinearEquiv.toLinearMap, fun t v ↦ by
      change ℓ.1 (ρ g₀ (ρ (ι t) v)) = Circle.coeHom (χ t) * ℓ.1 (ρ g₀ v)
      have hact : ρ g₀ (ρ (ι t) v) = ρ (conjEmbedding g₀ ι t) (ρ g₀ v) := by
        change (ρ g₀ * ρ (ι t)) v = (ρ (g₀ * ι t * g₀⁻¹) * ρ g₀) v
        rw [← map_mul ρ, ← map_mul ρ, mul_assoc (g₀ * ι t) g₀⁻¹ g₀, inv_mul_cancel, mul_one]
      rw [hact, ℓ.2 t (ρ g₀ v)]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ℓ :=
    ⟨ℓ.1.comp (ρ g₀⁻¹).toLinearEquiv.toLinearMap, fun t w ↦ by
      change ℓ.1 (ρ g₀⁻¹ (ρ (g₀ * ι t * g₀⁻¹) w)) = Circle.coeHom (χ t) * ℓ.1 (ρ g₀⁻¹ w)
      have hact : ρ g₀⁻¹ (ρ (g₀ * ι t * g₀⁻¹) w) = ρ (ι t) (ρ g₀⁻¹ w) := by
        change (ρ g₀⁻¹ * ρ (g₀ * ι t * g₀⁻¹)) w = (ρ (ι t) * ρ g₀⁻¹) w
        rw [← map_mul ρ, ← map_mul ρ]
        group
      rw [hact, ℓ.2 t (ρ g₀⁻¹ w)]⟩
  left_inv ℓ := by
    ext v
    change ℓ.1 ((ρ g₀ * ρ g₀⁻¹) v) = ℓ.1 v
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  right_inv ℓ := by
    ext v
    change ℓ.1 ((ρ g₀⁻¹ * ρ g₀) v) = ℓ.1 v
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl

/-- Dimension invariance of `ToricLinearSpace` under $G$-conjugation of the torus embedding. -/
theorem finrank_toricLinearSpace_conjEmbedding (ρ : UnitaryRep G V) (g₀ : G) (ι : T →* G)
    (χ : T →* Circle) : Module.finrank ℂ (ToricLinearSpace ρ (conjEmbedding g₀ ι) χ) =
      Module.finrank ℂ (ToricLinearSpace ρ ι χ) :=
  (conjToricLinearEquiv ρ g₀ ι χ).finrank_eq
end ConjugationAlgebraic
section ConjugationMeasure
variable {G T V : Type*} [Group G] [Group T] [MeasurableSpace T] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V]
/-- **Scale-invariant normalized toric ratio** $\alpha_\chi(v, v) / \|v\|^2$ on `V`. -/
def normalizedToricRatio (ρ : UnitaryRep G V) (ι : T →* G) (μ : Measure T) (χ : T →* Circle)
    (v : V) : ℂ := toricMatrixIntegral ρ ι μ χ v v / ((‖v‖ ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `Automorphic.LocalPairing.normalizedToricRatio`. -/
theorem normalizedToricRatio_def (ρ : UnitaryRep G V) (ι : T →* G) (μ : Measure T) (χ : T →*
    Circle) (v : V) : normalizedToricRatio ρ ι μ χ v = toricMatrixIntegral ρ ι μ χ v v / ((‖v‖ ^ 2
    : ℝ) : ℂ) := rfl

/-- `normalizedToricRatio` evaluates to `0` at the zero vector. -/
@[simp] theorem normalizedToricRatio_zero (ρ : UnitaryRep G V) (ι : T →* G) (μ : Measure T) (χ : T
    →* Circle) : normalizedToricRatio ρ ι μ χ 0 = 0 := by simp [normalizedToricRatio]

/-- **Projective scale invariance**: scaling `v` by `c ≠ 0` preserves `normalizedToricRatio`. -/
theorem normalizedToricRatio_smul (ρ : UnitaryRep G V) (ι : T →* G) (μ : Measure T) (χ : T →*
    Circle) {c : ℂ} (hc : c ≠ 0) (v : V) : normalizedToricRatio ρ ι μ χ (c • v) =
    normalizedToricRatio ρ ι μ χ v := by
  unfold normalizedToricRatio
  rw [toricMatrixIntegral_smul_left, toricMatrixIntegral_smul_right, norm_smul, mul_pow]
  have hc_conj : star c * (c * toricMatrixIntegral ρ ι μ χ v v) =
      ((‖c‖ ^ 2 : ℝ) : ℂ) * toricMatrixIntegral ρ ι μ χ v v := by
    rw [← mul_assoc, mul_comm (star c) c, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hpush : (((‖c‖ ^ 2 * ‖v‖ ^ 2 : ℝ) : ℂ)) = ((‖c‖ ^ 2 : ℝ) : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  have hnc : ((‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr hc)).ne'
  rw [hc_conj, hpush]
  exact mul_div_mul_left _ _ hnc

/-- **$G$-conjugation invariance of `toricMatrixIntegral`**. -/
theorem toricMatrixIntegral_conjEmbedding (ρ : UnitaryRep G V) (g₀ : G) (ι : T →* G) (μ : Measure
    T) (χ : T →* Circle) (v₁ v₂ : V) : toricMatrixIntegral ρ (conjEmbedding g₀ ι) μ χ (ρ g₀ v₁) (ρ
    g₀ v₂) = toricMatrixIntegral ρ ι μ χ v₁ v₂ := by
  unfold toricMatrixIntegral
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have hact : ρ (conjEmbedding g₀ ι t) (ρ g₀ v₁) = ρ g₀ (ρ (ι t) v₁) := by
    change (ρ (g₀ * ι t * g₀⁻¹) * ρ g₀) v₁ = (ρ g₀ * ρ (ι t)) v₁
    rw [← map_mul ρ, ← map_mul ρ, mul_assoc (g₀ * ι t) g₀⁻¹ g₀, inv_mul_cancel, mul_one]
  rw [hact, (ρ g₀).inner_map_map]

/-- **$G$-conjugation invariance of `normalizedToricRatio`**. -/
theorem normalizedToricRatio_conjEmbedding (ρ : UnitaryRep G V) (g₀ : G) (ι : T →* G) (μ : Measure
    T) (χ : T →* Circle) (v : V) : normalizedToricRatio ρ (conjEmbedding g₀ ι) μ χ (ρ g₀ v) =
    normalizedToricRatio ρ ι μ χ v := by
  unfold normalizedToricRatio
  rw [toricMatrixIntegral_conjEmbedding, (ρ g₀).norm_map]
end ConjugationMeasure

/-! ### 6. Concrete non-vacuity witnesses ($Q_8$ and $S^1$) and sharpness obstructions -/

section ConcreteWitnesses
/-- Scoped Borel measurable structure on `Circle` for Haar integration on $S^1$. -/
scoped instance instMeasurableSpaceCircle : MeasurableSpace Circle := borel Circle

/-- Scoped `BorelSpace` witness on `Circle`. -/
scoped instance instBorelSpaceCircle : BorelSpace Circle := ⟨rfl⟩

/-- Scoped discrete measurable structure on `Multiplicative (ZMod 4)`. -/
scoped instance instMeasurableSpaceMultZMod4 : MeasurableSpace (Multiplicative (ZMod 4)) := ⊤

/-- Scoped `DiscreteMeasurableSpace` witness on `Multiplicative (ZMod 4)`. -/
scoped instance instDiscreteMeasurableSpaceMultZMod4 :
    DiscreteMeasurableSpace (Multiplicative (ZMod 4)) := ⟨fun _ ↦ trivial⟩

/-- First standard orthonormal basis vector $e_0 = (1, 0)$ in `EuclideanSpace ℂ (Fin 2)`. -/
def stdBasis0 : EuclideanSpace ℂ (Fin 2) := !₂[(1 : ℂ), 0]

/-- Second standard orthonormal basis vector $e_1 = (0, 1)$ in `EuclideanSpace ℂ (Fin 2)`. -/
def stdBasis1 : EuclideanSpace ℂ (Fin 2) := !₂[(0 : ℂ), 1]

/-- The imaginary unit `i` as an element of the compact group `Circle`. -/
def circleI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr (by simp)⟩

/-- Diagonal unitary representation of `Circle × Circle` on `EuclideanSpace ℂ (Fin 2)`. -/
def diagUnitary2 : Circle × Circle →* (EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2))
    where
  toFun u :=
    { toFun := fun v ↦ !₂[Circle.coeHom u.1 * v 0, Circle.coeHom u.2 * v 1]
      map_add' := fun x y ↦ PiLp.ext (Fin.forall_fin_two.mpr
        ⟨mul_add _ (x 0) (y 0), mul_add _ (x 1) (y 1)⟩)
      map_smul' := fun c x ↦ PiLp.ext (Fin.forall_fin_two.mpr
        ⟨mul_left_comm (Circle.coeHom u.1) c (x 0), mul_left_comm (Circle.coeHom u.2) c (x 1)⟩)
      invFun := fun v ↦ !₂[Circle.coeHom u.1⁻¹ * v 0, Circle.coeHom u.2⁻¹ * v 1]
      left_inv := fun v ↦ PiLp.ext (Fin.forall_fin_two.mpr
        ⟨by change Circle.coeHom u.1⁻¹ * (Circle.coeHom u.1 * v 0) = v 0
            rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul],
         by change Circle.coeHom u.2⁻¹ * (Circle.coeHom u.2 * v 1) = v 1
            rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩)
      right_inv := fun v ↦ PiLp.ext (Fin.forall_fin_two.mpr
        ⟨by change Circle.coeHom u.1 * (Circle.coeHom u.1⁻¹ * v 0) = v 0
            rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul],
         by change Circle.coeHom u.2 * (Circle.coeHom u.2⁻¹ * v 1) = v 1
            rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]⟩)
      norm_map' := fun v ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
        have h0 : ‖Circle.coeHom u.1 * v 0‖ = ‖v 0‖ := by
          have hn1 : ‖Circle.coeHom u.1‖ = 1 := Circle.norm_coe u.1
          rw [norm_mul, hn1, one_mul]
        have h1 : ‖Circle.coeHom u.2 * v 1‖ = ‖v 1‖ := by
          have hn2 : ‖Circle.coeHom u.2‖ = 1 := Circle.norm_coe u.2
          rw [norm_mul, hn2, one_mul]
        exact congrArg₂ (· + ·) (congrArg (· ^ 2) h0) (congrArg (· ^ 2) h1) }
  map_one' := LinearIsometryEquiv.ext fun v ↦
    PiLp.ext (Fin.forall_fin_two.mpr ⟨one_mul (v 0), one_mul (v 1)⟩)
  map_mul' u w := LinearIsometryEquiv.ext fun v ↦ PiLp.ext (Fin.forall_fin_two.mpr
    ⟨mul_assoc (Circle.coeHom u.1) (Circle.coeHom w.1) (v 0),
     mul_assoc (Circle.coeHom u.2) (Circle.coeHom w.2) (v 1)⟩)

/-- Unitary operator $I \mapsto \mathrm{diag}(i, -i)$ on `EuclideanSpace ℂ (Fin 2)`. -/
def quatOpI : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  diagUnitary2 (circleI, -circleI)

/-- Unitary symplectic operator $J \mapsto \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ on
`EuclideanSpace ℂ (Fin 2)`. -/
def quatOpJ : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := !₂[-v 1, v 0]
  map_add' u w := PiLp.ext (Fin.forall_fin_two.mpr ⟨neg_add (u 1) (w 1), rfl⟩)
  map_smul' c u := PiLp.ext (Fin.forall_fin_two.mpr ⟨(mul_neg c (u 1)).symm, rfl⟩)
  invFun v := !₂[v 1, -v 0]
  left_inv v := PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, neg_neg (v 1)⟩)
  right_inv v := PiLp.ext (Fin.forall_fin_two.mpr ⟨neg_neg (v 0), rfl⟩)
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : ‖(!₂[-v 1, v 0] : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖v 1‖ := norm_neg (v 1)
    have h1 : ‖(!₂[-v 1, v 0] : EuclideanSpace ℂ (Fin 2)) 1‖ = ‖v 0‖ := rfl
    exact (congrArg₂ (· + ·) (congrArg (· ^ 2) h0) (congrArg (· ^ 2) h1)).trans (add_comm _ _)

private lemma circleI_sq : circleI ^ 2 = -1 := Circle.ext Complex.I_sq

private lemma circleI_pow_four : circleI ^ 4 = 1 := by
  have h4 : circleI ^ 4 = (circleI ^ 2) ^ 2 := by group
  rw [h4, circleI_sq]
  simp

private lemma quatOpI_sq : quatOpI ^ 2 = diagUnitary2 (-1, -1) := by
  change diagUnitary2 (circleI, -circleI) ^ 2 = diagUnitary2 (-1, -1)
  rw [← map_pow]
  refine congrArg diagUnitary2 (Prod.ext circleI_sq ?_)
  change (-circleI) ^ 2 = -1
  rw [neg_sq, circleI_sq]

private lemma quatOpI_pow_four : quatOpI ^ 4 = 1 := by
  have h4 : quatOpI ^ 4 = quatOpI ^ 2 * quatOpI ^ 2 := by group
  have hp : ((-1, -1) : Circle × Circle) * (-1, -1) = 1 := Prod.ext (by simp) (by simp)
  rw [h4, quatOpI_sq, ← map_mul, hp, map_one]

private lemma quatOpI_pow_mod_four (n : ℕ) : quatOpI ^ n = quatOpI ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, quatOpI_pow_four, one_pow, one_mul]

private lemma coeHom_neg (z : Circle) : Circle.coeHom (-z) = -Circle.coeHom z := Circle.coe_neg z

private lemma quatOpI_mul_quatOpJ : quatOpI * quatOpJ = quatOpJ * quatOpI ^ 3 := by
  have h3 : quatOpI ^ 3 = diagUnitary2 (-circleI, circleI) := by
    change diagUnitary2 (circleI, -circleI) ^ 3 = diagUnitary2 (-circleI, circleI)
    rw [← map_pow]
    refine congrArg diagUnitary2 (Prod.ext ?_ ?_)
    · change circleI ^ 3 = -circleI
      have hc3 : circleI ^ 3 = circleI ^ 2 * circleI := by group
      rw [hc3, circleI_sq, neg_one_mul]
    · change (-circleI) ^ 3 = circleI
      have hc3 : (-circleI) ^ 3 = (-circleI) ^ 2 * (-circleI) := by group
      rw [hc3, neg_sq, circleI_sq, neg_one_mul, neg_neg]
  rw [h3]
  refine LinearIsometryEquiv.ext fun v ↦ PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, rfl⟩)
  change Circle.coeHom circleI * (-v 1) = -(Circle.coeHom circleI * v 1)
  ring

private lemma quatOpI_pow_mul_quatOpJ (m : ℕ) : quatOpI ^ m * quatOpJ = quatOpJ * quatOpI ^ (3 * m)
    := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc, quatOpI_mul_quatOpJ, ← mul_assoc, ih, mul_assoc, ← pow_add]
    rfl

private lemma quatOpJ_sq : quatOpJ * quatOpJ = quatOpI ^ 2 := by
  rw [quatOpI_sq]
  refine LinearIsometryEquiv.ext fun v ↦ PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · change -v 0 = Circle.coeHom (-1) * v 0
    rw [coeHom_neg, map_one, neg_one_mul]
  · change -v 1 = Circle.coeHom (-1) * v 1
    rw [coeHom_neg, map_one, neg_one_mul]

/-- **Irreducible 2-dimensional unitary representation** of `QuaternionGroup 2` ($Q_8$) on
`EuclideanSpace ℂ (Fin 2)`. -/
def quatRep : UnitaryRep (QuaternionGroup 2) (EuclideanSpace ℂ (Fin 2)) where
  toFun
    | QuaternionGroup.a i => quatOpI ^ i.val
    | QuaternionGroup.xa i => quatOpJ * quatOpI ^ i.val
  map_one' := by
    change quatOpI ^ (0 : ZMod 4).val = 1
    simp
  map_mul' := by
    have hadd : ∀ i j : ZMod 4, (i + j).val % 4 = (i.val + j.val) % 4 := by decide
    have hsub : ∀ i j : ZMod 4, (j - i).val % 4 = (3 * i.val + j.val) % 4 := by decide
    have h2sub : ∀ i j : ZMod 4,
        ((2 : ℕ) + j - i : ZMod 4).val % 4 = (2 + 3 * i.val + j.val) % 4 := by decide
    rintro (i | i) (j | j)
    · change quatOpI ^ (i + j).val = quatOpI ^ i.val * quatOpI ^ j.val
      rw [← pow_add, quatOpI_pow_mod_four, quatOpI_pow_mod_four (i.val + j.val), hadd i j]
    · change quatOpJ * quatOpI ^ (j - i).val = quatOpI ^ i.val * (quatOpJ * quatOpI ^ j.val)
      rw [← mul_assoc, quatOpI_pow_mul_quatOpJ, mul_assoc, ← pow_add,
        quatOpI_pow_mod_four, quatOpI_pow_mod_four (3 * i.val + j.val), hsub i j]
    · change quatOpJ * quatOpI ^ (i + j).val = (quatOpJ * quatOpI ^ i.val) * quatOpI ^ j.val
      rw [mul_assoc, ← pow_add, quatOpI_pow_mod_four, quatOpI_pow_mod_four (i.val + j.val),
        hadd i j]
    · change quatOpI ^ ((2 : ℕ) + j - i : ZMod 4).val =
        (quatOpJ * quatOpI ^ i.val) * (quatOpJ * quatOpI ^ j.val)
      have hpow : quatOpI ^ ((2 : ℕ) + j - i : ZMod 4).val =
          quatOpI ^ (2 + 3 * i.val + j.val) := by
        rw [quatOpI_pow_mod_four, quatOpI_pow_mod_four (2 + 3 * i.val + j.val), h2sub i j]
      rw [hpow, pow_add, pow_add, ← quatOpJ_sq, mul_assoc quatOpJ quatOpJ,
        ← quatOpI_pow_mul_quatOpJ]
      group

/-- Embedding `Multiplicative (ZMod 4) →* QuaternionGroup 2` of $T = \langle I \rangle \cong
\mathbb{Z}/4\mathbb{Z}$ into $Q_8$. -/
def quatTorusEmbed : Multiplicative (ZMod 4) →* QuaternionGroup 2 where
  toFun t := QuaternionGroup.a (Multiplicative.toAdd t)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Unitary character $\chi_+(I^k) = i^k$ on `Multiplicative (ZMod 4)`. -/
def quatCharPos : Multiplicative (ZMod 4) →* Circle where
  toFun t := circleI ^ (Multiplicative.toAdd t).val
  map_one' := by
    change circleI ^ (0 : ZMod 4).val = 1
    simp
  map_mul' x y := by
    change circleI ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
      circleI ^ (Multiplicative.toAdd x).val * circleI ^ (Multiplicative.toAdd y).val
    have hmod : ∀ a b : ZMod 4, (a + b).val % 4 = (a.val + b.val) % 4 := by decide
    have hp : ∀ n : ℕ, circleI ^ n = circleI ^ (n % 4) := fun n ↦ by
      conv_lhs => rw [← Nat.div_add_mod n 4]
      rw [pow_add, pow_mul, circleI_pow_four, one_pow, one_mul]
    rw [← pow_add, hp, hp ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val),
      hmod (Multiplicative.toAdd x) (Multiplicative.toAdd y)]

/-- Inverse unitary character $\chi_-(I^k) = i^{-k}$ on `Multiplicative (ZMod 4)`. -/
def quatCharNeg : Multiplicative (ZMod 4) →* Circle := quatCharPos⁻¹

private def fin4EquivMultZMod4 : Fin 4 ≃ Multiplicative (ZMod 4) where
  toFun k := Multiplicative.ofAdd (k.val : ZMod 4)
  invFun t := ⟨(Multiplicative.toAdd t).val, ZMod.val_lt _⟩
  left_inv k := Fin.ext (ZMod.val_natCast_of_lt k.isLt)
  right_inv t := congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val (Multiplicative.toAdd t))

private lemma quatOrbit_coord (k : Fin 4) (v : EuclideanSpace ℂ (Fin 2)) : (quatRep (quatTorusEmbed
    (fin4EquivMultZMod4 k)) v) 0 = (Complex.I ^ k.val) * v 0 ∧ (quatRep (quatTorusEmbed
    (fin4EquivMultZMod4 k)) v) 1 = ((-Complex.I) ^ k.val) * v 1 := by
  have hk : ((k.val : ZMod 4)).val = k.val := ZMod.val_natCast_of_lt k.isLt
  have heq : quatRep (quatTorusEmbed (fin4EquivMultZMod4 k)) =
      diagUnitary2 (circleI ^ k.val, (-circleI) ^ k.val) := by
    change diagUnitary2 (circleI, -circleI) ^ (k.val : ZMod 4).val = _
    rw [hk, ← map_pow]
    rfl
  rw [heq]
  refine ⟨?_, ?_⟩
  · change Circle.coeHom (circleI ^ k.val) * v 0 = Complex.I ^ k.val * v 0
    rw [map_pow]
    rfl
  · change Circle.coeHom ((-circleI) ^ k.val) * v 1 = (-Complex.I) ^ k.val * v 1
    rw [map_pow, coeHom_neg]
    rfl

private lemma toricMatrixIntegral_quat_fin4_sum (χ : Multiplicative (ZMod 4) →* Circle) (v₁ v₂ :
    EuclideanSpace ℂ (Fin 2)) : toricMatrixIntegral quatRep quatTorusEmbed Measure.count χ v₁ v₂ =
    ∑ k : Fin 4, (v₂ 0 * starRingEnd ℂ (Complex.I ^ k.val * v₁ 0) + v₂ 1 * starRingEnd ℂ
    ((-Complex.I) ^ k.val * v₁ 1)) * Circle.coeHom (χ (fin4EquivMultZMod4 k)) := by
  rw [toricMatrixIntegral_count, ← Fintype.sum_equiv fin4EquivMultZMod4
    (fun k : Fin 4 ↦ inner ℂ (quatRep (quatTorusEmbed (fin4EquivMultZMod4 k)) v₁) v₂ *
      Circle.coeHom (χ (fin4EquivMultZMod4 k)))
    (fun t ↦ inner ℂ (quatRep (quatTorusEmbed t) v₁) v₂ * Circle.coeHom (χ t)) (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply,
    (quatOrbit_coord k v₁).1, (quatOrbit_coord k v₁).2]

/-- **Explicit evaluation of `toricMatrixIntegral` on $Q_8$ for $\chi_-(I^k) = i^{-k}$**: the
pairing factors cleanly as the rank-1 Hermitian form `4 * star (v₁ 1) * v₂ 1`. -/
theorem toricMatrixIntegral_quatCharNeg (v₁ v₂ : EuclideanSpace ℂ (Fin 2)) : toricMatrixIntegral
    quatRep quatTorusEmbed Measure.count quatCharNeg v₁ v₂ = 4 * star (v₁ 1) * v₂ 1 := by
  rw [toricMatrixIntegral_quat_fin4_sum, Fin.sum_univ_four]
  have hc : ∀ k : Fin 4,
      Circle.coeHom (quatCharNeg (fin4EquivMultZMod4 k)) = (starRingEnd ℂ Complex.I) ^ k.val := by
    intro k
    have hk : ((k.val : ZMod 4)).val = k.val := ZMod.val_natCast_of_lt k.isLt
    change (((circleI ^ (k.val : ZMod 4).val)⁻¹ : Circle) : ℂ) = _
    rw [hk, Circle.coe_inv_eq_conj, Circle.coe_pow, map_pow]
    rfl
  rw [hc 0, hc 1, hc 2, hc 3]
  have h3val : (3 : Fin 4).val = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3val, map_mul, map_neg, conj_I,
    Complex.star_def, pow_zero, pow_succ, Complex.I_mul_I, neg_mul, mul_neg, one_mul, mul_one,
    neg_neg]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Explicit evaluation of `toricMatrixIntegral` on $Q_8$ for $\chi_+(I^k) = i^k$**: the pairing
factors cleanly as `4 * star (v₁ 0) * v₂ 0`. -/
theorem toricMatrixIntegral_quatCharPos (v₁ v₂ : EuclideanSpace ℂ (Fin 2)) : toricMatrixIntegral
    quatRep quatTorusEmbed Measure.count quatCharPos v₁ v₂ = 4 * star (v₁ 0) * v₂ 0 := by
  rw [toricMatrixIntegral_quat_fin4_sum, Fin.sum_univ_four]
  have hc : ∀ k : Fin 4,
      Circle.coeHom (quatCharPos (fin4EquivMultZMod4 k)) = Complex.I ^ k.val := fun k ↦ by
    have hk : ((k.val : ZMod 4)).val = k.val := ZMod.val_natCast_of_lt k.isLt
    change Circle.coeHom (circleI ^ (k.val : ZMod 4).val) = _
    rw [hk, map_pow]
    rfl
  rw [hc 0, hc 1, hc 2, hc 3]
  have h3val : (3 : Fin 4).val = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3val, map_mul, map_neg, conj_I,
    Complex.star_def, pow_zero, pow_succ, Complex.I_mul_I, neg_mul, mul_neg, one_mul, mul_one,
    neg_neg]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Basis evaluations of the $Q_8$ toric pairing (`= 4` on `stdBasis0`, `= 0` on `stdBasis1`). -/
theorem toricMatrixIntegral_quatCharPos_basis : toricMatrixIntegral quatRep quatTorusEmbed
    Measure.count quatCharPos stdBasis0 stdBasis0 = 4 ∧ toricMatrixIntegral quatRep quatTorusEmbed
    Measure.count quatCharPos stdBasis1 stdBasis1 = 0 := by
  rw [toricMatrixIntegral_quatCharPos, toricMatrixIntegral_quatCharPos]
  have h0 : stdBasis0 0 = 1 := rfl
  have h1 : stdBasis1 0 = 0 := rfl
  rw [h0, h1]
  simp

/-- Normalized Haar probability measure on `Circle`. -/
abbrev circleHaar : Measure Circle :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)

/-- Total real mass of `circleHaar` equals `1`. -/
theorem circleHaar_real_univ : circleHaar.real Set.univ = 1 := by
  have h1 : circleHaar (⊤ : TopologicalSpace.PositiveCompacts Circle) = 1 :=
    Measure.haarMeasure_self
  have htop : ((⊤ : TopologicalSpace.PositiveCompacts Circle) : Set Circle) = Set.univ := rfl
  rw [htop] at h1
  simp [Measure.real, h1]

/-- Continuous 2-dimensional unitary representation $z \mapsto \mathrm{diag}(z, 1)$ of `Circle`. -/
def circleStdRep : UnitaryRep Circle (EuclideanSpace ℂ (Fin 2)) :=
  diagUnitary2.comp (MonoidHom.prod (MonoidHom.id Circle) 1)

/-- **Continuous circle torus witness**: on `T = Circle` with `circleHaar` and `id`,
`toricMatrixIntegral` evaluates to `star (v₁ 0) * v₂ 0`. -/
theorem toricMatrixIntegral_circleStd (v₁ v₂ : EuclideanSpace ℂ (Fin 2)) : toricMatrixIntegral
    circleStdRep (MonoidHom.id Circle) circleHaar (MonoidHom.id Circle) v₁ v₂ = star (v₁ 0) * v₂ 0
    := by
  unfold toricMatrixIntegral
  have hfun : (fun z : Circle ↦ inner ℂ (circleStdRep (MonoidHom.id Circle z) v₁) v₂ *
      Circle.coeHom (MonoidHom.id Circle z)) =
      fun z : Circle ↦ star (v₁ 0) * v₂ 0 + (star (v₁ 1) * v₂ 1) * Circle.coeHom z := by
    ext z
    dsimp only [MonoidHom.id_apply]
    rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply]
    have hc0 : (circleStdRep z v₁) 0 = Circle.coeHom z * v₁ 0 := rfl
    have hc1 : (circleStdRep z v₁) 1 = v₁ 1 := one_mul (v₁ 1)
    rw [hc0, hc1, map_mul, ← Complex.star_def]
    have halg : (v₂ 0 * (star (Circle.coeHom z) * star (v₁ 0)) + v₂ 1 * star (v₁ 1)) *
        Circle.coeHom z = star (v₁ 0) * v₂ 0 * (star (Circle.coeHom z) * Circle.coeHom z) +
          (star (v₁ 1) * v₂ 1) * Circle.coeHom z := by ring
    rw [halg, circle_star_mul_coeHom, mul_one]
  have hcont_coe : Continuous (fun z : Circle ↦ Circle.coeHom z) := continuous_induced_dom
  have hi_id : Integrable (fun z : Circle ↦ (star (v₁ 1) * v₂ 1) * Circle.coeHom z) circleHaar :=
    Integrable.const_mul
      (hcont_coe.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) _
  rw [hfun, integral_add (integrable_const _) hi_id, integral_const, integral_const_mul]
  have hid_ne : MonoidHom.id Circle ≠ 1 :=
    fun h ↦ Circle.exp_pi_ne_one (congrArg (fun f : Circle →* Circle ↦ f (Circle.exp Real.pi)) h)
  have hzero : ∫ z : Circle, Circle.coeHom z ∂circleHaar = 0 :=
    integral_unitaryChar_eq_zero_of_ne_one circleHaar hid_ne
  rw [hzero, mul_zero, add_zero, circleHaar_real_univ, one_smul]

private def dualEuclideanFin2Equiv : (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun ℓ i := ℓ (EuclideanSpace.single i 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    { toFun := fun v ↦ f 0 * v 0 + f 1 * v 1
      map_add' := fun u w ↦ by
        change f 0 * (u 0 + w 0) + f 1 * (u 1 + w 1) = _
        ring
      map_smul' := fun c u ↦ by
        change f 0 * (c * u 0) + f 1 * (c * u 1) = c * (f 0 * u 0 + f 1 * u 1)
        ring }
  left_inv ℓ := LinearMap.ext fun v ↦ by
    change ℓ (EuclideanSpace.single 0 1) * v 0 + ℓ (EuclideanSpace.single 1 1) * v 1 = ℓ v
    have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 :=
      PiLp.ext (Fin.forall_fin_two.mpr
        ⟨by simp [EuclideanSpace.single], by simp [EuclideanSpace.single]⟩)
    conv_rhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  right_inv f := funext (Fin.forall_fin_two.mpr
    ⟨by simp [EuclideanSpace.single], by simp [EuclideanSpace.single]⟩)

/-- **Sharpness in multiplicity two (part 1)**: trivial action on `EuclideanSpace ℂ (Fin 2)` has
`Module.finrank ℂ (ToricLinearSpace ...) = 2`. -/
theorem finrank_toricLinearSpace_trivial_fin2 {G T : Type*} [Group G] [Group T] (ι : T →* G) :
    Module.finrank ℂ (ToricLinearSpace (1 : UnitaryRep G (EuclideanSpace ℂ (Fin 2))) ι (1 : T →*
    Circle)) = 2 := by
  have htop :
      ToricLinearSpace (1 : UnitaryRep G (EuclideanSpace ℂ (Fin 2))) ι (1 : T →* Circle) = ⊤ := by
    ext ℓ
    simp [ToricLinearSpace]
  rw [htop, finrank_top, dualEuclideanFin2Equiv.finrank_eq, Module.finrank_fin_fun]

/-- **Sharpness in multiplicity two (part 2)**: on `EuclideanSpace ℂ (Fin 2)` (`finrank = 2`), the
standard invariant inner product does not factor through any single linear functional `ℓ`. -/
theorem not_exists_rankOne_inner_fin2 : (¬ ∃ (c : ℂ) (ℓ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] ℂ), ∀ v :
    EuclideanSpace ℂ (Fin 2), inner ℂ v v = c * ((‖ℓ v‖ ^ 2 : ℝ) : ℂ)) ∧ (¬ ∃ ℓ : EuclideanSpace ℂ
    (Fin 2) →ₗ[ℂ] ℂ, ∀ v : EuclideanSpace ℂ (Fin 2), inner ℂ v v = ((‖ℓ v‖ ^ 2 : ℝ) : ℂ)) := by
  have hmain : ¬ ∃ (c : ℂ) (ℓ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] ℂ),
      ∀ v : EuclideanSpace ℂ (Fin 2), inner ℂ v v = c * ((‖ℓ v‖ ^ 2 : ℝ) : ℂ) := by
    rintro ⟨c, ℓ, hfac⟩
    have he0_inner : inner ℂ stdBasis0 stdBasis0 = (1 : ℂ) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      change (1 : ℂ) * star (1 : ℂ) + (0 : ℂ) * star (0 : ℂ) = 1
      simp
    have hℓ0 : ℓ stdBasis0 ≠ 0 := fun h0 ↦ by
      have h := hfac stdBasis0
      rw [he0_inner, h0, norm_zero, sq, mul_zero, ofReal_zero, mul_zero] at h
      exact one_ne_zero h
    let w : EuclideanSpace ℂ (Fin 2) := (ℓ stdBasis1) • stdBasis0 - (ℓ stdBasis0) • stdBasis1
    have hℓw : ℓ w = 0 := by
      simp only [w, map_sub, map_smul, smul_eq_mul]
      ring
    have hw_ne : w ≠ 0 := fun hw0 ↦ hℓ0 (neg_eq_zero.mp (by
      have hw1 : w 1 = 0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 1) hw0
      have hw1_val : w 1 = -ℓ stdBasis0 := by
        change (ℓ stdBasis1) * (0 : ℂ) - (ℓ stdBasis0) * (1 : ℂ) = -ℓ stdBasis0
        ring
      exact hw1_val.symm.trans hw1))
    have hfw := hfac w
    rw [hℓw, norm_zero, sq, mul_zero, ofReal_zero, mul_zero] at hfw
    exact hw_ne (inner_self_eq_zero.mp hfw)
  exact ⟨hmain, fun ⟨ℓ, hfac⟩ ↦ hmain ⟨1, ℓ, fun v ↦ by simpa using hfac v⟩⟩

/-- **Sharpness under central-character mismatch**: on `quatRep` (`I² = -1` acting by `-1`),
pairing against the trivial character `1` yields `toricMatrixIntegral = 0` and `ToricLinearSpace =
⊥`. -/
theorem quatRep_toricMatrixIntegral_trivialChar_eq_zero : (∀ v₁ v₂ : EuclideanSpace ℂ (Fin 2),
    toricMatrixIntegral quatRep quatTorusEmbed Measure.count (1 : Multiplicative (ZMod 4) →*
    Circle) v₁ v₂ = 0) ∧ ToricLinearSpace quatRep quatTorusEmbed (1 : Multiplicative (ZMod 4) →*
    Circle) = ⊥ := by
  have hz : ∀ v : EuclideanSpace ℂ (Fin 2),
      quatRep (quatTorusEmbed (Multiplicative.ofAdd (2 : ZMod 4))) v = (-1 : ℂ) • v := fun v ↦ by
    have hsq : quatRep (quatTorusEmbed (Multiplicative.ofAdd (2 : ZMod 4))) =
        diagUnitary2 (-1, -1) := quatOpI_sq
    rw [hsq]
    exact PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  have hne : (-1 : ℂ) ≠ Circle.coeHom
      ((1 : Multiplicative (ZMod 4) →* Circle) (Multiplicative.ofAdd 2)) := by
    rw [MonoidHom.one_apply, map_one]
    exact fun h ↦ by norm_num at h
  exact ⟨toricMatrixIntegral_eq_zero_of_scalar_mismatch quatRep quatTorusEmbed Measure.count 1
      hz hne,
    toricLinearSpace_eq_bot_of_scalar_mismatch quatRep quatTorusEmbed 1 hz hne⟩
end ConcreteWitnesses
end Automorphic.LocalPairing
