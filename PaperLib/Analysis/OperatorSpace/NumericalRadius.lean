module

public import PaperLib.Analysis.CStarAlgebra.PureState
public import PaperLib.Analysis.OperatorSpace.KadisonSchwarz
public import Mathlib.Analysis.Complex.Circle

import PaperLib.Analysis.OperatorSpace.UniversalCStar
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.PartitionOfUnity
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Numerical Radius and Ando's 1973 Theorem in Unital C⋆-Algebras

This module develops the numerical-radius-at-most-one condition in arbitrary unital complex
$C^*$-algebras and establishes Ando's 1973 $2 \times 2$ block-positivity characterization in both
arbitrary-algebra ($\varepsilon$-perturbed) and finite-dimensional (exact) forms.

## Main declarations

- `CStarAlgebra.HasNumericalRadiusLeOne`, `CStarAlgebra.hasNumericalRadiusLeOne_def`,
  `CStarAlgebra.hasNumericalRadiusLeOne_iff`,
  `CStarAlgebra.hasNumericalRadiusLeOne_iff_forall_circle`,
  `CStarAlgebra.hasNumericalRadiusLeOne_iff_forall_stateSpace`,
  `CStarAlgebra.hasNumericalRadiusLeOne_of_norm_le_one`,
  `CStarAlgebra.norm_le_two_of_hasNumericalRadiusLeOne`,
  `CStarAlgebra.HasNumericalRadiusLeOne.map`,
  `CStarAlgebra.not_hasNumericalRadiusLeOne_two_one`.
- `CStarAlgebra.conjugate_nonneg_cstar`, `CStarAlgebra.exists_unitary_approx_partition`.
- `CStarAlgebra.hasNumericalRadiusLeOne_iff_forall_pos_exists_twoByTwo_nonneg` (arbitrary unital
  $C^*$-algebra $\varepsilon$-Ando theorem),
  `CStarAlgebra.hasNumericalRadiusLeOne_iff_exists_twoByTwo_nonneg_of_finiteDimensional` (exact
  Ando 1973 theorem on finite-dimensional unital $C^*$-algebras).

## Source correspondence

- T. Ando, *Structure of operators with numerical radius one*, Acta Sci. Math. (Szeged) **34**
  (1973), 11–15.
-/

@[expose] public section
noncomputable section
open scoped CStarAlgebra ComplexOrder InnerProductSpace Topology

namespace CStarAlgebra

/-! ### Section 1: Numerical Radius Condition -/

section NumericalRadius

variable {A : Type*} [CStarAlgebra A] [PartialOrder A]

/-- An element `x` of a unital $C^*$-algebra `A` has **numerical radius at most `1`** if the real
part of every rotation $e^{i\theta} x$ is bounded above by `1`. -/
def HasNumericalRadiusLeOne (x : A) : Prop :=
  ∀ θ : ℝ,
    (1 / 2 : ℂ) • (Complex.exp (θ * Complex.I) • x +
      Complex.exp (-(θ * Complex.I)) • star x) ≤ 1

/-- Definitional unfolding of `CStarAlgebra.HasNumericalRadiusLeOne`. -/
theorem hasNumericalRadiusLeOne_def (x : A) :
    HasNumericalRadiusLeOne x ↔
      ∀ θ : ℝ, (1 / 2 : ℂ) • (Complex.exp (θ * Complex.I) • x +
        Complex.exp (-(θ * Complex.I)) • star x) ≤ 1 := Iff.rfl

/-- Characterization of `CStarAlgebra.HasNumericalRadiusLeOne`. -/
@[simp, grind =] theorem hasNumericalRadiusLeOne_iff (x : A) :
    HasNumericalRadiusLeOne x ↔
      ∀ θ : ℝ, (1 / 2 : ℂ) • (Complex.exp (θ * Complex.I) • x +
        Complex.exp (-(θ * Complex.I)) • star x) ≤ 1 := Iff.rfl

private lemma star_exp_real_mul_I (θ : ℝ) :
    star (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
  rw [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

/-- Equivalence of `HasNumericalRadiusLeOne x` with the circle-parameterized inequality
$\frac{1}{2}(\zeta x + \bar{\zeta} x^*) \le 1$ for all $\zeta \in S^1$. -/
theorem hasNumericalRadiusLeOne_iff_forall_circle {x : A} :
    HasNumericalRadiusLeOne x ↔
      ∀ ζ : Circle, (1 / 2 : ℂ) • ((ζ : ℂ) • x + star (ζ : ℂ) • star x) ≤ 1 := by
  refine ⟨fun h ζ ↦ ?_, fun h θ ↦ ?_⟩
  · have harg : Complex.exp ((Complex.arg (ζ : ℂ) : ℂ) * Complex.I) = (ζ : ℂ) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (ζ : ℂ)
      rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h1
      exact h1
    have hθ := h (Complex.arg (ζ : ℂ))
    rwa [← star_exp_real_mul_I, harg] at hθ
  · have hζ := h (Circle.exp θ)
    simpa only [Circle.coe_exp, star_exp_real_mul_I] using hζ

variable [StarOrderedRing A]

private lemma map_star_state {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {φ : WeakDual ℂ B} (hφ : φ ∈ TauCeti.stateSpace B) (a : B) :
    φ (star a) = star (φ a) := by
  obtain ⟨ω, -, rfl⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hφ
  exact map_star ω a

/-- State-space characterization: `HasNumericalRadiusLeOne x` holds iff `‖φ x‖ ≤ 1` for every state
`φ ∈ TauCeti.stateSpace A`. -/
theorem hasNumericalRadiusLeOne_iff_forall_stateSpace {x : A} :
    HasNumericalRadiusLeOne x ↔ ∀ φ ∈ TauCeti.stateSpace A, ‖φ x‖ ≤ 1 := by
  rw [hasNumericalRadiusLeOne_iff_forall_circle]
  refine ⟨fun h φ hφ ↦ ?_, fun h ζ ↦ ?_⟩
  · by_cases hx0 : φ x = 0
    · rw [hx0, norm_zero]; exact zero_le_one
    · have hn0 : ‖φ x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      let ζ : Circle := ⟨star (φ x) / (‖φ x‖ : ℂ), mem_sphere_zero_iff_norm.2 <| by
        rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self hn0]⟩
      let w : ℂ := ζ
      have hwmul : w * φ x = (‖φ x‖ : ℂ) := by
        change (star (φ x) / (‖φ x‖ : ℂ)) * φ x = (‖φ x‖ : ℂ)
        rw [div_mul_eq_mul_div, RCLike.star_def, RCLike.conj_mul, sq]
        exact mul_div_cancel_right₀ (‖φ x‖ : ℂ) (Complex.ofReal_ne_zero.mpr hn0)
      have hnn := TauCeti.map_nonneg_of_mem_stateSpace hφ (sub_nonneg.mpr (h ζ))
      have heval : φ (1 - (1 / 2 : ℂ) • (w • x + star w • star x)) =
          (1 - ‖φ x‖ : ℝ) := by
        change (WeakDual.toStrongDual φ)
          (1 - (1 / 2 : ℂ) • (w • x + star w • star x)) = _
        rw [map_sub, map_smul, map_add, map_smul, map_smul,
          WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
          TauCeti.map_one_of_mem_stateSpace hφ, map_star_state hφ x, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, ← star_mul', hwmul, Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      change φ (1 - (1 / 2 : ℂ) • (w • x + star w • star x)) ≥ 0 at hnn
      rw [heval] at hnn
      have hre : 0 ≤ (1 - ‖φ x‖ : ℝ) := by simpa using (Complex.nonneg_iff.mp hnn).1
      linarith
  · rw [← sub_nonneg, TauCeti.nonneg_iff_forall_stateSpace_nonneg]
    intro φ hφ
    let w : ℂ := ζ
    have heval : φ (1 - (1 / 2 : ℂ) • (w • x + star w • star x)) =
        ((1 - (w * φ x).re : ℝ) : ℂ) := by
      change (WeakDual.toStrongDual φ)
        (1 - (1 / 2 : ℂ) • (w • x + star w • star x)) = _
      rw [map_sub, map_smul, map_add, map_smul, map_smul,
        WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
        TauCeti.map_one_of_mem_stateSpace hφ, map_star_state hφ x, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, ← star_mul', RCLike.star_def, Complex.add_conj]
      push_cast; ring
    change 0 ≤ φ (1 - (1 / 2 : ℂ) • (w • x + star w • star x))
    rw [heval, Complex.nonneg_iff]
    refine ⟨?_, by simp⟩
    have hre_le : (w * φ x).re ≤ 1 := by
      calc (w * φ x).re ≤ ‖w * φ x‖ := Complex.re_le_norm _
        _ = ‖φ x‖ := by rw [norm_mul, show ‖w‖ = 1 from Circle.norm_coe ζ, one_mul]
        _ ≤ 1 := h φ hφ
    simp only [Complex.ofReal_re]; linarith

/-- Every contraction (`‖x‖ ≤ 1`) has numerical radius at most `1`. -/
theorem hasNumericalRadiusLeOne_of_norm_le_one {x : A} (hx : ‖x‖ ≤ 1) :
    HasNumericalRadiusLeOne x :=
  hasNumericalRadiusLeOne_iff_forall_stateSpace.mpr fun _ hφ ↦
    (TauCeti.norm_apply_le_of_mem_stateSpace hφ x).trans hx

/-- Every element with numerical radius at most `1` satisfies `‖x‖ ≤ 2`. -/
theorem norm_le_two_of_hasNumericalRadiusLeOne {x : A} (hx : HasNumericalRadiusLeOne x) :
    ‖x‖ ≤ 2 := by
  rw [hasNumericalRadiusLeOne_iff_forall_circle] at hx
  have h1 : (realPart x : A) ≤ 1 := by
    have h := hx 1
    rw [realPart_apply_coe, ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_ofNat,
      ← one_div]
    simpa only [Circle.coe_one, one_smul, star_one] using h
  have h2 : -(realPart x : A) ≤ 1 := by
    have h := hx (-1)
    rw [realPart_apply_coe, ← Complex.coe_smul, Complex.ofReal_inv, Complex.ofReal_ofNat,
      ← one_div, ← smul_neg, neg_add]
    simpa only [Circle.coe_neg, Circle.coe_one, star_neg, star_one, neg_smul, one_smul] using h
  have h3 : (imaginaryPart x : A) ≤ 1 := by
    let im1 : Circle := ⟨-Complex.I, mem_sphere_zero_iff_norm.2 (by simp)⟩
    have him1 : (im1 : ℂ) = -Complex.I := rfl
    have h := hx im1
    rw [him1, RCLike.star_def, map_neg, Complex.conj_I, neg_neg] at h
    have heq : (1 / 2 : ℂ) • ((-Complex.I) • x + Complex.I • star x) =
        (imaginaryPart x : A) := by
      rw [imaginaryPart_apply_coe, ← Complex.coe_smul (2 : ℝ)⁻¹, Complex.ofReal_inv,
        Complex.ofReal_ofNat, smul_add, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul,
        smul_smul, sub_eq_add_neg, ← neg_smul,
        show (1 / 2 : ℂ) * (-Complex.I) = (-Complex.I) * (2 : ℂ)⁻¹ by ring,
        show (1 / 2 : ℂ) * Complex.I = -((-Complex.I) * (2 : ℂ)⁻¹) by ring]
    rwa [heq] at h
  have h4 : -(imaginaryPart x : A) ≤ 1 := by
    let im2 : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.2 (by simp)⟩
    have him2 : (im2 : ℂ) = Complex.I := rfl
    have h := hx im2
    rw [him2, RCLike.star_def, Complex.conj_I] at h
    have heq : (1 / 2 : ℂ) • (Complex.I • x + (-Complex.I) • star x) =
        -(imaginaryPart x : A) := by
      rw [imaginaryPart_apply_coe, ← Complex.coe_smul (2 : ℝ)⁻¹, Complex.ofReal_inv,
        Complex.ofReal_ofNat, neg_smul Complex.I ((2 : ℂ)⁻¹ • (x - star x)), neg_neg,
        smul_add, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul,
        sub_eq_add_neg, ← neg_smul,
        show (1 / 2 : ℂ) * Complex.I = Complex.I * (2 : ℂ)⁻¹ by ring,
        show (1 / 2 : ℂ) * (-Complex.I) = -(Complex.I * (2 : ℂ)⁻¹) by ring]
    rwa [heq] at h
  have hnorm_sa : ∀ y : A, IsSelfAdjoint y → y ≤ 1 → -y ≤ 1 → ‖y‖ ≤ 1 := fun y hy hle hge ↦ by
    have hnn : 0 ≤ 1 + y := by simpa [sub_neg_eq_add] using sub_nonneg.mpr hge
    rcases subsingleton_or_nontrivial A with _ | _
    · rw [Subsingleton.elim y 0, norm_zero]; exact zero_le_one
    · have : IsStarNormal y := hy.isStarNormal
      obtain ⟨φ, hφ, hφy⟩ := TauCeti.exists_mem_extremePoints_stateSpace_norm_eq y
      rw [← hφy]
      have him : (φ y).im = 0 :=
        TauCeti.isSelfAdjoint_iff_forall_extremePoints_im_eq_zero.mp hy φ hφ
      have hre1 : (φ y).re ≤ 1 := by
        have hpos := TauCeti.map_nonneg_of_mem_stateSpace hφ.1 (sub_nonneg.mpr hle)
        have hv : φ (1 - y) = 1 - φ y := by
          change (WeakDual.toStrongDual φ) (1 - y) = _
          rw [map_sub, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
            TauCeti.map_one_of_mem_stateSpace hφ.1]
        rw [hv, Complex.nonneg_iff] at hpos; simp at hpos; linarith
      have hre2 : -1 ≤ (φ y).re := by
        have hpos := TauCeti.map_nonneg_of_mem_stateSpace hφ.1 hnn
        have hv : φ (1 + y) = 1 + φ y := by
          change (WeakDual.toStrongDual φ) (1 + y) = _
          rw [map_add, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
            TauCeti.map_one_of_mem_stateSpace hφ.1]
        rw [hv, Complex.nonneg_iff] at hpos; simp at hpos; linarith
      have hnorm_eq : ‖φ y‖ = |(φ y).re| := by
        conv_lhs => rw [← Complex.re_add_im (φ y), him]
        simp [Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm_eq, abs_le]; exact ⟨hre2, hre1⟩
  have hr := hnorm_sa (realPart x : A) (realPart x).2 h1 h2
  have hi := hnorm_sa (imaginaryPart x : A) (imaginaryPart x).2 h3 h4
  calc ‖x‖ = ‖(realPart x : A) + Complex.I • (imaginaryPart x : A)‖ := by
        rw [realPart_add_I_smul_imaginaryPart]
    _ ≤ ‖(realPart x : A)‖ + ‖Complex.I • (imaginaryPart x : A)‖ := norm_add_le _ _
    _ = ‖(realPart x : A)‖ + ‖(imaginaryPart x : A)‖ := by
        rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ 1 + 1 := add_le_add hr hi
    _ = 2 := by norm_num

/-- Unital `⋆`-algebra homomorphisms preserve `HasNumericalRadiusLeOne`. -/
theorem HasNumericalRadiusLeOne.map {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (π : A →⋆ₐ[ℂ] B) {x : A} (hx : HasNumericalRadiusLeOne x) :
    HasNumericalRadiusLeOne (π x) := fun θ ↦ by
  have h := map_nonneg π (sub_nonneg.mpr (hx θ))
  rw [map_sub, map_one, map_smul, map_add, map_smul, map_smul, map_star, sub_nonneg] at h
  exact h

/-- Negative witness: in any nontrivial unital $C^*$-algebra `A`, `(2 : A)` does not have numerical
radius at most `1`. -/
theorem not_hasNumericalRadiusLeOne_two_one [Nontrivial A] :
    ¬ HasNumericalRadiusLeOne ((2 : ℂ) • (1 : A)) := fun h ↦ by
  have h0 := h 0
  have heq : (1 / 2 : ℂ) • (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) • ((2 : ℂ) • (1 : A)) +
      Complex.exp (-(((0 : ℝ) : ℂ) * Complex.I)) • star ((2 : ℂ) • (1 : A))) =
      (2 : ℂ) • (1 : A) := by
    simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, star_smul,
      star_one, show star (2 : ℂ) = 2 by norm_num, smul_add, smul_smul]
    rw [← add_smul]
    norm_num
  rw [heq] at h0
  have hnn : (0 : A) ≤ -1 := by
    have := sub_nonneg.mpr h0
    rwa [show (1 : A) - (2 : ℂ) • (1 : A) = -1 by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]; abel] at this
  have h1 : (1 : A) = 0 := le_antisymm (neg_nonneg.mp hnn) zero_le_one
  exact one_ne_zero h1

end NumericalRadius

/-! ### Section 2: Unitary Partition Approximation and Ando's 1973 Theorem -/

section AndoTheorem

/-- Conjugating a positive element `a ≥ 0` in a unital $C^*$-algebra `B` by any `r : B` preserves
positivity: `0 ≤ star r * a * r`. -/
theorem conjugate_nonneg_cstar {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {a : B} (ha : 0 ≤ a) (r : B) : 0 ≤ star r * a * r := by
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  have h : star r * (star b * b) * r = star (b * r) * (b * r) := by
    rw [star_mul]; noncomm_ring
  rw [h]; exact star_mul_self_nonneg (b * r)

/-- Unitary partition approximation: any unitary `u` in a unital $C^*$-algebra `B` can be
norm-approximated within `δ > 0` by a finite positive-partition combination `∑ k, ζ k • p k` with
`ζ k ∈ S¹`, `0 ≤ p k`, `∑ k, p k = 1`, where each `p k` commutes with every element commuting with
both `u` and `star u`. -/
theorem exists_unitary_approx_partition {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {u : B} (hu : u ∈ unitary B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (ζ : Fin m → Circle) (p : Fin m → B),
      (∀ k, 0 ≤ p k) ∧ (∑ k, p k = 1) ∧ ‖u - ∑ k, (ζ k : ℂ) • p k‖ ≤ δ ∧
      (∀ y : B, Commute u y → Commute (star u) y → ∀ k, Commute (p k) y) := by
  classical
  have hu_norm : IsStarNormal u :=
    ⟨by rw [commute_iff_eq, (Unitary.mem_iff.mp hu).1, (Unitary.mem_iff.mp hu).2]⟩
  let X := spectrum ℂ u
  let φ : C(X, ℂ) →⋆ₐ[ℂ] B := cfcHom hu_norm
  have hspec_norm : ∀ z : X, ‖(z : ℂ)‖ = 1 := fun z ↦ by
    let f : C(X, ℂ) := star (ContinuousMap.restrict X (ContinuousMap.id ℂ)) *
      ContinuousMap.restrict X (ContinuousMap.id ℂ) - 1
    have hφf : φ f = 0 := by
      dsimp only [f, φ, X]
      rw [map_sub, map_mul, map_star, map_one, cfcHom_id hu_norm,
        (Unitary.mem_iff.mp hu).1, sub_self]
    have hnf : ‖f‖ = 0 := by
      have h := norm_cfcHom u f hu_norm
      simpa [φ, hφf] using h.symm
    have hf0 : f z = 0 := by
      have hle : ‖f z‖ ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f z
      rw [hnf] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have hmul : star (z : ℂ) * (z : ℂ) = 1 := sub_eq_zero.mp hf0
    have hsq : ‖(z : ℂ)‖ * ‖(z : ℂ)‖ = 1 := by
      rw [← CStarRing.norm_star_mul_self, hmul, norm_one]
    nlinarith [norm_nonneg (z : ℂ)]
  let U : X → Set X := fun z ↦ {w : X | ‖(w : ℂ) - (z : ℂ)‖ < δ}
  have hU_open (z : X) : IsOpen (U z) :=
    isOpen_lt ((continuous_subtype_val.sub continuous_const).norm) continuous_const
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open
    (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, by simp [U, hδ]⟩)
  let e := t.equivFin
  let s : Fin t.card → Set X := fun k ↦ U (e.symm k).1
  have hs_cov : (Set.univ : Set X) ⊆ ⋃ k : Fin t.card, s k := fun w hw ↦ by
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (ht hw)
    obtain ⟨hzt, hwz⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨e ⟨z, hzt⟩, by simpa [s] using hwz⟩
  obtain ⟨ρ, hρ_supp, hρ_sum, hρ_Icc, -⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact (fun k ↦ hU_open _) isCompact_univ hs_cov
  let ρC : Fin t.card → C(X, ℂ) := fun k ↦
    ⟨fun w ↦ (ρ k w : ℂ), Complex.continuous_ofReal.comp (ρ k).continuous⟩
  let ζ : Fin t.card → Circle := fun k ↦
    ⟨((e.symm k).1 : ℂ), mem_sphere_zero_iff_norm.2 (hspec_norm (e.symm k).1)⟩
  let p : Fin t.card → B := fun k ↦ φ (ρC k)
  refine ⟨t.card, ζ, p, fun k ↦ ?_, ?_, ?_, fun y hy1 hy2 k ↦ ?_⟩
  · exact map_nonneg φ (ContinuousMap.le_def.mpr fun w ↦ by
      simpa [ρC, Complex.le_def] using (hρ_Icc k w).1)
  · have hsumC : (∑ k : Fin t.card, ρC k) = 1 := by
      ext w; simp only [ContinuousMap.coe_sum, Finset.sum_apply, ρC, ContinuousMap.coe_mk,
        ContinuousMap.one_apply]
      have h1 : ∑ k : Fin t.card, ρ k w = 1 := by
        simpa [Finset.sum_apply] using hρ_sum (Set.mem_univ w)
      exact_mod_cast h1
    rw [← map_sum φ, hsumC, map_one]
  · let g : C(X, ℂ) := ContinuousMap.restrict X (ContinuousMap.id ℂ) -
      ∑ k : Fin t.card, (ζ k : ℂ) • ρC k
    have hφg : φ g = u - ∑ k : Fin t.card, (ζ k : ℂ) • p k := by
      dsimp only [g, φ, X, p]
      rw [map_sub, map_sum, cfcHom_id hu_norm]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
    rw [← hφg, norm_cfcHom u g hu_norm, ContinuousMap.norm_le _ hδ.le]
    intro w
    have hsum1 : ∑ k : Fin t.card, ρ k w = 1 := by
      simpa [Finset.sum_apply] using hρ_sum (Set.mem_univ w)
    have hsum1C : (∑ k : Fin t.card, (ρ k w : ℂ)) = 1 := by exact_mod_cast hsum1
    have hg_eq : g w = ∑ k : Fin t.card, (ρ k w : ℂ) * ((w : ℂ) - (ζ k : ℂ)) := by
      simp only [g, ContinuousMap.sub_apply, ContinuousMap.restrict_apply, ContinuousMap.id_apply,
        ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
        ρC, ContinuousMap.coe_mk, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1C,
        one_mul]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hg_eq]
    calc ‖∑ k : Fin t.card, (ρ k w : ℂ) * ((w : ℂ) - (ζ k : ℂ))‖
      _ ≤ ∑ k : Fin t.card, ‖(ρ k w : ℂ) * ((w : ℂ) - (ζ k : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin t.card, ρ k w * δ := Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_Icc k w).1]
          by_cases h0 : ρ k w = 0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left
              (hρ_supp k (subset_tsupport _ h0)).le (hρ_Icc k w).1
      _ = δ := by rw [← Finset.sum_mul, hsum1, one_mul]
  · exact hy1.cfcHom hu_norm hy2 (ρC k)

private lemma realPart_unitary_mul_le_one {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {u y : B} (hu : u ∈ unitary B)
    (hcomm : Commute u y) (hcomm_star : Commute u (star y))
    (hy : HasNumericalRadiusLeOne y) :
    (1 / 2 : ℂ) • (u * y + star y * star u) ≤ 1 := by
  have hcomm_su_y : Commute (star u) y := by
    rw [commute_iff_eq]
    have := congrArg star hcomm_star.eq
    simpa [star_mul, star_star] using this.symm
  have hcomm_su_sy : Commute (star u) (star y) := by
    rw [commute_iff_eq]
    have := congrArg star hcomm.eq
    simpa [star_mul] using this.symm
  have happrox : ∀ n : ℕ, ∃ w : B, ‖u - w‖ ≤ 1 / (n + 1 : ℝ) ∧
      0 ≤ 1 - (1 / 2 : ℂ) • (w * y + star y * star w) := fun n ↦ by
    obtain ⟨m, ζ, p, hp_nn, hp_sum, hdist, hp_comm⟩ :=
      exists_unitary_approx_partition hu (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))
    let w : B := ∑ k : Fin m, (ζ k : ℂ) • p k
    refine ⟨w, hdist, ?_⟩
    have hterm (k : Fin m) : 0 ≤ p k - (1 / 2 : ℂ) • (((ζ k : ℂ) • p k) * y +
        star y * (star (ζ k : ℂ) • p k)) := by
      let z : ℂ := ζ k
      let r : B := CFC.sqrt (p k)
      have hr_sa : star r = r := (CFC.sqrt_nonneg (p k)).isSelfAdjoint.star_eq
      have hr_sq : r * r = p k := CFC.sqrt_mul_sqrt_self (p k) (hp_nn k)
      have hr_y : Commute r y := (hp_comm y hcomm hcomm_su_y k).cfcₙ_nnreal NNReal.sqrt
      have hr_sy : Commute r (star y) :=
        (hp_comm (star y) hcomm_star hcomm_su_sy k).cfcₙ_nnreal NNReal.sqrt
      have hry : r * y * r = p k * y := by
        rw [hr_y.eq, mul_assoc, hr_sq, (hp_comm y hcomm hcomm_su_y k).eq]
      have hrsy : r * star y * r = star y * p k := by
        rw [hr_sy.eq, mul_assoc, hr_sq]
      have hcirc : 0 ≤ 1 - (1 / 2 : ℂ) • (z • y + star z • star y) :=
        sub_nonneg.mpr (hasNumericalRadiusLeOne_iff_forall_circle.mp hy (ζ k))
      have hconj := conjugate_nonneg_cstar hcirc r
      have heq : star r * (1 - (1 / 2 : ℂ) • (z • y + star z • star y)) * r =
          p k - (1 / 2 : ℂ) • ((z • p k) * y + star y * (star z • p k)) := by
        rw [hr_sa, mul_sub, sub_mul, mul_one, hr_sq, mul_smul_comm, smul_mul_assoc,
          mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
          hry, hrsy, smul_mul_assoc, mul_smul_comm]
      exact heq ▸ hconj
    have hsum : 1 - (1 / 2 : ℂ) • (w * y + star y * star w) =
        ∑ k : Fin m, (p k - (1 / 2 : ℂ) • (((ζ k : ℂ) • p k) * y +
          star y * (star (ζ k : ℂ) • p k))) := by
      rw [Finset.sum_sub_distrib, hp_sum, ← Finset.smul_sum, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
      have hsw : star w = ∑ k : Fin m, star (ζ k : ℂ) • p k := by
        simp only [w, star_sum, star_smul]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [(hp_nn k).isSelfAdjoint.star_eq]
      rw [hsw]
    rw [hsum]
    exact Finset.sum_nonneg fun k _ ↦ hterm k
  choose w hw_dist hw_nn using happrox
  have hw_lim : Filter.Tendsto w Filter.atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [norm_sub_rev] using hw_dist n
  have hlim : Filter.Tendsto (fun n ↦ 1 - (1 / 2 : ℂ) • (w n * y + star y * star (w n)))
      Filter.atTop (𝓝 (1 - (1 / 2 : ℂ) • (u * y + star y * star u))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.smul
      ((hw_lim.mul tendsto_const_nhds).add
        (tendsto_const_nhds.mul (continuous_star.tendsto _ |>.comp hw_lim))))
  rw [← sub_nonneg]
  exact isClosed_Ici.mem_of_tendsto hlim (Filter.Eventually.of_forall hw_nn)

private lemma exists_commutant_contraction_of_inner_eq {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (η₁ η₂ : H)
    (hη_inner : ∀ a b : A, ⟪π a η₁, π b η₁⟫_ℂ = ⟪π a η₂, π b η₂⟫_ℂ) :
    ∃ V : H →L[ℂ] H, ‖V‖ ≤ 1 ∧ (∀ b : A, Commute V (π b)) ∧ V η₁ = η₂ := by
  have hnorm_eq (a : A) : ‖π a η₂‖ = ‖π a η₁‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ), hη_inner a a]
  let L₁ : A →ₗ[ℂ] H :=
    { toFun := fun a ↦ π a η₁
      map_add' := fun a b ↦ by simp [map_add]
      map_smul' := fun c a ↦ by simp [map_smul] }
  let L₂ : A →ₗ[ℂ] H :=
    { toFun := fun a ↦ π a η₂
      map_add' := fun a b ↦ by simp [map_add]
      map_smul' := fun c a ↦ by simp [map_smul] }
  let K : Submodule ℂ H := (LinearMap.range L₁).topologicalClosure
  have hK_closed : IsClosed (K : Set H) := (LinearMap.range L₁).isClosed_topologicalClosure
  have : CompleteSpace K := hK_closed.completeSpace_coe
  let e₁ : A →ₗ[ℂ] K := L₁.codRestrict K fun a ↦ Submodule.le_topologicalClosure _ ⟨a, rfl⟩
  have he₁_dense : DenseRange e₁ := by
    intro ⟨v, hv⟩
    have hv' : v ∈ closure (LinearMap.range L₁ : Set H) := hv
    rw [Metric.mem_closure_iff] at hv' ⊢
    intro ε hε
    obtain ⟨w, ⟨a, rfl⟩, hdist⟩ := hv' ε hε
    exact ⟨e₁ a, ⟨a, rfl⟩, hdist⟩
  have hbound : ∀ a : A, ‖L₂ a‖ ≤ 1 * ‖e₁ a‖ := fun a ↦ by
    rw [one_mul]; exact (hnorm_eq a).le
  let VK : K →L[ℂ] H := L₂.extendOfNorm e₁
  have hVK_eq (a : A) : VK (e₁ a) = π a η₂ :=
    LinearMap.extendOfNorm_eq he₁_dense ⟨1, hbound⟩ a
  have hVK_norm : ‖VK‖ ≤ 1 := LinearMap.opNorm_extendOfNorm_le he₁_dense zero_le_one hbound
  let projK : H →L[ℂ] K := K.starProjection.codRestrict K K.starProjection_apply_mem
  have hprojK_norm : ‖projK‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    calc ‖projK v‖ = ‖K.starProjection v‖ := rfl
      _ ≤ ‖K.starProjection‖ * ‖v‖ := K.starProjection.le_opNorm v
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right K.starProjection_norm_le (norm_nonneg v)
  let V : H →L[ℂ] H := VK.comp projK
  have hV_norm : ‖V‖ ≤ 1 := by
    calc ‖V‖ ≤ ‖VK‖ * ‖projK‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul hVK_norm hprojK_norm (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hK_inv (b : A) (v : H) (hv : v ∈ K) : π b v ∈ K := by
    have hsub : (LinearMap.range L₁ : Set H) ⊆ {w : H | π b w ∈ K} := by
      rintro _ ⟨a, rfl⟩
      change π b (π a η₁) ∈ K
      have hba : π b (π a η₁) = L₁ (b * a) := by
        simp [L₁, map_mul, ContinuousLinearMap.mul_def]
      rw [hba]
      exact Submodule.le_topologicalClosure _ ⟨b * a, rfl⟩
    exact closure_minimal hsub (hK_closed.preimage (π b).continuous) hv
  have hV_comm (b : A) : Commute V (π b) := by
    rw [commute_iff_eq]; ext v
    change V (π b v) = π b (V v)
    let p : H := K.starProjection v
    let q : H := v - p
    have hpK : p ∈ K := K.starProjection_apply_mem v
    have hqO : q ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal v
    have hqbO : π b q ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      have hadj : ⟪u, π b q⟫_ℂ = ⟪π (star b) u, q⟫_ℂ := by
        rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      rw [hadj]
      exact (Submodule.mem_orthogonal _ _).mp hqO (π (star b) u) (hK_inv (star b) u hu)
    have hVq : V q = 0 := by
      have hPq : projK q = 0 := Subtype.ext (K.starProjection_apply_eq_zero_iff.mpr hqO)
      simp [V, hPq]
    have hVqb : V (π b q) = 0 := by
      have hPqb : projK (π b q) = 0 := Subtype.ext (K.starProjection_apply_eq_zero_iff.mpr hqbO)
      simp [V, hPqb]
    have hVp : V (π b p) = π b (V p) := by
      have hcont_l : Continuous (fun u : K ↦ V (π b (u : H))) :=
        V.continuous.comp ((π b).continuous.comp continuous_subtype_val)
      have hcont_r : Continuous (fun u : K ↦ π b (V (u : H))) :=
        (π b).continuous.comp (V.continuous.comp continuous_subtype_val)
      have hfun : ∀ u : K, V (π b (u : H)) = π b (V (u : H)) := fun u ↦ by
        refine he₁_dense.induction_on u (isClosed_eq hcont_l hcont_r) fun a ↦ ?_
        have h1 : projK (π b (e₁ a : H)) = e₁ (b * a) := by
          apply Subtype.ext
          rw [ContinuousLinearMap.coe_codRestrict_apply,
            Submodule.starProjection_eq_self_iff.mpr (hK_inv b _ (e₁ a).2)]
          simp [e₁, L₁, map_mul, ContinuousLinearMap.mul_def]
        have h2 : projK (e₁ a : H) = e₁ a :=
          Subtype.ext (K.starProjection_mem_subspace_eq_self (e₁ a))
        simp only [V, ContinuousLinearMap.comp_apply, h1, h2, hVK_eq, map_mul,
          ContinuousLinearMap.mul_def]
      exact hfun ⟨p, hpK⟩
    have hv : v = p + q := (add_sub_cancel p v).symm
    calc V (π b v) = V (π b (p + q)) := by rw [hv]
      _ = V (π b p) + V (π b q) := by rw [map_add, map_add]
      _ = π b (V p) + 0 := by rw [hVp, hVqb]
      _ = π b (V p) + π b (V q) := by rw [hVq, map_zero]
      _ = π b (V (p + q)) := by rw [← map_add, ← map_add]
      _ = π b (V v) := by rw [← hv]
  have hV_eta : V η₁ = η₂ := by
    have h1 : η₁ = (e₁ 1 : H) := by simp [e₁, L₁, map_one]
    have h2 : projK (e₁ 1 : H) = e₁ 1 :=
      Subtype.ext (K.starProjection_mem_subspace_eq_self (e₁ 1))
    rw [h1]
    simp only [V, ContinuousLinearMap.comp_apply, h2, hVK_eq, map_one, one_apply_eq_self]
  exact ⟨V, hV_norm, hV_comm, hV_eta⟩

private lemma re_inner_nonneg_of_nonneg_clm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H} (hT : 0 ≤ T) (v : H) :
    0 ≤ (⟪v, T v⟫_ℂ).re := by
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).2 v
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_conj_symm, RCLike.re_to_complex,
    Complex.conj_re] at hpos
  exact hpos

private lemma gns_diag_apply {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ω : CStarMatrix (Fin 2) (Fin 2) A →ₚ[ℂ] ℂ) (a : A)
    (M : CStarMatrix (Fin 2) (Fin 2) A) :
    ω.gnsStarAlgHom (CStarMatrix.twoByTwo a 0 0 a) (ω.gnsStarAlgHom M ω.gnsVector) =
      ω.gnsStarAlgHom (CStarMatrix.twoByTwo a 0 0 a * M) ω.gnsVector := by
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul]

private lemma neg_re_inner_le_one_of_commutant_halmos {A H : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (V : H →L[ℂ] H) (hV_norm : ‖V‖ ≤ 1)
    (hV_comm : ∀ b : A, Commute V (π b)) {x : A} (hx : HasNumericalRadiusLeOne x)
    (η₁ : H) :
    0 ≤ (⟪η₁, (1 - (1 / 2 : ℂ) • ((-(V * π x)) + star (-(V * π x)))) η₁⟫_ℂ).re := by
  let U : CStarMatrix (Fin 2) (Fin 2) (H →L[ℂ] H) := -halmosUnitaryDilation hV_norm
  have hU_unit : U ∈ unitary (CStarMatrix (Fin 2) (Fin 2) (H →L[ℂ] H)) := by
    rw [Unitary.mem_iff]
    exact ⟨by simp [U], by simp [U]⟩
  let Y : CStarMatrix (Fin 2) (Fin 2) (H →L[ℂ] H) := CStarMatrix.twoByTwo (π x) 0 0 (π x)
  have hY_num : HasNumericalRadiusLeOne Y := by
    let diagH : (H →L[ℂ] H) →⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) (H →L[ℂ] H) :=
      { toFun := fun T ↦ CStarMatrix.twoByTwo T 0 0 T
        map_one' := CStarMatrix.twoByTwo_one
        map_mul' := fun _ _ ↦ by simp
        map_zero' := CStarMatrix.twoByTwo_zero
        map_add' := fun _ _ ↦ by simp
        commutes' := fun c ↦ by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]
        map_star' := fun _ ↦ by simp }
    exact (hx.map π).map diagH
  have hcomm_halmos (b : A) : Commute U (CStarMatrix.twoByTwo (π b) 0 0 (π b)) := by
    have hVb : Commute V (π b) := hV_comm b
    have hVsb : Commute (star V) (π b) := by
      rw [commute_iff_eq]
      have h := congrArg star (hV_comm (star b)).eq
      simpa [star_mul, map_star] using h.symm
    let _ : PartialOrder (H →L[ℂ] H) := CStarAlgebra.spectralOrder (H →L[ℂ] H)
    have _ : StarOrderedRing (H →L[ℂ] H) := CStarAlgebra.spectralOrderedRing (H →L[ℂ] H)
    have hd1 : Commute (CFC.sqrt (1 - V * star V)) (π b) :=
      ((Commute.one_left _).sub_left (hVb.mul_left hVsb)).cfcₙ_nnreal NNReal.sqrt
    have hd2 : Commute (CFC.sqrt (1 - star V * V)) (π b) :=
      ((Commute.one_left _).sub_left (hVsb.mul_left hVb)).cfcₙ_nnreal NNReal.sqrt
    rw [commute_iff_eq]
    dsimp only [U]
    rw [halmosUnitaryDilation_def]
    dsimp only
    simp only [CStarMatrix.twoByTwo_neg, CStarMatrix.twoByTwo_mul, mul_zero, zero_mul, add_zero,
      zero_add, neg_mul, mul_neg, neg_neg, neg_zero, hVb.eq, hVsb.eq, hd1.eq, hd2.eq]
  have hUY_le : (1 / 2 : ℂ) • (U * Y + star Y * star U) ≤ 1 :=
    realPart_unitary_mul_le_one hU_unit (hcomm_halmos x) (by
      simpa [Y, map_star] using hcomm_halmos (star x)) hY_num
  have htop : (1 / 2 : ℂ) • ((-(V * π x)) + star (-(V * π x))) ≤ 1 := by
    have h0 := map_nonneg (CStarMatrix.topLeftCP (H →L[ℂ] H)) (sub_nonneg.mpr hUY_le)
    rw [map_sub, CStarMatrix.topLeftCP_one, sub_nonneg] at h0
    have hEntry : CStarMatrix.topLeftCP (H →L[ℂ] H) ((1 / 2 : ℂ) • (U * Y + star Y * star U)) =
        (1 / 2 : ℂ) • ((-(V * π x)) + star (-(V * π x))) := by
      dsimp only [U, Y]
      rw [halmosUnitaryDilation_def]
      dsimp only
      simp only [CStarMatrix.topLeftCP_apply, CStarMatrix.smul_apply, CStarMatrix.add_apply,
        CStarMatrix.twoByTwo_neg, CStarMatrix.star_twoByTwo, CStarMatrix.twoByTwo_mul,
        CStarMatrix.twoByTwo_apply, ↓reduceIte, star_zero, mul_zero, zero_mul, add_zero, neg_zero,
        neg_mul, mul_neg, star_neg, star_mul]
    rwa [hEntry] at h0
  exact re_inner_nonneg_of_nonneg_clm (sub_nonneg.mpr htop) η₁

private lemma neg_re_offDiag_le_one_of_twoByTwo_state {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (ω : CStarMatrix (Fin 2) (Fin 2) A →ₚ[ℂ] ℂ)
    (hω11 : ω (CStarMatrix.twoByTwo 1 0 0 0) = 1)
    (hdiag : ∀ a : A, ω (CStarMatrix.twoByTwo a 0 0 0) = ω (CStarMatrix.twoByTwo 0 0 0 a))
    {x : A} (hx : HasNumericalRadiusLeOne x) :
    -(ω (CStarMatrix.twoByTwo 0 x 0 0)).re ≤ 1 := by
  let H := ω.GNS
  let πM : CStarMatrix (Fin 2) (Fin 2) A →⋆ₐ[ℂ] (H →L[ℂ] H) := ω.gnsStarAlgHom
  let Ω : H := ω.gnsVector
  let diagHom : A →⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) A :=
    { toFun := fun a ↦ CStarMatrix.twoByTwo a 0 0 a
      map_one' := CStarMatrix.twoByTwo_one
      map_mul' := fun _ _ ↦ by simp
      map_zero' := CStarMatrix.twoByTwo_zero
      map_add' := fun _ _ ↦ by simp
      commutes' := fun c ↦ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]
      map_star' := fun _ ↦ by simp }
  let π : A →⋆ₐ[ℂ] (H →L[ℂ] H) := πM.comp diagHom
  let e11 : CStarMatrix (Fin 2) (Fin 2) A := CStarMatrix.twoByTwo 1 0 0 0
  let e12 : CStarMatrix (Fin 2) (Fin 2) A := CStarMatrix.twoByTwo 0 1 0 0
  let η₁ : H := πM e11 Ω
  let η₂ : H := πM e12 Ω
  have hη_inner (a b : A) :
      ⟪π a η₁, π b η₁⟫_ℂ = ⟪π a η₂, π b η₂⟫_ℂ := by
    have h1 : π a η₁ = πM (CStarMatrix.twoByTwo a 0 0 0) Ω := by
      change πM (CStarMatrix.twoByTwo a 0 0 a) (πM e11 Ω) = _
      rw [gns_diag_apply]; congr 2; simp [e11]
    have h2 : π b η₁ = πM (CStarMatrix.twoByTwo b 0 0 0) Ω := by
      change πM (CStarMatrix.twoByTwo b 0 0 b) (πM e11 Ω) = _
      rw [gns_diag_apply]; congr 2; simp [e11]
    have h3 : π a η₂ = πM (CStarMatrix.twoByTwo 0 a 0 0) Ω := by
      change πM (CStarMatrix.twoByTwo a 0 0 a) (πM e12 Ω) = _
      rw [gns_diag_apply]; congr 2; simp [e12]
    have h4 : π b η₂ = πM (CStarMatrix.twoByTwo 0 b 0 0) Ω := by
      change πM (CStarMatrix.twoByTwo b 0 0 b) (πM e12 Ω) = _
      rw [gns_diag_apply]; congr 2; simp [e12]
    rw [h1, h2, h3, h4, ω.inner_gnsStarAlgHom_gnsVector, ω.inner_gnsStarAlgHom_gnsVector]
    simpa using hdiag (star a * b)
  obtain ⟨V, hV_norm, hV_comm, hV_eta⟩ :=
    exists_commutant_contraction_of_inner_eq π η₁ η₂ hη_inner
  have hη1_norm : ‖η₁‖ = 1 := by
    have hsq : ⟪η₁, η₁⟫_ℂ = 1 := by
      have h := ω.inner_gnsStarAlgHom_gnsVector e11 e11
      have he : star e11 * e11 = CStarMatrix.twoByTwo 1 0 0 0 := by simp [e11]
      rw [he, hω11] at h
      exact h
    have hre := congrArg (RCLike.re (K := ℂ)) hsq
    rw [inner_self_eq_norm_sq, RCLike.re_to_complex, Complex.one_re] at hre
    nlinarith [norm_nonneg η₁]
  have hinner_re := neg_re_inner_le_one_of_commutant_halmos π V hV_norm hV_comm hx η₁
  have hpair : ⟪η₁, (V * π x) η₁⟫_ℂ = ω (CStarMatrix.twoByTwo 0 x 0 0) := by
    rw [(hV_comm x).eq, mul_apply_eq_comp, hV_eta]
    have h2 : π x η₂ = πM (CStarMatrix.twoByTwo 0 x 0 0) Ω := by
      change πM (CStarMatrix.twoByTwo x 0 0 x) (πM e12 Ω) = _
      rw [gns_diag_apply]; congr 2; simp [e12]
    rw [h2]
    have h1 := ω.inner_gnsStarAlgHom_gnsVector e11 (CStarMatrix.twoByTwo 0 x 0 0)
    have he : star e11 * CStarMatrix.twoByTwo 0 x 0 0 = CStarMatrix.twoByTwo 0 x 0 0 := by
      simp [e11]
    rw [he] at h1
    exact h1
  have hval : ⟪η₁, (1 - (1 / 2 : ℂ) • ((-(V * π x)) + star (-(V * π x)))) η₁⟫_ℂ =
      ((1 + (ω (CStarMatrix.twoByTwo 0 x 0 0)).re : ℝ) : ℂ) := by
    have h1 : ⟪η₁, η₁⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hη1_norm]; simp
    have h2 : ⟪η₁, star (V * π x) η₁⟫_ℂ = star ⟪η₁, (V * π x) η₁⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        ← inner_conj_symm, RCLike.star_def]
    simp only [sub_apply, one_apply_eq_self, smul_apply, add_apply, neg_apply,
      star_neg, inner_sub_right, inner_smul_right, inner_add_right, inner_neg_right, h1, h2, hpair,
      RCLike.star_def]
    rw [← neg_add, Complex.add_conj]
    push_cast; ring
  rw [hval, Complex.ofReal_re] at hinner_re
  linarith

private lemma exists_twoByTwo_nonneg_of_hasNumericalRadiusLeOne {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {x : A} (hx : HasNumericalRadiusLeOne x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : A, IsSelfAdjoint h ∧
      (0 : CStarMatrix (Fin 2) (Fin 2) A) ≤
        CStarMatrix.twoByTwo ((1 + ε) • (1 : A) + h) x (star x) ((1 + ε) • (1 : A) - h) := by
  let M₂ := CStarMatrix (Fin 2) (Fin 2) A
  let E := selfAdjoint M₂
  let diagDiff : A → M₂ := fun h ↦ CStarMatrix.twoByTwo h 0 0 (-h)
  have hdiag_mem (h : A) (hh : IsSelfAdjoint h) : diagDiff h ∈ E := by
    rw [selfAdjoint.mem_iff]
    dsimp only [diagDiff]
    rw [CStarMatrix.star_twoByTwo, star_zero, star_neg, hh.star_eq]
  let K : Set E := {Y : E | ∃ h : A, IsSelfAdjoint h ∧ (0 : M₂) ≤ (Y : M₂) + diagDiff h}
  have hK_conv : Convex ℝ K := by
    rintro Y₁ ⟨h₁, hh₁, hP₁⟩ Y₂ ⟨h₂, hh₂, hP₂⟩ a b ha hb _
    refine ⟨a • h₁ + b • h₂,
      ((IsSelfAdjoint.all a).smul hh₁).add ((IsSelfAdjoint.all b).smul hh₂), ?_⟩
    have hsum : ((a • Y₁ + b • Y₂ : E) : M₂) + diagDiff (a • h₁ + b • h₂) =
        a • ((Y₁ : M₂) + diagDiff h₁) + b • ((Y₂ : M₂) + diagDiff h₂) := by
      have hc (r : ℝ) (Y : E) : ((r • Y : E) : M₂) = r • (Y : M₂) := rfl
      rw [AddSubgroup.coe_add, hc, hc]
      refine CStarMatrix.ext fun i j ↦ ?_
      dsimp only [M₂, diagDiff]
      change a • (Y₁.1 i j) + b • (Y₂.1 i j) +
          CStarMatrix.twoByTwo (a • h₁ + b • h₂) 0 0 (-(a • h₁ + b • h₂)) i j =
          a • (Y₁.1 i j + CStarMatrix.twoByTwo h₁ 0 0 (-h₁) i j) +
          b • (Y₂.1 i j + CStarMatrix.twoByTwo h₂ 0 0 (-h₂) i j)
      fin_cases i <;> fin_cases j <;> simp [smul_add] <;> abel
    rw [hsum]
    exact add_nonneg (smul_nonneg ha hP₁) (smul_nonneg hb hP₂)
  have hball_sub (Y : E) (hY : Y ∈ K) {δ : ℝ} (hδ : 0 < δ) :
      Metric.ball (Y + δ • (1 : E)) δ ⊆ K := by
    intro Z hZ
    obtain ⟨h, hh, hP⟩ := hY
    refine ⟨h, hh, ?_⟩
    have hnorm : ‖((Y + δ • (1 : E)) : M₂) - (Z : M₂)‖ < δ := by
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hZ
      exact hZ
    have hsa : IsSelfAdjoint (((Y + δ • (1 : E)) : M₂) - (Z : M₂)) :=
      (Y + δ • (1 : E)).2.sub Z.2
    have hle : ((Y + δ • (1 : E)) : M₂) - (Z : M₂) ≤ δ • (1 : M₂) := by
      calc ((Y + δ • (1 : E)) : M₂) - (Z : M₂)
        _ ≤ algebraMap ℝ M₂ ‖((Y + δ • (1 : E)) : M₂) - (Z : M₂)‖ := hsa.le_algebraMap_norm_self
        _ ≤ algebraMap ℝ M₂ δ := by
            rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
            exact smul_le_smul_of_nonneg_right hnorm.le zero_le_one
        _ = δ • (1 : M₂) := Algebra.algebraMap_eq_smul_one δ
    have hYZ : (0 : M₂) ≤ (Z : M₂) - (Y : M₂) := by
      have h1 : (Y : M₂) + δ • (1 : M₂) - (Z : M₂) ≤ δ • (1 : M₂) := by
        simpa [AddSubgroup.coe_add, selfAdjoint.val_smul, selfAdjoint.val_one] using hle
      rw [sub_le_iff_le_add] at h1
      have h2 : (Y : M₂) ≤ (Z : M₂) := by
        have := add_le_add_right h1 (-(δ • (1 : M₂)))
        simpa [add_assoc] using this
      exact sub_nonneg.mpr h2
    have hdecomp : (Z : M₂) + diagDiff h = ((Y : M₂) + diagDiff h) + ((Z : M₂) - (Y : M₂)) := by
      abel
    rw [hdecomp]
    exact add_nonneg hP hYZ
  have h1_int : (1 : E) ∈ interior K := by
    have h0K : (0 : E) ∈ K := ⟨0, IsSelfAdjoint.zero A, by simp [diagDiff]⟩
    have hsub := hball_sub 0 h0K zero_lt_one
    rw [zero_add, one_smul] at hsub
    exact mem_interior.mpr ⟨Metric.ball (1 : E) 1, hsub, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩
  let Mε_val : M₂ := CStarMatrix.twoByTwo ((1 + ε) • (1 : A)) x (star x) ((1 + ε) • (1 : A))
  have hMε_sa : IsSelfAdjoint Mε_val := by
    dsimp only [Mε_val]
    rw [isSelfAdjoint_iff, CStarMatrix.star_twoByTwo, star_smul, star_one, star_star, star_trivial]
  let Mε : E := ⟨Mε_val, hMε_sa⟩
  by_contra hnot
  have hMε_not_K : Mε ∉ K := by
    rintro ⟨h, hh, hP⟩
    refine hnot ⟨h, hh, ?_⟩
    change 0 ≤ Mε_val + diagDiff h at hP
    have heq : Mε_val + diagDiff h =
        CStarMatrix.twoByTwo ((1 + ε) • (1 : A) + h) x (star x) ((1 + ε) • (1 : A) - h) := by
      refine CStarMatrix.ext fun i j ↦ ?_
      dsimp only [M₂, Mε_val, diagDiff]
      rw [CStarMatrix.add_apply]
      fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]
    rwa [heq] at hP
  have hMε_not_int : Mε ∉ interior K := fun h ↦ hMε_not_K (interior_subset h)
  have : ContinuousSMul ℝ E :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hK_conv.interior isOpen_interior hMε_not_int
  have hf_K_nonneg : ∀ Y ∈ K, 0 ≤ f Y := fun Y hY ↦ by
    have hYδ (δ : ℝ) (hδ : 0 < δ) : Y + δ • (1 : E) ∈ interior K :=
      mem_interior.mpr ⟨Metric.ball (Y + δ • (1 : E)) δ, hball_sub Y hY hδ, Metric.isOpen_ball,
        Metric.mem_ball_self hδ⟩
    have hYδ_nn (δ : ℝ) (hδ : 0 < δ) : 0 ≤ f (Y + δ • (1 : E)) := by
      by_contra hneg
      push Not at hneg
      have hpos_t : 0 < (|f Mε| + 1) / (-f (Y + δ • (1 : E))) :=
        div_pos (by positivity) (neg_pos.mpr hneg)
      let t : ℝ := (|f Mε| + 1) / (-f (Y + δ • (1 : E)))
      have htY : t • (Y + δ • (1 : E)) ∈ interior K := by
        have htK : t • Y ∈ K := by
          obtain ⟨h, hh, hP⟩ := hY
          refine ⟨t • h, (IsSelfAdjoint.all t).smul hh, ?_⟩
          have hc : ((t • Y : E) : M₂) = t • (Y : M₂) := rfl
          have hdiag : diagDiff (t • h) = t • diagDiff h := by
            refine CStarMatrix.ext fun i j ↦ ?_
            change diagDiff (t • h) i j = t • (diagDiff h i j)
            fin_cases i <;> fin_cases j <;> simp [diagDiff]
          rw [hc, hdiag, ← smul_add]
          exact smul_nonneg hpos_t.le hP
        have heq : t • (Y + δ • (1 : E)) = t • Y + (t * δ) • (1 : E) := by
          rw [smul_add, smul_smul]
        rw [heq]
        exact mem_interior.mpr ⟨Metric.ball _ (t * δ), hball_sub _ htK (mul_pos hpos_t hδ),
          Metric.isOpen_ball, Metric.mem_ball_self (mul_pos hpos_t hδ)⟩
      have hlt := hf _ htY
      rw [map_smul, smul_eq_mul] at hlt
      have hcalc : t * f (Y + δ • (1 : E)) = -(|f Mε| + 1) := by
        dsimp [t]
        have hne : f (Y + δ • (1 : E)) ≠ 0 := hneg.ne
        field_simp [hne]
      linarith [neg_abs_le (f Mε)]
    have hlim : Filter.Tendsto (fun n : ℕ ↦ f (Y + (1 / (n + 1 : ℝ)) • (1 : E)))
        Filter.atTop (𝓝 (f Y)) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ)) • (1 : E)) Filter.atTop (𝓝 0) := by
        have hs := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul
          (tendsto_const_nhds (x := (1 : E)))
        rw [zero_smul] at hs
        simpa only [one_div] using hs
      have hadd := (tendsto_const_nhds (x := Y)).add h0
      rw [add_zero] at hadd
      exact (f.continuous.tendsto Y).comp hadd
    exact isClosed_Ici.mem_of_tendsto hlim
      (Filter.Eventually.of_forall fun n ↦ hYδ_nn (1 / (n + 1 : ℝ)) (by positivity))
  have hf_Mε_le : f Mε ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have h1_pos : 0 < f (1 : E) := hpos.trans (hf 1 h1_int)
    let t : ℝ := f Mε / (2 * f (1 : E))
    have ht_pos : 0 < t := div_pos hpos (by positivity)
    have ht1 : t • (1 : E) ∈ interior K := by
      have h0K : (0 : E) ∈ K := ⟨0, IsSelfAdjoint.zero A, by simp [diagDiff]⟩
      have heq : t • (1 : E) = 0 + t • (1 : E) := by simp
      rw [heq]
      exact mem_interior.mpr ⟨Metric.ball _ t, hball_sub 0 h0K ht_pos, Metric.isOpen_ball,
        Metric.mem_ball_self ht_pos⟩
    have hlt := hf _ ht1
    rw [map_smul, smul_eq_mul] at hlt
    have hval : t * f (1 : E) = f Mε / 2 := by
      dsimp [t]; field_simp [h1_pos.ne']
    linarith
  have hf1_pos : 0 < f (1 : E) := by
    have h1_nn : 0 ≤ f (1 : E) := hf_K_nonneg 1 (interior_subset h1_int)
    by_contra hle
    have h1_zero : f (1 : E) = 0 := le_antisymm (not_lt.mp hle) h1_nn
    let t : ℝ := 1 / (‖Mε‖ + 1)
    have ht_pos : 0 < t := by positivity
    have h0K : (0 : E) ∈ K := ⟨0, IsSelfAdjoint.zero A, by simp [diagDiff]⟩
    have hball : Metric.ball (1 : E) 1 ⊆ K := by
      simpa only [zero_add, one_smul] using hball_sub 0 h0K zero_lt_one
    have hmem : 1 + t • Mε ∈ K := hball <| by
      have hc (r : ℝ) (Z : M₂) : r • Z = (r : ℂ) • Z := by
        ext i j; exact (Complex.coe_smul r (Z i j)).symm
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      change ‖t • (Mε : M₂)‖ < 1
      rw [hc, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      dsimp [t]
      calc (1 / (‖(Mε : M₂)‖ + 1)) * ‖(Mε : M₂)‖ = ‖(Mε : M₂)‖ / (‖(Mε : M₂)‖ + 1) :=
            one_div_mul_eq_div _ _
        _ < 1 := (div_lt_one (by positivity)).mpr (lt_add_one _)
    have hnn := hf_K_nonneg _ hmem
    rw [map_add, map_smul, smul_eq_mul, h1_zero, zero_add] at hnn
    have hMε_nn : 0 ≤ f Mε := nonneg_of_mul_nonneg_right hnn ht_pos
    exact (hf 1 h1_int).not_ge (h1_zero ▸ hMε_nn)
  let g : E →ₗ[ℝ] ℝ := (2 / f (1 : E)) • f.toLinearMap
  have hg1 : g 1 = 2 := by
    simp only [g, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
    field_simp [hf1_pos.ne']
  have hg_K : ∀ Y ∈ K, 0 ≤ g Y := fun Y hY ↦
    mul_nonneg (div_nonneg zero_le_two hf1_pos.le) (hf_K_nonneg Y hY)
  have hg_Mε : g Mε ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_two hf1_pos.le) hf_Mε_le
  have hg_diag (h : A) (hh : IsSelfAdjoint h) :
      g ⟨diagDiff h, hdiag_mem h hh⟩ = 0 := by
    have hz1 : diagDiff h + diagDiff (-h) = 0 := by
      refine CStarMatrix.ext fun i j ↦ ?_
      change CStarMatrix.twoByTwo h 0 0 (-h) i j + CStarMatrix.twoByTwo (-h) 0 0 (- -h) i j = 0
      fin_cases i <;> fin_cases j <;> simp
    have hz2 : diagDiff (-h) + diagDiff h = 0 := by
      refine CStarMatrix.ext fun i j ↦ ?_
      change CStarMatrix.twoByTwo (-h) 0 0 (- -h) i j + CStarMatrix.twoByTwo h 0 0 (-h) i j = 0
      fin_cases i <;> fin_cases j <;> simp
    have hneg_val : diagDiff (-h) = -diagDiff h := by
      refine CStarMatrix.ext fun i j ↦ ?_
      dsimp only [M₂, diagDiff]; rw [CStarMatrix.neg_apply]
      fin_cases i <;> fin_cases j <;> simp
    have h1 : (⟨diagDiff h, hdiag_mem h hh⟩ : E) ∈ K :=
      ⟨-h, hh.neg, hz1.symm ▸ le_rfl⟩
    have h2 : (⟨diagDiff (-h), hdiag_mem (-h) hh.neg⟩ : E) ∈ K :=
      ⟨h, hh, hz2.symm ▸ le_rfl⟩
    have hneg : (⟨diagDiff (-h), hdiag_mem (-h) hh.neg⟩ : E) =
        -⟨diagDiff h, hdiag_mem h hh⟩ := Subtype.ext hneg_val
    have hp1 := hg_K _ h1
    have hp2 := hg_K _ h2
    rw [hneg, map_neg] at hp2
    linarith
  let ωLin : M₂ →ₗ[ℂ] ℂ :=
    { toFun := fun Y ↦ (g (realPart Y) : ℂ) + Complex.I * (g (imaginaryPart Y) : ℂ)
      map_add' := fun Y Z ↦ by
        simp only [map_add, Complex.ofReal_add]; ring
      map_smul' := fun c Y ↦ by
        rw [realPart_smul, imaginaryPart_smul, map_sub, map_add, map_smul, map_smul, map_smul,
          map_smul]
        simp only [smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
          RingHom.id_apply]
        conv_rhs => rw [← Complex.re_add_im c]
        rw [add_mul, mul_add, mul_add]
        ring_nf
        rw [Complex.I_sq]
        ring }
  have hω_sa (Y : E) : ωLin (Y : M₂) = (g Y : ℂ) := by
    simp [ωLin]
  let ω : M₂ →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ ωLin fun Y hY ↦ by
    have hYK : (⟨Y, hY.isSelfAdjoint⟩ : E) ∈ K :=
      ⟨0, IsSelfAdjoint.zero A, by simpa [diagDiff] using hY⟩
    change 0 ≤ ωLin (⟨Y, hY.isSelfAdjoint⟩ : E)
    rw [hω_sa, Complex.nonneg_iff]
    exact ⟨by simpa using hg_K _ hYK, by simp⟩
  have hω_diag (a : A) :
      ω (CStarMatrix.twoByTwo a 0 0 0) = ω (CStarMatrix.twoByTwo 0 0 0 a) := by
    rw [← sub_eq_zero, ← map_sub]
    have hsub : CStarMatrix.twoByTwo a 0 0 0 - CStarMatrix.twoByTwo 0 0 0 a = diagDiff a := by
      simp [diagDiff]
    rw [hsub, ← realPart_add_I_smul_imaginaryPart a]
    have hsplit : diagDiff ((realPart a : A) + Complex.I • (imaginaryPart a : A)) =
        diagDiff (realPart a : A) + Complex.I • diagDiff (imaginaryPart a : A) := by
      refine CStarMatrix.ext fun i j ↦ ?_
      dsimp only [M₂, diagDiff]
      rw [CStarMatrix.add_apply, CStarMatrix.smul_apply]
      fin_cases i <;> fin_cases j
      · simp
      · simp
      · simp
      · simp [smul_neg]; abel
    rw [hsplit, map_add, map_smul]
    change ωLin (⟨diagDiff (realPart a : A), hdiag_mem _ (realPart a).2⟩ : E) +
      Complex.I • ωLin (⟨diagDiff (imaginaryPart a : A), hdiag_mem _ (imaginaryPart a).2⟩ : E) = 0
    rw [hω_sa, hω_sa, hg_diag _ (realPart a).2, hg_diag _ (imaginaryPart a).2]
    simp
  have hω11 : ω (CStarMatrix.twoByTwo 1 0 0 0) = 1 := by
    have h1 : CStarMatrix.twoByTwo (1 : A) 0 0 0 + CStarMatrix.twoByTwo 0 0 0 1 = 1 := by
      refine CStarMatrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [CStarMatrix.add_apply]
    have hsum : ω (CStarMatrix.twoByTwo 1 0 0 0) + ω (CStarMatrix.twoByTwo 0 0 0 1) = 2 := by
      rw [← map_add, h1]
      change ωLin ((1 : E) : M₂) = 2
      rw [hω_sa, hg1]; norm_num
    rw [← hω_diag 1] at hsum
    linear_combination hsum / 2
  have hbound := neg_re_offDiag_le_one_of_twoByTwo_state ω hω11 hω_diag hx
  have hωMε : ω Mε_val =
      ((2 * (1 + ε) + 2 * (ω (CStarMatrix.twoByTwo 0 x 0 0)).re : ℝ) : ℂ) := by
    have hsplit : Mε_val = (1 + ε) • (1 : M₂) + CStarMatrix.twoByTwo 0 x 0 0 +
        star (CStarMatrix.twoByTwo 0 x 0 0) := by
      refine CStarMatrix.ext fun i j ↦ ?_
      dsimp only [M₂, Mε_val]
      change CStarMatrix.twoByTwo ((1 + ε) • (1 : A)) x (star x) ((1 + ε) • (1 : A)) i j =
        (1 + ε) • (1 : CStarMatrix (Fin 2) (Fin 2) A) i j +
          CStarMatrix.twoByTwo 0 x 0 0 i j + (star (CStarMatrix.twoByTwo 0 x 0 0)) i j
      fin_cases i <;> fin_cases j <;> simp [CStarMatrix.star_twoByTwo]
    have h1e : (1 + ε) • (1 : M₂) = ((1 + ε : ℝ) : ℂ) • (1 : M₂) := by
      ext i j; exact (Complex.coe_smul _ _).symm
    rw [hsplit, h1e, map_add, map_add, map_smul, map_star]
    have hω1 : ω (1 : M₂) = 2 := by
      change ωLin ((1 : E) : M₂) = 2; rw [hω_sa, hg1]; norm_num
    rw [hω1, RCLike.star_def, add_assoc, Complex.add_conj, smul_eq_mul]
    push_cast; ring
  have hωMε_g : ω Mε_val = (g Mε : ℂ) := hω_sa Mε
  have hre_eq : g Mε = 2 * (1 + ε) + 2 * (ω (CStarMatrix.twoByTwo 0 x 0 0)).re := by
    have := congrArg Complex.re (hωMε_g.symm.trans hωMε)
    simpa using this
  linarith

/-- **Ando's 1973 theorem (arbitrary unital $C^*$-algebra $\varepsilon$-form)**: in any unital
$C^*$-algebra `A`, `HasNumericalRadiusLeOne x` holds iff for every `ε > 0` there exists a
self-adjoint `h : A` with
$0 \le \begin{pmatrix} (1 + \varepsilon) 1 + h & x \\ x^* & (1 + \varepsilon) 1 - h \end{pmatrix}$
in $M_2(A)$. -/
theorem hasNumericalRadiusLeOne_iff_forall_pos_exists_twoByTwo_nonneg {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {x : A} :
    HasNumericalRadiusLeOne x ↔
      ∀ ε : ℝ, 0 < ε → ∃ h : A, IsSelfAdjoint h ∧
        (0 : CStarMatrix (Fin 2) (Fin 2) A) ≤
          CStarMatrix.twoByTwo ((1 + ε) • (1 : A) + h) x (star x) ((1 + ε) • (1 : A) - h) := by
  refine ⟨fun hx ε hε ↦ exists_twoByTwo_nonneg_of_hasNumericalRadiusLeOne hx hε, fun h ↦ ?_⟩
  rw [hasNumericalRadiusLeOne_iff_forall_circle]
  intro ζ
  let z : ℂ := ζ
  have hz_norm : ‖z‖ = 1 := Circle.norm_coe ζ
  have hε_le (n : ℕ) : (1 / 2 : ℂ) • (z • x + star z • star x) ≤
      (1 + 1 / (n + 1 : ℝ)) • (1 : A) := by
    obtain ⟨h₀, -, hpos⟩ := h (1 / (n + 1 : ℝ)) (by positivity)
    have hq := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hpos
      (fun i : Fin 2 ↦ if i = 0 then (1 : A) else -(z • (1 : A)))
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.sum_univ_two, ↓reduceIte, h10, CStarMatrix.twoByTwo_apply,
      star_one, one_mul, mul_one, star_neg, star_smul, mul_neg, neg_mul,
      smul_mul_assoc, mul_smul_comm] at hq
    have hnorm1 : star z * z = 1 := by
      rw [RCLike.star_def, RCLike.conj_mul, hz_norm]; simp
    have hsimpl : ((1 + 1 / (n + 1 : ℝ)) • (1 : A) + h₀ + -(z • x)) +
        (-(star z • star x) + (star z * z) • ((1 + 1 / (n + 1 : ℝ)) • (1 : A) - h₀)) =
        (2 : ℂ) • ((1 + 1 / (n + 1 : ℝ)) • (1 : A) -
          (1 / 2 : ℂ) • (z • x + star z • star x)) := by
      rw [hnorm1, one_smul, smul_sub, smul_smul, mul_one_div_cancel (two_ne_zero : (2 : ℂ) ≠ 0),
        one_smul, two_smul]
      abel
    simp only [smul_neg, neg_neg, smul_smul, mul_comm z (star z)] at hq
    rw [hsimpl] at hq
    have hhalf := smul_nonneg (show (0 : ℝ) ≤ 1 / 2 by positivity) hq
    rw [show (1 / 2 : ℝ) • ((2 : ℂ) • ((1 + 1 / (n + 1 : ℝ)) • (1 : A) -
        (1 / 2 : ℂ) • (z • x + star z • star x))) =
        (1 + 1 / (n + 1 : ℝ)) • (1 : A) -
          (1 / 2 : ℂ) • (z • x + star z • star x) by
      rw [← Complex.coe_smul, smul_smul]; norm_num] at hhalf
    exact sub_nonneg.mp hhalf
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (1 + 1 / (n + 1 : ℝ)) • (1 : A) -
      (1 / 2 : ℂ) • (z • x + star z • star x))
      Filter.atTop (𝓝 (1 - (1 / 2 : ℂ) • (z • x + star z • star x))) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 + 1 / (n + 1 : ℝ)) • (1 : A)) Filter.atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        tendsto_one_div_add_atTop_nhds_zero_nat).smul (tendsto_const_nhds (x := (1 : A)))
    exact h1.sub tendsto_const_nhds
  rw [← sub_nonneg]
  exact isClosed_Ici.mem_of_tendsto hlim
    (Filter.Eventually.of_forall fun n ↦ sub_nonneg.mpr (hε_le n))

private lemma norm_twoByTwo_topLeft_le {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (a : A) : ‖CStarMatrix.twoByTwo a 0 0 0‖ ≤ ‖a‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), sq, sq,
    ← CStarRing.norm_star_mul_self, ← CStarRing.norm_star_mul_self]
  have hmul : star (CStarMatrix.twoByTwo a 0 0 0) * CStarMatrix.twoByTwo a 0 0 0 =
      CStarMatrix.twoByTwo (star a * a) 0 0 0 := by simp
  rw [hmul]
  have hle : CStarMatrix.twoByTwo (star a * a) 0 0 0 ≤
      (‖star a * a‖ : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) A) := by
    rw [← sub_nonneg, ← CStarMatrix.twoByTwo_one, CStarMatrix.smul_twoByTwo,
      CStarMatrix.twoByTwo_sub]
    simp only [smul_zero, sub_zero, CStarMatrix.nonneg_twoByTwo_diag_iff]
    refine ⟨sub_nonneg.mpr ?_, smul_nonneg (norm_nonneg _) zero_le_one⟩
    simpa [Algebra.algebraMap_eq_smul_one] using
      (star_mul_self_nonneg a).isSelfAdjoint.le_algebraMap_norm_self
  have hnn : (0 : CStarMatrix (Fin 2) (Fin 2) A) ≤
      CStarMatrix.twoByTwo (star a * a) 0 0 0 :=
    CStarMatrix.nonneg_twoByTwo_diag_iff.mpr ⟨star_mul_self_nonneg a, le_rfl⟩
  by_cases ha0 : ‖star a * a‖ = 0
  · have h0 : star a * a = 0 := norm_eq_zero.mp ha0
    simp [h0]
  · have hpos' : 0 < ‖star a * a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha0)
    have hcoe (r : ℝ) (M : CStarMatrix (Fin 2) (Fin 2) A) : (r : ℂ) • M = r • M := by
      ext i j; exact Complex.coe_smul r (M i j)
    have hn1 : ‖((‖star a * a‖⁻¹ : ℝ) : ℂ) •
        CStarMatrix.twoByTwo (star a * a) 0 0 0‖ ≤ 1 := by
      have hnnC : 0 ≤ ((‖star a * a‖⁻¹ : ℝ) : ℂ) •
          CStarMatrix.twoByTwo (star a * a) 0 0 0 := by
        rw [hcoe]; exact smul_nonneg (inv_nonneg.mpr hpos'.le) hnn
      rw [CStarAlgebra.norm_le_one_iff_of_nonneg _ hnnC, hcoe]
      have hle' := smul_le_smul_of_nonneg_left hle (inv_nonneg.mpr hpos'.le)
      simpa [smul_smul, inv_mul_cancel₀ ha0] using hle'
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos'.le),
      inv_mul_le_one₀ hpos'] at hn1
    exact hn1

private lemma norm_twoByTwo_botRight_le {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (a : A) : ‖CStarMatrix.twoByTwo 0 0 0 a‖ ≤ ‖a‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), sq, sq,
    ← CStarRing.norm_star_mul_self, ← CStarRing.norm_star_mul_self]
  have hmul : star (CStarMatrix.twoByTwo 0 0 0 a) * CStarMatrix.twoByTwo 0 0 0 a =
      CStarMatrix.twoByTwo 0 0 0 (star a * a) := by simp
  rw [hmul]
  have hle : CStarMatrix.twoByTwo 0 0 0 (star a * a) ≤
      (‖star a * a‖ : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) A) := by
    rw [← sub_nonneg, ← CStarMatrix.twoByTwo_one, CStarMatrix.smul_twoByTwo,
      CStarMatrix.twoByTwo_sub]
    simp only [smul_zero, sub_zero, CStarMatrix.nonneg_twoByTwo_diag_iff]
    refine ⟨smul_nonneg (norm_nonneg _) zero_le_one, sub_nonneg.mpr ?_⟩
    simpa [Algebra.algebraMap_eq_smul_one] using
      (star_mul_self_nonneg a).isSelfAdjoint.le_algebraMap_norm_self
  have hnn : (0 : CStarMatrix (Fin 2) (Fin 2) A) ≤
      CStarMatrix.twoByTwo 0 0 0 (star a * a) :=
    CStarMatrix.nonneg_twoByTwo_diag_iff.mpr ⟨le_rfl, star_mul_self_nonneg a⟩
  by_cases ha0 : ‖star a * a‖ = 0
  · have h0 : star a * a = 0 := norm_eq_zero.mp ha0
    simp [h0]
  · have hpos' : 0 < ‖star a * a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha0)
    have hcoe (r : ℝ) (M : CStarMatrix (Fin 2) (Fin 2) A) : (r : ℂ) • M = r • M := by
      ext i j; exact Complex.coe_smul r (M i j)
    have hn1 : ‖((‖star a * a‖⁻¹ : ℝ) : ℂ) •
        CStarMatrix.twoByTwo 0 0 0 (star a * a)‖ ≤ 1 := by
      have hnnC : 0 ≤ ((‖star a * a‖⁻¹ : ℝ) : ℂ) •
          CStarMatrix.twoByTwo 0 0 0 (star a * a) := by
        rw [hcoe]; exact smul_nonneg (inv_nonneg.mpr hpos'.le) hnn
      rw [CStarAlgebra.norm_le_one_iff_of_nonneg _ hnnC, hcoe]
      have hle' := smul_le_smul_of_nonneg_left hle (inv_nonneg.mpr hpos'.le)
      simpa [smul_smul, inv_mul_cancel₀ ha0] using hle'
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos'.le),
      inv_mul_le_one₀ hpos'] at hn1
    exact hn1

/-- **Ando's 1973 theorem (exact finite-dimensional form)**: in any finite-dimensional unital
$C^*$-algebra `A` (in particular `CStarMatrix (Fin n) (Fin n) ℂ`), `HasNumericalRadiusLeOne x`
holds iff there exists a self-adjoint `h : A` with
$0 \le \begin{pmatrix} 1 + h & x \\ x^* & 1 - h \end{pmatrix}$ in $M_2(A)$. -/
theorem hasNumericalRadiusLeOne_iff_exists_twoByTwo_nonneg_of_finiteDimensional {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A] {x : A} :
    HasNumericalRadiusLeOne x ↔
      ∃ h : A, IsSelfAdjoint h ∧
        (0 : CStarMatrix (Fin 2) (Fin 2) A) ≤ CStarMatrix.twoByTwo (1 + h) x (star x) (1 - h) := by
  refine ⟨fun hx ↦ ?_, fun ⟨h, hh, hpos⟩ ↦ ?_⟩
  · have hseq : ∀ n : ℕ, ∃ h : A, IsSelfAdjoint h ∧
        (0 : CStarMatrix (Fin 2) (Fin 2) A) ≤
          CStarMatrix.twoByTwo ((1 + 1 / (n + 1 : ℝ)) • (1 : A) + h) x (star x)
            ((1 + 1 / (n + 1 : ℝ)) • (1 : A) - h) := fun n ↦
      hasNumericalRadiusLeOne_iff_forall_pos_exists_twoByTwo_nonneg.mp hx (1 / (n + 1 : ℝ))
        (by positivity)
    choose h hh hpos using hseq
    have hball : ∀ n : ℕ, h n ∈ Metric.closedBall (0 : A) 2 := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : 0 ≤ (1 + 1 / (n + 1 : ℝ)) • (1 : A) + h n :=
        CStarMatrix.nonneg_topLeft_of_nonneg_twoByTwo (hpos n)
      have h2 : 0 ≤ (1 + 1 / (n + 1 : ℝ)) • (1 : A) - h n :=
        CStarMatrix.nonneg_botRight_of_nonneg_twoByTwo (hpos n)
      have hc : (1 + 1 / (n + 1 : ℝ)) ≤ 2 := by
        have hle1 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      have hle2 : h n ≤ (2 : ℝ) • (1 : A) := (sub_nonneg.mp h2).trans
        (smul_le_smul_of_nonneg_right hc zero_le_one)
      have hge2 : -(h n) ≤ (2 : ℝ) • (1 : A) := by
        have : -(h n) ≤ (1 + 1 / (n + 1 : ℝ)) • (1 : A) := by
          rw [← sub_nonneg, sub_neg_eq_add]; exact h1
        exact this.trans (smul_le_smul_of_nonneg_right hc zero_le_one)
      have hnorm : ‖(1 / 2 : ℝ) • h n‖ ≤ 1 := by
        rcases subsingleton_or_nontrivial A with _ | _
        · rw [Subsingleton.elim ((1 / 2 : ℝ) • h n) 0, norm_zero]; exact zero_le_one
        · have hsa : IsSelfAdjoint ((1 / 2 : ℝ) • h n) :=
            (IsSelfAdjoint.all (1 / 2 : ℝ)).smul (hh n)
          have : IsStarNormal ((1 / 2 : ℝ) • h n) := hsa.isStarNormal
          obtain ⟨φ, hφ, hφn⟩ :=
            TauCeti.exists_mem_extremePoints_stateSpace_norm_eq ((1 / 2 : ℝ) • h n)
          rw [← hφn]
          have him : (φ ((1 / 2 : ℝ) • h n)).im = 0 :=
            TauCeti.isSelfAdjoint_iff_forall_extremePoints_im_eq_zero.mp hsa φ hφ
          have hre_le : (φ ((1 / 2 : ℝ) • h n)).re ≤ 1 := by
            have hle1 : (1 / 2 : ℝ) • h n ≤ 1 := by
              have := smul_le_smul_of_nonneg_left hle2 (by positivity : (0 : ℝ) ≤ 1 / 2)
              simpa [smul_smul] using this
            have hp := TauCeti.map_nonneg_of_mem_stateSpace hφ.1 (sub_nonneg.mpr hle1)
            have hv : φ (1 - (1 / 2 : ℝ) • h n) = 1 - φ ((1 / 2 : ℝ) • h n) := by
              change (WeakDual.toStrongDual φ) (1 - (1 / 2 : ℝ) • h n) = _
              rw [map_sub, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
                TauCeti.map_one_of_mem_stateSpace hφ.1]
            rw [hv, Complex.nonneg_iff] at hp; simp at hp; linarith
          have hre_ge : -1 ≤ (φ ((1 / 2 : ℝ) • h n)).re := by
            have hge1 : -((1 / 2 : ℝ) • h n) ≤ 1 := by
              have := smul_le_smul_of_nonneg_left hge2 (by positivity : (0 : ℝ) ≤ 1 / 2)
              simpa [smul_smul, smul_neg] using this
            have hnn1 : 0 ≤ 1 + (1 / 2 : ℝ) • h n := by
              simpa [sub_neg_eq_add] using sub_nonneg.mpr hge1
            have hp := TauCeti.map_nonneg_of_mem_stateSpace hφ.1 hnn1
            have hv : φ (1 + (1 / 2 : ℝ) • h n) = 1 + φ ((1 / 2 : ℝ) • h n) := by
              change (WeakDual.toStrongDual φ) (1 + (1 / 2 : ℝ) • h n) = _
              rw [map_add, WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply,
                TauCeti.map_one_of_mem_stateSpace hφ.1]
            rw [hv, Complex.nonneg_iff] at hp; simp at hp; linarith
          rw [← Complex.re_add_im (φ _), him, Complex.ofReal_zero, zero_mul, add_zero,
            Complex.norm_real, Real.norm_eq_abs, abs_le]
          exact ⟨hre_ge, hre_le⟩
      rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)] at hnorm
      linarith
    have : ProperSpace A := FiniteDimensional.proper_rclike ℂ A
    obtain ⟨h₀, -, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall (0 : A) 2).tendsto_subseq hball
    have hh₀ : IsSelfAdjoint h₀ := by
      rw [isSelfAdjoint_iff]
      have hlim_star : Filter.Tendsto (star ∘ (h ∘ φ)) Filter.atTop (𝓝 h₀) := by
        rw [show star ∘ (h ∘ φ) = h ∘ φ from funext fun n ↦ (hh (φ n)).star_eq]
        exact hφ_lim
      exact tendsto_nhds_unique ((continuous_star.tendsto h₀).comp hφ_lim) hlim_star
    refine ⟨h₀, hh₀, ?_⟩
    let M : ℕ → CStarMatrix (Fin 2) (Fin 2) A := fun n ↦
      CStarMatrix.twoByTwo ((1 + 1 / (φ n + 1 : ℝ)) • (1 : A) + h (φ n)) x (star x)
        ((1 + 1 / (φ n + 1 : ℝ)) • (1 : A) - h (φ n))
    let M₀ : CStarMatrix (Fin 2) (Fin 2) A := CStarMatrix.twoByTwo (1 + h₀) x (star x) (1 - h₀)
    have hnorm_bound (n : ℕ) :
        ‖M n - M₀‖ ≤ 2 * ((1 / (φ n + 1 : ℝ)) * ‖(1 : A)‖ + ‖h (φ n) - h₀‖) := by
      have hdiff : M n - M₀ =
          CStarMatrix.twoByTwo ((1 / (φ n + 1 : ℝ)) • (1 : A) + (h (φ n) - h₀)) 0 0 0 +
            CStarMatrix.twoByTwo 0 0 0 ((1 / (φ n + 1 : ℝ)) • (1 : A) - (h (φ n) - h₀)) := by
        refine CStarMatrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp [M, M₀, add_smul, one_smul] <;> abel
      have hsn : ‖(1 / (φ n + 1 : ℝ)) • (1 : A)‖ = (1 / (φ n + 1 : ℝ)) * ‖(1 : A)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc ‖M n - M₀‖
        _ ≤ ‖CStarMatrix.twoByTwo ((1 / (φ n + 1 : ℝ)) • (1 : A) + (h (φ n) - h₀)) 0 0 0‖ +
              ‖CStarMatrix.twoByTwo 0 0 0 ((1 / (φ n + 1 : ℝ)) • (1 : A) - (h (φ n) - h₀))‖ := by
            rw [hdiff]; exact norm_add_le _ _
        _ ≤ ‖(1 / (φ n + 1 : ℝ)) • (1 : A) + (h (φ n) - h₀)‖ +
              ‖(1 / (φ n + 1 : ℝ)) • (1 : A) - (h (φ n) - h₀)‖ :=
            add_le_add (norm_twoByTwo_topLeft_le _) (norm_twoByTwo_botRight_le _)
        _ ≤ (‖(1 / (φ n + 1 : ℝ)) • (1 : A)‖ + ‖h (φ n) - h₀‖) +
              (‖(1 / (φ n + 1 : ℝ)) • (1 : A)‖ + ‖h (φ n) - h₀‖) :=
            add_le_add (norm_add_le _ _) (norm_sub_le _ _)
        _ = 2 * ((1 / (φ n + 1 : ℝ)) * ‖(1 : A)‖ + ‖h (φ n) - h₀‖) := by rw [hsn]; ring
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (φ n + 1 : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have hhn : Filter.Tendsto (fun n : ℕ ↦ ‖h (φ n) - h₀‖) Filter.atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim
    have hbound_lim : Filter.Tendsto
        (fun n : ℕ ↦ 2 * ((1 / (φ n + 1 : ℝ)) * ‖(1 : A)‖ + ‖h (φ n) - h₀‖))
        Filter.atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        ((hinv.mul tendsto_const_nhds).add hhn)
    have hmat_lim : Filter.Tendsto M Filter.atTop (𝓝 M₀) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_bound hbound_lim
    have hclosed : IsClosed (Set.Ici (0 : CStarMatrix (Fin 2) (Fin 2) A)) := isClosed_Ici
    exact hclosed.mem_of_tendsto hmat_lim (Filter.Eventually.of_forall fun n ↦ hpos (φ n))
  · rw [hasNumericalRadiusLeOne_iff_forall_pos_exists_twoByTwo_nonneg]
    intro ε hε
    refine ⟨h, hh, ?_⟩
    have hadd : CStarMatrix.twoByTwo ((1 + ε) • (1 : A) + h) x (star x) ((1 + ε) • (1 : A) - h) =
        CStarMatrix.twoByTwo (1 + h) x (star x) (1 - h) +
          CStarMatrix.twoByTwo (ε • (1 : A)) 0 0 (ε • (1 : A)) := by
      simp [add_smul, one_smul]; abel_nf
    rw [hadd]
    exact add_nonneg hpos (CStarMatrix.nonneg_twoByTwo_diag_iff.mpr
      ⟨smul_nonneg hε.le zero_le_one, smul_nonneg hε.le zero_le_one⟩)

end AndoTheorem

end CStarAlgebra
end
