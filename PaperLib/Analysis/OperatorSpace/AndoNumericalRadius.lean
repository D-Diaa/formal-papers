module

public import PaperLib.Analysis.OperatorSpace.NumericalRadius
public import PaperLib.Analysis.OperatorSpace.OperatorSystemLifting
public import PaperLib.Analysis.OperatorSpace.OperatorSystemTensor

import PaperLib.Analysis.OperatorSpace.UniversalCStar
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# $2 \times 2$ Toeplitz Operator System $T_2$ and Degree-$1$ Circle Nuclearity

Building on `PaperLib.Analysis.OperatorSpace.NumericalRadius` (the numerical-radius condition
and Ando's 1973 $2 \times 2$ block-positivity theorem), this module proves that the $2 \times 2$
Toeplitz operator system $T_2 \subseteq \mathrm{M}_2(\mathbb{C})$ is both OMAX and $C^*$-nuclear,
and that the degree-$1$ circle operator system
$C(S^1)_{(1)} = \mathrm{span}\{1, z, \bar{z}\} \subseteq C(S^1)$ is $C^*$-nuclear.

## Main declarations

- `CStarAlgebra.nilpotentTwo`, `CStarAlgebra.nilpotentTwo_def`, `CStarAlgebra.nilpotentTwo_apply`,
  `CStarAlgebra.hasNumericalRadiusLeOne_nilpotentTwo`, `CStarAlgebra.norm_nilpotentTwo`,
  `CStarAlgebra.toeplitzTwoOpSys`, `CStarAlgebra.toeplitzTwoOpSys_def`,
  `CStarAlgebra.mem_toeplitzTwoOpSys_iff`, `CStarAlgebra.isOMAX_toeplitzTwoOpSys`,
  `CStarAlgebra.isCStarNuclear_toeplitzTwoOpSys`.
- `CStarAlgebra.circleId`, `CStarAlgebra.circleId_def`, `CStarAlgebra.circleId_apply`,
  `CStarAlgebra.circleDegreeOneOpSys`, `CStarAlgebra.circleDegreeOneOpSys_def`,
  `CStarAlgebra.isCStarNuclear_circleDegreeOneOpSys`.

## Source correspondence

- T. Ando, *Structure of operators with numerical radius one*, Acta Sci. Math. (Szeged) **34**
  (1973), 11–15.
- A. Kavruk, V. I. Paulsen, I. G. Todorov, and M. Tomforde, *Tensor products of operator systems*,
  J. Funct. Anal. **261** (2011), 267–299, and *Quotients, exactness, and nuclearity in the
  operator system category*, Adv. Math. **235** (2013), 321–360.
- D. Farenick and V. I. Paulsen, *Operator system quotients of matrix algebras and their tensor
  products*, Math. Scand. **111** (2012), 210–243.
-/

@[expose] public section
noncomputable section
open scoped CStarAlgebra ComplexOrder InnerProductSpace TensorProduct Topology

namespace CStarAlgebra

/-! ### Section 1: $2 \times 2$ Toeplitz Operator System $T_2$ (OMAX and $C^*$-Nuclearity) -/

section ToeplitzTwo

/-- The scaled $2 \times 2$ nilpotent generator $\begin{pmatrix} 0 & 2 \\ 0 & 0 \end{pmatrix}$ in
`CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
def nilpotentTwo : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.twoByTwo 0 2 0 0

/-- Definitional unfolding of `CStarAlgebra.nilpotentTwo`. -/
theorem nilpotentTwo_def : nilpotentTwo = CStarMatrix.twoByTwo 0 2 0 0 := rfl

/-- Entrywise evaluation of `CStarAlgebra.nilpotentTwo`. -/
@[simp, grind =] theorem nilpotentTwo_apply (i j : Fin 2) :
    nilpotentTwo i j = if i = 0 ∧ j = 1 then 2 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [nilpotentTwo]

/-- Positive witness: `nilpotentTwo` has numerical radius at most `1` (despite having norm `2`). -/
theorem hasNumericalRadiusLeOne_nilpotentTwo : HasNumericalRadiusLeOne nilpotentTwo := by
  rw [hasNumericalRadiusLeOne_iff_forall_circle]
  intro ζ
  rw [← sub_nonneg]
  have h : (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) -
      (1 / 2 : ℂ) • ((ζ : ℂ) • nilpotentTwo + star (ζ : ℂ) • star nilpotentTwo) =
      CStarMatrix.twoByTwo 1 (-(ζ : ℂ)) (star (-(ζ : ℂ))) 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [nilpotentTwo] <;> ring
  rw [h, CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one, norm_neg, Circle.norm_coe]

/-- The operator norm of `nilpotentTwo` equals `2`, witnessing that `HasNumericalRadiusLeOne`
strictly generalizes `‖x‖ ≤ 1`. -/
theorem norm_nilpotentTwo : ‖nilpotentTwo‖ = 2 := by
  have hsq : ‖nilpotentTwo‖ ^ 2 = 4 := by
    rw [sq, ← CStarRing.norm_star_mul_self]
    have hmul : star nilpotentTwo * nilpotentTwo = CStarMatrix.twoByTwo 0 0 0 (4 : ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [nilpotentTwo]; norm_num
    rw [hmul]
    have hle : ‖CStarMatrix.twoByTwo (0 : ℂ) 0 0 4‖ ≤ 4 := by
      have h1 : ‖((1 / 4 : ℂ) • CStarMatrix.twoByTwo (0 : ℂ) 0 0 4)‖ ≤ 1 := by
        have hnn : 0 ≤ (1 / 4 : ℝ) • CStarMatrix.twoByTwo (0 : ℂ) 0 0 4 :=
          smul_nonneg (by positivity)
            (CStarMatrix.nonneg_twoByTwo_diag_iff.mpr ⟨le_rfl, by norm_num⟩)
        have hnnC : 0 ≤ (1 / 4 : ℂ) • CStarMatrix.twoByTwo (0 : ℂ) 0 0 4 := by
          have h14 : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by push_cast; rfl
          rwa [← h14, Complex.coe_smul]
        rw [CStarAlgebra.norm_le_one_iff_of_nonneg _ hnnC, ← sub_nonneg,
          ← CStarMatrix.twoByTwo_one, CStarMatrix.smul_twoByTwo, CStarMatrix.twoByTwo_sub]
        have hdiag : CStarMatrix.twoByTwo (1 - (1 / 4 : ℂ) • (0 : ℂ)) (0 - (1 / 4 : ℂ) • (0 : ℂ))
            (0 - (1 / 4 : ℂ) • (0 : ℂ)) (1 - (1 / 4 : ℂ) • (4 : ℂ)) =
            CStarMatrix.twoByTwo (1 : ℂ) 0 0 0 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        rw [hdiag, CStarMatrix.nonneg_twoByTwo_diag_iff]
        norm_num
      rw [norm_smul, norm_div, norm_one, Complex.norm_ofNat] at h1
      linarith
    have hge : 4 ≤ ‖CStarMatrix.twoByTwo (0 : ℂ) 0 0 4‖ := by
      simpa using CStarMatrix.norm_entry_le_norm (M := CStarMatrix.twoByTwo (0 : ℂ) 0 0 4)
        (i := 1) (j := 1)
    exact le_antisymm hle hge
  nlinarith [norm_nonneg nilpotentTwo]

/-- The $2 \times 2$ Toeplitz operator system $T_2 = \mathcal{O}_s \subseteq M_2(\mathbb{C})$,
generated by `nilpotentTwo`. -/
def toeplitzTwoOpSys : Submodule ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  Submodule.opSysOfTuple (fun _ : Fin 1 ↦ nilpotentTwo)

/-- Definitional unfolding of `CStarAlgebra.toeplitzTwoOpSys`. -/
theorem toeplitzTwoOpSys_def :
    toeplitzTwoOpSys = Submodule.opSysOfTuple (fun _ : Fin 1 ↦ nilpotentTwo) := rfl

/-- Membership characterization: a $2 \times 2$ complex matrix belongs to `toeplitzTwoOpSys` iff
its diagonal entries are equal (`M 0 0 = M 1 1`). -/
@[simp, grind =] theorem mem_toeplitzTwoOpSys_iff (M : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    M ∈ toeplitzTwoOpSys ↔ M 0 0 = M 1 1 := by
  refine ⟨fun hM ↦ ?_, fun hdiag ↦ ?_⟩
  · rw [toeplitzTwoOpSys_def, Submodule.opSysOfTuple_def] at hM
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hu hv ↦ by simp [hu, hv])
      (fun c _ _ hu ↦ by simp [hu]) hM
    rintro _ ((rfl | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> simp [nilpotentTwo]
  · have hdecomp : M = M 0 0 • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) +
        (M 0 1 / 2) • nilpotentTwo + (M 1 0 / 2) • star nilpotentTwo := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [nilpotentTwo, hdiag]
    rw [hdecomp]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.one_mem_opSysOfTuple _))
      (Submodule.smul_mem _ _ (Submodule.apply_mem_opSysOfTuple _ 0)))
      (Submodule.smul_mem _ _ (Submodule.star_apply_mem_opSysOfTuple _ 0))

private lemma cfc_shift_sqrt_and_inv {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {b : B} (hb : 0 ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D E : B, IsSelfAdjoint D ∧ IsSelfAdjoint E ∧
      D * D = b + (δ : ℝ) • (1 : B) ∧ D * E = 1 ∧ E * D = 1 := by
  let f : ℝ → ℝ := fun t ↦ Real.sqrt (t + δ)
  let g : ℝ → ℝ := fun t ↦ (Real.sqrt (t + δ))⁻¹
  have hf_cont : ContinuousOn f (spectrum ℝ b) :=
    (Real.continuous_sqrt.comp (continuous_id.add continuous_const)).continuousOn
  have hg_cont : ContinuousOn g (spectrum ℝ b) := by
    refine ContinuousOn.inv₀ hf_cont fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hb ht
    exact (Real.sqrt_pos.mpr (by linarith)).ne'
  let D : B := cfc f b
  let E : B := cfc g b
  have hD_sa : IsSelfAdjoint D := cfc_predicate f b
  have hE_sa : IsSelfAdjoint E := cfc_predicate g b
  have hDD : D * D = b + (δ : ℝ) • (1 : B) := by
    rw [← cfc_mul f f b hf_cont hf_cont]
    have hcongr : cfc (fun t ↦ f t * f t) b = cfc (fun t : ℝ ↦ t + δ) b :=
      cfc_congr fun t ht ↦ Real.mul_self_sqrt (by linarith [spectrum_nonneg_of_nonneg hb ht])
    rw [hcongr, cfc_add b (fun t : ℝ ↦ t) (fun _ ↦ δ) continuousOn_id continuousOn_const,
      cfc_id' ℝ b, cfc_const δ b, Algebra.algebraMap_eq_smul_one]
  have hDE : D * E = 1 := by
    rw [← cfc_mul f g b hf_cont hg_cont]
    have hcongr : cfc (fun t ↦ f t * g t) b = cfc (fun _ : ℝ ↦ (1 : ℝ)) b :=
      cfc_congr fun t ht ↦ mul_inv_cancel₀
        (Real.sqrt_pos.mpr (by linarith [spectrum_nonneg_of_nonneg hb ht])).ne'
    rw [hcongr, cfc_const_one ℝ b]
  have hED : E * D = 1 := by
    rw [← cfc_mul g f b hg_cont hf_cont]
    have hcongr : cfc (fun t ↦ g t * f t) b = cfc (fun _ : ℝ ↦ (1 : ℝ)) b :=
      cfc_congr fun t ht ↦ inv_mul_cancel₀
        (Real.sqrt_pos.mpr (by linarith [spectrum_nonneg_of_nonneg hb ht])).ne'
    rw [hcongr, cfc_const_one ℝ b]
  exact ⟨D, E, hD_sa, hE_sa, hDD, hDE, hED⟩

private lemma exists_circle_decomp_of_nonneg_twoByTwo {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {b₀ b₁ : B} (h : 0 ≤ CStarMatrix.twoByTwo b₀ b₁ (star b₁) b₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (ζ : Fin m → Circle) (q : Fin m → B),
      (∀ r, 0 ≤ q r) ∧ (∑ r, q r = b₀ + (ε : ℂ) • (1 : B)) ∧
      (∑ r, (ζ r : ℂ) • q r = b₁) := by
  have hb₀ : 0 ≤ b₀ := CStarMatrix.nonneg_topLeft_of_nonneg_twoByTwo h
  obtain ⟨D, E, hD_sa, hE_sa, hDD, hDE, hED⟩ := cfc_shift_sqrt_and_inv hb₀ (half_pos hε)
  let c : B := E * b₁ * E
  have hc_norm : ‖c‖ ≤ 1 := by
    rw [← CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one]
    have hshift : (0 : CStarMatrix (Fin 2) (Fin 2) B) ≤
        CStarMatrix.twoByTwo (b₀ + (ε / 2 : ℝ) • 1) b₁ (star b₁) (b₀ + (ε / 2 : ℝ) • 1) := by
      have hadd : CStarMatrix.twoByTwo (b₀ + (ε / 2 : ℝ) • 1) b₁ (star b₁) (b₀ + (ε / 2 : ℝ) • 1) =
          CStarMatrix.twoByTwo b₀ b₁ (star b₁) b₀ +
            CStarMatrix.twoByTwo ((ε / 2 : ℝ) • 1) 0 0 ((ε / 2 : ℝ) • 1) := by simp
      rw [hadd]
      exact add_nonneg h (CStarMatrix.nonneg_twoByTwo_diag_iff.mpr
        ⟨smul_nonneg (half_pos hε).le zero_le_one, smul_nonneg (half_pos hε).le zero_le_one⟩)
    have hconj := conjugate_nonneg_cstar hshift (CStarMatrix.twoByTwo E 0 0 E)
    have heq : star (CStarMatrix.twoByTwo E 0 0 E) *
        CStarMatrix.twoByTwo (b₀ + (ε / 2 : ℝ) • 1) b₁ (star b₁) (b₀ + (ε / 2 : ℝ) • 1) *
        CStarMatrix.twoByTwo E 0 0 E = CStarMatrix.twoByTwo 1 c (star c) 1 := by
      have hEbE : E * (b₀ + (ε / 2 : ℝ) • 1) * E = 1 := by
        rw [← hDD, ← mul_assoc, hED, one_mul, hDE]
      simp only [CStarMatrix.star_twoByTwo, hE_sa.star_eq, star_zero, CStarMatrix.twoByTwo_mul,
        mul_zero, zero_mul, add_zero, zero_add, hEbE, c, star_mul, mul_assoc]
    rwa [heq] at hconj
  let U := halmosUnitaryDilation hc_norm
  have hU_unit := halmosUnitaryDilation_mem_unitary hc_norm
  let δ : ℝ := (ε / 4) / (‖D‖ ^ 2 + 1)
  have hδ : 0 < δ := div_pos (by positivity) (by positivity)
  obtain ⟨m, ζ₀, p, hp_nn, hp_sum, hdist, -⟩ := exists_unitary_approx_partition hU_unit hδ
  let q₀ : Fin m → B := fun k ↦ D * (p k 0 0) * D
  have hq₀_nn (k : Fin m) : 0 ≤ q₀ k := by
    have h0 := conjugate_nonneg_cstar (CStarMatrix.nonneg_topLeft_of_nonneg_twoByTwo
      (show 0 ≤ CStarMatrix.twoByTwo (p k 0 0) (p k 0 1) (p k 1 0) (p k 1 1) by
        convert hp_nn k; ext i j; fin_cases i <;> fin_cases j <;> simp)) D
    simpa [q₀, hD_sa.star_eq] using h0
  have hq₀_sum : ∑ k : Fin m, q₀ k = b₀ + (ε / 2 : ℝ) • (1 : B) := by
    have hsum_top : ∑ k : Fin m, p k 0 0 = 1 := by
      have h0 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) B ↦ M 0 0) hp_sum
      simpa [CStarMatrix.sum_apply] using h0
    simp only [q₀, ← Finset.mul_sum, ← Finset.sum_mul, hsum_top, mul_one, hDD]
  let W : B := ∑ k : Fin m, (ζ₀ k : ℂ) • q₀ k
  let Δ : B := b₁ - W
  have hΔ_norm : ‖Δ‖ ≤ ε / 4 := by
    have hb₁_eq : b₁ = D * c * D := by
      calc b₁ = (D * E) * b₁ * (E * D) := by rw [hDE, hED, one_mul, mul_one]
        _ = D * c * D := by simp only [c, mul_assoc]
    have hW_eq : W = D * ((∑ k : Fin m, (ζ₀ k : ℂ) • p k) 0 0) * D := by
      simp only [W, q₀, CStarMatrix.sum_apply, CStarMatrix.smul_apply, Finset.mul_sum,
        Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    have hΔ_eq : Δ = D * ((U - ∑ k : Fin m, (ζ₀ k : ℂ) • p k) 0 0) * D := by
      dsimp only [Δ, U]
      rw [hb₁_eq, hW_eq, CStarMatrix.sub_apply, halmosUnitaryDilation_apply_zero_zero,
        mul_sub, sub_mul]
    rw [hΔ_eq]
    calc ‖D * ((U - ∑ k : Fin m, (ζ₀ k : ℂ) • p k) 0 0) * D‖
      _ ≤ ‖D‖ * ‖(U - ∑ k : Fin m, (ζ₀ k : ℂ) • p k) 0 0‖ * ‖D‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg D))
      _ ≤ ‖D‖ * δ * ‖D‖ := by
          gcongr
          exact (CStarMatrix.norm_entry_le_norm (M := _) (i := 0) (j := 0)).trans hdist
      _ = ‖D‖ ^ 2 * δ := by ring
      _ ≤ (‖D‖ ^ 2 + 1) * δ := by nlinarith [hδ]
      _ = ε / 4 := by dsimp [δ]; field_simp [show ‖D‖ ^ 2 + 1 ≠ 0 by positivity]
  let Δre : B := (realPart Δ : B)
  let Δim : B := (imaginaryPart Δ : B)
  have hre_norm : ‖Δre‖ ≤ ε / 4 := by
    dsimp only [Δre]
    rw [realPart_apply_coe, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (2 : ℝ)⁻¹ * ‖Δ + star Δ‖
      _ ≤ (2 : ℝ)⁻¹ * (‖Δ‖ + ‖star Δ‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ = ‖Δ‖ := by rw [norm_star]; ring
      _ ≤ ε / 4 := hΔ_norm
  have him_norm : ‖Δim‖ ≤ ε / 4 := by
    dsimp only [Δim]
    rw [imaginaryPart_apply_coe, norm_smul, norm_neg, Complex.norm_I, one_mul, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    calc (2 : ℝ)⁻¹ * ‖Δ - star Δ‖
      _ ≤ (2 : ℝ)⁻¹ * (‖Δ‖ + ‖star Δ‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ = ‖Δ‖ := by rw [norm_star]; ring
      _ ≤ ε / 4 := hΔ_norm
  have hsa_pos (y : B) (hy : IsSelfAdjoint y) (hn : ‖y‖ ≤ ε / 4) :
      0 ≤ (ε / 8 : ℝ) • (1 : B) + (1 / 2 : ℝ) • y := by
    have hle : -(1 / 2 : ℝ) • y ≤ (ε / 8 : ℝ) • (1 : B) := by
      have h1 : (-(1 / 2 : ℝ)) • y ≤ algebraMap ℝ B ‖(-(1 / 2 : ℝ)) • y‖ :=
        ((IsSelfAdjoint.all (-(1 / 2 : ℝ))).smul hy).le_algebraMap_norm_self
      refine h1.trans ?_
      rw [Algebra.algebraMap_eq_smul_one]
      refine smul_le_smul_of_nonneg_right ?_ zero_le_one
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      linarith
    have hneg : -((1 / 2 : ℝ) • y) ≤ (ε / 8 : ℝ) • (1 : B) := by simpa [neg_smul] using hle
    simpa [sub_neg_eq_add] using sub_nonneg.mpr hneg
  let R : Fin 4 → B := ![
    (ε / 8 : ℝ) • 1 + (1 / 2 : ℝ) • Δre,
    (ε / 8 : ℝ) • 1 - (1 / 2 : ℝ) • Δre,
    (ε / 8 : ℝ) • 1 + (1 / 2 : ℝ) • Δim,
    (ε / 8 : ℝ) • 1 - (1 / 2 : ℝ) • Δim]
  let z4 : Fin 4 → Circle :=
    ![1, -1, ⟨Complex.I, mem_sphere_zero_iff_norm.2 (by simp)⟩,
      ⟨-Complex.I, mem_sphere_zero_iff_norm.2 (by simp)⟩]
  have hR_nn (j : Fin 4) : 0 ≤ R j := by
    fin_cases j
    · exact hsa_pos Δre (realPart Δ).2 hre_norm
    · simpa [R, sub_eq_add_neg, smul_neg] using
        hsa_pos (-Δre) (realPart Δ).2.neg (by simpa using hre_norm)
    · exact hsa_pos Δim (imaginaryPart Δ).2 him_norm
    · simpa [R, sub_eq_add_neg, smul_neg] using
        hsa_pos (-Δim) (imaginaryPart Δ).2.neg (by simpa using him_norm)
  let ζ : Fin (m + 4) → Circle := Fin.addCases ζ₀ z4
  let q : Fin (m + 4) → B := Fin.addCases q₀ R
  refine ⟨m + 4, ζ, q, fun r ↦ ?_, ?_, ?_⟩
  · refine Fin.addCases (fun k ↦ ?_) (fun j ↦ ?_) r
    · simpa [q] using hq₀_nn k
    · simpa [q] using hR_nn j
  · rw [Fin.sum_univ_add]
    simp only [q, Fin.addCases_left, Fin.addCases_right, hq₀_sum, Fin.sum_univ_four, R,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Complex.coe_smul]
    have hRsum : ((ε / 8 : ℝ) • (1 : B) + (1 / 2 : ℝ) • Δre) +
        ((ε / 8 : ℝ) • 1 - (1 / 2 : ℝ) • Δre) +
        ((ε / 8 : ℝ) • 1 + (1 / 2 : ℝ) • Δim) +
        ((ε / 8 : ℝ) • 1 - (1 / 2 : ℝ) • Δim) = (ε / 2 : ℝ) • (1 : B) := by
      have h4 : (ε / 8 : ℝ) + ε / 8 + ε / 8 + ε / 8 = ε / 2 := by ring
      rw [← h4, add_smul, add_smul, add_smul]; abel
    rw [hRsum, add_assoc, ← add_smul, add_halves]
  · rw [Fin.sum_univ_add]
    simp only [q, ζ, Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_four, R, z4,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Circle.coe_one, Circle.coe_neg,
      one_smul, neg_smul]
    have hW : ∑ k : Fin m, (ζ₀ k : ℂ) • q₀ k = W := rfl
    rw [hW]
    have h4 : ((ε / 8 : ℝ) • (1 : B) + (1 / 2 : ℝ) • Δre) +
        -((ε / 8 : ℝ) • 1 - (1 / 2 : ℝ) • Δre) +
        Complex.I • ((ε / 8 : ℝ) • 1 + (1 / 2 : ℝ) • Δim) +
        -(Complex.I • ((ε / 8 : ℝ) • 1 - (1 / 2 : ℝ) • Δim)) = Δ := by
      have hre : (1 / 2 : ℝ) • Δre + (1 / 2 : ℝ) • Δre = Δre := by
        rw [← add_smul]; norm_num
      have him : (1 / 2 : ℝ) • Δim + (1 / 2 : ℝ) • Δim = Δim := by
        rw [← add_smul]; norm_num
      calc ((ε / 8 : ℝ) • (1 : B) + (1 / 2 : ℝ) • Δre) +
            -((ε / 8 : ℝ) • 1 - (1 / 2 : ℝ) • Δre) +
            Complex.I • ((ε / 8 : ℝ) • 1 + (1 / 2 : ℝ) • Δim) +
            -(Complex.I • ((ε / 8 : ℝ) • 1 - (1 / 2 : ℝ) • Δim))
        _ = ((1 / 2 : ℝ) • Δre + (1 / 2 : ℝ) • Δre) +
            Complex.I • ((1 / 2 : ℝ) • Δim + (1 / 2 : ℝ) • Δim) := by
            rw [smul_add, smul_sub, smul_add]; abel
        _ = Δre + Complex.I • Δim := by rw [hre, him]
        _ = Δ := realPart_add_I_smul_imaginaryPart Δ
    rw [h4]; dsimp [Δ]; abel

/-- **Farenick–Paulsen / Kavruk–Paulsen–Todorov–Tomforde**: the $2 \times 2$ Toeplitz operator
system $T_2 = \mathcal{O}_s \subseteq M_2(\mathbb{C})$ is OMAX (every positive linear map from
$T_2$ into any matrix algebra $M_n(\mathbb{C})$ is completely positive). -/
theorem isOMAX_toeplitzTwoOpSys :
    toeplitzTwoOpSys.IsOMAX (Submodule.isOperatorSystem_opSysOfTuple _) := by
  intro n φ hφ k M hM
  let B₀ : CStarMatrix (Fin k) (Fin k) ℂ :=
    CStarMatrix.ofMatrix (Matrix.of fun p q ↦ (M p q).1 0 0)
  let B₁ : CStarMatrix (Fin k) (Fin k) ℂ :=
    CStarMatrix.ofMatrix (Matrix.of fun p q ↦ (M p q).1 0 1)
  let B₂ : CStarMatrix (Fin k) (Fin k) ℂ :=
    CStarMatrix.ofMatrix (Matrix.of fun p q ↦ (M p q).1 1 0)
  have hM_block : 0 ≤ CStarMatrix.twoByTwo B₀ B₁ B₂ B₀ := by
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
      CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro w
    have hM' := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp
      ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff (M.map toeplitzTwoOpSys.subtype)).mpr hM)
      (fun x : Fin k × Fin 2 ↦ w (x.2, x.1))
    let sw : (Fin k × Fin 2) ≃ (Fin 2 × Fin k) := Equiv.prodComm (Fin k) (Fin 2)
    have heq : (∑ u : Fin 2 × Fin k, ∑ v : Fin 2 × Fin k,
          star (w u) *
            CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.twoByTwo B₀ B₁ B₂ B₀) u v *
            w v) =
        ∑ u : Fin k × Fin 2, ∑ v : Fin k × Fin 2,
          star (w (u.2, u.1)) *
            CStarMatrix.blockNonUnitalStarAlgEquiv (M.map toeplitzTwoOpSys.subtype) u v *
            w (v.2, v.1) := by
      rw [← Equiv.sum_comp sw]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Equiv.sum_comp sw]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hdiag := (mem_toeplitzTwoOpSys_iff (M u.1 v.1).1).mp (M u.1 v.1).2
      rcases u with ⟨p, a⟩; rcases v with ⟨q, b⟩
      fin_cases a <;> fin_cases b <;>
        simp [sw, B₀, B₁, B₂, hdiag, CStarMatrix.blockNonUnitalStarAlgEquiv_apply]
    exact heq.symm ▸ hM'
  have hB₂ : B₂ = star B₁ := by
    have hsa := hM_block.isSelfAdjoint.star_eq
    have h10 := congrArg (fun Z : CStarMatrix (Fin 2) (Fin 2) _ ↦ Z 1 0) hsa
    simpa using h10.symm
  rw [hB₂] at hM_block
  have happrox (m : ℕ) :
      0 ≤ (M.map φ) + (((1 / (m + 1 : ℝ) : ℝ) : ℂ) •
        (1 : CStarMatrix (Fin k) (Fin k) ℂ).map
          (fun z : ℂ ↦ z • φ ⟨1, Submodule.one_mem_opSysOfTuple _⟩)) := by
    obtain ⟨r, ζ, q, hq_nn, hq_sum, hq_b1⟩ :=
      exists_circle_decomp_of_nonneg_twoByTwo hM_block (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ))
    have hq_b2 : ∑ l : Fin r, star (ζ l : ℂ) • q l = star B₁ := by
      have hs := congrArg star hq_b1
      simp only [star_sum, star_smul] at hs
      refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans hs
      rw [(hq_nn l).isSelfAdjoint.star_eq]
    let P : Fin r → toeplitzTwoOpSys := fun l ↦
      ⟨CStarMatrix.twoByTwo 1 (ζ l : ℂ) (star (ζ l : ℂ)) 1, by simp⟩
    have hP_nn (l : Fin r) : 0 ≤ (P l : CStarMatrix (Fin 2) (Fin 2) ℂ) := by
      have hz : (P l : CStarMatrix (Fin 2) (Fin 2) ℂ) =
          CStarMatrix.twoByTwo 1 (ζ l : ℂ) (star (ζ l : ℂ)) 1 := rfl
      rw [hz, CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one]
      simp
    have hdecomp : (M.map φ) + (((1 / (m + 1 : ℝ) : ℝ) : ℂ) •
          (1 : CStarMatrix (Fin k) (Fin k) ℂ).map
            (fun z : ℂ ↦ z • φ ⟨1, Submodule.one_mem_opSysOfTuple _⟩)) =
        ∑ l : Fin r, (q l).map (fun z : ℂ ↦ z • φ (P l)) := by
      refine CStarMatrix.ext fun p q' ↦ ?_
      simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.map_apply,
        CStarMatrix.sum_apply]
      have hMpq : M p q' +
            (((1 / (m + 1 : ℝ) : ℝ) : ℂ) * (1 : CStarMatrix (Fin k) (Fin k) ℂ) p q') •
            ⟨1, Submodule.one_mem_opSysOfTuple _⟩ =
          ∑ l : Fin r, (q l p q') • P l := by
        apply Subtype.ext
        have hdiag := (mem_toeplitzTwoOpSys_iff (M p q').1).mp (M p q').2
        have h00 : (∑ l : Fin r, q l p q') = B₀ p q' +
            ((1 / (m + 1 : ℝ) : ℝ) : ℂ) * (1 : CStarMatrix (Fin k) (Fin k) ℂ) p q' := by
          simpa [CStarMatrix.sum_apply] using
            congrArg (fun Z : CStarMatrix (Fin k) (Fin k) ℂ ↦ Z p q') hq_sum
        have h01 : (∑ l : Fin r, q l p q' * (ζ l : ℂ)) = B₁ p q' := by
          have := congrArg (fun Z : CStarMatrix (Fin k) (Fin k) ℂ ↦ Z p q') hq_b1
          simpa [CStarMatrix.sum_apply, mul_comm] using this
        have h10 : (∑ l : Fin r, q l p q' * star (ζ l : ℂ)) = (star B₁) p q' := by
          have := congrArg (fun Z : CStarMatrix (Fin k) (Fin k) ℂ ↦ Z p q') hq_b2
          simpa [CStarMatrix.sum_apply, mul_comm] using this
        ext a b
        simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum,
          CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.sum_apply, P, smul_eq_mul]
        fin_cases a <;> fin_cases b
        · simpa [B₀] using h00.symm
        · simpa [B₁] using h01.symm
        · have hB2pq : (M p q').1 1 0 = (star B₁) p q' := by
            rw [← hB₂]; rfl
          simpa [hB2pq] using h10.symm
        · simpa [B₀, hdiag] using h00.symm
      have hmap := congrArg φ hMpq
      simpa [map_add, map_smul, map_sum, smul_smul] using hmap
    rw [hdecomp]
    exact Finset.sum_nonneg fun l _ ↦
      Submodule.cstarMatrix_smul_nonneg (hq_nn l) (hφ (P l) (hP_nn l))
  have hlim : Filter.Tendsto (fun m : ℕ ↦ (M.map φ) + (((1 / (m + 1 : ℝ) : ℝ) : ℂ) •
        (1 : CStarMatrix (Fin k) (Fin k) ℂ).map
          (fun z : ℂ ↦ z • φ ⟨1, Submodule.one_mem_opSysOfTuple _⟩)))
      Filter.atTop (𝓝 (M.map φ)) := by
    have h0 : Filter.Tendsto (fun m : ℕ ↦ (((1 / (m + 1 : ℝ) : ℝ) : ℂ))) Filter.atTop (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds (x := M.map φ)).add (h0.smul (tendsto_const_nhds (x :=
      (1 : CStarMatrix (Fin k) (Fin k) ℂ).map
        (fun z : ℂ ↦ z • φ ⟨1, Submodule.one_mem_opSysOfTuple _⟩))))
  exact isClosed_Ici.mem_of_tendsto hlim (Filter.Eventually.of_forall happrox)

private lemma opSysTensorCongr_singleton_mem {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {S : Submodule ℂ A} {n : ℕ} (s : S) (hs : 0 ≤ (s : A))
    (Q : CStarMatrix (Fin n) (Fin n) B) (hQ : 0 ≤ Q) :
    CStarMatrix.ofMatrix (Matrix.of fun i j : Fin n ↦ s ⊗ₜ[ℂ] Q i j) ∈
      Submodule.OpSysTensorAlgMaxCone S B n := by
  let P : CStarMatrix (Fin 1) (Fin 1) S := CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ s)
  have hP : 0 ≤ P.map S.subtype := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
    simpa [P] using conjugate_nonneg_cstar hs (v 0)
  let α : Matrix (Fin 1 × Fin n) (Fin n) ℂ :=
    Matrix.of fun u j ↦ if u.2 = j then 1 else 0
  refine AddSubmonoid.subset_closure ⟨1, n, P, Q, α, hP, hQ, ?_⟩
  ext i j
  rw [Submodule.opSysTensorCongr_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_one, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [α, P]
    · intro v _ hv; simp [α, hv]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro u _ hu; simp [α, hu]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma opSysTensorCongr_twoByTwo_mem {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {S : Submodule ℂ A} {n : ℕ} (P : CStarMatrix (Fin 2) (Fin 2) S) (hP : 0 ≤ P.map S.subtype)
    (Q : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin n) (Fin n) B)) (hQ : 0 ≤ Q) :
    CStarMatrix.ofMatrix (Matrix.of fun i j : Fin n ↦
      ∑ a : Fin 2, ∑ b : Fin 2, P a b ⊗ₜ[ℂ] Q a b i j) ∈
      Submodule.OpSysTensorAlgMaxCone S B n := by
  let Qf : CStarMatrix (Fin (2 * n)) (Fin (2 * n)) B :=
    CStarMatrix.ofMatrix (Matrix.of fun u v ↦
      CStarMatrix.blockNonUnitalStarAlgEquiv Q (finProdFinEquiv.symm u) (finProdFinEquiv.symm v))
  have hQf : 0 ≤ Qf := by
    have hQb := (CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff Q).mpr hQ
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at hQb ⊢
    intro w
    have h1 := hQb (fun x ↦ w (finProdFinEquiv x))
    have heq : (∑ u : Fin (2 * n), ∑ v : Fin (2 * n), star (w u) * Qf u v * w v) =
        ∑ x : Fin 2 × Fin n, ∑ y : Fin 2 × Fin n,
          star (w (finProdFinEquiv x)) * CStarMatrix.blockNonUnitalStarAlgEquiv Q x y *
            w (finProdFinEquiv y) := by
      symm; rw [← Equiv.sum_comp finProdFinEquiv]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Equiv.sum_comp finProdFinEquiv]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [Qf, CStarMatrix.ofMatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply]
    exact heq.symm ▸ h1
  let α : Matrix (Fin 2 × Fin (2 * n)) (Fin n) ℂ :=
    Matrix.of fun u i ↦ if u.2 = finProdFinEquiv (u.1, i) then 1 else 0
  refine AddSubmonoid.subset_closure ⟨2, 2 * n, P, Qf, α, hP, hQf, ?_⟩
  ext i j
  rw [Submodule.opSysTensorCongr_apply, Fintype.sum_prod_type]
  simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (finProdFinEquiv (a, i))]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single (finProdFinEquiv (b, j))]
    · simp only [α, Qf, Matrix.of_apply, ↓reduceIte, star_one, one_mul, one_smul,
        CStarMatrix.ofMatrix_apply, Equiv.symm_apply_apply,
        CStarMatrix.blockNonUnitalStarAlgEquiv_apply]
    · intro v _ hv; simp [α, hv]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro u _ hu; simp [α, hu]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The $2 \times 2$ Toeplitz operator system $T_2 = \mathcal{O}_s \subseteq M_2(\mathbb{C})$ is
$C^*$-nuclear: $T_2 \otimes_{\min} B = T_2 \otimes_{\max} B$ for every unital $C^*$-algebra `B`. -/
theorem isCStarNuclear_toeplitzTwoOpSys.{v} :
    toeplitzTwoOpSys.IsCStarNuclear.{0, v} (Submodule.isOperatorSystem_opSysOfTuple _) := by
  intro B _ _ _ n
  refine Set.Subset.antisymm ?_ (Submodule.opSysTensorMaxCone_subset_minCone _ _ B n)
  intro M hM ε hε
  let e₀ : toeplitzTwoOpSys := ⟨1, Submodule.one_mem_opSysOfTuple _⟩
  let e₁ : toeplitzTwoOpSys := ⟨CStarMatrix.twoByTwo 0 1 0 0, by simp⟩
  let e₂ : toeplitzTwoOpSys := ⟨CStarMatrix.twoByTwo 0 0 1 0, by simp⟩
  let c₀ : toeplitzTwoOpSys →ₗ[ℂ] ℂ :=
    { toFun := fun s ↦ s.1 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let c₁ : toeplitzTwoOpSys →ₗ[ℂ] ℂ :=
    { toFun := fun s ↦ s.1 0 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let c₂ : toeplitzTwoOpSys →ₗ[ℂ] ℂ :=
    { toFun := fun s ↦ s.1 1 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hspan (s : toeplitzTwoOpSys) : s = c₀ s • e₀ + c₁ s • e₁ + c₂ s • e₂ := by
    apply Subtype.ext
    have hdiag := (mem_toeplitzTwoOpSys_iff s.1).mp s.2
    ext a b
    fin_cases a <;> fin_cases b
    · change s.1 0 0 = s.1 0 0 * 1 + s.1 0 1 * 0 + s.1 1 0 * 0; ring
    · change s.1 0 1 = s.1 0 0 * 0 + s.1 0 1 * 1 + s.1 1 0 * 0; ring
    · change s.1 1 0 = s.1 0 0 * 0 + s.1 0 1 * 0 + s.1 1 0 * 1; ring
    · change s.1 1 1 = s.1 0 0 * 1 + s.1 0 1 * 0 + s.1 1 0 * 0; rw [hdiag]; ring
  let π₀ : (toeplitzTwoOpSys ⊗[ℂ] B) →ₗ[ℂ] B :=
    (TensorProduct.lid ℂ B).toLinearMap.comp (TensorProduct.map c₀ LinearMap.id)
  let π₁ : (toeplitzTwoOpSys ⊗[ℂ] B) →ₗ[ℂ] B :=
    (TensorProduct.lid ℂ B).toLinearMap.comp (TensorProduct.map c₁ LinearMap.id)
  let π₂ : (toeplitzTwoOpSys ⊗[ℂ] B) →ₗ[ℂ] B :=
    (TensorProduct.lid ℂ B).toLinearMap.comp (TensorProduct.map c₂ LinearMap.id)
  have hdecomp_t (z : toeplitzTwoOpSys ⊗[ℂ] B) :
      z = e₀ ⊗ₜ[ℂ] π₀ z + e₁ ⊗ₜ[ℂ] π₁ z + e₂ ⊗ₜ[ℂ] π₂ z := by
    induction z using TensorProduct.inductionOn with
    | tmul s b =>
      conv_lhs => rw [hspan s]
      simp [π₀, π₁, π₂, TensorProduct.add_tmul, TensorProduct.smul_tmul]
    | add x y hx hy =>
      rw [map_add, map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add,
        TensorProduct.tmul_add]
      conv_lhs => rw [hx, hy]
      abel
  let B₀ : CStarMatrix (Fin n) (Fin n) B := M.map π₀
  let B₁ : CStarMatrix (Fin n) (Fin n) B := M.map π₁
  let B₂ : CStarMatrix (Fin n) (Fin n) B := M.map π₂
  have htwo_nn : 0 ≤ CStarMatrix.twoByTwo B₀ B₁ B₂ B₀ := by
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff]
    let e2n : (Fin 2 × Fin n) ≃ Fin (2 * n) := finProdFinEquiv
    let Q : CStarMatrix (Fin (2 * n)) (Fin (2 * n)) B :=
      CStarMatrix.ofMatrix (Matrix.of fun u v ↦
        CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.twoByTwo B₀ B₁ B₂ B₀)
          (e2n.symm u) (e2n.symm v))
    have hQ_nn : 0 ≤ Q := by
      refine Submodule.cstarMatrix_nonneg_of_forall_ucp_cstarMatrix Q fun q ψ hψ1 ↦ ?_
      have hsub_ucp : toeplitzTwoOpSys.IsUCPOn (Submodule.isOperatorSystem_opSysOfTuple _)
          toeplitzTwoOpSys.subtype := ⟨rfl, fun _ _ hX ↦ hX⟩
      have hkron := hM 2 q toeplitzTwoOpSys.subtype ψ hsub_ucp hψ1
      rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
        CStarMatrix.nonneg_iff_forall_sum_nonneg]
      intro w
      let sw : (Fin n × Fin 2 × Fin q) ≃ (Fin (2 * n) × Fin q) :=
        { toFun := fun t ↦ (e2n (t.2.1, t.1), t.2.2)
          invFun := fun t ↦ ((e2n.symm t.1).2, (e2n.symm t.1).1, t.2)
          left_inv := fun ⟨_, _, _⟩ ↦ by simp
          right_inv := fun ⟨_, _⟩ ↦ by simp }
      have hk := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hkron (fun t ↦ w (sw t))
      have heq : (∑ u : Fin (2 * n) × Fin q, ∑ v : Fin (2 * n) × Fin q,
            star (w u) * CStarMatrix.blockNonUnitalStarAlgEquiv (Q.map ψ) u v * w v) =
          ∑ u : Fin n × Fin 2 × Fin q, ∑ v : Fin n × Fin 2 × Fin q,
            star (w (sw u)) *
              Submodule.opSysTensorKronEval toeplitzTwoOpSys.subtype ψ.toLinearMap M u v *
              w (sw v) := by
        symm; rw [← Equiv.sum_comp sw]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Equiv.sum_comp sw]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hEntry : Submodule.opSysTensorKronEval toeplitzTwoOpSys.subtype ψ.toLinearMap M u v =
            CStarMatrix.blockNonUnitalStarAlgEquiv (Q.map ψ) (sw u) (sw v) := by
          rw [Submodule.opSysTensorKronEval_apply, hdecomp_t (M u.1 v.1)]
          simp only [map_add, Submodule.opSysTensorKronEntry_tmul,
            CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.map_apply, Q,
            CStarMatrix.ofMatrix_apply, Matrix.of_apply, sw, Equiv.coe_fn_mk,
            Equiv.symm_apply_apply, B₀, B₁, B₂]
          rcases u with ⟨i, a, r₁⟩; rcases v with ⟨j, b, r₂⟩
          fin_cases a <;> fin_cases b <;> simp [e₀, e₁, e₂] <;> rfl
        rw [hEntry]
      exact heq.symm ▸ hk
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at hQ_nn ⊢
    intro w
    have h1 := hQ_nn (fun u ↦ w (e2n.symm u))
    have heq : (∑ x : Fin 2 × Fin n, ∑ y : Fin 2 × Fin n,
          star (w x) *
            CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.twoByTwo B₀ B₁ B₂ B₀) x y * w y) =
        ∑ u : Fin (2 * n), ∑ v : Fin (2 * n),
          star (w (e2n.symm u)) * Q u v * w (e2n.symm v) := by
      rw [← Equiv.sum_comp e2n.symm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Equiv.sum_comp e2n.symm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [Q]
    exact heq.symm ▸ h1
  have hB₂ : B₂ = star B₁ := by
    have hsa := htwo_nn.isSelfAdjoint.star_eq
    have h10 := congrArg (fun Z : CStarMatrix (Fin 2) (Fin 2) _ ↦ Z 1 0) hsa
    simpa using h10.symm
  rw [hB₂] at htwo_nn
  obtain ⟨r, ζ, q, hq_nn, hq_sum, hq_b1⟩ := exists_circle_decomp_of_nonneg_twoByTwo htwo_nn hε
  have hq_b2 : ∑ l : Fin r, star (ζ l : ℂ) • q l = star B₁ := by
    have hs := congrArg star hq_b1
    simp only [star_sum, star_smul] at hs
    refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans hs
    rw [(hq_nn l).isSelfAdjoint.star_eq]
  let P : Fin r → toeplitzTwoOpSys := fun l ↦
    ⟨CStarMatrix.twoByTwo 1 (ζ l : ℂ) (star (ζ l : ℂ)) 1, by simp⟩
  have hP_nn (l : Fin r) : 0 ≤ (P l : CStarMatrix (Fin 2) (Fin 2) ℂ) := by
    rw [CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one, Circle.norm_coe]
  have hM_eq : M + (ε : ℂ) • Submodule.opSysTensorUnit toeplitzTwoOpSys
        (Submodule.isOperatorSystem_opSysOfTuple _) B n =
      ∑ l : Fin r, CStarMatrix.ofMatrix (Matrix.of fun i j : Fin n ↦ P l ⊗ₜ[ℂ] q l i j) := by
    refine CStarMatrix.ext fun i j ↦ ?_
    have hUnit := Submodule.opSysTensorUnit_apply toeplitzTwoOpSys
      (Submodule.isOperatorSystem_opSysOfTuple _) B n i j
    rw [CStarMatrix.add_apply, CStarMatrix.smul_apply, hUnit,
      CStarMatrix.sum_apply, hdecomp_t (M i j)]
    have hPl (l : Fin r) : P l = e₀ + (ζ l : ℂ) • e₁ + star (ζ l : ℂ) • e₂ := by
      apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;> simp [P, e₀, e₁, e₂]
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, hPl, TensorProduct.add_tmul,
      TensorProduct.smul_tmul, Finset.sum_add_distrib, ← TensorProduct.tmul_sum]
    have h00 : (∑ l : Fin r, q l i j) =
        π₀ (M i j) + (ε : ℂ) • (1 : CStarMatrix (Fin n) (Fin n) B) i j := by
      have h1 := congrArg (fun Z : CStarMatrix (Fin n) (Fin n) B ↦ Z i j) hq_sum
      have hsm : ((ε : ℝ) • (1 : CStarMatrix (Fin n) (Fin n) B)) i j =
          (ε : ℂ) • (1 : CStarMatrix (Fin n) (Fin n) B) i j := by
        change (ε : ℝ) • (1 : CStarMatrix (Fin n) (Fin n) B) i j = _
        exact (Complex.coe_smul ε _).symm
      simpa only [CStarMatrix.sum_apply, CStarMatrix.add_apply, hsm, CStarMatrix.smul_apply,
        B₀, CStarMatrix.map_apply] using h1
    have h01 : (∑ l : Fin r, (ζ l : ℂ) • q l i j) = π₁ (M i j) := by
      simpa [CStarMatrix.sum_apply, CStarMatrix.smul_apply, B₁] using
        congrArg (fun Z : CStarMatrix (Fin n) (Fin n) B ↦ Z i j) hq_b1
    have h10 : (∑ l : Fin r, star (ζ l : ℂ) • q l i j) = π₂ (M i j) := by
      have h2 := congrArg (fun Z : CStarMatrix (Fin n) (Fin n) B ↦ Z i j) hq_b2
      have hB2ij : (star B₁) i j = π₂ (M i j) := by rw [← hB₂]; rfl
      simpa [CStarMatrix.sum_apply, CStarMatrix.smul_apply, hB2ij] using h2
    rw [h00, h01, h10, TensorProduct.tmul_add]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, CStarMatrix.one_apply_eq, TensorProduct.tmul_smul, e₀]
      abel
    · simp only [hij, ↓reduceIte, CStarMatrix.one_apply_ne hij, smul_zero,
        TensorProduct.tmul_zero, add_zero]
  rw [hM_eq]
  exact sum_mem fun l _ ↦ opSysTensorCongr_singleton_mem (P l) (hP_nn l) (q l) (hq_nn l)

end ToeplitzTwo

/-! ### Section 2: Degree-1 Circle Operator System $C(S^1)_{(1)}$ is $C^*$-Nuclear -/

section CircleDegreeOne

/-- The canonical unitary coordinate function $z \mapsto z$ in $C(S^1, \mathbb{C})$. -/
def circleId : C(Circle, ℂ) := ⟨fun z ↦ (z : ℂ), continuous_subtype_val⟩

/-- Definitional unfolding of `CStarAlgebra.circleId`. -/
theorem circleId_def : circleId = ⟨fun z ↦ (z : ℂ), continuous_subtype_val⟩ := rfl

/-- Pointwise evaluation of `CStarAlgebra.circleId`. -/
@[simp, grind =] theorem circleId_apply (z : Circle) : circleId z = (z : ℂ) := rfl

/-- The degree-$1$ circle operator system $C(S^1)_{(1)} = \mathrm{span}\{1, z, \bar{z}\}$ inside
$C(S^1, \mathbb{C})$. -/
def circleDegreeOneOpSys : Submodule ℂ C(Circle, ℂ) :=
  Submodule.opSysOfTuple (fun _ : Fin 1 ↦ circleId)

/-- Definitional unfolding of `CStarAlgebra.circleDegreeOneOpSys`. -/
theorem circleDegreeOneOpSys_def :
    circleDegreeOneOpSys = Submodule.opSysOfTuple (fun _ : Fin 1 ↦ circleId) := rfl

/-- The degree-$1$ circle operator system $C(S^1)_{(1)} \subseteq C(S^1)$ is $C^*$-nuclear:
$C(S^1)_{(1)} \otimes_{\min} B = C(S^1)_{(1)} \otimes_{\max} B$ for every unital $C^*$-algebra
`B`. -/
theorem isCStarNuclear_circleDegreeOneOpSys.{v} :
    circleDegreeOneOpSys.IsCStarNuclear.{0, v} (Submodule.isOperatorSystem_opSysOfTuple _) := by
  intro B _ _ _ n
  refine Set.Subset.antisymm ?_ (Submodule.opSysTensorMaxCone_subset_minCone _ _ B n)
  intro M hM ε hε
  let zI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.2 (by simp)⟩
  let zmI : Circle := ⟨-Complex.I, mem_sphere_zero_iff_norm.2 (by simp)⟩
  let e₀ : circleDegreeOneOpSys := ⟨1, Submodule.one_mem_opSysOfTuple _⟩
  let e₁ : circleDegreeOneOpSys := ⟨circleId, Submodule.apply_mem_opSysOfTuple _ 0⟩
  let e₂ : circleDegreeOneOpSys := ⟨star circleId, Submodule.star_apply_mem_opSysOfTuple _ 0⟩
  -- 4-point discrete Fourier coordinate functionals on `span {1, z, z̄}`:
  let c₀ : circleDegreeOneOpSys →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ (1 / 4 : ℂ) * (f.1 1 + f.1 zI + f.1 (-1) + f.1 zmI)
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  let c₁ : circleDegreeOneOpSys →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ (1 / 4 : ℂ) * (f.1 1 - Complex.I * f.1 zI - f.1 (-1) + Complex.I * f.1 zmI)
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  let c₂ : circleDegreeOneOpSys →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ (1 / 4 : ℂ) * (f.1 1 + Complex.I * f.1 zI - f.1 (-1) - Complex.I * f.1 zmI)
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  have hspan (f : circleDegreeOneOpSys) : f = c₀ f • e₀ + c₁ f • e₁ + c₂ f • e₂ := by
    have hval : (f : C(Circle, ℂ)) =
        c₀ f • (1 : C(Circle, ℂ)) + c₁ f • circleId + c₂ f • star circleId := by
      have hf : f.1 ∈ Submodule.span ℂ ({1} ∪ Set.range (fun _ : Fin 1 ↦ circleId) ∪
          Set.range (fun _ : Fin 1 ↦ star circleId)) := f.2
      have hgen : ∀ g ∈ Submodule.span ℂ ({1} ∪ Set.range (fun _ : Fin 1 ↦ circleId) ∪
            Set.range (fun _ : Fin 1 ↦ star circleId)),
          g = ((1 / 4 : ℂ) * (g 1 + g zI + g (-1) + g zmI)) • (1 : C(Circle, ℂ)) +
            ((1 / 4 : ℂ) * (g 1 - Complex.I * g zI - g (-1) + Complex.I * g zmI)) • circleId +
            ((1 / 4 : ℂ) * (g 1 + Complex.I * g zI - g (-1) - Complex.I * g zmI)) •
              star circleId := by
        intro g hg
        refine Submodule.span_induction ?_ (by ext z; simp)
          (fun g₁ g₂ _ _ h₁ h₂ ↦ by
            ext z; have := congrArg (fun k : C(Circle, ℂ) ↦ k z) h₁
            have := congrArg (fun k : C(Circle, ℂ) ↦ k z) h₂
            simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul] at *
            linear_combination ‹g₁ z = _› + ‹g₂ z = _›)
          (fun a g₁ _ h₁ ↦ by
            ext z; have := congrArg (fun k : C(Circle, ℂ) ↦ k z) h₁
            simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul] at *
            linear_combination a * ‹g₁ z = _›) hg
        rintro _ ((rfl | ⟨_, rfl⟩) | ⟨_, rfl⟩)
        · ext z; simp; ring
        · ext z
          change (z : ℂ) =
            (1 / 4 : ℂ) * (1 + Complex.I + -1 + -Complex.I) * 1 +
            (1 / 4 : ℂ) * (1 - Complex.I * Complex.I - -1 + Complex.I * -Complex.I) * (z : ℂ) +
            (1 / 4 : ℂ) * (1 + Complex.I * Complex.I - -1 - Complex.I * -Complex.I) * star (z : ℂ)
          have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
          linear_combination ((1 / 2 : ℂ) * (z : ℂ) - (1 / 2 : ℂ) * star (z : ℂ)) * hI
        · ext z
          change star (z : ℂ) =
            (1 / 4 : ℂ) * (star (1 : ℂ) + star Complex.I + star (-1 : ℂ) + star (-Complex.I)) * 1 +
            (1 / 4 : ℂ) * (star (1 : ℂ) - Complex.I * star Complex.I - star (-1 : ℂ) +
              Complex.I * star (-Complex.I)) * (z : ℂ) +
            (1 / 4 : ℂ) * (star (1 : ℂ) + Complex.I * star Complex.I - star (-1 : ℂ) -
              Complex.I * star (-Complex.I)) * star (z : ℂ)
          simp only [RCLike.star_def, map_one, map_neg, Complex.conj_I]
          have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
          linear_combination ((1 / 2 : ℂ) * (starRingEnd ℂ) (z : ℂ) - (1 / 2 : ℂ) * (z : ℂ)) * hI
      exact hgen f.1 hf
    exact Subtype.ext hval
  let π₀ : (circleDegreeOneOpSys ⊗[ℂ] B) →ₗ[ℂ] B :=
    (TensorProduct.lid ℂ B).toLinearMap.comp (TensorProduct.map c₀ LinearMap.id)
  let π₁ : (circleDegreeOneOpSys ⊗[ℂ] B) →ₗ[ℂ] B :=
    (TensorProduct.lid ℂ B).toLinearMap.comp (TensorProduct.map c₁ LinearMap.id)
  let π₂ : (circleDegreeOneOpSys ⊗[ℂ] B) →ₗ[ℂ] B :=
    (TensorProduct.lid ℂ B).toLinearMap.comp (TensorProduct.map c₂ LinearMap.id)
  have hdecomp_t (z : circleDegreeOneOpSys ⊗[ℂ] B) :
      z = e₀ ⊗ₜ[ℂ] π₀ z + e₁ ⊗ₜ[ℂ] π₁ z + e₂ ⊗ₜ[ℂ] π₂ z := by
    induction z using TensorProduct.inductionOn with
    | tmul f b =>
      conv_lhs => rw [hspan f]
      simp [π₀, π₁, π₂, TensorProduct.add_tmul, TensorProduct.smul_tmul]
    | add x y hx hy =>
      rw [map_add, map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add,
        TensorProduct.tmul_add]
      conv_lhs => rw [hx, hy]
      abel
  let B₀ : CStarMatrix (Fin n) (Fin n) B := M.map π₀
  let B₁ : CStarMatrix (Fin n) (Fin n) B := M.map π₁
  let B₂ : CStarMatrix (Fin n) (Fin n) B := M.map π₂
  -- Evaluating `M ∈ OpSysTensorMinCone` at every point `ζ ∈ Circle`:
  have hcirc_nn (ζ : Circle) : 0 ≤ B₀ + (ζ : ℂ) • B₁ + star (ζ : ℂ) • B₂ := by
    refine Submodule.cstarMatrix_nonneg_of_forall_ucp_cstarMatrix _ fun q ψ hψ1 ↦ ?_
    let ev : circleDegreeOneOpSys →ₗ[ℂ] CStarMatrix (Fin 1) (Fin 1) ℂ :=
      { toFun := fun f ↦ CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ f.1 ζ)
        map_add' := fun _ _ ↦ by ext i j; simp
        map_smul' := fun _ _ ↦ by ext i j; simp }
    have hev_apply (s : circleDegreeOneOpSys) (a b : Fin 1) : ev s a b = s.1 ζ := rfl
    have hev_ucp :
        circleDegreeOneOpSys.IsUCPOn (Submodule.isOperatorSystem_opSysOfTuple _) ev := by
      refine ⟨by ext i j; fin_cases i; fin_cases j; simp [ev], fun k X hX ↦ ?_⟩
      rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro v
      have hXev :
          0 ≤ (X.map circleDegreeOneOpSys.subtype).map (ContinuousMap.evalStarAlgHom ℂ ℂ ζ) := by
        let φk : CStarMatrix (Fin k) (Fin k) C(Circle, ℂ) →⋆ₙₐ[ℂ]
            CStarMatrix (Fin k) (Fin k) ℂ :=
          { toFun := fun Y ↦ Y.map (ContinuousMap.evalStarAlgHom ℂ ℂ ζ)
            map_zero' := by ext i j; simp
            map_add' := fun _ _ ↦ by ext i j; simp
            map_smul' := fun _ _ ↦ by ext i j; simp
            map_mul' := fun _ _ ↦ by ext i j; simp [CStarMatrix.mul_apply, map_sum, map_mul]
            map_star' := fun _ ↦ by ext i j; simp [CStarMatrix.star_apply, map_star] }
        exact map_nonneg φk hX
      rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro w
      have hsum : (∑ i : Fin 1, ∑ j : Fin 1, star (w i) *
            (∑ p : Fin k, ∑ r : Fin k, star (v p) * (X.map ev) p r * v r) i j * w j) =
          ∑ p : Fin k, ∑ r : Fin k,
            star (v p 0 0 * w 0) * ((X.map circleDegreeOneOpSys.subtype).map
              (ContinuousMap.evalStarAlgHom ℂ ℂ ζ) p r) * (v r 0 0 * w 0) := by
        simp only [Fin.sum_univ_one, CStarMatrix.sum_apply, CStarMatrix.mul_apply,
          CStarMatrix.star_apply, CStarMatrix.map_apply, hev_apply,
          ContinuousMap.evalStarAlgHom_apply, Finset.mul_sum, Finset.sum_mul, star_mul]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        change star (w 0) * (star (v p 0 0) * (X p r).1 ζ * v r 0 0) * w 0 =
          star (w 0) * star (v p 0 0) * (X p r).1 ζ * (v r 0 0 * w 0)
        ring
      rw [hsum]
      exact CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hXev (fun p ↦ v p 0 0 * w 0)
    have hkron := hM 1 q ev ψ hev_ucp hψ1
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
      CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro w
    let sw : (Fin n × Fin 1 × Fin q) ≃ (Fin n × Fin q) :=
      { toFun := fun t ↦ (t.1, t.2.2)
        invFun := fun t ↦ (t.1, 0, t.2)
        left_inv := fun ⟨_, a, _⟩ ↦ by fin_cases a; rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hk := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hkron (fun t ↦ w (sw t))
    have heq : (∑ u : Fin n × Fin q, ∑ v : Fin n × Fin q,
          star (w u) * CStarMatrix.blockNonUnitalStarAlgEquiv
            ((B₀ + (ζ : ℂ) • B₁ + star (ζ : ℂ) • B₂).map ψ) u v * w v) =
        ∑ u : Fin n × Fin 1 × Fin q, ∑ v : Fin n × Fin 1 × Fin q,
          star (w (sw u)) * Submodule.opSysTensorKronEval ev ψ.toLinearMap M u v * w (sw v) := by
      symm; rw [← Equiv.sum_comp sw]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Equiv.sum_comp sw]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hEntry : Submodule.opSysTensorKronEval ev ψ.toLinearMap M u v =
          CStarMatrix.blockNonUnitalStarAlgEquiv
            ((B₀ + (ζ : ℂ) • B₁ + star (ζ : ℂ) • B₂).map ψ) (sw u) (sw v) := by
        rw [Submodule.opSysTensorKronEval_apply, hdecomp_t (M u.1 v.1)]
        simp only [map_add, map_smul, Submodule.opSysTensorKronEntry_tmul,
          CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.map_apply,
          CStarMatrix.add_apply, CStarMatrix.smul_apply, hev_apply, sw, Equiv.coe_fn_mk, B₀, B₁, B₂]
        simp only [e₀, e₁, e₂, ContinuousMap.one_apply, circleId_apply, ContinuousMap.star_apply,
          one_mul]
        rfl
      rw [hEntry]
    exact heq.symm ▸ hk
  have hB₀_nn : 0 ≤ B₀ := by
    have h1 := hcirc_nn 1
    have h2 := hcirc_nn (-1)
    have hsum : 0 ≤ (2 : ℝ) • B₀ := by
      have heq : (B₀ + (1 : ℂ) • B₁ + star (1 : ℂ) • B₂) +
          (B₀ + (-1 : ℂ) • B₁ + star (-1 : ℂ) • B₂) = (2 : ℝ) • B₀ := by
        simp [two_smul]; abel
      exact heq ▸ add_nonneg (by simpa using h1) (by simpa using h2)
    simpa [smul_smul] using smul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) hsum
  have hB₂ : B₂ = star B₁ := by
    have hsa1 := (hcirc_nn 1).isSelfAdjoint.star_eq
    have hsaI := (hcirc_nn zI).isSelfAdjoint.star_eq
    simp only [Circle.coe_one, one_smul, star_one, star_add, hB₀_nn.isSelfAdjoint.star_eq] at hsa1
    simp only [zI, RCLike.star_def, Complex.conj_I, star_add, star_smul,
      hB₀_nn.isSelfAdjoint.star_eq, map_neg, neg_neg] at hsaI
    have heq1 : star B₁ + star B₂ = B₁ + B₂ := by
      have := congrArg (fun Z ↦ Z - B₀) hsa1
      simpa [add_assoc] using this
    have heq2 :
        (-Complex.I) • star B₁ + Complex.I • star B₂ = Complex.I • B₁ + (-Complex.I) • B₂ := by
      have := congrArg (fun Z ↦ Z - B₀) hsaI
      simpa [add_assoc] using this
    have heq2' : star B₁ - star B₂ = -(B₁ - B₂) := by
      have h := congrArg (fun Z ↦ Complex.I • Z) heq2
      simp only [smul_add, smul_neg, smul_smul, Complex.I_mul_I, one_smul, neg_smul, neg_neg] at h
      calc star B₁ - star B₂ = star B₁ + -star B₂ := sub_eq_add_neg _ _
        _ = -B₁ + B₂ := h
        _ = -(B₁ - B₂) := by abel
    have h2 : (2 : ℂ) • star B₁ = (2 : ℂ) • B₂ := by
      rw [two_smul, two_smul]
      calc star B₁ + star B₁ = (star B₁ + star B₂) + (star B₁ - star B₂) := by abel
        _ = (B₁ + B₂) + -(B₁ - B₂) := by rw [heq1, heq2']
        _ = B₂ + B₂ := by abel
    have hs := congrArg (fun Z ↦ (1 / 2 : ℂ) • Z) h2
    simp only [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at hs
    exact hs.symm
  -- Shift `B₀` by `ε / 2`, conjugate to get `X = 2 E B₁ E` with `HasNumericalRadiusLeOne X`:
  obtain ⟨D, E, hD_sa, hE_sa, hDD, hDE, hED⟩ := cfc_shift_sqrt_and_inv hB₀_nn (half_pos hε)
  let B₀' : CStarMatrix (Fin n) (Fin n) B := B₀ + (ε / 2 : ℝ) • 1
  have hDD' : D * D = B₀' := hDD
  have hB₀'_nn : 0 ≤ B₀' := add_nonneg hB₀_nn (smul_nonneg (half_pos hε).le zero_le_one)
  let X : CStarMatrix (Fin n) (Fin n) B := (2 : ℂ) • (E * B₁ * E)
  have hX_num : HasNumericalRadiusLeOne X := by
    rw [hasNumericalRadiusLeOne_iff_forall_circle]
    intro ζ
    let z : ℂ := ζ
    have hnn := hcirc_nn (-ζ)
    rw [hB₂] at hnn
    have hshift : 0 ≤ B₀' + (-z) • B₁ + star (-z) • star B₁ := by
      have heq : B₀' + (-z) • B₁ + star (-z) • star B₁ =
          (B₀ + ((-ζ : Circle) : ℂ) • B₁ + star ((-ζ : Circle) : ℂ) • star B₁) +
            (ε / 2 : ℝ) • 1 := by
        change B₀' + (-z) • B₁ + star (-z) • star B₁ =
          (B₀ + (-z) • B₁ + star (-z) • star B₁) + (ε / 2 : ℝ) • 1
        dsimp [B₀']; abel
      rw [heq]
      exact add_nonneg hnn (smul_nonneg (half_pos hε).le zero_le_one)
    have hconj := conjugate_nonneg_cstar hshift E
    have heq : star E * (B₀' + (-z) • B₁ + star (-z) • star B₁) * E =
        1 - (1 / 2 : ℂ) • (z • X + star z • star X) := by
      have hEB₀'E : E * B₀' * E = 1 := by
        rw [← hDD', ← mul_assoc, hED, one_mul, hDE]
      rw [hE_sa.star_eq, mul_add, mul_add, add_mul, add_mul, hEB₀'E, star_neg,
        neg_smul, neg_smul, mul_neg, neg_mul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, smul_mul_assoc]
      have hX_star : star X = (2 : ℂ) • (E * star B₁ * E) := by
        simp only [X, star_smul, star_mul, hE_sa.star_eq, mul_assoc]
        norm_num
      rw [hX_star, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      have hc1 : (1 / 2 : ℂ) * z * 2 = z := by ring
      have hc2 : (1 / 2 : ℂ) * star z * 2 = star z := by ring
      rw [hc1, hc2]; abel
    rw [heq, sub_nonneg] at hconj
    exact hconj
  -- Apply arbitrary-$C^*$-algebra `ε`-Ando theorem in `CStarMatrix (Fin n) (Fin n) B`:
  let η : ℝ := (ε / 2) / (‖B₀'‖ + 1)
  have hη : 0 < η := div_pos (half_pos hε) (by positivity)
  obtain ⟨H, hH_sa, hAndo⟩ :=
    hasNumericalRadiusLeOne_iff_forall_pos_exists_twoByTwo_nonneg.mp hX_num η hη
  let Qblock : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin n) (Fin n) B) :=
    CStarMatrix.twoByTwo
      ((1 / 2 : ℝ) • ((1 + η) • B₀' + D * H * D)) B₁ (star B₁)
      ((1 / 2 : ℝ) • ((1 + η) • B₀' - D * H * D))
  have hQblock_nn : 0 ≤ Qblock := by
    have hconj := conjugate_nonneg_cstar hAndo (CStarMatrix.twoByTwo D 0 0 D)
    have hhalf := smul_nonneg (show (0 : ℝ) ≤ 1 / 2 by positivity) hconj
    have heq : (1 / 2 : ℝ) • (star (CStarMatrix.twoByTwo D 0 0 D) *
        CStarMatrix.twoByTwo ((1 + η) • 1 + H) X (star X) ((1 + η) • 1 - H) *
        CStarMatrix.twoByTwo D 0 0 D) = Qblock := by
      have hDXD : D * X * D = (2 : ℂ) • B₁ := by
        calc D * X * D = (2 : ℂ) • ((D * E) * B₁ * (E * D)) := by
              simp only [X, mul_smul_comm, smul_mul_assoc, mul_assoc]
          _ = (2 : ℂ) • B₁ := by rw [hDE, hED, one_mul, mul_one]
      have hDXsD : D * star X * D = (2 : ℂ) • star B₁ := by
        have h := congrArg star hDXD
        simp only [star_mul, star_smul, hD_sa.star_eq, mul_assoc] at h
        simpa [← mul_assoc] using h
      have hhalf2 (Z : CStarMatrix (Fin n) (Fin n) B) : (1 / 2 : ℝ) • ((2 : ℂ) • Z) = Z := by
        change ((1 / 2 : ℝ) : ℂ) • ((2 : ℂ) • Z) = Z
        rw [smul_smul]; norm_num
      simp only [CStarMatrix.star_twoByTwo, hD_sa.star_eq, star_zero, CStarMatrix.twoByTwo_mul,
        mul_zero, zero_mul, add_zero, zero_add, CStarMatrix.smul_twoByTwo, mul_add, add_mul,
        mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, smul_zero, sub_zero,
        hDD', hDXD, hDXsD, hhalf2]
      rfl
    exact heq ▸ hhalf
  let R : CStarMatrix (Fin n) (Fin n) B := (ε / 2 : ℝ) • 1 - η • B₀'
  have hR_nn : 0 ≤ R := by
    rw [sub_nonneg]
    have hle : B₀' ≤ ‖B₀'‖ • (1 : CStarMatrix (Fin n) (Fin n) B) :=
      (hB₀'_nn.isSelfAdjoint.le_algebraMap_norm_self).trans_eq
        (by rw [Algebra.algebraMap_eq_smul_one]; rfl)
    calc η • B₀' ≤ η • (‖B₀'‖ • (1 : CStarMatrix (Fin n) (Fin n) B)) :=
          smul_le_smul_of_nonneg_left hle hη.le
      _ = (η * ‖B₀'‖) • 1 := smul_smul _ _ _
      _ ≤ (ε / 2 : ℝ) • 1 := by
          refine smul_le_smul_of_nonneg_right ?_ zero_le_one
          have h1 : η * ‖B₀'‖ ≤ η * (‖B₀'‖ + 1) := by nlinarith [hη]
          have h2 : η * (‖B₀'‖ + 1) = ε / 2 := by
            dsimp [η]; field_simp [show ‖B₀'‖ + 1 ≠ 0 by positivity]
          linarith
  let P : CStarMatrix (Fin 2) (Fin 2) circleDegreeOneOpSys := CStarMatrix.twoByTwo e₀ e₁ e₂ e₀
  have hP_nn : 0 ≤ P.map circleDegreeOneOpSys.subtype := by
    have hmap : P.map circleDegreeOneOpSys.subtype =
        CStarMatrix.twoByTwo (1 : C(Circle, ℂ)) circleId (star circleId) 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [P, e₀, e₁, e₂]
    rw [hmap, CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one, ContinuousMap.norm_le _ zero_le_one]
    intro z; simp
  have hM_eq : M + (ε : ℂ) • Submodule.opSysTensorUnit circleDegreeOneOpSys
        (Submodule.isOperatorSystem_opSysOfTuple _) B n =
      CStarMatrix.ofMatrix (Matrix.of fun i j : Fin n ↦
        ∑ a : Fin 2, ∑ b : Fin 2, P a b ⊗ₜ[ℂ] Qblock a b i j) +
      CStarMatrix.ofMatrix (Matrix.of fun i j : Fin n ↦ e₀ ⊗ₜ[ℂ] R i j) := by
    refine CStarMatrix.ext fun i j ↦ ?_
    have hUnit := Submodule.opSysTensorUnit_apply circleDegreeOneOpSys
      (Submodule.isOperatorSystem_opSysOfTuple _) B n i j
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [CStarMatrix.add_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply, hUnit,
      CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
      Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, P, Qblock, CStarMatrix.twoByTwo_apply, ↓reduceIte, h10]
    have hdiag_sum : ((1 / 2 : ℝ) • ((1 + η) • B₀' + D * H * D)) i j +
        ((1 / 2 : ℝ) • ((1 + η) • B₀' - D * H * D)) i j + R i j =
        B₀ i j + (ε : ℂ) • (1 : CStarMatrix (Fin n) (Fin n) B) i j := by
      have hmat : (1 / 2 : ℝ) • ((1 + η) • B₀' + D * H * D) +
          (1 / 2 : ℝ) • ((1 + η) • B₀' - D * H * D) + R =
          B₀ + (ε : ℂ) • (1 : CStarMatrix (Fin n) (Fin n) B) := by
        have hcoe : (ε : ℂ) • (1 : CStarMatrix (Fin n) (Fin n) B) =
            (ε : ℝ) • (1 : CStarMatrix (Fin n) (Fin n) B) := by
          ext a b; exact Complex.coe_smul ε _
        rw [hcoe, ← smul_add,
          show ((1 + η) • B₀' + D * H * D) + ((1 + η) • B₀' - D * H * D) =
            (2 : ℝ) • ((1 + η) • B₀') by rw [two_smul]; abel, smul_smul]
        norm_num
        dsimp [R, B₀']
        rw [add_smul, one_smul]
        have hhalf : (ε / 2 : ℝ) • (1 : CStarMatrix (Fin n) (Fin n) B) +
            (ε / 2 : ℝ) • 1 = (ε : ℝ) • 1 := by rw [← add_smul, add_halves]
        rw [← hhalf]; abel
      exact congrArg (fun Z : CStarMatrix (Fin n) (Fin n) B ↦ Z i j) hmat
    have hB2ij : (star B₁) i j = π₂ (M i j) := by rw [← hB₂]; rfl
    rw [hdecomp_t (M i j), hB2ij]
    have hcomb : e₀ ⊗ₜ[ℂ] ((1 / 2 : ℝ) • ((1 + η) • B₀' + D * H * D)) i j +
        e₁ ⊗ₜ[ℂ] B₁ i j + (e₂ ⊗ₜ[ℂ] π₂ (M i j) +
        e₀ ⊗ₜ[ℂ] ((1 / 2 : ℝ) • ((1 + η) • B₀' - D * H * D)) i j) + e₀ ⊗ₜ[ℂ] R i j =
        e₀ ⊗ₜ[ℂ] (((1 / 2 : ℝ) • ((1 + η) • B₀' + D * H * D)) i j +
          ((1 / 2 : ℝ) • ((1 + η) • B₀' - D * H * D)) i j + R i j) +
        e₁ ⊗ₜ[ℂ] B₁ i j + e₂ ⊗ₜ[ℂ] π₂ (M i j) := by
      rw [TensorProduct.tmul_add, TensorProduct.tmul_add]; abel
    rw [hcomb, hdiag_sum, TensorProduct.tmul_add]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, CStarMatrix.one_apply_eq, TensorProduct.tmul_smul, e₀, B₀, B₁,
        CStarMatrix.map_apply]
      abel
    · simp only [hij, ↓reduceIte, CStarMatrix.one_apply_ne hij, smul_zero,
        TensorProduct.tmul_zero, add_zero, B₀, B₁, CStarMatrix.map_apply]
  rw [hM_eq]
  exact add_mem (opSysTensorCongr_twoByTwo_mem P hP_nn Qblock hQblock_nn)
    (opSysTensorCongr_singleton_mem e₀ zero_le_one R hR_nn)

end CircleDegreeOne

end CStarAlgebra

end
