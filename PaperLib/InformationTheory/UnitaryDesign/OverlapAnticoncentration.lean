module

public import PaperLib.InformationTheory.UnitaryDesign.SecondMoment

import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Overlap Moments and Paley–Zygmund Anticoncentration for Unitary 2-Designs

Trace-Hölder spectral-norm bounds against positive semidefinite matrices, first- and second-moment
identities and `ε`-perturbation bounds for Hermitian projector overlaps and computational-basis
transition probabilities, Paley–Zygmund anticoncentration for exact and `ε`-approximate unitary
`2`-designs, and two-level sharpness witnesses under standard Lean axioms (Dankert, Cleve, Emerson
& Livine 2009; Brandão, Harrow & Horodecki 2016; Dalzell, Hunter-Jones & Brandão 2022).

## Main declarations
* `Matrix.PosSemidef.norm_trace_mul_le`: trace-Hölder inequality
  `‖(Q * Δ).trace‖ ≤ (Q.trace).re * ‖Δ‖` for positive semidefinite `Q`.
* `Matrix.integral_re_trace_proj_conj_vecMulVec_of_oneDesign`,
  `Matrix.integral_sq_re_trace_proj_conj_vecMulVec_of_twoDesign`,
  `Matrix.abs_integral_re_trace_proj_conj_vecMulVec_sub_le`,
  `Matrix.abs_integral_sq_re_trace_proj_conj_vecMulVec_sub_le`: first- and second-moment projector
  overlap formulas and `ε`-approximate design perturbation bounds.
* `Matrix.integral_norm_mulVec_sq_of_oneDesign`,
  `Matrix.integral_norm_mulVec_pow_four_of_twoDesign`,
  `Matrix.abs_integral_norm_mulVec_sq_sub_le`,
  `Matrix.abs_integral_norm_mulVec_pow_four_sub_le`: computational-basis transition probability
  moments and `ε`-approximate `2`-design perturbation bounds.
* `Matrix.measureReal_le_norm_mulVec_sq_of_twoDesign`,
  `Matrix.measureReal_le_norm_mulVec_sq_haar`,
  `Matrix.measureReal_half_inv_card_le_norm_mulVec_sq_of_approxTwoDesign`,
  `Matrix.haarProb_quarter_le_norm_mulVec_sq_fin_two`,
  `Matrix.not_isApproxUnitaryDesign_two_dirac_one_fin_two`,
  `Matrix.not_isUnitaryDesign_two_singleton_one_fin_two`: Paley–Zygmund anticoncentration lower
  bounds and two-level positive and negative witnesses.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

/-! ### 1. Trace-Hölder inequality and projector overlap moments -/

/-- **Trace-Hölder inequality against positive semidefinite matrices:** for any positive
semidefinite `Q : Matrix m m ℂ` and arbitrary `Δ : Matrix m m ℂ`,
`‖(Q * Δ).trace‖ ≤ (Q.trace).re * ‖Δ‖`. -/
theorem PosSemidef.norm_trace_mul_le {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℂ} (hQ : Q.PosSemidef) (Δ : Matrix m m ℂ) :
    ‖(Q * Δ).trace‖ ≤ (Q.trace).re * ‖Δ‖ := by
  let U : Matrix m m ℂ := (hQ.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
  let lam : m → ℝ := hQ.isHermitian.eigenvalues
  have hU_mem : U ∈ Matrix.unitaryGroup m ℂ := hQ.isHermitian.eigenvectorUnitary.2
  have hUnorm : ‖U‖ ≤ 1 := by
    have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
      rw [← l2_opNorm_conjTranspose_mul_self, ← star_eq_conjTranspose,
        Unitary.star_mul_self_of_mem hU_mem]
      exact l2_opNorm_one_le
    nlinarith [norm_nonneg U]
  have hspec : Q = U * diagonal (Complex.ofReal ∘ lam) * Uᴴ := hQ.isHermitian.spectral_theorem
  have htrQ : (Q.trace).re = ∑ i : m, lam i := by
    rw [hQ.isHermitian.trace_eq_sum_eigenvalues]; simp [lam]
  have htr : (Q * Δ).trace = ∑ i : m, (lam i : ℂ) * (Uᴴ * Δ * U) i i := by
    calc
      (Q * Δ).trace = (U * (diagonal (Complex.ofReal ∘ lam) * Uᴴ * Δ)).trace := by
        rw [hspec]; simp only [Matrix.mul_assoc]
      _ = (diagonal (Complex.ofReal ∘ lam) * (Uᴴ * Δ * U)).trace := by
        rw [trace_mul_comm U]; simp only [Matrix.mul_assoc]
      _ = ∑ i : m, (lam i : ℂ) * (Uᴴ * Δ * U) i i := by simp [trace, diagonal_mul]
  rw [htr, htrQ, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hlam_nn : 0 ≤ lam i := hQ.eigenvalues_nonneg i
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_nn]
  refine mul_le_mul_of_nonneg_left ?_ hlam_nn
  calc
    ‖(Uᴴ * Δ * U) i i‖ ≤ ‖Uᴴ * Δ * U‖ := norm_apply_le_l2_opNorm _ i i
    _ ≤ ‖Uᴴ‖ * ‖Δ‖ * ‖U‖ :=
      (l2_opNorm_mul _ U).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul Uᴴ Δ) (norm_nonneg U))
    _ ≤ 1 * ‖Δ‖ * 1 := by
      rw [l2_opNorm_conjTranspose]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hUnorm (norm_nonneg Δ)) hUnorm
        (norm_nonneg U) (by positivity)
    _ = ‖Δ‖ := by ring

private lemma vecMulVec_star_mul_self' {m : Type*} [Fintype m] (v : m → ℂ) :
    vecMulVec v (star v) * vecMulVec v (star v) = (star v ⬝ᵥ v) • vecMulVec v (star v) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, dotProduct,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma star_dotProduct_self_of_sum_norm_sq {d : Type*} [Fintype d] {φ : d → ℂ}
    (hφ : ∑ i : d, ‖φ i‖ ^ 2 = 1) : star φ ⬝ᵥ φ = 1 := by
  have hterm (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
  calc
    star φ ⬝ᵥ φ = ∑ i : d, ((‖φ i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, hterm]
    _ = ((∑ i : d, ‖φ i‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    _ = 1 := by rw [hφ, Complex.ofReal_one]

private lemma nonempty_of_sum_norm_sq {d : Type*} [Fintype d] {φ : d → ℂ}
    (hφ : ∑ i : d, ‖φ i‖ ^ 2 = 1) : Nonempty d := by
  by_contra h; rw [not_nonempty_iff] at h; simp at hφ

private lemma posSemidef_of_isHermitian_idem {m : Type*} [Fintype m] {Q : Matrix m m ℂ}
    (hQ : Q.IsHermitian) (hidem : Q * Q = Q) : Q.PosSemidef := by
  have h : Q = Qᴴ * Q := by
    calc
      Q = Q * Q := hidem.symm
      _ = Qᴴ * Q := by nth_rw 1 [← hQ.eq]
  rw [h]
  exact posSemidef_conjTranspose_mul_self Q

private lemma l2_opNorm_le_one_of_isHermitian_idem {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℂ} (hQ : Q.IsHermitian) (hidem : Q * Q = Q) : ‖Q‖ ≤ 1 := by
  have hsq : ‖Q‖ * ‖Q‖ = ‖Q‖ := by rw [← l2_opNorm_conjTranspose_mul_self, hQ.eq, hidem]
  nlinarith [norm_nonneg Q, sq_nonneg (‖Q‖ - 1)]

private lemma conj_vecMulVec_star {d : Type*} [Fintype d] (A : Matrix d d ℂ) (φ : d → ℂ) :
    A * vecMulVec φ (star φ) * Aᴴ = vecMulVec (A *ᵥ φ) (star (A *ᵥ φ)) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply, Pi.star_apply, mulVec,
    dotProduct, star_sum, star_mul']
  calc
    ∑ l : d, (∑ k : d, A i k * (φ k * star (φ l))) * star (A j l)
      = ∑ l : d, ∑ k : d, A i k * φ k * (star (A j l) * star (φ l)) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : d, ∑ l : d, A i k * φ k * (star (A j l) * star (φ l)) := Finset.sum_comm
    _ = (∑ k : d, A i k * φ k) * ∑ l : d, star (A j l) * star (φ l) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm

private def reTraceMulCLM {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) : Matrix m m ℂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ ((A * X).trace).re
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, trace_add, Complex.add_re]
      map_smul' := fun r X ↦ by
        rw [Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
          RingHom.id_apply, smul_eq_mul] }
    (Fintype.card m * ‖A‖) fun X ↦ by
      change |((A * X).trace).re| ≤ (Fintype.card m * ‖A‖) * ‖X‖
      calc
        |((A * X).trace).re| ≤ ‖(A * X).trace‖ := Complex.abs_re_le_norm _
        _ ≤ Fintype.card m * ‖A * X‖ := norm_trace_le_card_mul_l2_opNorm (A * X)
        _ ≤ Fintype.card m * (‖A‖ * ‖X‖) :=
          mul_le_mul_of_nonneg_left (l2_opNorm_mul A X) (Nat.cast_nonneg _)
        _ = (Fintype.card m * ‖A‖) * ‖X‖ := by ring

private lemma re_trace_mul_integral {α m : Type*} [MeasurableSpace α] [Fintype m] [DecidableEq m]
    {μ : Measure α} {f : α → Matrix m m ℂ} (hf : Integrable f μ) (A : Matrix m m ℂ) :
    ((A * ∫ x, f x ∂μ).trace).re = ∫ x, ((A * f x).trace).re ∂μ :=
  ((reTraceMulCLM A).integral_comp_comm hf).symm

private lemma single_isHermitian {d : Type*} [DecidableEq d] (x : d) :
    (Matrix.single x x (1 : ℂ)).IsHermitian := by
  ext i j; simp [single_apply, and_comm]

section OverlapMoments

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma trace_proj_conj_vecMulVec_im_zero_and_nonneg {P : Matrix d d ℂ}
    (hP : P.IsHermitian) (hPP : P * P = P) (φ : d → ℂ) (U : Matrix.unitaryGroup d ℂ) :
    0 ≤ ((P * (U : Matrix d d ℂ) * vecMulVec φ (star φ) * (U : Matrix d d ℂ)ᴴ).trace).re ∧
      ((P * (U : Matrix d d ℂ) * vecMulVec φ (star φ) * (U : Matrix d d ℂ)ᴴ).trace).im = 0 := by
  let ψ : d → ℂ := (U : Matrix d d ℂ) *ᵥ φ
  have hquad : (P * (U : Matrix d d ℂ) * vecMulVec φ (star φ) * (U : Matrix d d ℂ)ᴴ).trace =
      star ψ ⬝ᵥ (P *ᵥ ψ) := by
    rw [Matrix.mul_assoc P, Matrix.mul_assoc P, conj_vecMulVec_star (U : Matrix d d ℂ) φ]
    change (P * vecMulVec ψ (star ψ)).trace = star ψ ⬝ᵥ (P *ᵥ ψ)
    simp only [trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, dotProduct,
      mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]
  obtain ⟨hre, him⟩ :=
    Complex.nonneg_iff.mp ((posSemidef_of_isHermitian_idem hP hPP).dotProduct_mulVec_nonneg ψ)
  exact ⟨hre, him.symm⟩

private lemma integral_re_trace_proj_eq (μ : Measure (Matrix.unitaryGroup d ℂ))
    [IsFiniteMeasure μ] (P : Matrix d d ℂ) (φ : d → ℂ) :
    (∫ U : Matrix.unitaryGroup d ℂ,
      ((P * (U : Matrix d d ℂ) * vecMulVec φ (star φ) * (U : Matrix d d ℂ)ᴴ).trace).re ∂μ) =
      ((P * measureTwirl μ (vecMulVec φ (star φ))).trace).re := by
  rw [measureTwirl_def,
    re_trace_mul_integral (integrable_unitaryGroup_conj_measure μ (vecMulVec φ (star φ))) P]
  congr 1; funext U
  simp only [Matrix.mul_assoc]

private lemma integral_sq_re_trace_proj_eq (μ : Measure (Matrix.unitaryGroup d ℂ))
    [IsFiniteMeasure μ] {P : Matrix d d ℂ} (hP : P.IsHermitian) (hPP : P * P = P) (φ : d → ℂ) :
    (∫ U : Matrix.unitaryGroup d ℂ,
      (((P * (U : Matrix d d ℂ) * vecMulVec φ (star φ) *
        (U : Matrix d d ℂ)ᴴ).trace).re) ^ 2 ∂μ) =
      ((piKronecker (fun _ : Fin 2 ↦ P) *
        measureTensorTwirl μ 2
          (piKronecker (fun _ : Fin 2 ↦ vecMulVec φ (star φ)))).trace).re := by
  let ρ := vecMulVec φ (star φ)
  let Q := piKronecker (fun _ : Fin 2 ↦ P)
  let R := piKronecker (fun _ : Fin 2 ↦ ρ)
  rw [measureTensorTwirl_def,
    re_trace_mul_integral (integrable_unitaryGroup_piKronecker_conj_measure μ 2 R) Q]
  congr 1; funext U
  have him := (trace_proj_conj_vecMulVec_im_zero_and_nonneg hP hPP φ U).2
  set z : ℂ := (P * (U : Matrix d d ℂ) * ρ * (U : Matrix d d ℂ)ᴴ).trace
  have hz : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
  have hprod : (Q * (piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)) * R *
      (piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)))ᴴ)).trace = z ^ 2 := by
    simp only [Q, R, piKronecker_conjTranspose, piKronecker_mul, trace_piKronecker,
      Fin.prod_univ_two, z, Matrix.mul_assoc, sq]
  change z.re ^ 2 = ((Q * _).trace).re
  rw [hprod]
  have hz2 : (z ^ 2).re = z.re ^ 2 := by
    conv_lhs => rw [hz, ← Complex.ofReal_pow]
    exact Complex.ofReal_re (z.re ^ 2)
  exact hz2.symm

/-- **First-moment projector overlap under an exact unitary `1`-design:** for any normalized vector
`φ : d → ℂ` and matrix `P : Matrix d d ℂ`, the mean real-part overlap equals
`(P.trace).re / |d|`. -/
theorem integral_re_trace_proj_conj_vecMulVec_of_oneDesign
    {μ : Measure (Matrix.unitaryGroup d ℂ)} (hμ : IsMeasureUnitaryDesign 1 μ)
    {φ : d → ℂ} (hφ : ∑ i : d, ‖φ i‖ ^ 2 = 1) (P : Matrix d d ℂ) :
    (∫ U : Matrix.unitaryGroup d ℂ,
      ((P * (U : Matrix d d ℂ) * vecMulVec φ (star φ) * (U : Matrix d d ℂ)ᴴ).trace).re ∂μ) =
      (P.trace).re / Fintype.card d := by
  have := ((isMeasureUnitaryDesign_def 1 μ).mp hμ).1
  have := nonempty_of_sum_norm_sq hφ
  have htrρ : (vecMulVec φ (star φ)).trace = 1 := by
    calc
      (vecMulVec φ (star φ)).trace = star φ ⬝ᵥ φ := by
        simp [trace, dotProduct, vecMulVec_apply, mul_comm]
      _ = 1 := star_dotProduct_self_of_sum_norm_sq hφ
  rw [integral_re_trace_proj_eq, hμ.measureTwirl_eq, haarTwirl_eq_trace_smul_one, htrρ,
    Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul, one_div,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, div_eq_inv_mul]

/-- **First-moment projector overlap under normalized Haar measure.** -/
theorem integral_re_trace_proj_conj_vecMulVec_haar {φ : d → ℂ} (hφ : ∑ i : d, ‖φ i‖ ^ 2 = 1)
    (P : Matrix d d ℂ) :
    (∫ U : Matrix.unitaryGroup d ℂ,
      ((P * (U : Matrix d d ℂ) * vecMulVec φ (star φ) * (U : Matrix d d ℂ)ᴴ).trace).re
        ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
      (P.trace).re / Fintype.card d :=
  integral_re_trace_proj_conj_vecMulVec_of_oneDesign (isMeasureUnitaryDesign_haarProb 1) hφ P

/-- **Second-moment projector overlap under an exact unitary `2`-design:** for any normalized
vector `φ : d → ℂ` and Hermitian idempotent projector `P`, the second moment equals
`((P.trace).re ^ 2 + (P.trace).re) / (|d|(|d| + 1))`. -/
theorem integral_sq_re_trace_proj_conj_vecMulVec_of_twoDesign
    {μ : Measure (Matrix.unitaryGroup d ℂ)} (hμ : IsMeasureUnitaryDesign 2 μ)
    {φ : d → ℂ} (hφ : ∑ i : d, ‖φ i‖ ^ 2 = 1) {P : Matrix d d ℂ}
    (hP : P.IsHermitian) (hPP : P * P = P) :
    (∫ U : Matrix.unitaryGroup d ℂ,
      (((P * (U : Matrix d d ℂ) * vecMulVec φ (star φ) *
        (U : Matrix d d ℂ)ᴴ).trace).re) ^ 2 ∂μ) =
      ((P.trace).re ^ 2 + (P.trace).re) /
        ((Fintype.card d : ℝ) * (Fintype.card d + 1)) := by
  obtain ⟨hprob, htwirl⟩ := (isMeasureUnitaryDesign_def 2 μ).mp hμ
  have hQP : piKronecker (fun _ : Fin 2 ↦ P) = piKronecker ![P, P] :=
    congrArg piKronecker (funext fun r ↦ by fin_cases r <;> rfl)
  set S : ℝ := (P.trace).re
  set D : ℝ := (Fintype.card d : ℝ)
  have htrP_im : (P.trace).im = 0 := by rw [hP.trace_eq_sum_eigenvalues]; simp
  have htrP : P.trace = (S : ℂ) := Complex.ext rfl (by simpa using htrP_im)
  conv_lhs =>
    rw [integral_sq_re_trace_proj_eq μ hP hPP φ, htwirl,
      haarTensorTwirl_two_piKronecker_vecMulVec (star_dotProduct_self_of_sum_norm_sq hφ),
      Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hQP, trace_smul, trace_add,
      trace_piKronecker_two, trace_piKronecker_two_mul_swapTensor, hPP, htrP]
  have hcast : (((Fintype.card d * (Fintype.card d + 1) : ℂ)⁻¹) •
      ((S : ℂ) * (S : ℂ) + (S : ℂ))) =
      (((S ^ 2 + S) / (D * (D + 1)) : ℝ) : ℂ) := by
    simp only [D, smul_eq_mul, div_eq_inv_mul]; push_cast; ring
  rw [hcast, Complex.ofReal_re]

/-- **Second-moment projector overlap under normalized Haar measure.** -/
theorem integral_sq_re_trace_proj_conj_vecMulVec_haar {φ : d → ℂ}
    (hφ : ∑ i : d, ‖φ i‖ ^ 2 = 1) {P : Matrix d d ℂ} (hP : P.IsHermitian) (hPP : P * P = P) :
    (∫ U : Matrix.unitaryGroup d ℂ,
      (((P * (U : Matrix d d ℂ) * vecMulVec φ (star φ) *
        (U : Matrix d d ℂ)ᴴ).trace).re) ^ 2
          ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
      ((P.trace).re ^ 2 + (P.trace).re) /
        ((Fintype.card d : ℝ) * (Fintype.card d + 1)) :=
  integral_sq_re_trace_proj_conj_vecMulVec_of_twoDesign
    (isMeasureUnitaryDesign_haarProb 2) hφ hP hPP

/-- Quadratic second-moment upper bound `𝔼[X^2] ≤ 2 (S / |d|)^2` for any Hermitian projector `P`
with `1 ≤ S = (P.trace).re` under an exact unitary `2`-design. -/
theorem integral_sq_re_trace_proj_conj_vecMulVec_le_of_twoDesign
    {μ : Measure (Matrix.unitaryGroup d ℂ)} (hμ : IsMeasureUnitaryDesign 2 μ)
    {φ : d → ℂ} (hφ : ∑ i : d, ‖φ i‖ ^ 2 = 1) {P : Matrix d d ℂ}
    (hP : P.IsHermitian) (hPP : P * P = P) (hS : 1 ≤ (P.trace).re) :
    (∫ U : Matrix.unitaryGroup d ℂ,
      (((P * (U : Matrix d d ℂ) * vecMulVec φ (star φ) *
        (U : Matrix d d ℂ)ᴴ).trace).re) ^ 2 ∂μ) ≤
      2 * ((P.trace).re / Fintype.card d) ^ 2 := by
  have := nonempty_of_sum_norm_sq hφ
  rw [integral_sq_re_trace_proj_conj_vecMulVec_of_twoDesign hμ hφ hP hPP]
  set S : ℝ := (P.trace).re
  set D : ℝ := (Fintype.card d : ℝ)
  have hD : 1 ≤ D := Nat.one_le_cast.mpr Fintype.card_pos
  have hnum : S ^ 2 + S ≤ 2 * S ^ 2 := by nlinarith
  have hden0 : 0 < D ^ 2 := by positivity
  calc
    (S ^ 2 + S) / (D * (D + 1)) ≤ (2 * S ^ 2) / (D * (D + 1)) := by gcongr
    _ ≤ (2 * S ^ 2) / D ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hden0 (by nlinarith)
    _ = 2 * (S / D) ^ 2 := by ring

/-- First-moment projector perturbation bound `|𝔼_μ[X] - S / |d|| ≤ S * ε` under an
`ε`-approximate unitary `1`-design. -/
theorem abs_integral_re_trace_proj_conj_vecMulVec_sub_le {ε : ℝ}
    {μ : Measure (Matrix.unitaryGroup d ℂ)} (hμ : IsApproxUnitaryDesign 1 ε μ)
    {φ : d → ℂ} (hφ : ∑ i : d, ‖φ i‖ ^ 2 = 1) {P : Matrix d d ℂ}
    (hP : P.IsHermitian) (hPP : P * P = P) :
    |(∫ U : Matrix.unitaryGroup d ℂ,
        ((P * (U : Matrix d d ℂ) * vecMulVec φ (star φ) *
          (U : Matrix d d ℂ)ᴴ).trace).re ∂μ) -
      (P.trace).re / Fintype.card d| ≤ (P.trace).re * ε := by
  obtain ⟨hprob, hε_nn, _⟩ := (isApproxUnitaryDesign_def 1 ε μ).mp hμ
  let ρ := vecMulVec φ (star φ)
  have hρ_herm : ρ.IsHermitian := by ext i j; simp [ρ, vecMulVec_apply, mul_comm]
  have hρ_idem : ρ * ρ = ρ := by
    rw [vecMulVec_star_mul_self', star_dotProduct_self_of_sum_norm_sq hφ, one_smul]
  have hρ_norm : ‖ρ‖ ≤ 1 := l2_opNorm_le_one_of_isHermitian_idem hρ_herm hρ_idem
  rw [← integral_re_trace_proj_conj_vecMulVec_haar hφ P, integral_re_trace_proj_eq,
    integral_re_trace_proj_eq, measureTwirl_haarProb, ← Complex.sub_re, ← trace_sub, ← mul_sub]
  have hP_psd := posSemidef_of_isHermitian_idem hP hPP
  have hS_nn : 0 ≤ (P.trace).re := by
    rw [hP.trace_eq_sum_eigenvalues]
    simp only [Complex.re_sum]
    exact Finset.sum_nonneg fun i _ ↦ by simpa using hP_psd.eigenvalues_nonneg i
  calc
    |((P * (measureTwirl μ ρ - haarTwirl ρ)).trace).re|
      ≤ ‖(P * (measureTwirl μ ρ - haarTwirl ρ)).trace‖ := Complex.abs_re_le_norm _
    _ ≤ (P.trace).re * ‖measureTwirl μ ρ - haarTwirl ρ‖ := hP_psd.norm_trace_mul_le _
    _ ≤ (P.trace).re * (ε * ‖ρ‖) :=
      mul_le_mul_of_nonneg_left (hμ.norm_measureTwirl_sub_haarTwirl_le ρ) hS_nn
    _ ≤ (P.trace).re * (ε * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ_norm hε_nn) hS_nn
    _ = (P.trace).re * ε := by ring

/-- Second-moment projector perturbation bound
`|𝔼_μ[X^2] - (S^2 + S)/(|d|(|d| + 1))| ≤ S^2 * ε` under an `ε`-approximate unitary `2`-design. -/
theorem abs_integral_sq_re_trace_proj_conj_vecMulVec_sub_le {ε : ℝ}
    {μ : Measure (Matrix.unitaryGroup d ℂ)} (hμ : IsApproxUnitaryDesign 2 ε μ)
    {φ : d → ℂ} (hφ : ∑ i : d, ‖φ i‖ ^ 2 = 1) {P : Matrix d d ℂ}
    (hP : P.IsHermitian) (hPP : P * P = P) :
    |(∫ U : Matrix.unitaryGroup d ℂ,
        (((P * (U : Matrix d d ℂ) * vecMulVec φ (star φ) *
          (U : Matrix d d ℂ)ᴴ).trace).re) ^ 2 ∂μ) -
      ((P.trace).re ^ 2 + (P.trace).re) /
        ((Fintype.card d : ℝ) * (Fintype.card d + 1))| ≤ (P.trace).re ^ 2 * ε := by
  obtain ⟨hprob, hε_nn, htwirl⟩ := (isApproxUnitaryDesign_def 2 ε μ).mp hμ
  let ρ := vecMulVec φ (star φ)
  let Q := piKronecker (fun _ : Fin 2 ↦ P)
  let R := piKronecker (fun _ : Fin 2 ↦ ρ)
  have hQ_herm : Q.IsHermitian := IsHermitian.piKronecker fun _ ↦ hP
  have hQQ : Q * Q = Q := by simp [Q, piKronecker_mul, hPP]
  have hQ_psd := posSemidef_of_isHermitian_idem hQ_herm hQQ
  have hR_herm : R.IsHermitian := IsHermitian.piKronecker fun _ ↦ by
    ext i j; simp [ρ, vecMulVec_apply, mul_comm]
  have hRR : R * R = R := by
    have hρρ : ρ * ρ = ρ := by
      rw [vecMulVec_star_mul_self', star_dotProduct_self_of_sum_norm_sq hφ, one_smul]
    simp [R, piKronecker_mul, hρρ]
  have hR_norm : ‖R‖ ≤ 1 := l2_opNorm_le_one_of_isHermitian_idem hR_herm hRR
  have hQP : Q = piKronecker ![P, P] :=
    congrArg piKronecker (funext fun r ↦ by fin_cases r <;> rfl)
  have htrQ : (Q.trace).re = (P.trace).re ^ 2 := by
    set S : ℝ := (P.trace).re
    have htrP_im : (P.trace).im = 0 := by rw [hP.trace_eq_sum_eigenvalues]; simp
    have htrP : P.trace = (S : ℂ) := Complex.ext rfl (by simpa using htrP_im)
    conv_lhs => rw [hQP, trace_piKronecker_two, htrP, ← sq, ← Complex.ofReal_pow]
    exact Complex.ofReal_re (S ^ 2)
  rw [← integral_sq_re_trace_proj_conj_vecMulVec_haar hφ hP hPP,
    integral_sq_re_trace_proj_eq μ hP hPP φ, integral_sq_re_trace_proj_eq _ hP hPP φ,
    measureTensorTwirl_haarProb, ← Complex.sub_re, ← trace_sub, ← mul_sub]
  calc
    |((Q * (measureTensorTwirl μ 2 R - haarTensorTwirl 2 R)).trace).re|
      ≤ ‖(Q * (measureTensorTwirl μ 2 R - haarTensorTwirl 2 R)).trace‖ :=
        Complex.abs_re_le_norm _
    _ ≤ (Q.trace).re * ‖measureTensorTwirl μ 2 R - haarTensorTwirl 2 R‖ :=
        hQ_psd.norm_trace_mul_le _
    _ = (P.trace).re ^ 2 * ‖measureTensorTwirl μ 2 R - haarTensorTwirl 2 R‖ := by rw [htrQ]
    _ ≤ (P.trace).re ^ 2 * (ε * ‖R‖) :=
        mul_le_mul_of_nonneg_left (htwirl R) (sq_nonneg _)
    _ ≤ (P.trace).re ^ 2 * (ε * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR_norm hε_nn) (sq_nonneg _)
    _ = (P.trace).re ^ 2 * ε := by ring

/-! ### 2. Basis-state overlap moments and Paley–Zygmund anticoncentration -/

private lemma re_trace_single_conj_vecMulVec (x : d) (φ : d → ℂ) (U : Matrix.unitaryGroup d ℂ) :
    ((Matrix.single x x (1 : ℂ) * (U : Matrix d d ℂ) * vecMulVec φ (star φ) *
      (U : Matrix d d ℂ)ᴴ).trace).re = ‖((U : Matrix d d ℂ) *ᵥ φ) x‖ ^ 2 := by
  let ψ : d → ℂ := (U : Matrix d d ℂ) *ᵥ φ
  rw [Matrix.mul_assoc (Matrix.single x x 1), Matrix.mul_assoc (Matrix.single x x 1),
    conj_vecMulVec_star (U : Matrix d d ℂ) φ]
  have htr : (Matrix.single x x (1 : ℂ) * vecMulVec ψ (star ψ)).trace = ψ x * star (ψ x) := by
    rw [trace, Finset.sum_eq_single x]
    · rw [diag_apply, Matrix.mul_apply, Finset.sum_eq_single x]
      · simp [vecMulVec_apply]
      · intro y _ hyx; simp [hyx.symm]
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    · intro i _ hix
      rw [diag_apply, Matrix.mul_apply, Finset.sum_eq_zero]
      intro j _; simp [hix.symm]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  rw [htr, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma single_idem (x : d) :
    Matrix.single x x (1 : ℂ) * Matrix.single x x (1 : ℂ) = Matrix.single x x (1 : ℂ) := by
  simp

private lemma single_re_trace (x : d) : ((Matrix.single x x (1 : ℂ)).trace).re = 1 := by
  rw [trace, Finset.sum_eq_single x]
  · simp
  · intro y _ hyx; simp [hyx.symm]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

/-- **First-moment basis-state overlap under an exact unitary `1`-design:**
`𝔼[‖(U φ)_x‖^2] = 1 / |d|`. -/
theorem integral_norm_mulVec_sq_of_oneDesign {μ : Measure (Matrix.unitaryGroup d ℂ)}
    (hμ : IsMeasureUnitaryDesign 1 μ) {φ : d → ℂ} (hφ : ∑ i : d, ‖φ i‖ ^ 2 = 1) (x : d) :
    (∫ U : Matrix.unitaryGroup d ℂ, ‖((U : Matrix d d ℂ) *ᵥ φ) x‖ ^ 2 ∂μ) =
      (Fintype.card d : ℝ)⁻¹ := by
  simp_rw [← re_trace_single_conj_vecMulVec x φ]
  rw [integral_re_trace_proj_conj_vecMulVec_of_oneDesign hμ hφ, single_re_trace, one_div]

/-- **First-moment basis-state overlap under normalized Haar measure.** -/
theorem integral_norm_mulVec_sq_haar {φ : d → ℂ} (hφ : ∑ i : d, ‖φ i‖ ^ 2 = 1) (x : d) :
    (∫ U : Matrix.unitaryGroup d ℂ, ‖((U : Matrix d d ℂ) *ᵥ φ) x‖ ^ 2
      ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) = (Fintype.card d : ℝ)⁻¹ :=
  integral_norm_mulVec_sq_of_oneDesign (isMeasureUnitaryDesign_haarProb 1) hφ x

/-- **Second-moment basis-state overlap under an exact unitary `2`-design:**
`𝔼[‖(U φ)_x‖^4] = 2 / (|d|(|d| + 1))`. -/
theorem integral_norm_mulVec_pow_four_of_twoDesign {μ : Measure (Matrix.unitaryGroup d ℂ)}
    (hμ : IsMeasureUnitaryDesign 2 μ) {φ : d → ℂ} (hφ : ∑ i : d, ‖φ i‖ ^ 2 = 1) (x : d) :
    (∫ U : Matrix.unitaryGroup d ℂ, (‖((U : Matrix d d ℂ) *ᵥ φ) x‖ ^ 2) ^ 2 ∂μ) =
      2 / ((Fintype.card d : ℝ) * (Fintype.card d + 1)) := by
  simp_rw [← re_trace_single_conj_vecMulVec x φ]
  rw [integral_sq_re_trace_proj_conj_vecMulVec_of_twoDesign hμ hφ (single_isHermitian x)
    (single_idem x), single_re_trace]
  ring

/-- **Second-moment basis-state overlap under normalized Haar measure.** -/
theorem integral_norm_mulVec_pow_four_haar {φ : d → ℂ} (hφ : ∑ i : d, ‖φ i‖ ^ 2 = 1) (x : d) :
    (∫ U : Matrix.unitaryGroup d ℂ, (‖((U : Matrix d d ℂ) *ᵥ φ) x‖ ^ 2) ^ 2
      ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) =
      2 / ((Fintype.card d : ℝ) * (Fintype.card d + 1)) :=
  integral_norm_mulVec_pow_four_of_twoDesign (isMeasureUnitaryDesign_haarProb 2) hφ x

/-- First-moment basis-overlap perturbation bound `|𝔼_μ[‖(U φ)_x‖^2] - 1/|d|| ≤ ε` under an
`ε`-approximate unitary `2`-design. -/
theorem abs_integral_norm_mulVec_sq_sub_le {ε : ℝ} {μ : Measure (Matrix.unitaryGroup d ℂ)}
    (hμ : IsApproxUnitaryDesign 2 ε μ) {φ : d → ℂ} (hφ : ∑ i : d, ‖φ i‖ ^ 2 = 1) (x : d) :
    |(∫ U : Matrix.unitaryGroup d ℂ, ‖((U : Matrix d d ℂ) *ᵥ φ) x‖ ^ 2 ∂μ) -
      (Fintype.card d : ℝ)⁻¹| ≤ ε := by
  have := nonempty_of_sum_norm_sq hφ
  simp_rw [← re_trace_single_conj_vecMulVec x φ, ← one_div]
  simpa [single_re_trace] using
    abs_integral_re_trace_proj_conj_vecMulVec_sub_le hμ.one_of_two hφ (single_isHermitian x)
      (single_idem x)

/-- Second-moment basis-overlap perturbation bound
`|𝔼_μ[(‖(U φ)_x‖^2)^2] - 2/(|d|(|d| + 1))| ≤ ε` under an `ε`-approximate unitary `2`-design. -/
theorem abs_integral_norm_mulVec_pow_four_sub_le {ε : ℝ} {μ : Measure (Matrix.unitaryGroup d ℂ)}
    (hμ : IsApproxUnitaryDesign 2 ε μ) {φ : d → ℂ} (hφ : ∑ i : d, ‖φ i‖ ^ 2 = 1) (x : d) :
    |(∫ U : Matrix.unitaryGroup d ℂ, (‖((U : Matrix d d ℂ) *ᵥ φ) x‖ ^ 2) ^ 2 ∂μ) -
      2 / ((Fintype.card d : ℝ) * (Fintype.card d + 1))| ≤ ε := by
  simp_rw [← re_trace_single_conj_vecMulVec x φ]
  have h := abs_integral_sq_re_trace_proj_conj_vecMulVec_sub_le hμ hφ (single_isHermitian x)
    (single_idem x)
  rw [single_re_trace] at h
  norm_num at h
  exact h

private lemma memLp_norm_mulVec_sq (μ : Measure (Matrix.unitaryGroup d ℂ)) [IsFiniteMeasure μ]
    (φ : d → ℂ) (x : d) :
    MemLp (fun U : Matrix.unitaryGroup d ℂ ↦ ‖((U : Matrix d d ℂ) *ᵥ φ) x‖ ^ 2) 2 μ := by
  have hcont : Continuous (fun U : Matrix.unitaryGroup d ℂ ↦
      ‖((U : Matrix d d ℂ) *ᵥ φ) x‖ ^ 2) := by
    simp only [mulVec, dotProduct]
    exact ((continuous_finsetSum _ fun j _ ↦
      (continuous_subtype_val.matrix_elem x j).mul continuous_const).norm).pow 2
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact MemLp.of_bound hcont.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun U ↦ hC U (Set.mem_univ U))

/-- **Paley–Zygmund anticoncentration for exact unitary `2`-designs:** for any normalized vector
`φ : d → ℂ` and basis coordinate `x : d`,
`μ.real {U | (2 * |d|)⁻¹ ≤ ‖(U φ)_x‖^2} ≥ (|d| + 1) / (8 * |d|)`. -/
theorem measureReal_le_norm_mulVec_sq_of_twoDesign {μ : Measure (Matrix.unitaryGroup d ℂ)}
    (hμ : IsMeasureUnitaryDesign 2 μ) {φ : d → ℂ} (hφ : ∑ i : d, ‖φ i‖ ^ 2 = 1) (x : d) :
    ((Fintype.card d : ℝ) + 1) / (8 * Fintype.card d) ≤
      μ.real {U : Matrix.unitaryGroup d ℂ |
        (2 * (Fintype.card d : ℝ))⁻¹ ≤ ‖((U : Matrix d d ℂ) *ᵥ φ) x‖ ^ 2} := by
  have := ((isMeasureUnitaryDesign_def 2 μ).mp hμ).1
  have := nonempty_of_sum_norm_sq hφ
  set D : ℝ := (Fintype.card d : ℝ)
  have hD : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
  have hm1 := integral_norm_mulVec_sq_of_oneDesign hμ.one_of_two hφ x
  have hm2 := integral_norm_mulVec_pow_four_of_twoDesign hμ hφ x
  have hpz := paley_zygmund_ge (P := μ) (memLp_norm_mulVec_sq μ φ x)
    (Filter.Eventually.of_forall fun U ↦ sq_nonneg _)
    (by rw [hm1]; exact inv_pos.mpr hD) (θ := 1 / 2) (by norm_num) (by norm_num)
  rw [hm1, hm2] at hpz
  have hrat : (1 - (1 / 2 : ℝ)) ^ 2 * D⁻¹ ^ 2 / (2 / (D * (D + 1))) = (D + 1) / (8 * D) := by
    field_simp [hD.ne', (by positivity : D + 1 ≠ 0)]; ring
  have hset : (1 / 2 : ℝ) * D⁻¹ = (2 * D)⁻¹ := by field_simp [hD.ne']
  rwa [hrat, hset] at hpz

/-- **Paley–Zygmund anticoncentration under normalized Haar measure.** -/
theorem measureReal_le_norm_mulVec_sq_haar {φ : d → ℂ} (hφ : ∑ i : d, ‖φ i‖ ^ 2 = 1) (x : d) :
    ((Fintype.card d : ℝ) + 1) / (8 * Fintype.card d) ≤
      (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)).real
        {U : Matrix.unitaryGroup d ℂ |
          (2 * (Fintype.card d : ℝ))⁻¹ ≤ ‖((U : Matrix d d ℂ) *ᵥ φ) x‖ ^ 2} :=
  measureReal_le_norm_mulVec_sq_of_twoDesign (isMeasureUnitaryDesign_haarProb 2) hφ x

/-- **Approximate Paley–Zygmund anticoncentration for `ε`-approximate unitary `2`-designs:** for
any normalized `φ : d → ℂ`, `x : d`, and `ε ≤ (2 * |d|)⁻¹`,
`((2 * |d|)⁻¹ - ε)^2 / (2 / (|d|(|d| + 1)) + ε) ≤ μ.real {U | (2 * |d|)⁻¹ ≤ ‖(U φ)_x‖^2}`. -/
theorem measureReal_half_inv_card_le_norm_mulVec_sq_of_approxTwoDesign {ε : ℝ}
    {μ : Measure (Matrix.unitaryGroup d ℂ)} (hμ : IsApproxUnitaryDesign 2 ε μ)
    {φ : d → ℂ} (hφ : ∑ i : d, ‖φ i‖ ^ 2 = 1) (hε : ε ≤ (2 * (Fintype.card d : ℝ))⁻¹)
    (x : d) :
    (((2 * (Fintype.card d : ℝ))⁻¹ - ε) ^ 2) /
        (2 / ((Fintype.card d : ℝ) * (Fintype.card d + 1)) + ε) ≤
      μ.real {U : Matrix.unitaryGroup d ℂ |
        (2 * (Fintype.card d : ℝ))⁻¹ ≤ ‖((U : Matrix d d ℂ) *ᵥ φ) x‖ ^ 2} := by
  have := ((isApproxUnitaryDesign_def 2 ε μ).mp hμ).1
  have := nonempty_of_sum_norm_sq hφ
  set D : ℝ := (Fintype.card d : ℝ)
  have hD : 1 ≤ D := Nat.one_le_cast.mpr Fintype.card_pos
  rcases eq_or_lt_of_le hε with rfl | hε_lt
  · rw [sub_self, zero_pow two_ne_zero, zero_div]; exact measureReal_nonneg
  · set m₁ := ∫ U : Matrix.unitaryGroup d ℂ, ‖((U : Matrix d d ℂ) *ᵥ φ) x‖ ^ 2 ∂μ
    set m₂ := ∫ U : Matrix.unitaryGroup d ℂ, (‖((U : Matrix d d ℂ) *ᵥ φ) x‖ ^ 2) ^ 2 ∂μ
    have hb1 := (abs_le.mp (abs_integral_norm_mulVec_sq_sub_le hμ hφ x)).1
    have hb2 := (abs_le.mp (abs_integral_norm_mulVec_pow_four_sub_le hμ hφ x)).2
    have h2D_pos : 0 < (2 * D)⁻¹ := by positivity
    have hD_sub : D⁻¹ - (2 * D)⁻¹ = (2 * D)⁻¹ := by field_simp [(by positivity : D ≠ 0)]; ring
    have hm1_gt : (2 * D)⁻¹ < m₁ := by linarith
    have hm1_pos : 0 < m₁ := h2D_pos.trans hm1_gt
    let θ : ℝ := (2 * D)⁻¹ / m₁
    have hθ0 : 0 ≤ θ := div_nonneg h2D_pos.le hm1_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hm1_pos).mpr hm1_gt.le
    have hpz := paley_zygmund_ge (P := μ) (memLp_norm_mulVec_sq μ φ x)
      (Filter.Eventually.of_forall fun U ↦ sq_nonneg _) hm1_pos hθ0 hθ1
    have hm2_pos : 0 < m₂ :=
      integral_sq_pos_of_integral_pos (memLp_norm_mulVec_sq μ φ x) hm1_pos
    have hθm : θ * m₁ = (2 * D)⁻¹ := div_mul_cancel₀ _ hm1_pos.ne'
    have hnum_eq : (1 - θ) ^ 2 * m₁ ^ 2 = (m₁ - (2 * D)⁻¹) ^ 2 := by
      calc
        (1 - θ) ^ 2 * m₁ ^ 2 = (m₁ - θ * m₁) ^ 2 := by ring
        _ = (m₁ - (2 * D)⁻¹) ^ 2 := by rw [hθm]
    have hnum_le : ((2 * D)⁻¹ - ε) ^ 2 ≤ (1 - θ) ^ 2 * m₁ ^ 2 := by
      rw [hnum_eq]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [hθm] at hpz
    refine (div_le_div₀ (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hnum_le hm2_pos
      (by linarith)).trans hpz

end OverlapMoments

/-! ### 3. Two-level positive and negative witnesses -/

section FinTwoWitnesses

/-- Concrete `Fin 2` positive witness: under normalized Haar measure on `U(2)`, the overlap of a
rotated computational basis state with `|0⟩` exceeds `1 / 4` with probability at least `3 / 16`. -/
theorem haarProb_quarter_le_norm_mulVec_sq_fin_two :
    (3 : ℝ) / 16 ≤
      (TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ)).real
        {U : Matrix.unitaryGroup (Fin 2) ℂ |
          (4 : ℝ)⁻¹ ≤ ‖((U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![(1 : ℂ), 0]) 0‖ ^ 2} := by
  have hφ : ∑ i : Fin 2, ‖(![(1 : ℂ), 0] : Fin 2 → ℂ) i‖ ^ 2 = 1 := by
    simp [Fin.sum_univ_two]
  have h := measureReal_le_norm_mulVec_sq_haar hφ (0 : Fin 2)
  norm_num at h ⊢
  exact h

/-- Concrete `Fin 2` negative witness: the point mass `Measure.dirac 1` at the identity unitary is
not an `ε`-approximate unitary `2`-design on `Fin 2` for any `ε < 2 / 3`. -/
theorem not_isApproxUnitaryDesign_two_dirac_one_fin_two {ε : ℝ} (hε : ε < 2 / 3) :
    ¬ IsApproxUnitaryDesign 2 ε (Measure.dirac (1 : Matrix.unitaryGroup (Fin 2) ℂ)) := by
  intro h
  have hφ : ∑ i : Fin 2, ‖(![(1 : ℂ), 0] : Fin 2 → ℂ) i‖ ^ 2 = 1 := by
    simp [Fin.sum_univ_two]
  have hb := abs_integral_norm_mulVec_pow_four_sub_le h hφ (0 : Fin 2)
  rw [integral_dirac] at hb
  have heval : ‖(((1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
      ![(1 : ℂ), 0]) 0‖ ^ 2 = 1 := by simp
  rw [heval] at hb
  norm_num at hb
  linarith

/-- Concrete `Fin 2` finite-ensemble negative witness: `{1}` is not an exact unitary `2`-design on
`Fin 2`. -/
theorem not_isUnitaryDesign_two_singleton_one_fin_two :
    ¬ IsUnitaryDesign 2 ({(1 : Matrix (Fin 2) (Fin 2) ℂ)} : Finset (Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [isUnitaryDesign_def]
  rintro ⟨_, _, h⟩
  have hφ : star (![(1 : ℂ), 0] : Fin 2 → ℂ) ⬝ᵥ ![(1 : ℂ), 0] = 1 := by
    simp [dotProduct, Fin.sum_univ_two]
  have h1 := congrArg (fun M ↦ M (fun _ ↦ 0) (fun _ ↦ 0))
    (h (piKronecker (fun _ : Fin 2 ↦ vecMulVec ![(1 : ℂ), 0] (star ![(1 : ℂ), 0]))))
  rw [haarTensorTwirl_two_piKronecker_vecMulVec hφ, empiricalTensorTwirl_def] at h1
  simp only [Finset.card_singleton, Nat.cast_one, inv_one, Finset.sum_singleton,
    piKronecker_conjTranspose, conjTranspose_one, piKronecker_one, Matrix.one_mul,
    piKronecker_apply, Fin.prod_univ_two, vecMulVec_apply, Pi.star_apply, Matrix.cons_val_zero,
    star_one, mul_one, Fintype.card_fin, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    swapTensor_apply, and_self, ↓reduceIte, smul_eq_mul] at h1
  norm_num at h1

end FinTwoWitnesses

end Matrix
