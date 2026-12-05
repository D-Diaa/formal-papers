module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Symmetric Unitary Two-Port Fano Resonance and Exact Zero Transmission
Symmetric unitary $2 \times 2$ scattering matrices, reciprocity involutions $S \bar{\tau} = \tau$,
complex M\"obius punctured-circle geometry, rank-one Fano / Breit--Wigner scattering families, and
topological persistence of exact zero transmission under small symmetric unitary perturbations.

## Main declarations
* `PaperLib.Matrix.symmTwoPortScattering`, `PaperLib.Matrix.norm_sq_zero_zero_add_zero_one`,
  `PaperLib.Matrix.norm_zero_zero_eq_norm_one_one`, `PaperLib.Matrix.norm_entry_le_one`,
  `PaperLib.Matrix.norm_zero_zero_eq_one_of_zero_one_eq_zero`,
  `PaperLib.Matrix.zero_zero_mul_star_zero_one_add`,
  `PaperLib.Matrix.one_one_eq_neg_star_zero_zero_mul_div`,
  `PaperLib.Matrix.neg_zero_zero_div_star_one_one_eq`.
* `PaperLib.Matrix.star_vecMul_eq_iff_of_isSymm`, `PaperLib.Matrix.fanoCoupling_zero_ne_zero`,
  `PaperLib.Matrix.fanoCoupling_one_ne_zero`,
  `PaperLib.Matrix.half_norm_sq_sum_eq_re_div_trans`,
  `PaperLib.Matrix.refl_modulus_identity`,
  `PaperLib.Matrix.half_norm_sq_sum_eq_re_div_refl_iff`,
  `PaperLib.Matrix.norm_zero_eq_norm_one_of_zero_zero_eq_zero`.
* `PaperLib.Matrix.fanoMobius`, `PaperLib.Matrix.range_fanoMobius_eq_sphere_sdiff`,
  `PaperLib.Matrix.zero_mem_sphere_fanoMobius_iff`, `PaperLib.Matrix.fanoMobius_eq_zero_iff`,
  `PaperLib.Matrix.exists_fanoMobius_eq_zero_iff`,
  `PaperLib.Matrix.existsUnique_fanoMobius_eq_zero`.
* `PaperLib.Matrix.fanoResonanceDenom`, `PaperLib.Matrix.fanoScatteringMatrix`,
  `PaperLib.Matrix.fanoTransZeroParam`, `PaperLib.Matrix.fanoScatteringMatrix_mem_unitaryGroup`,
  `PaperLib.Matrix.range_fanoScatteringMatrix_zero_one`,
  `PaperLib.Matrix.fanoScatteringMatrix_zero_one_eq_zero_iff`,
  `PaperLib.Matrix.zero_mem_closure_sphere_fanoRefl_iff`,
  `PaperLib.Matrix.exists_fanoScatteringMatrix_zero_zero_eq_zero_iff`,
  `PaperLib.Matrix.exists_pos_le_norm_fanoScatteringMatrix_zero_zero`.
* `PaperLib.Matrix.fanoSectorPos`, `PaperLib.Matrix.fanoSectorNeg`,
  `PaperLib.Matrix.refl_eq_I_mul_of_trans_on_neg_ray`,
  `PaperLib.Matrix.refl_eq_neg_I_mul_of_trans_on_pos_ray`,
  `PaperLib.Matrix.exists_zero_trans_of_fanoAsymptotic`,
  `PaperLib.Matrix.exists_refl_ne_zero_of_norm_ne_of_fanoAsymptotic`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

private lemma star_ofReal_eq (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x

private lemma re_star_eq (z : ℂ) : (star z).re = z.re := Complex.conj_re z

private lemma mul_star_eq_norm_sq_ofReal (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! ### 1. Symmetric unitary `2 × 2` scattering matrices -/

section SymmTwoPort

/-- Symmetric `2 × 2` complex two-port scattering matrix with reflections `rPlus`, `rMinus` and
transmission `t`. -/
def symmTwoPortScattering (rPlus t rMinus : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => rPlus | 0, 1 => t | 1, 0 => t | 1, 1 => rMinus

lemma symmTwoPortScattering_def (rPlus t rMinus : ℂ) :
    symmTwoPortScattering rPlus t rMinus = Matrix.of fun i j ↦
      match i, j with | 0, 0 => rPlus | 0, 1 => t | 1, 0 => t | 1, 1 => rMinus := by rfl

@[simp, grind =] lemma symmTwoPortScattering_zero_zero (rPlus t rMinus : ℂ) :
    symmTwoPortScattering rPlus t rMinus 0 0 = rPlus := by rfl

@[simp, grind =] lemma symmTwoPortScattering_zero_one (rPlus t rMinus : ℂ) :
    symmTwoPortScattering rPlus t rMinus 0 1 = t := by rfl

@[simp, grind =] lemma symmTwoPortScattering_one_zero (rPlus t rMinus : ℂ) :
    symmTwoPortScattering rPlus t rMinus 1 0 = t := by rfl

@[simp, grind =] lemma symmTwoPortScattering_one_one (rPlus t rMinus : ℂ) :
    symmTwoPortScattering rPlus t rMinus 1 1 = rMinus := by rfl

/-- Every `symmTwoPortScattering` matrix is symmetric. -/
lemma isSymm_symmTwoPortScattering (rPlus t rMinus : ℂ) :
    (symmTwoPortScattering rPlus t rMinus).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma star_eq_map_star_of_isSymm {S : Matrix (Fin 2) (Fin 2) ℂ} (hSymm : S.IsSymm) :
    star S = S.map star := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose, hSymm.eq]

section UnitaryIdentities
variable {S : Matrix (Fin 2) (Fin 2) ℂ} (hSymm : S.IsSymm) (hU : S ∈ Matrix.unitaryGroup (Fin 2) ℂ)
include hSymm hU

/-- For symmetric unitary `S`, `S.map star * S = 1`. -/
theorem star_map_mul_self_eq_one_of_isSymm_unitary :
    S.map star * S = 1 := by
  rw [← star_eq_map_star_of_isSymm hSymm]
  exact Matrix.mem_unitaryGroup_iff'.mp hU

/-- For symmetric unitary `S`, `S * S.map star = 1`. -/
theorem mul_star_map_eq_one_of_isSymm_unitary :
    S * S.map star = 1 := by
  rw [← star_eq_map_star_of_isSymm hSymm]
  exact Matrix.mem_unitaryGroup_iff.mp hU

private lemma norm_sq_diag_add_zero_one (i : Fin 2) : ‖S i i‖ ^ 2 + ‖S 0 1‖ ^ 2 = 1 := by
  have h := congr_fun (congr_fun (mul_star_map_eq_one_of_isSymm_unitary hSymm hU) i) i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.map_apply, Matrix.one_apply_eq] at h <;>
    rw [hSymm.apply 0 1, mul_star_eq_norm_sq_ofReal, mul_star_eq_norm_sq_ofReal] at h
  · exact_mod_cast h
  · rw [add_comm] at h; exact_mod_cast h

/-- Energy conservation at port `0`: `‖S 0 0‖ ^ 2 + ‖S 0 1‖ ^ 2 = 1`. -/
theorem norm_sq_zero_zero_add_zero_one : ‖S 0 0‖ ^ 2 + ‖S 0 1‖ ^ 2 = 1 :=
  norm_sq_diag_add_zero_one hSymm hU 0

/-- Energy conservation at port `1`: `‖S 1 1‖ ^ 2 + ‖S 0 1‖ ^ 2 = 1`. -/
theorem norm_sq_one_one_add_zero_one : ‖S 1 1‖ ^ 2 + ‖S 0 1‖ ^ 2 = 1 :=
  norm_sq_diag_add_zero_one hSymm hU 1

/-- Equal reflection moduli `‖S 0 0‖ = ‖S 1 1‖` for symmetric unitary `S`. -/
theorem norm_zero_zero_eq_norm_one_one : ‖S 0 0‖ = ‖S 1 1‖ := by
  nlinarith [norm_sq_zero_zero_add_zero_one hSymm hU, norm_sq_one_one_add_zero_one hSymm hU,
    norm_nonneg (S 0 0), norm_nonneg (S 1 1)]

/-- Every entry of symmetric unitary `S` satisfies `‖S i j‖ ≤ 1`. -/
theorem norm_entry_le_one (i j : Fin 2) : ‖S i j‖ ≤ 1 := by
  have h0 := norm_sq_zero_zero_add_zero_one hSymm hU
  have h1 := norm_sq_one_one_add_zero_one hSymm hU
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
    (try rw [hSymm.apply 0 1]) <;>
    nlinarith [sq_nonneg ‖S 0 0‖, sq_nonneg ‖S 0 1‖, sq_nonneg ‖S 1 1‖,
      norm_nonneg (S 0 0), norm_nonneg (S 0 1), norm_nonneg (S 1 1)]

/-- Every entry of symmetric unitary `S` lies in `Metric.closedBall 0 1`. -/
theorem entry_mem_closedBall_zero_one (i j : Fin 2) :
    S i j ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_entry_le_one hSymm hU i j

/-- Mirror effect at port `0`: `S 0 1 = 0` forces `‖S 0 0‖ = 1`. -/
theorem norm_zero_zero_eq_one_of_zero_one_eq_zero (h0 : S 0 1 = 0) : ‖S 0 0‖ = 1 := by
  have h := norm_sq_zero_zero_add_zero_one hSymm hU
  rw [h0, norm_zero, zero_pow two_ne_zero, add_zero] at h; nlinarith [norm_nonneg (S 0 0)]

/-- Mirror effect at port `1`: `S 0 1 = 0` forces `‖S 1 1‖ = 1`. -/
theorem norm_one_one_eq_one_of_zero_one_eq_zero (h0 : S 0 1 = 0) : ‖S 1 1‖ = 1 := by
  rw [← norm_zero_zero_eq_norm_one_one hSymm hU]
  exact norm_zero_zero_eq_one_of_zero_one_eq_zero hSymm hU h0

/-- Phase orthogonality `S 0 0 * star (S 0 1) + S 0 1 * star (S 1 1) = 0`. -/
theorem zero_zero_mul_star_zero_one_add : S 0 0 * star (S 0 1) + S 0 1 * star (S 1 1) = 0 := by
  have h := congr_fun (congr_fun (mul_star_map_eq_one_of_isSymm_unitary hSymm hU) 0) 1
  simpa only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide)] using h

/-- Explicit off-diagonal reflection ratio for symmetric unitary `S` with `S 0 1 ≠ 0`. -/
theorem one_one_eq_neg_star_zero_zero_mul_div (hT : S 0 1 ≠ 0) :
    S 1 1 = -(star (S 0 0) * S 0 1 / star (S 0 1)) := by
  have horth := congr_arg star (zero_zero_mul_star_zero_one_add hSymm hU)
  simp only [star_add, star_mul', star_star, star_zero] at horth
  rw [← neg_div, eq_div_iff (star_ne_zero.mpr hT)]; linear_combination horth

/-- Phase ratio identity `-(S 0 0 / star (S 1 1)) = S 0 1 / star (S 0 1)`. -/
theorem neg_zero_zero_div_star_one_one_eq (hT : S 0 1 ≠ 0) (hR : S 1 1 ≠ 0) :
    -(S 0 0 / star (S 1 1)) = S 0 1 / star (S 0 1) := by
  rw [← neg_div, div_eq_div_iff (star_ne_zero.mpr hR) (star_ne_zero.mpr hT)]
  linear_combination -(zero_zero_mul_star_zero_one_add hSymm hU)

end UnitaryIdentities
end SymmTwoPort

/-! ### 2. Reciprocity involution `star τ ᵥ* S = τ` -/

section ReciprocityInvolution
variable {S : Matrix (Fin 2) (Fin 2) ℂ} {τ : Fin 2 → ℂ} (hSymm : S.IsSymm)
include hSymm

/-- Componentwise form of the reciprocity involution `star τ ᵥ* S = τ` for symmetric `S`. -/
lemma star_vecMul_eq_iff_of_isSymm :
    star τ ᵥ* S = τ ↔ S 0 0 * star (τ 0) + S 0 1 * star (τ 1) = τ 0 ∧
      S 0 1 * star (τ 0) + S 1 1 * star (τ 1) = τ 1 := by
  constructor
  · intro h; have h0 := congr_fun h 0; have h1 := congr_fun h 1
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.star_apply] at h0 h1
    rw [hSymm.apply 0 1] at h0; exact ⟨by linear_combination h0, by linear_combination h1⟩
  · rintro ⟨h0, h1⟩; ext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two, Pi.star_apply]
    · rw [hSymm.apply 0 1]; linear_combination h0
    · linear_combination h1

/-- Automatic non-vanishing of `τ 0` under `star τ ᵥ* S = τ` when `S 0 1 ≠ 0` and `τ ≠ 0`. -/
theorem fanoCoupling_zero_ne_zero (hT : S 0 1 ≠ 0) (hτ : τ ≠ 0) (hrec : star τ ᵥ* S = τ) :
    τ 0 ≠ 0 := by
  intro h0; have ⟨heq0, _⟩ := (star_vecMul_eq_iff_of_isSymm hSymm).mp hrec
  rw [h0, star_zero, mul_zero, zero_add] at heq0
  exact hτ (by ext i; fin_cases i <;>
    [exact h0; exact star_eq_zero.mp ((mul_eq_zero.mp heq0).resolve_left hT)])

/-- Automatic non-vanishing of `τ 1` under `star τ ᵥ* S = τ` when `S 0 1 ≠ 0` and `τ ≠ 0`. -/
theorem fanoCoupling_one_ne_zero (hT : S 0 1 ≠ 0) (hτ : τ ≠ 0) (hrec : star τ ᵥ* S = τ) :
    τ 1 ≠ 0 := by
  intro h1; have ⟨_, heq1⟩ := (star_vecMul_eq_iff_of_isSymm hSymm).mp hrec
  rw [h1, star_zero, mul_zero, add_zero] at heq1
  exact hτ (by ext i; fin_cases i <;>
    [exact star_eq_zero.mp ((mul_eq_zero.mp heq1).resolve_left hT); exact h1])

/-- Transmission zero identity: `(‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2) / 2 = (τ 0 * τ 1 / S 0 1).re`. -/
theorem half_norm_sq_sum_eq_re_div_trans (hU : S ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hT : S 0 1 ≠ 0)
    (hrec : star τ ᵥ* S = τ) : (‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2) / 2 = (τ 0 * τ 1 / S 0 1).re := by
  have ⟨heq0, heq1⟩ := (star_vecMul_eq_iff_of_isSymm hSymm).mp hrec
  have h1 : τ 0 * τ 1 / S 0 1 = (S 0 0 / S 0 1) * star (τ 0) * τ 1 + ((‖τ 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [← mul_star_eq_norm_sq_ofReal]; field_simp [hT]; linear_combination -heq0 * τ 1
  have h2 : τ 0 * τ 1 / S 0 1 = ((‖τ 0‖ ^ 2 : ℝ) : ℂ) + (S 1 1 / S 0 1) * τ 0 * star (τ 1) := by
    rw [← mul_star_eq_norm_sq_ofReal]; field_simp [hT]; linear_combination -heq1 * τ 0
  have h2s : star (τ 0 * τ 1 / S 0 1) =
      ((‖τ 0‖ ^ 2 : ℝ) : ℂ) + (star (S 1 1) / star (S 0 1)) * star (τ 0) * τ 1 := by
    rw [h2, star_add, star_ofReal_eq, star_mul', star_mul', star_div₀, star_star]
  have hcoeff : S 0 0 / S 0 1 + star (S 1 1) / star (S 0 1) = 0 := by
    field_simp [hT, star_ne_zero.mpr hT]
    simpa only [mul_zero] using zero_zero_mul_star_zero_one_add hSymm hU
  have hsum : τ 0 * τ 1 / S 0 1 + star (τ 0 * τ 1 / S 0 1) =
      ((‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [h2s, h1]; push_cast; linear_combination (star (τ 0) * τ 1) * hcoeff
  have hre := congr_arg Complex.re hsum
  simp only [Complex.add_re, re_star_eq, Complex.ofReal_re] at hre; linarith

/-- Reflection modulus identity under `star τ ᵥ* S = τ` when `S 0 0 ≠ 0`. -/
theorem refl_modulus_identity (hR : S 0 0 ≠ 0) (hrec : star τ ᵥ* S = τ) :
    ‖τ 0‖ ^ 2 * (1 + 1 / ‖S 0 0‖ ^ 2) - 2 * (τ 0 ^ 2 / S 0 0).re =
      (‖S 0 1‖ ^ 2 / ‖S 0 0‖ ^ 2) * ‖τ 1‖ ^ 2 := by
  have ⟨heq0, _⟩ := (star_vecMul_eq_iff_of_isSymm hSymm).mp hrec
  have hdiv : (S 0 1 / S 0 0) * star (τ 1) = τ 0 / S 0 0 - star (τ 0) := by
    field_simp [hR]; linear_combination heq0
  have hlhs : ‖τ 0 / S 0 0 - star (τ 0)‖ ^ 2 = (‖S 0 1‖ ^ 2 / ‖S 0 0‖ ^ 2) * ‖τ 1‖ ^ 2 := by
    rw [← hdiv]; simp only [norm_mul, norm_div, norm_star]; ring
  have hrhs_c : ((‖τ 0 / S 0 0 - star (τ 0)‖ ^ 2 : ℝ) : ℂ) =
      ((‖τ 0‖ ^ 2 / ‖S 0 0‖ ^ 2 + ‖τ 0‖ ^ 2 : ℝ) : ℂ) -
        (τ 0 ^ 2 / S 0 0 + star (τ 0 ^ 2 / S 0 0)) := by
    rw [← mul_star_eq_norm_sq_ofReal, Complex.ofReal_add,
      show ((‖τ 0‖ ^ 2 / ‖S 0 0‖ ^ 2 : ℝ) : ℂ) = (τ 0 / S 0 0) * star (τ 0 / S 0 0) by
        rw [mul_star_eq_norm_sq_ofReal, norm_div, div_pow],
      show ((‖τ 0‖ ^ 2 : ℝ) : ℂ) = star (τ 0) * τ 0 by rw [mul_comm, mul_star_eq_norm_sq_ofReal]]
    simp only [star_sub, star_star, star_div₀, star_pow]; ring
  have hre := congr_arg Complex.re hrhs_c
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.add_re, re_star_eq] at hre
  linarith [hlhs, show ‖τ 0‖ ^ 2 * (1 + 1 / ‖S 0 0‖ ^ 2) =
    ‖τ 0‖ ^ 2 / ‖S 0 0‖ ^ 2 + ‖τ 0‖ ^ 2 by ring]

/-- Reflection zero criterion when `S 0 0 ≠ 0`:
`(‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2) / 2 = (τ 0 ^ 2 / S 0 0).re ↔ ‖τ 0‖ = ‖τ 1‖`. -/
theorem half_norm_sq_sum_eq_re_div_refl_iff (hU : S ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hR : S 0 0 ≠ 0) (hrec : star τ ᵥ* S = τ) :
    (‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2) / 2 = (τ 0 ^ 2 / S 0 0).re ↔ ‖τ 0‖ = ‖τ 1‖ := by
  have hid := refl_modulus_identity hSymm hR hrec
  have hE := norm_sq_zero_zero_add_zero_one hSymm hU
  have hpos : 0 < ‖S 0 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hR)
  have hmul : ‖S 0 0‖ ^ 2 * (‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2 - 2 * (τ 0 ^ 2 / S 0 0).re) =
      ‖τ 1‖ ^ 2 - ‖τ 0‖ ^ 2 := by
    have h1 := congr_arg (‖S 0 0‖ ^ 2 * ·) hid; field_simp [hpos.ne'] at h1; nlinarith
  refine ⟨fun heq ↦ by nlinarith [norm_nonneg (τ 0), norm_nonneg (τ 1)], fun heq ↦ ?_⟩
  have hz : ‖S 0 0‖ ^ 2 * (‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2 - 2 * (τ 0 ^ 2 / S 0 0).re) = 0 := by
    rw [hmul, heq, sub_self]
  linarith [(mul_eq_zero.mp hz).resolve_left hpos.ne']

/-- Automatic norm equality `‖τ 0‖ = ‖τ 1‖` when `S 0 0 = 0`. -/
theorem norm_zero_eq_norm_one_of_zero_zero_eq_zero (hU : S ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hR0 : S 0 0 = 0) (hrec : star τ ᵥ* S = τ) : ‖τ 0‖ = ‖τ 1‖ := by
  have ⟨heq0, _⟩ := (star_vecMul_eq_iff_of_isSymm hSymm).mp hrec
  rw [hR0, zero_mul, zero_add] at heq0
  have hE := norm_sq_zero_zero_add_zero_one hSymm hU
  rw [hR0, norm_zero, zero_pow two_ne_zero, zero_add] at hE
  have hT1 : ‖S 0 1‖ = 1 := by nlinarith [norm_nonneg (S 0 1)]
  have hn := congr_arg norm heq0; rw [norm_mul, hT1, one_mul, norm_star] at hn; exact hn.symm

end ReciprocityInvolution

/-! ### 3. General complex Möbius punctured-circle theorem -/

section FanoMobius

/-- A Breit--Wigner / Fano M\"obius curve `μ ↦ z₀ + w / (I * (A * μ + B) - r)`. -/
noncomputable def fanoMobius (z₀ w : ℂ) (r A B μ : ℝ) : ℂ :=
  z₀ + w / (Complex.I * ((A * μ + B : ℝ) : ℂ) - (r : ℂ))

lemma fanoMobius_def (z₀ w : ℂ) (r A B μ : ℝ) :
    fanoMobius z₀ w r A B μ = z₀ + w / (Complex.I * ((A * μ + B : ℝ) : ℂ) - (r : ℂ)) := by rfl

/-- Non-vanishing of `I * (A * μ + B) - r` for `0 < r`. -/
lemma fanoMobius_denom_ne_zero {r : ℝ} (hr : 0 < r) (A B μ : ℝ) :
    Complex.I * ((A * μ + B : ℝ) : ℂ) - (r : ℂ) ≠ 0 := by
  intro h; have hre := congr_arg Complex.re h
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_self, zero_sub, Complex.zero_re] at hre; linarith

/-- Continuity of `fanoMobius z₀ w r A B` for `0 < r`. -/
lemma continuous_fanoMobius (z₀ w : ℂ) {r : ℝ} (hr : 0 < r) (A B : ℝ) :
    Continuous (fanoMobius z₀ w r A B) := by
  unfold fanoMobius
  refine continuous_const.add (continuous_const.div ?_ (fanoMobius_denom_ne_zero hr A B))
  exact (continuous_const.mul (Complex.continuous_ofReal.comp
    ((continuous_const.mul continuous_id).add continuous_const))).sub continuous_const

private lemma norm_two_mul_ofReal {r : ℝ} (hr : 0 < r) : ‖(2 : ℂ) * (r : ℂ)‖ = 2 * r := by
  rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hr.le]

private lemma norm_two_r_add_eq_norm_iff {r : ℝ} (hr : 0 < r) (u : ℂ) :
    ‖2 * (r : ℂ) + u‖ = ‖u‖ ↔ u.re = -r := by
  have hsq : ‖2 * (r : ℂ) + u‖ = ‖u‖ ↔ Complex.normSq (2 * (r : ℂ) + u) = Complex.normSq u := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith [norm_nonneg (2 * (r : ℂ) + u), norm_nonneg u]⟩
  rw [hsq]; simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
  constructor <;> intro h <;> nlinarith

/-- Every point `fanoMobius z₀ w r A B μ` lies on
`Metric.sphere (z₀ - w / (2 * r)) (‖w‖ / (2 * r))`. -/
lemma fanoMobius_mem_sphere (z₀ w : ℂ) {r : ℝ} (hr : 0 < r) (A B μ : ℝ) :
    fanoMobius z₀ w r A B μ ∈ Metric.sphere (z₀ - w / (2 * (r : ℂ))) (‖w‖ / (2 * r)) := by
  rw [Metric.mem_sphere, Complex.dist_eq, fanoMobius_def]
  set d : ℂ := Complex.I * ((A * μ + B : ℝ) : ℂ) - (r : ℂ)
  have hd : d ≠ 0 := fanoMobius_denom_ne_zero hr A B μ
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [show z₀ + w / d - (z₀ - w / (2 * (r : ℂ))) = w * (2 * (r : ℂ) + d) / (2 * (r : ℂ) * d) by
      field_simp [hd, hrc]; ring,
    norm_div, norm_mul, norm_mul, norm_two_mul_ofReal hr,
    (norm_two_r_add_eq_norm_iff hr d).mpr (by
      simp only [d, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring)]
  field_simp [norm_ne_zero_iff.mpr hd, hr.ne']

/-- Punctured-circle theorem: for `0 < r`, `w ≠ 0`, and `A ≠ 0`, the range of
`fanoMobius z₀ w r A B` is `Metric.sphere (z₀ - w / (2 * r)) (‖w‖ / (2 * r)) \ {z₀}`. -/
theorem range_fanoMobius_eq_sphere_sdiff (z₀ : ℂ) {w : ℂ} {r A : ℝ}
    (hr : 0 < r) (hw : w ≠ 0) (hA : A ≠ 0) (B : ℝ) :
    Set.range (fanoMobius z₀ w r A B) =
      Metric.sphere (z₀ - w / (2 * (r : ℂ))) (‖w‖ / (2 * r)) \ {z₀} := by
  ext z; constructor
  · rintro ⟨μ, rfl⟩
    exact ⟨fanoMobius_mem_sphere z₀ w hr A B μ, by
      rw [Set.mem_singleton_iff, fanoMobius_def, add_eq_left]
      exact div_ne_zero hw (fanoMobius_denom_ne_zero hr A B μ)⟩
  · rintro ⟨hsph, hne⟩
    rw [Set.mem_singleton_iff] at hne; rw [Metric.mem_sphere, Complex.dist_eq] at hsph
    set u : ℂ := w / (z - z₀); have hzz : z - z₀ ≠ 0 := sub_ne_zero.mpr hne
    have hu : u ≠ 0 := div_ne_zero hw hzz
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hz : z = z₀ + w / u := by simp only [u]; field_simp [hw, hzz]; ring
    rw [show z - (z₀ - w / (2 * (r : ℂ))) = w * (2 * (r : ℂ) + u) / (2 * (r : ℂ) * u) by
        rw [hz]; field_simp [hu, hrc]; ring,
      norm_div, norm_mul, norm_mul, norm_two_mul_ofReal hr] at hsph
    have hure : u.re = -r := (norm_two_r_add_eq_norm_iff hr u).mp (by
      field_simp [norm_ne_zero_iff.mpr hw, norm_ne_zero_iff.mpr hu, hr.ne'] at hsph; exact hsph)
    refine ⟨(u.im - B) / A, ?_⟩; rw [fanoMobius_def, hz]; congr 2; apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, hure]; ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]; field_simp [hA]; ring

/-- The puncture point `z₀` lies on the M\"obius circle of `fanoMobius z₀ w r`. -/
lemma mem_sphere_fanoMobius_puncture (z₀ w : ℂ) {r : ℝ} (hr : 0 < r) :
    z₀ ∈ Metric.sphere (z₀ - w / (2 * (r : ℂ))) (‖w‖ / (2 * r)) := by
  rw [Metric.mem_sphere, Complex.dist_eq, sub_sub_cancel]
  rw [norm_div, norm_two_mul_ofReal hr]

/-- Criterion for `0` to lie on the M\"obius circle when `z₀ ≠ 0`. -/
theorem zero_mem_sphere_fanoMobius_iff {z₀ w : ℂ} {r : ℝ} (hr : 0 < r) (hz₀ : z₀ ≠ 0) :
    (0 : ℂ) ∈ Metric.sphere (z₀ - w / (2 * (r : ℂ))) (‖w‖ / (2 * r)) ↔ (w / z₀).re = r := by
  rw [Metric.mem_sphere, Complex.dist_eq, zero_sub, norm_neg]
  set u : ℂ := w / z₀; have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [show z₀ - w / (2 * (r : ℂ)) = z₀ * (2 * (r : ℂ) + (-u)) / (2 * (r : ℂ)) by
      simp only [u]; field_simp [hz₀, hrc]; ring,
    norm_div, norm_mul, norm_two_mul_ofReal hr, show ‖w‖ = ‖z₀‖ * ‖-u‖ by
      simp only [u, norm_neg, norm_div]; field_simp [norm_ne_zero_iff.mpr hz₀]]
  have hiff : ‖z₀‖ * ‖2 * (r : ℂ) + (-u)‖ / (2 * r) = ‖z₀‖ * ‖-u‖ / (2 * r) ↔
      ‖2 * (r : ℂ) + (-u)‖ = ‖-u‖ :=
    ⟨fun h ↦ by have := congr_arg (· * (2 * r)) h; field_simp [hr.ne'] at this; exact this,
      fun h ↦ by rw [h]⟩
  rw [hiff, norm_two_r_add_eq_norm_iff hr (-u), Complex.neg_re, neg_inj]

/-- Exact zero characterization for `fanoMobius z₀ w r A B μ = 0`. -/
theorem fanoMobius_eq_zero_iff {z₀ w : ℂ} {r A : ℝ} (hr : 0 < r) (hw : w ≠ 0) (hA : A ≠ 0)
    (B μ : ℝ) : fanoMobius z₀ w r A B μ = 0 ↔
      z₀ ≠ 0 ∧ (w / z₀).re = r ∧ μ = (-(w / z₀).im - B) / A := by
  rw [fanoMobius_def]; have hd := fanoMobius_denom_ne_zero hr A B μ; constructor
  · intro h
    have hz₀ : z₀ ≠ 0 := fun hz ↦ by rw [hz, zero_add] at h; exact div_ne_zero hw hd h
    have hmul : Complex.I * ((A * μ + B : ℝ) : ℂ) - (r : ℂ) = -(w / z₀) := by
      field_simp [hd, hz₀] at h ⊢; linear_combination h
    have hre := congr_arg Complex.re hmul; have him := congr_arg Complex.im hmul
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im] at hre him
    exact ⟨hz₀, by linarith, by field_simp [hA]; linarith⟩
  · rintro ⟨_hz₀, hre, hμ⟩
    have hmul : Complex.I * ((A * μ + B : ℝ) : ℂ) - (r : ℂ) = -(w / z₀) := by
      apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.neg_re, Complex.neg_im]
      · linarith
      · rw [hμ]; field_simp [hA]; ring
    rw [hmul, div_neg, div_div_cancel₀ hw, add_neg_cancel]

/-- Existence of a real zero of `fanoMobius z₀ w r A B`. -/
theorem exists_fanoMobius_eq_zero_iff {z₀ w : ℂ} {r A : ℝ} (hr : 0 < r) (hw : w ≠ 0) (hA : A ≠ 0)
    (B : ℝ) : (∃ μ : ℝ, fanoMobius z₀ w r A B μ = 0) ↔ z₀ ≠ 0 ∧ (w / z₀).re = r :=
  ⟨fun ⟨μ, hμ⟩ ↦ let ⟨hz₀, hre, _⟩ := (fanoMobius_eq_zero_iff hr hw hA B μ).mp hμ; ⟨hz₀, hre⟩,
   fun ⟨hz₀, hre⟩ ↦
     ⟨(-(w / z₀).im - B) / A, (fanoMobius_eq_zero_iff hr hw hA B _).mpr ⟨hz₀, hre, rfl⟩⟩⟩

/-- Uniqueness of the real zero of `fanoMobius z₀ w r A B`. -/
theorem existsUnique_fanoMobius_eq_zero {z₀ w : ℂ} {r A : ℝ} (hr : 0 < r) (hw : w ≠ 0)
    (hA : A ≠ 0) (hz₀ : z₀ ≠ 0) (hre : (w / z₀).re = r) (B : ℝ) :
    ∃! μ : ℝ, fanoMobius z₀ w r A B μ = 0 :=
  ⟨(-(w / z₀).im - B) / A, (fanoMobius_eq_zero_iff hr hw hA B _).mpr ⟨hz₀, hre, rfl⟩,
    fun μ hμ ↦ ((fanoMobius_eq_zero_iff hr hw hA B μ).mp hμ).2.2⟩

end FanoMobius

/-! ### 4. Rank-one Fano / Breit--Wigner `2 × 2` scattering matrix family -/

section FanoScatteringFamily

/-- Resonance denominator `I * (A * μ + B) - (‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2) / 2`. -/
noncomputable def fanoResonanceDenom (τ : Fin 2 → ℂ) (A B μ : ℝ) : ℂ :=
  Complex.I * ((A * μ + B : ℝ) : ℂ) - (((‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2) / 2 : ℝ) : ℂ)

lemma fanoResonanceDenom_def (τ : Fin 2 → ℂ) (A B μ : ℝ) : fanoResonanceDenom τ A B μ =
    Complex.I * ((A * μ + B : ℝ) : ℂ) - (((‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2) / 2 : ℝ) : ℂ) := by rfl

private lemma half_norm_sq_sum_pos {τ : Fin 2 → ℂ} (hτ : τ ≠ 0) :
    0 < (‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2) / 2 := by
  have hne : τ 0 ≠ 0 ∨ τ 1 ≠ 0 := by
    by_contra h; push Not at h; exact hτ (by ext i; fin_cases i <;> [exact h.1; exact h.2])
  rcases hne with h0 | h1
  · linarith [sq_pos_of_pos (norm_pos_iff.mpr h0), sq_nonneg ‖τ 1‖]
  · linarith [sq_nonneg ‖τ 0‖, sq_pos_of_pos (norm_pos_iff.mpr h1)]

private lemma two_mul_half_norm_sq (τ : Fin 2 → ℂ) :
    2 * ((‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2) / 2) = ‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2 := by ring

private lemma two_mul_half_norm_sq_complex (τ : Fin 2 → ℂ) :
    2 * (((‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2) / 2 : ℝ) : ℂ) = ((‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2 : ℝ) : ℂ) := by
  exact_mod_cast two_mul_half_norm_sq τ

/-- Non-vanishing of `fanoResonanceDenom τ A B μ` whenever `τ ≠ 0`. -/
lemma fanoResonanceDenom_ne_zero {τ : Fin 2 → ℂ} (hτ : τ ≠ 0) (A B μ : ℝ) :
    fanoResonanceDenom τ A B μ ≠ 0 := fanoMobius_denom_ne_zero (half_norm_sq_sum_pos hτ) A B μ

/-- Rank-one Fano / Breit--Wigner `2 × 2` scattering matrix family. -/
noncomputable def fanoScatteringMatrix (S₀ : Matrix (Fin 2) (Fin 2) ℂ) (τ : Fin 2 → ℂ)
    (A B μ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  S₀ + (fanoResonanceDenom τ A B μ)⁻¹ • Matrix.vecMulVec τ τ

lemma fanoScatteringMatrix_def (S₀ : Matrix (Fin 2) (Fin 2) ℂ) (τ : Fin 2 → ℂ) (A B μ : ℝ) :
    fanoScatteringMatrix S₀ τ A B μ =
      S₀ + (fanoResonanceDenom τ A B μ)⁻¹ • Matrix.vecMulVec τ τ := by rfl

/-- Parameter value `(-(τ 0 * τ 1 / S₀ 0 1).im - B) / A` where transmission vanishes. -/
noncomputable def fanoTransZeroParam (S₀ : Matrix (Fin 2) (Fin 2) ℂ) (τ : Fin 2 → ℂ)
    (A B : ℝ) : ℝ := (-(τ 0 * τ 1 / S₀ 0 1).im - B) / A

lemma fanoTransZeroParam_def (S₀ : Matrix (Fin 2) (Fin 2) ℂ) (τ : Fin 2 → ℂ) (A B : ℝ) :
    fanoTransZeroParam S₀ τ A B = (-(τ 0 * τ 1 / S₀ 0 1).im - B) / A := by rfl

/-- Entry formula expressing `fanoScatteringMatrix S₀ τ A B μ i j` via `fanoMobius`. -/
lemma fanoScatteringMatrix_apply (S₀ : Matrix (Fin 2) (Fin 2) ℂ) (τ : Fin 2 → ℂ)
    (A B μ : ℝ) (i j : Fin 2) : fanoScatteringMatrix S₀ τ A B μ i j =
      fanoMobius (S₀ i j) (τ i * τ j) ((‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2) / 2) A B μ := by
  simp only [fanoScatteringMatrix_def, fanoMobius_def, fanoResonanceDenom_def,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, div_eq_inv_mul]

section EntrySimp
variable (S₀ : Matrix (Fin 2) (Fin 2) ℂ) (τ : Fin 2 → ℂ) (A B μ : ℝ)
@[simp] lemma fanoScatteringMatrix_zero_zero : fanoScatteringMatrix S₀ τ A B μ 0 0 =
    fanoMobius (S₀ 0 0) (τ 0 ^ 2) ((‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2) / 2) A B μ := by
  rw [fanoScatteringMatrix_apply, ← sq (τ 0)]

@[simp] lemma fanoScatteringMatrix_zero_one : fanoScatteringMatrix S₀ τ A B μ 0 1 =
    fanoMobius (S₀ 0 1) (τ 0 * τ 1) ((‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2) / 2) A B μ :=
  fanoScatteringMatrix_apply S₀ τ A B μ 0 1

@[simp] lemma fanoScatteringMatrix_one_zero : fanoScatteringMatrix S₀ τ A B μ 1 0 =
    fanoMobius (S₀ 1 0) (τ 1 * τ 0) ((‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2) / 2) A B μ :=
  fanoScatteringMatrix_apply S₀ τ A B μ 1 0

@[simp] lemma fanoScatteringMatrix_one_one : fanoScatteringMatrix S₀ τ A B μ 1 1 =
    fanoMobius (S₀ 1 1) (τ 1 ^ 2) ((‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2) / 2) A B μ := by
  rw [fanoScatteringMatrix_apply, ← sq (τ 1)]
end EntrySimp

section FamilyTheorems
variable {S₀ : Matrix (Fin 2) (Fin 2) ℂ} {τ : Fin 2 → ℂ}

/-- Symmetry preservation of `fanoScatteringMatrix`. -/
theorem isSymm_fanoScatteringMatrix (hSymm : S₀.IsSymm) (τ : Fin 2 → ℂ) (A B μ : ℝ) :
    (fanoScatteringMatrix S₀ τ A B μ).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, fanoScatteringMatrix_apply, hSymm.apply j i, mul_comm]

/-- Continuity of each entry `μ ↦ fanoScatteringMatrix S₀ τ A B μ i j` when `τ ≠ 0`. -/
lemma continuous_fanoScatteringMatrix_entry (S₀ : Matrix (Fin 2) (Fin 2) ℂ) (hτ : τ ≠ 0)
    (A B : ℝ) (i j : Fin 2) : Continuous (fun μ ↦ fanoScatteringMatrix S₀ τ A B μ i j) := by
  simpa only [fanoScatteringMatrix_apply] using
    continuous_fanoMobius (S₀ i j) (τ i * τ j) (half_norm_sq_sum_pos hτ) A B

/-- The puncture `S₀ 0 1` lies on the asymptotic Fano transmission circle. -/
lemma mem_sphere_fanoScatteringMatrix_zero_one_puncture (S₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (hτ : τ ≠ 0) :
    S₀ 0 1 ∈ Metric.sphere (S₀ 0 1 - τ 0 * τ 1 / ((‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2 : ℝ) : ℂ))
      (‖τ 0 * τ 1‖ / (‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2)) := by
  simpa only [two_mul_half_norm_sq, two_mul_half_norm_sq_complex] using
    mem_sphere_fanoMobius_puncture (S₀ 0 1) (τ 0 * τ 1) (half_norm_sq_sum_pos hτ)

/-- Asymptotic transmission circle theorem. -/
theorem range_fanoScatteringMatrix_zero_one {A : ℝ} (hSymm : S₀.IsSymm) (hT0 : S₀ 0 1 ≠ 0)
    (hτ : τ ≠ 0) (hrec : star τ ᵥ* S₀ = τ) (hA : A ≠ 0) (B : ℝ) :
    Set.range (fun μ ↦ fanoScatteringMatrix S₀ τ A B μ 0 1) =
      Metric.sphere (S₀ 0 1 - τ 0 * τ 1 / ((‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2 : ℝ) : ℂ))
        (‖τ 0 * τ 1‖ / (‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2)) \ {S₀ 0 1} := by
  have hw := mul_ne_zero (fanoCoupling_zero_ne_zero hSymm hT0 hτ hrec)
    (fanoCoupling_one_ne_zero hSymm hT0 hτ hrec)
  have h1 : (fun μ ↦ fanoScatteringMatrix S₀ τ A B μ 0 1) =
      fanoMobius (S₀ 0 1) (τ 0 * τ 1) ((‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2) / 2) A B :=
    funext fun μ ↦ fanoScatteringMatrix_zero_one S₀ τ A B μ
  rw [h1, range_fanoMobius_eq_sphere_sdiff (S₀ 0 1) (half_norm_sq_sum_pos hτ) hw hA B,
    two_mul_half_norm_sq, two_mul_half_norm_sq_complex]

/-- Positivity of the asymptotic Fano transmission circle radius. -/
lemma fanoScatteringMatrix_zero_one_radius_pos (hSymm : S₀.IsSymm) (hT0 : S₀ 0 1 ≠ 0)
    (hτ : τ ≠ 0) (hrec : star τ ᵥ* S₀ = τ) : 0 < ‖τ 0 * τ 1‖ / (‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2) :=
  div_pos (norm_pos_iff.mpr (mul_ne_zero (fanoCoupling_zero_ne_zero hSymm hT0 hτ hrec)
    (fanoCoupling_one_ne_zero hSymm hT0 hτ hrec))) (by linarith [half_norm_sq_sum_pos hτ])

section ReciprocalUnitary
variable (hSymm : S₀.IsSymm) (hU : S₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ)
variable (hτ : τ ≠ 0) (hrec : star τ ᵥ* S₀ = τ)
include hSymm hU hτ hrec

/-- Unitarity of `fanoScatteringMatrix` for every `μ : ℝ` when `S₀` is symmetric unitary,
`τ ≠ 0`, and `star τ ᵥ* S₀ = τ`. -/
theorem fanoScatteringMatrix_mem_unitaryGroup (A B μ : ℝ) :
    fanoScatteringMatrix S₀ τ A B μ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff,
    star_eq_map_star_of_isSymm (isSymm_fanoScatteringMatrix hSymm τ A B μ)]
  set d := fanoResonanceDenom τ A B μ; have hd : d ≠ 0 := fanoResonanceDenom_ne_zero hτ A B μ
  have hS0_star : S₀ * Matrix.vecMulVec (star τ) (star τ) = Matrix.vecMulVec τ (star τ) := by
    ext i j; have hi := congr_fun hrec i
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.star_apply] at hi
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Fin.sum_univ_two]
    rw [← hSymm.apply i 0, ← hSymm.apply i 1]; linear_combination hi * star (τ j)
  have hstar_S0 : Matrix.vecMulVec τ τ * S₀.map star = Matrix.vecMulVec τ (star τ) := by
    ext i j; have hj := congr_arg star (congr_fun hrec j)
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.star_apply, star_add, star_mul',
      star_star] at hj
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.map_apply, Pi.star_apply,
      Fin.sum_univ_two]; linear_combination τ i * hj
  have hrank : Matrix.vecMulVec τ τ * Matrix.vecMulVec (star τ) (star τ) =
      ((‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec τ (star τ) := by
    ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.star_apply,
      Fin.sum_univ_two, smul_eq_mul, Complex.ofReal_add]
    rw [← mul_star_eq_norm_sq_ofReal (τ 0), ← mul_star_eq_norm_sq_ofReal (τ 1)]; ring
  have hSmap : (fanoScatteringMatrix S₀ τ A B μ).map star =
      S₀.map star + (star d)⁻¹ • Matrix.vecMulVec (star τ) (star τ) := by
    ext i j; simp only [d, fanoScatteringMatrix_def, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, star_add, star_mul',
      star_inv₀]
  have hcoeff : (star d)⁻¹ + d⁻¹ + d⁻¹ * (star d)⁻¹ * ((‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2 : ℝ) : ℂ) = 0 := by
    field_simp [hd, star_ne_zero.mpr hd]
    simp only [d, fanoResonanceDenom_def, star_sub, star_mul', star_ofReal_eq, Complex.star_def,
      Complex.conj_I]; push_cast; ring
  rw [hSmap, fanoScatteringMatrix_def]; change (S₀ + d⁻¹ • Matrix.vecMulVec τ τ) * _ = 1
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_add,
    smul_smul, mul_star_map_eq_one_of_isSymm_unitary hSymm hU, hS0_star, hstar_S0, hrank]
  rw [← add_assoc, add_assoc 1, ← add_smul, add_assoc 1, ← add_smul,
    show d⁻¹ + (star d)⁻¹ + (star d)⁻¹ * (d⁻¹ * ((‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2 : ℝ) : ℂ)) = 0 by
      linear_combination hcoeff, zero_smul, add_zero]

/-- The origin `0` lies on the asymptotic Fano transmission circle. -/
theorem zero_mem_sphere_fanoScatteringMatrix_zero_one (hT0 : S₀ 0 1 ≠ 0) :
    (0 : ℂ) ∈ Metric.sphere (S₀ 0 1 - τ 0 * τ 1 / ((‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2 : ℝ) : ℂ))
      (‖τ 0 * τ 1‖ / (‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2)) := by
  simpa only [two_mul_half_norm_sq, two_mul_half_norm_sq_complex] using
    (zero_mem_sphere_fanoMobius_iff (half_norm_sq_sum_pos hτ) hT0).mpr
      (half_norm_sq_sum_eq_re_div_trans hSymm hU hT0 hrec).symm

/-- Unique real zero of the Fano transmission amplitude. -/
theorem fanoScatteringMatrix_zero_one_eq_zero_iff {A : ℝ} (hT0 : S₀ 0 1 ≠ 0) (hA : A ≠ 0)
    (B μ : ℝ) : fanoScatteringMatrix S₀ τ A B μ 0 1 = 0 ↔ μ = fanoTransZeroParam S₀ τ A B := by
  have hw := mul_ne_zero (fanoCoupling_zero_ne_zero hSymm hT0 hτ hrec)
    (fanoCoupling_one_ne_zero hSymm hT0 hτ hrec)
  rw [fanoScatteringMatrix_zero_one,
    fanoMobius_eq_zero_iff (half_norm_sq_sum_pos hτ) hw hA B μ, fanoTransZeroParam_def]
  have hre := (half_norm_sq_sum_eq_re_div_trans hSymm hU hT0 hrec).symm; tauto

/-- Unit port-`0` reflection modulus at `fanoTransZeroParam S₀ τ A B`. -/
theorem norm_fanoScatteringMatrix_zero_zero_at_transZero {A : ℝ} (hT0 : S₀ 0 1 ≠ 0) (hA : A ≠ 0)
    (B : ℝ) : ‖fanoScatteringMatrix S₀ τ A B (fanoTransZeroParam S₀ τ A B) 0 0‖ = 1 :=
  norm_zero_zero_eq_one_of_zero_one_eq_zero (isSymm_fanoScatteringMatrix hSymm τ A B _)
    (fanoScatteringMatrix_mem_unitaryGroup hSymm hU hτ hrec A B _)
    ((fanoScatteringMatrix_zero_one_eq_zero_iff hSymm hU hτ hrec hT0 hA B _).mpr rfl)

/-- Unit port-`1` reflection modulus at `fanoTransZeroParam S₀ τ A B`. -/
theorem norm_fanoScatteringMatrix_one_one_at_transZero {A : ℝ} (hT0 : S₀ 0 1 ≠ 0) (hA : A ≠ 0)
    (B : ℝ) : ‖fanoScatteringMatrix S₀ τ A B (fanoTransZeroParam S₀ τ A B) 1 1‖ = 1 :=
  norm_one_one_eq_one_of_zero_one_eq_zero (isSymm_fanoScatteringMatrix hSymm τ A B _)
    (fanoScatteringMatrix_mem_unitaryGroup hSymm hU hτ hrec A B _)
    ((fanoScatteringMatrix_zero_one_eq_zero_iff hSymm hU hτ hrec hT0 hA B _).mpr rfl)

/-- Unconditional reflection circle criterion: the reflection circle passes through `0` iff
`‖τ 0‖ = ‖τ 1‖`. -/
theorem zero_mem_closure_sphere_fanoRefl_iff :
    (0 : ℂ) ∈ Metric.sphere (S₀ 0 0 - τ 0 ^ 2 / ((‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2 : ℝ) : ℂ))
      (‖τ 0 ^ 2‖ / (‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2)) ↔ ‖τ 0‖ = ‖τ 1‖ := by
  by_cases hR : S₀ 0 0 = 0
  · refine ⟨fun _ ↦ norm_zero_eq_norm_one_of_zero_zero_eq_zero hSymm hU hR hrec, fun _ ↦ ?_⟩
    rw [hR, Metric.mem_sphere, Complex.dist_eq, zero_sub, zero_sub, neg_neg, norm_div,
      Complex.norm_real, Real.norm_of_nonneg (by linarith [half_norm_sq_sum_pos hτ])]
  · have h := zero_mem_sphere_fanoMobius_iff (z₀ := S₀ 0 0) (w := τ 0 ^ 2)
      (half_norm_sq_sum_pos hτ) hR
    rw [two_mul_half_norm_sq, two_mul_half_norm_sq_complex] at h
    rw [h, eq_comm]; exact half_norm_sq_sum_eq_re_div_refl_iff hSymm hU hR hrec

/-- Exact reflection zero criterion: reflection vanishes for some `μ : ℝ` iff `S₀ 0 0 ≠ 0` and
`‖τ 0‖ = ‖τ 1‖`. -/
theorem exists_fanoScatteringMatrix_zero_zero_eq_zero_iff {A : ℝ} (hT0 : S₀ 0 1 ≠ 0) (hA : A ≠ 0)
    (B : ℝ) : (∃ μ : ℝ, fanoScatteringMatrix S₀ τ A B μ 0 0 = 0) ↔ S₀ 0 0 ≠ 0 ∧ ‖τ 0‖ = ‖τ 1‖ := by
  have hw := pow_ne_zero 2 (fanoCoupling_zero_ne_zero hSymm hT0 hτ hrec)
  simp_rw [fanoScatteringMatrix_zero_zero]
  rw [exists_fanoMobius_eq_zero_iff (half_norm_sq_sum_pos hτ) hw hA B]
  exact ⟨fun ⟨hR, hre⟩ ↦ ⟨hR, (half_norm_sq_sum_eq_re_div_refl_iff hSymm hU hR hrec).mp hre.symm⟩,
    fun ⟨hR, hn⟩ ↦ ⟨hR, ((half_norm_sq_sum_eq_re_div_refl_iff hSymm hU hR hrec).mpr hn).symm⟩⟩

/-- Uniform positive lower bound on `‖fanoScatteringMatrix S₀ τ A B μ 0 0‖` when `‖τ 0‖ ≠ ‖τ 1‖`. -/
theorem exists_pos_le_norm_fanoScatteringMatrix_zero_zero (hne : ‖τ 0‖ ≠ ‖τ 1‖) (A B : ℝ) :
    ∃ δ > 0, ∀ μ : ℝ, δ ≤ ‖fanoScatteringMatrix S₀ τ A B μ 0 0‖ := by
  set c : ℂ := S₀ 0 0 - τ 0 ^ 2 / ((‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2 : ℝ) : ℂ)
  set ρ : ℝ := ‖τ 0 ^ 2‖ / (‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2)
  have hnot : ‖c‖ ≠ ρ := by
    have h : (0 : ℂ) ∉ Metric.sphere c ρ := fun h ↦
      hne ((zero_mem_closure_sphere_fanoRefl_iff hSymm hU hτ hrec).mp h)
    rwa [Metric.mem_sphere, Complex.dist_eq, zero_sub, norm_neg] at h
  refine ⟨|‖c‖ - ρ|, abs_pos.mpr (sub_ne_zero.mpr hnot), fun μ ↦ ?_⟩
  have hmem := fanoMobius_mem_sphere (S₀ 0 0) (τ 0 ^ 2) (half_norm_sq_sum_pos hτ) A B μ
  rw [← fanoScatteringMatrix_zero_zero, two_mul_half_norm_sq, two_mul_half_norm_sq_complex,
    Metric.mem_sphere, Complex.dist_eq] at hmem
  have htri := abs_norm_sub_norm_le c (c - fanoScatteringMatrix S₀ τ A B μ 0 0)
  rw [sub_sub_cancel, norm_sub_rev c] at htri
  change ‖fanoScatteringMatrix S₀ τ A B μ 0 0 - c‖ = ρ at hmem; rwa [hmem] at htri

end ReciprocalUnitary
end FamilyTheorems
end FanoScatteringFamily

/-! ### 5. Exact zero transmission persistence theorem -/

section ExactZeroPersistence

/-- Open positive `±π/4` sector rotated by angle `η : ℝ`. -/
def fanoSectorPos (η : ℝ) : Set ℂ :=
  {z : ℂ | |(Complex.exp (-(η : ℂ) * Complex.I) * z).im| <
    (Complex.exp (-(η : ℂ) * Complex.I) * z).re}

lemma fanoSectorPos_def (η : ℝ) : fanoSectorPos η = {z : ℂ |
    |(Complex.exp (-(η : ℂ) * Complex.I) * z).im| <
      (Complex.exp (-(η : ℂ) * Complex.I) * z).re} := by rfl

@[simp, grind =] lemma mem_fanoSectorPos_iff (η : ℝ) (z : ℂ) : z ∈ fanoSectorPos η ↔
    |(Complex.exp (-(η : ℂ) * Complex.I) * z).im| <
      (Complex.exp (-(η : ℂ) * Complex.I) * z).re := Iff.rfl

/-- Open negative `±π/4` sector rotated by angle `η : ℝ`. -/
def fanoSectorNeg (η : ℝ) : Set ℂ :=
  {z : ℂ | |(Complex.exp (-(η : ℂ) * Complex.I) * z).im| <
    -(Complex.exp (-(η : ℂ) * Complex.I) * z).re}

lemma fanoSectorNeg_def (η : ℝ) : fanoSectorNeg η = {z : ℂ |
    |(Complex.exp (-(η : ℂ) * Complex.I) * z).im| <
      -(Complex.exp (-(η : ℂ) * Complex.I) * z).re} := by rfl

@[simp, grind =] lemma mem_fanoSectorNeg_iff (η : ℝ) (z : ℂ) : z ∈ fanoSectorNeg η ↔
    |(Complex.exp (-(η : ℂ) * Complex.I) * z).im| <
      -(Complex.exp (-(η : ℂ) * Complex.I) * z).re := Iff.rfl

private lemma refl_eq_of_trans_on_ray {S : Matrix (Fin 2) (Fin 2) ℂ}
    (hSymm : S.IsSymm) (hU : S ∈ Matrix.unitaryGroup (Fin 2) ℂ) {t θ : ℝ} (ht : t ≠ 0)
    (hT : S 0 1 = (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :
    S 0 0 = -(Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) * star (S 1 1)) := by
  have hst : star (S 0 1) = (t : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [hT, star_mul', star_ofReal_eq, Complex.star_def, ← Complex.exp_conj]; simp [mul_comm]
  have hne : star (S 0 1) ≠ 0 := by
    rw [hst]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) (Complex.exp_ne_zero _)
  rw [show S 0 0 = -(S 0 1 / star (S 0 1) * star (S 1 1)) by
      field_simp [hne]; linear_combination zero_zero_mul_star_zero_one_add hSymm hU,
    show S 0 1 / star (S 0 1) = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) by
      rw [hst, hT, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ht), ← Complex.exp_sub]
      congr 1; push_cast; ring]

/-- Exact ray-crossing phase identity along the negative boundary ray `η - π / 4`. -/
theorem refl_eq_I_mul_of_trans_on_neg_ray {S : Matrix (Fin 2) (Fin 2) ℂ}
    (hSymm : S.IsSymm) (hU : S ∈ Matrix.unitaryGroup (Fin 2) ℂ) {t η : ℝ} (ht : t ≠ 0)
    (hT : S 0 1 = (t : ℂ) * Complex.exp (((η - Real.pi / 4 : ℝ) : ℂ) * Complex.I)) :
    S 0 0 = Complex.I * Complex.exp (((2 * η : ℝ) : ℂ) * Complex.I) * star (S 1 1) := by
  rw [refl_eq_of_trans_on_ray hSymm hU ht hT,
    show ((2 * (η - Real.pi / 4) : ℝ) : ℂ) * Complex.I =
      ((2 * η : ℝ) : ℂ) * Complex.I + -((Real.pi / 2 : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]; ring

/-- Exact ray-crossing phase identity along the positive boundary ray `η + π / 4`. -/
theorem refl_eq_neg_I_mul_of_trans_on_pos_ray {S : Matrix (Fin 2) (Fin 2) ℂ}
    (hSymm : S.IsSymm) (hU : S ∈ Matrix.unitaryGroup (Fin 2) ℂ) {t η : ℝ} (ht : t ≠ 0)
    (hT : S 0 1 = (t : ℂ) * Complex.exp (((η + Real.pi / 4 : ℝ) : ℂ) * Complex.I)) :
    S 0 0 = -(Complex.I * Complex.exp (((2 * η : ℝ) : ℂ) * Complex.I) * star (S 1 1)) := by
  rw [refl_eq_of_trans_on_ray hSymm hU ht hT,
    show ((2 * (η + Real.pi / 4) : ℝ) : ℂ) * Complex.I =
      ((2 * η : ℝ) : ℂ) * Complex.I + (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_div_two_mul_I]; ring

private lemma eq_ray_of_rotated_sign {η s : ℝ} {z : ℂ} (hs : s = 1 ∨ s = -1)
    (h : (Complex.exp (-(η : ℂ) * Complex.I) * z).im =
      s * (Complex.exp (-(η : ℂ) * Complex.I) * z).re) :
    ∃ t : ℝ, z = (t : ℂ) * Complex.exp (((η + s * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
  set w := Complex.exp (-(η : ℂ) * Complex.I) * z; set a : ℝ := w.re; refine ⟨Real.sqrt 2 * a, ?_⟩
  have h4 : Complex.exp (((s * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + (s : ℂ) * Complex.I) := by
    rcases hs with rfl | rfl
    · rw [one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; ring
    · rw [neg_one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; ring
  rw [show z = Complex.exp ((η : ℂ) * Complex.I) * w by
      simp only [w, ← mul_assoc, ← Complex.exp_add]
      rw [show (η : ℂ) * Complex.I + -(η : ℂ) * Complex.I = 0 by ring, Complex.exp_zero, one_mul],
    show w = (a : ℂ) * (1 + (s : ℂ) * Complex.I) by apply Complex.ext <;> simp [a, h, mul_comm],
    show ((η + s * (Real.pi / 4) : ℝ) : ℂ) * Complex.I =
      (η : ℂ) * Complex.I + ((s * (Real.pi / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, h4]
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  push_cast; linear_combination -(a : ℂ) * Complex.exp ((η : ℂ) * Complex.I) *
    (1 + (s : ℂ) * Complex.I) / 2 * hsq

private lemma fanoScatteringMatrix_zero_one_linear_approx {S₀ : Matrix (Fin 2) (Fin 2) ℂ}
    {τ : Fin 2 → ℂ} {A : ℝ} (hSymm : S₀.IsSymm) (hU : S₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hT0 : S₀ 0 1 ≠ 0) (hτ : τ ≠ 0) (hrec : star τ ᵥ* S₀ = τ) (hA : A ≠ 0) (B h : ℝ) :
    ‖fanoScatteringMatrix S₀ τ A B (fanoTransZeroParam S₀ τ A B + h) 0 1 -
        (h : ℂ) * (S₀ 0 1 * Complex.I * (A : ℂ) /
          fanoResonanceDenom τ A B (fanoTransZeroParam S₀ τ A B))‖ ≤
      (|A| * ‖S₀ 0 1 * Complex.I * (A : ℂ) /
          fanoResonanceDenom τ A B (fanoTransZeroParam S₀ τ A B)‖ /
        ((‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2) / 2)) * h ^ 2 := by
  set μ₀ := fanoTransZeroParam S₀ τ A B; set r : ℝ := (‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2) / 2
  set d₀ : ℂ := fanoResonanceDenom τ A B μ₀; set dh : ℂ := fanoResonanceDenom τ A B (μ₀ + h)
  set c₀ : ℂ := S₀ 0 1 * Complex.I * (A : ℂ) / d₀; have hr : 0 < r := half_norm_sq_sum_pos hτ
  have hd₀ : d₀ ≠ 0 := fanoResonanceDenom_ne_zero hτ A B μ₀
  have hdh : dh ≠ 0 := fanoResonanceDenom_ne_zero hτ A B (μ₀ + h)
  have hτprod : τ 0 * τ 1 = -(S₀ 0 1 * d₀) := by
    have h0 := (fanoScatteringMatrix_zero_one_eq_zero_iff hSymm hU hτ hrec hT0 hA B μ₀).mpr rfl
    rw [fanoScatteringMatrix_zero_one, fanoMobius_def] at h0
    change S₀ 0 1 + τ 0 * τ 1 / d₀ = 0 at h0; field_simp [hd₀] at h0; linear_combination h0
  rw [show fanoScatteringMatrix S₀ τ A B (μ₀ + h) 0 1 - (h : ℂ) * c₀ =
      -(Complex.I * (A : ℂ) * c₀ / dh) * ((h : ℂ) ^ 2) by
      rw [fanoScatteringMatrix_zero_one, fanoMobius_def]
      change S₀ 0 1 + τ 0 * τ 1 / dh - (h : ℂ) * c₀ = _
      rw [hτprod]; simp only [c₀]; field_simp [hd₀, hdh]
      rw [show dh = d₀ + Complex.I * (A : ℂ) * (h : ℂ) by
        simp only [dh, d₀, fanoResonanceDenom_def]; push_cast; ring]; ring,
    norm_mul, norm_neg, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hdh_ge : r ≤ ‖dh‖ := by
    have habs := Complex.abs_re_le_norm dh
    rw [show dh.re = -r by simp only [dh, r, fanoResonanceDenom_def, Complex.sub_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring,
      abs_neg, abs_of_pos hr] at habs; exact habs
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg A) (norm_nonneg c₀)) hr hdh_ge) (sq_nonneg h)

private lemma exists_zero_of_sector_crossing {a b η : ℝ} (hab : a < b)
    {S : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {r₀ r₁ : ℂ} (hr₀ : ‖r₀‖ = 1)
    (hSU : ∀ μ ∈ Set.Icc a b, (S μ).IsSymm ∧ S μ ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hcont : ContinuousOn (fun μ ↦ S μ 0 1) (Set.Icc a b))
    (hpos : S b 0 1 ∈ fanoSectorPos η) (hneg : S a 0 1 ∈ fanoSectorNeg η)
    (hr0_close : ∀ μ ∈ Set.Icc a b, ‖S μ 0 0 - r₀‖ < 1 / 4)
    (hr1_close : ∀ μ ∈ Set.Icc a b, ‖S μ 1 1 - r₁‖ < 1 / 4) :
    ∃ μ ∈ Set.Icc a b, S μ 0 1 = 0 := by
  set rot : ℂ := Complex.exp (-(η : ℂ) * Complex.I)
  have hrc : ContinuousOn (fun μ ↦ rot * S μ 0 1) (Set.Icc a b) := continuousOn_const.mul hcont
  let f₁ : ℝ → ℝ := fun μ ↦ (rot * S μ 0 1).re - (rot * S μ 0 1).im
  let f₂ : ℝ → ℝ := fun μ ↦ (rot * S μ 0 1).re + (rot * S μ 0 1).im
  have hre_c := Complex.continuous_re.comp_continuousOn hrc
  have him_c := Complex.continuous_im.comp_continuousOn hrc
  rw [mem_fanoSectorPos_iff] at hpos; rw [mem_fanoSectorNeg_iff] at hneg
  obtain ⟨μ₁, hμ₁, hμ₁_eq⟩ := intermediate_value_Icc hab.le (hre_c.sub him_c)
    (show (0 : ℝ) ∈ Set.Icc (f₁ a) (f₁ b) from
      ⟨by have := neg_abs_le (rot * S a 0 1).im; dsimp only [f₁, rot]; linarith,
       by have := le_abs_self (rot * S b 0 1).im; dsimp only [f₁, rot]; linarith⟩)
  obtain ⟨μ₂, hμ₂, hμ₂_eq⟩ := intermediate_value_Icc hab.le (hre_c.add him_c)
    (show (0 : ℝ) ∈ Set.Icc (f₂ a) (f₂ b) from
      ⟨by have := le_abs_self (rot * S a 0 1).im; dsimp only [f₂, rot]; linarith,
       by have := neg_abs_le (rot * S b 0 1).im; dsimp only [f₂, rot]; linarith⟩)
  by_cases h01 : S μ₁ 0 1 = 0; · exact ⟨μ₁, hμ₁, h01⟩
  by_cases h02 : S μ₂ 0 1 = 0; · exact ⟨μ₂, hμ₂, h02⟩
  exfalso
  obtain ⟨t₁, ht₁_eq⟩ := eq_ray_of_rotated_sign (η := η) (s := 1) (z := S μ₁ 0 1) (Or.inl rfl)
    (by simp only [Pi.sub_apply, Function.comp_apply, rot] at hμ₁_eq; linarith)
  obtain ⟨t₂, ht₂_eq⟩ := eq_ray_of_rotated_sign (η := η) (s := -1) (z := S μ₂ 0 1) (Or.inr rfl)
    (by simp only [Pi.add_apply, Function.comp_apply, rot] at hμ₂_eq; linarith)
  rw [one_mul] at ht₁_eq; rw [neg_one_mul, ← sub_eq_add_neg] at ht₂_eq
  have ht₁ : t₁ ≠ 0 := fun h ↦ h01 (by rw [ht₁_eq, h, Complex.ofReal_zero, zero_mul])
  have ht₂ : t₂ ≠ 0 := fun h ↦ h02 (by rw [ht₂_eq, h, Complex.ofReal_zero, zero_mul])
  have hp₁ := refl_eq_neg_I_mul_of_trans_on_pos_ray (hSU μ₁ hμ₁).1 (hSU μ₁ hμ₁).2 ht₁ ht₁_eq
  have hp₂ := refl_eq_I_mul_of_trans_on_neg_ray (hSU μ₂ hμ₂).1 (hSU μ₂ hμ₂).2 ht₂ ht₂_eq
  set U : ℂ := Complex.I * Complex.exp (((2 * η : ℝ) : ℂ) * Complex.I)
  have hupper : ‖S μ₁ 0 0 + S μ₂ 0 0‖ < 1 / 2 := by
    rw [show S μ₁ 0 0 + S μ₂ 0 0 = U * (star (S μ₂ 1 1) - star (S μ₁ 1 1)) by
      rw [hp₁, hp₂]; simp only [U]; ring, norm_mul,
      show ‖U‖ = 1 by simp only [U, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_exp_ofReal_mul_I], one_mul, ← star_sub, norm_star]
    have htri := norm_sub_le (S μ₂ 1 1 - r₁) (S μ₁ 1 1 - r₁)
    rw [sub_sub_sub_cancel_right] at htri; linarith [hr1_close μ₁ hμ₁, hr1_close μ₂ hμ₂]
  have hlower : 3 / 2 < ‖S μ₁ 0 0 + S μ₂ 0 0‖ := by
    have h1 := norm_sub_le (S μ₁ 0 0 + S μ₂ 0 0) ((S μ₁ 0 0 - r₀) + (S μ₂ 0 0 - r₀))
    have h3 := norm_add_le (S μ₁ 0 0 - r₀) (S μ₂ 0 0 - r₀)
    rw [show S μ₁ 0 0 + S μ₂ 0 0 - (S μ₁ 0 0 - r₀ + (S μ₂ 0 0 - r₀)) = (2 : ℂ) * r₀ by ring,
      norm_mul, Complex.norm_ofNat, hr₀, mul_one] at h1
    linarith [hr0_close μ₁ hμ₁, hr0_close μ₂ hμ₂]
  linarith

private lemma mem_fanoSector_of_dist_lt {η L : ℝ} {z : ℂ} (s : ℝ)
    (h : ‖Complex.exp (-(η : ℂ) * Complex.I) * z - ((s * L : ℝ) : ℂ)‖ < L / 2) :
    |(Complex.exp (-(η : ℂ) * Complex.I) * z).im| < L / 2 ∧
      |(Complex.exp (-(η : ℂ) * Complex.I) * z).re - s * L| < L / 2 := by
  have hre := Complex.abs_re_le_norm (Complex.exp (-(η : ℂ) * Complex.I) * z - ((s * L : ℝ) : ℂ))
  have him := Complex.abs_im_le_norm (Complex.exp (-(η : ℂ) * Complex.I) * z - ((s * L : ℝ) : ℂ))
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    sub_zero] at hre him
  exact ⟨lt_of_le_of_lt him h, lt_of_le_of_lt hre h⟩

/-- Exact zero transmission persistence theorem: any continuous family of symmetric unitary `2 × 2`
scattering matrices `S ε μ` within `O(ε)` of a reciprocal rank-one Fano model around `μ₀` exhibits
an exact transmission zero `S ε μ 0 1 = 0` inside `(μ₀ - √ε, μ₀ + √ε)` for sufficiently small
`ε > 0`. -/
theorem exists_zero_trans_of_fanoAsymptotic {S₀ : Matrix (Fin 2) (Fin 2) ℂ} {τ : Fin 2 → ℂ}
    {A B : ℝ} (hSymm : S₀.IsSymm) (hU : S₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hT0 : S₀ 0 1 ≠ 0)
    (hτ : τ ≠ 0) (hrec : star τ ᵥ* S₀ = τ) (hA : A ≠ 0)
    (S : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) {ε₁ C : ℝ} (hε₁ : 0 < ε₁) (hC : 0 ≤ C)
    (hSU : ∀ ε ∈ Set.Ioc 0 ε₁,
      ∀ μ ∈ Set.Icc (fanoTransZeroParam S₀ τ A B - 1) (fanoTransZeroParam S₀ τ A B + 1),
        (S ε μ).IsSymm ∧ S ε μ ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (happrox : ∀ ε ∈ Set.Ioc 0 ε₁,
      ∀ μ ∈ Set.Icc (fanoTransZeroParam S₀ τ A B - 1) (fanoTransZeroParam S₀ τ A B + 1),
        ∀ i j, ‖S ε μ i j - fanoScatteringMatrix S₀ τ A B μ i j‖ ≤ C * ε)
    (hcont : ∀ ε ∈ Set.Ioc 0 ε₁, ContinuousOn (fun μ ↦ S ε μ 0 1)
      (Set.Icc (fanoTransZeroParam S₀ τ A B - 1) (fanoTransZeroParam S₀ τ A B + 1))) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc 0 ε₀,
      ∃ μ ∈ Set.Ioo (fanoTransZeroParam S₀ τ A B - Real.sqrt ε)
        (fanoTransZeroParam S₀ τ A B + Real.sqrt ε), S ε μ 0 1 = 0 := by
  set μ₀ := fanoTransZeroParam S₀ τ A B; set r : ℝ := (‖τ 0‖ ^ 2 + ‖τ 1‖ ^ 2) / 2
  have hr : 0 < r := half_norm_sq_sum_pos hτ
  set c₀ : ℂ := S₀ 0 1 * Complex.I * (A : ℂ) / fanoResonanceDenom τ A B μ₀
  have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr (div_ne_zero
    (mul_ne_zero (mul_ne_zero hT0 Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hA))
    (fanoResonanceDenom_ne_zero hτ A B μ₀))
  set η : ℝ := Complex.arg c₀
  have hrot_c₀ : Complex.exp (-(η : ℂ) * Complex.I) * c₀ = (‖c₀‖ : ℂ) := by
    rw [← Complex.norm_mul_exp_arg_mul_I c₀, mul_left_comm, ← Complex.exp_add]; simp [η]
  have hcat (i : Fin 2) := Metric.continuousAt_iff.mp
    ((continuous_fanoScatteringMatrix_entry S₀ hτ A B i i).continuousAt (x := μ₀)) (1 / 8)
    (by norm_num)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hcat 0; obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hcat 1
  set K : ℝ := C + |A| * ‖c₀‖ / (4 * r)
  have hK : 0 ≤ K := add_nonneg hC (div_nonneg (mul_nonneg (abs_nonneg A) hc₀_pos.le) (by linarith))
  set ε₀ : ℝ := min ε₁ (min 1 (min (δ₀ ^ 2) (min (δ₁ ^ 2)
    (min (1 / (8 * (C + 1))) ((‖c₀‖ / (4 * (K + 1))) ^ 2)))))
  refine ⟨ε₀, lt_min hε₁ (lt_min zero_lt_one (lt_min (sq_pos_of_pos hδ₀_pos)
    (lt_min (sq_pos_of_pos hδ₁_pos) (lt_min (div_pos one_pos (by linarith))
      (sq_pos_of_pos (div_pos hc₀_pos (by linarith))))))), fun ε ⟨hε_pos, hε_le⟩ ↦ ?_⟩
  simp only [ε₀, le_min_iff] at hε_le
  rcases hε_le with ⟨hε_le1, hε_le_one, hε_le_δ₀, hε_le_δ₁, hε_le_C, hε_le_K⟩
  have hsq_pos := Real.sqrt_pos.mpr hε_pos; have hsq_le1 := Real.sqrt_le_one.mpr hε_le_one
  let h : ℝ := Real.sqrt ε / 2; have hh_pos : 0 < h := by dsimp only [h]; linarith
  have hsub : Set.Icc (μ₀ - h) (μ₀ + h) ⊆ Set.Icc (μ₀ - 1) (μ₀ + 1) := fun μ ⟨hlo, hhi⟩ ↦
    ⟨by dsimp only [h] at hlo; linarith, by dsimp only [h] at hhi; linarith⟩
  have hK_lt : K * ε < h * ‖c₀‖ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_iff.mpr ⟨div_nonneg hc₀_pos.le (by linarith), hε_le_K⟩)
      (by linarith : 0 ≤ K + 1)
    field_simp [show K + 1 ≠ 0 by linarith] at h1
    have h3 := mul_lt_mul_of_pos_right (show K * Real.sqrt ε < ‖c₀‖ / 4 by linarith) hsq_pos
    rw [mul_assoc, Real.mul_self_sqrt hε_pos.le] at h3; dsimp only [h]; linarith
  have hC_lt : C * ε < 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hε_le_C (by linarith : 0 ≤ C + 1)
    field_simp [show C + 1 ≠ 0 by linarith] at this; linarith
  have hsector_err : ∀ s : ℝ, |s| = h →
      ‖Complex.exp (-(η : ℂ) * Complex.I) * S ε (μ₀ + s) 0 1 - ((s * ‖c₀‖ : ℝ) : ℂ)‖ ≤ K * ε := by
    intro s hs
    have h1 := happrox ε ⟨hε_pos, hε_le1⟩ (μ₀ + s)
      (by have := abs_le.mp hs.le; dsimp only [h] at this; exact ⟨by linarith, by linarith⟩) 0 1
    have h2 : ‖fanoScatteringMatrix S₀ τ A B (μ₀ + s) 0 1 - (s : ℂ) * c₀‖ ≤
        (|A| * ‖c₀‖ / r) * s ^ 2 :=
      fanoScatteringMatrix_zero_one_linear_approx hSymm hU hT0 hτ hrec hA B s
    have h4 : (|A| * ‖c₀‖ / r) * s ^ 2 = (|A| * ‖c₀‖ / (4 * r)) * ε := by
      rw [← sq_abs, hs]; dsimp only [h]; rw [div_pow, Real.sq_sqrt hε_pos.le]
      field_simp [hr.ne']; norm_num
    have h3 := norm_add_le (S ε (μ₀ + s) 0 1 - fanoScatteringMatrix S₀ τ A B (μ₀ + s) 0 1)
      (fanoScatteringMatrix S₀ τ A B (μ₀ + s) 0 1 - (s : ℂ) * c₀)
    rw [sub_add_sub_cancel] at h3
    rw [show Complex.exp (-(η : ℂ) * Complex.I) * S ε (μ₀ + s) 0 1 - ((s * ‖c₀‖ : ℝ) : ℂ) =
        Complex.exp (-(η : ℂ) * Complex.I) * (S ε (μ₀ + s) 0 1 - (s : ℂ) * c₀) by
          rw [mul_sub, mul_left_comm, hrot_c₀, Complex.ofReal_mul],
      norm_mul, show -(η : ℂ) * Complex.I = ((-η : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]; dsimp only [K]; linarith
  have hclose : ∀ (i : Fin 2) (δ : ℝ), 0 < δ → ε ≤ δ ^ 2 → (∀ ⦃μ⦄, dist μ μ₀ < δ →
      dist (fanoScatteringMatrix S₀ τ A B μ i i) (fanoScatteringMatrix S₀ τ A B μ₀ i i) < 1 / 8) →
      ∀ μ ∈ Set.Icc (μ₀ - h) (μ₀ + h),
        ‖S ε μ i i - fanoScatteringMatrix S₀ τ A B μ₀ i i‖ < 1 / 4 := by
    intro i δ hδp hδ2 hδ_ball μ hμ
    have hδ_ge := Real.sqrt_le_iff.mpr ⟨hδp.le, hδ2⟩
    have hc := hδ_ball (μ := μ) (by rw [Real.dist_eq, abs_lt]; dsimp only [h] at hμ
                                    exact ⟨by linarith [hμ.1], by linarith [hμ.2]⟩)
    rw [Complex.dist_eq] at hc; have ha := happrox ε ⟨hε_pos, hε_le1⟩ μ (hsub hμ) i i
    have htri := norm_add_le (S ε μ i i - fanoScatteringMatrix S₀ τ A B μ i i)
      (fanoScatteringMatrix S₀ τ A B μ i i - fanoScatteringMatrix S₀ τ A B μ₀ i i)
    rw [sub_add_sub_cancel] at htri; linarith
  obtain ⟨μ, hμ_mem, hμ_zero⟩ := exists_zero_of_sector_crossing (by linarith : μ₀ - h < μ₀ + h)
    (norm_fanoScatteringMatrix_zero_zero_at_transZero hSymm hU hτ hrec hT0 hA B)
    (fun μ hμ ↦ hSU ε ⟨hε_pos, hε_le1⟩ μ (hsub hμ)) ((hcont ε ⟨hε_pos, hε_le1⟩).mono hsub)
    (by have ⟨h1, h2⟩ := mem_fanoSector_of_dist_lt (η := η) (L := h * ‖c₀‖)
          (z := S ε (μ₀ + h) 0 1) 1 (by
          simpa only [one_mul] using lt_of_le_of_lt (hsector_err h (abs_of_pos hh_pos)) hK_lt)
        rw [mem_fanoSectorPos_iff]; linarith [(abs_lt.mp h2).1])
    (by rw [show μ₀ - h = μ₀ + (-h) by ring]
        have ⟨h1, h2⟩ := mem_fanoSector_of_dist_lt (η := η) (L := h * ‖c₀‖)
          (z := S ε (μ₀ + (-h)) 0 1) (-1) (by
          simpa only [neg_one_mul, neg_mul, one_mul] using
            lt_of_le_of_lt (hsector_err (-h) (by rw [abs_neg, abs_of_pos hh_pos])) hK_lt)
        rw [mem_fanoSectorNeg_iff]; linarith [(abs_lt.mp h2).2])
    (hclose 0 δ₀ hδ₀_pos hε_le_δ₀ hδ₀) (hclose 1 δ₁ hδ₁_pos hε_le_δ₁ hδ₁)
  dsimp only [h] at hμ_mem; exact ⟨μ, ⟨by linarith [hμ_mem.1], by linarith [hμ_mem.2]⟩, hμ_zero⟩

/-- Persistence of non-vanishing reflection whenever `‖τ 0‖ ≠ ‖τ 1‖`. -/
theorem exists_refl_ne_zero_of_norm_ne_of_fanoAsymptotic {S₀ : Matrix (Fin 2) (Fin 2) ℂ}
    {τ : Fin 2 → ℂ} {A B : ℝ} (hSymm : S₀.IsSymm) (hU : S₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hτ : τ ≠ 0) (hrec : star τ ᵥ* S₀ = τ) (hne : ‖τ 0‖ ≠ ‖τ 1‖)
    (S : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (K : Set ℝ) {ε₁ C : ℝ} (hε₁ : 0 < ε₁)
    (happrox : ∀ ε ∈ Set.Ioc 0 ε₁, ∀ μ ∈ K,
      ‖S ε μ 0 0 - fanoScatteringMatrix S₀ τ A B μ 0 0‖ ≤ C * ε) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ μ ∈ K, S ε μ 0 0 ≠ 0 := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_pos_le_norm_fanoScatteringMatrix_zero_zero hSymm hU hτ hrec hne A B
  set M : ℝ := max C 0 + 1; have hM_pos : 0 < M := by positivity
  refine ⟨min ε₁ (δ / (2 * M)), lt_min hε₁ (div_pos hδ_pos (by linarith)),
    fun ε ⟨hε_pos, hε_le⟩ μ hμ h0 ↦ ?_⟩
  have h1 := happrox ε ⟨hε_pos, le_trans hε_le (min_le_left _ _)⟩ μ hμ
  rw [h0, zero_sub, norm_neg] at h1
  have h2 := mul_le_mul_of_nonneg_right (by simp only [M]; linarith [le_max_left C 0] : C ≤ M)
    hε_pos.le
  have h3 := mul_le_mul_of_nonneg_left (le_trans hε_le (min_le_right _ _)) hM_pos.le
  field_simp [hM_pos.ne'] at h3; linarith [hδ μ]

end ExactZeroPersistence

/-! ### 6. Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

private lemma symmTwoPortScattering_mem_unitaryGroup_of_entries {rPlus t rMinus : ℂ}
    (h00 : rPlus * star rPlus + t * star t = 1) (h01 : rPlus * star t + t * star rMinus = 0)
    (h11 : t * star t + rMinus * star rMinus = 1) :
    symmTwoPortScattering rPlus t rMinus ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff,
    star_eq_map_star_of_isSymm (isSymm_symmTwoPortScattering rPlus t rMinus)]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
      symmTwoPortScattering_zero_zero, symmTwoPortScattering_zero_one,
      symmTwoPortScattering_one_zero, symmTwoPortScattering_one_one]
  · simpa only [Matrix.one_apply_eq] using h00
  · change _ = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1
    simpa only [Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide)] using h01
  · change _ = (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0
    rw [Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    have h10 := congr_arg star h01; simp only [star_add, star_mul', star_star, star_zero] at h10
    linear_combination h10
  · simpa only [Matrix.one_apply_eq] using h11

/-- Asymmetric non-vacuity witness: `S₀ = symmTwoPortScattering (3/5) (4/5) (-3/5)` with
`τ = ![2, 1]` has `‖τ 0‖ ≠ ‖τ 1‖`, exact zero transmission at `μ = 0`, and non-vanishing
reflection. -/
private theorem fanoWitness_asymmetric_zero_trans_no_refl_zero :
    let S₀ := symmTwoPortScattering (3 / 5 : ℂ) (4 / 5 : ℂ) (-(3 / 5 : ℂ))
    let τ : Fin 2 → ℂ := ![2, 1]
    S₀.IsSymm ∧ S₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ star τ ᵥ* S₀ = τ ∧
      ‖τ 0‖ ≠ ‖τ 1‖ ∧ fanoScatteringMatrix S₀ τ 1 0 0 0 1 = 0 ∧
      ∀ μ : ℝ, fanoScatteringMatrix S₀ τ 1 0 μ 0 0 ≠ 0 := by
  intro S₀ τ; have hSymm : S₀.IsSymm := isSymm_symmTwoPortScattering _ _ _
  have hU : S₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    apply symmTwoPortScattering_mem_unitaryGroup_of_entries <;> simp <;> norm_num
  have hrec : star τ ᵥ* S₀ = τ := by rw [star_vecMul_eq_iff_of_isSymm hSymm]; simp [S₀, τ]; norm_num
  have hT0 : S₀ 0 1 ≠ 0 := by simp [S₀]
  have hτ : τ ≠ 0 := fun h ↦ by have := congr_fun h 1; simp [τ] at this
  have hne : ‖τ 0‖ ≠ ‖τ 1‖ := by simp [τ]
  refine ⟨hSymm, hU, hrec, hne, ?_, fun μ hμ ↦ hne
    ((exists_fanoScatteringMatrix_zero_zero_eq_zero_iff
      hSymm hU hτ hrec hT0 one_ne_zero 0).mp ⟨μ, hμ⟩).2⟩
  rw [fanoScatteringMatrix_zero_one_eq_zero_iff hSymm hU hτ hrec hT0 one_ne_zero 0 0,
    fanoTransZeroParam_def, show τ 0 * τ 1 / S₀ 0 1 = ((5 / 2 : ℝ) : ℂ) by
      simp only [S₀, τ, Matrix.cons_val_zero, Matrix.cons_val_one,
        symmTwoPortScattering_zero_one]; norm_num]; simp

/-- Symmetric-coupling reflection-zero witness: `S₀ = symmTwoPortScattering (3/5*I) (4/5) (3/5*I)`
with `τ = ![3 + I, 3 + I]` attains zero reflection at a real parameter `μ`. -/
private theorem fanoWitness_symmetric_refl_zero :
    let S₀ := symmTwoPortScattering ((3 / 5 : ℂ) * Complex.I) (4 / 5 : ℂ) ((3 / 5 : ℂ) * Complex.I)
    let τ : Fin 2 → ℂ := ![3 + Complex.I, 3 + Complex.I]
    S₀.IsSymm ∧ S₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ star τ ᵥ* S₀ = τ ∧
      S₀ 0 0 ≠ 0 ∧ ‖τ 0‖ = ‖τ 1‖ ∧ ∃ μ : ℝ, fanoScatteringMatrix S₀ τ 1 0 μ 0 0 = 0 := by
  intro S₀ τ; have hSymm : S₀.IsSymm := isSymm_symmTwoPortScattering _ _ _
  have hU : S₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    apply symmTwoPortScattering_mem_unitaryGroup_of_entries
    · simp only [star_mul', Complex.star_def, Complex.conj_I, map_div₀, map_ofNat]
      ring_nf; simp [Complex.I_sq]; norm_num
    · simp only [star_mul', Complex.star_def, Complex.conj_I, map_div₀, map_ofNat]; ring
    · simp only [star_mul', Complex.star_def, Complex.conj_I, map_div₀, map_ofNat]
      ring_nf; simp [Complex.I_sq]; norm_num
  have hrec : star τ ᵥ* S₀ = τ := by
    rw [star_vecMul_eq_iff_of_isSymm hSymm]
    simp only [S₀, τ, Matrix.cons_val_zero, Matrix.cons_val_one, symmTwoPortScattering_zero_zero,
      symmTwoPortScattering_zero_one, symmTwoPortScattering_one_one, star_add, Complex.star_def,
      Complex.conj_I, map_ofNat]; constructor <;> (ring_nf; simp [Complex.I_sq]; ring)
  have hR0 : S₀ 0 0 ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hT0 : S₀ 0 1 ≠ 0 := by simp [S₀]
  have hτ : τ ≠ 0 := fun h ↦ by have h0 := congr_arg Complex.re (congr_fun h 0); simp [τ] at h0
  exact ⟨hSymm, hU, hrec, hR0, rfl, (exists_fanoScatteringMatrix_zero_zero_eq_zero_iff
    hSymm hU hτ hrec hT0 one_ne_zero 0).mpr ⟨hR0, rfl⟩⟩

/-- Boundary sharpness witness for `S₀ 0 0 = 0`: `symmTwoPortScattering 0 1 0` with `τ = ![1, 1]`
satisfies `‖τ 0‖ = ‖τ 1‖`, yet `fanoScatteringMatrix S₀ τ A B μ 0 0 ≠ 0` for all `μ : ℝ`. -/
private theorem fanoWitness_zero_bg_refl_no_refl_zero (A B : ℝ) :
    let S₀ := symmTwoPortScattering (0 : ℂ) 1 0
    let τ : Fin 2 → ℂ := ![1, 1]
    S₀.IsSymm ∧ S₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ star τ ᵥ* S₀ = τ ∧
      ‖τ 0‖ = ‖τ 1‖ ∧ ∀ μ : ℝ, fanoScatteringMatrix S₀ τ A B μ 0 0 ≠ 0 := by
  intro S₀ τ; have hSymm : S₀.IsSymm := isSymm_symmTwoPortScattering _ _ _
  have hU : S₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    apply symmTwoPortScattering_mem_unitaryGroup_of_entries <;> simp
  have hrec : star τ ᵥ* S₀ = τ := by rw [star_vecMul_eq_iff_of_isSymm hSymm]; simp [S₀, τ]
  have hτ : τ ≠ 0 := fun h ↦ by have := congr_fun h 0; simp [τ] at this
  refine ⟨hSymm, hU, hrec, rfl, fun μ ↦ ?_⟩
  rw [fanoScatteringMatrix_zero_zero, fanoMobius_def]
  simp only [S₀, τ, symmTwoPortScattering_zero_zero, Matrix.cons_val_zero, zero_add, one_pow]
  exact div_ne_zero one_ne_zero (fanoMobius_denom_ne_zero (half_norm_sq_sum_pos hτ) A B μ)

/-- Degeneracy sharpness witness for `τ = 0`: transmission is identically `S₀ 0 1 ≠ 0`. -/
private theorem fanoWitness_zero_coupling_no_trans_zero {S₀ : Matrix (Fin 2) (Fin 2) ℂ}
    (hT0 : S₀ 0 1 ≠ 0) (A B μ : ℝ) :
    fanoScatteringMatrix S₀ 0 A B μ 0 1 = S₀ 0 1 ∧ fanoScatteringMatrix S₀ 0 A B μ 0 1 ≠ 0 :=
  have heq : fanoScatteringMatrix S₀ 0 A B μ 0 1 = S₀ 0 1 := by
    simp [fanoScatteringMatrix_zero_one, fanoMobius_def]
  ⟨heq, heq ▸ hT0⟩

end Witnesses

end PaperLib.Matrix
