module

public import PaperLib.Probability.RandomMatrixUniversality.ResidualDerivatives

import PaperLib.Probability.RandomMatrixUniversality.EdgeUpgradeBounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Norm

/-!
# Edge Green Function 1-Step Cumulant Upgrade

standard Lean axioms 1-step Stein--Cumulant upgrade bound for `E[φ(M) * (M - z • 1)⁻¹ a k]` (`a
≠ k`)
near the spectral edge (`3 / 2 ≤ z.re`, `0 < z.im`) for an interpolated complex Hermitian
Wigner--GUE matrix `M(θ) = cos θ • A + sin θ • G` and an abstract `C^3` matrix test
functional `φ`.

1. **Upgrade constant**: `edgeUpgradeConst`, `edgeUpgradeConst_def`, `edgeUpgradeConst_nonneg`.
2. **Term-by-term bounds**: Wirtinger cancellation of `m_N * φ * G_{ak}` plus Ward bound on
   `ℓ = 1`, `L = 3` off-diagonal cumulant expansion, `ℓ = 2` third-cumulant sum bound, and
   `L = 2` diagonal cumulant expansion.
3. **Main theorem**: `norm_integral_test_mul_resolvent_offDiag_le`.
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator NNReal

/-- Real normed algebra structure on complex square matrices via the `L^2` operator norm. -/
local instance instNormedAlgebraRealMatrixComplexEGU (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

namespace ProbabilityTheory

/-! ### Section 1: Explicit Upgrade Constant -/
section UpgradeConstant

/-- Explicit dimension-free prefactor in the 1-step off-diagonal edge Green upgrade bound. -/
def edgeUpgradeConst (c₂ : ℝ) (μ : ℕ → ℝ) : ℝ :=
  2 * (9 + 4 * c₂ + 48 * momentCumulantBound μ 3 +
    32 * 8 ^ 3 * cumulantRemConst 2 μ + 768 * 8 ^ 4 * cumulantRemConst 3 μ)

/-- Definitional unfolding lemma for `edgeUpgradeConst`. -/
theorem edgeUpgradeConst_def (c₂ : ℝ) (μ : ℕ → ℝ) :
    edgeUpgradeConst c₂ μ =
      2 * (9 + 4 * c₂ + 48 * momentCumulantBound μ 3 +
        32 * 8 ^ 3 * cumulantRemConst 2 μ + 768 * 8 ^ 4 * cumulantRemConst 3 μ) := by rfl

/-- Nonnegativity of `edgeUpgradeConst` for nonnegative variance and moment bounds. -/
theorem edgeUpgradeConst_nonneg {c₂ : ℝ} (hc₂ : 0 ≤ c₂) {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r) :
    0 ≤ edgeUpgradeConst c₂ μ := by
  rw [edgeUpgradeConst_def]
  have hK3 := momentCumulantBound_nonneg (L := 3) (fun r _ ↦ hμ r) le_rfl
  have hR2 := cumulantRemConst_nonneg 2 hμ
  have hR3 := cumulantRemConst_nonneg 3 hμ
  positivity

end UpgradeConstant

/-! ### Section 2: Term-by-Term Upgrade Estimates -/
section TermBounds

private def offDiagFirstTerm {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω)
    (M : Ω → Matrix (Fin N) (Fin N) ℂ) (φ : Matrix (Fin N) (Fin N) ℂ → ℂ)
    (z : ℂ) (a k j : Fin N) : ℂ :=
  ((2 * (N : ℝ))⁻¹ : ℂ) *
    ∫ ω, (deriv (fun t : ℝ ↦ φ (M ω + t • Matrix.symmElementary a j) *
        (M ω + t • Matrix.symmElementary a j - z • 1)⁻¹ j k) 0 +
      Complex.I * deriv (fun t : ℝ ↦ φ (M ω + t • Matrix.skewHermitianElementary a j) *
        (M ω + t • Matrix.skewHermitianElementary a j - z • 1)⁻¹ j k) 0) ∂P

private def offDiagSecondTerm {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω)
    (A M : Ω → Matrix (Fin N) (Fin N) ℂ) (θ : ℝ) (φ : Matrix (Fin N) (Fin N) ℂ → ℂ)
    (z : ℂ) (a k j : Fin N) : ℂ :=
  (((Real.cos θ ^ 3 * momentCumulant (fun r ↦ ∫ ω, (A ω a j).re ^ r ∂P) 3 /
      ((2 : ℕ).factorial : ℝ) : ℝ) : ℂ) *
      ∫ ω, iteratedDeriv 2 (fun t : ℝ ↦ φ (M ω + t • Matrix.symmElementary a j) *
        (M ω + t • Matrix.symmElementary a j - z • 1)⁻¹ j k) 0 ∂P +
    Complex.I * ((Real.cos θ ^ 3 * momentCumulant (fun r ↦ ∫ ω, (A ω a j).im ^ r ∂P) 3 /
      ((2 : ℕ).factorial : ℝ) : ℝ) : ℂ) *
      ∫ ω, iteratedDeriv 2 (fun t : ℝ ↦ φ (M ω + t • Matrix.skewHermitianElementary a j) *
        (M ω + t • Matrix.skewHermitianElementary a j - z • 1)⁻¹ j k) 0 ∂P)

private structure EdgeTestHyp {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (A G : Ω → Matrix (Fin N) (Fin N) ℂ) (θ c₂ R : ℝ) (μ : ℕ → ℝ)
    (z : ℂ) (a k : Fin N) (pts : Finset ℂ) (E_edge : Set Ω) (δ_G : ℝ)
    (φ : Matrix (Fin N) (Fin N) ℂ → ℂ) (C0 C1 C2 C3 C_gl : ℝ) : Prop where
  hdata : IsInterpolatedWigner P A G θ c₂ R μ
  hN : 1 ≤ N
  hz_im : 0 < z.im
  hR_small : 32 * R ≤ 1
  hak : a ≠ k
  hz_mem : z ∈ pts
  hpts_im : ∀ w ∈ pts, z.im ≤ w.im
  hE_meas : MeasurableSet E_edge
  hδ_pos : 0 < δ_G
  hδ_le : δ_G ≤ 1 / 4
  hE_diag : ∀ ω ∈ E_edge, ∀ w ∈ pts, ∀ u,
    ‖((Real.cos θ • A ω + Real.sin θ • G ω) - w • 1)⁻¹ u u + 1‖ ≤ δ_G
  hE_off : ∀ ω ∈ E_edge, ∀ w ∈ pts, ∀ u v, u ≠ v →
    ‖((Real.cos θ • A ω + Real.sin θ • G ω) - w • 1)⁻¹ u v‖ ≤ δ_G
  hC0 : 0 ≤ C0
  hC1 : 0 ≤ C1
  hC2 : 0 ≤ C2
  hC3 : 0 ≤ C3
  hCgl : 0 ≤ C_gl
  hφ_cd : ∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian →
    ∀ Y, ContDiff ℝ (3 : ℕ∞) (fun t : ℝ ↦ φ (hermPart Y + t • B))
  hφ_cont : Continuous (fun Y ↦ φ (hermPart Y))
  hφ_deriv_cont : ∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian → ∀ ℓ ∈ Finset.Ico 1 3,
    Continuous (fun Y ↦ iteratedDeriv ℓ (fun t : ℝ ↦ φ (hermPart Y + t • B)) 0)
  hφ_bdd : ∀ Y, ‖φ (hermPart Y)‖ ≤ C0
  hφ_deriv_bdd : ∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian → ∀ ℓ ∈ Finset.Ico 1 3,
    ∃ K, ∀ Y (t : ℝ), ‖iteratedDeriv ℓ (fun s : ℝ ↦ φ (hermPart Y + s • B)) t‖ ≤ K
  hφ_d1_ward : ∀ ω ∈ E_edge, ∀ j, j ≠ a →
    ∀ B, (B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j) →
      ‖deriv (fun t : ℝ ↦ φ ((Real.cos θ • A ω + Real.sin θ • G ω) + t • B)) 0‖ ≤
        C1 * ∑ w ∈ pts, (‖((Real.cos θ • A ω + Real.sin θ • G ω) - w • 1)⁻¹ j a‖ +
          ‖((Real.cos θ • A ω + Real.sin θ • G ω) - w • 1)⁻¹ a j‖)
  hφ_d2_edge : ∀ ω ∈ E_edge, ∀ j, j ≠ a →
    ∀ B, (B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j) →
      ‖iteratedDeriv 2 (fun t : ℝ ↦ φ ((Real.cos θ • A ω + Real.sin θ • G ω) + t • B)) 0‖ ≤
        C2 * δ_G
  hφ_d1_diag : ∀ ω ∈ E_edge,
    ‖deriv (fun t : ℝ ↦ φ ((Real.cos θ • A ω + Real.sin θ • G ω) +
      t • Matrix.symmElementary a a)) 0‖ ≤ C1
  hφ_good : ∀ j B, (B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j) →
    ∀ Y (t : ℝ), (∀ w ∈ pts, ∀ u v, ‖(hermPart Y + t • B - w • 1)⁻¹ u v‖ ≤ 8) →
    ∀ m, 1 ≤ m → m ≤ 3 → ‖iteratedDeriv m (fun s : ℝ ↦ φ (hermPart Y + s • B)) t‖ ≤ C3
  hφ_glob : ∀ j B, (B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j) →
    ∀ Y (t : ℝ), ∀ m, 1 ≤ m → m ≤ 3 →
      ‖iteratedDeriv m (fun s : ℝ ↦ φ (hermPart Y + s • B)) t‖ ≤ C_gl

private lemma EdgeTestHyp.mem_goodHermAll {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    {z : ℂ} {a k : Fin N} {pts : Finset ℂ} {E_edge : Set Ω} {δ_G : ℝ}
    {φ : Matrix (Fin N) (Fin N) ℂ → ℂ} {C0 C1 C2 C3 C_gl : ℝ}
    (H : EdgeTestHyp P A G θ c₂ R μ z a k pts E_edge δ_G φ C0 C1 C2 C3 C_gl)
    {ω : Ω} (hω : ω ∈ E_edge) :
    Real.cos θ • A ω + Real.sin θ • G ω ∈ multiPointGoodHermSet N pts 2 := by
  rw [mem_multiPointGoodHermSet_iff]
  intro w hw; rw [mem_goodHermSet_of_isHermitian (isHermitian_interp H.hdata ω)]
  exact norm_resolvent_le_two_of_edge H.hδ_le (H.hE_diag ω hω w hw) (H.hE_off ω hω w hw)

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
variable {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
variable {z : ℂ} {a k : Fin N} {pts : Finset ℂ} {E_edge : Set Ω} {δ_G : ℝ}
variable {φ : Matrix (Fin N) (Fin N) ℂ → ℂ} {C0 C1 C2 C3 C_gl : ℝ}

private lemma norm_integral_offDiag_first_add_normTrace_le
    (H : EdgeTestHyp P A G θ c₂ R μ z a k pts E_edge δ_G φ C0 C1 C2 C3 C_gl) :
    let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    ‖(∑ j ∈ Finset.univ.erase a, offDiagFirstTerm P M φ z a k j) +
      ∫ ω, normTrace (M ω) z * (φ (M ω) * (M ω - z • 1)⁻¹ a k) ∂P‖ ≤
      2 * C0 * (N : ℝ)⁻¹ + 2 * C1 * (pts.card : ℝ) * ((N : ℝ) * z.im)⁻¹ * δ_G +
        (C0 + C_gl) * (max 1 z.im⁻¹) ^ 4 * P.real E_edgeᶜ := by
  intro M
  let S := fun j ↦ Matrix.symmElementary a j
  let Sk := fun j ↦ Matrix.skewHermitianElementary a j
  set M_gl : ℝ := max 1 z.im⁻¹
  have hM_herm (ω : Ω) : (M ω).IsHermitian := isHermitian_interp H.hdata ω
  have hM_meas : Measurable M := measurable_interp H.hdata
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr H.hN
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := H.hN; omega)
  have hMgl1 : 1 ≤ M_gl := le_max_left 1 z.im⁻¹
  have hMgl_im : z.im⁻¹ ≤ M_gl := le_max_right 1 z.im⁻¹
  have h2N : ‖((2 * (N : ℝ))⁻¹ : ℂ)‖ = (2 * (N : ℝ))⁻¹ := by
    simp only [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
  have hG_gl (ω : Ω) (u v : Fin N) : ‖(M ω - z • 1)⁻¹ u v‖ ≤ M_gl :=
    (norm_resolvent_apply_le_inv_im (hM_herm ω) H.hz_im u v).trans hMgl_im
  have hφ_M (ω : Ω) : ‖φ (M ω)‖ ≤ C0 := by
    simpa only [hermPart_eq_self (hM_herm ω)] using H.hφ_bdd (M ω)
  have hφ_d1_gl (ω : Ω) (j : Fin N) (B : Matrix (Fin N) (Fin N) ℂ) (hB : B = S j ∨ B = Sk j) :
      ‖deriv (fun t : ℝ ↦ φ (M ω + t • B)) 0‖ ≤ C_gl := by
    simpa only [iteratedDeriv_one, hermPart_eq_self (hM_herm ω)] using
      H.hφ_glob j B hB (M ω) 0 1 le_rfl (by omega)
  have hd_split (ω : Ω) (j : Fin N) (hj : j ∈ Finset.univ.erase a) :
      ((2 * (N : ℝ))⁻¹ : ℂ) *
        (deriv (fun t : ℝ ↦ φ (M ω + t • S j) * (M ω + t • S j - z • 1)⁻¹ j k) 0 +
          Complex.I * deriv (fun t : ℝ ↦
            φ (M ω + t • Sk j) * (M ω + t • Sk j - z • 1)⁻¹ j k) 0) =
      ((2 * (N : ℝ))⁻¹ : ℂ) *
        ((deriv (fun t : ℝ ↦ φ (M ω + t • S j)) 0 +
          Complex.I * deriv (fun t : ℝ ↦ φ (M ω + t • Sk j)) 0) * (M ω - z • 1)⁻¹ j k) -
      ((N : ℂ)⁻¹) * ((M ω - z • 1)⁻¹ j j * (φ (M ω) * (M ω - z • 1)⁻¹ a k)) := by
    have haj : a ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [deriv_test_mul_resolvent_zero H.hz_im.ne' (hM_herm ω)
        (Matrix.isHermitian_symmElementary a j)
        (H.hφ_cd _ (Matrix.isHermitian_symmElementary a j) (M ω)) j k,
      deriv_test_mul_resolvent_zero H.hz_im.ne' (hM_herm ω)
        (Matrix.isHermitian_skewHermitianElementary a j)
        (H.hφ_cd _ (Matrix.isHermitian_skewHermitianElementary a j) (M ω)) j k]
    have hwirt := deriv_symmElementary_add_I_mul_skewHermitianElementary
      (hM_herm ω) H.hz_im.ne' haj j k
    have hcomb :
        (deriv (fun t : ℝ ↦ φ (M ω + t • S j)) 0 * (M ω - z • 1)⁻¹ j k +
          φ (M ω) * deriv (fun t : ℝ ↦ (M ω + t • S j - z • 1)⁻¹ j k) 0) +
        Complex.I * (deriv (fun t : ℝ ↦ φ (M ω + t • Sk j)) 0 * (M ω - z • 1)⁻¹ j k +
          φ (M ω) * deriv (fun t : ℝ ↦ (M ω + t • Sk j - z • 1)⁻¹ j k) 0) =
        (deriv (fun t : ℝ ↦ φ (M ω + t • S j)) 0 +
          Complex.I * deriv (fun t : ℝ ↦ φ (M ω + t • Sk j)) 0) * (M ω - z • 1)⁻¹ j k +
        φ (M ω) * (-(2 * (M ω - z • 1)⁻¹ j j * (M ω - z • 1)⁻¹ a k)) := by
      rw [← hwirt]; ring
    rw [hcomb]; simp only [Complex.ofReal_natCast]; field_simp [hN0]; ring
  have hmeas_φd (B : Matrix (Fin N) (Fin N) ℂ) (hB : B.IsHermitian) :
      Measurable (fun ω ↦ deriv (fun t : ℝ ↦ φ (M ω + t • B)) 0) := by
    have hcont := H.hφ_deriv_cont B hB 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    rw [show (fun ω ↦ deriv (fun t : ℝ ↦ φ (M ω + t • B)) 0) =
      fun ω ↦ iteratedDeriv 1 (fun t : ℝ ↦ φ (hermPart (M ω) + t • B)) 0 from
      funext fun ω ↦ by rw [iteratedDeriv_one, hermPart_eq_self (hM_herm ω)]]
    exact hcont.measurable.comp hM_meas
  have hmeas_G (u v : Fin N) := measurable_resolvent_apply_interp hM_herm hM_meas H.hz_im.ne' u v
  have hmeas_φ : Measurable (fun ω ↦ φ (M ω)) := by
    rw [show (fun ω ↦ φ (M ω)) = fun ω ↦ φ (hermPart (M ω)) from
      funext fun ω ↦ by rw [hermPart_eq_self (hM_herm ω)]]
    exact H.hφ_cont.measurable.comp hM_meas
  have hmeas_tr := measurable_normTrace_interp hM_herm hM_meas H.hz_im.ne'
  have hd_pair_gl (ω : Ω) (j : Fin N) :
      ‖deriv (fun t : ℝ ↦ φ (M ω + t • S j)) 0 +
        Complex.I * deriv (fun t : ℝ ↦ φ (M ω + t • Sk j)) 0‖ ≤ 2 * C_gl := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    linarith only [hφ_d1_gl ω j _ (Or.inl rfl), hφ_d1_gl ω j _ (Or.inr rfl)]
  have hward_gl (ω : Ω) :
      ‖((2 * (N : ℝ))⁻¹ : ℂ) * ∑ j ∈ Finset.univ.erase a,
        (deriv (fun t : ℝ ↦ φ (M ω + t • S j)) 0 +
          Complex.I * deriv (fun t : ℝ ↦ φ (M ω + t • Sk j)) 0) * (M ω - z • 1)⁻¹ j k‖ ≤
        C_gl * M_gl := by
    rw [norm_mul, h2N]
    have hcard : ((Finset.univ.erase a).card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_erase_le.trans_eq (by simp))
    have hCgl := H.hCgl
    have hsum : ‖∑ j ∈ Finset.univ.erase a,
        (deriv (fun t : ℝ ↦ φ (M ω + t • S j)) 0 +
          Complex.I * deriv (fun t : ℝ ↦ φ (M ω + t • Sk j)) 0) * (M ω - z • 1)⁻¹ j k‖ ≤
        (N : ℝ) * (2 * C_gl * M_gl) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j ∈ Finset.univ.erase a, _
          ≤ ∑ _j ∈ Finset.univ.erase a, (2 * C_gl * M_gl) := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul]; exact mul_le_mul (hd_pair_gl ω j) (hG_gl ω j k) (norm_nonneg _)
              (by positivity)
        _ ≤ (N : ℝ) * (2 * C_gl * M_gl) := by
            rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard
              (by positivity)
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hNpos.ne'])
  have hint_j (j : Fin N) (hj : j ∈ Finset.univ.erase a) :
      Integrable (fun ω ↦ ((2 * (N : ℝ))⁻¹ : ℂ) *
        (deriv (fun t : ℝ ↦ φ (M ω + t • S j) * (M ω + t • S j - z • 1)⁻¹ j k) 0 +
          Complex.I * deriv (fun t : ℝ ↦
            φ (M ω + t • Sk j) * (M ω + t • Sk j - z • 1)⁻¹ j k) 0)) P := by
    rw [show (fun ω ↦ _) = fun ω ↦ _ from funext fun ω ↦ hd_split ω j hj]
    have h1 : Integrable (fun ω ↦ ((2 * (N : ℝ))⁻¹ : ℂ) *
        ((deriv (fun t : ℝ ↦ φ (M ω + t • S j)) 0 +
          Complex.I * deriv (fun t : ℝ ↦ φ (M ω + t • Sk j)) 0) * (M ω - z • 1)⁻¹ j k)) P := by
      refine (integrable_const ((2 * (N : ℝ))⁻¹ * (2 * C_gl * M_gl))).mono'
        ((measurable_const.mul (((hmeas_φd (S j) (Matrix.isHermitian_symmElementary a j)).add
          (measurable_const.mul (hmeas_φd (Sk j)
            (Matrix.isHermitian_skewHermitianElementary a j)))).mul
          (hmeas_G j k))).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
      rw [norm_mul, norm_mul, h2N]
      have hCgl := H.hCgl; have h1 := hd_pair_gl ω j; have h2 := hG_gl ω j k; gcongr
    have h2 : Integrable (fun ω ↦
        ((N : ℂ)⁻¹) * ((M ω - z • 1)⁻¹ j j * (φ (M ω) * (M ω - z • 1)⁻¹ a k))) P := by
      refine (integrable_const ((N : ℝ)⁻¹ * (M_gl * (C0 * M_gl)))).mono'
        ((measurable_const.mul ((hmeas_G j j).mul
          (hmeas_φ.mul (hmeas_G a k)))).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      have hC0 := H.hC0; have h1g := hG_gl ω j j; have h2g := hG_gl ω a k; have h3φ := hφ_M ω
      gcongr
    exact h1.sub h2
  have hint_tr : Integrable (fun ω ↦ normTrace (M ω) z * (φ (M ω) * (M ω - z • 1)⁻¹ a k)) P := by
    refine (integrable_const (M_gl * (C0 * M_gl))).mono'
      (hmeas_tr.mul (hmeas_φ.mul (hmeas_G a k))).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [norm_mul, norm_mul]
    have hC0 := H.hC0
    have h1 := (norm_normTrace_le_inv_im (hM_herm ω) H.hz_im).trans hMgl_im
    have h2 := hφ_M ω; have h3 := hG_gl ω a k; gcongr
  have hint_ward : Integrable (fun ω ↦ ((2 * (N : ℝ))⁻¹ : ℂ) *
      ∑ j ∈ Finset.univ.erase a,
        (deriv (fun t : ℝ ↦ φ (M ω + t • S j)) 0 +
          Complex.I * deriv (fun t : ℝ ↦ φ (M ω + t • Sk j)) 0) * (M ω - z • 1)⁻¹ j k) P :=
    (integrable_const (C_gl * M_gl)).mono'
      (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        ((hmeas_φd (S j) (Matrix.isHermitian_symmElementary a j)).add
          (measurable_const.mul
            (hmeas_φd (Sk j) (Matrix.isHermitian_skewHermitianElementary a j)))).mul
          (hmeas_G j k))).aestronglyMeasurable (.of_forall hward_gl)
  have hint_left : Integrable (fun ω ↦
      ((N : ℂ)⁻¹) * (M ω - z • 1)⁻¹ a a * (φ (M ω) * (M ω - z • 1)⁻¹ a k)) P := by
    refine (integrable_const ((N : ℝ)⁻¹ * M_gl * (C0 * M_gl))).mono'
      (((measurable_const.mul (hmeas_G a a)).mul
        (hmeas_φ.mul (hmeas_G a k))).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have hC0 := H.hC0; have h1 := hG_gl ω a a; have h2 := hφ_M ω; have h3 := hG_gl ω a k; gcongr
  have hcombine :
      (∑ j ∈ Finset.univ.erase a, offDiagFirstTerm P M φ z a k j) +
      ∫ ω, normTrace (M ω) z * (φ (M ω) * (M ω - z • 1)⁻¹ a k) ∂P =
      (∫ ω, ((2 * (N : ℝ))⁻¹ : ℂ) * ∑ j ∈ Finset.univ.erase a,
        (deriv (fun t : ℝ ↦ φ (M ω + t • S j)) 0 +
          Complex.I * deriv (fun t : ℝ ↦ φ (M ω + t • Sk j)) 0) * (M ω - z • 1)⁻¹ j k ∂P) +
      ∫ ω, ((N : ℂ)⁻¹) * (M ω - z • 1)⁻¹ a a * (φ (M ω) * (M ω - z • 1)⁻¹ a k) ∂P := by
    simp_rw [offDiagFirstTerm, ← integral_const_mul]
    rw [← integral_finsetSum _ hint_j, ← integral_add (integrable_finsetSum _ hint_j) hint_tr,
      ← integral_add hint_ward hint_left]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    have hsum_eq :
        ∑ j ∈ Finset.univ.erase a,
          ((2 * (N : ℝ))⁻¹ : ℂ) *
            (deriv (fun t : ℝ ↦ φ (M ω + t • S j) * (M ω + t • S j - z • 1)⁻¹ j k) 0 +
              Complex.I * deriv (fun t : ℝ ↦
                φ (M ω + t • Sk j) * (M ω + t • Sk j - z • 1)⁻¹ j k) 0) =
        ((2 * (N : ℝ))⁻¹ : ℂ) *
          (∑ j ∈ Finset.univ.erase a,
            (deriv (fun t : ℝ ↦ φ (M ω + t • S j)) 0 +
              Complex.I * deriv (fun t : ℝ ↦ φ (M ω + t • Sk j)) 0) * (M ω - z • 1)⁻¹ j k) -
        ((N : ℂ)⁻¹) * ((∑ j ∈ Finset.univ.erase a, (M ω - z • 1)⁻¹ j j) *
          (φ (M ω) * (M ω - z • 1)⁻¹ a k)) := by
      rw [Finset.sum_congr rfl fun j hj ↦ hd_split ω j hj, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
    have htr_split : normTrace (M ω) z =
        ((N : ℂ)⁻¹) * (M ω - z • 1)⁻¹ a a +
          ((N : ℂ)⁻¹) * ∑ j ∈ Finset.univ.erase a, (M ω - z • 1)⁻¹ j j := by
      rw [normTrace_def, Matrix.trace, ← mul_add]; congr 1
      exact (Finset.add_sum_erase Finset.univ (fun j ↦ (M ω - z • 1)⁻¹ j j)
        (Finset.mem_univ a)).symm
    rw [hsum_eq, htr_split]; ring
  rw [hcombine]
  have hC0 := H.hC0; have hC1 := H.hC1; have hCgl := H.hCgl
  have hz_im := H.hz_im; have hδ_pos := H.hδ_pos
  have hbd_ward :
      ‖∫ ω, ((2 * (N : ℝ))⁻¹ : ℂ) * ∑ j ∈ Finset.univ.erase a,
        (deriv (fun t : ℝ ↦ φ (M ω + t • S j)) 0 +
          Complex.I * deriv (fun t : ℝ ↦ φ (M ω + t • Sk j)) 0) * (M ω - z • 1)⁻¹ j k ∂P‖ ≤
        2 * C1 * (pts.card : ℝ) * ((N : ℝ) * z.im)⁻¹ * δ_G +
          C_gl * M_gl ^ 4 * P.real E_edgeᶜ := by
    refine norm_integral_le_good_bad H.hE_meas hint_ward (by positivity) (fun ω hω ↦ ?_)
      (fun ω ↦ (hward_gl ω).trans (mul_le_mul_of_nonneg_left
        (by simpa only [pow_one] using pow_le_pow_right₀ hMgl1 (show 1 ≤ 4 by omega)) hCgl))
    rw [norm_mul, h2N]
    have hsum_le : ‖∑ j ∈ Finset.univ.erase a,
        (deriv (fun t : ℝ ↦ φ (M ω + t • S j)) 0 +
          Complex.I * deriv (fun t : ℝ ↦ φ (M ω + t • Sk j)) 0) * (M ω - z • 1)⁻¹ j k‖ ≤
        4 * C1 * (pts.card : ℝ) * (δ_G / z.im) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm_le (j : Fin N) (hj : j ∈ Finset.univ.erase a) :
          ‖(deriv (fun t : ℝ ↦ φ (M ω + t • S j)) 0 +
            Complex.I * deriv (fun t : ℝ ↦ φ (M ω + t • Sk j)) 0) * (M ω - z • 1)⁻¹ j k‖ ≤
            2 * C1 * (∑ w ∈ pts, (‖(M ω - w • 1)⁻¹ j a‖ + ‖(M ω - w • 1)⁻¹ a j‖)) *
              ‖(M ω - z • 1)⁻¹ j k‖ := by
        have hja : j ≠ a := Finset.ne_of_mem_erase hj
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
        rw [norm_mul, Complex.norm_I, one_mul]
        linarith only [H.hφ_d1_ward ω hω j hja _ (Or.inl rfl),
          H.hφ_d1_ward ω hω j hja _ (Or.inr rfl)]
      calc ∑ j ∈ Finset.univ.erase a, _
          ≤ ∑ j : Fin N, 2 * C1 *
              (∑ w ∈ pts, (‖(M ω - w • 1)⁻¹ j a‖ + ‖(M ω - w • 1)⁻¹ a j‖)) *
                ‖(M ω - z • 1)⁻¹ j k‖ :=
            (Finset.sum_le_sum hterm_le).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset a Finset.univ)
                (fun j _ _ ↦ by positivity))
        _ = 2 * C1 * ∑ w ∈ pts, ∑ j : Fin N,
              (‖(M ω - w • 1)⁻¹ j a‖ + ‖(M ω - w • 1)⁻¹ a j‖) * ‖(M ω - z • 1)⁻¹ j k‖ := by
            simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        _ ≤ 4 * C1 * (pts.card : ℝ) * (δ_G / z.im) :=
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w hw ↦
              sum_ward_pair_le (hM_herm ω) H.hz_im (H.hpts_im w hw) H.hδ_pos.le a k
                (H.hE_diag ω hω w hw a) (H.hE_diag ω hω z H.hz_mem k)) (by positivity)).trans_eq
              (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
      (by field_simp [hNpos.ne', hz_im.ne']; ring)
  have hbd_left :
      ‖∫ ω, ((N : ℂ)⁻¹) * (M ω - z • 1)⁻¹ a a * (φ (M ω) * (M ω - z • 1)⁻¹ a k) ∂P‖ ≤
        2 * C0 * (N : ℝ)⁻¹ + C0 * M_gl ^ 4 * P.real E_edgeᶜ := by
    refine norm_integral_le_good_bad H.hE_meas hint_left (by positivity) (fun ω hω ↦ ?_)
      (fun ω ↦ ?_)
    · rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      have hGaa := norm_resolvent_le_two_of_edge H.hδ_le (H.hE_diag ω hω z H.hz_mem)
        (H.hE_off ω hω z H.hz_mem) a a
      have hGak : ‖(M ω - z • 1)⁻¹ a k‖ ≤ 1 :=
        (H.hE_off ω hω z H.hz_mem a k H.hak).trans (by linarith only [H.hδ_le])
      have hφ0 := hφ_M ω
      exact (show (N : ℝ)⁻¹ * ‖(M ω - z • 1)⁻¹ a a‖ * (‖φ (M ω)‖ * ‖(M ω - z • 1)⁻¹ a k‖) ≤
        (N : ℝ)⁻¹ * 2 * (C0 * 1) by gcongr).trans_eq (by ring)
    · rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      have hN1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast H.hN)
      have hpow : M_gl ^ 2 ≤ M_gl ^ 4 := pow_le_pow_right₀ hMgl1 (by omega)
      have h1 := hG_gl ω a a; have h2 := hφ_M ω; have h3 := hG_gl ω a k
      calc (N : ℝ)⁻¹ * ‖(M ω - z • 1)⁻¹ a a‖ * (‖φ (M ω)‖ * ‖(M ω - z • 1)⁻¹ a k‖)
          ≤ 1 * M_gl * (C0 * M_gl) := by gcongr
        _ = C0 * M_gl ^ 2 := by ring
        _ ≤ C0 * M_gl ^ 4 := mul_le_mul_of_nonneg_left hpow hC0
  linarith only [norm_add_le
    (∫ ω, ((2 * (N : ℝ))⁻¹ : ℂ) * ∑ j ∈ Finset.univ.erase a,
      (deriv (fun t : ℝ ↦ φ (M ω + t • S j)) 0 +
        Complex.I * deriv (fun t : ℝ ↦ φ (M ω + t • Sk j)) 0) * (M ω - z • 1)⁻¹ j k ∂P)
    (∫ ω, ((N : ℂ)⁻¹) * (M ω - z • 1)⁻¹ a a * (φ (M ω) * (M ω - z • 1)⁻¹ a k) ∂P),
    hbd_ward, hbd_left]

private lemma norm_integral_offDiag_second_le
    (H : EdgeTestHyp P A G θ c₂ R μ z a k pts E_edge δ_G φ C0 C1 C2 C3 C_gl) :
    let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    ‖∑ j ∈ Finset.univ.erase a, offDiagSecondTerm P A M θ φ z a k j‖ ≤
      momentCumulantBound μ 3 *
        ((48 * C0 + 32 * C1 * (pts.card : ℝ) + 2 * C2) * (Real.sqrt N)⁻¹ * δ_G +
          32 * C0 * (N : ℝ)⁻¹ + 32 * (C0 + C_gl) * (max 1 z.im⁻¹) ^ 4 * P.real E_edgeᶜ) := by
  intro M
  let S := fun j ↦ Matrix.symmElementary a j
  let Sk := fun j ↦ Matrix.skewHermitianElementary a j
  set M_gl : ℝ := max 1 z.im⁻¹
  set K3 : ℝ := momentCumulantBound μ 3
  have hM_herm (ω : Ω) : (M ω).IsHermitian := isHermitian_interp H.hdata ω
  have hM_meas : Measurable M := measurable_interp H.hdata
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr H.hN
  have hsNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hsN1 : (Real.sqrt N)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast H.hN))
  have hMgl1 : 1 ≤ M_gl := le_max_left 1 z.im⁻¹
  have hMgl_im : z.im⁻¹ ≤ M_gl := le_max_right 1 z.im⁻¹
  have hC0 := H.hC0; have hC1 := H.hC1; have hC2 := H.hC2; have hCgl := H.hCgl
  have hδ_pos := H.hδ_pos
  have hK3_nn : 0 ≤ K3 :=
    momentCumulantBound_nonneg (L := 3) (fun r _ ↦ H.hdata.hμ_nonneg r) le_rfl
  have hNs3 : (N : ℝ) * (Real.sqrt N)⁻¹ ^ 3 = (Real.sqrt N)⁻¹ := by
    calc (N : ℝ) * (Real.sqrt N)⁻¹ ^ 3 = (Real.sqrt N) ^ 2 * (Real.sqrt N)⁻¹ ^ 3 := by
          rw [Real.sq_sqrt hNpos.le]
      _ = (Real.sqrt N)⁻¹ := by field_simp [hsNpos.ne']
  have hs3_le_invN : (Real.sqrt N)⁻¹ ^ 3 ≤ (N : ℝ)⁻¹ := by
    have hsq : (Real.sqrt N)⁻¹ ^ 2 = (N : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hNpos.le]
    calc (Real.sqrt N)⁻¹ ^ 3 = (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ ^ 2 := by ring
      _ ≤ 1 * (N : ℝ)⁻¹ := by rw [hsq]; exact mul_le_mul_of_nonneg_right hsN1 (by positivity)
      _ = (N : ℝ)⁻¹ := one_mul _
  have hcum (X : Ω → ℝ) (hmom : ∀ r, ∫ ω, |Real.sqrt N * X ω| ^ r ∂P ≤ μ r) :
      |Real.cos θ ^ 3 * momentCumulant (fun r ↦ ∫ ω, X ω ^ r ∂P) 3 /
        ((2 : ℕ).factorial : ℝ)| ≤ (1 / 2 : ℝ) * K3 * (Real.sqrt N)⁻¹ ^ 3 := by
    rw [abs_div, abs_mul, abs_pow, show ((2 : ℕ).factorial : ℝ) = 2 by norm_num,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |Real.cos θ| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
    linarith only [(mul_le_of_le_one_left (abs_nonneg _) h1).trans
      (abs_momentCumulant_coord_le H.hN H.hdata.hμ_nonneg hmom 3)]
  have hd2_glob (ω : Ω) (j : Fin N) (B : Matrix (Fin N) (Fin N) ℂ) (hB : B = S j ∨ B = Sk j) :
      ‖iteratedDeriv 2 (fun t : ℝ ↦ φ (M ω + t • B) * (M ω + t • B - z • 1)⁻¹ j k) 0‖ ≤
        32 * (C0 + C_gl) * M_gl ^ 4 := by
    have hraw := norm_iteratedDeriv_test_mul_resolvent_le H.hz_im.ne' k hB hC0 hCgl hMgl1 (M ω) 0
      (H.hφ_cd B (isHermitian_symmOrSkew hB) (M ω))
      (by simpa only [zero_smul, add_zero] using H.hφ_bdd (M ω))
      (fun r hr1 hr3 ↦ H.hφ_glob j B hB (M ω) 0 r hr1 hr3)
      (fun u v ↦ by
        simpa only [zero_smul, add_zero] using
          (norm_resolvent_apply_le_inv_im (isHermitian_hermPart (M ω)) H.hz_im u v).trans hMgl_im)
      (m := 2) (by omega)
    simp only [hermPart_eq_self (hM_herm ω)] at hraw
    have hpow : M_gl ^ (2 + 1) ≤ M_gl ^ 4 := pow_le_pow_right₀ hMgl1 (by omega)
    rw [show ((2 : ℕ).factorial : ℝ) * 4 ^ 2 = 32 by norm_num] at hraw
    exact hraw.trans (by gcongr)
  have hd2_edge (ω : Ω) (hω : ω ∈ E_edge) (j : Fin N) (hja : j ≠ a)
      (B : Matrix (Fin N) (Fin N) ℂ) (hB : B = S j ∨ B = Sk j) :
      ‖iteratedDeriv 2 (fun t : ℝ ↦ φ (M ω + t • B) * (M ω + t • B - z • 1)⁻¹ j k) 0‖ ≤
        (48 * C0 + 32 * C1 * (pts.card : ℝ) + 2 * C2) * δ_G +
          (if j = k then 32 * C0 else 0) := by
    have hBh := isHermitian_symmOrSkew hB
    obtain ⟨hsupp, hBaj, hBja⟩ := rankTwo_supp_and_norm hB
    have hG2 (u v : Fin N) : ‖(M ω - z • 1)⁻¹ u v‖ ≤ 2 :=
      norm_resolvent_le_two_of_edge H.hδ_le (H.hE_diag ω hω z H.hz_mem)
        (H.hE_off ω hω z H.hz_mem) u v
    have hcd0 : ContDiff ℝ (2 : ℕ∞) (fun t : ℝ ↦ φ (M ω + t • B)) := by
      simpa only [hermPart_eq_self (hM_herm ω)] using
        (H.hφ_cd B hBh (M ω)).of_le (by exact_mod_cast (by omega : 2 ≤ 3))
    have hcd1 : ContDiff ℝ (2 : ℕ∞) (fun t : ℝ ↦ (M ω + t • B - z • 1)⁻¹ j k) :=
      (by simpa [Matrix.perturbedResolvent_def] using
        Matrix.contDiff_perturbedResolvent_apply (hM_herm ω) hBh H.hz_im.ne' j k :
          ContDiff ℝ (⊤ : ℕ∞) _).of_le (by simp)
    rw [iteratedDeriv_two_mul_complex hcd0 hcd1]; simp only [zero_smul, add_zero]
    have hφ0 : ‖φ (M ω)‖ ≤ C0 := by simpa only [hermPart_eq_self (hM_herm ω)] using H.hφ_bdd (M ω)
    have htA : ‖φ (M ω) * iteratedDeriv 2 (fun t : ℝ ↦ (M ω + t • B - z • 1)⁻¹ j k) 0‖ ≤
        48 * C0 * δ_G + (if j = k then 32 * C0 else 0) := by
      rw [norm_mul]
      have hward := norm_iteratedDeriv_two_resolvent_apply_ward_le (M := 2) (hM_herm ω)
        H.hz_im.ne' hja.symm hB (by norm_num) hG2 k
      have hja_bd : ‖(M ω - z • 1)⁻¹ j a‖ ≤ δ_G := H.hE_off ω hω z H.hz_mem j a hja
      have haj_bd : ‖(M ω - z • 1)⁻¹ a j‖ ≤ δ_G := H.hE_off ω hω z H.hz_mem a j hja.symm
      have hjk_bd : ‖(M ω - z • 1)⁻¹ j k‖ ≤ δ_G + (if j = k then 2 else 0) := by
        by_cases hjk : j = k
        · simp only [hjk, ↓reduceIte]; linarith only [hG2 k k, hδ_pos]
        · simp only [hjk, ↓reduceIte, add_zero]; exact H.hE_off ω hω z H.hz_mem j k hjk
      have h3 : ‖iteratedDeriv 2 (fun t : ℝ ↦ (M ω + t • B - z • 1)⁻¹ j k) 0‖ ≤
          16 * (3 * δ_G + (if j = k then 2 else 0)) := by
        linarith only [hward, hja_bd, haj_bd, hjk_bd]
      exact (mul_le_mul hφ0 h3 (norm_nonneg _) hC0).trans_eq (by split_ifs <;> ring)
    have htB : ‖2 * (deriv (fun t : ℝ ↦ φ (M ω + t • B)) 0 *
        deriv (fun t : ℝ ↦ (M ω + t • B - z • 1)⁻¹ j k) 0)‖ ≤
        32 * C1 * (pts.card : ℝ) * δ_G := by
      rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hdφ : ‖deriv (fun t : ℝ ↦ φ (M ω + t • B)) 0‖ ≤ 2 * C1 * (pts.card : ℝ) * δ_G := by
        refine (H.hφ_d1_ward ω hω j hja B hB).trans ?_
        have hsum : ∑ w ∈ pts, (‖(M ω - w • 1)⁻¹ j a‖ + ‖(M ω - w • 1)⁻¹ a j‖) ≤
            ∑ _w ∈ pts, (2 * δ_G) := Finset.sum_le_sum fun w hw ↦ by
          linarith only [H.hE_off ω hω w hw j a hja, H.hE_off ω hω w hw a j hja.symm]
        have hsum' : ∑ w ∈ pts, (‖(M ω - w • 1)⁻¹ j a‖ + ‖(M ω - w • 1)⁻¹ a j‖) ≤
            (pts.card : ℝ) * (2 * δ_G) :=
          hsum.trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        exact (mul_le_mul_of_nonneg_left hsum' hC1).trans_eq (by ring)
      have hdG : ‖deriv (fun t : ℝ ↦ (M ω + t • B - z • 1)⁻¹ j k) 0‖ ≤ 8 := by
        have h := norm_iteratedDeriv_resolvent_apply_le_of_entry_bound (M := 2) (hM_herm ω) hBh
          H.hz_im.ne' (by norm_num) hsupp hBaj hBja 1 0
          (by simpa only [zero_smul, add_zero] using hG2) j k
        rw [iteratedDeriv_one] at h; norm_num at h; exact h
      calc 2 * (‖deriv (fun t : ℝ ↦ φ (M ω + t • B)) 0‖ *
              ‖deriv (fun t : ℝ ↦ (M ω + t • B - z • 1)⁻¹ j k) 0‖)
          ≤ 2 * ((2 * C1 * (pts.card : ℝ) * δ_G) * 8) := by gcongr
        _ = 32 * C1 * (pts.card : ℝ) * δ_G := by ring
    have htC : ‖iteratedDeriv 2 (fun t : ℝ ↦ φ (M ω + t • B)) 0 * (M ω - z • 1)⁻¹ j k‖ ≤
        2 * C2 * δ_G := by
      rw [norm_mul]
      exact (mul_le_mul (H.hφ_d2_edge ω hω j hja B hB) (hG2 j k) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    linarith only [htA, htB, htC]
  have hint_norm (j : Fin N) (B : Matrix (Fin N) (Fin N) ℂ) (hB : B = S j ∨ B = Sk j) :
      Integrable (fun ω ↦
        ‖iteratedDeriv 2 (fun t : ℝ ↦ φ (M ω + t • B) * (M ω + t • B - z • 1)⁻¹ j k) 0‖) P := by
    have hprod := prod_test_resolvent_contDiff_cont_bdd hC0 H.hz_im H.hφ_cd H.hφ_cont
      H.hφ_deriv_cont H.hφ_bdd H.hφ_deriv_bdd j k (L := 3) le_rfl
    have hcont := hprod.2.2.2.1 B (isHermitian_symmOrSkew hB) 2
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have hmeas : Measurable (fun ω ↦
        ‖iteratedDeriv 2 (fun t : ℝ ↦ φ (M ω + t • B) * (M ω + t • B - z • 1)⁻¹ j k) 0‖) := by
      rw [show (fun ω ↦
          ‖iteratedDeriv 2 (fun t : ℝ ↦ φ (M ω + t • B) * (M ω + t • B - z • 1)⁻¹ j k) 0‖) =
          fun ω ↦ ‖iteratedDeriv 2 (fun t : ℝ ↦
            φ (hermPart (M ω) + t • B) * (hermPart (M ω) + t • B - z • 1)⁻¹ j k) 0‖ from
        funext fun ω ↦ by rw [hermPart_eq_self (hM_herm ω)]]
      exact (continuous_norm.comp hcont).measurable.comp hM_meas
    refine (integrable_const (32 * (C0 + C_gl) * M_gl ^ 4)).mono' hmeas.aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hd2_glob ω j B hB)
  have hint_pair (j : Fin N) : Integrable (fun ω ↦
      ‖iteratedDeriv 2 (fun t : ℝ ↦ φ (M ω + t • S j) * (M ω + t • S j - z • 1)⁻¹ j k) 0‖ +
        ‖iteratedDeriv 2 (fun t : ℝ ↦ φ (M ω + t • Sk j) * (M ω + t • Sk j - z • 1)⁻¹ j k) 0‖)
      P :=
    (hint_norm j _ (Or.inl rfl)).add (hint_norm j _ (Or.inr rfl))
  let g_sum : Ω → ℝ := fun ω ↦
    (Real.sqrt N)⁻¹ ^ 3 * ∑ j ∈ Finset.univ.erase a,
      (‖iteratedDeriv 2 (fun t : ℝ ↦ φ (M ω + t • S j) * (M ω + t • S j - z • 1)⁻¹ j k) 0‖ +
        ‖iteratedDeriv 2 (fun t : ℝ ↦ φ (M ω + t • Sk j) * (M ω + t • Sk j - z • 1)⁻¹ j k) 0‖)
  have hg_int : Integrable g_sum P :=
    (integrable_finsetSum _ fun j _ ↦ hint_pair j).const_mul _
  have hsum_le_int :
      ‖∑ j ∈ Finset.univ.erase a, offDiagSecondTerm P A M θ φ z a k j‖ ≤
        (1 / 2 : ℝ) * K3 * ∫ ω, g_sum ω ∂P := by
    refine (norm_sum_le _ _).trans ?_
    have hstep : ∑ j ∈ Finset.univ.erase a, ‖offDiagSecondTerm P A M θ φ z a k j‖ ≤
        ∑ j ∈ Finset.univ.erase a, (1 / 2 : ℝ) * K3 * (Real.sqrt N)⁻¹ ^ 3 *
          (∫ ω, ‖iteratedDeriv 2 (fun t : ℝ ↦
              φ (M ω + t • S j) * (M ω + t • S j - z • 1)⁻¹ j k) 0‖ ∂P +
            ∫ ω, ‖iteratedDeriv 2 (fun t : ℝ ↦
              φ (M ω + t • Sk j) * (M ω + t • Sk j - z • 1)⁻¹ j k) 0‖ ∂P) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      dsimp only [offDiagSecondTerm]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |Real.cos θ ^ 3 * momentCumulant (fun r ↦ ∫ ω, (A ω a j).re ^ r ∂P) 3 /
            ((2 : ℕ).factorial : ℝ)| *
          ‖∫ ω, iteratedDeriv 2 (fun t : ℝ ↦
            φ (M ω + t • S j) * (M ω + t • S j - z • 1)⁻¹ j k) 0 ∂P‖ ≤
          (1 / 2 : ℝ) * K3 * (Real.sqrt N)⁻¹ ^ 3 *
            ∫ ω, ‖iteratedDeriv 2 (fun t : ℝ ↦
              φ (M ω + t • S j) * (M ω + t • S j - z • 1)⁻¹ j k) 0‖ ∂P :=
        mul_le_mul (hcum _ fun r ↦ H.hdata.hA_re_mom r a j) (norm_integral_le_integral_norm _)
          (norm_nonneg _) (by positivity)
      have h2 : |Real.cos θ ^ 3 * momentCumulant (fun r ↦ ∫ ω, (A ω a j).im ^ r ∂P) 3 /
            ((2 : ℕ).factorial : ℝ)| *
          ‖∫ ω, iteratedDeriv 2 (fun t : ℝ ↦
            φ (M ω + t • Sk j) * (M ω + t • Sk j - z • 1)⁻¹ j k) 0 ∂P‖ ≤
          (1 / 2 : ℝ) * K3 * (Real.sqrt N)⁻¹ ^ 3 *
            ∫ ω, ‖iteratedDeriv 2 (fun t : ℝ ↦
              φ (M ω + t • Sk j) * (M ω + t • Sk j - z • 1)⁻¹ j k) 0‖ ∂P :=
        mul_le_mul (hcum _ fun r ↦ H.hdata.hA_im_mom r a j) (norm_integral_le_integral_norm _)
          (norm_nonneg _) (by positivity)
      linarith only [h1, h2]
    refine hstep.trans_eq ?_
    dsimp only [g_sum]
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hint_pair j]
    simp_rw [integral_add (hint_norm _ _ (Or.inl rfl)) (hint_norm _ _ (Or.inr rfl)),
      mul_assoc, ← Finset.mul_sum]
  have hcard : ((Finset.univ.erase a).card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_erase_le.trans_eq (by simp))
  have hg_bd : ∫ ω, g_sum ω ∂P ≤
      2 * ((48 * C0 + 32 * C1 * (pts.card : ℝ) + 2 * C2) * (Real.sqrt N)⁻¹ * δ_G +
        32 * C0 * (N : ℝ)⁻¹) +
      2 * (32 * (C0 + C_gl) * M_gl ^ 4) * P.real E_edgeᶜ := by
    refine integral_le_good_bad H.hE_meas hg_int (fun ω hω ↦ ?_) (fun ω ↦ ?_)
    · dsimp only [g_sum]
      have hsum_e : ∑ j ∈ Finset.univ.erase a,
          (‖iteratedDeriv 2 (fun t : ℝ ↦ φ (M ω + t • S j) * (M ω + t • S j - z • 1)⁻¹ j k) 0‖ +
            ‖iteratedDeriv 2 (fun t : ℝ ↦
              φ (M ω + t • Sk j) * (M ω + t • Sk j - z • 1)⁻¹ j k) 0‖) ≤
          2 * ((N : ℝ) * ((48 * C0 + 32 * C1 * (pts.card : ℝ) + 2 * C2) * δ_G) + 32 * C0) := by
        have hstep := Finset.sum_le_sum (s := Finset.univ.erase a) fun j hj ↦ by
          have hja := Finset.ne_of_mem_erase hj
          exact add_le_add (hd2_edge ω hω j hja _ (Or.inl rfl))
            (hd2_edge ω hω j hja _ (Or.inr rfl))
        refine hstep.trans ?_
        have hite :
            ∑ j ∈ Finset.univ.erase a, (if j = k then 32 * C0 else (0 : ℝ)) ≤ 32 * C0 := by
          by_cases hk : k ∈ Finset.univ.erase a
          · rw [Finset.sum_ite_eq' _ k]; simp [hk]
          · rw [Finset.sum_ite_eq' _ k]; simp only [hk, ↓reduceIte]; positivity
        have hrew : ∑ j ∈ Finset.univ.erase a,
            (((48 * C0 + 32 * C1 * (pts.card : ℝ) + 2 * C2) * δ_G +
                if j = k then 32 * C0 else 0) +
              ((48 * C0 + 32 * C1 * (pts.card : ℝ) + 2 * C2) * δ_G +
                if j = k then 32 * C0 else 0)) =
            2 * (((Finset.univ.erase a).card : ℝ) *
              ((48 * C0 + 32 * C1 * (pts.card : ℝ) + 2 * C2) * δ_G) +
              ∑ j ∈ Finset.univ.erase a, (if j = k then 32 * C0 else (0 : ℝ))) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
        rw [hrew]
        have hconst_nn : 0 ≤ (48 * C0 + 32 * C1 * (pts.card : ℝ) + 2 * C2) * δ_G := by positivity
        nlinarith only [hcard, hite, hconst_nn]
      calc (Real.sqrt N)⁻¹ ^ 3 * ∑ j ∈ Finset.univ.erase a, _
          ≤ (Real.sqrt N)⁻¹ ^ 3 *
              (2 * ((N : ℝ) * ((48 * C0 + 32 * C1 * (pts.card : ℝ) + 2 * C2) * δ_G) +
                32 * C0)) := mul_le_mul_of_nonneg_left hsum_e (by positivity)
        _ = 2 * (((N : ℝ) * (Real.sqrt N)⁻¹ ^ 3) *
              ((48 * C0 + 32 * C1 * (pts.card : ℝ) + 2 * C2) * δ_G) +
              32 * C0 * (Real.sqrt N)⁻¹ ^ 3) := by ring
        _ ≤ 2 * ((48 * C0 + 32 * C1 * (pts.card : ℝ) + 2 * C2) * (Real.sqrt N)⁻¹ * δ_G +
              32 * C0 * (N : ℝ)⁻¹) := by
            rw [hNs3]
            have h32 := mul_le_mul_of_nonneg_left hs3_le_invN (by positivity : (0 : ℝ) ≤ 32 * C0)
            linarith only [h32]
    · have hsum_g : ∑ j ∈ Finset.univ.erase a,
          (‖iteratedDeriv 2 (fun t : ℝ ↦ φ (M ω + t • S j) * (M ω + t • S j - z • 1)⁻¹ j k) 0‖ +
            ‖iteratedDeriv 2 (fun t : ℝ ↦
              φ (M ω + t • Sk j) * (M ω + t • Sk j - z • 1)⁻¹ j k) 0‖) ≤
          (N : ℝ) * (2 * (32 * (C0 + C_gl) * M_gl ^ 4)) := by
        calc ∑ j ∈ Finset.univ.erase a, _
            ≤ ∑ _j ∈ Finset.univ.erase a, (2 * (32 * (C0 + C_gl) * M_gl ^ 4)) :=
              Finset.sum_le_sum fun j _ ↦ by
                linarith only [hd2_glob ω j _ (Or.inl rfl), hd2_glob ω j _ (Or.inr rfl)]
          _ ≤ (N : ℝ) * (2 * (32 * (C0 + C_gl) * M_gl ^ 4)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right hcard (by positivity)
      have hgb : g_sum ω ≤ 2 * (32 * (C0 + C_gl) * M_gl ^ 4) := by
        calc g_sum ω
            ≤ (Real.sqrt N)⁻¹ ^ 3 * ((N : ℝ) * (2 * (32 * (C0 + C_gl) * M_gl ^ 4))) :=
              mul_le_mul_of_nonneg_left hsum_g (by positivity)
          _ = ((N : ℝ) * (Real.sqrt N)⁻¹ ^ 3) * (2 * (32 * (C0 + C_gl) * M_gl ^ 4)) := by ring
          _ ≤ 1 * (2 * (32 * (C0 + C_gl) * M_gl ^ 4)) := by
              rw [hNs3]; exact mul_le_mul_of_nonneg_right hsN1 (by positivity)
          _ = 2 * (32 * (C0 + C_gl) * M_gl ^ 4) := one_mul _
      have hnn : 0 ≤ 2 * ((48 * C0 + 32 * C1 * (pts.card : ℝ) + 2 * C2) * (Real.sqrt N)⁻¹ * δ_G +
          32 * C0 * (N : ℝ)⁻¹) := by positivity
      linarith only [hgb, hnn]
  exact hsum_le_int.trans ((mul_le_mul_of_nonneg_left hg_bd (by positivity)).trans_eq (by ring))

private lemma norm_integral_offDiag_sum_sub_le
    (H : EdgeTestHyp P A G θ c₂ R μ z a k pts E_edge δ_G φ C0 C1 C2 C3 C_gl) :
    let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    ‖(∑ j ∈ Finset.univ.erase a, ∫ ω, M ω a j * (φ (M ω) * (M ω - z • 1)⁻¹ j k) ∂P) -
      (∑ j ∈ Finset.univ.erase a, offDiagFirstTerm P M φ z a k j) -
      (∑ j ∈ Finset.univ.erase a, offDiagSecondTerm P A M θ φ z a k j)‖ ≤
      2 * cumulantRemConst 3 μ *
        (384 * 8 ^ 4 * (C0 + C3) * (N : ℝ)⁻¹ +
          384 * (C0 + C_gl) * (max 1 z.im⁻¹) ^ 4 * P.real E_edgeᶜ) := by
  intro M
  set M_gl : ℝ := max 1 z.im⁻¹
  set K_good : ℝ := 384 * 8 ^ 4 * (C0 + C3)
  set K_bad : ℝ := 384 * (C0 + C_gl) * M_gl ^ 4
  have hM_herm (ω : Ω) : (M ω).IsHermitian := isHermitian_interp H.hdata ω
  have hM_meas : Measurable M := measurable_interp H.hdata
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr H.hN
  have hN1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast H.hN)
  have hpts_ne : ∀ w ∈ pts, w.im ≠ 0 := fun w hw ↦ (lt_of_lt_of_le H.hz_im (H.hpts_im w hw)).ne'
  have hE_good (ω : Ω) (hω : ω ∈ E_edge) : M ω ∈ multiPointGoodHermSet N pts 2 :=
    H.mem_goodHermAll hω
  have hC0 := H.hC0; have hC3 := H.hC3; have hCgl := H.hCgl
  have hKg_nn : 0 ≤ K_good := by positivity
  have hKb_nn : 0 ≤ K_bad := by positivity
  have hKg3 : ((3 : ℕ).factorial : ℝ) * 4 ^ 3 * 8 ^ (3 + 1) * (C0 + C3) ≤ K_good := by
    dsimp only [K_good]; norm_num
  have hKb3 : ((3 : ℕ).factorial : ℝ) * 4 ^ 3 * (C0 + C_gl) * M_gl ^ 4 ≤ K_bad := by
    dsimp only [K_bad]; norm_num
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm (j : Fin N) (hj : j ∈ Finset.univ.erase a) :
      ‖∫ ω, M ω a j * (φ (M ω) * (M ω - z • 1)⁻¹ j k) ∂P -
        offDiagFirstTerm P M φ z a k j - offDiagSecondTerm P A M θ φ z a k j‖ ≤
        2 * (K_good + K_bad * P.real E_edgeᶜ) *
          (cumulantRemConst 3 μ * (Real.sqrt N)⁻¹ ^ 4) := by
    have haj : a ≠ j := (Finset.ne_of_mem_erase hj).symm
    let f : Matrix (Fin N) (Fin N) ℂ → ℂ := fun Y ↦ φ Y * (Y - z • 1)⁻¹ j k
    let F : Matrix (Fin N) (Fin N) ℂ → ℝ :=
      fun Y ↦ K_good + (multiPointGoodHermSet N pts 4)ᶜ.indicator (fun _ ↦ K_bad) Y
    have hprod := prod_test_resolvent_contDiff_cont_bdd hC0 H.hz_im H.hφ_cd H.hφ_cont
      H.hφ_deriv_cont H.hφ_bdd H.hφ_deriv_bdd j k (L := 3) le_rfl
    have hAre_bd (ω : Ω) : |Real.cos θ * (A ω a j).re| ≤ R := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)).trans
        (H.hdata.hA_re_bound ω a j)
    have hAim_bd (ω : Ω) : |Real.cos θ * (A ω a j).im| ≤ R := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)).trans
        (H.hdata.hA_im_bound ω a j)
    have hF_S := integral_multiPointGoodHermSet_indicator_le P (B := Matrix.symmElementary a j)
      (Or.inl rfl) hpts_ne H.hE_meas hE_good hKg_nn hKb_nn hM_herm hM_meas
      (Complex.continuous_re.measurable.comp (H.hdata.hA_meas a j)) hAre_bd H.hR_small
    have hF_Sk := integral_multiPointGoodHermSet_indicator_le P
      (B := Matrix.skewHermitianElementary a j) (Or.inr rfl) hpts_ne H.hE_meas hE_good hKg_nn
      hKb_nn hM_herm hM_meas (Complex.continuous_im.measurable.comp (H.hdata.hA_meas a j))
      hAim_bd H.hR_small
    have hexp := norm_integral_mul_offDiag_sub_expansion_le (f := f) (M_S := F) (M_A := F)
      H.hdata haj (L := 3) (by omega)
      hprod.1 hprod.2.1 hprod.2.2.1 hprod.2.2.2.1 hprod.2.2.2.2
      hF_S.1 hF_Sk.1 ⟨K_good + K_bad, hF_S.2.1⟩ ⟨K_good + K_bad, hF_Sk.2.1⟩
      (fun Y t ht ↦ norm_iteratedDeriv_test_mul_resolvent_indicator_le H.hR_small H.hz_im H.hz_mem
        H.hpts_im hC0 hC3 hCgl k (Or.inl rfl) (H.hφ_cd _ (Matrix.isHermitian_symmElementary a j))
        H.hφ_bdd (H.hφ_good j _ (Or.inl rfl)) (H.hφ_glob j _ (Or.inl rfl)) (m := 3) le_rfl
        hKg3 hKb3 Y t ht)
      (fun Y t ht ↦ norm_iteratedDeriv_test_mul_resolvent_indicator_le H.hR_small H.hz_im H.hz_mem
        H.hpts_im hC0 hC3 hCgl k (Or.inr rfl)
        (H.hφ_cd _ (Matrix.isHermitian_skewHermitianElementary a j)) H.hφ_bdd
        (H.hφ_good j _ (Or.inr rfl)) (H.hφ_glob j _ (Or.inr rfl)) (m := 3) le_rfl
        hKg3 hKb3 Y t ht)
    have hIco : Finset.Ico 2 3 = {2} := by decide
    simp only [hIco, Finset.sum_singleton] at hexp
    have hR1 := cumulantRemainderCoeff_coord_le H.hN H.hdata.hμ_nonneg
      (fun r ↦ H.hdata.hA_re_mom r a j) 3
    have hR2 := cumulantRemainderCoeff_coord_le H.hN H.hdata.hμ_nonneg
      (fun r ↦ H.hdata.hA_im_mom r a j) 3
    have hR1_nn : 0 ≤ cumulantRemainderCoeff 3 (fun r ↦ ∫ ω, (A ω a j).re ^ r ∂P)
        (fun r ↦ ∫ ω, |(A ω a j).re| ^ r ∂P) :=
      cumulantRemainderCoeff_nonneg 3 _ fun r ↦
        integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) r
    have hR2_nn : 0 ≤ cumulantRemainderCoeff 3 (fun r ↦ ∫ ω, (A ω a j).im ^ r ∂P)
        (fun r ↦ ∫ ω, |(A ω a j).im| ^ r ∂P) :=
      cumulantRemainderCoeff_nonneg 3 _ fun r ↦
        integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) r
    have hM1 := mul_le_mul hF_S.2.2 hR1 hR1_nn (by positivity)
    have hM2 := mul_le_mul hF_Sk.2.2 hR2 hR2_nn (by positivity)
    change ‖∫ ω, M ω a j * f (M ω) ∂P - offDiagFirstTerm P M φ z a k j -
      offDiagSecondTerm P A M θ φ z a k j‖ ≤ _
    dsimp only [offDiagFirstTerm, offDiagSecondTerm]
    exact hexp.trans ((add_le_add hM1 hM2).trans_eq (by ring))
  have hcard : ((Finset.univ.erase a).card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_erase_le.trans_eq (by simp))
  have hNs4 : (N : ℝ) * (Real.sqrt N)⁻¹ ^ 4 = (N : ℝ)⁻¹ := by
    have hsq : (Real.sqrt N)⁻¹ ^ 2 = (N : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hNpos.le]
    have h4 : (Real.sqrt N)⁻¹ ^ 4 = (N : ℝ)⁻¹ ^ 2 := by
      calc (Real.sqrt N)⁻¹ ^ 4 = ((Real.sqrt N)⁻¹ ^ 2) ^ 2 := by ring
        _ = (N : ℝ)⁻¹ ^ 2 := by rw [hsq]
    rw [h4]; field_simp [hNpos.ne']
  have hrem_nn : 0 ≤ cumulantRemConst 3 μ := cumulantRemConst_nonneg 3 H.hdata.hμ_nonneg
  calc ∑ j ∈ Finset.univ.erase a, _
      ≤ ∑ _j ∈ Finset.univ.erase a,
          2 * (K_good + K_bad * P.real E_edgeᶜ) *
            (cumulantRemConst 3 μ * (Real.sqrt N)⁻¹ ^ 4) := Finset.sum_le_sum hterm
    _ ≤ (N : ℝ) * (2 * (K_good + K_bad * P.real E_edgeᶜ) *
          (cumulantRemConst 3 μ * (Real.sqrt N)⁻¹ ^ 4)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * cumulantRemConst 3 μ *
          (K_good * ((N : ℝ) * (Real.sqrt N)⁻¹ ^ 4) +
            K_bad * P.real E_edgeᶜ * ((N : ℝ) * (Real.sqrt N)⁻¹ ^ 4)) := by ring
    _ ≤ 2 * cumulantRemConst 3 μ * (K_good * (N : ℝ)⁻¹ + K_bad * P.real E_edgeᶜ * 1) := by
        rw [hNs4]; gcongr
    _ = 2 * cumulantRemConst 3 μ *
          (384 * 8 ^ 4 * (C0 + C3) * (N : ℝ)⁻¹ +
            384 * (C0 + C_gl) * M_gl ^ 4 * P.real E_edgeᶜ) := by
        dsimp only [K_good, K_bad]; ring

private lemma norm_integral_diag_le
    (H : EdgeTestHyp P A G θ c₂ R μ z a k pts E_edge δ_G φ C0 C1 C2 C3 C_gl) :
    let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    ‖∫ ω, M ω a a * (φ (M ω) * (M ω - z • 1)⁻¹ a k) ∂P‖ ≤
      (c₂ + 1) * ((4 * C0 + C1 * (pts.card : ℝ)) * (N : ℝ)⁻¹ +
        (C0 + C_gl) * (max 1 z.im⁻¹) ^ 4 * P.real E_edgeᶜ) +
      cumulantRemConst 2 μ *
        (32 * 8 ^ 3 * (C0 + C3) * (N : ℝ)⁻¹ +
          32 * (C0 + C_gl) * (max 1 z.im⁻¹) ^ 4 * P.real E_edgeᶜ) := by
  intro M
  set M_gl : ℝ := max 1 z.im⁻¹
  set K_good : ℝ := 32 * 8 ^ 3 * (C0 + C3)
  set K_bad : ℝ := 32 * (C0 + C_gl) * M_gl ^ 4
  have hM_herm (ω : Ω) : (M ω).IsHermitian := isHermitian_interp H.hdata ω
  have hM_meas : Measurable M := measurable_interp H.hdata
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr H.hN
  have hN1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast H.hN)
  have hsN1 : (Real.sqrt N)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast H.hN))
  have hs3_le_invN : (Real.sqrt N)⁻¹ ^ 3 ≤ (N : ℝ)⁻¹ := by
    have hsq : (Real.sqrt N)⁻¹ ^ 2 = (N : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hNpos.le]
    calc (Real.sqrt N)⁻¹ ^ 3 = (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ ^ 2 := by ring
      _ ≤ 1 * (N : ℝ)⁻¹ := by rw [hsq]; exact mul_le_mul_of_nonneg_right hsN1 (by positivity)
      _ = (N : ℝ)⁻¹ := one_mul _
  have hMgl1 : 1 ≤ M_gl := le_max_left 1 z.im⁻¹
  have hMgl_im : z.im⁻¹ ≤ M_gl := le_max_right 1 z.im⁻¹
  have hpts_ne : ∀ w ∈ pts, w.im ≠ 0 := fun w hw ↦ (lt_of_lt_of_le H.hz_im (H.hpts_im w hw)).ne'
  have hcard1 : (1 : ℝ) ≤ (pts.card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr ⟨z, H.hz_mem⟩
  have hC0 := H.hC0; have hC1 := H.hC1; have hC3 := H.hC3; have hCgl := H.hCgl
  have hKg_nn : 0 ≤ K_good := by positivity
  have hKb_nn : 0 ≤ K_bad := by positivity
  have hKg2 : ((2 : ℕ).factorial : ℝ) * 4 ^ 2 * 8 ^ (2 + 1) * (C0 + C3) ≤ K_good := by
    dsimp only [K_good]; norm_num
  have hKb2 : ((2 : ℕ).factorial : ℝ) * 4 ^ 2 * (C0 + C_gl) * M_gl ^ 4 ≤ K_bad := by
    dsimp only [K_bad]; norm_num
  let S := Matrix.symmElementary a a
  have hS_herm : S.IsHermitian := Matrix.isHermitian_symmElementary a a
  let f : Matrix (Fin N) (Fin N) ℂ → ℂ := fun Y ↦ φ Y * (Y - z • 1)⁻¹ a k
  let F : Matrix (Fin N) (Fin N) ℂ → ℝ :=
    fun Y ↦ K_good + (multiPointGoodHermSet N pts 4)ᶜ.indicator (fun _ ↦ K_bad) Y
  have hAre_bd (ω : Ω) : |Real.cos θ * (A ω a a).re| ≤ R := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)).trans
      (H.hdata.hA_re_bound ω a a)
  have hF_S := integral_multiPointGoodHermSet_indicator_le P (B := S) (Or.inl rfl) hpts_ne H.hE_meas
    (fun ω hω ↦ H.mem_goodHermAll hω) hKg_nn hKb_nn hM_herm hM_meas
    (Complex.continuous_re.measurable.comp (H.hdata.hA_meas a a)) hAre_bd H.hR_small
  have hprod := prod_test_resolvent_contDiff_cont_bdd hC0 H.hz_im H.hφ_cd H.hφ_cont H.hφ_deriv_cont
    H.hφ_bdd H.hφ_deriv_bdd a k (L := 2) (by omega)
  have hexp := norm_integral_mul_diag_sub_expansion_le (f := f) (M_S := F) H.hdata a (L := 2)
    le_rfl (hprod.1 S hS_herm) hprod.2.1 hprod.2.2.1 (hprod.2.2.2.1 S hS_herm)
    (hprod.2.2.2.2 S hS_herm) hF_S.1 ⟨K_good + K_bad, hF_S.2.1⟩
    (fun Y t ht ↦ norm_iteratedDeriv_test_mul_resolvent_indicator_le H.hR_small H.hz_im H.hz_mem
      H.hpts_im hC0 hC3 hCgl k (Or.inl rfl) (H.hφ_cd S hS_herm) H.hφ_bdd
      (H.hφ_good a S (Or.inl rfl)) (H.hφ_glob a S (Or.inl rfl)) (m := 2) (by omega)
      hKg2 hKb2 Y t ht)
  have hIco : Finset.Ico 2 2 = ∅ := by simp
  simp only [hIco, Finset.sum_empty, sub_zero] at hexp
  set va : ℝ := Real.cos θ ^ 2 * (∫ ω, (A ω a a).re ^ 2 ∂P) + Real.sin θ ^ 2 * (N : ℝ)⁻¹
  have hva_nn : 0 ≤ va :=
    add_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun ω ↦ sq_nonneg _)) (by positivity)
  have hva_le : va ≤ (c₂ + 1) * (N : ℝ)⁻¹ := by
    have h1 : Real.cos θ ^ 2 * ∫ ω, (A ω a a).re ^ 2 ∂P ≤ c₂ / (N : ℝ) :=
      (mul_le_of_le_one_left (integral_nonneg fun ω ↦ sq_nonneg _) (Real.cos_sq_le_one θ)).trans
        (H.hdata.hA_re_var_diag a)
    have h2 : Real.sin θ ^ 2 * (N : ℝ)⁻¹ ≤ (N : ℝ)⁻¹ :=
      mul_le_of_le_one_left (by positivity) (Real.sin_sq_le_one θ)
    have heq : c₂ / (N : ℝ) + (N : ℝ)⁻¹ = (c₂ + 1) * (N : ℝ)⁻¹ := by rw [div_eq_mul_inv]; ring
    linarith only [h1, h2, heq]
  let dFun : Ω → ℂ := fun ω ↦ deriv (fun t : ℝ ↦ f (M ω + t • S)) 0
  have hd_int : Integrable dFun P := by
    have hcont := hprod.2.2.2.1 S hS_herm 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    obtain ⟨Kd, hKd⟩ := hprod.2.2.2.2 S hS_herm 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    have heq : dFun = fun ω ↦ iteratedDeriv 1 (fun t : ℝ ↦ f (hermPart (M ω) + t • S)) 0 :=
      funext fun ω ↦ by dsimp only [dFun, f]; rw [iteratedDeriv_one, hermPart_eq_self (hM_herm ω)]
    rw [heq]
    exact (integrable_const Kd).mono' (hcont.measurable.comp hM_meas).aestronglyMeasurable
      (.of_forall fun ω ↦ hKd (M ω) 0)
  have hd_eq (ω : Ω) : dFun ω =
      deriv (fun t : ℝ ↦ φ (M ω + t • S)) 0 * (M ω - z • 1)⁻¹ a k +
        φ (M ω) * (-((M ω - z • 1)⁻¹ a a * (M ω - z • 1)⁻¹ a k)) := by
    dsimp only [dFun, f]
    rw [deriv_test_mul_resolvent_zero H.hz_im.ne' (hM_herm ω) hS_herm (H.hφ_cd S hS_herm (M ω)) a k,
      deriv_perturbedResolvent_symmElementary_self (hM_herm ω) H.hz_im.ne' a a k]
  have hd_bd : ‖∫ ω, dFun ω ∂P‖ ≤
      (4 * C0 + C1 * (pts.card : ℝ)) + (C0 + C_gl) * M_gl ^ 4 * P.real E_edgeᶜ := by
    refine norm_integral_le_good_bad H.hE_meas hd_int (by positivity) (fun ω hω ↦ ?_) (fun ω ↦ ?_)
    · rw [hd_eq ω]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_neg, norm_mul]
      have hφ0 : ‖φ (M ω)‖ ≤ C0 := by
        simpa only [hermPart_eq_self (hM_herm ω)] using H.hφ_bdd (M ω)
      have hGaa := norm_resolvent_le_two_of_edge H.hδ_le (H.hE_diag ω hω z H.hz_mem)
        (H.hE_off ω hω z H.hz_mem) a a
      have hGak : ‖(M ω - z • 1)⁻¹ a k‖ ≤ 1 :=
        (H.hE_off ω hω z H.hz_mem a k H.hak).trans (by linarith only [H.hδ_le])
      have h1 : ‖deriv (fun t : ℝ ↦ φ (M ω + t • S)) 0‖ * ‖(M ω - z • 1)⁻¹ a k‖ ≤
          C1 * (pts.card : ℝ) :=
        ((mul_le_mul (H.hφ_d1_diag ω hω) hGak (norm_nonneg _) hC1).trans_eq (mul_one C1)).trans
          (le_mul_of_one_le_right hC1 hcard1)
      have h2 : ‖φ (M ω)‖ * (‖(M ω - z • 1)⁻¹ a a‖ * ‖(M ω - z • 1)⁻¹ a k‖) ≤ C0 * (2 * 1) := by
        gcongr
      linarith only [h1, h2, hC0]
    · rw [hd_eq ω]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_neg, norm_mul]
      have hφ0 : ‖φ (M ω)‖ ≤ C0 := by
        simpa only [hermPart_eq_self (hM_herm ω)] using H.hφ_bdd (M ω)
      have hdφ : ‖deriv (fun t : ℝ ↦ φ (M ω + t • S)) 0‖ ≤ C_gl := by
        simpa only [iteratedDeriv_one, hermPart_eq_self (hM_herm ω)] using
          H.hφ_glob a S (Or.inl rfl) (M ω) 0 1 le_rfl (by omega)
      have hGaa : ‖(M ω - z • 1)⁻¹ a a‖ ≤ M_gl :=
        (norm_resolvent_apply_le_inv_im (hM_herm ω) H.hz_im a a).trans hMgl_im
      have hGak : ‖(M ω - z • 1)⁻¹ a k‖ ≤ M_gl :=
        (norm_resolvent_apply_le_inv_im (hM_herm ω) H.hz_im a k).trans hMgl_im
      have hpow1 : M_gl ≤ M_gl ^ 4 := by
        simpa only [pow_one] using pow_le_pow_right₀ hMgl1 (show 1 ≤ 4 by omega)
      have hpow2 : M_gl ^ 2 ≤ M_gl ^ 4 := pow_le_pow_right₀ hMgl1 (by omega)
      have h1 : ‖deriv (fun t : ℝ ↦ φ (M ω + t • S)) 0‖ * ‖(M ω - z • 1)⁻¹ a k‖ ≤
          C_gl * M_gl ^ 4 :=
        (mul_le_mul hdφ hGak (norm_nonneg _) hCgl).trans (mul_le_mul_of_nonneg_left hpow1 hCgl)
      have h2 : ‖φ (M ω)‖ * (‖(M ω - z • 1)⁻¹ a a‖ * ‖(M ω - z • 1)⁻¹ a k‖) ≤
          C0 * M_gl ^ 4 :=
        (show ‖φ (M ω)‖ * (‖(M ω - z • 1)⁻¹ a a‖ * ‖(M ω - z • 1)⁻¹ a k‖) ≤ C0 * (M_gl * M_gl)
          by gcongr).trans (by rw [show C0 * (M_gl * M_gl) = C0 * M_gl ^ 2 by ring]; gcongr)
      linarith only [h1, h2]
  have h1st : ‖(va : ℂ) * ∫ ω, dFun ω ∂P‖ ≤
      (c₂ + 1) * ((4 * C0 + C1 * (pts.card : ℝ)) * (N : ℝ)⁻¹ +
        (C0 + C_gl) * M_gl ^ 4 * P.real E_edgeᶜ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hva_nn]
    have hc2_nn : 0 ≤ c₂ + 1 := by linarith only [H.hdata.hc₂_nonneg]
    calc va * ‖∫ ω, dFun ω ∂P‖
        ≤ ((c₂ + 1) * (N : ℝ)⁻¹) *
            ((4 * C0 + C1 * (pts.card : ℝ)) + (C0 + C_gl) * M_gl ^ 4 * P.real E_edgeᶜ) :=
          mul_le_mul hva_le hd_bd (norm_nonneg _) (by positivity)
      _ = (c₂ + 1) * ((4 * C0 + C1 * (pts.card : ℝ)) * (N : ℝ)⁻¹ +
            (C0 + C_gl) * M_gl ^ 4 * P.real E_edgeᶜ * (N : ℝ)⁻¹) := by ring
      _ ≤ (c₂ + 1) * ((4 * C0 + C1 * (pts.card : ℝ)) * (N : ℝ)⁻¹ +
            (C0 + C_gl) * M_gl ^ 4 * P.real E_edgeᶜ * 1) := by gcongr
      _ = _ := by ring
  have hR2 := cumulantRemainderCoeff_coord_le H.hN H.hdata.hμ_nonneg
    (fun r ↦ H.hdata.hA_re_mom r a a) 2
  have hR2_nn : 0 ≤ cumulantRemainderCoeff 2 (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P)
      (fun r ↦ ∫ ω, |(A ω a a).re| ^ r ∂P) :=
    cumulantRemainderCoeff_nonneg 2 _ fun r ↦ integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) r
  have hrem_nn : 0 ≤ cumulantRemConst 2 μ := cumulantRemConst_nonneg 2 H.hdata.hμ_nonneg
  have hrem_bd :
      (∫ ω, F (M ω - (Real.cos θ * (A ω a a).re) • S) ∂P) *
        cumulantRemainderCoeff 2 (fun r ↦ ∫ ω, (A ω a a).re ^ r ∂P)
          (fun r ↦ ∫ ω, |(A ω a a).re| ^ r ∂P) ≤
        cumulantRemConst 2 μ *
          (32 * 8 ^ 3 * (C0 + C3) * (N : ℝ)⁻¹ +
            32 * (C0 + C_gl) * M_gl ^ 4 * P.real E_edgeᶜ) := by
    have hs3_1 : (Real.sqrt N)⁻¹ ^ 3 ≤ 1 := hs3_le_invN.trans hN1
    calc _ ≤ (K_good + K_bad * P.real E_edgeᶜ) *
            (cumulantRemConst 2 μ * (Real.sqrt N)⁻¹ ^ 3) :=
          mul_le_mul hF_S.2.2 hR2 hR2_nn (by positivity)
      _ = cumulantRemConst 2 μ *
            (K_good * (Real.sqrt N)⁻¹ ^ 3 + K_bad * P.real E_edgeᶜ * (Real.sqrt N)⁻¹ ^ 3) := by
          ring
      _ ≤ cumulantRemConst 2 μ * (K_good * (N : ℝ)⁻¹ + K_bad * P.real E_edgeᶜ * 1) := by gcongr
      _ = _ := by dsimp only [K_good, K_bad]; ring
  have htri : ‖∫ ω, M ω a a * f (M ω) ∂P‖ ≤
      ‖∫ ω, M ω a a * f (M ω) ∂P - (va : ℂ) * ∫ ω, dFun ω ∂P‖ +
      ‖(va : ℂ) * ∫ ω, dFun ω ∂P‖ := by
    simpa only [sub_add_cancel] using norm_add_le
      (∫ ω, M ω a a * f (M ω) ∂P - (va : ℂ) * ∫ ω, dFun ω ∂P) ((va : ℂ) * ∫ ω, dFun ω ∂P)
  have hexp' := hexp.trans hrem_bd
  linarith only [htri, hexp', h1st]

private lemma edgeUpgrade_combine_arith {c₂ K3 R2 R3 C0 C1p C2 C3 C_gl δ Nη sNδ invN B : ℝ}
    (hc2 : 0 ≤ c₂) (hK3 : 0 ≤ K3) (hR2 : 0 ≤ R2) (hR3 : 0 ≤ R3)
    (hC0 : 0 ≤ C0) (hC1p : 0 ≤ C1p) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hCgl : 0 ≤ C_gl)
    (hδ : 0 ≤ δ) (hNη : 0 ≤ Nη) (hsNδ : 0 ≤ sNδ) (hinvN : 0 ≤ invN) (hB : 0 ≤ B) :
    (C0 * δ + 2 * C0 * B) +
      (2 * C0 * invN + 2 * C1p * Nη + (C0 + C_gl) * B) +
      K3 * ((48 * C0 + 32 * C1p + 2 * C2) * sNδ + 32 * C0 * invN + 32 * (C0 + C_gl) * B) +
      2 * R3 * (384 * 8 ^ 4 * (C0 + C3) * invN + 384 * (C0 + C_gl) * B) +
      ((c₂ + 1) * ((4 * C0 + C1p) * invN + (C0 + C_gl) * B) +
        R2 * (32 * 8 ^ 3 * (C0 + C3) * invN + 32 * (C0 + C_gl) * B)) ≤
      (9 + 4 * c₂ + 48 * K3 + 32 * 8 ^ 3 * R2 + 768 * 8 ^ 4 * R3) *
        ((C0 + C1p + C2 + C3) * (δ + Nη + sNδ + invN) + (C0 + C_gl) * B) := by
  set SC := C0 + C1p + C2 + C3
  set Sδ := δ + Nη + sNδ + invN
  set Sbad := (C0 + C_gl) * B
  have h1 : C0 * δ + 2 * C0 * B ≤ SC * Sδ + 2 * Sbad := by
    nlinarith [mul_le_mul (show C0 ≤ SC by dsimp [SC]; linarith)
      (show δ ≤ Sδ by dsimp [Sδ]; linarith) hδ (by positivity : 0 ≤ SC)]
  have h2 : 2 * C0 * invN + 2 * C1p * Nη + Sbad ≤ 4 * (SC * Sδ) + Sbad := by
    have ha := mul_le_mul (show C0 ≤ SC by dsimp [SC]; linarith)
      (show invN ≤ Sδ by dsimp [Sδ]; linarith) hinvN (by positivity : 0 ≤ SC)
    have hb := mul_le_mul (show C1p ≤ SC by dsimp [SC]; linarith)
      (show Nη ≤ Sδ by dsimp [Sδ]; linarith) hNη (by positivity : 0 ≤ SC)
    linarith
  have h3 : K3 * ((48 * C0 + 32 * C1p + 2 * C2) * sNδ + 32 * C0 * invN + 32 * Sbad) ≤
      48 * K3 * (SC * Sδ + Sbad) := by
    have ha : (48 * C0 + 32 * C1p + 2 * C2) * sNδ ≤ 48 * SC * sNδ :=
      mul_le_mul_of_nonneg_right (by dsimp [SC]; linarith) hsNδ
    have hb : 32 * C0 * invN ≤ 48 * SC * invN :=
      mul_le_mul_of_nonneg_right (by dsimp [SC]; linarith) hinvN
    have hc : 48 * SC * (sNδ + invN) ≤ 48 * SC * Sδ :=
      mul_le_mul_of_nonneg_left (by dsimp [Sδ]; linarith) (by positivity)
    have hSbad : 0 ≤ Sbad := by positivity
    nlinarith
  have h4 : 2 * R3 * (384 * 8 ^ 4 * (C0 + C3) * invN + 384 * Sbad) ≤
      768 * 8 ^ 4 * R3 * (SC * Sδ + Sbad) := by
    have ha := mul_le_mul (show C0 + C3 ≤ SC by dsimp [SC]; linarith)
      (show invN ≤ Sδ by dsimp [Sδ]; linarith) hinvN (by positivity : 0 ≤ SC)
    have hSbad : 0 ≤ Sbad := by positivity
    nlinarith
  have h5 : (c₂ + 1) * ((4 * C0 + C1p) * invN + Sbad) +
      R2 * (32 * 8 ^ 3 * (C0 + C3) * invN + 32 * Sbad) ≤
      (4 * (c₂ + 1) + 32 * 8 ^ 3 * R2) * (SC * Sδ + Sbad) := by
    have ha := mul_le_mul (show 4 * C0 + C1p ≤ 4 * SC by dsimp [SC]; linarith)
      (show invN ≤ Sδ by dsimp [Sδ]; linarith) hinvN (by positivity : 0 ≤ 4 * SC)
    have hb := mul_le_mul (show C0 + C3 ≤ SC by dsimp [SC]; linarith)
      (show invN ≤ Sδ by dsimp [Sδ]; linarith) hinvN (by positivity : 0 ≤ SC)
    have hSbad : 0 ≤ Sbad := by positivity
    nlinarith
  have hSbad_nn : 0 ≤ Sbad := by positivity
  have hSCδ_nn : 0 ≤ SC * Sδ := by positivity
  linarith

end TermBounds

/-! ### Section 3: Main 1-Step Edge Green Upgrade Theorem -/
section EdgeGreenUpgradeMain

/-- **1-step cumulant upgrade for `E[φ(M) * G(M, z)_{ak}]` (`a ≠ k`)** near the upper spectral
edge (`3 / 2 ≤ z.re`, `0 < z.im`): for an interpolated complex Hermitian Wigner--GUE matrix
`M(θ) = cos θ • A + sin θ • G` and an abstract `C^3` matrix test functional `φ` satisfying
Ward-type first-derivative and edge second-derivative bounds on a good event `E_edge`,
the off-diagonal expectation upgrades by one power of `δ_G` plus Ward and `N⁻¹` error terms. -/
theorem norm_integral_test_mul_resolvent_offDiag_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ c₂ R : ℝ} {μ : ℕ → ℝ}
    (hdata : IsInterpolatedWigner P A G θ c₂ R μ)
    (hN : 1 ≤ N) {z : ℂ} (hz_im : 0 < z.im) (hz_re : (3 / 2 : ℝ) ≤ z.re)
    (hR_small : 32 * R ≤ 1)
    {a k : Fin N} (hak : a ≠ k)
    {pts : Finset ℂ} (hz_mem : z ∈ pts) (hpts_im : ∀ w ∈ pts, z.im ≤ w.im)
    {E_edge : Set Ω} (hE_meas : MeasurableSet E_edge)
    {δ_G : ℝ} (hδ_pos : 0 < δ_G) (hδ_le : δ_G ≤ 1 / 4)
    (hE_diag : ∀ ω ∈ E_edge, ∀ w ∈ pts, ∀ u,
      ‖((Real.cos θ • A ω + Real.sin θ • G ω) - w • 1)⁻¹ u u + 1‖ ≤ δ_G)
    (hE_off : ∀ ω ∈ E_edge, ∀ w ∈ pts, ∀ u v, u ≠ v →
      ‖((Real.cos θ • A ω + Real.sin θ • G ω) - w • 1)⁻¹ u v‖ ≤ δ_G)
    {φ : Matrix (Fin N) (Fin N) ℂ → ℂ} {C0 C1 C2 C3 C_gl : ℝ}
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hCgl : 0 ≤ C_gl)
    (hφ_cd : ∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian →
      ∀ Y, ContDiff ℝ (3 : ℕ∞) (fun t : ℝ ↦ φ (hermPart Y + t • B)))
    (hφ_cont : Continuous (fun Y ↦ φ (hermPart Y)))
    (hφ_deriv_cont : ∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian →
      ∀ ℓ ∈ Finset.Ico 1 3,
        Continuous (fun Y ↦ iteratedDeriv ℓ (fun t : ℝ ↦ φ (hermPart Y + t • B)) 0))
    (hφ_bdd : ∀ Y, ‖φ (hermPart Y)‖ ≤ C0)
    (hφ_deriv_bdd : ∀ B : Matrix (Fin N) (Fin N) ℂ, B.IsHermitian →
      ∀ ℓ ∈ Finset.Ico 1 3,
        ∃ K, ∀ Y (t : ℝ), ‖iteratedDeriv ℓ (fun s : ℝ ↦ φ (hermPart Y + s • B)) t‖ ≤ K)
    (hφ_d1_ward : ∀ ω ∈ E_edge, ∀ j, j ≠ a →
      ∀ B, (B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j) →
        ‖deriv (fun t : ℝ ↦ φ ((Real.cos θ • A ω + Real.sin θ • G ω) + t • B)) 0‖ ≤
          C1 * ∑ w ∈ pts,
            (‖((Real.cos θ • A ω + Real.sin θ • G ω) - w • 1)⁻¹ j a‖ +
              ‖((Real.cos θ • A ω + Real.sin θ • G ω) - w • 1)⁻¹ a j‖))
    (hφ_d2_edge : ∀ ω ∈ E_edge, ∀ j, j ≠ a →
      ∀ B, (B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j) →
        ‖iteratedDeriv 2 (fun t : ℝ ↦ φ ((Real.cos θ • A ω + Real.sin θ • G ω) + t • B)) 0‖ ≤
          C2 * δ_G)
    (hφ_d1_diag : ∀ ω ∈ E_edge,
      ‖deriv (fun t : ℝ ↦ φ ((Real.cos θ • A ω + Real.sin θ • G ω) +
        t • Matrix.symmElementary a a)) 0‖ ≤ C1)
    (hφ_good : ∀ j B, (B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j) →
      ∀ Y (t : ℝ), (∀ w ∈ pts, ∀ u v, ‖(hermPart Y + t • B - w • 1)⁻¹ u v‖ ≤ 8) →
      ∀ m, 1 ≤ m → m ≤ 3 →
        ‖iteratedDeriv m (fun s : ℝ ↦ φ (hermPart Y + s • B)) t‖ ≤ C3)
    (hφ_glob : ∀ j B, (B = Matrix.symmElementary a j ∨ B = Matrix.skewHermitianElementary a j) →
      ∀ Y (t : ℝ), ∀ m, 1 ≤ m → m ≤ 3 →
        ‖iteratedDeriv m (fun s : ℝ ↦ φ (hermPart Y + s • B)) t‖ ≤ C_gl) :
    let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
    ‖∫ ω, φ (M ω) * (M ω - z • 1)⁻¹ a k ∂P‖ ≤
      edgeUpgradeConst c₂ μ *
        ((C0 + C1 * (pts.card : ℝ) + C2 + C3) *
          (δ_G ^ 2 + ((N : ℝ) * z.im)⁻¹ * δ_G + (Real.sqrt N)⁻¹ * δ_G + (N : ℝ)⁻¹) +
         (C0 + C_gl) * (max 1 z.im⁻¹) ^ 4 * P.real E_edgeᶜ) := by
  intro M
  have H : EdgeTestHyp P A G θ c₂ R μ z a k pts E_edge δ_G φ C0 C1 C2 C3 C_gl :=
    ⟨hdata, hN, hz_im, hR_small, hak, hz_mem, hpts_im, hE_meas, hδ_pos, hδ_le, hE_diag, hE_off,
      hC0, hC1, hC2, hC3, hCgl, hφ_cd, hφ_cont, hφ_deriv_cont, hφ_bdd, hφ_deriv_bdd, hφ_d1_ward,
      hφ_d2_edge, hφ_d1_diag, hφ_good, hφ_glob⟩
  set M_gl : ℝ := max 1 z.im⁻¹
  have hM_herm (ω : Ω) : (M ω).IsHermitian := isHermitian_interp hdata ω
  have hM_meas : Measurable M := measurable_interp hdata
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hMgl1 : 1 ≤ M_gl := le_max_left 1 z.im⁻¹
  have hMgl_im : z.im⁻¹ ≤ M_gl := le_max_right 1 z.im⁻¹
  have hzm1 : (1 / 2 : ℝ) ≤ ‖z - 1‖ :=
    (show (1 / 2 : ℝ) ≤ (z - 1).re by simp; linarith only [hz_re]).trans
      ((le_abs_self _).trans (Complex.abs_re_le_norm (z - 1)))
  have hfactor : ‖∫ ω, φ (M ω) * (M ω - z • 1)⁻¹ a k ∂P‖ ≤
      2 * ‖∫ ω, (z - 1) * (φ (M ω) * (M ω - z • 1)⁻¹ a k) ∂P‖ := by
    rw [integral_const_mul, norm_mul]
    have h := mul_le_mul_of_nonneg_right hzm1
      (norm_nonneg (∫ ω, φ (M ω) * (M ω - z • 1)⁻¹ a k ∂P))
    linarith only [h]
  have hmeas_φ : Measurable (fun ω ↦ φ (M ω)) := by
    rw [show (fun ω ↦ φ (M ω)) = fun ω ↦ φ (hermPart (M ω)) from
      funext fun ω ↦ by rw [hermPart_eq_self (hM_herm ω)]]
    exact hφ_cont.measurable.comp hM_meas
  have hmeas_G (u v : Fin N) := measurable_resolvent_apply_interp hM_herm hM_meas hz_im.ne' u v
  have hmeas_tr := measurable_normTrace_interp hM_herm hM_meas hz_im.ne'
  have hφ_M (ω : Ω) : ‖φ (M ω)‖ ≤ C0 := by
    simpa only [hermPart_eq_self (hM_herm ω)] using hφ_bdd (M ω)
  have hG_gl (ω : Ω) (u v : Fin N) : ‖(M ω - z • 1)⁻¹ u v‖ ≤ M_gl :=
    (norm_resolvent_apply_le_inv_im (hM_herm ω) hz_im u v).trans hMgl_im
  have htr_gl (ω : Ω) : ‖normTrace (M ω) z‖ ≤ M_gl :=
    (norm_normTrace_le_inv_im (hM_herm ω) hz_im).trans hMgl_im
  have hint_t1 : Integrable (fun ω ↦
      φ (M ω) * (z + normTrace (M ω) z) * (M ω - z • 1)⁻¹ a k) P := by
    refine (integrable_const (C0 * (‖z‖ + M_gl) * M_gl)).mono'
      ((hmeas_φ.mul (measurable_const.add hmeas_tr)).mul (hmeas_G a k)).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [norm_mul, norm_mul]
    have h1 := hφ_M ω; have h3 := hG_gl ω a k
    have h2 : ‖z + normTrace (M ω) z‖ ≤ ‖z‖ + M_gl := by
      linarith only [norm_add_le z (normTrace (M ω) z), htr_gl ω]
    gcongr
  have hint_t2 : Integrable (fun ω ↦
      φ (M ω) * (normTrace (M ω) z + 1) * (M ω - z • 1)⁻¹ a k) P := by
    refine (integrable_const (C0 * (M_gl + 1) * M_gl)).mono'
      ((hmeas_φ.mul (hmeas_tr.add measurable_const)).mul (hmeas_G a k)).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [norm_mul, norm_mul]
    have h1 := hφ_M ω; have h3 := hG_gl ω a k
    have h2 : ‖normTrace (M ω) z + 1‖ ≤ M_gl + 1 :=
      (norm_add_le _ _).trans (by rw [norm_one]; linarith only [htr_gl ω])
    gcongr
  have hsplit_z :
      ∫ ω, (z - 1) * (φ (M ω) * (M ω - z • 1)⁻¹ a k) ∂P =
        (∫ ω, φ (M ω) * (z + normTrace (M ω) z) * (M ω - z • 1)⁻¹ a k ∂P) -
        ∫ ω, φ (M ω) * (normTrace (M ω) z + 1) * (M ω - z • 1)⁻¹ a k ∂P := by
    rw [← integral_sub hint_t1 hint_t2]; exact integral_congr_ae (.of_forall fun ω ↦ by ring)
  have hbd_t2 :
      ‖∫ ω, φ (M ω) * (normTrace (M ω) z + 1) * (M ω - z • 1)⁻¹ a k ∂P‖ ≤
        C0 * δ_G ^ 2 + 2 * C0 * M_gl ^ 4 * P.real E_edgeᶜ := by
    refine norm_integral_le_good_bad hE_meas hint_t2 (by positivity) (fun ω hω ↦ ?_) (fun ω ↦ ?_)
    · rw [norm_mul, norm_mul]
      have htr_e : ‖normTrace (M ω) z + 1‖ ≤ δ_G := by
        have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have heq : normTrace (M ω) z + 1 =
            ((N : ℂ)⁻¹) * ∑ u : Fin N, ((M ω - z • 1)⁻¹ u u + 1) := by
          rw [normTrace_def, Matrix.trace, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_add,
            inv_mul_cancel₀ hN0]; rfl
        rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
        have hsum : ‖∑ u : Fin N, ((M ω - z • 1)⁻¹ u u + 1)‖ ≤ (N : ℝ) * δ_G :=
          (norm_sum_le _ _).trans ((Finset.sum_le_sum fun u _ ↦ hE_diag ω hω z hz_mem u).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
        exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hNpos.ne'])
      have h1 := hφ_M ω; have h2 := hE_off ω hω z hz_mem a k hak
      exact (show ‖φ (M ω)‖ * ‖normTrace (M ω) z + 1‖ * ‖(M ω - z • 1)⁻¹ a k‖ ≤
        C0 * δ_G * δ_G by gcongr).trans_eq (by ring)
    · rw [norm_mul, norm_mul]
      have h2m : ‖normTrace (M ω) z + 1‖ ≤ 2 * M_gl :=
        (norm_add_le _ _).trans (by rw [norm_one]; linarith only [htr_gl ω, hMgl1])
      have hpow : M_gl ^ 2 ≤ M_gl ^ 4 := pow_le_pow_right₀ hMgl1 (by omega)
      have h1 := hφ_M ω; have h2 := hG_gl ω a k
      calc ‖φ (M ω)‖ * ‖normTrace (M ω) z + 1‖ * ‖(M ω - z • 1)⁻¹ a k‖
          ≤ C0 * (2 * M_gl) * M_gl := by gcongr
        _ = 2 * C0 * M_gl ^ 2 := by ring
        _ ≤ 2 * C0 * M_gl ^ 4 := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hint_Mj (j : Fin N) :
      Integrable (fun ω ↦ M ω a j * (φ (M ω) * (M ω - z • 1)⁻¹ j k)) P :=
    integrable_interp_entry_mul_of_bdd hdata (fun ω ↦ φ (M ω) * (M ω - z • 1)⁻¹ j k)
      (hmeas_φ.mul (hmeas_G j k)) (fun ω ↦ by
        rw [norm_mul]; exact mul_le_mul (hφ_M ω) (hG_gl ω j k) (norm_nonneg _) hC0) a j
  have hint_tr_fa :
      Integrable (fun ω ↦ normTrace (M ω) z * (φ (M ω) * (M ω - z • 1)⁻¹ a k)) P := by
    refine (integrable_const (M_gl * (C0 * M_gl))).mono'
      (hmeas_tr.mul (hmeas_φ.mul (hmeas_G a k))).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [norm_mul, norm_mul]
    have h1 := htr_gl ω; have h2 := hφ_M ω; have h3 := hG_gl ω a k; gcongr
  have hint_sum_tr : Integrable (fun ω ↦
      (∑ j ∈ Finset.univ.erase a, M ω a j * (φ (M ω) * (M ω - z • 1)⁻¹ j k)) +
        normTrace (M ω) z * (φ (M ω) * (M ω - z • 1)⁻¹ a k)) P :=
    (integrable_finsetSum _ fun j _ ↦ hint_Mj j).add hint_tr_fa
  have ht1_eq :
      ∫ ω, φ (M ω) * (z + normTrace (M ω) z) * (M ω - z • 1)⁻¹ a k ∂P =
        ((∑ j ∈ Finset.univ.erase a,
            ∫ ω, M ω a j * (φ (M ω) * (M ω - z • 1)⁻¹ j k) ∂P) +
          ∫ ω, normTrace (M ω) z * (φ (M ω) * (M ω - z • 1)⁻¹ a k) ∂P) +
        ∫ ω, M ω a a * (φ (M ω) * (M ω - z • 1)⁻¹ a k) ∂P := by
    rw [← integral_finsetSum _ fun j _ ↦ hint_Mj j,
      ← integral_add (integrable_finsetSum _ fun j _ ↦ hint_Mj j) hint_tr_fa,
      ← integral_add hint_sum_tr (hint_Mj a)]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    have hres := entryResidual_eq_sum (hM_herm ω) hz_im.ne' a k
    rw [entryResidual_def, Matrix.one_apply_ne hak, add_zero,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ M ω a j * (M ω - z • 1)⁻¹ j k)
        (Finset.mem_univ a)] at hres
    calc φ (M ω) * (z + normTrace (M ω) z) * (M ω - z • 1)⁻¹ a k
        = φ (M ω) * ((z + normTrace (M ω) z) * (M ω - z • 1)⁻¹ a k) := by ring
      _ = φ (M ω) * (M ω a a * (M ω - z • 1)⁻¹ a k +
            (∑ j ∈ Finset.univ.erase a, M ω a j * (M ω - z • 1)⁻¹ j k) +
            normTrace (M ω) z * (M ω - z • 1)⁻¹ a k) := by rw [hres]
      _ = ((∑ j ∈ Finset.univ.erase a, M ω a j * (φ (M ω) * (M ω - z • 1)⁻¹ j k)) +
            normTrace (M ω) z * (φ (M ω) * (M ω - z • 1)⁻¹ a k)) +
          M ω a a * (φ (M ω) * (M ω - z • 1)⁻¹ a k) := by
          rw [mul_add, mul_add, Finset.mul_sum]
          rw [Finset.sum_congr rfl fun j _ ↦ show φ (M ω) * (M ω a j * (M ω - z • 1)⁻¹ j k) =
            M ω a j * (φ (M ω) * (M ω - z • 1)⁻¹ j k) by ring]; ring
  let S_off : ℂ := ∑ j ∈ Finset.univ.erase a,
    ∫ ω, M ω a j * (φ (M ω) * (M ω - z • 1)⁻¹ j k) ∂P
  let S_T1 : ℂ := ∑ j ∈ Finset.univ.erase a, offDiagFirstTerm P M φ z a k j
  let S_T2 : ℂ := ∑ j ∈ Finset.univ.erase a, offDiagSecondTerm P A M θ φ z a k j
  let S_tr : ℂ := ∫ ω, normTrace (M ω) z * (φ (M ω) * (M ω - z • 1)⁻¹ a k) ∂P
  have hnorm_z :
      ‖∫ ω, (z - 1) * (φ (M ω) * (M ω - z • 1)⁻¹ a k) ∂P‖ ≤
        ‖S_off - S_T1 - S_T2‖ + ‖S_T1 + S_tr‖ + ‖S_T2‖ +
          ‖∫ ω, M ω a a * (φ (M ω) * (M ω - z • 1)⁻¹ a k) ∂P‖ +
          ‖∫ ω, φ (M ω) * (normTrace (M ω) z + 1) * (M ω - z • 1)⁻¹ a k ∂P‖ := by
    rw [hsplit_z]; refine (norm_sub_le _ _).trans ?_; rw [ht1_eq]
    have h1 := norm_add_le (S_off + S_tr) (∫ ω, M ω a a * (φ (M ω) * (M ω - z • 1)⁻¹ a k) ∂P)
    have h2 : ‖S_off + S_tr‖ ≤ ‖S_off - S_T1 - S_T2‖ + ‖S_T1 + S_tr‖ + ‖S_T2‖ := by
      rw [show S_off + S_tr = (S_off - S_T1 - S_T2) + (S_T1 + S_tr) + S_T2 by ring]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith only [h1, h2]
  have hbd_rem3 := norm_integral_offDiag_sum_sub_le H
  have hbd_t1 := norm_integral_offDiag_first_add_normTrace_le H
  have hbd_t2_off := norm_integral_offDiag_second_le H
  have hbd_diag := norm_integral_diag_le H
  have hcomb := edgeUpgrade_combine_arith hdata.hc₂_nonneg
    (momentCumulantBound_nonneg (L := 3) (fun r _ ↦ hdata.hμ_nonneg r) le_rfl)
    (cumulantRemConst_nonneg 2 hdata.hμ_nonneg) (cumulantRemConst_nonneg 3 hdata.hμ_nonneg)
    hC0 (mul_nonneg hC1 (Nat.cast_nonneg pts.card)) hC2 hC3 hCgl
    (sq_nonneg δ_G) (by positivity : 0 ≤ ((N : ℝ) * z.im)⁻¹ * δ_G)
    (by positivity : 0 ≤ (Real.sqrt N)⁻¹ * δ_G) (by positivity : 0 ≤ (N : ℝ)⁻¹)
    (mul_nonneg (by positivity : 0 ≤ M_gl ^ 4)
      (MeasureTheory.measureReal_nonneg (μ := P) (s := E_edgeᶜ)))
  have hsum_all :
      ‖∫ ω, (z - 1) * (φ (M ω) * (M ω - z • 1)⁻¹ a k) ∂P‖ ≤
        (9 + 4 * c₂ + 48 * momentCumulantBound μ 3 +
          32 * 8 ^ 3 * cumulantRemConst 2 μ + 768 * 8 ^ 4 * cumulantRemConst 3 μ) *
          ((C0 + C1 * (pts.card : ℝ) + C2 + C3) *
            (δ_G ^ 2 + ((N : ℝ) * z.im)⁻¹ * δ_G + (Real.sqrt N)⁻¹ * δ_G + (N : ℝ)⁻¹) +
           (C0 + C_gl) * M_gl ^ 4 * P.real E_edgeᶜ) := by
    dsimp only [S_off, S_T1, S_T2, S_tr] at hnorm_z
    dsimp only at hbd_rem3 hbd_t1 hbd_t2_off hbd_diag
    linarith only [hnorm_z, hbd_rem3, hbd_t1, hbd_t2_off, hbd_diag, hbd_t2, hcomb]
  rw [edgeUpgradeConst_def]
  exact hfactor.trans ((mul_le_mul_of_nonneg_left hsum_all zero_le_two).trans_eq (by ring))

end EdgeGreenUpgradeMain

end ProbabilityTheory
