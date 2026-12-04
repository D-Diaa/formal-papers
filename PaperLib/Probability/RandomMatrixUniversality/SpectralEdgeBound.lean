module

public import PaperLib.Probability.RandomMatrixUniversality.SpectralEdge
import PaperLib.Probability.RandomMatrixUniversality.FluctuationAverage

/-!
# Coarse and Sharp Spectral Edge Bounds for Generalized Wigner Matrices

Completes the spectral edge theorem using the far-exterior deterministic machinery in
`SpectralEdge.lean` and the exterior local semicircle law in `StrongLocalLaw.lean`:
1. `exists_N0_coarse_upper_edge`: `λ_k(H_N) ≤ 10` with overwhelming probability via the
   far-exterior `E`-continuity chain on `[10, 2 N²]` and fluctuation averaging.
2. `exists_N0_sharp_upper_edge`: `λ_k(H_N) ≤ 2 + N^(-2/3 + ε)` with overwhelming probability
   via `isAsymptoticallyDominated_exterior_local_law` on a grid covering `[2 + N^(-2/3 + ε), 10]`.
3. `exists_N0_spectral_edge_bound`: `|λ_k(H_N)| ≤ 2 + N^(-2/3 + ε)` with overwhelming probability
   by applying `exists_N0_sharp_upper_edge` to `H` and `-H`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open PaperLib.Probability
open scoped ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Far-exterior `E`-grid and deterministic chain propagation -/

section FarGridAndChain

/-- Decreasing linear grid on `[10, 2 N²]` of `2 N⁴` steps (step size `≤ N⁻²`). -/
def farGridE (N : ℕ) (k : Fin (2 * N ^ 4 + 1)) : ℝ :=
  2 * (N : ℝ) ^ 2 - (k.val : ℝ) / (2 * (N : ℝ) ^ 4) * (2 * (N : ℝ) ^ 2 - 10)

/-- Definitional expansion of `ProbabilityTheory.farGridE`. -/
theorem farGridE_def (N : ℕ) (k : Fin (2 * N ^ 4 + 1)) :
    farGridE N k =
      2 * (N : ℝ) ^ 2 - (k.val : ℝ) / (2 * (N : ℝ) ^ 4) * (2 * (N : ℝ) ^ 2 - 10) := by
  unfold farGridE; rfl

/-- The initial grid energy `farGridE N 0` equals `2 N²`. -/
theorem farGridE_zero (N : ℕ) : farGridE N ⟨0, Nat.zero_lt_succ _⟩ = 2 * (N : ℝ) ^ 2 := by
  simp [farGridE_def]

/-- The final grid energy `farGridE N (2 N⁴)` equals `10` for `1 ≤ N`. -/
theorem farGridE_last {N : ℕ} (hN : 1 ≤ N) :
    farGridE N ⟨2 * N ^ 4, Nat.lt_succ_self _⟩ = 10 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hden : 2 * (N : ℝ) ^ 4 ≠ 0 := by positivity
  rw [farGridE_def]
  push_cast
  rw [div_self hden, one_mul]
  ring

/-- Every grid energy lies in `[10, 2 N²]` for `10 ≤ N`. -/
theorem farGridE_mem_Icc {N : ℕ} (hN : 10 ≤ N) (k : Fin (2 * N ^ 4 + 1)) :
    10 ≤ farGridE N k ∧ farGridE N k ≤ 2 * (N : ℝ) ^ 2 := by
  have hN_ge : (10 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hk_le : (k.val : ℝ) ≤ 2 * (N : ℝ) ^ 4 := by
    have : k.val ≤ 2 * N ^ 4 := Nat.lt_succ_iff.mp k.isLt
    exact_mod_cast this
  have hspan : 0 ≤ 2 * (N : ℝ) ^ 2 - 10 := by nlinarith
  have hfrac_nn : 0 ≤ (k.val : ℝ) / (2 * (N : ℝ) ^ 4) := by positivity
  have hfrac_le1 : (k.val : ℝ) / (2 * (N : ℝ) ^ 4) ≤ 1 :=
    (div_le_one (by positivity)).mpr hk_le
  rw [farGridE_def]
  constructor
  · nlinarith
  · nlinarith

/-- Adjacent grid energies decrease by at most `N⁻²`. -/
theorem farGridE_step {N : ℕ} (hN : 10 ≤ N) {m : ℕ} (hm : m < 2 * N ^ 4) :
    farGridE N ⟨m + 1, by omega⟩ ≤ farGridE N ⟨m, by omega⟩ ∧
    farGridE N ⟨m, by omega⟩ - farGridE N ⟨m + 1, by omega⟩ ≤ ((N : ℝ) ^ 2)⁻¹ := by
  have hN_ge : (10 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hdiff : farGridE N ⟨m, by omega⟩ - farGridE N ⟨m + 1, by omega⟩ =
      (2 * (N : ℝ) ^ 2 - 10) / (2 * (N : ℝ) ^ 4) := by
    simp only [farGridE_def, Nat.cast_add, Nat.cast_one]
    field_simp [hN_pos.ne']; ring
  have hspan_nn : 0 ≤ 2 * (N : ℝ) ^ 2 - 10 := by nlinarith
  constructor
  · have hpos : 0 ≤ (2 * (N : ℝ) ^ 2 - 10) / (2 * (N : ℝ) ^ 4) := by positivity
    linarith
  · rw [hdiff]
    calc (2 * (N : ℝ) ^ 2 - 10) / (2 * (N : ℝ) ^ 4)
        ≤ (2 * (N : ℝ) ^ 2) / (2 * (N : ℝ) ^ 4) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = ((N : ℝ) ^ 2)⁻¹ := by field_simp [hN_pos.ne']

/-- Lipschitz propagation from tight bounds `(8 E_m)⁻¹`, `(8 E_m²)⁻¹` at `farGridE N m`
to coarse bounds `(4 E_{m+1})⁻¹`, `(4 E_{m+1}²)⁻¹` at `farGridE N (m + 1)`. -/
theorem far_grid_lipschitz_step {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hN : 2048 ≤ N) {m : ℕ} (hm : m < 2 * N ^ 4)
    (hdiag : ∀ i : Fin N,
      ‖minorResolvent A ∅ (farSpectralPt N (farGridE N ⟨m, by omega⟩)) i i -
        resolventTransform (semicircleReal 0 1) (farSpectralPt N (farGridE N ⟨m, by omega⟩))‖ ≤
        (8 * farGridE N ⟨m, by omega⟩)⁻¹)
    (hoff : ∀ i j : Fin N, i ≠ j →
      ‖minorResolvent A ∅ (farSpectralPt N (farGridE N ⟨m, by omega⟩)) i j‖ ≤
        (8 * farGridE N ⟨m, by omega⟩ ^ 2)⁻¹) :
    let E₁ : ℝ := farGridE N ⟨m + 1, by omega⟩
    let z₁ : ℂ := farSpectralPt N E₁
    (∀ i : Fin N, ‖minorResolvent A ∅ z₁ i i - resolventTransform (semicircleReal 0 1) z₁‖ ≤
      (4 * E₁)⁻¹) ∧
    (∀ i j : Fin N, i ≠ j → ‖minorResolvent A ∅ z₁ i j‖ ≤ (4 * E₁ ^ 2)⁻¹) := by
  intro E₁ z₁
  set E₀ : ℝ := farGridE N ⟨m, by omega⟩
  set z₀ : ℂ := farSpectralPt N E₀
  have hN10 : 10 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge : (2048 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_ge1 : (1 : ℝ) ≤ N := by linarith
  have hE₀_ge : 10 ≤ E₀ := (farGridE_mem_Icc hN10 _).1
  have hE₁_ge : 10 ≤ E₁ := (farGridE_mem_Icc hN10 _).1
  have hE₀_pos : 0 < E₀ := by linarith
  have hE₁_pos : 0 < E₁ := by linarith
  have hstep := farGridE_step hN10 hm
  have hE₁_le : E₁ ≤ E₀ := hstep.1
  have hΔE : E₀ - E₁ ≤ ((N : ℝ) ^ 2)⁻¹ := hstep.2
  have hΔE_nn : 0 ≤ E₀ - E₁ := by linarith
  let η₀ : ℝ := E₀ * (N : ℝ) ^ (-(7 : ℝ) / 12)
  let η₁ : ℝ := E₁ * (N : ℝ) ^ (-(7 : ℝ) / 12)
  have hη₀_pos : 0 < η₀ := mul_pos hE₀_pos (Real.rpow_pos_of_pos hN_pos _)
  have hη₁_pos : 0 < η₁ := mul_pos hE₁_pos (Real.rpow_pos_of_pos hN_pos _)
  have hη₁_le : η₁ ≤ η₀ := mul_le_mul_of_nonneg_right hE₁_le (by positivity)
  have hz₀_im : z₀.im = η₀ := by simp [z₀, farSpectralPt_def, η₀]
  have hz₁_im : z₁.im = η₁ := by simp [z₁, farSpectralPt_def, η₁]
  have hz_diff : ‖z₁ - z₀‖ ≤ 2 * ((N : ℝ) ^ 2)⁻¹ := by
    have hre : (z₁ - z₀).re = E₁ - E₀ := by simp [z₁, z₀, farSpectralPt_def]
    have him : (z₁ - z₀).im = (E₁ - E₀) * (N : ℝ) ^ (-(7 : ℝ) / 12) := by
      simp [z₁, z₀, farSpectralPt_def]; ring
    have hpow_le1 : (N : ℝ) ^ (-(7 : ℝ) / 12) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
    calc ‖z₁ - z₀‖
        ≤ |(z₁ - z₀).re| + |(z₁ - z₀).im| := by
          calc ‖z₁ - z₀‖
              = ‖((z₁ - z₀).re : ℂ) + ((z₁ - z₀).im : ℂ) * Complex.I‖ := by
                rw [Complex.re_add_im]
            _ ≤ ‖((z₁ - z₀).re : ℂ)‖ + ‖((z₁ - z₀).im : ℂ) * Complex.I‖ := norm_add_le _ _
            _ = |(z₁ - z₀).re| + |(z₁ - z₀).im| := by
                simp only [Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
                  Real.norm_eq_abs]
      _ = (E₀ - E₁) + (E₀ - E₁) * (N : ℝ) ^ (-(7 : ℝ) / 12) := by
          rw [hre, him, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hN_pos _),
            abs_sub_comm E₁ E₀, abs_of_nonneg hΔE_nn]
      _ ≤ (E₀ - E₁) + (E₀ - E₁) * 1 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow_le1 hΔE_nn)
      _ = 2 * (E₀ - E₁) := by ring
      _ ≤ 2 * ((N : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hΔE (by norm_num)
  have hN56 : 32 * (N : ℝ) ^ (-(5 : ℝ) / 6) ≤ 1 := by
    have hpow : (32 * (N : ℝ) ^ (-(5 : ℝ) / 6)) ^ 6 ≤ 1 ^ 6 := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-(5 : ℝ) / 6)) 6,
        ← Real.rpow_mul hN_pos.le,
        show -(5 : ℝ) / 6 * (6 : ℕ) = -5 by push_cast; ring,
        Real.rpow_neg hN_pos.le, Real.rpow_ofNat, one_pow]
      have h1 : (32 : ℝ) ^ 6 ≤ (2048 : ℝ) ^ 5 := by norm_num
      have h2 : (2048 : ℝ) ^ 5 ≤ (N : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hN_ge 5
      rw [mul_inv_le_iff₀ (by positivity), one_mul]
      exact h1.trans h2
    exact le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) zero_le_one hpow
  have hG_jump (a b : Fin N) :
      ‖minorResolvent A ∅ z₁ a b - minorResolvent A ∅ z₀ a b‖ ≤ (16 * E₁ ^ 2)⁻¹ := by
    have hlip := norm_minorResolvent_apply_sub_le hA ∅ (by rw [hz₁_im]; exact hη₁_pos.ne')
      (by rw [hz₀_im]; exact hη₀_pos.ne') a b
    rw [hz₁_im, hz₀_im, abs_of_pos hη₁_pos, abs_of_pos hη₀_pos] at hlip
    have hinv_le : η₀⁻¹ ≤ η₁⁻¹ := inv_anti₀ hη₁_pos hη₁_le
    have hpow : ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) ^ (-(7 : ℝ) / 12))⁻¹ *
        ((N : ℝ) ^ (-(7 : ℝ) / 12))⁻¹ = (N : ℝ) ^ (-(5 : ℝ) / 6) := by
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_neg hN_pos.le,
        ← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
      congr 1; push_cast; ring
    have h2N56 : 2 * (N : ℝ) ^ (-(5 : ℝ) / 6) ≤ 1 / 16 := by linarith
    calc ‖minorResolvent A ∅ z₁ a b - minorResolvent A ∅ z₀ a b‖
        ≤ η₁⁻¹ * ‖z₁ - z₀‖ * η₀⁻¹ := hlip
      _ ≤ η₁⁻¹ * (2 * ((N : ℝ) ^ 2)⁻¹) * η₁⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hz_diff (by positivity)) hinv_le
            (by positivity) (by positivity)
      _ = (2 * (N : ℝ) ^ (-(5 : ℝ) / 6)) / E₁ ^ 2 := by
          dsimp only [η₁]; rw [mul_inv, ← hpow]; field_simp [hE₁_pos.ne']
      _ ≤ (1 / 16 : ℝ) / E₁ ^ 2 := div_le_div_of_nonneg_right h2N56 (by positivity)
      _ = (16 * E₁ ^ 2)⁻¹ := by field_simp [hE₁_pos.ne']
  have hm_jump :
      ‖resolventTransform (semicircleReal 0 1) z₁ -
        resolventTransform (semicircleReal 0 1) z₀‖ ≤ (16 * E₁)⁻¹ := by
    have hlip := norm_resolventTransform_semicircleReal_sub_le (by rw [hz₁_im]; exact hη₁_pos)
      (by rw [hz₀_im]; exact hη₀_pos)
    rw [hz₁_im] at hlip
    have hpow : ((N : ℝ) ^ 2)⁻¹ / (N : ℝ) ^ (-(7 : ℝ) / 12) = (N : ℝ) ^ (-(17 : ℝ) / 12) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_neg hN_pos.le,
        ← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos]
      congr 1; push_cast; ring
    have hN17 : (N : ℝ) ^ (-(17 : ℝ) / 12) ≤ (N : ℝ) ^ (-(5 : ℝ) / 6) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have h2N17 : 2 * (N : ℝ) ^ (-(17 : ℝ) / 12) ≤ 1 / 16 := by linarith
    calc ‖resolventTransform (semicircleReal 0 1) z₁ -
            resolventTransform (semicircleReal 0 1) z₀‖
        ≤ ‖z₁ - z₀‖ / η₁ := hlip
      _ ≤ (2 * ((N : ℝ) ^ 2)⁻¹) / η₁ := div_le_div_of_nonneg_right hz_diff hη₁_pos.le
      _ = (2 * (N : ℝ) ^ (-(17 : ℝ) / 12)) / E₁ := by
          dsimp only [η₁]; rw [← hpow]; field_simp [hE₁_pos.ne']
      _ ≤ (1 / 16 : ℝ) / E₁ := div_le_div_of_nonneg_right h2N17 hE₁_pos.le
      _ = (16 * E₁)⁻¹ := by field_simp [hE₁_pos.ne']
  constructor
  · intro i
    have hsplit : minorResolvent A ∅ z₁ i i - resolventTransform (semicircleReal 0 1) z₁ =
        (minorResolvent A ∅ z₁ i i - minorResolvent A ∅ z₀ i i) +
        ((minorResolvent A ∅ z₀ i i - resolventTransform (semicircleReal 0 1) z₀) -
          (resolventTransform (semicircleReal 0 1) z₁ -
            resolventTransform (semicircleReal 0 1) z₀)) := by ring
    have h1 : (16 * E₁ ^ 2)⁻¹ ≤ (16 * E₁)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith)
    have h2 : (8 * E₀)⁻¹ ≤ (8 * E₁)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    rw [hsplit]
    calc ‖(minorResolvent A ∅ z₁ i i - minorResolvent A ∅ z₀ i i) +
            ((minorResolvent A ∅ z₀ i i - resolventTransform (semicircleReal 0 1) z₀) -
              (resolventTransform (semicircleReal 0 1) z₁ -
                resolventTransform (semicircleReal 0 1) z₀))‖
        ≤ ‖minorResolvent A ∅ z₁ i i - minorResolvent A ∅ z₀ i i‖ +
            (‖minorResolvent A ∅ z₀ i i - resolventTransform (semicircleReal 0 1) z₀‖ +
              ‖resolventTransform (semicircleReal 0 1) z₁ -
                resolventTransform (semicircleReal 0 1) z₀‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
      _ ≤ (16 * E₁)⁻¹ + ((8 * E₁)⁻¹ + (16 * E₁)⁻¹) :=
          add_le_add ((hG_jump i i).trans h1) (add_le_add ((hdiag i).trans h2) hm_jump)
      _ = (4 * E₁)⁻¹ := by field_simp [hE₁_pos.ne']; ring
  · intro i j hij
    have hsplit : minorResolvent A ∅ z₁ i j =
        (minorResolvent A ∅ z₁ i j - minorResolvent A ∅ z₀ i j) +
        minorResolvent A ∅ z₀ i j := by ring
    have h1 : (16 * E₁ ^ 2)⁻¹ ≤ (8 * E₁ ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
    have h2 : (8 * E₀ ^ 2)⁻¹ ≤ (8 * E₁ ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hE₁_pos.le hE₁_le 2) (by norm_num))
    rw [hsplit]
    calc ‖(minorResolvent A ∅ z₁ i j - minorResolvent A ∅ z₀ i j) +
            minorResolvent A ∅ z₀ i j‖
        ≤ ‖minorResolvent A ∅ z₁ i j - minorResolvent A ∅ z₀ i j‖ +
            ‖minorResolvent A ∅ z₀ i j‖ := norm_add_le _ _
      _ ≤ (8 * E₁ ^ 2)⁻¹ + (8 * E₁ ^ 2)⁻¹ :=
          add_le_add ((hG_jump i j).trans h1) ((hoff i j hij).trans h2)
      _ = (4 * E₁ ^ 2)⁻¹ := by field_simp [hE₁_pos.ne']; ring

/-- Deterministic induction along `farGridE`: given the entry bound `hH` and the LDI bounds
`hfl`, `hbi` at all grid steps `m ≤ k`, every conclusion of `far_two_step_upgrade` holds at `k`. -/
theorem far_chain_induct {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hN : 2048 ≤ N)
    (hN_c : 2048 * (c₂ + c₃ + 1) ≤ (N : ℝ) ^ ((1 : ℝ) / 24))
    (hN_sm : 600 * (N : ℝ) ^ (-(1 : ℝ) / 32) ≤ 1)
    (ω : Ω)
    (hH : ∀ i j : Fin N, ‖H ω i j‖ ≤ (N : ℝ) ^ ((1 : ℝ) / 48) / Real.sqrt N)
    (k : Fin (2 * N ^ 4 + 1))
    (hfl : ∀ m : Fin (2 * N ^ 4 + 1), m.val ≤ k.val → ∀ i : Fin N,
      ‖diagFluct H P ∅ (farSpectralPt N (farGridE N m)) i ω‖ ≤
        (N : ℝ) ^ ((1 : ℝ) / 48) * Real.sqrt
          ((minorResolvent (H ω) (insert i ∅) (farSpectralPt N (farGridE N m))).trace.im /
            ((N : ℝ) ^ 2 * (farGridE N m * (N : ℝ) ^ (-(7 : ℝ) / 12)))))
    (hbi : ∀ m : Fin (2 * N ^ 4 + 1), m.val ≤ k.val → ∀ i j : Fin N, i ≠ j →
      ‖offDiagBilinear H ∅ (farSpectralPt N (farGridE N m)) i j ω‖ ≤
        (N : ℝ) ^ ((1 : ℝ) / 48) * Real.sqrt
          ((minorResolvent (H ω) (insert j (insert i ∅))
              (farSpectralPt N (farGridE N m))).trace.im /
            ((N : ℝ) ^ 2 * (farGridE N m * (N : ℝ) ^ (-(7 : ℝ) / 12))))) :
    let E : ℝ := farGridE N k
    let z : ℂ := farSpectralPt N E
    (∀ i : Fin N, (1 / 4 : ℝ) / E ≤ ‖minorResolvent (H ω) ∅ z i i‖) ∧
    (∀ i : Fin N, ‖minorResolvent (H ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z‖ ≤
      36 * (N : ℝ) ^ (-(1 : ℝ) / 4) / E ^ 2) ∧
    (∀ i : Fin N, ‖minorResolvent (H ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z‖ ≤
      (8 * E)⁻¹) ∧
    (∀ i j : Fin N, i ≠ j →
      ‖minorResolvent (H ω) ∅ z i j‖ ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) / E ^ 2) ∧
    (∀ i j : Fin N, i ≠ j → ‖minorResolvent (H ω) ∅ z i j‖ ≤ (8 * E ^ 2)⁻¹) ∧
    (∀ i : Fin N, ‖H ω i i - diagFluct H P ∅ z i ω‖ ≤ (N : ℝ) ^ (-(1 : ℝ) / 4)) := by
  have hN10 : 10 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
  have hH38 (i j : Fin N) : ‖H ω i j‖ ≤ (N : ℝ) ^ (-(3 : ℝ) / 8) := by
    refine (hH i j).trans ?_
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
  suffices hrec : ∀ (n : ℕ) (hn : n < 2 * N ^ 4 + 1), n ≤ k.val →
      let E : ℝ := farGridE N ⟨n, hn⟩
      let z : ℂ := farSpectralPt N E
      (∀ i : Fin N, (1 / 4 : ℝ) / E ≤ ‖minorResolvent (H ω) ∅ z i i‖) ∧
      (∀ i : Fin N, ‖minorResolvent (H ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z‖ ≤
        36 * (N : ℝ) ^ (-(1 : ℝ) / 4) / E ^ 2) ∧
      (∀ i : Fin N, ‖minorResolvent (H ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z‖ ≤
        (8 * E)⁻¹) ∧
      (∀ i j : Fin N, i ≠ j →
        ‖minorResolvent (H ω) ∅ z i j‖ ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) / E ^ 2) ∧
      (∀ i j : Fin N, i ≠ j → ‖minorResolvent (H ω) ∅ z i j‖ ≤ (8 * E ^ 2)⁻¹) ∧
      (∀ i : Fin N, ‖H ω i i - diagFluct H P ∅ z i ω‖ ≤ (N : ℝ) ^ (-(1 : ℝ) / 4)) by
    exact hrec k.val k.isLt le_rfl
  intro n
  induction n with
  | zero =>
    intro hn hnk
    have hE0 : farGridE N ⟨0, hn⟩ = 2 * (N : ℝ) ^ 2 := farGridE_zero N
    have hE0_ge : 10 ≤ farGridE N ⟨0, hn⟩ := (farGridE_mem_Icc hN10 _).1
    have hE0_pos : 0 < farGridE N ⟨0, hn⟩ := by linarith
    have hbase := far_base_resolvent_bounds (hW.isHermitian ω) hN hH38
    have hdiag0 : ∀ i : Fin N,
        ‖minorResolvent (H ω) ∅ (farSpectralPt N (farGridE N ⟨0, hn⟩)) i i -
          resolventTransform (semicircleReal 0 1) (farSpectralPt N (farGridE N ⟨0, hn⟩))‖ ≤
          (4 * farGridE N ⟨0, hn⟩)⁻¹ := fun i ↦ by
      have h1 : ‖minorResolvent (H ω) ∅ (farSpectralPt N (farGridE N ⟨0, hn⟩)) i i -
          resolventTransform (semicircleReal 0 1) (farSpectralPt N (farGridE N ⟨0, hn⟩))‖ ≤
          (8 * farGridE N ⟨0, hn⟩)⁻¹ := by
        rw [hE0, farSpectralPt_def]; exact hbase.1 i
      exact h1.trans (inv_anti₀ (by positivity) (by linarith))
    have hoff0 : ∀ i j : Fin N, i ≠ j →
        ‖minorResolvent (H ω) ∅ (farSpectralPt N (farGridE N ⟨0, hn⟩)) i j‖ ≤
          (4 * farGridE N ⟨0, hn⟩ ^ 2)⁻¹ := fun i j hij ↦ by
      have h1 : ‖minorResolvent (H ω) ∅ (farSpectralPt N (farGridE N ⟨0, hn⟩)) i j‖ ≤
          (8 * farGridE N ⟨0, hn⟩ ^ 2)⁻¹ := by
        rw [hE0, farSpectralPt_def]; exact hbase.2 i j hij
      exact h1.trans (inv_anti₀ (by positivity) (by nlinarith))
    exact far_two_step_upgrade hW hN hN_c hN_sm hE0_ge ω hdiag0 hoff0 hH
      (hfl ⟨0, hn⟩ hnk) (hbi ⟨0, hn⟩ hnk)
  | succ m ih =>
    intro hm1 hmk
    have hm_lt : m < 2 * N ^ 4 := by omega
    have hprev := ih (by omega) (by omega)
    have hco := far_grid_lipschitz_step (hW.isHermitian ω) hN hm_lt hprev.2.2.1 hprev.2.2.2.2.1
    exact far_two_step_upgrade hW hN hN_c hN_sm (farGridE_mem_Icc hN10 ⟨m + 1, hm1⟩).1 ω
      hco.1 hco.2 hH (hfl ⟨m + 1, hm1⟩ hmk) (hbi ⟨m + 1, hm1⟩ hmk)

end FarGridAndChain

/-! ### Section 2: Probabilistic coarse upper edge `λ_k(H_N) ≤ 10` -/

section CoarseUpperEdge

private lemma far_ldi_single_point_prob {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ K_q : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hN : 1 ≤ N) (hKq1 : 1 ≤ K_q) {q : ℕ} (hq1 : 1 ≤ q)
    (hLp_q : ∀ a b : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a b) ((4 * q : ℕ) : ℝ≥0∞) P)
    (hmom_q : ∀ a b : Fin N, ∀ m : ℕ, 1 ≤ m → m ≤ 4 * q →
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω a b‖ ^ m ∂P ≤ K_q ^ m)
    {z : ℂ} (hz : 0 < z.im) :
    let B_q : ℝ := max K_q
      (max (16 * (q : ℝ) * (K_q ^ 2 + c₂)) (2 * ((4 * q : ℝ) * K_q) ^ 2))
    P.real {ω |
      (∃ i j : Fin N, (N : ℝ) ^ ((1 : ℝ) / 48) / Real.sqrt N < ‖H ω i j‖) ∨
      (∃ i : Fin N, (N : ℝ) ^ ((1 : ℝ) / 48) * Real.sqrt
          ((minorResolvent (H ω) (insert i ∅) z).trace.im / ((N : ℝ) ^ 2 * z.im)) <
        ‖diagFluct H P ∅ z i ω‖) ∨
      (∃ i j : Fin N, i ≠ j ∧ (N : ℝ) ^ ((1 : ℝ) / 48) * Real.sqrt
          ((minorResolvent (H ω) (insert j (insert i ∅)) z).trace.im / ((N : ℝ) ^ 2 * z.im)) <
        ‖offDiagBilinear H ∅ z i j ω‖)} ≤
      5 * (N : ℝ) ^ 2 * (B_q / (N : ℝ) ^ ((1 : ℝ) / 48)) ^ (2 * q) := by
  intro B_q
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hc₂ : 0 ≤ c₂ := le_trans hWd.1.le hWd.2.1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  set δ : ℝ := (1 : ℝ) / 48
  have hδ_pos : 0 < δ := by positivity
  let S1 : Set Ω := {ω | ∃ i j : Fin N, (N : ℝ) ^ δ / Real.sqrt N < ‖H ω i j‖}
  let S2 : Set Ω := {ω | ∃ i : Fin N, (N : ℝ) ^ δ * Real.sqrt
      ((minorResolvent (H ω) (insert i ∅) z).trace.im / ((N : ℝ) ^ 2 * z.im)) <
    ‖diagFluct H P ∅ z i ω‖}
  let S3 : Set Ω := {ω | ∃ i j : Fin N, i ≠ j ∧ (N : ℝ) ^ δ * Real.sqrt
      ((minorResolvent (H ω) (insert j (insert i ∅)) z).trace.im / ((N : ℝ) ^ 2 * z.im)) <
    ‖offDiagBilinear H ∅ z i j ω‖}
  have hP1 : P.real S1 ≤ (N : ℝ) ^ 2 * (B_q / (N : ℝ) ^ δ) ^ (2 * q) := by
    have hsub : S1 ⊆ ⋃ p : Fin N × Fin N,
        {ω | (N : ℝ) ^ δ / Real.sqrt N < ‖H ω p.1 p.2‖} := fun ω ⟨i, j, h⟩ ↦
      Set.mem_iUnion.mpr ⟨(i, j), h⟩
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    have hpt (ij : Fin N × Fin N) :
        P.real {ω | (N : ℝ) ^ δ / Real.sqrt N < ‖H ω ij.1 ij.2‖} ≤
          (B_q / (N : ℝ) ^ δ) ^ (2 * q) := by
      have hLp2q : MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω ij.1 ij.2)
          ((2 * q : ℕ) : ℝ≥0∞) P :=
        (hLp_q ij.1 ij.2).mono_exponent (by exact_mod_cast (by omega : 2 * q ≤ 4 * q))
      have hbd := measureReal_norm_entry_gt_le hN q hq1 (Real.rpow_pos_of_pos hN_pos δ)
        hLp2q (hmom_q ij.1 ij.2 (2 * q) (by omega) (by omega))
      exact hbd.trans (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN_pos.le δ)) _)
    calc ∑ ij : Fin N × Fin N, _
        ≤ ∑ _ : Fin N × Fin N, (B_q / (N : ℝ) ^ δ) ^ (2 * q) :=
          Finset.sum_le_sum fun ij _ ↦ hpt ij
      _ = (N : ℝ) ^ 2 * (B_q / (N : ℝ) ^ δ) ^ (2 * q) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul, sq]
  have hP2 : P.real S2 ≤ 2 * (N : ℝ) ^ 2 * (B_q / (N : ℝ) ^ δ) ^ (2 * q) := by
    have hsub : S2 ⊆ ⋃ i : Fin N, {ω | (N : ℝ) ^ δ * Real.sqrt
        ((minorResolvent (H ω) (insert i ∅) z).trace.im / ((N : ℝ) ^ 2 * z.im)) <
      ‖diagFluct H P ∅ z i ω‖} := fun ω ⟨i, h⟩ ↦ Set.mem_iUnion.mpr ⟨i, h⟩
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    have hpt (i : Fin N) :
        P.real {ω | (N : ℝ) ^ δ * Real.sqrt
            ((minorResolvent (H ω) (insert i ∅) z).trace.im / ((N : ℝ) ^ 2 * z.im)) <
          ‖diagFluct H P ∅ z i ω‖} ≤ 2 * (B_q / (N : ℝ) ^ δ) ^ (2 * q) := by
      have hbd := measureReal_norm_diagFluct_gt_le hW hN ∅ hz i q hq1 hKq1
        (Real.rpow_pos_of_pos hN_pos δ) (fun a ↦ hLp_q a i)
        (fun a m hm2 hm4 ↦ hmom_q a i m (by omega) hm4)
      have h1 : 16 * (q : ℝ) * (K_q ^ 2 + c₂) ≤ B_q :=
        (le_max_left _ _).trans (le_max_right _ _)
      have h2 : 2 * ((4 * q : ℝ) * K_q) ^ 2 ≤ B_q :=
        (le_max_right _ _).trans (le_max_right _ _)
      have h1p := pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hN_pos.le δ)) (2 * q)
      have h2p := pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right h2 (Real.rpow_nonneg hN_pos.le δ)) (2 * q)
      linarith
    have hN_le : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_right hN_pos.le hN_ge1
    calc ∑ i : Fin N, _
        ≤ ∑ _ : Fin N, (2 * (B_q / (N : ℝ) ^ δ) ^ (2 * q)) :=
          Finset.sum_le_sum fun i _ ↦ hpt i
      _ = 2 * (N : ℝ) * (B_q / (N : ℝ) ^ δ) ^ (2 * q) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * (N : ℝ) ^ 2 * (B_q / (N : ℝ) ^ δ) ^ (2 * q) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_le (by norm_num))
            (by positivity)
  have hP3 : P.real S3 ≤ 2 * (N : ℝ) ^ 2 * (B_q / (N : ℝ) ^ δ) ^ (2 * q) := by
    have hsub : S3 ⊆ ⋃ p : Fin N × Fin N, if p.1 ≠ p.2 then {ω | (N : ℝ) ^ δ * Real.sqrt
        ((minorResolvent (H ω) (insert p.2 (insert p.1 ∅)) z).trace.im / ((N : ℝ) ^ 2 * z.im)) <
      ‖offDiagBilinear H ∅ z p.1 p.2 ω‖} else ∅ := fun ω ⟨i, j, hij, h⟩ ↦
      Set.mem_iUnion.mpr ⟨(i, j), by simpa [hij] using h⟩
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    have hpt (ij : Fin N × Fin N) :
        P.real (if ij.1 ≠ ij.2 then {ω | (N : ℝ) ^ δ * Real.sqrt
            ((minorResolvent (H ω) (insert ij.2 (insert ij.1 ∅)) z).trace.im /
              ((N : ℝ) ^ 2 * z.im)) <
          ‖offDiagBilinear H ∅ z ij.1 ij.2 ω‖} else ∅) ≤
          2 * (B_q / (N : ℝ) ^ δ) ^ (2 * q) := by
      split_ifs with hij
      · have hbd := measureReal_norm_offDiagBilinear_gt_le hW hN ∅ hz hij q hq1 (by positivity)
          (Real.rpow_pos_of_pos hN_pos δ) (fun a ↦ hLp_q a ij.1) (fun b ↦ hLp_q b ij.2)
          (fun a m hm2 hm4 ↦ hmom_q a ij.1 m (by omega) hm4)
          (fun b m hm2 hm4 ↦ hmom_q b ij.2 m (by omega) hm4)
        have h2 : ((4 * q : ℝ) * K_q) ^ 2 ≤ B_q := by
          have h := (le_max_right (16 * (q : ℝ) * (K_q ^ 2 + c₂))
            (2 * ((4 * q : ℝ) * K_q) ^ 2)).trans (le_max_right K_q _)
          have hsq : 0 ≤ ((4 * q : ℝ) * K_q) ^ 2 := sq_nonneg _
          linarith
        have h2p := pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right h2 (Real.rpow_nonneg hN_pos.le δ)) (2 * q)
        have hnn : 0 ≤ (B_q / (N : ℝ) ^ δ) ^ (2 * q) := by positivity
        linarith
      · rw [measureReal_empty]; positivity
    calc ∑ ij : Fin N × Fin N, _
        ≤ ∑ _ : Fin N × Fin N, (2 * (B_q / (N : ℝ) ^ δ) ^ (2 * q)) :=
          Finset.sum_le_sum fun ij _ ↦ hpt ij
      _ = 2 * (N : ℝ) ^ 2 * (B_q / (N : ℝ) ^ δ) ^ (2 * q) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul, sq]; ring
  have hsub : {ω |
      (∃ i j : Fin N, (N : ℝ) ^ δ / Real.sqrt N < ‖H ω i j‖) ∨
      (∃ i : Fin N, (N : ℝ) ^ δ * Real.sqrt
          ((minorResolvent (H ω) (insert i ∅) z).trace.im / ((N : ℝ) ^ 2 * z.im)) <
        ‖diagFluct H P ∅ z i ω‖) ∨
      (∃ i j : Fin N, i ≠ j ∧ (N : ℝ) ^ δ * Real.sqrt
          ((minorResolvent (H ω) (insert j (insert i ∅)) z).trace.im / ((N : ℝ) ^ 2 * z.im)) <
        ‖offDiagBilinear H ∅ z i j ω‖)} ⊆ S1 ∪ S2 ∪ S3 := by
    rintro ω (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hu : P.real (S1 ∪ S2 ∪ S3) ≤ P.real S1 + P.real S2 + P.real S3 :=
    (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
  have hmono : P.real {ω |
      (∃ i j : Fin N, (N : ℝ) ^ δ / Real.sqrt N < ‖H ω i j‖) ∨
      (∃ i : Fin N, (N : ℝ) ^ δ * Real.sqrt
          ((minorResolvent (H ω) (insert i ∅) z).trace.im / ((N : ℝ) ^ 2 * z.im)) <
        ‖diagFluct H P ∅ z i ω‖) ∨
      (∃ i j : Fin N, i ≠ j ∧ (N : ℝ) ^ δ * Real.sqrt
          ((minorResolvent (H ω) (insert j (insert i ∅)) z).trace.im / ((N : ℝ) ^ 2 * z.im)) <
        ‖offDiagBilinear H ∅ z i j ω‖)} ≤ P.real (S1 ∪ S2 ∪ S3) := measureReal_mono hsub
  linarith

private lemma far_avg_single_point_prob {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ K_p D D_ldi : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hN4096 : 4096 ≤ N) (hKp1 : 1 ≤ K_p) (hD : 0 < D)
    {p : ℕ} (hp1 : 1 ≤ p) (hp_exp : D + 6 ≤ ((2 * p : ℕ) : ℝ) / 24)
    (hDldi_eq : D_ldi = ((60 * p ^ 2 + 54 * p + 12 : ℕ) : ℝ) + D)
    (hNT_le : 32 * ((2 * p + 2 : ℕ) : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1)
    (hNKp_le : 4 + K_p + K_p ^ 2 ≤ (N : ℝ))
    (hNfl_le : 6 * fluctAvgConst p (1 / 4) ≤ (N : ℝ))
    (hLp_p : ∀ a b : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a b)
        ((8 * p * (4 * p + 3) : ℕ) : ℝ≥0∞) P)
    (hmom_p : ∀ a b : Fin N, ∀ m : ℕ, 1 ≤ m → m ≤ 8 * p * (4 * p + 3) →
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω a b‖ ^ m ∂P ≤ K_p ^ m)
    {E : ℝ} (hE_ge : 10 ≤ E) (hE_le : E ≤ 2 * (N : ℝ) ^ 2)
    (hgood_compl :
      (Measure.pi (wignerEntryMeasures H P)).real
        (fluctGoodSet H P (farSpectralPt N E) E (1 / 4) ((N : ℝ) ^ (-(1 : ℝ) / 4)))ᶜ ≤
        (N : ℝ) ^ (-(D_ldi + 1))) :
    P.real {ω | (N : ℝ) ^ (-(11 : ℝ) / 24) <
      ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (H ω i i - diagFluct H P ∅ (farSpectralPt N E) i ω)‖} ≤
      (N : ℝ) ^ (-(D + 5)) / 6 := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hN_ge4096 : (4096 : ℝ) ≤ N := by exact_mod_cast hN4096
  have hE_pos : 0 < E := by linarith
  have hE_ge1 : 1 ≤ E := by linarith
  set z : ℂ := farSpectralPt N E
  let η : ℝ := E * (N : ℝ) ^ (-(7 : ℝ) / 12)
  have hη_pos : 0 < η := mul_pos hE_pos (Real.rpow_pos_of_pos hN_pos _)
  have hz_im : z.im = η := by simp [z, farSpectralPt_def, η]
  have hΦ_le1 : (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
  have hΦ_le8 : (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ (1 / 4 : ℝ) / 2 := by
    have hpow : ((N : ℝ) ^ (-(1 : ℝ) / 4)) ^ 4 ≤ (1 / 8 : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
        show -(1 : ℝ) / 4 * (4 : ℕ) = -1 by push_cast; ring, Real.rpow_neg_one]
      have h1 : (8 : ℝ) ^ 4 ≤ (4096 : ℝ) := by norm_num
      rw [one_div, inv_pow]
      exact inv_anti₀ (by norm_num) (h1.trans hN_ge4096)
    exact (le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) hpow).trans (by norm_num)
  have hinvN : (N : ℝ)⁻¹ ≤ ((N : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by push_cast; norm_num)
  have hsmall_T : ((2 * p + 2 : ℕ) : ℝ) *
      (8 * ((N : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 / (1 / 4 : ℝ)) ≤
      min ((1 / 4 : ℝ) / 2) ((N : ℝ) ^ (-(1 : ℝ) / 4)) := by
    rw [min_eq_right hΦ_le8]
    calc ((2 * p + 2 : ℕ) : ℝ) * (8 * ((N : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 / (1 / 4 : ℝ))
        = (32 * ((2 * p + 2 : ℕ) : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4)) *
            (N : ℝ) ^ (-(1 : ℝ) / 4) := by ring
      _ ≤ 1 * (N : ℝ) ^ (-(1 : ℝ) / 4) := mul_le_mul_of_nonneg_right hNT_le (by positivity)
      _ = (N : ℝ) ^ (-(1 : ℝ) / 4) := one_mul _
  have hδ_small :
      let μ := Measure.pi (wignerEntryMeasures H P)
      let M_inv : ℝ := ‖z‖ + K_p + ((N : ℝ) / |z.im|) * K_p ^ 2
      let M_raw : ℝ := (max 1 |z.im|⁻¹) ^ (2 * p + 2) * (max 1 M_inv) ^ (4 * p + 3)
      (2 * M_raw) ^ (2 * p) *
          Real.sqrt (μ.real (fluctGoodSet H P z E (1 / 4) ((N : ℝ) ^ (-(1 : ℝ) / 4)))ᶜ) ≤
        ((N : ℝ) ^ (-(1 : ℝ) / 4)) ^ (2 * p * (2 * p + 2)) := by
    intro μ M_inv M_raw
    have hη_inv_le : |z.im|⁻¹ ≤ (N : ℝ) := by
      rw [hz_im, abs_of_pos hη_pos]
      have h1 : (N : ℝ)⁻¹ ≤ η := by
        dsimp only [η]
        have hp1' : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-(7 : ℝ) / 12) := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
        calc (N : ℝ)⁻¹ = 1 * (N : ℝ)⁻¹ := (one_mul _).symm
          _ ≤ E * (N : ℝ) ^ (-(7 : ℝ) / 12) :=
              mul_le_mul hE_ge1 hp1' (by positivity) hE_pos.le
      simpa [inv_inv] using inv_anti₀ (by positivity) h1
    have hz_norm : ‖z‖ ≤ 4 * (N : ℝ) ^ 2 := by
      have hre : z.re = E := by simp [z, farSpectralPt_def]
      have hη_le : η ≤ E := mul_le_of_le_one_right hE_pos.le
        (Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num))
      calc ‖z‖ ≤ |z.re| + |z.im| := by
            calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
              _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
              _ = |z.re| + |z.im| := by simp
        _ = E + η := by rw [hre, hz_im, abs_of_pos hE_pos, abs_of_pos hη_pos]
        _ ≤ 2 * E := by linarith
        _ ≤ 4 * (N : ℝ) ^ 2 := by linarith
    have hMinv_le : M_inv ≤ (N : ℝ) ^ 3 := by
      dsimp only [M_inv]
      have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN_ge1
      have h1 : (N : ℝ) / |z.im| ≤ (N : ℝ) ^ 2 := by
        rw [div_eq_mul_inv, sq]
        exact mul_le_mul_of_nonneg_left hη_inv_le hN_pos.le
      have h2 : K_p ≤ K_p * (N : ℝ) ^ 2 := le_mul_of_one_le_right (by positivity) hN2
      have h3 : ((N : ℝ) / |z.im|) * K_p ^ 2 ≤ K_p ^ 2 * (N : ℝ) ^ 2 := by
        rw [mul_comm (K_p ^ 2)]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      calc ‖z‖ + K_p + ((N : ℝ) / |z.im|) * K_p ^ 2
          ≤ (4 + K_p + K_p ^ 2) * (N : ℝ) ^ 2 := by linarith
        _ ≤ (N : ℝ) * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hNKp_le (by positivity)
        _ = (N : ℝ) ^ 3 := by ring
    have hMraw_le : M_raw ≤ (N : ℝ) ^ (14 * p + 11) := by
      dsimp only [M_raw]
      have h1 : max 1 |z.im|⁻¹ ≤ (N : ℝ) := max_le hN_ge1 hη_inv_le
      have h2 : max 1 M_inv ≤ (N : ℝ) ^ 3 := max_le (one_le_pow₀ hN_ge1) hMinv_le
      calc (max 1 |z.im|⁻¹) ^ (2 * p + 2) * (max 1 M_inv) ^ (4 * p + 3)
          ≤ (N : ℝ) ^ (2 * p + 2) * ((N : ℝ) ^ 3) ^ (4 * p + 3) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _)
              (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (by positivity)
        _ = (N : ℝ) ^ (14 * p + 11) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have h2M_le : (2 * M_raw) ^ (2 * p) ≤ (N : ℝ) ^ (28 * p ^ 2 + 24 * p) := by
      have h2N : (2 : ℝ) ≤ (N : ℝ) := by linarith
      calc (2 * M_raw) ^ (2 * p)
          ≤ ((N : ℝ) * (N : ℝ) ^ (14 * p + 11)) ^ (2 * p) :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul h2N hMraw_le (by positivity) hN_pos.le) _
        _ = (N : ℝ) ^ (28 * p ^ 2 + 24 * p) := by
            rw [← pow_succ', ← pow_mul]; congr 1; ring
    have hsqrt_le : Real.sqrt (μ.real (fluctGoodSet H P z E (1 / 4)
        ((N : ℝ) ^ (-(1 : ℝ) / 4)))ᶜ) ≤ (N : ℝ) ^ (-(D_ldi + 1) / 2) := by
      refine (Real.sqrt_le_sqrt hgood_compl).trans_eq ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring
    have hexp : ((28 * p ^ 2 + 24 * p : ℕ) : ℝ) + -(D_ldi + 1) / 2 ≤
        -(1 : ℝ) / 4 * ((2 * p * (2 * p + 2) : ℕ) : ℝ) := by
      rw [hDldi_eq]; push_cast; nlinarith
    calc (2 * M_raw) ^ (2 * p) * Real.sqrt (μ.real (fluctGoodSet H P z E (1 / 4)
            ((N : ℝ) ^ (-(1 : ℝ) / 4)))ᶜ)
        ≤ (N : ℝ) ^ (28 * p ^ 2 + 24 * p) * (N : ℝ) ^ (-(D_ldi + 1) / 2) :=
          mul_le_mul h2M_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      _ = (N : ℝ) ^ (((28 * p ^ 2 + 24 * p : ℕ) : ℝ) + -(D_ldi + 1) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hN_pos]
      _ ≤ (N : ℝ) ^ (-(1 : ℝ) / 4 * ((2 * p * (2 * p + 2) : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp
      _ = ((N : ℝ) ^ (-(1 : ℝ) / 4)) ^ (2 * p * (2 * p + 2)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
  have hfl_bd := measureReal_fluctuation_average_gt_le hW hN1 hKp1 hp1 hLp_p hmom_p
    (by rw [hz_im]; exact hη_pos.ne') hE_ge1 (by norm_num : (0 : ℝ) < 1 / 4)
    (by positivity) hΦ_le1
    (t := (N : ℝ) ^ (-(11 : ℝ) / 24)) (by positivity) hinvN hsmall_T hδ_small
  refine hfl_bd.trans ?_
  have hratio : ((N : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 / (N : ℝ) ^ (-(11 : ℝ) / 24) =
      (N : ℝ) ^ (-(1 : ℝ) / 24) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos]
    congr 1; push_cast; ring
  rw [hratio, ← Real.rpow_natCast ((N : ℝ) ^ (-(1 : ℝ) / 24)) (2 * p),
    ← Real.rpow_mul hN_pos.le]
  have h1 : fluctAvgConst p (1 / 4) ≤ (N : ℝ) / 6 := by linarith
  have hexp : (1 : ℝ) + -(1 : ℝ) / 24 * ((2 * p : ℕ) : ℝ) ≤ -(D + 5) := by linarith
  calc fluctAvgConst p (1 / 4) * (N : ℝ) ^ (-(1 : ℝ) / 24 * ((2 * p : ℕ) : ℝ))
      ≤ ((N : ℝ) / 6) * (N : ℝ) ^ (-(1 : ℝ) / 24 * ((2 * p : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (N : ℝ) ^ ((1 : ℝ) + -(1 : ℝ) / 24 * ((2 * p : ℕ) : ℝ)) / 6 := by
        rw [div_mul_eq_mul_div]
        conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN_pos]
    _ ≤ (N : ℝ) ^ (-(D + 5)) / 6 :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp) (by norm_num)

/-- **Coarse upper spectral edge bound**: every eigenvalue of `H_N` satisfies `λ_k ≤ 10` with
overwhelming probability `≥ 1 - N^(-D)`. -/
theorem exists_N0_coarse_upper_edge
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ)
    {D : ℝ} (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → ∀ (hN1 : 1 ≤ N),
      (P N).real {ω | ∃ k : Fin (Fintype.card (Fin N)),
        10 < ((hW N hN1).isHermitian ω).eigenvalues₀ k} ≤ (N : ℝ) ^ (-D) := by
  have hWd1 := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW 1 le_rfl)
  have hc₂ : 0 ≤ c₂ := le_trans hWd1.1.le hWd1.2.1
  have hc₃ : 0 ≤ c₃ := hWd1.2.2.1
  obtain ⟨p, hp_gt⟩ := exists_nat_gt (12 * (D + 6))
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero fun h ↦ by
    have : (0 : ℝ) < p := lt_trans (by positivity) hp_gt; simp [h] at this
  have hp_exp : D + 6 ≤ ((2 * p : ℕ) : ℝ) / 24 := by
    have h1 : 12 * (D + 6) ≤ (p : ℝ) := hp_gt.le
    push_cast; linarith
  obtain ⟨K_p, hKp1, hKpmom⟩ :=
    hasUniformMoments_le_pow hmom (M := 8 * p * (4 * p + 3))
      (Nat.mul_pos (Nat.mul_pos (by omega) hp1) (by omega))
  let D_ldi : ℝ := (60 * p ^ 2 + 54 * p + 12 : ℕ) + D
  have hDldi_pos : 0 < D_ldi := by positivity
  obtain ⟨q, hq_gt⟩ := exists_nat_gt (24 * (D_ldi + 8))
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h ↦ by
    have : (0 : ℝ) < q := lt_trans (by positivity) hq_gt; simp [h] at this
  have hq_exp : D_ldi + 8 ≤ (2 * (q : ℝ)) * ((1 : ℝ) / 48) := by
    have h1 : 24 * (D_ldi + 8) ≤ (q : ℝ) := hq_gt.le
    linarith
  obtain ⟨K_q, hKq1, hKqmom⟩ := hasUniformMoments_le_pow hmom (M := 4 * q) (by omega)
  let B_q : ℝ := max K_q (max (16 * (q : ℝ) * (K_q ^ 2 + c₂)) (2 * ((4 * q : ℝ) * K_q) ^ 2))
  -- Asymptotic thresholds
  obtain ⟨N_c, hN_c⟩ := exists_nat_mul_rpow_neg_le
    (C := 2048 * (c₂ + c₃ + 1)) (a := (1 : ℝ) / 24) (b := 1) (by norm_num) zero_lt_one
  obtain ⟨N_sm1, hN_sm1⟩ := exists_nat_mul_rpow_neg_le
    (C := 600) (a := (1 : ℝ) / 32) (b := 1) (by norm_num) zero_lt_one
  obtain ⟨N_sm2, hN_sm2⟩ := exists_nat_mul_rpow_neg_le
    (C := 6000) (a := (1 : ℝ) / 24) (b := 1) (by norm_num) zero_lt_one
  obtain ⟨N_T, hN_T⟩ := exists_nat_mul_rpow_neg_le
    (C := 32 * ((2 * p + 2 : ℕ) : ℝ)) (a := (1 : ℝ) / 4) (b := 1) (by norm_num) zero_lt_one
  obtain ⟨N_Kp, hN_Kp⟩ := exists_nat_gt (4 + K_p + K_p ^ 2)
  obtain ⟨N_Bq, hN_Bq⟩ := exists_nat_gt (15 * B_q ^ (2 * q))
  obtain ⟨N_fl, hN_fl⟩ := exists_nat_gt (6 * fluctAvgConst p (1 / 4))
  let N₀ : ℕ := max 4096 (max N_c (max N_sm1 (max N_sm2 (max N_T
    (max N_Kp (max N_Bq N_fl))))))
  refine ⟨N₀, fun N hN hN1 ↦ ?_⟩
  have hN4096 : 4096 ≤ N := (le_max_left _ _).trans hN
  have hN2048 : 2048 ≤ N := by omega
  have hN10 : 10 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hN_ge4096 : (4096 : ℝ) ≤ N := by exact_mod_cast hN4096
  have hNc_le : 2048 * (c₂ + c₃ + 1) ≤ (N : ℝ) ^ ((1 : ℝ) / 24) := by
    have h1 := hN_c N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
    have h2 : 2048 * (c₂ + c₃ + 1) * (N : ℝ) ^ (-((1 : ℝ) / 24)) * (N : ℝ) ^ ((1 : ℝ) / 24) ≤
        1 * (N : ℝ) ^ ((1 : ℝ) / 24) := mul_le_mul_of_nonneg_right h1 (by positivity)
    rw [mul_assoc, ← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero, mul_one, one_mul] at h2
    exact h2
  have hNsm1_le : 600 * (N : ℝ) ^ (-(1 : ℝ) / 32) ≤ 1 := by
    simpa [neg_div] using hN_sm1 N ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hNsm2_le : 6000 * (N : ℝ) ^ (-(1 : ℝ) / 24) ≤ 1 := by
    simpa [neg_div] using hN_sm2 N ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))
  have hNT_le : 32 * ((2 * p + 2 : ℕ) : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 := by
    simpa [neg_div] using hN_T N ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))))
  have hNKp_le : 4 + K_p + K_p ^ 2 ≤ (N : ℝ) := hN_Kp.le.trans (by
    exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))))))
  have hNBq_le : 15 * B_q ^ (2 * q) ≤ (N : ℝ) := hN_Bq.le.trans (by
    exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hN)))))))
  have hNfl_le : 6 * fluctAvgConst p (1 / 4) ≤ (N : ℝ) := hN_fl.le.trans (by
    exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hN)))))))
  -- Define LDI failure event `LDI_bad m` and fluctuation-average failure event `Avg_bad k`
  let LDI_bad (m : Fin (2 * N ^ 4 + 1)) : Set (Ω N) :=
    {ω |
      (∃ i j : Fin N, (N : ℝ) ^ ((1 : ℝ) / 48) / Real.sqrt N < ‖H N ω i j‖) ∨
      (∃ i : Fin N, (N : ℝ) ^ ((1 : ℝ) / 48) * Real.sqrt
          ((minorResolvent (H N ω) (insert i ∅) (farSpectralPt N (farGridE N m))).trace.im /
            ((N : ℝ) ^ 2 * (farGridE N m * (N : ℝ) ^ (-(7 : ℝ) / 12)))) <
        ‖diagFluct (H N) (P N) ∅ (farSpectralPt N (farGridE N m)) i ω‖) ∨
      (∃ i j : Fin N, i ≠ j ∧ (N : ℝ) ^ ((1 : ℝ) / 48) * Real.sqrt
          ((minorResolvent (H N ω) (insert j (insert i ∅))
              (farSpectralPt N (farGridE N m))).trace.im /
            ((N : ℝ) ^ 2 * (farGridE N m * (N : ℝ) ^ (-(7 : ℝ) / 12)))) <
        ‖offDiagBilinear (H N) ∅ (farSpectralPt N (farGridE N m)) i j ω‖)}
  let Avg_bad (k : Fin (2 * N ^ 4 + 1)) : Set (Ω N) :=
    {ω | (N : ℝ) ^ (-(11 : ℝ) / 24) <
      ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
        (H N ω i i - diagFluct (H N) (P N) ∅ (farSpectralPt N (farGridE N k)) i ω)‖}
  -- Bound `P.real (LDI_bad m) ≤ N ^ (-D_ldi - 5) / 3` uniformly in `m`
  have hLDI_pt (m : Fin (2 * N ^ 4 + 1)) :
      (P N).real (LDI_bad m) ≤ (N : ℝ) ^ (-(D_ldi + 5)) / 3 := by
    have hE_ge := (farGridE_mem_Icc hN10 m).1
    have hη_pos : 0 < farGridE N m * (N : ℝ) ^ (-(7 : ℝ) / 12) :=
      mul_pos (by linarith) (Real.rpow_pos_of_pos hN_pos _)
    have hz_im : (farSpectralPt N (farGridE N m)).im =
        farGridE N m * (N : ℝ) ^ (-(7 : ℝ) / 12) := by simp [farSpectralPt_def]
    have hbd := far_ldi_single_point_prob (hW N hN1) hN1 hKq1 hq1
      (fun a b ↦ (hKqmom N hN1 a b).1) (fun a b ↦ (hKqmom N hN1 a b).2)
      (by rw [hz_im]; exact hη_pos)
    have hbd' : (P N).real (LDI_bad m) ≤
        5 * (N : ℝ) ^ 2 * (B_q / (N : ℝ) ^ ((1 : ℝ) / 48)) ^ (2 * q) := by
      simpa only [LDI_bad, hz_im] using hbd
    refine hbd'.trans ?_
    rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 48)) (2 * q),
      ← Real.rpow_mul hN_pos.le, div_eq_mul_inv, ← Real.rpow_neg hN_pos.le]
    have h1 : 5 * B_q ^ (2 * q) ≤ (N : ℝ) / 3 := by linarith
    have hexp : (2 : ℝ) + 1 + -((1 : ℝ) / 48 * ((2 * q : ℕ) : ℝ)) ≤ -(D_ldi + 5) := by
      push_cast; linarith
    calc 5 * (N : ℝ) ^ 2 * (B_q ^ (2 * q) * (N : ℝ) ^ (-((1 : ℝ) / 48 * ((2 * q : ℕ) : ℝ))))
        = (5 * B_q ^ (2 * q)) * ((N : ℝ) ^ 2 *
            (N : ℝ) ^ (-((1 : ℝ) / 48 * ((2 * q : ℕ) : ℝ)))) := by ring
      _ ≤ ((N : ℝ) / 3) * ((N : ℝ) ^ 2 *
            (N : ℝ) ^ (-((1 : ℝ) / 48 * ((2 * q : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (N : ℝ) ^ ((2 : ℝ) + 1 + -((1 : ℝ) / 48 * ((2 * q : ℕ) : ℝ))) / 3 := by
          rw [div_mul_eq_mul_div, ← mul_assoc, ← Real.rpow_natCast (N : ℝ) 2]
          conv_lhs => arg 1; arg 1; arg 1; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          congr 2; push_cast; ring
      _ ≤ (N : ℝ) ^ (-(D_ldi + 5)) / 3 :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp) (by norm_num)
  -- Union bound over all `2 N^4 + 1` grid points for LDI events
  have hcard_le : ((2 * N ^ 4 + 1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) ^ 4 := by
    have hN4 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN_ge1
    push_cast; linarith
  have hLDI_all : (P N).real (⋃ m : Fin (2 * N ^ 4 + 1), LDI_bad m) ≤
      (N : ℝ) ^ (-(D_ldi + 1)) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc ∑ m : Fin (2 * N ^ 4 + 1), (P N).real (LDI_bad m)
        ≤ ∑ _ : Fin (2 * N ^ 4 + 1), ((N : ℝ) ^ (-(D_ldi + 5)) / 3) :=
          Finset.sum_le_sum fun m _ ↦ hLDI_pt m
      _ = ((2 * N ^ 4 + 1 : ℕ) : ℝ) * ((N : ℝ) ^ (-(D_ldi + 5)) / 3) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (3 * (N : ℝ) ^ 4) * ((N : ℝ) ^ (-(D_ldi + 5)) / 3) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (N : ℝ) ^ (-(D_ldi + 1)) := by
          rw [show (3 * (N : ℝ) ^ 4) * ((N : ℝ) ^ (-(D_ldi + 5)) / 3) =
              (N : ℝ) ^ (4 : ℝ) * (N : ℝ) ^ (-(D_ldi + 5)) by
            rw [Real.rpow_ofNat]; ring]
          rw [← Real.rpow_add hN_pos]; congr 1; ring
  -- Bound `P.real (Avg_bad k) ≤ N ^ (-D - 5) / 6` for every `k`
  have hAvg_pt (k : Fin (2 * N ^ 4 + 1)) :
      (P N).real (Avg_bad k) ≤ (N : ℝ) ^ (-(D + 5)) / 6 := by
    set E : ℝ := farGridE N k
    set z : ℂ := farSpectralPt N E
    have hE_mem := farGridE_mem_Icc hN10 k
    have hη_pos : 0 < E * (N : ℝ) ^ (-(7 : ℝ) / 12) :=
      mul_pos (by linarith [hE_mem.1]) (Real.rpow_pos_of_pos hN_pos _)
    have hz_im : z.im = E * (N : ℝ) ^ (-(7 : ℝ) / 12) := by simp [z, farSpectralPt_def]
    have hgood_compl :
        (Measure.pi (wignerEntryMeasures (H N) (P N))).real
          (fluctGoodSet (H N) (P N) z E (1 / 4) ((N : ℝ) ^ (-(1 : ℝ) / 4)))ᶜ ≤
          (N : ℝ) ^ (-(D_ldi + 1)) := by
      refine (measureReal_fluctGoodSet_compl_le (hW N hN1)
        (by rw [hz_im]; exact hη_pos.ne') E (1 / 4) ((N : ℝ) ^ (-(1 : ℝ) / 4))).trans ?_
      refine (measureReal_mono ?_).trans hLDI_all
      intro ω hω
      by_contra hnot
      have hgood_all : ∀ m : Fin (2 * N ^ 4 + 1), ω ∉ LDI_bad m := fun m hm ↦
        hnot (Set.mem_iUnion.mpr ⟨m, hm⟩)
      have hH_ok : ∀ i j : Fin N, ‖H N ω i j‖ ≤ (N : ℝ) ^ ((1 : ℝ) / 48) / Real.sqrt N := by
        have h0 := hgood_all ⟨0, Nat.zero_lt_succ _⟩
        simp only [LDI_bad, mem_ofPred_eq, not_or, not_exists, not_lt] at h0
        exact h0.1
      have hfl_ok : ∀ m : Fin (2 * N ^ 4 + 1), m.val ≤ k.val → ∀ i : Fin N,
          ‖diagFluct (H N) (P N) ∅ (farSpectralPt N (farGridE N m)) i ω‖ ≤
            (N : ℝ) ^ ((1 : ℝ) / 48) * Real.sqrt
              ((minorResolvent (H N ω) (insert i ∅)
                  (farSpectralPt N (farGridE N m))).trace.im /
                ((N : ℝ) ^ 2 * (farGridE N m * (N : ℝ) ^ (-(7 : ℝ) / 12)))) := fun m _ ↦ by
        have hm := hgood_all m
        simp only [LDI_bad, mem_ofPred_eq, not_or, not_exists, not_lt] at hm
        exact hm.2.1
      have hbi_ok : ∀ m : Fin (2 * N ^ 4 + 1), m.val ≤ k.val → ∀ i j : Fin N, i ≠ j →
          ‖offDiagBilinear (H N) ∅ (farSpectralPt N (farGridE N m)) i j ω‖ ≤
            (N : ℝ) ^ ((1 : ℝ) / 48) * Real.sqrt
              ((minorResolvent (H N ω) (insert j (insert i ∅))
                  (farSpectralPt N (farGridE N m))).trace.im /
                ((N : ℝ) ^ 2 * (farGridE N m * (N : ℝ) ^ (-(7 : ℝ) / 12)))) := fun m _ ↦ by
        have hm := hgood_all m
        simp only [LDI_bad, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hm
        exact fun i j hij ↦ hm.2.2 i j hij
      have hch := far_chain_induct (hW N hN1) hN2048 hNc_le hNsm1_le ω hH_ok k hfl_ok hbi_ok
      rcases hω with ⟨i, hi⟩ | ⟨i, j, hij, hgt⟩ | ⟨i, hi⟩
      · exact not_lt_of_ge (hch.1 i) hi
      · exact not_lt_of_ge (hch.2.2.2.1 i j hij) hgt
      · exact not_lt_of_ge (hch.2.2.2.2.2 i) hi
    exact far_avg_single_point_prob (hW N hN1) hN4096 hKp1 hD hp1 hp_exp rfl
      hNT_le hNKp_le hNfl_le (fun a b ↦ (hKpmom N hN1 a b).1) (fun a b ↦ (hKpmom N hN1 a b).2)
      hE_mem.1 hE_mem.2 hgood_compl
  have hAvg_all : (P N).real (⋃ k : Fin (2 * N ^ 4 + 1), Avg_bad k) ≤
      (N : ℝ) ^ (-D) / 2 := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc ∑ k : Fin (2 * N ^ 4 + 1), (P N).real (Avg_bad k)
        ≤ ∑ _ : Fin (2 * N ^ 4 + 1), ((N : ℝ) ^ (-(D + 5)) / 6) :=
          Finset.sum_le_sum fun k _ ↦ hAvg_pt k
      _ = ((2 * N ^ 4 + 1 : ℕ) : ℝ) * ((N : ℝ) ^ (-(D + 5)) / 6) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (3 * (N : ℝ) ^ 4) * ((N : ℝ) ^ (-(D + 5)) / 6) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (N : ℝ) ^ (-(D + 1)) / 2 := by
          rw [show (3 * (N : ℝ) ^ 4) * ((N : ℝ) ^ (-(D + 5)) / 6) =
              ((N : ℝ) ^ (4 : ℝ) * (N : ℝ) ^ (-(D + 5))) / 2 by
            rw [Real.rpow_ofNat]; ring]
          rw [← Real.rpow_add hN_pos]; congr 2; ring
      _ ≤ (N : ℝ) ^ (-D) / 2 :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith))
            (by norm_num)
  have hLDI_half : (P N).real (⋃ m : Fin (2 * N ^ 4 + 1), LDI_bad m) ≤ (N : ℝ) ^ (-D) / 2 := by
    refine hLDI_all.trans ?_
    calc (N : ℝ) ^ (-(D_ldi + 1))
        ≤ (N : ℝ) ^ (-(D + 1)) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by
            have hnn : (0 : ℝ) ≤ (60 * p ^ 2 + 54 * p + 12 : ℕ) := Nat.cast_nonneg _
            dsimp only [D_ldi]; linarith)
      _ = (N : ℝ) ^ (-D) * (N : ℝ)⁻¹ := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hN_pos]; congr 1; ring
      _ ≤ (N : ℝ) ^ (-D) * (1 / 2) :=
          mul_le_mul_of_nonneg_left
            (by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)) (by positivity)
      _ = (N : ℝ) ^ (-D) / 2 := by ring
  -- Deterministic inclusion: any eigenvalue `> 10` forces failure of `LDI_bad` or `Avg_bad`
  have hsub : {ω | ∃ k : Fin (Fintype.card (Fin N)),
      10 < ((hW N hN1).isHermitian ω).eigenvalues₀ k} ⊆
      (⋃ m : Fin (2 * N ^ 4 + 1), LDI_bad m) ∪ (⋃ k : Fin (2 * N ^ 4 + 1), Avg_bad k) := by
    rintro ω ⟨j, hj⟩
    by_contra hnot
    rw [mem_union, not_or] at hnot
    have hgood_ldi : ∀ m : Fin (2 * N ^ 4 + 1), ω ∉ LDI_bad m := fun m hm ↦
      hnot.1 (Set.mem_iUnion.mpr ⟨m, hm⟩)
    have hgood_avg : ∀ k : Fin (2 * N ^ 4 + 1), ω ∉ Avg_bad k := fun k hk ↦
      hnot.2 (Set.mem_iUnion.mpr ⟨k, hk⟩)
    have hH_ok : ∀ a b : Fin N, ‖H N ω a b‖ ≤ (N : ℝ) ^ ((1 : ℝ) / 48) / Real.sqrt N := by
      have h0 := hgood_ldi ⟨0, Nat.zero_lt_succ _⟩
      simp only [LDI_bad, mem_ofPred_eq, not_or, not_exists, not_lt] at h0
      exact h0.1
    set lam : ℝ := ((hW N hN1).isHermitian ω).eigenvalues₀ j
    have hlam_le : lam ≤ 2 * (N : ℝ) ^ 2 := by
      have hH_bd (a b : Fin N) : ‖H N ω a b‖ ≤ (N : ℝ) := by
        refine (hH_ok a b).trans ?_
        have h1 : (N : ℝ) ^ ((1 : ℝ) / 48) ≤ (N : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num : (1 : ℝ) / 48 ≤ 1)).trans_eq
            (Real.rpow_one _)
        exact (div_le_self (by positivity) (Real.one_le_sqrt.mpr hN_ge1)).trans h1
      have habs := abs_eigenvalues₀_le_of_entry_bound ((hW N hN1).isHermitian ω)
        hN_pos.le hH_bd j
      have hle := (le_abs_self lam).trans habs
      nlinarith
    have hno_eig (k : Fin (2 * N ^ 4 + 1)) :
        lam ∉ Set.Icc (farGridE N k - farGridE N k * (N : ℝ) ^ (-(7 : ℝ) / 12))
          (farGridE N k + farGridE N k * (N : ℝ) ^ (-(7 : ℝ) / 12)) := by
      have hfl_ok : ∀ m : Fin (2 * N ^ 4 + 1), m.val ≤ k.val → ∀ i : Fin N,
          ‖diagFluct (H N) (P N) ∅ (farSpectralPt N (farGridE N m)) i ω‖ ≤
            (N : ℝ) ^ ((1 : ℝ) / 48) * Real.sqrt
              ((minorResolvent (H N ω) (insert i ∅)
                  (farSpectralPt N (farGridE N m))).trace.im /
                ((N : ℝ) ^ 2 * (farGridE N m * (N : ℝ) ^ (-(7 : ℝ) / 12)))) := fun m _ ↦ by
        have hm := hgood_ldi m
        simp only [LDI_bad, mem_ofPred_eq, not_or, not_exists, not_lt] at hm
        exact hm.2.1
      have hbi_ok : ∀ m : Fin (2 * N ^ 4 + 1), m.val ≤ k.val → ∀ i j' : Fin N, i ≠ j' →
          ‖offDiagBilinear (H N) ∅ (farSpectralPt N (farGridE N m)) i j' ω‖ ≤
            (N : ℝ) ^ ((1 : ℝ) / 48) * Real.sqrt
              ((minorResolvent (H N ω) (insert j' (insert i ∅))
                  (farSpectralPt N (farGridE N m))).trace.im /
                ((N : ℝ) ^ 2 * (farGridE N m * (N : ℝ) ^ (-(7 : ℝ) / 12)))) := fun m _ ↦ by
        have hm := hgood_ldi m
        simp only [LDI_bad, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hm
        exact fun i j' hij' ↦ hm.2.2 i j' hij'
      have hch := far_chain_induct (hW N hN1) hN2048 hNc_le hNsm1_le ω hH_ok k hfl_ok hbi_ok
      have havg_ok : ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
          (H N ω i i - diagFluct (H N) (P N) ∅ (farSpectralPt N (farGridE N k)) i ω)‖ ≤
          (N : ℝ) ^ (-(11 : ℝ) / 24) := by
        have hk := hgood_avg k
        simp only [Avg_bad, mem_ofPred_eq, not_lt] at hk
        exact hk
      exact far_no_eigenvalue_Icc (hW N hN1) hN2048 hNc_le hNsm2_le
        (farGridE_mem_Icc hN10 k).1 ω hch.1 hch.2.1 hch.2.2.2.1 havg_ok j
    -- Pick the largest grid index `m` with `lam ≤ farGridE N m`
    let S : Finset (Fin (2 * N ^ 4 + 1)) :=
      Finset.univ.filter fun m ↦ lam ≤ farGridE N m
    have hS_ne : S.Nonempty := ⟨⟨0, Nat.zero_lt_succ _⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [farGridE_zero]; exact hlam_le⟩⟩
    let m₀ : Fin (2 * N ^ 4 + 1) := S.max' hS_ne
    have hm₀_mem : lam ≤ farGridE N m₀ := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
    have hm₀_lt : m₀.val < 2 * N ^ 4 := by
      by_contra hge
      have hlt : m₀.val < 2 * N ^ 4 + 1 := m₀.isLt
      have heq : m₀ = ⟨2 * N ^ 4, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
      rw [heq, farGridE_last hN1] at hm₀_mem
      linarith [hj]
    let m₁ : Fin (2 * N ^ 4 + 1) := ⟨m₀.val + 1, by omega⟩
    have hm₁_gt : farGridE N m₁ < lam := by
      by_contra hle
      push Not at hle
      have hm₁S : m₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
      have hle_max : m₁ ≤ m₀ := Finset.le_max' S m₁ hm₁S
      exact Nat.not_succ_le_self m₀.val hle_max
    have hstep := farGridE_step hN10 hm₀_lt
    have hη_ge : ((N : ℝ) ^ 2)⁻¹ ≤ farGridE N m₀ * (N : ℝ) ^ (-(7 : ℝ) / 12) := by
      have h1 : ((N : ℝ) ^ 2)⁻¹ ≤ (N : ℝ) ^ (-(7 : ℝ) / 12) := by
        rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_neg hN_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by push_cast; norm_num)
      have hE_ge1 : 1 ≤ farGridE N m₀ := by linarith [(farGridE_mem_Icc hN10 m₀).1]
      calc ((N : ℝ) ^ 2)⁻¹ = 1 * ((N : ℝ) ^ 2)⁻¹ := (one_mul _).symm
        _ ≤ farGridE N m₀ * (N : ℝ) ^ (-(7 : ℝ) / 12) :=
            mul_le_mul hE_ge1 h1 (by positivity) (by linarith)
    have hmem : lam ∈ Set.Icc (farGridE N m₀ - farGridE N m₀ * (N : ℝ) ^ (-(7 : ℝ) / 12))
        (farGridE N m₀ + farGridE N m₀ * (N : ℝ) ^ (-(7 : ℝ) / 12)) := by
      have hη_nn : 0 ≤ farGridE N m₀ * (N : ℝ) ^ (-(7 : ℝ) / 12) := by
        have := (farGridE_mem_Icc hN10 m₀).1; positivity
      exact ⟨by linarith [hstep.2], by linarith⟩
    exact hno_eig m₀ hmem
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)

end CoarseUpperEdge

/-! ### Section 3: Sharp upper and two-sided spectral edge bounds -/

section SharpSpectralEdge

/-- **Sharp upper spectral edge bound**: for every `ε > 0` and `D > 0`, every eigenvalue of `H_N`
satisfies `λ_k(H_N) ≤ 2 + N^(-2/3 + ε)` with probability `≥ 1 - N^(-D)`. -/
theorem exists_N0_sharp_upper_edge
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → ∀ (hN1 : 1 ≤ N),
      (P N).real {ω | ∃ k : Fin (Fintype.card (Fin N)),
        2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + ε) <
          ((hW N hN1).isHermitian ω).eigenvalues₀ k} ≤ (N : ℝ) ^ (-D) := by
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_half : ε' ≤ 1 / 2 := min_le_right _ _
  let τ : ℝ := min (1 / 12) (ε' / 16)
  have hτ_Ioo : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_min (by norm_num) (by positivity),
    (min_le_left _ _).trans_lt (by norm_num)⟩
  have hτ_inv_ge : (12 : ℝ) ≤ τ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 12) hτ_Ioo.1]
    exact (min_le_left _ _).trans_eq (by norm_num)
  have hτ_le_eps : τ ≤ ε' / 16 := min_le_right _ _
  -- Coarse edge at `D + 1`
  obtain ⟨N_co, hN_co⟩ := exists_N0_coarse_upper_edge hW hmom (show 0 < D + 1 by positivity)
  -- Exterior local law at `τ`, tolerance `δ = ε' / 32`, exponent `D + 2`
  have hext := (isAsymptoticallyDominated_iff _ _ _ _).mp
    (isAsymptoticallyDominated_exterior_local_law hW hmom hτ_Ioo)
    (ε' / 32) (by positivity) (D + 2) (by positivity)
  obtain ⟨N_ext, hN_ext⟩ := hext
  obtain ⟨N_small, hN_small⟩ := exists_nat_mul_rpow_neg_le
    (C := 28) (a := ε' / 4) (b := 1) (by positivity) zero_lt_one
  let N₀ : ℕ := max 20 (max N_co (max N_ext N_small))
  refine ⟨N₀, fun N hN hN1 ↦ ?_⟩
  have hN20 : 20 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hN_ge20 : (20 : ℝ) ≤ N := by exact_mod_cast hN20
  let η : ℝ := (N : ℝ) ^ (-(2 : ℝ) / 3 + ε' / 8)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hN_pos _
  have hη_le1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by linarith)
  have hinvN_le_η : (N : ℝ)⁻¹ ≤ η := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  let edge0 : ℝ := 2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + ε')
  have hedge0_le3 : edge0 ≤ 3 := by
    have h1 : (N : ℝ) ^ (-(2 : ℝ) / 3 + ε') ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by linarith)
    dsimp only [edge0]; linarith
  -- Grid covering `[edge0, 10]` with step `≤ N⁻¹ ≤ η`
  let E_g (m : Fin (8 * N + 1)) : ℝ := min 10 (edge0 + (m.val : ℝ) / (N : ℝ))
  let z_g (m : Fin (8 * N + 1)) : ℂ := (E_g m : ℂ) + (η : ℂ) * Complex.I
  let Ext_bad (m : Fin (8 * N + 1)) : Set (Ω N) :=
    {ω | (N : ℝ) ^ (ε' / 32) *
        (((N : ℝ) * (|(|(z_g m).re| - 2)| + (z_g m).im))⁻¹ +
          (((N : ℝ) * (z_g m).im) ^ 2 *
            Real.sqrt (|(|(z_g m).re| - 2)| + (z_g m).im))⁻¹) <
      ‖(N : ℂ)⁻¹ * (H N ω - (z_g m) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
        resolventTransform (semicircleReal 0 1) (z_g m)‖}
  have hz_mem (m : Fin (8 * N + 1)) :
      2 ≤ |(z_g m).re| ∧ |(z_g m).re| ≤ τ⁻¹ ∧
      (N : ℝ) ^ (-(2 : ℝ) / 3 + τ) ≤ (z_g m).im ∧ (z_g m).im ≤ τ⁻¹ := by
    have hre : (z_g m).re = E_g m := by simp [z_g]
    have him : (z_g m).im = η := by simp [z_g]
    have hE_lo : edge0 ≤ E_g m := le_min (by linarith) (by
      have : 0 ≤ (m.val : ℝ) / (N : ℝ) := by positivity
      linarith)
    have hE_hi : E_g m ≤ 10 := min_le_left _ _
    have hE_ge2 : 2 ≤ E_g m := by
      have : 0 < (N : ℝ) ^ (-(2 : ℝ) / 3 + ε') := Real.rpow_pos_of_pos hN_pos _
      dsimp only [edge0] at hE_lo; linarith
    rw [hre, him, abs_of_nonneg (by linarith)]
    refine ⟨hE_ge2, by linarith, ?_, by linarith⟩
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  have hExt_all : (P N).real (⋃ m : Fin (8 * N + 1), Ext_bad m) ≤ (N : ℝ) ^ (-D) / 2 := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have hpt (m : Fin (8 * N + 1)) : (P N).real (Ext_bad m) ≤ (N : ℝ) ^ (-(D + 2)) := by
      have h1 := hN_ext N
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
        (z_g m) (hz_mem m)
      simpa only [Ext_bad] using h1
    have hcard : ((8 * N + 1 : ℕ) : ℝ) ≤ 9 * (N : ℝ) := by
      push_cast; linarith
    calc ∑ m : Fin (8 * N + 1), (P N).real (Ext_bad m)
        ≤ ∑ _ : Fin (8 * N + 1), (N : ℝ) ^ (-(D + 2)) := Finset.sum_le_sum fun m _ ↦ hpt m
      _ = ((8 * N + 1 : ℕ) : ℝ) * (N : ℝ) ^ (-(D + 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (9 * (N : ℝ)) * (N : ℝ) ^ (-(D + 2)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 9 * (N : ℝ) ^ (-(D + 1)) := by
          rw [mul_assoc]
          conv_lhs => rhs; arg 1; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hN_pos]; congr 2; ring
      _ = (9 / (N : ℝ)) * (N : ℝ) ^ (-D) := by
          rw [div_mul_eq_mul_div, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one,
            ← Real.rpow_add hN_pos]; congr 2; ring
      _ ≤ (1 / 2) * (N : ℝ) ^ (-D) :=
          mul_le_mul_of_nonneg_right
            (by rw [div_le_div_iff₀ hN_pos zero_lt_two]; linarith) (by positivity)
      _ = (N : ℝ) ^ (-D) / 2 := by ring
  let Co_bad : Set (Ω N) :=
    {ω | ∃ k : Fin (Fintype.card (Fin N)), 10 < ((hW N hN1).isHermitian ω).eigenvalues₀ k}
  have hCo_half : (P N).real Co_bad ≤ (N : ℝ) ^ (-D) / 2 := by
    have h1 := hN_co N ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) hN1
    refine h1.trans ?_
    calc (N : ℝ) ^ (-(D + 1))
        = (N : ℝ) ^ (-D) * (N : ℝ)⁻¹ := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hN_pos]; congr 1; ring
      _ ≤ (N : ℝ) ^ (-D) * (1 / 2) :=
          mul_le_mul_of_nonneg_left
            (by rw [one_div]; exact inv_anti₀ zero_lt_two (by linarith)) (by positivity)
      _ = (N : ℝ) ^ (-D) / 2 := by ring
  have hsmall_bd : 28 * (N : ℝ) ^ (-(ε' / 4)) ≤ 1 :=
    hN_small N ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  -- Deterministic exclusion on `(Co_bad ∪ ⋃ m, Ext_bad m)ᶜ`
  have hsub : {ω | ∃ k : Fin (Fintype.card (Fin N)),
      2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + ε) < ((hW N hN1).isHermitian ω).eigenvalues₀ k} ⊆
      Co_bad ∪ ⋃ m : Fin (8 * N + 1), Ext_bad m := by
    rintro ω ⟨j, hj⟩
    by_contra hnot
    rw [mem_union, not_or] at hnot
    have hle10 : ((hW N hN1).isHermitian ω).eigenvalues₀ j ≤ 10 := by
      have h1 := hnot.1
      simp only [Co_bad, mem_ofPred_eq, not_exists, not_lt] at h1
      exact h1 j
    set lam : ℝ := ((hW N hN1).isHermitian ω).eigenvalues₀ j
    have hlam_gt : edge0 < lam := by
      have hpow : (N : ℝ) ^ (-(2 : ℝ) / 3 + ε') ≤ (N : ℝ) ^ (-(2 : ℝ) / 3 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      dsimp only [edge0]; linarith [hj]
    -- Choose grid index `m := ⌊(lam - edge0) * N⌋₊ ≤ 8 * N`
    let m_nat : ℕ := Nat.floor ((lam - edge0) * (N : ℝ))
    have hm_le : m_nat ≤ 8 * N := by
      have hdiff_le : lam - edge0 ≤ 8 := by
        have : 2 ≤ edge0 := by
          dsimp only [edge0]; linarith [Real.rpow_pos_of_pos hN_pos (-(2 : ℝ) / 3 + ε')]
        linarith
      have hprod : (lam - edge0) * (N : ℝ) ≤ (8 * N : ℕ) := by
        push_cast; nlinarith
      exact Nat.floor_le_of_le hprod
    let m : Fin (8 * N + 1) := ⟨m_nat, by omega⟩
    have hlam_near : |lam - E_g m| ≤ η := by
      have hm_le_r : (m_nat : ℝ) ≤ (lam - edge0) * (N : ℝ) :=
        Nat.floor_le (by nlinarith)
      have hm_gt_r : (lam - edge0) * (N : ℝ) < (m_nat : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hdiv_le : edge0 + (m_nat : ℝ) / (N : ℝ) ≤ lam := by
        have : (m_nat : ℝ) / (N : ℝ) ≤ lam - edge0 := (div_le_iff₀ hN_pos).mpr hm_le_r
        linarith
      have hdiv_gt : lam - (N : ℝ)⁻¹ < edge0 + (m_nat : ℝ) / (N : ℝ) := by
        have : lam - edge0 < (m_nat : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ := by
          rw [inv_eq_one_div, ← add_div, lt_div_iff₀ hN_pos]; exact hm_gt_r
        linarith
      have hEg_eq : E_g m = edge0 + (m_nat : ℝ) / (N : ℝ) :=
        min_eq_right (hdiv_le.trans hle10)
      rw [hEg_eq, abs_le]
      exact ⟨by linarith, by linarith⟩
    -- Exterior local law bound at `z_g m`
    have hext_m : ‖(N : ℂ)⁻¹ * (H N ω - (z_g m) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
        resolventTransform (semicircleReal 0 1) (z_g m)‖ ≤
        (N : ℝ) ^ (ε' / 32) *
          (((N : ℝ) * (|(|(z_g m).re| - 2)| + (z_g m).im))⁻¹ +
            (((N : ℝ) * (z_g m).im) ^ 2 *
              Real.sqrt (|(|(z_g m).re| - 2)| + (z_g m).im))⁻¹) := by
      have h1 : ω ∉ Ext_bad m := fun hm ↦ hnot.2 (Set.mem_iUnion.mpr ⟨m, hm⟩)
      simp only [Ext_bad, mem_ofPred_eq, not_lt] at h1
      exact h1
    -- Bound `2 * N * η * Im m_N(z_g m) < 1`
    have hre : (z_g m).re = E_g m := by simp [z_g]
    have him : (z_g m).im = η := by simp [z_g]
    have hE_lo : edge0 ≤ E_g m := le_min (by linarith) (by
      have : 0 ≤ (m.val : ℝ) / (N : ℝ) := by positivity
      linarith)
    have hE_hi : E_g m ≤ 10 := min_le_left _ _
    have hE_ge2_val : 2 ≤ E_g m := by
      have : 0 < (N : ℝ) ^ (-(2 : ℝ) / 3 + ε') := Real.rpow_pos_of_pos hN_pos _
      dsimp only [edge0] at hE_lo; linarith
    have hκ_ge : (N : ℝ) ^ (-(2 : ℝ) / 3 + ε') ≤ |(|(z_g m).re| - 2)| + (z_g m).im := by
      rw [hre, him, abs_of_nonneg (by linarith : 0 ≤ E_g m),
        abs_of_nonneg (by linarith : 0 ≤ E_g m - 2)]
      dsimp only [edge0] at hE_lo; linarith
    have hsqrt_κ : (N : ℝ) ^ (-(1 : ℝ) / 3 + ε' / 2) ≤
        Real.sqrt (|(|(z_g m).re| - 2)| + (z_g m).im) := by
      have h1 := Real.sqrt_le_sqrt hκ_ge
      refine (le_of_eq ?_).trans h1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring
    have hm_im : (resolventTransform (semicircleReal 0 1) (z_g m)).im ≤
        11 * η / (N : ℝ) ^ (-(1 : ℝ) / 3 + ε' / 2) := by
      have hE_ge2 : 2 ≤ |(z_g m).re| := (hz_mem m).1
      have h1 := im_resolventTransform_semicircleReal_exterior_le
        (by rw [him]; exact hη_pos) hE_ge2
      have hnum : |(z_g m).re| + (z_g m).im ≤ 11 := by
        rw [hre, him, abs_of_nonneg (by linarith : 0 ≤ E_g m)]
        linarith
      refine h1.trans ?_
      rw [him]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by rwa [him] at hnum) hη_pos.le)
        (Real.rpow_pos_of_pos hN_pos _) (by rwa [him] at hsqrt_κ)
    have ht1 : 2 * (N : ℝ) * η * (11 * η / (N : ℝ) ^ (-(1 : ℝ) / 3 + ε' / 2)) =
        22 * (N : ℝ) ^ (-(ε' / 4)) := by
      dsimp only [η]
      rw [show 2 * (N : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 + ε' / 8) *
          (11 * (N : ℝ) ^ (-(2 : ℝ) / 3 + ε' / 8) / (N : ℝ) ^ (-(1 : ℝ) / 3 + ε' / 2)) =
          22 * ((N : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 + ε' / 8) *
            (N : ℝ) ^ (-(2 : ℝ) / 3 + ε' / 8) *
            ((N : ℝ) ^ (-(1 : ℝ) / 3 + ε' / 2))⁻¹) by ring]
      rw [← Real.rpow_neg hN_pos.le]
      conv_lhs => rhs; arg 1; arg 1; arg 1; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
      congr 2; ring
    have ht2 : 2 * (N : ℝ) * η * ((N : ℝ) ^ (ε' / 32) *
        ((N : ℝ) * (|(|(z_g m).re| - 2)| + (z_g m).im))⁻¹) ≤
        2 * (N : ℝ) ^ (-(ε' / 4)) := by
      have hinv : ((N : ℝ) * (|(|(z_g m).re| - 2)| + (z_g m).im))⁻¹ ≤
          ((N : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 + ε'))⁻¹ :=
        inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hκ_ge hN_pos.le)
      calc 2 * (N : ℝ) * η * ((N : ℝ) ^ (ε' / 32) *
              ((N : ℝ) * (|(|(z_g m).re| - 2)| + (z_g m).im))⁻¹)
          ≤ 2 * (N : ℝ) * η * ((N : ℝ) ^ (ε' / 32) *
              ((N : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 + ε'))⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by positivity))
              (by positivity)
        _ = 2 * (N : ℝ) ^ (-(27 : ℝ) * ε' / 32) := by
            dsimp only [η]
            rw [mul_inv, show 2 * (N : ℝ) * (N : ℝ) ^ (-(2 : ℝ) / 3 + ε' / 8) *
                ((N : ℝ) ^ (ε' / 32) * ((N : ℝ)⁻¹ * ((N : ℝ) ^ (-(2 : ℝ) / 3 + ε'))⁻¹)) =
                2 * ((N : ℝ) * (N : ℝ)⁻¹) *
                ((N : ℝ) ^ (-(2 : ℝ) / 3 + ε' / 8) * (N : ℝ) ^ (ε' / 32) *
                  ((N : ℝ) ^ (-(2 : ℝ) / 3 + ε'))⁻¹) by ring,
              mul_inv_cancel₀ hN_pos.ne', mul_one, ← Real.rpow_neg hN_pos.le,
              ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
            congr 2; ring
        _ ≤ 2 * (N : ℝ) ^ (-(ε' / 4)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)) (by norm_num)
    have ht3 : 2 * (N : ℝ) * η * ((N : ℝ) ^ (ε' / 32) *
        (((N : ℝ) * (z_g m).im) ^ 2 *
          Real.sqrt (|(|(z_g m).re| - 2)| + (z_g m).im))⁻¹) ≤
        2 * (N : ℝ) ^ (-(ε' / 4)) := by
      have hinv : (((N : ℝ) * (z_g m).im) ^ 2 *
          Real.sqrt (|(|(z_g m).re| - 2)| + (z_g m).im))⁻¹ ≤
          (((N : ℝ) * η) ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + ε' / 2))⁻¹ := by
        rw [him]
        exact inv_anti₀ (by positivity)
          (mul_le_mul_of_nonneg_left (by rwa [him] at hsqrt_κ) (by positivity))
      calc 2 * (N : ℝ) * η * ((N : ℝ) ^ (ε' / 32) *
              (((N : ℝ) * (z_g m).im) ^ 2 *
                Real.sqrt (|(|(z_g m).re| - 2)| + (z_g m).im))⁻¹)
          ≤ 2 * (N : ℝ) * η * ((N : ℝ) ^ (ε' / 32) *
              (((N : ℝ) * η) ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + ε' / 2))⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by positivity))
              (by positivity)
        _ = 2 * (N : ℝ) ^ (-(19 : ℝ) * ε' / 32) := by
            have hNη_ne : (N : ℝ) * η ≠ 0 := by positivity
            have hcancel : 2 * (N : ℝ) * η * ((N : ℝ) ^ (ε' / 32) *
                (((N : ℝ) * η) ^ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + ε' / 2))⁻¹) =
                2 * ((N : ℝ) ^ (ε' / 32) * ((N : ℝ)⁻¹ * η⁻¹) *
                  ((N : ℝ) ^ (-(1 : ℝ) / 3 + ε' / 2))⁻¹) := by
              field_simp [hN_pos.ne', hη_pos.ne']
            rw [hcancel]
            dsimp only [η]
            rw [← Real.rpow_neg_one, ← Real.rpow_neg hN_pos.le, ← Real.rpow_neg hN_pos.le,
              ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
            congr 2; ring
        _ ≤ 2 * (N : ℝ) ^ (-(ε' / 4)) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)) (by norm_num)
    -- Apply `card_eigenvalues_abs_sub_le_two_mul_im_trace` at `(E_g m, η)`
    have hcard := @card_eigenvalues_abs_sub_le_two_mul_im_trace N ⟨by omega⟩
      (H N ω) ((hW N hN1).isHermitian ω) (E_g m) η hη_pos
    have htr_im : ((N : ℂ)⁻¹ *
        (H N ω - (z_g m) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace).im ≤
        (resolventTransform (semicircleReal 0 1) (z_g m)).im +
          ‖(N : ℂ)⁻¹ * (H N ω - (z_g m) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
            resolventTransform (semicircleReal 0 1) (z_g m)‖ := by
      have h1 : ((N : ℂ)⁻¹ * (H N ω - (z_g m) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
          resolventTransform (semicircleReal 0 1) (z_g m)).im ≤
          ‖(N : ℂ)⁻¹ * (H N ω - (z_g m) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace -
            resolventTransform (semicircleReal 0 1) (z_g m)‖ :=
        (le_abs_self _).trans (Complex.abs_im_le_norm _)
      rw [Complex.sub_im] at h1; linarith
    have hcard_lt1 :
        (((Finset.univ : Finset (Fin (Fintype.card (Fin N)))).filter
          (fun k ↦ |((hW N hN1).isHermitian ω).eigenvalues₀ k - E_g m| ≤ η)).card : ℝ) < 1 := by
      change _ ≤ 2 * (N : ℝ) * η *
        ((N : ℂ)⁻¹ * (H N ω - (z_g m) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace).im at hcard
      have hprod_le : 2 * (N : ℝ) * η *
          ((N : ℂ)⁻¹ * (H N ω - (z_g m) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace).im ≤
          26 * (N : ℝ) ^ (-(ε' / 4)) := by
        have h1 := mul_le_mul_of_nonneg_left (htr_im.trans (add_le_add hm_im hext_m))
          (by positivity : 0 ≤ 2 * (N : ℝ) * η)
        rw [mul_add, mul_add ((N : ℝ) ^ (ε' / 32)), mul_add] at h1
        rw [ht1] at h1
        linarith
      have h26_lt : 26 * (N : ℝ) ^ (-(ε' / 4)) < 1 := by
        have hpos : 0 < (N : ℝ) ^ (-(ε' / 4)) := Real.rpow_pos_of_pos hN_pos _
        linarith
      linarith
    have hcard_ge1 : (1 : ℝ) ≤
        (((Finset.univ : Finset (Fin (Fintype.card (Fin N)))).filter
          (fun k ↦ |((hW N hN1).isHermitian ω).eigenvalues₀ k - E_g m| ≤ η)).card : ℝ) := by
      have hmem : j ∈ (Finset.univ : Finset (Fin (Fintype.card (Fin N)))).filter
          (fun k ↦ |((hW N hN1).isHermitian ω).eigenvalues₀ k - E_g m| ≤ η) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlam_near⟩
      exact_mod_cast Finset.card_pos.mpr ⟨j, hmem⟩
    linarith
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)

/-- **Two-sided sharp spectral edge bound**: for every `ε > 0` and `D > 0`, all eigenvalues of
`H_N` satisfy `|λ_k(H_N)| ≤ 2 + N^(-2/3 + ε)` with probability `≥ 1 - N^(-D)`. -/
theorem exists_N0_spectral_edge_bound
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hmom : HasUniformMoments H P μ)
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → ∀ (hN1 : 1 ≤ N),
      (P N).real {ω | ∃ k : Fin (Fintype.card (Fin N)),
        2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + ε) <
          |((hW N hN1).isHermitian ω).eigenvalues₀ k|} ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N₁, hN₁⟩ := exists_N0_sharp_upper_edge hW hmom hε (show 0 < D + 1 by positivity)
  have hW_neg : ∀ N : ℕ, 1 ≤ N → IsAsymptoticWignerMatrix (fun ω ↦ -H N ω) (P N) c₁ c₂ c₃ :=
    fun N hN ↦ (hW N hN).neg
  obtain ⟨N₂, hN₂⟩ := exists_N0_sharp_upper_edge hW_neg hmom.neg hε (show 0 < D + 1 by positivity)
  refine ⟨max 2 (max N₁ N₂), fun N hN hN1 ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN₁_le : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂_le : N₂ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  let S_pos : Set (Ω N) := {ω | ∃ k : Fin (Fintype.card (Fin N)),
    2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + ε) < ((hW N hN1).isHermitian ω).eigenvalues₀ k}
  let S_neg : Set (Ω N) := {ω | ∃ k : Fin (Fintype.card (Fin N)),
    2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + ε) < ((hW_neg N hN1).isHermitian ω).eigenvalues₀ k}
  have hsub : {ω | ∃ k : Fin (Fintype.card (Fin N)),
      2 + (N : ℝ) ^ (-(2 : ℝ) / 3 + ε) <
        |((hW N hN1).isHermitian ω).eigenvalues₀ k|} ⊆ S_pos ∪ S_neg := by
    rintro ω ⟨k, hk⟩
    rw [lt_abs] at hk
    rcases hk with hpos | hneg
    · exact Or.inl ⟨k, hpos⟩
    · refine Or.inr ⟨k.rev, ?_⟩
      have heq : ((hW_neg N hN1).isHermitian ω).eigenvalues₀ k.rev =
          -((hW N hN1).isHermitian ω).eigenvalues₀ k := by
        have h1 := ((hW N hN1).isHermitian ω).eigenvalues₀_neg k.rev
        rw [Fin.rev_rev] at h1
        exact h1
      rw [heq]; exact hneg
  have h1 : (P N).real S_pos ≤ (N : ℝ) ^ (-(D + 1)) := hN₁ N hN₁_le hN1
  have h2 : (P N).real S_neg ≤ (N : ℝ) ^ (-(D + 1)) := hN₂ N hN₂_le hN1
  have h2inv : 2 * (N : ℝ) ^ (-(D + 1)) ≤ (N : ℝ) ^ (-D) := by
    calc 2 * (N : ℝ) ^ (-(D + 1))
        = (2 / (N : ℝ)) * (N : ℝ) ^ (-D) := by
          rw [div_mul_eq_mul_div, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one,
            ← Real.rpow_add hN_pos]; congr 2; ring
      _ ≤ 1 * (N : ℝ) ^ (-D) :=
          mul_le_mul_of_nonneg_right
            ((div_le_one hN_pos).mpr (by exact_mod_cast hN2)) (by positivity)
      _ = (N : ℝ) ^ (-D) := one_mul _
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)

end SharpSpectralEdge

end ProbabilityTheory
