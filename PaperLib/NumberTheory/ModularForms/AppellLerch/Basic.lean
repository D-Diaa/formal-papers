module

public import PaperLib.NumberTheory.ModularForms.WeierstrassZeta

/-!
# Kac–Wakimoto Level-$m$ Theta Series and Rank-$1$ Appell–Lerch Functions

Analytic foundations of Kac–Wakimoto level-$m$ theta series and rank-$1$ Appell–Lerch / mock
theta functions $\Phi_1^{(\sigma)[m,s]}$, $\Phi_2^{(\sigma)[m,s]}$, $\Phi^{(\sigma)[m,s]}$,
and $\Phi^{(\sigma)[m,s]\ast}$ on the Poincaré upper half-plane $\mathbb{H}$.

## Main declarations

- `PaperLib.UpperHalfPlane.kacWakimotoTheta`, `PaperLib.UpperHalfPlane.kacWakimotoAltTheta`:
  Kac–Wakimoto level-$m$ theta series with `_def`, summability (`0 < m`), `HasSum`, entire
  differentiability, and shift/reflection laws (`kacWakimotoTheta_add_two_mul`,
  `kacWakimotoAltTheta_add_two_mul`).
- `PaperLib.UpperHalfPlane.appellPhi1`, `PaperLib.UpperHalfPlane.appellPhi2`,
  `PaperLib.UpperHalfPlane.appellPhi`, `PaperLib.UpperHalfPlane.appellPhiStar`: rank-$1$
  Appell–Lerch series with `_def`, $t$-factorization, swap symmetry
  (`appellPhi2_eq_appellPhi1_neg_swap`), diagonal vanishing (`appellPhi_neg_self`,
  `appellPhi_one_zero_neg_self`), summability/`HasSum` (`0 < m`), denominator nonvanishing
  (`one_sub_exp_add_int_mul_ne_zero`), holomorphy off $\mathbb{Z}\tau + \mathbb{Z}$, and
  simple-pole limits (`appellPhi1_sub_pole_differentiableAt_zero`,
  `tendsto_mul_appellPhi1_one_zero_nhdsNE_zero`,
  `tendsto_jacobiOddTheta_mul_appellPhi1_one_zero_nhdsNE_zero`).
- `PaperLib.UpperHalfPlane.appellPhi_one_zero_add_one`,
  `PaperLib.UpperHalfPlane.appellPhi_one_zero_add_tau`,
  `PaperLib.UpperHalfPlane.appellPhi1_one_zero_add_half`,
  `PaperLib.UpperHalfPlane.appellPhi1_one_zero_sub_half`,
  `PaperLib.UpperHalfPlane.two_mul_appellPhiStar_neg_half_half`: periodicity, quasi-periodicity,
  half-period doubling, and $\tau / 2$ reduction identities.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped Real UpperHalfPlane

namespace PaperLib.UpperHalfPlane

open _root_.UpperHalfPlane

/-! ### 1. Kac–Wakimoto Level-$m$ Theta Series -/

private def kacWakimotoTerm (σ : ℂ) (k m : ℝ) (τ : ℍ) (z : ℂ) (j : ℤ) : ℂ :=
  σ ^ j * cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) * z +
    2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) ^ 2 * (τ : ℂ))

/-- The Kac–Wakimoto level-$m$ theta series $\theta_{k, m}(\tau, z)$. -/
def kacWakimotoTheta (k m : ℝ) (τ : ℍ) (z : ℂ) : ℂ :=
  ∑' j : ℤ, cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) * z +
    2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) ^ 2 * (τ : ℂ))

/-- Definitional formula for `PaperLib.UpperHalfPlane.kacWakimotoTheta`. -/
theorem kacWakimotoTheta_def (k m : ℝ) (τ : ℍ) (z : ℂ) :
    kacWakimotoTheta k m τ z =
      ∑' j : ℤ, cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) * z +
        2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) ^ 2 * (τ : ℂ)) := by
  rfl

/-- The alternating Kac–Wakimoto level-$m$ theta series $\theta_{k, m}^{(-)}(\tau, z)$. -/
def kacWakimotoAltTheta (k m : ℝ) (τ : ℍ) (z : ℂ) : ℂ :=
  ∑' j : ℤ, (-1 : ℂ) ^ j *
    cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) * z +
      2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) ^ 2 * (τ : ℂ))

/-- Definitional formula for `PaperLib.UpperHalfPlane.kacWakimotoAltTheta`. -/
theorem kacWakimotoAltTheta_def (k m : ℝ) (τ : ℍ) (z : ℂ) :
    kacWakimotoAltTheta k m τ z = ∑' j : ℤ, (-1 : ℂ) ^ j *
      cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) * z +
        2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) ^ 2 * (τ : ℂ)) := by
  rfl

private lemma norm_exp_two_pi_I_mul_real (r : ℝ) (w : ℂ) :
    ‖cexp (2 * π * Complex.I * (r : ℂ) * w)‖ = Real.exp (-2 * π * r * w.im) := by
  rw [Complex.norm_exp, show 2 * π * Complex.I * (r : ℂ) * w =
    ((2 * π * r : ℝ) : ℂ) * (Complex.I * w) by push_cast; ring,
    Complex.re_ofReal_mul, Complex.I_mul_re]; ring_nf

private lemma abs_mul_le_of_abs_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : -(a * b) ≤ A * B :=
  (le_abs_self _).trans <| by
    rw [abs_neg, abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) (le_trans (abs_nonneg _) ha)

private lemma exists_summable_bound_kacWakimotoTerm (σ : ℂ) (hσ : ‖σ‖ = 1) (k : ℝ) {m : ℝ}
    (hm : 0 < m) (τ : ℍ) (S : ℝ) :
    ∃ u : ℤ → ℝ, Summable u ∧
      ∀ z : ℂ, |z.im| ≤ S → ∀ j : ℤ, ‖kacWakimotoTerm σ k m τ z j‖ ≤ u j := by
  set c := k / (2 * m); set T := 2 * m * τ.im
  set S' := m * (2 * |c| * τ.im + S); set C := Real.exp (2 * π * m * |c| * S)
  refine ⟨fun j ↦ C * Real.exp (-π * (T * (j : ℝ) ^ 2 - 2 * S' * |(j : ℝ)|)),
    by simpa only [pow_zero, one_mul, Int.cast_abs] using (summable_pow_mul_jacobiTheta₂_term_bound
      S' (mul_pos (mul_pos two_pos hm) τ.im_pos) 0).mul_left C, fun z hz j ↦ ?_⟩
  dsimp only [kacWakimotoTerm, C]
  rw [norm_mul, norm_zpow, hσ, one_zpow, one_mul,
    show 2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) * z +
        2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) / (2 * (m : ℂ))) ^ 2 * (τ : ℂ) =
      2 * π * Complex.I * (((m * ((j : ℝ) + c) : ℝ) : ℂ)) * z +
        2 * π * Complex.I * (((m * ((j : ℝ) + c) ^ 2 : ℝ) : ℂ)) * (τ : ℂ) by push_cast [c]; ring,
    Complex.exp_add, norm_mul, norm_exp_two_pi_I_mul_real, norm_exp_two_pi_I_mul_real,
    ← Real.exp_add, ← Real.exp_add, coe_im]
  apply Real.exp_le_exp.mpr
  have h1 : 0 ≤ 2 * π * m * (c ^ 2 * τ.im) := by positivity [Real.pi_pos, hm, τ.im_pos]
  have habs : |2 * c * τ.im + z.im| ≤ 2 * |c| * τ.im + S := (abs_add_le _ _).trans
    (add_le_add (by rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos τ.im_pos]) hz)
  have hcomb := mul_le_mul_of_nonneg_left (add_le_add (abs_mul_le_of_abs_le (le_rfl : |c| ≤ _) hz)
    (abs_mul_le_of_abs_le habs (le_rfl : |(j : ℝ)| ≤ _))) (by positivity : 0 ≤ 2 * π * m)
  dsimp only [T, S']; linarith

private lemma summable_kacWakimotoTerm {σ : ℂ} (hσ : ‖σ‖ = 1) (k : ℝ) {m : ℝ} (hm : 0 < m)
    (τ : ℍ) (z : ℂ) : Summable (kacWakimotoTerm σ k m τ z) :=
  (exists_summable_bound_kacWakimotoTerm σ hσ k hm τ |z.im|).choose_spec.1.of_norm_bounded
    ((exists_summable_bound_kacWakimotoTerm σ hσ k hm τ |z.im|).choose_spec.2 z le_rfl)

private lemma differentiable_kacWakimotoTerm {σ : ℂ} (hσ : ‖σ‖ = 1) (k : ℝ) {m : ℝ} (hm : 0 < m)
    (τ : ℍ) : Differentiable ℂ (fun z ↦ ∑' j : ℤ, kacWakimotoTerm σ k m τ z j) := by
  intro z₀; set S := |z₀.im| + 1
  obtain ⟨u, hu, hle⟩ := exists_summable_bound_kacWakimotoTerm σ hσ k hm τ S
  have hU : IsOpen {z : ℂ | |z.im| < S} :=
    (continuous_abs.comp Complex.continuous_im).isOpen_preimage _ isOpen_Iio
  exact (Complex.differentiableOn_tsum_of_summable_norm hu (fun j ↦ (by
    dsimp only [kacWakimotoTerm]; fun_prop :
      Differentiable ℂ (fun z ↦ kacWakimotoTerm σ k m τ z j)).differentiableOn)
    hU fun j z hz ↦ hle z (le_of_lt hz) j).differentiableAt
    (hU.mem_nhds (by simp only [mem_ofPred_eq, S]; linarith))

/-- Summability of the Kac–Wakimoto level-$m$ theta series for $m > 0$. -/
theorem summable_kacWakimotoTheta (k : ℝ) {m : ℝ} (hm : 0 < m) (τ : ℍ) (z : ℂ) :
    Summable fun j : ℤ ↦ cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) /
      (2 * (m : ℂ))) * z + 2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) /
      (2 * (m : ℂ))) ^ 2 * (τ : ℂ)) :=
  (summable_kacWakimotoTerm norm_one k hm τ z).congr fun j ↦ by simp [kacWakimotoTerm]

/-- Series convergence of `PaperLib.UpperHalfPlane.kacWakimotoTheta` for $m > 0$. -/
theorem hasSum_kacWakimotoTheta (k : ℝ) {m : ℝ} (hm : 0 < m) (τ : ℍ) (z : ℂ) :
    HasSum (fun j : ℤ ↦ cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) /
      (2 * (m : ℂ))) * z + 2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) /
      (2 * (m : ℂ))) ^ 2 * (τ : ℂ))) (kacWakimotoTheta k m τ z) :=
  (summable_kacWakimotoTheta k hm τ z).hasSum

/-- Summability of the alternating Kac–Wakimoto level-$m$ theta series for $m > 0$. -/
theorem summable_kacWakimotoAltTheta (k : ℝ) {m : ℝ} (hm : 0 < m) (τ : ℍ) (z : ℂ) :
    Summable fun j : ℤ ↦ (-1 : ℂ) ^ j * cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) +
      (k : ℂ) / (2 * (m : ℂ))) * z + 2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) /
      (2 * (m : ℂ))) ^ 2 * (τ : ℂ)) := summable_kacWakimotoTerm (by simp) k hm τ z

/-- Series convergence of `PaperLib.UpperHalfPlane.kacWakimotoAltTheta` for $m > 0$. -/
theorem hasSum_kacWakimotoAltTheta (k : ℝ) {m : ℝ} (hm : 0 < m) (τ : ℍ) (z : ℂ) :
    HasSum (fun j : ℤ ↦ (-1 : ℂ) ^ j * cexp (2 * π * Complex.I * (m : ℂ) * ((j : ℂ) +
      (k : ℂ) / (2 * (m : ℂ))) * z + 2 * π * Complex.I * (m : ℂ) * ((j : ℂ) + (k : ℂ) /
      (2 * (m : ℂ))) ^ 2 * (τ : ℂ))) (kacWakimotoAltTheta k m τ z) :=
  (summable_kacWakimotoAltTheta k hm τ z).hasSum

/-- For $m > 0$ and $\tau \in \mathbb{H}$, `z ↦ kacWakimotoTheta k m τ z` is entire. -/
theorem differentiable_kacWakimotoTheta (k : ℝ) {m : ℝ} (hm : 0 < m) (τ : ℍ) :
    Differentiable ℂ (kacWakimotoTheta k m τ) := by
  rw [show kacWakimotoTheta k m τ = fun z ↦ ∑' j : ℤ, kacWakimotoTerm 1 k m τ z j from
    funext fun z ↦ by rw [kacWakimotoTheta_def]; exact tsum_congr fun j ↦ by simp [kacWakimotoTerm]]
  exact differentiable_kacWakimotoTerm norm_one k hm τ

/-- For $m > 0$ and $\tau \in \mathbb{H}$, `z ↦ kacWakimotoAltTheta k m τ z` is entire. -/
theorem differentiable_kacWakimotoAltTheta (k : ℝ) {m : ℝ} (hm : 0 < m) (τ : ℍ) :
    Differentiable ℂ (kacWakimotoAltTheta k m τ) := differentiable_kacWakimotoTerm (by simp) k hm τ

private lemma kacWakimoto_shift (k : ℝ) {m : ℝ} (hm : m ≠ 0) (j : ℤ) :
    (j : ℂ) + ((k + 2 * m : ℝ) : ℂ) / (2 * (m : ℂ)) =
      (((j + 1 : ℤ) : ℂ)) + (k : ℂ) / (2 * (m : ℂ)) := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm; push_cast; field_simp [hmC]; ring

/-- Shifting $k$ by $2m$ leaves `kacWakimotoTheta` invariant. -/
@[simp, grind =]
theorem kacWakimotoTheta_add_two_mul (k : ℝ) {m : ℝ} (hm : m ≠ 0) (τ : ℍ) (z : ℂ) :
    kacWakimotoTheta (k + 2 * m) m τ z = kacWakimotoTheta k m τ z := by
  rw [kacWakimotoTheta_def, kacWakimotoTheta_def]
  conv_rhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  exact tsum_congr fun j ↦ by simp only [Equiv.coe_addRight, kacWakimoto_shift k hm j]

/-- Shifting $k$ by $2m$ negates `kacWakimotoAltTheta`. -/
@[simp, grind =]
theorem kacWakimotoAltTheta_add_two_mul (k : ℝ) {m : ℝ} (hm : m ≠ 0) (τ : ℍ) (z : ℂ) :
    kacWakimotoAltTheta (k + 2 * m) m τ z = -kacWakimotoAltTheta k m τ z := by
  rw [kacWakimotoAltTheta_def, kacWakimotoAltTheta_def, ← tsum_neg]
  conv_rhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  have hsign : -((-1 : ℂ) ^ (j + 1)) = (-1 : ℂ) ^ j := by
    rw [zpow_add₀ (by norm_num), zpow_one]; ring
  simp only [Equiv.coe_addRight, kacWakimoto_shift k hm j, ← neg_mul, hsign]

/-- Reflection symmetry $\theta_{-k, m}(\tau, -z) = \theta_{k, m}(\tau, z)$. -/
@[simp, grind =]
theorem kacWakimotoTheta_neg_neg (k m : ℝ) (τ : ℍ) (z : ℂ) :
    kacWakimotoTheta (-k) m τ (-z) = kacWakimotoTheta k m τ z := by
  rw [kacWakimotoTheta_def, kacWakimotoTheta_def, ← (Equiv.neg ℤ).tsum_eq]
  exact tsum_congr fun j ↦ by
    simp only [Equiv.neg_apply, Int.cast_neg, Complex.ofReal_neg]; congr 1; ring

/-- Reflection symmetry $\theta_{-k, m}^{(-)}(\tau, -z) = \theta_{k, m}^{(-)}(\tau, z)$. -/
@[simp, grind =]
theorem kacWakimotoAltTheta_neg_neg (k m : ℝ) (τ : ℍ) (z : ℂ) :
    kacWakimotoAltTheta (-k) m τ (-z) = kacWakimotoAltTheta k m τ z := by
  rw [kacWakimotoAltTheta_def, kacWakimotoAltTheta_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun j ↦ ?_; simp only [Equiv.neg_apply, Int.cast_neg, Complex.ofReal_neg]
  congr 1 <;> [rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]; (congr 1; ring)]

/-! ### 2. Rank-$1$ Appell–Lerch / Mock Theta Functions -/

private def appellPhi1Term (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ : ℂ) (j : ℤ) : ℂ :=
  σ ^ j * (cexp (2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) +
    2 * π * Complex.I * (s : ℂ) * z₁) *
    cexp (2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * (τ : ℂ))) /
    (1 - cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)))

private def appellPhi2Term (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ : ℂ) (j : ℤ) : ℂ :=
  σ ^ j * (cexp (-2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) -
    2 * π * Complex.I * (s : ℂ) * z₂) *
    cexp (2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * (τ : ℂ))) /
    (1 - cexp (-2 * π * Complex.I * z₂) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)))

private lemma appellPhi2_term_eq_appellPhi1_term (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ : ℂ)
    (j : ℤ) : appellPhi2Term σ m s τ z₁ z₂ j = appellPhi1Term σ m s τ (-z₂) (-z₁) j := by
  dsimp only [appellPhi2Term, appellPhi1Term]
  rw [show -2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) - 2 * π * Complex.I * (s : ℂ) * z₂ =
      2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (-z₂ + -z₁) + 2 * π * Complex.I * (s : ℂ) * (-z₂)
      by ring, show -2 * π * Complex.I * z₂ = 2 * π * Complex.I * (-z₂) by ring]

/-- First component $\Phi_1^{(\sigma)[m,s]}(\tau, z_1, z_2, t)$ of the rank-$1$ Appell–Lerch
sum. -/
def appellPhi1 (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) : ℂ :=
  cexp (-2 * π * Complex.I * (m : ℂ) * t) *
    ∑' j : ℤ, σ ^ j * (cexp (2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) +
      2 * π * Complex.I * (s : ℂ) * z₁) *
      cexp (2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * (τ : ℂ))) /
      (1 - cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)))

/-- Definitional formula for `PaperLib.UpperHalfPlane.appellPhi1`. -/
theorem appellPhi1_def (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhi1 σ m s τ z₁ z₂ t = cexp (-2 * π * Complex.I * (m : ℂ) * t) *
      ∑' j : ℤ, σ ^ j * (cexp (2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) +
        2 * π * Complex.I * (s : ℂ) * z₁) *
        cexp (2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * (τ : ℂ))) /
        (1 - cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) := by
  rfl

/-- Second component $\Phi_2^{(\sigma)[m,s]}(\tau, z_1, z_2, t)$ of the rank-$1$ Appell–Lerch
sum. -/
def appellPhi2 (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) : ℂ :=
  cexp (-2 * π * Complex.I * (m : ℂ) * t) *
    ∑' j : ℤ, σ ^ j * (cexp (-2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) -
      2 * π * Complex.I * (s : ℂ) * z₂) *
      cexp (2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * (τ : ℂ))) /
      (1 - cexp (-2 * π * Complex.I * z₂) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)))

/-- Definitional formula for `PaperLib.UpperHalfPlane.appellPhi2`. -/
theorem appellPhi2_def (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhi2 σ m s τ z₁ z₂ t = cexp (-2 * π * Complex.I * (m : ℂ) * t) *
      ∑' j : ℤ, σ ^ j * (cexp (-2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) -
        2 * π * Complex.I * (s : ℂ) * z₂) *
        cexp (2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * (τ : ℂ))) /
        (1 - cexp (-2 * π * Complex.I * z₂) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) := by
  rfl

/-- Difference Appell–Lerch function $\Phi^{(\sigma)[m,s]} = \Phi_1 - \Phi_2$. -/
def appellPhi (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) : ℂ :=
  appellPhi1 σ m s τ z₁ z₂ t - appellPhi2 σ m s τ z₁ z₂ t

/-- Definitional formula for `PaperLib.UpperHalfPlane.appellPhi`. -/
theorem appellPhi_def (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhi σ m s τ z₁ z₂ t = appellPhi1 σ m s τ z₁ z₂ t - appellPhi2 σ m s τ z₁ z₂ t := by
  rfl

/-- Sum Appell–Lerch function $\Phi^{(\sigma)[m,s]\ast} = \Phi_1 + \Phi_2$. -/
def appellPhiStar (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) : ℂ :=
  appellPhi1 σ m s τ z₁ z₂ t + appellPhi2 σ m s τ z₁ z₂ t

/-- Definitional formula for `PaperLib.UpperHalfPlane.appellPhiStar`. -/
theorem appellPhiStar_def (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhiStar σ m s τ z₁ z₂ t =
      appellPhi1 σ m s τ z₁ z₂ t + appellPhi2 σ m s τ z₁ z₂ t := by
  rfl

/-- Variable-swap symmetry $\Phi_2(\tau, z_1, z_2, t) = \Phi_1(\tau, -z_2, -z_1, t)$. -/
theorem appellPhi2_eq_appellPhi1_neg_swap (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhi2 σ m s τ z₁ z₂ t = appellPhi1 σ m s τ (-z₂) (-z₁) t := by
  rw [appellPhi2_def, appellPhi1_def]
  exact congrArg _ (tsum_congr fun j ↦ appellPhi2_term_eq_appellPhi1_term σ m s τ z₁ z₂ j)

/-- Factoring out the $t$-dependence from `appellPhi1`. -/
theorem appellPhi1_t (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhi1 σ m s τ z₁ z₂ t =
      cexp (-2 * π * Complex.I * (m : ℂ) * t) * appellPhi1 σ m s τ z₁ z₂ 0 := by
  simp [appellPhi1_def]

/-- Factoring out the $t$-dependence from `appellPhi2`. -/
theorem appellPhi2_t (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhi2 σ m s τ z₁ z₂ t =
      cexp (-2 * π * Complex.I * (m : ℂ) * t) * appellPhi2 σ m s τ z₁ z₂ 0 := by
  simp [appellPhi2_def]

/-- Factoring out the $t$-dependence from `appellPhi`. -/
theorem appellPhi_t (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhi σ m s τ z₁ z₂ t =
      cexp (-2 * π * Complex.I * (m : ℂ) * t) * appellPhi σ m s τ z₁ z₂ 0 := by
  rw [appellPhi_def, appellPhi_def, appellPhi1_t, appellPhi2_t, mul_sub]

/-- Factoring out the $t$-dependence from `appellPhiStar`. -/
theorem appellPhiStar_t (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhiStar σ m s τ z₁ z₂ t =
      cexp (-2 * π * Complex.I * (m : ℂ) * t) * appellPhiStar σ m s τ z₁ z₂ 0 := by
  rw [appellPhiStar_def, appellPhiStar_def, appellPhi1_t, appellPhi2_t, mul_add]

/-- Vanishing of `appellPhi` along the anti-diagonal $z_1 = -z_2$. -/
@[simp, grind =]
theorem appellPhi_neg_self (σ : ℂ) (m s : ℝ) (τ : ℍ) (z₂ t : ℂ) :
    appellPhi σ m s τ (-z₂) z₂ t = 0 := by
  rw [appellPhi_def, appellPhi2_eq_appellPhi1_neg_swap, neg_neg, sub_self]

/-- Vanishing of $\Phi^{[1,0]}(\tau, -z_2, z_2, 0)$. -/
theorem appellPhi_one_zero_neg_self (τ : ℍ) (z₂ : ℂ) : appellPhi 1 1 0 τ (-z₂) z₂ 0 = 0 :=
  appellPhi_neg_self 1 1 0 τ z₂ 0

/-! ### 3. Denominator Nonvanishing and Series Convergence -/

/-- Away from $\mathbb{Z}\tau + \mathbb{Z}$, the denominators $1 - e^{2\pi i z} e^{2\pi i j \tau}$
never vanish. -/
theorem one_sub_exp_add_int_mul_ne_zero {τ : ℍ} {z : ℂ} (hz : z ∉ τ.periodPair.lattice) (j : ℤ) :
    1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (show cexp (2 * π * Complex.I * (z + (j : ℂ) *
    (τ : ℂ))) = 1 by rw [mul_add, Complex.exp_add, ← mul_assoc (2 * π * Complex.I)]; exact
      (sub_eq_zero.mp h0).symm)
  have hlin : z + (j : ℂ) * (τ : ℂ) = (k : ℂ) := mul_left_cancel₀
    (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 * π * Complex.I : ℂ) ≠ 0) (by rw [hk]; ring)
  exact hz (by
    rw [show z = ((-j : ℤ) : ℂ) * (τ : ℂ) + (k : ℂ) by push_cast; linear_combination hlin]
    exact intCast_mul_add_intCast_mem_lattice_periodPair τ (-j) k)

private lemma one_sub_exp_neg_add_int_mul_ne_zero {τ : ℍ} {z₂ : ℂ}
    (hz₂ : z₂ ∉ τ.periodPair.lattice) (j : ℤ) :
    1 - cexp (-2 * π * Complex.I * z₂) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)) ≠ 0 := by
  have hneg : -z₂ ∉ τ.periodPair.lattice :=
    fun h ↦ hz₂ (by simpa using τ.periodPair.lattice.neg_mem h)
  simpa only [show 2 * π * Complex.I * -z₂ = -2 * π * Complex.I * z₂ by ring] using
    one_sub_exp_add_int_mul_ne_zero hneg j

private lemma exp_two_pi_I_add_half (z : ℂ) :
    cexp (2 * π * Complex.I * (z + 1 / 2)) = -cexp (2 * π * Complex.I * z) := by
  rw [show 2 * π * Complex.I * (z + 1 / 2) = 2 * π * Complex.I * z + π * Complex.I by ring,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

private lemma one_add_exp_add_int_mul_ne_zero {τ : ℍ} {z₁ : ℂ}
    (hz₁' : z₁ + 1 / 2 ∉ τ.periodPair.lattice) (j : ℤ) :
    1 + cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)) ≠ 0 := by
  simpa only [exp_two_pi_I_add_half, neg_mul, sub_neg_eq_add] using
    one_sub_exp_add_int_mul_ne_zero hz₁' j

private lemma norm_zpow_le_exp_log_abs (σ : ℂ) (j : ℤ) :
    ‖σ ^ j‖ ≤ Real.exp (Real.log (max ‖σ‖ ‖σ‖⁻¹ + 1) * |(j : ℝ)|) := by
  set M := max ‖σ‖ ‖σ‖⁻¹ + 1; have hMpos : 0 < M := by positivity [norm_nonneg σ]
  have hpow : ‖σ ^ j‖ ≤ M ^ j.natAbs := by
    cases j with
    | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, norm_pow, Int.natAbs_natCast]
                 exact pow_le_pow_left₀ (norm_nonneg σ)
                   ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) n
    | negSucc n =>
      rw [Int.negSucc_eq, zpow_neg, norm_inv, ← Nat.cast_succ, zpow_natCast, norm_pow,
        ← inv_pow, Int.natAbs_neg, Int.natAbs_natCast]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg σ))
        ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) (n + 1)
  have habs : (j.natAbs : ℝ) = |(j : ℝ)| := by
    cases j with
    | ofNat n => simp
    | negSucc n => rw [Int.natAbs_negSucc, Int.cast_negSucc, abs_neg, abs_of_pos (by positivity)]
  refine hpow.trans ?_; conv_lhs => rw [← Real.exp_log hMpos, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by rw [mul_comm, habs])

private lemma exists_summable_bound_appellPhi1_numer (σ : ℂ) {m : ℝ} (hm : 0 < m) (s : ℝ)
    (τ : ℍ) (S₁ S₂ : ℝ) :
    ∃ u : ℤ → ℝ, Summable u ∧
      ∀ z₁ z₂ : ℂ, |z₁.im| ≤ S₁ → |z₂.im| ≤ S₂ → ∀ j : ℤ,
        ‖σ ^ j * (cexp (2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) +
          2 * π * Complex.I * (s : ℂ) * z₁) *
          cexp (2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * (τ : ℂ)))‖ ≤
          u j := by
  set M := max ‖σ‖ ‖σ‖⁻¹ + 1; set T := 2 * m * τ.im
  set S' := m * (S₁ + S₂) + |s| * τ.im + Real.log M / (2 * π); set C := Real.exp (2 * π * |s| * S₁)
  refine ⟨fun j ↦ C * Real.exp (-π * (T * (j : ℝ) ^ 2 - 2 * S' * |(j : ℝ)|)),
    by simpa only [pow_zero, one_mul, Int.cast_abs] using (summable_pow_mul_jacobiTheta₂_term_bound
      S' (mul_pos (mul_pos two_pos hm) τ.im_pos) 0).mul_left C, fun z₁ z₂ hz₁ hz₂ j ↦ ?_⟩
  rw [norm_mul, norm_mul,
    show 2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) + 2 * π * Complex.I * (s : ℂ) * z₁ =
      2 * π * Complex.I * (((m * (j : ℝ) : ℝ) : ℂ)) * (z₁ + z₂) +
        2 * π * Complex.I * (s : ℂ) * z₁ by push_cast; ring,
    show 2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * (τ : ℂ) =
      2 * π * Complex.I * (((m * (j : ℝ) ^ 2 + s * (j : ℝ) : ℝ) : ℂ)) * (τ : ℂ) by push_cast; ring,
    Complex.exp_add, norm_mul, norm_exp_two_pi_I_mul_real, norm_exp_two_pi_I_mul_real,
    norm_exp_two_pi_I_mul_real, Complex.add_im, coe_im]
  refine (mul_le_mul_of_nonneg_right (norm_zpow_le_exp_log_abs σ j) (by positivity)).trans ?_
  dsimp only [C]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hs1 := mul_le_mul_of_nonneg_left (abs_mul_le_of_abs_le (le_rfl : |s| ≤ |s|) hz₁)
    (by positivity : 0 ≤ 2 * π)
  have hcoeff : |m * (z₁.im + z₂.im) + s * τ.im| ≤ m * (S₁ + S₂) + |s| * τ.im :=
    (abs_add_le _ _).trans (add_le_add (by
      rw [abs_mul, abs_of_pos hm]; exact mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add hz₁ hz₂)) hm.le) (by rw [abs_mul, abs_of_pos τ.im_pos]))
  have hlinj := mul_le_mul_of_nonneg_left (abs_mul_le_of_abs_le hcoeff (le_rfl : |(j : ℝ)| ≤ _))
    (by positivity : 0 ≤ 2 * π)
  have hS'mul : 2 * π * S' * |(j : ℝ)| = 2 * π * ((m * (S₁ + S₂) + |s| * τ.im) * |(j : ℝ)|) +
      Real.log (max ‖σ‖ ‖σ‖⁻¹ + 1) * |(j : ℝ)| := by
    have hpi_ne : (2 * π : ℝ) ≠ 0 := by positivity
    dsimp only [S', M]; field_simp [hpi_ne]
  dsimp only [T]; linarith

private lemma eventually_cofinite_nat_le_abs (N : ℕ) : ∀ᶠ j : ℤ in cofinite, (N : ℝ) ≤ |(j : ℝ)| :=
  have hfin : Set.Finite {j : ℤ | |(j : ℝ)| < (N : ℝ)} :=
    (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset fun j hj ↦ by
      simp only [mem_ofPred_eq, mem_Icc] at hj ⊢; exact abs_le.mp (by exact_mod_cast hj.le)
  by simpa only [eventually_cofinite, not_le] using hfin

private lemma abs_im_le_add_one_of_mem_ball {z₀ z : ℂ} (hz : z ∈ Metric.ball z₀ 1) :
    |z.im| ≤ |z₀.im| + 1 := by
  have him : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
  have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hadd := abs_add_le (z.im - z₀.im) z₀.im; rw [sub_add_cancel] at hadd; linarith

private lemma norm_exp_two_pi_I_mul_add_int (τ : ℍ) (z₁ : ℂ) (j : ℤ) :
    ‖cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))‖ =
      Real.exp (-2 * π * z₁.im - 2 * π * (j : ℝ) * τ.im) := by
  rw [show 2 * π * Complex.I * z₁ = 2 * π * Complex.I * ((1 : ℝ) : ℂ) * z₁ by simp,
    show 2 * π * Complex.I * (j : ℂ) * (τ : ℂ) = 2 * π * Complex.I * (((j : ℝ) : ℂ)) * (τ : ℂ)
      by simp, norm_mul, norm_exp_two_pi_I_mul_real, norm_exp_two_pi_I_mul_real, ← Real.exp_add,
    coe_im]; congr 1; ring

private lemma sub_le_norm_one_sub_exp_of_abs_le {τ : ℍ} {z₁ : ℂ} {S₁ ε : ℝ}
    (hz₁ : |z₁.im| ≤ S₁) {j : ℤ} (hj : (S₁ + ε / (2 * π)) / τ.im ≤ |(j : ℝ)|) :
    min (1 - Real.exp (-ε)) (Real.exp ε - 1) ≤
      ‖1 - cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))‖ := by
  set w := cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))
  have hnorm : ‖w‖ = Real.exp (-2 * π * z₁.im - 2 * π * (j : ℝ) * τ.im) :=
    norm_exp_two_pi_I_mul_add_int τ z₁ j
  have hjτ : S₁ + ε / (2 * π) ≤ |(j : ℝ)| * τ.im := (div_le_iff₀ τ.im_pos).mp hj
  have h2pi_mul : 2 * π * (S₁ + ε / (2 * π)) = 2 * π * S₁ + ε := by
    have h2pi_ne : (2 * π : ℝ) ≠ 0 := by positivity
    field_simp [h2pi_ne]
  rcases le_or_gt 0 (j : ℝ) with hj0 | hj0
  · rw [abs_of_nonneg hj0] at hjτ
    have hw : ‖w‖ ≤ Real.exp (-ε) := by
      rw [hnorm]; exact Real.exp_le_exp.mpr
        (by have := (neg_le_abs z₁.im).trans hz₁; nlinarith [Real.pi_pos, h2pi_mul])
    exact (min_le_left _ _).trans <| (by rw [norm_one]; linarith :
      1 - Real.exp (-ε) ≤ ‖(1 : ℂ)‖ - ‖w‖).trans (norm_sub_norm_le _ _)
  · rw [abs_of_neg hj0] at hjτ
    have hw : Real.exp ε ≤ ‖w‖ := by
      rw [hnorm]; exact Real.exp_le_exp.mpr
        (by have := (le_abs_self z₁.im).trans hz₁; nlinarith [Real.pi_pos, h2pi_mul])
    exact (min_le_right _ _).trans <| (by rw [norm_one]; linarith :
      Real.exp ε - 1 ≤ ‖w‖ - ‖(1 : ℂ)‖).trans <| (norm_sub_norm_le _ _).trans (norm_sub_rev _ _).le

private lemma half_le_norm_one_sub_exp_of_ge {τ : ℍ} {z₁ : ℂ} {S₁ : ℝ} (hz₁ : |z₁.im| ≤ S₁)
    {j : ℤ} (hj : (S₁ + 1) / τ.im ≤ |(j : ℝ)|) :
    1 / 2 ≤ ‖1 - cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))‖ := by
  have hexp : (2 : ℝ) < Real.exp (2 * π) := by
    have h2pi : (1 : ℝ) < 2 * π := by linarith [Real.two_le_pi]
    linarith [Real.add_one_lt_exp (by positivity : (2 * π : ℝ) ≠ 0)]
  have h1 : 1 / 2 ≤ 1 - Real.exp (-(2 * π)) := by
    rw [Real.exp_neg]; linarith [inv_anti₀ two_pos hexp.le]
  exact (le_min h1 (by linarith)).trans
    (sub_le_norm_one_sub_exp_of_abs_le hz₁ (by simpa [Real.pi_ne_zero] using hj))

/-- Summability of the summands in `PaperLib.UpperHalfPlane.appellPhi1` for $m > 0$. -/
theorem summable_appellPhi1_term (σ : ℂ) {m : ℝ} (hm : 0 < m) (s : ℝ) (τ : ℍ) (z₁ z₂ : ℂ) :
    Summable fun j : ℤ ↦ σ ^ j * (cexp (2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) +
      2 * π * Complex.I * (s : ℂ) * z₁) *
      cexp (2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * (τ : ℂ))) /
      (1 - cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) := by
  obtain ⟨u, hu, hle⟩ := exists_summable_bound_appellPhi1_numer σ hm s τ |z₁.im| |z₂.im|
  obtain ⟨N, hN⟩ := exists_nat_ge ((|z₁.im| + 1) / τ.im)
  refine (hu.mul_left 2).of_norm_bounded_eventually ((eventually_cofinite_nat_le_abs N).mono
    fun j hj ↦ ?_)
  have hden := half_le_norm_one_sub_exp_of_ge (z₁ := z₁) (S₁ := |z₁.im|) le_rfl (hN.trans hj)
  have hnum := hle z₁ z₂ le_rfl le_rfl j
  rw [norm_div]
  calc ‖σ ^ j * (cexp _ * cexp _)‖ / ‖1 - cexp (2 * π * Complex.I * z₁) * _‖
      ≤ u j / (1 / 2) := div_le_div₀ ((norm_nonneg _).trans hnum) hnum (by positivity) hden
    _ = 2 * u j := by ring

/-- Series convergence of `PaperLib.UpperHalfPlane.appellPhi1` for $m > 0$. -/
theorem hasSum_appellPhi1 (σ : ℂ) {m : ℝ} (hm : 0 < m) (s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    HasSum (fun j : ℤ ↦ cexp (-2 * π * Complex.I * (m : ℂ) * t) *
      (σ ^ j * (cexp (2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) +
        2 * π * Complex.I * (s : ℂ) * z₁) *
        cexp (2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * (τ : ℂ))) /
        (1 - cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)))))
      (appellPhi1 σ m s τ z₁ z₂ t) := (summable_appellPhi1_term σ hm s τ z₁ z₂).hasSum.mul_left _

/-- Summability of the summands in `PaperLib.UpperHalfPlane.appellPhi2` for $m > 0$. -/
theorem summable_appellPhi2_term (σ : ℂ) {m : ℝ} (hm : 0 < m) (s : ℝ) (τ : ℍ) (z₁ z₂ : ℂ) :
    Summable fun j : ℤ ↦ σ ^ j * (cexp (-2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) -
      2 * π * Complex.I * (s : ℂ) * z₂) *
      cexp (2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * (τ : ℂ))) /
      (1 - cexp (-2 * π * Complex.I * z₂) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) :=
  (summable_appellPhi1_term σ hm s τ (-z₂) (-z₁)).congr fun j ↦
    (appellPhi2_term_eq_appellPhi1_term σ m s τ z₁ z₂ j).symm

/-- Series convergence of `PaperLib.UpperHalfPlane.appellPhi2` for $m > 0$. -/
theorem hasSum_appellPhi2 (σ : ℂ) {m : ℝ} (hm : 0 < m) (s : ℝ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    HasSum (fun j : ℤ ↦ cexp (-2 * π * Complex.I * (m : ℂ) * t) *
      (σ ^ j * (cexp (-2 * π * Complex.I * (m : ℂ) * (j : ℂ) * (z₁ + z₂) -
        2 * π * Complex.I * (s : ℂ) * z₂) *
        cexp (2 * π * Complex.I * ((m : ℂ) * (j : ℂ) ^ 2 + (s : ℂ) * (j : ℂ)) * (τ : ℂ))) /
        (1 - cexp (-2 * π * Complex.I * z₂) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)))))
      (appellPhi2 σ m s τ z₁ z₂ t) := (summable_appellPhi2_term σ hm s τ z₁ z₂).hasSum.mul_left _

/-! ### 4. Holomorphy and Simple-Pole Behavior at $z_1 = 0$ -/

/-- Holomorphy of `z₁ ↦ appellPhi1 σ m s τ z₁ z₂ t` away from $\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem differentiableOn_appellPhi1 (σ : ℂ) {m : ℝ} (hm : 0 < m) (s : ℝ) (τ : ℍ) (z₂ t : ℂ) :
    DifferentiableOn ℂ (fun z₁ ↦ appellPhi1 σ m s τ z₁ z₂ t) (τ.periodPair.lattice : Set ℂ)ᶜ := by
  intro z₀ hz₀; set S₁ := |z₀.im| + 1
  obtain ⟨u, hu, hle⟩ := exists_summable_bound_appellPhi1_numer σ hm s τ S₁ |z₂.im|
  obtain ⟨N, hN⟩ := exists_nat_ge ((S₁ + 1) / τ.im); let F := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let d : ℤ → ℂ → ℂ := fun j z ↦
    1 - cexp (2 * π * Complex.I * z) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))
  have hd_ev : ∀ᶠ z in 𝓝 z₀, ∀ j ∈ F, ‖d j z₀‖ / 2 ≤ ‖d j z‖ := by
    rw [Finset.eventually_all]; intro j _
    exact ((by dsimp only [d]; fun_prop : Continuous (d j)).norm.continuousAt.eventually
      (isOpen_Ioi.mem_nhds (half_lt_self
        (norm_pos_iff.mpr (one_sub_exp_add_int_mul_ne_zero hz₀ j))))).mono fun _ h ↦ h.le
  obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp (hd_ev.and (Metric.ball_mem_nhds z₀ one_pos))
  let c := min (1 / 2) (F.inf' ⟨0, by simp [F]⟩ fun j ↦ ‖d j z₀‖ / 2)
  have hc_pos : 0 < c := lt_min (by positivity) ((Finset.lt_inf'_iff _).mpr fun j _ ↦
    half_pos (norm_pos_iff.mpr (one_sub_exp_add_int_mul_ne_zero hz₀ j)))
  have hden_ge : ∀ z ∈ Metric.ball z₀ δ, ∀ j : ℤ, c ≤ ‖d j z‖ := fun z hz j ↦ by
    have hzb := hδball hz
    by_cases hjF : j ∈ F
    · exact (min_le_right _ _).trans ((Finset.inf'_le _ hjF).trans (hzb.1 j hjF))
    · have hjN : (N : ℝ) ≤ |(j : ℝ)| := by
        simp only [F, Finset.mem_Icc, not_and, not_le] at hjF
        rcases lt_or_ge j (-(N : ℤ)) with hjlt | hjge
        · rw [abs_of_neg (by exact_mod_cast (by omega : j < 0))]
          exact (by exact_mod_cast Int.lt_neg_of_lt_neg hjlt : ((N : ℤ) : ℝ) < -((j : ℤ) : ℝ)).le
        · exact (by exact_mod_cast (hjF hjge).le : (N : ℝ) ≤ j).trans (le_abs_self _)
      exact (min_le_left _ _).trans
        (half_le_norm_one_sub_exp_of_ge (abs_im_le_add_one_of_mem_ball hzb.2) (hN.trans hjN))
  have htsum_diff : DifferentiableOn ℂ (fun z₁ ↦ ∑' j : ℤ, appellPhi1Term σ m s τ z₁ z₂ j)
      (Metric.ball z₀ δ) := Complex.differentiableOn_tsum_of_summable_norm (hu.mul_left c⁻¹)
    (fun j ↦ DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz' ↦
      norm_pos_iff.mp (lt_of_lt_of_le hc_pos (hden_ge z hz' j))) Metric.isOpen_ball fun j z hz ↦ by
      rw [appellPhi1Term, norm_div, div_eq_inv_mul]
      exact mul_le_mul (inv_anti₀ hc_pos (hden_ge z hz j))
        (hle z z₂ (abs_im_le_add_one_of_mem_ball (hδball hz).2) le_rfl j)
        (norm_nonneg _) (inv_nonneg.mpr hc_pos.le)
  exact ((htsum_diff.differentiableAt (Metric.ball_mem_nhds z₀ hδpos)).const_mul
    _).differentiableWithinAt

/-- Entire holomorphy of `z₁ ↦ appellPhi2 σ m s τ z₁ z₂ t` on $\mathbb{C}$ for $m > 0$. -/
theorem differentiable_appellPhi2 (σ : ℂ) {m : ℝ} (hm : 0 < m) (s : ℝ) (τ : ℍ) (z₂ t : ℂ) :
    Differentiable ℂ (fun z₁ ↦ appellPhi2 σ m s τ z₁ z₂ t) := by
  intro z₀; set S₁ := |z₀.im| + 1; set S₂ := |z₂.im|
  obtain ⟨u, hu, hle⟩ := exists_summable_bound_appellPhi1_numer σ hm s τ S₂ S₁
  let d : ℤ → ℂ := fun j ↦
    1 - cexp (-2 * π * Complex.I * z₂) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))
  let w : ℤ → ℝ := fun j ↦ if d j = 0 then 0 else ‖d j‖⁻¹
  have hu_nn : ∀ j : ℤ, 0 ≤ u j := fun j ↦
    (norm_nonneg _).trans (hle (-z₂) (-z₀) (by simp [S₂]) (by simp [S₁]) j)
  have hw_summ : Summable fun j ↦ w j * u j := by
    obtain ⟨N, hN⟩ := exists_nat_ge ((S₂ + 1) / τ.im)
    refine (hu.mul_left 2).of_norm_bounded_eventually ((eventually_cofinite_nat_le_abs N).mono
      fun j hj ↦ ?_)
    have hden : 1 / 2 ≤ ‖d j‖ := by
      have h := half_le_norm_one_sub_exp_of_ge (τ := τ) (z₁ := -z₂) (S₁ := S₂)
        (by simp [S₂]) (hN.trans hj)
      rwa [show 2 * π * Complex.I * -z₂ = -2 * π * Complex.I * z₂ by ring] at h
    have hwj : w j ≤ 2 := by
      dsimp only [w]; split_ifs
      · norm_num
      · exact (inv_anti₀ (by positivity) hden).trans_eq (by norm_num)
    rw [Real.norm_of_nonneg (mul_nonneg (by dsimp only [w]; split_ifs <;> positivity) (hu_nn j))]
    exact mul_le_mul_of_nonneg_right hwj (hu_nn j)
  have htsum_diff : DifferentiableOn ℂ (fun z₁ ↦ ∑' j : ℤ, appellPhi2Term σ m s τ z₁ z₂ j)
      (Metric.ball z₀ 1) := Complex.differentiableOn_tsum_of_summable_norm hw_summ
    (fun j ↦ (by dsimp only [appellPhi2Term]; fun_prop :
      Differentiable ℂ (fun z₁ ↦ appellPhi2Term σ m s τ z₁ z₂ j)).differentiableOn)
    Metric.isOpen_ball fun j z hz ↦ by
      rw [appellPhi2_term_eq_appellPhi1_term]; dsimp only [appellPhi1Term]
      rw [show 2 * π * Complex.I * (-z₂) = -2 * π * Complex.I * z₂ by ring, norm_div]
      change ‖_‖ / ‖d j‖ ≤ w j * u j; by_cases hd0 : d j = 0
      · simp only [hd0, norm_zero, div_zero, w, ↓reduceIte, zero_mul, le_refl]
      · simp only [w, hd0, ↓reduceIte, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hle (-z₂) (-z) (by simp [S₂])
          (by rw [Complex.neg_im, abs_neg]; exact abs_im_le_add_one_of_mem_ball hz) j)
          (inv_nonneg.mpr (norm_nonneg _))
  exact (htsum_diff.differentiableAt (Metric.ball_mem_nhds z₀ one_pos)).const_mul _

/-- Holomorphy of `z₁ ↦ appellPhi σ m s τ z₁ z₂ t` away from $\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem differentiableOn_appellPhi (σ : ℂ) {m : ℝ} (hm : 0 < m) (s : ℝ) (τ : ℍ) (z₂ t : ℂ) :
    DifferentiableOn ℂ (fun z₁ ↦ appellPhi σ m s τ z₁ z₂ t) (τ.periodPair.lattice : Set ℂ)ᶜ :=
  (differentiableOn_appellPhi1 σ hm s τ z₂ t).sub
    (differentiable_appellPhi2 σ hm s τ z₂ t).differentiableOn

/-- Holomorphy of `z₁ ↦ appellPhiStar σ m s τ z₁ z₂ t` away from $\mathbb{Z}\tau + \mathbb{Z}$. -/
theorem differentiableOn_appellPhiStar (σ : ℂ) {m : ℝ} (hm : 0 < m) (s : ℝ) (τ : ℍ) (z₂ t : ℂ) :
    DifferentiableOn ℂ (fun z₁ ↦ appellPhiStar σ m s τ z₁ z₂ t) (τ.periodPair.lattice : Set ℂ)ᶜ :=
  (differentiableOn_appellPhi1 σ hm s τ z₂ t).add
    (differentiable_appellPhi2 σ hm s τ z₂ t).differentiableOn

private lemma appellPhi1_one_zero_eq_tsum (τ : ℍ) (z₁ z₂ : ℂ) :
    appellPhi1 1 1 0 τ z₁ z₂ 0 = ∑' j : ℤ, appellPhi1Term 1 1 0 τ z₁ z₂ j := by
  simp [appellPhi1_def, appellPhi1Term]

private lemma summable_appellPhi1_one_zero (τ : ℍ) (z₁ z₂ : ℂ) :
    Summable (appellPhi1Term 1 1 0 τ z₁ z₂) := summable_appellPhi1_term 1 one_pos 0 τ z₁ z₂

/-- Subtracting $(1 - e^{2\pi i z_1})^{-1}$ from `appellPhi1 1 1 0 τ z₁ z₂ 0` removes the pole
at $z_1 = 0$. -/
theorem appellPhi1_sub_pole_differentiableAt_zero (τ : ℍ) (z₂ : ℂ) :
    DifferentiableAt ℂ
      (fun z₁ ↦ appellPhi1 1 1 0 τ z₁ z₂ 0 - (1 - cexp (2 * π * Complex.I * z₁))⁻¹) 0 := by
  let f : ℤ → ℂ → ℂ := fun j z₁ ↦ if j = 0 then 0 else appellPhi1Term 1 1 0 τ z₁ z₂ j
  rw [show (fun z₁ ↦ appellPhi1 1 1 0 τ z₁ z₂ 0 - (1 - cexp (2 * π * Complex.I * z₁))⁻¹) =
      fun z₁ ↦ ∑' j : ℤ, f j z₁ from funext fun z₁ ↦ by
    have hj0 : appellPhi1Term 1 1 0 τ z₁ z₂ 0 = (1 - cexp (2 * π * Complex.I * z₁))⁻¹ := by
      simp [appellPhi1Term, one_div]
    rw [appellPhi1_one_zero_eq_tsum, ← ((summable_appellPhi1_one_zero τ z₁ z₂).hasSum.sub
      (hasSum_ite_eq (0 : ℤ) (1 - cexp (2 * π * Complex.I * z₁))⁻¹)).tsum_eq]
    exact tsum_congr fun j ↦ by by_cases hj : j = 0 <;> simp [f, hj, hj0]]
  set r := τ.im / 4; have hr : 0 < r := by positivity [τ.im_pos]
  obtain ⟨u, hu, hle⟩ := exists_summable_bound_appellPhi1_numer 1 one_pos 0 τ r |z₂.im|
  set ε := 3 / 2 * π * τ.im; set c := min (1 - Real.exp (-ε)) (Real.exp ε - 1)
  have hε : 0 < ε := by positivity [Real.pi_pos, τ.im_pos]
  have hc_pos : 0 < c := lt_min (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr hε))
  have hden_ge : ∀ z₁ ∈ Metric.ball (0 : ℂ) r, ∀ {j : ℤ}, j ≠ 0 →
      c ≤ ‖1 - cexp (2 * π * Complex.I * z₁) *
        cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))‖ := fun z₁ hz₁ j hj ↦
    sub_le_norm_one_sub_exp_of_abs_le ((Complex.abs_im_le_norm z₁).trans
      (by simpa [Metric.mem_ball, dist_eq_norm] using hz₁ : ‖z₁‖ < r).le)
      (by have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
          rwa [show (r + ε / (2 * π)) / τ.im = 1 by
            dsimp only [r, ε]; field_simp [Real.pi_ne_zero, τ.im_ne_zero]; ring])
  have hdiff_ball : DifferentiableOn ℂ (fun z₁ ↦ ∑' j : ℤ, f j z₁) (Metric.ball (0 : ℂ) r) :=
    Complex.differentiableOn_tsum_of_summable_norm (hu.mul_left c⁻¹)
      (fun j ↦ by by_cases hj : j = 0 <;> simp only [f, hj, ↓reduceIte]
                  · exact differentiableOn_const _
                  · exact DifferentiableOn.div (by fun_prop) (by fun_prop)
                      fun z₁ hz₁' ↦ norm_pos_iff.mp (lt_of_lt_of_le hc_pos (hden_ge z₁ hz₁' hj)))
      Metric.isOpen_ball fun j z₁ hz₁ ↦ by
        by_cases hj : j = 0 <;> simp only [f, hj, ↓reduceIte]
        · rw [norm_zero]; exact mul_nonneg (inv_nonneg.mpr hc_pos.le)
            ((norm_nonneg _).trans (hle 0 z₂ (by simp [hr.le]) le_rfl 0))
        · rw [appellPhi1Term, norm_div, div_eq_inv_mul]
          exact mul_le_mul (inv_anti₀ hc_pos (hden_ge z₁ hz₁ hj)) (hle z₁ z₂
            ((Complex.abs_im_le_norm z₁).trans
              (by simpa [Metric.mem_ball, dist_eq_norm] using hz₁ : ‖z₁‖ < r).le) le_rfl j)
            (norm_nonneg _) (inv_nonneg.mpr hc_pos.le)
  exact hdiff_ball.differentiableAt (Metric.ball_mem_nhds 0 hr)

/-- Simple-pole residue limit $\lim_{z_1 \to 0} z_1 \Phi_1^{[1,0]}(\tau, z_1, z_2, 0) =
-(2\pi i)^{-1}$. -/
theorem tendsto_mul_appellPhi1_one_zero_nhdsNE_zero (τ : ℍ) (z₂ : ℂ) :
    Tendsto (fun z₁ ↦ z₁ * appellPhi1 1 1 0 τ z₁ z₂ 0) (𝓝[≠] 0) (𝓝 (-(2 * π * Complex.I)⁻¹)) := by
  let g : ℂ → ℂ := fun z₁ ↦ 1 - cexp (2 * π * Complex.I * z₁)
  have hg : HasDerivAt g (-2 * π * Complex.I) 0 := by
    simpa [g] using ((hasDerivAt_id (0 : ℂ)).const_mul (2 * π * Complex.I)).cexp.const_sub 1
  have hslope : Tendsto (fun z₁ ↦ z₁ * (g z₁)⁻¹) (𝓝[≠] 0) (𝓝 (-(2 * π * Complex.I)⁻¹)) := by
    have hinv := (hg.tendsto_slope).inv₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
    rw [show (-2 * π * Complex.I)⁻¹ = -(2 * π * Complex.I)⁻¹ by
      rw [show -2 * π * Complex.I = -(2 * π * Complex.I) by ring, inv_neg]] at hinv
    refine hinv.congr fun z₁ ↦ ?_
    simp only [slope, g, sub_zero, vsub_eq_sub, smul_eq_mul, mul_zero, Complex.exp_zero, sub_self,
      inv_mul_eq_div]; rw [div_eq_mul_inv, mul_inv, inv_inv, mul_comm]
  let R : ℂ → ℂ := fun z₁ ↦ appellPhi1 1 1 0 τ z₁ z₂ 0 - (g z₁)⁻¹
  have hR_lim : Tendsto (fun z₁ ↦ z₁ * R z₁) (𝓝[≠] 0) (𝓝 0) := by
    have ht : ContinuousAt (fun z₁ ↦ z₁ * R z₁) 0 :=
      continuousAt_id.mul (appellPhi1_sub_pole_differentiableAt_zero τ z₂).continuousAt
    simpa using ht.tendsto.mono_left nhdsWithin_le_nhds
  simpa [R, mul_sub] using hslope.add hR_lim

private lemma tendsto_jacobiOddTheta_mul_of_tendsto_mul {τ : ℍ} {f : ℂ → ℂ} {L : ℂ}
    (hf : Tendsto (fun z₁ ↦ z₁ * f z₁) (𝓝[≠] 0) (𝓝 L)) :
    Tendsto (fun z₁ ↦ τ.jacobiOddTheta z₁ * f z₁) (𝓝[≠] 0)
      (𝓝 (L * deriv (τ.jacobiOddTheta) 0)) := by
  refine (hf.mul (differentiable_jacobiOddTheta τ 0).hasDerivAt.tendsto_slope).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z₁ hz₁
  have hz₁' : z₁ ≠ 0 := hz₁
  simp only [slope, vsub_eq_sub, sub_zero, jacobiOddTheta_zero, smul_eq_mul]; field_simp [hz₁']

/-- Removable-singularity limit $\lim_{z_1 \to 0} \vartheta(\tau, z_1)
\Phi_1^{[1,0]}(\tau, z_1, z_2, 0) = -(2\pi i)^{-1} \vartheta'(\tau, 0)$. -/
theorem tendsto_jacobiOddTheta_mul_appellPhi1_one_zero_nhdsNE_zero (τ : ℍ) (z₂ : ℂ) :
    Tendsto (fun z₁ ↦ τ.jacobiOddTheta z₁ * appellPhi1 1 1 0 τ z₁ z₂ 0) (𝓝[≠] 0)
      (𝓝 (-(2 * π * Complex.I)⁻¹ * deriv (τ.jacobiOddTheta) 0)) :=
  tendsto_jacobiOddTheta_mul_of_tendsto_mul (tendsto_mul_appellPhi1_one_zero_nhdsNE_zero τ z₂)

/-- Simple-pole residue limit $\lim_{z_1 \to 0} z_1 \Phi^{[1,0]}(\tau, z_1, z_2, 0) =
-(2\pi i)^{-1}$. -/
theorem tendsto_mul_appellPhi_one_zero_nhdsNE_zero (τ : ℍ) (z₂ : ℂ) :
    Tendsto (fun z₁ ↦ z₁ * appellPhi 1 1 0 τ z₁ z₂ 0) (𝓝[≠] 0) (𝓝 (-(2 * π * Complex.I)⁻¹)) := by
  have h2 : Tendsto (fun z₁ ↦ z₁ * appellPhi2 1 1 0 τ z₁ z₂ 0) (𝓝[≠] 0) (𝓝 0) := by
    have ht : ContinuousAt (fun z₁ ↦ z₁ * appellPhi2 1 1 0 τ z₁ z₂ 0) 0 :=
      continuousAt_id.mul (differentiable_appellPhi2 1 one_pos 0 τ z₂ 0 0).continuousAt
    simpa using ht.tendsto.mono_left nhdsWithin_le_nhds
  simpa [appellPhi_def, mul_sub] using (tendsto_mul_appellPhi1_one_zero_nhdsNE_zero τ z₂).sub h2

/-- Removable-singularity limit $\lim_{z_1 \to 0} \vartheta(\tau, z_1)
\Phi^{[1,0]}(\tau, z_1, z_2, 0) = -(2\pi i)^{-1} \vartheta'(\tau, 0)$. -/
theorem tendsto_jacobiOddTheta_mul_appellPhi_one_zero_nhdsNE_zero (τ : ℍ) (z₂ : ℂ) :
    Tendsto (fun z₁ ↦ τ.jacobiOddTheta z₁ * appellPhi 1 1 0 τ z₁ z₂ 0) (𝓝[≠] 0)
      (𝓝 (-(2 * π * Complex.I)⁻¹ * deriv (τ.jacobiOddTheta) 0)) :=
  tendsto_jacobiOddTheta_mul_of_tendsto_mul (tendsto_mul_appellPhi_one_zero_nhdsNE_zero τ z₂)

/-! ### 5. Periodicity and Quasi-Periodicity in $z_1$ -/

private lemma appellPhi1_one_zero_add_one_snd (σ : ℂ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhi1 σ 1 0 τ z₁ (z₂ + 1) t = appellPhi1 σ 1 0 τ z₁ z₂ t := by
  rw [appellPhi1_def, appellPhi1_def]; congr 1; refine tsum_congr fun j ↦ ?_
  rw [show 2 * π * Complex.I * (1 : ℝ) * (j : ℂ) * (z₁ + (z₂ + 1)) +
        2 * π * Complex.I * (0 : ℝ) * z₁ = (j : ℂ) * (2 * π * Complex.I) +
        (2 * π * Complex.I * (1 : ℝ) * (j : ℂ) * (z₁ + z₂) + 2 * π * Complex.I * (0 : ℝ) * z₁)
      by simp only [Complex.ofReal_one, Complex.ofReal_zero]; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- Periodicity of `appellPhi1` under $z_1 \mapsto z_1 + 1$ at $(m, s) = (1, 0)$. -/
@[simp, grind =]
theorem appellPhi1_one_zero_add_one (σ : ℂ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhi1 σ 1 0 τ (z₁ + 1) z₂ t = appellPhi1 σ 1 0 τ z₁ z₂ t := by
  rw [appellPhi1_def, appellPhi1_def]; congr 1; refine tsum_congr fun j ↦ ?_
  rw [show 2 * π * Complex.I * (1 : ℝ) * (j : ℂ) * (z₁ + 1 + z₂) +
        2 * π * Complex.I * (0 : ℝ) * (z₁ + 1) = (j : ℂ) * (2 * π * Complex.I) +
        (2 * π * Complex.I * (1 : ℝ) * (j : ℂ) * (z₁ + z₂) + 2 * π * Complex.I * (0 : ℝ) * z₁)
      by simp only [Complex.ofReal_one, Complex.ofReal_zero]; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
    show cexp (2 * π * Complex.I * (z₁ + 1)) = cexp (2 * π * Complex.I * z₁) by
      rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]]

/-- Periodicity of `appellPhi2` under $z_1 \mapsto z_1 + 1$ at $(m, s) = (1, 0)$. -/
@[simp, grind =]
theorem appellPhi2_one_zero_add_one (σ : ℂ) (τ : ℍ) (z₁ z₂ t : ℂ) :
    appellPhi2 σ 1 0 τ (z₁ + 1) z₂ t = appellPhi2 σ 1 0 τ z₁ z₂ t := by
  rw [appellPhi2_eq_appellPhi1_neg_swap, appellPhi2_eq_appellPhi1_neg_swap,
    show -(z₁ + 1) = (-z₁ - 1 : ℂ) by ring]
  simpa only [sub_add_cancel] using (appellPhi1_one_zero_add_one_snd σ τ (-z₂) (-z₁ - 1) t).symm

/-- Periodicity of $\Phi^{[1,0]}(\tau, z_1, z_2, 0)$ under $z_1 \mapsto z_1 + 1$. -/
@[simp, grind =]
theorem appellPhi_one_zero_add_one (τ : ℍ) (z₁ z₂ : ℂ) :
    appellPhi 1 1 0 τ (z₁ + 1) z₂ 0 = appellPhi 1 1 0 τ z₁ z₂ 0 := by
  rw [appellPhi_def, appellPhi_def, appellPhi1_one_zero_add_one, appellPhi2_one_zero_add_one]

private lemma cexp_mul_inv (a b : ℂ) : (cexp a * cexp b)⁻¹ = cexp (-a - b) := by
  rw [mul_inv, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add, sub_eq_add_neg]

private lemma sub_mul_inv_div_one_sub {A w rhs : ℂ} (hw : w ≠ 0) (h1w : 1 - w ≠ 0)
    (hr : A * w⁻¹ = rhs) : A / (1 - w) - A * w⁻¹ / (1 - w) = -rhs := by
  rw [← hr]; field_simp [hw, h1w]; ring

private lemma appellPhi1Term_one_zero (τ : ℍ) (z₁ z₂ : ℂ) (j : ℤ) :
    appellPhi1Term 1 1 0 τ z₁ z₂ j =
      cexp (2 * π * Complex.I * (j : ℂ) * (z₁ + z₂) + 2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
        (1 - cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) := by
  simp [appellPhi1Term, ← Complex.exp_add]

private lemma appellPhi2Term_one_zero (τ : ℍ) (z₁ z₂ : ℂ) (j : ℤ) :
    appellPhi2Term 1 1 0 τ z₁ z₂ j =
      cexp (-2 * π * Complex.I * (j : ℂ) * (z₁ + z₂) + 2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) /
        (1 - cexp (-2 * π * Complex.I * z₂) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))) := by
  simp [appellPhi2Term, ← Complex.exp_add]

private lemma appellPhi2_one_zero_eq_tsum (τ : ℍ) (z₁ z₂ : ℂ) :
    appellPhi2 1 1 0 τ z₁ z₂ 0 = ∑' j : ℤ, appellPhi2Term 1 1 0 τ z₁ z₂ j := by
  simp [appellPhi2_def, appellPhi2Term]

private lemma summable_appellPhi2_one_zero (τ : ℍ) (z₁ z₂ : ℂ) :
    Summable (appellPhi2Term 1 1 0 τ z₁ z₂) := summable_appellPhi2_term 1 one_pos 0 τ z₁ z₂

/-- Quasi-periodicity $e^{2\pi i z_2} \Phi^{[1,0]}(\tau, z_1 + \tau, z_2, 0) =
\Phi^{[1,0]}(\tau, z_1, z_2, 0)$ for $z_1, z_2 \notin \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem appellPhi_one_zero_add_tau (τ : ℍ) {z₁ z₂ : ℂ} (hz₁ : z₁ ∉ τ.periodPair.lattice)
    (hz₂ : z₂ ∉ τ.periodPair.lattice) :
    cexp (2 * π * Complex.I * z₂) * appellPhi 1 1 0 τ (z₁ + (τ : ℂ)) z₂ 0 =
      appellPhi 1 1 0 τ z₁ z₂ 0 := by
  have hphi1 : appellPhi1 1 1 0 τ z₁ z₂ 0 -
        cexp (2 * π * Complex.I * z₂) * appellPhi1 1 1 0 τ (z₁ + (τ : ℂ)) z₂ 0 =
      ∑' k : ℤ, -cexp (2 * π * Complex.I * (((k : ℂ) - 1) * z₁ + (k : ℂ) * z₂ +
        ((k : ℂ) ^ 2 - (k : ℂ)) * (τ : ℂ))) := by
    have hs2 : Summable fun k : ℤ ↦ cexp (2 * π * Complex.I * z₂) *
        appellPhi1Term 1 1 0 τ (z₁ + (τ : ℂ)) z₂ (k - 1) :=
      ((Equiv.subRight (1 : ℤ)).summable_iff.mpr
        (summable_appellPhi1_one_zero τ (z₁ + (τ : ℂ)) z₂)).mul_left _
    rw [appellPhi1_one_zero_eq_tsum,
      show cexp (2 * π * Complex.I * z₂) * appellPhi1 1 1 0 τ (z₁ + (τ : ℂ)) z₂ 0 =
        ∑' k : ℤ, cexp (2 * π * Complex.I * z₂) *
          appellPhi1Term 1 1 0 τ (z₁ + (τ : ℂ)) z₂ (k - 1) by
        rw [appellPhi1_one_zero_eq_tsum, ← (Equiv.subRight (1 : ℤ)).tsum_eq, ← tsum_mul_left]; rfl,
      ← (summable_appellPhi1_one_zero τ z₁ z₂).tsum_sub hs2]
    refine tsum_congr fun k ↦ ?_
    set w := cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (k : ℂ) * (τ : ℂ))
    set A := cexp (2 * π * Complex.I * (k : ℂ) * (z₁ + z₂) +
      2 * π * Complex.I * (k : ℂ) ^ 2 * (τ : ℂ))
    simp only [appellPhi1Term_one_zero, ← mul_div_assoc]
    rw [show 1 - cexp (2 * π * Complex.I * (z₁ + (τ : ℂ))) *
        cexp (2 * π * Complex.I * ((k - 1 : ℤ) : ℂ) * (τ : ℂ)) = 1 - w by
        dsimp only [w]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring,
      show cexp (2 * π * Complex.I * z₂) * cexp (2 * π * Complex.I * ((k - 1 : ℤ) : ℂ) *
        (z₁ + (τ : ℂ) + z₂) + 2 * π * Complex.I * ((k - 1 : ℤ) : ℂ) ^ 2 * (τ : ℂ)) = A * w⁻¹ by
        dsimp only [A, w]; rw [cexp_mul_inv, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring]
    change A / (1 - w) - A * w⁻¹ / (1 - w) = _
    refine sub_mul_inv_div_one_sub (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
      (one_sub_exp_add_int_mul_ne_zero hz₁ k) ?_
    dsimp only [A, w]; rw [cexp_mul_inv, ← Complex.exp_add]; congr 1; ring
  have hphi2 : appellPhi2 1 1 0 τ z₁ z₂ 0 -
        cexp (2 * π * Complex.I * z₂) * appellPhi2 1 1 0 τ (z₁ + (τ : ℂ)) z₂ 0 =
      ∑' k : ℤ, -cexp (2 * π * Complex.I * (((k : ℂ) - 1) * z₁ + (k : ℂ) * z₂ +
        ((k : ℂ) ^ 2 - (k : ℂ)) * (τ : ℂ))) := by
    have hs2 := (summable_appellPhi2_one_zero τ (z₁ + (τ : ℂ)) z₂).mul_left
      (cexp (2 * π * Complex.I * z₂))
    rw [appellPhi2_one_zero_eq_tsum,
      show cexp (2 * π * Complex.I * z₂) * appellPhi2 1 1 0 τ (z₁ + (τ : ℂ)) z₂ 0 =
        ∑' j : ℤ, cexp (2 * π * Complex.I * z₂) * appellPhi2Term 1 1 0 τ (z₁ + (τ : ℂ)) z₂ j by
        rw [appellPhi2_one_zero_eq_tsum, tsum_mul_left],
      ← (summable_appellPhi2_one_zero τ z₁ z₂).tsum_sub hs2]
    let e : ℤ ≃ ℤ :=
      ⟨fun k ↦ 1 - k, fun j ↦ 1 - j, fun k ↦ by dsimp only; omega, fun j ↦ by dsimp only; omega⟩
    rw [← e.tsum_eq]; refine tsum_congr fun k ↦ ?_; set j : ℤ := e k
    set u := cexp (-2 * π * Complex.I * z₂) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))
    set B := cexp (-2 * π * Complex.I * (j : ℂ) * (z₁ + z₂) +
      2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ))
    simp only [appellPhi2Term_one_zero, ← mul_div_assoc]
    rw [show cexp (2 * π * Complex.I * z₂) * cexp (-2 * π * Complex.I * (j : ℂ) *
        (z₁ + (τ : ℂ) + z₂) + 2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) = B * u⁻¹ by
        dsimp only [B, u]; rw [cexp_mul_inv, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring]
    change B / (1 - u) - B * u⁻¹ / (1 - u) = _
    refine sub_mul_inv_div_one_sub (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
      (one_sub_exp_neg_add_int_mul_ne_zero hz₂ j) ?_
    dsimp only [B, u]; rw [cexp_mul_inv, ← Complex.exp_add]; congr 1
    rw [show (j : ℂ) = 1 - (k : ℂ) by change ((1 - k : ℤ) : ℂ) = 1 - (k : ℂ); push_cast; ring]; ring
  rw [appellPhi_def, appellPhi_def]; linear_combination hphi2 - hphi1

/-! ### 6. Half-Period Doubling and $\tau / 2$ Reduction Identities -/

private lemma appellPhi1_one_zero_half_pair (τ : ℍ) {z₁ : ℂ} (hz₁ : z₁ ∉ τ.periodPair.lattice)
    (hz₁' : z₁ + 1 / 2 ∉ τ.periodPair.lattice) (z₂ : ℂ) :
    (appellPhi1 1 1 0 τ z₁ z₂ 0 + appellPhi1 1 1 0 τ (z₁ + 1 / 2) (z₂ - 1 / 2) 0 =
      2 * appellPhi1 1 (1 / 2) 0 (⟨2 * (τ : ℂ), by simpa using mul_pos two_pos τ.im_pos⟩ : ℍ)
        (2 * z₁) (2 * z₂) 0) ∧
    (appellPhi1 1 1 0 τ z₁ z₂ 0 - appellPhi1 1 1 0 τ (z₁ + 1 / 2) (z₂ - 1 / 2) 0 =
      2 * appellPhi1 1 (1 / 2) (1 / 2)
        (⟨2 * (τ : ℂ), by simpa using mul_pos two_pos τ.im_pos⟩ : ℍ) (2 * z₁) (2 * z₂) 0) := by
  let τ₂ : ℍ := ⟨2 * (τ : ℂ), by simpa using mul_pos two_pos τ.im_pos⟩
  have hτ₂ : (τ₂ : ℂ) = 2 * (τ : ℂ) := rfl
  have hterm : ∀ j : ℤ,
      (appellPhi1Term 1 1 0 τ z₁ z₂ j + appellPhi1Term 1 1 0 τ (z₁ + 1 / 2) (z₂ - 1 / 2) j =
        2 * appellPhi1Term 1 (1 / 2) 0 τ₂ (2 * z₁) (2 * z₂) j) ∧
      (appellPhi1Term 1 1 0 τ z₁ z₂ j - appellPhi1Term 1 1 0 τ (z₁ + 1 / 2) (z₂ - 1 / 2) j =
        2 * appellPhi1Term 1 (1 / 2) (1 / 2) τ₂ (2 * z₁) (2 * z₂) j) := fun j ↦ by
    set x := cexp (2 * π * Complex.I * z₁) * cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ))
    have hx_sub : 1 - x ≠ 0 := one_sub_exp_add_int_mul_ne_zero hz₁ j
    have hx_add : 1 + x ≠ 0 := one_add_exp_add_int_mul_ne_zero hz₁' j
    have hx_sq : 1 - x ^ 2 ≠ 0 := by
      rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]; exact mul_ne_zero hx_sub hx_add
    set E := cexp (2 * π * Complex.I * (j : ℂ) * (z₁ + z₂) +
      2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ))
    rw [appellPhi1Term_one_zero, appellPhi1Term_one_zero, appellPhi1Term, appellPhi1Term,
      one_zpow, one_mul,
      show 1 - cexp (2 * π * Complex.I * (z₁ + 1 / 2)) *
        cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)) = 1 + x by
        rw [exp_two_pi_I_add_half, neg_mul, sub_neg_eq_add],
      show 1 - cexp (2 * π * Complex.I * (2 * z₁)) *
        cexp (2 * π * Complex.I * (j : ℂ) * (τ₂ : ℂ)) = 1 - x ^ 2 by
        dsimp only [x]; rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, hτ₂]
        congr 2 <;> (congr 1; ring),
      show cexp (2 * π * Complex.I * (j : ℂ) * ((z₁ + 1 / 2) + (z₂ - 1 / 2)) +
        2 * π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ)) = E by dsimp only [E]; congr 2; ring,
      show cexp (2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) * (j : ℂ) * (2 * z₁ + 2 * z₂) +
          2 * π * Complex.I * (0 : ℝ) * (2 * z₁)) *
        cexp (2 * π * Complex.I * (((1 / 2 : ℝ) : ℂ) * (j : ℂ) ^ 2 + (0 : ℝ) * (j : ℂ)) *
          (τ₂ : ℂ)) = E by dsimp only [E]; rw [← Complex.exp_add]; congr 1; simp [hτ₂]; ring,
      show cexp (2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) * (j : ℂ) * (2 * z₁ + 2 * z₂) +
          2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) * (2 * z₁)) *
        cexp (2 * π * Complex.I * (((1 / 2 : ℝ) : ℂ) * (j : ℂ) ^ 2 +
          ((1 / 2 : ℝ) : ℂ) * (j : ℂ)) * (τ₂ : ℂ)) = E * x by
        dsimp only [E, x]; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; rw [hτ₂]; push_cast; ring]
    change E / (1 - x) + E / (1 + x) = _ ∧ E / (1 - x) - E / (1 + x) = _
    constructor <;> (field_simp [hx_sub, hx_add, hx_sq]; ring)
  have hs1 := summable_appellPhi1_one_zero τ z₁ z₂
  have hs2 := summable_appellPhi1_one_zero τ (z₁ + 1 / 2) (z₂ - 1 / 2)
  refine ⟨?_, ?_⟩
  · rw [appellPhi1_one_zero_eq_tsum, appellPhi1_one_zero_eq_tsum, ← hs1.tsum_add hs2,
      show 2 * appellPhi1 1 (1 / 2) 0 τ₂ (2 * z₁) (2 * z₂) 0 =
        ∑' j : ℤ, 2 * appellPhi1Term 1 (1 / 2) 0 τ₂ (2 * z₁) (2 * z₂) j by
        simp [appellPhi1_def, appellPhi1Term, tsum_mul_left]]
    exact tsum_congr fun j ↦ (hterm j).1
  · rw [appellPhi1_one_zero_eq_tsum, appellPhi1_one_zero_eq_tsum, ← hs1.tsum_sub hs2,
      show 2 * appellPhi1 1 (1 / 2) (1 / 2) τ₂ (2 * z₁) (2 * z₂) 0 =
        ∑' j : ℤ, 2 * appellPhi1Term 1 (1 / 2) (1 / 2) τ₂ (2 * z₁) (2 * z₂) j by
        simp [appellPhi1_def, appellPhi1Term, tsum_mul_left]]
    exact tsum_congr fun j ↦ (hterm j).2

/-- Half-period sum doubling identity for $\Phi_1^{[1,0]}$. -/
theorem appellPhi1_one_zero_add_half (τ : ℍ) {z₁ : ℂ} (hz₁ : z₁ ∉ τ.periodPair.lattice)
    (hz₁' : z₁ + 1 / 2 ∉ τ.periodPair.lattice) (z₂ : ℂ) :
    appellPhi1 1 1 0 τ z₁ z₂ 0 + appellPhi1 1 1 0 τ (z₁ + 1 / 2) (z₂ - 1 / 2) 0 =
      2 * appellPhi1 1 (1 / 2) 0 (⟨2 * (τ : ℂ), by simpa using mul_pos two_pos τ.im_pos⟩ : ℍ)
        (2 * z₁) (2 * z₂) 0 := (appellPhi1_one_zero_half_pair τ hz₁ hz₁' z₂).1

/-- Half-period difference doubling identity for $\Phi_1^{[1,0]}$. -/
theorem appellPhi1_one_zero_sub_half (τ : ℍ) {z₁ : ℂ} (hz₁ : z₁ ∉ τ.periodPair.lattice)
    (hz₁' : z₁ + 1 / 2 ∉ τ.periodPair.lattice) (z₂ : ℂ) :
    appellPhi1 1 1 0 τ z₁ z₂ 0 - appellPhi1 1 1 0 τ (z₁ + 1 / 2) (z₂ - 1 / 2) 0 =
      2 * appellPhi1 1 (1 / 2) (1 / 2)
        (⟨2 * (τ : ℂ), by simpa using mul_pos two_pos τ.im_pos⟩ : ℍ) (2 * z₁) (2 * z₂) 0 :=
  (appellPhi1_one_zero_half_pair τ hz₁ hz₁' z₂).2

private lemma two_mul_appellPhi1_neg_half_half (τ : ℍ) {z₁ : ℂ}
    (hz₁ : z₁ ∉ τ.periodPair.lattice) (z₂ : ℂ) :
    2 * appellPhi1 (-1) (1 / 2) (1 / 2) τ z₁ z₂ 0 =
      appellPhi1 1 1 0 (⟨(τ : ℂ) / 2, by simpa using half_pos τ.im_pos⟩ : ℍ)
        (z₁ / 2) ((z₂ + 1) / 2) 0 -
      appellPhi1 1 1 0 (⟨(τ : ℂ) / 2, by simpa using half_pos τ.im_pos⟩ : ℍ)
        ((z₁ + 1) / 2) (z₂ / 2) 0 := by
  let τ' : ℍ := ⟨(τ : ℂ) / 2, by simpa using half_pos τ.im_pos⟩
  have hτ' : (τ' : ℂ) = (τ : ℂ) / 2 := rfl
  have hs1 := summable_appellPhi1_one_zero τ' (z₁ / 2) ((z₂ + 1) / 2)
  have hs2 := summable_appellPhi1_one_zero τ' ((z₁ + 1) / 2) (z₂ / 2)
  rw [show 2 * appellPhi1 (-1) (1 / 2) (1 / 2) τ z₁ z₂ 0 =
        ∑' j : ℤ, 2 * appellPhi1Term (-1) (1 / 2) (1 / 2) τ z₁ z₂ j by
        simp [appellPhi1_def, appellPhi1Term, tsum_mul_left],
    appellPhi1_one_zero_eq_tsum, appellPhi1_one_zero_eq_tsum, ← hs1.tsum_sub hs2]
  refine tsum_congr fun j ↦ ?_
  set y := cexp (π * Complex.I * z₁) * cexp (π * Complex.I * (j : ℂ) * (τ : ℂ))
  have hy2 : y ^ 2 = cexp (2 * π * Complex.I * z₁) *
      cexp (2 * π * Complex.I * (j : ℂ) * (τ : ℂ)) := by
    dsimp only [y]; rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1 <;> (congr 1; push_cast; ring)
  have hy_sub_add : (1 - y) * (1 + y) ≠ 0 := by
    rw [show (1 - y) * (1 + y) = 1 - y ^ 2 by ring, hy2]
    exact one_sub_exp_add_int_mul_ne_zero hz₁ j
  have hy_sub := (mul_ne_zero_iff.mp hy_sub_add).1; have hy_add := (mul_ne_zero_iff.mp hy_sub_add).2
  have hy_sq : 1 - y ^ 2 ≠ 0 := by rw [hy2]; exact one_sub_exp_add_int_mul_ne_zero hz₁ j
  have hsign : cexp (π * Complex.I * (j : ℂ)) = (-1 : ℂ) ^ j := by
    rw [mul_comm (π * Complex.I) (j : ℂ), Complex.exp_int_mul, Complex.exp_pi_mul_I]
  set E := cexp (π * Complex.I * (j : ℂ) * (z₁ + z₂) + π * Complex.I * (j : ℂ) ^ 2 * (τ : ℂ))
  rw [appellPhi1Term, appellPhi1Term_one_zero, appellPhi1Term_one_zero, ← hy2,
    show 1 - cexp (2 * π * Complex.I * (z₁ / 2)) *
      cexp (2 * π * Complex.I * (j : ℂ) * (τ' : ℂ)) = 1 - y by
      dsimp only [y]; rw [hτ']; congr 2 <;> (congr 1; ring),
    show 1 - cexp (2 * π * Complex.I * ((z₁ + 1) / 2)) *
      cexp (2 * π * Complex.I * (j : ℂ) * (τ' : ℂ)) = 1 + y by
      dsimp only [y]; rw [show (z₁ + 1) / 2 = z₁ / 2 + 1 / 2 by ring, exp_two_pi_I_add_half,
        show 2 * π * Complex.I * (z₁ / 2) = π * Complex.I * z₁ by ring,
        show 2 * π * Complex.I * (j : ℂ) * (τ' : ℂ) = π * Complex.I * (j : ℂ) * (τ : ℂ) by
          rw [hτ']; ring, neg_mul, sub_neg_eq_add],
    show cexp (2 * π * Complex.I * (j : ℂ) * (z₁ / 2 + (z₂ + 1) / 2) +
      2 * π * Complex.I * (j : ℂ) ^ 2 * (τ' : ℂ)) = (-1 : ℂ) ^ j * E by
      rw [← hsign, ← Complex.exp_add]; congr 1; rw [hτ']; ring,
    show cexp (2 * π * Complex.I * (j : ℂ) * ((z₁ + 1) / 2 + z₂ / 2) +
      2 * π * Complex.I * (j : ℂ) ^ 2 * (τ' : ℂ)) = (-1 : ℂ) ^ j * E by
      rw [← hsign, ← Complex.exp_add]; congr 1; rw [hτ']; ring,
    show cexp (2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) * (j : ℂ) * (z₁ + z₂) +
        2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) * z₁) *
      cexp (2 * π * Complex.I * (((1 / 2 : ℝ) : ℂ) * (j : ℂ) ^ 2 +
        ((1 / 2 : ℝ) : ℂ) * (j : ℂ)) * (τ : ℂ)) = E * y by
      dsimp only [E, y]; conv_lhs => rw [← Complex.exp_add]
      conv_rhs => rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring]
  field_simp [hy_sub, hy_add, hy_sq]; ring

/-- Reduction of $\Phi^{(-)[1/2,1/2]\ast}(\tau, z_1, z_2, 0)$ to $\Phi^{[1,0]}$ at $\tau / 2$
for $z_1, z_2 \notin \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem two_mul_appellPhiStar_neg_half_half (τ : ℍ) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∉ τ.periodPair.lattice) (hz₂ : z₂ ∉ τ.periodPair.lattice) :
    2 * appellPhiStar (-1) (1 / 2) (1 / 2) τ z₁ z₂ 0 =
      appellPhi 1 1 0 (⟨(τ : ℂ) / 2, by simpa using half_pos τ.im_pos⟩ : ℍ)
        (z₁ / 2) ((z₂ + 1) / 2) 0 -
      appellPhi 1 1 0 (⟨(τ : ℂ) / 2, by simpa using half_pos τ.im_pos⟩ : ℍ)
        ((z₁ + 1) / 2) (z₂ / 2) 0 := by
  let τ' : ℍ := ⟨(τ : ℂ) / 2, by simpa using half_pos τ.im_pos⟩
  have hneg : -z₂ ∉ τ.periodPair.lattice :=
    fun h ↦ hz₂ (by simpa using τ.periodPair.lattice.neg_mem h)
  rw [appellPhiStar_def, mul_add, two_mul_appellPhi1_neg_half_half τ hz₁ z₂,
    appellPhi2_eq_appellPhi1_neg_swap (-1) (1 / 2) (1 / 2) τ,
    two_mul_appellPhi1_neg_half_half τ hneg (-z₁),
    ← show appellPhi2 1 1 0 τ' ((z₁ + 1) / 2) (z₂ / 2) 0 =
      appellPhi1 1 1 0 τ' (-z₂ / 2) ((-z₁ + 1) / 2) 0 by
      rw [appellPhi2_eq_appellPhi1_neg_swap 1 1 0 τ', show -(z₂ / 2) = -z₂ / 2 by ring,
        show (-z₁ + 1) / 2 = -((z₁ + 1) / 2) + 1 by ring, appellPhi1_one_zero_add_one_snd],
    ← show appellPhi2 1 1 0 τ' (z₁ / 2) ((z₂ + 1) / 2) 0 =
      appellPhi1 1 1 0 τ' ((-z₂ + 1) / 2) (-z₁ / 2) 0 by
      rw [appellPhi2_eq_appellPhi1_neg_swap 1 1 0 τ',
        show (-z₂ + 1) / 2 = -((z₂ + 1) / 2) + 1 by ring,
        show -(z₁ / 2) = -z₁ / 2 by ring, appellPhi1_one_zero_add_one],
    appellPhi_def, appellPhi_def]; ring

/-! ### 7. Concrete Non-Vacuity Witness at $\tau = i$, $z_1 = 1/3$, $z_2 = 1/4$ -/

private lemma ofReal_notMem_I_lattice_of_lt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (x : ℂ) ∉ _root_.UpperHalfPlane.I.periodPair.lattice := by
  intro hmem; obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hmem
  simp only [periodPair_ω₁, periodPair_ω₂, coe_I, mul_one] at hmn
  have hm0 : m = 0 := by exact_mod_cast (by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hmn)
  have hre : (n : ℝ) = x := by have := congrArg Complex.re hmn; simpa [hm0] using this
  have hn0 : 0 < n := by exact_mod_cast (hre.symm ▸ hx0 : (0 : ℝ) < n)
  have hn1 : n < 1 := by exact_mod_cast (hre.symm ▸ hx1 : (n : ℝ) < 1)
  omega

private lemma kacWakimotoTheta_I_zero_ne_zero :
    kacWakimotoTheta 0 1 _root_.UpperHalfPlane.I 0 ≠ 0 := by
  have hterm : ∀ j : ℤ,
      (cexp (2 * π * Complex.I * (1 : ℝ) * ((j : ℂ) + (0 : ℝ) / (2 * (1 : ℝ))) * 0 +
        2 * π * Complex.I * (1 : ℝ) * ((j : ℂ) + (0 : ℝ) / (2 * (1 : ℝ))) ^ 2 *
          (_root_.UpperHalfPlane.I : ℂ))).re = Real.exp (-2 * π * (j : ℝ) ^ 2) := fun j ↦ by
    rw [show 2 * π * Complex.I * (1 : ℝ) * ((j : ℂ) + (0 : ℝ) / (2 * (1 : ℝ))) * 0 +
        2 * π * Complex.I * (1 : ℝ) * ((j : ℂ) + (0 : ℝ) / (2 * (1 : ℝ))) ^ 2 *
          (_root_.UpperHalfPlane.I : ℂ) = ((-2 * π * (j : ℝ) ^ 2 : ℝ) : ℂ) by
        simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_div, add_zero, mul_zero, coe_I]
        push_cast; rw [show 0 + 2 * ↑π * Complex.I * 1 * (j : ℂ) ^ 2 * Complex.I =
          2 * ↑π * (j : ℂ) ^ 2 * (Complex.I * Complex.I) by ring, Complex.I_mul_I]; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  have hre_sum : HasSum (fun j : ℤ ↦ Real.exp (-2 * π * (j : ℝ) ^ 2))
      (kacWakimotoTheta 0 1 _root_.UpperHalfPlane.I 0).re := by
    simpa only [Complex.reCLM_apply, hterm] using
      Complex.reCLM.hasSum (hasSum_kacWakimotoTheta 0 one_pos _root_.UpperHalfPlane.I 0)
  have hge : 1 ≤ (kacWakimotoTheta 0 1 _root_.UpperHalfPlane.I 0).re := by
    rw [← hre_sum.tsum_eq, show (1 : ℝ) = Real.exp (-2 * π * ((0 : ℤ) : ℝ) ^ 2) by simp]
    exact hre_sum.summable.le_tsum 0 fun j _ ↦ (Real.exp_pos _).le
  intro h0; rw [h0, Complex.zero_re] at hge; linarith

/-- Non-vacuity witness at $\tau = i$, $z_1 = 1 / 3$, $z_2 = 1 / 4$. -/
private theorem appellPhi_I_nonvacuity :
    (1 / 3 : ℂ) ∉ _root_.UpperHalfPlane.I.periodPair.lattice ∧
    (1 / 4 : ℂ) ∉ _root_.UpperHalfPlane.I.periodPair.lattice ∧
    DifferentiableAt ℂ (fun z ↦ appellPhi 1 1 0 _root_.UpperHalfPlane.I z (1 / 4) 0) (1 / 3) ∧
    cexp (π * Complex.I / 2) *
        appellPhi 1 1 0 _root_.UpperHalfPlane.I (1 / 3 + Complex.I) (1 / 4) 0 =
      appellPhi 1 1 0 _root_.UpperHalfPlane.I (1 / 3) (1 / 4) 0 ∧
    kacWakimotoTheta 0 1 _root_.UpperHalfPlane.I 0 ≠ 0 ∧
    appellPhi1 1 1 0 _root_.UpperHalfPlane.I (1 / 3) (1 / 4) 0 +
      appellPhi1 1 1 0 _root_.UpperHalfPlane.I (1 / 3 + 1 / 2) (1 / 4 - 1 / 2) 0 =
      2 * appellPhi1 1 (1 / 2) 0 (⟨2 * Complex.I, by simp⟩ : ℍ) (2 * (1 / 3)) (2 * (1 / 4)) 0 ∧
    2 * appellPhiStar (-1) (1 / 2) (1 / 2) _root_.UpperHalfPlane.I (1 / 3) (1 / 4) 0 =
      appellPhi 1 1 0 (⟨Complex.I / 2, by simp⟩ : ℍ) ((1 / 3) / 2) (((1 / 4) + 1) / 2) 0 -
      appellPhi 1 1 0 (⟨Complex.I / 2, by simp⟩ : ℍ) (((1 / 3) + 1) / 2) ((1 / 4) / 2) 0 := by
  have hz1 : (1 / 3 : ℂ) ∉ _root_.UpperHalfPlane.I.periodPair.lattice := by
    simpa using ofReal_notMem_I_lattice_of_lt (x := 1 / 3) (by norm_num) (by norm_num)
  have hz2 : (1 / 4 : ℂ) ∉ _root_.UpperHalfPlane.I.periodPair.lattice := by
    simpa using ofReal_notMem_I_lattice_of_lt (x := 1 / 4) (by norm_num) (by norm_num)
  have hz1' : (1 / 3 : ℂ) + 1 / 2 ∉ _root_.UpperHalfPlane.I.periodPair.lattice := by
    rw [← show ((5 / 6 : ℝ) : ℂ) = (1 / 3 : ℂ) + 1 / 2 by push_cast; ring]
    exact ofReal_notMem_I_lattice_of_lt (x := 5 / 6) (by norm_num) (by norm_num)
  refine ⟨hz1, hz2,
    (differentiableOn_appellPhi 1 one_pos 0 _root_.UpperHalfPlane.I (1 / 4) 0).differentiableAt
      (_root_.UpperHalfPlane.I.periodPair.isClosed_lattice.isOpen_compl.mem_nhds hz1),
    by simpa only [coe_I, show 2 * π * Complex.I * (1 / 4 : ℂ) = π * Complex.I / 2 by ring] using
      appellPhi_one_zero_add_tau _root_.UpperHalfPlane.I hz1 hz2,
    kacWakimotoTheta_I_zero_ne_zero,
    by simpa only [coe_I] using
      appellPhi1_one_zero_add_half _root_.UpperHalfPlane.I hz1 hz1' (1 / 4),
    by simpa only [coe_I] using two_mul_appellPhiStar_neg_half_half _root_.UpperHalfPlane.I hz1 hz2⟩

end PaperLib.UpperHalfPlane

end
