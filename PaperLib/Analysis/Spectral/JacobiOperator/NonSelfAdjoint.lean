module

public import PaperLib.Analysis.Spectral.JacobiOperator.Basic
public import PaperLib.Analysis.VonNeumannAlgebra.FactorType
public import PaperLib.Analysis.Spectral.EssentialMinimax.Basic
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import PaperLib.Analysis.Fredholm.AnalyticResolvent
import PaperLib.Analysis.Fredholm.EssentialSpectrum
import TauCeti.Analysis.Fredholm.Pow

/-!
# Non-Self-Adjoint Half-Line Jacobi Operators, Zhukovsky Map, and Discrete Spectrum

Bounded complex Jacobi operators on $\ell^2(\mathbb{N}; \mathbb{C})$, the Zhukovsky map,
compact-perturbation essential/discrete spectrum, diagonal similarity, and witnesses.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal InnerProductSpace lp

/-! ### Section 1: The Zhukovsky Spectral Map and Distance Distortion Bounds -/

namespace Complex

/-- The **Zhukovsky spectral map** $z \mapsto z + z^{-1}$ on $\mathbb{C}$ ($0 \mapsto 0$). -/
def zhukovsky (z : ℂ) : ℂ := z + z⁻¹

/-- Definitional equality for `Complex.zhukovsky`. -/
theorem zhukovsky_def : zhukovsky = fun z ↦ z + z⁻¹ := rfl

/-- Pointwise evaluation of `Complex.zhukovsky`. -/
lemma zhukovsky_apply (z : ℂ) : zhukovsky z = z + z⁻¹ := rfl

/-- Inversion invariance `zhukovsky z⁻¹ = zhukovsky z`. -/
@[simp] theorem zhukovsky_inv (z : ℂ) :
    zhukovsky z⁻¹ = zhukovsky z := by simp [zhukovsky, add_comm]

/-- Value of `Complex.zhukovsky` at `0`. -/
@[simp] theorem zhukovsky_zero : zhukovsky 0 = 0 := by simp [zhukovsky_apply]

/-- Value of `Complex.zhukovsky` at `1`. -/
@[simp] theorem zhukovsky_one : zhukovsky 1 = 2 := by simp [zhukovsky_apply]; norm_num

/-- Odd symmetry `zhukovsky (-z) = -zhukovsky z`. -/
@[simp] theorem zhukovsky_neg (z : ℂ) :
    zhukovsky (-z) = -zhukovsky z := by simp [zhukovsky_apply]; ring

/-- Discriminant factorization $J(z)^2 - 4 = ((1 - z^2)/z)^2$ for $z \ne 0$. -/
theorem zhukovsky_sq_sub_four {z : ℂ} (hz : z ≠ 0) :
    zhukovsky z ^ 2 - 4 = ((1 - z ^ 2) / z) ^ 2 := by rw [zhukovsky_apply]; field_simp; ring

/-- Norm identity $\|J(z)^2 - 4\| = (\|1 - z^2\| / \|z\|)^2$ for $z \ne 0$. -/
theorem norm_zhukovsky_sq_sub_four {z : ℂ} (hz : z ≠ 0) :
    ‖zhukovsky z ^ 2 - 4‖ = (‖1 - z ^ 2‖ / ‖z‖) ^ 2 := by
  rw [zhukovsky_sq_sub_four hz, norm_pow, norm_div]

/-- `Complex.zhukovsky` is complex-analytic on $\mathbb{C} \setminus \{0\}$. -/
theorem analyticOnNhd_zhukovsky : AnalyticOnNhd ℂ zhukovsky {0}ᶜ :=
  (differentiableOn_id.add differentiableOn_inv).analyticOnNhd isClosed_singleton.isOpen_compl

/-- Derivative $J'(z) = 1 - z^{-2}$ for $z \ne 0$. -/
theorem deriv_zhukovsky {z : ℂ} (hz : z ≠ 0) : deriv zhukovsky z = 1 - (z ^ 2)⁻¹ := by
  rw [zhukovsky_def, sub_eq_add_neg]; exact ((hasDerivAt_id z).add (hasDerivAt_inv hz)).deriv

/-- Every $z \in B(0, 1) \setminus \{0\}$ maps under `zhukovsky` outside $[-2, 2]$. -/
theorem zhukovsky_mem_compl_Icc_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0}) :
    zhukovsky z ∉ ((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) 2 := by
  have hnsq_lt : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z, show ‖z‖ < 1 by simpa using hz.1]
  rintro ⟨x, ⟨hlo, hhi⟩, hzx⟩; have him := congrArg Complex.im hzx
  rw [zhukovsky_apply, Complex.add_im, Complex.inv_im, Complex.ofReal_im, div_eq_mul_inv] at him
  have hzim : z.im = 0 := (mul_eq_zero.mp (by linarith)).resolve_right
    (sub_neg.mpr ((one_lt_inv₀ (Complex.normSq_pos.mpr hz.2)).mpr hnsq_lt)).ne
  have hzre : z.re ≠ 0 := fun h ↦ hz.2 (Complex.ext h hzim)
  have hnsq : Complex.normSq z = z.re * z.re := by simp [Complex.normSq_apply, hzim]
  have hre := congrArg Complex.re hzx.symm
  simp only [zhukovsky_apply, Complex.add_re, Complex.inv_re, Complex.ofReal_re, hnsq] at hre
  rw [div_mul_eq_div_div, div_self hzre, one_div] at hre
  have hzre_sq : z.re ^ 2 < 1 := by simpa [Complex.normSq_apply, hzim, sq] using hnsq_lt
  have hid : x ^ 2 - 4 = (z.re ^ 2 - 1) ^ 2 / z.re ^ 2 := by rw [← hre]; field_simp; ring
  nlinarith [div_pos (sq_pos_of_ne_zero (by linarith : z.re ^ 2 - 1 ≠ 0))
    (sq_pos_of_ne_zero hzre)]

/-- `Complex.zhukovsky` is injective on $B(0, 1) \setminus \{0\}$. -/
theorem zhukovsky_injOn_ball_sdiff_zero : Set.InjOn zhukovsky (Metric.ball (0 : ℂ) 1 \ {0}) := by
  intro z₁ hz₁ z₂ hz₂ hEq; by_contra hne; have hz₁0 : z₁ ≠ 0 := hz₁.2; have hz₂0 : z₂ ≠ 0 := hz₂.2
  have hfact : (z₁ - z₂) * (z₁ * z₂ - 1) = 0 := by
    rw [show (z₁ - z₂) * (z₁ * z₂ - 1) = (zhukovsky z₁ - zhukovsky z₂) * (z₁ * z₂) by
      rw [zhukovsky_apply, zhukovsky_apply]; field_simp; ring, sub_eq_zero.mpr hEq, zero_mul]
  have hprod : z₁ * z₂ = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_left (sub_ne_zero.mpr hne))
  nlinarith [norm_nonneg z₁, norm_nonneg z₂, show ‖z₁‖ * ‖z₂‖ = 1 by rw [← norm_mul, hprod,
    norm_one], show ‖z₁‖ < 1 by simpa using hz₁.1, show ‖z₂‖ < 1 by simpa using hz₂.1]

/-- Unique `zhukovsky` preimage in $B(0, 1) \setminus \{0\}$ of $\lambda \notin [-2, 2]$. -/
theorem existsUnique_mem_ball_zhukovsky_eq {lam : ℂ}
    (hlam : lam ∉ ((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) 2) :
    ∃! z ∈ Metric.ball (0 : ℂ) 1 \ {0}, zhukovsky z = lam := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (lam ^ 2 - 4) zero_lt_two
  let z₁ : ℂ := (lam + w) / 2; let z₂ : ℂ := (lam - w) / 2
  have hprod : z₁ * z₂ = 1 := by
    rw [show z₁ * z₂ = (lam ^ 2 - w ^ 2) / 4 by dsimp [z₁, z₂]; ring, hw]; ring
  have hzh₁ : zhukovsky z₁ = lam := by
    rw [zhukovsky_apply, ← eq_inv_of_mul_eq_one_right hprod]; dsimp [z₁, z₂]; ring
  have hzh₂ : zhukovsky z₂ = lam := by
    rw [zhukovsky_apply, ← eq_inv_of_mul_eq_one_left hprod]; dsimp [z₁, z₂]; ring
  have hnorm_mul : ‖z₁‖ * ‖z₂‖ = 1 := by rw [← norm_mul, hprod, norm_one]
  have hne_one : ‖z₁‖ ≠ 1 := fun h1 ↦ hlam ⟨2 * z₁.re, abs_le.mp <| by
      rw [abs_mul, abs_of_pos two_pos]; nlinarith [Complex.abs_re_le_norm z₁, h1], by
    rw [← hzh₁, zhukovsky_apply, ← eq_inv_of_mul_eq_one_right (by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; norm_num), Complex.add_conj]⟩
  obtain ⟨z, hz_mem, hz_eq⟩ : ∃ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, zhukovsky z = lam :=
    (lt_or_gt_of_ne hne_one).elim
      (fun h ↦ ⟨z₁, ⟨by simpa using h, left_ne_zero_of_mul_eq_one hprod⟩, hzh₁⟩)
      (fun _ ↦ ⟨z₂, ⟨by simpa using (by nlinarith [norm_nonneg z₁, norm_nonneg z₂] : ‖z₂‖ < 1),
        right_ne_zero_of_mul_eq_one hprod⟩, hzh₂⟩)
  exact ⟨z, ⟨hz_mem, hz_eq⟩, fun _ ⟨hy, hy_eq⟩ ↦
    zhukovsky_injOn_ball_sdiff_zero hy hz_mem (hy_eq.trans hz_eq.symm)⟩

/-- **Hansmann–Katriel**: two-sided bounds on $\mathrm{dist}(J(z), [-2, 2])$. -/
theorem zhukovsky_dist_Icc_bounds {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0}) :
    (1 / 2 : ℝ) * (‖1 - z ^ 2‖ * (1 - ‖z‖) / ‖z‖) ≤
        Metric.infDist (zhukovsky z) (((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) 2) ∧
      Metric.infDist (zhukovsky z) (((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) 2) ≤
        ((1 + Real.sqrt 2) / 2) * (‖1 - z ^ 2‖ * (1 - ‖z‖) / ‖z‖) := by
  set r : ℝ := ‖z‖; have hr0 : 0 < r := norm_pos_iff.mpr hz.2
  have hr1 : r < 1 := by simpa [r] using hz.1
  let u : ℂ := z / (r : ℂ); let c : ℝ := u.re; let s : ℝ := u.im; have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_self hr0.ne']
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq u; rw [Complex.normSq_apply, hu_norm] at h
    dsimp [c, s]; nlinarith only [h]
  have hzu : z = (r : ℂ) * u := by dsimp [u]; field_simp [hr0.ne']
  have hzinv : z⁻¹ = ((r⁻¹ : ℝ) : ℂ) * starRingEnd ℂ u := by
    have hconj : u * starRingEnd ℂ u = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; norm_num
    rw [hzu, mul_inv, ← eq_inv_of_mul_eq_one_right hconj, Complex.ofReal_inv]
  let a : ℝ := (r + r⁻¹) / 2; let b : ℝ := (r⁻¹ - r) / 2; let t : ℝ := |c|
  have ha_gt : 1 < a := by
    have : a - 1 = (1 - r) ^ 2 / (2 * r) := by dsimp [a]; field_simp [hr0.ne']; ring
    linarith [div_pos (sq_pos_of_pos (sub_pos.mpr hr1)) (mul_pos two_pos hr0)]
  have hb_pos : 0 < b := by dsimp [b]; linarith [(one_lt_inv₀ hr0).mpr hr1]
  have hab_sq : a ^ 2 - b ^ 2 = 1 := by dsimp [a, b]; field_simp [hr0.ne']; ring
  have hzh_re : (zhukovsky z).re = 2 * a * c := by
    rw [zhukovsky_apply, hzinv, hzu, Complex.add_re]; simp [a, c]; ring
  have hzh_im : (zhukovsky z).im = -2 * b * s := by
    rw [zhukovsky_apply, hzinv, hzu, Complex.add_im]; simp [b, s]; ring
  have ht0 : 0 ≤ t := abs_nonneg c; have ht_sq : t ^ 2 = c ^ 2 := sq_abs c
  have ht1 : t ≤ 1 := by nlinarith only [hcs, ht_sq, sq_nonneg s]
  have hst : 0 ≤ 1 - t ^ 2 := by nlinarith only [ht0, ht1]
  set Q : ℝ := ‖1 - z ^ 2‖ * (1 - r) / r; have hQ0 : 0 ≤ Q := by positivity
  have hQ_sq : Q ^ 2 = 4 * (1 - r) ^ 2 * (a ^ 2 - t ^ 2) := by
    have hre : (1 - z ^ 2).re = 1 - r ^ 2 * (c ^ 2 - s ^ 2) := by
      rw [hzu, ← Complex.re_add_im u]; simp [sq, c, s]; ring
    have him : (1 - z ^ 2).im = -(2 * r ^ 2 * c * s) := by
      rw [hzu, ← Complex.re_add_im u]; simp [sq, c, s]; ring
    have hnsq : ‖1 - z ^ 2‖ ^ 2 = 4 * r ^ 2 * (a ^ 2 - t ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, ht_sq,
        show (1 - r ^ 2 * (c ^ 2 - s ^ 2)) * (1 - r ^ 2 * (c ^ 2 - s ^ 2)) +
          -(2 * r ^ 2 * c * s) * -(2 * r ^ 2 * c * s) = (1 - r ^ 2 * (c ^ 2 - s ^ 2)) ^ 2 +
          4 * r ^ 4 * c ^ 2 * s ^ 2 by ring, show s ^ 2 = 1 - c ^ 2 by linarith]
      dsimp [a]; field_simp [hr0.ne']; ring
    dsimp [Q]; rw [div_pow, mul_pow, hnsq]; field_simp [hr0.ne']
  have hdist_sq (x : ℝ) :
      dist (zhukovsky z) (x : ℂ) ^ 2 = (2 * a * c - x) ^ 2 + 4 * b ^ 2 * (1 - t ^ 2) := by
    rw [Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
      hzh_re, hzh_im]
    linear_combination 4 * b ^ 2 * (by rw [ht_sq]; linarith : s ^ 2 - (1 - t ^ 2) = 0)
  have hub_const : b ≤ ((1 + Real.sqrt 2) / 2) * (1 - r) * a := by
    have hdiv : b / a = (1 - r ^ 2) / (1 + r ^ 2) := by dsimp [a, b]; field_simp [hr0.ne']; ring
    rw [← div_le_iff₀ (by linarith : 0 < a), hdiv, show 1 - r ^ 2 = (1 + r) * (1 - r) by ring,
      div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 1 + r ^ 2)]
    nlinarith only [hr0, hr1, sq_nonneg ((1 + Real.sqrt 2) * r - 1),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hinf_eq (D : ℝ) (hD0 : 0 ≤ D)
      (hle : ∃ x ∈ Set.Icc (-2 : ℝ) 2, dist (zhukovsky z) (x : ℂ) ^ 2 = D ^ 2)
      (hge : ∀ x ∈ Set.Icc (-2 : ℝ) 2, D ^ 2 ≤ dist (zhukovsky z) (x : ℂ) ^ 2) :
      Metric.infDist (zhukovsky z) (((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) 2) = D :=
    le_antisymm (let ⟨_, hx, heq⟩ := hle; (Metric.infDist_le_dist_of_mem
        (Set.mem_image_of_mem _ hx)).trans_eq ((sq_eq_sq₀ dist_nonneg hD0).mp heq))
      ((Metric.le_infDist ((Set.nonempty_Icc.mpr (by norm_num : (-2 : ℝ) ≤ 2)).image _)).mpr
        fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ (sq_le_sq₀ hD0 dist_nonneg).mp (hge x hx))
  rcases le_or_gt (a * t) 1 with hcase | hcase
  · let D : ℝ := 2 * b * Real.sqrt (1 - t ^ 2); have hD0 : 0 ≤ D := by positivity
    have hD_sq : D ^ 2 = 4 * b ^ 2 * (1 - t ^ 2) := by
      dsimp [D]; rw [mul_pow, mul_pow, Real.sq_sqrt hst]; ring
    have hx0 : 2 * a * c ∈ Set.Icc (-2 : ℝ) 2 := abs_le.mp <| by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (by linarith)]; linarith
    rw [hinf_eq D hD0 ⟨2 * a * c, hx0, by rw [hdist_sq, hD_sq]; ring⟩
      fun x _ ↦ by rw [hdist_sq, hD_sq]; linarith [sq_nonneg (2 * a * c - x)]]
    refine ⟨(sq_le_sq₀ (by positivity) hD0).mp ?_, (sq_le_sq₀ hD0 (by positivity)).mp ?_⟩
    · have h1 : a ^ 2 - t ^ 2 ≤ (a ^ 2 + 1) * (1 - t ^ 2) := by
        have : a ^ 2 * t ^ 2 ≤ 1 := by
          nlinarith only [hcase, mul_nonneg (by linarith : 0 ≤ a) ht0]
        linarith
      have h2 : (1 - r) ^ 2 * (a ^ 2 + 1) ≤ 4 * b ^ 2 := by
        have hr2 : r ^ 2 < 1 := by nlinarith only [hr0, hr1]
        have hr4 : r ^ 4 < 1 := by nlinarith only [hr0, hr1, hr2]
        have hp : 0 ≤ 3 + 8 * r - 2 * r ^ 2 - r ^ 4 := by linarith only [hr0, hr2, hr4]
        linarith only [show 4 * b ^ 2 - (1 - r) ^ 2 * (a ^ 2 + 1) = (1 - r) ^ 2 *
            (3 + 8 * r - 2 * r ^ 2 - r ^ 4) / (4 * r ^ 2) by
              dsimp [a, b]; field_simp [hr0.ne']; ring,
          div_nonneg (mul_nonneg (sq_nonneg (1 - r)) hp) (by positivity : 0 ≤ 4 * r ^ 2)]
      calc (1 / 2 * Q) ^ 2 = (1 - r) ^ 2 * (a ^ 2 - t ^ 2) := by rw [mul_pow, hQ_sq]; ring
        _ ≤ ((1 - r) ^ 2 * (a ^ 2 + 1)) * (1 - t ^ 2) := by nlinarith only [h1, sq_nonneg (1 - r)]
        _ ≤ 4 * b ^ 2 * (1 - t ^ 2) := mul_le_mul_of_nonneg_right h2 hst
        _ = D ^ 2 := hD_sq.symm
    · have h1 : a ^ 2 * (1 - t ^ 2) ≤ a ^ 2 - t ^ 2 := by
        linarith only [mul_nonneg (sub_nonneg.mpr (by nlinarith only [ha_gt] : 1 ≤ a ^ 2))
          (sq_nonneg t)]
      have h2 := (sq_le_sq₀ hb_pos.le (by positivity)).mpr hub_const
      calc D ^ 2 = 4 * b ^ 2 * (1 - t ^ 2) := hD_sq
        _ ≤ 4 * ((1 + Real.sqrt 2) / 2) ^ 2 * (1 - r) ^ 2 * (a ^ 2 * (1 - t ^ 2)) :=
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) hst).trans_eq
              (by ring)
        _ ≤ 4 * ((1 + Real.sqrt 2) / 2) ^ 2 * (1 - r) ^ 2 * (a ^ 2 - t ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (((1 + Real.sqrt 2) / 2) * Q) ^ 2 := by rw [mul_pow, hQ_sq]; ring
  · let D : ℝ := 2 * (a - t); have hD0 : 0 ≤ D := by dsimp [D]; linarith
    have hD_sq : D ^ 2 = (2 * a * t - 2) ^ 2 + 4 * b ^ 2 * (1 - t ^ 2) := by
      dsimp [D]; nlinarith only [hab_sq]
    rw [hinf_eq D hD0 ⟨if 0 ≤ c then 2 else -2, by split_ifs <;> constructor <;> norm_num, by
        rw [hdist_sq, hD_sq]; by_cases hc0 : 0 ≤ c
        · simp [hc0, show t = c from abs_of_nonneg hc0]
        · simp only [hc0, ↓reduceIte, show t = -c from abs_of_neg (not_le.mp hc0)]; ring⟩
      fun x hx ↦ by
        rw [hdist_sq, hD_sq]; rcases hx with ⟨_, _⟩; rcases le_or_gt 0 c with hc0 | hc0
        · rw [show t = c from abs_of_nonneg hc0] at hcase ⊢; nlinarith only [hcase, ht0, ‹x ≤ 2›]
        · rw [show t = -c from abs_of_neg hc0] at hcase ⊢; nlinarith only [hcase, ht0, ‹-2 ≤ x›]]
    refine ⟨(sq_le_sq₀ (by positivity) hD0).mp ?_, (sq_le_sq₀ hD0 (by positivity)).mp ?_⟩
    · have hat0 : 0 ≤ a - t := by linarith
      have hle : (1 - r) ^ 2 * (a + t) ≤ 4 * (a - t) := by
        calc (1 - r) ^ 2 * (a + t) ≤ (1 - r) ^ 2 * (a + 1) := by gcongr
          _ = (1 + r) ^ 2 * (a - 1) := by dsimp [a]; field_simp [hr0.ne']; ring
          _ ≤ 4 * (a - 1) :=
              mul_le_mul_of_nonneg_right (by nlinarith only [hr0, hr1]) (by linarith)
          _ ≤ 4 * (a - t) := by gcongr
      calc (1 / 2 * Q) ^ 2 = ((1 - r) ^ 2 * (a + t)) * (a - t) := by rw [mul_pow, hQ_sq]; ring
        _ ≤ (4 * (a - t)) * (a - t) := by gcongr
        _ = D ^ 2 := by dsimp [D]; ring
    · have hkey : a ^ 2 * (a - t) ≤ b ^ 2 * (a + t) := by
        have hid : b ^ 2 * (a + t) - a ^ 2 * (a - t) = 2 * a * (a * t - 1) + (a - t) := by
          linear_combination -(a + t) * hab_sq
        linarith only [hid, mul_pos (by linarith : 0 < a) (sub_pos.mpr hcase),
          show 0 ≤ a - t by linarith]
      have ha2t2 : 0 ≤ a ^ 2 - t ^ 2 := by nlinarith only [ha_gt, ht0, ht1]
      have h2 := (sq_le_sq₀ hb_pos.le (by positivity)).mpr hub_const
      refine le_of_mul_le_mul_left (a := a ^ 2) ?_ (by positivity)
      calc a ^ 2 * D ^ 2 ≤ 4 * b ^ 2 * (a ^ 2 - t ^ 2) := by
            rw [show a ^ 2 * D ^ 2 = 4 * (a ^ 2 * (a - t)) * (a - t) by dsimp [D]; ring,
              show 4 * b ^ 2 * (a ^ 2 - t ^ 2) = 4 * (b ^ 2 * (a + t)) * (a - t) by ring]
            gcongr; linarith
        _ ≤ 4 * (((1 + Real.sqrt 2) / 2) * (1 - r) * a) ^ 2 * (a ^ 2 - t ^ 2) := by gcongr
        _ = a ^ 2 * (((1 + Real.sqrt 2) / 2) * Q) ^ 2 := by
            rw [mul_pow ((1 + Real.sqrt 2) / 2) Q, hQ_sq]; ring

end Complex

/-! ### Section 2: Non-Self-Adjoint Half-Line Jacobi Operators and Free Spectrum -/

namespace JacobiOperator

@[simp] private lemma adjoint_rightShift_apply (ψ : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    (ContinuousLinearMap.adjoint lp.rightShift.toContinuousLinearMap) ψ k = ψ (k + 1) := by
  have h1 : lp.rightShift (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) =
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 (k + 1) (1 : ℂ) := by
    ext (_ | n) <;> simp [lp.single_apply, Pi.single_apply]
  simpa [lp.inner_single_left, h1] using ContinuousLinearMap.adjoint_inner_right
    lp.rightShift.toContinuousLinearMap (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) ψ

/-- Complex half-line Jacobi operator $J_{a,b,c}$ on $\ell^2(\mathbb{N}; \mathbb{C})$. -/
def halfLineJacobiℂ (a b c : lp (fun _ : ℕ ↦ ℂ) ⊤) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.diagonalCLM (p := 2) c ∘L lp.rightShift.toContinuousLinearMap.adjoint +
    lp.diagonalCLM (p := 2) b + lp.rightShift.toContinuousLinearMap ∘L lp.diagonalCLM (p := 2) a

/-- Definitional expansion of `JacobiOperator.halfLineJacobiℂ`. -/
lemma halfLineJacobiℂ_def (a b c : lp (fun _ : ℕ ↦ ℂ) ⊤) : halfLineJacobiℂ a b c =
    lp.diagonalCLM (p := 2) c ∘L lp.rightShift.toContinuousLinearMap.adjoint +
      lp.diagonalCLM (p := 2) b +
      lp.rightShift.toContinuousLinearMap ∘L lp.diagonalCLM (p := 2) a := rfl

/-- Boundary-site evaluation `(halfLineJacobiℂ a b c ψ) 0 = c 0 * ψ 1 + b 0 * ψ 0`. -/
@[simp, grind =] lemma halfLineJacobiℂ_apply_zero (a b c : lp (fun _ : ℕ ↦ ℂ) ⊤)
    (ψ : lp (fun _ : ℕ ↦ ℂ) 2) :
    halfLineJacobiℂ a b c ψ 0 = c 0 * ψ 1 + b 0 * ψ 0 := by simp [halfLineJacobiℂ_def]

/-- Interior-site evaluation at `k + 1`. -/
@[simp, grind =] lemma halfLineJacobiℂ_apply_succ (a b c : lp (fun _ : ℕ ↦ ℂ) ⊤)
    (ψ : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) : halfLineJacobiℂ a b c ψ (k + 1) =
      c (k + 1) * ψ (k + 2) + b (k + 1) * ψ (k + 1) + a k * ψ k := by simp [halfLineJacobiℂ_def]

/-- Linearity of `halfLineJacobiℂ` under subtraction of coefficient triples. -/
theorem halfLineJacobiℂ_sub (a b c a' b' c' : lp (fun _ : ℕ ↦ ℂ) ⊤) :
    halfLineJacobiℂ a b c - halfLineJacobiℂ a' b' c' =
      halfLineJacobiℂ (a - a') (b - b') (c - c') := by ext ψ (_ | k) <;> simp <;> ring

/-- Identification of `halfLineJacobiℂ 1 0 1` with `halfLineJacobi 1 0`. -/
theorem halfLineJacobiℂ_one_zero_one :
    halfLineJacobiℂ 1 0 1 = halfLineJacobi (1 : lp (fun _ : ℤ ↦ ℝ) ⊤) 0 := by
  ext ψ (_ | k) <;> simp [lp.infty_coeFn_one]

private noncomputable def dyadicWeyl (ω : ℂ) (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun k : ℕ ↦ if k ∈ Finset.Ico (2 ^ (n + 1)) (2 ^ (n + 2)) then
      (((Real.sqrt ((2 : ℝ) ^ (n + 1)))⁻¹ : ℝ) : ℂ) * ω ^ k else 0,
    memℓp_gen (summable_of_ne_finset_zero (s := Finset.Ico (2 ^ (n + 1)) (2 ^ (n + 2)))
      fun k hk ↦ by simp [hk])⟩

private lemma dyadicWeyl_apply (ω : ℂ) (n k : ℕ) : dyadicWeyl ω n k =
    if k ∈ Finset.Ico (2 ^ (n + 1)) (2 ^ (n + 2)) then
      (((Real.sqrt ((2 : ℝ) ^ (n + 1)))⁻¹ : ℝ) : ℂ) * ω ^ k else 0 := rfl

private lemma unitCirclePt_norm {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    ‖((x / 2 : ℝ) : ℂ) + (Real.sqrt (1 - (x / 2) ^ 2) : ℂ) * Complex.I‖ = 1 := by
  let z := ((x / 2 : ℝ) : ℂ) + (Real.sqrt (1 - (x / 2) ^ 2) : ℂ) * Complex.I
  have hx2 : (x / 2) ^ 2 ≤ 1 := by rcases hx with ⟨_, _⟩; nlinarith
  have hnsq : Complex.normSq z = 1 := by
    simp [z, Complex.normSq_apply]; nlinarith [Real.sq_sqrt (sub_nonneg.mpr hx2)]
  nlinarith [norm_nonneg z, Complex.normSq_eq_norm_sq z]

private lemma orthonormal_dyadicWeyl {ω : ℂ} (hω : ‖ω‖ = 1) : Orthonormal ℂ (dyadicWeyl ω) := by
  refine ⟨fun n ↦ ?_, fun {m n} hmn ↦ ?_⟩
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [tsum_eq_sum (s := Finset.Ico (2 ^ (n + 1)) (2 ^ (n + 2))) fun k hk ↦ by
        simp [dyadicWeyl_apply, hk],
      Finset.sum_congr (g := fun _ ↦ ((2 : ℝ) ^ (n + 1))⁻¹) rfl fun k hk ↦ by
        simp only [dyadicWeyl_apply, hk, ↓reduceIte, norm_mul, norm_pow, hω, one_pow, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
          Real.sq_sqrt hpos.le],
      Finset.sum_const, nsmul_eq_mul, show (Finset.Ico (2 ^ (n + 1)) (2 ^ (n + 2))).card =
        2 ^ (n + 1) by rw [Nat.card_Ico, pow_succ]; omega, Nat.cast_pow, Nat.cast_ofNat,
      mul_inv_cancel₀ hpos.ne', Real.one_rpow]
  · dsimp only; rw [lp.inner_eq_tsum]
    simp_rw [show ∀ k, ⟪dyadicWeyl ω m k, dyadicWeyl ω n k⟫_ℂ = 0 from fun k ↦ by
      by_cases hkm : k ∈ Finset.Ico (2 ^ (m + 1)) (2 ^ (m + 2))
      · have hkn : k ∉ Finset.Ico (2 ^ (n + 1)) (2 ^ (n + 2)) := by
          simp only [Finset.mem_Ico, not_and, not_lt] at hkm ⊢; intro _
          rcases lt_or_gt_of_ne hmn with _ | _
          · have := Nat.pow_le_pow_right two_pos (by omega : m + 2 ≤ n + 1); omega
          · have := Nat.pow_le_pow_right two_pos (by omega : n + 2 ≤ m + 1); omega
        simp [dyadicWeyl_apply, hkn]
      · simp [dyadicWeyl_apply, hkm]]; rw [tsum_zero]

private lemma tendsto_dyadicWeyl_sub {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    let ω : ℂ := ((x / 2 : ℝ) : ℂ) + (Real.sqrt (1 - (x / 2) ^ 2) : ℂ) * Complex.I
    Tendsto (fun n ↦ ‖halfLineJacobiℂ 1 0 1 (dyadicWeyl ω n) - (x : ℂ) • dyadicWeyl ω n‖)
      atTop (𝓝 0) := by
  intro ω; have hω_norm := unitCirclePt_norm hx
  have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω_norm]; norm_num)
  have hconj : ω * starRingEnd ℂ ω = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]; norm_num
  have hω_sum : ω + ω⁻¹ = (x : ℂ) := by
    rw [← eq_inv_of_mul_eq_one_right hconj, Complex.add_conj]; simp [ω]; ring
  have hbd (n : ℕ) : ‖halfLineJacobiℂ 1 0 1 (dyadicWeyl ω n) - (x : ℂ) • dyadicWeyl ω n‖ ≤
      8 * (Real.sqrt ((2 : ℝ) ^ (n + 1)))⁻¹ := by
    let δ := halfLineJacobiℂ 1 0 1 (dyadicWeyl ω n) - (x : ℂ) • dyadicWeyl ω n; change ‖δ‖ ≤ _
    let B : Finset ℕ := {2 ^ (n + 1) - 1, 2 ^ (n + 1), 2 ^ (n + 2) - 1, 2 ^ (n + 2)}
    have ha2 : 2 ≤ 2 ^ (n + 1) := Nat.le_self_pow (by omega) 2
    have hB_card : B.card ≤ 4 := (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
      (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
        (Finset.card_insert_le _ _).trans (by simp)
    let coeff := (Real.sqrt ((2 : ℝ) ^ (n + 1)))⁻¹
    have hdy_le (j : ℕ) : ‖dyadicWeyl ω n j‖ ≤ coeff := by
      rw [dyadicWeyl_apply]; split_ifs
      · rw [norm_mul, norm_pow, hω_norm, one_pow, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ coeff)]
      · simp only [norm_zero]; positivity
    have hx_abs : ‖(x : ℂ)‖ ≤ 2 := by simpa [Complex.norm_real] using abs_le.mpr hx
    have h0 : δ 0 = dyadicWeyl ω n 1 - (x : ℂ) * dyadicWeyl ω n 0 := by
      dsimp [δ]; change halfLineJacobiℂ 1 0 1 (dyadicWeyl ω n) 0 - (x : ℂ) * dyadicWeyl ω n 0 = _
      simp [lp.infty_coeFn_one]
    have hs (k : ℕ) : δ (k + 1) = dyadicWeyl ω n (k + 2) + dyadicWeyl ω n k -
        (x : ℂ) * dyadicWeyl ω n (k + 1) := by
      dsimp [δ]; change halfLineJacobiℂ 1 0 1 (dyadicWeyl ω n) (k + 1) -
        (x : ℂ) * dyadicWeyl ω n (k + 1) = _; simp [lp.infty_coeFn_one]
    have hcoord_le (m : ℕ) : ‖δ m‖ ≤ 4 * coeff := by
      rcases m with _ | k
      · rw [h0]; refine (norm_sub_le _ _).trans ?_; rw [norm_mul]
        nlinarith only [hdy_le 0, hdy_le 1, hx_abs, norm_nonneg (dyadicWeyl ω n 0)]
      · rw [hs k]; refine (norm_sub_le _ _).trans ?_; rw [norm_mul]
        nlinarith only [norm_add_le (dyadicWeyl ω n (k + 2)) (dyadicWeyl ω n k), hdy_le (k + 2),
          hdy_le k, hdy_le (k + 1), hx_abs, norm_nonneg (dyadicWeyl ω n (k + 1))]
    have hsupp (m : ℕ) (hmB : m ∉ B) : δ m = 0 := by
      simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or] at hmB; rcases m with _ | k
      · rw [h0]; simp [dyadicWeyl_apply, Finset.mem_Ico,
          show ¬(2 ^ (n + 1) ≤ 1) by omega, show ¬(2 ^ (n + 1) ≤ 0) by omega]
      · rw [hs k]; by_cases hmid : 2 ^ (n + 1) < k + 1 ∧ k + 1 < 2 ^ (n + 2) - 1
        · have hv (j : ℕ) (hj1 : 2 ^ (n + 1) ≤ j) (hj2 : j < 2 ^ (n + 2)) : dyadicWeyl ω n j =
              (coeff : ℂ) * ω ^ j := by simp [dyadicWeyl_apply, Finset.mem_Ico, hj1, hj2, coeff]
          rw [hv k (by omega) (by omega), hv (k + 1) (by omega) (by omega),
            hv (k + 2) (by omega) (by omega), ← hω_sum]
          have hid : ω ^ 2 + 1 - (ω + ω⁻¹) * ω = 0 := by field_simp [hω_ne]; ring
          linear_combination (coeff : ℂ) * ω ^ k * hid
        · have hz (j : ℕ) (hj : j = k ∨ j = k + 1 ∨ j = k + 2) : dyadicWeyl ω n j = 0 := by
            simp [dyadicWeyl_apply, Finset.mem_Ico]; omega
          rw [hz k (by omega), hz (k + 1) (by omega), hz (k + 2) (by omega)]; ring
    rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow]
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
    rw [tsum_eq_sum (s := B) fun m hm ↦ by rw [hsupp m hm, norm_zero, zero_pow two_ne_zero]]
    refine (Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord_le m) 2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (show (B.card : ℝ) ≤ 4 by exact_mod_cast hB_card)
      (by positivity)).trans_eq (by ring)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
  simpa [Function.comp_def, Real.sqrt_inv] using (tendsto_const_nhds (x := (8 : ℝ))).mul
    ((Real.continuous_sqrt.tendsto 0).comp (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1))))

private lemma spectrum_free_subset_Icc :
    spectrum ℂ (halfLineJacobiℂ 1 0 1) ⊆ ((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) 2 := by
  rw [halfLineJacobiℂ_one_zero_one, spectrum_complex_halfLineJacobi_eq_image_real]
  exact Set.image_mono (by simpa [norm_one, norm_zero] using
    spectrum_real_halfLineJacobi_subset_Icc (1 : lp (fun _ : ℤ ↦ ℝ) ⊤) 0)

/-- The essential spectrum of `halfLineJacobiℂ 1 0 1` equals $[-2, 2] \subset \mathbb{C}$. -/
theorem essentialSpectrum_halfLineJacobiℂ_one_zero_one :
    ContinuousLinearMap.essentialSpectrum ℂ (halfLineJacobiℂ 1 0 1) =
      ((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) 2 := by
  refine Subset.antisymm
    ((ContinuousLinearMap.essentialSpectrum_subset_spectrum _).trans spectrum_free_subset_Icc) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ContinuousLinearMap.mem_essentialSpectrum_of_exists_orthonormal_tendsto _ (x : ℂ)
    ⟨dyadicWeyl _, orthonormal_dyadicWeyl (unitCirclePt_norm hx), tendsto_dyadicWeyl_sub hx⟩

/-- The spectrum of `halfLineJacobiℂ 1 0 1` equals $[-2, 2] \subset \mathbb{C}$. -/
theorem spectrum_halfLineJacobiℂ_one_zero_one :
    spectrum ℂ (halfLineJacobiℂ 1 0 1) = ((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) 2 :=
  Subset.antisymm spectrum_free_subset_Icc
    (essentialSpectrum_halfLineJacobiℂ_one_zero_one.symm.subset.trans
      (ContinuousLinearMap.essentialSpectrum_subset_spectrum _))

/-- For $z \in B(0, 1) \setminus \{0\}$, `Complex.zhukovsky z` avoids $\sigma(J_{1,0,1})$. -/
theorem zhukovsky_mem_resolventSet_free {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0}) :
    Complex.zhukovsky z ∈ resolventSet ℂ (halfLineJacobiℂ 1 0 1) := by
  rw [resolventSet, Set.mem_ofPred_eq, ← spectrum.notMem_iff,
    spectrum_halfLineJacobiℂ_one_zero_one]; exact Complex.zhukovsky_mem_compl_Icc_of_mem_ball hz

/-! ### Section 3: Compact Perturbations and Discrete Spectrum -/

/-- The complement $\mathbb{C} \setminus [-2, 2]$ is open in $\mathbb{C}$. -/
theorem isOpen_compl_ofReal_Icc : IsOpen (((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) 2)ᶜ :=
  (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl

/-- The complement $\mathbb{C} \setminus [-2, 2]$ is connected in $\mathbb{C}$. -/
theorem isConnected_compl_ofReal_Icc : IsConnected (((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) 2)ᶜ := by
  let H₁ : Set ℂ := {z | 0 < Complex.imLm z}; let H₂ : Set ℂ := {z | 0 < (-Complex.imLm) z}
  let H₃ : Set ℂ := {z | 2 < Complex.reLm z}; let H₄ : Set ℂ := {z | 2 < (-Complex.reLm) z}
  have hU : (((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) 2)ᶜ = H₁ ∪ H₂ ∪ H₃ ∪ H₄ := by
    ext z; simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_Icc, Set.mem_union,
      Set.mem_ofPred_eq, H₁, H₂, H₃, H₄, LinearMap.neg_apply]
    refine ⟨fun hz ↦ ?_, fun h ⟨x, ⟨_, _⟩, hxz⟩ ↦ by
      rw [← hxz] at h; rcases h with (((h | h) | h) | h) <;> simp at h <;> linarith⟩
    rcases lt_trichotomy z.im 0 with him | him | him
    · exact Or.inl (Or.inl (Or.inr (by change 0 < -z.im; linarith)))
    · rcases not_and_or.mp (fun h ↦ hz ⟨z.re, h, Complex.ext rfl him.symm⟩) with h | h
      · exact Or.inr (by change 2 < -z.re; linarith)
      · exact Or.inl (Or.inr (by change 2 < z.re; linarith))
    · exact Or.inl (Or.inl (Or.inl him))
  have h13 := ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm).isPreconnected.union'
    ⟨3 + Complex.I, by simp; norm_num⟩
    ((convex_Ioi (2 : ℝ)).linear_preimage Complex.reLm).isPreconnected
  have h123 : IsPreconnected (H₁ ∪ H₂ ∪ H₃) := by
    rw [show H₁ ∪ H₂ ∪ H₃ = H₂ ∪ (H₁ ∪ H₃) by ext; simp [Set.mem_union]; tauto]
    exact ((convex_Ioi (0 : ℝ)).linear_preimage (-Complex.imLm)).isPreconnected.union'
      ⟨3 - Complex.I, by simp [H₂], Or.inr (by simp [H₃]; norm_num)⟩ h13
  rw [hU]; exact ⟨⟨3 * Complex.I, Or.inl (Or.inl (Or.inl (by simp [H₁])))⟩,
    h123.union' ⟨-3 + Complex.I, Or.inl (Or.inl (by simp [H₁])), by simp [H₄]; norm_num⟩
      ((convex_Ioi (2 : ℝ)).linear_preimage (-Complex.reLm)).isPreconnected⟩

/-- Compactness of $J_{a,b,c} - J_{1,0,1}$ when $a_n \to 1$, $b_n \to 0$, and $c_n \to 1$. -/
theorem isCompactOperator_halfLineJacobiℂ_sub {a b c : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (ha : Tendsto (fun n ↦ a n) atTop (𝓝 1)) (hb : Tendsto (fun n ↦ b n) atTop (𝓝 0))
    (hc : Tendsto (fun n ↦ c n) atTop (𝓝 1)) :
    IsCompactOperator (halfLineJacobiℂ a b c - halfLineJacobiℂ 1 0 1) := by
  rw [halfLineJacobiℂ_sub, sub_zero, halfLineJacobiℂ_def]
  have hdiag (d : lp (fun _ : ℕ ↦ ℂ) ⊤) (hd : Tendsto (fun n ↦ d n) atTop (𝓝 0)) :
      IsCompactOperator (lp.diagonalCLM (p := 2) d) :=
    lp.isCompactOperator_diagonalCLM d (by rw [Nat.cofinite_eq_atTop]; simpa using hd.norm)
  have h1 (d : lp (fun _ : ℕ ↦ ℂ) ⊤) (hd : Tendsto (fun n ↦ d n) atTop (𝓝 1)) := by
    simpa only [lp.coeFn_sub, Pi.sub_apply, lp.infty_coeFn_one, Pi.one_apply, sub_self] using
      hd.sub (tendsto_const_nhds (x := (1 : ℂ)))
  exact (((hdiag _ (h1 c hc)).comp_clm _).add (hdiag b hb)).add
    ((hdiag _ (h1 a ha)).clm_comp lp.rightShift.toContinuousLinearMap)

/-- Essential spectrum $\sigma_{\mathrm{ess}}(J_{a,b,c}) = [-2, 2]$ for compact perturbations. -/
theorem essentialSpectrum_halfLineJacobiℂ {a b c : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (ha : Tendsto (fun n ↦ a n) atTop (𝓝 1)) (hb : Tendsto (fun n ↦ b n) atTop (𝓝 0))
    (hc : Tendsto (fun n ↦ c n) atTop (𝓝 1)) :
    ContinuousLinearMap.essentialSpectrum ℂ (halfLineJacobiℂ a b c) =
      ((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) 2 := by
  rw [show halfLineJacobiℂ a b c = halfLineJacobiℂ 1 0 1 + (halfLineJacobiℂ a b c -
      halfLineJacobiℂ 1 0 1) by abel,
    ContinuousLinearMap.essentialSpectrum_add_of_isCompactOperator _
      (isCompactOperator_halfLineJacobiℂ_sub ha hb hc),
    essentialSpectrum_halfLineJacobiℂ_one_zero_one]

/-- Discrete spectrum $\sigma_{\mathrm{d}}(J_{a,b,c}) \subseteq \mathbb{C} \setminus [-2, 2]$. -/
theorem discreteSpectrum_halfLineJacobiℂ_subset_compl_Icc {a b c : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (ha : Tendsto (fun n ↦ a n) atTop (𝓝 1)) (hb : Tendsto (fun n ↦ b n) atTop (𝓝 0))
    (hc : Tendsto (fun n ↦ c n) atTop (𝓝 1)) :
    ContinuousLinearMap.discreteSpectrum ℂ (halfLineJacobiℂ a b c) ⊆
      (((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) 2)ᶜ := fun _ hμ ↦ by
  rw [ContinuousLinearMap.mem_discreteSpectrum_iff,
    essentialSpectrum_halfLineJacobiℂ ha hb hc] at hμ; exact hμ.2

private noncomputable def perturbationFamily (a b c : lp (fun _ : ℕ ↦ ℂ) ⊤) (z : ℂ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  resolvent (halfLineJacobiℂ 1 0 1) z * (halfLineJacobiℂ a b c - halfLineJacobiℂ 1 0 1)

private lemma mem_compl_Icc_iff_mem_resolventSet (z : ℂ) : z ∈ (((↑) : ℝ → ℂ) ''
    Set.Icc (-2 : ℝ) 2)ᶜ ↔ z ∈ resolventSet ℂ (halfLineJacobiℂ 1 0 1) := by
  rw [Set.mem_compl_iff, ← spectrum_halfLineJacobiℂ_one_zero_one]; exact spectrum.notMem_iff

private lemma resolvent_free_differentiableOn : DifferentiableOn ℂ
    (resolvent (halfLineJacobiℂ 1 0 1)) (((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) 2)ᶜ := fun z hz ↦
  (spectrum.hasDerivAt_resolvent_const_left
    ((mem_compl_Icc_iff_mem_resolventSet z).mp hz)).differentiableAt.differentiableWithinAt

private lemma resolvent_sub_factor (a b c : lp (fun _ : ℕ ↦ ℂ) ⊤) {z : ℂ}
    (hz : z ∈ (((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) 2)ᶜ) :
    algebraMap ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) z - halfLineJacobiℂ a b c =
      (algebraMap ℂ _ z - halfLineJacobiℂ 1 0 1) * (1 - perturbationFamily a b c z) := by
  have hmul : (algebraMap ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) z -
      halfLineJacobiℂ 1 0 1) * resolvent (halfLineJacobiℂ 1 0 1) z = 1 :=
    Ring.mul_inverse_cancel _ ((mem_compl_Icc_iff_mem_resolventSet z).mp hz)
  dsimp [perturbationFamily]; rw [mul_sub, mul_one, ← mul_assoc, hmul, one_mul]; abel

private lemma isUnit_perturbationFamily_iff (a b c : lp (fun _ : ℕ ↦ ℂ) ⊤) {z : ℂ}
    (hz : z ∈ (((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) 2)ᶜ) :
    IsUnit (1 - perturbationFamily a b c z) ↔ z ∉ spectrum ℂ (halfLineJacobiℂ a b c) := by
  obtain ⟨u, hu'⟩ := (mem_compl_Icc_iff_mem_resolventSet z).mp hz
  rw [spectrum.mem_iff, not_not, resolvent_sub_factor a b c hz]
  refine ⟨fun h ↦ (hu' ▸ u.isUnit).mul h, fun hx ↦ ?_⟩
  rw [← hu'] at hx; have h := u⁻¹.isUnit.mul hx; rwa [← mul_assoc, Units.inv_mul, one_mul] at h

private lemma discreteSpectrum_analytic_fredholm_branch {a b c : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (ha : Tendsto (fun n ↦ a n) atTop (𝓝 1)) (hb : Tendsto (fun n ↦ b n) atTop (𝓝 0))
    (hc : Tendsto (fun n ↦ c n) atTop (𝓝 1)) :
    let J := halfLineJacobiℂ a b c; let U : Set ℂ := (((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) 2)ᶜ
    let K := perturbationFamily a b c
    DiscreteTopology (ContinuousLinearMap.discreteSpectrum ℂ J) ∧
    ∀ μ ∈ ContinuousLinearMap.discreteSpectrum ℂ J,
      Module.End.HasEigenvalue (K μ : Module.End ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) 1 ∧
      ∃ m : ℕ, 1 ≤ m ∧ ∃ A : ℕ → (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
        (∀ k < m, LinearMap.HasFiniteRange (A k).toLinearMap) ∧
        ∃ W : Set ℂ, IsOpen W ∧ μ ∈ W ∧ W ⊆ U ∧
          W ∩ ContinuousLinearMap.discreteSpectrum ℂ J = {μ} ∧
          ∃ H : ℂ → (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
            AnalyticOnNhd ℂ H W ∧ DifferentiableOn ℂ H W ∧ ∀ z ∈ W \ {μ},
              Ring.inverse (1 - K z) -
                PaperLib.ContinuousLinearMap.laurentPrincipalPart m A μ z = H z := by
  intro J U K; let z₀ : ℂ := ((‖J‖ + 3 : ℝ) : ℂ); have hz₀U : z₀ ∈ U := fun ⟨x, ⟨_, _⟩, h⟩ ↦ by
    linarith [norm_nonneg J, show x = ‖J‖ + 3 by simpa [z₀] using congrArg Complex.re h]
  have hz₀_unit : IsUnit (1 - K z₀) :=
    (isUnit_perturbationFamily_iff a b c hz₀U).mpr fun hmem ↦ by
      have hle : ‖z₀‖ ≤ ‖J‖ := (spectrum.norm_le_norm_mul_of_mem hmem).trans
        (mul_le_of_le_one_right (norm_nonneg J) ContinuousLinearMap.norm_id_le)
      rw [show ‖z₀‖ = ‖J‖ + 3 by
        dsimp [z₀]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]] at hle; linarith
  have hSing_eq : {z ∈ U | ¬ IsUnit (1 - K z)} = ContinuousLinearMap.discreteSpectrum ℂ J := by
    ext z
    rw [ContinuousLinearMap.mem_discreteSpectrum_iff, essentialSpectrum_halfLineJacobiℂ ha hb hc]
    exact ⟨fun ⟨hzU, hn⟩ ↦ ⟨not_not.mp fun hs ↦
        hn ((isUnit_perturbationFamily_iff a b c hzU).mpr hs), hzU⟩,
      fun ⟨hs, hzU⟩ ↦ ⟨hzU, fun hu ↦ ((isUnit_perturbationFamily_iff a b c hzU).mp hu) hs⟩⟩
  have hbranch := (PaperLib.ContinuousLinearMap.analytic_fredholm_one_sub_compact
    isOpen_compl_ofReal_Icc isConnected_compl_ofReal_Icc
    (resolvent_free_differentiableOn.mul (differentiableOn_const _))
    fun z _ ↦ (isCompactOperator_halfLineJacobiℂ_sub ha hb hc).clm_comp _).resolve_left
    fun hall ↦ by
      obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hall z₀ hz₀U)
      rw [Module.End.mem_eigenspace_iff, one_smul] at hv
      exact hne ((ContinuousLinearMap.isUnit_iff_bijective.mp hz₀_unit).injective
        ((sub_eq_zero.mpr hv.symm).trans (map_zero _).symm))
  rcases hbranch with ⟨_, _, hDisc, _, _, _, _, hLaur⟩
  rw [show resolvent (halfLineJacobiℂ 1 0 1) * (fun _ ↦ halfLineJacobiℂ a b c -
    halfLineJacobiℂ 1 0 1) = K from rfl, hSing_eq] at hDisc hLaur; exact ⟨hDisc, hLaur⟩

/-- Every $\mu$ in the discrete spectrum of `halfLineJacobiℂ a b c` is an eigenvalue. -/
theorem exists_eigenvector_of_mem_discreteSpectrum_halfLineJacobiℂ {a b c : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (ha : Tendsto (fun n ↦ a n) atTop (𝓝 1)) (hb : Tendsto (fun n ↦ b n) atTop (𝓝 0))
    (hc : Tendsto (fun n ↦ c n) atTop (𝓝 1))
    {μ : ℂ} (hμ : μ ∈ ContinuousLinearMap.discreteSpectrum ℂ (halfLineJacobiℂ a b c)) :
    ∃ v : lp (fun _ : ℕ ↦ ℂ) 2, v ≠ 0 ∧ halfLineJacobiℂ a b c v = μ • v := by
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((discreteSpectrum_analytic_fredholm_branch ha hb hc).2 μ hμ).1
  rw [Module.End.mem_eigenspace_iff, one_smul] at hv_mem
  have hv0 : (1 - perturbationFamily a b c μ) v = 0 := by
    change perturbationFamily a b c μ v = v at hv_mem
    rw [sub_apply, one_apply_eq_self, sub_eq_zero.mpr hv_mem.symm]
  have h0 : (algebraMap ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) μ -
      halfLineJacobiℂ a b c) v = 0 := by
    rw [resolvent_sub_factor a b c
        (discreteSpectrum_halfLineJacobiℂ_subset_compl_Icc ha hb hc hμ),
      mul_apply_eq_comp, hv0, map_zero]
  rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, sub_eq_zero] at h0
  exact ⟨v, hv_ne, h0.symm⟩

/-- Finite algebraic multiplicity of eigenvalues in $\sigma_{\mathrm{d}}(J_{a,b,c})$. -/
theorem finiteDimensional_maxGenEigenspace_of_mem_discreteSpectrum_halfLineJacobiℂ
    {a b c : lp (fun _ : ℕ ↦ ℂ) ⊤} (ha : Tendsto (fun n ↦ a n) atTop (𝓝 1))
    (hb : Tendsto (fun n ↦ b n) atTop (𝓝 0)) (hc : Tendsto (fun n ↦ c n) atTop (𝓝 1))
    {μ : ℂ} (hμ : μ ∈ ContinuousLinearMap.discreteSpectrum ℂ (halfLineJacobiℂ a b c)) :
    FiniteDimensional ℂ (Module.End.maxGenEigenspace (halfLineJacobiℂ a b c).toLinearMap μ) := by
  set E := lp (fun _ : ℕ ↦ ℂ) 2; set J : E →L[ℂ] E := halfLineJacobiℂ a b c
  set K := perturbationFamily a b c; set N : E →L[ℂ] E := J - μ • (1 : E →L[ℂ] E)
  obtain ⟨_, m, _, A, _, W, hWo, hμW, hWU, hWd, H, hAnH, _, hEqH⟩ :=
    (discreteSpectrum_analytic_fredholm_branch ha hb hc).2 μ hμ
  have hker_m_fin : FiniteDimensional ℂ (N ^ m).ker := by
    rw [ContinuousLinearMap.mem_discreteSpectrum_iff,
      ContinuousLinearMap.mem_essentialSpectrum_iff, not_not] at hμ; exact (hμ.2.pow m).finite_ker
  have hcontR₀ := resolvent_free_differentiableOn.continuousOn.continuousAt
    (isOpen_compl_ofReal_Icc.mem_nhds (hWU hμW))
  have h1 : ∀ w : E, (N ^ (m + 1)) w = 0 → (N ^ m) w = 0 := fun w hw ↦ by
    let G : ℂ → E := fun z ↦ ((∑ k ∈ Finset.range m, (z - μ) ^ (m - 1 - k) • A k +
      (z - μ) ^ m • H z) (resolvent (halfLineJacobiℂ 1 0 1) z w)) -
      ∑ j ∈ Finset.range m, (z - μ) ^ (m - 1 - j) • (N ^ j) w
    have hlin : ContinuousAt (fun z : ℂ ↦ z - μ) μ :=
      continuousAt_id.sub (continuousAt_const (y := μ))
    have hsum {F : Type} [TopologicalSpace F] [AddCommMonoid F] [ContinuousAdd F]
        [Module ℂ F] [ContinuousSMul ℂ F] (f : ℕ → F) : ContinuousAt
        (fun z ↦ ∑ k ∈ Finset.range m, (z - μ) ^ (m - 1 - k) • f k) μ :=
      tendsto_finsetSum _ fun k _ ↦ (hlin.pow (m - 1 - k)).smul (continuousAt_const (y := f k))
    have hG_cont : ContinuousAt G μ :=
      (((hsum A).add ((hlin.pow m).smul (hAnH μ hμW).continuousAt)).clm_apply
        (hcontR₀.clm_apply continuousAt_const)).sub (hsum fun j ↦ (N ^ j) w)
    have hEv : (fun z ↦ (z - μ) • G z) =ᶠ[𝓝[≠] μ] fun _ ↦ (N ^ m) w := by
      filter_upwards [mem_nhdsWithin.mpr ⟨W, hWo, hμW, fun _ hz ↦ hz⟩] with z ⟨hzW, hzμ⟩
      have hzU := hWU hzW; have hzm := sub_ne_zero.mpr hzμ
      have hz_ns : z ∉ spectrum ℂ J := fun hs ↦ hzμ (Set.mem_singleton_iff.mp <| hWd ▸ ⟨hzW,
        ContinuousLinearMap.mem_discreteSpectrum_iff.mpr
          ⟨hs, essentialSpectrum_halfLineJacobiℂ ha hb hc ▸ hzU⟩⟩)
      let S : E := ∑ j ∈ Finset.range (m + 1), (z - μ)⁻¹ ^ (j + 1) • (N ^ j) w
      have htel : (algebraMap ℂ (E →L[ℂ] E) z - J) S = w := by
        rw [show algebraMap ℂ (E →L[ℂ] E) z - J = (z - μ) • 1 - N by
            dsimp [N]; rw [Algebra.algebraMap_eq_smul_one, sub_smul]; abel,
          sub_apply, smul_apply, one_apply_eq_self, Finset.smul_sum, map_sum,
          ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ ↦ show (z - μ) •
            ((z - μ)⁻¹ ^ (j + 1) • (N ^ j) w) - N ((z - μ)⁻¹ ^ (j + 1) • (N ^ j) w) =
            (z - μ)⁻¹ ^ j • (N ^ j) w - (z - μ)⁻¹ ^ (j + 1) • (N ^ (j + 1)) w by
            rw [smul_smul, pow_succ' (z - μ)⁻¹ j, ← mul_assoc, mul_inv_cancel₀ hzm, one_mul,
              map_smul, ← mul_apply_eq_comp, ← pow_succ' N j],
          Finset.sum_range_sub' fun j ↦ (z - μ)⁻¹ ^ j • (N ^ j) w]; simp [hw]
      have hS_eq : S = (Ring.inverse (1 - K z) * resolvent (halfLineJacobiℂ 1 0 1) z) w :=
        (ContinuousLinearMap.isUnit_iff_bijective.mp (spectrum.notMem_iff.mp hz_ns)).injective <|
          by rw [htel, ← mul_apply_eq_comp, resolvent_sub_factor a b c hzU, mul_assoc,
            ← mul_assoc (1 - K z), Ring.mul_inverse_cancel _ ((isUnit_perturbationFamily_iff
              a b c hzU).mpr hz_ns), one_mul, resolvent, Ring.mul_inverse_cancel _
              ((mem_compl_Icc_iff_mem_resolventSet z).mp hzU), one_apply_eq_self]
      have hsmul {F : Type} [AddCommGroup F] [Module ℂ F] {j : ℕ} (hj : j < m) (x : F) :
          (z - μ) ^ m • ((z - μ)⁻¹ ^ (j + 1) • x) = (z - μ) ^ (m - 1 - j) • x := by
        rw [smul_smul, inv_pow, ← pow_sub₀ _ hzm (by omega : j + 1 ≤ m),
          show m - (j + 1) = m - 1 - j by omega]
      have hpow_S : (z - μ) ^ m • S =
          ∑ j ∈ Finset.range m, (z - μ) ^ (m - 1 - j) • (N ^ j) w + (z - μ)⁻¹ • (N ^ m) w := by
        dsimp [S]; rw [Finset.sum_range_succ, smul_add, Finset.smul_sum]; congr 1
        · exact Finset.sum_congr rfl fun j hj ↦ hsmul (Finset.mem_range.mp hj) _
        · rw [smul_smul, inv_pow, pow_succ']; congr 1; field_simp [hzm]
      have hpow_R : (z - μ) ^ m • Ring.inverse (1 - K z) =
          ∑ k ∈ Finset.range m, (z - μ) ^ (m - 1 - k) • A k + (z - μ) ^ m • H z := by
        rw [sub_eq_iff_eq_add.mp (hEqH z ⟨hzW, hzμ⟩), add_comm, smul_add,
          PaperLib.ContinuousLinearMap.laurentPrincipalPart_apply, Finset.smul_sum]; congr 1
        exact Finset.sum_congr rfl fun k hk ↦ by
          simpa only [inv_pow] using hsmul (Finset.mem_range.mp hk) (A k)
      rw [hS_eq, mul_apply_eq_comp, ← smul_apply, hpow_R] at hpow_S
      dsimp [G]; rw [← eq_sub_of_add_eq' hpow_S.symm, smul_smul, mul_inv_cancel₀ hzm, one_smul]
    have hG0 : Tendsto (fun z ↦ (z - μ) • G z) (𝓝[≠] μ) (𝓝 0) := by
      rw [show (0 : E) = (μ - μ) • G μ by simp]; exact (hlin.smul hG_cont).continuousWithinAt
    exact tendsto_nhds_unique tendsto_const_nhds (hG0.congr' hEv)
  have hstab {k : ℕ} (hk : m ≤ k) :
      LinearMap.ker ((N ^ k).toLinearMap) ≤ LinearMap.ker ((N ^ m).toLinearMap) := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      intro v hv; have hw := h1 ((N ^ (k - m)) v) (by
        rw [← mul_apply_eq_comp, ← pow_add, show m + 1 + (k - m) = k + 1 by omega]; exact hv)
      rw [← mul_apply_eq_comp, ← pow_add, show m + (k - m) = k by omega] at hw; exact ih hw
  exact Submodule.finiteDimensional_of_le fun v hv ↦ by
    obtain ⟨k, _, hk⟩ := Module.End.mem_genEigenspace.mp hv
    rw [show J.toLinearMap - μ • 1 = N.toLinearMap from rfl,
      ← ContinuousLinearMap.toLinearMap_pow] at hk; rcases le_or_gt m k with hmk | hkm
    · exact hstab hmk hk
    · change (N ^ m) v = 0; rw [← Nat.sub_add_cancel hkm.le, pow_add, mul_apply_eq_comp,
        show (N ^ k) v = 0 from hk, map_zero]

/-- Isolation of points of $\sigma_{\mathrm{d}}(J_{a,b,c})$ in $\sigma(J_{a,b,c})$. -/
theorem isIsolated_mem_discreteSpectrum_halfLineJacobiℂ {a b c : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (ha : Tendsto (fun n ↦ a n) atTop (𝓝 1)) (hb : Tendsto (fun n ↦ b n) atTop (𝓝 0))
    (hc : Tendsto (fun n ↦ c n) atTop (𝓝 1))
    {μ : ℂ} (hμ : μ ∈ ContinuousLinearMap.discreteSpectrum ℂ (halfLineJacobiℂ a b c)) :
    ∃ r > 0, Metric.ball μ r ∩ spectrum ℂ (halfLineJacobiℂ a b c) = {μ} := by
  obtain ⟨_, _, _, _, _, W, hWo, hμW, hWU, hWd, _⟩ :=
    (discreteSpectrum_analytic_fredholm_branch ha hb hc).2 μ hμ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWo μ hμW
  refine ⟨r, hr, Set.ext fun z ↦ ⟨fun ⟨hzb, hzs⟩ ↦ Set.mem_singleton_iff.mp (hWd ▸ ⟨hball hzb,
      by rw [ContinuousLinearMap.mem_discreteSpectrum_iff,
        essentialSpectrum_halfLineJacobiℂ ha hb hc]; exact ⟨hzs, hWU (hball hzb)⟩⟩),
    fun h ↦ by cases Set.mem_singleton_iff.mp h; exact ⟨Metric.mem_ball_self hr,
      (ContinuousLinearMap.mem_discreteSpectrum_iff.mp hμ).1⟩⟩⟩

/-- Countability of $\sigma_{\mathrm{d}}(J_{a,b,c})$ under $a_n, c_n \to 1$ and $b_n \to 0$. -/
theorem countable_discreteSpectrum_halfLineJacobiℂ {a b c : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (ha : Tendsto (fun n ↦ a n) atTop (𝓝 1)) (hb : Tendsto (fun n ↦ b n) atTop (𝓝 0))
    (hc : Tendsto (fun n ↦ c n) atTop (𝓝 1)) :
    (ContinuousLinearMap.discreteSpectrum ℂ (halfLineJacobiℂ a b c)).Countable := by
  have : DiscreteTopology (ContinuousLinearMap.discreteSpectrum ℂ (halfLineJacobiℂ a b c)) :=
    (discreteSpectrum_analytic_fredholm_branch ha hb hc).1
  exact Set.countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)

/-! ### Section 4: Diagonal Similarity Invariance -/

/-- Invertible diagonal similarity $D_t$ on $\ell^2(\mathbb{N}; \mathbb{C})$. -/
def diagSimilarityCLE (t tInv : lp (fun _ : ℕ ↦ ℂ) ⊤) (ht : ∀ n, t n * tInv n = 1) :
    lp (fun _ : ℕ ↦ ℂ) 2 ≃L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  ContinuousLinearEquiv.equivOfInverse' (lp.diagonalCLM (p := 2) t) (lp.diagonalCLM (p := 2) tInv)
    (by rw [← lp.diagonalCLM_mul, show t * tInv = 1 by ext n; simp [lp.infty_coeFn_one, ht n],
      lp.diagonalCLM_one]) (by rw [← lp.diagonalCLM_mul, show tInv * t = 1 by
      ext n; simp [lp.infty_coeFn_one, mul_comm, ht n], lp.diagonalCLM_one])

/-- Definitional expansion of the forward map of `JacobiOperator.diagSimilarityCLE`. -/
lemma diagSimilarityCLE_def (t tInv : lp (fun _ : ℕ ↦ ℂ) ⊤) (ht : ∀ n, t n * tInv n = 1) :
    (diagSimilarityCLE t tInv ht).toContinuousLinearMap = lp.diagonalCLM (p := 2) t :=
  ContinuousLinearEquiv.toContinuousLinearMap_equivOfInverse' _ _ _ _

/-- Coordinatewise action of `diagSimilarityCLE`. -/
@[simp, grind =] lemma diagSimilarityCLE_apply (t tInv : lp (fun _ : ℕ ↦ ℂ) ⊤)
    (ht : ∀ n, t n * tInv n = 1) (ψ : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    diagSimilarityCLE t tInv ht ψ n = t n * ψ n := by
  rw [diagSimilarityCLE, ContinuousLinearEquiv.equivOfInverse'_apply, lp.diagonalCLM_apply]

/-- Coordinatewise action of `(diagSimilarityCLE t tInv ht).symm`. -/
@[simp, grind =] lemma diagSimilarityCLE_symm_apply (t tInv : lp (fun _ : ℕ ↦ ℂ) ⊤)
    (ht : ∀ n, t n * tInv n = 1) (ψ : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    (diagSimilarityCLE t tInv ht).symm ψ n = tInv n * ψ n := by
  rw [diagSimilarityCLE, ContinuousLinearEquiv.symm_equivOfInverse',
    ContinuousLinearEquiv.equivOfInverse'_apply, lp.diagonalCLM_apply]

/-- Diagonal similarity conjugation $D_t^{-1} J_{a,b,c} D_t = J_{a',b,c'}$. -/
theorem diagSimilarity_conj_halfLineJacobiℂ {a b c t tInv a' c' : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (ht : ∀ n, t n * tInv n = 1) (ha' : ∀ n, a' n = a n * (t n * tInv (n + 1)))
    (hc' : ∀ n, c' n = c n * (t (n + 1) * tInv n)) :
    (diagSimilarityCLE t tInv ht).symm.toContinuousLinearMap ∘L halfLineJacobiℂ a b c ∘L
      (diagSimilarityCLE t tInv ht).toContinuousLinearMap = halfLineJacobiℂ a' b c' := by
  ext ψ (_ | k)
  · simp [hc' 0]; linear_combination (b 0 * ψ 0) * ht 0
  · simp [ha' k, hc' (k + 1)]; linear_combination (b (k + 1) * ψ (k + 1)) * ht (k + 1)

/-- Existence of bounded transformed sequences $a', c'$ realizing $D_t^{-1} J_{a,b,c} D_t$. -/
theorem exists_diagSimilarity_conj_halfLineJacobiℂ (a b c t tInv : lp (fun _ : ℕ ↦ ℂ) ⊤)
    (ht : ∀ n, t n * tInv n = 1) : ∃ a' c' : lp (fun _ : ℕ ↦ ℂ) ⊤,
      (∀ n, a' n = a n * (t n * tInv (n + 1))) ∧ (∀ n, c' n = c n * (t (n + 1) * tInv n)) ∧
      (diagSimilarityCLE t tInv ht).symm.toContinuousLinearMap ∘L halfLineJacobiℂ a b c ∘L
        (diagSimilarityCLE t tInv ht).toContinuousLinearMap = halfLineJacobiℂ a' b c' := by
  have hmem (x y z : lp (fun _ : ℕ ↦ ℂ) ⊤) (f g : ℕ → ℕ) :
      Memℓp (fun n ↦ x n * (y (f n) * z (g n))) ⊤ := memℓp_infty ⟨‖x‖ * (‖y‖ * ‖z‖), by
    rintro _ ⟨n, rfl⟩; dsimp only; rw [norm_mul, norm_mul]
    have hnb (w : lp (fun _ : ℕ ↦ ℂ) ⊤) (k : ℕ) := lp.norm_apply_le_norm ENNReal.top_ne_zero w k
    exact mul_le_mul (hnb x n) (mul_le_mul (hnb y (f n)) (hnb z (g n)) (norm_nonneg _)
      (norm_nonneg _)) (by positivity) (norm_nonneg _)⟩
  exact ⟨⟨_, hmem a t tInv id (· + 1)⟩, ⟨_, hmem c t tInv (· + 1) id⟩, fun _ ↦ rfl, fun _ ↦ rfl,
    diagSimilarity_conj_halfLineJacobiℂ ht (fun _ ↦ rfl) (fun _ ↦ rfl)⟩

private lemma diagSimilarity_sub_conj {a b c t tInv a' c' : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (ht : ∀ n, t n * tInv n = 1) (ha' : ∀ n, a' n = a n * (t n * tInv (n + 1)))
    (hc' : ∀ n, c' n = c n * (t (n + 1) * tInv n)) (μ : ℂ) :
    halfLineJacobiℂ a' b c' - μ • (1 : _ →L[ℂ] _) =
      (diagSimilarityCLE t tInv ht).symm.toContinuousLinearMap ∘L
        (halfLineJacobiℂ a b c - μ • (1 : _ →L[ℂ] _)) ∘L
        (diagSimilarityCLE t tInv ht).toContinuousLinearMap := by
  rw [← @diagSimilarity_conj_halfLineJacobiℂ a b c t tInv a' c' ht ha' hc']; ext ψ; simp

/-- Diagonal similarity preserves the spectrum $\sigma(J_{a',b,c'}) = \sigma(J_{a,b,c})$. -/
theorem spectrum_halfLineJacobiℂ_eq_of_diagSimilarity {a b c t tInv a' c' : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (ht : ∀ n, t n * tInv n = 1) (ha' : ∀ n, a' n = a n * (t n * tInv (n + 1)))
    (hc' : ∀ n, c' n = c n * (t (n + 1) * tInv n)) :
    spectrum ℂ (halfLineJacobiℂ a' b c') = spectrum ℂ (halfLineJacobiℂ a b c) := by
  let e := diagSimilarityCLE t tInv ht; ext μ
  have hneg {T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} : IsUnit (-T) ↔ IsUnit T :=
    ⟨fun h ↦ neg_neg T ▸ h.neg, fun h ↦ h.neg⟩
  rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not, Algebra.algebraMap_eq_smul_one,
    ← neg_sub (halfLineJacobiℂ a' b c'), hneg, ← neg_sub (halfLineJacobiℂ a b c), hneg,
    diagSimilarity_sub_conj (b := b) ht ha' hc' μ, ContinuousLinearMap.isUnit_iff_bijective,
    ContinuousLinearMap.isUnit_iff_bijective]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe]
  rw [e.symm.bijective.of_comp_iff', e.bijective.of_comp_iff]

/-- Diagonal similarity preserves the Fredholm essential spectrum. -/
theorem essentialSpectrum_halfLineJacobiℂ_eq_of_diagSimilarity
    {a b c t tInv a' c' : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (ht : ∀ n, t n * tInv n = 1) (ha' : ∀ n, a' n = a n * (t n * tInv (n + 1)))
    (hc' : ∀ n, c' n = c n * (t (n + 1) * tInv n)) :
    ContinuousLinearMap.essentialSpectrum ℂ (halfLineJacobiℂ a' b c') =
      ContinuousLinearMap.essentialSpectrum ℂ (halfLineJacobiℂ a b c) := by
  let e := diagSimilarityCLE t tInv ht; ext μ
  rw [ContinuousLinearMap.mem_essentialSpectrum_iff,
    ContinuousLinearMap.mem_essentialSpectrum_iff, not_iff_not,
    diagSimilarity_sub_conj (b := b) ht ha' hc' μ]
  have hinv : halfLineJacobiℂ a b c - μ • (1 : _ →L[ℂ] _) = e.toContinuousLinearMap ∘L
      (e.symm.toContinuousLinearMap ∘L (halfLineJacobiℂ a b c - μ • (1 : _ →L[ℂ] _)) ∘L
        e.toContinuousLinearMap) ∘L e.symm.toContinuousLinearMap := by ext x; simp
  exact ⟨fun h ↦ hinv ▸ (h.comp_equiv e.symm).equiv_comp e,
    fun h ↦ (h.comp_equiv e).equiv_comp e.symm⟩

/-- Diagonal similarity preserves the discrete spectrum. -/
theorem discreteSpectrum_halfLineJacobiℂ_eq_of_diagSimilarity
    {a b c t tInv a' c' : lp (fun _ : ℕ ↦ ℂ) ⊤}
    (ht : ∀ n, t n * tInv n = 1) (ha' : ∀ n, a' n = a n * (t n * tInv (n + 1)))
    (hc' : ∀ n, c' n = c n * (t (n + 1) * tInv n)) :
    ContinuousLinearMap.discreteSpectrum ℂ (halfLineJacobiℂ a' b c') =
      ContinuousLinearMap.discreteSpectrum ℂ (halfLineJacobiℂ a b c) := by
  rw [ContinuousLinearMap.discreteSpectrum_def, ContinuousLinearMap.discreteSpectrum_def,
    spectrum_halfLineJacobiℂ_eq_of_diagSimilarity ht ha' hc',
    essentialSpectrum_halfLineJacobiℂ_eq_of_diagSimilarity ht ha' hc']

/-! ### Section 5: Non-Vacuity and Separation Witnesses -/

/-- The free complex half-line Laplacian `halfLineJacobiℂ 1 0 1` is nonzero. -/
theorem halfLineJacobiℂ_one_zero_one_ne_zero : halfLineJacobiℂ 1 0 1 ≠ 0 := fun h ↦ by
  simpa [lp.infty_coeFn_one] using congrArg (fun T ↦ T (lp.single 2 0 (1 : ℂ)) 1) h

/-- Rank-one boundary perturbation witness for $c_0 + c_0^{-1} \notin [-2, 2]$. -/
theorem discreteSpectrum_rankOnePerturbed_nonempty_of_one_lt_norm {c₀ : ℂ} (hc₀ : 1 < ‖c₀‖) :
    ∃ ψ : lp (fun _ : ℕ ↦ ℂ) 2, ψ ≠ 0 ∧
      halfLineJacobiℂ 1 (lp.single ⊤ 0 c₀) 1 ψ = (c₀ + c₀⁻¹) • ψ ∧ (c₀ + c₀⁻¹) ∈
        ContinuousLinearMap.discreteSpectrum ℂ (halfLineJacobiℂ 1 (lp.single ⊤ 0 c₀) 1) ∧
      (c₀ + c₀⁻¹) ∉ ((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) 2 := by
  let z := c₀⁻¹; have hz_ne : z ≠ 0 := inv_ne_zero (norm_pos_iff.mp (zero_lt_one.trans hc₀))
  have hz_lt : ‖z‖ < 1 := by simpa [z, norm_inv] using inv_lt_one_of_one_lt₀ hc₀
  let ψ : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun k : ℕ ↦ z ^ k, memℓp_gen (by
    simpa [norm_pow, pow_right_comm] using
      summable_geometric_of_lt_one (sq_nonneg ‖z‖) (by nlinarith [norm_nonneg z]))⟩
  have hψ_ne : ψ ≠ 0 := fun h ↦ by simpa [ψ] using congr($h 0)
  have heig : halfLineJacobiℂ 1 (lp.single ⊤ 0 c₀) 1 ψ = (c₀ + c₀⁻¹) • ψ := by
    ext (_ | k)
    · simpa [lp.infty_coeFn_one, ψ] using show z + c₀ = (c₀ + c₀⁻¹) * 1 by simp [z, add_comm]
    · simpa [lp.infty_coeFn_one, ψ] using show z ^ (k + 2) + z ^ k = (c₀ + c₀⁻¹) * z ^ (k + 1) by
        rw [show c₀ = z⁻¹ from (inv_inv c₀).symm]; field_simp [hz_ne]; ring
  have hnot_Icc : c₀ + c₀⁻¹ ∉ ((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) 2 := by
    rw [show c₀ + c₀⁻¹ = Complex.zhukovsky z by rw [Complex.zhukovsky_apply]; simp [z, add_comm]]
    exact Complex.zhukovsky_mem_compl_Icc_of_mem_ball ⟨by simpa using hz_lt, hz_ne⟩
  refine ⟨ψ, hψ_ne, heig, ?_, hnot_Icc⟩
  rw [ContinuousLinearMap.mem_discreteSpectrum_iff, essentialSpectrum_halfLineJacobiℂ
      (by simp [lp.infty_coeFn_one]) (tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ by
        rw [lp.single_apply_ne _ _ _ (by omega)]) (by simp [lp.infty_coeFn_one]),
    spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  refine ⟨fun hu ↦ hψ_ne ((ContinuousLinearMap.isUnit_iff_bijective.mp hu).injective
    (by rw [sub_apply, smul_apply, one_apply_eq_self, heig, sub_self, map_zero])), hnot_Icc⟩

/-- Real rank-one perturbation witness `b = lp.single ⊤ 0 3` with discrete eigenvalue `10 / 3`. -/
theorem discreteSpectrum_single_three_witness : (10 / 3 : ℂ) ∈
      ContinuousLinearMap.discreteSpectrum ℂ (halfLineJacobiℂ 1 (lp.single ⊤ 0 (3 : ℂ)) 1) ∧
    (10 / 3 : ℂ) ∉ ((↑) : ℝ → ℂ) '' Set.Icc (-2 : ℝ) 2 := by
  obtain ⟨_, _, _, hdisc, hnot⟩ :=
    discreteSpectrum_rankOnePerturbed_nonempty_of_one_lt_norm (by norm_num : (1 : ℝ) < ‖(3 : ℂ)‖)
  rw [show (3 : ℂ) + (3 : ℂ)⁻¹ = 10 / 3 by norm_num] at hdisc hnot; exact ⟨hdisc, hnot⟩

/-- Complex rank-one perturbation `b = lp.single ⊤ 0 (3 * I)` with eigenvalue `(8 / 3) * I`. -/
theorem not_isSelfAdjoint_single_three_mul_I_witness :
    ¬ IsSelfAdjoint (halfLineJacobiℂ 1 (lp.single ⊤ 0 (3 * Complex.I)) 1) ∧
      ((8 / 3 : ℂ) * Complex.I) ∈ ContinuousLinearMap.discreteSpectrum ℂ
        (halfLineJacobiℂ 1 (lp.single ⊤ 0 (3 * Complex.I)) 1) ∧
      ((8 / 3 : ℂ) * Complex.I) ∉ Set.range ((↑) : ℝ → ℂ) := by
  obtain ⟨_, _, _, hdisc, _⟩ := discreteSpectrum_rankOnePerturbed_nonempty_of_one_lt_norm
    (by rw [norm_mul, Complex.norm_I, mul_one]; norm_num : (1 : ℝ) < ‖3 * Complex.I‖)
  rw [show 3 * Complex.I + (3 * Complex.I)⁻¹ = (8 / 3 : ℂ) * Complex.I by
    rw [mul_inv, Complex.inv_I]; ring] at hdisc
  have hnot_real : (8 / 3 : ℂ) * Complex.I ∉ Set.range ((↑) : ℝ → ℂ) := fun ⟨r, hr⟩ ↦ by
    have := congrArg Complex.im hr; simp at this; norm_num at this
  exact ⟨fun hsa ↦ hnot_real (ContinuousLinearMap.discreteSpectrum_subset_ofReal hsa hdisc),
    hdisc, hnot_real⟩

end JacobiOperator

end
