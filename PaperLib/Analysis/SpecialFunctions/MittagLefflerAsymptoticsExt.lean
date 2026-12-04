module

public import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.SectorBounds
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Interior-Sector Residue Representation and Podlubny Asymptotic Bounds for $E_{\alpha, \beta}$

Establishes the residue-plus-Hankel contour representation and Podlubny-type global sectorial
bounds for the two-parameter Mittag-Leffler function $E_{\alpha, \beta}(z)$, complementing the
exterior-sector algebraic decay in `PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial`.

For $\alpha > 0$, $\varphi \in (\pi / 2, \pi)$ with $\alpha \varphi < \pi$, and $z \in \mathbb{C}$
satisfying $\|z\| > 1$ and $|\arg z| < \alpha \varphi$, expanding the Mittag-Leffler series via
Hankel's reciprocal Gamma representation on the shifted contour $H(R, \varphi)$ with
$R = \alpha^{-1} \log \|z\| + 1$ avoids the pole $w_0 = \alpha^{-1} \log z$ of
$w \mapsto \exp(\mathrm{e}^w + (1 + \alpha - \beta) w) / (\mathrm{e}^{\alpha w} - z)$. Shifting
the contour back to $H(0, \varphi)$ across the rectangle $[0, R] \times [-\varphi, \varphi]$ via
Cauchy's residue theorem extracts the simple-pole residue
$\alpha^{-1} z^{(1 - \beta)/\alpha} \exp(z^{1/\alpha})$ plus the remaining $H(0, \varphi)$ contour
integral. Combining this representation with compactness on $\|z\| \le 2$ and uniform angular
separation along the rays of $H(0, \varphi)$ yields the interior-sector bound
$\|E_{\alpha, \beta}(z)\| \le M_1 (1 + \|z\|)^{(1 - \mathrm{Re}\,\beta)/\alpha}
\exp(\mathrm{Re}(z^{1/\alpha})) + M_2 / (1 + \|z\|)$ for $|\arg z| \le \mu$, and combining with
the exterior-sector bound yields Podlubny's two-sector asymptotic estimate on all of $\mathbb{C}$.

## Main declarations

- `Complex.mittagLeffler_eq_residue_add_hankelLogPolarIntegral`: interior-sector residue-plus-Hankel
  decomposition of $E_{\alpha, \beta}(z)$ for $\|z\| > 1$ and $|\arg z| < \alpha \varphi$.
- `Complex.exists_norm_mittagLeffler_le_exp_add_div_one_add`: uniform interior-sector asymptotic
  bound on $|\arg z| \le \mu$ for $\alpha > 0$, $\beta \in \mathbb{C}$, and
  $\pi \alpha / 2 < \mu < \min(\pi, \pi \alpha)$.
- `Complex.exists_podlubny_mittagLeffler_bounds`: combined two-sector Podlubny bounds on
  $|\arg z| \le \mu$ and $|\arg z| \ge \mu$ for real $\beta \in \mathbb{R}$.
- `Complex.hankelLogPolarIntegral_mittagLeffler_one_one_eq_zero`,
  `Complex.norm_mittagLeffler_one_one_le`, `Complex.norm_mittagLeffler_one_two_le`,
  `Complex.not_exists_norm_mittagLeffler_one_one_le_div_one_add`: explicit $\alpha = 1$ witnesses
  and necessity of the exponential growth term in the interior sector.
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Complex

/-! ### Super-Exponential Ray Integrability and Angular Separation Along $H(a, \varphi)$ -/

private lemma norm_exp_exp_add_mul (c : ℂ) (u θ : ℝ) :
    ‖Complex.exp (Complex.exp ((u : ℂ) + (θ : ℂ) * I) + c * ((u : ℂ) + (θ : ℂ) * I))‖ =
      Real.exp (Real.exp u * Real.cos θ + c.re * u - c.im * θ) := by
  have hre : (Complex.exp ((u : ℂ) + (θ : ℂ) * I)).re = Real.exp u * Real.cos θ := by
    rw [Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
    ring
  rw [Complex.norm_exp, Complex.add_re, hre, Complex.mul_re]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  ring_nf

private lemma integrableOn_hankel_ray {φ : ℝ} (hφ₁ : π / 2 < φ) (hφ₂ : φ < π)
    (a : ℝ) (c : ℂ) (σ : ℝ) (hσ : σ = φ ∨ σ = -φ) :
    IntegrableOn (fun u : ℝ ↦
      Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * I) + c * ((u : ℂ) + (σ : ℂ) * I)))
      (Set.Ioi a) := by
  have hcos : Real.cos σ = Real.cos φ := by rcases hσ with rfl | rfl <;> simp
  have hκ : Real.cos φ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hφ₁ (by linarith)
  have hzero : Tendsto (fun u : ℝ ↦ (c.re + 1) * (u / Real.exp u)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c.re + 1)).mul
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 |>.congr fun u ↦ by
        simp [Real.exp_neg, div_eq_mul_inv])
  have hbot : Tendsto (fun u : ℝ ↦ Real.cos φ * Real.exp u + (c.re + 1) * u) atTop atBot := by
    refine (Tendsto.atTop_mul_neg hκ Real.tendsto_exp_atTop
      (by simpa using tendsto_const_nhds.add hzero)).congr fun u ↦ ?_
    have hexp : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    field_simp [hexp]
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hbot.eventually_le_atBot 0)
  let b : ℝ := max a R
  have hdom : IntegrableOn (fun u : ℝ ↦
      Real.exp (-c.im * σ) * Real.exp (Real.cos φ * Real.exp u + c.re * u)) (Set.Ioi a) := by
    have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (Real.cos φ * Real.exp u + c.re * u))
        (Set.Ioc a b) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun u : ℝ ↦ Real.exp (Real.cos φ * Real.exp u + c.re * u))
        (Set.Ioi b) := by
      refine (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) b).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, neg_one_mul]
      exact Real.exp_le_exp.mpr (by linarith [hR u (le_trans (le_max_right a R) hu.le)])
    rw [(Set.Ioc_union_Ioi_eq_Ioi (le_max_left a R)).symm]
    exact (h1.union h2).const_mul (Real.exp (-c.im * σ))
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [norm_exp_exp_add_mul, hcos, ← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

private lemma integrableOn_hankel_neg_ray {φ : ℝ} (hφ₁ : π / 2 < φ) (hφ₂ : φ < π)
    (a : ℝ) (c : ℂ) :
    IntegrableOn (fun u : ℝ ↦
      Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) + c * ((u : ℂ) - (φ : ℂ) * I)))
      (Set.Ioi a) := by
  refine (integrableOn_hankel_ray hφ₁ hφ₂ a c (-φ) (Or.inr rfl)).congr_fun (fun u _ ↦ ?_)
    measurableSet_Ioi
  simp [sub_eq_add_neg]

private lemma cos_min_ray_gap_lt_one {ψ μ : ℝ} (hμ0 : 0 ≤ μ) (hμψ : μ < ψ) (hψπ : ψ < π) :
    Real.cos (min (ψ - μ) (2 * π - (ψ + μ))) < 1 := by
  let η : ℝ := min (ψ - μ) (2 * π - (ψ + μ))
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hηπ : η < π := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  calc Real.cos η < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hη0.le, hηπ.le⟩ hη0
    _ = 1 := Real.cos_zero

private lemma cos_sub_le_of_abs_le_of_eq_pm {ψ μ γ σ : ℝ}
    (hμ0 : 0 ≤ μ) (hμψ : μ < ψ) (hψπ : ψ < π) (hγ : |γ| ≤ μ) (hσ : σ = ψ ∨ σ = -ψ) :
    Real.cos (γ - σ) ≤ Real.cos (min (ψ - μ) (2 * π - (ψ + μ))) := by
  let η : ℝ := min (ψ - μ) (2 * π - (ψ + μ))
  have hη0 : 0 ≤ η := le_min (by linarith) (by linarith)
  have hψ_pos : 0 < ψ := by linarith
  have hσ_abs : |σ| = ψ := by rcases hσ with rfl | rfl <;> simp [abs_of_pos hψ_pos]
  have hlo : ψ - μ ≤ |γ - σ| := by
    have h1 := abs_sub_abs_le_abs_sub σ γ
    rw [abs_sub_comm, hσ_abs] at h1
    linarith
  have hhi : |γ - σ| ≤ ψ + μ := by
    calc |γ - σ| ≤ |γ| + |σ| := abs_sub γ σ
      _ ≤ μ + ψ := by rw [hσ_abs]; linarith
      _ = ψ + μ := add_comm _ _
  rw [← Real.cos_abs (γ - σ)]
  rcases le_or_gt |γ - σ| π with hle | hgt
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hη0 hle ((min_le_left _ _).trans hlo)
  · rw [← Real.cos_two_pi_sub |γ - σ|]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hη0 (by linarith)
      ((min_le_right _ _).trans (by linarith))

private lemma norm_exp_alpha_ray_sub_ge {α φ μ : ℝ} {z : ℂ}
    (hα : 0 < α) (hμ0 : 0 ≤ μ) (hμαφ : μ < α * φ) (hαφπ : α * φ < π) (hz : |z.arg| ≤ μ)
    {u σ : ℝ} (hu : 0 ≤ u) (hσ : σ = φ ∨ σ = -φ) :
    ((1 - Real.cos (min (α * φ - μ) (2 * π - (α * φ + μ)))) / 2) * (1 + ‖z‖) ≤
      ‖Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - z‖ := by
  let η : ℝ := min (α * φ - μ) (2 * π - (α * φ + μ))
  let c : ℝ := (1 - Real.cos η) / 2
  let t : ℝ := Real.exp (α * u)
  let θ : ℝ := α * σ
  let s : ℂ := -z * Complex.exp (-(θ : ℂ) * I)
  have hθ_pm : θ = α * φ ∨ θ = -(α * φ) := by
    rcases hσ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by dsimp only [θ]; ring)
  have hexp : Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) =
      (t : ℂ) * Complex.exp ((θ : ℂ) * I) := by
    dsimp only [t, θ]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hnorm_s : ‖s‖ = ‖z‖ := by
    dsimp only [s]
    rw [norm_mul, norm_neg, show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm_eq : ‖(t : ℂ) * Complex.exp ((θ : ℂ) * I) - z‖ = ‖s + (t : ℂ)‖ := by
    have hfac : (t : ℂ) * Complex.exp ((θ : ℂ) * I) - z =
        Complex.exp ((θ : ℂ) * I) * (s + (t : ℂ)) := by
      dsimp only [s]
      have hmul : Complex.exp ((θ : ℂ) * I) * Complex.exp (-(θ : ℂ) * I) = 1 := by
        rw [← Complex.exp_add]; simp
      calc (t : ℂ) * Complex.exp ((θ : ℂ) * I) - z
          = (t : ℂ) * Complex.exp ((θ : ℂ) * I) -
              z * (Complex.exp ((θ : ℂ) * I) * Complex.exp (-(θ : ℂ) * I)) := by rw [hmul, mul_one]
        _ = _ := by ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hs_re : (2 * c - 1) * ‖s‖ ≤ s.re := by
    rw [hnorm_s]
    have hre_s : s.re = -‖z‖ * Real.cos (z.arg - θ) := by
      dsimp only [s]
      rw [show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.cos_neg, Real.sin_neg, ← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z,
        Real.cos_sub]
      ring
    rw [hre_s, show 2 * c - 1 = -Real.cos η by dsimp only [c]; ring]
    have hcos := cos_sub_le_of_abs_le_of_eq_pm hμ0 hμαφ hαφπ hz hθ_pm
    nlinarith [norm_nonneg z]
  have hbd : c * (‖z‖ + t) ≤ ‖s + (t : ℂ)‖ := by
    rw [← hnorm_s]
    exact Complex.mul_norm_add_le_norm_add_ofReal
      (by dsimp only [c]; linarith [Real.cos_le_one η])
      (by dsimp only [c]; linarith [Real.neg_one_le_cos η])
      (Real.exp_pos (α * u)).le hs_re
  have ht_ge : 1 ≤ t := Real.one_le_exp (mul_nonneg hα.le hu)
  have hc_nn : 0 ≤ c := by dsimp only [c]; linarith [Real.cos_le_one η]
  rw [hexp, hnorm_eq]
  exact (mul_le_mul_of_nonneg_left (by linarith) hc_nn).trans hbd

/-! ### Shifted Hankel Representation on $\|z\| < \mathrm{e}^{\alpha R}$ -/

private lemma ml_term_tsum_eq_of_re_ge {α R : ℝ} (hα : 0 < α) (β z w : ℂ)
    (hw : R ≤ w.re) (hz : ‖z‖ < Real.exp (α * R)) :
    (∑' n : ℕ, z ^ n * Complex.exp (Complex.exp w + (1 - ((α : ℂ) * n + β)) * w)) =
      Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w) /
        (Complex.exp ((α : ℂ) * w) - z) := by
  let q : ℂ := z * Complex.exp (-((α : ℂ) * w))
  have hq : ‖q‖ < 1 := by
    dsimp only [q]; rw [norm_mul, Complex.norm_exp]
    have hre : (-((α : ℂ) * w)).re = -(α * w.re) := by simp [Complex.mul_re]
    rw [hre, Real.exp_neg]
    have hle : Real.exp (α * R) ≤ Real.exp (α * w.re) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hα.le)
    rw [← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact lt_of_lt_of_le hz hle
  have hterm : ∀ n : ℕ,
      z ^ n * Complex.exp (Complex.exp w + (1 - ((α : ℂ) * n + β)) * w) =
        Complex.exp (Complex.exp w + (1 - β) * w) * q ^ n := by
    intro n; dsimp only [q]
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hr : Complex.exp (Complex.exp w + (1 - β) * w) *
        (z ^ n * Complex.exp (n * -((α : ℂ) * w))) =
        z ^ n * (Complex.exp (Complex.exp w + (1 - β) * w) *
          Complex.exp (n * -((α : ℂ) * w))) := by ring
    rw [hr, ← Complex.exp_add]; congr 2; ring
  simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hq]
  have h1q : 1 - q = (Complex.exp ((α : ℂ) * w) - z) * Complex.exp (-((α : ℂ) * w)) := by
    dsimp only [q]; rw [sub_mul, ← Complex.exp_add]; simp
  have hnum : Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w) =
      Complex.exp (Complex.exp w + (1 - β) * w) * Complex.exp ((α : ℂ) * w) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h1q, hnum, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, neg_neg]
  ring

private lemma tsum_integral_ml_piece_of_re_ge {s : Set ℝ} (hs : MeasurableSet s)
    {γ : ℝ → ℂ} (hγ_cont : Continuous γ) {α R : ℝ} (hα : 0 < α)
    (hγ_re : ∀ t ∈ s, R ≤ (γ t).re) (β z : ℂ) (hz : ‖z‖ < Real.exp (α * R))
    (hbase : IntegrableOn (fun t : ℝ ↦
      Complex.exp (Complex.exp (γ t) + (1 - β) * γ t)) s) :
    (Summable fun n : ℕ ↦ z ^ n * ∫ t in s,
      Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)) ∧
    (∑' n : ℕ, z ^ n * ∫ t in s,
      Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)) =
      ∫ t in s, Complex.exp (Complex.exp (γ t) + (1 + (α : ℂ) - β) * γ t) /
        (Complex.exp ((α : ℂ) * γ t) - z) := by
  let base : ℝ → ℂ := fun t ↦ Complex.exp (Complex.exp (γ t) + (1 - β) * γ t)
  let g : ℕ → ℝ → ℂ := fun n t ↦ z ^ n *
    Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)
  let r : ℝ := ‖z‖ * Real.exp (-(α * R))
  have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  have hr_lt : r < 1 := by
    dsimp only [r]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact hz
  have hterm_norm : ∀ n : ℕ, ∀ t ∈ s,
      ‖Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)‖ ≤
        Real.exp (-(α * R)) ^ n * ‖base t‖ := by
    intro n t ht
    have hfac : Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t) =
        base t * Complex.exp (-((α : ℂ) * n * γ t)) := by
      dsimp only [base]; rw [← Complex.exp_add]; congr 1; ring
    rw [hfac, norm_mul, Complex.norm_exp (-((α : ℂ) * n * γ t)), mul_comm]
    have hre : (-((α : ℂ) * (n : ℂ) * γ t)).re = -(α * (n : ℝ) * (γ t).re) := by
      simp [Complex.mul_re]
    rw [hre, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have hle : α * (n : ℝ) * R ≤ α * (n : ℝ) * (γ t).re :=
      mul_le_mul_of_nonneg_left (hγ_re t ht) (mul_nonneg hα.le (Nat.cast_nonneg n))
    linarith
  have hpiece_int : ∀ n : ℕ, IntegrableOn (fun t : ℝ ↦
      Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)) s := by
    intro n
    refine (hbase.norm.const_mul (Real.exp (-(α * R)) ^ n)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem hs] with t ht
    exact hterm_norm n t ht
  have hsum_r : Summable fun n : ℕ ↦ r ^ n := summable_geometric_of_lt_one hr_nn hr_lt
  have hsum : Summable fun n : ℕ ↦ z ^ n * ∫ t in s,
      Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ r ^ n * ∫ t in s, ‖base t‖)
      (hsum_r.mul_right _) fun n ↦ ?_
    rw [norm_mul, norm_pow]
    have hint_le : ‖∫ t in s, Complex.exp (Complex.exp (γ t) +
        (1 - ((α : ℂ) * n + β)) * γ t)‖ ≤
        Real.exp (-(α * R)) ^ n * ∫ t in s, ‖base t‖ := by
      rw [← integral_const_mul]
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on (hpiece_int n).norm (hbase.norm.const_mul _) hs fun t ht ↦
          hterm_norm n t ht)
    calc ‖z‖ ^ n * ‖∫ t in s, Complex.exp (Complex.exp (γ t) +
            (1 - ((α : ℂ) * n + β)) * γ t)‖
        ≤ ‖z‖ ^ n * (Real.exp (-(α * R)) ^ n * ∫ t in s, ‖base t‖) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = r ^ n * ∫ t in s, ‖base t‖ := by dsimp only [r]; rw [mul_pow, mul_assoc]
  refine ⟨hsum, ?_⟩
  have hlintegral_sum : (∑' n : ℕ, ∫⁻ t in s, ‖g n t‖ₑ) ≠ ⊤ := by
    have hle : (∑' n : ℕ, ∫⁻ t in s, ‖g n t‖ₑ) ≤
        ENNReal.ofReal (∑' n : ℕ, r ^ n) * ∫⁻ t in s, ‖base t‖ₑ := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_r, ← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun n ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hs] with t ht
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [g]; rw [norm_mul, norm_pow]
      calc ‖z‖ ^ n * ‖Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)‖
          ≤ ‖z‖ ^ n * (Real.exp (-(α * R)) ^ n * ‖base t‖) :=
            mul_le_mul_of_nonneg_left (hterm_norm n t ht) (by positivity)
        _ = r ^ n * ‖base t‖ := by dsimp only [r]; rw [mul_pow, mul_assoc]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbase.2.ne) hle
  have htsum := MeasureTheory.integral_tsum (μ := volume.restrict s) (f := g)
    (fun n ↦ Continuous.aestronglyMeasurable (by fun_prop)) hlintegral_sum
  have hlhs : (∑' n : ℕ, z ^ n * ∫ t in s,
      Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + β)) * γ t)) =
      ∑' n : ℕ, ∫ t in s, g n t := by
    congr 1; ext n; rw [← integral_const_mul]
  rw [hlhs, ← htsum]
  exact setIntegral_congr_fun hs fun t ht ↦
    ml_term_tsum_eq_of_re_ge hα β z (γ t) (hγ_re t ht) hz

private lemma mittagLeffler_eq_hankel_of_norm_lt_exp {α φ R : ℝ} (hα : 0 < α)
    (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) (β z : ℂ) (hz : ‖z‖ < Real.exp (α * R)) :
    mittagLeffler (α : ℂ) β z = (2 * (π : ℂ) * I)⁻¹ *
      hankelLogPolarIntegral R φ (fun w ↦
        Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w) /
          (Complex.exp ((α : ℂ) * w) - z)) := by
  have hml : mittagLeffler (α : ℂ) β z =
      (2 * (π : ℂ) * I)⁻¹ * ∑' n : ℕ,
        z ^ n * hankelLogPolarIntegral R φ
          (fun w ↦ Complex.exp (Complex.exp w + (1 - ((α : ℂ) * n + β)) * w)) := by
    rw [mittagLeffler_def, ← tsum_mul_left]
    congr 1; ext n
    rw [div_eq_mul_inv, inv_Gamma_eq_hankelLogPolarIntegral R hφ₁ hφ₂ ((α : ℂ) * n + β)]
    ring
  rw [hml]; congr 1
  have hpos := tsum_integral_ml_piece_of_re_ge (s := Set.Ioi R) measurableSet_Ioi
    (γ := fun u : ℝ ↦ (u : ℂ) + (φ : ℂ) * I) (by fun_prop) hα
    (fun u hu ↦ by simpa using hu.le) β z hz
    (integrableOn_hankel_ray hφ₁ hφ₂ R (1 - β) φ (Or.inl rfl))
  have hneg := tsum_integral_ml_piece_of_re_ge (s := Set.Ioi R) measurableSet_Ioi
    (γ := fun u : ℝ ↦ (u : ℂ) - (φ : ℂ) * I) (by fun_prop) hα
    (fun u hu ↦ by simpa using hu.le) β z hz
    (integrableOn_hankel_neg_ray hφ₁ hφ₂ R (1 - β))
  have harc := tsum_integral_ml_piece_of_re_ge (s := Set.Ioc (-φ) φ) measurableSet_Ioc
    (γ := fun θ : ℝ ↦ (R : ℂ) + (θ : ℂ) * I) (by fun_prop) hα
    (fun _ _ ↦ by simp) β z hz
    ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hle : -φ ≤ φ := by linarith [Real.pi_pos]
  have hterm_split : ∀ n : ℕ,
      z ^ n * hankelLogPolarIntegral R φ
        (fun w ↦ Complex.exp (Complex.exp w + (1 - ((α : ℂ) * n + β)) * w)) =
      (z ^ n * ∫ u in Set.Ioi R,
        Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) +
          (1 - ((α : ℂ) * n + β)) * ((u : ℂ) + (φ : ℂ) * I))) -
      (z ^ n * ∫ u in Set.Ioi R,
        Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) +
          (1 - ((α : ℂ) * n + β)) * ((u : ℂ) - (φ : ℂ) * I))) +
      I * (z ^ n * ∫ θ in Set.Ioc (-φ) φ,
        Complex.exp (Complex.exp ((R : ℂ) + (θ : ℂ) * I) +
          (1 - ((α : ℂ) * n + β)) * ((R : ℂ) + (θ : ℂ) * I))) := by
    intro n; rw [hankelLogPolarIntegral_def, intervalIntegral.integral_of_le hle]; ring
  simp_rw [hterm_split]
  rw [(hpos.1.sub hneg.1).tsum_add (harc.1.mul_left I), hpos.1.tsum_sub hneg.1, tsum_mul_left,
    hpos.2, hneg.2, harc.2, hankelLogPolarIntegral_def, intervalIntegral.integral_of_le hle]

/-! ### Simple-Pole Residue Extraction on the Interior Sector -/

private lemma exp_alpha_mul_eq_iff_in_strip {α φ' : ℝ} (hα : 0 < α) (hαφ' : α * φ' < π)
    {z : ℂ} (hz0 : z ≠ 0) (hz_arg : |z.arg| < π) {w : ℂ} (hw_im : |w.im| < φ') :
    Complex.exp ((α : ℂ) * w) = z ↔ w = (α : ℂ)⁻¹ * Complex.log z := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  constructor
  · intro heq
    rw [← Complex.exp_log hz0, Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨k, hk⟩ := heq
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.add_im, Complex.log_im, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero] at him
    have hk_bound : |2 * π * (k : ℝ)| < 2 * π := by
      have h1 : |α * w.im| < π := by
        rw [abs_mul, abs_of_pos hα]
        exact lt_trans (mul_lt_mul_of_pos_left hw_im hα) hαφ'
      have h2 : 2 * π * (k : ℝ) = α * w.im - z.arg := by linarith
      rw [h2]
      calc |α * w.im - z.arg| ≤ |α * w.im| + |z.arg| := abs_sub _ _
        _ < π + π := add_lt_add h1 hz_arg
        _ = 2 * π := by ring
    have hk_abs : |(k : ℝ)| < 1 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hk_bound
      nlinarith [Real.pi_pos]
    have hk0 : k = 0 := by
      have hlt : |k| < 1 := by exact_mod_cast hk_abs
      rcases abs_lt.mp hlt with ⟨_, _⟩
      omega
    subst hk0
    simp only [Int.cast_zero, zero_mul, add_zero] at hk
    calc w = (α : ℂ)⁻¹ * ((α : ℂ) * w) := by rw [← mul_assoc, inv_mul_cancel₀ hαc, one_mul]
      _ = (α : ℂ)⁻¹ * Complex.log z := by rw [hk]
  · intro hw
    rw [hw, mul_inv_cancel_left₀ hαc, Complex.exp_log hz0]

private lemma residue_ml_hankel_integrand {α : ℝ} (hα : 0 < α) (β : ℂ) {z : ℂ} (hz0 : z ≠ 0) :
    TauCeti.Contour.residue
      (fun w : ℂ ↦ Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w) /
        (Complex.exp ((α : ℂ) * w) - z))
      ((α : ℂ)⁻¹ * Complex.log z) =
    (α : ℂ)⁻¹ * z ^ ((1 - β) / (α : ℂ)) * Complex.exp (z ^ ((1 / α : ℝ) : ℂ)) := by
  let w₀ : ℂ := (α : ℂ)⁻¹ * Complex.log z
  let g : ℂ → ℂ := fun w ↦ Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w)
  let h : ℂ → ℂ := fun w ↦ Complex.exp ((α : ℂ) * w) - z
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hg_an : AnalyticAt ℂ g w₀ := by dsimp only [g]; fun_prop
  have hh_an : AnalyticAt ℂ h w₀ := by dsimp only [h]; fun_prop
  have hexp_w₀ : Complex.exp ((α : ℂ) * w₀) = z := by
    dsimp only [w₀]; rw [mul_inv_cancel_left₀ hαc, Complex.exp_log hz0]
  have hh0 : h w₀ = 0 := by dsimp only [h]; rw [hexp_w₀, sub_self]
  have hh_deriv : HasDerivAt h ((α : ℂ) * z) w₀ := by
    have hd1 : HasDerivAt (fun w : ℂ ↦ (α : ℂ) * w) (α : ℂ) w₀ := by
      simpa using (hasDerivAt_id w₀).const_mul (α : ℂ)
    have hd2 := (hd1.cexp.sub_const z)
    refine hd2.congr_deriv ?_
    rw [hexp_w₀, mul_comm]
  have hh'_ne : deriv h w₀ ≠ 0 := by
    rw [hh_deriv.deriv]; exact mul_ne_zero hαc hz0
  change TauCeti.Contour.residue (fun w ↦ g w / h w) w₀ = _
  rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg_an hh_an hh0 hh'_ne, hh_deriv.deriv]
  have hexp1 : Complex.exp w₀ = z ^ ((1 / α : ℝ) : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero hz0]
    dsimp only [w₀]; congr 1; push_cast; ring
  have hexp2 : Complex.exp ((1 + (α : ℂ) - β) * w₀) = z ^ ((1 - β) / (α : ℂ)) * z := by
    have hadd : (1 + (α : ℂ) - β) * w₀ = Complex.log z * ((1 - β) / (α : ℂ)) + Complex.log z := by
      dsimp only [w₀]; field_simp [hαc]; ring
    rw [hadd, Complex.exp_add, Complex.cpow_def_of_ne_zero hz0, Complex.exp_log hz0]
  have hgw₀ : g w₀ = Complex.exp (z ^ ((1 / α : ℝ) : ℂ)) * (z ^ ((1 - β) / (α : ℂ)) * z) := by
    dsimp only [g]; rw [Complex.exp_add, hexp1, hexp2]
  rw [hgw₀]
  field_simp [hαc, hz0]

private lemma integrableOn_ml_hankel_ray {α φ : ℝ} (hα : 0 < α)
    (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) (hαφ : α * φ < π) (β : ℂ) {z : ℂ}
    (hz_arg : |Complex.arg z| < α * φ) {σ : ℝ} (hσ : σ = φ ∨ σ = -φ) :
    IntegrableOn (fun u : ℝ ↦
      Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * I) +
        (1 + (α : ℂ) - β) * ((u : ℂ) + (σ : ℂ) * I)) /
        (Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - z)) (Set.Ioi (0 : ℝ)) := by
  let c : ℝ := (1 - Real.cos (min (α * φ - |z.arg|) (2 * π - (α * φ + |z.arg|)))) / 2
  have hc : 0 < c := by
    dsimp only [c]
    linarith [cos_min_ray_gap_lt_one (abs_nonneg z.arg) hz_arg hαφ]
  have hlb_c : ∀ u ∈ Set.Ioi (0 : ℝ),
      c ≤ ‖Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - z‖ := by
    intro u hu
    have hlb := norm_exp_alpha_ray_sub_ge hα (abs_nonneg z.arg) hz_arg hαφ le_rfl hu.le hσ
    change c * (1 + ‖z‖) ≤ _ at hlb
    have hc_le : c ≤ c * (1 + ‖z‖) := by nlinarith [norm_nonneg z]
    exact hc_le.trans hlb
  have hcont : ContinuousOn (fun u : ℝ ↦
      Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * I) +
        (1 + (α : ℂ) - β) * ((u : ℂ) + (σ : ℂ) * I)) /
        (Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - z)) (Set.Ioi (0 : ℝ)) :=
    ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun u hu ↦
        norm_pos_iff.mp (lt_of_lt_of_le hc (hlb_c u hu))
  have hnum_int := (integrableOn_hankel_ray hφ₁ hφ₂ 0 (1 + (α : ℂ) - β) σ hσ).norm
  refine (hnum_int.div_const c).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hc (hlb_c u hu)

/-- **Interior-sector residue-plus-Hankel representation of $E_{\alpha, \beta}(z)$**: for
$\alpha > 0$, $\varphi \in (\pi / 2, \pi)$ with $\alpha \varphi < \pi$, $\beta \in \mathbb{C}$, and
every $z \in \mathbb{C}$ satisfying $\|z\| > 1$ and $|\arg z| < \alpha \varphi$,
$$E_{\alpha, \beta}(z) = \frac{1}{\alpha}\,z^{(1 - \beta) / \alpha}
  \exp\!\bigl(z^{1 / \alpha}\bigr) + \frac{1}{2\pi\mathrm{i}} \int_{H(0, \varphi)}
  \frac{\exp\!\bigl(\mathrm{e}^w + (1 + \alpha - \beta) w\bigr)}{\mathrm{e}^{\alpha w} - z}\,
  \mathrm{d}w.$$ -/
theorem mittagLeffler_eq_residue_add_hankelLogPolarIntegral
    {α φ : ℝ} (hα : 0 < α) (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) (hαφ : α * φ < π)
    (β : ℂ) {z : ℂ} (hz_norm : 1 < ‖z‖) (hz_arg : |Complex.arg z| < α * φ) :
    mittagLeffler (α : ℂ) β z =
      (α : ℂ)⁻¹ * z ^ ((1 - β) / (α : ℂ)) * Complex.exp (z ^ ((1 / α : ℝ) : ℂ)) +
      (2 * (π : ℂ) * I)⁻¹ * hankelLogPolarIntegral 0 φ (fun w ↦
        Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w) /
          (Complex.exp ((α : ℂ) * w) - z)) := by
  let F : ℂ → ℂ := fun w ↦
    Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w) / (Complex.exp ((α : ℂ) * w) - z)
  have hz_pos : 0 < ‖z‖ := lt_trans zero_lt_one hz_norm
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hlog_pos : 0 < Real.log ‖z‖ := Real.log_pos hz_norm
  let R : ℝ := α⁻¹ * Real.log ‖z‖ + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hz_lt_expR : ‖z‖ < Real.exp (α * R) := by
    have h1 : α * R = Real.log ‖z‖ + α := by dsimp only [R]; field_simp [hα.ne']
    rw [h1]
    calc ‖z‖ = Real.exp (Real.log ‖z‖) := (Real.exp_log hz_pos).symm
      _ < Real.exp (Real.log ‖z‖ + α) := Real.exp_lt_exp.mpr (by linarith)
  have hmlR : mittagLeffler (α : ℂ) β z = (2 * (π : ℂ) * I)⁻¹ * hankelLogPolarIntegral R φ F :=
    mittagLeffler_eq_hankel_of_norm_lt_exp hα hφ₁ hφ₂ β z hz_lt_expR
  let w₀ : ℂ := (α : ℂ)⁻¹ * Complex.log z
  let φ' : ℝ := (φ + π / α) / 2
  have hφ_lt_pi_div : φ < π / α := (lt_div_iff₀ hα).mpr (by linarith)
  have hφ_lt_φ' : φ < φ' := by dsimp only [φ']; linarith
  have hαφ' : α * φ' < π := by
    have h1 : φ' < π / α := by dsimp only [φ']; linarith
    rwa [lt_div_iff₀ hα, mul_comm] at h1
  let z_r : ℂ := ⟨0, -φ⟩
  let w_r : ℂ := ⟨R, φ⟩
  let U : Set ℂ := Set.Ioo (-1 : ℝ) (R + 1) ×ℂ Set.Ioo (-φ') φ'
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hRU : Complex.Rectangle z_r w_r ⊆ U := by
    intro w hw
    rw [Complex.Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le hR_pos.le,
      Set.uIcc_of_le (by linarith [Real.pi_pos] : -φ ≤ φ)] at hw
    exact ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
      ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩
  have hw₀_re : w₀.re = α⁻¹ * Real.log ‖z‖ := by
    dsimp only [w₀]; rw [show (α : ℂ)⁻¹ = ((α⁻¹ : ℝ) : ℂ) by simp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.log_re]
  have hw₀_im : w₀.im = α⁻¹ * z.arg := by
    dsimp only [w₀]; rw [show (α : ℂ)⁻¹ = ((α⁻¹ : ℝ) : ℂ) by simp, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.log_im]
  have hw₀_mem_open : w₀ ∈ Set.Ioo z_r.re w_r.re ×ℂ Set.Ioo z_r.im w_r.im := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [z_r, hw₀_re]; positivity
    · simp only [w_r, hw₀_re, R]; linarith
    · simp only [z_r, hw₀_im]
      have h1 : -z.arg < α * φ := (abs_lt.mp hz_arg).1 |> fun h ↦ by linarith
      rw [← neg_lt_neg_iff, neg_neg, ← mul_neg, inv_mul_eq_div, div_lt_iff₀ hα]
      linarith
    · simp only [w_r, hw₀_im]
      rw [inv_mul_eq_div, div_lt_iff₀ hα]
      linarith [(abs_lt.mp hz_arg).2]
  have hw₀_not_fr : w₀ ∉ frontier (Complex.Rectangle z_r w_r) := by
    have hint : w₀ ∈ interior (Complex.Rectangle z_r w_r) := by
      rw [Complex.interior_rectangle hR_pos.le (by linarith [Real.pi_pos])]
      exact hw₀_mem_open
    exact Set.disjoint_left.mp disjoint_interior_frontier hint
  have hF_diff : DifferentiableOn ℂ F (U \ ({w₀} : Finset ℂ)) := by
    intro w hw
    have hwU : w ∈ U := hw.1
    have hw_ne : w ≠ w₀ := by simpa using hw.2
    have hden_ne : Complex.exp ((α : ℂ) * w) - z ≠ 0 := by
      intro hzero
      have heq : Complex.exp ((α : ℂ) * w) = z := sub_eq_zero.mp hzero
      have hw_im_abs : |w.im| < φ' := abs_lt.mpr hwU.2
      exact hw_ne ((exp_alpha_mul_eq_iff_in_strip hα hαφ' hz0
        (lt_trans hz_arg hαφ) hw_im_abs).mp heq)
    have hd : DifferentiableAt ℂ F w := by
      dsimp only [F]
      exact (DifferentiableAt.cexp (by fun_prop)).div
        ((DifferentiableAt.cexp (by fun_prop)).sub (differentiableAt_const z)) hden_ne
    exact hd.differentiableWithinAt
  have hF_mero : ∀ s ∈ ({w₀} : Finset ℂ), s ∈ U → MeromorphicAt F s := by
    intro s _ _
    have hg : AnalyticAt ℂ (fun w ↦ Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w)) s := by
      fun_prop
    have hh : AnalyticAt ℂ (fun w ↦ Complex.exp ((α : ℂ) * w) - z) s := by fun_prop
    exact hg.meromorphicAt.fun_div hh.meromorphicAt
  have hres_rect := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    (f := F) (S := {w₀}) (U := U) hU_open hF_diff hF_mero
    (Complex.isPiecewiseC1On_rectBoundary z_r w_r)
    (fun t _ ↦ hRU (Complex.rectBoundary_mem_rectangle t))
    (by simp)
    (fun t _ ht ↦ by
      have hfr := Complex.rectBoundary_mem_frontier (z := z_r) (w := w_r) t
      have heq : Complex.rectBoundary z_r w_r t = w₀ := by simpa using ht
      exact hw₀_not_fr (heq ▸ hfr))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRU)
  have hF_cont_fr : ContinuousOn F (frontier (Complex.Rectangle z_r w_r)) := by
    refine hF_diff.continuousOn.mono fun w hw ↦
      ⟨hRU ((Complex.isClosed_rectangle z_r w_r).frontier_subset hw), ?_⟩
    simp only [Finset.coe_singleton, Set.mem_singleton_iff]
    rintro rfl
    exact hw₀_not_fr hw
  rw [Complex.integral_rectBoundary hF_cont_fr, Finset.sum_singleton,
    TauCeti.Contour.windingNumber_rectBoundary_eq_one hw₀_mem_open, one_mul,
    residue_ml_hankel_integrand hα β hz0] at hres_rect
  simp only [z_r, w_r, smul_eq_mul] at hres_rect
  have hneg_eq : (fun u : ℝ ↦ F ((u : ℂ) + ((-φ : ℝ) : ℂ) * I)) =
      fun u : ℝ ↦ F ((u : ℂ) - (φ : ℂ) * I) := by
    ext u; simp [sub_eq_add_neg]
  rw [hneg_eq] at hres_rect
  have hpos_int0 : IntegrableOn (fun u : ℝ ↦ F ((u : ℂ) + (φ : ℂ) * I)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_ml_hankel_ray hα hφ₁ hφ₂ hαφ β hz_arg (Or.inl rfl)
  have hpos_intR := hpos_int0.mono_set (Set.Ioi_subset_Ioi hR_pos.le)
  have hneg_int0 : IntegrableOn (fun u : ℝ ↦ F ((u : ℂ) - (φ : ℂ) * I)) (Set.Ioi (0 : ℝ)) := by
    have h := integrableOn_ml_hankel_ray hα hφ₁ hφ₂ hαφ β hz_arg (Or.inr rfl)
    change IntegrableOn (fun u : ℝ ↦ F ((u : ℂ) + ((-φ : ℝ) : ℂ) * I)) (Set.Ioi (0 : ℝ)) at h
    rwa [hneg_eq] at h
  have hneg_intR := hneg_int0.mono_set (Set.Ioi_subset_Ioi hR_pos.le)
  have hsplit_pos : (∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) + (φ : ℂ) * I)) =
      (∫ u in (0 : ℝ)..R, F ((u : ℂ) + (φ : ℂ) * I)) +
        (∫ u in Set.Ioi R, F ((u : ℂ) + (φ : ℂ) * I)) :=
    (intervalIntegral.integral_interval_add_Ioi hpos_int0 hpos_intR).symm
  have hsplit_neg : (∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) - (φ : ℂ) * I)) =
      (∫ u in (0 : ℝ)..R, F ((u : ℂ) - (φ : ℂ) * I)) +
        (∫ u in Set.Ioi R, F ((u : ℂ) - (φ : ℂ) * I)) :=
    (intervalIntegral.integral_interval_add_Ioi hneg_int0 hneg_intR).symm
  have hdiff_hankel : hankelLogPolarIntegral R φ F - hankelLogPolarIntegral 0 φ F =
      2 * (π : ℂ) * I *
        ((α : ℂ)⁻¹ * z ^ ((1 - β) / (α : ℂ)) * Complex.exp (z ^ ((1 / α : ℝ) : ℂ))) := by
    rw [hankelLogPolarIntegral_def, hankelLogPolarIntegral_def, hsplit_pos, hsplit_neg]
    linear_combination hres_rect
  have h2pi : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hmlR]
  have hH : hankelLogPolarIntegral R φ F =
      2 * (π : ℂ) * I *
        ((α : ℂ)⁻¹ * z ^ ((1 - β) / (α : ℂ)) * Complex.exp (z ^ ((1 / α : ℝ) : ℂ))) +
      hankelLogPolarIntegral 0 φ F := by
    linear_combination hdiff_hankel
  rw [hH, mul_add, ← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]

/-! ### Uniform Interior-Sector and Combined Podlubny Bounds -/

private lemma rpow_le_two_rpow_abs_mul_one_add {r : ℝ} (hr : 1 ≤ r) (p : ℝ) :
    r ^ p ≤ (2 : ℝ) ^ |p| * (1 + r) ^ p := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have h1r_pos : 0 < 1 + r := by linarith
  rcases le_or_gt 0 p with hp | hp
  · have h1 : r ^ p ≤ (1 + r) ^ p := Real.rpow_le_rpow hr_pos.le (by linarith) hp
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ |p| := Real.one_le_rpow (by norm_num) (abs_nonneg p)
    calc r ^ p ≤ 1 * (1 + r) ^ p := by linarith
      _ ≤ (2 : ℝ) ^ |p| * (1 + r) ^ p :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg h1r_pos.le p)
  · have h2r : 1 + r ≤ 2 * r := by linarith
    have h1 : (2 * r) ^ p ≤ (1 + r) ^ p :=
      Real.rpow_le_rpow_of_nonpos h1r_pos h2r hp.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr_pos.le] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-p))
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero,
      one_mul, ← abs_of_neg hp] at hmul
    exact hmul

private lemma norm_ml_residue_le {α : ℝ} (hα : 0 < α) (β : ℂ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(α : ℂ)⁻¹ * z ^ ((1 - β) / (α : ℂ)) * Complex.exp (z ^ ((1 / α : ℝ) : ℂ))‖ ≤
      (α⁻¹ * (2 : ℝ) ^ |(1 - β.re) / α| * Real.exp (π * |β.im| / α)) *
        (1 + ‖z‖) ^ ((1 - β.re) / α) * Real.exp (z ^ ((1 / α : ℝ) : ℂ)).re := by
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hcpow_norm : ‖z ^ ((1 - β) / (α : ℂ))‖ =
      ‖z‖ ^ ((1 - β.re) / α) * Real.exp (z.arg * β.im / α) := by
    rw [Complex.cpow_def_of_ne_zero hz0, Complex.norm_exp,
      Real.rpow_def_of_pos hz_pos, ← Real.exp_add]
    congr 1
    have hdiv : (1 - β) / (α : ℂ) = (1 - β) * ((α⁻¹ : ℝ) : ℂ) := by
      rw [div_eq_mul_inv]; simp
    rw [hdiv, Complex.mul_re, Complex.log_re, Complex.log_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  have harg_exp : Real.exp (z.arg * β.im / α) ≤ Real.exp (π * |β.im| / α) := by
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hα.le)
    calc z.arg * β.im ≤ |z.arg * β.im| := le_abs_self _
      _ = |z.arg| * |β.im| := abs_mul _ _
      _ ≤ π * |β.im| := mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi z) (abs_nonneg _)
  have hpow := rpow_le_two_rpow_abs_mul_one_add hz ((1 - β.re) / α)
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα.le,
    Complex.norm_exp, hcpow_norm]
  have hprod : ‖z‖ ^ ((1 - β.re) / α) * Real.exp (z.arg * β.im / α) ≤
      ((2 : ℝ) ^ |(1 - β.re) / α| * (1 + ‖z‖) ^ ((1 - β.re) / α)) *
        Real.exp (π * |β.im| / α) :=
    mul_le_mul hpow harg_exp (Real.exp_pos _).le (by positivity)
  have h1 := mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hα.le)
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (z ^ ((1 / α : ℝ) : ℂ)).re).le
  linarith

private lemma norm_integral_div_sub_le {s : Set ℝ} (hs : MeasurableSet s)
    {γ : ℝ → ℂ} (hγ_cont : Continuous γ) {α : ℝ} (β z : ℂ) {m : ℝ} (hm : 0 < m)
    (hlb : ∀ t ∈ s, m ≤ ‖Complex.exp ((α : ℂ) * γ t) - z‖)
    (hnum_int : IntegrableOn (fun t : ℝ ↦
      ‖Complex.exp (Complex.exp (γ t) + (1 + (α : ℂ) - β) * γ t)‖) s) :
    ‖∫ t in s, Complex.exp (Complex.exp (γ t) + (1 + (α : ℂ) - β) * γ t) /
        (Complex.exp ((α : ℂ) * γ t) - z)‖ ≤
      (∫ t in s, ‖Complex.exp (Complex.exp (γ t) + (1 + (α : ℂ) - β) * γ t)‖) / m := by
  let num : ℝ → ℂ := fun t ↦ Complex.exp (Complex.exp (γ t) + (1 + (α : ℂ) - β) * γ t)
  let den : ℝ → ℂ := fun t ↦ Complex.exp ((α : ℂ) * γ t)
  have hnum_cont : Continuous num := by dsimp only [num]; fun_prop
  have hden_cont : Continuous den := by dsimp only [den]; fun_prop
  have hcont : ContinuousOn (fun t ↦ num t / (den t - z)) s := fun t ht ↦
    ((hnum_cont.continuousAt).div ((hden_cont.continuousAt).sub continuousAt_const)
      (norm_pos_iff.mp (lt_of_lt_of_le hm (hlb t ht)))).continuousWithinAt
  have hint : IntegrableOn (fun t ↦ num t / (den t - z)) s := by
    refine (hnum_int.div_const m).mono' (hcont.aestronglyMeasurable hs) ?_
    filter_upwards [ae_restrict_mem hs] with t ht
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hm (hlb t ht)
  calc ‖∫ t in s, num t / (den t - z)‖
      ≤ ∫ t in s, ‖num t / (den t - z)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in s, ‖num t‖ / m := by
        refine setIntegral_mono_on hint.norm (hnum_int.div_const m) hs fun t ht ↦ ?_
        rw [norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) hm (hlb t ht)
    _ = (∫ t in s, ‖num t‖) / m := integral_div _ _

/-- **Uniform interior-sector asymptotic bound for $E_{\alpha, \beta}(z)$**: for $\alpha > 0$,
$\beta \in \mathbb{C}$, and any angle $\mu$ satisfying $\pi \alpha / 2 < \mu < \min(\pi, \pi\alpha)$
(which automatically entails $\alpha < 2$), there exist constants $M_1, M_2 > 0$ such that for
every $z \in \mathbb{C}$ with $|\arg z| \le \mu$,
$$\|E_{\alpha, \beta}(z)\| \le M_1 (1 + \|z\|)^{(1 - \mathrm{Re}\,\beta)/\alpha}
  \exp\!\bigl(\mathrm{Re}(z^{1/\alpha})\bigr) + \frac{M_2}{1 + \|z\|}.$$ -/
theorem exists_norm_mittagLeffler_le_exp_add_div_one_add
    {α : ℝ} (hα : 0 < α) (β : ℂ) {μ : ℝ}
    (hμ₁ : π * α / 2 < μ) (hμ₂ : μ < min π (π * α)) :
    ∃ M₁ > 0, ∃ M₂ > 0, ∀ z : ℂ, |Complex.arg z| ≤ μ →
      ‖mittagLeffler (α : ℂ) β z‖ ≤
        M₁ * (1 + ‖z‖) ^ ((1 - β.re) / α) * Real.exp (z ^ ((1 / α : ℝ) : ℂ)).re +
          M₂ / (1 + ‖z‖) := by
  have hμ_pos : 0 < μ := lt_trans (by positivity) hμ₁
  have hμ_lt_pi : μ < π := lt_of_lt_of_le hμ₂ (min_le_left _ _)
  have hμ_lt_pi_α : μ < π * α := lt_of_lt_of_le hμ₂ (min_le_right _ _)
  have hpi2_lt : π / 2 < μ / α := (lt_div_iff₀ hα).mpr (by linarith)
  have hμ_div_lt : μ / α < min π (π / α) :=
    lt_min ((div_lt_iff₀ hα).mpr hμ_lt_pi_α) (div_lt_div_of_pos_right hμ_lt_pi hα)
  let φ : ℝ := (μ / α + min π (π / α)) / 2
  have hφ₁ : π / 2 < φ := by dsimp only [φ]; linarith
  have hφ₂ : φ < π := by dsimp only [φ]; linarith [min_le_left π (π / α)]
  have hμαφ : μ < α * φ := by
    have h1 : μ / α < φ := by dsimp only [φ]; linarith
    rwa [div_lt_iff₀ hα, mul_comm] at h1
  have hαφπ : α * φ < π := by
    have h1 : φ < π / α := by dsimp only [φ]; linarith [min_le_right π (π / α)]
    rwa [lt_div_iff₀ hα, mul_comm] at h1
  let c_ray : ℝ := (1 - Real.cos (min (α * φ - μ) (2 * π - (α * φ + μ)))) / 2
  have hc_ray : 0 < c_ray := by
    dsimp only [c_ray]; linarith [cos_min_ray_gap_lt_one hμ_pos.le hμαφ hαφπ]
  let c : ℝ := min (1 / 3) c_ray
  have hc : 0 < c := lt_min (by norm_num) hc_ray
  let Ipos : ℝ := ∫ u in Set.Ioi (0 : ℝ),
    ‖Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) +
      (1 + (α : ℂ) - β) * ((u : ℂ) + (φ : ℂ) * I))‖
  let Ineg : ℝ := ∫ u in Set.Ioi (0 : ℝ),
    ‖Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) +
      (1 + (α : ℂ) - β) * ((u : ℂ) - (φ : ℂ) * I))‖
  let Iarc : ℝ := ∫ θ in Set.Ioc (-φ) φ,
    ‖Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * I) +
      (1 + (α : ℂ) - β) * ((0 : ℝ) + (θ : ℂ) * I))‖
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    ((differentiable_mittagLeffler (α := (α : ℂ)) (by simpa using hα) β).continuous.continuousOn)
  let K : ℝ := max 0 K₀
  let M₁ : ℝ := α⁻¹ * (2 : ℝ) ^ |(1 - β.re) / α| * Real.exp (π * |β.im| / α)
  let M₂ : ℝ := max 1 (max (3 * K) ((2 * π * c)⁻¹ * (Ipos + Ineg + Iarc)))
  refine ⟨M₁, by dsimp only [M₁]; positivity, M₂, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun z hz_arg ↦ ?_⟩
  rcases lt_or_ge ‖z‖ 2 with hlt | hge
  · have hmem : z ∈ Metric.closedBall (0 : ℂ) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hlt.le
    have hK_le : ‖mittagLeffler (α : ℂ) β z‖ ≤ K := (hK₀ z hmem).trans (le_max_right 0 K₀)
    have hK_div : K ≤ M₂ / (1 + ‖z‖) := by
      rw [le_div_iff₀ (by positivity)]
      have h3K : 3 * K ≤ M₂ := (le_max_left _ _).trans (le_max_right _ _)
      have hK_nn : 0 ≤ K := le_max_left 0 K₀
      nlinarith
    have hterm1_nn : 0 ≤ M₁ * (1 + ‖z‖) ^ ((1 - β.re) / α) *
        Real.exp (z ^ ((1 / α : ℝ) : ℂ)).re := by
      have h1 : 0 < M₁ := by dsimp only [M₁]; positivity
      have h2 : 0 ≤ (1 + ‖z‖) ^ ((1 - β.re) / α) := Real.rpow_nonneg (by positivity) _
      exact mul_nonneg (mul_nonneg h1.le h2) (Real.exp_pos _).le
    linarith
  · have hz1 : 1 < ‖z‖ := by linarith
    have hz_arg_lt : |z.arg| < α * φ := lt_of_le_of_lt hz_arg hμαφ
    rw [mittagLeffler_eq_residue_add_hankelLogPolarIntegral hα hφ₁ hφ₂ hαφπ β hz1 hz_arg_lt]
    have hres_bd := norm_ml_residue_le hα β hz1.le
    have h2pi_norm : ‖(2 : ℂ) * (π : ℂ) * I‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
    have hcz_pos : 0 < c * (1 + ‖z‖) := mul_pos hc (by positivity)
    have hbd_pos := norm_integral_div_sub_le measurableSet_Ioi
      (γ := fun u : ℝ ↦ (u : ℂ) + (φ : ℂ) * I) (by fun_prop) (α := α) β z hcz_pos
      (fun u hu ↦ le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
        (norm_exp_alpha_ray_sub_ge hα hμ_pos.le hμαφ hαφπ hz_arg hu.le (Or.inl rfl)))
      (integrableOn_hankel_ray hφ₁ hφ₂ 0 (1 + (α : ℂ) - β) φ (Or.inl rfl)).norm
    have hbd_neg := norm_integral_div_sub_le measurableSet_Ioi
      (γ := fun u : ℝ ↦ (u : ℂ) - (φ : ℂ) * I) (by fun_prop) (α := α) β z hcz_pos
      (fun u hu ↦ by
        have h := norm_exp_alpha_ray_sub_ge hα hμ_pos.le hμαφ hαφπ hz_arg hu.le (Or.inr rfl)
        rw [show ((u : ℂ) + ((-φ : ℝ) : ℂ) * I) = (u : ℂ) - (φ : ℂ) * I by simp [sub_eq_add_neg]]
          at h
        exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) h)
      (integrableOn_hankel_neg_ray hφ₁ hφ₂ 0 (1 + (α : ℂ) - β)).norm
    have hle : -φ ≤ φ := by linarith [Real.pi_pos]
    have hbd_arc : ‖I * ∫ θ in -φ..φ,
        Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * I) +
          (1 + (α : ℂ) - β) * ((0 : ℝ) + (θ : ℂ) * I)) /
          (Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I)) - z)‖ ≤ Iarc / (c * (1 + ‖z‖)) := by
      rw [norm_mul, Complex.norm_I, one_mul, intervalIntegral.integral_of_le hle]
      refine norm_integral_div_sub_le measurableSet_Ioc
        (γ := fun θ : ℝ ↦ (0 : ℝ) + (θ : ℂ) * I) (by fun_prop) (α := α) β z hcz_pos
        (fun θ _ ↦ ?_)
        ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self).norm
      have hexp1 : ‖Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re]
      have hrev : ‖z‖ - 1 ≤ ‖Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I)) - z‖ := by
        have h := norm_sub_norm_le z (Complex.exp ((α : ℂ) * ((0 : ℝ) + (θ : ℂ) * I)))
        rw [hexp1, norm_sub_rev] at h; exact h
      have hc_third : c ≤ 1 / 3 := min_le_left _ _
      nlinarith
    let F : ℂ → ℂ := fun w ↦
      Complex.exp (Complex.exp w + (1 + (α : ℂ) - β) * w) / (Complex.exp ((α : ℂ) * w) - z)
    have hhankel_bd : ‖(2 * (π : ℂ) * I)⁻¹ * hankelLogPolarIntegral 0 φ F‖ ≤ M₂ / (1 + ‖z‖) := by
      rw [hankelLogPolarIntegral_def, norm_mul, norm_inv, h2pi_norm]
      have htri : ‖(∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) + (φ : ℂ) * I)) -
          (∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) - (φ : ℂ) * I)) +
          I * ∫ θ in -φ..φ, F ((0 : ℝ) + (θ : ℂ) * I)‖ ≤
          (Ipos + Ineg + Iarc) / (c * (1 + ‖z‖)) := by
        refine (norm_add_le _ _).trans ?_
        have hsub : ‖(∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) + (φ : ℂ) * I)) -
            (∫ u in Set.Ioi (0 : ℝ), F ((u : ℂ) - (φ : ℂ) * I))‖ ≤
            Ipos / (c * (1 + ‖z‖)) + Ineg / (c * (1 + ‖z‖)) :=
          (norm_sub_le _ _).trans (add_le_add hbd_pos hbd_neg)
        linarith [add_div Ipos Ineg (c * (1 + ‖z‖)), add_div (Ipos + Ineg) Iarc (c * (1 + ‖z‖))]
      have hfinal : (2 * π)⁻¹ * ((Ipos + Ineg + Iarc) / (c * (1 + ‖z‖))) =
          ((2 * π * c)⁻¹ * (Ipos + Ineg + Iarc)) / (1 + ‖z‖) := by
        have h1 : 2 * π ≠ 0 := by positivity
        have h2 : c ≠ 0 := hc.ne'
        have h3 : 1 + ‖z‖ ≠ 0 := by positivity
        field_simp [h1, h2, h3]
      have hstep1 := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ (2 * π)⁻¹)
      have hstep2 : ((2 * π * c)⁻¹ * (Ipos + Ineg + Iarc)) / (1 + ‖z‖) ≤ M₂ / (1 + ‖z‖) :=
        div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
      linarith [hfinal ▸ hstep1]
    exact (norm_add_le _ _).trans (add_le_add hres_bd hhankel_bd)

/-- **Combined Podlubny two-sector Mittag-Leffler bounds**: for $\alpha > 0$, $\beta \in
\mathbb{R}$, and any separating angle $\mu$ with $\pi \alpha / 2 < \mu < \min(\pi, \pi \alpha)$
(which automatically entails $\alpha < 2$), there exist constants $M_1, M_2 > 0$ such that
$$\|E_{\alpha, \beta}(z)\| \le M_1 (1 + \|z\|)^{(1 - \beta)/\alpha}
  \exp\!\bigl(\mathrm{Re}(z^{1/\alpha})\bigr) + \frac{M_2}{1 + \|z\|}
  \qquad (|\arg z| \le \mu),$$
$$\|E_{\alpha, \beta}(z)\| \le \frac{M_2}{1 + \|z\|}
  \qquad (|\arg z| \ge \mu).$$ -/
theorem exists_podlubny_mittagLeffler_bounds
    {α : ℝ} (hα : 0 < α) (β : ℝ) {μ : ℝ}
    (hμ₁ : π * α / 2 < μ) (hμ₂ : μ < min π (π * α)) :
    ∃ M₁ > 0, ∃ M₂ > 0,
      (∀ z : ℂ, |Complex.arg z| ≤ μ →
        ‖mittagLeffler (α : ℂ) (β : ℂ) z‖ ≤
          M₁ * (1 + ‖z‖) ^ ((1 - β) / α) * Real.exp (z ^ ((1 / α : ℝ) : ℂ)).re +
            M₂ / (1 + ‖z‖)) ∧
      (∀ z : ℂ, μ ≤ |Complex.arg z| →
        ‖mittagLeffler (α : ℂ) (β : ℂ) z‖ ≤ M₂ / (1 + ‖z‖)) := by
  obtain ⟨M₁, hM₁, M₂_in, hM₂_in, h_in⟩ :=
    exists_norm_mittagLeffler_le_exp_add_div_one_add hα (β : ℂ) hμ₁ hμ₂
  obtain ⟨M₂_out, hM₂_out, h_out⟩ :=
    exists_norm_mittagLeffler_le_div_one_add_norm hα (β : ℂ) hμ₁ hμ₂
  refine ⟨M₁, hM₁, max M₂_in M₂_out, lt_of_lt_of_le hM₂_in (le_max_left _ _),
    fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have h := h_in z hz
    simp only [Complex.ofReal_re] at h
    have hdiv : M₂_in / (1 + ‖z‖) ≤ max M₂_in M₂_out / (1 + ‖z‖) :=
      div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith
  · exact (h_out z hz).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

/-! ### Concrete $\alpha = 1$ Witnesses and Sharpness of Exponential Growth -/

/-- Exact vanishing of the $H(0, \varphi)$ remainder at $\alpha = \beta = 1$: when $\|z\| > 1$ and
$|\arg z| < \varphi \in (\pi / 2, \pi)$, the residue alone equals $E_{1, 1}(z) = \mathrm{e}^z$, so
$\mathcal{H}_{0, \varphi}\bigl(w \mapsto \exp(\mathrm{e}^w + w) / (\mathrm{e}^w - z)\bigr) = 0$. -/
theorem hankelLogPolarIntegral_mittagLeffler_one_one_eq_zero
    {φ : ℝ} (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) {z : ℂ}
    (hz_norm : 1 < ‖z‖) (hz_arg : |Complex.arg z| < φ) :
    hankelLogPolarIntegral 0 φ (fun w ↦
      Complex.exp (Complex.exp w + w) / (Complex.exp w - z)) = 0 := by
  have h := mittagLeffler_eq_residue_add_hankelLogPolarIntegral (α := 1) zero_lt_one hφ₁ hφ₂
    (by simpa using hφ₂) 1 hz_norm (by simpa using hz_arg)
  have hfun : (fun w : ℂ ↦ Complex.exp (Complex.exp w + (1 + ((1 : ℝ) : ℂ) - 1) * w) /
      (Complex.exp (((1 : ℝ) : ℂ) * w) - z)) =
      fun w : ℂ ↦ Complex.exp (Complex.exp w + w) / (Complex.exp w - z) := by
    ext w; simp
  rw [hfun] at h
  simp only [Complex.ofReal_one, mittagLeffler_one_one, inv_one, sub_self,
    Complex.cpow_zero, one_mul, div_one, Complex.cpow_one] at h
  have h2pi : (2 * (π : ℂ) * I)⁻¹ ≠ 0 := inv_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  exact mul_left_cancel₀ h2pi (by linear_combination -h)

/-- Concrete $\alpha = 1, \beta = 1$ Podlubny bound witness with explicit constants $M_1 = M_2 = 1$:
$\|E_{1, 1}(z)\| = \mathrm{e}^{\mathrm{Re}(z)} \le 1 \cdot (1 + \|z\|)^0 \mathrm{e}^{\mathrm{Re}(z)}
+ 1 / (1 + \|z\|)$ for all $z \in \mathbb{C}$. -/
theorem norm_mittagLeffler_one_one_le (z : ℂ) :
    ‖mittagLeffler 1 1 z‖ ≤
      1 * (1 + ‖z‖) ^ ((1 - (1 : ℂ).re) / (1 : ℝ)) * Real.exp (z ^ ((1 / 1 : ℝ) : ℂ)).re +
        1 / (1 + ‖z‖) := by
  simp only [mittagLeffler_one_one, Complex.norm_exp, Complex.one_re, sub_self,
    Real.rpow_zero, mul_one, one_mul, div_one, Complex.ofReal_one, Complex.cpow_one]
  linarith [show (0 : ℝ) ≤ 1 / (1 + ‖z‖) by positivity]

/-- Concrete $\alpha = 1, \beta = 2$ Podlubny bound witness exhibiting the nontrivial algebraic
prefactor $(1 + \|z\|)^{-1}$: for every $z \in \mathbb{C}$,
$\|E_{1, 2}(z)\| \le 2 (1 + \|z\|)^{-1} \mathrm{e}^{\mathrm{Re}(z)} + 2\mathrm{e} / (1 + \|z\|)$. -/
theorem norm_mittagLeffler_one_two_le (z : ℂ) :
    ‖mittagLeffler 1 2 z‖ ≤
      2 * (1 + ‖z‖) ^ ((1 - (2 : ℂ).re) / (1 : ℝ)) * Real.exp (z ^ ((1 / 1 : ℝ) : ℂ)).re +
        2 * Real.exp 1 / (1 + ‖z‖) := by
  have hexp_simp : ((1 - (2 : ℂ).re) / (1 : ℝ)) = -1 := by norm_num
  have hcpow_simp : z ^ ((1 / 1 : ℝ) : ℂ) = z := by simp
  rw [hexp_simp, hcpow_simp, Real.rpow_neg_one]
  rcases le_or_gt 1 ‖z‖ with hge | hlt
  · have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hge
    have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
    have hval : mittagLeffler 1 2 z = (Complex.exp z - 1) / z := by
      have h := mul_mittagLeffler_one_two z
      rw [eq_div_iff hz0, mul_comm]; exact h
    rw [hval, norm_div]
    have hnum : ‖Complex.exp z - 1‖ ≤ Real.exp z.re + 1 := by
      calc ‖Complex.exp z - 1‖ ≤ ‖Complex.exp z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = Real.exp z.re + 1 := by simp [Complex.norm_exp]
    have hinv : ‖z‖⁻¹ ≤ 2 * (1 + ‖z‖)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hz_pos (by positivity)]
      linarith
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    calc ‖Complex.exp z - 1‖ / ‖z‖
        ≤ (Real.exp z.re + 1) * ‖z‖⁻¹ := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hz_pos.le)
      _ ≤ (Real.exp z.re + 1) * (2 * (1 + ‖z‖)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 2 * (1 + ‖z‖)⁻¹ * Real.exp z.re + 2 / (1 + ‖z‖) := by rw [div_eq_mul_inv]; ring
      _ ≤ 2 * (1 + ‖z‖)⁻¹ * Real.exp z.re + 2 * Real.exp 1 / (1 + ‖z‖) := by
          gcongr; linarith
  · have hser : ‖mittagLeffler 1 2 z‖ ≤ Real.exp 1 := by
      rw [mittagLeffler_def]
      have hsumm : Summable fun n : ℕ ↦ (1 : ℝ) / (n.factorial : ℝ) := by
        simpa using Real.summable_pow_div_factorial 1
      have hnorm_summ := summable_norm_mittagLeffler_term (α := 1) (by simp) 2 z
      have hle : (∑' n : ℕ, ‖z ^ n / Complex.Gamma (1 * (n : ℂ) + 2)‖) ≤
          ∑' n : ℕ, (1 : ℝ) / (n.factorial : ℝ) := by
        refine hnorm_summ.tsum_le_tsum (fun n ↦ ?_) hsumm
        have hG : Complex.Gamma (1 * (n : ℂ) + 2) = (((n + 1).factorial : ℝ) : ℂ) := by
          rw [one_mul, show (n : ℂ) + 2 = ((n + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
            Complex.Gamma_nat_eq_factorial]; push_cast; rfl
        rw [hG, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hzn : ‖z‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg z) hlt.le
        have hfac : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (Nat.le_succ n)
        exact div_le_div₀ zero_le_one hzn (by positivity) hfac
      have hexp1 : (∑' n : ℕ, (1 : ℝ) / (n.factorial : ℝ)) = Real.exp 1 := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; simp
      exact (norm_tsum_le_tsum_norm hnorm_summ).trans (hle.trans_eq hexp1)
    have hdiv : Real.exp 1 ≤ 2 * Real.exp 1 / (1 + ‖z‖) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [Real.exp_pos (1 : ℝ)]
    have hterm1_nn : 0 ≤ 2 * (1 + ‖z‖)⁻¹ * Real.exp z.re := by positivity
    linarith

/-- Sharpness of the exponential growth term on interior sectors: for every $\mu \ge 0$, no
purely algebraic $O((1 + \|z\|)^{-1})$ upper bound holds for $E_{1, 1}(z) = \mathrm{e}^z$ on the
sector $|\arg z| \le \mu$. -/
theorem not_exists_norm_mittagLeffler_one_one_le_div_one_add {μ : ℝ} (hμ : 0 ≤ μ) :
    ¬ ∃ C > 0, ∀ z : ℂ, |Complex.arg z| ≤ μ → ‖mittagLeffler 1 1 z‖ ≤ C / (1 + ‖z‖) := by
  rintro ⟨C, _, hbd⟩
  let x : ℝ := max 1 C
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (le_max_left 1 C)
  have harg : |Complex.arg (x : ℂ)| ≤ μ := by
    rw [Complex.arg_ofReal_of_nonneg hx_pos.le, abs_zero]; exact hμ
  have hspec := hbd (x : ℂ) harg
  rw [mittagLeffler_one_one, Complex.norm_exp, Complex.ofReal_re, Complex.norm_real,
    Real.norm_of_nonneg hx_pos.le, le_div_iff₀ (by positivity)] at hspec
  have hexp_ge : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hsq : (1 + x) * (1 + x) ≤ Real.exp x * (1 + x) :=
    mul_le_mul_of_nonneg_right hexp_ge (by positivity)
  have hxC : C ≤ x := le_max_right 1 C
  nlinarith

end Complex
