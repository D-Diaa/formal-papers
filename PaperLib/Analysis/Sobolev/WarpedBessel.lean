module

public import PaperLib.Analysis.Sobolev.BesselPair

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Warped Bessel Pairs and Weighted Radial Integration by Parts

This module develops a general warping transfer for one-dimensional Bessel pairs, a complete
power-weight radial Bessel-pair family with sharp critical threshold, and one-dimensional warped
radial integration-by-parts identities on open positive intervals $(0, R)$ ($R \in [0, \infty]$).

Given a radial warping profile $\psi \in C^2(0, R)$ satisfying $\psi > 0$ on $(0, R)$ (modeling
the radial volume density $\psi(r)^m\,\mathrm{d}r$ of an $(m + 1)$-dimensional rotationally
symmetric Riemannian model manifold) and a Euclidean radial Bessel solution $f$ for
$(r^m V(r), r^m W(r))$ on $(0, R)$, rescaling the Sturm--Liouville operator by the smooth positive
ratio $(\psi(r) / r)^m$ transfers $f$ to a positive Bessel solution for
$$(\psi(r)^m V(r),\;
  \psi(r)^m (W(r) - m V(r) (f'(r) / f(r)) (\psi'(r) / \psi(r) - 1 / r)))$$
without requiring $f$ to be twice differentiable separately from $r^m V f'$. Pairing this transfer
with `MeasureTheory.integral_besselPair_eq` yields the one-dimensional warped Bessel--Hardy
factorization identity.

For every $m \in \mathbb{N}$ and $\alpha \in \mathbb{R}$, the power-weight radial pair
$(r^m r^{-\alpha}, r^m \gamma^2 r^{-\alpha - 2})$ with $\gamma = ((m + 1) - \alpha - 2) / 2$
admits the explicit positive Bessel solution $f(r) = r^{-\gamma}$ on $(0, R)$, and on $(0, \infty)$
the critical constant $\gamma^2$ is sharp: $(r^m r^{-\alpha}, r^m c r^{-\alpha - 2})$ is a Bessel
pair on $(0, \infty)$ if and only if $c \le \gamma^2$. Applying the warping transfer yields explicit
warped Bessel solutions for arbitrary $\psi$, with concrete Euclidean ($\psi(r) = r$), hyperbolic
($\psi(r) = \sinh r$), and non-constant-curvature cubic ($\psi(r) = r + r^3$) witnesses.

Finally, differentiating $\frac{1}{2} r^{1 - k} g(r)^2 \psi(r)^m$ yields the one-dimensional warped
weighted radial integration-by-parts identity for $C^1$ warping profiles $\psi > 0$ and compactly
supported $g \in C^1(0, R)$, together with its Euclidean and hyperbolic specializations.

## Main declarations

* `MeasureTheory.HasBesselSolutionOn.congr`: congruence of `HasBesselSolutionOn` under pointwise
  equality of the weight functions on `openPosInterval R`.
* `MeasureTheory.hasBesselSolutionOn_warped_pow`,
  `MeasureTheory.integral_warped_pow_besselPair_deriv_sq`: general radial warping transfer for
  Bessel solutions and the resulting one-dimensional warped Bessel--Hardy factorization identity.
* `MeasureTheory.hasBesselSolutionOn_rpow_weight`, `MeasureTheory.isBesselPairOn_rpow_weight`,
  `MeasureTheory.deriv_rpow_bessel_div`, `MeasureTheory.hasBesselSolutionOn_warped_rpow_weight`:
  the power-weight radial Bessel-pair family, its logarithmic derivative, and its general warped
  transfer.
* `MeasureTheory.integral_warped_pow_mul_deriv_eq`, `MeasureTheory.integral_rpow_mul_deriv_eq`,
  `MeasureTheory.integral_sinh_pow_mul_deriv_eq`: one-dimensional warped weighted radial
  integration-by-parts identity and its Euclidean and hyperbolic specializations.
* `MeasureTheory.deriv_id_div_sub_inv`, `MeasureTheory.deriv_add_cube_div_sub_inv`,
  `MeasureTheory.cosh_div_sinh_sub_inv_pos`,
  `MeasureTheory.integral_rpow_weight_besselPair_deriv_sq`,
  `MeasureTheory.hasBesselSolutionOn_sinh_rpow_weight`,
  `MeasureTheory.isBesselPairOn_sinh_rpow_weight`,
  `MeasureTheory.hasBesselSolutionOn_add_cube_rpow_weight`,
  `MeasureTheory.isBesselPairOn_add_cube_rpow_weight`,
  `MeasureTheory.hasBesselSolutionOn_rpow_weight_of_le`,
  `MeasureTheory.not_isBesselPairOn_rpow_weight_of_gt`,
  `MeasureTheory.isBesselPairOn_rpow_weight_top_iff`: Euclidean, hyperbolic, and cubic
  non-constant-curvature witnesses and sharp Sturm oscillation threshold for power weights.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set TopologicalSpace
open scoped ContDiff ENNReal Topology

/-! ### Private calculus and compact-support helpers -/

section Helpers

private lemma contDiffOn_of_pow_mul {V : ℝ → ℝ} {R : ℝ≥0∞} {m : ℕ}
    (hrV : ContDiffOn ℝ 1 (fun r ↦ r ^ m * V r) (openPosInterval R)) :
    ContDiffOn ℝ 1 V (openPosInterval R) := by
  have hpow : ContDiffOn ℝ 1 (fun r : ℝ ↦ r ^ m) (openPosInterval R) := contDiffOn_id.pow m
  exact (hrV.div hpow fun r hr ↦ pow_ne_zero m (mem_openPosInterval_iff.mp hr).1.ne').congr
    fun r hr ↦ by
      simp only [Pi.div_apply]
      field_simp [pow_ne_zero m (mem_openPosInterval_iff.mp hr).1.ne']

private lemma continuousOn_deriv_of_contDiffOn_one {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 1 f s) : ContinuousOn (deriv f) s :=
  (hf.deriv_of_isOpen (m := 0) hs (by norm_num)).continuousOn

private lemma eq_zero_and_deriv_eq_zero_of_notMem_tsupport {g : ℝ → ℝ} {r : ℝ}
    (hr : r ∉ tsupport g) : g r = 0 ∧ deriv g r = 0 := by
  have h_ev : g =ᶠ[𝓝 r] fun _ ↦ 0 := by
    filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hr] with t ht
    exact image_eq_zero_of_notMem_tsupport ht
  refine ⟨image_eq_zero_of_notMem_tsupport hr, ?_⟩
  rw [h_ev.deriv_eq, deriv_const]

private lemma exists_Icc_subset_openPosInterval_of_tsupport {R : ℝ≥0∞} {g : ℝ → ℝ}
    (hg_cpt : HasCompactSupport g) (hg_sub : tsupport g ⊆ openPosInterval R) :
    g = 0 ∨ ∃ a b : ℝ, 0 < a ∧ a < b ∧ Icc a b ⊆ openPosInterval R ∧ tsupport g ⊆ Ioo a b := by
  rcases (tsupport g).eq_empty_or_nonempty with hemp | hne
  · exact Or.inl (funext fun x ↦ by by_contra hx; exact hemp.subset (subset_tsupport g hx))
  · right
    obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := hg_cpt.exists_isMinOn hne continuous_id.continuousOn
    obtain ⟨r₁, hr₁_mem, hr₁_max⟩ := hg_cpt.exists_isMaxOn hne continuous_id.continuousOn
    have hr₀_int := hg_sub hr₀_mem
    have hr₁_int := hg_sub hr₁_mem
    have ha_pos : 0 < r₀ / 2 := by linarith [(mem_openPosInterval_iff.mp hr₀_int).1]
    have hle : r₀ ≤ r₁ := hr₀_min hr₁_mem
    rcases eq_or_ne R ⊤ with rfl | hR_top
    · refine ⟨r₀ / 2, r₁ + 1, ha_pos, by linarith, ?_, fun r hr ↦
        ⟨by linarith [show r₀ ≤ r from hr₀_min hr], by linarith [show r ≤ r₁ from hr₁_max hr]⟩⟩
      rw [openPosInterval_top]; exact fun r hr ↦ lt_of_lt_of_le ha_pos hr.1
    · lift R to NNReal using hR_top
      rw [← ENNReal.ofReal_coe_nnreal, openPosInterval_ofReal R.coe_nonneg] at hr₀_int hr₁_int ⊢
      exact ⟨r₀ / 2, (r₁ + (R : ℝ)) / 2, ha_pos, by linarith [hr₁_int.2],
        fun r hr ↦ ⟨lt_of_lt_of_le ha_pos hr.1, lt_of_le_of_lt hr.2 (by linarith [hr₁_int.2])⟩,
        fun r hr ↦ ⟨by linarith [show r₀ ≤ r from hr₀_min hr],
          by linarith [show r ≤ r₁ from hr₁_max hr, hr₁_int.2]⟩⟩

private lemma setIntegral_openPosInterval_eq_intervalIntegral {R : ℝ≥0∞} {F : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hIcc : Icc a b ⊆ openPosInterval R)
    (hF_zero : ∀ r ∈ openPosInterval R, r ∉ Ioo a b → F r = 0) :
    ∫ r in openPosInterval R, F r = ∫ r in a..b, F r := by
  have h_ae : (fun r ↦ F r) =ᵐ[volume.restrict (openPosInterval R)] (Ioc a b).indicator F := by
    filter_upwards [ae_restrict_mem (measurableSet_openPosInterval R),
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton b))] with r hr_mem _
    by_cases h : r ∈ Ioc a b
    · simp [h]
    · simp only [h, not_false_eq_true, indicator_of_notMem]
      exact hF_zero r hr_mem fun hioo ↦ h ⟨hioo.1, hioo.2.le⟩
  rw [intervalIntegral.integral_of_le hab, integral_congr_ae h_ae,
    setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (Ioc_subset_Icc_self.trans hIcc)]

private lemma integrableOn_openPosInterval_of_compact_zero {R : ℝ≥0∞} {F : ℝ → ℝ} {K : Set ℝ}
    (hF : ContinuousOn F (openPosInterval R)) (hK : IsCompact K) (hK_sub : K ⊆ openPosInterval R)
    (hzero : ∀ r, r ∉ K → F r = 0) :
    IntegrableOn F (openPosInterval R) volume := by
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hx : x ∈ openPosInterval R
    · exact hF.continuousAt ((isOpen_openPosInterval R).mem_nhds hx)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h ↦ hx (hK_sub h)] with r hr
      exact (hzero r hr).symm
  exact (hcont.integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset hK (isClosed_tsupport F)
      (closure_minimal (fun r hr ↦ by by_contra hrK; exact hr (hzero r hrK))
        hK.isClosed))).integrableOn

private lemma setIntegral_openPosInterval_eq_zero_of_hasDerivAt {R : ℝ≥0∞} {H F g : ℝ → ℝ}
    (hg_cpt : HasCompactSupport g) (hg_sub : tsupport g ⊆ openPosInterval R)
    (hH_deriv : ∀ r ∈ openPosInterval R, HasDerivAt H (F r) r)
    (hF_cont : ContinuousOn F (openPosInterval R))
    (hH_zero : ∀ r, r ∉ tsupport g → H r = 0)
    (hF_zero : ∀ r, r ∉ tsupport g → F r = 0) :
    ∫ r in openPosInterval R, F r = 0 := by
  rcases exists_Icc_subset_openPosInterval_of_tsupport hg_cpt hg_sub with rfl |
    ⟨a, b, -, hab, hIcc, hsub_Ioo⟩
  · rw [setIntegral_congr_fun (measurableSet_openPosInterval R) fun r _ ↦ hF_zero r (by simp)]
    simp
  · rw [setIntegral_openPosInterval_eq_intervalIntegral hab.le hIcc
      (fun r _ hr_not ↦ hF_zero r fun h ↦ hr_not (hsub_Ioo h)),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr ↦ hH_deriv r (hIcc (by rwa [uIcc_of_le hab.le] at hr)))
        (hF_cont.mono (by rw [uIcc_of_le hab.le]; exact hIcc)).intervalIntegrable,
      hH_zero b (fun hb ↦ (hsub_Ioo hb).2.ne rfl),
      hH_zero a (fun ha ↦ (hsub_Ioo ha).1.ne rfl), sub_self]

end Helpers

/-! ### General warping transfer for Bessel pairs -/

section WarpedBesselTransfer

/-- Congruence of `HasBesselSolutionOn` under pointwise equality of the coefficient weights on
`openPosInterval R`. -/
theorem HasBesselSolutionOn.congr {V₁ V₂ W₁ W₂ f : ℝ → ℝ} {R : ℝ≥0∞}
    (hf : HasBesselSolutionOn V₁ W₁ R f)
    (hV : EqOn V₂ V₁ (openPosInterval R))
    (hW : EqOn W₂ W₁ (openPosInterval R)) :
    HasBesselSolutionOn V₂ W₂ R f := by
  obtain ⟨hV₁, hW₁, hf1, hf_pos, hVf_diff, heq⟩ := hasBesselSolutionOn_iff.mp hf
  have hopen := isOpen_openPosInterval R
  have hprod_eq : EqOn (fun t ↦ V₂ t * deriv f t) (fun t ↦ V₁ t * deriv f t) (openPosInterval R) :=
    fun t ht ↦ by dsimp only; rw [hV ht]
  refine hasBesselSolutionOn_iff.mpr
    ⟨hV₁.congr hV, hW₁.congr hW, hf1, hf_pos, hVf_diff.congr hprod_eq, fun r hr ↦ ?_⟩
  rw [(Filter.eventuallyEq_of_mem (hopen.mem_nhds hr) hprod_eq).deriv_eq, hW hr]
  exact heq r hr

/-- **General radial warping transfer for Bessel solutions**.
If `f` is a positive Bessel solution for `(r^m V, r^m W)` on `(0, R)` (`m : ℕ`), and `ψ` is `C²`
and strictly positive on `(0, R)`, then `f` is also a positive Bessel solution on `(0, R)` for
`(\psi^m · V, \psi^m · (W - m V (f' / f) (\psi' / \psi - 1 / r)))`, without assuming second
differentiability of `f` separately from `(r^m V f')'`. -/
theorem hasBesselSolutionOn_warped_pow {V W : ℝ → ℝ} {R : ℝ≥0∞} {f ψ : ℝ → ℝ} {m : ℕ}
    (hf : HasBesselSolutionOn (fun r ↦ r ^ m * V r) (fun r ↦ r ^ m * W r) R f)
    (hψ_cd : ContDiffOn ℝ 2 ψ (openPosInterval R))
    (hψ_pos : ∀ r ∈ openPosInterval R, 0 < ψ r) :
    HasBesselSolutionOn (fun r ↦ ψ r ^ m * V r)
      (fun r ↦ ψ r ^ m *
        (W r - (m : ℝ) * V r * (deriv f r / f r) * (deriv ψ r / ψ r - 1 / r)))
      R f := by
  obtain ⟨hrV, hrW, hf1, hf_pos, hrVf_diff, heq⟩ := hasBesselSolutionOn_iff.mp hf
  have hopen := isOpen_openPosInterval R
  have hr_ne : ∀ r ∈ openPosInterval R, r ^ m ≠ 0 :=
    fun r hr ↦ pow_ne_zero m (mem_openPosInterval_iff.mp hr).1.ne'
  have hψ_ne : ∀ r ∈ openPosInterval R, ψ r ≠ 0 := fun r hr ↦ (hψ_pos r hr).ne'
  have hψ1 : ContDiffOn ℝ 1 ψ (openPosInterval R) := hψ_cd.of_le one_le_two
  have hdψ1 : ContDiffOn ℝ 1 (deriv ψ) (openPosInterval R) :=
    hψ_cd.deriv_of_isOpen hopen (by norm_num)
  have hV := contDiffOn_of_pow_mul hrV
  have hW := contDiffOn_of_pow_mul hrW
  have hψV : ContDiffOn ℝ 1 (fun r ↦ ψ r ^ m * V r) (openPosInterval R) := (hψ1.pow m).mul hV
  have hrVf_deriv_eq : EqOn (deriv (fun t ↦ t ^ m * V t * deriv f t))
      (fun r ↦ -(r ^ m * W r * f r)) (openPosInterval R) :=
    fun r hr ↦ by dsimp only; linarith [heq r hr]
  have hrVf_c1 : ContDiffOn ℝ 1 (fun t ↦ t ^ m * (V t * deriv f t)) (openPosInterval R) := by
    have hrVf_c1' : ContDiffOn ℝ 1 (fun t ↦ t ^ m * V t * deriv f t) (openPosInterval R) := by
      change ContDiffOn ℝ ((0 : ℕ) + 1) (fun t ↦ t ^ m * V t * deriv f t) (openPosInterval R)
      rw [contDiffOn_succ_iff_deriv_of_isOpen hopen]
      exact ⟨hrVf_diff, by simp, (((hrW.mul hf1).neg).of_le zero_le_one).congr hrVf_deriv_eq⟩
    exact hrVf_c1'.congr fun t _ ↦ (mul_assoc _ _ _).symm
  have hVf_c1 := contDiffOn_of_pow_mul hrVf_c1
  have hWψ : ContDiffOn ℝ 1
      (fun r ↦ ψ r ^ m *
        (W r - (m : ℝ) * V r * (deriv f r / f r) * (deriv ψ r / ψ r - 1 / r)))
      (openPosInterval R) := by
    have h1 : ContDiffOn ℝ 1 (fun r ↦ (V r * deriv f r) / f r) (openPosInterval R) :=
      hVf_c1.div hf1 fun r hr ↦ (hf_pos r hr).ne'
    have h2 : ContDiffOn ℝ 1 (fun r ↦ deriv ψ r / ψ r - 1 / r) (openPosInterval R) :=
      (hdψ1.div hψ1 hψ_ne).sub
        (contDiffOn_const.div contDiffOn_id fun r hr ↦ (mem_openPosInterval_iff.mp hr).1.ne')
    refine ((hψ1.pow m).mul
      (hW.sub (((contDiffOn_const (c := (m : ℝ))).mul h1).mul h2))).congr fun r _ ↦ ?_
    change ψ r ^ m *
        (W r - (m : ℝ) * V r * (deriv f r / f r) * (deriv ψ r / ψ r - 1 / r)) =
      ψ r ^ m * (W r - (m : ℝ) * (V r * deriv f r / f r) * (deriv ψ r / ψ r - 1 / r))
    ring
  let Q : ℝ → ℝ := fun t ↦ (ψ t / t) ^ m
  have hdiv_c1 : ContDiffOn ℝ 1 (fun t ↦ ψ t / t) (openPosInterval R) :=
    hψ1.div contDiffOn_id fun r hr ↦ (mem_openPosInterval_iff.mp hr).1.ne'
  have hQ_c1 : ContDiffOn ℝ 1 Q (openPosInterval R) := hdiv_c1.pow m
  have hprod_eq : EqOn (fun t ↦ ψ t ^ m * V t * deriv f t)
      (fun t ↦ Q t * (t ^ m * V t * deriv f t)) (openPosInterval R) := fun t ht ↦ by
    dsimp only [Q]; rw [div_pow]; field_simp [hr_ne t ht]
  refine hasBesselSolutionOn_iff.mpr
    ⟨hψV, hWψ, hf1, hf_pos,
      ((hQ_c1.differentiableOn one_ne_zero).mul hrVf_diff).congr hprod_eq, fun r hr ↦ ?_⟩
  have hr0 : r ≠ 0 := (mem_openPosInterval_iff.mp hr).1.ne'
  have hψ0 : ψ r ≠ 0 := hψ_ne r hr
  have hf0 : f r ≠ 0 := (hf_pos r hr).ne'
  rw [(Filter.eventuallyEq_of_mem (hopen.mem_nhds hr) hprod_eq).deriv_eq]
  have hψ_at : HasDerivAt ψ (deriv ψ r) r :=
    ((hψ1.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hr)).hasDerivAt
  have hquot_at : HasDerivAt (fun t ↦ ψ t / t) ((deriv ψ r * r - ψ r * 1) / r ^ 2) r :=
    hψ_at.fun_div (hasDerivAt_id' r) hr0
  have hQ_at : HasDerivAt Q
      ((m : ℝ) * (ψ r / r) ^ (m - 1) * ((deriv ψ r * r - ψ r * 1) / r ^ 2)) r := by
    convert hquot_at.fun_pow m using 1
  have hrVf_at : HasDerivAt (fun t ↦ t ^ m * V t * deriv f t) (-(r ^ m * W r * f r)) r := by
    have hd := (hrVf_diff.differentiableAt (hopen.mem_nhds hr)).hasDerivAt
    rwa [hrVf_deriv_eq hr] at hd
  rw [(hQ_at.fun_mul hrVf_at).deriv]
  dsimp only [Q]
  rcases m with _ | k
  · simp
  · push_cast
    rw [div_pow, div_pow, pow_succ r k, pow_succ (ψ r) k]
    field_simp [hr0, pow_ne_zero k hr0, hψ0, hf0]
    ring

/-- **One-dimensional warped Bessel--Hardy factorization identity on `(0, R)`**.
If `(r^m V, r^m W)` admits a positive Bessel solution `f` on `(0, R)` (`m : ℕ`), `ψ` is `C²` and
strictly positive on `(0, R)`, and `g` is `C¹` on `(0, R)` with compact support contained in
`(0, R)`, then
$$\int_{(0, R)} V(r) g'(r)^2 \psi(r)^m\,dr
  = \int_{(0, R)} W(r) g(r)^2 \psi(r)^m\,dr
    + \int_{(0, R)} V(r) f(r)^2 \bigl((g / f)'(r)\bigr)^2 \psi(r)^m\,dr
    - m \int_{(0, R)} V(r) \frac{f'(r)}{f(r)}
        \Bigl(\frac{\psi'(r)}{\psi(r)} - \frac{1}{r}\Bigr) g(r)^2 \psi(r)^m\,dr.$$ -/
theorem integral_warped_pow_besselPair_deriv_sq {V W : ℝ → ℝ} {R : ℝ≥0∞} {f ψ g : ℝ → ℝ} {m : ℕ}
    (hf : HasBesselSolutionOn (fun r ↦ r ^ m * V r) (fun r ↦ r ^ m * W r) R f)
    (hψ_cd : ContDiffOn ℝ 2 ψ (openPosInterval R))
    (hψ_pos : ∀ r ∈ openPosInterval R, 0 < ψ r)
    (hg : ContDiffOn ℝ 1 g (openPosInterval R))
    (hg_cpt : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ openPosInterval R) :
    ∫ r in openPosInterval R, V r * deriv g r ^ 2 * ψ r ^ m =
      (∫ r in openPosInterval R, W r * g r ^ 2 * ψ r ^ m) +
        (∫ r in openPosInterval R, V r * f r ^ 2 * deriv (fun t ↦ g t / f t) r ^ 2 * ψ r ^ m) -
        (m : ℝ) * ∫ r in openPosInterval R,
          V r * (deriv f r / f r) * (deriv ψ r / ψ r - 1 / r) * g r ^ 2 * ψ r ^ m := by
  have h_id := integral_besselPair_eq (hasBesselSolutionOn_warped_pow hf hψ_cd hψ_pos)
    hg hg_cpt hg_sub
  obtain ⟨hrV, hrW, hf1, hf_pos, -, -⟩ := hasBesselSolutionOn_iff.mp hf
  have hopen := isOpen_openPosInterval R
  have hψ1 : ContDiffOn ℝ 1 ψ (openPosInterval R) := hψ_cd.of_le one_le_two
  have hψm_cont : ContinuousOn (fun r ↦ ψ r ^ m) (openPosInterval R) := hψ1.continuousOn.pow m
  have hgap_cont : ContinuousOn (fun r ↦ deriv ψ r / ψ r - 1 / r) (openPosInterval R) :=
    ((continuousOn_deriv_of_contDiffOn_one hopen hψ1).div hψ1.continuousOn
      fun r hr ↦ (hψ_pos r hr).ne').sub
      (continuousOn_const.div continuousOn_id fun r hr ↦ (mem_openPosInterval_iff.mp hr).1.ne')
  have hint_W : IntegrableOn (fun r ↦ W r * g r ^ 2 * ψ r ^ m) (openPosInterval R) volume :=
    (integrableOn_mul_sq_openPosInterval ((contDiffOn_of_pow_mul hrW).continuousOn.mul hψm_cont)
      hg.continuousOn hg_cpt hg_sub).congr_fun
      (fun r _ ↦ by simp only [Pi.mul_apply]; ring) (measurableSet_openPosInterval R)
  have hK_corr : ContinuousOn
      (fun r ↦ V r * (deriv f r / f r) * (deriv ψ r / ψ r - 1 / r) * ψ r ^ m)
      (openPosInterval R) :=
    (((contDiffOn_of_pow_mul hrV).continuousOn.mul
      ((continuousOn_deriv_of_contDiffOn_one hopen hf1).div hf1.continuousOn
        fun r hr ↦ (hf_pos r hr).ne')).mul hgap_cont).mul hψm_cont
  have hint_corr_m : IntegrableOn
      (fun r ↦ (m : ℝ) *
        (V r * (deriv f r / f r) * (deriv ψ r / ψ r - 1 / r) * g r ^ 2 * ψ r ^ m))
      (openPosInterval R) volume :=
    ((integrableOn_mul_sq_openPosInterval hK_corr hg.continuousOn hg_cpt hg_sub).congr_fun
      (fun r _ ↦ by ring) (measurableSet_openPosInterval R)).const_mul (m : ℝ)
  have hL : (∫ r in openPosInterval R, ψ r ^ m * V r * deriv g r ^ 2) =
      ∫ r in openPosInterval R, V r * deriv g r ^ 2 * ψ r ^ m :=
    setIntegral_congr_fun (measurableSet_openPosInterval R) fun r _ ↦ by ring
  have hR2 : (∫ r in openPosInterval R,
        ψ r ^ m * V r * f r ^ 2 * deriv (fun t ↦ g t / f t) r ^ 2) =
      ∫ r in openPosInterval R, V r * f r ^ 2 * deriv (fun t ↦ g t / f t) r ^ 2 * ψ r ^ m :=
    setIntegral_congr_fun (measurableSet_openPosInterval R) fun r _ ↦ by ring
  have hR1 : (∫ r in openPosInterval R,
        ψ r ^ m *
          (W r - (m : ℝ) * V r * (deriv f r / f r) * (deriv ψ r / ψ r - 1 / r)) * g r ^ 2) =
      (∫ r in openPosInterval R, W r * g r ^ 2 * ψ r ^ m) -
        (m : ℝ) * ∫ r in openPosInterval R,
          V r * (deriv f r / f r) * (deriv ψ r / ψ r - 1 / r) * g r ^ 2 * ψ r ^ m := by
    symm
    rw [← integral_const_mul, ← integral_sub hint_W hint_corr_m]
    exact setIntegral_congr_fun (measurableSet_openPosInterval R) fun r _ ↦ by ring
  rw [hL, hR1, hR2] at h_id
  linarith

end WarpedBesselTransfer

/-! ### General power-weight radial Bessel-pair family -/

section PowerWeightBesselPair

/-- Parametric power-weight Bessel solution: for any `m : ℕ`, `α β : ℝ`, and `R : ℝ≥0∞`,
`f(r) = r ^ (-β)` solves the radial Sturm--Liouville equation with `V(r) = r ^ (-α)` and
`W(r) = β * (((m + 1) - α - 2) - β) * r ^ (-α - 2)` on `openPosInterval R`. -/
private lemma hasBesselSolutionOn_rpow_aux (m : ℕ) (α β : ℝ) (R : ℝ≥0∞) :
    HasBesselSolutionOn (fun r ↦ r ^ m * r ^ (-α))
      (fun r ↦ r ^ m * ((β * (((m + 1 : ℝ) - α - 2) - β)) * r ^ (-α - 2)))
      R (fun r ↦ r ^ (-β)) := by
  have hopen := isOpen_openPosInterval R
  have hV : ContDiffOn ℝ 1 (fun r : ℝ ↦ r ^ m * r ^ (-α)) (openPosInterval R) :=
    (contDiffOn_id.pow m).mul fun r hr ↦
      (Real.contDiffAt_rpow_const_of_ne (mem_openPosInterval_iff.mp hr).1.ne').contDiffWithinAt
  have hW : ContDiffOn ℝ 1
      (fun r : ℝ ↦ r ^ m * ((β * (((m + 1 : ℝ) - α - 2) - β)) * r ^ (-α - 2)))
      (openPosInterval R) :=
    (contDiffOn_id.pow m).mul (contDiffOn_const.mul fun r hr ↦
      (Real.contDiffAt_rpow_const_of_ne (mem_openPosInterval_iff.mp hr).1.ne').contDiffWithinAt)
  have hf : ContDiffOn ℝ 1 (fun r : ℝ ↦ r ^ (-β)) (openPosInterval R) := fun r hr ↦
    (Real.contDiffAt_rpow_const_of_ne (mem_openPosInterval_iff.mp hr).1.ne').contDiffWithinAt
  have hf_pos : ∀ r ∈ openPosInterval R, 0 < r ^ (-β) := fun r hr ↦
    Real.rpow_pos_of_pos (mem_openPosInterval_iff.mp hr).1 _
  let δ : ℝ := ((m + 1 : ℝ) - α - 2) - β
  have hprod_eq : EqOn (fun t : ℝ ↦ t ^ m * t ^ (-α) * deriv (fun s : ℝ ↦ s ^ (-β)) t)
      (fun t : ℝ ↦ -β * t ^ δ) (openPosInterval R) := by
    intro t ht
    have ht_pos : 0 < t := (mem_openPosInterval_iff.mp ht).1
    dsimp only
    rw [(Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).deriv, ← Real.rpow_natCast t m]
    have hmul : t ^ (m : ℝ) * t ^ (-α) * (-β * t ^ (-β - 1)) =
        -β * (t ^ (m : ℝ) * t ^ (-α) * t ^ (-β - 1)) := by ring
    rw [hmul, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
    congr 2
    dsimp only [δ]
    ring
  have hprod_diff : DifferentiableOn ℝ
      (fun t : ℝ ↦ t ^ m * t ^ (-α) * deriv (fun s : ℝ ↦ s ^ (-β)) t) (openPosInterval R) := by
    have hd : DifferentiableOn ℝ (fun t : ℝ ↦ -β * t ^ δ) (openPosInterval R) := fun t ht ↦
      ((Real.differentiableAt_rpow_const_of_ne δ
        (mem_openPosInterval_iff.mp ht).1.ne').const_mul (-β)).differentiableWithinAt
    exact hd.congr hprod_eq
  refine hasBesselSolutionOn_iff.mpr ⟨hV, hW, hf, hf_pos, hprod_diff, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := (mem_openPosInterval_iff.mp hr).1
  rw [(Filter.eventuallyEq_of_mem (hopen.mem_nhds hr) hprod_eq).deriv_eq,
    ((Real.hasDerivAt_rpow_const (Or.inl hr_pos.ne')).const_mul (-β)).deriv,
    ← Real.rpow_natCast r m]
  have hWmul : r ^ (m : ℝ) * (β * δ * r ^ (-α - 2)) * r ^ (-β) =
      β * δ * (r ^ (m : ℝ) * r ^ (-α - 2) * r ^ (-β)) := by ring
  rw [hWmul, ← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
  have hexp : (m : ℝ) + (-α - 2) + -β = δ - 1 := by dsimp only [δ]; ring
  rw [hexp]
  ring

/-- **Power-weight radial Bessel solution**.
For every `m : ℕ`, `α : ℝ`, and `R : ℝ≥0∞`, the power function
`f(r) = r ^ (-(((m + 1) - α - 2) / 2))` is a positive Bessel solution on `(0, R)` for
`(r^m r^(-α), r^m (((m + 1) - α - 2) / 2)^2 r^(-α - 2))`. -/
theorem hasBesselSolutionOn_rpow_weight (m : ℕ) (α : ℝ) (R : ℝ≥0∞) :
    HasBesselSolutionOn (fun r ↦ r ^ m * r ^ (-α))
      (fun r ↦ r ^ m * ((((m + 1 : ℝ) - α - 2) / 2) ^ 2 * r ^ (-α - 2)))
      R (fun r ↦ r ^ (-(((m + 1 : ℝ) - α - 2) / 2))) :=
  (hasBesselSolutionOn_rpow_aux m α (((m + 1 : ℝ) - α - 2) / 2) R).congr
    (fun _ _ ↦ rfl) (fun r _ ↦ by dsimp only; ring)

/-- For every `m : ℕ`, `α : ℝ`, and `R : ℝ≥0∞`, the power-weight radial pair
`(r^m r^(-α), r^m (((m + 1) - α - 2) / 2)^2 r^(-α - 2))` is a Bessel pair on `(0, R)`. -/
theorem isBesselPairOn_rpow_weight (m : ℕ) (α : ℝ) (R : ℝ≥0∞) :
    IsBesselPairOn (fun r ↦ r ^ m * r ^ (-α))
      (fun r ↦ r ^ m * ((((m + 1 : ℝ) - α - 2) / 2) ^ 2 * r ^ (-α - 2))) R :=
  isBesselPairOn_iff.mpr ⟨_, hasBesselSolutionOn_rpow_weight m α R⟩

/-- Logarithmic derivative of the power-weight radial Bessel solution
`f(r) = r ^ (-(((m + 1) - α - 2) / 2))` for `r > 0`. -/
theorem deriv_rpow_bessel_div (m : ℕ) (α : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (fun t : ℝ ↦ t ^ (-(((m + 1 : ℝ) - α - 2) / 2))) r /
        r ^ (-(((m + 1 : ℝ) - α - 2) / 2)) =
      -(((m + 1 : ℝ) - α - 2) / 2) / r := by
  set γ : ℝ := ((m + 1 : ℝ) - α - 2) / 2
  rw [(Real.hasDerivAt_rpow_const (p := -γ) (Or.inl hr.ne')).deriv,
    show -γ - 1 = -γ + (-1 : ℝ) by ring, Real.rpow_add hr, Real.rpow_neg_one]
  have hf_ne : r ^ (-γ) ≠ 0 := (Real.rpow_pos_of_pos hr (-γ)).ne'
  field_simp [hr.ne', hf_ne]

/-- **General warped power-weight Bessel solution**.
For any `C²` strictly positive warping profile `ψ` on `(0, R)`, `m : ℕ`, and `α : ℝ`, the power
function `r ↦ r ^ (-(((m + 1) - α - 2) / 2))` is a positive Bessel solution on `(0, R)` for
`(\psi^m r^(-α), \psi^m (\gamma^2 r^(-α - 2) + m \gamma r^(-α - 1) (\psi' / \psi - 1 / r)))`,
where `\gamma = ((m + 1) - α - 2) / 2`. -/
theorem hasBesselSolutionOn_warped_rpow_weight {R : ℝ≥0∞} {ψ : ℝ → ℝ} (m : ℕ) (α : ℝ)
    (hψ_cd : ContDiffOn ℝ 2 ψ (openPosInterval R))
    (hψ_pos : ∀ r ∈ openPosInterval R, 0 < ψ r) :
    HasBesselSolutionOn (fun r ↦ ψ r ^ m * r ^ (-α))
      (fun r ↦ ψ r ^ m *
        ((((m + 1 : ℝ) - α - 2) / 2) ^ 2 * r ^ (-α - 2) +
          (m : ℝ) * (((m + 1 : ℝ) - α - 2) / 2) * r ^ (-α - 1) *
            (deriv ψ r / ψ r - 1 / r)))
      R (fun r ↦ r ^ (-(((m + 1 : ℝ) - α - 2) / 2))) := by
  refine (hasBesselSolutionOn_warped_pow (hasBesselSolutionOn_rpow_weight m α R)
    hψ_cd hψ_pos).congr (fun _ _ ↦ rfl) fun r hr ↦ ?_
  have hr_pos : 0 < r := (mem_openPosInterval_iff.mp hr).1
  dsimp only
  rw [deriv_rpow_bessel_div m α hr_pos,
    show -α - 1 = -α + (-1 : ℝ) by ring, Real.rpow_add hr_pos, Real.rpow_neg_one]
  field_simp [hr_pos.ne']
  ring

end PowerWeightBesselPair

/-! ### Warped radial integration-by-parts identities -/

section WarpedWeightedIBP

/-- **One-dimensional warped weighted radial integration-by-parts identity on `(0, R)`**.
For `m : ℕ`, `k : ℝ`, a `C¹` strictly positive warping profile `ψ` on `(0, R)`, and `g ∈ C¹(0, R)`
with compact support contained in `(0, R)`,
$$\int_{(0, R)} r^{1 - k} g(r) g'(r) \psi(r)^m\,dr
  = -\frac{(m + 1) - k}{2} \int_{(0, R)} r^{-k} g(r)^2 \psi(r)^m\,dr
    - \frac{m}{2} \int_{(0, R)} \frac{r (\psi'(r) / \psi(r)) - 1}{r^k} g(r)^2 \psi(r)^m\,dr.$$ -/
theorem integral_warped_pow_mul_deriv_eq {R : ℝ≥0∞} {ψ g : ℝ → ℝ} (m : ℕ) (k : ℝ)
    (hψ_cd : ContDiffOn ℝ 1 ψ (openPosInterval R))
    (hψ_pos : ∀ r ∈ openPosInterval R, 0 < ψ r)
    (hg : ContDiffOn ℝ 1 g (openPosInterval R))
    (hg_cpt : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ openPosInterval R) :
    ∫ r in openPosInterval R, r ^ (1 - k) * g r * deriv g r * ψ r ^ m =
      -(((m + 1 : ℝ) - k) / 2) *
          (∫ r in openPosInterval R, r ^ (-k) * g r ^ 2 * ψ r ^ m) -
        ((m : ℝ) / 2) * ∫ r in openPosInterval R,
          ((r * (deriv ψ r / ψ r) - 1) / r ^ k) * g r ^ 2 * ψ r ^ m := by
  have hopen := isOpen_openPosInterval R
  have hψm_cont : ContinuousOn (fun r ↦ ψ r ^ m) (openPosInterval R) := hψ_cd.continuousOn.pow m
  have hrpow_cont : ∀ p : ℝ, ContinuousOn (fun r : ℝ ↦ r ^ p) (openPosInterval R) := fun p r hr ↦
    (Real.continuousAt_rpow_const r p
      (Or.inl (mem_openPosInterval_iff.mp hr).1.ne')).continuousWithinAt
  have hgap_cont : ContinuousOn (fun r ↦ (r * (deriv ψ r / ψ r) - 1) / r ^ k)
      (openPosInterval R) :=
    ((continuousOn_id.mul ((continuousOn_deriv_of_contDiffOn_one hopen hψ_cd).div
      hψ_cd.continuousOn fun r hr ↦ (hψ_pos r hr).ne')).sub continuousOn_const).div
      (hrpow_cont k) fun r hr ↦ (Real.rpow_pos_of_pos (mem_openPosInterval_iff.mp hr).1 k).ne'
  let H : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * r ^ (1 - k) * g r ^ 2 * ψ r ^ m
  let T₁ : ℝ → ℝ := fun r ↦ r ^ (1 - k) * g r * deriv g r * ψ r ^ m
  let T₂ : ℝ → ℝ := fun r ↦ (((m + 1 : ℝ) - k) / 2) * (r ^ (-k) * g r ^ 2 * ψ r ^ m)
  let T₃ : ℝ → ℝ := fun r ↦
    ((m : ℝ) / 2) * (((r * (deriv ψ r / ψ r) - 1) / r ^ k) * g r ^ 2 * ψ r ^ m)
  have hH_deriv : ∀ r ∈ openPosInterval R, HasDerivAt H (T₁ r + T₂ r + T₃ r) r := by
    intro r hr
    have hr_pos : 0 < r := (mem_openPosInterval_iff.mp hr).1
    have hψ0 : ψ r ≠ 0 := (hψ_pos r hr).ne'
    have hrk0 : r ^ k ≠ 0 := (Real.rpow_pos_of_pos hr_pos k).ne'
    have hnhd := hopen.mem_nhds hr
    have hr_at : HasDerivAt (fun t : ℝ ↦ t ^ (1 - k)) ((1 - k) * r ^ (-k)) r := by
      have h := Real.hasDerivAt_rpow_const (p := 1 - k) (Or.inl hr_pos.ne')
      rwa [show (1 - k) - 1 = -k by ring] at h
    have hg2_at : HasDerivAt (fun t ↦ g t ^ 2) (2 * g r * deriv g r) r := by
      convert (((hg.differentiableOn one_ne_zero).differentiableAt hnhd).hasDerivAt).fun_pow 2
        using 1
      ring
    have hψm_at : HasDerivAt (fun t ↦ ψ t ^ m) ((m : ℝ) * ψ r ^ (m - 1) * deriv ψ r) r := by
      convert (((hψ_cd.differentiableOn one_ne_zero).differentiableAt hnhd).hasDerivAt).fun_pow m
        using 1
    convert (((hr_at.const_mul (1 / 2 : ℝ)).fun_mul hg2_at).fun_mul hψm_at) using 1
    dsimp only [T₁, T₂, T₃]
    rw [Real.rpow_sub hr_pos, Real.rpow_one, Real.rpow_neg hr_pos.le]
    rcases m with _ | n
    · simp only [Nat.cast_zero, zero_mul, zero_div, zero_add, pow_zero, mul_one]
      field_simp [hrk0]; ring
    · push_cast; rw [pow_succ (ψ r) n]; field_simp [hψ0, hrk0]; ring
  have hT₁_cont : ContinuousOn T₁ (openPosInterval R) :=
    (((hrpow_cont (1 - k)).mul hg.continuousOn).mul
      (continuousOn_deriv_of_contDiffOn_one hopen hg)).mul hψm_cont
  have hT₂_cont : ContinuousOn T₂ (openPosInterval R) :=
    continuousOn_const.mul (((hrpow_cont (-k)).mul (hg.continuousOn.pow 2)).mul hψm_cont)
  have hT₃_cont : ContinuousOn T₃ (openPosInterval R) :=
    continuousOn_const.mul ((hgap_cont.mul (hg.continuousOn.pow 2)).mul hψm_cont)
  have h_zero : ∫ r in openPosInterval R, (T₁ r + T₂ r + T₃ r) = 0 :=
    setIntegral_openPosInterval_eq_zero_of_hasDerivAt hg_cpt hg_sub hH_deriv
      ((hT₁_cont.add hT₂_cont).add hT₃_cont)
      (fun r hr ↦ by simp [H, image_eq_zero_of_notMem_tsupport hr])
      (fun r hr ↦ by
        obtain ⟨hg0, hdg0⟩ := eq_zero_and_deriv_eq_zero_of_notMem_tsupport hr
        simp [T₁, T₂, T₃, hg0, hdg0])
  have hi₁ : IntegrableOn T₁ (openPosInterval R) volume :=
    integrableOn_openPosInterval_of_compact_zero hT₁_cont hg_cpt hg_sub fun r hr ↦ by
      simp [T₁, image_eq_zero_of_notMem_tsupport hr]
  have hi₂ : IntegrableOn T₂ (openPosInterval R) volume :=
    ((integrableOn_mul_sq_openPosInterval ((hrpow_cont (-k)).mul hψm_cont) hg.continuousOn hg_cpt
      hg_sub).congr_fun (fun r _ ↦ by simp only [Pi.mul_apply]; ring)
      (measurableSet_openPosInterval R)).const_mul _
  have hi₃ : IntegrableOn T₃ (openPosInterval R) volume :=
    ((integrableOn_mul_sq_openPosInterval (hgap_cont.mul hψm_cont) hg.continuousOn hg_cpt
      hg_sub).congr_fun (fun r _ ↦ by simp only [Pi.mul_apply]; ring)
      (measurableSet_openPosInterval R)).const_mul _
  have hi₁₂ : IntegrableOn (fun r ↦ T₁ r + T₂ r) (openPosInterval R) volume := hi₁.add hi₂
  rw [integral_add hi₁₂ hi₃, integral_add hi₁ hi₂] at h_zero
  dsimp only [T₁, T₂, T₃] at h_zero
  rw [integral_const_mul, integral_const_mul] at h_zero
  linarith

/-- **Euclidean weighted radial integration-by-parts identity on `(0, R)`** (`ψ = id`), where the
warping correction term vanishes identically. -/
theorem integral_rpow_mul_deriv_eq {R : ℝ≥0∞} {g : ℝ → ℝ} (m : ℕ) (k : ℝ)
    (hg : ContDiffOn ℝ 1 g (openPosInterval R))
    (hg_cpt : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ openPosInterval R) :
    ∫ r in openPosInterval R, r ^ (1 - k) * g r * deriv g r * r ^ m =
      -(((m + 1 : ℝ) - k) / 2) * ∫ r in openPosInterval R, r ^ (-k) * g r ^ 2 * r ^ m := by
  have h := integral_warped_pow_mul_deriv_eq (ψ := id) m k contDiffOn_id
    (fun r hr ↦ (mem_openPosInterval_iff.mp hr).1) hg hg_cpt hg_sub
  have hzero : (∫ r in openPosInterval R,
      ((r * (deriv id r / id r) - 1) / r ^ k) * g r ^ 2 * id r ^ m) = 0 := by
    have hcongr : (∫ r in openPosInterval R,
        ((r * (deriv id r / id r) - 1) / r ^ k) * g r ^ 2 * id r ^ m) =
        ∫ _ in openPosInterval R, (0 : ℝ) :=
      setIntegral_congr_fun (measurableSet_openPosInterval R) fun r hr ↦ by
        have hr0 : r ≠ 0 := (mem_openPosInterval_iff.mp hr).1.ne'
        rw [deriv_id r, id_eq]
        field_simp [hr0]
        ring
    rw [hcongr, integral_zero]
  rw [hzero, mul_zero, sub_zero] at h
  exact h

/-- **Hyperbolic weighted radial integration-by-parts identity on `(0, R)`** (`ψ = Real.sinh`). -/
theorem integral_sinh_pow_mul_deriv_eq {R : ℝ≥0∞} {g : ℝ → ℝ} (m : ℕ) (k : ℝ)
    (hg : ContDiffOn ℝ 1 g (openPosInterval R))
    (hg_cpt : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ openPosInterval R) :
    ∫ r in openPosInterval R, r ^ (1 - k) * g r * deriv g r * Real.sinh r ^ m =
      -(((m + 1 : ℝ) - k) / 2) *
          (∫ r in openPosInterval R, r ^ (-k) * g r ^ 2 * Real.sinh r ^ m) -
        ((m : ℝ) / 2) * ∫ r in openPosInterval R,
          ((r * (Real.cosh r / Real.sinh r) - 1) / r ^ k) * g r ^ 2 * Real.sinh r ^ m := by
  simpa [Real.deriv_sinh] using
    integral_warped_pow_mul_deriv_eq (ψ := Real.sinh) m k Real.contDiff_sinh.contDiffOn
      (fun r hr ↦ Real.sinh_pos_iff.mpr (mem_openPosInterval_iff.mp hr).1) hg hg_cpt hg_sub

end WarpedWeightedIBP

/-! ### Concrete positive and sharpness witnesses -/

section Witnesses

/-- In flat Euclidean space (`ψ = id`), the radial curvature shift `ψ'(r) / ψ(r) - 1 / r` vanishes
identically for `r > 0`. -/
theorem deriv_id_div_sub_inv {r : ℝ} (hr : 0 < r) :
    deriv id r / id r - 1 / r = 0 := by
  rw [deriv_id r, id_eq]
  field_simp [hr.ne']
  ring

/-- For the non-constant-curvature cubic warping profile `ψ(r) = r + r ^ 3`, the radial curvature
shift `ψ'(r) / ψ(r) - 1 / r` equals `2 r / (1 + r ^ 2)` for every `r > 0`. -/
theorem deriv_add_cube_div_sub_inv {r : ℝ} (hr : 0 < r) :
    deriv (fun t : ℝ ↦ t + t ^ 3) r / (r + r ^ 3) - 1 / r = 2 * r / (1 + r ^ 2) := by
  have hd : HasDerivAt (fun t : ℝ ↦ t + t ^ 3) (1 + 3 * r ^ 2) r := by
    convert (hasDerivAt_id' r).fun_add ((hasDerivAt_id' r).fun_pow 3) using 1
    ring
  rw [hd.deriv]
  have h1 : r + r ^ 3 ≠ 0 := by positivity
  have h2 : 1 + r ^ 2 ≠ 0 := by positivity
  field_simp [hr.ne', h1, h2]
  ring

/-- In hyperbolic space (`ψ = Real.sinh`), the radial curvature shift `\cosh r / \sinh r - 1 / r`
is strictly positive for every `r > 0`. -/
theorem cosh_div_sinh_sub_inv_pos {r : ℝ} (hr : 0 < r) :
    0 < Real.cosh r / Real.sinh r - 1 / r := by
  let h : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (t * Real.sinh t) t := fun t ↦ by
    convert ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cosh t)).fun_sub
      (Real.hasDerivAt_sinh t) using 1
    ring
  have hmono : StrictMonoOn h (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
      fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hh_deriv t).deriv]
        exact mul_pos ht (Real.sinh_pos_iff.mpr ht)
  have hpos : 0 < r * Real.cosh r - Real.sinh r := by
    have hlt := hmono (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl) hr.le hr
    simpa [h] using hlt
  have hs_pos : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  rw [sub_pos, div_lt_div_iff₀ hr hs_pos, one_mul]
  linarith

/-- **Euclidean power-weight Bessel--Hardy factorization identity on `(0, R)`** (`ψ = id`), where
the warping curvature shift vanishes identically. -/
theorem integral_rpow_weight_besselPair_deriv_sq {R : ℝ≥0∞} {g : ℝ → ℝ} (m : ℕ) (α : ℝ)
    (hg : ContDiffOn ℝ 1 g (openPosInterval R))
    (hg_cpt : HasCompactSupport g)
    (hg_sub : tsupport g ⊆ openPosInterval R) :
    ∫ r in openPosInterval R, r ^ (-α) * deriv g r ^ 2 * r ^ m =
      (∫ r in openPosInterval R,
          (((m + 1 : ℝ) - α - 2) / 2) ^ 2 * r ^ (-α - 2) * g r ^ 2 * r ^ m) +
        ∫ r in openPosInterval R,
          r ^ (-α) * (r ^ (-(((m + 1 : ℝ) - α - 2) / 2))) ^ 2 *
            deriv (fun t ↦ g t / t ^ (-(((m + 1 : ℝ) - α - 2) / 2))) r ^ 2 * r ^ m := by
  have h := integral_warped_pow_besselPair_deriv_sq (ψ := id)
    (hasBesselSolutionOn_rpow_weight m α R) contDiffOn_id
    (fun r hr ↦ (mem_openPosInterval_iff.mp hr).1) hg hg_cpt hg_sub
  have hzero : (∫ r in openPosInterval R,
      r ^ (-α) *
        (deriv (fun t : ℝ ↦ t ^ (-(((m + 1 : ℝ) - α - 2) / 2))) r /
          r ^ (-(((m + 1 : ℝ) - α - 2) / 2))) *
        (deriv id r / id r - 1 / r) * g r ^ 2 * id r ^ m) = 0 := by
    have hcongr : (∫ r in openPosInterval R,
        r ^ (-α) *
          (deriv (fun t : ℝ ↦ t ^ (-(((m + 1 : ℝ) - α - 2) / 2))) r /
            r ^ (-(((m + 1 : ℝ) - α - 2) / 2))) *
          (deriv id r / id r - 1 / r) * g r ^ 2 * id r ^ m) =
        ∫ _ in openPosInterval R, (0 : ℝ) :=
      setIntegral_congr_fun (measurableSet_openPosInterval R) fun r hr ↦ by
        rw [deriv_id_div_sub_inv (mem_openPosInterval_iff.mp hr).1]
        ring
    rw [hcongr, integral_zero]
  rw [hzero, mul_zero, sub_zero] at h
  exact h

/-- **Hyperbolic power-weight Bessel solution** (`ψ = Real.sinh`). -/
theorem hasBesselSolutionOn_sinh_rpow_weight (m : ℕ) (α : ℝ) (R : ℝ≥0∞) :
    HasBesselSolutionOn (fun r ↦ Real.sinh r ^ m * r ^ (-α))
      (fun r ↦ Real.sinh r ^ m *
        ((((m + 1 : ℝ) - α - 2) / 2) ^ 2 * r ^ (-α - 2) +
          (m : ℝ) * (((m + 1 : ℝ) - α - 2) / 2) * r ^ (-α - 1) *
            (Real.cosh r / Real.sinh r - 1 / r)))
      R (fun r ↦ r ^ (-(((m + 1 : ℝ) - α - 2) / 2))) := by
  simpa [Real.deriv_sinh] using
    hasBesselSolutionOn_warped_rpow_weight (ψ := Real.sinh) m α Real.contDiff_sinh.contDiffOn
      fun r hr ↦ Real.sinh_pos_iff.mpr (mem_openPosInterval_iff.mp hr).1

/-- The hyperbolic power-weight radial pair is a Bessel pair on `(0, R)` for every `m : ℕ`,
`α : ℝ`, and `R : ℝ≥0∞`. -/
theorem isBesselPairOn_sinh_rpow_weight (m : ℕ) (α : ℝ) (R : ℝ≥0∞) :
    IsBesselPairOn (fun r ↦ Real.sinh r ^ m * r ^ (-α))
      (fun r ↦ Real.sinh r ^ m *
        ((((m + 1 : ℝ) - α - 2) / 2) ^ 2 * r ^ (-α - 2) +
          (m : ℝ) * (((m + 1 : ℝ) - α - 2) / 2) * r ^ (-α - 1) *
            (Real.cosh r / Real.sinh r - 1 / r))) R :=
  isBesselPairOn_iff.mpr ⟨_, hasBesselSolutionOn_sinh_rpow_weight m α R⟩

/-- **Non-constant-curvature cubic power-weight Bessel solution** (`ψ(r) = r + r ^ 3`, whose
radial sectional curvature `-\psi''(r) / \psi(r) = -6 / (1 + r ^ 2)` is strictly negative and
non-constant). -/
theorem hasBesselSolutionOn_add_cube_rpow_weight (m : ℕ) (α : ℝ) (R : ℝ≥0∞) :
    HasBesselSolutionOn (fun r ↦ (r + r ^ 3) ^ m * r ^ (-α))
      (fun r ↦ (r + r ^ 3) ^ m *
        ((((m + 1 : ℝ) - α - 2) / 2) ^ 2 * r ^ (-α - 2) +
          (m : ℝ) * (((m + 1 : ℝ) - α - 2) / 2) * r ^ (-α - 1) *
            (2 * r / (1 + r ^ 2))))
      R (fun r ↦ r ^ (-(((m + 1 : ℝ) - α - 2) / 2))) := by
  have hψ_cd : ContDiffOn ℝ 2 (fun t : ℝ ↦ t + t ^ 3) (openPosInterval R) :=
    (contDiff_id.add (contDiff_id.pow 3)).contDiffOn
  have hψ_pos : ∀ r ∈ openPosInterval R, 0 < r + r ^ 3 := fun r hr ↦ by
    have hr_pos := (mem_openPosInterval_iff.mp hr).1
    positivity
  refine (hasBesselSolutionOn_warped_rpow_weight m α hψ_cd hψ_pos).congr
    (fun _ _ ↦ rfl) fun r hr ↦ ?_
  dsimp only
  rw [deriv_add_cube_div_sub_inv (mem_openPosInterval_iff.mp hr).1]

/-- The cubic warped power-weight radial pair (`ψ(r) = r + r ^ 3`) is a Bessel pair on `(0, R)`
for every `m : ℕ`, `α : ℝ`, and `R : ℝ≥0∞`. -/
theorem isBesselPairOn_add_cube_rpow_weight (m : ℕ) (α : ℝ) (R : ℝ≥0∞) :
    IsBesselPairOn (fun r ↦ (r + r ^ 3) ^ m * r ^ (-α))
      (fun r ↦ (r + r ^ 3) ^ m *
        ((((m + 1 : ℝ) - α - 2) / 2) ^ 2 * r ^ (-α - 2) +
          (m : ℝ) * (((m + 1 : ℝ) - α - 2) / 2) * r ^ (-α - 1) *
            (2 * r / (1 + r ^ 2)))) R :=
  isBesselPairOn_iff.mpr ⟨_, hasBesselSolutionOn_add_cube_rpow_weight m α R⟩

/-- Subcritical power-weight Bessel solution: whenever `c ≤ (((m + 1) - α - 2) / 2) ^ 2`, the
pair `(r^m r^(-α), r^m c r^(-α - 2))` admits a positive power-function Bessel solution on
`(0, R)`. -/
theorem hasBesselSolutionOn_rpow_weight_of_le (m : ℕ) (α : ℝ) (R : ℝ≥0∞) {c : ℝ}
    (hc : c ≤ (((m + 1 : ℝ) - α - 2) / 2) ^ 2) :
    HasBesselSolutionOn (fun r ↦ r ^ m * r ^ (-α))
      (fun r ↦ r ^ m * (c * r ^ (-α - 2))) R
      (fun r ↦ r ^ (-((((m + 1 : ℝ) - α - 2) / 2) -
        Real.sqrt ((((m + 1 : ℝ) - α - 2) / 2) ^ 2 - c)))) := by
  let γ : ℝ := ((m + 1 : ℝ) - α - 2) / 2
  let β : ℝ := γ - Real.sqrt (γ ^ 2 - c)
  have hsq : Real.sqrt (γ ^ 2 - c) ^ 2 = γ ^ 2 - c := Real.sq_sqrt (sub_nonneg.mpr hc)
  have hcoeff : β * (((m + 1 : ℝ) - α - 2) - β) = c := by
    have h2γ : (m + 1 : ℝ) - α - 2 = 2 * γ := by dsimp only [γ]; ring
    rw [h2γ]
    dsimp only [β]
    linear_combination -hsq
  exact (hasBesselSolutionOn_rpow_aux m α β R).congr (fun _ _ ↦ rfl) fun r _ ↦ by
    dsimp only
    rw [hcoeff]

/-- **Sharpness (Sturm oscillation obstruction) for power-weight radial Bessel pairs on `(0, ∞)`**:
whenever `c > (((m + 1) - α - 2) / 2) ^ 2`, the pair `(r^m r^(-α), r^m c r^(-α - 2))` is not a
Bessel pair on `(0, ∞)`. -/
theorem not_isBesselPairOn_rpow_weight_of_gt (m : ℕ) (α : ℝ) {c : ℝ}
    (hc : (((m + 1 : ℝ) - α - 2) / 2) ^ 2 < c) :
    ¬ IsBesselPairOn (fun r ↦ r ^ m * r ^ (-α))
        (fun r ↦ r ^ m * (c * r ^ (-α - 2))) ⊤ := by
  intro hpair
  obtain ⟨f, hf⟩ := isBesselPairOn_iff.mp hpair
  obtain ⟨-, -, hf1, hf_pos, hrVf_diff, heq⟩ := hasBesselSolutionOn_iff.mp hf
  rw [openPosInterval_top] at hf1 hf_pos hrVf_diff heq
  let γ : ℝ := ((m + 1 : ℝ) - α - 2) / 2
  let k : ℝ := Real.sqrt (c - γ ^ 2)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (sub_pos.mpr hc)
  have hk_sq : k ^ 2 = c - γ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hc.le)
  let r₁ : ℝ := Real.exp (Real.pi / k)
  let r₂ : ℝ := Real.exp (2 * Real.pi / k)
  have hr₁_pos : 0 < r₁ := Real.exp_pos _
  have hr₂_pos : 0 < r₂ := Real.exp_pos _
  have hr_le : r₁ ≤ r₂ := Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hk_pos.le)
  have hsub : Icc r₁ r₂ ⊆ Ioi 0 := fun r hr ↦ lt_of_lt_of_le hr₁_pos hr.1
  let u : ℝ → ℝ := fun r ↦ r ^ (-γ) * Real.sin (k * Real.log r)
  let du : ℝ → ℝ := fun r ↦
    r ^ (-γ - 1) * (-γ * Real.sin (k * Real.log r) + k * Real.cos (k * Real.log r))
  have hu_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt u (du r) r := by
    intro r hr
    have hr0 : r ≠ 0 := hr.ne'
    have hlog := (Real.hasDerivAt_log hr0).const_mul k
    convert (Real.hasDerivAt_rpow_const (p := -γ) (Or.inl hr0)).fun_mul hlog.sin using 1
    dsimp only [du]
    rw [show -γ - 1 = -γ + (-1 : ℝ) by ring, Real.rpow_add hr, Real.rpow_neg_one]
    field_simp [hr0]
  have hVdu_eq : EqOn (fun t : ℝ ↦ t ^ m * t ^ (-α) * du t)
      (fun t : ℝ ↦ t ^ γ * (-γ * Real.sin (k * Real.log t) + k * Real.cos (k * Real.log t)))
      (Ioi 0) := by
    intro t ht
    dsimp only [du]
    rw [← Real.rpow_natCast t m, ← mul_assoc, ← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 2; dsimp only [γ]; ring
  have hVdu_deriv : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ t ^ m * t ^ (-α) * du t)
        (-(r ^ m * (c * r ^ (-α - 2)) * u r)) r := by
    intro r hr
    have hr0 : r ≠ 0 := hr.ne'
    refine HasDerivAt.congr_of_eventuallyEq ?_
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr) hVdu_eq)
    have hlog := (Real.hasDerivAt_log hr0).const_mul k
    convert (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hr0)).fun_mul
      ((hlog.sin.const_mul (-γ)).fun_add (hlog.cos.const_mul k)) using 1
    dsimp only [u]
    rw [← Real.rpow_natCast r m]
    have hpow1 : r ^ (m : ℝ) * (c * r ^ (-α - 2)) * (r ^ (-γ) * Real.sin (k * Real.log r)) =
        c * (r ^ (m : ℝ) * r ^ (-α - 2) * r ^ (-γ)) * Real.sin (k * Real.log r) := by ring
    rw [hpow1, ← Real.rpow_add hr, ← Real.rpow_add hr,
      show (m : ℝ) + (-α - 2) + -γ = γ - 1 by dsimp only [γ]; ring,
      show γ - 1 = γ + (-1 : ℝ) by ring, Real.rpow_add hr, Real.rpow_neg_one]
    field_simp [hr0]
    linear_combination r ^ γ * Real.sin (k * Real.log r) * hk_sq
  let G : ℝ → ℝ := fun r ↦
    (r ^ m * r ^ (-α) * deriv f r) * u r - f r * (r ^ m * r ^ (-α) * du r)
  have hG_deriv : ∀ r ∈ Icc r₁ r₂, HasDerivAt G 0 r := by
    intro r hr
    have hr0 : r ∈ Ioi (0 : ℝ) := hsub hr
    have hnhd := isOpen_Ioi.mem_nhds hr0
    have hf_at : HasDerivAt f (deriv f r) r :=
      ((hf1.differentiableOn one_ne_zero).differentiableAt hnhd).hasDerivAt
    have hrVf_at : HasDerivAt (fun t ↦ t ^ m * t ^ (-α) * deriv f t)
        (-(r ^ m * (c * r ^ (-α - 2)) * f r)) r := by
      have hd := (hrVf_diff.differentiableAt hnhd).hasDerivAt
      rwa [show deriv (fun t ↦ t ^ m * t ^ (-α) * deriv f t) r =
        -(r ^ m * (c * r ^ (-α - 2)) * f r) by linarith [heq r hr0]] at hd
    convert (hrVf_at.fun_mul (hu_deriv r hr0)).fun_sub
      (hf_at.fun_mul (hVdu_deriv r hr0)) using 1
    ring
  have hG_const : G r₂ = G r₁ := by
    have h_int : ∫ r in r₁..r₂, (0 : ℝ) = G r₂ - G r₁ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr ↦ hG_deriv r (by rwa [uIcc_of_le hr_le] at hr)) intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at h_int
    linarith
  have hlog₁ : k * Real.log r₁ = Real.pi := by
    dsimp only [r₁]; rw [Real.log_exp]; field_simp [hk_pos.ne']
  have hlog₂ : k * Real.log r₂ = 2 * Real.pi := by
    dsimp only [r₂]; rw [Real.log_exp]; field_simp [hk_pos.ne']
  have hG₁_pos : 0 < G r₁ := by
    rw [show G r₁ = f r₁ * (r₁ ^ m * r₁ ^ (-α) * (r₁ ^ (-γ - 1) * k)) by
      dsimp only [G, u, du]; rw [hlog₁, Real.sin_pi, Real.cos_pi]; ring]
    have hf₁ : 0 < f r₁ := hf_pos r₁ hr₁_pos
    positivity
  have hG₂_neg : G r₂ < 0 := by
    rw [show G r₂ = -(f r₂ * (r₂ ^ m * r₂ ^ (-α) * (r₂ ^ (-γ - 1) * k))) by
      dsimp only [G, u, du]; rw [hlog₂, Real.sin_two_pi, Real.cos_two_pi]; ring]
    have hf₂ : 0 < f r₂ := hf_pos r₂ hr₂_pos
    have hpos : 0 < f r₂ * (r₂ ^ m * r₂ ^ (-α) * (r₂ ^ (-γ - 1) * k)) := by positivity
    linarith
  linarith

/-- **Sharp threshold characterization**: on `(0, ∞)`, the power-weight radial pair
`(r^m r^(-α), r^m c r^(-α - 2))` is a Bessel pair if and only if
`c ≤ (((m + 1) - α - 2) / 2) ^ 2`. -/
theorem isBesselPairOn_rpow_weight_top_iff (m : ℕ) (α c : ℝ) :
    IsBesselPairOn (fun r ↦ r ^ m * r ^ (-α))
        (fun r ↦ r ^ m * (c * r ^ (-α - 2))) ⊤ ↔
      c ≤ (((m + 1 : ℝ) - α - 2) / 2) ^ 2 := by
  constructor
  · intro hpair
    by_contra hlt
    push Not at hlt
    exact not_isBesselPairOn_rpow_weight_of_gt m α hlt hpair
  · intro hc
    exact isBesselPairOn_iff.mpr ⟨_, hasBesselSolutionOn_rpow_weight_of_le m α ⊤ hc⟩

end Witnesses

end MeasureTheory

end
