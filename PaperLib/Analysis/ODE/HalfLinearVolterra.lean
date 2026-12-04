module

public import PaperLib.Analysis.ODE.HalfLinearPrufer

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Singular Weighted Half-Linear Volterra Operators

Uniform Banach-contraction theory for the singular weighted half-linear Volterra integral operator
on `[0, δ]`:
`(𝒱_{p, λ, γ, a, h} v)(t) = -1 + ∫_0^t Φ_{p'}(A_{p, λ, γ, a, h}(v)(s)) ds`,
where for `s > a`,
`A_{p, λ, γ, a, h}(v)(s) = (s^γ h(s))⁻¹ ∫_a^s r^γ h(r) (-λ Φ_p(v(r))) dr`
and `p' = p / (p - 1)` is the conjugate exponent (`Φ_{p'}(y) = y^{1/(p - 1)}` for `y ≥ 0`).

On the closed sup-norm ball of radius `1 / 2` around `-1` in `C([0, δ], ℝ)`, both the lower and
upper bounds on `A(v)(s)` and the Lipschitz difference `|A(v₁)(s) - A(v₂)(s)|` share the exact
geometric weight factor `g_{γ, a}(s) = (s^{γ + 1} - a^{γ + 1}) / ((γ + 1) s^γ) ≤ s`. Applying the
mean value theorem to `y ↦ y^{1/(p - 1)}` cancels the singular exponent:
`g^{(2 - p)/(p - 1)} * g = g^{1/(p - 1)} ≤ δ^{1/(p - 1)}`, yielding a uniform contraction factor
independent of `a ∈ [0, δ]`, `γ ≥ 0`, and the specific weight `h` across every `p > 1`.

## Main declarations

- `ODE.halfLinearVolterraGeom`, `ODE.halfLinearVolterraAvg`, `ODE.halfLinearVolterraSlope`,
  `ODE.halfLinearVolterraCMin`, `ODE.halfLinearVolterraCMax`, `ODE.halfLinearVolterraLipConst`.
- `ODE.halfLinearVolterraAvg_bounds`, `ODE.continuousOn_halfLinearVolterraSlope`,
  `ODE.abs_halfLinearVolterraSlope_sub_le`, `ODE.exists_small_halfLinearVolterra_delta`.
- `ODE.exists_halfLinearVolterra_localSol`, `ODE.eqOn_Icc_of_halfLinearVolterra_integral`.
- `ODE.tendsto_halfLinearVolterra_fixedPoint`.
- `ODE.exists_halfLinearVolterra_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.Manifold
open scoped NNReal Topology

namespace ODE

/-! ### Private calculus and uniform-convergence helpers -/

private lemma signedPower_rpow_inv {p y : ℝ} (hp : 1 < p) (hy : 0 ≤ y) :
    signedPower p (y ^ (1 / (p - 1))) = y := by
  rw [signedPower_of_nonneg hp (rpow_nonneg hy _), ← rpow_mul hy,
    one_div_mul_cancel (sub_pos.mpr hp).ne', rpow_one]

private lemma abs_rpow_sub_rpow_le {r a b x y : ℝ} (ha : 0 < a)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |x ^ r - y ^ r| ≤ |r| * max (a ^ (r - 1)) (b ^ (r - 1)) * |x - y| := by
  have hd : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s : ℝ ↦ s ^ r) (r * t ^ (r - 1)) (Icc a b) t :=
    fun t ht ↦ (hasDerivAt_rpow_const (p := r) (Or.inl (ha.trans_le ht.1).ne')).hasDerivWithinAt
  have hbd : ∀ t ∈ Icc a b, ‖r * t ^ (r - 1)‖ ≤ |r| * max (a ^ (r - 1)) (b ^ (r - 1)) := by
    intro t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg (ha.trans_le ht.1).le _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
    rcases le_or_gt 0 (r - 1) with hr | hr
    · exact (rpow_le_rpow (ha.trans_le ht.1).le ht.2 hr).trans (le_max_right _ _)
    · exact (rpow_le_rpow_of_nonpos ha ht.1 hr.le).trans (le_max_left _ _)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd hy hx

private lemma abs_signedPower_sub_le_on_neg_ball {p x y : ℝ} (hp : 1 < p)
    (hx : x ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2))) (hy : y ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2))) :
    |signedPower p x - signedPower p y| ≤
      (p - 1) * max ((1 / 2 : ℝ) ^ (p - 2)) ((3 / 2 : ℝ) ^ (p - 2)) * |x - y| := by
  rw [signedPower_of_neg p (by linarith [hx.2]), signedPower_of_neg p (by linarith [hy.2]),
    show -(-x) ^ (p - 1) - -(-y) ^ (p - 1) = (-y) ^ (p - 1) - (-x) ^ (p - 1) by ring]
  have h := abs_rpow_sub_rpow_le (r := p - 1) (a := (1 / 2 : ℝ)) (b := (3 / 2 : ℝ))
    (x := -y) (y := -x) (by norm_num) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rwa [abs_of_pos (sub_pos.mpr hp), show p - 1 - 1 = p - 2 by ring,
    show -y - -x = x - y by ring] at h

private lemma continuousOn_rpow_Ici {γ : ℝ} (hγ : 0 ≤ γ) :
    ContinuousOn (fun t : ℝ ↦ t ^ γ) (Ici 0) := by
  rcases eq_or_lt_of_le hγ with rfl | hγp
  · simpa only [rpow_zero] using continuousOn_const
  · exact (continuous_id.rpow_const fun _ ↦ Or.inr hγp.le).continuousOn

private lemma tendstoUniformlyOn_self {ι : Type*} {l : Filter ι} {f : ℝ → ℝ} {S : Set ℝ} :
    TendstoUniformlyOn (fun _ s ↦ f s) f l S :=
  Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa

private lemma tendstoUniformlyOn_comp_Icc {ι : Type*} {l : Filter ι} {a b : ℝ} {f g : ℝ → ℝ}
    {gm : ι → ℝ → ℝ} (hf : Continuous f) (hg : ContinuousOn g (Icc a b))
    (hgm : TendstoUniformlyOn gm g l (Icc a b)) :
    TendstoUniformlyOn (fun m s ↦ f (gm m s)) (fun s ↦ f (g s)) l (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg; set M' := max M 0
  have huc := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := -(M' + 1)) (b := M' + 1)).uniformContinuousOn_of_continuous
      hf.continuousOn)
  rw [Metric.tendstoUniformlyOn_iff] at hgm ⊢; intro ε hε
  obtain ⟨η, hη, hη_uc⟩ := huc ε hε
  filter_upwards [hgm (min 1 η) (lt_min zero_lt_one hη)] with m hm s hs
  have hgs : |g s| ≤ M' := (by simpa [Real.norm_eq_abs] using hM s hs : |g s| ≤ M).trans
    (le_max_left _ _)
  have hd : |g s - gm m s| < min 1 η := by simpa [Real.dist_eq] using hm s hs
  have h1 : g s ∈ Icc (-(M' + 1)) (M' + 1) :=
    ⟨by linarith [(abs_le.mp hgs).1], by linarith [(abs_le.mp hgs).2]⟩
  have h2 : gm m s ∈ Icc (-(M' + 1)) (M' + 1) := by
    have hlt := abs_lt.mp (hd.trans_le (min_le_left _ _))
    exact ⟨by linarith [(abs_le.mp hgs).1, hlt.2], by linarith [(abs_le.mp hgs).2, hlt.1]⟩
  exact hη_uc (g s) h1 (gm m s) h2 (by rw [Real.dist_eq]; exact hd.trans_le (min_le_right _ _))

private lemma tendstoUniformlyOn_mul_Icc {ι : Type*} {l : Filter ι} {a b : ℝ} {f g : ℝ → ℝ}
    {fm gm : ι → ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hfm : TendstoUniformlyOn fm f l (Icc a b)) (hgm : TendstoUniformlyOn gm g l (Icc a b)) :
    TendstoUniformlyOn (fun m s ↦ fm m s * gm m s) (fun s ↦ f s * g s) l (Icc a b) := by
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set M := max (max Mf Mg) 0 + 1; have hM : 0 < M := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at hfm hgm ⊢; intro ε hε
  filter_upwards [hfm (min 1 (ε / (2 * M))) (lt_min zero_lt_one (by positivity)),
    hgm (ε / (2 * (M + 1))) (by positivity)] with m hmf hmg s hs
  rw [Real.dist_eq]
  have hf_b : |f s| ≤ M := (by simpa [Real.norm_eq_abs] using hMf s hs : |f s| ≤ Mf).trans
    (by dsimp [M]; linarith [le_max_left Mf Mg, le_max_left (max Mf Mg) 0])
  have hg_b : |g s| ≤ M := (by simpa [Real.norm_eq_abs] using hMg s hs : |g s| ≤ Mg).trans
    (by dsimp [M]; linarith [le_max_right Mf Mg, le_max_left (max Mf Mg) 0])
  have hdf : |f s - fm m s| < min 1 (ε / (2 * M)) := by simpa [Real.dist_eq] using hmf s hs
  have hdg : |g s - gm m s| < ε / (2 * (M + 1)) := by simpa [Real.dist_eq] using hmg s hs
  have hfm_b : |fm m s| ≤ M + 1 := by
    have := abs_lt.mp (hdf.trans_le (min_le_left _ _))
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hf_b).1, this.2],
      by linarith [(abs_le.mp hf_b).2, this.1]⟩
  have hsplit : f s * g s - fm m s * gm m s =
      (f s - fm m s) * g s + fm m s * (g s - gm m s) := by ring
  rw [hsplit]
  have h1 : |(f s - fm m s) * g s| < ε / 2 := by
    rw [abs_mul]
    calc |f s - fm m s| * |g s| ≤ |f s - fm m s| * M :=
          mul_le_mul_of_nonneg_left hg_b (abs_nonneg _)
      _ < (ε / (2 * M)) * M :=
          mul_lt_mul_of_pos_right (hdf.trans_le (min_le_right _ _)) hM
      _ = ε / 2 := by field_simp [hM.ne']
  have h2 : |fm m s * (g s - gm m s)| < ε / 2 := by
    rw [abs_mul]
    calc |fm m s| * |g s - gm m s| ≤ (M + 1) * |g s - gm m s| :=
          mul_le_mul_of_nonneg_right hfm_b (abs_nonneg _)
      _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left hdg (by positivity)
      _ = ε / 2 := by field_simp [(show (0 : ℝ) < M + 1 by positivity).ne']
  linarith [abs_add_le ((f s - fm m s) * g s) (fm m s * (g s - gm m s))]

private lemma tendstoUniformlyOn_const_of_tendsto {ι : Type*} {l : Filter ι} {c : ℝ} {cm : ι → ℝ}
    {S : Set ℝ} (hcm : Tendsto cm l (𝓝 c)) :
    TendstoUniformlyOn (fun m _ ↦ cm m) (fun _ ↦ c) l S := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hcm) ε hε] with m hm _ _; rwa [dist_comm]

private lemma tendstoUniformlyOn_rpow_Icc {ι : Type*} {l : Filter ι} {ρ δ γ : ℝ} (hρ : 0 < ρ)
    {γm : ι → ℝ} (hγm : Tendsto γm l (𝓝 γ)) :
    TendstoUniformlyOn (fun m r ↦ r ^ γm m) (fun r ↦ r ^ γ) l (Icc ρ δ) := by
  have hlog_c : ContinuousOn Real.log (Icc ρ δ) :=
    continuousOn_log.mono fun r hr ↦ (hρ.trans_le hr.1).ne'
  have hmul := tendstoUniformlyOn_mul_Icc hlog_c continuousOn_const
    tendstoUniformlyOn_self (tendstoUniformlyOn_const_of_tendsto hγm)
  have hexp := tendstoUniformlyOn_comp_Icc continuous_exp (hlog_c.mul continuousOn_const) hmul
  exact hexp.congr (Eventually.of_forall fun m r hr ↦ by
    rw [rpow_def_of_pos (hρ.trans_le hr.1)]) |>.congr_right fun r hr ↦ by
    rw [rpow_def_of_pos (hρ.trans_le hr.1)]; rfl

private lemma tendstoUniformlyOn_inv_Icc {ι : Type*} {l : Filter ι} {a b c₀ : ℝ} (hc₀ : 0 < c₀)
    {f : ℝ → ℝ} {fm : ι → ℝ → ℝ} (hf_lo : ∀ s ∈ Icc a b, c₀ ≤ f s)
    (hfm : TendstoUniformlyOn fm f l (Icc a b)) :
    TendstoUniformlyOn (fun m s ↦ 1 / fm m s) (fun s ↦ 1 / f s) l (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff] at hfm ⊢; intro ε hε
  filter_upwards [hfm (min (c₀ / 2) (ε * c₀ ^ 2 / 2)) (lt_min (half_pos hc₀) (by positivity))]
    with m hm s hs
  have hfs : c₀ ≤ f s := hf_lo s hs
  have hd : |f s - fm m s| < min (c₀ / 2) (ε * c₀ ^ 2 / 2) := by simpa [Real.dist_eq] using hm s hs
  have hfms : c₀ / 2 < fm m s := by linarith [(abs_lt.mp (hd.trans_le (min_le_left _ _))).2]
  have hfs_p : 0 < f s := hc₀.trans_le hfs; have hfms_p : 0 < fm m s := (half_pos hc₀).trans hfms
  rw [Real.dist_eq, show 1 / f s - 1 / fm m s = (fm m s - f s) / (f s * fm m s) by
      field_simp [hfs_p.ne', hfms_p.ne'], abs_div,
    abs_of_pos (mul_pos hfs_p hfms_p), abs_sub_comm]
  have hden : c₀ ^ 2 / 2 ≤ f s * fm m s := by nlinarith
  have hnum : |f s - fm m s| < ε * (c₀ ^ 2 / 2) := by
    have := hd.trans_le (min_le_right _ _); linarith
  exact (div_lt_iff₀ (mul_pos hfs_p hfms_p)).mpr
    (hnum.trans_le (mul_le_mul_of_nonneg_left hden hε.le))

/-! ### Section 1: Geometric Weight Factor and Volterra Slope Estimates -/

section Estimates

/-- Geometric weight factor `(s^{γ + 1} - a^{γ + 1}) / ((γ + 1) s^γ)` governing the singular
Volterra average on `[a, s]`. -/
def halfLinearVolterraGeom (γ a s : ℝ) : ℝ :=
  (s ^ (γ + 1) - a ^ (γ + 1)) / ((γ + 1) * s ^ γ)

@[simp]
theorem halfLinearVolterraGeom_def (γ a s : ℝ) :
    halfLinearVolterraGeom γ a s = (s ^ (γ + 1) - a ^ (γ + 1)) / ((γ + 1) * s ^ γ) := by
  unfold halfLinearVolterraGeom; rfl

theorem halfLinearVolterraGeom_pos {γ a s : ℝ} (hγ : 0 ≤ γ) (ha : 0 ≤ a) (has : a < s) :
    0 < halfLinearVolterraGeom γ a s :=
  div_pos (sub_pos.mpr (rpow_lt_rpow ha has (by linarith)))
    (mul_pos (by linarith) (rpow_pos_of_pos (ha.trans_lt has) γ))

theorem halfLinearVolterraGeom_le {γ a s : ℝ} (hγ : 0 ≤ γ) (ha : 0 ≤ a) (has : a < s) :
    halfLinearVolterraGeom γ a s ≤ s := by
  have hs : 0 < s := ha.trans_lt has; have hsγ : 0 < s ^ γ := rpow_pos_of_pos hs γ
  rw [halfLinearVolterraGeom, div_le_iff₀ (mul_pos (by linarith) hsγ)]
  have hpow : s ^ (γ + 1) = s * s ^ γ := by rw [rpow_add hs, rpow_one]; ring
  nlinarith [rpow_nonneg ha (γ + 1), mul_nonneg hγ (mul_pos hs hsγ).le]

private lemma integral_rpow_div_rpow {γ a s : ℝ} (hγ : 0 ≤ γ) (ha : 0 ≤ a) (has : a < s) :
    (1 / s ^ γ) * ∫ r in a..s, r ^ γ = halfLinearVolterraGeom γ a s := by
  rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < γ)), halfLinearVolterraGeom]
  field_simp [(rpow_pos_of_pos (ha.trans_lt has) γ).ne', (show (0 : ℝ) < γ + 1 by linarith).ne']

private lemma tendsto_halfLinearVolterraGeom_nhdsGT {γ a : ℝ} (hγ : 0 ≤ γ) (ha : 0 ≤ a) :
    Tendsto (halfLinearVolterraGeom γ a) (𝓝[>] a) (𝓝 0) := by
  rcases eq_or_lt_of_le ha with rfl | hap
  · exact squeeze_zero'
      (by filter_upwards [self_mem_nhdsWithin] with s hs
          exact (halfLinearVolterraGeom_pos hγ le_rfl hs).le)
      (by filter_upwards [self_mem_nhdsWithin] with s hs
          exact halfLinearVolterraGeom_le hγ le_rfl hs)
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  · have hc : ContinuousAt (halfLinearVolterraGeom γ a) a := by
      unfold halfLinearVolterraGeom
      exact ((continuousAt_id.rpow_const (Or.inl hap.ne')).sub continuousAt_const).div
        (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl hap.ne')))
        (mul_pos (by linarith) (rpow_pos_of_pos hap γ)).ne'
    simpa only [halfLinearVolterraGeom, sub_self, zero_div] using
      hc.tendsto.mono_left nhdsWithin_le_nhds

/-- Weighted integral average `A_{p, λ, γ, a, h}(v)(s)` inside the singular half-linear Volterra
operator, extended by `0` on `(-∞, a]`. -/
def halfLinearVolterraAvg (p lam γ a : ℝ) (h v : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ a then 0
  else (1 / (s ^ γ * h s)) * ∫ r in a..s, r ^ γ * h r * (-lam * signedPower p (v r))

@[simp]
theorem halfLinearVolterraAvg_def (p lam γ a : ℝ) (h v : ℝ → ℝ) (s : ℝ) :
    halfLinearVolterraAvg p lam γ a h v s =
      if s ≤ a then 0
      else (1 / (s ^ γ * h s)) * ∫ r in a..s, r ^ γ * h r * (-lam * signedPower p (v r)) := by
  unfold halfLinearVolterraAvg; rfl

/-- Slope integrand `Φ_{p'}(A_{p, λ, γ, a, h}(v)(s)) = (A(v)(s))^{1/(p - 1)}` of the singular
half-linear Volterra operator. -/
def halfLinearVolterraSlope (p lam γ a : ℝ) (h v : ℝ → ℝ) (s : ℝ) : ℝ :=
  (halfLinearVolterraAvg p lam γ a h v s) ^ (1 / (p - 1))

@[simp]
theorem halfLinearVolterraSlope_def (p lam γ a : ℝ) (h v : ℝ → ℝ) (s : ℝ) :
    halfLinearVolterraSlope p lam γ a h v s =
      (halfLinearVolterraAvg p lam γ a h v s) ^ (1 / (p - 1)) := by
  unfold halfLinearVolterraSlope; rfl

/-- Uniform lower constant `c₁ / c₂ * λ₁ * (1 / 2)^{p - 1}` for `halfLinearVolterraAvg`. -/
def halfLinearVolterraCMin (p lam₁ c₁ c₂ : ℝ) : ℝ :=
  c₁ / c₂ * (lam₁ * (1 / 2 : ℝ) ^ (p - 1))

/-- Uniform upper constant `c₂ / c₁ * λ₂ * (3 / 2)^{p - 1}` for `halfLinearVolterraAvg`. -/
def halfLinearVolterraCMax (p lam₂ c₁ c₂ : ℝ) : ℝ :=
  c₂ / c₁ * (lam₂ * (3 / 2 : ℝ) ^ (p - 1))

/-- Uniform Lipschitz constant for `halfLinearVolterraSlope` on the radius-`1/2` ball around `-1`.
-/
def halfLinearVolterraLipConst (p lam₁ lam₂ c₁ c₂ : ℝ) : ℝ :=
  (1 / (p - 1)) * max (halfLinearVolterraCMin p lam₁ c₁ c₂ ^ (1 / (p - 1) - 1))
      (halfLinearVolterraCMax p lam₂ c₁ c₂ ^ (1 / (p - 1) - 1)) *
    (c₂ / c₁ * lam₂ * ((p - 1) * max ((1 / 2 : ℝ) ^ (p - 2)) ((3 / 2 : ℝ) ^ (p - 2))))

theorem halfLinearVolterraCMin_pos {p lam₁ c₁ c₂ : ℝ} (hlam₁ : 0 < lam₁) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) : 0 < halfLinearVolterraCMin p lam₁ c₁ c₂ := by
  unfold halfLinearVolterraCMin; positivity

theorem halfLinearVolterraCMax_nonneg {p lam₂ c₁ c₂ : ℝ} (hlam₂ : 0 < lam₂) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) : 0 ≤ halfLinearVolterraCMax p lam₂ c₁ c₂ := by
  unfold halfLinearVolterraCMax; positivity

theorem halfLinearVolterraCMin_le_CMax {p lam₁ lam₂ c₁ c₂ : ℝ} (hp : 1 < p) (hlam₁ : 0 < lam₁)
    (hlam : lam₁ ≤ lam₂) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) :
    halfLinearVolterraCMin p lam₁ c₁ c₂ ≤ halfLinearVolterraCMax p lam₂ c₁ c₂ := by
  unfold halfLinearVolterraCMin halfLinearVolterraCMax; have hc₂ : 0 < c₂ := hc₁.trans_le hc
  exact mul_le_mul ((div_le_div_iff₀ hc₂ hc₁).mpr (by nlinarith))
    (mul_le_mul hlam (rpow_le_rpow (by norm_num) (by norm_num) (sub_pos.mpr hp).le)
      (by positivity) (hlam₁.trans_le hlam).le) (by positivity) (div_pos hc₂ hc₁).le

theorem halfLinearVolterraLipConst_nonneg {p lam₁ lam₂ c₁ c₂ : ℝ} (hp : 1 < p) (hlam₁ : 0 < lam₁)
    (hlam : lam₁ ≤ lam₂) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) :
    0 ≤ halfLinearVolterraLipConst p lam₁ lam₂ c₁ c₂ := by
  unfold halfLinearVolterraLipConst; have hc₂ : 0 < c₂ := hc₁.trans_le hc
  have hp1 : 0 < p - 1 := sub_pos.mpr hp; have hlam₂ : 0 < lam₂ := hlam₁.trans_le hlam
  have h1 : 0 ≤ max (halfLinearVolterraCMin p lam₁ c₁ c₂ ^ (1 / (p - 1) - 1))
      (halfLinearVolterraCMax p lam₂ c₁ c₂ ^ (1 / (p - 1) - 1)) :=
    le_trans (rpow_nonneg (halfLinearVolterraCMin_pos (p := p) hlam₁ hc₁ hc₂).le _)
      (le_max_left _ _)
  have h2 : 0 ≤ max ((1 / 2 : ℝ) ^ (p - 2)) ((3 / 2 : ℝ) ^ (p - 2)) :=
    le_trans (by positivity) (le_max_left _ _)
  positivity

/-- Two-sided geometric bounds on `ODE.halfLinearVolterraAvg` on `(a, δ]`. -/
theorem halfLinearVolterraAvg_bounds {p lam lam₁ lam₂ γ a δ c₁ c₂ : ℝ} (hp : 1 < p)
    (hlam₁ : 0 < lam₁) (hlam_l : lam₁ ≤ lam) (hlam_u : lam ≤ lam₂) (hγ : 0 ≤ γ) (ha : 0 ≤ a)
    (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) {h v : ℝ → ℝ} (hh_c : ContinuousOn h (Icc 0 δ))
    (hh_b : ∀ r ∈ Icc 0 δ, c₁ ≤ h r ∧ h r ≤ c₂) (hv_c : ContinuousOn v (Icc 0 δ))
    (hv_b : ∀ r ∈ Icc 0 δ, v r ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2))) {s : ℝ} (hs : s ∈ Ioc a δ) :
    halfLinearVolterraCMin p lam₁ c₁ c₂ * halfLinearVolterraGeom γ a s ≤
      halfLinearVolterraAvg p lam γ a h v s ∧
    halfLinearVolterraAvg p lam γ a h v s ≤
      halfLinearVolterraCMax p lam₂ c₁ c₂ * halfLinearVolterraGeom γ a s := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp; have hc₂ : 0 < c₂ := hc₁.trans_le hc
  have hlam : 0 < lam := hlam₁.trans_le hlam_l; have hs0 : 0 < s := ha.trans_lt hs.1
  have hs_m : s ∈ Icc 0 δ := ⟨hs0.le, hs.2⟩; have hsub : Icc a s ⊆ Icc 0 δ := Icc_subset_Icc ha hs.2
  have h_rpow : IntervalIntegrable (fun r : ℝ ↦ r ^ γ) volume a s :=
    ((continuousOn_rpow_Ici hγ).mono
      (hsub.trans Icc_subset_Ici_self)).intervalIntegrable_of_Icc hs.1.le
  have h_G : IntervalIntegrable (fun r ↦ r ^ γ * h r * (-lam * signedPower p (v r))) volume a s :=
    ((((continuousOn_rpow_Ici hγ).mono (hsub.trans Icc_subset_Ici_self)).mul (hh_c.mono hsub)).mul
      (continuousOn_const.mul ((continuous_signedPower hp).comp_continuousOn
        (hv_c.mono hsub)))).intervalIntegrable_of_Icc hs.1.le
  have hpt : ∀ r ∈ Icc a s,
      c₁ * (lam₁ * (1 / 2 : ℝ) ^ (p - 1)) * r ^ γ ≤ r ^ γ * h r * (-lam * signedPower p (v r)) ∧
      r ^ γ * h r * (-lam * signedPower p (v r)) ≤
        c₂ * (lam₂ * (3 / 2 : ℝ) ^ (p - 1)) * r ^ γ := fun r hr ↦ by
    have hr' := hsub hr; have hvr := hv_b r hr'
    rw [show -lam * signedPower p (v r) = lam * (-v r) ^ (p - 1) by
      rw [signedPower_of_neg p (by linarith [hvr.2])]; ring]
    have hlo : lam₁ * (1 / 2 : ℝ) ^ (p - 1) ≤ lam * (-v r) ^ (p - 1) := mul_le_mul hlam_l
      (rpow_le_rpow (by norm_num) (by linarith [hvr.2]) hp1.le) (by positivity) hlam.le
    have hhi : lam * (-v r) ^ (p - 1) ≤ lam₂ * (3 / 2 : ℝ) ^ (p - 1) := mul_le_mul hlam_u
      (rpow_le_rpow (by linarith [hvr.2]) (by linarith [hvr.1]) hp1.le)
      (rpow_nonneg (by linarith [hvr.2]) _) (hlam.trans_le hlam_u).le
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul (hh_b r hr').1 hlo
      (by positivity) (hc₁.trans_le (hh_b r hr').1).le) (rpow_nonneg hr'.1 γ)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul (hh_b r hr').2 hhi
      (mul_nonneg hlam.le (rpow_nonneg (by linarith [hvr.2]) _)) hc₂.le) (rpow_nonneg hr'.1 γ)
    exact ⟨by linarith, by linarith⟩
  have hint_lo : c₁ * (lam₁ * (1 / 2 : ℝ) ^ (p - 1)) * ∫ r in a..s, r ^ γ ≤
      ∫ r in a..s, r ^ γ * h r * (-lam * signedPower p (v r)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hs.1.le (h_rpow.const_mul _) h_G fun r hr ↦ (hpt r hr).1
  have hint_hi : ∫ r in a..s, r ^ γ * h r * (-lam * signedPower p (v r)) ≤
      c₂ * (lam₂ * (3 / 2 : ℝ) ^ (p - 1)) * ∫ r in a..s, r ^ γ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hs.1.le h_G (h_rpow.const_mul _) fun r hr ↦ (hpt r hr).2
  have hμ_lo : c₁ * s ^ γ ≤ s ^ γ * h s := by
    rw [mul_comm (s ^ γ)]; exact mul_le_mul_of_nonneg_right (hh_b s hs_m).1 (rpow_nonneg hs0.le γ)
  have hμ_hi : s ^ γ * h s ≤ c₂ * s ^ γ := by
    rw [mul_comm (s ^ γ)]; exact mul_le_mul_of_nonneg_right (hh_b s hs_m).2 (rpow_nonneg hs0.le γ)
  have hμ_p : 0 < s ^ γ * h s := mul_pos (rpow_pos_of_pos hs0 γ) (hc₁.trans_le (hh_b s hs_m).1)
  have hint_nn : 0 ≤ ∫ r in a..s, r ^ γ :=
    intervalIntegral.integral_nonneg hs.1.le fun r hr ↦ rpow_nonneg (ha.trans hr.1) γ
  simp only [halfLinearVolterraAvg, not_le.mpr hs.1, ↓reduceIte,
    ← integral_rpow_div_rpow hγ ha hs.1]
  refine ⟨?_, ?_⟩
  · calc halfLinearVolterraCMin p lam₁ c₁ c₂ * ((1 / s ^ γ) * ∫ r in a..s, r ^ γ)
        = (1 / (c₂ * s ^ γ)) * (c₁ * (lam₁ * (1 / 2 : ℝ) ^ (p - 1)) * ∫ r in a..s, r ^ γ) := by
            unfold halfLinearVolterraCMin; field_simp [hc₂.ne', (rpow_pos_of_pos hs0 γ).ne']
      _ ≤ _ := mul_le_mul (one_div_le_one_div_of_le hμ_p hμ_hi) hint_lo (by positivity)
            (one_div_pos.mpr hμ_p).le
  · calc _ ≤ (1 / (c₁ * s ^ γ)) * (c₂ * (lam₂ * (3 / 2 : ℝ) ^ (p - 1)) * ∫ r in a..s, r ^ γ) :=
            mul_le_mul (one_div_le_one_div_of_le (mul_pos hc₁ (rpow_pos_of_pos hs0 γ)) hμ_lo)
              hint_hi (le_trans (by positivity) hint_lo)
              (one_div_pos.mpr (mul_pos hc₁ (rpow_pos_of_pos hs0 γ))).le
      _ = halfLinearVolterraCMax p lam₂ c₁ c₂ * ((1 / s ^ γ) * ∫ r in a..s, r ^ γ) := by
            unfold halfLinearVolterraCMax; field_simp [hc₁.ne', (rpow_pos_of_pos hs0 γ).ne']

theorem halfLinearVolterraAvg_nonneg {p lam γ a δ c₁ c₂ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hγ : 0 ≤ γ) (ha : 0 ≤ a) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) {h v : ℝ → ℝ}
    (hh_c : ContinuousOn h (Icc 0 δ)) (hh_b : ∀ r ∈ Icc 0 δ, c₁ ≤ h r ∧ h r ≤ c₂)
    (hv_c : ContinuousOn v (Icc 0 δ))
    (hv_b : ∀ r ∈ Icc 0 δ, v r ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2)))
    {s : ℝ} (hs : s ∈ Icc 0 δ) : 0 ≤ halfLinearVolterraAvg p lam γ a h v s := by
  by_cases hsa : s ≤ a
  · simp [halfLinearVolterraAvg, hsa]
  · exact le_trans (mul_nonneg (halfLinearVolterraCMin_pos (p := p) hlam hc₁ (hc₁.trans_le hc)).le
      (halfLinearVolterraGeom_pos hγ ha (lt_of_not_ge hsa)).le)
      (halfLinearVolterraAvg_bounds hp hlam le_rfl le_rfl hγ ha hc₁ hc hh_c hh_b hv_c hv_b
        ⟨lt_of_not_ge hsa, hs.2⟩).1

theorem continuousOn_halfLinearVolterraSlope {p lam γ a δ c₁ c₂ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hγ : 0 ≤ γ) (ha : 0 ≤ a) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) {h v : ℝ → ℝ}
    (hh_c : ContinuousOn h (Icc 0 δ)) (hh_b : ∀ r ∈ Icc 0 δ, c₁ ≤ h r ∧ h r ≤ c₂)
    (hv_c : ContinuousOn v (Icc 0 δ))
    (hv_b : ∀ r ∈ Icc 0 δ, v r ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2))) :
    ContinuousOn (halfLinearVolterraSlope p lam γ a h v) (Icc 0 δ) := by
  refine ContinuousOn.rpow_const (fun s hs ↦ ?_)
    fun _ _ ↦ Or.inr (one_div_pos.mpr (sub_pos.mpr hp)).le
  rcases lt_trichotomy s a with hlt | rfl | hgt
  · exact (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
      (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with r hr
          simp [halfLinearVolterraAvg, hr.le]) (by simp [halfLinearVolterraAvg, hlt.le])
  · rw [ContinuousWithinAt, show halfLinearVolterraAvg p lam γ s h v s = 0 by
        simp [halfLinearVolterraAvg],
      show Icc 0 δ = (Icc 0 δ ∩ Iic s) ∪ (Icc 0 δ ∩ Ioi s) by
        ext r; simp only [mem_union, mem_inter_iff, mem_Iic, mem_Ioi]
        rcases le_or_gt r s with h | h <;> simp [h],
      nhdsWithin_union, tendsto_sup]
    have hhi_t : Tendsto (fun r ↦ halfLinearVolterraCMax p lam c₁ c₂ * halfLinearVolterraGeom γ s r)
        (𝓝[>] s) (𝓝 0) := by
      simpa only [mul_zero] using Tendsto.const_mul (halfLinearVolterraCMax p lam c₁ c₂)
        (tendsto_halfLinearVolterraGeom_nhdsGT hγ ha)
    refine ⟨tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hle : r ≤ s := hr.2; simp only [halfLinearVolterraAvg, hle, ↓reduceIte]),
      squeeze_zero'
        (by filter_upwards [self_mem_nhdsWithin] with r hr
            exact halfLinearVolterraAvg_nonneg hp hlam hγ ha hc₁ hc hh_c hh_b hv_c hv_b hr.1)
        (by filter_upwards [self_mem_nhdsWithin] with r hr
            exact (halfLinearVolterraAvg_bounds hp hlam le_rfl le_rfl hγ ha hc₁ hc hh_c hh_b
              hv_c hv_b ⟨hr.2, hr.1.2⟩).2)
        (hhi_t.mono_left (nhdsWithin_mono s inter_subset_right))⟩
  · let G : ℝ → ℝ := fun r ↦ r ^ γ * h r * (-lam * signedPower p (v r))
    have hG_c : ContinuousOn G (Icc 0 δ) :=
      ((continuousOn_rpow_Ici hγ).mono Icc_subset_Ici_self |>.mul hh_c).mul
        (continuousOn_const.mul ((continuous_signedPower hp).comp_continuousOn hv_c))
    have hδ0 : 0 ≤ δ := ha.trans (hgt.le.trans hs.2)
    have hprim := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (b₁ := 0)
      (b₂ := δ) (a := a) (hG_c.intervalIntegrable_of_Icc hδ0)
      (by rw [uIcc_of_le hδ0]; exact ⟨ha, hgt.le.trans hs.2⟩)
    rw [uIcc_of_le hδ0] at hprim
    have hμ_c : ContinuousWithinAt (fun r ↦ 1 / (r ^ γ * h r)) (Icc 0 δ) s :=
      continuousWithinAt_const.div (((continuousOn_rpow_Ici hγ).mono
        Icc_subset_Ici_self).continuousWithinAt hs |>.mul (hh_c.continuousWithinAt hs))
        (mul_pos (rpow_pos_of_pos (ha.trans_lt hgt) γ) (hc₁.trans_le (hh_b s hs).1)).ne'
    exact (hμ_c.mul (hprim.continuousWithinAt hs)).congr_of_eventuallyEq
      (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with r hr
          simp [halfLinearVolterraAvg, not_le.mpr hr, G])
      (by simp [halfLinearVolterraAvg, not_le.mpr hgt, G])

theorem halfLinearVolterraSlope_le {p lam lam₂ γ a δ c₁ c₂ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hlam_u : lam ≤ lam₂) (hγ : 0 ≤ γ) (ha : 0 ≤ a) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    {h v : ℝ → ℝ} (hh_c : ContinuousOn h (Icc 0 δ))
    (hh_b : ∀ r ∈ Icc 0 δ, c₁ ≤ h r ∧ h r ≤ c₂) (hv_c : ContinuousOn v (Icc 0 δ))
    (hv_b : ∀ r ∈ Icc 0 δ, v r ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2))) {s : ℝ} (hs : s ∈ Icc 0 δ) :
    halfLinearVolterraSlope p lam γ a h v s ≤
      (halfLinearVolterraCMax p lam₂ c₁ c₂ * δ) ^ (1 / (p - 1)) := by
  have hr : 0 < 1 / (p - 1) := one_div_pos.mpr (sub_pos.mpr hp)
  have hcm := halfLinearVolterraCMax_nonneg (p := p) (hlam.trans_le hlam_u) hc₁ (hc₁.trans_le hc)
  by_cases hsa : s ≤ a
  · simp only [halfLinearVolterraSlope, halfLinearVolterraAvg, hsa, ↓reduceIte,
      Real.zero_rpow hr.ne']
    exact rpow_nonneg (mul_nonneg hcm (hs.1.trans hs.2)) _
  · exact rpow_le_rpow (halfLinearVolterraAvg_nonneg hp hlam hγ ha hc₁ hc hh_c hh_b hv_c hv_b hs)
      ((halfLinearVolterraAvg_bounds hp hlam le_rfl hlam_u hγ ha hc₁ hc hh_c hh_b hv_c hv_b
        ⟨lt_of_not_ge hsa, hs.2⟩).2.trans (mul_le_mul_of_nonneg_left
        ((halfLinearVolterraGeom_le hγ ha (lt_of_not_ge hsa)).trans hs.2) hcm)) hr.le

/-- Uniform Lipschitz bound for `ODE.halfLinearVolterraSlope` with singular-weight cancellation
`g^{(2 - p)/(p - 1)} * g = g^{1/(p - 1)} ≤ δ^{1/(p - 1)}`. -/
theorem abs_halfLinearVolterraSlope_sub_le {p lam lam₁ lam₂ γ a δ c₁ c₂ D : ℝ} (hp : 1 < p)
    (hlam₁ : 0 < lam₁) (hlam_l : lam₁ ≤ lam) (hlam_u : lam ≤ lam₂) (hγ : 0 ≤ γ) (ha : 0 ≤ a)
    (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) {h v₁ v₂ : ℝ → ℝ} (hh_c : ContinuousOn h (Icc 0 δ))
    (hh_b : ∀ r ∈ Icc 0 δ, c₁ ≤ h r ∧ h r ≤ c₂) (hv₁_c : ContinuousOn v₁ (Icc 0 δ))
    (hv₂_c : ContinuousOn v₂ (Icc 0 δ))
    (hv₁_b : ∀ r ∈ Icc 0 δ, v₁ r ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2)))
    (hv₂_b : ∀ r ∈ Icc 0 δ, v₂ r ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2)))
    (hD : 0 ≤ D) (hdist : ∀ r ∈ Icc 0 δ, |v₁ r - v₂ r| ≤ D) {s : ℝ} (hs : s ∈ Icc 0 δ) :
    |halfLinearVolterraSlope p lam γ a h v₁ s - halfLinearVolterraSlope p lam γ a h v₂ s| ≤
      halfLinearVolterraLipConst p lam₁ lam₂ c₁ c₂ * δ ^ (1 / (p - 1)) * D := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp; have hr : 0 < 1 / (p - 1) := one_div_pos.mpr hp1
  have hlam : 0 < lam := hlam₁.trans_le hlam_l; have hc₂ : 0 < c₂ := hc₁.trans_le hc
  have hlip_nn := halfLinearVolterraLipConst_nonneg hp hlam₁ (hlam_l.trans hlam_u) hc₁ hc
  by_cases hsa : s ≤ a
  · simp only [halfLinearVolterraSlope, halfLinearVolterraAvg, hsa, ↓reduceIte, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hlip_nn (rpow_nonneg (hs.1.trans hs.2) _)) hD
  · have hlt : a < s := lt_of_not_ge hsa; have hs0 : 0 < s := ha.trans_lt hlt
    have hg_p := halfLinearVolterraGeom_pos hγ ha hlt
    have hg_le := (halfLinearVolterraGeom_le hγ ha hlt).trans hs.2
    have hcm_p := halfLinearVolterraCMin_pos (p := p) hlam₁ hc₁ hc₂
    have hcm_le := halfLinearVolterraCMin_le_CMax hp hlam₁ (hlam_l.trans hlam_u) hc₁ hc
    have havg : |halfLinearVolterraAvg p lam γ a h v₁ s - halfLinearVolterraAvg p lam γ a h v₂ s| ≤
        (c₂ / c₁ * lam₂ * ((p - 1) * max ((1 / 2 : ℝ) ^ (p - 2)) ((3 / 2 : ℝ) ^ (p - 2)))) *
          halfLinearVolterraGeom γ a s * D := by
      have hsub : Icc a s ⊆ Icc 0 δ := Icc_subset_Icc ha hs.2
      let Lp := (p - 1) * max ((1 / 2 : ℝ) ^ (p - 2)) ((3 / 2 : ℝ) ^ (p - 2))
      have hLp : 0 ≤ Lp := mul_nonneg hp1.le (le_trans (by positivity) (le_max_left _ _))
      have hint : ∀ v : ℝ → ℝ, ContinuousOn v (Icc 0 δ) →
          IntervalIntegrable (fun r ↦ r ^ γ * h r * (-lam * signedPower p (v r))) volume a s :=
        fun v hv ↦ ((((continuousOn_rpow_Ici hγ).mono (hsub.trans Icc_subset_Ici_self)).mul
          (hh_c.mono hsub)).mul (continuousOn_const.mul
          ((continuous_signedPower hp).comp_continuousOn (hv.mono hsub)))).intervalIntegrable_of_Icc
          hlt.le
      have hdiff : halfLinearVolterraAvg p lam γ a h v₁ s -
            halfLinearVolterraAvg p lam γ a h v₂ s =
          (1 / (s ^ γ * h s)) * ∫ r in a..s,
            r ^ γ * h r * (-lam * (signedPower p (v₁ r) - signedPower p (v₂ r))) := by
        simp only [halfLinearVolterraAvg, not_le.mpr hlt, ↓reduceIte, ← mul_sub,
          ← intervalIntegral.integral_sub (hint v₁ hv₁_c) (hint v₂ hv₂_c)]
      rw [hdiff, abs_mul, abs_of_pos (one_div_pos.mpr (mul_pos (rpow_pos_of_pos hs0 γ)
        (hc₁.trans_le (hh_b s hs).1)))]
      have hint_bd : |∫ r in a..s,
            r ^ γ * h r * (-lam * (signedPower p (v₁ r) - signedPower p (v₂ r)))| ≤
          c₂ * lam₂ * Lp * D * ∫ r in a..s, r ^ γ := by
        rw [← intervalIntegral.integral_const_mul]
        have hrp : IntervalIntegrable (fun r : ℝ ↦ r ^ γ) volume a s :=
          ((continuousOn_rpow_Ici hγ).mono
            (hsub.trans Icc_subset_Ici_self)).intervalIntegrable_of_Icc hlt.le
        refine (intervalIntegral.abs_integral_le_integral_abs hlt.le).trans
          (intervalIntegral.integral_mono_on hlt.le
            ((((hint v₁ hv₁_c).sub (hint v₂ hv₂_c)).congr fun _ _ ↦ by ring).abs)
            (hrp.const_mul _) fun r hr ↦ ?_)
        have hr' := hsub hr
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hlam,
          abs_of_nonneg (rpow_nonneg hr'.1 γ), abs_of_pos (hc₁.trans_le (hh_b r hr').1)]
        have h1 := (abs_signedPower_sub_le_on_neg_ball hp (hv₁_b r hr') (hv₂_b r hr')).trans
          (mul_le_mul_of_nonneg_left (hdist r hr') hLp)
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul (hh_b r hr').2
          (mul_le_mul hlam_u h1 (abs_nonneg _) (hlam.trans_le hlam_u).le) (by positivity) hc₂.le)
          (rpow_nonneg hr'.1 γ)
        linarith
      have hμ_lo : c₁ * s ^ γ ≤ s ^ γ * h s := by
        rw [mul_comm (s ^ γ)]; exact mul_le_mul_of_nonneg_right (hh_b s hs).1 (rpow_nonneg hs0.le γ)
      have hpos1 := mul_pos hc₁ (rpow_pos_of_pos hs0 γ)
      refine (mul_le_mul (one_div_le_one_div_of_le hpos1 hμ_lo) hint_bd (abs_nonneg _)
        (one_div_pos.mpr hpos1).le).trans_eq ?_
      rw [← integral_rpow_div_rpow hγ ha hlt]; field_simp [hc₁.ne', (rpow_pos_of_pos hs0 γ).ne']
      dsimp only [Lp]; ring
    have hmvt := abs_rpow_sub_rpow_le (r := 1 / (p - 1)) (mul_pos hcm_p hg_p)
      (halfLinearVolterraAvg_bounds hp hlam₁ hlam_l hlam_u hγ ha hc₁ hc hh_c hh_b hv₁_c hv₁_b
        ⟨hlt, hs.2⟩)
      (halfLinearVolterraAvg_bounds hp hlam₁ hlam_l hlam_u hγ ha hc₁ hc hh_c hh_b hv₂_c hv₂_b
        ⟨hlt, hs.2⟩)
    rw [abs_of_pos hr, mul_rpow hcm_p.le hg_p.le, mul_rpow (hcm_p.trans_le hcm_le).le hg_p.le,
      ← max_mul_of_nonneg _ _ (rpow_nonneg hg_p.le _)] at hmvt
    have hfac : 0 ≤ 1 / (p - 1) * (max (halfLinearVolterraCMin p lam₁ c₁ c₂ ^ (1 / (p - 1) - 1))
        (halfLinearVolterraCMax p lam₂ c₁ c₂ ^ (1 / (p - 1) - 1)) *
        halfLinearVolterraGeom γ a s ^ (1 / (p - 1) - 1)) :=
      mul_nonneg hr.le (mul_nonneg (le_trans (rpow_nonneg hcm_p.le _) (le_max_left _ _))
        (rpow_nonneg hg_p.le _))
    refine hmvt.trans ((mul_le_mul_of_nonneg_left havg hfac).trans ?_)
    have hgr : halfLinearVolterraGeom γ a s ^ (1 / (p - 1) - 1) * halfLinearVolterraGeom γ a s =
        halfLinearVolterraGeom γ a s ^ (1 / (p - 1)) := by
      rw [← rpow_add_one hg_p.ne']; congr 1; ring
    have hrew : 1 / (p - 1) * (max (halfLinearVolterraCMin p lam₁ c₁ c₂ ^ (1 / (p - 1) - 1))
        (halfLinearVolterraCMax p lam₂ c₁ c₂ ^ (1 / (p - 1) - 1)) *
        halfLinearVolterraGeom γ a s ^ (1 / (p - 1) - 1)) *
        (c₂ / c₁ * lam₂ * ((p - 1) * max ((1 / 2 : ℝ) ^ (p - 2)) ((3 / 2 : ℝ) ^ (p - 2))) *
          halfLinearVolterraGeom γ a s * D) =
        halfLinearVolterraLipConst p lam₁ lam₂ c₁ c₂ *
          halfLinearVolterraGeom γ a s ^ (1 / (p - 1)) * D := by
      unfold halfLinearVolterraLipConst; rw [← hgr]; ring
    rw [hrew]; exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_le_rpow hg_p.le hg_le hr.le) hlip_nn) hD

/-- Choice of small uniform contraction radius `δ ∈ (0, δ₀]` depending only on `p, λ₁, λ₂, c₁, c₂`.
-/
theorem exists_small_halfLinearVolterra_delta {p lam₁ lam₂ c₁ c₂ δ₀ : ℝ} (hp : 1 < p)
    (hδ₀ : 0 < δ₀) :
    ∃ δ ∈ Ioc 0 δ₀, (halfLinearVolterraCMax p lam₂ c₁ c₂ * δ) ^ (1 / (p - 1)) * δ ≤ 1 / 2 ∧
      halfLinearVolterraLipConst p lam₁ lam₂ c₁ c₂ * δ ^ (1 / (p - 1)) * δ ≤ 1 / 2 := by
  have hr : 0 < 1 / (p - 1) := one_div_pos.mpr (sub_pos.mpr hp)
  have h1 : Tendsto (fun δ : ℝ ↦ (halfLinearVolterraCMax p lam₂ c₁ c₂ * δ) ^ (1 / (p - 1)) * δ)
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ ↦
        (halfLinearVolterraCMax p lam₂ c₁ c₂ * δ) ^ (1 / (p - 1))) :=
      (continuous_const.mul continuous_id).rpow_const fun _ ↦ Or.inr hr.le
    simpa only [id_eq, mul_zero, Real.zero_rpow hr.ne'] using
      ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).mul
        (tendsto_id.mono_left nhdsWithin_le_nhds)
  have h2 : Tendsto (fun δ : ℝ ↦ halfLinearVolterraLipConst p lam₁ lam₂ c₁ c₂ *
      δ ^ (1 / (p - 1)) * δ) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ ↦ δ ^ (1 / (p - 1))) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hr.le
    simpa only [id_eq, mul_zero, Real.zero_rpow hr.ne'] using
      (((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).const_mul _).mul
        (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hhalf : Iic (1 / 2 : ℝ) ∈ 𝓝 (0 : ℝ) := Iic_mem_nhds (by norm_num)
  obtain ⟨δ, hδ1, hδ2, hδp, hδlt⟩ := ((h1.eventually hhalf).and
    ((h2.eventually hhalf).and (inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hδ₀)))).exists
  exact ⟨δ, ⟨hδp, hδlt.le⟩, hδ1, hδ2⟩

end Estimates

/-! ### Section 2: Banach Contraction, Local Fixed-Point ODE, and Uniqueness -/

section Contraction

private def clampIcc (δ : ℝ) (hδ : 0 ≤ δ) (t : ℝ) : Icc (0 : ℝ) δ :=
  ⟨max 0 (min t δ), le_max_left _ _, max_le hδ (min_le_right _ _)⟩

private lemma continuous_clampIcc (δ : ℝ) (hδ : 0 ≤ δ) : Continuous (clampIcc δ hδ) :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

private lemma clampIcc_val_of_mem {δ : ℝ} (hδ : 0 ≤ δ) {t : ℝ} (ht : t ∈ Icc 0 δ) :
    (clampIcc δ hδ t : ℝ) = t := by simp [clampIcc, min_eq_left ht.2, max_eq_right ht.1]

private def extIcc {δ : ℝ} (hδ : 0 ≤ δ) (v : C(Icc (0 : ℝ) δ, ℝ)) (t : ℝ) : ℝ :=
  v (clampIcc δ hδ t)

private lemma continuous_extIcc {δ : ℝ} (hδ : 0 ≤ δ) (v : C(Icc (0 : ℝ) δ, ℝ)) :
    Continuous (extIcc hδ v) := v.continuous.comp (continuous_clampIcc δ hδ)

private lemma extIcc_eq_of_mem {δ : ℝ} (hδ : 0 ≤ δ) (v : C(Icc (0 : ℝ) δ, ℝ))
    {t : ℝ} (ht : t ∈ Icc 0 δ) : extIcc hδ v t = v ⟨t, ht⟩ := by
  simp only [extIcc]; congr 1; exact Subtype.ext (clampIcc_val_of_mem hδ ht)

private def volterraBall (δ : ℝ) : Set C(Icc (0 : ℝ) δ, ℝ) :=
  Metric.closedBall (ContinuousMap.const _ (-1 : ℝ)) (1 / 2)

private lemma mem_volterraBall_iff {δ : ℝ} {v : C(Icc (0 : ℝ) δ, ℝ)} :
    v ∈ volterraBall δ ↔ ∀ t : Icc (0 : ℝ) δ, v t ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2)) := by
  rw [volterraBall, Metric.mem_closedBall, ContinuousMap.dist_le (by norm_num)]
  refine forall_congr' fun t ↦ ?_
  rw [Real.dist_eq, ContinuousMap.const_apply, abs_le]
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma volterraBall_nonempty (δ : ℝ) : Nonempty (volterraBall δ) :=
  ⟨⟨ContinuousMap.const _ (-1 : ℝ), Metric.mem_closedBall_self (by norm_num)⟩⟩

private lemma volterraBall_completeSpace (δ : ℝ) : CompleteSpace (volterraBall δ) :=
  Metric.isClosed_closedBall.completeSpace_coe

private lemma halfLinearVolterraSlope_congr {p lam γ a δ : ℝ} (ha : 0 ≤ a) {h v₁ v₂ : ℝ → ℝ}
    (hEq : EqOn v₁ v₂ (Icc 0 δ)) {s : ℝ} (hs : s ∈ Icc 0 δ) :
    halfLinearVolterraSlope p lam γ a h v₁ s = halfLinearVolterraSlope p lam γ a h v₂ s := by
  simp only [halfLinearVolterraSlope, halfLinearVolterraAvg]; split_ifs with hsa
  · rfl
  · congr 2; apply intervalIntegral.integral_congr; intro r hr
    rw [uIcc_of_le (le_of_not_ge hsa)] at hr
    dsimp only; rw [hEq ⟨ha.trans hr.1, hr.2.trans hs.2⟩]

private def volterraBallMap {p lam lam₂ γ a δ c₁ c₂ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hlam_u : lam ≤ lam₂) (hγ : 0 ≤ γ) (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    {h : ℝ → ℝ} (hh_c : ContinuousOn h (Icc 0 δ)) (hh_b : ∀ r ∈ Icc 0 δ, c₁ ≤ h r ∧ h r ≤ c₂)
    (hself : (halfLinearVolterraCMax p lam₂ c₁ c₂ * δ) ^ (1 / (p - 1)) * δ ≤ 1 / 2)
    (v : volterraBall δ) : volterraBall δ :=
  let hv_b : ∀ r ∈ Icc 0 δ, extIcc hδ v.1 r ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2)) := fun r hr ↦ by
    rw [extIcc_eq_of_mem hδ v.1 hr]; exact mem_volterraBall_iff.mp v.2 ⟨r, hr⟩
  let hS_c := continuousOn_halfLinearVolterraSlope hp hlam hγ ha hc₁ hc hh_c hh_b
    (continuous_extIcc hδ v.1).continuousOn hv_b
  ⟨⟨fun t ↦ -1 + ∫ s in (0 : ℝ)..(t : ℝ), halfLinearVolterraSlope p lam γ a h (extIcc hδ v.1) s, by
      have hprim := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (b₁ := 0)
        (b₂ := δ) (a := 0) (hS_c.intervalIntegrable_of_Icc hδ)
        (by rw [uIcc_of_le hδ]; exact ⟨le_rfl, hδ⟩)
      rw [uIcc_of_le hδ] at hprim
      exact continuous_const.add (continuousOn_iff_continuous_domRestrict.mp hprim)⟩,
    mem_volterraBall_iff.mpr fun t ↦ by
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ),
          halfLinearVolterraSlope p lam γ a h (extIcc hδ v.1) s :=
        intervalIntegral.integral_nonneg t.2.1 fun s hs ↦ rpow_nonneg
          (halfLinearVolterraAvg_nonneg hp hlam hγ ha hc₁ hc hh_c hh_b
            (continuous_extIcc hδ v.1).continuousOn hv_b ⟨hs.1, hs.2.trans t.2.2⟩) _
      have hhi : ∫ s in (0 : ℝ)..(t : ℝ),
          halfLinearVolterraSlope p lam γ a h (extIcc hδ v.1) s ≤ 1 / 2 := by
        have h1 := intervalIntegral.integral_mono_on t.2.1
          ((hS_c.mono (Icc_subset_Icc_right t.2.2)).intervalIntegrable_of_Icc t.2.1)
          (intervalIntegrable_const (μ := volume)) fun s hs ↦
            halfLinearVolterraSlope_le hp hlam hlam_u hγ ha hc₁ hc hh_c hh_b
              (continuous_extIcc hδ v.1).continuousOn hv_b ⟨hs.1, hs.2.trans t.2.2⟩
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left t.2.2 (rpow_nonneg (mul_nonneg
          (halfLinearVolterraCMax_nonneg (p := p) (hlam.trans_le hlam_u) hc₁ (hc₁.trans_le hc)) hδ)
          _)).trans hself)
      exact ⟨by dsimp; linarith, by dsimp; linarith⟩⟩

private lemma contractingWith_volterraBallMap {p lam lam₁ lam₂ γ a δ c₁ c₂ : ℝ} (hp : 1 < p)
    (hlam₁ : 0 < lam₁) (hlam_l : lam₁ ≤ lam) (hlam_u : lam ≤ lam₂) (hγ : 0 ≤ γ) (ha : 0 ≤ a)
    (hδ : 0 ≤ δ) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) {h : ℝ → ℝ} (hh_c : ContinuousOn h (Icc 0 δ))
    (hh_b : ∀ r ∈ Icc 0 δ, c₁ ≤ h r ∧ h r ≤ c₂)
    (hself : (halfLinearVolterraCMax p lam₂ c₁ c₂ * δ) ^ (1 / (p - 1)) * δ ≤ 1 / 2)
    (hcon : halfLinearVolterraLipConst p lam₁ lam₂ c₁ c₂ * δ ^ (1 / (p - 1)) * δ ≤ 1 / 2) :
    ContractingWith (1 / 2 : ℝ≥0)
      (volterraBallMap hp (hlam₁.trans_le hlam_l) hlam_u hγ ha hδ hc₁ hc hh_c hh_b hself) := by
  have hlam : 0 < lam := hlam₁.trans_le hlam_l
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
  change dist (volterraBallMap hp hlam hlam_u hγ ha hδ hc₁ hc hh_c hh_b hself v₁).1
      (volterraBallMap hp hlam hlam_u hγ ha hδ hc₁ hc hh_c hh_b hself v₂).1 ≤
    (1 / 2 : ℝ) * dist v₁.1 v₂.1
  rw [ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
  intro t; rw [Real.dist_eq]
  have hv₁_b : ∀ r ∈ Icc 0 δ, extIcc hδ v₁.1 r ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2)) := fun r hr ↦ by
    rw [extIcc_eq_of_mem hδ v₁.1 hr]; exact mem_volterraBall_iff.mp v₁.2 ⟨r, hr⟩
  have hv₂_b : ∀ r ∈ Icc 0 δ, extIcc hδ v₂.1 r ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2)) := fun r hr ↦ by
    rw [extIcc_eq_of_mem hδ v₂.1 hr]; exact mem_volterraBall_iff.mp v₂.2 ⟨r, hr⟩
  have hS₁ := continuousOn_halfLinearVolterraSlope hp hlam hγ ha hc₁ hc hh_c hh_b
    (continuous_extIcc hδ v₁.1).continuousOn hv₁_b
  have hS₂ := continuousOn_halfLinearVolterraSlope hp hlam hγ ha hc₁ hc hh_c hh_b
    (continuous_extIcc hδ v₂.1).continuousOn hv₂_b
  have hdist : ∀ r ∈ Icc 0 δ, |extIcc hδ v₁.1 r - extIcc hδ v₂.1 r| ≤ dist v₁.1 v₂.1 :=
    fun r hr ↦ by
      rw [extIcc_eq_of_mem hδ v₁.1 hr, extIcc_eq_of_mem hδ v₂.1 hr, ← Real.dist_eq]
      exact ContinuousMap.dist_apply_le_dist (f := v₁.1) (g := v₂.1) ⟨r, hr⟩
  change |(-1 + ∫ s in (0 : ℝ)..(t : ℝ), halfLinearVolterraSlope p lam γ a h (extIcc hδ v₁.1) s) -
      (-1 + ∫ s in (0 : ℝ)..(t : ℝ), halfLinearVolterraSlope p lam γ a h (extIcc hδ v₂.1) s)| ≤ _
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
    ((hS₁.mono (Icc_subset_Icc_right t.2.2)).intervalIntegrable_of_Icc t.2.1)
    ((hS₂.mono (Icc_subset_Icc_right t.2.2)).intervalIntegrable_of_Icc t.2.1)]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ))
    (C := halfLinearVolterraLipConst p lam₁ lam₂ c₁ c₂ * δ ^ (1 / (p - 1)) * dist v₁.1 v₂.1)
    fun s hs ↦ by
      rw [Real.norm_eq_abs]; rw [uIoc_of_le t.2.1] at hs
      exact abs_halfLinearVolterraSlope_sub_le hp hlam₁ hlam_l hlam_u hγ ha hc₁ hc hh_c hh_b
        (continuous_extIcc hδ v₁.1).continuousOn (continuous_extIcc hδ v₂.1).continuousOn
        hv₁_b hv₂_b dist_nonneg hdist ⟨hs.1.le, hs.2.trans t.2.2⟩
  simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.2.1] at hbd
  have hnn : 0 ≤ halfLinearVolterraLipConst p lam₁ lam₂ c₁ c₂ * δ ^ (1 / (p - 1)) *
      dist v₁.1 v₂.1 :=
    mul_nonneg (mul_nonneg (halfLinearVolterraLipConst_nonneg hp hlam₁ (hlam_l.trans hlam_u) hc₁ hc)
      (rpow_nonneg hδ (1 / (p - 1)))) dist_nonneg
  calc _ ≤ _ := hbd
    _ ≤ halfLinearVolterraLipConst p lam₁ lam₂ c₁ c₂ * δ ^ (1 / (p - 1)) * dist v₁.1 v₂.1 * δ :=
        mul_le_mul_of_nonneg_left t.2.2 hnn
    _ = (halfLinearVolterraLipConst p lam₁ lam₂ c₁ c₂ * δ ^ (1 / (p - 1)) * δ) *
          dist v₁.1 v₂.1 := by ring
    _ ≤ (1 / 2 : ℝ) * dist v₁.1 v₂.1 := mul_le_mul_of_nonneg_right hcon dist_nonneg

/-- **Local existence of a `C^1` Volterra fixed-point solution on `[0, δ]`** solving the divergence
half-linear ODE on `(a, δ)` with `w = -1`, `w' = 0` on `[0, a]` and `w' > 0` on `(a, δ)`. -/
theorem exists_halfLinearVolterra_localSol {p lam lam₁ lam₂ γ a δ c₁ c₂ : ℝ} (hp : 1 < p)
    (hlam₁ : 0 < lam₁) (hlam_l : lam₁ ≤ lam) (hlam_u : lam ≤ lam₂) (hγ : 0 ≤ γ) (ha : 0 ≤ a)
    (hδ : 0 < δ) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) {h : ℝ → ℝ} (hh_c : ContinuousOn h (Icc 0 δ))
    (hh_b : ∀ r ∈ Icc 0 δ, c₁ ≤ h r ∧ h r ≤ c₂)
    (hself : (halfLinearVolterraCMax p lam₂ c₁ c₂ * δ) ^ (1 / (p - 1)) * δ ≤ 1 / 2)
    (hcon : halfLinearVolterraLipConst p lam₁ lam₂ c₁ c₂ * δ ^ (1 / (p - 1)) * δ ≤ 1 / 2) :
    ∃ w : ℝ → ℝ, Continuous (deriv w) ∧ (∀ t : ℝ, HasDerivAt w (deriv w t) t) ∧
      (∀ t ∈ Icc 0 δ, w t ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2)) ∧
        w t = -1 + ∫ s in (0 : ℝ)..t, halfLinearVolterraSlope p lam γ a h w s ∧
        deriv w t = halfLinearVolterraSlope p lam γ a h w t) ∧
      (∀ t ∈ Icc 0 a, t ≤ δ → w t = -1 ∧ deriv w t = 0) ∧
      (∀ t ∈ Ioo a δ, 0 < deriv w t ∧
        HasDerivAt (fun s ↦ s ^ γ * h s * signedPower p (deriv w s))
          (-lam * (t ^ γ * h t) * signedPower p (w t)) t) := by
  have hlam : 0 < lam := hlam₁.trans_le hlam_l
  have hr : 0 < 1 / (p - 1) := one_div_pos.mpr (sub_pos.mpr hp)
  let _ := volterraBall_nonempty δ; let _ := volterraBall_completeSpace δ
  let hTmap := contractingWith_volterraBallMap hp hlam₁ hlam_l hlam_u hγ ha hδ.le hc₁ hc hh_c hh_b
    hself hcon
  let v := hTmap.fixedPoint _
  have hv_b : ∀ r ∈ Icc 0 δ, extIcc hδ.le v.1 r ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2)) := fun r hr' ↦ by
    rw [extIcc_eq_of_mem hδ.le v.1 hr']; exact mem_volterraBall_iff.mp v.2 ⟨r, hr'⟩
  have hS_c := continuousOn_halfLinearVolterraSlope hp hlam hγ ha hc₁ hc hh_c hh_b
    (continuous_extIcc hδ.le v.1).continuousOn hv_b
  let D : ℝ → ℝ := fun s ↦ halfLinearVolterraSlope p lam γ a h (extIcc hδ.le v.1)
    (clampIcc δ hδ.le s : ℝ)
  let w : ℝ → ℝ := fun t ↦ -1 + ∫ s in (0 : ℝ)..t, D s
  have hD_c : Continuous D := hS_c.comp_continuous
    (continuous_subtype_val.comp (continuous_clampIcc δ hδ.le)) fun s ↦ (clampIcc δ hδ.le s).2
  have hw_d : ∀ t : ℝ, HasDerivAt w (D t) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hD_c.intervalIntegrable 0 t)
      (hD_c.stronglyMeasurableAtFilter volume (𝓝 t)) hD_c.continuousAt).const_add (-1 : ℝ)
  have hdw_eq : deriv w = D := funext fun t ↦ (hw_d t).deriv
  have hD_eq : ∀ s ∈ Icc 0 δ, D s = halfLinearVolterraSlope p lam γ a h (extIcc hδ.le v.1) s :=
    fun s hs ↦ by simp only [D, clampIcc_val_of_mem hδ.le hs]
  have hw_eq : EqOn w (extIcc hδ.le v.1) (Icc 0 δ) := fun t ht ↦ by
    have hv_eq := congrArg (fun u : volterraBall δ ↦ u.1 ⟨t, ht⟩) hTmap.fixedPoint_isFixedPt
    rw [extIcc_eq_of_mem hδ.le v.1 ht, ← hv_eq]
    dsimp only [w, volterraBallMap, ContinuousMap.coe_mk]
    congr 1; apply intervalIntegral.integral_congr; intro s hs
    rw [uIcc_of_le ht.1] at hs; exact hD_eq s ⟨hs.1, hs.2.trans ht.2⟩
  refine ⟨w, by rwa [hdw_eq], fun t ↦ by rw [hdw_eq]; exact hw_d t, fun t ht ↦ ?_,
    fun t ht htδ ↦ ?_, fun t ht ↦ ?_⟩
  · refine ⟨by rw [hw_eq ht]; exact hv_b t ht, ?_, ?_⟩
    · dsimp only [w]; congr 1; apply intervalIntegral.integral_congr; intro s hs
      rw [uIcc_of_le ht.1] at hs
      rw [hD_eq s ⟨hs.1, hs.2.trans ht.2⟩,
        halfLinearVolterraSlope_congr ha hw_eq.symm ⟨hs.1, hs.2.trans ht.2⟩]
    · rw [hdw_eq, hD_eq t ht, halfLinearVolterraSlope_congr ha hw_eq.symm ht]
  · have hD0 : ∀ s ∈ Icc 0 t, D s = 0 := fun s hs ↦ by
      rw [hD_eq s ⟨hs.1, hs.2.trans htδ⟩]
      simp only [halfLinearVolterraSlope, halfLinearVolterraAvg, hs.2.trans ht.2, ↓reduceIte,
        Real.zero_rpow hr.ne']
    refine ⟨?_, by rw [hdw_eq]; exact hD0 t ⟨ht.1, le_rfl⟩⟩
    dsimp only [w]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
      (fun s hs ↦ by rw [uIcc_of_le ht.1] at hs; exact hD0 s hs),
      intervalIntegral.integral_zero, add_zero]
  · have ht_m : t ∈ Icc 0 δ := ⟨ha.trans ht.1.le, ht.2.le⟩
    have havg_p : 0 < halfLinearVolterraAvg p lam γ a h (extIcc hδ.le v.1) t :=
      lt_of_lt_of_le (mul_pos (halfLinearVolterraCMin_pos (p := p) hlam hc₁ (hc₁.trans_le hc))
        (halfLinearVolterraGeom_pos hγ ha ht.1))
        (halfLinearVolterraAvg_bounds hp hlam le_rfl hlam_u hγ ha hc₁ hc hh_c hh_b
          (continuous_extIcc hδ.le v.1).continuousOn hv_b ⟨ht.1, ht.2.le⟩).1
    let G : ℝ → ℝ := fun r ↦ r ^ γ * h r * (-lam * signedPower p (extIcc hδ.le v.1 r))
    have hG_c : ContinuousOn G (Icc 0 δ) :=
      ((continuousOn_rpow_Ici hγ).mono Icc_subset_Ici_self |>.mul hh_c).mul
        (continuousOn_const.mul ((continuous_signedPower hp).comp_continuousOn
          (continuous_extIcc hδ.le v.1).continuousOn))
    have hflux : ∀ s ∈ Ioo a δ, s ^ γ * h s * signedPower p (deriv w s) = ∫ r in a..s, G r := by
      intro s hs; have hs_m : s ∈ Icc 0 δ := ⟨ha.trans hs.1.le, hs.2.le⟩
      rw [hdw_eq, hD_eq s hs_m, halfLinearVolterraSlope, signedPower_rpow_inv hp
        (halfLinearVolterraAvg_nonneg hp hlam hγ ha hc₁ hc hh_c hh_b
          (continuous_extIcc hδ.le v.1).continuousOn hv_b hs_m)]
      simp only [halfLinearVolterraAvg, not_le.mpr hs.1, ↓reduceIte, G]
      rw [← mul_assoc, mul_one_div_cancel (mul_pos (rpow_pos_of_pos (ha.trans_lt hs.1) γ)
        (hc₁.trans_le (hh_b s hs_m).1)).ne', one_mul]
    have hint_d : HasDerivAt (fun s ↦ ∫ r in a..s, G r) (G t) t :=
      intervalIntegral.integral_hasDerivAt_right
        ((hG_c.mono (Icc_subset_Icc ha ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
        ((hG_c.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ha))).stronglyMeasurableAtFilter
          isOpen_Ioo t ht)
        (hG_c.continuousAt (Icc_mem_nhds (ha.trans_lt ht.1) ht.2))
    refine ⟨by rw [hdw_eq, hD_eq t ht_m]; exact rpow_pos_of_pos havg_p _,
      (hint_d.congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact hflux s hs)).congr_deriv
        (by dsimp only [G]; rw [hw_eq ht_m]; ring)⟩

/-- **Uniqueness of fixed points of the singular half-linear Volterra integral equation** on
`[0, δ']` for any subinterval `0 < δ' ≤ δ`. -/
theorem eqOn_Icc_of_halfLinearVolterra_integral {p lam lam₁ lam₂ γ a δ δ' c₁ c₂ : ℝ} (hp : 1 < p)
    (hlam₁ : 0 < lam₁) (hlam_l : lam₁ ≤ lam) (hlam_u : lam ≤ lam₂) (hγ : 0 ≤ γ) (ha : 0 ≤ a)
    (hδ' : 0 < δ') (hδ'δ : δ' ≤ δ) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) {h w₁ w₂ : ℝ → ℝ}
    (hh_c : ContinuousOn h (Icc 0 δ)) (hh_b : ∀ r ∈ Icc 0 δ, c₁ ≤ h r ∧ h r ≤ c₂)
    (hself : (halfLinearVolterraCMax p lam₂ c₁ c₂ * δ) ^ (1 / (p - 1)) * δ ≤ 1 / 2)
    (hcon : halfLinearVolterraLipConst p lam₁ lam₂ c₁ c₂ * δ ^ (1 / (p - 1)) * δ ≤ 1 / 2)
    (hw₁_c : ContinuousOn w₁ (Icc 0 δ'))
    (hw₁_b : ∀ r ∈ Icc 0 δ', w₁ r ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2)))
    (hw₁_eq : ∀ t ∈ Icc 0 δ',
      w₁ t = -1 + ∫ s in (0 : ℝ)..t, halfLinearVolterraSlope p lam γ a h w₁ s)
    (hw₂_c : ContinuousOn w₂ (Icc 0 δ'))
    (hw₂_b : ∀ r ∈ Icc 0 δ', w₂ r ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2)))
    (hw₂_eq : ∀ t ∈ Icc 0 δ',
      w₂ t = -1 + ∫ s in (0 : ℝ)..t, halfLinearVolterraSlope p lam γ a h w₂ s) :
    EqOn w₁ w₂ (Icc 0 δ') := by
  have hlam : 0 < lam := hlam₁.trans_le hlam_l
  have hr : 0 < 1 / (p - 1) := one_div_pos.mpr (sub_pos.mpr hp)
  have hδ0 : 0 ≤ δ := hδ'.le.trans hδ'δ
  have hcm := halfLinearVolterraCMax_nonneg (p := p) (hlam.trans_le hlam_u) hc₁ (hc₁.trans_le hc)
  have hself' : (halfLinearVolterraCMax p lam₂ c₁ c₂ * δ') ^ (1 / (p - 1)) * δ' ≤ 1 / 2 :=
    (mul_le_mul (rpow_le_rpow (mul_nonneg hcm hδ'.le) (mul_le_mul_of_nonneg_left hδ'δ hcm) hr.le)
      hδ'δ hδ'.le (rpow_nonneg (mul_nonneg hcm hδ0) _)).trans hself
  have hlip := halfLinearVolterraLipConst_nonneg hp hlam₁ (hlam_l.trans hlam_u) hc₁ hc
  have hcon' : halfLinearVolterraLipConst p lam₁ lam₂ c₁ c₂ * δ' ^ (1 / (p - 1)) * δ' ≤ 1 / 2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_rpow hδ'.le hδ'δ hr.le) hlip)
      hδ'δ hδ'.le (mul_nonneg hlip (rpow_nonneg hδ0 _))).trans hcon
  let Tmap := volterraBallMap hp hlam hlam_u hγ ha hδ'.le hc₁ hc
    (hh_c.mono (Icc_subset_Icc_right hδ'δ)) (fun r hr' ↦ hh_b r ⟨hr'.1, hr'.2.trans hδ'δ⟩) hself'
  let hT := contractingWith_volterraBallMap hp hlam₁ hlam_l hlam_u hγ ha hδ'.le hc₁ hc
    (hh_c.mono (Icc_subset_Icc_right hδ'δ)) (fun r hr' ↦ hh_b r ⟨hr'.1, hr'.2.trans hδ'δ⟩)
    hself' hcon'
  let mkBall : ∀ (w : ℝ → ℝ), ContinuousOn w (Icc 0 δ') →
      (∀ r ∈ Icc 0 δ', w r ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2))) → volterraBall δ' := fun w hwc hwb ↦
    ⟨⟨fun t ↦ w t.1, continuousOn_iff_continuous_domRestrict.mp hwc⟩,
      mem_volterraBall_iff.mpr fun t ↦ hwb t.1 t.2⟩
  have hfix : ∀ (w : ℝ → ℝ) (hwc : ContinuousOn w (Icc 0 δ'))
      (hwb : ∀ r ∈ Icc 0 δ', w r ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2))),
      (∀ t ∈ Icc 0 δ', w t = -1 + ∫ s in (0 : ℝ)..t, halfLinearVolterraSlope p lam γ a h w s) →
      Function.IsFixedPt Tmap (mkBall w hwc hwb) := fun w hwc hwb hweq ↦ by
    apply Subtype.ext; ext t; change -1 + _ = w t.1; rw [hweq t.1 t.2]; congr 1
    apply intervalIntegral.integral_congr; intro s hs; rw [uIcc_of_le t.2.1] at hs
    exact halfLinearVolterraSlope_congr ha (fun r hr' ↦ extIcc_eq_of_mem hδ'.le _ hr')
      ⟨hs.1, hs.2.trans t.2.2⟩
  have heq := hT.fixedPoint_unique' (hfix w₁ hw₁_c hw₁_b hw₁_eq) (hfix w₂ hw₂_c hw₂_b hw₂_eq)
  intro t ht; exact congrArg (fun u : volterraBall δ' ↦ u.1 ⟨t, ht⟩) heq

end Contraction

/-! ### Section 3: Uniform Continuous Parameter Dependence of Volterra Fixed Points -/

section Dependence

private lemma rpow_le_max_one_delta {r δ γ γ' : ℝ} (hr : r ∈ Icc 0 δ) (hγ' : 0 ≤ γ')
    (hγ'_u : γ' ≤ γ + 1) : r ^ γ' ≤ max 1 (δ ^ (γ + 1)) := by
  rcases le_or_gt r 1 with hr1 | hr1
  · exact (rpow_le_one hr.1 hr1 hγ').trans (le_max_left _ _)
  · exact ((rpow_le_rpow_of_exponent_le hr1.le hγ'_u).trans
      (rpow_le_rpow hr.1 hr.2 (by linarith))).trans (le_max_right _ _)

private lemma tendstoUniformlyOn_halfLinearVolterraSlope_Icc {ι : Type*} {l : Filter ι}
    {p lam lam₁ lam₂ γ δ c₁ c₂ η : ℝ} (hp : 1 < p) (hlam₁ : 0 < lam₁) (hlam_l : lam₁ ≤ lam)
    (hlam_u : lam ≤ lam₂) (hγ : 0 ≤ γ) (hη : η ∈ Ioc 0 δ) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    {h v : ℝ → ℝ} (hh_c : ContinuousOn h (Icc 0 δ)) (hh_b : ∀ r ∈ Icc 0 δ, c₁ ≤ h r ∧ h r ≤ c₂)
    (hv_c : ContinuousOn v (Icc 0 δ)) (hv_b : ∀ r ∈ Icc 0 δ, v r ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2)))
    {am lamm γm : ι → ℝ} {hm : ι → ℝ → ℝ} (ham_nn : ∀ᶠ m in l, 0 ≤ am m)
    (ham : Tendsto am l (𝓝 0)) (hlamm : Tendsto lamm l (𝓝 lam))
    (hlamm_b : ∀ᶠ m in l, lam₁ ≤ lamm m ∧ lamm m ≤ lam₂)
    (hγm_nn : ∀ᶠ m in l, 0 ≤ γm m) (hγm : Tendsto γm l (𝓝 γ))
    (hhm_c : ∀ᶠ m in l, ContinuousOn (hm m) (Icc 0 δ))
    (hhm_b : ∀ᶠ m in l, ∀ r ∈ Icc 0 δ, c₁ ≤ hm m r ∧ hm m r ≤ c₂)
    (hhm_u : TendstoUniformlyOn hm h l (Icc 0 δ)) :
    TendstoUniformlyOn
      (fun m s ↦ halfLinearVolterraSlope p (lamm m) (γm m) (am m) (hm m) v s)
      (halfLinearVolterraSlope p lam γ 0 h v) l (Icc η δ) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp; have hr : 0 < 1 / (p - 1) := one_div_pos.mpr hp1
  have hlam : 0 < lam := hlam₁.trans_le hlam_l
  have hlam₂ : 0 < lam₂ := hlam.trans_le hlam_u; have hc₂ : 0 < c₂ := hc₁.trans_le hc
  have hδ : 0 < δ := hη.1.trans_le hη.2
  let g₀ : ℝ → ℝ := fun r ↦ r ^ γ * h r * (-lam * signedPower p (v r))
  let gm : ι → ℝ → ℝ := fun m r ↦ r ^ γm m * hm m r * (-lamm m * signedPower p (v r))
  have hsp_c : ContinuousOn (fun r ↦ signedPower p (v r)) (Icc 0 δ) :=
    (continuous_signedPower hp).comp_continuousOn hv_c
  have hg₀_c : ContinuousOn g₀ (Icc 0 δ) :=
    (((continuousOn_rpow_Ici hγ).mono Icc_subset_Ici_self).mul hh_c).mul
      (continuousOn_const.mul hsp_c)
  have hI₀_c : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, g₀ r) (Icc η δ) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (b₁ := 0) (b₂ := δ)
      (a := 0) (hg₀_c.intervalIntegrable_of_Icc hδ.le)
      (by rw [uIcc_of_le hδ.le]; exact ⟨le_rfl, hδ.le⟩)
    rw [uIcc_of_le hδ.le] at h1; exact h1.mono (Icc_subset_Icc_left hη.1.le)
  have hI_u : TendstoUniformlyOn (fun m s ↦ ∫ r in am m..s, gm m r)
      (fun s ↦ ∫ r in (0 : ℝ)..s, g₀ r) l (Icc η δ) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro σ hσ
    set Bg : ℝ := max 1 (δ ^ (γ + 1)) * c₂ * lam₂ * (3 / 2 : ℝ) ^ (p - 1)
    have hBg : 0 ≤ Bg := by
      have : 0 ≤ max 1 (δ ^ (γ + 1)) := le_trans zero_le_one (le_max_left _ _); positivity
    set ρ : ℝ := min (η / 2) (σ / (4 * (Bg + 1)))
    have hρ : 0 < ρ := lt_min (half_pos hη.1) (by positivity)
    have hρ_lt : ρ < η := (min_le_left _ _).trans_lt (half_lt_self hη.1)
    have hρ_le : ρ ≤ δ := hρ_lt.le.trans hη.2
    have hgm_u : TendstoUniformlyOn gm g₀ l (Icc ρ δ) := by
      have hsub : Icc ρ δ ⊆ Icc 0 δ := Icc_subset_Icc_left hρ.le
      have h1 := tendstoUniformlyOn_mul_Icc
        ((continuousOn_rpow_Ici hγ).mono (hsub.trans Icc_subset_Ici_self)) (hh_c.mono hsub)
        (tendstoUniformlyOn_rpow_Icc hρ hγm) (hhm_u.mono hsub)
      have h2 := tendstoUniformlyOn_mul_Icc continuousOn_const (hsp_c.mono hsub)
        (tendstoUniformlyOn_const_of_tendsto hlamm.neg) tendstoUniformlyOn_self
      exact tendstoUniformlyOn_mul_Icc
        (((continuousOn_rpow_Ici hγ).mono (hsub.trans Icc_subset_Ici_self)).mul (hh_c.mono hsub))
        (continuousOn_const.mul (hsp_c.mono hsub)) h1 h2
    have hbd_g : ∀ {lam' γ' : ℝ} {h' : ℝ → ℝ}, 0 ≤ lam' → lam' ≤ lam₂ → 0 ≤ γ' → γ' ≤ γ + 1 →
        (∀ r ∈ Icc 0 δ, c₁ ≤ h' r ∧ h' r ≤ c₂) → ∀ r ∈ Icc 0 δ,
        |r ^ γ' * h' r * (-lam' * signedPower p (v r))| ≤ Bg := fun {lam' γ' h'} hl0 hlu hγ0 hγu
        hh' r hr' ↦ by
      have hvr := hv_b r hr'
      have hsp_b : |signedPower p (v r)| ≤ (3 / 2 : ℝ) ^ (p - 1) := by
        rw [signedPower_of_neg p (by linarith [hvr.2]), abs_neg,
          abs_of_nonneg (rpow_nonneg (by linarith [hvr.2]) _)]
        exact rpow_le_rpow (by linarith [hvr.2]) (by linarith [hvr.1]) hp1.le
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (rpow_nonneg hr'.1 _),
        abs_of_pos (hc₁.trans_le (hh' r hr').1), abs_of_nonneg hl0]
      have h1 := mul_le_mul (rpow_le_max_one_delta hr' hγ0 hγu) (hh' r hr').2
        (hc₁.trans_le (hh' r hr').1).le (le_trans zero_le_one (le_max_left _ _))
      have h2 := mul_le_mul hlu hsp_b (abs_nonneg _) hlam₂.le
      have h3 := mul_le_mul h1 h2 (by positivity)
        (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hc₂.le)
      dsimp only [Bg]; linarith
    filter_upwards [ham_nn, ham.eventually (Iio_mem_nhds hρ), hlamm_b, hγm_nn,
      hγm.eventually (Iic_mem_nhds (by linarith : γ < γ + 1)), hhm_c, hhm_b,
      (Metric.tendstoUniformlyOn_iff.mp hgm_u) (σ / (2 * δ)) (by positivity)]
      with m ham0 ham_lt hlm_b hγm0 hγm_u hmc hmb hgm_b s hs
    have hgm_c : ContinuousOn (gm m) (Icc 0 δ) :=
      (((continuousOn_rpow_Ici hγm0).mono Icc_subset_Ici_self).mul hmc).mul
        (continuousOn_const.mul hsp_c)
    have hρs : ρ ≤ s := hρ_lt.le.trans hs.1
    have hsplit₀ : ∫ r in (0 : ℝ)..s, g₀ r =
        (∫ r in (0 : ℝ)..ρ, g₀ r) + ∫ r in ρ..s, g₀ r :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hg₀_c.mono (Icc_subset_Icc_right hρ_le)).intervalIntegrable_of_Icc hρ.le)
        ((hg₀_c.mono (Icc_subset_Icc hρ.le hs.2)).intervalIntegrable_of_Icc hρs)).symm
    have hsplitm : ∫ r in am m..s, gm m r =
        (∫ r in am m..ρ, gm m r) + ∫ r in ρ..s, gm m r :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hgm_c.mono (Icc_subset_Icc ham0 hρ_le)).intervalIntegrable_of_Icc ham_lt.le)
        ((hgm_c.mono (Icc_subset_Icc hρ.le hs.2)).intervalIntegrable_of_Icc hρs)).symm
    have hb0 : |∫ r in (0 : ℝ)..ρ, g₀ r| ≤ Bg * ρ := by
      simpa [Real.norm_eq_abs, abs_of_pos hρ] using
        intervalIntegral.norm_integral_le_of_norm_le_const (f := g₀) (a := 0) (b := ρ) (C := Bg)
          fun r hr' ↦ by
            rw [uIoc_of_le hρ.le] at hr'
            exact hbd_g hlam.le hlam_u hγ (by linarith) hh_b r ⟨hr'.1.le, hr'.2.trans hρ_le⟩
    have hbm : |∫ r in am m..ρ, gm m r| ≤ Bg * ρ := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (f := gm m) (a := am m)
        (b := ρ) (C := Bg) fun r hr' ↦ by
          rw [uIoc_of_le ham_lt.le] at hr'
          exact hbd_g (hlam₁.trans_le hlm_b.1).le hlm_b.2 hγm0 hγm_u hmb r
            ⟨ham0.trans hr'.1.le, hr'.2.trans hρ_le⟩
      simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ham_lt.le)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hBg)
    have hb_mid : |∫ r in ρ..s, (g₀ r - gm m r)| ≤ (σ / (2 * δ)) * δ := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun r ↦ g₀ r - gm m r)
        (a := ρ) (b := s) (C := σ / (2 * δ)) fun r hr' ↦ by
          rw [uIoc_of_le hρs] at hr'
          exact (by simpa [Real.dist_eq] using hgm_b r ⟨hr'.1.le, hr'.2.trans hs.2⟩ :
            |g₀ r - gm m r| < _).le
      simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hρs)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity))
    have hsub_int : (∫ r in ρ..s, g₀ r) - ∫ r in ρ..s, gm m r = ∫ r in ρ..s, (g₀ r - gm m r) :=
      (intervalIntegral.integral_sub
        ((hg₀_c.mono (Icc_subset_Icc hρ.le hs.2)).intervalIntegrable_of_Icc hρs)
        ((hgm_c.mono (Icc_subset_Icc hρ.le hs.2)).intervalIntegrable_of_Icc hρs)).symm
    have hBgρ : Bg * ρ < σ / 4 :=
      calc Bg * ρ ≤ Bg * (σ / (4 * (Bg + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hBg
        _ < (Bg + 1) * (σ / (4 * (Bg + 1))) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = σ / 4 := by field_simp [(show (0 : ℝ) < Bg + 1 by positivity).ne']
    have hmid_eq : (σ / (2 * δ)) * δ = σ / 2 := by field_simp [hδ.ne']
    rw [Real.dist_eq, hsplit₀, hsplitm,
      show (∫ r in (0 : ℝ)..ρ, g₀ r) + (∫ r in ρ..s, g₀ r) -
          ((∫ r in am m..ρ, gm m r) + ∫ r in ρ..s, gm m r) =
        ((∫ r in (0 : ℝ)..ρ, g₀ r) - ∫ r in am m..ρ, gm m r) +
          ((∫ r in ρ..s, g₀ r) - ∫ r in ρ..s, gm m r) by ring, hsub_int]
    linarith [abs_add_le ((∫ r in (0 : ℝ)..ρ, g₀ r) - ∫ r in am m..ρ, gm m r)
      (∫ r in ρ..s, (g₀ r - gm m r)),
      abs_sub (∫ r in (0 : ℝ)..ρ, g₀ r) (∫ r in am m..ρ, gm m r)]
  have hsubη : Icc η δ ⊆ Icc 0 δ := Icc_subset_Icc_left hη.1.le
  have hμ₀_c : ContinuousOn (fun s ↦ s ^ γ * h s) (Icc η δ) :=
    ((continuousOn_rpow_Ici hγ).mono (hsubη.trans Icc_subset_Ici_self)).mul (hh_c.mono hsubη)
  have hμ_u : TendstoUniformlyOn (fun m s ↦ s ^ γm m * hm m s) (fun s ↦ s ^ γ * h s) l (Icc η δ) :=
    tendstoUniformlyOn_mul_Icc ((continuousOn_rpow_Ici hγ).mono (hsubη.trans Icc_subset_Ici_self))
      (hh_c.mono hsubη) (tendstoUniformlyOn_rpow_Icc hη.1 hγm) (hhm_u.mono hsubη)
  have hμ_lo : ∀ s ∈ Icc η δ, η ^ γ * c₁ ≤ s ^ γ * h s := fun s hs ↦
    mul_le_mul (rpow_le_rpow hη.1.le hs.1 hγ) (hh_b s (hsubη hs)).1 hc₁.le
      (rpow_nonneg (hη.1.le.trans hs.1) γ)
  have hinv_u := tendstoUniformlyOn_inv_Icc (mul_pos (rpow_pos_of_pos hη.1 γ) hc₁) hμ_lo hμ_u
  have hinv_c : ContinuousOn (fun s ↦ 1 / (s ^ γ * h s)) (Icc η δ) :=
    continuousOn_const.div hμ₀_c fun s hs ↦
      (lt_of_lt_of_le (mul_pos (rpow_pos_of_pos hη.1 γ) hc₁) (hμ_lo s hs)).ne'
  have havg_u : TendstoUniformlyOn
      (fun m s ↦ halfLinearVolterraAvg p (lamm m) (γm m) (am m) (hm m) v s)
      (halfLinearVolterraAvg p lam γ 0 h v) l (Icc η δ) :=
    (tendstoUniformlyOn_mul_Icc hinv_c hI₀_c hinv_u hI_u).congr
      (by filter_upwards [ham.eventually (Iio_mem_nhds hη.1)] with m hm s hs
          simp only [halfLinearVolterraAvg, not_le.mpr (hm.trans_le hs.1), ↓reduceIte, gm])
      |>.congr_right fun s hs ↦ by
        simp only [halfLinearVolterraAvg, not_le.mpr (hη.1.trans_le hs.1), ↓reduceIte, g₀]
  have havg_c : ContinuousOn (halfLinearVolterraAvg p lam γ 0 h v) (Icc η δ) :=
    (hinv_c.mul hI₀_c).congr fun s hs ↦ by
      simp only [halfLinearVolterraAvg, not_le.mpr (hη.1.trans_le hs.1), ↓reduceIte, g₀]; rfl
  exact tendstoUniformlyOn_comp_Icc (continuous_id.rpow_const fun _ ↦ Or.inr hr.le) havg_c havg_u

/-- **Uniform continuous dependence of Volterra fixed points and slopes** on `[0, δ]` (and slopes on
`[η, δ]` for every `η ∈ (0, δ]`) as `(a_m, λ_m, γ_m, h_m) → (0, λ, γ, h)`. -/
theorem tendsto_halfLinearVolterra_fixedPoint {ι : Type*} {l : Filter ι}
    {p lam lam₁ lam₂ γ δ c₁ c₂ : ℝ} (hp : 1 < p) (hlam₁ : 0 < lam₁) (hlam_l : lam₁ ≤ lam)
    (hlam_u : lam ≤ lam₂) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    {h w : ℝ → ℝ} (hh_c : ContinuousOn h (Icc 0 δ)) (hh_b : ∀ r ∈ Icc 0 δ, c₁ ≤ h r ∧ h r ≤ c₂)
    (hself : (halfLinearVolterraCMax p lam₂ c₁ c₂ * δ) ^ (1 / (p - 1)) * δ ≤ 1 / 2)
    (hcon : halfLinearVolterraLipConst p lam₁ lam₂ c₁ c₂ * δ ^ (1 / (p - 1)) * δ ≤ 1 / 2)
    (hw_c : ContinuousOn w (Icc 0 δ))
    (hw_b : ∀ r ∈ Icc 0 δ, w r ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2)))
    (hw_eq : ∀ t ∈ Icc 0 δ,
      w t = -1 + ∫ s in (0 : ℝ)..t, halfLinearVolterraSlope p lam γ 0 h w s)
    {am lamm γm : ι → ℝ} {hm wm : ι → ℝ → ℝ}
    (ham_nn : ∀ᶠ m in l, 0 ≤ am m) (ham : Tendsto am l (𝓝 0))
    (hlamm : Tendsto lamm l (𝓝 lam)) (hlamm_b : ∀ᶠ m in l, lam₁ ≤ lamm m ∧ lamm m ≤ lam₂)
    (hγm_nn : ∀ᶠ m in l, 0 ≤ γm m) (hγm : Tendsto γm l (𝓝 γ))
    (hhm_c : ∀ᶠ m in l, ContinuousOn (hm m) (Icc 0 δ))
    (hhm_b : ∀ᶠ m in l, ∀ r ∈ Icc 0 δ, c₁ ≤ hm m r ∧ hm m r ≤ c₂)
    (hhm_u : TendstoUniformlyOn hm h l (Icc 0 δ))
    (hwm_c : ∀ᶠ m in l, ContinuousOn (wm m) (Icc 0 δ))
    (hwm_b : ∀ᶠ m in l, ∀ r ∈ Icc 0 δ, wm m r ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2)))
    (hwm_eq : ∀ᶠ m in l, ∀ t ∈ Icc 0 δ, wm m t =
      -1 + ∫ s in (0 : ℝ)..t, halfLinearVolterraSlope p (lamm m) (γm m) (am m) (hm m) (wm m) s) :
    TendstoUniformlyOn wm w l (Icc 0 δ) ∧
    ∀ η ∈ Ioc 0 δ, TendstoUniformlyOn
      (fun m s ↦ halfLinearVolterraSlope p (lamm m) (γm m) (am m) (hm m) (wm m) s)
      (halfLinearVolterraSlope p lam γ 0 h w) l (Icc η δ) := by
  have hlam : 0 < lam := hlam₁.trans_le hlam_l
  have hlam₂ : 0 < lam₂ := hlam.trans_le hlam_u; have hc₂ : 0 < c₂ := hc₁.trans_le hc
  let v₀ : volterraBall δ := ⟨⟨fun t ↦ w t.1, continuousOn_iff_continuous_domRestrict.mp hw_c⟩,
    mem_volterraBall_iff.mpr fun t ↦ hw_b t.1 t.2⟩
  have hS₀_c := continuousOn_halfLinearVolterraSlope hp hlam hγ le_rfl hc₁ hc hh_c hh_b hw_c hw_b
  have hwm_u : TendstoUniformlyOn wm w l (Icc 0 δ) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    set BS : ℝ := (halfLinearVolterraCMax p lam₂ c₁ c₂ * δ) ^ (1 / (p - 1))
    have hBS : 0 ≤ BS := rpow_nonneg
      (mul_nonneg (halfLinearVolterraCMax_nonneg (p := p) hlam₂ hc₁ hc₂) hδ.le) _
    set η : ℝ := min (δ / 2) (ε / (8 * (BS + 1)))
    have hη : 0 < η := lt_min (half_pos hδ) (by positivity)
    have hη_le : η ≤ δ := (min_le_left _ _).trans (half_le_self hδ.le)
    have hslope_u := tendstoUniformlyOn_halfLinearVolterraSlope_Icc hp hlam₁ hlam_l hlam_u hγ
      ⟨hη, hη_le⟩ hc₁ hc hh_c hh_b hw_c hw_b ham_nn ham hlamm hlamm_b hγm_nn hγm hhm_c hhm_b hhm_u
    filter_upwards [ham_nn, hlamm_b, hγm_nn, hhm_c, hhm_b, hwm_c, hwm_b, hwm_eq,
      (Metric.tendstoUniformlyOn_iff.mp hslope_u) (ε / (4 * δ)) (by positivity)]
      with m ham0 hlm_b hγm0 hmc hmb hwmc hwmb hwmeq hsu
    let vm : volterraBall δ := ⟨⟨fun t ↦ wm m t.1, continuousOn_iff_continuous_domRestrict.mp hwmc⟩,
      mem_volterraBall_iff.mpr fun t ↦ hwmb t.1 t.2⟩
    let Tm := volterraBallMap hp (hlam₁.trans_le hlm_b.1) hlm_b.2 hγm0 ham0 hδ.le hc₁ hc hmc hmb
      hself
    have hTm_con := contractingWith_volterraBallMap hp hlam₁ hlm_b.1 hlm_b.2 hγm0 ham0 hδ.le hc₁ hc
      hmc hmb hself hcon
    have hvm_fix : Tm vm = vm := Subtype.ext <| ContinuousMap.ext fun t ↦ by
      change -1 + _ = wm m t.1; rw [hwmeq t.1 t.2]; congr 1
      apply intervalIntegral.integral_congr; intro s hs; rw [uIcc_of_le t.2.1] at hs
      exact halfLinearVolterraSlope_congr ham0 (fun r hr' ↦ extIcc_eq_of_mem hδ.le vm.1 hr')
        ⟨hs.1, hs.2.trans t.2.2⟩
    have hdist_Tm : dist v₀ (Tm v₀) < ε / 2 := by
      have hSm_c := continuousOn_halfLinearVolterraSlope hp (hlam₁.trans_le hlm_b.1) hγm0 ham0 hc₁
        hc hmc hmb hw_c hw_b
      have hBS_η : BS * η < ε / 8 :=
        calc BS * η ≤ BS * (ε / (8 * (BS + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hBS
          _ < (BS + 1) * (ε / (8 * (BS + 1))) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
          _ = ε / 8 := by field_simp [(show (0 : ℝ) < BS + 1 by positivity).ne']
      have hle_pt : ∀ t : Icc (0 : ℝ) δ, dist (v₀.1 t) ((Tm v₀).1 t) ≤ BS * η + ε / 4 :=
        fun t ↦ by
          rw [Real.dist_eq]; change |w t.1 - (-1 + ∫ s in (0 : ℝ)..(t : ℝ), _)| ≤ _
          rw [hw_eq t.1 t.2, add_sub_add_left_eq_sub, intervalIntegral.integral_congr
            (f := halfLinearVolterraSlope p (lamm m) (γm m) (am m) (hm m) (extIcc hδ.le v₀.1))
            (g := halfLinearVolterraSlope p (lamm m) (γm m) (am m) (hm m) w) (fun s hs ↦ by
              rw [uIcc_of_le t.2.1] at hs
              exact halfLinearVolterraSlope_congr ham0 (fun r hr' ↦ extIcc_eq_of_mem hδ.le v₀.1 hr')
                ⟨hs.1, hs.2.trans t.2.2⟩),
            ← intervalIntegral.integral_sub
              ((hS₀_c.mono (Icc_subset_Icc_right t.2.2)).intervalIntegrable_of_Icc t.2.1)
              ((hSm_c.mono (Icc_subset_Icc_right t.2.2)).intervalIntegrable_of_Icc t.2.1)]
          have hdiff_BS : ∀ s ∈ Icc 0 δ, |halfLinearVolterraSlope p lam γ 0 h w s -
              halfLinearVolterraSlope p (lamm m) (γm m) (am m) (hm m) w s| ≤ BS := fun s hs ↦ by
            have h1 : 0 ≤ halfLinearVolterraSlope p lam γ 0 h w s :=
              rpow_nonneg (halfLinearVolterraAvg_nonneg hp hlam hγ le_rfl hc₁ hc hh_c hh_b
                hw_c hw_b hs) (1 / (p - 1))
            have h2 : halfLinearVolterraSlope p lam γ 0 h w s ≤ BS :=
              halfLinearVolterraSlope_le hp hlam hlam_u hγ le_rfl hc₁ hc hh_c hh_b hw_c hw_b hs
            have h3 : 0 ≤ halfLinearVolterraSlope p (lamm m) (γm m) (am m) (hm m) w s :=
              rpow_nonneg (halfLinearVolterraAvg_nonneg hp (hlam₁.trans_le hlm_b.1) hγm0 ham0
                hc₁ hc hmc hmb hw_c hw_b hs) (1 / (p - 1))
            have h4 : halfLinearVolterraSlope p (lamm m) (γm m) (am m) (hm m) w s ≤ BS :=
              halfLinearVolterraSlope_le hp (hlam₁.trans_le hlm_b.1) hlm_b.2 hγm0 ham0 hc₁ hc
                hmc hmb hw_c hw_b hs
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          rcases le_or_gt t.1 η with htη | hηt
          · have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t.1)
              (C := BS) fun s hs ↦ by
                rw [Real.norm_eq_abs]; rw [uIoc_of_le t.2.1] at hs
                exact hdiff_BS s ⟨hs.1.le, hs.2.trans t.2.2⟩
            simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.2.1] at hb
            exact hb.trans ((mul_le_mul_of_nonneg_left htη hBS).trans (by linarith))
          · have hsub_c : ContinuousOn (fun s ↦ halfLinearVolterraSlope p lam γ 0 h w s -
                halfLinearVolterraSlope p (lamm m) (γm m) (am m) (hm m) w s) (Icc 0 δ) :=
              hS₀_c.sub hSm_c
            rw [← intervalIntegral.integral_add_adjacent_intervals
              ((hsub_c.mono (Icc_subset_Icc_right hη_le)).intervalIntegrable_of_Icc hη.le)
              ((hsub_c.mono (Icc_subset_Icc hη.le t.2.2)).intervalIntegrable_of_Icc hηt.le)]
            have hb1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := η)
              (C := BS) fun s hs ↦ by
                rw [Real.norm_eq_abs]; rw [uIoc_of_le hη.le] at hs
                exact hdiff_BS s ⟨hs.1.le, hs.2.trans hη_le⟩
            have hb2 := intervalIntegral.norm_integral_le_of_norm_le_const
              (f := fun s ↦ halfLinearVolterraSlope p lam γ 0 h w s -
                halfLinearVolterraSlope p (lamm m) (γm m) (am m) (hm m) w s)
              (a := η) (b := t.1) (C := ε / (4 * δ)) fun s hs ↦ by
                rw [Real.norm_eq_abs]; rw [uIoc_of_le hηt.le] at hs
                exact (by simpa only [Real.dist_eq] using hsu s ⟨hs.1.le, hs.2.trans t.2.2⟩ :
                  |_ - _| < _).le
            simp only [Real.norm_eq_abs, sub_zero, abs_of_pos hη,
              abs_of_nonneg (sub_nonneg.mpr hηt.le)] at hb1 hb2
            have hb2' : (ε / (4 * δ)) * (t.1 - η) ≤ ε / 4 :=
              (mul_le_mul_of_nonneg_left (show t.1 - η ≤ δ by linarith [t.2.2])
                (by positivity)).trans_eq (by field_simp [hδ.ne'])
            exact (abs_add_le _ _).trans (by linarith)
      exact (ContinuousMap.dist_le (by positivity) |>.mpr hle_pt).trans_lt (by linarith)
    have htri : dist v₀ vm ≤ 2 * dist v₀ (Tm v₀) := by
      have h1 : dist v₀ vm ≤ dist v₀ (Tm v₀) + dist (Tm v₀) (Tm vm) := by
        rw [hvm_fix]; exact dist_triangle _ _ _
      have h2 : dist (Tm v₀) (Tm vm) ≤ (1 / 2 : ℝ) * dist v₀ vm := by
        simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
          hTm_con.2.dist_le_mul v₀ vm
      linarith
    intro t ht
    exact (ContinuousMap.dist_apply_le_dist (f := v₀.1) (g := vm.1) ⟨t, ht⟩).trans_lt
      (htri.trans_lt (by linarith))
  refine ⟨hwm_u, fun η hη ↦ ?_⟩
  have hsu := tendstoUniformlyOn_halfLinearVolterraSlope_Icc hp hlam₁ hlam_l hlam_u hγ hη hc₁ hc
    hh_c hh_b hw_c hw_b ham_nn ham hlamm hlamm_b hγm_nn hγm hhm_c hhm_b hhm_u
  rw [Metric.tendstoUniformlyOn_iff] at hwm_u hsu ⊢; intro ε hε
  set L := halfLinearVolterraLipConst p lam₁ lam₂ c₁ c₂ * δ ^ (1 / (p - 1))
  have hL : 0 ≤ L := mul_nonneg (halfLinearVolterraLipConst_nonneg hp hlam₁ (hlam_l.trans hlam_u)
    hc₁ hc) (rpow_nonneg hδ.le _)
  filter_upwards [ham_nn, hlamm_b, hγm_nn, hhm_c, hhm_b, hwm_c, hwm_b,
    hwm_u (ε / (2 * (L + 1))) (by positivity), hsu (ε / 2) (half_pos hε)]
    with m ham0 hlm_b hγm0 hmc hmb hwmc hwmb hwm_d hsu_d s hs
  have hs0 : s ∈ Icc 0 δ := ⟨hη.1.le.trans hs.1, hs.2⟩
  have h1 := abs_halfLinearVolterraSlope_sub_le hp hlam₁ hlm_b.1 hlm_b.2 hγm0 ham0 hc₁ hc hmc hmb
    hw_c hwmc hw_b hwmb (by positivity : 0 ≤ ε / (2 * (L + 1)))
    (fun r hr' ↦ (by simpa [Real.dist_eq] using hwm_d r hr' : |w r - wm m r| < _).le) hs0
  have h1' : L * (ε / (2 * (L + 1))) < ε / 2 :=
    calc L * (ε / (2 * (L + 1))) < (L + 1) * (ε / (2 * (L + 1))) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [(show (0 : ℝ) < L + 1 by positivity).ne']
  have h2 : |halfLinearVolterraSlope p lam γ 0 h w s -
      halfLinearVolterraSlope p (lamm m) (γm m) (am m) (hm m) w s| < ε / 2 := by
    simpa [Real.dist_eq] using hsu_d s hs
  rw [Real.dist_eq]
  have := abs_sub_le (halfLinearVolterraSlope p lam γ 0 h w s)
    (halfLinearVolterraSlope p (lamm m) (γm m) (am m) (hm m) w s)
    (halfLinearVolterraSlope p (lamm m) (γm m) (am m) (hm m) (wm m) s)
  linarith

end Dependence

/-! ### Section 4: Non-Vacuity Witness -/

section Witnesses

/-- Non-vacuity witness: for `p = 2, λ = 1, γ = 1, h ≡ 1`, `ODE.exists_halfLinearVolterra_localSol`
produces a strictly increasing local `C^1` solution on `[0, δ]` with `w(0) = -1` and `w'(t) > 0`
on `(0, δ)`. -/
theorem exists_halfLinearVolterra_witness :
    ∃ δ > 0, ∃ w : ℝ → ℝ, w 0 = -1 ∧ deriv w 0 = 0 ∧ ∀ t ∈ Ioo 0 δ, 0 < deriv w t := by
  obtain ⟨δ, ⟨hδ, _⟩, hself, hcon⟩ := exists_small_halfLinearVolterra_delta
    (p := 2) (lam₁ := 1) (lam₂ := 1) (c₁ := 1) (c₂ := 1) (by norm_num) zero_lt_one
  obtain ⟨w, _, _, _, h0, hode⟩ := exists_halfLinearVolterra_localSol (p := 2) (lam := 1)
    (lam₁ := 1) (lam₂ := 1) (γ := 1) (a := 0) (δ := δ) (c₁ := 1) (c₂ := 1) (by norm_num)
    zero_lt_one le_rfl le_rfl zero_le_one le_rfl hδ zero_lt_one le_rfl
    (h := fun _ ↦ 1) continuousOn_const (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) hself hcon
  exact ⟨δ, hδ, w, (h0 0 ⟨le_rfl, le_rfl⟩ hδ.le).1, (h0 0 ⟨le_rfl, le_rfl⟩ hδ.le).2,
    fun t ht ↦ (hode t ht).1⟩

end Witnesses

end ODE

end
