module

public import PaperLib.Analysis.Complex.BoundarySchwarz.Interior

/-!
# Osserman's Boundary Schwarz Inequality, Gilbarg Magnification, and Julia Multipliers

Building on `PaperLib.Analysis.Complex.BoundarySchwarz.Interior`, this module establishes the
pointwise interior-to-boundary difference-quotient chain, sequential `liminf` boundary
inequalities in `ℝ≥0∞`, Osserman's sharp boundary Schwarz inequality
$\|f'(b)\| \ge \frac{2}{1 + \|f'(0)\|}$, Gilbarg's strict magnification dichotomy, sharpness
for every prescribed value of $\|f'(0)\| \in [0, 1]$, and Julia's boundary multiplier identity
$\frac{b h'(b)}{h(b)} = \|h'(b)\|$.

## Main declarations

- `PaperLib.Complex.pointwise_boundary_quotient_chain`,
  `PaperLib.Complex.liminf_boundary_quotient_ge_of_tendsto_norm_one`,
  `PaperLib.Complex.liminf_boundary_quotient_ge_of_tendsto`.
- `PaperLib.Complex.two_div_le_norm_of_hasDerivWithinAt_ball`,
  `PaperLib.Complex.two_div_le_norm_derivWithin_ball`,
  `PaperLib.Complex.two_div_le_norm_deriv_of_differentiableAt`.
- `PaperLib.Complex.one_lt_norm_of_not_isDiscRotation`,
  `PaperLib.Complex.norm_boundary_deriv_eq_one_iff_isDiscRotation`,
  `PaperLib.Complex.exists_isSchwarzMap_attaining_boundary_bound`,
  `PaperLib.Complex.boundary_multiplier_eq_norm`.

## References

- H. P. Boas, *Julius and Julia: Mastering the Art of the Schwarz Lemma*, Amer. Math. Monthly
  **117** (2010), no. 9, 770–785, DOI `10.4169/000298910x521643`.
- D. M. Burns and S. G. Krantz, *Rigidity of Holomorphic Mappings and a New Schwarz Lemma at the
  Boundary*, J. Amer. Math. Soc. (1994), DOI `10.1090/s0894-0347-1994-1242454-2`.
- D. Chelst, *A generalized Schwarz lemma at the boundary*, Proc. Amer. Math. Soc. (2001),
  DOI `10.1090/s0002-9939-01-06144-5`.
- Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer, 1992,
  DOI `10.1007/978-3-662-02770-7`.
- J. B. Conway, *Functions of One Complex Variable I*, 2nd ed., Springer, 1978,
  DOI `10.1007/978-1-4612-6313-5`.
-/

public section

open Filter Metric Set
open scoped ComplexConjugate ENNReal Topology

namespace PaperLib.Complex

open _root_.Complex

/-! ### Pointwise interior-to-boundary difference-quotient chain -/

/-- Pointwise radial contraction complement: for any Schwarz map $f$ and any $z \in B(0, 1)$,
$$\frac{1 + \|z\|}{1 + \|f'(0)\| \|z\|} \le \frac{1 - \|f(z)\|}{1 - \|z\|}.$$ -/
theorem one_add_norm_div_le_one_sub_norm_div {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 + ‖z‖) / (1 + ‖deriv f 0‖ * ‖z‖) ≤ (1 - ‖f z‖) / (1 - ‖z‖) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  have hden_pos : 0 < 1 + ‖deriv f 0‖ * ‖z‖ := by positivity
  have hint := norm_le_ossermanInteriorBound hf hz
  have hsub :
      (1 - ‖z‖) * ((1 + ‖z‖) / (1 + ‖deriv f 0‖ * ‖z‖)) ≤ 1 - ‖f z‖ := by
    have hid :
        1 - ‖z‖ * ((‖z‖ + ‖deriv f 0‖) / (1 + ‖deriv f 0‖ * ‖z‖)) =
          (1 - ‖z‖) * ((1 + ‖z‖) / (1 + ‖deriv f 0‖ * ‖z‖)) := by
      field_simp [hden_pos.ne']
      ring
    linarith
  exact (le_div_iff₀' h1z_pos).mpr hsub

/-- Pointwise boundary-target triangle inequality: for $z \in B(0, 1)$ and unimodular
$b, c \in \mathbb{C}$ with $\|b\| = 1$ and $\|c\| = 1$,
$$\frac{1 - \|f(z)\|}{1 - \|z\|} \le \left\|\frac{f(z) - c}{\|z\| - \|b\|}\right\|.$$ -/
theorem one_sub_norm_div_le_norm_sub_div_norm_sub (f : ℂ → ℂ) {z b c : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    (1 - ‖f z‖) / (1 - ‖z‖) ≤ ‖(f z - c) / ((‖z‖ : ℂ) - ‖b‖)‖ := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  have hden : ‖(‖z‖ : ℂ) - ‖b‖‖ = 1 - ‖z‖ := by
    rw [hb, Complex.ofReal_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_comm, abs_of_pos h1z_pos]
  rw [norm_div, hden]
  refine div_le_div_of_nonneg_right ?_ h1z_pos.le
  have htri : ‖c‖ - ‖f z‖ ≤ ‖c - f z‖ := norm_sub_norm_le c (f z)
  rwa [hc, norm_sub_rev] at htri

/-- Combined pointwise boundary difference-quotient chain on $B(0, 1)$. -/
theorem pointwise_boundary_quotient_chain {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    {z b c : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    (1 + ‖z‖) / (1 + ‖deriv f 0‖ * ‖z‖) ≤ (1 - ‖f z‖) / (1 - ‖z‖) ∧
      (1 - ‖f z‖) / (1 - ‖z‖) ≤ ‖(f z - c) / ((‖z‖ : ℂ) - ‖b‖)‖ :=
  ⟨one_add_norm_div_le_one_sub_norm_div hf hz,
    one_sub_norm_div_le_norm_sub_div_norm_sub f hz hb hc⟩

/-! ### Sequential `liminf` boundary Schwarz inequalities in `ℝ≥0∞` -/

/-- Sequential `liminf` boundary Schwarz chain in `ℝ≥0∞` along any interior sequence `z n ∈ B(0, 1)`
whose norms tend to `1` (`‖z n‖ → 1`). -/
theorem liminf_boundary_quotient_ge_of_tendsto_norm_one {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    {b c : ℂ} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) {z : ℕ → ℂ}
    (hz : ∀ n, z n ∈ ball (0 : ℂ) 1)
    (hznorm : Tendsto (fun n ↦ ‖z n‖) atTop (𝓝 1)) :
    ENNReal.ofReal (2 / (1 + ‖deriv f 0‖)) ≤
        liminf (fun n ↦ ENNReal.ofReal ((1 - ‖f (z n)‖) / (1 - ‖z n‖))) atTop ∧
      liminf (fun n ↦ ENNReal.ofReal ((1 - ‖f (z n)‖) / (1 - ‖z n‖))) atTop ≤
        liminf (fun n ↦ ‖(f (z n) - c) / ((‖z n‖ : ℂ) - ‖b‖)‖ₑ) atTop := by
  have hlim_real :
      Tendsto (fun n ↦ (1 + ‖z n‖) / (1 + ‖deriv f 0‖ * ‖z n‖)) atTop
        (𝓝 (2 / (1 + ‖deriv f 0‖))) := by
    have hnum : Tendsto (fun n ↦ 1 + ‖z n‖) atTop (𝓝 (1 + 1)) :=
      tendsto_const_nhds.add hznorm
    have hden : Tendsto (fun n ↦ 1 + ‖deriv f 0‖ * ‖z n‖) atTop (𝓝 (1 + ‖deriv f 0‖ * 1)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hznorm)
    have hden_ne : 1 + ‖deriv f 0‖ * 1 ≠ 0 := by positivity
    have hdiv := hnum.div hden hden_ne
    have heq : (1 + 1) / (1 + ‖deriv f 0‖ * 1) = 2 / (1 + ‖deriv f 0‖) := by ring
    rwa [heq] at hdiv
  have hlim_enn :
      Tendsto (fun n ↦ ENNReal.ofReal ((1 + ‖z n‖) / (1 + ‖deriv f 0‖ * ‖z n‖))) atTop
        (𝓝 (ENNReal.ofReal (2 / (1 + ‖deriv f 0‖)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_real
  constructor
  · rw [← hlim_enn.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
    exact ENNReal.ofReal_le_ofReal (one_add_norm_div_le_one_sub_norm_div hf (hz n))
  · refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (one_sub_norm_div_le_norm_sub_div_norm_sub f (hz n) hb hc)

/-- Sequential `liminf` boundary Schwarz inequality for any disk sequence $z_n \in B(0, 1)$
converging to a boundary point $b$ with $\|b\| = 1$, against any unimodular target $c$ with
$\|c\| = 1$. Formulated in `ℝ≥0∞` so tangential limits $+\infty$ are handled without truncation. -/
theorem liminf_boundary_quotient_ge_of_tendsto {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    {b c : ℂ} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) {z : ℕ → ℂ}
    (hz : ∀ n, z n ∈ ball (0 : ℂ) 1) (hzb : Tendsto z atTop (𝓝 b)) :
    ENNReal.ofReal (2 / (1 + ‖deriv f 0‖)) ≤
        liminf (fun n ↦ ENNReal.ofReal ((1 - ‖f (z n)‖) / (1 - ‖z n‖))) atTop ∧
      liminf (fun n ↦ ENNReal.ofReal ((1 - ‖f (z n)‖) / (1 - ‖z n‖))) atTop ≤
        liminf (fun n ↦ ‖(f (z n) - c) / ((‖z n‖ : ℂ) - ‖b‖)‖ₑ) atTop := by
  have hznorm : Tendsto (fun n ↦ ‖z n‖) atTop (𝓝 1) := by
    rw [← hb]
    exact hzb.norm
  exact liminf_boundary_quotient_ge_of_tendsto_norm_one hf hb hc hz hznorm

/-- If a Schwarz map sends a disk sequence $z_n \in B(0, 1)$ to a unimodular limit $c$ with
$\|c\| = 1$, then $\|z_n\| \to 1$ automatically by the Schwarz lemma. -/
theorem tendsto_norm_one_of_tendsto_map_sphere {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    {c : ℂ} (hc : ‖c‖ = 1) {z : ℕ → ℂ} (hz : ∀ n, z n ∈ ball (0 : ℂ) 1)
    (hfc : Tendsto (f ∘ z) atTop (𝓝 c)) :
    Tendsto (fun n ↦ ‖z n‖) atTop (𝓝 1) := by
  have hfnorm : Tendsto (fun n ↦ ‖f (z n)‖) atTop (𝓝 1) := by
    rw [← hc]
    exact hfc.norm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hfnorm tendsto_const_nhds
    (fun n ↦ hf.norm_le_norm (hz n)) (fun n ↦ (mem_ball_zero_iff.mp (hz n)).le)

/-- Companion sequential `liminf` boundary Schwarz inequality driven by boundary-value convergence
$f(z_n) \to c$ ($\|c\| = 1$) without requiring $z_n$ itself to converge to a single point $b$. -/
theorem liminf_boundary_quotient_ge_of_tendsto_map {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    {b c : ℂ} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) {z : ℕ → ℂ}
    (hz : ∀ n, z n ∈ ball (0 : ℂ) 1) (hfc : Tendsto (f ∘ z) atTop (𝓝 c)) :
    ENNReal.ofReal (2 / (1 + ‖deriv f 0‖)) ≤
        liminf (fun n ↦ ENNReal.ofReal ((1 - ‖f (z n)‖) / (1 - ‖z n‖))) atTop ∧
      liminf (fun n ↦ ENNReal.ofReal ((1 - ‖f (z n)‖) / (1 - ‖z n‖))) atTop ≤
        liminf (fun n ↦ ‖(f (z n) - c) / ((‖z n‖ : ℂ) - ‖b‖)‖ₑ) atTop :=
  liminf_boundary_quotient_ge_of_tendsto_norm_one hf hb hc hz
    (tendsto_norm_one_of_tendsto_map_sphere hf hc hz hfc)

/-! ### Radial-derivative and boundary-derivative Schwarz inequalities -/

/-- Radial-derivative boundary Schwarz inequality: if $f$ is a Schwarz map, $\|b\| = \|c\| = 1$,
and the radial difference quotient $\frac{f(t b) - c}{(t - 1) b}$ converges to $f'$ as $t \to 1^-$,
then $f(t b) \to c$ radially and $\|f'\| \ge \frac{2}{1 + \|f'(0)\|}$. -/
theorem two_div_le_norm_of_tendsto_radial_slope {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    {b c f' : ℂ} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hrad : Tendsto (fun t : ℝ ↦ (f ((t : ℂ) * b) - c) / (((t : ℂ) - 1) * b))
      (𝓝[<] 1) (𝓝 f')) :
    Tendsto (fun t : ℝ ↦ f ((t : ℂ) * b)) (𝓝[<] 1) (𝓝 c) ∧
      2 / (1 + ‖deriv f 0‖) ≤ ‖f'‖ := by
  have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (hb.symm ▸ one_ne_zero)
  refine ⟨?_, ?_⟩
  · have hsub_zero : Tendsto (fun t : ℝ ↦ (((t : ℂ) - 1) * b)) (𝓝[<] 1) (𝓝 0) := by
      have hcont : Continuous fun t : ℝ ↦ (((t : ℂ) - 1) * b) :=
        (Complex.continuous_ofReal.sub continuous_const).mul continuous_const
      simpa using (hcont.continuousWithinAt (s := Iio 1) (x := 1)).tendsto
    have hprod : Tendsto
        (fun t : ℝ ↦ ((f ((t : ℂ) * b) - c) / (((t : ℂ) - 1) * b)) * (((t : ℂ) - 1) * b))
        (𝓝[<] 1) (𝓝 (f' * 0)) := hrad.mul hsub_zero
    rw [mul_zero] at hprod
    have hev :
        (fun t : ℝ ↦ ((f ((t : ℂ) * b) - c) / (((t : ℂ) - 1) * b)) * (((t : ℂ) - 1) * b)) =ᶠ[𝓝[<] 1]
          (fun t : ℝ ↦ f ((t : ℂ) * b) - c) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht1 : (t : ℂ) - 1 ≠ 0 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
        exact sub_ne_zero.mpr (mem_Iio.mp ht).ne
      exact div_mul_cancel₀ _ (mul_ne_zero ht1 hb0)
    have hsub_lim : Tendsto (fun t : ℝ ↦ f ((t : ℂ) * b) - c) (𝓝[<] 1) (𝓝 0) :=
      hprod.congr' hev
    simpa using hsub_lim.add_const c
  · have hioo : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Ioi 0, isOpen_Ioi.mem_nhds zero_lt_one, fun _ hx ↦ ⟨hx.1, hx.2⟩⟩
    have hlow_lim :
        Tendsto (fun t : ℝ ↦ (1 + t) / (1 + ‖deriv f 0‖ * t)) (𝓝[<] 1)
          (𝓝 (2 / (1 + ‖deriv f 0‖))) := by
      have hnum : ContinuousAt (fun t : ℝ ↦ 1 + t) 1 :=
        continuousAt_const.add continuousAt_id
      have hden : ContinuousAt (fun t : ℝ ↦ 1 + ‖deriv f 0‖ * t) 1 :=
        continuousAt_const.add (continuousAt_const.mul continuousAt_id)
      have hden_ne : 1 + ‖deriv f 0‖ * (1 : ℝ) ≠ 0 := by positivity
      have hcont : ContinuousWithinAt (fun t : ℝ ↦ (1 + t) / (1 + ‖deriv f 0‖ * t)) (Iio 1) 1 :=
        (hnum.div hden hden_ne).continuousWithinAt
      have heq : (1 + (1 : ℝ)) / (1 + ‖deriv f 0‖ * 1) = 2 / (1 + ‖deriv f 0‖) := by ring
      have hlim := hcont.tendsto
      rwa [heq] at hlim
    have hev_le :
        (fun t : ℝ ↦ (1 + t) / (1 + ‖deriv f 0‖ * t)) ≤ᶠ[𝓝[<] 1]
          (fun t : ℝ ↦ ‖(f ((t : ℂ) * b) - c) / (((t : ℂ) - 1) * b)‖) := by
      filter_upwards [hioo] with t ht
      have htb_norm : ‖(t : ℂ) * b‖ = t := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1, hb, mul_one]
      have htb_ball : (t : ℂ) * b ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, htb_norm]
        exact ht.2
      have hchain := pointwise_boundary_quotient_chain hf htb_ball hb hc
      have hstep := hchain.1.trans hchain.2
      rw [htb_norm] at hstep
      have hden1 : ‖((t : ℂ) - 1) * b‖ = 1 - t := by
        rw [norm_mul, hb, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_sub_comm, abs_of_pos (sub_pos.mpr ht.2)]
      have hden2 : ‖((t : ℝ) : ℂ) - ‖b‖‖ = 1 - t := by
        rw [hb, Complex.ofReal_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_sub_comm, abs_of_pos (sub_pos.mpr ht.2)]
      rw [norm_div, hden2] at hstep
      rwa [norm_div, hden1]
    exact le_of_tendsto_of_tendsto hlow_lim hrad.norm hev_le

/-- Radial restriction of a disk derivative at a boundary point $b \in \partial B(0, 1)$. -/
theorem tendsto_radial_slope_of_hasDerivWithinAt_ball {f : ℂ → ℂ} {b f' : ℂ}
    (hb : ‖b‖ = 1) (hdf : HasDerivWithinAt f f' (ball (0 : ℂ) 1) b) :
    Tendsto (fun t : ℝ ↦ (f ((t : ℂ) * b) - f b) / (((t : ℂ) - 1) * b))
      (𝓝[<] 1) (𝓝 f') := by
  have hb_not_mem : b ∉ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hb]
    exact lt_irrefl 1
  have hslope : Tendsto (slope f b) (𝓝[ball (0 : ℂ) 1] b) (𝓝 f') :=
    (hasDerivWithinAt_iff_tendsto_slope' hb_not_mem).mp hdf
  have hioo : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioi 0, isOpen_Ioi.mem_nhds zero_lt_one, fun _ hx ↦ ⟨hx.1, hx.2⟩⟩
  have hrad_to_ball : Tendsto (fun t : ℝ ↦ (t : ℂ) * b) (𝓝[<] 1) (𝓝[ball (0 : ℂ) 1] b) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous fun t : ℝ ↦ (t : ℂ) * b :=
        Complex.continuous_ofReal.mul continuous_const
      simpa using (hcont.continuousWithinAt (s := Iio 1) (x := 1)).tendsto
    · filter_upwards [hioo] with t ht
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1, hb,
        mul_one]
      exact ht.2
  have hcomp := hslope.comp hrad_to_ball
  refine hcomp.congr fun t ↦ ?_
  simp only [Function.comp_apply, slope_def_field]
  congr 1
  ring

/-- Uniqueness of disk derivatives `HasDerivWithinAt f · (ball 0 1) b` at any boundary point
$b$ with $\|b\| = 1$. -/
theorem hasDerivWithinAt_ball_unique {f : ℂ → ℂ} {b f₁' f₂' : ℂ} (hb : ‖b‖ = 1)
    (h₁ : HasDerivWithinAt f f₁' (ball (0 : ℂ) 1) b)
    (h₂ : HasDerivWithinAt f f₂' (ball (0 : ℂ) 1) b) : f₁' = f₂' :=
  tendsto_nhds_unique
    (tendsto_radial_slope_of_hasDerivWithinAt_ball hb h₁)
    (tendsto_radial_slope_of_hasDerivWithinAt_ball hb h₂)

/-- **Osserman's Boundary Schwarz Lemma**: if $f$ is holomorphic on $B(0, 1)$, maps $B(0, 1)$ into
$B(0, 1)$, fixes $0$, and has boundary value of modulus $1$ and complex derivative $f'$ along
$B(0, 1)$ at a boundary point $b$ with $\|b\| = 1$, then
$$\|f'\| \ge \frac{2}{1 + \|f'(0)\|}.$$ -/
theorem two_div_le_norm_of_hasDerivWithinAt_ball {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    {b f' : ℂ} (hb : ‖b‖ = 1) (hfb : ‖f b‖ = 1)
    (hdf : HasDerivWithinAt f f' (ball (0 : ℂ) 1) b) :
    2 / (1 + ‖deriv f 0‖) ≤ ‖f'‖ :=
  (two_div_le_norm_of_tendsto_radial_slope hf hb hfb
    (tendsto_radial_slope_of_hasDerivWithinAt_ball hb hdf)).2

/-- `derivWithin` formulation of Osserman's Boundary Schwarz Lemma on `Metric.ball (0 : ℂ) 1`. -/
theorem two_div_le_norm_derivWithin_ball {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    {b : ℂ} (hb : ‖b‖ = 1) (hfb : ‖f b‖ = 1)
    (hdf : DifferentiableWithinAt ℂ f (ball (0 : ℂ) 1) b) :
    2 / (1 + ‖deriv f 0‖) ≤ ‖derivWithin f (ball (0 : ℂ) 1) b‖ :=
  two_div_le_norm_of_hasDerivWithinAt_ball hf hb hfb hdf.hasDerivWithinAt

/-- Two-dimensional `deriv` formulation of Osserman's Boundary Schwarz Lemma when $f$ is complex
differentiable at $b$. -/
theorem two_div_le_norm_deriv_of_differentiableAt {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    {b : ℂ} (hb : ‖b‖ = 1) (hfb : ‖f b‖ = 1) (hdf : DifferentiableAt ℂ f b) :
    2 / (1 + ‖deriv f 0‖) ≤ ‖deriv f b‖ :=
  two_div_le_norm_of_hasDerivWithinAt_ball hf hb hfb hdf.hasDerivAt.hasDerivWithinAt

/-! ### Gilbarg's strict magnification corollary and sharpness -/

/-- Boundary magnification lower bound: under the hypotheses of the boundary Schwarz lemma,
$\|f'\| \ge 1$. -/
theorem one_le_norm_of_hasDerivWithinAt_ball {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    {b f' : ℂ} (hb : ‖b‖ = 1) (hfb : ‖f b‖ = 1)
    (hdf : HasDerivWithinAt f f' (ball (0 : ℂ) 1) b) :
    1 ≤ ‖f'‖ := by
  have h1 : 1 ≤ 2 / (1 + ‖deriv f 0‖) := by
    have hd0 : ‖deriv f 0‖ ≤ 1 := norm_deriv_zero_le_one hf
    have hpos : 0 < 1 + ‖deriv f 0‖ := by positivity
    rw [one_le_div hpos]
    linarith
  exact h1.trans (two_div_le_norm_of_hasDerivWithinAt_ball hf hb hfb hdf)

/-- Gilbarg's strict boundary magnification theorem: if $f$ is not a rotation on $B(0, 1)$, then
$\|f'\| > 1$. -/
theorem one_lt_norm_of_not_isDiscRotation {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    (hrot : ¬ IsDiscRotation f) {b f' : ℂ} (hb : ‖b‖ = 1) (hfb : ‖f b‖ = 1)
    (hdf : HasDerivWithinAt f f' (ball (0 : ℂ) 1) b) :
    1 < ‖f'‖ := by
  have h1 : 1 < 2 / (1 + ‖deriv f 0‖) := by
    have hd0 : ‖deriv f 0‖ < 1 := (norm_deriv_zero_lt_one_iff_not_isDiscRotation hf).mpr hrot
    have hpos : 0 < 1 + ‖deriv f 0‖ := by positivity
    rw [one_lt_div hpos]
    linarith
  exact lt_of_lt_of_le h1 (two_div_le_norm_of_hasDerivWithinAt_ball hf hb hfb hdf)

/-- Exact characterization of unit boundary magnification: $\|f'\| = 1$ if and only if $f$ is a
rotation on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_boundary_deriv_eq_one_iff_isDiscRotation {f : ℂ → ℂ} (hf : IsSchwarzMap f)
    {b f' : ℂ} (hb : ‖b‖ = 1) (hfb : ‖f b‖ = 1)
    (hdf : HasDerivWithinAt f f' (ball (0 : ℂ) 1) b) :
    ‖f'‖ = 1 ↔ IsDiscRotation f := by
  constructor
  · intro heq
    by_contra hrot
    exact (one_lt_norm_of_not_isDiscRotation hf hrot hb hfb hdf).ne' heq
  · intro hrot
    rcases isDiscRotation_iff_exists_norm_eq_one.mp hrot with ⟨u, hu, heq⟩
    have hcont : Tendsto f (𝓝[ball (0 : ℂ) 1] b) (𝓝 (f b)) := hdf.continuousWithinAt
    have hioo : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Ioi 0, isOpen_Ioi.mem_nhds zero_lt_one, fun _ hx ↦ ⟨hx.1, hx.2⟩⟩
    have hrad_ball : Tendsto (fun t : ℝ ↦ (t : ℂ) * b) (𝓝[<] 1) (𝓝[ball (0 : ℂ) 1] b) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc1 : Continuous fun t : ℝ ↦ (t : ℂ) * b :=
          Complex.continuous_ofReal.mul continuous_const
        simpa using (hc1.continuousWithinAt (s := Iio 1) (x := 1)).tendsto
      · filter_upwards [hioo] with t ht
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1, hb,
          mul_one]
        exact ht.2
    have hfb_lim1 : Tendsto (fun t : ℝ ↦ f ((t : ℂ) * b)) (𝓝[<] 1) (𝓝 (f b)) :=
      hcont.comp hrad_ball
    have hfb_lim2 : Tendsto (fun t : ℝ ↦ f ((t : ℂ) * b)) (𝓝[<] 1) (𝓝 (u * b)) := by
      have hc2 : Continuous fun t : ℝ ↦ u * ((t : ℂ) * b) :=
        continuous_const.mul (Complex.continuous_ofReal.mul continuous_const)
      have hlim : Tendsto (fun t : ℝ ↦ u * ((t : ℂ) * b)) (𝓝[<] 1) (𝓝 (u * b)) := by
        simpa using (hc2.continuousWithinAt (s := Iio 1) (x := 1)).tendsto
      refine hlim.congr' ?_
      filter_upwards [hioo] with t ht
      have hmem : (t : ℂ) * b ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1, hb,
          mul_one]
        exact ht.2
      exact (heq hmem).symm
    have hfb_eq : f b = u * b := tendsto_nhds_unique hfb_lim1 hfb_lim2
    have hdu : HasDerivWithinAt f u (ball (0 : ℂ) 1) b := by
      have hlin : HasDerivWithinAt (fun z : ℂ ↦ u * z) u (ball (0 : ℂ) 1) b := by
        simpa using ((hasDerivAt_id' b).const_mul u).hasDerivWithinAt
      exact hlin.congr heq hfb_eq
    rw [hasDerivWithinAt_ball_unique hb hdf hdu]
    exact hu

/-- Sharpness of Osserman's boundary Schwarz inequality: for every $a \in [0, 1]$ and every pair of
unimodular boundary points $b, c \in \mathbb{C}$ with $\|b\| = \|c\| = 1$, there exists a Schwarz
map $f$ differentiable at $b$ with $\|f'(0)\| = a$, $f(b) = c$, and
$\|f'(b)\| = \frac{2}{1 + \|f'(0)\|}$. -/
theorem exists_isSchwarzMap_attaining_boundary_bound {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {b c : ℂ} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    ∃ f : ℂ → ℂ, IsSchwarzMap f ∧ ‖deriv f 0‖ = a ∧ f b = c ∧ DifferentiableAt ℂ f b ∧
      ‖deriv f b‖ = 2 / (1 + ‖deriv f 0‖) := by
  obtain ⟨hval, hd0, hdb⟩ := hasDerivAt_ossermanPointedExtremal hb hc ha0
  refine ⟨ossermanPointedExtremal b c a, isSchwarzMap_ossermanPointedExtremal hb hc ha0 ha1,
    hd0, hval, hdb.differentiableAt, ?_⟩
  rw [hdb.deriv, hd0, norm_mul, norm_div, hc, hb, div_one, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]

/-! ### Julia's boundary multiplier identity -/

private lemma boundary_multiplier_im_sign {h : ℂ → ℂ}
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {b h' : ℂ} (hb : ‖b‖ = 1) (hhb : ‖h b‖ = 1)
    (hdh : HasDerivWithinAt h h' (ball (0 : ℂ) 1) b) {ε : ℝ} (hε : ε ^ 2 = 1) :
    -ε * (b * h' / h b).im ≤ 0 := by
  have hconj_hb : conj (h b) = (h b)⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_left
    rw [Complex.conj_mul', hhb]
    norm_num
  have hlam_conj : conj (h b) * b * h' = b * h' / h b := by
    rw [hconj_hb]
    ring
  let w : ℝ → ℂ := fun s ↦ (((1 - s ^ 2 : ℝ) : ℂ) + ((ε * s : ℝ) : ℂ) * Complex.I) * b
  have hioo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio 1, isOpen_Iio.mem_nhds zero_lt_one, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  have hw_ball : ∀ s ∈ Ioo (0 : ℝ) 1, w s ∈ ball (0 : ℂ) 1 := by
    intro s hs
    rw [mem_ball_zero_iff]
    have hsq : ‖w s‖ ^ 2 < 1 := by
      dsimp only [w]
      rw [norm_mul, hb, mul_one, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      have : (1 - s ^ 2) * (1 - s ^ 2) + (ε * s) * (ε * s) =
          1 - s ^ 2 * (1 - s ^ 2) + (ε ^ 2 - 1) * s ^ 2 := by ring
      rw [this, hε, sub_self, zero_mul, add_zero]
      have hs_pos : 0 < s ^ 2 * (1 - s ^ 2) :=
        mul_pos (sq_pos_of_pos hs.1) (by nlinarith [hs.1, hs.2])
      linarith
    nlinarith [norm_nonneg (w s)]
  have hb_not_mem : b ∉ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hb]
    exact lt_irrefl 1
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' hb_not_mem).mp hdh
  have hw_tendsto : Tendsto w (𝓝[>] 0) (𝓝[ball (0 : ℂ) 1] b) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous w := by
        dsimp only [w]
        fun_prop
      have hw0 : w 0 = b := by simp [w]
      have hlim := (hcont.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
      rwa [hw0] at hlim
    · filter_upwards [hioo] with s hs
      exact hw_ball s hs
  have hcomp_slope : Tendsto (fun s : ℝ ↦ (h (w s) - h b) / (w s - b)) (𝓝[>] 0) (𝓝 h') := by
    simpa [Function.comp_def, slope_def_field] using hslope.comp hw_tendsto
  have hw_dir : Tendsto (fun s : ℝ ↦ (w s - b) / (s : ℂ)) (𝓝[>] 0)
      (𝓝 ((ε : ℂ) * Complex.I * b)) := by
    have hcont : Continuous fun s : ℝ ↦ (((-s : ℝ) : ℂ) + (ε : ℂ) * Complex.I) * b := by
      fun_prop
    have hlim : Tendsto (fun s : ℝ ↦ (((-s : ℝ) : ℂ) + (ε : ℂ) * Complex.I) * b)
        (𝓝[>] 0) (𝓝 ((ε : ℂ) * Complex.I * b)) := by
      simpa using (hcont.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hs).ne'
    dsimp only [w]
    push_cast
    field_simp [hs0]
    ring
  have hprod_lim : Tendsto
      (fun s : ℝ ↦ conj (h b) * (((h (w s) - h b) / (w s - b)) * ((w s - b) / (s : ℂ))))
      (𝓝[>] 0) (𝓝 (conj (h b) * (h' * ((ε : ℂ) * Complex.I * b)))) :=
    (hcomp_slope.mul hw_dir).const_mul (conj (h b))
  have hlim_val :
      conj (h b) * (h' * ((ε : ℂ) * Complex.I * b)) = (ε : ℂ) * Complex.I * (b * h' / h b) := by
    rw [← hlam_conj]
    ring
  rw [hlim_val] at hprod_lim
  have hre_lim : Tendsto
      (fun s : ℝ ↦ (conj (h b) * (((h (w s) - h b) / (w s - b)) * ((w s - b) / (s : ℂ)))).re)
      (𝓝[>] 0) (𝓝 (((ε : ℂ) * Complex.I * (b * h' / h b)).re)) :=
    Complex.continuous_re.continuousAt.tendsto.comp hprod_lim
  have htarget_re : ((ε : ℂ) * Complex.I * (b * h' / h b)).re = -ε * (b * h' / h b).im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [htarget_re] at hre_lim
  refine le_of_tendsto hre_lim ?_
  filter_upwards [hioo] with s hs
  have hw_ne_b : w s - b ≠ 0 := by
    intro h0
    have heq : w s = b := sub_eq_zero.mp h0
    have hlt : ‖w s‖ < 1 := mem_ball_zero_iff.mp (hw_ball s hs)
    rw [heq, hb] at hlt
    exact lt_irrefl 1 hlt
  have hcancel :
      conj (h b) * (((h (w s) - h b) / (w s - b)) * ((w s - b) / (s : ℂ))) =
        (conj (h b) * h (w s) - 1) / (s : ℂ) := by
    have hchb : conj (h b) * h b = 1 := by
      rw [Complex.conj_mul', hhb]
      norm_num
    rw [div_mul_div_cancel₀ hw_ne_b, mul_div_assoc', mul_sub, hchb]
  rw [hcancel, Complex.div_ofReal_re]
  apply div_nonpos_of_nonpos_of_nonneg _ hs.1.le
  rw [Complex.sub_re, Complex.one_re, sub_nonpos]
  calc
    (conj (h b) * h (w s)).re ≤ ‖conj (h b) * h (w s)‖ := Complex.re_le_norm _
    _ = ‖h (w s)‖ := by rw [norm_mul, norm_conj, hhb, one_mul]
    _ ≤ 1 := (mem_ball_zero_iff.mp (hmaps (hw_ball s hs))).le

/-- **Julia's boundary multiplier identity**: if $h$ maps $B(0, 1)$ into $B(0, 1)$, $\|b\| = 1$,
$\|h(b)\| = 1$, and $h$ has complex derivative $h'$ along $B(0, 1)$ at $b$, then
$$\frac{b h'}{h(b)} = \|h'\|.$$ -/
theorem boundary_multiplier_eq_norm {h : ℂ → ℂ}
    (hmaps : MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {b h' : ℂ} (hb : ‖b‖ = 1) (hhb : ‖h b‖ = 1)
    (hdh : HasDerivWithinAt h h' (ball (0 : ℂ) 1) b) :
    b * h' / h b = (‖h'‖ : ℂ) := by
  have hconj_hb : conj (h b) = (h b)⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_left
    rw [Complex.conj_mul', hhb]
    norm_num
  set lam : ℂ := b * h' / h b with hlam_def
  have hlam_conj : conj (h b) * b * h' = lam := by
    rw [hlam_def, hconj_hb]
    ring
  have hlam_norm : ‖lam‖ = ‖h'‖ := by
    rw [hlam_def, norm_div, norm_mul, hb, hhb, one_mul, div_one]
  -- Step 1: Radial approach gives `0 ≤ lam.re`.
  have hre_nonneg : 0 ≤ lam.re := by
    have hrad := tendsto_radial_slope_of_hasDerivWithinAt_ball hb hdh
    have hmul : Tendsto
        (fun t : ℝ ↦ (conj (h b) * b) * ((h ((t : ℂ) * b) - h b) / (((t : ℂ) - 1) * b)))
        (𝓝[<] 1) (𝓝 lam) := by
      rw [← hlam_conj]
      exact hrad.const_mul (conj (h b) * b)
    have hre_lim : Tendsto
        (fun t : ℝ ↦ ((conj (h b) * b) * ((h ((t : ℂ) * b) - h b) / (((t : ℂ) - 1) * b))).re)
        (𝓝[<] 1) (𝓝 lam.re) :=
      Complex.continuous_re.continuousAt.tendsto.comp hmul
    have hioo : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Ioi 0, isOpen_Ioi.mem_nhds zero_lt_one, fun _ hx ↦ ⟨hx.1, hx.2⟩⟩
    have hb_ne : b ≠ 0 := norm_ne_zero_iff.mp (hb.symm ▸ one_ne_zero)
    refine ge_of_tendsto hre_lim ?_
    filter_upwards [hioo] with t ht
    have htb_ball : (t : ℂ) * b ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1, hb,
        mul_one]
      exact ht.2
    have hsimp :
        (conj (h b) * b) * ((h ((t : ℂ) * b) - h b) / (((t : ℂ) - 1) * b)) =
          (1 - conj (h b) * h ((t : ℂ) * b)) / ((1 - t : ℝ) : ℂ) := by
      have ht1 : (t : ℂ) - 1 ≠ 0 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
        exact sub_ne_zero.mpr ht.2.ne
      have hchb : conj (h b) * h b = 1 := by
        rw [Complex.conj_mul', hhb]
        norm_num
      have ht1_rev : ((1 - t : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sub_pos.mpr ht.2).ne'
      rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero ht1 hb_ne) ht1_rev]
      push_cast
      linear_combination -((1 : ℂ) - (t : ℂ)) * b * hchb
    rw [hsimp, Complex.div_ofReal_re]
    apply div_nonneg _ (sub_pos.mpr ht.2).le
    rw [Complex.sub_re, Complex.one_re, sub_nonneg]
    calc
      (conj (h b) * h ((t : ℂ) * b)).re ≤ ‖conj (h b) * h ((t : ℂ) * b)‖ := Complex.re_le_norm _
      _ = ‖h ((t : ℂ) * b)‖ := by rw [norm_mul, norm_conj, hhb, one_mul]
      _ ≤ 1 := (mem_ball_zero_iff.mp (hmaps htb_ball)).le
  -- Step 2: Tangential interior curves `w_±(s) = ((1 - s^2) ± i s) * b` give `lam.im = 0`.
  have him1 : -lam.im ≤ 0 := by
    simpa [hlam_def] using boundary_multiplier_im_sign hmaps hb hhb hdh (ε := 1) (by norm_num)
  have him2 : lam.im ≤ 0 := by
    simpa [hlam_def] using boundary_multiplier_im_sign hmaps hb hhb hdh (ε := -1) (by norm_num)
  have him_zero : lam.im = 0 := by linarith
  have hlam_eq_re : lam = (lam.re : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im lam]
    rw [him_zero, Complex.ofReal_zero, zero_mul, add_zero]
  have hre_eq_norm : lam.re = ‖h'‖ := by
    symm
    calc
      ‖h'‖ = ‖lam‖ := hlam_norm.symm
      _ = ‖(lam.re : ℂ)‖ := congrArg norm hlam_eq_re
      _ = lam.re := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre_nonneg]
  rw [hlam_eq_re, hre_eq_norm]

end PaperLib.Complex
