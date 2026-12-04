module

public import PaperLib.Analysis.PDE.DispersiveDivergence.Basic

import PaperLib.Analysis.PDE.DispersiveDivergence.Sharpness
import PaperLib.Meta.Megatheorem

/-!
# Wave Propagator Cone-Decoupling Divergence-Set Dimension Pillar

Unified canonical megatheorem pillar for the Barceló–Bennett–Carbery–Rogers ($n = 2$ and
high-regularity $n \ge 2$) and Ham–Ko–Lee ($n \ge 3$) cone-decoupling divergence-set
Hausdorff-dimension upper bounds for the half-wave propagator $\psi_{\mathrm{W}}(r) = r$ on the
physical-space Bessel-potential Sobolev space `H^{s}(EuclideanSpace ℝ (Fin n))`, parameterized by
the continuous antitone critical Sobolev regularity threshold `waveCriticalRegularity n α`,
together with `@[megatheorem_corollary]` derivations of the dimension-specific ($n = 2$, $n = 3$,
and $n \ge 4$) and endpoint-inclusive physical-space and frequency-side upper bounds, and
unconditional base-case and sharpness companion theorems proved under standard Lean axioms.

## Main definitions

* `PaperLib.DispersiveDivergence.waveCriticalRegularity`: unified critical Sobolev regularity
  threshold $s_{\mathrm{W}}(n, \alpha)$ across all spatial dimensions $n \ge 2$ and target
  Hausdorff dimensions $\alpha \in [0, n]$.

## Main results

* `PaperLib.DispersiveDivergence.waveCriticalRegularity_antitone`,
  `PaperLib.DispersiveDivergence.waveCriticalRegularity_zero`,
  `PaperLib.DispersiveDivergence.waveCriticalRegularity_self`,
  `PaperLib.DispersiveDivergence.waveCriticalRegularity_eq_low`,
  `PaperLib.DispersiveDivergence.waveCriticalRegularity_two_mid`,
  `PaperLib.DispersiveDivergence.waveCriticalRegularity_two_high`,
  `PaperLib.DispersiveDivergence.waveCriticalRegularity_three_high`,
  `PaperLib.DispersiveDivergence.waveCriticalRegularity_mid`, and
  `PaperLib.DispersiveDivergence.waveCriticalRegularity_high`: monotonicity, endpoint evaluations,
  and closed-form regime evaluations of `waveCriticalRegularity` proved under standard Lean axioms.
* `PaperLib.DispersiveDivergence.wave_divergenceDim_le_of_waveCriticalRegularity_lt`: sole
  canonical megatheorem pillar — for every $n \ge 2$, $\alpha \in [0, n]$, and
  $s > s_{\mathrm{W}}(n, \alpha)$, one has
  $\mathfrak{d}^{\mathrm{phys}}_{\mathrm{id}, n}(s) \le \alpha$.
* `PaperLib.DispersiveDivergence.barceloBennettCarberyRogers_wave_divergenceDim_two_le`,
  `PaperLib.DispersiveDivergence.hamKoLee_wave_divergenceDim_three_le`, and
  `PaperLib.DispersiveDivergence.hamKoLee_wave_divergenceDim_le`: `@[megatheorem_corollary]`
  derivations of the planar ($n = 2$), three-dimensional ($n = 3$), and higher-dimensional
  ($n \ge 4$) piecewise linear wave divergence-dimension upper bounds.
* `PaperLib.DispersiveDivergence.waveConeDivergenceUpper`,
  `PaperLib.DispersiveDivergence.wave_divergenceDim_two_le_of_mem_Ico`, and
  `PaperLib.DispersiveDivergence.wave_divergenceDim_three_le_of_mem_Icc`: endpoint-inclusive
  physical-space and frequency-side corollaries.
* `PaperLib.DispersiveDivergence.wave_divergenceDim_base_endpoints`,
  `PaperLib.DispersiveDivergence.not_wave_divergenceDim_subhalf_vanishing`,
  `PaperLib.DispersiveDivergence.not_hamKoLee_wave_three_first_slope_above_one`, and
  `PaperLib.DispersiveDivergence.not_hamKoLee_wave_higher_dim_slopes_above_cutoffs`: unconditional
  companion theorems under standard Lean axioms verifying endpoint base cases at $s = 1 / 2$,
  supercritical vanishing for $s > n / 2$, sub-half non-vanishing for $s < 1 / 2$, and sharpness
  of the three-dimensional and higher-dimensional cone-regime slope cutoffs.

## References

* J. A. Barceló, J. Bennett, A. Carbery, and K. M. Rogers,
  *On the dimension of divergence sets of dispersive equations*,
  Math. Ann. **349** (2011), no. 3, 599–622,
  DOI `10.1007/s00208-010-0529-z` (Theorem 1.3).
* S. Ham, H. Ko, and S. Lee,
  *Dimension of divergence set of the wave equation*,
  Nonlinear Anal. **215** (2022), Paper No. 112631, 13 pp.,
  DOI `10.1016/j.na.2021.112631` (Theorem 1.1 and Corollary 1.2).
-/

public section

noncomputable section

open Set
open scoped ENNReal

namespace PaperLib.DispersiveDivergence

/-! ### Section 1: Unified Critical Wave Sobolev Regularity and Cone-Decoupling Pillar -/

/-- Unified critical Sobolev regularity threshold $s_{\mathrm{W}}(n, \alpha)$ for the half-wave
propagator $\psi_{\mathrm{W}}(r) = r$ in spatial dimension $n \ge 2$ and target Hausdorff
dimension $\alpha \in [0, n]$, combining the Barceló–Bennett–Carbery–Rogers ($n = 2$ and
$\alpha \le (n - 1) / 2$) and Ham–Ko–Lee ($n \ge 3$) cone-decoupling exponents into a single
continuous antitone piecewise affine expression. -/
@[expose]
def waveCriticalRegularity (n : ℕ) (α : ℝ) : ℝ :=
  max (((n : ℝ) - α) / 2)
    (min (((n : ℝ) + 1) / 4)
      (max (((n : ℝ) + 2 - α) / 4)
        (min ((3 * (n : ℝ) + 1 - 2 * α) / 8)
          (((n : ℝ) ^ 2 - (n : ℝ) - 1 - ((n : ℝ) - 2) * α) / (2 * ((n : ℝ) - 1))))))

/-- Definitional unfolding of `waveCriticalRegularity`. -/
theorem waveCriticalRegularity_def (n : ℕ) (α : ℝ) :
    waveCriticalRegularity n α =
      max (((n : ℝ) - α) / 2)
        (min (((n : ℝ) + 1) / 4)
          (max (((n : ℝ) + 2 - α) / 4)
            (min ((3 * (n : ℝ) + 1 - 2 * α) / 8)
              (((n : ℝ) ^ 2 - (n : ℝ) - 1 - ((n : ℝ) - 2) * α) /
                (2 * ((n : ℝ) - 1)))))) := rfl

/-- Evaluation equation for `waveCriticalRegularity`. -/
@[grind =]
theorem waveCriticalRegularity_apply (n : ℕ) (α : ℝ) :
    waveCriticalRegularity n α =
      max (((n : ℝ) - α) / 2)
        (min (((n : ℝ) + 1) / 4)
          (max (((n : ℝ) + 2 - α) / 4)
            (min ((3 * (n : ℝ) + 1 - 2 * α) / 8)
              (((n : ℝ) ^ 2 - (n : ℝ) - 1 - ((n : ℝ) - 2) * α) /
                (2 * ((n : ℝ) - 1)))))) := rfl

/-- For every spatial dimension $n \ge 2$, `waveCriticalRegularity n` is antitone on $\mathbb{R}$.
-/
theorem waveCriticalRegularity_antitone {n : ℕ} (hn : 2 ≤ n) :
    Antitone (waveCriticalRegularity n) := by
  intro α β hαβ
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < 2 * ((n : ℝ) - 1) := by linarith
  simp only [waveCriticalRegularity_apply]
  refine max_le_max (by linarith) (min_le_min le_rfl (max_le_max (by linarith)
    (min_le_min (by linarith) ?_)))
  rw [div_le_div_iff_of_pos_right hden]
  have hmul : ((n : ℝ) - 2) * α ≤ ((n : ℝ) - 2) * β :=
    mul_le_mul_of_nonneg_left hαβ (by linarith)
  linarith

/-- Endpoint value $s_{\mathrm{W}}(n, 0) = n / 2$ for every $n \ge 2$. -/
theorem waveCriticalRegularity_zero {n : ℕ} (hn : 2 ≤ n) :
    waveCriticalRegularity n 0 = (n : ℝ) / 2 := by
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [waveCriticalRegularity_apply, sub_zero, max_eq_left]
  exact (min_le_left _ _).trans (by linarith)

/-- Endpoint value $s_{\mathrm{W}}(n, n) = 1 / 2$ for every $n \ge 2$. -/
theorem waveCriticalRegularity_self {n : ℕ} (hn : 2 ≤ n) :
    waveCriticalRegularity n n = 1 / 2 := by
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [waveCriticalRegularity_apply]
  have hfrac :
      ((n : ℝ) ^ 2 - (n : ℝ) - 1 - ((n : ℝ) - 2) * (n : ℝ)) / (2 * ((n : ℝ) - 1)) = 1 / 2 := by
    field_simp [hden]; ring
  have hknapp : ((n : ℝ) + 2 - (n : ℝ)) / 4 = 1 / 2 := by ring
  have hlow : ((n : ℝ) - (n : ℝ)) / 2 = 0 := by ring
  rw [hfrac, hknapp, hlow]
  have hmax : max (1 / 2 : ℝ) (min ((3 * (n : ℝ) + 1 - 2 * (n : ℝ)) / 8) (1 / 2)) = 1 / 2 :=
    max_eq_left (min_le_right _ _)
  rw [hmax, min_eq_right (by linarith), max_eq_right (by norm_num)]

/-- Low-dimension evaluation $s_{\mathrm{W}}(n, \alpha) = (n - \alpha) / 2$ for $n \ge 2$ and
$\alpha \le (n - 1) / 2$. -/
theorem waveCriticalRegularity_eq_low {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ≤ ((n : ℝ) - 1) / 2) :
    waveCriticalRegularity n α = ((n : ℝ) - α) / 2 := by
  have _hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [waveCriticalRegularity_apply, max_eq_left]
  exact (min_le_left _ _).trans (by linarith)

/-- Planar ($n = 2$) plateau evaluation $s_{\mathrm{W}}(2, \alpha) = 3 / 4$ on $[1 / 2, 1]$. -/
theorem waveCriticalRegularity_two_mid {α : ℝ} (h1 : 1 / 2 ≤ α) (h2 : α ≤ 1) :
    waveCriticalRegularity 2 α = 3 / 4 := by
  rw [waveCriticalRegularity_apply]
  push_cast
  have hfrac : ((2 : ℝ) ^ 2 - 2 - 1 - (2 - 2) * α) / (2 * (2 - 1)) = 1 / 2 := by ring
  rw [hfrac]
  have hmax : max (((2 : ℝ) + 2 - α) / 4) (min ((3 * 2 + 1 - 2 * α) / 8) (1 / 2)) =
      (4 - α) / 4 := by
    rw [show ((2 : ℝ) + 2 - α) / 4 = (4 - α) / 4 by ring]
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  rw [hmax, min_eq_left (by linarith), max_eq_right (by linarith)]
  norm_num

/-- Planar ($n = 2$) high-dimension evaluation $s_{\mathrm{W}}(2, \alpha) = (4 - \alpha) / 4$ on
$[1, 2]$. -/
theorem waveCriticalRegularity_two_high {α : ℝ} (h1 : 1 ≤ α) (h2 : α ≤ 2) :
    waveCriticalRegularity 2 α = (4 - α) / 4 := by
  rw [waveCriticalRegularity_apply]
  push_cast
  have hfrac : ((2 : ℝ) ^ 2 - 2 - 1 - (2 - 2) * α) / (2 * (2 - 1)) = 1 / 2 := by ring
  rw [hfrac]
  have hmax : max (((2 : ℝ) + 2 - α) / 4) (min ((3 * 2 + 1 - 2 * α) / 8) (1 / 2)) =
      (4 - α) / 4 := by
    rw [show ((2 : ℝ) + 2 - α) / 4 = (4 - α) / 4 by ring]
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  rw [hmax, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Three-dimensional ($n = 3$) high-dimension evaluation $s_{\mathrm{W}}(3, \alpha) =
(5 - \alpha) / 4$ for $\alpha \ge 1$. -/
theorem waveCriticalRegularity_three_high {α : ℝ} (h1 : 1 ≤ α) :
    waveCriticalRegularity 3 α = (5 - α) / 4 := by
  rw [waveCriticalRegularity_apply]
  push_cast
  have h1' : ((3 : ℝ) + 2 - α) / 4 = (5 - α) / 4 := by ring
  have h2' : (3 * (3 : ℝ) + 1 - 2 * α) / 8 = (5 - α) / 4 := by ring
  have h3' : ((3 : ℝ) ^ 2 - 3 - 1 - (3 - 2) * α) / (2 * (3 - 1)) = (5 - α) / 4 := by ring
  rw [h1', h2', h3', min_self, max_self, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Middle-dimension evaluation $s_{\mathrm{W}}(n, \alpha) = (3n + 1 - 2\alpha) / 8$ for $n \ge 3$
and $\alpha \in [(n - 1) / 2, (n + 1) / 2]$. -/
theorem waveCriticalRegularity_mid {n : ℕ} (hn : 3 ≤ n) {α : ℝ}
    (h1 : ((n : ℝ) - 1) / 2 ≤ α) (h2 : α ≤ ((n : ℝ) + 1) / 2) :
    waveCriticalRegularity n α = (3 * (n : ℝ) + 1 - 2 * α) / 8 := by
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < 2 * ((n : ℝ) - 1) := by linarith
  rw [waveCriticalRegularity_apply]
  have hmh : (3 * (n : ℝ) + 1 - 2 * α) / 8 ≤
      ((n : ℝ) ^ 2 - (n : ℝ) - 1 - ((n : ℝ) - 2) * α) / (2 * ((n : ℝ) - 1)) := by
    rw [div_le_div_iff₀ (by norm_num) hden]
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 3 by linarith)
      (show 0 ≤ (n : ℝ) + 1 - 2 * α by linarith)]
  have hkm : ((n : ℝ) + 2 - α) / 4 ≤ (3 * (n : ℝ) + 1 - 2 * α) / 8 := by linarith
  have htop : (3 * (n : ℝ) + 1 - 2 * α) / 8 ≤ ((n : ℝ) + 1) / 4 := by linarith
  have hlow : ((n : ℝ) - α) / 2 ≤ (3 * (n : ℝ) + 1 - 2 * α) / 8 := by linarith
  rw [min_eq_left hmh, max_eq_right hkm, min_eq_right htop, max_eq_right hlow]

/-- High-dimension evaluation $s_{\mathrm{W}}(n, \alpha) =
\frac{n^2 - n - 1 - (n - 2)\alpha}{2(n - 1)}$ for $n \ge 3$ and $\alpha \in [(n + 1) / 2, n]$. -/
theorem waveCriticalRegularity_high {n : ℕ} (hn : 3 ≤ n) {α : ℝ}
    (h1 : ((n : ℝ) + 1) / 2 ≤ α) (h2 : α ≤ (n : ℝ)) :
    waveCriticalRegularity n α =
      ((n : ℝ) ^ 2 - (n : ℝ) - 1 - ((n : ℝ) - 2) * α) / (2 * ((n : ℝ) - 1)) := by
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < 2 * ((n : ℝ) - 1) := by linarith
  rw [waveCriticalRegularity_apply]
  have hhm : ((n : ℝ) ^ 2 - (n : ℝ) - 1 - ((n : ℝ) - 2) * α) / (2 * ((n : ℝ) - 1)) ≤
      (3 * (n : ℝ) + 1 - 2 * α) / 8 := by
    rw [div_le_div_iff₀ hden (by norm_num)]
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 3 by linarith)
      (show 0 ≤ 2 * α - ((n : ℝ) + 1) by linarith)]
  have hkh : ((n : ℝ) + 2 - α) / 4 ≤
      ((n : ℝ) ^ 2 - (n : ℝ) - 1 - ((n : ℝ) - 2) * α) / (2 * ((n : ℝ) - 1)) := by
    rw [div_le_div_iff₀ (by norm_num) hden]
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 3 by linarith) (show 0 ≤ (n : ℝ) - α by linarith)]
  have htop : ((n : ℝ) ^ 2 - (n : ℝ) - 1 - ((n : ℝ) - 2) * α) / (2 * ((n : ℝ) - 1)) ≤
      ((n : ℝ) + 1) / 4 := by
    exact hhm.trans (by linarith)
  have hlow : ((n : ℝ) - α) / 2 ≤
      ((n : ℝ) ^ 2 - (n : ℝ) - 1 - ((n : ℝ) - 2) * α) / (2 * ((n : ℝ) - 1)) := by
    rw [div_le_div_iff₀ (by norm_num) hden]
    nlinarith
  rw [min_eq_right hhm, max_eq_right hkh, min_eq_right htop, max_eq_right hlow]

/-- **Unified Barceló–Bennett–Carbery–Rogers and Ham–Ko–Lee wave divergence-dimension upper
bound**: for the half-wave symbol $\psi_{\mathrm{W}}(r) = r$ in every spatial dimension $n \ge 2$,
every target Hausdorff dimension $\alpha \in [0, n]$, and every Sobolev regularity
$s > s_{\mathrm{W}}(n, \alpha) = \mathrm{waveCriticalRegularity}\ n\ \alpha$, the physical-space
maximal divergence-set Hausdorff dimension satisfies
$\mathfrak{d}^{\mathrm{phys}}_{\mathrm{id}, n}(s) \le \alpha$.

Verbatim published sources:
* J. A. Barceló, J. Bennett, A. Carbery, and K. M. Rogers,
  "On the dimension of divergence sets of dispersive equations",
  *Mathematische Annalen* **349** (2011), no. 3, 599–622,
  DOI `10.1007/s00208-010-0529-z`, Theorem 1.3 (planar $n = 2$ and $\alpha \le (n - 1) / 2$ for
  all $n \ge 2$).
* S. Ham, H. Ko, and S. Lee,
  "Dimension of divergence set of the wave equation",
  *Nonlinear Analysis* **215** (2022), Paper No. 112631, 13 pp.,
  DOI `10.1016/j.na.2021.112631`, Theorem 1.1 and Corollary 1.2 (cone-decoupling bounds for
  $n \ge 3$ and $\alpha \in ((n - 1) / 2, n]$).
-/
megatheorem wave_divergenceDim_le_of_waveCriticalRegularity_lt {n : ℕ} (hn : 2 ≤ n)
    {α s : ℝ} (hα0 : 0 ≤ α) (hαn : α ≤ (n : ℝ))
    (hs : waveCriticalRegularity n α < s) :
    dispersiveDivergenceDim (fun r : ℝ ↦ r) n s ≤ ENNReal.ofReal α

/-! ### Section 2: Dimension-Specific Wave Upper Bounds as Corollaries -/

private lemma le_ofReal_of_forall_Ioc {x : ℝ≥0∞} {a b : ℝ} (hab : a < b)
    (h : ∀ α : ℝ, a < α → α ≤ b → x ≤ ENNReal.ofReal α) :
    x ≤ ENNReal.ofReal a := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set δ : ℝ := min (b - a) (ε : ℝ)
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hab) (NNReal.coe_pos.mpr hε)
  have h1 : x ≤ ENNReal.ofReal (a + δ) :=
    h (a + δ) (by linarith) (by linarith [min_le_left (b - a) (ε : ℝ)])
  refine h1.trans (ENNReal.ofReal_add_le.trans ?_)
  gcongr
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

/-- **Barceló–Bennett–Carbery–Rogers planar wave divergence-dimension upper bound**:
for the half-wave symbol $\psi_{\mathrm{W}}(r) = r$ in spatial dimension $n = 2$,
$\mathfrak{d}^{\mathrm{phys}}_{\mathrm{id}, 2}(s) \le 4 - 4s$ on $(1 / 2, 3 / 4)$ and
$\mathfrak{d}^{\mathrm{phys}}_{\mathrm{id}, 2}(s) \le 2 - 2s$ on $(3 / 4, 1]$.

Derived from `wave_divergenceDim_le_of_waveCriticalRegularity_lt`
.
-/
@[megatheorem_corollary]
theorem barceloBennettCarberyRogers_wave_divergenceDim_two_le :
    (∀ s : ℝ, (1 : ℝ) < 2 * s → 4 * s < 3 →
      dispersiveDivergenceDim (fun r : ℝ ↦ r) 2 s ≤ ENNReal.ofReal (4 - 4 * s)) ∧
    (∀ s : ℝ, (3 : ℝ) < 4 * s → s ≤ 1 →
      dispersiveDivergenceDim (fun r : ℝ ↦ r) 2 s ≤ ENNReal.ofReal (2 - 2 * s)) := by
  refine ⟨fun s hs1 hs2 ↦ ?_, fun s hs1 hs2 ↦ ?_⟩
  · refine le_ofReal_of_forall_Ioc (b := 2) (by linarith) fun α hα_lo hα_hi ↦ ?_
    refine wave_divergenceDim_le_of_waveCriticalRegularity_lt (n := 2) (by omega)
      (by linarith) (by push_cast; exact hα_hi) ?_
    rw [waveCriticalRegularity_two_high (by linarith) hα_hi]
    linarith
  · refine le_ofReal_of_forall_Ioc (b := 1 / 2) (by linarith) fun α hα_lo hα_hi ↦ ?_
    refine wave_divergenceDim_le_of_waveCriticalRegularity_lt (n := 2) (by omega)
      (by linarith) (by push_cast; linarith) ?_
    rw [waveCriticalRegularity_eq_low (n := 2) (by omega) (by push_cast; linarith)]
    push_cast; linarith

/-- **Ham–Ko–Lee three-dimensional wave divergence-dimension upper bound**:
for the half-wave symbol $\psi_{\mathrm{W}}(r) = r$ in spatial dimension $n = 3$,
$\mathfrak{d}^{\mathrm{phys}}_{\mathrm{id}, 3}(s) \le 5 - 4s$ on $(1 / 2, 1]$ and
$\mathfrak{d}^{\mathrm{phys}}_{\mathrm{id}, 3}(s) \le 3 - 2s$ on $[1, 3 / 2]$.

Derived from `wave_divergenceDim_le_of_waveCriticalRegularity_lt`
.
-/
@[megatheorem_corollary]
theorem hamKoLee_wave_divergenceDim_three_le :
    (∀ s : ℝ, (1 : ℝ) < 2 * s → s ≤ 1 →
      dispersiveDivergenceDim (fun r : ℝ ↦ r) 3 s ≤ ENNReal.ofReal (5 - 4 * s)) ∧
    (∀ s : ℝ, (1 : ℝ) ≤ s → 2 * s ≤ 3 →
      dispersiveDivergenceDim (fun r : ℝ ↦ r) 3 s ≤ ENNReal.ofReal (3 - 2 * s)) := by
  have h1 : ∀ s : ℝ, (1 : ℝ) < 2 * s → s ≤ 1 →
      dispersiveDivergenceDim (fun r : ℝ ↦ r) 3 s ≤ ENNReal.ofReal (5 - 4 * s) := by
    intro s hs1 hs2
    refine le_ofReal_of_forall_Ioc (b := 3) (by linarith) fun α hα_lo hα_hi ↦ ?_
    refine wave_divergenceDim_le_of_waveCriticalRegularity_lt (n := 3) (by omega)
      (by linarith) (by push_cast; exact hα_hi) ?_
    rw [waveCriticalRegularity_three_high (by linarith)]
    linarith
  refine ⟨h1, fun s hs1 hs2 ↦ ?_⟩
  rcases eq_or_lt_of_le hs1 with rfl | hgt
  · rw [show (3 : ℝ) - 2 * 1 = 5 - 4 * 1 by norm_num]
    exact h1 1 (by norm_num) le_rfl
  · refine le_ofReal_of_forall_Ioc (b := 1) (by linarith) fun α hα_lo hα_hi ↦ ?_
    refine wave_divergenceDim_le_of_waveCriticalRegularity_lt (n := 3) (by omega)
      (by linarith) (by push_cast; linarith) ?_
    rw [waveCriticalRegularity_eq_low (n := 3) (by omega) (by push_cast; linarith)]
    push_cast; linarith

/-- **Ham–Ko–Lee higher-dimensional wave divergence-dimension upper bound**:
for the half-wave symbol $\psi_{\mathrm{W}}(r) = r$ in every spatial dimension $n \ge 4$,
$\mathfrak{d}^{\mathrm{phys}}_{\mathrm{id}, n}(s)$ is bounded above by $n - 2s$ on
$[(n + 1) / 4, n / 2]$, by $\frac{n^2 - n - 1}{n - 2} - \frac{2(n - 1)s}{n - 2}$ on
$(1 / 2, n / 4]$, and by $\frac{3n + 1}{2} - 4s$ on $[n / 4, (n + 1) / 4]$.

Derived from `wave_divergenceDim_le_of_waveCriticalRegularity_lt`
.
-/
@[megatheorem_corollary]
theorem hamKoLee_wave_divergenceDim_le {n : ℕ} (hn : 4 ≤ n) :
    (∀ s : ℝ, ((n : ℝ) + 1) / 4 ≤ s → s ≤ (n : ℝ) / 2 →
      dispersiveDivergenceDim (fun r : ℝ ↦ r) n s ≤ ENNReal.ofReal ((n : ℝ) - 2 * s)) ∧
    (∀ s : ℝ, (1 : ℝ) < 2 * s → s ≤ (n : ℝ) / 4 →
      dispersiveDivergenceDim (fun r : ℝ ↦ r) n s ≤
        ENNReal.ofReal ((((n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) - 2)) -
          2 * ((n : ℝ) - 1) * s / ((n : ℝ) - 2))) ∧
    (∀ s : ℝ, (n : ℝ) / 4 ≤ s → s ≤ ((n : ℝ) + 1) / 4 →
      dispersiveDivergenceDim (fun r : ℝ ↦ r) n s ≤
        ENNReal.ofReal ((3 * (n : ℝ) + 1) / 2 - 4 * s)) := by
  have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnm2 : 0 < (n : ℝ) - 2 := by linarith
  have hnm1 : 0 < 2 * ((n : ℝ) - 1) := by linarith
  have hreg2 : ∀ s : ℝ, (1 : ℝ) < 2 * s → s ≤ (n : ℝ) / 4 →
      dispersiveDivergenceDim (fun r : ℝ ↦ r) n s ≤
        ENNReal.ofReal ((((n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) - 2)) -
          2 * ((n : ℝ) - 1) * s / ((n : ℝ) - 2)) := by
    intro s hs1 hs2
    have hlt_n : (((n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) - 2)) -
        2 * ((n : ℝ) - 1) * s / ((n : ℝ) - 2) < (n : ℝ) := by
      rw [← sub_div, div_lt_iff₀ hnm2]
      nlinarith
    have hge_mid : ((n : ℝ) + 1) / 2 ≤
        (((n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) - 2)) -
          2 * ((n : ℝ) - 1) * s / ((n : ℝ) - 2) := by
      rw [← sub_div, le_div_iff₀ hnm2]
      nlinarith
    refine le_ofReal_of_forall_Ioc (b := (n : ℝ)) hlt_n fun α hα_lo hα_hi ↦ ?_
    refine wave_divergenceDim_le_of_waveCriticalRegularity_lt (n := n) (by omega)
      (by linarith) hα_hi ?_
    rw [waveCriticalRegularity_high (by omega) (by linarith) hα_hi, div_lt_iff₀ hnm1]
    rw [← sub_div, div_lt_iff₀ hnm2] at hα_lo
    linarith
  have hreg3 : ∀ s : ℝ, (n : ℝ) / 4 ≤ s → s ≤ ((n : ℝ) + 1) / 4 →
      dispersiveDivergenceDim (fun r : ℝ ↦ r) n s ≤
        ENNReal.ofReal ((3 * (n : ℝ) + 1) / 2 - 4 * s) := by
    intro s hs1 hs2
    rcases eq_or_lt_of_le hs1 with rfl | hgt
    · have heq : (3 * (n : ℝ) + 1) / 2 - 4 * ((n : ℝ) / 4) =
          (((n : ℝ) ^ 2 - (n : ℝ) - 1) / ((n : ℝ) - 2)) -
            2 * ((n : ℝ) - 1) * ((n : ℝ) / 4) / ((n : ℝ) - 2) := by
        field_simp [hnm2.ne']; ring
      rw [heq]
      exact hreg2 ((n : ℝ) / 4) (by linarith) le_rfl
    · refine le_ofReal_of_forall_Ioc (b := ((n : ℝ) + 1) / 2) (by linarith) fun α hα_lo hα_hi ↦ ?_
      refine wave_divergenceDim_le_of_waveCriticalRegularity_lt (n := n) (by omega)
        (by linarith) (by linarith) ?_
      rw [waveCriticalRegularity_mid (by omega) (by linarith) hα_hi]
      linarith
  refine ⟨fun s hs1 hs2 ↦ ?_, hreg2, hreg3⟩
  rcases eq_or_lt_of_le hs1 with rfl | hgt
  · have heq : (n : ℝ) - 2 * (((n : ℝ) + 1) / 4) =
        (3 * (n : ℝ) + 1) / 2 - 4 * (((n : ℝ) + 1) / 4) := by ring
    rw [heq]
    exact hreg3 (((n : ℝ) + 1) / 4) (by linarith) le_rfl
  · refine le_ofReal_of_forall_Ioc (b := ((n : ℝ) - 1) / 2) (by linarith) fun α hα_lo hα_hi ↦ ?_
    refine wave_divergenceDim_le_of_waveCriticalRegularity_lt (n := n) (by omega)
      (by linarith) (by linarith) ?_
    rw [waveCriticalRegularity_eq_low (by omega) hα_hi]
    linarith

/-! ### Section 3: Endpoint-Inclusive Physical and Frequency-Side Corollaries -/

/-- Endpoint-inclusive planar wave divergence-dimension upper bound on $[1 / 2, 3 / 4)$. -/
@[megatheorem_corollary]
theorem wave_divergenceDim_two_le_of_mem_Ico {s : ℝ} (hs : s ∈ Set.Ico (1 / 2 : ℝ) (3 / 4)) :
    dispersiveDivergenceDim id 2 s ≤ ENNReal.ofReal (4 - 4 * s) := by
  rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · exact wave_divergenceDim_le_finrank_half.2.1
  · exact barceloBennettCarberyRogers_wave_divergenceDim_two_le.1 s
      (by linarith) (by linarith [hs.2])

/-- Endpoint-inclusive three-dimensional wave divergence-dimension upper bound on $[1 / 2, 1]$. -/
@[megatheorem_corollary]
theorem wave_divergenceDim_three_le_of_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1) :
    dispersiveDivergenceDim id 3 s ≤ ENNReal.ofReal (5 - 4 * s) := by
  rcases eq_or_lt_of_le hs.1 with rfl | hgt
  · exact wave_divergenceDim_le_finrank_half.2.2
  · exact hamKoLee_wave_divergenceDim_three_le.1 s (by linarith) hs.2

/-- Complete endpoint-inclusive Barceló–Bennett–Carbery–Rogers and Ham–Ko–Lee wave divergence-set
dimension upper-bound synthesis on the frequency-side Sobolev space. -/
@[megatheorem_corollary]
theorem waveConeDivergenceUpper : WaveConeDivergenceUpperStatement := by
  rw [waveConeDivergenceUpperStatement_iff]
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, fun n hn ↦ ?_⟩
  · rw [← dispersiveDivergenceDim_eq_radialDispersiveDivergenceDim]
    exact wave_divergenceDim_two_le_of_mem_Ico hs
  · rw [← dispersiveDivergenceDim_eq_radialDispersiveDivergenceDim]
    exact barceloBennettCarberyRogers_wave_divergenceDim_two_le.2 s (by linarith [hs.1]) hs.2
  · rw [← dispersiveDivergenceDim_eq_radialDispersiveDivergenceDim]
    exact wave_divergenceDim_three_le_of_mem_Icc hs
  · rw [← dispersiveDivergenceDim_eq_radialDispersiveDivergenceDim]
    exact hamKoLee_wave_divergenceDim_three_le.2 s hs.1 (by linarith [hs.2])
  · have h := hamKoLee_wave_divergenceDim_le hn
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · rw [← dispersiveDivergenceDim_eq_radialDispersiveDivergenceDim]
      exact h.1 s hs.1 hs.2
    · rw [← dispersiveDivergenceDim_eq_radialDispersiveDivergenceDim]
      exact h.2.1 s (by linarith [hs.1]) hs.2
    · rw [← dispersiveDivergenceDim_eq_radialDispersiveDivergenceDim]
      exact h.2.2 s hs.1 hs.2

/-! ### Section 4: Unconditional Base Cases and Cone-Cutoff Sharpness Witnesses -/

/-- Unconditional wave divergence-dimension endpoint base cases at $s = 1 / 2$ and supercritical
vanishing for $s > n / 2$, proved under standard Lean axioms. -/
theorem wave_divergenceDim_base_endpoints :
    (∀ n : ℕ, dispersiveDivergenceDim id n (1 / 2) ≤ (n : ℝ≥0∞)) ∧
      dispersiveDivergenceDim id 2 (1 / 2) ≤ ENNReal.ofReal (4 - 4 * (1 / 2 : ℝ)) ∧
      dispersiveDivergenceDim id 3 (1 / 2) ≤ ENNReal.ofReal (5 - 4 * (1 / 2 : ℝ)) ∧
      (∀ (n : ℕ) {s : ℝ}, (n : ℝ) / 2 < s → dispersiveDivergenceDim id n s = 0) ∧
      dispersiveDivergenceDim id 2 (3 / 2) = 0 ∧
      dispersiveDivergenceDim id 3 2 = 0 :=
  ⟨wave_divergenceDim_le_finrank_half.1, wave_divergenceDim_le_finrank_half.2.1,
    wave_divergenceDim_le_finrank_half.2.2,
    fun _ _ hs ↦ dispersiveDivergenceDim_eq_zero_of_lt id measurable_id hs,
    dispersiveDivergenceDim_eq_zero_of_lt id measurable_id (by norm_num),
    dispersiveDivergenceDim_eq_zero_of_lt id measurable_id (by norm_num)⟩

/-- Unconditional sub-half ($s < 1 / 2$) non-vanishing lower bound and witnesses at $n = 2, 3$ and
$s = 3 / 8$, proved under standard Lean axioms. -/
theorem not_wave_divergenceDim_subhalf_vanishing :
    (∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {s : ℝ}, s < 1 / 2 →
      ENNReal.ofReal ((n : ℝ) - 1) ≤ dispersiveDivergenceDim id n s) ∧
      ¬ (dispersiveDivergenceDim id 2 (3 / 8) = 0) ∧
      ¬ (dispersiveDivergenceDim id 3 (3 / 8) = 0) := by
  refine ⟨wave_divergenceDim_two_gt_zero_subhalf.1,
    wave_divergenceDim_two_gt_zero_subhalf.2.2.ne', ?_⟩
  have h3 : ENNReal.ofReal ((3 : ℝ) - 1) ≤ dispersiveDivergenceDim id 3 (3 / 8) :=
    wave_divergenceDim_two_gt_zero_subhalf.1 (n := 3) (by omega) (by norm_num)
  exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) h3).ne'

/-- Unconditional sharpness of the three-dimensional cone-regime cutoff $s \le 1$ above the
threshold, proved under standard Lean axioms. -/
theorem not_hamKoLee_wave_three_first_slope_above_one :
    (∀ {s : ℝ}, 1 < s → s < 3 / 2 →
      ¬ (dispersiveDivergenceDim (fun r : ℝ ↦ r) 3 s ≤ ENNReal.ofReal (5 - 4 * s))) ∧
      ¬ (dispersiveDivergenceDim (fun r : ℝ ↦ r) 3 (5 / 4) ≤
        ENNReal.ofReal (5 - 4 * (5 / 4 : ℝ))) :=
  not_hamKoLee_three_first_slope_above_one

/-- Unconditional sharpness of the higher-dimensional ($n = 4$) first and middle cone-regime
slope cutoffs $s \le n / 4$ and $s \le (n + 1) / 4$, proved under standard Lean axioms. -/
theorem not_hamKoLee_wave_higher_dim_slopes_above_cutoffs :
    ¬ (dispersiveDivergenceDim (fun r : ℝ ↦ r) 4 (15 / 8) ≤
        ENNReal.ofReal ((((4 : ℝ) ^ 2 - (4 : ℝ) - 1) / ((4 : ℝ) - 2)) -
          2 * ((4 : ℝ) - 1) * (15 / 8 : ℝ) / ((4 : ℝ) - 2))) ∧
      ¬ (dispersiveDivergenceDim (fun r : ℝ ↦ r) 4 (23 / 16) ≤
        ENNReal.ofReal ((3 * (4 : ℝ) + 1) / 2 - 4 * (23 / 16 : ℝ))) :=
  ⟨not_hamKoLee_first_slope_above_quarter, not_hamKoLee_middle_slope_above_quarter_shift⟩

-- Unconditional endpoint base cases (`α = 0` and `α = n`) and hypothesis-sharpness checks for
-- `wave_divergenceDim_le_of_waveCriticalRegularity_lt` under standard Lean axioms.
example {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : waveCriticalRegularity n 0 < s) :
    dispersiveDivergenceDim (fun r : ℝ ↦ r) n s ≤ ENNReal.ofReal 0 := by
  rw [waveCriticalRegularity_zero hn] at hs
  rw [dispersiveDivergenceDim_eq_zero_of_lt (fun r : ℝ ↦ r) measurable_id hs]
  exact bot_le

example {n : ℕ} (_hn : 2 ≤ n) {s : ℝ} (_hs : waveCriticalRegularity n n < s) :
    dispersiveDivergenceDim (fun r : ℝ ↦ r) n s ≤ ENNReal.ofReal (n : ℝ) := by
  rw [ENNReal.ofReal_natCast]
  exact dispersiveDivergenceDim_le_finrank (fun r : ℝ ↦ r) n s

example :
    (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (3 : ℝ) ∧ (5 / 4 : ℝ) < waveCriticalRegularity 3 0 ∧
      ¬ (dispersiveDivergenceDim (fun r : ℝ ↦ r) 3 (5 / 4) ≤ ENNReal.ofReal 0) := by
  refine ⟨le_rfl, by norm_num, by rw [waveCriticalRegularity_zero (by omega)]; norm_num, ?_⟩
  rw [show (0 : ℝ) = 5 - 4 * (5 / 4 : ℝ) by norm_num]
  exact not_hamKoLee_three_first_slope_above_one.2

example :
    (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ (2 : ℝ) ∧ (3 / 8 : ℝ) < waveCriticalRegularity 2 (1 / 2) ∧
      ¬ (dispersiveDivergenceDim (fun r : ℝ ↦ r) 2 (3 / 8) ≤ ENNReal.ofReal (1 / 2)) := by
  refine ⟨by norm_num, by norm_num,
    by rw [waveCriticalRegularity_two_mid le_rfl (by norm_num)]; norm_num, fun hle ↦ ?_⟩
  have hge : (1 : ℝ≥0∞) ≤ dispersiveDivergenceDim (fun r : ℝ ↦ r) 2 (3 / 8) :=
    wave_divergenceDim_two_gt_zero_subhalf.2.1
  have hlt : ENNReal.ofReal (1 / 2 : ℝ) < (1 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  exact not_lt_of_ge (hge.trans hle) hlt

end PaperLib.DispersiveDivergence

end
