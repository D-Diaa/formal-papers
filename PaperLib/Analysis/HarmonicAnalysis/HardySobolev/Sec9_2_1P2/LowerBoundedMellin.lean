module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P2.HalfPlaneHardy

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Lower-Bounded Mellin Analyticity, Compact-Support Growth Bounds, and Point Evaluation

This module establishes the complex-analytic, Plancherel, growth, and point-evaluation properties
of the Mellin transform on the $b$-line Hardy–Sobolev spaces $W_b^{2N,2}(\mathbb{R}_{>0})$ and
their support subspaces $M_{[1/a,\infty)} W_b^{2N,2}(\mathbb{R}_{>0})$ and
$M_{[1/a,1]} W_b^{2N,2}(\mathbb{R}_{>0})$ ($a > 1$):

1. **Lower-bounded logarithmic moments, convergence, holomorphicity, and iterated derivatives**:
   For $u \in M_{[1/a,\infty)} W_b^{2N,2}(\mathbb{R}_{>0})$ with $a > 1$ and arbitrary $k \in
   \mathbb{N}$, every logarithmic moment $(\log t)^k u(t)$ belongs to
   $L^2(\mathrm{mellinMeasure}\,b')$ for all $b' < b$ and is Mellin convergent throughout the open
   left half-plane $\mathbb{C}_{<b}$. Consequently, $\mathcal{M}u$ is holomorphic on
   $\mathbb{C}_{<b}$ with $k$-th complex derivative
   $(\mathcal{M}u)^{(k)}(s) = \mathcal{M}((\log t)^k u)(s)$.
2. **Vertical-line $L^2$ integrability and Plancherel identity on $\mathrm{Re}\,s = b' < b$**:
   Along every vertical line $b' + i\mathbb{R}$ strictly to the left of $b$, the $k$-th complex
   derivative $y \mapsto (\mathcal{M}u)^{(k)}(b' + iy)$ belongs to
   $L^2(\mathrm{mellinVerticalMeasure})$ and satisfies the exact Mellin–Plancherel identity
   against $\int_0^\infty t^{2b'-1} \|(\log t)^k u(t)\|^2\,dt$.
3. **Sharp Cauchy–Schwarz Mellin growth bounds on $M_{[1/a,1]} W_b^{2N,2}(\mathbb{R}_{>0})$**:
   Establishes the sharp shifted-line and unshifted Cauchy–Schwarz upper bounds on
   $\|(\mathcal{M}u)(s)\|$ in terms of $\|u\|$ and $\sqrt{(1 - a^{-2\sigma})/(2\sigma)}$ (with
   limiting logarithmic factor $\sqrt{\log a}$ at $\sigma = 0$).
4. **Point-evaluation derivative functionals on $\mathbb{C}_{<b}$ and on the boundary line**:
   Packages $u \mapsto (\mathcal{M}u)^{(m)}(z)$ ($z \in \mathbb{C}_{<b}$, $m \in \mathbb{N}$) as a
   continuous linear functional `lowerBoundedPointEvalDerivCLM` on
   $M_{[1/a,\infty)} W_b^{2N,2}(\mathbb{R}_{>0})$, and constructs the boundary Sobolev evaluation
   functional `bLineBoundaryEvalDerivCLM` on $W_b^{2N,2}(\mathbb{R}_{>0})$ for $m < N$ with
   operator norm at most $\sqrt{\pi}$.

## Main declarations

* `MeasureTheory.HardySobolev.memLp_log_pow_smul_mellinMeasure_of_lt`,
  `MeasureTheory.HardySobolev.mellinConvergent_lowerBounded`,
  `MeasureTheory.HardySobolev.differentiableOn_mellin_lowerBounded`,
  `MeasureTheory.HardySobolev.iteratedDeriv_mellin_lowerBounded`.
* `MeasureTheory.HardySobolev.memLp_mellin_lowerBounded_vertical`,
  `MeasureTheory.HardySobolev.mellin_lowerBounded_vertical_plancherel`.
* `MeasureTheory.HardySobolev.norm_mellin_compactSupport_le_of_re_ne_b`,
  `MeasureTheory.HardySobolev.norm_mellin_compactSupport_le_of_re_eq_b`,
  `MeasureTheory.HardySobolev.norm_mellin_compactSupport_le_of_re_ne`,
  `MeasureTheory.HardySobolev.norm_mellin_compactSupport_le_of_re_pos`,
  `MeasureTheory.HardySobolev.norm_mellin_compactSupport_le_of_re_eq_zero`.
* `MeasureTheory.HardySobolev.exists_const_norm_iteratedDeriv_mellin_lowerBounded_le`,
  `MeasureTheory.HardySobolev.lowerBoundedPointEvalDerivCLM`,
  `MeasureTheory.HardySobolev.lowerBoundedPointEvalDerivCLM_apply`,
  `MeasureTheory.HardySobolev.lowerBoundedPointEvalDerivCLM_eq_mellin`.
* `MeasureTheory.HardySobolev.mellinConvergent_log_pow_boundary`,
  `MeasureTheory.HardySobolev.norm_mellin_log_pow_boundary_le`,
  `MeasureTheory.HardySobolev.bLineBoundaryEvalDerivCLM`,
  `MeasureTheory.HardySobolev.bLineBoundaryEvalDerivCLM_apply`,
  `MeasureTheory.HardySobolev.norm_bLineBoundaryEvalDerivCLM_le`.

## Source correspondence

Analyticity of the Mellin transform on lower-bounded support subspaces, shifted vertical-line
Plancherel identities, Cauchy–Schwarz growth estimates on compactly supported subspaces, and
bounded point-evaluation functionals in the interior half-plane and along the Sobolev boundary line.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace BigOperators

namespace MeasureTheory.HardySobolev

/-! ### Internal $L^2$ norm and Cauchy–Schwarz helpers -/

section Helpers

private lemma memLp_mellinMeasure_of_bLineSpace {b : ℝ} {N : ℕ}
    (u : BLineSpace b (2 * (N : ℝ))) :
    MemLp (u : ℝ → ℂ) 2 (mellinMeasure b) := by
  simpa using memLp_log_pow_smul_mellinMeasure u ⟨0, Nat.zero_lt_succ N⟩

private lemma norm_toLp_mellinMeasure_le {b : ℝ} {N : ℕ}
    (u : BLineSpace b (2 * (N : ℝ))) :
    ‖(memLp_mellinMeasure_of_bLineSpace u).toLp (u : ℝ → ℂ)‖ ≤ ‖u‖ := by
  let k0 : Fin (N + 1) := ⟨0, Nat.zero_lt_succ N⟩
  have hsum := norm_sq_bLineSpace_eq_sum u
  have hle : (Nat.choose N k0 : ℝ) *
      ‖(memLp_log_pow_smul_mellinMeasure u k0).toLp
        (fun t : ℝ ↦ ((Real.log t) ^ (k0 : ℕ) : ℝ) • (u : ℝ → ℂ) t)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [hsum]
    exact Finset.single_le_sum
      (f := fun k : Fin (N + 1) ↦ (Nat.choose N k : ℝ) *
        ‖(memLp_log_pow_smul_mellinMeasure u k).toLp
          (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u : ℝ → ℂ) t)‖ ^ 2)
      (fun j _ ↦ by positivity) (Finset.mem_univ k0)
  have hchoose : (Nat.choose N k0 : ℝ) = 1 := by simp [k0]
  have htoLp : (memLp_log_pow_smul_mellinMeasure u k0).toLp
      (fun t : ℝ ↦ ((Real.log t) ^ (k0 : ℕ) : ℝ) • (u : ℝ → ℂ) t) =
      (memLp_mellinMeasure_of_bLineSpace u).toLp (u : ℝ → ℂ) := by
    rw [MemLp.toLp_eq_toLp_iff]
    exact ae_of_all _ fun t ↦ by simp [k0]
  rw [hchoose, one_mul, htoLp] at hle
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

private lemma memLp_rpow_smul_Ioi_of_bLineSpace {b : ℝ} {N : ℕ}
    (u : BLineSpace b (2 * (N : ℝ))) :
    MemLp (fun t : ℝ ↦ t ^ (b - 1 / 2) • (u : ℝ → ℂ) t) 2 (volume.restrict (Set.Ioi 0)) :=
  memLp_two_mellinMeasure_iff_rpow_smul.mp (memLp_mellinMeasure_of_bLineSpace u)

private lemma aestronglyMeasurable_bLineSpace_Ioi {b : ℝ} {N : ℕ}
    (u : BLineSpace b (2 * (N : ℝ))) :
    AEStronglyMeasurable (u : ℝ → ℂ) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hu := (memLp_rpow_smul_Ioi_of_bLineSpace u).aestronglyMeasurable
  have hsmul : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (-(b - 1 / 2)) • (t ^ (b - 1 / 2) • (u : ℝ → ℂ) t))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (measurable_id.pow_const _).aestronglyMeasurable.smul hu
  refine hsmul.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht0 : 0 < t)
  rw [smul_smul, ← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero, one_smul]

private lemma norm_toLp_rpow_smul_Ioi_le {b : ℝ} {N : ℕ}
    (u : BLineSpace b (2 * (N : ℝ))) :
    ‖(memLp_rpow_smul_Ioi_of_bLineSpace u).toLp
      (fun t : ℝ ↦ t ^ (b - 1 / 2) • (u : ℝ → ℂ) t)‖ ≤ ‖u‖ := by
  have heq : ‖(memLp_rpow_smul_Ioi_of_bLineSpace u).toLp
      (fun t : ℝ ↦ t ^ (b - 1 / 2) • (u : ℝ → ℂ) t)‖ =
      ‖(memLp_mellinMeasure_of_bLineSpace u).toLp (u : ℝ → ℂ)‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_two_mellinMeasure_eq_rpow_smul]
  exact heq.trans_le (norm_toLp_mellinMeasure_le u)

private lemma integral_norm_sq_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (v : Lp ℂ 2 μ) :
    ∫ x, ‖(v : α → ℂ) x‖ ^ 2 ∂μ = ‖v‖ ^ 2 := by
  have hself (z : ℂ) : ⟪z, z⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h1 : ⟪v, v⟫_ℂ = ((∫ x, ‖(v : α → ℂ) x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [L2.inner_def]; simp_rw [hself]; exact integral_complex_ofReal
  have h2 : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  exact Complex.ofReal_injective (h1.symm.trans h2)

private lemma integral_norm_sq_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℂ} (hg : MemLp g 2 μ) :
    ∫ x, ‖g x‖ ^ 2 ∂μ = ‖hg.toLp g‖ ^ 2 := by
  rw [← integral_norm_sq_Lp (hg.toLp g)]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

private lemma cauchy_schwarz_nonneg_mul_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → ℝ} {g : α → ℂ} (hφ_nn : ∀ᵐ x ∂μ, 0 ≤ φ x)
    (hφ_meas : AEStronglyMeasurable φ μ) (hφ_sq : Integrable (fun x ↦ (φ x) ^ 2) μ)
    (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ φ x * ‖g x‖) μ ∧
      ∫ x, φ x * ‖g x‖ ∂μ ≤ Real.sqrt (∫ x, (φ x) ^ 2 ∂μ) * ‖hg.toLp g‖ := by
  have hφ_mem : MemLp φ 2 μ :=
    (memLp_two_iff_integrable_sq_norm hφ_meas).mpr (by simpa only [Real.norm_eq_abs, sq_abs]
      using hφ_sq)
  have hint : Integrable (fun x ↦ φ x * ‖g x‖) μ := hφ_mem.integrable_mul hg.norm
  refine ⟨hint, ?_⟩
  have hφ_c : MemLp (fun x ↦ (φ x : ℂ)) 2 μ := Complex.ofRealCLM.comp_memLp' hφ_mem
  have hg_c : MemLp (fun x ↦ (‖g x‖ : ℂ)) 2 μ := Complex.ofRealCLM.comp_memLp' hg.norm
  let uφ : Lp ℂ 2 μ := hφ_c.toLp (fun x ↦ (φ x : ℂ))
  let ug : Lp ℂ 2 μ := hg_c.toLp (fun x ↦ (‖g x‖ : ℂ))
  have huφ_sq : ‖uφ‖ ^ 2 = ∫ x, (φ x) ^ 2 ∂μ := by
    rw [← integral_norm_sq_toLp hφ_c]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [Complex.norm_real, sq_abs]
  have hug_sq : ‖ug‖ ^ 2 = ‖hg.toLp g‖ ^ 2 := by
    rw [← integral_norm_sq_toLp hg_c, ← integral_norm_sq_toLp hg]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp [Complex.norm_real]
  have huφ_norm : ‖uφ‖ = Real.sqrt (∫ x, (φ x) ^ 2 ∂μ) := by
    rw [← huφ_sq, Real.sqrt_sq (norm_nonneg _)]
  have hug_norm : ‖ug‖ = ‖hg.toLp g‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hug_sq
  have hinner : ⟪uφ, ug⟫_ℂ = ((∫ x, φ x * ‖g x‖ ∂μ : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hφ_c.coeFn_toLp, hg_c.coeFn_toLp] with x hxφ hxg
    rw [hxφ, hxg, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
  have hnn : 0 ≤ ∫ x, φ x * ‖g x‖ ∂μ :=
    integral_nonneg_of_ae (hφ_nn.mono fun x hx ↦ mul_nonneg hx (norm_nonneg _))
  calc ∫ x, φ x * ‖g x‖ ∂μ
      = ‖((∫ x, φ x * ‖g x‖ ∂μ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    _ = ‖⟪uφ, ug⟫_ℂ‖ := by rw [hinner]
    _ ≤ ‖uφ‖ * ‖ug‖ := norm_inner_le_norm uφ ug
    _ = Real.sqrt (∫ x, (φ x) ^ 2 ∂μ) * ‖hg.toLp g‖ := by rw [huφ_norm, hug_norm]

end Helpers

/-! ### 1. Lower-bounded logarithmic moments, convergence, holomorphicity, and derivatives -/

section LowerBoundedAnalyticity

private lemma rpow_neg_mul_abs_log_pow_le {a c : ℝ} (ha : 1 < a) (hc : 0 < c) (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Ici a⁻¹) :
    t ^ (-c) * |Real.log t| ^ k ≤
      max (a ^ c * (Real.log a) ^ k) ((2 * ((k : ℝ) + 1) / c) ^ k) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have ht0 : 0 < t := lt_of_lt_of_le (inv_pos.mpr ha0) ht
  rcases le_or_gt t 1 with ht1 | ht1
  · refine le_trans ?_ (le_max_left _ _)
    have hlog_le : Real.log a⁻¹ ≤ Real.log t := Real.log_le_log (inv_pos.mpr ha0) ht
    have hlog_nonpos : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
    have habs : |Real.log t| ≤ Real.log a := by
      rw [abs_of_nonpos hlog_nonpos, Real.log_inv] at *
      linarith
    have hrpow : t ^ (-c) ≤ a ^ c := by
      rw [Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos ha0]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_inv] at hlog_le
      nlinarith
    exact mul_le_mul hrpow (pow_le_pow_left₀ (abs_nonneg _) habs k)
      (pow_nonneg (abs_nonneg _) k) (Real.rpow_nonneg ha0.le c)
  · refine le_trans ?_ (le_max_right _ _)
    have hv : 0 ≤ Real.log t := (Real.log_pos ht1).le
    have heq : t ^ (-c) * |Real.log t| ^ k =
        (Real.log t) ^ k * Real.exp (-c * Real.log t) := by
      rw [abs_of_nonneg hv, Real.rpow_def_of_pos ht0, mul_comm (Real.log t) (-c), mul_comm]
    rw [heq]
    refine (pow_mul_exp_neg_le k hc hv).trans ?_
    have hexp_le : Real.exp (-(c / 2) * Real.log t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    exact mul_le_of_le_one_right (by positivity) hexp_le

private lemma ae_zero_outside_Ici_of_lowerBounded {b s a : ℝ} (u : lowerBoundedSubspace b s a) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ∉ Set.Ici a⁻¹ → (u.1 : ℝ → ℂ) t = 0 :=
  (ae_bLineMeasure_iff b s).mp ((mem_lowerBoundedSubspace_iff b s a).mp u.2)

/-- Every logarithmic moment `((Real.log t) ^ k : ℝ) • u t` ($k \in \mathbb{N}$) of an element
`u : lowerBoundedSubspace b (2 * N) a` ($a > 1$) lies in `MemLp · 2 (mellinMeasure b')` for
every strictly smaller abscissa `b' < b`. -/
theorem memLp_log_pow_smul_mellinMeasure_of_lt {b b' a : ℝ} {N : ℕ}
    (ha : 1 < a) (hb' : b' < b) (u : lowerBoundedSubspace b (2 * (N : ℝ)) a) (k : ℕ) :
    MemLp (fun t : ℝ ↦ ((Real.log t) ^ k : ℝ) • (u.1 : ℝ → ℂ) t) 2 (mellinMeasure b') := by
  rw [memLp_two_mellinMeasure_iff_rpow_smul]
  have hu := memLp_rpow_smul_Ioi_of_bLineSpace u.1
  have hu_meas := aestronglyMeasurable_bLineSpace_Ioi u.1
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (b' - 1 / 2) • (((Real.log t) ^ k : ℝ) • (u.1 : ℝ → ℂ) t))
      (volume.restrict (Set.Ioi 0)) :=
    (measurable_id.pow_const _).aestronglyMeasurable.smul
      ((Real.measurable_log.pow_const k).aestronglyMeasurable.smul hu_meas)
  let M : ℝ := max (a ^ (b - b') * (Real.log a) ^ k) ((2 * ((k : ℝ) + 1) / (b - b')) ^ k)
  refine (hu.const_smul M).mono hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_zero_outside_Ici_of_lowerBounded u] with t (ht0 : 0 < t) hsupp
  by_cases ht : t ∈ Set.Ici a⁻¹
  · rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _),
      Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (by positivity : 0 ≤ M)]
    have hexp : t ^ (b' - 1 / 2) = t ^ (-(b - b')) * t ^ (b - 1 / 2) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    rw [hexp]
    calc t ^ (-(b - b')) * t ^ (b - 1 / 2) * (|Real.log t| ^ k * ‖(u.1 : ℝ → ℂ) t‖)
        = (t ^ (-(b - b')) * |Real.log t| ^ k) * (t ^ (b - 1 / 2) * ‖(u.1 : ℝ → ℂ) t‖) := by ring
      _ ≤ M * (t ^ (b - 1 / 2) * ‖(u.1 : ℝ → ℂ) t‖) :=
          mul_le_mul_of_nonneg_right
            (rpow_neg_mul_abs_log_pow_le ha (sub_pos.mpr hb') k ht)
            (mul_nonneg (Real.rpow_nonneg ht0.le _) (norm_nonneg _))
  · simp [hsupp ht]

private noncomputable def lowerBoundedKernel (a b r : ℝ) (k : ℕ) : ℝ → ℝ :=
  Set.indicator (Set.Ici a⁻¹) (fun t : ℝ ↦ t ^ (r - b - 1 / 2) * |Real.log t| ^ k)

private lemma aestronglyMeasurable_lowerBoundedKernel (a b r : ℝ) (k : ℕ) :
    AEStronglyMeasurable (lowerBoundedKernel a b r k) (volume.restrict (Set.Ioi (0 : ℝ))) :=
  (((measurable_id.pow_const _).mul
    ((continuous_abs.measurable.comp Real.measurable_log).pow_const k)).indicator
      measurableSet_Ici).aestronglyMeasurable

private lemma lowerBoundedKernel_nonneg (a b r : ℝ) (k : ℕ) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ lowerBoundedKernel a b r k t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht0 : 0 < t)
  by_cases ht : t ∈ Set.Ici a⁻¹
  · rw [lowerBoundedKernel, Set.indicator_of_mem ht]
    exact mul_nonneg (Real.rpow_nonneg ht0.le _) (pow_nonneg (abs_nonneg _) k)
  · simp [lowerBoundedKernel, ht]

private lemma integrable_sq_lowerBoundedKernel {a b r : ℝ} (ha : 1 < a) (hr : r < b) (k : ℕ) :
    Integrable (fun t : ℝ ↦ (lowerBoundedKernel a b r k t) ^ 2)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hainv : 0 < a⁻¹ := inv_pos.mpr ha0
  let c : ℝ := b - r
  have hc : 0 < c := sub_pos.mpr hr
  let M : ℝ := max (a ^ (c / 2) * (Real.log a) ^ k) ((2 * ((k : ℝ) + 1) / (c / 2)) ^ k)
  have hint_rpow : IntegrableOn (fun t : ℝ ↦ t ^ (-c - 1)) (Set.Ici a⁻¹) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_Ioi_rpow_of_lt (by linarith) hainv)
  have hint_dom : Integrable
      (Set.indicator (Set.Ici a⁻¹) (fun t : ℝ ↦ M ^ 2 * t ^ (-c - 1)))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((integrable_indicator_iff measurableSet_Ici).mpr (hint_rpow.const_mul (M ^ 2))).restrict
  refine hint_dom.mono'
    ((aestronglyMeasurable_lowerBoundedKernel a b r k).pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht0 : 0 < t)
  by_cases ht : t ∈ Set.Ici a⁻¹
  · rw [lowerBoundedKernel, Set.indicator_of_mem ht, Set.indicator_of_mem ht,
      Real.norm_of_nonneg (sq_nonneg _)]
    have hsplit : t ^ (r - b - 1 / 2) * |Real.log t| ^ k =
        (t ^ (-(c / 2)) * |Real.log t| ^ k) * t ^ (-(c / 2) - 1 / 2) := by
      calc t ^ (r - b - 1 / 2) * |Real.log t| ^ k
          = (t ^ (-(c / 2)) * t ^ (-(c / 2) - 1 / 2)) * |Real.log t| ^ k := by
            rw [← Real.rpow_add ht0]; congr 2; dsimp [c]; ring
        _ = (t ^ (-(c / 2)) * |Real.log t| ^ k) * t ^ (-(c / 2) - 1 / 2) := by ring
    have hsq_rpow : (t ^ (-(c / 2) - 1 / 2)) ^ 2 = t ^ (-c - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      congr 1; push_cast; ring
    rw [hsplit, mul_pow, hsq_rpow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg ht0.le _) (pow_nonneg (abs_nonneg _) k))
        (rpow_neg_mul_abs_log_pow_le ha (half_pos hc) k ht) 2)
      (Real.rpow_nonneg ht0.le _)
  · simp [lowerBoundedKernel, ht]

private lemma aestronglyMeasurable_cpow_log_smul {b a : ℝ} {N : ℕ}
    (u : lowerBoundedSubspace b (2 * (N : ℝ)) a) (k : ℕ) (s : ℂ) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • (((Real.log t) ^ k : ℝ) • (u.1 : ℝ → ℂ) t))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hu_meas := aestronglyMeasurable_bLineSpace_Ioi u.1
  have hpow : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1)) (Set.Ioi 0) :=
    continuousOn_of_forall_continuousAt fun t ht ↦
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))
  exact (hpow.aestronglyMeasurable measurableSet_Ioi).smul
    ((Real.measurable_log.pow_const k).aestronglyMeasurable.smul hu_meas)

/-- Every logarithmic moment `((Real.log t) ^ k : ℝ) • u t` ($k \in \mathbb{N}$) of
`u : lowerBoundedSubspace b (2 * N) a` ($a > 1$) is Mellin convergent throughout
`leftHalfPlane b`. -/
theorem mellinConvergent_lowerBounded {b a : ℝ} {N : ℕ}
    (ha : 1 < a) (u : lowerBoundedSubspace b (2 * (N : ℝ)) a) (k : ℕ) {s : ℂ}
    (hs : s ∈ leftHalfPlane b) :
    MellinConvergent (fun t : ℝ ↦ ((Real.log t) ^ k : ℝ) • (u.1 : ℝ → ℂ) t) s := by
  have hs_lt : s.re < b := mem_leftHalfPlane_iff.mp hs
  have hcs := (cauchy_schwarz_nonneg_mul_norm
    (lowerBoundedKernel_nonneg a b s.re k)
    (aestronglyMeasurable_lowerBoundedKernel a b s.re k)
    (integrable_sq_lowerBoundedKernel ha hs_lt k)
    (memLp_rpow_smul_Ioi_of_bLineSpace u.1)).1
  refine hcs.mono' (aestronglyMeasurable_cpow_log_smul u k s) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_zero_outside_Ici_of_lowerBounded u] with t (ht0 : 0 < t) hsupp
  by_cases ht : t ∈ Set.Ici a⁻¹
  · rw [lowerBoundedKernel, Set.indicator_of_mem ht, norm_smul, norm_smul, norm_smul,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re,
      Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
    have hexp : t ^ (s.re - 1) = t ^ (s.re - b - 1 / 2) * t ^ (b - 1 / 2) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    rw [hexp]; exact le_of_eq (by ring)
  · simp [lowerBoundedKernel, ht, hsupp ht]

private lemma hasDerivAt_cpow_log_smul {t : ℝ} (ht0 : 0 < t) (k : ℕ) (v : ℂ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (w - 1) • (((Real.log t) ^ k : ℝ) • v))
      ((t : ℂ) ^ (z - 1) • (((Real.log t) ^ (k + 1) : ℝ) • v)) z := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have heq : (fun w : ℂ ↦ (t : ℂ) ^ (w - 1)) =
      fun w : ℂ ↦ Complex.exp ((Real.log t : ℂ) * (w - 1)) := by
    ext w
    rw [Complex.cpow_def_of_ne_zero ht_ne, Complex.ofReal_log ht0.le]
  have hd_exp : HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (w - 1))
      ((t : ℂ) ^ (z - 1) * (Real.log t : ℂ)) z := by
    rw [heq, congrFun heq z]
    have h1 := (((hasDerivAt_id z).sub_const (1 : ℂ)).const_mul (Real.log t : ℂ)).cexp
    simpa only [id_eq, mul_one] using h1
  have hd_mul := hd_exp.mul_const (((Real.log t) ^ k : ℝ) • v)
  simpa only [smul_eq_mul, Complex.real_smul, pow_succ, Complex.ofReal_mul, mul_assoc,
    mul_left_comm] using hd_mul

private lemma hasDerivAt_mellin_lowerBounded {b a : ℝ} {N : ℕ}
    (ha : 1 < a) (u : lowerBoundedSubspace b (2 * (N : ℝ)) a) (k : ℕ) {s₀ : ℂ}
    (hs₀ : s₀ ∈ leftHalfPlane b) :
    HasDerivAt
      (mellin (fun t : ℝ ↦ ((Real.log t) ^ k : ℝ) • (u.1 : ℝ → ℂ) t))
      (mellin (fun t : ℝ ↦ ((Real.log t) ^ (k + 1) : ℝ) • (u.1 : ℝ → ℂ) t) s₀) s₀ := by
  have hs0_lt : s₀.re < b := mem_leftHalfPlane_iff.mp hs₀
  let δ : ℝ := (b - s₀.re) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hs0_lt)
  let s₁ : ℝ := s₀.re - δ
  let s₂ : ℝ := s₀.re + δ
  have hs₁_lt : s₁ < b := by dsimp [s₁, δ]; linarith
  have hs₂_lt : s₂ < b := by dsimp [s₂, δ]; linarith
  let hg := memLp_rpow_smul_Ioi_of_bLineSpace u.1
  have hint₁ := (cauchy_schwarz_nonneg_mul_norm
    (lowerBoundedKernel_nonneg a b s₁ (k + 1))
    (aestronglyMeasurable_lowerBoundedKernel a b s₁ (k + 1))
    (integrable_sq_lowerBoundedKernel ha hs₁_lt (k + 1)) hg).1
  have hint₂ := (cauchy_schwarz_nonneg_mul_norm
    (lowerBoundedKernel_nonneg a b s₂ (k + 1))
    (aestronglyMeasurable_lowerBoundedKernel a b s₂ (k + 1))
    (integrable_sq_lowerBoundedKernel ha hs₂_lt (k + 1)) hg).1
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun z t ↦ (t : ℂ) ^ (z - 1) • (((Real.log t) ^ k : ℝ) • (u.1 : ℝ → ℂ) t))
    (F' := fun z t ↦ (t : ℂ) ^ (z - 1) • (((Real.log t) ^ (k + 1) : ℝ) • (u.1 : ℝ → ℂ) t))
    (bound := fun t ↦
      lowerBoundedKernel a b s₁ (k + 1) t * ‖t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t‖ +
        lowerBoundedKernel a b s₂ (k + 1) t * ‖t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t‖)
    (ball_mem_nhds s₀ hδ)
    (Eventually.of_forall fun z ↦ aestronglyMeasurable_cpow_log_smul u k z)
    (mellinConvergent_lowerBounded ha u k hs₀)
    (aestronglyMeasurable_cpow_log_smul u (k + 1) s₀)
    ?_
    (hint₁.add hint₂)
    ?_
  · exact hderiv.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_zero_outside_Ici_of_lowerBounded u] with t (ht0 : 0 < t) hsupp z hz
    have hre_bounds : s₁ ≤ z.re ∧ z.re ≤ s₂ := by
      have h := (Complex.abs_re_le_norm (z - s₀)).trans_lt (by simpa [Complex.dist_eq] using hz)
      simp only [Complex.sub_re] at h
      exact ⟨by dsimp [s₁]; linarith [(abs_lt.mp h).1],
        by dsimp [s₂]; linarith [(abs_lt.mp h).2]⟩
    by_cases ht : t ∈ Set.Ici a⁻¹
    · rw [lowerBoundedKernel, lowerBoundedKernel, Set.indicator_of_mem ht, Set.indicator_of_mem ht,
        norm_smul, norm_smul, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
        Complex.sub_re, Complex.one_re, Real.norm_eq_abs, abs_pow,
        Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
      have hrpow_le : t ^ (z.re - 1) ≤ t ^ (s₁ - 1) + t ^ (s₂ - 1) := by
        rcases le_or_gt 1 t with h1t | h1t
        · exact le_add_of_nonneg_of_le (Real.rpow_nonneg ht0.le _)
            (Real.rpow_le_rpow_of_exponent_le h1t (by linarith [hre_bounds.2]))
        · exact le_add_of_le_of_nonneg
            (Real.rpow_le_rpow_of_exponent_ge ht0 h1t.le (by linarith [hre_bounds.1]))
            (Real.rpow_nonneg ht0.le _)
      have heq₁ : t ^ (s₁ - b - 1 / 2) * |Real.log t| ^ (k + 1) *
            (t ^ (b - 1 / 2) * ‖(u.1 : ℝ → ℂ) t‖) =
          t ^ (s₁ - 1) * (|Real.log t| ^ (k + 1) * ‖(u.1 : ℝ → ℂ) t‖) := by
        have h1 : t ^ (s₁ - b - 1 / 2) * t ^ (b - 1 / 2) = t ^ (s₁ - 1) := by
          rw [← Real.rpow_add ht0]; congr 1; ring
        calc t ^ (s₁ - b - 1 / 2) * |Real.log t| ^ (k + 1) *
              (t ^ (b - 1 / 2) * ‖(u.1 : ℝ → ℂ) t‖)
            = (t ^ (s₁ - b - 1 / 2) * t ^ (b - 1 / 2)) *
                (|Real.log t| ^ (k + 1) * ‖(u.1 : ℝ → ℂ) t‖) := by ring
          _ = t ^ (s₁ - 1) * (|Real.log t| ^ (k + 1) * ‖(u.1 : ℝ → ℂ) t‖) := by rw [h1]
      have heq₂ : t ^ (s₂ - b - 1 / 2) * |Real.log t| ^ (k + 1) *
            (t ^ (b - 1 / 2) * ‖(u.1 : ℝ → ℂ) t‖) =
          t ^ (s₂ - 1) * (|Real.log t| ^ (k + 1) * ‖(u.1 : ℝ → ℂ) t‖) := by
        have h2 : t ^ (s₂ - b - 1 / 2) * t ^ (b - 1 / 2) = t ^ (s₂ - 1) := by
          rw [← Real.rpow_add ht0]; congr 1; ring
        calc t ^ (s₂ - b - 1 / 2) * |Real.log t| ^ (k + 1) *
              (t ^ (b - 1 / 2) * ‖(u.1 : ℝ → ℂ) t‖)
            = (t ^ (s₂ - b - 1 / 2) * t ^ (b - 1 / 2)) *
                (|Real.log t| ^ (k + 1) * ‖(u.1 : ℝ → ℂ) t‖) := by ring
          _ = t ^ (s₂ - 1) * (|Real.log t| ^ (k + 1) * ‖(u.1 : ℝ → ℂ) t‖) := by rw [h2]
      rw [heq₁, heq₂, ← add_mul]
      exact mul_le_mul_of_nonneg_right hrpow_le
        (mul_nonneg (pow_nonneg (abs_nonneg _) _) (norm_nonneg _))
    · simp [lowerBoundedKernel, ht, hsupp ht]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht0 : 0 < t) z _
    exact hasDerivAt_cpow_log_smul ht0 k ((u.1 : ℝ → ℂ) t) z

/-- The Mellin transform of any `u : lowerBoundedSubspace b (2 * N) a` ($a > 1$) is holomorphic
on `leftHalfPlane b`. -/
theorem differentiableOn_mellin_lowerBounded {b a : ℝ} {N : ℕ}
    (ha : 1 < a) (u : lowerBoundedSubspace b (2 * (N : ℝ)) a) :
    DifferentiableOn ℂ (mellin (u.1 : ℝ → ℂ)) (leftHalfPlane b) := by
  intro s hs
  have hd := hasDerivAt_mellin_lowerBounded ha u 0 hs
  simpa using hd.differentiableAt.differentiableWithinAt

/-- **Iterated complex derivatives of the Mellin transform on `lowerBoundedSubspace`**: for
`a > 1`, `u : lowerBoundedSubspace b (2 * N) a`, `k : ℕ`, and `s ∈ leftHalfPlane b`,
`iteratedDeriv k (mellin (u.1 : ℝ → ℂ)) s = mellin (fun t ↦ ((log t) ^ k : ℝ) • u.1 t) s`. -/
theorem iteratedDeriv_mellin_lowerBounded {b a : ℝ} {N : ℕ}
    (ha : 1 < a) (u : lowerBoundedSubspace b (2 * (N : ℝ)) a) (k : ℕ) {s : ℂ}
    (hs : s ∈ leftHalfPlane b) :
    iteratedDeriv k (mellin (u.1 : ℝ → ℂ)) s =
      mellin (fun t : ℝ ↦ ((Real.log t) ^ k : ℝ) • (u.1 : ℝ → ℂ) t) s := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k (mellin (u.1 : ℝ → ℂ)) =ᶠ[𝓝 s]
        mellin (fun t : ℝ ↦ ((Real.log t) ^ k : ℝ) • (u.1 : ℝ → ℂ) t) := by
      filter_upwards [(isOpen_leftHalfPlane b).mem_nhds hs] with w hw
      exact ih hw
    rw [heq.deriv_eq, (hasDerivAt_mellin_lowerBounded ha u k hs).deriv]

end LowerBoundedAnalyticity

/-! ### 2. Vertical-line $L^2$ integrability and Plancherel identity on `Re s = b' < b` -/

section ShiftedVerticalPlancherel

private lemma vertical_mem_leftHalfPlane {b b' : ℝ} (hb' : b' < b) (y : ℝ) :
    (b' : ℂ) + (y : ℂ) * Complex.I ∈ leftHalfPlane b := by
  simp [mem_leftHalfPlane_iff, hb']

/-- Along every vertical line `Re s = b' < b`, the `k`-th complex derivative of `mellin u.1`
for `u : lowerBoundedSubspace b (2 * N) a` ($a > 1$) belongs to
`MemLp · 2 mellinVerticalMeasure`. -/
theorem memLp_mellin_lowerBounded_vertical {b b' a : ℝ} {N : ℕ}
    (ha : 1 < a) (hb' : b' < b) (u : lowerBoundedSubspace b (2 * (N : ℝ)) a) (k : ℕ) :
    MemLp (fun y : ℝ ↦ iteratedDeriv k (mellin (u.1 : ℝ → ℂ)) ((b' : ℂ) + (y : ℂ) * Complex.I))
      2 mellinVerticalMeasure := by
  have hb'_mem : (b' : ℂ) ∈ leftHalfPlane b := by simp [mem_leftHalfPlane_iff, hb']
  have hmem := memLp_mellin_vertical_two_mellinVerticalMeasure
    (mellinConvergent_lowerBounded ha u k hb'_mem)
    (memLp_log_pow_smul_mellinMeasure_of_lt ha hb' u k)
  refine hmem.ae_eq (.of_forall fun y ↦ ?_)
  exact (iteratedDeriv_mellin_lowerBounded ha u k (vertical_mem_leftHalfPlane hb' y)).symm

/-- **Shifted vertical-line Mellin–Plancherel identity**: for `a > 1`, `b' < b`,
`u : lowerBoundedSubspace b (2 * N) a`, and `k : ℕ`,
`(2 * π)⁻¹ * ∫ y, ‖(mellin u.1)^[k] (b' + y * I)‖^2 = ∫_{0}^∞ t^{2b' - 1} ‖(log t)^k • u t‖^2`. -/
theorem mellin_lowerBounded_vertical_plancherel {b b' a : ℝ} {N : ℕ}
    (ha : 1 < a) (hb' : b' < b) (u : lowerBoundedSubspace b (2 * (N : ℝ)) a) (k : ℕ) :
    (2 * Real.pi)⁻¹ *
        (∫ y : ℝ,
          ‖iteratedDeriv k (mellin (u.1 : ℝ → ℂ)) ((b' : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) =
      ∫ t in Set.Ioi (0 : ℝ),
        t ^ (2 * b' - 1) * ‖((Real.log t) ^ k : ℝ) • (u.1 : ℝ → ℂ) t‖ ^ 2 := by
  have hb'_mem : (b' : ℂ) ∈ leftHalfPlane b := by simp [mem_leftHalfPlane_iff, hb']
  have heq : (fun y : ℝ ↦
        ‖iteratedDeriv k (mellin (u.1 : ℝ → ℂ)) ((b' : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) =
      fun y : ℝ ↦
        ‖mellin (fun t : ℝ ↦ ((Real.log t) ^ k : ℝ) • (u.1 : ℝ → ℂ) t)
          ((b' : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 := by
    ext y
    rw [iteratedDeriv_mellin_lowerBounded ha u k (vertical_mem_leftHalfPlane hb' y)]
  rw [heq]
  exact mellin_plancherel_norm_sq
    (mellinConvergent_lowerBounded ha u k hb'_mem)
    (memLp_log_pow_smul_mellinMeasure_of_lt ha hb' u k)

end ShiftedVerticalPlancherel

/-! ### 3. Sharp Cauchy–Schwarz growth bounds on `compactSupportSubspace` -/

section CompactSupportBounds

private noncomputable def compactKernel (a σ : ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Icc a⁻¹ 1) (fun t : ℝ ↦ t ^ (σ - 1 / 2))

private lemma aestronglyMeasurable_compactKernel (a σ : ℝ) :
    AEStronglyMeasurable (compactKernel a σ) (volume.restrict (Set.Ioi (0 : ℝ))) :=
  ((measurable_id.pow_const _).indicator measurableSet_Icc).aestronglyMeasurable

private lemma compactKernel_nonneg (a σ : ℝ) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ compactKernel a σ t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht0 : 0 < t)
  by_cases ht : t ∈ Set.Icc a⁻¹ 1
  · rw [compactKernel, Set.indicator_of_mem ht]; exact Real.rpow_nonneg ht0.le _
  · simp [compactKernel, ht]

private lemma integrable_sq_compactKernel {a : ℝ} (ha : 1 < a) (σ : ℝ) :
    Integrable (fun t : ℝ ↦ (compactKernel a σ t) ^ 2) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hainv_pos : 0 < a⁻¹ := inv_pos.mpr (zero_lt_one.trans ha)
  have hcont : ContinuousOn (fun t : ℝ ↦ (t ^ (σ - 1 / 2)) ^ 2) (Set.Icc a⁻¹ 1) := by
    refine (continuousOn_of_forall_continuousAt fun t ht ↦ ?_).pow 2
    exact Real.continuousAt_rpow_const _ _ (Or.inl (lt_of_lt_of_le hainv_pos ht.1).ne')
  have hint_icc : IntegrableOn (fun t : ℝ ↦ (t ^ (σ - 1 / 2)) ^ 2) (Set.Icc a⁻¹ 1) volume :=
    hcont.integrableOn_compact isCompact_Icc
  have hint_ind : Integrable
      (Set.indicator (Set.Icc a⁻¹ 1) (fun t : ℝ ↦ (t ^ (σ - 1 / 2)) ^ 2))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((integrable_indicator_iff measurableSet_Icc).mpr hint_icc).restrict
  refine hint_ind.congr (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Icc a⁻¹ 1 <;> simp [compactKernel, ht]

private lemma integral_sq_compactKernel_eq_intervalIntegral {a : ℝ} (ha : 1 < a) (σ : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), (compactKernel a σ t) ^ 2) =
      ∫ t in a⁻¹..1, t ^ (2 * σ - 1) := by
  have hainv_pos : 0 < a⁻¹ := inv_pos.mpr (zero_lt_one.trans ha)
  have hsub : Set.Icc a⁻¹ 1 ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le hainv_pos ht.1
  have hfn : (fun t : ℝ ↦ (compactKernel a σ t) ^ 2) =
      Set.indicator (Set.Icc a⁻¹ 1) (fun t : ℝ ↦ t ^ (2 * σ - 1)) := by
    ext t
    by_cases ht : t ∈ Set.Icc a⁻¹ 1
    · have ht0 : 0 < t := hsub ht
      rw [compactKernel, Set.indicator_of_mem ht, Set.indicator_of_mem ht,
        ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      congr 1; push_cast; ring
    · simp [compactKernel, ht]
  rw [hfn, setIntegral_indicator measurableSet_Icc, Set.inter_eq_self_of_subset_right hsub,
    integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (inv_le_one_of_one_le₀ ha.le)]

private lemma integral_sq_compactKernel_of_ne_zero {a σ : ℝ} (ha : 1 < a) (hσ : σ ≠ 0) :
    (∫ t in Set.Ioi (0 : ℝ), (compactKernel a σ t) ^ 2) =
      (1 - a ^ (-2 * σ)) / (2 * σ) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hainv_pos : 0 < a⁻¹ := inv_pos.mpr ha0
  have hainv_le : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha.le
  have h0_notMem : (0 : ℝ) ∉ Set.uIcc a⁻¹ 1 := by
    rw [Set.uIcc_of_le hainv_le]
    exact fun h ↦ hainv_pos.not_ge h.1
  have hr_ne : 2 * σ - 1 ≠ -1 := fun h ↦ hσ (by linarith)
  rw [integral_sq_compactKernel_eq_intervalIntegral ha σ,
    integral_rpow (Or.inr ⟨hr_ne, h0_notMem⟩)]
  have hexp : 2 * σ - 1 + 1 = 2 * σ := by ring
  have hainv_pow : (a⁻¹) ^ (2 * σ) = a ^ (-2 * σ) := by
    rw [Real.rpow_def_of_pos hainv_pos, Real.rpow_def_of_pos ha0, Real.log_inv]
    congr 1; ring
  rw [hexp, Real.one_rpow, hainv_pow]

private lemma integral_sq_compactKernel_zero {a : ℝ} (ha : 1 < a) :
    (∫ t in Set.Ioi (0 : ℝ), (compactKernel a 0 t) ^ 2) = Real.log a := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hainv_pos : 0 < a⁻¹ := inv_pos.mpr ha0
  rw [integral_sq_compactKernel_eq_intervalIntegral ha 0]
  have hcongr : ∫ t in a⁻¹..1, t ^ (2 * (0 : ℝ) - 1) = ∫ t in a⁻¹..1, t⁻¹ := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (inv_le_one_of_one_le₀ ha.le)] at ht
    rw [show (2 : ℝ) * 0 - 1 = -1 by ring, Real.rpow_neg_one]
  rw [hcongr, integral_inv_of_pos hainv_pos zero_lt_one, one_div, inv_inv]

private lemma ae_zero_outside_Icc_of_compactSupport {b s a : ℝ}
    (u : compactSupportSubspace b s a) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), t ∉ Set.Icc a⁻¹ 1 → (u.1 : ℝ → ℂ) t = 0 :=
  (ae_bLineMeasure_iff b s).mp ((mem_compactSupportSubspace_iff b s a).mp u.2)

private lemma norm_mellin_compactSupport_le_shifted {b a : ℝ} {N : ℕ}
    (ha : 1 < a) (u : compactSupportSubspace b (2 * (N : ℝ)) a) (s : ℂ) :
    ‖mellin (u.1 : ℝ → ℂ) s‖ ≤
      ‖u‖ * Real.sqrt (∫ t in Set.Ioi (0 : ℝ), (compactKernel a (s.re - b) t) ^ 2) := by
  let hg := memLp_rpow_smul_Ioi_of_bLineSpace u.1
  have hcs := cauchy_schwarz_nonneg_mul_norm
    (compactKernel_nonneg a (s.re - b))
    (aestronglyMeasurable_compactKernel a (s.re - b))
    (integrable_sq_compactKernel ha (s.re - b)) hg
  have hae_le : ∀ᵐ (t : ℝ) ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ‖(t : ℂ) ^ (s - 1) • (u.1 : ℝ → ℂ) t‖ ≤
        compactKernel a (s.re - b) t * ‖t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_zero_outside_Icc_of_compactSupport u] with t (ht0 : 0 < t) hsupp
    by_cases ht : t ∈ Set.Icc a⁻¹ 1
    · rw [compactKernel, Set.indicator_of_mem ht, norm_smul, norm_smul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re,
        Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), ← mul_assoc, ← Real.rpow_add ht0]
      exact le_of_eq (by congr 2; ring)
    · simp [compactKernel, ht, hsupp ht]
  calc ‖mellin (u.1 : ℝ → ℂ) s‖
      ≤ ∫ t in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • (u.1 : ℝ → ℂ) t‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi (0 : ℝ),
          compactKernel a (s.re - b) t * ‖t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t‖ := by
        by_cases hint : Integrable (fun t : ℝ ↦ ‖(t : ℂ) ^ (s - 1) • (u.1 : ℝ → ℂ) t‖)
            (volume.restrict (Set.Ioi (0 : ℝ)))
        · exact integral_mono_ae hint hcs.1 hae_le
        · rw [integral_undef hint]
          exact integral_nonneg_of_ae ((compactKernel_nonneg a (s.re - b)).mono fun t ht ↦
            mul_nonneg ht (norm_nonneg _))
    _ ≤ Real.sqrt (∫ t in Set.Ioi (0 : ℝ), (compactKernel a (s.re - b) t) ^ 2) *
          ‖hg.toLp (fun t : ℝ ↦ t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t)‖ := hcs.2
    _ ≤ Real.sqrt (∫ t in Set.Ioi (0 : ℝ), (compactKernel a (s.re - b) t) ^ 2) * ‖u‖ :=
        mul_le_mul_of_nonneg_left (norm_toLp_rpow_smul_Ioi_le u.1) (Real.sqrt_nonneg _)
    _ = ‖u‖ * Real.sqrt (∫ t in Set.Ioi (0 : ℝ), (compactKernel a (s.re - b) t) ^ 2) :=
        mul_comm _ _

private lemma rpow_neg_b_le_max_on_Icc (b : ℝ) {a : ℝ} (ha : 1 < a) {t : ℝ}
    (ht : t ∈ Set.Icc a⁻¹ 1) :
    t ^ (-b) ≤ max 1 (a ^ b) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have ht0 : 0 < t := lt_of_lt_of_le (inv_pos.mpr ha0) ht.1
  have hlog_low : -Real.log a ≤ Real.log t := by
    simpa [Real.log_inv] using Real.log_le_log (inv_pos.mpr ha0) ht.1
  have hlog_high : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht.2
  rcases le_or_gt 0 b with hb | hb
  · refine le_trans ?_ (le_max_right 1 (a ^ b))
    rw [Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos ha0]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · refine le_trans ?_ (le_max_left 1 (a ^ b))
    rw [Real.rpow_def_of_pos ht0]
    exact Real.exp_le_one_iff.mpr (by nlinarith)

private lemma norm_mellin_compactSupport_le_unshifted {b a : ℝ} {N : ℕ}
    (ha : 1 < a) (u : compactSupportSubspace b (2 * (N : ℝ)) a) (s : ℂ) :
    ‖mellin (u.1 : ℝ → ℂ) s‖ ≤
      max 1 (a ^ b) * ‖u‖ *
        Real.sqrt (∫ t in Set.Ioi (0 : ℝ), (compactKernel a s.re t) ^ 2) := by
  let hg := memLp_rpow_smul_Ioi_of_bLineSpace u.1
  have hcs := cauchy_schwarz_nonneg_mul_norm
    (compactKernel_nonneg a s.re)
    (aestronglyMeasurable_compactKernel a s.re)
    (integrable_sq_compactKernel ha s.re) hg
  have hmax_pos : 0 ≤ max 1 (a ^ b) := le_trans zero_le_one (le_max_left 1 (a ^ b))
  have hae_le : ∀ᵐ (t : ℝ) ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ‖(t : ℂ) ^ (s - 1) • (u.1 : ℝ → ℂ) t‖ ≤
        max 1 (a ^ b) * (compactKernel a s.re t * ‖t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_zero_outside_Icc_of_compactSupport u] with t (ht0 : 0 < t) hsupp
    by_cases ht : t ∈ Set.Icc a⁻¹ 1
    · rw [compactKernel, Set.indicator_of_mem ht, norm_smul, norm_smul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re,
        Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
      have hexp : t ^ (s.re - 1) = t ^ (-b) * (t ^ (s.re - 1 / 2) * t ^ (b - 1 / 2)) := by
        rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; ring
      rw [hexp, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (rpow_neg_b_le_max_on_Icc b ha ht)
        (mul_nonneg (Real.rpow_nonneg ht0.le _)
          (mul_nonneg (Real.rpow_nonneg ht0.le _) (norm_nonneg _)))
    · simp [compactKernel, ht, hsupp ht]
  calc ‖mellin (u.1 : ℝ → ℂ) s‖
      ≤ ∫ t in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • (u.1 : ℝ → ℂ) t‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi (0 : ℝ),
          max 1 (a ^ b) * (compactKernel a s.re t * ‖t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t‖) := by
        by_cases hint : Integrable (fun t : ℝ ↦ ‖(t : ℂ) ^ (s - 1) • (u.1 : ℝ → ℂ) t‖)
            (volume.restrict (Set.Ioi (0 : ℝ)))
        · exact integral_mono_ae hint (hcs.1.const_mul (max 1 (a ^ b))) hae_le
        · rw [integral_undef hint]
          exact integral_nonneg_of_ae ((compactKernel_nonneg a s.re).mono fun t ht ↦
            mul_nonneg hmax_pos (mul_nonneg ht (norm_nonneg _)))
    _ = max 1 (a ^ b) * ∫ t in Set.Ioi (0 : ℝ),
          compactKernel a s.re t * ‖t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t‖ :=
        integral_const_mul _ _
    _ ≤ max 1 (a ^ b) *
          (Real.sqrt (∫ t in Set.Ioi (0 : ℝ), (compactKernel a s.re t) ^ 2) * ‖u‖) := by
        refine mul_le_mul_of_nonneg_left (hcs.2.trans ?_) hmax_pos
        exact mul_le_mul_of_nonneg_left (norm_toLp_rpow_smul_Ioi_le u.1) (Real.sqrt_nonneg _)
    _ = max 1 (a ^ b) * ‖u‖ *
          Real.sqrt (∫ t in Set.Ioi (0 : ℝ), (compactKernel a s.re t) ^ 2) := by ring

/-- Shifted Cauchy–Schwarz growth bound on `compactSupportSubspace` for `s.re ≠ b`. -/
theorem norm_mellin_compactSupport_le_of_re_ne_b {b a : ℝ} {N : ℕ}
    (ha : 1 < a) (u : compactSupportSubspace b (2 * (N : ℝ)) a) {s : ℂ} (hs : s.re ≠ b) :
    ‖mellin (u.1 : ℝ → ℂ) s‖ ≤
      ‖u‖ * Real.sqrt ((1 - a ^ (-2 * (s.re - b))) / (2 * (s.re - b))) := by
  have h := norm_mellin_compactSupport_le_shifted ha u s
  rwa [integral_sq_compactKernel_of_ne_zero ha (sub_ne_zero.mpr hs)] at h

/-- Shifted Cauchy–Schwarz bound on `compactSupportSubspace` along the line `s.re = b`. -/
theorem norm_mellin_compactSupport_le_of_re_eq_b {b a : ℝ} {N : ℕ}
    (ha : 1 < a) (u : compactSupportSubspace b (2 * (N : ℝ)) a) {s : ℂ} (hs : s.re = b) :
    ‖mellin (u.1 : ℝ → ℂ) s‖ ≤ ‖u‖ * Real.sqrt (Real.log a) := by
  have h := norm_mellin_compactSupport_le_shifted ha u s
  rwa [hs, sub_self, integral_sq_compactKernel_zero ha] at h

/-- Unshifted Cauchy–Schwarz growth bound on `compactSupportSubspace` for `s.re ≠ 0`. -/
theorem norm_mellin_compactSupport_le_of_re_ne {b a : ℝ} {N : ℕ}
    (ha : 1 < a) (u : compactSupportSubspace b (2 * (N : ℝ)) a) {s : ℂ} (hs : s.re ≠ 0) :
    ‖mellin (u.1 : ℝ → ℂ) s‖ ≤
      max 1 (a ^ b) * ‖u‖ * Real.sqrt ((1 - a ^ (-2 * s.re)) / (2 * s.re)) := by
  have h := norm_mellin_compactSupport_le_unshifted ha u s
  rwa [integral_sq_compactKernel_of_ne_zero ha hs] at h

/-- Unshifted Cauchy–Schwarz growth bound on `compactSupportSubspace` in the right half-plane
`0 < s.re`. -/
theorem norm_mellin_compactSupport_le_of_re_pos {b a : ℝ} {N : ℕ}
    (ha : 1 < a) (u : compactSupportSubspace b (2 * (N : ℝ)) a) {s : ℂ} (hs : 0 < s.re) :
    ‖mellin (u.1 : ℝ → ℂ) s‖ ≤
      (max 1 (a ^ b) / Real.sqrt 2) * ‖u‖ *
        (Real.sqrt (1 - a ^ (-2 * s.re)) / Real.sqrt s.re) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hpow_le : a ^ (-2 * s.re) ≤ 1 := by
    rw [Real.rpow_def_of_pos ha0]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (Real.log_pos ha).le (by linarith))
  have hnum_nn : 0 ≤ 1 - a ^ (-2 * s.re) := sub_nonneg.mpr hpow_le
  have h := norm_mellin_compactSupport_le_of_re_ne ha u hs.ne'
  refine h.trans_eq ?_
  rw [Real.sqrt_div hnum_nn, Real.sqrt_mul zero_le_two s.re]
  ring

/-- Unshifted Cauchy–Schwarz growth bound on `compactSupportSubspace` along the imaginary axis
`s.re = 0`. -/
theorem norm_mellin_compactSupport_le_of_re_eq_zero {b a : ℝ} {N : ℕ}
    (ha : 1 < a) (u : compactSupportSubspace b (2 * (N : ℝ)) a) {s : ℂ} (hs : s.re = 0) :
    ‖mellin (u.1 : ℝ → ℂ) s‖ ≤ max 1 (a ^ b) * ‖u‖ * Real.sqrt (Real.log a) := by
  have h := norm_mellin_compactSupport_le_unshifted ha u s
  rwa [hs, integral_sq_compactKernel_zero ha] at h

end CompactSupportBounds

/-! ### 4. Point-evaluation derivative functionals in `leftHalfPlane b` -/

section InteriorPointEval

private lemma norm_iteratedDeriv_mellin_lowerBounded_le_explicit {b a : ℝ} {N : ℕ}
    (ha : 1 < a) (u : lowerBoundedSubspace b (2 * (N : ℝ)) a) {z : ℂ}
    (hz : z ∈ leftHalfPlane b) (m : ℕ) :
    ‖iteratedDeriv m (mellin (u.1 : ℝ → ℂ)) z‖ ≤
      Real.sqrt (∫ t in Set.Ioi (0 : ℝ), (lowerBoundedKernel a b z.re m t) ^ 2) * ‖u‖ := by
  have hz_lt : z.re < b := mem_leftHalfPlane_iff.mp hz
  let hg := memLp_rpow_smul_Ioi_of_bLineSpace u.1
  have hcs := cauchy_schwarz_nonneg_mul_norm
    (lowerBoundedKernel_nonneg a b z.re m)
    (aestronglyMeasurable_lowerBoundedKernel a b z.re m)
    (integrable_sq_lowerBoundedKernel ha hz_lt m) hg
  have hae_le : ∀ᵐ (t : ℝ) ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ‖(t : ℂ) ^ (z - 1) • (((Real.log t) ^ m : ℝ) • (u.1 : ℝ → ℂ) t)‖ ≤
        lowerBoundedKernel a b z.re m t * ‖t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_zero_outside_Ici_of_lowerBounded u] with t (ht0 : 0 < t) hsupp
    by_cases ht : t ∈ Set.Ici a⁻¹
    · rw [lowerBoundedKernel, Set.indicator_of_mem ht, norm_smul, norm_smul, norm_smul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re,
        Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
      have hexp : t ^ (z.re - 1) = t ^ (z.re - b - 1 / 2) * t ^ (b - 1 / 2) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      rw [hexp]; exact le_of_eq (by ring)
    · simp [lowerBoundedKernel, ht, hsupp ht]
  rw [iteratedDeriv_mellin_lowerBounded ha u m hz]
  calc ‖mellin (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) • (u.1 : ℝ → ℂ) t) z‖
      ≤ ∫ t in Set.Ioi (0 : ℝ),
          ‖(t : ℂ) ^ (z - 1) • (((Real.log t) ^ m : ℝ) • (u.1 : ℝ → ℂ) t)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi (0 : ℝ),
          lowerBoundedKernel a b z.re m t * ‖t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t‖ :=
        integral_mono_ae (mellinConvergent_lowerBounded ha u m hz).norm hcs.1 hae_le
    _ ≤ Real.sqrt (∫ t in Set.Ioi (0 : ℝ), (lowerBoundedKernel a b z.re m t) ^ 2) *
          ‖hg.toLp (fun t : ℝ ↦ t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t)‖ := hcs.2
    _ ≤ Real.sqrt (∫ t in Set.Ioi (0 : ℝ), (lowerBoundedKernel a b z.re m t) ^ 2) * ‖u‖ :=
        mul_le_mul_of_nonneg_left (norm_toLp_rpow_smul_Ioi_le u.1) (Real.sqrt_nonneg _)

/-- Uniform boundedness of the `m`-th complex derivative point-evaluation functional
`u ↦ iteratedDeriv m (mellin u.1) z` on `lowerBoundedSubspace b (2 * N) a` at any
`z ∈ leftHalfPlane b`. -/
theorem exists_const_norm_iteratedDeriv_mellin_lowerBounded_le (b : ℝ) (N : ℕ) {a : ℝ}
    (ha : 1 < a) {z : ℂ} (hz : z ∈ leftHalfPlane b) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : lowerBoundedSubspace b (2 * (N : ℝ)) a,
      ‖iteratedDeriv m (mellin (u.1 : ℝ → ℂ)) z‖ ≤ C * ‖u‖ :=
  ⟨Real.sqrt (∫ t in Set.Ioi (0 : ℝ), (lowerBoundedKernel a b z.re m t) ^ 2),
    Real.sqrt_nonneg _, fun u ↦ norm_iteratedDeriv_mellin_lowerBounded_le_explicit ha u hz m⟩

/-- Continuous linear functional on `lowerBoundedSubspace b (2 * N) a` evaluating the `m`-th
complex derivative of the Mellin transform at `z ∈ leftHalfPlane b`. -/
noncomputable def lowerBoundedPointEvalDerivCLM (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) {z : ℂ}
    (hz : z ∈ leftHalfPlane b) (m : ℕ) :
    lowerBoundedSubspace b (2 * (N : ℝ)) a →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ iteratedDeriv m (mellin (u.1 : ℝ → ℂ)) z
      map_add' := fun u v ↦ by
        rw [iteratedDeriv_mellin_lowerBounded ha (u + v) m hz,
          iteratedDeriv_mellin_lowerBounded ha u m hz,
          iteratedDeriv_mellin_lowerBounded ha v m hz]
        have hae : (u + v).1 = u.1 + v.1 := rfl
        have hadd := (ae_bLineMeasure_iff b (2 * (N : ℝ))).mp (Lp.coeFn_add u.1 v.1)
        have hcongr : mellin (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) • (((u + v).1 : BLineSpace b
              (2 * (N : ℝ))) : ℝ → ℂ) t) z =
            mellin (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) • (u.1 : ℝ → ℂ) t +
              ((Real.log t) ^ m : ℝ) • (v.1 : ℝ → ℂ) t) z := by
          rw [hae, mellin, mellin]
          refine integral_congr_ae (hadd.mono fun t ht ↦ ?_)
          dsimp only
          rw [ht, Pi.add_apply, smul_add, smul_add]
        rw [hcongr]
        exact (hasMellin_add (mellinConvergent_lowerBounded ha u m hz)
          (mellinConvergent_lowerBounded ha v m hz)).2
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, smul_eq_mul, iteratedDeriv_mellin_lowerBounded ha (c • u) m hz,
          iteratedDeriv_mellin_lowerBounded ha u m hz]
        have hsmul := (ae_bLineMeasure_iff b (2 * (N : ℝ))).mp (Lp.coeFn_smul c u.1)
        rw [show (c • u).1 = c • u.1 from rfl, mellin, mellin, ← integral_const_mul]
        refine integral_congr_ae (hsmul.mono fun t ht ↦ ?_)
        dsimp only
        rw [ht, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.real_smul,
          Complex.real_smul]
        ring }
    (Real.sqrt (∫ t in Set.Ioi (0 : ℝ), (lowerBoundedKernel a b z.re m t) ^ 2))
    (fun u ↦ norm_iteratedDeriv_mellin_lowerBounded_le_explicit ha u hz m)

/-- Evaluation of `lowerBoundedPointEvalDerivCLM` as `iteratedDeriv m (mellin u.1) z`. -/
@[simp]
theorem lowerBoundedPointEvalDerivCLM_apply (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) {z : ℂ}
    (hz : z ∈ leftHalfPlane b) (m : ℕ) (u : lowerBoundedSubspace b (2 * (N : ℝ)) a) :
    lowerBoundedPointEvalDerivCLM b N ha hz m u =
      iteratedDeriv m (mellin (u.1 : ℝ → ℂ)) z := by rfl

/-- Mellin-moment representation of `lowerBoundedPointEvalDerivCLM`. -/
theorem lowerBoundedPointEvalDerivCLM_eq_mellin (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) {z : ℂ}
    (hz : z ∈ leftHalfPlane b) (m : ℕ) (u : lowerBoundedSubspace b (2 * (N : ℝ)) a) :
    lowerBoundedPointEvalDerivCLM b N ha hz m u =
      mellin (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) • (u.1 : ℝ → ℂ) t) z :=
  iteratedDeriv_mellin_lowerBounded ha u m hz

end InteriorPointEval

/-! ### 5. Boundary $b$-line Sobolev point-evaluation functionals for `m < N` -/

section BoundaryPointEval

private lemma one_add_sq_mul_pow_two_mul_le {m N : ℕ} (hm : m < N) (x : ℝ) :
    (1 + x ^ 2) * x ^ (2 * m) ≤
      ∑ k : Fin (N + 1), (Nat.choose N k : ℝ) * x ^ (2 * (k : ℕ)) := by
  have hm1 : m + 1 ≤ N := Nat.succ_le_of_lt hm
  have h1 : (1 + x ^ 2) * x ^ (2 * m) ≤ (1 + x ^ 2) ^ (m + 1) := by
    rw [pow_mul x 2 m, pow_succ' (1 + x ^ 2) m]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg x) (le_add_of_nonneg_left zero_le_one) m)
      (by positivity : 0 ≤ 1 + x ^ 2)
  have h2 : (1 + x ^ 2) ^ (m + 1) ≤ (1 + x ^ 2) ^ N :=
    pow_le_pow_right₀ (by linarith [sq_nonneg x]) hm1
  have hsum : (1 + x ^ 2) ^ N =
      ∑ k : Fin (N + 1), (Nat.choose N k : ℝ) * x ^ (2 * (k : ℕ)) := by
    rw [add_comm, add_pow]
    symm
    rw [Fin.sum_univ_eq_sum_range
      (f := fun k : ℕ ↦ (Nat.choose N k : ℝ) * x ^ (2 * k))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, ← pow_mul, mul_comm 2 k, mul_comm]
  exact (h1.trans h2).trans_eq hsum

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf' : (fun x : ℝ ↦ ∑ i ∈ insert a s, f i x) = fun x : ℝ ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hf']
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ x : ℝ, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf' : (fun x : ℝ ↦ ∑ i ∈ insert a s, f i x) = fun x : ℝ ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    have hrest : ∀ i ∈ s, Integrable (f i) volume :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hf', integral_add (hf a (Finset.mem_insert_self a s)) (integrable_finset_sum_real s hrest),
      ih hrest, Finset.sum_insert ha]

private lemma memLp_boundary_weighted_pullback {b : ℝ} {N m : ℕ} (hm : m < N)
    (u : BLineSpace b (2 * (N : ℝ))) :
    MemLp (fun x : ℝ ↦
        (Real.sqrt (1 + x ^ 2) * (-x) ^ m : ℝ) • mellinLogPullback b (u : ℝ → ℂ) x)
      2 volume ∧
      ∫ x : ℝ,
        ‖(Real.sqrt (1 + x ^ 2) * (-x) ^ m : ℝ) • mellinLogPullback b (u : ℝ → ℂ) x‖ ^ 2 ≤
        ‖u‖ ^ 2 := by
  have hpull_k : ∀ k : Fin (N + 1),
      MemLp (mellinLogPullback b (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u : ℝ → ℂ) t))
        2 volume :=
    fun k ↦ memLp_two_mellinMeasure_iff_mellinLogPullback.mp
      (memLp_log_pow_smul_mellinMeasure u k)
  have hpull0 : AEStronglyMeasurable (mellinLogPullback b (u : ℝ → ℂ)) volume := by
    simpa using (hpull_k ⟨0, Nat.zero_lt_succ N⟩).aestronglyMeasurable
  have hcont_w : Continuous (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2) * (-x) ^ m) :=
    ((continuous_const.add (continuous_id.pow 2)).sqrt).mul (continuous_id.neg.pow m)
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦
        (Real.sqrt (1 + x ^ 2) * (-x) ^ m : ℝ) • mellinLogPullback b (u : ℝ → ℂ) x) volume :=
    hcont_w.aestronglyMeasurable.smul hpull0
  have hint_k : ∀ k : Fin (N + 1),
      Integrable (fun x : ℝ ↦
        (Nat.choose N k : ℝ) *
          ‖mellinLogPullback b
            (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u : ℝ → ℂ) t) x‖ ^ 2) volume :=
    fun k ↦ ((memLp_two_iff_integrable_sq_norm (hpull_k k).aestronglyMeasurable).mp
      (hpull_k k)).const_mul _
  have hint_sum : Integrable
      (fun x : ℝ ↦ ∑ k : Fin (N + 1), (Nat.choose N k : ℝ) *
        ‖mellinLogPullback b
          (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u : ℝ → ℂ) t) x‖ ^ 2) volume :=
    integrable_finset_sum_real Finset.univ fun k _ ↦ hint_k k
  have hpt_le : ∀ x : ℝ,
      ‖(Real.sqrt (1 + x ^ 2) * (-x) ^ m : ℝ) • mellinLogPullback b (u : ℝ → ℂ) x‖ ^ 2 ≤
        ∑ k : Fin (N + 1), (Nat.choose N k : ℝ) *
          ‖mellinLogPullback b
            (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u : ℝ → ℂ) t) x‖ ^ 2 := fun x ↦ by
    have hlhs : ‖(Real.sqrt (1 + x ^ 2) * (-x) ^ m : ℝ) • mellinLogPullback b (u : ℝ → ℂ) x‖ ^ 2 =
        ((1 + x ^ 2) * x ^ (2 * m)) * ‖mellinLogPullback b (u : ℝ → ℂ) x‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_pow,
        abs_neg, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm m 2,
        pow_mul, sq_abs, ← pow_mul]
    have hrhs : (∑ k : Fin (N + 1), (Nat.choose N k : ℝ) *
          ‖mellinLogPullback b
            (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u : ℝ → ℂ) t) x‖ ^ 2) =
        (∑ k : Fin (N + 1), (Nat.choose N k : ℝ) * x ^ (2 * (k : ℕ))) *
          ‖mellinLogPullback b (u : ℝ → ℂ) x‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mellinLogPullback_apply, mellinLogPullback_apply, Real.log_exp, smul_comm, norm_smul,
        Real.norm_eq_abs, abs_pow, abs_neg, mul_pow, ← pow_mul, mul_comm (k : ℕ) 2, pow_mul,
        sq_abs, ← pow_mul, mul_assoc]
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_right (one_add_sq_mul_pow_two_mul_le hm x) (sq_nonneg _)
  have hint_sq : Integrable
      (fun x : ℝ ↦
        ‖(Real.sqrt (1 + x ^ 2) * (-x) ^ m : ℝ) • mellinLogPullback b (u : ℝ → ℂ) x‖ ^ 2)
      volume :=
    hint_sum.mono' (hmeas.norm.pow 2) (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_le x)
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).mpr hint_sq, ?_⟩
  have hsum_int : (∫ x : ℝ, ∑ k : Fin (N + 1), (Nat.choose N k : ℝ) *
        ‖mellinLogPullback b
          (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u : ℝ → ℂ) t) x‖ ^ 2) = ‖u‖ ^ 2 := by
    rw [integral_finset_sum_real Finset.univ fun k _ ↦ hint_k k, norm_sq_bLineSpace_eq_sum u]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_norm_sq_toLp (hpull_k k)]
    congr 1
    have heq_norm : ‖(hpull_k k).toLp
          (mellinLogPullback b
            (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u : ℝ → ℂ) t))‖ =
        ‖(memLp_log_pow_smul_mellinMeasure u k).toLp
          (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u : ℝ → ℂ) t)‖ := by
      rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_two_mellinMeasure_eq_mellinLogPullback]
    rw [heq_norm]
  exact (integral_mono hint_sq hint_sum hpt_le).trans_eq hsum_int

private lemma boundary_pullback_cs {b : ℝ} {N m : ℕ} (hm : m < N)
    (u : BLineSpace b (2 * (N : ℝ))) :
    Integrable (mellinLogPullback b (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) • (u : ℝ → ℂ) t)) volume ∧
      (∫ x : ℝ, ‖mellinLogPullback b (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) • (u : ℝ → ℂ) t) x‖) ≤
        Real.sqrt Real.pi * ‖u‖ := by
  let φ : ℝ → ℝ := fun x ↦ (Real.sqrt (1 + x ^ 2))⁻¹
  let g : ℝ → ℂ := fun x ↦
    (Real.sqrt (1 + x ^ 2) * (-x) ^ m : ℝ) • mellinLogPullback b (u : ℝ → ℂ) x
  obtain ⟨hg_mem, hg_int_le⟩ := memLp_boundary_weighted_pullback hm u
  have hφ_sq_eq : (fun x : ℝ ↦ (φ x) ^ 2) = fun x : ℝ ↦ (1 + x ^ 2)⁻¹ := by
    ext x
    dsimp [φ]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hφ_sq : Integrable (fun x : ℝ ↦ (φ x) ^ 2) volume := by
    rw [hφ_sq_eq]; exact integrable_inv_one_add_sq
  have hφ_cont : Continuous φ :=
    ((continuous_const.add (continuous_id.pow 2)).sqrt).inv₀ fun x ↦
      (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + x ^ 2)).ne'
  have hcs := cauchy_schwarz_nonneg_mul_norm
    (ae_of_all _ fun x ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
    hφ_cont.aestronglyMeasurable
    hφ_sq hg_mem
  have hprod_eq : ∀ x : ℝ,
      ‖mellinLogPullback b (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) • (u : ℝ → ℂ) t) x‖ =
        φ x * ‖g x‖ := fun x ↦ by
    have hpos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    dsimp [φ, g]
    rw [mellinLogPullback_apply, mellinLogPullback_apply, Real.log_exp]
    simp only [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    have hinv : (Real.sqrt (1 + x ^ 2))⁻¹ * Real.sqrt (1 + x ^ 2) = 1 :=
      inv_mul_cancel₀ hpos.ne'
    calc |Real.exp (-b * x)| * (|(-x) ^ m| * ‖(u : ℝ → ℂ) (Real.exp (-x))‖)
        = ((Real.sqrt (1 + x ^ 2))⁻¹ * Real.sqrt (1 + x ^ 2)) *
            (|(-x) ^ m| * (|Real.exp (-b * x)| * ‖(u : ℝ → ℂ) (Real.exp (-x))‖)) := by
          rw [hinv, one_mul]; ring
      _ = (Real.sqrt (1 + x ^ 2))⁻¹ *
            (Real.sqrt (1 + x ^ 2) * |(-x) ^ m| *
              (|Real.exp (-b * x)| * ‖(u : ℝ → ℂ) (Real.exp (-x))‖)) := by ring
  have hmeas_pull : AEStronglyMeasurable
      (mellinLogPullback b (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) • (u : ℝ → ℂ) t)) volume := by
    have hpull0 : AEStronglyMeasurable (mellinLogPullback b (u : ℝ → ℂ)) volume := by
      simpa using (memLp_two_mellinMeasure_iff_mellinLogPullback.mp
        (memLp_mellinMeasure_of_bLineSpace u)).aestronglyMeasurable
    have heq : mellinLogPullback b (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) • (u : ℝ → ℂ) t) =
        fun x : ℝ ↦ ((-x) ^ m : ℝ) • mellinLogPullback b (u : ℝ → ℂ) x := by
      ext x; rw [mellinLogPullback_apply, mellinLogPullback_apply, Real.log_exp, smul_comm]
    rw [heq]
    exact ((continuous_id.neg.pow m).aestronglyMeasurable).smul hpull0
  have hint_pull : Integrable
      (mellinLogPullback b (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) • (u : ℝ → ℂ) t)) volume :=
    hcs.1.mono' hmeas_pull (.of_forall fun x ↦ le_of_eq (hprod_eq x))
  have hg_norm_le : ‖hg_mem.toLp g‖ ≤ ‖u‖ := by
    have hsq : ‖hg_mem.toLp g‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← integral_norm_sq_toLp hg_mem]
      exact hg_int_le
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  refine ⟨hint_pull, ?_⟩
  calc (∫ x : ℝ, ‖mellinLogPullback b (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) • (u : ℝ → ℂ) t) x‖)
      = ∫ x : ℝ, φ x * ‖g x‖ := integral_congr_ae (.of_forall hprod_eq)
    _ ≤ Real.sqrt (∫ x : ℝ, (φ x) ^ 2) * ‖hg_mem.toLp g‖ := hcs.2
    _ = Real.sqrt Real.pi * ‖hg_mem.toLp g‖ := by rw [hφ_sq_eq, integral_univ_inv_one_add_sq]
    _ ≤ Real.sqrt Real.pi * ‖u‖ :=
        mul_le_mul_of_nonneg_left hg_norm_le (Real.sqrt_nonneg _)

/-- For `m < N` and `u : BLineSpace b (2 * N)`, the `m`-th logarithmic moment
`((Real.log t) ^ m : ℝ) • u t` is Mellin convergent along the boundary line `b + y * I`. -/
theorem mellinConvergent_log_pow_boundary {b : ℝ} {N m : ℕ} (hm : m < N)
    (u : BLineSpace b (2 * (N : ℝ))) (y : ℝ) :
    MellinConvergent (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) • (u : ℝ → ℂ) t)
      ((b : ℂ) + (y : ℂ) * Complex.I) := by
  rw [mellinConvergent_iff_integrable_mellinLogPullback]
  have hre : ((b : ℂ) + (y : ℂ) * Complex.I).re = b := by simp
  rw [hre]
  exact (boundary_pullback_cs hm u).1

/-- Boundary Sobolev point-evaluation bound for `m < N`:
`‖mellin (fun t ↦ ((log t) ^ m : ℝ) • u t) (b + y * I)‖ ≤ √π * ‖u‖`. -/
theorem norm_mellin_log_pow_boundary_le {b : ℝ} {N m : ℕ} (hm : m < N)
    (u : BLineSpace b (2 * (N : ℝ))) (y : ℝ) :
    ‖mellin (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) • (u : ℝ → ℂ) t)
        ((b : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      Real.sqrt Real.pi * ‖u‖ := by
  have hre : ((b : ℂ) + (y : ℂ) * Complex.I).re = b := by simp
  calc ‖mellin (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) • (u : ℝ → ℂ) t)
          ((b : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ mellinL1Norm (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) • (u : ℝ → ℂ) t)
          ((b : ℂ) + (y : ℂ) * Complex.I).re := norm_mellin_le_mellinL1Norm _ _
    _ = ∫ x : ℝ, ‖mellinLogPullback b
          (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) • (u : ℝ → ℂ) t) x‖ := by
        rw [hre, ← integral_norm_mellinLogPullback]
    _ ≤ Real.sqrt Real.pi * ‖u‖ := (boundary_pullback_cs hm u).2

/-- Boundary Sobolev point-evaluation continuous linear functional on `BLineSpace b (2 * N)`
for derivative order `m < N` at `b + y * I`. -/
noncomputable def bLineBoundaryEvalDerivCLM (b : ℝ) {N m : ℕ} (hm : m < N) (y : ℝ) :
    BLineSpace b (2 * (N : ℝ)) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ mellin (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) • (u : ℝ → ℂ) t)
        ((b : ℂ) + (y : ℂ) * Complex.I)
      map_add' := fun u v ↦ by
        have hadd := (ae_bLineMeasure_iff b (2 * (N : ℝ))).mp (Lp.coeFn_add u v)
        have hcongr : mellin (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) • ((u + v : BLineSpace b
              (2 * (N : ℝ))) : ℝ → ℂ) t) ((b : ℂ) + (y : ℂ) * Complex.I) =
            mellin (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) • (u : ℝ → ℂ) t +
              ((Real.log t) ^ m : ℝ) • (v : ℝ → ℂ) t) ((b : ℂ) + (y : ℂ) * Complex.I) := by
          rw [mellin, mellin]
          refine integral_congr_ae (hadd.mono fun t ht ↦ ?_)
          dsimp only
          rw [ht, Pi.add_apply, smul_add, smul_add]
        rw [hcongr]
        exact (hasMellin_add (mellinConvergent_log_pow_boundary hm u y)
          (mellinConvergent_log_pow_boundary hm v y)).2
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, smul_eq_mul]
        have hsmul := (ae_bLineMeasure_iff b (2 * (N : ℝ))).mp (Lp.coeFn_smul c u)
        rw [mellin, mellin, ← integral_const_mul]
        refine integral_congr_ae (hsmul.mono fun t ht ↦ ?_)
        dsimp only
        rw [ht, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.real_smul,
          Complex.real_smul]
        ring }
    (Real.sqrt Real.pi)
    (fun u ↦ norm_mellin_log_pow_boundary_le hm u y)

/-- Definitional evaluation of `bLineBoundaryEvalDerivCLM`. -/
@[simp]
theorem bLineBoundaryEvalDerivCLM_apply (b : ℝ) {N m : ℕ} (hm : m < N) (y : ℝ)
    (u : BLineSpace b (2 * (N : ℝ))) :
    bLineBoundaryEvalDerivCLM b hm y u =
      mellin (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) • (u : ℝ → ℂ) t)
        ((b : ℂ) + (y : ℂ) * Complex.I) := by rfl

/-- Operator-norm bound `‖bLineBoundaryEvalDerivCLM b hm y‖ ≤ √π`. -/
theorem norm_bLineBoundaryEvalDerivCLM_le (b : ℝ) {N m : ℕ} (hm : m < N) (y : ℝ) :
    ‖bLineBoundaryEvalDerivCLM b hm y‖ ≤ Real.sqrt Real.pi :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

end BoundaryPointEval

end MeasureTheory.HardySobolev
