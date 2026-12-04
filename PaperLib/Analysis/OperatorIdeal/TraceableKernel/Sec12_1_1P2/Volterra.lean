module

public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Covering.Differentiation
public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.IntegralEquation.Compact

/-!
# Brislawn's Volterra Kernel Counterexample on $L^2(\mathbb{R})$

This module constructs the compactly supported piecewise-continuous Volterra kernel
$K(x, y) = \mathbf{1}_{\{0 < y < x < 1\}}$ on $\mathbb{R} \times \mathbb{R}$ together with its
Hilbert–Schmidt integral operator $V = \mathcal{T}_K$ on $L^2(\mathbb{R}, \mathrm{volume};
\mathbb{C})$. Along the Besicovitch Vitali family of closed balls centered at diagonal points
$(x, x)$, the set averages of $K$ converge everywhere to an integrable smoothened diagonal
$d(x)$ with $\int_{\mathbb{R}} d(x)\,dx = \frac{1}{2}$, while $V$ maps an orthonormal family of
cosine functions on $(0, 1)$ to scaled orthonormal sine functions with singular values
$((n + \frac{1}{2})\pi)^{-1}$. Since $\sum_n ((n + \frac{1}{2})\pi)^{-1} = \infty$, $V$ is a
compact Hilbert–Schmidt operator that fails to be trace-class.

## Main declarations

- `MeasureTheory.UnitVolterra.kernel`, `MeasureTheory.UnitVolterra.kernel_def`,
  `MeasureTheory.UnitVolterra.measurable_kernel`,
  `MeasureTheory.UnitVolterra.hasCompactSupport_kernel`,
  `MeasureTheory.UnitVolterra.continuousAt_kernel`, `MeasureTheory.UnitVolterra.memLp_kernel`,
  `MeasureTheory.UnitVolterra.locallyIntegrable_kernel`:
  the unit-square Volterra kernel on $\mathbb{R} \times \mathbb{R}$, measurability, compact
  support inside $[0, 1]^2$, piecewise continuity, $L^2$ membership, and local integrability.
- `MeasureTheory.UnitVolterra.kernelLp`, `MeasureTheory.UnitVolterra.kernelLp_def`,
  `MeasureTheory.UnitVolterra.coeFn_kernelLp`, `MeasureTheory.UnitVolterra.op`,
  `MeasureTheory.UnitVolterra.op_def`, `MeasureTheory.UnitVolterra.isHilbertSchmidt_op`,
  `MeasureTheory.UnitVolterra.isCompactOperator_op`: the $L^2$ kernel class and the induced
  compact Hilbert–Schmidt Volterra operator on $L^2(\mathbb{R}; \mathbb{C})$.
- `MeasureTheory.UnitVolterra.diag`, `MeasureTheory.UnitVolterra.diag_def`,
  `MeasureTheory.UnitVolterra.tendsto_setAverage_kernel_diag`,
  `MeasureTheory.UnitVolterra.diag_ae_eq`, `MeasureTheory.UnitVolterra.integrable_diag`,
  `MeasureTheory.UnitVolterra.integral_diag`: exact pointwise Besicovitch diagonal smoothening
  and integrability with integral $1/2$.
- `MeasureTheory.UnitVolterra.freq`, `MeasureTheory.UnitVolterra.freq_def`,
  `MeasureTheory.UnitVolterra.freq_pos`, `MeasureTheory.UnitVolterra.memLp_cos`,
  `MeasureTheory.UnitVolterra.cosVec`, `MeasureTheory.UnitVolterra.cosVec_def`,
  `MeasureTheory.UnitVolterra.coeFn_cosVec`, `MeasureTheory.UnitVolterra.memLp_sin`,
  `MeasureTheory.UnitVolterra.sinVec`, `MeasureTheory.UnitVolterra.sinVec_def`,
  `MeasureTheory.UnitVolterra.coeFn_sinVec`, `MeasureTheory.UnitVolterra.orthonormal_cosVec`,
  `MeasureTheory.UnitVolterra.orthonormal_sinVec`, `MeasureTheory.UnitVolterra.op_cosVec`,
  `MeasureTheory.UnitVolterra.inner_sinVec_op_cosVec`,
  `MeasureTheory.UnitVolterra.op_notMem_traceClass`: orthonormal cosine and sine singular
  vectors, exact singular-value action, and proof that `op` does not belong to the trace-class
  ideal.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory

namespace MeasureTheory.UnitVolterra

/-! ### Volterra kernel and Hilbert–Schmidt integral operator -/

section VolterraKernel

/-- The compactly supported unit-square Volterra kernel $K(x, y) = \mathbf{1}_{\{0 < y < x < 1\}}$
on $\mathbb{R} \times \mathbb{R}$. -/
def kernel (p : ℝ × ℝ) : ℂ :=
  if 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1 then 1 else 0

/-- Definitional characterization of `MeasureTheory.UnitVolterra.kernel`. -/
theorem kernel_def (p : ℝ × ℝ) :
    kernel p = if 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1 then 1 else 0 := by rfl

private theorem isOpen_triangle :
    IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1} :=
  (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const))

/-- `MeasureTheory.UnitVolterra.kernel` is Borel measurable on $\mathbb{R} \times \mathbb{R}$. -/
theorem measurable_kernel : Measurable kernel := by
  have h : kernel =
      ({p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1}).indicator (fun _ ↦ (1 : ℂ)) := by
    ext p
    simp [kernel_def, Set.indicator]
  rw [h]
  exact measurable_const.indicator isOpen_triangle.measurableSet

/-- `MeasureTheory.UnitVolterra.kernel` has compact support (contained in $[0, 1] \times [0, 1]$).
-/
theorem hasCompactSupport_kernel : HasCompactSupport kernel := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))) ?_
  intro p hp
  rw [Function.mem_support, kernel_def] at hp
  have hcond : 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1 := by
    by_contra hnot
    exact hp (ite_eq_right hnot)
  exact ⟨⟨by linarith, hcond.2.2.le⟩, ⟨hcond.1.le, by linarith⟩⟩

/-- `MeasureTheory.UnitVolterra.kernel` is continuous at every point $(x, y) \in \mathbb{R}^2$ away
from the boundary lines $x = y$, $y = 0$, and $x = 1$ (in particular, at every point with
$x \ne y$ and $x, y \notin \{0, 1\}$). -/
theorem continuousAt_kernel {p : ℝ × ℝ}
    (h12 : p.1 ≠ p.2) (h20 : p.2 ≠ 0) (h11 : p.1 ≠ 1) :
    ContinuousAt kernel p := by
  by_cases hmem : 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1
  · refine (continuousAt_const (y := (1 : ℂ))).congr ?_
    filter_upwards [isOpen_triangle.mem_nhds hmem] with q hq
    rw [kernel_def, ite_eq_left hq]
  · let E : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 < 0 ∨ q.1 < q.2 ∨ 1 < q.1}
    have hE_open : IsOpen E :=
      (isOpen_lt continuous_snd continuous_const).union
        ((isOpen_lt continuous_fst continuous_snd).union
          (isOpen_lt continuous_const continuous_fst))
    have hpE : p ∈ E := by
      rcases lt_or_gt_of_ne h20 with h2 | h2
      · exact Or.inl h2
      · rcases lt_or_gt_of_ne h12 with h1 | h1
        · exact Or.inr (Or.inl h1)
        · rcases lt_or_gt_of_ne h11 with h3 | h3
          · exact (hmem ⟨h2, h1, h3⟩).elim
          · exact Or.inr (Or.inr h3)
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [hE_open.mem_nhds hpE] with q hq
    rw [kernel_def, ite_eq_right]
    rintro ⟨h0, hlt, h1⟩
    rcases hq with hq | hq | hq <;> linarith

/-- `MeasureTheory.UnitVolterra.kernel` belongs to $L^2(\mathbb{R} \times \mathbb{R},
\mathrm{volume} \otimes \mathrm{volume}; \mathbb{C})$. -/
theorem memLp_kernel :
    MemLp kernel 2 ((volume : Measure ℝ).prod volume) := by
  have h_eq : kernel =
      ({p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1}).indicator (fun _ ↦ (1 : ℂ)) := by
    ext p
    simp [kernel_def, Set.indicator]
  rw [h_eq]
  have hsub : {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1} ⊆
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := fun p ⟨h0, hlt, h1⟩ ↦
    ⟨⟨by linarith, h1.le⟩, ⟨h0.le, by linarith⟩⟩
  have hfin : ((volume : Measure ℝ).prod volume)
      {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1} < ∞ := by
    calc ((volume : Measure ℝ).prod volume) {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1}
        ≤ ((volume : Measure ℝ).prod volume) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
          measure_mono hsub
      _ = volume (Set.Icc (0 : ℝ) 1) * volume (Set.Icc (0 : ℝ) 1) := Measure.prod_prod _ _
      _ < ∞ := ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  exact memLp_indicator_const 2 isOpen_triangle.measurableSet.nullMeasurableSet
    (1 : ℂ) (Or.inr hfin.ne)

/-- `MeasureTheory.UnitVolterra.kernel` is locally integrable on $\mathbb{R} \times \mathbb{R}$. -/
theorem locallyIntegrable_kernel :
    LocallyIntegrable kernel ((volume : Measure ℝ).prod volume) :=
  memLp_kernel.locallyIntegrable one_le_two

/-- The $L^2(\mathbb{R} \times \mathbb{R}; \mathbb{C})$ equivalence class of
`MeasureTheory.UnitVolterra.kernel`. -/
def kernelLp : Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
  memLp_kernel.toLp kernel

/-- Definitional characterization of `MeasureTheory.UnitVolterra.kernelLp`. -/
theorem kernelLp_def :
    kernelLp = memLp_kernel.toLp kernel := by rfl

/-- `MeasureTheory.UnitVolterra.kernelLp` agrees almost everywhere with
`MeasureTheory.UnitVolterra.kernel`. -/
theorem coeFn_kernelLp :
    kernelLp =ᵐ[(volume : Measure ℝ).prod (volume : Measure ℝ)] kernel := by
  rw [kernelLp_def]
  exact memLp_kernel.coeFn_toLp

/-- The Volterra integral operator on $L^2(\mathbb{R}, \mathrm{volume}; \mathbb{C})$ induced by
`MeasureTheory.UnitVolterra.kernelLp`. -/
def op : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  hilbertSchmidtIntegralCLM kernelLp

/-- Definitional characterization of `MeasureTheory.UnitVolterra.op`. -/
theorem op_def :
    op = hilbertSchmidtIntegralCLM kernelLp := by rfl

/-- `MeasureTheory.UnitVolterra.op` is a Hilbert–Schmidt operator on
$L^2(\mathbb{R}, \mathrm{volume}; \mathbb{C})$. -/
theorem isHilbertSchmidt_op : op.IsHilbertSchmidt := by
  rw [op_def, ContinuousLinearMap.isHilbertSchmidt_iff]
  exact hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_ne_top _ kernelLp

/-- `MeasureTheory.UnitVolterra.op` is a compact operator on
$L^2(\mathbb{R}, \mathrm{volume}; \mathbb{C})$. -/
theorem isCompactOperator_op : IsCompactOperator op := by
  rw [op_def]
  exact isCompactOperator_hilbertSchmidtIntegralCLM kernelLp

end VolterraKernel

/-! ### Exact Besicovitch diagonal smoothening and integrability -/

section DiagonalSmoothening

/-- Exact Besicovitch diagonal smoothening of `MeasureTheory.UnitVolterra.kernel`: equal to $1/2$
on $(0, 1)$, $1/8$ at the endpoints $0$ and $1$, and $0$ elsewhere. -/
def diag (x : ℝ) : ℂ :=
  if 0 < x ∧ x < 1 then (2 : ℂ)⁻¹ else if x = 0 ∨ x = 1 then (8 : ℂ)⁻¹ else 0

/-- Definitional characterization of `MeasureTheory.UnitVolterra.diag`. -/
theorem diag_def (x : ℝ) :
    diag x =
      if 0 < x ∧ x < 1 then (2 : ℂ)⁻¹ else if x = 0 ∨ x = 1 then (8 : ℂ)⁻¹ else 0 := by rfl

private theorem prod_volume_diagonal_eq_zero :
    ((volume : Measure ℝ).prod volume) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    isClosed_eq continuous_fst continuous_snd |>.measurableSet
  rw [Measure.prod_apply hmeas]
  have hsec (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
    ext y
    simp [eq_comm]
  simp [hsec]

private theorem prod_Ioo_ae_eq_prod_Icc {a b : ℝ} :
    Set.Ioo a b ×ˢ Set.Ioo a b =ᵐ[(volume : Measure ℝ).prod volume]
      Set.Icc a b ×ˢ Set.Icc a b := by
  have hsub : Set.Ioo a b ×ˢ Set.Ioo a b ⊆ Set.Icc a b ×ˢ Set.Icc a b :=
    Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  have hfin : ((volume : Measure ℝ).prod volume) (Set.Ioo a b ×ˢ Set.Ioo a b) ≠ ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne
  have heq : ((volume : Measure ℝ).prod volume) (Set.Icc a b ×ˢ Set.Icc a b) =
      ((volume : Measure ℝ).prod volume) (Set.Ioo a b ×ˢ Set.Ioo a b) := by
    rw [Measure.prod_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioo]
  rw [ae_eq_set]
  refine ⟨by rw [Set.sdiff_eq_empty.2 hsub, measure_empty], ?_⟩
  rw [measure_sdiff hsub (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet hfin,
    heq, tsub_self]

private theorem setIntegral_lower_triangle_Ioo {a b : ℝ} (hab : a ≤ b) :
    ∫ p in Set.Ioo a b ×ˢ Set.Ioo a b, (if p.2 < p.1 then (1 : ℂ) else 0)
        ∂((volume : Measure ℝ).prod volume) =
      (2 : ℂ)⁻¹ * (((b - a) ^ 2 : ℝ) : ℂ) := by
  let μ₂ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  let Q : Set (ℝ × ℝ) := Set.Ioo a b ×ˢ Set.Ioo a b
  let f : ℝ × ℝ → ℂ := fun p ↦ if p.2 < p.1 then 1 else 0
  let g : ℝ × ℝ → ℂ := fun p ↦ if p.1 < p.2 then 1 else 0
  have hQ_meas : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_Ioo
  have hQ_fin : μ₂ Q < ∞ := by
    change ((volume : Measure ℝ).prod volume) (Set.Ioo a b ×ˢ Set.Ioo a b) < ∞
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
  have hfin_inst : IsFiniteMeasure (μ₂.restrict Q) :=
    isFiniteMeasure_restrict.2 hQ_fin.ne
  have hf_int : IntegrableOn f Q μ₂ := by
    have h_ind : f = ({p : ℝ × ℝ | p.2 < p.1}).indicator (fun _ ↦ (1 : ℂ)) := by
      ext p; simp [f, Set.indicator]
    rw [IntegrableOn, h_ind]
    exact (integrable_const (1 : ℂ)).indicator
      (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hg_int : IntegrableOn g Q μ₂ := by
    have h_ind : g = ({p : ℝ × ℝ | p.1 < p.2}).indicator (fun _ ↦ (1 : ℂ)) := by
      ext p; simp [g, Set.indicator]
    rw [IntegrableOn, h_ind]
    exact (integrable_const (1 : ℂ)).indicator
      (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hswap : ∫ p in Q, g p ∂μ₂ = ∫ p in Q, f p ∂μ₂ := by
    rw [← integral_indicator hQ_meas, ← integral_indicator hQ_meas]
    have hcomp : ∀ p : ℝ × ℝ, Q.indicator g p = Q.indicator f p.swap := fun p ↦ by
      by_cases hp : p ∈ Q
      · have hps : p.swap ∈ Q := ⟨hp.2, hp.1⟩
        simp [Set.indicator_of_mem hp, Set.indicator_of_mem hps, f, g]
      · have hps : p.swap ∉ Q := fun h ↦ hp ⟨h.2, h.1⟩
        simp [Set.indicator_of_notMem hp, Set.indicator_of_notMem hps]
    simp_rw [hcomp]
    exact integral_prod_swap (Q.indicator f)
  have hadd_ae : (fun p ↦ f p + g p) =ᵐ[μ₂.restrict Q] fun _ ↦ (1 : ℂ) := by
    refine ae_restrict_of_ae ?_
    have hne : ∀ᵐ p ∂μ₂, p.1 ≠ p.2 := by
      rw [ae_iff]
      simpa only [not_not] using prod_volume_diagonal_eq_zero
    filter_upwards [hne] with p hp
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · simp [f, g, hlt, not_lt.2 hlt.le]
    · simp [f, g, hgt, not_lt.2 hgt.le]
  have hsum : (∫ p in Q, f p ∂μ₂) + (∫ p in Q, f p ∂μ₂) = (((b - a) ^ 2 : ℝ) : ℂ) := by
    calc (∫ p in Q, f p ∂μ₂) + (∫ p in Q, f p ∂μ₂)
        = (∫ p in Q, f p ∂μ₂) + (∫ p in Q, g p ∂μ₂) := by rw [hswap]
      _ = ∫ p in Q, (f p + g p) ∂μ₂ := (integral_add hf_int hg_int).symm
      _ = ∫ _ in Q, (1 : ℂ) ∂μ₂ := integral_congr_ae hadd_ae
      _ = (μ₂.real Q : ℂ) := by simp [Complex.real_smul]
      _ = (((b - a) ^ 2 : ℝ) : ℂ) := by
          congr 1
          simp only [Measure.real, μ₂, Q, Measure.prod_prod, Real.volume_Ioo,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 hab), sq]
  calc ∫ p in Q, f p ∂μ₂
      = (2 : ℂ)⁻¹ * ((∫ p in Q, f p ∂μ₂) + (∫ p in Q, f p ∂μ₂)) := by ring
    _ = (2 : ℂ)⁻¹ * (((b - a) ^ 2 : ℝ) : ℂ) := by rw [hsum]

private theorem setIntegral_kernel_of_square {S : Set (ℝ × ℝ)} {a b : ℝ}
    (hS : MeasurableSet S) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hsub : Set.Icc a b ×ˢ Set.Icc a b ⊆ S)
    (hzero : ∀ p ∈ S, p ∉ Set.Icc a b ×ˢ Set.Icc a b → kernel p = 0) :
    ∫ p in S, kernel p ∂((volume : Measure ℝ).prod volume) =
      (2 : ℂ)⁻¹ * (((b - a) ^ 2 : ℝ) : ℂ) := by
  let μ₂ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  have h1 : ∫ p in S, kernel p ∂μ₂ =
      ∫ p in Set.Icc a b ×ˢ Set.Icc a b, kernel p ∂μ₂ :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hS.nullMeasurableSet hsub
      (.of_forall fun p hp ↦ hzero p hp.1 hp.2)
  have h2 : ∫ p in Set.Icc a b ×ˢ Set.Icc a b, kernel p ∂μ₂ =
      ∫ p in Set.Ioo a b ×ˢ Set.Ioo a b, kernel p ∂μ₂ :=
    setIntegral_congr_set prod_Ioo_ae_eq_prod_Icc.symm
  have h3 : ∫ p in Set.Ioo a b ×ˢ Set.Ioo a b, kernel p ∂μ₂ =
      ∫ p in Set.Ioo a b ×ˢ Set.Ioo a b, (if p.2 < p.1 then (1 : ℂ) else 0) ∂μ₂ := by
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp ↦ ?_
    rw [kernel_def]
    have h0 : 0 < p.2 := ha.trans_lt hp.2.1
    have h1' : p.1 < 1 := hp.1.2.trans_le hb
    simp [h0, h1']
  rw [h1, h2, h3]
  exact setIntegral_lower_triangle_Ioo hab

private theorem closedBall_diag_eq_prod_Icc (x r : ℝ) :
    closedBall (x, x) r = Set.Icc (x - r) (x + r) ×ˢ Set.Icc (x - r) (x + r) := by
  ext ⟨u, v⟩
  simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le,
    Set.mem_prod, Set.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem prod_volume_real_closedBall_diag (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ((volume : Measure ℝ).prod volume).real (closedBall (x, x) r) = 4 * r ^ 2 := by
  rw [closedBall_diag_eq_prod_Icc, Measure.real, Measure.prod_prod, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  ring

private theorem radius_le_of_closedBall_diag_subset {x r ε : ℝ} (hr : 0 < r)
    (hsub : closedBall (x, x) r ⊆ closedBall (x, x) ε) : r ≤ ε := by
  have hmem : (x + r, x + r) ∈ closedBall (x, x) r := by
    rw [closedBall_diag_eq_prod_Icc]
    exact ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩
  have hmem' := hsub hmem
  rw [closedBall_diag_eq_prod_Icc] at hmem'
  linarith [hmem'.1.2]

private theorem setAverage_kernel_closedBall_diag (x : ℝ) :
    ∃ ε > 0, ∀ r : ℝ, 0 < r → r ≤ ε →
      ⨍ p in closedBall (x, x) r, kernel p ∂((volume : Measure ℝ).prod volume) =
        diag x := by
  let μ₂ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  have havg_eq (r : ℝ) (hr : 0 < r) :
      ⨍ p in closedBall (x, x) r, kernel p ∂μ₂ =
        (((4 * r ^ 2 : ℝ) : ℂ)⁻¹) * ∫ p in closedBall (x, x) r, kernel p ∂μ₂ := by
    rw [setAverage_eq, prod_volume_real_closedBall_diag x hr, Complex.real_smul, Complex.ofReal_inv]
  by_cases h01 : 0 < x ∧ x < 1
  · refine ⟨min x (1 - x) / 2, by positivity [sub_pos.2 h01.2, h01.1], fun r hr hrε ↦ ?_⟩
    have hr1 : r < x := by linarith [min_le_left x (1 - x)]
    have hr2 : r < 1 - x := by linarith [min_le_right x (1 - x)]
    rw [havg_eq r hr, closedBall_diag_eq_prod_Icc,
      setIntegral_kernel_of_square (measurableSet_Icc.prod measurableSet_Icc)
        (by linarith) (by linarith) (by linarith) Subset.rfl
        (fun p hp hnot ↦ (hnot hp).elim),
      diag_def, ite_eq_left h01]
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    push_cast
    field_simp [hr0]
    ring
  · by_cases hx0 : x = 0
    · subst hx0
      refine ⟨1 / 2, by norm_num, fun r hr hrε ↦ ?_⟩
      have hsub : Set.Icc 0 r ×ˢ Set.Icc 0 r ⊆ closedBall ((0 : ℝ), (0 : ℝ)) r := by
        rw [closedBall_diag_eq_prod_Icc]
        exact Set.prod_mono (Set.Icc_subset_Icc (by linarith) (by linarith))
          (Set.Icc_subset_Icc (by linarith) (by linarith))
      have hzero : ∀ p ∈ closedBall ((0 : ℝ), (0 : ℝ)) r,
          p ∉ Set.Icc 0 r ×ˢ Set.Icc 0 r → kernel p = 0 := by
        intro p hp hnot
        rw [closedBall_diag_eq_prod_Icc] at hp
        rw [kernel_def, ite_eq_right]
        rintro ⟨h20, h21, _⟩
        exact hnot ⟨⟨by linarith, by linarith [hp.1.2]⟩, ⟨h20.le, by linarith [hp.2.2]⟩⟩
      rw [havg_eq r hr,
        setIntegral_kernel_of_square measurableSet_closedBall
          le_rfl hr.le (by linarith) hsub hzero,
        diag_def, ite_eq_right h01, ite_eq_left (Or.inl rfl)]
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      push_cast
      field_simp [hr0]
      ring
    · by_cases hx1 : x = 1
      · subst hx1
        refine ⟨1 / 2, by norm_num, fun r hr hrε ↦ ?_⟩
        have hsub : Set.Icc (1 - r) 1 ×ˢ Set.Icc (1 - r) 1 ⊆
            closedBall ((1 : ℝ), (1 : ℝ)) r := by
          rw [closedBall_diag_eq_prod_Icc]
          exact Set.prod_mono (Set.Icc_subset_Icc le_rfl (by linarith))
            (Set.Icc_subset_Icc le_rfl (by linarith))
        have hzero : ∀ p ∈ closedBall ((1 : ℝ), (1 : ℝ)) r,
            p ∉ Set.Icc (1 - r) 1 ×ˢ Set.Icc (1 - r) 1 → kernel p = 0 := by
          intro p hp hnot
          rw [closedBall_diag_eq_prod_Icc] at hp
          rw [kernel_def, ite_eq_right]
          rintro ⟨_, h21, h11⟩
          exact hnot ⟨⟨hp.1.1, h11.le⟩, ⟨hp.2.1, by linarith⟩⟩
        rw [havg_eq r hr,
          setIntegral_kernel_of_square measurableSet_closedBall
            (by linarith) (by linarith) le_rfl hsub hzero,
          diag_def, ite_eq_right h01, ite_eq_left (Or.inr rfl)]
        have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
        push_cast
        field_simp [hr0]
        ring
      · have h_out : x < 0 ∨ 1 < x := by
          rcases lt_or_gt_of_ne hx0 with hlt | hgt
          · exact Or.inl hlt
          · rcases lt_or_gt_of_ne hx1 with hlt1 | hgt1
            · exact (h01 ⟨hgt, hlt1⟩).elim
            · exact Or.inr hgt1
        rcases h_out with hxneg | hxgt
        · refine ⟨(-x) / 2, by linarith, fun r hr hrε ↦ ?_⟩
          have hzero : ∀ p ∈ closedBall (x, x) r, kernel p = 0 := fun p hp ↦ by
            rw [closedBall_diag_eq_prod_Icc] at hp
            rw [kernel_def, ite_eq_right]
            rintro ⟨h20, _, _⟩
            linarith [hp.2.2]
          rw [havg_eq r hr, setIntegral_eq_zero_of_forall_eq_zero hzero, mul_zero,
            diag_def, ite_eq_right h01, ite_eq_right (by simp [hx0, hx1])]
        · refine ⟨(x - 1) / 2, by linarith, fun r hr hrε ↦ ?_⟩
          have hzero : ∀ p ∈ closedBall (x, x) r, kernel p = 0 := fun p hp ↦ by
            rw [closedBall_diag_eq_prod_Icc] at hp
            rw [kernel_def, ite_eq_right]
            rintro ⟨_, _, h11⟩
            linarith [hp.1.1]
          rw [havg_eq r hr, setIntegral_eq_zero_of_forall_eq_zero hzero, mul_zero,
            diag_def, ite_eq_right h01, ite_eq_right (by simp [hx0, hx1])]

/-- Along the Besicovitch Vitali family at every diagonal point $(x, x) \in \mathbb{R}^2$, the set
averages of `MeasureTheory.UnitVolterra.kernel` converge to `MeasureTheory.UnitVolterra.diag x`.
-/
theorem tendsto_setAverage_kernel_diag (x : ℝ) :
    Filter.Tendsto
      (fun a ↦ ⨍ p in a, kernel p ∂((volume : Measure ℝ).prod volume))
      ((Besicovitch.vitaliFamily ((volume : Measure ℝ).prod volume)).filterAt (x, x))
      (𝓝 (diag x)) := by
  obtain ⟨ε, hε, hval⟩ := setAverage_kernel_closedBall_diag x
  refine tendsto_const_nhds.congr' ?_
  change ∀ᶠ a in (Besicovitch.vitaliFamily ((volume : Measure ℝ).prod volume)).filterAt (x, x),
    diag x = ⨍ p in a, kernel p ∂((volume : Measure ℝ).prod volume)
  rw [VitaliFamily.eventually_filterAt_iff]
  refine ⟨ε, hε, fun a ha hsub ↦ ?_⟩
  rcases ha with ⟨r, hr, rfl⟩
  exact (hval r hr (radius_le_of_closedBall_diag_subset hr hsub)).symm

/-- `MeasureTheory.UnitVolterra.diag` agrees almost everywhere with the indicator of $(0, 1)$
scaled by $1/2$. -/
theorem diag_ae_eq :
    diag =ᵐ[volume] ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (2 : ℂ)⁻¹)) := by
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 ∧ x ≠ 1 := by
    have h0 : ({0, 1} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
      rw [mem_ae_iff, compl_compl]
      exact (Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume
    filter_upwards [h0] with x hx
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hx
  filter_upwards [hne] with x ⟨hx0, hx1⟩
  by_cases hmem : 0 < x ∧ x < 1
  · rw [diag_def, ite_eq_left hmem, Set.indicator_of_mem hmem]
  · rw [diag_def, ite_eq_right hmem, ite_eq_right (by simp [hx0, hx1]),
      Set.indicator_of_notMem hmem]

/-- `MeasureTheory.UnitVolterra.diag` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_diag : Integrable diag volume :=
  ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator
    measurableSet_Ioo).congr diag_ae_eq.symm

/-- The Lebesgue integral of `MeasureTheory.UnitVolterra.diag` over $\mathbb{R}$ equals $1/2$. -/
@[simp]
theorem integral_diag : ∫ x, diag x ∂volume = (2 : ℂ)⁻¹ := by
  rw [integral_congr_ae diag_ae_eq, integral_indicator measurableSet_Ioo,
    setIntegral_const, Measure.real, Real.volume_Ioo]
  norm_num

end DiagonalSmoothening

/-! ### Orthonormal cosine/sine singular vectors and non-trace-class proof -/

section SingularVectorsAndNonTraceClass

/-- Singular frequencies $\omega_n = (n + \frac{1}{2})\pi$ of the Volterra operator on
$L^2(\mathbb{R})$. -/
def freq (n : ℕ) : ℝ := ((n : ℝ) + 1 / 2) * Real.pi

/-- Definitional characterization of `MeasureTheory.UnitVolterra.freq`. -/
theorem freq_def (n : ℕ) : freq n = ((n : ℝ) + 1 / 2) * Real.pi := by rfl

/-- Every Volterra singular frequency `MeasureTheory.UnitVolterra.freq n` is strictly positive. -/
theorem freq_pos (n : ℕ) : 0 < freq n := by
  rw [freq_def]
  positivity

/-- The indicator cosine function $x \mapsto \mathbf{1}_{(0, 1)}(x) \sqrt{2}\cos(\omega_n x)$
belongs to $L^2(\mathbb{R}, \mathrm{volume}; \mathbb{C})$. -/
theorem memLp_cos (n : ℕ) :
    MemLp ((Set.Ioo (0 : ℝ) 1).indicator
      (fun x ↦ ((√2 * Real.cos (freq n * x) : ℝ) : ℂ))) 2 volume := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
  have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  refine MemLp.of_bound (by fun_prop) √2 (.of_forall fun x ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)

/-- The $n$-th right singular vector of `MeasureTheory.UnitVolterra.op` in
$L^2(\mathbb{R}, \mathrm{volume}; \mathbb{C})$, represented by
$\mathbf{1}_{(0, 1)}(x) \sqrt{2} \cos(\omega_n x)$. -/
def cosVec (n : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_cos n).toLp
    ((Set.Ioo (0 : ℝ) 1).indicator (fun x ↦ ((√2 * Real.cos (freq n * x) : ℝ) : ℂ)))

/-- Definitional characterization of `MeasureTheory.UnitVolterra.cosVec`. -/
theorem cosVec_def (n : ℕ) :
    cosVec n = (memLp_cos n).toLp
      ((Set.Ioo (0 : ℝ) 1).indicator
        (fun x ↦ ((√2 * Real.cos (freq n * x) : ℝ) : ℂ))) := by rfl

/-- `MeasureTheory.UnitVolterra.cosVec n` agrees almost everywhere with
$\mathbf{1}_{(0, 1)}(x) \sqrt{2}\cos(\omega_n x)$. -/
theorem coeFn_cosVec (n : ℕ) :
    cosVec n =ᵐ[volume]
      (Set.Ioo (0 : ℝ) 1).indicator
        (fun x ↦ ((√2 * Real.cos (freq n * x) : ℝ) : ℂ)) := by
  rw [cosVec_def]
  exact (memLp_cos n).coeFn_toLp

/-- The indicator sine function $x \mapsto \mathbf{1}_{(0, 1)}(x) \sqrt{2}\sin(\omega_n x)$
belongs to $L^2(\mathbb{R}, \mathrm{volume}; \mathbb{C})$. -/
theorem memLp_sin (n : ℕ) :
    MemLp ((Set.Ioo (0 : ℝ) 1).indicator
      (fun x ↦ ((√2 * Real.sin (freq n * x) : ℝ) : ℂ))) 2 volume := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
  have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  refine MemLp.of_bound (by fun_prop) √2 (.of_forall fun x ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)

/-- The $n$-th left singular vector of `MeasureTheory.UnitVolterra.op` in
$L^2(\mathbb{R}, \mathrm{volume}; \mathbb{C})$, represented by
$\mathbf{1}_{(0, 1)}(x) \sqrt{2} \sin(\omega_n x)$. -/
def sinVec (n : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_sin n).toLp
    ((Set.Ioo (0 : ℝ) 1).indicator (fun x ↦ ((√2 * Real.sin (freq n * x) : ℝ) : ℂ)))

/-- Definitional characterization of `MeasureTheory.UnitVolterra.sinVec`. -/
theorem sinVec_def (n : ℕ) :
    sinVec n = (memLp_sin n).toLp
      ((Set.Ioo (0 : ℝ) 1).indicator
        (fun x ↦ ((√2 * Real.sin (freq n * x) : ℝ) : ℂ))) := by rfl

/-- `MeasureTheory.UnitVolterra.sinVec n` agrees almost everywhere with
$\mathbf{1}_{(0, 1)}(x) \sqrt{2}\sin(\omega_n x)$. -/
theorem coeFn_sinVec (n : ℕ) :
    sinVec n =ᵐ[volume]
      (Set.Ioo (0 : ℝ) 1).indicator
        (fun x ↦ ((√2 * Real.sin (freq n * x) : ℝ) : ℂ)) := by
  rw [sinVec_def]
  exact (memLp_sin n).coeFn_toLp

private theorem integral_cos_int_mul_pi (k : ℤ) :
    ∫ x in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * x) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [ite_eq_right hk]
    have hc : (k : ℝ) * Real.pi ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.2 hk) Real.pi_ne_zero
    have hmul := intervalIntegral.mul_integral_comp_mul_left (f := Real.cos)
      (a := (0 : ℝ)) (b := 1) ((k : ℝ) * Real.pi)
    rw [mul_zero, mul_one, integral_cos, Real.sin_int_mul_pi, Real.sin_zero, sub_self] at hmul
    exact (mul_eq_zero.1 hmul).resolve_left hc

private theorem inner_indicator_real_Ioo {u v : Lp ℂ 2 (volume : Measure ℝ)} {f g : ℝ → ℝ}
    (hu : u =ᵐ[volume] (Set.Ioo (0 : ℝ) 1).indicator (fun x ↦ (f x : ℂ)))
    (hv : v =ᵐ[volume] (Set.Ioo (0 : ℝ) 1).indicator (fun x ↦ (g x : ℂ))) :
    ⟪u, v⟫_ℂ = ((∫ x in (0 : ℝ)..1, f x * g x : ℝ) : ℂ) := by
  rw [L2.inner_def]
  have hae : (fun x ↦ ⟪u x, v x⟫_ℂ) =ᵐ[volume]
      (Set.Ioo (0 : ℝ) 1).indicator (fun x ↦ ((f x * g x : ℝ) : ℂ)) := by
    filter_upwards [hu, hv] with x hxu hxv
    rw [hxu, hxv]
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · simp [Set.indicator_of_mem hx, Complex.conj_ofReal, mul_comm]
    · simp [Set.indicator_of_notMem hx]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_ofReal]

/-- The cosine singular vectors `MeasureTheory.UnitVolterra.cosVec` form an orthonormal family in
$L^2(\mathbb{R}, \mathrm{volume}; \mathbb{C})$. -/
theorem orthonormal_cosVec : Orthonormal ℂ cosVec := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [inner_indicator_real_Ioo (coeFn_cosVec m) (coeFn_cosVec n)]
  have hrew : (fun x : ℝ ↦ (√2 * Real.cos (freq m * x)) *
        (√2 * Real.cos (freq n * x))) =
      fun x : ℝ ↦ Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi * x) +
        Real.cos ((((m + n + 1 : ℕ) : ℤ) : ℝ) * Real.pi * x) := by
    ext x
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    have hdiff : freq m * x - freq n * x =
        ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi * x) := by
      simp [freq_def]; ring
    have hadd : freq m * x + freq n * x =
        (((m + n + 1 : ℕ) : ℤ) : ℝ) * Real.pi * x := by
      simp [freq_def]; ring
    calc (√2 * Real.cos (freq m * x)) * (√2 * Real.cos (freq n * x))
        = (√2 * √2) * (Real.cos (freq m * x) * Real.cos (freq n * x)) := by ring
      _ = 2 * (Real.cos (freq m * x) * Real.cos (freq n * x)) := by rw [hsq]
      _ = Real.cos (freq m * x - freq n * x) +
            Real.cos (freq m * x + freq n * x) := by
            rw [Real.cos_sub, Real.cos_add]; ring
      _ = Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi * x) +
            Real.cos ((((m + n + 1 : ℕ) : ℤ) : ℝ) * Real.pi * x) := by
            rw [hdiff, hadd]
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi * x)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos ((((m + n + 1 : ℕ) : ℤ) : ℝ) * Real.pi * x)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [hrew, intervalIntegral.integral_add hint1 hint2,
    integral_cos_int_mul_pi ((m : ℤ) - (n : ℤ)),
    integral_cos_int_mul_pi ((m + n + 1 : ℕ) : ℤ)]
  have hne : ((m + n + 1 : ℕ) : ℤ) ≠ 0 := by omega
  rw [ite_eq_right hne, add_zero]
  by_cases hmn : m = n
  · subst hmn; simp
  · have hsub : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
    simp [hmn, hsub]

/-- The sine singular vectors `MeasureTheory.UnitVolterra.sinVec` form an orthonormal family in
$L^2(\mathbb{R}, \mathrm{volume}; \mathbb{C})$. -/
theorem orthonormal_sinVec : Orthonormal ℂ sinVec := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [inner_indicator_real_Ioo (coeFn_sinVec m) (coeFn_sinVec n)]
  have hrew : (fun x : ℝ ↦ (√2 * Real.sin (freq m * x)) *
        (√2 * Real.sin (freq n * x))) =
      fun x : ℝ ↦ Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi * x) -
        Real.cos ((((m + n + 1 : ℕ) : ℤ) : ℝ) * Real.pi * x) := by
    ext x
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    have hdiff : freq m * x - freq n * x =
        ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi * x) := by
      simp [freq_def]; ring
    have hadd : freq m * x + freq n * x =
        (((m + n + 1 : ℕ) : ℤ) : ℝ) * Real.pi * x := by
      simp [freq_def]; ring
    calc (√2 * Real.sin (freq m * x)) * (√2 * Real.sin (freq n * x))
        = (√2 * √2) * (Real.sin (freq m * x) * Real.sin (freq n * x)) := by ring
      _ = 2 * (Real.sin (freq m * x) * Real.sin (freq n * x)) := by rw [hsq]
      _ = Real.cos (freq m * x - freq n * x) -
            Real.cos (freq m * x + freq n * x) := by
            rw [Real.cos_sub, Real.cos_add]; ring
      _ = Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi * x) -
            Real.cos ((((m + n + 1 : ℕ) : ℤ) : ℝ) * Real.pi * x) := by
            rw [hdiff, hadd]
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * Real.pi * x)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos ((((m + n + 1 : ℕ) : ℤ) : ℝ) * Real.pi * x)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [hrew, intervalIntegral.integral_sub hint1 hint2,
    integral_cos_int_mul_pi ((m : ℤ) - (n : ℤ)),
    integral_cos_int_mul_pi ((m + n + 1 : ℕ) : ℤ)]
  have hne : ((m + n + 1 : ℕ) : ℤ) ≠ 0 := by omega
  rw [ite_eq_right hne, sub_zero]
  by_cases hmn : m = n
  · subst hmn; simp
  · have hsub : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
    simp [hmn, hsub]

/-- Action of `MeasureTheory.UnitVolterra.op` on the $n$-th cosine singular vector:
$V e_n = \omega_n^{-1} f_n$. -/
@[simp]
theorem op_cosVec (n : ℕ) :
    op (cosVec n) = ((freq n)⁻¹ : ℂ) • sinVec n := by
  rw [op_def, hilbertSchmidtIntegralCLM_eq_iff]
  filter_upwards [Measure.ae_ae_of_ae_prod coeFn_kernelLp,
    Lp.coeFn_smul ((freq n)⁻¹ : ℂ) (sinVec n),
    coeFn_sinVec n] with x hxK hsmul hsin
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hsin]
  have hint_ae : ∫ y, kernelLp (x, y) * cosVec n y ∂volume =
      ∫ y, kernel (x, y) *
        (Set.Ioo (0 : ℝ) 1).indicator
          (fun y ↦ ((√2 * Real.cos (freq n * y) : ℝ) : ℂ)) y ∂volume :=
    integral_congr_ae ((hxK.and (coeFn_cosVec n)).mono fun y ⟨h1, h2⟩ ↦ by
      dsimp only
      rw [h1, h2])
  rw [hint_ae]
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx]
    have hfun : (fun y : ℝ ↦ kernel (x, y) *
        (Set.Ioo (0 : ℝ) 1).indicator
          (fun y ↦ ((√2 * Real.cos (freq n * y) : ℝ) : ℂ)) y) =
        (Set.Ioo (0 : ℝ) x).indicator
          (fun y ↦ ((√2 * Real.cos (freq n * y) : ℝ) : ℂ)) := by
      ext y
      by_cases hy : y ∈ Set.Ioo (0 : ℝ) x
      · have hy1 : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hx.2⟩
        rw [kernel_def, ite_eq_left ⟨hy.1, hy.2, hx.2⟩, one_mul,
          Set.indicator_of_mem hy1, Set.indicator_of_mem hy]
      · rw [kernel_def, ite_eq_right (fun h ↦ hy ⟨h.1, h.2.1⟩), zero_mul,
          Set.indicator_of_notMem hy]
    rw [hfun, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_const_mul]
    have hcos : ∫ y in (0 : ℝ)..x, Real.cos (freq n * y) =
        (freq n)⁻¹ * Real.sin (freq n * x) := by
      have hω : freq n ≠ 0 := (freq_pos n).ne'
      have hmul := intervalIntegral.mul_integral_comp_mul_left (f := Real.cos)
        (a := (0 : ℝ)) (b := x) (freq n)
      rw [mul_zero, integral_cos, Real.sin_zero, sub_zero] at hmul
      calc ∫ y in (0 : ℝ)..x, Real.cos (freq n * y)
          = (freq n)⁻¹ *
              (freq n * ∫ y in (0 : ℝ)..x, Real.cos (freq n * y)) := by
              field_simp [hω]
        _ = (freq n)⁻¹ * Real.sin (freq n * x) := by rw [hmul]
    rw [hcos]
    push_cast
    ring
  · rw [Set.indicator_of_notMem hx, mul_zero]
    refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
    have hnot : ¬ (0 < y ∧ y < x ∧ x < 1) := by
      rintro ⟨h0, hlt, h1⟩
      exact hx ⟨h0.trans hlt, h1⟩
    dsimp only [Pi.zero_apply]
    rw [kernel_def, ite_eq_right hnot, zero_mul]

/-- Singular-value matrix entry $\langle f_n, V e_n \rangle = \omega_n^{-1}$. -/
theorem inner_sinVec_op_cosVec (n : ℕ) :
    ⟪sinVec n, op (cosVec n)⟫_ℂ = ((freq n)⁻¹ : ℂ) := by
  rw [op_cosVec, inner_smul_right,
    (orthonormal_iff_ite.1 orthonormal_sinVec) n n, ite_eq_left rfl, mul_one]

private theorem summable_norm_sq_apply_of_orthonormal
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {S : E →L[ℂ] F} (hS : S.IsHilbertSchmidt)
    {v : ℕ → E} (hv : Orthonormal ℂ v) :
    Summable fun n : ℕ ↦ ‖S (v n)‖ ^ 2 := by
  have hv_inj : Function.Injective v := hv.linearIndependent.injective
  have hrange : Orthonormal ℂ ((↑) : Set.range v → E) :=
    ⟨by rintro ⟨_, n, rfl⟩; exact hv.1 n,
      by
        rintro ⟨_, m, rfl⟩ ⟨_, n, rfl⟩ hne
        exact hv.2 fun hmn ↦ hne (Subtype.ext (congrArg v hmn))⟩
  obtain ⟨B, b, hB_sub, hb_coe⟩ := hrange.exists_hilbertBasis_extension
  let emb : ℕ → B := fun n ↦ ⟨v n, hB_sub ⟨n, rfl⟩⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ hv_inj (congrArg Subtype.val h)
  have hsum_B : Summable fun β : B ↦ ‖S (b β)‖ ^ 2 := hS.summable_norm_sq_apply b
  refine (hsum_B.comp_injective hemb_inj).congr fun n ↦ ?_
  change ‖S (b (emb n))‖ ^ 2 = ‖S (v n)‖ ^ 2
  rw [hb_coe]

/-- `MeasureTheory.UnitVolterra.op` is not a trace-class operator on
$L^2(\mathbb{R}, \mathrm{volume}; \mathbb{C})$. -/
theorem op_notMem_traceClass :
    op ∉
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (Lp ℂ 2 (volume : Measure ℝ)) (Lp ℂ 2 (volume : Measure ℝ))).finiteSubmodule := by
  intro htrace
  obtain ⟨S₁, S₂, hS₁, hS₂, hfac, -, -, -⟩ :=
    ContinuousLinearMap.exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass htrace
  have h1 : Summable fun n : ℕ ↦ ‖S₁ (cosVec n)‖ ^ 2 :=
    summable_norm_sq_apply_of_orthonormal hS₁ orthonormal_cosVec
  have h2 : Summable fun n : ℕ ↦ ‖S₂ (sinVec n)‖ ^ 2 :=
    summable_norm_sq_apply_of_orthonormal hS₂ orthonormal_sinVec
  have hfreq_sum : Summable fun n : ℕ ↦ (freq n)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun n ↦ inv_nonneg.2 (freq_pos n).le) (fun n ↦ ?_)
      ((h2.add h1).div_const 2)
    have hnorm_eq : (freq n)⁻¹ = ‖⟪S₂ (sinVec n), S₁ (cosVec n)⟫_ℂ‖ := by
      have hinner :
          ⟪S₂ (sinVec n), S₁ (cosVec n)⟫_ℂ = ((freq n)⁻¹ : ℂ) := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
          ← hfac, inner_sinVec_op_cosVec]
      rw [hinner, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (freq_pos n).le]
    rw [hnorm_eq]
    calc ‖⟪S₂ (sinVec n), S₁ (cosVec n)⟫_ℂ‖
        ≤ ‖S₂ (sinVec n)‖ * ‖S₁ (cosVec n)‖ := norm_inner_le_norm _ _
      _ ≤ (‖S₂ (sinVec n)‖ ^ 2 + ‖S₁ (cosVec n)‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖S₂ (sinVec n)‖ - ‖S₁ (cosVec n)‖)]
  have hharm : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      (hfreq_sum.mul_left Real.pi)
    have hmul : Real.pi * (freq n)⁻¹ = ((n : ℝ) + 1 / 2)⁻¹ := by
      rw [freq_def]
      field_simp [Real.pi_ne_zero]
    rw [hmul, one_div]
    refine inv_anti₀ (by positivity) ?_
    push_cast
    linarith
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 hharm)

end SingularVectorsAndNonTraceClass

end MeasureTheory.UnitVolterra
