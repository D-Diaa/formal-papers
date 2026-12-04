module

public import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass

import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_6.StrongConvergence

/-!
# Strong Convergence in Schatten Gauges and Orthonormal Summability

This module builds on the Schatten-ideal Banach carrier theory in
`PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_6.StrongConvergence` to provide:

1. **Strong operator topology (SOT) continuity in raw Schatten gauges $\mathcal{S}_p$
   ($1 \le p < \infty$):** filter and sequence forms of left-composition continuity
   $\|(A_i - A_0) \circ T\|_{\mathcal{S}_p} \to 0$, fixed left-multiplier continuity, and joint
   SOT–$\mathcal{S}_p$ composition continuity $\|A_i \circ T_i - A_0 \circ T_0\|_{\mathcal{S}_p}
   \to 0$.
2. **Trace-class ($p = 1$), canonical trace, and Hilbert–Schmidt ($p = 2$) specializations:**
   filter-form SOT left-composition continuity in nuclear gauge, rectangular canonical trace
   continuity $\mathrm{tr}(A_i \circ T) \to \mathrm{tr}(A_0 \circ T)$, continuity of composed
   traces and Hilbert–Schmidt embeddings under nuclear convergence, and SOT continuity in
   `TauCeti.HilbertSchmidtOp`.
3. **Orthonormal-family diagonal summability criterion:** square-summability of column norms along
   any orthonormal family for Hilbert–Schmidt operators, sharp $\ell^1$ summability
   $\sum_i |\langle f_i, T e_i \rangle| \le \|T\|_1$ for trace-class operators and arbitrary
   orthonormal families $(e_i), (f_i)$, and the contrapositive non-trace-class criterion.

## Main declarations

- `ContinuousLinearMap.tendsto_gauge_schatten_comp_left_of_bounded_tendsto_apply`,
  `ContinuousLinearMap.tendsto_gauge_schatten_comp_left_of_tendsto_apply`,
  `ContinuousLinearMap.tendsto_gauge_schatten_comp_left_const`,
  `ContinuousLinearMap.tendsto_gauge_schatten_comp_of_bounded_tendsto_apply`,
  `ContinuousLinearMap.tendsto_gauge_schatten_comp_of_tendsto_apply`:
  strong operator topology left-composition and joint continuity in raw $\mathcal{S}_p$ gauges.
- `ContinuousLinearMap.tendsto_nuclearENorm_comp_left_of_bounded_tendsto_apply`,
  `ContinuousLinearMap.tendsto_nuclearENorm_comp_left_const`,
  `ContinuousLinearMap.tendsto_operatorTrace_comp_left_of_bounded_tendsto_apply`,
  `ContinuousLinearMap.tendsto_operatorTrace_comp_left_of_tendsto_apply`,
  `ContinuousLinearMap.tendsto_operatorTrace_comp_of_tendsto_nuclearENorm`,
  `ContinuousLinearMap.tendsto_hilbertSchmidtNorm_comp_left_of_tendsto_nuclearENorm`,
  `ContinuousLinearMap.tendsto_hilbertSchmidtOp_comp_left_of_bounded_tendsto_apply`,
  `ContinuousLinearMap.tendsto_hilbertSchmidtOp_comp_left_of_tendsto_apply`,
  `ContinuousLinearMap.tendsto_hilbertSchmidtNorm_comp_left_of_bounded_tendsto_apply`,
  `ContinuousLinearMap.tendsto_hilbertSchmidtOp_of_tendsto_nuclearENorm`:
  trace-class, canonical trace, and Hilbert–Schmidt convergence theorems.
- `ContinuousLinearMap.summable_norm_apply_sq_of_orthonormal`,
  `ContinuousLinearMap.tsum_norm_apply_sq_le_hilbertSchmidtNorm_sq_of_orthonormal`,
  `ContinuousLinearMap.summable_norm_inner_apply_of_orthonormal_of_mem_traceClass`,
  `ContinuousLinearMap.tsum_norm_inner_apply_le_nuclearENorm_of_orthonormal`,
  `ContinuousLinearMap.notMem_traceClass_of_not_summable_orthonormal`:
  orthonormal-family summability bounds for Hilbert–Schmidt and trace-class operators.
-/

public section

open Filter Finset Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace

/-! ### SOT left-composition and joint continuity in raw Schatten gauges -/

namespace ContinuousLinearMap

section SchattenStrongConvergenceRoot

open TauCeti

private lemma tendsto_toReal_zero {ι : Type*} {l : Filter ι} {f : ι → ℝ≥0∞}
    (hf : Tendsto f l (𝓝 0)) : Tendsto (fun i ↦ (f i).toReal) l (𝓝 0) := by
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hf

section SchattenStrongConvergence

universe u v w z

variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {G : Type z} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- **Strong operator topology left-composition continuity in $\mathcal{S}_p$ (filter form).**
If $A_i : F \to_L G$ is eventually norm-bounded along a filter $l$ and converges strongly to $A_0$,
then for every $T \in \mathcal{S}_p(E, F)$ ($1 \le p < \infty$),
$\|(A_i - A_0) \circ T\|_{\mathcal{S}_p} \to 0$. -/
theorem tendsto_gauge_schatten_comp_left_of_bounded_tendsto_apply
    {ι : Type*} {l : Filter ι} {p : ℝ} {hp : 1 ≤ p}
    {A : ι → F →L[𝕜] G} {A₀ : F →L[𝕜] G} {T : E →L[𝕜] F}
    (hT : T ∈ ((OperatorIdealFamily.schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).finiteSubmodule)
    (hbdd : ∃ C : ℝ, ∀ᶠ i in l, ‖A i‖ ≤ C)
    (hstrong : ∀ y : F, Tendsto (fun i ↦ A i y) l (𝓝 (A₀ y))) :
    Tendsto (fun i ↦ (OperatorIdealFamily.schatten.{u, v, z} 𝕜 p hp).gauge ((A i - A₀) ∘L T))
      l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbdd
  let Tc : ((OperatorIdealFamily.schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).Carrier := ⟨T, hT⟩
  have hcar := OperatorIdealFamily.tendsto_schattenCompLeftCLM_of_eventually_norm_le hp hstrong hC
    Tc
  have hnorm : Tendsto (fun i ↦ ENNReal.ofReal
      ‖OperatorIdealFamily.schattenCompLeftCLM p hp (A i) Tc -
        OperatorIdealFamily.schattenCompLeftCLM p hp A₀ Tc‖) l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_iff_norm_sub_tendsto_zero.1 hcar)
  refine hnorm.congr fun i ↦ ?_
  set D := OperatorIdealFamily.schattenCompLeftCLM p hp (A i) Tc -
    OperatorIdealFamily.schattenCompLeftCLM p hp A₀ Tc
  have hD_coe : D.toContinuousLinearMap = (A i - A₀) ∘L T := by
    rw [OperatorGauge.Carrier.toContinuousLinearMap_sub,
      OperatorIdealFamily.toContinuousLinearMap_schattenCompLeftCLM,
      OperatorIdealFamily.toContinuousLinearMap_schattenCompLeftCLM,
      ContinuousLinearMap.sub_comp]
  have hD_fin : (OperatorIdealFamily.schatten.{u, v, z} 𝕜 p hp).gauge ((A i - A₀) ∘L T) ≠ ∞ := by
    have hmem := D.mem_finiteSubmodule
    rw [OperatorGauge.mem_finiteSubmodule, OperatorIdealFamily.operatorGauge_apply, hD_coe] at hmem
    exact hmem.ne
  rw [OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply, hD_coe,
    ENNReal.ofReal_toReal hD_fin]

/-- **Strong operator topology left-composition continuity in $\mathcal{S}_p$ (sequence form).**
If $A_n : F \to_L G$ converges strongly to $A_0$ as $n \to \infty$ and $T \in \mathcal{S}_p(E, F)$
($1 \le p < \infty$), then $\|(A_n - A_0) \circ T\|_{\mathcal{S}_p} \to 0$. -/
theorem tendsto_gauge_schatten_comp_left_of_tendsto_apply {p : ℝ} {hp : 1 ≤ p}
    {A : ℕ → F →L[𝕜] G} {A₀ : F →L[𝕜] G} {T : E →L[𝕜] F}
    (hT : T ∈ ((OperatorIdealFamily.schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).finiteSubmodule)
    (hstrong : ∀ y : F, Tendsto (fun n ↦ A n y) atTop (𝓝 (A₀ y))) :
    Tendsto (fun n ↦ (OperatorIdealFamily.schatten.{u, v, z} 𝕜 p hp).gauge ((A n - A₀) ∘L T))
      atTop (𝓝 0) :=
  let ⟨C, hC⟩ := exists_norm_le_of_tendsto_pointwise hstrong
  tendsto_gauge_schatten_comp_left_of_bounded_tendsto_apply hT ⟨C, Eventually.of_forall hC⟩ hstrong

/-- **Fixed left-multiplier continuity in $\mathcal{S}_p$.** If $B : F \to_L G$ is bounded and
$\|T_i - T_0\|_{\mathcal{S}_p} \to 0$, then $\|B \circ T_i - B \circ T_0\|_{\mathcal{S}_p} \to 0$.
-/
theorem tendsto_gauge_schatten_comp_left_const {ι : Type*} {l : Filter ι} {p : ℝ} {hp : 1 ≤ p}
    (B : F →L[𝕜] G) {T : ι → E →L[𝕜] F} {T₀ : E →L[𝕜] F}
    (hT : Tendsto (fun i ↦ (OperatorIdealFamily.schatten.{u, v, w} 𝕜 p hp).gauge (T i - T₀))
      l (𝓝 0)) :
    Tendsto (fun i ↦
        (OperatorIdealFamily.schatten.{u, v, z} 𝕜 p hp).gauge (B ∘L T i - B ∘L T₀))
      l (𝓝 0) := by
  have hmul : Tendsto
      (fun i ↦ ‖B‖ₑ * (OperatorIdealFamily.schatten.{u, v, w} 𝕜 p hp).gauge (T i - T₀))
      l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ‖B‖ₑ) hT (Or.inr eNorm_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
    (fun _ ↦ bot_le) fun i ↦ ?_
  rw [← ContinuousLinearMap.comp_sub]
  exact OperatorIdealFamily.gauge_schatten_comp_left_le hp B (T i - T₀)

/-- **Joint SOT–$\mathcal{S}_p$ composition continuity (filter form).** If $A_i$ is eventually
norm-bounded along $l$ and converges strongly to $A_0$, while $T_i \to T_0$ in $\mathcal{S}_p$ with
$T_0 \in \mathcal{S}_p(E, F)$, then $\|A_i \circ T_i - A_0 \circ T_0\|_{\mathcal{S}_p} \to 0$. -/
theorem tendsto_gauge_schatten_comp_of_bounded_tendsto_apply
    {ι : Type*} {l : Filter ι} {p : ℝ} {hp : 1 ≤ p}
    {A : ι → F →L[𝕜] G} {A₀ : F →L[𝕜] G} {T : ι → E →L[𝕜] F} {T₀ : E →L[𝕜] F}
    (hT₀ : T₀ ∈
      ((OperatorIdealFamily.schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).finiteSubmodule)
    (hbdd : ∃ C : ℝ, ∀ᶠ i in l, ‖A i‖ ≤ C)
    (hstrong : ∀ y : F, Tendsto (fun i ↦ A i y) l (𝓝 (A₀ y)))
    (hT : Tendsto (fun i ↦ (OperatorIdealFamily.schatten.{u, v, w} 𝕜 p hp).gauge (T i - T₀))
      l (𝓝 0)) :
    Tendsto (fun i ↦
        (OperatorIdealFamily.schatten.{u, v, z} 𝕜 p hp).gauge (A i ∘L T i - A₀ ∘L T₀))
      l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbdd
  let M : ℝ≥0∞ := ENNReal.ofReal (max C 0)
  have h1 : Tendsto (fun i ↦ M * (OperatorIdealFamily.schatten.{u, v, w} 𝕜 p hp).gauge (T i - T₀))
      l (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (a := M) hT (Or.inr ENNReal.ofReal_ne_top)
  have h2 : Tendsto
      (fun i ↦ (OperatorIdealFamily.schatten.{u, v, z} 𝕜 p hp).gauge ((A i - A₀) ∘L T₀))
      l (𝓝 0) :=
    tendsto_gauge_schatten_comp_left_of_bounded_tendsto_apply hT₀ ⟨C, hC⟩ hstrong
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using h1.add h2) (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hC] with i hAi
  have hsplit : A i ∘L T i - A₀ ∘L T₀ = A i ∘L (T i - T₀) + (A i - A₀) ∘L T₀ := by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel
  rw [hsplit]
  refine ((OperatorIdealFamily.schatten.{u, v, z} 𝕜 p hp).gauge_add_le _ _).trans ?_
  refine add_le_add ?_ le_rfl
  refine (OperatorIdealFamily.gauge_schatten_comp_left_le hp (A i) (T i - T₀)).trans ?_
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hAi.trans (le_max_left C 0))

/-- **Joint SOT–$\mathcal{S}_p$ composition continuity (sequence form).** If $A_n \to A_0$ strongly
and $T_n \to T_0$ in $\mathcal{S}_p$ with $T_0 \in \mathcal{S}_p(E, F)$, then
$\|A_n \circ T_n - A_0 \circ T_0\|_{\mathcal{S}_p} \to 0$. -/
theorem tendsto_gauge_schatten_comp_of_tendsto_apply {p : ℝ} {hp : 1 ≤ p}
    {A : ℕ → F →L[𝕜] G} {A₀ : F →L[𝕜] G} {T : ℕ → E →L[𝕜] F} {T₀ : E →L[𝕜] F}
    (hT₀ : T₀ ∈
      ((OperatorIdealFamily.schatten.{u, v, w} 𝕜 p hp).operatorGauge E F).finiteSubmodule)
    (hstrong : ∀ y : F, Tendsto (fun n ↦ A n y) atTop (𝓝 (A₀ y)))
    (hT : Tendsto (fun n ↦ (OperatorIdealFamily.schatten.{u, v, w} 𝕜 p hp).gauge (T n - T₀))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦
        (OperatorIdealFamily.schatten.{u, v, z} 𝕜 p hp).gauge (A n ∘L T n - A₀ ∘L T₀))
      atTop (𝓝 0) :=
  let ⟨C, hC⟩ := exists_norm_le_of_tendsto_pointwise hstrong
  tendsto_gauge_schatten_comp_of_bounded_tendsto_apply hT₀ ⟨C, Eventually.of_forall hC⟩ hstrong hT

/-! ### Specializations to trace-class ($p = 1$), canonical trace, and Hilbert–Schmidt ($p = 2$) -/

/-- **Strong left-composition continuity in nuclear gauge (filter form).** If $A_i$ is eventually
norm-bounded along $l$ and converges strongly to $A_0$, then for every trace-class operator
$T : E \to_L F$, $((A_i - A_0) \circ T).\mathrm{nuclearENorm} \to 0$. -/
theorem tendsto_nuclearENorm_comp_left_of_bounded_tendsto_apply
    {ι : Type*} {l : Filter ι} {A : ι → F →L[𝕜] G} {A₀ : F →L[𝕜] G} {T : E →L[𝕜] F}
    (hT : T ∈ ((OperatorIdealFamily.traceClass.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule)
    (hbdd : ∃ C : ℝ, ∀ᶠ i in l, ‖A i‖ ≤ C)
    (hstrong : ∀ y : F, Tendsto (fun i ↦ A i y) l (𝓝 (A₀ y))) :
    Tendsto (fun i ↦ ((A i - A₀) ∘L T).nuclearENorm) l (𝓝 0) := by
  have hT1 : T ∈
      ((OperatorIdealFamily.schatten.{u, v, w} 𝕜 1 le_rfl).operatorGauge E F).finiteSubmodule := by
    rwa [OperatorIdealFamily.schatten_one]
  simpa only [OperatorIdealFamily.schatten_one, OperatorIdealFamily.gauge_traceClass] using
    tendsto_gauge_schatten_comp_left_of_bounded_tendsto_apply hT1 hbdd hstrong

/-- **Fixed left-multiplier continuity in nuclear gauge.** If $B : F \to_L G$ is bounded and
$(T_i - T_0).\mathrm{nuclearENorm} \to 0$, then $(B \circ T_i - B \circ T_0).\mathrm{nuclearENorm}
\to 0$. -/
theorem tendsto_nuclearENorm_comp_left_const {ι : Type*} {l : Filter ι}
    (B : F →L[𝕜] G) {T : ι → E →L[𝕜] F} {T₀ : E →L[𝕜] F}
    (hT : Tendsto (fun i ↦ (T i - T₀).nuclearENorm) l (𝓝 0)) :
    Tendsto (fun i ↦ (B ∘L T i - B ∘L T₀).nuclearENorm) l (𝓝 0) := by
  have hT1 : Tendsto (fun i ↦ (OperatorIdealFamily.schatten.{u, v, w} 𝕜 1 le_rfl).gauge (T i - T₀))
      l (𝓝 0) := by
    simpa only [OperatorIdealFamily.schatten_one, OperatorIdealFamily.gauge_traceClass] using hT
  simpa only [OperatorIdealFamily.schatten_one, OperatorIdealFamily.gauge_traceClass] using
    tendsto_gauge_schatten_comp_left_const B hT1

/-- **Strong left-composition continuity of the canonical trace (filter form).** If
$A_i : F \to_L E$ is eventually norm-bounded along $l$ and converges strongly to $A_0$, then for
every trace-class operator $T : E \to_L F$,
$\mathrm{tr}(A_i \circ T) \to \mathrm{tr}(A_0 \circ T)$. -/
theorem tendsto_operatorTrace_comp_left_of_bounded_tendsto_apply
    {ι : Type*} {l : Filter ι} {A : ι → F →L[𝕜] E} {A₀ : F →L[𝕜] E} {T : E →L[𝕜] F}
    (hT : T ∈ ((OperatorIdealFamily.traceClass.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule)
    (hbdd : ∃ C : ℝ, ∀ᶠ i in l, ‖A i‖ ≤ C)
    (hstrong : ∀ y : F, Tendsto (fun i ↦ A i y) l (𝓝 (A₀ y))) :
    Tendsto (fun i ↦ (A i ∘L T).operatorTrace) l (𝓝 (A₀ ∘L T).operatorTrace) := by
  have hT_lt : T.nuclearENorm < ∞ := by
    simpa [OperatorGauge.mem_finiteSubmodule] using hT
  have hA₀T : A₀ ∘L T ∈
      ((OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge E E).finiteSubmodule :=
    ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hT_lt A₀
  have hlim := tendsto_toReal_zero
    (tendsto_nuclearENorm_comp_left_of_bounded_tendsto_apply hT hbdd hstrong)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hlim
  have hdiff : (A i - A₀) ∘L T ∈
      ((OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge E E).finiteSubmodule :=
    ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hT_lt (A i - A₀)
  have hadd : A i ∘L T = (A i - A₀) ∘L T + A₀ ∘L T := by
    rw [← ContinuousLinearMap.add_comp, sub_add_cancel]
  have htr : (A i ∘L T).operatorTrace - (A₀ ∘L T).operatorTrace =
      ((A i - A₀) ∘L T).operatorTrace := by
    rw [hadd, ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hdiff hA₀T,
      add_sub_cancel_right]
  rw [htr]
  exact ContinuousLinearMap.norm_operatorTrace_le_nuclearENorm hdiff

/-- **Strong left-composition continuity of the canonical trace (sequence form).** If
$A_n : F \to_L E$ converges strongly to $A_0$ and $T : E \to_L F$ is trace-class, then
$\mathrm{tr}(A_n \circ T) \to \mathrm{tr}(A_0 \circ T)$. -/
theorem tendsto_operatorTrace_comp_left_of_tendsto_apply
    {A : ℕ → F →L[𝕜] E} {A₀ : F →L[𝕜] E} {T : E →L[𝕜] F}
    (hT : T ∈ ((OperatorIdealFamily.traceClass.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule)
    (hstrong : ∀ y : F, Tendsto (fun n ↦ A n y) atTop (𝓝 (A₀ y))) :
    Tendsto (fun n ↦ (A n ∘L T).operatorTrace) atTop (𝓝 (A₀ ∘L T).operatorTrace) :=
  let ⟨C, hC⟩ := exists_norm_le_of_tendsto_pointwise hstrong
  tendsto_operatorTrace_comp_left_of_bounded_tendsto_apply hT ⟨C, Eventually.of_forall hC⟩ hstrong

/-- **Continuity of the composed trace under nuclear convergence.** If $T_0 : E \to_L F$ is
trace-class, $(T_i - T_0).\mathrm{nuclearENorm} \to 0$ along $l$, and $B : F \to_L E$ is bounded,
then $\mathrm{tr}(B \circ T_i) \to \mathrm{tr}(B \circ T_0)$. -/
theorem tendsto_operatorTrace_comp_of_tendsto_nuclearENorm {ι : Type*} {l : Filter ι}
    (B : F →L[𝕜] E) {T : ι → E →L[𝕜] F} {T₀ : E →L[𝕜] F}
    (hT₀ : T₀ ∈ ((OperatorIdealFamily.traceClass.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule)
    (hlim : Tendsto (fun i ↦ (T i - T₀).nuclearENorm) l (𝓝 0)) :
    Tendsto (fun i ↦ (B ∘L T i).operatorTrace) l (𝓝 (B ∘L T₀).operatorTrace) := by
  have hT₀_lt : T₀.nuclearENorm < ∞ := by
    simpa [OperatorGauge.mem_finiteSubmodule] using hT₀
  have hBT₀ : B ∘L T₀ ∈
      ((OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge E E).finiteSubmodule :=
    ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hT₀_lt B
  have hBlim := tendsto_toReal_zero (tendsto_nuclearENorm_comp_left_const B hlim)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hBlim
  filter_upwards [hlim.eventually (Iio_mem_nhds ENNReal.zero_lt_top)] with i hi
  have hBdiff : B ∘L (T i - T₀) ∈
      ((OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge E E).finiteSubmodule :=
    ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hi B
  have hadd : B ∘L T i = B ∘L (T i - T₀) + B ∘L T₀ := by
    rw [← ContinuousLinearMap.comp_add, sub_add_cancel]
  have htr : (B ∘L T i).operatorTrace - (B ∘L T₀).operatorTrace =
      (B ∘L (T i - T₀)).operatorTrace := by
    rw [hadd, ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hBdiff hBT₀,
      add_sub_cancel_right]
  rw [htr, ← ContinuousLinearMap.comp_sub]
  exact ContinuousLinearMap.norm_operatorTrace_le_nuclearENorm hBdiff

private theorem hilbertSchmidtNorm_le_toReal_nuclearENorm {S : E →L[𝕜] G}
    (hS : S.nuclearENorm < ∞) : S.hilbertSchmidtNorm ≤ S.nuclearENorm.toReal := by
  rw [← OperatorIdealFamily.toReal_gauge_hilbertSchmidt]
  refine ENNReal.toReal_mono hS.ne ?_
  have hle := OperatorIdealFamily.gauge_schatten_le_of_le (𝕜 := 𝕜) le_rfl one_le_two one_le_two S
  rwa [OperatorIdealFamily.schatten_two, OperatorIdealFamily.schatten_one,
    OperatorIdealFamily.gauge_traceClass] at hle

/-- **Hilbert–Schmidt convergence of left compositions under nuclear convergence.** If
$B : F \to_L G$ is bounded and $(T_i - T_0).\mathrm{nuclearENorm} \to 0$, then
$\|B \circ T_i - B \circ T_0\|_{\mathrm{HS}} \to 0$. -/
theorem tendsto_hilbertSchmidtNorm_comp_left_of_tendsto_nuclearENorm {ι : Type*} {l : Filter ι}
    (B : F →L[𝕜] G) {T : ι → E →L[𝕜] F} {T₀ : E →L[𝕜] F}
    (hlim : Tendsto (fun i ↦ (T i - T₀).nuclearENorm) l (𝓝 0)) :
    Tendsto (fun i ↦ (B ∘L T i - B ∘L T₀).hilbertSchmidtNorm) l (𝓝 0) := by
  have hBlim := tendsto_nuclearENorm_comp_left_const B hlim
  refine squeeze_zero'
    (Eventually.of_forall fun _ ↦ ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    ?_ (tendsto_toReal_zero hBlim)
  filter_upwards [hBlim.eventually (Iio_mem_nhds ENNReal.zero_lt_top)] with i hi
  exact hilbertSchmidtNorm_le_toReal_nuclearENorm hi

/-- **Strong left-composition continuity in `HilbertSchmidtOp` (filter form).** If $A_i : F \to_L G$
is eventually norm-bounded along $l$ and converges strongly to $A_0$, then for every
$T \in \mathcal{L}_2(E, F)$, `HilbertSchmidtOp.postComp (A i) T` converges to
`HilbertSchmidtOp.postComp A₀ T`. -/
theorem tendsto_hilbertSchmidtOp_comp_left_of_bounded_tendsto_apply
    {ι : Type*} {l : Filter ι} {A : ι → F →L[𝕜] G} {A₀ : F →L[𝕜] G}
    (T : HilbertSchmidtOp 𝕜 E F)
    (hbdd : ∃ C : ℝ, ∀ᶠ i in l, ‖A i‖ ≤ C)
    (hstrong : ∀ y : F, Tendsto (fun i ↦ A i y) l (𝓝 (A₀ y))) :
    Tendsto (fun i ↦ HilbertSchmidtOp.postComp (A i) T) l (𝓝 (HilbertSchmidtOp.postComp A₀ T)) :=
  by
  have hT2 : T.toContinuousLinearMap ∈
      ((OperatorIdealFamily.schatten.{u, v, w} 𝕜 2 one_le_two).operatorGauge E F).finiteSubmodule :=
    by
    rw [OperatorIdealFamily.schatten_two]
    exact T.mem_finiteSubmodule
  have htoReal := tendsto_toReal_zero
    (tendsto_gauge_schatten_comp_left_of_bounded_tendsto_apply hT2 hbdd hstrong)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine htoReal.congr fun i ↦ ?_
  rw [OperatorGauge.Carrier.norm_def, OperatorGauge.Carrier.toContinuousLinearMap_sub,
    HilbertSchmidtOp.toContinuousLinearMap_postComp,
    HilbertSchmidtOp.toContinuousLinearMap_postComp, ContinuousLinearMap.sub_comp,
    OperatorIdealFamily.operatorGauge_apply, OperatorIdealFamily.schatten_two]

/-- **Strong left-composition continuity in `HilbertSchmidtOp` (sequence form).** If
$A_n : F \to_L G$ converges strongly to $A_0$ and $T \in \mathcal{L}_2(E, F)$, then
`HilbertSchmidtOp.postComp (A n) T` converges to `HilbertSchmidtOp.postComp A₀ T`. -/
theorem tendsto_hilbertSchmidtOp_comp_left_of_tendsto_apply
    {A : ℕ → F →L[𝕜] G} {A₀ : F →L[𝕜] G} (T : HilbertSchmidtOp 𝕜 E F)
    (hstrong : ∀ y : F, Tendsto (fun n ↦ A n y) atTop (𝓝 (A₀ y))) :
    Tendsto (fun n ↦ HilbertSchmidtOp.postComp (A n) T) atTop
      (𝓝 (HilbertSchmidtOp.postComp A₀ T)) :=
  let ⟨C, hC⟩ := exists_norm_le_of_tendsto_pointwise hstrong
  tendsto_hilbertSchmidtOp_comp_left_of_bounded_tendsto_apply T ⟨C, Eventually.of_forall hC⟩ hstrong

/-- **Strong left-composition continuity in Hilbert–Schmidt norm (filter form).** If
$A_i : F \to_L G$ is eventually norm-bounded along $l$ and converges strongly to $A_0$, then for
every Hilbert–Schmidt operator $T : E \to_L F$, $\|(A_i - A_0) \circ T\|_{\mathrm{HS}} \to 0$. -/
theorem tendsto_hilbertSchmidtNorm_comp_left_of_bounded_tendsto_apply
    {ι : Type*} {l : Filter ι} {A : ι → F →L[𝕜] G} {A₀ : F →L[𝕜] G} {T : E →L[𝕜] F}
    (hT : T.IsHilbertSchmidt)
    (hbdd : ∃ C : ℝ, ∀ᶠ i in l, ‖A i‖ ≤ C)
    (hstrong : ∀ y : F, Tendsto (fun i ↦ A i y) l (𝓝 (A₀ y))) :
    Tendsto (fun i ↦ ((A i - A₀) ∘L T).hilbertSchmidtNorm) l (𝓝 0) := by
  have hlim := tendsto_iff_norm_sub_tendsto_zero.1 <|
    tendsto_hilbertSchmidtOp_comp_left_of_bounded_tendsto_apply
      (HilbertSchmidtOp.ofIsHilbertSchmidt T hT) hbdd hstrong
  refine hlim.congr fun i ↦ ?_
  rw [HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm, OperatorGauge.Carrier.toContinuousLinearMap_sub,
    HilbertSchmidtOp.toContinuousLinearMap_postComp,
    HilbertSchmidtOp.toContinuousLinearMap_postComp,
    HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt, ContinuousLinearMap.sub_comp]

/-- **Nuclear convergence implies convergence in `HilbertSchmidtOp`.** If $T_i, T_0 : E \to_L F$
are Hilbert–Schmidt and $(T_i - T_0).\mathrm{nuclearENorm} \to 0$ along $l$, then
`HilbertSchmidtOp.ofIsHilbertSchmidt (T i) (hT i)` converges to
`HilbertSchmidtOp.ofIsHilbertSchmidt T₀ hT₀`. -/
theorem tendsto_hilbertSchmidtOp_of_tendsto_nuclearENorm {ι : Type*} {l : Filter ι}
    {T : ι → E →L[𝕜] F} {T₀ : E →L[𝕜] F}
    (hT : ∀ i, (T i).IsHilbertSchmidt) (hT₀ : T₀.IsHilbertSchmidt)
    (hlim : Tendsto (fun i ↦ (T i - T₀).nuclearENorm) l (𝓝 0)) :
    Tendsto (fun i ↦ HilbertSchmidtOp.ofIsHilbertSchmidt (T i) (hT i)) l
      (𝓝 (HilbertSchmidtOp.ofIsHilbertSchmidt T₀ hT₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (tendsto_toReal_zero hlim)
  filter_upwards [hlim.eventually (Iio_mem_nhds ENNReal.zero_lt_top)] with i hi
  rw [HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm, OperatorGauge.Carrier.toContinuousLinearMap_sub,
    HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt,
    HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt]
  exact hilbertSchmidtNorm_le_toReal_nuclearENorm hi

end SchattenStrongConvergence

end SchattenStrongConvergenceRoot

/-! ### Orthonormal-family diagonal summability criterion for trace-class operators -/

section OrthonormalSummability

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private theorem exists_hilbertBasis_extension_orthonormal {ι : Type*} {e : ι → E}
    (he : Orthonormal 𝕜 e) :
    ∃ (B : Set E) (b : HilbertBasis B 𝕜 E) (emb : ι → B),
      Function.Injective emb ∧ ∀ i : ι, b (emb i) = e i := by
  have he_inj : Function.Injective e := he.linearIndependent.injective
  have hrange : Orthonormal 𝕜 ((↑) : Set.range e → E) :=
    ⟨by rintro ⟨_, i, rfl⟩; exact he.1 i,
      by
        rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hne
        exact he.2 fun hij ↦ hne (Subtype.ext (congrArg e hij))⟩
  obtain ⟨B, b, hB_sub, hb_coe⟩ := hrange.exists_hilbertBasis_extension
  refine ⟨B, b, fun i ↦ ⟨e i, hB_sub ⟨i, rfl⟩⟩,
    fun _ _ h ↦ he_inj (congrArg Subtype.val h), fun i ↦ by rw [hb_coe]⟩

omit [CompleteSpace F] in
/-- **Square-summability along any orthonormal family for Hilbert–Schmidt operators.** For any
Hilbert–Schmidt operator $S : E \to_L F$ and any orthonormal family $e : \iota \to E$, the family
$i \mapsto \|S(e_i)\|^2$ is summable in $\mathbb{R}$. -/
theorem summable_norm_apply_sq_of_orthonormal {ι : Type*} {S : E →L[𝕜] F}
    (hS : S.IsHilbertSchmidt) {e : ι → E} (he : Orthonormal 𝕜 e) :
    Summable fun i : ι ↦ ‖S (e i)‖ ^ 2 := by
  obtain ⟨_, b, emb, hemb_inj, hb_emb⟩ := exists_hilbertBasis_extension_orthonormal he
  have hcomp := (hS.summable_norm_sq_apply b).comp_injective hemb_inj
  exact hcomp.congr fun i ↦ by dsimp only [Function.comp_def]; rw [hb_emb i]

omit [CompleteSpace F] in
/-- **Sharp orthonormal column bound for Hilbert–Schmidt operators.** For any Hilbert–Schmidt
operator $S : E \to_L F$ and any orthonormal family $e : \iota \to E$,
$\sum_i \|S(e_i)\|^2 \le \|S\|_{\mathrm{HS}}^2$. -/
theorem tsum_norm_apply_sq_le_hilbertSchmidtNorm_sq_of_orthonormal {ι : Type*} {S : E →L[𝕜] F}
    (hS : S.IsHilbertSchmidt) {e : ι → E} (he : Orthonormal 𝕜 e) :
    (∑' i : ι, ‖S (e i)‖ ^ 2) ≤ S.hilbertSchmidtNorm ^ 2 := by
  classical
  obtain ⟨_, b, emb, hemb_inj, hb_emb⟩ := exists_hilbertBasis_extension_orthonormal he
  have hsum_e : Summable fun i : ι ↦ ‖S (e i)‖ ^ 2 :=
    summable_norm_apply_sq_of_orthonormal hS he
  have hsum_b : Summable fun β ↦ ‖S (b β)‖ ^ 2 := hS.summable_norm_sq_apply b
  rw [← hS.tsum_norm_sq_apply b]
  refine le_of_tendsto hsum_e.hasSum (Eventually.of_forall fun s ↦ ?_)
  calc ∑ i ∈ s, ‖S (e i)‖ ^ 2
      = ∑ i ∈ s, ‖S (b (emb i))‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by rw [hb_emb i]
    _ = ∑ β ∈ s.image emb, ‖S (b β)‖ ^ 2 :=
        (Finset.sum_image (f := fun β ↦ ‖S (b β)‖ ^ 2) fun _ _ _ _ h ↦ hemb_inj h).symm
    _ ≤ ∑' β, ‖S (b β)‖ ^ 2 := hsum_b.sum_le_tsum (s.image emb) (fun _ _ ↦ sq_nonneg _)

/-- **Absolute diagonal summability along arbitrary orthonormal families for trace-class
operators.** For any trace-class operator $T : E \to_L F$ and orthonormal families
$e : \iota \to E$, $f : \iota \to F$, the family $i \mapsto |\langle f_i, T e_i \rangle|$ is
summable in $\mathbb{R}$. -/
theorem summable_norm_inner_apply_of_orthonormal_of_mem_traceClass {ι : Type*} {T : E →L[𝕜] F}
    (hT : T ∈
      ((TauCeti.OperatorIdealFamily.traceClass.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule)
    {e : ι → E} (he : Orthonormal 𝕜 e) {f : ι → F} (hf : Orthonormal 𝕜 f) :
    Summable fun i : ι ↦ ‖⟪f i, T (e i)⟫_𝕜‖ := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hfac, -, -, -⟩ :=
    exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hT
  have h1 := summable_norm_apply_sq_of_orthonormal hS₁ he
  have h2 := summable_norm_apply_sq_of_orthonormal hS₂ hf
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) ((h2.add h1).div_const 2)
  have hinner : ⟪f i, T (e i)⟫_𝕜 = ⟪S₂ (f i), S₁ (e i)⟫_𝕜 := by
    rw [hfac, comp_apply, adjoint_inner_right]
  rw [hinner]
  calc ‖⟪S₂ (f i), S₁ (e i)⟫_𝕜‖
      ≤ ‖S₂ (f i)‖ * ‖S₁ (e i)‖ := norm_inner_le_norm _ _
    _ ≤ (‖S₂ (f i)‖ ^ 2 + ‖S₁ (e i)‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖S₂ (f i)‖ - ‖S₁ (e i)‖)]

/-- **Sharp orthonormal diagonal $\ell^1$ bound for trace-class operators.** For any trace-class
operator $T : E \to_L F$ and orthonormal families $e : \iota \to E$, $f : \iota \to F$,
$\sum_i |\langle f_i, T e_i \rangle| \le \|T\|_1$. -/
theorem tsum_norm_inner_apply_le_nuclearENorm_of_orthonormal {ι : Type*} {T : E →L[𝕜] F}
    (hT : T ∈
      ((TauCeti.OperatorIdealFamily.traceClass.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule)
    {e : ι → E} (he : Orthonormal 𝕜 e) {f : ι → F} (hf : Orthonormal 𝕜 f) :
    (∑' i : ι, ‖⟪f i, T (e i)⟫_𝕜‖) ≤ T.nuclearENorm.toReal := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hfac, hS₁_sq, hS₂_sq, -⟩ :=
    exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hT
  have h1 := summable_norm_apply_sq_of_orthonormal hS₁ he
  have h2 := summable_norm_apply_sq_of_orthonormal hS₂ hf
  have hpt (i : ι) : ‖⟪f i, T (e i)⟫_𝕜‖ ≤ (‖S₂ (f i)‖ ^ 2 + ‖S₁ (e i)‖ ^ 2) / 2 := by
    rw [hfac, comp_apply, adjoint_inner_right]
    calc ‖⟪S₂ (f i), S₁ (e i)⟫_𝕜‖
        ≤ ‖S₂ (f i)‖ * ‖S₁ (e i)‖ := norm_inner_le_norm _ _
      _ ≤ (‖S₂ (f i)‖ ^ 2 + ‖S₁ (e i)‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖S₂ (f i)‖ - ‖S₁ (e i)‖)]
  calc ∑' i : ι, ‖⟪f i, T (e i)⟫_𝕜‖
      ≤ ∑' i : ι, (‖S₂ (f i)‖ ^ 2 + ‖S₁ (e i)‖ ^ 2) / 2 :=
        (summable_norm_inner_apply_of_orthonormal_of_mem_traceClass hT he hf).tsum_le_tsum
          hpt ((h2.add h1).div_const 2)
    _ = ((∑' i : ι, ‖S₂ (f i)‖ ^ 2) + ∑' i : ι, ‖S₁ (e i)‖ ^ 2) / 2 := by
        simp_rw [div_eq_mul_inv]
        rw [tsum_mul_right, h2.tsum_add h1]
    _ ≤ (S₂.hilbertSchmidtNorm ^ 2 + S₁.hilbertSchmidtNorm ^ 2) / 2 := by
        gcongr
        · exact tsum_norm_apply_sq_le_hilbertSchmidtNorm_sq_of_orthonormal hS₂ hf
        · exact tsum_norm_apply_sq_le_hilbertSchmidtNorm_sq_of_orthonormal hS₁ he
    _ = T.nuclearENorm.toReal := by rw [hS₂_sq, hS₁_sq]; ring

/-- **Orthonormal non-summability criterion against trace-class membership.** If there exist
orthonormal families $e : \iota \to E$ and $f : \iota \to F$ such that
$i \mapsto |\langle f_i, T e_i \rangle|$ is not summable, then $T$ is not trace-class. -/
theorem notMem_traceClass_of_not_summable_orthonormal {ι : Type*} {T : E →L[𝕜] F}
    {e : ι → E} (he : Orthonormal 𝕜 e) {f : ι → F} (hf : Orthonormal 𝕜 f)
    (hnot : ¬ Summable fun i : ι ↦ ‖⟪f i, T (e i)⟫_𝕜‖) :
    T ∉ ((TauCeti.OperatorIdealFamily.traceClass.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule :=
  fun hT ↦ hnot (summable_norm_inner_apply_of_orthonormal_of_mem_traceClass hT he hf)

end OrthonormalSummability

end ContinuousLinearMap
