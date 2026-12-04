/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Real-Valued `lpNorm` Inequalities and Reflexive Weak Compactness

This module collects reusable real-valued `lpNorm` inequalities, Hölder-conjugate exponent helpers,
coordinatewise bounds for `EuclideanSpace`-valued functions, and reflexive sequential weak
compactness in `Lp (EuclideanSpace 𝕜 ι) (ENNReal.ofReal q) μ` (`1 < q < ∞`) on `σ`-finite measure
spaces.

## Main results

* `PaperLib.MeasureTheory.Lp.holderConjugate_ofReal`: Hölder conjugacy in `ℝ≥0∞` for `q` and
  `q / (q - 1)` when `1 < q`.
* `PaperLib.MeasureTheory.Lp.memLp_finset_sum`,
  `PaperLib.MeasureTheory.Lp.memLp_bdd_smul`: closure of `MemLp` under finite sums and bounded
  almost-everywhere strongly measurable scalar multipliers.
* `PaperLib.MeasureTheory.Lp.lpNorm_add_le_of_memLp`,
  `PaperLib.MeasureTheory.Lp.lpNorm_finset_sum_le`,
  `PaperLib.MeasureTheory.Lp.lpNorm_mono_ae_mul`: Minkowski inequalities and `μ`-a.e. domination
  bounds for the real-valued `lpNorm`.
* `PaperLib.MeasureTheory.Lp.integrable_and_norm_integral_mul_le`: Hölder integrability and
  integral norm bound for scalar `L^q` and `L^{q/(q-1)}` functions.
* `PaperLib.MeasureTheory.Lp.memLp_coord_euclidean`,
  `PaperLib.MeasureTheory.Lp.lpNorm_coord_le`,
  `PaperLib.MeasureTheory.Lp.integrable_and_norm_integral_sum_mul_euclidean_le`: coordinatewise
  `MemLp`/`lpNorm` bounds and bilinear Hölder integral bounds for `EuclideanSpace`-valued
  functions.
* `PaperLib.MeasureTheory.Lp.exists_subseq_weak_compact_euclideanLp`: reflexive sequential weak
  compactness for norm-bounded sequences in `L^q(μ; EuclideanSpace 𝕜 ι)` (`1 < q < ∞`) on
  `σ`-finite measure spaces.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010 (`doi:10.1007/978-0-387-70914-7`).
* W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, 1991 (`ISBN 0-07-054236-8`).
* V. I. Bogachev, *Measure Theory*, Springer-Verlag, 2007 (`doi:10.1007/978-3-540-34514-5`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace PaperLib.MeasureTheory.Lp

section ExponentAndRealLpNorm

/-- For `1 < q`, the extended nonnegative reals `ENNReal.ofReal q` and
`ENNReal.ofReal (q / (q - 1))` are Hölder conjugates. -/
theorem holderConjugate_ofReal {q : ℝ} (hq : 1 < q) :
    (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal (q / (q - 1))) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq'0 : 0 < q / (q - 1) := div_pos hq0 (sub_pos.mpr hq)
  have hinv : q⁻¹ + (q / (q - 1))⁻¹ = 1 := by
    rw [inv_div]
    field_simp [hq0.ne']
    ring
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hq'0,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hq0.le) (inv_nonneg.mpr hq'0.le),
    hinv, ENNReal.ofReal_one, inv_one]

/-- A finite sum of functions in `MemLp · p μ` belongs to `MemLp · p μ`. -/
theorem memLp_finset_sum {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x
      simp [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Pointwise multiplication by a bounded `μ`-a.e. strongly measurable scalar function preserves
`MemLp · p μ`. -/
theorem memLp_bdd_smul {α 𝕜 E : Type*} [NormedField 𝕜] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure α} {p : ℝ≥0∞}
    {c : α → 𝕜} {v : α → E} {C : ℝ}
    (hc : AEStronglyMeasurable c μ) (hv : MemLp v p μ) (hbound : ∀ x, ‖c x‖ ≤ C) :
    MemLp (fun x ↦ c x • v x) p μ :=
  (hv.norm.const_mul C).mono' (hc.smul hv.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _))

/-- Real-valued Minkowski triangle inequality for `MemLp` functions when `1 ≤ p`. -/
theorem lpNorm_add_le_of_memLp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : α → E}
    (hf : MemLp f p μ) (hg : MemLp g p μ) :
    lpNorm (f + g) p μ ≤ lpNorm f p μ + lpNorm g p μ := by
  rw [lpNorm, lpNorm, lpNorm, ← ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩)
    (eLpNorm_add_le hp)

/-- Real-valued Minkowski inequality for finite sums of `MemLp` functions when `1 ≤ p`. -/
theorem lpNorm_finset_sum_le {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    lpNorm (fun x ↦ ∑ i ∈ s, f i x) p μ ≤ ∑ i ∈ s, lpNorm (f i) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lpNorm]
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x
      simp [Finset.sum_insert ha]
    have hsum_mem : MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ :=
      memLp_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [hfun, Finset.sum_insert ha]
    exact (lpNorm_add_le_of_memLp hp (hf a (Finset.mem_insert_self a s)) hsum_mem).trans
      (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Monotonicity of `lpNorm` under `μ`-a.e. domination by a nonnegative constant multiple. -/
theorem lpNorm_mono_ae_mul {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure α} {p : ℝ≥0∞}
    {f : α → E} {g : α → F} {C : ℝ} (hC : 0 ≤ C)
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g p μ)
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖g x‖) :
    lpNorm f p μ ≤ C * lpNorm g p μ := by
  have hle : eLpNorm f p μ ≤ ENNReal.ofReal C * eLpNorm g p μ := by
    have h1 := eLpNorm_mono_ae (p := p) (μ := μ) hf
      (g := fun x ↦ C * ‖g x‖) (hbound.mono fun x hx ↦ by
        simpa [Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))] using hx)
    have h2 : eLpNorm (fun x ↦ C * ‖g x‖) p μ = ENNReal.ofReal C * eLpNorm g p μ := by
      change eLpNorm (C • fun x ↦ ‖g x‖) p μ = ENNReal.ofReal C * eLpNorm g p μ
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hC, eLpNorm_norm g hg.aestronglyMeasurable]
    exact h1.trans_eq h2
  rw [lpNorm, lpNorm, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_lt_top.ne) hle

/-- Scalar Hölder integrability and integral norm bound for `f ∈ L^q(μ)` and
`g ∈ L^{q/(q-1)}(μ)` (`1 < q`). -/
theorem integrable_and_norm_integral_mul_le {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α]
    {μ : Measure α} {q : ℝ} (hq : 1 < q) {f g : α → 𝕜}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal (q / (q - 1))) μ) :
    Integrable (fun x ↦ f x * g x) μ ∧
      ‖∫ x, f x * g x ∂μ‖ ≤
        lpNorm f (ENNReal.ofReal q) μ * lpNorm g (ENNReal.ofReal (q / (q - 1))) μ := by
  have hhc := holderConjugate_ofReal hq
  have hint : Integrable (fun x ↦ f x * g x) μ := hf.integrable_mul hg
  refine ⟨hint, ?_⟩
  have h1 : ‖∫ x, f x * g x ∂μ‖ₑ ≤
      eLpNorm f (ENNReal.ofReal q) μ * eLpNorm g (ENNReal.ofReal (q / (q - 1))) μ :=
    TauCeti.enorm_integral_mul_le
  rw [← toReal_eNorm, lpNorm, lpNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne) h1

end ExponentAndRealLpNorm

section EuclideanCoordinates

/-- Each coordinate function of a `EuclideanSpace 𝕜 ι`-valued `MemLp` function is `MemLp`. -/
theorem memLp_coord_euclidean {α ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} {F : α → EuclideanSpace 𝕜 ι}
    (hF : MemLp F p μ) (i : ι) :
    MemLp (fun x ↦ F x i) p μ :=
  (EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).comp_memLp' hF

/-- The `lpNorm` of each coordinate of a `EuclideanSpace 𝕜 ι`-valued `MemLp` function is bounded
by the `lpNorm` of the vector-valued function. -/
theorem lpNorm_coord_le {α ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} {F : α → EuclideanSpace 𝕜 ι}
    (hF : MemLp F p μ) (i : ι) :
    lpNorm (fun x ↦ F x i) p μ ≤ lpNorm F p μ := by
  simpa only [one_mul] using lpNorm_mono_ae_mul zero_le_one
    (memLp_coord_euclidean hF i).aestronglyMeasurable hF
    (Eventually.of_forall fun x ↦ by simpa using PiLp.norm_apply_le (F x) i)

private lemma norm_sum_mul_euclidean_le {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    (a b : EuclideanSpace 𝕜 ι) :
    ‖∑ j : ι, a j * b j‖ ≤ ‖a‖ * ‖b‖ := by
  let c : EuclideanSpace 𝕜 ι := WithLp.toLp 2 fun j : ι ↦ starRingEnd 𝕜 (b j)
  have hinner : ∑ j : ι, a j * b j = @inner 𝕜 (EuclideanSpace 𝕜 ι) _ c a := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [c, RCLike.inner_apply]
  have hsq : ‖c‖ ^ 2 = ‖b‖ ^ 2 := by
    simp [c, PiLp.norm_sq_eq_of_L2]
  have hc : ‖c‖ = ‖b‖ := by
    nlinarith [norm_nonneg c, norm_nonneg b]
  rw [hinner]
  exact (norm_inner_le_norm c a).trans_eq (by rw [hc, mul_comm])

/-- Euclidean bilinear Hölder integrability and integral norm bound for `f ∈ L^q(μ; 𝕜^ι)` and
`g ∈ L^{q/(q-1)}(μ; 𝕜^ι)` (`1 < q`). -/
theorem integrable_and_norm_integral_sum_mul_euclidean_le {α ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    [MeasurableSpace α] {μ : Measure α} {q : ℝ} (hq : 1 < q)
    {f g : α → EuclideanSpace 𝕜 ι}
    (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal (q / (q - 1))) μ) :
    Integrable (fun x ↦ ∑ j : ι, f x j * g x j) μ ∧
      ‖∫ x, ∑ j : ι, f x j * g x j ∂μ‖ ≤
        lpNorm f (ENNReal.ofReal q) μ * lpNorm g (ENNReal.ofReal (q / (q - 1))) μ := by
  have hhc := holderConjugate_ofReal hq
  have hprod : Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μ := hf.norm.integrable_mul hg.norm
  have hsum_int : Integrable (fun x ↦ ∑ j : ι, f x j * g x j) μ := by
    refine Integrable.mono' hprod ?_
      (Eventually.of_forall fun x ↦ norm_sum_mul_euclidean_le (f x) (g x))
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      ((EuclideanSpace.proj j : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).continuous.comp_aestronglyMeasurable
        hf.aestronglyMeasurable).mul
      ((EuclideanSpace.proj j : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).continuous.comp_aestronglyMeasurable
        hg.aestronglyMeasurable)
  refine ⟨hsum_int, ?_⟩
  have hle : ‖∫ x, ∑ j : ι, f x j * g x j ∂μ‖ ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ :=
    (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hprod
        (Eventually.of_forall fun x ↦ norm_sum_mul_euclidean_le (f x) (g x)))
  have hhold : ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤
      lpNorm f (ENNReal.ofReal q) μ * lpNorm g (ENNReal.ofReal (q / (q - 1))) μ := by
    have hnn : 0 ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ :=
      integral_nonneg fun x ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hen := TauCeti.enorm_integral_mul_le (μ := μ)
      (p := ENNReal.ofReal q) (q := ENNReal.ofReal (q / (q - 1)))
      (u := fun x ↦ ‖f x‖) (v := fun x ↦ ‖g x‖)
    rw [eLpNorm_norm f hf.aestronglyMeasurable, eLpNorm_norm g hg.aestronglyMeasurable] at hen
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne) hen
    rw [toReal_eNorm, Real.norm_of_nonneg hnn, ENNReal.toReal_mul] at hto
    exact hto
  exact hle.trans hhold

end EuclideanCoordinates

section ReflexiveWeakCompactness

/-- Reflexive sequential weak compactness in `Lp (EuclideanSpace 𝕜 ι) (ENNReal.ofReal q) μ`
for `1 < q < ∞` on a `σ`-finite measure space: every uniformly `lpNorm`-bounded sequence admits a
subsequence converging against every `Ψ ∈ L^{q/(q-1)}(μ; EuclideanSpace 𝕜 ι)` to a limit `F₀`
satisfying every uniform `lpNorm` bound of the sequence. -/
theorem exists_subseq_weak_compact_euclideanLp {α ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ] {q : ℝ} (hq : 1 < q)
    (F : ℕ → α → EuclideanSpace 𝕜 ι) (M : ℝ)
    (hF : ∀ n, MemLp (F n) (ENNReal.ofReal q) μ)
    (hbdd : ∀ n, lpNorm (F n) (ENNReal.ofReal q) μ ≤ M) :
    ∃ (φ : ℕ → ℕ) (F₀ : α → EuclideanSpace 𝕜 ι),
      StrictMono φ ∧
      MemLp F₀ (ENNReal.ofReal q) μ ∧
      (∀ M' : ℝ, (∀ n, lpNorm (F n) (ENNReal.ofReal q) μ ≤ M') →
        lpNorm F₀ (ENNReal.ofReal q) μ ≤ M') ∧
      (∀ Ψ : α → EuclideanSpace 𝕜 ι,
        MemLp Ψ (ENNReal.ofReal (q / (q - 1))) μ →
        Tendsto (fun k ↦ ∫ x, ∑ i : ι, F (φ k) x i * Ψ x i ∂μ) atTop
          (𝓝 (∫ x, ∑ i : ι, F₀ x i * Ψ x i ∂μ))) := by
  let p : ℝ≥0∞ := ENNReal.ofReal q
  let q' : ℝ := q / (q - 1)
  let p' : ℝ≥0∞ := ENNReal.ofReal q'
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq'1 : 1 < q' := by
    dsimp only [q']
    rw [one_lt_div (sub_pos.mpr hq)]
    linarith
  have hp1 : 1 < p := by
    dsimp only [p]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hq0).mpr hq
  have hp_top : p ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  have : Fact (1 ≤ p') := ⟨ENNReal.one_le_ofReal.mpr hq'1.le⟩
  have : p'.HolderConjugate p := (holderConjugate_ofReal hq).symm
  have : InnerProductSpace ℝ (EuclideanSpace 𝕜 ι) := InnerProductSpace.rclikeToReal 𝕜 _
  have : UniformConvexSpace (EuclideanSpace 𝕜 ι) :=
    InnerProductSpace.toUniformConvexSpace (F := EuclideanSpace 𝕜 ι)
  have hrefl : Function.Surjective
      (NormedSpace.inclusionInDoubleDual 𝕜 (Lp (EuclideanSpace 𝕜 ι) p μ)) :=
    Lp.surjective_inclusionInDoubleDual hp1 hp_top
  let f : ℕ → Lp (EuclideanSpace 𝕜 ι) p μ := fun n ↦ (hF n).toLp (F n)
  have hf_norm : ∀ n, ‖f n‖ = lpNorm (F n) p μ := fun n ↦ by
    rw [Lp.norm_def, eLpNorm_congr_ae (hF n).coeFn_toLp, lpNorm]
  have hcomp : IsCompact
      (toWeakSpace 𝕜 (Lp (EuclideanSpace 𝕜 ι) p μ) '' Metric.closedBall 0 M) :=
    TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 M
  have hseq : IsSeqCompact
      (toWeakSpace 𝕜 (Lp (EuclideanSpace 𝕜 ι) p μ) '' Metric.closedBall 0 M) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcomp
  obtain ⟨w₀, ⟨f₀, -, rfl⟩, φ, hφ, htend⟩ := hseq
    (x := fun n ↦ toWeakSpace 𝕜 (Lp (EuclideanSpace 𝕜 ι) p μ) (f n))
    (fun n ↦ mem_image_of_mem _ (by
      simpa [Metric.mem_closedBall, dist_zero_right, hf_norm n] using hbdd n))
  refine ⟨φ, (f₀ : α → EuclideanSpace 𝕜 ι), hφ, Lp.memLp f₀, ?_, ?_⟩
  · intro M' hM'
    have hclosed : IsClosed
        (toWeakSpace 𝕜 (Lp (EuclideanSpace 𝕜 ι) p μ) '' Metric.closedBall 0 M') :=
      (TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 M').isClosed
    have hmem : toWeakSpace 𝕜 (Lp (EuclideanSpace 𝕜 ι) p μ) f₀ ∈
        toWeakSpace 𝕜 (Lp (EuclideanSpace 𝕜 ι) p μ) '' Metric.closedBall 0 M' :=
      hclosed.mem_of_tendsto htend (Eventually.of_forall fun k ↦
        mem_image_of_mem _ (by
          simpa [Metric.mem_closedBall, dist_zero_right, hf_norm (φ k)] using hM' (φ k)))
    obtain ⟨g₀, hg₀, hEq⟩ := hmem
    have hf₀_eq : f₀ = g₀ := ((toWeakSpace 𝕜 _).injective hEq).symm
    rw [lpNorm, ← Lp.norm_def, hf₀_eq]
    simpa [Metric.mem_closedBall, dist_zero_right] using hg₀
  · intro Ψ hΨ
    let Λ : StrongDual 𝕜 (Lp (EuclideanSpace 𝕜 ι) p μ) :=
      ∑ i : ι, (MeasureTheory.Lp.toDual 𝕜 μ p' p ((memLp_coord_euclidean hΨ i).toLp _)).comp
        ((EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).compLpL p μ)
    have hΛ_apply : ∀ (G : α → EuclideanSpace 𝕜 ι) (hG : MemLp G p μ),
        Λ (hG.toLp G) = ∫ x, ∑ i : ι, G x i * Ψ x i ∂μ := fun G hG ↦ by
      have hterm : ∀ i : ι,
          MeasureTheory.Lp.toDual 𝕜 μ p' p ((memLp_coord_euclidean hΨ i).toLp _)
            (((EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).compLpL p μ)
              (hG.toLp G)) =
          ∫ x, G x i * Ψ x i ∂μ := fun i ↦ by
        rw [MeasureTheory.Lp.toDual_apply]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_coord_euclidean hΨ i).coeFn_toLp,
          (EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).coeFn_compLpL (hG.toLp G),
          hG.coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, h3, PiLp.proj_apply, mul_comm]
      have hint : ∀ i : ι, Integrable (fun x ↦ G x i * Ψ x i) μ := fun i ↦
        (integrable_and_norm_integral_mul_le hq (memLp_coord_euclidean hG i)
          (memLp_coord_euclidean hΨ i)).1
      simp only [Λ, sum_apply, ContinuousLinearMap.comp_apply, hterm]
      rw [← integral_finsetSum Finset.univ fun i _ ↦ hint i]
    have hΛ_f₀ : Λ f₀ = ∫ x, ∑ i : ι, f₀ x i * Ψ x i ∂μ := by
      have hto : (Lp.memLp f₀).toLp f₀ = f₀ := Lp.toLp_coeFn f₀ (Lp.memLp f₀)
      simpa only [hto] using hΛ_apply f₀ (Lp.memLp f₀)
    have hcont : Continuous (fun w : WeakSpace 𝕜 (Lp (EuclideanSpace 𝕜 ι) p μ) ↦
        Λ ((toWeakSpace 𝕜 (Lp (EuclideanSpace 𝕜 ι) p μ)).symm w)) :=
      WeakBilin.eval_continuous (topDualPairing 𝕜 (Lp (EuclideanSpace 𝕜 ι) p μ)).flip Λ
    have htendΛ := (hcont.tendsto _).comp htend
    simpa only [Function.comp_def, LinearEquiv.symm_apply_apply, hΛ_f₀, f,
      hΛ_apply (F _) (hF _)] using htendΛ

end ReflexiveWeakCompactness

end PaperLib.MeasureTheory.Lp

end
