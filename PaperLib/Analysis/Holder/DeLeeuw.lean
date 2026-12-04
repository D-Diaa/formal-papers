/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Holder.Little
public import PaperLib.MeasureTheory.Measure.ComplexRieszMarkov

import PaperLib.Analysis.Holder.Extension
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.Topology.MetricSpace.Holder

/-!
# de Leeuw's Integral Representation for Little Hölder Duals

This module establishes de Leeuw's integral representation theorem for bounded complex-linear
functionals on the little Hölder space `TauCeti.HolderSpace.littleHolder α K ℂ` over a compact
metric space `K`:

1. **Difference-quotient kernel and embedding**: `HolderSpace.diffQuotKernel` sends
   `f : X → ℂ` and `(z, w) : X × X` to `(f z - f w) / dist z w ^ α` off the diagonal and `0` on
   the diagonal. When `f ∈ littleHolder α K ℂ` on a compact metric space `K`, this kernel is
   continuous on `K × K`, giving the continuous `ℝ`-linear map `HolderSpace.diffQuotCLM`
   into `C(K × K, ℂ)` and the topological embedding `HolderSpace.deLeeuwEmbed` into
   `C(K, ℂ) × C(K × K, ℂ)` satisfying `‖f‖ ≤ 2 * ‖deLeeuwEmbed α K f‖`.
2. **General de Leeuw representation**: via real Hahn–Banach extension
   (`exists_extension_norm_eq`), complexification, and
   `exists_complexMeasure_integralContinuousMap_eq`,
   every bounded `ℂ`-linear functional `L` on `littleHolder α K ℂ` is represented by a complex
   Borel measure `ν` on `K` and an off-diagonal complex Borel measure `μ₀` on `K × K`
   (`HolderSpace.exists_deLeeuw_representation`).
3. **Annihilating-constants kernel representation**: when `L 1 = 0`, absorbing `ν` into `K × {x}`
   against the weight `dist z x ^ α` and applying `ComplexMeasure.antisymmetrizeAxis` produces a
   complex Borel measure `μ` on `K × K` vanishing on both `Set.diagonal K` and `{x} ×ˢ Set.univ`
   that represents `L` purely through `diffQuotKernel`
   (`HolderSpace.exists_deLeeuw_kernel_representation`).
4. **Concrete witness**: on `K = Set.Icc (0 : ℝ) 1`, the evaluation difference `f ↦ f 1 - f 0` on
   `littleHolder (1 / 2) K ℂ` satisfies the complex-linearity and `L 1 = 0` hypotheses and is
   explicitly represented by `VectorMeasure.dirac (⟨1, _⟩, ⟨0, _⟩) 1`.

## Main declarations

* `HolderSpace.const_mul_mem_littleHolder`, `HolderSpace.one_mem_littleHolder`: closure of
  `littleHolder` under constant multiplication and `1` in a unital normed real algebra.
* `HolderSpace.diffQuotKernel`: the `α`-difference-quotient kernel vanishing on the
  diagonal, with `diffQuotKernel_def`, `diffQuotKernel_self`, `diffQuotKernel_swap`,
  `norm_diffQuotKernel_le`, and `continuous_diffQuotKernel`.
* `HolderSpace.diffQuotCLM`: the continuous `ℝ`-linear difference-quotient map
  `littleHolder α K ℂ →L[ℝ] C(K × K, ℂ)`, with `diffQuotCLM_apply`, `norm_diffQuotCLM_le_one`,
  `norm_diffQuotCLM_eq_nnHolderNorm`, and `diffQuotCLM_const_mul`.
* `HolderSpace.deLeeuwEmbed`: the injective continuous `ℝ`-linear embedding
  `littleHolder α K ℂ →L[ℝ] C(K, ℂ) × C(K × K, ℂ)`, with `norm_deLeeuwEmbed_le`,
  `norm_le_two_mul_deLeeuwEmbed`, and `deLeeuwEmbed_injective`.
* `HolderSpace.exists_deLeeuw_representation`: general integral representation on
  `littleHolder α K ℂ` by `ν : ComplexMeasure K` and off-diagonal `μ₀ : ComplexMeasure (K × K)`.
* `HolderSpace.exists_deLeeuw_kernel_representation`: kernel-only integral representation
  with zero variation on `Set.diagonal K` and `{x} ×ˢ Set.univ` when `L 1 = 0`.
* `HolderSpace.unitIntervalEvalDiff`,
  `HolderSpace.unitIntervalEvalDiff_eq_integral_dirac`: concrete non-zero witness on
  `Set.Icc (0 : ℝ) 1`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal

namespace HolderSpace

/-! ### 1. Constant multiplication in `littleHolder` and the difference-quotient kernel -/

section Kernel

/-- Multiplying an element of `littleHolder α X A` on the left by a constant preserves
`littleHolder`. -/
theorem const_mul_mem_littleHolder {α : ℝ≥0} {X A : Type*} [MetricSpace X]
    [NormedRing A] [NormedAlgebra ℝ A] (c : A) {f : TauCeti.HolderSpace α X A}
    (hf : f ∈ TauCeti.HolderSpace.littleHolder α X A) :
    TauCeti.HolderSpace.const c * f ∈ TauCeti.HolderSpace.littleHolder α X A := by
  have hc : TauCeti.HolderSpace.const (α := α) (X := X) c ∈
      TauCeti.HolderSpace.littleHolderSubalgebra α X A := by
    rw [TauCeti.HolderSpace.mem_littleHolderSubalgebra_iff]
    have hcoe : (TauCeti.HolderSpace.const (α := α) (X := X) c : X → A) = fun _ ↦ c :=
      funext (TauCeti.HolderSpace.const_apply c)
    rw [hcoe]
    exact TauCeti.memLittleHolder_const c
  have hf' : f ∈ TauCeti.HolderSpace.littleHolderSubalgebra α X A := by
    rwa [← SetLike.mem_coe, TauCeti.HolderSpace.coe_littleHolderSubalgebra, SetLike.mem_coe]
  have hmul := (TauCeti.HolderSpace.littleHolderSubalgebra α X A).mul_mem hc hf'
  rwa [← SetLike.mem_coe, TauCeti.HolderSpace.coe_littleHolderSubalgebra, SetLike.mem_coe] at hmul

/-- The `α`-difference-quotient kernel `D_α f (z, w)`: equal to `(f z - f w) / dist z w ^ α` off
the diagonal and `0` on the diagonal. -/
def diffQuotKernel (α : ℝ≥0) {X : Type*} [PseudoMetricSpace X] (f : X → ℂ) (p : X × X) : ℂ :=
  @ite ℂ (p.1 = p.2) (Classical.propDecidable _) 0
    ((f p.1 - f p.2) / ((dist p.1 p.2 ^ (α : ℝ) : ℝ) : ℂ))

/-- Defining formula for `diffQuotKernel`. -/
theorem diffQuotKernel_def (α : ℝ≥0) {X : Type*} [PseudoMetricSpace X] (f : X → ℂ) (p : X × X) :
    diffQuotKernel α f p =
      @ite ℂ (p.1 = p.2) (Classical.propDecidable _) 0
        ((f p.1 - f p.2) / ((dist p.1 p.2 ^ (α : ℝ) : ℝ) : ℂ)) := by
  rw [diffQuotKernel]

/-- On the diagonal, `diffQuotKernel` vanishes. -/
@[simp]
theorem diffQuotKernel_self (α : ℝ≥0) {X : Type*} [PseudoMetricSpace X] (f : X → ℂ) (z : X) :
    diffQuotKernel α f (z, z) = 0 := by
  simp [diffQuotKernel_def]

/-- Off the diagonal, `diffQuotKernel` is the `α`-difference quotient. -/
theorem diffQuotKernel_of_ne {α : ℝ≥0} {X : Type*} [PseudoMetricSpace X] {f : X → ℂ} {z w : X}
    (h : z ≠ w) :
    diffQuotKernel α f (z, w) = (f z - f w) / ((dist z w ^ (α : ℝ) : ℝ) : ℂ) := by
  simp [diffQuotKernel_def, h]

/-- Swapping coordinates negates `diffQuotKernel`. -/
theorem diffQuotKernel_swap (α : ℝ≥0) {X : Type*} [PseudoMetricSpace X] (f : X → ℂ) (z w : X) :
    diffQuotKernel α f (w, z) = -diffQuotKernel α f (z, w) := by
  by_cases h : w = z
  · subst h
    simp
  · have h' : z ≠ w := fun hzw ↦ h hzw.symm
    rw [diffQuotKernel_of_ne h, diffQuotKernel_of_ne h', dist_comm w z, ← neg_div, neg_sub]

/-- For `f : TauCeti.HolderSpace α X ℂ`, the difference-quotient kernel is uniformly bounded by the
`α`-Hölder seminorm `nnHolderNorm α (f : X → ℂ)`. -/
theorem norm_diffQuotKernel_le {α : ℝ≥0} {X : Type*} [MetricSpace X]
    (f : TauCeti.HolderSpace α X ℂ) (p : X × X) :
    ‖diffQuotKernel α (f : X → ℂ) p‖ ≤ nnHolderNorm α (f : X → ℂ) := by
  by_cases h : p.1 = p.2
  · have hp : p = (p.1, p.1) := Prod.ext rfl h.symm
    rw [hp, diffQuotKernel_self]
    simp
  · have hp : diffQuotKernel α (f : X → ℂ) p =
        (f p.1 - f p.2) / ((dist p.1 p.2 ^ (α : ℝ) : ℝ) : ℂ) :=
      diffQuotKernel_of_ne h
    rw [hp, norm_div, Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 < dist p.1 p.2 ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.2 h) _
    rw [abs_of_pos hpos, div_le_iff₀ hpos]
    simpa only [dist_eq_norm] using f.holderWith.dist_le p.1 p.2

/-- If `f ∈ TauCeti.HolderSpace.littleHolder α X ℂ` on a metric space `X`, then
`diffQuotKernel α (f : X → ℂ)` is continuous on `X × X`. -/
theorem continuous_diffQuotKernel {α : ℝ≥0} {X : Type*} [MetricSpace X]
    {f : TauCeti.HolderSpace α X ℂ} (hf : f ∈ TauCeti.HolderSpace.littleHolder α X ℂ) :
    Continuous (diffQuotKernel α (f : X → ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  by_cases h : p₀.1 = p₀.2
  · have hp₀ : p₀ = (p₀.1, p₀.1) := Prod.ext rfl h.symm
    have hval : diffQuotKernel α (f : X → ℂ) p₀ = 0 := by
      rw [hp₀, diffQuotKernel_self]
    rw [ContinuousAt, hval, Metric.tendsto_nhds]
    intro ε hε
    rw [TauCeti.HolderSpace.mem_littleHolder_iff, TauCeti.memLittleHolder_iff] at hf
    obtain ⟨δ, hδ, hloc⟩ := hf (ε / 2) (half_pos hε)
    have hdist_cont : Continuous (fun p : X × X ↦ dist p.1 p.2) :=
      continuous_fst.dist continuous_snd
    have hev : ∀ᶠ p in 𝓝 p₀, dist p.1 p.2 < δ := by
      have hp₀_lt : dist p₀.1 p₀.2 < δ := by simp [h, hδ]
      exact hdist_cont.continuousAt.eventually (gt_mem_nhds hp₀_lt)
    filter_upwards [hev] with p hp
    rw [dist_zero_right]
    by_cases hp_eq : p.1 = p.2
    · have hp' : p = (p.1, p.1) := Prod.ext rfl hp_eq.symm
      rw [hp', diffQuotKernel_self, norm_zero]
      exact hε
    · rw [show p = (p.1, p.2) from rfl, diffQuotKernel_of_ne hp_eq, norm_div, Complex.norm_real,
        Real.norm_eq_abs]
      have hpos : 0 < dist p.1 p.2 ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.2 hp_eq) _
      rw [abs_of_pos hpos]
      have hle : dist (f p.1) (f p.2) ≤ ε / 2 * dist p.1 p.2 ^ (α : ℝ) := hloc p.1 p.2 hp
      rw [dist_eq_norm] at hle
      exact ((div_le_iff₀ hpos).2 hle).trans_lt (half_lt_self hε)
  · have hopen : IsOpen {p : X × X | p.1 ≠ p.2} := isClosed_diagonal.isOpen_compl
    have hp₀_mem : p₀ ∈ {p : X × X | p.1 ≠ p.2} := h
    have hcont_quot : ContinuousAt
        (fun p : X × X ↦ (f p.1 - f p.2) / ((dist p.1 p.2 ^ (α : ℝ) : ℝ) : ℂ)) p₀ := by
      have hnum : ContinuousAt (fun p : X × X ↦ f p.1 - f p.2) p₀ :=
        (f.continuous.comp continuous_fst).continuousAt.sub
          (f.continuous.comp continuous_snd).continuousAt
      have hden_real : ContinuousAt (fun p : X × X ↦ dist p.1 p.2 ^ (α : ℝ)) p₀ :=
        ((Real.continuous_rpow_const α.coe_nonneg).comp
          (continuous_fst.dist continuous_snd)).continuousAt
      have hden : ContinuousAt (fun p : X × X ↦ ((dist p.1 p.2 ^ (α : ℝ) : ℝ) : ℂ)) p₀ :=
        Complex.continuous_ofReal.continuousAt.comp hden_real
      have hden_ne : ((dist p₀.1 p₀.2 ^ (α : ℝ) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.rpow_pos_of_pos (dist_pos.2 h) _).ne'
      exact hnum.div hden hden_ne
    refine hcont_quot.congr (Filter.eventually_of_mem (hopen.mem_nhds hp₀_mem) fun p hp ↦ ?_)
    exact (diffQuotKernel_of_ne hp).symm

end Kernel

/-! ### 2. The difference-quotient continuous linear map and de Leeuw embedding -/

section Embedding

variable (α : ℝ≥0) (K : Type*) [MetricSpace K] [CompactSpace K]

/-- The continuous `ℝ`-linear map sending `f ∈ TauCeti.HolderSpace.littleHolder α K ℂ` to its
continuous `α`-difference quotient in `C(K × K, ℂ)`. -/
def diffQuotCLM : TauCeti.HolderSpace.littleHolder α K ℂ →L[ℝ] C(K × K, ℂ) :=
  LinearMap.mkContinuous
    { toFun f := ⟨diffQuotKernel α (f.1 : K → ℂ), continuous_diffQuotKernel f.2⟩
      map_add' f g := by
        ext p
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        by_cases hp : p.1 = p.2
        · have hp' : p = (p.1, p.1) := Prod.ext rfl hp.symm
          rw [hp', diffQuotKernel_self, diffQuotKernel_self, diffQuotKernel_self, add_zero]
        · rw [show p = (p.1, p.2) from rfl, diffQuotKernel_of_ne hp, diffQuotKernel_of_ne hp,
            diffQuotKernel_of_ne hp, ← add_div]
          simp only [Submodule.coe_add, TauCeti.HolderSpace.add_apply]
          ring
      map_smul' c f := by
        ext p
        simp only [ContinuousMap.coe_mk, RingHom.id_apply, ContinuousMap.smul_apply]
        by_cases hp : p.1 = p.2
        · have hp' : p = (p.1, p.1) := Prod.ext rfl hp.symm
          rw [hp', diffQuotKernel_self, diffQuotKernel_self, smul_zero]
        · rw [show p = (p.1, p.2) from rfl, diffQuotKernel_of_ne hp, diffQuotKernel_of_ne hp]
          simp only [SetLike.val_smul, TauCeti.HolderSpace.smul_apply, Complex.real_smul,
            ← mul_sub, mul_div_assoc] }
    1 fun f ↦ by
      rw [one_mul]
      refine ContinuousMap.norm_le _ (norm_nonneg f) |>.2 fun p ↦ ?_
      have h1 := norm_diffQuotKernel_le f.1 p
      have h2 := f.1.nnHolderNorm_le
      rw [TauCeti.HolderSpace.coe_toBoundedContinuousFunction] at h2
      exact h1.trans (h2.trans_eq (Submodule.norm_coe f))

variable {α K}

@[simp]
theorem diffQuotCLM_apply (f : TauCeti.HolderSpace.littleHolder α K ℂ) (p : K × K) :
    diffQuotCLM α K f p = diffQuotKernel α (f.1 : K → ℂ) p := by
  rw [diffQuotCLM]
  rfl

/-- The difference-quotient operator `diffQuotCLM α K` has operator norm at most `1`. -/
theorem norm_diffQuotCLM_le_one : ‖diffQuotCLM α K‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Multiplication by a complex constant `c : ℂ` on `TauCeti.HolderSpace.littleHolder α K ℂ`
corresponds to scalar multiplication by `c` under `diffQuotCLM α K`. -/
theorem diffQuotCLM_const_mul (c : ℂ) (f : TauCeti.HolderSpace.littleHolder α K ℂ) :
    diffQuotCLM α K ⟨TauCeti.HolderSpace.const c * f.1, const_mul_mem_littleHolder c f.2⟩ =
      c • diffQuotCLM α K f := by
  ext p
  simp only [diffQuotCLM_apply, ContinuousMap.smul_apply, smul_eq_mul]
  by_cases hp : p.1 = p.2
  · have hp' : p = (p.1, p.1) := Prod.ext rfl hp.symm
    rw [hp', diffQuotKernel_self, diffQuotKernel_self, mul_zero]
  · rw [show p = (p.1, p.2) from rfl, diffQuotKernel_of_ne hp, diffQuotKernel_of_ne hp]
    simp only [TauCeti.HolderSpace.mul_apply, TauCeti.HolderSpace.const_apply, ← mul_sub,
      mul_div_assoc]

private lemma norm_diffQuotCLM_eq_nnHolderNorm (f : TauCeti.HolderSpace.littleHolder α K ℂ) :
    ‖diffQuotCLM α K f‖ = (nnHolderNorm α (f.1 : K → ℂ) : ℝ) := by
  refine le_antisymm ?_ ?_
  · refine ContinuousMap.norm_le _ NNReal.zero_le_coe |>.2 fun p ↦ ?_
    rw [diffQuotCLM_apply]
    exact norm_diffQuotKernel_le f.1 p
  · have hhol : HolderWith ‖diffQuotCLM α K f‖₊ α (f.1 : K → ℂ) := by
      rw [← holderOnWith_univ]
      refine HolderOnWith.of_dist_le fun z _ w _ ↦ ?_
      by_cases hzw : z = w
      · subst hzw
        simp only [dist_self]
        positivity
      · have hpt : ‖diffQuotCLM α K f (z, w)‖ ≤ ‖diffQuotCLM α K f‖ :=
          (diffQuotCLM α K f).norm_coe_le_norm (z, w)
        rw [diffQuotCLM_apply, diffQuotKernel_of_ne hzw, norm_div, Complex.norm_real,
          Real.norm_eq_abs] at hpt
        have hpos : 0 < dist z w ^ (α : ℝ) := Real.rpow_pos_of_pos (dist_pos.2 hzw) _
        rw [abs_of_pos hpos, div_le_iff₀ hpos] at hpt
        simpa [dist_eq_norm] using hpt
    exact_mod_cast hhol.nnholderNorm_le

private lemma norm_continuousMap_coe_eq (f : TauCeti.HolderSpace.littleHolder α K ℂ) :
    ‖(⟨f.1, f.1.continuous⟩ : C(K, ℂ))‖ = ‖f.1.toBoundedContinuousFunction‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousMap.norm_le _ (norm_nonneg _) |>.2 fun z ↦ ?_
    simpa using f.1.toBoundedContinuousFunction.norm_coe_le_norm z
  · refine BoundedContinuousFunction.norm_le (norm_nonneg _) |>.2 fun z ↦ ?_
    simpa using (⟨f.1, f.1.continuous⟩ : C(K, ℂ)).norm_coe_le_norm z

variable (α K) in
/-- The de Leeuw topological embedding `f ↦ (f, D_α f)` from
`TauCeti.HolderSpace.littleHolder α K ℂ` into `C(K, ℂ) × C(K × K, ℂ)`. -/
def deLeeuwEmbed : TauCeti.HolderSpace.littleHolder α K ℂ →L[ℝ] C(K, ℂ) × C(K × K, ℂ) :=
  ContinuousLinearMap.prod
    (LinearMap.mkContinuous
      { toFun f := ⟨f.1, f.1.continuous⟩
        map_add' f g := by ext z; simp
        map_smul' c f := by ext z; simp }
      1 fun f ↦ by
        rw [one_mul]
        change ‖(⟨f.1, f.1.continuous⟩ : C(K, ℂ))‖ ≤ ‖f‖
        rw [norm_continuousMap_coe_eq]
        exact f.1.norm_toBoundedContinuousFunction_le)
    (diffQuotCLM α K)

@[simp]
theorem deLeeuwEmbed_apply (f : TauCeti.HolderSpace.littleHolder α K ℂ) :
    deLeeuwEmbed α K f = (⟨f.1, f.1.continuous⟩, diffQuotCLM α K f) := by
  rw [deLeeuwEmbed]
  rfl

/-- The de Leeuw embedding does not increase the norm: `‖deLeeuwEmbed α K f‖ ≤ ‖f‖`. -/
theorem norm_deLeeuwEmbed_le (f : TauCeti.HolderSpace.littleHolder α K ℂ) :
    ‖deLeeuwEmbed α K f‖ ≤ ‖f‖ := by
  rw [deLeeuwEmbed_apply, Prod.norm_def, norm_continuousMap_coe_eq,
    norm_diffQuotCLM_eq_nnHolderNorm, ← Submodule.norm_coe f, TauCeti.HolderSpace.norm_def f.1,
    TauCeti.HolderSpace.coe_toBoundedContinuousFunction]
  exact max_le (le_add_of_nonneg_right NNReal.zero_le_coe)
    (le_add_of_nonneg_left (norm_nonneg _))

/-- The `HolderSpace` norm on `littleHolder α K ℂ` is bounded by twice the norm of its de Leeuw
embedding: `‖f‖ ≤ 2 * ‖deLeeuwEmbed α K f‖`. -/
theorem norm_le_two_mul_deLeeuwEmbed (f : TauCeti.HolderSpace.littleHolder α K ℂ) :
    ‖f‖ ≤ 2 * ‖deLeeuwEmbed α K f‖ := by
  rw [deLeeuwEmbed_apply, Prod.norm_def, norm_continuousMap_coe_eq,
    norm_diffQuotCLM_eq_nnHolderNorm, ← Submodule.norm_coe f, TauCeti.HolderSpace.norm_def f.1,
    TauCeti.HolderSpace.coe_toBoundedContinuousFunction]
  linarith [le_max_left ‖f.1.toBoundedContinuousFunction‖ (nnHolderNorm α (f.1 : K → ℂ) : ℝ),
    le_max_right ‖f.1.toBoundedContinuousFunction‖ (nnHolderNorm α (f.1 : K → ℂ) : ℝ)]

/-- The de Leeuw embedding `littleHolder α K ℂ →L[ℝ] C(K, ℂ) × C(K × K, ℂ)` is injective. -/
theorem deLeeuwEmbed_injective : Function.Injective (deLeeuwEmbed α K) := by
  intro f g hfg
  apply Subtype.ext
  apply TauCeti.HolderSpace.ext
  intro z
  have h1 : (deLeeuwEmbed α K f).1 z = (deLeeuwEmbed α K g).1 z := by
    rw [hfg]
  simpa [deLeeuwEmbed_apply] using h1

end Embedding

/-! ### 3. General and kernel-only de Leeuw representation theorems -/

section Representation

private noncomputable def deLeeuwInv {α : ℝ≥0} {K : Type*} [MetricSpace K] [CompactSpace K] :
    LinearMap.range (deLeeuwEmbed α K).toLinearMap →L[ℝ]
      TauCeti.HolderSpace.littleHolder α K ℂ :=
  LinearMap.mkContinuous
    { toFun y := Classical.choose y.2
      map_add' y₁ y₂ := by
        apply deLeeuwEmbed_injective
        rw [map_add]
        have hy₁ : deLeeuwEmbed α K (Classical.choose y₁.2) = y₁.1 := Classical.choose_spec y₁.2
        have hy₂ : deLeeuwEmbed α K (Classical.choose y₂.2) = y₂.1 := Classical.choose_spec y₂.2
        have hy₁₂ : deLeeuwEmbed α K (Classical.choose (y₁ + y₂).2) = (y₁ + y₂).1 :=
          Classical.choose_spec (y₁ + y₂).2
        rw [hy₁, hy₂, hy₁₂, Submodule.coe_add]
      map_smul' c y := by
        apply deLeeuwEmbed_injective
        rw [map_smul]
        have hy : deLeeuwEmbed α K (Classical.choose y.2) = y.1 := Classical.choose_spec y.2
        have hcy : deLeeuwEmbed α K (Classical.choose (c • y).2) = (c • y).1 :=
          Classical.choose_spec (c • y).2
        rw [hy, hcy, SetLike.val_smul, RingHom.id_apply] }
    2 fun y ↦ by
      have hy : deLeeuwEmbed α K (Classical.choose y.2) = y.1 := Classical.choose_spec y.2
      change ‖Classical.choose y.2‖ ≤ 2 * ‖y‖
      calc
        ‖Classical.choose y.2‖ ≤ 2 * ‖deLeeuwEmbed α K (Classical.choose y.2)‖ :=
          norm_le_two_mul_deLeeuwEmbed _
        _ = 2 * ‖y‖ := by rw [hy, Submodule.norm_coe]

private lemma deLeeuwInv_apply_embed {α : ℝ≥0} {K : Type*} [MetricSpace K] [CompactSpace K]
    (f : TauCeti.HolderSpace.littleHolder α K ℂ)
    (hf : deLeeuwEmbed α K f ∈ LinearMap.range (deLeeuwEmbed α K).toLinearMap) :
    deLeeuwInv ⟨deLeeuwEmbed α K f, hf⟩ = f := by
  apply deLeeuwEmbed_injective
  exact Classical.choose_spec hf

private noncomputable def complexifyRealFunctional {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (Φℝ : StrongDual ℝ E) : StrongDual ℂ E :=
  LinearMap.mkContinuous
    { toFun p := (Φℝ p : ℂ) - Complex.I * (Φℝ (Complex.I • p) : ℂ)
      map_add' p q := by
        simp only [smul_add, map_add, Complex.ofReal_add]
        ring
      map_smul' c p := by
        have hcp : c • p = c.re • p + c.im • (Complex.I • p) := by
          calc
            c • p = ((c.re : ℂ) + c.im * Complex.I) • p := by
              congr 1
              apply Complex.ext <;> simp
            _ = (c.re : ℂ) • p + (c.im * Complex.I) • p := add_smul _ _ _
            _ = c.re • p + c.im • (Complex.I • p) := by
              rw [Complex.coe_smul, mul_smul, Complex.coe_smul]
        have hIcp : Complex.I • (c • p) = (-c.im) • p + c.re • (Complex.I • p) := by
          calc
            Complex.I • (c • p) = (Complex.I * c) • p := (mul_smul _ _ _).symm
            _ = (((-c.im : ℝ) : ℂ) + (c.re : ℂ) * Complex.I) • p := by
              congr 1
              apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
            _ = ((-c.im : ℝ) : ℂ) • p + ((c.re : ℂ) * Complex.I) • p := add_smul _ _ _
            _ = (-c.im) • p + c.re • (Complex.I • p) := by
              rw [Complex.coe_smul, mul_smul, Complex.coe_smul]
        have h1 : Φℝ (c • p) = c.re * Φℝ p + c.im * Φℝ (Complex.I • p) := by
          rw [hcp, Φℝ.map_add, Φℝ.map_smul, Φℝ.map_smul, smul_eq_mul, smul_eq_mul]
        have h2 : Φℝ (Complex.I • (c • p)) = (-c.im) * Φℝ p + c.re * Φℝ (Complex.I • p) := by
          rw [hIcp, Φℝ.map_add, Φℝ.map_smul, Φℝ.map_smul, smul_eq_mul, smul_eq_mul]
        rw [h1, h2]
        simp only [RingHom.id_apply, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
          smul_eq_mul]
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] }
    (2 * ‖Φℝ‖) fun p ↦ by
      have h1 : ‖(Φℝ p : ℂ)‖ ≤ ‖Φℝ‖ * ‖p‖ := by
        simpa [Complex.norm_real] using Φℝ.le_opNorm p
      have h2 : ‖Complex.I * (Φℝ (Complex.I • p) : ℂ)‖ ≤ ‖Φℝ‖ * ‖p‖ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
        simpa [norm_smul, Complex.norm_I] using Φℝ.le_opNorm (Complex.I • p)
      calc
        ‖(Φℝ p : ℂ) - Complex.I * (Φℝ (Complex.I • p) : ℂ)‖ ≤
            ‖(Φℝ p : ℂ)‖ + ‖Complex.I * (Φℝ (Complex.I • p) : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖Φℝ‖ * ‖p‖ + ‖Φℝ‖ * ‖p‖ := add_le_add h1 h2
        _ = 2 * ‖Φℝ‖ * ‖p‖ := by ring

private lemma complexifyRealFunctional_apply {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (Φℝ : StrongDual ℝ E) (p : E) :
    complexifyRealFunctional Φℝ p = (Φℝ p : ℂ) - Complex.I * (Φℝ (Complex.I • p) : ℂ) := rfl

private lemma deLeeuwEmbed_const_I_mul {α : ℝ≥0} {K : Type*} [MetricSpace K] [CompactSpace K]
    (f : TauCeti.HolderSpace.littleHolder α K ℂ) :
    deLeeuwEmbed α K
        ⟨TauCeti.HolderSpace.const Complex.I * f.1, const_mul_mem_littleHolder Complex.I f.2⟩ =
      Complex.I • deLeeuwEmbed α K f := by
  ext1
  · ext z
    simp [deLeeuwEmbed_apply, TauCeti.HolderSpace.const_apply]
  · change diffQuotCLM α K
        ⟨TauCeti.HolderSpace.const Complex.I * f.1, const_mul_mem_littleHolder Complex.I f.2⟩ =
      Complex.I • diffQuotCLM α K f
    exact diffQuotCLM_const_mul Complex.I f

/-- **General de Leeuw integral representation theorem.** Every bounded `ℂ`-linear functional `L`
on `TauCeti.HolderSpace.littleHolder α K ℂ` over a compact metric space `K` is represented by
integration against a complex Borel measure `ν` on `K` plus integration of `diffQuotKernel α f`
against an off-diagonal complex Borel measure `μ₀` on `K × K`. -/
theorem exists_deLeeuw_representation {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {α : ℝ≥0}
    (L : TauCeti.HolderSpace.littleHolder α K ℂ →L[ℝ] ℂ)
    (hI : ∀ f : TauCeti.HolderSpace.littleHolder α K ℂ,
      L ⟨TauCeti.HolderSpace.const Complex.I * f.1, const_mul_mem_littleHolder Complex.I f.2⟩ =
        Complex.I * L f) :
    ∃ (ν : ComplexMeasure K) (μ₀ : ComplexMeasure (K × K)),
      μ₀.variation (Set.diagonal K) = 0 ∧
      ∀ f : TauCeti.HolderSpace.littleHolder α K ℂ,
        L f = (∫ᵛ z, f.1 z ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) +
          ∫ᵛ p, diffQuotKernel α (f.1 : K → ℂ) p ∂[ContinuousLinearMap.mul ℝ ℂ; μ₀] := by
  let S := LinearMap.range (deLeeuwEmbed α K).toLinearMap
  let φ₀ : StrongDual ℝ S := Complex.reCLM.comp (L.comp deLeeuwInv)
  obtain ⟨Φℝ, hΦℝ, _⟩ := exists_extension_norm_eq S φ₀
  let Φℂ : StrongDual ℂ (C(K, ℂ) × C(K × K, ℂ)) := complexifyRealFunctional Φℝ
  have hΦℂ_emb : ∀ f : TauCeti.HolderSpace.littleHolder α K ℂ, Φℂ (deLeeuwEmbed α K f) = L f := by
    intro f
    have hmem : deLeeuwEmbed α K f ∈ S := ⟨f, rfl⟩
    let If : TauCeti.HolderSpace.littleHolder α K ℂ :=
      ⟨TauCeti.HolderSpace.const Complex.I * f.1, const_mul_mem_littleHolder Complex.I f.2⟩
    have hmemI : deLeeuwEmbed α K If ∈ S := ⟨If, rfl⟩
    have h1 : Φℝ (deLeeuwEmbed α K f) = (L f).re := by
      have h := hΦℝ ⟨deLeeuwEmbed α K f, hmem⟩
      change Φℝ (deLeeuwEmbed α K f) = (L (deLeeuwInv ⟨deLeeuwEmbed α K f, hmem⟩)).re at h
      rwa [deLeeuwInv_apply_embed f hmem] at h
    have h2 : Φℝ (Complex.I • deLeeuwEmbed α K f) = (Complex.I * L f).re := by
      have h := hΦℝ ⟨deLeeuwEmbed α K If, hmemI⟩
      change Φℝ (deLeeuwEmbed α K If) = (L (deLeeuwInv ⟨deLeeuwEmbed α K If, hmemI⟩)).re at h
      rw [deLeeuwInv_apply_embed If hmemI, hI f] at h
      rwa [← deLeeuwEmbed_const_I_mul f]
    rw [complexifyRealFunctional_apply, h1, h2]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  let Φ₁ : StrongDual ℂ C(K, ℂ) := Φℂ.comp (ContinuousLinearMap.inl ℂ C(K, ℂ) C(K × K, ℂ))
  let Φ₂ : StrongDual ℂ C(K × K, ℂ) := Φℂ.comp (ContinuousLinearMap.inr ℂ C(K, ℂ) C(K × K, ℂ))
  obtain ⟨ν, hν⟩ := exists_complexMeasure_integralContinuousMap_eq Φ₁
  obtain ⟨μ₀', hμ₀'⟩ := exists_complexMeasure_integralContinuousMap_eq Φ₂
  let μ₀ : ComplexMeasure (K × K) := μ₀'.restrictOffDiagonal
  refine ⟨ν, μ₀, μ₀'.variation_restrictOffDiagonal_diagonal, fun f ↦ ?_⟩
  have hsplit : (deLeeuwEmbed α K f) =
      ContinuousLinearMap.inl ℂ C(K, ℂ) C(K × K, ℂ) (deLeeuwEmbed α K f).1 +
        ContinuousLinearMap.inr ℂ C(K, ℂ) C(K × K, ℂ) (deLeeuwEmbed α K f).2 := by
    ext1 <;> simp
  have hΦ_split : Φℂ (deLeeuwEmbed α K f) =
      Φ₁ (deLeeuwEmbed α K f).1 + Φ₂ (deLeeuwEmbed α K f).2 := by
    conv_lhs => rw [hsplit]
    rw [map_add]
    rfl
  rw [← hΦℂ_emb f, hΦ_split, ← hν, ← hμ₀', VectorMeasure.integralContinuousMap_apply,
    VectorMeasure.integralContinuousMap_apply]
  have hfst : (deLeeuwEmbed α K f).1 = ⟨f.1, f.1.continuous⟩ := by
    simp [deLeeuwEmbed_apply]
  have hsnd : (deLeeuwEmbed α K f).2 = diffQuotCLM α K f := by
    simp [deLeeuwEmbed_apply]
  rw [hfst, hsnd]
  have hμ₀_eq :
      ∫ᵛ p, diffQuotCLM α K f p ∂[ContinuousLinearMap.mul ℝ ℂ; μ₀'] =
        ∫ᵛ p, diffQuotKernel α (f.1 : K → ℂ) p ∂[ContinuousLinearMap.mul ℝ ℂ; μ₀] := by
    have hcongr : (fun p ↦ diffQuotCLM α K f p) = diffQuotKernel α (f.1 : K → ℂ) :=
      funext (diffQuotCLM_apply f)
    rw [hcongr]
    exact (μ₀'.integral_mul_restrictOffDiagonal (diffQuotKernel_self α (f.1 : K → ℂ))).symm
  rw [hμ₀_eq]
  rfl

/-- **de Leeuw's kernel-only integral representation theorem.** Under the hypotheses of
`exists_deLeeuw_representation`, if `L 1 = 0` and `x : K`, then there exists a complex Borel
measure `μ` on `K × K` vanishing on both `Set.diagonal K` and `{x} ×ˢ Set.univ` such that
`L f = ∫ᵛ p, diffQuotKernel α f p ∂[ContinuousLinearMap.mul ℝ ℂ; μ]` for all
`f : TauCeti.HolderSpace.littleHolder α K ℂ`. -/
theorem exists_deLeeuw_kernel_representation {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {α : ℝ≥0}
    (L : TauCeti.HolderSpace.littleHolder α K ℂ →L[ℝ] ℂ)
    (hI : ∀ f : TauCeti.HolderSpace.littleHolder α K ℂ,
      L ⟨TauCeti.HolderSpace.const Complex.I * f.1, const_mul_mem_littleHolder Complex.I f.2⟩ =
        Complex.I * L f)
    (x : K)
    (h1 : L ⟨(1 : TauCeti.HolderSpace α K ℂ), by
      rw [TauCeti.HolderSpace.mem_littleHolder_iff,
        ← TauCeti.HolderSpace.mem_littleHolderSubalgebra_iff]
      exact (TauCeti.HolderSpace.littleHolderSubalgebra α K ℂ).one_mem⟩ = 0) :
    ∃ μ : ComplexMeasure (K × K),
      μ.variation (Set.diagonal K) = 0 ∧
      μ.variation ({x} ×ˢ Set.univ) = 0 ∧
      ∀ f : TauCeti.HolderSpace.littleHolder α K ℂ,
        L f = ∫ᵛ p, diffQuotKernel α (f.1 : K → ℂ) p ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  obtain ⟨ν, μ₀, _, hrep⟩ := exists_deLeeuw_representation L hI
  let fOne : TauCeti.HolderSpace.littleHolder α K ℂ := ⟨1, by
    rw [TauCeti.HolderSpace.mem_littleHolder_iff,
      ← TauCeti.HolderSpace.mem_littleHolderSubalgebra_iff]
    exact (TauCeti.HolderSpace.littleHolderSubalgebra α K ℂ).one_mem⟩
  have hν_univ : ν Set.univ = 0 := by
    have hrep1 := hrep fOne
    have hk1 : diffQuotKernel α (fOne.1 : K → ℂ) = 0 := by
      ext p
      by_cases hp : p.1 = p.2
      · have hp' : p = (p.1, p.1) := Prod.ext rfl hp.symm
        rw [hp', diffQuotKernel_self, Pi.zero_apply]
      · rw [show p = (p.1, p.2) from rfl, diffQuotKernel_of_ne hp]
        simp [fOne]
    have hcone : (fun z : K ↦ fOne.1 z) = fun _ ↦ (1 : ℂ) := by
      ext z
      simp [fOne]
    rw [h1, hk1, Pi.zero_def, VectorMeasure.integral_zero, add_zero, hcone,
      VectorMeasure.integral_const, ContinuousLinearMap.mul_apply', one_mul] at hrep1
    exact hrep1.symm
  let w : K → ℂ := fun z ↦ ((dist z x ^ (α : ℝ) : ℝ) : ℂ)
  have hw_cont : Continuous w :=
    Complex.continuous_ofReal.comp
      ((Real.continuous_rpow_const α.coe_nonneg).comp (continuous_id.dist continuous_const))
  let ν' : ComplexMeasure K := ν.restrict ({x} : Set K)ᶜ
  have hw_int : ν'.Integrable w := hw_cont.integrable_of_compactSpace
  let νw : ComplexMeasure K := ν'.withDensity w (ContinuousLinearMap.mul ℝ ℂ)
  let φ : K → K × K := fun z ↦ (z, x)
  have hφ_meas : Measurable φ := measurable_id.prodMk measurable_const
  let μ₁ : ComplexMeasure (K × K) := νw.map φ
  let μ : ComplexMeasure (K × K) := (μ₀ + μ₁).antisymmetrizeAxis x
  refine ⟨μ, ComplexMeasure.variation_antisymmetrizeAxis_diagonal _ x,
    ComplexMeasure.variation_antisymmetrizeAxis_fst_singleton _ x, fun f ↦ ?_⟩
  have hK_cont : Continuous (diffQuotKernel α (f.1 : K → ℂ)) := continuous_diffQuotKernel f.2
  have hK_int_sum : (μ₀ + μ₁).Integrable (diffQuotKernel α (f.1 : K → ℂ)) :=
    hK_cont.integrable_of_compactSpace
  have hK_int_μ₀ : μ₀.Integrable (diffQuotKernel α (f.1 : K → ℂ)) :=
    hK_cont.integrable_of_compactSpace
  have hK_int_μ₁ : μ₁.Integrable (diffQuotKernel α (f.1 : K → ℂ)) :=
    hK_cont.integrable_of_compactSpace
  have hint_μ :
      ∫ᵛ p, diffQuotKernel α (f.1 : K → ℂ) p ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
        (∫ᵛ p, diffQuotKernel α (f.1 : K → ℂ) p ∂[ContinuousLinearMap.mul ℝ ℂ; μ₀]) +
          ∫ᵛ p, diffQuotKernel α (f.1 : K → ℂ) p ∂[ContinuousLinearMap.mul ℝ ℂ; μ₁] := by
    rw [ComplexMeasure.integral_mul_antisymmetrizeAxis (μ₀ + μ₁) x hK_int_sum
      (diffQuotKernel_self α (f.1 : K → ℂ))
      (fun z w ↦ diffQuotKernel_swap α (f.1 : K → ℂ) w z),
      VectorMeasure.integral_add_vectorMeasure hK_int_μ₀ hK_int_μ₁]
  have hint_μ₁ :
      ∫ᵛ p, diffQuotKernel α (f.1 : K → ℂ) p ∂[ContinuousLinearMap.mul ℝ ℂ; μ₁] =
        ∫ᵛ z, f.1 z ∂[ContinuousLinearMap.mul ℝ ℂ; ν] := by
    have hmap :
        ∫ᵛ p, diffQuotKernel α (f.1 : K → ℂ) p ∂[ContinuousLinearMap.mul ℝ ℂ; μ₁] =
          ∫ᵛ z, diffQuotKernel α (f.1 : K → ℂ) (z, x) ∂[ContinuousLinearMap.mul ℝ ℂ; νw] :=
      VectorMeasure.integral_map hφ_meas hK_cont.aestronglyMeasurable
        ((hK_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_compactSpace)
    have hdens :
        ∫ᵛ z, diffQuotKernel α (f.1 : K → ℂ) (z, x) ∂[ContinuousLinearMap.mul ℝ ℂ; νw] =
          ∫ᵛ z, diffQuotKernel α (f.1 : K → ℂ) (z, x) * w z
            ∂[ContinuousLinearMap.mul ℝ ℂ; ν'] :=
      VectorMeasure.integral_withDensity_mul hw_int _
    have hprod :
        (fun z : K ↦ diffQuotKernel α (f.1 : K → ℂ) (z, x) * w z) =
          fun z : K ↦ f.1 z - f.1 x := by
      ext z
      by_cases hzx : z = x
      · subst hzx
        rw [diffQuotKernel_self, zero_mul, sub_self]
      · have hne : w z ≠ 0 := by
          dsimp only [w]
          exact_mod_cast (Real.rpow_pos_of_pos (dist_pos.2 hzx) _).ne'
        rw [diffQuotKernel_of_ne hzx]
        exact div_mul_cancel₀ _ hne
    have hrest :
        ∫ᵛ z, (f.1 z - f.1 x) ∂[ContinuousLinearMap.mul ℝ ℂ; ν'] =
          ∫ᵛ z, (f.1 z - f.1 x) ∂[ContinuousLinearMap.mul ℝ ℂ; ν] := by
      change ∫ᵛ z in ({x} : Set K)ᶜ, (f.1 z - f.1 x) ∂[ContinuousLinearMap.mul ℝ ℂ; ν] = _
      exact VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero
        (measurableSet_singleton x).compl fun z hz ↦ by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hz
          simp [hz]
    have hsub :
        ∫ᵛ z, (f.1 z - f.1 x) ∂[ContinuousLinearMap.mul ℝ ℂ; ν] =
          ∫ᵛ z, f.1 z ∂[ContinuousLinearMap.mul ℝ ℂ; ν] := by
      have hf_int : ν.Integrable (fun z : K ↦ f.1 z) :=
        f.1.continuous.integrable_of_compactSpace
      have hc_int : ν.Integrable (fun _ : K ↦ f.1 x) :=
        continuous_const.integrable_of_compactSpace
      have hint_sub :
          ∫ᵛ z, (((f.1 : K → ℂ) - fun _ : K ↦ f.1 x) z)
              ∂[ContinuousLinearMap.mul ℝ ℂ; ν] =
            (∫ᵛ z, f.1 z ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) -
              ∫ᵛ _ : K, f.1 x ∂[ContinuousLinearMap.mul ℝ ℂ; ν] :=
        VectorMeasure.integral_sub hf_int hc_int
      have hcongr :
          ∫ᵛ z, (f.1 z - f.1 x) ∂[ContinuousLinearMap.mul ℝ ℂ; ν] =
            ∫ᵛ z, (((f.1 : K → ℂ) - fun _ : K ↦ f.1 x) z)
              ∂[ContinuousLinearMap.mul ℝ ℂ; ν] := rfl
      rw [hcongr, hint_sub, VectorMeasure.integral_const, ContinuousLinearMap.mul_apply',
        hν_univ, mul_zero, sub_zero]
    rw [hmap, hdens, hprod, hrest, hsub]
  rw [hint_μ, hint_μ₁, add_comm]
  exact hrep f

end Representation

/-! ### 4. Concrete witness on `[0, 1]` -/

section Witness

/-- The evaluation difference `f ↦ f 1 - f 0` on
`TauCeti.HolderSpace.littleHolder (1 / 2) (Set.Icc 0 1) ℂ` as a continuous `ℝ`-linear functional. -/
def unitIntervalEvalDiff :
    TauCeti.HolderSpace.littleHolder (1 / 2) (Set.Icc (0 : ℝ) 1) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun f :=
        f.1 ⟨1, right_mem_Icc.2 zero_le_one⟩ - f.1 ⟨0, left_mem_Icc.2 zero_le_one⟩
      map_add' f g := by
        simp only [Submodule.coe_add, TauCeti.HolderSpace.add_apply]
        ring
      map_smul' c f := by
        simp only [RingHom.id_apply, SetLike.val_smul, TauCeti.HolderSpace.smul_apply,
          Complex.real_smul]
        ring }
    2 fun f ↦ by
      have h1 := f.1.norm_apply_le ⟨1, right_mem_Icc.2 zero_le_one⟩
      have h0 := f.1.norm_apply_le ⟨0, left_mem_Icc.2 zero_le_one⟩
      calc
        ‖f.1 ⟨1, right_mem_Icc.2 zero_le_one⟩ - f.1 ⟨0, left_mem_Icc.2 zero_le_one⟩‖ ≤
            ‖f.1 ⟨1, right_mem_Icc.2 zero_le_one⟩‖ +
              ‖f.1 ⟨0, left_mem_Icc.2 zero_le_one⟩‖ := norm_sub_le _ _
        _ ≤ ‖f.1‖ + ‖f.1‖ := add_le_add h1 h0
        _ = 2 * ‖f‖ := by rw [← Submodule.norm_coe f]; ring

@[simp]
theorem unitIntervalEvalDiff_apply
    (f : TauCeti.HolderSpace.littleHolder (1 / 2) (Set.Icc (0 : ℝ) 1) ℂ) :
    unitIntervalEvalDiff f =
      f.1 ⟨1, right_mem_Icc.2 zero_le_one⟩ - f.1 ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
  rw [unitIntervalEvalDiff]
  rfl

/-- On `Set.Icc (0 : ℝ) 1`, `unitIntervalEvalDiff` satisfies complex linearity (`hI`), annihilates
constants (`h1`), is non-zero (`f ↦ 1`), and is explicitly represented by
`VectorMeasure.dirac (⟨1, _⟩, ⟨0, _⟩) 1` against `diffQuotKernel` with vanishing variation on
`Set.diagonal` and `{0} ×ˢ Set.univ`. -/
theorem unitIntervalEvalDiff_eq_integral_dirac :
    (∀ f : TauCeti.HolderSpace.littleHolder (1 / 2) (Set.Icc (0 : ℝ) 1) ℂ,
      unitIntervalEvalDiff
        ⟨TauCeti.HolderSpace.const Complex.I * f.1, const_mul_mem_littleHolder Complex.I f.2⟩ =
        Complex.I * unitIntervalEvalDiff f) ∧
    unitIntervalEvalDiff
      ⟨(1 : TauCeti.HolderSpace (1 / 2) (Set.Icc (0 : ℝ) 1) ℂ), by
        rw [TauCeti.HolderSpace.mem_littleHolder_iff,
          ← TauCeti.HolderSpace.mem_littleHolderSubalgebra_iff]
        exact (TauCeti.HolderSpace.littleHolderSubalgebra (1 / 2)
          (Set.Icc (0 : ℝ) 1) ℂ).one_mem⟩ = 0 ∧
    (VectorMeasure.dirac
      ((⟨1, right_mem_Icc.2 zero_le_one⟩ : Set.Icc (0 : ℝ) 1),
        (⟨0, left_mem_Icc.2 zero_le_one⟩ : Set.Icc (0 : ℝ) 1)) (1 : ℂ)).variation
      (Set.diagonal (Set.Icc (0 : ℝ) 1)) = 0 ∧
    (VectorMeasure.dirac
      ((⟨1, right_mem_Icc.2 zero_le_one⟩ : Set.Icc (0 : ℝ) 1),
        (⟨0, left_mem_Icc.2 zero_le_one⟩ : Set.Icc (0 : ℝ) 1)) (1 : ℂ)).variation
      ({(⟨0, left_mem_Icc.2 zero_le_one⟩ : Set.Icc (0 : ℝ) 1)} ×ˢ Set.univ) = 0 ∧
    (∀ f : TauCeti.HolderSpace.littleHolder (1 / 2) (Set.Icc (0 : ℝ) 1) ℂ,
      unitIntervalEvalDiff f =
        ∫ᵛ p, diffQuotKernel (1 / 2) (f.1 : Set.Icc (0 : ℝ) 1 → ℂ) p
          ∂[ContinuousLinearMap.mul ℝ ℂ;
            VectorMeasure.dirac
              ((⟨1, right_mem_Icc.2 zero_le_one⟩ : Set.Icc (0 : ℝ) 1),
                (⟨0, left_mem_Icc.2 zero_le_one⟩ : Set.Icc (0 : ℝ) 1)) 1]) ∧
    ∃ f : TauCeti.HolderSpace.littleHolder (1 / 2) (Set.Icc (0 : ℝ) 1) ℂ,
      unitIntervalEvalDiff f = 1 := by
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.2 zero_le_one⟩
  have hne : x₁ ≠ x₀ := by
    intro h
    have hval : (x₁ : ℝ) = (x₀ : ℝ) := congrArg Subtype.val h
    norm_num [x₁, x₀] at hval
  have hdist : dist x₁ x₀ = 1 := by
    change |(1 : ℝ) - 0| = 1
    norm_num
  refine ⟨fun f ↦ ?_, ?_, ?_, ?_, fun f ↦ ?_, ?_⟩
  · simp [mul_sub]
  · simp
  · rw [VectorMeasure.variation_dirac, eNorm_one, one_smul,
      Measure.dirac_apply' _ measurableSet_diagonal]
    simp [Set.mem_diagonal_iff]
  · rw [VectorMeasure.variation_dirac, eNorm_one, one_smul,
      Measure.dirac_apply' _ ((measurableSet_singleton _).prod MeasurableSet.univ)]
    simp
  · rw [VectorMeasure.integral_dirac' (continuous_diffQuotKernel f.2).stronglyMeasurable,
      ContinuousLinearMap.mul_apply', mul_one, unitIntervalEvalDiff_apply]
    change f.1 x₁ - f.1 x₀ = diffQuotKernel (1 / 2) (f.1 : Set.Icc (0 : ℝ) 1 → ℂ) (x₁, x₀)
    rw [diffQuotKernel_of_ne hne, hdist]
    simp
  · refine ⟨⟨TauCeti.HolderSpace.compLeftL Complex.ofRealCLM unitIntervalCoord,
      TauCeti.HolderSpace.compLeftL_mem_littleHolder Complex.ofRealCLM
        unitIntervalCoord_mem_littleHolder⟩, ?_⟩
    simp

end Witness

end HolderSpace
