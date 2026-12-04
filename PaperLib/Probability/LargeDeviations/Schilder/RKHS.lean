module

public import PaperLib.Probability.LargeDeviations.Basic
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import TauCeti.Probability.LargeDeviations.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Bases

/-!
# Kernel Reproducing Kernel Hilbert Space and Schilder Rate Functional

This module constructs the reproducing kernel Hilbert space `ProbabilityTheory.KernelRKHSOn`
on `Icc a b` associated to a continuous symmetric positive-semidefinite covariance kernel
`κ : ℝ → ℝ → ℝ`, its canonical continuous injective linear embedding
`ProbabilityTheory.kernelRKHSOnEmb : KernelRKHSOn κ hκ a b →L[ℝ] C(Icc a b, ℝ)`, compactness of
closed-ball images (`ProbabilityTheory.isCompact_image_closedBall_kernelRKHSOnEmb`), and the
Schilder good rate function `ProbabilityTheory.schilderRate`.

## Main declarations

- `ProbabilityTheory.instMeasurableSpaceContinuousMapIcc`,
  `ProbabilityTheory.instBorelSpaceContinuousMapIcc`,
  `ProbabilityTheory.instCompleteSpaceContinuousMapIcc`.
- `ProbabilityTheory.restrictToIcc`, `ProbabilityTheory.restrictToIcc_def`,
  `ProbabilityTheory.restrictToIcc_apply`,
  `ProbabilityTheory.measurable_restrictToIcc_process`.
- `ProbabilityTheory.KernelRKHSOn`, `ProbabilityTheory.KernelRKHSOn.ext`,
  `ProbabilityTheory.kernel_kernelRKHSOn_apply`,
  `ProbabilityTheory.inner_kerFun_kernelRKHSOn`,
  `ProbabilityTheory.continuous_kernel_kernelRKHSOn`.
- `ProbabilityTheory.kernelRKHSOnEmb`, `ProbabilityTheory.kernelRKHSOnEmb_def`,
  `ProbabilityTheory.kernelRKHSOnEmb_apply`, `ProbabilityTheory.kernelRKHSOnEmb_injective`,
  `ProbabilityTheory.isCompact_image_closedBall_kernelRKHSOnEmb`.
- `ProbabilityTheory.schilderRate`, `ProbabilityTheory.schilderRate_def`,
  `ProbabilityTheory.schilderRate_apply_rkhs`, `ProbabilityTheory.schilderRate_zero`,
  `ProbabilityTheory.schilderRate_eq_top_of_not_mem_range`,
  `ProbabilityTheory.schilderRate_sublevel_eq`,
  `ProbabilityTheory.isGoodRateFunction_schilderRate`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace ProbabilityTheory

namespace Schilder

/-- Canonical Borel measurable space on `C(Icc a b, ℝ)`. -/
scoped instance instMeasurableSpaceContinuousMapIcc (a b : ℝ) :
    MeasurableSpace C(Icc a b, ℝ) :=
  borel C(Icc a b, ℝ)

/-- Canonical Borel space instance on `C(Icc a b, ℝ)`. -/
scoped instance instBorelSpaceContinuousMapIcc (a b : ℝ) :
    BorelSpace C(Icc a b, ℝ) :=
  ⟨rfl⟩

/-- Completeness of the uniform norm on `C(Icc a b, ℝ)`. -/
scoped instance instCompleteSpaceContinuousMapIcc (a b : ℝ) :
    CompleteSpace C(Icc a b, ℝ) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact (Icc a b) ℝ
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (e.isometry.uniformContinuous.comp_cauchySeq hf)
  have hlim : Tendsto (fun n ↦ e.symm (e (f n))) atTop (𝓝 (e.symm y)) :=
    (e.symm.continuous.tendsto y).comp hy
  exact ⟨e.symm y, by simpa using hlim⟩

end Schilder

open scoped ProbabilityTheory.Schilder

/-- Restricts a continuous real function `f : ℝ → ℝ` to `C(Icc a b, ℝ)`. -/
def restrictToIcc (a b : ℝ) (f : ℝ → ℝ) (hf : Continuous f) : C(Icc a b, ℝ) :=
  ⟨fun t : Icc a b ↦ f t, hf.comp continuous_subtype_val⟩

/-- Definitional expansion of `restrictToIcc`. -/
theorem restrictToIcc_def (a b : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    restrictToIcc a b f hf = ⟨fun t : Icc a b ↦ f t, hf.comp continuous_subtype_val⟩ := rfl

/-- Pointwise evaluation of `restrictToIcc`. -/
@[simp, grind =]
theorem restrictToIcc_apply (a b : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (t : Icc a b) :
    restrictToIcc a b f hf t = f t := rfl

private lemma measurable_of_preimage_closedBall {Ω : Type*} [MeasurableSpace Ω]
    {a b : ℝ} {f : Ω → C(Icc a b, ℝ)}
    (hf : ∀ (g : C(Icc a b, ℝ)) (r : ℝ), MeasurableSet (f ⁻¹' Metric.closedBall g r)) :
    Measurable f := by
  rw [measurable_iff_comap_le, (inferInstance : BorelSpace C(Icc a b, ℝ)).measurable_eq,
    MeasurableSpace.comap_le_iff_le_map]
  refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
  let dSeq : ℕ → C(Icc a b, ℝ) := TopologicalSpace.denseSeq C(Icc a b, ℝ)
  let S : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ | Metric.closedBall (dSeq p.1) (1 / ((p.2 : ℝ) + 1)) ⊆ U}
  have hU_eq : U = ⋃ p ∈ S, Metric.closedBall (dSeq p.1) (1 / ((p.2 : ℝ) + 1)) := by
    refine Subset.antisymm (fun x hxU ↦ ?_) (iUnion₂_subset fun p hp ↦ hp)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hxU
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hr)
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.1
      (TopologicalSpace.denseRange_denseSeq C(Icc a b, ℝ)) x _
      (by positivity : 0 < (1 : ℝ) / ((m : ℝ) + 1))
    refine mem_iUnion₂.2 ⟨(k, m), fun y hy ↦ hball ?_, ?_⟩
    · simp only [Metric.mem_closedBall, Metric.mem_ball] at hy hk ⊢
      have h2 : 1 / ((m : ℝ) + 1) < r / 2 := by simpa [Nat.cast_add, Nat.cast_one] using hm
      have hdx : dist (dSeq k) x < r / 2 := (dist_comm (dSeq k) x).trans_lt (hk.trans h2)
      have hdy : dist y (dSeq k) < r / 2 := hy.trans_lt h2
      exact (dist_triangle y (dSeq k) x).trans_lt (by linarith)
    · exact Metric.mem_closedBall.2 (dist_comm x (dSeq k) ▸ hk.le)
  change MeasurableSet (f ⁻¹' U)
  rw [hU_eq, preimage_iUnion₂]
  exact MeasurableSet.biUnion (to_countable S) fun p _ ↦ hf _ _

/-- Measurability of sample-path restriction `ω ↦ restrictToIcc a b (X · ω) (hX_cont ω)` for any
measurable stochastic process `X` with continuous paths. -/
theorem measurable_restrictToIcc_process {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} (hX_meas : ∀ t, Measurable (X t))
    (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω)) (a b : ℝ) :
    Measurable (fun ω ↦ restrictToIcc a b (X · ω) (hX_cont ω)) := by
  refine measurable_of_preimage_closedBall fun g r ↦ ?_
  by_cases hab : a ≤ b
  · rcases lt_or_ge r 0 with hr | hr
    · simp [Metric.closedBall_eq_empty.2 hr]
    · have hne : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩
      let tSeq : ℕ → Icc a b := TopologicalSpace.denseSeq (Icc a b)
      have hpre : (fun ω ↦ restrictToIcc a b (X · ω) (hX_cont ω)) ⁻¹' Metric.closedBall g r =
          ⋂ n : ℕ, {ω : Ω | ‖X (tSeq n).1 ω - g (tSeq n)‖ ≤ r} := by
        ext ω
        simp only [mem_preimage, Metric.mem_closedBall, dist_eq_norm,
          ContinuousMap.norm_le _ hr, ContinuousMap.sub_apply, restrictToIcc_apply,
          mem_iInter, mem_ofPred_eq]
        refine ⟨fun h n ↦ h (tSeq n), fun h t ↦ ?_⟩
        have hcont : Continuous (fun s : Icc a b ↦ ‖X s.1 ω - g s‖) :=
          ((hX_cont ω).comp continuous_subtype_val).sub g.continuous |>.norm
        have hcl : closure (Set.range tSeq) = Set.univ :=
          (TopologicalSpace.denseRange_denseSeq (Icc a b)).closure_range
        have hsub : closure (Set.range tSeq) ⊆ {s : Icc a b | ‖X s.1 ω - g s‖ ≤ r} :=
          isClosed_Iic.preimage hcont |>.closure_subset_iff.2 (Set.range_subset_iff.2 h)
        exact hsub (hcl ▸ Set.mem_univ t)
      rw [hpre]
      exact MeasurableSet.iInter fun n ↦
        measurableSet_le ((hX_meas (tSeq n).1).sub measurable_const).norm measurable_const
  · have hempty : IsEmpty (Icc a b) := ⟨fun t ↦ hab (t.2.1.trans t.2.2)⟩
    have hsub : Subsingleton C(Icc a b, ℝ) := ⟨fun _ _ ↦ ContinuousMap.ext isEmptyElim⟩
    have heq : ∀ ω, restrictToIcc a b (X · ω) (hX_cont ω) = g := fun _ ↦ Subsingleton.elim _ _
    by_cases hr : 0 ≤ r <;> simp [heq, hr]

/-- Operator-valued covariance kernel matrix on `Icc a b` associated to `κ`. -/
@[no_expose]
def kernelMatrixOn (κ : ℝ → ℝ → ℝ) (a b : ℝ) :
    Matrix (Icc a b) (Icc a b) (ℝ →L[ℝ] ℝ) :=
  Matrix.of fun s t ↦ ContinuousLinearMap.lsmul ℝ ℝ (κ s.1 t.1)

/-- Positive semidefiniteness of the operator-valued kernel matrix `kernelMatrixOn κ a b` on
`Icc a b`. -/
theorem posSemidef_kernelMatrixOn {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ) (a b : ℝ) :
    (kernelMatrixOn κ a b).PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext s t
    refine ext_inner_right ℝ fun w : ℝ ↦ ?_
    rw [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
    simp only [kernelMatrixOn, Matrix.of_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial]
    rw [hκ.symm s.1 t.1]
    ring
  · have hsub : IsCovarianceKernel (fun s t : Icc a b ↦ κ s.1 t.1) := hκ.comp Subtype.val
    have hpsd := (isCovarianceKernel_iff.1 hsub vv.support).dotProduct_mulVec_nonneg
      (fun i : vv.support ↦ vv i.1)
    simp only [RCLike.re_to_real, kernelMatrixOn, Matrix.of_apply, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul, Finsupp.sum, RCLike.inner_apply, conj_trivial]
    have hsum_eq :
        (∑ x ∈ vv.support, ∑ x' ∈ vv.support, vv x' * (κ x'.1 x.1 * vv x)) =
        star (fun i : vv.support ↦ vv i.1) ⬝ᵥ
          Matrix.mulVec (Matrix.of fun i j : vv.support ↦ κ i.1.1 j.1.1)
            (fun i : vv.support ↦ vv i.1) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial]
      rw [Finset.sum_comm, ← Finset.sum_coe_sort vv.support]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_coe_sort vv.support, Finset.mul_sum]
    exact hsum_eq ▸ hpsd

/-- Uniform structure on the pre-Hilbert space `RKHS.H₀ (kernelMatrixOn κ a b)`. -/
abbrev rkhsUniformSpace {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ) (a b : ℝ) :
    UniformSpace (RKHS.H₀ (kernelMatrixOn κ a b)) :=
  let _ : Fact (kernelMatrixOn κ a b).PosSemidef := ⟨posSemidef_kernelMatrixOn hκ a b⟩
  PseudoMetricSpace.toUniformSpace

/-- Reproducing kernel Hilbert space on `Icc a b` associated to a covariance kernel `κ`. -/
structure KernelRKHSOn (κ : ℝ → ℝ → ℝ) (hκ : IsCovarianceKernel κ) (a b : ℝ) : Type where
  /-- Underlying element of the completed RKHS `RKHS.OfKernel (kernelMatrixOn κ a b)`. -/
  toRaw : @UniformSpace.Completion (RKHS.H₀ (kernelMatrixOn κ a b)) (rkhsUniformSpace hκ a b)

theorem eq_of_toRaw_eq {κ : ℝ → ℝ → ℝ} {hκ : IsCovarianceKernel κ} {a b : ℝ}
    {f g : KernelRKHSOn κ hκ a b} (h : f.toRaw = g.toRaw) : f = g := by
  cases f; cases g; congr

noncomputable instance instNormedAddCommGroupKernelRKHSOn {κ : ℝ → ℝ → ℝ}
    (hκ : IsCovarianceKernel κ) (a b : ℝ) :
    NormedAddCommGroup (KernelRKHSOn κ hκ a b) :=
  let _ : Fact (kernelMatrixOn κ a b).PosSemidef := ⟨posSemidef_kernelMatrixOn hκ a b⟩
  { zero := ⟨0⟩
    add := fun f g ↦ ⟨f.toRaw + g.toRaw⟩
    neg := fun f ↦ ⟨-f.toRaw⟩
    sub := fun f g ↦ ⟨f.toRaw - g.toRaw⟩
    nsmul := fun n f ↦ ⟨n • f.toRaw⟩
    zsmul := fun z f ↦ ⟨z • f.toRaw⟩
    norm := fun f ↦ ‖f.toRaw‖
    dist := fun f g ↦ dist f.toRaw g.toRaw
    add_assoc := fun f g h ↦ eq_of_toRaw_eq (add_assoc f.toRaw g.toRaw h.toRaw)
    zero_add := fun f ↦ eq_of_toRaw_eq (zero_add f.toRaw)
    add_zero := fun f ↦ eq_of_toRaw_eq (add_zero f.toRaw)
    nsmul_zero := fun f ↦ eq_of_toRaw_eq (zero_nsmul f.toRaw)
    nsmul_succ := fun n f ↦ eq_of_toRaw_eq (succ_nsmul f.toRaw n)
    sub_eq_add_neg := fun f g ↦ eq_of_toRaw_eq (sub_eq_add_neg f.toRaw g.toRaw)
    zsmul_zero' := fun f ↦ eq_of_toRaw_eq (zero_zsmul f.toRaw)
    zsmul_succ' := fun n f ↦ eq_of_toRaw_eq (SubNegMonoid.zsmul_succ' n f.toRaw)
    zsmul_neg' := fun n f ↦ eq_of_toRaw_eq (SubNegMonoid.zsmul_neg' n f.toRaw)
    neg_add_cancel := fun f ↦ eq_of_toRaw_eq (neg_add_cancel f.toRaw)
    add_comm := fun f g ↦ eq_of_toRaw_eq (add_comm f.toRaw g.toRaw)
    dist_self := fun f ↦ dist_self f.toRaw
    dist_comm := fun f g ↦ dist_comm f.toRaw g.toRaw
    dist_triangle := fun f g h ↦ dist_triangle f.toRaw g.toRaw h.toRaw
    edist_dist := fun f g ↦ edist_dist f.toRaw g.toRaw
    eq_of_dist_eq_zero := fun h ↦ eq_of_toRaw_eq (eq_of_dist_eq_zero h)
    dist_eq := fun f g ↦ by
      change dist f.toRaw g.toRaw = ‖-f.toRaw + g.toRaw‖
      rw [dist_eq_norm, neg_add_eq_sub, norm_sub_rev] }

noncomputable instance instInnerProductSpaceKernelRKHSOn {κ : ℝ → ℝ → ℝ}
    (hκ : IsCovarianceKernel κ) (a b : ℝ) :
    InnerProductSpace ℝ (KernelRKHSOn κ hκ a b) :=
  let _ : Fact (kernelMatrixOn κ a b).PosSemidef := ⟨posSemidef_kernelMatrixOn hκ a b⟩
  { smul := fun r f ↦ ⟨r • f.toRaw⟩
    one_smul := fun f ↦ eq_of_toRaw_eq (one_smul ℝ f.toRaw)
    mul_smul := fun r s f ↦ eq_of_toRaw_eq (mul_smul r s f.toRaw)
    smul_zero := fun r ↦ eq_of_toRaw_eq (smul_zero r)
    smul_add := fun r f g ↦ eq_of_toRaw_eq (smul_add r f.toRaw g.toRaw)
    add_smul := fun r s f ↦ eq_of_toRaw_eq (add_smul r s f.toRaw)
    zero_smul := fun f ↦ eq_of_toRaw_eq (zero_smul ℝ f.toRaw)
    inner := fun f g ↦ ⟪f.toRaw, g.toRaw⟫_ℝ
    norm_smul_le := fun r f ↦ norm_smul_le r f.toRaw
    norm_sq_eq_re_inner := fun f ↦ norm_sq_eq_re_inner f.toRaw
    conj_inner_symm := fun f g ↦ inner_conj_symm (𝕜 := ℝ) f.toRaw g.toRaw
    add_left := fun f g h ↦ inner_add_left f.toRaw g.toRaw h.toRaw
    smul_left := fun f g r ↦ inner_smul_left f.toRaw g.toRaw r }

/-- Canonical linear isometry equivalence between `KernelRKHSOn κ hκ a b` and
`RKHS.OfKernel (kernelMatrixOn κ a b)`. -/
@[no_expose]
noncomputable def toRawEquiv {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ) (a b : ℝ) :
    let _ : Fact (kernelMatrixOn κ a b).PosSemidef := ⟨posSemidef_kernelMatrixOn hκ a b⟩
    KernelRKHSOn κ hκ a b ≃ₗᵢ[ℝ] RKHS.OfKernel (kernelMatrixOn κ a b) :=
  let _ : Fact (kernelMatrixOn κ a b).PosSemidef := ⟨posSemidef_kernelMatrixOn hκ a b⟩
  { toFun := KernelRKHSOn.toRaw
    invFun := fun x ↦ ⟨x⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ by simp; rfl
    norm_map' := fun _ ↦ rfl }

instance instCompleteSpaceKernelRKHSOn {κ : ℝ → ℝ → ℝ}
    (hκ : IsCovarianceKernel κ) (a b : ℝ) :
    CompleteSpace (KernelRKHSOn κ hκ a b) := by
  let _ : Fact (kernelMatrixOn κ a b).PosSemidef := ⟨posSemidef_kernelMatrixOn hκ a b⟩
  let E := toRawEquiv hκ a b
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (E.isometry.uniformContinuous.comp_cauchySeq hf)
  have hlim : Tendsto (fun n ↦ E.symm (E (f n))) atTop (𝓝 (E.symm y)) :=
    (E.symm.continuous.tendsto y).comp hy
  exact ⟨E.symm y, by simpa using hlim⟩

noncomputable instance instRKHSKernelRKHSOn {κ : ℝ → ℝ → ℝ}
    (hκ : IsCovarianceKernel κ) (a b : ℝ) :
    RKHS ℝ (KernelRKHSOn κ hκ a b) (Icc a b) ℝ where
  coeCLM :=
    let _ : Fact (kernelMatrixOn κ a b).PosSemidef := ⟨posSemidef_kernelMatrixOn hκ a b⟩
    (RKHS.coeCLM ℝ).comp
      (toRawEquiv hκ a b).toContinuousLinearEquiv.toContinuousLinearMap
  coeCLM_injective := by
    let _ : Fact (kernelMatrixOn κ a b).PosSemidef := ⟨posSemidef_kernelMatrixOn hκ a b⟩
    exact RKHS.coeCLM_injective.comp (toRawEquiv hκ a b).injective

/-- Extensionality of elements in `KernelRKHSOn κ hκ a b` via pointwise function equality. -/
@[ext]
theorem KernelRKHSOn.ext {κ : ℝ → ℝ → ℝ} {hκ : IsCovarianceKernel κ} {a b : ℝ}
    {f g : KernelRKHSOn κ hκ a b} (h : ∀ t : Icc a b, f t = g t) : f = g :=
  DFunLike.coe_injective (funext h)

/-- Evaluation of the RKHS matrix kernel of `KernelRKHSOn κ hκ a b`. -/
@[simp, grind =]
theorem kernel_kernelRKHSOn_apply {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ) (a b : ℝ)
    (s t : Icc a b) (v : ℝ) :
    RKHS.kernel (KernelRKHSOn κ hκ a b) s t v = κ s.1 t.1 * v := by
  let _ : Fact (kernelMatrixOn κ a b).PosSemidef := ⟨posSemidef_kernelMatrixOn hκ a b⟩
  let E := toRawEquiv hκ a b
  have hcoe (f : KernelRKHSOn κ hκ a b) (x : Icc a b) : f x = (E f) x := rfl
  have hker_raw : RKHS.kernel (RKHS.OfKernel (kernelMatrixOn κ a b)) = kernelMatrixOn κ a b :=
    RKHS.OfKernel.kernel_ofKernel
  have hker_fun (y : Icc a b) (u : ℝ) : RKHS.kerFun (KernelRKHSOn κ hκ a b) y u =
      E.symm (RKHS.kerFun (RKHS.OfKernel (kernelMatrixOn κ a b)) y u) := by
    refine ext_inner_right ℝ fun f ↦ ?_
    rw [RKHS.kerFun_inner, hcoe f y, ← RKHS.kerFun_inner,
      ← E.symm_apply_apply f, E.symm.inner_map_map]
    simp [E]
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [RKHS.kernel_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    RKHS.kerFun_inner, hcoe (RKHS.kerFun (KernelRKHSOn κ hκ a b) s w) t,
    hker_fun s w, E.apply_symm_apply, ← RKHS.kerFun_inner,
    ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply, ← RKHS.kernel_apply,
    hker_raw]
  rfl

/-- Inner product of reproducing kernel functions in `KernelRKHSOn κ hκ a b`. -/
theorem inner_kerFun_kernelRKHSOn {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ) (a b : ℝ)
    (s t : Icc a b) :
    ⟪RKHS.kerFun (KernelRKHSOn κ hκ a b) s 1,
      RKHS.kerFun (KernelRKHSOn κ hκ a b) t 1⟫_ℝ = κ s.1 t.1 := by
  rw [RKHS.kerFun_inner, RKHS.kerFun_apply, kernel_kernelRKHSOn_apply, mul_one, hκ.symm s.1 t.1]
  simp [RCLike.inner_apply]

/-- Continuity of the operator-valued kernel on `Icc a b × Icc a b` when `κ` is continuous. -/
theorem continuous_kernel_kernelRKHSOn {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2)) (a b : ℝ) :
    Continuous (fun p : Icc a b × Icc a b ↦ RKHS.kernel (KernelRKHSOn κ hκ a b) p.1 p.2) := by
  have heq : (fun p : Icc a b × Icc a b ↦ RKHS.kernel (KernelRKHSOn κ hκ a b) p.1 p.2) =
      fun p ↦ ContinuousLinearMap.lsmul ℝ ℝ (κ p.1.1 p.2.1) := by
    ext p
    simp
  rw [heq]
  exact (ContinuousLinearMap.lsmul ℝ ℝ).continuous.comp
    (hκ_cont.comp (continuous_subtype_val.prodMap continuous_subtype_val))

private lemma separableSpace_kernelRKHSOn {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2)) (a b : ℝ) :
    TopologicalSpace.SeparableSpace (KernelRKHSOn κ hκ a b) := by
  classical
  by_cases hab : a ≤ b
  · have hne : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩
    let tSeq : ℕ → Icc a b := TopologicalSpace.denseSeq (Icc a b)
    let φ : ℕ → KernelRKHSOn κ hκ a b :=
      fun n ↦ RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) (tSeq n) 1
    let D : Set (KernelRKHSOn κ hκ a b) :=
      Set.range (fun c : ℕ →₀ ℚ ↦ c.sum fun n q ↦ (q : ℝ) • φ n)
    have hcont_ker : Continuous (fun t : Icc a b ↦
        RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) t 1) :=
      ((RKHS.continuous_kernel_iff_continuous_kerFun (KernelRKHSOn κ hκ a b)).mp
        (continuous_kernel_kernelRKHSOn hκ hκ_cont a b)).clm_apply continuous_const
    refine ⟨⟨D, Set.countable_range _, Metric.dense_iff.2 fun h ε hε ↦ ?_⟩⟩
    have hdense : (Submodule.span ℝ
        {RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) x v | (x : Icc a b) (v : ℝ)} :
        Submodule ℝ (KernelRKHSOn κ hκ a b)).topologicalClosure = ⊤ :=
      RKHS.kerFun_dense (KernelRKHSOn κ hκ a b) (𝕜 := ℝ)
    have hmem_cl : h ∈ closure (Submodule.span ℝ
        {RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) x v | (x : Icc a b) (v : ℝ)} :
        Set (KernelRKHSOn κ hκ a b)) := by
      have htop : h ∈ ((⊤ : Submodule ℝ (KernelRKHSOn κ hκ a b)) :
          Set (KernelRKHSOn κ hκ a b)) := Submodule.mem_top
      rwa [← hdense, Submodule.topologicalClosure_coe] at htop
    obtain ⟨w, hw_span, hw_dist⟩ := Metric.mem_closure_iff.1 hmem_cl (ε / 2) (half_pos hε)
    have hw_mem : w ∈ Submodule.span ℝ
        {RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) x v |
          (x : Icc a b) (v : ℝ)} := hw_span
    rw [Submodule.mem_span_set] at hw_mem
    obtain ⟨c, hc_supp, rfl⟩ := hw_mem
    choose x v hxv using fun (g : KernelRKHSOn κ hκ a b) (hg : g ∈ c.support) ↦ hc_supp hg
    have hsum_eq : (∑ g ∈ c.support.attach, c g.1 • g.1) =
        ∑ g ∈ c.support.attach,
          (c g.1 * v g.1 g.2) •
            RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) (x g.1 g.2) 1 := by
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      conv_lhs => rhs; rw [← hxv g.1 g.2]
      rw [← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul, mul_one]
    let m : ℕ := c.support.card + 1
    have happrox : ∀ g : c.support, ∃ (n : ℕ) (q : ℚ),
        ‖(c g.1 * v g.1 g.2) •
            RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) (x g.1 g.2) 1 -
          (q : ℝ) • φ n‖ < ε / (2 * (m : ℝ)) := by
      intro g
      let α : ℝ := c g.1 * v g.1 g.2
      let ψ : KernelRKHSOn κ hκ a b :=
        RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) (x g.1 g.2) 1
      let η : ℝ := ε / (4 * (m : ℝ))
      have hη : 0 < η := by positivity
      let δ₁ : ℝ := η / (|α| + 1)
      obtain ⟨ρ, hρ, hρ_bd⟩ := Metric.continuousAt_iff.1
        (hcont_ker.continuousAt (x := x g.1 g.2)) δ₁ (by positivity)
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq (Icc a b)).exists_dist_lt
        (x g.1 g.2) hρ
      have hφ : ‖ψ - φ n‖ < δ₁ := by
        have hn' : dist (tSeq n) (x g.1 g.2) < ρ := by rw [dist_comm]; exact hn
        have h1 := hρ_bd hn'
        rwa [dist_eq_norm, norm_sub_rev] at h1
      obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_dist_lt α (lt_min zero_lt_one
        (by positivity : 0 < η / (‖ψ‖ + 1)))
      rw [Real.dist_eq] at hq
      have hq_sub : |α - (q : ℝ)| < η / (‖ψ‖ + 1) := hq.trans_le (min_le_right _ _)
      have hq_abs : |(q : ℝ)| ≤ |α| + 1 := by
        have h1 : |α - (q : ℝ)| ≤ 1 := (hq.trans_le (min_le_left _ _)).le
        rw [abs_sub_comm] at h1
        linarith [abs_sub_abs_le_abs_sub (q : ℝ) α]
      refine ⟨n, q, ?_⟩
      calc ‖α • ψ - (q : ℝ) • φ n‖
          = ‖(α - (q : ℝ)) • ψ + (q : ℝ) • (ψ - φ n)‖ := by
              congr 1; rw [sub_smul, smul_sub]; abel
        _ ≤ ‖(α - (q : ℝ)) • ψ‖ + ‖(q : ℝ) • (ψ - φ n)‖ := norm_add_le _ _
        _ = |α - (q : ℝ)| * ‖ψ‖ + |(q : ℝ)| * ‖ψ - φ n‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ < η + η := by
              refine add_lt_add ?_ ?_
              · calc |α - (q : ℝ)| * ‖ψ‖
                    ≤ |α - (q : ℝ)| * (‖ψ‖ + 1) :=
                      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
                  _ < (η / (‖ψ‖ + 1)) * (‖ψ‖ + 1) :=
                      mul_lt_mul_of_pos_right hq_sub (by positivity)
                  _ = η := div_mul_cancel₀ _ (by positivity)
              · calc |(q : ℝ)| * ‖ψ - φ n‖
                    ≤ (|α| + 1) * ‖ψ - φ n‖ := mul_le_mul_of_nonneg_right hq_abs (norm_nonneg _)
                  _ < (|α| + 1) * δ₁ := mul_lt_mul_of_pos_left hφ (by positivity)
                  _ = η := mul_div_cancel₀ _ (by positivity)
        _ = ε / (2 * (m : ℝ)) := by dsimp only [η]; ring
    choose n q hnq using happrox
    let c₀ : ℕ →₀ ℚ := ∑ g ∈ c.support.attach, Finsupp.single (n g) (q g)
    have hc₀_sum : c₀.sum (fun k r ↦ (r : ℝ) • φ k) =
        ∑ g ∈ c.support.attach, (q g : ℝ) • φ (n g) := by
      dsimp only [c₀]
      induction c.support.attach using Finset.induction_on with
      | empty => simp
      | insert g s hg ih =>
          rw [Finset.sum_insert hg, Finsupp.sum_add_index' (fun _ ↦ by simp)
            (fun _ _ _ ↦ by simp [add_smul]), Finsupp.sum_single_index (by simp), ih,
            Finset.sum_insert hg]
    have htri2 : dist (c₀.sum (fun k r ↦ (r : ℝ) • φ k))
        (c.sum fun mi r ↦ r • mi) < ε / 2 := by
      have hsum_c : (∑ g ∈ c.support.attach, c g.1 • g.1) = c.sum fun mi r ↦ r • mi :=
        Finset.sum_attach c.support (fun mi ↦ c mi • mi)
      rw [hc₀_sum, ← hsum_c, hsum_eq, dist_eq_norm, norm_sub_rev, ← Finset.sum_sub_distrib]
      calc ‖∑ g ∈ c.support.attach,
              ((c g.1 * v g.1 g.2) •
                RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) (x g.1 g.2) 1 -
                (q g : ℝ) • φ (n g))‖
          ≤ ∑ _g ∈ c.support.attach, (ε / (2 * (m : ℝ))) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ ↦ (hnq g).le)
        _ < (m : ℝ) * (ε / (2 * (m : ℝ))) := by
              simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
              exact mul_lt_mul_of_pos_right (Nat.cast_lt.2 (Nat.lt_succ_self _)) (by positivity)
        _ = ((m : ℝ) / (m : ℝ)) * (ε / 2) := by ring
        _ = ε / 2 := by
              have hm_ne : (m : ℝ) ≠ 0 := by positivity
              rw [div_self hm_ne, one_mul]
    refine ⟨c₀.sum (fun k r ↦ (r : ℝ) • φ k), Metric.mem_ball.2 ?_, ⟨c₀, rfl⟩⟩
    rw [dist_comm] at hw_dist
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  · have hempty : IsEmpty (Icc a b) := ⟨fun t ↦ hab (t.2.1.trans t.2.2)⟩
    have hsub : Subsingleton (KernelRKHSOn κ hκ a b) :=
      ⟨fun _ _ ↦ DFunLike.coe_injective (funext isEmptyElim)⟩
    exact inferInstance

/-- Uniform upper bound `sup_{t ∈ [a, b]} √(κ t t)` on the diagonal kernel norm over `Icc a b`. -/
@[no_expose]
noncomputable def kernelBoundOn (κ : ℝ → ℝ → ℝ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2)) (a b : ℝ) : ℝ :=
  if hab : a ≤ b then
    let hne : (Set.univ : Set (Icc a b)).Nonempty := ⟨⟨a, left_mem_Icc.mpr hab⟩, Set.mem_univ _⟩
    let hc : ContinuousOn (fun t : Icc a b ↦ κ t.1 t.1) Set.univ :=
      (hκ_cont.comp (continuous_subtype_val.prodMk continuous_subtype_val)).continuousOn
    √(κ (isCompact_univ.exists_isMaxOn hne hc).choose.1
      (isCompact_univ.exists_isMaxOn hne hc).choose.1)
  else 0

theorem kernelBoundOn_nonneg (κ : ℝ → ℝ → ℝ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2)) (a b : ℝ) :
    0 ≤ kernelBoundOn κ hκ_cont a b := by
  dsimp only [kernelBoundOn]; split_ifs <;> positivity

theorem kernel_diag_le_sq_kernelBoundOn (κ : ℝ → ℝ → ℝ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2)) (a b : ℝ) (t : Icc a b) :
    √(κ t.1 t.1) ≤ kernelBoundOn κ hκ_cont a b := by
  have hab : a ≤ b := t.2.1.trans t.2.2
  let hne : (Set.univ : Set (Icc a b)).Nonempty := ⟨⟨a, left_mem_Icc.mpr hab⟩, Set.mem_univ _⟩
  let hc : ContinuousOn (fun s : Icc a b ↦ κ s.1 s.1) Set.univ :=
    (hκ_cont.comp (continuous_subtype_val.prodMk continuous_subtype_val)).continuousOn
  have hmax := (isCompact_univ.exists_isMaxOn hne hc).choose_spec.2 (Set.mem_univ t)
  have hC_eq : kernelBoundOn κ hκ_cont a b =
      √(κ (isCompact_univ.exists_isMaxOn hne hc).choose.1
        (isCompact_univ.exists_isMaxOn hne hc).choose.1) :=
    dite_eq_left hab
  exact (Real.sqrt_le_sqrt hmax).trans_eq hC_eq.symm

/-- Canonical continuous injective linear embedding of `KernelRKHSOn κ hκ a b` into
`C(Icc a b, ℝ)`. -/
noncomputable def kernelRKHSOnEmb (κ : ℝ → ℝ → ℝ) (hκ : IsCovarianceKernel κ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2)) (a b : ℝ) :
    KernelRKHSOn κ hκ a b →L[ℝ] C(Icc a b, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun t : Icc a b ↦ f t,
          RKHS.continuous_of_continuous_kernel (continuous_kernel_kernelRKHSOn hκ hκ_cont a b) f⟩
      map_add' := fun f g ↦ by ext t; simp
      map_smul' := fun r f ↦ by ext t; simp }
    (kernelBoundOn κ hκ_cont a b)
    (fun f ↦ by
      refine (ContinuousMap.norm_le _
        (mul_nonneg (kernelBoundOn_nonneg κ hκ_cont a b) (norm_nonneg f))).2 fun t ↦ ?_
      have hker_norm : ‖RKHS.kernel (KernelRKHSOn κ hκ a b) t t‖ ≤ κ t.1 t.1 := by
        rw [ContinuousLinearMap.opNorm_le_iff (hκ.diag_nonneg t.1)]
        intro v
        rw [kernel_kernelRKHSOn_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (hκ.diag_nonneg t.1)]
      calc ‖f t‖
          ≤ ‖f‖ * √‖RKHS.kernel (KernelRKHSOn κ hκ a b) t t‖ := RKHS.norm_apply_le f t
        _ ≤ ‖f‖ * kernelBoundOn κ hκ_cont a b :=
            mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hker_norm).trans
              (kernel_diag_le_sq_kernelBoundOn κ hκ_cont a b t)) (norm_nonneg f)
        _ = kernelBoundOn κ hκ_cont a b * ‖f‖ := mul_comm _ _)

/-- Definitional expansion of `kernelRKHSOnEmb`. -/
theorem kernelRKHSOnEmb_def (κ : ℝ → ℝ → ℝ) (hκ : IsCovarianceKernel κ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2)) (a b : ℝ)
    (f : KernelRKHSOn κ hκ a b) (t : Icc a b) :
    kernelRKHSOnEmb κ hκ hκ_cont a b f t = f t := rfl

/-- Pointwise evaluation of `kernelRKHSOnEmb`. -/
@[simp, grind =]
theorem kernelRKHSOnEmb_apply (κ : ℝ → ℝ → ℝ) (hκ : IsCovarianceKernel κ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2)) (a b : ℝ)
    (f : KernelRKHSOn κ hκ a b) (t : Icc a b) :
    kernelRKHSOnEmb κ hκ hκ_cont a b f t = f t := rfl

/-- `kernelRKHSOnEmb` is injective. -/
theorem kernelRKHSOnEmb_injective (κ : ℝ → ℝ → ℝ) (hκ : IsCovarianceKernel κ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2)) (a b : ℝ) :
    Function.Injective (kernelRKHSOnEmb κ hκ hκ_cont a b) :=
  fun _ _ h ↦ KernelRKHSOn.ext fun t ↦ DFunLike.congr_fun h t

private lemma abs_kernelRKHSOnEmb_sub_le {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2)) (a b : ℝ)
    (f : KernelRKHSOn κ hκ a b) (s t : Icc a b) :
    |kernelRKHSOnEmb κ hκ hκ_cont a b f s - kernelRKHSOnEmb κ hκ hκ_cont a b f t| ≤
      ‖f‖ * ‖RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) s 1 -
        RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) t 1‖ := by
  have happ (x : Icc a b) :
      f x = ⟪RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) x 1, f⟫_ℝ := by
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
  rw [kernelRKHSOnEmb_apply, kernelRKHSOnEmb_apply, happ s, happ t, ← inner_sub_left,
    ← Real.norm_eq_abs, real_inner_comm]
  exact norm_inner_le_norm f _

/-- Image of any closed ball in `KernelRKHSOn κ hκ a b` under `kernelRKHSOnEmb` is compact
in `C(Icc a b, ℝ)`. -/
theorem isCompact_image_closedBall_kernelRKHSOnEmb {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2)) (a b R : ℝ) :
    IsCompact (kernelRKHSOnEmb κ hκ hκ_cont a b '' Metric.closedBall 0 R) := by
  rcases lt_or_ge R 0 with hR | hR
  · simp [Metric.closedBall_eq_empty.2 hR]
  · refine isCompact_iff_isSeqCompact.2 fun g hg ↦ ?_
    choose f hf_mem hf_eq using hg
    let _ : TopologicalSpace.SeparableSpace (KernelRKHSOn κ hκ a b) :=
      separableSpace_kernelRKHSOn hκ hκ_cont a b
    let φ : ℕ → WeakDual ℝ (KernelRKHSOn κ hκ a b) :=
      fun n ↦ WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℝ (KernelRKHSOn κ hκ a b) (f n))
    have hfn_norm : ∀ n, ‖f n‖ ≤ R := fun n ↦ by
      have h1 := Metric.mem_closedBall.1 (hf_mem n)
      rwa [dist_zero_right] at h1
    have hφ_mem : ∀ n, φ n ∈ WeakDual.toStrongDual ⁻¹'
        Metric.closedBall (0 : StrongDual ℝ (KernelRKHSOn κ hκ a b)) R :=
      fun n ↦ by
        rw [mem_preimage, WeakDual.toStrongDual.apply_symm_apply, Metric.mem_closedBall,
          dist_zero_right, LinearIsometryEquiv.norm_map]
        exact hfn_norm n
    obtain ⟨ψ, hψ_mem, ns, hns_mono, hψ_lim⟩ :=
      (WeakDual.isSeqCompact_closedBall ℝ (KernelRKHSOn κ hκ a b)
        (0 : StrongDual ℝ (KernelRKHSOn κ hκ a b)) R).subseq_of_frequently_in
        (Frequently.of_forall hφ_mem)
    let f₀ : KernelRKHSOn κ hκ a b :=
      (InnerProductSpace.toDual ℝ (KernelRKHSOn κ hκ a b)).symm (WeakDual.toStrongDual ψ)
    have hf₀_mem : f₀ ∈ Metric.closedBall (0 : KernelRKHSOn κ hκ a b) R := by
      simpa [f₀, Metric.mem_closedBall, dist_zero_right] using hψ_mem
    refine ⟨kernelRKHSOnEmb κ hκ hκ_cont a b f₀, ⟨f₀, hf₀_mem, rfl⟩, ns, hns_mono, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont_ker : Continuous (fun t : Icc a b ↦
        RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) t 1) :=
      ((RKHS.continuous_kernel_iff_continuous_kerFun (KernelRKHSOn κ hκ a b)).mp
        (continuous_kernel_kernelRKHSOn hκ hκ_cont a b)).clm_apply continuous_const
    obtain ⟨δ, hδ, hδ_bd⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous hcont_ker) (ε / (3 * (R + 1))) (by positivity)
    have hpt : ∀ t : Icc a b, Tendsto (fun k ↦ kernelRKHSOnEmb κ hκ hκ_cont a b (f (ns k)) t)
        atTop (𝓝 (kernelRKHSOnEmb κ hκ hκ_cont a b f₀ t)) := fun t ↦ by
      have hlim_pt : Tendsto
          (fun k : ℕ ↦ (φ (ns k)) (RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) t 1))
          atTop
          (𝓝 (ψ (RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) t 1))) :=
        (WeakDual.eval_continuous
          (RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) t 1)).tendsto ψ |>.comp
          hψ_lim
      have hpt_eq : ∀ k : ℕ,
          (φ (ns k)) (RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) t 1) =
          kernelRKHSOnEmb κ hκ hκ_cont a b (f (ns k)) t := fun k ↦ by
        dsimp only [φ]
        change (WeakDual.toStrongDual (WeakDual.toStrongDual.symm
          (InnerProductSpace.toDual ℝ (KernelRKHSOn κ hκ a b) (f (ns k)))))
            (RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) t 1) =
          (kernelRKHSOnEmb κ hκ hκ_cont a b (f (ns k))) t
        rw [WeakDual.toStrongDual.apply_symm_apply, InnerProductSpace.toDual_apply_apply,
          real_inner_comm, RKHS.kerFun_inner, kernelRKHSOnEmb_apply, RCLike.inner_apply,
          conj_trivial, mul_one]
      have hf₀_eq : ψ (RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) t 1) =
          kernelRKHSOnEmb κ hκ hκ_cont a b f₀ t := by
        have hdual : WeakDual.toStrongDual ψ =
            InnerProductSpace.toDual ℝ (KernelRKHSOn κ hκ a b) f₀ :=
          ((InnerProductSpace.toDual ℝ (KernelRKHSOn κ hκ a b)).apply_symm_apply
            (WeakDual.toStrongDual ψ)).symm
        change (WeakDual.toStrongDual ψ)
            (RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHSOn κ hκ a b) t 1) =
          (kernelRKHSOnEmb κ hκ hκ_cont a b f₀) t
        rw [hdual, InnerProductSpace.toDual_apply_apply, real_inner_comm, RKHS.kerFun_inner,
          kernelRKHSOnEmb_apply, RCLike.inner_apply, conj_trivial, mul_one]
      exact (hf₀_eq ▸ hlim_pt).congr hpt_eq
    obtain ⟨T, hT_cover⟩ := isCompact_univ.elim_finite_subcover
      (fun t : Icc a b ↦ Metric.ball t δ) (fun _ ↦ Metric.isOpen_ball)
      (fun t _ ↦ mem_iUnion.2 ⟨t, Metric.mem_ball_self hδ⟩)
    have hT_ev : ∀ᶠ k in atTop, ∀ t ∈ T,
        |kernelRKHSOnEmb κ hκ hκ_cont a b (f (ns k)) t -
          kernelRKHSOnEmb κ hκ hκ_cont a b f₀ t| < ε / 4 := by
      rw [eventually_all_finset]
      exact fun t _ ↦ by
        simpa [Real.dist_eq] using Metric.tendsto_atTop.1 (hpt t) (ε / 4) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hT_ev
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Function.comp_apply, ← hf_eq (ns k), dist_eq_norm]
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity)).2 fun s ↦ ?_)
      (by linarith : 11 * ε / 12 < ε)
    obtain ⟨t, htT, hst⟩ := mem_iUnion₂.1 (hT_cover (Set.mem_univ s))
    have hker_st : ‖RKHS.kerFun (KernelRKHSOn κ hκ a b) s 1 -
        RKHS.kerFun (KernelRKHSOn κ hκ a b) t 1‖ < ε / (3 * (R + 1)) := by
      simpa [dist_eq_norm] using hδ_bd (by simpa [Metric.mem_ball] using hst)
    have hR_div : R * (ε / (3 * (R + 1))) ≤ ε / 3 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
      nlinarith
    have h1 : |kernelRKHSOnEmb κ hκ hκ_cont a b (f (ns k)) s -
        kernelRKHSOnEmb κ hκ hκ_cont a b (f (ns k)) t| ≤ ε / 3 :=
      (abs_kernelRKHSOnEmb_sub_le hκ hκ_cont a b (f (ns k)) s t).trans
        ((mul_le_mul (hfn_norm (ns k)) hker_st.le (norm_nonneg _) hR).trans hR_div)
    have h3 : |kernelRKHSOnEmb κ hκ hκ_cont a b f₀ t -
        kernelRKHSOnEmb κ hκ hκ_cont a b f₀ s| ≤ ε / 3 := by
      rw [abs_sub_comm]
      exact (abs_kernelRKHSOnEmb_sub_le hκ hκ_cont a b f₀ s t).trans
        ((mul_le_mul (by simpa [Metric.mem_closedBall, dist_zero_right] using hf₀_mem)
          hker_st.le (norm_nonneg _) hR).trans hR_div)
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply]
    linarith [abs_sub_le (kernelRKHSOnEmb κ hκ hκ_cont a b (f (ns k)) s)
      (kernelRKHSOnEmb κ hκ hκ_cont a b (f (ns k)) t)
      (kernelRKHSOnEmb κ hκ hκ_cont a b f₀ t),
      abs_sub_le (kernelRKHSOnEmb κ hκ hκ_cont a b (f (ns k)) s)
      (kernelRKHSOnEmb κ hκ hκ_cont a b f₀ t)
      (kernelRKHSOnEmb κ hκ hκ_cont a b f₀ s), hN k hk t htT]

/-- Schilder rate function on `C(Icc a b, ℝ)` for a continuous symmetric positive-semidefinite
covariance kernel `κ`: equals `‖f‖ ^ 2 / 2` when `g = kernelRKHSOnEmb κ hκ hκ_cont a b f` and `⊤`
outside the range of `kernelRKHSOnEmb`. -/
noncomputable def schilderRate (κ : ℝ → ℝ → ℝ) (hκ : IsCovarianceKernel κ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2)) (a b : ℝ)
    (g : C(Icc a b, ℝ)) : ℝ≥0∞ :=
  ⨅ (f : KernelRKHSOn κ hκ a b) (_ : kernelRKHSOnEmb κ hκ hκ_cont a b f = g),
    ENNReal.ofReal (‖f‖ ^ 2 / 2)

/-- Definitional expansion of `schilderRate`. -/
theorem schilderRate_def (κ : ℝ → ℝ → ℝ) (hκ : IsCovarianceKernel κ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2)) (a b : ℝ) (g : C(Icc a b, ℝ)) :
    schilderRate κ hκ hκ_cont a b g =
      ⨅ (f : KernelRKHSOn κ hκ a b) (_ : kernelRKHSOnEmb κ hκ hκ_cont a b f = g),
        ENNReal.ofReal (‖f‖ ^ 2 / 2) := rfl

/-- Evaluation of `schilderRate` on an element `kernelRKHSOnEmb κ hκ hκ_cont a b f`. -/
@[simp, grind =]
theorem schilderRate_apply_rkhs (κ : ℝ → ℝ → ℝ) (hκ : IsCovarianceKernel κ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2)) (a b : ℝ)
    (f : KernelRKHSOn κ hκ a b) :
    schilderRate κ hκ hκ_cont a b (kernelRKHSOnEmb κ hκ hκ_cont a b f) =
      ENNReal.ofReal (‖f‖ ^ 2 / 2) := by
  rw [schilderRate_def]
  refine le_antisymm (iInf_le_of_le f (iInf_le_of_le rfl le_rfl)) (le_iInf₂ fun f' hf' ↦ ?_)
  obtain rfl := kernelRKHSOnEmb_injective κ hκ hκ_cont a b hf'
  exact le_rfl

/-- `schilderRate` vanishes at `0`. -/
@[simp, grind =]
theorem schilderRate_zero (κ : ℝ → ℝ → ℝ) (hκ : IsCovarianceKernel κ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2)) (a b : ℝ) :
    schilderRate κ hκ hκ_cont a b 0 = 0 := by
  simpa using schilderRate_apply_rkhs κ hκ hκ_cont a b 0

/-- `schilderRate` takes the value `⊤` outside the range of `kernelRKHSOnEmb`. -/
theorem schilderRate_eq_top_of_not_mem_range (κ : ℝ → ℝ → ℝ) (hκ : IsCovarianceKernel κ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2)) (a b : ℝ) {g : C(Icc a b, ℝ)}
    (hg : g ∉ Set.range (kernelRKHSOnEmb κ hκ hκ_cont a b)) :
    schilderRate κ hκ hκ_cont a b g = ⊤ := by
  rw [schilderRate_def]
  exact eq_top_iff.2 (le_iInf₂ fun f hf ↦ False.elim (hg ⟨f, hf⟩))

/-- Sublevel set characterization of `schilderRate`. -/
theorem schilderRate_sublevel_eq (κ : ℝ → ℝ → ℝ) (hκ : IsCovarianceKernel κ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2)) (a b : ℝ) {α : ℝ≥0∞} (hα : α ≠ ∞) :
    {g : C(Icc a b, ℝ) | schilderRate κ hκ hκ_cont a b g ≤ α} =
      kernelRKHSOnEmb κ hκ hκ_cont a b '' Metric.closedBall 0 √(2 * α.toReal) := by
  ext g
  simp only [mem_ofPred_eq, mem_image, Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro hg
    by_cases hmem : g ∈ Set.range (kernelRKHSOnEmb κ hκ hκ_cont a b)
    · obtain ⟨f, rfl⟩ := hmem
      rw [schilderRate_apply_rkhs, ENNReal.ofReal_le_iff_le_toReal hα, div_le_iff₀ zero_lt_two,
        mul_comm α.toReal 2, ← Real.sqrt_le_sqrt_iff (by positivity),
        Real.sqrt_sq (norm_nonneg f)] at hg
      exact ⟨f, hg, rfl⟩
    · rw [schilderRate_eq_top_of_not_mem_range κ hκ hκ_cont a b hmem, top_le_iff] at hg
      exact absurd hg hα
  · rintro ⟨f, hf, rfl⟩
    rw [schilderRate_apply_rkhs, ENNReal.ofReal_le_iff_le_toReal hα, div_le_iff₀ zero_lt_two,
      mul_comm α.toReal 2, ← Real.sqrt_le_sqrt_iff (by positivity), Real.sqrt_sq (norm_nonneg f)]
    exact hf

/-- **Goodness of the Schilder Rate Functional**: `schilderRate κ hκ hκ_cont a b` is a good rate
function on `C(Icc a b, ℝ)`. -/
theorem isGoodRateFunction_schilderRate {κ : ℝ → ℝ → ℝ} (hκ : IsCovarianceKernel κ)
    (hκ_cont : Continuous (fun p : ℝ × ℝ ↦ κ p.1 p.2)) (a b : ℝ) :
    IsGoodRateFunction (schilderRate κ hκ hκ_cont a b) where
  lowerSemicontinuous := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro α
    by_cases hα : α = ∞
    · subst hα; simp
    · change IsClosed {g : C(Icc a b, ℝ) | schilderRate κ hκ hκ_cont a b g ≤ α}
      rw [schilderRate_sublevel_eq κ hκ hκ_cont a b hα]
      exact (isCompact_image_closedBall_kernelRKHSOnEmb hκ hκ_cont a b √(2 * α.toReal)).isClosed
  isCompact_sublevel α hα := by
    rw [schilderRate_sublevel_eq κ hκ hκ_cont a b hα]
    exact isCompact_image_closedBall_kernelRKHSOnEmb hκ hκ_cont a b √(2 * α.toReal)

end ProbabilityTheory
