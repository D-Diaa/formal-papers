module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback
public import PaperLib.Dynamics.Complex.FatouJulia

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Dynamically Invariant Beltrami Forms, Sullivan Dimension Bounds, and Dynamical Moduli Groups

Formalizes dynamically invariant Beltrami forms, the invariant $L^\infty$ Beltrami submodule
$\mathcal{B}_1(f) \le L^\infty(\mathbb{C}, \mathbb{C})$, iterate and measurable support splittings,
pointwise Wirtinger straightening equivalences, disjoint invariant-support linear independence and
Sullivan wandering-set dimension bounds, and dynamical centralizers with marked moduli groups.

## Main declarations
- `Differentiable.quasiMeasurePreserving_volume`, `Dynamics.IsHolomorphicBeltramiInvariantOn`,
  `Dynamics.IsHolomorphicBeltramiInvariant`, `Dynamics.IsInvariantBeltramiCoeff`,
  `Dynamics.beltramiInvarianceDefect`, `Dynamics.invariantBeltramiSubmodule`,
  `Dynamics.invariantBeltramiIndicatorLinearMap`.
- `Dynamics.planarWirtingerDerivBar_eq_zero_iff_intertwining`,
  `Dynamics.planarWirtingerDerivBar_eq_zero_iff_beltrami_invariant`,
  `Dynamics.linearIndependent_of_aedisjoint_invariantBeltramiSubmodule`,
  `Dynamics.card_le_finrank_of_aedisjoint_invariantBeltramiSubmodule`,
  `Dynamics.card_le_finrank_of_wandering_partition`,
  `Dynamics.not_module_finite_invariantBeltramiSubmodule_add_one`.
- `Dynamics.homeoCentralizer`, `Dynamics.IsQCDynamicalAut`, `Dynamics.restrictHomeomorphHom`,
  `Dynamics.trivialOnSubgroup`, `Dynamics.MarkedDynModuli`, `Dynamics.markedDynModuliToHomeomorph`,
  `Dynamics.homeoCentralizerConjMulEquiv`, `Dynamics.markedDynModuliConjMulEquiv`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate Topology symmDiff

section QuasiMeasurePreservingEntire

private lemma countable_critical_locus_of_nonconstant {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂) : {z : ℂ | deriv f z = 0}.Countable := by
  have ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, deriv f z₀ ≠ 0 := by
    by_contra hall; push Not at hall
    obtain ⟨z₁, z₂, hne⟩ := hnc; exact hne (is_const_of_deriv_eq_zero hf hall z₁ z₂)
  have han : AnalyticOnNhd ℂ (deriv f) Set.univ :=
    hf.deriv.differentiableOn.analyticOnNhd isOpen_univ
  let S : Set ℂ := {z : ℂ | deriv f z = 0}
  have : DiscreteTopology S := by
    rw [discreteTopology_iff_isOpen_singleton]; rintro ⟨z, hz⟩
    have hnf : ¬ ∃ᶠ w in 𝓝[≠] z, deriv f w = 0 := fun hfreq ↦ hz₀
      (han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ z)
        hfreq (mem_univ z₀))
    rw [Filter.not_frequently, eventually_nhdsWithin_iff] at hnf
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnf
    have heq : ({⟨z, hz⟩} : Set S) = Subtype.val ⁻¹' Metric.ball z r := by
      ext ⟨u, huS⟩; simp only [mem_singleton_iff, Subtype.mk.injEq, mem_preimage]
      exact ⟨fun h ↦ h ▸ Metric.mem_ball_self hr, fun hb ↦ by by_contra huz; exact hball hb huz huS⟩
    exact heq ▸ Metric.isOpen_ball.preimage continuous_subtype_val
  have : Countable S := countable_of_Lindelof_of_discrete
  exact Set.countable_coe_iff.mp this

/-- Every nonconstant entire map $f : \mathbb{C} \to \mathbb{C}$ is backward nonsingular with
respect to planar Lebesgue measure (`QuasiMeasurePreserving f volume volume`). -/
theorem _root_.Differentiable.quasiMeasurePreserving_volume {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂) : QuasiMeasurePreserving f volume volume where
  aemeasurable := hf.continuous.aemeasurable
  absolutelyContinuous := Measure.AbsolutelyContinuous.mk fun N hN_meas hN_zero ↦ by
    rw [Measure.map_apply hf.continuous.measurable hN_meas]
    let Ureg : Set ℂ := {z : ℂ | deriv f z ≠ 0}
    have hUreg_open : IsOpen Ureg := isOpen_ne_fun hf.deriv.continuous continuous_const
    have hstrict : ∀ z : ℂ, HasStrictDerivAt f (deriv f z) z := fun z ↦
      (hf.differentiableOn.analyticOnNhd isOpen_univ z (mem_univ z)).hasStrictDerivAt
    let φ : ∀ z : Ureg, OpenPartialHomeomorph ℂ ℂ := fun z ↦
      ((hstrict z.1).hasStrictFDerivAt_equiv z.2).toOpenPartialHomeomorph f
    let V : Ureg → Set ℂ := fun z ↦ (φ z).source ∩ Ureg
    have hUreg_eq : (⋃ z : Ureg, V z) = Ureg := Subset.antisymm
      (iUnion_subset fun _ ↦ inter_subset_right) fun w hw ↦ mem_iUnion.mpr
        ⟨⟨w, hw⟩, ((hstrict w).hasStrictFDerivAt_equiv hw).mem_toOpenPartialHomeomorph_source, hw⟩
    obtain ⟨T, hT_count, hT_cov⟩ :=
      TopologicalSpace.isOpen_iUnion_countable V fun z ↦ (φ z).open_source.inter hUreg_open
    have hpre_sub : f ⁻¹' N ⊆ {z : ℂ | deriv f z = 0} ∪ ⋃ z ∈ T, V z ∩ f ⁻¹' N := fun w hw ↦ by
      by_cases hcrit : deriv f w = 0
      · exact Or.inl hcrit
      · obtain ⟨z, hzT, hwV⟩ := mem_iUnion₂.mp (by rw [hT_cov, hUreg_eq]; exact hcrit)
        exact Or.inr (mem_iUnion₂.mpr ⟨z, hzT, hwV, hw⟩)
    refine measure_mono_null hpre_sub (measure_union_null
      ((countable_critical_locus_of_nonconstant hf hnc).measure_zero volume)
      ((measure_biUnion_null_iff hT_count).mpr fun z _ ↦ ?_))
    have hsub_img : V z ∩ f ⁻¹' N ⊆ (φ z).symm '' ((f '' V z) ∩ N) := fun x ⟨hxV, hxN⟩ ↦
      ⟨f x, ⟨mem_image_of_mem f hxV, hxN⟩, (φ z).left_inv hxV.1⟩
    have hdiff_symm : DifferentiableOn ℝ (φ z).symm ((f '' V z) ∩ N) := by
      rintro y ⟨⟨x, hxV, rfl⟩, -⟩
      have hev : ∀ᶠ u in 𝓝 x, (φ z).symm (f u) = u := by
        filter_upwards [(φ z).open_source.mem_nhds hxV.1] with u hu using (φ z).left_inv hu
      exact (((hstrict x).to_local_left_inverse hxV.2
        hev).hasDerivAt.differentiableAt.restrictScalars ℝ).differentiableWithinAt
    exact measure_mono_null hsub_img (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume hdiff_symm (measure_mono_null inter_subset_right hN_zero))

end QuasiMeasurePreservingEntire

namespace Dynamics

section InvariantBeltramiDefs

/-- Holomorphic $f$-invariance $\mu(f(z)) \overline{f'(z)} = \mu(z) f'(z)$ for a.e. $z \in U$. -/
def IsHolomorphicBeltramiInvariantOn (f μ : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ᵐ z : ℂ ∂volume.restrict U, μ (f z) * star (deriv f z) = μ z * deriv f z

/-- Definitional unfolding of `Dynamics.IsHolomorphicBeltramiInvariantOn`. -/
lemma isHolomorphicBeltramiInvariantOn_def (f μ : ℂ → ℂ) (U : Set ℂ) :
    IsHolomorphicBeltramiInvariantOn f μ U =
      (∀ᵐ z : ℂ ∂volume.restrict U, μ (f z) * star (deriv f z) = μ z * deriv f z) := rfl

/-- Unfolding characterization of `Dynamics.IsHolomorphicBeltramiInvariantOn`. -/
@[simp, grind =] lemma isHolomorphicBeltramiInvariantOn_iff {f μ : ℂ → ℂ} {U : Set ℂ} :
    IsHolomorphicBeltramiInvariantOn f μ U ↔
      ∀ᵐ z : ℂ ∂volume.restrict U, μ (f z) * star (deriv f z) = μ z * deriv f z := Iff.rfl

/-- Subset monotonicity of `Dynamics.IsHolomorphicBeltramiInvariantOn`. -/
theorem IsHolomorphicBeltramiInvariantOn.mono {f μ : ℂ → ℂ} {U V : Set ℂ}
    (h : IsHolomorphicBeltramiInvariantOn f μ U) (hVU : V ⊆ U) :
    IsHolomorphicBeltramiInvariantOn f μ V := ae_mono (Measure.restrict_mono hVU le_rfl) h

/-- Global holomorphic $f$-invariance $\mu(f(z)) \overline{f'(z)} = \mu(z) f'(z)$ a.e. -/
def IsHolomorphicBeltramiInvariant (f μ : ℂ → ℂ) : Prop :=
  ∀ᵐ z : ℂ ∂(volume : Measure ℂ), μ (f z) * star (deriv f z) = μ z * deriv f z

/-- Definitional unfolding of `Dynamics.IsHolomorphicBeltramiInvariant`. -/
lemma isHolomorphicBeltramiInvariant_def (f μ : ℂ → ℂ) :
    IsHolomorphicBeltramiInvariant f μ =
      (∀ᵐ z : ℂ ∂(volume : Measure ℂ), μ (f z) * star (deriv f z) = μ z * deriv f z) := rfl

/-- Unfolding characterization of `Dynamics.IsHolomorphicBeltramiInvariant`. -/
@[simp, grind =] lemma isHolomorphicBeltramiInvariant_iff {f μ : ℂ → ℂ} :
    IsHolomorphicBeltramiInvariant f μ ↔
      ∀ᵐ z : ℂ ∂(volume : Measure ℂ), μ (f z) * star (deriv f z) = μ z * deriv f z := Iff.rfl

/-- Global holomorphic $f$-invariance coincides with `IsHolomorphicBeltramiInvariantOn` on
`Set.univ`. -/
theorem isHolomorphicBeltramiInvariantOn_univ {f μ : ℂ → ℂ} :
    IsHolomorphicBeltramiInvariantOn f μ Set.univ ↔ IsHolomorphicBeltramiInvariant f μ := by
  simp [Measure.restrict_univ]

/-- Global holomorphic $f$-invariance restricts to any subset $U \subseteq \mathbb{C}$. -/
theorem IsHolomorphicBeltramiInvariant.on {f μ : ℂ → ℂ}
    (h : IsHolomorphicBeltramiInvariant f μ) (U : Set ℂ) :
    IsHolomorphicBeltramiInvariantOn f μ U :=
  (isHolomorphicBeltramiInvariantOn_univ.mpr h).mono (subset_univ U)

/-- Bridge to `Complex.SatisfiesBeltramiPullback` when $f$ is complex differentiable a.e. on $U$. -/
theorem isHolomorphicBeltramiInvariantOn_iff_satisfiesBeltramiPullback_of_ae
    {f μ : ℂ → ℂ} {U : Set ℂ} (hf : ∀ᵐ z : ℂ ∂volume.restrict U, DifferentiableAt ℂ f z) :
    IsHolomorphicBeltramiInvariantOn f μ U ↔ Complex.SatisfiesBeltramiPullback μ μ f U := by
  rw [isHolomorphicBeltramiInvariantOn_iff, Complex.satisfiesBeltramiPullback_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> filter_upwards [h, hf] with z hz hfz <;>
    simpa [Complex.planarWirtingerDeriv_of_differentiableAt hfz,
      Complex.planarWirtingerDerivBar_of_differentiableAt hfz] using hz

/-- Bridge to `Complex.SatisfiesBeltramiPullback` on an open domain $U$ where $f$ is holomorphic. -/
theorem isHolomorphicBeltramiInvariantOn_iff_satisfiesBeltramiPullback {f μ : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    IsHolomorphicBeltramiInvariantOn f μ U ↔ Complex.SatisfiesBeltramiPullback μ μ f U :=
  isHolomorphicBeltramiInvariantOn_iff_satisfiesBeltramiPullback_of_ae
    ((ae_restrict_iff' hU.measurableSet).mpr
      (Eventually.of_forall fun _ hz ↦ hf.differentiableAt (hU.mem_nhds hz)))

/-- Global bridge to `Complex.SatisfiesBeltramiPullback` for an entire map $f$. -/
theorem isHolomorphicBeltramiInvariant_iff_satisfiesBeltramiPullback {f μ : ℂ → ℂ}
    (hf : Differentiable ℂ f) :
    IsHolomorphicBeltramiInvariant f μ ↔ Complex.SatisfiesBeltramiPullback μ μ f Set.univ :=
  isHolomorphicBeltramiInvariantOn_univ.symm.trans
    (isHolomorphicBeltramiInvariantOn_iff_satisfiesBeltramiPullback isOpen_univ hf.differentiableOn)

/-- Pointwise conformal bridge ($f'(z) \ne 0$) between $(f^* \mu)(z) = \mu(z)$ and invariance. -/
theorem beltramiPullback_eq_self_iff_of_differentiableAt {f μ : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hd : deriv f z ≠ 0) :
    Complex.beltramiPullback μ f z = μ z ↔ μ (f z) * star (deriv f z) = μ z * deriv f z := by
  rw [Complex.beltramiPullback_of_differentiableAt hf, ← mul_div_assoc, div_eq_iff hd]; rfl

/-- Admissible $f$-invariant $k$-Beltrami coefficient ($0 \le k < 1$, $\lVert \mu \rVert \le k$
a.e.). -/
def IsInvariantBeltramiCoeff (f μ : ℂ → ℂ) (k : ℝ) : Prop :=
  Complex.IsBeltramiCoeff k ∧ Measurable μ ∧ (∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k) ∧
    IsHolomorphicBeltramiInvariant f μ

/-- Definitional unfolding of `Dynamics.IsInvariantBeltramiCoeff`. -/
lemma isInvariantBeltramiCoeff_def (f μ : ℂ → ℂ) (k : ℝ) :
    IsInvariantBeltramiCoeff f μ k =
      (Complex.IsBeltramiCoeff k ∧ Measurable μ ∧ (∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k) ∧
        IsHolomorphicBeltramiInvariant f μ) := rfl

/-- Unfolding characterization of `Dynamics.IsInvariantBeltramiCoeff`. -/
@[simp, grind =] lemma isInvariantBeltramiCoeff_iff {f μ : ℂ → ℂ} {k : ℝ} :
    IsInvariantBeltramiCoeff f μ k ↔
      Complex.IsBeltramiCoeff k ∧ Measurable μ ∧ (∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k) ∧
        IsHolomorphicBeltramiInvariant f μ := Iff.rfl
section IsInvariantBeltramiCoeffAPI
variable {f μ : ℂ → ℂ} {k : ℝ} (h : IsInvariantBeltramiCoeff f μ k)
include h
/-- The bound parameter $k$ satisfies `Complex.IsBeltramiCoeff k` ($0 \le k < 1$). -/
lemma IsInvariantBeltramiCoeff.isBeltramiCoeff : Complex.IsBeltramiCoeff k := h.1

/-- Every $f$-invariant $k$-Beltrami coefficient $\mu$ is measurable. -/
lemma IsInvariantBeltramiCoeff.measurable : Measurable μ := h.2.1

/-- Every $f$-invariant $k$-Beltrami coefficient satisfies $\lVert \mu(z) \rVert \le k$ a.e. -/
lemma IsInvariantBeltramiCoeff.ae_norm_le : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k := h.2.2.1

/-- Every $f$-invariant $k$-Beltrami coefficient is holomorphically $f$-invariant. -/
lemma IsInvariantBeltramiCoeff.isHolomorphicBeltramiInvariant :
    IsHolomorphicBeltramiInvariant f μ := h.2.2.2

/-- Every $f$-invariant $k$-Beltrami coefficient belongs to $L^\infty(\mathbb{C}, \mathbb{C})$. -/
theorem IsInvariantBeltramiCoeff.memLp_top : MemLp μ ⊤ volume :=
  memLp_top_of_bound h.measurable.aestronglyMeasurable k h.ae_norm_le
end IsInvariantBeltramiCoeffAPI
/-- Beltrami invariance defect $\mathcal{T}_f(\mu)(z) = \mu(f(z)) \overline{f'(z)} - \mu(z)
f'(z)$. -/
noncomputable def beltramiInvarianceDefect (f μ : ℂ → ℂ) (z : ℂ) : ℂ :=
  μ (f z) * star (deriv f z) - μ z * deriv f z

/-- Definitional unfolding of `Dynamics.beltramiInvarianceDefect`. -/
lemma beltramiInvarianceDefect_def (f μ : ℂ → ℂ) :
    beltramiInvarianceDefect f μ = fun z ↦ μ (f z) * star (deriv f z) - μ z * deriv f z := rfl

/-- Pointwise evaluation of `Dynamics.beltramiInvarianceDefect`. -/
@[simp, grind =] lemma beltramiInvarianceDefect_apply (f μ : ℂ → ℂ) (z : ℂ) :
    beltramiInvarianceDefect f μ z = μ (f z) * star (deriv f z) - μ z * deriv f z := rfl

/-- `IsHolomorphicBeltramiInvariant` holds iff `beltramiInvarianceDefect` vanishes a.e. -/
theorem isHolomorphicBeltramiInvariant_iff_beltramiInvarianceDefect_ae_zero {f μ : ℂ → ℂ} :
    IsHolomorphicBeltramiInvariant f μ ↔ beltramiInvarianceDefect f μ =ᵐ[volume] 0 :=
  ⟨fun h ↦ h.mono fun _ ↦ sub_eq_zero.mpr, fun h ↦ h.mono fun _ ↦ sub_eq_zero.mp⟩

/-- Under `QuasiMeasurePreserving f volume volume`, `beltramiInvarianceDefect f` respects `=ᵐ`. -/
theorem beltramiInvarianceDefect_congr_ae {f μ₁ μ₂ : ℂ → ℂ}
    (hf : QuasiMeasurePreserving f volume volume) (hμ : μ₁ =ᵐ[volume] μ₂) :
    beltramiInvarianceDefect f μ₁ =ᵐ[volume] beltramiInvarianceDefect f μ₂ := by
  filter_upwards [hμ, hf.ae_eq_comp hμ] with z hz hfz
  simp only [beltramiInvarianceDefect_apply, Function.comp_apply] at hfz ⊢; rw [hz, hfz]

/-- Under `QuasiMeasurePreserving f volume volume`, holomorphic $f$-invariance respects `=ᵐ`. -/
theorem isHolomorphicBeltramiInvariant_congr_ae {f μ₁ μ₂ : ℂ → ℂ}
    (hf : QuasiMeasurePreserving f volume volume) (hμ : μ₁ =ᵐ[volume] μ₂) :
    IsHolomorphicBeltramiInvariant f μ₁ ↔ IsHolomorphicBeltramiInvariant f μ₂ := by
  rw [isHolomorphicBeltramiInvariant_iff_beltramiInvarianceDefect_ae_zero,
    isHolomorphicBeltramiInvariant_iff_beltramiInvarianceDefect_ae_zero]
  exact ⟨(beltramiInvarianceDefect_congr_ae hf hμ).symm.trans,
    (beltramiInvarianceDefect_congr_ae hf hμ).trans⟩

/-- The zero function is holomorphically $f$-invariant for every $f : \mathbb{C} \to \mathbb{C}$. -/
theorem isHolomorphicBeltramiInvariant_zero (f : ℂ → ℂ) : IsHolomorphicBeltramiInvariant f 0 :=
  Eventually.of_forall fun _ ↦ by simp

/-- The $\mathbb{C}$-submodule $\mathcal{B}_1(f) \le L^\infty(\mathbb{C}, \mathbb{C})$ of
invariant forms. -/
noncomputable def invariantBeltramiSubmodule (f : ℂ → ℂ)
    (hf : QuasiMeasurePreserving f volume volume) :
    Submodule ℂ (Lp ℂ ⊤ (volume : Measure ℂ)) where
  carrier := {μ : Lp ℂ ⊤ (volume : Measure ℂ) | IsHolomorphicBeltramiInvariant f μ}
  zero_mem' := (isHolomorphicBeltramiInvariant_congr_ae hf
    (Lp.coeFn_zero ℂ ⊤ (volume : Measure ℂ))).mpr (isHolomorphicBeltramiInvariant_zero f)
  add_mem' {μ₁ μ₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq, isHolomorphicBeltramiInvariant_congr_ae hf (Lp.coeFn_add μ₁ μ₂),
      isHolomorphicBeltramiInvariant_iff]
    filter_upwards [h₁, h₂] with z hz₁ hz₂; simp only [Pi.add_apply, add_mul, hz₁, hz₂]
  smul_mem' c {μ} hμ := by
    rw [Set.mem_ofPred_eq, isHolomorphicBeltramiInvariant_congr_ae hf (Lp.coeFn_smul c μ),
      isHolomorphicBeltramiInvariant_iff]
    filter_upwards [hμ] with z hz; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, hz]

/-- Underlying carrier set of `Dynamics.invariantBeltramiSubmodule`. -/
lemma invariantBeltramiSubmodule_def (f : ℂ → ℂ) (hf : QuasiMeasurePreserving f volume volume) :
    (invariantBeltramiSubmodule f hf : Set (Lp ℂ ⊤ (volume : Measure ℂ))) =
      {μ : Lp ℂ ⊤ (volume : Measure ℂ) | IsHolomorphicBeltramiInvariant f μ} := rfl

/-- Membership characterization for `Dynamics.invariantBeltramiSubmodule`. -/
@[simp, grind =] lemma mem_invariantBeltramiSubmodule_iff {f : ℂ → ℂ}
    {hf : QuasiMeasurePreserving f volume volume} {μ : Lp ℂ ⊤ (volume : Measure ℂ)} :
    μ ∈ invariantBeltramiSubmodule f hf ↔ IsHolomorphicBeltramiInvariant f μ := Iff.rfl

/-- Membership of `hμ.toLp μ` in `invariantBeltramiSubmodule f hf` is equivalent to
`IsHolomorphicBeltramiInvariant f μ`. -/
theorem mem_invariantBeltramiSubmodule_toLp_iff {f μ : ℂ → ℂ}
    (hf : QuasiMeasurePreserving f volume volume) (hμ : MemLp μ ⊤ volume) :
    hμ.toLp μ ∈ invariantBeltramiSubmodule f hf ↔ IsHolomorphicBeltramiInvariant f μ :=
  isHolomorphicBeltramiInvariant_congr_ae hf (MemLp.coeFn_toLp hμ)

/-- Every $f$-invariant $k$-Beltrami coefficient projects into `invariantBeltramiSubmodule f hf`. -/
theorem IsInvariantBeltramiCoeff.toLp_mem_invariantBeltramiSubmodule {f μ : ℂ → ℂ} {k : ℝ}
    (h : IsInvariantBeltramiCoeff f μ k) (hf : QuasiMeasurePreserving f volume volume) :
    h.memLp_top.toLp μ ∈ invariantBeltramiSubmodule f hf :=
  (mem_invariantBeltramiSubmodule_toLp_iff hf h.memLp_top).mpr h.isHolomorphicBeltramiInvariant

end InvariantBeltramiDefs

section IterateAndSupport

private lemma isHolomorphicBeltramiInvariant_iterate_of_qmp {f μ : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hqmp : QuasiMeasurePreserving f volume volume) (hμ : IsHolomorphicBeltramiInvariant f μ) :
    ∀ n : ℕ, IsHolomorphicBeltramiInvariant (f^[n]) μ
  | 0 => Eventually.of_forall fun _ ↦ by simp
  | n + 1 => by
    rw [isHolomorphicBeltramiInvariant_iff]
    filter_upwards [isHolomorphicBeltramiInvariant_iterate_of_qmp hf hqmp hμ n,
      (hqmp.iterate n).ae hμ] with z hz₁ hz₂
    have hd : deriv (f^[n + 1]) z = deriv f (f^[n] z) * deriv (f^[n]) z := by
      rw [Function.iterate_succ']; exact deriv_comp z (hf (f^[n] z)) ((hf.iterate n) z)
    rw [hd, Function.iterate_succ_apply', star_mul]
    linear_combination star (deriv (f^[n]) z) * hz₂ + deriv f (f^[n] z) * hz₁

/-- Iterate invariance of `IsHolomorphicBeltramiInvariant` for any entire map $f$. -/
theorem IsHolomorphicBeltramiInvariant.iterate {f μ : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hμ : IsHolomorphicBeltramiInvariant f μ) (n : ℕ) :
    IsHolomorphicBeltramiInvariant (f^[n]) μ := by
  by_cases hnc : ∃ z₁ z₂ : ℂ, f z₁ ≠ f z₂
  · exact isHolomorphicBeltramiInvariant_iterate_of_qmp hf (hf.quasiMeasurePreserving_volume hnc)
      hμ n
  · push Not at hnc
    cases n with
    | zero => exact Eventually.of_forall fun _ ↦ by simp
    | succ m =>
      have hconst : f^[m + 1] = fun _ : ℂ ↦ f 0 := by
        rw [show f = fun _ : ℂ ↦ f 0 from funext fun z ↦ hnc z 0]
        induction m with
        | zero => rfl
        | succ _ ih => funext z; rw [Function.iterate_succ_apply, ih]
      rw [hconst]; exact Eventually.of_forall fun _ ↦ by simp

/-- Iterate invariance of `IsInvariantBeltramiCoeff` for any entire map $f$. -/
theorem IsInvariantBeltramiCoeff.iterate {f μ : ℂ → ℂ} {k : ℝ} (hf : Differentiable ℂ f)
    (hμ : IsInvariantBeltramiCoeff f μ k) (n : ℕ) : IsInvariantBeltramiCoeff (f^[n]) μ k :=
  ⟨hμ.isBeltramiCoeff, hμ.measurable, hμ.ae_norm_le, hμ.isHolomorphicBeltramiInvariant.iterate hf n⟩

/-- Submodule inclusion $\mathcal{B}_1(f) \le \mathcal{B}_1(f^{[n]})$ for entire nonsingular $f$. -/
theorem invariantBeltramiSubmodule_le_iterate {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f)
    (hf : QuasiMeasurePreserving f volume volume) (n : ℕ) :
    invariantBeltramiSubmodule f hf ≤ invariantBeltramiSubmodule (f^[n]) (hf.iterate n) :=
  fun _ hμ ↦ hμ.iterate hf_diff n

/-- Indicator truncation to $S$ with $\mathrm{vol}(f^{-1}(S) \triangle S) = 0$ preserves
invariance. -/
theorem IsHolomorphicBeltramiInvariant.indicator {f μ : ℂ → ℂ} {S : Set ℂ}
    (hS : volume (symmDiff (f ⁻¹' S) S) = 0) (hμ : IsHolomorphicBeltramiInvariant f μ) :
    IsHolomorphicBeltramiInvariant f (S.indicator μ) := by
  have hae : ∀ᵐ z : ℂ ∂volume, z ∉ symmDiff (f ⁻¹' S) S := ae_iff.mpr (by simpa using hS)
  rw [isHolomorphicBeltramiInvariant_iff]
  filter_upwards [hμ, hae] with z hz hzS
  have hiff : f z ∈ S ↔ z ∈ S := by rw [Set.mem_symmDiff, mem_preimage] at hzS; tauto
  by_cases hmem : z ∈ S <;>
    [rw [Set.indicator_of_mem (hiff.mpr hmem), Set.indicator_of_mem hmem, hz];
     simp [mt hiff.mp hmem, hmem]]

/-- Indicator truncation to $S^c$ with $\mathrm{vol}(f^{-1}(S) \triangle S) = 0$ preserves
invariance. -/
theorem IsHolomorphicBeltramiInvariant.indicator_compl {f μ : ℂ → ℂ} {S : Set ℂ}
    (hS : volume (symmDiff (f ⁻¹' S) S) = 0) (hμ : IsHolomorphicBeltramiInvariant f μ) :
    IsHolomorphicBeltramiInvariant f (Sᶜ.indicator μ) :=
  hμ.indicator (by rwa [Set.preimage_compl, compl_symmDiff_compl])

/-- Truncating an $f$-invariant $k$-Beltrami coefficient to a measurable a.e.-invariant set $S$. -/
theorem IsInvariantBeltramiCoeff.indicator {f μ : ℂ → ℂ} {k : ℝ} {S : Set ℂ}
    (hSm : MeasurableSet S) (hSi : volume (symmDiff (f ⁻¹' S) S) = 0)
    (hμ : IsInvariantBeltramiCoeff f μ k) : IsInvariantBeltramiCoeff f (S.indicator μ) k := by
  refine ⟨hμ.isBeltramiCoeff, hμ.measurable.indicator hSm, ?_,
    hμ.isHolomorphicBeltramiInvariant.indicator hSi⟩
  filter_upwards [hμ.ae_norm_le] with z hz
  by_cases hm : z ∈ S <;> [simpa [hm] using hz; simp [hm, hμ.isBeltramiCoeff.nonneg]]

/-- Truncating an $f$-invariant $k$-Beltrami coefficient to $S^c$. -/
theorem IsInvariantBeltramiCoeff.indicator_compl {f μ : ℂ → ℂ} {k : ℝ} {S : Set ℂ}
    (hSm : MeasurableSet S) (hSi : volume (symmDiff (f ⁻¹' S) S) = 0)
    (hμ : IsInvariantBeltramiCoeff f μ k) : IsInvariantBeltramiCoeff f (Sᶜ.indicator μ) k :=
  hμ.indicator hSm.compl (by rwa [Set.preimage_compl, compl_symmDiff_compl])

/-- Linear indicator projection $\nu \mapsto [\mathbf{1}_S \nu]$ on $\mathcal{B}_1(f)$. -/
noncomputable def invariantBeltramiIndicatorLinearMap (f : ℂ → ℂ)
    (hf : QuasiMeasurePreserving f volume volume) {S : Set ℂ} (hSm : MeasurableSet S)
    (hSi : volume (symmDiff (f ⁻¹' S) S) = 0) :
    invariantBeltramiSubmodule f hf →ₗ[ℂ] invariantBeltramiSubmodule f hf where
  toFun ν := ⟨((Lp.memLp ν.1).indicator hSm.nullMeasurableSet).toLp (S.indicator ν.1),
    (mem_invariantBeltramiSubmodule_toLp_iff hf
      ((Lp.memLp ν.1).indicator hSm.nullMeasurableSet)).mpr (ν.2.indicator hSi)⟩
  map_add' ν₁ ν₂ := by
    apply Subtype.ext
    change ((Lp.memLp (ν₁ + ν₂).1).indicator hSm.nullMeasurableSet).toLp
        (S.indicator (ν₁ + ν₂).1) =
      ((Lp.memLp ν₁.1).indicator hSm.nullMeasurableSet).toLp (S.indicator ν₁.1) +
        ((Lp.memLp ν₂.1).indicator hSm.nullMeasurableSet).toLp (S.indicator ν₂.1)
    refine Lp.ext ((MemLp.coeFn_toLp _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm))
    filter_upwards [Lp.coeFn_add ν₁.1 ν₂.1,
      MemLp.coeFn_toLp ((Lp.memLp ν₁.1).indicator hSm.nullMeasurableSet),
      MemLp.coeFn_toLp ((Lp.memLp ν₂.1).indicator hSm.nullMeasurableSet)] with z hz hz₁ hz₂
    simp only [Pi.add_apply] at hz ⊢; rw [hz₁, hz₂]
    by_cases hm : z ∈ S
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, Set.indicator_of_mem hm]; exact hz
    · simp [hm]
  map_smul' c ν := by
    apply Subtype.ext
    change ((Lp.memLp (c • ν).1).indicator hSm.nullMeasurableSet).toLp (S.indicator (c • ν).1) =
      c • ((Lp.memLp ν.1).indicator hSm.nullMeasurableSet).toLp (S.indicator ν.1)
    refine Lp.ext ((MemLp.coeFn_toLp _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm))
    filter_upwards [Lp.coeFn_smul c ν.1,
      MemLp.coeFn_toLp ((Lp.memLp ν.1).indicator hSm.nullMeasurableSet)] with z hz hz_ind
    simp only [Pi.smul_apply] at hz ⊢; rw [hz_ind]
    by_cases hm : z ∈ S <;> [rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]; simp [hm]]
    exact hz
section IndicatorLinearMapAPI
variable {f : ℂ → ℂ} (hf : QuasiMeasurePreserving f volume volume) {S : Set ℂ}
  (hSm : MeasurableSet S) (hSi : volume (symmDiff (f ⁻¹' S) S) = 0)
/-- Almost-everywhere evaluation of `invariantBeltramiIndicatorLinearMap`. -/
theorem coeFn_invariantBeltramiIndicatorLinearMap (ν : invariantBeltramiSubmodule f hf) :
    ((invariantBeltramiIndicatorLinearMap f hf hSm hSi ν :
      invariantBeltramiSubmodule f hf) : Lp ℂ ⊤ (volume : Measure ℂ)) =ᵐ[volume]
      S.indicator (ν : Lp ℂ ⊤ (volume : Measure ℂ)) :=
  MemLp.coeFn_toLp ((Lp.memLp ν.1).indicator hSm.nullMeasurableSet)

/-- Idempotence $P_S \circ P_S = P_S$ of `Dynamics.invariantBeltramiIndicatorLinearMap`. -/
@[simp] lemma invariantBeltramiIndicatorLinearMap_idem :
    (invariantBeltramiIndicatorLinearMap f hf hSm hSi).comp
      (invariantBeltramiIndicatorLinearMap f hf hSm hSi) =
      invariantBeltramiIndicatorLinearMap f hf hSm hSi := by
  ext ν : 1; ext1; rw [LinearMap.comp_apply, Lp.ext_iff]
  filter_upwards [coeFn_invariantBeltramiIndicatorLinearMap hf hSm hSi
    (invariantBeltramiIndicatorLinearMap f hf hSm hSi ν),
    coeFn_invariantBeltramiIndicatorLinearMap hf hSm hSi ν] with z hz1 hz2
  rw [hz1, hz2]
  by_cases hm : z ∈ S <;> [rw [Set.indicator_of_mem hm, hz2, Set.indicator_of_mem hm];
    rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm]]

/-- Complementary decomposition $\mathrm{id} = P_S + P_{S^c}$ on $\mathcal{B}_1(f)$. -/
theorem invariantBeltramiIndicatorLinearMap_add_compl :
    invariantBeltramiIndicatorLinearMap f hf hSm hSi +
      invariantBeltramiIndicatorLinearMap f hf hSm.compl
        (by rwa [Set.preimage_compl, compl_symmDiff_compl]) = LinearMap.id := by
  ext ν : 1; ext1; rw [LinearMap.add_apply, LinearMap.id_apply, Submodule.coe_add, Lp.ext_iff]
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [coeFn_invariantBeltramiIndicatorLinearMap hf hSm hSi ν,
    coeFn_invariantBeltramiIndicatorLinearMap hf hSm.compl
      (by rwa [Set.preimage_compl, compl_symmDiff_compl]) ν] with z hz1 hz2
  simp only [Pi.add_apply]; rw [hz1, hz2, ← Pi.add_apply, Set.indicator_self_add_compl]

/-- Orthogonality $P_S \circ P_{S^c} = 0$ of complementary indicator projections on
$\mathcal{B}_1(f)$. -/
@[simp] lemma invariantBeltramiIndicatorLinearMap_comp_compl :
    (invariantBeltramiIndicatorLinearMap f hf hSm hSi).comp
      (invariantBeltramiIndicatorLinearMap f hf hSm.compl
        (by rwa [Set.preimage_compl, compl_symmDiff_compl])) = 0 := by
  ext ν : 1; ext1; rw [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.coe_zero, Lp.ext_iff]
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ ⊤ (volume : Measure ℂ)).symm
  filter_upwards [coeFn_invariantBeltramiIndicatorLinearMap hf hSm hSi
    (invariantBeltramiIndicatorLinearMap f hf hSm.compl
      (by rwa [Set.preimage_compl, compl_symmDiff_compl]) ν),
    coeFn_invariantBeltramiIndicatorLinearMap hf hSm.compl
      (by rwa [Set.preimage_compl, compl_symmDiff_compl]) ν] with z hz1 hz2
  rw [hz1]
  by_cases hm : z ∈ S <;>
    [rw [Set.indicator_of_mem hm, hz2, Set.indicator_of_notMem (not_notMem.mpr hm), Pi.zero_apply];
     rw [Set.indicator_of_notMem hm, Pi.zero_apply]]
end IndicatorLinearMapAPI
/-- Positive witness: $\mu = 0$ is an $f$-invariant $0$-Beltrami coefficient for every $f$. -/
theorem isInvariantBeltramiCoeff_zero (f : ℂ → ℂ) : IsInvariantBeltramiCoeff f 0 0 :=
  ⟨Complex.isBeltramiCoeff_zero, measurable_zero, Eventually.of_forall fun _ ↦ by simp,
    isHolomorphicBeltramiInvariant_zero f⟩

/-- No nonzero constant $\mu \equiv c \ne 0$ satisfies `IsHolomorphicBeltramiInvariantOn` under
$z \mapsto \mathrm{i} z$ on any set $U \subseteq \mathbb{C}$ of positive Lebesgue measure. -/
theorem not_isHolomorphicBeltramiInvariantOn_const_mul_I {c : ℂ} (hc : c ≠ 0) {U : Set ℂ}
    (hU : volume U ≠ 0) :
    ¬ IsHolomorphicBeltramiInvariantOn (fun z : ℂ ↦ Complex.I * z) (fun _ : ℂ ↦ c) U := fun h ↦ by
  refine hU ?_
  have hfalse : ∀ᵐ _ : ℂ ∂volume.restrict U, False := by
    filter_upwards [h] with z hz
    have hd : deriv (fun w : ℂ ↦ Complex.I * w) z = Complex.I :=
      ((hasDerivAt_id z).const_mul Complex.I).deriv.trans (mul_one Complex.I)
    rw [hd, Complex.star_def, Complex.conj_I, mul_neg] at hz
    exact mul_ne_zero two_ne_zero (mul_ne_zero hc Complex.I_ne_zero) (by linear_combination -hz)
  simpa [Measure.restrict_apply_univ] using ae_iff.mp hfalse

/-- No nonzero constant $\mu \equiv c \ne 0$ is invariant under $z \mapsto \mathrm{i} z$. -/
theorem not_isHolomorphicBeltramiInvariant_const_mul_I {c : ℂ} (hc : c ≠ 0) :
    ¬ IsHolomorphicBeltramiInvariant (fun z : ℂ ↦ Complex.I * z) (fun _ : ℂ ↦ c) := fun h ↦
  not_isHolomorphicBeltramiInvariantOn_const_mul_I hc
    (ne_of_gt (lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : ℂ) one_pos)
      (measure_mono (subset_univ _))))
    (isHolomorphicBeltramiInvariantOn_univ.mpr h)

/-- No nonzero constant $c \ne 0$ satisfies `IsInvariantBeltramiCoeff` under $z \mapsto
\mathrm{i} z$. -/
theorem not_isInvariantBeltramiCoeff_const_mul_I {c : ℂ} (hc : c ≠ 0) (k : ℝ) :
    ¬ IsInvariantBeltramiCoeff (fun z : ℂ ↦ Complex.I * z) (fun _ : ℂ ↦ c) k :=
  fun h ↦ not_isHolomorphicBeltramiInvariant_const_mul_I hc h.isHolomorphicBeltramiInvariant

/-- Every $1$-periodic function $\mu(z + 1) = \mu(z)$ is holomorphically `(· + 1)`-invariant. -/
theorem isHolomorphicBeltramiInvariant_add_one_of_periodic {μ : ℂ → ℂ}
    (hper : ∀ z : ℂ, μ (z + 1) = μ z) : IsHolomorphicBeltramiInvariant (fun z : ℂ ↦ z + 1) μ :=
  Eventually.of_forall fun z ↦ by
    have hd : deriv (fun w : ℂ ↦ w + 1) z = 1 := ((hasDerivAt_id z).add_const (1 : ℂ)).deriv
    rw [hd, star_one, mul_one, mul_one, hper z]

/-- Positive and negative separation witnesses for `IsHolomorphicBeltramiInvariantOn` on the unit
disk `Metric.ball 0 1`: the nonzero constant $1/2$ is $(z \mapsto z + 1)$-invariant, while it is
not $(z \mapsto \mathrm{i} z)$-invariant. -/
theorem exists_isHolomorphicBeltramiInvariantOn_and_not_ball :
    IsHolomorphicBeltramiInvariantOn (fun z : ℂ ↦ z + 1) (fun _ : ℂ ↦ (2⁻¹ : ℂ))
        (Metric.ball 0 1) ∧
      ¬ IsHolomorphicBeltramiInvariantOn (fun z : ℂ ↦ Complex.I * z) (fun _ : ℂ ↦ (2⁻¹ : ℂ))
        (Metric.ball 0 1) :=
  ⟨(isHolomorphicBeltramiInvariant_add_one_of_periodic fun _ ↦ rfl).on _,
    not_isHolomorphicBeltramiInvariantOn_const_mul_I (by norm_num)
      (Metric.measure_ball_pos volume (0 : ℂ) one_pos).ne'⟩

/-- Every measurable $1$-periodic $\mu$ bounded a.e. by $0 \le k < 1$ is `(· + 1)`-invariant. -/
theorem isInvariantBeltramiCoeff_add_one_of_periodic {μ : ℂ → ℂ} {k : ℝ}
    (hk : Complex.IsBeltramiCoeff k) (hμ : Measurable μ) (hbound : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k)
    (hper : ∀ z : ℂ, μ (z + 1) = μ z) : IsInvariantBeltramiCoeff (fun z : ℂ ↦ z + 1) μ k :=
  ⟨hk, hμ, hbound, isHolomorphicBeltramiInvariant_add_one_of_periodic hper⟩

/-- The `n`-th unit horizontal strip $\{z \in \mathbb{C} \mid n < \mathrm{Im}(z) < n + 1\}$. -/
def horizontalStrip (n : ℕ) : Set ℂ := {z : ℂ | (n : ℝ) < z.im ∧ z.im < (n : ℝ) + 1}

/-- Definitional unfolding of `Dynamics.horizontalStrip`. -/
lemma horizontalStrip_def (n : ℕ) :
    horizontalStrip n = {z : ℂ | (n : ℝ) < z.im ∧ z.im < (n : ℝ) + 1} := rfl

/-- Membership characterization for `Dynamics.horizontalStrip n`. -/
@[simp, grind =] lemma mem_horizontalStrip_iff {n : ℕ} {z : ℂ} :
    z ∈ horizontalStrip n ↔ (n : ℝ) < z.im ∧ z.im < (n : ℝ) + 1 := Iff.rfl

/-- Every unit horizontal strip `Dynamics.horizontalStrip n` is open in $\mathbb{C}$. -/
lemma isOpen_horizontalStrip (n : ℕ) : IsOpen (horizontalStrip n) :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

/-- Every unit horizontal strip `Dynamics.horizontalStrip n` is Borel measurable. -/
lemma measurableSet_horizontalStrip (n : ℕ) : MeasurableSet (horizontalStrip n) :=
  (isOpen_horizontalStrip n).measurableSet

/-- Every unit horizontal strip `Dynamics.horizontalStrip n` has strictly positive Lebesgue
measure. -/
lemma volume_horizontalStrip_pos (n : ℕ) : 0 < volume (horizontalStrip n) :=
  (isOpen_horizontalStrip n).measure_pos volume ⟨((n : ℝ) + 1 / 2 : ℂ) * Complex.I, by
    have him : ((((n : ℝ) + 1 / 2 : ℂ) * Complex.I)).im = (n : ℝ) + 1 / 2 := by simp
    rw [mem_horizontalStrip_iff, him]; constructor <;> linarith⟩

/-- Unit horizontal translation $z \mapsto z + 1$ preserves `Dynamics.horizontalStrip n`. -/
@[simp] lemma preimage_add_one_horizontalStrip (n : ℕ) :
    (fun z : ℂ ↦ z + 1) ⁻¹' horizontalStrip n = horizontalStrip n := by ext; simp

private lemma isInvariantBeltramiCoeff_horizontalStrip (n : ℕ) :
    IsInvariantBeltramiCoeff (fun z : ℂ ↦ z + 1)
      ((horizontalStrip n).indicator fun _ : ℂ ↦ (2⁻¹ : ℂ)) (1 / 2) ∧
    ¬ (((horizontalStrip n).indicator fun _ : ℂ ↦ (2⁻¹ : ℂ)) =ᵐ[volume] 0) := by
  refine ⟨isInvariantBeltramiCoeff_add_one_of_periodic ⟨by norm_num, by norm_num⟩
    (measurable_const.indicator (measurableSet_horizontalStrip n))
    (Eventually.of_forall fun z ↦ by by_cases hz : z ∈ horizontalStrip n <;> simp [hz])
    (fun z ↦ ?_), fun hae ↦ ?_⟩
  · have hmem : z + 1 ∈ horizontalStrip n ↔ z ∈ horizontalStrip n := by
      simp [mem_horizontalStrip_iff]
    by_cases hz : z ∈ horizontalStrip n <;>
      [rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz];
       rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz]]
  · have hsub : horizontalStrip n ⊆
        {z : ℂ | ((horizontalStrip n).indicator fun _ : ℂ ↦ (2⁻¹ : ℂ)) z ≠ 0} := fun z hz ↦ by
      rw [Set.mem_ofPred_eq, Set.indicator_of_mem hz]; norm_num
    exact (volume_horizontalStrip_pos n).ne'
      (measure_mono_null hsub (by simpa [EventuallyEq] using ae_iff.mp hae))

/-- Genuine nonzero invariant Beltrami witness on `horizontalStrip 0` for $z \mapsto z + 1$. -/
theorem isInvariantBeltramiCoeff_horizontalStrip_zero :
    IsInvariantBeltramiCoeff (fun z : ℂ ↦ z + 1)
      ((horizontalStrip 0).indicator fun _ ↦ (2⁻¹ : ℂ)) (1 / 2) ∧
    ¬ (((horizontalStrip 0).indicator fun _ ↦ (2⁻¹ : ℂ)) =ᵐ[volume] 0) :=
  isInvariantBeltramiCoeff_horizontalStrip 0

/-- Unit translation $z \mapsto z + 1$ preserves Lebesgue null sets backward. -/
theorem quasiMeasurePreserving_add_one :
    QuasiMeasurePreserving (fun z : ℂ ↦ z + 1) volume volume :=
  (differentiable_id.add_const (1 : ℂ)).quasiMeasurePreserving_volume ⟨0, 1, by norm_num⟩

/-- Nontriviality of $\mathcal{B}_1(z \mapsto z + 1)$. -/
scoped instance instNontrivialInvariantBeltramiSubmoduleAddOne
    (hf : QuasiMeasurePreserving (fun z : ℂ ↦ z + 1) volume volume) :
    Nontrivial (invariantBeltramiSubmodule (fun z : ℂ ↦ z + 1) hf) := by
  obtain ⟨hbel, hne⟩ := isInvariantBeltramiCoeff_horizontalStrip_zero
  exact ⟨⟨⟨hbel.memLp_top.toLp _, hbel.toLp_mem_invariantBeltramiSubmodule hf⟩, 0, fun heq ↦ hne
    ((MemLp.coeFn_toLp hbel.memLp_top).symm.trans ((Lp.ext_iff.mp (congrArg Subtype.val heq)).trans
      (Lp.coeFn_zero ℂ ⊤ (volume : Measure ℂ))))⟩⟩

end IterateAndSupport

section WirtingerStraightening
variable {f w₁ w₂ w g μ ν : ℂ → ℂ} {z : ℂ}

/-- **Pointwise Wirtinger straightening equivalence** for $g \circ w_1 =ᶠ[\mathcal{N}(z)] w_2
\circ f$. -/
theorem planarWirtingerDerivBar_eq_zero_iff_intertwining (hf : DifferentiableAt ℂ f z)
    (hw₁ : DifferentiableAt ℝ w₁ z) (hJ₁ : 0 < Complex.complexJacobian w₁ z)
    (hbel₁ : Complex.planarWirtingerDerivBar w₁ z = μ z * Complex.planarWirtingerDeriv w₁ z)
    (hw₂ : DifferentiableAt ℝ w₂ (f z)) (hd₂ : Complex.planarWirtingerDeriv w₂ (f z) ≠ 0)
    (hbel₂ : Complex.planarWirtingerDerivBar w₂ (f z) =
      ν (f z) * Complex.planarWirtingerDeriv w₂ (f z))
    (hg : DifferentiableAt ℝ g (w₁ z)) (hconj : g ∘ w₁ =ᶠ[𝓝 z] w₂ ∘ f) :
    Complex.planarWirtingerDerivBar g (w₁ z) = 0 ↔
      ν (f z) * star (deriv f z) = μ z * deriv f z := by
  have hJ₁_exp : 0 < ‖Complex.planarWirtingerDeriv w₁ z‖ ^ 2 * (1 - ‖μ z‖ ^ 2) := by
    rw [Complex.complexJacobian_apply, hbel₁, norm_mul, mul_pow] at hJ₁; linarith
  have hd₁_ne : Complex.planarWirtingerDeriv w₁ z ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul] at hJ₁_exp; exact lt_irrefl 0 hJ₁_exp
  have hd₁_pos : 0 < ‖Complex.planarWirtingerDeriv w₁ z‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hd₁_ne)
  have h1m_c_ne : (1 : ℂ) - μ z * star (μ z) ≠ 0 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_one,
      ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (by nlinarith : (1 : ℝ) - ‖μ z‖ ^ 2 ≠ 0)
  have hlhs : Complex.planarWirtingerDerivBar (g ∘ w₁) z -
      μ z * Complex.planarWirtingerDeriv (g ∘ w₁) z =
      Complex.planarWirtingerDerivBar g (w₁ z) *
        star (Complex.planarWirtingerDeriv w₁ z) * (1 - μ z * star (μ z)) := by
    rw [Complex.planarWirtingerDerivBar_comp hg hw₁, Complex.planarWirtingerDeriv_comp hg hw₁,
      hbel₁, Complex.star_def, map_mul]; ring
  have hrhs : Complex.planarWirtingerDerivBar (w₂ ∘ f) z -
      μ z * Complex.planarWirtingerDeriv (w₂ ∘ f) z =
      Complex.planarWirtingerDeriv w₂ (f z) * (ν (f z) * star (deriv f z) - μ z * deriv f z) := by
    rw [Complex.planarWirtingerDerivBar_comp hw₂ (hf.restrictScalars ℝ),
      Complex.planarWirtingerDeriv_comp hw₂ (hf.restrictScalars ℝ),
      Complex.planarWirtingerDeriv_of_differentiableAt hf,
      Complex.planarWirtingerDerivBar_of_differentiableAt hf, hbel₂, map_zero, mul_zero,
      Complex.star_def]; ring
  have heq : Complex.planarWirtingerDerivBar g (w₁ z) *
      star (Complex.planarWirtingerDeriv w₁ z) * (1 - μ z * star (μ z)) =
      Complex.planarWirtingerDeriv w₂ (f z) * (ν (f z) * star (deriv f z) - μ z * deriv f z) := by
    rw [← hlhs, ← hrhs, hconj.planarWirtingerDeriv, hconj.planarWirtingerDerivBar]
  rw [← sub_eq_zero (a := ν (f z) * star (deriv f z))]
  refine ⟨fun hg0 ↦ ?_, fun hsub0 ↦ ?_⟩
  · rw [hg0, zero_mul, zero_mul, eq_comm] at heq; exact (mul_eq_zero.mp heq).resolve_left hd₂
  · rw [hsub0, mul_zero] at heq
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right h1m_c_ne)).resolve_right
      (star_ne_zero.mpr hd₁_ne))

/-- Complex-differentiability form of `planarWirtingerDerivBar_eq_zero_iff_intertwining`. -/
theorem differentiableAt_conj_iff_intertwining (hf : DifferentiableAt ℂ f z)
    (hw₁ : DifferentiableAt ℝ w₁ z) (hJ₁ : 0 < Complex.complexJacobian w₁ z)
    (hbel₁ : Complex.planarWirtingerDerivBar w₁ z = μ z * Complex.planarWirtingerDeriv w₁ z)
    (hw₂ : DifferentiableAt ℝ w₂ (f z)) (hd₂ : Complex.planarWirtingerDeriv w₂ (f z) ≠ 0)
    (hbel₂ : Complex.planarWirtingerDerivBar w₂ (f z) =
      ν (f z) * Complex.planarWirtingerDeriv w₂ (f z))
    (hg : DifferentiableAt ℝ g (w₁ z)) (hconj : g ∘ w₁ =ᶠ[𝓝 z] w₂ ∘ f) :
    DifferentiableAt ℂ g (w₁ z) ↔ ν (f z) * star (deriv f z) = μ z * deriv f z :=
  (Complex.differentiableAt_iff_planarWirtingerDerivBar_eq_zero hg).trans
    (planarWirtingerDerivBar_eq_zero_iff_intertwining hf hw₁ hJ₁ hbel₁ hw₂ hd₂ hbel₂ hg hconj)

/-- **Self-conjugacy Wirtinger straightening equivalence** ($w_1 = w_2 = w$, $\nu = \mu$). -/
theorem planarWirtingerDerivBar_eq_zero_iff_beltrami_invariant (hf : DifferentiableAt ℂ f z)
    (hw_z : DifferentiableAt ℝ w z) (hJ_z : 0 < Complex.complexJacobian w z)
    (hbel_z : Complex.planarWirtingerDerivBar w z = μ z * Complex.planarWirtingerDeriv w z)
    (hw_fz : DifferentiableAt ℝ w (f z)) (hJ_fz : 0 < Complex.complexJacobian w (f z))
    (hbel_fz : Complex.planarWirtingerDerivBar w (f z) =
      μ (f z) * Complex.planarWirtingerDeriv w (f z))
    (hg : DifferentiableAt ℝ g (w z)) (hconj : g ∘ w =ᶠ[𝓝 z] w ∘ f) :
    Complex.planarWirtingerDerivBar g (w z) = 0 ↔ μ (f z) * star (deriv f z) = μ z * deriv f z := by
  have hd_fz : Complex.planarWirtingerDeriv w (f z) ≠ 0 := fun h0 ↦ by
    rw [Complex.complexJacobian_apply, h0, norm_zero, zero_pow two_ne_zero] at hJ_fz
    linarith [sq_nonneg ‖Complex.planarWirtingerDerivBar w (f z)‖]
  exact planarWirtingerDerivBar_eq_zero_iff_intertwining hf hw_z hJ_z hbel_z hw_fz hd_fz hbel_fz
    hg hconj

/-- Complex-differentiability form of `planarWirtingerDerivBar_eq_zero_iff_beltrami_invariant`. -/
theorem differentiableAt_self_conj_iff_beltrami_invariant (hf : DifferentiableAt ℂ f z)
    (hw_z : DifferentiableAt ℝ w z) (hJ_z : 0 < Complex.complexJacobian w z)
    (hbel_z : Complex.planarWirtingerDerivBar w z = μ z * Complex.planarWirtingerDeriv w z)
    (hw_fz : DifferentiableAt ℝ w (f z)) (hJ_fz : 0 < Complex.complexJacobian w (f z))
    (hbel_fz : Complex.planarWirtingerDerivBar w (f z) =
      μ (f z) * Complex.planarWirtingerDeriv w (f z))
    (hg : DifferentiableAt ℝ g (w z)) (hconj : g ∘ w =ᶠ[𝓝 z] w ∘ f) :
    DifferentiableAt ℂ g (w z) ↔ μ (f z) * star (deriv f z) = μ z * deriv f z :=
  (Complex.differentiableAt_iff_planarWirtingerDerivBar_eq_zero hg).trans
    (planarWirtingerDerivBar_eq_zero_iff_beltrami_invariant hf hw_z hJ_z hbel_z hw_fz hJ_fz hbel_fz
      hg hconj)

end WirtingerStraightening

section SullivanDimensionBound

/-- Nonzero $L^\infty$ classes on pairwise `AEDisjoint` sets are $\mathbb{C}$-linearly
independent. -/
theorem linearIndependent_lp_of_aedisjoint {ι : Type*} {E : ι → Set ℂ}
    (hdisj : Pairwise (AEDisjoint volume on E)) {ν : ι → Lp ℂ ⊤ (volume : Measure ℂ)}
    (hν_ne : ∀ i, ν i ≠ 0) (hsupp : ∀ i, ∀ᵐ z : ℂ ∂volume, z ∉ E i → ν i z = 0) :
    LinearIndependent ℂ ν := by
  classical
  rw [linearIndependent_iff']; intro s c hsum j hj
  have hsum_zero : (∑ i ∈ s, c i • ν i : Lp ℂ ⊤ (volume : Measure ℂ)) =ᵐ[volume] 0 :=
    (Lp.ext_iff.mp hsum).trans (Lp.coeFn_zero ℂ ⊤ (volume : Measure ℂ))
  have hsum_ae : (fun z : ℂ ↦ ∑ i ∈ s, c i * ν i z) =ᵐ[volume] 0 := by
    filter_upwards [(Lp.coeFn_fun_finsetSum s fun i ↦ c i • ν i).symm.trans hsum_zero,
      (Filter.eventually_all_finset s).mpr fun i _ ↦ Lp.coeFn_smul (c i) (ν i)] with z hz hsm
    exact (Finset.sum_congr rfl fun i hi ↦ (hsm i hi).symm).trans hz
  have hother_disj : ∀ᵐ z : ℂ ∂volume, ∀ i ∈ s.erase j, ¬ (z ∈ E j ∧ z ∈ E i) := by
    refine (Filter.eventually_all_finset (s.erase j)).mpr fun i hi ↦ ?_
    have hnull : volume (E j ∩ E i) = 0 := hdisj (Finset.ne_of_mem_erase hi).symm
    exact ae_iff.mpr (by simpa [Set.mem_inter_iff] using hnull)
  have hnot_ae_zero : ¬ (ν j =ᵐ[volume] (0 : ℂ → ℂ)) := fun hae ↦
    hν_ne j (Lp.ext (hae.trans (Lp.coeFn_zero ℂ ⊤ (volume : Measure ℂ)).symm))
  obtain ⟨z₀, hnz₀, hEj₀, hsum₀, hsupp₀, hdisj₀⟩ : ∃ z₀ : ℂ, ν j z₀ ≠ 0 ∧
      (z₀ ∉ E j → ν j z₀ = 0) ∧ (∑ i ∈ s, c i * ν i z₀ = 0) ∧
      (∀ i ∈ s.erase j, z₀ ∉ E i → ν i z₀ = 0) ∧ (∀ i ∈ s.erase j, ¬ (z₀ ∈ E j ∧ z₀ ∈ E i)) := by
    by_contra hnone; refine hnot_ae_zero ?_
    filter_upwards [hsupp j, hsum_ae,
      (Filter.eventually_all_finset (s.erase j)).mpr fun i _ ↦ hsupp i, hother_disj]
      with z h1 h2 h3 h4
    by_contra hnz; exact hnone ⟨z, hnz, h1, h2, h3, h4⟩
  have hz₀_mem : z₀ ∈ E j := by by_contra hnot; exact hnz₀ (hEj₀ hnot)
  have herase_zero : ∑ i ∈ s.erase j, c i * ν i z₀ = 0 := Finset.sum_eq_zero fun i hi ↦ by
    rw [hsupp₀ i hi fun hEi ↦ hdisj₀ i hi ⟨hz₀_mem, hEi⟩, mul_zero]
  rw [← Finset.add_sum_erase s _ hj, herase_zero, add_zero] at hsum₀
  exact (mul_eq_zero.mp hsum₀).resolve_right hnz₀
section DisjointInvariantSupport
variable {ι : Type*} {f : ℂ → ℂ} (hf : QuasiMeasurePreserving f volume volume) {E : ι → Set ℂ}
/-- **Disjoint invariant-support linear independence** in `invariantBeltramiSubmodule f hf`. -/
theorem linearIndependent_of_aedisjoint_invariantBeltramiSubmodule
    (hdisj : Pairwise (AEDisjoint volume on E)) {ν : ι → invariantBeltramiSubmodule f hf}
    (hν_ne : ∀ i, ν i ≠ 0)
    (hsupp : ∀ i, ∀ᵐ z : ℂ ∂volume, z ∉ E i → (ν i : Lp ℂ ⊤ (volume : Measure ℂ)) z = 0) :
    LinearIndependent ℂ ν :=
  LinearIndependent.of_comp (invariantBeltramiSubmodule f hf).subtype
    (linearIndependent_lp_of_aedisjoint hdisj (fun i h0 ↦ hν_ne i (Subtype.ext h0)) hsupp)

/-- **Sullivan finite-dimensionality bound**: $|\iota| \le \dim_{\mathbb{C}} \mathcal{B}_1(f)$. -/
theorem card_le_finrank_of_aedisjoint_invariantBeltramiSubmodule [Fintype ι]
    [Module.Finite ℂ (invariantBeltramiSubmodule f hf)]
    (hdisj : Pairwise (AEDisjoint volume on E)) {ν : ι → invariantBeltramiSubmodule f hf}
    (hν_ne : ∀ i, ν i ≠ 0)
    (hsupp : ∀ i, ∀ᵐ z : ℂ ∂volume, z ∉ E i → (ν i : Lp ℂ ⊤ (volume : Measure ℂ)) z = 0) :
    Fintype.card ι ≤ Module.finrank ℂ (invariantBeltramiSubmodule f hf) :=
  (linearIndependent_of_aedisjoint_invariantBeltramiSubmodule hf hdisj hν_ne
    hsupp).fintype_card_le_finrank

/-- **Infinite disjoint-support obstruction** when $\mathcal{B}_1(f)$ is finite-dimensional. -/
theorem not_infinite_of_aedisjoint_invariantBeltramiSubmodule [Infinite ι]
    [Module.Finite ℂ (invariantBeltramiSubmodule f hf)]
    (hdisj : Pairwise (AEDisjoint volume on E)) {ν : ι → invariantBeltramiSubmodule f hf}
    (hν_ne : ∀ i, ν i ≠ 0)
    (hsupp : ∀ i, ∀ᵐ z : ℂ ∂volume, z ∉ E i → (ν i : Lp ℂ ⊤ (volume : Measure ℂ)) z = 0) :
    False := by
  let emb : Fin (Module.finrank ℂ (invariantBeltramiSubmodule f hf) + 1) ↪ ι :=
    Fin.valEmbedding.trans (Infinite.natEmbedding ι)
  have hle := ((linearIndependent_of_aedisjoint_invariantBeltramiSubmodule hf hdisj hν_ne
    hsupp).comp emb emb.injective).fintype_card_le_finrank
  rw [Fintype.card_fin] at hle; omega
end DisjointInvariantSupport
/-- Forward-orbit unions $\bigcup_n f^{[n]}(W_i)$ of `AEDisjoint` wandering pieces are
`AEDisjoint`. -/
theorem pairwise_aedisjoint_iUnion_iterate_image {ι : Type*} {f : ℂ → ℂ} {W : Set ℂ}
    (hwand : Pairwise (Disjoint on fun n : ℕ ↦ f^[n] '' W)) (hinj : ∀ n : ℕ, InjOn f (f^[n] '' W))
    (hf_null : ∀ (n : ℕ) {N : Set ℂ}, N ⊆ f^[n] '' W → volume N = 0 → volume (f '' N) = 0)
    {W_part : ι → Set ℂ} (hsub : ∀ i, W_part i ⊆ W)
    (hdisj_W : Pairwise (AEDisjoint volume on W_part)) :
    Pairwise (AEDisjoint volume on fun i : ι ↦ ⋃ n : ℕ, f^[n] '' W_part i) := by
  have hinj_iter : ∀ n : ℕ, InjOn (f^[n]) W := fun n ↦ by
    induction n with
    | zero => exact injOn_id W
    | succ n ih => rw [Function.iterate_succ']; exact (hinj n).comp ih (mapsTo_image (f^[n]) W)
  have hnull_iter : ∀ (n : ℕ) {N : Set ℂ}, N ⊆ W → volume N = 0 → volume (f^[n] '' N) = 0 := by
    intro n; induction n with
    | zero => intro _ _ hN; simpa using hN
    | succ n ih =>
      intro N hNW hN; rw [Function.iterate_succ', Set.image_comp]
      exact hf_null n (Set.image_mono hNW) (ih hNW hN)
  intro i j hij
  change volume ((⋃ n : ℕ, f^[n] '' W_part i) ∩ (⋃ m : ℕ, f^[m] '' W_part j)) = 0
  rw [Set.iUnion_inter, MeasureTheory.measure_iUnion_null_iff]; intro n
  rw [Set.inter_iUnion, MeasureTheory.measure_iUnion_null_iff]; intro m
  by_cases hnm : n = m
  · subst hnm
    have hinter : f^[n] '' W_part i ∩ f^[n] '' W_part j ⊆ f^[n] '' (W_part i ∩ W_part j) := by
      rintro y ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, heq⟩⟩
      exact ⟨x₁, ⟨hx₁, hinj_iter n (hsub i hx₁) (hsub j hx₂) heq.symm ▸ hx₂⟩, rfl⟩
    exact measure_mono_null hinter
      (hnull_iter n (inter_subset_left.trans (hsub i)) (hdisj_W hij))
  · rw [((hwand hnm).mono (Set.image_mono (hsub i)) (Set.image_mono (hsub j))).inter_eq,
      measure_empty]

/-- **Wandering-set partition bound**: $|\iota| \le \dim_{\mathbb{C}} \mathcal{B}_1(f)$. -/
theorem card_le_finrank_of_wandering_partition {ι : Type*} [Fintype ι] {f : ℂ → ℂ}
    (hf : QuasiMeasurePreserving f volume volume)
    [Module.Finite ℂ (invariantBeltramiSubmodule f hf)] {W : Set ℂ}
    (hwand : Pairwise (Disjoint on fun n : ℕ ↦ f^[n] '' W)) (hinj : ∀ n : ℕ, InjOn f (f^[n] '' W))
    (hf_null : ∀ (n : ℕ) {N : Set ℂ}, N ⊆ f^[n] '' W → volume N = 0 → volume (f '' N) = 0)
    {W_part : ι → Set ℂ} (hsub : ∀ i, W_part i ⊆ W)
    (hdisj_W : Pairwise (AEDisjoint volume on W_part))
    {ν : ι → invariantBeltramiSubmodule f hf} (hν_ne : ∀ i, ν i ≠ 0)
    (hsupp : ∀ i, ∀ᵐ z : ℂ ∂volume,
      z ∉ (⋃ n : ℕ, f^[n] '' W_part i) → (ν i : Lp ℂ ⊤ (volume : Measure ℂ)) z = 0) :
    Fintype.card ι ≤ Module.finrank ℂ (invariantBeltramiSubmodule f hf) :=
  card_le_finrank_of_aedisjoint_invariantBeltramiSubmodule hf
    (pairwise_aedisjoint_iUnion_iterate_image hwand hinj hf_null hsub hdisj_W) hν_ne hsupp

/-- Pairwise disjointness of the unit horizontal strips `horizontalStrip n` ($n \in \mathbb{N}$). -/
theorem pairwise_disjoint_horizontalStrip : Pairwise (Disjoint on horizontalStrip) := fun m n hmn ↦
  Set.disjoint_left.mpr fun _ hzm hzn ↦ (lt_or_gt_of_ne hmn).elim
    (fun hlt ↦ by linarith [
      hzm.2, hzn.1, (by exact_mod_cast Nat.succ_le_of_lt hlt : (m : ℝ) + 1 ≤ n)])
    (fun hgt ↦ by linarith [
      hzm.1, hzn.2, (by exact_mod_cast Nat.succ_le_of_lt hgt : (n : ℝ) + 1 ≤ m)])

/-- **Infinite-dimensionality witness**: $\mathcal{B}_1(z \mapsto z + 1)$ is
infinite-dimensional. -/
theorem not_module_finite_invariantBeltramiSubmodule_add_one
    (hf : QuasiMeasurePreserving (fun z : ℂ ↦ z + 1) volume volume) :
    ¬ Module.Finite ℂ (invariantBeltramiSubmodule (fun z : ℂ ↦ z + 1) hf) := fun _ ↦ by
  let hS := isInvariantBeltramiCoeff_horizontalStrip
  let ν : ℕ → invariantBeltramiSubmodule (fun z : ℂ ↦ z + 1) hf := fun n ↦
    ⟨(hS n).1.memLp_top.toLp _, (hS n).1.toLp_mem_invariantBeltramiSubmodule hf⟩
  have hν_ne : ∀ n : ℕ, ν n ≠ 0 := fun n h0 ↦ (hS n).2
    ((MemLp.coeFn_toLp (hS n).1.memLp_top).symm.trans
      ((Lp.ext_iff.mp (congrArg Subtype.val h0)).trans (Lp.coeFn_zero ℂ ⊤ (volume : Measure ℂ))))
  refine not_infinite_of_aedisjoint_invariantBeltramiSubmodule (ι := ℕ) hf
    (pairwise_disjoint_horizontalStrip.mono fun _ _ h ↦ h.aedisjoint) hν_ne fun n ↦ ?_
  filter_upwards [MemLp.coeFn_toLp (hS n).1.memLp_top] with z hz hnot
  rw [hz, Set.indicator_of_notMem hnot]

end SullivanDimensionBound

section CentralizerAndModuli

/-- The *topological dynamical centralizer* $\mathrm{Cent}_{\mathrm{Homeo}}(f) \le (\mathbb{C}
\simeq_{\mathrm{t}} \mathbb{C})$. -/
def homeoCentralizer (f : ℂ → ℂ) : Subgroup (ℂ ≃ₜ ℂ) where
  carrier := {φ : ℂ ≃ₜ ℂ | Function.Semiconj φ f f}
  one_mem' _ := rfl
  mul_mem' {φ₁ φ₂} h₁ h₂ z := by change φ₁ (φ₂ (f z)) = f (φ₁ (φ₂ z)); rw [h₂ z, h₁ (φ₂ z)]
  inv_mem' {φ} h z := φ.injective (by simpa [Homeomorph.inv_apply] using (h (φ.symm z)).symm)

/-- Underlying carrier set of `Dynamics.homeoCentralizer f`. -/
lemma homeoCentralizer_def (f : ℂ → ℂ) :
    (homeoCentralizer f : Set (ℂ ≃ₜ ℂ)) = {φ : ℂ ≃ₜ ℂ | Function.Semiconj φ f f} := rfl

/-- Membership characterization for `Dynamics.homeoCentralizer f`. -/
@[simp, grind =] lemma mem_homeoCentralizer_iff {f : ℂ → ℂ} {φ : ℂ ≃ₜ ℂ} :
    φ ∈ homeoCentralizer f ↔ Function.Semiconj φ f f := Iff.rfl

/-- Predicate for a *$K$-quasiconformal dynamical automorphism* $\varphi$ of $f$. -/
def IsQCDynamicalAut (f : ℂ → ℂ) (φ : ℂ ≃ₜ ℂ) (K : ℝ) : Prop :=
  φ ∈ homeoCentralizer f ∧ Complex.IsQuasiconformalHomeomorphOn K φ Set.univ Set.univ

/-- Definitional unfolding of `Dynamics.IsQCDynamicalAut`. -/
lemma isQCDynamicalAut_def (f : ℂ → ℂ) (φ : ℂ ≃ₜ ℂ) (K : ℝ) :
    IsQCDynamicalAut f φ K =
      (φ ∈ homeoCentralizer f ∧ Complex.IsQuasiconformalHomeomorphOn K φ Set.univ Set.univ) := rfl

/-- Unfolding characterization of `Dynamics.IsQCDynamicalAut`. -/
@[simp, grind =] lemma isQCDynamicalAut_iff {f : ℂ → ℂ} {φ : ℂ ≃ₜ ℂ} {K : ℝ} :
    IsQCDynamicalAut f φ K ↔
      φ ∈ homeoCentralizer f ∧ Complex.IsQuasiconformalHomeomorphOn K φ Set.univ Set.univ := Iff.rfl

/-- Every $K$-quasiconformal dynamical automorphism of $f$ belongs to `homeoCentralizer f`. -/
lemma IsQCDynamicalAut.mem_homeoCentralizer {f : ℂ → ℂ} {φ : ℂ ≃ₜ ℂ} {K : ℝ}
    (h : IsQCDynamicalAut f φ K) : φ ∈ homeoCentralizer f := h.1

/-- Every $K$-quasiconformal dynamical automorphism is a global quasiconformal homeomorphism. -/
lemma IsQCDynamicalAut.isQuasiconformalHomeomorph {f : ℂ → ℂ} {φ : ℂ ≃ₜ ℂ} {K : ℝ}
    (h : IsQCDynamicalAut f φ K) : Complex.IsQuasiconformalHomeomorph φ := ⟨K, h.2⟩

/-- `Homeomorph.refl ℂ` is a `1`-quasiconformal dynamical automorphism of every $f$. -/
theorem isQCDynamicalAut_refl (f : ℂ → ℂ) : IsQCDynamicalAut f (Homeomorph.refl ℂ) 1 :=
  ⟨(homeoCentralizer f).one_mem, Complex.isQuasiconformalHomeomorphOn_id le_rfl Set.univ⟩

/-- Non-holomorphic witness for `IsQCDynamicalAut` vs orientation-reversing `conjCLE`. -/
theorem isQCDynamicalAut_affineBeltramiHomeomorph_id {c : ℂ} (hc : ‖c‖ < 1) :
    IsQCDynamicalAut id (Complex.affineBeltramiHomeomorph c hc) (Complex.maximalDilatation ‖c‖) ∧
    ∀ K : ℝ, ¬ IsQCDynamicalAut id Complex.conjCLE.toHomeomorph K :=
  ⟨⟨fun _ ↦ rfl, funext (Complex.affineBeltramiHomeomorph_apply c hc) ▸
    Complex.isQuasiconformalHomeomorphOn_affineBeltramiMap hc⟩,
   fun K hK ↦ Complex.not_isQuasiconformalHomeomorph_conj ⟨K, hK.2⟩⟩

/-- Any subgroup $G \le (\mathbb{C} \simeq_{\mathrm{t}} \mathbb{C})$ mapping $E$ into $E$
satisfies $\varphi(E) = E$. -/
theorem image_eq_of_mem_of_mapsTo {G : Subgroup (ℂ ≃ₜ ℂ)} {E : Set ℂ}
    (hGE : ∀ φ ∈ G, MapsTo φ E E) {φ : ℂ ≃ₜ ℂ} (hφ : φ ∈ G) : φ '' E = E :=
  Subset.antisymm (hGE φ hφ).image_subset fun z hz ↦
    ⟨φ.symm z, hGE φ⁻¹ (G.inv_mem hφ) hz, φ.apply_symm_apply z⟩
section RestrictionHom
variable {G : Subgroup (ℂ ≃ₜ ℂ)} {E : Set ℂ} (hGE : ∀ φ ∈ G, MapsTo φ E E)
/-- Restriction of an element of an $E$-preserving subgroup $G$ to a self-homeomorphism of $E$. -/
noncomputable def subgroupRestrictHomeomorph (φ : G) : E ≃ₜ E where
  toFun z := ⟨φ.1 z.1, hGE φ.1 φ.2 z.2⟩
  invFun z := ⟨φ.1.symm z.1, hGE φ.1⁻¹ (G.inv_mem φ.2) z.2⟩
  left_inv z := Subtype.ext (φ.1.symm_apply_apply z.1)
  right_inv z := Subtype.ext (φ.1.apply_symm_apply z.1)
  continuous_toFun := (φ.1.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (φ.1.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Forward evaluation of `Dynamics.subgroupRestrictHomeomorph` coerced to $\mathbb{C}$. -/
@[simp, grind =] lemma coe_restrictHomeomorph_apply (φ : G) (z : E) :
    ((subgroupRestrictHomeomorph hGE φ z : E) : ℂ) = φ.1 z.1 := rfl

/-- Inverse evaluation of `Dynamics.subgroupRestrictHomeomorph` coerced to $\mathbb{C}$. -/
@[simp, grind =] lemma coe_restrictHomeomorph_symm_apply (φ : G) (z : E) :
    (((subgroupRestrictHomeomorph hGE φ).symm z : E) : ℂ) = φ.1.symm z.1 := rfl

/-- Restriction homomorphism $\rho_E : G \to (E \simeq_{\mathrm{t}} E)$. -/
noncomputable def restrictHomeomorphHom (G : Subgroup (ℂ ≃ₜ ℂ)) (E : Set ℂ)
    (hGE : ∀ φ ∈ G, MapsTo φ E E) : G →* (E ≃ₜ E) where
  toFun := subgroupRestrictHomeomorph hGE
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- Evaluation of `Dynamics.restrictHomeomorphHom` on an element $\varphi \in G$. -/
@[simp, grind =] lemma restrictHomeomorphHom_apply (φ : G) :
    restrictHomeomorphHom G E hGE φ = subgroupRestrictHomeomorph hGE φ := rfl
end RestrictionHom
/-- The *$E$-trivial subgroup* $G_0(E) \le G$ of elements fixing $E$ pointwise. -/
def trivialOnSubgroup (G : Subgroup (ℂ ≃ₜ ℂ)) (E : Set ℂ) : Subgroup G where
  carrier := {φ : G | ∀ z ∈ E, φ.1 z = z}
  one_mem' _ _ := rfl
  mul_mem' {φ₁ φ₂} h₁ h₂ z hz := by change φ₁.1 (φ₂.1 z) = z; rw [h₂ z hz, h₁ z hz]
  inv_mem' {φ} h z hz := φ.1.injective (by
    change φ.1 (φ.1.symm z) = φ.1 z; rw [φ.1.apply_symm_apply, h z hz])

/-- Underlying carrier set of `Dynamics.trivialOnSubgroup G E`. -/
lemma trivialOnSubgroup_def (G : Subgroup (ℂ ≃ₜ ℂ)) (E : Set ℂ) :
    (trivialOnSubgroup G E : Set G) = {φ : G | ∀ z ∈ E, φ.1 z = z} := rfl

/-- Membership characterization for `Dynamics.trivialOnSubgroup G E`. -/
@[simp, grind =] lemma mem_trivialOnSubgroup_iff {G : Subgroup (ℂ ≃ₜ ℂ)} {E : Set ℂ} {φ : G} :
    φ ∈ trivialOnSubgroup G E ↔ ∀ z ∈ E, φ.1 z = z := Iff.rfl

/-- `trivialOnSubgroup G E` coincides with the kernel of `restrictHomeomorphHom G E hGE`. -/
theorem ker_restrictHomeomorphHom {G : Subgroup (ℂ ≃ₜ ℂ)} {E : Set ℂ}
    (hGE : ∀ φ ∈ G, MapsTo φ E E) :
    (restrictHomeomorphHom G E hGE).ker = trivialOnSubgroup G E := by
  ext φ; rw [MonoidHom.mem_ker, mem_trivialOnSubgroup_iff]
  exact ⟨fun h z hz ↦ congrArg (fun e : E ≃ₜ E ↦ (e ⟨z, hz⟩ : ℂ)) h,
    fun h ↦ by ext ⟨z, hz⟩; exact h z hz⟩

/-- Whenever $G$ maps $E$ into $E$, `trivialOnSubgroup G E` is a normal subgroup of $G$. -/
theorem normal_trivialOnSubgroup_of_mapsTo {G : Subgroup (ℂ ≃ₜ ℂ)} {E : Set ℂ}
    (hGE : ∀ φ ∈ G, MapsTo φ E E) : (trivialOnSubgroup G E).Normal := by
  rw [← ker_restrictHomeomorphHom hGE]; exact MonoidHom.normal_ker (restrictHomeomorphHom G E hGE)

/-- Mixin asserting that every element of $G \le (\mathbb{C} \simeq_{\mathrm{t}} \mathbb{C})$
maps $E$ into $E$. -/
class IsSetInvariantSubgroup (G : Subgroup (ℂ ≃ₜ ℂ)) (E : Set ℂ) : Prop where
  /-- Every homeomorphism in `G` maps `E` into `E`. -/
  mapsTo : ∀ φ ∈ G, MapsTo φ E E

/-- Unfolding characterization of `Dynamics.IsSetInvariantSubgroup`. -/
@[simp, grind =] lemma isSetInvariantSubgroup_iff {G : Subgroup (ℂ ≃ₜ ℂ)} {E : Set ℂ} :
    IsSetInvariantSubgroup G E ↔ ∀ φ ∈ G, MapsTo φ E E :=
  ⟨fun h ↦ h.mapsTo, fun h ↦ ⟨h⟩⟩

/-- Automatic normality of `trivialOnSubgroup G E` whenever `[IsSetInvariantSubgroup G E]` holds. -/
instance instNormalTrivialOnSubgroup (G : Subgroup (ℂ ≃ₜ ℂ)) (E : Set ℂ)
    [hGE : IsSetInvariantSubgroup G E] : (trivialOnSubgroup G E).Normal :=
  normal_trivialOnSubgroup_of_mapsTo hGE.mapsTo

/-- For any $f : \mathbb{C} \to \mathbb{C}$, `homeoCentralizer f` preserves
`Function.periodicPts f`. -/
theorem isSetInvariantSubgroup_homeoCentralizer_periodicPts (f : ℂ → ℂ) :
    IsSetInvariantSubgroup (homeoCentralizer f) (Function.periodicPts f) :=
  ⟨fun _ hφ _ ⟨n, hn, hper⟩ ↦ ⟨n, hn, hper.map hφ⟩⟩

/-- The centralizer of $z \mapsto z + 1$ does not preserve `horizontalStrip n`, as vertical
translation $z \mapsto z + \mathrm{i}$ commutes with $z \mapsto z + 1$ and shifts the strip. -/
theorem not_isSetInvariantSubgroup_homeoCentralizer_add_one_horizontalStrip (n : ℕ) :
    ¬ IsSetInvariantSubgroup (homeoCentralizer (fun z : ℂ ↦ z + 1)) (horizontalStrip n) := by
  intro h
  have hI : Homeomorph.addRight (Complex.I : ℂ) ∈ homeoCentralizer (fun z : ℂ ↦ z + 1) :=
    fun z ↦ add_right_comm z 1 Complex.I
  have hz : ((n : ℝ) + 1 / 2 : ℂ) * Complex.I ∈ horizontalStrip n := by
    have him : (((n : ℝ) + 1 / 2 : ℂ) * Complex.I).im = (n : ℝ) + 1 / 2 := by simp
    rw [mem_horizontalStrip_iff, him]; constructor <;> linarith
  have hmem := h.mapsTo _ hI hz
  rw [mem_horizontalStrip_iff] at hmem
  have him' : (Homeomorph.addRight (Complex.I : ℂ) (((n : ℝ) + 1 / 2 : ℂ) * Complex.I)).im =
      (n : ℝ) + 3 / 2 := by
    change (((n : ℝ) + 1 / 2 : ℂ) * Complex.I + Complex.I).im = (n : ℝ) + 3 / 2
    simp; ring
  linarith [hmem.2]

/-- Positive and negative separation witnesses for `Dynamics.IsSetInvariantSubgroup` on nontrivial
dynamical centralizers and proper subsets of $\mathbb{C}$. -/
theorem exists_isSetInvariantSubgroup_and_not :
    IsSetInvariantSubgroup (homeoCentralizer (fun z : ℂ ↦ z ^ 2))
        (Function.periodicPts (fun z : ℂ ↦ z ^ 2)) ∧
      ¬ IsSetInvariantSubgroup (homeoCentralizer (fun z : ℂ ↦ z + 1)) (horizontalStrip 0) :=
  ⟨isSetInvariantSubgroup_homeoCentralizer_periodicPts _,
    not_isSetInvariantSubgroup_homeoCentralizer_add_one_horizontalStrip 0⟩

/-- The *marked dynamical moduli group* $\mathrm{Mod}(G, E) := G / G_0(E)$ relative to $E$. -/
abbrev MarkedDynModuli (G : Subgroup (ℂ ≃ₜ ℂ)) (E : Set ℂ) : Type :=
  G ⧸ trivialOnSubgroup G E
section MarkedDynModuliDescent
variable (G : Subgroup (ℂ ≃ₜ ℂ)) (E : Set ℂ) [hGE : IsSetInvariantSubgroup G E]
/-- Faithful descent homomorphism $\mathrm{Mod}(G, E) \to (E \simeq_{\mathrm{t}} E)$. -/
noncomputable def markedDynModuliToHomeomorph :
    MarkedDynModuli G E →* (E ≃ₜ E) :=
  QuotientGroup.lift (trivialOnSubgroup G E) (restrictHomeomorphHom G E hGE.mapsTo) fun φ hφ ↦ by
    rwa [← ker_restrictHomeomorphHom hGE.mapsTo] at hφ

/-- Evaluation of `markedDynModuliToHomeomorph` on a quotient coset `QuotientGroup.mk φ`. -/
@[simp] lemma markedDynModuliToHomeomorph_mk (φ : G) :
    markedDynModuliToHomeomorph G E (QuotientGroup.mk φ) =
      subgroupRestrictHomeomorph hGE.mapsTo φ := rfl

/-- Faithfulness: `markedDynModuliToHomeomorph G E` is injective. -/
theorem markedDynModuliToHomeomorph_injective : Injective (markedDynModuliToHomeomorph G E) := by
  refine (MonoidHom.ker_eq_bot_iff (markedDynModuliToHomeomorph G E)).mp (eq_bot_iff.mpr ?_)
  intro q hq; induction q using QuotientGroup.induction_on with
  | H φ => exact (QuotientGroup.eq_one_iff φ).mpr (ker_restrictHomeomorphHom hGE.mapsTo ▸ hq)
end MarkedDynModuliDescent
/-- Descent action of `MarkedDynModuli G E` commutes with $f|_E$ when $G \le
\mathrm{Cent}_{\mathrm{Homeo}}(f)$ and $f(E) \subseteq E$ (`MapsTo f E E`). -/
theorem semiconj_markedDynModuliToHomeomorph {f : ℂ → ℂ} {G : Subgroup (ℂ ≃ₜ ℂ)} {E : Set ℂ}
    [IsSetInvariantSubgroup G E] (hGf : G ≤ homeoCentralizer f) (hfE : MapsTo f E E)
    (q : MarkedDynModuli G E) :
    Function.Semiconj (markedDynModuliToHomeomorph G E q) (hfE.restrict f E E)
      (hfE.restrict f E E) := by
  induction q using QuotientGroup.induction_on with
  | H φ => intro z; exact Subtype.ext (hGf φ.2 z.1)

/-- Every $\varphi \in \mathrm{Cent}_{\mathrm{Homeo}}(f)$ commutes with all iterates $f^{[n]}$. -/
theorem semiconj_iterate_of_mem_homeoCentralizer {f : ℂ → ℂ} {φ : ℂ ≃ₜ ℂ}
    (hφ : φ ∈ homeoCentralizer f) (n : ℕ) : Function.Semiconj φ (f^[n]) (f^[n]) :=
  hφ.iterate_right n

/-- Every $\varphi \in \mathrm{Cent}_{\mathrm{Homeo}}(f)$ maps the period-$n$ locus onto itself. -/
theorem image_isPeriodicPt_of_mem_homeoCentralizer {f : ℂ → ℂ} {φ : ℂ ≃ₜ ℂ}
    (hφ : φ ∈ homeoCentralizer f) (n : ℕ) :
    φ '' {z | IsPeriodicPt f n z} = {z | IsPeriodicPt f n z} :=
  image_eq_of_mem_of_mapsTo (G := homeoCentralizer f) (E := {z | IsPeriodicPt f n z})
    (fun _ hψ _ hz ↦ hz.map hψ) hφ

/-- Every $\varphi \in \mathrm{Cent}_{\mathrm{Homeo}}(f)$ preserves `Function.periodicPts f`. -/
theorem image_periodicPts_of_mem_homeoCentralizer {f : ℂ → ℂ} {φ : ℂ ≃ₜ ℂ}
    (hφ : φ ∈ homeoCentralizer f) : φ '' Function.periodicPts f = Function.periodicPts f := by
  refine image_eq_of_mem_of_mapsTo (G := homeoCentralizer f) (fun _ hψ _ hz ↦ ?_) hφ
  obtain ⟨n, hn, hper⟩ := hz; exact ⟨n, hn, hper.map hψ⟩

/-- Every affine $\varphi(z) = a z + b$ ($a \ne 0$) commuting with $f$ preserves `fatouSet f`. -/
theorem image_fatouSet_of_mem_homeoCentralizer_affine {f : ℂ → ℂ} {φ : ℂ ≃ₜ ℂ}
    (hφ : φ ∈ homeoCentralizer f) {a b : ℂ} (ha : a ≠ 0) (haff : ∀ z : ℂ, φ z = a * z + b) :
    φ '' fatouSet f = fatouSet f :=
  funext haff ▸ image_fatouSet_affine_conj ha fun z ↦ by simpa [haff] using hφ z

/-- Every affine $\varphi(z) = a z + b$ ($a \ne 0$) commuting with $f$ preserves `juliaSet f`. -/
theorem image_juliaSet_of_mem_homeoCentralizer_affine {f : ℂ → ℂ} {φ : ℂ ≃ₜ ℂ}
    (hφ : φ ∈ homeoCentralizer f) {a b : ℂ} (ha : a ≠ 0) (haff : ∀ z : ℂ, φ z = a * z + b) :
    φ '' juliaSet f = juliaSet f :=
  funext haff ▸ image_juliaSet_affine_conj ha fun z ↦ by simpa [haff] using hφ z

/-- Conjugation by $h$ maps `homeoCentralizer f` onto `homeoCentralizer (h ∘ f ∘ h.symm)`. -/
theorem map_conj_homeoCentralizer (f : ℂ → ℂ) (h : ℂ ≃ₜ ℂ) :
    (homeoCentralizer f).map (MulAut.conj h).toMonoidHom =
      homeoCentralizer (h ∘ f ∘ h.symm) := by
  ext ψ; rw [Subgroup.mem_map]
  refine ⟨?_, fun hψ ↦ ⟨h⁻¹ * ψ * h, fun z ↦ ?_, by simp [MulAut.conj_apply]; group⟩⟩
  · rintro ⟨φ, hφ, rfl⟩ z
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Function.comp_apply,
      Homeomorph.mul_apply, Homeomorph.inv_apply, Homeomorph.symm_apply_apply]
    rw [hφ (h.symm z)]
  · have hz := hψ (h z); simp only [Function.comp_apply, Homeomorph.symm_apply_apply] at hz
    change h.symm (ψ (h (f z))) = f (h.symm (ψ (h z))); rw [hz, Homeomorph.symm_apply_apply]

/-- Conjugacy isomorphism $\mathrm{Cent}_{\mathrm{Homeo}}(f) \simeq^*
\mathrm{Cent}_{\mathrm{Homeo}}(h \circ f \circ h^{-1})$. -/
noncomputable def homeoCentralizerConjMulEquiv (f : ℂ → ℂ) (h : ℂ ≃ₜ ℂ) :
    homeoCentralizer f ≃* homeoCentralizer (h ∘ f ∘ h.symm) :=
  ((homeoCentralizer f).equivMapOfInjective (MulAut.conj h).toMonoidHom
    (MulAut.conj h).injective).trans (MulEquiv.subgroupCongr (map_conj_homeoCentralizer f h))

/-- Forward evaluation of `Dynamics.homeoCentralizerConjMulEquiv` as inner conjugation by $h$. -/
@[simp, grind =]
lemma coe_homeoCentralizerConjMulEquiv_apply (f : ℂ → ℂ) (h : ℂ ≃ₜ ℂ) (φ : homeoCentralizer f) :
    (homeoCentralizerConjMulEquiv f h φ : ℂ ≃ₜ ℂ) = h * φ.1 * h⁻¹ := rfl

/-- Inverse evaluation of `Dynamics.homeoCentralizerConjMulEquiv` as inverse inner conjugation. -/
@[simp, grind =] lemma coe_homeoCentralizerConjMulEquiv_symm_apply (f : ℂ → ℂ) (h : ℂ ≃ₜ ℂ)
    (ψ : homeoCentralizer (h ∘ f ∘ h.symm)) :
    ((homeoCentralizerConjMulEquiv f h).symm ψ : ℂ ≃ₜ ℂ) = h⁻¹ * ψ.1 * h :=
  (MulAut.conj h).injective <| by
    let φ := ((homeoCentralizerConjMulEquiv f h).symm ψ : ℂ ≃ₜ ℂ)
    have happ : h * φ * h⁻¹ = ψ.1 :=
      congrArg Subtype.val ((homeoCentralizerConjMulEquiv f h).apply_symm_apply ψ)
    change h * φ * h⁻¹ = h * (h⁻¹ * ψ.1 * h) * h⁻¹; rw [happ]; group

/-- Conjugation by $h$ transports `MapsTo φ E E` on $G$ to `MapsTo ψ (h '' E) (h '' E)`. -/
theorem mapsTo_image_of_mem_map_conj {G : Subgroup (ℂ ≃ₜ ℂ)} {E : Set ℂ}
    (hGE : ∀ φ ∈ G, MapsTo φ E E) (h : ℂ ≃ₜ ℂ) :
    ∀ ψ ∈ G.map (MulAut.conj h).toMonoidHom, MapsTo ψ (h '' E) (h '' E) := by
  rintro _ ⟨φ, hφ, rfl⟩ _ ⟨z, hzE, rfl⟩
  exact ⟨φ z, hGE φ hφ hzE, by simp [MulAut.conj_apply]⟩

/-- Instance propagation of `IsSetInvariantSubgroup` under conjugation by $h$. -/
instance instIsSetInvariantSubgroupMapConj (G : Subgroup (ℂ ≃ₜ ℂ)) (E : Set ℂ) (h : ℂ ≃ₜ ℂ)
    [hGE : IsSetInvariantSubgroup G E] :
    IsSetInvariantSubgroup (G.map (MulAut.conj h).toMonoidHom) (h '' E) :=
  ⟨mapsTo_image_of_mem_map_conj hGE.mapsTo h⟩

/-- Conjugacy isomorphism $\mathrm{Mod}(G, E) \simeq^* \mathrm{Mod}(h G h^{-1}, h(E))$. -/
noncomputable def markedDynModuliConjMulEquiv (G : Subgroup (ℂ ≃ₜ ℂ)) (E : Set ℂ)
    [IsSetInvariantSubgroup G E] (h : ℂ ≃ₜ ℂ) :
    MarkedDynModuli G E ≃* MarkedDynModuli (G.map (MulAut.conj h).toMonoidHom) (h '' E) :=
  QuotientGroup.congr (trivialOnSubgroup G E)
    (trivialOnSubgroup (G.map (MulAut.conj h).toMonoidHom) (h '' E))
    (G.equivMapOfInjective (MulAut.conj h).toMonoidHom (MulAut.conj h).injective) (by
      ext ψ; rw [Subgroup.mem_map, mem_trivialOnSubgroup_iff]
      refine ⟨?_, fun hψ ↦ ?_⟩
      · rintro ⟨φ, hφ, rfl⟩ _ ⟨z, hzE, rfl⟩
        change (h * φ.1 * h⁻¹) (h z) = h z; simp [mem_trivialOnSubgroup_iff.mp hφ z hzE]
      · obtain ⟨φ, hφG, hφ_eq⟩ := ψ.2
        refine ⟨⟨φ, hφG⟩, mem_trivialOnSubgroup_iff.mpr fun z hzE ↦ h.injective ?_,
          Subtype.ext hφ_eq⟩
        simpa [← hφ_eq, MulAut.conj_apply] using hψ (h z) (mem_image_of_mem h hzE))

/-- Evaluation of `markedDynModuliConjMulEquiv` on a quotient coset `QuotientGroup.mk φ`. -/
lemma markedDynModuliConjMulEquiv_mk (G : Subgroup (ℂ ≃ₜ ℂ)) (E : Set ℂ)
    [IsSetInvariantSubgroup G E] (h : ℂ ≃ₜ ℂ) (φ : G) :
    markedDynModuliConjMulEquiv G E h (QuotientGroup.mk φ) =
      QuotientGroup.mk ⟨h * φ.1 * h⁻¹, Subgroup.mem_map_of_mem _ φ.2⟩ := rfl

end CentralizerAndModuli

end Dynamics
