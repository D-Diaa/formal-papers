/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SPDE.DirichletSineBasis

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Reaction–Diffusion $L^2$ Nemytskii Drift and Diffusion Operators

Constructs the $L^2([0, 1]; \mathbb{R}^r)$ Nemytskii drift operator `rdL2Drift` and
multiplication–diffusion operator `rdL2Diffusion` associated with globally Lipschitz dissipative
1D Dirichlet reaction–diffusion coefficients, establishing linear growth, global state-Lipschitz
regularity, joint measurability, basis symmetry, and uniform right-invertibility on `RDL2Space r`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.ProbabilityTheory.rdSineBasis_ae_eq`,
  `PaperLib.ProbabilityTheory.inner_rdL2Space_rdSineBasis`
- `PaperLib.ProbabilityTheory.rdL2Drift`, `PaperLib.ProbabilityTheory.rdL2Drift_ae_eq`,
  `PaperLib.ProbabilityTheory.rdL2Drift_rdEmbedL2_ae_eq`,
  `PaperLib.ProbabilityTheory.isGloballyLipschitzInState_rdL2Drift`,
  `PaperLib.ProbabilityTheory.hasLinearGrowth_rdL2Drift`,
  `PaperLib.ProbabilityTheory.measurable_uncurry_rdL2Drift`
- `PaperLib.ProbabilityTheory.rdL2Diffusion`, `PaperLib.ProbabilityTheory.rdL2Diffusion_ae_eq`,
  `PaperLib.ProbabilityTheory.hasLinearGrowth_rdL2Diffusion`,
  `PaperLib.ProbabilityTheory.isGloballyLipschitzInState_rdL2Diffusion`,
  `PaperLib.ProbabilityTheory.measurable_rdL2Diffusion_apply`,
  `PaperLib.ProbabilityTheory.isSymmetricOnBasis_rdL2Diffusion`,
  `PaperLib.ProbabilityTheory.isRightInvertibleDiffusion_rdL2Diffusion`

## References

- S. Cerrai, "Stochastic reaction-diffusion systems with multiplicative noise and non-Lipschitz
  reaction term", *Probability Theory and Related Fields* 125(2), 271–304 (2003),
  DOI `10.1007/s00440-002-0230-6`.
- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
  University Press, 2014, DOI `10.1017/CBO9781107295513`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology unitInterval

namespace PaperLib.ProbabilityTheory

/-! ### 1. Measurability and $L^2$ Nemytskii Operator Helpers -/

section L2BridgeHelpers

private noncomputable def proj01 (ξ : ℝ) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one ξ

private lemma continuous_proj01 : Continuous proj01 :=
  continuous_projIcc (h := zero_le_one)

private lemma measurable_proj01 : Measurable proj01 :=
  continuous_proj01.measurable

private abbrev rdMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

private lemma rdMeasure_univ : rdMeasure Set.univ = 1 := by
  simp [rdMeasure]

private lemma norm_toLp_le_of_bound {r : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin r)} {C : ℝ}
    (hC : 0 ≤ C) (hf : MemLp f 2 rdMeasure) (hbd : ∀ᵐ ξ ∂rdMeasure, ‖f ξ‖ ≤ C) :
    ‖hf.toLp f‖ ≤ C := by
  rw [Lp.norm_toLp]
  have : Fact (rdMeasure Set.univ < ⊤) := ⟨by simp [rdMeasure]⟩
  refine ENNReal.toReal_le_of_le_ofReal hC
    ((eLpNorm_le_of_ae_bound hf.aestronglyMeasurable hbd).trans_eq ?_)
  simp [rdMeasure]

private lemma norm_toLp_le_of_ae_le_abs {r : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin r)}
    {g : ℝ → ℝ} (hf : MemLp f 2 rdMeasure) (hg : MemLp g 2 rdMeasure)
    (hle : ∀ᵐ ξ ∂rdMeasure, ‖f ξ‖ ≤ |g ξ|) :
    ‖hf.toLp f‖ ≤ ‖hg.toLp g‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp]
  exact ENNReal.toReal_mono hg.eLpNorm_lt_top.ne
    (eLpNorm_mono_ae hf.aestronglyMeasurable
      (hle.mono fun ξ hξ ↦ by simpa only [Real.norm_eq_abs] using hξ))

private lemma norm_toLp_const_mul_norm_sub {r : ℕ} {c : ℝ} (hc : 0 ≤ c) (x y : RDL2Space r)
    (hm : MemLp (fun ξ ↦ c * ‖(x : ℝ → EuclideanSpace ℝ (Fin r)) ξ -
      (y : ℝ → EuclideanSpace ℝ (Fin r)) ξ‖) 2 rdMeasure) :
    ‖hm.toLp _‖ = c * ‖x - y‖ := by
  have hnorm_xy := (Lp.memLp (x - y)).norm
  have hsmul : hm.toLp _ = c • (hnorm_xy.toLp fun ξ ↦
      ‖((x - y : RDL2Space r) : ℝ → EuclideanSpace ℝ (Fin r)) ξ‖) := Lp.ext <| by
    filter_upwards [hm.coeFn_toLp, Lp.coeFn_smul c (hnorm_xy.toLp _),
      hnorm_xy.coeFn_toLp, Lp.coeFn_sub x y] with ξ h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.sub_apply]
  rw [hsmul, norm_smul, Real.norm_of_nonneg hc, Lp.norm_toLp, Lp.norm_def, eLpNorm_norm]
  exact Lp.aestronglyMeasurable (x - y)

private lemma aestronglyMeasurable_toLp_of_coord {r : ℕ} {μ : Measure ℝ}
    {f : ℝ → Fin r → ℝ} (hf : ∀ i : Fin r, AEStronglyMeasurable (fun ξ ↦ f ξ i) μ) :
    AEStronglyMeasurable (fun ξ ↦ WithLp.toLp 2 (f ξ)) μ :=
  (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
    (aestronglyMeasurable_iff_aemeasurable.mpr
      (aemeasurable_pi_iff.mpr fun i ↦ (hf i).aemeasurable))

private lemma measurable_caratheodory_prod {X E : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace E] [SecondCountableTopology E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {F : ℝ → X → E} (hFt : ∀ x : X, Measurable (fun t : ℝ ↦ F t x))
    (hFx : ∀ t : ℝ, Continuous (F t)) :
    Measurable (fun q : ℝ × X ↦ F q.1 q.2) := by
  have hid : StronglyMeasurable (id : X → X) := continuous_id.stronglyMeasurable
  let xn := hid.approx
  have hsm : StronglyMeasurable (fun q : ℝ × X ↦ F q.1 q.2) := by
    refine stronglyMeasurable_of_tendsto atTop
      (f := fun n (q : ℝ × X) ↦ F q.1 (xn n q.2)) ?_ ?_
    · intro n
      let mR : MeasurableSpace (xn n).range := ⊤
      have : MeasurableSingletonClass (xn n).range := ⟨fun _ ↦ trivial⟩
      have : Countable (xn n).range := Finset.countable_toSet _
      have hunc : StronglyMeasurable[mR.prod inferInstance]
          (Function.uncurry fun (v : (xn n).range) (t : ℝ) ↦ F t v.val) :=
        @stronglyMeasurable_uncurry_of_countable _ _ _ mR _ _ inferInstance _ _
          fun v ↦ (hFt v.val).stronglyMeasurable
      have hpair : Measurable (fun q : ℝ × X ↦
          ((⟨xn n q.2, SimpleFunc.mem_range_self _ _⟩ : (xn n).range), q.1)) := by
        refine Measurable.prodMk ?_ measurable_fst
        intro S _
        have heq : (fun q : ℝ × X ↦ (⟨xn n q.2, SimpleFunc.mem_range_self _ _⟩ :
            (xn n).range)) ⁻¹' S =
            ⋃ v ∈ (xn n).range, ⋃ (_ : ∃ h, ⟨v, h⟩ ∈ S), Prod.snd ⁻¹' (xn n ⁻¹' {v}) := by
          ext q
          simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
          exact ⟨fun hq ↦ ⟨xn n q.2, SimpleFunc.mem_range_self _ _, ⟨_, hq⟩, rfl⟩,
            fun ⟨v, _, ⟨_, hvp⟩, hpv⟩ ↦ by subst hpv; exact hvp⟩
        rw [heq]
        exact MeasurableSet.biUnion (xn n).range.countable_toSet fun v _ ↦
          MeasurableSet.iUnion fun _ ↦ measurable_snd ((xn n).measurableSet_fiber v)
      exact hunc.comp_measurable hpair
    · rw [tendsto_pi_nhds]
      intro q
      exact ((hFx q.1).tendsto q.2).comp (hid.tendsto_approx q.2)
  exact hsm.measurable

private lemma measurable_rdL2Space_of_inner_basis {r : ℕ} (hr : 0 < r) {α : Type*}
    [MeasurableSpace α] [MeasurableSpace (RDL2Space r)] [BorelSpace (RDL2Space r)]
    [SecondCountableTopology (RDL2Space r)] {f : α → RDL2Space r}
    (hcoord : ∀ n : ℕ, Measurable (fun a ↦ ⟪f a, rdSineBasis r hr n⟫_ℝ)) :
    Measurable f := by
  let S : ℕ → α → RDL2Space r := fun N a ↦
    ∑ n ∈ Finset.range N, ⟪f a, rdSineBasis r hr n⟫_ℝ • rdSineBasis r hr n
  have hS_meas : ∀ N, Measurable (S N) := fun N ↦
    Finset.measurable_sum (Finset.range N) fun n _ ↦ (hcoord n).smul measurable_const
  have hlim : ∀ a, Tendsto (fun N ↦ S N a) atTop (𝓝 (f a)) := fun a ↦ by
    refine ((rdSineBasis r hr).hasSum_repr (f a)).tendsto_sum_nat.congr fun N ↦
      Finset.sum_congr rfl fun n _ ↦ ?_
    rw [(rdSineBasis r hr).repr_apply_apply, real_inner_comm]
  exact measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr hlim)

private lemma measurable_caratheodory_rdL2Space {r : ℕ} (hr : 0 < r) {X : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [TopologicalSpace.PseudoMetrizableSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace (RDL2Space r)] [BorelSpace (RDL2Space r)]
    {F : ℝ → X → RDL2Space r}
    (hFx : ∀ t : ℝ, Continuous (F t))
    (hcoord : ∀ (x : X) (i : Fin r) (k : ℕ), ∃ G : ℝ → ℝ → ℝ,
      Measurable (Function.uncurry G) ∧
      ∀ t : ℝ, ⟪F t x, rdSineBasis r hr (rdIndexEquiv r hr (i, k))⟫_ℝ =
        if 0 < t then ∫ ξ in Ioo (0 : ℝ) 1, G t ξ * dirichletSineMode k (proj01 ξ) else 0) :
    Measurable (fun q : ℝ × X ↦ F q.1 q.2) := by
  have : SecondCountableTopology (RDL2Space r) :=
    secondCountableTopology_of_hilbertBasis (rdSineBasis r hr)
  refine measurable_caratheodory_prod
    (fun x ↦ measurable_rdL2Space_of_inner_basis hr fun n ↦ ?_) hFx
  obtain ⟨⟨i, k⟩, rfl⟩ := (rdIndexEquiv r hr).surjective n
  obtain ⟨G, hG_m, hG_eq⟩ := hcoord x i k
  have hfun : (fun t : ℝ ↦ ⟪F t x, rdSineBasis r hr (rdIndexEquiv r hr (i, k))⟫_ℝ) =
      fun t : ℝ ↦ if 0 < t then
        ∫ ξ in Ioo (0 : ℝ) 1, G t ξ * dirichletSineMode k (proj01 ξ) else 0 := funext hG_eq
  rw [hfun]
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have hsm : StronglyMeasurable (fun q : ℝ × ℝ ↦
      G q.1 q.2 * dirichletSineMode k (proj01 q.2)) :=
    (hG_m.mul (((continuous_dirichletSineMode k).comp continuous_proj01).measurable.comp
      measurable_snd)).stronglyMeasurable
  exact hsm.integral_prod_right'.measurable

private lemma measurable_fn_of_dissipative {r : ℕ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅) (i : Fin r) :
    Measurable (fun p : ℝ × unitInterval × EuclideanSpace ℝ (Fin r) ↦
      fn i p.1 p.2.1 p.2.2) := by
  have hd := isDissipativePolyRDCoeffs_iff.mp hdiss
  have hfeq : (fun p : ℝ × unitInterval × EuclideanSpace ℝ (Fin r) ↦ fn i p.1 p.2.1 p.2.2) =
      fun p ↦ hn i p.1 p.2.1 p.2.2 + kn i p.1 p.2.1 (p.2.2.ofLp i) := by
    ext p; exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i p.1 p.2.1 p.2.2
  rw [hfeq]
  have hof : Measurable (fun v : EuclideanSpace ℝ (Fin r) ↦ v.ofLp i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) i).measurable
  exact (hd.2.2.2.2.2.2.1 i).add ((hd.2.2.2.2.2.2.2.1 i).comp
    (measurable_fst.prodMk (measurable_snd.fst.prodMk (hof.comp measurable_snd.snd))))

private lemma abs_fn_le_linear_of_dissipative_lip {r : ℕ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs fn gn L)
    {t : ℝ} (ht : 0 < t) (i : Fin r) (ξ : unitInterval) (v : EuclideanSpace ℝ (Fin r)) :
    |fn i t ξ v| ≤ (C₃ + C₄) + L * ‖v‖ := by
  have hd := isDissipativePolyRDCoeffs_iff.mp hdiss
  have hl := isGloballyLipschitzRDCoeffs_iff.mp hlip
  have hm1 : m ≠ 0 := by have := hd.2.2.2.2.1; omega
  have h0_fn : |fn i t ξ 0| ≤ C₃ + C₄ := by
    rw [hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i t ξ 0]
    have hh0 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i t ξ 0 ht
    have hk0 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i t ξ 0 ht
    simp only [norm_zero, add_zero, mul_one, zero_pow hm1, WithLp.ofLp_zero, Pi.zero_apply]
      at hh0 hk0
    exact (abs_add_le _ _).trans (add_le_add hh0 hk0)
  have hdiff : |fn i t ξ v - fn i t ξ 0| ≤ L * ‖v‖ := by
    simpa only [sub_zero] using (hl.2 i t ξ v 0 ht).1
  calc |fn i t ξ v| = |(fn i t ξ v - fn i t ξ 0) + fn i t ξ 0| := by ring_nf
    _ ≤ |fn i t ξ v - fn i t ξ 0| + |fn i t ξ 0| := abs_add_le _ _
    _ ≤ L * ‖v‖ + (C₃ + C₄) := add_le_add hdiff h0_fn
    _ = (C₃ + C₄) + L * ‖v‖ := add_comm _ _

private lemma norm_toLp_euclidean_le_sqrt_mul {r : ℕ} (v : Fin r → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ i, |v i| ≤ B) :
    ‖WithLp.toLp 2 v‖ ≤ Real.sqrt r * B := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) hB) ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
  calc ∑ i : Fin r, ‖v i‖ ^ 2
      ≤ ∑ _ : Fin r, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
    _ = (r : ℝ) * B ^ 2 := by simp

/-- Almost-everywhere coordinate evaluation formula for
`rdSineBasis r hr (rdIndexEquiv r hr (i, k))`. -/
theorem rdSineBasis_ae_eq {r : ℕ} (hr : 0 < r) (i : Fin r) (k : ℕ) :
    (rdSineBasis r hr (rdIndexEquiv r hr (i, k)) : ℝ → EuclideanSpace ℝ (Fin r)) =ᶠ[
        ae (volume.restrict (Icc (0 : ℝ) 1))]
      fun ξ ↦ WithLp.toLp 2 fun j : Fin r ↦
        if j = i then dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) else 0 := by
  let v_fun : ℝ → EuclideanSpace ℝ (Fin r) := fun ξ ↦
    WithLp.toLp 2 fun j : Fin r ↦ if j = i then dirichletSineMode k (proj01 ξ) else 0
  have hv_mem : MemLp v_fun 2 rdMeasure := by
    refine MemLp.of_bound (aestronglyMeasurable_toLp_of_coord fun j ↦ ?_) (Real.sqrt 2) ?_
    · by_cases hj : j = i
      · simp only [hj, ↓reduceIte]
        exact ((continuous_dirichletSineMode k).comp continuous_proj01).aestronglyMeasurable
      · simp only [hj, ↓reduceIte]; exact aestronglyMeasurable_const
    · refine Eventually.of_forall fun ξ ↦ ?_
      refine le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg 2) ?_
      rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt zero_le_two]
      change ∑ j : Fin r, ‖if j = i then dirichletSineMode k (proj01 ξ) else 0‖ ^ 2 ≤ 2
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
        (fun h ↦ absurd (Finset.mem_univ i) h), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        Real.norm_eq_abs]
      simpa [Real.sq_sqrt zero_le_two] using
        pow_le_pow_left₀ (abs_nonneg _) (abs_dirichletSineMode_le k (proj01 ξ)) 2
  let v₁ : RDL2Space r := hv_mem.toLp v_fun
  have hv_eq : rdSineBasis r hr (rdIndexEquiv r hr (i, k)) = v₁ := by
    apply (rdSineBasis r hr).repr.injective; ext n
    rw [(rdSineBasis r hr).repr_apply_apply, (rdSineBasis r hr).repr_apply_apply,
      rdSineBasis_apply, inner_rdEmbedL2_rdSineBasis hr,
      L2.inner_def, setIntegral_congr_set Ioo_ae_eq_Icc.symm]
    symm
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (rdEmbedL2_ae_eq r (rdSineLiftedBasis r hr n)),
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hv_mem.coeFn_toLp]
      with ξ h1 h2
    rw [h1, h2, PiLp.inner_apply]
    dsimp only [v_fun]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp [proj01, dirichletSineMode_apply, mul_comm, mul_assoc]
  rw [hv_eq]
  exact hv_mem.coeFn_toLp

/-- Inner product of any `f : RDL2Space r` with `rdSineBasis r hr (rdIndexEquiv r hr (i, k))`. -/
theorem inner_rdL2Space_rdSineBasis {r : ℕ} (hr : 0 < r)
    (f : RDL2Space r) (i : Fin r) (k : ℕ) :
    ⟪f, rdSineBasis r hr (rdIndexEquiv r hr (i, k))⟫_ℝ =
      ∫ ξ in Ioo (0 : ℝ) 1,
        ((f : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i *
          dirichletSineMode k (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) := by
  rw [L2.inner_def, setIntegral_congr_set Ioo_ae_eq_Icc.symm]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
    (rdSineBasis_ae_eq hr i k)] with ξ hξ
  rw [hξ, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
    (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp [mul_comm]

end L2BridgeHelpers

/-! ### 2. Nemytskii Drift and Multiplication–Diffusion Operators on `RDL2Space r` -/

section DriftAndDiffusion

private noncomputable def rdL2DriftFun {r : ℕ}
    (fn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (t : ℝ) (x : RDL2Space r) (ξ : ℝ) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun i : Fin r ↦ fn i t (proj01 ξ) ((x : ℝ → EuclideanSpace ℝ (Fin r)) ξ)

/-- $L^2$-realization of the Nemytskii reaction–diffusion drift `fn` on `RDL2Space r`:
for `t > 0`, maps `x : RDL2Space r` to the `Lp` equivalence class of
`ξ ↦ WithLp.toLp 2 (fun i ↦ fn i t (projIcc ξ) (x ξ))` when square-integrable, and `0`
otherwise. -/
noncomputable def rdL2Drift {r : ℕ}
    (fn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (t : ℝ) (x : RDL2Space r) : RDL2Space r := by
  classical
  exact if h : 0 < t ∧ MemLp (rdL2DriftFun fn t x) 2 rdMeasure
    then h.right.toLp (rdL2DriftFun fn t x)
    else 0

private lemma aestronglyMeasurable_rdL2DriftFun {r : ℕ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅)
    (t : ℝ) (x : RDL2Space r) :
    AEStronglyMeasurable (rdL2DriftFun fn t x) rdMeasure :=
  aestronglyMeasurable_toLp_of_coord fun i ↦
    ((measurable_fn_of_dissipative hdiss i).comp_aemeasurable
      ((measurable_const.aemeasurable).prodMk
        ((measurable_proj01.aemeasurable).prodMk
          (Lp.aestronglyMeasurable x).aemeasurable))).aestronglyMeasurable

private lemma memLp_rdL2DriftFun {r : ℕ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs fn gn L)
    {t : ℝ} (ht : 0 < t) (x : RDL2Space r) :
    MemLp (rdL2DriftFun fn t x) 2 rdMeasure := by
  have hbound : MemLp (fun ξ : ℝ ↦
      Real.sqrt r * ((C₃ + C₄) + L * ‖(x : ℝ → EuclideanSpace ℝ (Fin r)) ξ‖)) 2 rdMeasure :=
    ((memLp_const (C₃ + C₄)).add ((Lp.memLp x).norm.const_mul L)).const_mul (Real.sqrt r)
  refine hbound.mono (aestronglyMeasurable_rdL2DriftFun hdiss t x) (Eventually.of_forall fun ξ ↦ ?_)
  have hl := isGloballyLipschitzRDCoeffs_iff.mp hlip
  have hd := isDissipativePolyRDCoeffs_iff.mp hdiss
  have hB : 0 ≤ (C₃ + C₄) + L * ‖(x : ℝ → EuclideanSpace ℝ (Fin r)) ξ‖ :=
    add_nonneg (add_nonneg hd.2.2.1.le hd.2.2.2.1.le) (mul_nonneg hl.1 (norm_nonneg _))
  have h1 := norm_toLp_euclidean_le_sqrt_mul
    (fun i : Fin r ↦ fn i t (proj01 ξ) ((x : ℝ → EuclideanSpace ℝ (Fin r)) ξ)) hB
    (fun i ↦ abs_fn_le_linear_of_dissipative_lip hdiss hlip ht i _ _)
  rwa [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg r) hB)]

/-- Almost-everywhere evaluation formula for `rdL2Drift fn t x` when `0 < t`. -/
theorem rdL2Drift_ae_eq {r : ℕ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs fn gn L)
    {t : ℝ} (ht : 0 < t) (x : RDL2Space r) :
    (rdL2Drift fn t x : ℝ → EuclideanSpace ℝ (Fin r)) =ᶠ[ae (volume.restrict (Icc (0 : ℝ) 1))]
      fun ξ ↦ WithLp.toLp 2 fun i : Fin r ↦
        fn i t (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)
          ((x : ℝ → EuclideanSpace ℝ (Fin r)) ξ) := by
  have hmem := memLp_rdL2DriftFun hdiss hlip ht x
  have heq : rdL2Drift fn t x = hmem.toLp (rdL2DriftFun fn t x) := by
    simp [rdL2Drift, ht, hmem]
  rw [heq]; exact hmem.coeFn_toLp

/-- Almost-everywhere evaluation of `rdL2Drift fn t (rdEmbedL2 r x)` for `x : RDStateSpace r`
when `0 < t`. -/
theorem rdL2Drift_rdEmbedL2_ae_eq {r : ℕ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs fn gn L)
    {t : ℝ} (ht : 0 < t) (x : RDStateSpace r) :
    (rdL2Drift fn t (rdEmbedL2 r x) : ℝ → EuclideanSpace ℝ (Fin r)) =ᶠ[
        ae (volume.restrict (Icc (0 : ℝ) 1))]
      fun ξ ↦ WithLp.toLp 2 fun i : Fin r ↦
        rdNemytskiiEval fn t x i (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) := by
  filter_upwards [rdL2Drift_ae_eq hdiss hlip ht (rdEmbedL2 r x), rdEmbedL2_ae_eq r x] with ξ h1 h2
  rw [h1, h2]; ext i; simp only [rdNemytskiiEval_apply]

/-- Global Lipschitz continuity in state for `rdL2Drift fn`. -/
theorem isGloballyLipschitzInState_rdL2Drift {r : ℕ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs fn gn L) :
    IsGloballyLipschitzInState (Real.sqrt r * L) (rdL2Drift fn) := by
  have hl := isGloballyLipschitzRDCoeffs_iff.mp hlip
  refine isGloballyLipschitzInState_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg r) hl.1,
    fun t ht x y ↦ ?_⟩
  have hx := memLp_rdL2DriftFun hdiss hlip ht x
  have hy := memLp_rdL2DriftFun hdiss hlip ht y
  have hsub : rdL2Drift fn t x - rdL2Drift fn t y =
      (hx.sub hy).toLp (rdL2DriftFun fn t x - rdL2DriftFun fn t y) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (rdL2Drift fn t x) (rdL2Drift fn t y),
      rdL2Drift_ae_eq hdiss hlip ht x, rdL2Drift_ae_eq hdiss hlip ht y,
      (hx.sub hy).coeFn_toLp] with ξ h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4]; rfl
  rw [hsub]
  have hxy : MemLp (fun ξ ↦ (Real.sqrt r * L) *
      ‖(x : ℝ → EuclideanSpace ℝ (Fin r)) ξ - (y : ℝ → EuclideanSpace ℝ (Fin r)) ξ‖)
      2 rdMeasure :=
    (((Lp.memLp (x - y)).norm).ae_eq (by
      filter_upwards [Lp.coeFn_sub x y] with ξ hξ; rw [hξ, Pi.sub_apply])).const_mul _
  have hle := norm_toLp_le_of_ae_le_abs (hx.sub hy) hxy (Eventually.of_forall fun ξ ↦ by
    have hnn : 0 ≤ L * ‖(x : ℝ → EuclideanSpace ℝ (Fin r)) ξ -
        (y : ℝ → EuclideanSpace ℝ (Fin r)) ξ‖ := mul_nonneg hl.1 (norm_nonneg _)
    have hpt : ‖rdL2DriftFun fn t x ξ - rdL2DriftFun fn t y ξ‖ ≤
        Real.sqrt r * (L * ‖(x : ℝ → EuclideanSpace ℝ (Fin r)) ξ -
          (y : ℝ → EuclideanSpace ℝ (Fin r)) ξ‖) := by
      have heq : rdL2DriftFun fn t x ξ - rdL2DriftFun fn t y ξ =
          WithLp.toLp 2 fun i : Fin r ↦
            fn i t (proj01 ξ) ((x : ℝ → EuclideanSpace ℝ (Fin r)) ξ) -
              fn i t (proj01 ξ) ((y : ℝ → EuclideanSpace ℝ (Fin r)) ξ) := by
        ext i; simp [rdL2DriftFun]
      rw [heq]
      exact norm_toLp_euclidean_le_sqrt_mul _ hnn fun i ↦ (hl.2 i t (proj01 ξ) _ _ ht).1
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg r) hl.1) (norm_nonneg _))]
    exact hpt.trans_eq (by ring))
  exact hle.trans_eq (norm_toLp_const_mul_norm_sub (mul_nonneg (Real.sqrt_nonneg r) hl.1) x y hxy)

/-- Linear growth in state for `rdL2Drift fn` with explicit constant
`√r * (C₃ + C₄ + L) + 1`. -/
theorem hasLinearGrowth_rdL2Drift {r : ℕ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs fn gn L) :
    ∃ M_b > 0, HasLinearGrowth M_b (rdL2Drift fn) := by
  have hd := isDissipativePolyRDCoeffs_iff.mp hdiss
  have hl := isGloballyLipschitzRDCoeffs_iff.mp hlip
  let M_b : ℝ := Real.sqrt r * (C₃ + C₄ + L) + 1
  have hMb_pos : 0 < M_b := add_pos_of_nonneg_of_pos
    (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (add_nonneg hd.2.2.1.le hd.2.2.2.1.le) hl.1))
    zero_lt_one
  refine ⟨M_b, hMb_pos, hasLinearGrowth_iff.mpr ⟨hMb_pos, fun t ht x ↦ ?_⟩⟩
  have h0_bound : ‖rdL2Drift fn t 0‖ ≤ Real.sqrt r * (C₃ + C₄) := by
    have h0mem := memLp_rdL2DriftFun hdiss hlip ht 0
    have heq : rdL2Drift fn t 0 = h0mem.toLp (rdL2DriftFun fn t 0) := by
      simp [rdL2Drift, ht, h0mem]
    rw [heq]
    refine norm_toLp_le_of_bound (mul_nonneg (Real.sqrt_nonneg r)
      (add_nonneg hd.2.2.1.le hd.2.2.2.1.le)) h0mem ?_
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin r)) 2 rdMeasure] with ξ hξ0
    refine norm_toLp_euclidean_le_sqrt_mul _ (add_nonneg hd.2.2.1.le hd.2.2.2.1.le) fun i ↦ ?_
    rw [hξ0, Pi.zero_apply]
    simpa using abs_fn_le_linear_of_dissipative_lip hdiss hlip ht i (proj01 ξ) 0
  have hlip_x := (isGloballyLipschitzInState_iff.mp
    (isGloballyLipschitzInState_rdL2Drift hdiss hlip)).2 t ht x 0
  rw [sub_zero] at hlip_x
  have htri : ‖rdL2Drift fn t x‖ ≤ ‖rdL2Drift fn t x - rdL2Drift fn t 0‖ + ‖rdL2Drift fn t 0‖ :=
    norm_le_norm_sub_add _ _
  have hsum_le : Real.sqrt r * L * ‖x‖ + Real.sqrt r * (C₃ + C₄) ≤ M_b * (1 + ‖x‖) := by
    have h1 : Real.sqrt r * L * ‖x‖ ≤ M_b * ‖x‖ :=
      mul_le_mul_of_nonneg_right
        (by dsimp [M_b]; nlinarith [Real.sqrt_nonneg r, hd.2.2.1, hd.2.2.2.1]) (norm_nonneg x)
    have h2 : Real.sqrt r * (C₃ + C₄) ≤ M_b := by dsimp [M_b]; nlinarith [Real.sqrt_nonneg r, hl.1]
    linarith [show M_b * (1 + ‖x‖) = M_b + M_b * ‖x‖ by ring]
  exact (htri.trans (add_le_add hlip_x h0_bound)).trans hsum_le

/-- Joint measurability of `(t, x) ↦ rdL2Drift fn t x` on `ℝ × RDL2Space r`. -/
theorem measurable_uncurry_rdL2Drift {r : ℕ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs fn gn L)
    [MeasurableSpace (RDL2Space r)] [BorelSpace (RDL2Space r)] :
    Measurable (Function.uncurry (rdL2Drift fn)) := by
  have hd := isDissipativePolyRDCoeffs_iff.mp hdiss
  have hr : 0 < r := hd.1
  have : SecondCountableTopology (RDL2Space r) :=
    secondCountableTopology_of_hilbertBasis (rdSineBasis r hr)
  refine measurable_caratheodory_rdL2Space hr (F := rdL2Drift fn) (fun t ↦ ?_) (fun x i k ↦ ?_)
  · by_cases ht : 0 < t
    · rw [Metric.continuous_iff]; intro x ε hε
      let K : ℝ := Real.sqrt r * L + 1
      have hK : 0 < K := add_pos_of_nonneg_of_pos
        (mul_nonneg (Real.sqrt_nonneg r) (isGloballyLipschitzRDCoeffs_iff.mp hlip).1) zero_lt_one
      refine ⟨ε / K, div_pos hε hK, fun y hy ↦ ?_⟩
      rw [dist_eq_norm] at hy ⊢
      have hlip_b := (isGloballyLipschitzInState_iff.mp
        (isGloballyLipschitzInState_rdL2Drift hdiss hlip)).2 t ht y x
      have hK_le : Real.sqrt r * L * ‖y - x‖ ≤ K * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _)
      exact (hlip_b.trans hK_le).trans_lt
        ((mul_lt_mul_of_pos_left hy hK).trans_eq (by field_simp [hK.ne']))
    · have h0 : rdL2Drift fn t = 0 := by ext x; simp [rdL2Drift, ht]
      rw [h0]; exact continuous_const
  · let x_mk := (Lp.memLp x).aestronglyMeasurable.mk (x : ℝ → EuclideanSpace ℝ (Fin r))
    have hx_m : Measurable x_mk :=
      (Lp.memLp x).aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hx_ae : (x : ℝ → EuclideanSpace ℝ (Fin r)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] x_mk :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        (Lp.memLp x).aestronglyMeasurable.ae_eq_mk
    refine ⟨fun t ξ ↦ fn i t (proj01 ξ) (x_mk ξ), (measurable_fn_of_dissipative hdiss i).comp
      (measurable_fst.prodMk ((measurable_proj01.comp measurable_snd).prodMk
        (hx_m.comp measurable_snd))), fun t ↦ ?_⟩
    by_cases ht : 0 < t
    · simp only [ht, ↓reduceIte, inner_rdL2Space_rdSineBasis hr]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        (rdL2Drift_ae_eq hdiss hlip ht x), hx_ae] with ξ hξ hxξ
      rw [hξ, WithLp.ofLp_toLp, hxξ]; rfl
    · simp [rdL2Drift, ht]

private noncomputable def rdL2MulCoeff {r : ℕ}
    (gn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (invFlag : Bool) (t : ℝ) (x : RDL2Space r) (ξ : ℝ) (i : Fin r) : ℝ :=
  if invFlag then (gn i t (proj01 ξ) ((x : ℝ → EuclideanSpace ℝ (Fin r)) ξ))⁻¹
  else gn i t (proj01 ξ) ((x : ℝ → EuclideanSpace ℝ (Fin r)) ξ)

private def rdL2MulCond {r : ℕ}
    (gn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (invFlag : Bool) (t : ℝ) (x : RDL2Space r) : Prop :=
  0 < t ∧ ∃ C : ℝ, 0 ≤ C ∧
    (∀ i : Fin r, AEStronglyMeasurable (fun ξ ↦ rdL2MulCoeff gn invFlag t x ξ i) rdMeasure) ∧
    (∀ᵐ ξ ∂rdMeasure, ∀ i : Fin r, |rdL2MulCoeff gn invFlag t x ξ i| ≤ C)

private noncomputable def rdL2MulOpAux {r : ℕ}
    (gn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (invFlag : Bool) (t : ℝ) (x : RDL2Space r) (h : rdL2MulCond gn invFlag t x) :
    RDL2Space r →L[ℝ] RDL2Space r :=
  let coeff := rdL2MulCoeff gn invFlag t x
  let fn (v : RDL2Space r) (ξ : ℝ) : EuclideanSpace ℝ (Fin r) :=
    WithLp.toLp 2 fun i : Fin r ↦ coeff ξ i * ((v : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i
  let C := Classical.choose h.right
  let hC := Classical.choose_spec h.right
  let mem (v : RDL2Space r) : MemLp (fn v) 2 rdMeasure := by
    have hsm : AEStronglyMeasurable (fn v) rdMeasure :=
      aestronglyMeasurable_toLp_of_coord fun i ↦ (hC.2.1 i).mul
        (((PiLp.continuous_apply 2 _ i).comp continuous_id).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable v))
    refine ((Lp.memLp v).norm.const_mul C).mono hsm ?_
    filter_upwards [hC.2.2] with ξ hξ
    rw [Real.norm_of_nonneg (mul_nonneg hC.1 (norm_nonneg _))]
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC.1 (norm_nonneg _)) ?_
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hξ i) 2) le_rfl (sq_nonneg _) (sq_nonneg C)
  LinearMap.mkContinuous
    { toFun := fun v ↦ (mem v).toLp (fn v)
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [(mem (u + v)).coeFn_toLp,
          Lp.coeFn_add ((mem u).toLp _) ((mem v).toLp _),
          (mem u).coeFn_toLp, (mem v).coeFn_toLp, Lp.coeFn_add u v] with
          ξ huv hadd hu hv hsum
        rw [huv, hadd, Pi.add_apply, hu, hv]
        ext i; simp only [fn, WithLp.ofLp_add, Pi.add_apply, hsum]; ring
      map_smul' := fun c v ↦ Lp.ext <| by
        filter_upwards [(mem (c • v)).coeFn_toLp,
          Lp.coeFn_smul c ((mem v).toLp _), (mem v).coeFn_toLp,
          Lp.coeFn_smul c v] with ξ hcv hsmul hv hc
        rw [hcv, RingHom.id_apply, hsmul, Pi.smul_apply, hv]
        ext i; simp only [fn, WithLp.ofLp_smul, Pi.smul_apply, hc, smul_eq_mul]; ring }
    C (fun v ↦ by
      have hmv : MemLp (fun ξ ↦ C * ‖(v : ℝ → EuclideanSpace ℝ (Fin r)) ξ‖) 2 rdMeasure :=
        (Lp.memLp v).norm.const_mul C
      refine (norm_toLp_le_of_ae_le_abs (mem v) hmv ?_).trans_eq ?_
      · filter_upwards [hC.2.2] with ξ hξ
        rw [abs_of_nonneg (mul_nonneg hC.1 (norm_nonneg _))]
        refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC.1 (norm_nonneg _)) ?_
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, mul_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hξ i) 2) le_rfl
          (sq_nonneg _) (sq_nonneg C)
      · have hnv := (Lp.memLp v).norm
        have hsmul : hmv.toLp _ = C • (hnv.toLp fun ξ ↦
            ‖(v : ℝ → EuclideanSpace ℝ (Fin r)) ξ‖) := Lp.ext <| by
          filter_upwards [hmv.coeFn_toLp, Lp.coeFn_smul C (hnv.toLp _),
            hnv.coeFn_toLp] with ξ h1 h2 h3
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        rw [hsmul, norm_smul, Real.norm_of_nonneg hC.1, Lp.norm_toLp, Lp.norm_def, eLpNorm_norm]
        exact Lp.aestronglyMeasurable v)

private noncomputable def rdL2MulOp {r : ℕ}
    (gn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (invFlag : Bool) (t : ℝ) (x : RDL2Space r) : RDL2Space r →L[ℝ] RDL2Space r := by
  classical
  exact if h : rdL2MulCond gn invFlag t x then rdL2MulOpAux gn invFlag t x h else 0

private lemma rdL2MulOp_eq_zero_of_nonpos {r : ℕ}
    (gn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (invFlag : Bool) {t : ℝ} (ht : ¬ 0 < t) (x : RDL2Space r) :
    rdL2MulOp gn invFlag t x = 0 := by
  classical
  have hfalse : ¬ rdL2MulCond gn invFlag t x := fun h ↦ ht h.1
  dsimp only [rdL2MulOp]
  exact dite_eq_right hfalse

private lemma rdL2MulOp_ae_eq {r : ℕ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅)
    (invFlag : Bool) {C : ℝ} (hC0 : 0 ≤ C)
    (hbd : ∀ i t ξ v, 0 < t → (if invFlag then |(gn i t ξ v)⁻¹| else |gn i t ξ v|) ≤ C)
    {t : ℝ} (ht : 0 < t) (x v : RDL2Space r) :
    (rdL2MulOp gn invFlag t x v : ℝ → EuclideanSpace ℝ (Fin r)) =ᶠ[ae rdMeasure]
      fun ξ ↦ WithLp.toLp 2 fun i : Fin r ↦
        (if invFlag then (gn i t (proj01 ξ) ((x : ℝ → EuclideanSpace ℝ (Fin r)) ξ))⁻¹
          else gn i t (proj01 ξ) ((x : ℝ → EuclideanSpace ℝ (Fin r)) ξ)) *
          ((v : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i := by
  classical
  have hd := isDissipativePolyRDCoeffs_iff.mp hdiss
  have hmeas : ∀ i : Fin r, AEStronglyMeasurable
      (fun ξ ↦ rdL2MulCoeff gn invFlag t x ξ i) rdMeasure := fun i ↦ by
    have hg_m : AEStronglyMeasurable
        (fun ξ ↦ gn i t (proj01 ξ) ((x : ℝ → EuclideanSpace ℝ (Fin r)) ξ)) rdMeasure :=
      ((hd.2.2.2.2.2.2.2.2.1 i).comp_aemeasurable
        ((measurable_const.aemeasurable).prodMk
          ((measurable_proj01.aemeasurable).prodMk
            (Lp.aestronglyMeasurable x).aemeasurable))).aestronglyMeasurable
    cases invFlag
    · change AEStronglyMeasurable (fun ξ ↦ gn i t (proj01 ξ) ((x : ℝ → EuclideanSpace ℝ (Fin r)) ξ))
        rdMeasure
      exact hg_m
    · change AEStronglyMeasurable
        (fun ξ ↦ (gn i t (proj01 ξ) ((x : ℝ → EuclideanSpace ℝ (Fin r)) ξ))⁻¹) rdMeasure
      exact hg_m.aemeasurable.inv.aestronglyMeasurable
  have hcond : rdL2MulCond gn invFlag t x :=
    ⟨ht, C, hC0, hmeas, Eventually.of_forall fun ξ i ↦ by
      cases invFlag <;> simpa [rdL2MulCoeff] using hbd i t (proj01 ξ) _ ht⟩
  have h_op : rdL2MulOp gn invFlag t x = rdL2MulOpAux gn invFlag t x hcond := by
    dsimp only [rdL2MulOp]; exact dite_eq_left hcond
  rw [h_op]
  dsimp only [rdL2MulOpAux, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (MemLp.coeFn_toLp _).trans (Eventually.of_forall fun ξ ↦ by simp [rdL2MulCoeff])

private lemma norm_rdL2MulOp_le {r : ℕ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅)
    (invFlag : Bool) {C : ℝ} (hC0 : 0 ≤ C)
    (hbd : ∀ i t ξ v, 0 < t → (if invFlag then |(gn i t ξ v)⁻¹| else |gn i t ξ v|) ≤ C)
    {t : ℝ} (ht : 0 < t) (x : RDL2Space r) :
    ‖rdL2MulOp gn invFlag t x‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun v ↦ ?_
  have hmv : MemLp (fun ξ ↦ C * ‖(v : ℝ → EuclideanSpace ℝ (Fin r)) ξ‖) 2 rdMeasure :=
    (Lp.memLp v).norm.const_mul C
  have hle : ‖rdL2MulOp gn invFlag t x v‖ ≤ ‖hmv.toLp _‖ := by
    rw [Lp.norm_def, Lp.norm_toLp]
    refine ENNReal.toReal_mono hmv.eLpNorm_lt_top.ne
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable (rdL2MulOp gn invFlag t x v)) ?_)
    filter_upwards [rdL2MulOp_ae_eq hdiss invFlag hC0 hbd ht x v] with ξ hξ
    rw [hξ, Real.norm_of_nonneg (mul_nonneg hC0 (norm_nonneg _))]
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC0 (norm_nonneg _)) ?_
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
      (by cases invFlag <;> simpa using hbd i t (proj01 ξ) _ ht) 2)
      le_rfl (sq_nonneg _) (sq_nonneg C)
  refine hle.trans_eq ?_
  have hnv := (Lp.memLp v).norm
  have hsmul : hmv.toLp _ = C • (hnv.toLp fun ξ ↦ ‖(v : ℝ → EuclideanSpace ℝ (Fin r)) ξ‖) :=
    Lp.ext <| by
      filter_upwards [hmv.coeFn_toLp, Lp.coeFn_smul C (hnv.toLp _), hnv.coeFn_toLp]
        with ξ h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
  rw [hsmul, norm_smul, Real.norm_of_nonneg hC0, Lp.norm_toLp, Lp.norm_def,
    eLpNorm_norm _ (Lp.aestronglyMeasurable v)]

/-- $L^2$-valued multiplication–diffusion operator
`rdL2Diffusion gn t x : RDStateSpace r →L[ℝ] RDL2Space r`:
for `t > 0`, maps `u : RDStateSpace r` to the `Lp` equivalence class of
`ξ ↦ WithLp.toLp 2 (fun i ↦ gn i t (projIcc ξ) (x ξ) * u_i (projIcc ξ))` when `gn` is measurable
and bounded, and `0` otherwise. -/
noncomputable def rdL2Diffusion {r : ℕ}
    (gn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    (t : ℝ) (x : RDL2Space r) : RDStateSpace r →L[ℝ] RDL2Space r :=
  (rdL2MulOp gn false t x).comp (rdEmbedL2 r)

/-- Almost-everywhere evaluation formula for `rdL2Diffusion gn t x u` when `0 < t`. -/
theorem rdL2Diffusion_ae_eq {r : ℕ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅)
    {t : ℝ} (ht : 0 < t) (x : RDL2Space r) (u : RDStateSpace r) :
    (rdL2Diffusion gn t x u : ℝ → EuclideanSpace ℝ (Fin r)) =ᶠ[
        ae (volume.restrict (Icc (0 : ℝ) 1))]
      fun ξ ↦ WithLp.toLp 2 fun i : Fin r ↦
        gn i t (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)
          ((x : ℝ → EuclideanSpace ℝ (Fin r)) ξ) *
          u.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one ξ) := by
  have hd := isDissipativePolyRDCoeffs_iff.mp hdiss
  filter_upwards [rdL2MulOp_ae_eq hdiss false hd.2.1.le
    (fun i t ξ v ht ↦ by simpa using hd.2.2.2.2.2.2.2.2.2.2.2.2.1 i t ξ v ht) ht x (rdEmbedL2 r u),
    rdEmbedL2_ae_eq r u] with ξ h1 h2
  change ((rdL2MulOp gn false t x (rdEmbedL2 r u) : ℝ → EuclideanSpace ℝ (Fin r)) ξ) = _
  rw [h1, h2]; ext i; simp [proj01]

/-- Vanishing of `rdL2Diffusion gn t x` for nonpositive times `¬ 0 < t`. -/
theorem rdL2Diffusion_of_nonpos {r : ℕ}
    (gn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ)
    {t : ℝ} (ht : ¬ 0 < t) (x : RDL2Space r) :
    rdL2Diffusion gn t x = 0 := by
  ext u; simp [rdL2Diffusion, rdL2MulOp_eq_zero_of_nonpos gn false ht x]

/-- Linear growth of `rdL2Diffusion gn` with constant `C₂ + 1`. -/
theorem hasLinearGrowth_rdL2Diffusion {r : ℕ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅) :
    HasLinearGrowth (C₂ + 1) (rdL2Diffusion gn) := by
  have hd := isDissipativePolyRDCoeffs_iff.mp hdiss
  refine hasLinearGrowth_iff.mpr ⟨by linarith [hd.2.1], fun t ht x ↦ ?_⟩
  have hop1 := norm_rdL2MulOp_le hdiss false hd.2.1.le
    (fun i t ξ v ht ↦ by simpa using hd.2.2.2.2.2.2.2.2.2.2.2.2.1 i t ξ v ht) ht x
  have hop : ‖rdL2Diffusion gn t x‖ ≤ C₂ :=
    ((rdL2MulOp gn false t x).opNorm_comp_le (rdEmbedL2 r)).trans
      ((mul_le_mul hop1 (norm_rdEmbedL2_le r) (norm_nonneg (rdEmbedL2 r)) hd.2.1.le).trans_eq
        (mul_one C₂))
  calc ‖rdL2Diffusion gn t x‖ ≤ C₂ := hop
    _ ≤ C₂ + 1 := le_add_of_nonneg_right zero_le_one
    _ ≤ (C₂ + 1) * (1 + ‖x‖) := le_mul_of_one_le_right (by linarith [hd.2.1])
        (le_add_of_nonneg_right (norm_nonneg x))

/-- Global Lipschitz continuity in state for `rdL2Diffusion gn` with constant `√r * L`. -/
theorem isGloballyLipschitzInState_rdL2Diffusion {r : ℕ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs fn gn L) :
    IsGloballyLipschitzInState (Real.sqrt r * L) (rdL2Diffusion gn) := by
  have hd := isDissipativePolyRDCoeffs_iff.mp hdiss
  have hl := isGloballyLipschitzRDCoeffs_iff.mp hlip
  have h1_le_sqrt : 1 ≤ Real.sqrt r := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hd.1
    simpa using Real.sqrt_le_sqrt this
  refine isGloballyLipschitzInState_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg r) hl.1,
    fun t ht x y ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg r) hl.1) (norm_nonneg _)) fun u ↦ ?_
  have hxy : MemLp (fun ξ ↦ (L * ‖u‖) *
      ‖(x : ℝ → EuclideanSpace ℝ (Fin r)) ξ - (y : ℝ → EuclideanSpace ℝ (Fin r)) ξ‖)
      2 rdMeasure :=
    (((Lp.memLp (x - y)).norm).ae_eq (by
      filter_upwards [Lp.coeFn_sub x y] with ξ hξ; rw [hξ, Pi.sub_apply])).const_mul _
  have hle : ‖(rdL2Diffusion gn t x - rdL2Diffusion gn t y) u‖ ≤ ‖hxy.toLp _‖ := by
    rw [Lp.norm_def, Lp.norm_toLp]
    refine ENNReal.toReal_mono hxy.eLpNorm_lt_top.ne
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [Lp.coeFn_sub (rdL2Diffusion gn t x u) (rdL2Diffusion gn t y u),
      rdL2Diffusion_ae_eq hdiss ht x u, rdL2Diffusion_ae_eq hdiss ht y u] with ξ hsub h1 h2
    change ‖((rdL2Diffusion gn t x u - rdL2Diffusion gn t y u : RDL2Space r) :
        ℝ → EuclideanSpace ℝ (Fin r)) ξ‖ ≤ _
    rw [hsub, Pi.sub_apply, h1, h2, Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg hl.1 (norm_nonneg u)) (norm_nonneg _))]
    refine le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (mul_nonneg hl.1 (norm_nonneg u)) (norm_nonneg _)) ?_
    have heq : (WithLp.toLp 2 fun i : Fin r ↦
          gn i t (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)
            ((x : ℝ → EuclideanSpace ℝ (Fin r)) ξ) *
            u.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)) -
        (WithLp.toLp 2 fun i : Fin r ↦
          gn i t (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)
            ((y : ℝ → EuclideanSpace ℝ (Fin r)) ξ) *
            u.ofLp i (Set.projIcc (0 : ℝ) 1 zero_le_one ξ)) =
        WithLp.toLp 2 fun i : Fin r ↦
          (gn i t (proj01 ξ) ((x : ℝ → EuclideanSpace ℝ (Fin r)) ξ) -
            gn i t (proj01 ξ) ((y : ℝ → EuclideanSpace ℝ (Fin r)) ξ)) * u.ofLp i (proj01 ξ) := by
      ext i; simp [proj01, sub_mul]
    dsimp only [proj01] at heq
    rw [heq, PiLp.norm_sq_eq_of_L2, mul_pow, mul_pow, PiLp.norm_sq_eq_of_L2 (x := u)]
    calc ∑ i : Fin r, ‖(WithLp.toLp 2 fun i : Fin r ↦
          (gn i t (proj01 ξ) ((x : ℝ → EuclideanSpace ℝ (Fin r)) ξ) -
            gn i t (proj01 ξ) ((y : ℝ → EuclideanSpace ℝ (Fin r)) ξ)) *
            u.ofLp i (proj01 ξ)).ofLp i‖ ^ 2
        ≤ ∑ i : Fin r, (L ^ 2 * ‖(x : ℝ → EuclideanSpace ℝ (Fin r)) ξ -
            (y : ℝ → EuclideanSpace ℝ (Fin r)) ξ‖ ^ 2) * ‖u.ofLp i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [WithLp.ofLp_toLp, Real.norm_eq_abs, abs_mul, mul_pow]
          have hg := pow_le_pow_left₀ (abs_nonneg _)
            ((hl.2 i t (proj01 ξ) ((x : ℝ → EuclideanSpace ℝ (Fin r)) ξ)
              ((y : ℝ → EuclideanSpace ℝ (Fin r)) ξ) ht).2) 2
          have hu := pow_le_pow_left₀ (abs_nonneg _) ((u.ofLp i).norm_coe_le_norm (proj01 ξ)) 2
          exact (mul_le_mul hg hu (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
      _ = (L ^ 2 * ‖(x : ℝ → EuclideanSpace ℝ (Fin r)) ξ -
            (y : ℝ → EuclideanSpace ℝ (Fin r)) ξ‖ ^ 2) * ∑ i : Fin r, ‖u.ofLp i‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = L ^ 2 * (∑ i : Fin r, ‖u.ofLp i‖ ^ 2) *
            ‖(x : ℝ → EuclideanSpace ℝ (Fin r)) ξ -
              (y : ℝ → EuclideanSpace ℝ (Fin r)) ξ‖ ^ 2 := by ring
  refine hle.trans ?_
  rw [norm_toLp_const_mul_norm_sub (mul_nonneg hl.1 (norm_nonneg u)) x y hxy]
  calc L * ‖u‖ * ‖x - y‖ = (1 * L) * ‖x - y‖ * ‖u‖ := by ring
    _ ≤ (Real.sqrt r * L) * ‖x - y‖ * ‖u‖ := by gcongr; exact hl.1

/-- Joint measurability of `(t, x) ↦ rdL2Diffusion gn t x (rdSineLiftedBasis r hr j)`
for every `j : ℕ`. -/
theorem measurable_rdL2Diffusion_apply {r : ℕ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs fn gn L)
    [MeasurableSpace (RDL2Space r)] [BorelSpace (RDL2Space r)] (j : ℕ) :
    Measurable (fun q : ℝ × RDL2Space r ↦
      rdL2Diffusion gn q.1 q.2
        (rdSineLiftedBasis r (isDissipativePolyRDCoeffs_iff.mp hdiss).1 j)) := by
  have hd := isDissipativePolyRDCoeffs_iff.mp hdiss
  have hr : 0 < r := hd.1
  let u := rdSineLiftedBasis r hr j
  have : SecondCountableTopology (RDL2Space r) :=
    secondCountableTopology_of_hilbertBasis (rdSineBasis r hr)
  refine measurable_caratheodory_rdL2Space hr (F := fun t x ↦ rdL2Diffusion gn t x u)
    (fun t ↦ ?_) (fun x i k ↦ ?_)
  · by_cases ht : 0 < t
    · rw [Metric.continuous_iff]; intro x ε hε
      let K : ℝ := Real.sqrt r * L * ‖u‖ + 1
      have hK : 0 < K := add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg r)
          (isGloballyLipschitzRDCoeffs_iff.mp hlip).1) (norm_nonneg u)) zero_lt_one
      refine ⟨ε / K, div_pos hε hK, fun y hy ↦ ?_⟩
      rw [dist_eq_norm] at hy ⊢
      have h1 := ((rdL2Diffusion gn t y - rdL2Diffusion gn t x).le_opNorm u)
      have h2 := (isGloballyLipschitzInState_iff.mp
        (isGloballyLipschitzInState_rdL2Diffusion hdiss hlip)).2 t ht y x
      have hK_le : Real.sqrt r * L * ‖y - x‖ * ‖u‖ ≤ K * ‖y - x‖ := by
        calc Real.sqrt r * L * ‖y - x‖ * ‖u‖
            = (Real.sqrt r * L * ‖u‖) * ‖y - x‖ := by ring
          _ ≤ K * ‖y - x‖ := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _)
      exact ((h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg u))).trans hK_le).trans_lt
        ((mul_lt_mul_of_pos_left hy hK).trans_eq (by field_simp [hK.ne']))
    · have h0 : (fun x : RDL2Space r ↦ rdL2Diffusion gn t x u) = 0 := by
        funext x
        simp only [rdL2Diffusion, ContinuousLinearMap.comp_apply,
          rdL2MulOp_eq_zero_of_nonpos gn false ht x, zero_apply, Pi.zero_apply]
      rw [h0]; exact continuous_const
  · let x_mk := (Lp.memLp x).aestronglyMeasurable.mk (x : ℝ → EuclideanSpace ℝ (Fin r))
    have hx_m : Measurable x_mk :=
      (Lp.memLp x).aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hx_ae : (x : ℝ → EuclideanSpace ℝ (Fin r)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] x_mk :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        (Lp.memLp x).aestronglyMeasurable.ae_eq_mk
    refine ⟨fun t ξ ↦ gn i t (proj01 ξ) (x_mk ξ) * u.ofLp i (proj01 ξ),
      ((hd.2.2.2.2.2.2.2.2.1 i).comp (measurable_fst.prodMk
        ((measurable_proj01.comp measurable_snd).prodMk (hx_m.comp measurable_snd)))).mul
        (((u.ofLp i).continuous.comp continuous_proj01).measurable.comp measurable_snd),
      fun t ↦ ?_⟩
    by_cases ht : 0 < t
    · simp only [ht, ↓reduceIte, inner_rdL2Space_rdSineBasis hr]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        (rdL2Diffusion_ae_eq hdiss ht x u), hx_ae] with ξ hξ hxξ
      rw [hξ, WithLp.ofLp_toLp, hxξ]; rfl
    · simp only [ht, ↓reduceIte, rdL2Diffusion, ContinuousLinearMap.comp_apply,
        rdL2MulOp_eq_zero_of_nonpos gn false ht x, zero_apply, inner_zero_left]

/-- Basis symmetry of `rdL2Diffusion gn t x` on `(rdSineBasis r hr, rdSineLiftedBasis r hr)`
for all `t > 0` and `x : RDL2Space r`. -/
theorem isSymmetricOnBasis_rdL2Diffusion {r : ℕ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅) :
    ∀ t > 0, ∀ x : RDL2Space r,
      IsSymmetricOnBasis (rdSineBasis r (isDissipativePolyRDCoeffs_iff.mp hdiss).1)
        (rdSineLiftedBasis r (isDissipativePolyRDCoeffs_iff.mp hdiss).1)
        (rdL2Diffusion gn t x) := by
  have hr : 0 < r := (isDissipativePolyRDCoeffs_iff.mp hdiss).1
  intro t ht x
  rw [isSymmetricOnBasis_iff]
  intro j k
  rw [rdSineBasis_apply, rdSineBasis_apply, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [rdL2Diffusion_ae_eq hdiss ht x (rdSineLiftedBasis r hr j),
    rdL2Diffusion_ae_eq hdiss ht x (rdSineLiftedBasis r hr k),
    rdEmbedL2_ae_eq r (rdSineLiftedBasis r hr j),
    rdEmbedL2_ae_eq r (rdSineLiftedBasis r hr k)] with ξ hDj hDk hEj hEk
  rw [hDj, hDk, hEj, hEk, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Uniform bounded measurable right-invertibility of `rdL2Diffusion gn` relative to `rdEmbedL2 r`
under a uniform positive lower bound `c₁ ≤ |gn i t ξ σ|`. -/
theorem isRightInvertibleDiffusion_rdL2Diffusion {r : ℕ}
    {fn gn hn : Fin r → ℝ → unitInterval → EuclideanSpace ℝ (Fin r) → ℝ}
    {kn : Fin r → ℝ → unitInterval → ℝ → ℝ} {C₂ C₃ C₄ : ℝ} {m : ℕ} {C₅ L : ℝ}
    (hdiss : IsDissipativePolyRDCoeffs fn gn hn kn C₂ C₃ C₄ m C₅)
    (hlip : IsGloballyLipschitzRDCoeffs fn gn L)
    [MeasurableSpace (RDL2Space r)] [BorelSpace (RDL2Space r)]
    {c₁ ε : ℝ} (hc₁ : 0 < c₁) (hgn_lb : ∀ i t ξ v, 0 < t → c₁ ≤ |gn i t ξ v|)
    (hε : 0 < ε) :
    IsRightInvertibleDiffusion (rdEmbedL2 r) (rdL2Diffusion gn) (c₁⁻¹ + ε) := by
  have hd := isDissipativePolyRDCoeffs_iff.mp hdiss
  have hl := isGloballyLipschitzRDCoeffs_iff.mp hlip
  have hr : 0 < r := hd.1
  have : SecondCountableTopology (RDL2Space r) :=
    secondCountableTopology_of_hilbertBasis (rdSineBasis r hr)
  have hinv_bd : ∀ i t ξ v, 0 < t → |(gn i t ξ v)⁻¹| ≤ c₁⁻¹ := fun i t ξ v ht ↦ by
    rw [abs_inv]; exact inv_anti₀ hc₁ (hgn_lb i t ξ v ht)
  let σ_inv : ℝ → RDL2Space r → (RDL2Space r →L[ℝ] RDL2Space r) := fun t x ↦ rdL2MulOp gn true t x
  have hσ_op : ∀ t > 0, ∀ x : RDL2Space r, ‖σ_inv t x‖ ≤ c₁⁻¹ := fun t ht x ↦
    norm_rdL2MulOp_le hdiss true (inv_nonneg.mpr hc₁.le)
      (fun i t ξ v ht ↦ by simpa using hinv_bd i t ξ v ht) ht x
  refine isRightInvertibleDiffusion_iff.mpr
    ⟨by positivity, c₁⁻¹, σ_inv, inv_pos.mpr hc₁, by linarith, ?_, fun t ht x ↦ ?_⟩
  · have hmeas_prod : Measurable (fun q : ℝ × RDL2Space r × RDL2Space r ↦
        σ_inv q.1 q.2.1 q.2.2) := by
      refine measurable_caratheodory_rdL2Space hr (F := fun t (p : RDL2Space r × RDL2Space r) ↦
          σ_inv t p.1 p.2) (fun t ↦ ?_) (fun ⟨x, v⟩ i k ↦ ?_)
      · by_cases ht : 0 < t
        · rw [continuous_iff_continuousAt]; intro ⟨x, v⟩; rw [Metric.continuousAt_iff]; intro δ hδ
          let v_mk := (Lp.aestronglyMeasurable v).mk v
          have hv_mk_m : Measurable v_mk :=
            (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
          have hv_mk_ae : (v : ℝ → EuclideanSpace ℝ (Fin r)) =ᵐ[rdMeasure] v_mk :=
            (Lp.aestronglyMeasurable v).ae_eq_mk
          let vM_fun : ℕ → ℝ → EuclideanSpace ℝ (Fin r) := fun M ξ ↦
            if ‖v_mk ξ‖ ≤ (M : ℝ) then v_mk ξ else 0
          have hvM_mem : ∀ M : ℕ, MemLp (vM_fun M) 2 rdMeasure := fun M ↦
            (Lp.memLp v).mono (Measurable.ite (measurableSet_le hv_mk_m.norm measurable_const)
              hv_mk_m measurable_const).aestronglyMeasurable (by
                filter_upwards [hv_mk_ae] with ξ hξ
                dsimp [vM_fun]; split_ifs
                · rw [hξ]
                · simpa only [norm_zero] using norm_nonneg _)
          let vM : ℕ → RDL2Space r := fun M ↦ (hvM_mem M).toLp (vM_fun M)
          have hv_tend : Tendsto (fun M : ℕ ↦ ‖v - vM M‖) atTop (𝓝 0) := by
            have hdom : Integrable (fun ξ ↦ ‖v_mk ξ‖ ^ 2) rdMeasure :=
              (Lp.memLp v).norm.integrable_sq.congr
                (by filter_upwards [hv_mk_ae] with ξ hξ; rw [hξ])
            have hsq_tend : Tendsto (fun M : ℕ ↦ ∫ ξ, ‖v_mk ξ - vM_fun M ξ‖ ^ 2 ∂rdMeasure)
                atTop (𝓝 0) := by
              rw [← integral_zero ℝ ℝ]
              refine tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖v_mk ξ‖ ^ 2)
                (fun M ↦ ((hv_mk_m.sub
                  (Measurable.ite (measurableSet_le hv_mk_m.norm measurable_const)
                  hv_mk_m measurable_const)).norm.pow_const 2).aestronglyMeasurable)
                hdom (fun M ↦ Eventually.of_forall fun ξ ↦ by
                  rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp [vM_fun]; split_ifs <;> simp)
                (Eventually.of_forall fun ξ ↦ by
                  obtain ⟨M₀, hM₀⟩ := exists_nat_ge ‖v_mk ξ‖
                  exact tendsto_atTop_of_eventually_const (i₀ := M₀) fun M hM ↦ by
                    dsimp [vM_fun]
                    have hle : ‖v_mk ξ‖ ≤ (M : ℝ) := hM₀.trans (Nat.cast_le.mpr hM)
                    simp [hle])
            have hnorm_sq : ∀ M : ℕ,
                ‖v - vM M‖ ^ 2 = ∫ ξ, ‖v_mk ξ - vM_fun M ξ‖ ^ 2 ∂rdMeasure :=
              fun M ↦ by
                rw [← real_inner_self_eq_norm_sq, L2.inner_def]
                simp_rw [real_inner_self_eq_norm_sq]
                refine integral_congr_ae ?_
                filter_upwards [Lp.coeFn_sub v (vM M), hv_mk_ae, (hvM_mem M).coeFn_toLp]
                  with ξ h1 h2 h3
                rw [h1, Pi.sub_apply, h2, h3]
            simp_rw [← hnorm_sq] at hsq_tend
            simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
              (Real.continuous_sqrt.tendsto 0).comp hsq_tend
          have hδ_pos : 0 < δ / (4 * c₁⁻¹ + 1) := by positivity
          obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hv_tend (δ / (4 * c₁⁻¹ + 1)) hδ_pos
          have hvM_diff : ‖v - vM M₀‖ < δ / (4 * c₁⁻¹ + 1) := by
            simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hM₀ M₀ le_rfl
          let C_M : ℝ := c₁⁻¹ ^ 2 * L * (M₀ : ℝ)
          have hCM_nn : 0 ≤ C_M := mul_nonneg (mul_nonneg (sq_nonneg _) hl.1) (Nat.cast_nonneg _)
          have hM₀_lip : ∀ x' : RDL2Space r,
              ‖σ_inv t x' (vM M₀) - σ_inv t x (vM M₀)‖ ≤ C_M * ‖x' - x‖ := fun x' ↦ by
            have hdiff_mem : MemLp (fun ξ ↦ C_M *
                ‖(x' : ℝ → EuclideanSpace ℝ (Fin r)) ξ -
                  (x : ℝ → EuclideanSpace ℝ (Fin r)) ξ‖) 2 rdMeasure :=
              (((Lp.memLp (x' - x)).norm).ae_eq (by
                filter_upwards [Lp.coeFn_sub x' x] with ξ hξ; rw [hξ, Pi.sub_apply])).const_mul _
            refine (le_trans (by
              rw [Lp.norm_def, Lp.norm_toLp]
              refine ENNReal.toReal_mono hdiff_mem.eLpNorm_lt_top.ne
                (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
              filter_upwards [Lp.coeFn_sub (σ_inv t x' (vM M₀)) (σ_inv t x (vM M₀)),
                rdL2MulOp_ae_eq hdiss true (inv_nonneg.mpr hc₁.le)
                  (fun i t ξ w ht ↦ by simpa using hinv_bd i t ξ w ht) ht x' (vM M₀),
                rdL2MulOp_ae_eq hdiss true (inv_nonneg.mpr hc₁.le)
                  (fun i t ξ w ht ↦ by simpa using hinv_bd i t ξ w ht) ht x (vM M₀),
                (hvM_mem M₀).coeFn_toLp] with ξ hsub h1 h2 h3
              rw [hsub, Pi.sub_apply, h1, h2,
                Real.norm_of_nonneg (mul_nonneg hCM_nn (norm_nonneg _))]
              refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hCM_nn (norm_nonneg _)) ?_
              have hpt : (WithLp.toLp 2 fun i : Fin r ↦
                  (if true then (gn i t (proj01 ξ) ((x' : ℝ → EuclideanSpace ℝ (Fin r)) ξ))⁻¹
                    else gn i t (proj01 ξ) ((x' : ℝ → EuclideanSpace ℝ (Fin r)) ξ)) *
                    ((vM M₀ : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i) -
                  (WithLp.toLp 2 fun i : Fin r ↦
                    (if true then (gn i t (proj01 ξ) ((x : ℝ → EuclideanSpace ℝ (Fin r)) ξ))⁻¹
                      else gn i t (proj01 ξ) ((x : ℝ → EuclideanSpace ℝ (Fin r)) ξ)) *
                      ((vM M₀ : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i) =
                  WithLp.toLp 2 fun i : Fin r ↦
                    ((gn i t (proj01 ξ) ((x' : ℝ → EuclideanSpace ℝ (Fin r)) ξ))⁻¹ -
                      (gn i t (proj01 ξ) ((x : ℝ → EuclideanSpace ℝ (Fin r)) ξ))⁻¹) *
                      (vM_fun M₀ ξ).ofLp i := by
                ext i; simp only [↓reduceIte, WithLp.ofLp_sub, Pi.sub_apply]
                change _ * ((vM M₀ : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i -
                    _ * ((vM M₀ : ℝ → EuclideanSpace ℝ (Fin r)) ξ).ofLp i = _
                rw [h3, sub_mul]
              rw [hpt, PiLp.norm_sq_eq_of_L2]
              have hv_sq : ∑ i : Fin r, ‖(vM_fun M₀ ξ).ofLp i‖ ^ 2 ≤ (M₀ : ℝ) ^ 2 := by
                rw [← PiLp.norm_sq_eq_of_L2]; dsimp [vM_fun]; split_ifs with hle_m
                · exact pow_le_pow_left₀ (norm_nonneg _) hle_m 2
                · simp
              have hinv_diff : ∀ i : Fin r,
                  |(gn i t (proj01 ξ) ((x' : ℝ → EuclideanSpace ℝ (Fin r)) ξ))⁻¹ -
                    (gn i t (proj01 ξ) ((x : ℝ → EuclideanSpace ℝ (Fin r)) ξ))⁻¹| ≤
                  c₁⁻¹ ^ 2 * L * ‖(x' : ℝ → EuclideanSpace ℝ (Fin r)) ξ -
                    (x : ℝ → EuclideanSpace ℝ (Fin r)) ξ‖ := fun i ↦ by
                have hne : ∀ z : EuclideanSpace ℝ (Fin r), gn i t (proj01 ξ) z ≠ 0 := fun z h0 ↦ by
                  have hlb := hgn_lb i t (proj01 ξ) z ht; rw [h0, abs_zero] at hlb; linarith
                rw [inv_sub_inv (hne _) (hne _), abs_div, abs_mul]
                have hden := mul_le_mul (hgn_lb i t (proj01 ξ) ((x' : ℝ → _) ξ) ht)
                  (hgn_lb i t (proj01 ξ) ((x : ℝ → _) ξ) ht) hc₁.le (abs_nonneg _)
                have hnum := (hl.2 i t (proj01 ξ) ((x : ℝ → _) ξ) ((x' : ℝ → _) ξ) ht).2
                rw [norm_sub_rev] at hnum
                calc |gn i t (proj01 ξ) _ - gn i t (proj01 ξ) _| /
                      (|gn i t (proj01 ξ) _| * |gn i t (proj01 ξ) _|)
                    ≤ (L * ‖(x' : ℝ → _) ξ - (x : ℝ → _) ξ‖) / (c₁ * c₁) :=
                      div_le_div₀ (mul_nonneg hl.1 (norm_nonneg _)) hnum (mul_pos hc₁ hc₁) hden
                  _ = c₁⁻¹ ^ 2 * L * ‖(x' : ℝ → _) ξ - (x : ℝ → _) ξ‖ := by
                      rw [div_eq_mul_inv, mul_inv, ← sq]; ring
              calc ∑ i : Fin r, ‖(WithLp.toLp 2 fun i ↦
                    ((gn i t (proj01 ξ) ((x' : ℝ → _) ξ))⁻¹ -
                      (gn i t (proj01 ξ) ((x : ℝ → _) ξ))⁻¹) *
                      (vM_fun M₀ ξ).ofLp i).ofLp i‖ ^ 2
                  ≤ ∑ i : Fin r, (c₁⁻¹ ^ 2 * L * ‖(x' : ℝ → _) ξ - (x : ℝ → _) ξ‖) ^ 2 *
                      ‖(vM_fun M₀ ξ).ofLp i‖ ^ 2 := by
                    refine Finset.sum_le_sum fun i _ ↦ ?_
                    rw [WithLp.ofLp_toLp, Real.norm_eq_abs, abs_mul, mul_pow]
                    exact mul_le_mul_of_nonneg_right
                      (pow_le_pow_left₀ (abs_nonneg _) (hinv_diff i) 2) (sq_nonneg _)
                _ = (c₁⁻¹ ^ 2 * L * ‖(x' : ℝ → _) ξ - (x : ℝ → _) ξ‖) ^ 2 *
                      ∑ i : Fin r, ‖(vM_fun M₀ ξ).ofLp i‖ ^ 2 := by rw [← Finset.mul_sum]
                _ ≤ (C_M * ‖(x' : ℝ → _) ξ - (x : ℝ → _) ξ‖) ^ 2 := by
                    refine (mul_le_mul_of_nonneg_left hv_sq (sq_nonneg _)).trans_eq ?_
                    dsimp [C_M]; ring)
              (norm_toLp_const_mul_norm_sub hCM_nn x' x hdiff_mem).le)
          let K := C_M + 1
          have hK_pos : 0 < K := by dsimp [K]; linarith
          let η := min (δ / (4 * c₁⁻¹ + 1)) (δ / (4 * K))
          refine ⟨η, lt_min hδ_pos (div_pos hδ (mul_pos zero_lt_four hK_pos)), fun {q} hq ↦ ?_⟩
          rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hq
          rw [dist_eq_norm, show σ_inv t q.1 q.2 - σ_inv t x v =
              σ_inv t q.1 (q.2 - v) + σ_inv t q.1 (v - vM M₀) +
                (σ_inv t q.1 (vM M₀) - σ_inv t x (vM M₀)) + σ_inv t x (vM M₀ - v) by
              simp only [map_sub]; abel]
          have hden_pos : 0 < 4 * c₁⁻¹ + 1 := add_pos_of_nonneg_of_pos
            (mul_nonneg zero_le_four (inv_nonneg.mpr hc₁.le)) zero_lt_one
          have hmul_bd : ∀ w : RDL2Space r, ‖w‖ < δ / (4 * c₁⁻¹ + 1) → c₁⁻¹ * ‖w‖ < δ / 4 :=
            fun w hw ↦ (mul_le_mul_of_nonneg_left hw.le (inv_nonneg.mpr hc₁.le)).trans_lt (by
              rw [mul_div_assoc', div_lt_div_iff₀ hden_pos zero_lt_four]
              nlinarith [inv_pos.mpr hc₁])
          have ht1 := ((σ_inv t q.1).le_opNorm (q.2 - v)).trans
            (mul_le_mul_of_nonneg_right (hσ_op t ht q.1) (norm_nonneg _))
          have ht2 := ((σ_inv t q.1).le_opNorm (v - vM M₀)).trans
            (mul_le_mul_of_nonneg_right (hσ_op t ht q.1) (norm_nonneg _))
          have ht3 := ((σ_inv t x).le_opNorm (vM M₀ - v)).trans
            ((mul_le_mul_of_nonneg_right (hσ_op t ht x) (norm_nonneg _)).trans_eq
              (by rw [norm_sub_rev]))
          have htri : ‖σ_inv t q.1 (q.2 - v) + σ_inv t q.1 (v - vM M₀) +
              (σ_inv t q.1 (vM M₀) - σ_inv t x (vM M₀)) + σ_inv t x (vM M₀ - v)‖ ≤
              ‖σ_inv t q.1 (q.2 - v)‖ + ‖σ_inv t q.1 (v - vM M₀)‖ +
              ‖σ_inv t q.1 (vM M₀) - σ_inv t x (vM M₀)‖ + ‖σ_inv t x (vM M₀ - v)‖ := by
            linarith [norm_add_le (σ_inv t q.1 (q.2 - v) + σ_inv t q.1 (v - vM M₀) +
              (σ_inv t q.1 (vM M₀) - σ_inv t x (vM M₀))) (σ_inv t x (vM M₀ - v)),
              norm_add_le (σ_inv t q.1 (q.2 - v) + σ_inv t q.1 (v - vM M₀))
                (σ_inv t q.1 (vM M₀) - σ_inv t x (vM M₀)),
              norm_add_le (σ_inv t q.1 (q.2 - v)) (σ_inv t q.1 (v - vM M₀))]
          have hb3 : ‖σ_inv t q.1 (vM M₀) - σ_inv t x (vM M₀)‖ < δ / 4 :=
            ((hM₀_lip q.1).trans (mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))).trans_lt
              ((mul_lt_mul_of_pos_left (hq.1.trans_le (min_le_right _ _)) hK_pos).trans_eq
                (by field_simp [hK_pos.ne'] : K * (δ / (4 * K)) = δ / 4))
          linarith [htri, ht1, ht2, ht3, hmul_bd (q.2 - v) (hq.2.trans_le (min_le_left _ _)),
            hmul_bd (v - vM M₀) hvM_diff, hb3]
        · have h0 : (fun q : RDL2Space r × RDL2Space r ↦ σ_inv t q.1 q.2) = 0 := by
            funext q
            simp only [σ_inv, rdL2MulOp_eq_zero_of_nonpos gn true ht q.1, zero_apply, Pi.zero_apply]
          rw [h0]; exact continuous_const
      · let x_mk := (Lp.memLp x).aestronglyMeasurable.mk (x : ℝ → EuclideanSpace ℝ (Fin r))
        let v_mk := (Lp.memLp v).aestronglyMeasurable.mk (v : ℝ → EuclideanSpace ℝ (Fin r))
        have hx_m : Measurable x_mk :=
          (Lp.memLp x).aestronglyMeasurable.stronglyMeasurable_mk.measurable
        have hv_m : Measurable v_mk :=
          (Lp.memLp v).aestronglyMeasurable.stronglyMeasurable_mk.measurable
        have hx_ae : (x : ℝ → EuclideanSpace ℝ (Fin r)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] x_mk :=
          ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
            (Lp.memLp x).aestronglyMeasurable.ae_eq_mk
        have hv_ae : (v : ℝ → EuclideanSpace ℝ (Fin r)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v_mk :=
          ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
            (Lp.memLp v).aestronglyMeasurable.ae_eq_mk
        refine ⟨fun t ξ ↦ (gn i t (proj01 ξ) (x_mk ξ))⁻¹ * (v_mk ξ).ofLp i,
          (((hd.2.2.2.2.2.2.2.2.1 i).comp (measurable_fst.prodMk
            ((measurable_proj01.comp measurable_snd).prodMk
              (hx_m.comp measurable_snd)))).inv).mul
            ((PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) i).measurable.comp
              (hv_m.comp measurable_snd)), fun t ↦ ?_⟩
        by_cases ht : 0 < t
        · simp only [ht, ↓reduceIte, inner_rdL2Space_rdSineBasis hr]
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
            (rdL2MulOp_ae_eq hdiss true (inv_nonneg.mpr hc₁.le) (fun i t ξ w ht ↦ by
              simpa using hinv_bd i t ξ w ht) ht x v), hx_ae, hv_ae] with ξ hξ hxξ hvξ
          rw [hξ, WithLp.ofLp_toLp, hxξ, hvξ]; simp [proj01]
        · simp only [ht, ↓reduceIte, σ_inv, rdL2MulOp_eq_zero_of_nonpos gn true ht x,
            zero_apply, inner_zero_left]
    exact hmeas_prod.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd))
  · refine ⟨hσ_op t ht x, ⊤, (rdL2MulOp gn false t x).toLinearMap.domRestrict ⊤, ?_, ?_, ?_⟩
    · intro u
      refine ⟨Submodule.mem_top, Lp.ext ?_⟩
      filter_upwards [rdL2MulOp_ae_eq hdiss false hd.2.1.le
        (fun i t ξ v ht ↦ by simpa using hd.2.2.2.2.2.2.2.2.2.2.2.2.1 i t ξ v ht)
        ht x (rdEmbedL2 r u),
        rdL2Diffusion_ae_eq hdiss ht x u, rdEmbedL2_ae_eq r u] with ξ h1 h2 h3
      change ((rdL2MulOp gn false t x (rdEmbedL2 r u) : ℝ → EuclideanSpace ℝ (Fin r)) ξ) = _
      rw [h1, h2, h3]; ext i; simp [proj01]
    · intro v
      refine ⟨Submodule.mem_top, Lp.ext ?_⟩
      filter_upwards [rdL2MulOp_ae_eq hdiss false hd.2.1.le
        (fun i t ξ w ht ↦ by simpa using hd.2.2.2.2.2.2.2.2.2.2.2.2.1 i t ξ w ht)
        ht x (σ_inv t x v),
        rdL2MulOp_ae_eq hdiss true (inv_nonneg.mpr hc₁.le)
        (fun i t ξ w ht ↦ by simpa using hinv_bd i t ξ w ht) ht x v] with ξ h1 h2
      change ((rdL2MulOp gn false t x (σ_inv t x v) : ℝ → EuclideanSpace ℝ (Fin r)) ξ) = _
      rw [h1, h2]; ext i; simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : gn i t (proj01 ξ) ((x : ℝ → EuclideanSpace ℝ (Fin r)) ξ) ≠ 0 := by
        intro h0
        have hlb := hgn_lb i t (proj01 ξ) ((x : ℝ → EuclideanSpace ℝ (Fin r)) ξ) ht
        rw [h0, abs_zero] at hlb; linarith
      exact mul_inv_cancel_left₀ hne _
    · intro v w
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [rdL2MulOp_ae_eq hdiss false hd.2.1.le
        (fun i t ξ z ht ↦ by simpa using hd.2.2.2.2.2.2.2.2.2.2.2.2.1 i t ξ z ht) ht x v.val,
        rdL2MulOp_ae_eq hdiss false hd.2.1.le
        (fun i t ξ z ht ↦ by simpa using hd.2.2.2.2.2.2.2.2.2.2.2.2.1 i t ξ z ht) ht x w.val]
        with ξ hv hw
      change ⟪(rdL2MulOp gn false t x v.val : ℝ → EuclideanSpace ℝ (Fin r)) ξ, _⟫_ℝ =
        ⟪_, (rdL2MulOp gn false t x w.val : ℝ → EuclideanSpace ℝ (Fin r)) ξ⟫_ℝ
      rw [hv, hw, PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Bool.false_eq_true, ↓reduceIte, RCLike.inner_apply, conj_trivial]
      ring

end DriftAndDiffusion


end PaperLib.ProbabilityTheory

end
