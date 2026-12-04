module

public import PaperLib.Optimization.MonotoneOperator.Yosida
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

import PaperLib.Analysis.Variational.WeakStarCompactness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates

/-!
# Kōmura–Kato Strong Evolution Theorem and Hilbert $W^{1,\infty}$ Calculus

Strong-solution theory under standard Lean axioms for nonlinear dissipative evolution equations
$u'(t) + A(u(t)) \ni 0$ on arbitrary real Hilbert spaces (without separability hypotheses), built on
Yosida approximations, sequential Banach–Alaoglu weak-$*$ compactness in $L^\infty(a, b; H)$,
Hilbert weak sequential compactness, and vector-valued interval Sobolev calculus:

- **Hilbert Rademacher theorem & Bochner inner-product integration by parts**: every $K$-Lipschitz
  curve $u : [a, b] \to H$ into a real Hilbert space admits a weak derivative
  $u' \in L^\infty(a, b; H)$ with $\|u'(t)\| \le K$ almost everywhere, classical derivative $u'(t)$
  almost everywhere on $(a, b)$, and Bochner fundamental theorem of calculus on $[a, b]$; any two
  continuous curves with $L^1$ weak derivatives satisfy Bochner inner-product integration by parts
  and the half-squared-norm energy identity.
- **Unbounded single-valued operators & Minty subspace domain density**: graph restriction
  `restrictedOp D 𝒜`, maximal monotonicity of $\mathcal{A}|_D + \omega\,\mathrm{Id}$ from
  $\omega$-quasi-accretivity and range surjectivity at $\lambda > \omega$, and norm density of
  subspace domains $S \le H$.
- **Kōmura–Kato strong evolution theorem**: strong evolution solutions `IsStrongEvolutionSolution`
  and `IsStrongSingleValuedSolution`, exponential stability $e^{\omega t}\|u_1 - u_2\|$ and
  uniqueness, unconditional existence and uniqueness on $[0, T]$ for every $u_0 \in \mathrm{dom}(A)$
  when $A + \omega\,\mathrm{Id}$ is maximally monotone ($\omega \ge 0$), single-valued
  quasi-$m$-accretive specialization, and active/sharpness witnesses.

## Main declarations

All declarations below live in namespace `MonotoneOperator`:

- **Hilbert $W^{1,\infty}$ & bilinear integration by parts**:
  `lipschitzOnWith_exists_hasWeakLineDerivOn`, `hasWeakLineDerivOn_inner_sub`,
  `hasWeakLineDerivOn_half_norm_sq_sub`.
- **Unbounded single-valued operator bridge & Minty domain density**:
  `restrictedOp`, `restrictedOp_def`, `mem_restrictedOp_iff`, `restrictedOp_of_mem`,
  `restrictedOp_of_notMem`, `nonempty_restrictedOp_iff`,
  `isSetMonotone_shift_restrictedOp_of_accretive`,
  `isMaximalMonotone_shift_restrictedOp_of_accretive_surjective`,
  `dense_submodule_of_accretive_surjective`.
- **Kōmura–Kato strong evolution**:
  `IsStrongEvolutionSolution`, `isStrongEvolutionSolution_def`, `isStrongEvolutionSolution_iff`,
  `norm_sub_le_of_isStrongEvolutionSolution`, `IsStrongEvolutionSolution.unique`,
  `existsUnique_isStrongEvolutionSolution`,
  `IsStrongSingleValuedSolution`, `isStrongSingleValuedSolution_def`,
  `isStrongSingleValuedSolution_iff`, `isStrongSingleValuedSolution_iff_restrictedOp`,
  `norm_sub_le_of_isStrongSingleValuedSolution`, `existsUnique_isStrongSingleValuedSolution`.
- **Non-vacuity & sharpness witnesses**:
  `existsUnique_bistableCubic_strongSingleValuedSolution`,
  `exists_two_distinct_peano_strongSingleValuedSolution`,
  `exists_accretive_surjective_not_dense_domain`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal InnerProductSpace Interval NNReal

namespace MonotoneOperator

/-! ### Hilbert Rademacher Theorem and Bilinear Integration by Parts -/

section HilbertSobolevCalculus

private lemma lipschitzWith_comp_projIcc {E : Type*} [PseudoMetricSpace E]
    {a b : ℝ} (hab : a ≤ b) {K : ℝ≥0} {u : ℝ → E} (hu : LipschitzOnWith K u (Set.Icc a b)) :
    LipschitzWith K (fun t : ℝ ↦ u (Set.projIcc a b hab t)) := by
  have hproj : LipschitzWith 1 (fun t : ℝ ↦ (Set.projIcc a b hab t : ℝ)) := by
    simpa [Function.comp_def] using
      (LipschitzWith.subtype_val (Set.Icc a b)).comp (LipschitzWith.projIcc hab)
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  calc dist (u (Set.projIcc a b hab s)) (u (Set.projIcc a b hab t))
      ≤ K * dist (Set.projIcc a b hab s : ℝ) (Set.projIcc a b hab t : ℝ) :=
        hu.dist_le_mul _ (Set.projIcc a b hab s).2 _ (Set.projIcc a b hab t).2
    _ ≤ K * (1 * dist s t) := mul_le_mul_of_nonneg_left (hproj.dist_le_mul s t) K.2
    _ = K * dist s t := by ring

private lemma integrableOn_inner_of_integrableOn_of_continuousOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {s t : ℝ} {f g : ℝ → H}
    (hf : IntegrableOn f (Set.Ioc s t)) (hg : ContinuousOn g (Set.Icc s t)) :
    IntegrableOn (fun r ↦ ⟪f r, g r⟫_ℝ) (Set.Ioc s t) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioc s t)) :=
    (hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine (hf.norm.const_mul (max C 0)).mono' (hf.aestronglyMeasurable.inner hg_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_eq_abs]
  calc |⟪f r, g r⟫_ℝ| ≤ ‖f r‖ * ‖g r‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖f r‖ * max C 0 := mul_le_mul_of_nonneg_left
        ((hC r (Ioc_subset_Icc_self hr)).trans (le_max_left _ _)) (norm_nonneg _)
    _ = max C 0 * ‖f r‖ := mul_comm _ _

/-- **Hilbert Rademacher theorem on bounded intervals**: every `K`-Lipschitz map `u : ℝ → H` on
`[a, b]` (`a < b`) into a real Hilbert space `H` admits a weak derivative `u' ∈ L^∞(a, b; H)`
bounded almost everywhere by `K`, coinciding with the classical derivative almost everywhere on
`(a, b)` and satisfying the Bochner fundamental theorem of calculus on `[a, b]`. -/
theorem lipschitzOnWith_exists_hasWeakLineDerivOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b : ℝ} (hab : a < b) {K : ℝ≥0} {u : ℝ → H} (hu : LipschitzOnWith K u (Set.Icc a b)) :
    ∃ u' : ℝ → H,
      MemLp u' ⊤ (volume.restrict (Set.Ioo a b)) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo a b), ‖u' t‖ ≤ (K : ℝ)) ∧
      TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u u' 1 ∧
      (∀ᵐ t, t ∈ Set.Ioo a b → HasDerivAt u (u' t) t) ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, u t - u s = ∫ r in s..t, u' r := by
  let uExt : ℝ → H := fun t ↦ u (Set.projIcc a b hab.le t)
  have huExt_lip : LipschitzWith K uExt := lipschitzWith_comp_projIcc hab.le hu
  have huExt_cont : Continuous uExt := huExt_lip.continuous
  let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hδ_pos (n : ℕ) : 0 < δ n := inv_pos.mpr (by positivity)
  let v : ℕ → ℝ → H := fun n t ↦ (δ n)⁻¹ • (uExt (t + δ n) - uExt t)
  have hv_meas (n : ℕ) : AEStronglyMeasurable (v n) (volume.restrict (Set.Ioo a b)) :=
    (continuous_const.smul
      ((huExt_cont.comp (continuous_id.add continuous_const)).sub huExt_cont)).aestronglyMeasurable
  have hv_bound (n : ℕ) : ∀ᵐ t ∂volume.restrict (Set.Ioo a b), ‖v n t‖ ≤ (K : ℝ) :=
    Eventually.of_forall fun t ↦ by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hδ_pos n).le), ← dist_eq_norm]
      calc (δ n)⁻¹ * dist (uExt (t + δ n)) (uExt t)
          ≤ (δ n)⁻¹ * ((K : ℝ) * dist (t + δ n) t) :=
            mul_le_mul_of_nonneg_left (huExt_lip.dist_le_mul _ _) (inv_nonneg.mpr (hδ_pos n).le)
        _ = (K : ℝ) := by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (hδ_pos n)]
            field_simp [(hδ_pos n).ne']
  have : Fact (volume (Set.Ioo a b) < ⊤) := ⟨measure_Ioo_lt_top⟩
  obtain ⟨u', hu'_meas, hu'_bound, φSub, hφSub, -, hweakStar⟩ :=
    TauCeti.exists_subseq_weakStar_of_ae_norm_le hv_meas hv_bound
  have hu'_memLp : MemLp u' ⊤ (volume.restrict (Set.Ioo a b)) :=
    memLp_top_of_bound hu'_meas (K : ℝ) hu'_bound
  have hu'_int : IntegrableOn u' (Set.Ioo a b) volume := hu'_memLp.integrable le_top
  have huExt_loc : LocallyIntegrableOn uExt (Set.Ioo a b) volume :=
    huExt_cont.locallyIntegrable.locallyIntegrableOn _
  have hδ_tendsto : Tendsto (fun k ↦ δ (φSub k)) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hφSub.tendsto_atTop).atTop_add tendsto_const_nhds),
       Eventually.of_forall fun k ↦ (hδ_pos (φSub k)).ne'⟩
  have huExt_weak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ uExt u' 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_forall_strongDual huExt_loc hu'_int.locallyIntegrableOn
      fun ℓ ↦ ?_
    let w : H := (InnerProductSpace.toDual ℝ H).symm ℓ
    have hw_apply (x : H) : ℓ x = ⟪x, w⟫_ℝ := by
      rw [real_inner_comm]
      exact (DFunLike.congr_fun ((InnerProductSpace.toDual ℝ H).apply_symm_apply ℓ) x).symm
    have hℓu_loc : LocallyIntegrableOn (fun t ↦ ℓ (uExt t)) (Set.Ioo a b) volume :=
      (ℓ.continuous.comp huExt_cont).locallyIntegrable.locallyIntegrableOn _
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
      ⟨inferInstance, hℓu_loc, ℓ.locallyIntegrableOn_comp hu'_int.locallyIntegrableOn, fun φ ↦ ?_⟩
    have hφ_supp : ∀ t ∉ Set.Ioo a b, (φ : ℝ → ℝ) t = 0 := fun t ht ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ ht (φ.tsupport_subset hmem)
    let ψ : ℝ → H := fun t ↦ (φ : ℝ → ℝ) t • w
    have hψ_int : Integrable ψ (volume.restrict (Set.Ioo a b)) :=
      ((φ.continuous.smul continuous_const).integrable_of_hasCompactSupport
        (φ.hasCompactSupport.smul_right)).integrableOn
    have hlim1 := hweakStar ψ hψ_int
    have hlim1_eq : (fun k ↦ ∫ t in Set.Ioo a b, ⟪v (φSub k) t, ψ t⟫_ℝ) =
        fun k ↦ ∫ t, (δ (φSub k))⁻¹ * (ℓ (uExt (t + δ (φSub k) • (1 : ℝ))) - ℓ (uExt t)) *
          (φ : ℝ → ℝ) t := by
      ext k
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦ by simp [ψ, hφ_supp t ht])]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp only [v, ψ, inner_smul_right, inner_smul_left, inner_sub_left, RCLike.conj_to_real,
        smul_eq_mul, mul_one, hw_apply]
      ring
    have hlim1_rhs : ∫ t in Set.Ioo a b, ⟪u' t, ψ t⟫_ℝ = ∫ t, (φ : ℝ → ℝ) t • ℓ (u' t) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦ by simp [ψ, hφ_supp t ht])]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp only [ψ, inner_smul_right, smul_eq_mul, hw_apply]
    rw [hlim1_eq, hlim1_rhs] at hlim1
    have hlim2 := (TauCeti.integral_inv_mul_sub_mul_tendsto_neg_integral_lineDeriv_mul
      (Ω := ⟨Set.Ioo a b, isOpen_Ioo⟩) hℓu_loc φ 1).comp hδ_tendsto
    have heq := tendsto_nhds_unique hlim1 hlim2
    simp only [smul_eq_mul] at heq ⊢
    linarith
  have hae_eq : uExt =ᵐ[volume.restrict (Set.Ioo a b)] u := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun t ht ↦ by
      dsimp only [uExt]
      rw [Set.projIcc_of_mem hab.le (Ioo_subset_Icc_self ht)]
  have hu_weak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u u' 1 :=
    huExt_weak.congr_ae hae_eq
  have hae_deriv_uIoc :=
    hu_weak.ae_hasDerivAt (hu.continuousOn.mono Ioo_subset_Icc_self) EventuallyEq.rfl hab.le
  have hae_deriv : ∀ᵐ t, t ∈ Set.Ioo a b → HasDerivAt u (u' t) t := by
    filter_upwards [hae_deriv_uIoc] with t ht hmem
    exact ht (by rw [uIoc_of_le hab.le]; exact Ioo_subset_Ioc_self hmem)
  have hftc : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, u t - u s = ∫ r in s..t, u' r :=
    fun s hs t ht ↦ (hu_weak.integral_eq_sub hu'_int hu.continuousOn EventuallyEq.rfl hs ht).symm
  exact ⟨u', hu'_memLp, hu'_bound, hu_weak, hae_deriv, hftc⟩

private lemma hasWeakLineDerivOn_inner_sub_of_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a b : ℝ} {u v u' v' : ℝ → H}
    (hu_cont : ContinuousOn u (Set.Icc a b)) (hv_cont : ContinuousOn v (Set.Icc a b))
    (hu'_int : IntegrableOn u' (Set.Ioo a b)) (hv'_int : IntegrableOn v' (Set.Ioo a b))
    (hu_weak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u u' 1)
    (hv_weak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v v' 1)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hst : s ≤ t) :
    ⟪u t, v t⟫_ℝ - ⟪u s, v s⟫_ℝ = ∫ r in s..t, (⟪u' r, v r⟫_ℝ + ⟪u r, v' r⟫_ℝ) := by
  have : CompleteSpace H := hu_weak.completeSpace
  have hsub_Icc : Set.Icc s t ⊆ Set.Icc a b := Set.Icc_subset_Icc hs.1 ht.2
  have hu'_Icc : IntegrableOn u' (Set.Icc a b) := by rwa [integrableOn_Icc_iff_integrableOn_Ioo]
  have hv'_Icc : IntegrableOn v' (Set.Icc a b) := by rwa [integrableOn_Icc_iff_integrableOn_Ioo]
  have hu'_Ioc : IntegrableOn u' (Set.Ioc s t) :=
    hu'_Icc.mono_set (Ioc_subset_Icc_self.trans hsub_Icc)
  have hv'_Ioc : IntegrableOn v' (Set.Ioc s t) :=
    hv'_Icc.mono_set (Ioc_subset_Icc_self.trans hsub_Icc)
  have hu_ftc (r : ℝ) (hr : r ∈ Set.Icc s t) : ∫ τ in s..r, u' τ = u r - u s :=
    hu_weak.integral_eq_sub hu'_int hu_cont EventuallyEq.rfl hs (hsub_Icc hr)
  have hv_ftc (r : ℝ) (hr : r ∈ Set.Icc s t) : ∫ σ in s..r, v' σ = v r - v s :=
    hv_weak.integral_eq_sub hv'_int hv_cont EventuallyEq.rfl hs (hsub_Icc hr)
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc s t)
  let G : ℝ → ℝ → ℝ := fun τ σ ↦ (Set.Iio τ).indicator (fun σ' ↦ ⟪u' τ, v' σ'⟫_ℝ) σ
  have hF_int : Integrable (fun p : ℝ × ℝ ↦ ⟪u' p.1, v' p.2⟫_ℝ) (μ₀.prod μ₀) := by
    have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u' p.1) (μ₀.prod μ₀) :=
      hu'_Ioc.aestronglyMeasurable.comp_fst
    have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ v' p.2) (μ₀.prod μ₀) :=
      hv'_Ioc.aestronglyMeasurable.comp_snd
    refine (hu'_Ioc.norm.mul_prod hv'_Ioc.norm).mono' (hm1.inner hm2)
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  have hG_int : Integrable (Function.uncurry G) (μ₀.prod μ₀) := by
    have heq : Function.uncurry G =
        {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p : ℝ × ℝ ↦ ⟪u' p.1, v' p.2⟫_ℝ) := by
      ext ⟨τ, σ⟩; simp [G, Set.indicator]
    rw [heq]
    exact hF_int.indicator (measurableSet_lt measurable_snd measurable_fst)
  have hG_left (τ : ℝ) (hτ : τ ∈ Set.Ioc s t) : ∫ σ, G τ σ ∂μ₀ = ⟪u' τ, v τ - v s⟫_ℝ := by
    have hset : Set.Ioc s t ∩ Set.Iio τ = Set.Ioo s τ := by
      ext σ; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.le.trans hτ.2⟩, h.2⟩⟩
    dsimp only [μ₀, G]
    rw [setIntegral_indicator measurableSet_Iio, hset, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hτ.1.le]
    have hv'_sr : IntervalIntegrable v' volume s τ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.1.le).mpr
        (hv'_Ioc.mono_set (Ioc_subset_Ioc_right hτ.2))
    have hcomm : ∫ σ in s..τ, ⟪u' τ, v' σ⟫_ℝ = ⟪u' τ, ∫ σ in s..τ, v' σ⟫_ℝ :=
      (innerSL ℝ (u' τ)).intervalIntegral_comp_comm hv'_sr
    rw [hcomm, hv_ftc τ (Ioc_subset_Icc_self hτ)]
  have hG_right (σ : ℝ) (hσ : σ ∈ Set.Ioc s t) :
      ∫ τ, G τ σ ∂μ₀ = ∫ τ in Set.Ioc σ t, ⟪u' τ, v' σ⟫_ℝ := by
    have hpt : (fun τ ↦ G τ σ) = (Set.Ioi σ).indicator (fun τ ↦ ⟪u' τ, v' σ⟫_ℝ) := by
      ext τ; by_cases hστ : σ < τ <;> simp [G, Set.indicator, hστ]
    dsimp only [μ₀]
    rw [hpt, setIntegral_indicator measurableSet_Ioi, Set.Ioc_inter_Ioi, sup_eq_right.mpr hσ.1.le]
  have hA_eq : ∫ r in Set.Ioc s t, ⟪u' r, v r - v s⟫_ℝ =
      ∫ σ in Set.Ioc s t, (∫ τ in Set.Ioc σ t, ⟪u' τ, v' σ⟫_ℝ) := by
    calc ∫ r in Set.Ioc s t, ⟪u' r, v r - v s⟫_ℝ
        = ∫ τ, (∫ σ, G τ σ ∂μ₀) ∂μ₀ :=
          setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ (hG_left τ hτ).symm
      _ = ∫ σ, (∫ τ, G τ σ ∂μ₀) ∂μ₀ := MeasureTheory.integral_integral_swap hG_int
      _ = ∫ σ in Set.Ioc s t, (∫ τ in Set.Ioc σ t, ⟪u' τ, v' σ⟫_ℝ) :=
          setIntegral_congr_fun measurableSet_Ioc hG_right
  have hB_pt (σ : ℝ) (hσ : σ ∈ Set.Ioc s t) :
      ⟪u σ - u s, v' σ⟫_ℝ = ∫ τ in Set.Ioc s σ, ⟪u' τ, v' σ⟫_ℝ := by
    have hu'_sσ : IntervalIntegrable u' volume s σ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hσ.1.le).mpr
        (hu'_Ioc.mono_set (Ioc_subset_Ioc_right hσ.2))
    have hcomm : ∫ τ in s..σ, ⟪u' τ, v' σ⟫_ℝ = ⟪∫ τ in s..σ, u' τ, v' σ⟫_ℝ :=
      (innerSLFlip ℝ (v' σ)).intervalIntegral_comp_comm hu'_sσ
    rw [← hu_ftc σ (Ioc_subset_Icc_self hσ), ← hcomm, intervalIntegral.integral_of_le hσ.1.le]
  have hAB_int1 : IntegrableOn (fun r ↦ ⟪u' r, v r - v s⟫_ℝ) (Set.Ioc s t) :=
    integrableOn_inner_of_integrableOn_of_continuousOn hu'_Ioc
      ((hv_cont.mono hsub_Icc).sub continuousOn_const)
  have hAB_int2 : IntegrableOn (fun r ↦ ⟪u r - u s, v' r⟫_ℝ) (Set.Ioc s t) := by
    refine (integrableOn_inner_of_integrableOn_of_continuousOn hv'_Ioc
      ((hu_cont.mono hsub_Icc).sub continuousOn_const)).congr_fun
      (fun r _ ↦ real_inner_comm _ _) measurableSet_Ioc
  have hInt_slice : IntegrableOn (fun σ ↦ ∫ τ in Set.Ioc σ t, ⟪u' τ, v' σ⟫_ℝ) (Set.Ioc s t) :=
    hG_int.integral_prod_right.congr (ae_restrict_of_forall_mem measurableSet_Ioc hG_right)
  have hu'_st : IntervalIntegrable u' volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr hu'_Ioc
  have hv'_st : IntervalIntegrable v' volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr hv'_Ioc
  have hAB_sum : (∫ r in Set.Ioc s t, ⟪u' r, v r - v s⟫_ℝ) +
      (∫ r in Set.Ioc s t, ⟪u r - u s, v' r⟫_ℝ) = ⟪u t - u s, v t - v s⟫_ℝ := by
    rw [hA_eq, ← MeasureTheory.integral_add hInt_slice hAB_int2]
    have hcongr : ∫ σ in Set.Ioc s t,
        ((∫ τ in Set.Ioc σ t, ⟪u' τ, v' σ⟫_ℝ) + ⟪u σ - u s, v' σ⟫_ℝ) =
        ∫ σ in Set.Ioc s t, ⟪u t - u s, v' σ⟫_ℝ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun σ hσ ↦ ?_
      rw [hB_pt σ hσ, add_comm]
      have hpair_int : IntegrableOn (fun τ ↦ ⟪u' τ, v' σ⟫_ℝ) (Set.Ioc s t) :=
        (innerSLFlip ℝ (v' σ)).integrable_comp hu'_Ioc
      rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hpair_int.mono_set (Ioc_subset_Ioc_right hσ.2))
        (hpair_int.mono_set (Ioc_subset_Ioc_left hσ.1.le)),
        Ioc_union_Ioc_eq_Ioc hσ.1.le hσ.2, ← intervalIntegral.integral_of_le hst]
      have hcomm : ∫ τ in s..t, ⟪u' τ, v' σ⟫_ℝ = ⟪∫ τ in s..t, u' τ, v' σ⟫_ℝ :=
        (innerSLFlip ℝ (v' σ)).intervalIntegral_comp_comm hu'_st
      rw [hcomm, hu_ftc t ⟨hst, le_rfl⟩]
    have hcomm : ∫ σ in s..t, ⟪u t - u s, v' σ⟫_ℝ = ⟪u t - u s, ∫ σ in s..t, v' σ⟫_ℝ :=
      (innerSL ℝ (u t - u s)).intervalIntegral_comp_comm hv'_st
    rw [hcongr, ← intervalIntegral.integral_of_le hst, hcomm, hv_ftc t ⟨hst, le_rfl⟩]
  have hC1_int : IntegrableOn (fun r ↦ ⟪u' r, v s⟫_ℝ) (Set.Ioc s t) :=
    (innerSLFlip ℝ (v s)).integrable_comp hu'_Ioc
  have hC2_int : IntegrableOn (fun r ↦ ⟪u s, v' r⟫_ℝ) (Set.Ioc s t) :=
    (innerSL ℝ (u s)).integrable_comp hv'_Ioc
  have hC1_eq : ∫ r in Set.Ioc s t, ⟪u' r, v s⟫_ℝ = ⟪u t - u s, v s⟫_ℝ := by
    have hcomm : ∫ r in s..t, ⟪u' r, v s⟫_ℝ = ⟪∫ r in s..t, u' r, v s⟫_ℝ :=
      (innerSLFlip ℝ (v s)).intervalIntegral_comp_comm hu'_st
    rw [← intervalIntegral.integral_of_le hst, hcomm, hu_ftc t ⟨hst, le_rfl⟩]
  have hC2_eq : ∫ r in Set.Ioc s t, ⟪u s, v' r⟫_ℝ = ⟪u s, v t - v s⟫_ℝ := by
    have hcomm : ∫ r in s..t, ⟪u s, v' r⟫_ℝ = ⟪u s, ∫ r in s..t, v' r⟫_ℝ :=
      (innerSL ℝ (u s)).intervalIntegral_comp_comm hv'_st
    rw [← intervalIntegral.integral_of_le hst, hcomm, hv_ftc t ⟨hst, le_rfl⟩]
  rw [intervalIntegral.integral_of_le hst]
  have hAB12 : IntegrableOn (fun r ↦ ⟪u' r, v r - v s⟫_ℝ + ⟪u r - u s, v' r⟫_ℝ) (Set.Ioc s t) :=
    hAB_int1.add hAB_int2
  have hABC1 : IntegrableOn
      (fun r ↦ (⟪u' r, v r - v s⟫_ℝ + ⟪u r - u s, v' r⟫_ℝ) + ⟪u' r, v s⟫_ℝ) (Set.Ioc s t) :=
    hAB12.add hC1_int
  have hsplit : (fun r ↦ ⟪u' r, v r⟫_ℝ + ⟪u r, v' r⟫_ℝ) =
      fun r ↦ ((⟪u' r, v r - v s⟫_ℝ + ⟪u r - u s, v' r⟫_ℝ) + ⟪u' r, v s⟫_ℝ) + ⟪u s, v' r⟫_ℝ := by
    ext r; rw [inner_sub_right, inner_sub_left]; ring
  rw [hsplit, MeasureTheory.integral_add hABC1 hC2_int, MeasureTheory.integral_add hAB12 hC1_int,
    MeasureTheory.integral_add hAB_int1 hAB_int2, hAB_sum, hC1_eq, hC2_eq,
    inner_sub_left, inner_sub_right, inner_sub_left, inner_sub_right]
  ring

/-- **Bochner inner-product integration by parts**: for continuous `u, v : ℝ → H` on `[a, b]` with
integrable weak derivatives `u', v'` on `(a, b)`,
`⟪u t, v t⟫_ℝ - ⟪u s, v s⟫_ℝ = ∫ r in s..t, (⟪u' r, v r⟫_ℝ + ⟪u r, v' r⟫_ℝ)` for all
`s, t ∈ [a, b]`. -/
theorem hasWeakLineDerivOn_inner_sub {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a b : ℝ} {u v u' v' : ℝ → H}
    (hu_cont : ContinuousOn u (Set.Icc a b)) (hv_cont : ContinuousOn v (Set.Icc a b))
    (hu'_int : IntegrableOn u' (Set.Ioo a b)) (hv'_int : IntegrableOn v' (Set.Ioo a b))
    (hu_weak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u u' 1)
    (hv_weak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ v v' 1)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    ⟪u t, v t⟫_ℝ - ⟪u s, v s⟫_ℝ = ∫ r in s..t, (⟪u' r, v r⟫_ℝ + ⟪u r, v' r⟫_ℝ) := by
  rcases le_total s t with hst | hts
  · exact hasWeakLineDerivOn_inner_sub_of_le hu_cont hv_cont hu'_int hv'_int hu_weak hv_weak
      hs ht hst
  · have hrev := hasWeakLineDerivOn_inner_sub_of_le hu_cont hv_cont hu'_int hv'_int hu_weak hv_weak
      ht hs hts
    rw [intervalIntegral.integral_symm t s]
    linarith

/-- **Half-squared-norm energy identity**: for continuous `u : ℝ → H` on `[a, b]` with integrable
weak derivative `u'` on `(a, b)`,
`(1 / 2) * ‖u t‖ ^ 2 - (1 / 2) * ‖u s‖ ^ 2 = ∫ r in s..t, ⟪u' r, u r⟫_ℝ` for all `s, t ∈ [a, b]`. -/
theorem hasWeakLineDerivOn_half_norm_sq_sub {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a b : ℝ} {u u' : ℝ → H}
    (hu_cont : ContinuousOn u (Set.Icc a b)) (hu'_int : IntegrableOn u' (Set.Ioo a b))
    (hu_weak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ u u' 1)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    (1 / 2 : ℝ) * ‖u t‖ ^ 2 - (1 / 2 : ℝ) * ‖u s‖ ^ 2 = ∫ r in s..t, ⟪u' r, u r⟫_ℝ := by
  have hinner := hasWeakLineDerivOn_inner_sub hu_cont hu_cont hu'_int hu'_int hu_weak hu_weak hs ht
  simp only [real_inner_self_eq_norm_sq] at hinner
  have htwo : (fun r ↦ ⟪u' r, u r⟫_ℝ + ⟪u r, u' r⟫_ℝ) = fun r ↦ 2 * ⟪u' r, u r⟫_ℝ := by
    ext r; rw [real_inner_comm (u r) (u' r)]; ring
  rw [htwo, intervalIntegral.integral_const_mul] at hinner
  linarith

end HilbertSobolevCalculus

/-! ### Unbounded Single-Valued Operator Bridge and Minty Domain Density -/

section RestrictedOperator

/-- Graph restriction of a single-valued map $\mathcal{A} : \alpha \to \beta$ to a domain
$D \subseteq \alpha$, viewed as the set-valued operator
$x \mapsto \{y \mid x \in D \land y = \mathcal{A}(x)\}$. -/
def restrictedOp {α β : Type*} (D : Set α) (𝒜 : α → β) (x : α) : Set β :=
  {y | x ∈ D ∧ y = 𝒜 x}

/-- Definitional unfolding of `MonotoneOperator.restrictedOp`. -/
theorem restrictedOp_def {α β : Type*} (D : Set α) (𝒜 : α → β) (x : α) :
    restrictedOp D 𝒜 x = {y | x ∈ D ∧ y = 𝒜 x} := rfl

/-- Membership characterization for `MonotoneOperator.restrictedOp`. -/
@[simp, grind =]
theorem mem_restrictedOp_iff {α β : Type*} {D : Set α} {𝒜 : α → β} {x : α} {y : β} :
    y ∈ restrictedOp D 𝒜 x ↔ x ∈ D ∧ y = 𝒜 x := Iff.rfl

/-- Inside `D`, `restrictedOp D 𝒜 x` is the singleton `{𝒜 x}`. -/
@[simp]
theorem restrictedOp_of_mem {α β : Type*} {D : Set α} (𝒜 : α → β) {x : α} (hx : x ∈ D) :
    restrictedOp D 𝒜 x = {𝒜 x} := by
  ext y; simp [hx]

/-- Outside `D`, `restrictedOp D 𝒜 x` is empty. -/
@[simp]
theorem restrictedOp_of_notMem {α β : Type*} {D : Set α} (𝒜 : α → β) {x : α} (hx : x ∉ D) :
    restrictedOp D 𝒜 x = ∅ := by
  ext y; simp [hx]

/-- `restrictedOp D 𝒜 x` is nonempty if and only if `x ∈ D`. -/
@[simp, grind =]
theorem nonempty_restrictedOp_iff {α β : Type*} {D : Set α} {𝒜 : α → β} {x : α} :
    (restrictedOp D 𝒜 x).Nonempty ↔ x ∈ D :=
  ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨𝒜 x, hx, rfl⟩⟩

/-- If $\mathcal{A}$ is $\omega$-quasi-accretive on $D$, then the shifted graph
`opAdd (restrictedOp D 𝒜) (ofFun (ω • ·))` is monotone. -/
theorem isSetMonotone_shift_restrictedOp_of_accretive {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : Set H} {𝒜 : H → H} {ω : ℝ}
    (hacc : ∀ x ∈ D, ∀ y ∈ D, 0 ≤ ⟪𝒜 x - 𝒜 y, x - y⟫_ℝ + ω * ‖x - y‖ ^ 2) :
    IsSetMonotone (opAdd (restrictedOp D 𝒜) (ofFun fun x ↦ ω • x)) := by
  rintro x y _ _ ⟨_, ⟨hx, rfl⟩, _, rfl, rfl⟩ ⟨_, ⟨hy, rfl⟩, _, rfl, rfl⟩
  rw [show (𝒜 x + ω • x) - (𝒜 y + ω • y) = (𝒜 x - 𝒜 y) + ω • (x - y) by rw [smul_sub]; abel,
    inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (𝒜 x - 𝒜 y) (x - y)]
  exact hacc x hx y hy

/-- **Minty bridge for unbounded single-valued quasi-$m$-accretive operators**: if $\mathcal{A}$ is
$\omega$-quasi-accretive on $D$ and $\mathcal{A} + \lambda\,\mathrm{Id}$ maps $D$ onto $H$ for some
$\lambda > \omega$, then `opAdd (restrictedOp D 𝒜) (ofFun (ω • ·))` is maximally monotone. -/
theorem isMaximalMonotone_shift_restrictedOp_of_accretive_surjective {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : Set H} {𝒜 : H → H} {ω : ℝ}
    (hacc : ∀ x ∈ D, ∀ y ∈ D, 0 ≤ ⟪𝒜 x - 𝒜 y, x - y⟫_ℝ + ω * ‖x - y‖ ^ 2)
    (hsurj : ∃ lam > ω, ∀ f : H, ∃ x ∈ D, 𝒜 x + lam • x = f) :
    IsMaximalMonotone (opAdd (restrictedOp D 𝒜) (ofFun fun x ↦ ω • x)) := by
  obtain ⟨lam, hlam, hsurj_lam⟩ := hsurj
  set B : H → Set H := opAdd (restrictedOp D 𝒜) (ofFun fun x ↦ ω • x)
  let μ : ℝ := lam - ω
  have hμ : 0 < μ := sub_pos.mpr hlam
  have hC_mono : IsSetMonotone (opSmul μ⁻¹ B) :=
    isSetMonotone_opSmul (inv_nonneg.mpr hμ.le) (isSetMonotone_shift_restrictedOp_of_accretive hacc)
  have hC_max : IsMaximalMonotone (opSmul μ⁻¹ B) := by
    refine hC_mono.isMaximalMonotone_of_surjective_id_add fun g ↦ ?_
    obtain ⟨x, hx, hxg⟩ := hsurj_lam (μ • g)
    refine ⟨x, 𝒜 x + ω • x, ⟨𝒜 x, ⟨hx, rfl⟩, ω • x, rfl, rfl⟩, ?_⟩
    have hdiff : 𝒜 x + ω • x = μ • (g - x) := by
      calc 𝒜 x + ω • x = (𝒜 x + lam • x) - μ • x := by
            dsimp only [μ]; rw [sub_smul]; abel
        _ = μ • g - μ • x := by rw [hxg]
        _ = μ • (g - x) := (smul_sub μ g x).symm
    dsimp only
    rw [hdiff, inv_smul_smul₀ hμ.ne']
  have hB_eq : opSmul μ (opSmul μ⁻¹ B) = B := by
    rw [opSmul_smul, mul_inv_cancel₀ hμ.ne', opSmul_one]
  exact hB_eq ▸ hC_max.opSmul hμ

/-- **Minty subspace domain density**: if $S \le H$ is an $\mathbb{R}$-linear subspace of a real
Hilbert space $H$, $\mathcal{A} : H \to H$ is $\omega$-quasi-accretive on $S$, and
$\mathcal{A} + \lambda\,\mathrm{Id}$ maps $S$ onto $H$ for some $\lambda > \omega$, then $S$ is
norm-dense in $H$. -/
theorem dense_submodule_of_accretive_surjective {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : Submodule ℝ H} {𝒜 : H → H} {ω : ℝ}
    (hacc : ∀ x ∈ (S : Set H), ∀ y ∈ (S : Set H), 0 ≤ ⟪𝒜 x - 𝒜 y, x - y⟫_ℝ + ω * ‖x - y‖ ^ 2)
    (hsurj : ∃ lam > ω, ∀ f : H, ∃ x ∈ (S : Set H), 𝒜 x + lam • x = f) :
    Dense (S : Set H) := by
  rw [S.dense_iff_topologicalClosure_eq_top, S.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro v hv
  obtain ⟨lam, hlam, hsurj_lam⟩ := hsurj
  obtain ⟨u, huS, hu_eq⟩ := hsurj_lam (𝒜 0 + v)
  have hdiff : 𝒜 u - 𝒜 0 = v - lam • u := by
    calc 𝒜 u - 𝒜 0 = (𝒜 u + lam • u) - lam • u - 𝒜 0 := by abel
      _ = (𝒜 0 + v) - lam • u - 𝒜 0 := by rw [hu_eq]
      _ = v - lam • u := by abel
  have horth : ⟪v, u⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (S.mem_orthogonal v).mp hv u huS
  have hineq := hacc u huS 0 S.zero_mem
  rw [sub_zero, hdiff, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    horth, zero_sub] at hineq
  have hmul : (lam - ω) * ‖u‖ ^ 2 ≤ 0 := by linarith
  have hsq0 : ‖u‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hmul (sub_pos.mpr hlam)
  have hu0 : u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
  subst hu0
  simpa using hu_eq.symm

end RestrictedOperator

/-! ### Strong Evolution Solutions and Exponential Stability -/

section EvolutionDefsAndStability

/-- Strong evolution solution on `[0, T]` (`0 ≤ T`) of the Cauchy inclusion
$u'(t) + A(u(t)) \ni 0$, $u(0) = u_0$: a continuous curve `U : C(Set.Icc 0 T, H)` starting at `u₀`,
taking values in `{x | (A x).Nonempty}` at every `t ∈ [0, T]`, and admitting a weak derivative
`U' ∈ L^∞(0, T; H)` with `-U' t ∈ A (U (Set.projIcc 0 T hT t))` almost everywhere on `(0, T)`. -/
def IsStrongEvolutionSolution {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : H → Set H) (u₀ : H) {T : ℝ} (hT : 0 ≤ T) (U : C(Set.Icc 0 T, H)) : Prop :=
  U ⟨0, Set.left_mem_Icc.mpr hT⟩ = u₀ ∧
  (∀ t : Set.Icc 0 T, (A (U t)).Nonempty) ∧
  ∃ U' : ℝ → H,
    MemLp U' ⊤ (volume.restrict (Set.Ioo 0 T)) ∧
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ (U ∘ Set.projIcc 0 T hT) U' 1 ∧
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), -U' t ∈ A (U (Set.projIcc 0 T hT t))

/-- Definitional unfolding of `MonotoneOperator.IsStrongEvolutionSolution`. -/
theorem isStrongEvolutionSolution_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : H → Set H) (u₀ : H) {T : ℝ} (hT : 0 ≤ T) (U : C(Set.Icc 0 T, H)) :
    IsStrongEvolutionSolution A u₀ hT U ↔
      U ⟨0, Set.left_mem_Icc.mpr hT⟩ = u₀ ∧
      (∀ t : Set.Icc 0 T, (A (U t)).Nonempty) ∧
      ∃ U' : ℝ → H,
        MemLp U' ⊤ (volume.restrict (Set.Ioo 0 T)) ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ (U ∘ Set.projIcc 0 T hT) U' 1 ∧
        ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), -U' t ∈ A (U (Set.projIcc 0 T hT t)) := Iff.rfl

/-- Unfolding characterization of `MonotoneOperator.IsStrongEvolutionSolution`. -/
@[simp, grind =]
theorem isStrongEvolutionSolution_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {A : H → Set H} {u₀ : H} {T : ℝ} {hT : 0 ≤ T} {U : C(Set.Icc 0 T, H)} :
    IsStrongEvolutionSolution A u₀ hT U ↔
      U ⟨0, Set.left_mem_Icc.mpr hT⟩ = u₀ ∧
      (∀ t : Set.Icc 0 T, (A (U t)).Nonempty) ∧
      ∃ U' : ℝ → H,
        MemLp U' ⊤ (volume.restrict (Set.Ioo 0 T)) ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ (U ∘ Set.projIcc 0 T hT) U' 1 ∧
        ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), -U' t ∈ A (U (Set.projIcc 0 T hT t)) := Iff.rfl

/-- **Exponential stability of strong evolution solutions**: if `A + ω Id` is monotone (`0 ≤ ω`),
then any two strong evolution solutions `U₁, U₂` on `[0, T]` with initial data `u₁, u₂` satisfy
`‖U₁ t - U₂ t‖ ≤ exp (ω * t) * ‖u₁ - u₂‖` for every `t ∈ [0, T]`. -/
theorem norm_sub_le_of_isStrongEvolutionSolution {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H → Set H} {ω : ℝ} (hω : 0 ≤ ω)
    (hmono : IsSetMonotone (opAdd A (ofFun fun x ↦ ω • x)))
    {u₁ u₂ : H} {T : ℝ} (hT : 0 ≤ T) {U₁ U₂ : C(Set.Icc 0 T, H)}
    (hU₁ : IsStrongEvolutionSolution A u₁ hT U₁)
    (hU₂ : IsStrongEvolutionSolution A u₂ hT U₂) (t : Set.Icc 0 T) :
    ‖U₁ t - U₂ t‖ ≤ Real.exp (ω * (t : ℝ)) * ‖u₁ - u₂‖ := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · have ht0 : t = ⟨0, Set.left_mem_Icc.mpr le_rfl⟩ :=
      Subtype.ext (le_antisymm t.2.2 t.2.1)
    rw [ht0, hU₁.1, hU₂.1]; simp
  obtain ⟨hU₁_0, -, U₁', hU₁'_lp, hU₁'_w, hU₁'_mem⟩ := hU₁
  obtain ⟨hU₂_0, -, U₂', hU₂'_lp, hU₂'_w, hU₂'_mem⟩ := hU₂
  have : Fact (volume (Set.Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
  have hU₁'_int : IntegrableOn U₁' (Set.Ioo 0 T) volume := hU₁'_lp.integrable le_top
  have hU₂'_int : IntegrableOn U₂' (Set.Ioo 0 T) volume := hU₂'_lp.integrable le_top
  let w : ℝ → H := fun r ↦ U₁ (Set.projIcc 0 T hT r) - U₂ (Set.projIcc 0 T hT r)
  let w' : ℝ → H := U₁' - U₂'
  have hw_cont : Continuous w :=
    (U₁.continuous.comp continuous_projIcc).sub (U₂.continuous.comp continuous_projIcc)
  have hw_weak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ w w' 1 :=
    hU₁'_w.sub hU₂'_w
  have hw0 : w 0 = u₁ - u₂ := by
    dsimp only [w]
    rw [Set.projIcc_of_mem hT (Set.left_mem_Icc.mpr hT), hU₁_0, hU₂_0]
  have hae_diss : ∀ᵐ r ∂volume.restrict (Set.Ioo 0 T), ⟪w' r, w r⟫_ℝ ≤ ω * ‖w r‖ ^ 2 := by
    filter_upwards [hU₁'_mem, hU₂'_mem] with r hr₁ hr₂
    set x₁ : H := U₁ (Set.projIcc 0 T hT r)
    set x₂ : H := U₂ (Set.projIcc 0 T hT r)
    have hm := hmono (x := x₁) (y := x₂)
      ⟨-U₁' r, hr₁, ω • x₁, rfl, rfl⟩ ⟨-U₂' r, hr₂, ω • x₂, rfl, rfl⟩
    have hrew : ⟪x₁ - x₂, (-U₁' r + ω • x₁) - (-U₂' r + ω • x₂)⟫_ℝ =
        -⟪w' r, w r⟫_ℝ + ω * ‖w r‖ ^ 2 := by
      dsimp only [w, w', Pi.sub_apply, x₁, x₂]
      rw [show (-U₁' r + ω • x₁) - (-U₂' r + ω • x₂) = -(U₁' r - U₂' r) + ω • (x₁ - x₂) by
            rw [smul_sub]; abel,
        inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm (x₁ - x₂)]
    linarith
  have hgron_hyp (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      ‖w s‖ ^ 2 ≤ ‖u₁ - u₂‖ ^ 2 + (2 * ω) * ∫ r in (0 : ℝ)..s, ‖w r‖ ^ 2 := by
    have hftc := hasWeakLineDerivOn_half_norm_sq_sub hw_cont.continuousOn
      (hU₁'_int.sub hU₂'_int) hw_weak (Set.left_mem_Icc.mpr hT) hs
    rw [hw0] at hftc
    have hae_s : (fun r ↦ ⟪w' r, w r⟫_ℝ) ≤ᵐ[volume.restrict (Set.Icc 0 s)]
        fun r ↦ ω * ‖w r‖ ^ 2 := by
      have hae_Icc : ∀ᵐ r ∂volume.restrict (Set.Icc 0 T), ⟪w' r, w r⟫_ℝ ≤ ω * ‖w r‖ ^ 2 := by
        rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) hae_Icc
    have hint_lhs : IntervalIntegrable (fun r ↦ ⟪w' r, w r⟫_ℝ) volume 0 s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
      have hw'_Icc : IntegrableOn w' (Set.Icc 0 T) := by
        rw [integrableOn_Icc_iff_integrableOn_Ioo]
        exact hU₁'_int.sub hU₂'_int
      have hw'_Ioc : IntegrableOn w' (Set.Ioc 0 s) :=
        hw'_Icc.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2))
      exact integrableOn_inner_of_integrableOn_of_continuousOn hw'_Ioc hw_cont.continuousOn
    have hint_rhs : IntervalIntegrable (fun r ↦ ω * ‖w r‖ ^ 2) volume 0 s :=
      (continuous_const.mul (hw_cont.norm.pow 2)).intervalIntegrable 0 s
    have hmono_int := intervalIntegral.integral_mono_ae_restrict hs.1 hint_lhs hint_rhs hae_s
    rw [intervalIntegral.integral_const_mul] at hmono_int
    change (1 / 2 : ℝ) * ‖w s‖ ^ 2 - (1 / 2 : ℝ) * ‖u₁ - u₂‖ ^ 2 =
      ∫ r in (0 : ℝ)..s, ⟪w' r, w r⟫_ℝ at hftc
    linarith
  have hsq := TauCeti.le_mul_exp_of_le_add_mul_integral
    (φ := fun s ↦ ‖w s‖ ^ 2) (hw_cont.norm.pow 2).continuousOn (by positivity) hgron_hyp
    (t : ℝ) t.2
  have hwt : w (t : ℝ) = U₁ t - U₂ t := by
    dsimp only [w]
    rw [Set.projIcc_of_mem hT t.2]
  rw [hwt, sub_zero] at hsq
  have hrhs : ‖u₁ - u₂‖ ^ 2 * Real.exp (2 * ω * (t : ℝ)) =
      (Real.exp (ω * (t : ℝ)) * ‖u₁ - u₂‖) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
    ring_nf
  rw [hrhs] at hsq
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity :
    0 ≤ Real.exp (ω * (t : ℝ)) * ‖u₁ - u₂‖)] using Real.sqrt_le_sqrt hsq

/-- **Uniqueness of strong evolution solutions**: when `A + ω Id` is monotone (`0 ≤ ω`), at most
one strong evolution solution exists for a given initial datum `u₀`. -/
theorem IsStrongEvolutionSolution.unique {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H → Set H} {ω : ℝ} (hω : 0 ≤ ω)
    (hmono : IsSetMonotone (opAdd A (ofFun fun x ↦ ω • x)))
    {u₀ : H} {T : ℝ} {hT : 0 ≤ T} {U₁ U₂ : C(Set.Icc 0 T, H)}
    (hU₁ : IsStrongEvolutionSolution A u₀ hT U₁)
    (hU₂ : IsStrongEvolutionSolution A u₀ hT U₂) :
    U₁ = U₂ := by
  ext t
  have hle := norm_sub_le_of_isStrongEvolutionSolution hω hmono hT hU₁ hU₂ t
  rw [sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

end EvolutionDefsAndStability

/-! ### Kōmura–Kato Strong Evolution Theorem -/

section KomuraKatoExistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private noncomputable def yosidaDrift (B : H → Set H) (ω lam : ℝ) (x : H) : H :=
  -yosidaApprox B lam x + ω • x

private lemma lipschitzWith_yosidaDrift {B : H → Set H} (hB : IsMaximalMonotone B)
    {ω : ℝ} (hω : 0 ≤ ω) {lam : ℝ} (hlam : 0 < lam) :
    LipschitzWith (⟨lam⁻¹, inv_nonneg.mpr hlam.le⟩ + ⟨ω, hω⟩) (yosidaDrift B ω lam) := by
  have h1 : LipschitzWith ⟨lam⁻¹, inv_nonneg.mpr hlam.le⟩ (fun x ↦ -yosidaApprox B lam x) :=
    (hB.lipschitzWith_yosidaApprox hlam).neg
  have h2 : LipschitzWith ⟨ω, hω⟩ (fun x : H ↦ ω • x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      change dist (ω • x) (ω • y) ≤ ω * dist x y
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hω]
  exact h1.add h2

private lemma inner_yosidaDrift_sub_le {B : H → Set H} (hB : IsMaximalMonotone B)
    {ω lam : ℝ} (hlam : 0 < lam) (x y : H) :
    ⟪yosidaDrift B ω lam x - yosidaDrift B ω lam y, x - y⟫_ℝ ≤ ω * ‖x - y‖ ^ 2 := by
  have hmono : 0 ≤ ⟪yosidaApprox B lam x - yosidaApprox B lam y, x - y⟫_ℝ :=
    (hB.isCocoercive_yosidaApprox hlam).isMonotoneOperator hlam.le x y
  dsimp only [yosidaDrift]
  rw [show (-yosidaApprox B lam x + ω • x) - (-yosidaApprox B lam y + ω • y) =
        -(yosidaApprox B lam x - yosidaApprox B lam y) + ω • (x - y) by rw [smul_sub]; abel,
    inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith

private lemma norm_yosidaApprox_le_of_mem {B : H → Set H} (hB : IsMaximalMonotone B)
    {lam : ℝ} (hlam : 0 < lam) {x b : H} (hb : b ∈ B x) :
    ‖yosidaApprox B lam x‖ ≤ ‖b‖ := by
  have hmono := hB.isSetMonotone (yosidaApprox_mem_resolvent hB hlam x) hb
  have hpx : resolvent B lam x - x = -(lam • yosidaApprox B lam x) := by
    rw [yosidaApprox_apply, smul_inv_smul₀ hlam.ne']; abel
  rw [hpx, inner_neg_left, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq,
    neg_nonneg] at hmono
  have hsq : ‖yosidaApprox B lam x‖ ^ 2 ≤ ⟪yosidaApprox B lam x, b⟫_ℝ := by
    linarith [nonpos_of_mul_nonpos_right hmono hlam]
  have hcs := hsq.trans (real_inner_le_norm (yosidaApprox B lam x) b)
  rcases eq_or_lt_of_le (norm_nonneg (yosidaApprox B lam x)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg b
  · nlinarith

private lemma yosidaFlow_norm_sub_le {B : H → Set H} (hB : IsMaximalMonotone B)
    {ω : ℝ} (hω : 0 ≤ ω) {lam : ℝ} (hlam : 0 < lam) (x y : H) {t : ℝ} (ht : 0 ≤ t) :
    ‖ODE.globalSolution (yosidaDrift B ω lam) (lipschitzWith_yosidaDrift hB hω hlam) x t -
      ODE.globalSolution (yosidaDrift B ω lam) (lipschitzWith_yosidaDrift hB hω hlam) y t‖ ≤
      Real.exp (ω * t) * ‖x - y‖ := by
  set hLip := lipschitzWith_yosidaDrift hB hω hlam
  let d : ℝ → H := fun r ↦
    ODE.globalSolution (yosidaDrift B ω lam) hLip x r -
      ODE.globalSolution (yosidaDrift B ω lam) hLip y r
  let d' : ℝ → H := fun r ↦
    yosidaDrift B ω lam (ODE.globalSolution (yosidaDrift B ω lam) hLip x r) -
      yosidaDrift B ω lam (ODE.globalSolution (yosidaDrift B ω lam) hLip y r)
  have hd_cont : Continuous d :=
    (ODE.continuous_globalSolution_apply _ hLip x).sub
      (ODE.continuous_globalSolution_apply _ hLip y)
  have hd'_cont : Continuous d' :=
    (hLip.continuous.comp (ODE.continuous_globalSolution_apply _ hLip x)).sub
      (hLip.continuous.comp (ODE.continuous_globalSolution_apply _ hLip y))
  have hd_sq_deriv (r : ℝ) : HasDerivAt (fun s ↦ ‖d s‖ ^ 2) (2 * ⟪d' r, d r⟫_ℝ) r := by
    have hd_r : HasDerivAt d (d' r) r :=
      (ODE.hasDerivAt_globalSolution _ hLip x r).sub (ODE.hasDerivAt_globalSolution _ hLip y r)
    have hinn := hd_r.inner ℝ hd_r
    simp only [real_inner_self_eq_norm_sq] at hinn
    convert hinn using 1
    rw [real_inner_comm (d r) (d' r)]; ring
  have hgron (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      ‖d s‖ ^ 2 ≤ ‖x - y‖ ^ 2 + (2 * ω) * ∫ r in (0 : ℝ)..s, ‖d r‖ ^ 2 := by
    have hi_lhs : IntervalIntegrable (fun r ↦ 2 * ⟪d' r, d r⟫_ℝ) volume 0 s :=
      (continuous_const.mul (hd'_cont.inner hd_cont)).intervalIntegrable 0 s
    have hi_rhs : IntervalIntegrable (fun r ↦ (2 * ω) * ‖d r‖ ^ 2) volume 0 s :=
      (continuous_const.mul (hd_cont.norm.pow 2)).intervalIntegrable 0 s
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd_sq_deriv r) hi_lhs
    have hd0 : d 0 = x - y := by
      dsimp only [d]; rw [ODE.globalSolution_zero, ODE.globalSolution_zero]
    rw [hd0] at hftc
    have hmono_int := intervalIntegral.integral_mono_on hs.1 hi_lhs hi_rhs fun r _ ↦ by
      have hdiss := inner_yosidaDrift_sub_le (ω := ω) hB hlam
        (ODE.globalSolution (yosidaDrift B ω lam) hLip x r)
        (ODE.globalSolution (yosidaDrift B ω lam) hLip y r)
      dsimp only [d, d']
      linarith
    rw [hftc, intervalIntegral.integral_const_mul] at hmono_int
    linarith
  have hsq := TauCeti.le_mul_exp_of_le_add_mul_integral
    (φ := fun s ↦ ‖d s‖ ^ 2) (hd_cont.norm.pow 2).continuousOn (by positivity) hgron t
    ⟨ht, le_rfl⟩
  rw [sub_zero] at hsq
  have hrhs : ‖x - y‖ ^ 2 * Real.exp (2 * ω * t) = (Real.exp (ω * t) * ‖x - y‖) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]; ring_nf
  rw [hrhs] at hsq
  simpa [d, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity :
    0 ≤ Real.exp (ω * t) * ‖x - y‖)] using Real.sqrt_le_sqrt hsq

private lemma yosidaFlow_norm_drift_le {B : H → Set H} (hB : IsMaximalMonotone B)
    {ω : ℝ} (hω : 0 ≤ ω) {lam : ℝ} (hlam : 0 < lam) (u₀ : H) {t : ℝ} (ht : 0 ≤ t) :
    ‖yosidaDrift B ω lam
      (ODE.globalSolution (yosidaDrift B ω lam) (lipschitzWith_yosidaDrift hB hω hlam) u₀ t)‖ ≤
      Real.exp (ω * t) * ‖yosidaDrift B ω lam u₀‖ := by
  set hLip := lipschitzWith_yosidaDrift hB hω hlam
  let u_lam : ℝ → H := ODE.globalSolution (yosidaDrift B ω lam) hLip u₀
  have hsub_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono 0 fun _ (hx : 0 < _) ↦ hx.ne'
  have hd_t : HasDerivAt u_lam (yosidaDrift B ω lam (u_lam t)) t :=
    ODE.hasDerivAt_globalSolution _ hLip u₀ t
  have hd_0 : HasDerivAt u_lam (yosidaDrift B ω lam u₀) 0 := by
    simpa [u_lam] using ODE.hasDerivAt_globalSolution _ hLip u₀ 0
  have hlim_lhs : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (u_lam (t + h) - u_lam t)‖)
      (𝓝[>] 0) (𝓝 ‖yosidaDrift B ω lam (u_lam t)‖) :=
    ((hasDerivAt_iff_tendsto_slope_zero.mp hd_t).mono_left hsub_nhds).norm
  have hlim_rhs : Tendsto (fun h : ℝ ↦ Real.exp (ω * t) * ‖h⁻¹ • (u_lam (0 + h) - u_lam 0)‖)
      (𝓝[>] 0) (𝓝 (Real.exp (ω * t) * ‖yosidaDrift B ω lam u₀‖)) :=
    (((hasDerivAt_iff_tendsto_slope_zero.mp hd_0).mono_left hsub_nhds).norm).const_mul _
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (Filter.Eventually.mono self_mem_nhdsWithin fun h hh ↦ ?_)
  have hh_pos : 0 < h := hh
  have hadd : u_lam (t + h) = ODE.globalSolution (yosidaDrift B ω lam) hLip (u_lam h) t := by
    dsimp only [u_lam]
    rw [add_comm t h, ODE.globalSolution_add]
  dsimp only
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le), zero_add, hadd,
    show u_lam 0 = u₀ from ODE.globalSolution_zero _ hLip u₀, ← mul_left_comm]
  exact mul_le_mul_of_nonneg_left (yosidaFlow_norm_sub_le hB hω hlam (u_lam h) u₀ ht)
    (inv_nonneg.mpr hh_pos.le)

/-- **Kōmura–Kato Strong Evolution Theorem**: if `H` is a real Hilbert space, `0 ≤ ω`,
`opAdd A (ofFun fun x ↦ ω • x)` is maximally monotone, `(A u₀).Nonempty`, and `0 < T`, then
there exists a unique strong evolution solution `U : C(Set.Icc 0 T, H)` on `[0, T]` to
$u'(t) + A(u(t)) \ni 0$, $u(0) = u_0$. -/
theorem existsUnique_isStrongEvolutionSolution {A : H → Set H} {ω : ℝ} (hω : 0 ≤ ω)
    (hB : IsMaximalMonotone (opAdd A (ofFun fun x ↦ ω • x)))
    {u₀ : H} (hu₀ : (A u₀).Nonempty) {T : ℝ} (hT : 0 < T) :
    ∃! U : C(Set.Icc 0 T, H), IsStrongEvolutionSolution A u₀ hT.le U := by
  set B : H → Set H := opAdd A (ofFun fun x ↦ ω • x)
  obtain ⟨v₀, hv₀⟩ := hu₀
  let b₀ : H := v₀ + ω • u₀
  have hb₀ : b₀ ∈ B u₀ := ⟨v₀, hv₀, ω • u₀, rfl, rfl⟩
  let M₀ : ℝ := ‖b₀‖ + ω * ‖u₀‖
  have hM₀_nn : 0 ≤ M₀ := by positivity
  let M_T : ℝ := Real.exp (ω * T) * M₀
  have hM_T_nn : 0 ≤ M_T := by positivity
  let R_T : ℝ := ‖u₀‖ + T * M_T
  let C_B : ℝ := ω * R_T + M_T
  have hC_B_nn : 0 ≤ C_B := by positivity
  let uLam (lam : ℝ) (hlam : 0 < lam) : ℝ → H :=
    ODE.globalSolution (yosidaDrift B ω lam) (lipschitzWith_yosidaDrift hB hω hlam) u₀
  -- Step 1: Uniform bounds on `u_λ'`, `u_λ`, `B_λ(u_λ)`, and `J_λ(u_λ) - u_λ` for all `λ > 0`.
  have hdrift_u₀ (lam : ℝ) (hlam : 0 < lam) : ‖yosidaDrift B ω lam u₀‖ ≤ M₀ := by
    calc ‖-yosidaApprox B lam u₀ + ω • u₀‖
        ≤ ‖-yosidaApprox B lam u₀‖ + ‖ω • u₀‖ := norm_add_le _ _
      _ = ‖yosidaApprox B lam u₀‖ + ω * ‖u₀‖ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg hω]
      _ ≤ ‖b₀‖ + ω * ‖u₀‖ := add_le_add_left (norm_yosidaApprox_le_of_mem hB hlam hb₀) _
  have huLam_deriv_le (lam : ℝ) (hlam : 0 < lam) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ‖yosidaDrift B ω lam (uLam lam hlam t)‖ ≤ M_T := by
    calc ‖yosidaDrift B ω lam (uLam lam hlam t)‖
        ≤ Real.exp (ω * t) * ‖yosidaDrift B ω lam u₀‖ :=
          yosidaFlow_norm_drift_le hB hω hlam u₀ ht.1
      _ ≤ Real.exp (ω * T) * M₀ :=
          mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hω))
            (hdrift_u₀ lam hlam) (norm_nonneg _) (Real.exp_pos _).le
  have huLam_lip (lam : ℝ) (hlam : 0 < lam) :
      LipschitzOnWith ⟨M_T, hM_T_nn⟩ (uLam lam hlam) (Set.Icc 0 T) := by
    refine (convex_Icc 0 T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun t ↦ yosidaDrift B ω lam (uLam lam hlam t))
      (fun t _ ↦ (ODE.hasDerivAt_globalSolution _ _ u₀ t).hasDerivWithinAt)
      fun t ht ↦ ?_
    exact_mod_cast huLam_deriv_le lam hlam t ht
  have huLam_norm_le (lam : ℝ) (hlam : 0 < lam) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ‖uLam lam hlam t‖ ≤ R_T := by
    have hdist : dist (uLam lam hlam t) (uLam lam hlam 0) ≤ M_T * dist t 0 :=
      (huLam_lip lam hlam).dist_le_mul t ht 0 (Set.left_mem_Icc.mpr hT.le)
    rw [dist_eq_norm, dist_eq_norm, sub_zero, Real.norm_of_nonneg ht.1,
      show uLam lam hlam 0 = u₀ from ODE.globalSolution_zero _ _ u₀] at hdist
    have htM : M_T * t ≤ T * M_T := by
      simpa [mul_comm] using mul_le_mul_of_nonneg_left ht.2 hM_T_nn
    dsimp only [R_T]
    linarith [norm_sub_norm_le (uLam lam hlam t) u₀]
  have hyos_le (lam : ℝ) (hlam : 0 < lam) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ‖yosidaApprox B lam (uLam lam hlam t)‖ ≤ C_B := by
    have heq : yosidaApprox B lam (uLam lam hlam t) =
        ω • uLam lam hlam t - yosidaDrift B ω lam (uLam lam hlam t) := by
      dsimp only [yosidaDrift]; abel
    rw [heq]
    calc ‖ω • uLam lam hlam t - yosidaDrift B ω lam (uLam lam hlam t)‖
        ≤ ‖ω • uLam lam hlam t‖ + ‖yosidaDrift B ω lam (uLam lam hlam t)‖ := norm_sub_le _ _
      _ = ω * ‖uLam lam hlam t‖ + ‖yosidaDrift B ω lam (uLam lam hlam t)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hω]
      _ ≤ ω * R_T + M_T := add_le_add
          (mul_le_mul_of_nonneg_left (huLam_norm_le lam hlam t ht) hω)
          (huLam_deriv_le lam hlam t ht)
  have hres_gap (lam : ℝ) (hlam : 0 < lam) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ‖resolvent B lam (uLam lam hlam t) - uLam lam hlam t‖ ≤ C_B * lam := by
    have hpx : resolvent B lam (uLam lam hlam t) - uLam lam hlam t =
        -(lam • yosidaApprox B lam (uLam lam hlam t)) := by
      rw [yosidaApprox_apply, smul_inv_smul₀ hlam.ne']; abel
    rw [hpx, norm_neg, norm_smul, Real.norm_of_nonneg hlam.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hyos_le lam hlam t ht) hlam.le
  -- Step 2: Uniform Cauchy estimate `‖u_λ t - u_μ t‖^2 ≤ C_cauchy * (λ + μ)` on `[0, T]`.
  let C_cauchy : ℝ := 2 * T * C_B ^ 2 * Real.exp (2 * ω * T)
  have hC_cauchy_nn : 0 ≤ C_cauchy := by positivity
  have hcauchy_est (lam μ : ℝ) (hlam : 0 < lam) (hμ : 0 < μ) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ‖uLam lam hlam t - uLam μ hμ t‖ ^ 2 ≤ C_cauchy * (lam + μ) := by
    let d : ℝ → H := fun r ↦ uLam lam hlam r - uLam μ hμ r
    let d' : ℝ → H := fun r ↦
      yosidaDrift B ω lam (uLam lam hlam r) - yosidaDrift B ω μ (uLam μ hμ r)
    have hd_cont : Continuous d :=
      (ODE.continuous_globalSolution_apply _ _ u₀).sub (ODE.continuous_globalSolution_apply _ _ u₀)
    have hd'_cont : Continuous d' :=
      ((lipschitzWith_yosidaDrift hB hω hlam).continuous.comp
        (ODE.continuous_globalSolution_apply _ _ u₀)).sub
      ((lipschitzWith_yosidaDrift hB hω hμ).continuous.comp
        (ODE.continuous_globalSolution_apply _ _ u₀))
    have hd_sq_deriv (r : ℝ) : HasDerivAt (fun s ↦ ‖d s‖ ^ 2) (2 * ⟪d' r, d r⟫_ℝ) r := by
      have hd_r : HasDerivAt d (d' r) r :=
        (ODE.hasDerivAt_globalSolution _ _ u₀ r).sub (ODE.hasDerivAt_globalSolution _ _ u₀ r)
      have hinn := hd_r.inner ℝ hd_r
      simp only [real_inner_self_eq_norm_sq] at hinn
      convert hinn using 1
      rw [real_inner_comm (d r) (d' r)]; ring
    have hpt_ineq (r : ℝ) (hr : r ∈ Set.Icc 0 T) :
        2 * ⟪d' r, d r⟫_ℝ ≤ 2 * C_B ^ 2 * (lam + μ) + 2 * ω * ‖d r‖ ^ 2 := by
      set yL : H := yosidaApprox B lam (uLam lam hlam r)
      set yM : H := yosidaApprox B μ (uLam μ hμ r)
      set xL : H := resolvent B lam (uLam lam hlam r)
      set xM : H := resolvent B μ (uLam μ hμ r)
      have hmB : 0 ≤ ⟪xL - xM, yL - yM⟫_ℝ := hB.isSetMonotone
        (yosidaApprox_mem_resolvent hB hlam _) (yosidaApprox_mem_resolvent hB hμ _)
      have hdecomp : d r = (xL - xM) + (lam • yL - μ • yM) := by
        have hL : uLam lam hlam r = xL + lam • yL := by
          dsimp only [xL, yL]; rw [yosidaApprox_apply, smul_inv_smul₀ hlam.ne']; abel
        have hM : uLam μ hμ r = xM + μ • yM := by
          dsimp only [xM, yM]; rw [yosidaApprox_apply, smul_inv_smul₀ hμ.ne']; abel
        dsimp only [d]; rw [hL, hM]; abel
      have hd'_eq : d' r = -(yL - yM) + ω • d r := by
        dsimp only [d', d, yosidaDrift, yL, yM]; rw [smul_sub]; abel
      have hy_inner : -⟪yL - yM, lam • yL - μ • yM⟫_ℝ ≤ C_B ^ 2 * (lam + μ) := by
        have hexp : -⟪yL - yM, lam • yL - μ • yM⟫_ℝ =
            -lam * ‖yL‖ ^ 2 - μ * ‖yM‖ ^ 2 + (lam + μ) * ⟪yL, yM⟫_ℝ := by
          rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
            real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm yM yL]
          ring
        have hcs : ⟪yL, yM⟫_ℝ ≤ C_B ^ 2 := by
          calc ⟪yL, yM⟫_ℝ ≤ ‖yL‖ * ‖yM‖ := real_inner_le_norm yL yM
            _ ≤ C_B * C_B := mul_le_mul (hyos_le lam hlam r hr) (hyos_le μ hμ r hr)
                (norm_nonneg _) hC_B_nn
            _ = C_B ^ 2 := (sq C_B).symm
        rw [hexp]
        have h1 : 0 ≤ lam * ‖yL‖ ^ 2 := by positivity
        have h2 : 0 ≤ μ * ‖yM‖ ^ 2 := by positivity
        have h3 : (lam + μ) * ⟪yL, yM⟫_ℝ ≤ (lam + μ) * C_B ^ 2 :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
        linarith
      have htot : ⟪d' r, d r⟫_ℝ =
          -⟪xL - xM, yL - yM⟫_ℝ - ⟪yL - yM, lam • yL - μ • yM⟫_ℝ + ω * ‖d r‖ ^ 2 := by
        rw [hd'_eq, inner_add_left, inner_neg_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq]
        rw [hdecomp, inner_add_right, real_inner_comm (yL - yM) (xL - xM), ← hdecomp]
        ring
      linarith
    have hgron (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
        ‖d s‖ ^ 2 ≤ 2 * T * C_B ^ 2 * (lam + μ) + (2 * ω) * ∫ r in (0 : ℝ)..s, ‖d r‖ ^ 2 := by
      have hi1 : IntervalIntegrable (fun r ↦ 2 * ⟪d' r, d r⟫_ℝ) volume 0 s :=
        (continuous_const.mul (hd'_cont.inner hd_cont)).intervalIntegrable 0 s
      have hi2 : IntervalIntegrable (fun r ↦ (2 * ω) * ‖d r‖ ^ 2) volume 0 s :=
        (continuous_const.mul (hd_cont.norm.pow 2)).intervalIntegrable 0 s
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd_sq_deriv r) hi1
      have hd0 : ‖d 0‖ ^ 2 = 0 := by
        dsimp only [d, uLam]
        rw [ODE.globalSolution_zero, ODE.globalSolution_zero, sub_self, norm_zero, sq, zero_mul]
      rw [hd0, sub_zero] at hftc
      have hmono_int := intervalIntegral.integral_mono_on hs.1 hi1
        (intervalIntegrable_const.add hi2) fun r hr ↦ hpt_ineq r ⟨hr.1, hr.2.trans hs.2⟩
      rw [hftc, intervalIntegral.integral_add intervalIntegrable_const hi2,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        intervalIntegral.integral_const_mul] at hmono_int
      have hsT : s * (2 * C_B ^ 2 * (lam + μ)) ≤ 2 * T * C_B ^ 2 * (lam + μ) := by
        have hnn : 0 ≤ 2 * C_B ^ 2 * (lam + μ) := by positivity
        linarith [mul_le_mul_of_nonneg_right hs.2 hnn]
      linarith
    have hres := TauCeti.le_mul_exp_of_le_add_mul_integral
      (φ := fun s ↦ ‖d s‖ ^ 2) (hd_cont.norm.pow 2).continuousOn (by positivity) hgron t ht
    rw [sub_zero] at hres
    refine hres.trans ?_
    have hexp : Real.exp (2 * ω * t) ≤ Real.exp (2 * ω * T) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2])
    calc 2 * T * C_B ^ 2 * (lam + μ) * Real.exp (2 * ω * t)
        ≤ 2 * T * C_B ^ 2 * (lam + μ) * Real.exp (2 * ω * T) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = C_cauchy * (lam + μ) := by dsimp only [C_cauchy]; ring
  -- Step 3: Uniform limit `U : C(Set.Icc 0 T, H)` along `λ_n = (n + 1)⁻¹`.
  let lamSeq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hlamSeq_pos (n : ℕ) : 0 < lamSeq n := inv_pos.mpr (by positivity)
  have hlamSeq_tendsto : Tendsto lamSeq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let Un : ℕ → C(Set.Icc 0 T, H) := fun n ↦
    ⟨fun t ↦ uLam (lamSeq n) (hlamSeq_pos n) (t : ℝ),
      (ODE.continuous_globalSolution_apply _ _ u₀).comp continuous_subtype_val⟩
  have hUn_cauchy : CauchySeq Un := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hmul0 : Tendsto (fun N : ℕ ↦ C_cauchy * (2 * lamSeq N)) atTop (𝓝 0) := by
      simpa using (hlamSeq_tendsto.const_mul 2).const_mul C_cauchy
    have hlim0 : Tendsto (fun N : ℕ ↦ √(C_cauchy * (2 * lamSeq N))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hmul0
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim0) ε hε
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hN_lt : √(C_cauchy * (2 * lamSeq N)) < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hN N le_rfl
    have hdist_le : dist (Un n) (Un m) ≤ √(C_cauchy * (2 * lamSeq N)) := by
      rw [ContinuousMap.dist_le (Real.sqrt_nonneg _)]
      intro t
      rw [dist_eq_norm]
      have hsq := hcauchy_est (lamSeq n) (lamSeq m) (hlamSeq_pos n) (hlamSeq_pos m) (t : ℝ) t.2
      have hlam_le : lamSeq n + lamSeq m ≤ 2 * lamSeq N := by
        have hn' : lamSeq n ≤ lamSeq N :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        have hm' : lamSeq m ≤ lamSeq N :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
        linarith
      have hsq' : ‖Un n t - Un m t‖ ^ 2 ≤ C_cauchy * (2 * lamSeq N) :=
        hsq.trans (mul_le_mul_of_nonneg_left hlam_le hC_cauchy_nn)
      simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq'
    exact lt_of_le_of_lt hdist_le hN_lt
  obtain ⟨U, hUn_lim⟩ := cauchySeq_tendsto_of_complete hUn_cauchy
  have hUn_pt (t : Set.Icc 0 T) : Tendsto (fun n ↦ Un n t) atTop (𝓝 (U t)) := by
    rw [Metric.tendsto_atTop] at hUn_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hUn_lim ε hε
    exact ⟨N, fun n hn ↦ lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist t) (hN n hn)⟩
  have hU_zero : U ⟨0, Set.left_mem_Icc.mpr hT.le⟩ = u₀ := by
    refine tendsto_nhds_unique (hUn_pt ⟨0, Set.left_mem_Icc.mpr hT.le⟩) ?_
    exact tendsto_const_nhds.congr fun n ↦ (ODE.globalSolution_zero _ _ u₀).symm
  -- Step 4: Pointwise domain membership `∀ t : Set.Icc 0 T, (A (U t)).Nonempty`.
  have hU_dom (t : Set.Icc 0 T) : (A (U t)).Nonempty := by
    let xn : ℕ → H := fun n ↦ resolvent B (lamSeq n) (Un n t)
    let yn : ℕ → H := fun n ↦ yosidaApprox B (lamSeq n) (Un n t)
    have hyn_mem (n : ℕ) : yn n ∈ B (xn n) := yosidaApprox_mem_resolvent hB (hlamSeq_pos n) _
    have hyn_bd (n : ℕ) : ‖yn n‖ ≤ C_B := hyos_le (lamSeq n) (hlamSeq_pos n) (t : ℝ) t.2
    have hsum0 : Tendsto (fun n ↦ C_B * lamSeq n + ‖Un n t - U t‖) atTop (𝓝 0) := by
      simpa using (hlamSeq_tendsto.const_mul C_B).add
        (tendsto_iff_norm_sub_tendsto_zero.mp (hUn_pt t))
    have hxn_lim : Tendsto xn atTop (𝓝 (U t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum0
      calc ‖xn n - U t‖
          ≤ ‖xn n - Un n t‖ + ‖Un n t - U t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ C_B * lamSeq n + ‖Un n t - U t‖ :=
            add_le_add_left (hres_gap (lamSeq n) (hlamSeq_pos n) (t : ℝ) t.2) _
    obtain ⟨yStar, -, φSub, hφSub, hyn_weak⟩ :=
      TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded hyn_bd
    have hyStar_mem : yStar ∈ B (U t) :=
      hB.mem_of_tendsto_of_tendsto_toWeakSpace
        (hxn_lim.comp hφSub.tendsto_atTop) hyn_weak (fun k ↦ hyn_mem (φSub k))
    obtain ⟨aStar, haStar, _, rfl, _⟩ := hyStar_mem
    exact ⟨aStar, haStar⟩
  -- Step 5: Lipschitz regularity of `U ∘ projIcc`, weak derivative `U'`, and a.e. inclusion.
  let uExt : ℝ → H := U ∘ Set.projIcc 0 T hT.le
  have huExt_lip : LipschitzOnWith ⟨M_T, hM_T_nn⟩ uExt (Set.Icc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    simp only [uExt, Function.comp_apply,
      Set.projIcc_of_mem hT.le hs, Set.projIcc_of_mem hT.le ht]
    refine le_of_tendsto ((hUn_pt ⟨s, hs⟩).dist (hUn_pt ⟨t, ht⟩))
      (Eventually.of_forall fun n ↦ ?_)
    exact (huLam_lip (lamSeq n) (hlamSeq_pos n)).dist_le_mul s hs t ht
  obtain ⟨U', hU'_lp, -, hU'_weak, hU'_deriv, -⟩ :=
    lipschitzOnWith_exists_hasWeakLineDerivOn hT huExt_lip
  have hsub_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono 0 fun _ (hx : 0 < _) ↦ hx.ne'
  have hU_norm (r : ℝ) (hr : r ∈ Set.Icc 0 T) : ‖uExt r‖ ≤ R_T := by
    simp only [uExt, Function.comp_apply, Set.projIcc_of_mem hT.le hr]
    exact le_of_tendsto (hUn_pt ⟨r, hr⟩).norm
      (Eventually.of_forall fun k ↦ huLam_norm_le (lamSeq k) (hlamSeq_pos k) r hr)
  have hU'_incl : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), -U' t ∈ A (uExt t) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hU'_deriv] with t₀ ht₀_deriv ht₀_mem
    have hd_t₀ : HasDerivAt uExt (U' t₀) t₀ := ht₀_deriv ht₀_mem
    have hmem_B : -U' t₀ + ω • uExt t₀ ∈ B (uExt t₀) := by
      refine hB.mem_of_monotone fun z w hw ↦ ?_
      have hineq_h (h : ℝ) (hh : h ∈ Set.Ioo 0 (T - t₀)) :
          (1 / 2 : ℝ) * (‖uExt (t₀ + h) - z‖ ^ 2 - ‖uExt t₀ - z‖ ^ 2) ≤
            ∫ r in t₀..(t₀ + h), ⟪uExt r - z, ω • uExt r - w⟫_ℝ := by
        have ht₀_le : t₀ ≤ t₀ + h := by linarith [hh.1]
        have ht₀h_Icc : t₀ + h ∈ Set.Icc 0 T := ⟨by linarith [ht₀_mem.1, hh.1], by linarith [hh.2]⟩
        have ht₀_Icc : t₀ ∈ Set.Icc 0 T := Ioo_subset_Icc_self ht₀_mem
        have hn_ineq (n : ℕ) :
            (1 / 2 : ℝ) *
              (‖Un n ⟨t₀ + h, ht₀h_Icc⟩ - z‖ ^ 2 - ‖Un n ⟨t₀, ht₀_Icc⟩ - z‖ ^ 2) ≤
              h * C_B * (C_B + ‖w‖) * lamSeq n +
                ∫ r in t₀..(t₀ + h),
                  ⟪uLam (lamSeq n) (hlamSeq_pos n) r - z,
                    ω • uLam (lamSeq n) (hlamSeq_pos n) r - w⟫_ℝ := by
          let un := uLam (lamSeq n) (hlamSeq_pos n)
          have hun_cont : Continuous un := ODE.continuous_globalSolution_apply _ _ u₀
          have hun_deriv (r : ℝ) :
              HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖un s - z‖ ^ 2)
                ⟪un r - z, yosidaDrift B ω (lamSeq n) (un r)⟫_ℝ r := by
            have hd1 : HasDerivAt (fun s ↦ un s - z) (yosidaDrift B ω (lamSeq n) (un r)) r :=
              (ODE.hasDerivAt_globalSolution _ _ u₀ r).sub_const z
            have hinn := (hd1.inner ℝ hd1).const_mul (1 / 2 : ℝ)
            simp only [real_inner_self_eq_norm_sq] at hinn
            convert hinn using 1
            rw [real_inner_comm (yosidaDrift B ω (lamSeq n) (un r)) (un r - z)]; ring
          have hi_un1 : IntervalIntegrable
              (fun r ↦ ⟪un r - z, yosidaDrift B ω (lamSeq n) (un r)⟫_ℝ) volume t₀ (t₀ + h) :=
            ((hun_cont.sub continuous_const).inner
              ((lipschitzWith_yosidaDrift hB hω (hlamSeq_pos n)).continuous.comp
                hun_cont)).intervalIntegrable t₀ (t₀ + h)
          have hi_un2 : IntervalIntegrable
              (fun r ↦ ⟪un r - z, ω • un r - w⟫_ℝ) volume t₀ (t₀ + h) :=
            ((hun_cont.sub continuous_const).inner
              ((continuous_const.smul hun_cont).sub continuous_const)).intervalIntegrable
              t₀ (t₀ + h)
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hun_deriv r) hi_un1
          have hpt (r : ℝ) (hr : r ∈ Set.Icc t₀ (t₀ + h)) :
              ⟪un r - z, yosidaDrift B ω (lamSeq n) (un r)⟫_ℝ ≤
                C_B * (C_B + ‖w‖) * lamSeq n + ⟪un r - z, ω • un r - w⟫_ℝ := by
            have hrT : r ∈ Set.Icc 0 T := ⟨ht₀_Icc.1.trans hr.1, hr.2.trans ht₀h_Icc.2⟩
            set xnr := resolvent B (lamSeq n) (un r)
            set ynr := yosidaApprox B (lamSeq n) (un r)
            have hmB : 0 ≤ ⟪xnr - z, ynr - w⟫_ℝ :=
              hB.isSetMonotone (yosidaApprox_mem_resolvent hB (hlamSeq_pos n) _) hw
            have hsplit : ⟪un r - z, yosidaDrift B ω (lamSeq n) (un r)⟫_ℝ =
                -⟪xnr - z, ynr - w⟫_ℝ - ⟪un r - xnr, ynr - w⟫_ℝ +
                  ⟪un r - z, ω • un r - w⟫_ℝ := by
              dsimp only [yosidaDrift, ynr]
              have h1 : ⟪un r - z, -ynr + ω • un r⟫_ℝ =
                  -⟪un r - z, ynr - w⟫_ℝ + ⟪un r - z, ω • un r - w⟫_ℝ := by
                rw [← inner_neg_right, ← inner_add_right]; congr 1; abel
              have h2 : ⟪un r - z, ynr - w⟫_ℝ =
                  ⟪un r - xnr, ynr - w⟫_ℝ + ⟪xnr - z, ynr - w⟫_ℝ := by
                rw [← inner_add_left, sub_add_sub_cancel]
              linarith
            have herr : -⟪un r - xnr, ynr - w⟫_ℝ ≤ C_B * (C_B + ‖w‖) * lamSeq n := by
              calc -⟪un r - xnr, ynr - w⟫_ℝ
                  ≤ |⟪un r - xnr, ynr - w⟫_ℝ| := neg_le_abs _
                _ ≤ ‖un r - xnr‖ * ‖ynr - w‖ := abs_real_inner_le_norm _ _
                _ ≤ (C_B * lamSeq n) * (C_B + ‖w‖) := by
                    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
                    · rw [norm_sub_rev]; exact hres_gap (lamSeq n) (hlamSeq_pos n) r hrT
                    · exact (norm_sub_le ynr w).trans
                        (add_le_add_left (hyos_le (lamSeq n) (hlamSeq_pos n) r hrT) _)
                _ = C_B * (C_B + ‖w‖) * lamSeq n := by ring
            linarith
          have hmono_int := intervalIntegral.integral_mono_on ht₀_le hi_un1
            (intervalIntegrable_const.add hi_un2) hpt
          rw [hftc, intervalIntegral.integral_add intervalIntegrable_const hi_un2,
            intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hmono_int
          simpa [Un, un, mul_sub, mul_assoc] using hmono_int
        have hlim_lhs : Tendsto
            (fun n ↦ (1 / 2 : ℝ) *
              (‖Un n ⟨t₀ + h, ht₀h_Icc⟩ - z‖ ^ 2 - ‖Un n ⟨t₀, ht₀_Icc⟩ - z‖ ^ 2))
            atTop (𝓝 ((1 / 2 : ℝ) * (‖uExt (t₀ + h) - z‖ ^ 2 - ‖uExt t₀ - z‖ ^ 2))) := by
          simp only [uExt, Function.comp_apply,
            Set.projIcc_of_mem hT.le ht₀h_Icc, Set.projIcc_of_mem hT.le ht₀_Icc]
          exact (((((hUn_pt ⟨t₀ + h, ht₀h_Icc⟩).sub tendsto_const_nhds).norm.pow 2).sub
            (((hUn_pt ⟨t₀, ht₀_Icc⟩).sub tendsto_const_nhds).norm.pow 2)).const_mul _)
        have hlim_int : Tendsto
            (fun n ↦ ∫ r in t₀..(t₀ + h),
              ⟪uLam (lamSeq n) (hlamSeq_pos n) r - z,
                ω • uLam (lamSeq n) (hlamSeq_pos n) r - w⟫_ℝ)
            atTop (𝓝 (∫ r in t₀..(t₀ + h), ⟪uExt r - z, ω • uExt r - w⟫_ℝ)) := by
          have huExt_c : Continuous uExt := U.continuous.comp continuous_projIcc
          let M_unif : ℝ := ω * (R_T + ‖z‖) + (ω * R_T + ‖w‖)
          have hM_nn : 0 ≤ M_unif := by positivity
          rw [tendsto_iff_norm_sub_tendsto_zero]
          have hd0 : Tendsto (fun n ↦ (M_unif * h) * dist (Un n) U) atTop (𝓝 0) := by
            simpa using (tendsto_iff_dist_tendsto_zero.mp hUn_lim).const_mul (M_unif * h)
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hd0
          have hi1 : IntervalIntegrable
              (fun r ↦ ⟪uLam (lamSeq n) (hlamSeq_pos n) r - z,
                ω • uLam (lamSeq n) (hlamSeq_pos n) r - w⟫_ℝ) volume t₀ (t₀ + h) :=
            (((ODE.continuous_globalSolution_apply _ _ u₀).sub continuous_const).inner
              ((continuous_const.smul (ODE.continuous_globalSolution_apply _ _ u₀)).sub
                continuous_const)).intervalIntegrable t₀ (t₀ + h)
          have hi2 : IntervalIntegrable (fun r ↦ ⟪uExt r - z, ω • uExt r - w⟫_ℝ)
              volume t₀ (t₀ + h) :=
            ((huExt_c.sub continuous_const).inner
              ((continuous_const.smul huExt_c).sub continuous_const)).intervalIntegrable
              t₀ (t₀ + h)
          rw [← intervalIntegral.integral_sub hi1 hi2]
          refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_unif * dist (Un n) U)
            fun r hr ↦ ?_).trans_eq (by rw [add_sub_cancel_left, abs_of_pos hh.1]; ring)
          have hrIoc : r ∈ Set.Ioc t₀ (t₀ + h) := by rwa [uIoc_of_le ht₀_le] at hr
          have hrIcc : r ∈ Set.Icc 0 T := ⟨ht₀_Icc.1.trans hrIoc.1.le, hrIoc.2.trans ht₀h_Icc.2⟩
          set a1 := uLam (lamSeq n) (hlamSeq_pos n) r
          set a2 := uExt r
          have ha_diff : ‖a1 - a2‖ ≤ dist (Un n) U := by
            simp only [a2, uExt, Function.comp_apply, Set.projIcc_of_mem hT.le hrIcc,
              ← dist_eq_norm]
            exact ContinuousMap.dist_apply_le_dist (f := Un n) (g := U) ⟨r, hrIcc⟩
          have hrew : ⟪a1 - z, ω • a1 - w⟫_ℝ - ⟪a2 - z, ω • a2 - w⟫_ℝ =
              ⟪a1 - z, ω • (a1 - a2)⟫_ℝ + ⟪a1 - a2, ω • a2 - w⟫_ℝ := by
            have h1 : ⟪a1 - z, ω • a1 - w⟫_ℝ - ⟪a1 - z, ω • a2 - w⟫_ℝ =
                ⟪a1 - z, ω • (a1 - a2)⟫_ℝ := by
              rw [← inner_sub_right, sub_sub_sub_cancel_right, ← smul_sub]
            have h2 : ⟪a1 - z, ω • a2 - w⟫_ℝ - ⟪a2 - z, ω • a2 - w⟫_ℝ =
                ⟪a1 - a2, ω • a2 - w⟫_ℝ := by
              rw [← inner_sub_left, sub_sub_sub_cancel_right]
            linarith
          change ‖⟪a1 - z, ω • a1 - w⟫_ℝ - ⟪a2 - z, ω • a2 - w⟫_ℝ‖ ≤ M_unif * dist (Un n) U
          rw [hrew, Real.norm_eq_abs]
          calc |⟪a1 - z, ω • (a1 - a2)⟫_ℝ + ⟪a1 - a2, ω • a2 - w⟫_ℝ|
              ≤ ‖a1 - z‖ * ‖ω • (a1 - a2)‖ + ‖a1 - a2‖ * ‖ω • a2 - w‖ :=
                (abs_add_le _ _).trans
                  (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
            _ = (ω * ‖a1 - z‖ + ‖ω • a2 - w‖) * ‖a1 - a2‖ := by
                rw [norm_smul, Real.norm_of_nonneg hω]; ring
            _ ≤ M_unif * ‖a1 - a2‖ := by
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                have hb1 : ‖a1 - z‖ ≤ R_T + ‖z‖ := (norm_sub_le a1 z).trans
                  (add_le_add_left (huLam_norm_le (lamSeq n) (hlamSeq_pos n) r hrIcc) _)
                have hb2 : ‖ω • a2 - w‖ ≤ ω * R_T + ‖w‖ := by
                  calc ‖ω • a2 - w‖ ≤ ‖ω • a2‖ + ‖w‖ := norm_sub_le _ _
                    _ = ω * ‖a2‖ + ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hω]
                    _ ≤ ω * R_T + ‖w‖ :=
                        add_le_add_left (mul_le_mul_of_nonneg_left (hU_norm r hrIcc) hω) _
                dsimp only [M_unif]
                linarith [mul_le_mul_of_nonneg_left hb1 hω]
            _ ≤ M_unif * dist (Un n) U := mul_le_mul_of_nonneg_left ha_diff hM_nn
        have hlim_rhs : Tendsto
            (fun n ↦ h * C_B * (C_B + ‖w‖) * lamSeq n +
              ∫ r in t₀..(t₀ + h),
                ⟪uLam (lamSeq n) (hlamSeq_pos n) r - z,
                  ω • uLam (lamSeq n) (hlamSeq_pos n) r - w⟫_ℝ)
            atTop (𝓝 (∫ r in t₀..(t₀ + h), ⟪uExt r - z, ω • uExt r - w⟫_ℝ)) := by
          simpa using (hlamSeq_tendsto.const_mul (h * C_B * (C_B + ‖w‖))).add hlim_int
        exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hn_ineq)
      -- Divide by `h > 0` and let `h → 0⁺`.
      have hd_half : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖uExt s - z‖ ^ 2)
          ⟪uExt t₀ - z, U' t₀⟫_ℝ t₀ := by
        have hd_uz : HasDerivAt (fun s ↦ uExt s - z) (U' t₀) t₀ := hd_t₀.sub_const z
        have hinn := (hd_uz.inner ℝ hd_uz).const_mul (1 / 2 : ℝ)
        simp only [real_inner_self_eq_norm_sq] at hinn
        convert hinn using 1
        rw [real_inner_comm (U' t₀) (uExt t₀ - z)]; ring
      have hlim_q_lhs : Tendsto
          (fun h : ℝ ↦ h⁻¹ * ((1 / 2 : ℝ) * (‖uExt (t₀ + h) - z‖ ^ 2 - ‖uExt t₀ - z‖ ^ 2)))
          (𝓝[>] 0) (𝓝 ⟪uExt t₀ - z, U' t₀⟫_ℝ) :=
        ((hasDerivAt_iff_tendsto_slope_zero.mp hd_half).mono_left hsub_nhds).congr fun h ↦ by
          simp only [smul_eq_mul, mul_sub]
      let gCont : ℝ → ℝ := fun r ↦ ⟪uExt r - z, ω • uExt r - w⟫_ℝ
      have hgCont : Continuous gCont := by
        have hc : Continuous uExt := U.continuous.comp continuous_projIcc
        exact (hc.sub continuous_const).inner ((continuous_const.smul hc).sub continuous_const)
      have hd_prim : HasDerivAt (fun s : ℝ ↦ ∫ r in t₀..s, gCont r) (gCont t₀) t₀ :=
        (hgCont.integral_hasStrictDerivAt t₀ t₀).hasDerivAt
      have hlim_q_rhs : Tendsto
          (fun h : ℝ ↦ h⁻¹ * ∫ r in t₀..(t₀ + h), gCont r) (𝓝[>] 0) (𝓝 (gCont t₀)) :=
        ((hasDerivAt_iff_tendsto_slope_zero.mp hd_prim).mono_left hsub_nhds).congr fun h ↦ by
          simp only [intervalIntegral.integral_same, sub_zero, smul_eq_mul]
      have hslope_le : ⟪uExt t₀ - z, U' t₀⟫_ℝ ≤ gCont t₀ := by
        refine le_of_tendsto_of_tendsto hlim_q_lhs hlim_q_rhs ?_
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht₀_mem.2)] with h hh
        exact mul_le_mul_of_nonneg_left (hineq_h h hh) (inv_nonneg.mpr hh.1.le)
      dsimp only [gCont] at hslope_le
      rw [show (-U' t₀ + ω • uExt t₀) - w = -U' t₀ + (ω • uExt t₀ - w) by abel,
        inner_add_right, inner_neg_right]
      linarith
    obtain ⟨a, ha, _, rfl, ha_eq⟩ := hmem_B
    exact (add_right_cancel ha_eq) ▸ ha
  have hU_sol : IsStrongEvolutionSolution A u₀ hT.le U :=
    ⟨hU_zero, hU_dom, U', hU'_lp, hU'_weak, hU'_incl⟩
  exact ⟨U, hU_sol, fun V hV ↦ hV.unique hω hB.isSetMonotone hU_sol⟩

end KomuraKatoExistence

/-! ### Single-Valued Quasi-$m$-Accretive Specialization -/

section SingleValuedEvolution

/-- Strong evolution solution on `[0, T]` (`0 ≤ T`) of the single-valued Cauchy problem
$u'(t) + \mathcal{A}(u(t)) = 0$, $u(0) = u_0$ with domain `D`: `U(0) = u₀`, `U(t) ∈ D` for every
`t ∈ [0, T]`, and there exists a weak derivative `U' ∈ L^∞(0, T; H)` of `U ∘ Set.projIcc 0 T hT`
satisfying `U' t + 𝒜 (U (Set.projIcc 0 T hT t)) = 0` almost everywhere on `(0, T)`. -/
def IsStrongSingleValuedSolution {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (D : Set H) (𝒜 : H → H) (u₀ : H) {T : ℝ} (hT : 0 ≤ T) (U : C(Set.Icc 0 T, H)) : Prop :=
  U ⟨0, Set.left_mem_Icc.mpr hT⟩ = u₀ ∧
  (∀ t : Set.Icc 0 T, U t ∈ D) ∧
  ∃ U' : ℝ → H,
    MemLp U' ⊤ (volume.restrict (Set.Ioo 0 T)) ∧
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ (U ∘ Set.projIcc 0 T hT) U' 1 ∧
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), U' t + 𝒜 (U (Set.projIcc 0 T hT t)) = 0

/-- Definitional unfolding of `MonotoneOperator.IsStrongSingleValuedSolution`. -/
theorem isStrongSingleValuedSolution_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (D : Set H) (𝒜 : H → H) (u₀ : H) {T : ℝ} (hT : 0 ≤ T) (U : C(Set.Icc 0 T, H)) :
    IsStrongSingleValuedSolution D 𝒜 u₀ hT U ↔
      U ⟨0, Set.left_mem_Icc.mpr hT⟩ = u₀ ∧
      (∀ t : Set.Icc 0 T, U t ∈ D) ∧
      ∃ U' : ℝ → H,
        MemLp U' ⊤ (volume.restrict (Set.Ioo 0 T)) ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ (U ∘ Set.projIcc 0 T hT) U' 1 ∧
        ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), U' t + 𝒜 (U (Set.projIcc 0 T hT t)) = 0 := Iff.rfl

/-- Unfolding characterization of `MonotoneOperator.IsStrongSingleValuedSolution`. -/
@[simp, grind =]
theorem isStrongSingleValuedSolution_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {D : Set H} {𝒜 : H → H} {u₀ : H} {T : ℝ} {hT : 0 ≤ T} {U : C(Set.Icc 0 T, H)} :
    IsStrongSingleValuedSolution D 𝒜 u₀ hT U ↔
      U ⟨0, Set.left_mem_Icc.mpr hT⟩ = u₀ ∧
      (∀ t : Set.Icc 0 T, U t ∈ D) ∧
      ∃ U' : ℝ → H,
        MemLp U' ⊤ (volume.restrict (Set.Ioo 0 T)) ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩ (U ∘ Set.projIcc 0 T hT) U' 1 ∧
        ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), U' t + 𝒜 (U (Set.projIcc 0 T hT t)) = 0 := Iff.rfl

/-- Equivalence between `IsStrongSingleValuedSolution D 𝒜` and `IsStrongEvolutionSolution` for the
graph restriction `restrictedOp D 𝒜`. -/
theorem isStrongSingleValuedSolution_iff_restrictedOp {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {D : Set H} {𝒜 : H → H} {u₀ : H} {T : ℝ} {hT : 0 ≤ T} {U : C(Set.Icc 0 T, H)} :
    IsStrongSingleValuedSolution D 𝒜 u₀ hT U ↔
      IsStrongEvolutionSolution (restrictedOp D 𝒜) u₀ hT U := by
  simp only [isStrongSingleValuedSolution_iff, isStrongEvolutionSolution_iff,
    nonempty_restrictedOp_iff, mem_restrictedOp_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hdom ↦ exists_congr fun U' ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ Filter.eventually_congr
      (Eventually.of_forall fun t ↦ ?_)
  simp only [hdom (Set.projIcc 0 T hT t), true_and]
  exact ⟨fun h ↦ eq_neg_of_add_eq_zero_right h |>.symm, fun h ↦ by rw [← h, add_neg_cancel]⟩

/-- Exponential stability of strong single-valued evolution solutions under $\omega$-quasi-accretive
drift on $D$ (`0 ≤ ω`). -/
theorem norm_sub_le_of_isStrongSingleValuedSolution {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : Set H} {𝒜 : H → H} {ω : ℝ} (hω : 0 ≤ ω)
    (hacc : ∀ x ∈ D, ∀ y ∈ D, 0 ≤ ⟪𝒜 x - 𝒜 y, x - y⟫_ℝ + ω * ‖x - y‖ ^ 2)
    {u₁ u₂ : H} {T : ℝ} (hT : 0 ≤ T) {U₁ U₂ : C(Set.Icc 0 T, H)}
    (hU₁ : IsStrongSingleValuedSolution D 𝒜 u₁ hT U₁)
    (hU₂ : IsStrongSingleValuedSolution D 𝒜 u₂ hT U₂) (t : Set.Icc 0 T) :
    ‖U₁ t - U₂ t‖ ≤ Real.exp (ω * (t : ℝ)) * ‖u₁ - u₂‖ :=
  norm_sub_le_of_isStrongEvolutionSolution hω (isSetMonotone_shift_restrictedOp_of_accretive hacc)
    hT (isStrongSingleValuedSolution_iff_restrictedOp.mp hU₁)
    (isStrongSingleValuedSolution_iff_restrictedOp.mp hU₂) t

/-- **Single-valued Kōmura–Kato evolution theorem**: if `H` is a real Hilbert space, `0 ≤ ω`,
`𝒜` is `ω`-quasi-accretive on `D`, `𝒜 + lam • id` maps `D` onto `H` for some `lam > ω`, `u₀ ∈ D`,
and `0 < T`, then there exists a unique strong single-valued evolution solution on `[0, T]`. -/
theorem existsUnique_isStrongSingleValuedSolution {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {D : Set H} {𝒜 : H → H} {ω : ℝ} (hω : 0 ≤ ω)
    (hacc : ∀ x ∈ D, ∀ y ∈ D, 0 ≤ ⟪𝒜 x - 𝒜 y, x - y⟫_ℝ + ω * ‖x - y‖ ^ 2)
    (hsurj : ∃ lam > ω, ∀ f : H, ∃ x ∈ D, 𝒜 x + lam • x = f)
    {u₀ : H} (hu₀ : u₀ ∈ D) {T : ℝ} (hT : 0 < T) :
    ∃! U : C(Set.Icc 0 T, H), IsStrongSingleValuedSolution D 𝒜 u₀ hT.le U := by
  simp_rw [isStrongSingleValuedSolution_iff_restrictedOp]
  exact existsUnique_isStrongEvolutionSolution hω
    (isMaximalMonotone_shift_restrictedOp_of_accretive_surjective hacc hsurj)
    (nonempty_restrictedOp_iff.mpr hu₀) hT

end SingleValuedEvolution

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Active non-monotone quasi-$m$-accretive evolution witness**: on `ℝ`, the bistable cubic drift
`𝒜 x = x ^ 3 - x` is not monotone, yet is `1`-quasi-accretive with `(𝒜 + 2 • id) '' univ = univ`;
for every `u₀ : ℝ` and `0 < T` there exists a unique strong single-valued evolution solution on
`[0, T]`, which is nonconstant whenever `u₀ ^ 3 - u₀ ≠ 0`. -/
theorem existsUnique_bistableCubic_strongSingleValuedSolution (u₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    ¬ IsMonotoneOperator (fun x : ℝ ↦ x ^ 3 - x) ∧
    (∃! U : C(Set.Icc 0 T, ℝ),
      IsStrongSingleValuedSolution Set.univ (fun x : ℝ ↦ x ^ 3 - x) u₀ hT.le U) ∧
    (u₀ ^ 3 - u₀ ≠ 0 →
      ∀ U : C(Set.Icc 0 T, ℝ),
        IsStrongSingleValuedSolution Set.univ (fun x : ℝ ↦ x ^ 3 - x) u₀ hT.le U →
        ∃ t : Set.Icc 0 T, U t ≠ u₀) := by
  have hnot_mono : ¬ IsMonotoneOperator (fun x : ℝ ↦ x ^ 3 - x) := by
    intro hm
    have h := hm (1 / 2 : ℝ) 0
    simp only [RCLike.inner_apply, conj_trivial] at h
    norm_num at h
  have hcube_mono : IsMonotoneOperator (fun x : ℝ ↦ x ^ 3) := fun x y ↦ by
    simp only [RCLike.inner_apply, conj_trivial]
    have hid : (x - y) * (x ^ 3 - y ^ 3) =
        (x - y) ^ 2 * ((x + y / 2) ^ 2 + 3 * y ^ 2 / 4) := by ring
    rw [hid]; positivity
  have hcube_max : IsMaximalMonotone (ofFun fun x : ℝ ↦ x ^ 3) :=
    isMaximalMonotone_ofFun_of_continuous hcube_mono (continuous_pow 3)
  have hacc : ∀ x ∈ (Set.univ : Set ℝ), ∀ y ∈ (Set.univ : Set ℝ),
      0 ≤ ⟪(x ^ 3 - x) - (y ^ 3 - y), x - y⟫_ℝ + (1 : ℝ) * ‖x - y‖ ^ 2 := by
    intro x _ y _
    have hm := hcube_mono x y
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs] at hm ⊢
    linarith [show (x - y) * ((x ^ 3 - x) - (y ^ 3 - y)) + 1 * (x - y) ^ 2 =
      (x - y) * (x ^ 3 - y ^ 3) by ring]
  have hsurj : ∃ lam > (1 : ℝ), ∀ f : ℝ, ∃ x ∈ (Set.univ : Set ℝ), (x ^ 3 - x) + lam • x = f := by
    refine ⟨2, by norm_num, fun f ↦ ?_⟩
    obtain ⟨x, hx⟩ := hcube_max.surjective_id_add f
    rw [mem_ofFun_iff] at hx
    exact ⟨x, trivial, by simp only [smul_eq_mul]; linarith⟩
  refine ⟨hnot_mono,
    existsUnique_isStrongSingleValuedSolution zero_le_one hacc hsurj trivial hT,
    fun hne U hU ↦ ?_⟩
  by_contra! hconst
  obtain ⟨-, -, U', -, hU'_w, hU'_eq⟩ := hU
  have hU_ext : (U ∘ Set.projIcc 0 T hT.le) = fun _ : ℝ ↦ u₀ := by
    ext t; exact hconst _
  have h0_w : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 T, isOpen_Ioo⟩
      (U ∘ Set.projIcc 0 T hT.le) 0 1 := by
    rw [hU_ext]
    exact TauCeti.hasWeakLineDerivOn_const u₀
  have hU'_zero : U' =ᵐ[volume.restrict (Set.Ioo 0 T)] 0 := hU'_w.ae_eq h0_w
  have hae_false : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), False := by
    filter_upwards [hU'_zero, hU'_eq] with t ht0 hteq
    rw [Pi.zero_apply] at ht0
    rw [ht0, zero_add, hconst] at hteq
    exact hne hteq
  have hmeas0 : volume (Set.Ioo 0 T) = 0 := by
    have h1 := ae_iff.mp hae_false
    simpa [Measure.restrict_apply_univ] using h1
  have hmeas_pos : 0 < volume (Set.Ioo 0 T) := by
    simp [Real.volume_Ioo, hT]
  exact hmeas_pos.ne' hmeas0

/-- **Sharpness of quasi-monotonicity (Peano branching counterexample)**: the continuous drift
`𝒜 x = -2 * √|x|` on `ℝ` fails `ω`-quasi-accretivity for every `ω ≥ 0`, and the Cauchy problem
$u'(t) - 2\sqrt{|u(t)|} = 0$, $u(0) = 0$ on `[0, 1]` admits two distinct strong solutions
`U₁(t) = 0` and `U₂(t) = t ^ 2`. -/
theorem exists_two_distinct_peano_strongSingleValuedSolution :
    let 𝒜 : ℝ → ℝ := fun x ↦ -2 * √|x|
    (∀ ω : ℝ, 0 ≤ ω →
      ¬ ∀ x ∈ (Set.univ : Set ℝ), ∀ y ∈ (Set.univ : Set ℝ),
        0 ≤ ⟪𝒜 x - 𝒜 y, x - y⟫_ℝ + ω * ‖x - y‖ ^ 2) ∧
    ∃ U₁ U₂ : C(Set.Icc (0 : ℝ) 1, ℝ), U₁ ≠ U₂ ∧
      IsStrongSingleValuedSolution Set.univ 𝒜 0 zero_le_one U₁ ∧
      IsStrongSingleValuedSolution Set.univ 𝒜 0 zero_le_one U₂ := by
  intro 𝒜
  refine ⟨fun ω hω hall ↦ ?_, ?_⟩
  · let x : ℝ := ((ω + 1) ^ 2)⁻¹
    have hx_pos : 0 < x := by positivity
    have hsqrt_x : √|x| = (ω + 1)⁻¹ := by
      dsimp only [x]
      rw [abs_of_pos hx_pos, Real.sqrt_inv, Real.sqrt_sq (by positivity)]
    have hineq := hall x trivial 0 trivial
    simp only [𝒜, abs_zero, Real.sqrt_zero, mul_zero, sub_zero, RCLike.inner_apply,
      conj_trivial, Real.norm_eq_abs, sq_abs, hsqrt_x] at hineq
    have hval : x * (-2 * (ω + 1)⁻¹) + ω * x ^ 2 = -((ω + 2) / (ω + 1) ^ 4) := by
      dsimp only [x]; field_simp; ring
    have hneg : -((ω + 2) / (ω + 1) ^ 4) < 0 := neg_neg_of_pos (by positivity)
    linarith
  · let U₁ : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun _ ↦ 0, continuous_const⟩
    let U₂ : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ (t : ℝ) ^ 2, continuous_subtype_val.pow 2⟩
    refine ⟨U₁, U₂, ?_, ?_, ?_⟩
    · intro heq
      have h1 := ContinuousMap.congr_fun heq ⟨1, ⟨zero_le_one, le_rfl⟩⟩
      norm_num [U₁, U₂] at h1
    · refine ⟨rfl, fun _ ↦ trivial, 0, MemLp.zero, ?_, ?_⟩
      · change TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩
          (fun _ : ℝ ↦ (0 : ℝ)) 0 1
        exact TauCeti.hasWeakLineDerivOn_const 0
      · exact Eventually.of_forall fun _ ↦ by simp [𝒜, U₁]
    · refine ⟨by simp [U₂], fun _ ↦ trivial, fun t ↦ 2 * t, ?_, ?_, ?_⟩
      · refine memLp_top_of_bound
          ((continuous_const.mul continuous_id).aestronglyMeasurable) 2 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1] : 0 ≤ 2 * t)]
        linarith [ht.2]
      · have hsq_w : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
            (fun t : ℝ ↦ t ^ 2) (fun t : ℝ ↦ 2 * t) 1 := by
          refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
            ((continuous_pow 2).locallyIntegrable.locallyIntegrableOn _)
            ((continuous_const.mul continuous_id).locallyIntegrable.locallyIntegrableOn _)
            fun t _ ↦ ?_
          have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
            simpa using hasDerivAt_pow 2 t
          exact (hd.hasFDerivAt.hasLineDerivAt 1).congr_deriv (by simp)
        refine hsq_w.congr_ae ?_
        change (fun t : ℝ ↦ t ^ 2) =ᵐ[volume.restrict (Set.Ioo 0 1)]
          (U₂ ∘ Set.projIcc 0 1 zero_le_one)
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun t ht ↦ by
          simp only [U₂, Function.comp_apply,
            Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht), ContinuousMap.coe_mk]
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        simp only [U₂, 𝒜, Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht),
          ContinuousMap.coe_mk]
        rw [abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht.1.le]
        ring

/-- **Sharpness of the subspace hypothesis in Minty domain density**: on `ℝ`, the non-subspace
domain `D = Set.Ioi 0` and single-valued map `𝒜 x = -x⁻¹` satisfy `0`-accretivity on `D` and
`(𝒜 + id) '' D = univ`, yet `D` is not dense in `ℝ`. -/
theorem exists_accretive_surjective_not_dense_domain :
    let D : Set ℝ := Set.Ioi 0
    let 𝒜 : ℝ → ℝ := fun x ↦ -x⁻¹
    (∀ x ∈ D, ∀ y ∈ D, 0 ≤ ⟪𝒜 x - 𝒜 y, x - y⟫_ℝ + (0 : ℝ) * ‖x - y‖ ^ 2) ∧
    (∃ lam > (0 : ℝ), ∀ f : ℝ, ∃ x ∈ D, 𝒜 x + lam • x = f) ∧
    ¬ Dense D := by
  intro D 𝒜
  refine ⟨fun x hx y hy ↦ ?_, ⟨1, zero_lt_one, fun f ↦ ?_⟩, ?_⟩
  · have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    simp only [𝒜, zero_mul, add_zero, RCLike.inner_apply, conj_trivial]
    have hfrac : (x - y) * (-x⁻¹ - -y⁻¹) = (x - y) ^ 2 / (x * y) := by
      field_simp [hx0.ne', hy0.ne']; ring
    rw [hfrac]; positivity
  · let x : ℝ := (f + √(f ^ 2 + 4)) / 2
    have hgt : |f| < √(f ^ 2 + 4) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg f) (by linarith)
    have hx_pos : 0 < x := by
      dsimp only [x]; linarith [neg_abs_le f]
    refine ⟨x, hx_pos, ?_⟩
    dsimp only [𝒜]
    rw [one_smul]
    have hquad : x ^ 2 - f * x - 1 = 0 := by
      dsimp only [x]
      have hsq : √(f ^ 2 + 4) ^ 2 = f ^ 2 + 4 := Real.sq_sqrt (by positivity)
      nlinarith
    field_simp [hx_pos.ne']
    linarith
  · intro hdense
    obtain ⟨x, hx_lt, hx_gt⟩ :=
      hdense.inter_open_nonempty (Set.Iio (0 : ℝ)) isOpen_Iio ⟨-1, by norm_num⟩
    exact lt_asymm hx_lt hx_gt

end Witnesses

end MonotoneOperator
