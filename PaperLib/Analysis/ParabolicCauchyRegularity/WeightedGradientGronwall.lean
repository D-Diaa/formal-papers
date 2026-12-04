module

public import PaperLib.Analysis.ParabolicCauchyRegularity.DivergenceSystem

import PaperLib.Analysis.ParabolicCauchyRegularity.ClassicalGradientGronwall
import PaperLib.Analysis.ParabolicCauchyRegularity.TemperedMomentDeriv
import PaperLib.Analysis.ParabolicCauchyRegularity.WeakEnergyDissipation
import PaperLib.Analysis.ParabolicCauchyRegularity.WeightedMomentPersistence
import TauCeti.Analysis.Sobolev.W1p.ClosedOperator

/-!
# Weighted $L^2$-Gradient Grönwall Propagation and Full Interior Regularity Assembly

Completes the final pillar of `TauCeti.PDE.parabolic_interior_moment_and_gradient_regularity`:
passing the compact-set classical weighted $L^2$-gradient Grönwall inequality from
`ClassicalGradientGronwall` to arbitrary regular solutions via $C_c^\infty$ weighted $H^1_\gamma$
density (`WeightedSobolevDensity`) and closedness of the whole-space weak gradient operator
(`TauCeti.isClosed_weakGradientPMap`), then assembling all three parts of the main interior
regularity theorem across both $d = 0$ and $d \ge 1$.

## Main declarations

- `TauCeti.PDE.parabolic_interior_moment_and_gradient_regularity_proof`: complete proof of
  $L^1$ mass conservation, $L^2$ energy dissipation, weighted $\mathcal{L}_\gamma$ moment
  propagation and tempered-weight differentiation, and weighted $L^2$-gradient Grönwall bounds
  on compact subsets $K \subseteq U$.
-/

@[expose] public section

namespace TauCeti.PDE

open Filter MeasureTheory Set TopologicalSpace PaperLib.Analysis.ParabolicCauchyRegularity
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

section WeightedGradientLimit

variable {d m : ℕ}

/-! ### Section 1: Closedness of the weak gradient and $L^2$ norm-integral bridge -/

/-- Passing to the $L^2$ limit in `wholeSpaceWeakGradient` via closedness of
`TauCeti.weakGradientPMap`. -/
private lemma wholeSpaceWeakGradient_ae_eq_of_tendsto_L2
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_H1 : ∀ n, MemWholeSpaceSobolevH1 (f n))
    (hu : MemLp u 2 volume) (hG : MemLp G 2 volume)
    (hf_tend : Tendsto (fun n ↦ eLpNorm (f n - u) 2 volume) atTop (𝓝 0))
    (hG_tend : Tendsto (fun n ↦ eLpNorm (wholeSpaceWeakGradient (f n) - G) 2 volume)
      atTop (𝓝 0)) :
    wholeSpaceWeakGradient u =ᵐ[volume] G := by
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⊤
  have hvol : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    simp [Ω]
  have hu_res : MemLp u 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    rwa [hvol]
  have hG_res : MemLp G 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    rwa [hvol]
  let uLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := hu_res.toLp u
  let GLp : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := hG_res.toLp G
  let w : ℕ → TauCeti.W1p volume Ω 2 := fun n ↦ Classical.choose (hf_H1 n).exists_w1p
  have hw_val : ∀ n, (TauCeti.W1p.value (w n) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] f n :=
    fun n ↦ (Classical.choose_spec (hf_H1 n).exists_w1p).1
  have hw_grad : ∀ n,
      (TauCeti.W1p.gradient (w n) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        =ᵐ[volume] wholeSpaceWeakGradient (f n) :=
    fun n ↦ (Classical.choose_spec (hf_H1 n).exists_w1p).2
  have hval_tend : Tendsto (fun n ↦ TauCeti.W1p.value (w n)) atTop (𝓝 uLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : ∀ n, ‖TauCeti.W1p.value (w n) - uLp‖ =
        (eLpNorm (f n - u) 2 volume).toReal := fun n ↦ by
      rw [Lp.norm_def]
      congr 1
      have h1 : (⇑(TauCeti.W1p.value (w n) - uLp) : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          ⇑(TauCeti.W1p.value (w n)) - ⇑uLp :=
        Lp.coeFn_sub (TauCeti.W1p.value (w n)) uLp
      have h2 : (⇑(TauCeti.W1p.value (w n)) : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f n := by
        simpa only [hvol] using hw_val n
      calc eLpNorm (⇑(TauCeti.W1p.value (w n) - uLp)) 2
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
          = eLpNorm (f n - u) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
            eLpNorm_congr_ae (h1.trans (h2.sub hu_res.coeFn_toLp))
        _ = eLpNorm (f n - u) 2 volume := by rw [hvol]
    simp_rw [hnorm_eq]
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hf_tend
  have hgrad_tend : Tendsto (fun n ↦ TauCeti.W1p.gradient (w n)) atTop (𝓝 GLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : ∀ n, ‖TauCeti.W1p.gradient (w n) - GLp‖ =
        (eLpNorm (wholeSpaceWeakGradient (f n) - G) 2 volume).toReal := fun n ↦ by
      rw [Lp.norm_def]
      congr 1
      have h1 : (⇑(TauCeti.W1p.gradient (w n) - GLp) :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          ⇑(TauCeti.W1p.gradient (w n)) - ⇑GLp :=
        Lp.coeFn_sub (TauCeti.W1p.gradient (w n)) GLp
      have h2 : (⇑(TauCeti.W1p.gradient (w n)) :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          wholeSpaceWeakGradient (f n) := by
        simpa only [hvol] using hw_grad n
      calc eLpNorm (⇑(TauCeti.W1p.gradient (w n) - GLp)) 2
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
          = eLpNorm (wholeSpaceWeakGradient (f n) - G) 2
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
            eLpNorm_congr_ae (h1.trans (h2.sub hG_res.coeFn_toLp))
        _ = eLpNorm (wholeSpaceWeakGradient (f n) - G) 2 volume := by rw [hvol]
    simp_rw [hnorm_eq]
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hG_tend
  have hpair_tend : Tendsto (fun n ↦ (TauCeti.W1p.value (w n), TauCeti.W1p.gradient (w n)))
      atTop (𝓝 (uLp, GLp)) := hval_tend.prodMk_nhds hgrad_tend
  have hmem_graph : (uLp, GLp) ∈ (TauCeti.weakGradientPMap volume Ω 2).graph :=
    (TauCeti.isClosed_weakGradientPMap (mu := volume) (Omega := Ω) (p := 2)).mem_of_tendsto
      hpair_tend (Eventually.of_forall fun n ↦
        TauCeti.mem_graph_weakGradientPMap_iff.mpr ⟨w n, rfl, rfl⟩)
  obtain ⟨w_lim, hw_lim_val, hw_lim_grad⟩ :=
    TauCeti.mem_graph_weakGradientPMap_iff.mp hmem_graph
  have hw_fderiv : TauCeti.HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (G x)) := by
    have hval_ae : (TauCeti.W1p.value w_lim : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] u := by
      rw [hw_lim_val]; exact hu_res.coeFn_toLp
    have hgrad_ae : (fun x ↦ innerSL ℝ (TauCeti.W1p.gradient w_lim x))
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          (fun x ↦ innerSL ℝ (G x)) := by
      rw [hw_lim_grad]
      exact hG_res.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx]
    exact ((TauCeti.W1p.hasWeakFDerivOn w_lim).congr_ae hval_ae).congr_ae_deriv hgrad_ae
  exact wholeSpaceWeakGradient_ae_eq_of_hasWeakFDerivOn hw_fderiv

/-- The squared $L^2$ norm of `⟨·⟩^(γ/2) • V` equals `∫ ⟨v⟩^γ * ‖V v‖^2`. -/
private lemma norm_sq_toLp_weighted_eq_integral {γ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV : MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • V v) 2 volume) :
    ‖hV.toLp (fun v ↦ japaneseBracket v ^ (γ / 2) • V v)‖ ^ 2 =
      ∫ v, japaneseBracket v ^ γ * ‖V v‖ ^ 2 := by
  have hpt : ∀ v : EuclideanSpace ℝ (Fin d),
      ‖japaneseBracket v ^ (γ / 2) • V v‖ ^ 2 = japaneseBracket v ^ γ * ‖V v‖ ^ 2 := fun v ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) _),
      mul_pow, ← Real.rpow_natCast (japaneseBracket v ^ (γ / 2)) 2,
      ← Real.rpow_mul (japaneseBracket_nonneg v)]
    congr 2
    norm_num
  have heLp : eLpNorm (fun v ↦ japaneseBracket v ^ (γ / 2) • V v) 2 volume =
      ENNReal.ofReal (Real.sqrt (∫ v, ‖japaneseBracket v ^ (γ / 2) • V v‖ ^ 2)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hV.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    have heq : (∫⁻ v, ‖japaneseBracket v ^ (γ / 2) • V v‖ₑ ^ (2 : ℝ)) =
        ENNReal.ofReal (∫ v, ‖japaneseBracket v ^ (γ / 2) • V v‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hV.norm.integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun v ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
        Real.rpow_two]
    rw [heq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
      ← Real.sqrt_eq_rpow]
  rw [Lp.norm_def, eLpNorm_congr_ae hV.coeFn_toLp, heLp,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact integral_congr_ae (Eventually.of_forall hpt)

/-- Weighted $L^2$-gradient membership for a smooth compactly supported function. -/
private lemma memLp_weighted_gradient_of_smooth_compactSupport {γ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcd : ContDiff ℝ ∞ g) (hcpt : HasCompactSupport g) :
    MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • gradient g v) 2 volume := by
  have hgrad_c : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hcd.continuous_fderiv (by simp))
  have hcpt_g : HasCompactSupport (gradient g) :=
    (hcpt.fderiv (𝕜 := ℝ)).comp_left
      (map_zero (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm)
  exact ((continuous_japaneseBracket_rpow (γ / 2)).smul hgrad_c).memLp_of_hasCompactSupport
    hcpt_g.smul_left

/-- Weighted $L^2$-gradient membership at time $t \in [0, T_1]$ for a classical exponentially
decaying parabolic solution. -/
private lemma memLp_weighted_gradient_classicalExpDecay
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {T₁ : ℝ} {hT₁ : 0 < T₁}
    {a : Fin d → Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b : Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    (S : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun t v ↦ A (y t) v) g hT₁ a b 0 1)
    {γ t : ℝ} (ht : t ∈ Set.Icc 0 T₁) :
    MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • gradient (S.w t) v) 2 volume := by
  have hint_exp2 : Integrable
      (fun v : EuclideanSpace ℝ (Fin d) ↦ japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v))
      volume := by
    simpa only [sub_zero] using
      integrable_japaneseBracket_rpow_mul_exp_neg (d := d) γ 2 (by norm_num) 0
  have hgrad_c : Continuous (gradient (S.w t)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      ((S.contDiff_two t ht).continuous_fderiv (by norm_num))
  refine (memLp_two_iff_integrable_sq_norm
    (f := fun v ↦ japaneseBracket v ^ (γ / 2) • gradient (S.w t) v)
    ((continuous_japaneseBracket_rpow (γ / 2)).smul hgrad_c).aestronglyMeasurable).mpr ?_
  refine (hint_exp2.const_mul (S.decayBound ^ 2)).mono'
    ((((continuous_japaneseBracket_rpow (γ / 2)).smul hgrad_c).norm.pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ ?_)
  have hbd := S.norm_gradient_le t ht v
  simp only [sub_zero, neg_mul, one_mul] at hbd
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg v) _), mul_pow,
    ← Real.rpow_natCast (japaneseBracket v ^ (γ / 2)) 2,
    ← Real.rpow_mul (japaneseBracket_nonneg v),
    show γ / 2 * (2 : ℕ) = γ by push_cast; ring]
  have hsq : ‖gradient (S.w t) v‖ ^ 2 ≤ S.decayBound ^ 2 * Real.exp (-2 * japaneseBracket v) := by
    calc ‖gradient (S.w t) v‖ ^ 2
        ≤ (S.decayBound * Real.exp (-japaneseBracket v)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hbd 2
      _ = S.decayBound ^ 2 * Real.exp (-2 * japaneseBracket v) := by
          rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
  calc japaneseBracket v ^ γ * ‖gradient (S.w t) v‖ ^ 2
      ≤ japaneseBracket v ^ γ * (S.decayBound ^ 2 * Real.exp (-2 * japaneseBracket v)) :=
        mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (japaneseBracket_nonneg v) γ)
    _ = S.decayBound ^ 2 * (japaneseBracket v ^ γ * Real.exp (-2 * japaneseBracket v)) := by ring

/-- Weighted $L^2$-gradient contraction between two classical exponentially decaying solutions
arising from smooth compactly supported initial data. -/
private lemma norm_sub_weighted_gradient_classicalExpDecay_le
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T T₁ γ C_K t : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    {hT₁_pos : 0 < T₁} (hT₁_lt : T₁ < T) (ht_cc : t ∈ Set.Icc 0 T₁)
    (hg₁_cd : ContDiff ℝ ∞ g₁) (hg₁_cpt : HasCompactSupport g₁)
    (hg₂_cd : ContDiff ℝ ∞ g₂) (hg₂_cpt : HasCompactSupport g₂)
    {a₁ a₂ : Fin d → Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    {b₁ b₂ : Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
    (S₁ : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun t v ↦ A (y t) v) g₁ hT₁_pos a₁ b₁ 0 1)
    (S₂ : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun t v ↦ A (y t) v) g₂ hT₁_pos a₂ b₂ 0 1)
    (hS₁_mem : MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • gradient (S₁.w t) v) 2 volume)
    (hS₂_mem : MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • gradient (S₂.w t) v) 2 volume)
    (hg₁_mem : MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • gradient g₁ v) 2 volume)
    (hg₂_mem : MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • gradient g₂ v) 2 volume)
    (hcl_diff : ∀ {a_d : Fin d → Fin d →
        TauCeti.HolderSpace (1 / 2 : ℝ≥0)
          (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
      {b_d : Fin d →
        TauCeti.HolderSpace (1 / 2 : ℝ≥0)
          (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ}
      (S_d : ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
        (fun t v ↦ A (y t) v) (fun v ↦ g₁ v - g₂ v) hT₁_pos a_d b_d 0 1),
      ∫ v, japaneseBracket v ^ γ * ‖gradient (S_d.w t) v‖ ^ 2 ≤
        Real.exp (C_K * t) *
          ∫ v, japaneseBracket v ^ γ * ‖gradient (fun v ↦ g₁ v - g₂ v) v‖ ^ 2) :
    ‖hS₁_mem.toLp _ - hS₂_mem.toLp _‖ ≤
      Real.sqrt (Real.exp (C_K * t)) * ‖hg₁_mem.toLp _ - hg₂_mem.toLp _‖ := by
  set g_diff : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ g₁ v - g₂ v
  obtain ⟨_, _, hLam, hLt, hA_nn, hA_bdd, hA_cont, hA_c1, hA_lip⟩ :=
    hsol.exists_timeDep_diffusion_bounds hsys hinit hT₁_pos hT₁_lt
  obtain ⟨a_d, b_d, ⟨S_d⟩⟩ := hsol.exists_classicalExpDecaySolution hsys hinit hT₁_pos hT₁_lt
    (hg₁_cd.sub hg₂_cd) (hg₁_cpt.sub hg₂_cpt) 0 zero_lt_one
  have hlin : S_d.w t = fun x ↦ S₁.w t x - S₂.w t x := funext fun x ↦ by
    have h := S_d.eq_linear_comb hLam hLt hA_nn hA_bdd hA_cont hA_c1 hA_lip S₁ S₂ 1 (-1)
      (fun z ↦ by ring) t ht_cc x
    linarith
  have hgrad_Sd : ∀ v, gradient (S_d.w t) v = gradient (S₁.w t) v - gradient (S₂.w t) v :=
    fun v ↦ by
      have hd1 := ((S₁.contDiff_two t ht_cc).differentiable (by norm_num) v).hasFDerivAt
      have hd2 := ((S₂.contDiff_two t ht_cc).differentiable (by norm_num) v).hasFDerivAt
      have hsub : HasFDerivAt (S_d.w t) (fderiv ℝ (S₁.w t) v - fderiv ℝ (S₂.w t) v) v := by
        rw [hlin]; exact hd1.sub hd2
      simp only [gradient, hsub.fderiv, map_sub]
  have hgrad_gd : ∀ v, gradient g_diff v = gradient g₁ v - gradient g₂ v := fun v ↦ by
    have hd1 := (hg₁_cd.differentiable (by simp) v).hasFDerivAt
    have hd2 := (hg₂_cd.differentiable (by simp) v).hasFDerivAt
    have hsub : HasFDerivAt g_diff (fderiv ℝ g₁ v - fderiv ℝ g₂ v) v := hd1.sub hd2
    simp only [gradient, hsub.fderiv, map_sub]
  have hSd_mem : MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • gradient (S_d.w t) v) 2 volume := by
    have heq : (fun v ↦ japaneseBracket v ^ (γ / 2) • gradient (S_d.w t) v) =
        (fun v ↦ japaneseBracket v ^ (γ / 2) • gradient (S₁.w t) v) -
        (fun v ↦ japaneseBracket v ^ (γ / 2) • gradient (S₂.w t) v) := funext fun v ↦ by
      simp only [Pi.sub_apply, hgrad_Sd v, smul_sub]
    rw [heq]; exact hS₁_mem.sub hS₂_mem
  have hgd_mem : MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • gradient g_diff v) 2 volume := by
    have heq : (fun v ↦ japaneseBracket v ^ (γ / 2) • gradient g_diff v) =
        (fun v ↦ japaneseBracket v ^ (γ / 2) • gradient g₁ v) -
        (fun v ↦ japaneseBracket v ^ (γ / 2) • gradient g₂ v) := funext fun v ↦ by
      simp only [Pi.sub_apply, hgrad_gd v, smul_sub]
    rw [heq]; exact hg₁_mem.sub hg₂_mem
  have hH_eq : hS₁_mem.toLp _ - hS₂_mem.toLp _ = hSd_mem.toLp _ := by
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_sub (hS₁_mem.toLp _) (hS₂_mem.toLp _), hS₁_mem.coeFn_toLp,
      hS₂_mem.coeFn_toLp, hSd_mem.coeFn_toLp] with v h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, hgrad_Sd v, smul_sub]
  have hG_eq : hg₁_mem.toLp _ - hg₂_mem.toLp _ = hgd_mem.toLp _ := by
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_sub (hg₁_mem.toLp _) (hg₂_mem.toLp _), hg₁_mem.coeFn_toLp,
      hg₂_mem.coeFn_toLp, hgd_mem.coeFn_toLp] with v h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, h4, hgrad_gd v, smul_sub]
  have hsq_le : ‖hS₁_mem.toLp _ - hS₂_mem.toLp _‖ ^ 2 ≤
      Real.exp (C_K * t) * ‖hg₁_mem.toLp _ - hg₂_mem.toLp _‖ ^ 2 := by
    rw [hH_eq, hG_eq, norm_sq_toLp_weighted_eq_integral hSd_mem,
      norm_sq_toLp_weighted_eq_integral hgd_mem]
    exact hcl_diff S_d
  calc ‖hS₁_mem.toLp _ - hS₂_mem.toLp _‖
      ≤ Real.sqrt (Real.exp (C_K * t) * ‖hg₁_mem.toLp _ - hg₂_mem.toLp _‖ ^ 2) :=
        Real.le_sqrt_of_sq_le hsq_le
    _ = Real.sqrt (Real.exp (C_K * t)) * Real.sqrt (‖hg₁_mem.toLp _ - hg₂_mem.toLp _‖ ^ 2) :=
        Real.sqrt_mul (Real.exp_pos _).le _
    _ = Real.sqrt (Real.exp (C_K * t)) * ‖hg₁_mem.toLp _ - hg₂_mem.toLp _‖ := by
        rw [Real.sqrt_sq (norm_nonneg _)]

/-- Identifying the weighted whole-space weak gradient of an $L^2$ limit from convergence of
weighted gradients in $L^2$ for nonnegative weight exponent $\gamma \ge 0$. -/
private lemma weighted_wholeSpaceWeakGradient_ae_eq_of_tendsto {γ : ℝ} (hγ : 0 ≤ γ)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {grad_f : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {H : Lp (EuclideanSpace ℝ (Fin d)) 2 volume}
    (hf_H1 : ∀ n, MemWholeSpaceSobolevH1 (f n))
    (hgrad_ae : ∀ n, wholeSpaceWeakGradient (f n) =ᵐ[volume] grad_f n)
    (hfn_mem : ∀ n, MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • grad_f n v) 2 volume)
    (hu_L2 : MemLp u 2 volume)
    (hf_L2 : Tendsto (fun n ↦ eLpNorm (f n - u) 2 volume) atTop (𝓝 0))
    (hH_tend : Tendsto (fun n ↦ (hfn_mem n).toLp _) atTop (𝓝 H)) :
    (fun v ↦ japaneseBracket v ^ (γ / 2) • wholeSpaceWeakGradient u v)
      =ᵐ[volume] (H : EuclideanSpace ℝ (Fin d) → _) := by
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun v ↦ (japaneseBracket v ^ (γ / 2))⁻¹ • (H : EuclideanSpace ℝ (Fin d) → _) v
  have hjb_ge1 : ∀ v : EuclideanSpace ℝ (Fin d), 1 ≤ japaneseBracket v ^ (γ / 2) := fun v ↦
    Real.one_le_rpow (one_le_japaneseBracket v) (by positivity)
  have hinv_le1 : ∀ v : EuclideanSpace ℝ (Fin d), (japaneseBracket v ^ (γ / 2))⁻¹ ≤ 1 := fun v ↦
    inv_le_one_of_one_le₀ (hjb_ge1 v)
  have hinv_pos : ∀ v : EuclideanSpace ℝ (Fin d), 0 < (japaneseBracket v ^ (γ / 2))⁻¹ := fun v ↦
    inv_pos.mpr (lt_of_lt_of_le zero_lt_one (hjb_ge1 v))
  have hG_meas : AEStronglyMeasurable G volume :=
    ((continuous_japaneseBracket_rpow (γ / 2)).inv₀
      (fun v ↦ (lt_of_lt_of_le zero_lt_one (hjb_ge1 v)).ne')).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable H)
  have hG_L2 : MemLp G 2 volume :=
    (Lp.memLp H).mono hG_meas (Eventually.of_forall fun v ↦ by
      dsimp only [G]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hinv_pos v)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hinv_le1 v))
  have hgrad_unweighted_tend :
      Tendsto (fun n ↦ eLpNorm (wholeSpaceWeakGradient (f n) - G) 2 volume) atTop (𝓝 0) := by
    have hle : ∀ n, eLpNorm (wholeSpaceWeakGradient (f n) - G) 2 volume ≤
        ENNReal.ofReal ‖(hfn_mem n).toLp _ - H‖ := fun n ↦ by
      have hae : ∀ᵐ v ∂volume,
          ‖(wholeSpaceWeakGradient (f n) - G) v‖ ≤ ‖((hfn_mem n).toLp _ - H : _ → _) v‖ := by
        filter_upwards [hgrad_ae n, Lp.coeFn_sub ((hfn_mem n).toLp _) H,
          (hfn_mem n).coeFn_toLp] with v hw hsub hHn
        rw [Pi.sub_apply, hw, hsub, Pi.sub_apply, hHn]
        have hrew : grad_f n v - G v =
            (japaneseBracket v ^ (γ / 2))⁻¹ •
              (japaneseBracket v ^ (γ / 2) • grad_f n v -
                (H : EuclideanSpace ℝ (Fin d) → _) v) := by
          dsimp only [G]
          rw [smul_sub, inv_smul_smul₀ (lt_of_lt_of_le zero_lt_one (hjb_ge1 v)).ne']
        rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (hinv_pos v)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hinv_le1 v)
      calc eLpNorm (wholeSpaceWeakGradient (f n) - G) 2 volume
          ≤ eLpNorm ((hfn_mem n).toLp _ - H : EuclideanSpace ℝ (Fin d) → _) 2 volume :=
            eLpNorm_mono_ae
              ((hf_H1 n).memLp_wholeSpaceWeakGradient.aestronglyMeasurable.sub hG_meas) hae
        _ = ENNReal.ofReal ‖(hfn_mem n).toLp _ - H‖ := by
            rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top ((hfn_mem n).toLp _ - H))]
    have htop : Tendsto (fun n ↦ ENNReal.ofReal ‖(hfn_mem n).toLp _ - H‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_iff_norm_sub_tendsto_zero.mp hH_tend)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop zero_le hle
  have hwg_eq : wholeSpaceWeakGradient u =ᵐ[volume] G :=
    wholeSpaceWeakGradient_ae_eq_of_tendsto_L2 hf_H1 hu_L2 hG_L2 hf_L2 hgrad_unweighted_tend
  filter_upwards [hwg_eq] with v hv
  rw [hv]
  dsimp only [G]
  exact smul_inv_smul₀ (lt_of_lt_of_le zero_lt_one (hjb_ge1 v)).ne' _

/-! ### Section 2: Weighted $L^2$-gradient Grönwall propagation for regular solutions ($d \ge 1$) -/

/-- Weighted $L^2$-gradient membership and compact-set exponential Grönwall bound for regular
coupled parabolic–ODE solutions in dimension $d \ge 1$. -/
private theorem weighted_gradient_gronwall_on_compact_of_pos
    {U K : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hd : 0 < d) (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hgrad₀ : MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • wholeSpaceWeakGradient u₀ v)
      2 volume)
    (hKU : K ⊆ U) (hK : IsCompact K) :
    ∃ C_K ≥ 0, ∀ t ∈ Set.Ico 0 T, (∀ s ∈ Set.Icc 0 t, y s ∈ K) →
      MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • wholeSpaceWeakGradient (u t) v) 2 volume ∧
      ∫ v, japaneseBracket v ^ γ * ‖wholeSpaceWeakGradient (u t) v‖ ^ 2 ≤
        Real.exp (C_K * t) *
          ∫ v, japaneseBracket v ^ γ * ‖wholeSpaceWeakGradient u₀ v‖ ^ 2 := by
  obtain ⟨C_K, hCK_nn, hcl⟩ := exists_classical_weighted_grad_gronwall_const hsys hγ hKU hK
  refine ⟨C_K, hCK_nn, fun t ht hyK ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hsol.2.2.1]
    exact ⟨hgrad₀, by simp⟩
  set T₁ : ℝ := (t + T) / 2
  have hT₁_pos : 0 < T₁ := by dsimp only [T₁]; linarith [ht.2]
  have hT₁_lt : T₁ < T := by dsimp only [T₁]; linarith [ht.2]
  have ht_oo : t ∈ Set.Ioo 0 T₁ := ⟨ht_pos, by dsimp only [T₁]; linarith [ht.2]⟩
  have ht_cc : t ∈ Set.Icc 0 T₁ := ⟨ht_pos.le, ht_oo.2.le⟩
  have ht_T : t ∈ Set.Ioo 0 T := ⟨ht_pos, ht.2⟩
  obtain ⟨g, hg_reg, hg_L2, hg_grad⟩ :=
    exists_smooth_compactSupport_approx_weightedH1 hd hγ hinit.1.2 hgrad₀
  have hex_S : ∀ n, ∃ (a : Fin d → Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ)
      (b : Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ),
      Nonempty (ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
        (fun t v ↦ A (y t) v) (g n) hT₁_pos a b 0 1) := fun n ↦
    hsol.exists_classicalExpDecaySolution hsys hinit hT₁_pos hT₁_lt
      (hg_reg n).1 (hg_reg n).2 0 zero_lt_one
  let a_n : ℕ → Fin d → Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ :=
    fun n ↦ Classical.choose (hex_S n)
  let b_n : ℕ → Fin d →
      TauCeti.HolderSpace (1 / 2 : ℝ≥0)
        (TauCeti.ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin d)) 0 T₁) ℝ :=
    fun n ↦ Classical.choose (Classical.choose_spec (hex_S n))
  let S : ∀ n, ClassicalExpDecaySolution (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun t v ↦ A (y t) v) (g n) hT₁_pos (a_n n) (b_n n) 0 1 :=
    fun n ↦ Classical.choice (Classical.choose_spec (Classical.choose_spec (hex_S n)))
  have hg_wgrad_mem : ∀ n,
      MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • gradient (g n) v) 2 volume := fun n ↦
    memLp_weighted_gradient_of_smooth_compactSupport (hg_reg n).1 (hg_reg n).2
  have hSn_wgrad_mem : ∀ n,
      MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • gradient ((S n).w t) v) 2 volume := fun n ↦
    memLp_weighted_gradient_classicalExpDecay (S n) ht_cc
  let G0 : Lp (EuclideanSpace ℝ (Fin d)) 2 volume := hgrad₀.toLp _
  let G0_n : ℕ → Lp (EuclideanSpace ℝ (Fin d)) 2 volume := fun n ↦ (hg_wgrad_mem n).toLp _
  let H_n : ℕ → Lp (EuclideanSpace ℝ (Fin d)) 2 volume := fun n ↦ (hSn_wgrad_mem n).toLp _
  have hG0_tend : Tendsto G0_n atTop (𝓝 G0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : ∀ n, ‖G0_n n - G0‖ =
        (eLpNorm (fun v ↦ japaneseBracket v ^ (γ / 2) •
          (gradient (g n) v - wholeSpaceWeakGradient u₀ v)) 2 volume).toReal := fun n ↦ by
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (G0_n n) G0, (hg_wgrad_mem n).coeFn_toLp,
        hgrad₀.coeFn_toLp] with v h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, smul_sub]
    simp_rw [hnorm_eq]
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hg_grad
  have hdiff_le : ∀ n k, ‖H_n n - H_n k‖ ≤
      Real.sqrt (Real.exp (C_K * t)) * ‖G0_n n - G0_n k‖ := fun n k ↦
    norm_sub_weighted_gradient_classicalExpDecay_le hsys hinit hsol hT₁_lt ht_cc
      (hg_reg n).1 (hg_reg n).2 (hg_reg k).1 (hg_reg k).2 (S n) (S k)
      (hSn_wgrad_mem n) (hSn_wgrad_mem k) (hg_wgrad_mem n) (hg_wgrad_mem k)
      (fun S_d ↦ hcl hsol hT₁_lt S_d ht_cc hyK)
  have hH_cauchy : CauchySeq H_n := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set C : ℝ := Real.sqrt (Real.exp (C_K * t))
    have hC_pos : 0 < C := Real.sqrt_pos.mpr (Real.exp_pos _)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hG0_tend.cauchySeq (ε / C) (div_pos hε hC_pos)
    refine ⟨N, fun n hn k hk ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖H_n n - H_n k‖
        ≤ C * ‖G0_n n - G0_n k‖ := hdiff_le n k
      _ = C * dist (G0_n n) (G0_n k) := by rw [dist_eq_norm]
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN n hn k hk) hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  obtain ⟨H, hH_tend⟩ := cauchySeq_tendsto_of_complete hH_cauchy
  obtain ⟨_, _, _, _, _, _, hA_cont, hA_c1, _⟩ :=
    hsol.exists_timeDep_diffusion_bounds hsys hinit hT₁_pos hT₁_lt
  have hval_L2_tend : Tendsto (fun n ↦ eLpNorm ((S n).w t - u t) 2 volume) atTop (𝓝 0) := by
    have hle : ∀ n, eLpNorm ((S n).w t - u t) 2 volume ≤ eLpNorm (g n - u₀) 2 volume := fun n ↦ by
      have h1 : eLpNorm ((S n).w t - u t) 2 volume = eLpNorm (u t - (S n).w t) 2 volume := by
        rw [← eLpNorm_neg, neg_sub]
      have h2 : eLpNorm (u₀ - g n) 2 volume = eLpNorm (g n - u₀) 2 volume := by
        rw [← eLpNorm_neg, neg_sub]
      have hgn_L2 : MemLp (g n) 2 volume := by
        rw [← show (S n).w 0 = g n from funext (S n).w_zero]
        exact ((S n).memWholeSpaceSobolevH1 0 ⟨le_rfl, hT₁_pos.le⟩).1
      rw [h1, ← h2]
      exact hsol.eLpNorm_two_sub_le hsys hinit hT₁_pos hT₁_lt
        ((S n).isWeakParabolicDivSolutionOn hA_cont hA_c1) hgn_L2
        (S n).tendsto_H1 (S n).tendsto_zero_L2 t ht_oo
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_L2 zero_le hle
  have hH_ae : (fun v ↦ japaneseBracket v ^ (γ / 2) • wholeSpaceWeakGradient (u t) v)
      =ᵐ[volume] (H : EuclideanSpace ℝ (Fin d) → _) :=
    weighted_wholeSpaceWeakGradient_ae_eq_of_tendsto hγ
      (fun n ↦ (S n).memWholeSpaceSobolevH1 t ht_cc)
      (fun n ↦ (S n).wholeSpaceWeakGradient_ae_eq t ht_cc) hSn_wgrad_mem
      (hsol.2.2.2.2.2.2.2.1 t ht_T).1.2.memLp_two hval_L2_tend hH_tend
  have hu_wgrad_mem :
      MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • wholeSpaceWeakGradient (u t) v) 2 volume :=
    (Lp.memLp H).ae_eq hH_ae.symm
  have hH_eq_toLp : H = hu_wgrad_mem.toLp _ := by
    rw [Lp.ext_iff]
    exact hH_ae.symm.trans hu_wgrad_mem.coeFn_toLp.symm
  refine ⟨hu_wgrad_mem, ?_⟩
  have hstep : ∀ n, ‖H_n n‖ ^ 2 ≤ Real.exp (C_K * t) * ‖G0_n n‖ ^ 2 := fun n ↦ by
    dsimp only [H_n, G0_n]
    rw [norm_sq_toLp_weighted_eq_integral (hSn_wgrad_mem n),
      norm_sq_toLp_weighted_eq_integral (hg_wgrad_mem n)]
    exact hcl hsol hT₁_lt (S n) ht_cc hyK
  have hlim_le : ‖H‖ ^ 2 ≤ Real.exp (C_K * t) * ‖G0‖ ^ 2 :=
    le_of_tendsto_of_tendsto (hH_tend.norm.pow 2)
      (tendsto_const_nhds.mul (hG0_tend.norm.pow 2)) (Eventually.of_forall hstep)
  rw [hH_eq_toLp, norm_sq_toLp_weighted_eq_integral hu_wgrad_mem] at hlim_le
  dsimp only [G0] at hlim_le
  rw [norm_sq_toLp_weighted_eq_integral hgrad₀] at hlim_le
  exact hlim_le

end WeightedGradientLimit

/-! ### Section 3: Full assembly of interior conservation, moment testing, and weighted gradients -/

/-- Complete proof under standard Lean axioms of
`TauCeti.PDE.parabolic_interior_moment_and_gradient_regularity`. -/
theorem parabolic_interior_moment_and_gradient_regularity_proof {d m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsys : IsAdmissibleParabolicODESystem U A B)
    (hinit : IsAdmissibleParabolicODEInitialData U u₀ y₀)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y) :
    (∀ t ∈ Set.Ico 0 T,
      (∫ v, u t v = ∫ v, u₀ v) ∧ eLpNorm (u t) 2 volume ≤ eLpNorm u₀ 2 volume) ∧
    (∀ γ : ℝ, 0 ≤ γ → MemWeightedSpaceL γ u₀ →
      (∀ t ∈ Set.Ico 0 T, MemWeightedSpaceL γ (u t)) ∧
      Filter.Tendsto (fun t ↦ weightedSpaceLENorm γ (u t - u₀)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0) ∧
      ∀ χ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsTemperedMomentWeightOn A y T γ χ →
        ContinuousOn (fun t ↦ ∫ v, χ t v * u t v) (Set.Ico 0 T) ∧
        ∀ t ∈ Set.Ioo 0 T,
          Integrable (fun v ↦ deriv (fun s ↦ χ s v) t * u t v) volume ∧
          Integrable (fun v ↦ inner ℝ (gradient (χ t) v)
            ((A (y t) v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))) volume ∧
          Integrable (fun v ↦ pointwiseDiv
            (fun w ↦ (A (y t) w).toEuclideanLin (gradient (χ t) w)) v * u t v) volume ∧
          HasDerivAt (fun s ↦ ∫ v, χ s v * u s v)
            ((∫ v, deriv (fun s ↦ χ s v) t * u t v) -
              ∫ v, inner ℝ (gradient (χ t) v)
                ((A (y t) v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))) t ∧
          HasDerivAt (fun s ↦ ∫ v, χ s v * u s v)
            ((∫ v, deriv (fun s ↦ χ s v) t * u t v) +
              ∫ v, pointwiseDiv (fun w ↦ (A (y t) w).toEuclideanLin (gradient (χ t) w)) v *
                u t v) t) ∧
    (∀ γ : ℝ, 0 ≤ γ →
      MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • wholeSpaceWeakGradient u₀ v) 2 volume →
      (∀ t ∈ Set.Ico 0 T,
        MemLp (fun v ↦ japaneseBracket v ^ (γ / 2) • wholeSpaceWeakGradient (u t) v) 2
          volume) ∧
      ∀ K ⊆ U, IsCompact K → ∃ C_K ≥ 0, ∀ t ∈ Set.Ico 0 T,
        (∀ s ∈ Set.Icc 0 t, y s ∈ K) →
        ∫ v, japaneseBracket v ^ γ * ‖wholeSpaceWeakGradient (u t) v‖ ^ 2 ≤
          Real.exp (C_K * t) *
            ∫ v, japaneseBracket v ^ γ * ‖wholeSpaceWeakGradient u₀ v‖ ^ 2) := by
  cases d with
  | zero => exact parabolic_interior_moment_and_gradient_regularity_dim_zero hinit hsol
  | succ d' =>
    have hd : 0 < d' + 1 := Nat.succ_pos d'
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      exact ⟨hsol.integral_eq_init hsys hinit ht, hsol.eLpNorm_two_le hsys hinit t ht⟩
    · intro γ hγ hu₀
      refine ⟨hsol.memWeightedSpaceL_on_Ico hsys hinit hγ hu₀, ?_, ?_⟩
      · have ht0 := hsol.tendsto_weightedSpaceLENorm_on_Ico hsys hinit hγ hu₀ ⟨le_rfl, hsol.1⟩
        rw [hsol.2.2.1] at ht0
        have hle_nhds : 𝓝[Set.Ioi (0 : ℝ)] 0 ≤ 𝓝[Set.Ico 0 T] 0 :=
          nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr ⟨Set.Iio T, isOpen_Iio, hsol.1,
            fun t ⟨ht_lt, ht_gt⟩ ↦ ⟨ht_gt.le, ht_lt⟩⟩)
        exact ht0.mono_left hle_nhds
      · intro χ hχ
        exact ⟨hsol.continuousOn_integral_temperedMomentWeight hsys hinit hγ hu₀ hχ,
          fun t ht ↦ PaperLib.Analysis.ParabolicCauchyRegularity.temperedMomentWeight_interior_deriv
            hsys hinit hsol hγ hu₀ hχ ht⟩
    · intro γ hγ hgrad₀
      refine ⟨?_, ?_⟩
      · intro t ht
        set K : Set (EuclideanSpace ℝ (Fin m)) := y '' Set.Icc 0 t
        have hK : IsCompact K := isCompact_Icc.image_of_continuousOn
          (hsol.continuousOn_ode.mono (Set.Icc_subset_Ico_right ht.2))
        have hKU : K ⊆ U := by
          rintro _ ⟨s, hs, rfl⟩
          exact hsol.2.2.2.1 s ⟨hs.1, hs.2.trans_lt ht.2⟩
        obtain ⟨_, _, hbd⟩ :=
          weighted_gradient_gronwall_on_compact_of_pos hd hsys hinit hsol hγ hgrad₀ hKU hK
        exact (hbd t ht fun s hs ↦ Set.mem_image_of_mem y hs).1
      · intro K hKU hK
        obtain ⟨C_K, hCK_nn, hbd⟩ :=
          weighted_gradient_gronwall_on_compact_of_pos hd hsys hinit hsol hγ hgrad₀ hKU hK
        exact ⟨C_K, hCK_nn, fun t ht hyK ↦ (hbd t ht hyK).2⟩

end TauCeti.PDE
