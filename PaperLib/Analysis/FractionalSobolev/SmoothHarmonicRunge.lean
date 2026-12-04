module

public import PaperLib.Analysis.FractionalSobolev.PointwiseC11
public import PaperLib.Analysis.FractionalSobolev.SchrodingerRunge
public import PaperLib.Analysis.FractionalSobolev.SmoothCutoff
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Smooth `C^k` Fractional Harmonic Runge Approximation

For a nontrivial finite-dimensional real inner product space `E` and fractional order `0 < s < 1`,
this module upgrades the `L²(Ω)` fractional Runge theorem (`dense_schrodingerRungeSet`) via smooth
radial mollification and Fubini commutativity with the fractional Laplacian to establish the full
smooth `C^k` local `s`-harmonic approximation theorem of Dipierro, Savin, and Valdinoci (*J. Eur.
Math. Soc.* **19** (2017), 957–966, Theorem 1.1) purely under standard Lean axioms, together with
its reflection-antisymmetric refinement and exterior-radius sharpness:

1. **Higher-order convolution derivatives (`iteratedFDeriv_lsmul_convolution_right`)**:
   for `f : E → ℝ` locally integrable and `g : E → F` of class `C^m` with compact support,
   `iteratedFDeriv ℝ m (f ⋆[lsmul ℝ ℝ, volume] g) = f ⋆[lsmul ℝ ℝ, volume] iteratedFDeriv ℝ m g`.
2. **Mollification of weak `s`-harmonic Sobolev functions
   (`fracLaplacianPointwise_convolution_eq_zero`)**:
   convolving a weak `s`-harmonic function `u ∈ H^s(E)` on an open set `Ω` with a smooth bump `η`
   supported in `closedBall 0 δ` produces a smooth function `w = u.toLp ⋆ η` satisfying
   `(-Δ)^s w(x) = 0` pointwise at every `x` with `tsupport (y ↦ η (x - y)) ⊆ Ω`.
3. **Dipierro–Savin–Valdinoci smooth `C^k` `s`-harmonic Runge approximation
   (`exists_smooth_sharmonic_approx_ball`, `exists_antisymm_smooth_sharmonic_approx_ball`,
   `not_exists_sharmonic_approx_zero_outside_same_ball`)**:
   every `f ∈ C^k(closedBall 0 r)` can be approximated within `< ε` in all derivatives of order
   `m ≤ k` on `ball 0 r` by `v ∈ C_c^∞(ball 0 R)` (`R > r`) satisfying `(-Δ)^s v = 0` pointwise on
   `ball 0 r`, preserving antisymmetry `u(Q x) = -u(x)` under any involutive linear isometry `Q`,
   while `R > r` is sharp.

## Main declarations

* `TauCeti.RealFracSobolev.iteratedFDeriv_lsmul_convolution_right`
* `TauCeti.RealFracSobolev.fracLaplacianPointwise_convolution_eq_zero`
* `TauCeti.RealFracSobolev.exists_smooth_sharmonic_approx_ball`
* `TauCeti.RealFracSobolev.exists_antisymm_smooth_sharmonic_approx_ball`
* `TauCeti.RealFracSobolev.not_exists_sharmonic_approx_zero_outside_same_ball`
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open PaperLib.FractionalSobolev
namespace TauCeti.RealFracSobolev

open ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped ContDiff Convolution ENNReal InnerProductSpace NNReal Pointwise Real Topology

section SmoothRunge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma precompR_lsmul_eq [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] :
    (lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).precompR E =
      (lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F)) := by
  ext B v
  rfl

/-- Differentiating a scalar-left convolution `f ⋆[lsmul ℝ ℝ, volume] g` `m` times differentiates
the compactly supported `C^m` right factor `g`. -/
theorem iteratedFDeriv_lsmul_convolution_right {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {m : ℕ} {f : E → ℝ}
    (hf : LocallyIntegrable f volume) {g : E → F}
    (hcg : HasCompactSupport g) (hg : ContDiff ℝ m g) :
    iteratedFDeriv ℝ m (f ⋆[lsmul ℝ ℝ, volume] g) =
      f ⋆[lsmul ℝ ℝ, volume] iteratedFDeriv ℝ m g := by
  induction m generalizing F with
  | zero =>
    funext x
    simp only [convolution_def, lsmul_apply]
    have hint : Integrable (fun t : E ↦ f t • g (x - t)) volume :=
      hcg.convolutionExists_right (lsmul ℝ ℝ) hf hg.continuous x
    let e0 := (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv
    have hcomm := e0.toContinuousLinearMap.integral_comp_comm hint
    rw [iteratedFDeriv_zero_eq_comp]
    change e0 (∫ t : E, f t • g (x - t)) = ∫ t : E, f t • (iteratedFDeriv ℝ 0 g (x - t))
    rw [← ContinuousLinearEquiv.coe_coe, ← hcomm]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [map_smul, iteratedFDeriv_zero_eq_comp]
    rfl
  | succ m ih =>
    have hgm : ContDiff ℝ m g := hg.of_le (by exact_mod_cast Nat.le_succ m)
    have hfg1 : ContDiff ℝ 1 (iteratedFDeriv ℝ m g) :=
      hg.iteratedFDeriv_right (by exact_mod_cast (by omega : 1 + m ≤ m + 1))
    have hcfg : HasCompactSupport (iteratedFDeriv ℝ m g) := hcg.iteratedFDeriv m
    funext x
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih hcg hgm]
    have hfd : fderiv ℝ (f ⋆[lsmul ℝ ℝ, volume] iteratedFDeriv ℝ m g) x =
        (f ⋆[lsmul ℝ ℝ, volume] fderiv ℝ (iteratedFDeriv ℝ m g)) x := by
      have hhas := hcfg.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf hfg1 x
      rw [precompR_lsmul_eq] at hhas
      exact hhas.fderiv
    rw [hfd]
    let e := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (m + 1) ↦ E) F).symm.toContinuousLinearEquiv
    have hint : Integrable
        (fun t : E ↦ f t • fderiv ℝ (iteratedFDeriv ℝ m g) (x - t)) volume :=
      (hcfg.fderiv ℝ).convolutionExists_right (lsmul ℝ ℝ) hf
        (hfg1.continuous_fderiv one_ne_zero) x
    have hcomm := e.toContinuousLinearMap.integral_comp_comm hint
    change e (∫ t : E, f t • fderiv ℝ (iteratedFDeriv ℝ m g) (x - t)) =
      ∫ t : E, f t • iteratedFDeriv ℝ (m + 1) g (x - t)
    rw [← ContinuousLinearEquiv.coe_coe, ← hcomm]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [map_smul, iteratedFDeriv_succ_eq_comp_left]
    rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma second_diff_le_of_contDiff [NormedSpace ℝ E] {φ : E → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {M₂ : ℝ} (hM₂ : ∀ z : E, ‖iteratedFDeriv ℝ 2 φ z‖ ≤ M₂) (y h : E) :
    |φ (y + h) + φ (y - h) - 2 * φ y| ≤ 2 * M₂ * ‖h‖ ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ φ (y + t • h) + φ (y - t • h) - 2 * φ y
  let g' : ℝ → ℝ := fun t ↦ (fderiv ℝ φ (y + t • h) - fderiv ℝ φ (y - t • h)) h
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hfdd : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by simp)
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ y + u • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add y
    have h2 : HasDerivAt (fun u : ℝ ↦ y - u • h) (-h) t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_sub y
    have hf1 : HasDerivAt (fun u : ℝ ↦ φ (y + u • h)) (fderiv ℝ φ (y + t • h) h) t :=
      hφd.differentiableAt.hasFDerivAt.comp_hasDerivAt t h1
    have hf2 : HasDerivAt (fun u : ℝ ↦ φ (y - u • h)) (-(fderiv ℝ φ (y - t • h) h)) t := by
      simpa [Function.comp_def] using hφd.differentiableAt.hasFDerivAt.comp_hasDerivAt t h2
    have h_eq : g' t = fderiv ℝ φ (y + t • h) h + -(fderiv ℝ φ (y - t • h) h) := by
      simp [g', sub_eq_add_neg]
    exact h_eq ▸ (hf1.add hf2).sub_const (2 * φ y)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t‖ ≤ 2 * M₂ * ‖h‖ ^ 2 := fun t ht ↦ by
    have hseg : ∀ z : E, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M₂ := fun z ↦ by
      have hn : ‖iteratedFDeriv ℝ 1 (fderiv ℝ φ) z‖ = ‖iteratedFDeriv ℝ 2 φ z‖ :=
        norm_iteratedFDeriv_fderiv
      rw [norm_iteratedFDeriv_one] at hn
      exact hn ▸ hM₂ z
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hfdd.differentiableAt) (fun z _ ↦ hseg z)
      (mem_univ (y - t • h)) (mem_univ (y + t • h))
    have hdist : ‖(y + t • h) - (y - t • h)‖ ≤ 2 * ‖h‖ := by
      have heq : (y + t • h) - (y - t • h) = (2 * t) • h := by
        calc (y + t • h) - (y - t • h) = t • h + t • h := by abel
          _ = (2 * t) • h := by rw [← add_smul]; ring_nf
      rw [heq, norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
      nlinarith [ht.2, norm_nonneg h]
    calc ‖g' t‖ ≤ ‖fderiv ℝ φ (y + t • h) - fderiv ℝ φ (y - t • h)‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ h
      _ ≤ (M₂ * ‖(y + t • h) - (y - t • h)‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right hmv (norm_nonneg h)
      _ ≤ (M₂ * (2 * ‖h‖)) * ‖h‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hM₂_nn) (norm_nonneg h)
      _ = 2 * M₂ * ‖h‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) hbd
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp [g]; ring
  have hg1 : g 1 = φ (y + h) + φ (y - h) - 2 * φ y := by simp [g]
  rw [hg1, hg0, sub_zero, Real.norm_eq_abs] at hmvt
  simpa using hmvt

/-- Convolving `u.toLp` (`u : RealFracSobolev E s`) with a smooth compactly supported kernel `η`
annihilates `fracLaplacianPointwise s` at every point `x` where the shifted kernel `y ↦ η (x - y)`
is compactly supported in `Ω` and `u` is weakly `s`-harmonic on `Ω`. -/
theorem fracLaplacianPointwise_convolution_eq_zero [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) {Ω : Set E} (u : RealFracSobolev E s)
    (hu_harm : ∀ (φ : E → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
      tsupport φ ⊆ Ω → u.fracDirichletForm (ofCompactSupport hφ hc) = 0)
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    {x : E} (hx : tsupport (fun y : E ↦ η (x - y)) ⊆ Ω) :
    fracLaplacianPointwise s (u.toLp ⋆[lsmul ℝ ℝ, volume] η) x = 0 := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hα_pos : 0 < α := by have := Module.finrank_pos (R := ℝ) (M := E); positivity
  set φx : E → ℝ := fun y ↦ η (x - y)
  have hφx : ContDiff ℝ (⊤ : ℕ∞) φx := hη.comp (contDiff_const.sub contDiff_id)
  have hφxc : HasCompactSupport φx := by
    have heq : φx = η ∘ Equiv.subLeft x := rfl
    rw [heq]
    exact hηc.comp_homeomorph (Homeomorph.subLeft x)
  have hpair0 : fracLaplacianPairing s u.toLp φx = 0 := by
    rw [fracLaplacianPairing_eq_fracDirichletForm hs₀ hs₁ u hφx hφxc]
    exact hu_harm φx hφx hφxc hx
  obtain ⟨M₂, hM₂_nn, hM₂⟩ : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ z : E, ‖iteratedFDeriv ℝ 2 φx z‖ ≤ M₂ := by
    obtain ⟨C₂, _, hC₂⟩ := hφxc.exists_bound_iteratedFDeriv hφx 2
    exact ⟨max C₂ 0, le_max_right _ _, fun z ↦ (hC₂ 2 le_rfl z).trans (le_max_left _ _)⟩
  obtain ⟨R₀, hR₀_pos, hsuppR⟩ : ∃ R₀ : ℝ, 0 < R₀ ∧ tsupport φx ⊆ closedBall (0 : E) R₀ := by
    obtain ⟨R₁, hR₁⟩ := hφxc.isBounded.subset_closedBall (0 : E)
    exact ⟨max R₁ 1, by positivity,
      hR₁.trans (closedBall_subset_closedBall (le_max_left R₁ 1))⟩
  let F : E × E → ℝ := fun p ↦
    u.toLp p.1 * ((φx (p.1 + p.2) + φx (p.1 - p.2) - 2 * φx p.1) / ‖p.2‖ ^ α)
  have hmF : AEStronglyMeasurable F ((volume : Measure E).prod volume) := by
    have hm1 : Continuous (fun p : E × E ↦ φx (p.1 + p.2) + φx (p.1 - p.2) - 2 * φx p.1) := by
      fun_prop
    have hm2 : Measurable (fun p : E × E ↦ (‖p.2‖ ^ α)⁻¹) :=
      ((measurable_norm.comp measurable_snd).pow_const α).inv
    exact (Lp.aestronglyMeasurable u.toLp).comp_fst.mul
      ((hm1.aestronglyMeasurable.mul hm2.aestronglyMeasurable).congr
        (.of_forall fun p ↦ (div_eq_mul_inv _ _).symm))
  have hloc_u : LocallyIntegrable u.toLp volume := (Lp.memLp u.toLp).locallyIntegrable one_le_two
  have hint_near : IntegrableOn F (univ ×ˢ ball (0 : E) 1) ((volume : Measure E).prod volume) := by
    have hu_cb : Integrable
        ((closedBall (0 : E) (R₀ + 1)).indicator fun y : E ↦ |u.toLp y|) volume := by
      rw [integrable_indicator_iff isClosed_closedBall.measurableSet]
      exact (hloc_u.integrableOn_isCompact (isCompact_closedBall (0 : E) (R₀ + 1))).norm
    have hk_ball : IntegrableOn (fun h : E ↦ 2 * M₂ * ‖h‖ ^ (2 - α)) (ball (0 : E) 1) volume := by
      have hb0 := TauCeti.integrableOn_norm_rpow_ball (mu := (volume : Measure E))
        (s := 2 - α) (R := 1) (by dsimp [α]; linarith)
      exact hb0.const_mul (2 * M₂)
    have hdom : IntegrableOn
        (fun p : E × E ↦
          ((closedBall (0 : E) (R₀ + 1)).indicator (fun y : E ↦ |u.toLp y|) p.1) *
            (2 * M₂ * ‖p.2‖ ^ (2 - α)))
        (univ ×ˢ ball (0 : E) 1) ((volume : Measure E).prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      exact hu_cb.integrableOn.mul_prod hk_ball
    refine hdom.mono' hmF.restrict ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod isOpen_ball.measurableSet)]
      with p ⟨_, hp2⟩
    rw [mem_ball_zero_iff] at hp2
    dsimp only [F]
    by_cases hy_in : p.1 ∈ closedBall (0 : E) (R₀ + 1)
    · rw [indicator_of_mem hy_in, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg p.2) _)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      by_cases hh0 : p.2 = 0
      · rw [hh0]
        simp only [norm_zero, Real.zero_rpow hα_pos.ne', div_zero]
        positivity
      · have hnp : 0 < ‖p.2‖ := norm_pos_iff.mpr hh0
        calc |φx (p.1 + p.2) + φx (p.1 - p.2) - 2 * φx p.1| / ‖p.2‖ ^ α
            ≤ (2 * M₂ * ‖p.2‖ ^ 2) / ‖p.2‖ ^ α :=
              div_le_div_of_nonneg_right (second_diff_le_of_contDiff hφx hM₂ p.1 p.2)
                (Real.rpow_nonneg hnp.le _)
          _ = 2 * M₂ * ‖p.2‖ ^ (2 - α) := by
              rw [mul_div_assoc, ← Real.rpow_two, ← Real.rpow_sub hnp]
    · have hgt : R₀ + 1 < ‖p.1‖ := by simpa [mem_closedBall_zero_iff] using hy_in
      have hz1 : φx (p.1 + p.2) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have h1 : ‖p.1 + p.2‖ ≤ R₀ := by simpa [mem_closedBall_zero_iff] using hsuppR hm
        have h2 : ‖p.1‖ - ‖p.2‖ ≤ ‖p.1 + p.2‖ := by
          have := norm_sub_norm_le p.1 (-p.2)
          rwa [norm_neg, sub_neg_eq_add] at this
        linarith
      have hz2 : φx (p.1 - p.2) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have h1 : ‖p.1 - p.2‖ ≤ R₀ := by simpa [mem_closedBall_zero_iff] using hsuppR hm
        have h2 : ‖p.1‖ - ‖p.2‖ ≤ ‖p.1 - p.2‖ := norm_sub_norm_le p.1 p.2
        linarith
      have hz3 : φx p.1 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have h1 : ‖p.1‖ ≤ R₀ := by simpa [mem_closedBall_zero_iff] using hsuppR hm
        linarith
      rw [hz1, hz2, hz3]
      simp only [add_zero, mul_zero, sub_zero, zero_div, norm_zero, indicator_of_notMem hy_in,
        zero_mul]
      exact le_rfl
  have hint_far : IntegrableOn F (univ ×ˢ (ball (0 : E) 1)ᶜ)
      ((volume : Measure E).prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    have hmF_rest : AEStronglyMeasurable F
        ((volume.restrict (univ : Set E)).prod (volume.restrict (ball (0 : E) 1)ᶜ)) := by
      rw [Measure.prod_restrict]
      exact hmF.restrict
    refine ⟨hmF_rest, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hmF_rest.eNorm]
    have hφ_lp : MemLp φx 2 volume := hφx.continuous.memLp_of_hasCompactSupport hφxc
    set K₂ : ℝ := 4 * ‖u.toLp‖ * ‖hφ_lp.toLp φx‖
    have hK₂_nn : 0 ≤ K₂ := by positivity
    obtain ⟨hk_compl, _⟩ := integral_norm_sub_rpow_compl_ball (E := E) (α := -α) (R := 1)
      (by dsimp [α]; linarith) zero_lt_one (0 : E)
    have hslice_le : ∀ h : E,
        (∫⁻ y in univ, ‖F (y, h)‖ₑ) ≤ ENNReal.ofReal (K₂ * ‖h‖ ^ (-α)) := fun h ↦ by
      rw [Measure.restrict_univ]
      have hdiff_lp : MemLp (fun y : E ↦ φx (y + h) + φx (y - h) - 2 * φx y) 2 volume :=
        ((hφ_lp.comp_measurePreserving (measurePreserving_add_right volume h)).add
          (hφ_lp.comp_measurePreserving (measurePreserving_sub_right volume h))).sub
          (hφ_lp.const_mul 2)
      have hmul_int : Integrable
          (fun y : E ↦ |u.toLp y * (φx (y + h) + φx (y - h) - 2 * φx y)|) volume :=
        ((Lp.memLp u.toLp).integrable_mul hdiff_lp).abs
      have hcs : ∫ y : E, |u.toLp y * (φx (y + h) + φx (y - h) - 2 * φx y)| ≤ K₂ := by
        have h1 : ‖(hφ_lp.comp_measurePreserving (measurePreserving_add_right volume h)).toLp _‖ =
            ‖hφ_lp.toLp φx‖ := by
          rw [Lp.norm_def, Lp.norm_def]
          congr 1
          rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _), eLpNorm_congr_ae (hφ_lp.coeFn_toLp)]
          exact eLpNorm_comp_measurePreserving hφ_lp.aestronglyMeasurable
            (measurePreserving_add_right volume h)
        have h2 : ‖(hφ_lp.comp_measurePreserving (measurePreserving_sub_right volume h)).toLp _‖ =
            ‖hφ_lp.toLp φx‖ := by
          rw [Lp.norm_def, Lp.norm_def]
          congr 1
          rw [eLpNorm_congr_ae (MemLp.coeFn_toLp _), eLpNorm_congr_ae (hφ_lp.coeFn_toLp)]
          exact eLpNorm_comp_measurePreserving hφ_lp.aestronglyMeasurable
            (measurePreserving_sub_right volume h)
        have h3 : ‖(hφ_lp.const_mul 2).toLp _‖ = 2 * ‖hφ_lp.toLp φx‖ := by
          have heq : (hφ_lp.const_mul 2).toLp _ = (2 : ℝ) • hφ_lp.toLp φx := by
            refine Lp.ext ?_
            filter_upwards [(hφ_lp.const_mul 2).coeFn_toLp,
              Lp.coeFn_smul (2 : ℝ) (hφ_lp.toLp φx), hφ_lp.coeFn_toLp] with y hy1 hy2 hy3
            rw [hy1, hy2, Pi.smul_apply, hy3, smul_eq_mul]
          rw [heq, norm_smul, Real.norm_of_nonneg zero_le_two]
        have hnorm_le : ‖hdiff_lp.toLp _‖ ≤ 4 * ‖hφ_lp.toLp φx‖ := by
          have hadd_sub : hdiff_lp.toLp _ =
              ((hφ_lp.comp_measurePreserving (measurePreserving_add_right volume h)).toLp _ +
                (hφ_lp.comp_measurePreserving (measurePreserving_sub_right volume h)).toLp _) -
                (hφ_lp.const_mul 2).toLp _ := by
            refine Lp.ext ?_
            filter_upwards [hdiff_lp.coeFn_toLp,
              Lp.coeFn_sub
                ((hφ_lp.comp_measurePreserving (measurePreserving_add_right volume h)).toLp _ +
                  (hφ_lp.comp_measurePreserving (measurePreserving_sub_right volume h)).toLp _)
                ((hφ_lp.const_mul 2).toLp _),
              Lp.coeFn_add
                ((hφ_lp.comp_measurePreserving (measurePreserving_add_right volume h)).toLp _)
                ((hφ_lp.comp_measurePreserving (measurePreserving_sub_right volume h)).toLp _),
              (hφ_lp.comp_measurePreserving (measurePreserving_add_right volume h)).coeFn_toLp,
              (hφ_lp.comp_measurePreserving (measurePreserving_sub_right volume h)).coeFn_toLp,
              (hφ_lp.const_mul 2).coeFn_toLp] with y ha hb hc hd he hf
            rw [ha, hb, Pi.sub_apply, hc, Pi.add_apply, hd, he, hf]
            rfl
          rw [hadd_sub]
          calc ‖((hφ_lp.comp_measurePreserving (measurePreserving_add_right volume h)).toLp _ +
                (hφ_lp.comp_measurePreserving (measurePreserving_sub_right volume h)).toLp _) -
                (hφ_lp.const_mul 2).toLp _‖
              ≤ ‖(hφ_lp.comp_measurePreserving (measurePreserving_add_right volume h)).toLp _ +
                  (hφ_lp.comp_measurePreserving (measurePreserving_sub_right volume h)).toLp _‖ +
                  ‖(hφ_lp.const_mul 2).toLp _‖ := norm_sub_le _ _
            _ ≤ ‖(hφ_lp.comp_measurePreserving (measurePreserving_add_right volume h)).toLp _‖ +
                  ‖(hφ_lp.comp_measurePreserving (measurePreserving_sub_right volume h)).toLp _‖ +
                  ‖(hφ_lp.const_mul 2).toLp _‖ :=
                add_le_add (norm_add_le _ _) le_rfl
            _ = 4 * ‖hφ_lp.toLp φx‖ := by rw [h1, h2, h3]; ring
        have hinner_eq : (∫ y : E, |u.toLp y * (φx (y + h) + φx (y - h) - 2 * φx y)|) =
            ⟪(Lp.memLp u.toLp).abs.toLp _, hdiff_lp.abs.toLp _⟫_ℝ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(Lp.memLp u.toLp).abs.coeFn_toLp, hdiff_lp.abs.coeFn_toLp]
            with y hy1 hy2
          rw [RCLike.inner_apply, conj_trivial, hy1, hy2, Pi.abs_apply, Pi.abs_apply, mul_comm,
            abs_mul]
        have hn1 : ‖(Lp.memLp u.toLp).abs.toLp _‖ = ‖u.toLp‖ := by
          rw [Lp.norm_def, Lp.norm_def]
          congr 1
          refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
          filter_upwards [(Lp.memLp u.toLp).abs.coeFn_toLp] with y hy
          rw [hy, Pi.abs_apply, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
        have hn2 : ‖hdiff_lp.abs.toLp _‖ = ‖hdiff_lp.toLp _‖ := by
          rw [Lp.norm_def, Lp.norm_def]
          congr 1
          refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
          filter_upwards [hdiff_lp.abs.coeFn_toLp, hdiff_lp.coeFn_toLp] with y hy1 hy2
          rw [hy1, hy2, Pi.abs_apply, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
        calc ∫ y : E, |u.toLp y * (φx (y + h) + φx (y - h) - 2 * φx y)|
            = ⟪(Lp.memLp u.toLp).abs.toLp _, hdiff_lp.abs.toLp _⟫_ℝ := hinner_eq
          _ ≤ ‖(Lp.memLp u.toLp).abs.toLp _‖ * ‖hdiff_lp.abs.toLp _‖ := real_inner_le_norm _ _
          _ = ‖u.toLp‖ * ‖hdiff_lp.toLp _‖ := by rw [hn1, hn2]
          _ ≤ ‖u.toLp‖ * (4 * ‖hφ_lp.toLp φx‖) :=
              mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _)
          _ = K₂ := by dsimp [K₂]; ring
      have hpull : ∀ y : E, ‖F (y, h)‖ₑ =
          ENNReal.ofReal (|u.toLp y * (φx (y + h) + φx (y - h) - 2 * φx y)| * ‖h‖ ^ (-α)) :=
        fun y ↦ by
          dsimp only [F]
          rw [Real.eNorm_eq_ofReal_abs, ← mul_div_assoc, abs_div,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _), div_eq_mul_inv,
            Real.rpow_neg (norm_nonneg h)]
      rw [lintegral_congr hpull, ← ofReal_integral_eq_lintegral_ofReal
        (hmul_int.mul_const _) (.of_forall fun _ ↦ by positivity), integral_mul_const]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hcs (Real.rpow_nonneg (norm_nonneg h) _))
    have hk_int : IntegrableOn (fun h : E ↦ K₂ * ‖h‖ ^ (-α)) (ball (0 : E) 1)ᶜ volume :=
      (hk_compl.const_mul K₂).congr (.of_forall fun h ↦ by simp)
    calc (∫⁻ h in (ball (0 : E) 1)ᶜ, ∫⁻ y in univ, ‖F (y, h)‖ₑ)
        ≤ ∫⁻ h in (ball (0 : E) 1)ᶜ, ENNReal.ofReal (K₂ * ‖h‖ ^ (-α)) :=
          setLIntegral_mono_ae (by measurability) (.of_forall fun h _ ↦ hslice_le h)
      _ = ENNReal.ofReal (∫ h in (ball (0 : E) 1)ᶜ, K₂ * ‖h‖ ^ (-α)) :=
          (ofReal_integral_eq_lintegral_ofReal hk_int
            (.of_forall fun h ↦ mul_nonneg hK₂_nn (Real.rpow_nonneg (norm_nonneg h) _))).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hprod_int : Integrable F ((volume : Measure E).prod volume) := by
    rw [← integrableOn_univ]
    have huniv : (univ : Set (E × E)) =
        (univ ×ˢ ball (0 : E) 1) ∪ (univ ×ˢ (ball (0 : E) 1)ᶜ) := by
      ext p; simp [lt_or_ge]
    rw [huniv]
    exact hint_near.union hint_far
  set w : E → ℝ := u.toLp ⋆[lsmul ℝ ℝ, volume] η
  have hw_diff : ∀ h : E, w (x + h) + w (x - h) - 2 * w x =
      ∫ y : E, u.toLp y * (φx (y - h) + φx (y + h) - 2 * φx y) := fun h ↦ by
    have hi1 : Integrable (fun y : E ↦ u.toLp y * η (x + h - y)) volume :=
      (hηc.convolutionExists_right (lsmul ℝ ℝ) hloc_u hη.continuous (x + h)).congr
        (.of_forall fun _ ↦ rfl)
    have hi2 : Integrable (fun y : E ↦ u.toLp y * η (x - h - y)) volume :=
      (hηc.convolutionExists_right (lsmul ℝ ℝ) hloc_u hη.continuous (x - h)).congr
        (.of_forall fun _ ↦ rfl)
    have hi3 : Integrable (fun y : E ↦ u.toLp y * η (x - y)) volume :=
      (hηc.convolutionExists_right (lsmul ℝ ℝ) hloc_u hη.continuous x).congr
        (.of_forall fun _ ↦ rfl)
    have hadd : w (x + h) + w (x - h) - 2 * w x =
        (∫ y : E, u.toLp y * η (x + h - y)) + (∫ y : E, u.toLp y * η (x - h - y)) -
          2 * ∫ y : E, u.toLp y * η (x - y) := by
      simp [w, convolution_def, lsmul_apply]
    have h12 : (∫ y : E, u.toLp y * η (x + h - y)) + (∫ y : E, u.toLp y * η (x - h - y)) =
        ∫ y : E, (u.toLp y * η (x + h - y) + u.toLp y * η (x - h - y)) :=
      (integral_add hi1 hi2).symm
    have h3 : 2 * (∫ y : E, u.toLp y * η (x - y)) =
        ∫ y : E, 2 * (u.toLp y * η (x - y)) :=
      (integral_const_mul 2 _).symm
    have h123 : (∫ y : E, (u.toLp y * η (x + h - y) + u.toLp y * η (x - h - y))) -
        (∫ y : E, 2 * (u.toLp y * η (x - y))) =
        ∫ y : E, ((u.toLp y * η (x + h - y) + u.toLp y * η (x - h - y)) -
          2 * (u.toLp y * η (x - y))) :=
      (integral_sub (f := fun y : E ↦ u.toLp y * η (x + h - y) + u.toLp y * η (x - h - y))
        (g := fun y : E ↦ 2 * (u.toLp y * η (x - y))) (hi1.add hi2) (hi3.const_mul 2)).symm
    rw [hadd, h12, h3, h123]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [φx]
    have ha : x + h - y = x - (y - h) := by abel
    have hb : x - h - y = x - (y + h) := by abel
    rw [ha, hb]
    ring
  rw [fracLaplacianPointwise_def]
  have hint_eq : (∫ h : E, (w (x + h) + w (x - h) - 2 * w x) / ‖h‖ ^ α) =
      ∫ h : E, ∫ y : E, F (y, h) := by
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    dsimp only [F]
    rw [hw_diff h, ← integral_div]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    ring
  have hswap := (integral_integral_swap (f := fun y h ↦ F (y, h)) hprod_int).symm
  have hpair_expand : fracLaplacianPairing s u.toLp φx =
      -(MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) / 2) *
        ∫ y : E, ∫ h : E, F (y, h) := by
    rw [fracLaplacianPairing_def, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [F]
    rw [fracLaplacianPointwise_def]
    change u.toLp y * (-(MeasureTheory.fractionalKernelConst (Module.finrank ℝ E) (2 * s) / 2) *
      ∫ h : E, (φx (y + h) + φx (y - h) - 2 * φx y) / ‖h‖ ^ α) = _
    rw [mul_left_comm (u.toLp y), ← integral_const_mul (u.toLp y)]
  rw [hint_eq, hswap, ← hpair_expand, hpair0]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma iteratedFDeriv_comp_smul_ball [NormedSpace ℝ E] {m : ℕ} (f : E → ℝ) {r c : ℝ}
    (hc : 0 < c) {x : E} (hx : x ∈ ball (0 : E) (r / c)) :
    iteratedFDeriv ℝ m (fun y : E ↦ f (c • y)) x = c ^ m • iteratedFDeriv ℝ m f (c • x) := by
  let L : E ≃L[ℝ] E :=
    { toFun := fun y ↦ c • y
      invFun := fun y ↦ c⁻¹ • y
      map_add' := fun u v ↦ smul_add c u v
      map_smul' := fun s u ↦ smul_comm c s u
      left_inv := fun y ↦ inv_smul_smul₀ hc.ne' y
      right_inv := fun y ↦ smul_inv_smul₀ hc.ne' y
      continuous_toFun := continuous_id.const_smul c
      continuous_invFun := continuous_id.const_smul c⁻¹ }
  have hL_apply : ∀ y : E, L y = c • y := fun _ ↦ rfl
  have hcx : L x ∈ ball (0 : E) r := by
    rw [mem_ball_zero_iff] at hx ⊢
    rw [hL_apply, norm_smul, Real.norm_of_nonneg hc.le, mul_comm]
    exact (lt_div_iff₀ hc).mp hx
  have hopen_pre : IsOpen (L ⁻¹' ball (0 : E) r) := isOpen_ball.preimage L.continuous
  have hx_pre : x ∈ L ⁻¹' ball (0 : E) r := hcx
  have hw1 : iteratedFDeriv ℝ m (f ∘ L) x =
      iteratedFDerivWithin ℝ m (f ∘ L) (L ⁻¹' ball (0 : E) r) x :=
    (iteratedFDerivWithin_of_isOpen m hopen_pre hx_pre).symm
  have hw2 : iteratedFDeriv ℝ m f (L x) =
      iteratedFDerivWithin ℝ m f (ball (0 : E) r) (L x) :=
    (iteratedFDerivWithin_of_isOpen m isOpen_ball hcx).symm
  have hcomp := L.iteratedFDerivWithin_comp_right f isOpen_ball.uniqueDiffOn hcx m
  change iteratedFDeriv ℝ m (f ∘ L) x = c ^ m • iteratedFDeriv ℝ m f (L x)
  rw [hw1, hcomp, ← hw2]
  ext v
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_apply,
    ContinuousLinearEquiv.coe_coe, hL_apply, smul_eq_mul]
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp [Finset.prod_const, smul_eq_mul]

/-- **Dipierro–Savin–Valdinoci Smooth `C^k` Fractional Harmonic Runge Theorem** (Dipierro, Savin,
and Valdinoci, *J. Eur. Math. Soc. (JEMS)* **19** (2017), no. 4, 957–966, Theorem 1.1, with smooth
mollification): for `[Nontrivial E]`, `0 < s < 1`, `k : ℕ`, `0 < r`, `f : E → ℝ` satisfying
`ContDiffOn ℝ k f (closedBall (0 : E) r)`, and `0 < ε`, there exist `R > r` and a smooth function
`v : E → ℝ` such that `v = 0` outside `ball 0 R`, `fracLaplacianPointwise s v x = 0` for all
`x ∈ ball 0 r`, and `‖iteratedFDeriv ℝ m (v - f) x‖ < ε` for all `m ≤ k` and `x ∈ ball 0 r`. -/
theorem exists_smooth_sharmonic_approx_ball [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (k : ℕ) {r : ℝ} (hr : 0 < r)
    {f : E → ℝ} (hf : ContDiffOn ℝ k f (closedBall (0 : E) r))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : ℝ) (v : E → ℝ),
      r < R ∧
      ContDiff ℝ (⊤ : ℕ∞) v ∧
      (∀ x ∉ ball (0 : E) R, v x = 0) ∧
      (∀ x ∈ ball (0 : E) r, fracLaplacianPointwise s v x = 0) ∧
      (∀ m ≤ k, ∀ x ∈ ball (0 : E) r, ‖iteratedFDeriv ℝ m (v - f) x‖ < ε) := by
  have hcb_ud : UniqueDiffOn ℝ (closedBall (0 : E) r) :=
    uniqueDiffOn_convex (convex_closedBall (0 : E) r)
      ⟨0, interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self hr)⟩
  have hf_ball : ContDiffOn ℝ k f (ball (0 : E) r) := hf.mono ball_subset_closedBall
  have huc : ∀ m ≤ k, UniformContinuousOn
      (iteratedFDerivWithin ℝ m f (closedBall (0 : E) r)) (closedBall (0 : E) r) := fun m hm ↦
    (isCompact_closedBall (0 : E) r).uniformContinuousOn_of_continuous
      (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm) hcb_ud)
  have hbd_f : ∃ Mf : ℝ, 0 ≤ Mf ∧ ∀ m ≤ k, ∀ x ∈ closedBall (0 : E) r,
      ‖iteratedFDerivWithin ℝ m f (closedBall (0 : E) r) x‖ ≤ Mf := by
    let b : ℕ → ℝ := fun m ↦
      if m ≤ k then
        sSup ((fun x ↦ ‖iteratedFDerivWithin ℝ m f (closedBall (0 : E) r) x‖) ''
          closedBall (0 : E) r)
      else 0
    refine ⟨max 0 ((Finset.range (k + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩ b),
      le_max_left _ _, fun m hm x hx ↦ ?_⟩
    have hc_m : ContinuousOn (fun y ↦ ‖iteratedFDerivWithin ℝ m f (closedBall (0 : E) r) y‖)
        (closedBall (0 : E) r) :=
      (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm) hcb_ud).norm
    have hbdd_m : BddAbove ((fun y ↦ ‖iteratedFDerivWithin ℝ m f (closedBall (0 : E) r) y‖) ''
        closedBall (0 : E) r) :=
      ((isCompact_closedBall (0 : E) r).image_of_continuousOn hc_m).bddAbove
    have hle_b : ‖iteratedFDerivWithin ℝ m f (closedBall (0 : E) r) x‖ ≤ b m := by
      dsimp only [b]
      split_ifs
      exact le_csSup hbdd_m ⟨x, hx, rfl⟩
    exact hle_b.trans ((Finset.le_sup' b (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans
      (le_max_right _ _))
  obtain ⟨Mf, hMf_nn, hMf⟩ := hbd_f
  have hex_δ₁ : ∃ δ₁ > 0, ∀ m ≤ k, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      dist x y < δ₁ →
        ‖iteratedFDerivWithin ℝ m f (closedBall (0 : E) r) x -
          iteratedFDerivWithin ℝ m f (closedBall (0 : E) r) y‖ < ε / 6 := by
    choose d hd_pos hd using fun m : Fin (k + 1) ↦
      Metric.uniformContinuousOn_iff.mp (huc m.1 (Nat.le_of_lt_succ m.2)) (ε / 6) (by positivity)
    refine ⟨Finset.univ.inf' Finset.univ_nonempty d,
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun m _ ↦ hd_pos m,
      fun m hm x hx y hy hxy ↦ ?_⟩
    have hlt := lt_of_lt_of_le hxy
      (Finset.inf'_le d (Finset.mem_univ (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (k + 1))))
    simpa [dist_eq_norm] using hd ⟨m, Nat.lt_succ_of_le hm⟩ x hx y hy hlt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hex_δ₁
  have hpow_lim : Tendsto (fun θ : ℝ ↦ (1 - (1 - θ) ^ k) * (Mf + 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun θ : ℝ ↦ (1 - (1 - θ) ^ k) * (Mf + 1)) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨θ, hθ_pos, hθ_half, hθ_r, hθ_pow⟩ :
      ∃ θ : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ θ * r < δ₁ ∧ (1 - (1 - θ) ^ k) * (Mf + 1) < ε / 6 := by
    have hev1 : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ < 1 / 2 :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) fun _ h ↦ h.2
    have hev2 : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ < δ₁ / r :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT (div_pos hδ₁_pos hr)) fun _ h ↦ h.2
    have hev3 : ∀ᶠ θ : ℝ in 𝓝[>] 0, (1 - (1 - θ) ^ k) * (Mf + 1) < ε / 6 :=
      hpow_lim.eventually (gt_mem_nhds (by positivity))
    obtain ⟨θ, h⟩ := ((hev1.and (hev2.and hev3)).and self_mem_nhdsWithin).exists
    exact ⟨θ, h.2, h.1.1, (lt_div_iff₀ hr).mp h.1.2.1, h.1.2.2⟩
  let χ : ContDiffBump (0 : E) :=
    { rIn := r * (1 + θ / 4)
      rOut := r * (1 + θ / 2)
      rIn_pos := by positivity
      rIn_lt_rOut := by nlinarith }
  set cθ : ℝ := 1 - θ
  have hcθ_pos : 0 < cθ := by dsimp [cθ]; linarith
  have hcθ_lt1 : cθ < 1 := by dsimp [cθ]; linarith
  have hrad_gt : r * (1 + θ / 2) < r / cθ := by
    rw [lt_div_iff₀ hcθ_pos]
    dsimp [cθ]
    calc r * (1 + θ / 2) * (1 - θ) = r - r * (θ / 2 + θ ^ 2 / 2) := by ring
      _ < r := sub_lt_self r (by positivity)
  set g : E → ℝ := fun x ↦ χ x * f (cθ • x)
  have hg_supp : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E) (r * (1 + θ / 2))) fun x hx ↦ by
      rw [mem_closedBall_zero_iff]
      by_contra! hgt
      have hχ0 : χ x = 0 := χ.zero_of_le_dist (by simpa [dist_zero_right] using hgt.le)
      exact hx (by simp [g, hχ0])
  have hg_cd : ContDiff ℝ k g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx_in : x ∈ ball (0 : E) (r / cθ)
    · have hscale : ContDiffOn ℝ k (fun y : E ↦ f (cθ • y)) (ball (0 : E) (r / cθ)) :=
        hf_ball.comp (contDiff_id.const_smul cθ).contDiffOn fun y hy ↦ by
          rw [mem_ball_zero_iff] at hy ⊢
          rw [norm_smul, Real.norm_of_nonneg hcθ_pos.le, mul_comm]
          exact (lt_div_iff₀ hcθ_pos).mp hy
      exact χ.contDiff.contDiffAt.mul (hscale.contDiffAt (isOpen_ball.mem_nhds hx_in))
    · have hout : (closedBall (0 : E) (r * (1 + θ / 2)))ᶜ ∈ 𝓝 x :=
        isClosed_closedBall.isOpen_compl.mem_nhds fun hcb ↦
          hx_in (closedBall_subset_ball hrad_gt hcb)
      have hev0 : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [hout] with y hy
        have hχ0 : χ y = 0 := χ.zero_of_le_dist (by
          rw [dist_zero_right]
          exact le_of_not_ge (by simpa [mem_closedBall_zero_iff] using hy))
        simp [g, hχ0]
      exact contDiffAt_const.congr_of_eventuallyEq hev0
  have hg_err : ∀ m ≤ k, ∀ x ∈ ball (0 : E) r, ‖iteratedFDeriv ℝ m (g - f) x‖ < ε / 3 := by
    intro m hm x hx
    have hx_cb : x ∈ closedBall (0 : E) r := ball_subset_closedBall hx
    have hcx_ball : cθ • x ∈ ball (0 : E) r := by
      rw [mem_ball_zero_iff] at hx ⊢
      rw [norm_smul, Real.norm_of_nonneg hcθ_pos.le]
      nlinarith [norm_nonneg x]
    have hg_eq_near : g =ᶠ[𝓝 x] fun y : E ↦ f (cθ • y) := by
      have hx_in : x ∈ ball (0 : E) (r * (1 + θ / 4)) :=
        ball_subset_ball (by nlinarith) hx
      filter_upwards [isOpen_ball.mem_nhds hx_in] with y hy
      have hχ1 : χ y = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hy)
      simp [g, hχ1]
    have hid_g : iteratedFDeriv ℝ m g x = cθ ^ m • iteratedFDeriv ℝ m f (cθ • x) := by
      rw [(hg_eq_near.iteratedFDeriv ℝ m).eq_of_nhds]
      exact iteratedFDeriv_comp_smul_ball f hcθ_pos
        (ball_subset_ball ((le_div_iff₀ hcθ_pos).mpr (by nlinarith)) hx)
    have hf_diff_x : ContDiffAt ℝ m f x :=
      (hf_ball.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by exact_mod_cast hm)
    have hg_diff_x : ContDiffAt ℝ m g x := hg_cd.contDiffAt.of_le (by exact_mod_cast hm)
    have hsub_fd : iteratedFDeriv ℝ m (g - f) x =
        iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m f x :=
      iteratedFDeriv_sub_apply hg_diff_x hf_diff_x
    have hw_x : iteratedFDeriv ℝ m f x = iteratedFDerivWithin ℝ m f (closedBall (0 : E) r) x :=
      (iteratedFDerivWithin_of_isOpen m isOpen_ball hx).symm.trans
        (iteratedFDerivWithin_subset ball_subset_closedBall isOpen_ball.uniqueDiffOn hcb_ud
          (hf.of_le (by exact_mod_cast hm)) hx)
    have hw_cx : iteratedFDeriv ℝ m f (cθ • x) =
        iteratedFDerivWithin ℝ m f (closedBall (0 : E) r) (cθ • x) :=
      (iteratedFDerivWithin_of_isOpen m isOpen_ball hcx_ball).symm.trans
        (iteratedFDerivWithin_subset ball_subset_closedBall isOpen_ball.uniqueDiffOn hcb_ud
          (hf.of_le (by exact_mod_cast hm)) hcx_ball)
    have hdist_cx : dist (cθ • x) x < δ₁ := by
      rw [dist_eq_norm]
      have hsub : cθ • x - x = -(θ • x) := by dsimp [cθ]; rw [sub_smul, one_smul]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hθ_pos.le]
      have hnx : ‖x‖ < r := mem_ball_zero_iff.mp hx
      nlinarith
    have huc_step := hδ₁ m hm (cθ • x) (ball_subset_closedBall hcx_ball) x hx_cb hdist_cx
    have hpow_le : 1 - cθ ^ m ≤ 1 - cθ ^ k := by
      have : cθ ^ k ≤ cθ ^ m := pow_le_pow_of_le_one hcθ_pos.le hcθ_lt1.le hm
      linarith
    have hsplit : cθ ^ m • iteratedFDeriv ℝ m f (cθ • x) - iteratedFDeriv ℝ m f x =
        (cθ ^ m - 1) • iteratedFDerivWithin ℝ m f (closedBall (0 : E) r) (cθ • x) +
          (iteratedFDerivWithin ℝ m f (closedBall (0 : E) r) (cθ • x) -
            iteratedFDerivWithin ℝ m f (closedBall (0 : E) r) x) := by
      rw [hw_x, hw_cx, sub_smul (cθ ^ m) 1, one_smul]
      abel
    rw [hsub_fd, hid_g, hsplit]
    have hcθm_le1 : cθ ^ m ≤ 1 := pow_le_one₀ hcθ_pos.le hcθ_lt1.le
    have ht1 : ‖(cθ ^ m - 1) • iteratedFDerivWithin ℝ m f (closedBall (0 : E) r) (cθ • x)‖ <
        ε / 6 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub]
      have hm_bd := hMf m hm (cθ • x) (ball_subset_closedBall hcx_ball)
      calc (1 - cθ ^ m) * ‖iteratedFDerivWithin ℝ m f (closedBall (0 : E) r) (cθ • x)‖
          ≤ (1 - cθ ^ k) * Mf := mul_le_mul hpow_le hm_bd (norm_nonneg _)
            (sub_nonneg.mpr (pow_le_one₀ hcθ_pos.le hcθ_lt1.le))
        _ ≤ (1 - cθ ^ k) * (Mf + 1) :=
            mul_le_mul_of_nonneg_left (by linarith)
              (sub_nonneg.mpr (pow_le_one₀ hcθ_pos.le hcθ_lt1.le))
        _ < ε / 6 := hθ_pow
    calc ‖(cθ ^ m - 1) • iteratedFDerivWithin ℝ m f (closedBall (0 : E) r) (cθ • x) +
          (iteratedFDerivWithin ℝ m f (closedBall (0 : E) r) (cθ • x) -
            iteratedFDerivWithin ℝ m f (closedBall (0 : E) r) x)‖
        ≤ ‖(cθ ^ m - 1) • iteratedFDerivWithin ℝ m f (closedBall (0 : E) r) (cθ • x)‖ +
            ‖iteratedFDerivWithin ℝ m f (closedBall (0 : E) r) (cθ • x) -
              iteratedFDerivWithin ℝ m f (closedBall (0 : E) r) x‖ := norm_add_le _ _
      _ < ε / 6 + ε / 6 := add_lt_add ht1 huc_step
      _ = ε / 3 := by ring
  have huc_g : ∀ m ≤ k, UniformContinuous (iteratedFDeriv ℝ m g) := fun m hm ↦
    (hg_supp.iteratedFDeriv m).uniformContinuous_of_continuous
      (hg_cd.continuous_iteratedFDeriv (by exact_mod_cast hm))
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ δ < r / 2 ∧
      ∀ m ≤ k, ∀ x y : E, dist x y < δ →
        dist (iteratedFDeriv ℝ m g x) (iteratedFDeriv ℝ m g y) ≤ ε / 4 := by
    choose d hd_pos hd using fun m : Fin (k + 1) ↦
      Metric.uniformContinuous_iff.mp (huc_g m.1 (Nat.le_of_lt_succ m.2)) (ε / 4) (by positivity)
    set d_min := min (r / 4) (Finset.univ.inf' Finset.univ_nonempty d)
    have hd_min_pos : 0 < d_min := lt_min (by positivity)
      ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun m _ ↦ hd_pos m)
    refine ⟨d_min, hd_min_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith),
      fun m hm x y hxy ↦ ?_⟩
    have hlt : dist x y < d ⟨m, Nat.lt_succ_of_le hm⟩ :=
      lt_of_lt_of_le hxy
        ((min_le_right _ _).trans (Finset.inf'_le d (Finset.mem_univ _)))
    exact (hd ⟨m, Nat.lt_succ_of_le hm⟩ hlt).le
  obtain ⟨δ, hδ_pos, hδ_lt, hδ_uc⟩ := hex_δ
  let φδ : ContDiffBump (0 : E) :=
    { rIn := δ / 2, rOut := δ, rIn_pos := half_pos hδ_pos, rIn_lt_rOut := half_lt_self hδ_pos }
  set η : E → ℝ := φδ.normed volume
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := φδ.contDiff_normed
  have hη_supp : HasCompactSupport η := φδ.hasCompactSupport_normed
  have hη_loc : LocallyIntegrable η volume := hη_cd.continuous.locallyIntegrable
  have hg_moll_err : ∀ m ≤ k, ∀ x ∈ ball (0 : E) r,
      ‖iteratedFDeriv ℝ m ((g ⋆[lsmul ℝ ℝ, volume] η) - g) x‖ < ε / 3 := by
    intro m hm x _
    have hflip : g ⋆[lsmul ℝ ℝ, volume] η = η ⋆[lsmul ℝ ℝ, volume] g :=
      convolution_symm (lsmul ℝ ℝ) (by ext; simp [lsmul_apply])
    have hm_cd : ContDiff ℝ m (g ⋆[lsmul ℝ ℝ, volume] η) :=
      (hη_supp.contDiff_convolution_right (lsmul ℝ ℝ) hg_cd.continuous.locallyIntegrable
        hη_cd).of_le (by simp)
    have hg_m_x : ContDiffAt ℝ m g x := hg_cd.contDiffAt.of_le (by exact_mod_cast hm)
    have hsub_fd : iteratedFDeriv ℝ m ((g ⋆[lsmul ℝ ℝ, volume] η) - g) x =
        iteratedFDeriv ℝ m (g ⋆[lsmul ℝ ℝ, volume] η) x - iteratedFDeriv ℝ m g x :=
      iteratedFDeriv_sub_apply hm_cd.contDiffAt hg_m_x
    rw [hsub_fd, hflip, iteratedFDeriv_lsmul_convolution_right hη_loc hg_supp
      (hg_cd.of_le (by exact_mod_cast hm)), ← dist_eq_norm]
    have hle := φδ.dist_normed_convolution_le (μ := (volume : Measure E))
      (hg_cd.continuous_iteratedFDeriv (by exact_mod_cast hm)).aestronglyMeasurable
      (x₀ := x) (ε := ε / 4) (fun y hy ↦ hδ_uc m hm y x (by simpa [φδ] using hy))
    exact lt_of_le_of_lt hle (by linarith)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  set e₀ : E := ‖v₀‖⁻¹ • v₀
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  set Ω₃ : Set E := ball (0 : E) (3 * r)
  set W : Set E := ball ((6 * r) • e₀) r
  have hW_ext : W ⊆ (closure Ω₃)ᶜ := fun x hxW hxcl ↦ by
    have hx1 : ‖x‖ ≤ 3 * r := by
      simpa [Ω₃, mem_closedBall, dist_zero_right] using closure_ball_subset_closedBall hxcl
    have hx2 : ‖x - (6 * r) • e₀‖ < r := by simpa [W, mem_ball, dist_eq_norm] using hxW
    have htri : ‖(6 * r) • e₀‖ ≤ ‖(6 * r) • e₀ - x‖ + ‖x‖ := norm_le_norm_sub_add _ x
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one, norm_sub_rev] at htri
    linarith
  have hdense := dense_schrodingerRungeSet (E := E) hs₀ hs₁ isOpen_ball isBounded_ball
    isOpen_ball ⟨(6 * r) • e₀, mem_ball_self hr⟩ hW_ext (q := 0) MemLp.zero
    Filter.EventuallyLE.rfl
  let L2η : ℕ → ℝ := fun m ↦
    ‖(((hη_cd.continuous_iteratedFDeriv (by simp)).norm.memLp_of_hasCompactSupport
      (hη_supp.iteratedFDeriv m).norm (μ := (volume : Measure E)) (p := 2)).toLp _ :
      Lp ℝ 2 (volume : Measure E))‖
  set Mη : ℝ := (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩ L2η + 1
  have hMη_pos : 0 < Mη := by
    have h0 : 0 ≤ L2η 0 := norm_nonneg _
    have hle := Finset.le_sup' L2η (Finset.mem_range.mpr (Nat.zero_lt_succ k))
    dsimp [Mη]
    linarith
  set g_lp : Lp ℝ 2 (volume : Measure E) :=
    (hg_cd.continuous.memLp_of_hasCompactSupport hg_supp (p := 2)).toLp g
  have hg_lp_ae : (g_lp : E → ℝ) =ᵐ[volume] g :=
    (hg_cd.continuous.memLp_of_hasCompactSupport hg_supp (p := 2)).coeFn_toLp
  obtain ⟨F_runge, hF_dist, hF_mem⟩ :=
    Metric.dense_iff.mp hdense (restrictToDomainLp Ω₃ g_lp) ((ε / 3) / Mη) (by positivity)
  rw [schrodingerRungeSet_def] at hF_mem
  rcases hF_mem with ⟨ψ, hψ, hψc, hψ_supp, rfl⟩
  let ψS : RealFracSobolev E s := ofCompactSupport hψ hψc
  let vψ : RealFracSobolev E s :=
    schrodingerSol hs₀ hs₁ (Ω := Ω₃) isBounded_ball (q := 0) MemLp.zero
      Filter.EventuallyLE.rfl ψS
  have hvψ_loc : LocallyIntegrable vψ.toLp volume :=
    (Lp.memLp vψ.toLp).locallyIntegrable one_le_two
  set v : E → ℝ := vψ.toLp ⋆[lsmul ℝ ℝ, volume] η
  refine ⟨8 * r, v, by linarith, ?_, ?_, ?_, ?_⟩
  · exact hη_supp.contDiff_convolution_right (lsmul ℝ ℝ) hvψ_loc hη_cd
  · have hvψ_out : ∀ᵐ y ∂volume, y ∉ ball (0 : E) (7 * r) → vψ.toLp y = 0 := by
      have hsub_tilde : vψ - ψS ∈ tildeSubmodule E s Ω₃ :=
        schrodingerSol_sub_mem_tildeSubmodule hs₀ hs₁ isBounded_ball MemLp.zero _ ψS
      have hzero_Ω₃ := mem_zeroOutsideSubmodule_iff.mp
        (tildeSubmodule_le_zeroOutsideSubmodule s Ω₃ hsub_tilde)
      filter_upwards [hzero_Ω₃, Lp.coeFn_sub vψ.toLp ψS.toLp,
        ofCompactSupport_toLp_ae (s := s) hψ hψc] with y hy0 hsub hψ_ae hy7
      have hy_not_Ω₃ : y ∉ Ω₃ := fun hm ↦ hy7 (ball_subset_ball (by linarith) hm)
      have hdiff0 := hy0 hy_not_Ω₃
      rw [toLp_sub, hsub, Pi.sub_apply, hψ_ae] at hdiff0
      have hψy0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy7 (by
        have hw : y ∈ W := hψ_supp hm
        rw [mem_ball, dist_eq_norm] at hw
        rw [mem_ball_zero_iff]
        calc ‖y‖ = ‖(y - (6 * r) • e₀) + (6 * r) • e₀‖ := by abel_nf
          _ ≤ ‖y - (6 * r) • e₀‖ + ‖(6 * r) • e₀‖ := norm_add_le _ _
          _ < r + 6 * r := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]; linarith
          _ = 7 * r := by ring)
      linarith
    intro x hx8
    rw [mem_ball_zero_iff, not_lt] at hx8
    dsimp only [v]
    rw [convolution_def]
    refine integral_eq_zero_of_ae (hvψ_out.mono fun y hy7 ↦ ?_)
    by_cases hy_in : y ∈ ball (0 : E) (7 * r)
    · rw [mem_ball_zero_iff] at hy_in
      have hxy : δ ≤ ‖x - y‖ := by
        have htri : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
        linarith
      have hη0 : η (x - y) = 0 := by
        have : x - y ∉ Function.support η := by
          rw [φδ.support_normed_eq, mem_ball_zero_iff, not_lt]
          exact hxy
        exact Function.notMem_support.mp this
      simp [hη0]
    · simp [hy7 hy_in]
  · intro x hx
    refine fracLaplacianPointwise_convolution_eq_zero hs₀ hs₁ (Ω := Ω₃) vψ
      (fun φ hφ hφc hsupp ↦ ?_) hη_cd hη_supp ?_
    · have hmem_t : ofCompactSupport hφ hφc ∈ tildeSubmodule E s Ω₃ :=
        ofCompactSupport_mem_tildeSubmodule hφ hφc hsupp
      have h0 := schrodingerForm_schrodingerSol_eq_zero hs₀ hs₁ (Ω := Ω₃) isBounded_ball
        (q := 0) MemLp.zero Filter.EventuallyLE.rfl ψS hmem_t
      simpa using h0
    · intro y hy
      have hsub : tsupport (fun z : E ↦ η (x - z)) ⊆ (Equiv.subLeft x) ⁻¹' tsupport η := by
        have hcl : IsClosed ((Equiv.subLeft x) ⁻¹' tsupport η) :=
          (isClosed_tsupport η).preimage (continuous_const.sub continuous_id)
        exact closure_minimal (fun w hw ↦ subset_tsupport η hw) hcl
      have hm := hsub hy
      rw [mem_preimage] at hm
      have hts : tsupport η ⊆ closedBall (0 : E) δ := by
        rw [tsupport, φδ.support_normed_eq]
        exact closure_ball_subset_closedBall
      have hz_cb : ‖x - y‖ ≤ δ := by
        simpa [Equiv.subLeft_apply, mem_closedBall_zero_iff] using hts hm
      rw [mem_ball_zero_iff] at hx ⊢
      calc ‖y‖ = ‖x - (x - y)‖ := by abel_nf
        _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le x (x - y)
        _ < r + r / 2 := by linarith
        _ < 3 * r := by linarith
  · intro m hm x hx
    set gm : E → ℝ := g ⋆[lsmul ℝ ℝ, volume] η
    have hv_cd : ContDiff ℝ m v :=
      (hη_supp.contDiff_convolution_right (lsmul ℝ ℝ) hvψ_loc hη_cd).of_le (by simp)
    have hgm_cd : ContDiff ℝ m gm :=
      (hη_supp.contDiff_convolution_right (lsmul ℝ ℝ)
        hg_cd.continuous.locallyIntegrable hη_cd).of_le (by simp)
    have hf_cd_x : ContDiffAt ℝ m f x :=
      (hf_ball.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by exact_mod_cast hm)
    have hg_cd_x : ContDiffAt ℝ m g x := hg_cd.contDiffAt.of_le (by exact_mod_cast hm)
    have hsplit_3 : iteratedFDeriv ℝ m (v - f) x =
        iteratedFDeriv ℝ m (v - gm) x +
          iteratedFDeriv ℝ m (gm - g) x +
          iteratedFDeriv ℝ m (g - f) x := by
      rw [iteratedFDeriv_sub_apply hv_cd.contDiffAt hf_cd_x,
        iteratedFDeriv_sub_apply hv_cd.contDiffAt hgm_cd.contDiffAt,
        iteratedFDeriv_sub_apply hgm_cd.contDiffAt hg_cd_x,
        iteratedFDeriv_sub_apply hg_cd_x hf_cd_x]
      abel
    have hv_sub_gm : v - gm = ((vψ.toLp : E → ℝ) - g) ⋆[lsmul ℝ ℝ, volume] η := by
      ext z
      dsimp only [v, gm]
      rw [Pi.sub_apply, convolution_def, convolution_def, convolution_def]
      have hi1 := hη_supp.convolutionExists_right (lsmul ℝ ℝ) hvψ_loc hη_cd.continuous z
      have hi2 := hη_supp.convolutionExists_right (lsmul ℝ ℝ)
        (hg_cd.continuous.locallyIntegrable (μ := volume)) hη_cd.continuous z
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp [lsmul_apply]
    have hstep_runge : ‖iteratedFDeriv ℝ m (v - gm) x‖ < ε / 3 := by
      rw [hv_sub_gm, iteratedFDeriv_lsmul_convolution_right
        (hvψ_loc.sub hg_cd.continuous.locallyIntegrable)
        hη_supp (hη_cd.of_le (by simp)), convolution_def]
      set Dmη := iteratedFDeriv ℝ m η
      have hDm_cd : ContDiff ℝ (⊤ : ℕ∞) Dmη := hη_cd.iteratedFDeriv_right (by simp)
      have hDm_supp : HasCompactSupport Dmη := hη_supp.iteratedFDeriv m
      have hDm_out : ∀ y ∉ Ω₃, Dmη (x - y) = 0 := fun y hyΩ ↦ by
        refine image_eq_zero_of_notMem_tsupport fun hm_supp ↦ hyΩ ?_
        have hts : tsupport Dmη ⊆ closedBall (0 : E) δ :=
          (tsupport_iteratedFDeriv_subset m).trans (by
            rw [tsupport, φδ.support_normed_eq]
            exact closure_ball_subset_closedBall)
        have hxy : ‖x - y‖ ≤ δ := by simpa [mem_closedBall_zero_iff] using hts hm_supp
        rw [mem_ball_zero_iff] at hx ⊢
        calc ‖y‖ = ‖x - (x - y)‖ := by abel_nf
          _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
          _ < r + r / 2 := by linarith
          _ < 3 * r := by linarith
      have hset_eq : (∫ y : E, |vψ.toLp y - g y| * ‖Dmη (x - y)‖) =
          ∫ y in Ω₃, |vψ.toLp y - g y| * ‖Dmη (x - y)‖ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
          rw [hDm_out y hy, norm_zero, mul_zero]).symm
      have hK_cont : Continuous (fun y : E ↦ ‖Dmη (x - y)‖) :=
        hDm_cd.continuous.norm.comp (continuous_const.sub continuous_id)
      have hK_supp : HasCompactSupport (fun y : E ↦ ‖Dmη (x - y)‖) := by
        have heq : (fun y : E ↦ ‖Dmη (x - y)‖) = (fun z ↦ ‖Dmη z‖) ∘ Equiv.subLeft x := rfl
        rw [heq]
        exact (hDm_supp.norm).comp_homeomorph (Homeomorph.subLeft x)
      have hK_mem : MemLp (fun y : E ↦ ‖Dmη (x - y)‖) 2 (volume : Measure E) :=
        hK_cont.memLp_of_hasCompactSupport hK_supp (μ := (volume : Measure E)) (p := 2)
      let K_lp : Lp ℝ 2 (volume : Measure E) := hK_mem.toLp _
      have hK_norm : ‖restrictToDomainLp Ω₃ K_lp‖ ≤ L2η m := by
        have hle1 : ‖restrictToDomainLp Ω₃ K_lp‖ ≤ ‖K_lp‖ :=
          norm_restrictToDomainLp_le Ω₃ K_lp
        have heq2 : ‖K_lp‖ = L2η m := by
          dsimp only [K_lp, L2η]
          rw [Lp.norm_def, Lp.norm_def]
          congr 1
          rw [eLpNorm_congr_ae hK_mem.coeFn_toLp, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
          have hmp : MeasurePreserving (fun y : E ↦ x - y) volume volume := by
            simpa [Function.comp_def, sub_eq_add_neg] using
              (measurePreserving_add_left (volume : Measure E) x).comp
                (Measure.measurePreserving_neg volume)
          have hcomp := eLpNorm_comp_measurePreserving (p := 2)
            (hDm_cd.continuous.norm.aestronglyMeasurable) hmp
          simpa [Function.comp_def] using hcomp
        exact hle1.trans_eq heq2
      set D_lp : Lp ℝ 2 (volume.restrict Ω₃) :=
        restrictToDomainLp Ω₃ vψ.toLp - restrictToDomainLp Ω₃ g_lp
      have hD_norm : ‖D_lp‖ < (ε / 3) / Mη := by simpa [D_lp, dist_eq_norm] using hF_dist
      have hcs_Ω₃ : ∫ y in Ω₃, |vψ.toLp y - g y| * ‖Dmη (x - y)‖ ≤ ‖D_lp‖ * L2η m := by
        have hinner : (∫ y in Ω₃, |vψ.toLp y - g y| * ‖Dmη (x - y)‖) =
            ⟪(Lp.memLp D_lp).abs.toLp _, restrictToDomainLp Ω₃ K_lp⟫_ℝ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(Lp.memLp D_lp).abs.coeFn_toLp,
            Lp.coeFn_sub (restrictToDomainLp Ω₃ vψ.toLp) (restrictToDomainLp Ω₃ g_lp),
            coeFn_restrictToDomainLp Ω₃ vψ.toLp,
            coeFn_restrictToDomainLp Ω₃ g_lp,
            ae_restrict_of_ae hg_lp_ae,
            coeFn_restrictToDomainLp Ω₃ K_lp,
            ae_restrict_of_ae hK_mem.coeFn_toLp] with y h1 h2 h3 h4 h5 h6 h7
          rw [RCLike.inner_apply, conj_trivial, h1, Pi.abs_apply, h2, Pi.sub_apply, h3, h4, h5,
            h6, h7, mul_comm]
        have hnD : ‖(Lp.memLp D_lp).abs.toLp _‖ = ‖D_lp‖ := by
          rw [Lp.norm_def, Lp.norm_def]
          congr 1
          refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
          filter_upwards [(Lp.memLp D_lp).abs.coeFn_toLp] with y hy
          rw [hy, Pi.abs_apply, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
        calc ∫ y in Ω₃, |vψ.toLp y - g y| * ‖Dmη (x - y)‖
            = ⟪(Lp.memLp D_lp).abs.toLp _, restrictToDomainLp Ω₃ K_lp⟫_ℝ := hinner
          _ ≤ ‖(Lp.memLp D_lp).abs.toLp _‖ * ‖restrictToDomainLp Ω₃ K_lp‖ :=
              real_inner_le_norm _ _
          _ ≤ ‖D_lp‖ * L2η m := by
              rw [hnD]; exact mul_le_mul_of_nonneg_left hK_norm (norm_nonneg _)
      have hL2_lt_Mη : L2η m < Mη := by
        have hle := Finset.le_sup' L2η (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
        dsimp [Mη]
        linarith
      calc ‖∫ y : E, lsmul ℝ ℝ (vψ.toLp y - g y) (Dmη (x - y))‖
          ≤ ∫ y : E, ‖lsmul ℝ ℝ (vψ.toLp y - g y) (Dmη (x - y))‖ := norm_integral_le_integral_norm _
        _ = ∫ y : E, |vψ.toLp y - g y| * ‖Dmη (x - y)‖ := by
            refine integral_congr_ae (.of_forall fun y ↦ ?_)
            dsimp only
            rw [lsmul_apply, norm_smul, Real.norm_eq_abs]
        _ = ∫ y in Ω₃, |vψ.toLp y - g y| * ‖Dmη (x - y)‖ := hset_eq
        _ ≤ ‖D_lp‖ * L2η m := hcs_Ω₃
        _ ≤ ‖D_lp‖ * Mη := mul_le_mul_of_nonneg_left hL2_lt_Mη.le (norm_nonneg _)
        _ < ((ε / 3) / Mη) * Mη := mul_lt_mul_of_pos_right hD_norm hMη_pos
        _ = ε / 3 := div_mul_cancel₀ (ε / 3) hMη_pos.ne'
    rw [hsplit_3]
    calc ‖iteratedFDeriv ℝ m (v - gm) x + iteratedFDeriv ℝ m (gm - g) x +
            iteratedFDeriv ℝ m (g - f) x‖
        ≤ ‖iteratedFDeriv ℝ m (v - gm) x + iteratedFDeriv ℝ m (gm - g) x‖ +
            ‖iteratedFDeriv ℝ m (g - f) x‖ := norm_add_le _ _
      _ ≤ ‖iteratedFDeriv ℝ m (v - gm) x‖ + ‖iteratedFDeriv ℝ m (gm - g) x‖ +
            ‖iteratedFDeriv ℝ m (g - f) x‖ := add_le_add (norm_add_le _ _) le_rfl
      _ < ε / 3 + ε / 3 + ε / 3 :=
          add_lt_add (add_lt_add hstep_runge (hg_moll_err m hm x hx)) (hg_err m hm x hx)
      _ = ε := by ring

/-- **Antisymmetric Smooth `C^k` Fractional Harmonic Runge Theorem**: if `Q : E ≃ₗᵢ[ℝ] E` is an
involutive linear isometry (`∀ x, Q (Q x) = x`) and `f ∈ C^k(closedBall 0 r)` satisfies
`f (Q x) = -f x` for all `x ∈ closedBall 0 r`, then for every `ε > 0` there exist `R > r` and a
smooth function `u : E → ℝ` satisfying `u (Q x) = -u x` everywhere on `E`, `u = 0` outside
`ball 0 R`, `fracLaplacianPointwise s u x = 0` on `ball 0 r`, and
`‖iteratedFDeriv ℝ m (u - f) x‖ < ε` for all `m ≤ k` and `x ∈ ball 0 r`. -/
theorem exists_antisymm_smooth_sharmonic_approx_ball [Nontrivial E] {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (k : ℕ) {r : ℝ} (hr : 0 < r)
    (Q : E ≃ₗᵢ[ℝ] E) (hQ : Function.Involutive Q)
    {f : E → ℝ} (hf : ContDiffOn ℝ k f (closedBall (0 : E) r))
    (hf_anti : ∀ x ∈ closedBall (0 : E) r, f (Q x) = -f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : ℝ) (u : E → ℝ),
      r < R ∧
      ContDiff ℝ (⊤ : ℕ∞) u ∧
      (∀ x : E, u (Q x) = -u x) ∧
      (∀ x ∉ ball (0 : E) R, u x = 0) ∧
      (∀ x ∈ ball (0 : E) r, fracLaplacianPointwise s u x = 0) ∧
      (∀ m ≤ k, ∀ x ∈ ball (0 : E) r, ‖iteratedFDeriv ℝ m (u - f) x‖ < ε) := by
  obtain ⟨R, v, hRr, hv_cd, hv_out, hv_harm, hv_err⟩ :=
    exists_smooth_sharmonic_approx_ball hs₀ hs₁ k hr hf hε
  set u : E → ℝ := fun x ↦ (1 / 2 : ℝ) * (v x - v (Q x))
  have hvQ_cd : ContDiff ℝ (⊤ : ℕ∞) (v ∘ Q) := hv_cd.comp Q.contDiff
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) u :=
    contDiff_const.mul (hv_cd.sub hvQ_cd)
  refine ⟨R, u, hRr, hu_cd, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only [u]
    rw [hQ x]
    ring
  · intro x hxR
    have hQxR : Q x ∉ ball (0 : E) R := by
      simpa [mem_ball_zero_iff, Q.norm_map] using hxR
    dsimp only [u]
    rw [hv_out x hxR, hv_out (Q x) hQxR, sub_self, mul_zero]
  · intro x hx
    have hQx : Q x ∈ ball (0 : E) r := by simpa [mem_ball_zero_iff, Q.norm_map] using hx
    have hcomp_harm : fracLaplacianPointwise s (v ∘ Q) x = 0 := by
      rw [MeasureTheory.fracLaplacianPointwise_comp_linearIsometryEquiv Q s v x]
      exact hv_harm (Q x) hQx
    have hv_cs : HasCompactSupport v := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E) R) fun z hz ↦ by
        rw [mem_closedBall_zero_iff]
        by_contra! hgt
        exact hz (hv_out z (by rw [mem_ball_zero_iff, not_lt]; exact hgt.le))
    have hvQ_cs : HasCompactSupport (v ∘ Q) := hv_cs.comp_homeomorph Q.toHomeomorph
    have hint_v := MeasureTheory.integrable_second_diff_of_isLocC11On hs₀ hs₁
      (MeasureTheory.IsLocC11On.of_contDiffOn_two isOpen_univ
        (hv_cd.of_le (by simp)).contDiffOn)
      (memWeightedLs_of_memLp hs₀ one_le_two (hv_cd.continuous.memLp_of_hasCompactSupport hv_cs))
      (mem_univ x)
    have hint_vQ := MeasureTheory.integrable_second_diff_of_isLocC11On hs₀ hs₁
      (MeasureTheory.IsLocC11On.of_contDiffOn_two isOpen_univ
        (hvQ_cd.of_le (by simp)).contDiffOn)
      (memWeightedLs_of_memLp hs₀ one_le_two
        (hvQ_cd.continuous.memLp_of_hasCompactSupport hvQ_cs))
      (mem_univ x)
    have heq_u : u = fun y ↦ (1 / 2 : ℝ) * (v - v ∘ Q) y := by
      ext y; simp [u]
    rw [heq_u, MeasureTheory.fracLaplacianPointwise_const_mul,
      MeasureTheory.fracLaplacianPointwise_sub hint_v hint_vQ, hv_harm x hx, hcomp_harm,
      sub_zero, mul_zero]
  · intro m hm x hx
    have hQx : Q x ∈ ball (0 : E) r := by simpa [mem_ball_zero_iff, Q.norm_map] using hx
    have h_eq_ball : EqOn (u - f)
        (fun y ↦ (1 / 2 : ℝ) • ((v - f) y - ((v - f) ∘ Q) y)) (ball (0 : E) r) := fun y hy ↦ by
      have hy_cb : y ∈ closedBall (0 : E) r := ball_subset_closedBall hy
      dsimp only [u, Pi.sub_apply, Function.comp_apply, smul_eq_mul]
      rw [hf_anti y hy_cb]
      ring
    have hev : u - f =ᶠ[𝓝 x] fun y ↦ (1 / 2 : ℝ) • ((v - f) y - ((v - f) ∘ Q) y) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : E) r, isOpen_ball.mem_nhds hx, h_eq_ball⟩
    have hvf_cd : ContDiffOn ℝ k (v - f) (ball (0 : E) r) :=
      (hv_cd.of_le (by simp)).contDiffOn.sub (hf.mono ball_subset_closedBall)
    have hvf_x : ContDiffAt ℝ m (v - f) x :=
      (hvf_cd.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by exact_mod_cast hm)
    have hvfQ_x : ContDiffAt ℝ m ((v - f) ∘ Q) x :=
      ((hvf_cd.contDiffAt (isOpen_ball.mem_nhds hQx)).of_le (by exact_mod_cast hm)).comp x
        Q.contDiff.contDiffAt
    rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
    let d_fn : E → ℝ := (v - f) - ((v - f) ∘ Q)
    have hd_x : ContDiffAt ℝ m d_fn x := hvf_x.sub hvfQ_x
    have hsmul : iteratedFDeriv ℝ m (fun y ↦ (1 / 2 : ℝ) • ((v - f) y - ((v - f) ∘ Q) y)) x =
        (1 / 2 : ℝ) • (iteratedFDeriv ℝ m (v - f) x -
          iteratedFDeriv ℝ m ((v - f) ∘ Q) x) := by
      change iteratedFDeriv ℝ m ((1 / 2 : ℝ) • d_fn) x = _
      rw [iteratedFDeriv_const_smul_apply hd_x, iteratedFDeriv_sub_apply hvf_x hvfQ_x]
    rw [hsmul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * ‖iteratedFDeriv ℝ m (v - f) x - iteratedFDeriv ℝ m ((v - f) ∘ Q) x‖
        ≤ (1 / 2 : ℝ) * (‖iteratedFDeriv ℝ m (v - f) x‖ +
            ‖iteratedFDeriv ℝ m ((v - f) ∘ Q) x‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      _ = (1 / 2 : ℝ) * (‖iteratedFDeriv ℝ m (v - f) x‖ +
            ‖iteratedFDeriv ℝ m (v - f) (Q x)‖) := by
          rw [Q.norm_iteratedFDeriv_comp_right (v - f) x m]
      _ < (1 / 2 : ℝ) * (ε + ε) :=
          mul_lt_mul_of_pos_left (add_lt_add (hv_err m hm x hx) (hv_err m hm (Q x) hQx))
            (by norm_num)
      _ = ε := by ring

/-- Hypothesis-sharpness witness (`R > r` is essential in `exists_smooth_sharmonic_approx_ball`):
there is no smooth function `v : E → ℝ` vanishing outside `ball 0 r` (`R = r`) that is `s`-harmonic
on `ball 0 r` and `< 1/2`-close on `ball 0 r` to the constant function `1`. -/
theorem not_exists_sharmonic_approx_zero_outside_same_ball [Nontrivial E] {s r : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hr : 0 < r) :
    ¬ ∃ v : E → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) v ∧
      (∀ x ∉ ball (0 : E) r, v x = 0) ∧
      (∀ x ∈ ball (0 : E) r, fracLaplacianPointwise s v x = 0) ∧
      (∀ x ∈ ball (0 : E) r, |v x - 1| < 1 / 2) := by
  rintro ⟨v, hv_cd, hv_out, hv_harm, hv_close⟩
  obtain ⟨xₘ, _, hxₘ_max⟩ := (isCompact_closedBall (0 : E) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr.le⟩ hv_cd.continuous.continuousOn
  have hv0_gt : 1 / 2 < v 0 := by
    have h0 := abs_lt.mp (hv_close 0 (mem_ball_self hr))
    linarith
  have hvmax_gt : 1 / 2 < v xₘ := lt_of_lt_of_le hv0_gt (hxₘ_max (mem_closedBall_self hr.le))
  have hxₘ_ball : xₘ ∈ ball (0 : E) r := by
    by_contra hnot
    have := hv_out xₘ hnot
    linarith
  have hv_all_le : ∀ y : E, v y ≤ v xₘ := fun y ↦ by
    by_cases hy : y ∈ ball (0 : E) r
    · exact hxₘ_max (ball_subset_closedBall hy)
    · rw [hv_out y hy]; linarith
  have hv_cs : HasCompactSupport v := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E) r) fun y hy ↦ by
      rw [mem_closedBall_zero_iff]
      by_contra! hgt
      exact hy (hv_out y (by rw [mem_ball_zero_iff, not_lt]; exact hgt.le))
  have hint := MeasureTheory.integrable_second_diff_of_isLocC11On hs₀ hs₁
    (MeasureTheory.IsLocC11On.of_contDiffOn_two isOpen_univ
      (hv_cd.of_le (by simp)).contDiffOn)
    (memWeightedLs_of_memLp hs₀ one_le_two (hv_cd.continuous.memLp_of_hasCompactSupport hv_cs))
    (mem_univ xₘ)
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hle0 : ∀ h : E, (v (xₘ + h) + v (xₘ - h) - 2 * v xₘ) / ‖h‖ ^ α ≤ 0 := fun h ↦
    div_nonpos_of_nonpos_of_nonneg (by linarith [hv_all_le (xₘ + h), hv_all_le (xₘ - h)])
      (Real.rpow_nonneg (norm_nonneg h) _)
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : E)
  set e : E := ‖u₀‖⁻¹ • u₀
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)]
  set B_far : Set E := ball ((3 * r) • e) r
  have hfar_neg : ∀ h ∈ B_far,
      (v (xₘ + h) + v (xₘ - h) - 2 * v xₘ) / ‖h‖ ^ α ≤ -(1 : ℝ) / (4 * r) ^ α := fun h hh ↦ by
    have hh_gt : 2 * r < ‖h‖ := by
      have hd : ‖h - (3 * r) • e‖ < r := by simpa [B_far, mem_ball, dist_eq_norm] using hh
      have htri : ‖(3 * r) • e‖ ≤ ‖h‖ + ‖h - (3 * r) • e‖ := by
        calc ‖(3 * r) • e‖ = ‖h - (h - (3 * r) • e)‖ := by abel_nf
          _ ≤ ‖h‖ + ‖h - (3 * r) • e‖ := norm_sub_le _ _
      rw [norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one] at htri
      linarith
    have hh_lt : ‖h‖ < 4 * r := by
      have hd : ‖h - (3 * r) • e‖ < r := by simpa [B_far, mem_ball, dist_eq_norm] using hh
      calc ‖h‖ = ‖(h - (3 * r) • e) + (3 * r) • e‖ := by abel_nf
        _ ≤ ‖h - (3 * r) • e‖ + ‖(3 * r) • e‖ := norm_add_le _ _
        _ < r + 3 * r := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one]; linarith
        _ = 4 * r := by ring
    have hxₘ_norm : ‖xₘ‖ < r := mem_ball_zero_iff.mp hxₘ_ball
    have hv1 : v (xₘ + h) = 0 := hv_out _ (by
      rw [mem_ball_zero_iff, not_lt]
      have h2 : ‖h‖ - ‖xₘ‖ ≤ ‖xₘ + h‖ := by
        have := norm_sub_norm_le h (-xₘ)
        rwa [norm_neg, sub_neg_eq_add, add_comm] at this
      linarith)
    have hv2 : v (xₘ - h) = 0 := hv_out _ (by
      rw [mem_ball_zero_iff, not_lt]
      have h2 : ‖h‖ - ‖xₘ‖ ≤ ‖xₘ - h‖ := by
        have := norm_sub_norm_le h xₘ
        rwa [norm_sub_rev] at this
      linarith)
    rw [hv1, hv2, add_zero, zero_sub]
    have hα_pos : 0 < α := by have := Module.finrank_pos (R := ℝ) (M := E); positivity
    have hrpow_le : ‖h‖ ^ α ≤ (4 * r) ^ α :=
      Real.rpow_le_rpow (by positivity) hh_lt.le hα_pos.le
    have hpos_h : 0 < ‖h‖ ^ α := Real.rpow_pos_of_pos (by linarith) _
    have hpos_4r : 0 < (4 * r) ^ α := Real.rpow_pos_of_pos (by positivity) _
    rw [neg_div, neg_div, neg_le_neg_iff]
    calc (1 : ℝ) / (4 * r) ^ α ≤ (2 * v xₘ) / (4 * r) ^ α :=
          div_le_div_of_nonneg_right (by linarith) hpos_4r.le
      _ ≤ (2 * v xₘ) / ‖h‖ ^ α :=
          div_le_div_of_nonneg_left (by linarith) hpos_h hrpow_le
  have hint_neg : ∫ h : E, (v (xₘ + h) + v (xₘ - h) - 2 * v xₘ) / ‖h‖ ^ α < 0 := by
    rw [← integral_add_compl (s := B_far) isOpen_ball.measurableSet hint]
    have h1 : ∫ h in B_far, (v (xₘ + h) + v (xₘ - h) - 2 * v xₘ) / ‖h‖ ^ α < 0 := by
      have hm := setIntegral_mono_on hint.integrableOn
        (integrableOn_const (hs := measure_ball_lt_top.ne)) isOpen_ball.measurableSet hfar_neg
      rw [setIntegral_const, smul_eq_mul] at hm
      have hvol : 0 < (volume : Measure E).real B_far :=
        ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
      have h4r : 0 < (4 * r) ^ α := Real.rpow_pos_of_pos (by positivity) _
      have hneg_const : (volume : Measure E).real B_far * (-(1 : ℝ) / (4 * r) ^ α) < 0 :=
        mul_neg_of_pos_of_neg hvol (by rw [neg_div]; exact neg_lt_zero.mpr (div_pos one_pos h4r))
      exact lt_of_le_of_lt hm hneg_const
    have h2 : ∫ h in B_farᶜ, (v (xₘ + h) + v (xₘ - h) - 2 * v xₘ) / ‖h‖ ^ α ≤ 0 :=
      integral_nonpos_of_ae (.of_forall fun h ↦ hle0 h)
    linarith
  have hlap_pos : 0 < fracLaplacianPointwise s v xₘ := by
    rw [fracLaplacianPointwise_def]
    have hc_pos := MeasureTheory.fractionalKernelConst_pos (Module.finrank ℝ E)
      (α := 2 * s) (by linarith) (by linarith)
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (half_pos hc_pos)) hint_neg
  linarith [hv_harm xₘ hxₘ_ball]

end SmoothRunge

end TauCeti.RealFracSobolev
