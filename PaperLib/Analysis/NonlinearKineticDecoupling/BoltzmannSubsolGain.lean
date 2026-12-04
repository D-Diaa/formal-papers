module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannSubsolWeak
import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannLossHelpers

/-!
# Pointwise Upper Bound for Weak Limits of the Renormalized Boltzmann Gain Operator

Establishes `MeasureTheory.weakBoltzmannLimit_gainWeakLimit_le`: for any weak $L^1$ Boltzmann
limit `W : WeakBoltzmannLimit B f₀` in dimension $d \ge 1$ and $\delta > 0$, any jointly measurable
weak $L^1$ limit $\overline{Q}_\delta^+$ of $\widetilde{Q}_{m_n}^+(f_n) / (1 + \delta f_n)$ on
exhausting spacetime boxes satisfies
$$\overline{Q}_\delta^+(t, x, v) \le Q^+(f_{\mathrm{st}}(t, x))(v)$$
almost everywhere on $(0, \infty) \times \mathbb{R}^{2d}$.

The proof combines the good-set spatial-density stratification and weak $L^1$ product-tensor
convergence `weakBoltzmannLimit_goodSet_tensor_weakL1` on truncated bounded kernels with velocity-
and kernel-tail domination by the uniform entropy dissipation bound.

## Main declarations

- `MeasureTheory.weakBoltzmannLimit_gainWeakLimit_le`: almost-everywhere upper bound
  $\overline{Q}_\delta^+ \le Q^+(f_{\mathrm{st}}, f_{\mathrm{st}})$ on
  $(0, \infty) \times \mathbb{R}^{2d}$ for any jointly measurable boxwise weak $L^1$ limit of the
  renormalized damped gain operator.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section GainWeakUpperBound

/-- Re-indexing equivalence identifying `(((ℝ × E) × (E × E)) × E)` (the product measure space of
`weakBoltzmannLimit_goodSet_tensor_weakL1`) with `((ℝ × (E × E)) × (E × E))`. -/
private def gainReassocEquiv (d : ℕ) :
    (((ℝ × EuclideanSpace ℝ (Fin d)) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) ×
      EuclideanSpace ℝ (Fin d)) ≃ᵐ
    ((ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
  let E := EuclideanSpace ℝ (Fin d)
  (((MeasurableEquiv.prodAssoc (α := ℝ) (β := E) (γ := E × E)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.prodAssoc (α := E) (β := E) (γ := E)).symm)).trans
    (MeasurableEquiv.prodAssoc (α := ℝ) (β := E × E) (γ := E)).symm).prodCongr
    (MeasurableEquiv.refl E) |>.trans
    (MeasurableEquiv.prodAssoc (α := ℝ × (E × E)) (β := E) (γ := E))

private lemma gainReassocEquiv_apply (d : ℕ)
    (r : (((ℝ × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) × EuclideanSpace ℝ (Fin d))) :
    gainReassocEquiv d r = ((r.1.1.1, (r.1.1.2, r.1.2.1)), (r.1.2.2, r.2)) := rfl

private lemma measurePreserving_gainReassocEquiv (d : ℕ) :
    let E := EuclideanSpace ℝ (Fin d)
    MeasurePreserving (gainReassocEquiv d)
      (((volume.prod volume).prod (volume.prod volume)).prod (sphereSurfaceMeasure d))
      ((volume : Measure (ℝ × (E × E))).prod
        ((volume : Measure E).prod (sphereSurfaceMeasure d))) := by
  let E := EuclideanSpace ℝ (Fin d)
  have h1 := measurePreserving_prodAssoc (volume : Measure ℝ)
    (volume : Measure E) ((volume : Measure E).prod (volume : Measure E))
  have h2 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (measurePreserving_prodAssoc (volume : Measure E)
      (volume : Measure E) (volume : Measure E)).symm
  have h3 := (measurePreserving_prodAssoc (volume : Measure ℝ)
    ((volume : Measure E).prod (volume : Measure E)) (volume : Measure E)).symm
  have h4 := (h3.comp (h2.comp h1)).prod (MeasurePreserving.id (sphereSurfaceMeasure d))
  have h5 := measurePreserving_prodAssoc
    ((volume : Measure ℝ).prod ((volume : Measure E).prod (volume : Measure E)))
    (volume : Measure E) (sphereSurfaceMeasure d)
  have hvol : (volume : Measure (ℝ × (E × E))) = volume.prod (volume.prod volume) := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  dsimp only
  rw [hvol]
  exact h5.comp h4

/-- Indicator-form test function on the tensor product space `(((ℝ × E) × (E × E)) × E)`. -/
private noncomputable def truncGainTest {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
    (RStar : ℝ) (K_nat : ℕ) :
    (((ℝ × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) ×
      EuclideanSpace ℝ (Fin d)) → ℝ :=
  Set.indicator {r | (r.1.1.1, (r.1.1.2, r.1.2.1)) ∈ A ∧ ‖r.1.2.2‖ ≤ RStar ∧
    B (r.1.2.1 - r.1.2.2) r.2 ≤ (K_nat : ℝ)} (fun r ↦ B (r.1.2.1 - r.1.2.2) r.2)

private lemma measurable_truncGainTest {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B)
    {A : Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))}
    (hA_meas : MeasurableSet A) (RStar : ℝ) (K_nat : ℕ) :
    Measurable (truncGainTest B A RStar K_nat) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hm1 : MeasurableSet {r : (((ℝ × E) × (E × E)) × E) |
      (r.1.1.1, (r.1.1.2, r.1.2.1)) ∈ A} :=
    hA_meas.preimage (by fun_prop : Continuous fun r : (((ℝ × E) × (E × E)) × E) ↦
      (r.1.1.1, (r.1.1.2, r.1.2.1))).measurable
  have hm2 : MeasurableSet {r : (((ℝ × E) × (E × E)) × E) | ‖r.1.2.2‖ ≤ RStar} :=
    measurableSet_le (continuous_norm.comp (by fun_prop)).measurable measurable_const
  have hmB : Measurable (fun r : (((ℝ × E) × (E × E)) × E) ↦ B (r.1.2.1 - r.1.2.2) r.2) :=
    hB.measurable.comp (by fun_prop : Continuous fun r : (((ℝ × E) × (E × E)) × E) ↦
      (r.1.2.1 - r.1.2.2, r.2)).measurable
  have hm3 : MeasurableSet {r : (((ℝ × E) × (E × E)) × E) |
      B (r.1.2.1 - r.1.2.2) r.2 ≤ (K_nat : ℝ)} :=
    measurableSet_le hmB measurable_const
  exact hmB.indicator (hm1.inter (hm2.inter hm3))

/-- Identifies the `lintegral` of the truncated gain integrand over `A × B_{RStar} × S^{d-1}` with
the `μBox`-integral of `(g' * g*') * truncGainTest B A RStar K_nat`, used for `W.S.f n` and
`W.fSt`. -/
private lemma lintegral_truncGain_eq_ofReal_muBox {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (m K_nat : ℕ) {RStar : ℝ} (hRS_pos : 0 < RStar)
    {E_M : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hEM_meas : MeasurableSet E_M)
    {A : Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))}
    (hA_meas : MeasurableSet A) (hA_sub : A ⊆ subsolBox d m)
    (hA_EM : ∀ q ∈ A, (q.1, q.2.1) ∈ E_M)
    {g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      g q.1 q.2.1 q.2.2))
    (hg_nn : ∀ t x v, 0 < t → 0 ≤ g t x v)
    (hpost_int : Integrable (fun r : (((ℝ × EuclideanSpace ℝ (Fin d)) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) × EuclideanSpace ℝ (Fin d)) ↦
        g r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
          g r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2))
      (((volume.restrict E_M).prod ((volume.prod volume).restrict
        {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ ((m : ℝ) + 1 + RStar) ^ 2})).prod (sphereSurfaceMeasure d))) :
    let E := EuclideanSpace ℝ (Fin d)
    let R : ℝ := (m : ℝ) + 1
    let Ω : Set (E × E) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ (R + RStar) ^ 2}
    let μBox : Measure (((ℝ × E) × (E × E)) × E) :=
      ((volume.restrict E_M).prod ((volume.prod volume).restrict Ω)).prod (sphereSurfaceMeasure d)
    (∫⁻ q in A, ∫⁻ vStar in Metric.closedBall (0 : E) RStar, ∫⁻ ω,
      ENNReal.ofReal ((if B (q.2.2 - vStar) ω ≤ (K_nat : ℝ) then B (q.2.2 - vStar) ω else 0) *
        (g q.1 q.2.1 (elasticPostVel q.2.2 vStar ω) *
          g q.1 q.2.1 (elasticPostVelStar q.2.2 vStar ω))) ∂sphereSurfaceMeasure d) =
    ENNReal.ofReal (∫ r, (g r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
      g r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) *
        truncGainTest B A RStar K_nat r ∂μBox) := by
  let E := EuclideanSpace ℝ (Fin d)
  let R : ℝ := (m : ℝ) + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  let Ω : Set (E × E) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ (R + RStar) ^ 2}
  let μBox : Measure (((ℝ × E) × (E × E)) × E) :=
    ((volume.restrict E_M).prod ((volume.prod volume).restrict Ω)).prod (sphereSurfaceMeasure d)
  let μ0 : Measure (((ℝ × E) × (E × E)) × E) :=
    ((volume.prod volume).prod (volume.prod volume)).prod (sphereSurfaceMeasure d)
  let ψ := truncGainTest B A RStar K_nat
  have hΩ_meas : MeasurableSet Ω :=
    measurableSet_le ((continuous_norm.pow 2).comp continuous_fst |>.add
      ((continuous_norm.pow 2).comp continuous_snd)).measurable measurable_const
  have hμBox_eq : μBox = μ0.restrict ((E_M ×ˢ Ω) ×ˢ Set.univ) := by
    dsimp only [μBox, μ0]
    rw [← Measure.prod_restrict, Measure.restrict_univ, ← Measure.prod_restrict,
      Measure.volume_eq_prod]
  have hψ_meas : Measurable ψ := measurable_truncGainTest hB hA_meas RStar K_nat
  have hψ_bdd : ∀ r, 0 ≤ ψ r ∧ ψ r ≤ (K_nat : ℝ) := fun r ↦ by
    dsimp only [ψ, truncGainTest]
    by_cases h : r ∈ {r : (((ℝ × E) × (E × E)) × E) |
        (r.1.1.1, (r.1.1.2, r.1.2.1)) ∈ A ∧ ‖r.1.2.2‖ ≤ RStar ∧
        B (r.1.2.1 - r.1.2.2) r.2 ≤ (K_nat : ℝ)}
    · rw [indicator_of_mem h]; exact ⟨hB.nonneg _ _, h.2.2⟩
    · rw [indicator_of_notMem h]; exact ⟨le_rfl, Nat.cast_nonneg K_nat⟩
  have hint_prod : Integrable (fun r ↦
      (g r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
        g r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) * ψ r) μBox := by
    refine (hpost_int.norm.const_mul (K_nat : ℝ)).mono'
      (hpost_int.aestronglyMeasurable.mul hψ_meas.aestronglyMeasurable)
      (Eventually.of_forall fun r ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_bdd r).1, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hψ_bdd r).2 (abs_nonneg _)
  have hnn_prod : ∀ r, 0 ≤ (g r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
      g r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) * ψ r := fun r ↦ by
    by_cases hmem : r ∈ {r : (((ℝ × E) × (E × E)) × E) |
        (r.1.1.1, (r.1.1.2, r.1.2.1)) ∈ A ∧ ‖r.1.2.2‖ ≤ RStar ∧
        B (r.1.2.1 - r.1.2.2) r.2 ≤ (K_nat : ℝ)}
    · have ht : 0 < r.1.1.1 := (hA_sub hmem.1).1.1
      exact mul_nonneg (mul_nonneg (hg_nn _ _ _ ht) (hg_nn _ _ _ ht)) (hψ_bdd r).1
    · have h0 : ψ r = 0 := indicator_of_notMem hmem _
      rw [h0, mul_zero]
  change _ = ENNReal.ofReal (∫ r, (g r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
      g r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) * ψ r ∂μBox)
  rw [ofReal_integral_eq_lintegral_ofReal hint_prod (Eventually.of_forall hnn_prod), hμBox_eq]
  let S_tgt : Set ((ℝ × (E × E)) × (E × E)) :=
    A ×ˢ (Metric.closedBall (0 : E) RStar ×ˢ Set.univ)
  have hS_meas : MeasurableSet S_tgt :=
    hA_meas.prod (measurableSet_closedBall.prod MeasurableSet.univ)
  let e := gainReassocEquiv d
  have he_mp := measurePreserving_gainReassocEquiv d
  have hpre_sub : e ⁻¹' S_tgt ⊆ (E_M ×ˢ Ω) ×ˢ Set.univ := by
    rintro ⟨⟨⟨t, x⟩, ⟨v, vS⟩⟩, ω⟩ hr
    change ((t, (x, v)), (vS, ω)) ∈ S_tgt at hr
    have hqA : (t, (x, v)) ∈ A := hr.1
    have hvS : ‖vS‖ ≤ RStar := mem_closedBall_zero_iff.mp hr.2.1
    have hvR : ‖v‖ ≤ R := mem_closedBall_zero_iff.mp (hA_sub hqA).2.2
    refine ⟨⟨hA_EM _ hqA, ?_⟩, trivial⟩
    change ‖v‖ ^ 2 + ‖vS‖ ^ 2 ≤ (R + RStar) ^ 2
    nlinarith [norm_nonneg v, norm_nonneg vS]
  let F_s : (ℝ × (E × E)) × (E × E) → ℝ≥0∞ := fun s ↦
    ENNReal.ofReal ((if B (s.1.2.2 - s.2.1) s.2.2 ≤ (K_nat : ℝ)
      then B (s.1.2.2 - s.2.1) s.2.2 else 0) *
      (g s.1.1 s.1.2.1 (elasticPostVel s.1.2.2 s.2.1 s.2.2) *
        g s.1.1 s.1.2.1 (elasticPostVelStar s.1.2.2 s.2.1 s.2.2)))
  have hFs_meas : Measurable F_s := by
    have hmB : Measurable (fun s : (ℝ × (E × E)) × (E × E) ↦ B (s.1.2.2 - s.2.1) s.2.2) :=
      hB.measurable.comp (by fun_prop : Continuous fun s : (ℝ × (E × E)) × (E × E) ↦
        (s.1.2.2 - s.2.1, s.2.2)).measurable
    have hp1 : Continuous (fun s : (ℝ × (E × E)) × (E × E) ↦
        (s.1.1, (s.1.2.1, elasticPostVel s.1.2.2 s.2.1 s.2.2))) := by
      simp only [elasticPostVel_apply]; fun_prop
    have hp2 : Continuous (fun s : (ℝ × (E × E)) × (E × E) ↦
        (s.1.1, (s.1.2.1, elasticPostVelStar s.1.2.2 s.2.1 s.2.2))) := by
      simp only [elasticPostVelStar_apply]; fun_prop
    exact ENNReal.continuous_ofReal.measurable.comp
      ((Measurable.ite (measurableSet_le hmB measurable_const) hmB measurable_const).mul
        ((hg_meas.comp hp1.measurable).mul (hg_meas.comp hp2.measurable)))
  have hLHS_eq : (∫⁻ q in A, ∫⁻ vStar in Metric.closedBall (0 : E) RStar, ∫⁻ ω,
      ENNReal.ofReal ((if B (q.2.2 - vStar) ω ≤ (K_nat : ℝ) then B (q.2.2 - vStar) ω else 0) *
        (g q.1 q.2.1 (elasticPostVel q.2.2 vStar ω) *
          g q.1 q.2.1 (elasticPostVelStar q.2.2 vStar ω))) ∂sphereSurfaceMeasure d) =
      ∫⁻ s in S_tgt, F_s s ∂((volume : Measure (ℝ × (E × E))).prod
        ((volume : Measure E).prod (sphereSurfaceMeasure d))) := by
    dsimp only [S_tgt]
    rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod F_s hFs_meas.aemeasurable]
    refine lintegral_congr fun q ↦ ?_
    exact (lintegral_prod (fun p : E × E ↦ F_s (q, p))
      (hFs_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
  rw [hLHS_eq]
  have hres := he_mp.restrict_preimage_emb e.measurableEmbedding S_tgt
  rw [← hres.lintegral_comp_emb e.measurableEmbedding F_s,
    ← lintegral_indicator (e.measurable hS_meas),
    ← lintegral_indicator ((hEM_meas.prod hΩ_meas).prod MeasurableSet.univ)]
  refine lintegral_congr fun r ↦ ?_
  by_cases hr : r ∈ e ⁻¹' S_tgt
  · have hr2 : r ∈ (E_M ×ˢ Ω) ×ˢ (Set.univ : Set E) := hpre_sub hr
    rw [indicator_of_mem hr, indicator_of_mem hr2]
    have hr' : ((r.1.1.1, (r.1.1.2, r.1.2.1)), (r.1.2.2, r.2)) ∈ S_tgt := hr
    have hqA : (r.1.1.1, (r.1.1.2, r.1.2.1)) ∈ A := hr'.1
    have hvS : ‖r.1.2.2‖ ≤ RStar := by simpa [Metric.mem_closedBall, dist_zero_right] using hr'.2.1
    dsimp only [F_s, e, ψ, truncGainTest]
    rw [gainReassocEquiv_apply]
    by_cases hBK : B (r.1.2.1 - r.1.2.2) r.2 ≤ (K_nat : ℝ)
    · rw [indicator_of_mem (show r ∈ {r : (((ℝ × E) × (E × E)) × E) |
          (r.1.1.1, (r.1.1.2, r.1.2.1)) ∈ A ∧ ‖r.1.2.2‖ ≤ RStar ∧
          B (r.1.2.1 - r.1.2.2) r.2 ≤ (K_nat : ℝ)} from ⟨hqA, hvS, hBK⟩)]
      simp only [hBK, ↓reduceIte, mul_comm]
    · rw [indicator_of_notMem (show r ∉ {r : (((ℝ × E) × (E × E)) × E) |
          (r.1.1.1, (r.1.1.2, r.1.2.1)) ∈ A ∧ ‖r.1.2.2‖ ≤ RStar ∧
          B (r.1.2.1 - r.1.2.2) r.2 ≤ (K_nat : ℝ)} from fun h ↦ hBK h.2.2)]
      simp only [hBK, ↓reduceIte, zero_mul, mul_zero]
  · rw [indicator_of_notMem hr]
    by_cases hr2 : r ∈ (E_M ×ˢ Ω) ×ˢ (Set.univ : Set E)
    · rw [indicator_of_mem hr2]
      have hnot : r ∉ {r : (((ℝ × E) × (E × E)) × E) |
          (r.1.1.1, (r.1.1.2, r.1.2.1)) ∈ A ∧ ‖r.1.2.2‖ ≤ RStar ∧
          B (r.1.2.1 - r.1.2.2) r.2 ≤ (K_nat : ℝ)} := fun h ↦ hr (show
        ((r.1.1.1, (r.1.1.2, r.1.2.1)), (r.1.2.2, r.2)) ∈ S_tgt from ⟨h.1,
        by simpa [Metric.mem_closedBall, dist_zero_right] using h.2.1, trivial⟩)
      dsimp only [ψ, truncGainTest]; rw [indicator_of_notMem hnot, mul_zero, ENNReal.ofReal_zero]
    · rw [indicator_of_notMem hr2]

/-- Core splitting bound on a measurable subset `A ⊆ subsolBox d m` lying over a good set `E_M`:
dominates the renormalized damped gain integral on `A` by the truncated-kernel `μBox`-integral
plus explicit velocity-tail, kernel-tail, and entropy-dissipation error terms. -/
private lemma setIntegral_dampedGainDiv_split_le {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    (m K_nat n : ℕ) {RStar Λ δ η : ℝ} (hRS_pos : 0 < RStar) (hΛ : 1 < Λ) (hδ : 0 < δ)
    (hη_nn : 0 ≤ η)
    {E_M : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hEM_meas : MeasurableSet E_M)
    {A : Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))}
    (hA_meas : MeasurableSet A) (hA_sub : A ⊆ subsolBox d m)
    (hA_EM : ∀ q ∈ A, (q.1, q.2.1) ∈ E_M)
    (htail_v : ∀ vStar : EuclideanSpace ℝ (Fin d), RStar < ‖vStar‖ →
      (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1),
        boltzmannAngularIntegral B (v - vStar)) ≤ η * (1 + ‖vStar‖ ^ 2))
    (htail_K : (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1 + RStar),
      ∫ ω, (if (K_nat : ℝ) < B z ω then B z ω else 0) ∂sphereSurfaceMeasure d) ≤ η)
    (hpost_int : Integrable (fun r : (((ℝ × EuclideanSpace ℝ (Fin d)) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) × EuclideanSpace ℝ (Fin d)) ↦
        W.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
          W.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2))
      (((volume.restrict E_M).prod ((volume.prod volume).restrict
        {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ ((m : ℝ) + 1 + RStar) ^ 2})).prod (sphereSurfaceMeasure d))) :
    let E := EuclideanSpace ℝ (Fin d)
    let R : ℝ := (m : ℝ) + 1
    let Ω : Set (E × E) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ (R + RStar) ^ 2}
    let μBox : Measure (((ℝ × E) × (E × E)) × E) :=
      ((volume.restrict E_M).prod ((volume.prod volume).restrict Ω)).prod (sphereSurfaceMeasure d)
    (∫ q in A, dampedCollisionGainOp B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2 /
        (1 + δ * W.S.f n q.1 q.2.1 q.2.2)) ≤
      (∫ r, (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
        W.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) *
          truncGainTest B A RStar K_nat r ∂μBox) +
      2 * (Λ / δ) * R * W.S.C₀ * η + 4 * (Real.log Λ)⁻¹ * W.S.cD := by
  let E := EuclideanSpace ℝ (Fin d)
  let R : ℝ := (m : ℝ) + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  let B_R : Set E := Metric.closedBall 0 R
  let B_RS : Set E := Metric.closedBall 0 RStar
  let k : ℕ := W.S.idx n
  have hlogΛ : 0 < Real.log Λ := Real.log_pos hΛ
  let Ω : Set (E × E) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ (R + RStar) ^ 2}
  let μBox : Measure (((ℝ × E) × (E × E)) × E) :=
    ((volume.restrict E_M).prod ((volume.prod volume).restrict Ω)).prod (sphereSurfaceMeasure d)
  let ψ := truncGainTest B A RStar K_nat
  have hA_cyl : A ⊆ Set.Ioc (0 : ℝ) R ×ˢ (Set.univ ×ˢ B_R) :=
    hA_sub.trans (Set.prod_mono Subset.rfl (Set.prod_mono (Set.subset_univ _) Subset.rfl))
  have hA_slab : A ⊆ Set.Ioc (0 : ℝ) R ×ˢ (Set.univ : Set (E × E)) :=
    hA_sub.trans (Set.prod_mono Subset.rfl (Set.subset_univ _))
  obtain ⟨_, _, hGb⟩ := W.S.gainDiv_ball R hR
  have hGain_int : IntegrableOn (fun q : ℝ × (E × E) ↦
      dampedCollisionGainOp B k (W.S.f n q.1 q.2.1) q.2.2 / (1 + δ * W.S.f n q.1 q.2.1 q.2.2))
      A volume := (hGb Λ hΛ δ hδ n 0 R le_rfl hR.le).1.mono_set hA_cyl
  have hGain_nn : ∀ q ∈ A, 0 ≤ dampedCollisionGainOp B k (W.S.f n q.1 q.2.1) q.2.2 /
      (1 + δ * W.S.f n q.1 q.2.1 q.2.2) := fun q hq ↦ by
    have hnn := W.S.nonneg n (hA_sub hq).1.1.le q.2.1
    exact div_nonneg (dampedCollisionGainOp_nonneg hB.nonneg k hnn q.2.2)
      (by linarith [mul_nonneg hδ.le (hnn q.2.2)])
  have hMain_nn : 0 ≤ ∫ r, (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
      W.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) * ψ r ∂μBox := by
    refine integral_nonneg fun r ↦ ?_
    dsimp only [ψ, truncGainTest]
    by_cases h : r ∈ {r : (((ℝ × E) × (E × E)) × E) |
        (r.1.1.1, (r.1.1.2, r.1.2.1)) ∈ A ∧ ‖r.1.2.2‖ ≤ RStar ∧
        B (r.1.2.1 - r.1.2.2) r.2 ≤ (K_nat : ℝ)}
    · rw [indicator_of_mem h]
      have ht := (hA_sub h.1).1.1
      exact mul_nonneg (mul_nonneg (W.S.nonneg n ht.le _ _) (W.S.nonneg n ht.le _ _))
        (hB.nonneg _ _)
    · rw [indicator_of_notMem h, mul_zero]
      exact le_rfl
  have hRHS_nn : 0 ≤ (∫ r, (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
      W.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) * ψ r ∂μBox) +
      2 * (Λ / δ) * R * W.S.C₀ * η + 4 * (Real.log Λ)⁻¹ * W.S.cD :=
    add_nonneg (add_nonneg hMain_nn (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hR.le)
      W.S.hC₀) hη_nn)) (mul_nonneg (by positivity) W.S.hcD)
  change (∫ q in A, dampedCollisionGainOp B k (W.S.f n q.1 q.2.1) q.2.2 /
      (1 + δ * W.S.f n q.1 q.2.1 q.2.2)) ≤
    (∫ r, (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
      W.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) * ψ r ∂μBox) +
    2 * (Λ / δ) * R * W.S.C₀ * η + 4 * (Real.log Λ)⁻¹ * W.S.cD
  rw [← ENNReal.ofReal_le_ofReal_iff hRHS_nn,
    ofReal_integral_eq_lintegral_ofReal hGain_int ((ae_restrict_mem hA_meas).mono hGain_nn)]
  -- Define the 4 pieces on `q ∈ ℝ × (E × E)`
  let B_cut : E → E → ℝ := fun z ω ↦ if B z ω ≤ (K_nat : ℝ) then B z ω else 0
  let B_hi : E → E → ℝ := fun z ω ↦ if (K_nat : ℝ) < B z ω then B z ω else 0
  let T0 : ℝ × (E × E) → ℝ≥0∞ := fun q ↦
    ∫⁻ vStar in B_RS, ∫⁻ ω, ENNReal.ofReal (B_cut (q.2.2 - vStar) ω *
      (W.S.f n q.1 q.2.1 (elasticPostVel q.2.2 vStar ω) *
        W.S.f n q.1 q.2.1 (elasticPostVelStar q.2.2 vStar ω))) ∂sphereSurfaceMeasure d
  let T1 : ℝ × (E × E) → ℝ≥0∞ := fun q ↦
    ∫⁻ vStar in B_RSᶜ, ∫⁻ ω,
      ENNReal.ofReal ((Λ / δ) * (B (q.2.2 - vStar) ω * W.S.f n q.1 q.2.1 vStar))
        ∂sphereSurfaceMeasure d
  let T2 : ℝ × (E × E) → ℝ≥0∞ := fun q ↦
    ∫⁻ vStar in B_RS, ∫⁻ ω,
      ENNReal.ofReal ((Λ / δ) * (B_hi (q.2.2 - vStar) ω * W.S.f n q.1 q.2.1 vStar))
        ∂sphereSurfaceMeasure d
  let T3 : ℝ × (E × E) → ℝ≥0∞ := fun q ↦
    ∫⁻ vStar : E, ∫⁻ ω,
      ENNReal.ofReal ((Real.log Λ)⁻¹ *
        dampedEntropyDissipationIntegrand B k (W.S.f n q.1 q.2.1) ((q.2.2, vStar), ω))
        ∂sphereSurfaceMeasure d
  -- Measurability of `T0`, `T1`, `T2`
  have hmB_p : Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦ B (p.1.1.2.2 - p.1.2) p.2) :=
    hB.measurable.comp (by fun_prop : Continuous fun p : ((ℝ × (E × E)) × E) × E ↦
      (p.1.1.2.2 - p.1.2, p.2)).measurable
  have hmf_vs : Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦ W.S.f n p.1.1.1 p.1.1.2.1 p.1.2) :=
    (W.S.meas n).comp (by fun_prop : Continuous fun p : ((ℝ × (E × E)) × E) × E ↦
      (p.1.1.1, (p.1.1.2.1, p.1.2))).measurable
  have hT0_meas : Measurable T0 := by
    have hp1 : Continuous (fun p : ((ℝ × (E × E)) × E) × E ↦
        (p.1.1.1, (p.1.1.2.1, elasticPostVel p.1.1.2.2 p.1.2 p.2))) := by
      simp only [elasticPostVel_apply]; fun_prop
    have hp2 : Continuous (fun p : ((ℝ × (E × E)) × E) × E ↦
        (p.1.1.1, (p.1.1.2.1, elasticPostVelStar p.1.1.2.2 p.1.2 p.2))) := by
      simp only [elasticPostVelStar_apply]; fun_prop
    have hm_cut : Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦ B_cut (p.1.1.2.2 - p.1.2) p.2) :=
      Measurable.ite (measurableSet_le hmB_p measurable_const) hmB_p measurable_const
    exact Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right'
      (ENNReal.continuous_ofReal.measurable.comp
        (hm_cut.mul (((W.S.meas n).comp hp1.measurable).mul ((W.S.meas n).comp hp2.measurable)))))
  have hT1_meas : Measurable T1 :=
    Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right'
      (ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul (hmB_p.mul hmf_vs))))
  have hT2_meas : Measurable T2 := by
    have hm_hi : Measurable (fun p : ((ℝ × (E × E)) × E) × E ↦ B_hi (p.1.1.2.2 - p.1.2) p.2) :=
      Measurable.ite (measurableSet_lt measurable_const hmB_p) hmB_p measurable_const
    exact Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right'
      (ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul (hm_hi.mul hmf_vs))))
  -- Pointwise domination on `q ∈ A`
  have hpt : ∀ q ∈ A,
      ENNReal.ofReal (dampedCollisionGainOp B k (W.S.f n q.1 q.2.1) q.2.2 /
        (1 + δ * W.S.f n q.1 q.2.1 q.2.2)) ≤ T0 q + T1 q + T2 q + T3 q := fun q hq ↦ by
    have ht0 : 0 ≤ q.1 := (hA_sub hq).1.1.le
    let g := W.S.f n q.1 q.2.1
    have hg_pos : ∀ w, 0 < g w := fun w ↦ W.S.pos n q.1 ht0 q.2.1 w
    have hg_nn : ∀ w, 0 ≤ g w := fun w ↦ (hg_pos w).le
    have hden_pos : 0 < 1 + δ * g q.2.2 := by nlinarith [hg_pos q.2.2]
    have hQ_eq : dampedCollisionGainOp B k g q.2.2 / (1 + δ * g q.2.2) =
        ∫ vStar : E, ∫ ω, (truncBoltzmannKernel B k (q.2.2 - vStar) ω *
            (g (elasticPostVel q.2.2 vStar ω) * g (elasticPostVelStar q.2.2 vStar ω)) /
            dampedCollisionDenom k (g (elasticPostVel q.2.2 vStar ω))
              (g (elasticPostVelStar q.2.2 vStar ω)) (g q.2.2) (g vStar)) /
          (1 + δ * g q.2.2) ∂sphereSurfaceMeasure d := by
      rw [dampedCollisionGainOp_apply, ← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun vStar ↦ ?_)
      dsimp only; rw [← integral_div]
    have h1_le : ENNReal.ofReal (dampedCollisionGainOp B k g q.2.2 / (1 + δ * g q.2.2)) ≤
        ∫⁻ vStar : E, ∫⁻ ω, ENNReal.ofReal ((truncBoltzmannKernel B k (q.2.2 - vStar) ω *
            (g (elasticPostVel q.2.2 vStar ω) * g (elasticPostVelStar q.2.2 vStar ω)) /
            dampedCollisionDenom k (g (elasticPostVel q.2.2 vStar ω))
              (g (elasticPostVelStar q.2.2 vStar ω)) (g q.2.2) (g vStar)) /
          (1 + δ * g q.2.2)) ∂sphereSurfaceMeasure d := by
      rw [hQ_eq]
      refine (ofReal_integral_le_lintegral_ofReal (Eventually.of_forall fun vStar ↦
        integral_nonneg fun ω ↦ div_nonneg (div_nonneg
          (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg k _ _)
            (mul_nonneg (hg_nn _) (hg_nn _)))
          (dampedCollisionDenom_pos k (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _)).le)
          hden_pos.le)).trans ?_
      exact lintegral_mono fun vStar ↦ ofReal_integral_le_lintegral_ofReal
        (Eventually.of_forall fun ω ↦ div_nonneg (div_nonneg
          (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg k _ _)
            (mul_nonneg (hg_nn _) (hg_nn _)))
          (dampedCollisionDenom_pos k (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _)).le) hden_pos.le)
    refine h1_le.trans ?_
    rw [← lintegral_add_compl _ (measurableSet_closedBall (x := (0 : E)) (ε := RStar))]
    have hm_ind0 : Measurable (fun vStar : E ↦ ∫⁻ ω, ENNReal.ofReal (B_cut (q.2.2 - vStar) ω *
        (g (elasticPostVel q.2.2 vStar ω) * g (elasticPostVelStar q.2.2 vStar ω)))
          ∂sphereSurfaceMeasure d) := by
      have hmB0 : Measurable (fun p : E × E ↦ B (q.2.2 - p.1) p.2) :=
        hB.measurable.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
      have hmC0 : Measurable (fun p : E × E ↦ B_cut (q.2.2 - p.1) p.2) :=
        Measurable.ite (measurableSet_le hmB0 measurable_const) hmB0 measurable_const
      have hmg : Measurable g :=
        (W.S.meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have hp1 : Continuous (fun p : E × E ↦ elasticPostVel q.2.2 p.1 p.2) := by
        simp only [elasticPostVel_apply]; fun_prop
      have hp2 : Continuous (fun p : E × E ↦ elasticPostVelStar q.2.2 p.1 p.2) := by
        simp only [elasticPostVelStar_apply]; fun_prop
      exact Measurable.lintegral_prod_right' (ENNReal.continuous_ofReal.measurable.comp
        (hmC0.mul ((hmg.comp hp1.measurable).mul (hmg.comp hp2.measurable))))
    have hm_ind2 : Measurable (fun vStar : E ↦ ∫⁻ ω,
        ENNReal.ofReal ((Λ / δ) * (B_hi (q.2.2 - vStar) ω * g vStar)) ∂sphereSurfaceMeasure d) := by
      have hmB0 : Measurable (fun p : E × E ↦ B (q.2.2 - p.1) p.2) :=
        hB.measurable.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
      have hmH0 : Measurable (fun p : E × E ↦ B_hi (q.2.2 - p.1) p.2) :=
        Measurable.ite (measurableSet_lt measurable_const hmB0) hmB0 measurable_const
      have hmg : Measurable g :=
        (W.S.meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      exact Measurable.lintegral_prod_right' (ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.mul (hmH0.mul (hmg.comp measurable_fst))))
    have hm_ind1 : Measurable (fun vStar : E ↦ ∫⁻ ω,
        ENNReal.ofReal ((Λ / δ) * (B (q.2.2 - vStar) ω * g vStar)) ∂sphereSurfaceMeasure d) := by
      have hmB0 : Measurable (fun p : E × E ↦ B (q.2.2 - p.1) p.2) :=
        hB.measurable.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
      have hmg : Measurable g :=
        (W.S.meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      exact Measurable.lintegral_prod_right' (ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.mul (hmB0.mul (hmg.comp measurable_fst))))
    have hT3_split : T3 q =
        (∫⁻ vStar in B_RS, ∫⁻ ω, ENNReal.ofReal ((Real.log Λ)⁻¹ *
          dampedEntropyDissipationIntegrand B k g ((q.2.2, vStar), ω)) ∂sphereSurfaceMeasure d) +
        (∫⁻ vStar in B_RSᶜ, ∫⁻ ω, ENNReal.ofReal ((Real.log Λ)⁻¹ *
          dampedEntropyDissipationIntegrand B k g ((q.2.2, vStar), ω)) ∂sphereSurfaceMeasure d) :=
      (lintegral_add_compl _ measurableSet_closedBall).symm
    have hin_bound : (∫⁻ vStar in B_RS, ∫⁻ ω, ENNReal.ofReal ((truncBoltzmannKernel B k
        (q.2.2 - vStar) ω * (g (elasticPostVel q.2.2 vStar ω) *
          g (elasticPostVelStar q.2.2 vStar ω)) /
        dampedCollisionDenom k (g (elasticPostVel q.2.2 vStar ω))
          (g (elasticPostVelStar q.2.2 vStar ω)) (g q.2.2) (g vStar)) /
        (1 + δ * g q.2.2)) ∂sphereSurfaceMeasure d) ≤
        T0 q + T2 q + (∫⁻ vStar in B_RS, ∫⁻ ω, ENNReal.ofReal ((Real.log Λ)⁻¹ *
          dampedEntropyDissipationIntegrand B k g ((q.2.2, vStar), ω))
            ∂sphereSurfaceMeasure d) := by
      dsimp only [T0, T2]
      have h02 : (∫⁻ vStar in B_RS, ∫⁻ ω, ENNReal.ofReal (B_cut (q.2.2 - vStar) ω *
            (W.S.f n q.1 q.2.1 (elasticPostVel q.2.2 vStar ω) *
              W.S.f n q.1 q.2.1 (elasticPostVelStar q.2.2 vStar ω))) ∂sphereSurfaceMeasure d) +
          (∫⁻ vStar in B_RS, ∫⁻ ω, ENNReal.ofReal ((Λ / δ) *
            (B_hi (q.2.2 - vStar) ω * W.S.f n q.1 q.2.1 vStar)) ∂sphereSurfaceMeasure d) =
          ∫⁻ vStar in B_RS, ((∫⁻ ω, ENNReal.ofReal (B_cut (q.2.2 - vStar) ω *
            (g (elasticPostVel q.2.2 vStar ω) * g (elasticPostVelStar q.2.2 vStar ω)))
              ∂sphereSurfaceMeasure d) +
            (∫⁻ ω, ENNReal.ofReal ((Λ / δ) * (B_hi (q.2.2 - vStar) ω * g vStar))
              ∂sphereSurfaceMeasure d)) := (lintegral_add_left hm_ind0 _).symm
      have hm02 : Measurable (fun vStar : E ↦ (∫⁻ ω, ENNReal.ofReal (B_cut (q.2.2 - vStar) ω *
            (g (elasticPostVel q.2.2 vStar ω) * g (elasticPostVelStar q.2.2 vStar ω)))
              ∂sphereSurfaceMeasure d) +
          (∫⁻ ω, ENNReal.ofReal ((Λ / δ) * (B_hi (q.2.2 - vStar) ω * g vStar))
              ∂sphereSurfaceMeasure d)) := hm_ind0.add hm_ind2
      rw [h02, ← lintegral_add_left hm02]
      refine lintegral_mono fun vStar ↦ ?_
      have hm_ω0 : Measurable (fun ω : E ↦ ENNReal.ofReal (B_cut (q.2.2 - vStar) ω *
          (g (elasticPostVel q.2.2 vStar ω) * g (elasticPostVelStar q.2.2 vStar ω)))) := by
        have hmBω : Measurable (fun ω : E ↦ B (q.2.2 - vStar) ω) :=
          hB.measurable.comp (measurable_const.prodMk measurable_id)
        have hmg : Measurable g :=
          (W.S.meas n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        have hp1 : Continuous (fun ω : E ↦ elasticPostVel q.2.2 vStar ω) := by
          simp only [elasticPostVel_apply]; fun_prop
        have hp2 : Continuous (fun ω : E ↦ elasticPostVelStar q.2.2 vStar ω) := by
          simp only [elasticPostVelStar_apply]; fun_prop
        exact ENNReal.continuous_ofReal.measurable.comp
          ((Measurable.ite (measurableSet_le hmBω measurable_const) hmBω measurable_const).mul
            ((hmg.comp hp1.measurable).mul (hmg.comp hp2.measurable)))
      have hm_ω2 : Measurable (fun ω : E ↦
          ENNReal.ofReal ((Λ / δ) * (B_hi (q.2.2 - vStar) ω * g vStar))) := by
        have hmBω : Measurable (fun ω : E ↦ B (q.2.2 - vStar) ω) :=
          hB.measurable.comp (measurable_const.prodMk measurable_id)
        exact ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
          ((Measurable.ite (measurableSet_lt measurable_const hmBω) hmBω measurable_const).mul
            measurable_const))
      have hm_ω02 : Measurable (fun ω : E ↦
          ENNReal.ofReal (B_cut (q.2.2 - vStar) ω *
            (g (elasticPostVel q.2.2 vStar ω) * g (elasticPostVelStar q.2.2 vStar ω))) +
          ENNReal.ofReal ((Λ / δ) * (B_hi (q.2.2 - vStar) ω * g vStar))) := hm_ω0.add hm_ω2
      rw [← lintegral_add_left hm_ω0, ← lintegral_add_left hm_ω02]
      refine lintegral_mono fun ω ↦ ?_
      let a := g (elasticPostVel q.2.2 vStar ω) * g (elasticPostVelStar q.2.2 vStar ω)
      let b := g q.2.2
      let c := g vStar
      let D := dampedCollisionDenom k (g (elasticPostVel q.2.2 vStar ω))
        (g (elasticPostVelStar q.2.2 vStar ω)) b c
      let w := truncBoltzmannKernel B k (q.2.2 - vStar) ω / D
      have hD_ge : 1 ≤ D := one_le_dampedCollisionDenom k (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _)
      have hw_nn : 0 ≤ w := div_nonneg (truncBoltzmannKernel_nonneg hB.nonneg k _ _)
        (zero_le_one.trans hD_ge)
      have hw_le : w ≤ B (q.2.2 - vStar) ω :=
        (div_le_self (truncBoltzmannKernel_nonneg hB.nonneg k _ _) hD_ge).trans
          (truncBoltzmannKernel_le hB.nonneg k _ _)
      have hd_nn : 0 ≤ (Real.log Λ)⁻¹ *
          dampedEntropyDissipationIntegrand B k g ((q.2.2, vStar), ω) :=
        mul_nonneg (inv_nonneg.mpr hlogΛ.le)
          (dampedEntropyDissipationIntegrand_nonneg_of_nonneg hB.nonneg k hg_nn
            ((q.2.2, vStar), ω))
      have h0_nn : 0 ≤ B_cut (q.2.2 - vStar) ω * a := by
        dsimp only [B_cut]; split_ifs
        · exact mul_nonneg (hB.nonneg _ _) (mul_nonneg (hg_nn _) (hg_nn _))
        · simp
      have h2_nn : 0 ≤ (Λ / δ) * (B_hi (q.2.2 - vStar) ω * c) := by
        dsimp only [B_hi]; split_ifs
        · exact mul_nonneg (by positivity) (mul_nonneg (hB.nonneg _ _) (hg_nn _))
        · simp
      rw [← ENNReal.ofReal_add h0_nn h2_nn, ← ENNReal.ofReal_add (add_nonneg h0_nn h2_nn) hd_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hBK : B (q.2.2 - vStar) ω ≤ (K_nat : ℝ)
      · have hcut : B_cut (q.2.2 - vStar) ω = B (q.2.2 - vStar) ω := by
          dsimp only [B_cut]; simp only [hBK, ↓reduceIte]
        have hden1 : 1 ≤ 1 + δ * b := by linarith [mul_nonneg hδ.le (hg_nn q.2.2)]
        have hstep : truncBoltzmannKernel B k (q.2.2 - vStar) ω * a / D / (1 + δ * b) ≤
            B_cut (q.2.2 - vStar) ω * a := by
          rw [hcut, show truncBoltzmannKernel B k (q.2.2 - vStar) ω * a / D / (1 + δ * b) =
              w * a / (1 + δ * b) by dsimp only [w]; ring]
          exact (div_le_self (mul_nonneg hw_nn (mul_nonneg (hg_nn _) (hg_nn _))) hden1).trans
            (mul_le_mul_of_nonneg_right hw_le (mul_nonneg (hg_nn _) (hg_nn _)))
        linarith
      · have hhi : B_hi (q.2.2 - vStar) ω = B (q.2.2 - vStar) ω := by
          dsimp only [B_hi]; simp only [not_le.mp hBK, ↓reduceIte]
        have hdiv := (div_one_add_mul_le_min_add_dissip
          (mul_pos (hg_pos (elasticPostVel q.2.2 vStar ω))
            (hg_pos (elasticPostVelStar q.2.2 vStar ω)))
          (hg_pos q.2.2) (hg_pos vStar) hΛ hδ).trans (add_le_add (min_le_right _ _) le_rfl)
        have hmul := mul_le_mul_of_nonneg_left hdiv hw_nn
        have hEqL : w * (a / (1 + δ * b)) =
            truncBoltzmannKernel B k (q.2.2 - vStar) ω * a / D / (1 + δ * b) := by
          dsimp only [w]; ring
        have hEqR : w * ((Λ / δ) * c + (Real.log Λ)⁻¹ * ((a - b * c) * Real.log (a / (b * c)))) =
            w * ((Λ / δ) * c) + (Real.log Λ)⁻¹ *
              dampedEntropyDissipationIntegrand B k g ((q.2.2, vStar), ω) := by
          rw [dampedEntropyDissipationIntegrand_apply]; dsimp only [w, a, b, c, D]; ring
        rw [hEqL, hEqR] at hmul
        have h2le : w * ((Λ / δ) * c) ≤ (Λ / δ) * (B_hi (q.2.2 - vStar) ω * c) := by
          rw [hhi, show (Λ / δ) * (B (q.2.2 - vStar) ω * c) =
              B (q.2.2 - vStar) ω * ((Λ / δ) * c) by ring]
          exact mul_le_mul_of_nonneg_right hw_le (mul_nonneg (by positivity) (hg_nn vStar))
        linarith
    have hout_bound : (∫⁻ vStar in B_RSᶜ, ∫⁻ ω, ENNReal.ofReal ((truncBoltzmannKernel B k
        (q.2.2 - vStar) ω * (g (elasticPostVel q.2.2 vStar ω) *
          g (elasticPostVelStar q.2.2 vStar ω)) /
        dampedCollisionDenom k (g (elasticPostVel q.2.2 vStar ω))
          (g (elasticPostVelStar q.2.2 vStar ω)) (g q.2.2) (g vStar)) /
        (1 + δ * g q.2.2)) ∂sphereSurfaceMeasure d) ≤
        T1 q + (∫⁻ vStar in B_RSᶜ, ∫⁻ ω, ENNReal.ofReal ((Real.log Λ)⁻¹ *
          dampedEntropyDissipationIntegrand B k g ((q.2.2, vStar), ω))
            ∂sphereSurfaceMeasure d) := by
      dsimp only [T1]
      rw [← lintegral_add_left hm_ind1]
      refine lintegral_mono fun vStar ↦ ?_
      have hm_ω1 : Measurable (fun ω : E ↦
          ENNReal.ofReal ((Λ / δ) * (B (q.2.2 - vStar) ω * g vStar))) :=
        ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
          ((hB.measurable.comp (measurable_const.prodMk measurable_id)).mul measurable_const))
      rw [← lintegral_add_left hm_ω1]
      refine lintegral_mono fun ω ↦ ?_
      let a := g (elasticPostVel q.2.2 vStar ω) * g (elasticPostVelStar q.2.2 vStar ω)
      let b := g q.2.2
      let c := g vStar
      let D := dampedCollisionDenom k (g (elasticPostVel q.2.2 vStar ω))
        (g (elasticPostVelStar q.2.2 vStar ω)) b c
      let w := truncBoltzmannKernel B k (q.2.2 - vStar) ω / D
      have hD_ge : 1 ≤ D := one_le_dampedCollisionDenom k (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _)
      have hw_nn : 0 ≤ w := div_nonneg (truncBoltzmannKernel_nonneg hB.nonneg k _ _)
        (zero_le_one.trans hD_ge)
      have hw_le : w ≤ B (q.2.2 - vStar) ω :=
        (div_le_self (truncBoltzmannKernel_nonneg hB.nonneg k _ _) hD_ge).trans
          (truncBoltzmannKernel_le hB.nonneg k _ _)
      have hd_nn : 0 ≤ (Real.log Λ)⁻¹ *
          dampedEntropyDissipationIntegrand B k g ((q.2.2, vStar), ω) :=
        mul_nonneg (inv_nonneg.mpr hlogΛ.le)
          (dampedEntropyDissipationIntegrand_nonneg_of_nonneg hB.nonneg k hg_nn
            ((q.2.2, vStar), ω))
      rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (mul_nonneg (hB.nonneg _ _) (hg_nn _)))
        hd_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiv := (div_one_add_mul_le_min_add_dissip
        (mul_pos (hg_pos (elasticPostVel q.2.2 vStar ω))
          (hg_pos (elasticPostVelStar q.2.2 vStar ω)))
        (hg_pos q.2.2) (hg_pos vStar) hΛ hδ).trans (add_le_add (min_le_right _ _) le_rfl)
      have hmul := mul_le_mul_of_nonneg_left hdiv hw_nn
      have hEqL : w * (a / (1 + δ * b)) =
          truncBoltzmannKernel B k (q.2.2 - vStar) ω * a / D / (1 + δ * b) := by
        dsimp only [w]; ring
      have hEqR : w * ((Λ / δ) * c + (Real.log Λ)⁻¹ * ((a - b * c) * Real.log (a / (b * c)))) =
          w * ((Λ / δ) * c) + (Real.log Λ)⁻¹ *
            dampedEntropyDissipationIntegrand B k g ((q.2.2, vStar), ω) := by
        rw [dampedEntropyDissipationIntegrand_apply]; dsimp only [w, a, b, c, D]; ring
      rw [hEqL, hEqR] at hmul
      refine hmul.trans (add_le_add ?_ le_rfl)
      calc w * ((Λ / δ) * c)
          ≤ B (q.2.2 - vStar) ω * ((Λ / δ) * c) :=
            mul_le_mul_of_nonneg_right hw_le (mul_nonneg (by positivity) (hg_nn vStar))
        _ = (Λ / δ) * (B (q.2.2 - vStar) ω * c) := by ring
    calc _ ≤ (T0 q + T2 q + (∫⁻ vStar in B_RS, ∫⁻ ω, ENNReal.ofReal ((Real.log Λ)⁻¹ *
                dampedEntropyDissipationIntegrand B k g ((q.2.2, vStar), ω))
                ∂sphereSurfaceMeasure d)) +
              (T1 q + (∫⁻ vStar in B_RSᶜ, ∫⁻ ω, ENNReal.ofReal ((Real.log Λ)⁻¹ *
                dampedEntropyDissipationIntegrand B k g ((q.2.2, vStar), ω))
                ∂sphereSurfaceMeasure d)) := add_le_add hin_bound hout_bound
      _ = T0 q + T1 q + T2 q + T3 q := by rw [hT3_split]; ac_rfl
  -- Bound each of the 4 integrals over `A`
  have hT0_eq : (∫⁻ q in A, T0 q) =
      ENNReal.ofReal (∫ r, (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
        W.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) * ψ r ∂μBox) :=
    lintegral_truncGain_eq_ofReal_muBox hB m K_nat hRS_pos hEM_meas hA_meas hA_sub hA_EM
      (W.S.meas n) (fun t x v ht ↦ W.S.nonneg n ht.le x v) hpost_int
  have hT1_le : (∫⁻ q in A, T1 q) ≤ ENNReal.ofReal ((Λ / δ) * R * W.S.C₀ * η) := by
    have hA_meas_fn : Measurable (boltzmannAngularIntegral B) :=
      hB.measurable.stronglyMeasurable.integral_prod_right.measurable
    calc (∫⁻ q in A, T1 q)
        ≤ ∫⁻ q in Set.Ioc 0 R ×ˢ (Set.univ ×ˢ B_R), T1 q := lintegral_mono_set hA_cyl
      _ = ∫⁻ t in Set.Ioc 0 R, ∫⁻ x : E, ∫⁻ v in B_R, T1 (t, (x, v)) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
            lintegral_prod _ hT1_meas.aemeasurable]
          refine lintegral_congr fun t ↦ ?_
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
          exact lintegral_prod _
            (hT1_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
      _ ≤ ∫⁻ _t in Set.Ioc 0 R, ENNReal.ofReal ((Λ / δ) * η * W.S.C₀) := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
          have hinner_tx : ∀ x : E, (∫⁻ v in B_R, T1 (t, (x, v))) ≤
              ENNReal.ofReal ((Λ / δ) * η) * ∫⁻ vStar : E,
                ENNReal.ofReal ((1 + ‖vStar‖ ^ 2) * W.S.f n t x vStar) := fun x ↦ by
            have hm_vvs : Measurable (fun p : E × E ↦ ∫⁻ ω, ENNReal.ofReal
                ((Λ / δ) * (B (p.1 - p.2) ω * W.S.f n t x p.2)) ∂sphereSurfaceMeasure d) := by
              have hmB0 : Measurable (fun q : (E × E) × E ↦ B (q.1.1 - q.1.2) q.2) :=
                hB.measurable.comp ((measurable_fst.comp measurable_fst |>.sub
                  (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
              have hmf0 : Measurable (fun q : (E × E) × E ↦ W.S.f n t x q.1.2) :=
                (W.S.meas n).comp (measurable_const.prodMk
                  (measurable_const.prodMk (measurable_snd.comp measurable_fst)))
              exact Measurable.lintegral_prod_right' (ENNReal.continuous_ofReal.measurable.comp
                (measurable_const.mul (hmB0.mul hmf0)))
            dsimp only [T1]
            rw [lintegral_lintegral_swap hm_vvs.aemeasurable]
            calc (∫⁻ vStar in B_RSᶜ, ∫⁻ v in B_R, ∫⁻ ω, ENNReal.ofReal
                    ((Λ / δ) * (B (v - vStar) ω * W.S.f n t x vStar)) ∂sphereSurfaceMeasure d)
                ≤ ∫⁻ vStar in B_RSᶜ, ENNReal.ofReal ((Λ / δ) * η) *
                    ENNReal.ofReal ((1 + ‖vStar‖ ^ 2) * W.S.f n t x vStar) := by
                  refine lintegral_mono_ae ((ae_restrict_mem measurableSet_closedBall.compl).mono
                    fun vStar hvStar ↦ ?_)
                  have hgt : RStar < ‖vStar‖ := by
                    simpa [B_RS, Metric.mem_closedBall, dist_zero_right] using hvStar
                  have hfn : 0 ≤ W.S.f n t x vStar := W.S.nonneg n ht.1.le x vStar
                  have hshift : ∀ᵐ v : E ∂volume,
                      Integrable (B (v - vStar)) (sphereSurfaceMeasure d) :=
                    (measurePreserving_sub_right (volume : Measure E)
                      vStar).quasiMeasurePreserving.ae hB.ae_integrable
                  have hcongr_v : ∀ᵐ v : E ∂volume.restrict B_R,
                      (∫⁻ ω, ENNReal.ofReal ((Λ / δ) * (B (v - vStar) ω * W.S.f n t x vStar))
                          ∂sphereSurfaceMeasure d) =
                        ENNReal.ofReal ((Λ / δ) * W.S.f n t x vStar) *
                          ENNReal.ofReal (boltzmannAngularIntegral B (v - vStar)) :=
                    (ae_restrict_of_ae hshift).mono fun v hBi ↦ by
                      have hrew : (fun ω : E ↦ ENNReal.ofReal ((Λ / δ) *
                          (B (v - vStar) ω * W.S.f n t x vStar))) =
                          fun ω ↦ ENNReal.ofReal ((Λ / δ) * W.S.f n t x vStar) *
                            ENNReal.ofReal (B (v - vStar) ω) := funext fun ω ↦ by
                        rw [show (Λ / δ) * (B (v - vStar) ω * W.S.f n t x vStar) =
                            ((Λ / δ) * W.S.f n t x vStar) * B (v - vStar) ω by ring,
                          ENNReal.ofReal_mul (mul_nonneg (by positivity) hfn)]
                      have hm_Bω : Measurable (fun ω : E ↦ ENNReal.ofReal (B (v - vStar) ω)) :=
                        ENNReal.continuous_ofReal.measurable.comp
                          (hB.measurable.comp (measurable_const.prodMk measurable_id))
                      rw [hrew, lintegral_const_mul _ hm_Bω,
                        ← ofReal_integral_eq_lintegral_ofReal hBi
                          (Eventually.of_forall fun ω ↦ hB.nonneg _ _),
                        ← boltzmannAngularIntegral_apply]
                  have hA_int_B : IntegrableOn (fun v : E ↦ boltzmannAngularIntegral B (v - vStar))
                      B_R volume := by
                    have hmp := measurePreserving_sub_right (volume : Measure E) vStar
                    have hpre : (fun v : E ↦ v - vStar) ⁻¹' Metric.closedBall (-vStar) R = B_R := by
                      ext v; simp [B_R, Metric.mem_closedBall, dist_eq_norm]
                    have hres := hmp.restrict_preimage_emb (measurableEmbedding_subRight vStar)
                      (Metric.closedBall (-vStar) R)
                    rw [hpre] at hres
                    exact (hres.integrable_comp_emb (measurableEmbedding_subRight vStar)).mpr
                      (hB.locallyIntegrable_angularIntegral.integrableOn_isCompact
                        (isCompact_closedBall _ _))
                  have hm_Av : Measurable (fun v : E ↦
                      ENNReal.ofReal (boltzmannAngularIntegral B (v - vStar))) :=
                    ENNReal.continuous_ofReal.measurable.comp
                      (hA_meas_fn.comp (measurable_id.sub measurable_const))
                  rw [lintegral_congr_ae hcongr_v, lintegral_const_mul _ hm_Av,
                    ← ofReal_integral_eq_lintegral_ofReal hA_int_B
                      (Eventually.of_forall fun v ↦ hB.angularIntegral_nonneg _),
                    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hfn),
                    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hη_nn)]
                  refine ENNReal.ofReal_le_ofReal ?_
                  calc ((Λ / δ) * W.S.f n t x vStar) *
                          (∫ v in B_R, boltzmannAngularIntegral B (v - vStar))
                      ≤ ((Λ / δ) * W.S.f n t x vStar) * (η * (1 + ‖vStar‖ ^ 2)) :=
                        mul_le_mul_of_nonneg_left (htail_v vStar hgt)
                          (mul_nonneg (by positivity) hfn)
                    _ = ((Λ / δ) * η) * ((1 + ‖vStar‖ ^ 2) * W.S.f n t x vStar) := by ring
              _ ≤ ∫⁻ vStar : E, ENNReal.ofReal ((Λ / δ) * η) *
                    ENNReal.ofReal ((1 + ‖vStar‖ ^ 2) * W.S.f n t x vStar) :=
                  setLIntegral_le_lintegral _ _
              _ = ENNReal.ofReal ((Λ / δ) * η) * ∫⁻ vStar : E,
                    ENNReal.ofReal ((1 + ‖vStar‖ ^ 2) * W.S.f n t x vStar) := by
                  rw [lintegral_const_mul]
                  exact ENNReal.continuous_ofReal.measurable.comp
                    ((measurable_const.add (continuous_norm.pow 2).measurable).mul
                      ((W.S.meas n).comp
                        (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
          calc (∫⁻ x : E, ∫⁻ v in B_R, T1 (t, (x, v)))
              ≤ ∫⁻ x : E, ENNReal.ofReal ((Λ / δ) * η) * ∫⁻ vStar : E,
                  ENNReal.ofReal ((1 + ‖vStar‖ ^ 2) * W.S.f n t x vStar) :=
                lintegral_mono hinner_tx
            _ = ENNReal.ofReal ((Λ / δ) * η) * ∫⁻ p : E × E,
                  ENNReal.ofReal ((1 + ‖p.2‖ ^ 2) * W.S.f n t p.1 p.2) := by
                have hm_mom : Measurable (fun p : E × E ↦
                    ENNReal.ofReal ((1 + ‖p.2‖ ^ 2) * W.S.f n t p.1 p.2)) :=
                  ENNReal.continuous_ofReal.measurable.comp
                    ((measurable_const.add ((continuous_norm.pow 2).comp
                      continuous_snd).measurable).mul
                      ((W.S.meas n).comp (measurable_const.prodMk measurable_id)))
                rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' hm_mom),
                  Measure.volume_eq_prod, lintegral_prod _ hm_mom.aemeasurable]
            _ = ENNReal.ofReal ((Λ / δ) * η *
                  ∫ p : E × E, (1 + ‖p.2‖ ^ 2) * W.S.f n t p.1 p.2) := by
                rw [← ofReal_integral_eq_lintegral_ofReal (W.S.integrable_vel_moment n ht.1.le)
                  (Eventually.of_forall fun p ↦ mul_nonneg (by positivity)
                    (W.S.nonneg n ht.1.le p.1 p.2)),
                  ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hη_nn)]
            _ ≤ ENNReal.ofReal ((Λ / δ) * η * W.S.C₀) :=
                ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                  (W.S.integral_vel_moment_le n ht.1.le) (mul_nonneg (by positivity) hη_nn))
      _ = ENNReal.ofReal ((Λ / δ) * R * W.S.C₀ * η) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity) hη_nn) W.S.hC₀)]
          congr 1; ring
  have hT2_le : (∫⁻ q in A, T2 q) ≤ ENNReal.ofReal ((Λ / δ) * R * W.S.C₀ * η) := by
    have hm_hi_z : Measurable (fun z : E ↦
        ∫⁻ ω, ENNReal.ofReal (B_hi z ω) ∂sphereSurfaceMeasure d) :=
      Measurable.lintegral_prod_right' (ENNReal.continuous_ofReal.measurable.comp
        (Measurable.ite (measurableSet_lt measurable_const hB.measurable)
          hB.measurable measurable_const))
    have hhi_ball_le : (∫⁻ z in Metric.closedBall (0 : E) (R + RStar),
        ∫⁻ ω, ENNReal.ofReal (B_hi z ω) ∂sphereSurfaceMeasure d) ≤ ENNReal.ofReal η := by
      have hcongr_z : ∀ᵐ z : E ∂volume.restrict (Metric.closedBall (0 : E) (R + RStar)),
          (∫⁻ ω, ENNReal.ofReal (B_hi z ω) ∂sphereSurfaceMeasure d) =
            ENNReal.ofReal (∫ ω, B_hi z ω ∂sphereSurfaceMeasure d) :=
        (ae_restrict_of_ae hB.ae_integrable).mono fun z hBi ↦ by
          have hmω : Measurable (fun ω : E ↦ B_hi z ω) :=
            Measurable.ite (measurableSet_lt measurable_const
              (hB.measurable.comp (measurable_const.prodMk measurable_id)))
              (hB.measurable.comp (measurable_const.prodMk measurable_id)) measurable_const
          have hhi_i : Integrable (fun ω : E ↦ B_hi z ω) (sphereSurfaceMeasure d) :=
            hBi.mono' hmω.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
              dsimp only [B_hi]; split_ifs
              · rw [Real.norm_of_nonneg (hB.nonneg z ω)]
              · rw [norm_zero]; exact hB.nonneg z ω)
          rw [ofReal_integral_eq_lintegral_ofReal hhi_i (Eventually.of_forall fun ω ↦ by
            dsimp only [B_hi]; split_ifs; · exact hB.nonneg z ω
            · exact le_rfl)]
      have hA_int : IntegrableOn (boltzmannAngularIntegral B)
          (Metric.closedBall (0 : E) (R + RStar)) volume :=
        hB.locallyIntegrable_angularIntegral.integrableOn_isCompact (isCompact_closedBall _ _)
      have hhi_outer : IntegrableOn (fun z : E ↦ ∫ ω, B_hi z ω ∂sphereSurfaceMeasure d)
          (Metric.closedBall (0 : E) (R + RStar)) volume := by
        have hm_o : Measurable (fun z : E ↦ ∫ ω, B_hi z ω ∂sphereSurfaceMeasure d) :=
          (Measurable.ite (measurableSet_lt measurable_const hB.measurable)
            hB.measurable measurable_const).stronglyMeasurable.integral_prod_right.measurable
        refine hA_int.mono' hm_o.aestronglyMeasurable
          ((ae_restrict_of_ae hB.ae_integrable).mono fun z hBi ↦ ?_)
        have hmω : Measurable (fun ω : E ↦ B_hi z ω) :=
          Measurable.ite (measurableSet_lt measurable_const
            (hB.measurable.comp (measurable_const.prodMk measurable_id)))
            (hB.measurable.comp (measurable_const.prodMk measurable_id)) measurable_const
        have hhi_i : Integrable (fun ω : E ↦ B_hi z ω) (sphereSurfaceMeasure d) :=
          hBi.mono' hmω.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
            dsimp only [B_hi]; split_ifs
            · rw [Real.norm_of_nonneg (hB.nonneg z ω)]
            · rw [norm_zero]; exact hB.nonneg z ω)
        rw [Real.norm_of_nonneg (integral_nonneg fun ω ↦ by
          dsimp only [B_hi]; split_ifs; · exact hB.nonneg z ω
          · exact le_rfl), boltzmannAngularIntegral_apply]
        exact integral_mono hhi_i hBi fun ω ↦ by
          dsimp only [B_hi]; split_ifs; · exact le_rfl
          · exact hB.nonneg z ω
      rw [lintegral_congr_ae hcongr_z, ← ofReal_integral_eq_lintegral_ofReal hhi_outer
        (Eventually.of_forall fun z ↦ integral_nonneg fun ω ↦ by
          dsimp only [B_hi]; split_ifs; · exact hB.nonneg z ω
          · exact le_rfl)]
      exact ENNReal.ofReal_le_ofReal htail_K
    calc (∫⁻ q in A, T2 q)
        ≤ ∫⁻ q in Set.Ioc 0 R ×ˢ (Set.univ ×ˢ B_R), T2 q := lintegral_mono_set hA_cyl
      _ = ∫⁻ t in Set.Ioc 0 R, ∫⁻ x : E, ∫⁻ v in B_R, T2 (t, (x, v)) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
            lintegral_prod _ hT2_meas.aemeasurable]
          refine lintegral_congr fun t ↦ ?_
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
          exact lintegral_prod _
            (hT2_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
      _ ≤ ∫⁻ _t in Set.Ioc 0 R, ENNReal.ofReal ((Λ / δ) * η * W.S.C₀) := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
          have hinner_tx : ∀ x : E, (∫⁻ v in B_R, T2 (t, (x, v))) ≤
              ENNReal.ofReal ((Λ / δ) * η) * ∫⁻ vStar : E, ENNReal.ofReal (W.S.f n t x vStar) :=
            fun x ↦ by
              have hm_vvs : Measurable (fun p : E × E ↦ ∫⁻ ω, ENNReal.ofReal
                  ((Λ / δ) * (B_hi (p.1 - p.2) ω * W.S.f n t x p.2)) ∂sphereSurfaceMeasure d) := by
                have hmB0 : Measurable (fun q : (E × E) × E ↦ B (q.1.1 - q.1.2) q.2) :=
                  hB.measurable.comp ((measurable_fst.comp measurable_fst |>.sub
                    (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
                have hmH0 : Measurable (fun q : (E × E) × E ↦ B_hi (q.1.1 - q.1.2) q.2) :=
                  Measurable.ite (measurableSet_lt measurable_const hmB0) hmB0 measurable_const
                have hmf0 : Measurable (fun q : (E × E) × E ↦ W.S.f n t x q.1.2) :=
                  (W.S.meas n).comp (measurable_const.prodMk
                    (measurable_const.prodMk (measurable_snd.comp measurable_fst)))
                exact Measurable.lintegral_prod_right' (ENNReal.continuous_ofReal.measurable.comp
                  (measurable_const.mul (hmH0.mul hmf0)))
              dsimp only [T2]
              rw [lintegral_lintegral_swap hm_vvs.aemeasurable]
              calc (∫⁻ vStar in B_RS, ∫⁻ v in B_R, ∫⁻ ω, ENNReal.ofReal
                      ((Λ / δ) * (B_hi (v - vStar) ω * W.S.f n t x vStar)) ∂sphereSurfaceMeasure d)
                  ≤ ∫⁻ vStar in B_RS, ENNReal.ofReal ((Λ / δ) * η) *
                      ENNReal.ofReal (W.S.f n t x vStar) := by
                    refine lintegral_mono_ae
                      ((ae_restrict_mem measurableSet_closedBall).mono fun vStar hvStar ↦ ?_)
                    have hvle : ‖vStar‖ ≤ RStar := by
                      simpa [B_RS, Metric.mem_closedBall, dist_zero_right] using hvStar
                    have hfn : 0 ≤ W.S.f n t x vStar := W.S.nonneg n ht.1.le x vStar
                    have hpull : ∀ v : E, (∫⁻ ω, ENNReal.ofReal ((Λ / δ) *
                        (B_hi (v - vStar) ω * W.S.f n t x vStar)) ∂sphereSurfaceMeasure d) =
                        ENNReal.ofReal ((Λ / δ) * W.S.f n t x vStar) *
                          ∫⁻ ω, ENNReal.ofReal (B_hi (v - vStar) ω) ∂sphereSurfaceMeasure d :=
                      fun v ↦ by
                        have hmω : Measurable (fun ω : E ↦
                            ENNReal.ofReal (B_hi (v - vStar) ω)) := by
                          have hmBω : Measurable (fun ω : E ↦ B (v - vStar) ω) :=
                            hB.measurable.comp (measurable_const.prodMk measurable_id)
                          exact ENNReal.continuous_ofReal.measurable.comp
                            (Measurable.ite (measurableSet_lt measurable_const hmBω)
                              hmBω measurable_const)
                        have hrew : (fun ω : E ↦ ENNReal.ofReal ((Λ / δ) *
                            (B_hi (v - vStar) ω * W.S.f n t x vStar))) =
                            fun ω ↦ ENNReal.ofReal ((Λ / δ) * W.S.f n t x vStar) *
                              ENNReal.ofReal (B_hi (v - vStar) ω) := funext fun ω ↦ by
                          rw [show (Λ / δ) * (B_hi (v - vStar) ω * W.S.f n t x vStar) =
                              ((Λ / δ) * W.S.f n t x vStar) * B_hi (v - vStar) ω by ring,
                            ENNReal.ofReal_mul (mul_nonneg (by positivity) hfn)]
                        rw [hrew, lintegral_const_mul _ hmω]
                    simp_rw [hpull]
                    have hm_hiv : Measurable (fun v : E ↦ ∫⁻ ω, ENNReal.ofReal (B_hi (v - vStar) ω)
                        ∂sphereSurfaceMeasure d) :=
                      hm_hi_z.comp (measurable_id.sub measurable_const)
                    rw [lintegral_const_mul _ hm_hiv]
                    calc ENNReal.ofReal ((Λ / δ) * W.S.f n t x vStar) *
                            (∫⁻ v in B_R, ∫⁻ ω, ENNReal.ofReal (B_hi (v - vStar) ω)
                              ∂sphereSurfaceMeasure d)
                        ≤ ENNReal.ofReal ((Λ / δ) * W.S.f n t x vStar) *
                            (∫⁻ z in Metric.closedBall (0 : E) (R + RStar),
                              ∫⁻ ω, ENNReal.ofReal (B_hi z ω) ∂sphereSurfaceMeasure d) :=
                          mul_le_mul' le_rfl (lintegral_closedBall_sub_le
                            (F := fun z : E ↦ ∫⁻ ω, ENNReal.ofReal (B_hi z ω)
                              ∂sphereSurfaceMeasure d) hvle)
                      _ ≤ ENNReal.ofReal ((Λ / δ) * W.S.f n t x vStar) * ENNReal.ofReal η :=
                          mul_le_mul' le_rfl hhi_ball_le
                      _ = ENNReal.ofReal ((Λ / δ) * η) * ENNReal.ofReal (W.S.f n t x vStar) := by
                          rw [ENNReal.ofReal_mul (by positivity),
                            ENNReal.ofReal_mul (by positivity)]
                          ring
                _ ≤ ∫⁻ vStar : E, ENNReal.ofReal ((Λ / δ) * η) *
                      ENNReal.ofReal (W.S.f n t x vStar) := setLIntegral_le_lintegral _ _
                _ = ENNReal.ofReal ((Λ / δ) * η) *
                      ∫⁻ vStar : E, ENNReal.ofReal (W.S.f n t x vStar) := by
                    rw [lintegral_const_mul]
                    exact ENNReal.continuous_ofReal.measurable.comp ((W.S.meas n).comp
                      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
          calc (∫⁻ x : E, ∫⁻ v in B_R, T2 (t, (x, v)))
              ≤ ∫⁻ x : E, ENNReal.ofReal ((Λ / δ) * η) *
                  ∫⁻ vStar : E, ENNReal.ofReal (W.S.f n t x vStar) := lintegral_mono hinner_tx
            _ = ENNReal.ofReal ((Λ / δ) * η) *
                  ∫⁻ p : E × E, ENNReal.ofReal (W.S.f n t p.1 p.2) := by
                have hm_f : Measurable (fun p : E × E ↦ ENNReal.ofReal (W.S.f n t p.1 p.2)) :=
                  ENNReal.continuous_ofReal.measurable.comp
                    ((W.S.meas n).comp (measurable_const.prodMk measurable_id))
                rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' hm_f),
                  Measure.volume_eq_prod, lintegral_prod _ hm_f.aemeasurable]
            _ = ENNReal.ofReal ((Λ / δ) * η * ∫ p : E × E, W.S.f n t p.1 p.2) := by
                rw [← ofReal_integral_eq_lintegral_ofReal (W.S.integrable_slice n ht.1.le)
                  (Eventually.of_forall fun p ↦ W.S.nonneg n ht.1.le p.1 p.2),
                  ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hη_nn)]
            _ ≤ ENNReal.ofReal ((Λ / δ) * η * W.S.C₀) :=
                ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                  (W.S.integral_slice_le n ht.1.le) (mul_nonneg (by positivity) hη_nn))
      _ = ENNReal.ofReal ((Λ / δ) * R * W.S.C₀ * η) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity) hη_nn) W.S.hC₀)]
          congr 1; ring
  have hT3_le : (∫⁻ q in A, T3 q) ≤ ENNReal.ofReal (4 * (Real.log Λ)⁻¹ * W.S.cD) :=
    lintegral_dampedDissip_le hB W hR (inv_nonneg.mpr hlogΛ.le) n hA_slab
  have h12_nn : 0 ≤ (Λ / δ) * R * W.S.C₀ * η :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hR.le) W.S.hC₀) hη_nn
  have hm01 : Measurable (fun q ↦ T0 q + T1 q) := hT0_meas.add hT1_meas
  have hm012 : Measurable (fun q ↦ T0 q + T1 q + T2 q) := hm01.add hT2_meas
  calc (∫⁻ q in A, ENNReal.ofReal (dampedCollisionGainOp B k (W.S.f n q.1 q.2.1) q.2.2 /
          (1 + δ * W.S.f n q.1 q.2.1 q.2.2)))
      ≤ ∫⁻ q in A, (T0 q + T1 q + T2 q + T3 q) :=
        lintegral_mono_ae ((ae_restrict_mem hA_meas).mono hpt)
    _ = ((∫⁻ q in A, T0 q) + ∫⁻ q in A, T1 q) + (∫⁻ q in A, T2 q) + ∫⁻ q in A, T3 q := by
        rw [lintegral_add_left hm012, lintegral_add_left hm01, lintegral_add_left hT0_meas]
    _ ≤ (ENNReal.ofReal (∫ r, (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
          W.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) * ψ r ∂μBox) +
          ENNReal.ofReal ((Λ / δ) * R * W.S.C₀ * η)) +
          ENNReal.ofReal ((Λ / δ) * R * W.S.C₀ * η) +
          ENNReal.ofReal (4 * (Real.log Λ)⁻¹ * W.S.cD) := by
        rw [hT0_eq]; exact add_le_add (add_le_add (add_le_add le_rfl hT1_le) hT2_le) hT3_le
    _ = ENNReal.ofReal ((∫ r, (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
          W.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) * ψ r ∂μBox) +
          2 * (Λ / δ) * R * W.S.C₀ * η + 4 * (Real.log Λ)⁻¹ * W.S.cD) := by
        rw [← ENNReal.ofReal_add hMain_nn h12_nn,
          ← ENNReal.ofReal_add (add_nonneg hMain_nn h12_nn) h12_nn,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg hMain_nn h12_nn) h12_nn)
            (mul_nonneg (by positivity) W.S.hcD)]
        congr 1; ring

/-- **Key Gain Upper Bound**: for any weak $L^1$ Boltzmann limit `W : WeakBoltzmannLimit B f₀`
in dimension $d \ge 1$ and any $\delta > 0$, any jointly measurable weak $L^1$ limit
$\overline{Q}_\delta^+$ of $\widetilde{Q}_{m_n}^+(f_n) / (1 + \delta f_n)$ on every exhausting
spacetime box `subsolBox d m` satisfies
$\overline{Q}_\delta^+ \le Q^+(f_{\mathrm{st}}, f_{\mathrm{st}})$ almost everywhere on
$(0, \infty) \times \mathbb{R}^{2d}$. -/
theorem weakBoltzmannLimit_gainWeakLimit_le {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {δ : ℝ} (hδ : 0 < δ)
    {Qbar : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hQbar_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      Qbar q.1 q.2.1 q.2.2))
    (hQbar_weak : ∀ m : ℕ,
      TendstoWeakL1 (volume.restrict (subsolBox d m))
        (fun n q ↦ dampedCollisionGainOp B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2 /
          (1 + δ * W.S.f n q.1 q.2.1 q.2.2))
        (fun q ↦ Qbar q.1 q.2.1 q.2.2)) :
    ∀ᵐ q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
      Qbar q.1 q.2.1 q.2.2 ≤ boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hgain_ae_int := (weakBoltzmannLimit_gain_loss_local_integrable hd hB W).1
  refine ae_Ioi_univ_of_subsolBox fun m ↦ ?_
  let R : ℝ := (m : ℝ) + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  let B_R : Set E := Metric.closedBall 0 R
  let ZBox : Set (ℝ × E) := Set.Ioc (0 : ℝ) R ×ˢ B_R
  have hZBox_meas : MeasurableSet ZBox := measurableSet_Ioc.prod measurableSet_closedBall
  -- Subsequence where spatial density `ρ_n → ρ` a.e. on `ZBox`
  have hρ_L1 := weakBoltzmannLimit_tendsto_L1_spatialDensity hd hB W hR hR
  let ρ_n : ℕ → ℝ × E → ℝ := fun n z ↦ ∫ v : E, W.S.f n z.1 z.2 v
  let ρ : ℝ × E → ℝ := fun z ↦ ∫ v : E, W.fSt z.1 z.2 v
  have hρn_m : ∀ n, Measurable (ρ_n n) := fun n ↦ by
    have hm : Measurable (fun p : (ℝ × E) × E ↦ W.S.f n p.1.1 p.1.2 p.2) :=
      (W.S.meas n).comp MeasurableEquiv.prodAssoc.measurable
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hρ_m : Measurable ρ := by
    have hm : Measurable (fun p : (ℝ × E) × E ↦ W.fSt p.1.1 p.1.2 p.2) :=
      W.fSt_meas.comp MeasurableEquiv.prodAssoc.measurable
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hρ_inm : TendstoInMeasure (volume.restrict ZBox) ρ_n atTop ρ := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
    have hrew : (fun n ↦ eLpNorm (ρ_n n - ρ) 1 (volume.restrict ZBox)) =
        fun n ↦ ENNReal.ofReal (∫ z in ZBox, |ρ_n n z - ρ z|) := funext fun n ↦ by
      rw [eLpNorm_one_eq_lintegral_eNorm]
      · have hslab_to_ZBox : ∀ F : ℝ → E → E → ℝ,
            Integrable (fun q : ℝ × (E × E) ↦ F q.1 q.2.1 q.2.2)
              (volume.restrict (Set.Ioc (0 : ℝ) R ×ˢ (Set.univ : Set (E × E)))) →
            Integrable (fun q : (ℝ × E) × E ↦ F q.1.1 q.1.2 q.2)
              ((volume.restrict ZBox).prod volume) := fun F hi ↦ by
          have hsub : ZBox ×ˢ (Set.univ : Set E) ⊆
              (Set.Ioc (0 : ℝ) R ×ˢ Set.univ) ×ˢ (Set.univ : Set E) :=
            Set.prod_mono (Set.prod_mono Subset.rfl (Set.subset_univ _)) Subset.rfl
          have hmp := measurePreserving_prodAssoc (volume : Measure ℝ)
            (volume : Measure E) (volume : Measure E)
          have hpre : MeasurableEquiv.prodAssoc ⁻¹'
              (Set.Ioc (0 : ℝ) R ×ˢ (Set.univ : Set (E × E))) =
              (Set.Ioc (0 : ℝ) R ×ˢ (Set.univ : Set E)) ×ˢ (Set.univ : Set E) := by
            ext ⟨⟨t, x⟩, v⟩
            change (t, (x, v)) ∈ Set.Ioc (0 : ℝ) R ×ˢ (Set.univ : Set (E × E)) ↔
              ((t, x), v) ∈ (Set.Ioc (0 : ℝ) R ×ˢ (Set.univ : Set E)) ×ˢ (Set.univ : Set E)
            simp
          have hres := hmp.restrict_preimage_emb MeasurableEquiv.prodAssoc.measurableEmbedding
            (Set.Ioc (0 : ℝ) R ×ˢ (Set.univ : Set (E × E)))
          rw [hpre] at hres
          have hi' : IntegrableOn (fun q : (ℝ × E) × E ↦ F q.1.1 q.1.2 q.2)
              ((Set.Ioc (0 : ℝ) R ×ˢ (Set.univ : Set E)) ×ˢ (Set.univ : Set E))
              ((volume.prod volume).prod volume) :=
            (hres.integrable_comp_emb (g := fun q : ℝ × (E × E) ↦ F q.1 q.2.1 q.2.2)
              MeasurableEquiv.prodAssoc.measurableEmbedding).mpr
              (by simpa [Measure.volume_eq_prod] using hi)
          have hi'' : Integrable (fun q : (ℝ × E) × E ↦ F q.1.1 q.1.2 q.2)
              (((volume.prod volume).prod volume).restrict (ZBox ×ˢ (Set.univ : Set E))) :=
            hi'.mono_set hsub
          rwa [← Measure.prod_restrict, Measure.restrict_univ,
            ← Measure.volume_eq_prod ℝ E] at hi''
        have hdiff_int : IntegrableOn (fun z : ℝ × E ↦ |ρ_n n z - ρ z|) ZBox volume :=
          ((hslab_to_ZBox (W.S.f n) ((W.weak_spacetime R hR).1 n)).integral_prod_left.sub
            (hslab_to_ZBox W.fSt (W.weak_spacetime R hR).2.1).integral_prod_left).abs
        rw [ofReal_integral_eq_lintegral_ofReal hdiff_int
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]
        refine lintegral_congr fun z ↦ ?_
        rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
      · exact ((hρn_m n).sub hρ_m).aestronglyMeasurable
    rw [hrew, ← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hρ_L1
  obtain ⟨φ, hφ_mono, hρ_ae⟩ := hρ_inm.exists_seq_tendsto_ae
  let W₁ := W.subseq hφ_mono
  -- Good sets `E_good M N ⊆ ZBox`
  let E_good : ℕ → ℕ → Set (ℝ × E) := fun M N ↦
    {z ∈ ZBox | ρ z ≤ (M : ℝ) ∧ ∀ k ≥ N, ρ_n (φ k) z ≤ (M : ℝ) + 1}
  have hE_meas : ∀ M N, MeasurableSet (E_good M N) := fun M N ↦ by
    have hrew1 : E_good M N = ZBox ∩ ({z : ℝ × E | ρ z ≤ (M : ℝ)} ∩
        ⋂ k : ℕ, ⋂ _ : k ≥ N, {z : ℝ × E | ρ_n (φ k) z ≤ (M : ℝ) + 1}) := by
      ext z
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, mem_iInter.mpr fun k ↦ mem_iInter.mpr fun hk ↦ h3 k hk⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun k hk ↦ (mem_iInter.mp (mem_iInter.mp h3 k) hk)⟩⟩
    rw [hrew1]
    exact hZBox_meas.inter ((measurableSet_le hρ_m measurable_const).inter
      (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le (hρn_m (φ k)) measurable_const))
  -- Stratify also by `Λ₀ : ℕ` so `boltzmannGainOp B W.fSt` is bounded on `S_good M N Λ₀`
  let S_good : ℕ → ℕ → ℕ → Set (ℝ × (E × E)) := fun M N Λ₀ ↦
    {q ∈ subsolBox d m | (q.1, q.2.1) ∈ E_good M N ∧
      boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2 ≤ (Λ₀ : ℝ)}
  have hG_meas : Measurable (fun q : ℝ × (E × E) ↦ boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2) :=
    (measurable_boltzmannGainOp_param hB.measurable W.fSt_meas).1
  have hS_meas : ∀ M N Λ₀, MeasurableSet (S_good M N Λ₀) := fun M N Λ₀ ↦
    (subsolBox_measurableSet d m).inter
      (((hE_meas M N).preimage (by fun_prop : Continuous fun q : ℝ × (E × E) ↦
        (q.1, q.2.1)).measurable).inter (measurableSet_le hG_meas measurable_const))
  -- Almost every `q ∈ subsolBox d m` lies in `⋃ M N Λ₀, S_good M N Λ₀`
  have hcover : ∀ᵐ q : ℝ × (E × E) ∂volume.restrict (subsolBox d m),
      ∃ M N Λ₀ : ℕ, q ∈ S_good M N Λ₀ := by
    have hZ_ae : ∀ᵐ z : ℝ × E ∂volume.restrict ZBox, ∃ M N : ℕ, z ∈ E_good M N := by
      filter_upwards [ae_restrict_mem hZBox_meas, hρ_ae] with z hz hlim
      obtain ⟨M, hM⟩ := exists_nat_ge (ρ z)
      have hlt : ρ z < (M : ℝ) + 1 := by linarith
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hlt))
      exact ⟨M, N, hz, hM, fun k hk ↦ (hN k hk).le⟩
    have hq_E : ∀ᵐ q : ℝ × (E × E) ∂volume.restrict (subsolBox d m),
        ∃ M N : ℕ, (q.1, q.2.1) ∈ E_good M N := by
      have hmp := measurePreserving_prodAssoc (volume : Measure ℝ)
        (volume : Measure E) (volume : Measure E)
      have hpre : MeasurableEquiv.prodAssoc ⁻¹' (subsolBox d m) = ZBox ×ˢ B_R := by
        ext ⟨⟨t, x⟩, v⟩
        exact ⟨fun ⟨ht, hx, hv⟩ ↦ ⟨⟨ht, hx⟩, hv⟩, fun ⟨⟨ht, hx⟩, hv⟩ ↦ ⟨ht, hx, hv⟩⟩
      have hres := hmp.restrict_preimage_emb MeasurableEquiv.prodAssoc.measurableEmbedding
        (subsolBox d m)
      rw [hpre] at hres
      have hprod_ae : ∀ᵐ p : (ℝ × E) × E ∂(volume.restrict ZBox).prod (volume.restrict B_R),
          ∃ M N : ℕ, p.1 ∈ E_good M N := Measure.quasiMeasurePreserving_fst.ae hZ_ae
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod_ae
      have hres_symm : MeasurePreserving MeasurableEquiv.prodAssoc.symm
          (volume.restrict (subsolBox d m))
          (((volume : Measure (ℝ × E)).prod volume).restrict (ZBox ×ˢ B_R)) := by
        have hvol : (volume : Measure (ℝ × (E × E))) = volume.prod (volume.prod volume) := by
          rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
        have hvol2 : (volume : Measure (ℝ × E)) = volume.prod volume := Measure.volume_eq_prod ℝ E
        rw [hvol, hvol2]
        exact hres.symm
      exact hres_symm.quasiMeasurePreserving.ae hprod_ae
    filter_upwards [ae_restrict_mem (subsolBox_measurableSet d m), hq_E] with q hq ⟨M, N, hMN⟩
    obtain ⟨Λ₀, hΛ₀⟩ := exists_nat_ge (boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2)
    exact ⟨M, N, Λ₀, hq, hMN, hΛ₀⟩
  have hgain_nn_pt : ∀ q : ℝ × (E × E), 0 ≤ boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2 := fun q ↦ by
    rw [boltzmannGainOp_apply]
    exact integral_nonneg fun vStar ↦ integral_nonneg fun ω ↦
      mul_nonneg (mul_nonneg (hB.nonneg _ _) (W.fSt_nn _ _ _)) (W.fSt_nn _ _ _)
  -- For fixed `M, N, Λ₀`, prove `Qbar ≤ᵐ boltzmannGainOp B W.fSt` on `S_good M N Λ₀`
  have hpiece : ∀ M N Λ₀ : ℕ,
      ∀ᵐ q : ℝ × (E × E) ∂volume.restrict (S_good M N Λ₀),
        Qbar q.1 q.2.1 q.2.2 ≤ boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2 := fun M N Λ₀ ↦ by
    have hS_sub : S_good M N Λ₀ ⊆ subsolBox d m := fun _ hq ↦ hq.1
    have hS_fin : volume (S_good M N Λ₀) < ⊤ :=
      (measure_mono hS_sub).trans_lt (subsolBox_measure_lt_top d m)
    have hQbar_S : IntegrableOn (fun q : ℝ × (E × E) ↦ Qbar q.1 q.2.1 q.2.2)
        (S_good M N Λ₀) volume :=
      (hQbar_weak m).2.1.mono_measure (Measure.restrict_mono hS_sub le_rfl)
    have hG_S : IntegrableOn (fun q : ℝ × (E × E) ↦ boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2)
        (S_good M N Λ₀) volume :=
      (integrableOn_const (C := (Λ₀ : ℝ)) hS_fin.ne).mono' hG_meas.aestronglyMeasurable
        ((ae_restrict_mem (hS_meas M N Λ₀)).mono fun q hq ↦ by
          rw [Real.norm_of_nonneg (hgain_nn_pt q)]
          exact hq.2.2)
    have hset_le : ∀ A : Set (ℝ × (E × E)), MeasurableSet A → A ⊆ S_good M N Λ₀ →
        (∫ q in A, Qbar q.1 q.2.1 q.2.2) ≤
          ∫ q in A, boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2 := fun A hA_meas hA_subS ↦ by
      suffices hε : ∀ ε : ℝ, 0 < ε →
          (∫ q in A, Qbar q.1 q.2.1 q.2.2) ≤
            (∫ q in A, boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2) + ε by
        by_contra hgt
        push Not at hgt
        linarith [hε (((∫ q in A, Qbar q.1 q.2.1 q.2.2) -
          ∫ q in A, boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2) / 2) (by linarith)]
      intro ε hε
      let W₂ := W₁.subseq (fun a b hab ↦ Nat.add_lt_add_right hab N)
      have hW₂_Q : TendstoWeakL1 (volume.restrict (subsolBox d m))
          (fun n q ↦ dampedCollisionGainOp B (W₂.S.idx n) (W₂.S.f n q.1 q.2.1) q.2.2 /
            (1 + δ * W₂.S.f n q.1 q.2.1 q.2.2))
          (fun q ↦ Qbar q.1 q.2.1 q.2.2) :=
        (hQbar_weak m).comp_strictMono (hφ_mono.comp (fun _ _ hab ↦ Nat.add_lt_add_right hab N))
      let Λ : ℝ := max 2 (Real.exp (16 * (W.S.cD + 1) / ε))
      have hΛ_gt1 : 1 < Λ := lt_of_lt_of_le one_lt_two (le_max_left _ _)
      have hlogΛ : 0 < Real.log Λ := Real.log_pos hΛ_gt1
      have hΛ_diss : 4 * (Real.log Λ)⁻¹ * W.S.cD ≤ ε / 4 := by
        have h1 : 16 * (W.S.cD + 1) / ε ≤ Real.log Λ := by
          rw [← Real.log_exp (16 * (W.S.cD + 1) / ε)]
          exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
        have h2 : 16 * (W.S.cD + 1) ≤ Real.log Λ * ε := (div_le_iff₀ hε).mp h1
        rw [show 4 * (Real.log Λ)⁻¹ * W.S.cD = (4 * W.S.cD) / Real.log Λ by ring,
          div_le_iff₀ hlogΛ]
        nlinarith [W.S.hcD]
      let η : ℝ := ε / (8 * (Λ / δ) * R * (W.S.C₀ + 1))
      have hη_pos : 0 < η := by
        have hC1 : 0 < W.S.C₀ + 1 := by linarith [W.S.hC₀]
        dsimp only [η]; positivity
      have hη_mul : 2 * (Λ / δ) * R * W.S.C₀ * η ≤ ε / 4 := by
        have hC1 : 0 < W.S.C₀ + 1 := by linarith [W.S.hC₀]
        have hden : 0 < 8 * (Λ / δ) * R * (W.S.C₀ + 1) := by positivity
        dsimp only [η]
        rw [show 2 * (Λ / δ) * R * W.S.C₀ * (ε / (8 * (Λ / δ) * R * (W.S.C₀ + 1))) =
            (2 * (Λ / δ) * R * W.S.C₀ * ε) / (8 * (Λ / δ) * R * (W.S.C₀ + 1)) by ring,
          div_le_iff₀ hden]
        have hpos : 0 < (Λ / δ) * R := by positivity
        nlinarith [W.S.hC₀]
      obtain ⟨R₀, _, hR₀⟩ := boltzmann_angular_cobounded_ball hB hR hη_pos
      let RStar : ℝ := max 1 R₀
      have hRS_pos : 0 < RStar := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have htail_v : ∀ vStar : E, RStar < ‖vStar‖ →
          (∫ v in B_R, boltzmannAngularIntegral B (v - vStar)) ≤ η * (1 + ‖vStar‖ ^ 2) :=
        fun vStar hv ↦ hR₀ vStar (lt_of_le_of_lt (le_max_right _ _) hv)
      obtain ⟨K_nat, hK_nat⟩ := eventually_atTop.mp
        ((tendsto_integral_angular_high_tail hB (R + RStar)).eventually (Iio_mem_nhds hη_pos))
      have htail_K : (∫ z in Metric.closedBall (0 : E) (R + RStar),
          ∫ ω, (if (K_nat : ℝ) < B z ω then B z ω else 0) ∂sphereSurfaceMeasure d) ≤ η :=
        (hK_nat K_nat le_rfl).le
      -- Weak $L^1$ convergence of post-collisional tensor products on `μBox`
      have htensor := weakBoltzmannLimit_goodSet_tensor_weakL1 hd hB W₂ hR hR
        (M := (M : ℝ) + 1) (R := R + RStar) (by positivity) (by positivity)
        (E_M := E_good M N) (hE_meas M N) (fun _ hz ↦ hz.1)
        (fun n z hz ↦ hz.2.2 (n + N) (Nat.le_add_left N n))
        (fun z hz ↦ by
          have h1 : (∫ v : E, W.fSt z.1 z.2 v) ≤ (M : ℝ) := hz.2.1
          change (∫ v : E, W.fSt z.1 z.2 v) ≤ (M : ℝ) + 1
          linarith)
      let Ω : Set (E × E) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ (R + RStar) ^ 2}
      let μBox : Measure (((ℝ × E) × (E × E)) × E) :=
        ((volume.restrict (E_good M N)).prod ((volume.prod volume).restrict Ω)).prod
          (sphereSurfaceMeasure d)
      have hμBox_pos : ∀ᵐ r ∂μBox, 0 ≤ r.1.1.1 := by
        have h1 : ∀ᵐ z : ℝ × E ∂volume.restrict (E_good M N), 0 ≤ z.1 :=
          (ae_restrict_mem (hE_meas M N)).mono fun z hz ↦ hz.1.1.1.le
        exact Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae h1)
      have hpost_n_int : ∀ n, Integrable (fun r : (((ℝ × E) × (E × E)) × E) ↦
          W₂.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
            W₂.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) μBox := fun n ↦
        (htensor.2.1 n).congr (hμBox_pos.mono fun r hr ↦ by simp only [hr, ↓reduceIte])
      let ψ := truncGainTest B A RStar K_nat
      have hψ_meas : Measurable ψ := measurable_truncGainTest hB hA_meas RStar K_nat
      have hψ_bdd : ∃ C : ℝ, ∀ᵐ r ∂μBox, |ψ r| ≤ C :=
        ⟨(K_nat : ℝ), Eventually.of_forall fun r ↦ by
          dsimp only [ψ, truncGainTest]
          by_cases h : r ∈ {r : (((ℝ × E) × (E × E)) × E) |
              (r.1.1.1, (r.1.1.2, r.1.2.1)) ∈ A ∧ ‖r.1.2.2‖ ≤ RStar ∧
              B (r.1.2.1 - r.1.2.2) r.2 ≤ (K_nat : ℝ)}
          · rw [indicator_of_mem h, abs_of_nonneg (hB.nonneg _ _)]; exact h.2.2
          · rw [indicator_of_notMem h, abs_zero]; exact Nat.cast_nonneg K_nat⟩
      have hLHS_lim : Tendsto (fun n ↦ ∫ q in A,
          dampedCollisionGainOp B (W₂.S.idx n) (W₂.S.f n q.1 q.2.1) q.2.2 /
            (1 + δ * W₂.S.f n q.1 q.2.1 q.2.2)) atTop (𝓝 (∫ q in A, Qbar q.1 q.2.1 q.2.2)) := by
        have h0 := hW₂_Q.tendsto_setIntegral hA_meas
        rwa [Measure.restrict_restrict_of_subset (hA_subS.trans hS_sub)] at h0
      have hRHS_lim : Tendsto (fun n ↦
          ∫ r, (W₂.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
            W₂.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) * ψ r ∂μBox)
          atTop (𝓝 (∫ r, (W.fSt r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
            W.fSt r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) * ψ r ∂μBox)) := by
        have h0 := htensor.2.tendsto_integral_mul hψ_meas.aestronglyMeasurable hψ_bdd
        refine h0.congr fun n ↦ integral_congr_ae (hμBox_pos.mono fun r hr ↦ by
          simp only [hr, ↓reduceIte])
      have hstep_n : ∀ n,
          (∫ q in A, dampedCollisionGainOp B (W₂.S.idx n) (W₂.S.f n q.1 q.2.1) q.2.2 /
            (1 + δ * W₂.S.f n q.1 q.2.1 q.2.2)) ≤
          (∫ r, (W₂.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
            W₂.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) * ψ r ∂μBox) +
          (2 * (Λ / δ) * R * W.S.C₀ * η + 4 * (Real.log Λ)⁻¹ * W.S.cD) := fun n ↦ by
        have hsp := setIntegral_dampedGainDiv_split_le hB W₂ m K_nat n hRS_pos hΛ_gt1 hδ
          hη_pos.le (hE_meas M N) hA_meas (hA_subS.trans hS_sub) (fun q hq ↦ (hA_subS hq).2.1)
          htail_v htail_K (hpost_n_int n)
        change _ ≤ _ + 2 * (Λ / δ) * R * W.S.C₀ * η + 4 * (Real.log Λ)⁻¹ * W.S.cD at hsp
        linarith
      have hlim_le : (∫ q in A, Qbar q.1 q.2.1 q.2.2) ≤
          (∫ r, (W.fSt r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
            W.fSt r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) * ψ r ∂μBox) +
          (2 * (Λ / δ) * R * W.S.C₀ * η + 4 * (Real.log Λ)⁻¹ * W.S.cD) :=
        le_of_tendsto_of_tendsto hLHS_lim (hRHS_lim.add_const _) (Eventually.of_forall hstep_n)
      have hmain_le_gain :
          (∫ r, (W.fSt r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
            W.fSt r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) * ψ r ∂μBox) ≤
          ∫ q in A, boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2 := by
        have hgain_nn_A : 0 ≤ ∫ q in A, boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2 :=
          setIntegral_nonneg hA_meas fun q _ ↦ hgain_nn_pt q
        rw [← ENNReal.ofReal_le_ofReal_iff hgain_nn_A,
          ← lintegral_truncGain_eq_ofReal_muBox hB m K_nat hRS_pos (hE_meas M N) hA_meas
            (hA_subS.trans hS_sub) (fun q hq ↦ (hA_subS hq).2.1) W.fSt_meas
            (fun t x v _ ↦ W.fSt_nn t x v) htensor.2.2.1,
          ofReal_integral_eq_lintegral_ofReal (hG_S.mono_set hA_subS)
            (Eventually.of_forall hgain_nn_pt)]
        have hA_Ioi : A ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E)) := fun q hq ↦
          ⟨(hA_subS hq).1.1.1, trivial⟩
        have hae_A : ∀ᵐ q : ℝ × (E × E) ∂volume.restrict A,
            Integrable (boltzmannGainInnerIntegrand B (W.fSt q.1 q.2.1) q.2.2)
              (volume.prod (sphereSurfaceMeasure d)) :=
          ae_restrict_of_ae_restrict_of_subset hA_Ioi hgain_ae_int
        refine lintegral_mono_ae (hae_A.mono fun q hqi ↦ ?_)
        calc (∫⁻ vStar in Metric.closedBall (0 : E) RStar, ∫⁻ ω,
                ENNReal.ofReal ((if B (q.2.2 - vStar) ω ≤ (K_nat : ℝ)
                  then B (q.2.2 - vStar) ω else 0) *
                  (W.fSt q.1 q.2.1 (elasticPostVel q.2.2 vStar ω) *
                    W.fSt q.1 q.2.1 (elasticPostVelStar q.2.2 vStar ω))) ∂sphereSurfaceMeasure d)
            ≤ ∫⁻ vStar : E, ∫⁻ ω,
                ENNReal.ofReal (boltzmannGainInnerIntegrand B (W.fSt q.1 q.2.1) q.2.2 (vStar, ω))
                  ∂sphereSurfaceMeasure d := by
              refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun vStar ↦
                lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_)
              rw [boltzmannGainInnerIntegrand_apply]
              split_ifs
              · exact le_of_eq (mul_assoc _ _ _).symm
              · rw [zero_mul]
                exact mul_nonneg (mul_nonneg (hB.nonneg _ _) (W.fSt_nn q.1 q.2.1 _))
                  (W.fSt_nn q.1 q.2.1 _)
          _ = ENNReal.ofReal (boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2) := by
              have hnn_gi : ∀ p : E × E,
                  0 ≤ boltzmannGainInnerIntegrand B (W.fSt q.1 q.2.1) q.2.2 p := fun p ↦ by
                rw [boltzmannGainInnerIntegrand_apply]
                exact mul_nonneg (mul_nonneg (hB.nonneg _ _) (W.fSt_nn q.1 q.2.1 _))
                  (W.fSt_nn q.1 q.2.1 _)
              let Hq : E × E → ℝ := hqi.aestronglyMeasurable.mk _
              have hHq_m : Measurable Hq :=
                hqi.aestronglyMeasurable.stronglyMeasurable_mk.measurable
              have hHq_eq : boltzmannGainInnerIntegrand B (W.fSt q.1 q.2.1) q.2.2 =ᵐ[
                  volume.prod (sphereSurfaceMeasure d)] Hq := hqi.aestronglyMeasurable.ae_eq_mk
              have h1 : (∫⁻ vStar : E, ∫⁻ ω, ENNReal.ofReal
                    (boltzmannGainInnerIntegrand B (W.fSt q.1 q.2.1) q.2.2 (vStar, ω))
                      ∂sphereSurfaceMeasure d) =
                  ∫⁻ vStar : E, ∫⁻ ω, ENNReal.ofReal (Hq (vStar, ω)) ∂sphereSurfaceMeasure d :=
                lintegral_congr_ae ((Measure.ae_ae_of_ae_prod hHq_eq).mono fun vStar hv ↦
                  lintegral_congr_ae (hv.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]))
              rw [h1, ← lintegral_prod (fun p : E × E ↦ ENNReal.ofReal (Hq p))
                  (ENNReal.continuous_ofReal.measurable.comp hHq_m).aemeasurable]
              have h2 : (∫⁻ p, ENNReal.ofReal (Hq p) ∂volume.prod (sphereSurfaceMeasure d)) =
                  ∫⁻ p, ENNReal.ofReal (boltzmannGainInnerIntegrand B (W.fSt q.1 q.2.1) q.2.2 p)
                    ∂volume.prod (sphereSurfaceMeasure d) :=
                lintegral_congr_ae (hHq_eq.symm.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp])
              have h3 := ofReal_integral_eq_lintegral_ofReal hqi (Eventually.of_forall hnn_gi)
              rw [integral_prod _ hqi] at h3
              rw [h2, ← h3, boltzmannGainOp_apply]
              congr 1
      linarith
    -- Deduce `0 ≤ᵐ boltzmannGainOp - Qbar` on `S_good M N Λ₀` from all measurable subset integrals
    let μS := volume.restrict (S_good M N Λ₀)
    have hneg_null : μS {q | boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2 - Qbar q.1 q.2.1 q.2.2 < 0} =
        0 := by
      let U : Set (ℝ × (E × E)) :=
        {q | boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2 - Qbar q.1 q.2.1 q.2.2 < 0}
      have hU_m : MeasurableSet U := measurableSet_lt (hG_meas.sub hQbar_meas) measurable_const
      let A : Set (ℝ × (E × E)) := U ∩ S_good M N Λ₀
      have hA_m : MeasurableSet A := hU_m.inter (hS_meas M N Λ₀)
      have hA_sub : A ⊆ S_good M N Λ₀ := Set.inter_subset_right
      have h0_le : 0 ≤ ∫ q in A,
          (boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2 - Qbar q.1 q.2.1 q.2.2) := by
        rw [integral_sub (hG_S.mono_set hA_sub) (hQbar_S.mono_set hA_sub)]
        linarith [hset_le A hA_m hA_sub]
      have hneg_nn : 0 ≤ᵐ[volume.restrict A] fun q : ℝ × (E × E) ↦
          -(boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2 - Qbar q.1 q.2.1 q.2.2) :=
        (ae_restrict_mem hA_m).mono fun q hq ↦ neg_nonneg.mpr (le_of_lt hq.1)
      have hneg_zero : (∫ q in A,
          -(boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2 - Qbar q.1 q.2.1 q.2.2)) = 0 := by
        have h1 : (∫ q in A,
            -(boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2 - Qbar q.1 q.2.1 q.2.2)) ≤ 0 := by
          rw [integral_neg]; linarith
        exact le_antisymm h1 (integral_nonneg_of_ae hneg_nn)
      have hae0 : ∀ᵐ q ∂volume.restrict A,
          -(boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2 - Qbar q.1 q.2.1 q.2.2) = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hneg_nn
          ((hG_S.mono_set hA_sub).sub (hQbar_S.mono_set hA_sub)).neg).mp hneg_zero
      have hnull_A : volume A = 0 := by
        rw [ae_restrict_iff' hA_m, ae_iff] at hae0
        refine measure_mono_null (fun q hq ↦ ?_) hae0
        intro hmem
        have h0 := hmem hq
        have hlt : boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2 - Qbar q.1 q.2.1 q.2.2 < 0 := hq.1
        linarith
      dsimp only [μS]
      rw [Measure.restrict_apply hU_m]
      exact hnull_A
    rw [ae_iff]
    refine measure_mono_null (fun q hq ↦ ?_) hneg_null
    change boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2 - Qbar q.1 q.2.1 q.2.2 < 0
    linarith [not_le.mp hq]
  -- Combine countable union over `M, N, Λ₀`
  have hbad_null : ∀ M N Λ₀ : ℕ,
      volume {q | q ∈ S_good M N Λ₀ ∧
        ¬ (Qbar q.1 q.2.1 q.2.2 ≤ boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2)} = 0 := fun M N Λ₀ ↦ by
    have hp := hpiece M N Λ₀
    rw [ae_restrict_iff' (hS_meas M N Λ₀), ae_iff] at hp
    refine measure_mono_null ?_ hp
    intro q hq hmem
    exact hq.2 (hmem hq.1)
  have hcov_null : volume {q | q ∈ subsolBox d m ∧ ¬ (∃ M N Λ₀ : ℕ, q ∈ S_good M N Λ₀)} = 0 := by
    rw [ae_restrict_iff' (subsolBox_measurableSet d m), ae_iff] at hcover
    refine measure_mono_null ?_ hcover
    intro q hq hmem
    exact hq.2 (hmem hq.1)
  rw [ae_restrict_iff' (subsolBox_measurableSet d m), ae_iff]
  have hsub_all : {q | ¬ (q ∈ subsolBox d m →
      Qbar q.1 q.2.1 q.2.2 ≤ boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2)} ⊆
      {q | q ∈ subsolBox d m ∧ ¬ (∃ M N Λ₀ : ℕ, q ∈ S_good M N Λ₀)} ∪
        ⋃ M : ℕ, ⋃ N : ℕ, ⋃ Λ₀ : ℕ, {q | q ∈ S_good M N Λ₀ ∧
          ¬ (Qbar q.1 q.2.1 q.2.2 ≤ boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2)} := fun q hq ↦ by
    push Not at hq
    by_cases hex : ∃ M N Λ₀ : ℕ, q ∈ S_good M N Λ₀
    · obtain ⟨M, N, Λ₀, hqS⟩ := hex
      exact Or.inr (Set.mem_iUnion.mpr ⟨M, Set.mem_iUnion.mpr ⟨N,
        Set.mem_iUnion.mpr ⟨Λ₀, hqS, not_le.mpr hq.2⟩⟩⟩)
    · exact Or.inl ⟨hq.1, hex⟩
  exact measure_mono_null hsub_all (measure_union_null hcov_null
    (measure_iUnion_null fun M ↦ measure_iUnion_null fun N ↦
      measure_iUnion_null fun Λ₀ ↦ hbad_null M N Λ₀))

end GainWeakUpperBound

end MeasureTheory
