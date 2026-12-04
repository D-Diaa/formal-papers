module

public import PaperLib.Probability.VariationalSPDE.ItoEnergy
public import PaperLib.Probability.VariationalSPDE.Solution

import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Variational SPDE Energy Bounds, Two-Solution Stability, and the Sublinear Bridge

Under standard Lean axioms, a priori energy calculus, two-solution stability and uniqueness, and
the sublinear
dual-growth admissibility bridge for variational SPDEs on a Gelfand triple
$V \hookrightarrow H \hookrightarrow V^*$:

1. **Product-$L^p$, expected variational Itô identity, and Grönwall a priori energy bounds**:
   Fubini compatibility, product-$L^p$ / $L^2$ regularity, expected Itô squared-norm balance, and
   coercivity + Grönwall bounds in $L^2(\Omega; H)$ and $L^p([0, T] \times \Omega; V)$.
2. **Two-solution difference energy, $L^2(\Omega; H)$ stability, and pathwise uniqueness**:
   `HasVariationalDifferenceEnergy`, monotonicity + Grönwall continuous dependence,
   $P$-indistinguishability of $X$, $(\mathrm{d}t|_{[0, T]} \otimes P)$-a.e. uniqueness of $u$,
   zero-at-origin realization, positive/negative witnesses, and a non-injectivity counterexample.
3. **Sublinear dual-growth and signed-coefficient admissibility bridge**: Banach–Alaoglu
   demicontinuity of $A$, Hilbert–Schmidt to operator-norm continuity of $B$, Carathéodory
   progressive composition, and signed-shift reduction to `IsCoerciveMonotoneVariationalSPDE`.

## Main declarations

* `ProbabilityTheory.IsVariationalSPDESolution.ae_ae_eq_embed`,
  `ProbabilityTheory.IsVariationalSPDESolution.memLp_prod_u`,
  `ProbabilityTheory.IsVariationalSPDESolution.memLp_prod_X`,
  `ProbabilityTheory.IsVariationalSPDESolution.integral_norm_sq_eq`,
  `ProbabilityTheory.IsVariationalSPDESolution.integral_energy_le_gronwall`,
  `ProbabilityTheory.IsVariationalSPDESolution.integral_V_energy_le_gronwall`
* `ProbabilityTheory.HasVariationalDifferenceEnergy`,
  `ProbabilityTheory.hasVariationalDifferenceEnergy_def`,
  `ProbabilityTheory.hasVariationalDifferenceEnergy_iff`,
  `ProbabilityTheory.IsVariationalSPDESolution.continuous_dependence_norm_sq`,
  `ProbabilityTheory.IsVariationalSPDESolution.pathwise_unique_X`,
  `ProbabilityTheory.IsVariationalSPDESolution.ae_prod_unique_u`,
  `ProbabilityTheory.IsVariationalSPDESolution.hasVariationalDifferenceEnergy_zero_right`,
  `ProbabilityTheory.exists_hasVariationalDifferenceEnergy_nontrivial`,
  `ProbabilityTheory.not_hasVariationalDifferenceEnergy_zero_of_ne`,
  `ProbabilityTheory.exists_nonunique_u_of_not_injective_embed`
* `ProbabilityTheory.isCoerciveMonotoneVariationalSPDE_sublinear`
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology Interval

namespace ProbabilityTheory

/-! ### Integral Grönwall and Fubini energy helpers -/

section PrivateHelpers

private lemma le_mul_exp_of_le_add_mul_integral {T K α₀ : ℝ} {Φ : ℝ → ℝ}
    (hK : 0 ≤ K) (hΦ_cont : ContinuousOn Φ (Set.Icc 0 T))
    (hstep : ∀ τ ∈ Set.Icc 0 T, Φ τ ≤ α₀ + K * ∫ s in (0 : ℝ)..τ, Φ s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : Φ t ≤ α₀ * Real.exp (K * t) := by
  let Ψ : ℝ → ℝ := fun τ ↦ α₀ + K * ∫ s in (0 : ℝ)..τ, Φ s
  have hΨ : ∀ s ∈ Set.Icc 0 T, Ψ s = Ψ 0 + ∫ r in (0 : ℝ)..s, K * Φ r := fun s _ ↦ by
    simp only [Ψ, intervalIntegral.integral_same, mul_zero, add_zero,
      intervalIntegral.integral_const_mul]
  have hle : ∀ᵐ r ∂volume.restrict (Set.Icc 0 T), K * Φ r ≤ K * Ψ r + 0 :=
    (ae_restrict_mem measurableSet_Icc).mono fun r hr ↦ by
      rw [add_zero]; exact mul_le_mul_of_nonneg_left (hstep r hr) hK
  have hdamp := exp_neg_mul_le_add_integral K (continuousOn_const.mul hΦ_cont).integrableOn_Icc
    integrableOn_zero hΨ hle ht
  simp only [Ψ, sub_zero, mul_zero, intervalIntegral.integral_zero, add_zero,
    intervalIntegral.integral_same] at hdamp
  have hmul := mul_le_mul_of_nonneg_left hdamp (Real.exp_pos (K * t)).le
  rw [← mul_assoc, ← Real.exp_add, show K * t + -K * t = 0 by ring, Real.exp_zero, one_mul,
    mul_comm (Real.exp (K * t))] at hmul
  exact (hstep t ht).trans hmul

private lemma integrable_setIntegral_norm_sq_of_hasContinuousSupMoment {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [SFinite P] {T t : ℝ≥0} (ht : t ≤ T) {X : ℝ≥0 → Ω → E}
    (hX : HasContinuousSupMoment ℱ P T 2 X) :
    Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t, ‖X s.toNNReal ω‖ ^ 2) P := by
  have hprod : Integrable (fun q : ℝ × Ω ↦ ‖X q.1.toNNReal q.2‖ ^ 2)
      ((volume.restrict (Set.Icc (0 : ℝ) T)).prod P) :=
    (memLp_two_iff_integrable_sq_norm hX.memLp_prod.aestronglyMeasurable).mp hX.memLp_prod
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  exact (hprod.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl)
    le_rfl)).integral_prod_right

private lemma integral_le_expected_martingale_rhs {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {β : κ → ℝ≥0 → Ω → ℝ} {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {Y₀ : Ω → H} (hY₀ : MemLp Y₀ 2 P)
    {Y : ℝ≥0 → Ω → H} {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {M : ℝ≥0 → Ω → ℝ}
    (hM : IsCylindricalInnerIntegral ℱ P β e T Y Φ M)
    {F : Ω → ℝ} (hF : Integrable F P) (K : ℝ) {τ : ℝ≥0} (hτ : τ ≤ T)
    {L : Ω → ℝ} (hL : Integrable L P)
    (hae : ∀ᵐ ω ∂P, L ω ≤ ((‖Y₀ ω‖ ^ 2 + 2 * M τ ω) + F ω) +
      K * (∫ s in Set.Icc (0 : ℝ) τ, ‖Y s.toNNReal ω‖ ^ 2)) :
    ∫ ω, L ω ∂P ≤ ((∫ ω, ‖Y₀ ω‖ ^ 2 ∂P) + ∫ ω, F ω ∂P) +
      K * ∫ s in Set.Icc (0 : ℝ) τ, (∫ ω, ‖Y s.toNNReal ω‖ ^ 2 ∂P) := by
  have hi_Y₀ : Integrable (fun ω ↦ ‖Y₀ ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hY₀.aestronglyMeasurable).mp hY₀
  have hi_M : Integrable (fun ω ↦ 2 * M τ ω) P :=
    (memLp_one_iff_integrable.mp (hM.hasContinuousSupMoment.memLp_eval hτ)).const_mul 2
  have h12 : Integrable (fun ω ↦ ‖Y₀ ω‖ ^ 2 + 2 * M τ ω) P := hi_Y₀.add hi_M
  have h123 : Integrable (fun ω ↦ (‖Y₀ ω‖ ^ 2 + 2 * M τ ω) + F ω) P := h12.add hF
  have h4 : Integrable (fun ω ↦ K * ∫ s in Set.Icc (0 : ℝ) τ, ‖Y s.toNNReal ω‖ ^ 2) P :=
    (integrable_setIntegral_norm_sq_of_hasContinuousSupMoment hτ
      hM.hasContinuousSupMoment_state).const_mul K
  have h1234 : Integrable (fun ω ↦ ((‖Y₀ ω‖ ^ 2 + 2 * M τ ω) + F ω) +
      K * ∫ s in Set.Icc (0 : ℝ) τ, ‖Y s.toNNReal ω‖ ^ 2) P := h123.add h4
  have hint_le := integral_mono_ae hL h1234 hae
  rw [integral_add h123 h4, integral_add h12 hF, integral_add hi_Y₀ hi_M, integral_const_mul,
    integral_const_mul, hM.integral_eq_zero hτ, mul_zero, add_zero,
    integral_setIntegral_norm_sq_swap_of_hasContinuousSupMoment hτ
      hM.hasContinuousSupMoment_state] at hint_le
  exact hint_le

end PrivateHelpers

/-! ### Product-$L^p$, expected variational Itô identity, and Grönwall energy bounds -/

section EnergyBounds

variable {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {e : HilbertBasis κ ℝ U}
  {T : ℝ≥0} {ι : V →L[ℝ] H} {A : ℝ≥0 → Ω → V → StrongDual ℝ V}
  {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)} {p : ℝ} {X₀ : Ω → H} {u : ℝ≥0 → Ω → V} {X : ℝ≥0 → Ω → H}

/-- Fubini extraction of `P`-a.e. `dt|_{[0, T]}`-a.e. Gelfand compatibility
`X s.toNNReal ω = ι (u s.toNNReal ω)` from `ProbabilityTheory.IsVariationalSPDESolution`. -/
theorem IsVariationalSPDESolution.ae_ae_eq_embed [SFinite P]
    (hsol : IsVariationalSPDESolution ℱ P β e T ι A B p X₀ u X) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      X s.toNNReal ω = ι (u s.toNNReal ω) := by
  let μT := volume.restrict (Set.Icc (0 : ℝ) T)
  have : IsFiniteMeasure μT := ⟨by simp [μT, Real.volume_Icc]⟩
  exact Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hsol.ae_eq_embed)

/-- Product-measure membership `u ∈ L^p([0, T] × Ω, dt ⊗ P; V)` extracted from
`ProbabilityTheory.IsVariationalSPDESolution` when `1 < p`. -/
theorem IsVariationalSPDESolution.memLp_prod_u [SFinite P]
    (hsol : IsVariationalSPDESolution ℱ P β e T ι A B p X₀ u X) (hp : 1 < p) :
    MemLp (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2) (ENNReal.ofReal p)
      ((volume.restrict (Set.Icc (0 : ℝ) T)).prod P) := by
  let μT := volume.restrict (Set.Icc (0 : ℝ) T)
  have : IsFiniteMeasure μT := ⟨by simp [μT, Real.volume_Icc]⟩
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hu_sm : AEStronglyMeasurable (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2) (μT.prod P) :=
    (hsol.isStronglyProgressiveOn_u.stronglyMeasurable_indicator_Icc.aestronglyMeasurable
      (μ := μT.prod P)).congr
      ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).mono
        fun _ hq ↦ Set.indicator_of_mem hq _)
  rw [← integrable_norm_rpow_iff hu_sm (by simp [hp_pos]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp_pos.le]
  have hrpow_sm : AEStronglyMeasurable (fun q : ℝ × Ω ↦ ‖u q.1.toNNReal q.2‖ ^ p) (μT.prod P) :=
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_aestronglyMeasurable
      hu_sm.norm).congr (Eventually.of_forall fun q ↦ by
        dsimp only [Function.comp_apply]; rw [abs_of_nonneg (norm_nonneg _)])
  rw [integrable_prod_iff' hrpow_sm]
  exact ⟨hsol.ae_integrableOn_norm_rpow, hsol.integrable_integral_norm_rpow.congr
    (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc fun _ _ ↦
      (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).symm)⟩

/-- Product-measure membership `X ∈ L^2([0, T] × Ω, dt ⊗ P; H)` extracted from
`ProbabilityTheory.IsVariationalSPDESolution`. -/
theorem IsVariationalSPDESolution.memLp_prod_X [SFinite P]
    (hsol : IsVariationalSPDESolution ℱ P β e T ι A B p X₀ u X) :
    MemLp (fun q : ℝ × Ω ↦ X q.1.toNNReal q.2) 2
      ((volume.restrict (Set.Icc (0 : ℝ) T)).prod P) :=
  hsol.hasContinuousSupMoment_X.memLp_prod

/-- **Expected variational Itô squared-norm energy identity** on `[0, t]` (`t ≤ T`): whenever
`X₀ ∈ L^2(P; H)` and `ω ↦ ∫ s in [0, t], A s ω (u s ω) (u s ω)` is `P`-integrable,
`E[‖X t‖^2] = E[‖X₀‖^2] + 2 E[∫₀ᵗ ⟨A(s, u_s), u_s⟩ ds] + E[∫₀ᵗ ‖B(s, u_s)‖_HS^2 ds]`. -/
theorem IsVariationalSPDESolution.integral_norm_sq_eq
    (hsol : IsVariationalSPDESolution ℱ P β e T ι A B p X₀ u X)
    (hX₀ : MemLp X₀ 2 P) {t : ℝ≥0} (ht : t ≤ T)
    (hdrift : Integrable
      (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t, A s.toNNReal ω (u s.toNNReal ω) (u s.toNNReal ω)) P) :
    ∫ ω, ‖X t ω‖ ^ 2 ∂P = (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) +
        2 * (∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
          A s.toNNReal ω (u s.toNNReal ω) (u s.toNNReal ω)) ∂P) +
        ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
          (B s.toNNReal ω (u s.toNNReal ω)).hilbertSchmidtNorm ^ 2) ∂P := by
  rcases hsol.exists_wiener_and_energy with ⟨_, M, _, hM, _, henergy⟩
  have hae := henergy.mono fun ω hω ↦ hω t ht
  have hXt := hsol.hasContinuousSupMoment_X.memLp_eval ht
  have hi_Xt : Integrable (fun ω ↦ ‖X t ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hXt.aestronglyMeasurable).mp hXt
  have hi_X₀ : Integrable (fun ω ↦ ‖X₀ ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hX₀.aestronglyMeasurable).mp hX₀
  have hi_M : Integrable (fun ω ↦ 2 * M t ω) P :=
    (memLp_one_iff_integrable.mp (hM.hasContinuousSupMoment.memLp_eval ht)).const_mul 2
  have hi_12 : Integrable (fun ω ↦ ‖X₀ ω‖ ^ 2 +
      2 * ∫ s in Set.Icc (0 : ℝ) t, A s.toNNReal ω (u s.toNNReal ω) (u s.toNNReal ω)) P :=
    hi_X₀.add (hdrift.const_mul 2)
  have hi_123 : Integrable (fun ω ↦ (‖X₀ ω‖ ^ 2 + 2 * ∫ s in Set.Icc (0 : ℝ) t,
      A s.toNNReal ω (u s.toNNReal ω) (u s.toNNReal ω)) + 2 * M t ω) P := hi_12.add hi_M
  have hi_diff : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t,
      (B s.toNNReal ω (u s.toNNReal ω)).hilbertSchmidtNorm ^ 2) P :=
    (hi_Xt.sub hi_123).congr (hae.mono fun ω hω ↦ by simp only [Pi.sub_apply]; linarith)
  rw [integral_congr_ae hae, integral_add hi_123 hi_diff, integral_add hi_12 hi_M,
    integral_add hi_X₀ (hdrift.const_mul 2), integral_const_mul, integral_const_mul,
    hM.integral_eq_zero ht, mul_zero, add_zero]

private lemma ae_coercivity_energy_le {θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hD : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (hsol : IsVariationalSPDESolution ℱ P β e T ι A B p X₀ u X)
    {I : ℝ≥0 → Ω → H} {M : ℝ≥0 → Ω → ℝ}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T (fun s ω ↦ B s ω (u s ω)) I)
    (henergy : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖X t ω‖ ^ 2 = ‖X₀ ω‖ ^ 2 +
      2 * (∫ s in Set.Icc (0 : ℝ) t, A s.toNNReal ω (u s.toNNReal ω) (u s.toNNReal ω)) +
      2 * M t ω + ∫ s in Set.Icc (0 : ℝ) t,
        (B s.toNNReal ω (u s.toNNReal ω)).hilbertSchmidtNorm ^ 2)
    {τ : ℝ≥0} (hτ : τ ≤ T) :
    ∀ᵐ ω ∂P, ‖X τ ω‖ ^ 2 + θ * (∫ s in Set.Icc (0 : ℝ) τ, ‖u s.toNNReal ω‖ ^ p) ≤
      ((‖X₀ ω‖ ^ 2 + 2 * M τ ω) + (∫ s in Set.Icc (0 : ℝ) T, f s.toNNReal ω)) +
        K * (∫ s in Set.Icc (0 : ℝ) τ, ‖X s.toNNReal ω‖ ^ 2) := by
  have : IsProbabilityMeasure P := hD.isNormalCylindricalBrownian.isProbabilityMeasure
  have hsub_τ : Set.Icc (0 : ℝ) τ ⊆ Set.Icc (0 : ℝ) T :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hτ)
  filter_upwards [henergy, hsol.ae_ae_eq_embed, hsol.ae_integrableOn_norm_rpow,
    hsol.ae_integrableOn_drift_self, hI.ae_integrableOn_hilbertSchmidtNorm_sq,
    hD.ae_integrableOn_forcing] with ω hω_en hω_emb hi_u hi_dr hi_diff hi_f
  have hi_X_τ : IntegrableOn (fun s : ℝ ↦ ‖X s.toNNReal ω‖ ^ 2) (Set.Icc (0 : ℝ) τ) :=
    (((continuous_pow 2).comp continuous_norm).comp_continuousOn
      ((hsol.hasContinuousSupMoment_X.continuousOn_path ω).comp
        continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Set.Icc (0 : ℝ) τ) ↦
          (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hτ)).integrableOn_Icc
  let g₁ : ℝ → ℝ := fun s ↦ 2 * A s.toNNReal ω (u s.toNNReal ω) (u s.toNNReal ω)
  let g₂ : ℝ → ℝ := fun s ↦ (B s.toNNReal ω (u s.toNNReal ω)).hilbertSchmidtNorm ^ 2
  let g₃ : ℝ → ℝ := fun s ↦ θ * ‖u s.toNNReal ω‖ ^ p
  have hg₁ : IntegrableOn g₁ (Set.Icc (0 : ℝ) τ) := (hi_dr.mono_set hsub_τ).const_mul 2
  have hg₂ : IntegrableOn g₂ (Set.Icc (0 : ℝ) τ) := hi_diff.mono_set hsub_τ
  have hg₃ : IntegrableOn g₃ (Set.Icc (0 : ℝ) τ) := (hi_u.mono_set hsub_τ).const_mul θ
  have h12 : IntegrableOn (fun s ↦ g₁ s + g₂ s) (Set.Icc (0 : ℝ) τ) := hg₁.add hg₂
  have hint_mono := integral_mono_ae (h12.add hg₃)
    ((hi_f.mono_set hsub_τ).add (hi_X_τ.const_mul K)) (by
      filter_upwards [ae_mono (Measure.restrict_mono hsub_τ le_rfl) hω_emb,
        ae_restrict_mem measurableSet_Icc] with s hs_eq hs_mem
      have hco := (hD.isVariationalCoercive
        ((Real.toNNReal_le_iff_le_coe.mpr hs_mem.2).trans hτ) ω).coercive_bound (u s.toNNReal ω)
      rw [← hs_eq] at hco; simp only [Pi.add_apply, g₁, g₂, g₃]; linarith)
  simp only [Pi.add_apply] at hint_mono
  rw [integral_add h12 hg₃, integral_add hg₁ hg₂,
    integral_add (hi_f.mono_set hsub_τ) (hi_X_τ.const_mul K)] at hint_mono
  simp only [g₁, g₂, g₃, integral_const_mul] at hint_mono
  have hf_mono : ∫ s in Set.Icc (0 : ℝ) τ, f s.toNNReal ω ≤
      ∫ s in Set.Icc (0 : ℝ) T, f s.toNNReal ω :=
    setIntegral_mono_set hi_f ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
      hD.forcing_nonneg (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω) (Eventually.of_forall hsub_τ)
  linarith [hω_en τ hτ]

/-- **Grönwall $L^2(\Omega; H)$ a priori energy bound**: under coercive-monotone admissibility,
every variational SPDE solution `(u, X)` with `X₀ ∈ L^2(P; H)` satisfies
`E[‖X t‖^2] ≤ (E[‖X₀‖^2] + E[∫₀ᵀ f(s) ds]) * exp (K * t)` for all `t ≤ T`. -/
theorem IsVariationalSPDESolution.integral_energy_le_gronwall
    (hsol : IsVariationalSPDESolution ℱ P β e T ι A B p X₀ u X)
    {θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hD : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (hX₀ : MemLp X₀ 2 P) {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤
      ((∫ ω, ‖X₀ ω‖ ^ 2 ∂P) + ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, f s.toNNReal ω) ∂P) *
        Real.exp (K * (t : ℝ)) := by
  have : IsProbabilityMeasure P := hD.isNormalCylindricalBrownian.isProbabilityMeasure
  rcases hsol.exists_wiener_and_energy with ⟨I, M, hI, hM, _, henergy⟩
  let α₀ : ℝ := (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) + ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, f s.toNNReal ω) ∂P
  have hstep : ∀ τ ∈ Set.Icc (0 : ℝ) T, (∫ ω, ‖X τ.toNNReal ω‖ ^ 2 ∂P) ≤
      α₀ + K * ∫ s in (0 : ℝ)..τ, (∫ ω, ‖X s.toNNReal ω‖ ^ 2 ∂P) := fun τ hτ ↦ by
    have hτ_le : τ.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hτ.2
    have hXτ := hsol.hasContinuousSupMoment_X.memLp_eval hτ_le
    have hint_le := integral_le_expected_martingale_rhs hX₀ hM hD.integrable_integral_forcing K
      hτ_le ((memLp_two_iff_integrable_sq_norm hXτ.aestronglyMeasurable).mp hXτ)
      ((ae_coercivity_energy_le hD hsol hI henergy hτ_le).mono fun ω hω ↦ by
        linarith [mul_nonneg hD.coercivityConst_pos.le
          (setIntegral_nonneg (μ := volume) (s := Set.Icc (0 : ℝ) τ.toNNReal) measurableSet_Icc
            fun s _ ↦ Real.rpow_nonneg (norm_nonneg (u s.toNNReal ω)) p)])
    rwa [Real.coe_toNNReal τ hτ.1, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hτ.1] at hint_le
  simpa only [Real.toNNReal_coe] using le_mul_exp_of_le_add_mul_integral hD.monotonicityConst_nonneg
    (continuousOn_integral_norm_sq_of_hasContinuousSupMoment hsol.hasContinuousSupMoment_X) hstep
    ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩

/-- **Integrated $L^p([0, T] \times \Omega; V)$ dissipation bound**: under coercive-monotone
admissibility, every variational SPDE solution `(u, X)` with `X₀ ∈ L^2(P; H)` satisfies
`θ * E[∫₀ᵀ ‖u_s‖^p ds] ≤ (E[‖X₀‖^2] + E[∫₀ᵀ f(s) ds]) * (1 + K * T * exp (K * T))`. -/
theorem IsVariationalSPDESolution.integral_V_energy_le_gronwall
    (hsol : IsVariationalSPDESolution ℱ P β e T ι A B p X₀ u X)
    {θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hD : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (hX₀ : MemLp X₀ 2 P) :
    θ * ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) ∂P ≤
      ((∫ ω, ‖X₀ ω‖ ^ 2 ∂P) + ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, f s.toNNReal ω) ∂P) *
        (1 + K * (T : ℝ) * Real.exp (K * (T : ℝ))) := by
  have : IsProbabilityMeasure P := hD.isNormalCylindricalBrownian.isProbabilityMeasure
  rcases hsol.exists_wiener_and_energy with ⟨I, M, hI, hM, _, henergy⟩
  let α₀ : ℝ := (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) + ∫ ω, (∫ s in Set.Icc (0 : ℝ) T, f s.toNNReal ω) ∂P
  have hα₀_nn : 0 ≤ α₀ := add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc fun s hs ↦
      hD.forcing_nonneg (Real.toNNReal_le_iff_le_coe.mpr hs.2) _)
  have hint_le := integral_le_expected_martingale_rhs hX₀ hM hD.integrable_integral_forcing K
    le_rfl (hsol.integrable_integral_norm_rpow.const_mul θ)
    ((ae_coercivity_energy_le hD hsol hI henergy le_rfl).mono fun ω hω ↦ by
      linarith [sq_nonneg ‖X T ω‖])
  rw [integral_const_mul] at hint_le
  have h_int_bound : ∫ s in Set.Icc (0 : ℝ) T, (∫ ω, ‖X s.toNNReal ω‖ ^ 2 ∂P) ≤
      (T : ℝ) * (α₀ * Real.exp (K * (T : ℝ))) :=
    (setIntegral_mono_on
      (continuousOn_integral_norm_sq_of_hasContinuousSupMoment
        hsol.hasContinuousSupMoment_X).integrableOn_Icc
      (integrableOn_const (C := α₀ * Real.exp (K * (T : ℝ))) (hs := measure_Icc_lt_top.ne))
      measurableSet_Icc fun s hs ↦ by
        have hgr := hsol.integral_energy_le_gronwall hD hX₀ (Real.toNNReal_le_iff_le_coe.mpr hs.2)
        rw [Real.coe_toNNReal s hs.1] at hgr
        exact hgr.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hD.monotonicityConst_nonneg))
          hα₀_nn)).trans_eq
      (by rw [setIntegral_const, Real.volume_real_Icc_of_le T.coe_nonneg, sub_zero, smul_eq_mul])
  have hmul := mul_le_mul_of_nonneg_left h_int_bound hD.monotonicityConst_nonneg
  dsimp only [α₀] at hint_le hmul; linarith

end EnergyBounds

/-! ### Two-solution difference energy, stability, uniqueness, and separating witnesses -/

section DifferenceEnergyAndUniqueness

variable {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Two-solution difference variational Itô energy identity** on `[0, T]` for process pairs
`(u₁, X₁)` and `(u₂, X₂)` with initial data `X₀₁, X₀₂`: pathwise integrability of the difference
drift pairing and existence of a scalar inner stochastic integral `M` of
`(X₁ - X₂, B(·, u₁) - B(·, u₂))` obeying the squared-norm energy balance on `[0, T]`. -/
def HasVariationalDifferenceEnergy (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    (A : ℝ≥0 → Ω → V → StrongDual ℝ V) (B : ℝ≥0 → Ω → V → (U →L[ℝ] H))
    (X₀₁ X₀₂ : Ω → H) (u₁ u₂ : ℝ≥0 → Ω → V) (X₁ X₂ : ℝ≥0 → Ω → H) : Prop :=
  (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (A s.toNNReal ω (u₁ s.toNNReal ω) -
      A s.toNNReal ω (u₂ s.toNNReal ω)) (u₁ s.toNNReal ω - u₂ s.toNNReal ω)) (Set.Icc 0 T)) ∧
    ∃ M : ℝ≥0 → Ω → ℝ, IsCylindricalInnerIntegral ℱ P β e T (fun t ω ↦ X₁ t ω - X₂ t ω)
        (fun t ω ↦ B t ω (u₁ t ω) - B t ω (u₂ t ω)) M ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, ‖X₁ t ω - X₂ t ω‖ ^ 2 = ‖X₀₁ ω - X₀₂ ω‖ ^ 2 +
        2 * (∫ s in Set.Icc (0 : ℝ) t, (A s.toNNReal ω (u₁ s.toNNReal ω) -
          A s.toNNReal ω (u₂ s.toNNReal ω)) (u₁ s.toNNReal ω - u₂ s.toNNReal ω)) + 2 * M t ω +
        ∫ s in Set.Icc (0 : ℝ) t, (B s.toNNReal ω (u₁ s.toNNReal ω) -
          B s.toNNReal ω (u₂ s.toNNReal ω)).hilbertSchmidtNorm ^ 2

/-- Definitional equality unfolding `ProbabilityTheory.HasVariationalDifferenceEnergy`. -/
theorem hasVariationalDifferenceEnergy_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    (A : ℝ≥0 → Ω → V → StrongDual ℝ V) (B : ℝ≥0 → Ω → V → (U →L[ℝ] H))
    (X₀₁ X₀₂ : Ω → H) (u₁ u₂ : ℝ≥0 → Ω → V) (X₁ X₂ : ℝ≥0 → Ω → H) :
    HasVariationalDifferenceEnergy ℱ P β e T A B X₀₁ X₀₂ u₁ u₂ X₁ X₂ =
      ((∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (A s.toNNReal ω (u₁ s.toNNReal ω) -
          A s.toNNReal ω (u₂ s.toNNReal ω)) (u₁ s.toNNReal ω - u₂ s.toNNReal ω)) (Set.Icc 0 T)) ∧
        ∃ M : ℝ≥0 → Ω → ℝ, IsCylindricalInnerIntegral ℱ P β e T (fun t ω ↦ X₁ t ω - X₂ t ω)
            (fun t ω ↦ B t ω (u₁ t ω) - B t ω (u₂ t ω)) M ∧
          ∀ᵐ ω ∂P, ∀ t ≤ T, ‖X₁ t ω - X₂ t ω‖ ^ 2 = ‖X₀₁ ω - X₀₂ ω‖ ^ 2 +
            2 * (∫ s in Set.Icc (0 : ℝ) t, (A s.toNNReal ω (u₁ s.toNNReal ω) -
              A s.toNNReal ω (u₂ s.toNNReal ω)) (u₁ s.toNNReal ω - u₂ s.toNNReal ω)) +
            2 * M t ω + ∫ s in Set.Icc (0 : ℝ) t, (B s.toNNReal ω (u₁ s.toNNReal ω) -
              B s.toNNReal ω (u₂ s.toNNReal ω)).hilbertSchmidtNorm ^ 2) := rfl

/-- Characterization of `ProbabilityTheory.HasVariationalDifferenceEnergy` by pathwise difference
drift integrability, existence of the difference scalar inner integral, and the pathwise Itô
squared-norm difference energy identity. -/
@[simp, grind =]
theorem hasVariationalDifferenceEnergy_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {X₀₁ X₀₂ : Ω → H} {u₁ u₂ : ℝ≥0 → Ω → V} {X₁ X₂ : ℝ≥0 → Ω → H} :
    HasVariationalDifferenceEnergy ℱ P β e T A B X₀₁ X₀₂ u₁ u₂ X₁ X₂ ↔
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (A s.toNNReal ω (u₁ s.toNNReal ω) -
          A s.toNNReal ω (u₂ s.toNNReal ω)) (u₁ s.toNNReal ω - u₂ s.toNNReal ω)) (Set.Icc 0 T)) ∧
        ∃ M : ℝ≥0 → Ω → ℝ, IsCylindricalInnerIntegral ℱ P β e T (fun t ω ↦ X₁ t ω - X₂ t ω)
            (fun t ω ↦ B t ω (u₁ t ω) - B t ω (u₂ t ω)) M ∧
          ∀ᵐ ω ∂P, ∀ t ≤ T, ‖X₁ t ω - X₂ t ω‖ ^ 2 = ‖X₀₁ ω - X₀₂ ω‖ ^ 2 +
            2 * (∫ s in Set.Icc (0 : ℝ) t, (A s.toNNReal ω (u₁ s.toNNReal ω) -
              A s.toNNReal ω (u₂ s.toNNReal ω)) (u₁ s.toNNReal ω - u₂ s.toNNReal ω)) +
            2 * M t ω + ∫ s in Set.Icc (0 : ℝ) t, (B s.toNNReal ω (u₁ s.toNNReal ω) -
              B s.toNNReal ω (u₂ s.toNNReal ω)).hilbertSchmidtNorm ^ 2 := Iff.rfl

section StabilityAndUniqueness

variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {e : HilbertBasis κ ℝ U}
  {T : ℝ≥0} {ι : V →L[ℝ] H} {A : ℝ≥0 → Ω → V → StrongDual ℝ V}
  {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)} {p : ℝ}

/-- **$L^2(\Omega; H)$ continuous dependence on initial data**: under coercive-monotone
admissibility and `HasVariationalDifferenceEnergy`, any two variational solutions satisfy
`E[‖X₁ t - X₂ t‖^2] ≤ E[‖X₀₁ - X₀₂‖^2] * exp (K * t)` for every `t ≤ T`. -/
theorem IsVariationalSPDESolution.continuous_dependence_norm_sq
    {X₀₁ X₀₂ : Ω → H} {u₁ u₂ : ℝ≥0 → Ω → V} {X₁ X₂ : ℝ≥0 → Ω → H}
    (hsol₁ : IsVariationalSPDESolution ℱ P β e T ι A B p X₀₁ u₁ X₁)
    (hsol₂ : IsVariationalSPDESolution ℱ P β e T ι A B p X₀₂ u₂ X₂)
    {θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hD : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (hX₀₁ : MemLp X₀₁ 2 P) (hX₀₂ : MemLp X₀₂ 2 P)
    (hdiff : HasVariationalDifferenceEnergy ℱ P β e T A B X₀₁ X₀₂ u₁ u₂ X₁ X₂)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, ‖X₁ t ω - X₂ t ω‖ ^ 2 ∂P ≤
      (∫ ω, ‖X₀₁ ω - X₀₂ ω‖ ^ 2 ∂P) * Real.exp (K * (t : ℝ)) := by
  have : IsProbabilityMeasure P := hD.isNormalCylindricalBrownian.isProbabilityMeasure
  rcases hdiff with ⟨hi_dr_diff, M_diff, hM_diff, henergy_diff⟩
  have hX_sub := hsol₁.hasContinuousSupMoment_X.sub hsol₂.hasContinuousSupMoment_X
  have hstep : ∀ τ ∈ Set.Icc (0 : ℝ) T, (∫ ω, ‖X₁ τ.toNNReal ω - X₂ τ.toNNReal ω‖ ^ 2 ∂P) ≤
      (∫ ω, ‖X₀₁ ω - X₀₂ ω‖ ^ 2 ∂P) +
        K * ∫ s in (0 : ℝ)..τ, (∫ ω, ‖X₁ s.toNNReal ω - X₂ s.toNNReal ω‖ ^ 2 ∂P) := fun τ hτ ↦ by
    have hτ_le : τ.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hτ.2
    have hsub_τ : Set.Icc (0 : ℝ) τ.toNNReal ⊆ Set.Icc (0 : ℝ) T :=
      Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hτ_le)
    have hae_le : ∀ᵐ ω ∂P, ‖X₁ τ.toNNReal ω - X₂ τ.toNNReal ω‖ ^ 2 ≤
        ((‖(X₀₁ - X₀₂) ω‖ ^ 2 + 2 * M_diff τ.toNNReal ω) + (0 : ℝ)) +
          K * (∫ s in Set.Icc (0 : ℝ) τ.toNNReal, ‖X₁ s.toNNReal ω - X₂ s.toNNReal ω‖ ^ 2) := by
      filter_upwards [henergy_diff, hsol₁.ae_ae_eq_embed, hsol₂.ae_ae_eq_embed,
        hi_dr_diff, hM_diff.ae_integrableOn_hilbertSchmidtNorm_sq] with
        ω hω_en hω_emb₁ hω_emb₂ hi_dr hi_diff
      have hi_X_τ : IntegrableOn (fun s : ℝ ↦ ‖X₁ s.toNNReal ω - X₂ s.toNNReal ω‖ ^ 2)
          (Set.Icc (0 : ℝ) τ.toNNReal) :=
        (((continuous_pow 2).comp continuous_norm).comp_continuousOn
          ((hX_sub.continuousOn_path ω).comp continuous_real_toNNReal.continuousOn
            fun s (hs : s ∈ Set.Icc (0 : ℝ) τ.toNNReal) ↦
              (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hτ_le)).integrableOn_Icc
      let d₁ : ℝ → ℝ := fun s ↦ 2 * (A s.toNNReal ω (u₁ s.toNNReal ω) -
        A s.toNNReal ω (u₂ s.toNNReal ω)) (u₁ s.toNNReal ω - u₂ s.toNNReal ω)
      let d₂ : ℝ → ℝ := fun s ↦ (B s.toNNReal ω (u₁ s.toNNReal ω) -
        B s.toNNReal ω (u₂ s.toNNReal ω)).hilbertSchmidtNorm ^ 2
      have hd₁ : IntegrableOn d₁ (Set.Icc (0 : ℝ) τ.toNNReal) := (hi_dr.mono_set hsub_τ).const_mul 2
      have hd₂ : IntegrableOn d₂ (Set.Icc (0 : ℝ) τ.toNNReal) := hi_diff.mono_set hsub_τ
      have hint_mono := integral_mono_ae (hd₁.add hd₂) (hi_X_τ.const_mul K) (by
        filter_upwards [ae_mono (Measure.restrict_mono hsub_τ le_rfl) hω_emb₁,
          ae_mono (Measure.restrict_mono hsub_τ le_rfl) hω_emb₂,
          ae_restrict_mem measurableSet_Icc] with s hs₁ hs₂ hs_mem
        have hm := (hD.isVariationalMonotone
          ((Real.toNNReal_le_iff_le_coe.mpr hs_mem.2).trans hτ_le)
          ω).two_mul_sub_add_hilbertSchmidtNorm_sq_le (u₁ s.toNNReal ω) (u₂ s.toNNReal ω)
        rwa [ι.map_sub, ← hs₁, ← hs₂] at hm)
      simp only [Pi.add_apply] at hint_mono; rw [integral_add hd₁ hd₂] at hint_mono
      simp only [d₁, d₂, integral_const_mul] at hint_mono
      simp only [Pi.sub_apply, add_zero]; linarith [hω_en τ.toNNReal hτ_le]
    have hXτ := hX_sub.memLp_eval hτ_le
    simpa only [Pi.sub_apply, Pi.zero_apply, integral_zero, add_zero, Real.coe_toNNReal τ hτ.1,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ.1] using
      integral_le_expected_martingale_rhs (hX₀₁.sub hX₀₂) hM_diff (integrable_zero _ _ _) K hτ_le
        ((memLp_two_iff_integrable_sq_norm hXτ.aestronglyMeasurable).mp hXτ) hae_le
  simpa only [Real.toNNReal_coe] using le_mul_exp_of_le_add_mul_integral hD.monotonicityConst_nonneg
    (continuousOn_integral_norm_sq_of_hasContinuousSupMoment hX_sub) hstep
    ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩

/-- **Pathwise indistinguishability uniqueness of `X` on `[0, T]`**: if two variational solutions
have `P`-a.e. equal initial data `X₀₁ =ᵐ[P] X₀₂` and satisfy `HasVariationalDifferenceEnergy`,
then `X₁ t ω = X₂ t ω` for all `t ≤ T`, `P`-almost surely. -/
theorem IsVariationalSPDESolution.pathwise_unique_X
    {X₀₁ X₀₂ : Ω → H} {u₁ u₂ : ℝ≥0 → Ω → V} {X₁ X₂ : ℝ≥0 → Ω → H}
    (hsol₁ : IsVariationalSPDESolution ℱ P β e T ι A B p X₀₁ u₁ X₁)
    (hsol₂ : IsVariationalSPDESolution ℱ P β e T ι A B p X₀₂ u₂ X₂)
    {θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hD : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (hX₀₁ : MemLp X₀₁ 2 P) (hX₀₂ : MemLp X₀₂ 2 P) (hX₀_eq : X₀₁ =ᵐ[P] X₀₂)
    (hdiff : HasVariationalDifferenceEnergy ℱ P β e T A B X₀₁ X₀₂ u₁ u₂ X₁ X₂) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X₁ t ω = X₂ t ω := by
  have : IsProbabilityMeasure P := hD.isNormalCylindricalBrownian.isProbabilityMeasure
  have hX_sub := hsol₁.hasContinuousSupMoment_X.sub hsol₂.hasContinuousSupMoment_X
  have hinit_zero : ∫ ω, ‖X₀₁ ω - X₀₂ ω‖ ^ 2 ∂P = 0 := by
    have hae : (fun ω ↦ ‖X₀₁ ω - X₀₂ ω‖ ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      hX₀_eq.mono fun ω hω ↦ by simp [hω]
    rw [integral_congr_ae hae, integral_zero]
  have h_fixed : ∀ t ≤ T, ∀ᵐ ω ∂P, X₁ t ω = X₂ t ω := fun t ht ↦ by
    have hle := hsol₁.continuous_dependence_norm_sq hsol₂ hD hX₀₁ hX₀₂ hdiff ht
    rw [hinit_zero, zero_mul] at hle
    have hi : Integrable (fun ω ↦ ‖X₁ t ω - X₂ t ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (hX_sub.memLp_eval ht).aestronglyMeasurable).mp
        (hX_sub.memLp_eval ht)
    have h0 := le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _)
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hi).mp h0] with ω hω
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))
  have : Nonempty (Set.Iic T) := (Set.nonempty_Iic (a := T)).to_subtype
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq (Set.Iic T)
  filter_upwards [ae_all_iff.mpr fun n ↦ h_fixed (q n) (q n).2] with ω hω t ht
  exact congrFun (hq_dense.equalizer
    (hsol₁.hasContinuousSupMoment_X.continuousOn_path ω).domRestrict
    (hsol₂.hasContinuousSupMoment_X.continuousOn_path ω).domRestrict (funext hω)) ⟨t, ht⟩

/-- **Product-measure `(dt|_{[0, T]} ⊗ P)`-a.e. uniqueness of `u`**: if two variational solutions
have `P`-a.e. equal initial data `X₀₁ =ᵐ[P] X₀₂` and satisfy `HasVariationalDifferenceEnergy`,
then `u₁ = u₂` holds `(dt|_{[0, T]} ⊗ P)`-almost everywhere. -/
theorem IsVariationalSPDESolution.ae_prod_unique_u
    {X₀₁ X₀₂ : Ω → H} {u₁ u₂ : ℝ≥0 → Ω → V} {X₁ X₂ : ℝ≥0 → Ω → H}
    (hsol₁ : IsVariationalSPDESolution ℱ P β e T ι A B p X₀₁ u₁ X₁)
    (hsol₂ : IsVariationalSPDESolution ℱ P β e T ι A B p X₀₂ u₂ X₂)
    {θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hD : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (hX₀₁ : MemLp X₀₁ 2 P) (hX₀₂ : MemLp X₀₂ 2 P) (hX₀_eq : X₀₁ =ᵐ[P] X₀₂)
    (hdiff : HasVariationalDifferenceEnergy ℱ P β e T A B X₀₁ X₀₂ u₁ u₂ X₁ X₂) :
    ∀ᵐ q : ℝ × Ω ∂(volume.restrict (Set.Icc (0 : ℝ) T)).prod P,
      u₁ q.1.toNNReal q.2 = u₂ q.1.toNNReal q.2 := by
  have : IsProbabilityMeasure P := hD.isNormalCylindricalBrownian.isProbabilityMeasure
  let μT := volume.restrict (Set.Icc (0 : ℝ) T)
  have : IsFiniteMeasure μT := ⟨by simp [μT, Real.volume_Icc]⟩
  filter_upwards [hsol₁.ae_eq_embed, hsol₂.ae_eq_embed,
    Measure.quasiMeasurePreserving_snd.ae
      (hsol₁.pathwise_unique_X hsol₂ hD hX₀₁ hX₀₂ hX₀_eq hdiff),
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)] with
    q hemb₁ hemb₂ hX_eq ht_mem
  exact hD.injective_embed (by
    rw [← hemb₁, ← hemb₂]
    exact hX_eq q.1.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht_mem.2))

/-- **Zero-at-origin realization of `HasVariationalDifferenceEnergy`**: whenever `A t ω 0 = 0` and
`B t ω 0 = 0` on `[0, T]`, any variational SPDE solution `(u, X)` satisfies the two-solution
difference energy identity against `(0, 0)` with initial datum `0`. -/
theorem IsVariationalSPDESolution.hasVariationalDifferenceEnergy_zero_right
    {X₀ : Ω → H} {u : ℝ≥0 → Ω → V} {X : ℝ≥0 → Ω → H}
    (hsol : IsVariationalSPDESolution ℱ P β e T ι A B p X₀ u X)
    (hA0 : ∀ t ≤ T, ∀ ω, A t ω 0 = 0) (hB0 : ∀ t ≤ T, ∀ ω, B t ω 0 = 0) :
    HasVariationalDifferenceEnergy ℱ P β e T A B X₀ 0 u 0 X 0 := by
  rcases hsol.exists_wiener_and_energy with ⟨_, M, _, hM, _, henergy⟩
  refine ⟨hsol.ae_integrableOn_drift_self.mono fun ω hi ↦ hi.congr_fun (fun s hs ↦ by
      simp [hA0 s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω]) measurableSet_Icc, M, ?_, ?_⟩
  · simp only [Pi.zero_apply, sub_zero]
    exact hM.congr_integrand fun t ht ω ↦ by simp [hB0 t ht ω]
  · filter_upwards [henergy] with ω hω t ht
    have h1 := setIntegral_congr_fun (μ := volume) (s := Set.Icc (0 : ℝ) t) measurableSet_Icc
      (f := fun s : ℝ ↦ (A s.toNNReal ω (u s.toNNReal ω) - A s.toNNReal ω 0) (u s.toNNReal ω))
      (g := fun s : ℝ ↦ A s.toNNReal ω (u s.toNNReal ω) (u s.toNNReal ω))
      fun s hs ↦ by simp [hA0 s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht) ω]
    have h2 := setIntegral_congr_fun (μ := volume) (s := Set.Icc (0 : ℝ) t) measurableSet_Icc
      (f := fun s : ℝ ↦ (B s.toNNReal ω (u s.toNNReal ω) - B s.toNNReal ω 0).hilbertSchmidtNorm ^ 2)
      (g := fun s : ℝ ↦ (B s.toNNReal ω (u s.toNNReal ω)).hilbertSchmidtNorm ^ 2)
      fun s hs ↦ by simp [hB0 s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht) ω]
    simp only [Pi.zero_apply, sub_zero, h1, h2]; exact hω t ht

/-- Negative non-tautology witness for `HasVariationalDifferenceEnergy`: for any distinct
deterministic vectors `y₁ ≠ y₂` in `H`, `(0, 0)` never satisfies the difference energy identity
with initial data `X₀₁ = const y₁`, `X₀₂ = const y₂`. -/
theorem not_hasVariationalDifferenceEnergy_zero_of_ne [IsProbabilityMeasure P]
    (A : ℝ≥0 → Ω → V → StrongDual ℝ V) (B : ℝ≥0 → Ω → V → (U →L[ℝ] H))
    {y₁ y₂ : H} (hne : y₁ ≠ y₂) :
    ¬ HasVariationalDifferenceEnergy ℱ P β e T A B (fun _ ↦ y₁) (fun _ ↦ y₂) 0 0 0 0 := by
  rintro ⟨_, M, hM, henergy⟩
  obtain ⟨ω, hω⟩ := henergy.exists
  have h0 := hω 0 (zero_le (a := T))
  simp only [Pi.zero_apply, sub_self, norm_zero, zero_pow two_ne_zero, zero_apply,
    ContinuousLinearMap.hilbertSchmidtNorm_zero, integral_zero, mul_zero, add_zero,
    hM.eval_zero ω] at h0
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0.symm)))

end StabilityAndUniqueness

end DifferenceEnergyAndUniqueness

/-- **Positive non-vacuity witness for `HasVariationalDifferenceEnergy`** on
`EuclideanSpace ℝ (Fin 2)` with `Nontrivial Ω`, `T = 1`, admissible coercive-monotone data, and
two distinct variational solutions `(u, X)` (`X 0 ≠ᵐ 0`) and `(0, 0)` satisfying
`HasVariationalDifferenceEnergy`. -/
theorem exists_hasVariationalDifferenceEnergy_nontrivial.{u} {κ : Type u} {U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] (e : HilbertBasis κ ℝ U) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ)
      (ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) → (U →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (p θ K Cgrow : ℝ) (f : ℝ≥0 → Ω → ℝ)
      (X₀ : Ω → EuclideanSpace ℝ (Fin 2)) (u X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)),
      @IsCoerciveMonotoneVariationalSPDE Ω κ U (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) mΩ _ _ _ _ _ _ _ ℱ P β 1 ι A B p θ K Cgrow f ∧
      ¬ (X 0 =ᵐ[P] 0) ∧
      @IsVariationalSPDESolution Ω κ U (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) mΩ _ _ _ _ _ _ _ ℱ P β e 1 ι A B p X₀ u X ∧
      @IsVariationalSPDESolution Ω κ U (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) mΩ _ _ _ _ _ _ _ ℱ P β e 1 ι A B p 0 0 0 ∧
      @HasVariationalDifferenceEnergy Ω κ U (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) mΩ _ _ _ _ _ _ _ ℱ P β e 1 A B X₀ 0 u 0 X 0 := by
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, hβ⟩ := exists_isNormalCylindricalBrownian κ
  let : MeasurableSpace Ω := mΩ
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.id ℝ _
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simpa [e₀, h0] using (show ‖e₀‖ = 1 by simp [e₀])
  have hadm := isCoerciveMonotoneVariationalSPDE_affine (T := 1) (ι := ι) hβ
    Function.injective_id Function.surjective_id.denseRange
    surjective_inclusionInDoubleDual_hilbert (L := 0) zero_lt_one zero_le_one
    (fun v ↦ by simp [ι]) (F := 0) (isStronglyProgressiveOn_const ℱ 1 0)
    (Eventually.of_forall fun _ ↦ by simp) (by simp)
    (Φ := (0 : ℝ≥0 → Ω → (U →L[ℝ] EuclideanSpace ℝ (Fin 2))))
    (isStronglyProgressiveOn_const ℱ 1 0) (fun _ _ _ ↦ ContinuousLinearMap.isHilbertSchmidt_zero)
    (by simpa using isStronglyProgressiveOn_const ℱ 1 (0 : ℝ))
    (Eventually.of_forall fun _ ↦ by simp) (by simp)
  rw [show (fun (t : ℝ≥0) (ω : Ω) (v : EuclideanSpace ℝ (Fin 2)) ↦
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) v +
        ι.gelfandDual ((0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) t ω)) = 0 by ext _ _ _ _; simp,
    show (fun (t : ℝ≥0) (ω : Ω) (_ : EuclideanSpace ℝ (Fin 2)) ↦
      (0 : ℝ≥0 → Ω → (U →L[ℝ] EuclideanSpace ℝ (Fin 2))) t ω) = 0 from rfl] at hadm
  have hsol₁ := isVariationalSPDESolution_const_of_hilbert hβ e 1 ι 0
    (v₀ := fun _ ↦ e₀) stronglyMeasurable_const (memLp_const e₀)
  rw [show (fun (_ : ℝ≥0) (ω : Ω) (v : EuclideanSpace ℝ (Fin 2)) ↦
      -(0 : ℝ) • innerSL ℝ (v - e₀)) = 0 by ext _ _ _ _; simp] at hsol₁
  have hsol₂ : IsVariationalSPDESolution ℱ P β e 1 ι 0 0 2 0 0 0 :=
    ⟨isStronglyProgressiveOn_const ℱ 1 0, Eventually.of_forall fun _ ↦ by simp, by simp,
      hasContinuousSupMoment_zero ℱ P 1 2, Eventually.of_forall fun _ ↦ by simp,
      fun _ ↦ Eventually.of_forall fun _ ↦ by simp, Eventually.of_forall fun _ ↦ by simp, 0, 0,
      isCylindricalHSWienerIntegral_zero hβ.isCylindricalPreBrownian e 1,
      isCylindricalInnerIntegral_zero hβ.isCylindricalPreBrownian e
        (hasContinuousSupMoment_zero ℱ P 1 2),
      fun _ ↦ Eventually.of_forall fun _ _ _ ↦ by simp, Eventually.of_forall fun _ _ _ ↦ by simp⟩
  exact ⟨Ω, mΩ, hNontriv, P, ℱ, β, ι, 0, 0, _, _, _, _, _,
    fun _ ↦ ι e₀, fun _ _ ↦ e₀, fun _ _ ↦ ι e₀, hadm,
    fun hae ↦ he₀_ne (by simpa [ι] using hae.exists.choose_spec), hsol₁, hsol₂,
    hsol₁.hasVariationalDifferenceEnergy_zero_right (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)⟩

/-- **Sharpness witness for injectivity of `ι`**: on `V = ℝ`, `H = EuclideanSpace ℝ (Fin 0)`,
`ι = 0` (dense range, non-injective), the dead-zone dissipative drift
`A(v) = -(v - max (-1) (min 1 v))` with `B = 0` satisfies all coercive-monotone conditions except
injectivity of `ι`, yet `u₁ ≡ 0` and `u₂ ≡ 1` both pair with `X ≡ 0` as variational solutions
obeying `HasVariationalDifferenceEnergy` while differing everywhere on `[0, 1] × Ω`. -/
theorem exists_nonunique_u_of_not_injective_embed.{u} {κ : Type u} {U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] (e : HilbertBasis κ ℝ U) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (β : κ → ℝ≥0 → Ω → ℝ)
      (ι : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 0)) (A : ℝ≥0 → Ω → ℝ → StrongDual ℝ ℝ)
      (B : ℝ≥0 → Ω → ℝ → (U →L[ℝ] EuclideanSpace ℝ (Fin 0)))
      (u₁ u₂ : ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 0)),
      @IsNormalCylindricalBrownian Ω κ mΩ ℱ β P ∧
      ¬ Function.Injective ι ∧ DenseRange ι ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ℝ) ∧
      (∀ t ≤ (1 : ℝ≥0), ∀ ω, IsHemicontinuous (A t ω)) ∧
      (∀ t ≤ (1 : ℝ≥0), ∀ ω, IsVariationalMonotone ι (A t ω) (B t ω) 0) ∧
      (∀ t ≤ (1 : ℝ≥0), ∀ ω, IsVariationalCoercive ι (A t ω) (B t ω) 2 1 0 1) ∧
      (∀ t ≤ (1 : ℝ≥0), ∀ ω, ∀ v : ℝ,
        ‖A t ω v‖ ^ ((2 : ℝ) / (2 - 1)) ≤ 1 + 1 * ‖v‖ ^ (2 : ℝ)) ∧
      @IsVariationalSPDESolution Ω κ U ℝ (EuclideanSpace ℝ (Fin 0)) mΩ _ _ _ _ _ _ _
        ℱ P β e 1 ι A B 2 0 u₁ X ∧
      @IsVariationalSPDESolution Ω κ U ℝ (EuclideanSpace ℝ (Fin 0)) mΩ _ _ _ _ _ _ _
        ℱ P β e 1 ι A B 2 0 u₂ X ∧
      @HasVariationalDifferenceEnergy Ω κ U ℝ (EuclideanSpace ℝ (Fin 0)) mΩ _ _ _ _ _ _ _
        ℱ P β e 1 A B 0 0 u₁ u₂ X X ∧
      (∀ q : ℝ × Ω, u₁ q.1.toNNReal q.2 ≠ u₂ q.1.toNNReal q.2) ∧
      ¬ (∀ᵐ q : ℝ × Ω ∂(volume.restrict (Set.Icc (0 : ℝ) (1 : ℝ≥0))).prod P,
          u₁ q.1.toNNReal q.2 = u₂ q.1.toNNReal q.2) := by
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, hβ⟩ := exists_isNormalCylindricalBrownian κ
  let : MeasurableSpace Ω := mΩ
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let ι : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 0) := 0
  let g : ℝ → ℝ := fun v ↦ v - max (-1) (min 1 v)
  let A : ℝ≥0 → Ω → ℝ → StrongDual ℝ ℝ := fun _ _ v ↦ -(g v) • innerSL ℝ (1 : ℝ)
  let B : ℝ≥0 → Ω → ℝ → (U →L[ℝ] EuclideanSpace ℝ (Fin 0)) := 0
  have hg_cont : Continuous g := by fun_prop
  have hg_eq (v : ℝ) : g v = max (v - 1) 0 + min (v + 1) 0 := by
    simp only [g, max_def, min_def]; split_ifs <;> linarith
  have hg_mono : Monotone g := fun x y hxy ↦ by
    rw [hg_eq, hg_eq]
    exact add_le_add (max_le_max (by linarith) le_rfl) (min_le_min (by linarith) le_rfl)
  have hg_abs (v : ℝ) : |g v| ≤ |v| := by
    rw [hg_eq, abs_le]; simp only [max_def, min_def]
    split_ifs <;> constructor <;> linarith [le_abs_self v, neg_le_abs v]
  have hg_0 : g 0 = 0 := by norm_num [g]
  have hg_1 : g 1 = 0 := by norm_num [g]
  have mk_sol (c : ℝ) (hgc : g c = 0) :
      IsVariationalSPDESolution ℱ P β e 1 ι A B 2 0 (fun _ _ ↦ c) 0 := by
    have hA_c (s : ℝ≥0) (ω : Ω) : A s ω c = 0 := by simp [A, hgc]
    exact ⟨isStronglyProgressiveOn_const ℱ 1 c,
      Eventually.of_forall fun _ ↦ integrableOn_const (hs := measure_Icc_lt_top.ne),
      integrable_const _, hasContinuousSupMoment_zero ℱ P 1 2,
      Eventually.of_forall fun _ ↦ by simp [ι], fun _ ↦ Eventually.of_forall fun _ ↦ by simp [hA_c],
      Eventually.of_forall fun _ ↦ by simp [hA_c], 0, 0,
      isCylindricalHSWienerIntegral_zero hβ.isCylindricalPreBrownian e 1,
      isCylindricalInnerIntegral_zero hβ.isCylindricalPreBrownian e
        (hasContinuousSupMoment_zero ℱ P 1 2),
      fun _ ↦ Eventually.of_forall fun _ _ _ ↦ by simp [ι, hA_c],
      Eventually.of_forall fun _ _ _ ↦ by simp [B, hA_c]⟩
  have hM0 : IsCylindricalInnerIntegral ℱ P β e 1
      (fun t ω ↦ (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 0)) t ω - 0)
      (fun t ω ↦ B t ω 0 - B t ω 1) 0 := by
    simpa [B] using isCylindricalInnerIntegral_zero hβ.isCylindricalPreBrownian e
      (hasContinuousSupMoment_zero (E := EuclideanSpace ℝ (Fin 0)) ℱ P 1 2)
  have hnot_ae : ¬ (∀ᵐ q : ℝ × Ω ∂(volume.restrict (Set.Icc (0 : ℝ) (1 : ℝ≥0))).prod P,
      (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) q.1.toNNReal q.2 =
        (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) q.1.toNNReal q.2) := fun hae ↦ by
    have : NeZero ((volume.restrict (Set.Icc (0 : ℝ) (1 : ℝ≥0))).prod P) := ⟨fun h0 ↦ by
      have h1 : ((volume.restrict (Set.Icc (0 : ℝ) (1 : ℝ≥0))).prod P) Set.univ = 1 := by
        rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
          Real.volume_Icc, measure_univ]; norm_num
      rw [h0] at h1; simp at h1⟩
    exact zero_ne_one hae.exists.choose_spec
  refine ⟨Ω, mΩ, hNontriv, P, ℱ, β, ι, A, B, fun _ _ ↦ 0, fun _ _ ↦ 1, 0,
    hβ, fun h ↦ zero_ne_one (h (by simp [ι])),
    Function.Surjective.denseRange fun y ↦ ⟨0, by ext i; exact Fin.elim0 i⟩,
    surjective_inclusionInDoubleDual_hilbert,
    fun _ _ _ ↦ isHemicontinuous_of_continuous (hg_cont.neg.smul continuous_const),
    fun _ _ _ ↦ ⟨fun _ ↦ ContinuousLinearMap.isHilbertSchmidt_zero, fun x y ↦ by
      simp only [B, Pi.zero_apply, sub_self, ContinuousLinearMap.hilbertSchmidtNorm_zero,
        zero_pow two_ne_zero, add_zero, zero_mul, A, sub_apply, smul_apply, innerSL_apply_apply,
        RCLike.inner_apply, conj_trivial, mul_one, smul_eq_mul]
      rcases le_total x y with hxy | hyx
      · nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hg_mono hxy))
          (sub_nonpos.mpr hxy)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr (hg_mono hyx)) (sub_nonneg.mpr hyx)]⟩,
    fun _ _ _ ↦ ⟨one_lt_two, zero_lt_one, fun _ ↦ ContinuousLinearMap.isHilbertSchmidt_zero,
      fun v ↦ by
        simp only [B, Pi.zero_apply, ContinuousLinearMap.hilbertSchmidtNorm_zero,
          zero_pow two_ne_zero, add_zero, one_mul, zero_mul, zero_add, A, smul_apply,
          innerSL_apply_apply, RCLike.inner_apply, conj_trivial, mul_one, smul_eq_mul,
          Real.rpow_two, Real.norm_eq_abs, sq_abs]
        rw [hg_eq]; simp only [max_def, min_def]
        split_ifs <;> nlinarith [sq_nonneg (v + 1), sq_nonneg (v - 1)]⟩,
    fun t _ ω v ↦ by
      rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num, Real.rpow_two, Real.rpow_two,
        show ‖A t ω v‖ = |g v| by simp [A, norm_smul, Real.norm_eq_abs], sq_abs]
      have hsq : g v ^ 2 ≤ v ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg_abs v) 2
      simp only [one_mul, Real.norm_eq_abs, sq_abs]; linarith,
    mk_sol 0 hg_0, mk_sol 1 hg_1,
    ⟨Eventually.of_forall fun _ ↦ by simp [A, hg_0, hg_1], 0, hM0,
      Eventually.of_forall fun _ _ _ ↦ by simp [A, B, hg_0, hg_1]⟩,
    fun _ ↦ zero_ne_one, hnot_ae⟩

/-! ### Sublinear dual-growth and signed-coefficient admissibility bridge -/

section SublinearBridge

private lemma add_rpow_le_two_rpow_mul_add {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) :=
  (Real.rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) hp).trans
    ((Real.mul_rpow zero_le_two (ha.trans (le_max_left a b))).trans_le
      (mul_le_mul_of_nonneg_left (by
        rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        · linarith [Real.rpow_nonneg hb p]
        · linarith [Real.rpow_nonneg ha p]) (Real.rpow_nonneg zero_le_two p)))

private lemma norm_drift_closedBall_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V → StrongDual ℝ V) (h₀ c₃ p : ℝ) (hp : 1 < p) (hc₃ : 0 ≤ c₃)
    (hH4 : ∀ u : V, ‖A u‖ ≤ h₀ + c₃ * ‖u‖ ^ (p - 1)) {v u : V}
    (hu : u ∈ Metric.closedBall v 1) : ‖A u‖ ≤ max 0 h₀ + c₃ * (‖v‖ + 1) ^ (p - 1) :=
  (hH4 u).trans (add_le_add (le_max_right 0 h₀) (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg u)
      (by linarith [norm_sub_norm_le u v, Metric.mem_closedBall.mp hu, dist_eq_norm u v])
      (by linarith)) hc₃))

private lemma continuous_drift_apply_of_sublinear {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V) (c h₀ c₃ p : ℝ) (hp : 1 < p) (hc₃ : 0 ≤ c₃)
    (hH1 : IsHemicontinuous A)
    (hH2 : ∀ u v : V, 2 * (A u - A v) (u - v) ≤ c * ‖ι (u - v)‖ ^ 2)
    (hH4 : ∀ u : V, ‖A u‖ ≤ h₀ + c₃ * ‖u‖ ^ (p - 1)) (w : V) :
    Continuous (fun v : V ↦ A v w) := by
  rw [continuous_iff_continuousAt]; intro v
  let R : ℝ := max 0 h₀ + c₃ * (‖v‖ + 1) ^ (p - 1)
  have hbd : ∀ u ∈ Metric.closedBall v 1, ‖A u‖ ≤ R :=
    fun u hu ↦ norm_drift_closedBall_le A h₀ c₃ p hp hc₃ hH4 hu
  let f : V → WeakDual ℝ V := fun u ↦ StrongDual.toWeakDual (A u)
  have hf_lim : Tendsto f (𝓝 v) (𝓝 (f v)) := by
    refine (WeakDual.isCompact_closedBall (0 : StrongDual ℝ V)
        R).tendsto_nhds_of_unique_mapClusterPt
      (Filter.mem_of_superset (Metric.closedBall_mem_nhds v zero_lt_one)
        fun u hu ↦ by simpa [f] using hbd u hu) fun η _ hcl ↦ DFunLike.ext η (f v) fun z ↦ ?_
    suffices hle : ∀ y : V, η y - A v y ≤ 0 by
      have h2 : -(η z - A v z) ≤ 0 := by simpa [map_neg] using hle (-z)
      simp only [f, StrongDual.toWeakDual_apply]; linarith [hle z]
    intro y
    have hε_le : ∀ ε > (0 : ℝ), η y - A (v - ε • y) y ≤ (max 0 c * ‖ι y‖ ^ 2 / 2) * ε := by
      intro ε hε; set vε := v - ε • y
      have h_cl_real : ∀ δ > (0 : ℝ), 2 * ε * (η y - A vε y) ≤
          max 0 c * ε ^ 2 * ‖ι y‖ ^ 2 + δ := fun δ hδ ↦ by
        let rhs : V → ℝ := fun u ↦
          max 0 c * ‖ι ((u - v) + ε • y)‖ ^ 2 + 2 * R * ‖u - v‖ + 2 * A vε (u - v)
        have hrhs_lim : Tendsto rhs (𝓝 v) (𝓝 (max 0 c * ε ^ 2 * ‖ι y‖ ^ 2)) := by
          have hc : Continuous rhs := by fun_prop
          simpa [rhs, norm_smul, Real.norm_of_nonneg hε.le, mul_pow, mul_assoc, mul_left_comm]
            using hc.tendsto v
        refine isClosed_Iic.mem_of_mapClusterPt (hcl.continuousAt_comp (continuous_const.mul
          ((WeakDual.eval_continuous y).sub continuous_const)).continuousAt) ?_
        filter_upwards [Metric.closedBall_mem_nhds v zero_lt_one,
          hrhs_lim.eventually (Iic_mem_nhds (lt_add_of_pos_right _ hδ))] with u hu₁ hu₂
        rw [mem_Iic]; simp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, f,
          StrongDual.toWeakDual_apply]
        have hm := hH2 u vε; rw [sub_apply] at hm
        have hsub : u - vε = (u - v) + ε • y := by dsimp only [vε]; abel
        have hAu : -(R * ‖u - v‖) ≤ A u (u - v) := by
          nlinarith [(neg_le_abs _).trans ((A u).le_opNorm (u - v)), hbd u hu₁, norm_nonneg (u - v)]
        have hc_le : c * ‖ι (u - vε)‖ ^ 2 ≤ max 0 c * ‖ι ((u - v) + ε • y)‖ ^ 2 :=
          hsub ▸ mul_le_mul_of_nonneg_right (le_max_right 0 c) (sq_nonneg _)
        rw [show A u (u - vε) - A vε (u - vε) =
            A u (u - v) + ε * A u y - A vε (u - v) - ε * A vε y by
          rw [hsub, map_add, map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul]; ring] at hm
        dsimp only [rhs] at hu₂; linarith
      have h2ε : 2 * ε * (η y - A vε y) ≤ max 0 c * ε ^ 2 * ‖ι y‖ ^ 2 :=
        le_of_forall_pos_lt_add fun δ hδ ↦ (h_cl_real (δ / 2) (half_pos hδ)).trans_lt (by linarith)
      have hdiv : η y - A vε y ≤ (max 0 c * ε ^ 2 * ‖ι y‖ ^ 2) / (2 * ε) :=
        (le_div_iff₀ (by positivity : 0 < 2 * ε)).mpr (by linarith)
      exact hdiv.trans_eq (by field_simp)
    have h_hemi : Tendsto (fun r : ℝ ↦ η y - A (v + (-r) • y) y) (𝓝[>] 0) (𝓝 (η y - A v y)) := by
      have hc : Continuous (fun r : ℝ ↦ η y - A (v + (-r) • y) y) :=
        continuous_const.sub ((hH1 v y y).comp continuous_neg)
      simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    have h_rhs : Tendsto (fun r : ℝ ↦ (max 0 c * ‖ι y‖ ^ 2 / 2) * r) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ (max 0 c * ‖ι y‖ ^ 2 / 2) * r) := by fun_prop
      simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    refine le_of_tendsto_of_tendsto h_hemi h_rhs ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simpa [sub_eq_add_neg, neg_smul] using hε_le ε hε
  exact ((WeakDual.eval_continuous w).tendsto (f v)).comp hf_lim

private lemma continuous_diffusion_of_sublinear {U V H : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : V →L[ℝ] H) (A : V → StrongDual ℝ V) (B : V → (U →L[ℝ] H))
    (c h₀ c₃ p : ℝ) (hp : 1 < p) (hc₃ : 0 ≤ c₃) (hB_hs : ∀ v : V, (B v).IsHilbertSchmidt)
    (hH2 : ∀ u v : V,
      2 * (A u - A v) (u - v) + (B u - B v).hilbertSchmidtNorm ^ 2 ≤ c * ‖ι (u - v)‖ ^ 2)
    (hH4 : ∀ u : V, ‖A u‖ ≤ h₀ + c₃ * ‖u‖ ^ (p - 1)) : Continuous B := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ U
  rw [continuous_iff_continuousAt]; intro v; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let R : ℝ := max 0 h₀ + c₃ * (‖v‖ + 1) ^ (p - 1)
  have hbd : ∀ u ∈ Metric.closedBall v 1, ‖A u‖ ≤ R :=
    fun u hu ↦ norm_drift_closedBall_le A h₀ c₃ p hp hc₃ hH4 hu
  let bnd : V → ℝ := fun u ↦ max 0 c * (‖ι‖ * ‖u - v‖) ^ 2 + 4 * R * ‖u - v‖
  have hbnd_lim : Tendsto (fun u ↦ Real.sqrt (bnd u)) (𝓝 v) (𝓝 0) := by
    have hcont : Continuous (fun u : V ↦ Real.sqrt (bnd u)) := by fun_prop
    simpa [bnd] using hcont.tendsto v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbnd_lim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Metric.closedBall_mem_nhds v zero_lt_one] with u hu
  have hm := hH2 u v; rw [sub_apply] at hm
  have hAu : -(R * ‖u - v‖) ≤ A u (u - v) := by
    nlinarith [(neg_le_abs _).trans ((A u).le_opNorm (u - v)), hbd u hu, norm_nonneg (u - v)]
  have hAv_le : A v (u - v) ≤ R * ‖u - v‖ :=
    ((le_abs_self _).trans ((A v).le_opNorm (u - v))).trans
      (mul_le_mul_of_nonneg_right (hbd v (Metric.mem_closedBall_self zero_le_one)) (norm_nonneg _))
  have hc_le : c * ‖ι (u - v)‖ ^ 2 ≤ max 0 c * (‖ι‖ * ‖u - v‖) ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_max_right 0 c) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ι.le_opNorm (u - v)) 2)
        (le_max_left 0 c))
  refine ((B u - B v).norm_le_hilbertSchmidtNorm b
    (((hB_hs u).sub (hB_hs v)).hilbertSchmidtEnergy_ne_top b)).trans ?_
  rw [← Real.sqrt_sq (B u - B v).hilbertSchmidtNorm_nonneg]
  exact Real.sqrt_le_sqrt (by dsimp only [bnd]; linarith)

/-- **Sublinear dual-growth and signed-coefficient admissibility bridge**: given fixed-state
strongly progressive coefficients `(A, B)` with Hilbert–Schmidt diffusion `B`, arbitrary-sign
shifts `c, c₁ : ℝ`, `c₂ > 0`, `c₃ ≥ 0`, strongly progressive `g ∈ L^1([0, T] × Ω)` and
`h ∈ L^{p / (p - 1)}([0, T] × Ω)`, pointwise hemicontinuity, signed monotonicity, signed
coercivity, and sublinear dual growth `‖A t ω u‖ ≤ h t ω + c₃ * ‖u‖ ^ (p - 1)`, the pair
`(A, B)` satisfies `ProbabilityTheory.IsCoerciveMonotoneVariationalSPDE` with
`θ = c₂`, `K = max 0 (max c c₁)`, `Cgrow = 2 ^ (p / (p - 1)) * c₃ ^ (p / (p - 1))`, and
`f t ω = |g t ω| + 2 ^ (p / (p - 1)) * |h t ω| ^ (p / (p - 1))`. -/
theorem isCoerciveMonotoneVariationalSPDE_sublinear {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ι : V →L[ℝ] H}
    {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (hι_inj : Function.Injective ι)
    (hι_dense : DenseRange ι)
    (hV_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {p c c₁ c₂ c₃ : ℝ} (hp : 1 < p) (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃) {g h : ℝ≥0 → Ω → ℝ}
    (hA_prog : ∀ v w : V, IsStronglyProgressiveOn ℱ T (fun t ω ↦ A t ω v w))
    (hB_prog : ∀ v : V, IsStronglyProgressiveOn ℱ T (fun t ω ↦ B t ω v))
    (hB_hs : ∀ t ≤ T, ∀ ω, ∀ v : V, (B t ω v).IsHilbertSchmidt)
    (hg_prog : IsStronglyProgressiveOn ℱ T g)
    (hg_lp : MemLp (fun q : ℝ × Ω ↦ g q.1.toNNReal q.2) 1
      ((volume.restrict (Set.Icc (0 : ℝ) T)).prod P))
    (hh_prog : IsStronglyProgressiveOn ℱ T h)
    (hh_lp : MemLp (fun q : ℝ × Ω ↦ h q.1.toNNReal q.2) (ENNReal.ofReal (p / (p - 1)))
      ((volume.restrict (Set.Icc (0 : ℝ) T)).prod P))
    (hH1 : ∀ t ≤ T, ∀ ω, IsHemicontinuous (A t ω))
    (hH2 : ∀ t ≤ T, ∀ ω, ∀ u v : V,
      2 * (A t ω u - A t ω v) (u - v) + (B t ω u - B t ω v).hilbertSchmidtNorm ^ 2 ≤
        c * ‖ι (u - v)‖ ^ 2)
    (hH3 : ∀ t ≤ T, ∀ ω, ∀ u : V,
      2 * A t ω u u + (B t ω u).hilbertSchmidtNorm ^ 2 ≤
        c₁ * ‖ι u‖ ^ 2 - c₂ * ‖u‖ ^ p + g t ω)
    (hH4 : ∀ t ≤ T, ∀ ω, ∀ u : V, ‖A t ω u‖ ≤ h t ω + c₃ * ‖u‖ ^ (p - 1)) :
    IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p c₂ (max 0 (max c c₁))
      (2 ^ (p / (p - 1)) * c₃ ^ (p / (p - 1)))
      (fun t ω ↦ |g t ω| + 2 ^ (p / (p - 1)) * |h t ω| ^ (p / (p - 1))) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let μT := volume.restrict (Set.Icc (0 : ℝ) T)
  have : IsFiniteMeasure μT := ⟨by simp [μT, Real.volume_Icc]⟩
  let q : ℝ := p / (p - 1)
  have hp_sub_pos : 0 < p - 1 := sub_pos.mpr hp
  have hq_pos : 0 < q := div_pos (zero_lt_one.trans hp) hp_sub_pos
  have hh_rpow_int : Integrable (fun r : ℝ × Ω ↦ |h r.1.toNNReal r.2| ^ q) (μT.prod P) := by
    simpa [q, Real.norm_eq_abs, ENNReal.toReal_ofReal hq_pos.le] using
      hh_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
  have hf_prod_int : Integrable
      (fun r : ℝ × Ω ↦ |g r.1.toNNReal r.2| + 2 ^ q * |h r.1.toNNReal r.2| ^ q) (μT.prod P) :=
    (memLp_one_iff_integrable.mp hg_lp).norm.add (hh_rpow_int.const_mul (2 ^ q))
  refine ⟨hβ, hι_inj, hι_dense, hV_refl, hp, hc₂, le_max_left 0 _,
    mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hc₃ _),
    fun u hu w ↦ IsStronglyProgressiveOn.comp_caratheodory (g := fun t ω v ↦ A t ω v w)
      (fun v ↦ hA_prog v w) (fun t ht ω ↦ continuous_drift_apply_of_sublinear ι (A t ω) c
        (h t ω) c₃ p hp hc₃ (hH1 t ht ω)
        (fun x y ↦ by linarith [hH2 t ht ω x y, sq_nonneg (B t ω x - B t ω y).hilbertSchmidtNorm])
        (hH4 t ht ω) w) hu,
    fun u hu ↦ IsStronglyProgressiveOn.comp_caratheodory hB_prog (fun t ht ω ↦
      continuous_diffusion_of_sublinear ι (A t ω) (B t ω) c (h t ω) c₃ p hp hc₃
        (hB_hs t ht ω) (hH2 t ht ω) (hH4 t ht ω)) hu,
    hg_prog.norm.add (hh_prog.comp_continuous
      (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hq_pos.le))),
    fun _ _ _ ↦ add_nonneg (abs_nonneg _)
      (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (abs_nonneg _) _)),
    hf_prod_int.prod_left_ae, hf_prod_int.integral_prod_right, hH1,
    fun t ht ω ↦ ⟨hB_hs t ht ω, fun x y ↦ (hH2 t ht ω x y).trans (mul_le_mul_of_nonneg_right
      ((le_max_left c c₁).trans (le_max_right 0 _)) (sq_nonneg _))⟩,
    fun t ht ω ↦ ⟨hp, hc₂, hB_hs t ht ω, fun v ↦ by
      have hc₁_le : c₁ * ‖ι v‖ ^ 2 ≤ max 0 (max c c₁) * ‖ι v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ((le_max_right c c₁).trans (le_max_right 0 _)) (sq_nonneg _)
      have hh_nn : 0 ≤ 2 ^ q * |h t ω| ^ q :=
        mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (abs_nonneg _) _)
      dsimp only [q] at hh_nn; linarith [hH3 t ht ω v, le_abs_self (g t ω)]⟩,
    fun t ht ω v ↦ ?_⟩
  have hpow_le : ‖A t ω v‖ ^ q ≤ (|h t ω| + c₃ * ‖v‖ ^ (p - 1)) ^ q :=
    Real.rpow_le_rpow (norm_nonneg _) (by linarith [hH4 t ht ω v, le_abs_self (h t ω)]) hq_pos.le
  have h2_le := add_rpow_le_two_rpow_mul_add (abs_nonneg (h t ω))
    (mul_nonneg hc₃ (Real.rpow_nonneg (norm_nonneg v) (p - 1))) hq_pos.le
  rw [Real.mul_rpow hc₃ (Real.rpow_nonneg (norm_nonneg v) _), ← Real.rpow_mul (norm_nonneg v),
    mul_div_cancel₀ p hp_sub_pos.ne'] at h2_le
  linarith [abs_nonneg (g t ω)]

end SublinearBridge

end ProbabilityTheory
