module

public import PaperLib.Probability.StatisticalMechanics.DilutedSpinGlass.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic

import PaperLib.Probability.StatisticalMechanics.DilutedSpinGlass.ReplicaSymmetryInterpolation
import PaperLib.Probability.StatisticalMechanics.DilutedSpinGlass.SubcriticalFreeEnergy
import PaperLib.Probability.StatisticalMechanics.DilutedSpinGlass.TaylorExpansionUpper
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Diluted Edwards–Anderson Phase Thresholds, Base Cases, and Condensation Threshold

Variational threshold characterizations, $\beta = 0$ and degenerate parameter sharpness
counterexamples, exact $K_2$ total variation formulas, the Guerra–Toninelli (2004) condensation
threshold identity, and explicit Gaussian local-weak-convergence and supercritical-transfer
conjecture predicates for the diluted Edwards–Anderson model on $G(n, d/n)$.

## Main definitions

- `ProbabilityTheory.EAGraphLocalWeakConvergenceConjecture`: explicit open-extension conjecture
  for replica-symmetric local weak convergence ($0 < d < d_{\mathrm{cond}}(\beta)$) with
  continuous unbounded Gaussian $\mathcal{N}(0, 1)$ couplings and `eaCondThreshold` (beyond the
  finite-support weight set $\Psi$ and Bethe variational $d_{\mathrm{cond}}$ scope of
  Coja-Oghlan et al. 2018, Corollary 1.5).
- `ProbabilityTheory.EAGraphSupercriticalTransferConjecture`: explicit open-extension conjecture
  for supercritical tree-to-graph reconstruction transfer with Gaussian $\mathcal{N}(0, 1)$
  couplings, `eaCondThreshold`, and `Filter.liminf`-based `EAGraphReconstruction` (beyond the
  finite-support weight set $\Psi$, Bethe variational $d_{\mathrm{cond}}$, and `Filter.limsup`
  scope of Coja-Oghlan et al. 2018, Corollary 1.5).

## Main results

- `ProbabilityTheory.eaGraphReconThreshold_eq_of_threshold`,
  `ProbabilityTheory.eaCondThreshold_eq_of_threshold`: sharp variational characterization of
  $d_{\mathrm{recon}}(\beta)$ and $d_{\mathrm{cond}}(\beta)$.
- `ProbabilityTheory.not_deltaArySpinGlassReconstruction_zero_beta`,
  `ProbabilityTheory.not_gwSpinGlassReconstruction_zero_beta`,
  `ProbabilityTheory.not_eaGraphReconstruction_zero_beta`,
  `ProbabilityTheory.eaGraphReconThreshold_zero`, `ProbabilityTheory.eaQuenchedFreeEnergy_zero`,
  `ProbabilityTheory.eaCondThreshold_zero`,
  `ProbabilityTheory.not_deltaArySpinGlassReconstruction_zero_ary`,
  `ProbabilityTheory.not_gwSpinGlassReconstruction_dirac_zero_offspring`,
  `ProbabilityTheory.not_gwSpinGlassReconstruction_dirac_zero`,
  `ProbabilityTheory.not_eaGraphReconstruction_of_nonpos`: base-case and parameter-sharpness
  theorems.
- `ProbabilityTheory.spinGlassSphereTV_completeGraph_fin2_eq`,
  `ProbabilityTheory.spinGlassSphereTV_completeGraph_fin2_pos`,
  `ProbabilityTheory.exists_supercritical_eaThreshold_degree`: exact $K_2$ total variation
  formula, positivity at unit parameters, and existence of a supercritical degree.
- `ProbabilityTheory.guerraToninelli_diluted_spinGlass_condensation`: Guerra–Toninelli (2004)
  identification of the diluted Edwards–Anderson condensation threshold $d_{\mathrm{cond}}(\beta)$
  with $\Delta_{\mathrm{EA}}(\beta)$.
- `ProbabilityTheory.eaGraphReconThreshold_le_eaCondThreshold_of_poisson_recon`,
  `ProbabilityTheory.eaCondThreshold_le_eaGraphReconThreshold_of_poisson_nonRecon`,
  `ProbabilityTheory.eaCondThreshold_eq_eaGraphReconThreshold_of_poisson`: conditional corollaries
  relating $d_{\mathrm{recon}}(\beta)$ and $d_{\mathrm{cond}}(\beta)$ from Poisson Galton–Watson
  phase transition behavior.

## References

- F. Guerra and F. L. Toninelli (2004), *The high temperature region of the Viana–Bray diluted
  spin glass model*, J. Stat. Phys. 115, 531–555.
- A. Coja-Oghlan, C. Efthymiou, N. Jaafari, M. Kang, and T. Kapetanopoulos (2018),
  *Charting the replica symmetric phase*, Commun. Math. Phys. 359, 603–698, Corollary 1.5.
-/

public section

namespace ProbabilityTheory

open Finset MeasureTheory PaperLib.ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal

/-! ### 1. Base cases and parameter-sharpness counterexamples -/

section BaseCasesAndSharpness

private lemma iInf_ofReal_eq_of_threshold (P : ℝ → Prop) (θ : ℝ≥0∞)
    (hbelow : ∀ d : ℝ, 0 < d → ENNReal.ofReal d < θ → ¬ P d)
    (habove : ∀ d : ℝ, θ < ENNReal.ofReal d → P d) :
    (⨅ (d : ℝ) (_ : 0 < d) (_ : P d), ENNReal.ofReal d) = θ := by
  refine le_antisymm ?_ (le_iInf fun d ↦ le_iInf fun hd ↦ le_iInf fun hP ↦
    le_of_not_gt fun hlt ↦ hbelow d hd hlt hP)
  rcases eq_or_ne θ ⊤ with rfl | htop
  · exact le_top
  · apply ENNReal.le_of_forall_pos_le_add; intro ε hε _
    have hpos : 0 < θ.toReal + (ε : ℝ) := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε
    have hlt : θ < ENNReal.ofReal (θ.toReal + (ε : ℝ)) := by
      nth_rw 1 [← ENNReal.ofReal_toReal htop]
      rw [ENNReal.ofReal_lt_ofReal_iff hpos]; exact lt_add_of_pos_right _ hε
    calc (⨅ (d : ℝ) (_ : 0 < d) (_ : P d), ENNReal.ofReal d)
        ≤ ENNReal.ofReal (θ.toReal + (ε : ℝ)) :=
          iInf₂_le_of_le (θ.toReal + (ε : ℝ)) hpos (iInf_le _ (habove _ hlt))
      _ = θ + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (NNReal.coe_nonneg ε),
            ENNReal.ofReal_toReal htop, ENNReal.ofReal_coe_nnreal]

/-- Sharp threshold characterization for `ProbabilityTheory.eaGraphReconThreshold`. -/
theorem eaGraphReconThreshold_eq_of_threshold {β : ℝ} {θ : ℝ≥0∞}
    (hbelow : ∀ d : ℝ, 0 < d → ENNReal.ofReal d < θ → ¬ EAGraphReconstruction d β)
    (habove : ∀ d : ℝ, θ < ENNReal.ofReal d → EAGraphReconstruction d β) :
    eaGraphReconThreshold β = θ :=
  iInf_ofReal_eq_of_threshold (fun d ↦ EAGraphReconstruction d β) θ hbelow habove

/-- Sharp threshold characterization for `ProbabilityTheory.eaCondThreshold`. -/
theorem eaCondThreshold_eq_of_threshold {β : ℝ} {θ : ℝ≥0∞}
    (hbelow : ∀ d : ℝ, 0 < d → ENNReal.ofReal d < θ → AnalyticAt ℝ (eaQuenchedFreeEnergy β) d)
    (habove : ∀ d : ℝ, θ < ENNReal.ofReal d → ¬ AnalyticAt ℝ (eaQuenchedFreeEnergy β) d) :
    eaCondThreshold β = θ :=
  iInf_ofReal_eq_of_threshold (fun d ↦ ¬ AnalyticAt ℝ (eaQuenchedFreeEnergy β) d) θ
    (fun d hd hlt hnot ↦ hnot (hbelow d hd hlt)) habove

private lemma limsup_zero_of_succ_eq_zero {u : ℕ → ℝ} (h : ∀ n : ℕ, u (n + 1) = 0) :
    Filter.limsup u Filter.atTop = 0 := by
  have hev : u =ᶠ[Filter.atTop] fun _ ↦ (0 : ℝ) := Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact h m⟩
  rw [Filter.limsup_congr hev, Filter.limsup_const]

/-- At $\beta = 0$, the $\Delta$-ary tree spin glass exhibits non-reconstruction. -/
theorem not_deltaArySpinGlassReconstruction_zero_beta (Δ : ℕ) (φ : Measure ℝ) :
    ¬ DeltaArySpinGlassReconstruction Δ 0 φ := by
  rw [deltaArySpinGlassReconstruction_iff,
    limsup_zero_of_succ_eq_zero (fun h ↦ by simp [deltaArySpinGlassExpectedTV_def])]
  exact lt_irrefl 0

/-- At $\beta = 0$, the Galton–Watson tree spin glass exhibits non-reconstruction. -/
theorem not_gwSpinGlassReconstruction_zero_beta (ζ : Measure ℕ) (φ : Measure ℝ) :
    ¬ GWSpinGlassReconstruction ζ 0 φ := by
  rw [gwSpinGlassReconstruction_iff,
    limsup_zero_of_succ_eq_zero (fun h ↦ by simp [gwSpinGlassExpectedTV_def])]
  exact lt_irrefl 0

/-- At $\beta = 0$, the diluted Edwards–Anderson model on $G(n, d/n)$ exhibits
non-reconstruction. -/
theorem not_eaGraphReconstruction_zero_beta (d : ℝ) : ¬ EAGraphReconstruction d 0 := by
  rw [eaGraphReconstruction_iff, limsup_zero_of_succ_eq_zero]
  · exact lt_irrefl 0
  · intro h; simp [eaGraphExpectedSphereTV_def]

/-- At $\beta = 0$, `eaGraphReconThreshold 0 = ⊤`. -/
@[simp, grind =]
theorem eaGraphReconThreshold_zero : eaGraphReconThreshold 0 = ⊤ := by
  simp only [eaGraphReconThreshold_def, not_eaGraphReconstruction_zero_beta, iInf_false, iInf_top]

/-- At $\beta = 0$, `eaQuenchedFreeEnergy 0 d = Real.log 2` for every $d \in \mathbb{R}$. -/
@[simp, grind =]
theorem eaQuenchedFreeEnergy_zero (d : ℝ) : eaQuenchedFreeEnergy 0 d = Real.log 2 := by
  rw [eaQuenchedFreeEnergy_def]
  have hev : (fun n : ℕ ↦ (1 / (n : ℝ)) * ∫ G : SimpleGraph (Fin n),
      (∫ J : Sym2 (Fin n) → ℝ, Real.log (spinGlassIndPartition G J 0)
        ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))
      ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n)) =ᶠ[Filter.atTop]
      fun _ ↦ Real.log 2 := Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    simp only [spinGlassIndPartition_zero_beta, Fintype.card_fin, Real.log_pow,
      integral_const, probReal_univ, one_smul]
    field_simp [hn_pos.ne']⟩
  rw [Filter.limsup_congr hev, Filter.limsup_const]

/-- At $\beta = 0$, `eaCondThreshold 0 = ⊤`. -/
@[simp, grind =]
theorem eaCondThreshold_zero : eaCondThreshold 0 = ⊤ := by
  have hana : ∀ d : ℝ, AnalyticAt ℝ (eaQuenchedFreeEnergy 0) d := fun d ↦ by
    have hfn : eaQuenchedFreeEnergy 0 = fun _ : ℝ ↦ Real.log 2 := funext eaQuenchedFreeEnergy_zero
    rw [hfn]; exact analyticAt_const
  simp [eaCondThreshold_def, hana]

private lemma spinGlassSphereTV_eq_zero_of_sphere_empty {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ)
    (hempty : spinGlassSphereFinset G r h = ∅) :
    spinGlassSphereTV G J β r h = 0 := by
  classical
  let _ : Subsingleton (spinGlassSphereFinset G r h → Bool) :=
    ⟨fun f g ↦ funext fun v ↦ False.elim (by simpa [hempty] using v.2)⟩
  have hlaw : spinGlassCondSphereLaw G J β r h true = spinGlassCondSphereLaw G J β r h false :=
    Measure.ext_iff_singleton.mpr fun τ ↦ by
      have huniv : ({τ} : Set (spinGlassSphereFinset G r h → Bool)) = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun η ↦ Subsingleton.elim η τ
      rw [huniv, measure_univ, measure_univ]
  rw [spinGlassSphereTV_eq_half_tvDist, hlaw, tvDist_self, mul_zero]

private lemma ulamHarrisSphere_zero_ary_succ_empty (h : ℕ) :
    spinGlassSphereFinset (ulamHarrisTreeGraph (fun _ : List ℕ ↦ 0) (h + 1))
      (ulamHarrisTreeRoot (fun _ : List ℕ ↦ 0) (h + 1)) (h + 1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [mem_spinGlassSphereFinset, edist_ulamHarrisTreeRoot, Nat.cast_inj] at hu
  have halive : ulamHarrisAlive (fun _ : List ℕ ↦ 0) u.1 = true :=
    (mem_ulamHarrisBallFinset.mp u.2).2
  cases hlist : u.1 using List.reverseRecOn with
  | nil => rw [hlist, List.length_nil] at hu; exact Nat.succ_ne_zero h hu.symm
  | append_singleton v i =>
    rw [hlist, ulamHarrisAlive_snoc] at halive
    simp at halive

/-- Base case $\Delta = 0$: the $0$-ary tree spin glass exhibits non-reconstruction for every
$\beta \in \mathbb{R}$ and coupling measure $\phi$. -/
theorem not_deltaArySpinGlassReconstruction_zero_ary (β : ℝ) (φ : Measure ℝ) :
    ¬ DeltaArySpinGlassReconstruction 0 β φ := by
  rw [deltaArySpinGlassReconstruction_iff]
  have hzero : ∀ h : ℕ, deltaArySpinGlassExpectedTV 0 β φ (h + 1) = 0 := fun h ↦ by
    rw [deltaArySpinGlassExpectedTV_def]
    refine integral_eq_zero_of_ae (ae_of_all _ fun J ↦ ?_)
    exact spinGlassSphereTV_eq_zero_of_sphere_empty _ J β _ (h + 1)
      (ulamHarrisSphere_zero_ary_succ_empty h)
  have hev : deltaArySpinGlassExpectedTV 0 β φ =ᶠ[Filter.atTop] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact hzero m⟩
  rw [Filter.limsup_congr hev, Filter.limsup_const]
  exact lt_irrefl 0

private lemma gwTreeMeasure_dirac (Δ : ℕ) :
    gwTreeMeasure (Measure.dirac Δ) = Measure.dirac (fun _ : List ℕ ↦ Δ) := by
  rw [gwTreeMeasure_def]
  refine (Measure.eq_infinitePi _ fun s t _ ↦ ?_).symm
  rw [Measure.dirac_apply' _ (MeasurableSet.pi s.countable_toSet fun _ _ ↦ .of_discrete)]
  by_cases h : ∀ i ∈ s, Δ ∈ t i
  · simp
  · push Not at h
    rcases h with ⟨i, hi, hni⟩
    have hnot : (fun _ : List ℕ ↦ Δ) ∉ (s : Set (List ℕ)).pi t := fun hm ↦ hni (hm i hi)
    rw [Set.indicator_of_notMem hnot, Finset.prod_eq_zero hi (by simp [hni])]

private lemma gwSpinGlassExpectedTV_dirac (Δ : ℕ) (β : ℝ) (φ : Measure ℝ) (h : ℕ) :
    gwSpinGlassExpectedTV (Measure.dirac Δ) β φ h = deltaArySpinGlassExpectedTV Δ β φ h := by
  rw [gwSpinGlassExpectedTV_def, gwTreeMeasure_dirac, integral_dirac,
    deltaArySpinGlassExpectedTV_def]

/-- Sharpness of the positive-mean hypothesis $d > 0$: for the degenerate offspring law
$\zeta = \delta_0$, `GWSpinGlassReconstruction (Measure.dirac 0) β φ` fails for all $\beta$
and $\phi$. -/
theorem not_gwSpinGlassReconstruction_dirac_zero_offspring (β : ℝ) (φ : Measure ℝ) :
    ¬ GWSpinGlassReconstruction (Measure.dirac 0) β φ := by
  have heq : gwSpinGlassExpectedTV (Measure.dirac 0) β φ = deltaArySpinGlassExpectedTV 0 β φ :=
    funext fun h ↦ gwSpinGlassExpectedTV_dirac 0 β φ h
  rw [gwSpinGlassReconstruction_iff, heq, ← deltaArySpinGlassReconstruction_iff]
  exact not_deltaArySpinGlassReconstruction_zero_ary β φ

private lemma pi_dirac_zero {ι : Type*} [Fintype ι] :
    Measure.pi (fun _ : ι ↦ Measure.dirac (0 : ℝ)) = Measure.dirac (0 : ι → ℝ) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.dirac_apply' (0 : ι → ℝ) (MeasurableSet.univ_pi hs)]
  by_cases h : ∀ i : ι, (0 : ℝ) ∈ s i
  · have hmem : (0 : ι → ℝ) ∈ Set.univ.pi s := fun i _ ↦ h i
    simp [hmem, h]
  · push Not at h
    rcases h with ⟨i, hi⟩
    have hnot : (0 : ι → ℝ) ∉ Set.univ.pi s := fun hm ↦ hi (hm i (Set.mem_univ i))
    have hzero_i : Measure.dirac (0 : ℝ) (s i) = 0 := by simp [hi]
    simp only [Set.indicator_of_notMem hnot]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) hzero_i).symm

/-- Sharpness of the non-trivial disorder hypothesis $\phi \neq \delta_0$: for zero coupling
$\phi = \delta_0$, `GWSpinGlassReconstruction ζ β (Measure.dirac 0)` fails for every offspring
law $\zeta$ and inverse temperature $\beta$. -/
theorem not_gwSpinGlassReconstruction_dirac_zero (ζ : Measure ℕ) (β : ℝ) :
    ¬ GWSpinGlassReconstruction ζ β (Measure.dirac 0) := by
  rw [gwSpinGlassReconstruction_iff]
  have hzero : ∀ h : ℕ, gwSpinGlassExpectedTV ζ β (Measure.dirac 0) (h + 1) = 0 := fun h ↦ by
    rw [gwSpinGlassExpectedTV_def]
    refine integral_eq_zero_of_ae (ae_of_all _ fun ω ↦ ?_)
    have hpi : treeSpinGlassMeasure (ulamHarrisBallFinset ω (h + 1)) (Measure.dirac (0 : ℝ)) =
        Measure.dirac (0 : Sym2 (ulamHarrisBallFinset ω (h + 1)) → ℝ) := by
      rw [treeSpinGlassMeasure_def]
      exact pi_dirac_zero
    simp only [Pi.zero_apply]
    rw [hpi, integral_dirac, spinGlassSphereTV_zero_coupling_succ]
  have hev : gwSpinGlassExpectedTV ζ β (Measure.dirac 0) =ᶠ[Filter.atTop] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact hzero m⟩
  rw [Filter.limsup_congr hev, Filter.limsup_const]
  exact lt_irrefl 0

private lemma measurableSingletonClass_simpleGraph_fin (n : ℕ) :
    MeasurableSingletonClass (SimpleGraph (Fin n)) where
  measurableSet_singleton G := by
    have heq : ({G} : Set (SimpleGraph (Fin n))) =
        ⋂ u : Fin n, ⋂ v : Fin n, {H : SimpleGraph (Fin n) | H.Adj u v ↔ G.Adj u v} := by
      ext H; simp [SimpleGraph.ext_iff, funext_iff]
    rw [heq]
    refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
    have hadj_meas : Measurable (fun H : SimpleGraph (Fin n) ↦ H.Adj u v) :=
      (measurable_pi_apply v).comp ((measurable_pi_apply u).comp SimpleGraph.measurable_adj)
    by_cases hadj : G.Adj u v
    · have hs : {H : SimpleGraph (Fin n) | H.Adj u v ↔ G.Adj u v} =
          (fun H : SimpleGraph (Fin n) ↦ H.Adj u v) ⁻¹' {True} := by ext H; simp [hadj]
      rw [hs]; exact hadj_meas (measurableSet_singleton True)
    · have hs : {H : SimpleGraph (Fin n) | H.Adj u v ↔ G.Adj u v} =
          (fun H : SimpleGraph (Fin n) ↦ H.Adj u v) ⁻¹' {False} := by ext H; simp [hadj]
      rw [hs]; exact hadj_meas (measurableSet_singleton False)

/-- Sharpness of the positive-degree condition $d > 0$: for every $d \le 0$ and
$\beta \in \mathbb{R}$, the diluted Edwards–Anderson model on $G(n, d/n)$ has empty edge set
and exhibits non-reconstruction. -/
theorem not_eaGraphReconstruction_of_nonpos {d : ℝ} (hd : d ≤ 0) (β : ℝ) :
    ¬ EAGraphReconstruction d β := by
  rw [eaGraphReconstruction_iff]
  have hzero : ∀ h : ℕ, Filter.liminf
      (fun n : ℕ ↦ eaGraphExpectedSphereTV d β n (h + 1)) Filter.atTop = 0 := fun h ↦ by
    have hterm : ∀ n : ℕ, eaGraphExpectedSphereTV d β n (h + 1) = 0 := fun n ↦ by
      have : MeasurableSingletonClass (SimpleGraph (Fin n)) :=
        measurableSingletonClass_simpleGraph_fin n
      have hp : eaEdgeProb d n = 0 := Subtype.ext <| by
        change max 0 (min (d / (n : ℝ)) 1) = 0
        rw [max_eq_left_iff, min_le_iff]
        exact Or.inl (div_nonpos_of_nonpos_of_nonneg hd (Nat.cast_nonneg n))
      rw [eaGraphExpectedSphereTV_def, hp, SimpleGraph.binomialRandom_zero]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ ↦ ?_)
      rw [integral_dirac]
      refine integral_eq_zero_of_ae (ae_of_all _ fun J ↦ ?_)
      refine spinGlassSphereTV_eq_zero_of_sphere_empty (⊥ : SimpleGraph (Fin n)) J β x (h + 1) ?_
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [mem_spinGlassSphereFinset] at hy
      by_cases hxy : x = y
      · subst hxy; simp only [SimpleGraph.edist_self] at hy
        exact Nat.succ_ne_zero h (Nat.cast_injective hy.symm)
      · have htop : (⊥ : SimpleGraph (Fin n)).edist x y = ⊤ :=
          SimpleGraph.edist_eq_top_of_not_reachable fun ⟨p⟩ ↦ by
            cases p with
            | nil => exact hxy rfl
            | cons hadj _ => exact hadj
        rw [htop] at hy
        exact ENat.top_ne_natCast (h + 1) hy
    simp_rw [hterm, Filter.liminf_const]
  have hev : (fun h : ℕ ↦ Filter.liminf
      (fun n : ℕ ↦ eaGraphExpectedSphereTV d β n h) Filter.atTop) =ᶠ[Filter.atTop]
      fun _ ↦ (0 : ℝ) :=
    Filter.eventually_atTop.mpr ⟨1, fun h hh ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh; exact hzero m⟩
  rw [Filter.limsup_congr hev, Filter.limsup_const]
  exact lt_irrefl 0

private lemma spinGlassSphereFinset_top_fin2 :
    spinGlassSphereFinset (⊤ : SimpleGraph (Fin 2)) 0 1 = {1} := by
  ext v
  rw [mem_spinGlassSphereFinset, Finset.mem_singleton]
  fin_cases v
  · simp
  · constructor
    · intro _; rfl
    · intro _
      refine le_antisymm ?_ ?_
      · simpa using (⊤ : SimpleGraph (Fin 2)).edist_le
          (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1) .nil)
      · rw [SimpleGraph.edist_eq_sInf]
        refine le_sInf fun d hd ↦ ?_
        rcases hd with ⟨p, rfl⟩
        cases p with
        | cons _ q =>
          dsimp
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le q.length)

private lemma spinGlassIndEnergy_top_fin2 (J : ℝ) (σ : Fin 2 → Bool) :
    spinGlassIndEnergy (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ J) σ =
      if σ 0 = σ 1 then J else 0 := by
  rw [spinGlassIndEnergy_eq_sum_edgeFinset]
  have hedge : (⊤ : SimpleGraph (Fin 2)).edgeFinset = {s((0 : Fin 2), 1)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      fin_cases u <;> fin_cases v <;> simp
  rw [hedge, Finset.sum_singleton]
  change (if σ 0 = σ 1 then J else 0) = _
  rfl

private lemma spinGlassIndPartition_top_fin2 (J β : ℝ) :
    spinGlassIndPartition (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ J) β =
      2 * (Real.exp (β * J) + 1) := by
  rw [spinGlassIndPartition_def]
  let e : (Fin 2 → Bool) ≃ (Bool × Bool) :=
    { toFun := fun σ ↦ (σ 0, σ 1)
      invFun := fun p ↦ Fin.cons p.1 (fun _ ↦ p.2)
      left_inv := fun σ ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨a, b⟩ ↦ rfl }
  have hfin : @Finset.univ (Fin 2 → Bool) (Fintype.ofFinite _) = Finset.univ :=
    congrArg (@Finset.univ (Fin 2 → Bool)) (Subsingleton.elim _ _)
  rw [hfin, Fintype.sum_equiv e _ (fun p ↦ spinGlassIndWeight (⊤ : SimpleGraph (Fin 2))
      (fun _ ↦ J) β (Fin.cons p.1 (fun _ ↦ p.2)))
      (fun σ ↦ by congr 1; ext i; fin_cases i <;> rfl), Fintype.sum_prod_type]
  simp only [spinGlassIndWeight_def, spinGlassIndEnergy_top_fin2, Fintype.sum_bool,
    Fin.cons_zero, Fin.cons_one, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
    mul_zero, Real.exp_zero]
  ring

/-- Exact $1$-sphere total variation distance on the complete graph $K_2$ with constant edge
coupling $J$ and inverse temperature $\beta$:
$\mathrm{TV}_{K_2, J, \beta}(0, 1) = |e^{\beta J} - 1| / (e^{\beta J} + 1)$. -/
theorem spinGlassSphereTV_completeGraph_fin2_eq (J β : ℝ) :
    spinGlassSphereTV (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ J) β 0 1 =
      |Real.exp (β * J) - 1| / (Real.exp (β * J) + 1) := by
  classical
  have hsphere : spinGlassSphereFinset (⊤ : SimpleGraph (Fin 2)) 0 1 = {1} :=
    spinGlassSphereFinset_top_fin2
  have h1mem : (1 : Fin 2) ∈ spinGlassSphereFinset (⊤ : SimpleGraph (Fin 2)) 0 1 := by
    rw [hsphere]; exact Finset.mem_singleton_self 1
  let v1 : spinGlassSphereFinset (⊤ : SimpleGraph (Fin 2)) 0 1 := ⟨1, h1mem⟩
  have hsub : ∀ v : spinGlassSphereFinset (⊤ : SimpleGraph (Fin 2)) 0 1, v = v1 := fun v ↦
    Subtype.ext (Finset.mem_singleton.mp (hsphere ▸ v.2))
  let e : Bool ≃ (spinGlassSphereFinset (⊤ : SimpleGraph (Fin 2)) 0 1 → Bool) :=
    { toFun := fun b _ ↦ b
      invFun := fun τ ↦ τ v1
      left_inv := fun _ ↦ rfl
      right_inv := fun τ ↦ funext fun v ↦ by rw [hsub v] }
  have hcond_eq : ∀ s b : Bool,
      (spinGlassCondSphereLaw (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ J) β 0 1 s).real {e b} =
        (if s = b then Real.exp (β * J) else 1) / (Real.exp (β * J) + 1) := fun s b ↦ by
    rw [spinGlassCondSphereLaw_real_singleton]
    let σ₀ : Fin 2 → Bool := Fin.cons s (fun _ ↦ b)
    have hset : {σ : Fin 2 → Bool | σ 0 = s ∧
        ∀ v : spinGlassSphereFinset (⊤ : SimpleGraph (Fin 2)) 0 1, σ v.1 = e b v} = {σ₀} := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h0, hv⟩
        ext i; fin_cases i
        · exact h0
        · exact hv v1
      · rintro rfl
        refine ⟨rfl, fun v ↦ ?_⟩
        rw [hsub v]; rfl
    rw [hset, spinGlassGibbsMeasure_real_singleton, spinGlassIndWeight_def,
      spinGlassIndEnergy_top_fin2, spinGlassIndPartition_top_fin2]
    have hden : Real.exp (β * J) + 1 ≠ 0 := by positivity
    by_cases hsb : s = b
    · simp only [σ₀, Fin.cons_zero, Fin.cons_one, hsb, ↓reduceIte]
      field_simp [hden]
    · simp only [σ₀, Fin.cons_zero, Fin.cons_one, hsb, ↓reduceIte, mul_zero, Real.exp_zero]
      field_simp [hden]
  rw [spinGlassSphereTV_eq_half_sum, ← Equiv.sum_comp e, Fintype.sum_bool,
    hcond_eq true true, hcond_eq false true, hcond_eq true false, hcond_eq false false]
  simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
  have hpos : 0 < Real.exp (β * J) + 1 := by positivity
  rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos hpos, abs_sub_comm 1 (Real.exp (β * J))]
  ring

/-- On $K_2$ with unit coupling and $\beta = 1$, the $1$-sphere total variation distance is
strictly positive. -/
theorem spinGlassSphereTV_completeGraph_fin2_pos :
    0 < spinGlassSphereTV (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ (1 : ℝ)) 1 0 1 := by
  rw [spinGlassSphereTV_completeGraph_fin2_eq, mul_one]
  refine div_pos (abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt ?_))) (by positivity)
  simp

/-- At $\beta = 1$, the Edwards–Anderson Kesten–Stigum threshold satisfies
$1 < \Delta_{\mathrm{EA}}(1) < \top$, and there exists a strictly positive degree $d > 0$
above $\Delta_{\mathrm{EA}}(1)$. -/
theorem exists_supercritical_eaThreshold_degree :
    1 < eaThreshold 1 ∧ eaThreshold 1 < ⊤ ∧
      ∃ d : ℝ, 0 < d ∧ eaThreshold 1 < ENNReal.ofReal d := by
  have h1 : 1 < eaThreshold 1 := one_lt_eaThreshold 1
  have htop : eaThreshold 1 < ⊤ := eaThreshold_lt_top zero_lt_one
  refine ⟨h1, htop, (eaThreshold 1).toReal + 1,
    add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one, ?_⟩
  nth_rw 1 [← ENNReal.ofReal_toReal htop.ne]
  rw [ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one)]
  linarith

end BaseCasesAndSharpness

/-! ### 2. Condensation threshold and transfer conjectures -/

section Pillars

private lemma ea_norm_partition_lower_bound_pt (β : ℝ) {d : ℝ} (hd : 0 < d) (n : ℕ) :
    -((∫ x : ℝ, |β| * |x| ∂gaussianReal 0 1) * (d / 2)) ≤
      (1 / (n : ℝ)) * ∫ G : SimpleGraph (Fin n), (∫ J : Sym2 (Fin n) → ℝ,
        Real.log (spinGlassNormPartition G J β)
          ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))
        ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n) := by
  let C : ℝ := ∫ x : ℝ, |β| * |x| ∂gaussianReal 0 1
  have hC : 0 ≤ C := integral_nonneg fun x ↦ by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, div_zero, zero_mul]; nlinarith
  · classical
    let _ := measurableSingletonClass_simpleGraph_fin n
    let _ : Finite (SimpleGraph (Fin n)) := Finite.of_equiv _ (graphEquivBool (Fin n)).symm
    have hpt : ∀ G : SimpleGraph (Fin n),
        -(G.edgeSet.ncard : ℝ) * C ≤ ∫ J : Sym2 (Fin n) → ℝ,
          Real.log (spinGlassNormPartition G J β)
            ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1) := fun G ↦ by
      let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
      let μ := treeSpinGlassMeasure (Fin n) (gaussianReal 0 1)
      have hmp (e : Sym2 (Fin n)) :
          MeasurePreserving (fun J : Sym2 (Fin n) → ℝ ↦ J e) μ (gaussianReal 0 1) :=
        measurePreserving_eval (fun _ : Sym2 (Fin n) ↦ gaussianReal 0 1) e
      have hint_eval (e : Sym2 (Fin n)) : Integrable (fun J : Sym2 (Fin n) →
        ℝ ↦ |β| * |J e|) μ := by
        have h1 : Integrable (fun x : ℝ ↦ |β| * |x|) (gaussianReal 0 1) :=
          ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).norm.const_mul |β|
        simpa [Function.comp_def] using (hmp e).integrable_comp_of_integrable h1
      have hmono : ∫ J : Sym2 (Fin n) → ℝ, -(∑ e ∈ G.edgeFinset, |β| * |J e|) ∂μ ≤
          ∫ J : Sym2 (Fin n) → ℝ, Real.log (spinGlassNormPartition G J β) ∂μ := by
        refine integral_mono (integrable_finsetSum G.edgeFinset fun e _ ↦ hint_eval e).neg
          (integrable_log_spinGlassNormPartition G β) fun J ↦ ?_
        have h1 := Real.log_le_log (Finset.prod_pos fun e _ ↦ Real.exp_pos _)
          (prod_exp_neg_abs_le_spinGlassNormPartition G J β)
        rw [Real.log_prod (fun e _ ↦ (Real.exp_pos _).ne')] at h1
        simpa only [Real.log_exp, Finset.sum_neg_distrib, abs_mul] using h1
      have hterm : ∀ e ∈ G.edgeFinset,
          ∫ J : Sym2 (Fin n) → ℝ, |β| * |J e| ∂μ = C := fun e _ ↦ by
        have hmap : (∫ x : ℝ, |β| * |x| ∂(μ.map fun J : Sym2 (Fin n) → ℝ ↦ J e)) =
            ∫ J : Sym2 (Fin n) → ℝ, |β| * |J e| ∂μ :=
          integral_map (measurable_pi_apply e).aemeasurable (by fun_prop)
        rw [(hmp e).map_eq] at hmap
        exact hmap.symm
      rw [integral_neg, integral_finsetSum G.edgeFinset fun e _ ↦ hint_eval e,
        Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at hmono
      linarith
    have hint_int : ∫ G : SimpleGraph (Fin n), (-(G.edgeSet.ncard : ℝ) * C)
        ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n) ≤
        ∫ G : SimpleGraph (Fin n), (∫ J : Sym2 (Fin n) → ℝ,
          Real.log (spinGlassNormPartition G J β)
            ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))
          ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n) :=
      integral_mono Integrable.of_finite Integrable.of_finite hpt
    have hcalc : ∫ G : SimpleGraph (Fin n), (-(G.edgeSet.ncard : ℝ) * C)
        ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n) =
        -(((n.choose 2 : ℝ) * (eaEdgeProb d n : ℝ)) * C) := by
      simp_rw [neg_mul]
      rw [integral_neg, integral_mul_const,
        integral_edgeSet_ncard_binomialRandom (eaEdgeProb d n), Fintype.card_fin]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hprob_le : (eaEdgeProb d n : ℝ) ≤ d / (n : ℝ) := by
      rw [eaEdgeProb_coe]; exact max_le (div_nonneg hd.le hn_pos.le) (min_le_left _ _)
    have hch_le : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      have h2n : 2 * n.choose 2 ≤ n ^ 2 := by
        rw [Nat.choose_two_right]
        exact (Nat.mul_div_le (n * (n - 1)) 2).trans (by
          rw [sq]; exact Nat.mul_le_mul_left n (Nat.sub_le n 1))
      have h2r : (2 : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h2n
      linarith
    have hprod_le : (1 / (n : ℝ)) * ((n.choose 2 : ℝ) * (eaEdgeProb d n : ℝ)) ≤ d / 2 := by
      calc (1 / (n : ℝ)) * ((n.choose 2 : ℝ) * (eaEdgeProb d n : ℝ))
          ≤ (1 / (n : ℝ)) * (((n : ℝ) ^ 2 / 2) * (d / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hch_le hprob_le (eaEdgeProb d n).2.1 (by positivity)) (by positivity)
        _ = d / 2 := by field_simp [hn_pos.ne']
    rw [hcalc] at hint_int
    have hsc := mul_le_mul_of_nonneg_left hint_int (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
    have hbound : (1 / (n : ℝ)) * (((n.choose 2 : ℝ) * (eaEdgeProb d n : ℝ)) * C) ≤
      C * (d / 2) := by
      calc (1 / (n : ℝ)) * (((n.choose 2 : ℝ) * (eaEdgeProb d n : ℝ)) * C)
          = ((1 / (n : ℝ)) * ((n.choose 2 : ℝ) * (eaEdgeProb d n : ℝ))) * C := by ring
        _ ≤ (d / 2) * C := mul_le_mul_of_nonneg_right hprod_le hC
        _ = C * (d / 2) := mul_comm _ _
    linarith

private lemma eaQuenchedFreeEnergy_lt_phiRS0_of_eaThreshold_lt {β d : ℝ} (hβ : 0 < β)
    (hd : eaThreshold β < ENNReal.ofReal d) :
    eaQuenchedFreeEnergy β d < phiRS0 β d := by
  have hd_pos : 0 < d := by
    by_contra! hle
    rw [ENNReal.ofReal_eq_zero.mpr hle] at hd
    exact not_lt_zero ((one_lt_eaThreshold β).trans hd)
  obtain ⟨r, hr0, hr1, hlim0⟩ := eaInterpFreeEnergy_zero_limsup_lt_zero hβ hd
  have ha_ex : ∃ a : ℝ, a < 0 ∧
      ∀ᶠ n : ℕ in Filter.atTop, eaInterpFreeEnergy n β d r 0 ≤ a := by
    by_contra! hno
    let S : Set ℝ := {a : ℝ | ∀ᶠ n : ℕ in Filter.atTop, eaInterpFreeEnergy n β d r 0 ≤ a}
    have hge : 0 ≤ Filter.limsup (fun n : ℕ ↦ eaInterpFreeEnergy n β d r 0) Filter.atTop := by
      change 0 ≤ sInf S
      by_cases hSne : S.Nonempty
      · by_cases hBdd : BddBelow S
        · exact le_csInf hSne fun a ha ↦ not_lt.mp fun hlt ↦ by
            obtain ⟨n, hn1, hn2⟩ := ((hno a hlt).and_eventually ha).exists
            exact not_lt_of_ge hn2 hn1
        · rw [Real.sInf_of_not_bddBelow hBdd]
      · rw [Set.not_nonempty_iff_eq_empty.mp hSne, Real.sInf_empty]
    linarith
  obtain ⟨a, ha0, ha_ev⟩ := ha_ex
  let L : ℝ := ∫ x : ℝ, -(1 / 2 : ℝ) * Real.log (1 - tanhHalf β x ^ 2) ∂gaussianReal 0 1
  let err : ℕ → ℝ := fun n ↦
    ((eaEdgeProb d n : ℝ) / 2 + 3 * (n : ℝ) * (eaEdgeProb d n : ℝ) ^ 2) * L
  have herr_tendsto : Filter.Tendsto err Filter.atTop (nhds 0) := by
    have hcoeff : Filter.Tendsto
        (fun n : ℕ ↦ (eaEdgeProb d n : ℝ) / 2 + 3 * (n : ℝ) * (eaEdgeProb d n : ℝ) ^ 2)
        Filter.atTop (nhds 0) := by
      refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ by
          have hp0 : 0 ≤ (eaEdgeProb d n : ℝ) := (eaEdgeProb d n).2.1
          positivity⟩)
        (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          have hp0 : 0 ≤ (eaEdgeProb d n : ℝ) := (eaEdgeProb d n).2.1
          have hp_le : (eaEdgeProb d n : ℝ) ≤ d / (n : ℝ) := by
            rw [eaEdgeProb_coe]; exact max_le (div_nonneg hd_pos.le hn_pos.le) (min_le_left _ _)
          have hsq : (eaEdgeProb d n : ℝ) ^ 2 ≤ (d / (n : ℝ)) ^ 2 := by
            gcongr
          calc (eaEdgeProb d n : ℝ) / 2 + 3 * (n : ℝ) * (eaEdgeProb d n : ℝ) ^ 2
              ≤ (d / (n : ℝ)) / 2 + 3 * (n : ℝ) * (d / (n : ℝ)) ^ 2 := by gcongr
            _ = (d / 2 + 3 * d ^ 2) / (n : ℝ) := by field_simp [hn_pos.ne']⟩)
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa only [zero_mul] using hcoeff.mul tendsto_const_nhds
  have herr_ev : ∀ᶠ n : ℕ in Filter.atTop, err n < -a / 2 :=
    herr_tendsto.eventually_lt_const (by linarith)
  let v : ℕ → ℝ := fun n ↦
    (1 / (n : ℝ)) * ∫ G : SimpleGraph (Fin n), (∫ J : Sym2 (Fin n) → ℝ,
      Real.log (spinGlassNormPartition G J β) ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))
      ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n)
  have hv_ev : ∀ᶠ n : ℕ in Filter.atTop, v n ≤ a / 2 := by
    filter_upwards [Filter.eventually_ge_atTop 1, ha_ev, herr_ev] with n hn ha_n herr_n
    have h1 := eaInterpFreeEnergy_one_le_zero_add hn β d hd_pos.le hr0.le
      (hr1.trans (by norm_num))
    rw [eaInterpFreeEnergy_one_eq n β d r] at h1
    change v n ≤ eaInterpFreeEnergy n β d r 0 + err n at h1
    linarith
  have hv_cobdd : Filter.atTop.IsCoboundedUnder (· ≤ ·) v :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      (Filter.Eventually.of_forall fun n ↦ ea_norm_partition_lower_bound_pt β hd_pos n)
  have hlim_v : Filter.limsup v Filter.atTop ≤ a / 2 :=
    Filter.limsup_le_of_le hv_cobdd hv_ev
  rw [eaQuenchedFreeEnergy_eq_phiRS0_add β hd_pos]
  change phiRS0 β d + Filter.limsup v Filter.atTop < phiRS0 β d
  linarith

/-- **Guerra–Toninelli Condensation Threshold Theorem** (Guerra & Toninelli 2004,
*J. Stat. Phys.* 115, 531–555): for every inverse temperature $\beta > 0$, the condensation
threshold $d_{\mathrm{cond}}(\beta)$ of the diluted Edwards–Anderson model on $G(n, d/n)$ equals
$\Delta_{\mathrm{EA}}(\beta)$. -/
theorem guerraToninelli_diluted_spinGlass_condensation {β : ℝ} (hβ : 0 < β) :
    eaCondThreshold β = eaThreshold β := by
  have h1_lt : 1 < eaThreshold β := one_lt_eaThreshold β
  have hlt_top : eaThreshold β < ⊤ := eaThreshold_lt_top hβ
  let dc : ℝ := (eaThreshold β).toReal
  have hdc_pos : 0 < dc := by
    have h1 : (1 : ℝ) < dc := by
      have h := ENNReal.toReal_strict_mono hlt_top.ne h1_lt
      simpa [dc] using h
    linarith
  have hofReal_dc : ENNReal.ofReal dc = eaThreshold β := ENNReal.ofReal_toReal hlt_top.ne
  refine le_antisymm ?_ ?_
  · have hnot_ana : ¬ AnalyticAt ℝ (eaQuenchedFreeEnergy β) dc := by
      intro hana
      have hana_rs : AnalyticAt ℝ (phiRS0 β) dc := analyticAt_phiRS0 β dc
      have hfreq : ∃ᶠ d : ℝ in nhdsWithin dc {dc}ᶜ,
          eaQuenchedFreeEnergy β d = phiRS0 β d := by
        by_contra! hno
        have hev_ne : ∀ᶠ d : ℝ in nhds dc, d ∈ ({dc}ᶜ : Set ℝ) →
            eaQuenchedFreeEnergy β d ≠ phiRS0 β d := by
          simpa [eventually_nhdsWithin_iff] using hno
        rw [Metric.eventually_nhds_iff] at hev_ne
        obtain ⟨ε, hε, hne⟩ := hev_ne
        let d : ℝ := max (dc / 2) (dc - ε / 2)
        have hd_pos : 0 < d := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have hd_lt : d < dc := max_lt (by linarith) (by linarith)
        have hd_ne : d ≠ dc := hd_lt.ne
        have hdist : dist d dc < ε := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hd_lt)]
          have hge : dc - ε / 2 ≤ d := le_max_right _ _
          linarith
        have hd_ea : ENNReal.ofReal d < eaThreshold β := by
          rw [← hofReal_dc, ENNReal.ofReal_lt_ofReal_iff hdc_pos]
          exact hd_lt
        exact hne hdist hd_ne (eaQuenchedFreeEnergy_eq_phiRS0_of_lt_eaThreshold hβ hd_pos hd_ea)
      have hev : ∀ᶠ d : ℝ in nhds dc, eaQuenchedFreeEnergy β d = phiRS0 β d :=
        (hana.frequently_eq_iff_eventually_eq hana_rs).mp hfreq
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hy⟩ := hev
      let y : ℝ := dc + δ / 2
      have hy_pos : 0 < y := by dsimp only [y]; linarith
      have hdc_lt_y : dc < y := by dsimp only [y]; linarith
      have hdist_y : dist y dc < δ := by
        rw [Real.dist_eq, show y - dc = δ / 2 by ring, abs_of_pos (by linarith)]
        linarith
      have hy_gt : eaThreshold β < ENNReal.ofReal y := by
        rw [← hofReal_dc, ENNReal.ofReal_lt_ofReal_iff hy_pos]
        exact hdc_lt_y
      have heq_y : eaQuenchedFreeEnergy β y = phiRS0 β y := hy hdist_y
      have hlt_y : eaQuenchedFreeEnergy β y < phiRS0 β y :=
        eaQuenchedFreeEnergy_lt_phiRS0_of_eaThreshold_lt hβ hy_gt
      linarith
    rw [eaCondThreshold_def]
    calc (⨅ (d : ℝ) (_ : 0 < d) (_ : ¬ AnalyticAt ℝ (eaQuenchedFreeEnergy β) d), ENNReal.ofReal d)
        ≤ ENNReal.ofReal dc := iInf₂_le_of_le dc hdc_pos (iInf_le _ hnot_ana)
      _ = eaThreshold β := hofReal_dc
  · rw [eaCondThreshold_def]
    refine le_iInf fun d ↦ le_iInf fun hd ↦ le_iInf fun hnot ↦ ?_
    by_contra! hlt
    exact hnot (analyticAt_eaQuenchedFreeEnergy_of_lt_eaThreshold hβ hd hlt)

/-- **Gaussian Diluted Edwards–Anderson Replica-Symmetric Local Weak Convergence Conjecture**:
extension of the replica-symmetric local weak convergence of Coja-Oghlan, Efthymiou, Jaafari,
Kang & Kapetanopoulos (2018, *Commun. Math. Phys.* 359, 603–698, Corollary 1.5 — proved there for
finite strictly positive weight sets $\Psi$ and the Bethe variational condensation threshold) to
the diluted Edwards–Anderson model on $G(n, d/n)$ with continuous unbounded standard Gaussian
couplings $\mathcal{N}(0, 1)$ and real-analyticity condensation threshold `eaCondThreshold`:
for any $\beta > 0$, $0 < d < d_{\mathrm{cond}}(\beta)$, and $h \ge 1$,
$\lim_{n \to \infty} T_{n, h}(d, \beta) =
T_{\mathrm{GW}(\mathrm{Poisson}(d)), h}(\beta, \mathcal{N}(0, 1))$. -/
def EAGraphLocalWeakConvergenceConjecture : Prop :=
  ∀ {β d : ℝ} (_hβ : 0 < β) (hd : 0 < d),
    ENNReal.ofReal d < eaCondThreshold β → ∀ {h : ℕ}, 0 < h →
    Filter.Tendsto (fun n : ℕ ↦ eaGraphExpectedSphereTV d β n h) Filter.atTop
      (nhds (gwSpinGlassExpectedTV (poissonMeasure ⟨d, hd.le⟩) β (gaussianReal 0 1) h))

/-- Definitional unfolding of `ProbabilityTheory.EAGraphLocalWeakConvergenceConjecture`. -/
theorem eaGraphLocalWeakConvergenceConjecture_def :
    EAGraphLocalWeakConvergenceConjecture =
      (∀ {β d : ℝ} (_hβ : 0 < β) (hd : 0 < d),
        ENNReal.ofReal d < eaCondThreshold β → ∀ {h : ℕ}, 0 < h →
        Filter.Tendsto (fun n : ℕ ↦ eaGraphExpectedSphereTV d β n h) Filter.atTop
          (nhds (gwSpinGlassExpectedTV (poissonMeasure ⟨d, hd.le⟩) β (gaussianReal 0 1) h))) := by
  rfl

/-- Characterization of `ProbabilityTheory.EAGraphLocalWeakConvergenceConjecture`. -/
theorem eaGraphLocalWeakConvergenceConjecture_iff :
    EAGraphLocalWeakConvergenceConjecture ↔
      ∀ {β d : ℝ} (_hβ : 0 < β) (hd : 0 < d),
        ENNReal.ofReal d < eaCondThreshold β → ∀ {h : ℕ}, 0 < h →
        Filter.Tendsto (fun n : ℕ ↦ eaGraphExpectedSphereTV d β n h) Filter.atTop
          (nhds (gwSpinGlassExpectedTV (poissonMeasure ⟨d, hd.le⟩) β (gaussianReal 0 1) h)) := by
  rfl

/-- **Gaussian Diluted Edwards–Anderson Supercritical Reconstruction Transfer Conjecture**:
extension of the supercritical tree-to-graph reconstruction transfer of Coja-Oghlan, Efthymiou,
Jaafari, Kang & Kapetanopoulos (2018, *Commun. Math. Phys.* 359, 603–698, Corollary 1.5 — proved
there for finite strictly positive weight sets $\Psi$, the Bethe variational condensation
threshold, and `Filter.limsup` over $n$) to the diluted Edwards–Anderson model on $G(n, d/n)$ with
continuous unbounded standard Gaussian couplings $\mathcal{N}(0, 1)$, real-analyticity condensation
threshold `eaCondThreshold`, and `Filter.liminf`-based `EAGraphReconstruction`. -/
def EAGraphSupercriticalTransferConjecture : Prop :=
  ∀ {β d : ℝ} (_hβ : 0 < β) (hd : 0 < d),
    eaCondThreshold β < ENNReal.ofReal d →
    GWSpinGlassReconstruction (poissonMeasure ⟨d, hd.le⟩) β (gaussianReal 0 1) →
    EAGraphReconstruction d β

/-- Definitional unfolding of `ProbabilityTheory.EAGraphSupercriticalTransferConjecture`. -/
theorem eaGraphSupercriticalTransferConjecture_def :
    EAGraphSupercriticalTransferConjecture =
      (∀ {β d : ℝ} (_hβ : 0 < β) (hd : 0 < d),
        eaCondThreshold β < ENNReal.ofReal d →
        GWSpinGlassReconstruction (poissonMeasure ⟨d, hd.le⟩) β (gaussianReal 0 1) →
        EAGraphReconstruction d β) := by rfl

/-- Characterization of `ProbabilityTheory.EAGraphSupercriticalTransferConjecture`. -/
theorem eaGraphSupercriticalTransferConjecture_iff :
    EAGraphSupercriticalTransferConjecture ↔
      ∀ {β d : ℝ} (_hβ : 0 < β) (hd : 0 < d),
        eaCondThreshold β < ENNReal.ofReal d →
        GWSpinGlassReconstruction (poissonMeasure ⟨d, hd.le⟩) β (gaussianReal 0 1) →
        EAGraphReconstruction d β := by rfl

end Pillars

/-! ### 3. Conditional threshold corollaries for the diluted Edwards–Anderson model -/

section Corollaries

/-- Upper bound $d_{\mathrm{recon}}(\beta) \le d_{\mathrm{cond}}(\beta)$ from supercritical
$\mathrm{Poisson}(d)$ Galton–Watson reconstruction under
`ProbabilityTheory.EAGraphSupercriticalTransferConjecture`. -/
theorem eaGraphReconThreshold_le_eaCondThreshold_of_poisson_recon
    (htransfer : EAGraphSupercriticalTransferConjecture) {β : ℝ} (hβ : 0 < β)
    (hrecon : ∀ (d : ℝ) (hd : 0 < d), eaThreshold β < ENNReal.ofReal d →
      GWSpinGlassReconstruction (poissonMeasure ⟨d, hd.le⟩) β (gaussianReal 0 1)) :
    eaGraphReconThreshold β ≤ eaCondThreshold β := by
  have hcond : eaCondThreshold β = eaThreshold β :=
    guerraToninelli_diluted_spinGlass_condensation hβ
  have hlt_top : eaThreshold β < ⊤ := eaThreshold_lt_top hβ
  rw [hcond, eaGraphReconThreshold_def]
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hd : 0 < (eaThreshold β).toReal + (ε : ℝ) :=
    add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε
  have hgt : eaThreshold β < ENNReal.ofReal ((eaThreshold β).toReal + (ε : ℝ)) := by
    nth_rw 1 [← ENNReal.ofReal_toReal hlt_top.ne]
    rw [ENNReal.ofReal_lt_ofReal_iff hd]
    exact lt_add_of_pos_right _ hε
  have hgt_cond : eaCondThreshold β < ENNReal.ofReal ((eaThreshold β).toReal + (ε : ℝ)) :=
    hcond ▸ hgt
  have hgw := hrecon ((eaThreshold β).toReal + (ε : ℝ)) hd hgt
  have hrec := eaGraphSupercriticalTransferConjecture_iff.mp htransfer hβ hd hgt_cond hgw
  calc (⨅ (d : ℝ) (_ : 0 < d) (_ : EAGraphReconstruction d β), ENNReal.ofReal d)
      ≤ ENNReal.ofReal ((eaThreshold β).toReal + (ε : ℝ)) :=
        iInf₂_le_of_le ((eaThreshold β).toReal + (ε : ℝ)) hd (iInf_le _ hrec)
    _ = eaThreshold β + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (NNReal.coe_nonneg ε),
          ENNReal.ofReal_toReal hlt_top.ne, ENNReal.ofReal_coe_nnreal]

/-- Lower bound $d_{\mathrm{cond}}(\beta) \le d_{\mathrm{recon}}(\beta)$ from subcritical
$\mathrm{Poisson}(d)$ Galton–Watson non-reconstruction under
`ProbabilityTheory.EAGraphLocalWeakConvergenceConjecture`. -/
theorem eaCondThreshold_le_eaGraphReconThreshold_of_poisson_nonRecon
    (hlwc : EAGraphLocalWeakConvergenceConjecture) {β : ℝ} (hβ : 0 < β)
    (hnonrec : ∀ (d : ℝ) (hd : 0 < d), ENNReal.ofReal d < eaThreshold β →
      ¬ GWSpinGlassReconstruction (poissonMeasure ⟨d, hd.le⟩) β (gaussianReal 0 1)) :
    eaCondThreshold β ≤ eaGraphReconThreshold β := by
  have hcond : eaCondThreshold β = eaThreshold β :=
    guerraToninelli_diluted_spinGlass_condensation hβ
  rw [eaGraphReconThreshold_def]
  refine le_iInf (α := ℝ≥0∞) fun d ↦ le_iInf (α := ℝ≥0∞) fun hd ↦
    le_iInf (α := ℝ≥0∞) fun hrec ↦ ?_
  by_contra! hdlt
  have hlt_ea : ENNReal.ofReal d < eaThreshold β := hcond ▸ hdlt
  have htend : ∀ h : ℕ, 0 < h →
      Filter.Tendsto (fun n : ℕ ↦ eaGraphExpectedSphereTV d β n h) Filter.atTop
        (nhds (gwSpinGlassExpectedTV (poissonMeasure ⟨d, hd.le⟩) β (gaussianReal 0 1) h)) :=
    fun _ hh ↦ eaGraphLocalWeakConvergenceConjecture_iff.mp hlwc hβ hd hdlt hh
  have hliminf : (fun h : ℕ ↦ Filter.liminf
      (fun n : ℕ ↦ eaGraphExpectedSphereTV d β n h) Filter.atTop) =ᶠ[Filter.atTop]
      gwSpinGlassExpectedTV (poissonMeasure ⟨d, hd.le⟩) β (gaussianReal 0 1) :=
    Filter.eventually_atTop.mpr ⟨1, fun h hh ↦ (htend h hh).liminf_eq⟩
  have hgw : GWSpinGlassReconstruction (poissonMeasure ⟨d, hd.le⟩) β (gaussianReal 0 1) := by
    rw [gwSpinGlassReconstruction_iff, ← Filter.limsup_congr hliminf]
    exact (eaGraphReconstruction_iff d β).mp hrec
  exact hnonrec d hd hlt_ea hgw

/-- Coincidence $d_{\mathrm{cond}}(\beta) = d_{\mathrm{recon}}(\beta)$ from subcritical and
supercritical $\mathrm{Poisson}(d)$ Galton–Watson phase transition behavior under
`ProbabilityTheory.EAGraphLocalWeakConvergenceConjecture` and
`ProbabilityTheory.EAGraphSupercriticalTransferConjecture`. -/
theorem eaCondThreshold_eq_eaGraphReconThreshold_of_poisson
    (hlwc : EAGraphLocalWeakConvergenceConjecture)
    (htransfer : EAGraphSupercriticalTransferConjecture) {β : ℝ} (hβ : 0 < β)
    (hnonrec : ∀ (d : ℝ) (hd : 0 < d), ENNReal.ofReal d < eaThreshold β →
      ¬ GWSpinGlassReconstruction (poissonMeasure ⟨d, hd.le⟩) β (gaussianReal 0 1))
    (hrecon : ∀ (d : ℝ) (hd : 0 < d), eaThreshold β < ENNReal.ofReal d →
      GWSpinGlassReconstruction (poissonMeasure ⟨d, hd.le⟩) β (gaussianReal 0 1)) :
    eaCondThreshold β = eaGraphReconThreshold β :=
  le_antisymm
    (eaCondThreshold_le_eaGraphReconThreshold_of_poisson_nonRecon hlwc hβ hnonrec)
    (eaGraphReconThreshold_le_eaCondThreshold_of_poisson_recon htransfer hβ hrecon)

end Corollaries

end ProbabilityTheory
