module

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.Probability.ConvexOrder.MultidimStrassen
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Basic
public import TauCeti.Probability.Kernel.ProbabilityMeasure

import PaperLib.MeasureTheory.Constructions.BergeMaximum
import PaperLib.MeasureTheory.Constructions.SuslinProbability
import PaperLib.MeasureTheory.OptimalTransport.MeasurablePlanSelection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.OptimalTransport.Compactness

/-!
# Measurable Selection of Martingale Couplings and Martingale Markov Kernels

This module develops measurable selection of one-step martingale couplings on finite-dimensional
real inner product spaces (building on `PaperLib.Probability.ConvexOrder.MultidimStrassen` and
`PaperLib.MeasureTheory.OptimalTransport.MeasurablePlanSelection`, following Leskelä–Vihola
2017):

1. **Fiber compactness and Effros measurability**: for any measurable marginal family
   $\omega \mapsto (\mu_\omega, \nu_\omega) \in \mathcal{P}(E) \times \mathcal{P}(E)$ with
   finite first moments, the martingale coupling fiber
   $M(\omega) = \{\pi \in \mathcal{P}(E \times E) \mid
   \mathrm{IsMartingaleCouplingMeasure}(\pi, \mu_\omega, \nu_\omega)\}$ is compact and
   Effros-measurable in $\omega$. The proof tests against a countable dense family of bounded
   continuous compactly supported tent functions paired with an orthonormal basis, uses
   uniform tail-retraction approximation together with upper hemicontinuity of the coupling
   correspondence, and recovers full cylinder set-integral equality via the $\pi$-$\lambda$
   theorem.
2. **Measurable martingale coupling selection**: whenever $\mu_\omega \preceq_{\mathrm{cx}}
   \nu_\omega$ for every $\omega \in \Omega$, multidimensional Strassen's theorem makes $M(\omega)$
   nonempty, and Kuratowski–Ryll-Nardzewski selection produces a Borel measurable map
   $\pi : \Omega \to \mathcal{P}(E \times E)$ and a Markov kernel
   `ProbabilityTheory.martingaleCouplingKernel` realizing a martingale coupling between
   $\kappa_1(\omega)$ and $\kappa_2(\omega)$ for every $\omega \in \Omega$.
3. **Non-vacuity and sharpness witnesses**: an explicit symmetric two-point Markov kernel family on
   $[0, 1]$ into $\mathbb{R}^2$ admitting a nontrivial martingale coupling kernel, together with a
   negative witness when convex order fails at a parameter value.

## Main declarations

* `ProbabilityTheory.isCompact_setOfPred_isMartingaleCouplingMeasure`,
  `ProbabilityTheory.isClosed_setOfPred_isMartingaleCouplingMeasure`,
  `ProbabilityTheory.isEffrosMeasurable_setOfPred_isMartingaleCouplingMeasure`: compactness,
  closedness, and Effros measurability of the set-valued martingale coupling correspondence.
* `ProbabilityTheory.exists_measurable_isMartingaleCouplingMeasure`,
  `ProbabilityTheory.exists_measurable_isMartingaleCouplingMeasure_pair`,
  `ProbabilityTheory.measurableMartingaleCoupling`,
  `ProbabilityTheory.measurableMartingaleCoupling_def`,
  `ProbabilityTheory.measurableMartingaleCoupling_measurable`,
  `ProbabilityTheory.measurableMartingaleCoupling_isMartingaleCouplingMeasure`: measurable
  selection of martingale couplings as maps into `ProbabilityMeasure (E × E)`.
* `ProbabilityTheory.exists_martingaleCouplingKernel`,
  `ProbabilityTheory.martingaleCouplingKernel`,
  `ProbabilityTheory.martingaleCouplingKernel_def`,
  `ProbabilityTheory.martingaleCouplingKernel_apply`,
  `ProbabilityTheory.isMarkovKernel_martingaleCouplingKernel`,
  `ProbabilityTheory.martingaleCouplingKernel_isMartingaleCouplingMeasure`,
  `ProbabilityTheory.martingaleCouplingKernel_fst`,
  `ProbabilityTheory.martingaleCouplingKernel_snd`: measurable martingale coupling Markov kernel for
  two Markov kernels in pointwise convex order.
* `ProbabilityTheory.exists_ne_martingaleCouplingKernel_Icc`,
  `ProbabilityTheory.exists_not_exists_martingaleCouplingKernel_Icc`: non-vacuity and sharpness
  witnesses over `[0, 1]`.
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction

namespace ProbabilityTheory

/-! ### Auxiliary radial cutoff, retraction, and countable test families -/

section AuxiliaryGeometry

private def mmsRadialRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (y : E) : E :=
  (r / max r ‖y‖) • y

private lemma continuous_mmsRadialRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) : Continuous (mmsRadialRetract r : E → E) := by
  unfold mmsRadialRetract
  refine (continuous_const.div (continuous_const.max continuous_norm) ?_).smul continuous_id
  intro y
  exact (hr.trans_le (le_max_left r ‖y‖)).ne'

private lemma norm_mmsRadialRetract_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (y : E) :
    ‖mmsRadialRetract r y‖ ≤ r := by
  rw [mmsRadialRetract, norm_smul, Real.norm_of_nonneg
    (div_nonneg hr.le (hr.le.trans (le_max_left r ‖y‖)))]
  rcases le_total ‖y‖ r with hy | hy
  · rw [max_eq_left hy, div_self hr.ne', one_mul]
    exact hy
  · have hy_pos : 0 < ‖y‖ := hr.trans_le hy
    rw [max_eq_right hy, div_mul_cancel₀ r hy_pos.ne']

private lemma norm_sub_mmsRadialRetract_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (y : E) :
    ‖y - mmsRadialRetract r y‖ = max (‖y‖ - r) 0 := by
  rw [mmsRadialRetract]
  rcases le_total ‖y‖ r with hy | hy
  · rw [max_eq_left hy, div_self hr.ne', one_smul, sub_self, norm_zero,
      max_eq_right (sub_nonpos.mpr hy)]
  · have hy_pos : 0 < ‖y‖ := hr.trans_le hy
    have hsub : y - (r / max r ‖y‖) • y = ((‖y‖ - r) / ‖y‖) • y := by
      rw [max_eq_right hy, sub_div, div_self hy_pos.ne', sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hy) hy_pos.le),
      div_mul_cancel₀ _ hy_pos.ne', max_eq_left (sub_nonneg.mpr hy)]

private def mmsRadialCutoff {E : Type*} [NormedAddCommGroup E] (n : ℕ) (x : E) : ℝ :=
  max 0 (min 1 ((n : ℝ) + 1 - ‖x‖))

private lemma continuous_mmsRadialCutoff {E : Type*} [NormedAddCommGroup E] (n : ℕ) :
    Continuous (mmsRadialCutoff n : E → ℝ) := by
  unfold mmsRadialCutoff; fun_prop

private lemma mmsRadialCutoff_nonneg {E : Type*} [NormedAddCommGroup E] (n : ℕ) (x : E) :
    0 ≤ mmsRadialCutoff n x :=
  le_max_left 0 _

private lemma mmsRadialCutoff_le_one {E : Type*} [NormedAddCommGroup E] (n : ℕ) (x : E) :
    mmsRadialCutoff n x ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private lemma mmsRadialCutoff_eq_zero_of_lt {E : Type*} [NormedAddCommGroup E] (n : ℕ) {x : E}
    (hx : (n : ℝ) + 1 < ‖x‖) : mmsRadialCutoff n x = 0 := by
  unfold mmsRadialCutoff
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma tendsto_mmsRadialCutoff {E : Type*} [NormedAddCommGroup E] (x : E) :
    Tendsto (fun n : ℕ ↦ mmsRadialCutoff n x) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  have hle : ‖x‖ ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  dsimp only [mmsRadialCutoff]
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private def ballSet {E : Type*} [NormedAddCommGroup E] (u : ℕ → E)
    (s : Finset (ℕ × ℕ)) : Set E :=
  ⋂ p ∈ s, Metric.ball (u p.1) (((p.2 : ℝ) + 1)⁻¹)

private lemma isOpen_ballSet {E : Type*} [NormedAddCommGroup E] (u : ℕ → E)
    (s : Finset (ℕ × ℕ)) : IsOpen (ballSet u s) :=
  s.finite_toSet.isOpen_biInter fun _ _ ↦ Metric.isOpen_ball

private lemma ballSet_empty {E : Type*} [NormedAddCommGroup E] (u : ℕ → E) :
    ballSet u ∅ = Set.univ := by
  simp [ballSet]

private lemma ballSet_union {E : Type*} [NormedAddCommGroup E] (u : ℕ → E)
    (s t : Finset (ℕ × ℕ)) :
    ballSet u s ∩ ballSet u t = ballSet u (s ∪ t) := by
  ext x
  simp [ballSet, Finset.mem_union, or_imp, forall_and]

private lemma borel_eq_generateFrom_ballSet {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {u : ℕ → E} (hu : DenseRange u) :
    borel E = MeasurableSpace.generateFrom (Set.range (ballSet u)) := by
  let B₀ : Set (Set E) :=
    {U : Set E | ∃ (k m : ℕ), U = Metric.ball (u k) (((m : ℝ) + 1)⁻¹)}
  have hB₀_basis : TopologicalSpace.IsTopologicalBasis B₀ := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro U ⟨k, m, rfl⟩
      exact Metric.isOpen_ball
    · intro x U hxU hU
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
      obtain ⟨m, hm⟩ := exists_nat_gt (2 / r)
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hr_lt : 2 * ((m : ℝ) + 1)⁻¹ < r := by
        have h1 : 2 < (m : ℝ) * r := (div_lt_iff₀ hr).mp hm
        rw [← div_eq_mul_inv, div_lt_iff₀ hm_pos]
        nlinarith
      have hrad_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := inv_pos.mpr hm_pos
      obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hu x (((m : ℝ) + 1)⁻¹) hrad_pos
      refine ⟨Metric.ball (u k) (((m : ℝ) + 1)⁻¹), ⟨k, m, rfl⟩, ?_, fun y hy ↦ hball ?_⟩
      · simpa only [Metric.mem_ball, dist_comm] using hk
      · rw [Metric.mem_ball] at hy ⊢
        calc dist y x ≤ dist y (u k) + dist (u k) x := dist_triangle _ _ _
          _ = dist y (u k) + dist x (u k) := by rw [dist_comm (u k) x]
          _ < ((m : ℝ) + 1)⁻¹ + ((m : ℝ) + 1)⁻¹ := add_lt_add hy hk
          _ = 2 * ((m : ℝ) + 1)⁻¹ := by ring
          _ < r := hr_lt
  have hB₀_sub : B₀ ⊆ Set.range (ballSet u) := by
    rintro U ⟨k, m, rfl⟩
    refine ⟨{(k, m)}, ?_⟩
    simp [ballSet]
  have hgen_le : MeasurableSpace.generateFrom B₀ ≤
      MeasurableSpace.generateFrom (Set.range (ballSet u)) :=
    MeasurableSpace.generateFrom_mono hB₀_sub
  have hgen_ge : MeasurableSpace.generateFrom (Set.range (ballSet u)) ≤ borel E := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro U ⟨s, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom (isOpen_ballSet u s)
  exact le_antisymm (hB₀_basis.borel_eq_generateFrom.symm ▸ hgen_le) hgen_ge

private def tentProd {E : Type*} [NormedAddCommGroup E] (u : ℕ → E)
    (s : Finset (ℕ × ℕ)) (N : ℕ) (x : E) : ℝ :=
  mmsRadialCutoff N x *
    ∏ p ∈ s, min 1 (((N : ℝ) + 1) * max (((p.2 : ℝ) + 1)⁻¹ - dist x (u p.1)) 0)

private lemma continuous_tentProd {E : Type*} [NormedAddCommGroup E] (u : ℕ → E)
    (s : Finset (ℕ × ℕ)) (N : ℕ) : Continuous (tentProd u s N) := by
  unfold tentProd
  refine (continuous_mmsRadialCutoff N).mul ?_
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert p s hp ih =>
    have hhead : Continuous (fun x : E ↦
        min 1 (((N : ℝ) + 1) * max (((p.2 : ℝ) + 1)⁻¹ - dist x (u p.1)) 0)) := by fun_prop
    simp_rw [Finset.prod_insert hp]
    exact hhead.mul ih

private lemma tentProd_nonneg {E : Type*} [NormedAddCommGroup E] (u : ℕ → E)
    (s : Finset (ℕ × ℕ)) (N : ℕ) (x : E) : 0 ≤ tentProd u s N x := by
  refine mul_nonneg (mmsRadialCutoff_nonneg N x) (Finset.prod_nonneg fun p _ ↦ ?_)
  exact le_min zero_le_one (mul_nonneg (by positivity) (le_max_right _ 0))

private lemma tentProd_le_one {E : Type*} [NormedAddCommGroup E] (u : ℕ → E)
    (s : Finset (ℕ × ℕ)) (N : ℕ) (x : E) : tentProd u s N x ≤ 1 := by
  have hprod_nn : 0 ≤ ∏ p ∈ s,
      min (1 : ℝ) (((N : ℝ) + 1) * max (((p.2 : ℝ) + 1)⁻¹ - dist x (u p.1)) 0) :=
    Finset.prod_nonneg fun p _ ↦ le_min zero_le_one (mul_nonneg (by positivity) (le_max_right _ 0))
  have hprod_le : ∏ p ∈ s,
      min (1 : ℝ) (((N : ℝ) + 1) * max (((p.2 : ℝ) + 1)⁻¹ - dist x (u p.1)) 0) ≤ 1 :=
    Finset.prod_le_one₀
      (fun p _ ↦ le_min zero_le_one (mul_nonneg (by positivity) (le_max_right _ 0)))
      (fun _ _ ↦ min_le_left 1 _)
  exact (mul_le_of_le_one_left hprod_nn (mmsRadialCutoff_le_one N x)).trans hprod_le

private lemma tentProd_eq_zero_of_lt {E : Type*} [NormedAddCommGroup E] (u : ℕ → E)
    (s : Finset (ℕ × ℕ)) (N : ℕ) {x : E} (hx : (N : ℝ) + 1 < ‖x‖) :
    tentProd u s N x = 0 := by
  rw [tentProd, mmsRadialCutoff_eq_zero_of_lt N hx, zero_mul]

private lemma tendsto_tentProd {E : Type*} [NormedAddCommGroup E] (u : ℕ → E)
    (s : Finset (ℕ × ℕ)) (x : E) :
    Tendsto (fun N : ℕ ↦ tentProd u s N x) atTop
      (𝓝 ((ballSet u s).indicator (fun _ ↦ (1 : ℝ)) x)) := by
  by_cases hx : x ∈ ballSet u s
  · rw [Set.indicator_of_mem hx]
    have hfac : ∀ p ∈ s, ∃ N₀ : ℕ, ∀ N ≥ N₀,
        min (1 : ℝ) (((N : ℝ) + 1) * max (((p.2 : ℝ) + 1)⁻¹ - dist x (u p.1)) 0) = 1 := by
      intro p hp
      have hdist : dist x (u p.1) < ((p.2 : ℝ) + 1)⁻¹ := by
        simpa [ballSet] using Set.mem_iInter₂.mp hx p hp
      have hpos : 0 < ((p.2 : ℝ) + 1)⁻¹ - dist x (u p.1) := sub_pos.mpr hdist
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((((p.2 : ℝ) + 1)⁻¹ - dist x (u p.1))⁻¹)
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hN1 : (((p.2 : ℝ) + 1)⁻¹ - dist x (u p.1))⁻¹ ≤ (N : ℝ) + 1 := by
        have hN_cast : (((p.2 : ℝ) + 1)⁻¹ - dist x (u p.1))⁻¹ ≤ (N : ℝ) :=
          hN₀.trans (Nat.cast_le.mpr hN)
        linarith
      have hge1 : 1 ≤ ((N : ℝ) + 1) * (((p.2 : ℝ) + 1)⁻¹ - dist x (u p.1)) :=
        (inv_le_iff_one_le_mul₀ hpos).mp hN1
      rw [max_eq_left hpos.le, min_eq_left hge1]
    have hprod_ev : ∃ Nmax : ℕ, ∀ N ≥ Nmax,
        ∏ p ∈ s, min (1 : ℝ) (((N : ℝ) + 1) * max (((p.2 : ℝ) + 1)⁻¹ - dist x (u p.1)) 0) = 1 := by
      classical
      clear hx
      induction s using Finset.induction with
      | empty => exact ⟨0, fun _ _ ↦ by simp⟩
      | @insert p s hp ih =>
        obtain ⟨N₁, hN₁⟩ := hfac p (Finset.mem_insert_self p s)
        obtain ⟨N₂, hN₂⟩ := ih (fun q hq ↦ hfac q (Finset.mem_insert_of_mem hq))
        refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
        rw [Finset.prod_insert hp, hN₁ N ((le_max_left N₁ N₂).trans hN),
          hN₂ N ((le_max_right N₁ N₂).trans hN), one_mul]
    obtain ⟨Nmax, hNmax⟩ := hprod_ev
    have hprod :
        Tendsto (fun N : ℕ ↦
          ∏ p ∈ s, min (1 : ℝ) (((N : ℝ) + 1) * max (((p.2 : ℝ) + 1)⁻¹ - dist x (u p.1)) 0))
          atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨Nmax, fun N hN ↦ (hNmax N hN).symm⟩)
    simpa only [tentProd, one_mul] using (tendsto_mmsRadialCutoff x).mul hprod
  · rw [Set.indicator_of_notMem hx]
    simp only [ballSet, Set.mem_iInter, not_forall, Metric.mem_ball, not_lt] at hx
    obtain ⟨p, hp, hdist⟩ := hx
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun N ↦ ?_)
    have hzero :
        min (1 : ℝ) (((N : ℝ) + 1) * max (((p.2 : ℝ) + 1)⁻¹ - dist x (u p.1)) 0) = 0 := by
      rw [max_eq_right (sub_nonpos.mpr hdist), mul_zero, min_eq_right zero_le_one]
    have hprod0 :
        ∏ q ∈ s, min (1 : ℝ) (((N : ℝ) + 1) * max (((q.2 : ℝ) + 1)⁻¹ - dist x (u q.1)) 0) = 0 :=
      Finset.prod_eq_zero hp hzero
    dsimp only
    rw [tentProd, hprod0, mul_zero]

end AuxiliaryGeometry

/-! ### Countable test-field characterization and fiber compactness -/

section TestFamilyAndCompactness

private noncomputable def mmsTestField {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ℕ → E) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (k : ℕ) (x : E) : E :=
  match Encodable.decode (α := Finset (ℕ × ℕ) × ℕ × Fin (Module.finrank ℝ E)) k with
  | none => 0
  | some (s, N, j) => tentProd u s N x • b j

private lemma mmsTestField_continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ℕ → E) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (k : ℕ) : Continuous (mmsTestField u b k) := by
  unfold mmsTestField
  cases Encodable.decode (α := Finset (ℕ × ℕ) × ℕ × Fin (Module.finrank ℝ E)) k with
  | none => exact continuous_zero
  | some a => exact (continuous_tentProd u a.1 a.2.1).smul continuous_const

private lemma mmsTestField_norm_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ℕ → E) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (k : ℕ) (x : E) : ‖mmsTestField u b k x‖ ≤ 1 := by
  unfold mmsTestField
  cases Encodable.decode (α := Finset (ℕ × ℕ) × ℕ × Fin (Module.finrank ℝ E)) k with
  | none => simp
  | some a =>
    rw [norm_smul, Real.norm_of_nonneg (tentProd_nonneg u a.1 a.2.1 x),
      b.orthonormal.1 a.2.2, mul_one]
    exact tentProd_le_one u a.1 a.2.1 x

private lemma exists_radius_mmsTestField_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℕ → E)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (k : ℕ) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ x : E, R₀ < ‖x‖ → mmsTestField u b k x = 0 := by
  unfold mmsTestField
  cases Encodable.decode (α := Finset (ℕ × ℕ) × ℕ × Fin (Module.finrank ℝ E)) k with
  | none => exact ⟨0, le_rfl, fun _ _ ↦ rfl⟩
  | some a =>
    refine ⟨(a.2.1 : ℝ) + 1, by positivity, fun x hx ↦ ?_⟩
    dsimp only
    rw [tentProd_eq_zero_of_lt u a.1 a.2.1 hx, zero_smul]

private lemma integrable_inner_mmsTestField {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (u : ℕ → E) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    {π : Measure (E × E)} {μ ν : Measure E} [IsProbabilityMeasure μ]
    (hπ : TauCeti.IsCoupling π μ ν) (hν : Integrable (id : E → E) ν) (k : ℕ) :
    Integrable (fun p : E × E ↦ ⟪mmsTestField u b k p.1, p.2 - p.1⟫) π := by
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  obtain ⟨R₀, hR₀_nn, hR₀⟩ := exists_radius_mmsTestField_eq_zero u b k
  have hcont : Continuous (fun p : E × E ↦ ⟪mmsTestField u b k p.1, p.2 - p.1⟫) :=
    ((mmsTestField_continuous u b k).comp continuous_fst).inner (continuous_snd.sub continuous_fst)
  refine ((hπ.integrable_comp_snd hν.norm).add
    (integrable_const R₀)).mono' hcont.aestronglyMeasurable (ae_of_all π fun p ↦ ?_)
  rw [Real.norm_eq_abs, inner_sub_right]
  have h1 : |⟪mmsTestField u b k p.1, p.2⟫| ≤ ‖p.2‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (mmsTestField_norm_le_one u b k p.1))
  have h2 : |⟪mmsTestField u b k p.1, p.1⟫| ≤ R₀ := by
    rcases le_or_gt ‖p.1‖ R₀ with hp | hp
    · exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (mmsTestField_norm_le_one u b k p.1)).trans hp)
    · rw [hR₀ p.1 hp, inner_zero_left, abs_zero]
      exact hR₀_nn
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private noncomputable def mmsTestField_trunc_bcf {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℕ → E)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (k R : ℕ) : (E × E) →ᵇ ℝ :=
  let r : ℝ := (R : ℝ) + 1
  have hr : 0 < r := by positivity
  let R₀ : ℝ := (exists_radius_mmsTestField_eq_zero u b k).choose
  have hR₀_spec := (exists_radius_mmsTestField_eq_zero u b k).choose_spec
  { toFun := fun p ↦ ⟪mmsTestField u b k p.1, mmsRadialRetract r p.2 - p.1⟫
    continuous_toFun := ((mmsTestField_continuous u b k).comp continuous_fst).inner
      (((continuous_mmsRadialRetract hr).comp continuous_snd).sub continuous_fst)
    map_bounded' := ⟨2 * (r + R₀), fun p q ↦ by
      have hbd : ∀ z : E × E, |⟪mmsTestField u b k z.1, mmsRadialRetract r z.2 - z.1⟫| ≤ r + R₀ :=
        fun z ↦ by
          rw [inner_sub_right]
          have h1 : |⟪mmsTestField u b k z.1, mmsRadialRetract r z.2⟫| ≤ r :=
            (abs_real_inner_le_norm _ _).trans
              ((mul_le_of_le_one_left (norm_nonneg _) (mmsTestField_norm_le_one u b k z.1)).trans
                (norm_mmsRadialRetract_le hr z.2))
          have h2 : |⟪mmsTestField u b k z.1, z.1⟫| ≤ R₀ := by
            rcases le_or_gt ‖z.1‖ R₀ with hz | hz
            · exact (abs_real_inner_le_norm _ _).trans
                ((mul_le_of_le_one_left (norm_nonneg _)
                  (mmsTestField_norm_le_one u b k z.1)).trans hz)
            · rw [hR₀_spec.2 z.1 hz, inner_zero_left, abs_zero]
              exact hR₀_spec.1
          exact (abs_sub _ _).trans (add_le_add h1 h2)
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith [hbd p, hbd q])⟩ }

private lemma abs_sub_integral_mmsTestField_trunc_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (u : ℕ → E) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    {π : Measure (E × E)} {μ ν : Measure E} [IsProbabilityMeasure μ]
    (hπ : TauCeti.IsCoupling π μ ν) (hν : Integrable (id : E → E) ν) (k R : ℕ) :
    |(∫ p, ⟪mmsTestField u b k p.1, p.2 - p.1⟫ ∂π) -
        (∫ p, mmsTestField_trunc_bcf u b k R p ∂π)| ≤
      ∫ y : E, max (‖y‖ - ((R : ℝ) + 1)) 0 ∂ν := by
  let r : ℝ := (R : ℝ) + 1
  have hr : 0 < r := by positivity
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hπ.isProbabilityMeasure_right
  have hf1 : Integrable (fun p : E × E ↦ ⟪mmsTestField u b k p.1, p.2 - p.1⟫) π :=
    integrable_inner_mmsTestField u b hπ hν k
  have hf2 : Integrable (mmsTestField_trunc_bcf u b k R) π :=
    (mmsTestField_trunc_bcf u b k R).integrable π
  have htail_cont : Continuous (fun y : E ↦ max (‖y‖ - r) 0) := by fun_prop
  have htail_ν : Integrable (fun y : E ↦ max (‖y‖ - r) 0) ν :=
    hν.norm.mono' htail_cont.aestronglyMeasurable (ae_of_all ν fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by dsimp only [id_eq]; linarith) (norm_nonneg y))
  have htail_π : Integrable (fun p : E × E ↦ max (‖p.2‖ - r) 0) π :=
    hπ.integrable_comp_snd htail_ν
  rw [← integral_sub hf1 hf2]
  refine abs_integral_le_integral_abs.trans ((integral_mono (hf1.sub hf2).abs htail_π fun p ↦ ?_
    ).trans_eq ?_)
  · have hdiff :
        ⟪mmsTestField u b k p.1, p.2 - p.1⟫ - mmsTestField_trunc_bcf u b k R p =
          ⟪mmsTestField u b k p.1, p.2 - mmsRadialRetract r p.2⟫ := by
      dsimp only [mmsTestField_trunc_bcf, BoundedContinuousFunction.coe_mk]
      rw [← inner_sub_right, sub_sub_sub_cancel_right]
    dsimp only [Pi.sub_apply]
    rw [hdiff]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (mmsTestField_norm_le_one u b k p.1)).trans
        (norm_sub_mmsRadialRetract_eq hr p.2).le)
  · exact hπ.integral_comp_snd htail_cont.aestronglyMeasurable

private lemma continuousOn_integral_inner_mmsTestField {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (u : ℕ → E) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    {μ ν : Measure E} [IsProbabilityMeasure μ] (hν : Integrable (id : E → E) ν) (k : ℕ) :
    ContinuousOn
      (fun π : ProbabilityMeasure (E × E) ↦
        ∫ p, ⟪mmsTestField u b k p.1, p.2 - p.1⟫ ∂π.toMeasure)
      {π : ProbabilityMeasure (E × E) | TauCeti.IsCoupling π.toMeasure μ ν} := by
  set C : Set (ProbabilityMeasure (E × E)) :=
    {π : ProbabilityMeasure (E × E) | TauCeti.IsCoupling π.toMeasure μ ν}
  set J : ProbabilityMeasure (E × E) → ℝ :=
    fun π ↦ ∫ p, ⟪mmsTestField u b k p.1, p.2 - p.1⟫ ∂π.toMeasure
  have htail_lim :
      Tendsto (fun R : ℕ ↦ ∫ y : E, max (‖y‖ - ((R : ℝ) + 1)) 0 ∂ν) atTop (𝓝 0) := by
    have hbound : ∀ (R : ℕ) (y : E), ‖max (‖y‖ - ((R : ℝ) + 1)) 0‖ ≤ ‖y‖ := fun R y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) R]) (norm_nonneg y)
    have hlim : ∀ y : E,
        Tendsto (fun R : ℕ ↦ max (‖y‖ - ((R : ℝ) + 1)) 0) atTop (𝓝 0) := fun y ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖y‖
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun R hR ↦ ?_⟩)
      have hle : ‖y‖ ≤ (R : ℝ) + 1 := by linarith [show (N : ℝ) ≤ (R : ℝ) by exact_mod_cast hR]
      exact (max_eq_right (sub_nonpos.mpr hle)).symm
    simpa using tendsto_integral_of_dominated_convergence (fun y : E ↦ ‖y‖)
      (fun R ↦ (by fun_prop :
        Continuous fun y : E ↦ max (‖y‖ - ((R : ℝ) + 1)) 0).aestronglyMeasurable)
      hν.norm (fun R ↦ ae_of_all ν (hbound R)) (ae_of_all ν hlim)
  intro π₀ hπ₀C
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR_ge⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 3) (by positivity)
  have hR := hR_ge R le_rfl
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun _ : E ↦ le_max_right _ (0 : ℝ))] at hR
  have hJn_tend :
      Tendsto (fun π : ProbabilityMeasure (E × E) ↦
        ∫ p, mmsTestField_trunc_bcf u b k R p ∂π.toMeasure)
        (𝓝[C] π₀) (𝓝 (∫ p, mmsTestField_trunc_bcf u b k R p ∂π₀.toMeasure)) :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (mmsTestField_trunc_bcf u b k R)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [Metric.tendsto_nhds.mp hJn_tend (ε / 3) (by positivity), self_mem_nhdsWithin]
    with π hπ_near hπC
  rw [Real.dist_eq] at hπ_near ⊢
  have h1 := abs_sub_integral_mmsTestField_trunc_le u b hπC hν k R
  have h2 := abs_sub_integral_mmsTestField_trunc_le u b hπ₀C hν k R
  have htri :
      |J π - J π₀| ≤
        |J π - ∫ p, mmsTestField_trunc_bcf u b k R p ∂π.toMeasure| +
        |(∫ p, mmsTestField_trunc_bcf u b k R p ∂π.toMeasure) -
          ∫ p, mmsTestField_trunc_bcf u b k R p ∂π₀.toMeasure| +
        |(∫ p, mmsTestField_trunc_bcf u b k R p ∂π₀.toMeasure) - J π₀| := by
    calc |J π - J π₀| = |(J π - ∫ p, mmsTestField_trunc_bcf u b k R p ∂π.toMeasure) +
            ((∫ p, mmsTestField_trunc_bcf u b k R p ∂π.toMeasure) -
              ∫ p, mmsTestField_trunc_bcf u b k R p ∂π₀.toMeasure) +
            ((∫ p, mmsTestField_trunc_bcf u b k R p ∂π₀.toMeasure) - J π₀)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_sub_comm (∫ p, mmsTestField_trunc_bcf u b k R p ∂π₀.toMeasure) (J π₀)] at htri
  linarith

private lemma isMartingaleCouplingMeasure_iff_forall_mmsTestField_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (u : ℕ → E) (hu : DenseRange u) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    {π : Measure (E × E)} {μ ν : Measure E} [IsProbabilityMeasure μ]
    (hμ_int : Integrable (id : E → E) μ) (hν_int : Integrable (id : E → E) ν)
    (hπ_coup : TauCeti.IsCoupling π μ ν) :
    IsMartingaleCouplingMeasure π μ ν ↔
      ∀ k : ℕ, ∫ p, ⟪mmsTestField u b k p.1, p.2 - p.1⟫ ∂π = 0 := by
  have : IsProbabilityMeasure π := hπ_coup.isProbabilityMeasure
  have hfst_int : Integrable (Prod.fst : E × E → E) π := hπ_coup.integrable_comp_fst hμ_int
  have hsnd_int : Integrable (Prod.snd : E × E → E) π := hπ_coup.integrable_comp_snd hν_int
  constructor
  · intro hmart k
    unfold mmsTestField
    cases Encodable.decode (α := Finset (ℕ × ℕ) × ℕ × Fin (Module.finrank ℝ E)) k with
    | none => simp
    | some a =>
      rcases a with ⟨s, N, j⟩
      dsimp only
      let g : E × E → ℝ := fun p ↦ ⟪b j, p.2 - p.1⟫
      have hg_int : Integrable g π := (innerSL ℝ (b j)).integrable_comp (hsnd_int.sub hfst_int)
      let posPart : E × E → ℝ := fun p ↦ max (g p) 0
      let negPart : E × E → ℝ := fun p ↦ max (-g p) 0
      have hg_cont : Continuous g := continuous_const.inner (continuous_snd.sub continuous_fst)
      have hpos_int : Integrable posPart π := hg_int.pos_part
      have hneg_int : Integrable negPart π := hg_int.neg.pos_part
      let ν₁ : Measure E := (π.withDensity fun p ↦ ENNReal.ofReal (posPart p)).map Prod.fst
      let ν₂ : Measure E := (π.withDensity fun p ↦ ENNReal.ofReal (negPart p)).map Prod.fst
      have hfin₁ : IsFiniteMeasure (π.withDensity fun p ↦ ENNReal.ofReal (posPart p)) :=
        isFiniteMeasure_withDensity_ofReal hpos_int.hasFiniteIntegral
      have hfin₂ : IsFiniteMeasure (π.withDensity fun p ↦ ENNReal.ofReal (negPart p)) :=
        isFiniteMeasure_withDensity_ofReal hneg_int.hasFiniteIntegral
      have hsplit : g = fun p ↦ posPart p - negPart p := funext fun p ↦ by
        dsimp only [posPart, negPart]
        rcases le_total 0 (g p) with hgp | hgp
        · rw [max_eq_left hgp, max_eq_right (neg_nonpos.mpr hgp), sub_zero]
        · rw [max_eq_right hgp, max_eq_left (neg_nonneg.mpr hgp), zero_sub, neg_neg]
      have hν_eq : ν₁ = ν₂ := by
        ext A hA
        have hset := hmart.isMartingaleCoupling.setIntegral_eq hA
        have hsub0 : ∫ p in A ×ˢ Set.univ, (p.2 - p.1) ∂π = 0 := by
          rw [integral_sub hsnd_int.integrableOn hfst_int.integrableOn]
          have hμ_aesm : AEStronglyMeasurable (fun x : E ↦ x) (π.map Prod.fst) := by
            rw [hπ_coup.measurePreserving_fst.map_eq]; exact hμ_int.aestronglyMeasurable
          have hfst_eq : ∫ p in A ×ˢ Set.univ, p.1 ∂π = ∫ x in A, x ∂μ := by
            rw [Set.prod_univ, ← setIntegral_map hA hμ_aesm measurable_fst.aemeasurable,
              hπ_coup.measurePreserving_fst.map_eq]
          have hsnd_eq : ∫ p in A ×ˢ Set.univ, p.2 ∂π = ∫ x in A, x ∂μ := by
            rw [Set.prod_univ, ← hset, ← Set.prod_univ, hfst_eq]
          rw [hsnd_eq, hfst_eq, sub_self]
        have hcomm : ∫ p in A ×ˢ Set.univ, g p ∂π = 0 := by
          have hsub_on : IntegrableOn (fun p : E × E ↦ p.2 - p.1) (A ×ˢ Set.univ) π :=
            hsnd_int.integrableOn.sub hfst_int.integrableOn
          have h0 : ⟪b j, ∫ p in A ×ˢ Set.univ, (p.2 - p.1) ∂π⟫ =
              ∫ p in A ×ˢ Set.univ, g p ∂π := by
            simpa only [innerSL_apply_apply] using
              ((innerSL ℝ (b j)).integral_comp_comm hsub_on).symm
          rw [← h0, hsub0, inner_zero_right]
        have hlint_eq : ∀ (q : E × E → ℝ) (hq_nn : ∀ p, 0 ≤ q p) (hq_int : Integrable q π),
            ((π.withDensity fun p ↦ ENNReal.ofReal (q p)).map Prod.fst) A =
              ENNReal.ofReal (∫ p in A ×ˢ Set.univ, q p ∂π) := fun q hq_nn hq_int ↦ by
          rw [Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA),
            ← ofReal_integral_eq_lintegral_ofReal hq_int.integrableOn
              (ae_of_all _ fun _ ↦ hq_nn _), ← Set.prod_univ]
        rw [hlint_eq posPart (fun _ ↦ le_max_right _ _) hpos_int,
          hlint_eq negPart (fun _ ↦ le_max_right _ _) hneg_int]
        congr 1
        have hsub_int :
            ∫ p in A ×ˢ Set.univ, posPart p ∂π - ∫ p in A ×ˢ Set.univ, negPart p ∂π = 0 := by
          rw [← integral_sub hpos_int.integrableOn hneg_int.integrableOn]
          simpa only [← hsplit] using hcomm
        exact sub_eq_zero.mp hsub_int
      have h_wd_int : ∀ (q : E × E → ℝ) (hq_cont : Continuous q) (hq_nn : ∀ p, 0 ≤ q p)
          (φ : E → ℝ) (hφ_cont : Continuous φ) (hφ_bd : ∀ x, ‖φ x‖ ≤ 1),
          ∫ x, φ x ∂((π.withDensity fun p ↦ ENNReal.ofReal (q p)).map Prod.fst) =
            ∫ p, φ p.1 * q p ∂π := fun q hq_cont hq_nn φ hφ_cont hφ_bd ↦ by
        rw [integral_map measurable_fst.aemeasurable hφ_cont.aestronglyMeasurable,
          integral_withDensity_eq_integral_toReal_smul hq_cont.measurable.ennreal_ofReal
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        exact integral_congr_ae (ae_of_all _ fun p ↦ by
          dsimp only; rw [ENNReal.toReal_ofReal (hq_nn p), smul_eq_mul, mul_comm])
      have hmul_pos : Integrable (fun p : E × E ↦ tentProd u s N p.1 * posPart p) π :=
        hpos_int.bdd_mul ((continuous_tentProd u s N).comp continuous_fst).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            rw [Real.norm_of_nonneg (tentProd_nonneg u s N p.1)]
            exact tentProd_le_one u s N p.1)
      have hmul_neg : Integrable (fun p : E × E ↦ tentProd u s N p.1 * negPart p) π :=
        hneg_int.bdd_mul ((continuous_tentProd u s N).comp continuous_fst).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            rw [Real.norm_of_nonneg (tentProd_nonneg u s N p.1)]
            exact tentProd_le_one u s N p.1)
      have hν_int_eq :
          ∫ x, tentProd u s N x ∂ν₁ = ∫ x, tentProd u s N x ∂ν₂ := by
        rw [hν_eq]
      rw [h_wd_int posPart (hg_cont.max continuous_const) (fun _ ↦ le_max_right _ _)
          (tentProd u s N) (continuous_tentProd u s N) (fun x ↦ by
            rw [Real.norm_of_nonneg (tentProd_nonneg u s N x)]
            exact tentProd_le_one u s N x),
        h_wd_int negPart (hg_cont.neg.max continuous_const) (fun _ ↦ le_max_right _ _)
          (tentProd u s N) (continuous_tentProd u s N) (fun x ↦ by
            rw [Real.norm_of_nonneg (tentProd_nonneg u s N x)]
            exact tentProd_le_one u s N x),
        ← sub_eq_zero, ← integral_sub hmul_pos hmul_neg] at hν_int_eq
      calc ∫ p, ⟪tentProd u s N p.1 • b j, p.2 - p.1⟫ ∂π
          = ∫ p, tentProd u s N p.1 * g p ∂π := by
            refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
            dsimp only
            rw [real_inner_smul_left]
        _ = ∫ p, (tentProd u s N p.1 * posPart p - tentProd u s N p.1 * negPart p) ∂π := by
            refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
            dsimp only
            rw [← mul_sub, ← congrFun hsplit p]
        _ = 0 := hν_int_eq
  · intro hall
    refine isMartingaleCouplingMeasure_iff_forall_setIntegral_eq.mpr
      ⟨hπ_coup, inferInstance, hμ_int, hν_int, fun A hA ↦ ?_⟩
    suffices hsub0 : ∫ p in A ×ˢ Set.univ, (p.2 - p.1) ∂π = 0 by
      rw [integral_sub hsnd_int.integrableOn hfst_int.integrableOn] at hsub0
      rw [sub_eq_zero.mp hsub0, Set.prod_univ]
      have hμ_aesm : AEStronglyMeasurable (fun x : E ↦ x) (π.map Prod.fst) := by
        rw [hπ_coup.measurePreserving_fst.map_eq]; exact hμ_int.aestronglyMeasurable
      rw [← setIntegral_map hA hμ_aesm measurable_fst.aemeasurable,
        hπ_coup.measurePreserving_fst.map_eq]
    have hcoord : ∀ j : Fin (Module.finrank ℝ E),
        ⟪b j, ∫ p in A ×ˢ Set.univ, (p.2 - p.1) ∂π⟫ = 0 := by
      intro j
      have hsub_on : IntegrableOn (fun p : E × E ↦ p.2 - p.1) (A ×ˢ Set.univ) π :=
        hsnd_int.integrableOn.sub hfst_int.integrableOn
      have hcomm : ⟪b j, ∫ p in A ×ˢ Set.univ, (p.2 - p.1) ∂π⟫ =
          ∫ p in A ×ˢ Set.univ, ⟪b j, p.2 - p.1⟫ ∂π := by
        simpa only [innerSL_apply_apply] using
          ((innerSL ℝ (b j)).integral_comp_comm hsub_on).symm
      rw [hcomm]
      let g : E × E → ℝ := fun p ↦ ⟪b j, p.2 - p.1⟫
      have hg_cont : Continuous g := continuous_const.inner (continuous_snd.sub continuous_fst)
      have hg_int : Integrable g π := (innerSL ℝ (b j)).integrable_comp (hsnd_int.sub hfst_int)
      let posPart : E × E → ℝ := fun p ↦ max (g p) 0
      let negPart : E × E → ℝ := fun p ↦ max (-g p) 0
      have hpos_int : Integrable posPart π := hg_int.pos_part
      have hneg_int : Integrable negPart π := hg_int.neg.pos_part
      let ν₁ : Measure E := (π.withDensity fun p ↦ ENNReal.ofReal (posPart p)).map Prod.fst
      let ν₂ : Measure E := (π.withDensity fun p ↦ ENNReal.ofReal (negPart p)).map Prod.fst
      have hfin₁_wd : IsFiniteMeasure (π.withDensity fun p ↦ ENNReal.ofReal (posPart p)) :=
        isFiniteMeasure_withDensity_ofReal hpos_int.hasFiniteIntegral
      have hfin₂_wd : IsFiniteMeasure (π.withDensity fun p ↦ ENNReal.ofReal (negPart p)) :=
        isFiniteMeasure_withDensity_ofReal hneg_int.hasFiniteIntegral
      have hfin₁ : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map _ Prod.fst
      have hfin₂ : IsFiniteMeasure ν₂ := Measure.isFiniteMeasure_map _ Prod.fst
      have hsplit : g = fun p ↦ posPart p - negPart p := funext fun p ↦ by
        dsimp only [posPart, negPart]
        rcases le_total 0 (g p) with hgp | hgp
        · rw [max_eq_left hgp, max_eq_right (neg_nonpos.mpr hgp), sub_zero]
        · rw [max_eq_right hgp, max_eq_left (neg_nonneg.mpr hgp), zero_sub, neg_neg]
      have hball_eq : ∀ s : Finset (ℕ × ℕ), ν₁ (ballSet u s) = ν₂ (ballSet u s) := by
        intro s
        have hseq0 : ∀ N : ℕ, ∫ p, tentProd u s N p.1 * g p ∂π = 0 := fun N ↦ by
          have hk := hall (Encodable.encode (s, N, j))
          have hdec :
              Encodable.decode (α := Finset (ℕ × ℕ) × ℕ × Fin (Module.finrank ℝ E))
                (Encodable.encode (s, N, j)) = some (s, N, j) :=
            Encodable.encodek _
          simpa only [mmsTestField, hdec, real_inner_smul_left] using hk
        have hlim :
            Tendsto (fun N : ℕ ↦ ∫ p, tentProd u s N p.1 * g p ∂π) atTop
              (𝓝 (∫ p, (ballSet u s).indicator (fun _ ↦ (1 : ℝ)) p.1 * g p ∂π)) := by
          refine tendsto_integral_of_dominated_convergence (fun p : E × E ↦ |g p|)
            (fun N ↦ (((continuous_tentProd u s N).comp continuous_fst).mul
              hg_cont).aestronglyMeasurable) hg_int.abs (fun N ↦ ae_of_all π fun p ↦ ?_)
            (ae_of_all π fun p ↦ (tendsto_tentProd u s p.1).mul_const (g p))
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tentProd_nonneg u s N p.1)]
          exact mul_le_of_le_one_left (abs_nonneg _) (tentProd_le_one u s N p.1)
        have hind0 : ∫ p, (ballSet u s).indicator (fun _ ↦ (1 : ℝ)) p.1 * g p ∂π = 0 :=
          tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
            (Eventually.of_forall fun N ↦ (hseq0 N).symm))
        have hsb_meas : MeasurableSet (ballSet u s) := (isOpen_ballSet u s).measurableSet
        have hset0 : ∫ p in ballSet u s ×ˢ Set.univ, g p ∂π = 0 := by
          rw [← integral_indicator (hsb_meas.prod MeasurableSet.univ)]
          refine (integral_congr_ae (ae_of_all π fun p ↦ ?_)).symm.trans hind0
          by_cases hp : p.1 ∈ ballSet u s
          · simp [hp]
          · simp [hp]
        have hlint_eq : ∀ (q : E × E → ℝ) (hq_nn : ∀ p, 0 ≤ q p) (hq_int : Integrable q π),
            ((π.withDensity fun p ↦ ENNReal.ofReal (q p)).map Prod.fst) (ballSet u s) =
              ENNReal.ofReal (∫ p in ballSet u s ×ˢ Set.univ, q p ∂π) :=
          fun q hq_nn hq_int ↦ by
            rw [Measure.map_apply measurable_fst hsb_meas,
              withDensity_apply _ (measurable_fst hsb_meas),
              ← ofReal_integral_eq_lintegral_ofReal hq_int.integrableOn
                (ae_of_all _ fun _ ↦ hq_nn _), ← Set.prod_univ]
        rw [hlint_eq posPart (fun _ ↦ le_max_right _ _) hpos_int,
          hlint_eq negPart (fun _ ↦ le_max_right _ _) hneg_int]
        congr 1
        have hdiff0 :
            ∫ p in ballSet u s ×ˢ Set.univ, posPart p ∂π -
              ∫ p in ballSet u s ×ˢ Set.univ, negPart p ∂π = 0 := by
          rw [← integral_sub hpos_int.integrableOn hneg_int.integrableOn]
          simpa only [← hsplit] using hset0
        exact sub_eq_zero.mp hdiff0
      have hν_eq : ν₁ = ν₂ := by
        refine ext_of_generate_finite (Set.range (ballSet u)) ?_ ?_ ?_ ?_
        · rw [BorelSpace.measurable_eq (α := E), borel_eq_generateFrom_ballSet hu]
        · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
          exact ⟨s ∪ t, (ballSet_union u s t).symm⟩
        · rintro _ ⟨s, rfl⟩
          exact hball_eq s
        · rw [← ballSet_empty u]
          exact hball_eq ∅
      have hA_eq : ν₁ A = ν₂ A := congrArg (fun m : Measure E ↦ m A) hν_eq
      have hlintA : ∀ (q : E × E → ℝ) (hq_nn : ∀ p, 0 ≤ q p) (hq_int : Integrable q π),
          ((π.withDensity fun p ↦ ENNReal.ofReal (q p)).map Prod.fst) A =
            ENNReal.ofReal (∫ p in A ×ˢ Set.univ, q p ∂π) := fun q hq_nn hq_int ↦ by
        rw [Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA),
          ← ofReal_integral_eq_lintegral_ofReal hq_int.integrableOn
            (ae_of_all _ fun _ ↦ hq_nn _), ← Set.prod_univ]
      rw [hlintA posPart (fun _ ↦ le_max_right _ _) hpos_int,
        hlintA negPart (fun _ ↦ le_max_right _ _) hneg_int] at hA_eq
      have hA_real := congrArg ENNReal.toReal hA_eq
      have hA_prod : MeasurableSet (A ×ˢ (Set.univ : Set E)) := hA.prod MeasurableSet.univ
      rw [ENNReal.toReal_ofReal (setIntegral_nonneg hA_prod fun _ _ ↦ le_max_right _ _),
        ENNReal.toReal_ofReal (setIntegral_nonneg hA_prod fun _ _ ↦ le_max_right _ _)] at hA_real
      change ∫ p in A ×ˢ Set.univ, g p ∂π = 0
      rw [hsplit, integral_sub hpos_int.integrableOn hneg_int.integrableOn, hA_real, sub_self]
    rw [← b.sum_repr' (∫ p in A ×ˢ Set.univ, (p.2 - p.1) ∂π)]
    simp [hcoord]

private lemma isClosed_and_isCompact_setOfPred_isMartingaleCouplingMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ ν : Measure E) :
    IsClosed {π : ProbabilityMeasure (E × E) | IsMartingaleCouplingMeasure π.toMeasure μ ν} ∧
      IsCompact {π : ProbabilityMeasure (E × E) | IsMartingaleCouplingMeasure π.toMeasure μ ν} := by
  let M : Set (ProbabilityMeasure (E × E)) :=
    {π | IsMartingaleCouplingMeasure π.toMeasure μ ν}
  by_cases hprob : IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν
  · obtain ⟨hμ_prob, hν_prob⟩ := hprob
    by_cases hmom : Integrable (id : E → E) μ ∧ Integrable (id : E → E) ν
    · obtain ⟨hμ_int, hν_int⟩ := hmom
      let C : Set (ProbabilityMeasure (E × E)) :=
        {π | TauCeti.IsCoupling π.toMeasure μ ν}
      have hC_comp : IsCompact C :=
        TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace ⟨μ, hμ_prob⟩ ⟨ν, hν_prob⟩
      obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq E
      let b := stdOrthonormalBasis ℝ E
      have hM_eq : M =
          C ∩ ⋂ k : ℕ, {π : ProbabilityMeasure (E × E) |
            ∫ p, ⟪mmsTestField u b k p.1, p.2 - p.1⟫ ∂π.toMeasure = 0} := by
        ext π
        simp only [M, C, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨h.isCoupling,
          (isMartingaleCouplingMeasure_iff_forall_mmsTestField_eq_zero
            u hu b hμ_int hν_int h.isCoupling).mp h⟩,
          fun ⟨hc, h0⟩ ↦
            (isMartingaleCouplingMeasure_iff_forall_mmsTestField_eq_zero
              u hu b hμ_int hν_int hc).mpr h0⟩
      let Z : Set (ProbabilityMeasure (E × E)) :=
        ⋂ k : ℕ, {π : ProbabilityMeasure (E × E) |
          ∫ p, ⟪mmsTestField u b k p.1, p.2 - p.1⟫ ∂π.toMeasure = 0}
      have hM_closed_in_C :
          IsClosed {π : C | (π : ProbabilityMeasure (E × E)) ∈ M} := by
        have hsub_eq : {π : C | (π : ProbabilityMeasure (E × E)) ∈ M} =
            ⋂ k : ℕ, {π : C |
              ∫ p, ⟪mmsTestField u b k p.1, p.2 - p.1⟫ ∂π.1.toMeasure = 0} := by
          ext ⟨π, hπC⟩
          simp [hM_eq]
        rw [hsub_eq]
        refine isClosed_iInter fun k ↦ ?_
        exact isClosed_eq
          (continuousOn_iff_continuous_domRestrict.mp
            (continuousOn_integral_inner_mmsTestField u b hν_int k))
          continuous_const
      have hM_comp : IsCompact M := by
        have himg : Subtype.val '' {π : C | (π : ProbabilityMeasure (E × E)) ∈ M} = M := by
          ext π
          simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
            exists_eq_right]
          exact ⟨fun ⟨_, hπM⟩ ↦ hπM, fun hπM ↦ ⟨hπM.isCoupling, hπM⟩⟩
        rw [← himg]
        have : CompactSpace C := isCompact_iff_compactSpace.mp hC_comp
        exact hM_closed_in_C.isCompact.image continuous_subtype_val
      exact ⟨hM_comp.isClosed, hM_comp⟩
    · have hM_empty : M = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun π hπ ↦
        hmom ⟨hπ.integrable_id_left, hπ.integrable_id_right⟩
      change IsClosed M ∧ IsCompact M
      rw [hM_empty]
      exact ⟨isClosed_empty, isCompact_empty⟩
  · have hM_empty : M = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun π hπ ↦
      hprob ⟨⟨hπ.isCoupling.measure_univ_left.trans measure_univ⟩,
        ⟨hπ.isCoupling.measure_univ_right.trans measure_univ⟩⟩
    change IsClosed M ∧ IsCompact M
    rw [hM_empty]
    exact ⟨isClosed_empty, isCompact_empty⟩

/-- For any Borel measures `μ` and `ν` on a finite-dimensional real inner product space `E`, the
set of transport-plan one-step martingale couplings `{π : ProbabilityMeasure (E × E) |
IsMartingaleCouplingMeasure π.toMeasure μ ν}` is weakly compact. -/
theorem isCompact_setOfPred_isMartingaleCouplingMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ ν : Measure E) :
    IsCompact {π : ProbabilityMeasure (E × E) | IsMartingaleCouplingMeasure π.toMeasure μ ν} :=
  (isClosed_and_isCompact_setOfPred_isMartingaleCouplingMeasure μ ν).2

/-- For any Borel measures `μ` and `ν` on a finite-dimensional real inner product space `E`, the
set of transport-plan one-step martingale couplings `{π : ProbabilityMeasure (E × E) |
IsMartingaleCouplingMeasure π.toMeasure μ ν}` is weakly closed. -/
theorem isClosed_setOfPred_isMartingaleCouplingMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ ν : Measure E) :
    IsClosed {π : ProbabilityMeasure (E × E) | IsMartingaleCouplingMeasure π.toMeasure μ ν} :=
  (isClosed_and_isCompact_setOfPred_isMartingaleCouplingMeasure μ ν).1

end TestFamilyAndCompactness

/-! ### Effros measurability and measurable martingale coupling selection -/

section EffrosAndSelection

private lemma isOptimalCoupling_zero_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} :
    TauCeti.IsOptimalCoupling (fun _ : X × Y ↦ ((0 : ℝ≥0) : ℝ≥0∞)) π μ ν ↔
      TauCeti.IsCoupling π μ ν :=
  ⟨fun h ↦ h.toIsCoupling,
    fun h ↦ TauCeti.isOptimalCoupling_iff.mpr ⟨h, fun _ _ ↦ by simp⟩⟩

private lemma upperHemicontinuous_setOfPred_isCoupling {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    UpperHemicontinuous fun q : ProbabilityMeasure E × ProbabilityMeasure E ↦
      {π : ProbabilityMeasure (E × E) |
        TauCeti.IsCoupling π.toMeasure q.1.toMeasure q.2.toMeasure} := by
  simpa only [isOptimalCoupling_zero_iff] using
    upperHemicontinuous_setOfPred_isOptimalCoupling_of_continuous_bounded
      (X := E) (Y := E) (c := fun _ ↦ (0 : ℝ≥0)) continuous_const (M := 0) (fun _ ↦ le_rfl)

/-- For any measurable families `μ, ν : Ω → ProbabilityMeasure E` with finite first moments into
a finite-dimensional real inner product Borel space `E`, the martingale coupling correspondence
`ω ↦ {π : ProbabilityMeasure (E × E) | IsMartingaleCouplingMeasure π.toMeasure (μ ω) (ν ω)}` is
Effros measurable. -/
theorem isEffrosMeasurable_setOfPred_isMartingaleCouplingMeasure
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ ν : Ω → ProbabilityMeasure E} (hμ : Measurable μ) (hν : Measurable ν)
    (hμ_int : ∀ ω, Integrable (id : E → E) (μ ω).toMeasure)
    (hν_int : ∀ ω, Integrable (id : E → E) (ν ω).toMeasure) :
    IsEffrosMeasurable fun ω : Ω ↦
      {π : ProbabilityMeasure (E × E) |
        IsMartingaleCouplingMeasure π.toMeasure (μ ω).toMeasure (ν ω).toMeasure} := by
  let P := ProbabilityMeasure (E × E)
  let mP : MetricSpace P := TopologicalSpace.completelyMetrizableMetric P
  let M : Ω → Set P := fun ω ↦
    {π : P | IsMartingaleCouplingMeasure π.toMeasure (μ ω).toMeasure (ν ω).toMeasure}
  let C : Ω → Set P := fun ω ↦
    {π : P | TauCeti.IsCoupling π.toMeasure (μ ω).toMeasure (ν ω).toMeasure}
  let C' : ProbabilityMeasure E × ProbabilityMeasure E → Set P := fun q ↦
    {π : P | TauCeti.IsCoupling π.toMeasure q.1.toMeasure q.2.toMeasure}
  have hC'_uhc : UpperHemicontinuous C' := upperHemicontinuous_setOfPred_isCoupling
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq E
  let b := stdOrthonormalBasis ℝ E
  let F : ℕ → P → ℝ := fun k π ↦ ∫ p, ⟪mmsTestField u b k p.1, p.2 - p.1⟫ ∂π.toMeasure
  let J : ℕ → ℕ → P → ℝ := fun k R π ↦ ∫ p, mmsTestField_trunc_bcf u b k R p ∂π.toMeasure
  let tail : Ω → ℕ → ℝ := fun ω R ↦ ∫ y : E, max (‖y‖ - ((R : ℝ) + 1)) 0 ∂(ν ω).toMeasure
  have hJ_cont : ∀ k R : ℕ, Continuous (J k R) := fun k R ↦
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (mmsTestField_trunc_bcf u b k R)
  have htail_lim : ∀ ω : Ω, Tendsto (tail ω) atTop (𝓝 0) := by
    intro ω
    have hbound : ∀ (R : ℕ) (y : E), ‖max (‖y‖ - ((R : ℝ) + 1)) 0‖ ≤ ‖y‖ := fun R y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) R]) (norm_nonneg y)
    have hlim : ∀ y : E,
        Tendsto (fun R : ℕ ↦ max (‖y‖ - ((R : ℝ) + 1)) 0) atTop (𝓝 0) := fun y ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖y‖
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun R hR ↦ ?_⟩)
      have hle : ‖y‖ ≤ (R : ℝ) + 1 := by linarith [show (N : ℝ) ≤ (R : ℝ) by exact_mod_cast hR]
      exact (max_eq_right (sub_nonpos.mpr hle)).symm
    simpa [tail] using tendsto_integral_of_dominated_convergence (fun y : E ↦ ‖y‖)
      (fun R ↦ (by fun_prop :
        Continuous fun y : E ↦ max (‖y‖ - ((R : ℝ) + 1)) 0).aestronglyMeasurable)
      (hν_int ω).norm (fun R ↦ ae_of_all (ν ω).toMeasure (hbound R))
      (ae_of_all (ν ω).toMeasure hlim)
  have htail_meas : ∀ R : ℕ, Measurable (fun ω ↦ tail ω R) := by
    intro R
    let κν : ProbabilityTheory.Kernel Ω E :=
      ⟨fun ω ↦ (ν ω).toMeasure, measurable_subtype_coe.comp hν⟩
    let fR : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (max (‖y‖ - ((R : ℝ) + 1)) 0)
    have hfR_meas : Measurable fR :=
      ENNReal.measurable_ofReal.comp
        ((by fun_prop : Continuous fun y : E ↦ max (‖y‖ - ((R : ℝ) + 1)) 0).measurable)
    have hlint_meas : Measurable (fun ω ↦ ∫⁻ y, fR y ∂(ν ω).toMeasure) :=
      hfR_meas.lintegral_kernel (κ := κν)
    have htoReal : (fun ω ↦ tail ω R) = fun ω ↦ (∫⁻ y, fR y ∂(ν ω).toMeasure).toReal := by
      ext ω
      have htail_cont : Continuous (fun y : E ↦ max (‖y‖ - ((R : ℝ) + 1)) 0) := by fun_prop
      have hint : Integrable (fun y : E ↦ max (‖y‖ - ((R : ℝ) + 1)) 0) (ν ω).toMeasure :=
        (hν_int ω).norm.mono' htail_cont.aestronglyMeasurable (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact max_le (by dsimp only [id_eq]; linarith [Nat.cast_nonneg (α := ℝ) R])
            (norm_nonneg y))
      dsimp only [tail, fR]
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ le_max_right _ _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ : E ↦ le_max_right _ (0 : ℝ))]
    rw [htoReal]
    exact ENNReal.measurable_toReal.comp hlint_meas
  have h_ball_meas : ∀ (p : P) (r : ℝ),
      MeasurableSet {ω : Ω | (M ω ∩ Metric.closedBall p r).Nonempty} := by
    intro p r
    let K : Set P := Metric.closedBall p r
    have hK_closed : IsClosed K := Metric.isClosed_closedBall
    let H : ℕ → ℕ → Set P := fun n R ↦
      ⋂ k ≤ n, {π : P | |J k R π| ≤ 1 / ((n : ℝ) + 1)}
    have hH_closed : ∀ n R : ℕ, IsClosed (H n R) := fun n R ↦
      isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
        isClosed_Iic.preimage (continuous_abs.comp (hJ_cont k R))
    have h_eq : {ω : Ω | (M ω ∩ K).Nonempty} =
        ⋂ n : ℕ, ⋃ R : ℕ,
          {ω : Ω | tail ω R ≤ 1 / ((n : ℝ) + 1)} ∩
            {ω : Ω | (C ω ∩ (H n R ∩ K)).Nonempty} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨π, hπM, hπK⟩ n
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp (htail_lim ω) (1 / ((n : ℝ) + 1)) hpos
        have hR' : tail ω R ≤ 1 / ((n : ℝ) + 1) := by
          have h1 := hR R le_rfl
          rw [Real.dist_eq, sub_zero,
            abs_of_nonneg (integral_nonneg fun _ : E ↦ le_max_right _ (0 : ℝ))] at h1
          exact h1.le
        refine ⟨R, hR', π, hπM.isCoupling, Set.mem_inter ?_ hπK⟩
        refine Set.mem_iInter₂.mpr fun k _ ↦ ?_
        have hF0 : F k π = 0 :=
          (isMartingaleCouplingMeasure_iff_forall_mmsTestField_eq_zero
            u hu b (hμ_int ω) (hν_int ω) hπM.isCoupling).mp hπM k
        have hdiff := abs_sub_integral_mmsTestField_trunc_le u b hπM.isCoupling (hν_int ω) k R
        change |F k π - J k R π| ≤ tail ω R at hdiff
        rw [hF0, zero_sub, abs_neg] at hdiff
        exact hdiff.trans hR'
      · intro hall
        let D : ℕ → Set P := fun n ↦
          (C ω ∩ K) ∩ ⋂ k ≤ n, {π : P | |F k π| ≤ 2 / ((n : ℝ) + 1)}
        have hC_comp : IsCompact (C ω) :=
          TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace (μ ω) (ν ω)
        have hCK_comp : IsCompact (C ω ∩ K) := hC_comp.inter_right hK_closed
        have hD_closed : ∀ n : ℕ, IsClosed (D n) := by
          intro n
          have h_in_C :
              IsClosed {π : C ω | (π : P) ∈ D n} := by
            have hsub : {π : C ω | (π : P) ∈ D n} =
                (Subtype.val ⁻¹' K) ∩
                  ⋂ k ≤ n, {π : C ω | |F k π.1| ≤ 2 / ((n : ℝ) + 1)} := by
              ext ⟨π, hπC⟩
              simp [D]
            rw [hsub]
            refine (hK_closed.preimage continuous_subtype_val).inter
              (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ ?_)
            exact isClosed_Iic.preimage (continuous_abs.comp
              (continuousOn_iff_continuous_domRestrict.mp
                (continuousOn_integral_inner_mmsTestField u b (hν_int ω) k)))
          have himg : Subtype.val '' {π : C ω | (π : P) ∈ D n} = D n := by
            ext π
            simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
              exists_eq_right]
            exact ⟨fun ⟨_, hπD⟩ ↦ hπD, fun hπD ↦ ⟨hπD.1.1, hπD⟩⟩
          rw [← himg]
          have : CompactSpace (C ω) := isCompact_iff_compactSpace.mp hC_comp
          exact (h_in_C.isCompact.image continuous_subtype_val).isClosed
        have hD_anti : Antitone D := by
          intro n m hnm π hπD
          refine ⟨hπD.1, Set.mem_iInter₂.mpr fun k hk ↦ ?_⟩
          have h1 : |F k π| ≤ 2 / ((m : ℝ) + 1) :=
            Set.mem_iInter₂.mp hπD.2 k (hk.trans hnm)
          have h2 : (2 : ℝ) / ((m : ℝ) + 1) ≤ 2 / ((n : ℝ) + 1) := by
            have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hnm
            exact div_le_div_of_nonneg_left zero_le_two (by positivity) hnm'
          exact h1.trans h2
        have hD_ne : ∀ n : ℕ, (D n).Nonempty := by
          intro n
          obtain ⟨R, htailR, π, hπC, hπH, hπK⟩ := hall n
          refine ⟨π, ⟨hπC, hπK⟩, Set.mem_iInter₂.mpr fun k hk ↦ ?_⟩
          have hdiff := abs_sub_integral_mmsTestField_trunc_le u b hπC (hν_int ω) k R
          change |F k π - J k R π| ≤ tail ω R at hdiff
          have hJ : |J k R π| ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.mp hπH k hk
          have htri : |F k π| ≤ |F k π - J k R π| + |J k R π| := by
            simpa using abs_add_le (F k π - J k R π) (J k R π)
          change |F k π| ≤ 2 / ((n : ℝ) + 1)
          calc |F k π| ≤ |F k π - J k R π| + |J k R π| := htri
            _ ≤ tail ω R + 1 / ((n : ℝ) + 1) := add_le_add hdiff hJ
            _ ≤ 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_le_add htailR le_rfl
            _ = 2 / ((n : ℝ) + 1) := by ring
        obtain ⟨π, hπ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          D (fun n ↦ hD_anti (Nat.le_succ n)) hD_ne
          (hCK_comp.of_isClosed_subset (hD_closed 0) Set.inter_subset_left) hD_closed
        have hπCK : π ∈ C ω ∩ K := (Set.mem_iInter.mp hπ 0).1
        have hπF0 : ∀ k : ℕ, F k π = 0 := by
          intro k
          refine abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _))
          have htend : Tendsto (fun m : ℕ ↦ (2 : ℝ) / (((k + m : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
            have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            have hadd : Tendsto (fun m : ℕ ↦ k + m) atTop atTop :=
              (tendsto_add_atTop_nat k).congr (fun m ↦ Nat.add_comm m k)
            have hshift : Tendsto (fun m : ℕ ↦ (2 : ℝ) * (1 / (((k + m : ℕ) : ℝ) + 1)))
                atTop (𝓝 (2 * 0)) :=
              tendsto_const_nhds.mul (hinv.comp hadd)
            simpa only [mul_one_div, mul_zero] using hshift
          exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun m ↦
            Set.mem_iInter₂.mp (Set.mem_iInter.mp hπ (k + m)).2 k (Nat.le_add_right k m)
        exact ⟨π, (isMartingaleCouplingMeasure_iff_forall_mmsTestField_eq_zero
          u hu b (hμ_int ω) (hν_int ω) hπCK.1).mpr hπF0, hπCK.2⟩
    rw [h_eq]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun R ↦ ?_
    refine (measurableSet_le (htail_meas R) measurable_const).inter ?_
    have hclosed_q : IsClosed (SetValuedMap.preimage C' (H n R ∩ K)) :=
      hC'_uhc.isClosed_preimage_of_isClosed ((hH_closed n R).inter hK_closed)
    exact hclosed_q.measurableSet.preimage (hμ.prodMk hν)
  rw [isEffrosMeasurable_iff]
  intro U hU
  have : Nonempty P := ⟨⟨Measure.dirac (0, 0), inferInstance⟩⟩
  obtain ⟨q_seq, hq_dense⟩ := TopologicalSpace.exists_dense_seq P
  let I : Set (ℕ × ℕ) := {q | Metric.closedBall (q_seq q.1) (1 / ((q.2 : ℝ) + 1)) ⊆ U}
  have hU_eq : U = ⋃ q ∈ I, Metric.closedBall (q_seq q.1) (1 / ((q.2 : ℝ) + 1)) := by
    ext x
    simp only [Set.mem_iUnion, exists_prop, I, Set.mem_ofPred_eq]
    constructor
    · intro hxU
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
      obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk_lt : 2 / ((k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ hk_pos]
        have h1 : 2 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
        nlinarith
      have h_half_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hq_dense x (1 / ((k : ℝ) + 1)) h_half_pos
      refine ⟨(i, k), fun y hy ↦ hball ?_, Metric.mem_closedBall.mpr hi.le⟩
      rw [Metric.mem_ball]
      have hy' : dist y (q_seq i) ≤ 1 / ((k : ℝ) + 1) := Metric.mem_closedBall.mp hy
      calc dist y x ≤ dist y (q_seq i) + dist (q_seq i) x := dist_triangle _ _ _
        _ = dist y (q_seq i) + dist x (q_seq i) := by rw [dist_comm (q_seq i) x]
        _ ≤ 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := add_le_add hy' hi.le
        _ = 2 / ((k : ℝ) + 1) := by ring
        _ < ε := hk_lt
    · rintro ⟨q, hq_sub, hxq⟩
      exact hq_sub hxq
  have hpre_eq : SetValuedMap.preimage M U =
      ⋃ q ∈ I, {ω : Ω | (M ω ∩
        Metric.closedBall (q_seq q.1) (1 / ((q.2 : ℝ) + 1))).Nonempty} := by
    ext ω
    simp only [SetValuedMap.mem_preimage_iff, hU_eq, Set.inter_iUnion, Set.nonempty_iUnion,
      Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
  rw [hpre_eq]
  exact MeasurableSet.biUnion (Set.to_countable I) fun q _ ↦
    h_ball_meas (q_seq q.1) (1 / ((q.2 : ℝ) + 1))

section MainSelection

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Measurable selection of martingale couplings**: given measurable families of Borel
probability measures `μ, ν : Ω → ProbabilityMeasure E` on a finite-dimensional real inner product
space `E` such that `ConvexOrder (μ ω) (ν ω)` for every `ω : Ω`, there exists a measurable map
`π : Ω → ProbabilityMeasure (E × E)` such that `π ω` is a transport-plan one-step martingale
coupling between `μ ω` and `ν ω` for every `ω : Ω`. -/
theorem exists_measurable_isMartingaleCouplingMeasure
    {μ ν : Ω → ProbabilityMeasure E} (hμ : Measurable μ) (hν : Measurable ν)
    (hcx : ∀ ω, ConvexOrder (μ ω).toMeasure (ν ω).toMeasure) :
    ∃ π : Ω → ProbabilityMeasure (E × E),
      Measurable π ∧
        ∀ ω, IsMartingaleCouplingMeasure (π ω).toMeasure (μ ω).toMeasure (ν ω).toMeasure := by
  let M : Ω → Set (ProbabilityMeasure (E × E)) := fun ω ↦
    {π | IsMartingaleCouplingMeasure π.toMeasure (μ ω).toMeasure (ν ω).toMeasure}
  have hM_ne : ∀ ω, (M ω).Nonempty := fun ω ↦ by
    obtain ⟨π, hπ⟩ := exists_isMartingaleCouplingMeasure_of_convexOrder (hcx ω)
    exact ⟨⟨π, hπ.isCoupling.isProbabilityMeasure⟩, hπ⟩
  have hM_closed : ∀ ω, IsClosed (M ω) := fun ω ↦
    isClosed_setOfPred_isMartingaleCouplingMeasure (μ ω).toMeasure (ν ω).toMeasure
  have hM_effros : IsEffrosMeasurable M :=
    isEffrosMeasurable_setOfPred_isMartingaleCouplingMeasure hμ hν
      (fun ω ↦ (hcx ω).hasFiniteFirstMoment_left.integrable_id)
      (fun ω ↦ (hcx ω).hasFiniteFirstMoment_right.integrable_id)
  have : BorelSpace (ProbabilityMeasure (E × E)) :=
    ⟨ProbabilityMeasure.measurableSpace_eq_borel (E × E)⟩
  exact ⟨MeasureTheory.measurableSelection hM_ne hM_closed hM_effros,
    MeasureTheory.measurable_measurableSelection hM_ne hM_closed hM_effros,
    fun ω ↦ MeasureTheory.measurableSelection_mem hM_ne hM_closed hM_effros ω⟩

/-- Measurable selection of martingale couplings parameterized by a single measurable map
`f : Ω → ProbabilityMeasure E × ProbabilityMeasure E`. -/
theorem exists_measurable_isMartingaleCouplingMeasure_pair
    {f : Ω → ProbabilityMeasure E × ProbabilityMeasure E} (hf : Measurable f)
    (hcx : ∀ ω, ConvexOrder (f ω).1.toMeasure (f ω).2.toMeasure) :
    ∃ π : Ω → ProbabilityMeasure (E × E),
      Measurable π ∧
        ∀ ω, IsMartingaleCouplingMeasure (π ω).toMeasure
          (f ω).1.toMeasure (f ω).2.toMeasure :=
  exists_measurable_isMartingaleCouplingMeasure
    (measurable_fst.comp hf) (measurable_snd.comp hf) hcx

/-- Noncomputable Borel measurable selector of transport-plan one-step martingale couplings for
measurable families `μ, ν : Ω → ProbabilityMeasure E` satisfying pointwise `ConvexOrder`. -/
def measurableMartingaleCoupling
    {μ ν : Ω → ProbabilityMeasure E} (hμ : Measurable μ) (hν : Measurable ν)
    (hcx : ∀ ω, ConvexOrder (μ ω).toMeasure (ν ω).toMeasure) :
    Ω → ProbabilityMeasure (E × E) :=
  (exists_measurable_isMartingaleCouplingMeasure hμ hν hcx).choose

/-- Definitional unfolding of `ProbabilityTheory.measurableMartingaleCoupling`. -/
theorem measurableMartingaleCoupling_def
    {μ ν : Ω → ProbabilityMeasure E} (hμ : Measurable μ) (hν : Measurable ν)
    (hcx : ∀ ω, ConvexOrder (μ ω).toMeasure (ν ω).toMeasure) :
    measurableMartingaleCoupling hμ hν hcx =
      (exists_measurable_isMartingaleCouplingMeasure hμ hν hcx).choose := by
  rfl

/-- The extracted martingale coupling selector `ProbabilityTheory.measurableMartingaleCoupling` is
Borel measurable. -/
theorem measurableMartingaleCoupling_measurable
    {μ ν : Ω → ProbabilityMeasure E} (hμ : Measurable μ) (hν : Measurable ν)
    (hcx : ∀ ω, ConvexOrder (μ ω).toMeasure (ν ω).toMeasure) :
    Measurable (measurableMartingaleCoupling hμ hν hcx) :=
  (exists_measurable_isMartingaleCouplingMeasure hμ hν hcx).choose_spec.1

/-- For every `ω : Ω`, `ProbabilityTheory.measurableMartingaleCoupling` selects a transport-plan
one-step martingale coupling between `μ ω` and `ν ω`. -/
theorem measurableMartingaleCoupling_isMartingaleCouplingMeasure
    {μ ν : Ω → ProbabilityMeasure E} (hμ : Measurable μ) (hν : Measurable ν)
    (hcx : ∀ ω, ConvexOrder (μ ω).toMeasure (ν ω).toMeasure) (ω : Ω) :
    IsMartingaleCouplingMeasure
      (measurableMartingaleCoupling hμ hν hcx ω).toMeasure (μ ω).toMeasure (ν ω).toMeasure :=
  (exists_measurable_isMartingaleCouplingMeasure hμ hν hcx).choose_spec.2 ω

/-- Given two Markov kernels `κ₁, κ₂ : Kernel Ω E` into a finite-dimensional real inner product
Borel space `E` such that `ConvexOrder (κ₁ ω) (κ₂ ω)` for every `ω : Ω`,
`ProbabilityTheory.martingaleCouplingKernel` constructs a Markov kernel `κ : Kernel Ω (E × E)`
whose fiber `κ ω` is a transport-plan one-step martingale coupling between `κ₁ ω` and `κ₂ ω` for
every `ω : Ω`. -/
def martingaleCouplingKernel
    (κ₁ κ₂ : Kernel Ω E) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (hcx : ∀ ω, ConvexOrder (κ₁ ω) (κ₂ ω)) : Kernel Ω (E × E) :=
  ⟨fun ω ↦
    (measurableMartingaleCoupling
      κ₁.measurable_probabilityMeasure κ₂.measurable_probabilityMeasure
      (fun ω ↦ by
        simpa only [Kernel.probabilityMeasure_toMeasure] using hcx ω) ω : Measure (E × E)),
    measurable_subtype_coe.comp
      (measurableMartingaleCoupling_measurable
        κ₁.measurable_probabilityMeasure κ₂.measurable_probabilityMeasure
        (fun ω ↦ by
          simpa only [Kernel.probabilityMeasure_toMeasure] using hcx ω))⟩

/-- Definitional unfolding of `ProbabilityTheory.martingaleCouplingKernel`. -/
theorem martingaleCouplingKernel_def
    (κ₁ κ₂ : Kernel Ω E) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (hcx : ∀ ω, ConvexOrder (κ₁ ω) (κ₂ ω)) :
    martingaleCouplingKernel κ₁ κ₂ hcx =
      ⟨fun ω ↦
        (measurableMartingaleCoupling
          κ₁.measurable_probabilityMeasure κ₂.measurable_probabilityMeasure
          (fun ω ↦ by
            simpa only [Kernel.probabilityMeasure_toMeasure] using hcx ω) ω :
            Measure (E × E)),
        measurable_subtype_coe.comp
          (measurableMartingaleCoupling_measurable
            κ₁.measurable_probabilityMeasure κ₂.measurable_probabilityMeasure
            (fun ω ↦ by
              simpa only [Kernel.probabilityMeasure_toMeasure] using hcx ω))⟩ := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.martingaleCouplingKernel`. -/
theorem martingaleCouplingKernel_apply
    (κ₁ κ₂ : Kernel Ω E) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (hcx : ∀ ω, ConvexOrder (κ₁ ω) (κ₂ ω)) (ω : Ω) :
    martingaleCouplingKernel κ₁ κ₂ hcx ω =
      (measurableMartingaleCoupling
        κ₁.measurable_probabilityMeasure κ₂.measurable_probabilityMeasure
        (fun ω ↦ by
          simpa only [Kernel.probabilityMeasure_toMeasure] using hcx ω) ω : Measure (E × E)) := by
  rfl

/-- `ProbabilityTheory.martingaleCouplingKernel` is a Markov kernel. -/
instance isMarkovKernel_martingaleCouplingKernel
    (κ₁ κ₂ : Kernel Ω E) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (hcx : ∀ ω, ConvexOrder (κ₁ ω) (κ₂ ω)) :
    IsMarkovKernel (martingaleCouplingKernel κ₁ κ₂ hcx) :=
  ⟨fun ω ↦
    (measurableMartingaleCoupling
      κ₁.measurable_probabilityMeasure κ₂.measurable_probabilityMeasure
      (fun ω ↦ by
        simpa only [Kernel.probabilityMeasure_toMeasure] using hcx ω) ω).2⟩

/-- For every `ω : Ω`, the fiber of `ProbabilityTheory.martingaleCouplingKernel` at `ω` is a
transport-plan one-step martingale coupling between `κ₁ ω` and `κ₂ ω`. -/
theorem martingaleCouplingKernel_isMartingaleCouplingMeasure
    (κ₁ κ₂ : Kernel Ω E) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (hcx : ∀ ω, ConvexOrder (κ₁ ω) (κ₂ ω)) (ω : Ω) :
    IsMartingaleCouplingMeasure (martingaleCouplingKernel κ₁ κ₂ hcx ω) (κ₁ ω) (κ₂ ω) := by
  simpa only [martingaleCouplingKernel_apply, Kernel.probabilityMeasure_toMeasure]
    using measurableMartingaleCoupling_isMartingaleCouplingMeasure
      κ₁.measurable_probabilityMeasure κ₂.measurable_probabilityMeasure
      (fun ω ↦ by simpa only [Kernel.probabilityMeasure_toMeasure] using hcx ω) ω

/-- The first marginal of `ProbabilityTheory.martingaleCouplingKernel` equals `κ₁`. -/
@[simp]
theorem martingaleCouplingKernel_fst
    (κ₁ κ₂ : Kernel Ω E) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (hcx : ∀ ω, ConvexOrder (κ₁ ω) (κ₂ ω)) (ω : Ω) :
    (martingaleCouplingKernel κ₁ κ₂ hcx ω).fst = κ₁ ω :=
  (martingaleCouplingKernel_isMartingaleCouplingMeasure κ₁ κ₂ hcx ω).isCoupling.fst_eq

/-- The second marginal of `ProbabilityTheory.martingaleCouplingKernel` equals `κ₂`. -/
@[simp]
theorem martingaleCouplingKernel_snd
    (κ₁ κ₂ : Kernel Ω E) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (hcx : ∀ ω, ConvexOrder (κ₁ ω) (κ₂ ω)) (ω : Ω) :
    (martingaleCouplingKernel κ₁ κ₂ hcx ω).snd = κ₂ ω :=
  (martingaleCouplingKernel_isMartingaleCouplingMeasure κ₁ κ₂ hcx ω).isCoupling.snd_eq

/-- **Existence of a measurable martingale coupling Markov kernel**: any two Markov kernels
`κ₁, κ₂ : Kernel Ω E` into a finite-dimensional real inner product Borel space `E` satisfying
`ConvexOrder (κ₁ ω) (κ₂ ω)` for every `ω : Ω` admit a Markov kernel `κ : Kernel Ω (E × E)`
whose fiber `κ ω` is a transport-plan one-step martingale coupling between `κ₁ ω` and `κ₂ ω` for
every `ω : Ω`. -/
theorem exists_martingaleCouplingKernel
    (κ₁ κ₂ : Kernel Ω E) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (hcx : ∀ ω, ConvexOrder (κ₁ ω) (κ₂ ω)) :
    ∃ κ : Kernel Ω (E × E),
      IsMarkovKernel κ ∧
        ∀ ω, IsMartingaleCouplingMeasure (κ ω) (κ₁ ω) (κ₂ ω) :=
  ⟨martingaleCouplingKernel κ₁ κ₂ hcx, inferInstance,
    martingaleCouplingKernel_isMartingaleCouplingMeasure κ₁ κ₂ hcx⟩

end MainSelection

end EffrosAndSelection

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive non-vacuity witness over `Set.Icc (0 : ℝ) 1`: for `κ₁ ω = dirac 0` and the
symmetric two-point kernel `κ₂ ω = (1/2) (dirac (ω • e₀) + dirac (-ω • e₀))` on
`EuclideanSpace ℝ (Fin 2)`, `ConvexOrder (κ₁ ω) (κ₂ ω)` holds everywhere,
`ProbabilityTheory.martingaleCouplingKernel` yields a Markov martingale coupling kernel, and at
`ω = 1` the marginals `κ₁ ω` and `κ₂ ω` are distinct. -/
theorem exists_ne_martingaleCouplingKernel_Icc :
    ∃ (κ₁ κ₂ : Kernel (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)))
      (_ : IsMarkovKernel κ₁) (_ : IsMarkovKernel κ₂)
      (κ : Kernel (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))),
      IsMarkovKernel κ ∧
        (∀ ω, IsMartingaleCouplingMeasure (κ ω) (κ₁ ω) (κ₂ ω)) ∧
        ∃ ω, κ₁ ω ≠ κ₂ ω := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let κ₁ : Kernel (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)) := Kernel.const _ (Measure.dirac 0)
  have hκ₁_markov : IsMarkovKernel κ₁ := inferInstance
  let fpos : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) := fun ω ↦ ω.1 • e₀
  let fneg : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) := fun ω ↦ (-ω.1) • e₀
  have hfpos_meas : Measurable fpos :=
    (continuous_subtype_val.smul continuous_const).measurable
  have hfneg_meas : Measurable fneg :=
    (continuous_subtype_val.neg.smul continuous_const).measurable
  let κ₂ : Kernel (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun ω ↦ (2 : ℝ≥0∞)⁻¹ • Measure.dirac (fpos ω) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (fneg ω),
      Measure.measurable_of_measurable_coe _ fun s hs ↦ by
        have hpos_m : Measurable (fun ω ↦ (2 : ℝ≥0∞)⁻¹ * s.indicator 1 (fpos ω)) :=
          measurable_const.mul ((measurable_const.indicator hs).comp hfpos_meas)
        have hneg_m : Measurable (fun ω ↦ (2 : ℝ≥0∞)⁻¹ * s.indicator 1 (fneg ω)) :=
          measurable_const.mul ((measurable_const.indicator hs).comp hfneg_meas)
        simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
          Measure.dirac_apply' _ hs, smul_eq_mul]
        exact hpos_m.add hneg_m⟩
  have hκ₂_markov : IsMarkovKernel κ₂ :=
    ⟨fun ω ↦ ⟨by simp [κ₂, ENNReal.inv_two_add_inv_two]⟩⟩
  have hcx : ∀ ω, ConvexOrder (κ₁ ω) (κ₂ ω) := by
    intro ω
    have hκ₂_prob : IsProbabilityMeasure (κ₂ ω) := inferInstance
    have hκ₂_int : Integrable (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (κ₂ ω) :=
      ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
        ((integrable_dirac (by simp)).smul_measure (by simp))
    have hmean : measureMean (κ₂ ω) = 0 := by
      rw [measureMean_def]
      change ∫ x, x ∂((2 : ℝ≥0∞)⁻¹ • Measure.dirac (fpos ω) +
          (2 : ℝ≥0∞)⁻¹ • Measure.dirac (fneg ω)) = 0
      rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp [fpos, fneg, neg_smul]
    have hcx' := convexOrder_dirac_measureMean (hasFiniteFirstMoment_iff.mpr ⟨hκ₂_prob, hκ₂_int⟩)
    rwa [hmean] at hcx'
  refine ⟨κ₁, κ₂, hκ₁_markov, hκ₂_markov, martingaleCouplingKernel κ₁ κ₂ hcx, inferInstance,
    martingaleCouplingKernel_isMartingaleCouplingMeasure κ₁ κ₂ hcx, ⟨1, zero_le_one, le_rfl⟩, ?_⟩
  intro heq
  have hval := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin 2)) ↦ m {0}) heq
  have he0_ne : e₀ ≠ 0 := fun h0 ↦ by
    have := congrArg (⟪e₀, ·⟫) h0
    rw [EuclideanSpace.inner_single_left, inner_zero_right] at this
    simp [e₀] at this
  have hne_pos : fpos 1 ≠ 0 := by simpa [fpos] using he0_ne
  have hne_neg : fneg 1 ≠ 0 := by simpa [fneg] using he0_ne
  simp [κ₁, κ₂, Measure.dirac_apply' _ (measurableSet_singleton _), hne_pos, hne_neg] at hval

/-- Sharpness / negative witness over `Set.Icc (0 : ℝ) 1`: when `κ₁ ω = dirac 0` and
`κ₂ ω = dirac (ω • e₀)`, the means disagree whenever `ω > 0`, so no martingale coupling Markov
kernel exists between `κ₁` and `κ₂`. -/
theorem exists_not_exists_martingaleCouplingKernel_Icc :
    ∃ (κ₁ κ₂ : Kernel (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)))
      (_ : IsMarkovKernel κ₁) (_ : IsMarkovKernel κ₂),
      ¬ ∃ κ : Kernel (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
        ∀ ω, IsMartingaleCouplingMeasure (κ ω) (κ₁ ω) (κ₂ ω) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let κ₁ : Kernel (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)) := Kernel.const _ (Measure.dirac 0)
  let κ₂ : Kernel (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 2)) :=
    Kernel.deterministic (fun ω : Set.Icc (0 : ℝ) 1 ↦ ω.1 • e₀)
      (continuous_subtype_val.smul continuous_const).measurable
  refine ⟨κ₁, κ₂, inferInstance, inferInstance, ?_⟩
  rintro ⟨κ, hκ⟩
  let ω₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hmean := (hκ ω₁).integral_id_eq
  simp only [κ₁, κ₂, Kernel.const_apply, Kernel.deterministic_apply, integral_dirac,
    ω₁, one_smul] at hmean
  have := congrArg (⟪e₀, ·⟫) hmean
  rw [inner_zero_right, EuclideanSpace.inner_single_left] at this
  simp [e₀] at this

end Witnesses

end ProbabilityTheory
