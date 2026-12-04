module

public import PaperLib.NumericalAnalysis.FiniteVolume.PolytopalOscillation
public import PaperLib.NumericalAnalysis.FiniteVolume.WeakConservation
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Systems of Hyperbolic Conservation Laws and Polytopal Convergence

Reusable finite-volume foundations for $N$-component hyperbolic conservation-law systems
$\partial_t u + \sum_{i = 1}^d \partial_{x_i} f_i(u) = 0$ on $(0, \infty) \times \mathbb{R}^d$
with state space `Fin N → ℝ`, extending the scalar theory in `WeakConservation`,
`PolytopalOscillation`, `PolytopalDiscretization`, and `PolytopalLaxWendroff`.

## Main declarations

- `NumericalAnalysis.FiniteVolume.IsWeakConservationSystemSolution`,
  `NumericalAnalysis.FiniteVolume.isWeakConservationSystemSolution_def`,
  `NumericalAnalysis.FiniteVolume.isWeakConservationSystemSolution_iff`,
  `NumericalAnalysis.FiniteVolume.isWeakConservationSystemSolution_fin1_iff`,
  `NumericalAnalysis.FiniteVolume.isWeakConservationSystemSolution_of_vectorTest`,
  `NumericalAnalysis.FiniteVolume.isWeakConservationSystemSolution_iff_vectorTest`,
  `NumericalAnalysis.FiniteVolume.isWeakConservationSystemSolution_const`,
  `NumericalAnalysis.FiniteVolume.not_isWeakConservationSystemSolution_const_mismatch`,
  `NumericalAnalysis.FiniteVolume.isWeakConservationSystemSolution_of_classical`,
  `NumericalAnalysis.FiniteVolume.isWeakConservationSystemSolution_coupled2D_smooth_witness`.
- `NumericalAnalysis.FiniteVolume.cellAvgVec`,
  `NumericalAnalysis.FiniteVolume.cellAvgVec_def`,
  `NumericalAnalysis.FiniteVolume.cellAvgVec_zero`,
  `NumericalAnalysis.FiniteVolume.cellAvgVec_const`,
  `NumericalAnalysis.FiniteVolume.cellAvgVec_apply`,
  `NumericalAnalysis.FiniteVolume.cellAvgVec_apply_of_bdd`,
  `NumericalAnalysis.FiniteVolume.norm_cellAvgVec_le`,
  `NumericalAnalysis.FiniteVolume.norm_cellAvgVec_sub_le`,
  `NumericalAnalysis.FiniteVolume.setIntegral_norm_sub_cellAvgVec_le`,
  `NumericalAnalysis.FiniteVolume.piecewiseTimeApproxVec`,
  `NumericalAnalysis.FiniteVolume.piecewiseTimeApproxVec_def`,
  `NumericalAnalysis.FiniteVolume.piecewiseTimeApproxVec_apply`,
  `NumericalAnalysis.FiniteVolume.piecewiseTimeApproxVec_eq_of_mem_Ico`,
  `NumericalAnalysis.FiniteVolume.aestronglyMeasurable_piecewiseTimeApproxVec`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open PaperLib.NumericalAnalysis.FiniteVolume

namespace NumericalAnalysis.FiniteVolume

/-! ### 1. Multidimensional Conservation-Law Systems and Weak Solutions -/

section WeakConservationSystem

variable {N d : ℕ}

private lemma locallyIntegrable_comp_cle_iff {X E F : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [LocallyCompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} {g : X → E} (e : E ≃L[ℝ] F) :
    LocallyIntegrable (fun x ↦ e (g x)) μ ↔ LocallyIntegrable g μ :=
  ⟨fun h ↦ locallyIntegrable_iff.mpr fun _ hk ↦
      (e.symm.toContinuousLinearMap.integrable_comp (h.integrableOn_isCompact hk)).congr
        (Eventually.of_forall fun x ↦ by simp),
    fun h ↦ locallyIntegrable_iff.mpr fun _ hk ↦
      e.toContinuousLinearMap.integrable_comp (h.integrableOn_isCompact hk)⟩

/-- A vector field `u : ℝ → (Fin d → ℝ) → Fin N → ℝ` is a weak solution of the $N$-component
multidimensional conservation-law system $\partial_t u + \nabla_x \cdot f(u) = 0$ on
$(0, \infty) \times \mathbb{R}^d$ with initial datum `u₀ : (Fin d → ℝ) → Fin N → ℝ` if `u₀`
is locally integrable on $\mathbb{R}^d$, `u` and `f ∘ u` are locally integrable on
$(0, \infty) \times \mathbb{R}^d$ (with respect to `(volume.restrict (Set.Ioi 0)).prod volume`),
and each component $r \in \{0, \dots, N - 1\}$ satisfies the scalar weak conservation identity for
all compactly supported $C^1$ scalar test functions $\varphi : \mathbb{R} \times \mathbb{R}^d \to
\mathbb{R}$. -/
def IsWeakConservationSystemSolution (f : (Fin N → ℝ) → Fin d → (Fin N → ℝ))
    (u₀ : (Fin d → ℝ) → Fin N → ℝ) (u : ℝ → (Fin d → ℝ) → Fin N → ℝ) : Prop :=
  LocallyIntegrable u₀ volume ∧
  LocallyIntegrable (Function.uncurry u) ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ∧
  LocallyIntegrable (fun p : ℝ × (Fin d → ℝ) ↦ f (u p.1 p.2))
    ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ∧
  ∀ (r : Fin N) (φ : ℝ → (Fin d → ℝ) → ℝ),
    ContDiff ℝ 1 (Function.uncurry φ) →
    HasCompactSupport (Function.uncurry φ) →
    (∫ x : Fin d → ℝ, u₀ x r * φ 0 x) +
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
        (u t x r * deriv (fun s ↦ φ s x) t +
          ∑ i : Fin d, f (u t x) i r * fderiv ℝ (φ t) x (Pi.single i 1)) = 0

/-- Unfolding identity for `IsWeakConservationSystemSolution`. -/
theorem isWeakConservationSystemSolution_def (f : (Fin N → ℝ) → Fin d → (Fin N → ℝ))
    (u₀ : (Fin d → ℝ) → Fin N → ℝ) (u : ℝ → (Fin d → ℝ) → Fin N → ℝ) :
    IsWeakConservationSystemSolution f u₀ u =
      (LocallyIntegrable u₀ volume ∧
      LocallyIntegrable (Function.uncurry u) ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ∧
      LocallyIntegrable (fun p : ℝ × (Fin d → ℝ) ↦ f (u p.1 p.2))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ∧
      ∀ (r : Fin N) (φ : ℝ → (Fin d → ℝ) → ℝ),
        ContDiff ℝ 1 (Function.uncurry φ) →
        HasCompactSupport (Function.uncurry φ) →
        (∫ x : Fin d → ℝ, u₀ x r * φ 0 x) +
          ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
            (u t x r * deriv (fun s ↦ φ s x) t +
              ∑ i : Fin d, f (u t x) i r * fderiv ℝ (φ t) x (Pi.single i 1)) = 0) :=
  rfl

/-- Definitional characterization of `IsWeakConservationSystemSolution`. -/
@[grind =]
theorem isWeakConservationSystemSolution_iff {f : (Fin N → ℝ) → Fin d → (Fin N → ℝ)}
    {u₀ : (Fin d → ℝ) → Fin N → ℝ} {u : ℝ → (Fin d → ℝ) → Fin N → ℝ} :
    IsWeakConservationSystemSolution f u₀ u ↔
      LocallyIntegrable u₀ volume ∧
      LocallyIntegrable (Function.uncurry u) ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ∧
      LocallyIntegrable (fun p : ℝ × (Fin d → ℝ) ↦ f (u p.1 p.2))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ∧
      ∀ (r : Fin N) (φ : ℝ → (Fin d → ℝ) → ℝ),
        ContDiff ℝ 1 (Function.uncurry φ) →
        HasCompactSupport (Function.uncurry φ) →
        (∫ x : Fin d → ℝ, u₀ x r * φ 0 x) +
          ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
            (u t x r * deriv (fun s ↦ φ s x) t +
              ∑ i : Fin d, f (u t x) i r * fderiv ℝ (φ t) x (Pi.single i 1)) = 0 :=
  Iff.rfl

/-- Compatibility with the scalar weak solution predicate when `N = 1`. -/
theorem isWeakConservationSystemSolution_fin1_iff
    {f : (Fin 1 → ℝ) → Fin d → (Fin 1 → ℝ)}
    {u₀ : (Fin d → ℝ) → Fin 1 → ℝ} {u : ℝ → (Fin d → ℝ) → Fin 1 → ℝ} :
    IsWeakConservationSystemSolution f u₀ u ↔
      IsWeakConservationSolution (fun s i ↦ f (fun _ ↦ s) i 0)
        (fun x ↦ u₀ x 0) (fun t x ↦ u t x 0) := by
  rw [isWeakConservationSystemSolution_iff, isWeakConservationSolution_iff]
  have hpi : ∀ (v : Fin 1 → ℝ), (fun _ : Fin 1 ↦ v 0) = v := fun v ↦
    funext fun j ↦ by rw [Fin.eq_zero j]
  let e₁ : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  let e₂ : (Fin d → Fin 1 → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearEquiv.piCongrRight fun _ ↦ e₁
  have hu₀_iff : LocallyIntegrable u₀ volume ↔ LocallyIntegrable (fun x ↦ u₀ x 0) volume :=
    (locallyIntegrable_comp_cle_iff (g := u₀) e₁).symm
  have hu_iff :
      LocallyIntegrable (Function.uncurry u) ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ↔
        LocallyIntegrable (Function.uncurry fun t x ↦ u t x 0)
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
    (locallyIntegrable_comp_cle_iff (g := Function.uncurry u) e₁).symm
  have hf_iff :
      LocallyIntegrable (fun p : ℝ × (Fin d → ℝ) ↦ f (u p.1 p.2))
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) ↔
        LocallyIntegrable (fun p : ℝ × (Fin d → ℝ) ↦ fun i ↦ f (fun _ ↦ u p.1 p.2 0) i 0)
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    have he₂ : (fun p : ℝ × (Fin d → ℝ) ↦ e₂ (f (u p.1 p.2))) =
        fun p i ↦ f (fun _ ↦ u p.1 p.2 0) i 0 := by
      ext p i
      change f (u p.1 p.2) i 0 = f (fun _ ↦ u p.1 p.2 0) i 0
      rw [hpi (u p.1 p.2)]
    simpa [he₂] using
      (locallyIntegrable_comp_cle_iff (g := fun p : ℝ × (Fin d → ℝ) ↦ f (u p.1 p.2))
        (μ := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume) e₂).symm
  simp only [hu₀_iff, hu_iff, hf_iff, Fin.forall_fin_one, hpi]

/-- Testing against all vector-valued $C^1$ compactly supported test functions
`Φ : ℝ → (Fin d → ℝ) → Fin N → ℝ` implies `IsWeakConservationSystemSolution` when `u₀`, `u`, and
`f ∘ u` are locally integrable. -/
theorem isWeakConservationSystemSolution_of_vectorTest
    {f : (Fin N → ℝ) → Fin d → (Fin N → ℝ)}
    {u₀ : (Fin d → ℝ) → Fin N → ℝ} {u : ℝ → (Fin d → ℝ) → Fin N → ℝ}
    (hu₀_loc : LocallyIntegrable u₀ volume)
    (hu_loc : LocallyIntegrable (Function.uncurry u)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume))
    (hf_loc : LocallyIntegrable (fun p : ℝ × (Fin d → ℝ) ↦ f (u p.1 p.2))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume))
    (hvec : ∀ Φ : ℝ → (Fin d → ℝ) → Fin N → ℝ,
      ContDiff ℝ 1 (Function.uncurry Φ) →
      HasCompactSupport (Function.uncurry Φ) →
      (∫ x : Fin d → ℝ, u₀ x ⬝ᵥ Φ 0 x) +
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
          (u t x ⬝ᵥ deriv (fun s ↦ Φ s x) t +
            ∑ i : Fin d, f (u t x) i ⬝ᵥ fderiv ℝ (Φ t) x (Pi.single i 1)) = 0) :
    IsWeakConservationSystemSolution f u₀ u := by
  refine ⟨hu₀_loc, hu_loc, hf_loc, fun r φ hφ hsupp ↦ ?_⟩
  let Φ : ℝ → (Fin d → ℝ) → Fin N → ℝ := fun t x ↦ Pi.single r (φ t x)
  have hΦ : ContDiff ℝ 1 (Function.uncurry Φ) := by
    rw [contDiff_pi]
    intro j
    by_cases hj : j = r
    · subst hj
      exact (show (fun p : ℝ × (Fin d → ℝ) ↦ Function.uncurry Φ p j) = Function.uncurry φ from
        funext fun ⟨_, _⟩ ↦ by simp [Φ]).symm ▸ hφ
    · simpa [Φ, Function.uncurry, hj] using
        (contDiff_const : ContDiff ℝ 1 fun _ : ℝ × (Fin d → ℝ) ↦ (0 : ℝ))
  have hΦsupp : HasCompactSupport (Function.uncurry Φ) := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp fun p hp ↦ ?_
    by_contra hnot
    have h0 : φ p.1 p.2 = 0 := image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ) hnot
    exact hp (by ext j; dsimp only [Function.uncurry, Φ]; simp [h0])
  have hdt : ∀ t x, deriv (fun s ↦ Φ s x) t = Pi.single r (deriv (fun s ↦ φ s x) t) := by
    intro t x
    have hd : HasDerivAt (fun s ↦ Φ s x) (Pi.single r (deriv (fun s ↦ φ s x) t)) t := by
      rw [hasDerivAt_pi]
      intro j
      by_cases hj : j = r
      · subst hj
        simpa [Φ] using
          ((testFun_timeSlice_contDiff hφ x).differentiable one_ne_zero t).hasDerivAt
      · simpa [Φ, hj] using hasDerivAt_const t (0 : ℝ)
    exact hd.deriv
  have hdx : ∀ t x i,
      fderiv ℝ (Φ t) x (Pi.single i 1) = Pi.single r (fderiv ℝ (φ t) x (Pi.single i 1)) := by
    intro t x i
    let S_r : ℝ →L[ℝ] Fin N → ℝ := LinearMap.single ℝ (fun _ : Fin N ↦ ℝ) r |>.toContinuousLinearMap
    have hcomp : HasFDerivAt (fun y ↦ S_r (φ t y))
        (S_r.comp (fderiv ℝ (φ t) x)) x :=
      S_r.hasFDerivAt.comp x
        ((testFun_slice_contDiff hφ t).differentiable one_ne_zero x).hasFDerivAt
    have heq : Φ t = fun y ↦ S_r (φ t y) := funext fun y ↦ rfl
    rw [heq, hcomp.fderiv]
    rfl
  have h0 := hvec Φ hΦ hΦsupp
  simpa only [Φ, hdt, hdx, dotProduct_single, mul_one] using h0

/-- Equivalence between componentwise weak solutions (`IsWeakConservationSystemSolution`) and the
inner-product vector test formulation for locally integrable fields `u₀`, `u`, `f(u)`. -/
theorem isWeakConservationSystemSolution_iff_vectorTest
    {f : (Fin N → ℝ) → Fin d → (Fin N → ℝ)}
    {u₀ : (Fin d → ℝ) → Fin N → ℝ} {u : ℝ → (Fin d → ℝ) → Fin N → ℝ}
    (hu₀_loc : LocallyIntegrable u₀ volume)
    (hu_loc : LocallyIntegrable (Function.uncurry u)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume))
    (hf_loc : LocallyIntegrable (fun p : ℝ × (Fin d → ℝ) ↦ f (u p.1 p.2))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume)) :
    IsWeakConservationSystemSolution f u₀ u ↔
      ∀ Φ : ℝ → (Fin d → ℝ) → Fin N → ℝ,
        ContDiff ℝ 1 (Function.uncurry Φ) →
        HasCompactSupport (Function.uncurry Φ) →
        (∫ x : Fin d → ℝ, u₀ x ⬝ᵥ Φ 0 x) +
          ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
            (u t x ⬝ᵥ deriv (fun s ↦ Φ s x) t +
              ∑ i : Fin d, f (u t x) i ⬝ᵥ fderiv ℝ (Φ t) x (Pi.single i 1)) = 0 := by
  refine ⟨fun hsys Φ hΦ hΦsupp ↦ ?_,
    isWeakConservationSystemSolution_of_vectorTest hu₀_loc hu_loc hf_loc⟩
  let μ_prod : Measure (ℝ × (Fin d → ℝ)) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
  let K : Set (ℝ × (Fin d → ℝ)) := tsupport (Function.uncurry Φ)
  have hK : IsCompact K := hΦsupp
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hΦr : ∀ r : Fin N, ContDiff ℝ 1 (Function.uncurry fun t x ↦ Φ t x r) := fun r ↦
    (contDiff_pi.mp hΦ) r
  have hΦrsupp : ∀ r : Fin N, HasCompactSupport (Function.uncurry fun t x ↦ Φ t x r) := fun r ↦
    HasCompactSupport.of_support_subset_isCompact hK fun p hp ↦ by
      by_contra hnot
      have h0 : Function.uncurry Φ p = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hp (congrFun h0 r)
  let K₀ : Set (Fin d → ℝ) := Prod.snd '' K
  have hK₀ : IsCompact K₀ := hK.image continuous_snd
  have hK₀_meas : MeasurableSet K₀ := hK₀.isClosed.measurableSet
  have hu₀_K₀ : IntegrableOn u₀ K₀ volume := hu₀_loc.integrableOn_isCompact hK₀
  have hu_K : IntegrableOn (Function.uncurry u) K μ_prod := hu_loc.integrableOn_isCompact hK
  have hf_K : IntegrableOn (fun p : ℝ × (Fin d → ℝ) ↦ f (u p.1 p.2)) K μ_prod :=
    hf_loc.integrableOn_isCompact hK
  obtain ⟨MΦ_raw, hMΦ_raw⟩ := hΦsupp.exists_bound_of_continuous hΦ.continuous
  let MΦ : ℝ := max MΦ_raw 0
  have h0_comp : ∀ r : Fin N, Integrable (fun x : Fin d → ℝ ↦ u₀ x r * Φ 0 x r) volume := by
    intro r
    have hnot : ∀ x ∉ K₀, u₀ x r * Φ 0 x r = 0 := fun x hx ↦ by
      have hxK : (0, x) ∉ K := fun hm ↦ hx ⟨(0, x), hm, rfl⟩
      have h0 : Φ 0 x = 0 := image_eq_zero_of_notMem_tsupport (f := Function.uncurry Φ) hxK
      simp [congrFun h0 r]
    have hind : Set.indicator K₀ (fun x ↦ u₀ x r * Φ 0 x r) = fun x ↦ u₀ x r * Φ 0 x r :=
      Set.indicator_eq_self.mpr fun x hx ↦ by_contra fun hn ↦ hx (hnot x hn)
    rw [← hind, integrable_indicator_iff hK₀_meas]
    have hu₀r : IntegrableOn (fun x ↦ u₀ x r) K₀ volume :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) r).integrable_comp hu₀_K₀
    refine (hu₀r.norm.const_mul MΦ).mono'
      (hu₀r.aestronglyMeasurable.mul
        (testFun_slice_contDiff (hΦr r) 0).continuous.aestronglyMeasurable.restrict)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, mul_comm MΦ]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hle : |Φ 0 x r| ≤ ‖Φ 0 x‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (Φ 0 x) r
    exact hle.trans ((hMΦ_raw (0, x)).trans (le_max_left _ _))
  have hdt_eq : ∀ (r : Fin N) (t : ℝ) (x : Fin d → ℝ),
      deriv (fun s ↦ Φ s x) t r = deriv (fun s ↦ Φ s x r) t := fun r t x ↦ by
    have ht : ContDiff ℝ 1 (fun s ↦ Φ s x) := hΦ.comp (contDiff_id.prodMk contDiff_const)
    have hd : HasDerivAt (fun s ↦ Φ s x) (deriv (fun s ↦ Φ s x) t) t :=
      (ht.differentiable one_ne_zero t).hasDerivAt
    exact ((hasDerivAt_pi.mp hd) r).deriv.symm
  have hdx_eq : ∀ (r : Fin N) (t : ℝ) (x : Fin d → ℝ) (i : Fin d),
      fderiv ℝ (Φ t) x (Pi.single i 1) r =
        fderiv ℝ (fun y ↦ Φ t y r) x (Pi.single i 1) := fun r t x i ↦ by
    have hx : ContDiff ℝ 1 (Φ t) := hΦ.comp (contDiff_const.prodMk contDiff_id)
    have hproj : HasFDerivAt (fun y ↦ Φ t y r)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) r).comp
          (fderiv ℝ (Φ t) x)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) r).hasFDerivAt.comp x
        (hx.differentiable one_ne_zero x).hasFDerivAt
    rw [hproj.fderiv]
    rfl
  have htsup_sub : ∀ r : Fin N, tsupport (Function.uncurry fun t x ↦ Φ t x r) ⊆ K := fun r ↦
    closure_minimal (fun p hp ↦ subset_tsupport _ (fun h0 ↦ hp (congrFun h0 r))) hK.isClosed
  let F : Fin N → ℝ × (Fin d → ℝ) → ℝ := fun r p ↦
    u p.1 p.2 r * deriv (fun s ↦ Φ s p.2 r) p.1 +
      ∑ i : Fin d, f (u p.1 p.2) i r * fderiv ℝ (fun y ↦ Φ p.1 y r) p.2 (Pi.single i 1)
  have hF_int : ∀ r : Fin N, Integrable (F r) μ_prod := by
    intro r
    let dtΦ := fun p : ℝ × (Fin d → ℝ) ↦ deriv (fun s ↦ Φ s p.2 r) p.1
    have hdt_cont : Continuous dtΦ := testFun_continuous_deriv_time (hΦr r)
    have hdt_supp : HasCompactSupport dtΦ :=
      testFun_hasCompactSupport_deriv_time (hΦr r) (hΦrsupp r)
    obtain ⟨Mdt_raw, hMdt_raw⟩ := hdt_supp.exists_bound_of_continuous hdt_cont
    have hdt_int : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 p.2 r * dtΦ p) μ_prod := by
      have hnot : ∀ p ∉ K, u p.1 p.2 r * dtΦ p = 0 := fun p hp ↦ by
        have hnt : p ∉ tsupport (Function.uncurry fun t x ↦ Φ t x r) := fun hm ↦
          hp (htsup_sub r hm)
        have h0 : dtΦ p = 0 := by
          dsimp only [dtΦ]
          rw [testFun_deriv_time_eq (hΦr r) p.1 p.2, fderiv_of_notMem_tsupport ℝ hnt]
          simp
        rw [h0, mul_zero]
      have hind : Set.indicator K (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 p.2 r * dtΦ p) =
          fun p ↦ u p.1 p.2 r * dtΦ p :=
        Set.indicator_eq_self.mpr fun p hp ↦ by_contra fun hn ↦ hp (hnot p hn)
      rw [← hind, integrable_indicator_iff hK_meas]
      have hur : IntegrableOn (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 p.2 r) K μ_prod :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) r).integrable_comp hu_K
      refine (hur.norm.const_mul (max Mdt_raw 0)).mono'
        (hur.aestronglyMeasurable.mul hdt_cont.aestronglyMeasurable.restrict)
        (Eventually.of_forall fun p ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs, mul_comm (max Mdt_raw 0)]
      exact mul_le_mul_of_nonneg_left ((hMdt_raw p).trans (le_max_left _ _)) (abs_nonneg _)
    have hdx_int : ∀ i : Fin d, Integrable (fun p : ℝ × (Fin d → ℝ) ↦
        f (u p.1 p.2) i r * fderiv ℝ (fun y ↦ Φ p.1 y r) p.2 (Pi.single i 1)) μ_prod := by
      intro i
      let dxΦ := fun p : ℝ × (Fin d → ℝ) ↦ fderiv ℝ (fun y ↦ Φ p.1 y r) p.2 (Pi.single i 1)
      have hdx_cont : Continuous dxΦ := testFun_continuous_fderiv_space (hΦr r) i
      have hdx_supp : HasCompactSupport dxΦ :=
        testFun_hasCompactSupport_fderiv_space (hΦr r) (hΦrsupp r) i
      obtain ⟨Mdx_raw, hMdx_raw⟩ := hdx_supp.exists_bound_of_continuous hdx_cont
      have hnot : ∀ p ∉ K, f (u p.1 p.2) i r * dxΦ p = 0 := fun p hp ↦ by
        have hnt : p ∉ tsupport (Function.uncurry fun t x ↦ Φ t x r) := fun hm ↦
          hp (htsup_sub r hm)
        have h0 : dxΦ p = 0 := by
          dsimp only [dxΦ]
          rw [testFun_fderiv_space_eq (hΦr r) p.1 p.2 i, fderiv_of_notMem_tsupport ℝ hnt]
          simp
        rw [h0, mul_zero]
      have hind : Set.indicator K (fun p : ℝ × (Fin d → ℝ) ↦ f (u p.1 p.2) i r * dxΦ p) =
          fun p ↦ f (u p.1 p.2) i r * dxΦ p :=
        Set.indicator_eq_self.mpr fun p hp ↦ by_contra fun hn ↦ hp (hnot p hn)
      rw [← hind, integrable_indicator_iff hK_meas]
      let proj_ir : (Fin d → (Fin N → ℝ)) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) r).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ (Fin N → ℝ)) i)
      have hfir : IntegrableOn (fun p : ℝ × (Fin d → ℝ) ↦ f (u p.1 p.2) i r) K μ_prod :=
        proj_ir.integrable_comp hf_K
      refine (hfir.norm.const_mul (max Mdx_raw 0)).mono'
        (hfir.aestronglyMeasurable.mul hdx_cont.aestronglyMeasurable.restrict)
        (Eventually.of_forall fun p ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs, mul_comm (max Mdx_raw 0)]
      exact mul_le_mul_of_nonneg_left ((hMdx_raw p).trans (le_max_left _ _)) (abs_nonneg _)
    exact hdt_int.add (MeasureTheory.integrable_finsetSum _ fun i _ ↦ hdx_int i)
  have hinit_sum : (∫ x : Fin d → ℝ, u₀ x ⬝ᵥ Φ 0 x) =
      ∑ r : Fin N, ∫ x : Fin d → ℝ, u₀ x r * Φ 0 x r := by
    simp only [dotProduct]
    exact MeasureTheory.integral_finsetSum _ fun r _ ↦ h0_comp r
  have hst_sum :
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ,
        (u t x ⬝ᵥ deriv (fun s ↦ Φ s x) t +
          ∑ i : Fin d, f (u t x) i ⬝ᵥ fderiv ℝ (Φ t) x (Pi.single i 1)) =
      ∑ r : Fin N, ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ, F r (t, x) := by
    have hpt : ∀ p : ℝ × (Fin d → ℝ),
        (u p.1 p.2 ⬝ᵥ deriv (fun s ↦ Φ s p.2) p.1 +
          ∑ i : Fin d, f (u p.1 p.2) i ⬝ᵥ fderiv ℝ (Φ p.1) p.2 (Pi.single i 1)) =
        ∑ r : Fin N, F r p := fun p ↦ by
      simp only [dotProduct, F, hdt_eq, hdx_eq, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    have hsum_int : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ ∑ r : Fin N, F r p) μ_prod :=
      MeasureTheory.integrable_finsetSum _ fun r _ ↦ hF_int r
    have hprod_tot : Integrable (fun p : ℝ × (Fin d → ℝ) ↦
        u p.1 p.2 ⬝ᵥ deriv (fun s ↦ Φ s p.2) p.1 +
          ∑ i : Fin d, f (u p.1 p.2) i ⬝ᵥ fderiv ℝ (Φ p.1) p.2 (Pi.single i 1)) μ_prod :=
      hsum_int.congr (Eventually.of_forall fun p ↦ (hpt p).symm)
    rw [← MeasureTheory.integral_prod _ hprod_tot,
      integral_congr_ae (Eventually.of_forall hpt),
      MeasureTheory.integral_finsetSum _ fun r _ ↦ hF_int r]
    refine Finset.sum_congr rfl fun r _ ↦ MeasureTheory.integral_prod _ (hF_int r)
  rw [hinit_sum, hst_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  simpa only [F] using hsys.2.2.2 r (fun t x ↦ Φ t x r) (hΦr r) (hΦrsupp r)

/-- Every constant vector state `u(t, x) = c` is a weak solution of the multidimensional
conservation-law system for any flux `f : (Fin N → ℝ) → Fin d → (Fin N → ℝ)`. -/
theorem isWeakConservationSystemSolution_const
    (f : (Fin N → ℝ) → Fin d → (Fin N → ℝ)) (c : Fin N → ℝ) :
    IsWeakConservationSystemSolution f (fun _ ↦ c) (fun _ _ ↦ c) := by
  refine ⟨locallyIntegrable_const c, locallyIntegrable_const c, locallyIntegrable_const (f c),
    fun r φ hφ hsupp ↦ ?_⟩
  exact (isWeakConservationSolution_const (fun _ i ↦ f c i r) (c r)).weak_eq hφ hsupp

/-- Non-tautology witness: distinct constant initial and evolutionary vector states `c₀ ≠ c₁` do
not form a weak conservation-law system solution. -/
theorem not_isWeakConservationSystemSolution_const_mismatch
    (f : (Fin N → ℝ) → Fin d → (Fin N → ℝ)) {c₀ c₁ : Fin N → ℝ} (hne : c₀ ≠ c₁) :
    ¬ IsWeakConservationSystemSolution f (fun _ ↦ c₀) (fun _ _ ↦ c₁) := by
  intro hweak
  obtain ⟨r, hr⟩ : ∃ r : Fin N, c₀ r ≠ c₁ r := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  have hscalar : IsWeakConservationSolution (fun _ i ↦ f c₁ i r) (fun _ ↦ c₀ r)
      (fun _ _ ↦ c₁ r) :=
    isWeakConservationSolution_iff.mpr
      ⟨locallyIntegrable_const (c₀ r), locallyIntegrable_const (c₁ r),
        locallyIntegrable_const (fun i ↦ f c₁ i r), hweak.2.2.2 r⟩
  exact not_isWeakConservationSolution_const_mismatch (fun _ i ↦ f c₁ i r) hr hscalar

private lemma integral_fderiv_single_sys_eq_zero {d : ℕ} {ψ : (Fin d → ℝ) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ) (i : Fin d) :
    ∫ x : Fin d → ℝ, fderiv ℝ ψ x (Pi.single i 1) = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    let F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x j ↦ if j = i then ψ x else 0
    have hF : ContDiff ℝ 1 F := by
      rw [contDiff_pi]
      intro j
      by_cases hj : j = i
      · subst hj; simpa [F] using hψ
      · simpa [F, hj] using (contDiff_const : ContDiff ℝ 1 fun _ : Fin (n + 1) → ℝ ↦ (0 : ℝ))
    have hFsupp : HasCompactSupport F := by
      refine HasCompactSupport.of_support_subset_isCompact hsupp fun x hx ↦ ?_
      by_contra hnot
      have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hx (funext fun j ↦ by by_cases hj : j = i <;> simp [F, hj, hψ0])
    have hdiv := (MeasureTheory.integral_divergence_eq_zero (f := F) hF hFsupp).2
    have hpt : ∀ x : Fin (n + 1) → ℝ,
        (∑ j : Fin (n + 1), fderiv ℝ F x (Pi.single j 1) j) = fderiv ℝ ψ x (Pi.single i 1) := by
      intro x
      have hFj : ∀ j : Fin (n + 1),
          fderiv ℝ F x (Pi.single j 1) j = if j = i then fderiv ℝ ψ x (Pi.single i 1) else 0 := by
        intro j
        have hcomp : HasFDerivAt (fun y ↦ F y j)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) j).comp
              (fderiv ℝ F x)) x :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) j).hasFDerivAt.comp x
            (hF.differentiable one_ne_zero x).hasFDerivAt
        have h1 : fderiv ℝ (fun y ↦ F y j) x (Pi.single j 1) = fderiv ℝ F x (Pi.single j 1) j := by
          rw [hcomp.fderiv]; rfl
        rw [← h1]
        by_cases hj : j = i
        · subst hj; simp [F]
        · simp [F, hj]
      simp [hFj]
    simpa [hpt] using hdiv

/-- Classical-to-weak soundness for systems: every globally $C^1$ solution
`u : ℝ → (Fin d → ℝ) → Fin N → ℝ` of $\partial_t u + \sum_{i = 1}^d \partial_{x_i} f_i(u) = 0$ on
$[0, \infty) \times \mathbb{R}^d$ with $C^1$ flux `f : (Fin N → ℝ) → Fin d → (Fin N → ℝ)` is a
weak system solution (`IsWeakConservationSystemSolution f (u 0) u`). -/
theorem isWeakConservationSystemSolution_of_classical
    {f : (Fin N → ℝ) → Fin d → (Fin N → ℝ)} {u : ℝ → (Fin d → ℝ) → Fin N → ℝ}
    (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hpde : ∀ t ≥ 0, ∀ x : Fin d → ℝ,
      deriv (fun s ↦ u s x) t +
        ∑ i : Fin d, deriv (fun y ↦ f (u t (Function.update x i y)) i) (x i) = 0) :
    IsWeakConservationSystemSolution f (u 0) u := by
  refine ⟨(hu.comp (contDiff_const.prodMk contDiff_id)).continuous.locallyIntegrable,
    hu.continuous.locallyIntegrable,
    (hf.continuous.comp hu.continuous).locallyIntegrable,
    fun r φ hφ hsupp ↦ ?_⟩
  have hur : ContDiff ℝ 1 (Function.uncurry fun t x ↦ u t x r) := (contDiff_pi.mp hu) r
  have hfi : ∀ (t : ℝ) (i : Fin d), ContDiff ℝ 1 (fun y : Fin d → ℝ ↦ f (u t y) i r) := fun t i ↦
    (contDiff_pi.mp ((contDiff_pi.mp (hf.comp (hu.comp (contDiff_const.prodMk contDiff_id)))) i)) r
  have hderiv_eq : ∀ t : ℝ, ∀ x : Fin d → ℝ, ∀ i : Fin d,
      deriv (fun y ↦ f (u t (Function.update x i y)) i r) (x i) =
        fderiv ℝ (fun y ↦ f (u t y) i r) x (Pi.single i 1) := fun t x i ↦ by
    have hdiff_fi : HasFDerivAt (fun y ↦ f (u t y) i r)
        (fderiv ℝ (fun y ↦ f (u t y) i r) x) (Function.update x i (x i)) := by
      simpa [Function.update_eq_self] using ((hfi t i).differentiable one_ne_zero x).hasFDerivAt
    have hupd : HasDerivAt (fun y : ℝ ↦ Function.update x i y) (Pi.single i 1) (x i) := by
      rw [hasDerivAt_pi]; intro j
      by_cases hj : j = i
      · subst hj; simpa [Function.update_self, Pi.single_eq_same] using hasDerivAt_id' (x j)
      · simpa [Function.update_of_ne hj, Pi.single_eq_of_ne hj] using hasDerivAt_const (x i) (x j)
    exact (hdiff_fi.comp_hasDerivAt (x i) hupd).deriv
  have hpde_r : ∀ t ≥ 0, ∀ x : Fin d → ℝ,
      deriv (fun s ↦ u s x r) t +
        ∑ i : Fin d, fderiv ℝ (fun y ↦ f (u t y) i r) x (Pi.single i 1) = 0 := fun t ht x ↦ by
    have hvec := congrFun (hpde t ht x) r
    have hdt : deriv (fun s ↦ u s x) t r = deriv (fun s ↦ u s x r) t := by
      have ht1 : ContDiff ℝ 1 (fun s ↦ u s x) := hu.comp (contDiff_id.prodMk contDiff_const)
      exact ((hasDerivAt_pi.mp (ht1.differentiable one_ne_zero t).hasDerivAt) r).deriv.symm
    have hds : ∀ i : Fin d, deriv (fun y ↦ f (u t (Function.update x i y)) i) (x i) r =
        deriv (fun y ↦ f (u t (Function.update x i y)) i r) (x i) := fun i ↦ by
      have hupd_c : ContDiff ℝ 1 (fun y : ℝ ↦ Function.update x i y) := by
        rw [contDiff_pi]; intro j
        by_cases hj : j = i
        · subst hj
          exact (show (fun y : ℝ ↦ Function.update x j y j) = id from
            funext fun _ ↦ Function.update_self _ _ _).symm ▸ contDiff_id
        · simpa [Function.update_of_ne hj] using contDiff_const
      have hcomp : ContDiff ℝ 1 (fun y : ℝ ↦ f (u t (Function.update x i y)) i) :=
        (contDiff_pi.mp (hf.comp (hu.comp (contDiff_const.prodMk hupd_c)))) i
      exact ((hasDerivAt_pi.mp (hcomp.differentiable one_ne_zero (x i)).hasDerivAt) r).deriv.symm
    simp only [Pi.zero_apply, Pi.add_apply, Finset.sum_apply, hdt] at hvec
    simp_rw [hds, hderiv_eq t x] at hvec
    exact hvec
  have hspace_ibp : ∀ t : ℝ,
      ∫ x : Fin d → ℝ, (∑ i : Fin d, f (u t x) i r * fderiv ℝ (φ t) x (Pi.single i 1)) =
      -(∫ x : Fin d → ℝ,
        (∑ i : Fin d, fderiv ℝ (fun y ↦ f (u t y) i r) x (Pi.single i 1)) * φ t x) := by
    intro t
    have hψ := testFun_slice_contDiff hφ t
    have hψs := testFun_slice_hasCompactSupport hsupp t
    have hterm_int1 : ∀ i : Fin d,
        Integrable (fun x ↦ f (u t x) i r * fderiv ℝ (φ t) x (Pi.single i 1)) := fun i ↦
      ((hfi t i).continuous.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hψs fun x hx ↦ by
          by_contra hnot; exact hx (by simp [fderiv_of_notMem_tsupport ℝ hnot]))
    have hterm_int2 : ∀ i : Fin d,
        Integrable (fun x ↦ fderiv ℝ (fun y ↦ f (u t y) i r) x (Pi.single i 1) * φ t x) :=
      fun i ↦
        ((((hfi t i).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
          hψ.continuous).integrable_of_hasCompactSupport hψs.mul_left
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hterm_int1 i]
    simp_rw [Finset.sum_mul]
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hterm_int2 i, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h0 := integral_fderiv_single_sys_eq_zero ((hfi t i).mul hψ) hψs.mul_left i
    have hleib : ∀ x : Fin d → ℝ,
        fderiv ℝ (fun y ↦ f (u t y) i r * φ t y) x (Pi.single i 1) =
        fderiv ℝ (fun y ↦ f (u t y) i r) x (Pi.single i 1) * φ t x +
          f (u t x) i r * fderiv ℝ (φ t) x (Pi.single i 1) := fun x ↦ by
      have hm := (((hfi t i).differentiable one_ne_zero x).hasFDerivAt).fun_mul
        ((hψ.differentiable one_ne_zero x).hasFDerivAt)
      rw [hm.fderiv]; simp [add_comm, mul_comm]
    simp_rw [hleib] at h0
    rw [integral_add (hterm_int2 i) (hterm_int1 i)] at h0
    linarith
  have htime_ibp : ∀ x : Fin d → ℝ,
      ∫ t in Set.Ioi (0 : ℝ), u t x r * deriv (fun s ↦ φ s x) t =
      -(u 0 x r * φ 0 x) - ∫ t in Set.Ioi (0 : ℝ), deriv (fun s ↦ u s x r) t * φ t x := by
    intro x
    have hux : ContDiff ℝ 1 (fun s ↦ u s x r) := hur.comp (contDiff_id.prodMk contDiff_const)
    have hφx := testFun_timeSlice_contDiff hφ x
    have hφxs := testFun_timeSlice_hasCompactSupport hsupp x
    have hint1 : IntegrableOn (fun t ↦ u t x r * deriv (fun s ↦ φ s x) t) (Set.Ioi 0) :=
      ((hux.continuous.mul (hφx.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hφxs fun t ht ↦ by
          by_contra hnot; exact ht (by simp [deriv_of_notMem_tsupport hnot]))).integrableOn
    have hint2 : IntegrableOn (fun t ↦ deriv (fun s ↦ u s x r) t * φ t x) (Set.Ioi 0) :=
      (((hux.continuous_deriv le_rfl).mul hφx.continuous).integrable_of_hasCompactSupport
        hφxs.mul_left).integrableOn
    have htop : Tendsto (fun t ↦ u t x r * φ t x) atTop (𝓝 0) := by
      obtain ⟨T, hTpos, hT⟩ := hφxs.isBounded.exists_pos_norm_lt
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop T] with t ht
      have hn : t ∉ tsupport (fun s ↦ φ s x) := fun hm ↦ by
        have := hT t hm; rw [Real.norm_eq_abs, abs_of_pos (lt_trans hTpos ht)] at this; linarith
      simp [image_eq_zero_of_notMem_tsupport hn]
    simpa using integral_Ioi_mul_deriv_eq_deriv_mul
      (fun t _ ↦ (hux.differentiable one_ne_zero t).hasDerivAt)
      (fun t _ ↦ (hφx.differentiable one_ne_zero t).hasDerivAt)
      hint1 hint2 (hux.continuous.mul hφx.continuous).continuousWithinAt.tendsto htop
  have hprod_int_u_dφ :
      Integrable (fun p : ℝ × (Fin d → ℝ) ↦ u p.1 p.2 r * deriv (fun s ↦ φ s p.2) p.1)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
    ((hur.continuous.mul (testFun_continuous_deriv_time hφ)).integrable_of_hasCompactSupport
      ((testFun_hasCompactSupport_deriv_time hφ hsupp).mul_left)).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hprod_int_du_φ :
      Integrable (fun p : ℝ × (Fin d → ℝ) ↦ deriv (fun s ↦ u s p.2 r) p.1 * φ p.1 p.2)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
    (((testFun_continuous_deriv_time hur).mul hφ.continuous).integrable_of_hasCompactSupport
      hsupp.mul_left).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hprod_int_f_dφ :
      Integrable (fun p : ℝ × (Fin d → ℝ) ↦
        ∑ i : Fin d, f (u p.1 p.2) i r * fderiv ℝ (φ p.1) p.2 (Pi.single i 1))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
    MeasureTheory.integrable_finsetSum _ fun i _ ↦
      ((((continuous_apply r).comp ((continuous_apply i).comp
        (hf.continuous.comp hu.continuous))).mul
        (testFun_continuous_fderiv_space hφ i)).integrable_of_hasCompactSupport
        ((testFun_hasCompactSupport_fderiv_space hφ hsupp i).mul_left)).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hsplit_inner : ∀ t : ℝ,
      ∫ x : Fin d → ℝ,
        (u t x r * deriv (fun s ↦ φ s x) t +
          ∑ i : Fin d, f (u t x) i r * fderiv ℝ (φ t) x (Pi.single i 1)) =
      (∫ x : Fin d → ℝ, u t x r * deriv (fun s ↦ φ s x) t) +
        ∫ x : Fin d → ℝ, ∑ i : Fin d, f (u t x) i r * fderiv ℝ (φ t) x (Pi.single i 1) := by
    intro t
    have h1 : Integrable (fun x ↦ u t x r * deriv (fun s ↦ φ s x) t) :=
      ((hur.continuous.comp (continuous_const.prodMk continuous_id)).mul
        ((testFun_continuous_deriv_time hφ).comp
          (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        ((testFun_hasCompactSupport_slice_deriv_time hφ hsupp t).mul_left)
    have h2 : Integrable (fun x ↦
        ∑ i : Fin d, f (u t x) i r * fderiv ℝ (φ t) x (Pi.single i 1)) := by
      have hψ := testFun_slice_contDiff hφ t
      have hψs := testFun_slice_hasCompactSupport hsupp t
      refine MeasureTheory.integrable_finsetSum _ fun i _ ↦
        ((hfi t i).continuous.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply
          continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hψs fun x hx ↦ by
            by_contra hnot; exact hx (by simp [fderiv_of_notMem_tsupport ℝ hnot]))
    exact integral_add h1 h2
  simp_rw [hsplit_inner]
  rw [integral_add hprod_int_u_dφ.integral_prod_left hprod_int_f_dφ.integral_prod_left]
  have hterm1 : ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ, u t x r * deriv (fun s ↦ φ s x) t =
      -(∫ x : Fin d → ℝ, u 0 x r * φ 0 x) -
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ, deriv (fun s ↦ u s x r) t * φ t x := by
    rw [integral_integral_swap hprod_int_u_dφ]
    simp_rw [htime_ibp]
    have hu0_int : Integrable (fun x : Fin d → ℝ ↦ -(u 0 x r * φ 0 x)) :=
      (((hur.continuous.comp (continuous_const.prodMk continuous_id)).mul
        (testFun_slice_contDiff hφ 0).continuous).integrable_of_hasCompactSupport
        (testFun_slice_hasCompactSupport hsupp 0).mul_left).neg
    rw [integral_sub hu0_int hprod_int_du_φ.integral_prod_right, integral_neg,
      ← integral_integral_swap hprod_int_du_φ]
  have hterm2 : ∫ t in Set.Ioi (0 : ℝ),
        ∫ x : Fin d → ℝ, ∑ i : Fin d, f (u t x) i r * fderiv ℝ (φ t) x (Pi.single i 1) =
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : Fin d → ℝ, deriv (fun s ↦ u s x r) t * φ t x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [hspace_ibp t, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hp := hpde_r t (le_of_lt ht) x
    linear_combination -hp * φ t x
  rw [hterm1, hterm2]; ring

/-- Non-tautology coupled 2D smooth system witness (`N = 2, d = 2`): the traveling-wave profile
`u t x = ![cos (x 0 - t) + sin (x 1 - t), cos (x 0 - t) - sin (x 1 - t)]` is a genuine weak
solution of $\partial_t u + \partial_{x_0} f_0(u) + \partial_{x_1} f_1(u) = 0$ for the coupled
flux $f_0(v) = (v_1, v_0)$, $f_1(v) = (v_0, v_1)$. -/
theorem isWeakConservationSystemSolution_coupled2D_smooth_witness :
    let f : (Fin 2 → ℝ) → Fin 2 → (Fin 2 → ℝ) := fun v ↦ ![![v 1, v 0], ![v 0, v 1]]
    let u : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ := fun t x ↦
      ![Real.cos (x 0 - t) + Real.sin (x 1 - t), Real.cos (x 0 - t) - Real.sin (x 1 - t)]
    IsWeakConservationSystemSolution f (u 0) u := by
  intro f u
  have hf_cd : ContDiff ℝ 1 f := by
    rw [contDiff_pi]; intro i
    rw [contDiff_pi]; intro r
    fin_cases i <;> fin_cases r
    · exact (by simpa [f] using contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)
    · exact (by simpa [f] using contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)
    · exact (by simpa [f] using contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)
    · exact (by simpa [f] using contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)
  have hu_cd : ContDiff ℝ 1 (Function.uncurry u) := by
    let g0 : ℝ × (Fin 2 → ℝ) → ℝ := fun p ↦ Real.cos (p.2 0 - p.1)
    let g1 : ℝ × (Fin 2 → ℝ) → ℝ := fun p ↦ Real.sin (p.2 1 - p.1)
    have hg0 : ContDiff ℝ 1 g0 := Real.contDiff_cos.comp
      (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp contDiff_snd).sub contDiff_fst)
    have hg1 : ContDiff ℝ 1 g1 := Real.contDiff_sin.comp
      (((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).comp contDiff_snd).sub contDiff_fst)
    rw [contDiff_pi]; intro r
    fin_cases r
    · exact hg0.add hg1
    · exact hg0.sub hg1
  refine isWeakConservationSystemSolution_of_classical hf_cd hu_cd fun t _ x ↦ ?_
  have hda : HasDerivAt (fun s : ℝ ↦ Real.cos (x 0 - s)) (Real.sin (x 0 - t)) t := by
    have h1 := ((hasDerivAt_const t (x 0)).sub (hasDerivAt_id t)).cos
    simpa using h1
  have hdb : HasDerivAt (fun s : ℝ ↦ Real.sin (x 1 - s)) (-Real.cos (x 1 - t)) t := by
    have h1 := ((hasDerivAt_const t (x 1)).sub (hasDerivAt_id t)).sin
    simpa using h1
  have hd_u : deriv (fun s ↦ u s x) t =
      ![Real.sin (x 0 - t) - Real.cos (x 1 - t), Real.sin (x 0 - t) + Real.cos (x 1 - t)] := by
    have hdu : HasDerivAt (fun s ↦ u s x)
        ![Real.sin (x 0 - t) - Real.cos (x 1 - t),
          Real.sin (x 0 - t) + Real.cos (x 1 - t)] t := by
      rw [hasDerivAt_pi]; intro r
      fin_cases r
      · simpa [u, sub_eq_add_neg] using hda.fun_add hdb
      · simpa [u] using hda.fun_sub hdb
    exact hdu.deriv
  have hdx0_a : HasDerivAt (fun y : ℝ ↦ Real.cos (y - t)) (-Real.sin (x 0 - t)) (x 0) := by
    have h1 := ((hasDerivAt_id (x 0)).sub (hasDerivAt_const (x 0) t)).cos
    simpa using h1
  have hdx1_b : HasDerivAt (fun y : ℝ ↦ Real.sin (y - t)) (Real.cos (x 1 - t)) (x 1) := by
    have h1 := ((hasDerivAt_id (x 1)).sub (hasDerivAt_const (x 1) t)).sin
    simpa using h1
  have hd_fx0 : deriv (fun y ↦ f (u t (Function.update x 0 y)) 0) (x 0) =
      ![-Real.sin (x 0 - t), -Real.sin (x 0 - t)] := by
    have hfx : (fun y ↦ f (u t (Function.update x 0 y)) 0) =
        fun y ↦ ![Real.cos (y - t) - Real.sin (x 1 - t),
          Real.cos (y - t) + Real.sin (x 1 - t)] := by
      funext y; simp [f, u]
    rw [hfx]
    have hd : HasDerivAt (fun y : ℝ ↦ ![Real.cos (y - t) - Real.sin (x 1 - t),
          Real.cos (y - t) + Real.sin (x 1 - t)])
        ![-Real.sin (x 0 - t), -Real.sin (x 0 - t)] (x 0) := by
      rw [hasDerivAt_pi]; intro r
      fin_cases r
      · simpa using hdx0_a.fun_sub (hasDerivAt_const (x 0) (Real.sin (x 1 - t)))
      · simpa using hdx0_a.fun_add (hasDerivAt_const (x 0) (Real.sin (x 1 - t)))
    exact hd.deriv
  have hd_fx1 : deriv (fun y ↦ f (u t (Function.update x 1 y)) 1) (x 1) =
      ![Real.cos (x 1 - t), -Real.cos (x 1 - t)] := by
    have hfx : (fun y ↦ f (u t (Function.update x 1 y)) 1) =
        fun y ↦ ![Real.cos (x 0 - t) + Real.sin (y - t),
          Real.cos (x 0 - t) - Real.sin (y - t)] := by
      funext y; simp [f, u]
    rw [hfx]
    have hd : HasDerivAt (fun y : ℝ ↦ ![Real.cos (x 0 - t) + Real.sin (y - t),
          Real.cos (x 0 - t) - Real.sin (y - t)])
        ![Real.cos (x 1 - t), -Real.cos (x 1 - t)] (x 1) := by
      rw [hasDerivAt_pi]; intro r
      fin_cases r
      · simpa using (hasDerivAt_const (x 1) (Real.cos (x 0 - t))).fun_add hdx1_b
      · simpa using (hasDerivAt_const (x 1) (Real.cos (x 0 - t))).fun_sub hdx1_b
    exact hd.deriv
  rw [hd_u, Fin.sum_univ_two, hd_fx0, hd_fx1]
  ext r; fin_cases r <;> simp; ring

end WeakConservationSystem

/-! ### 2. Vector Cell Averages and Piecewise-Time Approximations -/

section PiecewiseTimeVec

variable {d : ℕ} {E : Type*}

/-- Piecewise-constant-in-time vector reconstruction
$U_h(t, x) = u_h^{\lfloor t / \Delta t \rfloor}(x)$
for a discrete time-level family `u_h : ℕ → (Fin d → ℝ) → E` and time step `dt > 0`. -/
noncomputable def piecewiseTimeApproxVec (dt : ℝ) (u_h : ℕ → (Fin d → ℝ) → E)
    (t : ℝ) (x : Fin d → ℝ) : E :=
  u_h (Nat.floor (t / dt)) x

/-- Unfolding identity for `piecewiseTimeApproxVec`. -/
theorem piecewiseTimeApproxVec_def (dt : ℝ) (u_h : ℕ → (Fin d → ℝ) → E)
    (t : ℝ) (x : Fin d → ℝ) :
    piecewiseTimeApproxVec dt u_h t x = u_h (Nat.floor (t / dt)) x := rfl

/-- On each time slab $[n\,\Delta t, (n + 1)\,\Delta t)$ with $\Delta t > 0$,
`piecewiseTimeApproxVec dt u_h t x` agrees identically with `u_h n x`. -/
theorem piecewiseTimeApproxVec_eq_of_mem_Ico {dt : ℝ} (hdt : 0 < dt)
    (u_h : ℕ → (Fin d → ℝ) → E) {n : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ico ((n : ℝ) * dt) (((n + 1 : ℕ) : ℝ) * dt)) (x : Fin d → ℝ) :
    piecewiseTimeApproxVec dt u_h t x = u_h n x := by
  rw [piecewiseTimeApproxVec_def]
  congr 1
  rw [Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) ht.1) hdt.le)]
  exact ⟨(le_div_iff₀ hdt).mpr ht.1, (div_lt_iff₀ hdt).mpr (by simpa [Nat.cast_add] using ht.2)⟩

/-- Measurability of the piecewise-constant-in-time vector reconstruction on `(0, ∞) × ℝ^d` for
any normed space `E`. -/
theorem aestronglyMeasurable_piecewiseTimeApproxVec [NormedAddCommGroup E] {dt : ℝ}
    {u_h : ℕ → (Fin d → ℝ) → E} (hu_h_meas : ∀ n, AEStronglyMeasurable (u_h n) volume) :
    AEStronglyMeasurable (fun p : ℝ × (Fin d → ℝ) ↦ piecewiseTimeApproxVec dt u_h p.1 p.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  let μ_prod : Measure (ℝ × (Fin d → ℝ)) := (volume.restrict (Set.Ioi (0 : ℝ))).prod volume
  have hfloor_meas : Measurable (fun p : ℝ × (Fin d → ℝ) ↦ Nat.floor (p.1 / dt)) := by
    have hmon : Monotone (Nat.floor : ℝ → ℕ) := fun _ _ h ↦ Nat.floor_mono h
    exact hmon.measurable.comp (measurable_fst.div_const dt)
  let approx : ℕ → ℝ × (Fin d → ℝ) → E := fun K p ↦
    ∑ k ∈ Finset.range K, Set.indicator {q : ℝ × (Fin d → ℝ) | Nat.floor (q.1 / dt) = k}
      (fun q ↦ u_h k q.2) p
  have happrox_meas : ∀ K, AEStronglyMeasurable (approx K) μ_prod := fun K ↦
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      ((hu_h_meas k).comp_snd).indicator (hfloor_meas (measurableSet_singleton k))
  refine aestronglyMeasurable_of_tendsto_ae atTop happrox_meas (Eventually.of_forall fun p ↦ ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (Nat.floor (p.1 / dt) + 1)] with K hK
  dsimp only [approx]
  rw [Finset.sum_eq_single (Nat.floor (p.1 / dt))]
  · simp [piecewiseTimeApproxVec_def]
  · intro k _ hk; simp [Set.indicator, hk.symm]
  · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn

end PiecewiseTimeVec

section VectorCellPrimitives

variable {d N : ℕ}

section GeneralVector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact vector cell average $\bar{u}_K = |K|^{-1} \int_K u(x)\,dx$ of a field `u` over a
measurable cell `K ⊆ Fin d → ℝ`. -/
noncomputable def cellAvgVec (K : Set (Fin d → ℝ)) (u : (Fin d → ℝ) → E) : E :=
  (volume.real K)⁻¹ • ∫ x in K, u x

/-- Unfolding identity for `cellAvgVec`. -/
theorem cellAvgVec_def (K : Set (Fin d → ℝ)) (u : (Fin d → ℝ) → E) :
    cellAvgVec K u = (volume.real K)⁻¹ • ∫ x in K, u x := rfl

@[simp, grind =]
theorem cellAvgVec_zero (K : Set (Fin d → ℝ)) :
    cellAvgVec K (fun _ ↦ (0 : E)) = 0 := by
  simp [cellAvgVec]

/-- The vector cell average of a constant state `c : E` on a cell `K` of finite positive volume
equals `c`. -/
theorem cellAvgVec_const [CompleteSpace E] {K : Set (Fin d → ℝ)} (hK0 : 0 < volume.real K)
    (c : E) :
    cellAvgVec K (fun _ ↦ c) = c := by
  rw [cellAvgVec_def, setIntegral_const, smul_smul, inv_mul_cancel₀ hK0.ne', one_smul]

end GeneralVector

/-- Componentwise compatibility of `cellAvgVec` with `cellAvg` on `Fin N → ℝ` when `u` is
integrable on `K`. -/
theorem cellAvgVec_apply {K : Set (Fin d → ℝ)} {u : (Fin d → ℝ) → Fin N → ℝ}
    (hu_int : IntegrableOn u K volume) (r : Fin N) :
    cellAvgVec K u r = cellAvg K (fun x ↦ u x r) := by
  rw [cellAvgVec_def, cellAvg_def, Pi.smul_apply, smul_eq_mul]
  congr 1
  have hcomm := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) r).integral_comp_comm
    hu_int
  simpa using hcomm.symm

/-- Componentwise compatibility of `cellAvgVec` with `cellAvg` for bounded measurable vector fields
`u : (Fin d → ℝ) → Fin N → ℝ` on finite-measure cells. -/
theorem cellAvgVec_apply_of_bdd {K : Set (Fin d → ℝ)} (hK_fin : volume K ≠ ⊤)
    {u : (Fin d → ℝ) → Fin N → ℝ} (hu_meas : AEStronglyMeasurable u volume)
    {M_u : ℝ} (hu_bdd : ∀ x, ‖u x‖ ≤ M_u) (r : Fin N) :
    cellAvgVec K u r = cellAvg K (fun x ↦ u x r) :=
  cellAvgVec_apply ((integrableOn_const (C := M_u) hK_fin).mono' hu_meas.restrict
    (Eventually.of_forall fun x ↦ hu_bdd x)) r

/-- Uniform bound on `‖cellAvgVec K u‖` for bounded measurable fields on `Fin d → ℝ`. -/
theorem norm_cellAvgVec_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (Fin d → ℝ)} (hK_meas : MeasurableSet K) (hK_fin : volume K ≠ ⊤)
    (hK_pos : 0 < volume.real K) {u : (Fin d → ℝ) → E}
    (hu_meas : AEStronglyMeasurable u volume) {M_u : ℝ} (hu_bdd : ∀ x, ‖u x‖ ≤ M_u) :
    ‖cellAvgVec K u‖ ≤ M_u := by
  have hu_int : IntegrableOn u K volume :=
    (integrableOn_const (C := M_u) hK_fin).mono' hu_meas.restrict
      (Eventually.of_forall fun x ↦ hu_bdd x)
  rw [cellAvgVec_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hK_pos)]
  calc (volume.real K)⁻¹ * ‖∫ x in K, u x‖
      ≤ (volume.real K)⁻¹ * ∫ x in K, ‖u x‖ := by
        gcongr; exact norm_integral_le_integral_norm _
    _ ≤ (volume.real K)⁻¹ * ∫ _ in K, M_u :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hu_int.norm (integrableOn_const (C := M_u) hK_fin) hK_meas
            fun x _ ↦ hu_bdd x)
          (inv_nonneg.mpr hK_pos.le)
    _ = M_u := by
        rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]

/-- Lipschitz-type $L^\infty$-difference bound on vector cell averages
`cellAvgVec K u - cellAvgVec K v`. -/
theorem norm_cellAvgVec_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (Fin d → ℝ)} (hK_fin : volume K ≠ ⊤)
    (hK_pos : 0 < volume.real K) {u v : (Fin d → ℝ) → E}
    (hu : IntegrableOn u K volume) (hv : IntegrableOn v K volume)
    {B : ℝ} (huv : ∀ᵐ x ∂(volume.restrict K), ‖u x - v x‖ ≤ B) :
    ‖cellAvgVec K u - cellAvgVec K v‖ ≤ B := by
  have hdiff : cellAvgVec K u - cellAvgVec K v = (volume.real K)⁻¹ • ∫ x in K, (u x - v x) := by
    rw [cellAvgVec_def, cellAvgVec_def, ← smul_sub, ← integral_sub hu hv]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hK_pos)]
  calc (volume.real K)⁻¹ * ‖∫ x in K, (u x - v x)‖
      ≤ (volume.real K)⁻¹ * ∫ x in K, ‖u x - v x‖ := by
        gcongr; exact norm_integral_le_integral_norm _
    _ ≤ (volume.real K)⁻¹ * ∫ _ in K, B :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_ae_restrict (hu.sub hv).norm (integrableOn_const hK_fin) huv)
          (inv_nonneg.mpr hK_pos.le)
    _ = B := by
        rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]

/-- Componentwise $L^1$ cell-deviation domination on `Fin N → ℝ`: the vector $L^1$ deviation on
`K'` from `cellAvgVec K u` is bounded by the sum over `q : Fin N` of scalar component $L^1$
deviations from `cellAvg K (fun y ↦ u y q)`. -/
theorem setIntegral_norm_sub_cellAvgVec_le {K K' : Set (Fin d → ℝ)}
    (hK'_meas : MeasurableSet K') (hK_fin : volume K ≠ ⊤) (hK'_fin : volume K' ≠ ⊤)
    {u : (Fin d → ℝ) → Fin N → ℝ} (hu_meas : AEStronglyMeasurable u volume)
    {M_u : ℝ} (hu_bdd : ∀ x, ‖u x‖ ≤ M_u) :
    ∫ x in K', ‖u x - cellAvgVec K u‖ ≤
      ∑ q : Fin N, ∫ x in K', |u x q - cellAvg K (fun y ↦ u y q)| := by
  have hu_intK' : IntegrableOn u K' volume :=
    (integrableOn_const (C := M_u) hK'_fin).mono' hu_meas.restrict
      (Eventually.of_forall fun x ↦ hu_bdd x)
  have hcomp_eq : ∀ q : Fin N, cellAvgVec K u q = cellAvg K (fun y ↦ u y q) := fun q ↦
    cellAvgVec_apply_of_bdd hK_fin hu_meas hu_bdd q
  have hcomp_int : ∀ q : Fin N,
      IntegrableOn (fun x ↦ |u x q - cellAvg K (fun y ↦ u y q)|) K' volume := fun q ↦ by
    have hq : IntegrableOn (fun x ↦ u x q) K' volume :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) q).integrable_comp hu_intK'
    change Integrable _ (volume.restrict K')
    simpa [Real.norm_eq_abs] using (hq.sub (integrableOn_const hK'_fin)).norm
  have hsum_int : IntegrableOn (fun x ↦ ∑ q : Fin N, |u x q - cellAvg K (fun y ↦ u y q)|)
      K' volume :=
    MeasureTheory.integrable_finsetSum _ fun q _ ↦ hcomp_int q
  have hvec_int : IntegrableOn (fun x ↦ ‖u x - cellAvgVec K u‖) K' volume :=
    (hu_intK'.sub (integrableOn_const hK'_fin)).norm
  have hpt : ∀ x : Fin d → ℝ,
      ‖u x - cellAvgVec K u‖ ≤ ∑ q : Fin N, |u x q - cellAvg K (fun y ↦ u y q)| := fun x ↦ by
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    intro q
    rw [Pi.sub_apply, Real.norm_eq_abs, hcomp_eq q]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (u x j - cellAvg K (fun y ↦ u y j)))
      (Finset.mem_univ q)
  rw [← MeasureTheory.integral_finsetSum _ fun q _ ↦ hcomp_int q]
  exact setIntegral_mono_on hvec_int hsum_int hK'_meas fun x _ ↦ hpt x

@[simp, grind =]
theorem piecewiseTimeApproxVec_apply (dt : ℝ) (u_h : ℕ → (Fin d → ℝ) → Fin N → ℝ)
    (t : ℝ) (x : Fin d → ℝ) (r : Fin N) :
    piecewiseTimeApproxVec dt u_h t x r =
      piecewiseTimeApprox dt (fun n y ↦ u_h n y r) t x := by
  rw [piecewiseTimeApproxVec_def, piecewiseTimeApprox_def]

end VectorCellPrimitives

end NumericalAnalysis.FiniteVolume
