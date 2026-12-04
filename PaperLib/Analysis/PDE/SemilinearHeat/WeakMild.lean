module

public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity

/-!
# Classical, Weak, and Mild Solutions of the 1D Semilinear Heat Equation

Foundational solution predicates, structural bridges, heat semigroup positivity and monotonicity
estimates, and non-vacuity witnesses for the 1D semilinear heat equation
$$\partial_t u - \partial_{xx} u = F(t, x, u(t, x))$$
on $[0, \infty) \times \mathbb{R}$ and $(0, T) \times \mathbb{R}$, reusing `TauCeti.heatKernel`,
`TauCeti.heatCauchyPotential`, and `TauCeti.heatDuhamelPotential`.

All declarations live in `TauCeti.PDE`. Note that in Mathlib's `WithTop ℕ∞` (`ℕ∞ω`) hierarchy,
smooth ($C^\infty$) test functions carry `ContDiff ℝ ∞` (`((⊤ : ℕ∞) : WithTop ℕ∞)`), rather than
`ContDiff ℝ ⊤` (real-analytic `ω`, which would force compactly supported test functions to vanish).

## Main declarations

* `IsGlobalClassicalSolution`, `IsWeakParabolicSolution`, `IsWeakBackwardParabolicSolution`,
  `IsGlobalDuhamelSolution` (with `_def`, `@[simp, grind =] _iff`, and structural projections).
* `isGlobalClassicalSolution_shift`: space-time shift invariance for autonomous reactions.
* `isWeakParabolicSolution_of_isGlobalClassicalSolution`: classical-to-weak bridge via Fubini and
  1D integration by parts.
* `isWeakParabolicSolution_timeReverse_iff`,
  `isWeakParabolicSolution_timeReverse_of_backward_adjoint`: time-reversal symmetry $t \mapsto T-t$
  between forward and backward weak parabolic equations.
* `travelingWaveSol`, `isGlobalClassicalSolution_travelingWaveSol`,
  `isWeakParabolicSolution_travelingWaveSol`: traveling-wave ansatz $\Theta(x - c t)$ and
  classical / distributional ODE-to-PDE bridges.
* `heatCauchyPotential_const`, `heatCauchyPotential_nonneg`, `heatCauchyPotential_mono`,
  `heatCauchyPotential_mem_Icc`, `heatCauchyPotential_mem_Icc_zero_one`,
  `heatCauchyPotential_pos_of_continuous_of_exists_pos`, `heatCauchyPotential_semigroup`:
  positivity, monotonicity, $[a, b]$ and $[0, 1]$ preservation, strict positivity, and semigroup
  identity for `TauCeti.heatCauchyPotential`.
* `heatDuhamelPotential_nonneg`, `heatDuhamelPotential_mono`,
  `norm_heatDuhamelPotential_sub_le`, `norm_heatDuhamelPotential_sub_le_exp_weighted`: positivity,
  monotonicity, difference bound, and exponentially weighted $e^{-K t}$ contraction estimate for
  `TauCeti.heatDuhamelPotential`.
* `isGlobalClassicalSolution_heatCauchyPotential`, `isGlobalDuhamelSolution_heatCauchyPotential`:
  homogeneous heat equation bridges.
* Constant $c$, $0$, $1$ witnesses, nontrivial heat witness `exp (-t) * sin x`, and negative
  non-solution witnesses refuting vacuity for all four solution predicates.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Real Set Filter Topology
open scoped ContDiff Convolution Interval

/-! ### Section 1: Classical, Weak, and Mild/Duhamel Solution Predicates -/

section Predicates

/-- Global classical solution of $\partial_t u - \partial_{xx} u = F(t, x, u)$ on
$[0, \infty) \times \mathbb{R}$ with initial datum $u_0$. -/
def IsGlobalClassicalSolution (F : ℝ → ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ) ∧ (∀ x, u 0 x = u₀ x) ∧
    ∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t ∧ ContDiffAt ℝ 2 (u t) x ∧
      deriv (fun s ↦ u s x) t - deriv (deriv (u t)) x = F t x (u t x)

lemma isGlobalClassicalSolution_def (F : ℝ → ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsGlobalClassicalSolution F u₀ u =
      (ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ) ∧ (∀ x, u 0 x = u₀ x) ∧
        ∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t ∧ ContDiffAt ℝ 2 (u t) x ∧
          deriv (fun s ↦ u s x) t - deriv (deriv (u t)) x = F t x (u t x)) := rfl

@[simp, grind =]
lemma isGlobalClassicalSolution_iff {F : ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsGlobalClassicalSolution F u₀ u ↔
      ContinuousOn (Function.uncurry u) (Ici 0 ×ˢ univ) ∧ (∀ x, u 0 x = u₀ x) ∧
        ∀ t > 0, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t ∧ ContDiffAt ℝ 2 (u t) x ∧
          deriv (fun s ↦ u s x) t - deriv (deriv (u t)) x = F t x (u t x) := Iff.rfl

/-- Transfer a global classical solution across reactions agreeing along the trajectory. -/
theorem IsGlobalClassicalSolution.congr_rhs {F₁ F₂ : ℝ → ℝ → ℝ → ℝ} {u₀ u}
    (hu : IsGlobalClassicalSolution F₁ u₀ u)
    (hF : ∀ t > 0, ∀ x, F₁ t x (u t x) = F₂ t x (u t x)) :
    IsGlobalClassicalSolution F₂ u₀ u :=
  ⟨hu.1, hu.2.1, fun t ht x ↦
    ⟨(hu.2.2 t ht x).1, (hu.2.2 t ht x).2.1, (hu.2.2 t ht x).2.2.trans (hF t ht x)⟩⟩

/-- Weak (distributional) parabolic solution of $\partial_t u - \partial_{xx} u = F(t, x, u)$ on
$(0, T) \times \mathbb{R}$, guarded by local integrability of $u$ and $F(t, x, u)$. -/
def IsWeakParabolicSolution (T : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  LocallyIntegrableOn (Function.uncurry u) (Ioo 0 T ×ˢ univ) (volume.prod volume) ∧
    LocallyIntegrableOn (fun p : ℝ × ℝ ↦ F p.1 p.2 (u p.1 p.2))
      (Ioo 0 T ×ˢ univ) (volume.prod volume) ∧
    ∀ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry φ) →
      HasCompactSupport (Function.uncurry φ) → tsupport (Function.uncurry φ) ⊆ Ioo 0 T ×ˢ univ →
      ∫ p in Ioo 0 T ×ˢ univ,
          u p.1 p.2 * (-deriv (fun s ↦ φ s p.2) p.1 - deriv (deriv (φ p.1)) p.2)
          ∂(volume.prod volume) =
        ∫ p in Ioo 0 T ×ˢ univ, F p.1 p.2 (u p.1 p.2) * φ p.1 p.2 ∂(volume.prod volume)

lemma isWeakParabolicSolution_def (T : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsWeakParabolicSolution T F u =
      (LocallyIntegrableOn (Function.uncurry u) (Ioo 0 T ×ˢ univ) (volume.prod volume) ∧
        LocallyIntegrableOn (fun p : ℝ × ℝ ↦ F p.1 p.2 (u p.1 p.2))
          (Ioo 0 T ×ˢ univ) (volume.prod volume) ∧
        ∀ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry φ) →
          HasCompactSupport (Function.uncurry φ) →
          tsupport (Function.uncurry φ) ⊆ Ioo 0 T ×ˢ univ →
          ∫ p in Ioo 0 T ×ˢ univ,
              u p.1 p.2 * (-deriv (fun s ↦ φ s p.2) p.1 - deriv (deriv (φ p.1)) p.2)
              ∂(volume.prod volume) =
            ∫ p in Ioo 0 T ×ˢ univ, F p.1 p.2 (u p.1 p.2) * φ p.1 p.2
              ∂(volume.prod volume)) := rfl

@[simp, grind =]
lemma isWeakParabolicSolution_iff {T : ℝ} {F : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsWeakParabolicSolution T F u ↔
      LocallyIntegrableOn (Function.uncurry u) (Ioo 0 T ×ˢ univ) (volume.prod volume) ∧
        LocallyIntegrableOn (fun p : ℝ × ℝ ↦ F p.1 p.2 (u p.1 p.2))
          (Ioo 0 T ×ˢ univ) (volume.prod volume) ∧
        ∀ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry φ) →
          HasCompactSupport (Function.uncurry φ) →
          tsupport (Function.uncurry φ) ⊆ Ioo 0 T ×ˢ univ →
          ∫ p in Ioo 0 T ×ˢ univ,
              u p.1 p.2 * (-deriv (fun s ↦ φ s p.2) p.1 - deriv (deriv (φ p.1)) p.2)
              ∂(volume.prod volume) =
            ∫ p in Ioo 0 T ×ˢ univ, F p.1 p.2 (u p.1 p.2) * φ p.1 p.2
              ∂(volume.prod volume) := Iff.rfl

/-- Transfer a weak parabolic solution across reactions agreeing on $(0, T) \times \mathbb{R}$. -/
theorem IsWeakParabolicSolution.congr_rhs {T : ℝ} {F₁ F₂ : ℝ → ℝ → ℝ → ℝ} {u}
    (hu : IsWeakParabolicSolution T F₁ u)
    (hF : ∀ t ∈ Ioo 0 T, ∀ x, F₁ t x (u t x) = F₂ t x (u t x)) :
    IsWeakParabolicSolution T F₂ u := by
  have hm : MeasurableSet (Ioo 0 T ×ˢ (univ : Set ℝ)) := measurableSet_Ioo.prod MeasurableSet.univ
  have hae : (fun p : ℝ × ℝ ↦ F₁ p.1 p.2 (u p.1 p.2)) =ᵐ[(volume.prod volume).restrict
      (Ioo 0 T ×ˢ univ)] (fun p : ℝ × ℝ ↦ F₂ p.1 p.2 (u p.1 p.2)) :=
    (ae_restrict_iff' hm).mpr (ae_of_all _ fun p hp ↦ hF p.1 hp.1 p.2)
  refine ⟨hu.1, LocallyIntegrableOn.congr hae hu.2.1, fun φ hφ hcs hsupp ↦ ?_⟩
  rw [hu.2.2 φ hφ hcs hsupp]
  exact setIntegral_congr_fun hm fun p hp ↦ by rw [hF p.1 hp.1 p.2]

/-- Weak (distributional) solution of the backward parabolic equation
$-\partial_t v - \partial_{xx} v = G(t, x, v)$ on $(0, T) \times \mathbb{R}$. -/
def IsWeakBackwardParabolicSolution (T : ℝ) (G : ℝ → ℝ → ℝ → ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  LocallyIntegrableOn (Function.uncurry v) (Ioo 0 T ×ˢ univ) (volume.prod volume) ∧
    LocallyIntegrableOn (fun p : ℝ × ℝ ↦ G p.1 p.2 (v p.1 p.2))
      (Ioo 0 T ×ˢ univ) (volume.prod volume) ∧
    ∀ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry φ) →
      HasCompactSupport (Function.uncurry φ) → tsupport (Function.uncurry φ) ⊆ Ioo 0 T ×ˢ univ →
      ∫ p in Ioo 0 T ×ˢ univ,
          v p.1 p.2 * (deriv (fun s ↦ φ s p.2) p.1 - deriv (deriv (φ p.1)) p.2)
          ∂(volume.prod volume) =
        ∫ p in Ioo 0 T ×ˢ univ, G p.1 p.2 (v p.1 p.2) * φ p.1 p.2 ∂(volume.prod volume)

lemma isWeakBackwardParabolicSolution_def (T : ℝ) (G : ℝ → ℝ → ℝ → ℝ) (v : ℝ → ℝ → ℝ) :
    IsWeakBackwardParabolicSolution T G v =
      (LocallyIntegrableOn (Function.uncurry v) (Ioo 0 T ×ˢ univ) (volume.prod volume) ∧
        LocallyIntegrableOn (fun p : ℝ × ℝ ↦ G p.1 p.2 (v p.1 p.2))
          (Ioo 0 T ×ˢ univ) (volume.prod volume) ∧
        ∀ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry φ) →
          HasCompactSupport (Function.uncurry φ) →
          tsupport (Function.uncurry φ) ⊆ Ioo 0 T ×ˢ univ →
          ∫ p in Ioo 0 T ×ˢ univ,
              v p.1 p.2 * (deriv (fun s ↦ φ s p.2) p.1 - deriv (deriv (φ p.1)) p.2)
              ∂(volume.prod volume) =
            ∫ p in Ioo 0 T ×ˢ univ, G p.1 p.2 (v p.1 p.2) * φ p.1 p.2
              ∂(volume.prod volume)) := rfl

@[simp, grind =]
lemma isWeakBackwardParabolicSolution_iff {T : ℝ} {G : ℝ → ℝ → ℝ → ℝ} {v : ℝ → ℝ → ℝ} :
    IsWeakBackwardParabolicSolution T G v ↔
      LocallyIntegrableOn (Function.uncurry v) (Ioo 0 T ×ˢ univ) (volume.prod volume) ∧
        LocallyIntegrableOn (fun p : ℝ × ℝ ↦ G p.1 p.2 (v p.1 p.2))
          (Ioo 0 T ×ˢ univ) (volume.prod volume) ∧
        ∀ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry φ) →
          HasCompactSupport (Function.uncurry φ) →
          tsupport (Function.uncurry φ) ⊆ Ioo 0 T ×ˢ univ →
          ∫ p in Ioo 0 T ×ˢ univ,
              v p.1 p.2 * (deriv (fun s ↦ φ s p.2) p.1 - deriv (deriv (φ p.1)) p.2)
              ∂(volume.prod volume) =
            ∫ p in Ioo 0 T ×ˢ univ, G p.1 p.2 (v p.1 p.2) * φ p.1 p.2
              ∂(volume.prod volume) := Iff.rfl

/-- Global mild (Duhamel) solution of $\partial_t u - \partial_{xx} u = F(t, x, u)$ on
$[0, \infty) \times \mathbb{R}$ with initial datum $u_0$, defined via `TauCeti.heatCauchyPotential`
and `TauCeti.heatDuhamelPotential`. Joint strong measurability and slab boundedness guard both
Bochner integrals against junk values. -/
def IsGlobalDuhamelSolution (F : ℝ → ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  StronglyMeasurable (Function.uncurry u) ∧
    (∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, |u t x| ≤ M) ∧
    StronglyMeasurable (Function.uncurry fun s y ↦ F s y (u s y)) ∧
    (∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, |F t x (u t x)| ≤ M) ∧
    ∀ t ≥ 0, ∀ x : ℝ, u t x = TauCeti.heatCauchyPotential u₀ t x +
      TauCeti.heatDuhamelPotential (fun s y ↦ F s y (u s y)) t x

lemma isGlobalDuhamelSolution_def (F : ℝ → ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsGlobalDuhamelSolution F u₀ u =
      (StronglyMeasurable (Function.uncurry u) ∧
        (∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, |u t x| ≤ M) ∧
        StronglyMeasurable (Function.uncurry fun s y ↦ F s y (u s y)) ∧
        (∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, |F t x (u t x)| ≤ M) ∧
        ∀ t ≥ 0, ∀ x : ℝ, u t x = TauCeti.heatCauchyPotential u₀ t x +
          TauCeti.heatDuhamelPotential (fun s y ↦ F s y (u s y)) t x) := rfl

@[simp, grind =]
lemma isGlobalDuhamelSolution_iff {F : ℝ → ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsGlobalDuhamelSolution F u₀ u ↔
      StronglyMeasurable (Function.uncurry u) ∧
        (∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, |u t x| ≤ M) ∧
        StronglyMeasurable (Function.uncurry fun s y ↦ F s y (u s y)) ∧
        (∀ T > 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x : ℝ, |F t x (u t x)| ≤ M) ∧
        ∀ t ≥ 0, ∀ x : ℝ, u t x = TauCeti.heatCauchyPotential u₀ t x +
          TauCeti.heatDuhamelPotential (fun s y ↦ F s y (u s y)) t x := Iff.rfl

/-- Every global Duhamel solution attains its initial datum pointwise at $t = 0$. -/
theorem IsGlobalDuhamelSolution.initial_eq {F : ℝ → ℝ → ℝ → ℝ} {u₀ u}
    (hu : IsGlobalDuhamelSolution F u₀ u) (x : ℝ) : u 0 x = u₀ x := by
  simpa using hu.2.2.2.2 0 le_rfl x

/-- The initial datum of a global Duhamel solution is strongly measurable. -/
theorem IsGlobalDuhamelSolution.stronglyMeasurable_initial {F : ℝ → ℝ → ℝ → ℝ} {u₀ u}
    (hu : IsGlobalDuhamelSolution F u₀ u) : StronglyMeasurable u₀ :=
  (funext fun x ↦ (hu.initial_eq x).symm : u₀ = fun x ↦ Function.uncurry u (0, x)) ▸
    hu.1.comp_measurable measurable_prodMk_left

/-- The initial datum of a global Duhamel solution is uniformly bounded. -/
theorem IsGlobalDuhamelSolution.bdd_initial {F : ℝ → ℝ → ℝ → ℝ} {u₀ u}
    (hu : IsGlobalDuhamelSolution F u₀ u) : ∃ M : ℝ, ∀ x : ℝ, |u₀ x| ≤ M := by
  obtain ⟨M, hM⟩ := hu.2.1 1 one_pos
  exact ⟨M, fun x ↦ by rw [← hu.initial_eq x]; exact hM 0 ⟨le_rfl, zero_le_one⟩ x⟩

/-- For every global Duhamel solution and $t > 0$, the Duhamel integrand is interval integrable. -/
theorem IsGlobalDuhamelSolution.intervalIntegrable_rhs {F : ℝ → ℝ → ℝ → ℝ} {u₀ u}
    (hu : IsGlobalDuhamelSolution F u₀ u) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    IntervalIntegrable (fun s ↦ (TauCeti.heatKernel (t - s) ⋆ fun y ↦ F s y (u s y)) x)
      volume 0 t := by
  obtain ⟨M, hM⟩ := hu.2.2.2.1 t ht
  refine TauCeti.intervalIntegrable_heatKernel_convolution (M := M) hu.2.2.1 ?_ ht x
  rw [ae_restrict_iff' measurableSet_Ioo]
  exact ae_of_all _ fun s hs ↦ ae_of_all _ fun y ↦ by
    simpa only [Real.norm_eq_abs] using hM s ⟨hs.1.le, hs.2.le⟩ y

end Predicates

/-! ### Section 2: Support, Smoothness, and Change-of-Variables Helpers -/

section Helpers

private lemma exists_box_of_isCompact_subset_Ioo {T : ℝ} {K : Set (ℝ × ℝ)}
    (hKc : IsCompact K) (hne : K.Nonempty) (hK : K ⊆ Ioo 0 T ×ˢ univ) :
    ∃ a b R : ℝ, 0 < a ∧ a < b ∧ b < T ∧ 0 < R ∧ K ⊆ Ioo a b ×ˢ Ioo (-R) R := by
  obtain ⟨t₁, ⟨⟨t₁', x₁⟩, hp₁, rfl⟩, hmin⟩ :=
    (hKc.image continuous_fst).exists_isMinOn (hne.image Prod.fst) continuousOn_id
  obtain ⟨t₂, ⟨⟨t₂', x₂⟩, hp₂, rfl⟩, hmax⟩ :=
    (hKc.image continuous_fst).exists_isMaxOn (hne.image Prod.fst) continuousOn_id
  have h0_lt : 0 < t₁' := (hK hp₁).1.1
  have hlt_T : t₂' < T := (hK hp₂).1.2
  have hle : t₁' ≤ t₂' := hmin ⟨(t₂', x₂), hp₂, rfl⟩
  obtain ⟨M, hM⟩ := (hKc.image continuous_snd).isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max M 0 + 1
  refine ⟨t₁' / 2, (t₂' + T) / 2, R, by linarith, by linarith, by linarith, by positivity, ?_⟩
  intro p hp
  have hp_min : t₁' ≤ p.1 := hmin ⟨p, hp, rfl⟩
  have hp_max : p.1 ≤ t₂' := hmax ⟨p, hp, rfl⟩
  have hp_snd : |p.2| ≤ M := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hM ⟨p, hp, rfl⟩
  exact ⟨⟨by linarith, by linarith⟩, abs_lt.mp (by linarith [le_max_left M 0])⟩

private lemma continuous_deriv_time {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ ∞ (Function.uncurry φ)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ s p.2) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ s p.2) p.1) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry φ) p (1, 0) :=
    funext fun p ↦ (TauCeti.hasDerivAt_parameterCurve_uncurry (hφ.differentiable (by simp) p)).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp (hφ.continuous_fderiv (by simp))

private lemma hasDerivAt_time_deriv {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ ∞ (Function.uncurry φ))
    (t x : ℝ) : HasDerivAt (fun s ↦ φ s x) (deriv (fun s ↦ φ s x) t) t :=
  (TauCeti.hasDerivAt_parameterCurve_uncurry
    (hφ.differentiable (by simp) (t, x))).differentiableAt.hasDerivAt

private lemma contDiff_deriv_space {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ ∞ (Function.uncurry φ)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (φ p.1) p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (φ p.1) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry φ) p (0, 1) :=
    funext fun p ↦ (TauCeti.hasDerivAt_timeSlice_uncurry (hφ.differentiable (by simp) p)).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp (hφ.fderiv_right (m := ∞) (by simp))

private lemma contDiff_iteratedDeriv_space {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ (Function.uncurry φ)) (k : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedDeriv k (φ p.1) p.2) := by
  induction k with
  | zero =>
    have heq : (fun p : ℝ × ℝ ↦ iteratedDeriv 0 (φ p.1) p.2) = Function.uncurry φ :=
      funext fun ⟨_, _⟩ ↦ by simp [iteratedDeriv_zero]
    rw [heq]; exact hφ
  | succ k ih =>
    have heq : (fun p : ℝ × ℝ ↦ iteratedDeriv (k + 1) (φ p.1) p.2) =
        fun p : ℝ × ℝ ↦ deriv (fun y ↦ iteratedDeriv k (φ p.1) y) p.2 :=
      funext fun p ↦ by rw [iteratedDeriv_succ]
    rw [heq]; exact contDiff_deriv_space (φ := fun t y ↦ iteratedDeriv k (φ t) y) ih

private lemma eq_zero_of_notMem_tsupport {φ : ℝ → ℝ → ℝ} {t x : ℝ}
    (hp : (t, x) ∉ tsupport (Function.uncurry φ)) :
    φ t x = 0 ∧ deriv (fun s ↦ φ s x) t = 0 ∧ deriv (φ t) x = 0 ∧
      deriv (deriv (φ t)) x = 0 := by
  have hopen : IsOpen (tsupport (Function.uncurry φ))ᶜ := (isClosed_tsupport _).isOpen_compl
  have hval : ∀ {a b : ℝ}, (a, b) ∉ tsupport (Function.uncurry φ) → φ a b = 0 :=
    fun {_ _} h ↦ show Function.uncurry φ (_, _) = 0 from image_eq_zero_of_notMem_tsupport h
  have hev_t : (fun s ↦ φ s x) =ᶠ[𝓝 t] 0 := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds hp)] with s hs using hval hs
  have hev_x : (φ t) =ᶠ[𝓝 x] 0 := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds hp)] with y hy using hval hy
  have hdx_ev : deriv (φ t) =ᶠ[𝓝 x] 0 := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds hp)] with y hy
    have hy_ev : (φ t) =ᶠ[𝓝 y] 0 := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hopen.mem_nhds hy)] with z hz using hval hz
    rw [hy_ev.deriv_eq]; simp
  exact ⟨hval hp, by rw [hev_t.deriv_eq]; simp, by rw [hev_x.deriv_eq]; simp,
    by rw [hdx_ev.deriv_eq]; simp⟩

private lemma weak_eq_of_tsupport_empty {T : ℝ} {F : ℝ → ℝ → ℝ → ℝ} {u φ : ℝ → ℝ → ℝ}
    (hne : tsupport (Function.uncurry φ) = ∅) :
    ∫ p in Ioo 0 T ×ˢ univ,
        u p.1 p.2 * (-deriv (fun s ↦ φ s p.2) p.1 - deriv (deriv (φ p.1)) p.2)
        ∂(volume.prod volume) =
      ∫ p in Ioo 0 T ×ˢ univ, F p.1 p.2 (u p.1 p.2) * φ p.1 p.2 ∂(volume.prod volume) := by
  have h0 : ∀ p : ℝ × ℝ, φ p.1 p.2 = 0 ∧ deriv (fun s ↦ φ s p.2) p.1 = 0 ∧
      deriv (deriv (φ p.1)) p.2 = 0 := fun p ↦ by
    obtain ⟨h1, h2, _, h3⟩ := eq_zero_of_notMem_tsupport (by rw [hne]; exact notMem_empty p)
    exact ⟨h1, h2, h3⟩
  simp [fun p ↦ (h0 p).1, fun p ↦ (h0 p).2.1, fun p ↦ (h0 p).2.2]

/-- Restricting a weak parabolic solution from $(0, T)$ to $(0, T')$ for $T' \le T$. -/
theorem IsWeakParabolicSolution.mono {T T' : ℝ} {F : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsWeakParabolicSolution T F u) (hT : T' ≤ T) :
    IsWeakParabolicSolution T' F u := by
  have hsub : Ioo 0 T' ×ˢ (univ : Set ℝ) ⊆ Ioo 0 T ×ˢ univ :=
    Set.prod_mono (Ioo_subset_Ioo_right hT) Subset.rfl
  have hm : NullMeasurableSet (Ioo 0 T ×ˢ (univ : Set ℝ)) (volume.prod volume) :=
    (measurableSet_Ioo.prod MeasurableSet.univ).nullMeasurableSet
  refine ⟨hu.1.mono_set hsub, hu.2.1.mono_set hsub, fun φ hφ hcs hsupp ↦ ?_⟩
  have h1 := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hm hsub
    (f := fun p : ℝ × ℝ ↦ u p.1 p.2 * (-deriv (fun s ↦ φ s p.2) p.1 - deriv (deriv (φ p.1)) p.2))
    (ae_of_all _ fun p hp ↦ by
      obtain ⟨_, hdt, _, hdxx⟩ := eq_zero_of_notMem_tsupport (fun h ↦ hp.2 (hsupp h))
      simp [hdt, hdxx])
  have h2 := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hm hsub
    (f := fun p : ℝ × ℝ ↦ F p.1 p.2 (u p.1 p.2) * φ p.1 p.2)
    (ae_of_all _ fun p hp ↦ by
      rw [(eq_zero_of_notMem_tsupport (fun h ↦ hp.2 (hsupp h))).1, mul_zero])
  rw [← h1, ← h2]; exact hu.2.2 φ hφ hcs (hsupp.trans hsub)

private def shearEquiv (c : ℝ) : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (p.1, p.2 + c * p.1)
  invFun p := (p.1, p.2 - c * p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun :=
    measurable_fst.prodMk (measurable_snd.add (measurable_const.mul measurable_fst))
  measurable_invFun :=
    measurable_fst.prodMk (measurable_snd.sub (measurable_const.mul measurable_fst))

private lemma measurePreserving_shearEquiv (c : ℝ) :
    MeasurePreserving (shearEquiv c) (volume.prod volume) (volume.prod volume) := by
  refine ⟨(shearEquiv c).measurable, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  rw [Measure.map_apply (shearEquiv c).measurable (hs.prod ht),
    Measure.prod_apply ((shearEquiv c).measurable (hs.prod ht))]
  calc ∫⁻ x, volume (Prod.mk x ⁻¹' (shearEquiv c ⁻¹' (s ×ˢ t)))
      = ∫⁻ x, s.indicator (fun _ ↦ volume t) x := lintegral_congr fun x ↦ by
        by_cases hx : x ∈ s
        · simp only [Set.indicator_of_mem hx]
          have hset : Prod.mk x ⁻¹' (shearEquiv c ⁻¹' (s ×ˢ t)) =
              (fun y ↦ y + c * x) ⁻¹' t := by ext y; simp [shearEquiv, hx]
          rw [hset]
          exact (measurePreserving_add_right volume (c * x)).measure_preimage
            ht.nullMeasurableSet
        · simp only [Set.indicator_of_notMem hx]
          have hset : Prod.mk x ⁻¹' (shearEquiv c ⁻¹' (s ×ˢ t)) = ∅ := by
            ext y; simp [shearEquiv, hx]
          rw [hset, measure_empty]
    _ = volume s * volume t := by
        rw [lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ, mul_comm]

private lemma locallyIntegrable_comp_sub_mul {g : ℝ → ℝ} (hg : LocallyIntegrable g volume) (c : ℝ) :
    LocallyIntegrable (fun p : ℝ × ℝ ↦ g (p.2 - c * p.1)) (volume.prod volume) := by
  have hg_snd : LocallyIntegrable (fun q : ℝ × ℝ ↦ g q.2) (volume.prod volume) := fun q ↦ by
    obtain ⟨s, hs, hsi⟩ := hg q.2
    refine ⟨Icc (q.1 - 1) (q.1 + 1) ×ˢ s,
      prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) hs, ?_⟩
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact ((integrable_const (1 : ℝ)).mul_prod hsi).congr (ae_of_all _ fun p ↦ by simp)
  have hmp_symm := (measurePreserving_shearEquiv c).symm (shearEquiv c)
  have hcont_symm : Continuous (shearEquiv c).symm := by
    change Continuous (fun p : ℝ × ℝ ↦ (p.1, p.2 - c * p.1)); fun_prop
  intro p₀
  obtain ⟨s, hs_nhds, hs_int⟩ := hg_snd ((shearEquiv c).symm p₀)
  refine ⟨(shearEquiv c).symm ⁻¹' s, hcont_symm.continuousAt.preimage_mem_nhds hs_nhds, ?_⟩
  exact (hmp_symm.integrableOn_comp_preimage (shearEquiv c).symm.measurableEmbedding).mpr hs_int

end Helpers

/-! ### Section 3: Core Bridges, Symmetries, and Traveling Wave Reduction -/

section Bridges

/-- **Space-time shift invariance** of classical solutions for an autonomous reaction
$F(t, x, z) = f(z)$: for every $t_0 \ge 0$ and $x_0 \in \mathbb{R}$,
$(t, x) \mapsto u(t + t_0, x + x_0)$ is a global classical solution with initial datum
$x \mapsto u(t_0, x + x_0)$. -/
theorem isGlobalClassicalSolution_shift {f : ℝ → ℝ} {u₀ u}
    (hu : IsGlobalClassicalSolution (fun _ _ z ↦ f z) u₀ u) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (x₀ : ℝ) :
    IsGlobalClassicalSolution (fun _ _ z ↦ f z) (fun x ↦ u t₀ (x + x₀))
      (fun t x ↦ u (t + t₀) (x + x₀)) := by
  refine ⟨?_, fun x ↦ by simp, fun t ht x ↦ ?_⟩
  · exact hu.1.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 + t₀, p.2 + x₀)).continuousOn
      fun p hp ↦ ⟨add_nonneg hp.1 ht₀, mem_univ _⟩
  · obtain ⟨hdt, hcd, hpde⟩ := hu.2.2 (t + t₀) (by linarith) (x + x₀)
    have hdx : deriv (fun y ↦ u (t + t₀) (y + x₀)) = fun y ↦ deriv (u (t + t₀)) (y + x₀) :=
      funext fun y ↦ deriv_comp_add_const (u (t + t₀)) x₀ y
    exact ⟨hdt.comp t (differentiableAt_id.add_const t₀),
      hcd.comp x (contDiffAt_id.add contDiffAt_const), by
        rw [deriv_comp_add_const (fun s ↦ u s (x + x₀)) t₀ t, hdx,
          deriv_comp_add_const (deriv (u (t + t₀))) x₀ x, hpde]⟩

/-- **Classical-to-weak bridge.** Every global classical solution of
$\partial_t u - \partial_{xx} u = F(t, x, u)$ with continuous $\partial_t u$ and $\partial_{xx} u$
on $(0, T) \times \mathbb{R}$ is a weak parabolic solution on $(0, T) \times \mathbb{R}$. -/
theorem isWeakParabolicSolution_of_isGlobalClassicalSolution {T : ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsGlobalClassicalSolution F u₀ u)
    (ht_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u s p.2) p.1) (Ioo 0 T ×ˢ univ))
    (hxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (u p.1)) p.2) (Ioo 0 T ×ˢ univ)) :
    IsWeakParabolicSolution T F u := by
  have hm_dom : MeasurableSet (Ioo 0 T ×ˢ (univ : Set ℝ)) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have hu_cont : ContinuousOn (Function.uncurry u) (Ioo 0 T ×ˢ univ) :=
    hu.1.mono (Set.prod_mono (fun t ht ↦ ht.1.le) Subset.rfl)
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2 (u p.1 p.2)) (Ioo 0 T ×ˢ univ) :=
    (ht_cont.sub hxx_cont).congr fun p hp ↦ (hu.2.2 p.1 hp.1.1 p.2).2.2.symm
  refine ⟨hu_cont.locallyIntegrableOn hm_dom, hF_cont.locallyIntegrableOn hm_dom,
    fun φ hφ hcs hsupp ↦ ?_⟩
  by_cases hne : (tsupport (Function.uncurry φ)).Nonempty
  · obtain ⟨a, b, R, ha, hab, hbT, hR, hbox⟩ := exists_box_of_isCompact_subset_Ioo hcs hne hsupp
    set B : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-R) R
    have hBc : IsCompact B := isCompact_Icc.prod isCompact_Icc
    have hBm : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
    have hB_sub : B ⊆ Ioo 0 T ×ˢ univ := fun p hp ↦
      ⟨⟨lt_of_lt_of_le ha hp.1.1, lt_of_le_of_lt hp.1.2 hbT⟩, mem_univ _⟩
    have hts_B : tsupport (Function.uncurry φ) ⊆ B :=
      hbox.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have hL_eq : ∫ p in Ioo 0 T ×ˢ univ,
        u p.1 p.2 * (-deriv (fun s ↦ φ s p.2) p.1 - deriv (deriv (φ p.1)) p.2)
        ∂(volume.prod volume) =
        ∫ p in B, u p.1 p.2 * (-deriv (fun s ↦ φ s p.2) p.1 - deriv (deriv (φ p.1)) p.2)
          ∂(volume.prod volume) :=
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hm_dom.nullMeasurableSet hB_sub
        (ae_of_all _ fun p hp ↦ by
          obtain ⟨_, hdt, _, hdxx⟩ := eq_zero_of_notMem_tsupport (fun h ↦ hp.2 (hts_B h))
          simp [hdt, hdxx])
    have hR_eq : ∫ p in Ioo 0 T ×ˢ univ,
        F p.1 p.2 (u p.1 p.2) * φ p.1 p.2 ∂(volume.prod volume) =
        ∫ p in B, (deriv (fun s ↦ u s p.2) p.1 - deriv (deriv (u p.1)) p.2) * φ p.1 p.2
          ∂(volume.prod volume) := by
      rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hm_dom.nullMeasurableSet hB_sub
        (ae_of_all _ fun p hp ↦ by
          rw [(eq_zero_of_notMem_tsupport (fun h ↦ hp.2 (hts_B h))).1, mul_zero])]
      exact setIntegral_congr_fun hBm fun p hp ↦ by rw [← (hu.2.2 p.1 (hB_sub hp).1.1 p.2).2.2]
    have hcd_dxx : Continuous (fun p : ℝ × ℝ ↦ deriv (deriv (φ p.1)) p.2) := by
      have h2 := (contDiff_iteratedDeriv_space hφ 2).continuous
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h2
    have hint_ut : IntegrableOn (fun p : ℝ × ℝ ↦ u p.1 p.2 * (-deriv (fun s ↦ φ s p.2) p.1))
        B (volume.prod volume) :=
      ((hu_cont.mono hB_sub).mul (continuous_deriv_time hφ).neg.continuousOn).integrableOn_compact
        hBc
    have hint_uxx : IntegrableOn (fun p : ℝ × ℝ ↦ u p.1 p.2 * deriv (deriv (φ p.1)) p.2)
        B (volume.prod volume) :=
      ((hu_cont.mono hB_sub).mul hcd_dxx.continuousOn).integrableOn_compact hBc
    have hint_dt : IntegrableOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u s p.2) p.1 * φ p.1 p.2)
        B (volume.prod volume) :=
      ((ht_cont.mono hB_sub).mul hφ.continuous.continuousOn).integrableOn_compact hBc
    have hint_dxx : IntegrableOn (fun p : ℝ × ℝ ↦ deriv (deriv (u p.1)) p.2 * φ p.1 p.2)
        B (volume.prod volume) :=
      ((hxx_cont.mono hB_sub).mul hφ.continuous.continuousOn).integrableOn_compact hBc
    have htime_ibp :
        ∫ p in B, u p.1 p.2 * (-deriv (fun s ↦ φ s p.2) p.1) ∂(volume.prod volume) =
          ∫ p in B, deriv (fun s ↦ u s p.2) p.1 * φ p.1 p.2 ∂(volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict] at hint_ut hint_dt
      rw [← Measure.prod_restrict, integral_prod_symm _ hint_ut, integral_prod_symm _ hint_dt]
      refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
      dsimp only
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
      have hφa : φ a x = 0 := (eq_zero_of_notMem_tsupport (fun h ↦ (hbox h).1.1.ne' rfl)).1
      have hφb : φ b x = 0 := (eq_zero_of_notMem_tsupport (fun h ↦ (hbox h).1.2.ne' rfl)).1
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (u := fun s ↦ u s x) (v := fun s ↦ φ s x)
        (u' := fun s ↦ deriv (fun τ ↦ u τ x) s) (v' := fun s ↦ deriv (fun τ ↦ φ τ x) s)
        (by
          rw [uIcc_of_le hab.le]
          exact hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun t ht ↦ hB_sub ⟨ht, hx⟩))
        (hφ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
        (fun t ht ↦ by
          rw [min_eq_left hab.le, max_eq_right hab.le] at ht
          exact (hu.2.2 t (ha.trans ht.1) x).1.hasDerivAt)
        (fun t _ ↦ hasDerivAt_time_deriv hφ t x)
        (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hab.le]
          exact ht_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun t ht ↦ hB_sub ⟨ht, hx⟩)))
        (((continuous_deriv_time hφ).comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable a b)
      have hneg : ∫ s in a..b, u s x * (-deriv (fun τ ↦ φ τ x) s) =
          -(∫ s in a..b, u s x * deriv (fun τ ↦ φ τ x) s) := by
        simp_rw [mul_neg, intervalIntegral.integral_neg]
      rw [hneg, hibp, hφa, hφb]; ring
    have hspace_ibp :
        ∫ p in B, u p.1 p.2 * deriv (deriv (φ p.1)) p.2 ∂(volume.prod volume) =
          ∫ p in B, deriv (deriv (u p.1)) p.2 * φ p.1 p.2 ∂(volume.prod volume) := by
      rw [setIntegral_prod _ hint_uxx, setIntegral_prod _ hint_dxx]
      refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
      dsimp only
      have hR_le : -R ≤ R := by linarith
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR_le,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR_le]
      have hφL := eq_zero_of_notMem_tsupport (φ := φ) (t := t) (x := -R)
        (fun h ↦ (hbox h).2.1.ne' rfl)
      have hφR := eq_zero_of_notMem_tsupport (φ := φ) (t := t) (x := R)
        (fun h ↦ (hbox h).2.2.ne' rfl)
      have hu2 : ContDiff ℝ 2 (u t) :=
        contDiff_iff_contDiffAt.mpr fun x ↦ (hu.2.2 t (lt_of_lt_of_le ha ht.1) x).2.1
      have hu1 : ContDiff ℝ 1 (deriv (u t)) := ((contDiff_succ_iff_deriv (n := 1)).mp hu2).2.2
      have hφ_s : ContDiff ℝ ∞ (φ t) := hφ.comp (contDiff_const.prodMk contDiff_id)
      have hφ1 : ContDiff ℝ 1 (deriv (φ t)) :=
        ((contDiff_succ_iff_deriv (n := 1)).mp (hφ_s.of_le (by norm_cast))).2.2
      have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (a := -R) (b := R) (u := u t) (v := deriv (φ t)) (u' := deriv (u t))
        (v' := deriv (deriv (φ t)))
        hu2.continuous.continuousOn hφ1.continuous.continuousOn
        (fun x _ ↦ (hu2.differentiable (by norm_num) x).hasDerivAt)
        (fun x _ ↦ (hφ1.differentiable one_ne_zero x).hasDerivAt)
        (hu1.continuous.intervalIntegrable (-R) R)
        ((hφ1.continuous_deriv le_rfl).intervalIntegrable (-R) R)
      have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (a := -R) (b := R) (u := deriv (u t)) (v := φ t) (u' := deriv (deriv (u t)))
        (v' := deriv (φ t))
        hu1.continuous.continuousOn hφ_s.continuous.continuousOn
        (fun x _ ↦ (hu1.differentiable one_ne_zero x).hasDerivAt)
        (fun x _ ↦ (hφ_s.differentiable (by simp) x).hasDerivAt)
        ((hu1.continuous_deriv le_rfl).intervalIntegrable (-R) R)
        (hφ1.continuous.intervalIntegrable (-R) R)
      rw [hibp1, hφL.2.2.1, hφR.2.2.1, mul_zero, mul_zero, sub_self, zero_sub,
        hibp2, hφL.1, hφR.1, mul_zero, mul_zero, sub_self, zero_sub, neg_neg]
    rw [hL_eq, hR_eq]
    have hL_sp : (fun p : ℝ × ℝ ↦
        u p.1 p.2 * (-deriv (fun s ↦ φ s p.2) p.1 - deriv (deriv (φ p.1)) p.2)) =
        fun p : ℝ × ℝ ↦ u p.1 p.2 * (-deriv (fun s ↦ φ s p.2) p.1) -
          u p.1 p.2 * deriv (deriv (φ p.1)) p.2 := funext fun p ↦ by ring
    have hR_sp : (fun p : ℝ × ℝ ↦
        (deriv (fun s ↦ u s p.2) p.1 - deriv (deriv (u p.1)) p.2) * φ p.1 p.2) =
        fun p : ℝ × ℝ ↦ deriv (fun s ↦ u s p.2) p.1 * φ p.1 p.2 -
          deriv (deriv (u p.1)) p.2 * φ p.1 p.2 := funext fun p ↦ by ring
    rw [hL_sp, integral_sub hint_ut hint_uxx, hR_sp, integral_sub hint_dt hint_dxx,
      htime_ibp, hspace_ibp]
  · exact weak_eq_of_tsupport_empty (not_nonempty_iff_eq_empty.mp hne)

private def timeRevHomeo (T : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (T - p.1, p.2)
  invFun p := (T - p.1, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := (continuous_const.sub continuous_fst).prodMk continuous_snd
  continuous_invFun := (continuous_const.sub continuous_fst).prodMk continuous_snd

private lemma measurePreserving_timeRevHomeo (T : ℝ) :
    MeasurePreserving (timeRevHomeo T) (volume.prod volume) (volume.prod volume) :=
  (Measure.measurePreserving_sub_left volume T).prod (MeasurePreserving.id volume)

private lemma timeRevHomeo_preimage_strip (T : ℝ) :
    timeRevHomeo T ⁻¹' (Ioo 0 T ×ˢ (univ : Set ℝ)) = Ioo 0 T ×ˢ univ := by
  ext ⟨t, x⟩
  change (0 < T - t ∧ T - t < T) ∧ True ↔ (0 < t ∧ t < T) ∧ True
  exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨⟨by linarith, by linarith⟩, trivial⟩,
    fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨⟨by linarith, by linarith⟩, trivial⟩⟩

private lemma locallyIntegrableOn_timeRev_iff {T : ℝ} {g : ℝ × ℝ → ℝ} :
    LocallyIntegrableOn (fun p : ℝ × ℝ ↦ g (T - p.1, p.2))
      (Ioo 0 T ×ˢ univ) (volume.prod volume) ↔
      LocallyIntegrableOn g (Ioo 0 T ×ˢ univ) (volume.prod volume) := by
  have hmap : ∀ {h : ℝ × ℝ → ℝ},
      LocallyIntegrableOn h (Ioo 0 T ×ˢ univ) (volume.prod volume) →
      LocallyIntegrableOn (fun p : ℝ × ℝ ↦ h (T - p.1, p.2))
        (Ioo 0 T ×ˢ univ) (volume.prod volume) := fun {h} hh p hp ↦ by
    have hp' : timeRevHomeo T p ∈ Ioo 0 T ×ˢ (univ : Set ℝ) := by
      rw [← mem_preimage, timeRevHomeo_preimage_strip]; exact hp
    obtain ⟨s, hs_nhds, hs_int⟩ := hh (timeRevHomeo T p) hp'
    refine ⟨timeRevHomeo T ⁻¹' s, ?_,
      ((measurePreserving_timeRevHomeo T).integrableOn_comp_preimage
        (timeRevHomeo T).toMeasurableEquiv.measurableEmbedding).mpr hs_int⟩
    rw [mem_nhdsWithin] at hs_nhds ⊢
    obtain ⟨U, hU_open, hU_mem, hU_sub⟩ := hs_nhds
    refine ⟨timeRevHomeo T ⁻¹' U, hU_open.preimage (timeRevHomeo T).continuous, hU_mem, fun q hq ↦
      hU_sub ⟨hq.1, by have := hq.2; rwa [← timeRevHomeo_preimage_strip T] at this⟩⟩
  exact ⟨fun h ↦ by simpa only [sub_sub_cancel] using hmap h, hmap⟩

/-- **Time-reversal equivalence** between forward and backward weak parabolic equations on
$(0, T) \times \mathbb{R}$: $u(t, x) = v(T - t, x)$ is a weak forward solution of
$\partial_t u - \partial_{xx} u = G(T - t, x, u)$ iff $v$ is a weak backward solution of
$-\partial_t v - \partial_{xx} v = G(t, x, v)$. -/
theorem isWeakParabolicSolution_timeReverse_iff {T : ℝ} {G : ℝ → ℝ → ℝ → ℝ} {v : ℝ → ℝ → ℝ} :
    IsWeakParabolicSolution T (fun t x z ↦ G (T - t) x z) (fun t x ↦ v (T - t) x) ↔
      IsWeakBackwardParabolicSolution T G v := by
  have hmp := measurePreserving_timeRevHomeo T
  have hemb := (timeRevHomeo T).toMeasurableEquiv.measurableEmbedding
  have himg := timeRevHomeo_preimage_strip T
  have hderiv_rev : ∀ (φ : ℝ → ℝ → ℝ), ContDiff ℝ ∞ (Function.uncurry φ) → ∀ s x,
      deriv (fun τ ↦ φ (T - τ) x) s = -deriv (fun τ ↦ φ τ x) (T - s) := fun φ hφ s x ↦ by
    have hd := TauCeti.hasDerivAt_parameterCurve_uncurry (hφ.differentiable (by simp) (T - s, x))
    have hcomp : HasDerivAt (fun τ ↦ φ (T - τ) x)
        (-fderiv ℝ (Function.uncurry φ) (T - s, x) (1, 0)) s := by
      simpa [Function.comp_def] using hd.comp s ((hasDerivAt_const s T).sub (hasDerivAt_id s))
    rw [hcomp.deriv, hd.deriv]
  have htest : ∀ (φ : ℝ → ℝ → ℝ), ContDiff ℝ ∞ (Function.uncurry φ) →
      HasCompactSupport (Function.uncurry φ) → tsupport (Function.uncurry φ) ⊆ Ioo 0 T ×ˢ univ →
      ContDiff ℝ ∞ (Function.uncurry fun s x ↦ φ (T - s) x) ∧
        HasCompactSupport (Function.uncurry fun s x ↦ φ (T - s) x) ∧
        tsupport (Function.uncurry fun s x ↦ φ (T - s) x) ⊆ Ioo 0 T ×ˢ univ := by
    intro φ hφ hcs hsupp
    have hfun : Function.uncurry (fun s x ↦ φ (T - s) x) =
        Function.uncurry φ ∘ timeRevHomeo T := rfl
    refine ⟨hφ.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd),
      hfun ▸ hcs.comp_homeomorph (timeRevHomeo T), ?_⟩
    rw [hfun, tsupport_comp_eq_preimage _ (timeRevHomeo T)]
    exact fun p hp ↦ himg ▸ hsupp hp
  have hint_ch : ∀ (φ : ℝ → ℝ → ℝ), ContDiff ℝ ∞ (Function.uncurry φ) →
      (∫ p in Ioo 0 T ×ˢ univ,
          v (T - p.1) p.2 * (-deriv (fun s ↦ φ s p.2) p.1 - deriv (deriv (φ p.1)) p.2)
          ∂(volume.prod volume) =
        ∫ q in Ioo 0 T ×ˢ univ,
          v q.1 q.2 * (deriv (fun s ↦ φ (T - s) q.2) q.1 - deriv (deriv (φ (T - q.1))) q.2)
          ∂(volume.prod volume)) ∧
      (∫ p in Ioo 0 T ×ˢ univ,
          G (T - p.1) p.2 (v (T - p.1) p.2) * φ p.1 p.2 ∂(volume.prod volume) =
        ∫ q in Ioo 0 T ×ˢ univ,
          G q.1 q.2 (v q.1 q.2) * φ (T - q.1) q.2 ∂(volume.prod volume)) := fun φ hφ ↦ by
    refine ⟨?_, ?_⟩
    · have hc := hmp.setIntegral_preimage_emb hemb (fun q : ℝ × ℝ ↦
        v q.1 q.2 * (deriv (fun s ↦ φ (T - s) q.2) q.1 - deriv (deriv (φ (T - q.1))) q.2))
        (Ioo 0 T ×ˢ univ)
      rw [himg] at hc; rw [← hc]
      refine setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun p _ ↦ ?_
      change v (T - p.1) p.2 * (-deriv (fun s ↦ φ s p.2) p.1 - deriv (deriv (φ p.1)) p.2) =
        v (T - p.1) p.2 * (deriv (fun s ↦ φ (T - s) p.2) (T - p.1) -
          deriv (deriv (φ (T - (T - p.1)))) p.2)
      rw [hderiv_rev φ hφ (T - p.1) p.2, sub_sub_cancel]
    · have hc := hmp.setIntegral_preimage_emb hemb
        (fun q : ℝ × ℝ ↦ G q.1 q.2 (v q.1 q.2) * φ (T - q.1) q.2) (Ioo 0 T ×ˢ univ)
      rw [himg] at hc; rw [← hc]
      refine setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun p _ ↦ ?_
      change G (T - p.1) p.2 (v (T - p.1) p.2) * φ p.1 p.2 =
        G (T - p.1) p.2 (v (T - p.1) p.2) * φ (T - (T - p.1)) p.2
      rw [sub_sub_cancel]
  have hv_loc : LocallyIntegrableOn (Function.uncurry fun t x ↦ v (T - t) x)
      (Ioo 0 T ×ˢ univ) (volume.prod volume) ↔
      LocallyIntegrableOn (Function.uncurry v) (Ioo 0 T ×ˢ univ) (volume.prod volume) := by
    have heq : Function.uncurry (fun t x ↦ v (T - t) x) =
        fun p ↦ Function.uncurry v (T - p.1, p.2) := funext fun ⟨_, _⟩ ↦ rfl
    rw [heq]; exact locallyIntegrableOn_timeRev_iff
  rw [isWeakParabolicSolution_iff, isWeakBackwardParabolicSolution_iff, hv_loc,
    locallyIntegrableOn_timeRev_iff (g := fun p ↦ G p.1 p.2 (v p.1 p.2))]
  refine ⟨fun ⟨hv, hG, hint⟩ ↦ ⟨hv, hG, fun ψ hψ hcs hsupp ↦ ?_⟩,
    fun ⟨hv, hG, hint⟩ ↦ ⟨hv, hG, fun φ hφ hcs hsupp ↦ ?_⟩⟩
  · obtain ⟨hφ, hcs', hsupp'⟩ := htest ψ hψ hcs hsupp
    have hch := hint_ch (fun s x ↦ ψ (T - s) x) hφ
    simp only [sub_sub_cancel] at hch
    rw [← hch.1, ← hch.2]; exact hint _ hφ hcs' hsupp'
  · obtain ⟨hψ, hcs', hsupp'⟩ := htest φ hφ hcs hsupp
    have hch := hint_ch φ hφ
    rw [hch.1, hch.2]; exact hint _ hψ hcs' hsupp'

/-- **Time-reversal symmetry**: if $v$ solves $-\partial_t v - \partial_{xx} v = G(t, x, v)$
weakly on $(0, T) \times \mathbb{R}$, then $u(t, x) = v(T - t, x)$ is a weak forward parabolic
solution of $\partial_t u - \partial_{xx} u = G(T - t, x, u)$ on $(0, T) \times \mathbb{R}$. -/
theorem isWeakParabolicSolution_timeReverse_of_backward_adjoint {T : ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    {v : ℝ → ℝ → ℝ} (hv : IsWeakBackwardParabolicSolution T G v) :
    IsWeakParabolicSolution T (fun t x z ↦ G (T - t) x z) (fun t x ↦ v (T - t) x) :=
  isWeakParabolicSolution_timeReverse_iff.mpr hv

/-- The traveling-wave ansatz $(t, x) \mapsto \Theta(x - c t)$ with profile $\Theta$ and speed $c$.
-/
def travelingWaveSol (Θ : ℝ → ℝ) (c : ℝ) (t x : ℝ) : ℝ := Θ (x - c * t)

lemma travelingWaveSol_def (Θ : ℝ → ℝ) (c : ℝ) :
    travelingWaveSol Θ c = fun t x ↦ Θ (x - c * t) := rfl

@[simp, grind =]
lemma travelingWaveSol_apply (Θ : ℝ → ℝ) (c t x : ℝ) :
    travelingWaveSol Θ c t x = Θ (x - c * t) := rfl

lemma continuous_travelingWaveSol {Θ : ℝ → ℝ} (hΘ : Continuous Θ) (c : ℝ) :
    Continuous (Function.uncurry (travelingWaveSol Θ c)) :=
  hΘ.comp (continuous_snd.sub (continuous_const.mul continuous_fst))

/-- **Classical traveling-wave bridge.** If $\Theta \in C^2(\mathbb{R})$ solves the traveling-wave
ODE $-\Theta'' - c \Theta' = f(\Theta)$, then $(t, x) \mapsto \Theta(x - c t)$ is a global
classical solution of $\partial_t u - \partial_{xx} u = f(u)$ with initial datum $\Theta$. -/
theorem isGlobalClassicalSolution_travelingWaveSol {f Θ : ℝ → ℝ} {c : ℝ}
    (hΘ : ContDiff ℝ 2 Θ) (hode : ∀ s, -deriv (deriv Θ) s - c * deriv Θ s = f (Θ s)) :
    IsGlobalClassicalSolution (fun _ _ z ↦ f z) Θ (travelingWaveSol Θ c) := by
  refine ⟨(continuous_travelingWaveSol hΘ.continuous c).continuousOn, fun x ↦ by simp,
    fun t _ x ↦ ?_⟩
  have hdt : HasDerivAt (fun s ↦ Θ (x - c * s)) (-c * deriv Θ (x - c * t)) t := by
    have hlin : HasDerivAt (fun s ↦ x - c * s) (-c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).const_sub x
    simpa [Function.comp_def, mul_comm] using
      ((hΘ.differentiable (by norm_num) (x - c * t)).hasDerivAt).comp t hlin
  have hdx : deriv (travelingWaveSol Θ c t) = fun y ↦ deriv Θ (y - c * t) := funext fun y ↦
    deriv_comp_sub_const Θ (c * t) y
  have hdxx : deriv (deriv (travelingWaveSol Θ c t)) x = deriv (deriv Θ) (x - c * t) := by
    rw [hdx]; exact deriv_comp_sub_const (deriv Θ) (c * t) x
  refine ⟨hdt.differentiableAt, (hΘ.contDiffAt).comp x (contDiffAt_id.sub contDiffAt_const), ?_⟩
  rw [show (fun s ↦ travelingWaveSol Θ c s x) = fun s ↦ Θ (x - c * s) from rfl, hdt.deriv, hdxx,
    travelingWaveSol_apply]
  linarith [hode (x - c * t)]

/-- Smoothness, support enclosure, and derivative identities for the time-averaged shifted test
function $\psi(y) = \int_a^b \varphi(t, y + c t)\,\mathrm{d}t$. -/
private lemma travelingWave_test_props {φ : ℝ → ℝ → ℝ} {a b R c : ℝ}
    (hφ : ContDiff ℝ ∞ (Function.uncurry φ)) (hab : a ≤ b)
    (hbox : tsupport (Function.uncurry φ) ⊆ Ioo a b ×ˢ Ioo (-R) R) :
    let Φ : ℝ → ℝ → ℝ := fun t y ↦ φ t (y + c * t)
    let ψ : ℝ → ℝ := fun y ↦ ∫ t in a..b, Φ t y
    let K : ℝ := max R 0 + |c| * max |a| |b| + 1
    (∀ q : ℝ × ℝ, q ∉ Icc a b ×ˢ Icc (-K) K →
      (q.1, q.2 + c * q.1) ∉ tsupport (Function.uncurry φ)) ∧
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ y, y ∉ Icc (-K) K → ψ y = 0 ∧ deriv ψ y = 0 ∧ deriv (deriv ψ) y = 0) ∧
      (∀ y, deriv ψ y = ∫ t in a..b, deriv (Φ t) y) ∧
      (∀ y, deriv (deriv ψ) y = ∫ t in a..b, deriv (deriv (Φ t)) y) := by
  intro Φ ψ K
  have hK_pos : 0 < K := by positivity
  have hΦ_cd : ContDiff ℝ ∞ (Function.uncurry Φ) :=
    hφ.comp (contDiff_fst.prodMk (contDiff_snd.add (contDiff_const.mul contDiff_fst)))
  have hnot_out : ∀ q : ℝ × ℝ, q ∉ Icc a b ×ˢ Icc (-K) K →
      (q.1, q.2 + c * q.1) ∉ tsupport (Function.uncurry φ) := fun q hq hmem ↦ by
    have hm := hbox hmem
    apply hq; refine ⟨⟨hm.1.1.le, hm.1.2.le⟩, abs_le.mp ?_⟩
    have hct : |c * q.1| ≤ |c| * max |a| |b| := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (abs_nonneg c)
      exact ⟨by linarith [hm.1.1, le_max_left |a| |b|, neg_le_abs a],
        by linarith [hm.1.2, le_max_right |a| |b|, le_abs_self b]⟩
    have hyc : |q.2 + c * q.1| < R := abs_lt.mpr hm.2
    have htri : |q.2| ≤ |q.2 + c * q.1| + |c * q.1| := by
      simpa [sub_eq_add_neg] using abs_add_le (q.2 + c * q.1) (-(c * q.1))
    linarith [le_max_left R 0]
  have hiter_zero : ∀ k : ℕ, ∀ t ∈ Icc a b, ∀ y ∉ Icc (-K) K,
      iteratedDeriv k (Φ t) y = 0 := fun k t ht y hy ↦ by
    have hev : Φ t =ᶠ[𝓝 y] 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy] with z hz
      exact (eq_zero_of_notMem_tsupport (hnot_out (t, z) (fun h ↦ hz h.2))).1
    simpa using hev.iteratedDeriv_eq k
  have hψ_out : ∀ y ∉ Icc (-K) K, ψ y = 0 ∧ deriv ψ y = 0 ∧ deriv (deriv ψ) y = 0 := fun y hy ↦ by
    have hval : ∀ z ∉ Icc (-K) K, ψ z = 0 := fun z hz ↦ by
      have hz0 : ∀ t ∈ uIcc a b, Φ t z = 0 := fun t ht ↦ by
        rw [uIcc_of_le hab] at ht; simpa using hiter_zero 0 t ht z hz
      change ∫ t in a..b, Φ t z = 0
      rw [intervalIntegral.integral_congr hz0, intervalIntegral.integral_zero]
    have hev : ψ =ᶠ[𝓝 y] 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy] with z hz using hval z hz
    have hd_ev : deriv ψ =ᶠ[𝓝 y] 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy] with z hz
      have hze : ψ =ᶠ[𝓝 z] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hz] with w hw using hval w hw
      rw [hze.deriv_eq]; simp
    exact ⟨hev.self_of_nhds, by rw [hev.deriv_eq]; simp, by rw [hd_ev.deriv_eq]; simp⟩
  have hcs_ψ : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    fun y hy ↦ by by_contra hnot; exact hy (hψ_out y hnot).1
  have hbdd : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ t ∈ Icc a b, ∀ y : ℝ, ‖iteratedFDeriv ℝ k (Φ t) y‖ ≤ M := fun k ↦ by
    obtain ⟨M, hM⟩ :=
      (isCompact_Icc.prod (isCompact_Icc (a := -K) (b := K))).exists_bound_of_continuousOn
        (contDiff_iteratedDeriv_space hΦ_cd k).continuous.abs.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun t ht y ↦ ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    by_cases hy : y ∈ Icc (-K) K
    · have := hM (t, y) ⟨ht, hy⟩
      rw [Real.norm_eq_abs, abs_abs] at this; exact this.trans (le_max_left _ _)
    · rw [hiter_zero k t ht y hy, abs_zero]; exact le_max_right _ _
  choose M _ hM using hbdd
  have hcont_ifd : ∀ (k : ℕ) (y : ℝ), Continuous (fun t ↦ iteratedFDeriv ℝ k (Φ t) y) := by
    intro k y
    have heq : (fun t ↦ iteratedFDeriv ℝ k (Φ t) y) =
        fun t ↦ ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ (iteratedDeriv k (Φ t) y) :=
      funext fun t ↦ congrFun (iteratedFDeriv_eq_equiv_comp (𝕜 := ℝ) (n := k) (f := Φ t)) y
    rw [heq]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).continuous.comp
      ((contDiff_iteratedDeriv_space hΦ_cd k).continuous.comp
        (continuous_id.prodMk continuous_const))
  have hcd_all : ∀ N : ℕ, ContDiff ℝ N ψ ∧
      ∀ k ≤ N, iteratedFDeriv ℝ k ψ = fun y ↦ ∫ t in a..b, iteratedFDeriv ℝ k (Φ t) y := fun N ↦ by
    have hu : ∀ᵐ t ∂volume.restrict (Ι a b), ContDiff ℝ N (Φ t) := ae_of_all _ fun t ↦
      (hΦ_cd.comp (contDiff_const.prodMk contDiff_id)).of_le (by exact_mod_cast le_top)
    have hmeas : ∀ k ≤ N, ∀ y,
        AEStronglyMeasurable (fun t ↦ iteratedFDeriv ℝ k (Φ t) y) (volume.restrict (Ι a b)) :=
      fun k _ y ↦ (hcont_ifd k y).aestronglyMeasurable
    have hub : ∀ k ≤ N, ∀ᵐ t ∂volume.restrict (Ι a b), ∀ y,
        ‖iteratedFDeriv ℝ k (Φ t) y‖ ≤ M k := fun k _ ↦ by
      rw [uIoc_of_le hab, ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun t ht y ↦ hM k t ⟨ht.1.le, ht.2⟩ y
    exact ⟨TauCeti.contDiff_intervalIntegral hu hmeas (fun _ _ ↦ intervalIntegrable_const) hub,
      fun k hk ↦ TauCeti.iteratedFDeriv_intervalIntegral hu hmeas
        (fun _ _ ↦ intervalIntegrable_const) hub hk⟩
  have hcomm_iter : ∀ (k : ℕ) (y : ℝ),
      iteratedDeriv k ψ y = ∫ t in a..b, iteratedDeriv k (Φ t) y := fun k y ↦ by
    have hk := congrFun ((hcd_all k).2 k le_rfl) y
    have hci := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ
      (fun _ ↦ 1)).intervalIntegral_comp_comm (a := a) (b := b) (μ := volume)
      (f := fun t ↦ iteratedFDeriv ℝ k (Φ t) y) ((hcont_ifd k y).intervalIntegrable a b)
    simpa only [iteratedDeriv_eq_iteratedFDeriv, hk, ContinuousMultilinearMap.apply_apply]
      using hci.symm
  refine ⟨hnot_out, contDiff_infty.mpr fun N ↦ (hcd_all N).1, hcs_ψ, hψ_out,
    fun y ↦ by simpa [iteratedDeriv_one] using hcomm_iter 1 y,
    fun y ↦ by simpa [iteratedDeriv_succ, iteratedDeriv_zero] using hcomm_iter 2 y⟩

private lemma travelingWave_chain_rule {φ : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ ∞ (Function.uncurry φ))
    (c t y : ℝ) :
    -deriv (fun s ↦ φ s (y + c * t)) t - deriv (deriv (φ t)) (y + c * t) =
      -deriv (fun s ↦ φ s (y + c * s)) t + c * deriv (fun z ↦ φ t (z + c * t)) y -
        deriv (deriv (fun z ↦ φ t (z + c * t))) y := by
  set Φ : ℝ → ℝ → ℝ := fun s z ↦ φ s (z + c * s)
  have hdiff := hφ.differentiable (by simp) (t, y + c * t)
  have hγ : HasDerivAt (fun s ↦ y + c * s) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add y
  have hc_t := TauCeti.hasDerivAt_comp_prodMk hdiff hγ
  have hdt_Φ : deriv (fun s ↦ Φ s y) t =
      deriv (fun s ↦ φ s (y + c * t)) t + c * deriv (φ t) (y + c * t) := by
    change deriv (fun s ↦ Function.uncurry φ (s, y + c * s)) t = _
    rw [hc_t.deriv, (TauCeti.hasDerivAt_parameterCurve_uncurry hdiff).deriv,
      (TauCeti.hasDerivAt_timeSlice_uncurry hdiff).deriv]
    simp only [timeFDeriv_apply, spatialFDeriv_apply]
    have hlin : fderiv ℝ (Function.uncurry φ) (t, y + c * t) (0, c) =
        c * fderiv ℝ (Function.uncurry φ) (t, y + c * t) (0, 1) := by
      have : ((0 : ℝ), c) = c • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [this, map_smul, smul_eq_mul]
    rw [hlin]
  have hdx_Φ : deriv (Φ t) y = deriv (φ t) (y + c * t) := deriv_comp_add_const (φ t) (c * t) y
  have hdxx_Φ : deriv (deriv (Φ t)) y = deriv (deriv (φ t)) (y + c * t) := by
    rw [show deriv (Φ t) = fun z ↦ deriv (φ t) (z + c * t) from
      funext fun z ↦ deriv_comp_add_const (φ t) (c * t) z]
    exact deriv_comp_add_const (deriv (φ t)) (c * t) y
  rw [hdt_Φ, hdx_Φ, hdxx_Φ]; ring

private lemma travelingWave_fubini_lhs {Θ : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {a b K c : ℝ}
    (hΘ : Continuous Θ) (hΦ_cd : ContDiff ℝ ∞ (Function.uncurry Φ)) (hab : a ≤ b)
    (h0a : ∀ y, Φ a y = 0) (h0b : ∀ y, Φ b y = 0)
    (hψ_d1 : ∀ y, deriv ψ y = ∫ t in a..b, deriv (Φ t) y)
    (hψ_d2 : ∀ y, deriv (deriv ψ) y = ∫ t in a..b, deriv (deriv (Φ t)) y) :
    ∫ q in Icc a b ×ˢ Icc (-K) K,
        Θ q.2 * (-deriv (fun s ↦ Φ s q.2) q.1 + c * deriv (Φ q.1) q.2 -
          deriv (deriv (Φ q.1)) q.2) ∂(volume.prod volume) =
      ∫ y in Icc (-K) K, Θ y * (c * deriv ψ y - deriv (deriv ψ) y) := by
  have hΦ_dxx : Continuous (fun q : ℝ × ℝ ↦ deriv (deriv (Φ q.1)) q.2) := by
    have h2 := (contDiff_iteratedDeriv_space hΦ_cd 2).continuous
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h2
  have hint_L : IntegrableOn (fun q : ℝ × ℝ ↦
      Θ q.2 * (-deriv (fun s ↦ Φ s q.2) q.1 + c * deriv (Φ q.1) q.2 -
        deriv (deriv (Φ q.1)) q.2)) (Icc a b ×ˢ Icc (-K) K) (volume.prod volume) :=
    ((hΘ.comp continuous_snd).mul
      (((continuous_deriv_time hΦ_cd).neg.add
        (continuous_const.mul (contDiff_deriv_space hΦ_cd).continuous)).sub
        hΦ_dxx)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [IntegrableOn, ← Measure.prod_restrict] at hint_L
  rw [← Measure.prod_restrict, integral_prod_symm _ hint_L]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  dsimp only
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul]
  have hd1 : IntervalIntegrable (fun t ↦ -deriv (fun s ↦ Φ s y) t) volume a b :=
    ((continuous_deriv_time hΦ_cd).neg.comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hd2 : IntervalIntegrable (fun t ↦ c * deriv (Φ t) y) volume a b :=
    (continuous_const.mul ((contDiff_deriv_space hΦ_cd).continuous.comp
      (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
  have hd3 : IntervalIntegrable (fun t ↦ deriv (deriv (Φ t)) y) volume a b :=
    (hΦ_dxx.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hftc : ∫ t in a..b, deriv (fun s ↦ Φ s y) t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_time_deriv hΦ_cd t y)
      (((continuous_deriv_time hΦ_cd).comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable a b),
      h0a y, h0b y, sub_self]
  rw [intervalIntegral.integral_sub (hd1.add hd2) hd3, intervalIntegral.integral_add hd1 hd2,
    intervalIntegral.integral_neg, hftc, neg_zero, zero_add,
    intervalIntegral.integral_const_mul, ← hψ_d1 y, ← hψ_d2 y]

/-- **Weak traveling-wave bridge.** If $\Theta : \mathbb{R} \to \mathbb{R}$ is continuous,
$M$ and $f \circ \Theta$ are locally integrable on $\mathbb{R}$, and $\Theta$ satisfies the
distributional traveling-wave ODE $-\Theta'' - c \Theta' = f(\Theta) - M \Theta$, i.e.
$$\int_{\mathbb{R}} \Theta(y) (c \psi'(y) - \psi''(y))\,\mathrm{d}y
  = \int_{\mathbb{R}} (f(\Theta(y)) - M(y)\Theta(y))\,\psi(y)\,\mathrm{d}y$$
for every $\psi \in C_c^\infty(\mathbb{R})$, then $(t, x) \mapsto \Theta(x - c t)$ is a weak
parabolic solution of $\partial_t u - \partial_{xx} u = f(u) - M(x - c t) u$ on
$(0, T) \times \mathbb{R}$ for every $T \in \mathbb{R}$. -/
theorem isWeakParabolicSolution_travelingWaveSol {T c : ℝ} {f M Θ : ℝ → ℝ}
    (hΘ : Continuous Θ) (hM : LocallyIntegrable M volume)
    (hfΘ : LocallyIntegrable (f ∘ Θ) volume)
    (hode : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ y, Θ y * (c * deriv ψ y - deriv (deriv ψ) y) =
        ∫ y, (f (Θ y) - M y * Θ y) * ψ y) :
    IsWeakParabolicSolution T (fun t x u ↦ f u - M (x - c * t) * u)
      (travelingWaveSol Θ c) := by
  have hMΘ : LocallyIntegrable (fun y ↦ M y * Θ y) volume := hM.mul_continuous hΘ
  refine ⟨(continuous_travelingWaveSol hΘ c).locallyIntegrable.locallyIntegrableOn _,
    ((locallyIntegrable_comp_sub_mul hfΘ c).sub
      (locallyIntegrable_comp_sub_mul hMΘ c)).locallyIntegrableOn _,
    fun φ hφ hcs hsupp ↦ ?_⟩
  by_cases hne : (tsupport (Function.uncurry φ)).Nonempty
  · obtain ⟨a, b, R, ha, hab, hbT, _, hbox⟩ := exists_box_of_isCompact_subset_Ioo hcs hne hsupp
    set Φ : ℝ → ℝ → ℝ := fun t y ↦ φ t (y + c * t)
    set ψ : ℝ → ℝ := fun y ↦ ∫ t in a..b, Φ t y
    set K : ℝ := max R 0 + |c| * max |a| |b| + 1
    set B : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-K) K
    have hm_dom : MeasurableSet (Ioo 0 T ×ˢ (univ : Set ℝ)) :=
      measurableSet_Ioo.prod MeasurableSet.univ
    have hBm : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
    have hB_sub : B ⊆ Ioo 0 T ×ˢ univ := fun q hq ↦
      ⟨⟨lt_of_lt_of_le ha hq.1.1, lt_of_le_of_lt hq.1.2 hbT⟩, mem_univ _⟩
    obtain ⟨hnot_out, hψ_cd, hψ_cs, hψ_out, hψ_d1, hψ_d2⟩ :=
      travelingWave_test_props (c := c) hφ hab.le hbox
    have hmp := measurePreserving_shearEquiv c
    have hemb := (shearEquiv c).measurableEmbedding
    have himg : shearEquiv c ⁻¹' (Ioo 0 T ×ˢ (univ : Set ℝ)) = Ioo 0 T ×ˢ univ := by
      ext ⟨t, y⟩; simp [shearEquiv]
    have hL_ch : ∫ p in Ioo 0 T ×ˢ univ,
        travelingWaveSol Θ c p.1 p.2 *
          (-deriv (fun s ↦ φ s p.2) p.1 - deriv (deriv (φ p.1)) p.2) ∂(volume.prod volume) =
        ∫ q in Ioo 0 T ×ˢ univ,
          Θ q.2 * (-deriv (fun s ↦ φ s (q.2 + c * q.1)) q.1 -
            deriv (deriv (φ q.1)) (q.2 + c * q.1)) ∂(volume.prod volume) := by
      have hc := hmp.setIntegral_preimage_emb hemb (fun p : ℝ × ℝ ↦
        travelingWaveSol Θ c p.1 p.2 *
          (-deriv (fun s ↦ φ s p.2) p.1 - deriv (deriv (φ p.1)) p.2)) (Ioo 0 T ×ˢ univ)
      rw [himg] at hc; rw [← hc]
      exact setIntegral_congr_fun hm_dom fun q _ ↦ by simp [shearEquiv]
    have hR_ch : ∫ p in Ioo 0 T ×ˢ univ,
        (f (travelingWaveSol Θ c p.1 p.2) -
          M (p.2 - c * p.1) * travelingWaveSol Θ c p.1 p.2) * φ p.1 p.2 ∂(volume.prod volume) =
        ∫ q in Ioo 0 T ×ˢ univ,
          (f (Θ q.2) - M q.2 * Θ q.2) * Φ q.1 q.2 ∂(volume.prod volume) := by
      have hc := hmp.setIntegral_preimage_emb hemb (fun p : ℝ × ℝ ↦
        (f (travelingWaveSol Θ c p.1 p.2) -
          M (p.2 - c * p.1) * travelingWaveSol Θ c p.1 p.2) * φ p.1 p.2) (Ioo 0 T ×ˢ univ)
      rw [himg] at hc; rw [← hc]
      exact setIntegral_congr_fun hm_dom fun q _ ↦ by simp [shearEquiv, Φ]
    have hΦ_cd : ContDiff ℝ ∞ (Function.uncurry Φ) :=
      hφ.comp (contDiff_fst.prodMk (contDiff_snd.add (contDiff_const.mul contDiff_fst)))
    have hL_box : ∫ q in Ioo 0 T ×ˢ univ,
        Θ q.2 * (-deriv (fun s ↦ φ s (q.2 + c * q.1)) q.1 -
          deriv (deriv (φ q.1)) (q.2 + c * q.1)) ∂(volume.prod volume) =
        ∫ q in B, Θ q.2 * (-deriv (fun s ↦ Φ s q.2) q.1 + c * deriv (Φ q.1) q.2 -
          deriv (deriv (Φ q.1)) q.2) ∂(volume.prod volume) := by
      rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hm_dom.nullMeasurableSet hB_sub
        (ae_of_all _ fun q hq ↦ by
          obtain ⟨_, hdt, _, hdxx⟩ := eq_zero_of_notMem_tsupport (hnot_out q hq.2)
          simp [hdt, hdxx])]
      exact setIntegral_congr_fun hBm fun q _ ↦ by rw [travelingWave_chain_rule hφ c q.1 q.2]
    have hR_box : ∫ q in Ioo 0 T ×ˢ univ,
        (f (Θ q.2) - M q.2 * Θ q.2) * Φ q.1 q.2 ∂(volume.prod volume) =
        ∫ q in B, (f (Θ q.2) - M q.2 * Θ q.2) * Φ q.1 q.2 ∂(volume.prod volume) :=
      setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hm_dom.nullMeasurableSet hB_sub
        (ae_of_all _ fun q hq ↦ by
          change (f (Θ q.2) - M q.2 * Θ q.2) * φ q.1 (q.2 + c * q.1) = 0
          rw [(eq_zero_of_notMem_tsupport (hnot_out q hq.2)).1, mul_zero])
    have hint_R : IntegrableOn (fun q : ℝ × ℝ ↦ (f (Θ q.2) - M q.2 * Θ q.2) * Φ q.1 q.2)
        B (volume.prod volume) := by
      have hfM_int : IntegrableOn (fun y ↦ f (Θ y) - M y * Θ y) (Icc (-K) K) volume :=
        (hfΘ.sub hMΘ).integrableOn_isCompact isCompact_Icc
      obtain ⟨C, hC⟩ :=
        (isCompact_Icc.prod (isCompact_Icc (a := -K) (b := K))).exists_bound_of_continuousOn
          hΦ_cd.continuous.continuousOn
      have hdom : IntegrableOn (fun q : ℝ × ℝ ↦ |f (Θ q.2) - M q.2 * Θ q.2| * max C 0)
          B (volume.prod volume) := by
        rw [IntegrableOn, ← Measure.prod_restrict]
        exact ((integrable_const (1 : ℝ)).mul_prod (hfM_int.abs.mul_const (max C 0))).congr
          (ae_of_all _ fun q ↦ by simp)
      refine hdom.mono' ?_ ((ae_restrict_iff' hBm).mpr (ae_of_all _ fun q hq ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left ((hC q hq).trans (le_max_left _ _)) (abs_nonneg _)))
      rw [← Measure.prod_restrict]
      exact (hfM_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul hΦ_cd.continuous.aestronglyMeasurable
    have hL_fub := travelingWave_fubini_lhs (c := c) (K := K) hΘ hΦ_cd hab.le
      (fun y ↦ (eq_zero_of_notMem_tsupport (fun h ↦ (hbox h).1.1.ne' rfl)).1)
      (fun y ↦ (eq_zero_of_notMem_tsupport (fun h ↦ (hbox h).1.2.ne' rfl)).1) hψ_d1 hψ_d2
    have hR_fub : ∫ q in B, (f (Θ q.2) - M q.2 * Θ q.2) * Φ q.1 q.2 ∂(volume.prod volume) =
        ∫ y in Icc (-K) K, (f (Θ y) - M y * Θ y) * ψ y := by
      rw [IntegrableOn, ← Measure.prod_restrict] at hint_R
      rw [← Measure.prod_restrict, integral_prod_symm _ hint_R]
      refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
      dsimp only
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_const_mul]
    have hL_full : ∫ y in Icc (-K) K, Θ y * (c * deriv ψ y - deriv (deriv ψ) y) =
        ∫ y, Θ y * (c * deriv ψ y - deriv (deriv ψ) y) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        obtain ⟨_, hd1, hd2⟩ := hψ_out y hy
        change Θ y * (c * deriv (fun y ↦ ∫ t in a..b, φ t (y + c * t)) y -
          deriv (deriv fun y ↦ ∫ t in a..b, φ t (y + c * t)) y) = 0
        rw [hd1, hd2]; ring
    have hR_full : ∫ y in Icc (-K) K, (f (Θ y) - M y * Θ y) * ψ y =
        ∫ y, (f (Θ y) - M y * Θ y) * ψ y :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        change (f (Θ y) - M y * Θ y) * (fun y ↦ ∫ t in a..b, φ t (y + c * t)) y = 0
        rw [(hψ_out y hy).1, mul_zero]
    rw [hL_ch, hL_box, hL_fub, hL_full, hode ψ hψ_cd hψ_cs, ← hR_full, ← hR_fub, ← hR_box, ← hR_ch]
  · exact weak_eq_of_tsupport_empty (T := T) (F := fun t x u ↦ f u - M (x - c * t) * u)
      (u := travelingWaveSol Θ c) (not_nonempty_iff_eq_empty.mp hne)

end Bridges

/-! ### Section 4: Heat Semigroup Positivity, Monotonicity, and Duhamel Estimates -/

section SemigroupDuhamel

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Cauchy heat potential preserves constant data. -/
theorem heatCauchyPotential_const [CompleteSpace F] (c : F) (t : ℝ) (x : E) :
    TauCeti.heatCauchyPotential (fun _ : E ↦ c) t x = c := by
  rw [TauCeti.heatCauchyPotential_def, integral_smul_const, TauCeti.integral_heatKernel one_pos,
    one_smul]

/-- **Positivity** of the Cauchy heat potential. -/
theorem heatCauchyPotential_nonneg {u₀ : E → ℝ} (hu₀ : ∀ y, 0 ≤ u₀ y) (t : ℝ) (x : E) :
    0 ≤ TauCeti.heatCauchyPotential u₀ t x := by
  rw [TauCeti.heatCauchyPotential_def]
  exact integral_nonneg fun y ↦ mul_nonneg (TauCeti.heatKernel_pos one_pos y).le (hu₀ _)

private lemma integrable_heatKernel_one_smul_of_bdd {g : E → F} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ᵐ y, ‖g y‖ ≤ M) (t : ℝ) (x : E) :
    Integrable (fun y : E ↦ TauCeti.heatKernel 1 y • g (x - √t • y)) volume := by
  by_cases ht : √t = 0
  · simp only [ht, zero_smul, sub_zero]
    exact (TauCeti.integrable_heatKernel (E := E) one_pos).smul_const (g x)
  · have hmap : QuasiMeasurePreserving (fun y : E ↦ x - √t • y) volume volume :=
      (quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure E) x).comp
        (Measure.quasiMeasurePreserving_smul (volume : Measure E) ht)
    refine ((TauCeti.integrable_heatKernel (E := E) one_pos).mul_const M).mono'
      (((TauCeti.contDiff_heatKernel (E := E) (k := 0) 1).continuous.aestronglyMeasurable).smul
        (hg.comp_quasiMeasurePreserving hmap)) ?_
    filter_upwards [hmap.ae hM] with y hy
    rw [norm_smul, Real.norm_of_nonneg (TauCeti.heatKernel_pos one_pos y).le]
    exact mul_le_mul_of_nonneg_left hy (TauCeti.heatKernel_pos one_pos y).le

/-- **Monotonicity** of the Cauchy heat potential for bounded measurable data. -/
theorem heatCauchyPotential_mono {u₀ v₀ : E → ℝ} {M₁ M₂ : ℝ}
    (hu_meas : AEStronglyMeasurable u₀ volume) (hu_bdd : ∀ᵐ y, |u₀ y| ≤ M₁)
    (hv_meas : AEStronglyMeasurable v₀ volume) (hv_bdd : ∀ᵐ y, |v₀ y| ≤ M₂)
    (hle : ∀ y, u₀ y ≤ v₀ y) (t : ℝ) (x : E) :
    TauCeti.heatCauchyPotential u₀ t x ≤ TauCeti.heatCauchyPotential v₀ t x := by
  rw [TauCeti.heatCauchyPotential_def, TauCeti.heatCauchyPotential_def]
  exact integral_mono
    (integrable_heatKernel_one_smul_of_bdd hu_meas (by simpa [Real.norm_eq_abs] using hu_bdd) t x)
    (integrable_heatKernel_one_smul_of_bdd hv_meas (by simpa [Real.norm_eq_abs] using hv_bdd) t x)
    fun y ↦ mul_le_mul_of_nonneg_left (hle _) (TauCeti.heatKernel_pos one_pos y).le

/-- **Invariant interval $[a, b]$** preservation for the Cauchy heat potential. -/
theorem heatCauchyPotential_mem_Icc {u₀ : E → ℝ} {a b : ℝ}
    (hu_meas : AEStronglyMeasurable u₀ volume) (hu : ∀ y, u₀ y ∈ Icc a b) (t : ℝ) (x : E) :
    TauCeti.heatCauchyPotential u₀ t x ∈ Icc a b := by
  have hbdd : ∀ᵐ y, |u₀ y| ≤ max |a| |b| := ae_of_all _ fun y ↦
    abs_le.mpr ⟨by linarith [(hu y).1, neg_le_abs a, le_max_left |a| |b|],
      by linarith [(hu y).2, le_abs_self b, le_max_right |a| |b|]⟩
  exact ⟨by
    simpa [heatCauchyPotential_const] using heatCauchyPotential_mono aestronglyMeasurable_const
      (ae_of_all _ fun _ ↦ le_rfl) hu_meas hbdd (fun y ↦ (hu y).1) t x, by
    simpa [heatCauchyPotential_const] using heatCauchyPotential_mono hu_meas hbdd
      aestronglyMeasurable_const (ae_of_all _ fun _ ↦ le_rfl) (fun y ↦ (hu y).2) t x⟩

/-- **$[0, 1]$-preservation** for the Cauchy heat potential. -/
theorem heatCauchyPotential_mem_Icc_zero_one {u₀ : E → ℝ}
    (hu_meas : AEStronglyMeasurable u₀ volume) (hu : ∀ y, u₀ y ∈ Icc (0 : ℝ) 1) (t : ℝ) (x : E) :
    TauCeti.heatCauchyPotential u₀ t x ∈ Icc (0 : ℝ) 1 :=
  heatCauchyPotential_mem_Icc hu_meas hu t x

/-- **Strict positivity** of the Cauchy heat potential at positive time for continuous bounded
nonnegative data that are somewhere strictly positive. -/
theorem heatCauchyPotential_pos_of_continuous_of_exists_pos {u₀ : E → ℝ} {M : ℝ}
    (huc : Continuous u₀) (hM : ∀ y, |u₀ y| ≤ M) (hnn : ∀ y, 0 ≤ u₀ y)
    (hpos : ∃ x₀ : E, 0 < u₀ x₀) {t : ℝ} (ht : 0 < t) (x : E) :
    0 < TauCeti.heatCauchyPotential u₀ t x := by
  obtain ⟨x₀, hx₀⟩ := hpos
  rw [TauCeti.heatCauchyPotential_def]
  have hint : Integrable (fun y : E ↦ TauCeti.heatKernel 1 y * u₀ (x - √t • y)) volume :=
    TauCeti.integrable_heatKernel_one_smul_sub_smul_of_norm_le huc
      (fun y ↦ by simpa [Real.norm_eq_abs] using hM y) x √t
  have hcont : Continuous (fun y : E ↦ TauCeti.heatKernel 1 y * u₀ (x - √t • y)) :=
    (TauCeti.contDiff_heatKernel (E := E) (k := 0) 1).continuous.mul (huc.comp (by fun_prop))
  have hy₀ : 0 < TauCeti.heatKernel 1 ((√t)⁻¹ • (x - x₀)) *
      u₀ (x - √t • ((√t)⁻¹ • (x - x₀))) := by
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne', one_smul, sub_sub_cancel]
    exact mul_pos (TauCeti.heatKernel_pos one_pos _) hx₀
  exact (integral_pos_iff_support_of_nonneg
    (fun y ↦ mul_nonneg (TauCeti.heatKernel_pos one_pos y).le (hnn _)) hint).mpr
    (hcont.isOpen_support.measure_pos volume ⟨_, hy₀.ne'⟩)

/-- **Semigroup identity** for `TauCeti.heatCauchyPotential` on bounded measurable data:
$S(s)(S(t) u_0) = S(s + t) u_0$ for all $s, t \ge 0$. -/
theorem heatCauchyPotential_semigroup [CompleteSpace F] {u₀ : E → F} {M : ℝ}
    (hu_meas : AEStronglyMeasurable u₀ volume) (hu_bdd : ∀ᵐ y, ‖u₀ y‖ ≤ M)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : E) :
    TauCeti.heatCauchyPotential (TauCeti.heatCauchyPotential u₀ t) s x =
      TauCeti.heatCauchyPotential u₀ (s + t) x := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [zero_add, TauCeti.heatCauchyPotential_zero]
  rcases ht.eq_or_lt with rfl | ht
  · rw [add_zero, TauCeti.heatCauchyPotential_zero]
  rw [TauCeti.heatCauchyPotential_eq_convolution _ hs,
    TauCeti.heatCauchyPotential_eq_convolution_fun _ ht,
    TauCeti.heatCauchyPotential_eq_convolution _ (add_pos hs ht),
    ← TauCeti.heatKernel_convolution_heatKernel hs ht]
  exact (congrFun (convolution_assoc_of_integrable_of_ae_norm_le
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun a b z ↦ mul_smul a b z)
    (TauCeti.integrable_heatKernel hs) (TauCeti.integrable_heatKernel ht)
    hu_meas hu_bdd) x).symm

/-- **Positivity** of the Duhamel heat potential for nonnegative forcing. -/
theorem heatDuhamelPotential_nonneg {f : ℝ → E → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ s ∈ Ioo 0 t, ∀ y, 0 ≤ f s y) (x : E) :
    0 ≤ TauCeti.heatDuhamelPotential f t x := by
  rw [TauCeti.heatDuhamelPotential_def]
  refine intervalIntegral.integral_nonneg_of_ae_restrict ht ?_
  rw [← restrict_Ioo_eq_restrict_Icc]
  change ∀ᵐ s ∂volume.restrict (Ioo 0 t), 0 ≤ (TauCeti.heatKernel (t - s) ⋆ f s) x
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine ae_of_all _ fun s hs ↦ ?_
  rw [convolution_def]
  exact integral_nonneg fun y ↦
    mul_nonneg (TauCeti.heatKernel_pos (sub_pos.mpr hs.2) y).le (hf s hs _)

/-- **Monotonicity** of the Duhamel heat potential for jointly measurable bounded forcings. -/
theorem heatDuhamelPotential_mono {f g : ℝ → E → ℝ} {M₁ M₂ t : ℝ}
    (hf : StronglyMeasurable (Function.uncurry f))
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, |f s y| ≤ M₁)
    (hg : StronglyMeasurable (Function.uncurry g))
    (hgM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, |g s y| ≤ M₂)
    (hle : ∀ s ∈ Ioo 0 t, ∀ y, f s y ≤ g s y) (ht : 0 ≤ t) (x : E) :
    TauCeti.heatDuhamelPotential f t x ≤ TauCeti.heatDuhamelPotential g t x := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  rw [TauCeti.heatDuhamelPotential_def, TauCeti.heatDuhamelPotential_def]
  refine intervalIntegral.integral_mono_ae_restrict ht.le
    (TauCeti.intervalIntegrable_heatKernel_convolution (M := M₁) hf
      (by simpa [Real.norm_eq_abs] using hfM) ht x)
    (TauCeti.intervalIntegrable_heatKernel_convolution (M := M₂) hg
      (by simpa [Real.norm_eq_abs] using hgM) ht x) ?_
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hfM, hgM] with s hs hsM₁ hsM₂
  have hts : 0 < t - s := sub_pos.mpr hs.2
  rw [convolution_def, convolution_def]
  exact integral_mono
    (convolutionExists_of_integrable_of_ae_norm_le _ (TauCeti.integrable_heatKernel hts)
      (hf.comp_measurable measurable_prodMk_left).aestronglyMeasurable
      (by simpa [Real.norm_eq_abs] using hsM₁) x)
    (convolutionExists_of_integrable_of_ae_norm_le _ (TauCeti.integrable_heatKernel hts)
      (hg.comp_measurable measurable_prodMk_left).aestronglyMeasurable
      (by simpa [Real.norm_eq_abs] using hsM₂) x)
    fun y ↦ mul_le_mul_of_nonneg_left (hle s hs _) (TauCeti.heatKernel_pos hts y).le

private lemma heatDuhamelPotential_sub {f g : ℝ → E → F} {M₁ M₂ t : ℝ}
    (hf : StronglyMeasurable (Function.uncurry f))
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M₁)
    (hg : StronglyMeasurable (Function.uncurry g))
    (hgM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖g s y‖ ≤ M₂) (ht : 0 ≤ t) (x : E) :
    TauCeti.heatDuhamelPotential f t x - TauCeti.heatDuhamelPotential g t x =
      TauCeti.heatDuhamelPotential (f - g) t x := by
  have hng : TauCeti.heatDuhamelPotential (-g) t x = -TauCeti.heatDuhamelPotential g t x := by
    simpa using TauCeti.heatDuhamelPotential_smul (-1 : ℝ) g t x
  have hg_sm : StronglyMeasurable (Function.uncurry (-g)) := by
    have : Function.uncurry (-g) = -Function.uncurry g := funext fun ⟨_, _⟩ ↦ rfl
    exact this ▸ hg.neg
  have hngM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖(-g) s y‖ ≤ M₂ := by
    filter_upwards [hgM] with s hs
    filter_upwards [hs] with y hy using by simpa using hy
  rw [sub_eq_add_neg, ← hng, ← TauCeti.heatDuhamelPotential_add hf hfM hg_sm hngM ht x,
    ← sub_eq_add_neg]

/-- **Difference bound** for `TauCeti.heatDuhamelPotential`: if `‖f - g‖ ≤ M` almost everywhere
on `(0, t) × E`, then `‖w_f(t, x) - w_g(t, x)‖ ≤ M t`. -/
theorem norm_heatDuhamelPotential_sub_le {f g : ℝ → E → F} {M₁ M₂ M t : ℝ}
    (hf : StronglyMeasurable (Function.uncurry f))
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M₁)
    (hg : StronglyMeasurable (Function.uncurry g))
    (hgM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖g s y‖ ≤ M₂)
    (hdiff : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y - g s y‖ ≤ M)
    (ht : 0 ≤ t) (x : E) :
    ‖TauCeti.heatDuhamelPotential f t x - TauCeti.heatDuhamelPotential g t x‖ ≤ M * t := by
  rw [heatDuhamelPotential_sub hf hfM hg hgM ht x]
  exact TauCeti.norm_heatDuhamelPotential_le ht hdiff x

/-- **Exponentially weighted Duhamel contraction estimate.** For $K > 0$ and $t \ge 0$, if
$\|f(s, y) - g(s, y)\| \le C e^{K s}$ on $(0, t) \times E$, then
$$e^{-K t} \|w_f(t, x) - w_g(t, x)\| \le \frac{C}{K}(1 - e^{-K t}).$$ -/
theorem norm_heatDuhamelPotential_sub_le_exp_weighted {f g : ℝ → E → F} {M₁ M₂ C K t : ℝ}
    (hf : StronglyMeasurable (Function.uncurry f))
    (hfM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y‖ ≤ M₁)
    (hg : StronglyMeasurable (Function.uncurry g))
    (hgM : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖g s y‖ ≤ M₂)
    (hK : 0 < K) (ht : 0 ≤ t)
    (hdiff : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ y, ‖f s y - g s y‖ ≤ C * Real.exp (K * s))
    (x : E) :
    Real.exp (-K * t) *
        ‖TauCeti.heatDuhamelPotential f t x - TauCeti.heatDuhamelPotential g t x‖ ≤
      C / K * (1 - Real.exp (-K * t)) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  rw [heatDuhamelPotential_sub hf hfM hg hgM ht.le x, TauCeti.heatDuhamelPotential_def]
  have hint_exp : IntervalIntegrable (fun s : ℝ ↦ C * Real.exp (K * s)) volume 0 t :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 t
  have hbound : ‖∫ s in 0..t, (TauCeti.heatKernel (t - s) ⋆ (f - g) s) x‖ ≤
      ∫ s in 0..t, C * Real.exp (K * s) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht.le ?_ hint_exp
    have hae : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
        s ∈ Ioo 0 t ∧ ∀ᵐ y, ‖(f - g) s y‖ ≤ C * Real.exp (K * s) := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hdiff] with s hs hsd using ⟨hs, hsd⟩
    rw [ae_restrict_iff' measurableSet_Ioc] at hae
    filter_upwards [hae] with s hs hsI
    exact TauCeti.norm_heatKernel_convolution_le (sub_pos.mpr (hs hsI).1.2) (hs hsI).2 x
  have hexp_val : ∫ s in 0..t, C * Real.exp (K * s) = C / K * (Real.exp (K * t) - 1) := by
    have hF : ∀ s ∈ uIcc 0 t,
        HasDerivAt (fun τ ↦ C / K * Real.exp (K * τ)) (C * Real.exp (K * s)) s := fun s _ ↦ by
      refine (((((hasDerivAt_id s).const_mul K).exp).const_mul (C / K))).congr_deriv ?_
      simp only [id_eq, mul_one]; field_simp [hK.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_exp]; simp [mul_sub]
  refine (mul_le_mul_of_nonneg_left (hbound.trans_eq hexp_val) (Real.exp_pos _).le).trans_eq ?_
  have hcancel : Real.exp (-K * t) * Real.exp (K * t) = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp (-K * t) * (C / K * (Real.exp (K * t) - 1))
      = C / K * (Real.exp (-K * t) * Real.exp (K * t) - Real.exp (-K * t)) := by ring
    _ = C / K * (1 - Real.exp (-K * t)) := by rw [hcancel]

/-- **Homogeneous heat equation classical bridge.** For bounded continuous initial datum
$u_0 : \mathbb{R} \to \mathbb{R}$, `TauCeti.heatCauchyPotential u₀` is a global classical solution
of $\partial_t u - \partial_{xx} u = 0$. -/
theorem isGlobalClassicalSolution_heatCauchyPotential {u₀ : ℝ → ℝ} {M : ℝ}
    (huc : Continuous u₀) (hM : ∀ y, |u₀ y| ≤ M) :
    IsGlobalClassicalSolution (fun _ _ _ ↦ 0) u₀ (TauCeti.heatCauchyPotential u₀) := by
  have hnorm : ∀ y, ‖u₀ y‖ ≤ M := fun y ↦ by simpa [Real.norm_eq_abs] using hM y
  refine ⟨(TauCeti.continuous_heatCauchyPotential huc hnorm).continuousOn,
    fun x ↦ congrFun (TauCeti.heatCauchyPotential_zero u₀) x, fun t ht x ↦ ?_⟩
  have hdt := TauCeti.hasDerivAt_heatCauchyPotential_of_ae_norm_le
    (ae_of_all _ hnorm) ht x
  have hcd : ContDiff ℝ ∞ (TauCeti.heatCauchyPotential u₀ t) := by
    rw [TauCeti.heatCauchyPotential_eq_convolution_fun u₀ ht]
    exact TauCeti.contDiff_heatKernel_convolution ht (ae_of_all _ hnorm)
  refine ⟨hdt.differentiableAt, (hcd.of_le (by norm_cast)).contDiffAt, ?_⟩
  rw [hdt.deriv, InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ,
    iteratedDeriv_one, sub_self]

/-- **Homogeneous heat equation mild/Duhamel bridge.** For bounded strongly measurable initial
datum $u_0 : \mathbb{R} \to \mathbb{R}$, `TauCeti.heatCauchyPotential u₀` is a global Duhamel
solution of $\partial_t u - \partial_{xx} u = 0$. -/
theorem isGlobalDuhamelSolution_heatCauchyPotential {u₀ : ℝ → ℝ} {M : ℝ}
    (hum : StronglyMeasurable u₀) (hM : ∀ y, |u₀ y| ≤ M) :
    IsGlobalDuhamelSolution (fun _ _ _ ↦ 0) u₀ (TauCeti.heatCauchyPotential u₀) := by
  have hnorm : ∀ y, ‖u₀ y‖ ≤ M := fun y ↦ by simpa [Real.norm_eq_abs] using hM y
  have hΨ : StronglyMeasurable (fun p : (ℝ × ℝ) × ℝ ↦
      TauCeti.heatKernel 1 p.2 • u₀ (p.1.2 - √p.1.1 • p.2)) :=
    ((TauCeti.contDiff_heatKernel (E := ℝ) (k := 0) 1).continuous.stronglyMeasurable.comp_measurable
      measurable_snd).smul
      (hum.comp_measurable (measurable_fst.snd.sub
        ((Real.continuous_sqrt.measurable.comp measurable_fst.fst).smul measurable_snd)))
  have hsm : StronglyMeasurable (Function.uncurry (TauCeti.heatCauchyPotential u₀)) := by
    have heq : Function.uncurry (TauCeti.heatCauchyPotential u₀) =
        fun q : ℝ × ℝ ↦ ∫ y : ℝ, TauCeti.heatKernel 1 y • u₀ (q.2 - √q.1 • y) :=
      funext fun ⟨t, x⟩ ↦ TauCeti.heatCauchyPotential_def u₀ t x
    rw [heq]
    exact hΨ.integral_prod_right' (ν := (volume : Measure ℝ))
  refine ⟨hsm, fun T _ ↦ ⟨M, fun t _ x ↦ by
      simpa [Real.norm_eq_abs] using TauCeti.norm_heatCauchyPotential_le hnorm t x⟩,
    stronglyMeasurable_const, fun _ _ ↦ ⟨0, fun _ _ _ ↦ by simp⟩,
    fun t ht x ↦ by simp [TauCeti.heatDuhamelPotential_const (0 : ℝ) ht x]⟩

end SemigroupDuhamel

/-! ### Section 5: Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Constant $u \equiv c$ is a global classical solution whenever $F(t, x, c) = 0$. -/
theorem isGlobalClassicalSolution_const {F : ℝ → ℝ → ℝ → ℝ} {c : ℝ}
    (hF : ∀ t > 0, ∀ x, F t x c = 0) :
    IsGlobalClassicalSolution F (fun _ ↦ c) (fun _ _ ↦ c) :=
  ⟨continuousOn_const, fun _ ↦ rfl, fun t ht x ↦
    ⟨differentiableAt_const c, contDiffAt_const, by simp [hF t ht x]⟩⟩

/-- Constant $0$ is a global classical solution when $F(t, x, 0) = 0$. -/
theorem isGlobalClassicalSolution_zero {F : ℝ → ℝ → ℝ → ℝ} (hF : ∀ t > 0, ∀ x, F t x 0 = 0) :
    IsGlobalClassicalSolution F (fun _ ↦ 0) (fun _ _ ↦ 0) := isGlobalClassicalSolution_const hF

/-- Constant $1$ is a global classical solution when $F(t, x, 1) = 0$. -/
theorem isGlobalClassicalSolution_one {F : ℝ → ℝ → ℝ → ℝ} (hF : ∀ t > 0, ∀ x, F t x 1 = 0) :
    IsGlobalClassicalSolution F (fun _ ↦ 1) (fun _ _ ↦ 1) := isGlobalClassicalSolution_const hF

/-- Constant $u \equiv c$ is a weak parabolic solution whenever $F(t, x, c) = 0$ on $(0, T)$. -/
theorem isWeakParabolicSolution_const {T : ℝ} {F : ℝ → ℝ → ℝ → ℝ} {c : ℝ}
    (hF : ∀ t ∈ Ioo 0 T, ∀ x, F t x c = 0) :
    IsWeakParabolicSolution T F (fun _ _ ↦ c) :=
  (isWeakParabolicSolution_of_isGlobalClassicalSolution (T := T)
    (isGlobalClassicalSolution_const (F := fun _ _ _ ↦ 0) (c := c) fun _ _ _ ↦ rfl)
    (by simpa using continuousOn_const) (by simpa using continuousOn_const)).congr_rhs
    fun t ht x ↦ (hF t ht x).symm

/-- Constant $0$ is a weak parabolic solution when $F(t, x, 0) = 0$ on $(0, T) \times \mathbb{R}$.
-/
theorem isWeakParabolicSolution_zero {T : ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ t ∈ Ioo 0 T, ∀ x, F t x 0 = 0) :
    IsWeakParabolicSolution T F (fun _ _ ↦ 0) := isWeakParabolicSolution_const hF

/-- Constant $1$ is a weak parabolic solution when $F(t, x, 1) = 0$ on $(0, T) \times \mathbb{R}$.
-/
theorem isWeakParabolicSolution_one {T : ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ t ∈ Ioo 0 T, ∀ x, F t x 1 = 0) :
    IsWeakParabolicSolution T F (fun _ _ ↦ 1) := isWeakParabolicSolution_const hF

/-- Constant $u \equiv c$ is a global Duhamel solution whenever $F(t, x, c) = 0$. -/
theorem isGlobalDuhamelSolution_const {F : ℝ → ℝ → ℝ → ℝ} {c : ℝ} (hF : ∀ t x, F t x c = 0) :
    IsGlobalDuhamelSolution F (fun _ ↦ c) (fun _ _ ↦ c) := by
  have hF0 : (fun s y ↦ F s y c) = fun _ _ ↦ (0 : ℝ) := funext fun s ↦ funext fun y ↦ hF s y
  refine ⟨stronglyMeasurable_const, fun _ _ ↦ ⟨|c|, fun _ _ _ ↦ le_rfl⟩,
    by simp only [hF0]; exact stronglyMeasurable_const,
    fun _ _ ↦ ⟨0, fun t _ x ↦ by simp [hF t x]⟩, fun t ht x ↦ ?_⟩
  rw [heatCauchyPotential_const, hF0, TauCeti.heatDuhamelPotential_const (0 : ℝ) ht x]; simp

/-- Constant $0$ is a global Duhamel solution when $F(t, x, 0) = 0$. -/
theorem isGlobalDuhamelSolution_zero {F : ℝ → ℝ → ℝ → ℝ} (hF : ∀ t x, F t x 0 = 0) :
    IsGlobalDuhamelSolution F (fun _ ↦ 0) (fun _ _ ↦ 0) := isGlobalDuhamelSolution_const hF

/-- Constant $1$ is a global Duhamel solution when $F(t, x, 1) = 0$. -/
theorem isGlobalDuhamelSolution_one {F : ℝ → ℝ → ℝ → ℝ} (hF : ∀ t x, F t x 1 = 0) :
    IsGlobalDuhamelSolution F (fun _ ↦ 1) (fun _ _ ↦ 1) := isGlobalDuhamelSolution_const hF

/-- **Concrete nontrivial heat equation witness:** $u(t, x) = e^{-t} \sin x$ is a global classical
solution of $\partial_t u - \partial_{xx} u = 0$. -/
theorem isGlobalClassicalSolution_exp_neg_mul_sin :
    IsGlobalClassicalSolution (fun _ _ _ ↦ 0) Real.sin (fun t x ↦ Real.exp (-t) * Real.sin x) := by
  refine ⟨((continuous_exp.comp continuous_fst.neg).mul
      (continuous_sin.comp continuous_snd)).continuousOn, fun x ↦ by simp, fun t _ x ↦ ?_⟩
  have hdt : HasDerivAt (fun s ↦ Real.exp (-s) * Real.sin x) (-(Real.exp (-t) * Real.sin x)) t := by
    simpa [neg_mul] using ((hasDerivAt_id t).neg.exp).mul_const (Real.sin x)
  have hdx : deriv (fun y ↦ Real.exp (-t) * Real.sin y) = fun y ↦ Real.exp (-t) * Real.cos y :=
    funext fun y ↦ ((Real.hasDerivAt_sin y).const_mul (Real.exp (-t))).deriv
  have hdxx : deriv (deriv (fun y ↦ Real.exp (-t) * Real.sin y)) x =
      -(Real.exp (-t) * Real.sin x) := by
    rw [hdx]; simp [((Real.hasDerivAt_cos x).const_mul (Real.exp (-t))).deriv, mul_neg]
  exact ⟨hdt.differentiableAt, (contDiff_const.mul Real.contDiff_sin).contDiffAt,
    by rw [hdt.deriv, hdxx, sub_self]⟩

/-- Negative witness for `IsGlobalClassicalSolution`: $u \equiv 0$ does not solve
$\partial_t u - \partial_{xx} u = 1$. -/
theorem not_isGlobalClassicalSolution_zero_of_one :
    ¬ IsGlobalClassicalSolution (fun _ _ _ ↦ 1) (fun _ ↦ 0) (fun _ _ ↦ 0) := by
  intro h; have hp := (h.2.2 1 one_pos 0).2.2; simp at hp

private lemma exists_pos_integral_test_fun {T : ℝ} (hT : 0 < T) :
    ∃ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry φ) ∧ HasCompactSupport (Function.uncurry φ) ∧
      tsupport (Function.uncurry φ) ⊆ Ioo 0 T ×ˢ univ ∧
      0 < ∫ p in Ioo 0 T ×ˢ univ, φ p.1 p.2 ∂(volume.prod volume) := by
  let χ₁ : ContDiffBump (T / 2 : ℝ) :=
    { rIn := T / 8, rOut := T / 4, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let χ₂ : ContDiffBump (0 : ℝ) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  refine ⟨fun t x ↦ χ₁ t * χ₂ x,
    (χ₁.contDiff.comp contDiff_fst).mul (χ₂.contDiff.comp contDiff_snd), ?_, ?_, ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (T / 2) (T / 4)).prod (isCompact_closedBall (0 : ℝ) 1)) ?_
    rintro ⟨t, x⟩ hp
    simp only [Function.mem_support, Function.uncurry_apply_pair, ne_eq, mul_eq_zero, not_or] at hp
    exact ⟨χ₁.tsupport_eq ▸ subset_tsupport _ hp.1, χ₂.tsupport_eq ▸ subset_tsupport _ hp.2⟩
  · have hsub : Function.support (fun p : ℝ × ℝ ↦ χ₁ p.1 * χ₂ p.2) ⊆
        Metric.closedBall (T / 2) (T / 4) ×ˢ univ := fun p hp ↦ by
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
      exact ⟨χ₁.tsupport_eq ▸ subset_tsupport _ hp.1, mem_univ _⟩
    refine (closure_minimal hsub (Metric.isClosed_closedBall.prod isClosed_univ)).trans ?_
    intro p hp
    have hball : |p.1 - T / 2| ≤ T / 4 := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hp.1
    exact ⟨⟨by linarith [(abs_le.mp hball).1], by linarith [(abs_le.mp hball).2]⟩, mem_univ _⟩
  · rw [MeasureTheory.setIntegral_prod_mul (f := (χ₁ : ℝ → ℝ)) (g := (χ₂ : ℝ → ℝ)) (Ioo 0 T) univ,
      setIntegral_univ]
    have hpos₁ : 0 < ∫ t in Ioo 0 T, (χ₁ t : ℝ) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ χ₁.nonneg)
        (χ₁.continuous.integrable_of_hasCompactSupport χ₁.hasCompactSupport).integrableOn]
      exact (χ₁.continuous.isOpen_support.inter isOpen_Ioo).measure_pos volume
        ⟨T / 2, by rw [χ₁.support_eq]; exact Metric.mem_ball_self χ₁.rOut_pos,
          by linarith, by linarith⟩
    have hpos₂ : 0 < ∫ x : ℝ, (χ₂ x : ℝ) :=
      (integral_pos_iff_support_of_nonneg (fun _ ↦ χ₂.nonneg)
        (χ₂.continuous.integrable_of_hasCompactSupport χ₂.hasCompactSupport)).mpr
        (χ₂.continuous.isOpen_support.measure_pos volume
          ⟨0, by rw [χ₂.support_eq]; exact Metric.mem_ball_self χ₂.rOut_pos⟩)
    exact mul_pos hpos₁ hpos₂

/-- Negative witness for `IsWeakParabolicSolution`: for every $T > 0$, $u \equiv 0$ is not a weak
parabolic solution of $\partial_t u - \partial_{xx} u = 1$ on $(0, T) \times \mathbb{R}$. -/
theorem not_isWeakParabolicSolution_zero_of_one {T : ℝ} (hT : 0 < T) :
    ¬ IsWeakParabolicSolution T (fun _ _ _ ↦ 1) (fun _ _ ↦ 0) := by
  intro h
  obtain ⟨φ, hφ, hcs, hsupp, hpos⟩ := exists_pos_integral_test_fun hT
  have heq := h.2.2 φ hφ hcs hsupp
  simp only [zero_mul, one_mul, integral_zero] at heq
  linarith

/-- Negative witness for `IsWeakBackwardParabolicSolution`: for every $T > 0$, $u \equiv 0$ is not
a weak backward parabolic solution of $-\partial_t v - \partial_{xx} v = 1$. -/
theorem not_isWeakBackwardParabolicSolution_zero_of_one {T : ℝ} (hT : 0 < T) :
    ¬ IsWeakBackwardParabolicSolution T (fun _ _ _ ↦ 1) (fun _ _ ↦ 0) := fun hv ↦
  not_isWeakParabolicSolution_zero_of_one hT
    (isWeakParabolicSolution_timeReverse_of_backward_adjoint hv)

/-- Negative witness for `IsGlobalDuhamelSolution`: $u \equiv 0$ is not a global Duhamel solution
of $\partial_t u - \partial_{xx} u = 1$. -/
theorem not_isGlobalDuhamelSolution_zero_of_one :
    ¬ IsGlobalDuhamelSolution (fun _ _ _ ↦ 1) (fun _ ↦ 0) (fun _ _ ↦ 0) := by
  intro h
  have h1 := h.2.2.2.2 1 zero_le_one 0
  rw [heatCauchyPotential_const, TauCeti.heatDuhamelPotential_const (1 : ℝ) zero_le_one 0] at h1
  norm_num at h1

end Witnesses

end TauCeti.PDE
