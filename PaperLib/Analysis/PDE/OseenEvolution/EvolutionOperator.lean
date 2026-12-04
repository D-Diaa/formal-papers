module

public import PaperLib.Analysis.PDE.OseenEvolution.HelmholtzStokes
public import PaperLib.Dynamics.Nonautonomous.EvolutionFamily.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized Oseen Evolution Operators, Duhamel Regularity Spaces, and Navier--Stokes Perturbation
Equations

This module builds on `PaperLib.Analysis.PDE.OseenEvolution.HelmholtzStokes` to formalize
non-autonomous Oseen evolution families, inhomogeneous Duhamel forcing spaces, and the perturbed
Navier--Stokes initial value problem around a time-dependent rigid motion:

1. **Oseen evolution families and strong solutions**: defines
   `OseenEvolution.IsRigidMotionBoundOn`, `OseenEvolution.IsOseenStrongSolutionOn`, and
   `OseenEvolution.IsOseenEvolutionOperator`, connecting Oseen evolution operators directly to
   `PaperLib.Dynamics.IsEvolutionFamily`
   (`OseenEvolution.IsOseenEvolutionOperator.isEvolutionFamily`).
2. **Weighted time-forcing spaces, H\"older seminorms, and Duhamel integrals**: defines
   `OseenEvolution.weightedTimeForcingSup` ($[g]_{q,\alpha,\kappa}$),
   `OseenEvolution.MemWeightedTimeForcing`,
   `OseenEvolution.weightedTimeHolderSeminorm` ($\{g\}_{q,\mu,\kappa}$),
   `OseenEvolution.IsTimeHolderForcing`, `OseenEvolution.duhamelTerm`
   ($\int_s^t T(t, \sigma) g(\sigma)\,d\sigma$), and
   `OseenEvolution.IsInhomogeneousOseenStrongSolutionOn`, together with pointwise norm bounds.
3. **Navier--Stokes perturbation equations and weighted Fujita--Kato spaces**: defines
   `OseenEvolution.oseenLiftForceZero` ($F_0(t)$), `OseenEvolution.timeDerivVec3C`,
   `OseenEvolution.oseenLiftForce` ($F(t)$), `OseenEvolution.nsPerturbationRhs`,
   `OseenEvolution.IsNavierStokesPerturbationStrongSolutionOn`,
   `OseenEvolution.IsNavierStokesMildSolutionOn`,
   `OseenEvolution.MemNavierStokesUniquenessClass`,
   `OseenEvolution.MemWeightedNavierStokesSpace`, and
   `OseenEvolution.weightedNavierStokesNorm` ($\|v\|_{X_{\mathcal{T}}}$).
4. **Non-degenerate positive and negative witnesses**: constructs explicit solenoidal curl-bump
   inhabitants of $D_q(L(t))$ with $P_D \varphi = \varphi$ a.e., pure gradient fields annihilated
   by $P_D$, and exterior constant-field counterexamples under standard Lean axioms.
-/

open Filter MeasureTheory Metric Set TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Real

public section

namespace OseenEvolution
open PaperLib.OseenEvolution

/-! ### 1. Oseen Evolution Families and Homogeneous Strong Solutions -/

section EvolutionFamilies

/-- Uniform H\"older horizon bound $|(\eta, \omega)|_{0,\mathcal{T}} +
|(\eta, \omega)|_{\theta,\mathcal{T}} \le m$ for locally $\theta$-H\"older rigid motions. -/
def IsRigidMotionBoundOn (η velAng : ℝ → Euclid3) (θ T m : ℝ) : Prop :=
  IsRigidMotionHolderOn θ η velAng ∧
    rigidMotionSupNorm η velAng T + rigidMotionHolderSeminorm η velAng θ T ≤ m

/-- Definitional unfolding of `IsRigidMotionBoundOn`. -/
theorem isRigidMotionBoundOn_def (η velAng : ℝ → Euclid3) (θ T m : ℝ) :
    IsRigidMotionBoundOn η velAng θ T m ↔
      IsRigidMotionHolderOn θ η velAng ∧
        rigidMotionSupNorm η velAng T + rigidMotionHolderSeminorm η velAng θ T ≤ m :=
  Iff.rfl

/-- Characterization of `IsRigidMotionBoundOn`. -/
@[simp, grind =]
theorem isRigidMotionBoundOn_iff {η velAng : ℝ → Euclid3} {θ T m : ℝ} :
    IsRigidMotionBoundOn η velAng θ T m ↔
      IsRigidMotionHolderOn θ η velAng ∧
        rigidMotionSupNorm η velAng T + rigidMotionHolderSeminorm η velAng θ T ≤ m :=
  Iff.rfl

/-- Strong solution $u \in C([s, \infty); L^q_\sigma(G)) \cap C^1((s, \infty); L^q_\sigma(G))$
to the homogeneous linearized Oseen initial value problem
$\frac{du}{dt} + L(t) u = 0$ ($t > s$), $u(s) = f$, with $u(t) \in Y_q(G)$ and
$u \in C((s, \infty); W^{2,q}(G))$. -/
def IsOseenStrongSolutionOn (G : Set Euclid3) (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (η velAng : ℝ → Euclid3) (s : ℝ) (f : SolenoidalLp G q)
    (u : ℝ → SolenoidalLp G q) : Prop :=
  ContinuousOn u (Set.Ici s) ∧
    u s = f ∧
    ContDiffOn ℝ 1 u (Set.Ioi s) ∧
    ∃ (Du : ℝ → Euclid3 → Mat3C) (D2u : ℝ → Euclid3 → Hess3C),
      (∀ t ∈ Set.Ioi s,
        MemOseenWeightedY G q
          ((u t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
          (Du t) (D2u t)) ∧
      (∀ t₀ ∈ Set.Ioi s,
        Tendsto (fun t ↦ sobolevW2qNorm G q
          (((u t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C) -
            ((u t₀ : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C))
          (Du t - Du t₀) (D2u t - D2u t₀))
          (𝓝[Set.Ioi s] t₀) (𝓝 0)) ∧
      ContinuousOn (fun t ↦ oseenSolenoidalOp G q η velAng t
        ((u t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
        (Du t) (D2u t)) (Set.Ioi s) ∧
      ∀ t ∈ Set.Ioi s,
        deriv u t + oseenSolenoidalOp G q η velAng t
          ((u t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
          (Du t) (D2u t) = 0

/-- Definitional unfolding of `IsOseenStrongSolutionOn`. -/
theorem isOseenStrongSolutionOn_def (G : Set Euclid3) (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (η velAng : ℝ → Euclid3) (s : ℝ) (f : SolenoidalLp G q)
    (u : ℝ → SolenoidalLp G q) :
    IsOseenStrongSolutionOn G q η velAng s f u ↔
      ContinuousOn u (Set.Ici s) ∧
        u s = f ∧
        ContDiffOn ℝ 1 u (Set.Ioi s) ∧
        ∃ (Du : ℝ → Euclid3 → Mat3C) (D2u : ℝ → Euclid3 → Hess3C),
          (∀ t ∈ Set.Ioi s,
            MemOseenWeightedY G q
              ((u t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
              (Du t) (D2u t)) ∧
          (∀ t₀ ∈ Set.Ioi s,
            Tendsto (fun t ↦ sobolevW2qNorm G q
              (((u t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C) -
                ((u t₀ : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C))
              (Du t - Du t₀) (D2u t - D2u t₀))
              (𝓝[Set.Ioi s] t₀) (𝓝 0)) ∧
          ContinuousOn (fun t ↦ oseenSolenoidalOp G q η velAng t
            ((u t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
            (Du t) (D2u t)) (Set.Ioi s) ∧
          ∀ t ∈ Set.Ioi s,
            deriv u t + oseenSolenoidalOp G q η velAng t
              ((u t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
              (Du t) (D2u t) = 0 :=
  Iff.rfl

/-- Characterization of `IsOseenStrongSolutionOn`. -/
@[simp, grind =]
theorem isOseenStrongSolutionOn_iff {G : Set Euclid3} (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    {η velAng : ℝ → Euclid3} {s : ℝ} {f : SolenoidalLp G q}
    {u : ℝ → SolenoidalLp G q} :
    IsOseenStrongSolutionOn G q η velAng s f u ↔
      ContinuousOn u (Set.Ici s) ∧
        u s = f ∧
        ContDiffOn ℝ 1 u (Set.Ioi s) ∧
        ∃ (Du : ℝ → Euclid3 → Mat3C) (D2u : ℝ → Euclid3 → Hess3C),
          (∀ t ∈ Set.Ioi s,
            MemOseenWeightedY G q
              ((u t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
              (Du t) (D2u t)) ∧
          (∀ t₀ ∈ Set.Ioi s,
            Tendsto (fun t ↦ sobolevW2qNorm G q
              (((u t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C) -
                ((u t₀ : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C))
              (Du t - Du t₀) (D2u t - D2u t₀))
              (𝓝[Set.Ioi s] t₀) (𝓝 0)) ∧
          ContinuousOn (fun t ↦ oseenSolenoidalOp G q η velAng t
            ((u t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
            (Du t) (D2u t)) (Set.Ioi s) ∧
          ∀ t ∈ Set.Ioi s,
            deriv u t + oseenSolenoidalOp G q η velAng t
              ((u t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
              (Du t) (D2u t) = 0 :=
  Iff.rfl

/-- Two-parameter evolution operator $\{T(t, s)\}_{t \ge s \ge 0}$ on $L^q_\sigma(G)$ generated by
$\{L(t)\}_{t \ge 0}$: satisfies the forward evolution-family laws on $[0, \infty)$, forward strong
solutions for data in $Z_q(G)$, and backward differentiability $\partial_s T(t, s)f = T(t, s)L(s)f$
for data in $Y_q(G)$. -/
def IsOseenEvolutionOperator (G : Set Euclid3) (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (η velAng : ℝ → Euclid3)
    (T : ℝ → ℝ → SolenoidalLp G q →L[ℂ] SolenoidalLp G q) : Prop :=
  (∀ s : ℝ, 0 ≤ s → T s s = ContinuousLinearMap.id ℂ (SolenoidalLp G q)) ∧
    (∀ s τ t : ℝ, 0 ≤ s → s ≤ τ → τ ≤ t → T t s = (T t τ).comp (T τ s)) ∧
    (∀ f : SolenoidalLp G q,
      ContinuousOn (fun p : ℝ × ℝ ↦ T p.1 p.2 f) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1}) ∧
    (∀ (s : ℝ) (f : SolenoidalLp G q) (Df : Euclid3 → Mat3C),
      3 / 2 < q →
      0 ≤ s →
      MemOseenWeightedZ G q
        ((f : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C) Df →
      IsOseenStrongSolutionOn G q η velAng s f (fun t ↦ T t s f)) ∧
    (∀ (t : ℝ) (f : SolenoidalLp G q) (Df : Euclid3 → Mat3C) (D2f : Euclid3 → Hess3C),
      0 < t →
      MemOseenWeightedY G q
        ((f : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C) Df D2f →
      ContDiffOn ℝ 1 (fun s ↦ T t s f) (Set.Icc 0 t) ∧
        ∀ s ∈ Set.Icc 0 t,
          derivWithin (fun τ ↦ T t τ f) (Set.Icc 0 t) s =
            T t s (oseenSolenoidalOp G q η velAng s
              ((f : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
              Df D2f))

/-- Definitional unfolding of `IsOseenEvolutionOperator`. -/
theorem isOseenEvolutionOperator_def (G : Set Euclid3) (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (η velAng : ℝ → Euclid3)
    (T : ℝ → ℝ → SolenoidalLp G q →L[ℂ] SolenoidalLp G q) :
    IsOseenEvolutionOperator G q η velAng T ↔
      (∀ s : ℝ, 0 ≤ s → T s s = ContinuousLinearMap.id ℂ (SolenoidalLp G q)) ∧
        (∀ s τ t : ℝ, 0 ≤ s → s ≤ τ → τ ≤ t → T t s = (T t τ).comp (T τ s)) ∧
        (∀ f : SolenoidalLp G q,
          ContinuousOn (fun p : ℝ × ℝ ↦ T p.1 p.2 f) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1}) ∧
        (∀ (s : ℝ) (f : SolenoidalLp G q) (Df : Euclid3 → Mat3C),
          3 / 2 < q →
          0 ≤ s →
          MemOseenWeightedZ G q
            ((f : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C) Df →
          IsOseenStrongSolutionOn G q η velAng s f (fun t ↦ T t s f)) ∧
        (∀ (t : ℝ) (f : SolenoidalLp G q) (Df : Euclid3 → Mat3C) (D2f : Euclid3 → Hess3C),
          0 < t →
          MemOseenWeightedY G q
            ((f : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C) Df D2f →
          ContDiffOn ℝ 1 (fun s ↦ T t s f) (Set.Icc 0 t) ∧
            ∀ s ∈ Set.Icc 0 t,
              derivWithin (fun τ ↦ T t τ f) (Set.Icc 0 t) s =
                T t s (oseenSolenoidalOp G q η velAng s
                  ((f : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
                  Df D2f)) :=
  Iff.rfl

/-- Characterization of `IsOseenEvolutionOperator`. -/
theorem isOseenEvolutionOperator_iff {G : Set Euclid3} (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    {η velAng : ℝ → Euclid3}
    {T : ℝ → ℝ → SolenoidalLp G q →L[ℂ] SolenoidalLp G q} :
    IsOseenEvolutionOperator G q η velAng T ↔
      (∀ s : ℝ, 0 ≤ s → T s s = ContinuousLinearMap.id ℂ (SolenoidalLp G q)) ∧
        (∀ s τ t : ℝ, 0 ≤ s → s ≤ τ → τ ≤ t → T t s = (T t τ).comp (T τ s)) ∧
        (∀ f : SolenoidalLp G q,
          ContinuousOn (fun p : ℝ × ℝ ↦ T p.1 p.2 f) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1}) ∧
        (∀ (s : ℝ) (f : SolenoidalLp G q) (Df : Euclid3 → Mat3C),
          3 / 2 < q →
          0 ≤ s →
          MemOseenWeightedZ G q
            ((f : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C) Df →
          IsOseenStrongSolutionOn G q η velAng s f (fun t ↦ T t s f)) ∧
        (∀ (t : ℝ) (f : SolenoidalLp G q) (Df : Euclid3 → Mat3C) (D2f : Euclid3 → Hess3C),
          0 < t →
          MemOseenWeightedY G q
            ((f : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C) Df D2f →
          ContDiffOn ℝ 1 (fun s ↦ T t s f) (Set.Icc 0 t) ∧
            ∀ s ∈ Set.Icc 0 t,
              derivWithin (fun τ ↦ T t τ f) (Set.Icc 0 t) s =
                T t s (oseenSolenoidalOp G q η velAng s
                  ((f : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
                  Df D2f)) :=
  Iff.rfl

/-- Every Oseen evolution operator restricts on $(0, \infty)$ to a
`PaperLib.Dynamics.IsEvolutionFamily`. -/
theorem IsOseenEvolutionOperator.isEvolutionFamily {G : Set Euclid3} (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    {η velAng : ℝ → Euclid3}
    {T : ℝ → ℝ → SolenoidalLp G q →L[ℂ] SolenoidalLp G q}
    (hT : IsOseenEvolutionOperator G q η velAng T) :
    PaperLib.Dynamics.IsEvolutionFamily ℂ (0 : ℝ) T := by
  rw [isOseenEvolutionOperator_iff q] at hT
  simp only [PaperLib.Dynamics.isEvolutionFamily_def, PaperLib.Dynamics.openRay_coe, Set.mem_Ioi]
  refine ⟨fun t ht ↦ hT.1 t (le_of_lt ht),
    fun t s r hr hrs hst ↦ hT.2.1 r s t (le_of_lt hr) hrs hst,
    fun s hs f ↦ ?_⟩
  have hcomp : (fun t : ℝ ↦ T t s f) = (fun p : ℝ × ℝ ↦ T p.1 p.2 f) ∘ fun t : ℝ ↦ (t, s) := rfl
  rw [hcomp]
  refine (hT.2.2.1 f).comp (continuous_id.prodMk continuous_const).continuousOn fun t ht ↦ ?_
  exact ⟨le_of_lt hs, ht⟩

end EvolutionFamilies

/-! ### 2. Weighted Time-Forcing Spaces, H\"older Seminorms, and Duhamel Term -/

section DuhamelSpaces

/-- Weighted time-forcing supremum norm
$[g]_{q,\alpha,\kappa} := \sup_{\sigma \in (s, \mathcal{T})} (\sigma - s)^\kappa
\|\rho^\alpha g(\sigma)\|_{L^q(G)}$. -/
noncomputable def weightedTimeForcingSup (G : Set Euclid3) (q α κ s T_end : ℝ)
    (g : ℝ → Euclid3 → Vec3C) : ℝ :=
  sSup {r : ℝ | ∃ σ ∈ Set.Ioo s T_end,
    r = (σ - s) ^ κ * weightedLpNorm G (ENNReal.ofReal q) α (g σ)}

/-- Definitional unfolding of `weightedTimeForcingSup`. -/
theorem weightedTimeForcingSup_def (G : Set Euclid3) (q α κ s T_end : ℝ)
    (g : ℝ → Euclid3 → Vec3C) :
    weightedTimeForcingSup G q α κ s T_end g =
      sSup {r : ℝ | ∃ σ ∈ Set.Ioo s T_end,
        r = (σ - s) ^ κ * weightedLpNorm G (ENNReal.ofReal q) α (g σ)} := by
  unfold weightedTimeForcingSup; rfl

/-- Nonnegativity of `weightedTimeForcingSup`. -/
theorem weightedTimeForcingSup_nonneg (G : Set Euclid3) (q α κ s T_end : ℝ)
    (g : ℝ → Euclid3 → Vec3C) :
    0 ≤ weightedTimeForcingSup G q α κ s T_end g := by
  set S := {r : ℝ | ∃ σ ∈ Set.Ioo s T_end,
    r = (σ - s) ^ κ * weightedLpNorm G (ENNReal.ofReal q) α (g σ)}
  rw [weightedTimeForcingSup_def]
  change 0 ≤ sSup S
  by_cases hne : S.Nonempty
  · by_cases hbdd : BddAbove S
    · obtain ⟨r, σ, hσ, rfl⟩ := hne
      have hr0 : 0 ≤ (σ - s) ^ κ * weightedLpNorm G (ENNReal.ofReal q) α (g σ) :=
        mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hσ.1).le _) (weightedLpNorm_nonneg _ _ _ _)
      exact hr0.trans (le_csSup hbdd ⟨σ, hσ, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Weighted time-forcing membership $(\cdot - s)^\kappa g \in L^\infty(s, \mathcal{T};
L^q_{\alpha,\sigma}(G))$ including strong Bochner time-measurability on $(s, \mathcal{T})$. -/
def MemWeightedTimeForcing (G : Set Euclid3) (q α κ s T_end : ℝ)
    (g : ℝ → Euclid3 → Vec3C) : Prop :=
  0 ≤ κ ∧ κ < 1 ∧
    (∃ hmem : ∀ σ ∈ Set.Ioo s T_end, MemWeightedSolenoidalLp G q α (g σ),
      ∀ hq : 1 ≤ q,
        let := fact_one_le_ofReal hq
        AEStronglyMeasurable
          (fun σ ↦ if hσ : σ ∈ Set.Ioo s T_end
            then toSolenoidalLp q (memWeightedSolenoidalLp_iff.mp (hmem σ hσ)).2
            else 0)
          (volume.restrict (Set.Ioo s T_end)) ∧
        AEStronglyMeasurable
          (fun σ ↦ if hσ : σ ∈ Set.Ioo s T_end
            then (memWeightedLp_iff.mp
              (memWeightedSolenoidalLp_iff.mp (hmem σ hσ)).1).toLp (weightedField α (g σ))
            else 0)
          (volume.restrict (Set.Ioo s T_end))) ∧
    BddAbove {r : ℝ | ∃ σ ∈ Set.Ioo s T_end,
      r = (σ - s) ^ κ * weightedLpNorm G (ENNReal.ofReal q) α (g σ)}

/-- Definitional unfolding of `MemWeightedTimeForcing`. -/
theorem memWeightedTimeForcing_def (G : Set Euclid3) (q α κ s T_end : ℝ)
    (g : ℝ → Euclid3 → Vec3C) :
    MemWeightedTimeForcing G q α κ s T_end g ↔
      0 ≤ κ ∧ κ < 1 ∧
        (∃ hmem : ∀ σ ∈ Set.Ioo s T_end, MemWeightedSolenoidalLp G q α (g σ),
          ∀ hq : 1 ≤ q,
            let := fact_one_le_ofReal hq
            AEStronglyMeasurable
              (fun σ ↦ if hσ : σ ∈ Set.Ioo s T_end
                then toSolenoidalLp q (memWeightedSolenoidalLp_iff.mp (hmem σ hσ)).2
                else 0)
              (volume.restrict (Set.Ioo s T_end)) ∧
            AEStronglyMeasurable
              (fun σ ↦ if hσ : σ ∈ Set.Ioo s T_end
                then (memWeightedLp_iff.mp
                  (memWeightedSolenoidalLp_iff.mp (hmem σ hσ)).1).toLp (weightedField α (g σ))
                else 0)
              (volume.restrict (Set.Ioo s T_end))) ∧
        BddAbove {r : ℝ | ∃ σ ∈ Set.Ioo s T_end,
          r = (σ - s) ^ κ * weightedLpNorm G (ENNReal.ofReal q) α (g σ)} :=
  Iff.rfl

/-- Characterization of `MemWeightedTimeForcing`. -/
@[simp, grind =]
theorem memWeightedTimeForcing_iff {G : Set Euclid3} {q α κ s T_end : ℝ}
    {g : ℝ → Euclid3 → Vec3C} :
    MemWeightedTimeForcing G q α κ s T_end g ↔
      0 ≤ κ ∧ κ < 1 ∧
        (∃ hmem : ∀ σ ∈ Set.Ioo s T_end, MemWeightedSolenoidalLp G q α (g σ),
          ∀ hq : 1 ≤ q,
            let := fact_one_le_ofReal hq
            AEStronglyMeasurable
              (fun σ ↦ if hσ : σ ∈ Set.Ioo s T_end
                then toSolenoidalLp q (memWeightedSolenoidalLp_iff.mp (hmem σ hσ)).2
                else 0)
              (volume.restrict (Set.Ioo s T_end)) ∧
            AEStronglyMeasurable
              (fun σ ↦ if hσ : σ ∈ Set.Ioo s T_end
                then (memWeightedLp_iff.mp
                  (memWeightedSolenoidalLp_iff.mp (hmem σ hσ)).1).toLp (weightedField α (g σ))
                else 0)
              (volume.restrict (Set.Ioo s T_end))) ∧
        BddAbove {r : ℝ | ∃ σ ∈ Set.Ioo s T_end,
          r = (σ - s) ^ κ * weightedLpNorm G (ENNReal.ofReal q) α (g σ)} :=
  Iff.rfl

/-- Strong Bochner time-measurability of `g` into `SolenoidalLp G q` on `(s, T_end)` from
`MemWeightedTimeForcing`. -/
theorem MemWeightedTimeForcing.aestronglyMeasurable_solenoidal {G : Set Euclid3} (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] {α κ s T_end : ℝ} {g : ℝ → Euclid3 → Vec3C}
    (hg : MemWeightedTimeForcing G q α κ s T_end g)
    (hmem : ∀ σ ∈ Set.Ioo s T_end, MemSolenoidalLp G q (g σ)) :
    AEStronglyMeasurable
      (fun σ ↦ if hσ : σ ∈ Set.Ioo s T_end then toSolenoidalLp q (hmem σ hσ) else 0)
      (volume.restrict (Set.Ioo s T_end)) := by
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mp Fact.out
  obtain ⟨hmem₀, hm⟩ := hg.2.2.1
  have hsub : (fun σ ↦ if hσ : σ ∈ Set.Ioo s T_end
      then toSolenoidalLp q (memWeightedSolenoidalLp_iff.mp (hmem₀ σ hσ)).2 else 0) =
      fun σ ↦ if hσ : σ ∈ Set.Ioo s T_end then toSolenoidalLp q (hmem σ hσ) else 0 := by
    ext σ
    split_ifs <;> rfl
  simpa [hsub] using (hm hq).1

/-- Strong Bochner time-measurability of `weightedField α (g σ)` into
`Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)` on `(s, T_end)` from
`MemWeightedTimeForcing`. -/
theorem MemWeightedTimeForcing.aestronglyMeasurable_weightedLp {G : Set Euclid3} (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] {α κ s T_end : ℝ} {g : ℝ → Euclid3 → Vec3C}
    (hg : MemWeightedTimeForcing G q α κ s T_end g)
    (hmem : ∀ σ ∈ Set.Ioo s T_end, MemWeightedLp G (ENNReal.ofReal q) α (g σ)) :
    AEStronglyMeasurable
      (fun σ ↦ if hσ : σ ∈ Set.Ioo s T_end
        then (memWeightedLp_iff.mp (hmem σ hσ)).toLp (weightedField α (g σ))
        else 0)
      (volume.restrict (Set.Ioo s T_end)) := by
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mp Fact.out
  obtain ⟨hmem₀, hm⟩ := hg.2.2.1
  have hsub : (fun σ ↦ if hσ : σ ∈ Set.Ioo s T_end
      then (memWeightedLp_iff.mp
        (memWeightedSolenoidalLp_iff.mp (hmem₀ σ hσ)).1).toLp (weightedField α (g σ)) else 0) =
      fun σ ↦ if hσ : σ ∈ Set.Ioo s T_end
        then (memWeightedLp_iff.mp (hmem σ hσ)).toLp (weightedField α (g σ)) else 0 := by
    ext σ
    split_ifs <;> rfl
  simpa [hsub] using (hm hq).2

/-- Pointwise norm estimate $\|\rho^\alpha g(\sigma)\|_{L^q(G)} \le (\sigma - s)^{-\kappa}
[g]_{q,\alpha,\kappa}$ for $\sigma \in (s, \mathcal{T})$. -/
theorem MemWeightedTimeForcing.weightedLpNorm_le {G : Set Euclid3} {q α κ s T_end : ℝ}
    {g : ℝ → Euclid3 → Vec3C} (hg : MemWeightedTimeForcing G q α κ s T_end g)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo s T_end) :
    weightedLpNorm G (ENNReal.ofReal q) α (g σ) ≤
      (σ - s) ^ (-κ) * weightedTimeForcingSup G q α κ s T_end g := by
  rw [memWeightedTimeForcing_iff] at hg
  have hpos : 0 < σ - s := sub_pos.mpr hσ.1
  have hsup := le_csSup hg.2.2.2 ⟨σ, hσ, rfl⟩
  rw [← weightedTimeForcingSup_def] at hsup
  calc weightedLpNorm G (ENNReal.ofReal q) α (g σ)
      = (σ - s) ^ (-κ) * ((σ - s) ^ κ * weightedLpNorm G (ENNReal.ofReal q) α (g σ)) := by
        rw [← mul_assoc, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, one_mul]
    _ ≤ (σ - s) ^ (-κ) * weightedTimeForcingSup G q α κ s T_end g :=
        mul_le_mul_of_nonneg_left hsup (Real.rpow_nonneg hpos.le _)

/-- Weighted time-H\"older seminorm
$\{g\}_{q,\mu,\kappa} := \sup_{\frac{s+t}{2} < \sigma < t \le \mathcal{T}}
\frac{(\sigma - s)^{\kappa + \mu} \|g(t) - g(\sigma)\|_{L^q(G)}}{(t - \sigma)^\mu}$. -/
noncomputable def weightedTimeHolderSeminorm (G : Set Euclid3) (q μ κ s T_end : ℝ)
    (g : ℝ → Euclid3 → Vec3C) : ℝ :=
  sSup {r : ℝ | ∃ t ∈ Set.Ioc s T_end, ∃ σ ∈ Set.Ioo ((s + t) / 2) t,
    r = (σ - s) ^ (κ + μ) * lpNorm (g t - g σ) (ENNReal.ofReal q) (volume.restrict G) /
      (t - σ) ^ μ}

/-- Definitional unfolding of `weightedTimeHolderSeminorm`. -/
theorem weightedTimeHolderSeminorm_def (G : Set Euclid3) (q μ κ s T_end : ℝ)
    (g : ℝ → Euclid3 → Vec3C) :
    weightedTimeHolderSeminorm G q μ κ s T_end g =
      sSup {r : ℝ | ∃ t ∈ Set.Ioc s T_end, ∃ σ ∈ Set.Ioo ((s + t) / 2) t,
        r = (σ - s) ^ (κ + μ) * lpNorm (g t - g σ) (ENNReal.ofReal q) (volume.restrict G) /
          (t - σ) ^ μ} := by
  unfold weightedTimeHolderSeminorm; rfl

/-- Nonnegativity of `weightedTimeHolderSeminorm`. -/
theorem weightedTimeHolderSeminorm_nonneg (G : Set Euclid3) (q μ κ s T_end : ℝ)
    (g : ℝ → Euclid3 → Vec3C) :
    0 ≤ weightedTimeHolderSeminorm G q μ κ s T_end g := by
  set S := {r : ℝ | ∃ t ∈ Set.Ioc s T_end, ∃ σ ∈ Set.Ioo ((s + t) / 2) t,
    r = (σ - s) ^ (κ + μ) * lpNorm (g t - g σ) (ENNReal.ofReal q) (volume.restrict G) /
      (t - σ) ^ μ}
  rw [weightedTimeHolderSeminorm_def]
  change 0 ≤ sSup S
  by_cases hne : S.Nonempty
  · by_cases hbdd : BddAbove S
    · obtain ⟨r, t, ht, σ, hσ, rfl⟩ := hne
      have hsσ : 0 ≤ σ - s := by linarith [ht.1, hσ.1]
      have hσt : 0 ≤ t - σ := sub_nonneg.mpr hσ.2.le
      have hr0 : 0 ≤ (σ - s) ^ (κ + μ) *
          lpNorm (g t - g σ) (ENNReal.ofReal q) (volume.restrict G) / (t - σ) ^ μ :=
        div_nonneg (mul_nonneg (Real.rpow_nonneg hsσ _) lpNorm_nonneg) (Real.rpow_nonneg hσt _)
      exact hr0.trans (le_csSup hbdd ⟨t, ht, σ, hσ, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Time-continuity and singular H\"older regularity $g \in C((s, \mathcal{T}]; L^q_\sigma(G))$,
$\{g\}_{q,\mu,\kappa} < \infty$ for inhomogeneous forcing terms. -/
def IsTimeHolderForcing (G : Set Euclid3) (q μ κ s T_end : ℝ)
    (g : ℝ → Euclid3 → Vec3C) : Prop :=
  0 < μ ∧ μ ≤ 1 ∧ 0 ≤ κ ∧ κ < 1 ∧
    (∀ t ∈ Set.Ioc s T_end, MemSolenoidalLp G q (g t)) ∧
    (∀ t₀ ∈ Set.Ioc s T_end,
      Tendsto (fun t ↦ lpNorm (g t - g t₀) (ENNReal.ofReal q) (volume.restrict G))
        (𝓝[Set.Ioc s T_end] t₀) (𝓝 0)) ∧
    BddAbove {r : ℝ | ∃ t ∈ Set.Ioc s T_end, ∃ σ ∈ Set.Ioo ((s + t) / 2) t,
      r = (σ - s) ^ (κ + μ) * lpNorm (g t - g σ) (ENNReal.ofReal q) (volume.restrict G) /
        (t - σ) ^ μ}

/-- Definitional unfolding of `IsTimeHolderForcing`. -/
theorem isTimeHolderForcing_def (G : Set Euclid3) (q μ κ s T_end : ℝ)
    (g : ℝ → Euclid3 → Vec3C) :
    IsTimeHolderForcing G q μ κ s T_end g ↔
      0 < μ ∧ μ ≤ 1 ∧ 0 ≤ κ ∧ κ < 1 ∧
        (∀ t ∈ Set.Ioc s T_end, MemSolenoidalLp G q (g t)) ∧
        (∀ t₀ ∈ Set.Ioc s T_end,
          Tendsto (fun t ↦ lpNorm (g t - g t₀) (ENNReal.ofReal q) (volume.restrict G))
            (𝓝[Set.Ioc s T_end] t₀) (𝓝 0)) ∧
        BddAbove {r : ℝ | ∃ t ∈ Set.Ioc s T_end, ∃ σ ∈ Set.Ioo ((s + t) / 2) t,
          r = (σ - s) ^ (κ + μ) * lpNorm (g t - g σ) (ENNReal.ofReal q) (volume.restrict G) /
            (t - σ) ^ μ} :=
  Iff.rfl

/-- Characterization of `IsTimeHolderForcing`. -/
@[simp, grind =]
theorem isTimeHolderForcing_iff {G : Set Euclid3} {q μ κ s T_end : ℝ}
    {g : ℝ → Euclid3 → Vec3C} :
    IsTimeHolderForcing G q μ κ s T_end g ↔
      0 < μ ∧ μ ≤ 1 ∧ 0 ≤ κ ∧ κ < 1 ∧
        (∀ t ∈ Set.Ioc s T_end, MemSolenoidalLp G q (g t)) ∧
        (∀ t₀ ∈ Set.Ioc s T_end,
          Tendsto (fun t ↦ lpNorm (g t - g t₀) (ENNReal.ofReal q) (volume.restrict G))
            (𝓝[Set.Ioc s T_end] t₀) (𝓝 0)) ∧
        BddAbove {r : ℝ | ∃ t ∈ Set.Ioc s T_end, ∃ σ ∈ Set.Ioo ((s + t) / 2) t,
          r = (σ - s) ^ (κ + μ) * lpNorm (g t - g σ) (ENNReal.ofReal q) (volume.restrict G) /
            (t - σ) ^ μ} :=
  Iff.rfl

/-- Pointwise H\"older difference bound $\|g(t) - g(\sigma)\|_{L^q(G)} \le
\{g\}_{q,\mu,\kappa} (t - \sigma)^\mu (\sigma - s)^{-(\kappa + \mu)}$ for
$\frac{s+t}{2} < \sigma < t \le \mathcal{T}$. -/
theorem IsTimeHolderForcing.norm_sub_le {G : Set Euclid3} {q μ κ s T_end : ℝ}
    {g : ℝ → Euclid3 → Vec3C} (hg : IsTimeHolderForcing G q μ κ s T_end g)
    {t σ : ℝ} (ht : t ∈ Set.Ioc s T_end) (hσ : σ ∈ Set.Ioo ((s + t) / 2) t) :
    lpNorm (g t - g σ) (ENNReal.ofReal q) (volume.restrict G) ≤
      weightedTimeHolderSeminorm G q μ κ s T_end g *
        (t - σ) ^ μ * (σ - s) ^ (-(κ + μ)) := by
  rw [isTimeHolderForcing_iff] at hg
  have hsσ : 0 < σ - s := by linarith [ht.1, hσ.1]
  have hσt : 0 < t - σ := sub_pos.mpr hσ.2
  have hsup := le_csSup hg.2.2.2.2.2.2 ⟨t, ht, σ, hσ, rfl⟩
  rw [← weightedTimeHolderSeminorm_def] at hsup
  have hpow1 : 0 < (σ - s) ^ (κ + μ) := Real.rpow_pos_of_pos hsσ _
  have hpow2 : 0 < (t - σ) ^ μ := Real.rpow_pos_of_pos hσt _
  calc lpNorm (g t - g σ) (ENNReal.ofReal q) (volume.restrict G)
      = ((σ - s) ^ (κ + μ) * lpNorm (g t - g σ) (ENNReal.ofReal q) (volume.restrict G) /
          (t - σ) ^ μ) * (t - σ) ^ μ * (σ - s) ^ (-(κ + μ)) := by
        rw [div_mul_cancel₀ _ hpow2.ne', mul_assoc, mul_comm ((σ - s) ^ (κ + μ)), mul_assoc,
          ← Real.rpow_add hsσ, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ weightedTimeHolderSeminorm G q μ κ s T_end g *
          (t - σ) ^ μ * (σ - s) ^ (-(κ + μ)) := by
        gcongr

/-- Duhamel integral $v(t) = \int_s^t T(t, \sigma) g(\sigma)\,d\sigma$ in $L^q_\sigma(G)$. -/
noncomputable def duhamelTerm {G : Set Euclid3} (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (T : ℝ → ℝ → SolenoidalLp G q →L[ℂ] SolenoidalLp G q)
    (s : ℝ) (g : ℝ → SolenoidalLp G q) (t : ℝ) : SolenoidalLp G q :=
  ∫ σ in s..t, T t σ (g σ)

/-- Definitional unfolding of `duhamelTerm`. -/
theorem duhamelTerm_def {G : Set Euclid3} (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (T : ℝ → ℝ → SolenoidalLp G q →L[ℂ] SolenoidalLp G q)
    (s : ℝ) (g : ℝ → SolenoidalLp G q) (t : ℝ) :
    duhamelTerm q T s g t = ∫ σ in s..t, T t σ (g σ) := by
  unfold duhamelTerm; rfl

/-- At the initial time $t = s$, `duhamelTerm q T s g s = 0`. -/
@[simp]
theorem duhamelTerm_self {G : Set Euclid3} (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (T : ℝ → ℝ → SolenoidalLp G q →L[ℂ] SolenoidalLp G q)
    (s : ℝ) (g : ℝ → SolenoidalLp G q) :
    duhamelTerm q T s g s = 0 := by
  simp [duhamelTerm_def]

/-- Strong solution $v \in C^1((s, \mathcal{T}]; L^q_\sigma(G))$ to the inhomogeneous Oseen
equation $\frac{dv}{dt} + L(t) v = g(t)$ on $(s, \mathcal{T}]$ with $v(t) \in Y_q(G)$ and
$L(\cdot)v \in C((s, \mathcal{T}]; L^q_\sigma(G))$. -/
def IsInhomogeneousOseenStrongSolutionOn (G : Set Euclid3) (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (η velAng : ℝ → Euclid3) (s T_end : ℝ)
    (g : ℝ → SolenoidalLp G q) (v : ℝ → SolenoidalLp G q) : Prop :=
  ContDiffOn ℝ 1 v (Set.Ioc s T_end) ∧
    ∃ (Dv : ℝ → Euclid3 → Mat3C) (D2v : ℝ → Euclid3 → Hess3C),
      (∀ t ∈ Set.Ioc s T_end,
        MemOseenWeightedY G q
          ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
          (Dv t) (D2v t)) ∧
      ContinuousOn (fun t ↦ oseenSolenoidalOp G q η velAng t
        ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
        (Dv t) (D2v t)) (Set.Ioc s T_end) ∧
      ∀ t ∈ Set.Ioc s T_end,
        derivWithin v (Set.Ioc s T_end) t + oseenSolenoidalOp G q η velAng t
          ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
          (Dv t) (D2v t) = g t

/-- Definitional unfolding of `IsInhomogeneousOseenStrongSolutionOn`. -/
theorem isInhomogeneousOseenStrongSolutionOn_def (G : Set Euclid3) (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (η velAng : ℝ → Euclid3) (s T_end : ℝ)
    (g : ℝ → SolenoidalLp G q) (v : ℝ → SolenoidalLp G q) :
    IsInhomogeneousOseenStrongSolutionOn G q η velAng s T_end g v ↔
      ContDiffOn ℝ 1 v (Set.Ioc s T_end) ∧
        ∃ (Dv : ℝ → Euclid3 → Mat3C) (D2v : ℝ → Euclid3 → Hess3C),
          (∀ t ∈ Set.Ioc s T_end,
            MemOseenWeightedY G q
              ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
              (Dv t) (D2v t)) ∧
          ContinuousOn (fun t ↦ oseenSolenoidalOp G q η velAng t
            ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
            (Dv t) (D2v t)) (Set.Ioc s T_end) ∧
          ∀ t ∈ Set.Ioc s T_end,
            derivWithin v (Set.Ioc s T_end) t + oseenSolenoidalOp G q η velAng t
              ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
              (Dv t) (D2v t) = g t :=
  Iff.rfl

/-- Characterization of `IsInhomogeneousOseenStrongSolutionOn`. -/
@[simp, grind =]
theorem isInhomogeneousOseenStrongSolutionOn_iff {G : Set Euclid3} (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    {η velAng : ℝ → Euclid3} {s T_end : ℝ}
    {g : ℝ → SolenoidalLp G q} {v : ℝ → SolenoidalLp G q} :
    IsInhomogeneousOseenStrongSolutionOn G q η velAng s T_end g v ↔
      ContDiffOn ℝ 1 v (Set.Ioc s T_end) ∧
        ∃ (Dv : ℝ → Euclid3 → Mat3C) (D2v : ℝ → Euclid3 → Hess3C),
          (∀ t ∈ Set.Ioc s T_end,
            MemOseenWeightedY G q
              ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
              (Dv t) (D2v t)) ∧
          ContinuousOn (fun t ↦ oseenSolenoidalOp G q η velAng t
            ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
            (Dv t) (D2v t)) (Set.Ioc s T_end) ∧
          ∀ t ∈ Set.Ioc s T_end,
            derivWithin v (Set.Ioc s T_end) t + oseenSolenoidalOp G q η velAng t
              ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
              (Dv t) (D2v t) = g t :=
  Iff.rfl

end DuhamelSpaces

/-! ### 3. Navier--Stokes Perturbation Equations and Weighted Fujita--Kato Spaces -/

section NavierStokesPerturbation

/-- Spatial lift forcing term
$F_0(t) := \Delta b + (\eta + \omega \times x) \cdot \nabla b - \omega \times b - b \cdot \nabla b$.
-/
noncomputable def oseenLiftForceZero (η velAng : ℝ → Euclid3)
    (b : ℝ → Euclid3 → Vec3C) (t : ℝ) (x : Euclid3) : Vec3C :=
  laplacianOfHess (classicalHessVec3C (b t) x) +
    directionalConvect (rigidVelocity (η t) (velAng t) x) (classicalGradVec3C (b t) x) -
    crossVec3C (realToVec3C (velAng t)) (b t x) -
    convectVec3C (b t x) (classicalGradVec3C (b t) x)

/-- Definitional unfolding of `oseenLiftForceZero`. -/
theorem oseenLiftForceZero_def (η velAng : ℝ → Euclid3)
    (b : ℝ → Euclid3 → Vec3C) (t : ℝ) (x : Euclid3) :
    oseenLiftForceZero η velAng b t x =
      laplacianOfHess (classicalHessVec3C (b t) x) +
        directionalConvect (rigidVelocity (η t) (velAng t) x) (classicalGradVec3C (b t) x) -
        crossVec3C (realToVec3C (velAng t)) (b t x) -
        convectVec3C (b t x) (classicalGradVec3C (b t) x) := by
  unfold oseenLiftForceZero; rfl

/-- Pointwise time derivative $\partial_t b(t, x) \in \mathbb{C}^3$ of a time-dependent field
$b : \mathbb{R} \to \mathbb{R}^3 \to \mathbb{C}^3$. -/
noncomputable def timeDerivVec3C (b : ℝ → Euclid3 → Vec3C) (t : ℝ) (x : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun j : Fin 3 ↦ deriv (fun τ ↦ b τ x j) t

/-- Definitional unfolding of `timeDerivVec3C`. -/
theorem timeDerivVec3C_def (b : ℝ → Euclid3 → Vec3C) (t : ℝ) (x : Euclid3) :
    timeDerivVec3C b t x = WithLp.toLp 2 fun j : Fin 3 ↦ deriv (fun τ ↦ b τ x j) t := by
  unfold timeDerivVec3C; rfl

/-- Coordinate evaluation of `timeDerivVec3C`. -/
@[simp, grind =]
theorem timeDerivVec3C_apply (b : ℝ → Euclid3 → Vec3C) (t : ℝ) (x : Euclid3) (j : Fin 3) :
    timeDerivVec3C b t x j = deriv (fun τ ↦ b τ x j) t := by
  unfold timeDerivVec3C; rfl

/-- Total Navier--Stokes lift forcing $F(t) := F_0(t) - \partial_t b(t)$. -/
noncomputable def oseenLiftForce (η velAng : ℝ → Euclid3)
    (b : ℝ → Euclid3 → Vec3C) (t : ℝ) (x : Euclid3) : Vec3C :=
  oseenLiftForceZero η velAng b t x - timeDerivVec3C b t x

/-- Definitional unfolding of `oseenLiftForce`. -/
theorem oseenLiftForce_def (η velAng : ℝ → Euclid3)
    (b : ℝ → Euclid3 → Vec3C) (t : ℝ) (x : Euclid3) :
    oseenLiftForce η velAng b t x = oseenLiftForceZero η velAng b t x - timeDerivVec3C b t x := by
  unfold oseenLiftForce; rfl

/-- Unprojected Navier--Stokes perturbation forcing
$F(t) - v \cdot \nabla v - b \cdot \nabla v - v \cdot \nabla b$. -/
noncomputable def nsPerturbationForcing (η velAng : ℝ → Euclid3)
    (b : ℝ → Euclid3 → Vec3C) (v : ℝ → Euclid3 → Vec3C) (Dv : ℝ → Euclid3 → Mat3C)
    (t : ℝ) (x : Euclid3) : Vec3C :=
  oseenLiftForce η velAng b t x -
    convectVec3C (v t x) (Dv t x) -
    convectVec3C (b t x) (Dv t x) -
    convectVec3C (v t x) (classicalGradVec3C (b t) x)

/-- Definitional unfolding of `nsPerturbationForcing`. -/
theorem nsPerturbationForcing_def (η velAng : ℝ → Euclid3)
    (b : ℝ → Euclid3 → Vec3C) (v : ℝ → Euclid3 → Vec3C) (Dv : ℝ → Euclid3 → Mat3C)
    (t : ℝ) (x : Euclid3) :
    nsPerturbationForcing η velAng b v Dv t x =
      oseenLiftForce η velAng b t x -
        convectVec3C (v t x) (Dv t x) -
        convectVec3C (b t x) (Dv t x) -
        convectVec3C (v t x) (classicalGradVec3C (b t) x) := by
  unfold nsPerturbationForcing; rfl

/-- Projected Navier--Stokes perturbation forcing in `SolenoidalLp G q`:
$P\bigl(F(t) - v \cdot \nabla v - b \cdot \nabla v - v \cdot \nabla b\bigr)$. -/
noncomputable def nsPerturbationRhs (G : Set Euclid3) (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (η velAng : ℝ → Euclid3) (b : ℝ → Euclid3 → Vec3C)
    (v : ℝ → Euclid3 → Vec3C) (Dv : ℝ → Euclid3 → Mat3C) (t : ℝ) : SolenoidalLp G q :=
  toSolenoidalLp q
    (memSolenoidalLp_helmholtzProj G q (nsPerturbationForcing η velAng b v Dv t))

/-- Definitional unfolding of `nsPerturbationRhs`. -/
theorem nsPerturbationRhs_def (G : Set Euclid3) (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (η velAng : ℝ → Euclid3) (b : ℝ → Euclid3 → Vec3C)
    (v : ℝ → Euclid3 → Vec3C) (Dv : ℝ → Euclid3 → Mat3C) (t : ℝ) :
    nsPerturbationRhs G q η velAng b v Dv t =
      toSolenoidalLp q
        (memSolenoidalLp_helmholtzProj G q (nsPerturbationForcing η velAng b v Dv t)) := by
  unfold nsPerturbationRhs; rfl

/-- Strong solution $v \in C([0, \mathcal{T}_0]; L^q_\sigma(G)) \cap
C^1((0, \mathcal{T}_0]; L^q_\sigma(G))$ to the perturbed Navier--Stokes initial value problem
$\frac{dv}{dt} + L(t)v + P(v \cdot \nabla v + b \cdot \nabla v + v \cdot \nabla b) = P F(t)$,
$v(0) = v_0$. -/
def IsNavierStokesPerturbationStrongSolutionOn (G : Set Euclid3) (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (η velAng : ℝ → Euclid3) (b : ℝ → Euclid3 → Vec3C) (v₀ : SolenoidalLp G q)
    (T₀ : ℝ) (v : ℝ → SolenoidalLp G q) : Prop :=
  ContinuousOn v (Set.Icc 0 T₀) ∧
    v 0 = v₀ ∧
    ContDiffOn ℝ 1 v (Set.Ioc 0 T₀) ∧
    ∃ (Dv : ℝ → Euclid3 → Mat3C) (D2v : ℝ → Euclid3 → Hess3C),
      (∀ t ∈ Set.Ioc 0 T₀,
        MemOseenWeightedY G q
          ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
          (Dv t) (D2v t)) ∧
      ContinuousOn (fun t ↦ oseenSolenoidalOp G q η velAng t
        ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
        (Dv t) (D2v t)) (Set.Ioc 0 T₀) ∧
      ∀ t ∈ Set.Ioc 0 T₀,
        derivWithin v (Set.Ioc 0 T₀) t + oseenSolenoidalOp G q η velAng t
          ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
          (Dv t) (D2v t) =
          nsPerturbationRhs G q η velAng b
            (fun τ ↦ ((v τ : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C))
            Dv t

/-- Definitional unfolding of `IsNavierStokesPerturbationStrongSolutionOn`. -/
theorem isNavierStokesPerturbationStrongSolutionOn_def (G : Set Euclid3) (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (η velAng : ℝ → Euclid3) (b : ℝ → Euclid3 → Vec3C) (v₀ : SolenoidalLp G q)
    (T₀ : ℝ) (v : ℝ → SolenoidalLp G q) :
    IsNavierStokesPerturbationStrongSolutionOn G q η velAng b v₀ T₀ v ↔
      ContinuousOn v (Set.Icc 0 T₀) ∧
        v 0 = v₀ ∧
        ContDiffOn ℝ 1 v (Set.Ioc 0 T₀) ∧
        ∃ (Dv : ℝ → Euclid3 → Mat3C) (D2v : ℝ → Euclid3 → Hess3C),
          (∀ t ∈ Set.Ioc 0 T₀,
            MemOseenWeightedY G q
              ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
              (Dv t) (D2v t)) ∧
          ContinuousOn (fun t ↦ oseenSolenoidalOp G q η velAng t
            ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
            (Dv t) (D2v t)) (Set.Ioc 0 T₀) ∧
          ∀ t ∈ Set.Ioc 0 T₀,
            derivWithin v (Set.Ioc 0 T₀) t + oseenSolenoidalOp G q η velAng t
              ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
              (Dv t) (D2v t) =
              nsPerturbationRhs G q η velAng b
                (fun τ ↦
                  ((v τ : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C))
                Dv t :=
  Iff.rfl

/-- Characterization of `IsNavierStokesPerturbationStrongSolutionOn`. -/
@[simp, grind =]
theorem isNavierStokesPerturbationStrongSolutionOn_iff {G : Set Euclid3} (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    {η velAng : ℝ → Euclid3} {b : ℝ → Euclid3 → Vec3C} {v₀ : SolenoidalLp G q}
    {T₀ : ℝ} {v : ℝ → SolenoidalLp G q} :
    IsNavierStokesPerturbationStrongSolutionOn G q η velAng b v₀ T₀ v ↔
      ContinuousOn v (Set.Icc 0 T₀) ∧
        v 0 = v₀ ∧
        ContDiffOn ℝ 1 v (Set.Ioc 0 T₀) ∧
        ∃ (Dv : ℝ → Euclid3 → Mat3C) (D2v : ℝ → Euclid3 → Hess3C),
          (∀ t ∈ Set.Ioc 0 T₀,
            MemOseenWeightedY G q
              ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
              (Dv t) (D2v t)) ∧
          ContinuousOn (fun t ↦ oseenSolenoidalOp G q η velAng t
            ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
            (Dv t) (D2v t)) (Set.Ioc 0 T₀) ∧
          ∀ t ∈ Set.Ioc 0 T₀,
            derivWithin v (Set.Ioc 0 T₀) t + oseenSolenoidalOp G q η velAng t
              ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C)
              (Dv t) (D2v t) =
              nsPerturbationRhs G q η velAng b
                (fun τ ↦
                  ((v τ : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C))
                Dv t :=
  Iff.rfl

/-- Mild solution integral equation
$v(t) = T(t, 0)v_0 + \int_0^t T(t, s) P(F - v \cdot \nabla v - b \cdot \nabla v -
v \cdot \nabla b)(s)\,ds$ on $(0, \mathcal{T}_0]$. -/
def IsNavierStokesMildSolutionOn (G : Set Euclid3) (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (η velAng : ℝ → Euclid3)
    (T : ℝ → ℝ → SolenoidalLp G q →L[ℂ] SolenoidalLp G q)
    (b : ℝ → Euclid3 → Vec3C) (v₀ : SolenoidalLp G q)
    (T₀ : ℝ) (v : ℝ → SolenoidalLp G q) (Dv : ℝ → Euclid3 → Mat3C) : Prop :=
  (∀ t ∈ Set.Ioc 0 T₀,
    HasWeakSpatialGradVec G
      ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C) (Dv t)) ∧
    ∀ t ∈ Set.Ioc 0 T₀,
      v t = T t 0 v₀ +
        duhamelTerm q T 0
          (nsPerturbationRhs G q η velAng b
            (fun τ ↦ ((v τ : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C))
            Dv) t

/-- Definitional unfolding of `IsNavierStokesMildSolutionOn`. -/
theorem isNavierStokesMildSolutionOn_def (G : Set Euclid3) (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (η velAng : ℝ → Euclid3)
    (T : ℝ → ℝ → SolenoidalLp G q →L[ℂ] SolenoidalLp G q)
    (b : ℝ → Euclid3 → Vec3C) (v₀ : SolenoidalLp G q)
    (T₀ : ℝ) (v : ℝ → SolenoidalLp G q) (Dv : ℝ → Euclid3 → Mat3C) :
    IsNavierStokesMildSolutionOn G q η velAng T b v₀ T₀ v Dv ↔
      (∀ t ∈ Set.Ioc 0 T₀,
        HasWeakSpatialGradVec G
          ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C) (Dv t)) ∧
        ∀ t ∈ Set.Ioc 0 T₀,
          v t = T t 0 v₀ +
            duhamelTerm q T 0
              (nsPerturbationRhs G q η velAng b
                (fun τ ↦
                  ((v τ : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C))
                Dv) t :=
  Iff.rfl

/-- Characterization of `IsNavierStokesMildSolutionOn`. -/
@[simp, grind =]
theorem isNavierStokesMildSolutionOn_iff {G : Set Euclid3} (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)]
    {η velAng : ℝ → Euclid3}
    {T : ℝ → ℝ → SolenoidalLp G q →L[ℂ] SolenoidalLp G q}
    {b : ℝ → Euclid3 → Vec3C} {v₀ : SolenoidalLp G q}
    {T₀ : ℝ} {v : ℝ → SolenoidalLp G q} {Dv : ℝ → Euclid3 → Mat3C} :
    IsNavierStokesMildSolutionOn G q η velAng T b v₀ T₀ v Dv ↔
      (∀ t ∈ Set.Ioc 0 T₀,
        HasWeakSpatialGradVec G
          ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C) (Dv t)) ∧
        ∀ t ∈ Set.Ioc 0 T₀,
          v t = T t 0 v₀ +
            duhamelTerm q T 0
              (nsPerturbationRhs G q η velAng b
                (fun τ ↦
                  ((v τ : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C))
                Dv) t :=
  Iff.rfl

/-- Fujita--Kato uniqueness class
$v \in L^\infty(0, \mathcal{T}; L^q_\sigma(G))$, $t^{1/2}\nabla v \in L^\infty(0,
  \mathcal{T}; L^q(G))$. -/
def MemNavierStokesUniquenessClass (G : Set Euclid3) (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] (T₀ : ℝ)
    (v : ℝ → SolenoidalLp G q) (Dv : ℝ → Euclid3 → Mat3C) : Prop :=
  (∃ M₀ : ℝ, ∀ t ∈ Set.Ioo 0 T₀, ‖v t‖ ≤ M₀) ∧
    (∀ t ∈ Set.Ioo 0 T₀,
      HasWeakSpatialGradVec G
        ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C) (Dv t) ∧
      MemLp (Dv t) (ENNReal.ofReal q) (volume.restrict G)) ∧
    ∃ M₁ : ℝ, ∀ t ∈ Set.Ioo 0 T₀,
      t ^ (1 / 2 : ℝ) * lpNorm (Dv t) (ENNReal.ofReal q) (volume.restrict G) ≤ M₁

/-- Definitional unfolding of `MemNavierStokesUniquenessClass`. -/
theorem memNavierStokesUniquenessClass_def (G : Set Euclid3) (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] (T₀ : ℝ)
    (v : ℝ → SolenoidalLp G q) (Dv : ℝ → Euclid3 → Mat3C) :
    MemNavierStokesUniquenessClass G q T₀ v Dv ↔
      (∃ M₀ : ℝ, ∀ t ∈ Set.Ioo 0 T₀, ‖v t‖ ≤ M₀) ∧
        (∀ t ∈ Set.Ioo 0 T₀,
          HasWeakSpatialGradVec G
            ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C) (Dv t) ∧
          MemLp (Dv t) (ENNReal.ofReal q) (volume.restrict G)) ∧
        ∃ M₁ : ℝ, ∀ t ∈ Set.Ioo 0 T₀,
          t ^ (1 / 2 : ℝ) * lpNorm (Dv t) (ENNReal.ofReal q) (volume.restrict G) ≤ M₁ :=
  Iff.rfl

/-- Characterization of `MemNavierStokesUniquenessClass`. -/
@[simp, grind =]
theorem memNavierStokesUniquenessClass_iff {G : Set Euclid3} (q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] {T₀ : ℝ}
    {v : ℝ → SolenoidalLp G q} {Dv : ℝ → Euclid3 → Mat3C} :
    MemNavierStokesUniquenessClass G q T₀ v Dv ↔
      (∃ M₀ : ℝ, ∀ t ∈ Set.Ioo 0 T₀, ‖v t‖ ≤ M₀) ∧
        (∀ t ∈ Set.Ioo 0 T₀,
          HasWeakSpatialGradVec G
            ((v t : Lp Vec3C (ENNReal.ofReal q) (volume.restrict G)) : Euclid3 → Vec3C) (Dv t) ∧
          MemLp (Dv t) (ENNReal.ofReal q) (volume.restrict G)) ∧
        ∃ M₁ : ℝ, ∀ t ∈ Set.Ioo 0 T₀,
          t ^ (1 / 2 : ℝ) * lpNorm (Dv t) (ENNReal.ofReal q) (volume.restrict G) ≤ M₁ :=
  Iff.rfl

/-- Weighted Fujita--Kato Banach space norm
$\|v\|_{X_{\mathcal{T}}} = \sup_{0 < t \le \mathcal{T}} t^{3/(2q)} \|v(t)\|_{L^\infty(G)} +
\sup_{0 < t \le \mathcal{T}} t^{1/2} \|\rho \nabla v(t)\|_{L^q(G)}$. -/
noncomputable def weightedNavierStokesNorm (G : Set Euclid3) (q T₀ : ℝ)
    (v : ℝ → Euclid3 → Vec3C) (Dv : ℝ → Euclid3 → Mat3C) : ℝ :=
  sSup {r : ℝ | ∃ t ∈ Set.Ioc 0 T₀,
      r = t ^ (3 / (2 * q)) * lpNorm (v t) ⊤ (volume.restrict G)} +
    sSup {r : ℝ | ∃ t ∈ Set.Ioc 0 T₀,
      r = t ^ (1 / 2 : ℝ) * weightedLpNorm G (ENNReal.ofReal q) 1 (Dv t)}

/-- Definitional unfolding of `weightedNavierStokesNorm`. -/
theorem weightedNavierStokesNorm_def (G : Set Euclid3) (q T₀ : ℝ)
    (v : ℝ → Euclid3 → Vec3C) (Dv : ℝ → Euclid3 → Mat3C) :
    weightedNavierStokesNorm G q T₀ v Dv =
      sSup {r : ℝ | ∃ t ∈ Set.Ioc 0 T₀,
          r = t ^ (3 / (2 * q)) * lpNorm (v t) ⊤ (volume.restrict G)} +
        sSup {r : ℝ | ∃ t ∈ Set.Ioc 0 T₀,
          r = t ^ (1 / 2 : ℝ) * weightedLpNorm G (ENNReal.ofReal q) 1 (Dv t)} := by
  unfold weightedNavierStokesNorm; rfl

/-- Nonnegativity of `weightedNavierStokesNorm`. -/
theorem weightedNavierStokesNorm_nonneg (G : Set Euclid3) (q T₀ : ℝ)
    (v : ℝ → Euclid3 → Vec3C) (Dv : ℝ → Euclid3 → Mat3C) :
    0 ≤ weightedNavierStokesNorm G q T₀ v Dv := by
  rw [weightedNavierStokesNorm_def]
  have h1 : 0 ≤ sSup {r : ℝ | ∃ t ∈ Set.Ioc 0 T₀,
      r = t ^ (3 / (2 * q)) * lpNorm (v t) ⊤ (volume.restrict G)} := by
    set S := {r : ℝ | ∃ t ∈ Set.Ioc 0 T₀,
      r = t ^ (3 / (2 * q)) * lpNorm (v t) ⊤ (volume.restrict G)}
    by_cases hne : S.Nonempty
    · by_cases hbdd : BddAbove S
      · obtain ⟨r, t, ht, rfl⟩ := hne
        exact (mul_nonneg (Real.rpow_nonneg ht.1.le _) lpNorm_nonneg).trans
          (le_csSup hbdd ⟨t, ht, rfl⟩)
      · rw [Real.sSup_of_not_bddAbove hbdd]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  have h2 : 0 ≤ sSup {r : ℝ | ∃ t ∈ Set.Ioc 0 T₀,
      r = t ^ (1 / 2 : ℝ) * weightedLpNorm G (ENNReal.ofReal q) 1 (Dv t)} := by
    set S := {r : ℝ | ∃ t ∈ Set.Ioc 0 T₀,
      r = t ^ (1 / 2 : ℝ) * weightedLpNorm G (ENNReal.ofReal q) 1 (Dv t)}
    by_cases hne : S.Nonempty
    · by_cases hbdd : BddAbove S
      · obtain ⟨r, t, ht, rfl⟩ := hne
        exact (mul_nonneg (Real.rpow_nonneg ht.1.le _) (weightedLpNorm_nonneg _ _ _ _)).trans
          (le_csSup hbdd ⟨t, ht, rfl⟩)
      · rw [Real.sSup_of_not_bddAbove hbdd]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  exact add_nonneg h1 h2

/-- Membership in the weighted Fujita--Kato Banach space $X_{\mathcal{T}}$ on $(0, \mathcal{T}_0]$.
-/
def MemWeightedNavierStokesSpace (G : Set Euclid3) (q T₀ : ℝ)
    (v : ℝ → Euclid3 → Vec3C) (Dv : ℝ → Euclid3 → Mat3C) : Prop :=
  (∀ t ∈ Set.Ioc 0 T₀,
    HasWeakSpatialGradVec G (v t) (Dv t) ∧
    MemLp (v t) ⊤ (volume.restrict G) ∧
    MemWeightedLp G (ENNReal.ofReal q) 1 (Dv t)) ∧
  (∀ t₀ ∈ Set.Ioc 0 T₀,
    Tendsto (fun t ↦ lpNorm (v t - v t₀) ⊤ (volume.restrict G))
      (𝓝[Set.Ioc 0 T₀] t₀) (𝓝 0)) ∧
  BddAbove {r : ℝ | ∃ t ∈ Set.Ioc 0 T₀,
    r = t ^ (3 / (2 * q)) * lpNorm (v t) ⊤ (volume.restrict G)} ∧
  BddAbove {r : ℝ | ∃ t ∈ Set.Ioc 0 T₀,
    r = t ^ (1 / 2 : ℝ) * weightedLpNorm G (ENNReal.ofReal q) 1 (Dv t)}

/-- Definitional unfolding of `MemWeightedNavierStokesSpace`. -/
theorem memWeightedNavierStokesSpace_def (G : Set Euclid3) (q T₀ : ℝ)
    (v : ℝ → Euclid3 → Vec3C) (Dv : ℝ → Euclid3 → Mat3C) :
    MemWeightedNavierStokesSpace G q T₀ v Dv ↔
      (∀ t ∈ Set.Ioc 0 T₀,
        HasWeakSpatialGradVec G (v t) (Dv t) ∧
        MemLp (v t) ⊤ (volume.restrict G) ∧
        MemWeightedLp G (ENNReal.ofReal q) 1 (Dv t)) ∧
      (∀ t₀ ∈ Set.Ioc 0 T₀,
        Tendsto (fun t ↦ lpNorm (v t - v t₀) ⊤ (volume.restrict G))
          (𝓝[Set.Ioc 0 T₀] t₀) (𝓝 0)) ∧
      BddAbove {r : ℝ | ∃ t ∈ Set.Ioc 0 T₀,
        r = t ^ (3 / (2 * q)) * lpNorm (v t) ⊤ (volume.restrict G)} ∧
      BddAbove {r : ℝ | ∃ t ∈ Set.Ioc 0 T₀,
        r = t ^ (1 / 2 : ℝ) * weightedLpNorm G (ENNReal.ofReal q) 1 (Dv t)} :=
  Iff.rfl

/-- Characterization of `MemWeightedNavierStokesSpace`. -/
@[simp, grind =]
theorem memWeightedNavierStokesSpace_iff {G : Set Euclid3} {q T₀ : ℝ}
    {v : ℝ → Euclid3 → Vec3C} {Dv : ℝ → Euclid3 → Mat3C} :
    MemWeightedNavierStokesSpace G q T₀ v Dv ↔
      (∀ t ∈ Set.Ioc 0 T₀,
        HasWeakSpatialGradVec G (v t) (Dv t) ∧
        MemLp (v t) ⊤ (volume.restrict G) ∧
        MemWeightedLp G (ENNReal.ofReal q) 1 (Dv t)) ∧
      (∀ t₀ ∈ Set.Ioc 0 T₀,
        Tendsto (fun t ↦ lpNorm (v t - v t₀) ⊤ (volume.restrict G))
          (𝓝[Set.Ioc 0 T₀] t₀) (𝓝 0)) ∧
      BddAbove {r : ℝ | ∃ t ∈ Set.Ioc 0 T₀,
        r = t ^ (3 / (2 * q)) * lpNorm (v t) ⊤ (volume.restrict G)} ∧
      BddAbove {r : ℝ | ∃ t ∈ Set.Ioc 0 T₀,
        r = t ^ (1 / 2 : ℝ) * weightedLpNorm G (ENNReal.ofReal q) 1 (Dv t)} :=
  Iff.rfl

/-- Pointwise $L^\infty$ and weighted gradient bounds for elements of $X_{\mathcal{T}_0}$:
$t^{3/(2q)}\|v(t)\|_\infty \le \|v\|_{X_{\mathcal{T}_0}}$ and
$t^{1/2}\|\rho \nabla v(t)\|_q \le \|v\|_{X_{\mathcal{T}_0}}$ for $t \in (0, \mathcal{T}_0]$. -/
theorem MemWeightedNavierStokesSpace.bounds {G : Set Euclid3} {q T₀ : ℝ}
    {v : ℝ → Euclid3 → Vec3C} {Dv : ℝ → Euclid3 → Mat3C}
    (hv : MemWeightedNavierStokesSpace G q T₀ v Dv)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 T₀) :
    t ^ (3 / (2 * q)) * lpNorm (v t) ⊤ (volume.restrict G) ≤
        weightedNavierStokesNorm G q T₀ v Dv ∧
      t ^ (1 / 2 : ℝ) * weightedLpNorm G (ENNReal.ofReal q) 1 (Dv t) ≤
        weightedNavierStokesNorm G q T₀ v Dv := by
  rw [memWeightedNavierStokesSpace_iff] at hv
  have hsup1 := le_csSup hv.2.2.1 ⟨t, ht, rfl⟩
  have hsup2 := le_csSup hv.2.2.2 ⟨t, ht, rfl⟩
  have hnonneg1 : 0 ≤ sSup {r : ℝ | ∃ τ ∈ Set.Ioc 0 T₀,
      r = τ ^ (3 / (2 * q)) * lpNorm (v τ) ⊤ (volume.restrict G)} :=
    (mul_nonneg (Real.rpow_nonneg ht.1.le _) lpNorm_nonneg).trans hsup1
  have hnonneg2 : 0 ≤ sSup {r : ℝ | ∃ τ ∈ Set.Ioc 0 T₀,
      r = τ ^ (1 / 2 : ℝ) * weightedLpNorm G (ENNReal.ofReal q) 1 (Dv τ)} :=
    (mul_nonneg (Real.rpow_nonneg ht.1.le _) (weightedLpNorm_nonneg _ _ _ _)).trans hsup2
  rw [weightedNavierStokesNorm_def]
  exact ⟨le_add_of_le_of_nonneg hsup1 hnonneg2, le_add_of_nonneg_of_le hnonneg1 hsup2⟩

end NavierStokesPerturbation

/-! ### 4. Non-Degenerate Positive and Negative Witnesses -/

section Witnesses

private lemma curlBumpVec3_not_ae_zero_eo {G : Set Euclid3} {χ : Euclid3 → ℝ}
    (hd2 : ¬ (partialDerivReal 2 χ =ᵐ[volume.restrict G] 0)) :
    ¬ (curlBumpVec3 χ =ᵐ[volume.restrict G] 0) :=
  fun hae ↦ hd2 (hae.mono fun _ hx ↦ Complex.ofReal_eq_zero.mp
    (by simpa using congrArg (fun v : Vec3C ↦ v 1) hx))

/-- Positive witness: on the exterior obstacle domain $D = (\overline{B}(0, 1/2))^c$, for any
$q > 1$ and angular velocity $\omega$, there exists a non-zero smooth compactly supported
solenoidal field $\varphi \in C_{c,\sigma}^\infty(D)$ lying in $D_q(L(t))$ for all $t \in
\mathbb{R}$
with $P_D \varphi = \varphi$ a.e. on $D$. -/
theorem exists_not_ae_zero_memOseenDomain_and_helmholtzProj {q : ℝ} (hq : 1 < q)
    (velAng : ℝ → Euclid3) :
    let D : Set Euclid3 := (closedBall (0 : Euclid3) (1 / 2))ᶜ
    ∃ φ : Euclid3 → Vec3C,
      ¬ (φ =ᵐ[volume.restrict D] 0) ∧
        (∀ t : ℝ, MemOseenDomain D q velAng t φ (classicalGradVec3C φ) (classicalHessVec3C φ)) ∧
        IsHelmholtzDecompOn D q φ φ 0 0 ∧
        helmholtzProj D q φ =ᵐ[volume.restrict D] φ := by
  intro D
  have hD : IsExteriorObstacleDomain D := isExteriorObstacleDomain_compl_closedBall_half
  obtain ⟨χ, hχ, _, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero hD.isOpen
    ⟨EuclideanSpace.single 0 1, by simp [D]; norm_num⟩
  have hφ_sol : IsSmoothCompactSolenoidalTestOn D (curlBumpVec3 χ) :=
    isSmoothCompactSolenoidalTestOn_curlBumpVec3 hχ
  have hφ_mem : MemSolenoidalLp D q (curlBumpVec3 χ) :=
    memSolenoidalLp_of_isSmoothCompactSolenoidalTestOn q hφ_sol
  have hφ_Y := memOseenWeightedY_of_isSmoothCompactSolenoidalTestOn q hφ_sol
  exact ⟨curlBumpVec3 χ, curlBumpVec3_not_ae_zero_eo (hd_ne 2),
    fun t ↦ hφ_Y.memOseenDomain velAng t, hφ_mem.isHelmholtzDecompOn,
    helmholtzProj_ae_eq_self hD hq hφ_mem⟩

/-- Positive witness: on $D = (\overline{B}(0, 1/2))^c$ ($q > 1$), the gradient
$Dp = \nabla \chi \not\equiv_{\text{a.e.}} 0$ of a smooth compactly supported bump
$\chi \in C_c^\infty(D; \mathbb{R})$ admits the pure-gradient Helmholtz decomposition
$Dp = 0 + \nabla \chi$ and satisfies $P_D(Dp) = 0$ a.e. on $D$. -/
theorem exists_not_ae_zero_helmholtzProj_grad_zero {q : ℝ} (hq : 1 < q) :
    let D : Set Euclid3 := (closedBall (0 : Euclid3) (1 / 2))ᶜ
    ∃ (p : Euclid3 → ℂ) (Dp : Euclid3 → Vec3C),
      ¬ (Dp =ᵐ[volume.restrict D] 0) ∧
        IsHelmholtzDecompOn D q Dp 0 p Dp ∧
        helmholtzProj D q Dp =ᵐ[volume.restrict D] 0 := by
  intro D
  have hD : IsExteriorObstacleDomain D := isExteriorObstacleDomain_compl_closedBall_half
  obtain ⟨χ, hχ, _, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero hD.isOpen
    ⟨EuclideanSpace.single 0 1, by simp [D]; norm_num⟩
  let p : Euclid3 → ℂ := fun x ↦ (χ x : ℂ)
  let Dp : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (partialDerivReal k χ x : ℂ)
  have hp_weak : HasWeakGradScalarOn D p Dp := fun k ↦
    ⟨by
      have hwd := hasMultiIndexWeakDeriv_of_contDiff (Ω := D) (unitMultiIndex k) hχ.2.1
      rw [multiIndexPartialDeriv_unitMultiIndex] at hwd
      exact hwd,
    hasMultiIndexWeakDeriv_zero_fun D (unitMultiIndex k)⟩
  have hDp_lp : MemLp Dp (ENNReal.ofReal q) (volume.restrict D) := by
    have hcont : Continuous Dp :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
        Complex.continuous_ofReal.comp (contDiff_partialDerivReal k hχ.2.1).continuous)
    have hsupp : HasCompactSupport Dp := by
      refine HasCompactSupport.of_support_subset_isCompact hχ.1.isCompact fun x hx ↦ ?_
      rw [Function.mem_support] at hx
      by_contra hnot
      apply hx
      ext k
      have hk0 : partialDerivReal k χ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (tsupport_partialDerivReal_subset k χ hm)
      simp only [Dp]
      change ((partialDerivReal k χ x : ℝ) : ℂ) = 0
      rw [hk0, Complex.ofReal_zero]
    exact (hcont.memLp_of_hasCompactSupport hsupp).restrict D
  have hp_loc : ∀ R : ℝ, 0 < R →
      MemLp p (ENNReal.ofReal q) (volume.restrict (exteriorTrunc D R)) := fun R _ ↦
    ((Complex.continuous_ofReal.comp hχ.2.1.continuous).memLp_of_hasCompactSupport
      (hχ.1.comp_left Complex.ofReal_zero)).restrict (exteriorTrunc D R)
  have hDp_ne : ¬ (Dp =ᵐ[volume.restrict D] 0) := fun hae ↦
    hd_ne 0 (hae.mono fun x hx ↦ Complex.ofReal_eq_zero.mp
      (by simpa [Dp] using congrArg (fun v : Vec3C ↦ v 0) hx))
  exact ⟨p, Dp, hDp_ne, isHelmholtzDecompOn_grad hp_weak hDp_lp hp_loc,
    helmholtzProj_grad_ae_zero hD hq hp_weak hDp_lp hp_loc⟩

/-- Negative witness: for $q > 0$, the constant field $u \equiv e_0$ fails `MemStokesDomain` and
`MemOseenDomain` on the exterior domain $(\overline{B}(0, 1/2))^c$. -/
theorem not_memOseenDomain_const_e0_exterior {q : ℝ} (hq : 0 < q)
    (velAng : ℝ → Euclid3) (t : ℝ) :
    ¬ MemStokesDomain (closedBall (0 : Euclid3) (1 / 2))ᶜ q
        (fun _ : Euclid3 ↦ (EuclideanSpace.single 0 (1 : ℂ) : Vec3C)) 0 0 ∧
      ¬ MemOseenDomain (closedBall (0 : Euclid3) (1 / 2))ᶜ q velAng t
        (fun _ : Euclid3 ↦ (EuclideanSpace.single 0 (1 : ℂ) : Vec3C)) 0 0 := by
  have hnot := not_memSolenoidalLp_const_e0_exterior hq
  exact ⟨fun h ↦ hnot (memStokesDomain_iff.mp h).1,
    fun h ↦ hnot (memStokesDomain_iff.mp (memOseenDomain_iff.mp h).1).1⟩

/-- Positive witness: on $D = (\overline{B}(0, 1/2))^c$, for all $q, \alpha \in \mathbb{R}$,
there exists a non-zero smooth compactly supported solenoidal field
$\varphi \in C_{c,\sigma}^\infty(D)$ whose constant trajectory lies in
`MemWeightedTimeForcing D q α 0 0 1`. -/
theorem exists_not_ae_zero_memWeightedTimeForcing (q α : ℝ) :
    let D : Set Euclid3 := (closedBall (0 : Euclid3) (1 / 2))ᶜ
    ∃ φ : Euclid3 → Vec3C,
      ¬ (φ =ᵐ[volume.restrict D] 0) ∧
        MemWeightedTimeForcing D q α 0 0 1 (fun _ ↦ φ) := by
  intro D
  have hD : IsExteriorObstacleDomain D := isExteriorObstacleDomain_compl_closedBall_half
  obtain ⟨χ, hχ, _, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero hD.isOpen
    ⟨EuclideanSpace.single 0 1, by simp [D]; norm_num⟩
  have hφ_sol : IsSmoothCompactSolenoidalTestOn D (curlBumpVec3 χ) :=
    isSmoothCompactSolenoidalTestOn_curlBumpVec3 hχ
  have hφ_wsol : MemWeightedSolenoidalLp D q α (curlBumpVec3 χ) :=
    memWeightedSolenoidalLp_of_isSmoothCompactSolenoidalTestOn q α hφ_sol
  refine ⟨curlBumpVec3 χ, curlBumpVec3_not_ae_zero_eo (hd_ne 2), le_rfl, zero_lt_one,
    ⟨fun _ _ ↦ hφ_wsol, fun hq1 ↦ ?_⟩, ?_⟩
  · let := fact_one_le_ofReal hq1
    refine ⟨(aestronglyMeasurable_const (b :=
        toSolenoidalLp q (memWeightedSolenoidalLp_iff.mp hφ_wsol).2)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun σ hσ ↦ by simp [hσ]),
      (aestronglyMeasurable_const (b :=
        (memWeightedLp_iff.mp (memWeightedSolenoidalLp_iff.mp hφ_wsol).1).toLp
          (weightedField α (curlBumpVec3 χ)))).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun σ hσ ↦ by simp [hσ])⟩
  · refine ⟨weightedLpNorm D (ENNReal.ofReal q) α (curlBumpVec3 χ), ?_⟩
    rintro r ⟨σ, hσ, rfl⟩
    simp

end Witnesses

end OseenEvolution
