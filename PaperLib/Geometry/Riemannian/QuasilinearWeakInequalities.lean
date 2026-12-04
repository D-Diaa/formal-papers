module

public import PaperLib.Analysis.PDE.Quasilinear.KellerOsserman
public import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential

import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Weak Quasilinear Differential Inequalities and Qualitative Principles on Riemannian Manifolds

General theory of weak $\varphi$-Laplacian differential inequalities, qualitative Liouville and
compact support principles, and Riemannian poles:

* Topological manifold ends `Riemannian.IsManifoldEnd`, vanishing at infinity
  `Riemannian.VanishesAtInftyOn`, subset local Lipschitz regularity
  `Riemannian.IsLocallyLipschitzOn`, and open positivity
  `Riemannian.isOpenPosMeasure_riemannianVolume` of `TauCeti.riemannianVolume`.
* Smooth nonnegative bump test functions `Riemannian.IsSmoothBumpIn` and weak, $C^1$, and
  locally Lipschitz $\varphi$-Laplacian subsolutions, supersolutions, and solutions on open subsets
  of Riemannian manifolds, with restriction, shift invariance, RHS monotonicity, classical-to-weak
  divergence bridges, and exact characterization of constant weak subsolutions.
* Qualitative PDE properties `Riemannian.HasCompactSupportPrinciple`,
  `Riemannian.HasFiniteMaximumPrincipleOn`, `Riemannian.HasStrongLiouvilleProperty`,
  `Riemannian.HasLocLipStrongLiouvilleProperty`, and `Riemannian.HasLiouvilleProperty`.
* Riemannian poles `Riemannian.IsRiemannianPole` and weak radial Laplacian lower bounds
  `Riemannian.HasWeakLaplacianDistLowerBound`.

## Main declarations

* `Riemannian.IsManifoldEnd`, `Riemannian.VanishesAtInftyOn`, `Riemannian.IsLocallyLipschitzOn`
* `Riemannian.isOpenPosMeasure_riemannianVolume`
* `Riemannian.IsSmoothBumpIn`, `Riemannian.IsWeakPhiSubsolutionOn`,
  `Riemannian.IsWeakPhiSupersolutionOn`, `Riemannian.IsWeakPhiSolutionOn`
* `Riemannian.IsC1PhiSubsolutionOn`, `Riemannian.IsC1PhiSupersolutionOn`,
  `Riemannian.IsC1PhiSolutionOn`, `Riemannian.IsLocLipPhiSubsolutionOn`,
  `Riemannian.IsLocLipPhiSupersolutionOn`, `Riemannian.IsLocLipPhiSolutionOn`
* `Riemannian.isWeakPhiSubsolutionOn_of_classical`, `Riemannian.isWeakPhiSubsolutionOn_const_iff`
* `Riemannian.HasCompactSupportPrinciple`, `Riemannian.HasFiniteMaximumPrincipleOn`,
  `Riemannian.HasStrongLiouvilleProperty`, `Riemannian.HasLocLipStrongLiouvilleProperty`,
  `Riemannian.HasLiouvilleProperty`
* `Riemannian.IsRiemannianPole`, `Riemannian.HasWeakLaplacianDistLowerBound`

## Source correspondence

* L. J. Alías, P. Mastrolia, and M. Rigoli, *Maximum Principles and Geometric Applications*,
  Springer Monographs in Mathematics, Springer, Cham, 2016, Chapters 2–4.
* S. Pigola, M. Rigoli, and A. G. Setti, *Maximum Principles on Riemannian Manifolds and
  Applications*, Mem. Amer. Math. Soc. **174** (2005), no. 822.
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace Riemannian

/-! ### 1. Topological Manifold Ends, Subset Local Lipschitz Regularity, and Volume Positivity -/

/-- A subset $\Omega \subseteq M$ is a **manifold end** if it is open and connected, has
non-compact closure, and has compact frontier $\partial \Omega$. -/
def IsManifoldEnd {M : Type*} [TopologicalSpace M] (Ω : Set M) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ ¬ IsCompact (closure Ω) ∧ IsCompact (frontier Ω)

theorem isManifoldEnd_def {M : Type*} [TopologicalSpace M] (Ω : Set M) :
    IsManifoldEnd Ω =
      (IsOpen Ω ∧ IsConnected Ω ∧ ¬ IsCompact (closure Ω) ∧ IsCompact (frontier Ω)) := by
  rfl

@[simp]
theorem isManifoldEnd_iff {M : Type*} [TopologicalSpace M] {Ω : Set M} :
    IsManifoldEnd Ω ↔
      IsOpen Ω ∧ IsConnected Ω ∧ ¬ IsCompact (closure Ω) ∧ IsCompact (frontier Ω) := by
  rfl

/-- Concrete positive and negative witnesses for `IsManifoldEnd` on $\mathbb{R}$: the half-line
$(0, \infty)$ is an end while the bounded open interval $(0, 1)$ is not. -/
theorem isManifoldEnd_Ioi_real_and_not_Ioo :
    IsManifoldEnd (Ioi (0 : ℝ)) ∧ ¬ IsManifoldEnd (Ioo (0 : ℝ) 1) := by
  constructor
  · refine ⟨isOpen_Ioi, isConnected_Ioi, ?_, ?_⟩
    · rw [closure_Ioi]
      intro hcomp
      obtain ⟨R, hR⟩ := hcomp.isBounded.subset_ball (0 : ℝ)
      have hmem : max R 0 + 1 ∈ Ici (0 : ℝ) := by
        change (0 : ℝ) ≤ max R 0 + 1
        linarith [le_max_right R 0]
      have hlt : dist (max R 0 + 1) 0 < R := hR hmem
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [le_max_right R 0])] at hlt
      linarith [le_max_left R 0]
    · rw [frontier_Ioi]
      exact isCompact_singleton
  · intro hend
    apply hend.2.2.1
    rw [closure_Ioo zero_ne_one]
    exact isCompact_Icc

/-- A function $u \colon M \to \mathbb{R}$ **vanishes at infinity along $\Omega$** if $u(x) \to 0$
along the filter $\mathrm{cocompact}(M) \sqcap \mathcal{P}(\Omega)$. -/
def VanishesAtInftyOn {M : Type*} [TopologicalSpace M] (Ω : Set M) (u : M → ℝ) : Prop :=
  Tendsto u (cocompact M ⊓ 𝓟 Ω) (𝓝 0)

theorem vanishesAtInftyOn_def {M : Type*} [TopologicalSpace M] (Ω : Set M) (u : M → ℝ) :
    VanishesAtInftyOn Ω u = Tendsto u (cocompact M ⊓ 𝓟 Ω) (𝓝 0) := by
  rfl

@[simp]
theorem vanishesAtInftyOn_iff {M : Type*} [TopologicalSpace M] {Ω : Set M} {u : M → ℝ} :
    VanishesAtInftyOn Ω u ↔ Tendsto u (cocompact M ⊓ 𝓟 Ω) (𝓝 0) := by
  rfl

/-- Subset local Lipschitz regularity: around each $x \in \Omega$ there is a relative neighborhood
$U \in \mathcal{N}_\Omega(x)$ and $K \ge 0$ such that $u$ is $K$-Lipschitz on $U$. -/
def IsLocallyLipschitzOn {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (Ω : Set X) (u : X → Y) : Prop :=
  ∀ x ∈ Ω, ∃ K : ℝ≥0, ∃ U ∈ 𝓝[Ω] x, LipschitzOnWith K u U

theorem isLocallyLipschitzOn_def {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (Ω : Set X) (u : X → Y) :
    IsLocallyLipschitzOn Ω u = (∀ x ∈ Ω, ∃ K : ℝ≥0, ∃ U ∈ 𝓝[Ω] x, LipschitzOnWith K u U) := by
  rfl

@[simp]
theorem isLocallyLipschitzOn_univ_iff {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {u : X → Y} :
    IsLocallyLipschitzOn univ u ↔ LocallyLipschitz u := by
  simp [IsLocallyLipschitzOn, LocallyLipschitz]

theorem IsLocallyLipschitzOn.continuousOn {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {Ω : Set X} {u : X → Y} (hu : IsLocallyLipschitzOn Ω u) :
    ContinuousOn u Ω := by
  intro x hx
  obtain ⟨K, U, hU, hlip⟩ := hu x hx
  exact (hlip.continuousOn.continuousWithinAt (mem_of_mem_nhdsWithin hx hU)).mono_of_mem_nhdsWithin
    hU

theorem IsLocallyLipschitzOn.mono {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    {Ω Ω' : Set X} {u : X → Y} (hu : IsLocallyLipschitzOn Ω u) (hsub : Ω' ⊆ Ω) :
    IsLocallyLipschitzOn Ω' u := by
  intro x hx
  obtain ⟨K, U, hU, hlip⟩ := hu x (hsub hx)
  exact ⟨K, U, nhdsWithin_mono x hsub hU, hlip⟩

/-- Open positivity of `TauCeti.riemannianVolume`: every nonempty open set of a Lindelöf $C^1$
Riemannian manifold has strictly positive Riemannian volume. -/
theorem isOpenPosMeasure_riemannianVolume
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    Measure.IsOpenPosMeasure (TauCeti.riemannianVolume I M) := by
  refine ⟨fun U hU hne ↦ ?_⟩
  obtain ⟨α, hα⟩ := hne
  set V := U ∩ (chartAt H α).source
  have hV_open : IsOpen V := hU.inter (chartAt H α).open_source
  have hV_sub : V ⊆ (chartAt H α).source := inter_subset_right
  have hV_ne : V.Nonempty := ⟨α, hα, mem_chart_source H α⟩
  have hpos : 0 < TauCeti.chartRiemannianVolume (I := I) α V :=
    TauCeti.chartRiemannianVolume_pos_of_isOpen_subset_source α hV_open hV_sub hV_ne
  rw [← TauCeti.riemannianVolume_apply_of_subset hV_sub] at hpos
  exact ne_of_gt (hpos.trans_le (measure_mono inter_subset_left))

/-! ### 2. Weak $\varphi$-Laplacian Differential Inequalities on Riemannian Manifolds -/

/-- Nonnegative smooth compactly supported test function $\psi \in C^\infty_c(\Omega)$. -/
def IsSmoothBumpIn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (Ω : Set M) (ψ : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω ∧ ∀ x : M, 0 ≤ ψ x

theorem isSmoothBumpIn_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (Ω : Set M) (ψ : M → ℝ) :
    IsSmoothBumpIn I Ω ψ =
      (ContMDiff I 𝓘(ℝ) ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω ∧ ∀ x : M, 0 ≤ ψ x) := by
  rfl

@[simp]
theorem isSmoothBumpIn_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {Ω : Set M} {ψ : M → ℝ} :
    IsSmoothBumpIn I Ω ψ ↔
      ContMDiff I 𝓘(ℝ) ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω ∧ ∀ x : M, 0 ≤ ψ x := by
  rfl

section WeakDefs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

section TopologicalCarrier

variable (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Weak $\varphi$-subsolution of $\Delta_\varphi u \ge b(x) f(u) l(\|\nabla u\|)$ on $\Omega$:
for every nonnegative $\psi \in C^\infty_c(\Omega)$, both integrand terms are integrable against
`TauCeti.riemannianVolume I M` and
$\int_M \psi b f(u) l(\|\nabla u\|) \le -\int_M \langle \Phi_\varphi(\nabla u), \nabla \psi\rangle$.
-/
def IsWeakPhiSubsolutionOn
    (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) (Ω : Set M) (u : M → ℝ) : Prop :=
  ∀ ψ : M → ℝ, IsSmoothBumpIn I Ω ψ →
    Integrable
      (fun x : M ↦ ⟪EllipticPDE.phiFluxVector φ (TauCeti.Manifold.mgradient I u x),
        TauCeti.Manifold.mgradient I ψ x⟫_ℝ)
      (TauCeti.riemannianVolume I M) ∧
    Integrable
      (fun x : M ↦ ψ x * (b x * f (u x) * l ‖TauCeti.Manifold.mgradient I u x‖))
      (TauCeti.riemannianVolume I M) ∧
    ∫ x : M, ψ x * (b x * f (u x) * l ‖TauCeti.Manifold.mgradient I u x‖)
        ∂TauCeti.riemannianVolume I M ≤
      -∫ x : M, ⟪EllipticPDE.phiFluxVector φ (TauCeti.Manifold.mgradient I u x),
          TauCeti.Manifold.mgradient I ψ x⟫_ℝ ∂TauCeti.riemannianVolume I M

theorem isWeakPhiSubsolutionOn_def
    (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) (Ω : Set M) (u : M → ℝ) :
    IsWeakPhiSubsolutionOn I φ b f l Ω u =
      (∀ ψ : M → ℝ, IsSmoothBumpIn I Ω ψ →
        Integrable
          (fun x : M ↦ ⟪EllipticPDE.phiFluxVector φ (TauCeti.Manifold.mgradient I u x),
            TauCeti.Manifold.mgradient I ψ x⟫_ℝ)
          (TauCeti.riemannianVolume I M) ∧
        Integrable
          (fun x : M ↦ ψ x * (b x * f (u x) * l ‖TauCeti.Manifold.mgradient I u x‖))
          (TauCeti.riemannianVolume I M) ∧
        ∫ x : M, ψ x * (b x * f (u x) * l ‖TauCeti.Manifold.mgradient I u x‖)
            ∂TauCeti.riemannianVolume I M ≤
          -∫ x : M, ⟪EllipticPDE.phiFluxVector φ (TauCeti.Manifold.mgradient I u x),
              TauCeti.Manifold.mgradient I ψ x⟫_ℝ ∂TauCeti.riemannianVolume I M) := by
  rfl

/-- Weak $\varphi$-supersolution of $\Delta_\varphi u \le b(x) f(u) l(\|\nabla u\|)$ on $\Omega$:
for every nonnegative $\psi \in C^\infty_c(\Omega)$, both integrand terms are integrable against
`TauCeti.riemannianVolume I M` and
$-\int_M \langle \Phi_\varphi(\nabla u), \nabla \psi\rangle \le \int_M \psi b f(u) l(\|\nabla u\|)$.
-/
def IsWeakPhiSupersolutionOn
    (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) (Ω : Set M) (u : M → ℝ) : Prop :=
  ∀ ψ : M → ℝ, IsSmoothBumpIn I Ω ψ →
    Integrable
      (fun x : M ↦ ⟪EllipticPDE.phiFluxVector φ (TauCeti.Manifold.mgradient I u x),
        TauCeti.Manifold.mgradient I ψ x⟫_ℝ)
      (TauCeti.riemannianVolume I M) ∧
    Integrable
      (fun x : M ↦ ψ x * (b x * f (u x) * l ‖TauCeti.Manifold.mgradient I u x‖))
      (TauCeti.riemannianVolume I M) ∧
    -∫ x : M, ⟪EllipticPDE.phiFluxVector φ (TauCeti.Manifold.mgradient I u x),
        TauCeti.Manifold.mgradient I ψ x⟫_ℝ ∂TauCeti.riemannianVolume I M ≤
      ∫ x : M, ψ x * (b x * f (u x) * l ‖TauCeti.Manifold.mgradient I u x‖)
        ∂TauCeti.riemannianVolume I M

theorem isWeakPhiSupersolutionOn_def
    (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) (Ω : Set M) (u : M → ℝ) :
    IsWeakPhiSupersolutionOn I φ b f l Ω u =
      (∀ ψ : M → ℝ, IsSmoothBumpIn I Ω ψ →
        Integrable
          (fun x : M ↦ ⟪EllipticPDE.phiFluxVector φ (TauCeti.Manifold.mgradient I u x),
            TauCeti.Manifold.mgradient I ψ x⟫_ℝ)
          (TauCeti.riemannianVolume I M) ∧
        Integrable
          (fun x : M ↦ ψ x * (b x * f (u x) * l ‖TauCeti.Manifold.mgradient I u x‖))
          (TauCeti.riemannianVolume I M) ∧
        -∫ x : M, ⟪EllipticPDE.phiFluxVector φ (TauCeti.Manifold.mgradient I u x),
            TauCeti.Manifold.mgradient I ψ x⟫_ℝ ∂TauCeti.riemannianVolume I M ≤
          ∫ x : M, ψ x * (b x * f (u x) * l ‖TauCeti.Manifold.mgradient I u x‖)
            ∂TauCeti.riemannianVolume I M) := by
  rfl

/-- Weak $\varphi$-solution of $\Delta_\varphi u = b(x) f(u) l(\|\nabla u\|)$ on $\Omega$. -/
def IsWeakPhiSolutionOn
    (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) (Ω : Set M) (u : M → ℝ) : Prop :=
  IsWeakPhiSubsolutionOn I φ b f l Ω u ∧ IsWeakPhiSupersolutionOn I φ b f l Ω u

theorem isWeakPhiSolutionOn_def
    (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) (Ω : Set M) (u : M → ℝ) :
    IsWeakPhiSolutionOn I φ b f l Ω u =
      (IsWeakPhiSubsolutionOn I φ b f l Ω u ∧ IsWeakPhiSupersolutionOn I φ b f l Ω u) := by
  rfl

/-- $C^1$ weak $\varphi$-subsolution on $\Omega$. -/
def IsC1PhiSubsolutionOn
    (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) (Ω : Set M) (u : M → ℝ) : Prop :=
  ContMDiffOn I 𝓘(ℝ) 1 u Ω ∧ IsWeakPhiSubsolutionOn I φ b f l Ω u

theorem isC1PhiSubsolutionOn_def
    (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) (Ω : Set M) (u : M → ℝ) :
    IsC1PhiSubsolutionOn I φ b f l Ω u =
      (ContMDiffOn I 𝓘(ℝ) 1 u Ω ∧ IsWeakPhiSubsolutionOn I φ b f l Ω u) := by
  rfl

/-- $C^1$ weak $\varphi$-supersolution on $\Omega$. -/
def IsC1PhiSupersolutionOn
    (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) (Ω : Set M) (u : M → ℝ) : Prop :=
  ContMDiffOn I 𝓘(ℝ) 1 u Ω ∧ IsWeakPhiSupersolutionOn I φ b f l Ω u

theorem isC1PhiSupersolutionOn_def
    (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) (Ω : Set M) (u : M → ℝ) :
    IsC1PhiSupersolutionOn I φ b f l Ω u =
      (ContMDiffOn I 𝓘(ℝ) 1 u Ω ∧ IsWeakPhiSupersolutionOn I φ b f l Ω u) := by
  rfl

/-- $C^1$ weak $\varphi$-solution on $\Omega$. -/
def IsC1PhiSolutionOn
    (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) (Ω : Set M) (u : M → ℝ) : Prop :=
  ContMDiffOn I 𝓘(ℝ) 1 u Ω ∧ IsWeakPhiSolutionOn I φ b f l Ω u

theorem isC1PhiSolutionOn_def
    (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) (Ω : Set M) (u : M → ℝ) :
    IsC1PhiSolutionOn I φ b f l Ω u =
      (ContMDiffOn I 𝓘(ℝ) 1 u Ω ∧ IsWeakPhiSolutionOn I φ b f l Ω u) := by
  rfl

end TopologicalCarrier

@[simp]
theorem isWeakPhiSolutionOn_iff
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {φ : ℝ → ℝ} {b : M → ℝ} {f l : ℝ → ℝ} {Ω : Set M} {u : M → ℝ} :
    IsWeakPhiSolutionOn I φ b f l Ω u ↔
      IsWeakPhiSubsolutionOn I φ b f l Ω u ∧ IsWeakPhiSupersolutionOn I φ b f l Ω u := by
  rfl

@[simp]
theorem isC1PhiSubsolutionOn_iff
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {φ : ℝ → ℝ} {b : M → ℝ} {f l : ℝ → ℝ} {Ω : Set M} {u : M → ℝ} :
    IsC1PhiSubsolutionOn I φ b f l Ω u ↔
      ContMDiffOn I 𝓘(ℝ) 1 u Ω ∧ IsWeakPhiSubsolutionOn I φ b f l Ω u := by
  rfl

@[simp]
theorem isC1PhiSupersolutionOn_iff
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {φ : ℝ → ℝ} {b : M → ℝ} {f l : ℝ → ℝ} {Ω : Set M} {u : M → ℝ} :
    IsC1PhiSupersolutionOn I φ b f l Ω u ↔
      ContMDiffOn I 𝓘(ℝ) 1 u Ω ∧ IsWeakPhiSupersolutionOn I φ b f l Ω u := by
  rfl

@[simp]
theorem isC1PhiSolutionOn_iff
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {φ : ℝ → ℝ} {b : M → ℝ} {f l : ℝ → ℝ} {Ω : Set M} {u : M → ℝ} :
    IsC1PhiSolutionOn I φ b f l Ω u ↔
      ContMDiffOn I 𝓘(ℝ) 1 u Ω ∧ IsWeakPhiSolutionOn I φ b f l Ω u := by
  rfl

section EMetricCarrier

variable (I : ModelWithCorners ℝ E H)
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Locally Lipschitz weak $\varphi$-subsolution on $\Omega$. -/
def IsLocLipPhiSubsolutionOn
    (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) (Ω : Set M) (u : M → ℝ) : Prop :=
  IsLocallyLipschitzOn Ω u ∧ IsWeakPhiSubsolutionOn I φ b f l Ω u

theorem isLocLipPhiSubsolutionOn_def
    (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) (Ω : Set M) (u : M → ℝ) :
    IsLocLipPhiSubsolutionOn I φ b f l Ω u =
      (IsLocallyLipschitzOn Ω u ∧ IsWeakPhiSubsolutionOn I φ b f l Ω u) := by
  rfl

/-- Locally Lipschitz weak $\varphi$-supersolution on $\Omega$. -/
def IsLocLipPhiSupersolutionOn
    (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) (Ω : Set M) (u : M → ℝ) : Prop :=
  IsLocallyLipschitzOn Ω u ∧ IsWeakPhiSupersolutionOn I φ b f l Ω u

theorem isLocLipPhiSupersolutionOn_def
    (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) (Ω : Set M) (u : M → ℝ) :
    IsLocLipPhiSupersolutionOn I φ b f l Ω u =
      (IsLocallyLipschitzOn Ω u ∧ IsWeakPhiSupersolutionOn I φ b f l Ω u) := by
  rfl

/-- Locally Lipschitz weak $\varphi$-solution on $\Omega$. -/
def IsLocLipPhiSolutionOn
    (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) (Ω : Set M) (u : M → ℝ) : Prop :=
  IsLocallyLipschitzOn Ω u ∧ IsWeakPhiSolutionOn I φ b f l Ω u

theorem isLocLipPhiSolutionOn_def
    (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) (Ω : Set M) (u : M → ℝ) :
    IsLocLipPhiSolutionOn I φ b f l Ω u =
      (IsLocallyLipschitzOn Ω u ∧ IsWeakPhiSolutionOn I φ b f l Ω u) := by
  rfl

end EMetricCarrier

@[simp]
theorem isLocLipPhiSubsolutionOn_iff
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {φ : ℝ → ℝ} {b : M → ℝ} {f l : ℝ → ℝ} {Ω : Set M} {u : M → ℝ} :
    IsLocLipPhiSubsolutionOn I φ b f l Ω u ↔
      IsLocallyLipschitzOn Ω u ∧ IsWeakPhiSubsolutionOn I φ b f l Ω u := by
  rfl

@[simp]
theorem isLocLipPhiSupersolutionOn_iff
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {φ : ℝ → ℝ} {b : M → ℝ} {f l : ℝ → ℝ} {Ω : Set M} {u : M → ℝ} :
    IsLocLipPhiSupersolutionOn I φ b f l Ω u ↔
      IsLocallyLipschitzOn Ω u ∧ IsWeakPhiSupersolutionOn I φ b f l Ω u := by
  rfl

@[simp]
theorem isLocLipPhiSolutionOn_iff
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {φ : ℝ → ℝ} {b : M → ℝ} {f l : ℝ → ℝ} {Ω : Set M} {u : M → ℝ} :
    IsLocLipPhiSolutionOn I φ b f l Ω u ↔
      IsLocallyLipschitzOn Ω u ∧ IsWeakPhiSolutionOn I φ b f l Ω u := by
  rfl

/-- Unconditional translation invariance of `TauCeti.Manifold.mgradient`: subtracting a real
constant preserves the Riemannian gradient at every point (including non-differentiability points).
-/
theorem mgradient_sub_const {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (u : M → ℝ) (c : ℝ) (x : M) :
    TauCeti.Manifold.mgradient I (fun z : M ↦ u z - c) x = TauCeti.Manifold.mgradient I u x := by
  apply ext_inner_right ℝ
  intro v
  rw [TauCeti.Manifold.inner_mgradient, TauCeti.Manifold.inner_mgradient]
  by_cases hu : MDifferentiableAt I 𝓘(ℝ) u x
  · have hsub : (fun z : M ↦ u z - c) = u - fun _ : M ↦ c := rfl
    rw [hsub, mvfderiv_sub hu mdifferentiableAt_const, mvfderiv_const, sub_apply, zero_apply,
      sub_zero]
  · have hnot : ¬ MDifferentiableAt I 𝓘(ℝ) (fun z : M ↦ u z - c) x := by
      intro hdiff
      apply hu
      have hadd := hdiff.add (mdifferentiableAt_const (I := I) (c := c))
      convert hadd using 1
      ext z
      exact (sub_add_cancel (u z) c).symm
    rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
      mfderiv_zero_of_not_mdifferentiableAt hu, mfderiv_zero_of_not_mdifferentiableAt hnot]
    simp only [zero_apply]
    rfl

/-- Subset monotonicity of `IsWeakPhiSubsolutionOn`. -/
theorem IsWeakPhiSubsolutionOn.mono {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {φ : ℝ → ℝ} {b : M → ℝ} {f l : ℝ → ℝ} {Ω Ω' : Set M} {u : M → ℝ}
    (hu : IsWeakPhiSubsolutionOn I φ b f l Ω u) (hsub : Ω' ⊆ Ω) :
    IsWeakPhiSubsolutionOn I φ b f l Ω' u :=
  fun ψ hψ ↦ hu ψ ⟨hψ.1, hψ.2.1, hψ.2.2.1.trans hsub, hψ.2.2.2⟩

/-- Subset monotonicity of `IsWeakPhiSupersolutionOn`. -/
theorem IsWeakPhiSupersolutionOn.mono {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {φ : ℝ → ℝ} {b : M → ℝ} {f l : ℝ → ℝ} {Ω Ω' : Set M} {u : M → ℝ}
    (hu : IsWeakPhiSupersolutionOn I φ b f l Ω u) (hsub : Ω' ⊆ Ω) :
    IsWeakPhiSupersolutionOn I φ b f l Ω' u :=
  fun ψ hψ ↦ hu ψ ⟨hψ.1, hψ.2.1, hψ.2.2.1.trans hsub, hψ.2.2.2⟩

/-- Lower constant reaction comparison on a Hausdorff smooth manifold: if $u$ solves
$\Delta_\varphi u \ge b(x) f(u) l(\|\nabla u\|)$ weakly on an open set $\Omega$ where
$0 < f(u(x))$ and $K \le f(u(x))$ (with $b \ge 0$, $l \ge 0$ on $[0, \infty)$, and continuous
$f(u)$ on $\Omega$), then $u$ solves $\Delta_\varphi u \ge K b(x) l(\|\nabla u\|)$ weakly on
$\Omega$. -/
theorem IsWeakPhiSubsolutionOn.of_const_le_reaction {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {φ : ℝ → ℝ} {b : M → ℝ} {f l : ℝ → ℝ} {Ω : Set M} {u : M → ℝ} {K : ℝ}
    (hu : IsWeakPhiSubsolutionOn I φ b f l Ω u)
    (hΩ : IsOpen Ω) (hf_cont : ContinuousOn (fun x : M ↦ f (u x)) Ω)
    (hb_nn : ∀ x ∈ Ω, 0 ≤ b x) (hl_nn : ∀ t ≥ 0, 0 ≤ l t)
    (hf_pos : ∀ x ∈ Ω, 0 < f (u x)) (hK : ∀ x ∈ Ω, K ≤ f (u x)) :
    IsWeakPhiSubsolutionOn I φ b (fun _ ↦ K) l Ω u := by
  intro ψ hψ
  obtain ⟨hint_flux, hint_rhs, hineq⟩ := hu ψ hψ
  obtain ⟨σ, hσ_smooth, hσ_one, hσ_comp, hσ_supp, _⟩ :=
    hψ.2.1.exists_contMDiff_one_nhds_tsupport_subset I hΩ hψ.2.2.1
  let q : M → ℝ := Ω.indicator (fun z ↦ σ z * (K / f (u z)))
  have hq_cont : Continuous q := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Ω
    · have hc_on : ContinuousOn (fun z : M ↦ σ z * (K / f (u z))) Ω :=
        hσ_smooth.continuous.continuousOn.mul
          (continuousOn_const.div hf_cont fun z hz ↦ ne_of_gt (hf_pos z hz))
      refine ((hc_on x hx).continuousAt (hΩ.mem_nhds hx)).congr ?_
      filter_upwards [hΩ.mem_nhds hx] with z hz
      simp [q, Set.indicator_of_mem hz]
    · have hzero : σ =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun hmem ↦ hx (hσ_supp hmem)
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hzero] with z (hz : σ z = 0)
      by_cases hzΩ : z ∈ Ω
      · simp [q, Set.indicator_of_mem hzΩ, hz]
      · simp [q, Set.indicator_of_notMem hzΩ]
  have hq_comp : HasCompactSupport q := by
    refine hσ_comp.of_isClosed_subset (isClosed_tsupport q) (closure_mono fun x hx_q ↦ ?_)
    intro hσ0
    apply hx_q
    by_cases hxΩ : x ∈ Ω
    · simp [q, Set.indicator_of_mem hxΩ, hσ0]
    · simp [q, Set.indicator_of_notMem hxΩ]
  obtain ⟨C, hC⟩ := hq_comp.exists_bound_of_continuous hq_cont
  have hpt_eq : (fun x : M ↦ ψ x * (b x * K * l ‖TauCeti.Manifold.mgradient I u x‖)) =
      fun x : M ↦ q x * (ψ x * (b x * f (u x) * l ‖TauCeti.Manifold.mgradient I u x‖)) := by
    ext x
    by_cases hψ0 : ψ x = 0
    · simp [hψ0]
    · have hxΩ : x ∈ Ω := hψ.2.2.1 (subset_tsupport ψ hψ0)
      have hσ1 : σ x = 1 := hσ_one.self_of_nhdsSet x (subset_tsupport ψ hψ0)
      have hfu_ne : f (u x) ≠ 0 := ne_of_gt (hf_pos x hxΩ)
      have hq_val : q x = K / f (u x) := by
        simp [q, Set.indicator_of_mem hxΩ, hσ1]
      rw [hq_val]
      field_simp [hfu_ne]
  have hint_K : Integrable
      (fun x : M ↦ ψ x * (b x * K * l ‖TauCeti.Manifold.mgradient I u x‖))
      (TauCeti.riemannianVolume I M) := by
    rw [hpt_eq]
    exact hint_rhs.bdd_mul hq_cont.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  refine ⟨hint_flux, hint_K, ?_⟩
  refine le_trans (integral_mono hint_K hint_rhs fun x ↦ ?_) hineq
  by_cases hψ0 : ψ x = 0
  · simp [hψ0]
  · have hxΩ : x ∈ Ω := hψ.2.2.1 (subset_tsupport ψ hψ0)
    have hnonneg : 0 ≤ ψ x * b x * l ‖TauCeti.Manifold.mgradient I u x‖ :=
      mul_nonneg (mul_nonneg (hψ.2.2.2 x) (hb_nn x hxΩ)) (hl_nn _ (norm_nonneg _))
    have h1 := mul_le_mul_of_nonneg_left (hK x hxΩ) hnonneg
    dsimp only
    linarith [show ψ x * b x * l ‖TauCeti.Manifold.mgradient I u x‖ * K =
        ψ x * (b x * K * l ‖TauCeti.Manifold.mgradient I u x‖) by ring,
      show ψ x * b x * l ‖TauCeti.Manifold.mgradient I u x‖ * f (u x) =
        ψ x * (b x * f (u x) * l ‖TauCeti.Manifold.mgradient I u x‖) by ring]

/-- Shifted upper constant reaction comparison: if $u$ solves
$\Delta_\varphi u \ge K b(x) l(\|\nabla u\|)$ weakly on an open set $\Omega$ with $K > 0$,
$b \ge 0$, $l \ge 0$ on $[0, \infty)$, and $f(u(x) - \eta) \le K$ on $\Omega$ (with $f(u - \eta)$
continuous on $\Omega$), then $u - \eta$ solves
$\Delta_\varphi(u - \eta) \ge b(x) f(u - \eta) l(\|\nabla(u - \eta)\|)$ weakly on $\Omega$. -/
theorem IsWeakPhiSubsolutionOn.sub_const_of_reaction_le {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {φ : ℝ → ℝ} {b : M → ℝ} {f l : ℝ → ℝ} {Ω : Set M} {u : M → ℝ} {K η : ℝ}
    (hu : IsWeakPhiSubsolutionOn I φ b (fun _ ↦ K) l Ω u)
    (hΩ : IsOpen Ω) (hK_pos : 0 < K)
    (hf_cont : ContinuousOn (fun x : M ↦ f (u x - η)) Ω)
    (hb_nn : ∀ x ∈ Ω, 0 ≤ b x) (hl_nn : ∀ t ≥ 0, 0 ≤ l t)
    (hf_le : ∀ x ∈ Ω, f (u x - η) ≤ K) :
    IsWeakPhiSubsolutionOn I φ b f l Ω (fun x : M ↦ u x - η) := by
  intro ψ hψ
  obtain ⟨hint_flux, hint_K, hineq⟩ := hu ψ hψ
  have hgrad_eq : (fun x : M ↦ TauCeti.Manifold.mgradient I (fun z : M ↦ u z - η) x) =
      fun x : M ↦ TauCeti.Manifold.mgradient I u x := by
    funext x
    exact mgradient_sub_const u η x
  simp only [hgrad_eq]
  obtain ⟨σ, hσ_smooth, hσ_one, hσ_comp, hσ_supp, _⟩ :=
    hψ.2.1.exists_contMDiff_one_nhds_tsupport_subset I hΩ hψ.2.2.1
  let q : M → ℝ := Ω.indicator (fun z ↦ σ z * (f (u z - η) / K))
  have hq_cont : Continuous q := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Ω
    · have hc_on : ContinuousOn (fun z : M ↦ σ z * (f (u z - η) / K)) Ω :=
        hσ_smooth.continuous.continuousOn.mul (hf_cont.div_const K)
      refine ((hc_on x hx).continuousAt (hΩ.mem_nhds hx)).congr ?_
      filter_upwards [hΩ.mem_nhds hx] with z hz
      simp [q, Set.indicator_of_mem hz]
    · have hzero : σ =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun hmem ↦ hx (hσ_supp hmem)
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hzero] with z (hz : σ z = 0)
      by_cases hzΩ : z ∈ Ω
      · simp [q, Set.indicator_of_mem hzΩ, hz]
      · simp [q, Set.indicator_of_notMem hzΩ]
  have hq_comp : HasCompactSupport q := by
    refine hσ_comp.of_isClosed_subset (isClosed_tsupport q) (closure_mono fun x hx_q ↦ ?_)
    intro hσ0
    apply hx_q
    by_cases hxΩ : x ∈ Ω
    · simp [q, Set.indicator_of_mem hxΩ, hσ0]
    · simp [q, Set.indicator_of_notMem hxΩ]
  obtain ⟨C, hC⟩ := hq_comp.exists_bound_of_continuous hq_cont
  have hpt_eq : (fun x : M ↦ ψ x * (b x * f (u x - η) * l ‖TauCeti.Manifold.mgradient I u x‖)) =
      fun x : M ↦ q x * (ψ x * (b x * K * l ‖TauCeti.Manifold.mgradient I u x‖)) := by
    ext x
    by_cases hψ0 : ψ x = 0
    · simp [hψ0]
    · have hxΩ : x ∈ Ω := hψ.2.2.1 (subset_tsupport ψ hψ0)
      have hσ1 : σ x = 1 := hσ_one.self_of_nhdsSet x (subset_tsupport ψ hψ0)
      have hq_val : q x = f (u x - η) / K := by
        simp [q, Set.indicator_of_mem hxΩ, hσ1]
      rw [hq_val]
      field_simp [ne_of_gt hK_pos]
  have hint_f : Integrable
      (fun x : M ↦ ψ x * (b x * f (u x - η) * l ‖TauCeti.Manifold.mgradient I u x‖))
      (TauCeti.riemannianVolume I M) := by
    rw [hpt_eq]
    exact hint_K.bdd_mul hq_cont.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  refine ⟨hint_flux, hint_f, ?_⟩
  refine le_trans (integral_mono hint_f hint_K fun x ↦ ?_) hineq
  by_cases hψ0 : ψ x = 0
  · simp [hψ0]
  · have hxΩ : x ∈ Ω := hψ.2.2.1 (subset_tsupport ψ hψ0)
    have hnonneg : 0 ≤ ψ x * b x * l ‖TauCeti.Manifold.mgradient I u x‖ :=
      mul_nonneg (mul_nonneg (hψ.2.2.2 x) (hb_nn x hxΩ)) (hl_nn _ (norm_nonneg _))
    have h1 := mul_le_mul_of_nonneg_left (hf_le x hxΩ) hnonneg
    dsimp only
    linarith [show ψ x * b x * l ‖TauCeti.Manifold.mgradient I u x‖ * f (u x - η) =
        ψ x * (b x * f (u x - η) * l ‖TauCeti.Manifold.mgradient I u x‖) by ring,
      show ψ x * b x * l ‖TauCeti.Manifold.mgradient I u x‖ * K =
        ψ x * (b x * K * l ‖TauCeti.Manifold.mgradient I u x‖) by ring]

/-- Classical-to-weak subsolution bridge on a boundaryless $\sigma$-compact Riemannian manifold:
if the vector flux $X(x) = \Phi_\varphi(\nabla u(x))$ is $C^1$ and satisfies
$\mathrm{div}(X) \ge b(x) f(u(x)) l(\|\nabla u(x)\|)$ pointwise on $\Omega$, then $u$ is a weak
$\varphi$-subsolution on $\Omega$. -/
theorem isWeakPhiSubsolutionOn_of_classical
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {φ : ℝ → ℝ} {b : M → ℝ} (hb : Continuous b)
    {f l : ℝ → ℝ} (hf : Continuous f) (hl : ContinuousOn l (Ici 0))
    {Ω : Set M} {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hX : ContMDiff I I.tangent 1
      (T% (fun x : M ↦ EllipticPDE.phiFluxVector φ (TauCeti.Manifold.mgradient I u x))))
    (hdiv : ∀ x ∈ Ω,
      b x * f (u x) * l ‖TauCeti.Manifold.mgradient I u x‖ ≤
        TauCeti.Manifold.divergence I
          (fun z : M ↦ EllipticPDE.phiFluxVector φ (TauCeti.Manifold.mgradient I u z)) x) :
    IsWeakPhiSubsolutionOn I φ b f l Ω u := by
  set X : (x : M) → TangentSpace I x :=
    fun x ↦ EllipticPDE.phiFluxVector φ (TauCeti.Manifold.mgradient I u x)
  have hnorm_grad_cont : Continuous (fun x : M ↦ ‖TauCeti.Manifold.mgradient I u x‖) :=
    TauCeti.Manifold.continuous_norm_mgradient hu
  intro ψ hψ
  have hψ1 : ContMDiff I 𝓘(ℝ) 1 ψ := hψ.1.of_le (by simp)
  have hdiv_cont : Continuous (TauCeti.Manifold.divergence I X) :=
    (TauCeti.Manifold.contMDiff_divergence (n := 0) (m := 2) (k := 1)
      (by norm_num) (by norm_num) (by simpa using hX)).continuous
  have hint_div : Integrable (fun x : M ↦ ψ x * TauCeti.Manifold.divergence I X x)
      (TauCeti.riemannianVolume I M) :=
    (hψ1.continuous.mul hdiv_cont).integrable_of_hasCompactSupport hψ.2.1.mul_right
  have hmvf : (fun x : M ↦ mvfderiv I ψ x (X x)) =
      fun x : M ↦ ⟪X x, TauCeti.Manifold.mgradient I ψ x⟫_ℝ := by
    ext x
    rw [← TauCeti.Manifold.inner_mgradient, real_inner_comm]
  have hint_flux : Integrable (fun x : M ↦ ⟪X x, TauCeti.Manifold.mgradient I ψ x⟫_ℝ)
      (TauCeti.riemannianVolume I M) := by
    rw [← hmvf]
    have hψX : ContMDiff I I.tangent 1 (T% (fun x : M ↦ ψ x • X x)) := hψ1.smul_section hX
    have hψXc : HasCompactSupport (β := E) (fun x : M ↦ ψ x • X x) :=
      hψ.2.1.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _)
    have hpt (x : M) : TauCeti.Manifold.divergence I (fun z : M ↦ ψ z • X z) x =
        ψ x * TauCeti.Manifold.divergence I X x + mvfderiv I ψ x (X x) :=
      TauCeti.Manifold.divergence_smul_function I ψ X x ((hψ1 x).mdifferentiableAt one_ne_zero)
        ((hX x).mdifferentiableAt one_ne_zero)
    exact ((TauCeti.Manifold.integrable_divergence hψX hψXc).sub hint_div).congr
      (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply, hpt]; ring)
  have hrhs_cont : Continuous
      (fun x : M ↦ ψ x * (b x * f (u x) * l ‖TauCeti.Manifold.mgradient I u x‖)) :=
    hψ1.continuous.mul
      ((hb.mul (hf.comp hu.continuous)).mul
        (hl.comp_continuous hnorm_grad_cont fun x ↦ norm_nonneg _))
  have hint_rhs : Integrable
      (fun x : M ↦ ψ x * (b x * f (u x) * l ‖TauCeti.Manifold.mgradient I u x‖))
      (TauCeti.riemannianVolume I M) :=
    hrhs_cont.integrable_of_hasCompactSupport hψ.2.1.mul_right
  refine ⟨hint_flux, hint_rhs, ?_⟩
  have hibp := TauCeti.Manifold.integral_mul_divergence hψ1 hψ.2.1 hX
  rw [hmvf] at hibp
  rw [← hibp]
  refine integral_mono hint_rhs hint_div fun x ↦ ?_
  by_cases hψ0 : ψ x = 0
  · simp [hψ0]
  · have hxΩ : x ∈ Ω := hψ.2.2.1 (subset_tsupport ψ hψ0)
    exact mul_le_mul_of_nonneg_left (hdiv x hxΩ) (hψ.2.2.2 x)

/-- Exact characterization of constant weak $\varphi$-subsolutions: on any nonempty open subset
$\Omega$ of a Hausdorff smooth Riemannian manifold with continuous $b > 0$ on $\Omega$ and
$l(0) \ge 0$, the constant function $u \equiv c$ is a weak $\varphi$-subsolution on $\Omega$ if
and only if $l(0) = 0$ or $f(c) \le 0$. -/
theorem isWeakPhiSubsolutionOn_const_iff
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {φ : ℝ → ℝ} {b : M → ℝ} (hb_cont : Continuous b)
    {f l : ℝ → ℝ} (hl0 : 0 ≤ l 0)
    {Ω : Set M} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hb_pos : ∀ x ∈ Ω, 0 < b x)
    (c : ℝ) :
    IsWeakPhiSubsolutionOn I φ b f l Ω (fun _ : M ↦ c) ↔ l 0 = 0 ∨ f c ≤ 0 := by
  constructor
  · intro hsub
    by_cases hl_zero : l 0 = 0
    · exact Or.inl hl_zero
    · right
      have hl_pos : 0 < l 0 := lt_of_le_of_ne hl0 (Ne.symm hl_zero)
      obtain ⟨x₀, hx₀⟩ := hΩ_ne
      obtain ⟨σ, hσ_smooth, hσ_one, hσ_comp, hσ_supp, hσ_icc⟩ :=
        isCompact_singleton.exists_contMDiff_one_nhds_tsupport_subset I hΩ_open
          (singleton_subset_iff.mpr hx₀)
      have hbump : IsSmoothBumpIn I Ω σ :=
        ⟨hσ_smooth, hσ_comp, hσ_supp, fun x ↦ (hσ_icc x).1⟩
      obtain ⟨_, _, hineq⟩ := hsub σ hbump
      simp only [TauCeti.Manifold.mgradient_const, Pi.zero_apply, norm_zero,
        EllipticPDE.phiFluxVector_zero, inner_zero_left, integral_zero, neg_zero] at hineq
      have hfactor : (fun x : M ↦ σ x * (b x * f c * l 0)) =
          fun x : M ↦ (f c * l 0) * (σ x * b x) := by
        ext x
        ring
      rw [hfactor, integral_const_mul] at hineq
      have hσ_nhds : ∀ᶠ x in 𝓝 x₀, σ x = 1 := by
        rwa [nhdsSet_singleton] at hσ_one
      have hb_nhds : ∀ᶠ x in 𝓝 x₀, b x₀ / 2 < b x :=
        hb_cont.continuousAt.eventually (lt_mem_nhds (half_lt_self (hb_pos x₀ hx₀)))
      obtain ⟨U_fin, hU_fin_mem, hU_fin⟩ :=
        (TauCeti.riemannianVolume I M).finiteAt_nhds x₀
      obtain ⟨W, hW_sub, hW_open, hx₀W⟩ :=
        _root_.mem_nhds_iff.mp ((hσ_nhds.and hb_nhds).and hU_fin_mem)
      have hW_vol_pos : 0 < TauCeti.riemannianVolume I M W := by
        have := isOpenPosMeasure_riemannianVolume I M
        exact hW_open.measure_pos (TauCeti.riemannianVolume I M) ⟨x₀, hx₀W⟩
      have hW_vol_lt : TauCeti.riemannianVolume I M W < ⊤ :=
        (measure_mono (fun x hx ↦ (hW_sub hx).2)).trans_lt hU_fin
      have hint_σb : Integrable (fun x : M ↦ σ x * b x) (TauCeti.riemannianVolume I M) :=
        (hσ_smooth.continuous.mul hb_cont).integrable_of_hasCompactSupport hσ_comp.mul_right
      have hσb_nn : ∀ x : M, 0 ≤ σ x * b x := by
        intro x
        by_cases hσ0 : σ x = 0
        · simp [hσ0]
        · exact mul_nonneg (hσ_icc x).1 (le_of_lt (hb_pos x (hσ_supp (subset_tsupport σ hσ0))))
      have hint_pos : 0 < ∫ x : M, σ x * b x ∂TauCeti.riemannianVolume I M := by
        have h1 : ∫ _ in W, (b x₀ / 2) ∂TauCeti.riemannianVolume I M ≤
            ∫ x in W, σ x * b x ∂TauCeti.riemannianVolume I M := by
          refine setIntegral_mono_on (integrableOn_const hW_vol_lt.ne) hint_σb.integrableOn
            hW_open.measurableSet fun x hx ↦ ?_
          obtain ⟨⟨hσx, hbx⟩, _⟩ := hW_sub hx
          rw [hσx, one_mul]
          exact le_of_lt hbx
        have h2 : ∫ x in W, σ x * b x ∂TauCeti.riemannianVolume I M ≤
            ∫ x : M, σ x * b x ∂TauCeti.riemannianVolume I M :=
          setIntegral_le_integral hint_σb (Filter.Eventually.of_forall hσb_nn)
        rw [setIntegral_const, smul_eq_mul, Measure.real_def] at h1
        have htoReal_pos : 0 < (TauCeti.riemannianVolume I M W).toReal :=
          ENNReal.toReal_pos hW_vol_pos.ne' hW_vol_lt.ne
        have hmul_pos : 0 < (TauCeti.riemannianVolume I M W).toReal * (b x₀ / 2) :=
          mul_pos htoReal_pos (half_pos (hb_pos x₀ hx₀))
        linarith
      have hfl_nonpos : f c * l 0 ≤ 0 := nonpos_of_mul_nonpos_left hineq hint_pos
      exact nonpos_of_mul_nonpos_left hfl_nonpos hl_pos
  · intro hcond ψ hψ
    simp only [TauCeti.Manifold.mgradient_const, Pi.zero_apply, norm_zero,
      EllipticPDE.phiFluxVector_zero, inner_zero_left]
    have hint_rhs : Integrable (fun x : M ↦ ψ x * (b x * f c * l 0))
        (TauCeti.riemannianVolume I M) :=
      (hψ.1.continuous.mul (hb_cont.mul continuous_const |>.mul continuous_const))
        |>.integrable_of_hasCompactSupport hψ.2.1.mul_right
    refine ⟨integrable_zero _ _ _, hint_rhs, ?_⟩
    rw [integral_zero, neg_zero]
    refine integral_nonpos fun x ↦ ?_
    change ψ x * (b x * f c * l 0) ≤ 0
    by_cases hψ0 : ψ x = 0
    · simp [hψ0]
    · have hxΩ : x ∈ Ω := hψ.2.2.1 (subset_tsupport ψ hψ0)
      rcases hcond with hl_zero | hfc
      · simp [hl_zero]
      · have h1 : 0 ≤ ψ x * b x * l 0 :=
          mul_nonneg (mul_nonneg (hψ.2.2.2 x) (le_of_lt (hb_pos x hxΩ))) hl0
        have h2 := mul_nonpos_of_nonneg_of_nonpos h1 hfc
        linarith [show ψ x * b x * l 0 * f c = ψ x * (b x * f c * l 0) by ring]

end WeakDefs

/-! ### 3. Qualitative Principles: `(CSP)`, `(FMP)`, `(SL)`, and `(L)` -/

section QualitativePrinciples

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

section TopPrinciples

variable (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The **compact support principle** $(\mathrm{CSP})$ for
$\Delta_\varphi u \ge b(x) f(u) l(\|\nabla u\|)$: every nonnegative $C^1$ weak subsolution on a
manifold end $\Omega$ that vanishes at infinity along $\Omega$ vanishes outside some compact
subset of $M$. -/
def HasCompactSupportPrinciple (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) : Prop :=
  ∀ (Ω : Set M) (u : M → ℝ),
    IsManifoldEnd Ω →
    IsC1PhiSubsolutionOn I φ b f l Ω u →
    (∀ x ∈ Ω, 0 ≤ u x) →
    VanishesAtInftyOn Ω u →
    ∃ K : Set M, IsCompact K ∧ ∀ x ∈ Ω \ K, u x = 0

theorem hasCompactSupportPrinciple_def (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) :
    HasCompactSupportPrinciple I φ b f l =
      (∀ (Ω : Set M) (u : M → ℝ),
        IsManifoldEnd Ω →
        IsC1PhiSubsolutionOn I φ b f l Ω u →
        (∀ x ∈ Ω, 0 ≤ u x) →
        VanishesAtInftyOn Ω u →
        ∃ K : Set M, IsCompact K ∧ ∀ x ∈ Ω \ K, u x = 0) := by
  rfl

/-- The **finite maximum principle** $(\mathrm{FMP})$ on $\Omega \subseteq M$ for
$\Delta_\varphi u \le b(x) f(u) l(\|\nabla u\|)$: every nonnegative $C^1$ weak supersolution on
$\Omega$ attaining $0$ at a point of $\Omega$ vanishes identically on $\Omega$. -/
def HasFiniteMaximumPrincipleOn (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) (Ω : Set M) : Prop :=
  ∀ u : M → ℝ,
    IsC1PhiSupersolutionOn I φ b f l Ω u →
    (∀ x ∈ Ω, 0 ≤ u x) →
    (∃ x₀ ∈ Ω, u x₀ = 0) →
    ∀ x ∈ Ω, u x = 0

theorem hasFiniteMaximumPrincipleOn_def (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) (Ω : Set M) :
    HasFiniteMaximumPrincipleOn I φ b f l Ω =
      (∀ u : M → ℝ,
        IsC1PhiSupersolutionOn I φ b f l Ω u →
        (∀ x ∈ Ω, 0 ≤ u x) →
        (∃ x₀ ∈ Ω, u x₀ = 0) →
        ∀ x ∈ Ω, u x = 0) := by
  rfl

/-- The **strong Liouville property** $(\mathrm{SL})$ for $C^1$ weak subsolutions of
$\Delta_\varphi u \ge b(x) f(u) l(\|\nabla u\|)$ on $M$: every nonnegative $C^1$ weak subsolution
on $M$ is constant. -/
def HasStrongLiouvilleProperty (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) : Prop :=
  ∀ u : M → ℝ,
    IsC1PhiSubsolutionOn I φ b f l univ u →
    (∀ x : M, 0 ≤ u x) →
    ∀ x y : M, u x = u y

theorem hasStrongLiouvilleProperty_def (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) :
    HasStrongLiouvilleProperty I φ b f l =
      (∀ u : M → ℝ,
        IsC1PhiSubsolutionOn I φ b f l univ u →
        (∀ x : M, 0 ≤ u x) →
        ∀ x y : M, u x = u y) := by
  rfl

end TopPrinciples

section LipPrinciples

variable (I : ModelWithCorners ℝ E H)
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The **strong Liouville property** for locally Lipschitz weak subsolutions on $M$. -/
def HasLocLipStrongLiouvilleProperty (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) : Prop :=
  ∀ u : M → ℝ,
    IsLocLipPhiSubsolutionOn I φ b f l univ u →
    (∀ x : M, 0 ≤ u x) →
    ∀ x y : M, u x = u y

theorem hasLocLipStrongLiouvilleProperty_def (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) :
    HasLocLipStrongLiouvilleProperty I φ b f l =
      (∀ u : M → ℝ,
        IsLocLipPhiSubsolutionOn I φ b f l univ u →
        (∀ x : M, 0 ≤ u x) →
        ∀ x y : M, u x = u y) := by
  rfl

/-- The **Liouville property** $(\mathrm{L})$ for $\Delta_\varphi u \ge b(x) f(u) l(\|\nabla u\|)$:
every bounded nonnegative locally Lipschitz weak subsolution on $M$ is constant. -/
def HasLiouvilleProperty (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) : Prop :=
  ∀ u : M → ℝ,
    IsLocLipPhiSubsolutionOn I φ b f l univ u →
    (∀ x : M, 0 ≤ u x) →
    BddAbove (range u) →
    ∀ x y : M, u x = u y

theorem hasLiouvilleProperty_def (φ : ℝ → ℝ) (b : M → ℝ) (f l : ℝ → ℝ) :
    HasLiouvilleProperty I φ b f l =
      (∀ u : M → ℝ,
        IsLocLipPhiSubsolutionOn I φ b f l univ u →
        (∀ x : M, 0 ≤ u x) →
        BddAbove (range u) →
        ∀ x y : M, u x = u y) := by
  rfl

end LipPrinciples

theorem HasLocLipStrongLiouvilleProperty.hasLiouvilleProperty
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {φ : ℝ → ℝ} {b : M → ℝ} {f l : ℝ → ℝ}
    (h : HasLocLipStrongLiouvilleProperty I φ b f l) :
    HasLiouvilleProperty I φ b f l :=
  fun u hu hnn _ ↦ h u hu hnn

end QualitativePrinciples

/-! ### 4. Riemannian Poles and Weak Radial Laplacian Lower Bounds -/

section Poles

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- A point $o \in M$ of a smooth boundaryless Riemannian manifold $(M, g)$ is a
**Riemannian pole** if the exponential map $\exp_o$ is defined on all of $T_o M$ and admits a
smooth two-sided inverse $M \to T_o M$. -/
def IsRiemannianPole (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (o : M) : Prop :=
  TauCeti.Manifold.expDomain I M o = univ ∧
    ∃ inv : M → TangentSpace I o,
      LeftInverse inv (TauCeti.Manifold.riemannianExp I M o) ∧
      RightInverse inv (TauCeti.Manifold.riemannianExp I M o) ∧
      ContMDiff I 𝓘(ℝ, TangentSpace I o) ∞ inv

theorem isRiemannianPole_def (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (o : M) :
    IsRiemannianPole I o =
      (TauCeti.Manifold.expDomain I M o = univ ∧
        ∃ inv : M → TangentSpace I o,
          LeftInverse inv (TauCeti.Manifold.riemannianExp I M o) ∧
          RightInverse inv (TauCeti.Manifold.riemannianExp I M o) ∧
          ContMDiff I 𝓘(ℝ, TangentSpace I o) ∞ inv) := by
  rfl

/-- Weak radial Laplacian lower bound $\inf_M \Delta r > -\infty$ from an origin $o \in M$:
there exists $C \in \mathbb{R}$ such that the distance function $r(x) = \mathrm{dist}(x, o)$ is a
weak $1$-flux ($\varphi = \mathrm{id}$, Laplace–Beltrami) subsolution for constant reaction $-C$ on
$M \setminus \{o\}$. -/
def HasWeakLaplacianDistLowerBound (I : ModelWithCorners ℝ E H)
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (o : M) : Prop :=
  ∃ C : ℝ, IsWeakPhiSubsolutionOn I id (fun _ ↦ 1) (fun _ ↦ -C) (fun _ ↦ 1) ({o}ᶜ)
    (fun x : M ↦ dist x o)

theorem hasWeakLaplacianDistLowerBound_def (I : ModelWithCorners ℝ E H)
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (o : M) :
    HasWeakLaplacianDistLowerBound I o =
      (∃ C : ℝ, IsWeakPhiSubsolutionOn I id (fun _ ↦ 1) (fun _ ↦ -C) (fun _ ↦ 1) ({o}ᶜ)
        (fun x : M ↦ dist x o)) := by
  rfl

end Poles

end Riemannian

end
