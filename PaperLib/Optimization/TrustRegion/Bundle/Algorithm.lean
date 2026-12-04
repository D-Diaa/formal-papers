module

public import PaperLib.Optimization.TrustRegion.Bundle.Convergence

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Coupled Bundle Trust-Region Execution Traces and Unconditional Global Convergence

Coupled outer- and inner-loop execution traces for nonsmooth bundle trust-region optimization on
real inner-product spaces, cutting-plane trial-point exactness, inner/outer trust-region radius
updates, unconditional extraction of shrinking-radius contracting null steps across outer loops,
and unconditional global Clarke criticality of outer serious-iterate accumulation points under
general symmetric positive semidefinite curvature operators $Q_j \succeq 0$.

## Main definitions

- `PaperLib.BundleTrustRegion.memoryRadiusUpdate`,
  `PaperLib.BundleTrustRegion.nullStepRadiusUpdate`: outer-loop memory and inner-loop null-step
  trust-region radius update rules.
- `PaperLib.BundleTrustRegion.AlgorithmTrace`,
  `PaperLib.BundleTrustRegion.AlgorithmTrace.ofExactRadiusRules`: coupled outer/inner bundle
  trust-region execution trace.
- `PaperLib.BundleTrustRegion.movingSqAlgorithmTrace`: canonical moving execution trace on `ℝ` for
  $f(x) = x^2$.

## Main results

- **Radius updates & cutting-plane exactness**:
  `PaperLib.BundleTrustRegion.le_memoryRadiusUpdate`,
  `PaperLib.BundleTrustRegion.pos_memoryRadiusUpdate`,
  `PaperLib.BundleTrustRegion.nullStepRadiusUpdate_or_halving`,
  `PaperLib.BundleTrustRegion.hnull_of_ite_isCuttingPlaneStep`,
  `PaperLib.BundleTrustRegion.cuttingPlane_exact_at_trial`,
  `PaperLib.BundleTrustRegion.isWorkingModelAt_sup_cuttingPlane`.
- **Trace invariants & unconditional global convergence**:
  `PaperLib.BundleTrustRegion.AlgorithmTrace.rSharp_pos`,
  `PaperLib.BundleTrustRegion.AlgorithmTrace.rIn_pos`,
  `PaperLib.BundleTrustRegion.AlgorithmTrace.rIn_le_of_le`,
  `PaperLib.BundleTrustRegion.AlgorithmTrace.exists_shrinking_contracting_subseq`,
  `PaperLib.BundleTrustRegion.AlgorithmTrace.zero_mem_clarkeGradSubdiff_of_accum`,
  `PaperLib.BundleTrustRegion.AlgorithmTrace.antitone_fx`,
  `PaperLib.BundleTrustRegion.AlgorithmTrace.exists_clarke_critical_accum`.
  A concrete moving-descent witness is proved as a `private` theorem.

## References

- H. Schramm and J. Zowe, *A Version of the Bundle Idea for Minimizing a Nonsmooth Function:
  Conceptual Idea, Convergence Analysis, Numerical Results*, SIAM Journal on Optimization 2 (1992),
  DOI: 10.1137/0802008.
- P. Apkarian, D. Noll, and O. Prot, *A Trust Region Spectral Bundle Method for Nonconvex
  Eigenvalue Optimization*, SIAM Journal on Optimization 19 (2008), DOI: 10.1137/060665191.
- P. Apkarian, D. Noll, and L. Ravanbod, *Nonsmooth Bundle Trust-region Algorithm with
  Applications to Robust Stability*, Set-Valued and Variational Analysis 24 (2016),
  DOI: 10.1007/s11228-015-0352-5.
- J. F. Bonnans, J. C. Gilbert, C. Lemaréchal, and C. A. Sagastizábal, *Numerical Optimization*,
  Springer (2006), DOI: 10.1007/978-3-540-35447-5.
- A. R. Conn, N. I. M. Gould, and P. L. Toint, *Trust Region Methods*, SIAM (2000),
  DOI: 10.1137/1.9780898719857.
- A. Bagirov, N. Karmitsa, and M. M. Mäkelä, *Introduction to Nonsmooth Optimization*,
  Springer (2014), DOI: 10.1007/978-3-319-08114-4.
-/

public section

open Filter Set
open scoped Topology InnerProductSpace

namespace PaperLib.BundleTrustRegion

/-! ### Memory-Radius Updates, Null-Step Rules, and Cutting-Plane Exactness -/

section RadiusAndCutUpdates

/-- Outer-loop memory trust-region radius update: double $R$ to $2 R$ when the achieved-to-predicted
ratio satisfies $\Gamma \le \rho$, and retain $R$ otherwise. -/
noncomputable def memoryRadiusUpdate (R ρ Γ : ℝ) : ℝ :=
  if Γ ≤ ρ then 2 * R else R

/-- Definitional unfolding of `PaperLib.BundleTrustRegion.memoryRadiusUpdate`. -/
theorem memoryRadiusUpdate_def (R ρ Γ : ℝ) :
    memoryRadiusUpdate R ρ Γ = if Γ ≤ ρ then 2 * R else R := by rfl

@[simp, grind =] theorem memoryRadiusUpdate_of_le (R : ℝ) {ρ Γ : ℝ} (h : Γ ≤ ρ) :
    memoryRadiusUpdate R ρ Γ = 2 * R := by
  rw [memoryRadiusUpdate_def]; split_ifs; rfl

@[simp, grind =] theorem memoryRadiusUpdate_of_lt (R : ℝ) {ρ Γ : ℝ} (h : ρ < Γ) :
    memoryRadiusUpdate R ρ Γ = R := by
  rw [memoryRadiusUpdate_def]; split_ifs with hle
  · linarith
  · rfl

/-- Equivalent `<`-branched form of `memoryRadiusUpdate`. -/
theorem memoryRadiusUpdate_eq_ite_lt (R ρ Γ : ℝ) :
    memoryRadiusUpdate R ρ Γ = if ρ < Γ then R else 2 * R := by
  rw [memoryRadiusUpdate_def]; split_ifs with h1 h2 <;> first | rfl | linarith

/-- When $0 \le R$, updating the memory trust-region radius never decreases $R$. -/
theorem le_memoryRadiusUpdate {R : ℝ} (hR : 0 ≤ R) (ρ Γ : ℝ) :
    R ≤ memoryRadiusUpdate R ρ Γ := by
  rw [memoryRadiusUpdate_def]; split_ifs <;> linarith

/-- When $0 < R$, updating the memory trust-region radius preserves strict positivity. -/
theorem pos_memoryRadiusUpdate {R : ℝ} (hR : 0 < R) (ρ Γ : ℝ) :
    0 < memoryRadiusUpdate R ρ Γ := by
  rw [memoryRadiusUpdate_def]; split_ifs <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-loop null-step trust-region radius update: retain $R$ when $z^k$ passes the cutting-plane
test at level $\widetilde{\gamma}$, and halve $R$ to $R / 2$ otherwise. -/
noncomputable def nullStepRadiusUpdate (f : E → ℝ) (φ : E → E → ℝ) (φk : E → ℝ) (Q : E →L[ℝ] E)
    (x zk : E) (γTilde R : ℝ) : ℝ := by
  classical
  exact if IsCuttingPlaneStep f φ φk Q x zk γTilde then R else R / 2

/-- Definitional unfolding of `PaperLib.BundleTrustRegion.nullStepRadiusUpdate`. -/
theorem nullStepRadiusUpdate_def (f : E → ℝ) (φ : E → E → ℝ) (φk : E → ℝ) (Q : E →L[ℝ] E)
    (x zk : E) (γTilde R : ℝ) [Decidable (IsCuttingPlaneStep f φ φk Q x zk γTilde)] :
    nullStepRadiusUpdate f φ φk Q x zk γTilde R =
      if IsCuttingPlaneStep f φ φk Q x zk γTilde then R else R / 2 := by
  unfold nullStepRadiusUpdate; congr

@[grind =] theorem nullStepRadiusUpdate_of_isCuttingPlaneStep {f : E → ℝ} {φ : E → E → ℝ}
    {φk : E → ℝ} {Q : E →L[ℝ] E} {x zk : E} {γTilde R : ℝ}
    (h : IsCuttingPlaneStep f φ φk Q x zk γTilde) :
    nullStepRadiusUpdate f φ φk Q x zk γTilde R = R := by
  classical rw [nullStepRadiusUpdate_def]; split_ifs; rfl

@[grind =] theorem nullStepRadiusUpdate_of_not_isCuttingPlaneStep {f : E → ℝ} {φ : E → E → ℝ}
    {φk : E → ℝ} {Q : E →L[ℝ] E} {x zk : E} {γTilde R : ℝ}
    (h : ¬ IsCuttingPlaneStep f φ φk Q x zk γTilde) :
    nullStepRadiusUpdate f φ φk Q x zk γTilde R = R / 2 := by
  classical rw [nullStepRadiusUpdate_def]; split_ifs; rfl

/-- An explicit `if IsCuttingPlaneStep ... then R else R / 2` transition satisfies the null-step
radius dichotomy with contraction certificate. -/
theorem hnull_of_ite_isCuttingPlaneStep {f : E → ℝ} {φ : E → E → ℝ} {φk : E → ℝ}
    {Q : E →L[ℝ] E} {x zk : E} {γTilde R RNext : ℝ}
    [Decidable (IsCuttingPlaneStep f φ φk Q x zk γTilde)]
    (hR : RNext = if IsCuttingPlaneStep f φ φk Q x zk γTilde then R else R / 2) :
    RNext = R ∨ (RNext = R / 2 ∧ γTilde * predGain f φk Q x zk ≤ f x - φ zk x) := by
  rw [hR]; split_ifs with hcut
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, (lt_of_not_ge (isCuttingPlaneStep_iff.not.1 hcut)).le⟩

/-- `nullStepRadiusUpdate` satisfies the null-step radius dichotomy with contraction certificate. -/
theorem nullStepRadiusUpdate_or_halving (f : E → ℝ) (φ : E → E → ℝ) (φk : E → ℝ) (Q : E →L[ℝ] E)
    (x zk : E) (γTilde R : ℝ) :
    nullStepRadiusUpdate f φ φk Q x zk γTilde R = R ∨
      (nullStepRadiusUpdate f φ φk Q x zk γTilde R = R / 2 ∧
        γTilde * predGain f φk Q x zk ≤ f x - φ zk x) := by
  classical exact hnull_of_ite_isCuttingPlaneStep (nullStepRadiusUpdate_def f φ φk Q x zk γTilde R)

/-- **Cutting-plane exactness at the trial point**: if an updated model $\phi_{\mathrm{next}}$
dominates a cutting plane $y \mapsto \phi(z^k, x) + \langle g_k, y - z^k \rangle$ at $z^k$ and lies
below $\phi(\cdot, x)$, then $\phi_{\mathrm{next}}(z^k) = \phi(z^k, x)$, so the secondary test
$f(x) - \phi_{\mathrm{next}}(z^k) \le \widetilde{\gamma} \Delta_k(z^k)$ coincides with
`IsCuttingPlaneStep`. -/
theorem cuttingPlane_exact_at_trial {f : E → ℝ} {φ : E → E → ℝ} {φk φNext : E → ℝ}
    {Q : E →L[ℝ] E} {x zk gk : E} {γTilde : ℝ}
    (hcut : ∀ y : E, φ zk x + ⟪gk, y - zk⟫_ℝ ≤ φNext y)
    (hle : ∀ y : E, φNext y ≤ φ y x) :
    φNext zk = φ zk x ∧
      (f x - φNext zk ≤ γTilde * predGain f φk Q x zk ↔
        IsCuttingPlaneStep f φ φk Q x zk γTilde) := by
  have heq : φNext zk = φ zk x := le_antisymm (hle zk) (by simpa using hcut zk)
  exact ⟨heq, by rw [heq, isCuttingPlaneStep_iff]⟩

/-- Enriching a working model $\phi_k$ at $x$ with a cutting plane from
$g_k \in \partial_1 \phi(z^k, x)$ yields a valid working model that evaluates exactly to
$\phi(z^k, x)$ at $z^k$. -/
theorem isWorkingModelAt_sup_cuttingPlane {f : E → ℝ} {φ : E → E → ℝ} {φk : E → ℝ}
    {x zk gk : E} (hwk : IsWorkingModelAt f φ x φk) (hgk : gk ∈ firstVarSubdiff φ zk x) :
    IsWorkingModelAt f φ x (fun y ↦ max (φk y) (cuttingPlane φ zk x gk y)) ∧
      max (φk zk) (cuttingPlane φ zk x gk zk) = φ zk x := by
  obtain ⟨hconv, hle, g₀, hg₀, hex⟩ := hwk
  have hle_sup : ∀ y : E, max (φk y) (cuttingPlane φ zk x gk y) ≤ φ y x := fun y ↦
    max_le (hle y) (cuttingPlane_le_of_mem_firstVarSubdiff hgk y)
  have hcut_eq : cuttingPlane φ zk x gk = affinePlane (φ zk x) gk zk :=
    funext fun y ↦ by rw [cuttingPlane_def, affinePlane_def]
  refine ⟨⟨hconv.sup (hcut_eq ▸ convexOn_affinePlane (φ zk x) gk zk), hle_sup,
    ⟨g₀, hg₀, fun y ↦ (hex y).trans (le_max_left _ _)⟩⟩, ?_⟩
  exact (cuttingPlane_exact_at_trial (f := f) (φk := φk) (Q := 0) (γTilde := 0)
    (fun y ↦ by rw [← cuttingPlane_def]; exact le_max_right (φk y) (cuttingPlane φ zk x gk y))
    hle_sup).1

end RadiusAndCutUpdates

/-! ### Coupled Outer/Inner Bundle Trust-Region Execution Trace -/

/-- Non-terminating coupled outer/inner execution trace of the nonsmooth bundle trust-region
method for objective $f : E \to \mathbb{R}$ and model $\phi : E \to E \to \mathbb{R}$ on a real
inner-product space $E$. At each outer iteration $j \in \mathbb{N}$, inner steps
$k < \mathrm{innerLen}(j)$ are rejected null steps (keeping or halving $R_{j, k}$), and inner step
$k = \mathrm{innerLen}(j)$ is accepted as the next serious iterate $x_{j + 1}$. -/
structure AlgorithmTrace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (φ : E → E → ℝ) where
  /-- Serious-step acceptance threshold $\gamma > 0$. -/
  γ : ℝ
  /-- Secondary cutting-plane and contraction threshold $\widetilde{\gamma} > \gamma$. -/
  γTilde : ℝ
  /-- Memory trust-region expansion threshold $\Gamma > 0$. -/
  Γ : ℝ
  /-- Admissible trial-step predicted-gain fraction $\theta > 0$. -/
  θ : ℝ
  /-- Admissible trial-step norm-inflation bound $M > 0$. -/
  M : ℝ
  /-- Uniform operator-norm bound $q \ge 0$ on curvature operators $Q_j$. -/
  q : ℝ
  /-- Positivity of $\gamma$. -/
  hγ : 0 < γ
  /-- Strict threshold gap $\gamma < \widetilde{\gamma}$. -/
  hγT : γ < γTilde
  /-- Positivity of $\Gamma$. -/
  hΓ : 0 < Γ
  /-- Positivity of $\theta$. -/
  hθ : 0 < θ
  /-- Positivity of $M$. -/
  hM : 0 < M
  /-- Nonnegativity of $q$. -/
  hq : 0 ≤ q
  /-- Outer serious iterates $x_j \in E$. -/
  x : ℕ → E
  /-- Outer memory trust-region radii $R_j^\sharp \in \mathbb{R}$. -/
  RSharp : ℕ → ℝ
  /-- Positivity of the initial memory trust-region radius $R_0^\sharp > 0$. -/
  hRSharp_zero : 0 < RSharp 0
  /-- Outer second-order curvature operators $Q_j \in \mathcal{L}(E, E)$. -/
  Q : ℕ → E →L[ℝ] E
  /-- Symmetry of each $Q_j$ with respect to the real inner product. -/
  hQ_symm : ∀ j u v, ⟪Q j u, v⟫_ℝ = ⟪u, Q j v⟫_ℝ
  /-- Positive semidefiniteness $Q_j \succeq 0$ of each $Q_j$. -/
  hQ_psd : ∀ j v, 0 ≤ ⟪v, Q j v⟫_ℝ
  /-- Uniform operator-norm bound $\|Q_j\| \le q$. -/
  hQ_bdd : ∀ j, ‖Q j‖ ≤ q
  /-- Number of rejected inner-loop null steps at outer iteration $j$. -/
  innerLen : ℕ → ℕ
  /-- Inner-loop trust-region radii $R_{j, k}$ at outer step $j$ and inner step $k$. -/
  RIn : ℕ → ℕ → ℝ
  /-- Inner-loop radius initialization $R_{j, 0} = R_j^\sharp$. -/
  hRIn_init : ∀ j, RIn j 0 = RSharp j
  /-- Inner-loop first-order working models $\phi_{j, k} : E \to \mathbb{R}$. -/
  φIn : ℕ → ℕ → E → ℝ
  /-- Working-model validity of $\phi_{j, k}$ at $x_j$ for all $k \le \mathrm{innerLen}(j)$. -/
  hwk : ∀ j, ∀ k ≤ innerLen j, IsWorkingModelAt f φ (x j) (φIn j k)
  /-- Inner-loop tangent-subproblem solutions $y_{j, k} \in B(x_j, R_{j, k})$. -/
  yIn : ℕ → ℕ → E
  /-- Inner-loop admissible trial points $z_{j, k} \in E$. -/
  zIn : ℕ → ℕ → E
  /-- Aggregate subgradients $g_{j, k}^* \in \partial \phi_{j, k}(y_{j, k})$. -/
  gIn : ℕ → ℕ → E
  /-- Ball normal-cone multipliers $v_{j, k} \in N_{B(x_j, R_{j, k})}(y_{j, k})$. -/
  vIn : ℕ → ℕ → E
  /-- Aggregate subgradient membership for all $k \le \mathrm{innerLen}(j)$. -/
  hgIn : ∀ j, ∀ k ≤ innerLen j,
    gIn j k ∈ firstVarSubdiff (fun z _ ↦ φIn j k z) (yIn j k) (x j)
  /-- Ball normal-cone membership for all $k \le \mathrm{innerLen}(j)$. -/
  hvIn : ∀ j, ∀ k ≤ innerLen j,
    vIn j k ∈ VariationalAnalysis.convexNormalCone (Metric.closedBall (x j) (RIn j k)) (yIn j k)
  /-- Tangent-subproblem KKT stationarity $g_{j, k}^* + Q_j(y_{j, k} - x_j) + v_{j, k} = 0$ for
  all $k \le \mathrm{innerLen}(j)$. -/
  hopt : ∀ j, ∀ k ≤ innerLen j, gIn j k + Q j (yIn j k - x j) + vIn j k = 0
  /-- Trial-step $(\theta, M)$-admissibility of $z_{j, k}$ relative to $y_{j, k}$ for all
  $k \le \mathrm{innerLen}(j)$. -/
  hadm : ∀ j, ∀ k ≤ innerLen j, IsAdmissibleTrial f (φIn j k) (Q j) (x j) (yIn j k) (zIn j k) θ M
  /-- Null-step rejection at level $\gamma$ for all $k < \mathrm{innerLen}(j)$. -/
  hrej : ∀ j, ∀ k < innerLen j, ¬ IsAcceptableTrial f (φIn j k) (Q j) (x j) (zIn j k) γ
  /-- Null-step radius transition for $k < \mathrm{innerLen}(j)$: either $R_{j, k + 1} = R_{j, k}$,
  or $R_{j, k + 1} = R_{j, k} / 2$ with model-contraction inequality
  $\widetilde{\gamma} \Delta_{j, k}(z_{j, k}) \le f(x_j) - \phi(z_{j, k}, x_j)$. -/
  hnull : ∀ j, ∀ k < innerLen j, RIn j (k + 1) = RIn j k ∨
    (RIn j (k + 1) = RIn j k / 2 ∧
      γTilde * predGain f (φIn j k) (Q j) (x j) (zIn j k) ≤ f (x j) - φ (zIn j k) (x j))
  /-- Serious-step acceptance at $k = \mathrm{innerLen}(j)$. -/
  hacc : ∀ j, IsAcceptableTrial f (φIn j (innerLen j)) (Q j) (x j) (zIn j (innerLen j)) γ
  /-- Serious-step iterate update $x_{j + 1} = z_{j, \mathrm{innerLen}(j)}$. -/
  hstep : ∀ j, x (j + 1) = zIn j (innerLen j)
  /-- Outer memory-radius non-decrease $R_{j, \mathrm{innerLen}(j)} \le R_{j + 1}^\sharp$. -/
  hmem : ∀ j, RIn j (innerLen j) ≤ RSharp (j + 1)

section TraceTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {φ : E → E → ℝ}

private lemma rIn_pos_of_succ_or {innerLen : ℕ → ℕ} {RSharp : ℕ → ℝ} {RIn : ℕ → ℕ → ℝ}
    (hRIn_init : ∀ j, RIn j 0 = RSharp j)
    (hstep : ∀ j, ∀ k < innerLen j, RIn j (k + 1) = RIn j k ∨ RIn j (k + 1) = RIn j k / 2)
    {j : ℕ} (hj : 0 < RSharp j) {k : ℕ} (hk : k ≤ innerLen j) : 0 < RIn j k := by
  induction k with
  | zero => rwa [hRIn_init j]
  | succ k ih =>
    have hk_lt : k < innerLen j := Nat.lt_of_succ_le hk
    exact (hstep j k hk_lt).elim (fun h ↦ by linarith [ih hk_lt.le])
      (fun h ↦ by linarith [ih hk_lt.le])

/-- Constructs an `AlgorithmTrace` directly from the exact inner-loop `nullStepRadiusUpdate` rule
and outer-loop `memoryRadiusUpdate` rule, discharging `hnull` and `hmem` automatically. -/
noncomputable def AlgorithmTrace.ofExactRadiusRules {γ γTilde Γ θ M q : ℝ}
    (hγ : 0 < γ) (hγT : γ < γTilde) (hΓ : 0 < Γ) (hθ : 0 < θ) (hM : 0 < M) (hq : 0 ≤ q)
    (x : ℕ → E) (RSharp : ℕ → ℝ) (hRSharp_zero : 0 < RSharp 0) (Q : ℕ → E →L[ℝ] E)
    (hQ_symm : ∀ j u v, ⟪Q j u, v⟫_ℝ = ⟪u, Q j v⟫_ℝ) (hQ_psd : ∀ j v, 0 ≤ ⟪v, Q j v⟫_ℝ)
    (hQ_bdd : ∀ j, ‖Q j‖ ≤ q) (innerLen : ℕ → ℕ) (RIn : ℕ → ℕ → ℝ)
    (hRIn_init : ∀ j, RIn j 0 = RSharp j) (φIn : ℕ → ℕ → E → ℝ)
    (hwk : ∀ j, ∀ k ≤ innerLen j, IsWorkingModelAt f φ (x j) (φIn j k))
    (yIn zIn gIn vIn : ℕ → ℕ → E)
    (hgIn : ∀ j, ∀ k ≤ innerLen j,
      gIn j k ∈ firstVarSubdiff (fun z _ ↦ φIn j k z) (yIn j k) (x j))
    (hvIn : ∀ j, ∀ k ≤ innerLen j,
      vIn j k ∈ VariationalAnalysis.convexNormalCone (Metric.closedBall (x j) (RIn j k)) (yIn j k))
    (hopt : ∀ j, ∀ k ≤ innerLen j, gIn j k + Q j (yIn j k - x j) + vIn j k = 0)
    (hadm : ∀ j, ∀ k ≤ innerLen j,
      IsAdmissibleTrial f (φIn j k) (Q j) (x j) (yIn j k) (zIn j k) θ M)
    (hrej : ∀ j, ∀ k < innerLen j, ¬ IsAcceptableTrial f (φIn j k) (Q j) (x j) (zIn j k) γ)
    (hRIn_succ : ∀ j, ∀ k < innerLen j, RIn j (k + 1) =
      nullStepRadiusUpdate f φ (φIn j k) (Q j) (x j) (zIn j k) γTilde (RIn j k))
    (hacc : ∀ j, IsAcceptableTrial f (φIn j (innerLen j)) (Q j) (x j) (zIn j (innerLen j)) γ)
    (hstep : ∀ j, x (j + 1) = zIn j (innerLen j)) (ρ : ℕ → ℝ)
    (hRSharp_succ : ∀ j, RSharp (j + 1) = memoryRadiusUpdate (RIn j (innerLen j)) (ρ j) Γ) :
    AlgorithmTrace E f φ where
  γ := γ; γTilde := γTilde; Γ := Γ; θ := θ; M := M; q := q
  hγ := hγ; hγT := hγT; hΓ := hΓ; hθ := hθ; hM := hM; hq := hq
  x := x; RSharp := RSharp; hRSharp_zero := hRSharp_zero
  Q := Q; hQ_symm := hQ_symm; hQ_psd := hQ_psd; hQ_bdd := hQ_bdd
  innerLen := innerLen; RIn := RIn; hRIn_init := hRIn_init; φIn := φIn; hwk := hwk
  yIn := yIn; zIn := zIn; gIn := gIn; vIn := vIn
  hgIn := hgIn; hvIn := hvIn; hopt := hopt; hadm := hadm; hrej := hrej
  hnull j k hk := hRIn_succ j k hk ▸
    nullStepRadiusUpdate_or_halving f φ (φIn j k) (Q j) (x j) (zIn j k) γTilde (RIn j k)
  hacc := hacc; hstep := hstep
  hmem := by
    have hstep_or : ∀ j, ∀ k < innerLen j,
        RIn j (k + 1) = RIn j k ∨ RIn j (k + 1) = RIn j k / 2 := fun j k hk ↦
      (hRIn_succ j k hk ▸ nullStepRadiusUpdate_or_halving f φ (φIn j k) (Q j) (x j) (zIn j k)
        γTilde (RIn j k)).imp id And.left
    have hRSharp_pos : ∀ j, 0 < RSharp j := fun j ↦ by
      induction j with
      | zero => exact hRSharp_zero
      | succ j ih =>
        rw [hRSharp_succ j]
        exact pos_memoryRadiusUpdate (rIn_pos_of_succ_or hRIn_init hstep_or ih le_rfl) (ρ j) Γ
    exact fun j ↦ by
      rw [hRSharp_succ j]
      exact le_memoryRadiusUpdate
        (rIn_pos_of_succ_or hRIn_init hstep_or (hRSharp_pos j) le_rfl).le (ρ j) Γ

/-- Every outer memory trust-region radius $R_j^\sharp$ along `T` is strictly positive. -/
theorem AlgorithmTrace.rSharp_pos (T : AlgorithmTrace E f φ) (j : ℕ) : 0 < T.RSharp j := by
  induction j with
  | zero => exact T.hRSharp_zero
  | succ j ih =>
    exact (rIn_pos_of_succ_or T.hRIn_init
      (fun j' k hk ↦ (T.hnull j' k hk).imp id And.left) ih le_rfl).trans_le (T.hmem j)

/-- Every active inner trust-region radius $R_{j, k}$ ($k \le \mathrm{innerLen}(j)$) is strictly
positive. -/
theorem AlgorithmTrace.rIn_pos (T : AlgorithmTrace E f φ) (j : ℕ) {k : ℕ}
    (hk : k ≤ T.innerLen j) : 0 < T.RIn j k :=
  rIn_pos_of_succ_or T.hRIn_init (fun j' k' hk' ↦ (T.hnull j' k' hk').imp id And.left)
    (T.rSharp_pos j) hk

/-- Within any outer step $j$, active inner radii $R_{j, k}$ ($k \le \mathrm{innerLen}(j)$) are
nonincreasing in $k$. -/
theorem AlgorithmTrace.rIn_le_of_le (T : AlgorithmTrace E f φ) (j : ℕ) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ T.innerLen j) : T.RIn j k₂ ≤ T.RIn j k₁ := by
  induction k₂, hk₁ using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have hk_lt : k < T.innerLen j := Nat.lt_of_succ_le hk₂
    have hstep_le : T.RIn j (k + 1) ≤ T.RIn j k :=
      (T.hnull j k hk_lt).elim le_of_eq fun h ↦ by linarith [h.1, T.rIn_pos j hk_lt.le]
    exact hstep_le.trans (ih hk_lt.le)

/-! ### Unconditional Shrinking-Radius Extraction and Global Convergence -/

/-- **Unconditional shrinking-radius contracting-subsequence extraction**: whenever the accepted
inner-loop radii $R_{\sigma(m), \mathrm{innerLen}(\sigma(m))}$ along a strictly increasing outer
subsequence $\sigma$ satisfy $\liminf_{m \to \infty} R_{\sigma(m), \mathrm{innerLen}(\sigma(m))}
= 0$, there exist outer indices $l(m) \to \infty$ and inner indices $k_m < \mathrm{innerLen}(l(m))$
at which the null-step radius halves, $R_{l(m), k_m} \to 0$, and the model-contraction inequality
holds. -/
theorem AlgorithmTrace.exists_shrinking_contracting_subseq (T : AlgorithmTrace E f φ)
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hfreq : ∀ r₀ > (0 : ℝ), ∃ᶠ m in atTop, T.RIn (σ m) (T.innerLen (σ m)) < r₀) :
    ∃ l km : ℕ → ℕ,
      Tendsto l atTop atTop ∧ (∀ m, km m < T.innerLen (l m)) ∧
      Tendsto (fun m ↦ T.RIn (l m) (km m)) atTop (𝓝 0) ∧
      (∀ m, T.RIn (l m) (km m + 1) = T.RIn (l m) (km m) / 2) ∧
      (∀ m, T.γTilde * predGain f (T.φIn (l m) (km m)) (T.Q (l m))
          (T.x (l m)) (T.zIn (l m) (km m)) ≤
        f (T.x (l m)) - φ (T.zIn (l m) (km m)) (T.x (l m))) := by
  classical
  let δ : ℕ → ℝ := fun m ↦ min (T.RSharp m) (1 / ((m : ℝ) + 1)) / 2
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦ half_pos (lt_min (T.rSharp_pos m) (by positivity))
  have hex_j : ∀ m, ∃ j : ℕ, m ≤ j ∧ T.RIn j (T.innerLen j) < δ m := fun m ↦ by
    obtain ⟨n, hn_ge, hn_lt⟩ := Filter.frequently_atTop.1 (hfreq (δ m) (hδ_pos m)) m
    exact ⟨σ n, hn_ge.trans (hσ.id_le n), hn_lt⟩
  let l : ℕ → ℕ := fun m ↦ Nat.find (hex_j m)
  have hl_spec : ∀ m, m ≤ l m ∧ T.RIn (l m) (T.innerLen (l m)) < δ m := fun m ↦
    Nat.find_spec (hex_j m)
  have hl_init_ge : ∀ m, δ m ≤ T.RIn (l m) 0 := fun m ↦ by
    rcases eq_or_lt_of_le (hl_spec m).1 with heq | hlt
    · rw [← heq, T.hRIn_init m]
      exact (half_le_self (lt_min (T.rSharp_pos m) (by positivity)).le).trans (min_le_left _ _)
    · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hlt))
      have hge : δ m ≤ T.RIn j' (T.innerLen j') :=
        le_of_not_gt fun hlt' ↦ Nat.find_min (hex_j m)
          (show j' < l m by omega) ⟨by omega, hlt'⟩
      rw [hj', T.hRIn_init (j' + 1)]; exact hge.trans (T.hmem j')
  have hex_k : ∀ m, ∃ k : ℕ, T.RIn (l m) k < δ m := fun m ↦ ⟨T.innerLen (l m), (hl_spec m).2⟩
  let k1 : ℕ → ℕ := fun m ↦ Nat.find (hex_k m)
  have hk1_pos : ∀ m, 0 < k1 m := fun m ↦
    Nat.pos_of_ne_zero fun h0 ↦ not_lt_of_ge (hl_init_ge m) (h0 ▸ Nat.find_spec (hex_k m))
  let km : ℕ → ℕ := fun m ↦ k1 m - 1
  have hk1_eq : ∀ m, k1 m = km m + 1 := fun m ↦ (Nat.sub_add_cancel (hk1_pos m)).symm
  have hkm_lt : ∀ m, km m < T.innerLen (l m) := fun m ↦ by
    have hk1_le : k1 m ≤ T.innerLen (l m) := Nat.find_min' (hex_k m) (hl_spec m).2
    have heq := hk1_eq m; omega
  have hkm_ge : ∀ m, δ m ≤ T.RIn (l m) (km m) := fun m ↦ by
    have hlt_k1 : km m < Nat.find (hex_k m) := by change km m < k1 m; have := hk1_eq m; omega
    exact le_of_not_gt (Nat.find_min (hex_k m) hlt_k1)
  have hkm_succ_lt : ∀ m, T.RIn (l m) (km m + 1) < δ m := fun m ↦
    hk1_eq m ▸ Nat.find_spec (hex_k m)
  have hkm_half : ∀ m, T.RIn (l m) (km m + 1) = T.RIn (l m) (km m) / 2 ∧
      T.γTilde * predGain f (T.φIn (l m) (km m)) (T.Q (l m)) (T.x (l m)) (T.zIn (l m) (km m)) ≤
        f (T.x (l m)) - φ (T.zIn (l m) (km m)) (T.x (l m)) := fun m ↦
    (T.hnull (l m) (km m) (hkm_lt m)).elim
      (fun heq ↦ False.elim (by linarith [hkm_ge m, hkm_succ_lt m])) id
  have hR_ub : ∀ m, T.RIn (l m) (km m) ≤ 1 / ((m : ℝ) + 1) := fun m ↦ by
    dsimp [δ] at hkm_succ_lt
    linarith [(hkm_half m).1, hkm_succ_lt m, min_le_right (T.RSharp m) (1 / ((m : ℝ) + 1))]
  exact ⟨l, km, tendsto_atTop_mono (fun m ↦ (hl_spec m).1) tendsto_id, hkm_lt,
    squeeze_zero (fun m ↦ (T.rIn_pos (l m) (hkm_lt m).le).le) hR_ub
      tendsto_one_div_add_atTop_nhds_zero_nat,
    fun m ↦ (hkm_half m).1, fun m ↦ (hkm_half m).2⟩

/-- **Unconditional global Clarke criticality of outer accumulation points**: for any coupled
bundle trust-region execution trace `T` under a strict first-order model $\phi$ of $f$, every
accumulation point $\bar{x}$ of the outer serious iterates $\{x_j\}$ at which $f$ is locally
Lipschitz satisfies $0 \in \partial_C^H f(\bar{x})$. -/
theorem AlgorithmTrace.zero_mem_clarkeGradSubdiff_of_accum (T : AlgorithmTrace E f φ)
    (hmod : IsStrictFirstOrderModel f φ) {σ : ℕ → ℕ} {xBar : E}
    (hf_lip : VariationalAnalysis.IsLocallyLipschitzAt f xBar) (hσ : StrictMono σ)
    (hx_sub : Tendsto (T.x ∘ σ) atTop (𝓝 xBar)) :
    (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f xBar := by
  refine zero_mem_clarkeGradSubdiff_of_serious_iterates
    (φk := fun j ↦ T.φIn j (T.innerLen j)) (Q := T.Q) (x := T.x)
    (yk := fun j ↦ T.yIn j (T.innerLen j)) (zk := fun j ↦ T.zIn j (T.innerLen j))
    (gkStar := fun j ↦ T.gIn j (T.innerLen j)) (vk := fun j ↦ T.vIn j (T.innerLen j))
    (R := fun j ↦ T.RIn j (T.innerLen j))
    hmod hf_lip T.hγ T.hγT T.hθ T.hM T.hQ_symm T.hQ_psd T.hQ_bdd
    (fun j ↦ T.hwk j (T.innerLen j) le_rfl) (fun j ↦ T.hgIn j (T.innerLen j) le_rfl)
    (fun j ↦ T.hvIn j (T.innerLen j) le_rfl) (fun j ↦ T.hopt j (T.innerLen j) le_rfl)
    (fun j ↦ T.hadm j (T.innerLen j) le_rfl) T.hacc T.hstep hσ hx_sub fun hfreq ↦ ?_
  obtain ⟨l, km, hl, hkm_lt, hR_zero, _, hcon⟩ := T.exists_shrinking_contracting_subseq hσ hfreq
  exact ⟨l, fun m ↦ T.φIn (l m) (km m), fun m ↦ T.Q (l m), fun m ↦ T.RIn (l m) (km m),
    fun m ↦ T.yIn (l m) (km m), fun m ↦ T.zIn (l m) (km m), fun m ↦ T.gIn (l m) (km m),
    fun m ↦ T.vIn (l m) (km m), hl, hR_zero, fun m ↦ T.hQ_psd (l m), fun m ↦ T.hQ_bdd (l m),
    fun m ↦ T.hwk (l m) (km m) (hkm_lt m).le, fun m ↦ T.hgIn (l m) (km m) (hkm_lt m).le,
    fun m ↦ T.hvIn (l m) (km m) (hkm_lt m).le, fun m ↦ T.hopt (l m) (km m) (hkm_lt m).le,
    fun m ↦ T.hadm (l m) (km m) (hkm_lt m).le, fun m ↦ T.hrej (l m) (km m) (hkm_lt m), hcon⟩

/-- Whenever $\phi(x, x) = f(x)$ for all $x \in E$, the objective values $f(x_j)$ along the outer
serious iterates of `T` are nonincreasing. -/
theorem AlgorithmTrace.antitone_fx (T : AlgorithmTrace E f φ) (hdiag : ∀ x : E, φ x x = f x) :
    Antitone (f ∘ T.x) :=
  antitone_nat_of_succ_le fun j ↦ by
    have hgn := (predGain_bounds_optimality (T.hQ_psd j)
      ((T.hwk j (T.innerLen j) le_rfl).eval_self (hdiag (T.x j))).le
      (T.hgIn j (T.innerLen j) le_rfl) (T.hvIn j (T.innerLen j) le_rfl)
      (T.hopt j (T.innerLen j) le_rfl)).2.1
    have hdec : T.γ * predGain f (T.φIn j (T.innerLen j)) (T.Q j) (T.x j)
        (T.zIn j (T.innerLen j)) ≤ f (T.x j) - f (T.x (j + 1)) :=
      T.hstep j ▸ T.hacc j
    change f (T.x (j + 1)) ≤ f (T.x j)
    linarith [mul_nonneg T.hγ.le
      ((mul_nonneg T.hθ.le hgn).trans (T.hadm j (T.innerLen j) le_rfl).2)]

/-- **Unconditional existence and Clarke criticality of outer accumulation points**: in finite
dimensions, if $f$ is locally Lipschitz everywhere, $\phi$ is a strict first-order model of $f$,
and the initial sublevel set $\{y \in E \mid f(y) \le f(x_0)\}$ is bounded, then `T.x` admits a
convergent subsequence whose limit $\bar{x}$ satisfies $0 \in \partial_C^H f(\bar{x})$. -/
theorem AlgorithmTrace.exists_clarke_critical_accum [FiniteDimensional ℝ E]
    (T : AlgorithmTrace E f φ) (hmod : IsStrictFirstOrderModel f φ)
    (hf_lip : ∀ x : E, VariationalAnalysis.IsLocallyLipschitzAt f x)
    (hsublevel : Bornology.IsBounded {y : E | f y ≤ f (T.x 0)}) :
    ∃ (xBar : E) (σ : ℕ → ℕ), StrictMono σ ∧ Tendsto (T.x ∘ σ) atTop (𝓝 xBar) ∧
      (0 : E) ∈ VariationalAnalysis.clarkeGradSubdiff f xBar := by
  have hanti := T.antitone_fx hmod.1.2.1
  obtain ⟨xBar, _, σ, hσ, hx_sub⟩ :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hsublevel.closure).tendsto_subseq
      fun j ↦ subset_closure (show f (T.x j) ≤ f (T.x 0) from hanti (Nat.zero_le j))
  exact ⟨xBar, σ, hσ, hx_sub, T.zero_mem_clarkeGradSubdiff_of_accum hmod (hf_lip xBar) hσ hx_sub⟩

end TraceTheory

/-! ### Non-Degenerate Moving Execution-Trace Witness -/

section MovingWitness

private lemma isLocallyLipschitzAt_sq (x₀ : ℝ) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun x : ℝ ↦ x ^ 2) x₀ := by
  refine ⟨2 * |x₀| + 2, by positivity, Metric.ball x₀ 1, Metric.ball_mem_nhds x₀ zero_lt_one,
    fun y hy z hz ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy hz
  rw [show y ^ 2 - z ^ 2 = (y + z) * (y - z) by ring, abs_mul, Real.norm_eq_abs]
  have hsum : |y + z| ≤ 2 * |x₀| + 2 := by
    have h1 := abs_add_le (y - x₀) (z - x₀)
    have h2 := abs_add_le ((y - x₀) + (z - x₀)) (2 * x₀)
    rw [show (y - x₀) + (z - x₀) + 2 * x₀ = y + z by ring, abs_mul,
      abs_of_pos (zero_lt_two' ℝ)] at h2
    linarith
  exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)

/-- Non-degenerate moving coupled execution trace on $\mathbb{R}$ for $f(x) = x^2$ with
$x_j = (1 / 2)^j \to 0$ and $\mathrm{innerLen}(j) = 1$: at each outer step $j$, $k = 0$ is a
rejected null step ($z_{j, 0} = -x_j$) that halves $R_{j, 0} = x_j$ to $R_{j, 1} = x_j / 2$, and
$k = 1$ is an accepted serious step ($z_{j, 1} = x_j / 2 = x_{j + 1}$). -/
noncomputable def movingSqAlgorithmTrace :
    AlgorithmTrace ℝ (fun x ↦ x ^ 2)
      (linearModel (fun x ↦ x ^ 2) (fun x : ℝ ↦ (2 : ℝ) * x)) :=
  AlgorithmTrace.ofExactRadiusRules
    (γ := 1 / 4) (γTilde := 3 / 4) (Γ := 7 / 8) (θ := 1 / 2) (M := 2) (q := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun j ↦ (1 / 2 : ℝ) ^ j) (fun j ↦ (1 / 2 : ℝ) ^ j) (by norm_num) (fun _ ↦ 0)
    (fun _ _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ 1)
    (fun j k ↦ if k = 0 then (1 / 2 : ℝ) ^ j else (1 / 2 : ℝ) ^ j / 2) (fun _ ↦ rfl)
    (fun j _ y ↦ linearModel (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ (2 : ℝ) * x) y ((1 / 2 : ℝ) ^ j))
    (fun j _ _ ↦ ⟨isStrictFirstOrderModel_sq.1.1 ((1 / 2 : ℝ) ^ j), fun _ ↦ le_rfl,
      (2 : ℝ) * (1 / 2 : ℝ) ^ j, fun _ ↦ by simp [linearModel_def],
      fun _ ↦ by simp [exactnessPlane_def, linearModel_def]⟩)
    (fun j k ↦ (1 / 2 : ℝ) ^ j - (if k = 0 then (1 / 2 : ℝ) ^ j else (1 / 2 : ℝ) ^ j / 2))
    (fun j k ↦ if k = 0 then -(1 / 2 : ℝ) ^ j else (1 / 2 : ℝ) ^ j / 2)
    (fun j _ ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ j) (fun j _ ↦ -((2 : ℝ) * (1 / 2 : ℝ) ^ j))
    (fun _ _ _ _ ↦ by simp only [linearModel_def, RCLike.inner_apply, conj_trivial]; linarith)
    (fun j k _ ↦ by
      have hpos : 0 < (1 / 2 : ℝ) ^ j := by positivity
      have hR : 0 < (if k = 0 then (1 / 2 : ℝ) ^ j else (1 / 2 : ℝ) ^ j / 2) := by
        split_ifs <;> linarith
      rw [VariationalAnalysis.mem_convexNormalCone_iff]
      refine ⟨by rw [Metric.mem_closedBall, Real.dist_eq, sub_sub_cancel_left, abs_neg,
        abs_of_pos hR], fun z hz ↦ ?_⟩
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hz
      simp only [RCLike.inner_apply, conj_trivial]; nlinarith [hz.1])
    (fun _ _ _ ↦ by simp)
    (fun j k hk ↦ by
      have hxk : 0 < (1 / 2 : ℝ) ^ j := by positivity
      rw [isAdmissibleTrial_iff]
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp only [↓reduceIte, predGain_def, secondOrderModel_def, linearModel_def, zero_apply,
          RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]
        rw [show -(1 / 2 : ℝ) ^ j - (1 / 2 : ℝ) ^ j = -(2 * (1 / 2 : ℝ) ^ j) by ring,
          show (1 / 2 : ℝ) ^ j - (1 / 2 : ℝ) ^ j - (1 / 2 : ℝ) ^ j = -(1 / 2 : ℝ) ^ j by ring,
          abs_neg, abs_neg, abs_of_pos (by positivity), abs_of_pos hxk]
        exact ⟨le_rfl, by nlinarith⟩
      · obtain rfl : k = 1 := by omega
        simp only [one_ne_zero, ↓reduceIte, predGain_def, secondOrderModel_def, linearModel_def,
          zero_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]
        rw [show (1 / 2 : ℝ) ^ j - (1 / 2 : ℝ) ^ j / 2 = (1 / 2 : ℝ) ^ j / 2 by ring]
        exact ⟨by linarith [abs_nonneg ((1 / 2 : ℝ) ^ j / 2 - (1 / 2 : ℝ) ^ j)], by nlinarith⟩)
    (fun j k hk ↦ by
      obtain rfl : k = 0 := by omega
      simp only [↓reduceIte, isAcceptableTrial_iff, predGain_def, secondOrderModel_def,
        linearModel_def, zero_apply, RCLike.inner_apply, conj_trivial, not_le]
      nlinarith [sq_pos_of_pos (by positivity : 0 < (1 / 2 : ℝ) ^ j)])
    (fun j k hk ↦ by
      obtain rfl : k = 0 := by omega
      have hnot : ¬ IsCuttingPlaneStep (fun x : ℝ ↦ x ^ 2)
          (linearModel (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ (2 : ℝ) * x))
          (fun y ↦ linearModel (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ (2 : ℝ) * x) y ((1 / 2 : ℝ) ^ j))
          0 ((1 / 2 : ℝ) ^ j) (-(1 / 2 : ℝ) ^ j) (3 / 4) := by
        simp only [isCuttingPlaneStep_iff, predGain_def, secondOrderModel_def, linearModel_def,
          zero_apply, RCLike.inner_apply, conj_trivial, not_le]
        nlinarith [sq_pos_of_pos (by positivity : 0 < (1 / 2 : ℝ) ^ j)]
      simpa using (nullStepRadiusUpdate_of_not_isCuttingPlaneStep hnot).symm)
    (fun j ↦ by
      simp only [one_ne_zero, ↓reduceIte, isAcceptableTrial_iff, predGain_def, secondOrderModel_def,
        linearModel_def, zero_apply, RCLike.inner_apply, conj_trivial]
      nlinarith [sq_pos_of_pos (by positivity : 0 < (1 / 2 : ℝ) ^ j)])
    (fun j ↦ by simp only [one_ne_zero, ↓reduceIte, pow_succ]; ring) (fun _ ↦ 3 / 4)
    (fun j ↦ by
      rw [memoryRadiusUpdate_of_lt _ (by norm_num : (3 / 4 : ℝ) < 7 / 8)]
      simp only [one_ne_zero, ↓reduceIte, pow_succ]; ring)

/-- **Non-degenerate moving execution-trace witness**: `movingSqAlgorithmTrace` starts at
$x_0 = 1$, steps to $x_1 = 1 / 2 \ne x_0$ after a genuinely rejected radius-halving null step at
$k = 0$ ($R_{0, 1} = R_{0, 0} / 2$), strictly decreases $f(x) = x^2$, and satisfies all hypotheses
of `AlgorithmTrace.exists_clarke_critical_accum`. -/
private theorem witness_algorithmTrace_nontrivial_descent :
    movingSqAlgorithmTrace.x 0 = 1 ∧ movingSqAlgorithmTrace.x 1 = 1 / 2 ∧
      movingSqAlgorithmTrace.x 0 ≠ movingSqAlgorithmTrace.x 1 ∧
      movingSqAlgorithmTrace.innerLen 0 = 1 ∧
      movingSqAlgorithmTrace.RIn 0 1 = movingSqAlgorithmTrace.RIn 0 0 / 2 ∧
      ∃ (xBar : ℝ) (σ : ℕ → ℕ), StrictMono σ ∧
        Tendsto (movingSqAlgorithmTrace.x ∘ σ) atTop (𝓝 xBar) ∧
        (0 : ℝ) ∈ VariationalAnalysis.clarkeGradSubdiff (fun x : ℝ ↦ x ^ 2) xBar := by
  have hx0 : movingSqAlgorithmTrace.x 0 = 1 := by change (1 / 2 : ℝ) ^ 0 = 1; norm_num
  have hx1 : movingSqAlgorithmTrace.x 1 = 1 / 2 := by change (1 / 2 : ℝ) ^ 1 = 1 / 2; norm_num
  have hsublevel : Bornology.IsBounded {y : ℝ | y ^ 2 ≤ (movingSqAlgorithmTrace.x 0) ^ 2} := by
    rw [hx0, one_pow]
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := 1)).subset fun y hy ↦ ?_
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    have hy_sq : y ^ 2 ≤ 1 ^ 2 := by simpa using hy
    exact abs_le_of_sq_le_sq' hy_sq zero_le_one
  refine ⟨hx0, hx1, by linarith, rfl, ?_,
    movingSqAlgorithmTrace.exists_clarke_critical_accum isStrictFirstOrderModel_sq
      isLocallyLipschitzAt_sq hsublevel⟩
  change (if (1 : ℕ) = 0 then (1 / 2 : ℝ) ^ 0 else (1 / 2 : ℝ) ^ 0 / 2) =
    (if (0 : ℕ) = 0 then (1 / 2 : ℝ) ^ 0 else (1 / 2 : ℝ) ^ 0 / 2) / 2
  norm_num

end MovingWitness

end PaperLib.BundleTrustRegion
