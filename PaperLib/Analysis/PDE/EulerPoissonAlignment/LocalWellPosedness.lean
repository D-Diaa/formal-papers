module

public import PaperLib.Analysis.PDE.EulerPoissonAlignment.Defs
public import PaperLib.Analysis.PDE.EulerPoissonAlignment.VelocityDynamics
public import PaperLib.Meta.Megatheorem

/-!
# Local Well-Posedness and Beale–Kato–Majda Regularity Criterion for 1D Periodic EPA

This module formalizes the local well-posedness and Beale–Kato–Majda (BKM) extension theorem for
the one-dimensional periodic Euler–Poisson–alignment (EPA) system on
$\mathbb{T} = \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`) in the reformulated variables $(G, \rho, u)$
with $G = u_x + \psi * \rho$:

1. **Base-case and hypothesis-sharpness witnesses under standard Lean axioms** (unmarked):
   - `exists_isGlobalEPASolution_steadyState`: unconditional global existence for spatially
     constant steady-state initial data $(c \int_{\mathbb{T}} \psi, c)$ with $c \ge 0$.
   - `not_exists_isEPASolutionOn_of_not_isMeanCompatible` and
     `not_exists_isEPASolutionOn_single_zero_one_zero`: sharpness of the mean-compatibility
     hypothesis $\mathrm{mean}(G_0) = (\int_{\mathbb{T}} \psi)\,\mathrm{mean}(\rho_0)$, with an
     explicit counterexample $G_0 \equiv 1$, $\rho_0 \equiv 0$, $\psi \equiv 0$ satisfying all
     other admissibility assumptions.
   - `not_exists_isGlobalEPASolution_neg_const`: sharpness of density nonnegativity at
     $\rho_0 \equiv -1$.
   - `not_isRealCircleSobolev_I_single_zero`: sharpness of real-valuedness at $G_0 \equiv i$.
2. **Canonical `megatheorem` pillar**:
   - `epa_local_wellposedness_bkm`: for every $k \in \mathbb{R}$, integrable influence kernel
     $\psi \in L^1(\mathbb{T})$, Sobolev order $s > 1/2$, real-valued $G_0 \in H^s(\mathbb{T})$,
     nonnegative real-valued $\rho_0 \in H^s(\mathbb{T})$, and mean-compatible pair $(G_0, \rho_0)$
     satisfying `IsMeanCompatible ψ G₀ ρ₀`, there exists a maximal EPA solution $(G, \rho, u)$ on
     $[0, T_{\max})$ ($T_{\max} > 0$) satisfying the BKM blowup criterion
     $\int_0^{T_{\max}} (\|G(t)\|_{C(\mathbb{T})} + \|\rho(t)\|_{C(\mathbb{T})})\,dt = \infty$
     whenever $T_{\max} < \infty$.
3. **`@[megatheorem_corollary]` corollaries**:
   - `epa_exists_local_solution`: existence of $T > 0$ and a solution $(G, \rho, u)$ on $[0, T]$.
   - `epa_local_wellposedness_bkm_from_velocity` and `epa_exists_local_solution_from_velocity`:
     maximal and local well-posedness directly from physical initial data
     $(u_0, \rho_0) \in H^{s+1}(\mathbb{T}) \times H^s(\mathbb{T})$ via
     $G_0 = \partial_x u_0 + \psi * \rho_0$, discharging mean compatibility automatically.
   - `epa_exists_global_solution_of_uniform_bound`: global existence from a uniform a priori bound
     $|G(t, x)| \le M$ and $\rho(t, x) \le M$ on all maximal solutions from $(G_0, \rho_0)$.
   - `epa_exists_global_solution_of_invariant_region`: global existence and invariance from a
     bounded invariant phase-plane region $S \subseteq \mathbb{R}^2$.

## Main declarations

- `PaperLib.EulerPoissonAlignment.exists_isGlobalEPASolution_steadyState`: global existence for
  nonnegative constant steady states under standard Lean axioms.
- `PaperLib.EulerPoissonAlignment.not_exists_isEPASolutionOn_of_not_isMeanCompatible`,
  `PaperLib.EulerPoissonAlignment.not_exists_isEPASolutionOn_single_zero_one_zero`: nonexistence of
  EPA solutions when `IsMeanCompatible ψ G₀ ρ₀` fails, under standard Lean axioms.
- `PaperLib.EulerPoissonAlignment.not_exists_isGlobalEPASolution_neg_const`: nonexistence for
  negative constant initial density $\rho_0 \equiv -1$, under standard Lean axioms.
- `PaperLib.EulerPoissonAlignment.not_isRealCircleSobolev_I_single_zero`: failure of
  `IsRealCircleSobolev` for the purely imaginary constant `single 0 Complex.I`, under standard Lean
  axioms.
- `PaperLib.EulerPoissonAlignment.epa_local_wellposedness_bkm`: canonical `megatheorem` pillar for
  local well-posedness and the BKM extension criterion in $H^s(\mathbb{T})$ ($s > 1/2$).
- `PaperLib.EulerPoissonAlignment.epa_exists_local_solution`: finite-time local existence on
  $[0, T]$ for some $T > 0$.
- `PaperLib.EulerPoissonAlignment.epa_local_wellposedness_bkm_from_velocity`,
  `PaperLib.EulerPoissonAlignment.epa_exists_local_solution_from_velocity`: maximal and local
  existence from initial velocity-density data $(u_0, \rho_0)$.
- `PaperLib.EulerPoissonAlignment.epa_exists_global_solution_of_uniform_bound`: global existence and
  uniform bound from a priori $L^\infty$ bounds on maximal solutions.
- `PaperLib.EulerPoissonAlignment.epa_exists_global_solution_of_invariant_region`: global existence
  inside a bounded invariant region $S \subseteq \mathbb{R}^2$.
-/

public noncomputable section

open _root_.EulerPoissonAlignment MeasureTheory Set Filter Topology TauCeti
open scoped ENNReal

namespace PaperLib.EulerPoissonAlignment

/-! ### Base Cases and Hypothesis-Sharpness Witnesses Under Standard Lean Axioms -/

section StandardWitnesses

/-- **Steady-state base case**: for every $k \in \mathbb{R}$, $\psi : \mathbb{T} \to \mathbb{R}$,
$s > 1/2$, and $c \ge 0$, the constant steady-state initial datum
$(G_0, \rho_0) = (c \int_{\mathbb{T}} \psi, c)$ admits a global EPA solution. -/
theorem exists_isGlobalEPASolution_steadyState (k : ℝ) (ψ : UnitAddCircle → ℝ) {s : ℝ}
    (hs : 1 / 2 < s) {c : ℝ} (hc : 0 ≤ c) :
    ∃ (G ρ : ℝ → CircleSobolev s ℂ) (u : ℝ → CircleSobolev (s + 1) ℂ),
      IsGlobalEPASolution k ψ hs (steadyStateG ψ s c) (steadyStateRho s c) G ρ u :=
  ⟨fun _ ↦ steadyStateG ψ s c, fun _ ↦ steadyStateRho s c, fun _ ↦ steadyStateU s 0,
    isGlobalEPASolution_steadyState k ψ hs hc 0⟩

/-- **Sharpness of mean compatibility**: when $\psi \in L^1(\mathbb{T})$ and $(G_0, \rho_0)$ fails
`IsMeanCompatible ψ G₀ ρ₀`, no time set $I$ and curves $(G, \rho, u)$ satisfy
`IsEPASolutionOn k ψ hs I G ρ u` with $G(0) = G_0$ and $\rho(0) = \rho_0$. -/
theorem not_exists_isEPASolutionOn_of_not_isMeanCompatible (k : ℝ) {ψ : UnitAddCircle → ℝ}
    (hψ : Integrable ψ volume) {s : ℝ} (hs : 1 / 2 < s) {G₀ ρ₀ : CircleSobolev s ℂ}
    (hnot : ¬ IsMeanCompatible ψ G₀ ρ₀) :
    ¬ ∃ (I : Set ℝ) (G ρ : ℝ → CircleSobolev s ℂ) (u : ℝ → CircleSobolev (s + 1) ℂ),
      IsEPASolutionOn k ψ hs I G ρ u ∧ G 0 = G₀ ∧ ρ 0 = ρ₀ := by
  rintro ⟨I, G, ρ, u, hsol, hG0, hρ0⟩
  have hcompat := hsol.isMeanCompatible hψ 0 hsol.1
  rw [hG0, hρ0] at hcompat
  exact hnot hcompat

/-- **Concrete mean-compatibility counterexample**: for $\psi \equiv 0$, $G_0 \equiv 1$, and
$\rho_0 \equiv 0$ in $H^s(\mathbb{T}; \mathbb{C})$ ($s > 1/2$), $G_0$ is real-valued, $\rho_0$ is
nonnegative, and $\psi$ is integrable, yet `IsMeanCompatible` fails and no EPA solution exists on
any time set $I$. -/
theorem not_exists_isEPASolutionOn_single_zero_one_zero (k : ℝ) {s : ℝ} (hs : 1 / 2 < s) :
    IsRealCircleSobolev s (CircleSobolev.single 0 (1 : ℂ)) ∧
    IsNonnegCircleSobolev hs (CircleSobolev.single 0 (0 : ℂ)) ∧
    ¬ IsMeanCompatible (0 : UnitAddCircle → ℝ)
      (CircleSobolev.single (s := s) 0 (1 : ℂ))
      (CircleSobolev.single (s := s) 0 (0 : ℂ)) ∧
    ¬ ∃ (I : Set ℝ) (G ρ : ℝ → CircleSobolev s ℂ) (u : ℝ → CircleSobolev (s + 1) ℂ),
      IsEPASolutionOn k (0 : UnitAddCircle → ℝ) hs I G ρ u ∧
        G 0 = CircleSobolev.single 0 (1 : ℂ) ∧
        ρ 0 = CircleSobolev.single 0 (0 : ℂ) := by
  have hG₀ : IsRealCircleSobolev s (CircleSobolev.single 0 (1 : ℂ)) := by
    simpa using isRealCircleSobolev_single_zero_ofReal s 1
  have hρ₀ : IsNonnegCircleSobolev hs (CircleSobolev.single 0 (0 : ℂ)) := by
    simp
  have hnot : ¬ IsMeanCompatible (0 : UnitAddCircle → ℝ)
      (CircleSobolev.single (s := s) 0 (1 : ℂ))
      (CircleSobolev.single (s := s) 0 (0 : ℂ)) := by
    simp
  exact ⟨hG₀, hρ₀, hnot,
    not_exists_isEPASolutionOn_of_not_isMeanCompatible k (integrable_zero _ _ _) hs hnot⟩

/-- **Sharpness of density nonnegativity**: for the negative constant initial density
$\rho_0 \equiv -1$, no global EPA solution exists for any $k \in \mathbb{R}$,
$\psi : \mathbb{T} \to \mathbb{R}$, $s > 1/2$, and $G_0 \in H^s(\mathbb{T})$. -/
theorem not_exists_isGlobalEPASolution_neg_const (k : ℝ) (ψ : UnitAddCircle → ℝ) {s : ℝ}
    (hs : 1 / 2 < s) (G₀ : CircleSobolev s ℂ) :
    ¬ ∃ (G ρ : ℝ → CircleSobolev s ℂ) (u : ℝ → CircleSobolev (s + 1) ℂ),
      IsGlobalEPASolution k ψ hs G₀ (CircleSobolev.single (s := s) 0 ((-1 : ℝ) : ℂ)) G ρ u := by
  rintro ⟨G, ρ, u, hglob⟩
  exact not_isGlobalEPASolution_neg_const k ψ hs G₀ (by norm_num : (-1 : ℝ) < 0) G ρ u hglob

/-- **Sharpness of real-valuedness**: the purely imaginary zero-frequency Fourier monomial
`CircleSobolev.single 0 Complex.I` fails `IsRealCircleSobolev` for every $s \in \mathbb{R}$. -/
theorem not_isRealCircleSobolev_I_single_zero (s : ℝ) :
    ¬ IsRealCircleSobolev s (CircleSobolev.single (s := s) 0 Complex.I) := by
  intro hreal
  have h0 := (isRealCircleSobolev_iff s _).mp hreal 0
  simp only [neg_zero, CircleSobolev.coeff_single, Pi.single_eq_same, Complex.star_def,
    Complex.conj_I] at h0
  have him := congrArg Complex.im h0
  simp at him
  linarith

end StandardWitnesses

/-! ### Canonical Local Well-Posedness and BKM Extension Pillar -/

section LocalWellPosednessPillar

/-- **Local well-posedness and Beale–Kato–Majda extension criterion for the 1D periodic EPA
system** (C. Tan, *Nonlinearity* 33(4) (2020), 1907–1924; A. Kiselev and C. Tan, *SIAM J. Math.
Anal.* 50(6) (2018), 6208–6229; M. Bhatnagar and H. Liu, *Discrete Contin. Dyn. Syst.* 41(11)
(2021), 5271–5289): for any $k \in \mathbb{R}$, integrable influence kernel
$\psi \in L^1(\mathbb{T})$, Sobolev order $s > 1/2$, real-valued $G_0 \in H^s(\mathbb{T})$, and
nonnegative real-valued $\rho_0 \in H^s(\mathbb{T})$ satisfying mean compatibility
$\mathrm{mean}(G_0) = (\int_{\mathbb{T}} \psi)\,\mathrm{mean}(\rho_0)$, there exists a maximal EPA
solution $(G, \rho, u)$ on $[0, T_{\max})$ ($T_{\max} > 0$) whose finite-time blowup is governed by
the BKM criterion
$\int_0^{T_{\max}} (\|G(t)\|_{C(\mathbb{T})} + \|\rho(t)\|_{C(\mathbb{T})})\,dt = \infty$. -/
megatheorem epa_local_wellposedness_bkm {k : ℝ} {ψ : UnitAddCircle → ℝ} {s : ℝ}
    (hψ : Integrable ψ volume) (hs : 1 / 2 < s)
    {G₀ ρ₀ : CircleSobolev s ℂ}
    (hG₀ : IsRealCircleSobolev s G₀) (hρ₀ : IsNonnegCircleSobolev hs ρ₀)
    (hcompat : IsMeanCompatible ψ G₀ ρ₀) :
    ∃ (T_max : ℝ≥0∞) (G ρ : ℝ → CircleSobolev s ℂ) (u : ℝ → CircleSobolev (s + 1) ℂ),
      IsMaximalEPASolution k ψ hs G₀ ρ₀ T_max G ρ u

/-- Local-in-time existence on a compact interval $[0, T]$ ($T > 0$) for the 1D periodic EPA
system with $\psi \in L^1(\mathbb{T})$, $s > 1/2$, real-valued $G_0 \in H^s(\mathbb{T})$, and
nonnegative $\rho_0 \in H^s(\mathbb{T})$ satisfying `IsMeanCompatible ψ G₀ ρ₀`. -/
@[megatheorem_corollary]
theorem epa_exists_local_solution {k : ℝ} {ψ : UnitAddCircle → ℝ} {s : ℝ}
    (hψ : Integrable ψ volume) (hs : 1 / 2 < s)
    {G₀ ρ₀ : CircleSobolev s ℂ}
    (hG₀ : IsRealCircleSobolev s G₀) (hρ₀ : IsNonnegCircleSobolev hs ρ₀)
    (hcompat : IsMeanCompatible ψ G₀ ρ₀) :
    ∃ (T : ℝ) (_ : 0 < T) (G ρ : ℝ → CircleSobolev s ℂ) (u : ℝ → CircleSobolev (s + 1) ℂ),
      IsEPASolutionOn k ψ hs (Icc 0 T) G ρ u ∧ G 0 = G₀ ∧ ρ 0 = ρ₀ := by
  obtain ⟨T_max, G, ρ, u, hmax⟩ :=
    epa_local_wellposedness_bkm (k := k) hψ hs hG₀ hρ₀ hcompat
  rcases eq_or_ne T_max ⊤ with rfl | hne
  · refine ⟨1, zero_lt_one, G, ρ, u, ?_, hmax.2.2.1, hmax.2.2.2.1⟩
    have hsol : IsEPASolutionOn k ψ hs (Ici 0) G ρ u := by
      simpa [maximalLifespanInterval_top] using hmax.2.1
    exact hsol.mono ⟨le_rfl, zero_le_one⟩ fun t ht ↦ ht.1
  · have hTpos : 0 < T_max.toReal := ENNReal.toReal_pos hmax.1.ne' hne
    refine ⟨T_max.toReal / 2, half_pos hTpos, G, ρ, u, ?_, hmax.2.2.1, hmax.2.2.2.1⟩
    have hsol : IsEPASolutionOn k ψ hs (Ico 0 T_max.toReal) G ρ u := by
      simpa [maximalLifespanInterval_of_ne_top hne] using hmax.2.1
    exact hsol.mono ⟨le_rfl, (half_pos hTpos).le⟩ fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩

/-- Maximal well-posedness and BKM continuation for the 1D periodic EPA system starting from
real-valued initial velocity $u_0 \in H^{s+1}(\mathbb{T})$ and nonnegative initial density
$\rho_0 \in H^s(\mathbb{T})$, setting $G_0 = \partial_x u_0 + \psi * \rho_0$, discharging mean
compatibility automatically, and achieving $u(0) = u_0$ by Galilean boost covariance. -/
@[megatheorem_corollary]
theorem epa_local_wellposedness_bkm_from_velocity {k : ℝ} {ψ : UnitAddCircle → ℝ} {s : ℝ}
    (hψ : Integrable ψ volume) (hs : 1 / 2 < s)
    {u₀ : CircleSobolev (s + 1) ℂ} {ρ₀ : CircleSobolev s ℂ}
    (hu₀ : IsRealCircleSobolev (s + 1) u₀) (hρ₀ : IsNonnegCircleSobolev hs ρ₀) :
    ∃ (T_max : ℝ≥0∞) (G ρ : ℝ → CircleSobolev s ℂ) (u : ℝ → CircleSobolev (s + 1) ℂ),
      IsMaximalEPASolution k ψ hs (initialGFromVelocity hψ u₀ ρ₀) ρ₀ T_max G ρ u ∧
        u 0 = u₀ := by
  obtain ⟨T_max, G, ρ, u, hmax⟩ := epa_local_wellposedness_bkm (k := k) hψ hs
    (isRealCircleSobolev_initialGFromVelocity hψ hu₀ hρ₀.1) hρ₀
    (isMeanCompatible_initialGFromVelocity hψ u₀ ρ₀)
  set v₀ : ℝ := circleSobolevMean u₀ - circleSobolevMean (u 0)
  have hsol := hmax.2.1
  have hreg0 := hsol.2.2.2.2.1 0 hsol.1
  have hdu_eq : CircleSobolev.derivative 1 le_rfl (u 0) =
      CircleSobolev.derivative 1 le_rfl u₀ := by
    apply CircleSobolev.toContinuousMap_injective 1 hs
    ext x
    have h1 := isRealCircleSobolev_derivative le_rfl hreg0.2.2.1
    have h2 := isRealCircleSobolev_derivative le_rfl hu₀
    rw [toContinuousMap_eq_ofReal_circleSobolevRealFun hs h1 x,
      toContinuousMap_eq_ofReal_circleSobolevRealFun hs h2 x]
    congr 1
    rw [hsol.2.2.2.2.2.1 0 hsol.1 x, hmax.2.2.1, hmax.2.2.2.1,
      circleSobolevRealFun_initialGFromVelocity hψ hs u₀ hρ₀.1 x]
    ring
  have hu0_eq : u 0 + steadyStateU s v₀ = u₀ :=
    eq_add_steadyStateU_of_derivative_eq hu₀ hreg0.2.2.1 hdu_eq
  refine ⟨T_max, _, _, _, hmax.galileanBoost v₀, ?_⟩
  simpa [mul_zero, AddCircle.coe_zero, circleSobolevTranslate_zero] using hu0_eq

/-- Local-in-time existence on $[0, T]$ ($T > 0$) starting from real-valued initial velocity
$u_0 \in H^{s+1}(\mathbb{T})$ and nonnegative initial density $\rho_0 \in H^s(\mathbb{T})$, with
$G_0 = \partial_x u_0 + \psi * \rho_0$ and $u(0) = u_0$. -/
@[megatheorem_corollary]
theorem epa_exists_local_solution_from_velocity {k : ℝ} {ψ : UnitAddCircle → ℝ} {s : ℝ}
    (hψ : Integrable ψ volume) (hs : 1 / 2 < s)
    {u₀ : CircleSobolev (s + 1) ℂ} {ρ₀ : CircleSobolev s ℂ}
    (hu₀ : IsRealCircleSobolev (s + 1) u₀) (hρ₀ : IsNonnegCircleSobolev hs ρ₀) :
    ∃ (T : ℝ) (_ : 0 < T) (G ρ : ℝ → CircleSobolev s ℂ) (u : ℝ → CircleSobolev (s + 1) ℂ),
      IsEPASolutionOn k ψ hs (Icc 0 T) G ρ u ∧
        G 0 = initialGFromVelocity hψ u₀ ρ₀ ∧ ρ 0 = ρ₀ ∧ u 0 = u₀ := by
  obtain ⟨T_max, G, ρ, u, hmax, hu0⟩ :=
    epa_local_wellposedness_bkm_from_velocity (k := k) hψ hs hu₀ hρ₀
  rcases eq_or_ne T_max ⊤ with rfl | hne
  · refine ⟨1, zero_lt_one, G, ρ, u, ?_, hmax.2.2.1, hmax.2.2.2.1, hu0⟩
    have hsol : IsEPASolutionOn k ψ hs (Ici 0) G ρ u := by
      simpa [maximalLifespanInterval_top] using hmax.2.1
    exact hsol.mono ⟨le_rfl, zero_le_one⟩ fun t ht ↦ ht.1
  · have hTpos : 0 < T_max.toReal := ENNReal.toReal_pos hmax.1.ne' hne
    refine ⟨T_max.toReal / 2, half_pos hTpos, G, ρ, u, ?_, hmax.2.2.1, hmax.2.2.2.1, hu0⟩
    have hsol : IsEPASolutionOn k ψ hs (Ico 0 T_max.toReal) G ρ u := by
      simpa [maximalLifespanInterval_of_ne_top hne] using hmax.2.1
    exact hsol.mono ⟨le_rfl, (half_pos hTpos).le⟩ fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩

/-- Global existence and uniform bounds for the 1D periodic EPA system from an a priori uniform
$L^\infty$ bound on every maximal solution emanating from a mean-compatible pair $(G_0, \rho_0)$. -/
@[megatheorem_corollary]
theorem epa_exists_global_solution_of_uniform_bound {k : ℝ} {ψ : UnitAddCircle → ℝ} {s : ℝ}
    (hψ : Integrable ψ volume) (hs : 1 / 2 < s)
    {G₀ ρ₀ : CircleSobolev s ℂ}
    (hG₀ : IsRealCircleSobolev s G₀) (hρ₀ : IsNonnegCircleSobolev hs ρ₀)
    (hcompat : IsMeanCompatible ψ G₀ ρ₀)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ (T_max : ℝ≥0∞) (G ρ : ℝ → CircleSobolev s ℂ) (u : ℝ → CircleSobolev (s + 1) ℂ),
      IsMaximalEPASolution k ψ hs G₀ ρ₀ T_max G ρ u →
      ∀ t ∈ maximalLifespanInterval T_max, ∀ x : UnitAddCircle,
        |circleSobolevRealFun hs (G t) x| ≤ M ∧ circleSobolevRealFun hs (ρ t) x ≤ M) :
    ∃ (G ρ : ℝ → CircleSobolev s ℂ) (u : ℝ → CircleSobolev (s + 1) ℂ),
      IsGlobalEPASolution k ψ hs G₀ ρ₀ G ρ u ∧
      ∀ t ≥ 0, ∀ x : UnitAddCircle,
        |circleSobolevRealFun hs (G t) x| ≤ M ∧ circleSobolevRealFun hs (ρ t) x ≤ M := by
  obtain ⟨T_max, G, ρ, u, hmax⟩ :=
    epa_local_wellposedness_bkm (k := k) hψ hs hG₀ hρ₀ hcompat
  have hbdd := hbound T_max G ρ u hmax
  have htop : T_max = ⊤ := hmax.eq_top_of_bdd hM hbdd
  refine ⟨G, ρ, u, hmax.isGlobalEPASolution_of_eq_top htop, fun t ht x ↦ ?_⟩
  subst htop
  exact hbdd t (by simpa [maximalLifespanInterval_top] using ht) x

/-- Global existence and phase-plane invariance for the 1D periodic EPA system from a bounded
invariant region $S \subseteq \mathbb{R}^2$: if $(G_0, \rho_0)$ is mean-compatible, every maximal
solution from $(G_0, \rho_0)$ remains in $S$ throughout its lifespan, and $S$ satisfies
$|G| \le M$, $\rho \le M$, then there exists a global EPA solution remaining in $S$ (and uniformly
bounded by $M$) for all $t \ge 0$ and $x \in \mathbb{T}$. -/
@[megatheorem_corollary]
theorem epa_exists_global_solution_of_invariant_region {k : ℝ} {ψ : UnitAddCircle → ℝ} {s : ℝ}
    (hψ : Integrable ψ volume) (hs : 1 / 2 < s)
    {G₀ ρ₀ : CircleSobolev s ℂ}
    (hG₀ : IsRealCircleSobolev s G₀) (hρ₀ : IsNonnegCircleSobolev hs ρ₀)
    (hcompat : IsMeanCompatible ψ G₀ ρ₀)
    {S : Set (ℝ × ℝ)} {M : ℝ} (hM : 0 ≤ M)
    (hS_bdd : ∀ p ∈ S, |p.1| ≤ M ∧ p.2 ≤ M)
    (hinv : ∀ (T_max : ℝ≥0∞) (G ρ : ℝ → CircleSobolev s ℂ) (u : ℝ → CircleSobolev (s + 1) ℂ),
      IsMaximalEPASolution k ψ hs G₀ ρ₀ T_max G ρ u →
      ∀ t ∈ maximalLifespanInterval T_max, ∀ x : UnitAddCircle,
        (circleSobolevRealFun hs (G t) x, circleSobolevRealFun hs (ρ t) x) ∈ S) :
    ∃ (G ρ : ℝ → CircleSobolev s ℂ) (u : ℝ → CircleSobolev (s + 1) ℂ),
      IsGlobalEPASolution k ψ hs G₀ ρ₀ G ρ u ∧
      ∀ t ≥ 0, ∀ x : UnitAddCircle,
        (circleSobolevRealFun hs (G t) x, circleSobolevRealFun hs (ρ t) x) ∈ S ∧
        |circleSobolevRealFun hs (G t) x| ≤ M ∧ circleSobolevRealFun hs (ρ t) x ≤ M := by
  obtain ⟨T_max, G, ρ, u, hmax⟩ :=
    epa_local_wellposedness_bkm (k := k) hψ hs hG₀ hρ₀ hcompat
  have hmem := hinv T_max G ρ u hmax
  have hbdd : ∀ t ∈ maximalLifespanInterval T_max, ∀ x : UnitAddCircle,
      |circleSobolevRealFun hs (G t) x| ≤ M ∧ circleSobolevRealFun hs (ρ t) x ≤ M :=
    fun t ht x ↦ hS_bdd _ (hmem t ht x)
  have htop : T_max = ⊤ := hmax.eq_top_of_bdd hM hbdd
  refine ⟨G, ρ, u, hmax.isGlobalEPASolution_of_eq_top htop, fun t ht x ↦ ?_⟩
  subst htop
  have hpt := hmem t (by simpa [maximalLifespanInterval_top] using ht) x
  exact ⟨hpt, hS_bdd _ hpt⟩

end LocalWellPosednessPillar

end PaperLib.EulerPoissonAlignment
