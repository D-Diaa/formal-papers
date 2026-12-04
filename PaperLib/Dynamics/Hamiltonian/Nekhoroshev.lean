module

public import PaperLib.Dynamics.Hamiltonian.ActionAngle

import PaperLib.Dynamics.Hamiltonian.NekhoroshevProof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Nekhoroshev Exponential Action Stability

Canonical Nekhoroshev exponential action-stability pillar for nearly integrable real-analytic steep
Hamiltonian systems, accompanied by (under standard Lean axioms) unperturbed base-case witnesses,
Nekhoroshev's
indefinite-quadratic hypothesis-sharpness counterexample, and proved corollaries for uniformly
convex, kinetic, and super-polynomial stability regimes.

## Main declarations

- `Dynamics.exists_isSteepOn_of_isUniformlyConvexOn`: proved under standard Lean axioms,
  compactness bridge showing that
  every real-analytic uniformly convex Hamiltonian with nonvanishing gradient on a compact subset
  of an open domain is Nekhoroshev steep on an open neighborhood $U$ ($K \subseteq U \subseteq D$)
  with exponent $\alpha = 1$.
- `Dynamics.nekhoroshev_unperturbed_eternal_stability`,
  `Dynamics.nekhoroshev_unperturbed_kinetic_ball_witness`,
  `Dynamics.nekhoroshev_unperturbed_convex_witness`: proved under standard Lean axioms,
  unperturbed ($\varepsilon = 0$)
  base-case witnesses establishing global orbit existence, steepness on an open neighborhood, and
  exact action conservation.
- `Dynamics.resonantSinPerturbation`, `Dynamics.indefiniteQuadraticDriftOrbit`,
  `Dynamics.not_nekhoroshev_without_steepness`: proved under standard Lean axioms,
  hypothesis-sharpness counterexample
  showing that Kolmogorov non-degeneracy without steepness permits $O(1)$ action drift in time
  $O(|\varepsilon|^{-1})$, refuting Nekhoroshev's exponential stability estimate.
- `Dynamics.nekhoroshev_exponential_stability`: canonical `megatheorem` pillar for Nekhoroshev's
  exponential action-stability theorem.
- `Dynamics.nekhoroshev_of_isUniformlyConvexOn`, `Dynamics.nekhoroshev_kinetic_compact`,
  `Dynamics.nekhoroshev_superpolynomial_stability`: proved `@[megatheorem_corollary]` consequences
  for uniformly convex Hamiltonians, kinetic Hamiltonians away from the origin, and
  super-polynomial action stability of every algebraic order.
-/

@[expose] public section

namespace Dynamics

open Set
open scoped InnerProductSpace

/-! ### Elementary (under standard Lean axioms) exponential-vs-polynomial comparison helpers -/

private lemma exists_pos_mul_rpow_lt {b R₀ η : ℝ}
    (hb : 0 < b) (hR₀ : 0 < R₀) (hη : 0 < η) :
    ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₂ → R₀ * ε ^ b < η := by
  refine ⟨(η / R₀) ^ b⁻¹, Real.rpow_pos_of_pos (div_pos hη hR₀) b⁻¹,
    fun ε hε hlt ↦ ?_⟩
  have hrpow : ε ^ b < ((η / R₀) ^ b⁻¹) ^ b := Real.rpow_lt_rpow hε.le hlt hb
  rw [← Real.rpow_mul (div_pos hη hR₀).le, inv_mul_cancel₀ hb.ne', Real.rpow_one] at hrpow
  calc
    R₀ * ε ^ b < R₀ * (η / R₀) := mul_lt_mul_of_pos_left hrpow hR₀
    _ = η := mul_div_cancel₀ η hR₀.ne'

private lemma exists_pos_mul_rpow_le_exp {a c T₀ M : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hT₀ : 0 < T₀) (hM : 0 < M) (N : ℕ) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₁ →
        M * ε ^ (-(N : ℝ)) ≤ T₀ * Real.exp (c * ε ^ (-a)) := by
  set m : ℕ := Nat.ceil (((N : ℝ) + 1) / a)
  have hma : (N : ℝ) + 1 ≤ (m : ℝ) * a := by
    have hceil : ((N : ℝ) + 1) / a ≤ (m : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ ha).mp hceil
  set A : ℝ := T₀ * c ^ m / (m.factorial : ℝ)
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hA_pos : 0 < A := div_pos (mul_pos hT₀ (pow_pos hc m)) hfact_pos
  refine ⟨min 1 (A / M), lt_min zero_lt_one (div_pos hA_pos hM), min_le_left _ _,
    fun ε hε hlt ↦ ?_⟩
  have hε_le_one : ε ≤ 1 := (lt_of_lt_of_le hlt (min_le_left _ _)).le
  have hε_lt_AM : ε < A / M := lt_of_lt_of_le hlt (min_le_right _ _)
  have hM_le : M ≤ A * ε⁻¹ := by
    have h1 : M * ε < A := by
      calc
        M * ε < M * (A / M) := mul_lt_mul_of_pos_left hε_lt_AM hM
        _ = A := mul_div_cancel₀ A hM.ne'
    exact (le_mul_inv_iff₀ hε).mpr h1.le
  have hx_nonneg : 0 ≤ c * ε ^ (-a) := (mul_pos hc (Real.rpow_pos_of_pos hε (-a))).le
  have hexp_ge : (c * ε ^ (-a)) ^ m / (m.factorial : ℝ) ≤ Real.exp (c * ε ^ (-a)) :=
    Real.pow_div_factorial_le_exp (c * ε ^ (-a)) hx_nonneg m
  have hpow_eq : (c * ε ^ (-a)) ^ m = c ^ m * ε ^ (-((m : ℝ) * a)) := by
    rw [mul_pow, ← Real.rpow_natCast (ε ^ (-a)) m, ← Real.rpow_mul hε.le]
    ring_nf
  have hrpow_ge : ε ^ (-((N : ℝ) + 1)) ≤ ε ^ (-((m : ℝ) * a)) :=
    Real.rpow_le_rpow_of_exponent_ge hε hε_le_one (neg_le_neg hma)
  have hsplit : ε ^ (-((N : ℝ) + 1)) = ε⁻¹ * ε ^ (-(N : ℝ)) := by
    rw [show -((N : ℝ) + 1) = (-1 : ℝ) + (-(N : ℝ)) by ring, Real.rpow_add hε,
      Real.rpow_neg_one]
  calc
    M * ε ^ (-(N : ℝ))
        ≤ (A * ε⁻¹) * ε ^ (-(N : ℝ)) :=
      mul_le_mul_of_nonneg_right hM_le (Real.rpow_pos_of_pos hε _).le
    _ = A * ε ^ (-((N : ℝ) + 1)) := by rw [hsplit, mul_assoc]
    _ ≤ A * ε ^ (-((m : ℝ) * a)) := mul_le_mul_of_nonneg_left hrpow_ge hA_pos.le
    _ = T₀ * ((c * ε ^ (-a)) ^ m / (m.factorial : ℝ)) := by
      rw [hpow_eq]; dsimp only [A]; ring
    _ ≤ T₀ * Real.exp (c * ε ^ (-a)) := mul_le_mul_of_nonneg_left hexp_ge hT₀.le

/-! ### Part A: Under standard Lean axioms, steepness bridge and unperturbed base-case witnesses
($\varepsilon = 0$) -/

section BaseCases

/-- Compactness bridge from uniform convexity to Nekhoroshev steepness on an open neighborhood:
on an open domain $D$ and compact subset $K \subseteq D$, every real-analytic $\mu$-uniformly
convex Hamiltonian $h$ whose gradient does not vanish on $K$ admits an open neighborhood $U$ with
$K \subseteq U \subseteq D$ on which $h$ is Nekhoroshev steep with constant $C = \mu$ and exponent
$\alpha = 1$. -/
theorem exists_isSteepOn_of_isUniformlyConvexOn
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {D K : Set V} (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    {h : V → ℝ} (hh : AnalyticOnNhd ℝ h D) {μ : ℝ} (hconv : IsUniformlyConvexOn h D μ)
    (hgrad : ∀ I ∈ K, gradient h I ≠ 0) :
    ∃ U : Set V, ∃ g₀ δ : ℝ,
      IsOpen U ∧ K ⊆ U ∧ U ⊆ D ∧ IsSteepOn h D U g₀ μ δ 1 := by
  by_cases hKne : K.Nonempty
  · have hC1 : ContDiffOn ℝ 1 h D :=
      (hh.contDiffOn hD.uniqueDiffOn).of_le le_top
    have hfderiv_cont : ContinuousOn (fderiv ℝ h) D := by
      have hfd := hC1.continuousOn_fderivWithin hD.uniqueDiffOn le_rfl
      refine hfd.congr fun x hx ↦ ?_
      exact (fderivWithin_of_isOpen hD hx).symm
    have hgrad_cont : ContinuousOn (gradient h) D := by
      have heq : gradient h = fun x ↦ (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ h x) :=
        funext fun _ ↦ rfl
      rw [heq]
      exact (InnerProductSpace.toDual ℝ V).symm.continuous.comp_continuousOn hfderiv_cont
    have hnorm_cont : ContinuousOn (fun I ↦ ‖gradient h I‖) D := hgrad_cont.norm
    obtain ⟨Imin, hImin, hmin⟩ := hK.exists_isMinOn hKne (hnorm_cont.mono hKD)
    set m : ℝ := ‖gradient h Imin‖
    have hm_pos : 0 < m := norm_pos_iff.mpr (hgrad Imin hImin)
    let W : Set V := D ∩ (fun y ↦ ‖gradient h y‖) ⁻¹' Set.Ioi (m / 2)
    have hW_open : IsOpen W := hnorm_cont.isOpen_inter_preimage hD isOpen_Ioi
    have hKW : K ⊆ W := fun I hI ↦ ⟨hKD hI, lt_of_lt_of_le (half_lt_self hm_pos) (hmin hI)⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := hK.exists_thickening_subset_open hW_open hKW
    have hU_sub_W : Metric.thickening (r / 2) K ⊆ W :=
      (Metric.thickening_mono (half_lt_self hr_pos).le K).trans hr_sub
    refine ⟨Metric.thickening (r / 2) K, m / 2, r / 3,
      Metric.isOpen_thickening,
      Metric.self_subset_thickening (half_pos hr_pos) K,
      hU_sub_W.trans inter_subset_left,
      hconv.isSteepOn (half_pos hm_pos) (by positivity) fun y hy ↦ ⟨(hU_sub_W hy).2.le, ?_⟩⟩
    intro z hz
    obtain ⟨I, hI, hyI⟩ := Metric.mem_thickening_iff.mp hy
    have hzy : dist z y ≤ r / 3 := Metric.mem_closedBall.mp hz
    have hzI : dist z I < r := by linarith [dist_triangle z y I]
    exact (hr_sub (Metric.mem_thickening_iff.mpr ⟨I, hI, hzI⟩)).1
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨∅, 1, 1, isOpen_empty, Subset.rfl, empty_subset D,
      hconv.isSteepOn zero_lt_one zero_lt_one fun _ hI ↦ False.elim hI⟩

/-- Under standard Lean axioms, unperturbed ($\varepsilon = 0$) eternal stability base case: for
every action-angle
Hamiltonian $h$ and perturbation $f$ at $\varepsilon = 0$ on $K \subseteq D$, every initial state
$(\theta_0, I_0) \in \mathbb{R}^\iota \times K$ admits a global Hamiltonian integral curve in
$\mathbb{R}^\iota \times D$ with identically constant action, and every integral curve on
$[-T, T]$ ($T \ge 0$) starting in $K$ remains in $D$ with zero action drift. -/
theorem nekhoroshev_unperturbed_eternal_stability
    {ι : Type*} [Fintype ι]
    {D K : Set (EuclideanSpace ℝ ι)} (hKD : K ⊆ D)
    {h : EuclideanSpace ℝ ι → ℝ}
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} :
    (∀ θ₀ : EuclideanSpace ℝ ι, ∀ I₀ ∈ K,
      ∃ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        γ 0 = (θ₀, I₀) ∧
        ∀ t : ℝ,
          (γ t).2 ∈ D ∧
          HasDerivAt γ
            ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
              (perturbedHamiltonian h f 0) (γ t)) t ∧
          ‖(γ t).2 - I₀‖ = 0) ∧
    (∀ T : ℝ, 0 ≤ T →
      ∀ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        (γ 0).2 ∈ K →
        (∀ t ∈ Set.Icc (-T) T,
          HasDerivAt γ
            ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
              (perturbedHamiltonian h f 0) (γ t)) t) →
        ∀ t ∈ Set.Icc (-T) T, (γ t).2 ∈ D ∧ ‖(γ t).2 - (γ 0).2‖ = 0) := by
  refine ⟨fun θ₀ I₀ hI₀ ↦ ?_, fun T hT γ hγ0 hγ t ht ↦ ?_⟩
  · refine ⟨fun t ↦ (θ₀ + t • gradient h I₀, I₀), by simp, fun t ↦ ?_⟩
    refine ⟨hKD hI₀, ?_, by simp⟩
    rw [perturbedHamiltonian_zero]
    exact hasDerivAt_unperturbedOrbit h θ₀ I₀ t
  · have hγ_int : ∀ u ∈ Set.Icc (-T) T,
        HasDerivAt γ
          ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
            (integrableHamiltonian h) (γ u)) u := fun u hu ↦ by
      simpa only [perturbedHamiltonian_zero] using hγ u hu
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
    have hsnd : (γ t).2 = (γ 0).2 :=
      snd_eq_of_hasDerivAt_integrableHamiltonian isPreconnected_Icc hγ_int h0_mem ht
    exact ⟨hsnd ▸ hKD hγ0, by rw [hsnd, sub_self, norm_zero]⟩

/-- Under standard Lean axioms, nontrivial $2$-DOF unperturbed witness on
$K = \overline{B}((2, 0), \frac{1}{2}) \subseteq \mathbb{R}^2$ for the isotropic kinetic
Hamiltonian: $D = \mathbb{R}^2$ is open, $K$ is compact, $h$ is real-analytic and steep with
parameters $(\frac{3}{2}, 1, \frac{1}{2}, 1)$, and at $\varepsilon = 0$ every orbit starting in
$K$ conserves its action identically. -/
theorem nekhoroshev_unperturbed_kinetic_ball_witness
    (f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ) :
    let K : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.closedBall (WithLp.toLp 2 ![2, 0]) (1 / 2)
    IsOpen (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsCompact K ∧
      AnalyticOnNhd ℝ (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2))) Set.univ ∧
      IsSteepOn (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2))) Set.univ K
        (3 / 2) 1 (1 / 2) 1 ∧
      (∀ θ₀ : EuclideanSpace ℝ (Fin 2), ∀ I₀ ∈ K,
        ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          γ 0 = (θ₀, I₀) ∧
          ∀ t : ℝ,
            HasDerivAt γ
              ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
                (perturbedHamiltonian (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2))) f 0)
                (γ t)) t ∧
            ‖(γ t).2 - I₀‖ = 0) ∧
      (∀ T : ℝ, 0 ≤ T →
        ∀ γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          (γ 0).2 ∈ K →
          (∀ t ∈ Set.Icc (-T) T,
            HasDerivAt γ
              ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
                (perturbedHamiltonian (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2))) f 0)
                (γ t)) t) →
          ∀ t ∈ Set.Icc (-T) T, ‖(γ t).2 - (γ 0).2‖ = 0) := by
  intro K
  have hsteep1 := isSteepOn_kineticHamiltonian_of_closedBall
  rw [isSteepOn_iff] at hsteep1
  rcases hsteep1 with ⟨hg₀, hC, _, hα, hball, hdir⟩
  have hsteep_half :
      IsSteepOn (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2))) Set.univ K
        (3 / 2) 1 (1 / 2) 1 := by
    rw [isSteepOn_iff]
    refine ⟨hg₀, hC, by norm_num, hα,
      fun I hI ↦ ⟨(hball I hI).1, subset_univ _,
        fun y hy ↦ (hball I hI).2.2 y (Metric.closedBall_subset_closedBall (by norm_num) hy)⟩,
      fun I hI Λ hbot htop horth η hη ↦
        hdir I hI Λ hbot htop horth η ⟨hη.1, hη.2.trans (by norm_num)⟩⟩
  have hunp := nekhoroshev_unperturbed_eternal_stability (D := Set.univ) (K := K) (subset_univ K)
    (h := kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2))) (f := f)
  refine ⟨isOpen_univ, isCompact_closedBall _ _, analyticOnNhd_kineticHamiltonian, hsteep_half,
    fun θ₀ I₀ hI₀ ↦ ?_, fun T hT γ hγ0 hγ t ht ↦ (hunp.2 T hT γ hγ0 hγ t ht).2⟩
  obtain ⟨γ, hγ0, hγ⟩ := hunp.1 θ₀ I₀ hI₀
  exact ⟨γ, hγ0, fun t ↦ ⟨(hγ t).2.1, (hγ t).2.2⟩⟩

/-- Under standard Lean axioms, unperturbed ($\varepsilon = 0$) witness for any real-analytic
uniformly convex
Hamiltonian $h$ on open $D$ and compact $K \subseteq D$ with $\nabla h(I) \ne 0$ on $K$:
$h$ is Nekhoroshev steep on $(D, U)$ for an open neighborhood $K \subseteq U \subseteq D$ with
exponent $\alpha = 1$, and at $\varepsilon = 0$ every orbit starting in $K$ has global existence
and exact action conservation. -/
theorem nekhoroshev_unperturbed_convex_witness
    {ι : Type*} [Fintype ι]
    {D K : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : AnalyticOnNhd ℝ h D)
    {μ : ℝ} (hconv : IsUniformlyConvexOn h D μ)
    (hgrad : ∀ I ∈ K, gradient h I ≠ 0)
    (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) :
    (∃ U : Set (EuclideanSpace ℝ ι), ∃ g₀ δ : ℝ,
      IsOpen U ∧ K ⊆ U ∧ U ⊆ D ∧ IsSteepOn h D U g₀ μ δ 1) ∧
    (∀ θ₀ : EuclideanSpace ℝ ι, ∀ I₀ ∈ K,
      ∃ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        γ 0 = (θ₀, I₀) ∧
        ∀ t : ℝ,
          (γ t).2 ∈ D ∧
          HasDerivAt γ
            ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
              (perturbedHamiltonian h f 0) (γ t)) t ∧
          ‖(γ t).2 - I₀‖ = 0) ∧
    (∀ T : ℝ, 0 ≤ T →
      ∀ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        (γ 0).2 ∈ K →
        (∀ t ∈ Set.Icc (-T) T,
          HasDerivAt γ
            ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
              (perturbedHamiltonian h f 0) (γ t)) t) →
        ∀ t ∈ Set.Icc (-T) T, (γ t).2 ∈ D ∧ ‖(γ t).2 - (γ 0).2‖ = 0) :=
  ⟨exists_isSteepOn_of_isUniformlyConvexOn hD hK hKD hh hconv hgrad,
    nekhoroshev_unperturbed_eternal_stability hKD⟩

end BaseCases

/-! ### Part B: Under standard Lean axioms, hypothesis-sharpness counterexample (indefinite
quadratic drift) -/

section Sharpness

/-- Resonant trigonometric perturbation $f(\theta, I) = \sin(\theta_0 - \theta_1)$ on the $2$-DOF
phase space $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2) \times
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$. -/
noncomputable def resonantSinPerturbation
    (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (x.1.ofLp 0 - x.1.ofLp 1)

/-- Definitional equation for `Dynamics.resonantSinPerturbation`. -/
lemma resonantSinPerturbation_def
    (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    resonantSinPerturbation x = Real.sin (x.1.ofLp 0 - x.1.ofLp 1) := rfl

/-- Evaluation of `Dynamics.resonantSinPerturbation` at a pair $(\theta, I)$. -/
@[simp, grind =]
lemma resonantSinPerturbation_apply (θ I : EuclideanSpace ℝ (Fin 2)) :
    resonantSinPerturbation (θ, I) = Real.sin (θ.ofLp 0 - θ.ofLp 1) := rfl

/-- `Dynamics.resonantSinPerturbation` is $2\pi\mathbb{Z}^2$-periodic in the angle coordinate. -/
theorem isAnglePeriodic_resonantSinPerturbation :
    IsAnglePeriodic resonantSinPerturbation := by
  rw [isAnglePeriodic_iff]
  intro θ I k
  rw [resonantSinPerturbation_apply, resonantSinPerturbation_apply]
  have harg : (θ + twoPiLatticeVec k).ofLp 0 - (θ + twoPiLatticeVec k).ofLp 1 =
      (θ.ofLp 0 - θ.ofLp 1) + ((k 0 - k 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [PiLp.add_apply, twoPiLatticeVec_ofLp, Int.cast_sub]
    ring
  rw [harg, Real.sin_add_int_mul_two_pi]

/-- `Dynamics.resonantSinPerturbation` is globally real-analytic on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2) \times
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$. -/
theorem analyticOnNhd_resonantSinPerturbation :
    AnalyticOnNhd ℝ resonantSinPerturbation Set.univ := by
  intro x _
  let L : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _) -
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
  have hfun : resonantSinPerturbation = fun y ↦ Real.sin (L y) :=
    funext fun y ↦ by rw [resonantSinPerturbation_def]; rfl
  rw [hfun]
  exact (Real.analyticAt_sin (x := L x)).comp (L.analyticAt x)

/-- Exact resonant drifting orbit
$\gamma_\varepsilon(t) = ((t - \frac{1}{2}\varepsilon t^2, t - \frac{1}{2}\varepsilon t^2),
(1 - \varepsilon t, -1 + \varepsilon t))$ for the perturbed indefinite quadratic Hamiltonian
$H_\varepsilon(\theta, I) = \frac{1}{2}(I_0^2 - I_1^2) + \varepsilon\sin(\theta_0 - \theta_1)$. -/
noncomputable def indefiniteQuadraticDriftOrbit (ε t : ℝ) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (WithLp.toLp 2 ![t - (1 / 2 : ℝ) * ε * t ^ 2, t - (1 / 2 : ℝ) * ε * t ^ 2],
   WithLp.toLp 2 ![1 - ε * t, -1 + ε * t])

/-- Definitional equation for `Dynamics.indefiniteQuadraticDriftOrbit`. -/
lemma indefiniteQuadraticDriftOrbit_def (ε t : ℝ) :
    indefiniteQuadraticDriftOrbit ε t =
      (WithLp.toLp 2 ![t - (1 / 2 : ℝ) * ε * t ^ 2, t - (1 / 2 : ℝ) * ε * t ^ 2],
       WithLp.toLp 2 ![1 - ε * t, -1 + ε * t]) := rfl

/-- At time $t = 0$, `Dynamics.indefiniteQuadraticDriftOrbit` starts at $(0, (1, -1))$. -/
@[simp, grind =]
lemma indefiniteQuadraticDriftOrbit_zero (ε : ℝ) :
    indefiniteQuadraticDriftOrbit ε 0 = (0, WithLp.toLp 2 ![1, -1]) := by
  rw [indefiniteQuadraticDriftOrbit_def]
  refine Prod.ext ?_ ?_
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp

/-- Along `Dynamics.indefiniteQuadraticDriftOrbit`, the action displacement from $t = 0$ grows
linearly at exact Euclidean rate $\sqrt{2}\,|\varepsilon|\,|t|$. -/
theorem norm_snd_indefiniteQuadraticDriftOrbit_sub (ε t : ℝ) :
    ‖(indefiniteQuadraticDriftOrbit ε t).2 - (indefiniteQuadraticDriftOrbit ε 0).2‖ =
      Real.sqrt 2 * |ε| * |t| := by
  have hsq :
      ‖(indefiniteQuadraticDriftOrbit ε t).2 - (indefiniteQuadraticDriftOrbit ε 0).2‖ ^ 2 =
        (Real.sqrt 2 * |ε| * |t|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, indefiniteQuadraticDriftOrbit_def,
      indefiniteQuadraticDriftOrbit_zero]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs, sq_abs]
    ring
  have hnonneg : 0 ≤ Real.sqrt 2 * |ε| * |t| := by positivity
  nlinarith [norm_nonneg
    ((indefiniteQuadraticDriftOrbit ε t).2 - (indefiniteQuadraticDriftOrbit ε 0).2), hsq]

private lemma hamiltonianVectorField_indefiniteQuadratic_resonantSin (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
      (perturbedHamiltonian indefiniteQuadratic resonantSinPerturbation ε) x =
      (WithLp.toLp 2 ![x.2.ofLp 0, -x.2.ofLp 1],
       WithLp.toLp 2 ![-(ε * Real.cos (x.1.ofLp 0 - x.1.ofLp 1)),
         ε * Real.cos (x.1.ofLp 0 - x.1.ofLp 1)]) := by
  let a : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![ε * Real.cos (x.1.ofLp 0 - x.1.ofLp 1),
      -(ε * Real.cos (x.1.ofLp 0 - x.1.ofLp 1))]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x.2.ofLp 0, -x.2.ofLp 1]
  have hH_h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      indefiniteQuadratic y.2) ((innerSL ℝ b).comp (ContinuousLinearMap.snd ℝ _ _)) x :=
    (hasFDerivAt_indefiniteQuadratic x.2).comp x hasFDerivAt_snd
  let L : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _) -
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
  have hH_f : HasFDerivAt resonantSinPerturbation
      (Real.cos (x.1.ofLp 0 - x.1.ofLp 1) • L) x := by
    have hfun : resonantSinPerturbation = fun y ↦ Real.sin (L y) :=
      funext fun y ↦ by rw [resonantSinPerturbation_def]; rfl
    rw [hfun]
    have hcomp := (Real.hasDerivAt_sin (L x)).comp_hasFDerivAt x L.hasFDerivAt
    exact hcomp
  have hH_tot : HasFDerivAt (perturbedHamiltonian indefiniteQuadratic resonantSinPerturbation ε)
      ((innerSL ℝ a).coprod (innerSL ℝ b)) x := by
    have hfun : perturbedHamiltonian indefiniteQuadratic resonantSinPerturbation ε =
        fun y ↦ indefiniteQuadratic y.2 + ε * resonantSinPerturbation y :=
      funext fun y ↦ perturbedHamiltonian_def _ _ _ y
    rw [hfun]
    convert hH_h.add (hH_f.const_mul ε) using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.coprod_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', smul_apply,
      sub_apply, smul_eq_mul, innerSL_apply_apply,
      EuclideanSpace.proj, PiLp.proj_apply, PiLp.inner_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial, a, b, L]
    ring
  have hvec := TauCeti.stdSymplecticForm_hamiltonianVectorField
    (V := EuclideanSpace ℝ (Fin 2)) hH_tot
  rw [hvec]
  refine Prod.ext rfl ?_
  ext i; fin_cases i <;> simp [a]

/-- For every $\varepsilon, t \in \mathbb{R}$, `Dynamics.indefiniteQuadraticDriftOrbit` is an exact
global integral curve of the perturbed indefinite quadratic Hamiltonian
$H_\varepsilon(\theta, I) = \frac{1}{2}(I_0^2 - I_1^2) + \varepsilon\sin(\theta_0 - \theta_1)$. -/
theorem hasDerivAt_indefiniteQuadraticDriftOrbit (ε t : ℝ) :
    HasDerivAt (indefiniteQuadraticDriftOrbit ε)
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
        (perturbedHamiltonian indefiniteQuadratic resonantSinPerturbation ε)
        (indefiniteQuadraticDriftOrbit ε t)) t := by
  rw [hamiltonianVectorField_indefiniteQuadratic_resonantSin]
  have hcos : Real.cos ((indefiniteQuadraticDriftOrbit ε t).1.ofLp 0 -
      (indefiniteQuadraticDriftOrbit ε t).1.ofLp 1) = 1 := by
    rw [indefiniteQuadraticDriftOrbit_def]
    simp
  rw [hcos, mul_one]
  have hθ_coord : HasDerivAt (fun s : ℝ ↦ s - (1 / 2 : ℝ) * ε * s ^ 2) (1 - ε * t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id' t
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (t + t) t := by
      have hm := (hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)
      simpa only [sq, one_mul, mul_one] using hm
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ε * s ^ 2)
        ((1 / 2 : ℝ) * ε * (t + t)) t :=
      hsq.const_mul ((1 / 2 : ℝ) * ε)
    convert h1.fun_sub h2 using 1
    ring
  have hI0 : HasDerivAt (fun s : ℝ ↦ 1 - ε * s) (-ε) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul ε)
    convert h using 1; ring
  have hI1 : HasDerivAt (fun s : ℝ ↦ -1 + ε * s) ε t := by
    have h := (hasDerivAt_const t (-1 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul ε)
    convert h using 1; ring
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hfst_eq : (fun s : ℝ ↦
      (WithLp.toLp 2 ![s - (1 / 2 : ℝ) * ε * s ^ 2, s - (1 / 2 : ℝ) * ε * s ^ 2] :
        EuclideanSpace ℝ (Fin 2))) =
      fun s : ℝ ↦ (s - (1 / 2 : ℝ) * ε * s ^ 2) • u := by
    ext s i; fin_cases i <;> simp [u]
  have hfst : HasDerivAt
      (fun s : ℝ ↦
        (WithLp.toLp 2 ![s - (1 / 2 : ℝ) * ε * s ^ 2, s - (1 / 2 : ℝ) * ε * s ^ 2] :
          EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![(indefiniteQuadraticDriftOrbit ε t).2.ofLp 0,
        -(indefiniteQuadraticDriftOrbit ε t).2.ofLp 1]) t := by
    rw [hfst_eq]
    convert hθ_coord.smul_const u using 1
    ext i; fin_cases i <;> simp [u, indefiniteQuadraticDriftOrbit_def]; ring
  have hsnd_eq : (fun s : ℝ ↦
      (WithLp.toLp 2 ![1 - ε * s, -1 + ε * s] : EuclideanSpace ℝ (Fin 2))) =
      fun s : ℝ ↦ (1 - ε * s) • e₀ + (-1 + ε * s) • e₁ := by
    ext s i; fin_cases i <;> simp [e₀, e₁]
  have hsnd : HasDerivAt
      (fun s : ℝ ↦ (WithLp.toLp 2 ![1 - ε * s, -1 + ε * s] : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![-ε, ε]) t := by
    rw [hsnd_eq]
    convert (hI0.smul_const e₀).fun_add (hI1.smul_const e₁) using 1
    ext i; fin_cases i <;> simp [e₀, e₁]
  exact hfst.prodMk hsnd

/-- Sharpness of Nekhoroshev's steepness hypothesis: the indefinite quadratic Hamiltonian
$h(I_0, I_1) = \frac{1}{2}(I_0^2 - I_1^2)$ with resonant perturbation
$f(\theta, I) = \sin(\theta_0 - \theta_1)$ on $D = B((1, -1), 1)$ and $K = \{(1, -1)\}$ satisfies
every real-analyticity, periodicity, nonvanishing-gradient, and Kolmogorov non-degeneracy
hypothesis of Nekhoroshev's theorem, fails steepness on every subset $S \supseteq K$ for all
parameters, and for every $(a, b, c, T_0, R_0, \varepsilon_0)$ admits exact drifting orbits for all
sufficiently small $\varepsilon > 0$ that violate the exponential stability estimate. -/
theorem not_nekhoroshev_without_steepness :
    let I₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball I₀ 1
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {I₀}
    IsOpen D ∧ IsCompact K ∧ K ⊆ D ∧
      AnalyticOnNhd ℝ indefiniteQuadratic D ∧
      (∀ I ∈ D, gradient indefiniteQuadratic I ≠ 0) ∧
      (∀ I ∈ D, IsKolmogorovNondegenerate indefiniteQuadratic I) ∧
      IsAnglePeriodic resonantSinPerturbation ∧
      IsAnglePeriodicOn resonantSinPerturbation D ∧
      AnalyticOnNhd ℝ resonantSinPerturbation (Set.univ ×ˢ D) ∧
      (∀ S : Set (EuclideanSpace ℝ (Fin 2)), K ⊆ S →
        ¬ ∃ g₀ C δ α : ℝ, IsSteepOn indefiniteQuadratic D S g₀ C δ α) ∧
      ∀ a b c T₀ R₀ ε₀ : ℝ,
        0 < a → 0 < b → 0 < c → 0 < T₀ → 0 < R₀ → 0 < ε₀ →
        ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ ε₀ ∧
          ∀ ε ∈ Set.Ioo 0 ε₁,
            let T : ℝ := (2 * Real.sqrt 2 * ε)⁻¹
            0 ≤ T ∧ T ≤ T₀ * Real.exp (c * |ε| ^ (-a)) ∧
            (indefiniteQuadraticDriftOrbit ε 0).2 ∈ K ∧
            (∀ t ∈ Set.Icc (-T) T,
              (indefiniteQuadraticDriftOrbit ε t).2 ∈ D ∧
              HasDerivAt (indefiniteQuadraticDriftOrbit ε)
                ((TauCeti.stdSymplecticForm
                  (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
                  (perturbedHamiltonian indefiniteQuadratic resonantSinPerturbation ε)
                  (indefiniteQuadraticDriftOrbit ε t)) t) ∧
            ‖(indefiniteQuadraticDriftOrbit ε T).2 -
              (indefiniteQuadraticDriftOrbit ε 0).2‖ = 1 / 2 ∧
            R₀ * |ε| ^ b < 1 / 2 := by
  intro I₀ D K
  have hI₀_norm : ‖I₀‖ = Real.sqrt 2 := by
    have hsq : ‖I₀‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [I₀]
    rw [← Real.sqrt_sq (norm_nonneg I₀), hsq]
  have hgrad_ne : ∀ I ∈ D, gradient indefiniteQuadratic I ≠ 0 := by
    intro I hI h0
    have hI0 : I = 0 := by
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp i) h0
      rw [gradient_indefiniteQuadratic] at hi
      fin_cases i <;> simp at hi ⊢ <;> linarith
    have hlt : ‖I - I₀‖ < 1 := by simpa [D, Metric.mem_ball, dist_eq_norm] using hI
    rw [hI0, zero_sub, norm_neg, hI₀_norm] at hlt
    have hsq : (Real.sqrt 2) ^ 2 < 1 ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    norm_num at hsq
  have hnot_steep : ∀ S : Set (EuclideanSpace ℝ (Fin 2)), K ⊆ S →
      ¬ ∃ g₀ C δ α : ℝ, IsSteepOn indefiniteQuadratic D S g₀ C δ α := by
    rintro S hKS ⟨g₀, C, δ, α, hs⟩
    exact not_isSteepOn_indefiniteQuadratic (hKS (mem_singleton I₀)) g₀ C δ α hs
  refine ⟨Metric.isOpen_ball, isCompact_singleton,
    singleton_subset_iff.mpr (Metric.mem_ball_self zero_lt_one),
    analyticOnNhd_indefiniteQuadratic.mono (subset_univ D),
    hgrad_ne,
    fun I _ ↦ isKolmogorovNondegenerate_indefiniteQuadratic I,
    isAnglePeriodic_resonantSinPerturbation,
    isAnglePeriodic_resonantSinPerturbation.isAnglePeriodicOn D,
    analyticOnNhd_resonantSinPerturbation.mono (subset_univ _),
    hnot_steep, ?_⟩
  intro a b c T₀ R₀ ε₀ ha hb hc hT₀ hR₀ hε₀
  have hM_pos : 0 < (2 * Real.sqrt 2)⁻¹ := by positivity
  obtain ⟨ε₁, hε₁_pos, _, hε₁⟩ := exists_pos_mul_rpow_le_exp ha hc hT₀ hM_pos 1
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ :=
    exists_pos_mul_rpow_lt hb hR₀ (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨min (min ε₀ ε₁) ε₂, lt_min (lt_min hε₀ hε₁_pos) hε₂_pos,
    (min_le_left _ _).trans (min_le_left _ _), fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt_ε₁ : ε < ε₁ := lt_of_lt_of_le hε.2 ((min_le_left _ _).trans (min_le_right _ _))
  have hε_lt_ε₂ : ε < ε₂ := lt_of_lt_of_le hε.2 (min_le_right _ _)
  intro T
  have hT_pos : 0 < T := by positivity
  have hT_eq : T = (2 * Real.sqrt 2)⁻¹ * ε ^ (-(1 : ℕ) : ℝ) := by
    rw [Nat.cast_one, Real.rpow_neg_one, ← mul_inv]
  have hT_le : T ≤ T₀ * Real.exp (c * |ε| ^ (-a)) := by
    rw [abs_of_pos hε_pos, hT_eq]
    exact hε₁ ε hε_pos hε_lt_ε₁
  have hval : Real.sqrt 2 * ε * T = 1 / 2 := by
    dsimp only [T]
    field_simp [hε_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  refine ⟨hT_pos.le, hT_le, ?_, ?_, ?_, ?_⟩
  · rw [indefiniteQuadraticDriftOrbit_zero]
    exact mem_singleton I₀
  · intro t ht
    refine ⟨?_, hasDerivAt_indefiniteQuadraticDriftOrbit ε t⟩
    have hnorm : ‖(indefiniteQuadraticDriftOrbit ε t).2 - I₀‖ = Real.sqrt 2 * ε * |t| := by
      have hsub := norm_snd_indefiniteQuadraticDriftOrbit_sub ε t
      rw [indefiniteQuadraticDriftOrbit_zero, abs_of_pos hε_pos] at hsub
      exact hsub
    have habs_t : |t| ≤ T := abs_le.mpr ht
    have hle_half : ‖(indefiniteQuadraticDriftOrbit ε t).2 - I₀‖ ≤ 1 / 2 := by
      rw [hnorm]
      calc
        Real.sqrt 2 * ε * |t| ≤ Real.sqrt 2 * ε * T :=
          mul_le_mul_of_nonneg_left habs_t (by positivity)
        _ = 1 / 2 := hval
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  · have hnormT := norm_snd_indefiniteQuadraticDriftOrbit_sub ε T
    rw [abs_of_pos hε_pos, abs_of_pos hT_pos, hval] at hnormT
    exact hnormT
  · rw [abs_of_pos hε_pos]
    exact hε₂ ε hε_pos hε_lt_ε₂

end Sharpness

/-! ### Part C: Canonical Nekhoroshev exponential stability `megatheorem` pillar -/

section Pillar

/-- Nekhoroshev's exponential action-stability theorem: for a real-analytic unperturbed Hamiltonian
$h$ on an open action domain $D$ that is Nekhoroshev steep on an open neighborhood $U$ of a compact
subset $K$ ($K \subseteq U \subseteq D$), and any real-analytic perturbation $f$ on
$\mathbb{R}^\iota \times D$ that is $2\pi\mathbb{Z}^\iota$-periodic in the angle coordinate, there
exist positive constants $a, b, c, T_0, R_0, \varepsilon_0 > 0$ such that for all
$0 < |\varepsilon| < \varepsilon_0$, every orbit starting in $\mathbb{R}^\iota \times K$ exists on
$[-T_0\exp(c|\varepsilon|^{-a}), T_0\exp(c|\varepsilon|^{-a})]$ inside $\mathbb{R}^\iota \times D$,
and every Hamiltonian integral curve on $[-T, T]$ ($0 \le T \le T_0\exp(c|\varepsilon|^{-a})$)
starting in $K$ and remaining in $D$ satisfies $\|I(t) - I(0)\| \le R_0 |\varepsilon|^b$. -/
theorem nekhoroshev_exponential_stability
    {ι : Type*} [Fintype ι]
    {D U K : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D) (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hUD : U ⊆ D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : AnalyticOnNhd ℝ h D)
    {g₀ C δ α : ℝ} (hsteep : IsSteepOn h D U g₀ C δ α)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D)
    (hf_an : AnalyticOnNhd ℝ f (Set.univ ×ˢ D)) :
    ∃ a b c T₀ R₀ ε₀ : ℝ,
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < T₀ ∧ 0 < R₀ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        (∀ θ₀ : EuclideanSpace ℝ ι, ∀ I₀ ∈ K,
          ∃ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
            γ 0 = (θ₀, I₀) ∧
            (∀ t ∈ Set.Icc (-(T₀ * Real.exp (c * |ε| ^ (-a))))
                           (T₀ * Real.exp (c * |ε| ^ (-a))),
              (γ t).2 ∈ D ∧
              HasDerivAt γ
                ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
                  (perturbedHamiltonian h f ε) (γ t)) t ∧
              ‖(γ t).2 - I₀‖ ≤ R₀ * |ε| ^ b)) ∧
        (∀ T : ℝ, 0 ≤ T → T ≤ T₀ * Real.exp (c * |ε| ^ (-a)) →
          ∀ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
            (γ 0).2 ∈ K →
            (∀ t ∈ Set.Icc (-T) T,
              (γ t).2 ∈ D ∧
              HasDerivAt γ
                ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
                  (perturbedHamiltonian h f ε) (γ t)) t) →
            ∀ t ∈ Set.Icc (-T) T, ‖(γ t).2 - (γ 0).2‖ ≤ R₀ * |ε| ^ b) :=
  nekhoroshev_exponential_stability_proof hD hU hK hKU hUD hh hsteep hf_per hf_an

end Pillar

/-! ### Part D: Proved `@[megatheorem_corollary]` consequences -/

section Corollaries

/-- Nekhoroshev exponential stability for uniformly convex real-analytic Hamiltonians: if $h$ is
real-analytic and $\mu$-uniformly convex on open $D$ with $\nabla h(I) \ne 0$ on compact
$K \subseteq D$, then every real-analytic perturbation $f$ that is angle-periodic on $D$ obeys
exponential action stability on $(D, K)$. -/
theorem nekhoroshev_of_isUniformlyConvexOn
    {ι : Type*} [Fintype ι]
    {D K : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : AnalyticOnNhd ℝ h D)
    {μ : ℝ} (hconv : IsUniformlyConvexOn h D μ)
    (hgrad : ∀ I ∈ K, gradient h I ≠ 0)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D)
    (hf_an : AnalyticOnNhd ℝ f (Set.univ ×ˢ D)) :
    ∃ a b c T₀ R₀ ε₀ : ℝ,
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < T₀ ∧ 0 < R₀ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        (∀ θ₀ : EuclideanSpace ℝ ι, ∀ I₀ ∈ K,
          ∃ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
            γ 0 = (θ₀, I₀) ∧
            (∀ t ∈ Set.Icc (-(T₀ * Real.exp (c * |ε| ^ (-a))))
                           (T₀ * Real.exp (c * |ε| ^ (-a))),
              (γ t).2 ∈ D ∧
              HasDerivAt γ
                ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
                  (perturbedHamiltonian h f ε) (γ t)) t ∧
              ‖(γ t).2 - I₀‖ ≤ R₀ * |ε| ^ b)) ∧
        (∀ T : ℝ, 0 ≤ T → T ≤ T₀ * Real.exp (c * |ε| ^ (-a)) →
          ∀ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
            (γ 0).2 ∈ K →
            (∀ t ∈ Set.Icc (-T) T,
              (γ t).2 ∈ D ∧
              HasDerivAt γ
                ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
                  (perturbedHamiltonian h f ε) (γ t)) t) →
            ∀ t ∈ Set.Icc (-T) T, ‖(γ t).2 - (γ 0).2‖ ≤ R₀ * |ε| ^ b) := by
  obtain ⟨U, g₀, δ, hU, hKU, hUD, hsteep⟩ :=
    exists_isSteepOn_of_isUniformlyConvexOn hD hK hKD hh hconv hgrad
  exact nekhoroshev_exponential_stability hD hU hK hKU hUD hh hsteep hf_per hf_an

/-- Nekhoroshev exponential stability for the isotropic kinetic Hamiltonian
$h(I) = \frac{1}{2}\|I\|^2$ on any compact subset $K \subseteq \mathbb{R}^\iota \setminus \{0\}$. -/
theorem nekhoroshev_kinetic_compact
    {ι : Type*} [Fintype ι]
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (h0 : (0 : EuclideanSpace ℝ ι) ∉ K)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodic f)
    (hf_an : AnalyticOnNhd ℝ f Set.univ) :
    ∃ a b c T₀ R₀ ε₀ : ℝ,
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < T₀ ∧ 0 < R₀ ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
        (∀ θ₀ : EuclideanSpace ℝ ι, ∀ I₀ ∈ K,
          ∃ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
            γ 0 = (θ₀, I₀) ∧
            (∀ t ∈ Set.Icc (-(T₀ * Real.exp (c * |ε| ^ (-a))))
                           (T₀ * Real.exp (c * |ε| ^ (-a))),
              HasDerivAt γ
                ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
                  (perturbedHamiltonian (kineticHamiltonian (V := EuclideanSpace ℝ ι)) f ε)
                  (γ t)) t ∧
              ‖(γ t).2 - I₀‖ ≤ R₀ * |ε| ^ b)) ∧
        (∀ T : ℝ, 0 ≤ T → T ≤ T₀ * Real.exp (c * |ε| ^ (-a)) →
          ∀ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
            (γ 0).2 ∈ K →
            (∀ t ∈ Set.Icc (-T) T,
              HasDerivAt γ
                ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
                  (perturbedHamiltonian (kineticHamiltonian (V := EuclideanSpace ℝ ι)) f ε)
                  (γ t)) t) →
            ∀ t ∈ Set.Icc (-T) T, ‖(γ t).2 - (γ 0).2‖ ≤ R₀ * |ε| ^ b) := by
  have hgrad : ∀ I ∈ K, gradient (kineticHamiltonian (V := EuclideanSpace ℝ ι)) I ≠ 0 := by
    intro I hI hI0
    rw [gradient_kineticHamiltonian] at hI0
    exact h0 (hI0 ▸ hI)
  obtain ⟨a, b, c, T₀, R₀, ε₀, ha, hb, hc, hT₀, hR₀, hε₀, hstab⟩ :=
    nekhoroshev_of_isUniformlyConvexOn isOpen_univ hK (subset_univ K)
      analyticOnNhd_kineticHamiltonian isUniformlyConvexOn_kineticHamiltonian hgrad
      (hf_per.isAnglePeriodicOn Set.univ) (hf_an.mono (subset_univ _))
  refine ⟨a, b, c, T₀, R₀, ε₀, ha, hb, hc, hT₀, hR₀, hε₀,
    fun ε hε_pos hε_lt ↦ ?_⟩
  rcases hstab ε hε_pos hε_lt with ⟨hex, hconf⟩
  refine ⟨fun θ₀ I₀ hI₀ ↦ ?_, fun T hT hTle γ hγ0 hγ t ht ↦
    hconf T hT hTle γ hγ0 (fun u hu ↦ ⟨mem_univ _, hγ u hu⟩) t ht⟩
  obtain ⟨γ, hγ0, hγ⟩ := hex θ₀ I₀ hI₀
  exact ⟨γ, hγ0, fun t ht ↦ ⟨(hγ t ht).2.1, (hγ t ht).2.2⟩⟩

/-- Super-polynomial action stability of every algebraic order: under the hypotheses of
Nekhoroshev's theorem (with steepness on an open neighborhood $U$ satisfying
$K \subseteq U \subseteq D$ and angle-periodicity of $f$ on $D$), for every order $N \in \mathbb{N}$
and tolerance $\eta > 0$, there exists $\varepsilon_1 > 0$ such that for all
$0 < |\varepsilon| < \varepsilon_1$, every initial condition in $\mathbb{R}^\iota \times K$ admits a
Hamiltonian integral curve on $[-|\varepsilon|^{-N}, |\varepsilon|^{-N}]$ in
$\mathbb{R}^\iota \times D$ with action drift at most $\eta$, and every integral curve on
$[-|\varepsilon|^{-N}, |\varepsilon|^{-N}]$ starting in $K$ and remaining in $D$ satisfies
$\|I(t) - I(0)\| \le \eta$. -/
theorem nekhoroshev_superpolynomial_stability
    {ι : Type*} [Fintype ι]
    {D U K : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D) (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hUD : U ⊆ D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : AnalyticOnNhd ℝ h D)
    {g₀ C δ α : ℝ} (hsteep : IsSteepOn h D U g₀ C δ α)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D)
    (hf_an : AnalyticOnNhd ℝ f (Set.univ ×ˢ D))
    (N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧
      ∀ ε : ℝ, 0 < |ε| → |ε| < ε₁ →
        (∀ θ₀ : EuclideanSpace ℝ ι, ∀ I₀ ∈ K,
          ∃ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
            γ 0 = (θ₀, I₀) ∧
            (∀ t ∈ Set.Icc (-(|ε| ^ (-(N : ℝ)))) (|ε| ^ (-(N : ℝ))),
              (γ t).2 ∈ D ∧
              HasDerivAt γ
                ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
                  (perturbedHamiltonian h f ε) (γ t)) t ∧
              ‖(γ t).2 - I₀‖ ≤ η)) ∧
        (∀ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
          (γ 0).2 ∈ K →
          (∀ t ∈ Set.Icc (-(|ε| ^ (-(N : ℝ)))) (|ε| ^ (-(N : ℝ))),
            (γ t).2 ∈ D ∧
            HasDerivAt γ
              ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
                (perturbedHamiltonian h f ε) (γ t)) t) →
          ∀ t ∈ Set.Icc (-(|ε| ^ (-(N : ℝ)))) (|ε| ^ (-(N : ℝ))),
            ‖(γ t).2 - (γ 0).2‖ ≤ η) := by
  obtain ⟨a, b, c, T₀, R₀, ε₀, ha, hb, hc, hT₀, hR₀, hε₀, hstab⟩ :=
    nekhoroshev_exponential_stability hD hU hK hKU hUD hh hsteep hf_per hf_an
  obtain ⟨ε_exp, hε_exp_pos, _, hε_exp⟩ :=
    exists_pos_mul_rpow_le_exp ha hc hT₀ zero_lt_one N
  obtain ⟨ε_rad, hε_rad_pos, hε_rad⟩ := exists_pos_mul_rpow_lt hb hR₀ hη
  refine ⟨min (min ε₀ ε_exp) ε_rad, lt_min (lt_min hε₀ hε_exp_pos) hε_rad_pos,
    fun ε hε_pos hε_lt ↦ ?_⟩
  have hε_lt_ε₀ : |ε| < ε₀ :=
    lt_of_lt_of_le hε_lt ((min_le_left _ _).trans (min_le_left _ _))
  have hε_lt_exp : |ε| < ε_exp :=
    lt_of_lt_of_le hε_lt ((min_le_left _ _).trans (min_le_right _ _))
  have hε_lt_rad : |ε| < ε_rad := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hT_le : |ε| ^ (-(N : ℝ)) ≤ T₀ * Real.exp (c * |ε| ^ (-a)) := by
    simpa only [one_mul] using hε_exp |ε| hε_pos hε_lt_exp
  have hR_le : R₀ * |ε| ^ b ≤ η := (hε_rad |ε| hε_pos hε_lt_rad).le
  rcases hstab ε hε_pos hε_lt_ε₀ with ⟨hex, hconf⟩
  refine ⟨fun θ₀ I₀ hI₀ ↦ ?_, fun γ hγ0 hγ t ht ↦
    (hconf (|ε| ^ (-(N : ℝ))) (Real.rpow_pos_of_pos hε_pos _).le hT_le γ hγ0 hγ t ht).trans
      hR_le⟩
  obtain ⟨γ, hγ0, hγ⟩ := hex θ₀ I₀ hI₀
  refine ⟨γ, hγ0, fun t ht ↦ ?_⟩
  have ht' : t ∈ Set.Icc (-(T₀ * Real.exp (c * |ε| ^ (-a))))
      (T₀ * Real.exp (c * |ε| ^ (-a))) :=
    ⟨(neg_le_neg hT_le).trans ht.1, ht.2.trans hT_le⟩
  rcases hγ t ht' with ⟨hmem, hderiv, hbound⟩
  exact ⟨hmem, hderiv, hbound.trans hR_le⟩

end Corollaries

end Dynamics
