module

public import PaperLib.Dynamics.Hamiltonian.ActionAngle
public import PaperLib.Dynamics.Hamiltonian.Diophantine

import PaperLib.Dynamics.Hamiltonian.KamTorusBridge
import PaperLib.Meta.Megatheorem
import PaperLib.Dynamics.Hamiltonian.SmoothKam
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# KAM Persistence of Diophantine Lagrangian Invariant Tori

Canonical missing-pillar megatheorems, proved corollaries, (under standard Lean axioms) unperturbed
base-case
witnesses, and (under standard Lean axioms) hypothesis-sharpness counterexamples for
Kolmogorov--Arnold--Moser (KAM)
persistence of Diophantine Lagrangian invariant tori in nearly integrable Hamiltonian systems.

## Main declarations

- `Dynamics.kam_unperturbed_base`, `Dynamics.kam_unperturbed_kinetic_one_sqrt_two`,
  `Dynamics.kam_unperturbed_rescaled_kinetic_witness`: proved under standard Lean axioms,
  unperturbed ($\varepsilon = 0$)
  base-case witnesses, including two-degree-of-freedom kinetic and rescaled kinetic models at
  $I_0 = (1, \sqrt{2})$.
- `Dynamics.diophantineLinearHamiltonian`, `Dynamics.linearDriftPerturbation`,
  `Dynamics.not_kam_without_nondegeneracy`: pure-counterexample under standard Lean axioms
  demonstrating sharpness of
  Kolmogorov non-degeneracy for every $\delta > 0$ and $\varepsilon \ne 0$.
- `Dynamics.resonantCosPerturbation`, `Dynamics.not_kam_without_diophantine`: pure-counterexample in
  standard Lean axioms demonstrating sharpness of the Diophantine nonresonance hypothesis for
  every
  $\delta \in (0, 1]$ and $\varepsilon \ne 0$.
- `Dynamics.kam_analytic_invariant_torus`: canonical real-analytic KAM persistence megatheorem
  (Kolmogorov 1954; Arnold 1963).
- `Dynamics.kam_smooth_invariant_torus`: canonical smooth ($C^\infty$) KAM persistence megatheorem
  (Moser 1962; Pöschel 1982; Salamon 2004).
- `Dynamics.kam_analytic_exists_embedded_invariant_torus`,
  `Dynamics.kam_smooth_exists_embedded_invariant_torus`,
  `Dynamics.kam_analytic_kinetic_one_sqrt_two`, `Dynamics.kam_smooth_kinetic_one_sqrt_two`,
  `Dynamics.kam_analytic_rescaled_kinetic_one_sqrt_two`,
  `Dynamics.kam_smooth_rescaled_kinetic_one_sqrt_two`,
  `Dynamics.kam_analytic_exists_eternal_action_confined_orbit`,
  `Dynamics.kam_smooth_exists_eternal_action_confined_orbit`: proved `@[megatheorem_corollary]`
  consequences providing embedded invariant tori, two-degree-of-freedom kinetic specializations,
  and global Hamiltonian orbits with eternal action confinement and energy conservation.
-/

@[expose] public section

namespace Dynamics

open Set
open scoped InnerProductSpace

/-! ### Part A — Under standard Lean axioms, unperturbed base-case witnesses ($\varepsilon = 0$)
-/

section UnperturbedBase

private lemma gradient_const_mul_kineticHamiltonian {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] (c : ℝ) (I : V) :
    gradient (fun x : V ↦ c * kineticHamiltonian x) I = c • I := by
  have hg : HasGradientAt (fun x : V ↦ c * kineticHamiltonian x) (c • I) I := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (hasFDerivAt_kineticHamiltonian I).const_mul c using 1
    exact ContinuousLinearMap.ext fun v ↦ by simp
  exact hg.gradient

/-- Under standard Lean axioms, unperturbed ($\varepsilon = 0$) KAM base case: for any action
Hamiltonian $h$, any
perturbation $f$, any action $I_0 \in D$, and any tolerance $\delta > 0$, the zero deformations
$(u, v) = (0, 0)$ are globally real-analytic and $C^\infty$ and form a $\delta$-close Lagrangian
quasiperiodic invariant torus of $H_0(\theta, I) = h(I)$ at $I_0$ with frequency $\nabla h(I_0)$. -/
theorem kam_unperturbed_base
    {ι : Type*} [Fintype ι]
    {D : Set (EuclideanSpace ℝ ι)}
    {h : EuclideanSpace ℝ ι → ℝ}
    {I₀ : EuclideanSpace ℝ ι} (hI₀ : I₀ ∈ D)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    {δ : ℝ} (hδ : 0 < δ) :
    AnalyticOnNhd ℝ (0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) Set.univ ∧
      ContDiff ℝ (⊤ : ℕ∞) (0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) ∧
      IsQuasiperiodicInvariantTorus (perturbedHamiltonian h f 0) D I₀
        (gradient h I₀) δ 0 0 := by
  refine ⟨fun _ _ ↦ analyticAt_const, contDiff_const, ?_⟩
  rw [perturbedHamiltonian_zero]
  exact isQuasiperiodicInvariantTorus_unperturbed h hI₀ hδ

/-- Explicit two-degree-of-freedom witness under standard Lean axioms for the isotropic kinetic
Hamiltonian at
$I_0 = (1, \sqrt{2})$ on $\mathbb{R}^2$: all real-analytic and smooth KAM hypotheses hold
(with $(\frac{1}{2}, 1)$-Diophantine frequency $(1, \sqrt{2})$), and at $\varepsilon = 0$ the flat
torus $(u, v) = (0, 0)$ is a $\delta$-close Lagrangian quasiperiodic invariant torus for every
perturbation $f$ and every $\delta > 0$. -/
theorem kam_unperturbed_kinetic_one_sqrt_two :
    AnalyticOnNhd ℝ (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2))) Set.univ ∧
      ContDiffOn ℝ (⊤ : ℕ∞)
        (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2))) Set.univ ∧
      IsKolmogorovNondegenerate (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2)))
        (WithLp.toLp 2 ![1, Real.sqrt 2]) ∧
      IsDiophantineVector
        (gradient (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2)))
          (WithLp.toLp 2 ![1, Real.sqrt 2])).ofLp (1 / 2) 1 ∧
      ∀ (f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ)
        (δ : ℝ), 0 < δ →
        IsQuasiperiodicInvariantTorus
          (perturbedHamiltonian (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2))) f 0)
          Set.univ (WithLp.toLp 2 ![1, Real.sqrt 2])
          (gradient (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2)))
            (WithLp.toLp 2 ![1, Real.sqrt 2]))
          δ 0 0 := by
  refine ⟨analyticOnNhd_kineticHamiltonian, contDiff_kineticHamiltonian.contDiffOn,
    isKolmogorovNondegenerate_kineticHamiltonian _, ?_, fun f δ hδ ↦ ?_⟩
  · rw [gradient_kineticHamiltonian]
    exact isDiophantineVector_one_sqrt_two
  · exact (kam_unperturbed_base (mem_univ _) hδ).2.2

/-- Second nontrivial two-degree-of-freedom witness under standard Lean axioms: for any nonzero
scalar $c \ne 0$,
the rescaled kinetic Hamiltonian $h_c(I) = \frac{c}{2}\|I\|^2$ is globally real-analytic,
$C^\infty$, and Kolmogorov non-degenerate at $I_0 = (1, \sqrt{2})$, has
$(\frac{|c|}{2}, 1)$-Diophantine frequency $c(1, \sqrt{2})$, and admits the exact real-analytic
and $C^\infty$ unperturbed invariant torus $(u, v) = (0, 0)$ at $\varepsilon = 0$. -/
theorem kam_unperturbed_rescaled_kinetic_witness {c : ℝ} (hc : c ≠ 0) :
    AnalyticOnNhd ℝ (fun I : EuclideanSpace ℝ (Fin 2) ↦ c * kineticHamiltonian I) Set.univ ∧
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun I : EuclideanSpace ℝ (Fin 2) ↦ c * kineticHamiltonian I) Set.univ ∧
      IsKolmogorovNondegenerate (fun I : EuclideanSpace ℝ (Fin 2) ↦ c * kineticHamiltonian I)
        (WithLp.toLp 2 ![1, Real.sqrt 2]) ∧
      IsDiophantineVector
        (gradient (fun I : EuclideanSpace ℝ (Fin 2) ↦ c * kineticHamiltonian I)
          (WithLp.toLp 2 ![1, Real.sqrt 2])).ofLp (|c| * (1 / 2)) 1 ∧
      ∀ (f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ)
        (δ : ℝ), 0 < δ →
        AnalyticOnNhd ℝ
            (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) Set.univ ∧
          ContDiff ℝ (⊤ : ℕ∞)
            (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∧
          IsQuasiperiodicInvariantTorus
            (perturbedHamiltonian
              (fun I : EuclideanSpace ℝ (Fin 2) ↦ c * kineticHamiltonian I) f 0)
            Set.univ (WithLp.toLp 2 ![1, Real.sqrt 2])
            (gradient (fun I : EuclideanSpace ℝ (Fin 2) ↦ c * kineticHamiltonian I)
              (WithLp.toLp 2 ![1, Real.sqrt 2]))
            δ 0 0 := by
  refine ⟨analyticOnNhd_const.mul analyticOnNhd_kineticHamiltonian,
    (contDiff_const.mul contDiff_kineticHamiltonian).contDiffOn,
    (isKolmogorovNondegenerate_kineticHamiltonian _).const_mul hc, ?_,
    fun f δ hδ ↦ kam_unperturbed_base (mem_univ _) hδ⟩
  rw [gradient_const_mul_kineticHamiltonian]
  exact isDiophantineVector_one_sqrt_two.smul hc

end UnperturbedBase

/-! ### Part B — Under standard Lean axioms, hypothesis-sharpness counterexamples -/

section SharpnessCounterexamples

/-- The linear action Hamiltonian $h(I) = \langle (1, \sqrt{2}), I \rangle$ on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$, whose frequency vector is
$(\frac{1}{2}, 1)$-Diophantine everywhere while its Hessian vanishes identically. -/
noncomputable def diophantineLinearHamiltonian (I : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪WithLp.toLp 2 ![1, Real.sqrt 2], I⟫_ℝ

/-- Definitional equation for `Dynamics.diophantineLinearHamiltonian`. -/
lemma diophantineLinearHamiltonian_def (I : EuclideanSpace ℝ (Fin 2)) :
    diophantineLinearHamiltonian I = ⟪WithLp.toLp 2 ![1, Real.sqrt 2], I⟫_ℝ := rfl

/-- The Euclidean gradient of `Dynamics.diophantineLinearHamiltonian` is constantly
$(1, \sqrt{2})$. -/
@[simp, grind =]
theorem gradient_diophantineLinearHamiltonian (I : EuclideanSpace ℝ (Fin 2)) :
    gradient diophantineLinearHamiltonian I = WithLp.toLp 2 ![1, Real.sqrt 2] := by
  have hg : HasGradientAt diophantineLinearHamiltonian (WithLp.toLp 2 ![1, Real.sqrt 2]) I := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![1, Real.sqrt 2])).hasFDerivAt
  exact hg.gradient

/-- `Dynamics.diophantineLinearHamiltonian` is globally real-analytic on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$. -/
theorem analyticOnNhd_diophantineLinearHamiltonian :
    AnalyticOnNhd ℝ diophantineLinearHamiltonian Set.univ := fun I _ ↦
  (innerSL ℝ (WithLp.toLp 2 ![1, Real.sqrt 2])).analyticAt I

/-- `Dynamics.diophantineLinearHamiltonian` is $C^\infty$ on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$. -/
theorem contDiff_diophantineLinearHamiltonian :
    ContDiff ℝ (⊤ : ℕ∞) diophantineLinearHamiltonian :=
  (innerSL ℝ (WithLp.toLp 2 ![1, Real.sqrt 2])).contDiff

/-- `Dynamics.diophantineLinearHamiltonian` fails Kolmogorov non-degeneracy at every action
point $I_0 \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$. -/
theorem not_isKolmogorovNondegenerate_diophantineLinearHamiltonian
    (I₀ : EuclideanSpace ℝ (Fin 2)) :
    ¬ IsKolmogorovNondegenerate diophantineLinearHamiltonian I₀ :=
  not_isKolmogorovNondegenerate_inner (WithLp.toLp 2 ![1, Real.sqrt 2]) I₀

/-- The angle-independent linear action perturbation $f(\theta, I) = I_0$ on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2) \times
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$. -/
def linearDriftPerturbation
    (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x.2.ofLp 0

/-- Definitional equation for `Dynamics.linearDriftPerturbation`. -/
lemma linearDriftPerturbation_def
    (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    linearDriftPerturbation x = x.2.ofLp 0 := rfl

/-- Evaluation of `Dynamics.linearDriftPerturbation` at a pair $(\theta, I)$. -/
@[simp, grind =]
lemma linearDriftPerturbation_apply (θ I : EuclideanSpace ℝ (Fin 2)) :
    linearDriftPerturbation (θ, I) = I.ofLp 0 := rfl

/-- `Dynamics.linearDriftPerturbation` is $2\pi\mathbb{Z}^2$-periodic in the angle variable. -/
theorem isAnglePeriodic_linearDriftPerturbation :
    IsAnglePeriodic linearDriftPerturbation :=
  isAnglePeriodic_comp_snd (fun I : EuclideanSpace ℝ (Fin 2) ↦ I.ofLp 0)

/-- `Dynamics.linearDriftPerturbation` is real-analytic on $\mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem analyticOnNhd_linearDriftPerturbation :
    AnalyticOnNhd ℝ linearDriftPerturbation (Set.univ ×ˢ Set.univ) := fun x _ ↦
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)))).analyticAt x

/-- `Dynamics.linearDriftPerturbation` is $C^\infty$ on $\mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem contDiff_linearDriftPerturbation :
    ContDiff ℝ (⊤ : ℕ∞) linearDriftPerturbation :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)))).contDiff

private lemma perturbedHamiltonian_diophantineLinear_eq (ε : ℝ) :
    perturbedHamiltonian diophantineLinearHamiltonian linearDriftPerturbation ε =
      linearMomentumHamiltonian
        (WithLp.toLp 2 ![1, Real.sqrt 2] + ε • WithLp.toLp 2 ![1, 0]) := by
  ext x
  rw [perturbedHamiltonian_def, linearMomentumHamiltonian_def, diophantineLinearHamiltonian_def,
    linearDriftPerturbation_def, inner_add_left, inner_smul_left]
  congr 1
  simp only [conj_trivial, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, mul_one, mul_zero, add_zero]

/-- Sharpness of Kolmogorov non-degeneracy (under standard Lean axioms): for $h(I) = \langle (1,
\sqrt{2}), I
\rangle$ and `Dynamics.linearDriftPerturbation` at any action point $I_0 \in \mathbb{R}^2$, every
other analytic and smooth KAM hypothesis holds (including $(\frac{1}{2}, 1)$-Diophantine frequency
$(1, \sqrt{2})$), Kolmogorov non-degeneracy fails, and for every $\delta > 0$ and every
$\varepsilon \ne 0$ no $\delta$-close Lagrangian quasiperiodic invariant torus of frequency
$(1, \sqrt{2})$ exists. -/
theorem not_kam_without_nondegeneracy (I₀ : EuclideanSpace ℝ (Fin 2)) :
    AnalyticOnNhd ℝ diophantineLinearHamiltonian Set.univ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) diophantineLinearHamiltonian Set.univ ∧
      IsDiophantineVector (gradient diophantineLinearHamiltonian I₀).ofLp (1 / 2) 1 ∧
      IsAnglePeriodic linearDriftPerturbation ∧
      IsAnglePeriodicOn linearDriftPerturbation Set.univ ∧
      AnalyticOnNhd ℝ linearDriftPerturbation (Set.univ ×ˢ Set.univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) linearDriftPerturbation (Set.univ ×ˢ Set.univ) ∧
      ¬ IsKolmogorovNondegenerate diophantineLinearHamiltonian I₀ ∧
      ∀ (δ ε : ℝ), 0 < δ → ε ≠ 0 →
        ¬ ∃ u v, IsQuasiperiodicInvariantTorus
          (perturbedHamiltonian diophantineLinearHamiltonian linearDriftPerturbation ε)
          Set.univ I₀ (gradient diophantineLinearHamiltonian I₀) δ u v := by
  refine ⟨analyticOnNhd_diophantineLinearHamiltonian,
    contDiff_diophantineLinearHamiltonian.contDiffOn, ?_,
    isAnglePeriodic_linearDriftPerturbation,
    isAnglePeriodic_linearDriftPerturbation.isAnglePeriodicOn Set.univ,
    analyticOnNhd_linearDriftPerturbation,
    contDiff_linearDriftPerturbation.contDiffOn,
    not_isKolmogorovNondegenerate_diophantineLinearHamiltonian I₀, ?_⟩
  · rw [gradient_diophantineLinearHamiltonian]
    exact isDiophantineVector_one_sqrt_two
  · intro δ ε hδ hε ⟨u, v, hT⟩
    rcases isQuasiperiodicInvariantTorus_iff.mp hT with
      ⟨_, _, _, _, _, hbd, _, hflow⟩
    set ω₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, Real.sqrt 2]
    let g : ℝ → ℝ := fun s ↦ (u (s • ω₀)).ofLp 0 - ε * s
    have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
      have h0 := hflow 0 t
      rw [gradient_diophantineLinearHamiltonian, perturbedHamiltonian_diophantineLinear_eq,
        stdSymplecticForm_hamiltonianVectorField_linearMomentumHamiltonian] at h0
      have hfst := (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
        (F := EuclideanSpace ℝ (Fin 2))).comp_hasDerivAt t h0
      have hcoord :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hfst
      have hcoord' : HasDerivAt (fun s : ℝ ↦ s * ω₀.ofLp 0 + (u (s • ω₀)).ofLp 0)
          (ω₀.ofLp 0 + ε) t := by
        convert hcoord using 1
        · ext s
          simp only [Function.comp_apply, torusEmbedding_apply, zero_add, EuclideanSpace.proj,
            PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ω₀]
        · simp only [ContinuousLinearMap.coe_fst', EuclideanSpace.proj, PiLp.proj_apply,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ω₀, Matrix.cons_val_zero, mul_one]
      have hlin : HasDerivAt (fun s : ℝ ↦ s * ω₀.ofLp 0 + ε * s)
          (ω₀.ofLp 0 + ε) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s * ω₀.ofLp 0) (ω₀.ofLp 0) t := by
          simpa only [one_mul] using (hasDerivAt_id' t).mul_const (ω₀.ofLp 0)
        have h2 : HasDerivAt (fun s : ℝ ↦ ε * s) ε t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul ε
        exact h1.fun_add h2
      have hsub := hcoord'.fun_sub hlin
      have hfun_eq : (fun s : ℝ ↦ (s * ω₀.ofLp 0 + (u (s • ω₀)).ofLp 0) -
          (s * ω₀.ofLp 0 + ε * s)) = g := by
        ext s; simp only [g]; ring
      rwa [hfun_eq, sub_self] at hsub
    have hconst : ∀ t : ℝ, g t = g 0 := fun t ↦
      is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
        (fun s ↦ (hg_deriv s).deriv) t 0
    have ht_eq := hconst (2 * δ / ε)
    simp only [g, zero_smul, mul_zero, sub_zero] at ht_eq
    have hmul : ε * (2 * δ / ε) = 2 * δ := mul_div_cancel₀ (2 * δ) hε
    have hdiff : (u ((2 * δ / ε) • ω₀)).ofLp 0 - (u 0).ofLp 0 = 2 * δ := by
      linarith
    have h1 : |(u ((2 * δ / ε) • ω₀)).ofLp 0| < δ := by
      have hle : |(u ((2 * δ / ε) • ω₀)).ofLp 0| ≤ ‖u ((2 * δ / ε) • ω₀)‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (u ((2 * δ / ε) • ω₀)) 0
      exact hle.trans_lt (hbd ((2 * δ / ε) • ω₀)).1
    have h2 : |(u 0).ofLp 0| < δ := by
      have hle : |(u 0).ofLp 0| ≤ ‖u 0‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (u 0) 0
      exact hle.trans_lt (hbd 0).1
    have htri : |2 * δ| ≤ |(u ((2 * δ / ε) • ω₀)).ofLp 0| + |(u 0).ofLp 0| :=
      calc
        |2 * δ| = |(u ((2 * δ / ε) • ω₀)).ofLp 0 - (u 0).ofLp 0| := by rw [hdiff]
        _ ≤ |(u ((2 * δ / ε) • ω₀)).ofLp 0| + |(u 0).ofLp 0| := abs_sub _ _
    rw [abs_of_pos (by linarith : (0 : ℝ) < 2 * δ)] at htri
    linarith

/-- The resonant trigonometric perturbation $f(\theta, I) = -\cos(\theta_0 - \theta_1)$ on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2) \times
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$. -/
noncomputable def resonantCosPerturbation
    (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -Real.cos (x.1.ofLp 0 - x.1.ofLp 1)

/-- Definitional equation for `Dynamics.resonantCosPerturbation`. -/
lemma resonantCosPerturbation_def
    (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    resonantCosPerturbation x = -Real.cos (x.1.ofLp 0 - x.1.ofLp 1) := rfl

/-- Evaluation of `Dynamics.resonantCosPerturbation` at a pair $(\theta, I)$. -/
@[simp, grind =]
lemma resonantCosPerturbation_apply (θ I : EuclideanSpace ℝ (Fin 2)) :
    resonantCosPerturbation (θ, I) = -Real.cos (θ.ofLp 0 - θ.ofLp 1) := rfl

/-- `Dynamics.resonantCosPerturbation` is $2\pi\mathbb{Z}^2$-periodic in the angle variable. -/
theorem isAnglePeriodic_resonantCosPerturbation :
    IsAnglePeriodic resonantCosPerturbation := by
  rw [isAnglePeriodic_iff]
  intro θ I k
  rw [resonantCosPerturbation_apply, resonantCosPerturbation_apply]
  have harg : (θ + twoPiLatticeVec k).ofLp 0 - (θ + twoPiLatticeVec k).ofLp 1 =
      (θ.ofLp 0 - θ.ofLp 1) + ((k 0 - k 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [PiLp.add_apply, twoPiLatticeVec_ofLp, Int.cast_sub]
    ring
  rw [harg, Real.cos_add_int_mul_two_pi]

private noncomputable def angleDiffCLM :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
    EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))

/-- `Dynamics.resonantCosPerturbation` is real-analytic on $\mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem analyticOnNhd_resonantCosPerturbation :
    AnalyticOnNhd ℝ resonantCosPerturbation (Set.univ ×ˢ Set.univ) := by
  intro x _
  have hfun : resonantCosPerturbation = fun y ↦ -Real.cos (angleDiffCLM y) := by
    ext y; rfl
  rw [hfun]
  exact (Real.analyticAt_cos.comp (angleDiffCLM.analyticAt x)).neg

/-- `Dynamics.resonantCosPerturbation` is $C^\infty$ on $\mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem contDiff_resonantCosPerturbation :
    ContDiff ℝ (⊤ : ℕ∞) resonantCosPerturbation := by
  have hfun : resonantCosPerturbation = fun y ↦ -Real.cos (angleDiffCLM y) := by
    ext y; rfl
  rw [hfun]
  exact (Real.contDiff_cos.comp angleDiffCLM.contDiff).neg

private lemma hamiltonianVectorField_kinetic_resonantCos (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).hamiltonianVectorField
      (perturbedHamiltonian (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2)))
        resonantCosPerturbation ε) x =
      (x.2, -((ε * Real.sin (x.1.ofLp 0 - x.1.ofLp 1)) • WithLp.toLp 2 ![1, -1])) := by
  have hkin : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ kineticHamiltonian y.2)
      ((innerSL ℝ x.2).comp (ContinuousLinearMap.snd ℝ
        (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) x :=
    (hasFDerivAt_kineticHamiltonian x.2).comp x hasFDerivAt_snd
  have hcos : HasFDerivAt (fun y ↦ ε * resonantCosPerturbation y)
      ((ε * Real.sin (x.1.ofLp 0 - x.1.ofLp 1)) • angleDiffCLM) x := by
    have h1 : HasFDerivAt (fun y ↦ Real.cos (angleDiffCLM y))
        ((-Real.sin (angleDiffCLM x)) • angleDiffCLM) x :=
      (Real.hasDerivAt_cos (angleDiffCLM x)).comp_hasFDerivAt x angleDiffCLM.hasFDerivAt
    have h2 : HasFDerivAt (fun y ↦ ε * resonantCosPerturbation y)
        (ε • -((-Real.sin (angleDiffCLM x)) • angleDiffCLM)) x :=
      h1.neg.const_mul ε
    convert h2 using 1
    exact ContinuousLinearMap.ext fun v ↦ by
      simp only [smul_apply, neg_apply, smul_eq_mul, angleDiffCLM,
        ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.coe_fst',
        EuclideanSpace.proj, PiLp.proj_apply]
      ring
  have htot : HasFDerivAt
      (perturbedHamiltonian (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2)))
        resonantCosPerturbation ε)
      ((innerSL ℝ ((ε * Real.sin (x.1.ofLp 0 - x.1.ofLp 1)) •
          (WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2)))).coprod
        (innerSL ℝ x.2)) x := by
    have hfun : perturbedHamiltonian (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2)))
        resonantCosPerturbation ε =
        fun y ↦ kineticHamiltonian y.2 + ε * resonantCosPerturbation y := by
      ext y; exact perturbedHamiltonian_def _ _ _ y
    rw [hfun]
    convert hkin.add hcos using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_smul_left,
      conj_trivial, smul_eq_mul, angleDiffCLM, sub_apply, ContinuousLinearMap.coe_fst',
      EuclideanSpace.proj, PiLp.proj_apply, PiLp.inner_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply]
    ring
  exact TauCeti.stdSymplecticForm_hamiltonianVectorField htot

/-- Sharpness of Diophantine nonresonance (under standard Lean axioms): for the isotropic kinetic
Hamiltonian
$h(I) = \frac{1}{2}\|I\|^2$ and the resonant perturbation $f(\theta, I) = -\cos(\theta_0 -
\theta_1)$ at $I_0 = (1, 1)$, every other analytic and smooth KAM hypothesis holds (including
Kolmogorov non-degeneracy), the resonant frequency $(1, 1)$ is not Diophantine for any
$(\gamma, \tau)$, and for every $\delta \in (0, 1]$ and every $\varepsilon \ne 0$ no
$\delta$-close Lagrangian quasiperiodic invariant torus of frequency $(1, 1)$ exists. -/
theorem not_kam_without_diophantine :
    AnalyticOnNhd ℝ (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2))) Set.univ ∧
      ContDiffOn ℝ (⊤ : ℕ∞)
        (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2))) Set.univ ∧
      IsKolmogorovNondegenerate (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2)))
        (WithLp.toLp 2 ![1, 1]) ∧
      IsAnglePeriodic resonantCosPerturbation ∧
      IsAnglePeriodicOn resonantCosPerturbation Set.univ ∧
      AnalyticOnNhd ℝ resonantCosPerturbation (Set.univ ×ˢ Set.univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) resonantCosPerturbation (Set.univ ×ˢ Set.univ) ∧
      (∀ γ τ : ℝ, ¬ IsDiophantineVector
        (gradient (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2)))
          (WithLp.toLp 2 ![1, 1])).ofLp γ τ) ∧
      ∀ (δ ε : ℝ), δ ∈ Set.Ioc 0 1 → ε ≠ 0 →
        ¬ ∃ u v, IsQuasiperiodicInvariantTorus
          (perturbedHamiltonian (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2)))
            resonantCosPerturbation ε)
          Set.univ (WithLp.toLp 2 ![1, 1])
          (gradient (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2)))
            (WithLp.toLp 2 ![1, 1]))
          δ u v := by
  refine ⟨analyticOnNhd_kineticHamiltonian, contDiff_kineticHamiltonian.contDiffOn,
    isKolmogorovNondegenerate_kineticHamiltonian _, isAnglePeriodic_resonantCosPerturbation,
    isAnglePeriodic_resonantCosPerturbation.isAnglePeriodicOn Set.univ,
    analyticOnNhd_resonantCosPerturbation, contDiff_resonantCosPerturbation.contDiffOn, ?_, ?_⟩
  · intro γ τ
    rw [gradient_kineticHamiltonian]
    exact not_isDiophantineVector_one_one γ τ
  · intro δ ε hδ hε ⟨u, v, hT⟩
    rcases isQuasiperiodicInvariantTorus_iff.mp hT with
      ⟨_, hvP, _, _, _, hbd, _, hflow⟩
    set I₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    set φ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 2, 0]
    set d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let g : ℝ → ℝ := fun t ↦ (I₀ + v (φ₀ + t • I₀)).ofLp 0
    let ψ : ℝ → ℝ := fun t ↦
      Real.pi / 2 + (u (φ₀ + t • I₀)).ofLp 0 - (u (φ₀ + t • I₀)).ofLp 1
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (-ε * Real.sin (ψ t)) t := fun t ↦ by
      have h0 := hflow φ₀ t
      rw [gradient_kineticHamiltonian, hamiltonianVectorField_kinetic_resonantCos] at h0
      have hsnd := (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
        (F := EuclideanSpace ℝ (Fin 2))).comp_hasDerivAt t h0
      have hcoord :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hsnd
      have harg : (torusEmbedding I₀ u v (φ₀ + t • I₀)).1.ofLp 0 -
          (torusEmbedding I₀ u v (φ₀ + t • I₀)).1.ofLp 1 = ψ t := by
        simp only [torusEmbedding_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          φ₀, I₀, ψ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      convert hcoord using 1
      · ext s
        simp only [Function.comp_apply, torusEmbedding_apply, EuclideanSpace.proj,
          PiLp.proj_apply, g]
      · rw [harg]
        simp only [ContinuousLinearMap.coe_snd', EuclideanSpace.proj, PiLp.proj_apply,
          PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one, neg_mul]
    have hg_per : g (2 * Real.pi) = g 0 := by
      have hlat : (2 * Real.pi) • I₀ = twoPiLatticeVec ![1, 1] := by
        ext i; fin_cases i <;> simp [I₀, twoPiLatticeVec_ofLp]
      have hv_eq : v (φ₀ + (2 * Real.pi) • I₀) = v φ₀ := by
        rw [hlat]
        exact isTwoPiPeriodic_iff.mp hvP φ₀ ![1, 1]
      simp only [g, hv_eq, zero_smul, add_zero]
    have hg_cont : ContinuousOn g (Set.Icc 0 (2 * Real.pi)) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt).continuousOn
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ -ε * Real.sin (ψ t))
      Real.two_pi_pos hg_cont (fun t _ ↦ hg_deriv t)
    rw [hg_per, sub_self, zero_div] at hc
    have hd_norm : ‖d‖ = Real.sqrt 2 := by
      have hsq : ‖d‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        norm_num [d]
      rw [← Real.sqrt_sq (norm_nonneg d), hsq]
    have hdiff_lt :
        |(u (φ₀ + c • I₀)).ofLp 0 - (u (φ₀ + c • I₀)).ofLp 1| < Real.sqrt 2 := by
      have hinner : (u (φ₀ + c • I₀)).ofLp 0 - (u (φ₀ + c • I₀)).ofLp 1 =
          ⟪d, u (φ₀ + c • I₀)⟫_ℝ := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          RCLike.inner_apply, conj_trivial]
        ring
      have hcs : |⟪d, u (φ₀ + c • I₀)⟫_ℝ| ≤ ‖d‖ * ‖u (φ₀ + c • I₀)‖ :=
        abs_real_inner_le_norm d (u (φ₀ + c • I₀))
      have hu_lt : ‖u (φ₀ + c • I₀)‖ < 1 := (hbd (φ₀ + c • I₀)).1.trans_le hδ.2
      rw [hinner]
      calc
        |⟪d, u (φ₀ + c • I₀)⟫_ℝ|
          ≤ Real.sqrt 2 * ‖u (φ₀ + c • I₀)‖ := by rwa [← hd_norm]
        _ < Real.sqrt 2 * 1 := mul_lt_mul_of_pos_left hu_lt (Real.sqrt_pos.mpr two_pos)
        _ = Real.sqrt 2 := mul_one _
    have hsqrt_lt : Real.sqrt 2 < Real.pi / 2 := by
      have h1 : Real.sqrt 2 < 3 / 2 := by
        rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)]
        norm_num
      linarith [Real.pi_gt_three]
    have hψ_bounds : 0 < ψ c ∧ ψ c < Real.pi := by
      have habs :
          |(u (φ₀ + c • I₀)).ofLp 0 - (u (φ₀ + c • I₀)).ofLp 1| < Real.pi / 2 :=
        hdiff_lt.trans hsqrt_lt
      rw [abs_lt] at habs
      simp only [ψ]
      constructor <;> linarith
    have hsin_pos : 0 < Real.sin (ψ c) := Real.sin_pos_of_pos_of_lt_pi hψ_bounds.1 hψ_bounds.2
    have hne : -ε * Real.sin (ψ c) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hε) hsin_pos.ne'
    exact hne hc

end SharpnessCounterexamples

/-! ### Part C — Canonical KAM persistence megatheorems -/

section KamMegatheorems

/-- **Real-Analytic KAM Persistence Theorem** (Kolmogorov 1954; Arnold 1963): if $h : D \to
\mathbb{R}$ is real-analytic on an open action domain $D \subseteq \mathbb{R}^\iota$, Kolmogorov
non-degenerate at $I_0 \in D$ with $(\gamma, \tau)$-Diophantine frequency $\omega_0 = \nabla
h(I_0)$, and $f : \mathbb{R}^\iota \times D \to \mathbb{R}$ is real-analytic on
$\mathbb{R}^\iota \times D$ and $2\pi\mathbb{Z}^\iota$-periodic in the angle variable on $D$, then
for every $\delta > 0$ there exists $\varepsilon_0 > 0$ such that for all
$|\varepsilon| < \varepsilon_0$, the perturbed Hamiltonian
$H_\varepsilon(\theta, I) = h(I) + \varepsilon f(\theta, I)$ admits real-analytic maps
$u, v : \mathbb{R}^\iota \to \mathbb{R}^\iota$ forming a $\delta$-close Lagrangian quasiperiodic
invariant torus at $I_0$ with frequency $\omega_0$. -/
theorem kam_analytic_invariant_torus
    {ι : Type*} [Fintype ι]
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : AnalyticOnNhd ℝ h D)
    {I₀ : EuclideanSpace ℝ ι} (hI₀ : I₀ ∈ D)
    (hnd : IsKolmogorovNondegenerate h I₀)
    {γ τ : ℝ} (hdioph : IsDiophantineVector (gradient h I₀).ofLp γ τ)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D)
    (hf_an : AnalyticOnNhd ℝ f (Set.univ ×ˢ D))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
      ∃ u v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
        AnalyticOnNhd ℝ u Set.univ ∧ AnalyticOnNhd ℝ v Set.univ ∧
        IsQuasiperiodicInvariantTorus (perturbedHamiltonian h f ε) D I₀
          (gradient h I₀) δ u v :=
  kam_analytic_invariant_torus_aux hD hh hI₀ hnd hdioph hf_per hf_an hδ

/-- **Smooth ($C^\infty$) KAM Persistence Theorem** (Moser 1962; Pöschel 1982; Salamon 2004): if
$h : D \to \mathbb{R}$ is $C^\infty$ on an open action domain $D \subseteq \mathbb{R}^\iota$,
Kolmogorov non-degenerate at $I_0 \in D$ with $(\gamma, \tau)$-Diophantine frequency $\omega_0 =
\nabla h(I_0)$, and $f : \mathbb{R}^\iota \times D \to \mathbb{R}$ is $C^\infty$ on
$\mathbb{R}^\iota \times D$ and $2\pi\mathbb{Z}^\iota$-periodic in the angle variable on $D$, then
for every $\delta > 0$ there exists $\varepsilon_0 > 0$ such that for all
$|\varepsilon| < \varepsilon_0$, the perturbed Hamiltonian
$H_\varepsilon(\theta, I) = h(I) + \varepsilon f(\theta, I)$ admits $C^\infty$ maps
$u, v : \mathbb{R}^\iota \to \mathbb{R}^\iota$ forming a $\delta$-close Lagrangian quasiperiodic
invariant torus at $I_0$ with frequency $\omega_0$. -/
theorem kam_smooth_invariant_torus
    {ι : Type*} [Fintype ι]
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h D)
    {I₀ : EuclideanSpace ℝ ι} (hI₀ : I₀ ∈ D)
    (hnd : IsKolmogorovNondegenerate h I₀)
    {γ τ : ℝ} (hdioph : IsDiophantineVector (gradient h I₀).ofLp γ τ)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D)
    (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ D))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
      ∃ u v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
        ContDiff ℝ (⊤ : ℕ∞) u ∧ ContDiff ℝ (⊤ : ℕ∞) v ∧
        IsQuasiperiodicInvariantTorus (perturbedHamiltonian h f ε) D I₀
          (gradient h I₀) δ u v :=
  kam_smooth_invariant_torus_proof hD hh hI₀ hnd hdioph hf_per hf_sm hδ

end KamMegatheorems

/-! ### Part D — Proved `@[megatheorem_corollary]` consequences -/

section KamCorollaries

private lemma exists_eternal_orbit_of_torus
    {ι : Type*} [Fintype ι]
    {H : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    {D : Set (EuclideanSpace ℝ ι)} {I₀ ω : EuclideanSpace ℝ ι} {δ : ℝ}
    {u v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hT : IsQuasiperiodicInvariantTorus H D I₀ ω δ u v)
    (hH : ∀ x ∈ Set.univ ×ˢ D, DifferentiableAt ℝ H x) :
    ∃ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      (∀ t : ℝ, γ t ∈ Set.univ ×ˢ D) ∧
      (∀ t : ℝ, HasDerivAt γ
        ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField H (γ t))
        t) ∧
      (∀ t : ℝ, ‖(γ t).2 - I₀‖ < δ) ∧
      (∀ t : ℝ, H (γ t) = H (γ 0)) := by
  refine ⟨fun t ↦ torusEmbedding I₀ u v (0 + t • ω), ?_, ?_, ?_, ?_⟩
  · intro t
    exact ⟨mem_univ _, (isQuasiperiodicInvariantTorus_iff.mp hT).2.2.2.2.1 (0 + t • ω)⟩
  · intro t
    exact (isQuasiperiodicInvariantTorus_iff.mp hT).2.2.2.2.2.2.2 0 t
  · intro t
    simpa only [dist_eq_norm] using hT.action_dist_lt (0 + t • ω)
  · intro t
    simpa only [zero_smul, add_zero] using hT.energy_eq hH 0 t

/-- Embedded real-analytic KAM invariant tori: under the hypotheses of
`Dynamics.kam_analytic_invariant_torus`, for every $\delta > 0$ and sufficiently small
$|\varepsilon| < \varepsilon_0$, the real-analytic torus embedding $\Phi(\varphi) = (\varphi +
u(\varphi), I_0 + v(\varphi))$ and its angle projection $\varphi \mapsto \varphi + u(\varphi)$
are globally injective on $\mathbb{R}^\iota$. -/
theorem kam_analytic_exists_embedded_invariant_torus
    {ι : Type*} [Fintype ι]
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : AnalyticOnNhd ℝ h D)
    {I₀ : EuclideanSpace ℝ ι} (hI₀ : I₀ ∈ D)
    (hnd : IsKolmogorovNondegenerate h I₀)
    {γ τ : ℝ} (hdioph : IsDiophantineVector (gradient h I₀).ofLp γ τ)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D)
    (hf_an : AnalyticOnNhd ℝ f (Set.univ ×ˢ D))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
      ∃ u v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
        AnalyticOnNhd ℝ u Set.univ ∧ AnalyticOnNhd ℝ v Set.univ ∧
        Function.Injective (fun φ ↦ (torusEmbedding I₀ u v φ).1) ∧
        Function.Injective (torusEmbedding I₀ u v) ∧
        IsQuasiperiodicInvariantTorus (perturbedHamiltonian h f ε) D I₀
          (gradient h I₀) δ u v := by
  have hδ' : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  obtain ⟨ε₀, hε₀, hkam⟩ :=
    kam_analytic_invariant_torus hD hh hI₀ hnd hdioph hf_per hf_an hδ'
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨u, v, hu, hv, hT⟩ := hkam ε hε
  have hle1 : min δ (1 / 2) ≤ 1 := (min_le_right δ (1 / 2)).trans (by norm_num)
  exact ⟨u, v, hu, hv, hT.injective_fst hle1, hT.injective_torusEmbedding hle1,
    hT.mono_delta (min_le_left δ (1 / 2))⟩

/-- Embedded smooth ($C^\infty$) KAM invariant tori: under the hypotheses of
`Dynamics.kam_smooth_invariant_torus`, for every $\delta > 0$ and sufficiently small
$|\varepsilon| < \varepsilon_0$, the $C^\infty$ torus embedding $\Phi(\varphi) = (\varphi +
u(\varphi), I_0 + v(\varphi))$ and its angle projection $\varphi \mapsto \varphi + u(\varphi)$
are globally injective on $\mathbb{R}^\iota$. -/
theorem kam_smooth_exists_embedded_invariant_torus
    {ι : Type*} [Fintype ι]
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h D)
    {I₀ : EuclideanSpace ℝ ι} (hI₀ : I₀ ∈ D)
    (hnd : IsKolmogorovNondegenerate h I₀)
    {γ τ : ℝ} (hdioph : IsDiophantineVector (gradient h I₀).ofLp γ τ)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D)
    (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ D))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
      ∃ u v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
        ContDiff ℝ (⊤ : ℕ∞) u ∧ ContDiff ℝ (⊤ : ℕ∞) v ∧
        Function.Injective (fun φ ↦ (torusEmbedding I₀ u v φ).1) ∧
        Function.Injective (torusEmbedding I₀ u v) ∧
        IsQuasiperiodicInvariantTorus (perturbedHamiltonian h f ε) D I₀
          (gradient h I₀) δ u v := by
  have hδ' : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  obtain ⟨ε₀, hε₀, hkam⟩ :=
    kam_smooth_invariant_torus hD hh hI₀ hnd hdioph hf_per hf_sm hδ'
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨u, v, hu, hv, hT⟩ := hkam ε hε
  have hle1 : min δ (1 / 2) ≤ 1 := (min_le_right δ (1 / 2)).trans (by norm_num)
  exact ⟨u, v, hu, hv, hT.injective_fst hle1, hT.injective_torusEmbedding hle1,
    hT.mono_delta (min_le_left δ (1 / 2))⟩

/-- Real-analytic two-degree-of-freedom kinetic specialization: for any $2\pi\mathbb{Z}^2$-periodic
real-analytic perturbation $f$ on $\mathbb{R}^2 \times \mathbb{R}^2$ and any $\delta > 0$,
$H_\varepsilon(\theta, I) = \frac{1}{2}\|I\|^2 + \varepsilon f(\theta, I)$ admits an injective
real-analytic $\delta$-close Lagrangian quasiperiodic invariant torus at $I_0 = (1, \sqrt{2})$
with frequency $(1, \sqrt{2})$ for all sufficiently small $|\varepsilon|$. -/
theorem kam_analytic_kinetic_one_sqrt_two
    {f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_per : IsAnglePeriodic f)
    (hf_an : AnalyticOnNhd ℝ f (Set.univ ×ˢ Set.univ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
      ∃ u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        AnalyticOnNhd ℝ u Set.univ ∧ AnalyticOnNhd ℝ v Set.univ ∧
        Function.Injective (torusEmbedding (WithLp.toLp 2 ![1, Real.sqrt 2]) u v) ∧
        IsQuasiperiodicInvariantTorus
          (perturbedHamiltonian (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2))) f ε)
          Set.univ (WithLp.toLp 2 ![1, Real.sqrt 2])
          (WithLp.toLp 2 ![1, Real.sqrt 2]) δ u v := by
  have hdioph : IsDiophantineVector
      (gradient (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2)))
        (WithLp.toLp 2 ![1, Real.sqrt 2])).ofLp (1 / 2) 1 := by
    rw [gradient_kineticHamiltonian]
    exact isDiophantineVector_one_sqrt_two
  obtain ⟨ε₀, hε₀, hkam⟩ := kam_analytic_exists_embedded_invariant_torus isOpen_univ
    analyticOnNhd_kineticHamiltonian (mem_univ _)
    (isKolmogorovNondegenerate_kineticHamiltonian _) hdioph
    (hf_per.isAnglePeriodicOn Set.univ) hf_an hδ
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨u, v, hu, hv, _, hinj, hT⟩ := hkam ε hε
  rw [gradient_kineticHamiltonian] at hT
  exact ⟨u, v, hu, hv, hinj, hT⟩

/-- Smooth ($C^\infty$) two-degree-of-freedom kinetic specialization: for any
$2\pi\mathbb{Z}^2$-periodic $C^\infty$ perturbation $f$ on $\mathbb{R}^2 \times \mathbb{R}^2$ and
any $\delta > 0$, $H_\varepsilon(\theta, I) = \frac{1}{2}\|I\|^2 + \varepsilon f(\theta, I)$
admits an injective $C^\infty$ $\delta$-close Lagrangian quasiperiodic invariant torus at
$I_0 = (1, \sqrt{2})$ with frequency $(1, \sqrt{2})$ for all sufficiently small
$|\varepsilon|$. -/
theorem kam_smooth_kinetic_one_sqrt_two
    {f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_per : IsAnglePeriodic f)
    (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ Set.univ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
      ∃ u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        ContDiff ℝ (⊤ : ℕ∞) u ∧ ContDiff ℝ (⊤ : ℕ∞) v ∧
        Function.Injective (torusEmbedding (WithLp.toLp 2 ![1, Real.sqrt 2]) u v) ∧
        IsQuasiperiodicInvariantTorus
          (perturbedHamiltonian (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2))) f ε)
          Set.univ (WithLp.toLp 2 ![1, Real.sqrt 2])
          (WithLp.toLp 2 ![1, Real.sqrt 2]) δ u v := by
  have hdioph : IsDiophantineVector
      (gradient (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2)))
        (WithLp.toLp 2 ![1, Real.sqrt 2])).ofLp (1 / 2) 1 := by
    rw [gradient_kineticHamiltonian]
    exact isDiophantineVector_one_sqrt_two
  obtain ⟨ε₀, hε₀, hkam⟩ := kam_smooth_exists_embedded_invariant_torus isOpen_univ
    contDiff_kineticHamiltonian.contDiffOn (mem_univ _)
    (isKolmogorovNondegenerate_kineticHamiltonian _) hdioph
    (hf_per.isAnglePeriodicOn Set.univ) hf_sm hδ
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨u, v, hu, hv, _, hinj, hT⟩ := hkam ε hε
  rw [gradient_kineticHamiltonian] at hT
  exact ⟨u, v, hu, hv, hinj, hT⟩

/-- Real-analytic two-degree-of-freedom rescaled kinetic specialization: for any nonzero scalar
$c \ne 0$, any $2\pi\mathbb{Z}^2$-periodic real-analytic perturbation $f$ on
$\mathbb{R}^2 \times \mathbb{R}^2$, and any $\delta > 0$,
$H_\varepsilon(\theta, I) = \frac{c}{2}\|I\|^2 + \varepsilon f(\theta, I)$ admits an injective
real-analytic $\delta$-close Lagrangian quasiperiodic invariant torus at $I_0 = (1, \sqrt{2})$
with frequency $c(1, \sqrt{2})$ for all sufficiently small $|\varepsilon|$. -/
theorem kam_analytic_rescaled_kinetic_one_sqrt_two
    {c : ℝ} (hc : c ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_per : IsAnglePeriodic f)
    (hf_an : AnalyticOnNhd ℝ f (Set.univ ×ˢ Set.univ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
      ∃ u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        AnalyticOnNhd ℝ u Set.univ ∧ AnalyticOnNhd ℝ v Set.univ ∧
        Function.Injective (torusEmbedding (WithLp.toLp 2 ![1, Real.sqrt 2]) u v) ∧
        IsQuasiperiodicInvariantTorus
          (perturbedHamiltonian
            (fun I : EuclideanSpace ℝ (Fin 2) ↦ c * kineticHamiltonian I) f ε)
          Set.univ (WithLp.toLp 2 ![1, Real.sqrt 2])
          (c • WithLp.toLp 2 ![1, Real.sqrt 2]) δ u v := by
  have hdioph : IsDiophantineVector
      (gradient (fun I : EuclideanSpace ℝ (Fin 2) ↦ c * kineticHamiltonian I)
        (WithLp.toLp 2 ![1, Real.sqrt 2])).ofLp (|c| * (1 / 2)) 1 := by
    rw [gradient_const_mul_kineticHamiltonian]
    exact isDiophantineVector_one_sqrt_two.smul hc
  obtain ⟨ε₀, hε₀, hkam⟩ := kam_analytic_exists_embedded_invariant_torus isOpen_univ
    (analyticOnNhd_const.mul analyticOnNhd_kineticHamiltonian) (mem_univ _)
    ((isKolmogorovNondegenerate_kineticHamiltonian _).const_mul hc) hdioph
    (hf_per.isAnglePeriodicOn Set.univ) hf_an hδ
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨u, v, hu, hv, _, hinj, hT⟩ := hkam ε hε
  rw [gradient_const_mul_kineticHamiltonian] at hT
  exact ⟨u, v, hu, hv, hinj, hT⟩

/-- Smooth ($C^\infty$) two-degree-of-freedom rescaled kinetic specialization: for any nonzero
scalar $c \ne 0$, any $2\pi\mathbb{Z}^2$-periodic $C^\infty$ perturbation $f$ on
$\mathbb{R}^2 \times \mathbb{R}^2$, and any $\delta > 0$,
$H_\varepsilon(\theta, I) = \frac{c}{2}\|I\|^2 + \varepsilon f(\theta, I)$ admits an injective
$C^\infty$ $\delta$-close Lagrangian quasiperiodic invariant torus at $I_0 = (1, \sqrt{2})$ with
frequency $c(1, \sqrt{2})$ for all sufficiently small $|\varepsilon|$. -/
theorem kam_smooth_rescaled_kinetic_one_sqrt_two
    {c : ℝ} (hc : c ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_per : IsAnglePeriodic f)
    (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ Set.univ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
      ∃ u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        ContDiff ℝ (⊤ : ℕ∞) u ∧ ContDiff ℝ (⊤ : ℕ∞) v ∧
        Function.Injective (torusEmbedding (WithLp.toLp 2 ![1, Real.sqrt 2]) u v) ∧
        IsQuasiperiodicInvariantTorus
          (perturbedHamiltonian
            (fun I : EuclideanSpace ℝ (Fin 2) ↦ c * kineticHamiltonian I) f ε)
          Set.univ (WithLp.toLp 2 ![1, Real.sqrt 2])
          (c • WithLp.toLp 2 ![1, Real.sqrt 2]) δ u v := by
  have hdioph : IsDiophantineVector
      (gradient (fun I : EuclideanSpace ℝ (Fin 2) ↦ c * kineticHamiltonian I)
        (WithLp.toLp 2 ![1, Real.sqrt 2])).ofLp (|c| * (1 / 2)) 1 := by
    rw [gradient_const_mul_kineticHamiltonian]
    exact isDiophantineVector_one_sqrt_two.smul hc
  obtain ⟨ε₀, hε₀, hkam⟩ := kam_smooth_exists_embedded_invariant_torus isOpen_univ
    (contDiff_const.mul contDiff_kineticHamiltonian).contDiffOn (mem_univ _)
    ((isKolmogorovNondegenerate_kineticHamiltonian _).const_mul hc) hdioph
    (hf_per.isAnglePeriodicOn Set.univ) hf_sm hδ
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨u, v, hu, hv, _, hinj, hT⟩ := hkam ε hε
  rw [gradient_const_mul_kineticHamiltonian] at hT
  exact ⟨u, v, hu, hv, hinj, hT⟩

/-- Eternal action confinement in the real-analytic KAM regime: under the hypotheses of
`Dynamics.kam_analytic_invariant_torus`, for every $\delta > 0$ there exists $\varepsilon_0 > 0$
such that for all $|\varepsilon| < \varepsilon_0$, the perturbed Hamiltonian $H_\varepsilon$
admits a global integral curve $\gamma : \mathbb{R} \to \mathbb{R}^\iota \times D$ satisfying
$\|(\gamma(t))_2 - I_0\| < \delta$ and $H_\varepsilon(\gamma(t)) = H_\varepsilon(\gamma(0))$ for
all $t \in \mathbb{R}$. -/
theorem kam_analytic_exists_eternal_action_confined_orbit
    {ι : Type*} [Fintype ι]
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : AnalyticOnNhd ℝ h D)
    {I₀ : EuclideanSpace ℝ ι} (hI₀ : I₀ ∈ D)
    (hnd : IsKolmogorovNondegenerate h I₀)
    {γ₀ τ : ℝ} (hdioph : IsDiophantineVector (gradient h I₀).ofLp γ₀ τ)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D)
    (hf_an : AnalyticOnNhd ℝ f (Set.univ ×ˢ D))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
      ∃ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        (∀ t : ℝ, γ t ∈ Set.univ ×ˢ D) ∧
        (∀ t : ℝ, HasDerivAt γ
          ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
            (perturbedHamiltonian h f ε) (γ t)) t) ∧
        (∀ t : ℝ, ‖(γ t).2 - I₀‖ < δ) ∧
        (∀ t : ℝ, perturbedHamiltonian h f ε (γ t) = perturbedHamiltonian h f ε (γ 0)) := by
  obtain ⟨ε₀, hε₀, hkam⟩ :=
    kam_analytic_invariant_torus hD hh hI₀ hnd hdioph hf_per hf_an hδ
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨u, v, _, _, hT⟩ := hkam ε hε
  refine exists_eternal_orbit_of_torus hT fun x hx ↦ ?_
  have hfun : perturbedHamiltonian h f ε = fun y ↦ h y.2 + ε * f y := by
    ext y; exact perturbedHamiltonian_def h f ε y
  rw [hfun]
  exact ((hh x.2 hx.2).differentiableAt.comp x differentiableAt_snd).add
    ((hf_an x hx).differentiableAt.const_mul ε)

/-- Eternal action confinement in the smooth ($C^\infty$) KAM regime: under the hypotheses of
`Dynamics.kam_smooth_invariant_torus`, for every $\delta > 0$ there exists $\varepsilon_0 > 0$
such that for all $|\varepsilon| < \varepsilon_0$, the perturbed Hamiltonian $H_\varepsilon$
admits a global integral curve $\gamma : \mathbb{R} \to \mathbb{R}^\iota \times D$ satisfying
$\|(\gamma(t))_2 - I_0\| < \delta$ and $H_\varepsilon(\gamma(t)) = H_\varepsilon(\gamma(0))$ for
all $t \in \mathbb{R}$. -/
theorem kam_smooth_exists_eternal_action_confined_orbit
    {ι : Type*} [Fintype ι]
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsOpen D)
    {h : EuclideanSpace ℝ ι → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h D)
    {I₀ : EuclideanSpace ℝ ι} (hI₀ : I₀ ∈ D)
    (hnd : IsKolmogorovNondegenerate h I₀)
    {γ₀ τ : ℝ} (hdioph : IsDiophantineVector (gradient h I₀).ofLp γ₀ τ)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    (hf_per : IsAnglePeriodicOn f D)
    (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.univ ×ˢ D))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
      ∃ γ : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        (∀ t : ℝ, γ t ∈ Set.univ ×ˢ D) ∧
        (∀ t : ℝ, HasDerivAt γ
          ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField
            (perturbedHamiltonian h f ε) (γ t)) t) ∧
        (∀ t : ℝ, ‖(γ t).2 - I₀‖ < δ) ∧
        (∀ t : ℝ, perturbedHamiltonian h f ε (γ t) = perturbedHamiltonian h f ε (γ 0)) := by
  obtain ⟨ε₀, hε₀, hkam⟩ :=
    kam_smooth_invariant_torus hD hh hI₀ hnd hdioph hf_per hf_sm hδ
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨u, v, _, _, hT⟩ := hkam ε hε
  refine exists_eternal_orbit_of_torus hT fun x hx ↦ ?_
  have hfun : perturbedHamiltonian h f ε = fun y ↦ h y.2 + ε * f y := by
    ext y; exact perturbedHamiltonian_def h f ε y
  rw [hfun]
  have hh_diff : DifferentiableAt ℝ h x.2 :=
    (hh.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hx.2)
  have hf_diff : DifferentiableAt ℝ f x :=
    (hf_sm.differentiableOn (by simp)).differentiableAt ((isOpen_univ.prod hD).mem_nhds hx)
  exact (hh_diff.comp x differentiableAt_snd).add (hf_diff.const_mul ε)

end KamCorollaries

end Dynamics
