module

public import PaperLib.Dynamics.Hamiltonian.ConformallySymplectic.Basic
public import PaperLib.Dynamics.Hamiltonian.ConformallySymplectic.ParametricFlow

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Conformal Symplecticity of Global Nonautonomous and Parametric Flows

This module combines the abstract variational conformal evolution theory of
`PaperLib.Dynamics.Hamiltonian.ConformallySymplectic.Basic` with the global Banach-space smooth
flow and spatial variational theory of
`PaperLib.Dynamics.Hamiltonian.ConformallySymplectic.ParametricFlow` to establish global $C^1$
(and $C^{n+1}$) diffeomorphism regularity and exponential conformal factor evolution for
time-dependent and parameter-dependent conformally symplectic vector fields:

1. **Fixed-Field and Fixed-Parameter Global Conformal Flows**: when $(t, x) \mapsto F_p(t, x)$ is
   $C^1$ on $\mathbb{R} \times E$ with a continuous spatial Lipschitz bound and each vector field
   $F_p(s, \cdot)$ is conformally symplectic on $E$ with continuous Lie rate $\mu(s)$, the global
   evolution map $x_0 \mapsto \Phi_p(a, x_0, b)$ is a $C^1$ diffeomorphism of $E$ (with $C^1$
   two-sided inverse $x_0 \mapsto \Phi_p(b, x_0, a)$) that is conformally symplectic on $E$ with
   constant conformal factor $\exp(\int_a^b \mu(s)\,ds)$.
2. **Parametric Conformal Flows on Open Parameter Sets**: for $F : P \to \mathbb{R} \to E \to E$
   jointly $C^1$ on $\{z : P \times \mathbb{R} \times E \mid z.1 \in U\}$ over an open parameter
   domain $U \subseteq P$, every parameter $p \in U$ induces a global $C^1$-diffeomorphic
   conformally symplectic evolution map with conformal factor $\exp(\int_a^b \mu_p(s)\,ds)$.
3. **Periodic Rate Invariance**: when $\mu_p$ is $T$-periodic in time, the one-period Poincaré flow
   map $x_0 \mapsto \Phi_p(a, x_0, a + T)$ has constant conformal factor
   $\exp(\int_0^T \mu_p(s)\,ds) = \exp(T \bar{\mu}_p)$ independent of the initial phase $a$.
4. **Planar Trace Specialization and Liouville's Formula**: on $\mathbb{R} \times \mathbb{R}$ with
   `PaperLib.Dynamics.planarSymplecticForm`, spatial constancy of the divergence
   $\mathrm{tr}(D_x F_p(s, z)) = \mu(s)$ implies global conformal symplecticity with factor
   $\exp(\int_a^b \mu(s)\,ds)$ and constant Jacobian determinant
   $\det D_{x_0}(\Phi_p(a, \cdot, b))_z = \exp(\int_a^b \mu(s)\,ds)$.
5. **Linearly Damped Harmonic Oscillator Benchmark**: the planar mechanical system
   $z' = (p, -q - \gamma p)$ ($q'' + \gamma q' + q = 0$) has constant trace $-\gamma$, so its
   elapsed-time-$T$ evolution map is a global $C^1$ diffeomorphism of $\mathbb{R} \times \mathbb{R}$
   with constant conformal factor $e^{-\gamma T}$ (strictly contractive $0 < e^{-\gamma T} < 1$
   whenever $\gamma > 0$ and $T > 0$, and symplectic when $\gamma = 0$).

## Main definitions

- `PaperLib.Dynamics.dampedHarmonicField`: planar vector field of the linearly damped harmonic
  oscillator $z' = (p, -q - \gamma p)$ on $\mathbb{R} \times \mathbb{R}$.

## Main results

- `PaperLib.Dynamics.isConformallySymplecticOn_nonautFlow`,
  `PaperLib.Dynamics.isConformallySymplecticOn_nonautFlow_symm`,
  `PaperLib.Dynamics.isSymplecticOn_nonautFlow`,
  `PaperLib.Dynamics.contDiff_and_isConformallySymplecticOn_nonautFlow_unit`,
  `PaperLib.Dynamics.contDiff_and_isConformallySymplecticOn_nonautFlow`,
  `PaperLib.Dynamics.contDiff_succ_and_isConformallySymplecticOn_nonautFlow`: global $C^1$/$C^{n+1}$
  diffeomorphism and conformal symplecticity of fixed-field and fixed-parameter nonautonomous flows.
- `PaperLib.Dynamics.isConformallySymplecticOn_nonautFlow_of_mem`,
  `PaperLib.Dynamics.contDiff_and_isConformallySymplecticOn_nonautFlow_of_mem`: parametric global
  conformal flow theorems on open parameter domains $U \subseteq P$.
- `PaperLib.Dynamics.isConformallySymplecticOn_periodic_nonautFlow`,
  `PaperLib.Dynamics.isConformallySymplecticOn_periodic_nonautFlow_of_mem`,
  `PaperLib.Dynamics.contDiff_and_isConformallySymplecticOn_periodic_nonautFlow_of_mem`,
  `PaperLib.Dynamics.isConformallySymplecticOn_periodic_nonautFlow_avg`: initial-phase-independent
  conformal factor $\exp(\int_0^T \mu_p(s)\,ds)$ for $T$-periodic Lie rates.
- `PaperLib.Dynamics.isConformallySymplecticOn_planarSymplecticForm_nonautFlow`,
  `PaperLib.Dynamics.contDiff_and_isConformallySymplecticOn_planarSymplecticForm_nonautFlow`,
  `PaperLib.Dynamics.isConformallySymplecticOn_planarSymplecticForm_nonautFlow_of_mem`,
  `PaperLib.Dynamics.isConformallySymplecticOn_planarSymplecticForm_periodic_nonautFlow`,
  `PaperLib.Dynamics.det_fderiv_nonautFlow_eq_exp_integral_of_trace_eq`: planar trace
  specialization and Liouville's Jacobian determinant formula on $\mathbb{R} \times \mathbb{R}$.
- `PaperLib.Dynamics.trace_fderiv_dampedHarmonicField`,
  `PaperLib.Dynamics.isConformallySymplecticFieldOn_dampedHarmonicField`,
  `PaperLib.Dynamics.contDiff_and_isConformallySymplecticOn_dampedHarmonicFlow`,
  `PaperLib.Dynamics.isConformallySymplecticOn_dampedHarmonicFlow_unit`,
  `PaperLib.Dynamics.dampedHarmonicFlow_strictly_contractive`,
  `PaperLib.Dynamics.isSymplecticOn_dampedHarmonicFlow_zero`: linearly damped harmonic oscillator
  benchmark.

## References

- M. P. Wojtkowski and C. Liverani, *Conformally symplectic dynamics and symmetry of the
  Lyapunov spectrum*, Comm. Math. Phys. 194 (1998), no. 1, 47–60. doi:10.1007/s002200050347.
- S. Marò and A. Sorrentino, *Aubry–Mather theory for conformally symplectic systems*, Comm.
  Math. Phys. 354 (2017), no. 2, 775–808. doi:10.1007/s00220-017-2900-3.
- R. Calleja, A. Celletti, and R. de la Llave, *A KAM theory for conformally symplectic systems:
  Efficient algorithms and their validation*, J. Differential Equations 255 (2013), no. 5,
  978–1049. doi:10.1016/j.jde.2013.05.001.
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, New York, 1989. doi:10.1007/978-1-4757-2063-1.
- C. Chicone, *Ordinary Differential Equations with Applications*, 2nd ed., Texts in Applied
  Mathematics 34, Springer, New York, 2006. doi:10.1007/0-387-35794-7.
-/

public section

open Filter Function MeasureTheory Set intervalIntegral
open scoped ContDiff Topology

universe u

namespace PaperLib.Dynamics

/-! ### 1. Fixed-Field and Fixed-Parameter Global Conformal Flows -/

section FixedFieldFlow

variable {P : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- If $(t, x) \mapsto F_p(t, x)$ is $C^1$ on $\mathbb{R} \times E$ with a continuous spatial
Lipschitz bound and for each $s \in \mathbb{R}$ the vector field $F_p(s, \cdot)$ is conformally
symplectic on $E$ with continuous Lie rate $\mu(s)$, then for all $a, b \in \mathbb{R}$ the global
evolution map $x_0 \mapsto \Phi_p(a, x_0, b)$ is conformally symplectic on $E$ with constant
conformal factor $\exp(\int_a^b \mu(s)\,ds)$. -/
theorem isConformallySymplecticOn_nonautFlow (Ω : E →L[ℝ] E →L[ℝ] ℝ) {F : P → ℝ → E → E} {p : P}
    (hF_smooth : ContDiff ℝ 1 (uncurry (F p)))
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    {μ : ℝ → ℝ} (hμ : Continuous μ)
    (hcs : ∀ s : ℝ, IsConformallySymplecticFieldOn Ω (F p s) univ (fun _ ↦ μ s))
    (a b : ℝ) :
    IsConformallySymplecticOn Ω (fun x₀ ↦ nonautFlow F p a x₀ b) univ
      (fun _ ↦ Real.exp (∫ s in a..b, μ s)) :=
  isConformallySymplecticOn_flow_of_forall_init Ω hμ (nonautFlow_self F p a)
    (fun t x _ ↦ (contDiff_one_nonautFlow_init hF_lip hF_smooth a t).differentiable one_ne_zero x)
    (fun t x _ ↦ ⟨(hcs t).differentiableAt (mem_univ (nonautFlow F p a x t)),
      (hcs t).lieDeriv_eq (mem_univ (nonautFlow F p a x t))⟩)
    (fun x _ u t ↦ hasDerivAt_fderiv_nonautFlow_init_apply_of_contDiff hF_lip hF_smooth a x u t)
    b

/-- Under the hypotheses of `PaperLib.Dynamics.isConformallySymplecticOn_nonautFlow`, the
reverse-time evolution map $x_0 \mapsto \Phi_p(b, x_0, a)$ is conformally symplectic on $E$ with
reciprocal constant conformal factor $(\exp(\int_a^b \mu(s)\,ds))^{-1}$. -/
theorem isConformallySymplecticOn_nonautFlow_symm (Ω : E →L[ℝ] E →L[ℝ] ℝ) {F : P → ℝ → E → E}
    {p : P} (hF_smooth : ContDiff ℝ 1 (uncurry (F p)))
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    {μ : ℝ → ℝ} (hμ : Continuous μ)
    (hcs : ∀ s : ℝ, IsConformallySymplecticFieldOn Ω (F p s) univ (fun _ ↦ μ s))
    (a b : ℝ) :
    IsConformallySymplecticOn Ω (fun x₀ ↦ nonautFlow F p b x₀ a) univ
      (fun _ ↦ (Real.exp (∫ s in a..b, μ s))⁻¹) := by
  refine (isConformallySymplecticOn_nonautFlow Ω hF_smooth hF_lip hμ hcs b a).congr_factor
    fun _ _ ↦ ?_
  rw [intervalIntegral.integral_symm, Real.exp_neg]

/-- Zero-rate (Hamiltonian / divergence-free) specialization: if each $F_p(s, \cdot)$ is
conformally symplectic on $E$ with zero Lie rate, then $x_0 \mapsto \Phi_p(a, x_0, b)$ is
symplectic on $E$. -/
theorem isSymplecticOn_nonautFlow (Ω : E →L[ℝ] E →L[ℝ] ℝ) {F : P → ℝ → E → E} {p : P}
    (hF_smooth : ContDiff ℝ 1 (uncurry (F p)))
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    (hcs : ∀ s : ℝ, IsConformallySymplecticFieldOn Ω (F p s) univ 0)
    (a b : ℝ) :
    IsSymplecticOn Ω (fun x₀ ↦ nonautFlow F p a x₀ b) univ := by
  have hflow := isConformallySymplecticOn_nonautFlow Ω hF_smooth hF_lip
    (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℝ))) hcs a b
  refine isSymplecticOn_iff.2 ⟨hflow.1, fun x hx u v ↦ ?_⟩
  simpa using hflow.fderiv_eq hx u v

/-- Global $C^1$-diffeomorphism and conformal symplecticity of the nonautonomous flow of a
time-dependent vector field $G : \mathbb{R} \to E \to E$: if $(t, x) \mapsto G(t, x)$ is $C^1$ on
$\mathbb{R} \times E$ with a continuous spatial Lipschitz bound and each $G(s, \cdot)$ is
conformally symplectic on $E$ with respect to $\Omega$ with continuous rate $\mu(s)$, then for all
$a, b \in \mathbb{R}$ the evolution map $\Phi(x_0) = \Phi(a, x_0, b)$ and its reverse-time inverse
$x_0 \mapsto \Phi(b, x_0, a)$ are $C^1$ mutual two-sided inverses on $E$, and $\Phi$ is conformally
symplectic on $E$ with constant conformal factor $\exp(\int_a^b \mu(s)\,ds)$. -/
theorem contDiff_and_isConformallySymplecticOn_nonautFlow_unit
    (Ω : E →L[ℝ] E →L[ℝ] ℝ) {G : ℝ → E → E}
    (hG_smooth : ContDiff ℝ 1 (uncurry G))
    (hG_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖G t x - G t y‖ ≤ K t * ‖x - y‖)
    {μ : ℝ → ℝ} (hμ : Continuous μ)
    (hcs : ∀ s : ℝ, IsConformallySymplecticFieldOn Ω (G s) univ (fun _ ↦ μ s))
    (a b : ℝ) :
    ContDiff ℝ 1 (fun x₀ ↦ nonautFlow (fun _ : Unit ↦ G) () a x₀ b) ∧
      ContDiff ℝ 1 (fun x₀ ↦ nonautFlow (fun _ : Unit ↦ G) () b x₀ a) ∧
      LeftInverse (fun x₀ ↦ nonautFlow (fun _ : Unit ↦ G) () b x₀ a)
        (fun x₀ ↦ nonautFlow (fun _ : Unit ↦ G) () a x₀ b) ∧
      RightInverse (fun x₀ ↦ nonautFlow (fun _ : Unit ↦ G) () b x₀ a)
        (fun x₀ ↦ nonautFlow (fun _ : Unit ↦ G) () a x₀ b) ∧
      IsConformallySymplecticOn Ω
        (fun x₀ ↦ nonautFlow (fun _ : Unit ↦ G) () a x₀ b) univ
        (fun _ ↦ Real.exp (∫ s in a..b, μ s)) :=
  ⟨contDiff_one_nonautFlow_init hG_lip hG_smooth a b,
    contDiff_one_nonautFlow_init hG_lip hG_smooth b a,
    leftInverse_nonautFlow hG_smooth.continuous hG_lip a b,
    rightInverse_nonautFlow hG_smooth.continuous hG_lip a b,
    isConformallySymplecticOn_nonautFlow Ω hG_smooth hG_lip hμ hcs a b⟩

/-- Fixed-parameter global $C^1$-diffeomorphism and conformal symplecticity for
$F : P \to \mathbb{R} \to E \to E$ at a fixed parameter $p \in P$ (requiring no topology or norm on
$P$). -/
theorem contDiff_and_isConformallySymplecticOn_nonautFlow
    (Ω : E →L[ℝ] E →L[ℝ] ℝ) {F : P → ℝ → E → E} {p : P}
    (hF_smooth : ContDiff ℝ 1 (uncurry (F p)))
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    {μ : ℝ → ℝ} (hμ : Continuous μ)
    (hcs : ∀ s : ℝ, IsConformallySymplecticFieldOn Ω (F p s) univ (fun _ ↦ μ s))
    (a b : ℝ) :
    ContDiff ℝ 1 (fun x₀ ↦ nonautFlow F p a x₀ b) ∧
      ContDiff ℝ 1 (fun x₀ ↦ nonautFlow F p b x₀ a) ∧
      LeftInverse (fun x₀ ↦ nonautFlow F p b x₀ a) (fun x₀ ↦ nonautFlow F p a x₀ b) ∧
      RightInverse (fun x₀ ↦ nonautFlow F p b x₀ a) (fun x₀ ↦ nonautFlow F p a x₀ b) ∧
      IsConformallySymplecticOn Ω (fun x₀ ↦ nonautFlow F p a x₀ b) univ
        (fun _ ↦ Real.exp (∫ s in a..b, μ s)) :=
  ⟨contDiff_one_nonautFlow_init hF_lip hF_smooth a b,
    contDiff_one_nonautFlow_init hF_lip hF_smooth b a,
    leftInverse_nonautFlow hF_smooth.continuous hF_lip a b,
    rightInverse_nonautFlow hF_smooth.continuous hF_lip a b,
    isConformallySymplecticOn_nonautFlow Ω hF_smooth hF_lip hμ hcs a b⟩

/-- Higher $C^{n+1}$ ($n \in \mathbb{N} \cup \{\infty\}$) global diffeomorphism and conformal
symplecticity of $x_0 \mapsto \Phi_p(a, x_0, b)$ when $(t, x) \mapsto F_p(t, x)$ is of class
$C^{n+1}$ on $\mathbb{R} \times E$. -/
theorem contDiff_succ_and_isConformallySymplecticOn_nonautFlow
    (Ω : E →L[ℝ] E →L[ℝ] ℝ) {F : P → ℝ → E → E} {p : P} {n : ℕ∞}
    (hF_smooth : ContDiff ℝ (n + 1) (uncurry (F p)))
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    {μ : ℝ → ℝ} (hμ : Continuous μ)
    (hcs : ∀ s : ℝ, IsConformallySymplecticFieldOn Ω (F p s) univ (fun _ ↦ μ s))
    (a b : ℝ) :
    ContDiff ℝ (n + 1) (fun x₀ ↦ nonautFlow F p a x₀ b) ∧
      ContDiff ℝ (n + 1) (fun x₀ ↦ nonautFlow F p b x₀ a) ∧
      LeftInverse (fun x₀ ↦ nonautFlow F p b x₀ a) (fun x₀ ↦ nonautFlow F p a x₀ b) ∧
      RightInverse (fun x₀ ↦ nonautFlow F p b x₀ a) (fun x₀ ↦ nonautFlow F p a x₀ b) ∧
      IsConformallySymplecticOn Ω (fun x₀ ↦ nonautFlow F p a x₀ b) univ
        (fun _ ↦ Real.exp (∫ s in a..b, μ s)) := by
  have hF_one : ContDiff ℝ 1 (uncurry (F p)) := hF_smooth.of_le (by exact_mod_cast le_add_self)
  exact ⟨contDiff_nonautFlow_init hF_lip hF_smooth a b,
    contDiff_nonautFlow_init hF_lip hF_smooth b a,
    leftInverse_nonautFlow hF_one.continuous hF_lip a b,
    rightInverse_nonautFlow hF_one.continuous hF_lip a b,
    isConformallySymplecticOn_nonautFlow Ω hF_one hF_lip hμ hcs a b⟩

end FixedFieldFlow

/-! ### 2. Parametric Global Conformal Flows on Open Parameter Domains -/

section ParametricFlow

variable {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Parametric global conformal symplecticity on an open parameter set $U \subseteq P$: if
$(q, t, x) \mapsto F_q(t, x)$ is $C^1$ on $\{z \mid z.1 \in U\}$ with continuous spatial Lipschitz
bounds on $U$, and at $p \in U$ each vector field $F_p(s, \cdot)$ is conformally symplectic on $E$
with continuous rate $\mu_p(s)$, then $x_0 \mapsto \Phi_p(a, x_0, b)$ is conformally symplectic on
$E$ with constant conformal factor $\exp(\int_a^b \mu_p(s)\,ds)$. -/
theorem isConformallySymplecticOn_nonautFlow_of_mem (Ω : E →L[ℝ] E →L[ℝ] ℝ)
    {F : P → ℝ → E → E} {U : Set P} (hU : IsOpen U) {p : P} (hp : p ∈ U)
    (hLip : ∀ q ∈ U, ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F q t x - F q t y‖ ≤ K t * ‖x - y‖)
    (hSmooth : ContDiffOn ℝ 1 (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U})
    {μ : P → ℝ → ℝ} (hμ : Continuous (μ p))
    (hcs : ∀ s : ℝ, IsConformallySymplecticFieldOn Ω (F p s) univ (fun _ ↦ μ p s))
    (a b : ℝ) :
    IsConformallySymplecticOn Ω (fun x₀ ↦ nonautFlow F p a x₀ b) univ
      (fun _ ↦ Real.exp (∫ s in a..b, μ p s)) :=
  isConformallySymplecticOn_flow_of_forall_init Ω hμ (nonautFlow_self F p a)
    (fun t x _ ↦
      (contDiff_one_nonautFlow_init_of_mem hU hp hLip hSmooth a t).differentiable one_ne_zero x)
    (fun t x _ ↦ ⟨(hcs t).differentiableAt (mem_univ (nonautFlow F p a x t)),
      (hcs t).lieDeriv_eq (mem_univ (nonautFlow F p a x t))⟩)
    (fun x _ u t ↦ hasDerivAt_fderiv_nonautFlow_init_apply hU hp hLip hSmooth a x u t)
    b

/-- Parametric global $C^1$-diffeomorphism and conformal symplecticity on an open parameter set
$U \subseteq P$: for every $p \in U$ and $a, b \in \mathbb{R}$, $x_0 \mapsto \Phi_p(a, x_0, b)$ and
$x_0 \mapsto \Phi_p(b, x_0, a)$ are $C^1$ mutual two-sided inverses on $E$, and
$x_0 \mapsto \Phi_p(a, x_0, b)$ is conformally symplectic on $E$ with constant conformal factor
$\exp(\int_a^b \mu_p(s)\,ds)$. -/
theorem contDiff_and_isConformallySymplecticOn_nonautFlow_of_mem (Ω : E →L[ℝ] E →L[ℝ] ℝ)
    {F : P → ℝ → E → E} {U : Set P} (hU : IsOpen U) {p : P} (hp : p ∈ U)
    (hLip : ∀ q ∈ U, ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F q t x - F q t y‖ ≤ K t * ‖x - y‖)
    (hSmooth : ContDiffOn ℝ 1 (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U})
    {μ : P → ℝ → ℝ} (hμ : Continuous (μ p))
    (hcs : ∀ s : ℝ, IsConformallySymplecticFieldOn Ω (F p s) univ (fun _ ↦ μ p s))
    (a b : ℝ) :
    ContDiff ℝ 1 (fun x₀ ↦ nonautFlow F p a x₀ b) ∧
      ContDiff ℝ 1 (fun x₀ ↦ nonautFlow F p b x₀ a) ∧
      LeftInverse (fun x₀ ↦ nonautFlow F p b x₀ a) (fun x₀ ↦ nonautFlow F p a x₀ b) ∧
      RightInverse (fun x₀ ↦ nonautFlow F p b x₀ a) (fun x₀ ↦ nonautFlow F p a x₀ b) ∧
      IsConformallySymplecticOn Ω (fun x₀ ↦ nonautFlow F p a x₀ b) univ
        (fun _ ↦ Real.exp (∫ s in a..b, μ p s)) := by
  have hFp_cont : Continuous (uncurry (F p)) :=
    hSmooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ hp)
  exact ⟨contDiff_one_nonautFlow_init_of_mem hU hp hLip hSmooth a b,
    contDiff_one_nonautFlow_init_of_mem hU hp hLip hSmooth b a,
    leftInverse_nonautFlow hFp_cont (hLip p hp) a b,
    rightInverse_nonautFlow hFp_cont (hLip p hp) a b,
    isConformallySymplecticOn_nonautFlow_of_mem Ω hU hp hLip hSmooth hμ hcs a b⟩

end ParametricFlow

/-! ### 3. Periodic Conformal Evolution and Initial-Phase Invariance -/

section PeriodicFixed

variable {P : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- One-period conformal symplecticity for a fixed parameter $p \in P$: when the Lie rate
$\mu : \mathbb{R} \to \mathbb{R}$ is continuous and $T$-periodic, the one-period evolution map
$x_0 \mapsto \Phi_p(a, x_0, a + T)$ has constant conformal factor $\exp(\int_0^T \mu(s)\,ds)$
independent of the initial phase $a \in \mathbb{R}$. -/
theorem isConformallySymplecticOn_periodic_nonautFlow (Ω : E →L[ℝ] E →L[ℝ] ℝ)
    {F : P → ℝ → E → E} {p : P}
    (hF_smooth : ContDiff ℝ 1 (uncurry (F p)))
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    {μ : ℝ → ℝ} (hμ : Continuous μ) {T : ℝ} (hper : Periodic μ T)
    (hcs : ∀ s : ℝ, IsConformallySymplecticFieldOn Ω (F p s) univ (fun _ ↦ μ s))
    (a : ℝ) :
    IsConformallySymplecticOn Ω (fun x₀ ↦ nonautFlow F p a x₀ (a + T)) univ
      (fun _ ↦ Real.exp (∫ s in (0 : ℝ)..T, μ s)) :=
  isConformallySymplecticOn_periodic_flow Ω hμ hper
    (fun x _ ↦ fderiv_nonautFlow_init_self F p a x)
    (fun t x _ ↦ (contDiff_one_nonautFlow_init hF_lip hF_smooth a t).differentiable one_ne_zero x)
    (fun t x _ ↦ ⟨(hcs t).differentiableAt (mem_univ (nonautFlow F p a x t)),
      (hcs t).lieDeriv_eq (mem_univ (nonautFlow F p a x t))⟩)
    (fun x _ u t ↦ hasDerivAt_fderiv_nonautFlow_init_apply_of_contDiff hF_lip hF_smooth a x u t)

/-- Time-average representation of the one-period conformal factor when $T \neq 0$:
$x_0 \mapsto \Phi_p(a, x_0, a + T)$ is conformally symplectic on $E$ with constant factor
$\exp(T \bar{\mu})$, where $\bar{\mu} = \frac{1}{T}\int_0^T \mu(s)\,ds$. -/
theorem isConformallySymplecticOn_periodic_nonautFlow_avg (Ω : E →L[ℝ] E →L[ℝ] ℝ)
    {F : P → ℝ → E → E} {p : P}
    (hF_smooth : ContDiff ℝ 1 (uncurry (F p)))
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    {μ : ℝ → ℝ} (hμ : Continuous μ) {T : ℝ} (hper : Periodic μ T) (hT : T ≠ 0)
    (hcs : ∀ s : ℝ, IsConformallySymplecticFieldOn Ω (F p s) univ (fun _ ↦ μ s))
    (a : ℝ) :
    IsConformallySymplecticOn Ω (fun x₀ ↦ nonautFlow F p a x₀ (a + T)) univ
      (fun _ ↦ Real.exp (T * ((1 / T) * ∫ s in (0 : ℝ)..T, μ s))) := by
  rw [← exp_periodic_intervalIntegral_eq_mul_avg hper hT a]
  exact isConformallySymplecticOn_nonautFlow Ω hF_smooth hF_lip hμ hcs a (a + T)

end PeriodicFixed

section PeriodicParametric

variable {P E : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Parametric one-period conformal symplecticity on an open set $U \subseteq P$: if $\mu_p$ is
continuous and $T$-periodic at $p \in U$, then for every initial time $a \in \mathbb{R}$ the
one-period map $x_0 \mapsto \Phi_p(a, x_0, a + T)$ is conformally symplectic on $E$ with constant
conformal factor $\exp(\int_0^T \mu_p(s)\,ds)$ independent of $a$. -/
theorem isConformallySymplecticOn_periodic_nonautFlow_of_mem (Ω : E →L[ℝ] E →L[ℝ] ℝ)
    {F : P → ℝ → E → E} {U : Set P} (hU : IsOpen U) {p : P} (hp : p ∈ U)
    (hLip : ∀ q ∈ U, ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F q t x - F q t y‖ ≤ K t * ‖x - y‖)
    (hSmooth : ContDiffOn ℝ 1 (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U})
    {μ : P → ℝ → ℝ} (hμ : Continuous (μ p)) {T : ℝ} (hper : Periodic (μ p) T)
    (hcs : ∀ s : ℝ, IsConformallySymplecticFieldOn Ω (F p s) univ (fun _ ↦ μ p s))
    (a : ℝ) :
    IsConformallySymplecticOn Ω (fun x₀ ↦ nonautFlow F p a x₀ (a + T)) univ
      (fun _ ↦ Real.exp (∫ s in (0 : ℝ)..T, μ p s)) := by
  rw [← periodic_intervalIntegral_eq hper a]
  exact isConformallySymplecticOn_nonautFlow_of_mem Ω hU hp hLip hSmooth hμ hcs a (a + T)

/-- Parametric global $C^1$-diffeomorphism and initial-phase-independent conformal symplecticity of
the one-period evolution map $x_0 \mapsto \Phi_p(a, x_0, a + T)$ for $p \in U$ and $T$-periodic
rate $\mu_p$. -/
theorem contDiff_and_isConformallySymplecticOn_periodic_nonautFlow_of_mem (Ω : E →L[ℝ] E →L[ℝ] ℝ)
    {F : P → ℝ → E → E} {U : Set P} (hU : IsOpen U) {p : P} (hp : p ∈ U)
    (hLip : ∀ q ∈ U, ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F q t x - F q t y‖ ≤ K t * ‖x - y‖)
    (hSmooth : ContDiffOn ℝ 1 (fun z : P × ℝ × E ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U})
    {μ : P → ℝ → ℝ} (hμ : Continuous (μ p)) {T : ℝ} (hper : Periodic (μ p) T)
    (hcs : ∀ s : ℝ, IsConformallySymplecticFieldOn Ω (F p s) univ (fun _ ↦ μ p s))
    (a : ℝ) :
    ContDiff ℝ 1 (fun x₀ ↦ nonautFlow F p a x₀ (a + T)) ∧
      ContDiff ℝ 1 (fun x₀ ↦ nonautFlow F p (a + T) x₀ a) ∧
      LeftInverse (fun x₀ ↦ nonautFlow F p (a + T) x₀ a)
        (fun x₀ ↦ nonautFlow F p a x₀ (a + T)) ∧
      RightInverse (fun x₀ ↦ nonautFlow F p (a + T) x₀ a)
        (fun x₀ ↦ nonautFlow F p a x₀ (a + T)) ∧
      IsConformallySymplecticOn Ω (fun x₀ ↦ nonautFlow F p a x₀ (a + T)) univ
        (fun _ ↦ Real.exp (∫ s in (0 : ℝ)..T, μ p s)) := by
  obtain ⟨h1, h2, hL, hR, hCS⟩ :=
    contDiff_and_isConformallySymplecticOn_nonautFlow_of_mem Ω hU hp hLip hSmooth hμ hcs a (a + T)
  rw [periodic_intervalIntegral_eq hper a] at hCS
  exact ⟨h1, h2, hL, hR, hCS⟩

end PeriodicParametric

/-! ### 4. Planar Trace Specialization and Liouville's Jacobian Determinant Formula -/

section PlanarFlow

/-- Planar trace specialization on $\mathbb{R} \times \mathbb{R}$: if $(t, z) \mapsto F_p(t, z)$ is
$C^1$ with a continuous spatial Lipschitz bound and spatially constant divergence
$\mathrm{tr}(D_z F_p(s, z)) = \mu(s)$ for a continuous rate $\mu : \mathbb{R} \to \mathbb{R}$, then
$x_0 \mapsto \Phi_p(a, x_0, b)$ is conformally symplectic on $\mathbb{R} \times \mathbb{R}$ with
respect to `PaperLib.Dynamics.planarSymplecticForm` with constant conformal factor
$\exp(\int_a^b \mu(s)\,ds)$. -/
theorem isConformallySymplecticOn_planarSymplecticForm_nonautFlow {P : Type*}
    {F : P → ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {p : P}
    (hF_smooth : ContDiff ℝ 1 (uncurry (F p)))
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    {μ : ℝ → ℝ} (hμ : Continuous μ)
    (htr : ∀ s : ℝ, ∀ z : ℝ × ℝ,
      LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ (F p s) z : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = μ s)
    (a b : ℝ) :
    IsConformallySymplecticOn planarSymplecticForm (fun x₀ ↦ nonautFlow F p a x₀ b) univ
      (fun _ ↦ Real.exp (∫ s in a..b, μ s)) := by
  refine isConformallySymplecticOn_nonautFlow planarSymplecticForm hF_smooth hF_lip hμ (fun s ↦ ?_)
    a b
  have hdiff : ∀ z ∈ (univ : Set (ℝ × ℝ)), DifferentiableAt ℝ (F p s) z := fun z _ ↦
    (hF_smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero z
  have hfield := isConformallySymplecticFieldOn_planarSymplecticForm hdiff
  rwa [show (fun z : ℝ × ℝ ↦
      LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ (F p s) z : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) = fun _ ↦ μ s
    from funext (htr s)] at hfield

/-- Planar global $C^1$-diffeomorphism and conformal symplecticity on $\mathbb{R} \times \mathbb{R}$
under spatially constant trace $\mathrm{tr}(D_z F_p(s, z)) = \mu(s)$. -/
theorem contDiff_and_isConformallySymplecticOn_planarSymplecticForm_nonautFlow {P : Type*}
    {F : P → ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {p : P}
    (hF_smooth : ContDiff ℝ 1 (uncurry (F p)))
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    {μ : ℝ → ℝ} (hμ : Continuous μ)
    (htr : ∀ s : ℝ, ∀ z : ℝ × ℝ,
      LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ (F p s) z : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = μ s)
    (a b : ℝ) :
    ContDiff ℝ 1 (fun x₀ ↦ nonautFlow F p a x₀ b) ∧
      ContDiff ℝ 1 (fun x₀ ↦ nonautFlow F p b x₀ a) ∧
      LeftInverse (fun x₀ ↦ nonautFlow F p b x₀ a) (fun x₀ ↦ nonautFlow F p a x₀ b) ∧
      RightInverse (fun x₀ ↦ nonautFlow F p b x₀ a) (fun x₀ ↦ nonautFlow F p a x₀ b) ∧
      IsConformallySymplecticOn planarSymplecticForm (fun x₀ ↦ nonautFlow F p a x₀ b) univ
        (fun _ ↦ Real.exp (∫ s in a..b, μ s)) :=
  ⟨contDiff_one_nonautFlow_init hF_lip hF_smooth a b,
    contDiff_one_nonautFlow_init hF_lip hF_smooth b a,
    leftInverse_nonautFlow hF_smooth.continuous hF_lip a b,
    rightInverse_nonautFlow hF_smooth.continuous hF_lip a b,
    isConformallySymplecticOn_planarSymplecticForm_nonautFlow hF_smooth hF_lip hμ htr a b⟩

/-- Parametric planar trace specialization on an open parameter set $U \subseteq P$: if
$(q, t, z) \mapsto F_q(t, z)$ is $C^1$ on $\{w \mid w.1 \in U\}$ with continuous spatial Lipschitz
bounds on $U$ and $\mathrm{tr}(D_z F_p(s, z)) = \mu(s)$ at $p \in U$, then
$x_0 \mapsto \Phi_p(a, x_0, b)$ is conformally symplectic with respect to
`PaperLib.Dynamics.planarSymplecticForm` with constant factor $\exp(\int_a^b \mu(s)\,ds)$. -/
theorem isConformallySymplecticOn_planarSymplecticForm_nonautFlow_of_mem
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {U : Set P} (hU : IsOpen U) {p : P} (hp : p ∈ U)
    (hLip : ∀ q ∈ U, ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F q t x - F q t y‖ ≤ K t * ‖x - y‖)
    (hSmooth : ContDiffOn ℝ 1 (fun z : P × ℝ × (ℝ × ℝ) ↦ F z.1 z.2.1 z.2.2) {z | z.1 ∈ U})
    {μ : ℝ → ℝ} (hμ : Continuous μ)
    (htr : ∀ s : ℝ, ∀ z : ℝ × ℝ,
      LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ (F p s) z : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = μ s)
    (a b : ℝ) :
    IsConformallySymplecticOn planarSymplecticForm (fun x₀ ↦ nonautFlow F p a x₀ b) univ
      (fun _ ↦ Real.exp (∫ s in a..b, μ s)) := by
  have hFp_smooth : ContDiff ℝ 1 (uncurry (F p)) :=
    contDiff_iff_contDiffAt.mpr fun w ↦
      (hSmooth.contDiffAt ((hU.preimage continuous_fst).mem_nhds hp)).comp w
        (contDiffAt_const.prodMk contDiffAt_id)
  exact isConformallySymplecticOn_planarSymplecticForm_nonautFlow hFp_smooth (hLip p hp) hμ htr a b

/-- Periodic planar trace specialization: when $\mathrm{tr}(D_z F_p(s, z)) = \mu(s)$ for a
continuous $T$-periodic rate $\mu : \mathbb{R} \to \mathbb{R}$, the one-period planar flow map
$x_0 \mapsto \Phi_p(a, x_0, a + T)$ is conformally symplectic on $\mathbb{R} \times \mathbb{R}$
with constant initial-time-independent factor $\exp(\int_0^T \mu(s)\,ds)$. -/
theorem isConformallySymplecticOn_planarSymplecticForm_periodic_nonautFlow {P : Type*}
    {F : P → ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {p : P}
    (hF_smooth : ContDiff ℝ 1 (uncurry (F p)))
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    {μ : ℝ → ℝ} (hμ : Continuous μ) {T : ℝ} (hper : Periodic μ T)
    (htr : ∀ s : ℝ, ∀ z : ℝ × ℝ,
      LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ (F p s) z : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = μ s)
    (a : ℝ) :
    IsConformallySymplecticOn planarSymplecticForm (fun x₀ ↦ nonautFlow F p a x₀ (a + T)) univ
      (fun _ ↦ Real.exp (∫ s in (0 : ℝ)..T, μ s)) := by
  rw [← periodic_intervalIntegral_eq hper a]
  exact isConformallySymplecticOn_planarSymplecticForm_nonautFlow hF_smooth hF_lip hμ htr a (a + T)

/-- Liouville's Jacobian determinant identity for constant-divergence planar nonautonomous flows:
if $\mathrm{tr}(D_z F_p(s, z)) = \mu(s)$ for all $s \in \mathbb{R}$ and
$z \in \mathbb{R} \times \mathbb{R}$, then
$\det D_{x_0}(\Phi_p(a, \cdot, b))_z = \exp(\int_a^b \mu(s)\,ds)$ for every
$z \in \mathbb{R} \times \mathbb{R}$. -/
theorem det_fderiv_nonautFlow_eq_exp_integral_of_trace_eq {P : Type*}
    {F : P → ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {p : P}
    (hF_smooth : ContDiff ℝ 1 (uncurry (F p)))
    (hF_lip : ∃ K : ℝ → ℝ, Continuous K ∧ ∀ t x y, ‖F p t x - F p t y‖ ≤ K t * ‖x - y‖)
    {μ : ℝ → ℝ} (hμ : Continuous μ)
    (htr : ∀ s : ℝ, ∀ z : ℝ × ℝ,
      LinearMap.trace ℝ (ℝ × ℝ) (fderiv ℝ (F p s) z : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = μ s)
    (a b : ℝ) (z : ℝ × ℝ) :
    LinearMap.det
        (fderiv ℝ (fun x₀ ↦ nonautFlow F p a x₀ b) z : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
      Real.exp (∫ s in a..b, μ s) :=
  ((isConformallySymplecticOn_planarSymplecticForm_nonautFlow hF_smooth hF_lip hμ htr a b)
    |>.planar_factor_eq_det (mem_univ z)).symm

end PlanarFlow

/-! ### 5. Concrete Non-Vacuity Benchmark: Linearly Damped Harmonic Oscillator -/

section DampedHarmonicOscillator

/-- Planar vector field of the linearly damped harmonic oscillator
$z' = (p, -q - \gamma p)$ on $\mathbb{R} \times \mathbb{R}$ with damping coefficient
$\gamma \in \mathbb{R}$, corresponding to $q'' + \gamma q' + q = 0$. -/
@[expose]
def dampedHarmonicField (γ : ℝ) (_ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2, -z.1 - γ * z.2)

/-- First coordinate projection of `PaperLib.Dynamics.dampedHarmonicField`. -/
@[simp, grind =]
theorem dampedHarmonicField_fst (γ t : ℝ) (z : ℝ × ℝ) :
    (dampedHarmonicField γ t z).1 = z.2 :=
  rfl

/-- Second coordinate projection of `PaperLib.Dynamics.dampedHarmonicField`. -/
@[simp, grind =]
theorem dampedHarmonicField_snd (γ t : ℝ) (z : ℝ × ℝ) :
    (dampedHarmonicField γ t z).2 = -z.1 - γ * z.2 :=
  rfl

/-- Joint $C^\infty$ smoothness of `PaperLib.Dynamics.dampedHarmonicField` in $(\gamma, t, z)$. -/
@[fun_prop]
theorem contDiffOn_dampedHarmonicField :
    ContDiffOn ℝ ∞
      (fun w : ℝ × ℝ × (ℝ × ℝ) ↦ dampedHarmonicField w.1 w.2.1 w.2.2) univ := by
  have h : ContDiff ℝ ∞ (fun w : ℝ × ℝ × (ℝ × ℝ) ↦ (w.2.2.2, -w.2.2.1 - w.1 * w.2.2.2)) := by
    fun_prop
  exact h.contDiffOn

/-- Global $C^\infty$ smoothness of $(t, z) \mapsto \mathrm{dampedHarmonicField}(\gamma, t, z)$ on
$\mathbb{R} \times (\mathbb{R} \times \mathbb{R})$. -/
@[fun_prop]
theorem contDiff_uncurry_dampedHarmonicField (γ : ℝ) :
    ContDiff ℝ ∞ (uncurry (dampedHarmonicField γ)) := by
  change ContDiff ℝ ∞ (fun w : ℝ × (ℝ × ℝ) ↦ (w.2.2, -w.2.1 - γ * w.2.2))
  fun_prop

/-- Global spatial Lipschitz bound
$\|\mathrm{dampedHarmonicField}(\gamma, t, x) - \mathrm{dampedHarmonicField}(\gamma, t, y)\|
\le (1 + |\gamma|)\,\|x - y\|$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem norm_dampedHarmonicField_sub_le (γ t : ℝ) (x y : ℝ × ℝ) :
    ‖dampedHarmonicField γ t x - dampedHarmonicField γ t y‖ ≤ (1 + |γ|) * ‖x - y‖ := by
  have h1 : |x.1 - y.1| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le (x - y)
  have h2 : |x.2 - y.2| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using norm_snd_le (x - y)
  rw [Prod.norm_def]
  simp only [dampedHarmonicField_fst, dampedHarmonicField_snd, Prod.fst_sub, Prod.snd_sub,
    Real.norm_eq_abs]
  refine max_le ?_ ?_
  · calc |x.2 - y.2| ≤ ‖x - y‖ := h2
      _ ≤ (1 + |γ|) * ‖x - y‖ := by nlinarith [abs_nonneg γ, norm_nonneg (x - y)]
  · have hsub : (-x.1 - γ * x.2) - (-y.1 - γ * y.2) = -((x.1 - y.1) + γ * (x.2 - y.2)) := by
      ring
    rw [hsub, abs_neg]
    calc |(x.1 - y.1) + γ * (x.2 - y.2)|
        ≤ |x.1 - y.1| + |γ * (x.2 - y.2)| := abs_add_le _ _
      _ = |x.1 - y.1| + |γ| * |x.2 - y.2| := by rw [abs_mul]
      _ ≤ ‖x - y‖ + |γ| * ‖x - y‖ :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg γ))
      _ = (1 + |γ|) * ‖x - y‖ := by ring

/-- The spatial Fréchet derivative of `PaperLib.Dynamics.dampedHarmonicField γ t` has constant trace
$-\gamma$ everywhere on $\mathbb{R} \times \mathbb{R}$. -/
theorem trace_fderiv_dampedHarmonicField (γ t : ℝ) (z : ℝ × ℝ) :
    LinearMap.trace ℝ (ℝ × ℝ)
      (fderiv ℝ (dampedHarmonicField γ t) z : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = -γ := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (-ContinuousLinearMap.fst ℝ ℝ ℝ - γ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : dampedHarmonicField γ t = L := by
    ext w <;> simp [L, dampedHarmonicField_fst, dampedHarmonicField_snd]
  rw [hL, L.fderiv, LinearMap.trace_eq_matrix_trace ℝ (Module.Basis.finTwoProd ℝ),
    Matrix.trace_fin_two]
  simp [L, LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr]

/-- For every $\gamma, t \in \mathbb{R}$, `PaperLib.Dynamics.dampedHarmonicField γ t` is conformally
symplectic on $\mathbb{R} \times \mathbb{R}$ with respect to
`PaperLib.Dynamics.planarSymplecticForm` with constant Lie rate $-\gamma$. -/
theorem isConformallySymplecticFieldOn_dampedHarmonicField (γ t : ℝ) :
    IsConformallySymplecticFieldOn planarSymplecticForm (dampedHarmonicField γ t) univ
      (fun _ ↦ -γ) := by
  have hdiff : ∀ z ∈ (univ : Set (ℝ × ℝ)), DifferentiableAt ℝ (dampedHarmonicField γ t) z :=
    fun z _ ↦ by
      change DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ (w.2, -w.1 - γ * w.2)) z
      fun_prop
  have hfield := isConformallySymplecticFieldOn_planarSymplecticForm hdiff
  rwa [show (fun z : ℝ × ℝ ↦ LinearMap.trace ℝ (ℝ × ℝ)
      (fderiv ℝ (dampedHarmonicField γ t) z : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) = fun _ ↦ -γ
    from funext (trace_fderiv_dampedHarmonicField γ t)] at hfield

/-- Global $C^1$-diffeomorphism and conformal symplecticity of the elapsed-time-$T$ evolution map
$x_0 \mapsto \Phi_\gamma(a, x_0, a + T)$ of the damped harmonic oscillator on
$\mathbb{R} \times \mathbb{R}$ with constant conformal factor $e^{-\gamma T}$. -/
theorem contDiff_and_isConformallySymplecticOn_dampedHarmonicFlow (γ a T : ℝ) :
    ContDiff ℝ 1 (fun x₀ ↦ nonautFlow dampedHarmonicField γ a x₀ (a + T)) ∧
      ContDiff ℝ 1 (fun x₀ ↦ nonautFlow dampedHarmonicField γ (a + T) x₀ a) ∧
      LeftInverse (fun x₀ ↦ nonautFlow dampedHarmonicField γ (a + T) x₀ a)
        (fun x₀ ↦ nonautFlow dampedHarmonicField γ a x₀ (a + T)) ∧
      RightInverse (fun x₀ ↦ nonautFlow dampedHarmonicField γ (a + T) x₀ a)
        (fun x₀ ↦ nonautFlow dampedHarmonicField γ a x₀ (a + T)) ∧
      IsConformallySymplecticOn planarSymplecticForm
        (fun x₀ ↦ nonautFlow dampedHarmonicField γ a x₀ (a + T)) univ
        (fun _ ↦ Real.exp (-γ * T)) := by
  have hlip : ∀ q ∈ (univ : Set ℝ), ∃ K : ℝ → ℝ,
      Continuous K ∧ ∀ t x y,
        ‖dampedHarmonicField q t x - dampedHarmonicField q t y‖ ≤ K t * ‖x - y‖ :=
    fun q _ ↦ ⟨fun _ ↦ 1 + |q|, continuous_const, norm_dampedHarmonicField_sub_le q⟩
  have hsmooth : ContDiffOn ℝ 1
      (fun w : ℝ × ℝ × (ℝ × ℝ) ↦ dampedHarmonicField w.1 w.2.1 w.2.2)
      {w | w.1 ∈ (univ : Set ℝ)} := by
    simpa using contDiffOn_dampedHarmonicField.of_le (by simp)
  obtain ⟨h1, h2, hL, hR, hCS⟩ :=
    contDiff_and_isConformallySymplecticOn_periodic_nonautFlow_of_mem
      (μ := fun q _ ↦ -q) planarSymplecticForm isOpen_univ (mem_univ γ) hlip hsmooth
      continuous_const (fun _ ↦ rfl) (isConformallySymplecticFieldOn_dampedHarmonicField γ) a
      (T := T)
  have hint : ∫ _s in (0 : ℝ)..T, -γ = -γ * T := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hint] at hCS
  exact ⟨h1, h2, hL, hR, hCS⟩

/-- Parameter-free (`Unit`-indexed) time-$T$ conformal symplecticity of the damped harmonic
oscillator $G_\gamma(t, (q, p)) = (p, -q - \gamma p)$ on $\mathbb{R} \times \mathbb{R}$ with
constant conformal factor $e^{-\gamma T}$. -/
theorem isConformallySymplecticOn_dampedHarmonicFlow_unit (γ T : ℝ) :
    ContDiff ℝ 1 (fun x₀ ↦ nonautFlow (fun _ : Unit ↦ dampedHarmonicField γ) () 0 x₀ T) ∧
      ContDiff ℝ 1 (fun x₀ ↦ nonautFlow (fun _ : Unit ↦ dampedHarmonicField γ) () T x₀ 0) ∧
      LeftInverse (fun x₀ ↦ nonautFlow (fun _ : Unit ↦ dampedHarmonicField γ) () T x₀ 0)
        (fun x₀ ↦ nonautFlow (fun _ : Unit ↦ dampedHarmonicField γ) () 0 x₀ T) ∧
      RightInverse (fun x₀ ↦ nonautFlow (fun _ : Unit ↦ dampedHarmonicField γ) () T x₀ 0)
        (fun x₀ ↦ nonautFlow (fun _ : Unit ↦ dampedHarmonicField γ) () 0 x₀ T) ∧
      IsConformallySymplecticOn planarSymplecticForm
        (fun x₀ ↦ nonautFlow (fun _ : Unit ↦ dampedHarmonicField γ) () 0 x₀ T) univ
        (fun _ ↦ Real.exp (-γ * T)) := by
  have hsmooth : ContDiff ℝ 1 (uncurry (dampedHarmonicField γ)) :=
    (contDiff_uncurry_dampedHarmonicField γ).of_le (by simp)
  have hlip : ∃ K : ℝ → ℝ, Continuous K ∧
      ∀ t x y, ‖dampedHarmonicField γ t x - dampedHarmonicField γ t y‖ ≤ K t * ‖x - y‖ :=
    ⟨fun _ ↦ 1 + |γ|, continuous_const, norm_dampedHarmonicField_sub_le γ⟩
  obtain ⟨h1, h2, hL, hR, hCS⟩ :=
    contDiff_and_isConformallySymplecticOn_nonautFlow_unit planarSymplecticForm hsmooth hlip
      (continuous_const : Continuous (fun _ : ℝ ↦ -γ))
      (isConformallySymplecticFieldOn_dampedHarmonicField γ) 0 T
  have hint : ∫ _s in (0 : ℝ)..T, -γ = -γ * T := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hint] at hCS
  exact ⟨h1, h2, hL, hR, hCS⟩

/-- Dissipative strict contraction benchmark: for positive damping $\gamma > 0$ and positive
elapsed time $T > 0$, the time-$T$ evolution map of `PaperLib.Dynamics.dampedHarmonicField γ` is
conformally symplectic on $\mathbb{R} \times \mathbb{R}$ with strictly contractive constant
conformal factor $0 < e^{-\gamma T} < 1$. -/
theorem dampedHarmonicFlow_strictly_contractive {γ T : ℝ} (hγ : 0 < γ) (hT : 0 < T) :
    IsConformallySymplecticOn planarSymplecticForm
        (fun x₀ ↦ nonautFlow dampedHarmonicField γ 0 x₀ T) univ
        (fun _ ↦ Real.exp (-γ * T)) ∧
      0 < Real.exp (-γ * T) ∧ Real.exp (-γ * T) < 1 := by
  have hflow := (contDiff_and_isConformallySymplecticOn_dampedHarmonicFlow γ 0 T).2.2.2.2
  rw [zero_add] at hflow
  exact ⟨hflow, Real.exp_pos (-γ * T), Real.exp_lt_one_iff.mpr (by nlinarith)⟩

/-- Conservative ($\gamma = 0$) benchmark: the undamped harmonic oscillator flow is globally
symplectic on $\mathbb{R} \times \mathbb{R}$ with respect to
`PaperLib.Dynamics.planarSymplecticForm`. -/
theorem isSymplecticOn_dampedHarmonicFlow_zero (a b : ℝ) :
    IsSymplecticOn planarSymplecticForm
      (fun x₀ ↦ nonautFlow dampedHarmonicField 0 a x₀ b) univ := by
  refine isSymplecticOn_nonautFlow planarSymplecticForm
    ((contDiff_uncurry_dampedHarmonicField 0).of_le (by simp))
    ⟨fun _ ↦ 1 + |(0 : ℝ)|, continuous_const, norm_dampedHarmonicField_sub_le 0⟩
    (fun t ↦ ?_) a b
  simpa [neg_zero, Pi.zero_def] using isConformallySymplecticFieldOn_dampedHarmonicField 0 t

end DampedHarmonicOscillator

end PaperLib.Dynamics
