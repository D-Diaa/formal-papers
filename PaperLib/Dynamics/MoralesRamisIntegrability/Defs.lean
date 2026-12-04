module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Complex Homogeneous Natural Hamiltonians, Darboux Points, and Yoshida Coefficients

Foundational definitions, complex Euler homogeneity identities, and non-vacuity/separation
witnesses for complex homogeneous potentials and natural Hamiltonian systems:

- Open $\mathbb{C}^\times$-scaling cones (`Dynamics.IsOpenScalingCone`) and integer-degree complex
  homogeneity (`Dynamics.IsComplexHomogeneousOn`) on general $\mathbb{C}$-scaling carriers, with
  the punctured-space specialization `Dynamics.isOpenScalingCone_ne_zero` on nontrivial normed
  $\mathbb{C}$-spaces and `Dynamics.isOpenScalingCone_puncturedPlane` on $\mathbb{C}^2$.
- Coordinate complex kinetic energy (`Dynamics.complexKineticEnergy`), natural $n$-degree-of-freedom
  Hamiltonians (`Dynamics.naturalHamiltonian`), complex coordinate gradient
  (`Dynamics.complexGrad`), complex Hessian linear endomorphism (`Dynamics.complexHessian`),
  complex Darboux points (`Dynamics.IsDarbouxPoint`), and Yoshida coefficients
  (`Dynamics.IsYoshidaCoefficient`).
- Normed-space complex Euler homogeneity identities
  (`Dynamics.fderiv_apply_self_of_isComplexHomogeneousOn`,
  `Dynamics.fderiv_smul_apply_of_isComplexHomogeneousOn`,
  `Dynamics.fderiv_fderiv_apply_self_of_isComplexHomogeneousOn`), coordinate Hessian specializations
  (`Dynamics.complexHessian_apply_self_of_isComplexHomogeneousOn`,
  `Dynamics.complexHessian_apply_of_isDarbouxPoint`,
  `Dynamics.complexHessian_symm_of_analyticAt`), and the unconditional radial Yoshida eigenvalue
  $k - 1$ at every complex Darboux point (`Dynamics.isYoshidaCoefficient_radial_of_isDarbouxPoint`).
- Domain-authentic positive and negative separation witnesses on $\mathbb{C}^2$ for all four core
  predicates.

## Main declarations

- `Dynamics.IsOpenScalingCone`, `Dynamics.isOpenScalingCone_ne_zero`,
  `Dynamics.isOpenScalingCone_puncturedPlane`: open $\mathbb{C}^\times$-scaling cones and punctured
  normed-space instances.
- `Dynamics.IsComplexHomogeneousOn`, `Dynamics.complexKineticEnergy`,
  `Dynamics.naturalHamiltonian`: integer-degree complex homogeneity and natural complex
  Hamiltonians $H(p, q) = \frac{1}{2}\sum_i p_i^2 + U(q)$.
- `Dynamics.complexGrad`, `Dynamics.complexHessian`, `Dynamics.IsDarbouxPoint`,
  `Dynamics.IsYoshidaCoefficient`: complex coordinate gradient $\nabla U$, complex Hessian
  endomorphism $D^2 U(c)$, Darboux points $\nabla U(c) = c$, and Yoshida coefficients.
- `Dynamics.fderiv_apply_self_of_isComplexHomogeneousOn`,
  `Dynamics.fderiv_smul_apply_of_isComplexHomogeneousOn`,
  `Dynamics.fderiv_fderiv_apply_self_of_isComplexHomogeneousOn`,
  `Dynamics.complexHessian_apply_self_of_isComplexHomogeneousOn`,
  `Dynamics.complexHessian_apply_of_isDarbouxPoint`,
  `Dynamics.isYoshidaCoefficient_radial_of_isDarbouxPoint`,
  `Dynamics.complexHessian_symm_of_analyticAt`: complex Euler homogeneity identities, unconditional
  radial Yoshida coefficient $k - 1$, and complex Hessian symmetry.

## Source correspondence

- `\label{sec:complex_homogeneous_hamiltonians}`: module overview of complex homogeneous natural
  Hamiltonians, Darboux points, and Yoshida coefficients.
- `\label{def:complex_homogeneous_hamiltonian}`: `Dynamics.IsOpenScalingCone`,
  `Dynamics.isOpenScalingCone_def`, `Dynamics.isOpenScalingCone_iff`,
  `Dynamics.IsOpenScalingCone.isOpen`, `Dynamics.IsOpenScalingCone.nonempty`,
  `Dynamics.IsOpenScalingCone.smul_mem`, `Dynamics.isOpenScalingCone_univ`,
  `Dynamics.isOpenScalingCone_ne_zero`,
  `Dynamics.isOpenScalingCone_puncturedPlane`, `Dynamics.IsComplexHomogeneousOn`,
  `Dynamics.isComplexHomogeneousOn_def`, `Dynamics.isComplexHomogeneousOn_iff`,
  `Dynamics.IsComplexHomogeneousOn.mono`, `Dynamics.complexKineticEnergy`,
  `Dynamics.complexKineticEnergy_def`, `Dynamics.complexKineticEnergy_apply`,
  `Dynamics.complexKineticEnergy_zero`, `Dynamics.naturalHamiltonian`,
  `Dynamics.naturalHamiltonian_def`, `Dynamics.naturalHamiltonian_apply`.
- `\label{def:darboux_points_yoshida_coefficients}`: `Dynamics.complexGrad`,
  `Dynamics.complexGrad_def`, `Dynamics.complexGrad_apply`, `Dynamics.complexHessian`,
  `Dynamics.complexHessian_def`, `Dynamics.complexHessian_apply`, `Dynamics.IsDarbouxPoint`,
  `Dynamics.isDarbouxPoint_def`, `Dynamics.isDarbouxPoint_iff`, `Dynamics.IsDarbouxPoint.mem`,
  `Dynamics.IsDarbouxPoint.ne_zero`, `Dynamics.IsDarbouxPoint.analyticAt`,
  `Dynamics.IsDarbouxPoint.complexGrad_eq`, `Dynamics.IsDarbouxPoint.mono`,
  `Dynamics.IsYoshidaCoefficient`, `Dynamics.isYoshidaCoefficient_def`,
  `Dynamics.isYoshidaCoefficient_iff`.
- `\label{prop:euler_homogeneity_radial_yoshida}`:
  `Dynamics.fderiv_apply_self_of_isComplexHomogeneousOn`,
  `Dynamics.fderiv_smul_apply_of_isComplexHomogeneousOn`,
  `Dynamics.fderiv_fderiv_apply_self_of_isComplexHomogeneousOn`,
  `Dynamics.complexHessian_apply_self_of_isComplexHomogeneousOn`,
  `Dynamics.complexHessian_apply_of_isDarbouxPoint`,
  `Dynamics.isYoshidaCoefficient_radial_of_isDarbouxPoint`,
  `Dynamics.complexHessian_symm_of_analyticAt`.
- `\label{lem:defs_separation_witnesses}`:
  `Dynamics.exists_nontrivial_isOpenScalingCone`,
  `Dynamics.exists_nontrivial_not_isOpenScalingCone`,
  `Dynamics.exists_nontrivial_isComplexHomogeneousOn`,
  `Dynamics.exists_nontrivial_not_isComplexHomogeneousOn`,
  `Dynamics.exists_nontrivial_isDarbouxPoint`,
  `Dynamics.exists_nontrivial_not_isDarbouxPoint`,
  `Dynamics.exists_nontrivial_isYoshidaCoefficient`,
  `Dynamics.exists_nontrivial_not_isYoshidaCoefficient`.
-/

@[expose] public section

namespace Dynamics

section ScalingCone

variable {E : Type*} [TopologicalSpace E] [SMul ℂ E]

/-- An open $\mathbb{C}^\times$-scaling-invariant cone $\Omega \subseteq E$ in a topological space
$E$ equipped with a scalar action of $\mathbb{C}$: $\Omega$ is open, nonempty, and closed under
action by every nonzero complex scalar $\zeta \in \mathbb{C} \setminus \{0\}$. -/
def IsOpenScalingCone (Ω : Set E) : Prop :=
  IsOpen Ω ∧ Ω.Nonempty ∧ ∀ ζ : ℂ, ζ ≠ 0 → ∀ q ∈ Ω, ζ • q ∈ Ω

/-- Definitional equality for `IsOpenScalingCone`. -/
lemma isOpenScalingCone_def (Ω : Set E) :
    IsOpenScalingCone Ω =
      (IsOpen Ω ∧ Ω.Nonempty ∧ ∀ ζ : ℂ, ζ ≠ 0 → ∀ q ∈ Ω, ζ • q ∈ Ω) :=
  rfl

/-- Unfolding equivalence characterizing `IsOpenScalingCone`. -/
@[simp, grind =]
lemma isOpenScalingCone_iff {Ω : Set E} :
    IsOpenScalingCone Ω ↔
      IsOpen Ω ∧ Ω.Nonempty ∧ ∀ ζ : ℂ, ζ ≠ 0 → ∀ q ∈ Ω, ζ • q ∈ Ω :=
  Iff.rfl

/-- Every open scaling cone $\Omega \subseteq E$ is open in $E$. -/
lemma IsOpenScalingCone.isOpen {Ω : Set E} (hΩ : IsOpenScalingCone Ω) : IsOpen Ω :=
  hΩ.1

/-- Every open scaling cone $\Omega \subseteq E$ is nonempty. -/
lemma IsOpenScalingCone.nonempty {Ω : Set E} (hΩ : IsOpenScalingCone Ω) : Ω.Nonempty :=
  hΩ.2.1

/-- Every open scaling cone $\Omega \subseteq E$ is invariant under scaling by nonzero complex
numbers $\zeta \in \mathbb{C} \setminus \{0\}$. -/
lemma IsOpenScalingCone.smul_mem {Ω : Set E} (hΩ : IsOpenScalingCone Ω)
    {ζ : ℂ} (hζ : ζ ≠ 0) {q : E} (hq : q ∈ Ω) : ζ • q ∈ Ω :=
  hΩ.2.2 ζ hζ q hq

/-- In any nonempty topological space $E$ with a $\mathbb{C}$-action, the full space
$E$ is an open scaling cone. -/
theorem isOpenScalingCone_univ [Nonempty E] : IsOpenScalingCone (Set.univ : Set E) :=
  ⟨isOpen_univ, Set.univ_nonempty,
    fun ζ ↦ imp_intro fun q ↦ imp_intro (Set.mem_univ (ζ • q))⟩

end ScalingCone

section ScalingConeNormed

/-- In any nontrivial normed $\mathbb{C}$-vector space $E$, the punctured space
$E \setminus \{0\}$ is an open scaling cone. -/
theorem isOpenScalingCone_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] :
    IsOpenScalingCone {q : E | q ≠ 0} := by
  obtain ⟨q₀, hq₀⟩ := exists_ne (0 : E)
  exact ⟨isOpen_ne, ⟨q₀, hq₀⟩, fun ζ hζ q hq ↦ smul_ne_zero hζ hq⟩

/-- The punctured complex plane $\mathbb{C}^2 \setminus \{0\}$ is an open scaling cone. -/
theorem isOpenScalingCone_puncturedPlane :
    IsOpenScalingCone {q : Fin 2 → ℂ | q ≠ 0} :=
  isOpenScalingCone_ne_zero

end ScalingConeNormed

section ComplexHomogeneous

variable {E : Type*} [SMul ℂ E]

/-- Complex Euler homogeneity of integer degree $k \in \mathbb{Z}$ for a function
$U : E \to \mathbb{C}$ on a subset $\Omega \subseteq E$ of a carrier with a $\mathbb{C}$-action:
$U(\zeta q) = \zeta^k U(q)$ for all $\zeta \in \mathbb{C} \setminus \{0\}$ and $q \in \Omega$. -/
def IsComplexHomogeneousOn (k : ℤ) (U : E → ℂ) (Ω : Set E) : Prop :=
  ∀ ζ : ℂ, ζ ≠ 0 → ∀ q ∈ Ω, U (ζ • q) = ζ ^ k * U q

/-- Definitional equality for `IsComplexHomogeneousOn`. -/
lemma isComplexHomogeneousOn_def (k : ℤ) (U : E → ℂ) (Ω : Set E) :
    IsComplexHomogeneousOn k U Ω =
      (∀ ζ : ℂ, ζ ≠ 0 → ∀ q ∈ Ω, U (ζ • q) = ζ ^ k * U q) :=
  rfl

/-- Unfolding equivalence characterizing `IsComplexHomogeneousOn`. -/
@[simp, grind =]
lemma isComplexHomogeneousOn_iff {k : ℤ} {U : E → ℂ} {Ω : Set E} :
    IsComplexHomogeneousOn k U Ω ↔
      ∀ ζ : ℂ, ζ ≠ 0 → ∀ q ∈ Ω, U (ζ • q) = ζ ^ k * U q :=
  Iff.rfl

/-- Restriction of integer-degree complex homogeneity from $\Omega_2$ to a subset
$\Omega_1 \subseteq \Omega_2$. -/
lemma IsComplexHomogeneousOn.mono {k : ℤ} {U : E → ℂ} {Ω₁ Ω₂ : Set E}
    (h : IsComplexHomogeneousOn k U Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    IsComplexHomogeneousOn k U Ω₁ :=
  fun ζ hζ q hq ↦ h ζ hζ q (hsub hq)

end ComplexHomogeneous

section CoordinateHamiltonianAndDarboux

/-- The complex kinetic energy $T(p) = \frac{1}{2} \sum_{i=0}^{n-1} p_i^2$ on $\mathbb{C}^n$. -/
noncomputable def complexKineticEnergy {n : ℕ} (p : Fin n → ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * ∑ i : Fin n, p i ^ 2

/-- Definitional equality for `complexKineticEnergy`. -/
lemma complexKineticEnergy_def {n : ℕ} :
    complexKineticEnergy (n := n) = fun p ↦ (2 : ℂ)⁻¹ * ∑ i : Fin n, p i ^ 2 :=
  rfl

/-- Evaluation formula for `complexKineticEnergy`. -/
@[simp, grind =]
lemma complexKineticEnergy_apply {n : ℕ} (p : Fin n → ℂ) :
    complexKineticEnergy p = (2 : ℂ)⁻¹ * ∑ i : Fin n, p i ^ 2 :=
  rfl

/-- The complex kinetic energy vanishes at zero momentum. -/
lemma complexKineticEnergy_zero {n : ℕ} :
    complexKineticEnergy (0 : Fin n → ℂ) = 0 := by
  simp

/-- The natural complex $n$-degree-of-freedom Hamiltonian
$H(p, q) = \frac{1}{2}\sum_{i=0}^{n-1} p_i^2 + U(q)$ on $\mathbb{C}^n \times \mathbb{C}^n$. -/
noncomputable def naturalHamiltonian {n : ℕ} (U : (Fin n → ℂ) → ℂ)
    (z : (Fin n → ℂ) × (Fin n → ℂ)) : ℂ :=
  complexKineticEnergy z.1 + U z.2

/-- Definitional equality for `naturalHamiltonian`. -/
lemma naturalHamiltonian_def {n : ℕ} (U : (Fin n → ℂ) → ℂ) :
    naturalHamiltonian U = fun z ↦ complexKineticEnergy z.1 + U z.2 :=
  rfl

/-- Evaluation formula for `naturalHamiltonian`. -/
@[simp, grind =]
lemma naturalHamiltonian_apply {n : ℕ} (U : (Fin n → ℂ) → ℂ)
    (z : (Fin n → ℂ) × (Fin n → ℂ)) :
    naturalHamiltonian U z = complexKineticEnergy z.1 + U z.2 :=
  rfl

/-- The complex coordinate gradient $\nabla U(q) \in \mathbb{C}^n$ of
$U : (\mathrm{Fin}\, n \to \mathbb{C}) \to \mathbb{C}$ at $q$, with $i$-th component
$DU(q)(e_i) = \frac{\partial U}{\partial q_i}(q)$. -/
noncomputable def complexGrad {n : ℕ} (U : (Fin n → ℂ) → ℂ) (q : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ fderiv ℂ U q (Pi.single i 1)

/-- Definitional equality for `complexGrad`. -/
lemma complexGrad_def {n : ℕ} (U : (Fin n → ℂ) → ℂ) :
    complexGrad U = fun q i ↦ fderiv ℂ U q (Pi.single i 1) :=
  rfl

/-- Coordinate evaluation formula for `complexGrad`. -/
@[simp, grind =]
lemma complexGrad_apply {n : ℕ} (U : (Fin n → ℂ) → ℂ) (q : Fin n → ℂ) (i : Fin n) :
    complexGrad U q i = fderiv ℂ U q (Pi.single i 1) :=
  rfl

/-- The complex Hessian linear endomorphism $D^2 U(c) \in \mathrm{End}_{\mathbb{C}}(\mathbb{C}^n)$
of $U : (\mathrm{Fin}\, n \to \mathbb{C}) \to \mathbb{C}$ at $c \in \mathbb{C}^n$, mapping
$v \in \mathbb{C}^n$ to the vector with $i$-th component
$D(DU)(c)(v)(e_i) = \sum_j \frac{\partial^2 U}{\partial q_j \partial q_i}(c) v_j$. -/
noncomputable def complexHessian {n : ℕ} (U : (Fin n → ℂ) → ℂ) (c : Fin n → ℂ) :
    Module.End ℂ (Fin n → ℂ) where
  toFun v i := fderiv ℂ (fderiv ℂ U) c v (Pi.single i 1)
  map_add' v w := by ext i; simp
  map_smul' a v := by ext i; simp

/-- Definitional equality for the underlying function of `complexHessian`. -/
lemma complexHessian_def {n : ℕ} (U : (Fin n → ℂ) → ℂ) (c : Fin n → ℂ) :
    ⇑(complexHessian U c) = fun v i ↦ fderiv ℂ (fderiv ℂ U) c v (Pi.single i 1) :=
  rfl

/-- Coordinate evaluation formula for `complexHessian`. -/
@[simp, grind =]
lemma complexHessian_apply {n : ℕ} (U : (Fin n → ℂ) → ℂ) (c v : Fin n → ℂ) (i : Fin n) :
    complexHessian U c v i = fderiv ℂ (fderiv ℂ U) c v (Pi.single i 1) :=
  rfl

/-- A nonzero point $c \in \Omega \setminus \{0\}$ is a complex Darboux point of
$U : (\mathrm{Fin}\, n \to \mathbb{C}) \to \mathbb{C}$ on $\Omega$ if $U$ is complex-analytic at
$c$ and satisfies the equilibrium homothety equation $\nabla U(c) = c$. -/
def IsDarbouxPoint {n : ℕ} (U : (Fin n → ℂ) → ℂ) (Ω : Set (Fin n → ℂ))
    (c : Fin n → ℂ) : Prop :=
  c ∈ Ω ∧ c ≠ 0 ∧ AnalyticAt ℂ U c ∧ complexGrad U c = c

/-- Definitional equality for `IsDarbouxPoint`. -/
lemma isDarbouxPoint_def {n : ℕ} (U : (Fin n → ℂ) → ℂ) (Ω : Set (Fin n → ℂ))
    (c : Fin n → ℂ) :
    IsDarbouxPoint U Ω c = (c ∈ Ω ∧ c ≠ 0 ∧ AnalyticAt ℂ U c ∧ complexGrad U c = c) :=
  rfl

/-- Unfolding equivalence characterizing `IsDarbouxPoint`. -/
@[simp, grind =]
lemma isDarbouxPoint_iff {n : ℕ} {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    {c : Fin n → ℂ} :
    IsDarbouxPoint U Ω c ↔ c ∈ Ω ∧ c ≠ 0 ∧ AnalyticAt ℂ U c ∧ complexGrad U c = c :=
  Iff.rfl

/-- Every complex Darboux point of $U$ on $\Omega$ belongs to $\Omega$. -/
lemma IsDarbouxPoint.mem {n : ℕ} {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    {c : Fin n → ℂ} (h : IsDarbouxPoint U Ω c) : c ∈ Ω :=
  h.1

/-- Every complex Darboux point is nonzero. -/
lemma IsDarbouxPoint.ne_zero {n : ℕ} {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    {c : Fin n → ℂ} (h : IsDarbouxPoint U Ω c) : c ≠ 0 :=
  h.2.1

/-- A potential $U$ is complex-analytic at every complex Darboux point. -/
lemma IsDarbouxPoint.analyticAt {n : ℕ} {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    {c : Fin n → ℂ} (h : IsDarbouxPoint U Ω c) : AnalyticAt ℂ U c :=
  h.2.2.1

/-- At a complex Darboux point $c$, the complex coordinate gradient satisfies $\nabla U(c) = c$. -/
lemma IsDarbouxPoint.complexGrad_eq {n : ℕ} {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    {c : Fin n → ℂ} (h : IsDarbouxPoint U Ω c) : complexGrad U c = c :=
  h.2.2.2

/-- Enlarging the configuration domain $\Omega_1 \subseteq \Omega_2$ preserves complex Darboux
points. -/
lemma IsDarbouxPoint.mono {n : ℕ} {U : (Fin n → ℂ) → ℂ} {Ω₁ Ω₂ : Set (Fin n → ℂ)}
    {c : Fin n → ℂ} (h : IsDarbouxPoint U Ω₁ c) (hsub : Ω₁ ⊆ Ω₂) :
    IsDarbouxPoint U Ω₂ c :=
  ⟨hsub h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- A complex number $\lambda \in \mathbb{C}$ is a Yoshida coefficient of
$U : (\mathrm{Fin}\, n \to \mathbb{C}) \to \mathbb{C}$ at $c \in \mathbb{C}^n$ if $\lambda$ is an
eigenvalue of the complex Hessian endomorphism $D^2 U(c)$. -/
def IsYoshidaCoefficient {n : ℕ} (U : (Fin n → ℂ) → ℂ) (c : Fin n → ℂ) (lam : ℂ) : Prop :=
  Module.End.HasEigenvalue (complexHessian U c) lam

/-- Definitional equality for `IsYoshidaCoefficient`. -/
lemma isYoshidaCoefficient_def {n : ℕ} (U : (Fin n → ℂ) → ℂ) (c : Fin n → ℂ) (lam : ℂ) :
    IsYoshidaCoefficient U c lam = Module.End.HasEigenvalue (complexHessian U c) lam :=
  rfl

/-- Unfolding equivalence characterizing `IsYoshidaCoefficient`. -/
@[simp, grind =]
lemma isYoshidaCoefficient_iff {n : ℕ} {U : (Fin n → ℂ) → ℂ} {c : Fin n → ℂ} {lam : ℂ} :
    IsYoshidaCoefficient U c lam ↔ Module.End.HasEigenvalue (complexHessian U c) lam :=
  Iff.rfl

end CoordinateHamiltonianAndDarboux

section EulerHomogeneityNormed

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **First Complex Euler Homogeneity Identity**: if $U : E \to \mathbb{C}$ on a normed
$\mathbb{C}$-vector space $E$ is homogeneous of integer degree $k \in \mathbb{Z}$ on
$\Omega \subseteq E$ and complex-differentiable at $c \in \Omega$, then $DU(c)(c) = k U(c)$. -/
theorem fderiv_apply_self_of_isComplexHomogeneousOn {k : ℤ}
    {U : E → ℂ} {Ω : Set E} (hhom : IsComplexHomogeneousOn k U Ω)
    {c : E} (hc : c ∈ Ω) (hdiff : DifferentiableAt ℂ U c) :
    fderiv ℂ U c c = (k : ℂ) * U c := by
  have hf : HasFDerivAt U (fderiv ℂ U c) ((1 : ℂ) • c) := by
    rw [one_smul]; exact hdiff.hasFDerivAt
  have hg : HasDerivAt (fun ζ : ℂ ↦ ζ • c) c 1 := by
    simpa [one_smul] using (hasDerivAt_id (1 : ℂ)).smul_const c
  have h1 : HasDerivAt (fun ζ : ℂ ↦ U (ζ • c)) (fderiv ℂ U c c) 1 := by
    simpa [Function.comp_def] using hf.comp_hasDerivAt (1 : ℂ) hg
  have heq : (fun ζ : ℂ ↦ U (ζ • c)) =ᶠ[𝓝 (1 : ℂ)] (fun ζ ↦ ζ ^ k * U c) := by
    filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with ζ hζ
    exact hhom ζ hζ c hc
  have h2 := ((hasDerivAt_zpow k (1 : ℂ) (Or.inl one_ne_zero)).mul_const
    (U c)).congr_of_eventuallyEq heq
  simpa [one_zpow, mul_one] using h1.unique h2

/-- **Scaling Law of the Complex Fréchet Derivative**: if $U : E \to \mathbb{C}$ on a normed
$\mathbb{C}$-vector space $E$ is complex-analytic on an open scaling cone $\Omega \subseteq E$ and
homogeneous of integer degree $k \in \mathbb{Z}$ on $\Omega$, then
$DU(\zeta c)(v) = \zeta^{k - 1} DU(c)(v)$ for all $\zeta \in \mathbb{C} \setminus \{0\}$,
$c \in \Omega$, and $v \in E$. -/
theorem fderiv_smul_apply_of_isComplexHomogeneousOn {k : ℤ}
    {U : E → ℂ} {Ω : Set E} (hcone : IsOpenScalingCone Ω)
    (hhom : IsComplexHomogeneousOn k U Ω) (hU : AnalyticOnNhd ℂ U Ω)
    {ζ : ℂ} (hζ : ζ ≠ 0) {c : E} (hc : c ∈ Ω) (v : E) :
    fderiv ℂ U (ζ • c) v = ζ ^ (k - 1) * fderiv ℂ U c v := by
  have hloc : (U ∘ fun q : E ↦ ζ • q) =ᶠ[𝓝 c] (fun q ↦ ζ ^ k * U q) := by
    filter_upwards [hcone.isOpen.mem_nhds hc] with q hq using hhom ζ hζ q hq
  have hcomb : ζ * fderiv ℂ U (ζ • c) v = ζ ^ k * fderiv ℂ U c v := by
    have hfd := DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hloc) v
    have hl := ((hU (ζ • c) (hcone.smul_mem hζ hc)).differentiableAt.hasFDerivAt.comp c
      ((hasFDerivAt_id c).const_smul ζ)).fderiv
    have hr := ((hU c hc).differentiableAt.hasFDerivAt.const_mul (ζ ^ k)).fderiv
    rw [hl, hr] at hfd
    simpa [smul_eq_mul] using hfd
  calc fderiv ℂ U (ζ • c) v = ζ⁻¹ * (ζ * fderiv ℂ U (ζ • c) v) := by field_simp [hζ]
    _ = ζ⁻¹ * (ζ ^ k * fderiv ℂ U c v) := by rw [hcomb]
    _ = ζ ^ (k - 1) * fderiv ℂ U c v := by
      rw [← mul_assoc, ← zpow_neg_one, ← zpow_add₀ hζ]
      congr 2
      omega

/-- **Second Complex Euler Homogeneity Identity**: if $U : E \to \mathbb{C}$ on a normed
$\mathbb{C}$-vector space $E$ is complex-analytic on an open scaling cone $\Omega \subseteq E$ and
homogeneous of integer degree $k \in \mathbb{Z}$ on $\Omega$, then
$D(DU)(c)(c)(v) = (k - 1) DU(c)(v)$ for all $c \in \Omega$ and $v \in E$. -/
theorem fderiv_fderiv_apply_self_of_isComplexHomogeneousOn {k : ℤ}
    {U : E → ℂ} {Ω : Set E} (hcone : IsOpenScalingCone Ω)
    (hhom : IsComplexHomogeneousOn k U Ω) (hU : AnalyticOnNhd ℂ U Ω)
    {c : E} (hc : c ∈ Ω) (v : E) :
    fderiv ℂ (fderiv ℂ U) c c v = ((k : ℂ) - 1) * fderiv ℂ U c v := by
  have hhom' : IsComplexHomogeneousOn (k - 1) (fun q : E ↦ fderiv ℂ U q v) Ω :=
    fun ζ hζ q hq ↦ fderiv_smul_apply_of_isComplexHomogeneousOn hcone hhom hU hζ hq v
  have hfd : HasFDerivAt (fun q : E ↦ fderiv ℂ U q v)
      ((ContinuousLinearMap.apply ℂ ℂ v).comp (fderiv ℂ (fderiv ℂ U) c)) c :=
    (ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp c
      (((hU.fderiv_of_isOpen hcone.isOpen) c hc).differentiableAt.hasFDerivAt)
  have heuler := fderiv_apply_self_of_isComplexHomogeneousOn hhom' hc hfd.differentiableAt
  rw [hfd.fderiv] at heuler
  simpa [Int.cast_sub, Int.cast_one] using heuler

end EulerHomogeneityNormed

section EulerHomogeneityCoord

/-- Evaluating the complex Hessian operator $D^2 U(c)$ on the radial vector $c$ of a degree-$k$
complex-homogeneous analytic potential on an open scaling cone $\Omega \subseteq \mathbb{C}^n$
yields $(k - 1)\nabla U(c)$. -/
theorem complexHessian_apply_self_of_isComplexHomogeneousOn {n : ℕ} {k : ℤ}
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)} (hcone : IsOpenScalingCone Ω)
    (hhom : IsComplexHomogeneousOn k U Ω) (hU : AnalyticOnNhd ℂ U Ω)
    {c : Fin n → ℂ} (hc : c ∈ Ω) :
    complexHessian U c c = ((k : ℂ) - 1) • complexGrad U c := by
  ext i
  simp only [complexHessian_apply, Pi.smul_apply, smul_eq_mul, complexGrad_apply]
  exact fderiv_fderiv_apply_self_of_isComplexHomogeneousOn hcone hhom hU hc (Pi.single i 1)

/-- At a complex Darboux point $c$ of a degree-$k$ complex-homogeneous analytic potential $U$ on
an open scaling cone $\Omega \subseteq \mathbb{C}^n$, the radial vector $c$ satisfies
$D^2 U(c)(c) = (k - 1) c$. -/
theorem complexHessian_apply_of_isDarbouxPoint {n : ℕ} {k : ℤ}
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)} (hcone : IsOpenScalingCone Ω)
    (hhom : IsComplexHomogeneousOn k U Ω) (hU : AnalyticOnNhd ℂ U Ω)
    {c : Fin n → ℂ} (hdarb : IsDarbouxPoint U Ω c) :
    complexHessian U c c = ((k : ℂ) - 1) • c := by
  rw [complexHessian_apply_self_of_isComplexHomogeneousOn hcone hhom hU hdarb.mem,
    hdarb.complexGrad_eq]

/-- **Unconditional Radial Yoshida Coefficient**: at every complex Darboux point
$c \in \Omega \setminus \{0\}$ of a complex-analytic potential $U$ homogeneous of integer degree
$k \in \mathbb{Z}$ on an open scaling cone $\Omega \subseteq \mathbb{C}^n$, $k - 1$ is a Yoshida
coefficient of $U$ at $c$ (with eigenvector $c$). -/
theorem isYoshidaCoefficient_radial_of_isDarbouxPoint {n : ℕ} {k : ℤ}
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)} (hcone : IsOpenScalingCone Ω)
    (hhom : IsComplexHomogeneousOn k U Ω) (hU : AnalyticOnNhd ℂ U Ω)
    {c : Fin n → ℂ} (hdarb : IsDarbouxPoint U Ω c) :
    IsYoshidaCoefficient U c ((k : ℂ) - 1) := by
  rw [isYoshidaCoefficient_iff]
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hdarb.ne_zero⟩
  rw [Module.End.mem_eigenspace_iff]
  exact complexHessian_apply_of_isDarbouxPoint hcone hhom hU hdarb

/-- Symmetry of the complex Hessian matrix entries at any point where $U$ is complex-analytic:
$D^2 U(c)(e_i)_j = D^2 U(c)(e_j)_i$. -/
theorem complexHessian_symm_of_analyticAt {n : ℕ} {U : (Fin n → ℂ) → ℂ}
    {c : Fin n → ℂ} (hU : AnalyticAt ℂ U c) (i j : Fin n) :
    complexHessian U c (Pi.single i 1) j = complexHessian U c (Pi.single j 1) i := by
  rw [complexHessian_apply, complexHessian_apply]
  have hsymm : IsSymmSndFDerivAt ℂ U c :=
    (hU.contDiffAt (n := (2 : WithTop ℕ∞))).isSymmSndFDerivAt (by simp)
  exact hsymm.eq (Pi.single i 1) (Pi.single j 1)

end EulerHomogeneityCoord

section SeparationWitnesses

private noncomputable def twoDimOscPotential (q : Fin 2 → ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (q 0 ^ 2 + q 1 ^ 2)

private lemma single_zero_one_ne_zero : (Pi.single 0 1 : Fin 2 → ℂ) ≠ 0 := by
  intro h
  have h0 := congr_fun h 0
  simp at h0

private lemma analyticAt_twoDimOscPotential (q : Fin 2 → ℂ) :
    AnalyticAt ℂ twoDimOscPotential q := by
  have h0 : AnalyticAt ℂ (fun x : Fin 2 → ℂ ↦ x 0) q :=
    (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).analyticAt q
  have h1 : AnalyticAt ℂ (fun x : Fin 2 → ℂ ↦ x 1) q :=
    (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).analyticAt q
  exact analyticAt_const.mul ((h0.pow 2).add (h1.pow 2))

private lemma analyticOnNhd_twoDimOscPotential (Ω : Set (Fin 2 → ℂ)) :
    AnalyticOnNhd ℂ twoDimOscPotential Ω :=
  fun q ↦ imp_intro (analyticAt_twoDimOscPotential q)

private lemma isComplexHomogeneousOn_twoDimOscPotential (Ω : Set (Fin 2 → ℂ)) :
    IsComplexHomogeneousOn 2 twoDimOscPotential Ω := by
  intro ζ
  refine imp_intro fun q ↦ imp_intro ?_
  simp only [twoDimOscPotential, Pi.smul_apply, smul_eq_mul, zpow_two]
  ring

private lemma hasFDerivAt_twoDimOscPotential (q : Fin 2 → ℂ) :
    HasFDerivAt twoDimOscPotential
      (q 0 • ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2) +
        q 1 • ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)) q := by
  let p0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)
  let p1 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)
  have h0 : HasFDerivAt (fun x : Fin 2 → ℂ ↦ x 0) p0 q := p0.hasFDerivAt
  have h1 : HasFDerivAt (fun x : Fin 2 → ℂ ↦ x 1) p1 q := p1.hasFDerivAt
  have hraw : HasFDerivAt twoDimOscPotential
      ((2 : ℂ)⁻¹ • (((2 : ℕ) • q 0 ^ (2 - 1)) • p0 + ((2 : ℕ) • q 1 ^ (2 - 1)) • p1)) q :=
    HasFDerivAt.const_mul (HasFDerivAt.add (HasFDerivAt.pow h0 2) (HasFDerivAt.pow h1 2))
      (2 : ℂ)⁻¹
  have hlin : (2 : ℂ)⁻¹ • (((2 : ℕ) • q 0 ^ (2 - 1)) • p0 + ((2 : ℕ) • q 1 ^ (2 - 1)) • p1) =
      q 0 • p0 + q 1 • p1 := by
    ext v
    simp [p0, p1, smul_eq_mul]
    ring
  rwa [hlin] at hraw

/-- Non-vacuity witness for `IsOpenScalingCone` on the nontrivial configuration space
$\mathbb{C}^2$: the punctured plane $\mathbb{C}^2 \setminus \{0\}$ is a proper open scaling
cone. -/
theorem exists_nontrivial_isOpenScalingCone :
    ∃ Ω : Set (Fin 2 → ℂ), IsOpenScalingCone Ω ∧ Ω ≠ Set.univ := by
  refine ⟨{q : Fin 2 → ℂ | q ≠ 0}, isOpenScalingCone_puncturedPlane, ?_⟩
  intro huniv
  have hmem : (0 : Fin 2 → ℂ) ∈ ({q : Fin 2 → ℂ | q ≠ 0} : Set (Fin 2 → ℂ)) := by
    rw [huniv]
    exact Set.mem_univ 0
  exact hmem rfl

/-- Non-tautology witness for `IsOpenScalingCone` on $\mathbb{C}^2$: the singleton $\{0\}$ is
nonempty yet not an open scaling cone. -/
theorem exists_nontrivial_not_isOpenScalingCone :
    ∃ Ω : Set (Fin 2 → ℂ), Ω.Nonempty ∧ ¬ IsOpenScalingCone Ω := by
  refine ⟨{0}, Set.singleton_nonempty 0, fun h ↦ ?_⟩
  obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.mp h.isOpen 0 rfl
  let v : Fin 2 → ℂ := Function.const (Fin 2) ((r / 2 : ℝ) : ℂ)
  have hv : v ∈ Metric.ball (0 : Fin 2 → ℂ) r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr0]
    intro i
    simp [v, abs_of_pos hr0, half_lt_self hr0]
  have hv0 : v = 0 := hball hv
  have h0 : ((r / 2 : ℝ) : ℂ) = 0 := congr_fun hv0 0
  norm_cast at h0
  linarith

/-- Non-vacuity witness for `IsComplexHomogeneousOn` on $\mathbb{C}^2$: the nonzero quadratic
potential $U(q_0, q_1) = \frac{1}{2}(q_0^2 + q_1^2)$ is homogeneous of degree $2$ on the open
scaling cone $\mathbb{C}^2 \setminus \{0\}$. -/
theorem exists_nontrivial_isComplexHomogeneousOn :
    ∃ (U : (Fin 2 → ℂ) → ℂ) (Ω : Set (Fin 2 → ℂ)),
      IsOpenScalingCone Ω ∧ U ≠ 0 ∧ IsComplexHomogeneousOn 2 U Ω := by
  refine ⟨twoDimOscPotential, {q : Fin 2 → ℂ | q ≠ 0}, isOpenScalingCone_puncturedPlane, ?_,
    isComplexHomogeneousOn_twoDimOscPotential {q : Fin 2 → ℂ | q ≠ 0}⟩
  intro hzero
  have hval : twoDimOscPotential (Pi.single 0 1) = 0 := congr_fun hzero (Pi.single 0 1)
  norm_num [twoDimOscPotential] at hval

/-- Non-tautology witness for `IsComplexHomogeneousOn` on $\mathbb{C}^2$: the constant-$1$
potential is not homogeneous of degree $2$ on $\mathbb{C}^2$. -/
theorem exists_nontrivial_not_isComplexHomogeneousOn :
    ∃ (U : (Fin 2 → ℂ) → ℂ) (Ω : Set (Fin 2 → ℂ)),
      IsOpenScalingCone Ω ∧ ¬ IsComplexHomogeneousOn 2 U Ω := by
  refine ⟨Function.const (Fin 2 → ℂ) (1 : ℂ), Set.univ, isOpenScalingCone_univ, fun h ↦ ?_⟩
  have h2 := h 2 two_ne_zero 0 (Set.mem_univ 0)
  norm_num at h2

/-- Non-vacuity witness for `IsDarbouxPoint` on $\mathbb{C}^2$: $c = (1, 0)$ is a complex Darboux
point of the degree-$2$ homogeneous potential $U(q_0, q_1) = \frac{1}{2}(q_0^2 + q_1^2)$ on
$\mathbb{C}^2 \setminus \{0\}$. -/
theorem exists_nontrivial_isDarbouxPoint :
    ∃ (U : (Fin 2 → ℂ) → ℂ) (Ω : Set (Fin 2 → ℂ)) (c : Fin 2 → ℂ),
      IsOpenScalingCone Ω ∧ IsComplexHomogeneousOn 2 U Ω ∧
        AnalyticOnNhd ℂ U Ω ∧ IsDarbouxPoint U Ω c := by
  refine ⟨twoDimOscPotential, {q : Fin 2 → ℂ | q ≠ 0}, Pi.single 0 1,
    isOpenScalingCone_puncturedPlane,
    isComplexHomogeneousOn_twoDimOscPotential {q : Fin 2 → ℂ | q ≠ 0},
    analyticOnNhd_twoDimOscPotential {q : Fin 2 → ℂ | q ≠ 0},
    single_zero_one_ne_zero, single_zero_one_ne_zero,
    analyticAt_twoDimOscPotential (Pi.single 0 1), ?_⟩
  ext i
  rw [complexGrad_apply, (hasFDerivAt_twoDimOscPotential (Pi.single 0 1)).fderiv]
  fin_cases i <;> simp

/-- Non-tautology witness for `IsDarbouxPoint` on $\mathbb{C}^2$: for the zero potential $U = 0$,
the nonzero point $c = (1, 0)$ is not a complex Darboux point. -/
theorem exists_nontrivial_not_isDarbouxPoint :
    ∃ (U : (Fin 2 → ℂ) → ℂ) (Ω : Set (Fin 2 → ℂ)) (c : Fin 2 → ℂ),
      c ∈ Ω ∧ c ≠ 0 ∧ ¬ IsDarbouxPoint U Ω c := by
  refine ⟨0, Set.univ, Pi.single 0 1, Set.mem_univ (Pi.single 0 1), single_zero_one_ne_zero,
    fun h ↦ h.ne_zero ?_⟩
  rw [← h.complexGrad_eq]
  ext i
  simp [complexGrad_apply, Pi.zero_def]

/-- Non-vacuity witness for `IsYoshidaCoefficient` on $\mathbb{C}^2$: at $c = (1, 0)$, the radial
eigenvalue $1$ is a Yoshida coefficient of $U(q_0, q_1) = \frac{1}{2}(q_0^2 + q_1^2)$. -/
theorem exists_nontrivial_isYoshidaCoefficient :
    ∃ (U : (Fin 2 → ℂ) → ℂ) (Ω : Set (Fin 2 → ℂ)) (c : Fin 2 → ℂ),
      IsDarbouxPoint U Ω c ∧ IsYoshidaCoefficient U c 1 := by
  obtain ⟨U, Ω, c, hcone, hhom, hU, hdarb⟩ := exists_nontrivial_isDarbouxPoint
  have hrad := isYoshidaCoefficient_radial_of_isDarbouxPoint hcone hhom hU hdarb
  have heq : (((2 : ℤ) : ℂ) - 1) = 1 := by norm_num
  exact ⟨U, Ω, c, hdarb, heq ▸ hrad⟩

/-- Non-tautology witness for `IsYoshidaCoefficient` on $\mathbb{C}^2$: for the zero potential
$U = 0$, $1$ is not a Yoshida coefficient at $c = (1, 0)$. -/
theorem exists_nontrivial_not_isYoshidaCoefficient :
    ∃ (U : (Fin 2 → ℂ) → ℂ) (c : Fin 2 → ℂ),
      c ≠ 0 ∧ ¬ IsYoshidaCoefficient U c 1 := by
  refine ⟨0, Pi.single 0 1, single_zero_one_ne_zero, fun h ↦ ?_⟩
  rw [isYoshidaCoefficient_iff] at h
  obtain ⟨v, hv_mem, hv_ne⟩ := h.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, one_smul] at hv_mem
  refine hv_ne ?_
  rw [← hv_mem]
  ext i
  simp [complexHessian_apply, Pi.zero_def]

end SeparationWitnesses

end Dynamics
