module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Action-Angle Coordinates, Non-Degeneracy, Steepness, and Invariant Tori

Foundations (under standard Lean axioms) for action-angle Hamiltonian perturbation theory (KAM and
Nekhoroshev
frameworks) on Euclidean spaces and finite-dimensional real inner product spaces.

## Main declarations

- `Dynamics.twoPiLatticeVec`, `Dynamics.IsTwoPiPeriodic`, `Dynamics.IsAnglePeriodic`,
  `Dynamics.IsAnglePeriodicOn`: $2\pi\mathbb{Z}^\iota$-lattice translations and angle-periodicity
  predicates with planar witnesses.
- `Dynamics.integrableHamiltonian`, `Dynamics.perturbedHamiltonian`,
  `Dynamics.stdSymplecticForm_hamiltonianVectorField_integrableHamiltonian`,
  `Dynamics.hasDerivAt_unperturbedOrbit`,
  `Dynamics.snd_eq_of_hasDerivAt_integrableHamiltonian`,
  `Dynamics.eq_unperturbedOrbit_of_hasDerivAt_integrableHamiltonian`: action-angle Hamiltonians,
  action conservation, and unperturbed orbit uniqueness.
- `Dynamics.kineticHamiltonian`, `Dynamics.indefiniteQuadratic`,
  `Dynamics.IsKolmogorovNondegenerate`: canonical quadratic models and Kolmogorov non-degeneracy.
- `Dynamics.IsUniformlyConvexOn`, `Dynamics.IsSteepOn`,
  `Dynamics.IsUniformlyConvexOn.isSteepOn`, `Dynamics.isSteepOn_kineticHamiltonian_of_closedBall`,
  `Dynamics.not_isSteepOn_indefiniteQuadratic`: uniform convexity and Nekhoroshev steepness.
- `Dynamics.torusEmbedding`, `Dynamics.IsQuasiperiodicInvariantTorus`,
  `Dynamics.IsQuasiperiodicInvariantTorus.energy_eq`,
  `Dynamics.IsQuasiperiodicInvariantTorus.injective_fst`,
  `Dynamics.IsQuasiperiodicInvariantTorus.injective_torusEmbedding`,
  `Dynamics.isQuasiperiodicInvariantTorus_unperturbed`: deformed Lagrangian invariant tori.
-/

@[expose] public section

namespace Dynamics

open Set
open scoped InnerProductSpace Topology

/-! ### Action-angle $2\pi\mathbb{Z}^\iota$-periodicity -/

section AnglePeriodicity

variable {ι α : Type*}

/-- The $2\pi\mathbb{Z}^\iota$ lattice vector with coordinates $2\pi k_i$ in
$\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$. -/
noncomputable def twoPiLatticeVec (k : ι → ℤ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ (2 * Real.pi) * (k i : ℝ))

/-- Definitional equation for `Dynamics.twoPiLatticeVec`. -/
lemma twoPiLatticeVec_def (k : ι → ℤ) :
    twoPiLatticeVec k = WithLp.toLp 2 (fun i ↦ (2 * Real.pi) * (k i : ℝ)) := rfl

/-- Coordinate evaluation of `Dynamics.twoPiLatticeVec`. -/
@[simp, grind =]
lemma twoPiLatticeVec_ofLp (k : ι → ℤ) (i : ι) :
    (twoPiLatticeVec k).ofLp i = (2 * Real.pi) * (k i : ℝ) := rfl

/-- The zero integer vector maps to the zero lattice vector. -/
@[simp, grind =]
lemma twoPiLatticeVec_zero : twoPiLatticeVec (0 : ι → ℤ) = 0 := by
  ext i; simp [twoPiLatticeVec]

/-- Negation of an integer vector negates the corresponding $2\pi\mathbb{Z}^\iota$-lattice
vector. -/
@[simp, grind =]
lemma twoPiLatticeVec_neg (k : ι → ℤ) : twoPiLatticeVec (-k) = -twoPiLatticeVec k := by
  ext i; simp [twoPiLatticeVec]

/-- `Dynamics.twoPiLatticeVec` is additive in the integer vector $k$. -/
lemma twoPiLatticeVec_add (k l : ι → ℤ) :
    twoPiLatticeVec (k + l) = twoPiLatticeVec k + twoPiLatticeVec l := by
  ext i; simp [twoPiLatticeVec, mul_add]

/-- A function $u : \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota \to \alpha$ is
$2\pi\mathbb{Z}^\iota$-periodic if it is invariant under translation by every vector
`Dynamics.twoPiLatticeVec k`. -/
def IsTwoPiPeriodic (u : EuclideanSpace ℝ ι → α) : Prop :=
  ∀ (θ : EuclideanSpace ℝ ι) (k : ι → ℤ), u (θ + twoPiLatticeVec k) = u θ

/-- Definitional equation for `Dynamics.IsTwoPiPeriodic`. -/
lemma isTwoPiPeriodic_def (u : EuclideanSpace ℝ ι → α) :
    IsTwoPiPeriodic u =
      (∀ (θ : EuclideanSpace ℝ ι) (k : ι → ℤ), u (θ + twoPiLatticeVec k) = u θ) := rfl

/-- Characterization of `Dynamics.IsTwoPiPeriodic` via translation by `Dynamics.twoPiLatticeVec`. -/
@[simp, grind =]
lemma isTwoPiPeriodic_iff {u : EuclideanSpace ℝ ι → α} :
    IsTwoPiPeriodic u ↔
      ∀ (θ : EuclideanSpace ℝ ι) (k : ι → ℤ), u (θ + twoPiLatticeVec k) = u θ := Iff.rfl

/-- Every constant function on $\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$ is
$2\pi\mathbb{Z}^\iota$-periodic. -/
lemma isTwoPiPeriodic_const (c : α) :
    IsTwoPiPeriodic (fun _ : EuclideanSpace ℝ ι ↦ c) := fun _ _ ↦ rfl

/-- The zero function on $\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$ is
$2\pi\mathbb{Z}^\iota$-periodic. -/
lemma isTwoPiPeriodic_zero [Zero α] :
    IsTwoPiPeriodic (0 : EuclideanSpace ℝ ι → α) := fun _ _ ↦ rfl

variable {u v : EuclideanSpace ℝ ι → α}

/-- Pointwise sum of two $2\pi\mathbb{Z}^\iota$-periodic functions is
$2\pi\mathbb{Z}^\iota$-periodic. -/
lemma IsTwoPiPeriodic.add [Add α] (hu : IsTwoPiPeriodic u) (hv : IsTwoPiPeriodic v) :
    IsTwoPiPeriodic (u + v) := fun θ k ↦ by simp only [Pi.add_apply, hu θ k, hv θ k]

/-- Pointwise difference of two $2\pi\mathbb{Z}^\iota$-periodic functions is
$2\pi\mathbb{Z}^\iota$-periodic. -/
lemma IsTwoPiPeriodic.sub [Sub α] (hu : IsTwoPiPeriodic u) (hv : IsTwoPiPeriodic v) :
    IsTwoPiPeriodic (u - v) := fun θ k ↦ by simp only [Pi.sub_apply, hu θ k, hv θ k]

/-- Pointwise negation of a $2\pi\mathbb{Z}^\iota$-periodic function is
$2\pi\mathbb{Z}^\iota$-periodic. -/
lemma IsTwoPiPeriodic.neg [Neg α] (hu : IsTwoPiPeriodic u) :
    IsTwoPiPeriodic (-u) := fun θ k ↦ by simp only [Pi.neg_apply, hu θ k]

/-- Scalar multiplication preserves $2\pi\mathbb{Z}^\iota$-periodicity. -/
lemma IsTwoPiPeriodic.smul {R : Type*} [SMul R α] (hu : IsTwoPiPeriodic u) (c : R) :
    IsTwoPiPeriodic (c • u) := fun θ k ↦ by simp only [Pi.smul_apply, hu θ k]

/-- Post-composition preserves $2\pi\mathbb{Z}^\iota$-periodicity. -/
lemma IsTwoPiPeriodic.comp_left {β : Type*} (hu : IsTwoPiPeriodic u) (g : α → β) :
    IsTwoPiPeriodic (g ∘ u) := fun θ k ↦ by simp only [Function.comp_apply, hu θ k]

/-- Positive planar witness for `Dynamics.IsTwoPiPeriodic`: $\theta \mapsto \cos(\theta_0)$ is
$2\pi\mathbb{Z}^2$-periodic on $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$. -/
theorem isTwoPiPeriodic_cos_zero :
    IsTwoPiPeriodic (fun θ : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (θ.ofLp 0)) := fun θ k ↦ by
  have hcoord : (θ + twoPiLatticeVec k).ofLp 0 = θ.ofLp 0 + (k 0 : ℝ) * (2 * Real.pi) := by
    simp [mul_comm]
  dsimp only; rw [hcoord, Real.cos_add_int_mul_two_pi]

/-- Negative planar witness for `Dynamics.IsTwoPiPeriodic`: $\theta \mapsto \theta_0$ is not
$2\pi\mathbb{Z}^2$-periodic on $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$. -/
theorem not_isTwoPiPeriodic_coord_zero :
    ¬ IsTwoPiPeriodic (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ.ofLp 0) := by
  intro h
  have h0 := h 0 ![1, 0]
  simp only [zero_add, twoPiLatticeVec_ofLp, Matrix.cons_val_zero, Int.cast_one, mul_one,
    WithLp.ofLp_zero, Pi.zero_apply] at h0
  linarith [Real.pi_pos]

/-- A phase-space function $f(\theta, I)$ on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota \times \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$ is
angle-periodic if it is $2\pi\mathbb{Z}^\iota$-periodic in its first (angle) coordinate. -/
def IsAnglePeriodic (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → α) : Prop :=
  ∀ (θ I : EuclideanSpace ℝ ι) (k : ι → ℤ), f (θ + twoPiLatticeVec k, I) = f (θ, I)

/-- Definitional equation for `Dynamics.IsAnglePeriodic`. -/
lemma isAnglePeriodic_def (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → α) :
    IsAnglePeriodic f =
      (∀ (θ I : EuclideanSpace ℝ ι) (k : ι → ℤ), f (θ + twoPiLatticeVec k, I) = f (θ, I)) := rfl

/-- Characterization of `Dynamics.IsAnglePeriodic` via $2\pi\mathbb{Z}^\iota$-shifts in the first
coordinate. -/
@[simp, grind =]
lemma isAnglePeriodic_iff {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → α} :
    IsAnglePeriodic f ↔
      ∀ (θ I : EuclideanSpace ℝ ι) (k : ι → ℤ), f (θ + twoPiLatticeVec k, I) = f (θ, I) := Iff.rfl

/-- Every constant phase-space function is angle-periodic. -/
lemma isAnglePeriodic_const (c : α) :
    IsAnglePeriodic (fun _ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ c) := fun _ _ _ ↦ rfl

/-- Any function depending only on the action coordinate is angle-periodic. -/
lemma isAnglePeriodic_comp_snd (h : EuclideanSpace ℝ ι → α) :
    IsAnglePeriodic (fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ h x.2) := fun _ _ _ ↦ rfl

/-- A function depending only on the angle coordinate is angle-periodic if and only if the
underlying function is $2\pi\mathbb{Z}^\iota$-periodic. -/
lemma isAnglePeriodic_comp_fst_iff (u : EuclideanSpace ℝ ι → α) :
    IsAnglePeriodic (fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ u x.1) ↔
      IsTwoPiPeriodic u :=
  ⟨fun h θ k ↦ h θ 0 k, fun h θ _ k ↦ h θ k⟩

variable {f g : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → α}

/-- Pointwise sum of two angle-periodic functions is angle-periodic. -/
lemma IsAnglePeriodic.add [Add α] (hf : IsAnglePeriodic f) (hg : IsAnglePeriodic g) :
    IsAnglePeriodic (f + g) := fun θ I k ↦ by simp only [Pi.add_apply, hf θ I k, hg θ I k]

/-- Left multiplication by a constant preserves angle-periodicity. -/
lemma IsAnglePeriodic.const_mul [Mul α] (hf : IsAnglePeriodic f) (c : α) :
    IsAnglePeriodic (fun x ↦ c * f x) := fun θ I k ↦ by dsimp only; rw [hf θ I k]

/-- Pointwise negation of an angle-periodic function is angle-periodic. -/
lemma IsAnglePeriodic.neg [Neg α] (hf : IsAnglePeriodic f) :
    IsAnglePeriodic (-f) := fun θ I k ↦ by simp only [Pi.neg_apply, hf θ I k]

/-- Positive planar witness for `Dynamics.IsAnglePeriodic`: $(\theta, I) \mapsto \cos(\theta_0)$ is
angle-periodic. -/
theorem isAnglePeriodic_cos_fst_zero :
    IsAnglePeriodic
      (fun x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x.1.ofLp 0)) :=
  (isAnglePeriodic_comp_fst_iff (fun θ : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (θ.ofLp 0))).mpr
    isTwoPiPeriodic_cos_zero

/-- Negative planar witness for `Dynamics.IsAnglePeriodic`: $(\theta, I) \mapsto \theta_0$ is not
angle-periodic. -/
theorem not_isAnglePeriodic_fst_zero :
    ¬ IsAnglePeriodic
      (fun x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ x.1.ofLp 0) :=
  mt (isAnglePeriodic_comp_fst_iff (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ.ofLp 0)).mp
    not_isTwoPiPeriodic_coord_zero

/-- A phase-space function $f(\theta, I)$ on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota \times \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$ is
angle-periodic on an action domain $D$ if it is $2\pi\mathbb{Z}^\iota$-periodic in its first
(angle) coordinate whenever $I \in D$. -/
def IsAnglePeriodicOn (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → α)
    (D : Set (EuclideanSpace ℝ ι)) : Prop :=
  ∀ (θ : EuclideanSpace ℝ ι), ∀ I ∈ D, ∀ (k : ι → ℤ),
    f (θ + twoPiLatticeVec k, I) = f (θ, I)

/-- Definitional equation for `Dynamics.IsAnglePeriodicOn`. -/
lemma isAnglePeriodicOn_def (f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → α)
    (D : Set (EuclideanSpace ℝ ι)) :
    IsAnglePeriodicOn f D =
      (∀ (θ : EuclideanSpace ℝ ι), ∀ I ∈ D, ∀ (k : ι → ℤ),
        f (θ + twoPiLatticeVec k, I) = f (θ, I)) := rfl

variable {D D₁ D₂ : Set (EuclideanSpace ℝ ι)}

/-- Characterization of `Dynamics.IsAnglePeriodicOn` via $2\pi\mathbb{Z}^\iota$-shifts on $D$. -/
@[simp, grind =]
lemma isAnglePeriodicOn_iff :
    IsAnglePeriodicOn f D ↔
      ∀ (θ : EuclideanSpace ℝ ι), ∀ I ∈ D, ∀ (k : ι → ℤ),
        f (θ + twoPiLatticeVec k, I) = f (θ, I) := Iff.rfl

/-- Global angle-periodicity is equivalent to angle-periodicity on `Set.univ`. -/
lemma isAnglePeriodic_iff_isAnglePeriodicOn_univ :
    IsAnglePeriodic f ↔ IsAnglePeriodicOn f Set.univ :=
  ⟨fun h θ I _ k ↦ h θ I k, fun h θ I k ↦ h θ I (mem_univ I) k⟩

/-- A globally angle-periodic function is angle-periodic on every action domain $D$. -/
lemma IsAnglePeriodic.isAnglePeriodicOn (hf : IsAnglePeriodic f)
    (D : Set (EuclideanSpace ℝ ι)) : IsAnglePeriodicOn f D := fun θ I _ k ↦ hf θ I k

/-- Angle-periodicity on an action domain is antitone in the domain $D$. -/
lemma IsAnglePeriodicOn.mono (hf : IsAnglePeriodicOn f D₂) (hsub : D₁ ⊆ D₂) :
    IsAnglePeriodicOn f D₁ := fun θ I hI k ↦ hf θ I (hsub hI) k

/-- Pointwise sum of two functions angle-periodic on $D$ is angle-periodic on $D$. -/
lemma IsAnglePeriodicOn.add [Add α] (hf : IsAnglePeriodicOn f D) (hg : IsAnglePeriodicOn g D) :
    IsAnglePeriodicOn (f + g) D := fun θ I hI k ↦ by
  simp only [Pi.add_apply, hf θ I hI k, hg θ I hI k]

/-- Left multiplication by a constant preserves angle-periodicity on $D$. -/
lemma IsAnglePeriodicOn.const_mul [Mul α] (hf : IsAnglePeriodicOn f D) (c : α) :
    IsAnglePeriodicOn (fun x ↦ c * f x) D := fun θ I hI k ↦ by dsimp only; rw [hf θ I hI k]

/-- Pointwise negation preserves angle-periodicity on $D$. -/
lemma IsAnglePeriodicOn.neg [Neg α] (hf : IsAnglePeriodicOn f D) :
    IsAnglePeriodicOn (-f) D := fun θ I hI k ↦ by simp only [Pi.neg_apply, hf θ I hI k]

/-- Positive planar witness for `Dynamics.IsAnglePeriodicOn`: $(\theta, I) \mapsto \cos(\theta_0)$
is angle-periodic on the unit action ball $B(0, 1)$. -/
theorem isAnglePeriodicOn_cos_fst_zero :
    IsAnglePeriodicOn
      (fun x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x.1.ofLp 0))
      (Metric.ball 0 1) :=
  isAnglePeriodic_cos_fst_zero.isAnglePeriodicOn _

/-- Negative planar witness for `Dynamics.IsAnglePeriodicOn`: $(\theta, I) \mapsto \theta_0$ is
not angle-periodic on the unit action ball $B(0, 1)$. -/
theorem not_isAnglePeriodicOn_fst_zero :
    ¬ IsAnglePeriodicOn
      (fun x : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ x.1.ofLp 0)
      (Metric.ball 0 1) :=
  fun h ↦ not_isTwoPiPeriodic_coord_zero fun θ k ↦ h θ 0 (Metric.mem_ball_self zero_lt_one) k

end AnglePeriodicity

/-! ### Integrable and perturbed action-angle Hamiltonians -/

section ActionAngleDefs

variable {V : Type*}

/-- An integrable action-angle Hamiltonian $H_0(\theta, I) = h(I)$ depending solely on the action
coordinate $I \in V$. -/
def integrableHamiltonian (h : V → ℝ) (x : V × V) : ℝ := h x.2

/-- Definitional equation for `Dynamics.integrableHamiltonian`. -/
lemma integrableHamiltonian_def (h : V → ℝ) (x : V × V) : integrableHamiltonian h x = h x.2 := rfl

/-- Evaluation of `Dynamics.integrableHamiltonian` at a pair $(\theta, I)$. -/
@[simp, grind =]
lemma integrableHamiltonian_apply (h : V → ℝ) (θ I : V) : integrableHamiltonian h (θ, I) = h I :=
  rfl

/-- A nearly integrable perturbed action-angle Hamiltonian
$H_\varepsilon(\theta, I) = h(I) + \varepsilon f(\theta, I)$ on phase space $V \times V$. -/
def perturbedHamiltonian (h : V → ℝ) (f : V × V → ℝ) (ε : ℝ) (x : V × V) : ℝ :=
  h x.2 + ε * f x

/-- Definitional equation for `Dynamics.perturbedHamiltonian`. -/
lemma perturbedHamiltonian_def (h : V → ℝ) (f : V × V → ℝ) (ε : ℝ) (x : V × V) :
    perturbedHamiltonian h f ε x = h x.2 + ε * f x := rfl

/-- Evaluation of `Dynamics.perturbedHamiltonian` at a pair $(\theta, I)$. -/
@[simp, grind =]
lemma perturbedHamiltonian_apply (h : V → ℝ) (f : V × V → ℝ) (ε : ℝ) (θ I : V) :
    perturbedHamiltonian h f ε (θ, I) = h I + ε * f (θ, I) := rfl

/-- Setting the perturbation parameter $\varepsilon = 0$ recovers the integrable Hamiltonian
$H_0(\theta, I) = h(I)$. -/
@[simp, grind =]
lemma perturbedHamiltonian_zero (h : V → ℝ) (f : V × V → ℝ) :
    perturbedHamiltonian h f 0 = integrableHamiltonian h := by
  ext x; simp [perturbedHamiltonian, integrableHamiltonian]

/-- Every integrable action-angle Hamiltonian is globally angle-periodic. -/
lemma isAnglePeriodic_integrableHamiltonian {ι : Type*} (h : EuclideanSpace ℝ ι → ℝ) :
    IsAnglePeriodic (integrableHamiltonian h) := isAnglePeriodic_comp_snd h

/-- Adding an angle-periodic perturbation yields a globally angle-periodic Hamiltonian. -/
lemma IsAnglePeriodic.perturbedHamiltonian {ι : Type*} (h : EuclideanSpace ℝ ι → ℝ)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} (hf : IsAnglePeriodic f) (ε : ℝ) :
    IsAnglePeriodic (perturbedHamiltonian h f ε) :=
  (isAnglePeriodic_comp_snd h).add (hf.const_mul ε)

/-- Adding a perturbation angle-periodic on $D$ yields a Hamiltonian angle-periodic on $D$. -/
lemma IsAnglePeriodicOn.perturbedHamiltonian {ι : Type*} (h : EuclideanSpace ℝ ι → ℝ)
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ} {D : Set (EuclideanSpace ℝ ι)}
    (hf : IsAnglePeriodicOn f D) (ε : ℝ) :
    IsAnglePeriodicOn (perturbedHamiltonian h f ε) D :=
  ((isAnglePeriodic_comp_snd h).isAnglePeriodicOn D).add (hf.const_mul ε)

end ActionAngleDefs

section ActionAngleFlows

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- For an integrable action-angle Hamiltonian $H_0(\theta, I) = h(I)$ on $V \times V$, the
Hamiltonian vector field with respect to the standard symplectic form is $(\nabla h(I), 0)$.
At points where $h$ is not differentiable, both sides vanish by convention. -/
theorem stdSymplecticForm_hamiltonianVectorField_integrableHamiltonian (h : V → ℝ) (x : V × V) :
    (TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField
      (integrableHamiltonian h) x = (gradient h x.2, 0) := by
  by_cases hh : DifferentiableAt ℝ h x.2
  · have hcomp : HasFDerivAt (integrableHamiltonian h)
        ((fderiv ℝ h x.2).comp (ContinuousLinearMap.snd ℝ V V)) x :=
      hh.hasFDerivAt.comp x hasFDerivAt_snd
    have hvec := TauCeti.stdSymplecticForm_hamiltonianVectorField (V := V)
      (H := integrableHamiltonian h) (x := x) (a := (0 : V)) (b := gradient h x.2) (by
        convert hcomp using 1
        exact ContinuousLinearMap.ext fun v ↦ by simp [inner_gradient_left])
    simpa only [neg_zero] using hvec
  · have hd : ¬ DifferentiableAt ℝ (integrableHamiltonian h) x := fun hd ↦ hh <|
      DifferentiableAt.comp (g := integrableHamiltonian h) (f := fun p : V ↦ (x.1, p)) x.2 hd
        ((differentiableAt_const x.1).prodMk differentiableAt_id)
    rw [gradient_eq_zero_of_not_differentiableAt hh,
      (TauCeti.SymplecticForm.hamiltonianVectorField_eq_zero_iff _ _ _).2
        (fderiv_zero_of_not_differentiableAt hd)]
    rfl

/-- Unperturbed linear motion $s \mapsto (\theta_0 + s \nabla h(I_0), I_0)$ is an integral curve of
the integrable action-angle Hamiltonian $H_0(\theta, I) = h(I)$. -/
theorem hasDerivAt_unperturbedOrbit (h : V → ℝ) (θ₀ I₀ : V) (t : ℝ) :
    HasDerivAt (fun s ↦ (θ₀ + s • gradient h I₀, I₀))
      ((TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField
        (integrableHamiltonian h) (θ₀ + t • gradient h I₀, I₀)) t := by
  rw [stdSymplecticForm_hamiltonianVectorField_integrableHamiltonian]
  have hfst : HasDerivAt (fun s : ℝ ↦ θ₀ + s • gradient h I₀) (gradient h I₀) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (gradient h I₀)).const_add θ₀
  exact hfst.prodMk (hasDerivAt_const t I₀)

/-- Conservation of action: along any integral curve $\gamma$ of an integrable action-angle
Hamiltonian $H_0(\theta, I) = h(I)$ on a preconnected time set $s \subseteq \mathbb{R}$, the action
coordinate $(\gamma(t))_2$ is constant. -/
theorem snd_eq_of_hasDerivAt_integrableHamiltonian {h : V → ℝ} {γ : ℝ → V × V} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField
        (integrableHamiltonian h) (γ t)) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    (γ t).2 = (γ t₀).2 := by
  have hd : ∀ u ∈ s, HasDerivWithinAt (fun r ↦ (γ r).2) (0 : V) s u := fun u hu ↦ by
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := V) (F := V)).comp_hasDerivAt u (hγ u hu)
    rw [stdSymplecticForm_hamiltonianVectorField_integrableHamiltonian] at h2
    exact h2.hasDerivWithinAt
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r ↦ (γ r).2)
    (f' := fun _ ↦ (0 : V)) (C := 0) hd (fun _ _ ↦ by simp)
    (isPreconnected_iff_ordConnected.1 hs).convex ht₀ ht
  simpa [sub_eq_zero] using hmv

/-- Uniqueness of unperturbed orbits: every integral curve $\gamma$ of an integrable action-angle
Hamiltonian $H_0(\theta, I) = h(I)$ on a preconnected time set $s \subseteq \mathbb{R}$ equals
$\gamma(t) = ((\gamma(t_0))_1 + (t - t_0)\nabla h((\gamma(t_0))_2), (\gamma(t_0))_2)$. -/
theorem eq_unperturbedOrbit_of_hasDerivAt_integrableHamiltonian {h : V → ℝ} {γ : ℝ → V × V}
    {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := V)).hamiltonianVectorField
        (integrableHamiltonian h) (γ t)) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    γ t = ((γ t₀).1 + (t - t₀) • gradient h (γ t₀).2, (γ t₀).2) := by
  have hsnd : ∀ u ∈ s, (γ u).2 = (γ t₀).2 := fun u hu ↦
    snd_eq_of_hasDerivAt_integrableHamiltonian hs hγ ht₀ hu
  let ψ : ℝ → V := fun r ↦ (γ r).1 - (r - t₀) • gradient h (γ t₀).2
  have hd : ∀ u ∈ s, HasDerivWithinAt ψ (0 : V) s u := fun u hu ↦ by
    have h1 : HasDerivAt (fun r ↦ (γ r).1) (gradient h (γ t₀).2) u := by
      have hfst := (hasFDerivAt_fst (𝕜 := ℝ) (E := V) (F := V)).comp_hasDerivAt u (hγ u hu)
      rw [stdSymplecticForm_hamiltonianVectorField_integrableHamiltonian, hsnd u hu] at hfst
      exact hfst
    have hlin : HasDerivAt (fun r : ℝ ↦ (r - t₀) • gradient h (γ t₀).2)
        (gradient h (γ t₀).2) u := by
      simpa only [one_smul] using ((hasDerivAt_id' u).sub_const t₀).smul_const (gradient h (γ t₀).2)
    simpa only [ψ, sub_self] using (h1.fun_sub hlin).hasDerivWithinAt
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ)
    (f' := fun _ ↦ (0 : V)) (C := 0) hd (fun _ _ ↦ by simp)
    (isPreconnected_iff_ordConnected.1 hs).convex ht₀ ht
  have hψ : ψ t = ψ t₀ := by simpa [sub_eq_zero] using hmv
  have hfst : (γ t).1 = (γ t₀).1 + (t - t₀) • gradient h (γ t₀).2 := by
    simp only [ψ, sub_self, zero_smul, sub_zero] at hψ
    exact sub_eq_iff_eq_add.mp hψ
  exact Prod.ext hfst (hsnd t ht)

end ActionAngleFlows

/-! ### Canonical quadratic model Hamiltonians and Kolmogorov non-degeneracy -/

section KineticDef

variable {V : Type*} [NormedAddCommGroup V]

/-- The standard isotropic kinetic Hamiltonian $h(I) = \frac{1}{2}\|I\|^2$ on a normed additive
commutative group $V$. -/
noncomputable def kineticHamiltonian (I : V) : ℝ := (1 / 2 : ℝ) * ‖I‖ ^ 2

/-- Definitional equation for `Dynamics.kineticHamiltonian`. -/
lemma kineticHamiltonian_def (I : V) : kineticHamiltonian I = (1 / 2 : ℝ) * ‖I‖ ^ 2 := rfl

end KineticDef

section ModelHamiltonians

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Fréchet derivative of `Dynamics.kineticHamiltonian` at $I$ is $\langle I, \cdot \rangle$. -/
theorem hasFDerivAt_kineticHamiltonian (I : V) :
    HasFDerivAt (kineticHamiltonian (V := V)) (innerSL ℝ I) I := by
  have hmul : HasFDerivAt (kineticHamiltonian (V := V))
      ((1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ I)) I :=
    ((hasStrictFDerivAt_norm_sq I).hasFDerivAt).const_mul (1 / 2 : ℝ)
  convert hmul using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- The gradient of `Dynamics.kineticHamiltonian` is the identity map. -/
@[simp, grind =]
theorem gradient_kineticHamiltonian [CompleteSpace V] (I : V) :
    gradient (kineticHamiltonian (V := V)) I = I := by
  refine HasGradientAt.gradient ((hasGradientAt_iff_hasFDerivAt ..).2 ?_)
  convert hasFDerivAt_kineticHamiltonian I using 1
  exact ContinuousLinearMap.ext fun v ↦ by simp

/-- `Dynamics.kineticHamiltonian` is globally real-analytic on $V$. -/
theorem analyticOnNhd_kineticHamiltonian :
    AnalyticOnNhd ℝ (kineticHamiltonian (V := V)) Set.univ := fun I _ ↦ by
  have hfun : (kineticHamiltonian (V := V)) = fun x : V ↦ (1 / 2 : ℝ) * ⟪x, x⟫_ℝ :=
    funext fun x ↦ by rw [kineticHamiltonian_def, real_inner_self_eq_norm_sq]
  rw [hfun]
  exact analyticAt_const.mul (((innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).analyticAt_bilinear (I, I)).comp
    (f := fun x : V ↦ (x, x))
    (((ContinuousLinearMap.id ℝ V).prod (ContinuousLinearMap.id ℝ V)).analyticAt I))

/-- `Dynamics.kineticHamiltonian` is $C^\infty$ on $V$. -/
theorem contDiff_kineticHamiltonian : ContDiff ℝ (⊤ : ℕ∞) (kineticHamiltonian (V := V)) :=
  contDiffOn_univ.mp (analyticOnNhd_kineticHamiltonian.contDiffOn uniqueDiffOn_univ)

/-- The indefinite planar quadratic Hamiltonian $h(I_0, I_1) = \frac{1}{2}(I_0^2 - I_1^2)$ on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$. -/
noncomputable def indefiniteQuadratic (I : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (I.ofLp 0 ^ 2 - I.ofLp 1 ^ 2)

/-- Definitional equation for `Dynamics.indefiniteQuadratic`. -/
lemma indefiniteQuadratic_def (I : EuclideanSpace ℝ (Fin 2)) :
    indefiniteQuadratic I = (1 / 2 : ℝ) * (I.ofLp 0 ^ 2 - I.ofLp 1 ^ 2) := rfl

/-- The Fréchet derivative of `Dynamics.indefiniteQuadratic` at $(I_0, I_1)$ is the inner product
with $(I_0, -I_1)$. -/
theorem hasFDerivAt_indefiniteQuadratic (I : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt indefiniteQuadratic
      (innerSL ℝ (WithLp.toLp 2 ![I.ofLp 0, -I.ofLp 1])) I := by
  have hcoord : ∀ j : Fin 2, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp j ^ 2)
      ((2 * I.ofLp j) • EuclideanSpace.proj (𝕜 := ℝ) j) I := fun j ↦ by
    have hp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp j)
        (EuclideanSpace.proj (𝕜 := ℝ) j) I := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
    convert hp.pow 2 using 1
    exact ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul]
  have hmul : HasFDerivAt indefiniteQuadratic
      ((1 / 2 : ℝ) • ((2 * I.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
        (2 * I.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) I :=
    ((hcoord 0).fun_sub (hcoord 1)).const_mul (1 / 2 : ℝ)
  convert hmul using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [smul_apply, sub_apply, smul_eq_mul, innerSL_apply_apply, EuclideanSpace.proj,
    PiLp.proj_apply, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
  ring

/-- The gradient of `Dynamics.indefiniteQuadratic` at $(I_0, I_1)$ is $(I_0, -I_1)$. -/
theorem gradient_indefiniteQuadratic (I : EuclideanSpace ℝ (Fin 2)) :
    gradient indefiniteQuadratic I = WithLp.toLp 2 ![I.ofLp 0, -I.ofLp 1] := by
  refine HasGradientAt.gradient ((hasGradientAt_iff_hasFDerivAt ..).2 ?_)
  convert hasFDerivAt_indefiniteQuadratic I using 1
  exact ContinuousLinearMap.ext fun v ↦ by simp

/-- `Dynamics.indefiniteQuadratic` is globally real-analytic on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$. -/
theorem analyticOnNhd_indefiniteQuadratic : AnalyticOnNhd ℝ indefiniteQuadratic Set.univ :=
  fun I _ ↦ analyticAt_const.mul
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).analyticAt I).pow 2).sub
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).analyticAt I).pow 2))

/-- `Dynamics.indefiniteQuadratic` is $C^\infty$ on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$. -/
theorem contDiff_indefiniteQuadratic : ContDiff ℝ (⊤ : ℕ∞) indefiniteQuadratic :=
  contDiffOn_univ.mp (analyticOnNhd_indefiniteQuadratic.contDiffOn uniqueDiffOn_univ)

/-- Kolmogorov non-degeneracy of $h : V \to \mathbb{R}$ at $I_0 \in V$: $h$ is differentiable on a
neighborhood of $I_0$, its frequency map $\nabla h$ is differentiable at $I_0$, and its Hessian
derivative $D(\nabla h)(I_0)$ is bijective. -/
def IsKolmogorovNondegenerate [FiniteDimensional ℝ V] (h : V → ℝ) (I₀ : V) : Prop :=
  (∀ᶠ I in 𝓝 I₀, DifferentiableAt ℝ h I) ∧
  DifferentiableAt ℝ (gradient h) I₀ ∧
  Function.Bijective (fderiv ℝ (gradient h) I₀)

/-- Definitional equation for `Dynamics.IsKolmogorovNondegenerate`. -/
lemma isKolmogorovNondegenerate_def [FiniteDimensional ℝ V] (h : V → ℝ) (I₀ : V) :
    IsKolmogorovNondegenerate h I₀ =
      ((∀ᶠ I in 𝓝 I₀, DifferentiableAt ℝ h I) ∧
        DifferentiableAt ℝ (gradient h) I₀ ∧
        Function.Bijective (fderiv ℝ (gradient h) I₀)) := rfl

/-- Characterization of `Dynamics.IsKolmogorovNondegenerate` via local differentiability and
invertibility of the Hessian derivative $D(\nabla h)(I_0)$. -/
@[simp, grind =]
lemma isKolmogorovNondegenerate_iff [FiniteDimensional ℝ V] {h : V → ℝ} {I₀ : V} :
    IsKolmogorovNondegenerate h I₀ ↔
      (∀ᶠ I in 𝓝 I₀, DifferentiableAt ℝ h I) ∧
      DifferentiableAt ℝ (gradient h) I₀ ∧
      Function.Bijective (fderiv ℝ (gradient h) I₀) := Iff.rfl

/-- A Kolmogorov non-degenerate Hamiltonian at $I_0$ is differentiable at $I_0$. -/
lemma IsKolmogorovNondegenerate.differentiableAt [FiniteDimensional ℝ V] {h : V → ℝ} {I₀ : V}
    (hh : IsKolmogorovNondegenerate h I₀) : DifferentiableAt ℝ h I₀ :=
  hh.1.self_of_nhds

/-- Kolmogorov non-degeneracy is preserved under nonzero scalar rescaling of the Hamiltonian. -/
theorem IsKolmogorovNondegenerate.const_mul [FiniteDimensional ℝ V] {h : V → ℝ} {I₀ : V}
    (hh : IsKolmogorovNondegenerate h I₀) {c : ℝ} (hc : c ≠ 0) :
    IsKolmogorovNondegenerate (fun I ↦ c * h I) I₀ := by
  have hgrad : gradient (fun I ↦ c * h I) = fun I ↦ c • gradient h I := by
    ext I
    have hfun : (fun x ↦ c * h x) = c • h := funext fun _ ↦ rfl
    rw [gradient, hfun, fderiv_const_smul_field, Pi.smul_apply, map_smul, gradient]
  rw [isKolmogorovNondegenerate_iff, hgrad]
  have hdf : HasFDerivAt (fun I ↦ c • gradient h I) (c • fderiv ℝ (gradient h) I₀) I₀ :=
    hh.2.1.hasFDerivAt.const_smul c
  refine ⟨hh.1.mono fun _ hI ↦ hI.const_mul c, hdf.differentiableAt, ?_⟩
  rw [hdf.fderiv]
  refine ⟨fun x y hxy ↦ hh.2.2.1 (smul_right_injective V hc (by simpa using hxy)), fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hh.2.2.2 (c⁻¹ • y)
  exact ⟨x, by simp only [smul_apply, hx, smul_inv_smul₀ hc]⟩

/-- `Dynamics.kineticHamiltonian` is Kolmogorov non-degenerate at every action point $I_0 \in V$. -/
theorem isKolmogorovNondegenerate_kineticHamiltonian [FiniteDimensional ℝ V] (I₀ : V) :
    IsKolmogorovNondegenerate (kineticHamiltonian (V := V)) I₀ := by
  have hgrad : gradient (kineticHamiltonian (V := V)) = id := funext gradient_kineticHamiltonian
  rw [isKolmogorovNondegenerate_iff, hgrad]
  exact ⟨Filter.Eventually.of_forall fun I ↦ (hasFDerivAt_kineticHamiltonian I).differentiableAt,
    differentiableAt_id, by rw [fderiv_id]; exact Function.bijective_id⟩

private noncomputable def flipSecondCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 ![x.ofLp 0, -x.ofLp 1]
      map_add' x y := by ext i; fin_cases i <;> simp [neg_add_rev, add_comm]
      map_smul' c x := by ext i; fin_cases i <;> simp }

/-- `Dynamics.indefiniteQuadratic` is Kolmogorov non-degenerate at every point of
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$. -/
theorem isKolmogorovNondegenerate_indefiniteQuadratic (I₀ : EuclideanSpace ℝ (Fin 2)) :
    IsKolmogorovNondegenerate indefiniteQuadratic I₀ := by
  have hgrad : gradient indefiniteQuadratic = flipSecondCLM := by
    ext I i; rw [gradient_indefiniteQuadratic]; rfl
  rw [isKolmogorovNondegenerate_iff, hgrad, flipSecondCLM.fderiv]
  refine ⟨Filter.Eventually.of_forall fun I ↦ (hasFDerivAt_indefiniteQuadratic I).differentiableAt,
    flipSecondCLM.differentiableAt, Function.Involutive.bijective fun x ↦ ?_⟩
  ext i; fin_cases i <;> simp [flipSecondCLM]

/-- Negative witness for `Dynamics.IsKolmogorovNondegenerate`: a linear Hamiltonian
$h(I) = \langle \omega, I \rangle$ on any nontrivial finite-dimensional real inner product space is
never Kolmogorov non-degenerate. -/
theorem not_isKolmogorovNondegenerate_inner [FiniteDimensional ℝ V] [Nontrivial V] (ω I₀ : V) :
    ¬ IsKolmogorovNondegenerate (fun I ↦ ⟪ω, I⟫_ℝ) I₀ := by
  have hgrad : gradient (fun I ↦ ⟪ω, I⟫_ℝ) = fun _ ↦ ω := funext fun I ↦
    ((hasGradientAt_iff_hasFDerivAt ..).2 (InnerProductSpace.toDual ℝ V ω).hasFDerivAt).gradient
  intro h
  rw [isKolmogorovNondegenerate_iff, hgrad, fderiv_const_apply] at h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv (h.2.2.1 (by simp))

end ModelHamiltonians

/-! ### Uniform convexity and Nekhoroshev steepness -/

section Steepness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Uniform convexity of $h : V \to \mathbb{R}$ on $D \subseteq V$ with constant $\mu > 0$: $h$ is
differentiable at every point of $D$ and
$\mu \|y - x\|^2 \le \langle \nabla h(y) - \nabla h(x), y - x \rangle$ for all $x, y \in D$. -/
def IsUniformlyConvexOn (h : V → ℝ) (D : Set V) (μ : ℝ) : Prop :=
  0 < μ ∧ (∀ x ∈ D, DifferentiableAt ℝ h x) ∧
    ∀ x ∈ D, ∀ y ∈ D, μ * ‖y - x‖ ^ 2 ≤ ⟪gradient h y - gradient h x, y - x⟫_ℝ

/-- Definitional equation for `Dynamics.IsUniformlyConvexOn`. -/
lemma isUniformlyConvexOn_def (h : V → ℝ) (D : Set V) (μ : ℝ) :
    IsUniformlyConvexOn h D μ =
      (0 < μ ∧ (∀ x ∈ D, DifferentiableAt ℝ h x) ∧
        ∀ x ∈ D, ∀ y ∈ D, μ * ‖y - x‖ ^ 2 ≤ ⟪gradient h y - gradient h x, y - x⟫_ℝ) := rfl

/-- Characterization of `Dynamics.IsUniformlyConvexOn` via strong monotonicity of $\nabla h$ on
$D$. -/
@[simp, grind =]
lemma isUniformlyConvexOn_iff {h : V → ℝ} {D : Set V} {μ : ℝ} :
    IsUniformlyConvexOn h D μ ↔
      0 < μ ∧ (∀ x ∈ D, DifferentiableAt ℝ h x) ∧
        ∀ x ∈ D, ∀ y ∈ D, μ * ‖y - x‖ ^ 2 ≤ ⟪gradient h y - gradient h x, y - x⟫_ℝ := Iff.rfl

/-- Positive witness for `Dynamics.IsUniformlyConvexOn`: `Dynamics.kineticHamiltonian` is
uniformly convex with constant $\mu = 1$ on all of $V$. -/
theorem isUniformlyConvexOn_kineticHamiltonian :
    IsUniformlyConvexOn (kineticHamiltonian (V := V)) Set.univ 1 := by
  refine ⟨zero_lt_one, fun x _ ↦ (hasFDerivAt_kineticHamiltonian x).differentiableAt,
    fun x _ y _ ↦ ?_⟩
  rw [gradient_kineticHamiltonian, gradient_kineticHamiltonian, one_mul,
    real_inner_self_eq_norm_sq]

/-- Negative witness for `Dynamics.IsUniformlyConvexOn`: `Dynamics.indefiniteQuadratic` is not
uniformly convex on $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$ for any $\mu$. -/
theorem not_isUniformlyConvexOn_indefiniteQuadratic (μ : ℝ) :
    ¬ IsUniformlyConvexOn indefiniteQuadratic Set.univ μ := by
  rintro ⟨hμ, _, h⟩
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hineq := h 0 (mem_univ _) e₁ (mem_univ _)
  rw [gradient_indefiniteQuadratic, gradient_indefiniteQuadratic, sub_zero] at hineq
  have hnorm : ‖e₁‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₁]
  have hinner : ⟪WithLp.toLp 2 ![e₁.ofLp 0, -e₁.ofLp 1] -
      WithLp.toLp 2 ![(0 : EuclideanSpace ℝ (Fin 2)).ofLp 0,
        -(0 : EuclideanSpace ℝ (Fin 2)).ofLp 1], e₁⟫_ℝ = -1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₁]
  rw [hnorm, hinner, mul_one] at hineq
  linarith

/-- Nekhoroshev steepness of $h : V \to \mathbb{R}$ on domain $D \subseteq V$ and subset
$K \subseteq D$ with parameters $(g_0, C, \delta, \alpha)$: $g_0, C, \delta > 0$, $\alpha \ge 1$,
every $I \in K$ satisfies $\|\nabla h(I)\| \ge g_0$, $\overline{B}(I, \delta) \subseteq D$, and $h$
is differentiable on $\overline{B}(I, \delta)$, and for every proper nontrivial subspace
$\Lambda \subset V$ orthogonal to $\nabla h(I)$ and every $\eta \in (0, \delta]$, there exists
$\xi \in [0, \eta]$ such that $\|\mathrm{proj}_\Lambda(\nabla h(I + w))\| \ge C \eta^\alpha$ for
all $w \in \Lambda$ with $\|w\| = \xi$. -/
def IsSteepOn (h : V → ℝ) (D K : Set V) (g₀ C δ α : ℝ) : Prop :=
  0 < g₀ ∧ 0 < C ∧ 0 < δ ∧ 1 ≤ α ∧
    (∀ I ∈ K, g₀ ≤ ‖gradient h I‖ ∧ Metric.closedBall I δ ⊆ D ∧
      ∀ y ∈ Metric.closedBall I δ, DifferentiableAt ℝ h y) ∧
    ∀ I ∈ K, ∀ (Λ : Submodule ℝ V), Λ ≠ ⊥ → Λ ≠ ⊤ →
      (∀ v ∈ Λ, ⟪gradient h I, v⟫_ℝ = 0) →
      ∀ η ∈ Set.Ioc 0 δ, ∃ ξ ∈ Set.Icc 0 η,
        ∀ w ∈ Λ, ‖w‖ = ξ → C * η ^ α ≤ ‖Λ.starProjection (gradient h (I + w))‖

/-- Definitional equation for `Dynamics.IsSteepOn`. -/
lemma isSteepOn_def (h : V → ℝ) (D K : Set V) (g₀ C δ α : ℝ) :
    IsSteepOn h D K g₀ C δ α =
      (0 < g₀ ∧ 0 < C ∧ 0 < δ ∧ 1 ≤ α ∧
        (∀ I ∈ K, g₀ ≤ ‖gradient h I‖ ∧ Metric.closedBall I δ ⊆ D ∧
          ∀ y ∈ Metric.closedBall I δ, DifferentiableAt ℝ h y) ∧
        ∀ I ∈ K, ∀ (Λ : Submodule ℝ V), Λ ≠ ⊥ → Λ ≠ ⊤ →
          (∀ v ∈ Λ, ⟪gradient h I, v⟫_ℝ = 0) →
          ∀ η ∈ Set.Ioc 0 δ, ∃ ξ ∈ Set.Icc 0 η,
            ∀ w ∈ Λ, ‖w‖ = ξ → C * η ^ α ≤ ‖Λ.starProjection (gradient h (I + w))‖) := rfl

/-- Characterization of `Dynamics.IsSteepOn` via the projected-gradient lower bound on proper
nontrivial subspaces orthogonal to $\nabla h(I)$. -/
@[simp, grind =]
lemma isSteepOn_iff {h : V → ℝ} {D K : Set V} {g₀ C δ α : ℝ} :
    IsSteepOn h D K g₀ C δ α ↔
      0 < g₀ ∧ 0 < C ∧ 0 < δ ∧ 1 ≤ α ∧
        (∀ I ∈ K, g₀ ≤ ‖gradient h I‖ ∧ Metric.closedBall I δ ⊆ D ∧
          ∀ y ∈ Metric.closedBall I δ, DifferentiableAt ℝ h y) ∧
        ∀ I ∈ K, ∀ (Λ : Submodule ℝ V), Λ ≠ ⊥ → Λ ≠ ⊤ →
          (∀ v ∈ Λ, ⟪gradient h I, v⟫_ℝ = 0) →
          ∀ η ∈ Set.Ioc 0 δ, ∃ ξ ∈ Set.Icc 0 η,
            ∀ w ∈ Λ, ‖w‖ = ξ → C * η ^ α ≤ ‖Λ.starProjection (gradient h (I + w))‖ := Iff.rfl

/-- Domain enlargement and subset restriction for `Dynamics.IsSteepOn`. -/
theorem IsSteepOn.mono_set {h : V → ℝ} {D D' K K' : Set V} {g₀ C δ α : ℝ}
    (hs : IsSteepOn h D K g₀ C δ α) (hD : D ⊆ D') (hK : K' ⊆ K) :
    IsSteepOn h D' K' g₀ C δ α := by
  rcases hs with ⟨hg₀, hC, hδ, hα, hball, hsteep⟩
  exact ⟨hg₀, hC, hδ, hα,
    fun I hI ↦ ⟨(hball I (hK hI)).1, (hball I (hK hI)).2.1.trans hD, (hball I (hK hI)).2.2⟩,
    fun I hI ↦ hsteep I (hK hI)⟩

/-- Every uniformly convex Hamiltonian on $D$ with constant $\mu > 0$ is Nekhoroshev steep with
constant $C = \mu$ and exponent $\alpha = 1$ on any subset $K \subseteq D$ where
$\|\nabla h(I)\| \ge g_0 > 0$ and $\overline{B}(I, \delta) \subseteq D$. -/
theorem IsUniformlyConvexOn.isSteepOn {h : V → ℝ} {D K : Set V} {μ g₀ δ : ℝ}
    (hconv : IsUniformlyConvexOn h D μ) (hg₀ : 0 < g₀) (hδ : 0 < δ)
    (hK : ∀ I ∈ K, g₀ ≤ ‖gradient h I‖ ∧ Metric.closedBall I δ ⊆ D) :
    IsSteepOn h D K g₀ μ δ 1 := by
  refine ⟨hg₀, hconv.1, hδ, le_rfl,
    fun I hI ↦ ⟨(hK I hI).1, (hK I hI).2, fun y hy ↦ hconv.2.1 y ((hK I hI).2 hy)⟩,
    fun I hI Λ _ _ horth η hη ↦ ?_⟩
  refine ⟨η, ⟨hη.1.le, le_rfl⟩, fun w hw hwnorm ↦ ?_⟩
  have hI_mem : I ∈ D := (hK I hI).2 (Metric.mem_closedBall_self hδ.le)
  have hIw_mem : I + w ∈ D := (hK I hI).2 <| by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hwnorm]; exact hη.2
  have hcx := hconv.2.2 I hI_mem (I + w) hIw_mem
  rw [add_sub_cancel_left] at hcx
  have hinner_eq : ⟪gradient h (I + w) - gradient h I, w⟫_ℝ =
      ⟪Λ.starProjection (gradient h (I + w)), w⟫_ℝ := by
    rw [inner_sub_left, horth w hw, sub_zero,
      Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hw]
  have hcs := real_inner_le_norm (Λ.starProjection (gradient h (I + w))) w
  rw [hinner_eq, hwnorm] at hcx; rw [hwnorm] at hcs
  have hmul : μ * η ^ 2 ≤ ‖Λ.starProjection (gradient h (I + w))‖ * η := hcx.trans hcs
  rw [Real.rpow_one]; nlinarith [hη.1]

/-- Positive witness for `Dynamics.IsSteepOn`: `Dynamics.kineticHamiltonian` on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$ is steep on
$\overline{B}((2, 0), \frac{1}{2}) \subseteq \mathbb{R}^2$ with parameters
$(\frac{3}{2}, 1, 1, 1)$. -/
theorem isSteepOn_kineticHamiltonian_of_closedBall :
    IsSteepOn (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2))) Set.univ
      (Metric.closedBall (WithLp.toLp 2 ![2, 0]) (1 / 2)) (3 / 2) 1 1 1 := by
  refine (isUniformlyConvexOn_kineticHamiltonian
    (V := EuclideanSpace ℝ (Fin 2))).isSteepOn (by norm_num) zero_lt_one fun I hI ↦
      ⟨?_, subset_univ _⟩
  rw [gradient_kineticHamiltonian]
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hc_norm : ‖c‖ = 2 := by
    have hsq : ‖c‖ ^ 2 = 4 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [c]
    nlinarith [norm_nonneg c]
  have hdist : ‖I - c‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm, c] using hI
  have htri : ‖c‖ - ‖I - c‖ ≤ ‖I‖ := by simpa [norm_sub_rev] using norm_sub_norm_le c (c - I)
  linarith

/-- Negative witness for `Dynamics.IsSteepOn`: `Dynamics.indefiniteQuadratic` is not steep for any
parameters $(g_0, C, \delta, \alpha)$ on any set $K$ containing $(1, -1)$, since along
$\Lambda = \mathbb{R}(1, -1)$ the gradient remains parallel to $(1, 1) \perp \Lambda$. -/
theorem not_isSteepOn_indefiniteQuadratic {D K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : WithLp.toLp 2 ![1, -1] ∈ K) (g₀ C δ α : ℝ) :
    ¬ IsSteepOn indefiniteQuadratic D K g₀ C δ α := by
  rintro ⟨_, hC, hδ, _, _, hsteep⟩
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let Λ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {v₀}
  have hv₀_mem : v₀ ∈ Λ := Submodule.subset_span (mem_singleton v₀)
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h0; norm_num [v₀] at h
  have hΛ_bot : Λ ≠ ⊥ := fun hbot ↦ hv₀_ne (by rwa [hbot, Submodule.mem_bot] at hv₀_mem)
  have hΛ_top : Λ ≠ ⊤ := fun htop ↦ by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (show u₀ ∈ Λ by rw [htop]; trivial)
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) ht
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) ht
    norm_num [u₀, v₀] at h0 h1; linarith
  have hu₀_orth : ∀ v ∈ Λ, ⟪u₀, v⟫_ℝ = 0 := fun v hv ↦ by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [u₀, v₀]
  have hgrad_v₀ : gradient indefiniteQuadratic v₀ = u₀ := by
    ext i; rw [gradient_indefiniteQuadratic]; fin_cases i <;> norm_num [v₀, u₀]
  obtain ⟨ξ, hξ, hbound⟩ := hsteep v₀ hK Λ hΛ_bot hΛ_top
    (by simpa only [hgrad_v₀] using hu₀_orth) δ ⟨hδ, le_rfl⟩
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  let w : EuclideanSpace ℝ (Fin 2) := (ξ / ‖v₀‖) • v₀
  have hw_norm : ‖w‖ = ξ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hξ.1 hv₀_pos.le),
      div_mul_cancel₀ _ hv₀_pos.ne']
  have hgrad_w : gradient indefiniteQuadratic (v₀ + w) = (1 + ξ / ‖v₀‖) • u₀ := by
    ext i; rw [gradient_indefiniteQuadratic]; fin_cases i <;> simp [w, v₀, u₀]; ring
  have hproj_zero : Λ.starProjection (gradient indefiniteQuadratic (v₀ + w)) = 0 := by
    rw [hgrad_w, Submodule.starProjection_apply_eq_zero_iff]
    intro v hv; rw [inner_smul_right, real_inner_comm, hu₀_orth v hv, mul_zero]
  have hle := hbound w (Λ.smul_mem _ hv₀_mem) hw_norm
  rw [hproj_zero, norm_zero] at hle
  linarith [mul_pos hC (Real.rpow_pos_of_pos hδ α)]

end Steepness

/-! ### Deformed torus embeddings and quasiperiodic invariant tori -/

section TorusEmbedding

variable {ι : Type*}

/-- Deformed action-angle torus embedding $\Phi(\varphi) = (\varphi + u(\varphi),
I_0 + v(\varphi))$ on $\mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$. -/
def torusEmbedding (I₀ : EuclideanSpace ℝ ι)
    (u v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (φ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (φ + u φ, I₀ + v φ)

/-- Definitional equation for `Dynamics.torusEmbedding`. -/
lemma torusEmbedding_def (I₀ : EuclideanSpace ℝ ι)
    (u v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (φ : EuclideanSpace ℝ ι) :
    torusEmbedding I₀ u v φ = (φ + u φ, I₀ + v φ) := rfl

/-- Evaluation of `Dynamics.torusEmbedding` at an angle $\varphi$. -/
@[simp, grind =]
lemma torusEmbedding_apply (I₀ : EuclideanSpace ℝ ι)
    (u v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (φ : EuclideanSpace ℝ ι) :
    torusEmbedding I₀ u v φ = (φ + u φ, I₀ + v φ) := rfl

/-- With zero deformation $(u, v) = (0, 0)$, `Dynamics.torusEmbedding` is the flat torus
$\varphi \mapsto (\varphi, I_0)$. -/
@[simp, grind =]
lemma torusEmbedding_zero (I₀ : EuclideanSpace ℝ ι) :
    torusEmbedding I₀ 0 0 = fun φ ↦ (φ, I₀) := by
  ext φ <;> simp [torusEmbedding]

end TorusEmbedding

section InvariantTorus

variable {ι : Type*} [Fintype ι]

/-- A deformed torus embedding $\Phi(\varphi) = (\varphi + u(\varphi), I_0 + v(\varphi))$ is a
$\delta$-close quasiperiodic Lagrangian invariant torus with frequency vector $\omega$ for a
Hamiltonian $H$ over action domain $D$ if $u, v$ are $2\pi\mathbb{Z}^\iota$-periodic and
differentiable, $I_0 + v(\varphi) \in D$, $u, v, Du, Dv$ are uniformly bounded strictly by
$\delta$, the embedding is isotropic ($\omega_0(D\Phi(\varphi)a, D\Phi(\varphi)b) = 0$), and
linear torus orbits $s \mapsto \Phi(\varphi + s\omega)$ solve Hamilton's equations for $H$. -/
def IsQuasiperiodicInvariantTorus
    (H : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ)
    (D : Set (EuclideanSpace ℝ ι)) (I₀ ω : EuclideanSpace ℝ ι) (δ : ℝ)
    (u v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : Prop :=
  IsTwoPiPeriodic u ∧ IsTwoPiPeriodic v ∧ Differentiable ℝ u ∧ Differentiable ℝ v ∧
    (∀ φ, I₀ + v φ ∈ D) ∧
    (∀ φ, ‖u φ‖ < δ ∧ ‖v φ‖ < δ ∧ ‖fderiv ℝ u φ‖ < δ ∧ ‖fderiv ℝ v φ‖ < δ) ∧
    (∀ φ a b, (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι))
      (fderiv ℝ (torusEmbedding I₀ u v) φ a)
      (fderiv ℝ (torusEmbedding I₀ u v) φ b) = 0) ∧
    (∀ φ t, HasDerivAt (fun s : ℝ ↦ torusEmbedding I₀ u v (φ + s • ω))
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField H
        (torusEmbedding I₀ u v (φ + t • ω))) t)

/-- Definitional equation for `Dynamics.IsQuasiperiodicInvariantTorus`. -/
lemma isQuasiperiodicInvariantTorus_def
    (H : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ)
    (D : Set (EuclideanSpace ℝ ι)) (I₀ ω : EuclideanSpace ℝ ι) (δ : ℝ)
    (u v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    IsQuasiperiodicInvariantTorus H D I₀ ω δ u v =
      (IsTwoPiPeriodic u ∧ IsTwoPiPeriodic v ∧ Differentiable ℝ u ∧ Differentiable ℝ v ∧
        (∀ φ, I₀ + v φ ∈ D) ∧
        (∀ φ, ‖u φ‖ < δ ∧ ‖v φ‖ < δ ∧ ‖fderiv ℝ u φ‖ < δ ∧ ‖fderiv ℝ v φ‖ < δ) ∧
        (∀ φ a b, (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι))
          (fderiv ℝ (torusEmbedding I₀ u v) φ a)
          (fderiv ℝ (torusEmbedding I₀ u v) φ b) = 0) ∧
        (∀ φ t, HasDerivAt (fun s : ℝ ↦ torusEmbedding I₀ u v (φ + s • ω))
          ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField H
            (torusEmbedding I₀ u v (φ + t • ω))) t)) := rfl

/-- Characterization of `Dynamics.IsQuasiperiodicInvariantTorus` in terms of periodicity,
$C^1$-smallness, isotropy, and Hamiltonian flow invariance. -/
@[simp, grind =]
lemma isQuasiperiodicInvariantTorus_iff
    {H : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
    {D : Set (EuclideanSpace ℝ ι)} {I₀ ω : EuclideanSpace ℝ ι} {δ : ℝ}
    {u v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    IsQuasiperiodicInvariantTorus H D I₀ ω δ u v ↔
      IsTwoPiPeriodic u ∧ IsTwoPiPeriodic v ∧ Differentiable ℝ u ∧ Differentiable ℝ v ∧
        (∀ φ, I₀ + v φ ∈ D) ∧
        (∀ φ, ‖u φ‖ < δ ∧ ‖v φ‖ < δ ∧ ‖fderiv ℝ u φ‖ < δ ∧ ‖fderiv ℝ v φ‖ < δ) ∧
        (∀ φ a b, (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι))
          (fderiv ℝ (torusEmbedding I₀ u v) φ a)
          (fderiv ℝ (torusEmbedding I₀ u v) φ b) = 0) ∧
        (∀ φ t, HasDerivAt (fun s : ℝ ↦ torusEmbedding I₀ u v (φ + s • ω))
          ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι)).hamiltonianVectorField H
            (torusEmbedding I₀ u v (φ + t • ω))) t) := Iff.rfl

section Properties

variable {H : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ}
variable {D : Set (EuclideanSpace ℝ ι)} {I₀ ω : EuclideanSpace ℝ ι} {δ : ℝ}
variable {u v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}

/-- Monotonicity of `Dynamics.IsQuasiperiodicInvariantTorus` in the deformation tolerance
$\delta$. -/
theorem IsQuasiperiodicInvariantTorus.mono_delta
    (hT : IsQuasiperiodicInvariantTorus H D I₀ ω δ u v) {δ' : ℝ} (hδ : δ ≤ δ') :
    IsQuasiperiodicInvariantTorus H D I₀ ω δ' u v := by
  rcases hT with ⟨huP, hvP, huD, hvD, hmem, hbd, hiso, hflow⟩
  refine ⟨huP, hvP, huD, hvD, hmem, fun φ ↦ ?_, hiso, hflow⟩
  rcases hbd φ with ⟨h1, h2, h3, h4⟩
  exact ⟨h1.trans_le hδ, h2.trans_le hδ, h3.trans_le hδ, h4.trans_le hδ⟩

/-- Equivariance of a quasiperiodic invariant torus embedding under $2\pi\mathbb{Z}^\iota$-lattice
shifts in the angle coordinate. -/
theorem IsQuasiperiodicInvariantTorus.torusEmbedding_add_twoPiLatticeVec
    (hT : IsQuasiperiodicInvariantTorus H D I₀ ω δ u v)
    (φ : EuclideanSpace ℝ ι) (k : ι → ℤ) :
    torusEmbedding I₀ u v (φ + twoPiLatticeVec k) =
      ((torusEmbedding I₀ u v φ).1 + twoPiLatticeVec k, (torusEmbedding I₀ u v φ).2) := by
  rw [torusEmbedding_apply, torusEmbedding_apply, hT.1 φ k, hT.2.1 φ k, add_right_comm]

/-- Every point on a $\delta$-close quasiperiodic invariant torus has action coordinate strictly
within distance $\delta$ of $I_0$. -/
theorem IsQuasiperiodicInvariantTorus.action_dist_lt
    (hT : IsQuasiperiodicInvariantTorus H D I₀ ω δ u v) (φ : EuclideanSpace ℝ ι) :
    dist (torusEmbedding I₀ u v φ).2 I₀ < δ := by
  rw [torusEmbedding_apply, dist_eq_norm, add_sub_cancel_left]
  exact (hT.2.2.2.2.2.1 φ).2.1

/-- Conservation of Hamiltonian energy along every quasiperiodic orbit on an invariant torus when
$H$ is differentiable on $\mathbb{R}^\iota \times D$. -/
theorem IsQuasiperiodicInvariantTorus.energy_eq
    (hT : IsQuasiperiodicInvariantTorus H D I₀ ω δ u v)
    (hH : ∀ x ∈ Set.univ ×ˢ D, DifferentiableAt ℝ H x)
    (φ : EuclideanSpace ℝ ι) (t : ℝ) :
    H (torusEmbedding I₀ u v (φ + t • ω)) = H (torusEmbedding I₀ u v φ) := by
  have heq := (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ ι))
    |>.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
      (γ := fun s ↦ torusEmbedding I₀ u v (φ + s • ω)) (s := Set.univ) isPreconnected_univ
      (fun r _ ↦ (hT.2.2.2.2.2.2.2 φ r).hasDerivWithinAt)
      (fun r _ ↦ hH _ ⟨mem_univ _, hT.2.2.2.2.1 (φ + r • ω)⟩)
      (mem_univ (0 : ℝ)) (mem_univ t)
  simpa only [zero_smul, add_zero] using heq

/-- Global injectivity of the angle component $\varphi \mapsto \varphi + u(\varphi)$ of a
$\delta$-close quasiperiodic invariant torus whenever $\delta \le 1$. -/
theorem IsQuasiperiodicInvariantTorus.injective_fst
    (hT : IsQuasiperiodicInvariantTorus H D I₀ ω δ u v) (hδ : δ ≤ 1) :
    Function.Injective (fun φ ↦ (torusEmbedding I₀ u v φ).1) := by
  intro φ₁ φ₂ heq
  by_contra hne
  simp only [torusEmbedding_apply] at heq
  set w : EuclideanSpace ℝ ι := u φ₁ - u φ₂
  have hw_norm : ‖w‖ = ‖φ₁ - φ₂‖ := by
    rw [show w = φ₂ - φ₁ from by rw [sub_eq_sub_iff_add_eq_add]; simpa [add_comm] using heq,
      norm_sub_rev]
  have hd_pos : 0 < ‖φ₁ - φ₂‖ := norm_sub_pos_iff.mpr hne
  let g : ℝ → ℝ := fun t ↦ ⟪w, u (φ₂ + t • (φ₁ - φ₂))⟫_ℝ
  let g' : ℝ → ℝ := fun t ↦ ⟪w, fderiv ℝ u (φ₂ + t • (φ₁ - φ₂)) (φ₁ - φ₂)⟫_ℝ
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦
    (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt t ((hT.2.2.1 _).hasFDerivAt.comp_hasDerivAt t <| by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (φ₁ - φ₂)).const_add φ₂)
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
    (continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt).continuousOn
    (fun t _ ↦ hg_deriv t)
  have hg_slope : (g 1 - g 0) / (1 - 0) = ‖φ₁ - φ₂‖ ^ 2 := by
    simp only [g, one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero, div_one,
      ← inner_sub_right]
    exact (real_inner_self_eq_norm_sq w).trans (congrArg (· ^ 2) hw_norm)
  have hgc_lt : g' c < ‖φ₁ - φ₂‖ ^ 2 := by
    have h1 := real_inner_le_norm w (fderiv ℝ u (φ₂ + c • (φ₁ - φ₂)) (φ₁ - φ₂))
    have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ u (φ₂ + c • (φ₁ - φ₂))) (φ₁ - φ₂)
    have h3 : ‖fderiv ℝ u (φ₂ + c • (φ₁ - φ₂))‖ < 1 :=
      (hT.2.2.2.2.2.1 (φ₂ + c • (φ₁ - φ₂))).2.2.1.trans_le hδ
    have h4 : ‖fderiv ℝ u (φ₂ + c • (φ₁ - φ₂)) (φ₁ - φ₂)‖ < ‖φ₁ - φ₂‖ := by nlinarith
    rw [hw_norm] at h1; exact h1.trans_lt (by nlinarith)
  linarith [hc, hg_slope]

/-- Global injectivity of a $\delta$-close quasiperiodic invariant torus embedding whenever
$\delta \le 1$. -/
theorem IsQuasiperiodicInvariantTorus.injective_torusEmbedding
    (hT : IsQuasiperiodicInvariantTorus H D I₀ ω δ u v) (hδ : δ ≤ 1) :
    Function.Injective (torusEmbedding I₀ u v) :=
  fun _ _ h ↦ hT.injective_fst hδ (congrArg Prod.fst h)

end Properties

/-- Unperturbed base case: for any integrable action-angle Hamiltonian $H_0(\theta, I) = h(I)$,
every action $I_0 \in D$ and every $\delta > 0$, the flat torus $u = 0, v = 0$ is a
quasiperiodic Lagrangian invariant torus with frequency $\omega = \nabla h(I_0)$. -/
theorem isQuasiperiodicInvariantTorus_unperturbed (h : EuclideanSpace ℝ ι → ℝ)
    {D : Set (EuclideanSpace ℝ ι)} {I₀ : EuclideanSpace ℝ ι} (hI₀ : I₀ ∈ D)
    {δ : ℝ} (hδ : 0 < δ) :
    IsQuasiperiodicInvariantTorus (integrableHamiltonian h) D I₀ (gradient h I₀) δ 0 0 := by
  refine ⟨isTwoPiPeriodic_zero, isTwoPiPeriodic_zero, differentiable_const 0,
    differentiable_const 0, fun _ ↦ by simpa using hI₀, fun φ ↦ ?_, fun φ a b ↦ ?_, fun φ t ↦ ?_⟩
  · simp [hδ]
  · have hfd : HasFDerivAt (torusEmbedding I₀ 0 0)
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).prod (0 : _ →L[ℝ] _)) φ := by
      rw [torusEmbedding_zero]; exact (hasFDerivAt_id φ).prodMk (hasFDerivAt_const I₀ φ)
    rw [hfd.fderiv]; simp [TauCeti.stdSymplecticForm_apply]
  · simpa only [torusEmbedding_zero] using hasDerivAt_unperturbedOrbit h φ I₀ t

/-- Positive planar witness for `Dynamics.IsQuasiperiodicInvariantTorus`: the flat invariant torus
at $I_0 = (1, 0)$ for the isotropic kinetic Hamiltonian on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$. -/
theorem isQuasiperiodicInvariantTorus_kineticHamiltonian :
    IsQuasiperiodicInvariantTorus
      (integrableHamiltonian (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2))))
      Set.univ (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 0]) (1 / 2) 0 0 := by
  simpa only [gradient_kineticHamiltonian] using
    isQuasiperiodicInvariantTorus_unperturbed
      (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2)))
      (mem_univ (WithLp.toLp 2 ![1, 0])) (by norm_num : (0 : ℝ) < 1 / 2)

/-- Negative planar witness for `Dynamics.IsQuasiperiodicInvariantTorus`: the flat torus at
$I_0 = (1, 0)$ with frequency $\omega = 0$ is not invariant for the isotropic kinetic Hamiltonian
because $\nabla h(I_0) = (1, 0) \ne 0$. -/
theorem not_isQuasiperiodicInvariantTorus_kineticHamiltonian_zero_freq :
    ¬ IsQuasiperiodicInvariantTorus
      (integrableHamiltonian (kineticHamiltonian (V := EuclideanSpace ℝ (Fin 2))))
      Set.univ (WithLp.toLp 2 ![1, 0]) 0 (1 / 2) 0 0 := by
  intro hT
  have hd := hT.2.2.2.2.2.2.2 0 0
  simp only [torusEmbedding_zero, smul_zero, add_zero,
    stdSymplecticForm_hamiltonianVectorField_integrableHamiltonian,
    gradient_kineticHamiltonian] at hd
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1.ofLp 0)
    (hd.unique (hasDerivAt_const 0 _))
  norm_num at h0

end InvariantTorus

end Dynamics
