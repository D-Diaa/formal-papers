/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Semigroup.Persistence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Discrete and Continuous Skew-Product Persistence Systems

Skew-product dynamical systems of Kolmogorov type in discrete and continuous time, fundamental
solution matrices, Lyapunov exponents, discrete uniform strong persistence, and excursion-recovery
criteria, proved unconditionally under standard Lean axioms:

1. **Orthant state spaces (`PaperLib.SkewProduct.nonnegOrthant`,
   `PaperLib.SkewProduct.posOrthant`)**: nonnegative and strictly positive cones $\mathbb{R}^n_+$
   and $\mathbb{R}^n_{++}$ in `Fin n → ℝ`.
2. **Discrete-time skew-product systems (`PaperLib.SkewProduct.DiscreteSkewProduct`)**: coupled maps
   $x(t+1) = \mathcal{F}(x(t), y(t))$, $y(t+1) = \mathcal{A}(x(t), y(t)) y(t)$ on
   $\mathbb{R}^p \times \mathbb{R}^q$, boundary subsystem invariance on $\{y = 0\}$, extinction-set
   characterization, fundamental matrix product
   $P(t, z) = \mathcal{A}(z(t-1)) \cdots \mathcal{A}(z(0))$ with $P(0, z) = I$, linearized
   trajectory formula, scalar ($q = 1$) product reduction, and discrete Lyapunov exponents.
3. **Continuous-time skew-product ODE systems (`PaperLib.SkewProduct.ContinuousSkewProduct`)**:
   differential systems $x'(t) = \mathcal{F}(x(t), y(t))$, $y'(t) = \mathcal{A}(x(t), y(t)) y(t)$,
   solution predicate, matrix fundamental solution $P'(t) = \mathcal{A}(z(t)) P(t)$ with
   $P(0) = I$, linearized ODE column formula, and continuous Lyapunov exponents.
4. **Discrete uniform strong persistence (`PaperLib.SkewProduct.IsDiscreteUniformlyPersistentOn`)**:
   eventual lower-bound criterion, equivalence with continuous-time
   `Dynamics.Semigroup.IsUniformlyPersistentOn` of the floor-time suspension
   $t \mapsto f^{[\lfloor t \rfloor]}$, multi-species minimum gluing
   (`PaperLib.SkewProduct.isDiscreteUniformlyPersistentOn_min`,
   `PaperLib.SkewProduct.isUniformlyPersistentOn_min`), and discrete excursion-recovery persistence
   (`PaperLib.SkewProduct.ge_mul_pow_of_discrete_excursion_recovery`,
   `PaperLib.SkewProduct.isDiscreteUniformlyPersistentOn_of_block_excursion`).

## Main definitions

- `PaperLib.SkewProduct.nonnegOrthant`, `PaperLib.SkewProduct.posOrthant`: nonnegative and
  strictly positive orthants in `Fin n → ℝ`.
- `PaperLib.SkewProduct.DiscreteSkewProduct`, `PaperLib.SkewProduct.DiscreteSkewProduct.step`,
  `PaperLib.SkewProduct.DiscreteSkewProduct.boundaryStep`,
  `PaperLib.SkewProduct.DiscreteSkewProduct.fundamentalMatrix`,
  `PaperLib.SkewProduct.DiscreteSkewProduct.linearizedStep`,
  `PaperLib.SkewProduct.DiscreteSkewProduct.lyapunovExponent`: discrete-time skew-product
  dynamical systems, fundamental matrix products, linearized trajectories, and Lyapunov exponents.
- `PaperLib.SkewProduct.ContinuousSkewProduct`,
  `PaperLib.SkewProduct.ContinuousSkewProduct.vectorField`,
  `PaperLib.SkewProduct.ContinuousSkewProduct.IsSolution`,
  `PaperLib.SkewProduct.ContinuousSkewProduct.IsFundamentalMatrix`,
  `PaperLib.SkewProduct.ContinuousSkewProduct.continuousLyapunovExponent`: continuous-time
  skew-product differential systems, solutions, matrix fundamental solutions, and continuous
  Lyapunov exponents.
- `PaperLib.SkewProduct.IsDiscreteUniformlyPersistentOn`: discrete-time uniform strong
  $\rho$-persistence predicate.

## Main results

- `PaperLib.SkewProduct.DiscreteSkewProduct.step_zero_snd`,
  `PaperLib.SkewProduct.DiscreteSkewProduct.iterate_zero_snd`,
  `PaperLib.SkewProduct.DiscreteSkewProduct.extinctionSet_eq`,
  `PaperLib.SkewProduct.DiscreteSkewProduct.linearized_iterate_eq`,
  `PaperLib.SkewProduct.DiscreteSkewProduct.fundamentalMatrix_one_eq_prod`: boundary
  invariance, extinction-set identification, linearized trajectory formula, and scalar fundamental
  product identity.
- `PaperLib.SkewProduct.ContinuousSkewProduct.hasDerivAt_fundamentalMatrix_mulVec`: column-vector
  linearized ODE satisfied by fundamental matrix actions.
- `PaperLib.SkewProduct.isDiscreteUniformlyPersistentOn_of_eventually_ge`,
  `PaperLib.SkewProduct.isDiscreteUniformlyPersistentOn_iff_semigroup`,
  `PaperLib.SkewProduct.isDiscreteUniformlyPersistentOn_min`,
  `PaperLib.SkewProduct.isUniformlyPersistentOn_min`,
  `PaperLib.SkewProduct.ge_mul_pow_of_discrete_excursion_recovery`,
  `PaperLib.SkewProduct.isDiscreteUniformlyPersistentOn_of_block_excursion`: discrete uniform
  persistence criteria, floor-time semigroup equivalence, minimum gluing, and discrete
  excursion-recovery bounds.

## References

* H. L. Smith and H. R. Thieme, *Dynamical Systems and Population Persistence*, Graduate Studies in
  Mathematics 118, American Mathematical Society, Providence, RI, 2011.
* [J. H. Hubbard and B. H. West, *Differential Equations: A Dynamical Systems
  Approach*][HubbardWest-ode] (1991), Springer 5, doi:10.1007/978-1-4612-4192-8, ISBN
  978-1-4612-8693-6.

## Tags

skew-product, persistence, lyapunov exponent, fundamental matrix, excursion recovery
-/

public section

namespace PaperLib.SkewProduct

open Filter Function Matrix Set Topology
open scoped BigOperators

/-! ### 1. Orthant state spaces -/

section Orthants

/-- Nonnegative orthant $\mathbb{R}^n_+ = \{x \in \mathbb{R}^n \mid \forall i,\, 0 \le x_i\}$. -/
@[expose]
def nonnegOrthant (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- Definitional equality for `PaperLib.SkewProduct.nonnegOrthant`. -/
lemma nonnegOrthant_def (n : ℕ) : nonnegOrthant n = {x | ∀ i, 0 ≤ x i} := rfl

/-- Membership characterization for `PaperLib.SkewProduct.nonnegOrthant`. -/
lemma mem_nonnegOrthant_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ nonnegOrthant n ↔ ∀ i, 0 ≤ x i := Iff.rfl

/-- Strictly positive orthant
$\mathbb{R}^n_{++} = \{x \in \mathbb{R}^n \mid \forall i,\, 0 < x_i\}$. -/
@[expose]
def posOrthant (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 < x i}

/-- Definitional equality for `PaperLib.SkewProduct.posOrthant`. -/
lemma posOrthant_def (n : ℕ) : posOrthant n = {x | ∀ i, 0 < x i} := rfl

/-- Membership characterization for `PaperLib.SkewProduct.posOrthant`. -/
lemma mem_posOrthant_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ posOrthant n ↔ ∀ i, 0 < x i := Iff.rfl

/-- Inclusion $\mathbb{R}^n_{++} \subseteq \mathbb{R}^n_+$. -/
lemma posOrthant_subset_nonnegOrthant (n : ℕ) : posOrthant n ⊆ nonnegOrthant n :=
  fun _ hx i ↦ (hx i).le

end Orthants

/-! ### 2. Discrete-time skew-product persistence systems -/

section DiscreteSystems

/-- Discrete-time Kolmogorov-type skew-product dynamical system on
$\mathbb{R}^p \times \mathbb{R}^q$:
$$x(t+1) = \mathcal{F}(x(t), y(t)), \qquad y(t+1) = \mathcal{A}(x(t), y(t)) y(t).$$ -/
@[ext]
structure DiscreteSkewProduct (p q : ℕ) where
  /-- Base dynamics map $\mathcal{F} : \mathbb{R}^p \times \mathbb{R}^q \to \mathbb{R}^p$. -/
  baseMap : (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ)
  /-- Persistence matrix map
  $\mathcal{A} : \mathbb{R}^p \times \mathbb{R}^q \to \mathbb{R}^{q \times q}$. -/
  matMap : (Fin p → ℝ) × (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ

namespace DiscreteSkewProduct

/-- One-step state transition $F(x, y) = (\mathcal{F}(x, y), \mathcal{A}(x, y) y)$. -/
@[expose]
def step {p q : ℕ} (sys : DiscreteSkewProduct p q)
    (z : (Fin p → ℝ) × (Fin q → ℝ)) : (Fin p → ℝ) × (Fin q → ℝ) :=
  (sys.baseMap z, sys.matMap z *ᵥ z.2)

/-- Pointwise definitional equality for `PaperLib.SkewProduct.DiscreteSkewProduct.step`. -/
lemma step_def {p q : ℕ} (sys : DiscreteSkewProduct p q) (z : (Fin p → ℝ) × (Fin q → ℝ)) :
    sys.step z = (sys.baseMap z, sys.matMap z *ᵥ z.2) := rfl

/-- First component of `PaperLib.SkewProduct.DiscreteSkewProduct.step`. -/
@[simp, grind =]
lemma step_fst {p q : ℕ} (sys : DiscreteSkewProduct p q) (z : (Fin p → ℝ) × (Fin q → ℝ)) :
    (sys.step z).1 = sys.baseMap z := rfl

/-- Second component of `PaperLib.SkewProduct.DiscreteSkewProduct.step`. -/
@[simp, grind =]
lemma step_snd {p q : ℕ} (sys : DiscreteSkewProduct p q) (z : (Fin p → ℝ) × (Fin q → ℝ)) :
    (sys.step z).2 = sys.matMap z *ᵥ z.2 := rfl

/-- Boundary subsystem $x(t+1) = \mathcal{F}(x(t), 0)$ on $\{y = 0\}$. -/
@[expose]
def boundaryStep {p q : ℕ} (sys : DiscreteSkewProduct p q) (x : Fin p → ℝ) : Fin p → ℝ :=
  sys.baseMap (x, 0)

/-- Pointwise definitional equality for `PaperLib.SkewProduct.DiscreteSkewProduct.boundaryStep`. -/
lemma boundaryStep_def {p q : ℕ} (sys : DiscreteSkewProduct p q) (x : Fin p → ℝ) :
    sys.boundaryStep x = sys.baseMap (x, 0) := rfl

/-- One-step action on the boundary $\{y = 0\}$. -/
@[simp, grind =]
lemma step_zero_snd {p q : ℕ} (sys : DiscreteSkewProduct p q) (x : Fin p → ℝ) :
    sys.step (x, 0) = (sys.boundaryStep x, 0) := by
  simp only [step, boundaryStep, Matrix.mulVec_zero]

/-- Forward invariance of the boundary $\{y = 0\}$ and exact agreement with `boundaryStep`. -/
theorem iterate_zero_snd {p q : ℕ} (sys : DiscreteSkewProduct p q) (t : ℕ) (x : Fin p → ℝ) :
    sys.step^[t] (x, 0) = (sys.boundaryStep^[t] x, 0) := by
  induction t generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step_zero_snd, ih]

/-- Extinction set characterization on $Z \subseteq \mathbb{R}^p \times \mathbb{R}^q$ when
$\rho(x, y) = 0 \iff y = 0$. -/
theorem extinctionSet_eq {p q : ℕ} {Z : Set ((Fin p → ℝ) × (Fin q → ℝ))}
    {ρ : (Fin p → ℝ) × (Fin q → ℝ) → ℝ}
    (hρ : ∀ z ∈ Z, ρ z = 0 ↔ z.2 = 0) :
    Dynamics.Semigroup.extinctionSet Z ρ = {z ∈ Z | z.2 = 0} := by
  ext z
  simp only [Dynamics.Semigroup.mem_extinctionSet_iff, mem_ofPred_eq]
  exact ⟨fun ⟨hz, h0⟩ ↦ ⟨hz, (hρ z hz).mp h0⟩, fun ⟨hz, hy⟩ ↦ ⟨hz, (hρ z hz).mpr hy⟩⟩

/-- Fundamental solution matrix $P(t, z) = \mathcal{A}(z(t-1))\cdots\mathcal{A}(z(0))$ with
$P(0, z) = I$. -/
def fundamentalMatrix {p q : ℕ} (sys : DiscreteSkewProduct p q) :
    ℕ → (Fin p → ℝ) × (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ
  | 0, _ => 1
  | t + 1, z => sys.matMap (sys.step^[t] z) * fundamentalMatrix sys t z

/-- Base value $P(0, z) = I$ for the discrete fundamental matrix. -/
@[simp]
lemma fundamentalMatrix_zero {p q : ℕ} (sys : DiscreteSkewProduct p q)
    (z : (Fin p → ℝ) × (Fin q → ℝ)) :
    sys.fundamentalMatrix 0 z = 1 := by rfl

/-- Recurrence $P(t+1, z) = \mathcal{A}(F^{[t]}(z)) P(t, z)$ for the discrete fundamental matrix. -/
@[simp]
lemma fundamentalMatrix_succ {p q : ℕ} (sys : DiscreteSkewProduct p q)
    (t : ℕ) (z : (Fin p → ℝ) × (Fin q → ℝ)) :
    sys.fundamentalMatrix (t + 1) z = sys.matMap (sys.step^[t] z) * sys.fundamentalMatrix t z := by
  rfl

/-- Coupled linearized step $(z, u) \mapsto (F(z), \mathcal{A}(z) u)$. -/
@[expose]
def linearizedStep {p q : ℕ} (sys : DiscreteSkewProduct p q)
    (zu : ((Fin p → ℝ) × (Fin q → ℝ)) × (Fin q → ℝ)) :
    ((Fin p → ℝ) × (Fin q → ℝ)) × (Fin q → ℝ) :=
  (sys.step zu.1, sys.matMap zu.1 *ᵥ zu.2)

/-- Pointwise definitional equality for
`PaperLib.SkewProduct.DiscreteSkewProduct.linearizedStep`. -/
lemma linearizedStep_def {p q : ℕ} (sys : DiscreteSkewProduct p q)
    (zu : ((Fin p → ℝ) × (Fin q → ℝ)) × (Fin q → ℝ)) :
    sys.linearizedStep zu = (sys.step zu.1, sys.matMap zu.1 *ᵥ zu.2) := rfl

/-- Solutions of the linearized system satisfy $u(t) = P(t, z) u(0)$. -/
theorem linearized_iterate_eq {p q : ℕ} (sys : DiscreteSkewProduct p q)
    (t : ℕ) (z : (Fin p → ℝ) × (Fin q → ℝ)) (u₀ : Fin q → ℝ) :
    sys.linearizedStep^[t] (z, u₀) = (sys.step^[t] z, sys.fundamentalMatrix t z *ᵥ u₀) := by
  induction t with
  | zero => simp only [Function.iterate_zero_apply, fundamentalMatrix_zero, one_mulVec]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp only [linearizedStep, fundamentalMatrix_succ, mulVec_mulVec]

/-- In dimension $q = 1$, $P(t, z)_{0,0} = \prod_{k=0}^{t-1} \mathcal{A}(z(k))_{0,0}$. -/
theorem fundamentalMatrix_one_eq_prod {p : ℕ} (sys₁ : DiscreteSkewProduct p 1)
    (t : ℕ) (z : (Fin p → ℝ) × (Fin 1 → ℝ)) :
    sys₁.fundamentalMatrix t z 0 0 =
      ∏ k ∈ Finset.range t, sys₁.matMap (sys₁.step^[k] z) 0 0 := by
  induction t with
  | zero => simp only [fundamentalMatrix_zero, one_apply_eq, Finset.prod_range_zero]
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_comm, fundamentalMatrix_succ, Matrix.mul_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ih]

/-- Discrete-time Lyapunov exponent
$\lambda(z, \eta) = \limsup_{t \to \infty} \frac{1}{t} \ln \|P(t, z)\eta\|$. -/
noncomputable def lyapunovExponent {p q : ℕ} (sys : DiscreteSkewProduct p q)
    (z : (Fin p → ℝ) × (Fin q → ℝ)) (η : Fin q → ℝ) : ℝ :=
  Filter.limsup
    (fun t : ℕ ↦ (1 / (t : ℝ)) * Real.log ‖sys.fundamentalMatrix t z *ᵥ η‖) Filter.atTop

/-- Definitional equality for `PaperLib.SkewProduct.DiscreteSkewProduct.lyapunovExponent`. -/
lemma lyapunovExponent_def {p q : ℕ} (sys : DiscreteSkewProduct p q)
    (z : (Fin p → ℝ) × (Fin q → ℝ)) (η : Fin q → ℝ) :
    sys.lyapunovExponent z η =
      Filter.limsup
        (fun t : ℕ ↦ (1 / (t : ℝ)) * Real.log ‖sys.fundamentalMatrix t z *ᵥ η‖) Filter.atTop := by
  rfl

end DiscreteSkewProduct

end DiscreteSystems

/-! ### 3. Continuous-time skew-product persistence systems -/

section ContinuousSystems

/-- Continuous-time Kolmogorov-type skew-product differential system on
$\mathbb{R}^p \times \mathbb{R}^q$:
$$x'(t) = \mathcal{F}(x(t), y(t)), \qquad y'(t) = \mathcal{A}(x(t), y(t)) y(t).$$ -/
@[ext]
structure ContinuousSkewProduct (p q : ℕ) where
  /-- Base vector field $\mathcal{F} : \mathbb{R}^p \times \mathbb{R}^q \to \mathbb{R}^p$. -/
  baseField : (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ)
  /-- Linearized matrix field
  $\mathcal{A} : \mathbb{R}^p \times \mathbb{R}^q \to \mathbb{R}^{q \times q}$. -/
  matField : (Fin p → ℝ) × (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ

namespace ContinuousSkewProduct

/-- Full vector field $(\mathcal{F}(x, y), \mathcal{A}(x, y) y)$. -/
@[expose]
def vectorField {p q : ℕ} (sys : ContinuousSkewProduct p q)
    (z : (Fin p → ℝ) × (Fin q → ℝ)) : (Fin p → ℝ) × (Fin q → ℝ) :=
  (sys.baseField z, sys.matField z *ᵥ z.2)

/-- Pointwise definitional equality for
`PaperLib.SkewProduct.ContinuousSkewProduct.vectorField`. -/
lemma vectorField_def {p q : ℕ} (sys : ContinuousSkewProduct p q)
    (z : (Fin p → ℝ) × (Fin q → ℝ)) :
    sys.vectorField z = (sys.baseField z, sys.matField z *ᵥ z.2) := rfl

/-- First component of `PaperLib.SkewProduct.ContinuousSkewProduct.vectorField`. -/
@[simp, grind =]
lemma vectorField_fst {p q : ℕ} (sys : ContinuousSkewProduct p q)
    (z : (Fin p → ℝ) × (Fin q → ℝ)) :
    (sys.vectorField z).1 = sys.baseField z := rfl

/-- Second component of `PaperLib.SkewProduct.ContinuousSkewProduct.vectorField`. -/
@[simp, grind =]
lemma vectorField_snd {p q : ℕ} (sys : ContinuousSkewProduct p q)
    (z : (Fin p → ℝ) × (Fin q → ℝ)) :
    (sys.vectorField z).2 = sys.matField z *ᵥ z.2 := rfl

/-- A differentiable curve $z : \mathbb{R} \to \mathbb{R}^p \times \mathbb{R}^q$ solves the
skew-product ODE on $T \subseteq \mathbb{R}$. -/
@[expose]
def IsSolution {p q : ℕ} (sys : ContinuousSkewProduct p q)
    (T : Set ℝ) (z : ℝ → (Fin p → ℝ) × (Fin q → ℝ)) : Prop :=
  ∀ t ∈ T, HasDerivAt z (sys.vectorField (z t)) t

/-- Unfolding equivalence for `PaperLib.SkewProduct.ContinuousSkewProduct.IsSolution`. -/
lemma isSolution_iff {p q : ℕ} (sys : ContinuousSkewProduct p q)
    {T : Set ℝ} {z : ℝ → (Fin p → ℝ) × (Fin q → ℝ)} :
    sys.IsSolution T z ↔ ∀ t ∈ T, HasDerivAt z (sys.vectorField (z t)) t :=
  Iff.rfl

/-- Matrix fundamental solution $P : \mathbb{R} \to \mathbb{R}^{q \times q}$ along trajectory $z$,
satisfying $P(0) = I$ and $P'(t)_{i,j} = (\mathcal{A}(z(t)) P(t))_{i,j}$. -/
@[expose]
def IsFundamentalMatrix {p q : ℕ} (sys : ContinuousSkewProduct p q)
    (z : ℝ → (Fin p → ℝ) × (Fin q → ℝ)) (P : ℝ → Matrix (Fin q) (Fin q) ℝ) : Prop :=
  P 0 = 1 ∧ ∀ (t : ℝ) (i j : Fin q),
    HasDerivAt (fun s ↦ P s i j) ((sys.matField (z t) * P t) i j) t

/-- Unfolding equivalence for
`PaperLib.SkewProduct.ContinuousSkewProduct.IsFundamentalMatrix`. -/
lemma isFundamentalMatrix_iff {p q : ℕ} (sys : ContinuousSkewProduct p q)
    {z : ℝ → (Fin p → ℝ) × (Fin q → ℝ)} {P : ℝ → Matrix (Fin q) (Fin q) ℝ} :
    sys.IsFundamentalMatrix z P ↔
      P 0 = 1 ∧ ∀ (t : ℝ) (i j : Fin q),
        HasDerivAt (fun s ↦ P s i j) ((sys.matField (z t) * P t) i j) t :=
  Iff.rfl

/-- Each column action $v(t) = P(t) v_0$ solves the linearized ODE
$v'(t) = \mathcal{A}(z(t)) v(t)$. -/
theorem hasDerivAt_fundamentalMatrix_mulVec {p q : ℕ} (sys : ContinuousSkewProduct p q)
    {z : ℝ → (Fin p → ℝ) × (Fin q → ℝ)} {P : ℝ → Matrix (Fin q) (Fin q) ℝ}
    (hP : sys.IsFundamentalMatrix z P) (v₀ : Fin q → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ P s *ᵥ v₀) (sys.matField (z t) *ᵥ (P t *ᵥ v₀)) t := by
  rw [hasDerivAt_pi]
  intro i
  have hsum : HasDerivAt (fun s ↦ ∑ j : Fin q, P s i j * v₀ j)
      (∑ j : Fin q, (sys.matField (z t) * P t) i j * v₀ j) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hP.2 t i j).mul_const (v₀ j)
  have hfun : (fun s ↦ (P s *ᵥ v₀) i) = fun s ↦ ∑ j : Fin q, P s i j * v₀ j := by
    ext s
    simp only [mulVec, dotProduct]
  rw [hfun]
  convert hsum using 1
  simp only [mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, mul_assoc, Finset.mul_sum]
  exact Finset.sum_comm

/-- Continuous-time Lyapunov exponent
$\lambda(z, \eta) = \limsup_{t \to \infty} \frac{1}{t} \ln \|P(t) \eta\|$. -/
noncomputable def continuousLyapunovExponent {q : ℕ}
    (P : ℝ → Matrix (Fin q) (Fin q) ℝ) (η : Fin q → ℝ) : ℝ :=
  Filter.limsup (fun t : ℝ ↦ (1 / t) * Real.log ‖P t *ᵥ η‖) Filter.atTop

/-- Definitional equality for
`PaperLib.SkewProduct.ContinuousSkewProduct.continuousLyapunovExponent`. -/
lemma continuousLyapunovExponent_def {q : ℕ}
    (P : ℝ → Matrix (Fin q) (Fin q) ℝ) (η : Fin q → ℝ) :
    continuousLyapunovExponent P η =
      Filter.limsup (fun t : ℝ ↦ (1 / t) * Real.log ‖P t *ᵥ η‖) Filter.atTop := by
  rfl

end ContinuousSkewProduct

end ContinuousSystems

/-! ### 4. Discrete-time uniform persistence, gluing, and excursion recovery -/

section DiscretePersistence

private lemma isBoundedUnder_ge_of_pos_lt_liminf {α : Type*} {l : Filter α}
    {u : α → ℝ} {c : ℝ} (hc : 0 ≤ c) (hlim : c < Filter.liminf u l) :
    Filter.IsBoundedUnder (· ≥ ·) l u := by
  by_contra hnot
  have hempty : {a : ℝ | ∀ᶠ t in l, a ≤ u t} = ∅ :=
    Set.ext fun a ↦ ⟨fun ha ↦ hnot ⟨a, ha⟩, False.elim⟩
  have h0 : Filter.liminf u l = 0 := by
    rw [Filter.liminf_eq, hempty, Real.sSup_empty]
  linarith

private lemma eventually_gt_of_pos_lt_liminf {α : Type*} {l : Filter α}
    {u : α → ℝ} {c m : ℝ} (hc : 0 ≤ c) (hcm : m < Filter.liminf u l)
    (hlim : c < Filter.liminf u l) :
    ∀ᶠ t in l, m < u t :=
  Filter.eventually_lt_of_lt_liminf hcm (hu := isBoundedUnder_ge_of_pos_lt_liminf hc hlim)

private lemma lt_liminf_min {α : Type*} {l : Filter α} {u₁ u₂ : α → ℝ} {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hbdd1 : Filter.IsCoboundedUnder (· ≥ ·) l u₁)
    (h1 : ε₁ < Filter.liminf u₁ l) (h2 : ε₂ < Filter.liminf u₂ l) :
    min ε₁ ε₂ < Filter.liminf (fun t ↦ min (u₁ t) (u₂ t)) l := by
  let L := min (Filter.liminf u₁ l) (Filter.liminf u₂ l)
  have hL1 : L ≤ Filter.liminf u₁ l := min_le_left _ _
  have hL2 : L ≤ Filter.liminf u₂ l := min_le_right _ _
  have hlt : min ε₁ ε₂ < L :=
    lt_min ((min_le_left _ _).trans_lt h1) ((min_le_right _ _).trans_lt h2)
  let m := (min ε₁ ε₂ + L) / 2
  have hm_lt1 : m < Filter.liminf u₁ l := by dsimp only [m]; linarith
  have hm_lt2 : m < Filter.liminf u₂ l := by dsimp only [m]; linarith
  have hm1 : ∀ᶠ t in l, m < u₁ t := eventually_gt_of_pos_lt_liminf hε₁.le hm_lt1 h1
  have hm2 : ∀ᶠ t in l, m < u₂ t := eventually_gt_of_pos_lt_liminf hε₂.le hm_lt2 h2
  have hev : ∀ᶠ t in l, m ≤ min (u₁ t) (u₂ t) := by
    filter_upwards [hm1, hm2] with t h1t h2t
    exact le_min h1t.le h2t.le
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) l (fun t ↦ min (u₁ t) (u₂ t)) := by
    rcases hbdd1 with ⟨b, hb⟩
    exact ⟨b, fun a ha ↦ hb a (Filter.eventually_map.mpr
      ((Filter.eventually_map.mp ha).mono fun t ht ↦ ht.trans (min_le_left _ _)))⟩
  exact lt_of_lt_of_le (by dsimp only [m]; linarith) (Filter.le_liminf_of_le hcobdd hev)

variable {E : Type*}

/-- Uniform strong $\rho$-persistence for a discrete-time map $f : E \to E$ on $Z \subseteq E$:
$\exists \varepsilon > 0$ such that $\liminf_{t \to \infty} \rho(f^{[t]}(z)) > \varepsilon$ for all
$z \in Z$ with $\rho(z) > 0$. -/
@[expose]
def IsDiscreteUniformlyPersistentOn (f : E → E) (Z : Set E) (ρ : E → ℝ) : Prop :=
  ∃ ε > 0, ∀ z ∈ Z, 0 < ρ z → ε < Filter.liminf (fun t : ℕ ↦ ρ (f^[t] z)) Filter.atTop

/-- Definitional equality for `PaperLib.SkewProduct.IsDiscreteUniformlyPersistentOn`. -/
lemma isDiscreteUniformlyPersistentOn_def (f : E → E) (Z : Set E) (ρ : E → ℝ) :
    IsDiscreteUniformlyPersistentOn f Z ρ =
      (∃ ε > 0, ∀ z ∈ Z, 0 < ρ z → ε < Filter.liminf (fun t : ℕ ↦ ρ (f^[t] z)) Filter.atTop) :=
  rfl

/-- Unfolding equivalence for `PaperLib.SkewProduct.IsDiscreteUniformlyPersistentOn`. -/
lemma isDiscreteUniformlyPersistentOn_iff {f : E → E} {Z : Set E} {ρ : E → ℝ} :
    IsDiscreteUniformlyPersistentOn f Z ρ ↔
      ∃ ε > 0, ∀ z ∈ Z, 0 < ρ z → ε < Filter.liminf (fun t : ℕ ↦ ρ (f^[t] z)) Filter.atTop :=
  Iff.rfl

/-- Discrete uniform strong persistence from a uniform eventual lower bound. -/
lemma isDiscreteUniformlyPersistentOn_of_eventually_ge {f : E → E} {Z : Set E} {ρ : E → ℝ}
    {ε : ℝ} (hε : 0 < ε)
    (hbdd : ∀ z ∈ Z, 0 < ρ z →
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun t : ℕ ↦ ρ (f^[t] z)))
    (hev : ∀ z ∈ Z, 0 < ρ z → ∀ᶠ t : ℕ in Filter.atTop, ε ≤ ρ (f^[t] z)) :
    IsDiscreteUniformlyPersistentOn f Z ρ :=
  ⟨ε / 2, half_pos hε, fun z hz hρz ↦
    (half_lt_self hε).trans_le (Filter.le_liminf_of_le (hbdd z hz hρz) (hev z hz hρz))⟩

/-- Equivalence between discrete uniform persistence of $f$ and continuous-time
`Dynamics.Semigroup.IsUniformlyPersistentOn` of the floor-time suspension
$t \mapsto f^{[\lfloor t \rfloor]}$. -/
theorem isDiscreteUniformlyPersistentOn_iff_semigroup {f : E → E} {Z : Set E} {ρ : E → ℝ} :
    IsDiscreteUniformlyPersistentOn f Z ρ ↔
      Dynamics.Semigroup.IsUniformlyPersistentOn (fun t : ℝ ↦ f^[⌊t⌋₊]) Z ρ := by
  have hcomp : ∀ z : E,
      Filter.liminf (fun t : ℝ ↦ ρ (f^[⌊t⌋₊] z)) Filter.atTop =
        Filter.liminf (fun n : ℕ ↦ ρ (f^[n] z)) Filter.atTop := by
    intro z
    have hset : {a : ℝ | ∀ᶠ t : ℝ in Filter.atTop, a ≤ ρ (f^[⌊t⌋₊] z)} =
        {a : ℝ | ∀ᶠ n : ℕ in Filter.atTop, a ≤ ρ (f^[n] z)} := by
      ext a
      simp only [mem_ofPred_eq, Filter.eventually_atTop]
      refine ⟨fun ⟨T, hT⟩ ↦ ⟨⌊max T 0⌋₊ + 1, fun n hn ↦ ?_⟩,
        fun ⟨N, hN⟩ ↦ ⟨(N : ℝ), fun t ht ↦ ?_⟩⟩
      · have h1 : max T 0 < (⌊max T 0⌋₊ + 1 : ℝ) := Nat.lt_floor_add_one (max T 0)
        have h2 : (⌊max T 0⌋₊ + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hle : T ≤ (n : ℝ) := by linarith [le_max_left T 0]
        have hfloor : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
        simpa only [hfloor] using hT (n : ℝ) hle
      · exact hN ⌊t⌋₊ (Nat.le_floor ht)
    rw [Filter.liminf_eq, Filter.liminf_eq, hset]
  simp only [isDiscreteUniformlyPersistentOn_iff, Dynamics.Semigroup.isUniformlyPersistentOn_iff]
  refine ⟨fun ⟨ε, hε, h⟩ ↦ ⟨ε, hε, fun z hz hρ ↦ ?_⟩,
    fun ⟨ε, hε, h⟩ ↦ ⟨ε, hε, fun z hz hρ ↦ ?_⟩⟩
  · rw [hcomp]
    exact h z hz hρ
  · rw [← hcomp]
    exact h z hz hρ

/-- **Minimum gluing for discrete uniform strong persistence**: if $\rho_1$ and $\rho_2$ are each
uniformly strongly persistent on $\{z \in Z \mid \rho_0(z) > 0\}$, then
$\rho(z) = \min\{\rho_1(z), \rho_2(z)\}$ is uniformly strongly persistent. -/
theorem isDiscreteUniformlyPersistentOn_min {f : E → E} {Z : Set E} {ρ₀ ρ₁ ρ₂ : E → ℝ}
    (hbdd1 : ∀ z ∈ Z, 0 < ρ₀ z →
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun t : ℕ ↦ ρ₁ (f^[t] z)))
    (h1 : ∃ ε₁ > 0, ∀ z ∈ Z, 0 < ρ₀ z →
      ε₁ < Filter.liminf (fun t : ℕ ↦ ρ₁ (f^[t] z)) Filter.atTop)
    (h2 : ∃ ε₂ > 0, ∀ z ∈ Z, 0 < ρ₀ z →
      ε₂ < Filter.liminf (fun t : ℕ ↦ ρ₂ (f^[t] z)) Filter.atTop) :
    ∃ ε > 0, ∀ z ∈ Z, 0 < ρ₀ z →
      ε < Filter.liminf (fun t : ℕ ↦ min (ρ₁ (f^[t] z)) (ρ₂ (f^[t] z))) Filter.atTop := by
  rcases h1 with ⟨ε₁, hε₁, hlim1⟩
  rcases h2 with ⟨ε₂, hε₂, hlim2⟩
  exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun z hz hρ₀ ↦
    lt_liminf_min hε₁ hε₂ (hbdd1 z hz hρ₀) (hlim1 z hz hρ₀) (hlim2 z hz hρ₀)⟩

/-- **Minimum gluing for continuous-time `Dynamics.Semigroup.IsUniformlyPersistentOn`**. -/
theorem isUniformlyPersistentOn_min {S : ℝ → E → E} {Z : Set E} {ρ₀ ρ₁ ρ₂ : E → ℝ}
    (hbdd1 : ∀ z ∈ Z, 0 < ρ₀ z →
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun t : ℝ ↦ ρ₁ (S t z)))
    (h1 : ∃ ε₁ > 0, ∀ z ∈ Z, 0 < ρ₀ z → ε₁ < Filter.liminf (fun t : ℝ ↦ ρ₁ (S t z)) Filter.atTop)
    (h2 : ∃ ε₂ > 0, ∀ z ∈ Z, 0 < ρ₀ z → ε₂ < Filter.liminf (fun t : ℝ ↦ ρ₂ (S t z)) Filter.atTop) :
    ∃ ε > 0, ∀ z ∈ Z, 0 < ρ₀ z →
      ε < Filter.liminf (fun t : ℝ ↦ min (ρ₁ (S t z)) (ρ₂ (S t z))) Filter.atTop := by
  rcases h1 with ⟨ε₁, hε₁, hlim1⟩
  rcases h2 with ⟨ε₂, hε₂, hlim2⟩
  exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun z hz hρ₀ ↦
    lt_liminf_min hε₁ hε₂ (hbdd1 z hz hρ₀) (hlim1 z hz hρ₀) (hlim2 z hz hρ₀)⟩

/-- **Discrete excursion-recovery bound**: if $u(k)$ starts at $u(t_0) \ge \varepsilon_0 > 0$,
satisfies $u(k+1) \ge \alpha u(k)$ ($0 < \alpha \le 1$) for $k \ge t_0$, and whenever $s \ge t_0$
with $u(s) < \varepsilon_0$ recovers to $u(\tau) \ge \varepsilon_0$ for some
$\tau \in [s, s + T_{\mathrm{rec}}]$, then $u(t) \ge \varepsilon_0 \alpha^{T_{\mathrm{rec}}}$
for all $t \ge t_0$. -/
theorem ge_mul_pow_of_discrete_excursion_recovery {u : ℕ → ℝ} {t₀ T_rec : ℕ} {α ε₀ : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hε₀ : 0 < ε₀)
    (hstep : ∀ k ≥ t₀, α * u k ≤ u (k + 1)) (ht₀ : ε₀ ≤ u t₀)
    (hrec : ∀ s ≥ t₀, u s < ε₀ → ∃ τ ∈ Icc s (s + T_rec), ε₀ ≤ u τ)
    {t : ℕ} (ht : t₀ ≤ t) :
    ε₀ * α ^ T_rec ≤ u t := by
  classical
  by_cases hut : ε₀ ≤ u t
  · have hpow_le : α ^ T_rec ≤ 1 := pow_le_one₀ hα_pos.le hα_le
    nlinarith
  · push Not at hut
    -- Step 1: Take the last time `s₀ ∈ [t₀, t]` at which `u s₀ ≥ ε₀`.
    let S : Finset ℕ := (Finset.Icc t₀ t).filter (fun k ↦ ε₀ ≤ u k)
    have hS_ne : S.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ht⟩, ht₀⟩⟩
    let s₀ := S.max' hS_ne
    have hs₀_mem : s₀ ∈ S := Finset.max'_mem S hS_ne
    have hs₀_Icc : t₀ ≤ s₀ ∧ s₀ ≤ t := Finset.mem_Icc.mp (Finset.mem_filter.mp hs₀_mem).1
    have hs₀_ge : ε₀ ≤ u s₀ := (Finset.mem_filter.mp hs₀_mem).2
    have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_Icc.2 fun heq ↦ by rw [heq] at hs₀_ge; linarith
    have h_after : ∀ k, s₀ < k → k ≤ t → u k < ε₀ := by
      intro k hk1 hk2
      by_contra hnot
      push Not at hnot
      have hkS : k ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hs₀_Icc.1.trans hk1.le, hk2⟩, hnot⟩
      exact not_lt_of_ge (Finset.le_max' S k hkS) hk1
    -- Step 2: Bound the excursion length `t - s₀ ≤ T_rec` using recovery at `s₀ + 1`.
    have h_dur : t ≤ s₀ + T_rec := by
      by_contra hfar
      push Not at hfar
      have hs₁_lt : u (s₀ + 1) < ε₀ := h_after (s₀ + 1) (Nat.lt_succ_self s₀) (by omega)
      rcases hrec (s₀ + 1) (by omega) hs₁_lt with ⟨τ, ⟨hτ_ge, hτ_le⟩, huτ⟩
      have hτS : τ ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, huτ⟩
      have hle_s₀ := Finset.le_max' S τ hτS
      omega
    -- Step 3: Propagate the one-step contraction bound from `s₀` to `t`.
    have h_ind : ∀ d : ℕ, α ^ d * u s₀ ≤ u (s₀ + d) := by
      intro d
      induction d with
      | zero => simp only [pow_zero, one_mul, add_zero, le_refl]
      | succ m ih =>
        calc α ^ (m + 1) * u s₀ = α * (α ^ m * u s₀) := by ring
          _ ≤ α * u (s₀ + m) := mul_le_mul_of_nonneg_left ih hα_pos.le
          _ ≤ u (s₀ + m + 1) := hstep (s₀ + m) (by omega)
    have hpow_mono : α ^ T_rec ≤ α ^ (t - s₀) := pow_le_pow_of_le_one hα_pos.le hα_le (by omega)
    have hd_eq : s₀ + (t - s₀) = t := Nat.add_sub_of_le hs₀_Icc.2
    have h_bound := h_ind (t - s₀)
    rw [hd_eq] at h_bound
    calc ε₀ * α ^ T_rec ≤ u s₀ * α ^ T_rec :=
          mul_le_mul_of_nonneg_right hs₀_ge (pow_nonneg hα_pos.le _)
      _ ≤ u s₀ * α ^ (t - s₀) := mul_le_mul_of_nonneg_left hpow_mono (hε₀.trans_le hs₀_ge).le
      _ = α ^ (t - s₀) * u s₀ := mul_comm _ _
      _ ≤ u t := h_bound

/-- **Discrete-time excursion-recovery persistence**: uniform step-contraction bound
$\rho(f^{[k+1]}(z)) \ge \alpha \rho(f^{[k]}(z))$ ($0 < \alpha \le 1$) and recovery above
$\varepsilon_0 > 0$ within $T_{\mathrm{rec}}$ steps yield `IsDiscreteUniformlyPersistentOn`. -/
theorem isDiscreteUniformlyPersistentOn_of_block_excursion {f : E → E} {Z : Set E} {ρ : E → ℝ}
    {T_rec : ℕ} {α ε₀ : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) (hε₀ : 0 < ε₀)
    (h_rec : ∀ z ∈ Z, 0 < ρ z →
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun t : ℕ ↦ ρ (f^[t] z)) ∧
        ∃ t₀ : ℕ, ε₀ ≤ ρ (f^[t₀] z) ∧
          (∀ k ≥ t₀, α * ρ (f^[k] z) ≤ ρ (f^[k + 1] z)) ∧
          (∀ s ≥ t₀, ρ (f^[s] z) < ε₀ → ∃ τ ∈ Icc s (s + T_rec), ε₀ ≤ ρ (f^[τ] z))) :
    IsDiscreteUniformlyPersistentOn f Z ρ := by
  refine isDiscreteUniformlyPersistentOn_of_eventually_ge (ε := ε₀ * α ^ T_rec)
    (mul_pos hε₀ (pow_pos hα_pos _)) (fun z hz hρz ↦ (h_rec z hz hρz).1) (fun z hz hρz ↦ ?_)
  rcases (h_rec z hz hρz).2 with ⟨t₀, ht₀, hstep, hrec⟩
  filter_upwards [eventually_ge_atTop t₀] with t ht
  have hstep' : ∀ k ≥ t₀, α * ρ (f^[k] z) ≤ ρ (f^[k + 1] z) := fun k hk ↦ by
    simpa only [Function.iterate_succ_apply'] using hstep k hk
  exact ge_mul_pow_of_discrete_excursion_recovery hα_pos hα_le hε₀ hstep' ht₀ hrec ht

end DiscretePersistence

/-! ### 5. Sanity examples -/

section Examples

-- Concrete 1+1D discrete skew-product example with growth factor 2.
example :
    let sys : DiscreteSkewProduct 1 1 :=
      { baseMap := fun z ↦ fun _ ↦ z.1 0 / 2
        matMap := fun _ ↦ Matrix.of fun _ _ ↦ 2 }
    sys.fundamentalMatrix 3 (fun _ ↦ 1, fun _ ↦ 1) 0 0 = 8 := by
  intro sys
  rw [sys.fundamentalMatrix_one_eq_prod]
  norm_num [Finset.prod_range_succ, sys]

-- Concrete 1+1D continuous skew-product example with fundamental matrix `e^{2t} I`.
example :
    let sys : ContinuousSkewProduct 1 1 :=
      { baseField := fun z ↦ fun _ ↦ -z.1 0
        matField := fun _ ↦ Matrix.of fun _ _ ↦ 2 }
    sys.IsFundamentalMatrix (fun t ↦ (fun _ ↦ Real.exp (-t), fun _ ↦ 0))
      (fun t ↦ Matrix.of fun _ _ ↦ Real.exp (2 * t)) := by
  intro sys
  refine ⟨?_, fun t i j ↦ ?_⟩
  · ext i j
    fin_cases i
    fin_cases j
    simp
  · fin_cases i
    fin_cases j
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
      simpa only [mul_comm, id_eq, one_mul] using ((hasDerivAt_id t).const_mul 2).exp
    simpa [sys, Matrix.mul_apply] using hd

-- Concrete discrete uniform persistence example for the identity map on `[1, ∞)`.
example :
    IsDiscreteUniformlyPersistentOn (fun x : ℝ ↦ x) (Set.Ici (1 : ℝ)) id := by
  refine ⟨1 / 2, by norm_num, fun x hx _ ↦ ?_⟩
  have hid : (fun t : ℕ ↦ id ((fun y : ℝ ↦ y)^[t] x)) = fun _ : ℕ ↦ x :=
    funext fun t ↦ congrFun (Function.iterate_id t) x
  rw [hid, Filter.liminf_const]
  linarith [mem_Ici.mp hx]

end Examples

end PaperLib.SkewProduct
