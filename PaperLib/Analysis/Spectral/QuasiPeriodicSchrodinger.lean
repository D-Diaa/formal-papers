/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Spectral.LatticeGreen
public import PaperLib.Dynamics.Hamiltonian.Diophantine
public import Mathlib.Analysis.Normed.Group.AddCircle

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Quasi-Periodic Discrete Schrödinger Operators on $\mathbb{Z}^d$ and Diophantine Torus Vectors

Multidimensional discrete quasi-periodic Schrödinger operators
$H(\theta) = \varepsilon \Delta + v(\theta + x \cdot \omega) \delta_{x,y}$ on
$\ell^2(\mathbb{Z}^d; \mathbb{C})$ with continuous real potential $v : \mathbb{T} \to \mathbb{R}$,
the torus-norm Diophantine condition
$\mathrm{DC}_{\tau, \gamma} = \{\omega \in [0, 1]^d : \|x \cdot \omega\|_{\mathbb{T}} \ge \gamma
\|x\|_1^{-\tau}\}$,
unitary lattice-translation covariance $H_{B + x}(\theta) \simeq H_B(\theta + x \cdot \omega)$,
self-adjointness and operator-norm bounds, and concrete positive and negative witnesses.

## Main declarations

* `LatticeSchrodinger.IsDiophantineTorusVector`: the Diophantine frequency class
  $\mathrm{DC}_{\tau,\gamma}$ on $[0, 1]^d$ measured in the quotient norm on
  `UnitAddCircle = ℝ / ℤ`.
* `LatticeSchrodinger.qpPotential`, `LatticeSchrodinger.qpOperator`: the quasi-periodic potential
  $V(\theta, \omega)(x) = v(\theta + x \cdot \omega)$ in $\ell^\infty(\mathbb{Z}^d; \mathbb{R})$ and
  the bounded operator $H(\theta) = \varepsilon \Delta + V(\theta, \omega)$ on
  $\ell^2(\mathbb{Z}^d; \mathbb{C})$.
* `LatticeSchrodinger.isSelfAdjoint_qpOperator`, `LatticeSchrodinger.norm_qpOperator_le`:
  self-adjointness and operator norm bound $\|H(\theta)\| \le 2 d |\varepsilon| + \|v\|_\infty$.
* `LatticeSchrodinger.latticeShift_conj_qpOperator`: infinite-volume translation covariance
  $S_x H(\theta) S_x^* = H(\theta + x \cdot \omega)$.
* `LatticeSchrodinger.dirichletMatrix_qpOperator_translate`,
  `LatticeSchrodinger.dirichletOp_qpOperator_translate_equiv`: finite-volume translation covariance
  between $H_{\Lambda + x}(\theta)$ and $H_\Lambda(\theta + x \cdot \omega)$ and eigenvalue
  invariance.
* `LatticeSchrodinger.isDiophantineTorusVector_singleton_iff`,
  `LatticeSchrodinger.not_isDiophantineTorusVector_rational`,
  `LatticeSchrodinger.qpOperator_cosine_witness`: concrete witnesses.
-/

public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace Matrix

namespace LatticeSchrodinger

/-! ### 1. Torus Diophantine Condition $\mathrm{DC}_{\tau, \gamma}$ -/

/-- Torus Diophantine condition on $[0, 1]^d$:
`ω ∈ Set.Icc 0 1` in each coordinate, `d < τ`, `0 < γ`, and for all `x ∈ ℤ^d \ {0}`,
`γ * (l1NormReal x) ^ (-τ) ≤ ‖((Dynamics.freqPairing x ω : ℝ) : UnitAddCircle)‖`. -/
@[expose]
def IsDiophantineTorusVector {d : ℕ} (ω : Fin d → ℝ) (τ γ : ℝ) : Prop :=
  (d : ℝ) < τ ∧ 0 < γ ∧ (∀ i : Fin d, ω i ∈ Set.Icc 0 1) ∧
    ∀ x : Fin d → ℤ, x ≠ 0 →
      γ * (l1NormReal x) ^ (-τ) ≤ ‖((Dynamics.freqPairing x ω : ℝ) : UnitAddCircle)‖

theorem isDiophantineTorusVector_def {d : ℕ} (ω : Fin d → ℝ) (τ γ : ℝ) :
    IsDiophantineTorusVector ω τ γ =
      ((d : ℝ) < τ ∧ 0 < γ ∧ (∀ i : Fin d, ω i ∈ Set.Icc 0 1) ∧
        ∀ x : Fin d → ℤ, x ≠ 0 →
          γ * (l1NormReal x) ^ (-τ) ≤ ‖((Dynamics.freqPairing x ω : ℝ) : UnitAddCircle)‖) :=
  rfl

@[simp]
theorem isDiophantineTorusVector_iff {d : ℕ} (ω : Fin d → ℝ) (τ γ : ℝ) :
    IsDiophantineTorusVector ω τ γ ↔
      (d : ℝ) < τ ∧ 0 < γ ∧ (∀ i : Fin d, ω i ∈ Set.Icc 0 1) ∧
        ∀ x : Fin d → ℤ, x ≠ 0 →
          γ * (l1NormReal x) ^ (-τ) ≤ ‖((Dynamics.freqPairing x ω : ℝ) : UnitAddCircle)‖ :=
  Iff.rfl

/-- Every `IsDiophantineTorusVector` satisfies `‖x·ω‖ ≥ γ / ‖x‖₁^τ` in `ℝ/ℤ`. -/
theorem IsDiophantineTorusVector.le_norm_freqPairing {d : ℕ} {ω : Fin d → ℝ} {τ γ : ℝ}
    (hω : IsDiophantineTorusVector ω τ γ) {x : Fin d → ℤ} (hx : x ≠ 0) :
    γ / (l1NormReal x) ^ τ ≤ ‖((Dynamics.freqPairing x ω : ℝ) : UnitAddCircle)‖ := by
  have hx_pos : 0 < l1NormReal x := by
    rw [l1NormReal_def, Nat.cast_pos, Nat.pos_iff_ne_zero]
    exact fun h0 ↦ hx (l1Norm_eq_zero_iff.mp h0)
  rw [div_eq_mul_inv, ← Real.rpow_neg hx_pos.le]
  exact hω.2.2.2 x hx

/-- `IsDiophantineTorusVector` implies the unwrapped `Dynamics.IsDiophantineVector` condition. -/
theorem IsDiophantineTorusVector.toIsDiophantineVector {d : ℕ} {ω : Fin d → ℝ} {τ γ : ℝ}
    (hω : IsDiophantineTorusVector ω τ γ) :
    Dynamics.IsDiophantineVector ω γ τ := by
  rw [Dynamics.isDiophantineVector_iff]
  refine ⟨hω.2.1, by linarith [hω.1, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)], fun k hk ↦ ?_⟩
  have h1 : γ * (Dynamics.intL1Norm k : ℝ) ^ (-τ) ≤
      ‖((Dynamics.freqPairing k ω : ℝ) : UnitAddCircle)‖ := by
    simpa [l1NormReal_def, l1Norm_def, Dynamics.intL1Norm_def] using hω.2.2.2 k hk
  have h2 : ‖((Dynamics.freqPairing k ω : ℝ) : UnitAddCircle)‖ ≤ |Dynamics.freqPairing k ω| := by
    rw [UnitAddCircle.norm_eq]
    by_cases hround : round (Dynamics.freqPairing k ω) = 0
    · simp [hround]
    · have h1 : (1 : ℝ) ≤ |(round (Dynamics.freqPairing k ω) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hround
      have hhalf : |Dynamics.freqPairing k ω - round (Dynamics.freqPairing k ω)| ≤ 1 / 2 :=
        abs_sub_round _
      have htri : |(round (Dynamics.freqPairing k ω) : ℝ)| -
          |Dynamics.freqPairing k ω - round (Dynamics.freqPairing k ω)| ≤
            |Dynamics.freqPairing k ω| := by
        have := abs_sub_abs_le_abs_sub (round (Dynamics.freqPairing k ω) : ℝ)
          (round (Dynamics.freqPairing k ω) - Dynamics.freqPairing k ω)
        simpa [sub_sub_cancel, abs_sub_comm] using this
      linarith
  exact h1.trans h2

/-! ### 2. Quasi-Periodic Potential and Discrete Schrödinger Operator -/

/-- Bounded quasi-periodic lattice potential $V_{\theta,\omega}(x) = v(\theta + x \cdot \omega)$
in $\ell^\infty(\mathbb{Z}^d; \mathbb{R})$ for continuous $v \in C(\mathbb{T}; \mathbb{R})$. -/
@[expose]
def qpPotential {d : ℕ} (v : C(UnitAddCircle, ℝ)) (ω : Fin d → ℝ) (θ : UnitAddCircle) :
    lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤ :=
  ⟨fun x ↦ v (θ + (Dynamics.freqPairing x ω : UnitAddCircle)), memℓp_infty ⟨‖v‖, by
    rintro _ ⟨x, rfl⟩
    exact ContinuousMap.norm_coe_le_norm v _⟩⟩

@[simp, grind =]
theorem qpPotential_apply {d : ℕ} (v : C(UnitAddCircle, ℝ)) (ω : Fin d → ℝ) (θ : UnitAddCircle)
    (x : Fin d → ℤ) :
    qpPotential v ω θ x = v (θ + (Dynamics.freqPairing x ω : UnitAddCircle)) :=
  rfl

theorem norm_qpPotential_le {d : ℕ} (v : C(UnitAddCircle, ℝ)) (ω : Fin d → ℝ) (θ : UnitAddCircle) :
    ‖qpPotential v ω θ‖ ≤ ‖v‖ :=
  lp.norm_le_of_forall_le (norm_nonneg v) fun x ↦ by
    simpa [qpPotential_apply] using ContinuousMap.norm_coe_le_norm v _

/-- The quasi-periodic discrete Schrödinger operator
$H(\theta) = \varepsilon \Delta + v(\theta + x \cdot \omega)\delta_{x,y}$ on
$\ell^2(\mathbb{Z}^d; \mathbb{C})$. -/
@[expose]
def qpOperator {d : ℕ} (ε : ℝ) (v : C(UnitAddCircle, ℝ)) (ω : Fin d → ℝ) (θ : UnitAddCircle) :
    L2Lattice d →L[ℂ] L2Lattice d :=
  (ε : ℂ) • PeriodicSchrodinger.discreteLaplacian d +
    PeriodicSchrodinger.diagonalPotential (qpPotential v ω θ)

theorem qpOperator_def {d : ℕ} (ε : ℝ) (v : C(UnitAddCircle, ℝ)) (ω : Fin d → ℝ)
    (θ : UnitAddCircle) :
    qpOperator ε v ω θ =
      (ε : ℂ) • PeriodicSchrodinger.discreteLaplacian d +
        PeriodicSchrodinger.diagonalPotential (qpPotential v ω θ) :=
  rfl

@[simp, grind =]
theorem qpOperator_apply {d : ℕ} (ε : ℝ) (v : C(UnitAddCircle, ℝ)) (ω : Fin d → ℝ)
    (θ : UnitAddCircle) (ψ : L2Lattice d) (x : Fin d → ℤ) :
    qpOperator ε v ω θ ψ x =
      (ε : ℂ) * (∑ j : Fin d, (ψ (x + PeriodicSchrodinger.coordUnit d j) +
        ψ (x - PeriodicSchrodinger.coordUnit d j))) +
        (v (θ + (Dynamics.freqPairing x ω : UnitAddCircle)) : ℂ) * ψ x := by
  have h1 : qpOperator ε v ω θ ψ x =
      ((ε : ℂ) • PeriodicSchrodinger.discreteLaplacian d ψ +
        PeriodicSchrodinger.diagonalPotential (qpPotential v ω θ) ψ) x := rfl
  rw [h1, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    PeriodicSchrodinger.discreteLaplacian_apply, PeriodicSchrodinger.diagonalPotential_apply,
    qpPotential_apply]

/-! ### 3. Self-Adjointness, Operator Norm Bound, and Translation Covariance -/

/-- For every phase $\theta \in \mathbb{T}$, the quasi-periodic operator `qpOperator ε v ω θ` is
self-adjoint on $\ell^2(\mathbb{Z}^d; \mathbb{C})$. -/
theorem isSelfAdjoint_qpOperator {d : ℕ} (ε : ℝ) (v : C(UnitAddCircle, ℝ)) (ω : Fin d → ℝ)
    (θ : UnitAddCircle) :
    IsSelfAdjoint (qpOperator ε v ω θ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro φ ψ
  have hL : (PeriodicSchrodinger.discreteLaplacian d : L2Lattice d →ₗ[ℂ] L2Lattice d).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (PeriodicSchrodinger.isSelfAdjoint_discreteLaplacian d)
  have hD : (PeriodicSchrodinger.diagonalPotential (qpPotential v ω θ) :
      L2Lattice d →ₗ[ℂ] L2Lattice d).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (PeriodicSchrodinger.isSelfAdjoint_diagonalPotential (qpPotential v ω θ))
  change ⟪((ε : ℂ) • PeriodicSchrodinger.discreteLaplacian d +
      PeriodicSchrodinger.diagonalPotential (qpPotential v ω θ)) φ, ψ⟫_ℂ =
    ⟪φ, ((ε : ℂ) • PeriodicSchrodinger.discreteLaplacian d +
      PeriodicSchrodinger.diagonalPotential (qpPotential v ω θ)) ψ⟫_ℂ
  rw [add_apply, add_apply, smul_apply, smul_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  exact congrArg₂ (· + ·) (congrArg ((ε : ℂ) * ·) (hL φ ψ)) (hD φ ψ)

/-- Operator-norm bound $\|H(\theta)\| \le 2 d |\varepsilon| + \|v\|_\infty$. -/
theorem norm_qpOperator_le {d : ℕ} (ε : ℝ) (v : C(UnitAddCircle, ℝ)) (ω : Fin d → ℝ)
    (θ : UnitAddCircle) :
    ‖qpOperator ε v ω θ‖ ≤ 2 * (d : ℝ) * |ε| + ‖v‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |ε| * ‖PeriodicSchrodinger.discreteLaplacian d‖
        ≤ |ε| * (2 * (d : ℝ)) := mul_le_mul_of_nonneg_left
            (PeriodicSchrodinger.norm_discreteLaplacian_le d) (abs_nonneg ε)
      _ = 2 * (d : ℝ) * |ε| := by ring
  · rw [PeriodicSchrodinger.norm_diagonalPotential]
    exact norm_qpPotential_le v ω θ

/-- Infinite-volume translation covariance:
`S_x H(θ) S_x^* = H(θ + x·ω)` under the unitary lattice shift `S_x = latticeShift d x`. -/
theorem latticeShift_conj_qpOperator {d : ℕ} (ε : ℝ) (v : C(UnitAddCircle, ℝ)) (ω : Fin d → ℝ)
    (θ : UnitAddCircle) (x : Fin d → ℤ) :
    (PeriodicSchrodinger.latticeShift d x).conjStarAlgEquiv (qpOperator ε v ω θ) =
      qpOperator ε v ω (θ + (Dynamics.freqPairing x ω : UnitAddCircle)) := by
  ext ψ y
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    PeriodicSchrodinger.latticeShift_apply, PeriodicSchrodinger.latticeShift_symm_apply,
    qpOperator_apply]
  have hfreq : (θ + (Dynamics.freqPairing (y + x) ω : UnitAddCircle)) =
      (θ + (Dynamics.freqPairing x ω : UnitAddCircle)) +
        (Dynamics.freqPairing y ω : UnitAddCircle) := by
    rw [Dynamics.freqPairing_add_left, AddCircle.coe_add]
    abel
  have hdiag : ψ (y + x - x) = ψ y := by simp
  have hlap' : (∑ j : Fin d, (ψ (y + x + PeriodicSchrodinger.coordUnit d j - x) +
      ψ (y + x - PeriodicSchrodinger.coordUnit d j - x))) =
      ∑ j : Fin d, (ψ (y + PeriodicSchrodinger.coordUnit d j) +
        ψ (y - PeriodicSchrodinger.coordUnit d j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have ha : y + x + PeriodicSchrodinger.coordUnit d j - x =
        y + PeriodicSchrodinger.coordUnit d j := by abel
    have hb : y + x - PeriodicSchrodinger.coordUnit d j - x =
        y - PeriodicSchrodinger.coordUnit d j := by abel
    rw [ha, hb]
  rw [hlap', hdiag, hfreq]

/-- Finite-volume translation covariance at the matrix-entry level:
for any finite box `Λ ⊂ ℤ^d` and shift `x : ℤ^d`, translating the box shifts the phase by
`x·ω`:
`dirichletMatrix (qpOperator ε v ω θ) (Λ.image (· + x)) ⟨a + x, _⟩ ⟨b + x, _⟩ =`
`dirichletMatrix (qpOperator ε v ω (θ + x·ω)) Λ a b`. -/
theorem dirichletMatrix_qpOperator_translate {d : ℕ} (ε : ℝ) (v : C(UnitAddCircle, ℝ))
    (ω : Fin d → ℝ) (θ : UnitAddCircle) (Λ : Finset (Fin d → ℤ)) (x : Fin d → ℤ)
    (a b : Λ) :
    dirichletMatrix (qpOperator ε v ω θ) (Λ.image (· + x))
        ⟨(a : Fin d → ℤ) + x, Finset.mem_image_of_mem _ a.2⟩
        ⟨(b : Fin d → ℤ) + x, Finset.mem_image_of_mem _ b.2⟩ =
      dirichletMatrix (qpOperator ε v ω (θ + (Dynamics.freqPairing x ω : UnitAddCircle)))
        Λ a b := by
  rw [dirichletMatrix_apply, dirichletMatrix_apply]
  have hshift_a : lp.single 2 ((a : Fin d → ℤ) + x) (1 : ℂ) =
      (PeriodicSchrodinger.latticeShift d x).symm (lp.single 2 (a : Fin d → ℤ) (1 : ℂ)) :=
    (PeriodicSchrodinger.latticeShift_symm_single d x a 1).symm
  have hshift_b : lp.single 2 ((b : Fin d → ℤ) + x) (1 : ℂ) =
      (PeriodicSchrodinger.latticeShift d x).symm (lp.single 2 (b : Fin d → ℤ) (1 : ℂ)) :=
    (PeriodicSchrodinger.latticeShift_symm_single d x b 1).symm
  rw [hshift_a, hshift_b]
  have hconj := latticeShift_conj_qpOperator ε v ω θ x
  have heval := congrArg (fun T : L2Lattice d →L[ℂ] L2Lattice d ↦
    ⟪lp.single 2 (a : Fin d → ℤ) (1 : ℂ), T (lp.single 2 (b : Fin d → ℤ) (1 : ℂ))⟫_ℂ) hconj
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] at heval
  have hisom := (PeriodicSchrodinger.latticeShift d x).inner_map_map
    ((PeriodicSchrodinger.latticeShift d x).symm (lp.single 2 (a : Fin d → ℤ) (1 : ℂ)))
    (qpOperator ε v ω θ
      ((PeriodicSchrodinger.latticeShift d x).symm (lp.single 2 (b : Fin d → ℤ) (1 : ℂ))))
  rw [(PeriodicSchrodinger.latticeShift d x).apply_symm_apply] at hisom
  rw [← hisom, heval]

/-- Translation equivalence between finite boxes `Λ` and `Λ.image (· + x)` in `ℤ^d`. -/
@[expose]
def boxSiteTranslateEquiv {d : ℕ} (Λ : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    Λ ≃ (Λ.image (· + x)) where
  toFun a := ⟨(a : Fin d → ℤ) + x, Finset.mem_image_of_mem _ a.2⟩
  invFun b := ⟨(b : Fin d → ℤ) - x, by
    obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp b.2
    have hsub : (b : Fin d → ℤ) - x = a := by rw [← hab]; simp
    rwa [hsub]⟩
  left_inv a := Subtype.ext (by simp)
  right_inv b := Subtype.ext (by simp)

/-- Unitary identification `BoxSpace Λ ≃ₗᵢ[ℂ] BoxSpace (Λ.image (· + x))` induced by translation
by `x : ℤ^d`. -/
def boxTranslateEquiv {d : ℕ} (Λ : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    BoxSpace Λ ≃ₗᵢ[ℂ] BoxSpace (Λ.image (· + x)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (boxSiteTranslateEquiv Λ x)

@[simp]
theorem boxTranslateEquiv_apply {d : ℕ} (Λ : Finset (Fin d → ℤ)) (x : Fin d → ℤ)
    (u : BoxSpace Λ) (b : Λ.image (· + x)) :
    boxTranslateEquiv Λ x u b = u ((boxSiteTranslateEquiv Λ x).symm b) := by
  rfl

@[simp]
theorem boxTranslateEquiv_symm_apply {d : ℕ} (Λ : Finset (Fin d → ℤ)) (x : Fin d → ℤ)
    (v : BoxSpace (Λ.image (· + x))) (a : Λ) :
    (boxTranslateEquiv Λ x).symm v a = v (boxSiteTranslateEquiv Λ x a) := by
  dsimp [boxTranslateEquiv]
  rw [LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply]
  change v ((boxSiteTranslateEquiv Λ x).symm.symm a) = v (boxSiteTranslateEquiv Λ x a)
  rw [Equiv.symm_symm]

/-- Finite-volume unitary translation covariance of the Dirichlet restriction:
`(boxTranslateEquiv Λ x).conjStarAlgEquiv (dirichletOp (qpOperator ε v ω (θ + x·ω)) Λ) =`
`dirichletOp (qpOperator ε v ω θ) (Λ.image (· + x))`. -/
theorem dirichletOp_qpOperator_translate_equiv {d : ℕ} (ε : ℝ) (v : C(UnitAddCircle, ℝ))
    (ω : Fin d → ℝ) (θ : UnitAddCircle) (Λ : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    (boxTranslateEquiv Λ x).conjStarAlgEquiv
        (dirichletOp (qpOperator ε v ω (θ + (Dynamics.freqPairing x ω : UnitAddCircle))) Λ) =
      dirichletOp (qpOperator ε v ω θ) (Λ.image (· + x)) := by
  ext u b
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  rw [boxTranslateEquiv_apply]
  rw [dirichletOp_apply, dirichletOp_apply]
  let a : Λ := (boxSiteTranslateEquiv Λ x).symm b
  have ha_coe : (a : Fin d → ℤ) + x = (b : Fin d → ℤ) := by
    simp [a, boxSiteTranslateEquiv]
  have hshift : boxInclusion Λ ((boxTranslateEquiv Λ x).symm u) =
      PeriodicSchrodinger.latticeShift d x (boxInclusion (Λ.image (· + x)) u) := by
    ext y
    rw [PeriodicSchrodinger.latticeShift_apply, boxInclusion_def, boxInclusion_def]
    by_cases hy : y ∈ Λ
    · have hyx : y + x ∈ Λ.image (· + x) := Finset.mem_image_of_mem _ hy
      simp only [hy, ↓reduceDIte, hyx, boxTranslateEquiv_symm_apply]
      rfl
    · have hyx : y + x ∉ Λ.image (· + x) := by
        intro hmem
        obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hmem
        have : y = z := by
          have := congrArg (· - x) hzx
          simpa using this.symm
        exact hy (this ▸ hz)
      simp [hy]
  rw [hshift]
  have heq_op : PeriodicSchrodinger.latticeShift d x
      (qpOperator ε v ω θ (boxInclusion (Λ.image (· + x)) u)) =
      qpOperator ε v ω (θ + (Dynamics.freqPairing x ω : UnitAddCircle))
        (PeriodicSchrodinger.latticeShift d x (boxInclusion (Λ.image (· + x)) u)) := by
    have hconj := latticeShift_conj_qpOperator ε v ω θ x
    have h1 := congrArg (fun T : L2Lattice d →L[ℂ] L2Lattice d ↦
      T (PeriodicSchrodinger.latticeShift d x (boxInclusion (Λ.image (· + x)) u))) hconj
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      (PeriodicSchrodinger.latticeShift d x).symm_apply_apply] at h1
    exact h1
  have hval := congrArg (fun ψ : L2Lattice d ↦ ψ (a : Fin d → ℤ)) heq_op
  rw [PeriodicSchrodinger.latticeShift_apply, ha_coe] at hval
  exact hval.symm

/-! ### 4. Concrete Diophantine, Non-Diophantine, and Operator Witnesses -/

/-- In dimension `d = 1`, `IsDiophantineTorusVector ![α] τ γ` reduces to `1 < τ`, `0 < γ`,
`α ∈ [0, 1]`, and `γ * |(k : ℝ)| ^ (-τ) ≤ ‖((k * α : ℝ) : UnitAddCircle)‖` for all `k ≠ 0`. -/
theorem isDiophantineTorusVector_singleton_iff (α τ γ : ℝ) :
    IsDiophantineTorusVector ![α] τ γ ↔
      1 < τ ∧ 0 < γ ∧ α ∈ Set.Icc 0 1 ∧
        ∀ k : ℤ, k ≠ 0 →
          γ * |(k : ℝ)| ^ (-τ) ≤ ‖((k * α : ℝ) : UnitAddCircle)‖ := by
  have hcast : ∀ k : ℤ, ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := fun k ↦ by
    calc ((k.natAbs : ℕ) : ℝ) = (((k.natAbs : ℤ) : ℝ)) := rfl
      _ = ((|k| : ℤ) : ℝ) := by rw [Int.abs_eq_natAbs]
      _ = |(k : ℝ)| := Int.cast_abs
  rw [isDiophantineTorusVector_iff]
  simp only [Nat.cast_one, Fin.forall_fin_one, Matrix.cons_val_zero]
  constructor
  · rintro ⟨hτ, hγ, hα, hk⟩
    refine ⟨hτ, hγ, hα, fun k hkne ↦ ?_⟩
    have hx : (fun _ : Fin 1 ↦ k) ≠ 0 := fun h0 ↦ hkne (congrFun h0 0)
    have hspec := hk _ hx
    rw [Dynamics.freqPairing_def, l1NormReal_def, l1Norm_def,
      Fin.sum_univ_one, Fin.sum_univ_one, hcast] at hspec
    simpa using hspec
  · rintro ⟨hτ, hγ, hα, hk⟩
    refine ⟨hτ, hγ, hα, fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    have hspec := hk (x 0) hx0
    rw [Dynamics.freqPairing_def, l1NormReal_def, l1Norm_def,
      Fin.sum_univ_one, Fin.sum_univ_one, hcast]
    simpa using hspec

/-- Rational frequencies `p / q` fail `IsDiophantineTorusVector` for all `τ > 1` and `γ > 0`. -/
theorem not_isDiophantineTorusVector_rational {d : ℕ} (hd : 0 < d) (ω : Fin d → ℝ)
    (hω0 : ∃ q : ℤ, q ≠ 0 ∧ ∃ l : ℤ, (q : ℝ) * ω ⟨0, hd⟩ = (l : ℝ)) (τ γ : ℝ) :
    ¬ IsDiophantineTorusVector ω τ γ := by
  intro hω
  rw [isDiophantineTorusVector_iff] at hω
  obtain ⟨q, hq0, l, hql⟩ := hω0
  let i₀ : Fin d := ⟨0, hd⟩
  let x : Fin d → ℤ := Pi.single i₀ q
  have hx0 : x ≠ 0 := by
    intro h0
    have this := congrFun h0 i₀
    rw [Pi.zero_apply] at this
    change (Pi.single i₀ q : Fin d → ℤ) i₀ = 0 at this
    rw [Pi.single_eq_same] at this
    exact hq0 this
  have hle := hω.2.2.2 x hx0
  have hfreq : Dynamics.freqPairing x ω = (l : ℝ) := by
    rw [Dynamics.freqPairing_def]
    calc ∑ i : Fin d, (x i : ℝ) * ω i
        = (x i₀ : ℝ) * ω i₀ := by
            refine Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (by simp)
            simp [x, hi]
      _ = (l : ℝ) := by simp [x, i₀, hql]
  have hnorm0 : ‖((Dynamics.freqPairing x ω : ℝ) : UnitAddCircle)‖ = 0 := by
    rw [hfreq]
    have hz : ((l : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨l, by simp⟩
    rw [hz, norm_zero]
  have hx_pos : 0 < l1NormReal x := by
    rw [l1NormReal_def, Nat.cast_pos, Nat.pos_iff_ne_zero]
    exact fun h0 ↦ hx0 (l1Norm_eq_zero_iff.mp h0)
  have hpos : 0 < γ * (l1NormReal x) ^ (-τ) := mul_pos hω.2.1 (Real.rpow_pos_of_pos hx_pos _)
  linarith

/-- Explicit 1D Diophantine torus witness `ω = ![Real.sqrt 2 - 1]` with `τ = 2` and `γ = 1 / 5`,
using Liouville's quadratic estimate
`|(k : ℝ) * Real.sqrt 2 - l| * |(k : ℝ) * Real.sqrt 2 + l| = |2 k² - l²| ≥ 1`. -/
theorem isDiophantineTorusVector_sqrt_two_sub_one :
    IsDiophantineTorusVector ![Real.sqrt 2 - 1] 2 (1 / 5) := by
  rw [isDiophantineTorusVector_singleton_iff]
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsq_le2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]; norm_num
  refine ⟨by norm_num, by norm_num, ⟨by linarith, by linarith⟩, fun k hk ↦ ?_⟩
  rw [UnitAddCircle.norm_eq]
  set l : ℤ := round ((k : ℝ) * (Real.sqrt 2 - 1))
  set m : ℤ := l + k
  have hdiff : (k : ℝ) * (Real.sqrt 2 - 1) - (l : ℝ) = (k : ℝ) * Real.sqrt 2 - (m : ℝ) := by
    push_cast [m]; ring
  rw [hdiff]
  have hquad_ne : 2 * k ^ 2 - m ^ 2 ≠ 0 := by
    intro h0
    have hsq2 : ((k : ℝ) * Real.sqrt 2) ^ 2 = (m : ℝ) ^ 2 := by
      have : (2 : ℝ) * (k : ℝ) ^ 2 - (m : ℝ) ^ 2 = 0 := by exact_mod_cast h0
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    have hrat : Real.sqrt 2 = (m : ℝ) / (k : ℝ) ∨ Real.sqrt 2 = -(m : ℝ) / (k : ℝ) := by
      have hk_r : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hprod : ((k : ℝ) * Real.sqrt 2 - m) * ((k : ℝ) * Real.sqrt 2 + m) = 0 := by linarith
      rcases mul_eq_zero.mp hprod with hminus | hplus
      · exact Or.inl (eq_div_of_mul_eq hk_r (by linarith))
      · exact Or.inr (eq_div_of_mul_eq hk_r (by linarith))
    rcases hrat with h1 | h2
    · exact irrational_sqrt_two (by rw [h1]; exact ⟨(m : ℚ) / k, by push_cast; rfl⟩)
    · exact irrational_sqrt_two (by rw [h2]; exact ⟨(-(m : ℚ) / k), by push_cast; rfl⟩)
  have hquad_abs :
      (1 : ℝ) ≤ |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| * |(k : ℝ) * Real.sqrt 2 + (m : ℝ)| := by
    rw [← abs_mul]
    have hprod_eq : ((k : ℝ) * Real.sqrt 2 - (m : ℝ)) * ((k : ℝ) * Real.sqrt 2 + (m : ℝ)) =
        ((2 * k ^ 2 - m ^ 2 : ℤ) : ℝ) := by
      push_cast; ring_nf; rw [Real.sq_sqrt (by norm_num)]
    rw [hprod_eq]
    exact_mod_cast Int.one_le_abs hquad_ne
  by_cases hclose : |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| < 1
  · have hm_bound : |(m : ℝ)| ≤ 2 * |(k : ℝ)| + 1 := by
      have h1 : |(m : ℝ)| ≤ |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| + |(k : ℝ) * Real.sqrt 2| := by
        have := abs_add_le ((m : ℝ) - (k : ℝ) * Real.sqrt 2) ((k : ℝ) * Real.sqrt 2)
        simpa [abs_sub_comm] using this
      have h2 : |(k : ℝ) * Real.sqrt 2| ≤ 2 * |(k : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
        nlinarith [abs_nonneg (k : ℝ)]
      linarith
    have hsum_bound : |(k : ℝ) * Real.sqrt 2 + (m : ℝ)| ≤ 5 * |(k : ℝ)| ^ 2 := by
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      have h1 : |(k : ℝ) * Real.sqrt 2 + (m : ℝ)| ≤ |(k : ℝ) * Real.sqrt 2| + |(m : ℝ)| :=
        abs_add_le _ _
      have h2 : |(k : ℝ) * Real.sqrt 2| ≤ 2 * |(k : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
        nlinarith [abs_nonneg (k : ℝ)]
      nlinarith
    have hpos_sum : 0 < |(k : ℝ) * Real.sqrt 2 + (m : ℝ)| := by
      by_contra hle
      have h0 : |(k : ℝ) * Real.sqrt 2 + (m : ℝ)| = 0 :=
        le_antisymm (le_of_not_gt hle) (abs_nonneg _)
      rw [h0, mul_zero] at hquad_abs
      linarith
    have hinv : (1 : ℝ) / (5 * |(k : ℝ)| ^ 2) ≤ |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| := by
      have hdiv :
          (1 : ℝ) / |(k : ℝ) * Real.sqrt 2 + (m : ℝ)| ≤ |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| :=
        (div_le_iff₀ hpos_sum).mpr (by linarith)
      refine le_trans ?_ hdiv
      exact one_div_le_one_div_of_le hpos_sum hsum_bound
    have hk_ne0 : |(k : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hk)
    calc (1 / 5 : ℝ) * |(k : ℝ)| ^ (-(2 : ℝ))
        = (1 : ℝ) / (5 * |(k : ℝ)| ^ 2) := by
            rw [show (-(2 : ℝ)) = (-((2 : ℕ) : ℝ)) by norm_num, Real.rpow_neg (abs_nonneg _),
              Real.rpow_natCast]
            field_simp [hk_ne0]
      _ ≤ |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| := hinv
  · have hge1 : (1 : ℝ) ≤ |(k : ℝ) * Real.sqrt 2 - (m : ℝ)| := le_of_not_gt hclose
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have hle_rhs : (1 / 5 : ℝ) * |(k : ℝ)| ^ (-(2 : ℝ)) ≤ 1 := by
      rw [show (-(2 : ℝ)) = (-((2 : ℕ) : ℝ)) by norm_num, Real.rpow_neg (abs_nonneg _),
        Real.rpow_natCast]
      have hk_sq : (1 : ℝ) ≤ |(k : ℝ)| ^ 2 := by nlinarith
      have hinv_le : (|(k : ℝ)| ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk_sq
      linarith
    exact hle_rhs.trans hge1

/-- Concrete positive-and-self-adjoint quasi-periodic Schrödinger witness in dimension `d = 1`
with Diophantine frequency `ω = ![Real.sqrt 2 - 1]`. -/
theorem qpOperator_cosine_witness :
    IsDiophantineTorusVector ![Real.sqrt 2 - 1] 2 (1 / 5) ∧
      ∀ θ : UnitAddCircle,
        IsSelfAdjoint
          (qpOperator (1 / 10) ⟨fun _ ↦ 0, continuous_const⟩ ![Real.sqrt 2 - 1] θ) ∧
        ‖qpOperator (1 / 10) ⟨fun _ ↦ 0, continuous_const⟩ ![Real.sqrt 2 - 1] θ‖ ≤ 1 / 5 := by
  exact ⟨isDiophantineTorusVector_sqrt_two_sub_one, fun θ ↦
    ⟨isSelfAdjoint_qpOperator _ _ _ θ, by
      have h := norm_qpOperator_le (1 / 10) ⟨fun _ ↦ 0, continuous_const⟩ ![Real.sqrt 2 - 1] θ
      have hv0 : (⟨fun _ ↦ (0 : ℝ), continuous_const⟩ : C(UnitAddCircle, ℝ)) = 0 := rfl
      rw [hv0, norm_zero, add_zero] at h
      exact h.trans (by norm_num)⟩⟩

end LatticeSchrodinger

end
end

