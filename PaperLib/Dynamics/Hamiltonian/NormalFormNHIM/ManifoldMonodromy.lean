module

public import PaperLib.Dynamics.Hamiltonian.Diophantine
public import PaperLib.Dynamics.Hamiltonian.NormalFormNHIM.SaddleScaling
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Non-Resonant Normal Forms, NHIM Invariance, and Block-Diagonal Monodromy

Foundations under standard Lean axioms for non-resonant hyperbolic-elliptic Hamiltonian normal
forms, normally hyperbolic invariant manifolds (NHIMs), and block-diagonal monodromy spectra:

- **Non-resonant frequencies, normal form Hamiltonians, and first integrals**:
  `Dynamics.IsNonResonantFreq` implied by `Dynamics.IsDiophantineVector` and yielding `ℤ`- and
  `ℚ`-linear independence; `Dynamics.saddleAction`, `Dynamics.bathAction`, `Dynamics.bathActions`,
  `Dynamics.normalFormHamiltonian`, `Dynamics.nonlinearLyapunovAt`,
  `Dynamics.nonlinearBathFreqAt`, `Dynamics.nonlinearLyapunov`, `Dynamics.nonlinearBathFreq`,
  `Dynamics.quadNormalForm`, `Dynamics.polyNormalForm`, exact Hamiltonian vector field formula,
  Poisson-bracket involution, and conservation of all actions along integral curves.
- **NHIM, stable/unstable manifolds, and block-diagonal monodromy**:
  `Dynamics.nhimSubmanifold` as the transverse intersection of `Dynamics.localStableManifold`
  and `Dynamics.localUnstableManifold`; exact Fréchet derivative
  `Dynamics.fderiv_actionAngleNFVectorField_nhim` (`Dynamics.nhimJacobianMat`), block-diagonal
  matrix exponential `Dynamics.exp_smul_nhimJacobianMat` (`Dynamics.nhimMonodromyMat`,
  `Dynamics.bathShearMonodromy`), and characteristic polynomial
  `Dynamics.det_nhimMonodromyMat_sub_smul_one`.
-/

namespace Dynamics

section Helpers

private lemma fin_two_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | n, hn⟩; · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma hasDerivAt_exp_mul (a s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.exp (a * r)) (a * Real.exp (a * s)) s :=
  ((Real.hasDerivAt_exp (a * s)).comp s ((hasDerivAt_id s).const_mul a)).congr_deriv (by ring)

end Helpers

end Dynamics

@[expose] public section

namespace Dynamics

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Topology

/-! ### Non-resonant frequencies, normal form Hamiltonians, and first integrals -/

section NonResonantAndNormalForm

/-- Integer non-resonance of a frequency vector $\omega : \mathrm{Fin}\,f \to \mathbb{R}$:
$\langle k, \omega \rangle \ne 0$ for every nonzero $k \in \mathbb{Z}^f \setminus \{0\}$. -/
def IsNonResonantFreq {f : ℕ} (ω : Fin f → ℝ) : Prop :=
  ∀ k : Fin f → ℤ, k ≠ 0 → freqPairing k ω ≠ 0

/-- Definitional expansion of `Dynamics.IsNonResonantFreq`. -/
lemma isNonResonantFreq_def {f : ℕ} (ω : Fin f → ℝ) :
    IsNonResonantFreq ω = (∀ k : Fin f → ℤ, k ≠ 0 → freqPairing k ω ≠ 0) := rfl

/-- Characterization of `Dynamics.IsNonResonantFreq` via nonzero integer frequency pairings. -/
lemma isNonResonantFreq_iff {f : ℕ} {ω : Fin f → ℝ} :
    IsNonResonantFreq ω ↔ ∀ k : Fin f → ℤ, k ≠ 0 → freqPairing k ω ≠ 0 := Iff.rfl

/-- Every $(\gamma, \tau)$-Diophantine frequency vector is non-resonant. -/
theorem IsDiophantineVector.isNonResonantFreq {f : ℕ} {ω : Fin f → ℝ} {γ τ : ℝ}
    (hω : IsDiophantineVector ω γ τ) : IsNonResonantFreq ω :=
  fun _ hk ↦ hω.freqPairing_ne_zero hk

/-- Nonzero frequency pairing from `Dynamics.IsNonResonantFreq`. -/
lemma IsNonResonantFreq.freqPairing_ne_zero {f : ℕ} {ω : Fin f → ℝ}
    (hω : IsNonResonantFreq ω) {k : Fin f → ℤ} (hk : k ≠ 0) : freqPairing k ω ≠ 0 := hω k hk

/-- Non-resonant frequencies are $\mathbb{Z}$-linearly independent. -/
theorem IsNonResonantFreq.linearIndependent_int {f : ℕ} {ω : Fin f → ℝ}
    (hω : IsNonResonantFreq ω) : LinearIndependent ℤ ω := by
  rw [Fintype.linearIndependent_iff]; intro k hk i; by_contra hki
  apply hω.freqPairing_ne_zero (fun hk0 ↦ hki (congrFun hk0 i))
  rw [freqPairing_def]; simpa [zsmul_eq_mul] using hk

/-- Non-resonant frequencies are $\mathbb{Q}$-linearly independent. -/
theorem IsNonResonantFreq.linearIndependent_rat {f : ℕ} {ω : Fin f → ℝ}
    (hω : IsNonResonantFreq ω) : LinearIndependent ℚ ω := by
  rw [Fintype.linearIndependent_iff]; intro r hr i
  let D : ℕ := ∏ j : Fin f, (r j).den
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ (r j).pos).ne'
  let k : Fin f → ℤ := fun j ↦ (r j).num * ((D / (r j).den : ℕ) : ℤ)
  have hk_cast : ∀ j : Fin f, (k j : ℝ) = (r j : ℝ) * (D : ℝ) := fun j ↦ by
    have hmul : ((r j).den : ℝ) * ((D / (r j).den : ℕ) : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel'
        (Finset.dvd_prod_of_mem (fun l : Fin f ↦ (r l).den) (Finset.mem_univ j))
    rw [Rat.cast_def, ← hmul]; simp only [k, Int.cast_mul, Int.cast_natCast]
    field_simp [Nat.cast_ne_zero.mpr (r j).den_nz]
  have hk_sum : ∑ j : Fin f, k j • ω j = 0 := by
    have hr' : ∑ j : Fin f, (r j : ℝ) * ω j = 0 := by simpa [Rat.smul_def] using hr
    calc ∑ j : Fin f, k j • ω j
        = (D : ℝ) * ∑ j : Fin f, (r j : ℝ) * ω j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [zsmul_eq_mul, hk_cast j]; ring
      _ = 0 := by rw [hr', mul_zero]
  have hri : (r i : ℝ) * (D : ℝ) = 0 := by
    rw [← hk_cast i, Fintype.linearIndependent_iff.mp hω.linearIndependent_int k hk_sum i,
      Int.cast_zero]
  exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hri).resolve_right hD_ne)

/-- The frequency vector $(1, \sqrt{2})$ is non-resonant. -/
theorem isNonResonantFreq_one_sqrt_two : IsNonResonantFreq ![1, Real.sqrt 2] :=
  isDiophantineVector_one_sqrt_two.isNonResonantFreq

/-- The resonant frequency vector $(1, 1)$ is not non-resonant. -/
theorem not_isNonResonantFreq_one_one : ¬ IsNonResonantFreq ![1, 1] := by
  intro h; let k : Fin 2 → ℤ := ![1, -1]
  have hk : k ≠ 0 := fun hk0 ↦ by have h0 : k 0 = 0 := congrFun hk0 0; simp [k] at h0
  apply h.freqPairing_ne_zero hk; rw [freqPairing_def, Fin.sum_univ_two]; simp [k]

/-- Phase space $\mathbb{R}^{f+1} \times \mathbb{R}^{f+1}$ for $1$ saddle mode (index $0$) and $f$
elliptic bath modes (indices $k + 1$). -/
abbrev SaddleCenterPhase (f : ℕ) :=
  EuclideanSpace ℝ (Fin (f + 1)) × EuclideanSpace ℝ (Fin (f + 1))

/-- Hyperbolic saddle action $I(q, p) = \frac{1}{2}(p_0^2 - q_0^2)$ on `SaddleCenterPhase f`. -/
noncomputable def saddleAction {f : ℕ} (z : SaddleCenterPhase f) : ℝ :=
  (1 / 2 : ℝ) * (z.2.ofLp 0 ^ 2 - z.1.ofLp 0 ^ 2)

/-- Definitional expansion of `Dynamics.saddleAction`. -/
lemma saddleAction_def {f : ℕ} (z : SaddleCenterPhase f) :
    saddleAction z = (1 / 2 : ℝ) * (z.2.ofLp 0 ^ 2 - z.1.ofLp 0 ^ 2) := rfl

@[simp, grind =] lemma saddleAction_apply {f : ℕ} (q p : EuclideanSpace ℝ (Fin (f + 1))) :
    saddleAction (q, p) = (1 / 2 : ℝ) * (p.ofLp 0 ^ 2 - q.ofLp 0 ^ 2) := rfl

/-- Elliptic bath action $J_k(q, p) = \frac{1}{2}(q_{k+1}^2 + p_{k+1}^2)$ for mode $k$. -/
noncomputable def bathAction {f : ℕ} (z : SaddleCenterPhase f) (k : Fin f) : ℝ :=
  (1 / 2 : ℝ) * (z.1.ofLp k.succ ^ 2 + z.2.ofLp k.succ ^ 2)

/-- Definitional expansion of `Dynamics.bathAction`. -/
lemma bathAction_def {f : ℕ} (z : SaddleCenterPhase f) (k : Fin f) :
    bathAction z k = (1 / 2 : ℝ) * (z.1.ofLp k.succ ^ 2 + z.2.ofLp k.succ ^ 2) := rfl

@[simp, grind =]
lemma bathAction_apply {f : ℕ} (q p : EuclideanSpace ℝ (Fin (f + 1))) (k : Fin f) :
    bathAction (q, p) k = (1 / 2 : ℝ) * (q.ofLp k.succ ^ 2 + p.ofLp k.succ ^ 2) := rfl

/-- Vector of all $f$ elliptic bath actions $J(q, p) = (J_0(q, p), \dots, J_{f-1}(q, p))$. -/
noncomputable def bathActions {f : ℕ} (z : SaddleCenterPhase f) : Fin f → ℝ :=
  fun k ↦ bathAction z k

/-- Definitional expansion of `Dynamics.bathActions`. -/
lemma bathActions_def {f : ℕ} (z : SaddleCenterPhase f) :
    bathActions z = fun k ↦ bathAction z k := rfl

@[simp, grind =] lemma bathActions_apply {f : ℕ} (z : SaddleCenterPhase f) (k : Fin f) :
    bathActions z k = bathAction z k := rfl

/-- Normal form Hamiltonian $H(q, p) = H_{\mathrm{NF}}(I(q, p), J(q, p))$. -/
noncomputable def normalFormHamiltonian {f : ℕ} (H_NF : ℝ × (Fin f → ℝ) → ℝ)
    (z : SaddleCenterPhase f) : ℝ := H_NF (saddleAction z, bathActions z)

/-- Definitional expansion of `Dynamics.normalFormHamiltonian`. -/
lemma normalFormHamiltonian_def {f : ℕ} (H_NF : ℝ × (Fin f → ℝ) → ℝ) (z : SaddleCenterPhase f) :
    normalFormHamiltonian H_NF z = H_NF (saddleAction z, bathActions z) := rfl

/-- Action-dependent nonlinear saddle Lyapunov exponent
$\Lambda(I, J) = \partial_I H_{\mathrm{NF}}(I, J)$. -/
noncomputable def nonlinearLyapunovAt {f : ℕ} (H_NF : ℝ × (Fin f → ℝ) → ℝ)
    (I : ℝ) (J : Fin f → ℝ) : ℝ :=
  fderiv ℝ H_NF (I, J) (1, 0)

/-- Definitional expansion of `Dynamics.nonlinearLyapunovAt`. -/
lemma nonlinearLyapunovAt_def {f : ℕ} (H_NF : ℝ × (Fin f → ℝ) → ℝ)
    (I : ℝ) (J : Fin f → ℝ) :
    nonlinearLyapunovAt H_NF I J = fderiv ℝ H_NF (I, J) (1, 0) := rfl

/-- Action-dependent nonlinear elliptic bath frequency vector
$\Omega_k(I, J) = \partial_{J_k} H_{\mathrm{NF}}(I, J)$. -/
noncomputable def nonlinearBathFreqAt {f : ℕ} (H_NF : ℝ × (Fin f → ℝ) → ℝ)
    (I : ℝ) (J : Fin f → ℝ) : Fin f → ℝ :=
  fun k ↦ fderiv ℝ H_NF (I, J) (0, Pi.single k 1)

/-- Definitional expansion of `Dynamics.nonlinearBathFreqAt`. -/
lemma nonlinearBathFreqAt_def {f : ℕ} (H_NF : ℝ × (Fin f → ℝ) → ℝ)
    (I : ℝ) (J : Fin f → ℝ) :
    nonlinearBathFreqAt H_NF I J = fun k ↦ fderiv ℝ H_NF (I, J) (0, Pi.single k 1) := rfl

@[simp, grind =]
lemma nonlinearBathFreqAt_apply {f : ℕ} (H_NF : ℝ × (Fin f → ℝ) → ℝ)
    (I : ℝ) (J : Fin f → ℝ) (k : Fin f) :
    nonlinearBathFreqAt H_NF I J k = fderiv ℝ H_NF (I, J) (0, Pi.single k 1) := rfl

/-- Nonlinear saddle Lyapunov exponent on the NHIM: $\Lambda(J) = \partial_I H_{\mathrm{NF}}(0, J)$.
-/
noncomputable def nonlinearLyapunov {f : ℕ} (H_NF : ℝ × (Fin f → ℝ) → ℝ) (J : Fin f → ℝ) : ℝ :=
  fderiv ℝ H_NF (0, J) (1, 0)

/-- Definitional expansion of `Dynamics.nonlinearLyapunov`. -/
lemma nonlinearLyapunov_def {f : ℕ} (H_NF : ℝ × (Fin f → ℝ) → ℝ) (J : Fin f → ℝ) :
    nonlinearLyapunov H_NF J = fderiv ℝ H_NF (0, J) (1, 0) := rfl

/-- `Dynamics.nonlinearLyapunov` is `Dynamics.nonlinearLyapunovAt` evaluated at $I = 0$. -/
lemma nonlinearLyapunov_eq_at_zero {f : ℕ} (H_NF : ℝ × (Fin f → ℝ) → ℝ) (J : Fin f → ℝ) :
    nonlinearLyapunov H_NF J = nonlinearLyapunovAt H_NF 0 J := rfl

/-- Nonlinear elliptic bath frequency vector on the NHIM:
$\Omega_k(J) = \partial_{J_k} H_{\mathrm{NF}}(0, J)$. -/
noncomputable def nonlinearBathFreq {f : ℕ} (H_NF : ℝ × (Fin f → ℝ) → ℝ) (J : Fin f → ℝ) :
    Fin f → ℝ := fun k ↦ fderiv ℝ H_NF (0, J) (0, Pi.single k 1)

/-- Definitional expansion of `Dynamics.nonlinearBathFreq`. -/
lemma nonlinearBathFreq_def {f : ℕ} (H_NF : ℝ × (Fin f → ℝ) → ℝ) (J : Fin f → ℝ) :
    nonlinearBathFreq H_NF J = fun k ↦ fderiv ℝ H_NF (0, J) (0, Pi.single k 1) := rfl

@[simp, grind =]
lemma nonlinearBathFreq_apply {f : ℕ} (H_NF : ℝ × (Fin f → ℝ) → ℝ) (J : Fin f → ℝ) (k : Fin f) :
    nonlinearBathFreq H_NF J k = fderiv ℝ H_NF (0, J) (0, Pi.single k 1) := rfl

/-- `Dynamics.nonlinearBathFreq` is `Dynamics.nonlinearBathFreqAt` evaluated at $I = 0$. -/
lemma nonlinearBathFreq_eq_at_zero {f : ℕ} (H_NF : ℝ × (Fin f → ℝ) → ℝ) (J : Fin f → ℝ) :
    nonlinearBathFreq H_NF J = nonlinearBathFreqAt H_NF 0 J := rfl

/-- Quadratic normal form profile $H_{\mathrm{quad}}(I, J) = E_0 + \lambda I + \sum_k \omega_k J_k$.
-/
def quadNormalForm {f : ℕ} (E₀ lam : ℝ) (ω : Fin f → ℝ) (x : ℝ × (Fin f → ℝ)) : ℝ :=
  E₀ + lam * x.1 + ∑ k : Fin f, ω k * x.2 k

/-- Definitional expansion of `Dynamics.quadNormalForm`. -/
lemma quadNormalForm_def {f : ℕ} (E₀ lam : ℝ) (ω : Fin f → ℝ) (x : ℝ × (Fin f → ℝ)) :
    quadNormalForm E₀ lam ω x = E₀ + lam * x.1 + ∑ k : Fin f, ω k * x.2 k := rfl

@[simp, grind =]
lemma quadNormalForm_apply {f : ℕ} (E₀ lam : ℝ) (ω : Fin f → ℝ) (I : ℝ) (J : Fin f → ℝ) :
    quadNormalForm E₀ lam ω (I, J) = E₀ + lam * I + ∑ k : Fin f, ω k * J k := rfl

/-- Polynomial normal form profile up to quadratic action terms:
$E_0 + \lambda I + \sum_k \omega_k J_k + \frac{1}{2} a I^2 + I \sum_k b_k J_k +
\frac{1}{2} \sum_{j, k} C_{jk} J_j J_k$. -/
noncomputable def polyNormalForm {f : ℕ} (E₀ lam : ℝ) (ω : Fin f → ℝ) (a : ℝ) (b : Fin f → ℝ)
    (C : Matrix (Fin f) (Fin f) ℝ) (x : ℝ × (Fin f → ℝ)) : ℝ :=
  E₀ + lam * x.1 + ∑ k : Fin f, ω k * x.2 k + (1 / 2 : ℝ) * a * x.1 ^ 2 +
    x.1 * ∑ k : Fin f, b k * x.2 k +
    (1 / 2 : ℝ) * ∑ j : Fin f, ∑ k : Fin f, C j k * x.2 j * x.2 k

/-- Definitional expansion of `Dynamics.polyNormalForm`. -/
lemma polyNormalForm_def {f : ℕ} (E₀ lam : ℝ) (ω : Fin f → ℝ) (a : ℝ) (b : Fin f → ℝ)
    (C : Matrix (Fin f) (Fin f) ℝ) (x : ℝ × (Fin f → ℝ)) :
    polyNormalForm E₀ lam ω a b C x =
      E₀ + lam * x.1 + ∑ k : Fin f, ω k * x.2 k + (1 / 2 : ℝ) * a * x.1 ^ 2 +
        x.1 * ∑ k : Fin f, b k * x.2 k +
        (1 / 2 : ℝ) * ∑ j : Fin f, ∑ k : Fin f, C j k * x.2 j * x.2 k := rfl

@[simp, grind =]
lemma polyNormalForm_apply {f : ℕ} (E₀ lam : ℝ) (ω : Fin f → ℝ) (a : ℝ) (b : Fin f → ℝ)
    (C : Matrix (Fin f) (Fin f) ℝ) (I : ℝ) (J : Fin f → ℝ) :
    polyNormalForm E₀ lam ω a b C (I, J) =
      E₀ + lam * I + ∑ k : Fin f, ω k * J k + (1 / 2 : ℝ) * a * I ^ 2 +
        I * ∑ k : Fin f, b k * J k +
        (1 / 2 : ℝ) * ∑ j : Fin f, ∑ k : Fin f, C j k * J j * J k := rfl

@[simp, grind =]
lemma polyNormalForm_zero_nonlinear {f : ℕ} (E₀ lam : ℝ) (ω : Fin f → ℝ) :
    polyNormalForm E₀ lam ω 0 0 0 = quadNormalForm E₀ lam ω := by
  ext ⟨I, J⟩; simp [polyNormalForm_apply, quadNormalForm_apply]

/-- Fréchet derivative of `Dynamics.quadNormalForm`. -/
lemma hasFDerivAt_quadNormalForm {f : ℕ} (E₀ lam : ℝ) (ω : Fin f → ℝ) (x : ℝ × (Fin f → ℝ)) :
    HasFDerivAt (quadNormalForm E₀ lam ω)
      (lam • ContinuousLinearMap.fst ℝ ℝ (Fin f → ℝ) +
        ∑ k : Fin f, ω k • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin f ↦ ℝ) k).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin f → ℝ)))) x := by
  have h1 : HasFDerivAt (fun y : ℝ × (Fin f → ℝ) ↦ E₀ + lam * y.1)
      (lam • ContinuousLinearMap.fst ℝ ℝ (Fin f → ℝ)) x := by
    simpa using ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul lam).const_add E₀
  have h2 : HasFDerivAt (fun y : ℝ × (Fin f → ℝ) ↦ ∑ k : Fin f, ω k * y.2 k)
      (∑ k : Fin f, ω k • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin f ↦ ℝ) k).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin f → ℝ)))) x := by
    simpa using HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin f ↦ ℝ) k).hasFDerivAt).comp x
        hasFDerivAt_snd).const_mul (ω k)
  exact h1.add h2

/-- Global differentiability of `Dynamics.quadNormalForm`. -/
lemma differentiable_quadNormalForm {f : ℕ} (E₀ lam : ℝ) (ω : Fin f → ℝ) :
    Differentiable ℝ (quadNormalForm E₀ lam ω) :=
  fun x ↦ (hasFDerivAt_quadNormalForm E₀ lam ω x).differentiableAt

@[simp, grind =]
theorem nonlinearLyapunov_quadNormalForm {f : ℕ} (E₀ lam : ℝ) (ω : Fin f → ℝ) (J : Fin f → ℝ) :
    nonlinearLyapunov (quadNormalForm E₀ lam ω) J = lam := by
  rw [nonlinearLyapunov_def, (hasFDerivAt_quadNormalForm E₀ lam ω (0, J)).fderiv]; simp

@[simp, grind =]
theorem nonlinearBathFreq_quadNormalForm {f : ℕ} (E₀ lam : ℝ) (ω : Fin f → ℝ) (J : Fin f → ℝ) :
    nonlinearBathFreq (quadNormalForm E₀ lam ω) J = ω := by
  ext k; rw [nonlinearBathFreq_apply, (hasFDerivAt_quadNormalForm E₀ lam ω (0, J)).fderiv]
  simp [Pi.single_apply, Finset.sum_ite_eq']

/-- Fréchet derivative of `Dynamics.polyNormalForm`. -/
lemma hasFDerivAt_polyNormalForm {f : ℕ} (E₀ lam : ℝ) (ω : Fin f → ℝ) (a : ℝ) (b : Fin f → ℝ)
    (C : Matrix (Fin f) (Fin f) ℝ) (x : ℝ × (Fin f → ℝ)) :
    HasFDerivAt (polyNormalForm E₀ lam ω a b C)
      ((lam + a * x.1 + ∑ k : Fin f, b k * x.2 k) • ContinuousLinearMap.fst ℝ ℝ (Fin f → ℝ) +
        ∑ k : Fin f, (ω k + b k * x.1 + (1 / 2 : ℝ) * ∑ j : Fin f, (C k j + C j k) * x.2 j) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin f ↦ ℝ) k).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin f → ℝ)))) x := by
  let fstL := ContinuousLinearMap.fst ℝ ℝ (Fin f → ℝ)
  let sndL := ContinuousLinearMap.snd ℝ ℝ (Fin f → ℝ)
  let pj : Fin f → (ℝ × (Fin f → ℝ)) →L[ℝ] ℝ := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin f ↦ ℝ) k).comp sndL
  have hpj (k : Fin f) : HasFDerivAt (fun y : ℝ × (Fin f → ℝ) ↦ y.2 k) (pj k) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin f ↦ ℝ) k).hasFDerivAt).comp x
      hasFDerivAt_snd
  have h1 : HasFDerivAt (fun y : ℝ × (Fin f → ℝ) ↦ E₀ + lam * y.1 + ∑ k : Fin f, ω k * y.2 k)
      (lam • fstL + ∑ k : Fin f, ω k • pj k) x := hasFDerivAt_quadNormalForm E₀ lam ω x
  have h2 : HasFDerivAt (fun y : ℝ × (Fin f → ℝ) ↦ (1 / 2 : ℝ) * a * y.1 ^ 2)
      ((a * x.1) • fstL) x := by
    refine (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).pow 2).const_mul ((1 / 2 : ℝ) * a)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [fstL]; ring
  have hb_sum : HasFDerivAt (fun y : ℝ × (Fin f → ℝ) ↦ ∑ k : Fin f, b k * y.2 k)
      (∑ k : Fin f, b k • pj k) x := by
    simpa using HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ (hpj k).const_mul (b k)
  have h3 : HasFDerivAt (fun y : ℝ × (Fin f → ℝ) ↦ y.1 * ∑ k : Fin f, b k * y.2 k)
      ((∑ k : Fin f, b k * x.2 k) • fstL + ∑ k : Fin f, (b k * x.1) • pj k) x := by
    refine ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).mul hb_sum).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, smul_apply, sum_apply, smul_eq_mul, ContinuousLinearMap.coe_fst']
    rw [Finset.mul_sum, add_comm]
    exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by ring)
  have h4_inner (j k : Fin f) :
      HasFDerivAt (fun y : ℝ × (Fin f → ℝ) ↦ (1 / 2 : ℝ) * (C j k * y.2 j * y.2 k))
        (((1 / 2 : ℝ) * (C j k * x.2 k)) • pj j + ((1 / 2 : ℝ) * (C j k * x.2 j)) • pj k) x := by
    refine ((((hpj j).const_mul (C j k)).mul (hpj k)).const_mul (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [pj]; ring
  have h4 : HasFDerivAt
      (fun y : ℝ × (Fin f → ℝ) ↦ (1 / 2 : ℝ) * ∑ j : Fin f, ∑ k : Fin f, C j k * y.2 j * y.2 k)
      (∑ k : Fin f, ((1 / 2 : ℝ) * ∑ j : Fin f, (C k j + C j k) * x.2 j) • pj k) x := by
    have heq4 :
        (fun y : ℝ × (Fin f → ℝ) ↦ (1 / 2 : ℝ) * ∑ j : Fin f, ∑ k : Fin f, C j k * y.2 j * y.2 k) =
        fun y ↦ ∑ j : Fin f, ∑ k : Fin f, (1 / 2 : ℝ) * (C j k * y.2 j * y.2 k) :=
      funext fun y ↦ by simp_rw [Finset.mul_sum]
    rw [heq4]
    refine (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ h4_inner j k).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [pj, sndL, sum_apply, add_apply, smul_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    have hsplit :
        (∑ j : Fin f, ∑ k : Fin f,
          (1 / 2 * (C j k * x.2 k) * v.2 j + 1 / 2 * (C j k * x.2 j) * v.2 k)) =
        (∑ j : Fin f, ∑ k : Fin f, 1 / 2 * (C j k * x.2 k) * v.2 j) +
        (∑ j : Fin f, ∑ k : Fin f, 1 / 2 * (C j k * x.2 j) * v.2 k) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_add_distrib
    rw [hsplit, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j k ↦ 1 / 2 * (C j k * x.2 j) * v.2 k), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine (((h1.add h2).add h3).add h4).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [fstL, sndL, pj, add_apply, smul_apply, sum_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  have hsum_eq :
      (∑ k : Fin f, ω k * v.2 k) + (∑ k : Fin f, b k * x.1 * v.2 k) +
        (∑ k : Fin f, (1 / 2 : ℝ) * (∑ j : Fin f, (C k j + C j k) * x.2 j) * v.2 k) =
      ∑ k : Fin f, (ω k + b k * x.1 + (1 / 2 : ℝ) * ∑ j : Fin f, (C k j + C j k) * x.2 j) *
        v.2 k := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Global differentiability of `Dynamics.polyNormalForm`. -/
lemma differentiable_polyNormalForm {f : ℕ} (E₀ lam : ℝ) (ω : Fin f → ℝ) (a : ℝ) (b : Fin f → ℝ)
    (C : Matrix (Fin f) (Fin f) ℝ) :
    Differentiable ℝ (polyNormalForm E₀ lam ω a b C) :=
  fun x ↦ (hasFDerivAt_polyNormalForm E₀ lam ω a b C x).differentiableAt

/-- Exact action-dependent nonlinear Lyapunov exponent of `Dynamics.polyNormalForm`:
$\Lambda(I, J) = \lambda + a I + \sum_k b_k J_k$. -/
@[simp, grind =]
theorem nonlinearLyapunovAt_polyNormalForm {f : ℕ} (E₀ lam : ℝ) (ω : Fin f → ℝ) (a : ℝ)
    (b : Fin f → ℝ) (C : Matrix (Fin f) (Fin f) ℝ) (I : ℝ) (J : Fin f → ℝ) :
    nonlinearLyapunovAt (polyNormalForm E₀ lam ω a b C) I J =
      lam + a * I + ∑ k : Fin f, b k * J k := by
  rw [nonlinearLyapunovAt_def, (hasFDerivAt_polyNormalForm E₀ lam ω a b C (I, J)).fderiv]
  simp

/-- Exact NHIM nonlinear Lyapunov exponent of `Dynamics.polyNormalForm`:
$\Lambda(J) = \lambda + \sum_k b_k J_k$. -/
@[simp, grind =]
theorem nonlinearLyapunov_polyNormalForm {f : ℕ} (E₀ lam : ℝ) (ω : Fin f → ℝ) (a : ℝ)
    (b : Fin f → ℝ) (C : Matrix (Fin f) (Fin f) ℝ) (J : Fin f → ℝ) :
    nonlinearLyapunov (polyNormalForm E₀ lam ω a b C) J = lam + ∑ k : Fin f, b k * J k := by
  rw [nonlinearLyapunov_eq_at_zero, nonlinearLyapunovAt_polyNormalForm]
  ring

/-- Exact action-dependent nonlinear bath frequencies of `Dynamics.polyNormalForm` for symmetric
coupling matrix $C = C^T$: $\Omega_k(I, J) = \omega_k + b_k I + \sum_j C_{kj} J_j$. -/
@[grind =]
theorem nonlinearBathFreqAt_polyNormalForm {f : ℕ} (E₀ lam : ℝ) (ω : Fin f → ℝ) (a : ℝ)
    (b : Fin f → ℝ) {C : Matrix (Fin f) (Fin f) ℝ} (hC : C.IsSymm) (I : ℝ) (J : Fin f → ℝ)
    (k : Fin f) :
    nonlinearBathFreqAt (polyNormalForm E₀ lam ω a b C) I J k =
      ω k + b k * I + ∑ j : Fin f, C k j * J j := by
  rw [nonlinearBathFreqAt_apply, (hasFDerivAt_polyNormalForm E₀ lam ω a b C (I, J)).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, mul_zero, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
    Pi.single_apply, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_add]
  have hsym (j : Fin f) : (C k j + C j k) * J j = 2 * (C k j * J j) := by
    have hjk : C j k = C k j := congrFun (congrFun hC k) j
    rw [hjk]; ring
  have hsum :
      (1 / 2 : ℝ) * ∑ j : Fin f, (C k j + C j k) * J j = ∑ j : Fin f, C k j * J j := by
    simp_rw [hsym, ← Finset.mul_sum]
    ring
  linarith

/-- Exact NHIM nonlinear bath frequencies of `Dynamics.polyNormalForm` for symmetric $C = C^T$:
$\Omega_k(J) = \omega_k + \sum_j C_{kj} J_j$. -/
@[grind =]
theorem nonlinearBathFreq_polyNormalForm {f : ℕ} (E₀ lam : ℝ) (ω : Fin f → ℝ) (a : ℝ)
    (b : Fin f → ℝ) {C : Matrix (Fin f) (Fin f) ℝ} (hC : C.IsSymm) (J : Fin f → ℝ) (k : Fin f) :
    nonlinearBathFreq (polyNormalForm E₀ lam ω a b C) J k = ω k + ∑ j : Fin f, C k j * J j := by
  rw [nonlinearBathFreq_eq_at_zero, nonlinearBathFreqAt_polyNormalForm E₀ lam ω a b hC 0 J k]
  ring

private lemma hasFDerivAt_coord_fst {f : ℕ} (j : Fin (f + 1)) (z : SaddleCenterPhase f) :
    HasFDerivAt (fun w : SaddleCenterPhase f ↦ w.1.ofLp j)
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (f + 1)))
          (EuclideanSpace ℝ (Fin (f + 1))))) z :=
  ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).comp z hasFDerivAt_fst

private lemma hasFDerivAt_coord_snd {f : ℕ} (j : Fin (f + 1)) (z : SaddleCenterPhase f) :
    HasFDerivAt (fun w : SaddleCenterPhase f ↦ w.2.ofLp j)
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (f + 1)))
          (EuclideanSpace ℝ (Fin (f + 1))))) z :=
  ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).comp z hasFDerivAt_snd

/-- Fréchet derivative of `Dynamics.saddleAction`. -/
lemma hasFDerivAt_saddleAction {f : ℕ} (z : SaddleCenterPhase f) :
    HasFDerivAt (saddleAction (f := f))
      ((innerSL ℝ (WithLp.toLp 2 (Fin.cons (-z.1.ofLp 0) (fun _ : Fin f ↦ 0)))).coprod
        (innerSL ℝ (WithLp.toLp 2 (Fin.cons (z.2.ofLp 0) (fun _ : Fin f ↦ 0))))) z := by
  have hd := (((hasFDerivAt_coord_snd (0 : Fin (f + 1)) z).pow 2).fun_sub
    ((hasFDerivAt_coord_fst (0 : Fin (f + 1)) z).pow 2)).const_mul (1 / 2 : ℝ)
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp [EuclideanSpace.proj, PiLp.inner_apply, Fin.sum_univ_succ]; ring

/-- Global differentiability of `Dynamics.saddleAction`. -/
lemma differentiable_saddleAction {f : ℕ} : Differentiable ℝ (saddleAction (f := f)) :=
  fun z ↦ (hasFDerivAt_saddleAction z).differentiableAt

/-- Fréchet derivative of `fun w ↦ bathAction w k`. -/
lemma hasFDerivAt_bathAction {f : ℕ} (k : Fin f) (z : SaddleCenterPhase f) :
    HasFDerivAt (fun w : SaddleCenterPhase f ↦ bathAction w k)
      ((innerSL ℝ (WithLp.toLp 2 (Fin.cons 0
          (fun j : Fin f ↦ if j = k then z.1.ofLp j.succ else 0)))).coprod
        (innerSL ℝ (WithLp.toLp 2 (Fin.cons 0
          (fun j : Fin f ↦ if j = k then z.2.ofLp j.succ else 0))))) z := by
  have hd := (((hasFDerivAt_coord_fst k.succ z).pow 2).fun_add
    ((hasFDerivAt_coord_snd k.succ z).pow 2)).const_mul (1 / 2 : ℝ)
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp [EuclideanSpace.proj, PiLp.inner_apply, Fin.sum_univ_succ]; ring

/-- Global differentiability of `fun w ↦ bathAction w k`. -/
lemma differentiable_bathAction {f : ℕ} (k : Fin f) :
    Differentiable ℝ (fun w : SaddleCenterPhase f ↦ bathAction w k) :=
  fun z ↦ (hasFDerivAt_bathAction k z).differentiableAt

/-- Global differentiability of `Dynamics.bathActions`. -/
lemma differentiable_bathActions {f : ℕ} : Differentiable ℝ (bathActions (f := f)) :=
  fun z ↦ differentiableAt_pi.mpr fun k ↦ differentiable_bathAction k z

/-- Exact Hamiltonian vector field of `Dynamics.normalFormHamiltonian H_NF` on
`SaddleCenterPhase f` whenever $H_{\mathrm{NF}}$ is differentiable at $(I(z), J(z))$. -/
theorem stdSymplecticForm_hamiltonianVectorField_normalFormHamiltonian {f : ℕ}
    {H_NF : ℝ × (Fin f → ℝ) → ℝ} {z : SaddleCenterPhase f}
    (hH : DifferentiableAt ℝ H_NF (saddleAction z, bathActions z)) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin (f + 1)))).hamiltonianVectorField
      (normalFormHamiltonian H_NF) z =
      let α : ℝ := fderiv ℝ H_NF (saddleAction z, bathActions z) (1, 0)
      let β : Fin f → ℝ := fun k ↦ fderiv ℝ H_NF (saddleAction z, bathActions z) (0, Pi.single k 1)
      (WithLp.toLp 2 (Fin.cons (α * z.2.ofLp 0) (fun k ↦ β k * z.2.ofLp k.succ)),
        WithLp.toLp 2 (Fin.cons (α * z.1.ofLp 0) (fun k ↦ -(β k * z.1.ofLp k.succ)))) := by
  let α : ℝ := fderiv ℝ H_NF (saddleAction z, bathActions z) (1, 0)
  let β : Fin f → ℝ := fun k ↦ fderiv ℝ H_NF (saddleAction z, bathActions z) (0, Pi.single k 1)
  let a : EuclideanSpace ℝ (Fin (f + 1)) :=
    WithLp.toLp 2 (Fin.cons (-(α * z.1.ofLp 0)) (fun k ↦ β k * z.1.ofLp k.succ))
  let b : EuclideanSpace ℝ (Fin (f + 1)) :=
    WithLp.toLp 2 (Fin.cons (α * z.2.ofLp 0) (fun k ↦ β k * z.2.ofLp k.succ))
  have hcomp : HasFDerivAt (normalFormHamiltonian H_NF)
      ((fderiv ℝ H_NF (saddleAction z, bathActions z)).comp
        (fderiv ℝ (fun w : SaddleCenterPhase f ↦ (saddleAction w, bathActions w)) z)) z :=
    hH.hasFDerivAt.comp z
      ((differentiable_saddleAction z).prodMk (differentiable_bathActions z)).hasFDerivAt
  have hfd_pair : ∀ v : SaddleCenterPhase f,
      fderiv ℝ (fun w : SaddleCenterPhase f ↦ (saddleAction w, bathActions w)) z v =
        (z.2.ofLp 0 * v.2.ofLp 0 - z.1.ofLp 0 * v.1.ofLp 0, fun k : Fin f ↦
          z.1.ofLp k.succ * v.1.ofLp k.succ + z.2.ofLp k.succ * v.2.ofLp k.succ) := fun v ↦ by
    have h1 : fderiv ℝ (saddleAction (f := f)) z v =
        z.2.ofLp 0 * v.2.ofLp 0 - z.1.ofLp 0 * v.1.ofLp 0 := by
      rw [(hasFDerivAt_saddleAction z).fderiv]; simp [PiLp.inner_apply, Fin.sum_univ_succ]; ring
    have h2 : fderiv ℝ (bathActions (f := f)) z v = fun k : Fin f ↦
        z.1.ofLp k.succ * v.1.ofLp k.succ + z.2.ofLp k.succ * v.2.ofLp k.succ := by
      ext k
      have hcomp_k : HasFDerivAt (fun w : SaddleCenterPhase f ↦ bathAction w k)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin f ↦ ℝ) k).comp
            (fderiv ℝ (bathActions (f := f)) z)) z :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin f ↦ ℝ) k).hasFDerivAt).comp z
          (differentiable_bathActions z).hasFDerivAt
      have hproj := congrArg (fun L ↦ L v) hcomp_k.fderiv
      dsimp at hproj; rw [← hproj, (hasFDerivAt_bathAction k z).fderiv]
      simp [PiLp.inner_apply, Fin.sum_univ_succ]; ring
    rw [((differentiable_saddleAction z).hasFDerivAt.prodMk
      (differentiable_bathActions z).hasFDerivAt).fderiv]
    exact Prod.ext h1 h2
  have hL_split : ∀ (u : ℝ) (w : Fin f → ℝ),
      fderiv ℝ H_NF (saddleAction z, bathActions z) (u, w) = u * α + ∑ k : Fin f, w k * β k := by
    intro u w
    have hvec : (u, w) = u • (1, (0 : Fin f → ℝ)) +
        ∑ k : Fin f, w k • ((0 : ℝ), Pi.single k 1) := by
      ext k; · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hvec]
    rw [map_add, map_smul, map_sum, smul_eq_mul]
    exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul])
  have hH_fderiv : HasFDerivAt (normalFormHamiltonian H_NF)
      ((innerSL ℝ a).coprod (innerSL ℝ b)) z := by
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, hfd_pair (dq, dp), hL_split,
      ContinuousLinearMap.coprod_apply, innerSL_apply_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ, a, b, Fin.cons_zero, Fin.cons_succ]
    simp_rw [add_mul]; rw [Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun k _ ↦ show z.1.ofLp k.succ * dq.ofLp k.succ * β k =
        dq.ofLp k.succ * (β k * z.1.ofLp k.succ) by ring),
      Finset.sum_congr rfl (fun k _ ↦ show z.2.ofLp k.succ * dp.ofLp k.succ * β k =
        dp.ofLp k.succ * (β k * z.2.ofLp k.succ) by ring)]
    ring
  have hneg : -a =
      WithLp.toLp 2 (Fin.cons (α * z.1.ofLp 0) (fun k ↦ -(β k * z.1.ofLp k.succ))) := by
    ext j; refine Fin.cases ?_ ?_ j <;> simp [a]
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField hH_fderiv, hneg]

/-- Poisson-bracket involution: `Dynamics.saddleAction` is a first integral of
`Dynamics.normalFormHamiltonian H_NF`. -/
theorem isFirstIntegral_saddleAction_normalFormHamiltonian {f : ℕ}
    {H_NF : ℝ × (Fin f → ℝ) → ℝ} {z : SaddleCenterPhase f}
    (hH : DifferentiableAt ℝ H_NF (saddleAction z, bathActions z)) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin (f + 1)))).poissonBracket
      saddleAction (normalFormHamiltonian H_NF) z = 0 := by
  let ω₀ := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin (f + 1)))
  rw [ω₀.poissonBracket_eq_fderiv,
    stdSymplecticForm_hamiltonianVectorField_normalFormHamiltonian hH,
    (hasFDerivAt_saddleAction z).fderiv]
  simp [PiLp.inner_apply, Fin.sum_univ_succ]; ring

/-- Poisson-bracket involution: each bath action `fun w ↦ bathAction w k` is a first integral of
`Dynamics.normalFormHamiltonian H_NF`. -/
theorem isFirstIntegral_bathAction_normalFormHamiltonian {f : ℕ}
    {H_NF : ℝ × (Fin f → ℝ) → ℝ} (k₀ : Fin f) {z : SaddleCenterPhase f}
    (hH : DifferentiableAt ℝ H_NF (saddleAction z, bathActions z)) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin (f + 1)))).poissonBracket
      (fun w ↦ bathAction w k₀) (normalFormHamiltonian H_NF) z = 0 := by
  let ω₀ := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin (f + 1)))
  rw [ω₀.poissonBracket_eq_fderiv,
    stdSymplecticForm_hamiltonianVectorField_normalFormHamiltonian hH,
    (hasFDerivAt_bathAction k₀ z).fderiv]
  simp [PiLp.inner_apply, Fin.sum_univ_succ]; ring

private lemma const_of_poissonBracket_zero {f : ℕ}
    {H_NF : ℝ × (Fin f → ℝ) → ℝ} {γ : ℝ → SaddleCenterPhase f} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin (f + 1)))).hamiltonianVectorField
        (normalFormHamiltonian H_NF) (γ t)) s t)
    (F : SaddleCenterPhase f → ℝ) (hF_diff : Differentiable ℝ F)
    (hpb : ∀ t ∈ s,
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin (f + 1)))).poissonBracket
        F (normalFormHamiltonian H_NF) (γ t) = 0)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) : F (γ t) = F (γ t₀) := by
  let ω₀ := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin (f + 1)))
  have hd : ∀ u ∈ s, HasDerivWithinAt (fun r ↦ F (γ r)) 0 s u := fun u hu ↦
    ((hF_diff (γ u)).hasFDerivAt.comp_hasDerivWithinAt u (hγ u hu)).congr_deriv
      (by rw [← ω₀.poissonBracket_eq_fderiv]; exact hpb u hu)
  simpa [sub_eq_zero] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r ↦ F (γ r)) (f' := fun _ ↦ (0 : ℝ)) (C := 0) hd (fun _ _ ↦ by simp)
    (isPreconnected_iff_ordConnected.1 hs).convex ht₀ ht

/-- Conservation of `Dynamics.saddleAction` along any integral curve of
`Dynamics.normalFormHamiltonian H_NF` on a preconnected time set $s \subseteq \mathbb{R}$. -/
theorem saddleAction_eq_of_hasDerivWithinAt_normalFormHamiltonian {f : ℕ}
    {H_NF : ℝ × (Fin f → ℝ) → ℝ} {γ : ℝ → SaddleCenterPhase f} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin (f + 1)))).hamiltonianVectorField
        (normalFormHamiltonian H_NF) (γ t)) s t)
    (hH : ∀ t ∈ s, DifferentiableAt ℝ H_NF (saddleAction (γ t), bathActions (γ t)))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    saddleAction (γ t) = saddleAction (γ t₀) :=
  const_of_poissonBracket_zero hs hγ saddleAction differentiable_saddleAction
    (fun u hu ↦ isFirstIntegral_saddleAction_normalFormHamiltonian (hH u hu)) ht₀ ht

/-- Conservation of `Dynamics.bathAction` along any integral curve of
`Dynamics.normalFormHamiltonian H_NF` on a preconnected time set $s \subseteq \mathbb{R}$. -/
theorem bathAction_eq_of_hasDerivWithinAt_normalFormHamiltonian {f : ℕ}
    {H_NF : ℝ × (Fin f → ℝ) → ℝ} {γ : ℝ → SaddleCenterPhase f} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin (f + 1)))).hamiltonianVectorField
        (normalFormHamiltonian H_NF) (γ t)) s t)
    (hH : ∀ t ∈ s, DifferentiableAt ℝ H_NF (saddleAction (γ t), bathActions (γ t)))
    (k : Fin f) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    bathAction (γ t) k = bathAction (γ t₀) k :=
  const_of_poissonBracket_zero hs hγ (fun w ↦ bathAction w k) (differentiable_bathAction k)
    (fun u hu ↦ isFirstIntegral_bathAction_normalFormHamiltonian k (hH u hu)) ht₀ ht

/-- Global conservation of `Dynamics.saddleAction` along a global integral curve. -/
theorem saddleAction_eq_of_hasDerivAt_normalFormHamiltonian {f : ℕ}
    {H_NF : ℝ × (Fin f → ℝ) → ℝ} {γ : ℝ → SaddleCenterPhase f}
    (hγ : ∀ t : ℝ, HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin (f + 1)))).hamiltonianVectorField
        (normalFormHamiltonian H_NF) (γ t)) t)
    (hH : ∀ t : ℝ, DifferentiableAt ℝ H_NF (saddleAction (γ t), bathActions (γ t)))
    (t₀ t : ℝ) : saddleAction (γ t) = saddleAction (γ t₀) :=
  saddleAction_eq_of_hasDerivWithinAt_normalFormHamiltonian isPreconnected_univ
    (fun u _ ↦ (hγ u).hasDerivWithinAt) (fun u _ ↦ hH u) (mem_univ t₀) (mem_univ t)

/-- Global conservation of `Dynamics.bathAction` along a global integral curve. -/
theorem bathAction_eq_of_hasDerivAt_normalFormHamiltonian {f : ℕ}
    {H_NF : ℝ × (Fin f → ℝ) → ℝ} {γ : ℝ → SaddleCenterPhase f}
    (hγ : ∀ t : ℝ, HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin (f + 1)))).hamiltonianVectorField
        (normalFormHamiltonian H_NF) (γ t)) t)
    (hH : ∀ t : ℝ, DifferentiableAt ℝ H_NF (saddleAction (γ t), bathActions (γ t)))
    (k : Fin f) (t₀ t : ℝ) : bathAction (γ t) k = bathAction (γ t₀) k :=
  bathAction_eq_of_hasDerivWithinAt_normalFormHamiltonian isPreconnected_univ
    (fun u _ ↦ (hγ u).hasDerivWithinAt) (fun u _ ↦ hH u) k (mem_univ t₀) (mem_univ t)

end NonResonantAndNormalForm

/-! ### NHIM, stable/unstable manifolds, and block-diagonal monodromy -/

section NHIMAndMonodromy

/-- Normally hyperbolic invariant manifold $\mathcal{M}_0 = \{(q, p) \mid q_0 = 0,\, p_0 = 0\}$.
-/
def nhimSubmanifold (f : ℕ) : Set (SaddleCenterPhase f) :=
  {z | z.1.ofLp 0 = 0 ∧ z.2.ofLp 0 = 0}

@[simp, grind =] lemma mem_nhimSubmanifold_iff {f : ℕ} {z : SaddleCenterPhase f} :
    z ∈ nhimSubmanifold f ↔ z.1.ofLp 0 = 0 ∧ z.2.ofLp 0 = 0 := Iff.rfl

/-- Normal-form stable manifold $W^s = \{(q, p) \mid p_0 = -q_0\}$. -/
def localStableManifold (f : ℕ) : Set (SaddleCenterPhase f) := {z | z.2.ofLp 0 = -z.1.ofLp 0}

@[simp, grind =] lemma mem_localStableManifold_iff {f : ℕ} {z : SaddleCenterPhase f} :
    z ∈ localStableManifold f ↔ z.2.ofLp 0 = -z.1.ofLp 0 := Iff.rfl

/-- Normal-form unstable manifold $W^u = \{(q, p) \mid p_0 = q_0\}$. -/
def localUnstableManifold (f : ℕ) : Set (SaddleCenterPhase f) := {z | z.2.ofLp 0 = z.1.ofLp 0}

@[simp, grind =] lemma mem_localUnstableManifold_iff {f : ℕ} {z : SaddleCenterPhase f} :
    z ∈ localUnstableManifold f ↔ z.2.ofLp 0 = z.1.ofLp 0 := Iff.rfl

/-- Transverse intersection: `localStableManifold f ∩ localUnstableManifold f = nhimSubmanifold f`.
-/
@[simp, grind =]
theorem localStableManifold_inter_localUnstableManifold (f : ℕ) :
    localStableManifold f ∩ localUnstableManifold f = nhimSubmanifold f := by
  ext z; simp only [mem_inter_iff, mem_localStableManifold_iff, mem_localUnstableManifold_iff,
    mem_nhimSubmanifold_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hq, hp⟩ ↦ ⟨by simp [hq, hp], by simp [hq, hp]⟩⟩

/-- On `Dynamics.nhimSubmanifold`, the hyperbolic saddle action vanishes ($I = 0$). -/
lemma saddleAction_eq_zero_of_mem_nhimSubmanifold {f : ℕ} {z : SaddleCenterPhase f}
    (hz : z ∈ nhimSubmanifold f) : saddleAction z = 0 := by
  rw [saddleAction_def, hz.1, hz.2]; ring

private lemma exp_gronwall_zero {s : Set ℝ} (hs : IsPreconnected s) {t₀ t c : ℝ}
    (ht₀ : t₀ ∈ s) (ht : t ∈ s) {y : ℝ → ℝ} (hy₀ : y t₀ = 0)
    (hyd : ∀ u ∈ s, HasDerivWithinAt y (c * y u) s u) : y t = 0 := by
  let g : ℝ → ℝ := fun r ↦ Real.exp (-c * r) * y r
  have hgd : ∀ u ∈ s, HasDerivWithinAt g 0 s u := fun u hu ↦
    ((hasDerivAt_exp_mul (-c) u).hasDerivWithinAt.fun_mul (hyd u hu)).congr_deriv (by ring)
  have hg_eq : g t = g t₀ := by
    simpa [sub_eq_zero] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
      (f' := fun _ ↦ (0 : ℝ)) (C := 0) hgd (fun _ _ ↦ by simp)
      (isPreconnected_iff_ordConnected.1 hs).convex ht₀ ht
  rw [show g t₀ = 0 by simp [g, hy₀]] at hg_eq
  exact (mul_eq_zero.mp hg_eq).resolve_left (Real.exp_ne_zero _)

/-- Invariance of `Dynamics.nhimSubmanifold` along any integral curve of
`Dynamics.normalFormHamiltonian H_NF` on a preconnected time set $s \subseteq \mathbb{R}$. -/
theorem mem_nhimSubmanifold_of_hasDerivWithinAt_normalFormHamiltonian {f : ℕ}
    {H_NF : ℝ × (Fin f → ℝ) → ℝ} {γ : ℝ → SaddleCenterPhase f} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin (f + 1)))).hamiltonianVectorField
        (normalFormHamiltonian H_NF) (γ t)) s t)
    (hH : ∀ t ∈ s, DifferentiableAt ℝ H_NF (saddleAction (γ t), bathActions (γ t)))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) (hz₀ : γ t₀ ∈ nhimSubmanifold f) :
    γ t ∈ nhimSubmanifold f := by
  let α₀ : ℝ := fderiv ℝ H_NF (saddleAction (γ t₀), bathActions (γ t₀)) (1, 0)
  have hact_eq : ∀ u ∈ s, (saddleAction (γ u), bathActions (γ u)) =
      (saddleAction (γ t₀), bathActions (γ t₀)) := fun u hu ↦ by
    refine Prod.ext (saddleAction_eq_of_hasDerivWithinAt_normalFormHamiltonian hs hγ hH ht₀ hu) ?_
    ext k; exact bathAction_eq_of_hasDerivWithinAt_normalFormHamiltonian hs hγ hH k ht₀ hu
  have hq_deriv : ∀ u ∈ s, HasDerivWithinAt (fun r ↦ (γ r).1.ofLp 0)
      (α₀ * (γ u).2.ofLp 0) s u := fun u hu ↦ by
    have hcomp := (hasFDerivAt_coord_fst (0 : Fin (f + 1)) (γ u)).comp_hasDerivWithinAt u (hγ u hu)
    rw [stdSymplecticForm_hamiltonianVectorField_normalFormHamiltonian (hH u hu),
      hact_eq u hu] at hcomp
    exact hcomp.congr_deriv (by simp [α₀, EuclideanSpace.proj])
  have hp_deriv : ∀ u ∈ s, HasDerivWithinAt (fun r ↦ (γ r).2.ofLp 0)
      (α₀ * (γ u).1.ofLp 0) s u := fun u hu ↦ by
    have hcomp := (hasFDerivAt_coord_snd (0 : Fin (f + 1)) (γ u)).comp_hasDerivWithinAt u (hγ u hu)
    rw [stdSymplecticForm_hamiltonianVectorField_normalFormHamiltonian (hH u hu),
      hact_eq u hu] at hcomp
    exact hcomp.congr_deriv (by simp [α₀, EuclideanSpace.proj])
  have hplus := exp_gronwall_zero hs ht₀ ht (c := α₀)
    (y := fun r ↦ (γ r).2.ofLp 0 + (γ r).1.ofLp 0) (by simp [hz₀.1, hz₀.2])
    (fun u hu ↦ ((hp_deriv u hu).fun_add (hq_deriv u hu)).congr_deriv (by ring))
  have hminus := exp_gronwall_zero hs ht₀ ht (c := -α₀)
    (y := fun r ↦ (γ r).2.ofLp 0 - (γ r).1.ofLp 0) (by simp [hz₀.1, hz₀.2])
    (fun u hu ↦ ((hp_deriv u hu).fun_sub (hq_deriv u hu)).congr_deriv (by ring))
  exact ⟨by linarith, by linarith⟩

/-- Global invariance of `Dynamics.nhimSubmanifold` along a global integral curve. -/
theorem mem_nhimSubmanifold_of_hasDerivAt_normalFormHamiltonian {f : ℕ}
    {H_NF : ℝ × (Fin f → ℝ) → ℝ} {γ : ℝ → SaddleCenterPhase f}
    (hγ : ∀ t : ℝ, HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin (f + 1)))).hamiltonianVectorField
        (normalFormHamiltonian H_NF) (γ t)) t)
    (hH : ∀ t : ℝ, DifferentiableAt ℝ H_NF (saddleAction (γ t), bathActions (γ t)))
    {t₀ : ℝ} (hz₀ : γ t₀ ∈ nhimSubmanifold f) (t : ℝ) : γ t ∈ nhimSubmanifold f :=
  mem_nhimSubmanifold_of_hasDerivWithinAt_normalFormHamiltonian isPreconnected_univ
    (fun u _ ↦ (hγ u).hasDerivWithinAt) (fun u _ ↦ hH u) (mem_univ t₀) (mem_univ t) hz₀

/-- Action-angle normal form vector field on $(q_0, p_0, \theta, J) \in
(\mathrm{Fin}\,2 \oplus (\mathrm{Fin}\,f \oplus \mathrm{Fin}\,f) \to \mathbb{R})$. -/
noncomputable def actionAngleNFVectorField {f : ℕ} (H_NF : ℝ × (Fin f → ℝ) → ℝ)
    (x : Fin 2 ⊕ (Fin f ⊕ Fin f) → ℝ) : Fin 2 ⊕ (Fin f ⊕ Fin f) → ℝ :=
  let act : ℝ × (Fin f → ℝ) :=
    ((1 / 2 : ℝ) * (x (Sum.inl 1) ^ 2 - x (Sum.inl 0) ^ 2),
      fun k : Fin f ↦ x (Sum.inr (Sum.inr k)))
  fun i ↦
    match i with
    | Sum.inl 0 => fderiv ℝ H_NF act (1, 0) * x (Sum.inl 1)
    | Sum.inl 1 => fderiv ℝ H_NF act (1, 0) * x (Sum.inl 0)
    | Sum.inr (Sum.inl k) => fderiv ℝ H_NF act (0, Pi.single k 1)
    | Sum.inr (Sum.inr _) => 0

/-- Frequency Jacobian matrix $D_J \Omega(J) \in \mathbb{R}^{f \times f}$ on the NHIM. -/
noncomputable def bathFreqJac {f : ℕ} (H_NF : ℝ × (Fin f → ℝ) → ℝ) (J : Fin f → ℝ) :
    Matrix (Fin f) (Fin f) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin f)) (Pi.basisFun ℝ (Fin f))
    (fderiv ℝ (nonlinearBathFreq H_NF) J).toLinearMap

/-- Definitional expansion of `Dynamics.bathFreqJac`. -/
lemma bathFreqJac_def {f : ℕ} (H_NF : ℝ × (Fin f → ℝ) → ℝ) (J : Fin f → ℝ) :
    bathFreqJac H_NF J =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin f)) (Pi.basisFun ℝ (Fin f))
        (fderiv ℝ (nonlinearBathFreq H_NF) J).toLinearMap := rfl

/-- Infinitesimal bath shear generator $\begin{pmatrix} 0 & D\Omega \\ 0 & 0 \end{pmatrix}$. -/
def bathShearGenMat {f : ℕ} (DΩ : Matrix (Fin f) (Fin f) ℝ) :
    Matrix (Fin f ⊕ Fin f) (Fin f ⊕ Fin f) ℝ := Matrix.fromBlocks 0 DΩ 0 0

/-- Definitional expansion of `Dynamics.bathShearGenMat`. -/
lemma bathShearGenMat_def {f : ℕ} (DΩ : Matrix (Fin f) (Fin f) ℝ) :
    bathShearGenMat DΩ = Matrix.fromBlocks 0 DΩ 0 0 := rfl

/-- Time-$t$ bath shear monodromy matrix
$\begin{pmatrix} I_f & t\,D\Omega \\ 0 & I_f \end{pmatrix}$. -/
def bathShearMonodromy {f : ℕ} (t : ℝ) (DΩ : Matrix (Fin f) (Fin f) ℝ) :
    Matrix (Fin f ⊕ Fin f) (Fin f ⊕ Fin f) ℝ := Matrix.fromBlocks 1 (t • DΩ) 0 1

/-- Definitional expansion of `Dynamics.bathShearMonodromy`. -/
lemma bathShearMonodromy_def {f : ℕ} (t : ℝ) (DΩ : Matrix (Fin f) (Fin f) ℝ) :
    bathShearMonodromy t DΩ = Matrix.fromBlocks 1 (t • DΩ) 0 1 := rfl

/-- Block-diagonal linearized normal-form Jacobian matrix on the NHIM. -/
def nhimJacobianMat {f : ℕ} (lam : ℝ) (DΩ : Matrix (Fin f) (Fin f) ℝ) :
    Matrix (Fin 2 ⊕ (Fin f ⊕ Fin f)) (Fin 2 ⊕ (Fin f ⊕ Fin f)) ℝ :=
  Matrix.fromBlocks (scaledSaddleGenMat lam) 0 0 (bathShearGenMat DΩ)

/-- Definitional expansion of `Dynamics.nhimJacobianMat`. -/
lemma nhimJacobianMat_def {f : ℕ} (lam : ℝ) (DΩ : Matrix (Fin f) (Fin f) ℝ) :
    nhimJacobianMat lam DΩ =
      Matrix.fromBlocks (scaledSaddleGenMat lam) 0 0 (bathShearGenMat DΩ) := rfl

/-- Block-diagonal NHIM monodromy matrix. -/
noncomputable def nhimMonodromyMat {f : ℕ} (lam t : ℝ) (DΩ : Matrix (Fin f) (Fin f) ℝ) :
    Matrix (Fin 2 ⊕ (Fin f ⊕ Fin f)) (Fin 2 ⊕ (Fin f ⊕ Fin f)) ℝ :=
  Matrix.fromBlocks (symmetricHyperbolicMonodromy (lam * t)) 0 0 (bathShearMonodromy t DΩ)

/-- Definitional expansion of `Dynamics.nhimMonodromyMat`. -/
lemma nhimMonodromyMat_def {f : ℕ} (lam t : ℝ) (DΩ : Matrix (Fin f) (Fin f) ℝ) :
    nhimMonodromyMat lam t DΩ =
      Matrix.fromBlocks (symmetricHyperbolicMonodromy (lam * t)) 0 0 (bathShearMonodromy t DΩ) :=
  rfl

/-- Exact Fréchet derivative matrix of `Dynamics.actionAngleNFVectorField H_NF` on the NHIM
($q_0 = 0, p_0 = 0$). -/
theorem fderiv_actionAngleNFVectorField_nhim {f : ℕ}
    {H_NF : ℝ × (Fin f → ℝ) → ℝ} {x : Fin 2 ⊕ (Fin f ⊕ Fin f) → ℝ}
    (hx0 : x (Sum.inl 0) = 0) (hx1 : x (Sum.inl 1) = 0)
    (hH : ContDiffAt ℝ 2 H_NF (0, fun k ↦ x (Sum.inr (Sum.inr k)))) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2 ⊕ (Fin f ⊕ Fin f)))
      (Pi.basisFun ℝ (Fin 2 ⊕ (Fin f ⊕ Fin f)))
      (fderiv ℝ (actionAngleNFVectorField H_NF) x).toLinearMap =
    nhimJacobianMat (nonlinearLyapunov H_NF (fun k ↦ x (Sum.inr (Sum.inr k))))
      (bathFreqJac H_NF (fun k ↦ x (Sum.inr (Sum.inr k)))) := by
  let projX : ∀ i : Fin 2 ⊕ (Fin f ⊕ Fin f), (Fin 2 ⊕ (Fin f ⊕ Fin f) → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i
  let projF : ∀ k : Fin f, (Fin f → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k
  let J₀ : Fin f → ℝ := fun k ↦ x (Sum.inr (Sum.inr k))
  let act : (Fin 2 ⊕ (Fin f ⊕ Fin f) → ℝ) → ℝ × (Fin f → ℝ) := fun y ↦
    ((1 / 2 : ℝ) * (y (Sum.inl 1) ^ 2 - y (Sum.inl 0) ^ 2),
      fun k : Fin f ↦ y (Sum.inr (Sum.inr k)))
  have hact_x : act x = (0, J₀) := Prod.ext (by simp [act, hx0, hx1]) rfl
  let dJ : (Fin 2 ⊕ (Fin f ⊕ Fin f) → ℝ) →L[ℝ] (Fin f → ℝ) :=
    ContinuousLinearMap.pi fun k : Fin f ↦ projX (Sum.inr (Sum.inr k))
  let dact : (Fin 2 ⊕ (Fin f ⊕ Fin f) → ℝ) →L[ℝ] ℝ × (Fin f → ℝ) :=
    (ContinuousLinearMap.inr ℝ ℝ (Fin f → ℝ)).comp dJ
  have hp0 := (projX (Sum.inl 0)).hasFDerivAt (x := x)
  have hp1 := (projX (Sum.inl 1)).hasFDerivAt (x := x)
  have hact_fderiv : HasFDerivAt act dact x := by
    have hI : HasFDerivAt (fun y : Fin 2 ⊕ (Fin f ⊕ Fin f) → ℝ ↦
        (1 / 2 : ℝ) * (y (Sum.inl 1) ^ 2 - y (Sum.inl 0) ^ 2)) 0 x :=
      (((hp1.pow 2).sub (hp0.pow 2)).const_mul (1 / 2 : ℝ)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [projX, hx0, hx1])
    have hJ : HasFDerivAt (fun y : Fin 2 ⊕ (Fin f ⊕ Fin f) → ℝ ↦
        fun k : Fin f ↦ y (Sum.inr (Sum.inr k))) dJ x :=
      hasFDerivAt_pi.mpr fun k ↦ (projX (Sum.inr (Sum.inr k))).hasFDerivAt
    exact (hI.prodMk hJ).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hfd_H : DifferentiableAt ℝ (fderiv ℝ H_NF) (0, J₀) :=
    (hH.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hα_diff : DifferentiableAt ℝ
      (fun y : Fin 2 ⊕ (Fin f ⊕ Fin f) → ℝ ↦ fderiv ℝ H_NF (act y) (1, 0)) x :=
    (by rw [hact_x]; exact hfd_H.clm_apply (differentiableAt_const (c := (1, 0))
      (x := (0, J₀))) : DifferentiableAt ℝ (fun p ↦ fderiv ℝ H_NF p (1, 0)) (act x)).comp
      x hact_fderiv.differentiableAt
  let lam := nonlinearLyapunov H_NF J₀
  have hfreq_diff : DifferentiableAt ℝ (nonlinearBathFreq H_NF) J₀ :=
    differentiableAt_pi.mpr fun k ↦
      (hfd_H.clm_apply (differentiableAt_const (c := (0, Pi.single k 1)) (x := (0, J₀)))).comp
        J₀ ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id)
  let L : (Fin 2 ⊕ (Fin f ⊕ Fin f) → ℝ) →L[ℝ] (Fin 2 ⊕ (Fin f ⊕ Fin f) → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ match i with
      | Sum.inl 0 => lam • projX (Sum.inl 1)
      | Sum.inl 1 => lam • projX (Sum.inl 0)
      | Sum.inr (Sum.inl k) => (projF k).comp ((fderiv ℝ (nonlinearBathFreq H_NF) J₀).comp dJ)
      | Sum.inr (Sum.inr _) => 0
  have hVF_fderiv : HasFDerivAt (actionAngleNFVectorField H_NF) L x := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    rcases i with i2 | (k | k)
    · rcases fin_two_eq_zero_or_one i2 with rfl | rfl
      · exact (hα_diff.hasFDerivAt.fun_mul hp1).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ by simp [lam, nonlinearLyapunov_def, projX, hact_x, hx1])
      · exact (hα_diff.hasFDerivAt.fun_mul hp0).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ by simp [lam, nonlinearLyapunov_def, projX, hact_x, hx0])
    · let ek : ℝ × (Fin f → ℝ) := (0, Pi.single k 1)
      have hg_at : DifferentiableAt ℝ (fun p : ℝ × (Fin f → ℝ) ↦ fderiv ℝ H_NF p ek) (0, J₀) :=
        hfd_H.clm_apply (differentiableAt_const (c := ek) (x := (0, J₀)))
      have hg : HasFDerivAt (fun p : ℝ × (Fin f → ℝ) ↦ fderiv ℝ H_NF p ek)
          (fderiv ℝ (fun p : ℝ × (Fin f → ℝ) ↦ fderiv ℝ H_NF p ek) (0, J₀)) (act x) := by
        rw [hact_x]; exact hg_at.hasFDerivAt
      refine (hg.comp x hact_fderiv).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      have hfd_eq := ((projF k).hasFDerivAt.comp J₀ hfreq_diff.hasFDerivAt).unique
        (hg_at.hasFDerivAt.comp J₀ ((hasFDerivAt_const (0 : ℝ) J₀).prodMk (hasFDerivAt_id J₀)))
      have hdact_v : dact v = (0, dJ v) := rfl
      simp only [ContinuousLinearMap.comp_apply, hdact_v]
      exact (congrArg (fun M : (Fin f → ℝ) →L[ℝ] ℝ ↦ M (dJ v)) hfd_eq).symm
    · exact hasFDerivAt_const (0 : ℝ) x
  rw [hVF_fderiv.fderiv]; ext i j
  simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, ContinuousLinearMap.coe_coe,
    Pi.basisFun_repr]
  rcases i with i2 | (k | k) <;> rcases j with j2 | (l | l)
  · rcases fin_two_eq_zero_or_one i2 with rfl | rfl <;>
      rcases fin_two_eq_zero_or_one j2 with rfl | rfl <;>
      simp [L, lam, J₀, nhimJacobianMat, scaledSaddleGenMat_apply, projX]
  · rcases fin_two_eq_zero_or_one i2 with rfl | rfl <;> simp [L, nhimJacobianMat, projX]
  · rcases fin_two_eq_zero_or_one i2 with rfl | rfl <;> simp [L, nhimJacobianMat, projX]
  · have hdJ0 : dJ (Pi.single (Sum.inl j2) (1 : ℝ)) = 0 := by ext m; simp [dJ, projX]
    simp [L, nhimJacobianMat, hdJ0, projF]
  · have hdJ0 : dJ (Pi.single (Sum.inr (Sum.inl l)) (1 : ℝ)) = 0 := by ext m; simp [dJ, projX]
    simp [L, nhimJacobianMat, bathShearGenMat, hdJ0, projF]
  · have hdJ : dJ (Pi.single (Sum.inr (Sum.inr l)) (1 : ℝ)) = Pi.single l (1 : ℝ) := by
      ext m; by_cases hm : m = l <;> simp [dJ, projX, hm]
    simp [L, J₀, nhimJacobianMat, bathShearGenMat, bathFreqJac, hdJ, projF]
  · rcases fin_two_eq_zero_or_one j2 with rfl | rfl <;> simp [L, nhimJacobianMat]
  · simp [L, nhimJacobianMat, bathShearGenMat]
  · simp [L, nhimJacobianMat, bathShearGenMat]

/-- Exponential of `t • bathShearGenMat DΩ` equals `bathShearMonodromy t DΩ`. -/
theorem exp_smul_bathShearGenMat {f : ℕ} (t : ℝ) (DΩ : Matrix (Fin f) (Fin f) ℝ) :
    NormedSpace.exp (t • bathShearGenMat DΩ) = bathShearMonodromy t DΩ := by
  have hf0 : bathShearMonodromy 0 DΩ = 1 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [bathShearMonodromy, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
  refine exp_smul_eq_of_hasDerivAt (bathShearGenMat DΩ)
    (fun s ↦ bathShearMonodromy s DΩ) hf0 (fun s i j ↦ ?_) t
  rcases i with i | i <;> rcases j with j | j
  · rw [show (bathShearGenMat DΩ * bathShearMonodromy s DΩ) (Sum.inl i) (Sum.inl j) = 0 by
      simp [bathShearGenMat, bathShearMonodromy, Matrix.fromBlocks_multiply]]
    exact hasDerivAt_const s _
  · rw [show (bathShearGenMat DΩ * bathShearMonodromy s DΩ) (Sum.inl i) (Sum.inr j) = DΩ i j by
      simp [bathShearGenMat, bathShearMonodromy, Matrix.fromBlocks_multiply]]
    simpa [bathShearMonodromy] using (hasDerivAt_id s).mul_const (DΩ i j)
  · rw [show (bathShearGenMat DΩ * bathShearMonodromy s DΩ) (Sum.inr i) (Sum.inl j) = 0 by
      simp [bathShearGenMat, bathShearMonodromy, Matrix.fromBlocks_multiply]]
    exact hasDerivAt_const s (0 : ℝ)
  · rw [show (bathShearGenMat DΩ * bathShearMonodromy s DΩ) (Sum.inr i) (Sum.inr j) = 0 by
      simp [bathShearGenMat, bathShearMonodromy, Matrix.fromBlocks_multiply]]
    exact hasDerivAt_const s _

/-- Block-diagonal matrix exponential of `t • nhimJacobianMat lam DΩ`:
$\exp(t\,J_{\mathrm{NHIM}}) = \mathrm{diag}(M_{\mathrm{hyp}}(\lambda t),\,
M_{\mathrm{bath}}(t, D\Omega))$. -/
theorem exp_smul_nhimJacobianMat {f : ℕ} (lam t : ℝ) (DΩ : Matrix (Fin f) (Fin f) ℝ) :
    NormedSpace.exp (t • nhimJacobianMat lam DΩ) =
      Matrix.fromBlocks (symmetricHyperbolicMonodromy (lam * t)) 0 0
        (bathShearMonodromy t DΩ) := by
  rw [nhimJacobianMat, exp_smul_fromBlocks_diag, exp_smul_scaledSaddleGenMat,
    exp_smul_bathShearGenMat]

/-- Characteristic polynomial of `Dynamics.bathShearMonodromy t DΩ`:
$\det(M_{\mathrm{bath}}(t, D\Omega) - \mu I_{2f}) = (1 - \mu)^{2f}$. -/
theorem det_bathShearMonodromy_sub_smul_one {f : ℕ} (t μ : ℝ)
    (DΩ : Matrix (Fin f) (Fin f) ℝ) :
    (bathShearMonodromy t DΩ - μ • (1 : Matrix (Fin f ⊕ Fin f) (Fin f ⊕ Fin f) ℝ)).det =
      (1 - μ) ^ (2 * f) := by
  have hsub : bathShearMonodromy t DΩ - μ • (1 : Matrix (Fin f ⊕ Fin f) (Fin f ⊕ Fin f) ℝ) =
      Matrix.fromBlocks ((1 - μ) • (1 : Matrix (Fin f) (Fin f) ℝ)) (t • DΩ) 0
        ((1 - μ) • (1 : Matrix (Fin f) (Fin f) ℝ)) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, bathShearMonodromy,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply, sub_smul]
  rw [hsub, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one, Fintype.card_fin,
    mul_one, ← pow_add, two_mul]

/-- For $f > 0$, $\det(M_{\mathrm{bath}}(t, D\Omega) - I_{2f}) = 0$. -/
theorem det_bathShearMonodromy_sub_one {f : ℕ} (hf : 0 < f) (t : ℝ)
    (DΩ : Matrix (Fin f) (Fin f) ℝ) :
    (bathShearMonodromy t DΩ - (1 : Matrix (Fin f ⊕ Fin f) (Fin f ⊕ Fin f) ℝ)).det = 0 := by
  have h := det_bathShearMonodromy_sub_smul_one t 1 DΩ
  rw [one_smul, sub_self, zero_pow (by omega)] at h; exact h

/-- Characteristic polynomial of the full block-diagonal NHIM monodromy matrix:
$\det(M_{\mathrm{NHIM}}(\lambda, t, D\Omega) - \mu I_{2f+2}) =
(\mu^2 - 2\mu \cosh(\lambda t) + 1)(1 - \mu)^{2f}$. -/
theorem det_nhimMonodromyMat_sub_smul_one {f : ℕ} (lam t μ : ℝ)
    (DΩ : Matrix (Fin f) (Fin f) ℝ) :
    (nhimMonodromyMat lam t DΩ -
        μ • (1 : Matrix (Fin 2 ⊕ (Fin f ⊕ Fin f)) (Fin 2 ⊕ (Fin f ⊕ Fin f)) ℝ)).det =
      (μ ^ 2 - 2 * μ * Real.cosh (lam * t) + 1) * (1 - μ) ^ (2 * f) := by
  have hsub : nhimMonodromyMat lam t DΩ -
      μ • (1 : Matrix (Fin 2 ⊕ (Fin f ⊕ Fin f)) (Fin 2 ⊕ (Fin f ⊕ Fin f)) ℝ) =
      Matrix.fromBlocks
        (symmetricHyperbolicMonodromy (lam * t) - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
        (bathShearMonodromy t DΩ - μ • (1 : Matrix (Fin f ⊕ Fin f) (Fin f ⊕ Fin f) ℝ)) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, nhimMonodromyMat,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
  rw [hsub, Matrix.det_fromBlocks_zero₂₁, det_symmetricHyperbolicMonodromy_sub_smul_one,
    det_bathShearMonodromy_sub_smul_one]

/-- For $f > 0$, $\det(M_{\mathrm{NHIM}}(\lambda, t, D\Omega) - I_{2f+2}) = 0$. -/
theorem det_nhimMonodromyMat_sub_one {f : ℕ} (hf : 0 < f) (lam t : ℝ)
    (DΩ : Matrix (Fin f) (Fin f) ℝ) :
    (nhimMonodromyMat lam t DΩ -
        (1 : Matrix (Fin 2 ⊕ (Fin f ⊕ Fin f)) (Fin 2 ⊕ (Fin f ⊕ Fin f)) ℝ)).det = 0 := by
  have h := det_nhimMonodromyMat_sub_smul_one lam t 1 DΩ
  rw [one_smul, sub_self, zero_pow (by omega), mul_zero] at h; exact h

end NHIMAndMonodromy

end Dynamics
