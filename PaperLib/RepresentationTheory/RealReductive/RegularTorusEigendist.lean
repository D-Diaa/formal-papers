module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# Harish-Chandra Regular Elliptic Discrete-Series Characters on $U(p, q)$

This module develops Harish-Chandra's character formula, radial Casimir eigenvalue identity,
and Schur orthogonality relations for discrete-series invariant eigendistributions
$\Theta_{\pi_\lambda}$ on the compact Cartan torus $T = U(1)^{p+q} \le U(p, q)$.

For signature $(p, q)$ of rank $n = p + q$, $H \mapsto \mathrm{diag}(e^{i H_0}, \dots,
e^{i H_{n-1}})$ preserves $I_{p,q} = \mathrm{diag}(I_p, -I_q)$. The Weyl group $W_G = S_{p+q}$
contains $W_K = S_p \times S_q$, splitting each regular orbit into $\binom{p+q}{p}$ chambers.
On $T^{\mathrm{reg}}$, $\Delta_G(H) \ne 0$ is $S_{p+q}$-skew-symmetric and satisfies
$\|\Delta_G(H)\|^2 = \prod_{j < k} \|e^{i H_j} - e^{i H_k}\|^2$. For regular $K$-dominant
$\lambda \in \mathbb{Z}^{p+q}$, $\Theta_{\pi_\lambda}$ is $W_K$-invariant on $T^{\mathrm{reg}}$,
satisfies $-\Delta_T (\Delta_G \Theta_{\pi_\lambda}) = (\sum_j \lambda_j^2)\,\Delta_G
\Theta_{\pi_\lambda}$, and is orthonormal across all chambers on $[0, 2\pi]^{p+q}$.

## Main declarations

* `gramMatrix`, `gramMatrix_conj_and_sq`, `IsIndefiniteUnitary`, `isIndefiniteUnitary_mul`,
  `torusDiag`, `torusMatrix`, `torusMatrix_hom_and_det`, `torusMatrix_unitary`:
  indefinite Hermitian form $I_{p,q}$ and compact diagonal Cartan torus of $U(p, q)$.
* `permAct`, `permAct_one_mul`, `torusPair`, `torusPair_permAct`, `compactWeylEmb`,
  `compactWeylEmb_left`, `compactWeylEmb_right`, `compactWeylEmb_injective`, `compactSign`,
  `compactSign_props`, `weyl_chamber_mul_card`, `weyl_chamber_div_card`: Weyl actions and
  chamber count $p!\,q!\,\binom{p+q}{p} = (p+q)!$.
* `IsRegularTorus`, `rootFactor`, `rootFactor_identities`, `weylDenom`,
  `isRegularTorus_weylDenom`, `regularTorus_open_and_perm`, `weylDenom_permAct`, `weylRho`,
  `weylDenom_eq_sum_perm`, `norm_sq_weylDenom`: regular torus and Weyl denominator laws.
* `IsChamberWeight`, `SameInfinitesimal`, `sameInfinitesimal_norm_sq`, `EllipticChamber`,
  `chamberCount`, `casimirShift`, `IsRegularChamber`, `chamberWeight_kOrbit_iff`,
  `chambersOfOrbit`, `card_chambersOfOrbit`, `fourierMode`, `weylNum`, `eigendist`,
  `character`, `eigendist_mul_and_bound`, `eigendist_compact_inv`, `coordDeriv`,
  `torusLaplacian`, `torusLaplacian_eigendist`: discrete-series characters and Casimir law.
* `torusBox`, `torusIntegral`, `torusIntegral_fourierMode`, `volume_singularTorus_zero`,
  `ellipticPairing`, `schur_orthogonality`, `linearIndepOn_chambers`:
  Schur orthogonality and $\binom{p+q}{p}$-chamber linear independence.
* `u11RegAngle`, `u11HoloChamber`, `u11AntiChamber`, `u11_torus_and_fields`,
  `u11_character_values`, `u21RegAngle`, `u21HoloChamber`, `u21MidChamber`, `u21AntiChamber`,
  `u21_chambers_regular`, `u21_character_values`, `u21_schur_orthonormal`,
  `sharpness_singular_wall`, `sharpness_singular_weight`, `sharpness_weyl_conjugate`,
  `u21_sharpness_examples`: ground realizations and sharpness counterexamples.

## References

* Harish-Chandra (1965), *Discrete series for semisimple Lie groups. I*, Acta Math. 113, Thm. 2.
* Harish-Chandra (1966), *Discrete series for semisimple Lie groups. II*, Acta Math. 116, Thm. 16.
* A. W. Knapp (1986), *Representation Theory of Semisimple Groups*, Princeton Univ. Press,
  Ch. IX and Ch. XII, Theorem 12.21.
-/

namespace RepresentationTheory.RealReductive.RegularTorusEigendist
@[expose] public section

/-! ### Indefinite Unitary Signature, Compact Diagonal Torus, and Weyl Groups -/

/-- Indefinite Hermitian Gram matrix $I_{p,q} = \mathrm{diag}(I_p, -I_q)$ of $U(p, q)$. -/
noncomputable def gramMatrix (p q : ℕ) : Matrix (Fin (p + q)) (Fin (p + q)) ℂ :=
  Matrix.diagonal (Fin.append (fun _ : Fin p ↦ (1 : ℂ)) (fun _ : Fin q ↦ (-1 : ℂ)))
/-- The Gram matrix $I_{p,q}$ is Hermitian ($I_{p,q}^* = I_{p,q}$) and involutive. -/
theorem gramMatrix_conj_and_sq (p q : ℕ) :
    (gramMatrix p q).conjTranspose = gramMatrix p q ∧ gramMatrix p q * gramMatrix p q = 1 := by
  let s : Fin (p + q) → ℂ := Fin.append (fun _ : Fin p ↦ (1 : ℂ)) (fun _ : Fin q ↦ (-1 : ℂ))
  have hs : ∀ j, star (s j) = s j ∧ s j * s j = 1 :=
    Fin.addCases (fun _ ↦ by simp [s]) (fun _ ↦ by simp [s])
  unfold gramMatrix
  exact ⟨(Matrix.diagonal_conjTranspose s).trans
      (congrArg Matrix.diagonal (funext fun j ↦ (hs j).1)),
    (Matrix.diagonal_mul_diagonal s s).trans
      ((congrArg Matrix.diagonal (funext fun j ↦ (hs j).2)).trans Matrix.diagonal_one)⟩
/-- Membership predicate $g^* I_{p,q} g = I_{p,q}$ for the real unitary group $U(p, q)$. -/
def IsIndefiniteUnitary (p q : ℕ) (g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) : Prop :=
  g.conjTranspose * gramMatrix p q * g = gramMatrix p q
/-- Indefinite unitary matrices are closed under matrix multiplication. -/
theorem isIndefiniteUnitary_mul (p q : ℕ) {g₁ g₂ : Matrix (Fin (p + q)) (Fin (p + q)) ℂ}
    (hg₁ : IsIndefiniteUnitary p q g₁) (hg₂ : IsIndefiniteUnitary p q g₂) :
    IsIndefiniteUnitary p q (g₁ * g₂) := by
  unfold IsIndefiniteUnitary at hg₁ hg₂ ⊢
  rw [Matrix.conjTranspose_mul, show g₂.conjTranspose * g₁.conjTranspose * gramMatrix p q *
    (g₁ * g₂) = g₂.conjTranspose * (g₁.conjTranspose * gramMatrix p q * g₁) * g₂ by
    simp only [Matrix.mul_assoc], hg₁, hg₂]
/-- Diagonal circle tuple $j \mapsto e^{i H_j} \in U(1) \subseteq \mathbb{C}$. -/
noncomputable def torusDiag (n : ℕ) (H : Fin n → ℝ) : Fin n → ℂ :=
  fun j ↦ Complex.exp (Complex.I * (H j : ℂ))
private theorem exp_I_real_props (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 ∧
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) :=
  ⟨mul_comm Complex.I (r : ℂ) ▸ Complex.norm_exp_ofReal_mul_I r, by
    change (starRingEnd ℂ) (Complex.exp (Complex.I * (r : ℂ))) = _
    rw [← Complex.exp_conj]
    exact congrArg Complex.exp (by simp)⟩
private theorem units_int_complex (u : ℤˣ) :
    (u : ℂ) * (u : ℂ) = 1 ∧ star (u : ℂ) = (u : ℂ) ∧ ‖(u : ℂ)‖ = 1 ∧ (u : ℂ) ≠ 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp
/-- Diagonal Cartan torus matrix $H \mapsto \mathrm{diag}(e^{i H_0}, \dots, e^{i H_{p+q-1}})$. -/
noncomputable def torusMatrix (p q : ℕ) (H : Fin (p + q) → ℝ) :
    Matrix (Fin (p + q)) (Fin (p + q)) ℂ :=
  Matrix.diagonal (torusDiag (p + q) H)
/-- Exponential homomorphism and determinant laws for `torusMatrix`. -/
theorem torusMatrix_hom_and_det (p q : ℕ) (H₁ H₂ : Fin (p + q) → ℝ) :
    torusMatrix p q 0 = 1 ∧
      torusMatrix p q (H₁ + H₂) = torusMatrix p q H₁ * torusMatrix p q H₂ ∧
      (torusMatrix p q H₁).det = Complex.exp (Complex.I * ∑ j : Fin (p + q), (H₁ j : ℂ)) := by
  unfold torusMatrix torusDiag
  refine ⟨(congrArg Matrix.diagonal (funext fun _ ↦ by simp)).trans Matrix.diagonal_one, ?_, ?_⟩
  · rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun j ↦ by
      simp only [Pi.add_apply, Complex.ofReal_add, mul_add, Complex.exp_add])
  · rw [Matrix.det_diagonal, ← Complex.exp_sum, Finset.mul_sum]
/-- Every compact Cartan torus matrix is Euclidean unitary and lies in $U(p, q)$. -/
theorem torusMatrix_unitary (p q : ℕ) (H : Fin (p + q) → ℝ) :
    (torusMatrix p q H).conjTranspose * torusMatrix p q H = 1 ∧
      IsIndefiniteUnitary p q (torusMatrix p q H) := by
  have hu : ∀ j : Fin (p + q), star (torusDiag (p + q) H j) * torusDiag (p + q) H j = 1 :=
    fun j ↦ by
      rw [torusDiag, (exp_I_real_props (H j)).2, ← Complex.exp_add]
      have h0 : -Complex.I * (H j : ℂ) + Complex.I * (H j : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
  constructor
  · unfold torusMatrix
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    exact (congrArg Matrix.diagonal (funext hu)).trans Matrix.diagonal_one
  · unfold IsIndefiniteUnitary torusMatrix gramMatrix
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun j ↦ ?_)
    let s := Fin.append (fun _ : Fin p ↦ (1 : ℂ)) (fun _ : Fin q ↦ (-1 : ℂ)) j
    change star (torusDiag (p + q) H j) * s * torusDiag (p + q) H j = s
    linear_combination s * hu j
/-- Left Weyl permutation action $(\sigma \cdot f)_j = f(\sigma^{-1}(j))$. -/
def permAct {n : ℕ} {α : Type*} (σ : Equiv.Perm (Fin n)) (f : Fin n → α) : Fin n → α :=
  fun j ↦ f (σ⁻¹ j)
/-- Identity and multiplicative left-action laws for `permAct`. -/
theorem permAct_one_mul {n : ℕ} {α : Type*} (σ τ : Equiv.Perm (Fin n)) (f : Fin n → α) :
    permAct (1 : Equiv.Perm (Fin n)) f = f ∧ permAct (σ * τ) f = permAct σ (permAct τ f) :=
  ⟨rfl, funext fun j ↦ by simp [permAct]⟩
/-- Standard Euclidean pairing $\langle u, v \rangle = \sum_{j=0}^{n-1} u_j v_j$. -/
def torusPair (n : ℕ) (u v : Fin n → ℝ) : ℝ := ∑ j : Fin n, u j * v j
/-- Orthogonal invariance and adjointness of `torusPair` under $S_n$. -/
theorem torusPair_permAct (n : ℕ) (σ : Equiv.Perm (Fin n)) (u v : Fin n → ℝ) :
    torusPair n (permAct σ u) (permAct σ v) = torusPair n u v ∧
      torusPair n (permAct σ u) v = torusPair n u (permAct σ⁻¹ v) :=
  ⟨Equiv.sum_comp σ⁻¹ (fun j ↦ u j * v j),
   by simpa [torusPair, permAct] using Equiv.sum_comp σ⁻¹ (fun j ↦ u j * v (σ j))⟩
/-- Block-diagonal monoid embedding $W_K = S_p \times S_q \hookrightarrow S_{p+q} = W_G$. -/
def compactWeylEmb (p q : ℕ) :
    Equiv.Perm (Fin p) × Equiv.Perm (Fin q) →* Equiv.Perm (Fin (p + q)) where
  toFun w := Equiv.permCongr finSumFinEquiv (Equiv.Perm.sumCongr w.1 w.2)
  map_one' := Equiv.ext fun j ↦ by simp
  map_mul' _ _ := Equiv.ext fun j ↦ by simp [Equiv.permCongr_apply]
/-- Action of `compactWeylEmb` on the positive $U(p)$ block. -/
@[scoped simp]
theorem compactWeylEmb_left (p q : ℕ)
    (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (a : Fin p) :
    compactWeylEmb p q w (Fin.castAdd q a) = Fin.castAdd q (w.1 a) := by
  change Equiv.permCongr finSumFinEquiv (Equiv.Perm.sumCongr w.1 w.2) (Fin.castAdd q a) = _
  rw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]
  simp
/-- Action of `compactWeylEmb` on the negative $U(q)$ block. -/
@[scoped simp]
theorem compactWeylEmb_right (p q : ℕ)
    (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (b : Fin q) :
    compactWeylEmb p q w (Fin.natAdd p b) = Fin.natAdd p (w.2 b) := by
  change Equiv.permCongr finSumFinEquiv (Equiv.Perm.sumCongr w.1 w.2) (Fin.natAdd p b) = _
  rw [Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]
  simp
/-- The compact Weyl group embedding $S_p \times S_q \hookrightarrow S_{p+q}$ is injective. -/
theorem compactWeylEmb_injective (p q : ℕ) : Function.Injective (compactWeylEmb p q) :=
  fun _ _ hEq ↦ Equiv.Perm.sumCongrHom_injective ((Equiv.permCongr finSumFinEquiv).injective hEq)
/-- Sign character $\mathrm{sgn}(w_1, w_2) = \mathrm{sgn}(w_1)\,\mathrm{sgn}(w_2)$ on $W_K$. -/
def compactSign (p q : ℕ) (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) : ℤˣ :=
  Equiv.Perm.sign w.1 * Equiv.Perm.sign w.2
/-- Ambient sign compatibility, multiplicativity, and unit square for `compactSign`. -/
theorem compactSign_props (p q : ℕ) (w₁ w₂ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :
    Equiv.Perm.sign (compactWeylEmb p q w₁) = compactSign p q w₁ ∧
      compactSign p q (w₁ * w₂) = compactSign p q w₁ * compactSign p q w₂ ∧
      (compactSign p q w₁ : ℂ) * (compactSign p q w₁ : ℂ) = 1 := by
  have hcompat : ∀ w, Equiv.Perm.sign (compactWeylEmb p q w) = compactSign p q w := fun w ↦ by
    change Equiv.Perm.sign (Equiv.permCongr finSumFinEquiv (Equiv.Perm.sumCongr w.1 w.2)) = _
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
    rfl
  refine ⟨hcompat w₁, ?_, (units_int_complex (compactSign p q w₁)).1⟩
  rw [← hcompat, ← hcompat, ← hcompat, map_mul, map_mul]
/-- Weyl cardinalities $|W_K| = p!\,q!$, $|W_G| = (p+q)!$, and $p!\,q!\,\binom{p+q}{p} = (p+q)!$. -/
theorem weyl_chamber_mul_card (p q : ℕ) :
    Fintype.card (Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) = p.factorial * q.factorial ∧
      Fintype.card (Equiv.Perm (Fin (p + q))) = (p + q).factorial ∧
      p.factorial * q.factorial * Nat.choose (p + q) p = (p + q).factorial := by
  refine ⟨by simp [Fintype.card_perm], by simp [Fintype.card_perm], ?_⟩
  have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q)
  rw [Nat.add_sub_cancel_left] at hchoose
  linarith
/-- Exact quotient identity $|W_G| / |W_K| = \binom{p+q}{p}$ for discrete-series chambers. -/
theorem weyl_chamber_div_card (p q : ℕ) (hPos : p.factorial * q.factorial ≠ 0) :
    (p + q).factorial / (p.factorial * q.factorial) = Nat.choose (p + q) p := by
  rw [← (weyl_chamber_mul_card p q).2.2]
  exact Nat.mul_div_right (Nat.choose (p + q) p) (Nat.pos_of_ne_zero hPos)

/-! ### Regular Cartan Torus, Trigonometric Weyl Denominator, and Vandermonde Expansion -/

/-- Regular Cartan torus predicate $T^{\mathrm{reg}}$: $e^{i H_j} \ne e^{i H_k}$ for $j \ne k$. -/
def IsRegularTorus (p q : ℕ) (H : Fin (p + q) → ℝ) : Prop :=
  ∀ j k : Fin (p + q), j ≠ k →
    Complex.exp (Complex.I * (H j : ℂ)) ≠ Complex.exp (Complex.I * (H k : ℂ))
/-- Elementary trigonometric root factor $e^{i \theta / 2} - e^{-i \theta / 2}$. -/
noncomputable def rootFactor (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ) / 2) - Complex.exp (-Complex.I * (θ : ℂ) / 2)
/-- Phase-factored, sine, and norm identities for `rootFactor (a - b)`. -/
theorem rootFactor_identities (a b : ℝ) :
    rootFactor (a - b) = Complex.exp (-Complex.I * ((a : ℂ) + (b : ℂ)) / 2) *
        (Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))) ∧
      rootFactor (a - b) = 2 * Complex.I * Complex.sin (((a - b : ℝ) : ℂ) / 2) ∧
      ‖rootFactor (a - b)‖ =
        ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ := by
  have hfac : rootFactor (a - b) = Complex.exp (-Complex.I * ((a : ℂ) + (b : ℂ)) / 2) *
      (Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))) := by
    unfold rootFactor
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      show Complex.I * ((a - b : ℝ) : ℂ) / 2 =
        -Complex.I * ((a : ℂ) + (b : ℂ)) / 2 + Complex.I * (a : ℂ) by push_cast
                                                                      ring,
      show -Complex.I * ((a - b : ℝ) : ℂ) / 2 =
        -Complex.I * ((a : ℂ) + (b : ℂ)) / 2 + Complex.I * (b : ℂ) by push_cast
                                                                      ring]
  refine ⟨hfac, ?_, ?_⟩
  · unfold rootFactor
    rw [Complex.sin, show -(((a - b : ℝ) : ℂ) / 2) * Complex.I =
        -Complex.I * ((a - b : ℝ) : ℂ) / 2 by ring,
      show ((a - b : ℝ) : ℂ) / 2 * Complex.I = Complex.I * ((a - b : ℝ) : ℂ) / 2 by ring]
    linear_combination (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ) / 2) -
      Complex.exp (-Complex.I * ((a - b : ℝ) : ℂ) / 2)) * Complex.I_sq
  · rw [hfac, norm_mul, show -Complex.I * ((a : ℂ) + (b : ℂ)) / 2 =
        Complex.I * (((-(a + b) / 2 : ℝ) : ℂ)) by push_cast
                                                  ring,
      (exp_I_real_props _).1, one_mul]
private theorem rootFactor_ne_zero_iff (a b : ℝ) :
    rootFactor (a - b) ≠ 0 ↔
      Complex.exp (Complex.I * (a : ℂ)) ≠ Complex.exp (Complex.I * (b : ℂ)) := by
  rw [(rootFactor_identities a b).1, mul_ne_zero_iff]
  simp [Complex.exp_ne_zero, sub_ne_zero]
/-- Trigonometric Weyl denominator $\Delta_G(H) = \prod_{j < k} \mathrm{rootFactor}(H_j - H_k)$. -/
noncomputable def weylDenom (p q : ℕ) (H : Fin (p + q) → ℝ) : ℂ :=
  ∏ j : Fin (p + q), ∏ k ∈ Finset.Ioi j, rootFactor (H j - H k)
/-- Equivalence between `IsRegularTorus`, nonvanishing root factors, and $\Delta_G(H) \ne 0$. -/
theorem isRegularTorus_weylDenom (p q : ℕ) (H : Fin (p + q) → ℝ) :
    (IsRegularTorus p q H ↔ ∀ j k : Fin (p + q), j ≠ k → rootFactor (H j - H k) ≠ 0) ∧
      (IsRegularTorus p q H ↔ weylDenom p q H ≠ 0) := by
  have hroot : IsRegularTorus p q H ↔ ∀ j k : Fin (p + q), j ≠ k → rootFactor (H j - H k) ≠ 0 :=
    ⟨fun hReg j k hjk ↦ (rootFactor_ne_zero_iff (H j) (H k)).2 (hReg j k hjk),
     fun hFac j k hjk ↦ (rootFactor_ne_zero_iff (H j) (H k)).1 (hFac j k hjk)⟩
  refine ⟨hroot, ?_⟩
  rw [hroot]
  unfold weylDenom
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, Finset.mem_Ioi, true_implies]
  refine ⟨fun h j k hlt ↦ h j k (ne_of_lt hlt), fun h j k hjk ↦ ?_⟩
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact h j k hlt
  · exact (rootFactor_ne_zero_iff (H j) (H k)).2
      ((rootFactor_ne_zero_iff (H k) (H j)).1 (h k j hgt)).symm
/-- Continuity of `weylDenom`, openness of $T^{\mathrm{reg}}$, and $S_{p+q}$-invariance. -/
theorem regularTorus_open_and_perm (p q : ℕ) (σ : Equiv.Perm (Fin (p + q)))
    (H : Fin (p + q) → ℝ) :
    Continuous (weylDenom p q) ∧ IsOpen {H' : Fin (p + q) → ℝ | IsRegularTorus p q H'} ∧
      (IsRegularTorus p q (permAct σ H) ↔ IsRegularTorus p q H) := by
  have hcont : Continuous (weylDenom p q) := by
    unfold weylDenom rootFactor
    fun_prop
  have heq : {H' : Fin (p + q) → ℝ | IsRegularTorus p q H'} = weylDenom p q ⁻¹' ({0} : Set ℂ)ᶜ :=
    Set.ext fun H' ↦ (isRegularTorus_weylDenom p q H').2
  refine ⟨hcont, heq ▸ isOpen_compl_singleton.preimage hcont,
    ⟨fun hReg j k hjk ↦ ?_, fun hReg _ _ hjk ↦ hReg _ _ (σ⁻¹.injective.ne hjk)⟩⟩
  simpa [permAct] using hReg (σ j) (σ k) (σ.injective.ne hjk)
private theorem sum_Ioi_add_eq (n : ℕ) (f : Fin n → ℂ) :
    (∑ j : Fin n, ∑ k ∈ Finset.Ioi j, (f j + f k)) = ((n : ℂ) - 1) * ∑ j : Fin n, f j := by
  have hIoi : ∀ j : Fin n, (∑ k ∈ Finset.Ioi j, (f j + f k)) =
      ∑ k : Fin n, if j < k then f j + f k else 0 := fun j ↦ by
    rw [← Finset.sum_filter]
    exact congrArg (Finset.sum · _) (Finset.ext fun _ ↦ by simp)
  simp_rw [hIoi]
  let g : Fin n → Fin n → ℂ := fun j k ↦ if j < k then f j + f k else 0
  have hsym : (∑ j, ∑ k, g j k) + (∑ j, ∑ k, g k j) + ∑ j, (f j + f j) =
      ∑ j : Fin n, ∑ k : Fin n, (f j + f k) := by
    simp_rw [show ∀ j : Fin n, f j + f j = ∑ k : Fin n, if j = k then f j + f k else 0 from
      fun _ ↦ by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · simp [g, hlt, asymm hlt, ne_of_lt hlt]
    · simp [g]
    · simp [g, hgt, asymm hgt, ne_of_gt hgt, add_comm]
  rw [Finset.sum_comm (f := fun j k ↦ g k j)] at hsym
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hsym
  linear_combination (1 / 2 : ℂ) * hsym
private theorem rev_vandermonde_det (n : ℕ) (z : Fin n → ℂ) :
    (Matrix.of fun j m : Fin n ↦ z j ^ (Fin.rev m : ℕ)).det =
      ∏ j : Fin n, ∏ k ∈ Finset.Ioi j, (z j - z k) := by
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j m : Fin n ↦ z j ^ (Fin.rev m : ℕ)
  have hsub : M.submatrix Fin.revPerm Fin.revPerm = Matrix.vandermonde (z ∘ Fin.rev) :=
    Matrix.ext fun a b ↦ by
      change z (Fin.rev a) ^ ((Fin.rev (Fin.rev b) : Fin n) : ℕ) = z (Fin.rev a) ^ (b : ℕ)
      rw [Fin.rev_rev]
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm M, hsub, Matrix.det_vandermonde]
  calc
    (∏ a : Fin n, ∏ b ∈ Finset.Ioi a, (z (Fin.rev b) - z (Fin.rev a)))
      = ∏ k : Fin n, ∏ b ∈ Finset.Ioi (Fin.rev k), (z (Fin.rev b) - z k) := by
          simpa using (Equiv.prod_comp Fin.revPerm
            (fun a ↦ ∏ b ∈ Finset.Ioi a, (z (Fin.rev b) - z (Fin.rev a)))).symm
    _ = ∏ k : Fin n, ∏ j ∈ Finset.Iio k, (z j - z k) :=
          Finset.prod_congr rfl fun _ _ ↦ Finset.prod_bij (fun b _ ↦ Fin.rev b)
            (fun _ hb ↦ Finset.mem_Iio.2 (by simpa using Fin.rev_lt_rev.2 (Finset.mem_Ioi.1 hb)))
            (fun _ _ _ _ hEq ↦ Fin.rev_injective hEq)
            (fun j hj ↦ ⟨Fin.rev j,
              Finset.mem_Ioi.2 (by simpa using Fin.rev_lt_rev.2 (Finset.mem_Iio.1 hj)),
              Fin.rev_rev j⟩) (fun _ _ ↦ rfl)
    _ = ∏ k : Fin n, ∏ j : Fin n, if j < k then z j - z k else 1 := Finset.prod_congr rfl
          fun k _ ↦ by rw [show Finset.Iio k = Finset.univ.filter (· < k) from
            Finset.ext fun _ ↦ by simp, Finset.prod_filter]
    _ = ∏ j : Fin n, ∏ k : Fin n, if j < k then z j - z k else 1 := Finset.prod_comm
    _ = ∏ j : Fin n, ∏ k ∈ Finset.Ioi j, (z j - z k) := Finset.prod_congr rfl
          fun j _ ↦ by rw [show Finset.Ioi j = Finset.univ.filter (j < ·) from
            Finset.ext fun _ ↦ by simp, Finset.prod_filter]
private theorem weylDenom_eq_phase_mul_revDet (p q : ℕ) (H : Fin (p + q) → ℝ) :
    weylDenom p q H =
      Complex.exp (-Complex.I * (((p + q : ℂ) - 1) / 2) * ∑ j : Fin (p + q), (H j : ℂ)) *
        (Matrix.of fun j m : Fin (p + q) ↦ torusDiag (p + q) H j ^ (Fin.rev m : ℕ)).det := by
  unfold weylDenom
  have hfac : (∏ j : Fin (p + q), ∏ k ∈ Finset.Ioi j, rootFactor (H j - H k)) =
      (∏ j : Fin (p + q), ∏ k ∈ Finset.Ioi j,
        Complex.exp (-Complex.I * ((H j : ℂ) + (H k : ℂ)) / 2)) *
      (∏ j : Fin (p + q), ∏ k ∈ Finset.Ioi j,
        (torusDiag (p + q) H j - torusDiag (p + q) H k)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ (rootFactor_identities (H j) (H k)).1
  rw [hfac, rev_vandermonde_det]
  congr 1
  rw [Finset.prod_congr rfl fun j (_ : j ∈ Finset.univ) ↦ (Complex.exp_sum _ _).symm,
    ← Complex.exp_sum]
  congr 1
  have hpull : (∑ j : Fin (p + q), ∑ k ∈ Finset.Ioi j,
      (-Complex.I * ((H j : ℂ) + (H k : ℂ)) / 2)) =
      (-Complex.I / 2) * ∑ j : Fin (p + q), ∑ k ∈ Finset.Ioi j, ((H j : ℂ) + (H k : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull, sum_Ioi_add_eq]
  push_cast
  ring
/-- Full $S_{p+q}$ skew-symmetry $\Delta_G(\sigma \cdot H) = \mathrm{sgn}(\sigma)\,\Delta_G(H)$. -/
theorem weylDenom_permAct (p q : ℕ) (σ : Equiv.Perm (Fin (p + q))) (H : Fin (p + q) → ℝ) :
    weylDenom p q (permAct σ H) = (Equiv.Perm.sign σ : ℂ) * weylDenom p q H := by
  rw [weylDenom_eq_phase_mul_revDet, weylDenom_eq_phase_mul_revDet]
  have hsum : (∑ j : Fin (p + q), ((permAct σ H j : ℝ) : ℂ)) = ∑ j : Fin (p + q), (H j : ℂ) :=
    Equiv.sum_comp σ⁻¹ (fun j ↦ (H j : ℂ))
  let M : Matrix (Fin (p + q)) (Fin (p + q)) ℂ :=
    Matrix.of fun j m : Fin (p + q) ↦ torusDiag (p + q) H j ^ (Fin.rev m : ℕ)
  rw [hsum, show (Matrix.of fun j m : Fin (p + q) ↦
      torusDiag (p + q) (permAct σ H) j ^ (Fin.rev m : ℕ)) =
      M.submatrix (σ⁻¹ : Equiv.Perm (Fin (p + q))) id from rfl,
    Matrix.det_permute, Equiv.Perm.sign_inv]
  ring
/-- Half-sum of positive roots $\rho_j = \frac{p + q - 1}{2} - j$ of $\mathfrak{gl}_{p+q}$. -/
noncomputable def weylRho (p q : ℕ) : Fin (p + q) → ℝ :=
  fun j ↦ ((p + q : ℝ) - 1) / 2 - (j : ℝ)
/-- Weyl denominator expansion $\Delta_G(H) = \sum_{\sigma \in S_{p+q}} \mathrm{sgn}(\sigma)\,
e^{i \langle \sigma \cdot \rho, H \rangle}$. -/
theorem weylDenom_eq_sum_perm (p q : ℕ) (H : Fin (p + q) → ℝ) :
    weylDenom p q H = ∑ σ : Equiv.Perm (Fin (p + q)), (Equiv.Perm.sign σ : ℂ) *
        Complex.exp (Complex.I * (torusPair (p + q) (permAct σ (weylRho p q)) H : ℂ)) := by
  rw [weylDenom_eq_phase_mul_revDet, Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change Complex.exp (-Complex.I * (((p + q : ℂ) - 1) / 2) * ∑ j : Fin (p + q), (H j : ℂ)) *
      ((Equiv.Perm.sign σ : ℤ) • ∏ j : Fin (p + q),
        torusDiag (p + q) H (σ j) ^ (Fin.rev j : ℕ)) = _
  have hprod : (∏ j : Fin (p + q), torusDiag (p + q) H (σ j) ^ (Fin.rev j : ℕ)) =
      ∏ k : Fin (p + q), torusDiag (p + q) H k ^ (Fin.rev (σ⁻¹ k) : ℕ) := by
    rw [← Equiv.prod_comp σ (fun k ↦ torusDiag (p + q) H k ^ (Fin.rev (σ⁻¹ k) : ℕ))]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp
  have hexp : (∏ k : Fin (p + q), torusDiag (p + q) H k ^ (Fin.rev (σ⁻¹ k) : ℕ)) =
      Complex.exp (∑ k : Fin (p + q), Complex.I * (H k : ℂ) * ((Fin.rev (σ⁻¹ k) : ℕ) : ℂ)) := by
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [torusDiag, ← Complex.exp_nat_mul]
    exact congrArg Complex.exp (by ring)
  rw [zsmul_eq_mul, hprod, hexp, ← mul_assoc, mul_comm _ (((Equiv.Perm.sign σ : ℤ) : ℂ)),
    mul_assoc, ← Complex.exp_add]
  congr 2
  unfold torusPair permAct weylRho
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.val_rev]
  rw [Nat.cast_sub (σ⁻¹ j).is_lt]
  push_cast
  ring
/-- Vandermonde product formula and double-Weyl expansion for $\|\Delta_G(H)\|^2$. -/
theorem norm_sq_weylDenom (p q : ℕ) (H : Fin (p + q) → ℝ) :
    ‖weylDenom p q H‖ ^ 2 = ∏ j : Fin (p + q), ∏ k ∈ Finset.Ioi j,
        ‖Complex.exp (Complex.I * (H j : ℂ)) - Complex.exp (Complex.I * (H k : ℂ))‖ ^ 2 ∧
      (‖weylDenom p q H‖ ^ 2 : ℂ) =
        ∑ σ : Equiv.Perm (Fin (p + q)), ∑ τ : Equiv.Perm (Fin (p + q)),
          (Equiv.Perm.sign (σ * τ) : ℂ) * Complex.exp (Complex.I *
            (torusPair (p + q) (permAct σ (weylRho p q) - permAct τ (weylRho p q)) H : ℂ)) := by
  refine ⟨?_, ?_⟩
  · unfold weylDenom
    rw [Complex.norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Complex.norm_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [(rootFactor_identities (H j) (H k)).2.2]
  · have hconj : (‖weylDenom p q H‖ ^ 2 : ℂ) = weylDenom p q H * star (weylDenom p q H) := by
      change (‖weylDenom p q H‖ ^ 2 : ℂ) = weylDenom p q H * (starRingEnd ℂ) (weylDenom p q H)
      rw [Complex.mul_conj]
      exact_mod_cast (Complex.normSq_eq_norm_sq (weylDenom p q H)).symm
    rw [hconj, weylDenom_eq_sum_perm p q H, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [star_mul', (units_int_complex (Equiv.Perm.sign τ)).2.1, (exp_I_real_props _).2,
      Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    unfold torusPair
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.sub_apply, Complex.ofReal_sub]
    ring

/-! ### Harish-Chandra Chambers, Invariant Eigendistributions, and Radial Casimir Identity -/

/-- Regular $K$-dominant Harish-Chandra parameter $\lambda : \mathrm{Fin}\,(p+q) \to \mathbb{Z}$. -/
def IsChamberWeight (p q : ℕ) (lam : Fin (p + q) → ℤ) : Prop :=
  Function.Injective lam ∧
    StrictAnti (fun a : Fin p ↦ lam (Fin.castAdd q a)) ∧
    StrictAnti (fun b : Fin q ↦ lam (Fin.natAdd p b))
private theorem decide_chamberWeight {p q : ℕ} {lam : Fin (p + q) → ℤ}
    (h : Function.Injective lam ∧ StrictAnti (fun a : Fin p ↦ lam (Fin.castAdd q a)) ∧
      StrictAnti (fun b : Fin q ↦ lam (Fin.natAdd p b))) : IsChamberWeight p q lam := h
/-- Equivalence relation expressing that $\lambda$ and $\mu$ lie in the same $S_n$-orbit. -/
def SameInfinitesimal (n : ℕ) (lam mu : Fin n → ℤ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), permAct σ lam = mu
/-- Symmetry and squared Euclidean norm invariance for `SameInfinitesimal`. -/
theorem sameInfinitesimal_norm_sq (n : ℕ) {lam mu : Fin n → ℤ} (hInf : SameInfinitesimal n lam mu) :
    SameInfinitesimal n mu lam ∧ (∑ j : Fin n, mu j ^ 2) = ∑ j : Fin n, lam j ^ 2 := by
  rcases hInf with ⟨σ, rfl⟩
  refine ⟨⟨σ⁻¹, ?_⟩, Equiv.sum_comp σ⁻¹ (fun j ↦ lam j ^ 2)⟩
  rw [← (permAct_one_mul σ⁻¹ σ lam).2, inv_mul_cancel, (permAct_one_mul σ σ lam).1]
/-- Concrete Harish-Chandra discrete-series chamber record $(p, q, \lambda)$. -/
structure EllipticChamber where
  /-- Compact positive signature rank $p$ of $U(p, q)$. -/
  posRank : ℕ
  /-- Compact negative signature rank $q$ of $U(p, q)$. -/
  negRank : ℕ
  /-- Shifted integral Harish-Chandra weight $\lambda : \mathrm{Fin}\,(p + q) \to \mathbb{Z}$. -/
  harishWeight : Fin (posRank + negRank) → ℤ
/-- Chamber multiplicity $\binom{p+q}{p}$ of an `EllipticChamber`. -/
def chamberCount (C : EllipticChamber) : ℕ := Nat.choose (C.posRank + C.negRank) C.posRank
/-- Shifted Casimir eigenvalue $\sum_j \lambda_j^2 \in \mathbb{Z}$ of an `EllipticChamber`. -/
def casimirShift (C : EllipticChamber) : ℤ :=
  ∑ j : Fin (C.posRank + C.negRank), C.harishWeight j ^ 2
/-- Nondegenerate signature $p, q \ge 1$ and regular $K$-dominant weight predicate. -/
def IsRegularChamber (C : EllipticChamber) : Prop :=
  0 < C.posRank ∧ 0 < C.negRank ∧ IsChamberWeight C.posRank C.negRank C.harishWeight
private theorem strictAnti_perm_eq_one {m : ℕ} {g : Fin m → ℤ}
    (hg : StrictAnti g) {τ : Equiv.Perm (Fin m)} (hgτ : StrictAnti (g ∘ τ)) : τ = 1 := by
  have hmono : StrictMono τ := fun _ _ hab ↦ hg.lt_iff_gt.1 (hgτ hab)
  have hinv : StrictMono (τ⁻¹ : Equiv.Perm (Fin m)) := fun _ _ hab ↦
    by_contra fun hle ↦ not_le_of_gt hab (by simpa using hmono.monotone (not_lt.1 hle))
  exact Equiv.ext fun x ↦ Fin.ext
    (le_antisymm (by simpa using hmono.monotone (hinv.id_le x)) (hmono.id_le x))
/-- Uniqueness of regular $K$-dominant representatives in each $W_K$-orbit. -/
theorem chamberWeight_kOrbit_iff (p q : ℕ) {lam lam' : Fin (p + q) → ℤ}
    (hLam : IsChamberWeight p q lam) (hLam' : IsChamberWeight p q lam')
    {w w' : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)} :
    permAct (compactWeylEmb p q w) lam = permAct (compactWeylEmb p q w') lam' ↔
      lam = lam' ∧ w = w' := by
  refine ⟨fun hEq ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  let u : Equiv.Perm (Fin p) × Equiv.Perm (Fin q) := w'⁻¹ * w
  have huEq : permAct (compactWeylEmb p q u) lam = lam' := by
    dsimp [u]
    rw [map_mul, (permAct_one_mul _ _ _).2, hEq, ← (permAct_one_mul _ _ _).2,
      ← map_mul, inv_mul_cancel, map_one, (permAct_one_mul 1 1 lam').1]
  have hL : (fun a : Fin p ↦ lam' (Fin.castAdd q a)) =
      (fun a : Fin p ↦ lam (Fin.castAdd q a)) ∘ (u.1⁻¹ : Equiv.Perm (Fin p)) := funext fun a ↦ by
    rw [← huEq]
    change lam ((compactWeylEmb p q u)⁻¹ (Fin.castAdd q a)) = _
    rw [← map_inv, compactWeylEmb_left]
    rfl
  have hR : (fun b : Fin q ↦ lam' (Fin.natAdd p b)) =
      (fun b : Fin q ↦ lam (Fin.natAdd p b)) ∘ (u.2⁻¹ : Equiv.Perm (Fin q)) := funext fun b ↦ by
    rw [← huEq]
    change lam ((compactWeylEmb p q u)⁻¹ (Fin.natAdd p b)) = _
    rw [← map_inv, compactWeylEmb_right]
    rfl
  have hu_one : u = 1 := Prod.ext
    (inv_eq_one.1 (strictAnti_perm_eq_one hLam.2.1 (hL ▸ hLam'.2.1)))
    (inv_eq_one.1 (strictAnti_perm_eq_one hLam.2.2 (hR ▸ hLam'.2.2)))
  rw [hu_one, map_one, (permAct_one_mul 1 1 lam).1] at huEq
  exact ⟨huEq, (inv_mul_eq_one.1 hu_one).symm⟩
/-- Finite set of all $\binom{p+q}{p}$ discrete-series chamber weights in the $S_{p+q}$-orbit
of a strictly decreasing reference parameter $\lambda_0$. -/
noncomputable def chambersOfOrbit (p q : ℕ) (lam₀ : Fin (p + q) → ℤ) :
    Finset (Fin (p + q) → ℤ) :=
  (Finset.univ.powersetCard p).attach.image fun S ↦
    Fin.append (fun a : Fin p ↦ lam₀ (S.1.orderEmbOfFin (Finset.mem_powersetCard.1 S.2).2 a))
      (fun b : Fin q ↦ lam₀ (S.1ᶜ.orderEmbOfFin (by
        rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.1 S.2).2,
          Nat.add_sub_cancel_left]) b))
/-- Exact cardinality $\binom{p+q}{p}$ and chamber properties of `chambersOfOrbit`. -/
theorem card_chambersOfOrbit (p q : ℕ) {lam₀ : Fin (p + q) → ℤ} (hAnti : StrictAnti lam₀) :
    (chambersOfOrbit p q lam₀).card = Nat.choose (p + q) p ∧
      ∀ lam ∈ chambersOfOrbit p q lam₀,
        IsChamberWeight p q lam ∧ SameInfinitesimal (p + q) lam₀ lam := by
  let sub (S : {S : Finset (Fin (p + q)) // S ∈ Finset.univ.powersetCard p}) : Fin (p + q) → ℤ :=
    Fin.append (fun a : Fin p ↦ lam₀ (S.1.orderEmbOfFin (Finset.mem_powersetCard.1 S.2).2 a))
      (fun b : Fin q ↦ lam₀ (S.1ᶜ.orderEmbOfFin (by
        rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.1 S.2).2,
          Nat.add_sub_cancel_left]) b))
  constructor
  · unfold chambersOfOrbit
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · intro S₁ S₂ hEq
      change sub S₁ = sub S₂ at hEq
      ext k
      have hmem : ∀ T, k ∈ T.1 ↔ ∃ a : Fin p, sub T (Fin.castAdd q a) = lam₀ k := fun T ↦ by
        let hT := (Finset.mem_powersetCard.1 T.2).2
        refine ⟨fun hk ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
        · rcases (Finset.range_orderEmbOfFin T.1 hT ▸ hk :
            k ∈ Set.range (T.1.orderEmbOfFin hT)) with ⟨a, rfl⟩
          exact ⟨a, Fin.append_left _ _ a⟩
        · dsimp [sub] at ha
          rw [Fin.append_left] at ha
          exact hAnti.injective ha ▸ Finset.orderEmbOfFin_mem T.1 hT a
      rw [hmem S₁, hmem S₂, hEq]
  · intro lam hmem
    unfold chambersOfOrbit at hmem
    rcases Finset.mem_image.1 hmem with ⟨S, _, rfl⟩
    change IsChamberWeight p q (sub S) ∧ SameInfinitesimal (p + q) lam₀ (sub S)
    let hS := (Finset.mem_powersetCard.1 S.2).2
    have hSc : S.1ᶜ.card = q := by
      rw [Finset.card_compl, Fintype.card_fin, hS, Nat.add_sub_cancel_left]
    let fwd := Fin.append (fun a : Fin p ↦ S.1.orderEmbOfFin hS a)
      (fun b : Fin q ↦ S.1ᶜ.orderEmbOfFin hSc b)
    have hdisj : ∀ (a : Fin p) (b : Fin q), S.1.orderEmbOfFin hS a ≠ S.1ᶜ.orderEmbOfFin hSc b :=
      fun a b hEq ↦ (Finset.mem_compl.1 (hEq ▸ Finset.orderEmbOfFin_mem S.1ᶜ hSc b))
        (Finset.orderEmbOfFin_mem S.1 hS a)
    have hInj : Function.Injective fwd := fun x y ↦ Fin.addCases
      (fun a₁ ↦ Fin.addCases
        (fun _ hEq ↦ congrArg (Fin.castAdd q)
          ((S.1.orderEmbOfFin hS).injective (by simpa [fwd] using hEq)))
        (fun b₂ hEq ↦ False.elim (hdisj a₁ b₂ (by simpa [fwd] using hEq))) y)
      (fun b₁ ↦ Fin.addCases
        (fun a₂ hEq ↦ False.elim (hdisj a₂ b₁ (by simpa [fwd] using hEq.symm)))
        (fun _ hEq ↦ congrArg (Fin.natAdd p)
          ((S.1ᶜ.orderEmbOfFin hSc).injective (by simpa [fwd] using hEq))) y) x
    have hcomp : sub S = lam₀ ∘ fwd :=
      funext (Fin.addCases (fun _ ↦ by simp [sub, fwd]) (fun _ ↦ by simp [sub, fwd]))
    refine ⟨⟨hcomp ▸ hAnti.injective.comp hInj, ?_, ?_⟩,
      ⟨(Equiv.ofBijective fwd (Finite.injective_iff_bijective.1 hInj))⁻¹,
        funext fun _ ↦ by simp [hcomp, permAct]⟩⟩
    · rw [show (fun a : Fin p ↦ sub S (Fin.castAdd q a)) = lam₀ ∘ (S.1.orderEmbOfFin hS) from
        funext fun a ↦ Fin.append_left _ _ a]
      exact hAnti.comp_strictMono (S.1.orderEmbOfFin hS).strictMono
    · rw [show (fun b : Fin q ↦ sub S (Fin.natAdd p b)) = lam₀ ∘ (S.1ᶜ.orderEmbOfFin hSc) from
        funext fun b ↦ Fin.append_right _ _ b]
      exact hAnti.comp_strictMono (S.1ᶜ.orderEmbOfFin hSc).strictMono
/-- Exponential character mode $E_\mu(H) = \exp(i \sum_j \mu_j H_j)$ on $\mathbb{R}^n$. -/
noncomputable def fourierMode (n : ℕ) (mu : Fin n → ℤ) (H : Fin n → ℝ) : ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin n, (mu j : ℂ) * (H j : ℂ))
private theorem fourierMode_props (n : ℕ) (mu nu : Fin n → ℤ) (H : Fin n → ℝ) :
    ‖fourierMode n mu H‖ = 1 ∧ star (fourierMode n mu H) = fourierMode n (-mu) H ∧
      fourierMode n mu H * fourierMode n nu H = fourierMode n (mu + nu) H ∧
      fourierMode n mu H = ∏ j : Fin n, torusDiag n H j ^ mu j := by
  have hreal : Complex.I * ∑ j : Fin n, (mu j : ℂ) * (H j : ℂ) =
      Complex.I * (((∑ j : Fin n, (mu j : ℝ) * H j) : ℝ) : ℂ) := by
    push_cast
    rfl
  refine ⟨by unfold fourierMode
             rw [hreal]
             exact (exp_I_real_props _).1, ?_, ?_, ?_⟩
  · unfold fourierMode
    rw [hreal, (exp_I_real_props _).2]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [Pi.neg_apply, Int.cast_neg]
    ring
  · unfold fourierMode
    rw [← Complex.exp_add]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [Pi.add_apply, Int.cast_add]
    ring
  · unfold fourierMode torusDiag
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun _ _ ↦ ?_
    rw [← Complex.exp_int_mul]
    exact congrArg Complex.exp (by ring)
/-- Signed compact-Weyl alternating numerator on $\mathbb{R}^{p+q}$. -/
noncomputable def weylNum (p q : ℕ) (lam : Fin (p + q) → ℤ) (H : Fin (p + q) → ℝ) : ℂ :=
  (-1 : ℂ) ^ (p * q) * ∑ w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q),
    (compactSign p q w : ℂ) * fourierMode (p + q) (permAct (compactWeylEmb p q w) lam) H
private theorem weylNum_perm_lam (p q : ℕ) (lam : Fin (p + q) → ℤ)
    (w₀ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) (H : Fin (p + q) → ℝ) :
    weylNum p q (permAct (compactWeylEmb p q w₀) lam) H =
      (compactSign p q w₀ : ℂ) * weylNum p q lam H := by
  let lam' := permAct (compactWeylEmb p q w₀) lam
  unfold weylNum
  rw [← mul_assoc, mul_comm (compactSign p q w₀ : ℂ), mul_assoc]
  congr 1
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulRight w₀⁻¹)
    (fun u ↦ (compactSign p q u : ℂ) *
      fourierMode (p + q) (permAct (compactWeylEmb p q u) lam') H)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change (compactSign p q (v * w₀⁻¹) : ℂ) *
      fourierMode (p + q) (permAct (compactWeylEmb p q (v * w₀⁻¹)) lam') H = _
  have hsgn_inv : compactSign p q w₀⁻¹ = compactSign p q w₀ := by
    rw [← (compactSign_props p q w₀⁻¹ 1).1, ← (compactSign_props p q w₀ 1).1,
      map_inv, Equiv.Perm.sign_inv]
  have hact : permAct (compactWeylEmb p q (v * w₀⁻¹)) lam' =
      permAct (compactWeylEmb p q v) lam := by
    dsimp [lam']
    rw [← (permAct_one_mul _ _ _).2, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
  rw [(compactSign_props p q v w₀⁻¹).2.1, hsgn_inv, hact, Units.val_mul, Int.cast_mul]
  ring
/-- Harish-Chandra invariant eigendistribution $\Theta_{\pi_\lambda}(H) = N_\lambda / \Delta_G$. -/
noncomputable def eigendist (p q : ℕ) (lam : Fin (p + q) → ℤ) (H : Fin (p + q) → ℝ) : ℂ :=
  weylNum p q lam H / weylDenom p q H
/-- Character evaluation on an `EllipticChamber`. -/
noncomputable def character (C : EllipticChamber) (H : Fin (C.posRank + C.negRank) → ℝ) : ℂ :=
  eigendist C.posRank C.negRank C.harishWeight H
/-- Numerator recovery $\Delta_G\,\Theta_{\pi_\lambda} = N_\lambda$ and bound $\le p!\,q!$. -/
theorem eigendist_mul_and_bound (p q : ℕ) (lam : Fin (p + q) → ℤ)
    {H : Fin (p + q) → ℝ} (hReg : IsRegularTorus p q H) :
    weylDenom p q H * eigendist p q lam H = weylNum p q lam H ∧
      ‖weylDenom p q H * eigendist p q lam H‖ ≤ (p.factorial * q.factorial : ℝ) := by
  have hmul : weylDenom p q H * eigendist p q lam H = weylNum p q lam H :=
    mul_div_cancel₀ (weylNum p q lam H) ((isRegularTorus_weylDenom p q H).2.1 hReg)
  refine ⟨hmul, ?_⟩
  rw [hmul]
  unfold weylNum
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q),
      ‖(compactSign p q w : ℂ) *
        fourierMode (p + q) (permAct (compactWeylEmb p q w) lam) H‖ = 1 := fun w ↦ by
    rw [norm_mul, (units_int_complex (compactSign p q w)).2.2.1,
      (fourierMode_props (p + q) _ 0 H).1, one_mul]
  rw [Finset.sum_congr rfl fun w _ ↦ hterm w, Finset.sum_const, Finset.card_univ,
    (weyl_chamber_mul_card p q).1]
  simp
/-- Regularity preservation, numerator skew-symmetry, and $W_K$-invariance on $T^{\mathrm{reg}}$. -/
theorem eigendist_compact_inv (p q : ℕ) (lam : Fin (p + q) → ℤ)
    (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q))
    {H : Fin (p + q) → ℝ} (hReg : IsRegularTorus p q H) :
    IsRegularTorus p q (permAct (compactWeylEmb p q w) H) ∧
      weylNum p q lam (permAct (compactWeylEmb p q w) H) =
        (compactSign p q w : ℂ) * weylNum p q lam H ∧
      eigendist p q lam (permAct (compactWeylEmb p q w) H) = eigendist p q lam H := by
  let H' := permAct (compactWeylEmb p q w) H
  have hnum : weylNum p q lam H' = (compactSign p q w : ℂ) * weylNum p q lam H := by
    unfold weylNum
    rw [← mul_assoc, mul_comm (compactSign p q w : ℂ), mul_assoc]
    congr 1
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft w)
      (fun u ↦ (compactSign p q u : ℂ) *
        fourierMode (p + q) (permAct (compactWeylEmb p q u) lam) H')]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    change (compactSign p q (w * v) : ℂ) *
        fourierMode (p + q) (permAct (compactWeylEmb p q (w * v)) lam) H' = _
    have hmode : fourierMode (p + q) (permAct (compactWeylEmb p q (w * v)) lam) H' =
        fourierMode (p + q) (permAct (compactWeylEmb p q v) lam) H := by
      unfold fourierMode
      congr 2
      rw [map_mul, (permAct_one_mul _ _ _).2]
      exact Equiv.sum_comp (compactWeylEmb p q w)⁻¹
        (fun j ↦ ((permAct (compactWeylEmb p q v) lam j : ℤ) : ℂ) * (H j : ℂ))
    rw [(compactSign_props p q w v).2.1, Units.val_mul, Int.cast_mul, hmode, mul_assoc]
  refine ⟨(regularTorus_open_and_perm p q _ H).2.2.2 hReg, hnum, ?_⟩
  unfold eigendist
  rw [hnum, weylDenom_permAct, (compactSign_props p q w 1).1]
  exact mul_div_mul_left _ _ (units_int_complex (compactSign p q w)).2.2.2
/-- Coordinate partial derivative $\frac{\partial F}{\partial H_j}(H)$ via `deriv`. -/
noncomputable def coordDeriv (n : ℕ) (j : Fin n) (F : (Fin n → ℝ) → ℂ) (H : Fin n → ℝ) : ℂ :=
  deriv (fun t : ℝ ↦ F (Function.update H j t)) (H j)
/-- Negative torus Laplacian $-\sum_{j=0}^{n-1} \frac{\partial^2 F}{\partial H_j^2}(H)$. -/
noncomputable def torusLaplacian (n : ℕ) (F : (Fin n → ℝ) → ℂ) (H : Fin n → ℝ) : ℂ :=
  - ∑ j : Fin n, coordDeriv n j (coordDeriv n j F) H
private theorem coordDeriv_sum_fourier {n : ℕ} {ι : Type*} [Fintype ι]
    (c : ℂ) (a : ι → ℂ) (mu : ι → Fin n → ℤ) (j : Fin n) (H : Fin n → ℝ) :
    coordDeriv n j (fun H' ↦ c * ∑ i : ι, a i * fourierMode n (mu i) H') H =
      c * ∑ i : ι, (a i * (Complex.I * (mu i j : ℂ))) * fourierMode n (mu i) H := by
  unfold coordDeriv
  have hmode : ∀ i : ι, HasDerivAt (fun s : ℝ ↦ fourierMode n (mu i) (Function.update H j s))
      ((Complex.I * (mu i j : ℂ)) * fourierMode n (mu i) H) (H j) := fun i ↦ by
    let rest := Complex.exp (Complex.I * ∑ k ∈ Finset.univ.erase j, (mu i k : ℂ) * (H k : ℂ))
    have hsplit : ∀ s : ℝ, fourierMode n (mu i) (Function.update H j s) =
        Complex.exp (Complex.I * (mu i j : ℂ) * (s : ℂ)) * rest := fun s ↦ by
      unfold fourierMode
      rw [← Complex.exp_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self,
        Finset.sum_congr rfl fun k hk ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
      exact congrArg Complex.exp (by ring)
    have hd := (((hasDerivAt_id' (H j)).ofReal_comp.const_mul
      (Complex.I * (mu i j : ℂ))).cexp).mul_const rest
    have heq : (Complex.exp (Complex.I * (mu i j : ℂ) * (H j : ℂ)) *
        (Complex.I * (mu i j : ℂ) * (1 : ℝ))) * rest =
        (Complex.I * (mu i j : ℂ)) * fourierMode n (mu i) H := by
      have h0 := hsplit (H j)
      rw [Function.update_eq_self] at h0
      rw [h0]
      push_cast
      ring
    exact (heq ▸ hd).congr_of_eventuallyEq (Filter.Eventually.of_forall hsplit)
  rw [((HasDerivAt.fun_sum fun i _ ↦ (hmode i).const_mul (a i)).const_mul c).deriv]
  exact congrArg (c * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
private theorem coordDeriv_congr_on_open {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {F G : (Fin n → ℝ) → ℂ} (hEq : ∀ H' ∈ U, F H' = G H') (j : Fin n) {H : Fin n → ℝ} (hH : H ∈ U) :
    coordDeriv n j F H = coordDeriv n j G H := by
  unfold coordDeriv
  have hcont : Continuous (fun s : ℝ ↦ Function.update H j s) := continuous_pi fun k ↦ by
    by_cases hkj : k = j
    · subst hkj
      simpa using continuous_id'
    · simp [Function.update_of_ne hkj, continuous_const]
  have hmem : H j ∈ (fun s : ℝ ↦ Function.update H j s) ⁻¹' U := by
    simpa [Function.update_eq_self] using hH
  have hev : (fun s : ℝ ↦ F (Function.update H j s)) =ᶠ[nhds (H j)]
      (fun s : ℝ ↦ G (Function.update H j s)) :=
    Filter.eventually_of_mem ((hU.preimage hcont).mem_nhds hmem) fun _ hs ↦ hEq _ hs
  exact hev.deriv_eq
/-- Radial Casimir / torus Laplacian eigenvalue identity on $T^{\mathrm{reg}}$. -/
theorem torusLaplacian_eigendist (p q : ℕ) (lam : Fin (p + q) → ℤ)
    {H : Fin (p + q) → ℝ} (hReg : IsRegularTorus p q H) :
    torusLaplacian (p + q) (weylNum p q lam) H =
        (∑ j : Fin (p + q), (lam j : ℂ) ^ 2) * weylNum p q lam H ∧
      torusLaplacian (p + q) (fun H' ↦ weylDenom p q H' * eigendist p q lam H') H =
        (∑ j : Fin (p + q), (lam j : ℂ) ^ 2) * (weylDenom p q H * eigendist p q lam H) := by
  let act (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) := permAct (compactWeylEmb p q w) lam
  have hnum : ∀ H' : Fin (p + q) → ℝ, torusLaplacian (p + q) (weylNum p q lam) H' =
      (∑ j : Fin (p + q), (lam j : ℂ) ^ 2) * weylNum p q lam H' := fun H' ↦ by
    unfold torusLaplacian
    have hd2 : ∀ j : Fin (p + q), coordDeriv (p + q) j (coordDeriv (p + q) j (weylNum p q lam)) H' =
        (-1 : ℂ) ^ (p * q) * ∑ w, (-(((act w j : ℤ) : ℂ) ^ 2)) *
          ((compactSign p q w : ℂ) * fourierMode (p + q) (act w) H') := fun j ↦ by
      rw [show coordDeriv (p + q) j (weylNum p q lam) = fun K ↦ (-1 : ℂ) ^ (p * q) *
          ∑ w, ((compactSign p q w : ℂ) * (Complex.I * (act w j : ℂ))) *
            fourierMode (p + q) (act w) K from
          funext fun K ↦ coordDeriv_sum_fourier _ _ act j K, coordDeriv_sum_fourier]
      exact congrArg ((-1 : ℂ) ^ (p * q) * ·) (Finset.sum_congr rfl fun w _ ↦ by
        linear_combination ((compactSign p q w : ℂ) * ((act w j : ℂ) ^ 2) *
          fourierMode (p + q) (act w) H') * Complex.I_sq)
    rw [Finset.sum_congr rfl fun j _ ↦ hd2 j, ← Finset.mul_sum, Finset.sum_comm]
    unfold weylNum
    rw [show (∑ w, ∑ j : Fin (p + q), (-(((act w j : ℤ) : ℂ) ^ 2)) *
        ((compactSign p q w : ℂ) * fourierMode (p + q) (act w) H')) =
        -(∑ j : Fin (p + q), (lam j : ℂ) ^ 2) *
          ∑ w, (compactSign p q w : ℂ) * fourierMode (p + q) (act w) H' by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Equiv.sum_comp (compactWeylEmb p q w)⁻¹ (fun j ↦ (lam j : ℂ) ^ 2),
        ← Finset.sum_neg_distrib, Finset.sum_mul]
      rfl]
    ring
  refine ⟨hnum H, ?_⟩
  have hU : IsOpen {H' | IsRegularTorus p q H'} := (regularTorus_open_and_perm p q 1 H).2.1
  have hG : ∀ H' ∈ {H' | IsRegularTorus p q H'},
      weylDenom p q H' * eigendist p q lam H' = weylNum p q lam H' :=
    fun _ hH' ↦ (eigendist_mul_and_bound p q lam hH').1
  have hlap : torusLaplacian (p + q) (fun H' ↦ weylDenom p q H' * eigendist p q lam H') H =
      torusLaplacian (p + q) (weylNum p q lam) H :=
    congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ coordDeriv_congr_on_open hU
      (fun _ hH' ↦ coordDeriv_congr_on_open hU hG j hH') j hReg)
  rw [hlap, hnum H, (eigendist_mul_and_bound p q lam hReg).1]

/-! ### Torus Fourier Pairing, Schur Orthogonality, and Chamber Linear Independence -/

/-- Fundamental angular torus cube $[0, 2\pi]^n \subseteq \mathbb{R}^n$. -/
noncomputable def torusBox (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun _ : Fin n ↦ Set.Icc 0 (2 * Real.pi))
/-- Normalized Haar torus integral $\frac{1}{(2\pi)^n} \int_{[0, 2\pi]^n} F(H)\,dH$. -/
noncomputable def torusIntegral (n : ℕ) (F : (Fin n → ℝ) → ℂ) : ℂ :=
  (((2 * Real.pi) ^ n : ℝ) : ℂ)⁻¹ * ∫ H in torusBox n, F H
private theorem measurable_and_compact_torusBox (n : ℕ) :
    MeasurableSet (torusBox n) ∧ IsCompact (torusBox n) :=
  ⟨MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc, isCompact_univ_pi fun _ ↦ isCompact_Icc⟩
private theorem continuous_fourierMode (n : ℕ) (mu : Fin n → ℤ) :
    Continuous (fourierMode n mu) := by
  unfold fourierMode
  fun_prop
private theorem torusIntegral_sum_cont {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ℝ) → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun H ↦ ∑ i ∈ s, f i H) ∧
      torusIntegral n (fun H ↦ ∑ i ∈ s, f i H) = ∑ i ∈ s, torusIntegral n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨continuous_const, by simp [torusIntegral]⟩
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_c, hs_eq⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun H ↦ ∑ i ∈ insert a s, f i H) = fun H ↦ f a H + ∑ i ∈ s, f i H :=
      funext fun _ ↦ Finset.sum_insert ha
    have ha_i : MeasureTheory.IntegrableOn (f a) (torusBox n) MeasureTheory.volume :=
      ContinuousOn.integrableOn_compact (measurable_and_compact_torusBox n).2 hfa.continuousOn
    have hs_i : MeasureTheory.IntegrableOn (fun H ↦ ∑ i ∈ s, f i H)
        (torusBox n) MeasureTheory.volume :=
      ContinuousOn.integrableOn_compact (measurable_and_compact_torusBox n).2 hs_c.continuousOn
    refine ⟨hfun ▸ hfa.add hs_c, ?_⟩
    rw [hfun]
    unfold torusIntegral at hs_eq ⊢
    rw [MeasureTheory.integral_add ha_i hs_i, Finset.sum_insert ha, mul_add, hs_eq]
private theorem setIntegral_torusBox_prod (n : ℕ) (f : Fin n → ℝ → ℂ) :
    (∫ H in torusBox n, ∏ j : Fin n, f j (H j)) =
      ∏ j : Fin n, ∫ x in (0 : ℝ)..(2 * Real.pi), f j x := by
  classical
  have hind : (torusBox n).indicator (fun H : Fin n → ℝ ↦ ∏ j : Fin n, f j (H j)) =
      fun H ↦ ∏ j : Fin n, (Set.Icc 0 (2 * Real.pi)).indicator (f j) (H j) := funext fun H ↦ by
    by_cases hH : H ∈ torusBox n
    · rw [Set.indicator_of_mem hH]
      exact Finset.prod_congr rfl fun j _ ↦
        (Set.indicator_of_mem (hH j (Set.mem_univ j)) (f j)).symm
    · simp only [Set.indicator_apply, hH, ↓reduceIte]
      unfold torusBox at hH
      simp only [Set.mem_univ_pi, not_forall] at hH
      rcases hH with ⟨j, hj⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
  rw [← MeasureTheory.integral_indicator (measurable_and_compact_torusBox n).1, hind,
    MeasureTheory.integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun _ _ ↦ ?_
  rw [MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
/-- Orthogonality of exponential lattice modes on $[0, 2\pi]^n$. -/
theorem torusIntegral_fourierMode (n : ℕ) (mu nu : Fin n → ℤ) :
    torusIntegral n (fourierMode n (mu - nu)) = if mu = nu then 1 else 0 := by
  have h1d : ∀ m : ℤ, (∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := fun m ↦ by
    by_cases hm : m = 0
    · subst hm
      simp [Complex.real_smul]
    · simp only [hm, ↓reduceIte]
      rw [integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 hm)),
        show Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast
                                                       ring,
        Complex.exp_int_mul_two_pi_mul_I]
      simp
  let g : Fin n → ℝ → ℂ := fun j x ↦ Complex.exp (Complex.I * ((mu - nu) j : ℂ) * (x : ℂ))
  have hfac : fourierMode n (mu - nu) = fun H ↦ ∏ j : Fin n, g j (H j) := funext fun H ↦ by
    unfold fourierMode
    dsimp [g]
    rw [Finset.mul_sum, Complex.exp_sum]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring_nf
  unfold torusIntegral
  rw [hfac, setIntegral_torusBox_prod n g]
  by_cases hEq : mu = nu
  · subst hEq
    simp only [g, ↓reduceIte, sub_self, Pi.zero_apply, h1d 0, Finset.prod_const, Finset.card_fin]
    have hpi : (((2 * Real.pi) ^ n : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero n (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    push_cast at hpi ⊢
    exact inv_mul_cancel₀ hpi
  · simp only [hEq, ↓reduceIte]
    have hex : ∃ j : Fin n, mu j - nu j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hEq (funext fun j ↦ sub_eq_zero.1 (hall j))
    rcases hex with ⟨j, hj⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by dsimp [g]
                                                    rw [h1d (mu j - nu j)]
                                                    simp [hj]), mul_zero]
private theorem torusIntegral_const_mul (n : ℕ) (c : ℂ) (F : (Fin n → ℝ) → ℂ) :
    torusIntegral n (fun H ↦ c * F H) = c * torusIntegral n F := by
  unfold torusIntegral
  rw [MeasureTheory.integral_const_mul]
  ring
/-- The singular root-wall complement in $\mathbb{R}^{p+q}$ has Lebesgue measure zero. -/
theorem volume_singularTorus_zero (p q : ℕ) :
    MeasureTheory.volume {H : Fin (p + q) → ℝ | ¬ IsRegularTorus p q H} = 0 := by
  let wall (j k : Fin (p + q)) (m : ℤ) : Set (Fin (p + q) → ℝ) :=
    {H | H j - H k = (m : ℝ) * (2 * Real.pi)}
  have hwall : ∀ (j k : Fin (p + q)), j ≠ k → ∀ m : ℤ,
      MeasureTheory.volume (wall j k m) = 0 := fun j k hjk m ↦ by
    let L : (Fin (p + q) → ℝ) →ₗ[ℝ] ℝ :=
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin (p + q) ↦ ℝ) j -
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin (p + q) ↦ ℝ) k
    have hK_ne : LinearMap.ker L ≠ ⊤ := fun htop ↦ by
      have hmem : Function.update (0 : Fin (p + q) → ℝ) j 1 ∈ LinearMap.ker L :=
        htop.symm ▸ trivial
      rw [LinearMap.mem_ker] at hmem
      simp [L, Function.update_of_ne hjk.symm] at hmem
    let v₀ := Function.update (0 : Fin (p + q) → ℝ) j ((m : ℝ) * (2 * Real.pi))
    have hpre : wall j k m = (· + (-v₀)) ⁻¹' (LinearMap.ker L : Set (Fin (p + q) → ℝ)) := by
      ext H
      change H j - H k = (m : ℝ) * (2 * Real.pi) ↔ (H + -v₀) ∈ LinearMap.ker L
      rw [LinearMap.mem_ker]
      simp only [L, LinearMap.sub_apply, LinearMap.proj_apply, Pi.add_apply, Pi.neg_apply,
        v₀, Function.update_self, Function.update_of_ne hjk.symm, Pi.zero_apply, neg_zero, add_zero]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hpre, MeasureTheory.measure_preimage_add_right]
    exact MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _ hK_ne
  have hsub : {H : Fin (p + q) → ℝ | ¬ IsRegularTorus p q H} ⊆
      ⋃ j : Fin (p + q), ⋃ k : Fin (p + q), ⋃ (_ : j ≠ k), ⋃ m : ℤ, wall j k m := fun H hH ↦ by
    rw [Set.mem_ofPred_eq] at hH
    unfold IsRegularTorus at hH
    push Not at hH
    rcases hH with ⟨j, k, hjk, hexp⟩
    rcases Complex.exp_eq_exp_iff_exists_int.1 hexp with ⟨m, hm⟩
    have hre : Complex.I * (((H j - H k - (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) = 0 := by
      push_cast
      linear_combination hm
    have hreal := Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 hre).resolve_left Complex.I_ne_zero)
    exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨hjk,
      Set.mem_iUnion.2 ⟨m, sub_eq_zero.1 hreal⟩⟩⟩⟩
  exact MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_iUnion_null fun j ↦
    MeasureTheory.measure_iUnion_null fun k ↦ MeasureTheory.measure_iUnion_null fun hjk ↦
      MeasureTheory.measure_iUnion_null fun m ↦ hwall j k hjk m)
/-- Normalized Weyl-Haar elliptic character pairing on $[0, 2\pi]^{p+q}$. -/
noncomputable def ellipticPairing (p q : ℕ) (F G : (Fin (p + q) → ℝ) → ℂ) : ℂ :=
  ((p.factorial * q.factorial : ℕ) : ℂ)⁻¹ *
    torusIntegral (p + q) (fun H ↦ F H * star (G H) * (‖weylDenom p q H‖ ^ 2 : ℂ))
private theorem ellipticPairing_eq_num_sum (p q : ℕ) (lam lam' : Fin (p + q) → ℤ) :
    ellipticPairing p q (eigendist p q lam) (eigendist p q lam') =
      ((p.factorial * q.factorial : ℕ) : ℂ)⁻¹ *
        torusIntegral (p + q) (fun H ↦ weylNum p q lam H * star (weylNum p q lam' H)) ∧
      torusIntegral (p + q) (fun H ↦ weylNum p q lam H * star (weylNum p q lam' H)) =
        ∑ w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q),
          ∑ w' : Equiv.Perm (Fin p) × Equiv.Perm (Fin q),
            ((compactSign p q w : ℂ) * (compactSign p q w' : ℂ)) *
              if permAct (compactWeylEmb p q w) lam =
                permAct (compactWeylEmb p q w') lam' then 1 else 0 := by
  have hae : ∀ᵐ H ∂MeasureTheory.volume,
      eigendist p q lam H * star (eigendist p q lam' H) * (‖weylDenom p q H‖ ^ 2 : ℂ) =
        weylNum p q lam H * star (weylNum p q lam' H) := by
    have hreg : ∀ᵐ H ∂MeasureTheory.volume, IsRegularTorus p q H := by
      rw [MeasureTheory.ae_iff]
      exact volume_singularTorus_zero p q
    refine hreg.mono fun H hR ↦ ?_
    have hne : weylDenom p q H ≠ 0 := (isRegularTorus_weylDenom p q H).2.1 hR
    have hconj : (‖weylDenom p q H‖ ^ 2 : ℂ) = weylDenom p q H * star (weylDenom p q H) := by
      change (‖weylDenom p q H‖ ^ 2 : ℂ) = weylDenom p q H * (starRingEnd ℂ) (weylDenom p q H)
      rw [Complex.mul_conj]
      exact_mod_cast (Complex.normSq_eq_norm_sq (weylDenom p q H)).symm
    unfold eigendist
    rw [star_div₀, hconj, show (weylNum p q lam H / weylDenom p q H) *
        (star (weylNum p q lam' H) / star (weylDenom p q H)) *
        (weylDenom p q H * star (weylDenom p q H)) =
        (weylDenom p q H * (weylNum p q lam H / weylDenom p q H)) *
        (star (weylDenom p q H) * (star (weylNum p q lam' H) / star (weylDenom p q H))) by ring,
      mul_div_cancel₀ _ hne, mul_div_cancel₀ _ (star_ne_zero.2 hne)]
  refine ⟨by unfold ellipticPairing torusIntegral
             congr 2
             exact MeasureTheory.setIntegral_congr_ae (measurable_and_compact_torusBox (p + q)).1
               (hae.mono fun _ h _ ↦ h), ?_⟩
  let diff (w w' : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :=
    permAct (compactWeylEmb p q w) lam - permAct (compactWeylEmb p q w') lam'
  have hexpand : (fun H ↦ weylNum p q lam H * star (weylNum p q lam' H)) =
      fun H ↦ ∑ w, ∑ w', ((compactSign p q w : ℂ) * (compactSign p q w' : ℂ)) *
        fourierMode (p + q) (diff w w') H := funext fun H ↦ by
    unfold weylNum
    have hpq : (-1 : ℂ) ^ (p * q) * star ((-1 : ℂ) ^ (p * q)) = 1 := by
      rw [star_pow, star_neg, star_one, ← mul_pow]
      norm_num
    rw [star_mul', mul_mul_mul_comm, hpq, one_mul, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    rw [star_mul', (units_int_complex (compactSign p q w')).2.1,
      (fourierMode_props (p + q) _ 0 H).2.1, mul_mul_mul_comm,
      (fourierMode_props (p + q) _ _ H).2.2.1, ← sub_eq_add_neg]
  have hcont : ∀ w w', Continuous (fun H ↦
      ((compactSign p q w : ℂ) * (compactSign p q w' : ℂ)) * fourierMode (p + q) (diff w w') H) :=
    fun _ _ ↦ continuous_const.mul (continuous_fourierMode (p + q) _)
  rw [hexpand, (torusIntegral_sum_cont _ _ fun w _ ↦
    (torusIntegral_sum_cont _ _ fun w' _ ↦ hcont w w').1).2]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [(torusIntegral_sum_cont _ _ fun w' _ ↦ hcont w w').2]
  refine Finset.sum_congr rfl fun w' _ ↦ ?_
  rw [torusIntegral_const_mul, torusIntegral_fourierMode]
/-- Harish-Chandra's Schur orthogonality theorem: $\langle \Theta_{\pi_\lambda},
\Theta_{\pi_{\lambda'}} \rangle = \delta_{\lambda, \lambda'}$ for regular $K$-dominant weights. -/
theorem schur_orthogonality (p q : ℕ) {lam lam' : Fin (p + q) → ℤ}
    (hLam : IsChamberWeight p q lam) (hLam' : IsChamberWeight p q lam') :
    ellipticPairing p q (eigendist p q lam) (eigendist p q lam') =
      if lam = lam' then 1 else 0 := by
  classical
  rw [(ellipticPairing_eq_num_sum p q lam lam').1, (ellipticPairing_eq_num_sum p q lam lam').2]
  have hsimp : ∀ w w' : Equiv.Perm (Fin p) × Equiv.Perm (Fin q),
      ((compactSign p q w : ℂ) * (compactSign p q w' : ℂ)) *
        (if permAct (compactWeylEmb p q w) lam =
          permAct (compactWeylEmb p q w') lam' then (1 : ℂ) else 0) =
        if lam = lam' ∧ w = w' then 1 else 0 := fun w w' ↦ by
    have hiff := chamberWeight_kOrbit_iff p q hLam hLam' (w := w) (w' := w')
    by_cases h : lam = lam' ∧ w = w'
    · rcases h with ⟨rfl, rfl⟩
      simp [(compactSign_props p q w w).2.2]
    · simp [mt hiff.1 h, h]
  rw [Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun w' _ ↦ hsimp w w']
  by_cases hEq : lam = lam'
  · subst hEq
    simp only [true_and, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ,
      Finset.sum_const, Finset.card_univ, (weyl_chamber_mul_card p q).1, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀
      (by exact_mod_cast mul_ne_zero (Nat.factorial_ne_zero p) (Nat.factorial_ne_zero q))
  · simp [hEq]
/-- Linear independence over $\mathbb{C}$ of $\{\Theta_{\pi_\lambda}|_{T^{\mathrm{reg}}}\}$
across all regular $K$-dominant parameters and across all $\binom{p+q}{p}$ orbit chambers. -/
theorem linearIndepOn_chambers (p q : ℕ) {lam₀ : Fin (p + q) → ℤ} (hAnti : StrictAnti lam₀) :
    LinearIndepOn ℂ
      (fun (lam : Fin (p + q) → ℤ) (H : {H // IsRegularTorus p q H}) ↦ eigendist p q lam H.1)
      {lam | IsChamberWeight p q lam} ∧
      LinearIndepOn ℂ (eigendist p q) (chambersOfOrbit p q lam₀ : Set (Fin (p + q) → ℤ)) := by
  have hreg : LinearIndepOn ℂ
      (fun (lam : Fin (p + q) → ℤ) (H : {H // IsRegularTorus p q H}) ↦ eigendist p q lam H.1)
      {lam | IsChamberWeight p q lam} := by
    rw [linearIndepOn_iff']
    intro t c ht hcomb mu hmu
    have hae : ∀ᵐ H ∂MeasureTheory.volume, IsRegularTorus p q H := by
      rw [MeasureTheory.ae_iff]
      exact volume_singularTorus_zero p q
    have hzero_ae : ∀ᵐ H ∂MeasureTheory.volume,
        (∑ lam ∈ t, c lam * (weylNum p q lam H * star (weylNum p q mu H))) = 0 :=
      hae.mono fun H hReg ↦ by
        have hval := congrFun hcomb ⟨H, hReg⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
        calc
          (∑ lam ∈ t, c lam * (weylNum p q lam H * star (weylNum p q mu H)))
            = ∑ lam ∈ t, c lam * ((weylDenom p q H * eigendist p q lam H) *
                star (weylNum p q mu H)) := Finset.sum_congr rfl fun lam _ ↦ by
                rw [(eigendist_mul_and_bound p q lam hReg).1]
          _ = weylDenom p q H * (∑ lam ∈ t, c lam * eigendist p q lam H) *
                star (weylNum p q mu H) := by
                rw [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 0 := by rw [hval, mul_zero, zero_mul]
    have hint0 : ((p.factorial * q.factorial : ℕ) : ℂ)⁻¹ * torusIntegral (p + q)
        (fun H ↦ ∑ lam ∈ t, c lam * (weylNum p q lam H * star (weylNum p q mu H))) = 0 := by
      unfold torusIntegral
      rw [MeasureTheory.setIntegral_congr_ae (measurable_and_compact_torusBox (p + q)).1
        (hzero_ae.mono fun _ h _ ↦ h), MeasureTheory.integral_zero, mul_zero, mul_zero]
    have hcont : ∀ lam ∈ t, Continuous
        (fun H ↦ c lam * (weylNum p q lam H * star (weylNum p q mu H))) := fun _ _ ↦ by
      unfold weylNum fourierMode
      fun_prop
    rw [(torusIntegral_sum_cont t _ hcont).2, Finset.mul_sum] at hint0
    have hcongr : ∀ lam ∈ t, ((p.factorial * q.factorial : ℕ) : ℂ)⁻¹ *
        torusIntegral (p + q) (fun H ↦ c lam * (weylNum p q lam H * star (weylNum p q mu H))) =
        if lam = mu then c mu else 0 := fun lam hlam ↦ by
      rw [torusIntegral_const_mul, ← mul_assoc, mul_comm _ (c lam), mul_assoc,
        ← (ellipticPairing_eq_num_sum p q lam mu).1, schur_orthogonality p q (ht hlam) (ht hmu)]
      by_cases h : lam = mu
      · subst h
        simp
      · simp [h]
    rw [Finset.sum_congr rfl hcongr] at hint0
    simpa [hmu] using hint0
  refine ⟨hreg, ?_⟩
  rw [linearIndepOn_iff']
  intro t c ht hcomb
  exact linearIndepOn_iff'.1 hreg t c
    (fun lam hl ↦ ((card_chambersOfOrbit p q hAnti).2 lam (ht hl)).1)
    (funext fun H ↦ by simpa using congrFun hcomb H.1)

/-! ### Ground Realizations on $U(1, 1)$ and $U(2, 1)$ and Sharpness Counterexamples -/

/-- Explicit regular Cartan angle $H = (0, \pi)$ for $U(1, 1)$. -/
noncomputable def u11RegAngle : Fin (1 + 1) → ℝ := ![0, Real.pi]
/-- Holomorphic discrete-series chamber $\lambda_{\mathrm{hol}} = (1, 0)$ of $U(1, 1)$. -/
def u11HoloChamber : EllipticChamber := ⟨1, 1, ![1, 0]⟩
/-- Antiholomorphic discrete-series chamber $\lambda_{\mathrm{anti}} = (0, 1)$ of $U(1, 1)$. -/
def u11AntiChamber : EllipticChamber := ⟨1, 1, ![0, 1]⟩
private theorem weylDenom_u11_eval : weylDenom 1 1 u11RegAngle = -2 * Complex.I ∧
    ∀ lam H, weylNum 1 1 lam H = - fourierMode 2 lam H := by
  refine ⟨?_, fun lam H ↦ ?_⟩
  · unfold weylDenom u11RegAngle rootFactor
    rw [Fin.prod_univ_two, show Finset.Ioi (0 : Fin 2) = {1} by decide,
      show Finset.Ioi (1 : Fin 2) = ∅ by decide]
    simp only [Finset.prod_singleton, Finset.prod_empty, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, Complex.ofReal_neg]
    have h1 : Complex.I * -(Real.pi : ℂ) / 2 = -((Real.pi : ℂ) / 2) * Complex.I := by ring
    have h2 : -Complex.I * -(Real.pi : ℂ) / 2 = ((Real.pi : ℂ) / 2) * Complex.I := by ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  · unfold weylNum
    rw [Finset.sum_eq_single 1
      (fun _ _ hw ↦ False.elim (hw (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))))
      (by simp)]
    have hsgn : compactSign 1 1 1 = 1 := rfl
    rw [hsgn, map_one, (permAct_one_mul 1 1 lam).1]
    norm_num
/-- Ground verification of all `EllipticChamber` structure fields, chamber invariants,
regularity predicates, and torus unitarity on $U(1, 1)$. -/
theorem u11_torus_and_fields :
    IsRegularTorus 1 1 u11RegAngle ∧ IsIndefiniteUnitary 1 1 (torusMatrix 1 1 u11RegAngle) ∧
      IsRegularChamber u11HoloChamber ∧
      u11HoloChamber.posRank + u11HoloChamber.negRank + chamberCount u11HoloChamber = 4 := by
  have hne : weylDenom 1 1 u11RegAngle ≠ 0 := by
    rw [weylDenom_u11_eval.1]
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact ⟨(isRegularTorus_weylDenom 1 1 u11RegAngle).2.2 hne,
    (torusMatrix_unitary 1 1 u11RegAngle).2,
    ⟨Nat.one_pos, Nat.one_pos, decide_chamberWeight (by decide)⟩, by decide⟩
/-- Exact Weyl denominator and holomorphic/antiholomorphic character values on $U(1, 1)$. -/
theorem u11_character_values :
    weylDenom 1 1 u11RegAngle = -2 * Complex.I ∧
      character u11HoloChamber u11RegAngle = -Complex.I / 2 ∧
      character u11AntiChamber u11RegAngle = Complex.I / 2 ∧
      casimirShift u11HoloChamber = 1 := by
  have hne : (-2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have ht0 : torusDiag 2 u11RegAngle 0 = 1 := by simp [torusDiag, u11RegAngle]
  have ht1 : torusDiag 2 u11RegAngle 1 = -1 := by
    unfold torusDiag u11RegAngle
    dsimp
    rw [mul_comm Complex.I, Complex.exp_pi_mul_I]
  refine ⟨weylDenom_u11_eval.1, ?_, ?_, ?_⟩
  · unfold character u11HoloChamber eigendist
    dsimp
    rw [weylDenom_u11_eval.1, weylDenom_u11_eval.2, (fourierMode_props 2 _ 0 _).2.2.2,
      Fin.prod_univ_two, ht0, ht1, div_eq_iff hne]
    norm_num [Complex.ext_iff]
  · unfold character u11AntiChamber eigendist
    dsimp
    rw [weylDenom_u11_eval.1, weylDenom_u11_eval.2, (fourierMode_props 2 _ 0 _).2.2.2,
      Fin.prod_univ_two, ht0, ht1, div_eq_iff hne]
    norm_num [Complex.ext_iff]
  · unfold casimirShift u11HoloChamber
    dsimp
    rw [Fin.sum_univ_two]
    norm_num
/-- Explicit regular Cartan angle $H = (0, \pi/2, \pi)$ for $U(2, 1)$. -/
noncomputable def u21RegAngle : Fin (2 + 1) → ℝ := ![0, Real.pi / 2, Real.pi]
/-- Holomorphic discrete-series chamber $\lambda_{\mathrm{hol}} = (1, 0, -1)$ of $U(2, 1)$. -/
def u21HoloChamber : EllipticChamber := ⟨2, 1, ![1, 0, -1]⟩
/-- Middle non-holomorphic chamber $\lambda_{\mathrm{mid}} = (1, -1, 0)$ of $U(2, 1)$. -/
def u21MidChamber : EllipticChamber := ⟨2, 1, ![1, -1, 0]⟩
/-- Antiholomorphic chamber $\lambda_{\mathrm{anti}} = (0, -1, 1)$ of $U(2, 1)$. -/
def u21AntiChamber : EllipticChamber := ⟨2, 1, ![0, -1, 1]⟩
private theorem weylNum_two_one (lam : Fin (2 + 1) → ℤ) (H : Fin (2 + 1) → ℝ) :
    weylNum 2 1 lam H = fourierMode 3 lam H - fourierMode 3 ![lam 1, lam 0, lam 2] H := by
  unfold weylNum
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [Fintype.sum_prod_type, show (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {1, Equiv.swap 0 1} from (Finset.eq_univ_of_card _ (Finset.card_pair hne)).symm,
    Finset.sum_pair hne,
    Finset.sum_eq_single default (fun _ _ hw ↦ False.elim (hw (Subsingleton.elim _ _))) (by simp),
    Finset.sum_eq_single default (fun _ _ hw ↦ False.elim (hw (Subsingleton.elim _ _))) (by simp),
    show compactSign 2 1 (1, default) = 1 from rfl,
    show compactSign 2 1 (Equiv.swap 0 1, default) = -1 by
      unfold compactSign
      rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
      rfl,
    show permAct (compactWeylEmb 2 1 (1, default)) lam = lam by
      change permAct (compactWeylEmb 2 1 1) lam = lam
      rw [map_one, (permAct_one_mul 1 1 lam).1]]
  have hinv : (compactWeylEmb 2 1 (Equiv.swap 0 1, default))⁻¹ =
      compactWeylEmb 2 1 (Equiv.swap 0 1, default) := by
    rw [← map_inv]
    exact congrArg (compactWeylEmb 2 1) (Prod.ext (by simp) inv_one)
  have hp2 : permAct (compactWeylEmb 2 1 (Equiv.swap 0 1, default)) lam =
      ![lam 1, lam 0, lam 2] := funext fun j ↦ by
    fin_cases j
    · change lam ((compactWeylEmb 2 1 (Equiv.swap 0 1, default))⁻¹ (Fin.castAdd 1 0)) = lam 1
      rw [hinv, compactWeylEmb_left]
      rfl
    · change lam ((compactWeylEmb 2 1 (Equiv.swap 0 1, default))⁻¹ (Fin.castAdd 1 1)) = lam 0
      rw [hinv, compactWeylEmb_left]
      rfl
    · change lam ((compactWeylEmb 2 1 (Equiv.swap 0 1, default))⁻¹ (Fin.natAdd 2 0)) = lam 2
      rw [hinv, compactWeylEmb_right]
      rfl
  rw [hp2]
  norm_num
  ring
private theorem u21_torusDiag_and_denom :
    torusDiag 3 u21RegAngle 0 = 1 ∧ torusDiag 3 u21RegAngle 1 = Complex.I ∧
      torusDiag 3 u21RegAngle 2 = -1 ∧ weylDenom 2 1 u21RegAngle = 4 * Complex.I := by
  have ht0 : torusDiag 3 u21RegAngle 0 = 1 := by simp [torusDiag, u21RegAngle]
  have ht1 : torusDiag 3 u21RegAngle 1 = Complex.I := by
    unfold torusDiag u21RegAngle
    dsimp
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, mul_comm Complex.I, Complex.exp_mul_I,
      Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  have ht2 : torusDiag 3 u21RegAngle 2 = -1 := by
    unfold torusDiag u21RegAngle
    dsimp
    rw [mul_comm Complex.I, Complex.exp_pi_mul_I]
  refine ⟨ht0, ht1, ht2, ?_⟩
  rw [weylDenom_eq_phase_mul_revDet, rev_vandermonde_det, Fin.prod_univ_three, Fin.sum_univ_three,
    show Finset.Ioi (0 : Fin 3) = {1, 2} by decide,
    show Finset.Ioi (1 : Fin 3) = {2} by decide, show Finset.Ioi (2 : Fin 3) = ∅ by decide]
  simp only [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), Finset.prod_singleton,
    Finset.prod_empty, ht0, ht1, ht2]
  have hexp : Complex.exp (-Complex.I * (((2 + 1 : ℂ) - 1) / 2) *
      ((u21RegAngle 0 : ℂ) + (u21RegAngle 1 : ℂ) + (u21RegAngle 2 : ℂ))) = Complex.I := by
    dsimp [u21RegAngle]
    rw [show -Complex.I * (((2 + 1 : ℂ) - 1) / 2) *
        (0 + ((Real.pi / 2 : ℝ) : ℂ) + (Real.pi : ℂ)) =
        ((Real.pi : ℂ) / 2) * Complex.I + (-1 : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) by
        push_cast
        ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  push_cast
  rw [hexp]
  norm_num [Complex.ext_iff]
/-- Regularity of `u21RegAngle` and chamber validity of all $\binom{3}{2} = 3$ chambers. -/
theorem u21_chambers_regular :
    IsRegularTorus 2 1 u21RegAngle ∧ IsRegularChamber u21HoloChamber ∧
      IsRegularChamber u21MidChamber ∧ IsRegularChamber u21AntiChamber := by
  have hne : weylDenom 2 1 u21RegAngle ≠ 0 := by
    rw [u21_torusDiag_and_denom.2.2.2]
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact ⟨(isRegularTorus_weylDenom 2 1 u21RegAngle).2.2 hne,
    ⟨by decide, by decide, decide_chamberWeight (by decide)⟩,
    ⟨by decide, by decide, decide_chamberWeight (by decide)⟩,
    ⟨by decide, by decide, decide_chamberWeight (by decide)⟩⟩
/-- Exact Weyl denominator $\Delta_G(0, \pi/2, \pi) = 4i$ and character values on $U(2, 1)$. -/
theorem u21_character_values :
    weylDenom 2 1 u21RegAngle = 4 * Complex.I ∧
      character u21HoloChamber u21RegAngle = (1 + Complex.I) / 4 ∧
      character u21MidChamber u21RegAngle = -(1 / 2 : ℂ) ∧
      character u21AntiChamber u21RegAngle = (1 - Complex.I) / 4 := by
  rcases u21_torusDiag_and_denom with ⟨ht0, ht1, ht2, hden⟩
  have hne : (4 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hfm : ∀ v : Fin 3 → ℤ, fourierMode 3 v u21RegAngle =
      (1 : ℂ) ^ v 0 * Complex.I ^ v 1 * (-1 : ℂ) ^ v 2 := fun v ↦ by
    rw [(fourierMode_props 3 v 0 u21RegAngle).2.2.2, Fin.prod_univ_three, ht0, ht1, ht2, mul_assoc]
  refine ⟨hden, ?_, ?_, ?_⟩
  · unfold character u21HoloChamber eigendist
    dsimp
    rw [hden, weylNum_two_one, hfm, hfm, div_eq_iff hne]
    norm_num [Complex.ext_iff]
  · unfold character u21MidChamber eigendist
    dsimp
    rw [hden, weylNum_two_one, hfm, hfm, div_eq_iff hne]
    norm_num [Complex.ext_iff]
  · unfold character u21AntiChamber eigendist
    dsimp
    rw [hden, weylNum_two_one, hfm, hfm, div_eq_iff hne]
    norm_num [Complex.ext_iff]
/-- Pairwise shared infinitesimal character and Schur orthonormality across $U(2, 1)$ chambers. -/
theorem u21_schur_orthonormal :
    SameInfinitesimal 3 u21HoloChamber.harishWeight u21MidChamber.harishWeight ∧
      SameInfinitesimal 3 u21HoloChamber.harishWeight u21AntiChamber.harishWeight ∧
      ellipticPairing 2 1 (eigendist 2 1 u21MidChamber.harishWeight)
        (eigendist 2 1 u21MidChamber.harishWeight) = 1 ∧
      ellipticPairing 2 1 (eigendist 2 1 u21HoloChamber.harishWeight)
        (eigendist 2 1 u21MidChamber.harishWeight) = 0 := by
  have hHol : IsChamberWeight 2 1 ![1, 0, -1] := u21_chambers_regular.2.1.2.2
  have hMid : IsChamberWeight 2 1 ![1, -1, 0] := u21_chambers_regular.2.2.1.2.2
  have hNe : (![1, 0, -1] : Fin 3 → ℤ) ≠ ![1, -1, 0] := by decide
  refine ⟨⟨Equiv.swap 1 2, funext (by dsimp [u21HoloChamber, u21MidChamber, permAct]
                                      decide)⟩,
    ⟨Equiv.swap 0 1 * Equiv.swap 0 2, funext (by dsimp [u21HoloChamber, u21AntiChamber, permAct]
                                                 decide)⟩,
    by simpa [u21MidChamber] using (schur_orthogonality 2 1 hMid hMid), ?_⟩
  change ellipticPairing 2 1 (eigendist 2 1 ![1, 0, -1]) (eigendist 2 1 ![1, -1, 0]) = 0
  rw [schur_orthogonality 2 1 hHol hMid]
  simp [hNe]
/-- Sharpness counterexample (a): on any singular root wall $e^{i H_j} = e^{i H_k}$ ($j \ne k$),
`IsRegularTorus` fails and the Weyl denominator $\Delta_G(H)$ vanishes. -/
theorem sharpness_singular_wall (p q : ℕ) {H : Fin (p + q) → ℝ} {j k : Fin (p + q)} (hjk : j ≠ k)
    (hWall : Complex.exp (Complex.I * (H j : ℂ)) = Complex.exp (Complex.I * (H k : ℂ))) :
    ¬ IsRegularTorus p q H ∧ weylDenom p q H = 0 := by
  have hnot : ¬ IsRegularTorus p q H := fun hReg ↦ hReg j k hjk hWall
  exact ⟨hnot, by_contra fun hne ↦ hnot ((isRegularTorus_weylDenom p q H).2.2 hne)⟩
/-- Sharpness counterexample (b): if $\lambda_a = \lambda_b$ ($a \ne b$) inside the $U(p)$ block,
`IsChamberWeight` fails, `weylNum` and `eigendist` vanish, and the Schur self-pairing is $0$. -/
theorem sharpness_singular_weight (p q : ℕ) {lam : Fin (p + q) → ℤ} {a b : Fin p} (hab : a ≠ b)
    (hEq : lam (Fin.castAdd q a) = lam (Fin.castAdd q b)) :
    ¬ IsChamberWeight p q lam ∧ (∀ H, weylNum p q lam H = 0) ∧
      (∀ H, eigendist p q lam H = 0) ∧
      ellipticPairing p q (eigendist p q lam) (eigendist p q lam) = 0 := by
  let s : Equiv.Perm (Fin p) × Equiv.Perm (Fin q) := (Equiv.swap a b, 1)
  have hs_sgn : compactSign p q s = -1 := by
    unfold compactSign
    dsimp [s]
    rw [Equiv.Perm.sign_swap hab]
    simp
  have hs_lam : permAct (compactWeylEmb p q s) lam = lam := funext (Fin.addCases
    (fun x ↦ by
      change lam ((compactWeylEmb p q s)⁻¹ (Fin.castAdd q x)) = _
      rw [← map_inv, show s⁻¹ = s from Prod.ext (Equiv.swap_inv a b) rfl, compactWeylEmb_left]
      dsimp [s]
      rw [Equiv.swap_apply_def]
      split_ifs with hxa hxb
      · exact hxa ▸ hEq.symm
      · exact hxb ▸ hEq
      · rfl)
    (fun y ↦ by
      change lam ((compactWeylEmb p q s)⁻¹ (Fin.natAdd p y)) = _
      rw [← map_inv, compactWeylEmb_right]
      rfl))
  have hnum : ∀ H, weylNum p q lam H = 0 := fun H ↦ by
    have hneg := weylNum_perm_lam p q lam s H
    rw [hs_lam, hs_sgn] at hneg
    push_cast at hneg
    exact mul_left_cancel₀ two_ne_zero (by linear_combination hneg)
  have heig : ∀ H, eigendist p q lam H = 0 := fun H ↦ by simp [eigendist, hnum H]
  exact ⟨fun hCh ↦ hab (Fin.castAdd_injective p q (hCh.1 hEq)), hnum, heig,
    by unfold ellipticPairing torusIntegral
       simp [heig]⟩
/-- Sharpness counterexample (c): for $\lambda' = w_0 \cdot \lambda$ ($w_0 \ne 1$) of an
`IsChamberWeight` $\lambda$, $\lambda'$ fails $K$-dominance and gives
$\Theta_{\pi_{\lambda'}} = \mathrm{sgn}(w_0)\,\Theta_{\pi_\lambda}$. -/
theorem sharpness_weyl_conjugate (p q : ℕ) {lam : Fin (p + q) → ℤ}
    (hLam : IsChamberWeight p q lam)
    {w₀ : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)} (hw₀ : w₀ ≠ 1) :
    permAct (compactWeylEmb p q w₀) lam ≠ lam ∧
      ¬ IsChamberWeight p q (permAct (compactWeylEmb p q w₀) lam) ∧
      eigendist p q (permAct (compactWeylEmb p q w₀) lam) =
        (fun H ↦ (compactSign p q w₀ : ℂ) * eigendist p q lam H) ∧
      ellipticPairing p q (eigendist p q (permAct (compactWeylEmb p q w₀) lam))
        (eigendist p q lam) = (compactSign p q w₀ : ℂ) := by
  let lam' := permAct (compactWeylEmb p q w₀) lam
  have h1 : ∀ f : Fin (p + q) → ℤ, permAct (compactWeylEmb p q 1) f = f := fun f ↦ by
    rw [map_one, (permAct_one_mul 1 1 f).1]
  have hne_lam : lam' ≠ lam := fun hEq ↦ hw₀
    ((chamberWeight_kOrbit_iff p q hLam hLam (w := w₀) (w' := 1)).1 (hEq.trans (h1 lam).symm)).2
  have hnot_ch : ¬ IsChamberWeight p q lam' := fun hCh' ↦ hne_lam
    ((chamberWeight_kOrbit_iff p q hLam hCh' (w := w₀) (w' := 1)).1 (h1 lam').symm).1.symm
  refine ⟨hne_lam, hnot_ch, funext fun H ↦ by unfold eigendist
                                              rw [weylNum_perm_lam, mul_div_assoc], ?_⟩
  rw [(ellipticPairing_eq_num_sum p q lam' lam).1,
    show (fun H ↦ weylNum p q lam' H * star (weylNum p q lam H)) =
      fun H ↦ (compactSign p q w₀ : ℂ) * (weylNum p q lam H * star (weylNum p q lam H)) from
      funext fun H ↦ by rw [weylNum_perm_lam, mul_assoc],
    torusIntegral_const_mul, ← mul_assoc, mul_comm _ (compactSign p q w₀ : ℂ),
    mul_assoc, ← (ellipticPairing_eq_num_sum p q lam lam).1, schur_orthogonality p q hLam hLam]
  simp
/-- Closed `0`-binder concrete instances of all three sharpness counterexamples on $U(2, 1)$. -/
theorem u21_sharpness_examples :
    weylDenom 2 1 ![0, 0, Real.pi] = 0 ∧ eigendist 2 1 ![1, 1, 0] u21RegAngle = 0 ∧
      eigendist 2 1 ![0, 1, -1] u21RegAngle = - character u21HoloChamber u21RegAngle ∧
      ellipticPairing 2 1 (eigendist 2 1 ![0, 1, -1])
        (eigendist 2 1 u21HoloChamber.harishWeight) = -1 := by
  have hweyl := sharpness_weyl_conjugate 2 1 u21_chambers_regular.2.1.2.2
    (w₀ := (Equiv.swap (0 : Fin 2) 1, 1)) (fun hEq ↦ absurd (congrArg Prod.fst hEq) (by decide))
  have hact : permAct (compactWeylEmb 2 1 (Equiv.swap 0 1, 1)) ![1, 0, -1] = ![0, 1, -1] :=
    funext (by dsimp [permAct, compactWeylEmb]
               decide)
  have hsgn : (compactSign 2 1 (Equiv.swap 0 1, 1) : ℂ) = -1 := by
    unfold compactSign
    rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    simp
  have heig := congrFun hweyl.2.2.1 u21RegAngle
  have hpair := hweyl.2.2.2
  dsimp [u21HoloChamber] at heig hpair
  rw [hact, hsgn, neg_one_mul] at heig
  rw [hact, hsgn] at hpair
  exact ⟨(sharpness_singular_wall 2 1 (H := ![0, 0, Real.pi])
      (by decide : (0 : Fin 3) ≠ 1) (by simp)).2,
    (sharpness_singular_weight 2 1 (lam := ![1, 1, 0])
      (by decide : (0 : Fin 2) ≠ 1) rfl).2.2.1 u21RegAngle, heig, hpair⟩
/-- Origin values of `torusDiag` and `torusBox`, and `coordDeriv` action on Fourier modes. -/
theorem torusDiag_box_coordDeriv (n : ℕ) (mu : Fin n → ℤ) (j : Fin n) (H : Fin n → ℝ) :
    torusDiag n 0 = 1 ∧ (0 : Fin n → ℝ) ∈ torusBox n ∧
      coordDeriv n j (fourierMode n mu) H =
        (Complex.I * (mu j : ℂ)) * fourierMode n mu H := by
  refine ⟨funext fun _ ↦ by simp [torusDiag], fun _ _ ↦ ⟨le_rfl, by positivity⟩, ?_⟩
  have h := coordDeriv_sum_fourier (ι := Fin 1) 1 (fun _ ↦ 1) (fun _ ↦ mu) j H
  simpa using h

end

end RepresentationTheory.RealReductive.RegularTorusEigendist
