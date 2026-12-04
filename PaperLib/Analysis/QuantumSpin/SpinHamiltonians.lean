/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QuantumSpin.DuhamelFalkBruch
public import PaperLib.Analysis.QuantumSpin.SpinOperators
public import PaperLib.Analysis.QuantumSpin.TorusLattice
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Exponential.ZeroTemperature
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum Spin-S Hamiltonians, Zero-Temperature Limits, and Trotter Correlation Inequalities

Finite-volume and torus-periodized quantum spin-$S$ Heisenberg-type Hamiltonians on $\mathbb{Z}^d$,
their partition functions, free energies per site, finite-temperature Gibbs states, ground-state
free energies and expectations, zero-temperature limits as $\beta \to \infty$, concavity and
magnetic-field reflection symmetry of the free energy, XXZ magnetization conservation, and
Lie--Trotter transverse spin correlation bounds.

## Main declarations

* `QuantumSpin.spinHamiltonian`, `QuantumSpin.periodicSpinHamiltonian`: finite-volume and
  torus-periodized spin-$S$ Hamiltonians.
* `QuantumSpin.spinPartition`, `QuantumSpin.finiteFreeEnergy`, `QuantumSpin.groundStateFreeEnergy`,
  `QuantumSpin.finiteGibbsState`, `QuantumSpin.groundStateExpectation` and their periodic
  counterparts.
* `QuantumSpin.isHermitian_spinHamiltonian`, `QuantumSpin.isHermitian_periodicSpinHamiltonian`,
  `QuantumSpin.norm_spinOp_le`, `QuantumSpin.norm_siteOp_spinOp_le`: Hermiticity and operator-norm
  bounds.
* `QuantumSpin.abs_finiteFreeEnergy_sub_groundState_le`,
  `QuantumSpin.abs_periodicFreeEnergy_sub_groundState_le`,
  `QuantumSpin.tendsto_finiteFreeEnergy_atTop`, `QuantumSpin.tendsto_finiteGibbsState_atTop`,
  `QuantumSpin.tendsto_periodicFreeEnergy_atTop`, `QuantumSpin.tendsto_periodicGibbsState_atTop`:
  quantitative zero-temperature free-energy bounds and $\beta \to \infty$ limits.
* `QuantumSpin.concaveOn_finiteFreeEnergy`, `QuantumSpin.finiteFreeEnergy_neg_field`,
  `QuantumSpin.exists_unitary_spinFlip_spinHamiltonian`,
  `QuantumSpin.commute_sum_spinOp_two_spinHamiltonian_zero`: concavity, global spin-flip symmetry,
  and XXZ magnetization conservation.
* `QuantumSpin.norm_finiteGibbsState_spinTwo_le_spinOne`,
  `QuantumSpin.norm_periodicGibbsState_spinTwo_le_spinOne`,
  `QuantumSpin.norm_periodicGibbsState_spinTwo_le_spinOne_of_le`,
  `QuantumSpin.norm_groundStateExpectation_spinTwo_le_spinOne`,
  `QuantumSpin.norm_periodicGroundStateExpectation_spinTwo_le_spinOne`,
  `QuantumSpin.norm_periodicGroundStateExpectation_spinTwo_le_spinOne_of_le`: Lie--Trotter
  correlation inequalities comparing $S^{(2)}$ and $S^{(1)}$ two-point expectations.
-/

@[expose] public section

noncomputable section

open Complex Filter NormedSpace Set Topology
open scoped BigOperators Kronecker Matrix Matrix.Norms.L2Operator

namespace QuantumSpin

private lemma fin_three_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

private lemma isHermitian_smul_real' {m : Type*} {H : Matrix m m ℂ} (hH : H.IsHermitian)
    (r : ℝ) : (r • H).IsHermitian := by
  ext i j; simp [star_mul, hH.apply i j, mul_comm]

private lemma isHermitian_trace_ofReal' {m : Type*} [Fintype m] {M : Matrix m m ℂ}
    (hM : M.IsHermitian) : (M.trace.re : ℂ) = M.trace := by
  refine Complex.ext rfl (Complex.conj_eq_iff_im.mp <| ?_).symm
  simp only [Matrix.trace, Matrix.diag_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simpa [Matrix.conjTranspose_apply] using congrArg (fun N : Matrix m m ℂ ↦ N i i) hM.eq

private lemma isHermitian_finset_sum {m ι : Type*} (s : Finset ι) (f : ι → Matrix m m ℂ)
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.isHermitian_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isHermitian_siteOp_mul_siteOp {V : Type*} [Fintype V] [DecidableEq V]
    (n : ℕ) (x y : V) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    (siteOp n x A * siteOp n y A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, siteOp_conjTranspose,
    siteOp_conjTranspose, hA.eq]
  by_cases hxy : x = y
  · subst hxy; rfl
  · exact (siteOp_commute_of_ne n hxy A A).symm.eq

private lemma exp_unitary_conj' {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (A : Matrix m m ℂ) :
    NormedSpace.exp ((U : Matrix m m ℂ) * A * star (U : Matrix m m ℂ)) =
      (U : Matrix m m ℂ) * NormedSpace.exp A * star (U : Matrix m m ℂ) := by
  set u := Unitary.toUnits U
  have hu : (u : Matrix m m ℂ) = (U : Matrix m m ℂ) := rfl
  have hUU : (U : Matrix m m ℂ) * star (U : Matrix m m ℂ) = 1 := by simp
  have hu_inv : ((u⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) = star (U : Matrix m m ℂ) := by
    rw [show ((u⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) =
      (((u⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) * (u : Matrix m m ℂ)) * star (U : Matrix m m ℂ)
      by rw [mul_assoc, hu, hUU, mul_one], Units.inv_mul, one_mul]
  rw [← hu_inv, ← hu, Matrix.exp_units_conj u A]

private lemma norm_unitary_conj {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (A : Matrix m m ℂ) :
    ‖(U : Matrix m m ℂ) * A * star (U : Matrix m m ℂ)‖ = ‖A‖ := by
  have hU1 : ‖(U : Matrix m m ℂ)‖ ≤ 1 := by
    have hsq : ‖(U : Matrix m m ℂ)‖ * ‖(U : Matrix m m ℂ)‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, Unitary.coe_star_mul_self U]
      exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg (U : Matrix m m ℂ)]
  have hUs1 : ‖star (U : Matrix m m ℂ)‖ ≤ 1 := by simpa only [norm_star] using hU1
  refine le_antisymm ?_ ?_
  · calc ‖(U : Matrix m m ℂ) * A * star (U : Matrix m m ℂ)‖
        ≤ ‖(U : Matrix m m ℂ) * A‖ * ‖star (U : Matrix m m ℂ)‖ := norm_mul_le _ _
      _ ≤ (‖(U : Matrix m m ℂ)‖ * ‖A‖) * ‖star (U : Matrix m m ℂ)‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖A‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hU1 (norm_nonneg _)) hUs1
          (norm_nonneg _) (by positivity)
      _ = ‖A‖ := by ring
  · have hA : A = star (U : Matrix m m ℂ) *
        ((U : Matrix m m ℂ) * A * star (U : Matrix m m ℂ)) * (U : Matrix m m ℂ) := by
      simp only [← mul_assoc, Unitary.coe_star_mul_self U, one_mul]
      rw [mul_assoc, Unitary.coe_star_mul_self U, mul_one]
    conv_lhs => rw [hA]
    calc ‖star (U : Matrix m m ℂ) *
            ((U : Matrix m m ℂ) * A * star (U : Matrix m m ℂ)) * (U : Matrix m m ℂ)‖
        ≤ ‖star (U : Matrix m m ℂ) *
            ((U : Matrix m m ℂ) * A * star (U : Matrix m m ℂ))‖ * ‖(U : Matrix m m ℂ)‖ :=
          norm_mul_le _ _
      _ ≤ (‖star (U : Matrix m m ℂ)‖ *
            ‖(U : Matrix m m ℂ) * A * star (U : Matrix m m ℂ)‖) * ‖(U : Matrix m m ℂ)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖(U : Matrix m m ℂ) * A * star (U : Matrix m m ℂ)‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hUs1 (norm_nonneg _)) hU1
            (norm_nonneg _) (by positivity)
      _ = ‖(U : Matrix m m ℂ) * A * star (U : Matrix m m ℂ)‖ := by ring

/-- Embedding a single-site diagonal matrix at site `x` yields the multi-site diagonal matrix
evaluating at coordinate `σ x`. -/
theorem siteOp_diagonal {V : Type*} [Fintype V] (n : ℕ) (x : V) (f : Fin n → ℂ) :
    siteOp n x (Matrix.diagonal f) = Matrix.diagonal (fun σ : V → Fin n ↦ f (σ x)) := by
  classical
  ext σ τ
  by_cases hστ : σ = τ
  · subst hστ
    rw [siteOp_apply_of_agree n x _ fun _ _ ↦ rfl, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hστ]
    by_cases hagree : ∀ y, y ≠ x → σ y = τ y
    · have hxne : σ x ≠ τ x := fun hx ↦
        hστ (funext fun y ↦ by by_cases hy : y = x <;> [exact hy ▸ hx; exact hagree y hy])
      rw [siteOp_apply_of_agree n x _ hagree, Matrix.diagonal_apply_ne _ hxne]
    · push Not at hagree; obtain ⟨y, hy, hσ⟩ := hagree
      exact siteOp_apply_of_ne n x _ hy hσ

/-- Reindexing configurations along a site bijection `e : V ≃ W` transports `siteOp n x A` to
`siteOp n (e x) A`. -/
theorem reindex_siteOp {V W : Type*}
    (n : ℕ) (e : V ≃ W) (x : V) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.reindex (Equiv.piCongrLeft (fun _ ↦ Fin n) e)
      (Equiv.piCongrLeft (fun _ ↦ Fin n) e) (siteOp n x A) = siteOp n (e x) A := by
  ext σ τ; simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  have h1 : ((Equiv.piCongrLeft (fun _ ↦ Fin n) e).symm σ) x = σ (e x) := by
    simp [Equiv.piCongrLeft_symm_apply]
  have h2 : ((Equiv.piCongrLeft (fun _ ↦ Fin n) e).symm τ) x = τ (e x) := by
    simp [Equiv.piCongrLeft_symm_apply]
  by_cases hagree : ∀ w, w ≠ e x → σ w = τ w
  · have hagree' : ∀ v, v ≠ x →
        ((Equiv.piCongrLeft (fun _ ↦ Fin n) e).symm σ) v =
          ((Equiv.piCongrLeft (fun _ ↦ Fin n) e).symm τ) v := fun v hv ↦ by
      simpa [Equiv.piCongrLeft_symm_apply] using hagree (e v) (e.injective.ne hv)
    rw [siteOp_apply_of_agree n x A hagree', siteOp_apply_of_agree n (e x) A hagree, h1, h2]
  · push Not at hagree; obtain ⟨w, hw, hσ⟩ := hagree
    have hne : e.symm w ≠ x := fun h ↦ hw (by rw [← h, e.apply_symm_apply])
    have hσ' : ((Equiv.piCongrLeft (fun _ ↦ Fin n) e).symm σ) (e.symm w) ≠
        ((Equiv.piCongrLeft (fun _ ↦ Fin n) e).symm τ) (e.symm w) := by
      simpa [Equiv.piCongrLeft_symm_apply] using hσ
    rw [siteOp_apply_of_ne n x A hne hσ', siteOp_apply_of_ne n (e x) A hw hσ]

private lemma exp_cfc_eq_cfc_exp' {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    NormedSpace.exp (cfc f H) = cfc (fun x : ℝ ↦ Real.exp (f x)) H := by
  have hcfc : cfc f H = (hH.eigenvectorUnitary : Matrix m m ℂ) *
      Matrix.diagonal (fun i ↦ (f (hH.eigenvalues i) : ℂ)) *
      star (hH.eigenvectorUnitary : Matrix m m ℂ) := by rw [hH.cfc_eq f]; rfl
  rw [hcfc, exp_unitary_conj', Matrix.exp_diagonal]
  have hdiag : Matrix.diagonal (NormedSpace.exp (fun i ↦ (f (hH.eigenvalues i) : ℂ))) =
      Matrix.diagonal (RCLike.ofReal ∘ (fun x : ℝ ↦ Real.exp (f x)) ∘ hH.eigenvalues) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Pi.coe_exp, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal]; rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]
    · simp [hij]
  rw [hdiag]; change hH.cfc (fun x : ℝ ↦ Real.exp (f x)) = _; rw [← hH.cfc_eq]

/-- Peierls--Bogolubov log-partition Lipschitz bound: for Hermitian Hamiltonians `H₁` and `H₂` on
a nonempty finite Hilbert space, `|log Z(H₁) - log Z(H₂)| ≤ ‖H₁ - H₂‖`. -/
theorem abs_log_gibbsPartition_sub_le {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {H₁ H₂ : Matrix m m ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) :
    |Real.log (gibbsPartition H₁) - Real.log (gibbsPartition H₂)| ≤ ‖H₁ - H₂‖ := by
  have hdiff : -H₁ = -H₂ + (-(H₁ - H₂)) := by abel
  rw [gibbsPartition_def, gibbsPartition_def, hdiff]
  simpa only [norm_neg] using abs_log_trace_exp_add_sub_le hH₂.neg (hH₁.sub hH₂).neg

/-! ### Finite-Volume and Periodized Quantum Spin-S Hamiltonians -/

private def siteSpinHamiltonian {V : Type*} [Fintype V] [DecidableEq V] (twoS : ℕ)
    (c : Fin 3 → V → V → ℝ) (h : ℝ) :
    Matrix (V → Fin (twoS + 1)) (V → Fin (twoS + 1)) ℂ :=
  -(∑ k : Fin 3, ∑ x : V, ∑ y : V, (c k x y : ℂ) •
    (siteOp (twoS + 1) x (spinOp twoS k) * siteOp (twoS + 1) y (spinOp twoS k))) -
  (h : ℂ) • ∑ x : V, siteOp (twoS + 1) x (spinOp twoS 2)

private lemma isHermitian_coe_smul_real' {m : Type*} {H : Matrix m m ℂ} (hH : H.IsHermitian)
    (r : ℝ) : ((r : ℂ) • H).IsHermitian := by
  ext i j; simp [star_mul, hH.apply i j, mul_comm]

private lemma isHermitian_siteSpinHamiltonian {V : Type*} [Fintype V] [DecidableEq V] (twoS : ℕ)
    (c : Fin 3 → V → V → ℝ) (h : ℝ) :
    (siteSpinHamiltonian twoS c h).IsHermitian := by
  refine Matrix.IsHermitian.sub (Matrix.IsHermitian.neg ?_) ?_
  · refine isHermitian_finset_sum Finset.univ _ fun k _ ↦
      isHermitian_finset_sum Finset.univ _ fun x _ ↦
        isHermitian_finset_sum Finset.univ _ fun y _ ↦
          isHermitian_coe_smul_real'
            (isHermitian_siteOp_mul_siteOp (twoS + 1) x y (isHermitian_spinOp twoS k)) _
  · exact isHermitian_coe_smul_real' (isHermitian_finset_sum Finset.univ _ fun x _ ↦
      IsHermitian.siteOp (isHermitian_spinOp twoS 2)) h

/-- Finite-volume quantum spin-$S$ Hamiltonian on a finite lattice subset
$\Lambda \subset \mathbb{Z}^d$ with interaction couplings $J_k(x - y)$ and longitudinal magnetic
field $h$:
$$
H_\Lambda(J, h) = -\sum_{k=0}^2 \sum_{x, y \in \Lambda} J_k(x - y) S_x^{(k)} S_y^{(k)}
  - h \sum_{x \in \Lambda} S_x^{(3)}.
$$ -/
def spinHamiltonian {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) :
    Matrix (Λ → Fin (twoS + 1)) (Λ → Fin (twoS + 1)) ℂ :=
  -(∑ k : Fin 3, ∑ x : Λ, ∑ y : Λ, (J k (x.1 - y.1) : ℂ) •
    (siteOp (twoS + 1) x (spinOp twoS k) * siteOp (twoS + 1) y (spinOp twoS k))) -
  (h : ℂ) • ∑ x : Λ, siteOp (twoS + 1) x (spinOp twoS 2)

/-- Definitional equation for `spinHamiltonian`. -/
theorem spinHamiltonian_def {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) :
    spinHamiltonian twoS Λ J h =
      -(∑ k : Fin 3, ∑ x : Λ, ∑ y : Λ, (J k (x.1 - y.1) : ℂ) •
        (siteOp (twoS + 1) x (spinOp twoS k) * siteOp (twoS + 1) y (spinOp twoS k))) -
      (h : ℂ) • ∑ x : Λ, siteOp (twoS + 1) x (spinOp twoS 2) :=
  rfl

/-- The finite-volume spin Hamiltonian is Hermitian. -/
theorem isHermitian_spinHamiltonian {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) :
    (spinHamiltonian twoS Λ J h).IsHermitian :=
  isHermitian_siteSpinHamiltonian twoS (fun k (x : Λ) (y : Λ) ↦ J k (x.1 - y.1)) h

/-- Finite-volume quantum spin-$S$ partition function $Z_\Lambda(\beta, h) =
\mathrm{Tr}(\exp(-\beta H_\Lambda(J, h)))$. -/
def spinPartition {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (β h : ℝ) : ℝ :=
  gibbsPartition (β • spinHamiltonian twoS Λ J h)

/-- Definitional equation for `spinPartition`. -/
theorem spinPartition_def {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (β h : ℝ) :
    spinPartition twoS Λ J β h = gibbsPartition (β • spinHamiltonian twoS Λ J h) :=
  rfl

/-- Positivity of the finite-volume partition function $Z_\Lambda(\beta, h) > 0$. -/
theorem spinPartition_pos {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (β h : ℝ) :
    0 < spinPartition twoS Λ J β h :=
  gibbsPartition_pos (isHermitian_smul_real' (isHermitian_spinHamiltonian twoS Λ J h) β)

/-- Finite-volume free energy per site $f_\Lambda(\beta, h) =
-\frac{1}{\beta |\Lambda|} \log Z_\Lambda(\beta, h)$. -/
def finiteFreeEnergy {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (β h : ℝ) : ℝ :=
  -(Real.log (spinPartition twoS Λ J β h)) / (β * (Λ.card : ℝ))

/-- Definitional equation for `finiteFreeEnergy`. -/
theorem finiteFreeEnergy_def {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (β h : ℝ) :
    finiteFreeEnergy twoS Λ J β h =
      -(Real.log (spinPartition twoS Λ J β h)) / (β * (Λ.card : ℝ)) :=
  rfl

/-- Finite-volume ground-state energy per site $e_{0, \Lambda}(h) =
\frac{1}{|\Lambda|} \inf \mathrm{Spec}_{\mathbb{R}}(H_\Lambda(J, h))$. -/
def groundStateFreeEnergy {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) : ℝ :=
  sInf (spectrum ℝ (spinHamiltonian twoS Λ J h)) / (Λ.card : ℝ)

/-- Definitional equation for `groundStateFreeEnergy`. -/
theorem groundStateFreeEnergy_def {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) :
    groundStateFreeEnergy twoS Λ J h =
      sInf (spectrum ℝ (spinHamiltonian twoS Λ J h)) / (Λ.card : ℝ) :=
  rfl

/-- Finite-volume Gibbs state $\omega_{\Lambda, \beta, h}(A) =
Z_\Lambda(\beta, h)^{-1} \mathrm{Tr}(\exp(-\beta H_\Lambda(J, h)) A)$. -/
def finiteGibbsState {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (β h : ℝ)
    (A : Matrix (Λ → Fin (twoS + 1)) (Λ → Fin (twoS + 1)) ℂ) : ℂ :=
  gibbsExpectation (β • spinHamiltonian twoS Λ J h) A

/-- Definitional equation for `finiteGibbsState`. -/
theorem finiteGibbsState_def {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (β h : ℝ)
    (A : Matrix (Λ → Fin (twoS + 1)) (Λ → Fin (twoS + 1)) ℂ) :
    finiteGibbsState twoS Λ J β h A = gibbsExpectation (β • spinHamiltonian twoS Λ J h) A :=
  rfl

/-- Finite-volume ground-state expectation $\omega_{\Lambda, \infty, h}(A) =
\mathrm{Tr}(P_0 A) / \mathrm{Tr}(P_0)$, where $P_0$ is the spectral projector onto the
least-eigenvalue eigenspace of $H_\Lambda(J, h)$. -/
def groundStateExpectation {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ)
    (A : Matrix (Λ → Fin (twoS + 1)) (Λ → Fin (twoS + 1)) ℂ) : ℂ :=
  let H := spinHamiltonian twoS Λ J h
  let P := cfc (Set.indicator {sInf (spectrum ℝ H)} 1) H
  (P * A).trace / P.trace

/-- Definitional equation for `groundStateExpectation`. -/
theorem groundStateExpectation_def {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ)
    (A : Matrix (Λ → Fin (twoS + 1)) (Λ → Fin (twoS + 1)) ℂ) :
    groundStateExpectation twoS Λ J h A =
      (cfc (Set.indicator {sInf (spectrum ℝ (spinHamiltonian twoS Λ J h))} 1)
        (spinHamiltonian twoS Λ J h) * A).trace /
      (cfc (Set.indicator {sInf (spectrum ℝ (spinHamiltonian twoS Λ J h))} 1)
        (spinHamiltonian twoS Λ J h)).trace :=
  rfl

/-- Periodized quantum spin-$S$ Hamiltonian on the discrete torus `TorusSite d ℓ` using
`periodicCoupling d ℓ (J k) (x - y)`. -/
def periodicSpinHamiltonian {d : ℕ} (twoS ℓ : ℕ) (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) :
    Matrix (TorusSite d ℓ → Fin (twoS + 1)) (TorusSite d ℓ → Fin (twoS + 1)) ℂ :=
  -(∑ k : Fin 3, ∑ x : TorusSite d ℓ, ∑ y : TorusSite d ℓ,
    (periodicCoupling d ℓ (J k) (x - y) : ℂ) •
      (siteOp (twoS + 1) x (spinOp twoS k) * siteOp (twoS + 1) y (spinOp twoS k))) -
  (h : ℂ) • ∑ x : TorusSite d ℓ, siteOp (twoS + 1) x (spinOp twoS 2)

/-- Definitional equation for `periodicSpinHamiltonian`. -/
theorem periodicSpinHamiltonian_def {d : ℕ} (twoS ℓ : ℕ) (J : Fin 3 → (Fin d → ℤ) → ℝ)
    (h : ℝ) :
    periodicSpinHamiltonian twoS ℓ J h =
      -(∑ k : Fin 3, ∑ x : TorusSite d ℓ, ∑ y : TorusSite d ℓ,
        (periodicCoupling d ℓ (J k) (x - y) : ℂ) •
          (siteOp (twoS + 1) x (spinOp twoS k) * siteOp (twoS + 1) y (spinOp twoS k))) -
      (h : ℂ) • ∑ x : TorusSite d ℓ, siteOp (twoS + 1) x (spinOp twoS 2) :=
  rfl

/-- The periodized spin Hamiltonian is Hermitian. -/
theorem isHermitian_periodicSpinHamiltonian {d : ℕ} (twoS ℓ : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) :
    (periodicSpinHamiltonian twoS ℓ J h).IsHermitian :=
  isHermitian_siteSpinHamiltonian twoS (fun k x y ↦ periodicCoupling d ℓ (J k) (x - y)) h

/-- Periodized quantum spin-$S$ partition function on `TorusSite d ℓ`. -/
def periodicPartition {d : ℕ} (twoS ℓ : ℕ) (J : Fin 3 → (Fin d → ℤ) → ℝ) (β h : ℝ) : ℝ :=
  gibbsPartition (β • periodicSpinHamiltonian twoS ℓ J h)

/-- Definitional equation for `periodicPartition`. -/
theorem periodicPartition_def {d : ℕ} (twoS ℓ : ℕ) (J : Fin 3 → (Fin d → ℤ) → ℝ)
    (β h : ℝ) :
    periodicPartition twoS ℓ J β h = gibbsPartition (β • periodicSpinHamiltonian twoS ℓ J h) :=
  rfl

/-- Positivity of the periodized partition function. -/
theorem periodicPartition_pos {d : ℕ} (twoS ℓ : ℕ) (J : Fin 3 → (Fin d → ℤ) → ℝ)
    (β h : ℝ) :
    0 < periodicPartition twoS ℓ J β h :=
  gibbsPartition_pos (isHermitian_smul_real' (isHermitian_periodicSpinHamiltonian twoS ℓ J h) β)

/-- Periodized free energy per site on `TorusSite d ℓ`. -/
def periodicFreeEnergy {d : ℕ} (twoS ℓ : ℕ) (J : Fin 3 → (Fin d → ℤ) → ℝ) (β h : ℝ) : ℝ :=
  -(Real.log (periodicPartition twoS ℓ J β h)) / (β * ((ℓ ^ d : ℕ) : ℝ))

/-- Definitional equation for `periodicFreeEnergy`. -/
theorem periodicFreeEnergy_def {d : ℕ} (twoS ℓ : ℕ) (J : Fin 3 → (Fin d → ℤ) → ℝ)
    (β h : ℝ) :
    periodicFreeEnergy twoS ℓ J β h =
      -(Real.log (periodicPartition twoS ℓ J β h)) / (β * ((ℓ ^ d : ℕ) : ℝ)) :=
  rfl

/-- Periodized ground-state energy per site on `TorusSite d ℓ`. -/
def periodicGroundStateFreeEnergy {d : ℕ} (twoS ℓ : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) : ℝ :=
  sInf (spectrum ℝ (periodicSpinHamiltonian twoS ℓ J h)) / ((ℓ ^ d : ℕ) : ℝ)

/-- Definitional equation for `periodicGroundStateFreeEnergy`. -/
theorem periodicGroundStateFreeEnergy_def {d : ℕ} (twoS ℓ : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) :
    periodicGroundStateFreeEnergy twoS ℓ J h =
      sInf (spectrum ℝ (periodicSpinHamiltonian twoS ℓ J h)) / ((ℓ ^ d : ℕ) : ℝ) :=
  rfl

/-- Periodized finite-temperature Gibbs state on `TorusSite d ℓ`. -/
def periodicGibbsState {d : ℕ} (twoS ℓ : ℕ) (J : Fin 3 → (Fin d → ℤ) → ℝ) (β h : ℝ)
    (A : Matrix (TorusSite d ℓ → Fin (twoS + 1)) (TorusSite d ℓ → Fin (twoS + 1)) ℂ) : ℂ :=
  gibbsExpectation (β • periodicSpinHamiltonian twoS ℓ J h) A

/-- Definitional equation for `periodicGibbsState`. -/
theorem periodicGibbsState_def {d : ℕ} (twoS ℓ : ℕ) (J : Fin 3 → (Fin d → ℤ) → ℝ) (β h : ℝ)
    (A : Matrix (TorusSite d ℓ → Fin (twoS + 1)) (TorusSite d ℓ → Fin (twoS + 1)) ℂ) :
    periodicGibbsState twoS ℓ J β h A =
      gibbsExpectation (β • periodicSpinHamiltonian twoS ℓ J h) A :=
  rfl

/-- Periodized ground-state expectation on `TorusSite d ℓ`. -/
def periodicGroundStateExpectation {d : ℕ} (twoS ℓ : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ)
    (A : Matrix (TorusSite d ℓ → Fin (twoS + 1)) (TorusSite d ℓ → Fin (twoS + 1)) ℂ) : ℂ :=
  let H := periodicSpinHamiltonian twoS ℓ J h
  let P := cfc (Set.indicator {sInf (spectrum ℝ H)} 1) H
  (P * A).trace / P.trace

/-- Definitional equation for `periodicGroundStateExpectation`. -/
theorem periodicGroundStateExpectation_def {d : ℕ} (twoS ℓ : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ)
    (A : Matrix (TorusSite d ℓ → Fin (twoS + 1)) (TorusSite d ℓ → Fin (twoS + 1)) ℂ) :
    periodicGroundStateExpectation twoS ℓ J h A =
      (cfc (Set.indicator {sInf (spectrum ℝ (periodicSpinHamiltonian twoS ℓ J h))} 1)
        (periodicSpinHamiltonian twoS ℓ J h) * A).trace /
      (cfc (Set.indicator {sInf (spectrum ℝ (periodicSpinHamiltonian twoS ℓ J h))} 1)
        (periodicSpinHamiltonian twoS ℓ J h)).trace :=
  rfl

/-- Operator norm bound $\|S^{(k)}\| \le S$ for every Cartesian spin-$S$ matrix $S^{(k)}$. -/
theorem norm_spinOp_le (twoS : ℕ) (k : Fin 3) : ‖spinOp twoS k‖ ≤ spinVal twoS := by
  have h2 : ‖spinOp twoS 2‖ ≤ spinVal twoS := by
    rw [spinOp_two, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (spinVal_nonneg twoS)]
    intro i; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    have hit : (i : ℝ) ≤ (twoS : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    have hS : (twoS : ℝ) = 2 * spinVal twoS := by rw [spinVal_def]; ring
    exact ⟨by linarith, by linarith⟩
  obtain ⟨V, τ, _, hτ2, hconj⟩ := exists_unitary_spinPerm twoS (Equiv.swap k 2)
  have hV := hconj 2
  rw [Equiv.swap_inv, Equiv.swap_apply_right, hτ2, Complex.ofReal_one, one_smul] at hV
  rw [← hV, norm_unitary_conj] at h2
  exact h2

private lemma norm_siteOp_le_of_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    (n : ℕ) (x : V) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    ‖siteOp n x A‖ ≤ ‖A‖ := by
  let U := hA.eigenvectorUnitary
  let d : Fin n → ℂ := fun i ↦ (hA.eigenvalues i : ℂ)
  have hspec : A = (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
      star (U : Matrix (Fin n) (Fin n) ℂ) := by
    simpa [U, d, Function.comp_def] using hA.spectral_theorem
  let W : Matrix.unitaryGroup (V → Fin n) ℂ :=
    siteProdUnitary (fun y ↦ if y = x then U else 1)
  have hconj : (W : Matrix (V → Fin n) (V → Fin n) ℂ) * siteOp n x (Matrix.diagonal d) *
      star (W : Matrix (V → Fin n) (V → Fin n) ℂ) = siteOp n x A := by
    simpa [W, ← hspec] using
      unitary_siteProd n (fun y ↦ if y = x then U else 1) x (Matrix.diagonal d)
  rw [← hconj, norm_unitary_conj, siteOp_diagonal n x d,
    Matrix.l2_opNorm_diagonal, hspec, norm_unitary_conj, Matrix.l2_opNorm_diagonal]
  exact pi_norm_le_iff_of_nonneg (norm_nonneg d) |>.2 fun σ ↦ norm_le_pi_norm d (σ x)

/-- Operator norm bound $\|\iota_x(S^{(k)})\| \le S$ for an embedded single-site spin operator. -/
theorem norm_siteOp_spinOp_le {V : Type*} [Fintype V] [DecidableEq V]
    (twoS : ℕ) (x : V) (k : Fin 3) :
    ‖siteOp (twoS + 1) x (spinOp twoS k)‖ ≤ spinVal twoS :=
  (norm_siteOp_le_of_isHermitian (twoS + 1) x (isHermitian_spinOp twoS k)).trans
    (norm_spinOp_le twoS k)

/-! ### Zero-Temperature Limits -/

private lemma eigenvalues_mem_spectrum_real {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (i : m) :
    hH.eigenvalues i ∈ spectrum ℝ H := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  intro hunit
  have hunit' : IsUnit (H - (hH.eigenvalues i : ℂ) • 1) := by simpa [neg_sub] using hunit.neg
  have hdet : IsUnit (H - (hH.eigenvalues i : ℂ) • 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit'
  have hmul : (H - (hH.eigenvalues i : ℂ) • 1) *ᵥ ⇑(hH.eigenvectorBasis i) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hH.mulVec_eigenvectorBasis i, RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.ofReal_eq_complex_ofReal, sub_self]
  have hzero := congrArg (· *ᵥ ⇑(hH.eigenvectorBasis i)) (Matrix.nonsing_inv_mul _ hdet)
  rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero, Matrix.one_mulVec] at hzero
  exact hH.eigenvectorBasis.orthonormal.ne_zero i (PiLp.ext fun j ↦ congrFun hzero.symm j)

private lemma exists_eigenvalue_eq_sInf_spectrum {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    ∃ i₀ : m, hH.eigenvalues i₀ = sInf (spectrum ℝ H) := by
  let : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal
  have hmem := (ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) H
    hH.isSelfAdjoint).csInf_mem H.finite_real_spectrum
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    RCLike.real_smul_eq_coe_smul (K := ℂ)] at hmem
  by_contra hall; push Not at hall
  let U := hH.eigenvectorUnitary
  let e₀ : ℝ := sInf (spectrum ℝ H)
  let d : m → ℂ := fun i ↦ ((hH.eigenvalues i - e₀ : ℝ) : ℂ)
  have hd_ne : ∀ i, d i ≠ 0 := fun i h ↦
    hall i (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h))
  have hspec : H = (U : Matrix m m ℂ) *
      Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * star (U : Matrix m m ℂ) := by
    simpa [U, Function.comp_def] using hH.spectral_theorem
  have h1 : (1 : Matrix m m ℂ) =
      (U : Matrix m m ℂ) * Matrix.diagonal (fun _ ↦ (1 : ℂ)) * star (U : Matrix m m ℂ) := by
    rw [Matrix.diagonal_one, mul_one, ← Unitary.coe_star, Unitary.coe_mul_star_self U]
  have hconj : H - (e₀ : ℂ) • 1 =
      (U : Matrix m m ℂ) * Matrix.diagonal d * star (U : Matrix m m ℂ) := by
    rw [hspec, h1, ← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm, ← sub_mul, ← mul_sub,
      ← Matrix.diagonal_smul, Matrix.diagonal_sub]
    congr 2; ext i; simp [d]
  have hunit_diag : IsUnit (Matrix.diagonal d) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr <| by
      rw [Matrix.det_diagonal]; exact Ne.isUnit (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd_ne i)
  have hunit : IsUnit (H - (e₀ : ℂ) • 1) :=
    hconj ▸ ((Unitary.toUnits U).isUnit.mul hunit_diag).mul (Unitary.toUnits (star U)).isUnit
  exact hmem (by simpa [e₀, neg_sub] using hunit.neg)

private lemma gibbsPartition_eq_sum_exp_eigenvalues {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (β : ℝ) :
    gibbsPartition (β • H) = ∑ i : m, Real.exp (-β * hH.eigenvalues i) := by
  let : NormedAlgebra ℝ (Matrix m m ℂ) := Matrix.l2OpNormedAlgebraReal
  have hcfc : cfc (fun x : ℝ ↦ -β * x) H = -(β • H) := by
    rw [cfc_const_mul (R := ℝ) (-β) (fun x : ℝ ↦ x) H (H.finite_real_spectrum.continuousOn _),
      cfc_id' ℝ H hH.isSelfAdjoint, neg_smul]
  rw [gibbsPartition_def, ← hcfc, exp_cfc_eq_cfc_exp' hH, hH.trace_cfc, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _

private lemma abs_freeEnergy_sub_groundState_le_of_hermitian {m : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] {H : Matrix m m ℂ} (hH : H.IsHermitian)
    {N : ℝ} (hN : 0 < N) {β : ℝ} (hβ : 0 < β) :
     |-(Real.log (gibbsPartition (β • H))) / (β * N) - sInf (spectrum ℝ H) / N| ≤
      Real.log (Fintype.card m : ℝ) / (β * N) := by
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_sInf_spectrum hH
  set e₀ := sInf (spectrum ℝ H)
  have hpart : gibbsPartition (β • H) =
      Real.exp (-β * e₀) * ∑ i : m, Real.exp (-β * (hH.eigenvalues i - e₀)) := by
    rw [gibbsPartition_eq_sum_exp_eigenvalues hH β, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.exp_add]; congr 1; ring
  have hsum_ge : 1 ≤ ∑ i : m, Real.exp (-β * (hH.eigenvalues i - e₀)) := by
    simpa [hi₀] using Finset.single_le_sum
      (f := fun i : m ↦ Real.exp (-β * (hH.eigenvalues i - e₀)))
      (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)
  have hsum_le : ∑ i : m, Real.exp (-β * (hH.eigenvalues i - e₀)) ≤ (Fintype.card m : ℝ) := by
    calc ∑ i : m, Real.exp (-β * (hH.eigenvalues i - e₀))
        ≤ ∑ _i : m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le)
            (sub_nonneg.mpr (csInf_le H.finite_real_spectrum.bddBelow
              (eigenvalues_mem_spectrum_real hH i))))
      _ = (Fintype.card m : ℝ) := by simp
  have hsum_pos : 0 < ∑ i : m, Real.exp (-β * (hH.eigenvalues i - e₀)) :=
    lt_of_lt_of_le zero_lt_one hsum_ge
  have hlog : Real.log (gibbsPartition (β • H)) =
      -β * e₀ + Real.log (∑ i : m, Real.exp (-β * (hH.eigenvalues i - e₀))) := by
    rw [hpart, Real.log_mul (Real.exp_pos _).ne' hsum_pos.ne', Real.log_exp]
  have hβN : 0 < β * N := mul_pos hβ hN
  have hdiff : -(Real.log (gibbsPartition (β • H))) / (β * N) - e₀ / N =
      -(Real.log (∑ i : m, Real.exp (-β * (hH.eigenvalues i - e₀))) / (β * N)) := by
    rw [hlog]; field_simp; ring
  rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg (Real.log_nonneg hsum_ge) hβN.le)]
  exact div_le_div_of_nonneg_right (Real.log_le_log hsum_pos hsum_le) hβN.le

private lemma tendsto_freeEnergy_atTop_of_hermitian {m : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] {H : Matrix m m ℂ} (hH : H.IsHermitian) (N : ℝ) :
    Tendsto (fun β : ℝ ↦ -(Real.log (gibbsPartition (β • H))) / (β * N))
      atTop (nhds (sInf (spectrum ℝ H) / N)) := by
  have hpos_case : ∀ {M : ℝ}, 0 < M →
      Tendsto (fun β : ℝ ↦ -(Real.log (gibbsPartition (β • H))) / (β * M))
        atTop (nhds (sInf (spectrum ℝ H) / M)) := fun {M} hM ↦ by
    have hlim : Tendsto (fun β : ℝ ↦ (Real.log (Fintype.card m : ℝ) / M) / β) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hlim' : Tendsto (fun β : ℝ ↦ Real.log (Fintype.card m : ℝ) / (β * M)) atTop (nhds 0) :=
      hlim.congr fun β ↦ by ring
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim')
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    rw [Real.norm_eq_abs]; exact abs_freeEnergy_sub_groundState_le_of_hermitian hH hM hβ
  rcases lt_trichotomy N 0 with hNneg | rfl | hNpos
  · have hrew : (fun β : ℝ ↦ -(Real.log (gibbsPartition (β • H))) / (β * N)) =
        fun β : ℝ ↦ -(-(Real.log (gibbsPartition (β • H))) / (β * (-N))) :=
      funext fun β ↦ by ring
    rw [hrew, show sInf (spectrum ℝ H) / N = -(sInf (spectrum ℝ H) / (-N)) by ring]
    exact (hpos_case (neg_pos.mpr hNneg)).neg
  · simp
  · exact hpos_case hNpos

/-- Quantitative zero-temperature bound $|f_\Lambda(\beta, h) - e_{0, \Lambda}(h)| \le
\beta^{-1} \log(2S + 1)$ for nonempty $\Lambda$ and $\beta > 0$. -/
theorem abs_finiteFreeEnergy_sub_groundState_le {d : ℕ} (twoS : ℕ)
    (Λ : Finset (Fin d → ℤ)) (hΛ : Λ.Nonempty) (J : Fin 3 → (Fin d → ℤ) → ℝ)
    {β : ℝ} (hβ : 0 < β) (h : ℝ) :
    |finiteFreeEnergy twoS Λ J β h - groundStateFreeEnergy twoS Λ J h| ≤
      Real.log (twoS + 1 : ℝ) / β := by
  have hcard : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr hΛ.card_pos
  have hle := abs_freeEnergy_sub_groundState_le_of_hermitian
    (isHermitian_spinHamiltonian twoS Λ J h) hcard hβ
  have hcard_eq : Fintype.card (Λ → Fin (twoS + 1)) = (twoS + 1) ^ Λ.card := by simp
  have hle' : |finiteFreeEnergy twoS Λ J β h - groundStateFreeEnergy twoS Λ J h| ≤
      Real.log (((twoS + 1) ^ Λ.card : ℕ) : ℝ) / (β * (Λ.card : ℝ)) := by
    simpa only [finiteFreeEnergy_def, groundStateFreeEnergy_def, spinPartition_def, hcard_eq]
      using hle
  refine hle'.trans_eq ?_
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
  field_simp [hcard.ne']

/-- Zero-temperature convergence of the finite-volume free energy per site as $\beta \to \infty$. -/
theorem tendsto_finiteFreeEnergy_atTop {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) :
    Tendsto (fun β : ℝ ↦ finiteFreeEnergy twoS Λ J β h)
      atTop (nhds (groundStateFreeEnergy twoS Λ J h)) :=
  tendsto_freeEnergy_atTop_of_hermitian (isHermitian_spinHamiltonian twoS Λ J h) (Λ.card : ℝ)

private lemma tendsto_gibbsExpectation_atTop_of_hermitian {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (A : Matrix m m ℂ) :
    Tendsto (fun β : ℝ ↦ gibbsExpectation (β • H) A) atTop
      (nhds ((cfc (Set.indicator {sInf (spectrum ℝ H)} 1) H * A).trace /
        (cfc (Set.indicator {sInf (spectrum ℝ H)} 1) H).trace)) := by
  refine (hH.tendsto_trace_exp_neg_smul_mul_div A).congr fun β ↦ ?_
  rw [gibbsExpectation_def, gibbsPartition_def,
    isHermitian_trace_ofReal' (isHermitian_smul_real' hH β).neg.exp, inv_mul_eq_div]

/-- Zero-temperature convergence of the finite-volume Gibbs state as $\beta \to \infty$. -/
theorem tendsto_finiteGibbsState_atTop {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ)
    (A : Matrix (Λ → Fin (twoS + 1)) (Λ → Fin (twoS + 1)) ℂ) :
    Tendsto (fun β : ℝ ↦ finiteGibbsState twoS Λ J β h A)
      atTop (nhds (groundStateExpectation twoS Λ J h A)) :=
  tendsto_gibbsExpectation_atTop_of_hermitian (isHermitian_spinHamiltonian twoS Λ J h) A

/-- Quantitative zero-temperature bound $|f_\ell^{\mathrm{per}}(\beta, h) -
e_{0, \ell}^{\mathrm{per}}(h)| \le \beta^{-1} \log(2S + 1)$ for $\ell > 0$ and $\beta > 0$. -/
theorem abs_periodicFreeEnergy_sub_groundState_le {d ℓ : ℕ} (hℓ : 0 < ℓ) (twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) {β : ℝ} (hβ : 0 < β) (h : ℝ) :
    |periodicFreeEnergy twoS ℓ J β h - periodicGroundStateFreeEnergy twoS ℓ J h| ≤
      Real.log (twoS + 1 : ℝ) / β := by
  have hcard : (0 : ℝ) < ((ℓ ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos hℓ)
  have hle := abs_freeEnergy_sub_groundState_le_of_hermitian
    (isHermitian_periodicSpinHamiltonian twoS ℓ J h) hcard hβ
  have hcard_eq : Fintype.card (TorusSite d ℓ → Fin (twoS + 1)) = (twoS + 1) ^ (ℓ ^ d) := by simp
  have hle' : |periodicFreeEnergy twoS ℓ J β h - periodicGroundStateFreeEnergy twoS ℓ J h| ≤
      Real.log (((twoS + 1) ^ (ℓ ^ d) : ℕ) : ℝ) / (β * ((ℓ ^ d : ℕ) : ℝ)) := by
    simpa only [periodicFreeEnergy_def, periodicGroundStateFreeEnergy_def, periodicPartition_def]
      using (hcard_eq ▸ hle)
  refine hle'.trans_eq ?_
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
  field_simp [hcard.ne']

/-- Zero-temperature convergence of the periodized free energy per site as $\beta \to \infty$. -/
theorem tendsto_periodicFreeEnergy_atTop {d : ℕ} (twoS ℓ : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) :
    Tendsto (fun β : ℝ ↦ periodicFreeEnergy twoS ℓ J β h)
      atTop (nhds (periodicGroundStateFreeEnergy twoS ℓ J h)) :=
  tendsto_freeEnergy_atTop_of_hermitian
    (isHermitian_periodicSpinHamiltonian twoS ℓ J h) ((ℓ ^ d : ℕ) : ℝ)

/-- Zero-temperature convergence of the periodized Gibbs state as $\beta \to \infty$. -/
theorem tendsto_periodicGibbsState_atTop {d : ℕ} (twoS ℓ : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ)
    (A : Matrix (TorusSite d ℓ → Fin (twoS + 1)) (TorusSite d ℓ → Fin (twoS + 1)) ℂ) :
    Tendsto (fun β : ℝ ↦ periodicGibbsState twoS ℓ J β h A)
      atTop (nhds (periodicGroundStateExpectation twoS ℓ J h A)) :=
  tendsto_gibbsExpectation_atTop_of_hermitian (isHermitian_periodicSpinHamiltonian twoS ℓ J h) A

@[simp]
theorem spinHamiltonian_empty {d : ℕ} (twoS : ℕ) (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) :
    spinHamiltonian twoS (∅ : Finset (Fin d → ℤ)) J h = 0 := by
  simp [spinHamiltonian_def]

@[simp]
theorem spinHamiltonian_zero {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ)) :
    spinHamiltonian twoS Λ 0 0 = 0 := by
  simp [spinHamiltonian_def]

@[simp]
theorem periodicSpinHamiltonian_zero {d : ℕ} (twoS ℓ : ℕ) :
    periodicSpinHamiltonian (d := d) twoS ℓ 0 0 = 0 := by
  simp [periodicSpinHamiltonian_def, periodicCoupling_def]

@[simp]
theorem spinPartition_zero_beta {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) :
    spinPartition twoS Λ J 0 h = (twoS + 1 : ℝ) ^ Λ.card := by
  simp [spinPartition_def, gibbsPartition_def]
  norm_cast

@[simp]
theorem spinPartition_empty {d : ℕ} (twoS : ℕ) (J : Fin 3 → (Fin d → ℤ) → ℝ) (β h : ℝ) :
    spinPartition twoS (∅ : Finset (Fin d → ℤ)) J β h = 1 := by
  simp [spinPartition_def, gibbsPartition_def]

@[simp]
theorem periodicPartition_zero_beta {d : ℕ} (twoS ℓ : ℕ) (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) :
    periodicPartition twoS ℓ J 0 h = (twoS + 1 : ℝ) ^ (ℓ ^ d) := by
  simp [periodicPartition_def, gibbsPartition_def]
  norm_cast

@[simp]
theorem finiteFreeEnergy_zero_beta {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) :
    finiteFreeEnergy twoS Λ J 0 h = 0 := by
  simp [finiteFreeEnergy_def]

@[simp]
theorem finiteFreeEnergy_empty {d : ℕ} (twoS : ℕ) (J : Fin 3 → (Fin d → ℤ) → ℝ) (β h : ℝ) :
    finiteFreeEnergy twoS (∅ : Finset (Fin d → ℤ)) J β h = 0 := by
  simp [finiteFreeEnergy_def]

@[simp]
theorem periodicFreeEnergy_zero_beta {d : ℕ} (twoS ℓ : ℕ) (J : Fin 3 → (Fin d → ℤ) → ℝ)
    (h : ℝ) :
    periodicFreeEnergy twoS ℓ J 0 h = 0 := by
  simp [periodicFreeEnergy_def]

@[simp]
theorem groundStateFreeEnergy_empty {d : ℕ} (twoS : ℕ) (J : Fin 3 → (Fin d → ℤ) → ℝ)
    (h : ℝ) :
    groundStateFreeEnergy twoS (∅ : Finset (Fin d → ℤ)) J h = 0 := by
  simp [groundStateFreeEnergy_def]

@[simp]
theorem finiteGibbsState_zero {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (β h : ℝ) :
    finiteGibbsState twoS Λ J β h 0 = 0 := by
  simp [finiteGibbsState_def, gibbsExpectation_def]

@[simp]
theorem finiteGibbsState_one {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (β h : ℝ) :
    finiteGibbsState twoS Λ J β h 1 = 1 :=
  gibbsExpectation_one (isHermitian_smul_real' (isHermitian_spinHamiltonian twoS Λ J h) β)

@[simp]
theorem periodicGibbsState_zero {d : ℕ} (twoS ℓ : ℕ) (J : Fin 3 → (Fin d → ℤ) → ℝ)
    (β h : ℝ) :
    periodicGibbsState twoS ℓ J β h 0 = 0 := by
  simp [periodicGibbsState_def, gibbsExpectation_def]

@[simp]
theorem periodicGibbsState_one {d : ℕ} (twoS ℓ : ℕ) (J : Fin 3 → (Fin d → ℤ) → ℝ)
    (β h : ℝ) :
    periodicGibbsState twoS ℓ J β h 1 = 1 :=
  gibbsExpectation_one (isHermitian_smul_real' (isHermitian_periodicSpinHamiltonian twoS ℓ J h) β)

@[simp]
theorem groundStateExpectation_zero {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) :
    groundStateExpectation twoS Λ J h 0 = 0 := by
  simp [groundStateExpectation_def]

@[simp]
theorem groundStateExpectation_one {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) :
    groundStateExpectation twoS Λ J h 1 = 1 :=
  tendsto_nhds_unique ((tendsto_finiteGibbsState_atTop twoS Λ J h 1).congr fun β ↦
    finiteGibbsState_one twoS Λ J β h) tendsto_const_nhds

@[simp]
theorem periodicGroundStateExpectation_zero {d : ℕ} (twoS ℓ : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) :
    periodicGroundStateExpectation twoS ℓ J h 0 = 0 := by
  simp [periodicGroundStateExpectation_def]

@[simp]
theorem periodicGroundStateExpectation_one {d : ℕ} (twoS ℓ : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) :
    periodicGroundStateExpectation twoS ℓ J h 1 = 1 :=
  tendsto_nhds_unique ((tendsto_periodicGibbsState_atTop twoS ℓ J h 1).congr fun β ↦
    periodicGibbsState_one twoS ℓ J β h) tendsto_const_nhds

/-! ### Concavity, Spin-Flip Symmetry, and XXZ Magnetization Conservation -/

private lemma siteSpinHamiltonian_split_field {V : Type*} [Fintype V] [DecidableEq V]
    (twoS : ℕ) (c : Fin 3 → V → V → ℝ) (h : ℝ) :
    siteSpinHamiltonian twoS c h =
      siteSpinHamiltonian twoS c 0 - (h : ℂ) • ∑ x : V, siteOp (twoS + 1) x (spinOp twoS 2) := by
  simp [siteSpinHamiltonian]

/-- Concavity of the finite-volume free energy $h \mapsto f_\Lambda(\beta, h)$ for $\beta \ge 0$. -/
theorem concaveOn_finiteFreeEnergy {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    ConcaveOn ℝ Set.univ (finiteFreeEnergy twoS Λ J β) := by
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · have hzero : finiteFreeEnergy twoS Λ J 0 = fun _ ↦ (0 : ℝ) := by
      ext h; simp [finiteFreeEnergy_def]
    rw [hzero]; exact concaveOn_const 0 convex_univ
  · by_cases hΛ : Λ.Nonempty
    · let H₀ := spinHamiltonian twoS Λ J 0
      let M : Matrix (Λ → Fin (twoS + 1)) (Λ → Fin (twoS + 1)) ℂ :=
        ∑ x : Λ, siteOp (twoS + 1) x (spinOp twoS 2)
      have hH₀ : (-(β • H₀)).IsHermitian :=
        (isHermitian_smul_real' (isHermitian_spinHamiltonian twoS Λ J 0) β).neg
      have hM : (β • M).IsHermitian :=
        isHermitian_smul_real' (isHermitian_finset_sum Finset.univ _ fun x _ ↦
          IsHermitian.siteOp (isHermitian_spinOp twoS 2)) β
      have hconv := convexOn_log_trace_exp_add hH₀ hM
      have hcard : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr hΛ.card_pos
      refine (hconv.smul (inv_nonneg.mpr (mul_pos hβpos hcard).le)).neg.congr fun h _ ↦ ?_
      have hexp_eq : -(β • spinHamiltonian twoS Λ J h) = -(β • H₀) + h • (β • M) := by
        have hsp : spinHamiltonian twoS Λ J h = H₀ - (h : ℂ) • M :=
          siteSpinHamiltonian_split_field twoS (fun k (x : Λ) (y : Λ) ↦ J k (x.1 - y.1)) h
        ext σ τ
        simp [hsp, Matrix.smul_apply, Complex.real_smul]
        ring
      simp only [Pi.neg_apply, smul_eq_mul, finiteFreeEnergy_def,
        spinPartition_def, gibbsPartition_def, hexp_eq]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hΛ
      have hzero : finiteFreeEnergy twoS Λ J β = fun _ ↦ (0 : ℝ) := by
        ext h; simp [finiteFreeEnergy_def, hΛ]
      rw [hzero]; exact concaveOn_const 0 convex_univ

private lemma unitary_conj_siteSpinHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (twoS : ℕ) (c : Fin 3 → V → V → ℝ) (h : ℝ) :
    ∃ U : Matrix.unitaryGroup (V → Fin (twoS + 1)) ℂ,
      (U : Matrix (V → Fin (twoS + 1)) (V → Fin (twoS + 1)) ℂ) *
          siteSpinHamiltonian twoS c 0 *
          star (U : Matrix (V → Fin (twoS + 1)) (V → Fin (twoS + 1)) ℂ) =
        siteSpinHamiltonian twoS c 0 ∧
      (U : Matrix (V → Fin (twoS + 1)) (V → Fin (twoS + 1)) ℂ) *
          (∑ x : V, siteOp (twoS + 1) x (spinOp twoS 2)) *
          star (U : Matrix (V → Fin (twoS + 1)) (V → Fin (twoS + 1)) ℂ) =
        -(∑ x : V, siteOp (twoS + 1) x (spinOp twoS 2)) ∧
      (U : Matrix (V → Fin (twoS + 1)) (V → Fin (twoS + 1)) ℂ) *
          siteSpinHamiltonian twoS c (-h) *
          star (U : Matrix (V → Fin (twoS + 1)) (V → Fin (twoS + 1)) ℂ) =
        siteSpinHamiltonian twoS c h := by
  let σ : Fin 3 → ℝ := ![1, -1, -1]
  have hσ : ∀ k, σ k = 1 ∨ σ k = -1 := fun k ↦ by
    rcases fin_three_cases k with rfl | rfl | rfl <;> simp [σ]
  obtain ⟨W, hW⟩ := exists_unitary_spinFlip twoS σ hσ (by simp [σ])
  let U : Matrix.unitaryGroup (V → Fin (twoS + 1)) ℂ := siteProdUnitary (fun _ ↦ W)
  refine ⟨U, ?_⟩
  let Um : Matrix (V → Fin (twoS + 1)) (V → Fin (twoS + 1)) ℂ := U
  have hUU : star Um * Um = 1 := Unitary.coe_star_mul_self U
  have hsite : ∀ (x : V) (k : Fin 3),
      Um * siteOp (twoS + 1) x (spinOp twoS k) * star Um =
        (σ k : ℂ) • siteOp (twoS + 1) x (spinOp twoS k) := fun x k ↦ by
    dsimp only [Um, U]
    rw [unitary_siteProd (twoS + 1) (fun _ ↦ W) x (spinOp twoS k), hW k, siteOp_smul]
  change Um * siteSpinHamiltonian twoS c 0 * star Um = siteSpinHamiltonian twoS c 0 ∧
    Um * (∑ x : V, siteOp (twoS + 1) x (spinOp twoS 2)) * star Um =
      -(∑ x : V, siteOp (twoS + 1) x (spinOp twoS 2)) ∧
    Um * siteSpinHamiltonian twoS c (-h) * star Um = siteSpinHamiltonian twoS c h
  clear_value Um
  have hpair : ∀ (x y : V) (k : Fin 3),
      Um * (siteOp (twoS + 1) x (spinOp twoS k) * siteOp (twoS + 1) y (spinOp twoS k)) *
        star Um =
      siteOp (twoS + 1) x (spinOp twoS k) * siteOp (twoS + 1) y (spinOp twoS k) := fun x y k ↦ by
    calc Um * (siteOp (twoS + 1) x (spinOp twoS k) *
            siteOp (twoS + 1) y (spinOp twoS k)) * star Um
        = (Um * siteOp (twoS + 1) x (spinOp twoS k) * star Um) *
            (Um * siteOp (twoS + 1) y (spinOp twoS k) * star Um) := by
          simp only [mul_assoc]; rw [← mul_assoc (star Um) Um, hUU, one_mul]
      _ = ((σ k : ℂ) * (σ k : ℂ)) •
            (siteOp (twoS + 1) x (spinOp twoS k) * siteOp (twoS + 1) y (spinOp twoS k)) := by
          rw [hsite x k, hsite y k, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      _ = siteOp (twoS + 1) x (spinOp twoS k) * siteOp (twoS + 1) y (spinOp twoS k) := by
          rcases hσ k with hk | hk <;> simp [hk]
  have hH0 : Um * siteSpinHamiltonian twoS c 0 * star Um = siteSpinHamiltonian twoS c 0 := by
    rw [siteSpinHamiltonian]
    simp only [Complex.ofReal_zero, zero_smul, sub_zero, mul_neg, neg_mul,
      Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦
      Finset.sum_congr rfl fun y _ ↦ congrArg ((c k x y : ℂ) • ·) (hpair x y k))
  have hM : Um * (∑ x : V, siteOp (twoS + 1) x (spinOp twoS 2)) * star Um =
      -(∑ x : V, siteOp (twoS + 1) x (spinOp twoS 2)) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hsite x 2]; simp [σ]
  refine ⟨hH0, hM, ?_⟩
  rw [siteSpinHamiltonian_split_field twoS c (-h), siteSpinHamiltonian_split_field twoS c h,
    mul_sub, sub_mul, hH0, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hM]
  simp only [Complex.ofReal_neg, smul_neg, neg_smul, neg_neg, sub_eq_add_neg]

/-- Global spin-flip unitary symmetry preserving $H_\Lambda(J, 0)$, negating the total
third-component magnetization $\sum_{x \in \Lambda} S_x^{(3)}$, and conjugating
$H_\Lambda(J, -h)$ to $H_\Lambda(J, h)$. -/
theorem exists_unitary_spinFlip_spinHamiltonian {d : ℕ} (twoS : ℕ)
    (Λ : Finset (Fin d → ℤ)) (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ) :
    ∃ U : Matrix.unitaryGroup (Λ → Fin (twoS + 1)) ℂ,
      (U : Matrix (Λ → Fin (twoS + 1)) (Λ → Fin (twoS + 1)) ℂ) *
          spinHamiltonian twoS Λ J 0 *
          star (U : Matrix (Λ → Fin (twoS + 1)) (Λ → Fin (twoS + 1)) ℂ) =
        spinHamiltonian twoS Λ J 0 ∧
      (U : Matrix (Λ → Fin (twoS + 1)) (Λ → Fin (twoS + 1)) ℂ) *
          (∑ x : Λ, siteOp (twoS + 1) x (spinOp twoS 2)) *
          star (U : Matrix (Λ → Fin (twoS + 1)) (Λ → Fin (twoS + 1)) ℂ) =
        -(∑ x : Λ, siteOp (twoS + 1) x (spinOp twoS 2)) ∧
      (U : Matrix (Λ → Fin (twoS + 1)) (Λ → Fin (twoS + 1)) ℂ) *
          spinHamiltonian twoS Λ J (-h) *
          star (U : Matrix (Λ → Fin (twoS + 1)) (Λ → Fin (twoS + 1)) ℂ) =
        spinHamiltonian twoS Λ J h :=
  unitary_conj_siteSpinHamiltonian twoS (fun k (x : Λ) (y : Λ) ↦ J k (x.1 - y.1)) h

private lemma gibbsPartition_unitary_conj {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) (H : Matrix m m ℂ) :
    gibbsPartition ((U : Matrix m m ℂ) * H * star (U : Matrix m m ℂ)) = gibbsPartition H := by
  rw [gibbsPartition_def, gibbsPartition_def,
    show -((U : Matrix m m ℂ) * H * star (U : Matrix m m ℂ)) =
      (U : Matrix m m ℂ) * (-H) * star (U : Matrix m m ℂ) by noncomm_ring,
    exp_unitary_conj', Matrix.trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self U, one_mul]

/-- Evenness of the finite-volume free energy in the magnetic field:
$f_\Lambda(\beta, -h) = f_\Lambda(\beta, h)$. -/
theorem finiteFreeEnergy_neg_field {d : ℕ} (twoS : ℕ) (Λ : Finset (Fin d → ℤ))
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (β h : ℝ) :
    finiteFreeEnergy twoS Λ J β (-h) = finiteFreeEnergy twoS Λ J β h := by
  obtain ⟨U, _, _, hU⟩ := exists_unitary_spinFlip_spinHamiltonian twoS Λ J h
  have hβU : β • spinHamiltonian twoS Λ J h =
      (U : Matrix (Λ → Fin (twoS + 1)) (Λ → Fin (twoS + 1)) ℂ) *
        (β • spinHamiltonian twoS Λ J (-h)) *
        star (U : Matrix (Λ → Fin (twoS + 1)) (Λ → Fin (twoS + 1)) ℂ) := by
    rw [← hU, RCLike.real_smul_eq_coe_smul (K := ℂ), ← Algebra.smul_mul_assoc,
      ← Algebra.mul_smul_comm, ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have hpart : spinPartition twoS Λ J β (-h) = spinPartition twoS Λ J β h := by
    rw [spinPartition_def, spinPartition_def, hβU, gibbsPartition_unitary_conj]
  simp only [finiteFreeEnergy_def, hpart]

private lemma comm_sum_spinOp_two_single {V : Type*} [Fintype V] [DecidableEq V]
    (twoS : ℕ) (x : V) (k : Fin 3) :
    (∑ z : V, siteOp (twoS + 1) z (spinOp twoS 2)) * siteOp (twoS + 1) x (spinOp twoS k) -
      siteOp (twoS + 1) x (spinOp twoS k) * (∑ z : V, siteOp (twoS + 1) z (spinOp twoS 2)) =
      siteOp (twoS + 1) x (spinOp twoS 2 * spinOp twoS k - spinOp twoS k * spinOp twoS 2) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single x]
  · rw [siteOp_mul, siteOp_mul, show spinOp twoS 2 * spinOp twoS k -
      spinOp twoS k * spinOp twoS 2 = spinOp twoS 2 * spinOp twoS k +
      (-1 : ℂ) • (spinOp twoS k * spinOp twoS 2) by simp [sub_eq_add_neg],
      siteOp_add, siteOp_smul]; simp [sub_eq_add_neg]
  · intro z _ hzx
    rw [(siteOp_commute_of_ne (twoS + 1) hzx (spinOp twoS 2) (spinOp twoS k)).eq, sub_self]
  · simp

/-- When $J_0 = J_1$ (XXZ spin symmetry around the third axis), the total third-component spin
$\sum_{x \in \Lambda} S_x^{(3)}$ commutes with the zero-field Hamiltonian $H_\Lambda(J, 0)$. -/
theorem commute_sum_spinOp_two_spinHamiltonian_zero {d : ℕ} (twoS : ℕ)
    (Λ : Finset (Fin d → ℤ)) (J : Fin 3 → (Fin d → ℤ) → ℝ)
    (hJ12 : ∀ z, J 0 z = J 1 z) :
    Commute (∑ x : Λ, siteOp (twoS + 1) x (spinOp twoS 2)) (spinHamiltonian twoS Λ J 0) := by
  rw [Commute, SemiconjBy, ← sub_eq_zero]
  let M : Matrix (Λ → Fin (twoS + 1)) (Λ → Fin (twoS + 1)) ℂ :=
    ∑ z : Λ, siteOp (twoS + 1) z (spinOp twoS 2)
  have hpair : ∀ (x y : Λ) (k : Fin 3),
      M * (siteOp (twoS + 1) x (spinOp twoS k) * siteOp (twoS + 1) y (spinOp twoS k)) -
        (siteOp (twoS + 1) x (spinOp twoS k) * siteOp (twoS + 1) y (spinOp twoS k)) * M =
      (M * siteOp (twoS + 1) x (spinOp twoS k) - siteOp (twoS + 1) x (spinOp twoS k) * M) *
          siteOp (twoS + 1) y (spinOp twoS k) +
        siteOp (twoS + 1) x (spinOp twoS k) *
          (M * siteOp (twoS + 1) y (spinOp twoS k) -
            siteOp (twoS + 1) y (spinOp twoS k) * M) := fun x y k ↦ by noncomm_ring
  have h01 : ∀ x y : Λ,
      M * (siteOp (twoS + 1) x (spinOp twoS 0) * siteOp (twoS + 1) y (spinOp twoS 0) +
          siteOp (twoS + 1) x (spinOp twoS 1) * siteOp (twoS + 1) y (spinOp twoS 1)) -
        (siteOp (twoS + 1) x (spinOp twoS 0) * siteOp (twoS + 1) y (spinOp twoS 0) +
          siteOp (twoS + 1) x (spinOp twoS 1) * siteOp (twoS + 1) y (spinOp twoS 1)) * M = 0 := by
    intro x y
    have hc0 : ∀ z : Λ,
        M * siteOp (twoS + 1) z (spinOp twoS 0) - siteOp (twoS + 1) z (spinOp twoS 0) * M =
          Complex.I • siteOp (twoS + 1) z (spinOp twoS 1) := fun z ↦ by
      dsimp only [M]; rw [comm_sum_spinOp_two_single twoS z 0, comm_spinOp_two_zero, siteOp_smul]
    have hc1 : ∀ z : Λ,
        M * siteOp (twoS + 1) z (spinOp twoS 1) - siteOp (twoS + 1) z (spinOp twoS 1) * M =
          (-Complex.I) • siteOp (twoS + 1) z (spinOp twoS 0) := fun z ↦ by
      dsimp only [M]; rw [comm_sum_spinOp_two_single twoS z 1,
        show spinOp twoS 2 * spinOp twoS 1 - spinOp twoS 1 * spinOp twoS 2 =
          -(Complex.I • spinOp twoS 0) by rw [← comm_spinOp_one_two, neg_sub],
        ← neg_smul, siteOp_smul]
    rw [mul_add, add_mul, show ∀ a b c d : Matrix (Λ → Fin (twoS + 1)) (Λ → Fin (twoS + 1)) ℂ,
      (a + b) - (c + d) = (a - c) + (b - d) from fun _ _ _ _ ↦ by abel,
      hpair x y 0, hpair x y 1, hc0 x, hc0 y, hc1 x, hc1 y]
    simp only [neg_smul, neg_mul, mul_neg, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    abel
  have h2 : ∀ x y : Λ,
      M * (siteOp (twoS + 1) x (spinOp twoS 2) * siteOp (twoS + 1) y (spinOp twoS 2)) -
        (siteOp (twoS + 1) x (spinOp twoS 2) * siteOp (twoS + 1) y (spinOp twoS 2)) * M = 0 := by
    intro x y
    have hc2 : ∀ z : Λ,
        M * siteOp (twoS + 1) z (spinOp twoS 2) - siteOp (twoS + 1) z (spinOp twoS 2) * M = 0 := by
      intro z; dsimp only [M]; rw [comm_sum_spinOp_two_single twoS z 2, sub_self, siteOp_zero]
    rw [hpair x y 2, hc2 x, hc2 y, zero_mul, mul_zero, add_zero]
  change M * spinHamiltonian twoS Λ J 0 - spinHamiltonian twoS Λ J 0 * M = 0
  rw [spinHamiltonian_def]
  simp only [Complex.ofReal_zero, zero_smul, sub_zero, mul_neg, neg_mul, neg_sub_neg,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
  rw [Fin.sum_univ_three]
  have hsum2 : (∑ x : Λ, ∑ y : Λ, (J 2 (x.1 - y.1) : ℂ) •
      (siteOp (twoS + 1) x (spinOp twoS 2) * siteOp (twoS + 1) y (spinOp twoS 2) * M -
        M * (siteOp (twoS + 1) x (spinOp twoS 2) * siteOp (twoS + 1) y (spinOp twoS 2)))) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by
      rw [← neg_sub (M * _), h2 x y, neg_zero, smul_zero]
  rw [hsum2, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rw [← hJ12 (x.1 - y.1), ← smul_add,
    show (siteOp (twoS + 1) x (spinOp twoS 0) * siteOp (twoS + 1) y (spinOp twoS 0) * M -
        M * (siteOp (twoS + 1) x (spinOp twoS 0) * siteOp (twoS + 1) y (spinOp twoS 0))) +
      (siteOp (twoS + 1) x (spinOp twoS 1) * siteOp (twoS + 1) y (spinOp twoS 1) * M -
        M * (siteOp (twoS + 1) x (spinOp twoS 1) * siteOp (twoS + 1) y (spinOp twoS 1))) =
      -(M * (siteOp (twoS + 1) x (spinOp twoS 0) * siteOp (twoS + 1) y (spinOp twoS 0) +
          siteOp (twoS + 1) x (spinOp twoS 1) * siteOp (twoS + 1) y (spinOp twoS 1)) -
        (siteOp (twoS + 1) x (spinOp twoS 0) * siteOp (twoS + 1) y (spinOp twoS 0) +
          siteOp (twoS + 1) x (spinOp twoS 1) * siteOp (twoS + 1) y (spinOp twoS 1)) * M) by
      noncomm_ring,
    h01 x y, neg_zero, smul_zero]

/-! ### Lie--Trotter Transverse Spin Correlation Bounds -/

private lemma entryDom_finset_sum {α ι : Type*} (s : Finset ι)
    (A B : ι → Matrix α α ℂ) (h : ∀ i ∈ s, EntryDom (A i) (B i)) :
    EntryDom (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using EntryDom.one.smul_nonneg (le_refl (0 : ℝ))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma entryDom_siteOp {V : Type*} (n : ℕ) (x : V)
    {A B : Matrix (Fin n) (Fin n) ℂ} (h : EntryDom A B) :
    EntryDom (siteOp n x A) (siteOp n x B) := by
  intro σ τ
  by_cases hagree : ∀ y, y ≠ x → σ y = τ y
  · rw [siteOp_apply_of_agree n x A hagree, siteOp_apply_of_agree n x B hagree]
    exact h (σ x) (τ x)
  · push Not at hagree; obtain ⟨y, hy, hσ⟩ := hagree
    rw [siteOp_apply_of_ne n x A hy hσ, siteOp_apply_of_ne n x B hy hσ]
    exact ⟨by simp, by simp⟩

private lemma entryDom_spinPlus (twoS : ℕ) : EntryDom (spinPlus twoS) (spinPlus twoS) := by
  intro i j
  have hre := spinPlus_nonneg_re twoS i j
  have him := spinPlus_im_zero twoS i j
  refine ⟨?_, him⟩
  rw [show spinPlus twoS i j = ((spinPlus twoS i j).re : ℂ) from Complex.ext rfl him,
    Complex.norm_real, Real.norm_of_nonneg hre, Complex.ofReal_re]

private lemma entryDom_spinMinus (twoS : ℕ) : EntryDom (spinMinus twoS) (spinMinus twoS) := by
  intro i j
  have hre := spinMinus_nonneg_re twoS i j
  have him := spinMinus_im_zero twoS i j
  refine ⟨?_, him⟩
  rw [show spinMinus twoS i j = ((spinMinus twoS i j).re : ℂ) from Complex.ext rfl him,
    Complex.norm_real, Real.norm_of_nonneg hre, Complex.ofReal_re]

private lemma entryDom_spinOp_one_zero (twoS : ℕ) : EntryDom (spinOp twoS 1) (spinOp twoS 0) := by
  intro i j
  refine ⟨norm_spinOp_two_entry_le_spinOp_one twoS i j, ?_⟩
  have hconj := congr_fun₂ (spinOp_one_conj twoS) i j
  simp only [Matrix.map_apply, Complex.star_def] at hconj
  exact Complex.conj_eq_iff_im.mp hconj

private lemma siteOp_sub' {V : Type*} (n : ℕ) (x : V) (A B : Matrix (Fin n) (Fin n) ℂ) :
    siteOp n x (A - B) = siteOp n x A - siteOp n x B := by
  rw [sub_eq_add_neg, show -B = (-1 : ℂ) • B by simp, siteOp_add, siteOp_smul]
  simp [sub_eq_add_neg]

private lemma xy_interaction_eq_ladder {α : Type*} [Fintype α]
    (c₀ c₁ : ℝ) (Px Mx Py My : Matrix α α ℂ) :
    (c₀ : ℂ) • (((1 / 2 : ℂ) • (Px + Mx)) * ((1 / 2 : ℂ) • (Py + My))) +
      (c₁ : ℂ) • (((-Complex.I / 2) • (Px - Mx)) * ((-Complex.I / 2) • (Py - My))) =
    ((c₀ - c₁) / 4 : ℝ) • (Px * Py + Mx * My) +
      ((c₀ + c₁) / 4 : ℝ) • (Px * My + Mx * Py) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_ofNat, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  linear_combination ((1 / 4 : ℂ) * c₁ * (Px i k - Mx i k) * (Py k j - My k j)) * Complex.I_mul_I

private lemma norm_gibbsExpectation_siteSpinHamiltonian_spinTwo_le_spinOne
    {V : Type*} [Fintype V] [DecidableEq V] (twoS : ℕ)
    (c : Fin 3 → V → V → ℝ) {β : ℝ} (hβ : 0 ≤ β) (h : ℝ)
    (hc : ∀ x y : V, |c 1 x y| ≤ c 0 x y) (x y : V) :
    ‖gibbsExpectation (β • siteSpinHamiltonian twoS c h)
        (siteOp (twoS + 1) x (spinOp twoS 1) * siteOp (twoS + 1) y (spinOp twoS 1))‖ ≤
      (gibbsExpectation (β • siteSpinHamiltonian twoS c h)
        (siteOp (twoS + 1) x (spinOp twoS 0) * siteOp (twoS + 1) y (spinOp twoS 0))).re := by
  let sz : (V → Fin (twoS + 1)) → V → ℝ := fun σ v ↦ spinVal twoS - (σ v : ℝ)
  let d_diag : (V → Fin (twoS + 1)) → ℝ := fun σ ↦
    β * (∑ u : V, ∑ v : V, c 2 u v * (sz σ u * sz σ v) + h * ∑ u : V, sz σ u)
  let K : Matrix (V → Fin (twoS + 1)) (V → Fin (twoS + 1)) ℂ :=
    β • ∑ u : V, ∑ v : V,
      ((c 0 u v : ℂ) • (siteOp (twoS + 1) u (spinOp twoS 0) *
          siteOp (twoS + 1) v (spinOp twoS 0)) +
       (c 1 u v : ℂ) • (siteOp (twoS + 1) u (spinOp twoS 1) *
          siteOp (twoS + 1) v (spinOp twoS 1)))
  have hD_eq : β • (∑ u : V, ∑ v : V, (c 2 u v : ℂ) •
        (siteOp (twoS + 1) u (spinOp twoS 2) * siteOp (twoS + 1) v (spinOp twoS 2)) +
      (h : ℂ) • ∑ u : V, siteOp (twoS + 1) u (spinOp twoS 2)) =
      Matrix.diagonal (fun σ ↦ (d_diag σ : ℂ)) := by
    simp only [spinOp_two, siteOp_diagonal, Matrix.diagonal_mul_diagonal]
    ext σ τ
    by_cases hστ : σ = τ
    · subst hστ
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.diagonal_apply_eq, Complex.real_smul, smul_eq_mul, d_diag, sz]
      push_cast; rfl
    · simp [hστ, Matrix.smul_apply, Matrix.sum_apply]
  have hdecomp : -(β • siteSpinHamiltonian twoS c h) =
      Matrix.diagonal (fun σ ↦ (d_diag σ : ℂ)) + K := by
    rw [← hD_eq]
    dsimp only [siteSpinHamiltonian, K]
    simp only [Fin.sum_univ_three, Finset.sum_add_distrib, smul_sub, neg_sub, smul_add, smul_neg]
    abel
  have hK_dom : EntryDom K K := by
    refine EntryDom.smul_nonneg hβ (entryDom_finset_sum Finset.univ _ _ fun u _ ↦
      entryDom_finset_sum Finset.univ _ _ fun v _ ↦ ?_)
    rw [spinOp_zero, spinOp_one, siteOp_smul, siteOp_smul, siteOp_smul, siteOp_smul,
      siteOp_add, siteOp_add, siteOp_sub', siteOp_sub', xy_interaction_eq_ladder]
    obtain ⟨hc_lo, hc_hi⟩ := abs_le.mp (hc u v)
    have hPu := entryDom_siteOp (twoS + 1) u (entryDom_spinPlus twoS)
    have hMu := entryDom_siteOp (twoS + 1) u (entryDom_spinMinus twoS)
    have hPv := entryDom_siteOp (twoS + 1) v (entryDom_spinPlus twoS)
    have hMv := entryDom_siteOp (twoS + 1) v (entryDom_spinMinus twoS)
    exact ((hPu.mul hPv).add (hMu.mul hMv)).smul_nonneg (by linarith) |>.add
      (((hPu.mul hMv).add (hMu.mul hPv)).smul_nonneg (by linarith))
  let O := siteOp (twoS + 1) x (spinOp twoS 1) * siteOp (twoS + 1) y (spinOp twoS 1)
  let Opos := siteOp (twoS + 1) x (spinOp twoS 0) * siteOp (twoS + 1) y (spinOp twoS 0)
  have hO_dom : EntryDom O Opos :=
    (entryDom_siteOp (twoS + 1) x (entryDom_spinOp_one_zero twoS)).mul
      (entryDom_siteOp (twoS + 1) y (entryDom_spinOp_one_zero twoS))
  have htr := norm_trace_mul_exp_diagonal_add_le d_diag K O Opos hK_dom hO_dom
  rw [← hdecomp, Matrix.trace_mul_comm O, Matrix.trace_mul_comm Opos] at htr
  have hZ : 0 < gibbsPartition (β • siteSpinHamiltonian twoS c h) :=
    gibbsPartition_pos (isHermitian_smul_real' (isHermitian_siteSpinHamiltonian twoS c h) β)
  rw [gibbsExpectation_def, gibbsExpectation_def, ← Complex.ofReal_inv, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hZ.le), Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr hZ.le)

/-- **Lie--Trotter transverse spin correlation inequality (finite volume)**: when $\beta \ge 0$
and $|J_1(x - y)| \le J_0(x - y)$ for all $x, y \in \Lambda$,
$|\omega_{\Lambda, \beta, h}(S_x^{(2)} S_y^{(2)})| \le
\mathrm{Re}\,\omega_{\Lambda, \beta, h}(S_x^{(1)} S_y^{(1)})$. -/
theorem norm_finiteGibbsState_spinTwo_le_spinOne {d : ℕ} (twoS : ℕ)
    (Λ : Finset (Fin d → ℤ)) (J : Fin 3 → (Fin d → ℤ) → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (h : ℝ)
    (hJ : ∀ x y : Λ, |J 1 (x.1 - y.1)| ≤ J 0 (x.1 - y.1)) (x y : Λ) :
    ‖finiteGibbsState twoS Λ J β h
        (siteOp (twoS + 1) x (spinOp twoS 1) * siteOp (twoS + 1) y (spinOp twoS 1))‖ ≤
      (finiteGibbsState twoS Λ J β h
        (siteOp (twoS + 1) x (spinOp twoS 0) * siteOp (twoS + 1) y (spinOp twoS 0))).re :=
  norm_gibbsExpectation_siteSpinHamiltonian_spinTwo_le_spinOne twoS
    (fun k (u : Λ) (v : Λ) ↦ J k (u.1 - v.1)) hβ h hJ x y

/-- Pointwise domination $|J_1(z)| \le J_0(z)$ of summable lattice couplings transfers to their
torus periodizations: $|J_{1, \ell}^{\mathrm{per}}(u)| \le J_{0, \ell}^{\mathrm{per}}(u)$. -/
theorem abs_periodicCoupling_le {d ℓ : ℕ} (hℓ : 0 < ℓ)
    {J₁ J₀ : (Fin d → ℤ) → ℝ} (hJ₁ : Summable J₁) (hJ₀ : Summable J₀)
    (hJ : ∀ z : Fin d → ℤ, |J₁ z| ≤ J₀ z) (u : TorusSite d ℓ) :
    |periodicCoupling d ℓ J₁ u| ≤ periodicCoupling d ℓ J₀ u := by
  rw [periodicCoupling_def, periodicCoupling_def, ← Real.norm_eq_abs]
  have hs₁ := summable_periodicCoupling_of_summable hℓ hJ₁ u
  have hs₀ := summable_periodicCoupling_of_summable hℓ hJ₀ u
  exact (norm_tsum_le_tsum_norm hs₁.norm).trans
    (hs₁.norm.tsum_le_tsum (fun z ↦ by simpa only [Real.norm_eq_abs] using hJ _) hs₀)

/-- **Lie--Trotter transverse spin correlation inequality (periodic torus)**: when $\beta \ge 0$
and $|J_{1, \ell}^{\mathrm{per}}(x - y)| \le J_{0, \ell}^{\mathrm{per}}(x - y)$ on
`TorusSite d ℓ`, $|\omega_{\ell, \beta, h}^{\mathrm{per}}(S_x^{(2)} S_y^{(2)})| \le
\mathrm{Re}\,\omega_{\ell, \beta, h}^{\mathrm{per}}(S_x^{(1)} S_y^{(1)})$. -/
theorem norm_periodicGibbsState_spinTwo_le_spinOne {d : ℕ} (twoS ℓ : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) {β : ℝ} (hβ : 0 ≤ β) (h : ℝ)
    (hJ : ∀ x y : TorusSite d ℓ,
      |periodicCoupling d ℓ (J 1) (x - y)| ≤ periodicCoupling d ℓ (J 0) (x - y))
    (x y : TorusSite d ℓ) :
    ‖periodicGibbsState twoS ℓ J β h
        (siteOp (twoS + 1) x (spinOp twoS 1) * siteOp (twoS + 1) y (spinOp twoS 1))‖ ≤
      (periodicGibbsState twoS ℓ J β h
        (siteOp (twoS + 1) x (spinOp twoS 0) * siteOp (twoS + 1) y (spinOp twoS 0))).re :=
  norm_gibbsExpectation_siteSpinHamiltonian_spinTwo_le_spinOne twoS
    (fun k u v ↦ periodicCoupling d ℓ (J k) (u - v)) hβ h hJ x y

/-- Periodized Lie--Trotter transverse spin correlation inequality deduced directly from pointwise
lattice coupling domination $|J_1(z)| \le J_0(z)$ for summable couplings on `TorusSite d ℓ`
($\ell > 0$). -/
theorem norm_periodicGibbsState_spinTwo_le_spinOne_of_le {d ℓ : ℕ} (hℓ : 0 < ℓ) (twoS : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (hJ_sum : ∀ k, Summable (J k))
    {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) (hJ : ∀ z : Fin d → ℤ, |J 1 z| ≤ J 0 z)
    (x y : TorusSite d ℓ) :
    ‖periodicGibbsState twoS ℓ J β h
        (siteOp (twoS + 1) x (spinOp twoS 1) * siteOp (twoS + 1) y (spinOp twoS 1))‖ ≤
      (periodicGibbsState twoS ℓ J β h
        (siteOp (twoS + 1) x (spinOp twoS 0) * siteOp (twoS + 1) y (spinOp twoS 0))).re :=
  norm_periodicGibbsState_spinTwo_le_spinOne twoS ℓ J hβ h
    (fun u v ↦ abs_periodicCoupling_le hℓ (hJ_sum 1) (hJ_sum 0) hJ (u - v)) x y

/-- **Zero-temperature transverse spin correlation inequality (finite volume)**: when
$|J_1(x - y)| \le J_0(x - y)$ for all $x, y \in \Lambda$,
$|\omega_{\Lambda, \infty, h}(S_x^{(2)} S_y^{(2)})| \le
\mathrm{Re}\,\omega_{\Lambda, \infty, h}(S_x^{(1)} S_y^{(1)})$. -/
theorem norm_groundStateExpectation_spinTwo_le_spinOne {d : ℕ} (twoS : ℕ)
    (Λ : Finset (Fin d → ℤ)) (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ)
    (hJ : ∀ x y : Λ, |J 1 (x.1 - y.1)| ≤ J 0 (x.1 - y.1)) (x y : Λ) :
    ‖groundStateExpectation twoS Λ J h
        (siteOp (twoS + 1) x (spinOp twoS 1) * siteOp (twoS + 1) y (spinOp twoS 1))‖ ≤
      (groundStateExpectation twoS Λ J h
        (siteOp (twoS + 1) x (spinOp twoS 0) * siteOp (twoS + 1) y (spinOp twoS 0))).re := by
  refine le_of_tendsto_of_tendsto
    (tendsto_finiteGibbsState_atTop twoS Λ J h _).norm
    ((Complex.continuous_re.tendsto _).comp (tendsto_finiteGibbsState_atTop twoS Λ J h _)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
  exact norm_finiteGibbsState_spinTwo_le_spinOne twoS Λ J hβ h hJ x y

/-- **Zero-temperature transverse spin correlation inequality (periodic torus)**: when
$|J_{1, \ell}^{\mathrm{per}}(x - y)| \le J_{0, \ell}^{\mathrm{per}}(x - y)$ on `TorusSite d ℓ`,
$|\omega_{\ell, \infty, h}^{\mathrm{per}}(S_x^{(2)} S_y^{(2)})| \le
\mathrm{Re}\,\omega_{\ell, \infty, h}^{\mathrm{per}}(S_x^{(1)} S_y^{(1)})$. -/
theorem norm_periodicGroundStateExpectation_spinTwo_le_spinOne {d : ℕ} (twoS ℓ : ℕ)
    (J : Fin 3 → (Fin d → ℤ) → ℝ) (h : ℝ)
    (hJ : ∀ x y : TorusSite d ℓ,
      |periodicCoupling d ℓ (J 1) (x - y)| ≤ periodicCoupling d ℓ (J 0) (x - y))
    (x y : TorusSite d ℓ) :
    ‖periodicGroundStateExpectation twoS ℓ J h
        (siteOp (twoS + 1) x (spinOp twoS 1) * siteOp (twoS + 1) y (spinOp twoS 1))‖ ≤
      (periodicGroundStateExpectation twoS ℓ J h
        (siteOp (twoS + 1) x (spinOp twoS 0) * siteOp (twoS + 1) y (spinOp twoS 0))).re := by
  refine le_of_tendsto_of_tendsto
    (tendsto_periodicGibbsState_atTop twoS ℓ J h _).norm
    ((Complex.continuous_re.tendsto _).comp (tendsto_periodicGibbsState_atTop twoS ℓ J h _)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
  exact norm_periodicGibbsState_spinTwo_le_spinOne twoS ℓ J hβ h hJ x y

/-- Periodized zero-temperature transverse spin correlation inequality deduced directly from
pointwise lattice coupling domination $|J_1(z)| \le J_0(z)$ for summable couplings on
`TorusSite d ℓ` ($\ell > 0$). -/
theorem norm_periodicGroundStateExpectation_spinTwo_le_spinOne_of_le {d ℓ : ℕ} (hℓ : 0 < ℓ)
    (twoS : ℕ) (J : Fin 3 → (Fin d → ℤ) → ℝ) (hJ_sum : ∀ k, Summable (J k)) (h : ℝ)
    (hJ : ∀ z : Fin d → ℤ, |J 1 z| ≤ J 0 z) (x y : TorusSite d ℓ) :
    ‖periodicGroundStateExpectation twoS ℓ J h
        (siteOp (twoS + 1) x (spinOp twoS 1) * siteOp (twoS + 1) y (spinOp twoS 1))‖ ≤
      (periodicGroundStateExpectation twoS ℓ J h
        (siteOp (twoS + 1) x (spinOp twoS 0) * siteOp (twoS + 1) y (spinOp twoS 0))).re :=
  norm_periodicGroundStateExpectation_spinTwo_le_spinOne twoS ℓ J h
    (fun u v ↦ abs_periodicCoupling_le hℓ (hJ_sum 1) (hJ_sum 0) hJ (u - v)) x y

end QuantumSpin
