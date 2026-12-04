module

public import PaperLib.Analysis.Matrix.UnitarySVD
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumWalkSVD.ReflectionWalk
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quantum Fourier Transform, Phase Estimation, and QPE Singular Vector Transition

This module develops the $t$-qubit quantum Fourier transform $F_t$, the quantum phase estimation
circuit $U_{\mathrm{PE}}(W, t)$ for a unitary operator $W$, the signed phase angle decomposition
$\tilde{\theta}_m$, and the finite-precision QPE singular vector transition circuit
$U_{\mathrm{SVT}}(W, t)$ together with its $O(\varepsilon)$ non-dyadic approximation error bound.

## Main declarations

- `PaperLib.QuantumInformation.qftMatrix`, `PaperLib.QuantumInformation.qftMatrix_def`,
  `PaperLib.QuantumInformation.qftMatrix_apply`,
  `PaperLib.QuantumInformation.qftMatrix_mem_unitaryGroup`.
- `PaperLib.QuantumInformation.qpeControlledPow`,
  `PaperLib.QuantumInformation.qpeControlledPow_def`,
  `PaperLib.QuantumInformation.qpeControlledPow_apply`,
  `PaperLib.QuantumInformation.qpeControlledPow_mem_unitaryGroup`.
- `PaperLib.QuantumInformation.qpeUnitary`, `PaperLib.QuantumInformation.qpeUnitary_def`,
  `PaperLib.QuantumInformation.qpeUnitary_apply`,
  `PaperLib.QuantumInformation.qpeUnitary_mem_unitaryGroup`,
  `PaperLib.QuantumInformation.qpePhaseAmp`, `PaperLib.QuantumInformation.qpePhaseAmp_def`,
  `PaperLib.QuantumInformation.qpeUnitary_mulVec_zero_eigenvector`.
- `PaperLib.QuantumInformation.signedPhaseAngle`,
  `PaperLib.QuantumInformation.signedPhaseAngle_def`,
  `PaperLib.QuantumInformation.qpeControlledPhase`,
  `PaperLib.QuantumInformation.qpeControlledPhase_def`,
  `PaperLib.QuantumInformation.qpeControlledPhase_apply`,
  `PaperLib.QuantumInformation.qpeControlledPhase_mem_unitaryGroup`.
- `PaperLib.QuantumInformation.qpeSingularVectorStep`,
  `PaperLib.QuantumInformation.qpeSingularVectorStep_def`,
  `PaperLib.QuantumInformation.qpeSingularVectorStep_mem_unitaryGroup`,
  `PaperLib.QuantumInformation.qpeSingularVectorStep_error_bound`.
- `PaperLib.QuantumInformation.qpeSingularVectorStep_sub_mulVec_left_counterexample`.
-/

public section

open scoped Matrix Kronecker InnerProductSpace

namespace PaperLib.QuantumInformation

section Helpers
private lemma star_mulVec_dotProduct {α ι : Type*} [Fintype α] [Fintype ι]
    (M : Matrix α ι ℂ) (u : ι → ℂ) (y : α → ℂ) :
    star (M *ᵥ u) ⬝ᵥ y = star u ⬝ᵥ (Mᴴ *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma isometry_mulVec_dotProduct {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    {M : Matrix α ι ℂ} (hM : Mᴴ * M = 1) (u₁ u₂ : ι → ℂ) :
    star (M *ᵥ u₁) ⬝ᵥ (M *ᵥ u₂) = star u₁ ⬝ᵥ u₂ := by
  rw [star_mulVec_dotProduct, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
private lemma cross_isometry_mulVec_dotProduct {α ι κ : Type*} [Fintype α] [Fintype ι] [Fintype κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A) (u : ι → ℂ) (v : κ → ℂ) :
    star (M *ᵥ u) ⬝ᵥ (N *ᵥ v) = ((s⁻¹ : ℝ) : ℂ) * (star u ⬝ᵥ (A *ᵥ v)) := by
  rw [star_mulVec_dotProduct, Matrix.mulVec_mulVec, hMN, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
private lemma dotProduct_comm_star {α : Type*} [Fintype α] (x y : α → ℂ) :
    star x ⬝ᵥ y = star (star y ⬝ᵥ x) := by simp [dotProduct, star_sum, mul_comm]
private lemma dotProduct_self_eq_sum_normSq {α : Type*} [Fintype α] (z : α → ℂ) :
    star z ⬝ᵥ z = ((∑ a : α, Complex.normSq (z a) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_comm, Complex.star_def, Complex.mul_conj]
private lemma eq_zero_of_dotProduct_self_eq_zero {α : Type*} [Fintype α] {z : α → ℂ}
    (hz : star z ⬝ᵥ z = 0) : z = 0 := by
  rw [dotProduct_self_eq_sum_normSq, Complex.ofReal_eq_zero] at hz
  ext a; exact Complex.normSq_eq_zero.mp (Finset.sum_eq_zero_iff_of_nonneg
    (fun b _ ↦ Complex.normSq_nonneg (z b)) |>.mp hz a (Finset.mem_univ a))
private lemma norm_sq_toLp_eq_re_dotProduct {α : Type*} [Fintype α] (z : α → ℂ) :
    ‖WithLp.toLp 2 z‖ ^ 2 = (star z ⬝ᵥ z).re := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct_self_eq_sum_normSq, Complex.ofReal_re]
  simp [Complex.normSq_eq_norm_sq]
private lemma norm_sq_toLp_smul {α : Type*} [Fintype α] (c : ℂ) (x : α → ℂ) :
    ‖WithLp.toLp 2 (c • x)‖ ^ 2 = ‖c‖ ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [norm_sq_toLp_eq_re_dotProduct, norm_sq_toLp_eq_re_dotProduct, star_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm (star c) c,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]

private lemma norm_sq_toLp_add_of_dotProduct_eq_zero {α : Type*} [Fintype α] {x y : α → ℂ}
    (hxy : star x ⬝ᵥ y = 0) :
    ‖WithLp.toLp 2 (x + y)‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 + ‖WithLp.toLp 2 y‖ ^ 2 := by
  rw [norm_sq_toLp_eq_re_dotProduct, norm_sq_toLp_eq_re_dotProduct, norm_sq_toLp_eq_re_dotProduct]
  have hyx : star y ⬝ᵥ x = 0 := by rw [dotProduct_comm_star, hxy, star_zero]
  have hsum : star (x + y) ⬝ᵥ (x + y) = star x ⬝ᵥ x + star y ⬝ᵥ y := by
    simp only [star_add, add_dotProduct, dotProduct_add, hxy, hyx, add_zero, zero_add]
  rw [hsum, Complex.add_re]

private lemma norm_sq_toLp_sum_of_pairwise_dotProduct_eq_zero {α ι : Type*} [Fintype α]
    (s : Finset ι) (f : ι → (α → ℂ))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → star (f i) ⬝ᵥ f j = 0) :
    ‖WithLp.toLp 2 (∑ i ∈ s, f i)‖ ^ 2 = ∑ i ∈ s, ‖WithLp.toLp 2 (f i)‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have horth : star (f a) ⬝ᵥ (∑ i ∈ s, f i) = 0 := by
      rw [dotProduct_sum]; exact Finset.sum_eq_zero fun i hi ↦
        hpair a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    rw [norm_sq_toLp_add_of_dotProduct_eq_zero horth,
      ih (fun i hi j hj hij ↦ hpair i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij)]

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat,
    one_div]

private lemma residual_dotProduct_self {α ι κ : Type*} [Fintype α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : ι → ℂ} {v : κ → ℂ} {σ : ℝ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (hAv : A *ᵥ v = (σ : ℂ) • u) :
    let c : ℝ := σ / s
    star (N *ᵥ v - (c : ℂ) • (M *ᵥ u)) ⬝ᵥ (N *ᵥ v - (c : ℂ) • (M *ᵥ u)) =
      ((1 - c ^ 2 : ℝ) : ℂ) := by
  intro c
  have hMM : star (M *ᵥ u) ⬝ᵥ (M *ᵥ u) = 1 := by rw [isometry_mulVec_dotProduct hM, hu]
  have hNN : star (N *ᵥ v) ⬝ᵥ (N *ᵥ v) = 1 := by rw [isometry_mulVec_dotProduct hN, hv]
  have hMNuv : star (M *ᵥ u) ⬝ᵥ (N *ᵥ v) = (c : ℂ) := by
    rw [cross_isometry_mulVec_dotProduct hMN, hAv, dotProduct_smul, smul_eq_mul, hu, mul_one]
    push_cast [c]; ring
  have hNMvu : star (N *ᵥ v) ⬝ᵥ (M *ᵥ u) = (c : ℂ) := by
    rw [dotProduct_comm_star, hMNuv, Complex.star_def, Complex.conj_ofReal]
  simp only [star_sub, star_smul, Complex.star_def, Complex.conj_ofReal,
    sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hNN, hMM, hMNuv, hNMvu]
  push_cast; ring

private lemma singularWalkBasis_dots {α ι κ : Type*} [Fintype α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : ι → ℂ} {v : κ → ℂ} {σ : ℝ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (hσ : 0 ≤ σ) (hs : 0 < s) (hlt : σ / s < 1) (hAv : A *ᵥ v = (σ : ℂ) • u) :
    star (singularWalkBasis1 M u) ⬝ᵥ singularWalkBasis1 M u = 1 ∧
      star (singularWalkBasis1 M u) ⬝ᵥ singularWalkBasis2 M N u v σ s = 0 ∧
      star (singularWalkBasis2 M N u v σ s) ⬝ᵥ singularWalkBasis1 M u = 0 ∧
      star (singularWalkBasis2 M N u v σ s) ⬝ᵥ singularWalkBasis2 M N u v σ s = 1 := by
  have h11 : star (singularWalkBasis1 M u) ⬝ᵥ singularWalkBasis1 M u = 1 := by
    rw [singularWalkBasis1_def, isometry_mulVec_dotProduct hM, hu]
  have hMNuv : star (M *ᵥ u) ⬝ᵥ (N *ᵥ v) = ((σ / s : ℝ) : ℂ) := by
    rw [cross_isometry_mulVec_dotProduct hMN, hAv, dotProduct_smul, smul_eq_mul, hu, mul_one]
    push_cast; ring
  have h12 : star (singularWalkBasis1 M u) ⬝ᵥ singularWalkBasis2 M N u v σ s = 0 := by
    rw [singularWalkBasis1_def, singularWalkBasis2_def, dotProduct_smul, dotProduct_sub,
      dotProduct_smul, isometry_mulVec_dotProduct hM, hu, hMNuv]; simp
  have hc0 : 0 ≤ σ / s := div_nonneg hσ hs.le
  have hpos : 0 < 1 - (σ / s) ^ 2 := by nlinarith
  have h22 : star (singularWalkBasis2 M N u v σ s) ⬝ᵥ singularWalkBasis2 M N u v σ s = 1 := by
    rw [singularWalkBasis2_def, star_smul, smul_dotProduct, dotProduct_smul,
      residual_dotProduct_self hM hN hMN hu hv hAv, ← Complex.ofReal_inv, Complex.star_def,
      Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne',
      Complex.ofReal_one]
  exact ⟨h11, h12, by rw [dotProduct_comm_star, h12, star_zero], h22⟩

private lemma singularWalkEigenvectors_dots {α ι κ : Type*} [Fintype α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : ι → ℂ} {v : κ → ℂ} {σ : ℝ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (hσ : 0 ≤ σ) (hs : 0 < s) (hlt : σ / s < 1) (hAv : A *ᵥ v = (σ : ℂ) • u) :
    let evPlus := singularWalkEigenvectorPlus M N u v σ s
    let evMinus := singularWalkEigenvectorMinus M N u v σ s
    star evPlus ⬝ᵥ evPlus = 1 ∧ star evPlus ⬝ᵥ evMinus = 0 ∧
      star evMinus ⬝ᵥ evPlus = 0 ∧ star evMinus ⬝ᵥ evMinus = 1 := by
  intro evPlus evMinus
  obtain ⟨h11, h12, h21, h22⟩ := singularWalkBasis_dots hM hN hMN hu hv hσ hs hlt hAv
  have hpp : star evPlus ⬝ᵥ evPlus = 1 := by
    simp only [evPlus, singularWalkEigenvectorPlus_def, star_smul, star_add, smul_dotProduct,
      dotProduct_smul, add_dotProduct, dotProduct_add, smul_eq_mul, h11, h12, h21, h22,
      Complex.star_def, Complex.conj_I]
    ring_nf; simp [inv_sqrt_two_mul_self, Complex.I_sq]; norm_num
  have hmm : star evMinus ⬝ᵥ evMinus = 1 := by
    simp only [evMinus, singularWalkEigenvectorMinus_def, star_smul, star_sub, smul_dotProduct,
      dotProduct_smul, sub_dotProduct, dotProduct_sub, smul_eq_mul, h11, h12, h21, h22,
      Complex.star_def, Complex.conj_I]
    ring_nf; simp [inv_sqrt_two_mul_self, Complex.I_sq]; norm_num
  have hpm : star evPlus ⬝ᵥ evMinus = 0 := by
    simp only [evPlus, evMinus, singularWalkEigenvectorPlus_def, singularWalkEigenvectorMinus_def,
      star_smul, star_add, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_sub,
      smul_eq_mul, h11, h12, h21, h22, Complex.star_def, Complex.conj_I]
    ring_nf; simp [Complex.I_sq]
  exact ⟨hpp, hpm, by rw [dotProduct_comm_star, hpm, star_zero], hmm⟩

private lemma eigenvector_mem_singularSubspace {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix α ι ℂ) (N : Matrix α κ ℂ) (u : ι → ℂ) (v : κ → ℂ) (σ s : ℝ) (b : Bool) :
    (if b then singularWalkEigenvectorPlus M N u v σ s
      else singularWalkEigenvectorMinus M N u v σ s) ∈ Submodule.span ℂ {M *ᵥ u, N *ᵥ v} := by
  have hMmem : M *ᵥ u ∈ Submodule.span ℂ {M *ᵥ u, N *ᵥ v} :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hNmem : N *ᵥ v ∈ Submodule.span ℂ {M *ᵥ u, N *ᵥ v} :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h2mem : singularWalkBasis2 M N u v σ s ∈ Submodule.span ℂ {M *ᵥ u, N *ᵥ v} := by
    rw [singularWalkBasis2_def]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hNmem (Submodule.smul_mem _ _ hMmem))
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, singularWalkEigenvectorMinus_def]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hMmem (Submodule.smul_mem _ _ h2mem))
  · simp only [↓reduceIte, singularWalkEigenvectorPlus_def]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hMmem (Submodule.smul_mem _ _ h2mem))

end Helpers

/-! ### Full `t`-Qubit QPE Circuit and Non-Dyadic Error Bound -/

section PhaseEstimation

/-- The $t$-qubit quantum Fourier transform matrix
$F_t \in \mathrm{Mat}_{2^t \times 2^t}(\mathbb{C})$. -/
@[expose] noncomputable def qftMatrix (t : ℕ) : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) ℂ :=
  Matrix.of fun m k : Fin (2 ^ t) ↦
    ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℕ) * (k : ℕ) / (2 ^ t : ℕ))

/-- Definitional matrix representation of `qftMatrix`. -/
lemma qftMatrix_def (t : ℕ) :
    qftMatrix t = Matrix.of fun m k : Fin (2 ^ t) ↦
      ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℕ) * (k : ℕ) / (2 ^ t : ℕ)) := rfl

/-- Entrywise evaluation of `qftMatrix`. -/
@[simp, grind =]
lemma qftMatrix_apply (t : ℕ) (m k : Fin (2 ^ t)) :
    qftMatrix t m k =
      ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℕ) * (k : ℕ) / (2 ^ t : ℕ)) := rfl

private lemma qft_inv_sqrt_mul_self (t : ℕ) :
    ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) *
      ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) = (((2 ^ t : ℕ) : ℂ))⁻¹ := by
  have hNreal : (0 : ℝ) < ((2 ^ t : ℕ) : ℝ) := by positivity
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hNreal.le, Complex.ofReal_natCast]

private lemma conj_qftMatrix_apply (t : ℕ) (m k : Fin (2 ^ t)) :
    (qftMatrix t)ᴴ m k =
      ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℕ) * (k : ℕ) / (2 ^ t : ℕ)) := by
  rw [Matrix.conjTranspose_apply, qftMatrix_apply, star_mul, mul_comm (star _), star_inv₀,
    Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2; simp [map_ofNat, mul_comm, mul_left_comm]

private lemma sum_exp_two_pi_mul_fin {N : ℕ} (hN : 0 < N) (d : ℤ) (hd_gt : -(N : ℤ) < d)
    (hd_lt : d < (N : ℤ)) :
    (∑ k : Fin N, Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (k : ℕ) / (N : ℕ))) =
      if d = 0 then (N : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℕ))
  have hterm : ∀ k : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (k : ℕ) / (N : ℕ)) = ζ ^ (k : ℕ) :=
    fun k ↦ by rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range]
  split_ifs with hd0
  · subst hd0; simp [ζ]
  · have hζN : ζ ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℕ)) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [show (N : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hN.ne']
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro h1; rw [Complex.exp_eq_one_iff] at h1; obtain ⟨n, hn⟩ := h1
      have him := congrArg Complex.im hn
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hre : 2 * Real.pi * (d : ℝ) / (N : ℝ) = (n : ℝ) * (2 * Real.pi) := by
        simpa [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]
          using him
      have hd_eq : (d : ℝ) = (n : ℝ) * (N : ℝ) := by
        have _hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp [hNpos.ne'] at hre; nlinarith
      have hd_int : d = n * (N : ℤ) := by exact_mod_cast hd_eq
      have hn0 : n = 0 := by nlinarith
      exact hd0 (by simp [hd_int, hn0])
    have hgeom := geom_sum_mul ζ N
    rw [hζN, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hζ_ne)

/-- For every $t \in \mathbb{N}$, `qftMatrix t ∈ Matrix.unitaryGroup (Fin (2 ^ t)) ℂ`. -/
theorem qftMatrix_mem_unitaryGroup (t : ℕ) :
    qftMatrix t ∈ Matrix.unitaryGroup (Fin (2 ^ t)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext m m'; rw [Matrix.mul_apply, Matrix.one_apply]
  have hNpos : 0 < 2 ^ t := pow_pos (by norm_num) t
  have hterm : ∀ k : Fin (2 ^ t),
      qftMatrix t m k * (qftMatrix t)ᴴ k m' =
        (((2 ^ t : ℕ) : ℂ))⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * ((((m : ℕ) : ℤ) - ((m' : ℕ) : ℤ) : ℤ) : ℂ) *
            (k : ℕ) / (2 ^ t : ℕ)) := fun k ↦ by
    rw [qftMatrix_apply, conj_qftMatrix_apply]
    calc (((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℕ) * (k : ℕ) / (2 ^ t : ℕ))) *
          (((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℕ) * (m' : ℕ) / (2 ^ t : ℕ)))
        = (((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) *
            ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * (m : ℕ) * (k : ℕ) / (2 ^ t : ℕ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℕ) * (m' : ℕ) / (2 ^ t : ℕ))) := by ring
      _ = (((2 ^ t : ℕ) : ℂ))⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I * ((((m : ℕ) : ℤ) - ((m' : ℕ) : ℤ) : ℤ) : ℂ) *
              (k : ℕ) / (2 ^ t : ℕ)) := by
          rw [qft_inv_sqrt_mul_self, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_exp_two_pi_mul_fin hNpos (((m : ℕ) : ℤ) - ((m' : ℕ) : ℤ)) (by omega) (by omega)]
  by_cases hm : m = m'
  · subst hm; simp
  · have hne : ((m : ℕ) : ℤ) - ((m' : ℕ) : ℤ) ≠ 0 := fun h ↦ hm (Fin.ext (by omega))
    simp [hm, hne]

/-- Controlled power unitary $\sum_{k=0}^{2^t - 1} |k\rangle\langle k| \otimes W^k$. -/
@[expose] def qpeControlledPow {α : Type*} [Fintype α] [DecidableEq α]
    (W : Matrix α α ℂ) (t : ℕ) : Matrix (Fin (2 ^ t) × α) (Fin (2 ^ t) × α) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then (W ^ (p.1 : ℕ)) p.2 q.2 else 0

/-- Definitional matrix representation of `qpeControlledPow`. -/
lemma qpeControlledPow_def {α : Type*} [Fintype α] [DecidableEq α]
    (W : Matrix α α ℂ) (t : ℕ) :
    qpeControlledPow W t =
      Matrix.of fun p q ↦ if p.1 = q.1 then (W ^ (p.1 : ℕ)) p.2 q.2 else 0 := rfl

/-- Entrywise evaluation of `qpeControlledPow`. -/
lemma qpeControlledPow_apply {α : Type*} [Fintype α] [DecidableEq α]
    (W : Matrix α α ℂ) (t : ℕ) (p q : Fin (2 ^ t) × α) :
    qpeControlledPow W t p q = if p.1 = q.1 then (W ^ (p.1 : ℕ)) p.2 q.2 else 0 := rfl

private lemma pow_mul_conjTranspose_pow_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {W : Matrix α α ℂ} (hW : W * Wᴴ = 1) (k : ℕ) : W ^ k * Wᴴ ^ k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ]
    calc W * W ^ k * (Wᴴ ^ k * Wᴴ) = W * (W ^ k * Wᴴ ^ k) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [ih, Matrix.mul_one, hW]

/-- If $W \in \mathrm{unitaryGroup}\,\alpha\,\mathbb{C}$, then `qpeControlledPow W t` belongs to
`Matrix.unitaryGroup (Fin (2 ^ t) × α) ℂ`. -/
theorem qpeControlledPow_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {W : Matrix α α ℂ} (hW : W ∈ Matrix.unitaryGroup α ℂ) (t : ℕ) :
    qpeControlledPow W t ∈ Matrix.unitaryGroup (Fin (2 ^ t) × α) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hW ⊢
  ext ⟨k₁, a₁⟩ ⟨k₂, a₂⟩; rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ q : Fin (2 ^ t) × α,
      qpeControlledPow W t (k₁, a₁) q * (qpeControlledPow W t)ᴴ q (k₂, a₂) =
        if k₁ = q.1 ∧ q.1 = k₂ then (W ^ (k₁ : ℕ)) a₁ q.2 * (Wᴴ ^ (k₁ : ℕ)) q.2 a₂ else 0 := by
    rintro ⟨k, a⟩
    by_cases h1 : k₁ = k <;> by_cases h2 : k₂ = k
    · subst h1 h2; simp [qpeControlledPow, ← Matrix.conjTranspose_pow]
    · simp [qpeControlledPow, h1, h2, Ne.symm h2]
    · simp [qpeControlledPow, h1]
    · simp [qpeControlledPow, h1]
  simp_rw [hterm, Fintype.sum_prod_type]
  by_cases hk : k₁ = k₂
  · subst hk
    have hsumk : (∑ k : Fin (2 ^ t), ∑ a : α,
        if k₁ = k ∧ k = k₁ then (W ^ (k₁ : ℕ)) a₁ a * (Wᴴ ^ (k₁ : ℕ)) a a₂ else 0) =
        ∑ a : α, (W ^ (k₁ : ℕ)) a₁ a * (Wᴴ ^ (k₁ : ℕ)) a a₂ := by
      rw [Finset.sum_eq_single k₁]
      · simp
      · intro k _ hne; simp [Ne.symm hne]
      · intro hmem; exact absurd (Finset.mem_univ k₁) hmem
    simp only [Prod.mk.injEq, true_and]
    rw [hsumk, ← Matrix.mul_apply, pow_mul_conjTranspose_pow_eq_one hW, Matrix.one_apply]
  · simp only [Prod.mk.injEq, hk, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    split_ifs with h
    · exact absurd (h.1.trans h.2) hk
    · rfl

/-- The $t$-qubit quantum phase estimation unitary
$U_{\mathrm{PE}}(W, t) := (F_t^H \otimes I_{\alpha})\left(\sum_{k=0}^{2^t-1}
|k\rangle\langle k| \otimes W^k\right)(F_t \otimes I_{\alpha})$. -/
@[expose] noncomputable def qpeUnitary {α : Type*} [Fintype α] [DecidableEq α]
    (W : Matrix α α ℂ) (t : ℕ) : Matrix (Fin (2 ^ t) × α) (Fin (2 ^ t) × α) ℂ :=
  ((qftMatrix t)ᴴ ⊗ₖ (1 : Matrix α α ℂ)) * qpeControlledPow W t *
    (qftMatrix t ⊗ₖ (1 : Matrix α α ℂ))

/-- Definitional expansion of `qpeUnitary`. -/
lemma qpeUnitary_def {α : Type*} [Fintype α] [DecidableEq α]
    (W : Matrix α α ℂ) (t : ℕ) :
    qpeUnitary W t =
      ((qftMatrix t)ᴴ ⊗ₖ (1 : Matrix α α ℂ)) * qpeControlledPow W t *
        (qftMatrix t ⊗ₖ (1 : Matrix α α ℂ)) := rfl

/-- Entrywise evaluation of `qpeUnitary W t`. -/
@[simp, grind =]
lemma qpeUnitary_apply {α : Type*} [Fintype α] [DecidableEq α]
    (W : Matrix α α ℂ) (t : ℕ) (p q : Fin (2 ^ t) × α) :
    qpeUnitary W t p q =
      ∑ k : Fin (2 ^ t), (qftMatrix t)ᴴ p.1 k * (W ^ (k : ℕ)) p.2 q.2 * qftMatrix t k q.1 := by
  rcases p with ⟨m, a⟩; rcases q with ⟨n, b⟩
  rw [qpeUnitary_def, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  have hright : ∀ k : Fin (2 ^ t), ∀ c : α,
      (qpeControlledPow W t * (qftMatrix t ⊗ₖ (1 : Matrix α α ℂ))) (k, c) (n, b) =
        (W ^ (k : ℕ)) c b * qftMatrix t k n := fun k c ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single b]
      · simp [qpeControlledPow]
      · intro d _ hdb; simp [qpeControlledPow, hdb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro k' _ hk'; exact Finset.sum_eq_zero fun d _ ↦ by simp [qpeControlledPow, hk'.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  simp_rw [hright]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single a]
  · simp [mul_assoc]
  · intro c _ hca; simp [Ne.symm hca]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma kronecker_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {U : Matrix ι ι ℂ} {V : Matrix κ κ ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hV : V ∈ Matrix.unitaryGroup κ ℂ) :
    U ⊗ₖ V ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU hV ⊢
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, hV, Matrix.one_kronecker_one]

/-- If $W \in \mathrm{unitaryGroup}\,\alpha\,\mathbb{C}$, then `qpeUnitary W t` belongs to
`Matrix.unitaryGroup (Fin (2 ^ t) × α) ℂ`. -/
theorem qpeUnitary_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {W : Matrix α α ℂ} (hW : W ∈ Matrix.unitaryGroup α ℂ) (t : ℕ) :
    qpeUnitary W t ∈ Matrix.unitaryGroup (Fin (2 ^ t) × α) ℂ := by
  rw [qpeUnitary_def]
  have hFt := qftMatrix_mem_unitaryGroup t
  have hFth : (qftMatrix t)ᴴ ∈ Matrix.unitaryGroup (Fin (2 ^ t)) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hFt
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (kronecker_mem_unitaryGroup hFth (one_mem _))
      (qpeControlledPow_mem_unitaryGroup hW t))
    (kronecker_mem_unitaryGroup hFt (one_mem _))

/-- Phase estimation Fourier amplitude $\alpha_m(\theta)$ on an eigenphase $\theta$. -/
@[expose] noncomputable def qpePhaseAmp (t : ℕ) (θ : ℝ) (m : Fin (2 ^ t)) : ℂ :=
  (((2 ^ t : ℕ) : ℂ))⁻¹ *
    ∑ k : Fin (2 ^ t),
      Complex.exp (Complex.I * (k : ℕ) * (θ - 2 * Real.pi * (m : ℕ) / (2 ^ t : ℕ)))

/-- Definitional expansion of `qpePhaseAmp`. -/
lemma qpePhaseAmp_def (t : ℕ) (θ : ℝ) (m : Fin (2 ^ t)) :
    qpePhaseAmp t θ m =
      (((2 ^ t : ℕ) : ℂ))⁻¹ *
        ∑ k : Fin (2 ^ t),
          Complex.exp (Complex.I * (k : ℕ) * (θ - 2 * Real.pi * (m : ℕ) / (2 ^ t : ℕ))) := rfl

private lemma mulVec_pow_of_eigenvector {α : Type*} [Fintype α] [DecidableEq α]
    {W : Matrix α α ℂ} {lam : α → ℂ} {μ : ℂ} (hW : W *ᵥ lam = μ • lam) (k : ℕ) :
    (W ^ k) *ᵥ lam = μ ^ k • lam := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hW, smul_smul,
      ← pow_succ]

/-- Exact action of `qpeUnitary W t` on $|0\rangle \otimes |\lambda\rangle$ when
$W |\lambda\rangle = e^{i \theta} |\lambda\rangle$. -/
theorem qpeUnitary_mulVec_zero_eigenvector {α : Type*} [Fintype α] [DecidableEq α]
    {W : Matrix α α ℂ} (t : ℕ) (θ : ℝ) {lam : α → ℂ}
    (hlam : W *ᵥ lam = Complex.exp (Complex.I * (θ : ℂ)) • lam) (m : Fin (2 ^ t)) (a : α) :
    (qpeUnitary W t *ᵥ (fun p : Fin (2 ^ t) × α ↦ if p.1 = 0 then lam p.2 else 0)) (m, a) =
      qpePhaseAmp t θ m * lam a := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single 0]
  · simp only [↓reduceIte, qpeUnitary_apply, qftMatrix_apply, Fin.val_zero, CharP.cast_eq_zero,
      mul_zero, zero_div, Complex.exp_zero, mul_one]
    have hrearr : (∑ b : α, (∑ k : Fin (2 ^ t),
        (qftMatrix t)ᴴ m k * (W ^ (k : ℕ)) a b *
          ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ)) * lam b) =
        ∑ k : Fin (2 ^ t),
          ((qftMatrix t)ᴴ m k * ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ)) *
            ((W ^ (k : ℕ)) *ᵥ lam) a := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hrearr]
    simp_rw [mulVec_pow_of_eigenvector hlam, Pi.smul_apply, smul_eq_mul, ← Complex.exp_nat_mul]
    rw [qpePhaseAmp, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [conj_qftMatrix_apply]
    calc (((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (m : ℕ) * (k : ℕ) / (2 ^ t : ℕ)) *
            ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ)) *
          (Complex.exp ((k : ℕ) * (Complex.I * (θ : ℂ))) * lam a)
        = (((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) *
            ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ)) *
          (Complex.exp (-2 * Real.pi * Complex.I * (m : ℕ) * (k : ℕ) / (2 ^ t : ℕ)) *
            Complex.exp ((k : ℕ) * (Complex.I * (θ : ℂ)))) * lam a := by ring
      _ = (((2 ^ t : ℕ) : ℂ))⁻¹ *
            Complex.exp (Complex.I * (k : ℕ) * (θ - 2 * Real.pi * (m : ℕ) / (2 ^ t : ℕ))) *
            lam a := by
          rw [qft_inv_sqrt_mul_self, ← Complex.exp_add]; congr 3; ring
  · intro n _ hn; simp [hn]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- Signed phase representative $\tilde{\theta}_m \in (-\pi, \pi]$ of $2\pi m / 2^t$. -/
@[expose] noncomputable def signedPhaseAngle (t : ℕ) (m : Fin (2 ^ t)) : ℝ :=
  if 2 * (m : ℕ) ≤ 2 ^ t then 2 * Real.pi * (m : ℝ) / (2 ^ t : ℝ)
  else 2 * Real.pi * ((m : ℝ) - (2 ^ t : ℝ)) / (2 ^ t : ℝ)

/-- Definitional expansion of `signedPhaseAngle`. -/
lemma signedPhaseAngle_def (t : ℕ) (m : Fin (2 ^ t)) :
    signedPhaseAngle t m =
      if 2 * (m : ℕ) ≤ 2 ^ t then 2 * Real.pi * (m : ℝ) / (2 ^ t : ℝ)
      else 2 * Real.pi * ((m : ℝ) - (2 ^ t : ℝ)) / (2 ^ t : ℝ) := rfl

/-- Controlled phase rotation diagonal matrix
$|m\rangle \mapsto e^{i \tilde{\theta}_m / 2} |m\rangle$. -/
@[expose] noncomputable def qpeControlledPhase (t : ℕ) : Matrix (Fin (2 ^ t)) (Fin (2 ^ t)) ℂ :=
  Matrix.diagonal fun m ↦ Complex.exp (Complex.I * ((signedPhaseAngle t m / 2 : ℝ) : ℂ))

/-- Definitional expansion of `qpeControlledPhase`. -/
lemma qpeControlledPhase_def (t : ℕ) :
    qpeControlledPhase t =
      Matrix.diagonal fun m ↦ Complex.exp (Complex.I * ((signedPhaseAngle t m / 2 : ℝ) : ℂ)) := rfl

/-- Entrywise evaluation of `qpeControlledPhase`. -/
@[simp, grind =]
lemma qpeControlledPhase_apply (t : ℕ) (m m' : Fin (2 ^ t)) :
    qpeControlledPhase t m m' =
      if m = m' then Complex.exp (Complex.I * ((signedPhaseAngle t m / 2 : ℝ) : ℂ)) else 0 := by
  rw [qpeControlledPhase_def, Matrix.diagonal_apply]

/-- For every $t \in \mathbb{N}$, `qpeControlledPhase t ∈ Matrix.unitaryGroup (Fin (2 ^ t)) ℂ`. -/
theorem qpeControlledPhase_mem_unitaryGroup (t : ℕ) :
    qpeControlledPhase t ∈ Matrix.unitaryGroup (Fin (2 ^ t)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, qpeControlledPhase_def,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext m
  simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul,
    Complex.conj_I, Complex.conj_ofReal, neg_mul, add_neg_cancel, Complex.exp_zero]

/-- Full $t$-qubit QPE singular vector transition circuit
$U_{\mathrm{SVT}}(W, t) := U_{\mathrm{PE}}(W, t)^H
\bigl(\mathrm{diag}_m(e^{i \tilde{\theta}_m / 2}) \otimes I_{\alpha}\bigr)
U_{\mathrm{PE}}(W, t)$. -/
@[expose] noncomputable def qpeSingularVectorStep {α : Type*} [Fintype α] [DecidableEq α]
    (W : Matrix α α ℂ) (t : ℕ) : Matrix (Fin (2 ^ t) × α) (Fin (2 ^ t) × α) ℂ :=
  (qpeUnitary W t)ᴴ * (qpeControlledPhase t ⊗ₖ (1 : Matrix α α ℂ)) * qpeUnitary W t

/-- Definitional expansion of `qpeSingularVectorStep`. -/
lemma qpeSingularVectorStep_def {α : Type*} [Fintype α] [DecidableEq α]
    (W : Matrix α α ℂ) (t : ℕ) :
    qpeSingularVectorStep W t =
      (qpeUnitary W t)ᴴ * (qpeControlledPhase t ⊗ₖ (1 : Matrix α α ℂ)) * qpeUnitary W t := rfl

/-- If $W \in \mathrm{unitaryGroup}\,\alpha\,\mathbb{C}$, then `qpeSingularVectorStep W t` belongs
to `Matrix.unitaryGroup (Fin (2 ^ t) × α) ℂ`. -/
theorem qpeSingularVectorStep_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {W : Matrix α α ℂ} (hW : W ∈ Matrix.unitaryGroup α ℂ) (t : ℕ) :
    qpeSingularVectorStep W t ∈ Matrix.unitaryGroup (Fin (2 ^ t) × α) ℂ := by
  rw [qpeSingularVectorStep_def]
  have hU := qpeUnitary_mem_unitaryGroup hW t
  have hUh : (qpeUnitary W t)ᴴ ∈ Matrix.unitaryGroup (Fin (2 ^ t) × α) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ hUh
      (kronecker_mem_unitaryGroup (qpeControlledPhase_mem_unitaryGroup t) (one_mem _)))
    hU

private lemma conjTranspose_qpeUnitary_eq {α : Type*} [Fintype α] [DecidableEq α]
    (W : Matrix α α ℂ) (t : ℕ) : (qpeUnitary W t)ᴴ = qpeUnitary Wᴴ t := by
  rw [qpeUnitary_def, qpeUnitary_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, Matrix.mul_assoc]
  congr 2; ext ⟨k₁, a₁⟩ ⟨k₂, a₂⟩
  by_cases h : k₁ = k₂ <;> simp [qpeControlledPow, h, eq_comm, ← Matrix.conjTranspose_pow]

private lemma qpeUnitary_mulVec_separable {α : Type*} [Fintype α] [DecidableEq α]
    {W : Matrix α α ℂ} (t : ℕ) {lam : α → ℂ} {μ : ℂ} (hlam : W *ᵥ lam = μ • lam)
    (f : Fin (2 ^ t) → ℂ) (m : Fin (2 ^ t)) (a : α) :
    (qpeUnitary W t *ᵥ (fun p : Fin (2 ^ t) × α ↦ f p.1 * lam p.2)) (m, a) =
      (∑ k : Fin (2 ^ t), (qftMatrix t)ᴴ m k * μ ^ (k : ℕ) * (qftMatrix t *ᵥ f) k) * lam a := by
  rw [Matrix.mulVec, dotProduct]
  have h0 : (∑ p : Fin (2 ^ t) × α, qpeUnitary W t (m, a) p * (f p.1 * lam p.2)) =
      ∑ x : Fin (2 ^ t), ∑ b : α,
        (∑ k : Fin (2 ^ t), (qftMatrix t)ᴴ m k * (W ^ (k : ℕ)) a b * qftMatrix t k x) *
          (f x * lam b) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [qpeUnitary_apply]
  have hinner : ∀ k : Fin (2 ^ t),
      (∑ x : Fin (2 ^ t), ∑ b : α,
        (qftMatrix t)ᴴ m k * (W ^ (k : ℕ)) a b * qftMatrix t k x * (f x * lam b)) =
      ((qftMatrix t)ᴴ m k * μ ^ (k : ℕ) * (qftMatrix t *ᵥ f) k) * lam a := fun k ↦ by
    have hx : ∀ x : Fin (2 ^ t),
        (∑ b : α, (qftMatrix t)ᴴ m k * (W ^ (k : ℕ)) a b * qftMatrix t k x * (f x * lam b)) =
        ((qftMatrix t)ᴴ m k * (qftMatrix t k x * f x)) * ∑ b : α, (W ^ (k : ℕ)) a b * lam b :=
      fun x ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    have hqft : (∑ x : Fin (2 ^ t), qftMatrix t k x * f x) = (qftMatrix t *ᵥ f) k := rfl
    have hpow : (∑ b : α, (W ^ (k : ℕ)) a b * lam b) = μ ^ (k : ℕ) * lam a := by
      simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using
        congrArg (fun z : α → ℂ ↦ z a) (mulVec_pow_of_eigenvector hlam (k : ℕ))
    rw [Finset.sum_congr rfl fun x _ ↦ hx x, ← Finset.sum_mul, ← Finset.mul_sum, hqft, hpow]
    ring
  have hswap : (∑ x : Fin (2 ^ t), ∑ b : α,
      (∑ k : Fin (2 ^ t), (qftMatrix t)ᴴ m k * (W ^ (k : ℕ)) a b * qftMatrix t k x) *
        (f x * lam b)) =
      ∑ k : Fin (2 ^ t), ∑ x : Fin (2 ^ t), ∑ b : α,
        (qftMatrix t)ᴴ m k * (W ^ (k : ℕ)) a b * qftMatrix t k x * (f x * lam b) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm, Finset.sum_comm]
  rw [h0, hswap, Finset.sum_congr rfl fun k _ ↦ hinner k, ← Finset.sum_mul]

private lemma qpeSingularVectorStep_postSelect_eigenvector {α : Type*} [Fintype α] [DecidableEq α]
    {W : Matrix α α ℂ} (hW : W ∈ Matrix.unitaryGroup α ℂ) (t : ℕ) (θ : ℝ) {lam : α → ℂ}
    (hlam : W *ᵥ lam = Complex.exp (Complex.I * (θ : ℂ)) • lam) (a : α) :
    (qpeSingularVectorStep W t *ᵥ
      (fun p : Fin (2 ^ t) × α ↦ if p.1 = 0 then lam p.2 else 0)) (0, a) =
      (∑ m : Fin (2 ^ t), ((‖qpePhaseAmp t θ m‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((signedPhaseAngle t m / 2 : ℝ) : ℂ))) * lam a := by
  let ψ₀ : Fin (2 ^ t) × α → ℂ := fun p ↦ if p.1 = 0 then lam p.2 else 0
  have h1 : ∀ p : Fin (2 ^ t) × α, (qpeUnitary W t *ᵥ ψ₀) p = qpePhaseAmp t θ p.1 * lam p.2 :=
    fun ⟨m, b⟩ ↦ qpeUnitary_mulVec_zero_eigenvector t θ hlam m b
  let d : Fin (2 ^ t) → ℂ := fun m ↦
    Complex.exp (Complex.I * ((signedPhaseAngle t m / 2 : ℝ) : ℂ)) * qpePhaseAmp t θ m
  have h2 : (qpeControlledPhase t ⊗ₖ (1 : Matrix α α ℂ)) *ᵥ (qpeUnitary W t *ᵥ ψ₀) =
      fun p : Fin (2 ^ t) × α ↦ d p.1 * lam p.2 := by
    ext ⟨m, b⟩; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single b]
      · simp [qpeControlledPhase_apply, h1 (m, b), d, mul_assoc]
      · intro c _ hcb; simp [Ne.symm hcb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro m' _ hm'; exact Finset.sum_eq_zero fun c _ ↦ by simp [Ne.symm hm']
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hWh : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  have hlamH : Wᴴ *ᵥ lam = Complex.exp (-Complex.I * (θ : ℂ)) • lam := by
    calc Wᴴ *ᵥ lam
        = Wᴴ *ᵥ ((Complex.exp (-Complex.I * (θ : ℂ)) *
            Complex.exp (Complex.I * (θ : ℂ))) • lam) := by
          rw [← Complex.exp_add]; simp
      _ = Complex.exp (-Complex.I * (θ : ℂ)) • ((Wᴴ * W) *ᵥ lam) := by
          rw [← smul_smul, Matrix.mulVec_smul, ← hlam, Matrix.mulVec_mulVec]
      _ = Complex.exp (-Complex.I * (θ : ℂ)) • lam := by rw [hWh, Matrix.one_mulVec]
  change (qpeSingularVectorStep W t *ᵥ ψ₀) (0, a) = _
  rw [qpeSingularVectorStep_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h2,
    conjTranspose_qpeUnitary_eq, qpeUnitary_mulVec_separable t hlamH d 0 a]
  congr 1
  have hF0 : ∀ k : Fin (2 ^ t), (qftMatrix t)ᴴ 0 k =
      ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) := fun k ↦ by rw [conj_qftMatrix_apply]; simp
  have hswap : (∑ k : Fin (2 ^ t),
      (qftMatrix t)ᴴ 0 k * (Complex.exp (-Complex.I * (θ : ℂ))) ^ (k : ℕ) *
        (qftMatrix t *ᵥ d) k) =
      ∑ m : Fin (2 ^ t), d m * ∑ k : Fin (2 ^ t),
        ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) *
          Complex.exp (-Complex.I * (θ : ℂ) * (k : ℕ)) * qftMatrix t k m := by
    simp_rw [hF0, Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_nat_mul,
      show ((k : ℕ) : ℂ) * (-Complex.I * (θ : ℂ)) = -Complex.I * (θ : ℂ) * (k : ℕ) by ring]
    ring
  rw [hswap]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hinner_m : (∑ k : Fin (2 ^ t), ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) *
      Complex.exp (-Complex.I * (θ : ℂ) * (k : ℕ)) * qftMatrix t k m) =
      star (qpePhaseAmp t θ m) := by
    rw [qpePhaseAmp, star_mul, star_sum,
      show star (((2 ^ t : ℕ) : ℂ))⁻¹ = (((2 ^ t : ℕ) : ℂ))⁻¹ by
        rw [star_inv₀, Complex.star_def, Complex.conj_natCast],
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [qftMatrix_apply, Complex.star_def, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (Complex.I * (k : ℕ) * (θ - 2 * Real.pi * (m : ℕ) / (2 ^ t : ℕ))) =
        -Complex.I * (θ : ℂ) * (k : ℕ) +
          2 * Real.pi * Complex.I * (k : ℕ) * (m : ℕ) / (2 ^ t : ℕ) := by
      simp [map_ofNat]; ring
    rw [hconj, Complex.exp_add]
    calc ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) *
          Complex.exp (-Complex.I * (θ : ℂ) * (k : ℕ)) *
          (((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) * (m : ℕ) / (2 ^ t : ℕ)))
        = (((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) *
            ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ)) *
          (Complex.exp (-Complex.I * (θ : ℂ) * (k : ℕ)) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) * (m : ℕ) / (2 ^ t : ℕ))) := by ring
      _ = Complex.exp (-Complex.I * (θ : ℂ) * (k : ℕ)) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) * (m : ℕ) / (2 ^ t : ℕ)) *
            (((2 ^ t : ℕ) : ℂ))⁻¹ := by rw [qft_inv_sqrt_mul_self, mul_comm]
  rw [hinner_m]; simp only [d]
  have hnormsq : qpePhaseAmp t θ m * star (qpePhaseAmp t θ m) =
      ((‖qpePhaseAmp t θ m‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  calc Complex.exp (Complex.I * ((signedPhaseAngle t m / 2 : ℝ) : ℂ)) *
        qpePhaseAmp t θ m * star (qpePhaseAmp t θ m)
      = (qpePhaseAmp t θ m * star (qpePhaseAmp t θ m)) *
          Complex.exp (Complex.I * ((signedPhaseAngle t m / 2 : ℝ) : ℂ)) := by ring
    _ = ((‖qpePhaseAmp t θ m‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((signedPhaseAngle t m / 2 : ℝ) : ℂ)) := by rw [hnormsq]

private lemma sum_norm_sq_qpePhaseAmp (t : ℕ) (θ : ℝ) :
    ∑ m : Fin (2 ^ t), ‖qpePhaseAmp t θ m‖ ^ 2 = 1 := by
  have hNpos : 0 < 2 ^ t := pow_pos (by norm_num) t
  have hN0 : ((2 ^ t : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  let ψ : Fin (2 ^ t) → ℂ := fun k ↦
    ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) * Complex.exp (Complex.I * (θ : ℂ) * (k : ℕ))
  have hamp : ∀ m : Fin (2 ^ t), qpePhaseAmp t θ m = ((qftMatrix t)ᴴ *ᵥ ψ) m := fun m ↦ by
    rw [qpePhaseAmp, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [conj_qftMatrix_apply]
    calc (((2 ^ t : ℕ) : ℂ))⁻¹ *
          Complex.exp (Complex.I * (k : ℕ) * (θ - 2 * Real.pi * (m : ℕ) / (2 ^ t : ℕ)))
        = (((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) *
            ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ)) *
          (Complex.exp (-2 * Real.pi * Complex.I * (m : ℕ) * (k : ℕ) / (2 ^ t : ℕ)) *
            Complex.exp (Complex.I * (θ : ℂ) * (k : ℕ))) := by
          rw [qft_inv_sqrt_mul_self, ← Complex.exp_add]; congr 2; ring
      _ = (((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (m : ℕ) * (k : ℕ) / (2 ^ t : ℕ))) * ψ k := by
          simp only [ψ]; ring
  have hdot : star ((qftMatrix t)ᴴ *ᵥ ψ) ⬝ᵥ ((qftMatrix t)ᴴ *ᵥ ψ) = 1 := by
    rw [star_mulVec_dotProduct, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec,
      show qftMatrix t * (qftMatrix t)ᴴ = 1 from
        Matrix.mem_unitaryGroup_iff.mp (qftMatrix_mem_unitaryGroup t),
      Matrix.one_mulVec]
    simp only [ψ, dotProduct, Pi.star_apply, star_mul]
    have hterm : ∀ k : Fin (2 ^ t),
        (star (Complex.exp (Complex.I * (θ : ℂ) * (k : ℕ))) *
          star ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ)) *
          (((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) *
            Complex.exp (Complex.I * (θ : ℂ) * (k : ℕ))) = (((2 ^ t : ℕ) : ℂ))⁻¹ := fun k ↦ by
      rw [show star (Complex.exp (Complex.I * (θ : ℂ) * (k : ℕ))) =
            Complex.exp (-(Complex.I * (θ : ℂ) * (k : ℕ))) by
          rw [Complex.star_def, ← Complex.exp_conj]; simp,
        show star ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) =
            ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) by
          rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]]
      calc (Complex.exp (-(Complex.I * (θ : ℂ) * (k : ℕ))) *
            ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ)) *
            (((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) *
              Complex.exp (Complex.I * (θ : ℂ) * (k : ℕ)))
          = (((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ) *
              ((Real.sqrt ((2 ^ t : ℕ) : ℝ) : ℝ)⁻¹ : ℂ)) *
            (Complex.exp (-(Complex.I * (θ : ℂ) * (k : ℕ))) *
              Complex.exp (Complex.I * (θ : ℂ) * (k : ℕ))) := by ring
        _ = (((2 ^ t : ℕ) : ℂ))⁻¹ := by
            rw [qft_inv_sqrt_mul_self, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hN0]
  have hre : (∑ m : Fin (2 ^ t), ‖qpePhaseAmp t θ m‖ ^ 2 : ℝ) =
      (star ((qftMatrix t)ᴴ *ᵥ ψ) ⬝ᵥ ((qftMatrix t)ᴴ *ᵥ ψ)).re := by
    simp_rw [hamp]; rw [dotProduct_self_eq_sum_normSq, Complex.ofReal_re]
    exact Finset.sum_congr rfl fun m _ ↦ (Complex.normSq_eq_norm_sq _).symm
  rw [hre, hdot, Complex.one_re]

private lemma exp_mul_I_sub_exp_mul_I (a b : ℝ) :
    Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (((a + b) / 2 : ℝ) : ℂ)) *
        (2 * Complex.I * (Real.sin ((a - b) / 2) : ℂ)) := by
  have ha : Complex.exp (Complex.I * (a : ℂ)) = Complex.exp (Complex.I * (((a + b) / 2 : ℝ) : ℂ)) *
      Complex.exp ((((a - b) / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hb : Complex.exp (Complex.I * (b : ℂ)) = Complex.exp (Complex.I * (((a + b) / 2 : ℝ) : ℂ)) *
      Complex.exp ((((-(a - b) / 2 : ℝ) : ℂ)) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [ha, hb, ← mul_sub, Complex.exp_mul_I, Complex.exp_mul_I]; congr 1
  rw [show (-(a - b) / 2 : ℝ) = -((a - b) / 2) by ring,
    Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  push_cast; ring

private lemma norm_exp_sub_exp_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  rw [exp_mul_I_sub_exp_mul_I, norm_mul, mul_comm Complex.I _,
    Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsin := @Real.abs_sin_le_abs ((a - b) / 2)
  rw [abs_div] at hsin; norm_num at hsin; linarith

private lemma norm_exp_sub_one_ge {Δ : ℝ} (hΔ : |Δ| ≤ Real.pi) :
    2 * |Δ| / Real.pi ≤ ‖Complex.exp (Complex.I * (Δ : ℂ)) - 1‖ := by
  have h0 : Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = 1 := by simp
  rw [← h0, exp_mul_I_sub_exp_mul_I, sub_zero, add_zero, norm_mul, mul_comm Complex.I _,
    Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hjordan := @Real.mul_abs_le_abs_sin (Δ / 2) (by rw [abs_div]; norm_num; linarith)
  rw [abs_div] at hjordan; norm_num at hjordan
  have _hmul : 2 * (|Δ| / Real.pi) ≤ 2 * |Real.sin (Δ / 2)| :=
    mul_le_mul_of_nonneg_left hjordan (by norm_num)
  linarith [show 2 * (|Δ| / Real.pi) = 2 * |Δ| / Real.pi by ring]

private lemma sum_Ico_sub_nat {a b : ℕ} (hab : a ≤ b) (g : ℕ → ℝ) :
    (∑ k ∈ Finset.Ico a b, (g (k + 1) - g k)) = g b - g a := by
  induction b with
  | zero => rcases Nat.eq_zero_of_le_zero hab with rfl; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp hlt), ih (Nat.lt_succ_iff.mp hlt)]; ring

private lemma sum_inv_sq_finset_le {J₀ : ℕ} (hJ₀ : 2 ≤ J₀) (S : Finset ℕ)
    (hS : ∀ n ∈ S, J₀ ≤ n) : (∑ n ∈ S, ((n : ℝ) ^ 2)⁻¹) ≤ ((J₀ : ℝ) - 1)⁻¹ := by
  classical
  let M : ℕ := S.sup id + J₀
  have hsub : S ⊆ Finset.Ico J₀ (M + 1) := fun n hn ↦ Finset.mem_Ico.mpr ⟨hS n hn,
    Nat.lt_succ_of_le (Nat.le_trans (Finset.le_sup (f := id) hn) (Nat.le_add_right _ _))⟩
  have hle1 : (∑ n ∈ S, ((n : ℝ) ^ 2)⁻¹) ≤ ∑ n ∈ Finset.Ico J₀ (M + 1), ((n : ℝ) ^ 2)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hterm : ∀ n ∈ Finset.Ico J₀ (M + 1),
      ((n : ℝ) ^ 2)⁻¹ ≤ (((n - 1 : ℕ) : ℝ))⁻¹ - ((n : ℝ))⁻¹ := fun n hn ↦ by
    have hn2 : 2 ≤ n := le_trans hJ₀ (Finset.mem_Ico.mp hn).1
    have hcast : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ n)]
    have h1 : (0 : ℝ) < (n : ℝ) - 1 := by rw [← hcast]; exact_mod_cast (by omega : 0 < n - 1)
    have h2 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [hcast, inv_sub_inv h1.ne' h2.ne', sub_sub_cancel, one_div]
    exact inv_anti₀ (mul_pos h1 h2) (by nlinarith)
  have hshift : (∑ n ∈ Finset.Ico J₀ (M + 1), ((((n - 1 : ℕ) : ℝ))⁻¹ - ((n : ℝ))⁻¹)) =
      ∑ k ∈ Finset.Ico (J₀ - 1) M, (((k : ℝ))⁻¹ - (((k + 1 : ℕ) : ℝ))⁻¹) := by
    rw [show J₀ = (J₀ - 1) + 1 from (Nat.sub_add_cancel (by omega : 1 ≤ J₀)).symm,
      ← Finset.sum_Ico_add' (fun n : ℕ ↦ (((n - 1 : ℕ) : ℝ))⁻¹ - ((n : ℝ))⁻¹) (J₀ - 1) M 1]
    simp
  have htel : (∑ k ∈ Finset.Ico (J₀ - 1) M, (((k : ℝ))⁻¹ - (((k + 1 : ℕ) : ℝ))⁻¹)) =
      ((J₀ : ℝ) - 1)⁻¹ - ((M : ℝ))⁻¹ := by
    have hsum := sum_Ico_sub_nat (by omega : J₀ - 1 ≤ M) (fun k : ℕ ↦ -((k : ℝ)⁻¹))
    have h1 : (∑ k ∈ Finset.Ico (J₀ - 1) M, (((k : ℝ))⁻¹ - (((k + 1 : ℕ) : ℝ))⁻¹)) =
        ∑ k ∈ Finset.Ico (J₀ - 1) M, (-(((k + 1 : ℕ) : ℝ)⁻¹) - -((k : ℝ)⁻¹)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, hsum, show (((J₀ - 1 : ℕ) : ℝ)) = (J₀ : ℝ) - 1 by
      simp [Nat.cast_sub (by omega : 1 ≤ J₀)]]
    ring
  have hle2 := Finset.sum_le_sum hterm
  have hMnonneg : (0 : ℝ) ≤ ((M : ℝ))⁻¹ := by positivity
  linarith

private lemma signedPhaseAngle_mem (t : ℕ) (m : Fin (2 ^ t)) :
    -Real.pi < signedPhaseAngle t m ∧ signedPhaseAngle t m ≤ Real.pi := by
  rw [signedPhaseAngle_def]
  have hNpos : (0 : ℝ) < (2 ^ t : ℝ) := by positivity
  have _hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hm_lt : (m : ℝ) < (2 ^ t : ℝ) := by exact_mod_cast m.isLt
  split_ifs with h
  · have hm_le : (m : ℝ) ≤ (2 ^ t : ℝ) / 2 := by
      have : (2 : ℝ) * (m : ℝ) ≤ (2 ^ t : ℝ) := by exact_mod_cast h
      linarith
    exact ⟨by have : 0 ≤ 2 * Real.pi * (m : ℝ) / (2 ^ t : ℝ) := by positivity
              linarith [Real.pi_pos],
      by rw [div_le_iff₀ hNpos]; nlinarith [Real.pi_pos]⟩
  · have hm_gt : (2 ^ t : ℝ) / 2 < (m : ℝ) := by
      have : (2 ^ t : ℝ) < 2 * (m : ℝ) := by exact_mod_cast Nat.lt_of_not_ge h
      linarith
    exact ⟨by rw [lt_div_iff₀ hNpos]; nlinarith [Real.pi_pos],
      by have hneg : 2 * Real.pi * ((m : ℝ) - (2 ^ t : ℝ)) / (2 ^ t : ℝ) < 0 :=
            div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hNpos
         linarith [Real.pi_pos]⟩

private lemma qpe_bad_pos_sum_le {N J₀ : ℕ} (hJ₀ : 2 ≤ J₀) {d : Fin N → ℤ}
    (hd_inj : Function.Injective d) {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (S : Finset (Fin N))
    (hS : ∀ m ∈ S, 1 ≤ d m ∧ (J₀ : ℝ) < (d m : ℝ) - f) :
    (∑ m ∈ S, ((f - (d m : ℝ)) ^ 2)⁻¹) ≤ ((J₀ : ℝ) - 1)⁻¹ := by
  let φ : Fin N → ℕ := fun m ↦ (d m - 1).toNat
  have hinj : Set.InjOn φ (S : Set (Fin N)) := fun m₁ hm₁ m₂ hm₂ heq ↦ by
    have h1 := (hS m₁ hm₁).1; have h2 := (hS m₂ hm₂).1
    have hcast : ((φ m₁ : ℕ) : ℤ) = ((φ m₂ : ℕ) : ℤ) := congrArg Nat.cast heq
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hcast
    exact hd_inj (by omega)
  have hle_img : (∑ m ∈ S, ((f - (d m : ℝ)) ^ 2)⁻¹) ≤ ∑ m ∈ S, ((φ m : ℝ) ^ 2)⁻¹ := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    obtain ⟨hm_pos, hm_gt⟩ := hS m hm
    have hφ_int : ((φ m : ℕ) : ℤ) = d m - 1 := Int.toNat_of_nonneg (by omega)
    have hφ_cast : (φ m : ℝ) = (d m : ℝ) - 1 := by
      rw [← Int.cast_natCast, hφ_int]; push_cast; ring
    have hJ₀_real : (2 : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast hJ₀
    have hd_ge2 : (2 : ℤ) ≤ d m := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (d m : ℝ))
    have _hφ_pos : 0 < (φ m : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hφ_cast, show (f - (d m : ℝ)) ^ 2 = ((d m : ℝ) - f) ^ 2 by ring]
    exact inv_anti₀ (by nlinarith) (by nlinarith)
  have himg_ge : ∀ n ∈ S.image φ, J₀ ≤ n := fun n hn ↦ by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hm_pos, hm_gt⟩ := hS m hm
    have hφ_int : ((φ m : ℕ) : ℤ) = d m - 1 := Int.toNat_of_nonneg (by omega)
    have hJ₀_int : (J₀ : ℤ) < d m := by exact_mod_cast (by linarith : (J₀ : ℝ) < (d m : ℝ))
    exact Int.ofNat_le.mp (hφ_int.symm ▸ Int.le_sub_one_of_lt hJ₀_int)
  have himg_eq : (∑ m ∈ S, ((φ m : ℝ) ^ 2)⁻¹) = ∑ n ∈ S.image φ, ((n : ℝ) ^ 2)⁻¹ :=
    (Finset.sum_image (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) hinj).symm
  exact le_trans hle_img (himg_eq ▸ sum_inv_sq_finset_le hJ₀ (S.image φ) himg_ge)

private lemma qpe_bad_nonpos_sum_le {N J₀ : ℕ} (hJ₀ : 2 ≤ J₀) {d : Fin N → ℤ}
    (hd_inj : Function.Injective d) {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (S : Finset (Fin N))
    (hS : ∀ m ∈ S, d m ≤ 0 ∧ (J₀ : ℝ) < f - (d m : ℝ)) :
    (∑ m ∈ S, ((f - (d m : ℝ)) ^ 2)⁻¹) ≤ ((J₀ : ℝ) - 1)⁻¹ := by
  have hsum_eq : (∑ m ∈ S, ((f - (d m : ℝ)) ^ 2)⁻¹) =
      ∑ m ∈ S, (((1 - f) - ((1 - d m : ℤ) : ℝ)) ^ 2)⁻¹ :=
    Finset.sum_congr rfl fun m _ ↦ by push_cast; ring_nf
  rw [hsum_eq]
  exact qpe_bad_pos_sum_le hJ₀ (fun m₁ m₂ h ↦ hd_inj (by omega)) (by linarith) (by linarith) S
    fun m hm ↦ by obtain ⟨hm_le, hm_gt⟩ := hS m hm; exact ⟨by omega, by push_cast; linarith⟩

private lemma qpePhaseAmp_norm_le_of_eq {t : ℕ} {amp : ℂ} {Δm : ℝ}
    (hΔ_le_pi : |Δm| ≤ Real.pi) (hΔ0 : Δm ≠ 0)
    (hamp : amp = (((2 ^ t : ℕ) : ℂ))⁻¹ *
      ∑ k : Fin (2 ^ t), Complex.exp (Complex.I * (k : ℕ) * (Δm : ℂ))) :
    ‖amp‖ ≤ Real.pi / (((2 ^ t : ℕ) : ℝ) * |Δm|) := by
  rw [hamp, norm_mul, norm_inv, Complex.norm_natCast]
  let ζ : ℂ := Complex.exp (Complex.I * (Δm : ℂ))
  have hsum_eq : (∑ k : Fin (2 ^ t), Complex.exp (Complex.I * (k : ℕ) * (Δm : ℂ))) =
      ∑ k ∈ Finset.range (2 ^ t), ζ ^ k := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Complex.exp_nat_mul]; congr 1; ring
  have hnorm_mul : ‖∑ k ∈ Finset.range (2 ^ t), ζ ^ k‖ * ‖ζ - 1‖ = ‖ζ ^ (2 ^ t) - 1‖ := by
    rw [← norm_mul, geom_sum_mul ζ (2 ^ t)]
  have hnum : ‖ζ ^ (2 ^ t) - 1‖ ≤ 2 := by
    have hζ1 : ‖ζ‖ = 1 := by
      dsimp only [ζ]; rw [mul_comm Complex.I _]; exact Complex.norm_exp_ofReal_mul_I _
    calc ‖ζ ^ (2 ^ t) - 1‖ ≤ ‖ζ ^ (2 ^ t)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hζ1, one_pow, norm_one]; norm_num
  have hsum_le : ‖∑ k ∈ Finset.range (2 ^ t), ζ ^ k‖ ≤ Real.pi / |Δm| := by
    rw [le_div_iff₀ (abs_pos.mpr hΔ0)]
    have hmul_le : ‖∑ k ∈ Finset.range (2 ^ t), ζ ^ k‖ * (2 * |Δm| / Real.pi) ≤ 2 :=
      le_trans (mul_le_mul_of_nonneg_left (norm_exp_sub_one_ge hΔ_le_pi) (norm_nonneg _))
        (hnorm_mul ▸ hnum)
    have hdiv : ‖∑ k ∈ Finset.range (2 ^ t), ζ ^ k‖ * (2 * |Δm|) / Real.pi ≤ 2 := by
      simpa [mul_div_assoc] using hmul_le
    linarith [(div_le_iff₀ Real.pi_pos).mp hdiv]
  rw [hsum_eq]
  calc (((2 ^ t : ℕ) : ℝ))⁻¹ * ‖∑ k ∈ Finset.range (2 ^ t), ζ ^ k‖
      ≤ (((2 ^ t : ℕ) : ℝ))⁻¹ * (Real.pi / |Δm|) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = Real.pi / (((2 ^ t : ℕ) : ℝ) * |Δm|) := by ring

private lemma qpe_bad_freq_sum_le {t : ℕ} (hNpos : 0 < 2 ^ t) {θ ε : ℝ}
    (hε0 : 0 < ε) (hε_lt_pi : ε < Real.pi) (ht : 16 * Real.pi / ε ^ 2 ≤ ((2 ^ t : ℕ) : ℝ))
    {Δ : Fin (2 ^ t) → ℝ} {kInt : Fin (2 ^ t) → ℤ} (hkInt_inj : Function.Injective kInt)
    (hΔ_eq : ∀ m : Fin (2 ^ t),
      Δ m = θ - 2 * Real.pi * ((kInt m : ℤ) : ℝ) / ((2 ^ t : ℕ) : ℝ))
    (hamp_bd : ∀ m : Fin (2 ^ t), Δ m ≠ 0 →
      ‖qpePhaseAmp t θ m‖ ≤ Real.pi / (((2 ^ t : ℕ) : ℝ) * |Δ m|)) :
    (∑ m ∈ (Finset.univ : Finset (Fin (2 ^ t))).filter fun m ↦ ε < |Δ m|,
      ‖qpePhaseAmp t θ m‖ ^ 2) ≤ 4 * Real.pi / (((2 ^ t : ℕ) : ℝ) * ε) := by
  have hNreal : (0 : ℝ) < ((2 ^ t : ℕ) : ℝ) := Nat.cast_pos.mpr hNpos
  let bad : Finset (Fin (2 ^ t)) := Finset.univ.filter fun m ↦ ε < |Δ m|
  let x₀ : ℝ := ((2 ^ t : ℕ) : ℝ) * θ / (2 * Real.pi)
  let kStar : ℤ := ⌊x₀⌋
  let f : ℝ := x₀ - (kStar : ℝ)
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le x₀)
  have hf1 : f < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x₀)
  let d : Fin (2 ^ t) → ℤ := fun m ↦ kInt m - kStar
  have hd_inj : Function.Injective d := fun m₁ m₂ h ↦ hkInt_inj (sub_left_inj.mp h)
  have hΔ_f : ∀ m : Fin (2 ^ t), Δ m = 2 * Real.pi / ((2 ^ t : ℕ) : ℝ) * (f - (d m : ℝ)) :=
    fun m ↦ by
      rw [hΔ_eq m]; simp only [d, f, x₀]; push_cast
      field_simp [hNreal.ne', Real.pi_ne_zero]; ring
  have hterm_sq : ∀ m ∈ bad, ‖qpePhaseAmp t θ m‖ ^ 2 ≤ (1 / 4 : ℝ) * (((f - (d m : ℝ)) ^ 2)⁻¹) :=
    fun m hm ↦ by
      have hm_gt : ε < |Δ m| := (Finset.mem_filter.mp hm).2
      have hb := hamp_bd m (abs_pos.mp (lt_trans hε0 hm_gt))
      have hsq : ‖qpePhaseAmp t θ m‖ ^ 2 ≤ (Real.pi / (((2 ^ t : ℕ) : ℝ) * |Δ m|)) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (qpePhaseAmp t θ m)]) hb
      have hΔ_sq : |Δ m| ^ 2 = (2 * Real.pi / ((2 ^ t : ℕ) : ℝ)) ^ 2 * (f - (d m : ℝ)) ^ 2 := by
        rw [sq_abs, hΔ_f m]; ring
      have hEq : (Real.pi / (((2 ^ t : ℕ) : ℝ) * |Δ m|)) ^ 2 =
          (1 / 4 : ℝ) * (((f - (d m : ℝ)) ^ 2)⁻¹) := by
        rw [div_pow, mul_pow, hΔ_sq]; field_simp [hNreal.ne', Real.pi_ne_zero]; ring
      linarith
  let J₀ : ℕ := ⌊((2 ^ t : ℕ) : ℝ) * ε / (2 * Real.pi)⌋.toNat
  have hthresh_gt2 : (2 : ℝ) < ((2 ^ t : ℕ) : ℝ) * ε / (2 * Real.pi) := by
    have h1 : 8 / ε ≤ ((2 ^ t : ℕ) : ℝ) * ε / (2 * Real.pi) := by
      rw [div_le_div_iff₀ hε0 (by positivity)]
      have h2 : 16 * Real.pi ≤ ((2 ^ t : ℕ) : ℝ) * ε ^ 2 := (div_le_iff₀ (by positivity)).mp ht
      nlinarith [Real.pi_pos]
    have h2 : (2 : ℝ) < 8 / ε := by rw [lt_div_iff₀ hε0]; linarith [Real.pi_lt_four]
    linarith
  have hJ₀_ge2 : 2 ≤ J₀ := by
    have hfl_ge2 : (2 : ℤ) ≤ ⌊((2 ^ t : ℕ) : ℝ) * ε / (2 * Real.pi)⌋ :=
      Int.le_floor.mpr (by exact_mod_cast hthresh_gt2.le)
    omega
  have hcast_J₀ : (J₀ : ℝ) = (⌊((2 ^ t : ℕ) : ℝ) * ε / (2 * Real.pi)⌋ : ℝ) := by
    have h0 : 0 ≤ ⌊((2 ^ t : ℕ) : ℝ) * ε / (2 * Real.pi)⌋ := Int.floor_nonneg.mpr (by linarith)
    dsimp only [J₀]; rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  have hJ₀_le : (J₀ : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) * ε / (2 * Real.pi) := by
    rw [hcast_J₀]; exact Int.floor_le _
  have hthresh_lt : ((2 ^ t : ℕ) : ℝ) * ε / (2 * Real.pi) < (J₀ : ℝ) + 1 := by
    rw [hcast_J₀]; exact Int.lt_floor_add_one _
  have hscale : ∀ x : ℝ, (2 * Real.pi / ((2 ^ t : ℕ) : ℝ) * x) *
      (((2 ^ t : ℕ) : ℝ) / (2 * Real.pi)) = x := fun x ↦ by
    field_simp [hNreal.ne', Real.pi_ne_zero]
  let badPos : Finset (Fin (2 ^ t)) := bad.filter fun m ↦ 1 ≤ d m
  let badNeg : Finset (Fin (2 ^ t)) := bad.filter fun m ↦ ¬ (1 ≤ d m)
  have hpos_sum : (∑ m ∈ badPos, ((f - (d m : ℝ)) ^ 2)⁻¹) ≤ ((J₀ : ℝ) - 1)⁻¹ := by
    refine qpe_bad_pos_sum_le hJ₀_ge2 hd_inj hf0 hf1.le badPos fun m hm ↦ ?_
    have hm_pos : 1 ≤ d m := (Finset.mem_filter.mp hm).2
    have hm_gt : ε < |Δ m| := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
    have hsub_pos : 0 < (d m : ℝ) - f := by
      have : (1 : ℝ) ≤ (d m : ℝ) := by exact_mod_cast hm_pos
      linarith
    rw [hΔ_f m, abs_mul, abs_of_pos (by positivity), abs_sub_comm, abs_of_pos hsub_pos] at hm_gt
    have hlt1 := mul_lt_mul_of_pos_right hm_gt
      (by positivity : (0 : ℝ) < ((2 ^ t : ℕ) : ℝ) / (2 * Real.pi))
    rw [hscale] at hlt1
    rw [show ε * (((2 ^ t : ℕ) : ℝ) / (2 * Real.pi)) =
      ((2 ^ t : ℕ) : ℝ) * ε / (2 * Real.pi) by ring] at hlt1
    exact ⟨hm_pos, by linarith⟩
  have hneg_sum : (∑ m ∈ badNeg, ((f - (d m : ℝ)) ^ 2)⁻¹) ≤ ((J₀ : ℝ) - 1)⁻¹ := by
    refine qpe_bad_nonpos_sum_le hJ₀_ge2 hd_inj hf0 hf1.le badNeg fun m hm ↦ ?_
    have hm_le : d m ≤ 0 := by have := (Finset.mem_filter.mp hm).2; omega
    have hm_gt : ε < |Δ m| := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
    have hsub_nonneg : 0 ≤ f - (d m : ℝ) := by
      have : (d m : ℝ) ≤ 0 := by exact_mod_cast hm_le
      linarith
    rw [hΔ_f m, abs_mul, abs_of_pos (by positivity), abs_of_nonneg hsub_nonneg] at hm_gt
    have hlt1 := mul_lt_mul_of_pos_right hm_gt
      (by positivity : (0 : ℝ) < ((2 ^ t : ℕ) : ℝ) / (2 * Real.pi))
    rw [hscale] at hlt1
    rw [show ε * (((2 ^ t : ℕ) : ℝ) / (2 * Real.pi)) =
      ((2 ^ t : ℕ) : ℝ) * ε / (2 * Real.pi) by ring] at hlt1
    exact ⟨hm_le, by linarith⟩
  have hsplit : (∑ m ∈ bad, ((f - (d m : ℝ)) ^ 2)⁻¹) =
      (∑ m ∈ badPos, ((f - (d m : ℝ)) ^ 2)⁻¹) + (∑ m ∈ badNeg, ((f - (d m : ℝ)) ^ 2)⁻¹) :=
    (Finset.sum_filter_add_sum_filter_not bad (fun m ↦ 1 ≤ d m) _).symm
  have hsum_inv_le : (∑ m ∈ bad, ‖qpePhaseAmp t θ m‖ ^ 2) ≤ (2 * ((J₀ : ℝ) - 1))⁻¹ := by
    calc (∑ m ∈ bad, ‖qpePhaseAmp t θ m‖ ^ 2)
        ≤ ∑ m ∈ bad, (1 / 4 : ℝ) * (((f - (d m : ℝ)) ^ 2)⁻¹) := Finset.sum_le_sum hterm_sq
      _ = (1 / 4 : ℝ) * (∑ m ∈ bad, ((f - (d m : ℝ)) ^ 2)⁻¹) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 4 : ℝ) * (((J₀ : ℝ) - 1)⁻¹ + ((J₀ : ℝ) - 1)⁻¹) := by
          rw [hsplit]; exact mul_le_mul_of_nonneg_left (add_le_add hpos_sum hneg_sum) (by norm_num)
      _ = (2 * ((J₀ : ℝ) - 1))⁻¹ := by
          rw [← two_mul, ← mul_assoc, show (1 / 4 : ℝ) * 2 = (2 : ℝ)⁻¹ by norm_num, ← mul_inv]
  have hJ₀_real2 : (2 : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast hJ₀_ge2
  have hJ_bound : ((2 ^ t : ℕ) : ℝ) * ε / (4 * Real.pi) ≤ 2 * ((J₀ : ℝ) - 1) := by
    have h1 : ((2 ^ t : ℕ) : ℝ) * ε / (4 * Real.pi) < ((J₀ : ℝ) + 1) / 2 := by
      rw [show ((2 ^ t : ℕ) : ℝ) * ε / (4 * Real.pi) =
        (((2 ^ t : ℕ) : ℝ) * ε / (2 * Real.pi)) / 2 by ring]
      exact div_lt_div_of_pos_right hthresh_lt (by norm_num)
    linarith
  have hinv_le := inv_anti₀ (by positivity : 0 < ((2 ^ t : ℕ) : ℝ) * ε / (4 * Real.pi)) hJ_bound
  rw [inv_div] at hinv_le; exact le_trans hsum_inv_le hinv_le

private lemma norm_qpe_eigenvalue_error_le {t : ℕ} {θ η ε : ℝ}
    (hη : 0 < η) (hθ : |θ| ≤ Real.pi - η) (hε0 : 0 < ε) (hεη : ε < η)
    (ht : 16 * Real.pi / ε ^ 2 ≤ ((2 ^ t : ℕ) : ℝ)) :
    ‖(∑ m : Fin (2 ^ t), ((‖qpePhaseAmp t θ m‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((signedPhaseAngle t m / 2 : ℝ) : ℂ))) -
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))‖ ≤ ε := by
  have hη_le_pi : η ≤ Real.pi := by have := abs_nonneg θ; linarith
  have hε_lt_pi : ε < Real.pi := lt_of_lt_of_le hεη hη_le_pi
  have hN_gt5 : (5 : ℝ) < ((2 ^ t : ℕ) : ℝ) := by
    have h1 : 16 * Real.pi / Real.pi ^ 2 < 16 * Real.pi / ε ^ 2 :=
      div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)
    have h2 : (5 : ℝ) < 16 * Real.pi / Real.pi ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith [Real.pi_lt_d2, Real.pi_gt_three]
    linarith
  have hNpos : 0 < 2 ^ t := by
    by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hN_gt5; linarith
  have hNreal : (0 : ℝ) < ((2 ^ t : ℕ) : ℝ) := Nat.cast_pos.mpr hNpos
  let rInt : Fin (2 ^ t) → ℤ := fun m ↦
    if Real.pi < θ - signedPhaseAngle t m then 1
    else if θ - signedPhaseAngle t m < -Real.pi then -1 else 0
  let Δ : Fin (2 ^ t) → ℝ := fun m ↦ θ - signedPhaseAngle t m - 2 * Real.pi * ((rInt m : ℤ) : ℝ)
  have hΔ_le_pi : ∀ m : Fin (2 ^ t), |Δ m| ≤ Real.pi := fun m ↦ by
    obtain ⟨hm_gt, hm_le⟩ := signedPhaseAngle_mem t m
    rcases abs_le.mp hθ with ⟨hθ_ge, hθ_le⟩
    simp only [Δ, rInt]; split_ifs <;> (push_cast; rw [abs_le]; constructor <;> linarith)
  have hΔ_good : ∀ m : Fin (2 ^ t), |Δ m| ≤ ε → |signedPhaseAngle t m - θ| ≤ ε := fun m hm ↦ by
    obtain ⟨hm_gt, hm_le⟩ := signedPhaseAngle_mem t m
    rcases abs_le.mp hθ with ⟨hθ_ge, hθ_le⟩
    simp only [Δ, rInt] at hm ⊢; split_ifs at hm with h1 h2
    · have : η < |θ - signedPhaseAngle t m - 2 * Real.pi * (1 : ℤ)| := by
        rw [lt_abs]; right; push_cast; linarith
      linarith
    · have : η ≤ |θ - signedPhaseAngle t m - 2 * Real.pi * (-1 : ℤ)| :=
        le_trans (by push_cast; linarith) (le_abs_self _)
      linarith
    · rw [show θ - signedPhaseAngle t m - 2 * Real.pi * ((0 : ℤ) : ℝ) =
        θ - signedPhaseAngle t m by simp, abs_sub_comm] at hm; exact hm
  let kInt : Fin (2 ^ t) → ℤ := fun m ↦
    ((m : ℕ) : ℤ) - (if 2 * (m : ℕ) ≤ 2 ^ t then 0 else ((2 ^ t : ℕ) : ℤ)) +
      ((2 ^ t : ℕ) : ℤ) * rInt m
  have hkInt_inj : Function.Injective kInt := fun m₁ m₂ heq ↦ by
    have hmod : ∀ m : Fin (2 ^ t), kInt m % ((2 ^ t : ℕ) : ℤ) = ((m : ℕ) : ℤ) := fun m ↦ by
      simp only [kInt]; split_ifs
      · rw [sub_zero, add_comm, Int.mul_add_emod_self_left, ← Int.natCast_emod,
          Nat.mod_eq_of_lt m.isLt]
      · rw [show (((m : ℕ) : ℤ) - ((2 ^ t : ℕ) : ℤ) + ((2 ^ t : ℕ) : ℤ) * rInt m) =
            ((m : ℕ) : ℤ) + ((2 ^ t : ℕ) : ℤ) * (rInt m - 1) by ring,
          Int.add_mul_emod_self_left, ← Int.natCast_emod, Nat.mod_eq_of_lt m.isLt]
    exact Fin.ext (Int.ofNat.inj (by have h := hmod m₁; rw [heq, hmod m₂] at h; exact h.symm))
  have hΔ_eq_kInt : ∀ m : Fin (2 ^ t),
      Δ m = θ - 2 * Real.pi * ((kInt m : ℤ) : ℝ) / ((2 ^ t : ℕ) : ℝ) := fun m ↦ by
    simp only [Δ, kInt, signedPhaseAngle_def]
    split_ifs <;> (push_cast; field_simp [hNreal.ne']; ring)
  have hamp_eq : ∀ m : Fin (2 ^ t), qpePhaseAmp t θ m =
      (((2 ^ t : ℕ) : ℂ))⁻¹ * ∑ k : Fin (2 ^ t), Complex.exp (Complex.I * (k : ℕ) * (Δ m : ℂ)) :=
    fun m ↦ by
      rw [qpePhaseAmp]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      let q : ℤ := rInt m - if 2 * (m : ℕ) ≤ 2 ^ t then 0 else 1
      have harg : Complex.I * (k : ℕ) * (θ - 2 * Real.pi * (m : ℕ) / (2 ^ t : ℕ)) =
          Complex.I * (k : ℕ) * (Δ m : ℂ) +
            (((k : ℕ) : ℤ) * q : ℤ) * (2 * Real.pi * Complex.I) := by
        simp only [Δ, signedPhaseAngle_def, q]
        split_ifs <;> (push_cast; field_simp [show ((2 ^ t : ℕ) : ℂ) ≠ 0 from
          Nat.cast_ne_zero.mpr hNpos.ne']; ring)
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let bad : Finset (Fin (2 ^ t)) := Finset.univ.filter fun m ↦ ε < |Δ m|
  let good : Finset (Fin (2 ^ t)) := Finset.univ.filter fun m ↦ ¬ (ε < |Δ m|)
  have hbad_sum := qpe_bad_freq_sum_le hNpos hε0 hε_lt_pi ht hkInt_inj hΔ_eq_kInt
    fun m hΔ0 ↦ qpePhaseAmp_norm_le_of_eq (hΔ_le_pi m) hΔ0 (hamp_eq m)
  let δ : Fin (2 ^ t) → ℂ := fun m ↦
    Complex.exp (Complex.I * ((signedPhaseAngle t m / 2 : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
  have hsum1 : (∑ m : Fin (2 ^ t), ((‖qpePhaseAmp t θ m‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, sum_norm_sq_qpePhaseAmp t θ, Complex.ofReal_one]
  have hdiff_eq :
      (∑ m : Fin (2 ^ t), ((‖qpePhaseAmp t θ m‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((signedPhaseAngle t m / 2 : ℝ) : ℂ))) -
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      ∑ m : Fin (2 ^ t), ((‖qpePhaseAmp t θ m‖ ^ 2 : ℝ) : ℂ) * δ m := by
    calc _ = (∑ m : Fin (2 ^ t), ((‖qpePhaseAmp t θ m‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((signedPhaseAngle t m / 2 : ℝ) : ℂ))) -
          (∑ m : Fin (2 ^ t), ((‖qpePhaseAmp t θ m‖ ^ 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by rw [hsum1, one_mul]
      _ = _ := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp only [δ]; ring
  rw [hdiff_eq]
  have hterm_norm : ∀ m : Fin (2 ^ t),
      ‖((‖qpePhaseAmp t θ m‖ ^ 2 : ℝ) : ℂ) * δ m‖ = ‖qpePhaseAmp t θ m‖ ^ 2 * ‖δ m‖ := fun m ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hnorm_split : ‖∑ m : Fin (2 ^ t), ((‖qpePhaseAmp t θ m‖ ^ 2 : ℝ) : ℂ) * δ m‖ ≤
      (∑ m ∈ good, ‖qpePhaseAmp t θ m‖ ^ 2 * ‖δ m‖) +
      (∑ m ∈ bad, ‖qpePhaseAmp t θ m‖ ^ 2 * ‖δ m‖) := by
    have h1 := norm_sum_le (Finset.univ : Finset (Fin (2 ^ t)))
      (fun m : Fin (2 ^ t) ↦ ((‖qpePhaseAmp t θ m‖ ^ 2 : ℝ) : ℂ) * δ m)
    simp_rw [hterm_norm] at h1
    have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun m : Fin (2 ^ t) ↦ ε < |Δ m|)
      (fun m : Fin (2 ^ t) ↦ ‖qpePhaseAmp t θ m‖ ^ 2 * ‖δ m‖)).symm
    rw [add_comm] at hsp; exact le_trans h1 hsp.le
  have hgood_le : (∑ m ∈ good, ‖qpePhaseAmp t θ m‖ ^ 2 * ‖δ m‖) ≤ ε / 2 := by
    have hterm : ∀ m ∈ good, ‖qpePhaseAmp t θ m‖ ^ 2 * ‖δ m‖ ≤ ‖qpePhaseAmp t θ m‖ ^ 2 * (ε / 2) :=
      fun m hm ↦ by
        have hm_le : |Δ m| ≤ ε := not_lt.mp (Finset.mem_filter.mp hm).2
        have hdiff := norm_exp_sub_exp_le (signedPhaseAngle t m / 2) (θ / 2)
        rw [show signedPhaseAngle t m / 2 - θ / 2 = (signedPhaseAngle t m - θ) / 2 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hdiff
        exact mul_le_mul_of_nonneg_left
          (le_trans hdiff (div_le_div_of_nonneg_right (hΔ_good m hm_le) (by norm_num)))
          (sq_nonneg _)
    calc (∑ m ∈ good, ‖qpePhaseAmp t θ m‖ ^ 2 * ‖δ m‖)
        ≤ ∑ m ∈ good, ‖qpePhaseAmp t θ m‖ ^ 2 * (ε / 2) := Finset.sum_le_sum hterm
      _ = (∑ m ∈ good, ‖qpePhaseAmp t θ m‖ ^ 2) * (ε / 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right
          (le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
            (sum_norm_sq_qpePhaseAmp t θ).le) (by positivity)
      _ = ε / 2 := one_mul _
  have hbad_le : (∑ m ∈ bad, ‖qpePhaseAmp t θ m‖ ^ 2 * ‖δ m‖) ≤ ε / 2 := by
    have hterm : ∀ m ∈ bad, ‖qpePhaseAmp t θ m‖ ^ 2 * ‖δ m‖ ≤ ‖qpePhaseAmp t θ m‖ ^ 2 * 2 :=
      fun m _ ↦ mul_le_mul_of_nonneg_left (le_trans (norm_sub_le _ _) (by
        rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I,
          mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]; norm_num)) (sq_nonneg _)
    have h8 : 2 * (4 * Real.pi / (((2 ^ t : ℕ) : ℝ) * ε)) ≤ ε / 2 := by
      have h1 : 16 * Real.pi ≤ ((2 ^ t : ℕ) : ℝ) * ε ^ 2 := (div_le_iff₀ (by positivity)).mp ht
      rw [show 2 * (4 * Real.pi / (((2 ^ t : ℕ) : ℝ) * ε)) =
        8 * Real.pi / (((2 ^ t : ℕ) : ℝ) * ε) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc (∑ m ∈ bad, ‖qpePhaseAmp t θ m‖ ^ 2 * ‖δ m‖)
        ≤ ∑ m ∈ bad, ‖qpePhaseAmp t θ m‖ ^ 2 * 2 := Finset.sum_le_sum hterm
      _ = 2 * (∑ m ∈ bad, ‖qpePhaseAmp t θ m‖ ^ 2) := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ 2 * (4 * Real.pi / (((2 ^ t : ℕ) : ℝ) * ε)) :=
        mul_le_mul_of_nonneg_left hbad_sum (by norm_num)
      _ ≤ ε / 2 := h8
  linarith

private lemma qpe_eigenvector_err_le {α ι κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : ι → ℂ} {v : κ → ℂ} {σ : ℝ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (hσ : 0 ≤ σ) (hs : 0 < s)
    (hAv : A *ᵥ v = (σ : ℂ) • u) (hAu : Aᴴ *ᵥ u = (σ : ℂ) • v)
    {η ε : ℝ} (hη : 0 < η) (hk_act : η ≤ 2 * Real.arcsin (σ / s))
    (hε0 : 0 < ε) (hεη : ε < η) {t : ℕ} (ht : 16 * Real.pi / ε ^ 2 ≤ ((2 ^ t : ℕ) : ℝ)) :
    let W := reflectionWalk M N
    let err : α → ℂ := fun a ↦
      (qpeSingularVectorStep W t *ᵥ
        (fun p : Fin (2 ^ t) × α ↦ if p.1 = 0 then (M *ᵥ u) p.2 else 0)) (0, a) - (N *ᵥ v) a
    err ∈ Submodule.span ℂ {M *ᵥ u, N *ᵥ v} ∧ ‖WithLp.toLp 2 err‖ ^ 2 ≤ ε ^ 2 := by
  intro W err
  have hWunit : W ∈ Matrix.unitaryGroup α ℂ := reflectionWalk_mem_unitaryGroup hM hN
  let P₀ : (α → ℂ) → (α → ℂ) := fun ψ a ↦
    (qpeSingularVectorStep W t *ᵥ (fun p : Fin (2 ^ t) × α ↦ if p.1 = 0 then ψ p.2 else 0)) (0, a)
  have hP0_add : ∀ ψ₁ ψ₂, P₀ (ψ₁ + ψ₂) = P₀ ψ₁ + P₀ ψ₂ := fun ψ₁ ψ₂ ↦ by
    ext a
    have hvec : (fun p : Fin (2 ^ t) × α ↦ if p.1 = 0 then (ψ₁ + ψ₂) p.2 else 0) =
        (fun p : Fin (2 ^ t) × α ↦ if p.1 = 0 then ψ₁ p.2 else 0) +
          (fun p : Fin (2 ^ t) × α ↦ if p.1 = 0 then ψ₂ p.2 else 0) := by
      ext ⟨m, b⟩; by_cases h : m = 0 <;> simp [h]
    dsimp only [P₀]; rw [hvec, Matrix.mulVec_add]; rfl
  have hP0_smul : ∀ c : ℂ, ∀ ψ : α → ℂ, P₀ (c • ψ) = c • P₀ ψ := fun c ψ ↦ by
    ext a
    have hvec : (fun p : Fin (2 ^ t) × α ↦ if p.1 = 0 then (c • ψ) p.2 else 0) =
        c • (fun p : Fin (2 ^ t) × α ↦ if p.1 = 0 then ψ p.2 else 0) := by
      ext ⟨m, b⟩; by_cases h : m = 0 <;> simp [h]
    dsimp only [P₀]; rw [hvec, Matrix.mulVec_smul]; rfl
  let γ : ℝ → ℂ := fun θ ↦ ∑ m : Fin (2 ^ t),
    ((‖qpePhaseAmp t θ m‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((signedPhaseAngle t m / 2 : ℝ) : ℂ))
  obtain ⟨_hc0, hc1⟩ := singularValue_div_mem_Icc hM hN hMN hu hv hσ hs hAv
  have harc_sum : Real.arcsin (σ / s) + Real.arccos (σ / s) = Real.pi / 2 := by
    have := Real.arccos_eq_pi_div_two_sub_arcsin (σ / s); linarith
  by_cases hlt : σ / s < 1
  · let χ : ℝ := 2 * Real.arccos (σ / s)
    have hχ_nonneg : 0 ≤ χ := mul_nonneg (by norm_num) (Real.arccos_nonneg _)
    have hχ_le : χ ≤ Real.pi - η := by linarith
    let evPlus := singularWalkEigenvectorPlus M N u v σ s
    let evMinus := singularWalkEigenvectorMinus M N u v σ s
    have hWplus : W *ᵥ evPlus = Complex.exp (Complex.I * ((-χ : ℝ) : ℂ)) • evPlus := by
      rw [show Complex.I * ((-χ : ℝ) : ℂ) = -Complex.I * (χ : ℂ) by push_cast; ring]
      exact reflectionWalk_mulVec_eigenvectorPlus hM hN hMN hσ hs hlt hAv hAu
    have hWminus : W *ᵥ evMinus = Complex.exp (Complex.I * (χ : ℂ)) • evMinus :=
      reflectionWalk_mulVec_eigenvectorMinus hM hN hMN hσ hs hlt hAv hAu
    have hPplus : P₀ evPlus = γ (-χ) • evPlus := by
      ext a; exact qpeSingularVectorStep_postSelect_eigenvector hWunit t (-χ) hWplus a
    have hPminus : P₀ evMinus = γ χ • evMinus := by
      ext a; exact qpeSingularVectorStep_postSelect_eigenvector hWunit t χ hWminus a
    have hNv : N *ᵥ v = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
        (Complex.exp (Complex.I * (((-χ / 2 : ℝ) : ℂ))) • evPlus +
          Complex.exp (Complex.I * (((χ / 2 : ℝ) : ℂ))) • evMinus) := by
      rw [show Complex.I * (((-χ / 2 : ℝ) : ℂ)) = -Complex.I * (Real.arccos (σ / s) : ℂ) by
            simp only [χ]; push_cast; ring,
        show Complex.I * (((χ / 2 : ℝ) : ℂ)) = Complex.I * (Real.arccos (σ / s) : ℂ) by
            simp only [χ]; push_cast; ring]
      exact isometry_mulVec_right_eq_eigenvectors M N u v hσ hs hlt
    let dPlus : ℂ := γ (-χ) - Complex.exp (Complex.I * (((-χ / 2 : ℝ) : ℂ)))
    let dMinus : ℂ := γ χ - Complex.exp (Complex.I * (((χ / 2 : ℝ) : ℂ)))
    have herr_eq : err = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (dPlus • evPlus + dMinus • evMinus) := by
      change P₀ (M *ᵥ u) - N *ᵥ v = _
      rw [isometry_mulVec_left_eq_eigenvectors M N u v σ s, hP0_smul, hP0_add, hPplus, hPminus, hNv]
      ext a; simp only [dPlus, dMinus, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    have hmem : err ∈ Submodule.span ℂ {M *ᵥ u, N *ᵥ v} := by
      rw [herr_eq]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (eigenvector_mem_singularSubspace M N u v σ s true))
        (Submodule.smul_mem _ _ (eigenvector_mem_singularSubspace M N u v σ s false)))
    have hδplus := norm_qpe_eigenvalue_error_le hη
      (by rw [abs_neg, abs_of_nonneg hχ_nonneg]; exact hχ_le) hε0 hεη ht
    have hδminus := norm_qpe_eigenvalue_error_le hη
      (by rw [abs_of_nonneg hχ_nonneg]; exact hχ_le) hε0 hεη ht
    obtain ⟨hpp, hpm, _, hmm⟩ := singularWalkEigenvectors_dots hM hN hMN hu hv hσ hs hlt hAv
    have horth : star (dPlus • evPlus) ⬝ᵥ (dMinus • evMinus) = 0 := by
      rw [star_smul, smul_dotProduct, dotProduct_smul, hpm, smul_zero, smul_zero]
    have hnorm_p : ‖WithLp.toLp 2 evPlus‖ ^ 2 = 1 := by
      rw [norm_sq_toLp_eq_re_dotProduct, hpp, Complex.one_re]
    have hnorm_m : ‖WithLp.toLp 2 evMinus‖ ^ 2 = 1 := by
      rw [norm_sq_toLp_eq_re_dotProduct, hmm, Complex.one_re]
    have hnorm_err : ‖WithLp.toLp 2 err‖ ^ 2 ≤ ε ^ 2 := by
      rw [herr_eq, norm_sq_toLp_smul, norm_sq_toLp_add_of_dotProduct_eq_zero horth,
        norm_sq_toLp_smul, norm_sq_toLp_smul, hnorm_p, hnorm_m, mul_one, mul_one,
        show ‖((Real.sqrt 2 : ℝ)⁻¹ : ℂ)‖ ^ 2 = (1 / 2 : ℝ) by
          rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
            Real.sq_sqrt (by norm_num), one_div]]
      have hsq1 : ‖dPlus‖ ^ 2 ≤ ε ^ 2 := sq_le_sq' (by linarith [norm_nonneg dPlus]) hδplus
      have hsq2 : ‖dMinus‖ ^ 2 ≤ ε ^ 2 := sq_le_sq' (by linarith [norm_nonneg dMinus]) hδminus
      linarith
    exact ⟨hmem, hnorm_err⟩
  · have heq1 : σ / s = 1 := le_antisymm hc1 (not_lt.mp hlt)
    have hNv_eq : N *ᵥ v = M *ᵥ u := sub_eq_zero.mp (eq_zero_of_dotProduct_self_eq_zero
      (by simpa [heq1] using residual_dotProduct_self hM hN hMN hu hv hAv))
    have hWmu : W *ᵥ (M *ᵥ u) = Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) • (M *ᵥ u) := by
      rw [reflectionWalk_mulVec_left hM hMN hAu, heq1, hNv_eq]; simp [two_smul]
    have hPmu : P₀ (M *ᵥ u) = γ 0 • (M *ᵥ u) := by
      ext a; exact qpeSingularVectorStep_postSelect_eigenvector hWunit t 0 hWmu a
    let dZero : ℂ := γ 0 - 1
    have herr_eq : err = dZero • (M *ᵥ u) := by
      change P₀ (M *ᵥ u) - N *ᵥ v = _; rw [hPmu, hNv_eq]
      ext a; simp only [dZero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hmem : err ∈ Submodule.span ℂ {M *ᵥ u, N *ᵥ v} := by
      rw [herr_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    have h0_le : |(0 : ℝ)| ≤ Real.pi - η := by
      have harc1 : Real.arcsin (σ / s) = Real.pi / 2 := by rw [heq1, Real.arcsin_one]
      rw [abs_zero]; linarith
    have hδ0 : ‖dZero‖ ≤ ε := by
      simpa only [dZero, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero] using
        norm_qpe_eigenvalue_error_le hη h0_le hε0 hεη ht
    have hnorm_mu : ‖WithLp.toLp 2 (M *ᵥ u)‖ ^ 2 = 1 := by
      rw [norm_sq_toLp_eq_re_dotProduct, isometry_mulVec_dotProduct hM, hu, Complex.one_re]
    change err ∈ _ ∧ ‖WithLp.toLp 2 err‖ ^ 2 ≤ ε ^ 2
    rw [herr_eq, norm_sq_toLp_smul, hnorm_mu, mul_one]
    exact ⟨herr_eq ▸ hmem, sq_le_sq' (by linarith [norm_nonneg dZero]) hδ0⟩

/-- Non-dyadic $t$-qubit QPE error bound for singular vector transition:
for any $y = \sum_k \beta_k u_k$ supported on active singular indices where
$0 < \eta \le 2 \arcsin(\sigma_k / s)$ and any $\varepsilon \in (0, \eta)$, if
$2^t \ge 16\pi / \varepsilon^2$, then post-selecting $|0\rangle$ in the phase register satisfies
$\bigl\| P_0 U_{\mathrm{SVT}}(W, t)(|0\rangle \otimes M y) - N \tilde{y} \bigr\|_2 \le
\varepsilon \|y\|_2$, where $\tilde{y} = \sum_k \beta_k v_k$. -/
theorem qpeSingularVectorStep_error_bound
    {α ι κ : Type*} {r : ℕ} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix α ι ℂ} {N : Matrix α κ ℂ} {A : Matrix ι κ ℂ} {s : ℝ}
    (hM : Mᴴ * M = 1) (hN : Nᴴ * N = 1) (hMN : Mᴴ * N = ((s⁻¹ : ℝ) : ℂ) • A)
    {u : Fin r → (ι → ℂ)} {v : Fin r → (κ → ℂ)} {σ : Fin r → ℝ}
    (hu : ∀ k k', star (u k) ⬝ᵥ u k' = if k = k' then 1 else 0)
    (hv : ∀ k k', star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0)
    (hσ : ∀ k, 0 ≤ σ k) (hs : 0 < s)
    (hAv : ∀ k, A *ᵥ v k = (σ k : ℂ) • u k)
    (hAu : ∀ k, Aᴴ *ᵥ u k = (σ k : ℂ) • v k)
    (β : Fin r → ℂ) {η ε : ℝ} (hη : 0 < η)
    (hactive : ∀ k, β k ≠ 0 → η ≤ 2 * Real.arcsin (σ k / s))
    (hε0 : 0 < ε) (hεη : ε < η)
    {t : ℕ} (ht : 16 * Real.pi / ε ^ 2 ≤ ((2 ^ t : ℕ) : ℝ)) :
    let W := reflectionWalk M N
    let y : ι → ℂ := ∑ k, β k • u k
    let yTarget : κ → ℂ := ∑ k, β k • v k
    ‖WithLp.toLp 2 (fun a ↦
      (qpeSingularVectorStep W t *ᵥ
        (fun p : Fin (2 ^ t) × α ↦ if p.1 = 0 then (M *ᵥ y) p.2 else 0)) (0, a) -
      (N *ᵥ yTarget) a)‖ ≤ ε * ‖WithLp.toLp 2 y‖ := by
  intro W y yTarget
  let P₀ : (α → ℂ) →ₗ[ℂ] (α → ℂ) :=
    { toFun := fun ψ a ↦ (qpeSingularVectorStep W t *ᵥ
        (fun p : Fin (2 ^ t) × α ↦ if p.1 = 0 then ψ p.2 else 0)) (0, a)
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext a
        have hvec : (fun p : Fin (2 ^ t) × α ↦ if p.1 = 0 then (ψ₁ + ψ₂) p.2 else 0) =
            (fun p : Fin (2 ^ t) × α ↦ if p.1 = 0 then ψ₁ p.2 else 0) +
              (fun p : Fin (2 ^ t) × α ↦ if p.1 = 0 then ψ₂ p.2 else 0) := by
          ext ⟨m, b⟩; by_cases h : m = 0 <;> simp [h]
        rw [hvec, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply]
      map_smul' := fun c ψ ↦ by
        ext a
        have hvec : (fun p : Fin (2 ^ t) × α ↦ if p.1 = 0 then (c • ψ) p.2 else 0) =
            c • (fun p : Fin (2 ^ t) × α ↦ if p.1 = 0 then ψ p.2 else 0) := by
          ext ⟨m, b⟩; by_cases h : m = 0 <;> simp [h]
        rw [hvec, Matrix.mulVec_smul, Pi.smul_apply, RingHom.id_apply, Pi.smul_apply] }
  let errVec : Fin r → (α → ℂ) := fun k ↦ P₀ (M *ᵥ u k) - N *ᵥ v k
  have herr_expand : (fun a ↦ (qpeSingularVectorStep W t *ᵥ
      (fun p : Fin (2 ^ t) × α ↦ if p.1 = 0 then (M *ᵥ y) p.2 else 0)) (0, a) -
      (N *ᵥ yTarget) a) = ∑ k : Fin r, β k • errVec k := by
    have hP0_sum : P₀ (M *ᵥ y) = ∑ k : Fin r, β k • P₀ (M *ᵥ u k) := by
      dsimp only [y]; rw [Matrix.mulVec_sum, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mulVec_smul, map_smul]
    have hNy_sum : N *ᵥ yTarget = ∑ k : Fin r, β k • (N *ᵥ v k) := by
      dsimp only [yTarget]; rw [Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Matrix.mulVec_smul N (β k) (v k)
    ext a
    have h1 := congrArg (fun z : α → ℂ ↦ z a) hP0_sum
    have h2 := congrArg (fun z : α → ℂ ↦ z a) hNy_sum
    change P₀ (M *ᵥ y) a - (N *ᵥ yTarget) a = (∑ k : Fin r, β k • errVec k) a
    rw [h1, h2]
    simp only [errVec, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hterm_prop : ∀ k : Fin r, β k ≠ 0 →
      errVec k ∈ Submodule.span ℂ {M *ᵥ u k, N *ᵥ v k} ∧ ‖WithLp.toLp 2 (errVec k)‖ ^ 2 ≤ ε ^ 2 :=
    fun k hk ↦ qpe_eigenvector_err_le hM hN hMN (by simpa using hu k k) (by simpa using hv k k)
      (hσ k) hs (hAv k) (hAu k) hη (hactive k hk) hε0 hεη ht
  have hmem_span : ∀ k : Fin r, β k • errVec k ∈ Submodule.span ℂ {M *ᵥ u k, N *ᵥ v k} := fun k ↦ by
    by_cases hk : β k = 0
    · simp [hk]
    · exact Submodule.smul_mem _ _ (hterm_prop k hk).1
  have hpair : ∀ k ∈ (Finset.univ : Finset (Fin r)), ∀ k' ∈ (Finset.univ : Finset (Fin r)),
      k ≠ k' → star (β k • errVec k) ⬝ᵥ (β k' • errVec k') = 0 := fun k _ k' _ hne ↦
    singularSubspace_dot_eq_zero_of_ne hM hN hMN hu hv hAv hne (hmem_span k) (hmem_span k')
  have hy_norm : ‖WithLp.toLp 2 y‖ ^ 2 = ∑ k : Fin r, ‖β k‖ ^ 2 := by
    have hpair_u : ∀ k ∈ (Finset.univ : Finset (Fin r)), ∀ k' ∈ (Finset.univ : Finset (Fin r)),
        k ≠ k' → star (β k • u k) ⬝ᵥ (β k' • u k') = 0 := fun k _ k' _ hne ↦ by
      rw [star_smul, smul_dotProduct, dotProduct_smul, hu k k', ite_eq_right hne, smul_zero,
        smul_zero]
    rw [show y = ∑ k : Fin r, β k • u k from rfl,
      norm_sq_toLp_sum_of_pairwise_dotProduct_eq_zero Finset.univ _ hpair_u]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnu : ‖WithLp.toLp 2 (u k)‖ ^ 2 = 1 := by
      rw [norm_sq_toLp_eq_re_dotProduct, show star (u k) ⬝ᵥ u k = 1 by simpa using hu k k,
        Complex.one_re]
    rw [norm_sq_toLp_smul, hnu, mul_one]
  have hsq_bound :
      ‖WithLp.toLp 2 (fun a ↦ (qpeSingularVectorStep W t *ᵥ
        (fun p : Fin (2 ^ t) × α ↦ if p.1 = 0 then (M *ᵥ y) p.2 else 0)) (0, a) -
        (N *ᵥ yTarget) a)‖ ^ 2 ≤ (ε * ‖WithLp.toLp 2 y‖) ^ 2 := by
    rw [herr_expand, norm_sq_toLp_sum_of_pairwise_dotProduct_eq_zero Finset.univ _ hpair]
    have hterm_le : ∀ k : Fin r, ‖WithLp.toLp 2 (β k • errVec k)‖ ^ 2 ≤ ‖β k‖ ^ 2 * ε ^ 2 := by
      intro k; by_cases hk : β k = 0
      · simp [hk]
      · rw [norm_sq_toLp_smul]; exact mul_le_mul_of_nonneg_left (hterm_prop k hk).2 (sq_nonneg _)
    calc (∑ k : Fin r, ‖WithLp.toLp 2 (β k • errVec k)‖ ^ 2)
        ≤ ∑ k : Fin r, ‖β k‖ ^ 2 * ε ^ 2 := Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = (∑ k : Fin r, ‖β k‖ ^ 2) * ε ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = (ε * ‖WithLp.toLp 2 y‖) ^ 2 := by rw [← hy_norm]; ring
  exact le_of_sq_le_sq hsq_bound (mul_nonneg hε0.le (norm_nonneg _))

end PhaseEstimation

/-! ### Non-Vacuity and Concrete `Fin 2` / `Fin 4` Witnesses -/

section Witnesses

private lemma fin_two_hadamard_isometry_mul :
    let N : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    Nᴴ * N = 1 := by
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Complex.conj_ofReal]
  linear_combination 2 * inv_sqrt_two_mul_self

-- Concrete 2-qubit (`Fin 4`) QFT and QPE circuit unitarity witness.
example :
    let M : Matrix (Fin 2) (Fin 1) ℂ := !![1; 0]
    let N : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    qftMatrix 2 ∈ Matrix.unitaryGroup (Fin 4) ℂ ∧
      qpeSingularVectorStep (reflectionWalk M N) 2 ∈ Matrix.unitaryGroup (Fin 4 × Fin 2) ℂ := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 1) ℂ := !![1; 0]
  have hM : Mᴴ * M = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨qftMatrix_mem_unitaryGroup 2,
    qpeSingularVectorStep_mem_unitaryGroup
      (reflectionWalk_mem_unitaryGroup hM fin_two_hadamard_isometry_mul) 2⟩

/-- Sharpness counterexample on `Fin 2`: in `qpeSingularVectorStep_error_bound`, the target state
must be $N \tilde{y}$ (using the right singular vectors $v_k$) rather than $M y$. -/
theorem qpeSingularVectorStep_sub_mulVec_left_counterexample :
    let M : Matrix (Fin 2) (Fin 1) ℂ := !![1; 0]
    let N : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    let y : Fin 1 → ℂ := fun _ ↦ 1
    let W := reflectionWalk M N
    (1 / 4 : ℝ) < ‖WithLp.toLp 2 (fun a ↦
      (qpeSingularVectorStep W 10 *ᵥ
        (fun p : Fin (2 ^ 10) × Fin 2 ↦ if p.1 = 0 then (M *ᵥ y) p.2 else 0)) (0, a) -
      (M *ᵥ y) a)‖ := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 1) ℂ := !![1; 0]
  let N : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  let u : Fin 1 → (Fin 1 → ℂ) := fun _ _ ↦ 1
  let v : Fin 1 → (Fin 1 → ℂ) := fun _ _ ↦ 1
  let σ : Fin 1 → ℝ := fun _ ↦ (Real.sqrt 2 : ℝ)⁻¹
  let β : Fin 1 → ℂ := fun _ ↦ 1
  have hM : Mᴴ * M = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  have hN : Nᴴ * N = 1 := fin_two_hadamard_isometry_mul
  have hMN : Mᴴ * N = ((1⁻¹ : ℝ) : ℂ) • A := by
    ext i j; fin_cases i; fin_cases j; simp [M, N, A, Matrix.mul_apply, Fin.sum_univ_two]
  have hu : ∀ k k' : Fin 1, star (u k) ⬝ᵥ u k' = if k = k' then 1 else 0 := fun k k' ↦ by
    fin_cases k; fin_cases k'; simp [u, dotProduct]
  have hv : ∀ k k' : Fin 1, star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0 := fun k k' ↦ by
    fin_cases k; fin_cases k'; simp [v, dotProduct]
  have hσ : ∀ k : Fin 1, 0 ≤ σ k := fun _ ↦ by positivity
  have hAv : ∀ k : Fin 1, A *ᵥ v k = (σ k : ℂ) • u k := fun k ↦ by
    fin_cases k; ext i; fin_cases i; simp [A, u, v, σ, Matrix.mulVec, dotProduct]
  have hAu : ∀ k : Fin 1, Aᴴ *ᵥ u k = (σ k : ℂ) • v k := fun k ↦ by
    fin_cases k; ext i; fin_cases i
    simp [A, u, v, σ, Matrix.mulVec, dotProduct, Complex.conj_ofReal]
  have hactive : ∀ k : Fin 1, β k ≠ 0 → Real.pi / 2 ≤ 2 * Real.arcsin (σ k / 1) := fun k _ ↦ by
    fin_cases k
    have harc : Real.arcsin ((Real.sqrt 2 : ℝ)⁻¹) = Real.pi / 4 := by
      have hsin : Real.sin (Real.pi / 4) = (Real.sqrt 2 : ℝ)⁻¹ := by
        rw [Real.sin_pi_div_four]; field_simp; rw [Real.sq_sqrt (by norm_num)]
      rw [← hsin]; exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    simp only [σ, div_one, harc]; linarith
  have ht : 16 * Real.pi / (1 / 4 : ℝ) ^ 2 ≤ ((2 ^ 10 : ℕ) : ℝ) := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    norm_num; linarith
  have hbound := qpeSingularVectorStep_error_bound hM hN hMN hu hv hσ one_pos hAv hAu β
    (by positivity : (0 : ℝ) < Real.pi / 2) hactive (by norm_num : (0 : ℝ) < 1 / 4)
    (by linarith [Real.pi_gt_three]) ht
  dsimp only at hbound
  let y : Fin 1 → ℂ := fun _ ↦ 1
  have hynorm : ‖WithLp.toLp 2 y‖ = 1 := by
    have h1 : ‖WithLp.toLp 2 y‖ ^ 2 = 1 := by
      rw [norm_sq_toLp_eq_re_dotProduct]; simp [y, dotProduct]
    nlinarith [norm_nonneg (WithLp.toLp 2 y)]
  simp only [Fin.sum_univ_one] at hbound
  have hβ0 : β 0 = 1 := rfl
  rw [hβ0, one_smul, show (u 0 : Fin 1 → ℂ) = y from rfl, hynorm, mul_one] at hbound
  let W := reflectionWalk M N
  let pVec : Fin 2 → ℂ := fun a ↦
    (qpeSingularVectorStep W 10 *ᵥ
      (fun p : Fin (2 ^ 10) × Fin 2 ↦ if p.1 = 0 then (M *ᵥ y) p.2 else 0)) (0, a)
  have hcoord : ‖(N *ᵥ y - M *ᵥ y) 1‖ = (Real.sqrt 2 : ℝ)⁻¹ := by
    simp [N, M, y, Matrix.mulVec, dotProduct]
  have hdiff_ge : (1 / 2 : ℝ) < ‖WithLp.toLp 2 (N *ᵥ y - M *ᵥ y)‖ := by
    have hle : ‖(N *ᵥ y - M *ᵥ y) 1‖ ≤ ‖WithLp.toLp 2 (N *ᵥ y - M *ᵥ y)‖ :=
      PiLp.norm_apply_le (WithLp.toLp 2 (N *ᵥ y - M *ᵥ y)) 1
    have hsqrt2 : (1 / 2 : ℝ) < (Real.sqrt 2 : ℝ)⁻¹ := by
      have hlt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      rw [one_div]; exact inv_strictAnti₀ (by positivity) hlt
    linarith [hcoord ▸ hle]
  have htri : ‖WithLp.toLp 2 (N *ᵥ y - M *ᵥ y)‖ ≤
      ‖WithLp.toLp 2 (pVec - N *ᵥ y)‖ + ‖WithLp.toLp 2 (pVec - M *ᵥ y)‖ := by
    have hsub : WithLp.toLp 2 (N *ᵥ y - M *ᵥ y) =
        WithLp.toLp 2 (pVec - M *ᵥ y) - WithLp.toLp 2 (pVec - N *ᵥ y) := by
      ext a; simp
    rw [hsub, norm_sub_rev]
    exact norm_sub_le _ _
  have hpN : ‖WithLp.toLp 2 (pVec - N *ᵥ y)‖ ≤ 1 / 4 := hbound
  have hpM : (1 / 4 : ℝ) < ‖WithLp.toLp 2 (pVec - M *ᵥ y)‖ := by linarith
  exact hpM

end Witnesses

end PaperLib.QuantumInformation
