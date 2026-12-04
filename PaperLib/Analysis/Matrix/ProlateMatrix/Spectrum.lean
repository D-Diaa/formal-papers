module

public import PaperLib.Analysis.Matrix.ProlateMatrix.Basic
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Matrix.PosDef

/-!
# Prolate Matrix Spectrum, Simplicity, Double Orthogonality, and Szegő Clustering

This module develops the spectral theory of the discrete prolate matrices $\mathbb{P}_J(\alpha)$:
sorted decreasing eigenvalues and orthonormal discrete prolate spheroidal wave functions (with
double orthogonality on $(-\pi, \pi)$ and $(-\alpha, \alpha)$), strict eigenvalue simplicity and
ordering for $0 < \alpha < \pi$ via Slepian's commuting tridiagonal matrix and rank-one Fourier
commutator structure, eigenvalue reflection symmetry about $\alpha = \pi/2$, Szegő eigenvalue
clustering and test-function limits via Parseval's identity, and concrete low-dimensional witnesses.

## Main declarations

* `PaperLib.Matrix.prolateEig`, `PaperLib.Matrix.prolateEigCentered`,
  `PaperLib.Matrix.prolateEig_antitone`, `PaperLib.Matrix.prolateEigVec`,
  `PaperLib.Matrix.prolateEig_pos`, `PaperLib.Matrix.prolateEig_lt_one`,
  `PaperLib.Matrix.sum_prolateEig`: decreasing eigenvalues
  $\sigma_{-J}(\alpha) \ge \dots \ge \sigma_J(\alpha)$, centered indexing, orthonormal eigenbasis,
  positivity/contractivity on $(0, \pi)$, and trace sum.
* `PaperLib.MeasureTheory.prolateWaveFun`,
  `PaperLib.MeasureTheory.integral_prolateWaveFun_mul_star_pi`,
  `PaperLib.MeasureTheory.integral_prolateWaveFun_mul_star_alpha`: discrete prolate spheroidal wave
  functions $\xi_m(\theta)$ and their simultaneous orthogonality on $[-\pi, \pi]$ and
  $[-\alpha, \alpha]$.
* `PaperLib.Matrix.prolateEig_strictAnti`, `PaperLib.Matrix.prolateEigCentered_strictAnti`,
  `PaperLib.Matrix.prolateEig_symm`, `PaperLib.Matrix.prolateEig_pi_div_two_add_rev`,
  `PaperLib.Matrix.prolateEig_pi_div_two_mid`: strict eigenvalue simplicity for $0 < \alpha < \pi$
  and reflection symmetry $\sigma_j(\alpha) = 1 - \sigma_{-j}(\pi - \alpha)$.
* `PaperLib.Matrix.trace_prolate_sub_sq_div_tendsto_zero`, `PaperLib.Matrix.prolateEigCount`,
  `PaperLib.Matrix.prolateEigCount_Icc_Ioo_tendsto_zero`,
  `PaperLib.Matrix.prolateEigCount_div_tendsto`,
  `PaperLib.Matrix.prolateEigCount_div_tendsto_measure`,
  `PaperLib.Matrix.sum_continuous_prolateEig_div_tendsto`: Frobenius--trace clustering,
  transition-zone sparsity, Szegő interval counting, and continuous test-function limit.
* `PaperLib.Matrix.prolateEigCount_singleton_one_eq_zero`,
  `PaperLib.Matrix.prolateEigCount_singleton_zero_eq_zero`,
  `PaperLib.Matrix.prolateEig_pi_div_two_one_zero`,
  `PaperLib.Matrix.prolateEig_pi_div_two_one_one`, `PaperLib.Matrix.prolateEig_pi_div_two_one_two`:
  endpoint sharpness checks and explicit $J = 1$, $\alpha = \pi / 2$ eigenvalues.

## References

* D. Slepian, *Prolate Spheroidal Wave Functions, Fourier Analysis, and Uncertainty--V: The
  Discrete Case*, Bell System Technical Journal 57 (1978), 1371--1430,
  doi:10.1002/j.1538-7305.1978.tb02104.x.
* D. Slepian and H. O. Pollak, *Prolate Spheroidal Wave Functions, Fourier Analysis and
  Uncertainty--I*, Bell System Technical Journal (1961), doi:10.1002/j.1538-7305.1961.tb03976.x.
* F. A. Grünbaum, *Eigenvectors of a Toeplitz Matrix: Discrete Version of the Prolate Spheroidal
  Wave Functions*, SIAM Journal on Algebraic Discrete Methods 2 (1981), 136--141,
  doi:10.1137/0602017.
-/

public section

open Complex Matrix MeasureTheory Set
open PaperLib.MeasureTheory
open scoped InnerProductSpace Interval Matrix Polynomial Topology

/-! ### Sorted prolate eigenvalues and orthonormal eigenbasis -/

namespace PaperLib.Matrix

private lemma eigenvalues₀_eq_of_charpoly_prod {n : Type*} [Fintype n] [DecidableEq n]
    {M : _root_.Matrix n n ℝ} (hM : M.IsHermitian) {μ : Fin (Fintype.card n) → ℝ}
    (hanti : Antitone μ)
    (hchar : M.charpoly = ∏ i : Fin (Fintype.card n), (Polynomial.X - Polynomial.C (μ i))) :
    hM.eigenvalues₀ = μ := by
  have hroots : M.charpoly.roots = Multiset.map μ Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod] <;>
      simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  apply List.ofFn_injective
  have hsort := hM.sort_roots_charpoly_eq_eigenvalues₀; simp only [RCLike.re_to_real] at hsort
  rw [← hsort]; simp only [hroots, Fin.univ_val_map, Multiset.map_id']
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hanti.sortedGE_ofFn

private lemma eigenvalues_apply_equivOfCardEq' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : _root_.Matrix ι ι ℝ} (hA : A.IsHermitian) (i : Fin (Fintype.card ι)) :
    hA.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) i) =
      hA.eigenvalues₀ i := by
  simp only [_root_.Matrix.IsHermitian.eigenvalues, _root_.Equiv.symm_apply_apply]

/-- Decreasing sorted eigenvalues `σ_{-J}(α) ≥ ⋯ ≥ σ_J(α)` of `PaperLib.Matrix.prolate α J`,
indexed by `i : Fin (2 * J + 1)`. -/
noncomputable def prolateEig (α : ℝ) (J : ℕ) (i : Fin (2 * J + 1)) : ℝ :=
  (isHermitian_prolate α J).eigenvalues₀ (i.cast (Fintype.card_fin (2 * J + 1)).symm)

/-- Definitional unfolding of `PaperLib.Matrix.prolateEig`. -/
theorem prolateEig_def (α : ℝ) (J : ℕ) (i : Fin (2 * J + 1)) :
    prolateEig α J i = (isHermitian_prolate α J).eigenvalues₀
      (i.cast (Fintype.card_fin (2 * J + 1)).symm) := by rfl

/-- `PaperLib.Matrix.prolateEig α J` is antitone (nonincreasing). -/
theorem prolateEig_antitone (α : ℝ) (J : ℕ) : Antitone (prolateEig α J) :=
  fun _ _ h ↦ (isHermitian_prolate α J).eigenvalues₀_antitone h

/-- Centered-index eigenvalue `prolateEigCentered α J j` for `j ∈ [-J, J]`. -/
noncomputable def prolateEigCentered (α : ℝ) (J : ℕ) (j : Set.Icc (-(J : ℤ)) J) : ℝ :=
  prolateEig α J ((Equiv.intCentered J).symm j)

/-- Definitional unfolding of `PaperLib.Matrix.prolateEigCentered`. -/
theorem prolateEigCentered_def (α : ℝ) (J : ℕ) (j : Set.Icc (-(J : ℤ)) J) :
    prolateEigCentered α J j = prolateEig α J ((Equiv.intCentered J).symm j) := by rfl

/-- Evaluation of `PaperLib.Matrix.prolateEigCentered` at `PaperLib.Equiv.intCentered J i`. -/
@[simp, grind =]
theorem prolateEigCentered_intCentered (α : ℝ) (J : ℕ) (i : Fin (2 * J + 1)) :
    prolateEigCentered α J (Equiv.intCentered J i) = prolateEig α J i := by
  rw [prolateEigCentered_def, _root_.Equiv.symm_apply_apply]

/-- `PaperLib.Matrix.prolateEigCentered α J` is antitone on `Set.Icc (-(J : ℤ)) J`. -/
theorem prolateEigCentered_antitone (α : ℝ) (J : ℕ) : Antitone (prolateEigCentered α J) := by
  intro j₁ j₂ hj; rw [prolateEigCentered_def, prolateEigCentered_def]
  apply prolateEig_antitone; rw [Fin.le_def]
  have h1 := Equiv.val_intCentered_symm J j₁; have h2 := Equiv.val_intCentered_symm J j₂
  have hle : (j₁ : ℤ) ≤ (j₂ : ℤ) := hj; omega

/-- Orthonormal eigenbasis of `PaperLib.Matrix.prolate α J` in
`EuclideanSpace ℝ (Fin (2 * J + 1))`, ordered to match `PaperLib.Matrix.prolateEig α J`. -/
noncomputable def prolateEigVec (α : ℝ) (J : ℕ) :
    OrthonormalBasis (Fin (2 * J + 1)) ℝ (EuclideanSpace ℝ (Fin (2 * J + 1))) :=
  (isHermitian_prolate α J).eigenvectorBasis.reindex
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (2 * J + 1))))).symm.trans
      (finCongr (Fintype.card_fin (2 * J + 1))))

/-- Definitional unfolding of `PaperLib.Matrix.prolateEigVec`. -/
theorem prolateEigVec_def (α : ℝ) (J : ℕ) :
    prolateEigVec α J = (isHermitian_prolate α J).eigenvectorBasis.reindex
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (2 * J + 1))))).symm.trans
        (finCongr (Fintype.card_fin (2 * J + 1)))) := by rfl

/-- Orthonormality of `PaperLib.Matrix.prolateEigVec α J` in `EuclideanSpace`. -/
theorem prolateEigVec_orthonormal (α : ℝ) (J : ℕ) : Orthonormal ℝ (prolateEigVec α J) :=
  (prolateEigVec α J).orthonormal

/-- Euclidean dot-product orthonormality of the eigenbasis vectors `prolateEigVec α J`. -/
@[simp, grind =]
theorem dotProduct_prolateEigVec (α : ℝ) (J : ℕ) (m n : Fin (2 * J + 1)) :
    ⇑(prolateEigVec α J m) ⬝ᵥ ⇑(prolateEigVec α J n) = if m = n then 1 else 0 := by
  have hinner : ⟪prolateEigVec α J m, prolateEigVec α J n⟫_ℝ =
      ⇑(prolateEigVec α J m) ⬝ᵥ ⇑(prolateEigVec α J n) := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [← hinner]; exact orthonormal_iff_ite.mp (prolateEigVec_orthonormal α J) m n

/-- Eigenvalue equation `prolate α J *ᵥ ⇑(prolateEigVec α J m) = prolateEig α J m • ...`. -/
theorem prolate_mulVec_prolateEigVec (α : ℝ) (J : ℕ) (m : Fin (2 * J + 1)) :
    prolate α J *ᵥ ⇑(prolateEigVec α J m) = prolateEig α J m • ⇑(prolateEigVec α J m) := by
  rw [prolateEigVec_def, OrthonormalBasis.reindex_apply,
    (isHermitian_prolate α J).mulVec_eigenvectorBasis]
  congr 1
  simp only [_root_.Equiv.symm_trans_apply, _root_.Equiv.symm_symm, finCongr_symm, finCongr_apply]
  rw [eigenvalues_apply_equivOfCardEq' (isHermitian_prolate α J), prolateEig_def]

/-- Rayleigh quotient representation of `prolateEig α J m`. -/
theorem prolateEig_eq_dotProduct (α : ℝ) (J : ℕ) (m : Fin (2 * J + 1)) :
    prolateEig α J m = ⇑(prolateEigVec α J m) ⬝ᵥ (prolate α J *ᵥ ⇑(prolateEigVec α J m)) := by
  rw [prolate_mulVec_prolateEigVec, dotProduct_smul, dotProduct_prolateEigVec]; simp

/-- Nonnegativity `0 ≤ prolateEig α J i` for `0 ≤ α`. -/
theorem prolateEig_nonneg {α : ℝ} (hα : 0 ≤ α) (J : ℕ) (i : Fin (2 * J + 1)) :
    0 ≤ prolateEig α J i := by
  rw [prolateEig_eq_dotProduct]
  have hstar : star ⇑(prolateEigVec α J i) = ⇑(prolateEigVec α J i) := star_trivial _
  nth_rw 1 [← hstar]
  rw [dotProduct_mulVec_prolate α J]
  exact intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _

/-- Strict positivity `0 < prolateEig α J i` for `0 < α`. -/
theorem prolateEig_pos {α : ℝ} (hα : 0 < α) (J : ℕ) (i : Fin (2 * J + 1)) :
    0 < prolateEig α J i := by
  rw [prolateEig_eq_dotProduct]
  have hne : ⇑(prolateEigVec α J i) ≠ 0 := fun h0 ↦ by
    have h1 := dotProduct_prolateEigVec α J i i; simp [h0] at h1
  have hstar : star ⇑(prolateEigVec α J i) = ⇑(prolateEigVec α J i) := star_trivial _
  simpa [hstar] using (posDef_prolate hα J).dotProduct_mulVec_pos hne

/-- Eigenvalue reflection symmetry `σ_j(α) = 1 - σ_{-j}(π - α)` for every `α : ℝ` and
`J : ℕ`. -/
theorem prolateEig_symm (α : ℝ) (J : ℕ) (i : Fin (2 * J + 1)) :
    prolateEig α J i = 1 - prolateEig (Real.pi - α) J i.rev := by
  let B := prolate (Real.pi - α) J; let hA := isHermitian_prolate α J
  let hB := isHermitian_prolate (Real.pi - α) J
  let μ : Fin (Fintype.card (Fin (2 * J + 1))) → ℝ :=
    fun k ↦ 1 - prolateEig (Real.pi - α) J (k.cast (Fintype.card_fin (2 * J + 1))).rev
  have hanti : Antitone μ := fun k₁ k₂ hk ↦
    sub_le_sub_left (prolateEig_antitone (Real.pi - α) J (Fin.rev_le_rev.mpr hk)) 1
  have hmat : prolate α J = signDiag J * (1 - B) * signDiag J := by
    rw [_root_.Matrix.mul_sub, _root_.Matrix.mul_one, _root_.Matrix.sub_mul,
      signDiag_mul_signDiag, ← prolate_add_signDiag_prolate_pi_sub α J]; simp [B]
  have hchar1 : (prolate α J).charpoly = (1 - B).charpoly := by
    rw [hmat, _root_.Matrix.charpoly_mul_comm, ← _root_.Matrix.mul_assoc, signDiag_mul_signDiag,
      _root_.Matrix.one_mul]
  have h1B : 1 - B = Unitary.conjStarAlgAut ℝ
      (_root_.Matrix (Fin (2 * J + 1)) (Fin (2 * J + 1)) ℝ) hB.eigenvectorUnitary
      (diagonal fun j ↦ 1 - hB.eigenvalues j) := by
    have hdiag : (diagonal fun j ↦ 1 - hB.eigenvalues j) =
        1 - diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    rw [hdiag, map_sub, map_one, ← hB.spectral_theorem]
  have hchar2 : (1 - B).charpoly =
      ∏ k : Fin (Fintype.card (Fin (2 * J + 1))), (Polynomial.X - Polynomial.C (μ k)) := by
    rw [h1B, Unitary.conjStarAlgAut_apply, _root_.Matrix.charpoly_mul_comm,
      ← _root_.Matrix.mul_assoc, Unitary.coe_star_mul_self hB.eigenvectorUnitary,
      _root_.Matrix.one_mul, _root_.Matrix.charpoly_diagonal]
    let e₁ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (2 * J + 1))))
    refine Fintype.prod_equiv (e₁.symm.trans Fin.revPerm) _ _ fun j ↦ ?_
    congr 2
    have hj : hB.eigenvalues j = prolateEig (Real.pi - α) J
        (((e₁.symm j).rev.cast (Fintype.card_fin (2 * J + 1))).rev) := by
      have h1 : hB.eigenvalues j = hB.eigenvalues₀ (e₁.symm j) := by
        rw [← eigenvalues_apply_equivOfCardEq' hB (e₁.symm j), _root_.Equiv.apply_symm_apply]
      rw [h1, prolateEig_def]; congr 1
      have hlt : ((e₁.symm j : Fin (Fintype.card (Fin (2 * J + 1)))) : ℕ) < 2 * J + 1 := by
        simpa [Fintype.card_fin] using (e₁.symm j).isLt
      ext; simp only [Fin.val_rev, Fin.val_cast, Fintype.card_fin]; omega
    simp [μ, hj]
  simpa [prolateEig_def, μ] using
    congrFun (eigenvalues₀_eq_of_charpoly_prod hA hanti (hchar1.trans hchar2))
      (i.cast (Fintype.card_fin (2 * J + 1)).symm)

/-- At `α = π / 2`, complementary eigenvalues sum to `1`: `σ_j(π / 2) + σ_{-j}(π / 2) = 1`. -/
theorem prolateEig_pi_div_two_add_rev (J : ℕ) (i : Fin (2 * J + 1)) :
    prolateEig (Real.pi / 2) J i + prolateEig (Real.pi / 2) J i.rev = 1 := by
  have h := prolateEig_symm (Real.pi / 2) J i
  rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h; linarith

/-- At `α = π / 2`, the middle eigenvalue equals `1 / 2`. -/
theorem prolateEig_pi_div_two_mid (J : ℕ) :
    prolateEig (Real.pi / 2) J ⟨J, by omega⟩ = 1 / 2 := by
  have hrev : (⟨J, by omega⟩ : Fin (2 * J + 1)).rev = ⟨J, by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  have h := prolateEig_pi_div_two_add_rev J ⟨J, by omega⟩
  rw [hrev] at h; linarith

/-- Upper bound `prolateEig α J i ≤ 1` for `α ≤ π`. -/
theorem prolateEig_le_one {α : ℝ} (hα : α ≤ Real.pi) (J : ℕ) (i : Fin (2 * J + 1)) :
    prolateEig α J i ≤ 1 := by
  rw [prolateEig_symm]; linarith [prolateEig_nonneg (sub_nonneg.mpr hα) J i.rev]

/-- Strict upper bound `prolateEig α J i < 1` for `α < π`. -/
theorem prolateEig_lt_one {α : ℝ} (hα : α < Real.pi) (J : ℕ) (i : Fin (2 * J + 1)) :
    prolateEig α J i < 1 := by
  rw [prolateEig_symm]; linarith [prolateEig_pos (sub_pos.mpr hα) J i.rev]

/-- At `α = 0`, every eigenvalue of `prolate 0 J` vanishes. -/
@[simp, grind =]
theorem prolateEig_zero (J : ℕ) (i : Fin (2 * J + 1)) : prolateEig 0 J i = 0 := by
  simp [prolateEig_eq_dotProduct]

/-- At `α = π`, every eigenvalue of `prolate π J` equals `1`. -/
@[simp, grind =]
theorem prolateEig_pi (J : ℕ) (i : Fin (2 * J + 1)) : prolateEig Real.pi J i = 1 := by
  rw [prolateEig_symm, sub_self, prolateEig_zero, sub_zero]

private lemma sum_eigenvalues_prolate (α : ℝ) (J : ℕ) (f : ℝ → ℝ) :
    ∑ i : Fin (2 * J + 1), f ((isHermitian_prolate α J).eigenvalues i) =
      ∑ i : Fin (2 * J + 1), f (prolateEig α J i) := by
  have hA := isHermitian_prolate α J
  have h1 := Fintype.sum_equiv
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (2 * J + 1)))))
    (fun k ↦ f (hA.eigenvalues₀ k)) (fun i ↦ f (hA.eigenvalues i))
    (fun k ↦ by rw [eigenvalues_apply_equivOfCardEq'])
  rw [← h1]
  exact Fintype.sum_equiv (finCongr (Fintype.card_fin (2 * J + 1)))
    (fun k ↦ f (hA.eigenvalues₀ k)) (fun i ↦ f (prolateEig α J i))
    fun k ↦ by rw [prolateEig_def]; rfl

/-- Sum of all eigenvalues of `PaperLib.Matrix.prolate α J` equals `(2 * J + 1) * (α / π)`. -/
theorem sum_prolateEig (α : ℝ) (J : ℕ) :
    ∑ i : Fin (2 * J + 1), prolateEig α J i = (2 * J + 1 : ℝ) * (α / Real.pi) := by
  rw [← trace_prolate α J, (isHermitian_prolate α J).trace_eq_sum_eigenvalues]
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using (sum_eigenvalues_prolate α J id).symm

/-- Trace identity `trace (prolate α J - prolate α J ^ 2) = ∑ i, σ_i * (1 - σ_i)`. -/
theorem trace_prolate_sub_sq_eq_sum_prolateEig (α : ℝ) (J : ℕ) :
    (prolate α J - prolate α J ^ 2).trace =
      ∑ i : Fin (2 * J + 1), prolateEig α J i * (1 - prolateEig α J i) := by
  have htr : (prolate α J ^ 2).trace = ∑ i : Fin (2 * J + 1), prolateEig α J i ^ 2 := by
    have hA := isHermitian_prolate α J
    have hsq : prolate α J ^ 2 = Unitary.conjStarAlgAut ℝ (_root_.Matrix (Fin (2 * J + 1))
        (Fin (2 * J + 1)) ℝ) hA.eigenvectorUnitary
        (diagonal (fun i ↦ hA.eigenvalues i ^ 2)) := by
      conv_lhs => rw [sq, hA.spectral_theorem]
      rw [← map_mul, diagonal_mul_diagonal]; congr 2; ext i; simp [sq]
    rw [hsq, Unitary.conjStarAlgAut_apply, _root_.Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self hA.eigenvectorUnitary, _root_.Matrix.one_mul,
      _root_.Matrix.trace_diagonal]
    exact sum_eigenvalues_prolate α J (· ^ 2)
  rw [_root_.Matrix.trace_sub, trace_prolate, ← sum_prolateEig α J, htr, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end PaperLib.Matrix

/-! ### Discrete prolate spheroidal wave functions and double orthogonality -/

namespace PaperLib.MeasureTheory

/-- Discrete prolate spheroidal wave function `ξ_m(θ) = ∑ j, u_m j * φ_{j - J}(θ)`. -/
noncomputable def prolateWaveFun (α : ℝ) (J : ℕ) (m : Fin (2 * J + 1)) (θ : ℝ) : ℂ :=
  ∑ j : Fin (2 * J + 1),
    (Matrix.prolateEigVec α J m j : ℂ) * circleFourierMode (Equiv.intCenteredVal J j) θ

/-- Definitional unfolding of `PaperLib.MeasureTheory.prolateWaveFun`. -/
theorem prolateWaveFun_def (α : ℝ) (J : ℕ) (m : Fin (2 * J + 1)) (θ : ℝ) :
    prolateWaveFun α J m θ = ∑ j : Fin (2 * J + 1),
      (Matrix.prolateEigVec α J m j : ℂ) * circleFourierMode (Equiv.intCenteredVal J j) θ := by
  rfl

/-- Continuity of `PaperLib.MeasureTheory.prolateWaveFun α J m` on `ℝ`. -/
@[fun_prop]
theorem continuous_prolateWaveFun (α : ℝ) (J : ℕ) (m : Fin (2 * J + 1)) :
    Continuous (prolateWaveFun α J m) := by
  have heq : prolateWaveFun α J m = fun θ ↦ ∑ j : Fin (2 * J + 1),
      (Matrix.prolateEigVec α J m j : ℂ) * circleFourierMode (Equiv.intCenteredVal J j) θ :=
    funext (prolateWaveFun_def α J m)
  rw [heq]; fun_prop

/-- Real analyticity of `PaperLib.MeasureTheory.prolateWaveFun α J m` at every `θ : ℝ`. -/
theorem analyticAt_prolateWaveFun (α : ℝ) (J : ℕ) (m : Fin (2 * J + 1)) (θ : ℝ) :
    AnalyticAt ℝ (prolateWaveFun α J m) θ := by
  have heq : prolateWaveFun α J m = fun t : ℝ ↦ ∑ j : Fin (2 * J + 1),
      (Matrix.prolateEigVec α J m j : ℝ) • circleFourierMode (Equiv.intCenteredVal J j) t := by
    ext t; simp only [prolateWaveFun_def, Complex.real_smul]
  rw [heq]
  exact Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
    (analyticAt_const (v := Matrix.prolateEigVec α J m j)).fun_smul
      (analyticAt_circleFourierMode (Equiv.intCenteredVal J j) θ)

private lemma integral_sum_circleFourierMode_mul_star (α : ℝ) (J : ℕ)
    (u v : Fin (2 * J + 1) → ℝ) :
    ∫ θ in (-α)..α,
        (∑ i : Fin (2 * J + 1), (u i : ℂ) * circleFourierMode (Equiv.intCenteredVal J i) θ) *
          star (∑ j : Fin (2 * J + 1),
            (v j : ℂ) * circleFourierMode (Equiv.intCenteredVal J j) θ) =
      ((u ⬝ᵥ (Matrix.prolate α J *ᵥ v) : ℝ) : ℂ) := by
  let φ : Fin (2 * J + 1) → ℝ → ℂ := fun i θ ↦ circleFourierMode (Equiv.intCenteredVal J i) θ
  have hprod : (fun θ : ℝ ↦ (∑ i, (u i : ℂ) * φ i θ) * star (∑ j, (v j : ℂ) * φ j θ)) =
      fun θ : ℝ ↦ ∑ i, ∑ j, ((u i * v j : ℝ) : ℂ) * (φ i θ * star (φ j θ)) := by
    ext θ; rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]; push_cast; ring
  have hint : ∀ i j, IntervalIntegrable
      (fun θ : ℝ ↦ ((u i * v j : ℝ) : ℂ) * (φ i θ * star (φ j θ))) volume (-α) α := fun i j ↦
    (by dsimp [φ]; fun_prop : Continuous _).intervalIntegrable (-α) α
  have hint_out : ∀ i, IntervalIntegrable
      (fun θ : ℝ ↦ ∑ j, ((u i * v j : ℝ) : ℂ) * (φ i θ * star (φ j θ))) volume (-α) α := fun i ↦
    (by dsimp [φ]; fun_prop : Continuous _).intervalIntegrable (-α) α
  change ∫ θ in (-α)..α, (∑ i, (u i : ℂ) * φ i θ) * star (∑ j, (v j : ℂ) * φ j θ) = _
  rw [hprod, intervalIntegral.integral_finsetSum fun i _ ↦ hint_out i]
  simp_rw [intervalIntegral.integral_finsetSum fun j _ ↦ hint _ j,
    intervalIntegral.integral_const_mul]
  have hentry : ∀ i j : Fin (2 * J + 1),
      ((u i * v j : ℝ) : ℂ) * ∫ θ in (-α)..α, φ i θ * star (φ j θ) =
        ((u i * (Matrix.prolate α J i j * v j) : ℝ) : ℂ) := fun i j ↦ by
    dsimp [φ]
    rw [← Complex.star_def,
      ← Matrix.prolateEntry_eq_integral α (Equiv.intCenteredVal J i) (Equiv.intCenteredVal J j),
      ← Matrix.prolate_apply α J i j]; push_cast; ring
  simp_rw [hentry, ← Complex.ofReal_sum]; congr 1
  simp [dotProduct, _root_.Matrix.mulVec, Finset.mul_sum]

/-- Orthogonality of discrete prolate spheroidal wave functions on `[-π, π]`. -/
theorem integral_prolateWaveFun_mul_star_pi (α : ℝ) (J : ℕ) (m n : Fin (2 * J + 1)) :
    ∫ θ in (-Real.pi)..Real.pi,
        prolateWaveFun α J m θ * star (prolateWaveFun α J n θ) =
      if m = n then 1 else 0 := by
  simp_rw [prolateWaveFun_def]
  rw [integral_sum_circleFourierMode_mul_star Real.pi J
    ⇑(Matrix.prolateEigVec α J m) ⇑(Matrix.prolateEigVec α J n),
    Matrix.prolate_pi, _root_.Matrix.one_mulVec, Matrix.dotProduct_prolateEigVec]
  split_ifs <;> simp

/-- Orthogonality of discrete prolate spheroidal wave functions on `[-α, α]` with eigenvalue
weights `prolateEig α J m`. -/
theorem integral_prolateWaveFun_mul_star_alpha (α : ℝ) (J : ℕ) (m n : Fin (2 * J + 1)) :
    ∫ θ in (-α)..α,
        prolateWaveFun α J m θ * star (prolateWaveFun α J n θ) =
      if m = n then (Matrix.prolateEig α J m : ℂ) else 0 := by
  simp_rw [prolateWaveFun_def]
  rw [integral_sum_circleFourierMode_mul_star α J
    ⇑(Matrix.prolateEigVec α J m) ⇑(Matrix.prolateEigVec α J n),
    Matrix.prolate_mulVec_prolateEigVec, dotProduct_smul,
    Matrix.dotProduct_prolateEigVec]
  split_ifs with h <;> simp [h]

end PaperLib.MeasureTheory

/-! ### Strict eigenvalue simplicity and reflection symmetry -/

namespace PaperLib.Matrix

private noncomputable def cVec (α : ℝ) (J : ℕ) : Fin (2 * J + 1) → ℝ :=
  fun i ↦ Real.cos ((Equiv.intCenteredVal J i : ℝ) * α)

private noncomputable def sVec (α : ℝ) (J : ℕ) : Fin (2 * J + 1) → ℝ :=
  fun i ↦ Real.sin ((Equiv.intCenteredVal J i : ℝ) * α)

private def centeredMulVec (J : ℕ) (v : Fin (2 * J + 1) → ℝ) : Fin (2 * J + 1) → ℝ :=
  fun i ↦ (Equiv.intCenteredVal J i : ℝ) * v i

private lemma dotProduct_centeredMulVec_commutator (α : ℝ) (J : ℕ)
    (u v : Fin (2 * J + 1) → ℝ) :
    u ⬝ᵥ (centeredMulVec J (prolate α J *ᵥ v) - prolate α J *ᵥ centeredMulVec J v) =
      Real.pi⁻¹ * ((u ⬝ᵥ sVec α J) * (cVec α J ⬝ᵥ v) -
        (u ⬝ᵥ cVec α J) * (sVec α J ⬝ᵥ v)) := by
  have hentry : ∀ i j : Fin (2 * J + 1),
      ((Equiv.intCenteredVal J i : ℝ) - Equiv.intCenteredVal J j) * prolate α J i j =
        Real.pi⁻¹ * (sVec α J i * cVec α J j - cVec α J i * sVec α J j) := fun i j ↦ by
    rw [prolate_apply, prolateEntry_eq_ite]
    by_cases h : Equiv.intCenteredVal J i = Equiv.intCenteredVal J j
    · simp [h, sVec, cVec, mul_comm]
    · have hne : ((Equiv.intCenteredVal J i : ℝ) - Equiv.intCenteredVal J j) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr h
      rw [ite_eq_right_iff.mpr (fun he ↦ (h he).elim)]
      have hsin : Real.sin (((Equiv.intCenteredVal J i - Equiv.intCenteredVal J j : ℤ) : ℝ) * α) =
          sVec α J i * cVec α J j - cVec α J i * sVec α J j := by
        rw [show ((Equiv.intCenteredVal J i - Equiv.intCenteredVal J j : ℤ) : ℝ) * α =
            (Equiv.intCenteredVal J i : ℝ) * α - (Equiv.intCenteredVal J j : ℝ) * α by
          push_cast; ring, Real.sin_sub]; rfl
      rw [hsin, Int.cast_sub]; field_simp [Real.pi_ne_zero, hne]
  have hlhs : u ⬝ᵥ (centeredMulVec J (prolate α J *ᵥ v) - prolate α J *ᵥ centeredMulVec J v) =
      ∑ i, ∑ j, u i * (((Equiv.intCenteredVal J i : ℝ) - Equiv.intCenteredVal J j) *
        prolate α J i j) * v j := by
    simp only [dotProduct, Pi.sub_apply, centeredMulVec, _root_.Matrix.mulVec, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hlhs]
  simp_rw [hentry]
  have h1 : (u ⬝ᵥ sVec α J) * (cVec α J ⬝ᵥ v) =
      ∑ i, ∑ j, (u i * sVec α J i) * (cVec α J j * v j) := Finset.sum_mul_sum _ _ _ _
  have h2 : (u ⬝ᵥ cVec α J) * (sVec α J ⬝ᵥ v) =
      ∑ i, ∑ j, (u i * cVec α J i) * (sVec α J j * v j) := Finset.sum_mul_sum _ _ _ _
  rw [h1, h2, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

private def shiftUpVec (J : ℕ) (v : Fin (2 * J + 1) → ℝ) : Fin (2 * J + 1) → ℝ :=
  fun i ↦ if h : 0 < (i : ℕ) then v ⟨i.1 - 1, by omega⟩ else 0

private lemma shiftUpVec_zero (J : ℕ) (v : Fin (2 * J + 1) → ℝ) : shiftUpVec J v 0 = 0 := by
  simp [shiftUpVec]

private lemma shiftUpVec_succ (J : ℕ) (v : Fin (2 * J + 1) → ℝ) (i : Fin (2 * J)) :
    shiftUpVec J v i.succ = v i.castSucc := by
  simp only [shiftUpVec, Fin.val_succ, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]; rfl

private lemma intCenteredVal_succ (J : ℕ) (i : Fin (2 * J)) :
    Equiv.intCenteredVal J i.succ = Equiv.intCenteredVal J i.castSucc + 1 := by
  rw [Equiv.intCenteredVal_def, Equiv.intCenteredVal_def, Fin.val_succ, Fin.val_castSucc]; omega

private lemma trig_dot_shiftUpVec (α : ℝ) (J : ℕ) {v : Fin (2 * J + 1) → ℝ}
    (hlast : v ⟨2 * J, by omega⟩ = 0) :
    (cVec α J ⬝ᵥ shiftUpVec J v =
      Real.cos α * (cVec α J ⬝ᵥ v) - Real.sin α * (sVec α J ⬝ᵥ v)) ∧
    (sVec α J ⬝ᵥ shiftUpVec J v =
      Real.sin α * (cVec α J ⬝ᵥ v) + Real.cos α * (sVec α J ⬝ᵥ v)) := by
  have hcast : ∀ w : Fin (2 * J + 1) → ℝ,
      ∑ i : Fin (2 * J + 1), w i * v i = ∑ i : Fin (2 * J), w i.castSucc * v i.castSucc :=
    fun w ↦ by rw [Fin.sum_univ_castSucc, show Fin.last (2 * J) =
      (⟨2 * J, by omega⟩ : Fin (2 * J + 1)) from rfl, hlast, mul_zero, add_zero]
  simp only [dotProduct]
  constructor
  · rw [Fin.sum_univ_succ, shiftUpVec_zero, mul_zero, zero_add, hcast, hcast,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [shiftUpVec_succ]; simp only [cVec, sVec, intCenteredVal_succ]
    rw [show ((Equiv.intCenteredVal J i.castSucc + 1 : ℤ) : ℝ) * α =
        (Equiv.intCenteredVal J i.castSucc : ℝ) * α + α by push_cast; ring, Real.cos_add]; ring
  · rw [Fin.sum_univ_succ, shiftUpVec_zero, mul_zero, zero_add, hcast, hcast,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [shiftUpVec_succ]; simp only [cVec, sVec, intCenteredVal_succ]
    rw [show ((Equiv.intCenteredVal J i.castSucc + 1 : ℤ) : ℝ) * α =
        (Equiv.intCenteredVal J i.castSucc : ℝ) * α + α by push_cast; ring, Real.sin_add]; ring

private lemma prolate_mulVec_shiftUpVec (α σ : ℝ) (J : ℕ) {u v : Fin (2 * J + 1) → ℝ}
    (hu : prolate α J *ᵥ u = σ • u) (hlast : u ⟨2 * J, by omega⟩ = 0)
    (hv : prolate α J *ᵥ v = σ • v) (hv0 : v 0 ≠ 0) :
    prolate α J *ᵥ shiftUpVec J u = σ • shiftUpVec J u := by
  have hsucc : ∀ i : Fin (2 * J),
      (prolate α J *ᵥ shiftUpVec J u) i.succ = σ * shiftUpVec J u i.succ := fun i ↦ by
    simp only [_root_.Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_succ, shiftUpVec_zero, mul_zero, zero_add, shiftUpVec_succ]
    have hrow := congrFun hu i.castSucc
    simp only [_root_.Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
    rw [Fin.sum_univ_castSucc, show Fin.last (2 * J) = (⟨2 * J, by omega⟩ : Fin (2 * J + 1))
      from rfl, hlast, mul_zero, add_zero] at hrow
    rw [← hrow]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [shiftUpVec_succ, prolate_apply, prolate_apply, intCenteredVal_succ, intCenteredVal_succ,
      prolateEntry_shift]
  set c : ℝ := (prolate α J *ᵥ shiftUpVec J u) 0 - σ * shiftUpVec J u 0
  have hdiff : prolate α J *ᵥ shiftUpVec J u - σ • shiftUpVec J u = c • Pi.single 0 1 := by
    ext i; refine Fin.cases (by simp [c]) (fun r ↦ by simp [hsucc r]) i
  have hdot : (prolate α J *ᵥ shiftUpVec J u - σ • shiftUpVec J u) ⬝ᵥ v = 0 := by
    have hT : (prolate α J)ᵀ = prolate α J := (isHermitian_prolate α J).eq
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_comm (prolate α J *ᵥ shiftUpVec J u) v, dotProduct_mulVec, ← mulVec_transpose,
      hT, hv, smul_dotProduct, smul_eq_mul, dotProduct_comm v, sub_self]
  rw [hdiff, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul] at hdot
  rw [(mul_eq_zero.mp hdot).resolve_right hv0, zero_smul] at hdiff; exact sub_eq_zero.mp hdiff

private lemma single_not_mem_prolate_eigenspace {α σ : ℝ} {J : ℕ} (hJ : 1 ≤ J)
    (hα₀ : 0 < α) (hαπ : α < Real.pi) (i₀ : Fin (2 * J + 1)) :
    prolate α J *ᵥ Pi.single i₀ 1 ≠ σ • Pi.single i₀ 1 := by
  intro heq
  have hadj : ∃ k₀ : Fin (2 * J + 1), k₀ ≠ i₀ ∧
      (Equiv.intCenteredVal J k₀ - Equiv.intCenteredVal J i₀ = 1 ∨
        Equiv.intCenteredVal J k₀ - Equiv.intCenteredVal J i₀ = -1) := by
    by_cases hlt : (i₀ : ℕ) < 2 * J
    · refine ⟨⟨i₀.1 + 1, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h, Or.inl ?_⟩
      rw [Equiv.intCenteredVal_sub_intCenteredVal]; dsimp; omega
    · refine ⟨⟨i₀.1 - 1, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h; omega, Or.inr ?_⟩
      rw [Equiv.intCenteredVal_sub_intCenteredVal]; dsimp; omega
  obtain ⟨k₀, hne, hdiff⟩ := hadj; have hrow := congrFun heq k₀
  simp only [mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_eq_of_ne hne, mul_zero] at hrow
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα₀ hαπ
  rw [prolate_apply, prolateEntry_eq_ite, ite_eq_right_iff.mpr
    (fun h ↦ (hne (Equiv.intCenteredVal_injective J h)).elim)] at hrow
  rcases hdiff with h1 | h1
  · rw [h1] at hrow; simp only [Int.cast_one, one_mul, mul_one] at hrow
    exact (div_pos hsin_pos Real.pi_pos).ne' hrow
  · rw [h1] at hrow; simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, mul_neg, mul_one,
      Real.sin_neg, div_neg, neg_div, neg_eq_zero] at hrow
    exact (div_pos hsin_pos Real.pi_pos).ne' hrow

private lemma not_centeredMul_invariant {α σ : ℝ} {J : ℕ} (hJ : 1 ≤ J)
    (hα₀ : 0 < α) (hαπ : α < Real.pi) {K : Submodule ℝ (Fin (2 * J + 1) → ℝ)}
    (hK : K = Module.End.eigenspace (prolate α J).mulVecLin σ) (hKne : K ≠ ⊥) :
    ¬ ∀ x ∈ K, centeredMulVec J x ∈ K := by
  intro hM
  obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx0
  let s : Finset (Fin (2 * J + 1)) := Finset.univ.erase i₀
  have hprod : ∀ (t : Finset (Fin (2 * J + 1))) (y : Fin (2 * J + 1) → ℝ), y ∈ K →
      (fun i ↦ (∏ j ∈ t,
        ((Equiv.intCenteredVal J i : ℝ) - Equiv.intCenteredVal J j)) * y i) ∈ K := by
    classical
    intro t; induction t using Finset.induction_on with
    | empty => intro y hy; simpa using hy
    | insert a t ha ih =>
      intro y hy
      have hstep : (fun i ↦
          ((Equiv.intCenteredVal J i : ℝ) - Equiv.intCenteredVal J a) * y i) ∈ K := by
        rw [show (fun i ↦ ((Equiv.intCenteredVal J i : ℝ) - Equiv.intCenteredVal J a) * y i) =
            centeredMulVec J y - (Equiv.intCenteredVal J a : ℝ) • y by
          ext i; simp [centeredMulVec]; ring]
        exact K.sub_mem (hM _ hy) (K.smul_mem _ hy)
      convert ih _ hstep using 1; ext i; rw [Finset.prod_insert ha]; ring
  have hprod_mem := hprod s x hxK
  let c : ℝ := (∏ j ∈ s, ((Equiv.intCenteredVal J i₀ : ℝ) - Equiv.intCenteredVal J j)) * x i₀
  have hc0 : c ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr
    (Int.cast_injective.ne
      ((Equiv.intCenteredVal_injective J).ne (Finset.ne_of_mem_erase hj).symm))) hi₀
  have hsingle : (fun i ↦ (∏ j ∈ s, ((Equiv.intCenteredVal J i : ℝ) -
      Equiv.intCenteredVal J j)) * x i) = c • Pi.single i₀ 1 := by
    ext i; by_cases hi : i = i₀
    · subst hi; simp [c]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) (by simp), zero_mul,
        Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero]
  rw [hsingle] at hprod_mem
  have h1 : Pi.single i₀ (1 : ℝ) ∈ K := by
    simpa only [inv_smul_smul₀ hc0] using K.smul_mem c⁻¹ hprod_mem
  rw [hK, Module.End.mem_eigenspace_iff] at h1
  exact single_not_mem_prolate_eigenspace hJ hα₀ hαπ i₀ h1

private lemma exists_slepian_eigenvector_in {α : ℝ} {J : ℕ} {S : Submodule ℝ (Fin (2 * J + 1) → ℝ)}
    (hS_inv : ∀ x ∈ S, slepianTridiag α J *ᵥ x ∈ S) (hS_pos : 0 < Module.finrank ℝ S) :
    ∃ v ∈ S, v ≠ 0 ∧ ∃ μ : ℝ, slepianTridiag α J *ᵥ v = μ • v := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin (2 * J + 1) → ℝ)).symm
  let S' : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * J + 1))) := S.map e.toLinearMap
  have hS'_inv : ∀ x ∈ S', (slepianTridiag α J).toEuclideanLin x ∈ S' := by
    rintro x ⟨y, hy, rfl⟩; refine ⟨slepianTridiag α J *ᵥ y, hS_inv y hy, ?_⟩
    apply PiLp.ext; intro i; simp [e, _root_.Matrix.toLpLin_apply]
  have hS'_pos : 0 < Module.finrank ℝ S' :=
    (Submodule.equivMapOfInjective e.toLinearMap e.injective S).finrank_eq ▸ hS_pos
  have hRSym :=
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_slepianTridiag α J)).restrict_invariant hS'_inv
  let b := hRSym.eigenvectorBasis (rfl : Module.finrank ℝ S' = Module.finrank ℝ S')
  let k : Fin (Module.finrank ℝ S') := ⟨0, hS'_pos⟩
  obtain ⟨v, hvS, hv_eq⟩ := (b k).2
  have hv0 : v ≠ 0 := fun h0 ↦
    b.orthonormal.ne_zero k (Subtype.ext (by rw [← hv_eq, h0, map_zero]; rfl))
  refine ⟨v, hvS, hv0, hRSym.eigenvalues rfl k, ?_⟩
  have heig := congr_arg (fun w : S' ↦ (w : EuclideanSpace ℝ (Fin (2 * J + 1))).ofLp)
    (hRSym.apply_eigenvectorBasis rfl k)
  change ((slepianTridiag α J).toEuclideanLin (b k : EuclideanSpace ℝ (Fin (2 * J + 1)))).ofLp =
    (hRSym.eigenvalues rfl k • (b k : EuclideanSpace ℝ (Fin (2 * J + 1)))).ofLp at heig
  rw [← hv_eq] at heig; ext i
  simpa [e, _root_.Matrix.toLpLin_apply] using congrFun heig i

private def revLin (J : ℕ) : (Fin (2 * J + 1) → ℝ) →ₗ[ℝ] (Fin (2 * J + 1) → ℝ) where
  toFun x i := x i.rev; map_add' _ _ := rfl; map_smul' _ _ := rfl

private def dotLin {J : ℕ} (w : Fin (2 * J + 1) → ℝ) : (Fin (2 * J + 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun x := w ⬝ᵥ x; map_add' _ _ := dotProduct_add _ _ _; map_smul' _ _ := dotProduct_smul _ _ _

private lemma prolate_mulVec_rev (α : ℝ) (J : ℕ) (x : Fin (2 * J + 1) → ℝ) :
    prolate α J *ᵥ revLin J x = revLin J (prolate α J *ᵥ x) := by
  ext i; simp only [_root_.Matrix.mulVec, dotProduct, revLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← _root_.Equiv.sum_comp Fin.revPerm fun j ↦ prolate α J i j * x j.rev]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev, prolate_apply]
  rw [← prolateEntry_neg α (Equiv.intCenteredVal J i) (Equiv.intCenteredVal J j.rev),
    Equiv.intCenteredVal_rev, Equiv.intCenteredVal_rev, neg_neg]

private lemma slepianTridiag_mulVec_rev_comm (α : ℝ) (J : ℕ) (x : Fin (2 * J + 1) → ℝ) :
    slepianTridiag α J *ᵥ revLin J x = revLin J (slepianTridiag α J *ᵥ x) := by
  ext i; simp only [_root_.Matrix.mulVec, dotProduct, revLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← _root_.Equiv.sum_comp Fin.revPerm fun j ↦ slepianTridiag α J i j * x j.rev]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  rw [← Fin.rev_rev i, slepianTridiag_rev_rev, Fin.rev_rev]

private lemma finrank_sub_one_le_finrank_inf_ker {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (S : Submodule ℝ E) (f : E →ₗ[ℝ] ℝ) :
    Module.finrank ℝ S - 1 ≤ Module.finrank ℝ ↥(S ⊓ LinearMap.ker f) := by
  let ψ : S →ₗ[ℝ] ℝ := f.comp S.subtype
  have hker : LinearMap.ker ψ = Submodule.comap S.subtype (S ⊓ LinearMap.ker f) := by
    ext x; simp [ψ, LinearMap.mem_ker]
  have hfk : Module.finrank ℝ (LinearMap.ker ψ) = Module.finrank ℝ ↥(S ⊓ LinearMap.ker f) := by
    rw [hker, (Submodule.finrank_map_subtype_eq S _).symm,
      Submodule.map_comap_eq_self (by simp [Submodule.range_subtype])]
  have hrn := ψ.finrank_range_add_finrank_ker
  have hrg : Module.finrank ℝ (LinearMap.range ψ) ≤ 1 := by
    simpa [Module.finrank_self] using (Submodule.finrank_le (LinearMap.range ψ))
  omega

private lemma strictAnti_parity_contra {α σ : ℝ} {J : ℕ}
    {K A B KPhi KLast : Submodule ℝ (Fin (2 * J + 1) → ℝ)}
    (hK : K = Module.End.eigenspace (prolate α J).mulVecLin σ)
    (hK_dim : 2 ≤ Module.finrank ℝ K)
    (hAB_split : Module.finrank ℝ A + Module.finrank ℝ B = Module.finrank ℝ K)
    (hA_K : A ≤ K) (hB_K : B ≤ K) (hT_A : ∀ x ∈ A, slepianTridiag α J *ᵥ x ∈ A)
    (hKPhi_fin : Module.finrank ℝ KPhi ≤ Module.finrank ℝ K - 1)
    (hKLast_fin : Module.finrank ℝ K - 1 ≤ Module.finrank ℝ KLast)
    (hKLast_mem : ∀ x, x ∈ KLast ↔ x ∈ K ∧ x ⟨2 * J, by omega⟩ = 0)
    (fA fB : (Fin (2 * J + 1) → ℝ) →ₗ[ℝ] ℝ)
    (hKPhi_mem : ∀ x, x ∈ KPhi ↔ x ∈ K ∧ fA x = 0 ∧ fB x = 0)
    (hfA_B : ∀ x ∈ B, fA x = 0)
    (hAB_decomp : ∀ x ∈ K, ∃ a ∈ A, ∃ b ∈ B, a + b = x)
    (hM_inj : ∀ x ∈ K, centeredMulVec J x = 0 → x = 0)
    (hM_swap : ∀ x ∈ B ⊓ KPhi, centeredMulVec J x ∈ A)
    (hA_sub : A ≤ KPhi)
    (hshift_contra : ∀ u : Fin (2 * J + 1) → ℝ, u ⟨2 * J, by omega⟩ = 0 →
      fA u = 0 → fA (shiftUpVec J u) = 0 → fB u = 0) : False := by
  have hB_ker : B ⊓ KPhi = B ⊓ LinearMap.ker fB := by
    ext x; exact ⟨fun hx ↦ ⟨hx.1, LinearMap.mem_ker.mpr ((hKPhi_mem x).mp hx.2).2.2⟩,
      fun hx ↦ ⟨hx.1, (hKPhi_mem x).mpr ⟨hB_K hx.1, hfA_B x hx.1, LinearMap.mem_ker.mp hx.2⟩⟩⟩
  have hB_fin : Module.finrank ℝ B - 1 ≤ Module.finrank ℝ ↥(B ⊓ KPhi) := by
    rw [hB_ker]; exact finrank_sub_one_le_finrank_inf_ker B fB
  let centeredMulLin : (Fin (2 * J + 1) → ℝ) →ₗ[ℝ] (Fin (2 * J + 1) → ℝ) :=
    { toFun := centeredMulVec J
      map_add' := fun _ _ ↦ by ext i; simp [centeredMulVec]; ring
      map_smul' := fun _ _ ↦ by ext i; simp [centeredMulVec]; ring }
  have hB_le_A : Module.finrank ℝ ↥(B ⊓ KPhi) ≤ Module.finrank ℝ A := by
    have hinj : Function.Injective (centeredMulLin.domRestrict (B ⊓ KPhi)) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]; rintro ⟨x, hx⟩ h0
      exact Subtype.ext
        (hM_inj x (hB_K hx.1) (by simpa [centeredMulLin] using LinearMap.mem_ker.mp h0))
    have hmap_le : Submodule.map centeredMulLin (B ⊓ KPhi) ≤ A := by
      rintro y ⟨x, hx, rfl⟩; exact hM_swap x hx
    have hrg_eq : LinearMap.range (centeredMulLin.domRestrict (B ⊓ KPhi)) =
        Submodule.map centeredMulLin (B ⊓ KPhi) := by ext y; simp [Submodule.mem_map]
    calc Module.finrank ℝ ↥(B ⊓ KPhi)
        = Module.finrank ℝ (LinearMap.range (centeredMulLin.domRestrict (B ⊓ KPhi))) :=
            (LinearMap.finrank_range_of_inj hinj).symm
      _ = Module.finrank ℝ ↥(Submodule.map centeredMulLin (B ⊓ KPhi)) := by rw [hrg_eq]
      _ ≤ Module.finrank ℝ A := Submodule.finrank_mono hmap_le
  obtain ⟨v, hvA, hv_ne, μ, hv_eig⟩ := exists_slepian_eigenvector_in hT_A (by omega)
  obtain ⟨hv_head, hv_last⟩ := slepianTridiag_eigenvector_endpoints_ne_zero hv_eig hv_ne
  have hnot_sub : ¬ KLast ≤ KPhi := fun hle ↦ by
    have hv_not : v ∉ KLast := fun h ↦ hv_last ((hKLast_mem v).mp h).2
    have hlt : KLast < KLast ⊔ Submodule.span ℝ {v} :=
      left_lt_sup.mpr fun h ↦ hv_not (h (Submodule.subset_span rfl))
    have hfin : Module.finrank ℝ KLast < Module.finrank ℝ KPhi :=
      (Submodule.finrank_strictMono hlt).trans_le (Submodule.finrank_mono
        (sup_le hle (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hA_sub hvA)))))
    omega
  obtain ⟨u, huL, huN⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_sub
  obtain ⟨huK, hu_last⟩ := (hKLast_mem u).mp huL
  have hfA_all : ∀ x ∈ K, fA x = 0 := fun x hxK ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := hAB_decomp x hxK
    rw [map_add, ((hKPhi_mem a).mp (hA_sub ha)).2.1, hfA_B b hb, add_zero]
  have hfAu : fA u = 0 := hfA_all u huK
  have hfBu_ne : fB u ≠ 0 := fun hfBu ↦ huN ((hKPhi_mem u).mpr ⟨huK, hfAu, hfBu⟩)
  have hZuK : shiftUpVec J u ∈ K := by
    rw [hK, Module.End.mem_eigenspace_iff]
    exact prolate_mulVec_shiftUpVec α σ J ((hK ▸ Module.End.mem_eigenspace_iff).mp huK) hu_last
      ((hK ▸ Module.End.mem_eigenspace_iff).mp (hA_K hvA)) hv_head
  exact hfBu_ne (hshift_contra u hu_last hfAu (hfA_all _ hZuK))

/-- For `0 < α < π`, all `2 * J + 1` eigenvalues of `PaperLib.Matrix.prolate α J` are strictly
simple and strictly decreasing: `1 > σ_{-J}(α) > σ_{-J+1}(α) > ⋯ > σ_J(α) > 0`. -/
theorem prolateEig_strictAnti {α : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi) (J : ℕ) :
    StrictAnti (prolateEig α J) := by
  cases J with
  | zero => intro a b hab; exact absurd hab (by omega)
  | succ J' =>
    set J := J' + 1; have hJ : 1 ≤ J := Nat.succ_le_succ (Nat.zero_le J')
    by_contra hnot
    have hex : ∃ i₀ j₀ : Fin (2 * J + 1), i₀ < j₀ ∧ prolateEig α J i₀ = prolateEig α J j₀ := by
      by_contra hnone; push Not at hnone
      exact hnot fun a b hab ↦ lt_of_le_of_ne (prolateEig_antitone α J hab.le)
        (Ne.symm (hnone a b hab))
    obtain ⟨i₀, j₀, hij, heig_eq⟩ := hex
    set σ : ℝ := prolateEig α J i₀
    let K : Submodule ℝ (Fin (2 * J + 1) → ℝ) := Module.End.eigenspace (prolate α J).mulVecLin σ
    have hu₁ : ⇑(prolateEigVec α J i₀) ∈ K :=
      Module.End.mem_eigenspace_iff.mpr (prolate_mulVec_prolateEigVec α J i₀)
    have hu₂ : ⇑(prolateEigVec α J j₀) ∈ K :=
      Module.End.mem_eigenspace_iff.mpr (heig_eq ▸ prolate_mulVec_prolateEigVec α J j₀)
    have hK_dim : 2 ≤ Module.finrank ℝ K := by
      let f : Fin 2 → K := fun k ↦ if k = 0 then ⟨⇑(prolateEigVec α J i₀), hu₁⟩
        else ⟨⇑(prolateEigVec α J j₀), hu₂⟩
      have hli : LinearIndependent ℝ f := Fintype.linearIndependent_iff.mpr fun g hg k ↦ by
        have hg' : g 0 • ⇑(prolateEigVec α J i₀) + g 1 • ⇑(prolateEigVec α J j₀) = 0 := by
          simpa [f, Fin.sum_univ_two] using congr_arg Subtype.val hg
        have hdot0 := congr_arg (· ⬝ᵥ ⇑(prolateEigVec α J i₀)) hg'
        have hdot1 := congr_arg (· ⬝ᵥ ⇑(prolateEigVec α J j₀)) hg'
        simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_prolateEigVec,
          ↓reduceIte, hij.ne', hij.ne, zero_dotProduct] at hdot0 hdot1
        have hg0 : g 0 = 0 := by linarith
        have hg1 : g 1 = 0 := by linarith
        fin_cases k <;> assumption
      simpa using hli.fintype_card_le_finrank
    have hKne : K ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hK_dim; omega
    have hT_K : ∀ x ∈ K, slepianTridiag α J *ᵥ x ∈ K := fun x hx ↦ by
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      change prolate α J *ᵥ (slepianTridiag α J *ᵥ x) = σ • (slepianTridiag α J *ᵥ x)
      rw [mulVec_mulVec, ← slepianTridiag_mul_prolate, ← mulVec_mulVec,
        show prolate α J *ᵥ x = σ • x from hx, mulVec_smul]
    have hrev_K : ∀ x ∈ K, revLin J x ∈ K := fun x hx ↦ by
      rw [Module.End.mem_eigenspace_iff] at hx ⊢; change prolate α J *ᵥ revLin J x = σ • revLin J x
      rw [prolate_mulVec_rev, show prolate α J *ᵥ x = σ • x from hx, map_smul]
    let KPlus : Submodule ℝ (Fin (2 * J + 1) → ℝ) := K ⊓ LinearMap.ker (revLin J - LinearMap.id)
    let KMinus : Submodule ℝ (Fin (2 * J + 1) → ℝ) := K ⊓ LinearMap.ker (revLin J + LinearMap.id)
    have hKPlus_mem : ∀ x, x ∈ KPlus ↔ x ∈ K ∧ revLin J x = x := fun x ↦ by
      simp [KPlus, LinearMap.mem_ker, sub_eq_zero]
    have hKMinus_mem : ∀ x, x ∈ KMinus ↔ x ∈ K ∧ revLin J x = -x := fun x ↦ by
      simp [KMinus, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]
    have hdecomp : ∀ x ∈ K, ∃ a ∈ KPlus, ∃ b ∈ KMinus, a + b = x := fun x hx ↦
      ⟨(1 / 2 : ℝ) • (x + revLin J x), (hKPlus_mem _).mpr
        ⟨K.smul_mem _ (K.add_mem hx (hrev_K x hx)), by ext i; simp [revLin]; ring⟩,
       (1 / 2 : ℝ) • (x - revLin J x), (hKMinus_mem _).mpr
        ⟨K.smul_mem _ (K.sub_mem hx (hrev_K x hx)), by ext i; simp [revLin]; ring⟩,
       by ext i; simp; ring⟩
    have hK_split : Module.finrank ℝ KPlus + Module.finrank ℝ KMinus = Module.finrank ℝ K := by
      have hsup : KPlus ⊔ KMinus = K := le_antisymm (sup_le inf_le_left inf_le_left) fun x hx ↦ by
        obtain ⟨a, ha, b, hb, rfl⟩ := hdecomp x hx; exact Submodule.add_mem_sup ha hb
      have hinf : KPlus ⊓ KMinus = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
        obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := (hKPlus_mem x).mp hx.1, (hKMinus_mem x).mp hx.2
        ext i; have hi := congrFun (h1.symm.trans h2) i
        simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith
      have hfin := Submodule.finrank_sup_add_finrank_inf_eq KPlus KMinus
      rw [hsup, hinf, finrank_bot, add_zero] at hfin; exact hfin.symm
    have hT_Plus : ∀ x ∈ KPlus, slepianTridiag α J *ᵥ x ∈ KPlus := fun x hx ↦ by
      obtain ⟨hxK, hxrev⟩ := (hKPlus_mem x).mp hx
      refine (hKPlus_mem _).mpr ⟨hT_K x hxK, ?_⟩; rw [← slepianTridiag_mulVec_rev_comm, hxrev]
    have hT_Minus : ∀ x ∈ KMinus, slepianTridiag α J *ᵥ x ∈ KMinus := fun x hx ↦ by
      obtain ⟨hxK, hxrev⟩ := (hKMinus_mem x).mp hx; refine (hKMinus_mem _).mpr ⟨hT_K x hxK, ?_⟩
      rw [← slepianTridiag_mulVec_rev_comm, hxrev, mulVec_neg]
    let cDot := dotLin (cVec α J); let sDot := dotLin (sVec α J)
    let lastDot := dotLin (Pi.single (⟨2 * J, by omega⟩ : Fin (2 * J + 1)) 1)
    let KPhi : Submodule ℝ (Fin (2 * J + 1) → ℝ) := K ⊓ LinearMap.ker cDot ⊓ LinearMap.ker sDot
    let KLast : Submodule ℝ (Fin (2 * J + 1) → ℝ) := K ⊓ LinearMap.ker lastDot
    have hKPhi_mem : ∀ x, x ∈ KPhi ↔ x ∈ K ∧ cDot x = 0 ∧ sDot x = 0 := fun x ↦ by
      simp [KPhi, LinearMap.mem_ker, and_assoc]
    have hKPhi_mem' : ∀ x, x ∈ KPhi ↔ x ∈ K ∧ sDot x = 0 ∧ cDot x = 0 := fun x ↦ by
      rw [hKPhi_mem, and_comm (a := cDot x = 0)]
    have hKLast_mem : ∀ x, x ∈ KLast ↔ x ∈ K ∧ x ⟨2 * J, by omega⟩ = 0 := fun x ↦ by
      simp [KLast, LinearMap.mem_ker, lastDot, dotLin]
    have hrank1 : ∀ u v : Fin (2 * J + 1) → ℝ, u ∈ K → v ∈ K →
        cDot u * sDot v = sDot u * cDot v := fun u v hu hv ↦ by
      have hcomm := dotProduct_centeredMulVec_commutator α J u v
      have hu' : prolate α J *ᵥ u = σ • u := Module.End.mem_eigenspace_iff.mp hu
      have hv' : prolate α J *ᵥ v = σ • v := Module.End.mem_eigenspace_iff.mp hv
      have hlhs : u ⬝ᵥ
          (centeredMulVec J (prolate α J *ᵥ v) - prolate α J *ᵥ centeredMulVec J v) = 0 := by
        have hT : (prolate α J)ᵀ = prolate α J := (isHermitian_prolate α J).eq
        rw [hv', dotProduct_sub, show centeredMulVec J (σ • v) = σ • centeredMulVec J v by
          ext i; simp [centeredMulVec]; ring, dotProduct_smul, smul_eq_mul, dotProduct_mulVec,
          ← mulVec_transpose, hT, hu', smul_dotProduct, smul_eq_mul, sub_self]
      rw [hlhs] at hcomm
      have h0 := (mul_eq_zero.mp hcomm.symm).resolve_left (inv_ne_zero Real.pi_ne_zero)
      simp only [cDot, sDot, dotLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dotProduct_comm u (sVec α J), dotProduct_comm u (cVec α J)] at h0; linarith
    have hM_KPhi : ∀ x ∈ KPhi, centeredMulVec J x ∈ K := fun x hx ↦ by
      obtain ⟨hxK, hcx, hsx⟩ := (hKPhi_mem x).mp hx; rw [Module.End.mem_eigenspace_iff]
      have hx' : prolate α J *ᵥ x = σ • x := Module.End.mem_eigenspace_iff.mp hxK
      ext i; have hcomm := dotProduct_centeredMulVec_commutator α J (Pi.single i 1) x
      have hcx' : cVec α J ⬝ᵥ x = 0 := hcx; have hsx' : sVec α J ⬝ᵥ x = 0 := hsx
      rw [hcx', hsx', mul_zero, mul_zero, sub_self, mul_zero, single_dotProduct, one_mul,
        Pi.sub_apply, hx', show centeredMulVec J (σ • x) i = σ * centeredMulVec J x i by
          simp [centeredMulVec]; ring] at hcomm
      change (prolate α J *ᵥ centeredMulVec J x) i = σ * centeredMulVec J x i; linarith
    have hM_inj : ∀ x ∈ K, centeredMulVec J x = 0 → x = 0 := fun x hxK hMx ↦ by
      have hzero_ne : ∀ i : Fin (2 * J + 1), i ≠ ⟨J, by omega⟩ → x i = 0 := fun i hi ↦ by
        have hne : (Equiv.intCenteredVal J i : ℝ) ≠ 0 := by
          rw [Equiv.intCenteredVal_def]; have hfin : (i : ℕ) ≠ J := fun h ↦ hi (Fin.ext h)
          exact_mod_cast (by omega : (i : ℤ) - J ≠ 0)
        exact (mul_eq_zero.mp (congrFun hMx i)).resolve_left hne
      by_cases hJ0 : x ⟨J, by omega⟩ = 0
      · ext i; by_cases hi : i = ⟨J, by omega⟩ <;> [exact hi ▸ hJ0; exact hzero_ne i hi]
      · exfalso; let c : ℝ := x ⟨J, by omega⟩; have hc0 : c ≠ 0 := hJ0
        have hsingle : x = c • Pi.single ⟨J, by omega⟩ 1 := by
          ext i; by_cases hi : i = ⟨J, by omega⟩ <;> simp [hi, hzero_ne, c]
        have hx' : prolate α J *ᵥ x = σ • x := Module.End.mem_eigenspace_iff.mp hxK
        have hsingle' : c • (prolate α J *ᵥ Pi.single (⟨J, by omega⟩ : Fin (2 * J + 1)) 1) =
            c • (σ • Pi.single (⟨J, by omega⟩ : Fin (2 * J + 1)) 1) := by
          rw [← mulVec_smul, ← hsingle, hx', hsingle, smul_comm]
        exact single_not_mem_prolate_eigenspace hJ hα₀ hαπ (⟨J, by omega⟩ : Fin (2 * J + 1))
          (by ext i; exact mul_left_cancel₀ hc0 (congrFun hsingle' i))
    have hKPhi_lt : KPhi < K := lt_of_le_of_ne (inf_le_left.trans inf_le_left) fun heq ↦
      not_centeredMul_invariant hJ hα₀ hαπ rfl hKne fun x hxK ↦ hM_KPhi x (heq.symm ▸ hxK)
    have hKPhi_fin := Nat.le_sub_one_of_lt (Submodule.finrank_strictMono hKPhi_lt)
    have hKLast_fin := finrank_sub_one_le_finrank_inf_ker K lastDot
    have hsDot_Plus : ∀ x ∈ KPlus, sDot x = 0 := fun x hx ↦ by
      have hxrev := ((hKPlus_mem x).mp hx).2
      have hneg : sDot x = -sDot x := by
        simp only [sDot, dotLin, LinearMap.coe_mk, AddHom.coe_mk, dotProduct]
        conv_lhs => rw [← _root_.Equiv.sum_comp Fin.revPerm]
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hxi : x i.rev = x i := congrFun hxrev i
        simp only [Fin.revPerm_apply, sVec, Equiv.intCenteredVal_rev, Int.cast_neg, neg_mul,
          Real.sin_neg, hxi]
      linarith
    have hcDot_Minus : ∀ x ∈ KMinus, cDot x = 0 := fun x hx ↦ by
      have hxrev := ((hKMinus_mem x).mp hx).2
      have hneg : cDot x = -cDot x := by
        simp only [cDot, dotLin, LinearMap.coe_mk, AddHom.coe_mk, dotProduct]
        conv_lhs => rw [← _root_.Equiv.sum_comp Fin.revPerm]
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hxi : x i.rev = -x i := congrFun hxrev i
        simp only [Fin.revPerm_apply, cVec, Equiv.intCenteredVal_rev, Int.cast_neg, neg_mul,
          Real.cos_neg, hxi]; ring
      linarith
    have hM_swap_Plus : ∀ x ∈ KMinus ⊓ KPhi, centeredMulVec J x ∈ KPlus := fun x hx ↦
      (hKPlus_mem _).mpr ⟨hM_KPhi x hx.2, (by
        ext i; have hxi : x i.rev = -x i := congrFun ((hKMinus_mem x).mp hx.1).2 i
        simp [revLin, centeredMulVec, Equiv.intCenteredVal_rev, hxi])⟩
    have hM_swap_Minus : ∀ x ∈ KPlus ⊓ KPhi, centeredMulVec J x ∈ KMinus := fun x hx ↦
      (hKMinus_mem _).mpr ⟨hM_KPhi x hx.2, (by
        ext i; have hxi : x i.rev = x i := congrFun ((hKPlus_mem x).mp hx.1).2 i
        simp [revLin, centeredMulVec, Equiv.intCenteredVal_rev, hxi])⟩
    have hparity_sub : KPlus ≤ KPhi ∨ KMinus ≤ KPhi := by
      by_contra hboth; push Not at hboth
      obtain ⟨xp, hxpP, hxpN⟩ := IsConcreteLE.not_le_iff_exists.mp hboth.1
      obtain ⟨xm, hxmM, hxmN⟩ := IsConcreteLE.not_le_iff_exists.mp hboth.2
      have hxpK := ((hKPlus_mem xp).mp hxpP).1; have hxmK := ((hKMinus_mem xm).mp hxmM).1
      have hcp_ne : cDot xp ≠ 0 := fun hc0 ↦
        hxpN ((hKPhi_mem xp).mpr ⟨hxpK, hc0, hsDot_Plus xp hxpP⟩)
      have hsm_ne : sDot xm ≠ 0 := fun hs0 ↦
        hxmN ((hKPhi_mem xm).mpr ⟨hxmK, hcDot_Minus xm hxmM, hs0⟩)
      have hrel := hrank1 xp xm hxpK hxmK
      rw [hsDot_Plus xp hxpP, hcDot_Minus xm hxmM, mul_zero] at hrel
      exact mul_ne_zero hcp_ne hsm_ne hrel
    rcases hparity_sub with hP_sub | hM_sub
    · exact strictAnti_parity_contra rfl hK_dim hK_split inf_le_left inf_le_left
        hT_Plus hKPhi_fin hKLast_fin hKLast_mem cDot sDot hKPhi_mem hcDot_Minus hdecomp
        hM_inj hM_swap_Plus hP_sub fun u hlast hc0 hZc ↦ by
          have hc := (trig_dot_shiftUpVec α J hlast).1
          change cVec α J ⬝ᵥ u = 0 at hc0; change cVec α J ⬝ᵥ shiftUpVec J u = 0 at hZc
          rw [hZc, hc0, mul_zero, zero_sub, eq_comm, neg_eq_zero, mul_eq_zero] at hc
          exact hc.resolve_left (Real.sin_pos_of_pos_of_lt_pi hα₀ hαπ).ne'
    · exact strictAnti_parity_contra rfl hK_dim (by rw [add_comm]; exact hK_split) inf_le_left
        inf_le_left hT_Minus hKPhi_fin hKLast_fin hKLast_mem sDot cDot hKPhi_mem' hsDot_Plus
        (fun x hx ↦
          let ⟨a, ha, b, hb, hab⟩ := hdecomp x hx; ⟨b, hb, a, ha, (add_comm b a).trans hab⟩)
        hM_inj hM_swap_Minus hM_sub fun u hlast hs0 hZs ↦ by
          have hs := (trig_dot_shiftUpVec α J hlast).2
          change sVec α J ⬝ᵥ u = 0 at hs0; change sVec α J ⬝ᵥ shiftUpVec J u = 0 at hZs
          rw [hZs, hs0, mul_zero, add_zero, eq_comm, mul_eq_zero] at hs
          exact hs.resolve_left (Real.sin_pos_of_pos_of_lt_pi hα₀ hαπ).ne'

/-- For `0 < α < π`, the centered-index eigenvalues `PaperLib.Matrix.prolateEigCentered α J` are
strictly decreasing. -/
theorem prolateEigCentered_strictAnti {α : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi) (J : ℕ) :
    StrictAnti (prolateEigCentered α J) := by
  intro j₁ j₂ hj; rw [prolateEigCentered_def, prolateEigCentered_def]
  apply prolateEig_strictAnti hα₀ hαπ; rw [Fin.lt_def]
  have h1 := Equiv.val_intCentered_symm J j₁; have h2 := Equiv.val_intCentered_symm J j₂
  have hlt : (j₁ : ℤ) < (j₂ : ℤ) := hj; omega

end PaperLib.Matrix

/-! ### Szegő spectral clustering, test-function limit, and concrete witnesses -/

namespace PaperLib.Matrix

private lemma sum_fin_sub_eq_sum_Icc (J : ℕ) (f : ℤ → ℝ) :
    ∑ i : Fin (2 * J + 1), ∑ j : Fin (2 * J + 1), f ((i : ℤ) - (j : ℤ)) =
      ∑ k ∈ Finset.Icc (-(2 * J : ℤ)) (2 * J), ((2 * J + 1 - k.natAbs : ℕ) : ℝ) * f k := by
  rw [← Fintype.sum_prod_type']
  let g : Fin (2 * J + 1) × Fin (2 * J + 1) → ℤ := fun p ↦ (p.1 : ℤ) - (p.2 : ℤ)
  have hmaps : ∀ p ∈ (Finset.univ : Finset (Fin (2 * J + 1) × Fin (2 * J + 1))),
      g p ∈ Finset.Icc (-(2 * J : ℤ)) (2 * J) := fun p _ ↦ Finset.mem_Icc.mpr
    (by have h1 := p.1.isLt; have h2 := p.2.isLt; dsimp [g]; exact ⟨by omega, by omega⟩)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps fun p ↦ f (g p)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_bound := Finset.mem_Icc.mp hk
  rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const,
    nsmul_eq_mul]; congr 1; norm_cast; rw [← Finset.card_range (2 * J + 1 - k.natAbs)]
  refine Finset.card_bij (fun p _ ↦ min p.1.1 p.2.1) ?_ ?_ ?_
  · intro p hp; have hgp : (p.1 : ℤ) - (p.2 : ℤ) = k := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_range]; rcases le_or_gt 0 k with hk0 | hk0 <;> omega
  · intro p₁ hp₁ p₂ hp₂ heq
    have hg₁ : (p₁.1 : ℤ) - (p₁.2 : ℤ) = k := (Finset.mem_filter.mp hp₁).2
    have hg₂ : (p₂.1 : ℤ) - (p₂.2 : ℤ) = k := (Finset.mem_filter.mp hp₂).2
    ext <;> rcases le_or_gt 0 k with hk0 | hk0 <;> omega
  · intro r hr; simp only [Finset.mem_range] at hr
    refine ⟨(⟨r + k.toNat, by rcases le_or_gt 0 k with hk0 | hk0 <;> omega⟩,
      ⟨r + (-k).toNat, by rcases le_or_gt 0 k with hk0 | hk0 <;> omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [g]; rcases le_or_gt 0 k <;> omega⟩,
      by simp only; rcases le_or_gt 0 k <;> omega⟩

private lemma hasSum_sq_prolateEntry_zero {α : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi) :
    HasSum (fun k : ℤ ↦ prolateEntry α k 0 ^ 2) (α / Real.pi) := by
  have hab : -Real.pi < Real.pi := by linarith
  let g : ℝ → ℂ := Set.indicator (Set.Icc (-α) α) (fun _ ↦ (1 : ℂ))
  have hgL2 : MemLp g 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
    MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_const.indicator measurableSet_Icc))
      1 (Filter.Eventually.of_forall fun x ↦ by by_cases hx : x ∈ Set.Icc (-α) α <;> simp [g, hx])
  have hparseval := hasSum_sq_fourierCoeffOn hab hgL2
  have hsub : Set.Icc (-α) α ⊆ Set.Ioc (-Real.pi) Real.pi := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcoeff : ∀ k : ℤ, fourierCoeffOn hab g k = (prolateEntry α k 0 : ℂ) := fun k ↦ by
    rw [fourierCoeffOn_eq_integral, prolateEntry_symm α 0 k, prolateEntry_eq_integral]
    have hint : (fun x : ℝ ↦ fourier (-k) (x : AddCircle (Real.pi - -Real.pi)) • g x) =
        Set.indicator (Set.Icc (-α) α) (fun x : ℝ ↦ (2 * Real.pi : ℂ) *
          (circleFourierMode 0 x * star (circleFourierMode k x))) := by
      ext x; by_cases hx : x ∈ Set.Icc (-α) α
      · simp only [g, hx, Set.indicator_of_mem, smul_eq_mul, mul_one, fourier_coe_apply,
          circleFourierMode_mul_star, zero_sub]
        have h2pi : (2 * Real.pi : ℂ) * (2 * Real.pi : ℂ)⁻¹ = 1 :=
          mul_inv_cancel₀ (by exact_mod_cast (by positivity : 2 * Real.pi ≠ 0))
        rw [← mul_assoc, h2pi, one_mul]; congr 1; push_cast; field_simp [Real.pi_ne_zero]; ring
      · simp [g, hx]
    rw [hint, intervalIntegral.integral_of_le hab.le, _root_.MeasureTheory.integral_indicator
      measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hsub,
      setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const_mul, show Real.pi - -Real.pi = 2 * Real.pi by ring,
      Complex.real_smul]; push_cast; field_simp [Real.pi_ne_zero]
  have hrhs : (Real.pi - -Real.pi)⁻¹ • ∫ x in (-Real.pi)..Real.pi, ‖g x‖ ^ 2 = α / Real.pi := by
    have hgn : (fun x : ℝ ↦ ‖g x‖ ^ 2) = Set.indicator (Set.Icc (-α) α) (fun _ ↦ (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ Set.Icc (-α) α <;> simp [g, hx]
    rw [hgn, intervalIntegral.integral_of_le hab.le, _root_.MeasureTheory.integral_indicator
      measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hsub,
      setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]
    simp only [smul_eq_mul, mul_one]; field_simp [Real.pi_ne_zero]
  rw [hrhs] at hparseval; convert hparseval using 2 with k
  rw [hcoeff k, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Frobenius--trace clustering rate: `(prolate α J - prolate α J ^ 2).trace / (2 * J + 1) → 0`
as `J → ∞` for `0 < α < π`. -/
theorem trace_prolate_sub_sq_div_tendsto_zero {α : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi) :
    Filter.Tendsto (fun J : ℕ ↦ (prolate α J - prolate α J ^ 2).trace / (2 * J + 1 : ℝ))
      Filter.atTop (𝓝 0) := by
  let p : ℤ → ℝ := fun k ↦ prolateEntry α k 0 ^ 2
  have hp : HasSum p (α / Real.pi) := hasSum_sq_prolateEntry_zero hα₀ hαπ
  have hp_nonneg : ∀ k : ℤ, 0 ≤ p k := fun k ↦ sq_nonneg _
  have hsplit : ∀ J : ℕ, (prolate α J - prolate α J ^ 2).trace / (2 * J + 1 : ℝ) =
      (α / Real.pi - ∑ k ∈ Finset.Icc (-(2 * J : ℤ)) (2 * J), p k) +
        ∑ k ∈ Finset.Icc (-(2 * J : ℤ)) (2 * J), ((k.natAbs : ℝ) / (2 * J + 1 : ℝ)) * p k := by
    intro J
    have htr2 : (prolate α J ^ 2).trace =
        ∑ k ∈ Finset.Icc (-(2 * J : ℤ)) (2 * J), ((2 * J + 1 - k.natAbs : ℕ) : ℝ) * p k := by
      have h1 : (prolate α J ^ 2).trace = ∑ i : Fin (2 * J + 1), ∑ j : Fin (2 * J + 1),
          p ((i : ℤ) - (j : ℤ)) := by
        simp only [_root_.Matrix.trace, _root_.Matrix.diag, sq, _root_.Matrix.mul_apply,
          prolate_apply]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hs := prolateEntry_shift α ((i : ℤ) - (j : ℤ)) 0 (Equiv.intCenteredVal J j)
        conv_lhs at hs =>
          rw [← Equiv.intCenteredVal_sub_intCenteredVal J i j, sub_add_cancel, zero_add]
        rw [prolateEntry_symm α (Equiv.intCenteredVal J i) (Equiv.intCenteredVal J j), hs, ← sq]
      rw [h1, sum_fin_sub_eq_sum_Icc]
    have hcast : ∀ k ∈ Finset.Icc (-(2 * J : ℤ)) (2 * J), ((2 * J + 1 - k.natAbs : ℕ) : ℝ) * p k =
        (2 * J + 1 : ℝ) * p k - (k.natAbs : ℝ) * p k := fun k hk ↦ by
      rw [Nat.cast_sub (by have := Finset.mem_Icc.mp hk; omega)]; push_cast; ring
    rw [_root_.Matrix.trace_sub, trace_prolate, htr2, Finset.sum_congr rfl hcast,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hpos : (2 * J + 1 : ℝ) ≠ 0 := by positivity
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]; field_simp [hpos]; ring
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨s, hs⟩ := (Metric.tendsto_atTop.mp hp) (ε / 3) (by positivity)
  let K : ℕ := s.sup Int.natAbs
  have hK_sum : α / Real.pi - ∑ k ∈ Finset.Icc (-(K : ℤ)) K, p k < ε / 3 := by
    have hs1 := abs_lt.mp (by rw [← Real.dist_eq]; exact hs s le_rfl)
    have hs_sub : s ⊆ Finset.Icc (-(K : ℤ)) K := fun k hk ↦ by
      have hle : k.natAbs ≤ K := Finset.le_sup hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    linarith [Finset.sum_le_sum_of_subset_of_nonneg hs_sub (f := p) fun _ _ _ ↦ hp_nonneg _]
  obtain ⟨N, hN⟩ := exists_nat_gt ((3 * (K : ℝ) * (α / Real.pi + 1)) / ε)
  refine ⟨max K N, fun J hJ ↦ ?_⟩
  rw [hsplit J, Real.dist_eq, sub_zero, abs_of_nonneg]
  · have hJK : K ≤ J := le_trans (le_max_left K N) hJ
    have hJN : N ≤ J := le_trans (le_max_right K N) hJ
    have hsub : Finset.Icc (-(K : ℤ)) K ⊆ Finset.Icc (-(2 * J : ℤ)) (2 * J) := fun k hk ↦ by
      have := Finset.mem_Icc.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hle1 : α / Real.pi - ∑ k ∈ Finset.Icc (-(2 * J : ℤ)) (2 * J), p k ≤
        α / Real.pi - ∑ k ∈ Finset.Icc (-(K : ℤ)) K, p k :=
      sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hp_nonneg _) _
    have hsum_split := (Finset.sum_sdiff hsub (f := fun k : ℤ ↦
      ((k.natAbs : ℝ) / (2 * J + 1 : ℝ)) * p k)).symm.trans (add_comm _ _)
    have hle_tsum : ∀ t : Finset ℤ, ∑ k ∈ t, p k ≤ α / Real.pi := fun t ↦
      (hp.summable.sum_le_tsum t fun k _ ↦ hp_nonneg k).trans_eq hp.tsum_eq
    have hb1 : ∑ k ∈ Finset.Icc (-(K : ℤ)) K, ((k.natAbs : ℝ) / (2 * J + 1 : ℝ)) * p k ≤
        ((K : ℝ) / (2 * J + 1 : ℝ)) * (α / Real.pi) :=
      (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (by exact_mod_cast (by have := Finset.mem_Icc.mp hk; omega : k.natAbs ≤ K)) (by positivity))
        (hp_nonneg k)).trans ((by rw [← Finset.mul_sum] :
          ∑ k ∈ Finset.Icc (-(K : ℤ)) K, ((K : ℝ) / (2 * J + 1 : ℝ)) * p k =
            ((K : ℝ) / (2 * J + 1 : ℝ)) * ∑ k ∈ Finset.Icc (-(K : ℤ)) K, p k) ▸
          mul_le_mul_of_nonneg_left (hle_tsum _) (by positivity))
    have hb1' : ((K : ℝ) / (2 * J + 1 : ℝ)) * (α / Real.pi) < ε / 3 := by
      have hpos : (0 : ℝ) < 2 * J + 1 := by positivity
      have hJN' : (N : ℝ) ≤ J := by exact_mod_cast hJN
      have hN' : (3 * (K : ℝ) * (α / Real.pi + 1)) / ε < 2 * J + 1 := by linarith
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)]
      nlinarith [(div_lt_iff₀ hε).mp hN', div_pos hα₀ Real.pi_pos]
    have hb2 : ∑ k ∈ Finset.Icc (-(2 * J : ℤ)) (2 * J) \ Finset.Icc (-(K : ℤ)) K,
          ((k.natAbs : ℝ) / (2 * J + 1 : ℝ)) * p k ≤
        α / Real.pi - ∑ k ∈ Finset.Icc (-(K : ℤ)) K, p k := by
      refine (Finset.sum_le_sum (g := p) fun k hk ↦ ?_).trans ?_
      · have hkb := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hk).1
        have hle : (k.natAbs : ℝ) / (2 * J + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr
          (by exact_mod_cast (by omega : k.natAbs ≤ 2 * J + 1))
        simpa using mul_le_mul_of_nonneg_right hle (hp_nonneg k)
      · rw [show ∑ k ∈ Finset.Icc (-(2 * J : ℤ)) (2 * J) \ Finset.Icc (-(K : ℤ)) K, p k =
          (∑ k ∈ Finset.Icc (-(2 * J : ℤ)) (2 * J), p k) -
            ∑ k ∈ Finset.Icc (-(K : ℤ)) K, p k by rw [← Finset.sum_sdiff hsub]; ring]
        exact sub_le_sub_right (hle_tsum _) _
    linarith
  · exact add_nonneg (sub_nonneg.mpr ((hp.summable.sum_le_tsum _ fun k _ ↦ hp_nonneg k).trans_eq
      hp.tsum_eq)) (Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (hp_nonneg k))

/-- Number of eigenvalues of `PaperLib.Matrix.prolate α J` lying in the closed interval `[a, b]`. -/
noncomputable def prolateEigCount (α : ℝ) (J : ℕ) (a b : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin (2 * J + 1) ↦
    a ≤ prolateEig α J i ∧ prolateEig α J i ≤ b).card

/-- Definitional unfolding of `PaperLib.Matrix.prolateEigCount`. -/
theorem prolateEigCount_def (α : ℝ) (J : ℕ) (a b : ℝ) :
    prolateEigCount α J a b = (Finset.univ.filter fun i : Fin (2 * J + 1) ↦
      a ≤ prolateEig α J i ∧ prolateEig α J i ≤ b).card := by rfl

/-- Transition-zone sparsity: for any `[a, b] ⊆ (0, 1)`, the fraction of eigenvalues of
`PaperLib.Matrix.prolate α J` in `[a, b]` tends to `0` as `J → ∞`. -/
theorem prolateEigCount_Icc_Ioo_tendsto_zero {α a b : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi)
    (ha : 0 < a) (hb : b < 1) :
    Filter.Tendsto (fun J : ℕ ↦ (prolateEigCount α J a b : ℝ) / (2 * J + 1 : ℝ))
      Filter.atTop (𝓝 0) := by
  by_cases hab : b < a
  · have hzero : ∀ J, (prolateEigCount α J a b : ℝ) / (2 * J + 1 : ℝ) = 0 := fun J ↦ by
      have hcard : (Finset.univ.filter fun i : Fin (2 * J + 1) ↦
          a ≤ prolateEig α J i ∧ prolateEig α J i ≤ b).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ h ↦ by linarith)
      rw [prolateEigCount_def, hcard]; simp
    simp_rw [hzero]; exact tendsto_const_nhds
  · have hab' : a ≤ b := not_lt.mp hab
    let δ : ℝ := min a (1 - b)
    have hδ₀ : 0 < δ := lt_min ha (sub_pos.mpr hb)
    have hδ₁ : δ < 1 := (min_le_left a (1 - b)).trans_lt (hab'.trans_lt hb)
    have hprod_pos : 0 < δ * (1 - δ) := mul_pos hδ₀ (sub_pos.mpr hδ₁)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((trace_prolate_sub_sq_div_tendsto_zero hα₀ hαπ).const_mul (δ * (1 - δ))⁻¹ |>.trans
        (by simp)) (fun J ↦ by positivity) fun J ↦ ?_
    have hle : (prolateEigCount α J a b : ℝ) * (δ * (1 - δ)) ≤
        (prolate α J - prolate α J ^ 2).trace := by
      rw [trace_prolate_sub_sq_eq_sum_prolateEig, prolateEigCount_def, ← nsmul_eq_mul,
        ← Finset.sum_const]
      refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦
          mul_nonneg (prolateEig_pos hα₀ J i).le (sub_nonneg.mpr (prolateEig_lt_one hαπ J i).le))
      obtain ⟨ha_i, hb_i⟩ := (Finset.mem_filter.mp hi).2
      have hda : δ ≤ prolateEig α J i := (min_le_left _ _).trans ha_i
      have hdb : δ ≤ 1 - prolateEig α J i := (min_le_right _ _).trans (sub_le_sub_left hb_i 1)
      nlinarith
    have hpos : (0 : ℝ) < 2 * J + 1 := by positivity
    have hdiv := div_le_div_of_nonneg_right hle (mul_pos hprod_pos hpos).le
    calc (prolateEigCount α J a b : ℝ) / (2 * J + 1 : ℝ)
        = (prolateEigCount α J a b : ℝ) * (δ * (1 - δ)) / ((δ * (1 - δ)) * (2 * J + 1 : ℝ)) := by
            field_simp [hprod_pos.ne', hpos.ne']
      _ ≤ (prolate α J - prolate α J ^ 2).trace / ((δ * (1 - δ)) * (2 * J + 1 : ℝ)) := hdiv
      _ = (δ * (1 - δ))⁻¹ * ((prolate α J - prolate α J ^ 2).trace / (2 * J + 1 : ℝ)) := by
            field_simp [hprod_pos.ne', hpos.ne']

private lemma prolateEigCount_upper_div_tendsto {α η : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi)
    (hη₀ : 0 < η) (hη₁ : η < 1) :
    Filter.Tendsto (fun J : ℕ ↦ (prolateEigCount α J (1 - η) 1 : ℝ) / (2 * J + 1 : ℝ))
      Filter.atTop (𝓝 (α / Real.pi)) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  let ε : ℝ := min (min η (1 - η)) (δ / 3) / 2
  have hε₀ : 0 < ε := by positivity [sub_pos.mpr hη₁]
  have hε_min : ε < min η (1 - η) := by
    have h2 : 0 < min η (1 - η) := lt_min hη₀ (sub_pos.mpr hη₁)
    dsimp [ε]; linarith [min_le_left (min η (1 - η)) (δ / 3)]
  have hε_δ : ε < δ / 3 := by
    have h1 := min_le_right (min η (1 - η)) (δ / 3); dsimp [ε]; linarith
  have hεη : 1 - η < 1 - ε := by linarith [hε_min.trans_le (min_le_left _ _)]
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (prolateEigCount_Icc_Ioo_tendsto_zero hα₀ hαπ hε₀
    (by linarith : 1 - ε < 1))) (δ / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (prolateEigCount_Icc_Ioo_tendsto_zero hα₀ hαπ
    (sub_pos.mpr hη₁) (by linarith : 1 - ε < 1))) (δ / 3) (by positivity)
  refine ⟨max N₁ N₂, fun J hJ ↦ ?_⟩
  let S₁ := Finset.univ.filter fun i : Fin (2 * J + 1) ↦ 1 - ε < prolateEig α J i
  let Sm := Finset.univ.filter fun i : Fin (2 * J + 1) ↦
    ε ≤ prolateEig α J i ∧ prolateEig α J i ≤ 1 - ε
  let Sη := Finset.univ.filter fun i : Fin (2 * J + 1) ↦
    1 - η ≤ prolateEig α J i ∧ prolateEig α J i ≤ 1
  have hpos : (0 : ℝ) < 2 * J + 1 := by positivity
  have hS₁_le1 : (S₁.card : ℝ) / (2 * J + 1 : ℝ) ≤ 1 := (div_le_one hpos).mpr (by
    exact_mod_cast (Finset.card_le_univ S₁).trans_eq (Fintype.card_fin (2 * J + 1)))
  have hS₁_card : (S₁.card : ℝ) ≤ (prolateEigCount α J (1 - η) 1 : ℝ) := by
    rw [prolateEigCount_def]
    exact_mod_cast Finset.card_le_card (show S₁ ⊆ Finset.univ.filter fun i : Fin (2 * J + 1) ↦
        1 - η ≤ prolateEig α J i ∧ prolateEig α J i ≤ 1 from fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, (hεη.trans (Finset.mem_filter.mp hi).2).le,
        (prolateEig_lt_one hαπ J i).le⟩)
  have hSη_le : (prolateEigCount α J (1 - η) 1 : ℝ) ≤
      (S₁.card : ℝ) + (prolateEigCount α J (1 - η) (1 - ε) : ℝ) := by
    rw [prolateEigCount_def, prolateEigCount_def]
    have hsub : Sη ⊆ S₁ ∪ Finset.univ.filter fun i : Fin (2 * J + 1) ↦
        1 - η ≤ prolateEig α J i ∧ prolateEig α J i ≤ 1 - ε := fun i hi ↦ by
      rcases le_or_gt (prolateEig α J i) (1 - ε) with h | h
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1, h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have htr_lo : (1 - ε) * ((S₁.card : ℝ) / (2 * J + 1 : ℝ)) ≤ α / Real.pi := by
    have hsum : (1 - ε) * (S₁.card : ℝ) ≤ ∑ i : Fin (2 * J + 1), prolateEig α J i := by
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      exact (Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2.le).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦
          (prolateEig_pos hα₀ J i).le)
    rw [sum_prolateEig, mul_comm (2 * J + 1 : ℝ) _, ← div_le_iff₀ hpos] at hsum
    linarith [show (1 - ε) * ((S₁.card : ℝ) / (2 * J + 1 : ℝ)) =
      ((1 - ε) * (S₁.card : ℝ)) / (2 * J + 1 : ℝ) by ring]
  have htr_hi : α / Real.pi ≤ (S₁.card : ℝ) / (2 * J + 1 : ℝ) +
      (prolateEigCount α J ε (1 - ε) : ℝ) / (2 * J + 1 : ℝ) + ε := by
    have hsum : ∑ i : Fin (2 * J + 1), prolateEig α J i ≤
        (S₁.card : ℝ) + (Sm.card : ℝ) + (2 * J + 1 : ℝ) * ε := by
      refine (Finset.sum_le_sum fun i _ ↦ show prolateEig α J i ≤
          (if i ∈ S₁ then 1 else 0) + (if i ∈ Sm then 1 else 0) + ε from ?_).trans_eq
        (by simp [Finset.sum_add_distrib, Finset.sum_ite_mem, mul_comm])
      have hlt1 := (prolateEig_lt_one hαπ J i).le
      by_cases h1 : i ∈ S₁
      · have h2 : i ∉ Sm := fun h ↦ by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h).2.2; linarith
        simp only [h1, h2, ↓reduceIte]; linarith
      · by_cases h2 : i ∈ Sm
        · simp only [h1, h2, ↓reduceIte]; linarith [(Finset.mem_filter.mp h2).2.2]
        · have hlt : prolateEig α J i < ε := by
            by_contra hge; apply h2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
              not_lt.mp hge, not_lt.mp fun h ↦ h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)⟩
          simp only [h1, h2, ↓reduceIte]; linarith
    rw [sum_prolateEig] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hpos.le
    rw [mul_div_cancel_left₀ _ hpos.ne'] at hdiv
    simpa [prolateEigCount_def, Sm, add_div, mul_div_cancel_left₀ _ hpos.ne'] using hdiv
  have hm1 := hN₁ J (le_trans (le_max_left _ _) hJ)
  have hm2 := hN₂ J (le_trans (le_max_right _ _) hJ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm1 hm2
  have hS₁_hi : (S₁.card : ℝ) / (2 * J + 1 : ℝ) - α / Real.pi ≤ ε := by nlinarith
  have hSη_hi := div_le_div_of_nonneg_right hSη_le hpos.le; rw [add_div] at hSη_hi
  have hS₁_le := div_le_div_of_nonneg_right hS₁_card hpos.le
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma prolateEigCount_lower_div_tendsto {α η : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi)
    (hη₀ : 0 < η) (hη₁ : η < 1) :
    Filter.Tendsto (fun J : ℕ ↦ (prolateEigCount α J 0 η : ℝ) / (2 * J + 1 : ℝ))
      Filter.atTop (𝓝 (1 - α / Real.pi)) := by
  have hsum : ∀ J : ℕ, (prolateEigCount α J 0 η : ℝ) / (2 * J + 1 : ℝ) =
      1 - (prolateEigCount α J (1 - (1 - η)) 1 : ℝ) / (2 * J + 1 : ℝ) +
        (prolateEigCount α J η η : ℝ) / (2 * J + 1 : ℝ) := fun J ↦ by
    let S₁ := Finset.univ.filter fun i : Fin (2 * J + 1) ↦
      0 ≤ prolateEig α J i ∧ prolateEig α J i ≤ η
    let S₂ := Finset.univ.filter fun i : Fin (2 * J + 1) ↦
      η ≤ prolateEig α J i ∧ prolateEig α J i ≤ 1
    have hu : S₁ ∪ S₂ = Finset.univ := by
      ext i; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      rcases le_total (prolateEig α J i) η with h | h
      · exact Or.inl ⟨(prolateEig_pos hα₀ J i).le, h⟩
      · exact Or.inr ⟨h, (prolateEig_lt_one hαπ J i).le⟩
    have hi : S₁ ∩ S₂ = Finset.univ.filter fun i : Fin (2 * J + 1) ↦
        η ≤ prolateEig α J i ∧ prolateEig α J i ≤ η := by
      ext i; simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦
        ⟨⟨(prolateEig_pos hα₀ J i).le, h2⟩, ⟨h1, (prolateEig_lt_one hαπ J i).le⟩⟩⟩
    have hcard := Finset.card_union_add_card_inter S₁ S₂
    rw [hu, hi, Finset.card_univ, Fintype.card_fin, show S₁.card = prolateEigCount α J 0 η from rfl,
      show S₂.card = prolateEigCount α J η 1 from rfl, show (Finset.univ.filter fun i ↦
        η ≤ prolateEig α J i ∧ prolateEig α J i ≤ η).card = prolateEigCount α J η η from rfl]
      at hcard
    have hcast : (prolateEigCount α J 0 η : ℝ) + (prolateEigCount α J (1 - (1 - η)) 1 : ℝ) =
        (2 * J + 1 : ℝ) + (prolateEigCount α J η η : ℝ) := by
      rw [sub_sub_cancel]; exact_mod_cast hcard.symm
    have hpos : (2 * J + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hpos]; linarith
  simp_rw [hsum]
  simpa using (tendsto_const_nhds.sub
    (prolateEigCount_upper_div_tendsto hα₀ hαπ (sub_pos.mpr hη₁) (by linarith))).add
    (prolateEigCount_Icc_Ioo_tendsto_zero hα₀ hαπ hη₀ hη₁)

/-- Szegő eigenvalue interval counting limit for `[a, b]` whenever `0, 1 ∉ {a, b}` (or
`0 < a = b < 1`). -/
theorem prolateEigCount_div_tendsto {α a b : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi)
    (hab : a ≤ b)
    (hreg : (a < b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1) ∨ (0 < a ∧ a = b ∧ b < 1)) :
    Filter.Tendsto (fun J : ℕ ↦ (prolateEigCount α J a b : ℝ) / (2 * J + 1 : ℝ))
      Filter.atTop (𝓝 ((if (1 : ℝ) ∈ Set.Icc a b then α / Real.pi else 0) +
        (if (0 : ℝ) ∈ Set.Icc a b then 1 - α / Real.pi else 0))) := by
  have heq_zero : ∀ {a' b' : ℝ}, (∀ J i, ¬ (a' ≤ prolateEig α J i ∧ prolateEig α J i ≤ b')) →
      Filter.Tendsto (fun J : ℕ ↦ (prolateEigCount α J a' b' : ℝ) / (2 * J + 1 : ℝ))
        Filter.atTop (𝓝 0) := fun h ↦ by
    simp_rw [show ∀ J, (prolateEigCount α J _ _ : ℝ) / (2 * J + 1 : ℝ) = 0 from fun J ↦ by
      rw [prolateEigCount_def, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun i _ ↦ h J i)]; simp]; exact tendsto_const_nhds
  rcases hreg with ⟨_hlt, ha0, ha1, hb0, hb1⟩ | ⟨ha0, rfl, hb1⟩
  · by_cases ha_neg : a < 0
    · by_cases hb_neg : b < 0
      · simp only [show (1 : ℝ) ∉ Set.Icc a b from fun h ↦ by linarith [h.2],
          show (0 : ℝ) ∉ Set.Icc a b from fun h ↦ by linarith [h.2], ↓reduceIte, add_zero]
        exact heq_zero fun J i h ↦ by linarith [prolateEig_pos hα₀ J i]
      · have hb_pos : 0 < b := lt_of_le_of_ne (not_lt.mp hb_neg) hb0.symm
        by_cases hb_lt1 : b < 1
        · simp only [show (1 : ℝ) ∉ Set.Icc a b from fun h ↦ by linarith [h.2],
            show (0 : ℝ) ∈ Set.Icc a b from ⟨ha_neg.le, hb_pos.le⟩, ↓reduceIte, zero_add]
          have hcongr : ∀ J : ℕ, prolateEigCount α J a b = prolateEigCount α J 0 b := fun J ↦ by
            rw [prolateEigCount_def, prolateEigCount_def]; congr 1; apply Finset.filter_congr
            exact fun i _ ↦ ⟨fun h ↦ ⟨(prolateEig_pos hα₀ J i).le, h.2⟩,
              fun h ↦ ⟨ha_neg.le.trans h.1, h.2⟩⟩
          simp_rw [hcongr]; exact prolateEigCount_lower_div_tendsto hα₀ hαπ hb_pos hb_lt1
        · have hb_gt1 : 1 < b := lt_of_le_of_ne (not_lt.mp hb_lt1) hb1.symm
          simp only [show (1 : ℝ) ∈ Set.Icc a b from ⟨by linarith, hb_gt1.le⟩,
            show (0 : ℝ) ∈ Set.Icc a b from ⟨ha_neg.le, by linarith⟩, ↓reduceIte, add_sub_cancel]
          have hcongr : ∀ J : ℕ, (prolateEigCount α J a b : ℝ) / (2 * J + 1 : ℝ) = 1 := fun J ↦ by
            rw [prolateEigCount_def, Finset.filter_eq_self.mpr fun i _ ↦
              ⟨ha_neg.le.trans (prolateEig_pos hα₀ J i).le,
                (prolateEig_lt_one hαπ J i).le.trans hb_gt1.le⟩,
              Finset.card_univ, Fintype.card_fin]; push_cast; exact div_self (by positivity)
          simp_rw [hcongr]; exact tendsto_const_nhds
    · have ha_pos : 0 < a := lt_of_le_of_ne (not_lt.mp ha_neg) ha0.symm
      by_cases hb_lt1 : b < 1
      · simp only [show (1 : ℝ) ∉ Set.Icc a b from fun h ↦ by linarith [h.2],
          show (0 : ℝ) ∉ Set.Icc a b from fun h ↦ by linarith [h.1], ↓reduceIte, add_zero]
        exact prolateEigCount_Icc_Ioo_tendsto_zero hα₀ hαπ ha_pos hb_lt1
      · have hb_gt1 : 1 < b := lt_of_le_of_ne (not_lt.mp hb_lt1) hb1.symm
        by_cases ha_lt1 : a < 1
        · simp only [show (1 : ℝ) ∈ Set.Icc a b from ⟨ha_lt1.le, hb_gt1.le⟩,
            show (0 : ℝ) ∉ Set.Icc a b from fun h ↦ by linarith [h.1], ↓reduceIte, add_zero]
          have hcongr : ∀ J : ℕ, prolateEigCount α J a b = prolateEigCount α J (1 - (1 - a)) 1 :=
            fun J ↦ by
              rw [prolateEigCount_def, prolateEigCount_def, sub_sub_cancel]; congr 1
              exact Finset.filter_congr fun i _ ↦ ⟨fun h ↦ ⟨h.1, (prolateEig_lt_one hαπ J i).le⟩,
                fun h ↦ ⟨h.1, h.2.trans hb_gt1.le⟩⟩
          simp_rw [hcongr]
          exact prolateEigCount_upper_div_tendsto hα₀ hαπ (sub_pos.mpr ha_lt1) (by linarith)
        · have ha_gt1 : 1 < a := lt_of_le_of_ne (not_lt.mp ha_lt1) ha1.symm
          simp only [show (1 : ℝ) ∉ Set.Icc a b from fun h ↦ by linarith [h.1],
            show (0 : ℝ) ∉ Set.Icc a b from fun h ↦ by linarith [h.1], ↓reduceIte, add_zero]
          exact heq_zero fun J i h ↦ by linarith [prolateEig_lt_one hαπ J i]
  · simp only [show (1 : ℝ) ∉ Set.Icc a a from fun h ↦ by linarith [h.2],
      show (0 : ℝ) ∉ Set.Icc a a from fun h ↦ by linarith [h.1], ↓reduceIte, add_zero]
    exact prolateEigCount_Icc_Ioo_tendsto_zero hα₀ hαπ ha0 hb1

/-- Szegő eigenvalue distribution limit in Lebesgue pushforward measure form for
`g_α = 1_{[-α, α]}` on `[-π, π]`. -/
theorem prolateEigCount_div_tendsto_measure {α a b : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi)
    (hab : a ≤ b)
    (hreg : (a < b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1) ∨ (0 < a ∧ a = b ∧ b < 1)) :
    Filter.Tendsto (fun J : ℕ ↦ (prolateEigCount α J a b : ℝ) / (2 * J + 1 : ℝ))
      Filter.atTop (𝓝 ((2 * Real.pi)⁻¹ *
        (volume {θ ∈ Set.Icc (-Real.pi) Real.pi |
          Set.indicator (Set.Icc (-α) α) (fun _ ↦ (1 : ℝ)) θ ∈ Set.Icc a b}).toReal)) := by
  let A := Set.Icc (-α) α
  let B := Set.Icc (-Real.pi) Real.pi \ Set.Icc (-α) α
  have hsub : A ⊆ Set.Icc (-Real.pi) Real.pi := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hset : {θ ∈ Set.Icc (-Real.pi) Real.pi |
      Set.indicator (Set.Icc (-α) α) (fun _ ↦ (1 : ℝ)) θ ∈ Set.Icc a b} =
      (if (1 : ℝ) ∈ Set.Icc a b then A else ∅) ∪ (if (0 : ℝ) ∈ Set.Icc a b then B else ∅) := by
    ext θ; simp only [Set.mem_ofPred_eq, Set.mem_union]
    by_cases hθ : θ ∈ Set.Icc (-α) α
    · have hθA : θ ∈ A := hθ; have hθpi := hsub hθ; have hB : θ ∉ B := fun h ↦ h.2 hθ
      rw [Set.indicator_of_mem hθ]
      by_cases h1 : (1 : ℝ) ∈ Set.Icc a b <;> by_cases h0 : (0 : ℝ) ∈ Set.Icc a b <;>
        simp [h1, h0, hθA, hθpi, hB]
    · have hθA : θ ∉ A := hθ; rw [Set.indicator_of_notMem hθ]
      by_cases hpi : θ ∈ Set.Icc (-Real.pi) Real.pi
      · have hB : θ ∈ B := ⟨hpi, hθ⟩
        by_cases h1 : (1 : ℝ) ∈ Set.Icc a b <;> by_cases h0 : (0 : ℝ) ∈ Set.Icc a b <;>
          simp [h1, h0, hθA, hpi, hB]
      · have hB : θ ∉ B := fun h ↦ hpi h.1
        by_cases h1 : (1 : ℝ) ∈ Set.Icc a b <;> by_cases h0 : (0 : ℝ) ∈ Set.Icc a b <;>
          simp [h1, h0, hθA, hpi, hB]
  have hdisj : Disjoint (if (1 : ℝ) ∈ Set.Icc a b then A else ∅)
      (if (0 : ℝ) ∈ Set.Icc a b then B else ∅) := by
    split_ifs <;> simp [A, B, disjoint_sdiff_self_right]
  have hmB : MeasurableSet (if (0 : ℝ) ∈ Set.Icc a b then B else ∅) := by
    split_ifs <;> [exact measurableSet_Icc.diff measurableSet_Icc; exact MeasurableSet.empty]
  have hvolA : volume A ≠ ⊤ := by simp [A, Real.volume_Icc]
  have hvolB : (volume B).toReal = 2 * Real.pi - 2 * α := by
    rw [MeasureTheory.measure_sdiff hsub measurableSet_Icc.nullMeasurableSet hvolA,
      ENNReal.toReal_sub_of_le (measure_mono hsub) (by simp [Real.volume_Icc]),
      Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by linarith)]; ring
  have hvol : (2 * Real.pi)⁻¹ * (volume {θ ∈ Set.Icc (-Real.pi) Real.pi |
      Set.indicator (Set.Icc (-α) α) (fun _ ↦ (1 : ℝ)) θ ∈ Set.Icc a b}).toReal =
      (if (1 : ℝ) ∈ Set.Icc a b then α / Real.pi else 0) +
        (if (0 : ℝ) ∈ Set.Icc a b then 1 - α / Real.pi else 0) := by
    have hvolA_val : (volume A).toReal = 2 * α := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    rw [hset, measure_union hdisj hmB, ENNReal.toReal_add (by split_ifs <;> simp [hvolA])
      (by split_ifs <;> [exact (measure_mono Set.sdiff_subset |>.trans_lt
        (by simp [Real.volume_Icc])).ne; simp])]
    by_cases h1 : (1 : ℝ) ∈ Set.Icc a b <;> by_cases h0 : (0 : ℝ) ∈ Set.Icc a b <;>
      simp only [h1, h0, ↓reduceIte, measure_empty, ENNReal.toReal_zero, hvolA_val, hvolB] <;>
      first | (norm_num; done) | (field_simp [Real.pi_ne_zero]; first | done | ring)
  rw [hvol]; exact prolateEigCount_div_tendsto hα₀ hαπ hab hreg

/-- Szegő continuous test-function limit:
`(∑ i, F (prolateEig α J i)) / (2 * J + 1) → (α / π) * F 1 + (1 - α / π) * F 0`. -/
theorem sum_continuous_prolateEig_div_tendsto {α : ℝ} (hα₀ : 0 < α) (hαπ : α < Real.pi)
    (F : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    Filter.Tendsto (fun J : ℕ ↦ (∑ i : Fin (2 * J + 1),
        F ⟨prolateEig α J i, (prolateEig_pos hα₀ J i).le, (prolateEig_lt_one hαπ J i).le⟩) /
        (2 * J + 1 : ℝ)) Filter.atTop
      (𝓝 ((α / Real.pi) * F ⟨1, zero_le_one, le_rfl⟩ +
        (1 - α / Real.pi) * F ⟨0, le_rfl, zero_le_one⟩)) := by
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Set.Icc (0 : ℝ) 1, |F x| ≤ M := by
    rcases (isCompact_range (continuous_abs.comp F.continuous)).bddAbove with ⟨M, hM⟩
    exact ⟨max M 0, le_max_right M 0, fun x ↦ (hM ⟨x, rfl⟩).trans (le_max_left M 0)⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ₀, hδ₀, hF₀⟩ := Metric.continuousAt_iff.mp
    (F.continuous.continuousAt (x := ⟨0, le_rfl, zero_le_one⟩)) (ε / 3) (by positivity)
  obtain ⟨δ₁, hδ₁, hF₁⟩ := Metric.continuousAt_iff.mp
    (F.continuous.continuousAt (x := ⟨1, zero_le_one, le_rfl⟩)) (ε / 3) (by positivity)
  let η : ℝ := min (min δ₀ δ₁) (1 / 3) / 2
  have hη₀ : 0 < η := by positivity
  have hη₁ : η < 1 := by have := min_le_right (min δ₀ δ₁) (1 / 3); dsimp [η]; linarith
  let L : ℕ → ℝ := fun J ↦
    (prolateEigCount α J (1 - η) 1 : ℝ) / (2 * J + 1 : ℝ) * F ⟨1, zero_le_one, le_rfl⟩ +
      (prolateEigCount α J 0 η : ℝ) / (2 * J + 1 : ℝ) * F ⟨0, le_rfl, zero_le_one⟩
  have hL_tend : Filter.Tendsto L Filter.atTop
      (𝓝 ((α / Real.pi) * F ⟨1, zero_le_one, le_rfl⟩ +
        (1 - α / Real.pi) * F ⟨0, le_rfl, zero_le_one⟩)) :=
    ((prolateEigCount_upper_div_tendsto hα₀ hαπ hη₀ hη₁).mul_const _).add
      ((prolateEigCount_lower_div_tendsto hα₀ hαπ hη₀ hη₁).mul_const _)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hL_tend) (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (prolateEigCount_Icc_Ioo_tendsto_zero hα₀ hαπ hη₀
    (by linarith : 1 - η < 1))) (ε / (3 * (M + 1))) (by positivity)
  refine ⟨max N₁ N₂, fun J hJ ↦ ?_⟩
  let x_i : Fin (2 * J + 1) → Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨prolateEig α J i, (prolateEig_pos hα₀ J i).le, (prolateEig_lt_one hαπ J i).le⟩
  let S₀ := Finset.univ.filter fun i : Fin (2 * J + 1) ↦ prolateEig α J i ≤ η
  let S₁ := Finset.univ.filter fun i : Fin (2 * J + 1) ↦ 1 - η ≤ prolateEig α J i
  let Sm := Finset.univ.filter fun i : Fin (2 * J + 1) ↦
    η ≤ prolateEig α J i ∧ prolateEig α J i ≤ 1 - η
  have hη_lt0 : η < δ₀ := by
    have := (min_le_left (min δ₀ δ₁) (1 / 3)).trans (min_le_left δ₀ δ₁); dsimp [η]; linarith
  have hη_lt1 : η < δ₁ := by
    have := (min_le_left (min δ₀ δ₁) (1 / 3)).trans (min_le_right δ₀ δ₁); dsimp [η]; linarith
  have hη_le13 : η ≤ 1 / 6 := by have := min_le_right (min δ₀ δ₁) (1 / 3); dsimp [η]; linarith
  have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun i h₀ h₁ ↦ by
    linarith [(Finset.mem_filter.mp h₀).2, (Finset.mem_filter.mp h₁).2]
  have hterm : ∀ i : Fin (2 * J + 1),
      |F (x_i i) - ((if i ∈ S₁ then F ⟨1, zero_le_one, le_rfl⟩ else 0) +
        (if i ∈ S₀ then F ⟨0, le_rfl, zero_le_one⟩ else 0))| ≤
      ε / 3 + (if i ∈ Sm then M else 0) := fun i ↦ by
    by_cases h1 : i ∈ S₁
    · have h0 : i ∉ S₀ := Finset.disjoint_right.mp hdisj h1
      simp only [h1, ↓reduceIte, h0, add_zero]
      have h1i : 1 - η ≤ prolateEig α J i := (Finset.mem_filter.mp h1).2
      refine (hF₁ (by rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos
        (sub_nonpos.mpr (prolateEig_lt_one hαπ J i).le)]; linarith)).le.trans
        (le_add_of_nonneg_right (by split_ifs <;> positivity))
    · by_cases h0 : i ∈ S₀
      · simp only [h1, ↓reduceIte, h0, zero_add]
        have h0i : prolateEig α J i ≤ η := (Finset.mem_filter.mp h0).2
        refine (hF₀ (by rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg
          (sub_nonneg.mpr (prolateEig_pos hα₀ J i).le)]; linarith)).le.trans
          (le_add_of_nonneg_right (by split_ifs <;> positivity))
      · have him : i ∈ Sm := Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          (not_le.mp fun h ↦ h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)).le,
          (not_le.mp fun h ↦ h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)).le⟩
        simp only [h1, ↓reduceIte, h0, add_zero, sub_zero, him]
        exact (hM (x_i i)).trans (le_add_of_nonneg_left (by positivity))
  have hS₀_eq : S₀.card = prolateEigCount α J 0 η := by
    rw [prolateEigCount_def]; congr 1; apply Finset.filter_congr; intro i _
    simp [(prolateEig_pos hα₀ J i).le]
  have hS₁_eq : S₁.card = prolateEigCount α J (1 - η) 1 := by
    rw [prolateEigCount_def]; congr 1; apply Finset.filter_congr; intro i _
    simp [(prolateEig_lt_one hαπ J i).le]
  have hSm_eq : Sm.card = prolateEigCount α J η (1 - η) := by rw [prolateEigCount_def]
  have hpos : (0 : ℝ) < 2 * J + 1 := by positivity
  have hsum_L : (∑ i : Fin (2 * J + 1),
      ((if i ∈ S₁ then F ⟨1, zero_le_one, le_rfl⟩ else 0) +
        (if i ∈ S₀ then F ⟨0, le_rfl, zero_le_one⟩ else 0))) / (2 * J + 1 : ℝ) = L J := by
    simp [Finset.sum_add_distrib, Finset.sum_ite_mem, nsmul_eq_mul, L, hS₀_eq, hS₁_eq, add_div]
    ring
  have hbound : |(∑ i, F (x_i i)) / (2 * J + 1 : ℝ) - L J| ≤
      ε / 3 + (prolateEigCount α J η (1 - η) : ℝ) / (2 * J + 1 : ℝ) * M := by
    rw [← hsum_L, ← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show ∑ i : Fin (2 * J + 1), (if i ∈ Sm then M else 0) =
        (prolateEigCount α J η (1 - η) : ℝ) * M from by
          rw [← hSm_eq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul] ]
    push_cast; field_simp [hpos.ne']
  have hc1 := hN₁ J (le_trans (le_max_left _ _) hJ)
  have hc2 := hN₂ J (le_trans (le_max_right _ _) hJ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hc2
  have hc2' : (prolateEigCount α J η (1 - η) : ℝ) / (2 * J + 1 : ℝ) * M < ε / 3 :=
    (mul_le_mul_of_nonneg_right hc2.le hM0).trans_lt (by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
      nlinarith)
  rw [Real.dist_eq] at hc1 ⊢
  exact (abs_sub_le ((∑ i, F (x_i i)) / (2 * J + 1 : ℝ)) (L J)
    ((α / Real.pi) * F ⟨1, zero_le_one, le_rfl⟩ +
      (1 - α / Real.pi) * F ⟨0, le_rfl, zero_le_one⟩)).trans_lt (by linarith)

/-- Sharpness witness: no eigenvalue of `PaperLib.Matrix.prolate α J` equals `1` when `α < π`. -/
theorem prolateEigCount_singleton_one_eq_zero {α : ℝ} (hαπ : α < Real.pi) (J : ℕ) :
    prolateEigCount α J 1 1 = 0 :=
  Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ _ ↦ by
    linarith [prolateEig_lt_one hαπ J i])

/-- Sharpness witness: no eigenvalue of `PaperLib.Matrix.prolate α J` equals `0` when `0 < α`. -/
theorem prolateEigCount_singleton_zero_eq_zero {α : ℝ} (hα₀ : 0 < α) (J : ℕ) :
    prolateEigCount α J 0 0 = 0 :=
  Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ _ ↦ by
    linarith [prolateEig_pos hα₀ J i])

private noncomputable def piDivTwoOneEig : Fin 3 → ℝ
  | 0 => 1 / 2 + Real.sqrt 2 / Real.pi | 1 => 1 / 2 | 2 => 1 / 2 - Real.sqrt 2 / Real.pi

private lemma prolate_pi_div_two_one_eigenvalues :
    (prolate (Real.pi / 2) 1).charpoly =
      ∏ i : Fin 3, (Polynomial.X - Polynomial.C (piDivTwoOneEig i)) := by
  rw [_root_.Matrix.charpoly, _root_.Matrix.det_fin_three, Fin.prod_univ_three]
  simp only [_root_.Matrix.charmatrix_apply, prolate_pi_div_two_one_apply, piDivTwoOneEig]
  norm_num
  have hsq : Polynomial.C (Real.sqrt 2) * Polynomial.C (Real.sqrt 2) = Polynomial.C (2 : ℝ) := by
    rw [← Polynomial.C_mul, Real.mul_self_sqrt zero_le_two]
  rw [show Polynomial.C (Real.sqrt 2 / Real.pi) =
      Polynomial.C (Real.sqrt 2) * Polynomial.C (Real.pi⁻¹) from by
        rw [← Polynomial.C_mul, div_eq_mul_inv] ]; ring_nf
  rw [show Polynomial.C (Real.sqrt 2) ^ 2 =
      Polynomial.C (Real.sqrt 2) * Polynomial.C (Real.sqrt 2) from sq _, hsq, Polynomial.C_ofNat]

/-- Explicit top eigenvalue of `prolate (π / 2) 1`: `σ_{-1}(π / 2) = 1 / 2 + √2 / π`. -/
theorem prolateEig_pi_div_two_one_zero :
    prolateEig (Real.pi / 2) 1 0 = 1 / 2 + Real.sqrt 2 / Real.pi := by
  have hanti : Antitone piDivTwoOneEig := fun i j hij ↦ by
    have hs : 0 ≤ Real.sqrt 2 / Real.pi := div_nonneg (Real.sqrt_nonneg 2) Real.pi_pos.le
    fin_cases i <;> fin_cases j <;> dsimp [piDivTwoOneEig] <;>
      first | exact absurd hij (by decide) | linarith
  rw [prolateEig_def]; exact (congrFun (eigenvalues₀_eq_of_charpoly_prod
    (isHermitian_prolate (Real.pi / 2) 1) hanti prolate_pi_div_two_one_eigenvalues) 0).trans rfl

/-- Explicit middle eigenvalue of `prolate (π / 2) 1`: `σ_0(π / 2) = 1 / 2`. -/
theorem prolateEig_pi_div_two_one_one : prolateEig (Real.pi / 2) 1 1 = 1 / 2 :=
  prolateEig_pi_div_two_mid 1

/-- Explicit bottom eigenvalue of `prolate (π / 2) 1`: `σ_1(π / 2) = 1 / 2 - √2 / π`. -/
theorem prolateEig_pi_div_two_one_two :
    prolateEig (Real.pi / 2) 1 2 = 1 / 2 - Real.sqrt 2 / Real.pi := by
  have h := prolateEig_pi_div_two_add_rev 1 2
  rw [show (2 : Fin 3).rev = 0 from rfl, prolateEig_pi_div_two_one_zero] at h; linarith

end PaperLib.Matrix
