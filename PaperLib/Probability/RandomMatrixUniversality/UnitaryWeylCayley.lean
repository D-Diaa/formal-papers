module

public import PaperLib.Probability.RandomMatrixUniversality.UnitarySkewCayley
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import TauCeti.Analysis.Matrix.UnitaryGroup.Weyl
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Complex
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Unitary Weyl Cayley Chart, Fréchet Derivative, and Contraction Decomposition

Builds on `UnitarySkewCayley` to define the unitary Weyl chart `unitaryWeylChart U`, prove its
global injectivity on `unitaryWeylChamber d ×ˢ complexCayleyBall d`, compute its factored Fréchet
derivative `unitaryWeylChartFDeriv U xk` and exact Jacobian determinant, and construct an open
identity neighborhood `unitaryCayleyOpenNbhd d` in `U(d)` contained in
`TauCeti.unitaryTorus (Fin d) * (cayleyUnitaryComplex '' complexCayleyBall d)⁻¹`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Matrix Pointwise

namespace ProbabilityTheory

/-! ### Unitary Weyl chart and global chart injectivity -/

/-- Unitary Weyl chart `Φ_U(x, k) = coordOfSkewHerm (V * i diag(x) * Vᴴ)` where
`V = U * cayleyUnitaryComplex k`. -/
def unitaryWeylChart {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (xk : SkewHermCoord d) :
    SkewHermCoord d :=
  coordOfSkewHerm ((U * cayleyUnitaryComplex xk.2).1 *
    Matrix.diagonal (fun i ↦ (xk.1 i : ℂ) * Complex.I) * (U * cayleyUnitaryComplex xk.2).1ᴴ)

/-- Definitional expansion of `ProbabilityTheory.unitaryWeylChart`. -/
theorem unitaryWeylChart_def {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (xk : SkewHermCoord d) :
    unitaryWeylChart U xk = coordOfSkewHerm ((U * cayleyUnitaryComplex xk.2).1 *
      Matrix.diagonal (fun i ↦ (xk.1 i : ℂ) * Complex.I) *
      (U * cayleyUnitaryComplex xk.2).1ᴴ) := (rfl)

/-- Matrix form of `unitaryWeylChart U xk`. -/
theorem skewHermOfCoord_unitaryWeylChart {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (xk : SkewHermCoord d) :
    skewHermOfCoord (unitaryWeylChart U xk) = (U * cayleyUnitaryComplex xk.2).1 *
      Matrix.diagonal (fun i ↦ (xk.1 i : ℂ) * Complex.I) *
      (U * cayleyUnitaryComplex xk.2).1ᴴ := by
  refine skewHermOfCoord_coordOfSkewHerm (conj_unitary_skewHerm ?_ _)
  ext i j; rw [Matrix.conjTranspose_apply, Matrix.neg_apply]
  by_cases hij : i = j
  · subst hij; simp [Complex.conj_ofReal, Complex.conj_I]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]

/-- Unitary equivariance: `unitaryWeylChart U xk = adSkewCLM U (unitaryWeylChart 1 xk)`. -/
theorem unitaryWeylChart_eq_adSkewCLM {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (xk : SkewHermCoord d) :
    unitaryWeylChart U xk = adSkewCLM U (unitaryWeylChart 1 xk) := by
  rw [adSkewCLM_def, skewHermOfCoord_unitaryWeylChart, unitaryWeylChart_def]
  simp only [one_mul]
  change coordOfSkewHerm (U.1 * (cayleyUnitaryComplex xk.2).1 *
    Matrix.diagonal (fun i ↦ (xk.1 i : ℂ) * Complex.I) *
    (U.1 * (cayleyUnitaryComplex xk.2).1)ᴴ) = _
  rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

private lemma eq_of_charpoly_diagonal_strictMono {d : ℕ} {x₁ x₂ : Fin d → ℝ}
    (hx₁ : StrictMono x₁) (hx₂ : StrictMono x₂)
    (hchar : (Matrix.diagonal (fun i ↦ (x₁ i : ℂ))).charpoly =
      (Matrix.diagonal (fun i ↦ (x₂ i : ℂ))).charpoly) : x₁ = x₂ := by
  have hroots : Multiset.map (fun i ↦ (x₁ i : ℂ)) Finset.univ.val =
      Multiset.map (fun i ↦ (x₂ i : ℂ)) Finset.univ.val := by
    have hr (x : Fin d → ℝ) : (Matrix.diagonal (fun i ↦ (x i : ℂ))).charpoly.roots =
        Multiset.map (fun i ↦ (x i : ℂ)) Finset.univ.val := by
      rw [Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
      simp
    rw [← hr x₁, ← hr x₂, hchar]
  have hre : Multiset.map x₁ Finset.univ.val = Multiset.map x₂ Finset.univ.val := by
    simpa [Multiset.map_map, Function.comp_def] using congr_arg (Multiset.map Complex.re) hroots
  have hsort (x : Fin d → ℝ) (hx : StrictMono x) :
      (Multiset.map x Finset.univ.val).sort (· ≤ ·) = List.ofFn x := by
    rw [Fin.univ_val_map, Multiset.coe_sort]
    exact List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedLE_iff_pairwise]; exact hx.monotone.sortedLE_ofFn)
  exact List.ofFn_inj.mp ((hsort x₁ hx₁).symm.trans
    ((congr_arg (fun m : Multiset ℝ ↦ m.sort (· ≤ ·)) hre).trans (hsort x₂ hx₂)))

/-- The unitary Weyl chart `unitaryWeylChart U` is globally injective on
`unitaryWeylChamber d ×ˢ complexCayleyBall d`. -/
theorem injOn_unitaryWeylChart {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    Set.InjOn (unitaryWeylChart U) (unitaryWeylChamber d ×ˢ complexCayleyBall d) := by
  rintro ⟨x₁, k₁⟩ ⟨hx₁, hk₁⟩ ⟨x₂, k₂⟩ ⟨hx₂, hk₂⟩ heq
  have hx₁' : StrictMono x₁ := mem_unitaryWeylChamber_iff.mp hx₁
  have hx₂' : StrictMono x₂ := mem_unitaryWeylChamber_iff.mp hx₂
  have hmat : skewHermOfCoord (unitaryWeylChart U (x₁, k₁)) =
      skewHermOfCoord (unitaryWeylChart U (x₂, k₂)) := congr_arg skewHermOfCoord heq
  rw [skewHermOfCoord_unitaryWeylChart, skewHermOfCoord_unitaryWeylChart] at hmat
  set Q₁ := cayleyUnitaryComplex k₁; set Q₂ := cayleyUnitaryComplex k₂
  have hV_unit (Q : Matrix.unitaryGroup (Fin d) ℂ) : (U * Q).1ᴴ * (U * Q).1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (U * Q).2
  have hx_eq : x₁ = x₂ := by
    have hdiag (Q : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d → ℝ) :
        (-Complex.I) • ((U * Q).1 * Matrix.diagonal (fun i ↦ (x i : ℂ) * Complex.I) *
          (U * Q).1ᴴ) = (U * Q).1 * Matrix.diagonal (fun i ↦ (x i : ℂ)) * (U * Q).1ᴴ := by
      rw [← smul_mul_assoc, ← mul_smul_comm]
      congr 1; congr 1; ext i j
      by_cases hij : i = j <;> simp [hij, smul_eq_mul]; ring_nf; simp [Complex.I_sq]
    have heq_herm : (U * Q₁).1 * Matrix.diagonal (fun i ↦ (x₁ i : ℂ)) * (U * Q₁).1ᴴ =
        (U * Q₂).1 * Matrix.diagonal (fun i ↦ (x₂ i : ℂ)) * (U * Q₂).1ᴴ := by
      rw [← hdiag Q₁ x₁, ← hdiag Q₂ x₂, hmat]
    have hchar (Q : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d → ℝ) :
        ((U * Q).1 * Matrix.diagonal (fun i ↦ (x i : ℂ)) * (U * Q).1ᴴ).charpoly =
        (Matrix.diagonal (fun i ↦ (x i : ℂ))).charpoly := by
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hV_unit Q, one_mul]
    exact eq_of_charpoly_diagonal_strictMono hx₁' hx₂'
      ((hchar Q₁ x₁).symm.trans ((congr_arg Matrix.charpoly heq_herm).trans (hchar Q₂ x₂)))
  subst hx_eq
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Prod.ext rfl (funext fun p ↦ p.1.1.elim0)
  · set D := Q₁⁻¹ * Q₂
    have hcomm : D.1 * Matrix.diagonal (fun i ↦ (x₁ i : ℂ) * Complex.I) =
        Matrix.diagonal (fun i ↦ (x₁ i : ℂ) * Complex.I) * D.1 := by
      have hDval : D.1 = (U * Q₁).1ᴴ * (U * Q₂).1 := by
        change Q₁.1ᴴ * Q₂.1 = (U.1 * Q₁.1)ᴴ * (U.1 * Q₂.1)
        have hUhU : U.1ᴴ * U.1 = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.1ᴴ, hUhU, one_mul]
      rw [hDval]
      have hright := congr_arg (fun M ↦ (U * Q₁).1ᴴ * M * (U * Q₂).1) hmat
      dsimp only at hright
      calc (U * Q₁).1ᴴ * (U * Q₂).1 * Matrix.diagonal (fun i ↦ (x₁ i : ℂ) * Complex.I)
          = (U * Q₁).1ᴴ * ((U * Q₂).1 * Matrix.diagonal (fun i ↦ (x₁ i : ℂ) * Complex.I) *
              ((U * Q₂).1ᴴ * (U * Q₂).1)) := by
            rw [hV_unit Q₂, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (U * Q₁).1ᴴ * ((U * Q₂).1 * Matrix.diagonal (fun i ↦ (x₁ i : ℂ) * Complex.I) *
              (U * Q₂).1ᴴ) * (U * Q₂).1 := by simp only [Matrix.mul_assoc]
        _ = (U * Q₁).1ᴴ * ((U * Q₁).1 * Matrix.diagonal (fun i ↦ (x₁ i : ℂ) * Complex.I) *
              (U * Q₁).1ᴴ) * (U * Q₂).1 := by rw [← hright]
        _ = ((U * Q₁).1ᴴ * (U * Q₁).1) * Matrix.diagonal (fun i ↦ (x₁ i : ℂ) * Complex.I) *
              ((U * Q₁).1ᴴ * (U * Q₂).1) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i ↦ (x₁ i : ℂ) * Complex.I) * ((U * Q₁).1ᴴ * (U * Q₂).1) := by
            rw [hV_unit Q₁, one_mul]
    have hD_off (i j : Fin d) (hij : i ≠ j) : D.1 i j = 0 := by
      have h := congr_fun (congr_fun hcomm i) j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      have hx_ne : ((x₁ j : ℂ) - (x₁ i : ℂ)) * Complex.I ≠ 0 :=
        mul_ne_zero (by exact_mod_cast sub_ne_zero.mpr (hx₁'.injective.ne hij).symm)
          Complex.I_ne_zero
      exact (mul_eq_zero.mp (show (((x₁ j : ℂ) - (x₁ i : ℂ)) * Complex.I) * D.1 i j = 0 by
        calc _ = D.1 i j * ((x₁ j : ℂ) * Complex.I) - ((x₁ i : ℂ) * Complex.I) * D.1 i j := by
              ring
          _ = 0 := sub_eq_zero.mpr h)).resolve_left hx_ne
    set K₁ := offDiagSkewHerm k₁; set K₂ := offDiagSkewHerm k₂
    have hK₁ : K₁ᴴ = -K₁ := offDiagSkewHerm_conjTranspose k₁
    have hK₂ : K₂ᴴ = -K₂ := offDiagSkewHerm_conjTranspose k₂
    have hid : (2 : ℂ) • (K₂ - K₁) = (1 + K₁) * (D.1 - 1) * (1 - K₂) := by
      have hu1 := isUnit_det_one_add_of_skewHerm hK₁
      have hu2 := isUnit_det_one_sub_of_skewHerm hK₂
      have hDprod : (1 + K₁) * D.1 * (1 - K₂) = (1 - K₁) * (1 + K₂) := by
        have hDval : D.1 = (cayleyComplex K₁)ᴴ * cayleyComplex K₂ := by
          simp [D, Q₁, Q₂, cayleyUnitaryComplex_def, Matrix.star_eq_conjTranspose]; rfl
        rw [hDval, cayleyComplex_conjTranspose_eq_inv_mul hK₁, cayleyComplex_eq_mul_inv hK₂]
        calc (1 + K₁) * ((1 + K₁)⁻¹ * (1 - K₁) * ((1 + K₂) * (1 - K₂)⁻¹)) * (1 - K₂)
            = ((1 + K₁) * (1 + K₁)⁻¹) * (1 - K₁) * (1 + K₂) * ((1 - K₂)⁻¹ * (1 - K₂)) := by
              simp only [Matrix.mul_assoc]
          _ = (1 - K₁) * (1 + K₂) := by
              rw [Matrix.mul_nonsing_inv _ hu1, one_mul, Matrix.nonsing_inv_mul _ hu2,
                Matrix.mul_one]
      calc (2 : ℂ) • (K₂ - K₁) = (1 - K₁) * (1 + K₂) - (1 + K₁) * (1 - K₂) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
              Matrix.one_mul, Matrix.mul_one, two_smul]; abel
        _ = (1 + K₁) * D.1 * (1 - K₂) - (1 + K₁) * 1 * (1 - K₂) := by rw [hDprod, Matrix.mul_one]
        _ = (1 + K₁) * (D.1 - 1) * (1 - K₂) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]; abel
    have hdiag_rel (j : Fin d) : D.1 j j - 1 = (K₁ * (D.1 - 1) * K₂) j j := by
      have h0 : ((2 : ℂ) • (K₂ - K₁)) j j = 0 := by simp [K₁, K₂]
      have hexp : (1 + K₁) * (D.1 - 1) * (1 - K₂) =
          (D.1 - 1) + K₁ * (D.1 - 1) - (D.1 - 1) * K₂ - K₁ * (D.1 - 1) * K₂ := by
        simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]
        abel
      have hK1D : (K₁ * (D.1 - 1)) j j = 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp [K₁]
        · intro l _ hlj; simp [Matrix.sub_apply, hD_off l j hlj, hlj]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hDK2 : ((D.1 - 1) * K₂) j j = 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp [K₂]
        · intro l _ hlj; simp [Matrix.sub_apply, hD_off j l hlj.symm, hlj.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hij := congr_fun (congr_fun hid j) j
      rw [h0, hexp, Matrix.sub_apply, Matrix.sub_apply, Matrix.add_apply, hK1D, hDK2] at hij
      exact sub_eq_zero.mp (by simpa using hij.symm)
    have hK_bd (k : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ)
        (hk : k ∈ complexCayleyBall d) (i j : Fin d) :
        ‖offDiagSkewHerm k i j‖ ≤ (2 * ((d : ℝ) + 1))⁻¹ := by
      rw [mem_complexCayleyBall_iff] at hk
      simp only [offDiagSkewHerm_def, skewHermOfCoord_def, Matrix.of_apply]
      split_ifs with hij hlt
      · simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, norm_zero]; positivity
      · exact (hk ⟨(i, j), hlt⟩).le
      · rw [norm_neg, norm_star]; exact (hk _).le
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    obtain ⟨j₀, _, hj₀⟩ := Finset.univ.exists_max_image (fun j : Fin d ↦ ‖D.1 j j - 1‖)
      Finset.univ_nonempty
    set M := ‖D.1 j₀ j₀ - 1‖
    have hM_le : M ≤ (1 / 4 : ℝ) * M := by
      have hle1 : M ≤ ∑ l : Fin d, ‖K₁ j₀ l‖ * ‖D.1 l l - 1‖ * ‖K₂ l j₀‖ := by
        change ‖D.1 j₀ j₀ - 1‖ ≤ _; rw [hdiag_rel j₀, Matrix.mul_apply]
        calc ‖∑ l : Fin d, (K₁ * (D.1 - 1)) j₀ l * K₂ l j₀‖
            ≤ ∑ l : Fin d, ‖(K₁ * (D.1 - 1)) j₀ l * K₂ l j₀‖ := norm_sum_le _ _
          _ = ∑ l : Fin d, ‖K₁ j₀ l‖ * ‖D.1 l l - 1‖ * ‖K₂ l j₀‖ :=
              Finset.sum_congr rfl fun l _ ↦ by
                rw [norm_mul, Matrix.mul_apply, Finset.sum_eq_single l]
                · rw [Matrix.sub_apply, Matrix.one_apply_eq, norm_mul]
                · intro m _ hml; simp [Matrix.sub_apply, hD_off m l hml, hml]
                · intro h; exact absurd (Finset.mem_univ l) h
      have hle2 : ∑ l : Fin d, ‖K₁ j₀ l‖ * ‖D.1 l l - 1‖ * ‖K₂ l j₀‖ ≤
          (d : ℝ) * (2 * ((d : ℝ) + 1))⁻¹ ^ 2 * M := by
        calc ∑ l : Fin d, ‖K₁ j₀ l‖ * ‖D.1 l l - 1‖ * ‖K₂ l j₀‖
            ≤ ∑ _l : Fin d, (2 * ((d : ℝ) + 1))⁻¹ * M * (2 * ((d : ℝ) + 1))⁻¹ :=
              Finset.sum_le_sum fun l _ ↦ mul_le_mul
                (mul_le_mul (hK_bd k₁ hk₁ j₀ l) (hj₀ l (Finset.mem_univ l))
                  (norm_nonneg _) (by positivity))
                (hK_bd k₂ hk₂ l j₀) (norm_nonneg _) (by positivity)
          _ = (d : ℝ) * (2 * ((d : ℝ) + 1))⁻¹ ^ 2 * M := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hdr : (d : ℝ) * (2 * ((d : ℝ) + 1))⁻¹ ^ 2 ≤ 1 / 4 := by
        rw [inv_pow, mul_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact hle1.trans (hle2.trans (mul_le_mul_of_nonneg_right hdr (norm_nonneg _)))
    have hD1 : D = 1 := by
      have hM0 : M = 0 := le_antisymm (by linarith) (norm_nonneg _)
      apply Subtype.ext; ext i j
      change D.1 i j = (1 : Matrix (Fin d) (Fin d) ℂ) i j; rw [Matrix.one_apply]
      split_ifs with hij
      · subst hij
        exact sub_eq_zero.mp (norm_le_zero_iff.mp ((hj₀ i (Finset.mem_univ i)).trans hM0.le))
      · exact hD_off i j hij
    have hk_eq : k₁ = k₂ := by
      funext p
      have hskew_eq : K₁ = K₂ := by
        have hQ12 : Q₁.1 = Q₂.1 := congr_arg Subtype.val (inv_mul_eq_one.mp hD1)
        rw [cayleyUnitaryComplex_def, cayleyUnitaryComplex_def] at hQ12
        rw [← invCayleyComplex_cayleyComplex hK₁, ← invCayleyComplex_cayleyComplex hK₂, hQ12]
      have hp := congr_fun (congr_fun hskew_eq p.1.1) p.1.2
      simp only [K₁, K₂, offDiagSkewHerm_def, skewHermOfCoord_def, Matrix.of_apply,
        p.2.ne, p.2, ↓reduceDIte] at hp
      exact hp
    exact Prod.ext rfl hk_eq

/-! ### Exact Fréchet derivative and factored Jacobian determinant of `unitaryWeylChart` -/

private lemma norm_matMul_le {d : ℕ} (A B : Fin d → Fin d → ℂ) :
    ‖Matrix.of.symm (Matrix.of A * Matrix.of B)‖ ≤ (d : ℝ) * ‖A‖ * ‖B‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
  change ‖((Matrix.of A * Matrix.of B) i j)‖ ≤ _; rw [Matrix.mul_apply]
  calc ‖∑ l : Fin d, A i l * B l j‖ ≤ ∑ l : Fin d, ‖A i l * B l j‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin d, ‖A‖ * ‖B‖ := Finset.sum_le_sum fun l _ ↦ by
        rw [norm_mul]
        exact mul_le_mul ((norm_le_pi_norm (A i) l).trans (norm_le_pi_norm A i))
          ((norm_le_pi_norm (B l) j).trans (norm_le_pi_norm B l)) (norm_nonneg _) (norm_nonneg _)
    _ = (d : ℝ) * ‖A‖ * ‖B‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private lemma continuousAt_matrix_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsUnit A.det) :
    ContinuousAt (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M⁻¹) A := by
  have hfun : (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate := by
    funext M; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hfun]
  exact ((continuous_id.matrix_det.continuousAt).inv₀ hA.ne_zero).smul
    continuous_id.matrix_adjugate.continuousAt

private lemma continuous_matrix_of_symm (d : ℕ) :
    Continuous (Matrix.of.symm : Matrix (Fin d) (Fin d) ℂ → (Fin d → Fin d → ℂ)) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)

private def matInvDerivCLM {d : ℕ} (A : Fin d → Fin d → ℂ) :
    (Fin d → Fin d → ℂ) →L[ℝ] (Fin d → Fin d → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦ Matrix.of.symm (-(Matrix.of A)⁻¹ * Matrix.of H * (Matrix.of A)⁻¹)
      map_add' := fun H₁ H₂ ↦ by
        have h : -(Matrix.of A)⁻¹ * Matrix.of (H₁ + H₂) * (Matrix.of A)⁻¹ =
            -(Matrix.of A)⁻¹ * Matrix.of H₁ * (Matrix.of A)⁻¹ +
            -(Matrix.of A)⁻¹ * Matrix.of H₂ * (Matrix.of A)⁻¹ := by
          have hadd : Matrix.of (H₁ + H₂) = Matrix.of H₁ + Matrix.of H₂ := rfl
          rw [hadd, Matrix.mul_add, Matrix.add_mul]
        ext i j; exact congr_fun (congr_fun h i) j
      map_smul' := fun r H ↦ by
        have h : -(Matrix.of A)⁻¹ * Matrix.of (r • H) * (Matrix.of A)⁻¹ =
            r • (-(Matrix.of A)⁻¹ * Matrix.of H * (Matrix.of A)⁻¹) := by
          have hsm : Matrix.of (r • H) = r • Matrix.of H := rfl
          rw [hsm, Matrix.mul_smul, Matrix.smul_mul]
        ext i j; exact congr_fun (congr_fun h i) j }

private lemma hasFDerivAt_matInv {d : ℕ} {A : Fin d → Fin d → ℂ} (hA : IsUnit (Matrix.of A).det) :
    HasFDerivAt (fun M : Fin d → Fin d → ℂ ↦ Matrix.of.symm ((Matrix.of M)⁻¹))
      (matInvDerivCLM A) A := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hof_cont : Continuous (Matrix.of : (Fin d → Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)
  have hadd_cont : Continuous (fun H : Fin d → Fin d → ℂ ↦ Matrix.of (A + H)) :=
    hof_cont.comp (continuous_const.add continuous_id)
  have hdet_open : ∀ᶠ H : Fin d → Fin d → ℂ in 𝓝 0, IsUnit (Matrix.of (A + H)).det :=
    (hadd_cont.matrix_det.continuousAt.eventually
      (isOpen_ne.mem_nhds (by simpa using hA.ne_zero))).mono fun _ hH ↦ Ne.isUnit hH
  have hcont_inv : Tendsto (fun H : Fin d → Fin d → ℂ ↦
      Matrix.of.symm ((Matrix.of (A + H))⁻¹) - Matrix.of.symm ((Matrix.of A)⁻¹))
      (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun H : Fin d → Fin d → ℂ ↦ Matrix.of.symm ((Matrix.of (A + H))⁻¹))
        (𝓝 0) (𝓝 (Matrix.of.symm ((Matrix.of A)⁻¹))) :=
      ((continuous_matrix_of_symm d).continuousAt.tendsto.comp
        (continuousAt_matrix_inv hA).tendsto).comp
        (by simpa using (hadd_cont.continuousAt (x := (0 : Fin d → Fin d → ℂ))).tendsto)
    simpa only [sub_self] using h1.sub_const (Matrix.of.symm ((Matrix.of A)⁻¹))
  set Ainv : Fin d → Fin d → ℂ := Matrix.of.symm ((Matrix.of A)⁻¹)
  set cd : ℝ := (d : ℝ) * (d : ℝ) * ‖Ainv‖ + 1
  have hcd_pos : 0 < cd := by positivity
  have hsmall : ∀ᶠ H : Fin d → Fin d → ℂ in 𝓝 0,
      ‖Matrix.of.symm ((Matrix.of (A + H))⁻¹) - Ainv‖ ≤ ε / cd :=
    (hcont_inv.eventually (Metric.closedBall_mem_nhds 0 (div_pos hε hcd_pos))).mono
      fun H hH ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hH
  refine (hdet_open.and hsmall).mono fun H ⟨hHu, hHbd⟩ ↦ ?_
  have hdiff : (Matrix.of (A + H))⁻¹ - (Matrix.of A)⁻¹ =
      -((Matrix.of (A + H))⁻¹ * Matrix.of H * (Matrix.of A)⁻¹) := by
    have hsub : Matrix.of A - Matrix.of (A + H) = -Matrix.of H := by ext i j; simp
    calc (Matrix.of (A + H))⁻¹ - (Matrix.of A)⁻¹
        = (Matrix.of (A + H))⁻¹ * (Matrix.of A - Matrix.of (A + H)) * (Matrix.of A)⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (Matrix.of (A + H))⁻¹ (Matrix.of A),
            Matrix.mul_nonsing_inv _ hA, Matrix.mul_one, Matrix.nonsing_inv_mul _ hHu, one_mul]
      _ = -((Matrix.of (A + H))⁻¹ * Matrix.of H * (Matrix.of A)⁻¹) := by
          rw [hsub, Matrix.mul_neg, Matrix.neg_mul]
  set D : Fin d → Fin d → ℂ := Matrix.of.symm ((Matrix.of (A + H))⁻¹) - Ainv
  have hrem : Matrix.of.symm ((Matrix.of (A + H))⁻¹) - Ainv - matInvDerivCLM A H =
      -(Matrix.of.symm (Matrix.of D * Matrix.of H * Matrix.of Ainv)) := by
    have hD_of : Matrix.of D = (Matrix.of (A + H))⁻¹ - (Matrix.of A)⁻¹ := rfl
    have hAinv_of : Matrix.of Ainv = (Matrix.of A)⁻¹ := rfl
    have hmat : (Matrix.of (A + H))⁻¹ - (Matrix.of A)⁻¹ -
          (-(Matrix.of A)⁻¹ * Matrix.of H * (Matrix.of A)⁻¹) =
        -(Matrix.of D * Matrix.of H * Matrix.of Ainv) := by
      rw [hdiff, Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add, hD_of, hAinv_of,
        Matrix.sub_mul, Matrix.sub_mul]; abel
    ext i j; exact congr_fun (congr_fun hmat i) j
  rw [hrem, norm_neg]
  calc ‖Matrix.of.symm (Matrix.of D * Matrix.of H * Matrix.of Ainv)‖
      ≤ (d : ℝ) * ‖Matrix.of.symm (Matrix.of D * Matrix.of H)‖ * ‖Ainv‖ := norm_matMul_le _ _
    _ ≤ (d : ℝ) * ((d : ℝ) * ‖D‖ * ‖H‖) * ‖Ainv‖ := by gcongr; exact norm_matMul_le _ _
    _ = ((d : ℝ) * (d : ℝ) * ‖Ainv‖) * ‖D‖ * ‖H‖ := by ring
    _ ≤ cd * (ε / cd) * ‖H‖ := by gcongr; linarith
    _ = ε * ‖H‖ := by field_simp [hcd_pos.ne']

private def matMulBilinCLM (d : ℕ) :
    (Fin d → Fin d → ℂ) →L[ℝ] (Fin d → Fin d → ℂ) →L[ℝ] (Fin d → Fin d → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap
        { toFun := fun B ↦ Matrix.of.symm (Matrix.of A * Matrix.of B)
          map_add' := fun B₁ B₂ ↦ by
            ext i j; simp [Matrix.mul_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r B ↦ by
            ext i j; simp [Matrix.mul_apply, Complex.real_smul, mul_left_comm, Finset.mul_sum] }
      map_add' := fun A₁ A₂ ↦ ContinuousLinearMap.ext fun B ↦ by
        ext i j; simp [Matrix.mul_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r A ↦ ContinuousLinearMap.ext fun B ↦ by
        ext i j; simp [Matrix.mul_apply, Complex.real_smul, mul_assoc, Finset.mul_sum] }

private def cayleyComplexFDerivCLM {d : ℕ} (k : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) :
    ({ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) →L[ℝ] (Fin d → Fin d → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun dk ↦ Matrix.of.symm ((2 : ℂ) •
        ((1 - offDiagSkewHerm k)⁻¹ * offDiagSkewHerm dk * (1 - offDiagSkewHerm k)⁻¹))
      map_add' := fun a b ↦ by
        have h : (2 : ℂ) • ((1 - offDiagSkewHerm k)⁻¹ * offDiagSkewHerm (a + b) *
              (1 - offDiagSkewHerm k)⁻¹) =
            (2 : ℂ) • ((1 - offDiagSkewHerm k)⁻¹ * offDiagSkewHerm a *
              (1 - offDiagSkewHerm k)⁻¹) +
            (2 : ℂ) • ((1 - offDiagSkewHerm k)⁻¹ * offDiagSkewHerm b *
              (1 - offDiagSkewHerm k)⁻¹) := by
          rw [offDiagSkewHerm_add, Matrix.mul_add, Matrix.add_mul, smul_add]
        ext i j; exact congr_fun (congr_fun h i) j
      map_smul' := fun r a ↦ by
        have h : (2 : ℂ) • ((1 - offDiagSkewHerm k)⁻¹ * offDiagSkewHerm (r • a) *
              (1 - offDiagSkewHerm k)⁻¹) =
            r • ((2 : ℂ) • ((1 - offDiagSkewHerm k)⁻¹ * offDiagSkewHerm a *
              (1 - offDiagSkewHerm k)⁻¹)) := by
          rw [offDiagSkewHerm_smul, Matrix.mul_smul, Matrix.smul_mul, smul_comm]
        ext i j; exact congr_fun (congr_fun h i) j }

private lemma hasFDerivAt_cayleyUnitaryComplex_val {d : ℕ}
    (k : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) :
    HasFDerivAt (fun k' ↦ Matrix.of.symm (cayleyUnitaryComplex k').1)
      (cayleyComplexFDerivCLM k) k := by
  let Lskew : ({ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) →L[ℝ] (Fin d → Fin d → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun a ↦ Matrix.of.symm (offDiagSkewHerm a)
        map_add' := fun a b ↦ by ext i j; exact congr_fun (congr_fun (offDiagSkewHerm_add a b) i) j
        map_smul' := fun r a ↦ by
          ext i j; exact congr_fun (congr_fun (offDiagSkewHerm_smul r a) i) j }
  let f1sub : ({ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) → (Fin d → Fin d → ℂ) :=
    fun k' ↦ Matrix.of.symm (1 : Matrix (Fin d) (Fin d) ℂ) - Matrix.of.symm (offDiagSkewHerm k')
  have hf1sub_of (k') : Matrix.of (f1sub k') = 1 - offDiagSkewHerm k' := rfl
  have h1sub : HasFDerivAt f1sub (-Lskew) k := by
    rw [← zero_sub Lskew]
    exact (hasFDerivAt_const (Matrix.of.symm (1 : Matrix (Fin d) (Fin d) ℂ)) k).sub
      Lskew.hasFDerivAt
  have hu : IsUnit (Matrix.of (f1sub k)).det := by
    rw [hf1sub_of k]; exact isUnit_det_one_sub_of_skewHerm (offDiagSkewHerm_conjTranspose k)
  have hinv : HasFDerivAt (fun k' ↦ Matrix.of.symm ((Matrix.of (f1sub k'))⁻¹))
      ((matInvDerivCLM (f1sub k)).comp (-Lskew)) k := (hasFDerivAt_matInv hu).comp k h1sub
  have hcay : HasFDerivAt (fun k' ↦ (2 : ℝ) • Matrix.of.symm ((Matrix.of (f1sub k'))⁻¹) -
        Matrix.of.symm (1 : Matrix (Fin d) (Fin d) ℂ))
      ((2 : ℝ) • ((matInvDerivCLM (f1sub k)).comp (-Lskew))) k :=
    (hinv.const_smul (2 : ℝ)).sub_const _
  have hfun : (fun k' ↦ Matrix.of.symm (cayleyUnitaryComplex k').1) =
      fun k' ↦ (2 : ℝ) • Matrix.of.symm ((Matrix.of (f1sub k'))⁻¹) -
        Matrix.of.symm (1 : Matrix (Fin d) (Fin d) ℂ) := by
    funext k'
    have hmat : (cayleyUnitaryComplex k').1 = (2 : ℝ) • (Matrix.of (f1sub k'))⁻¹ - 1 := by
      rw [hf1sub_of k', cayleyUnitaryComplex_def, cayleyComplex_def]
      ext i j; simp [Complex.real_smul]
    ext i j; exact congr_fun (congr_fun hmat i) j
  have hderiv : cayleyComplexFDerivCLM k =
      (2 : ℝ) • ((matInvDerivCLM (f1sub k)).comp (-Lskew)) := by
    refine ContinuousLinearMap.ext fun dk ↦ ?_
    have hneg : Matrix.of (-Matrix.of.symm (offDiagSkewHerm dk)) = -offDiagSkewHerm dk := rfl
    have hmat : (2 : ℂ) • ((1 - offDiagSkewHerm k)⁻¹ * offDiagSkewHerm dk *
          (1 - offDiagSkewHerm k)⁻¹) =
        (2 : ℝ) • (-(Matrix.of (f1sub k))⁻¹ * Matrix.of (-Matrix.of.symm (offDiagSkewHerm dk)) *
          (Matrix.of (f1sub k))⁻¹) := by
      rw [hf1sub_of k, hneg, Matrix.mul_neg, Matrix.neg_mul]
      ext i j; simp [Complex.real_smul]
    ext i j; exact congr_fun (congr_fun hmat i) j
  rw [hfun, hderiv]; exact hcay

/-- Diagonal derivative factor
`L_x(dx, ω) = (dx, p ↦ Complex.I * ((x p.1.2 - x p.1.1 : ℝ) : ℂ) * ω p)`. -/
def unitaryWeylDiagCLM {d : ℕ} (x : Fin d → ℝ) : SkewHermCoord d →L[ℝ] SkewHermCoord d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (v.1, fun p ↦ Complex.I * ((x p.1.2 - x p.1.1 : ℝ) : ℂ) * v.2 p)
      map_add' := fun _ _ ↦ Prod.ext rfl (funext fun _ ↦ mul_add _ _ _)
      map_smul' := fun r a ↦ Prod.ext rfl (funext fun p ↦ by
        simp only [Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, Complex.real_smul]; ring) }

/-- Definitional expansion of `ProbabilityTheory.unitaryWeylDiagCLM`. -/
theorem unitaryWeylDiagCLM_def {d : ℕ} (x : Fin d → ℝ) (v : SkewHermCoord d) :
    unitaryWeylDiagCLM x v =
      (v.1, fun p ↦ Complex.I * ((x p.1.2 - x p.1.1 : ℝ) : ℂ) * v.2 p) := (rfl)

/-- Exact real determinant of `unitaryWeylDiagCLM x` is the squared Vandermonde product
`∏_{i < j} (x j - x i)^2`. -/
theorem det_unitaryWeylDiagCLM {d : ℕ} (x : Fin d → ℝ) :
    (unitaryWeylDiagCLM x).det =
      ∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (x p.1.2 - x p.1.1) ^ 2 := by
  let L₂ : ({ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) →ₗ[ℝ]
      ({ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) :=
    LinearMap.pi fun p ↦
      (Algebra.lmul ℝ ℂ (Complex.I * ((x p.1.2 - x p.1.1 : ℝ) : ℂ))).comp (LinearMap.proj p)
  have hlin : (unitaryWeylDiagCLM x).toLinearMap = LinearMap.prodMap LinearMap.id L₂ := by
    ext v <;> rfl
  change LinearMap.det (unitaryWeylDiagCLM x).toLinearMap = _
  rw [hlin, LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_pi]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  change Algebra.norm ℝ (Complex.I * ((x p.1.2 - x p.1.1 : ℝ) : ℂ)) = _
  rw [Algebra.norm_complex_apply]; simp [Complex.normSq_apply, sq]

/-- Complex Cayley tangent block linear map
`T_k(dx, dk) = (dx, p ↦ (2 (1 + offDiagSkewHerm k)⁻¹ offDiagSkewHerm dk (1 - K)⁻¹)_{p})`. -/
def cayleyComplexTangentCLM {d : ℕ} (k : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) :
    SkewHermCoord d →L[ℝ] SkewHermCoord d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (v.1, fun p ↦ ((2 : ℂ) • ((1 + offDiagSkewHerm k)⁻¹ *
        offDiagSkewHerm v.2 * (1 - offDiagSkewHerm k)⁻¹)) p.1.1 p.1.2)
      map_add' := fun a b ↦ Prod.ext rfl (funext fun p ↦ by
        simp only [Prod.snd_add, Pi.add_apply, offDiagSkewHerm_add, Matrix.mul_add,
          Matrix.add_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring)
      map_smul' := fun r a ↦ Prod.ext rfl (funext fun p ↦ by
        simp only [Prod.smul_snd, offDiagSkewHerm_smul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.real_smul]
        ring) }

/-- Definitional expansion of `ProbabilityTheory.cayleyComplexTangentCLM`. -/
theorem cayleyComplexTangentCLM_def {d : ℕ}
    (k : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) (v : SkewHermCoord d) :
    cayleyComplexTangentCLM k v =
      (v.1, fun p ↦ ((2 : ℂ) • ((1 + offDiagSkewHerm k)⁻¹ * offDiagSkewHerm v.2 *
        (1 - offDiagSkewHerm k)⁻¹)) p.1.1 p.1.2) := (rfl)

/-- Jacobian determinant factor `det(cayleyComplexTangentCLM k)` coming from the complex
Cayley chart. -/
def cayleyComplexJacDet {d : ℕ} (k : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) : ℝ :=
  (cayleyComplexTangentCLM k).det

/-- Definitional expansion of `ProbabilityTheory.cayleyComplexJacDet`. -/
theorem cayleyComplexJacDet_def {d : ℕ} (k : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) :
    cayleyComplexJacDet k = (cayleyComplexTangentCLM k).det := (rfl)

/-- `cayleyComplexJacDet` is continuous on strict-upper complex coordinates. -/
theorem continuous_cayleyComplexJacDet (d : ℕ) : Continuous (cayleyComplexJacDet (d := d)) := by
  let b := skewHermBasis d
  have hfun : cayleyComplexJacDet (d := d) =
      fun k ↦ (LinearMap.toMatrix b b (cayleyComplexTangentCLM k).toLinearMap).det := by
    funext k; rw [cayleyComplexJacDet_def]
    change LinearMap.det (cayleyComplexTangentCLM k).toLinearMap = _
    exact (LinearMap.det_toMatrix b _).symm
  rw [hfun]
  refine Continuous.matrix_det (continuous_pi fun α ↦ continuous_pi fun β ↦ ?_)
  have hK_cont : Continuous (fun k : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ ↦
      offDiagSkewHerm k) :=
    (LinearMap.toContinuousLinearMap
      { toFun := offDiagSkewHerm, map_add' := offDiagSkewHerm_add,
        map_smul' := offDiagSkewHerm_smul }).continuous
  have hinv_sub : Continuous (fun k : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ ↦
      (1 - offDiagSkewHerm k)⁻¹) := continuous_iff_continuousAt.mpr fun k ↦
    ContinuousAt.comp (g := fun M : Matrix (Fin d) (Fin d) ℂ ↦ M⁻¹)
      (f := fun k' ↦ 1 - offDiagSkewHerm k')
      (continuousAt_matrix_inv (isUnit_det_one_sub_of_skewHerm (offDiagSkewHerm_conjTranspose k)))
      (continuous_const.sub hK_cont).continuousAt
  have hinv_add : Continuous (fun k : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ ↦
      (1 + offDiagSkewHerm k)⁻¹) := continuous_iff_continuousAt.mpr fun k ↦
    ContinuousAt.comp (g := fun M : Matrix (Fin d) (Fin d) ℂ ↦ M⁻¹)
      (f := fun k' ↦ 1 + offDiagSkewHerm k')
      (continuousAt_matrix_inv (isUnit_det_one_add_of_skewHerm (offDiagSkewHerm_conjTranspose k)))
      (continuous_const.add hK_cont).continuousAt
  cases α with
  | inl i =>
    have hc : (fun k ↦ LinearMap.toMatrix b b (cayleyComplexTangentCLM k).toLinearMap
        (Sum.inl i) β) = fun _ ↦ (b β).1 i := by
      funext k; rw [LinearMap.toMatrix_apply, skewHermBasis_repr_apply, Sum.elim_inl,
        ContinuousLinearMap.coe_coe, cayleyComplexTangentCLM_def]
    rw [hc]; exact continuous_const
  | inr pk =>
    rcases pk with ⟨p, m⟩
    have hmul : Continuous (fun k : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ ↦
        ((1 + offDiagSkewHerm k)⁻¹ * offDiagSkewHerm (b β).2 *
          (1 - offDiagSkewHerm k)⁻¹) p.1.1 p.1.2) :=
      (continuous_apply p.1.2).comp ((continuous_apply p.1.1).comp
        ((continuous_matrix_of_symm d).comp ((hinv_add.mul continuous_const).mul hinv_sub)))
    have hc : (fun k ↦ LinearMap.toMatrix b b (cayleyComplexTangentCLM k).toLinearMap
        (Sum.inr (p, m)) β) =
        fun k ↦ 2 * Complex.basisOneI.repr (((1 + offDiagSkewHerm k)⁻¹ *
          offDiagSkewHerm (b β).2 * (1 - offDiagSkewHerm k)⁻¹) p.1.1 p.1.2) m := by
      funext k; rw [LinearMap.toMatrix_apply, skewHermBasis_repr_apply, Sum.elim_inr,
        ContinuousLinearMap.coe_coe, cayleyComplexTangentCLM_def]
      change Complex.basisOneI.repr (2 * _) m = _
      fin_cases m <;> simp [Complex.coe_basisOneI_repr]
    rw [hc]; refine continuous_const.mul ?_
    fin_cases m
    · exact Complex.continuous_re.comp hmul
    · exact Complex.continuous_im.comp hmul

/-- At `k = 0`, `cayleyComplexJacDet 0 = 2 ^ (d * (d - 1))`. -/
theorem cayleyComplexJacDet_zero (d : ℕ) :
    cayleyComplexJacDet (0 : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) = 2 ^ (d * (d - 1)) := by
  have hskew0 : offDiagSkewHerm (0 : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) = 0 := by
    ext i j; simp [offDiagSkewHerm_def, skewHermOfCoord_def]
  have hlin : (cayleyComplexTangentCLM (0 : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ)).toLinearMap =
      LinearMap.prodMap LinearMap.id ((2 : ℝ) • LinearMap.id) := by
    refine LinearMap.ext fun ⟨dx, dk⟩ ↦ Prod.ext rfl (funext fun p ↦ ?_)
    change ((2 : ℂ) • ((1 + offDiagSkewHerm (0 : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ))⁻¹ *
      offDiagSkewHerm dk * (1 - offDiagSkewHerm (0 : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ))⁻¹))
        p.1.1 p.1.2 = (2 : ℝ) • dk p
    rw [hskew0, add_zero, sub_zero, inv_one, Matrix.one_mul, Matrix.mul_one]
    simp [offDiagSkewHerm_def, skewHermOfCoord_def, p.2.ne, p.2, Complex.real_smul]
  rw [cayleyComplexJacDet_def]
  change LinearMap.det (cayleyComplexTangentCLM 0).toLinearMap = _
  rw [hlin, LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_smul,
    LinearMap.det_id, mul_one, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Complex.finrank_real_complex, mul_comm _ 2, two_mul_card_strictUpperFin]

/-- At `k = 0`, `cayleyComplexJacDet 0 > 0`. -/
theorem cayleyComplexJacDet_zero_pos (d : ℕ) :
    0 < cayleyComplexJacDet (0 : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ) := by
  rw [cayleyComplexJacDet_zero]; positivity

/-- Factored Fréchet derivative of `unitaryWeylChart U` at `(x, k)`:
`DΦ_U(x, k) = Ad_{U Q(k)} ∘ L_x ∘ T_k`. -/
def unitaryWeylChartFDeriv {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (xk : SkewHermCoord d) :
    SkewHermCoord d →L[ℝ] SkewHermCoord d :=
  (adSkewCLM (U * cayleyUnitaryComplex xk.2)).comp
    ((unitaryWeylDiagCLM xk.1).comp (cayleyComplexTangentCLM xk.2))

/-- Definitional expansion of `ProbabilityTheory.unitaryWeylChartFDeriv`. -/
theorem unitaryWeylChartFDeriv_def {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (xk : SkewHermCoord d) :
    unitaryWeylChartFDeriv U xk = (adSkewCLM (U * cayleyUnitaryComplex xk.2)).comp
      ((unitaryWeylDiagCLM xk.1).comp (cayleyComplexTangentCLM xk.2)) := (rfl)

/-- `unitaryWeylChart U` has Fréchet derivative `unitaryWeylChartFDeriv U xk` at every point
`xk`. -/
theorem hasFDerivAt_unitaryWeylChart {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (xk : SkewHermCoord d) : HasFDerivAt (unitaryWeylChart U) (unitaryWeylChartFDeriv U xk) xk := by
  have heq_fun : unitaryWeylChart U = fun p ↦ adSkewCLM U (unitaryWeylChart 1 p) :=
    funext (unitaryWeylChart_eq_adSkewCLM U)
  suffices h1 : HasFDerivAt (unitaryWeylChart 1) (unitaryWeylChartFDeriv 1 xk) xk by
    have hder : unitaryWeylChartFDeriv U xk = (adSkewCLM U).comp (unitaryWeylChartFDeriv 1 xk) :=
      ContinuousLinearMap.ext fun v ↦ by
        simp only [unitaryWeylChartFDeriv_def, ContinuousLinearMap.comp_apply, one_mul,
          adSkewCLM_mul]
    rw [heq_fun, hder]; exact (adSkewCLM U).hasFDerivAt.comp xk h1
  let Q := cayleyUnitaryComplex xk.2; let K := offDiagSkewHerm xk.2
  have hK : Kᴴ = -K := offDiagSkewHerm_conjTranspose xk.2
  let Lskew : (Fin d → Fin d → ℂ) →L[ℝ] SkewHermCoord d := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ coordOfSkewHerm (Matrix.of M)
      map_add' := fun A B ↦ Prod.ext (funext fun i ↦ by simp [coordOfSkewHerm_def])
        (funext fun p ↦ by simp [coordOfSkewHerm_def])
      map_smul' := fun r A ↦ Prod.ext
        (funext fun i ↦ by simp [coordOfSkewHerm_def, Complex.real_smul])
        (funext fun p ↦ by simp [coordOfSkewHerm_def, Complex.real_smul]) }
  let Ldiag : (Fin d → ℝ) →L[ℝ] (Fin d → Fin d → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ Matrix.of.symm (Matrix.diagonal fun i ↦ (a i : ℂ) * Complex.I)
      map_add' := fun a b ↦ by
        ext i j; by_cases hij : i = j
        · subst hij; simp; ring
        · simp [hij]
      map_smul' := fun r a ↦ by
        ext i j; by_cases hij : i = j
        · subst hij; simp [Complex.real_smul]; ring
        · simp [hij] }
  let Lct : (Fin d → Fin d → ℂ) →L[ℝ] (Fin d → Fin d → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ Matrix.of.symm ((Matrix.of A)ᴴ)
      map_add' := fun A B ↦ by ext i j; simp [Matrix.conjTranspose_apply]
      map_smul' := fun r A ↦ by ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul] }
  have hQ : HasFDerivAt (fun p : SkewHermCoord d ↦ Matrix.of.symm (cayleyUnitaryComplex p.2).1)
      ((cayleyComplexFDerivCLM xk.2).comp (ContinuousLinearMap.snd ℝ _ _)) xk :=
    (hasFDerivAt_cayleyUnitaryComplex_val xk.2).comp xk hasFDerivAt_snd
  have hD : HasFDerivAt
      (fun p : SkewHermCoord d ↦ Matrix.of.symm (Matrix.diagonal fun i ↦ (p.1 i : ℂ) * Complex.I))
      (Ldiag.comp (ContinuousLinearMap.fst ℝ _ _)) xk := Ldiag.hasFDerivAt.comp xk hasFDerivAt_fst
  have hQh : HasFDerivAt (fun p : SkewHermCoord d ↦ Matrix.of.symm (cayleyUnitaryComplex p.2).1ᴴ)
      (Lct.comp ((cayleyComplexFDerivCLM xk.2).comp (ContinuousLinearMap.snd ℝ _ _))) xk :=
    Lct.hasFDerivAt.comp xk hQ
  have hW1 := Lskew.hasFDerivAt.comp xk
    (((matMulBilinCLM d).hasFDerivAt.comp xk (((matMulBilinCLM d).hasFDerivAt.comp xk hQ).clm_apply
      hD)).clm_apply hQh)
  have hW1_fun : unitaryWeylChart 1 = fun p ↦ Lskew
      (((matMulBilinCLM d) (((matMulBilinCLM d) (Matrix.of.symm (cayleyUnitaryComplex p.2).1))
          (Matrix.of.symm (Matrix.diagonal fun i ↦ (p.1 i : ℂ) * Complex.I))))
        (Matrix.of.symm (cayleyUnitaryComplex p.2).1ᴴ)) := by
    funext p; rw [unitaryWeylChart_def]
    simp only [one_mul, Lskew, matMulBilinCLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply]
  rw [hW1_fun]
  refine hW1.congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dk⟩ ↦ ?_)
  simp only [unitaryWeylChartFDeriv_def, one_mul, ContinuousLinearMap.comp_apply,
    add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', adSkewCLM_def, unitaryWeylDiagCLM_def,
    cayleyComplexTangentCLM_def, Lskew, Ldiag, Lct, matMulBilinCLM, cayleyComplexFDerivCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply]
  set dQ := (2 : ℂ) • ((1 - K)⁻¹ * offDiagSkewHerm dk * (1 - K)⁻¹)
  set Ω := (2 : ℂ) • ((1 + K)⁻¹ * offDiagSkewHerm dk * (1 - K)⁻¹)
  have hQΩ : Q.1 * Ω = dQ := by
    rw [show Q.1 = cayleyComplex K from cayleyUnitaryComplex_def xk.2, cayleyComplex_eq_inv_mul hK]
    simp only [Ω, dQ, Matrix.mul_smul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1 + K),
      Matrix.mul_nonsing_inv _ (isUnit_det_one_add_of_skewHerm hK), one_mul]
  have hΩ_skew : Ωᴴ = -Ω := by
    have ht_inv_sub : ((1 - K)⁻¹)ᴴ = (1 + K)⁻¹ := by
      have ht : (1 - K)ᴴ = 1 + K := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hK, sub_neg_eq_add]
      have hu2 := isUnit_det_one_add_of_skewHerm hK
      have hmul : (1 + K) * ((1 - K)⁻¹)ᴴ = 1 := by
        rw [← ht, ← Matrix.conjTranspose_mul,
          Matrix.nonsing_inv_mul _ (isUnit_det_one_sub_of_skewHerm hK), Matrix.conjTranspose_one]
      calc ((1 - K)⁻¹)ᴴ = (1 + K)⁻¹ * ((1 + K) * ((1 - K)⁻¹)ᴴ) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu2, one_mul]
        _ = (1 + K)⁻¹ := by rw [hmul, Matrix.mul_one]
    have ht_inv_add : ((1 + K)⁻¹)ᴴ = (1 - K)⁻¹ := by
      have ht : (1 + K)ᴴ = 1 - K := by
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hK, sub_eq_add_neg]
      have hu1 := isUnit_det_one_sub_of_skewHerm hK
      have hmul : (1 - K) * ((1 + K)⁻¹)ᴴ = 1 := by
        rw [← ht, ← Matrix.conjTranspose_mul,
          Matrix.nonsing_inv_mul _ (isUnit_det_one_add_of_skewHerm hK), Matrix.conjTranspose_one]
      calc ((1 + K)⁻¹)ᴴ = (1 - K)⁻¹ * ((1 - K) * ((1 + K)⁻¹)ᴴ) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu1, one_mul]
        _ = (1 - K)⁻¹ := by rw [hmul, Matrix.mul_one]
    simp only [Ω, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, ht_inv_sub, ht_inv_add,
      offDiagSkewHerm_conjTranspose, Matrix.mul_neg, Matrix.neg_mul, smul_neg, Matrix.mul_assoc]
    congr 1; simp
  set Dx := Matrix.diagonal fun i ↦ (xk.1 i : ℂ) * Complex.I
  set Ddx := Matrix.diagonal fun i ↦ (dx i : ℂ) * Complex.I
  have hmid : skewHermOfCoord
      (dx, fun p ↦ Complex.I * ((xk.1 p.1.2 - xk.1 p.1.1 : ℝ) : ℂ) * Ω p.1.1 p.1.2) =
      Ddx + Ω * Dx - Dx * Ω := by
    have hRHS_skew : (Ddx + Ω * Dx - Dx * Ω)ᴴ = -(Ddx + Ω * Dx - Dx * Ω) := by
      have hdiag_skew (a : Fin d → ℝ) :
          (Matrix.diagonal fun i ↦ (a i : ℂ) * Complex.I)ᴴ =
          -(Matrix.diagonal fun i ↦ (a i : ℂ) * Complex.I) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [Complex.conj_ofReal, Complex.conj_I]
        · simp [hij, Ne.symm hij]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, hdiag_skew dx,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hdiag_skew xk.1, hΩ_skew]
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]; abel
    rw [← skewHermOfCoord_coordOfSkewHerm hRHS_skew]; congr 1
    refine Prod.ext (funext fun i ↦ by simp [coordOfSkewHerm_def, Ddx, Dx]; ring) (funext fun p ↦ by
      simp only [coordOfSkewHerm_def, Matrix.sub_apply, Matrix.add_apply, Ddx, Dx,
        Matrix.diagonal_apply, p.2.ne, ↓reduceIte, Matrix.mul_diagonal, Matrix.diagonal_mul,
        zero_add, Complex.ofReal_sub]; ring)
  have hmat_eq : Q.1 * skewHermOfCoord
      (dx, fun p ↦ Complex.I * ((xk.1 p.1.2 - xk.1 p.1.1 : ℝ) : ℂ) * Ω p.1.1 p.1.2) * Q.1ᴴ =
      (dQ * Dx + Q.1 * Ddx) * Q.1ᴴ + Q.1 * (Dx * dQᴴ) := by
    have hdQh : dQᴴ = -Ω * Q.1ᴴ := by
      rw [← hQΩ, Matrix.conjTranspose_mul, hΩ_skew, Matrix.neg_mul]
    rw [hmid, hdQh, ← Matrix.mul_assoc Q.1 Dx (-Ω * Q.1ᴴ)]
    calc Q.1 * (Ddx + Ω * Dx - Dx * Ω) * Q.1ᴴ
        = Q.1 * Ddx * Q.1ᴴ + (Q.1 * Ω) * Dx * Q.1ᴴ - Q.1 * Dx * (Ω * Q.1ᴴ) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_assoc]
      _ = (dQ * Dx + Q.1 * Ddx) * Q.1ᴴ + Q.1 * Dx * (-Ω * Q.1ᴴ) := by
          rw [hQΩ, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg]; abel
  refine congr_arg coordOfSkewHerm ?_
  have hof_add (A B : Fin d → Fin d → ℂ) : Matrix.of (A + B) = Matrix.of A + Matrix.of B := rfl
  simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, hof_add, Equiv.apply_symm_apply]
  change (Q.1 * Dx) * dQᴴ + (Q.1 * Ddx + dQ * Dx) * Q.1ᴴ =
    Q.1 * skewHermOfCoord
      (dx, fun p ↦ Complex.I * ((xk.1 p.1.2 - xk.1 p.1.1 : ℝ) : ℂ) * Ω p.1.1 p.1.2) * Q.1ᴴ
  rw [add_comm ((Q.1 * Dx) * dQᴴ), add_comm (Q.1 * Ddx), Matrix.mul_assoc Q.1 Dx dQᴴ]
  exact hmat_eq.symm

/-- Exact factored Jacobian determinant `|(DΦ_U(x, k)).det|`. -/
theorem abs_det_unitaryWeylChartFDeriv {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (xk : SkewHermCoord d) :
    |(unitaryWeylChartFDeriv U xk).det| = |cayleyComplexJacDet xk.2| *
      ∏ p : {ij : Fin d × Fin d // ij.1 < ij.2}, (xk.1 p.1.2 - xk.1 p.1.1) ^ 2 := by
  rw [unitaryWeylChartFDeriv_def]
  change |LinearMap.det ((adSkewCLM (U * cayleyUnitaryComplex xk.2)).toLinearMap.comp
    ((unitaryWeylDiagCLM xk.1).toLinearMap.comp (cayleyComplexTangentCLM xk.2).toLinearMap))| = _
  rw [LinearMap.det_comp, LinearMap.det_comp, abs_mul, abs_mul]
  change |(adSkewCLM (U * cayleyUnitaryComplex xk.2)).det| *
    (|(unitaryWeylDiagCLM xk.1).det| * |(cayleyComplexTangentCLM xk.2).det|) = _
  rw [abs_det_adSkewCLM, one_mul, det_unitaryWeylDiagCLM, ← cayleyComplexJacDet_def, mul_comm]
  congr 1; exact abs_of_nonneg (Finset.prod_nonneg fun p _ ↦ sq_nonneg _)

/-! ### Open identity neighborhood in `U(d)` inside `T * (C(complexCayleyBall d))⁻¹` -/

/-- Open neighborhood of the identity in `U(d)` on which `‖(U - 1) i j‖ < (100 * (d + 1)^4)⁻¹`
for all entries `(i, j)`. -/
def unitaryCayleyOpenNbhd (d : ℕ) : Set (Matrix.unitaryGroup (Fin d) ℂ) :=
  {U | ∀ i j : Fin d, ‖(U.1 - 1) i j‖ < (100 * ((d : ℝ) + 1) ^ 4)⁻¹}

/-- Definitional expansion of `ProbabilityTheory.unitaryCayleyOpenNbhd`. -/
theorem unitaryCayleyOpenNbhd_def (d : ℕ) :
    unitaryCayleyOpenNbhd d =
      {U | ∀ i j : Fin d, ‖(U.1 - 1) i j‖ < (100 * ((d : ℝ) + 1) ^ 4)⁻¹} := (rfl)

/-- Membership characterization for `ProbabilityTheory.unitaryCayleyOpenNbhd`. -/
@[simp, grind =]
theorem mem_unitaryCayleyOpenNbhd_iff {d : ℕ} {U : Matrix.unitaryGroup (Fin d) ℂ} :
    U ∈ unitaryCayleyOpenNbhd d ↔ ∀ i j : Fin d, ‖(U.1 - 1) i j‖ < (100 * ((d : ℝ) + 1) ^ 4)⁻¹ :=
  Iff.rfl

/-- `unitaryCayleyOpenNbhd d` is open in `U(d)`. -/
theorem isOpen_unitaryCayleyOpenNbhd (d : ℕ) : IsOpen (unitaryCayleyOpenNbhd d) := by
  have heq : unitaryCayleyOpenNbhd d = ⋂ p : Fin d × Fin d,
      {U : Matrix.unitaryGroup (Fin d) ℂ |
        ‖(U.1 - 1) p.1 p.2‖ < (100 * ((d : ℝ) + 1) ^ 4)⁻¹} := by
    ext U; simp [unitaryCayleyOpenNbhd_def]
  rw [heq]
  refine isOpen_iInter_of_finite fun p ↦ isOpen_lt ?_ continuous_const
  exact continuous_norm.comp ((continuous_apply p.2).comp ((continuous_apply p.1).comp
    ((continuous_matrix_of_symm d).comp (continuous_subtype_val.sub continuous_const))))

/-- `1 ∈ unitaryCayleyOpenNbhd d`. -/
theorem one_mem_unitaryCayleyOpenNbhd (d : ℕ) :
    (1 : Matrix.unitaryGroup (Fin d) ℂ) ∈ unitaryCayleyOpenNbhd d := fun i j ↦ by
  change ‖((1 : Matrix (Fin d) (Fin d) ℂ) - 1) i j‖ < _
  simp only [Matrix.sub_apply, sub_self, norm_zero]; positivity

/-- `unitaryCayleyOpenNbhd d` is symmetric under group inversion in `U(d)`. -/
theorem inv_mem_unitaryCayleyOpenNbhd_iff {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    U⁻¹ ∈ unitaryCayleyOpenNbhd d ↔ U ∈ unitaryCayleyOpenNbhd d := by
  have himp (R : Matrix.unitaryGroup (Fin d) ℂ) (hR : R ∈ unitaryCayleyOpenNbhd d) :
      R⁻¹ ∈ unitaryCayleyOpenNbhd d := fun i j ↦ by
    have hinv_val : (R⁻¹).1 = R.1ᴴ := Matrix.star_eq_conjTranspose R.1
    rw [hinv_val]
    have heq : (R.1ᴴ - 1) i j = star ((R.1 - 1) j i) := by
      by_cases hij : i = j
      · subst hij; simp [Matrix.conjTranspose_apply]
      · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
    rw [heq, norm_star]; exact hR j i
  exact ⟨fun h ↦ by simpa using himp U⁻¹ h, himp U⟩

private abbrev matNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ := ‖Matrix.of.symm M‖

private lemma matNorm_add_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    matNorm (A + B) ≤ matNorm A + matNorm B := norm_add_le _ _

private lemma matNorm_sub_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    matNorm (A - B) ≤ matNorm A + matNorm B := norm_sub_le _ _

private lemma matNorm_mul_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    matNorm (A * B) ≤ (d : ℝ) * matNorm A * matNorm B :=
  norm_matMul_le (Matrix.of.symm A) (Matrix.of.symm B)

private lemma matNorm_mul3_le {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℂ) :
    matNorm (A * B * C) ≤ (d : ℝ) ^ 2 * matNorm A * matNorm B * matNorm C := by
  calc matNorm (A * B * C) ≤ (d : ℝ) * matNorm (A * B) * matNorm C := matNorm_mul_le _ _
    _ ≤ (d : ℝ) * ((d : ℝ) * matNorm A * matNorm B) * matNorm C := by
        gcongr; exact matNorm_mul_le _ _
    _ = (d : ℝ) ^ 2 * matNorm A * matNorm B * matNorm C := by ring

private lemma matNorm_entry_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    ‖M i j‖ ≤ matNorm M :=
  (norm_le_pi_norm (Matrix.of.symm M i) j).trans (norm_le_pi_norm (Matrix.of.symm M) i)

private lemma matNorm_one_le {d : ℕ} : matNorm (1 : Matrix (Fin d) (Fin d) ℂ) ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i
  rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro j
  change ‖(1 : Matrix (Fin d) (Fin d) ℂ) i j‖ ≤ 1
  rw [Matrix.one_apply]; split_ifs <;> norm_num

private lemma isUnit_det_one_add_of_matNorm_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : (d : ℝ) * matNorm M ≤ 1 / 2) : IsUnit (1 + M).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  have h0 : (1 + M) *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
  have hMv : v - w = -(M *ᵥ (v - w)) := by
    have : (v - w) + M *ᵥ (v - w) = 0 := by simpa [Matrix.add_mulVec, Matrix.one_mulVec] using h0
    exact eq_neg_of_add_eq_zero_left this
  have hnorm : ‖v - w‖ ≤ (1 / 2 : ℝ) * ‖v - w‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i; conv_lhs => rw [hMv]
    calc ‖(-(M *ᵥ (v - w))) i‖ = ‖∑ j : Fin d, M i j * (v - w) j‖ := by
          rw [Pi.neg_apply, norm_neg]; simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : Fin d, ‖M i j‖ * ‖(v - w) j‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
      _ ≤ ∑ _j : Fin d, matNorm M * ‖v - w‖ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul (matNorm_entry_le M i j) (norm_le_pi_norm (v - w) j) (norm_nonneg _)
            (norm_nonneg _)
      _ = ((d : ℝ) * matNorm M) * ‖v - w‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      _ ≤ (1 / 2 : ℝ) * ‖v - w‖ := mul_le_mul_of_nonneg_right hM (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))

private lemma matNorm_one_add_inv_le_two {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : (d : ℝ) * matNorm M ≤ 1 / 2) : matNorm ((1 + M)⁻¹) ≤ 2 := by
  have hu := isUnit_det_one_add_of_matNorm_le hM
  have hrel : (1 + M)⁻¹ = 1 - M * (1 + M)⁻¹ := by
    have hmul : (1 + M) * (1 + M)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
    rw [Matrix.add_mul, Matrix.one_mul] at hmul; exact eq_sub_of_add_eq hmul
  have hle : matNorm ((1 + M)⁻¹) ≤ 1 + (1 / 2 : ℝ) * matNorm ((1 + M)⁻¹) := by
    calc matNorm ((1 + M)⁻¹) = matNorm (1 - M * (1 + M)⁻¹) := by conv_lhs => rw [hrel]
      _ ≤ matNorm (1 : Matrix (Fin d) (Fin d) ℂ) + matNorm (M * (1 + M)⁻¹) := norm_sub_le _ _
      _ ≤ 1 + (d : ℝ) * matNorm M * matNorm ((1 + M)⁻¹) :=
          add_le_add matNorm_one_le (matNorm_mul_le M _)
      _ ≤ 1 + (1 / 2 : ℝ) * matNorm ((1 + M)⁻¹) :=
          add_le_add_right (mul_le_mul_of_nonneg_right hM (norm_nonneg _)) 1
  linarith

private lemma matNorm_half_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    matNorm ((2 : ℂ)⁻¹ • A) = (1 / 2 : ℝ) * matNorm A := by
  have heq : Matrix.of.symm ((2 : ℂ)⁻¹ • A) = (1 / 2 : ℝ) • Matrix.of.symm A := by
    ext i j; simp [Complex.real_smul]
  change ‖Matrix.of.symm ((2 : ℂ)⁻¹ • A)‖ = _
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private lemma diagCayley_contraction {d : ℕ} {W : Matrix.unitaryGroup (Fin d) ℂ}
    (hW : W ∈ unitaryCayleyOpenNbhd d) :
    ∃ (t : TauCeti.unitaryTorus (Fin d)) (k : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ),
      k ∈ complexCayleyBall d ∧ W * t.1 = cayleyUnitaryComplex k := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, 0, zero_mem_complexCayleyBall 0, Subtype.ext (by ext i; exact i.elim0)⟩
  · set δ : ℝ := (100 * ((d : ℝ) + 1) ^ 4)⁻¹
    set ρ : ℝ := (4 * ((d : ℝ) + 1))⁻¹
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hδ_pos : 0 < δ := by positivity
    have hρ_pos : 0 < ρ := by positivity
    have hd_le : (d : ℝ) ≤ (d : ℝ) + 1 := by linarith
    have hd1_ge1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
    have hd_pow (m : ℕ) (hm : m ≤ 4) : (d : ℝ) ^ m * δ ≤ 1 / 100 := by
      have hm1 : (d : ℝ) ^ m ≤ ((d : ℝ) + 1) ^ 4 :=
        (pow_le_pow_left₀ hd_pos.le hd_le m).trans (pow_le_pow_right₀ hd1_ge1 hm)
      calc (d : ℝ) ^ m * δ ≤ ((d : ℝ) + 1) ^ 4 * (100 * ((d : ℝ) + 1) ^ 4)⁻¹ :=
            mul_le_mul_of_nonneg_right hm1 hδ_pos.le
        _ = 1 / 100 := by field_simp
    set E : Matrix (Fin d) (Fin d) ℂ := W.1 - 1
    have hE_norm : matNorm E ≤ δ := by
      rw [pi_norm_le_iff_of_nonneg hδ_pos.le]; intro i
      rw [pi_norm_le_iff_of_nonneg hδ_pos.le]; intro j; exact (hW i j).le
    let Smat (s : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.diagonal fun j ↦ (s j : ℂ) * Complex.I
    have hS_skew (s : Fin d → ℝ) : (Smat s)ᴴ = -Smat s := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Smat, Complex.conj_ofReal, Complex.conj_I]
      · simp [Smat, hij, Ne.symm hij]
    have hS_norm (s : Fin d → ℝ) : matNorm (Smat s) ≤ ‖s‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg s)]; intro i
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg s)]; intro j
      change ‖Smat s i j‖ ≤ ‖s‖
      by_cases hij : i = j
      · subst hij; simpa [Smat] using norm_le_pi_norm s i
      · simp [Smat, hij]
    have h1S_norm (s : Fin d → ℝ) (hs : s ∈ Metric.closedBall 0 ρ) : matNorm (1 - Smat s) ≤ 2 ∧
        matNorm (1 + Smat s) ≤ 2 := by
      have hs_le : ‖s‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hs
      have hρ_le : ρ ≤ 1 := by simp only [ρ]; rw [inv_le_one_iff₀]; right; linarith
      have hsub : matNorm (1 - Smat s) ≤ matNorm (1 : Matrix (Fin d) (Fin d) ℂ) +
          matNorm (Smat s) := norm_sub_le _ _
      have hadd : matNorm (1 + Smat s) ≤ matNorm (1 : Matrix (Fin d) (Fin d) ℂ) +
          matNorm (Smat s) := norm_add_le _ _
      exact ⟨hsub.trans (by linarith [matNorm_one_le (d := d), hS_norm s]),
        hadd.trans (by linarith [matNorm_one_le (d := d), hS_norm s])⟩
    let tOf (s : Fin d → ℝ) : Matrix.unitaryGroup (Fin d) ℂ :=
      ⟨cayleyComplex (Smat s), cayleyComplex_mem_unitaryGroup (hS_skew s)⟩
    have htOf_torus (s : Fin d → ℝ) : tOf s ∈ TauCeti.unitaryTorus (Fin d) := by
      rw [TauCeti.mem_unitaryTorus_iff]; intro i j hij
      change cayleyComplex (Smat s) i j = 0; rw [cayleyComplex_eq_mul_inv (hS_skew s)]
      have h1add : 1 + Smat s = Matrix.diagonal (fun l ↦ 1 + (s l : ℂ) * Complex.I) := by
        ext a b; by_cases hab : a = b <;> simp [Smat, hab]
      have h1sub_inv : (1 - Smat s)⁻¹ =
          Matrix.diagonal (fun l ↦ (1 - (s l : ℂ) * Complex.I)⁻¹) := by
        have h1sub : 1 - Smat s = Matrix.diagonal (fun l ↦ 1 - (s l : ℂ) * Complex.I) := by
          ext a b; by_cases hab : a = b <;> simp [Smat, hab]
        have hmul : (1 - Smat s) * Matrix.diagonal (fun l ↦ (1 - (s l : ℂ) * Complex.I)⁻¹) =
            1 := by
          rw [h1sub, Matrix.diagonal_mul_diagonal]; ext a b
          by_cases hab : a = b
          · subst hab; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
            exact mul_inv_cancel₀ fun h0 ↦ by simpa using congr_arg Complex.re h0
          · simp [hab]
        have hu := isUnit_det_one_sub_of_skewHerm (hS_skew s)
        calc (1 - Smat s)⁻¹ = (1 - Smat s)⁻¹ * ((1 - Smat s) *
              Matrix.diagonal (fun l ↦ (1 - (s l : ℂ) * Complex.I)⁻¹)) := by
                rw [hmul, Matrix.mul_one]
          _ = Matrix.diagonal (fun l ↦ (1 - (s l : ℂ) * Complex.I)⁻¹) := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
      rw [h1add, h1sub_inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ hij]
    let Mmat (s : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ := (2 : ℂ)⁻¹ • (E * (1 + Smat s))
    have hM_norm (s : Fin d → ℝ) (hs : s ∈ Metric.closedBall 0 ρ) :
        matNorm (Mmat s) ≤ (d : ℝ) * δ := by
      have h1 : matNorm (E * (1 + Smat s)) ≤ (d : ℝ) * δ * 2 := (matNorm_mul_le E _).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hE_norm hd_pos.le) (h1S_norm s hs).2
          (norm_nonneg _) (by positivity))
      rw [show Mmat s = (2 : ℂ)⁻¹ • (E * (1 + Smat s)) from rfl, matNorm_half_smul]; linarith
    have hM_small (s : Fin d → ℝ) (hs : s ∈ Metric.closedBall 0 ρ) :
        (d : ℝ) * matNorm (Mmat s) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (hM_norm s hs) hd_pos.le).trans
        (by have := hd_pow 2 (by norm_num); linarith)
    have hK_formula (s : Fin d → ℝ) (hs : s ∈ Metric.closedBall 0 ρ) :
        (1 + (W * tOf s).1).det ≠ 0 ∧
        Smat s - invCayleyComplex (W * tOf s).1 = -(1 - Smat s) * Mmat s * (1 + Mmat s)⁻¹ := by
      have h1S := isUnit_det_one_sub_of_skewHerm (hS_skew s)
      have huM := isUnit_det_one_add_of_matNorm_le (hM_small s hs)
      have ht1 : (tOf s).1 + 1 = (2 : ℂ) • (1 - Smat s)⁻¹ := by
        change cayleyComplex (Smat s) + 1 = _; rw [cayleyComplex_def]; abel
      have ht_add : 1 + (W * tOf s).1 = (2 : ℂ) • ((1 + Mmat s) * (1 - Smat s)⁻¹) := by
        change 1 + W.1 * (tOf s).1 = _
        have hWsplit : W.1 = 1 + E := by simp [E]
        have hEt : E * (tOf s).1 = (2 : ℂ) • (Mmat s * (1 - Smat s)⁻¹) := by
          change E * cayleyComplex (Smat s) = _
          rw [cayleyComplex_eq_mul_inv (hS_skew s), ← Matrix.mul_assoc]
          simp only [Mmat, Matrix.smul_mul, smul_smul]
          rw [show (2 : ℂ) * (2 : ℂ)⁻¹ = 1 by norm_num, one_smul]
        calc 1 + W.1 * (tOf s).1 = ((tOf s).1 + 1) + E * (tOf s).1 := by
              rw [hWsplit, Matrix.add_mul, one_mul]; abel
          _ = (2 : ℂ) • (1 - Smat s)⁻¹ + (2 : ℂ) • (Mmat s * (1 - Smat s)⁻¹) := by rw [ht1, hEt]
          _ = (2 : ℂ) • ((1 + Mmat s) * (1 - Smat s)⁻¹) := by
              rw [← smul_add, Matrix.add_mul, one_mul]
      have hWt_det : (1 + (W * tOf s).1).det ≠ 0 := by
        rw [ht_add, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul]
        have huSinv : ((1 - Smat s)⁻¹).det ≠ 0 := fun h0 ↦ by
          have := Matrix.det_mul (1 - Smat s) (1 - Smat s)⁻¹
          rw [Matrix.mul_nonsing_inv _ h1S, Matrix.det_one, h0, mul_zero] at this
          exact one_ne_zero this
        exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (mul_ne_zero huM.ne_zero huSinv)
      have hu_sum : IsUnit ((W * tOf s).1 + 1).det := by rw [add_comm]; exact Ne.isUnit hWt_det
      have hWt_inv : ((W * tOf s).1 + 1)⁻¹ = (2 : ℂ)⁻¹ • ((1 - Smat s) * (1 + Mmat s)⁻¹) := by
        have hmul : ((W * tOf s).1 + 1) * ((2 : ℂ)⁻¹ • ((1 - Smat s) * (1 + Mmat s)⁻¹)) = 1 := by
          rw [add_comm, ht_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            mul_inv_cancel₀ two_ne_zero, one_smul, Matrix.mul_assoc,
            ← Matrix.mul_assoc (1 - Smat s)⁻¹, Matrix.nonsing_inv_mul _ h1S, one_mul,
            Matrix.mul_nonsing_inv _ huM]
        calc ((W * tOf s).1 + 1)⁻¹ = ((W * tOf s).1 + 1)⁻¹ * (((W * tOf s).1 + 1) *
              ((2 : ℂ)⁻¹ • ((1 - Smat s) * (1 + Mmat s)⁻¹))) := by rw [hmul, Matrix.mul_one]
          _ = (2 : ℂ)⁻¹ • ((1 - Smat s) * (1 + Mmat s)⁻¹) := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu_sum, one_mul]
      have hinvK : invCayleyComplex (W * tOf s).1 = 1 - (1 - Smat s) * (1 + Mmat s)⁻¹ := by
        have h1 : invCayleyComplex (W * tOf s).1 = 1 - (2 : ℂ) • ((W * tOf s).1 + 1)⁻¹ := by
          rw [invCayleyComplex_def]
          calc ((W * tOf s).1 - 1) * ((W * tOf s).1 + 1)⁻¹
              = (((W * tOf s).1 + 1) - (2 : ℂ) • 1) * ((W * tOf s).1 + 1)⁻¹ := by
                congr 1; rw [two_smul]; abel
            _ = 1 - (2 : ℂ) • ((W * tOf s).1 + 1)⁻¹ := by
                rw [Matrix.sub_mul, Matrix.mul_nonsing_inv _ hu_sum, Matrix.smul_mul, one_mul]
        rw [h1, hWt_inv, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
      refine ⟨hWt_det, ?_⟩
      rw [hinvK]
      have hm : (1 + Mmat s)⁻¹ - 1 = -(Mmat s * (1 + Mmat s)⁻¹) := by
        calc (1 + Mmat s)⁻¹ - 1 = (1 + Mmat s)⁻¹ - (1 + Mmat s) * (1 + Mmat s)⁻¹ := by
              rw [Matrix.mul_nonsing_inv _ huM]
          _ = -(Mmat s * (1 + Mmat s)⁻¹) := by rw [Matrix.add_mul, one_mul]; abel
      calc Smat s - (1 - (1 - Smat s) * (1 + Mmat s)⁻¹)
          = (1 - Smat s) * ((1 + Mmat s)⁻¹ - 1) := by
            nth_rw 1 [show Smat s = 1 - (1 - Smat s) by abel]
            rw [Matrix.mul_sub, Matrix.mul_one]; abel
        _ = (1 - Smat s) * (-(Mmat s * (1 + Mmat s)⁻¹)) := by rw [hm]
        _ = -(1 - Smat s) * Mmat s * (1 + Mmat s)⁻¹ := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    let Kmat (s : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ := invCayleyComplex (W * tOf s).1
    have hK_lip : ∀ s₁ ∈ Metric.closedBall (0 : Fin d → ℝ) ρ,
        ∀ s₂ ∈ Metric.closedBall (0 : Fin d → ℝ) ρ,
        matNorm ((Smat s₁ - Smat s₂) - (Kmat s₁ - Kmat s₂)) ≤ (1 / 2 : ℝ) * ‖s₁ - s₂‖ := by
      intro s₁ hs₁ s₂ hs₂
      have hK1 := hK_formula s₁ hs₁; have hK2 := hK_formula s₂ hs₂
      have hP1 := matNorm_one_add_inv_le_two (hM_small s₁ hs₁)
      have hP2 := matNorm_one_add_inv_le_two (hM_small s₂ hs₂)
      have hu1 := isUnit_det_one_add_of_matNorm_le (hM_small s₁ hs₁)
      have hu2 := isUnit_det_one_add_of_matNorm_le (hM_small s₂ hs₂)
      have hSd_norm : matNorm (Smat s₁ - Smat s₂) ≤ ‖s₁ - s₂‖ := by
        have hsub : Smat s₁ - Smat s₂ = Smat (s₁ - s₂) := by
          ext i j; by_cases hij : i = j
          · subst hij; simp [Smat]; ring
          · simp [Smat, hij]
        rw [hsub]; exact hS_norm (s₁ - s₂)
      have hMd_eq : Mmat s₁ - Mmat s₂ = (2 : ℂ)⁻¹ • (E * (Smat s₁ - Smat s₂)) := by
        simp only [Mmat, ← smul_sub, ← Matrix.mul_sub]; congr 2; abel
      have hMd_norm : matNorm (Mmat s₁ - Mmat s₂) ≤ (1 / 2 : ℝ) * (d : ℝ) * δ * ‖s₁ - s₂‖ := by
        rw [hMd_eq, matNorm_half_smul]
        have hmul : matNorm (E * (Smat s₁ - Smat s₂)) ≤ (d : ℝ) * δ * ‖s₁ - s₂‖ :=
          (matNorm_mul_le E _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hE_norm hd_pos.le)
            hSd_norm (norm_nonneg _) (by positivity))
        linarith
      have hPd_eq : (1 + Mmat s₁)⁻¹ - (1 + Mmat s₂)⁻¹ =
          -(1 + Mmat s₂)⁻¹ * (Mmat s₁ - Mmat s₂) * (1 + Mmat s₁)⁻¹ := by
        calc (1 + Mmat s₁)⁻¹ - (1 + Mmat s₂)⁻¹
            = (1 + Mmat s₂)⁻¹ * ((1 + Mmat s₂) * (1 + Mmat s₁)⁻¹) -
                (1 + Mmat s₂)⁻¹ * ((1 + Mmat s₁) * (1 + Mmat s₁)⁻¹) := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu2, one_mul,
                Matrix.mul_nonsing_inv _ hu1, Matrix.mul_one]
          _ = ((1 + Mmat s₂)⁻¹ * (1 + Mmat s₂) - (1 + Mmat s₂)⁻¹ * (1 + Mmat s₁)) *
                (1 + Mmat s₁)⁻¹ := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc (1 + Mmat s₂)⁻¹ (1 + Mmat s₁),
                ← Matrix.sub_mul]
          _ = (1 + Mmat s₂)⁻¹ * ((1 + Mmat s₂) - (1 + Mmat s₁)) * (1 + Mmat s₁)⁻¹ := by
              rw [← Matrix.mul_sub]
          _ = -(1 + Mmat s₂)⁻¹ * (Mmat s₁ - Mmat s₂) * (1 + Mmat s₁)⁻¹ := by
              rw [show (1 + Mmat s₂) - (1 + Mmat s₁) = -(Mmat s₁ - Mmat s₂) by abel]
              simp only [Matrix.mul_neg, Matrix.neg_mul]
      set ΔS := Smat s₁ - Smat s₂; set M₁ := Mmat s₁; set M₂ := Mmat s₂
      set P₁ := (1 + M₁)⁻¹; set P₂ := (1 + M₂)⁻¹; set ΔM := M₁ - M₂
      have hdiff_eq : ΔS - (Kmat s₁ - Kmat s₂) =
          ΔS * M₁ * P₁ - (1 - Smat s₂) * ΔM * P₁ + (1 - Smat s₂) * M₂ * P₂ * ΔM * P₁ := by
        have h1 : ΔS - (Kmat s₁ - Kmat s₂) = (Smat s₁ - Kmat s₁) - (Smat s₂ - Kmat s₂) := by
          dsimp only [ΔS]; abel
        rw [h1, hK1.2, hK2.2]
        change -(1 - Smat s₁) * M₁ * P₁ - (-(1 - Smat s₂) * M₂ * P₂) = _
        have h2 : M₁ * P₁ - M₂ * P₂ = ΔM * P₁ + M₂ * (P₁ - P₂) := by
          dsimp only [ΔM]; simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
        have hS : (1 - Smat s₁) * (M₁ * P₁) - (1 - Smat s₂) * (M₂ * P₂) =
            -(ΔS * (M₁ * P₁)) + (1 - Smat s₂) * (M₁ * P₁ - M₂ * P₂) := by
          dsimp only [ΔS]; simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
        calc -(1 - Smat s₁) * M₁ * P₁ - (-(1 - Smat s₂) * M₂ * P₂)
            = -((1 - Smat s₁) * (M₁ * P₁) - (1 - Smat s₂) * (M₂ * P₂)) := by
              simp only [Matrix.neg_mul, Matrix.mul_assoc]; abel
          _ = ΔS * (M₁ * P₁) - (1 - Smat s₂) * (M₁ * P₁ - M₂ * P₂) := by rw [hS]; abel
          _ = ΔS * M₁ * P₁ - (1 - Smat s₂) * ΔM * P₁ + (1 - Smat s₂) * M₂ * P₂ * ΔM * P₁ := by
              rw [h2, show P₁ - P₂ = -(P₂ * ΔM * P₁) by simpa [Matrix.neg_mul] using hPd_eq]
              simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]; abel
      rw [hdiff_eq]
      have ht1 : matNorm (ΔS * M₁ * P₁) ≤ 2 * (d : ℝ) ^ 3 * δ * ‖s₁ - s₂‖ :=
        (matNorm_mul3_le ΔS M₁ P₁).trans (by
          calc (d : ℝ) ^ 2 * matNorm ΔS * matNorm M₁ * matNorm P₁
              ≤ (d : ℝ) ^ 2 * ‖s₁ - s₂‖ * ((d : ℝ) * δ) * 2 := by
                gcongr; exact hM_norm s₁ hs₁
            _ = 2 * (d : ℝ) ^ 3 * δ * ‖s₁ - s₂‖ := by ring)
      have ht2 : matNorm ((1 - Smat s₂) * ΔM * P₁) ≤ 2 * (d : ℝ) ^ 3 * δ * ‖s₁ - s₂‖ :=
        (matNorm_mul3_le (1 - Smat s₂) ΔM P₁).trans (by
          calc (d : ℝ) ^ 2 * matNorm (1 - Smat s₂) * matNorm ΔM * matNorm P₁
              ≤ (d : ℝ) ^ 2 * 2 * ((1 / 2 : ℝ) * (d : ℝ) * δ * ‖s₁ - s₂‖) * 2 := by
                gcongr; exact (h1S_norm s₂ hs₂).1
            _ = 2 * (d : ℝ) ^ 3 * δ * ‖s₁ - s₂‖ := by ring)
      have ht3 : matNorm ((1 - Smat s₂) * M₂ * P₂ * ΔM * P₁) ≤
          4 * (d : ℝ) ^ 6 * δ ^ 2 * ‖s₁ - s₂‖ := by
        calc matNorm ((1 - Smat s₂) * M₂ * P₂ * ΔM * P₁)
            ≤ (d : ℝ) ^ 2 * matNorm ((1 - Smat s₂) * M₂ * P₂) * matNorm ΔM * matNorm P₁ :=
              matNorm_mul3_le _ _ _
          _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 * matNorm (1 - Smat s₂) * matNorm M₂ * matNorm P₂) *
                matNorm ΔM * matNorm P₁ := by gcongr; exact matNorm_mul3_le _ _ _
          _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 * 2 * ((d : ℝ) * δ) * 2) *
                ((1 / 2 : ℝ) * (d : ℝ) * δ * ‖s₁ - s₂‖) * 2 := by
              gcongr
              · exact (h1S_norm s₂ hs₂).1
              · exact hM_norm s₂ hs₂
          _ = 4 * (d : ℝ) ^ 6 * δ ^ 2 * ‖s₁ - s₂‖ := by ring
      have hc1 : (d : ℝ) ^ 3 * δ ≤ 1 / 100 := hd_pow 3 (by norm_num)
      have hc2 : (4 * (d : ℝ) ^ 3 * δ + 4 * ((d : ℝ) ^ 3 * δ) ^ 2) ≤ 1 / 2 := by
        have hsq : ((d : ℝ) ^ 3 * δ) ^ 2 ≤ (1 / 100) ^ 2 := by gcongr
        linarith
      calc matNorm (ΔS * M₁ * P₁ - (1 - Smat s₂) * ΔM * P₁ + (1 - Smat s₂) * M₂ * P₂ * ΔM * P₁)
          ≤ matNorm (ΔS * M₁ * P₁) + matNorm ((1 - Smat s₂) * ΔM * P₁) +
              matNorm ((1 - Smat s₂) * M₂ * P₂ * ΔM * P₁) :=
            (matNorm_add_le _ _).trans (add_le_add (matNorm_sub_le _ _) le_rfl)
        _ ≤ (4 * (d : ℝ) ^ 3 * δ + 4 * ((d : ℝ) ^ 3 * δ) ^ 2) * ‖s₁ - s₂‖ := by
            have := add_le_add (add_le_add ht1 ht2) ht3; linarith
        _ ≤ (1 / 2 : ℝ) * ‖s₁ - s₂‖ := mul_le_mul_of_nonneg_right hc2 (norm_nonneg _)
    have hKS0_norm : matNorm (Smat 0 - Kmat 0) ≤ 2 * (d : ℝ) ^ 2 * δ := by
      have h0mem : (0 : Fin d → ℝ) ∈ Metric.closedBall 0 ρ := Metric.mem_closedBall_self hρ_pos.le
      rw [show Smat 0 - Kmat 0 = Smat 0 - invCayleyComplex (W * tOf 0).1 from rfl,
        (hK_formula 0 h0mem).2]
      have hS0 : Smat 0 = 0 := by ext i j; simp [Smat]
      have hP0 := matNorm_one_add_inv_le_two (hM_small 0 h0mem)
      rw [hS0, sub_zero, Matrix.neg_mul, one_mul, Matrix.neg_mul,
        show matNorm (-(Mmat 0 * (1 + Mmat 0)⁻¹)) = matNorm (Mmat 0 * (1 + Mmat 0)⁻¹) from
          norm_neg _]
      calc matNorm (Mmat 0 * (1 + Mmat 0)⁻¹)
          ≤ (d : ℝ) * matNorm (Mmat 0) * matNorm ((1 + Mmat 0)⁻¹) := matNorm_mul_le _ _
        _ ≤ (d : ℝ) * ((d : ℝ) * δ) * 2 := by gcongr; exact hM_norm 0 h0mem
        _ = 2 * (d : ℝ) ^ 2 * δ := by ring
    let Φ (s : Fin d → ℝ) : Fin d → ℝ := fun j ↦ s j - (Kmat s j j).im
    have hΦ_lip : ∀ s₁ ∈ Metric.closedBall (0 : Fin d → ℝ) ρ,
        ∀ s₂ ∈ Metric.closedBall (0 : Fin d → ℝ) ρ, ‖Φ s₁ - Φ s₂‖ ≤ (1 / 2 : ℝ) * ‖s₁ - s₂‖ := by
      intro s₁ hs₁ s₂ hs₂
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
      have him : Φ s₁ j - Φ s₂ j = (((Smat s₁ - Smat s₂) - (Kmat s₁ - Kmat s₂)) j j).im := by
        simp [Φ, Smat]; ring
      rw [Pi.sub_apply, him, Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm _).trans ((matNorm_entry_le _ j j).trans (hK_lip s₁ hs₁ s₂ hs₂))
    have hΦ_0 : ‖Φ 0‖ ≤ ρ / 2 := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
      have h0j : Φ 0 j = ((Smat 0 - Kmat 0) j j).im := by simp [Φ, Smat]
      rw [h0j, Real.norm_eq_abs]
      have hbd : 2 * (d : ℝ) ^ 2 * δ ≤ ρ / 2 := by
        have hd_p : (d : ℝ) ^ 2 ≤ ((d : ℝ) + 1) ^ 3 :=
          (pow_le_pow_left₀ hd_pos.le hd_le 2).trans (pow_le_pow_right₀ hd1_ge1 (by norm_num))
        calc 2 * (d : ℝ) ^ 2 * δ ≤ 2 * ((d : ℝ) + 1) ^ 3 * (100 * ((d : ℝ) + 1) ^ 4)⁻¹ := by
              gcongr
          _ = (50 * ((d : ℝ) + 1))⁻¹ := by field_simp; ring
          _ ≤ (8 * ((d : ℝ) + 1))⁻¹ := inv_anti₀ (by positivity) (by linarith)
          _ = ρ / 2 := by simp only [ρ, mul_inv_rev]; ring
      exact ((Complex.abs_im_le_norm _).trans (matNorm_entry_le _ j j)).trans (hKS0_norm.trans hbd)
    have hmaps : MapsTo Φ (Metric.closedBall 0 ρ) (Metric.closedBall 0 ρ) := fun s hs ↦ by
      have hs' : ‖s‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hs
      have hnorm : ‖Φ s‖ ≤ ρ := calc
        ‖Φ s‖ ≤ ‖Φ s - Φ 0‖ + ‖Φ 0‖ := norm_le_norm_sub_add _ _
        _ ≤ (1 / 2 : ℝ) * ‖s - 0‖ + ρ / 2 :=
            add_le_add (hΦ_lip s hs 0 (Metric.mem_closedBall_self hρ_pos.le)) hΦ_0
        _ ≤ (1 / 2 : ℝ) * ρ + ρ / 2 := by rw [sub_zero]; gcongr
        _ = ρ := by ring
      simpa [Metric.mem_closedBall, dist_zero_right] using hnorm
    have hcontr : ContractingWith (1 / 2 : ℝ≥0)
        (hmaps.restrict Φ (Metric.closedBall 0 ρ) (Metric.closedBall 0 ρ)) := by
      refine ⟨by norm_num, fun ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ ↦ ?_⟩
      change edist (Φ s₁) (Φ s₂) ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) * edist s₁ s₂
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
        show ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) by
          rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num)]; congr 1,
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (hΦ_lip s₁ hs₁ s₂ hs₂)
    obtain ⟨s, hs_mem, hfix, _⟩ := hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
      hmaps (Metric.mem_closedBall_self hρ_pos.le) (edist_ne_top _ _)
    have hK_skew : (Kmat s)ᴴ = -Kmat s :=
      (invCayleyComplex_skewHerm_and_conjTranspose (hK_formula s hs_mem).1).1
    have hK_diag : ∀ j : Fin d, Kmat s j j = 0 := fun j ↦ by
      have him : (Kmat s j j).im = 0 := by
        have hj := congr_fun hfix j; change s j - (Kmat s j j).im = s j at hj; linarith
      have hre : (Kmat s j j).re = 0 := by
        have hjj := congr_arg Complex.re (congr_fun (congr_fun hK_skew j) j)
        simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def, Complex.conj_re,
          Complex.neg_re] at hjj; linarith
      exact Complex.ext hre him
    have hKS_norm : matNorm (Kmat s - Smat s) ≤ 4 * (d : ℝ) ^ 3 * δ := by
      rw [show matNorm (Kmat s - Smat s) = matNorm (-(Kmat s - Smat s)) from (norm_neg _).symm,
        neg_sub, show Smat s - Kmat s = Smat s - invCayleyComplex (W * tOf s).1 from rfl,
        (hK_formula s hs_mem).2]
      have hPs := matNorm_one_add_inv_le_two (hM_small s hs_mem)
      refine (matNorm_mul3_le (-(1 - Smat s)) (Mmat s) (1 + Mmat s)⁻¹).trans ?_
      calc (d : ℝ) ^ 2 * matNorm (-(1 - Smat s)) * matNorm (Mmat s) * matNorm ((1 + Mmat s)⁻¹)
          ≤ (d : ℝ) ^ 2 * 2 * ((d : ℝ) * δ) * 2 := by
            gcongr
            · rw [show matNorm (-(1 - Smat s)) = matNorm (1 - Smat s) from norm_neg _]
              exact (h1S_norm s hs_mem).1
            · exact hM_norm s hs_mem
        _ = 4 * (d : ℝ) ^ 3 * δ := by ring
    let k : {ij : Fin d × Fin d // ij.1 < ij.2} → ℂ := fun p ↦ Kmat s p.1.1 p.1.2
    have hk_mem : k ∈ complexCayleyBall d := mem_complexCayleyBall_iff.mpr fun p ↦ by
      have hSp : Smat s p.1.1 p.1.2 = 0 := Matrix.diagonal_apply_ne _ p.2.ne
      have hnorm_p : ‖k p‖ ≤ matNorm (Kmat s - Smat s) := by
        rw [show k p = (Kmat s - Smat s) p.1.1 p.1.2 by simp [k, Matrix.sub_apply, hSp]]
        exact matNorm_entry_le _ _ _
      have hlt : 4 * (d : ℝ) ^ 3 * δ < (2 * ((d : ℝ) + 1))⁻¹ := by
        have hp : (d : ℝ) ^ 3 ≤ ((d : ℝ) + 1) ^ 3 := pow_le_pow_left₀ hd_pos.le hd_le 3
        calc 4 * (d : ℝ) ^ 3 * δ ≤ 4 * ((d : ℝ) + 1) ^ 3 * (100 * ((d : ℝ) + 1) ^ 4)⁻¹ := by
              gcongr
          _ = (25 * ((d : ℝ) + 1))⁻¹ := by field_simp; ring
          _ < (2 * ((d : ℝ) + 1))⁻¹ := inv_strictAnti₀ (by positivity) (by linarith)
      exact (hnorm_p.trans hKS_norm).trans_lt hlt
    have hK_eq_off : Kmat s = offDiagSkewHerm k := by
      rw [← skewHermOfCoord_coordOfSkewHerm hK_skew, offDiagSkewHerm_def]
      congr 1
      refine Prod.ext (funext fun i ↦ ?_) (funext fun p ↦ ?_)
      · simp [coordOfSkewHerm_def, hK_diag i]
      · simp [coordOfSkewHerm_def, k]
    have hWt_eq : W * tOf s = cayleyUnitaryComplex k := by
      apply Subtype.ext
      rw [cayleyUnitaryComplex_def, ← hK_eq_off]
      exact (cayleyComplex_invCayleyComplex (hK_formula s hs_mem).1).symm
    exact ⟨⟨tOf s, htOf_torus s⟩, k, hk_mem, hWt_eq⟩

/-- Every element of `unitaryCayleyOpenNbhd d` decomposes as `t * Q⁻¹` with
`t ∈ TauCeti.unitaryTorus (Fin d)` and `Q ∈ cayleyUnitaryComplex '' complexCayleyBall d`. -/
theorem unitaryCayleyOpenNbhd_subset_torus_mul_inv_cayley {d : ℕ} :
    unitaryCayleyOpenNbhd d ⊆
      (TauCeti.unitaryTorus (Fin d) : Set (Matrix.unitaryGroup (Fin d) ℂ)) *
        (cayleyUnitaryComplex '' complexCayleyBall d)⁻¹ := by
  intro U hU
  obtain ⟨t, k, hk, hWt⟩ :=
    diagCayley_contraction ((inv_mem_unitaryCayleyOpenNbhd_iff U).mpr hU)
  refine ⟨t.1, t.2, (cayleyUnitaryComplex k)⁻¹, Set.mem_inv.mpr ⟨k, hk, by simp⟩, ?_⟩
  calc t.1 * (cayleyUnitaryComplex k)⁻¹ = t.1 * (U⁻¹ * t.1)⁻¹ := by rw [hWt]
    _ = t.1 * (t.1⁻¹ * (U⁻¹)⁻¹) := by rw [mul_inv_rev]
    _ = (t.1 * t.1⁻¹) * U := by rw [inv_inv, mul_assoc]
    _ = U := by rw [mul_inv_cancel, one_mul]

/-- Existence of an open neighborhood of the identity in `U(d)` contained in
`TauCeti.unitaryTorus (Fin d) * (cayleyUnitaryComplex '' complexCayleyBall d)⁻¹`. -/
theorem exists_open_nhd_one_subset_torus_mul_inv_cayley (d : ℕ) :
    ∃ W : Set (Matrix.unitaryGroup (Fin d) ℂ),
      IsOpen W ∧ (1 : Matrix.unitaryGroup (Fin d) ℂ) ∈ W ∧
        W ⊆ (TauCeti.unitaryTorus (Fin d) : Set (Matrix.unitaryGroup (Fin d) ℂ)) *
          (cayleyUnitaryComplex '' complexCayleyBall d)⁻¹ :=
  ⟨unitaryCayleyOpenNbhd d, isOpen_unitaryCayleyOpenNbhd d, one_mem_unitaryCayleyOpenNbhd d,
    unitaryCayleyOpenNbhd_subset_torus_mul_inv_cayley⟩

end ProbabilityTheory
