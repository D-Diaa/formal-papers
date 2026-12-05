module

public import PaperLib.Analysis.Spectral.CanonicalSystem.MoebiusSphere
public import PaperLib.Analysis.Spectral.CanonicalSystem.SymplecticProjection
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Transfer Matrix Classes and $J$-Contractive Characterization

This module defines the $J$-contractive Hermitian form, entire real $\mathrm{SL}(2)$ matrix
functions, and normalized transfer matrices for two-dimensional canonical systems:

1. **Hermitian $J$-form and Weyl-disk characterization**:
   The Hermitian form `CanonicalSystem.jFormMatrix` ($i (B^* J B - J)$), its multiplicative
   cocycle identity `CanonicalSystem.jFormMatrix_mul`, reflection-inversion covariance
   `CanonicalSystem.jFormMatrix_conjSign_inv`, and Remling's characterization of $J$-contractivity
   (`CanonicalSystem.posSemidef_jFormMatrix_iff`, corresponding to Remling Lemma 3.9).
2. **Entire real $\mathrm{SL}(2)$ and transfer matrix classes**:
   `CanonicalSystem.IsEntireRealSL2` (with group closure and Schwarz reflection symmetry),
   `CanonicalSystem.IsTransferMatrixFun` (with monoid closure and Remling Lemma 4.14 duality
   `CanonicalSystem.isTransferMatrixFun_conjSign_inv_iff`), and the elementary singular-interval
   factors `CanonicalSystem.singularFactor` and `CanonicalSystem.linearSingularFactor`.

## Main declarations

* `CanonicalSystem.jFormMatrix`, `CanonicalSystem.isHermitian_jFormMatrix`,
  `CanonicalSystem.jFormMatrix_mul`, `CanonicalSystem.jFormMatrix_conjSign_inv`
* `CanonicalSystem.posSemidef_jFormMatrix_iff`,
  `CanonicalSystem.posSemidef_jFormMatrix_iff_closedUpperHalfSphere`
* `CanonicalSystem.IsEntireRealSL2`, `CanonicalSystem.IsEntireRealSL2.apply_conj`
* `CanonicalSystem.IsTransferMatrixFun`, `CanonicalSystem.IsTransferMatrixFun.mul`,
  `CanonicalSystem.isTransferMatrixFun_conjSign_inv_iff`
* `CanonicalSystem.singularFactor`, `CanonicalSystem.linearSingularFactor`,
  `CanonicalSystem.isTransferMatrixFun_linearSingularFactor_iff`
-/

public section

open Filter Matrix Set Topology
open scoped ComplexOrder OnePoint

namespace CanonicalSystem

private lemma mat2_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  rw [← Matrix.ext_iff]; simp only [Fin.forall_fin_two]; exact ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩

/-! ### Hermitian $J$-form, $J$-contractive characterization, and transfer matrix classes -/

/-- The Hermitian $J$-form matrix $i (B^* J B - J)$ associated with $B \in M_2(\mathbb{C})$. -/
def jFormMatrix (B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I • (Bᴴ * symplecticJ * B - symplecticJ)

theorem jFormMatrix_def (B : Matrix (Fin 2) (Fin 2) ℂ) :
    jFormMatrix B = Complex.I • (Bᴴ * symplecticJ * B - symplecticJ) := by rfl

/-- The $J$-form matrix $i (B^* J B - J)$ is Hermitian for every $B \in M_2(\mathbb{C})$. -/
theorem isHermitian_jFormMatrix (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (jFormMatrix B).IsHermitian := by
  rw [Matrix.IsHermitian, jFormMatrix_def, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, symplecticJ_conjTranspose]
  simp only [Complex.star_def, Complex.conj_I, neg_mul, mul_neg, sub_neg_eq_add, neg_smul]
  rw [← smul_neg]; congr 1; simp only [mul_assoc]; abel

@[simp, grind =] theorem jFormMatrix_one : jFormMatrix 1 = 0 := by simp [jFormMatrix_def]

/-- Multiplicative cocycle identity for `jFormMatrix`. -/
theorem jFormMatrix_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    jFormMatrix (A * B) = Bᴴ * jFormMatrix A * B + jFormMatrix B := by
  simp only [jFormMatrix_def, Matrix.conjTranspose_mul, mul_assoc, Matrix.mul_smul,
    Matrix.smul_mul, ← smul_add]
  congr 1; simp only [mul_sub, sub_mul, ← mul_assoc]; abel

/-- Covariance of `jFormMatrix` under $\sigma B^{-1} \sigma$ for invertible $B$. -/
theorem jFormMatrix_conjSign_inv {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : IsUnit B.det) :
    jFormMatrix (signMatrix * B⁻¹ * signMatrix) =
      (B⁻¹ * signMatrix)ᴴ * jFormMatrix B * (B⁻¹ * signMatrix) := by
  have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB
  have hBBH : (B⁻¹)ᴴ * Bᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hBB, Matrix.conjTranspose_one]
  simp only [jFormMatrix_def, Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul,
    signMatrix_conjTranspose]
  congr 1
  calc
    signMatrix * (B⁻¹ᴴ * signMatrix) * symplecticJ * (signMatrix * B⁻¹ * signMatrix) - symplecticJ
      = signMatrix * B⁻¹ᴴ * (signMatrix * symplecticJ * signMatrix) * B⁻¹ * signMatrix -
          symplecticJ := by simp only [mul_assoc]
    _ = signMatrix * (symplecticJ - B⁻¹ᴴ * symplecticJ * B⁻¹) * signMatrix := by
          have hsym : signMatrix * symplecticJ * signMatrix = -symplecticJ :=
            signMatrix_mul_symplecticJ_mul_signMatrix
          rw [hsym]
          simp only [mul_sub, sub_mul, ← mul_assoc, hsym, mul_neg, neg_mul]
          abel
    _ = signMatrix * (B⁻¹ᴴ * Bᴴ * symplecticJ * (B * B⁻¹) - B⁻¹ᴴ * symplecticJ * B⁻¹) *
          signMatrix := by rw [hBBH, hBB, one_mul, mul_one]
    _ = signMatrix * B⁻¹ᴴ * (Bᴴ * symplecticJ * B - symplecticJ) * (B⁻¹ * signMatrix) := by
          simp only [mul_sub, sub_mul, mul_assoc]

private lemma star_dotProduct_I_smul_symplecticJ_mulVec (v : Fin 2 → ℂ) :
    star v ⬝ᵥ ((Complex.I • symplecticJ) *ᵥ v) =
      ((-2 : ℝ) : ℂ) * ((v 0 * star (v 1)).im : ℂ) := by
  have hsub : v 0 * star (v 1) - star (v 0) * v 1 =
      (2 : ℂ) * ((v 0 * star (v 1)).im : ℂ) * Complex.I := by
    simpa [Complex.star_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
      using Complex.sub_conj (v 0 * star (v 1))
  calc
    star v ⬝ᵥ ((Complex.I • symplecticJ) *ᵥ v)
      = Complex.I * (v 0 * star (v 1) - star (v 0) * v 1) := by
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    _ = Complex.I * ((2 : ℂ) * ((v 0 * star (v 1)).im : ℂ) * Complex.I) := by rw [hsub]
    _ = ((-2 : ℝ) : ℂ) * ((v 0 * star (v 1)).im : ℂ) := by
          push_cast
          calc Complex.I * ((2 : ℂ) * ((v 0 * star (v 1)).im : ℂ) * Complex.I)
              = (2 : ℂ) * ((v 0 * star (v 1)).im : ℂ) * (Complex.I * Complex.I) := by ring
            _ = (-2 : ℂ) * ((v 0 * star (v 1)).im : ℂ) := by rw [Complex.I_mul_I]; ring

private lemma star_dotProduct_I_smul_symplecticJ_nonpos_iff (v : Fin 2 → ℂ) :
    star v ⬝ᵥ ((Complex.I • symplecticJ) *ᵥ v) ≤ 0 ↔ projSphere v ∈ closedUpperHalfSphere := by
  rw [star_dotProduct_I_smul_symplecticJ_mulVec]
  have hle : ((-2 : ℝ) : ℂ) * ((v 0 * star (v 1)).im : ℂ) ≤ 0 ↔ 0 ≤ (v 0 * star (v 1)).im := by
    simp only [Complex.le_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.zero_re, Complex.mul_im, Complex.zero_im]
    norm_num
  rw [hle]
  by_cases hv1 : v 1 = 0
  · simp [projSphere_def, hv1]
  · simp only [projSphere_def, hv1, ↓reduceIte, coe_mem_closedUpperHalfSphere_iff]
    have hdiv : v 0 / v 1 = ((Complex.normSq (v 1) : ℝ)⁻¹ : ℂ) * (v 0 * star (v 1)) := by
      rw [div_eq_mul_inv, Complex.inv_def, Complex.ofReal_inv, Complex.star_def]; ring
    rw [hdiv, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
    exact (mul_nonneg_iff_right_nonneg_of_pos (inv_pos.mpr (Complex.normSq_pos.mpr hv1))).symm

private lemma star_dotProduct_jFormMatrix_mulVec (B : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    star v ⬝ᵥ (jFormMatrix B *ᵥ v) =
      star (B *ᵥ v) ⬝ᵥ ((Complex.I • symplecticJ) *ᵥ (B *ᵥ v)) -
        star v ⬝ᵥ ((Complex.I • symplecticJ) *ᵥ v) := by
  have hleft : star v ⬝ᵥ ((Complex.I • (Bᴴ * symplecticJ * B)) *ᵥ v) =
      star (B *ᵥ v) ⬝ᵥ ((Complex.I • symplecticJ) *ᵥ (B *ᵥ v)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.smul_mulVec, dotProduct_smul]
    congr 1
    calc star v ⬝ᵥ ((Bᴴ * symplecticJ * B) *ᵥ v)
        = star v ⬝ᵥ (Bᴴ *ᵥ (symplecticJ *ᵥ (B *ᵥ v))) := by simp only [← Matrix.mulVec_mulVec]
      _ = (star v ᵥ* Bᴴ) ⬝ᵥ (symplecticJ *ᵥ (B *ᵥ v)) := Matrix.dotProduct_mulVec _ _ _
      _ = star (B *ᵥ v) ⬝ᵥ (symplecticJ *ᵥ (B *ᵥ v)) := by rw [Matrix.star_mulVec]
  simp only [jFormMatrix_def, smul_sub, sub_mulVec, dotProduct_sub]
  rw [hleft]

private lemma posSemidef_conj_iff_of_isUnit {H M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsUnit M.det) :
    (Mᴴ * H * M).PosSemidef ↔ H.PosSemidef := by
  refine ⟨fun hMH ↦ ?_, fun hH ↦ hH.conjTranspose_mul_mul_same M⟩
  have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
  have hMinvH : (M⁻¹)ᴴ * Mᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hMinv, Matrix.conjTranspose_one]
  have hrec : (M⁻¹)ᴴ * (Mᴴ * H * M) * M⁻¹ = H := by
    calc (M⁻¹)ᴴ * (Mᴴ * H * M) * M⁻¹
        = ((M⁻¹)ᴴ * Mᴴ) * H * (M * M⁻¹) := by simp only [mul_assoc]
      _ = H := by rw [hMinvH, hMinv, one_mul, mul_one]
  rw [← hrec]; exact hMH.conjTranspose_mul_mul_same M⁻¹

private lemma posSemidef_disk_normal {a c : ℂ} (ha : a ≠ 0) (hle : ‖a‖ ^ 2 + ‖a * c‖ ≤ 1) :
    (Matrix.of ![![((‖a‖ ^ 2)⁻¹ - ‖c‖ ^ 2 - 1 : ℂ), star c * a],
      ![star a * c, ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)]]).PosSemidef := by
  let H : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![((‖a‖ ^ 2)⁻¹ - ‖c‖ ^ 2 - 1 : ℂ), star c * a],
      ![star a * c, ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)]]
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian]; apply mat2_ext <;> simp [H, mul_comm]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH_herm, fun x ↦ ?_⟩
  set t : ℝ := ‖a‖ ^ 2
  have htpos : 0 < t := sq_pos_of_pos (norm_pos_iff.mpr ha)
  have ht1 : t ≤ 1 := by linarith [norm_nonneg (a * c)]
  have hquad_re : (star x ⬝ᵥ (H *ᵥ x)).im = 0 := by
    have hconj : star (star x ⬝ᵥ (H *ᵥ x)) = star x ⬝ᵥ (H *ᵥ x) := by
      calc star (star x ⬝ᵥ (H *ᵥ x))
          = star (H *ᵥ x) ⬝ᵥ x := by rw [Matrix.star_dotProduct, star_star]
        _ = (star x ᵥ* Hᴴ) ⬝ᵥ x := by rw [Matrix.star_mulVec]
        _ = star x ⬝ᵥ (H *ᵥ x) := by rw [hH_herm.eq, Matrix.dotProduct_mulVec]
    simpa [Complex.star_def] using Complex.conj_eq_iff_im.mp hconj
  have hval : (star x ⬝ᵥ (H *ᵥ x)).re =
      (t⁻¹ - ‖c‖ ^ 2 - 1) * ‖x 0‖ ^ 2 + (1 - t) * ‖x 1‖ ^ 2 +
        2 * (star (x 0) * star c * a * x 1).re := by
    have hdot : star x ⬝ᵥ (H *ᵥ x) =
        ((t⁻¹ - ‖c‖ ^ 2 - 1 : ℝ) : ℂ) * (star (x 0) * x 0) +
          ((1 - t : ℝ) : ℂ) * (star (x 1) * x 1) +
          (star (x 0) * (star c * a * x 1) + star (star (x 0) * (star c * a * x 1))) := by
      simp [H, dotProduct, Matrix.mulVec, Fin.sum_univ_two, t]; ring
    rw [hdot, Complex.add_re, Complex.add_re]
    have h0 : (((t⁻¹ - ‖c‖ ^ 2 - 1 : ℝ) : ℂ) * (star (x 0) * x 0)).re =
        (t⁻¹ - ‖c‖ ^ 2 - 1) * ‖x 0‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have h1 : (((1 - t : ℝ) : ℂ) * (star (x 1) * x 1)).re = (1 - t) * ‖x 1‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have hcross : (star (x 0) * (star c * a * x 1) +
        star (star (x 0) * (star c * a * x 1))).re = 2 * (star (x 0) * star c * a * x 1).re := by
      rw [Complex.add_re, Complex.star_def, Complex.conj_re]; simp only [mul_assoc]; ring
    rw [h0, h1, hcross]
  change (0 : ℂ) ≤ star x ⬝ᵥ (H *ᵥ x)
  rw [show star x ⬝ᵥ (H *ᵥ x) = ((star x ⬝ᵥ (H *ᵥ x)).re : ℂ) from Complex.ext rfl hquad_re]
  simp only [Complex.le_def, Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im,
    and_true, hval]
  rcases eq_or_lt_of_le ht1 with ht_eq | ht_lt
  · have hc : c = 0 :=
      (mul_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (a * c)]))).resolve_left ha
    simp [ht_eq, hc]
  · have hpos : 0 < 1 - t := sub_pos.mpr ht_lt
    refine le_of_mul_le_mul_left ?_ hpos; rw [mul_zero]
    have hdet : ‖c‖ ^ 2 ≤ (1 - t) ^ 2 / t := by
      have h2 : ‖a * c‖ ^ 2 ≤ (1 - t) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (a * c)]) (by linarith)
      rw [norm_mul, mul_pow] at h2
      exact (le_div_iff₀' htpos).mpr (by simpa [t] using h2)
    have hnorm : ‖((1 - t : ℝ) : ℂ) * x 1 + (star a * c) * x 0‖ ^ 2 =
        (1 - t) ^ 2 * ‖x 1‖ ^ 2 + t * ‖c‖ ^ 2 * ‖x 0‖ ^ 2 +
          2 * (1 - t) * (star (x 0) * star c * a * x 1).re := by
      rw [Complex.sq_norm, Complex.normSq_add]
      have ha1 : Complex.normSq (((1 - t : ℝ) : ℂ) * x 1) = (1 - t) ^ 2 * ‖x 1‖ ^ 2 := by
        rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq]; ring
      have ha2 : Complex.normSq ((star a * c) * x 0) = t * ‖c‖ ^ 2 * ‖x 0‖ ^ 2 := by
        simp only [Complex.normSq_eq_norm_sq, norm_mul, norm_star, t]; ring
      have ha3 : ((((1 - t : ℝ) : ℂ) * x 1) * (starRingEnd ℂ) ((star a * c) * x 0)).re =
          (1 - t) * (star (x 0) * star c * a * x 1).re := by
        have hconj : ((1 - t : ℝ) : ℂ) * x 1 * (starRingEnd ℂ) (star a * c * x 0) =
            ((1 - t : ℝ) : ℂ) * (star (x 0) * star c * a * x 1) := by
          change ((1 - t : ℝ) : ℂ) * x 1 * star (star a * c * x 0) = _
          simp only [star_mul, star_star]; ring
        rw [hconj, Complex.re_ofReal_mul]
      rw [ha1, ha2, ha3]; ring
    have hcalc : (1 - t) * ((t⁻¹ - ‖c‖ ^ 2 - 1) * ‖x 0‖ ^ 2 + (1 - t) * ‖x 1‖ ^ 2 +
        2 * (star (x 0) * star c * a * x 1).re) =
        ((1 - t) ^ 2 / t - ‖c‖ ^ 2) * ‖x 0‖ ^ 2 +
          ‖((1 - t : ℝ) : ℂ) * x 1 + (star a * c) * x 0‖ ^ 2 := by
      rw [hnorm]; have htne : t ≠ 0 := htpos.ne'; field_simp; ring
    rw [hcalc]
    linarith [mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg ‖x 0‖),
      sq_nonneg ‖((1 - t : ℝ) : ℂ) * x 1 + (star a * c) * x 0‖]

private lemma moebiusAct_inv_mem_closedUpperHalfSphere_of_posSemidef
    {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.det = 1) (hpsd : (jFormMatrix B).PosSemidef)
    {w : OnePoint ℂ} (hw : w ∈ closedUpperHalfSphere) :
    moebiusAct B⁻¹ w ∈ closedUpperHalfSphere := by
  obtain ⟨u, hu, rfl⟩ := exists_projSphere_eq w
  have hu_le : star u ⬝ᵥ ((Complex.I • symplecticJ) *ᵥ u) ≤ 0 :=
    (star_dotProduct_I_smul_symplecticJ_nonpos_iff u).mpr hw
  let v := B⁻¹ *ᵥ u
  have hv : B *ᵥ v = u := by
    rw [show v = B⁻¹ *ᵥ u from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (by rw [hB]; exact isUnit_one), Matrix.one_mulVec]
  have hpsd_v : 0 ≤ star v ⬝ᵥ (jFormMatrix B *ᵥ v) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
  rw [star_dotProduct_jFormMatrix_mulVec, hv] at hpsd_v
  rw [moebiusAct_projSphere B⁻¹ hu]
  exact (star_dotProduct_I_smul_symplecticJ_nonpos_iff v).mp (le_trans (sub_nonneg.mp hpsd_v) hu_le)

/-- **Remling Lemma 3.9**: A matrix $B \in \mathrm{SL}(2, \mathbb{C})$ has positive semidefinite
$J$-form $i (B^* J B - J) \ge 0$ if and only if $B^{-1}$ maps the open upper half-sphere into
the closed upper half-sphere. -/
theorem posSemidef_jFormMatrix_iff {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B.det = 1) :
    (jFormMatrix B).PosSemidef ↔
      ∀ w ∈ openUpperHalfSphere, moebiusAct B⁻¹ w ∈ closedUpperHalfSphere := by
  refine ⟨fun hpsd _ hw ↦ moebiusAct_inv_mem_closedUpperHalfSphere_of_posSemidef hB hpsd
    (openUpperHalfSphere_subset_closedUpperHalfSphere hw), fun hmap ↦ ?_⟩
  have hBi_ne : B⁻¹.det ≠ 0 := by simp [hB]
  have himg : moebiusAct B⁻¹ '' openUpperHalfSphere ⊆ closedUpperHalfSphere :=
    Set.image_subset_iff.mpr fun w hw ↦ hmap w hw
  have hopen : ∀ w ∈ openUpperHalfSphere, moebiusAct B⁻¹ w ∈ openUpperHalfSphere := fun w hw ↦ by
    rw [← interior_closedUpperHalfSphere]
    exact interior_maximal himg ((isOpenMap_moebiusAct hBi_ne) _ isOpen_openUpperHalfSphere)
      ⟨w, hw, rfl⟩
  have hw0 : moebiusAct B⁻¹ (Complex.I : OnePoint ℂ) ∈ openUpperHalfSphere :=
    hopen (Complex.I : OnePoint ℂ) (by simp)
  obtain ⟨z₀, hz₀_im, hz₀_eq⟩ : ∃ z₀ : ℂ, 0 < z₀.im ∧
      moebiusAct B⁻¹ (Complex.I : OnePoint ℂ) = (z₀ : OnePoint ℂ) := by
    induction h : moebiusAct B⁻¹ (Complex.I : OnePoint ℂ) using OnePoint.rec with
    | infty => exact (infty_not_mem_openUpperHalfSphere (h ▸ hw0)).elim
    | coe z₀ => exact ⟨z₀, (coe_mem_openUpperHalfSphere_iff z₀).mp (h ▸ hw0), rfl⟩
  let a₀ : ℝ := Real.sqrt z₀.im
  have ha₀_ne : a₀ ≠ 0 := (Real.sqrt_pos.mpr hz₀_im).ne'
  have ha₀_sq : a₀ ^ 2 = z₀.im := Real.sq_sqrt hz₀_im.le
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a₀⁻¹, -z₀.re / a₀], ![0, a₀]]
  have hS : S.det = 1 := by simp [S, Matrix.det_fin_two, inv_mul_cancel₀ ha₀_ne]
  have hS_I : moebiusAct (liftRealMatrix S) (z₀ : OnePoint ℂ) = (Complex.I : OnePoint ℂ) := by
    have hden : (a₀ : ℂ) * 1 ≠ 0 := by simp [ha₀_ne]
    rw [moebiusAct_coe]
    simp only [liftRealMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_zero, zero_mul, zero_add, S, projSphere_def, Complex.ofReal_eq_zero,
      ha₀_ne, ↓reduceIte, OnePoint.coe_eq_coe]
    rw [div_eq_iff (by simpa using hden)]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.I_re, Complex.I_im]; field_simp; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, zero_add, Complex.I_im, Complex.I_re]; field_simp; rw [← ha₀_sq]
  let C : Matrix (Fin 2) (Fin 2) ℂ := B * (liftRealMatrix S)⁻¹
  have hC_det : C.det = 1 := by simp [C, Matrix.det_mul, hB, hS]
  have hC_inv : C⁻¹ = liftRealMatrix S * B⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ (by simp [hS])]
  have hSL_orth : (liftRealMatrix S)⁻¹ᴴ * symplecticJ * (liftRealMatrix S)⁻¹ = symplecticJ := by
    have hSi : S⁻¹.det = 1 := by simp [hS]
    rw [liftRealMatrix_inv, liftRealMatrix_conjTranspose, ← liftRealMatrix_transpose,
      transpose_mul_symplecticJ_mul_of_det_eq_one (S := liftRealMatrix S⁻¹) (by simp [hSi])]
  have hjC : jFormMatrix C = (liftRealMatrix S)⁻¹ᴴ * jFormMatrix B * (liftRealMatrix S)⁻¹ := by
    simp only [jFormMatrix_def, C, Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc (liftRealMatrix S)⁻¹ᴴ * Bᴴ * symplecticJ * (B * (liftRealMatrix S)⁻¹) - symplecticJ
        = (liftRealMatrix S)⁻¹ᴴ * (Bᴴ * symplecticJ * B) * (liftRealMatrix S)⁻¹ -
            (liftRealMatrix S)⁻¹ᴴ * symplecticJ * (liftRealMatrix S)⁻¹ := by
            rw [hSL_orth]; simp only [mul_assoc]
      _ = (liftRealMatrix S)⁻¹ᴴ * (Bᴴ * symplecticJ * B - symplecticJ) *
            (liftRealMatrix S)⁻¹ := by simp only [mul_sub, sub_mul, mul_assoc]
  rw [← posSemidef_conj_iff_of_isUnit (M := (liftRealMatrix S)⁻¹) (by simp [hS]), ← hjC]
  have hC_open : ∀ w ∈ openUpperHalfSphere, moebiusAct C⁻¹ w ∈ openUpperHalfSphere := fun w hw ↦ by
    rw [hC_inv, moebiusAct_mul (by simp [hS]) hBi_ne,
      moebiusAct_liftRealMatrix_mem_openUpperHalfSphere_iff hS]
    exact hopen w hw
  have hC_I : moebiusAct C⁻¹ (Complex.I : OnePoint ℂ) = (Complex.I : OnePoint ℂ) := by
    rw [hC_inv, moebiusAct_mul (by simp [hS]) hBi_ne, hz₀_eq, hS_I]
  let K : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, -Complex.I], ![1, Complex.I]]
  have hK_det : K.det = 2 * Complex.I := by simp [K, Matrix.det_fin_two]; ring
  have hK_ne : K.det ≠ 0 := by rw [hK_det]; simp [Complex.I_ne_zero]
  have hK_unit : IsUnit K.det := isUnit_iff_ne_zero.mpr hK_ne
  have hKinv_ne : K⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hK_ne
  have hKinv_unit : IsUnit K⁻¹.det := isUnit_iff_ne_zero.mpr hKinv_ne
  let D : Matrix (Fin 2) (Fin 2) ℂ := K * C⁻¹ * K⁻¹
  have hD_det : D.det = 1 := by
    dsimp only [D]
    rw [Matrix.det_mul, Matrix.det_mul, show C⁻¹.det = 1 by simp [hC_det], mul_one,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv, mul_inv_cancel₀ hK_ne]
  have hD_inv : D⁻¹ = K * C * K⁻¹ := Matrix.inv_eq_right_inv (by
    have hCC : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C (by rw [hC_det]; exact isUnit_one)
    have hKK : K⁻¹ * K = 1 := Matrix.nonsing_inv_mul K hK_unit
    calc (K * C⁻¹ * K⁻¹) * (K * C * K⁻¹) = K * C⁻¹ * (K⁻¹ * K) * C * K⁻¹ := by simp only [mul_assoc]
      _ = K * (C⁻¹ * C) * K⁻¹ := by rw [hKK, mul_one]; simp only [mul_assoc]
      _ = K * K⁻¹ := by rw [hCC, mul_one]
      _ = 1 := Matrix.mul_nonsing_inv K hK_unit)
  have hCK : C * K⁻¹ = K⁻¹ * D⁻¹ := by
    rw [hD_inv, ← mul_assoc, ← mul_assoc, Matrix.nonsing_inv_mul K hK_unit, one_mul]
  have hK_sign : (K⁻¹)ᴴ * (Complex.I • symplecticJ) * K⁻¹ = (2 : ℂ)⁻¹ • signMatrix := by
    have hK_conj : Kᴴ * signMatrix * K = (2 : ℂ) • (Complex.I • symplecticJ) := by
      apply mat2_ext <;> simp [K, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have hKKH : K⁻¹ᴴ * Kᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv K hK_unit, Matrix.conjTranspose_one]
    calc (K⁻¹)ᴴ * (Complex.I • symplecticJ) * K⁻¹
        = (2 : ℂ)⁻¹ • ((K⁻¹)ᴴ * ((2 : ℂ) • (Complex.I • symplecticJ)) * K⁻¹) := by
            simp [smul_smul]
      _ = (2 : ℂ)⁻¹ • ((K⁻¹)ᴴ * (Kᴴ * signMatrix * K) * K⁻¹) := by rw [hK_conj]
      _ = (2 : ℂ)⁻¹ • (((K⁻¹ᴴ * Kᴴ) * signMatrix) * (K * K⁻¹)) := by simp only [mul_assoc]
      _ = (2 : ℂ)⁻¹ • signMatrix := by
            rw [hKKH, Matrix.mul_nonsing_inv K hK_unit, one_mul, mul_one]
  have h2K : (2 : ℝ) • ((K⁻¹)ᴴ * jFormMatrix C * K⁻¹) = (D⁻¹)ᴴ * signMatrix * D⁻¹ - signMatrix := by
    have h2C : ((2 : ℝ) : ℂ) • ((K⁻¹)ᴴ * jFormMatrix C * K⁻¹) =
        (D⁻¹)ᴴ * signMatrix * D⁻¹ - signMatrix := by
      calc ((2 : ℝ) : ℂ) • ((K⁻¹)ᴴ * jFormMatrix C * K⁻¹)
          = (2 : ℂ) • ((K⁻¹)ᴴ * (Cᴴ * (Complex.I • symplecticJ) * C -
              (Complex.I • symplecticJ)) * K⁻¹) := by simp [jFormMatrix_def, smul_sub]
        _ = (2 : ℂ) • ((C * K⁻¹)ᴴ * (Complex.I • symplecticJ) * (C * K⁻¹) -
              (K⁻¹)ᴴ * (Complex.I • symplecticJ) * K⁻¹) := by
              simp only [Matrix.conjTranspose_mul, mul_sub, sub_mul, mul_assoc]
        _ = (2 : ℂ) • ((D⁻¹)ᴴ * ((K⁻¹)ᴴ * (Complex.I • symplecticJ) * K⁻¹) * D⁻¹ -
              (K⁻¹)ᴴ * (Complex.I • symplecticJ) * K⁻¹) := by
              rw [hCK, Matrix.conjTranspose_mul]; simp only [mul_assoc]
        _ = (2 : ℂ) • ((D⁻¹)ᴴ * ((2 : ℂ)⁻¹ • signMatrix) * D⁻¹ - (2 : ℂ)⁻¹ • signMatrix) := by
              rw [hK_sign]
        _ = (D⁻¹)ᴴ * signMatrix * D⁻¹ - signMatrix := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul]; norm_num
    simpa [← Complex.coe_smul] using h2C
  have hK_cayley : ∀ z : ℂ, z + Complex.I ≠ 0 →
      moebiusAct K (z : OnePoint ℂ) = (((z - Complex.I) / (z + Complex.I) : ℂ) : OnePoint ℂ) :=
    fun z hz ↦ by simp [K, projSphere_def, hz, sub_eq_add_neg]
  have hCi_ne : C⁻¹.det ≠ 0 := by simp [hC_det]
  have hKC_ne : (K * C⁻¹).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hK_ne hCi_ne
  have hD_ball : ∀ w : ℂ, ‖w‖ < 1 →
      ∃ u : ℂ, ‖u‖ < 1 ∧ moebiusAct D (w : OnePoint ℂ) = (u : OnePoint ℂ) := by
    intro w hw
    obtain ⟨z, hz_uhp, hzw⟩ := TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.surjOn
      (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    dsimp only at hzw
    have hz_im : 0 < z.im := hz_uhp
    have hz_den : z + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hz_im.le
    have hKinv_w : moebiusAct K⁻¹ (w : OnePoint ℂ) = (z : OnePoint ℂ) := by
      rw [← hzw, ← hK_cayley z hz_den, moebiusAct_inv_moebiusAct hK_ne]
    have hCi_z : moebiusAct C⁻¹ (z : OnePoint ℂ) ∈ openUpperHalfSphere :=
      hC_open (z : OnePoint ℂ) ((coe_mem_openUpperHalfSphere_iff z).mpr hz_im)
    obtain ⟨z', hz'_im, hz'_eq⟩ : ∃ z' : ℂ, 0 < z'.im ∧
        moebiusAct C⁻¹ (z : OnePoint ℂ) = (z' : OnePoint ℂ) := by
      induction h : moebiusAct C⁻¹ (z : OnePoint ℂ) using OnePoint.rec with
      | infty => exact (infty_not_mem_openUpperHalfSphere (h ▸ hCi_z)).elim
      | coe z' => exact ⟨z', (coe_mem_openUpperHalfSphere_iff z').mp (h ▸ hCi_z), rfl⟩
    have hz'_den : z' + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hz'_im.le
    refine ⟨(z' - Complex.I) / (z' + Complex.I),
      (TauCeti.norm_sub_I_div_add_I_lt_one_iff hz'_den).mpr hz'_im, ?_⟩
    rw [show D = K * C⁻¹ * K⁻¹ from rfl, moebiusAct_mul hKC_ne hKinv_ne, hKinv_w,
      moebiusAct_mul hK_ne hCi_ne, hz'_eq, hK_cayley z' hz'_den]
  have hD_zero : moebiusAct D ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    have hKI : moebiusAct K (Complex.I : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
      rw [hK_cayley Complex.I (by ring_nf; simp [Complex.I_ne_zero])]; simp
    have hKinv0 : moebiusAct K⁻¹ ((0 : ℂ) : OnePoint ℂ) = (Complex.I : OnePoint ℂ) := by
      rw [← hKI, moebiusAct_inv_moebiusAct hK_ne]
    rw [show D = K * C⁻¹ * K⁻¹ from rfl, moebiusAct_mul hKC_ne hKinv_ne, hKinv0,
      moebiusAct_mul hK_ne hCi_ne, hC_I, hKI]
  have hD01 : D 0 1 = 0 := by
    rw [moebiusAct_coe, mul_zero, zero_add, mul_zero, zero_add] at hD_zero
    by_cases h11 : D 1 1 = 0
    · simp [projSphere_def, h11] at hD_zero
    · simp only [projSphere_def, Matrix.cons_val_one, h11, ↓reduceIte, Matrix.cons_val_zero,
        OnePoint.coe_eq_coe, div_eq_zero_iff] at hD_zero
      simpa using hD_zero
  set a : ℂ := D 0 0; set c : ℂ := D 1 0
  have hD_11 : a * D 1 1 = 1 := by simpa [Matrix.det_fin_two, hD01] using hD_det
  have ha_ne : a ≠ 0 := left_ne_zero_of_mul_eq_one hD_11
  have hD11 : D 1 1 = a⁻¹ := eq_inv_of_mul_eq_one_right hD_11
  have hDinv_eq : D⁻¹ = Matrix.of ![![a⁻¹, 0], ![-c, a]] := Matrix.inv_eq_right_inv (by
    apply mat2_ext
    · simp [Matrix.mul_apply, Fin.sum_univ_two, a, hD01, ha_ne]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hD01]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, Matrix.one_apply_ne, ne_eq, one_ne_zero,
        not_false_eq_true, c, hD11]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hD11, ha_ne])
  have hD_form : (D⁻¹)ᴴ * signMatrix * D⁻¹ - signMatrix =
      Matrix.of ![![((‖a‖ ^ 2)⁻¹ - ‖c‖ ^ 2 - 1 : ℂ), star c * a],
        ![star a * c, ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)]] := by
    have hstar : (starRingEnd ℂ a)⁻¹ * a⁻¹ = ((‖a‖ ^ 2 : ℂ)⁻¹) := by
      rw [← _root_.mul_inv, Complex.conj_mul']
    rw [hDinv_eq]
    apply mat2_ext
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hstar, Complex.conj_mul', ← sub_eq_add_neg]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · suffices -(‖a‖ : ℂ) ^ 2 + 1 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_mul'] using this
      push_cast; ring
  have hac_le : ‖a‖ ^ 2 + ‖a * c‖ ≤ 1 := by
    have hden_ne : ∀ w : ℂ, ‖w‖ < 1 → c * w + a⁻¹ ≠ 0 := fun w hw h0 ↦ by
      obtain ⟨_, _, hu⟩ := hD_ball w hw
      have hmoeb : moebiusAct D (w : OnePoint ℂ) = ∞ := by
        simp [moebiusAct_coe, projSphere_def, hD11, h0, c]
      exact absurd (hmoeb ▸ hu) (OnePoint.infty_ne_coe _)
    have hnorm_lt : ∀ w : ℂ, ‖w‖ < 1 → ‖a‖ ^ 2 * ‖w‖ < ‖a * c * w + 1‖ := fun w hw ↦ by
      obtain ⟨u, hu_lt, hu_eq⟩ := hD_ball w hw
      have hcw : c * w + a⁻¹ ≠ 0 := hden_ne w hw
      rw [moebiusAct_coe, projSphere_of_snd_ne_zero (by simpa [hD11] using hcw),
        OnePoint.coe_eq_coe] at hu_eq
      have hu_norm : ‖a * w / (c * w + a⁻¹)‖ < 1 := by
        rwa [show a * w / (c * w + a⁻¹) = u by simpa [a, hD01, c, hD11] using hu_eq]
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hcw), norm_mul] at hu_norm
      calc ‖a‖ ^ 2 * ‖w‖ = ‖a‖ * (‖a‖ * ‖w‖) := by ring
        _ < ‖a‖ * ‖c * w + a⁻¹‖ := mul_lt_mul_of_pos_left hu_norm (norm_pos_iff.mpr ha_ne)
        _ = ‖a * (c * w + a⁻¹)‖ := (norm_mul a _).symm
        _ = ‖a * c * w + 1‖ := by rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ha_ne]
    by_cases hc0 : c = 0
    · by_contra! hgt
      let r : ℝ := (‖a‖ ^ 2)⁻¹
      have hlt := hnorm_lt (r : ℂ) (by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact inv_lt_one_of_one_lt₀ (by simpa [hc0] using hgt))
      rw [hc0, mul_zero, zero_mul, zero_add, norm_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)] at hlt
      have hprod : ‖a‖ ^ 2 * r = 1 := mul_inv_cancel₀ (by positivity)
      linarith
    · have hac_pos : 0 < ‖a * c‖ := norm_pos_iff.mpr (mul_ne_zero ha_ne hc0)
      have hac_one : ‖a * c‖ ≤ 1 := by
        by_contra! hgt
        apply hden_ne (-(a * c)⁻¹) (by rw [norm_neg, norm_inv]; exact inv_lt_one_of_one_lt₀ hgt)
        calc c * -(a * c)⁻¹ + a⁻¹ = -(a⁻¹ * (c * c⁻¹)) + a⁻¹ := by
              rw [mul_neg, _root_.mul_inv_rev]; ring
          _ = 0 := by rw [mul_inv_cancel₀ hc0, mul_one, neg_add_cancel]
      by_contra! hgt
      let r : ℝ := (‖a‖ ^ 2 + ‖a * c‖)⁻¹
      have hr0 : 0 < r := inv_pos.mpr (by positivity)
      let w : ℂ := -((r : ℂ) * (star (a * c) / (‖a * c‖ : ℂ)))
      have hw_norm : ‖w‖ = r := by
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_div,
          Complex.norm_real, Real.norm_of_nonneg hac_pos.le, norm_star, div_self hac_pos.ne',
          mul_one]
      have hlt := hnorm_lt w (by rw [hw_norm]; exact inv_lt_one_of_one_lt₀ hgt)
      have hprod : a * c * w = (-(r * ‖a * c‖) : ℝ) := by
        have hconj : a * c * star (a * c) = (‖a * c‖ ^ 2 : ℂ) := by
          rw [mul_comm (a * c), Complex.star_def, Complex.conj_mul']
        calc a * c * w = -((r : ℂ) * ((a * c * star (a * c)) / (‖a * c‖ : ℂ))) := by
              simp only [w]; ring
          _ = -((r : ℂ) * ((‖a * c‖ ^ 2 : ℂ) / (‖a * c‖ : ℂ))) := by rw [hconj]
          _ = (-(r * ‖a * c‖) : ℝ) := by push_cast; field_simp [hac_pos.ne']
      have hrhs : ‖a * c * w + 1‖ = 1 - r * ‖a * c‖ := by
        rw [hprod, show ((-(r * ‖a * c‖) : ℝ) : ℂ) + 1 = ((1 - r * ‖a * c‖ : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by nlinarith [inv_lt_one_of_one_lt₀ hgt])]
      rw [hw_norm, hrhs] at hlt
      have hsum : (‖a‖ ^ 2 + ‖a * c‖) * r = 1 := mul_inv_cancel₀ (by linarith)
      linarith
  have hpsd_D : ((D⁻¹)ᴴ * signMatrix * D⁻¹ - signMatrix).PosSemidef := by
    rw [hD_form]; exact posSemidef_disk_normal ha_ne hac_le
  rw [← h2K] at hpsd_D
  have hpsd_conj : ((K⁻¹)ᴴ * jFormMatrix C * K⁻¹).PosSemidef := by
    simpa [smul_smul] using hpsd_D.smul (inv_pos.mpr (by norm_num : (0 : ℝ) < 2)).le
  exact (posSemidef_conj_iff_of_isUnit hKinv_unit).mp hpsd_conj

/-- **Remling Lemma 3.9** (closed upper half-sphere form): $i (B^* J B - J) \ge 0$ if and only if
$B^{-1}$ leaves the closed upper half-sphere invariant. -/
theorem posSemidef_jFormMatrix_iff_closedUpperHalfSphere {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : B.det = 1) :
    (jFormMatrix B).PosSemidef ↔
      ∀ w ∈ closedUpperHalfSphere, moebiusAct B⁻¹ w ∈ closedUpperHalfSphere :=
  ⟨fun hpsd _ hw ↦ moebiusAct_inv_mem_closedUpperHalfSphere_of_posSemidef hB hpsd hw,
    fun hmap ↦ (posSemidef_jFormMatrix_iff hB).mpr fun w hw ↦
      hmap w (openUpperHalfSphere_subset_closedUpperHalfSphere hw)⟩

/-- A matrix-valued entire function $A : \mathbb{C} \to M_2(\mathbb{C})$ is an entire real
$\mathrm{SL}(2)$ function if it has entire entries, $\det A(z) = 1$ everywhere, and real entries
on $\mathbb{R}$. -/
def IsEntireRealSL2 (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (∀ i j, Differentiable ℂ (fun z ↦ A z i j)) ∧
    (∀ z : ℂ, (A z).det = 1) ∧
    (∀ x : ℝ, ∀ i j, (A x i j).im = 0)

@[simp, grind =] theorem isEntireRealSL2_iff (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    IsEntireRealSL2 A ↔
      (∀ i j, Differentiable ℂ (fun z ↦ A z i j)) ∧
        (∀ z : ℂ, (A z).det = 1) ∧ (∀ x : ℝ, ∀ i j, (A x i j).im = 0) := Iff.rfl

/-- The constant identity matrix function belongs to `IsEntireRealSL2`. -/
theorem isEntireRealSL2_one : IsEntireRealSL2 (fun _ ↦ 1) :=
  ⟨fun _ _ ↦ differentiable_const _, fun _ ↦ Matrix.det_one, fun _ i j ↦ by
    fin_cases i <;> fin_cases j <;> simp⟩

/-- Any constant matrix in $\mathrm{SL}(2, \mathbb{R})$ defines an `IsEntireRealSL2` function. -/
theorem isEntireRealSL2_const_liftRealMatrix {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.det = 1) :
    IsEntireRealSL2 (fun _ ↦ liftRealMatrix S) :=
  ⟨fun _ _ ↦ differentiable_const _, fun _ ↦ by simp [hS], fun _ _ _ ↦ by simp⟩

/-- Pointwise products preserve `IsEntireRealSL2`. -/
theorem IsEntireRealSL2.mul {A B : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsEntireRealSL2 A) (hB : IsEntireRealSL2 B) : IsEntireRealSL2 (fun z ↦ A z * B z) := by
  refine ⟨fun i j ↦ ?_, fun z ↦ by simp [Matrix.det_mul, hA.2.1 z, hB.2.1 z], fun x i j ↦ ?_⟩
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hA.1 i 0).mul (hB.1 0 j)).add ((hA.1 i 1).mul (hB.1 1 j))
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Complex.add_im, Complex.mul_im, hA.2.2 x,
      hB.2.2 x]; ring

/-- Pointwise inversion preserves `IsEntireRealSL2`. -/
theorem IsEntireRealSL2.inv {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hA : IsEntireRealSL2 A) :
    IsEntireRealSL2 (fun z ↦ (A z)⁻¹) := by
  have hinv : ∀ z : ℂ, (A z)⁻¹ = Matrix.of ![![A z 1 1, -A z 0 1], ![-A z 1 0, A z 0 0]] :=
    fun z ↦ by rw [inv_eq_symplecticJ_conj_of_det_eq_one (hA.2.1 z)]; apply mat2_ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨fun i j ↦ ?_, fun z ↦ by simp [Matrix.det_nonsing_inv, hA.2.1 z], fun x i j ↦ ?_⟩
  · simp only [hinv]; fin_cases i <;> fin_cases j <;> simp [hA.1]
  · simp only [hinv]; fin_cases i <;> fin_cases j <;> simp [hA.2.2 x]

/-- Reflection conjugation $A \mapsto \sigma A \sigma$ preserves `IsEntireRealSL2`. -/
theorem IsEntireRealSL2.conjSign {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hA : IsEntireRealSL2 A) :
    IsEntireRealSL2 (fun z ↦ signMatrix * A z * signMatrix) := by
  have hS : ∀ z : ℂ, signMatrix * A z * signMatrix =
      Matrix.of ![![A z 0 0, -A z 0 1], ![-A z 1 0, A z 1 1]] := fun z ↦ by
    apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨fun i j ↦ ?_, fun z ↦ by simp [Matrix.det_mul, hA.2.1 z], fun x i j ↦ ?_⟩
  · simp only [hS]; fin_cases i <;> fin_cases j <;> simp [hA.1]
  · simp only [hS]; fin_cases i <;> fin_cases j <;> simp [hA.2.2 x]

private lemma differentiable_conj_comp_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) := by
  intro z₀
  have hc := (hf (starRingEnd ℂ z₀)).hasDerivAt
  suffices h : HasDerivAt (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z)))
      (starRingEnd ℂ (deriv f (starRingEnd ℂ z₀))) z₀ from h.differentiableAt
  rw [hasDerivAt_iff_tendsto_slope] at hc ⊢
  have hcomp : Tendsto (fun z : ℂ ↦ starRingEnd ℂ z) (𝓝[≠] z₀) (𝓝[≠] (starRingEnd ℂ z₀)) :=
    Complex.continuous_conj.continuousWithinAt.tendsto_nhdsWithin fun _ hz h ↦
      hz ((starRingEnd ℂ).injective h)
  refine (Complex.continuous_conj.continuousAt.tendsto.comp hc |>.comp hcomp).congr'
    (Eventually.of_forall fun z ↦ ?_)
  simp [slope_def_field, map_sub, map_div₀]

/-- Schwarz reflection for entire real $\mathrm{SL}(2)$ matrix functions:
$A(\bar{z}) = \overline{A(z)}$. -/
theorem IsEntireRealSL2.apply_conj {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsEntireRealSL2 A) (z : ℂ) : A (starRingEnd ℂ z) = (A z).map (starRingEnd ℂ) := by
  ext i j
  let f : ℂ → ℂ := fun w ↦ A w i j
  let g : ℂ → ℂ := fun w ↦ starRingEnd ℂ (A (starRingEnd ℂ w) i j)
  have hreal : ∀ x : ℝ, f x = g x := fun x ↦ by
    simp only [f, g, Complex.conj_ofReal]
    exact (Complex.conj_eq_iff_im.mpr (hA.2.2 x i j)).symm
  simpa [f, g] using congrFun (Differentiable.eq_of_ofReal_eq (hA.1 i j)
    (differentiable_conj_comp_conj (hA.1 i j)) hreal) (starRingEnd ℂ z)

/-- A transfer matrix function is an entire real $\mathrm{SL}(2)$ matrix function normalized by
$A(0) = I$ and satisfying the $J$-contractive condition $i(A(z)^* J A(z) - J) \ge 0$ on the open
upper half-plane. -/
def IsTransferMatrixFun (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  IsEntireRealSL2 A ∧ A 0 = 1 ∧
    ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, (jFormMatrix (A z)).PosSemidef

@[simp, grind =] theorem isTransferMatrixFun_iff (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    IsTransferMatrixFun A ↔
      IsEntireRealSL2 A ∧ A 0 = 1 ∧
        ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, (jFormMatrix (A z)).PosSemidef := Iff.rfl

/-- The constant identity matrix function is a transfer matrix function. -/
theorem isTransferMatrixFun_one : IsTransferMatrixFun (fun _ ↦ 1) :=
  ⟨isEntireRealSL2_one, rfl, fun _ _ ↦ by simp [Matrix.PosSemidef.zero]⟩

/-- The class `IsTransferMatrixFun` is closed under pointwise matrix multiplication. -/
theorem IsTransferMatrixFun.mul {A B : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsTransferMatrixFun A) (hB : IsTransferMatrixFun B) :
    IsTransferMatrixFun (fun z ↦ A z * B z) := by
  refine ⟨hA.1.mul hB.1, by simp [hA.2.1, hB.2.1], fun z hz ↦ ?_⟩
  rw [jFormMatrix_mul]; exact ((hA.2.2 z hz).conjTranspose_mul_mul_same (B z)).add (hB.2.2 z hz)

/-- **Remling Lemma 4.14**: The transformation $A(z) \mapsto \sigma A(z)^{-1} \sigma$ preserves
the class `IsTransferMatrixFun`. -/
theorem isTransferMatrixFun_conjSign_inv {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsTransferMatrixFun A) :
    IsTransferMatrixFun (fun z ↦ signMatrix * (A z)⁻¹ * signMatrix) := by
  refine ⟨hA.1.inv.conjSign, by simp [hA.2.1], fun z hz ↦ ?_⟩
  rw [jFormMatrix_conjSign_inv (by rw [hA.1.2.1 z]; exact isUnit_one)]
  exact (hA.2.2 z hz).conjTranspose_mul_mul_same ((A z)⁻¹ * signMatrix)

/-- Equivalence form of **Remling Lemma 4.14**: $\sigma A(z)^{-1} \sigma$ is a transfer matrix
function if and only if $A$ is. -/
theorem isTransferMatrixFun_conjSign_inv_iff (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    IsTransferMatrixFun (fun z ↦ signMatrix * (A z)⁻¹ * signMatrix) ↔ IsTransferMatrixFun A := by
  refine ⟨fun h ↦ ?_, isTransferMatrixFun_conjSign_inv⟩
  have hinv : ∀ z : ℂ, A z = signMatrix * (signMatrix * (A z)⁻¹ * signMatrix)⁻¹ * signMatrix := by
    intro z
    have hdet_inv : (A z)⁻¹.det = 1 := by
      simpa [Matrix.det_mul] using h.1.2.1 z
    have hu : IsUnit (A z).det := by
      by_contra hnu
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hnu, Matrix.det_zero] at hdet_inv
      norm_num at hdet_inv
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, signMatrix_inv, Matrix.nonsing_inv_nonsing_inv _ hu]
    simp only [← mul_assoc, signMatrix_sq, one_mul]; rw [mul_assoc, signMatrix_sq, mul_one]
  simpa only [← hinv] using isTransferMatrixFun_conjSign_inv h

/-- Polynomial singular-interval transfer matrix $I + p(z) J P$. -/
noncomputable def singularFactor (p : Polynomial ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 + (Polynomial.aeval z p) • (symplecticJ * liftRealMatrix P)

/-- Linear singular-interval transfer matrix $I + L z J P$. -/
noncomputable def linearSingularFactor (L : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 + ((L : ℂ) * z) • (symplecticJ * liftRealMatrix P)

theorem singularFactor_def (p : Polynomial ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    singularFactor p P z = 1 + (Polynomial.aeval z p) • (symplecticJ * liftRealMatrix P) := by rfl

theorem linearSingularFactor_def (L : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    linearSingularFactor L P z = 1 + ((L : ℂ) * z) • (symplecticJ * liftRealMatrix P) := by rfl

/-- A linear singular factor equals `singularFactor (C L * X) P`. -/
theorem linearSingularFactor_eq_singularFactor (L : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    linearSingularFactor L P z = singularFactor (Polynomial.C L * Polynomial.X) P z := by
  simp [linearSingularFactor_def, singularFactor_def]

@[simp, grind =] theorem singularFactor_zero_eval (p : Polynomial ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (h0 : p.eval 0 = 0) : singularFactor p P 0 = 1 := by
  have hae : Polynomial.aeval (0 : ℂ) p = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, h0,
      map_zero]
  simp [singularFactor_def, hae]

@[simp, grind =] theorem linearSingularFactor_zero (L : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    linearSingularFactor L P 0 = 1 := by simp [linearSingularFactor_def]

/-- Product of two singular factors with the same projection adds their polynomials. -/
theorem singularFactor_mul_same (p q : Polynomial ℝ) {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsRankOneProj P) (z : ℂ) :
    singularFactor p P z * singularFactor q P z = singularFactor (p + q) P z := by
  simp only [singularFactor_def, map_add, one_add_smul_symplecticJ_mul_liftRealMatrix_mul hP]

/-- Inverse of a singular factor negates its polynomial. -/
theorem singularFactor_inv (p : Polynomial ℝ) {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsRankOneProj P) (z : ℂ) : (singularFactor p P z)⁻¹ = singularFactor (-p) P z := by
  simp only [singularFactor_def, map_neg, one_add_smul_symplecticJ_mul_liftRealMatrix_inv hP,
    sub_eq_add_neg, neg_smul]

/-- Product of two linear singular factors with the same projection adds their lengths. -/
theorem linearSingularFactor_mul_same (L₁ L₂ : ℝ) {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsRankOneProj P) (z : ℂ) :
    linearSingularFactor L₁ P z * linearSingularFactor L₂ P z =
      linearSingularFactor (L₁ + L₂) P z := by
  simp only [linearSingularFactor_def, one_add_smul_symplecticJ_mul_liftRealMatrix_mul hP,
    Complex.ofReal_add, add_mul]

/-- Inverse of a linear singular factor negates its length. -/
theorem linearSingularFactor_inv (L : ℝ) {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsRankOneProj P) (z : ℂ) :
    (linearSingularFactor L P z)⁻¹ = linearSingularFactor (-L) P z := by
  simp only [linearSingularFactor_def, one_add_smul_symplecticJ_mul_liftRealMatrix_inv hP,
    Complex.ofReal_neg, neg_mul, sub_eq_add_neg, neg_smul]

/-- Every polynomial singular factor `singularFactor p P` lies in `IsEntireRealSL2`. -/
theorem isEntireRealSL2_singularFactor (p : Polynomial ℝ) {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsRankOneProj P) : IsEntireRealSL2 (singularFactor p P) := by
  refine ⟨fun i j ↦ ?_, fun z ↦ det_one_add_smul_symplecticJ_mul_liftRealMatrix hP _,
    fun x i j ↦ ?_⟩
  · simp only [singularFactor_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine (differentiable_const _).add ?_
    have hpoly : Differentiable ℂ (fun z : ℂ ↦ Polynomial.aeval z p) := by
      rw [show (fun z : ℂ ↦ Polynomial.aeval z p) =
          fun z : ℂ ↦ (p.map (algebraMap ℝ ℂ)).eval z from funext fun z ↦ by
            rw [Polynomial.aeval_def, Polynomial.eval_map]]
      exact (p.map (algebraMap ℝ ℂ)).differentiable
    exact hpoly.mul_const _
  · have hae : Polynomial.aeval (x : ℂ) p = ((p.eval x : ℝ) : ℂ) := by
      rw [← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply, Complex.coe_algebraMap,
        Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
    simp only [singularFactor_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      ← liftRealMatrix_symplecticJReal, ← liftRealMatrix_mul, liftRealMatrix_apply, hae,
      ← Complex.ofReal_mul, Complex.add_im, Complex.ofReal_im, add_zero]
    fin_cases i <;> fin_cases j <;> simp

/-- Every linear singular factor `linearSingularFactor L P` lies in `IsEntireRealSL2`. -/
theorem isEntireRealSL2_linearSingularFactor (L : ℝ) {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsRankOneProj P) : IsEntireRealSL2 (linearSingularFactor L P) := by
  rw [show linearSingularFactor L P = singularFactor (Polynomial.C L * Polynomial.X) P from
    funext (linearSingularFactor_eq_singularFactor L P)]
  exact isEntireRealSL2_singularFactor _ hP

private lemma jFormMatrix_one_add_smul_symplecticJ_mul_liftRealMatrix
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : IsRankOneProj P) (c : ℂ) :
    jFormMatrix (1 + c • (symplecticJ * liftRealMatrix P)) =
      (2 * c.im) • liftRealMatrix P := by
  have hPT : (liftRealMatrix P)ᴴ = liftRealMatrix P := by
    rw [liftRealMatrix_conjTranspose, (isRankOneProj_iff P).mp hP |>.1]
  have hPJP : liftRealMatrix P * symplecticJ * liftRealMatrix P = 0 :=
    liftRealMatrix_mul_symplecticJ_mul_self_of_isRankOneProj hP
  have hconj : (1 + c • (symplecticJ * liftRealMatrix P))ᴴ =
      1 + star c • (-liftRealMatrix P * symplecticJ) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, hPT, symplecticJ_conjTranspose, mul_neg, neg_mul]
  rw [jFormMatrix_def, hconj]
  have hcalc : (1 + star c • (-liftRealMatrix P * symplecticJ)) * symplecticJ *
      (1 + c • (symplecticJ * liftRealMatrix P)) - symplecticJ =
      (star c - c) • liftRealMatrix P := by
    have h1 : (-liftRealMatrix P * symplecticJ) * symplecticJ = liftRealMatrix P := by
      rw [neg_mul, neg_mul, mul_assoc, symplecticJ_sq, mul_neg_one, neg_neg]
    have h2 : symplecticJ * (symplecticJ * liftRealMatrix P) = -liftRealMatrix P := by
      rw [← mul_assoc, symplecticJ_sq, neg_mul, one_mul]
    have h3 : liftRealMatrix P * (symplecticJ * liftRealMatrix P) = 0 := by rw [← mul_assoc, hPJP]
    simp only [mul_add, add_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, h1, h2, h3,
      smul_zero, add_zero, sub_eq_add_neg, add_assoc]
    rw [smul_neg, add_smul, neg_smul]; abel
  rw [hcalc, smul_smul, show (2 * c.im) • liftRealMatrix P =
    ((2 * c.im : ℝ) : ℂ) • liftRealMatrix P from (Complex.coe_smul _ _).symm]
  congr 1; apply Complex.ext
  · simp only [Complex.mul_re, Complex.I_re, Complex.sub_re, Complex.star_def, Complex.conj_re,
      sub_self, mul_zero, Complex.I_im, Complex.sub_im, Complex.conj_im, one_mul, zero_sub,
      Complex.ofReal_re]
    ring
  · simp

private lemma posSemidef_liftRealMatrix_of_isRankOneProj {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsRankOneProj P) : (liftRealMatrix P).PosSemidef := by
  obtain ⟨v, hv, rfl⟩ := isRankOneProj_iff_exists_orthProjVec.mp hP
  have hvec : liftRealMatrix (orthProjVec v) =
      ((v 0 ^ 2 + v 1 ^ 2)⁻¹ : ℝ) •
        Matrix.vecMulVec (Complex.ofReal ∘ v) (star (Complex.ofReal ∘ v)) := by
    apply mat2_ext <;> simp [orthProjVec_apply, Matrix.vecMulVec_apply]
  rw [hvec]
  exact (Matrix.posSemidef_vecMulVec_self_star (Complex.ofReal ∘ v)).smul
    (inv_nonneg.mpr (sum_sq_pos_of_ne_zero hv).le)

/-- A linear singular factor $I + L z J P$ (with $P$ a rank-one orthogonal projection) belongs to
`IsTransferMatrixFun` if and only if $L \ge 0$. -/
theorem isTransferMatrixFun_linearSingularFactor_iff {L : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsRankOneProj P) : IsTransferMatrixFun (linearSingularFactor L P) ↔ 0 ≤ L := by
  refine ⟨fun htm ↦ ?_, fun hL ↦ ?_⟩
  · have hpsd := htm.2.2 Complex.I (by simp [UpperHalfPlane.upperHalfPlaneSet])
    rw [linearSingularFactor_def,
      jFormMatrix_one_add_smul_symplecticJ_mul_liftRealMatrix hP] at hpsd
    have htr := hpsd.trace_nonneg
    rw [Matrix.trace_smul, liftRealMatrix_trace, ((isRankOneProj_iff P).mp hP).2.2,
      Complex.ofReal_one, Complex.real_smul, mul_one,
      show ((L : ℂ) * Complex.I).im = L by simp] at htr
    simp only [Complex.le_def, Complex.zero_re, Complex.ofReal_re] at htr
    linarith
  · refine ⟨isEntireRealSL2_linearSingularFactor L hP, linearSingularFactor_zero L P,
      fun z hz ↦ ?_⟩
    rw [linearSingularFactor_def, jFormMatrix_one_add_smul_symplecticJ_mul_liftRealMatrix hP]
    have him : 0 ≤ 2 * ((L : ℂ) * z).im := by
      have hz0 : 0 < z.im := hz
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      nlinarith
    exact (posSemidef_liftRealMatrix_of_isRankOneProj hP).smul him

end CanonicalSystem
