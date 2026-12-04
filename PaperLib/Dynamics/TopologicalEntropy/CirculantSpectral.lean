module

public import PaperLib.Dynamics.Algebraic.MahlerEntropy
public import PaperLib.Dynamics.TopologicalEntropy.LawtonMahler
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Spectral, Circulant DFT, and Torus-Measure Helpers for Algebraic Entropy

This module provides the shared linear-algebraic, discrete-Fourier, torus-volume, and
monomial-shift infrastructure used in the proof of the Lind–Schmidt–Ward Mahler-measure entropy
theorem (`PaperLib.Dynamics.TopologicalEntropy.MahlerEntropyUpper` and
`PaperLib.Dynamics.TopologicalEntropy.MahlerEntropyLower`).

## Main declarations

- `PaperLib.Dynamics.TopologicalEntropy.det_le_det_add_smul_one`,
  `PaperLib.Dynamics.TopologicalEntropy.det_mul_pow_le_det_fromBlocks`,
  `PaperLib.Dynamics.TopologicalEntropy.det_gram_eq_div_sq`: spectral, Schur-complement, and
  Weinstein–Aronszajn determinant inequalities.
- `PaperLib.Dynamics.TopologicalEntropy.circulantMat`,
  `PaperLib.Dynamics.TopologicalEntropy.det_circulant_mul_transpose_add_smul_one`: unitary DFT
  diagonalization of $(\mathbb{Z}/n\mathbb{Z})^d$-circulant convolution matrices.
- `PaperLib.Dynamics.TopologicalEntropy.volume_mk_image_eq`,
  `PaperLib.Dynamics.TopologicalEntropy.volume_ellipsoid_ge`: torus quotient volume preservation on
  $(-1/2, 1/2]^\iota$ and ellipsoid volume lower bound via `CFC.sqrt`.
- `PaperLib.Dynamics.TopologicalEntropy.tendsto_riemann_sum_torus`,
  `PaperLib.Dynamics.TopologicalEntropy.tendsto_log_norm_sq_add_eta`: torus Riemann-sum convergence
  and regularized log-modulus dominated convergence.
- `PaperLib.Dynamics.TopologicalEntropy.exists_nonneg_shift`,
  `PaperLib.Dynamics.TopologicalEntropy.principalSubgroup_uMonomial_mul`,
  `PaperLib.Dynamics.TopologicalEntropy.zdTopologicalEntropy_principalSubshift_uMonomial_mul`:
  reduction of principal algebraic subshifts to Laurent polynomials with nonnegative exponent
  support.

## References

- D. Lind, K. Schmidt, and T. Ward, *Mahler measure and entropy for commuting automorphisms of
  compact groups*, Invent. Math. **101** (1990), no. 3, 593–629, Theorem 3.1,
  DOI: `10.1007/BF01231517`.
- K. Schmidt, *Dynamical Systems of Algebraic Origin*, Progress in Mathematics **128**,
  Birkhäuser, Basel, 1995, Theorem 18.1, ISBN: `978-3-7643-5174-8`.
-/

public section

open Filter Function MeasureTheory Set Topology UniformSpace UnitAddTorus
open scoped BigOperators ENNReal NNReal Matrix MatrixOrder

namespace PaperLib.Dynamics.TopologicalEntropy

open _root_.Dynamics

/-! ### Section 1: Spectral, Schur-Complement, and Gram Determinant Inequalities -/

section MatrixBounds

private lemma prod_le_prod_real {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma det_add_smul_one_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (η : ℝ) :
    (A + η • (1 : Matrix ι ι ℝ)).det = ∏ i : ι, (hA.eigenvalues i + η) := by
  let U := hA.eigenvectorUnitary
  have hdiag : Matrix.diagonal (fun i : ι ↦ hA.eigenvalues i + η) =
      Matrix.diagonal hA.eigenvalues + η • (1 : Matrix ι ι ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hspec := hA.spectral_theorem
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hspec
  have hconj : A + η • (1 : Matrix ι ι ℝ) =
      Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
        (Matrix.diagonal (fun i : ι ↦ hA.eigenvalues i + η)) := by
    rw [hdiag, map_add, map_smul, map_one, ← hspec]
  rw [hconj, Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul,
    mul_comm _ (Matrix.diagonal _).det, mul_assoc, ← Matrix.det_mul]
  rw [show (U : Matrix ι ι ℝ) * star (U : Matrix ι ι ℝ) = 1 from U.2.2,
    Matrix.det_one, mul_one, Matrix.det_diagonal]

lemma det_le_det_add_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {η : ℝ} (hη : 0 ≤ η) :
    A.det ≤ (A + η • (1 : Matrix ι ι ℝ)).det := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues, det_add_smul_one_eq_prod hA.isHermitian η]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  exact prod_le_prod_real (fun i _ ↦ hA.eigenvalues_nonneg i) (fun i _ ↦ by linarith)

private lemma pow_card_le_det_of_sub_smul_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hS : (S - η • (1 : Matrix ι ι ℝ)).PosSemidef) :
    η ^ Fintype.card ι ≤ S.det := by
  have hEq : S = (S - η • (1 : Matrix ι ι ℝ)) + η • (1 : Matrix ι ι ℝ) := by abel
  rw [hEq, det_add_smul_one_eq_prod hS.isHermitian η, ← Finset.card_univ, ← Finset.prod_const]
  exact prod_le_prod_real (fun _ _ ↦ hη) (fun i _ ↦ by linarith [hS.eigenvalues_nonneg i])

private lemma posDef_of_sub_smul_posSemidef {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {η : ℝ} (hη : 0 < η)
    (hA : (A - η • (1 : Matrix ι ι ℝ)).PosSemidef) : A.PosDef := by
  let _ := Fintype.ofFinite ι
  have hEq : A = (A - η • (1 : Matrix ι ι ℝ)) + η • (1 : Matrix ι ι ℝ) := by abel
  rw [hEq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · exact hA.isHermitian.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all η))
  · have h1 : 0 ≤ x ⬝ᵥ ((A - η • (1 : Matrix ι ι ℝ)) *ᵥ x) := by
      simpa using hA.dotProduct_mulVec_nonneg x
    have h2 : 0 < x ⬝ᵥ x := by
      obtain ⟨i₀, hi₀⟩ : ∃ i : ι, x i ≠ 0 := by
        by_contra h0; push Not at h0; exact hx (funext h0)
      have hterm : 0 < x i₀ * x i₀ := mul_self_pos.mpr hi₀
      have hle : x i₀ * x i₀ ≤ ∑ i : ι, x i * x i :=
        Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (x i)) (Finset.mem_univ i₀)
      exact lt_of_lt_of_le hterm hle
    simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    nlinarith

lemma det_mul_pow_le_det_fromBlocks {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℝ} {B : Matrix α β ℝ} {D : Matrix β β ℝ}
    {η : ℝ} (hη : 0 < η)
    (hM : (Matrix.fromBlocks A B Bᵀ D - η • (1 : Matrix (α ⊕ β) (α ⊕ β) ℝ)).PosSemidef) :
    A.det * η ^ Fintype.card β ≤ (Matrix.fromBlocks A B Bᵀ D).det := by
  have hA_sub : (A - η • (1 : Matrix α α ℝ)).PosSemidef := by
    have hsub := hM.submatrix Sum.inl
    convert hsub using 1
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hA_pd : A.PosDef := posDef_of_sub_smul_posSemidef hη hA_sub
  have hA_det_pos : 0 < A.det := by
    rw [hA_pd.isHermitian.det_eq_prod_eigenvalues]
    exact Finset.prod_pos fun i _ ↦ hA_pd.eigenvalues_pos i
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA_det_pos.ne'
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A hA_unit
  have hinv_eq : ⅟A = A⁻¹ := by
    rw [Matrix.inv_eq_right_inv (mul_invOf_self A)]
  have hA_symm : Aᵀ = A := hA_pd.isHermitian.eq
  have hinv_symm : (A⁻¹)ᵀ = A⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hA_symm]
  let S : Matrix β β ℝ := D - Bᵀ * A⁻¹ * B
  have hdot_elim : ∀ (a c : α → ℝ) (b d : β → ℝ),
      Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := fun a c b d ↦ by
    simp [dotProduct, Fintype.sum_sum_type]
  have hS_sub : (S - η • (1 : Matrix β β ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      have hD_symm : Dᵀ = D := by
        have hM_symm : (Matrix.fromBlocks A B Bᵀ D)ᵀ = Matrix.fromBlocks A B Bᵀ D := by
          have := hM.isHermitian.eq
          have h1 : (Matrix.fromBlocks A B Bᵀ D -
              η • (1 : Matrix (α ⊕ β) (α ⊕ β) ℝ))ᵀ =
              (Matrix.fromBlocks A B Bᵀ D)ᵀ - η • (1 : Matrix (α ⊕ β) (α ⊕ β) ℝ) := by
            simp [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
          rw [Matrix.conjTranspose_eq_transpose_of_trivial, h1] at this
          exact sub_left_inj.mp this
        ext i j
        have := congrFun (congrFun hM_symm (Sum.inr i)) (Sum.inr j)
        simpa [Matrix.transpose_apply] using this
      simp only [S, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        hD_symm, hinv_symm, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_assoc]
    · let u : α → ℝ := -(A⁻¹ *ᵥ (B *ᵥ w))
      let x : α ⊕ β → ℝ := Sum.elim u w
      have hx_nonneg : 0 ≤ x ⬝ᵥ ((Matrix.fromBlocks A B Bᵀ D -
          η • (1 : Matrix (α ⊕ β) (α ⊕ β) ℝ)) *ᵥ x) := by
        simpa using hM.dotProduct_mulVec_nonneg x
      have hMx : Matrix.fromBlocks A B Bᵀ D *ᵥ x = Sum.elim (0 : α → ℝ) (S *ᵥ w) := by
        rw [Matrix.fromBlocks_mulVec]
        congr 1
        · simp only [x, Sum.elim_comp_inl, Sum.elim_comp_inr, u, Matrix.mulVec_neg,
            Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA_unit,
            Matrix.one_mul, neg_add_cancel]
        · simp only [x, Sum.elim_comp_inl, Sum.elim_comp_inr, u, S, Matrix.mulVec_neg,
            Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          abel
      have hxMx : x ⬝ᵥ (Matrix.fromBlocks A B Bᵀ D *ᵥ x) = w ⬝ᵥ (S *ᵥ w) := by
        rw [hMx, hdot_elim, dotProduct_zero, zero_add]
      have hxx : x ⬝ᵥ x = u ⬝ᵥ u + w ⬝ᵥ w := hdot_elim u u w w
      have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, hxMx, hxx] at hx_nonneg
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      nlinarith
  rw [Matrix.det_fromBlocks₁₁, hinv_eq]
  exact mul_le_mul_of_nonneg_left (pow_card_le_det_of_sub_smul_posSemidef hη.le hS_sub)
    hA_det_pos.le

lemma det_gram_eq_div_sq {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (TE : Matrix α α ℝ) (TB : Matrix α β ℝ) (hTE : TE.det ≠ 0) :
    let S : Matrix α β ℝ := -(TE⁻¹ * TB)
    ((1 : Matrix β β ℝ) + Sᵀ * S).det * TE.det ^ 2 = (TE * TEᵀ + TB * TBᵀ).det := by
  intro S
  have hunit : IsUnit TE.det := isUnit_iff_ne_zero.mpr hTE
  rw [Matrix.det_one_add_mul_comm]
  have hTE_S : TE * S = -TB := by
    simp only [S, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv TE hunit,
      Matrix.one_mul]
  have hprod : TE * ((1 : Matrix α α ℝ) + S * Sᵀ) * TEᵀ = TE * TEᵀ + TB * TBᵀ := by
    calc TE * ((1 : Matrix α α ℝ) + S * Sᵀ) * TEᵀ
        = TE * TEᵀ + (TE * S) * (Sᵀ * TEᵀ) := by
            rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
            simp only [Matrix.mul_assoc]
      _ = TE * TEᵀ + (TE * S) * (TE * S)ᵀ := by rw [Matrix.transpose_mul]
      _ = TE * TEᵀ + TB * TBᵀ := by
            rw [hTE_S, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  linarith [hdet]

end MatrixBounds

/-! ### Section 2: Unitary DFT Determinant of Circulant Matrices on $(\mathbb{Z}/n\mathbb{Z})^d$ -/

section CirculantDFT

/-- The $(\mathbb{Z}/n\mathbb{Z})^d$-circulant convolution matrix associated to a Laurent
polynomial $f \in R_d$. -/
noncomputable def circulantMat (d : ℕ) (f : LaurentPolynomialZ d) (n : ℕ) :
    Matrix (Fin d → ZMod n) (Fin d → ZMod n) ℝ :=
  fun g h ↦ f.coeff.sum fun m c ↦ if h = g + fun i ↦ (m i : ZMod n) then (c : ℝ) else 0

lemma circulantMat_apply (d : ℕ) (f : LaurentPolynomialZ d) (n : ℕ)
    (g h : Fin d → ZMod n) :
    circulantMat d f n g h =
      f.coeff.sum fun m c ↦ if h = g + fun i ↦ (m i : ZMod n) then (c : ℝ) else 0 := by rfl

private lemma sum_zmod_exp_eq_zero {n : ℕ} [NeZero n] {a : ZMod n} (ha : a ≠ 0) :
    ∑ x : ZMod n,
      Complex.exp (2 * ↑Real.pi * Complex.I * ((x * a).val : ℂ) / (n : ℂ)) = 0 := by
  have hn_pos : 0 < n := NeZero.pos n
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  set ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * (a.val : ℂ) / (n : ℂ))
  have hterm : ∀ x : ZMod n,
      Complex.exp (2 * ↑Real.pi * Complex.I * ((x * a).val : ℂ) / (n : ℂ)) = ζ ^ x.val := by
    intro x
    rw [← Complex.exp_nat_mul]
    have hmod : (x.val * a.val : ℕ) % n = (x * a).val := by rw [ZMod.val_mul]
    have hdiv : ∃ q : ℕ, (x.val * a.val : ℕ) = (x * a).val + q * n :=
      ⟨(x.val * a.val) / n, by rw [← hmod]; linarith [Nat.div_add_mod (x.val * a.val) n]⟩
    obtain ⟨q, hq⟩ := hdiv
    have hqC : (x.val : ℂ) * (a.val : ℂ) = ((x * a).val : ℂ) + (q : ℂ) * (n : ℂ) := by
      exact_mod_cast hq
    have hexp : (x.val : ℂ) * (2 * ↑Real.pi * Complex.I * (a.val : ℂ) / (n : ℂ)) =
        2 * ↑Real.pi * Complex.I * ((x * a).val : ℂ) / (n : ℂ) +
        (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      have h1 : (x.val : ℂ) * (2 * ↑Real.pi * Complex.I * (a.val : ℂ) / (n : ℂ)) =
          2 * ↑Real.pi * Complex.I * ((x.val : ℂ) * (a.val : ℂ)) / (n : ℂ) := by ring
      rw [h1, hqC]
      field_simp [hn_ne]
    rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  simp_rw [hterm]
  have hsum_eq : ∑ x : ZMod n, ζ ^ x.val = ∑ j ∈ Finset.range n, ζ ^ j := by
    refine Finset.sum_nbij (fun x : ZMod n ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr x.val_lt)
      (fun x _ y _ h ↦ ZMod.val_injective n h) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    refine ⟨(j : ZMod n), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩
  rw [hsum_eq]
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hpiI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hk' : (a.val : ℂ) / (n : ℂ) = (k : ℂ) := by
      have : (2 * ↑Real.pi * Complex.I) * ((a.val : ℂ) / (n : ℂ)) =
          (2 * ↑Real.pi * Complex.I) * (k : ℂ) := by
        calc (2 * ↑Real.pi * Complex.I) * ((a.val : ℂ) / (n : ℂ))
            = 2 * ↑Real.pi * Complex.I * (a.val : ℂ) / (n : ℂ) := by ring
          _ = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := hk
          _ = (2 * ↑Real.pi * Complex.I) * (k : ℂ) := by ring
      exact mul_left_cancel₀ hpiI this
    have hmul : (a.val : ℂ) = (k : ℂ) * (n : ℂ) := (div_eq_iff hn_ne).mp hk'
    have hmulZ : (a.val : ℤ) = k * (n : ℤ) := by exact_mod_cast hmul
    have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h0 ↦ ha ((ZMod.val_eq_zero a).mp h0)
    have ha_lt : a.val < n := a.val_lt
    have hk_pos : 0 < k := by nlinarith
    have hk_lt : k < 1 := by nlinarith
    omega
  rw [geom_sum_eq hζ_ne1]
  have hζ_pow : ζ ^ n = 1 := by
    rw [← Complex.exp_nat_mul]
    have hmul : (n : ℂ) * (2 * ↑Real.pi * Complex.I * (a.val : ℂ) / (n : ℂ)) =
        (a.val : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      field_simp [hn_ne]
    rw [hmul, Complex.exp_nat_mul_two_pi_mul_I]
  rw [hζ_pow, sub_self, zero_div]

lemma det_circulant_mul_transpose_add_smul_one {d n : ℕ} [NeZero n]
    (f : LaurentPolynomialZ d) (η : ℝ) :
    (circulantMat d f n * (circulantMat d f n)ᵀ + η • (1 : Matrix (Fin d → ZMod n) _ ℝ)).det =
      ∏ k : Fin d → ZMod n,
        (‖evalTorus f (fun i ↦ (((k i).val : ℝ) / (n : ℝ) : UnitAddCircle))‖ ^ 2 + η) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let G := Fin d → ZMod n
  let scale : ℂ := ((Real.sqrt ((n : ℝ) ^ d))⁻¹ : ℝ)
  have hscale_sq : star scale * scale = (((n : ℝ) ^ d : ℝ)⁻¹ : ℂ) := by
    simp only [scale, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), Complex.ofReal_inv, Complex.ofReal_pow]
  let U : Matrix G G ℂ := fun g k ↦
    scale * ∏ i : Fin d,
      Complex.exp (2 * ↑Real.pi * Complex.I * (((g i * k i).val : ℂ)) / (n : ℂ))
  have hU_unitary : Uᴴ * U = 1 := by
    ext k₁ k₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hprod_entry : ∀ g : G,
        Uᴴ k₁ g * U g k₂ = (((n : ℝ) ^ d : ℝ)⁻¹ : ℂ) *
          ∏ i : Fin d, Complex.exp
            (2 * ↑Real.pi * Complex.I * (((g i * (k₂ i - k₁ i)).val : ℂ)) / (n : ℂ)) := fun g ↦ by
      rw [Matrix.conjTranspose_apply]
      simp only [U, star_mul, star_prod]
      rw [show (∏ i : Fin d, star (Complex.exp _)) * star scale *
          (scale * ∏ i : Fin d, Complex.exp _) =
          (star scale * scale) * ∏ i : Fin d,
            (star (Complex.exp (2 * ↑Real.pi * Complex.I * ((g i * k₁ i).val : ℂ) / (n : ℂ))) *
              Complex.exp (2 * ↑Real.pi * Complex.I * ((g i * k₂ i).val : ℂ) / (n : ℂ))) by
        rw [Finset.prod_mul_distrib]; ring]
      rw [hscale_sq]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Complex.star_def, ← Complex.exp_conj]
      have hconj : (starRingEnd ℂ)
          (2 * ↑Real.pi * Complex.I * ((g i * k₁ i).val : ℂ) / (n : ℂ)) =
          -(2 * ↑Real.pi * Complex.I * ((g i * k₁ i).val : ℂ) / (n : ℂ)) := by
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
        ring
      rw [hconj, ← Complex.exp_add]
      have hdiff_mod : ((g i * k₂ i).val : ℤ) - ((g i * k₁ i).val : ℤ) ≡
          ((g i * (k₂ i - k₁ i)).val : ℤ) [ZMOD (n : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast; simp only [ZMod.natCast_zmod_val]; ring
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hdiff_mod.symm
      have hqC : ((g i * k₂ i).val : ℂ) - ((g i * k₁ i).val : ℂ) =
          ((g i * (k₂ i - k₁ i)).val : ℂ) + (q : ℂ) * (n : ℂ) := by
        have hq' : ((g i * k₂ i).val : ℤ) - ((g i * k₁ i).val : ℤ) =
            ((g i * (k₂ i - k₁ i)).val : ℤ) + q * (n : ℤ) := by linarith
        exact_mod_cast hq'
      have hexp : -(2 * ↑Real.pi * Complex.I * ((g i * k₁ i).val : ℂ) / (n : ℂ)) +
          2 * ↑Real.pi * Complex.I * ((g i * k₂ i).val : ℂ) / (n : ℂ) =
          2 * ↑Real.pi * Complex.I * ((g i * (k₂ i - k₁ i)).val : ℂ) / (n : ℂ) +
          (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        have h1 : -(2 * ↑Real.pi * Complex.I * ((g i * k₁ i).val : ℂ) / (n : ℂ)) +
            2 * ↑Real.pi * Complex.I * ((g i * k₂ i).val : ℂ) / (n : ℂ) =
            2 * ↑Real.pi * Complex.I *
              (((g i * k₂ i).val : ℂ) - ((g i * k₁ i).val : ℂ)) / (n : ℂ) := by ring
        rw [h1, hqC]
        field_simp [hn_ne]
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp_rw [hprod_entry]
    rw [← Finset.mul_sum]
    let φ : Fin d → ZMod n → ℂ := fun i x ↦
      Complex.exp (2 * ↑Real.pi * Complex.I * (((x * (k₂ i - k₁ i)).val : ℂ)) / (n : ℂ))
    have hprod_sum : (∑ g : Fin d → ZMod n, ∏ i : Fin d, φ i (g i)) =
        ∏ i : Fin d, ∑ x : ZMod n, φ i x := (Fintype.prod_sum φ).symm
    change (((n : ℝ) ^ d : ℝ)⁻¹ : ℂ) * (∑ g : Fin d → ZMod n, ∏ i : Fin d, φ i (g i)) = _
    rw [hprod_sum]
    simp only [φ]
    by_cases hk : k₁ = k₂
    · subst hk
      simp only [sub_self, mul_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div,
        Complex.exp_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
        Finset.prod_const, Fintype.card_fin, ↓reduceIte]
      push_cast; exact inv_mul_cancel₀ (pow_ne_zero d hn_ne)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, k₂ i - k₁ i ≠ 0 := by
        by_contra hall; push Not at hall
        exact hk (funext fun i ↦ (sub_eq_zero.mp (hall i)).symm)
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (sum_zmod_exp_eq_zero hi₀), mul_zero]
  let CC : Matrix G G ℂ := (circulantMat d f n).map Complex.ofRealHom
  let lam : G → ℂ := fun k ↦ evalTorus f (fun i ↦ (((k i).val : ℝ) / (n : ℝ) : UnitAddCircle))
  have hCU : CC * U = U * Matrix.diagonal lam := by
    ext g k
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have hrow : ∀ h : G, CC g h =
        ∑ m ∈ f.coeff.support,
          if h = g + fun i ↦ (m i : ZMod n) then (f.coeff m : ℂ) else 0 := fun h ↦ by
      simp only [CC, circulantMat, Matrix.map_apply, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> simp
    simp_rw [hrow, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [lam, evalTorus_eq, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [U]
    change (f.coeff m : ℂ) * (scale * ∏ i : Fin d, _) =
      scale * (∏ i : Fin d, _) * ((f.coeff m : ℂ) * ∏ i : Fin d, fourier (m i) _)
    rw [show (f.coeff m : ℂ) * (scale * ∏ i : Fin d, _) =
        scale * (f.coeff m : ℂ) * ∏ i : Fin d, _ by ring]
    rw [show scale * (∏ i : Fin d, _) * ((f.coeff m : ℂ) * ∏ i : Fin d, _) =
        scale * (f.coeff m : ℂ) *
          ∏ i : Fin d, (Complex.exp (2 * ↑Real.pi * Complex.I * ((g i * k i).val : ℂ) / (n : ℂ)) *
            fourier (m i) ((((k i).val : ℝ) / (n : ℝ)) : UnitAddCircle)) by
      rw [Finset.prod_mul_distrib]; ring]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [fourier_coe_apply]
    simp only [Complex.ofReal_one, div_one, Complex.ofReal_div, Complex.ofReal_natCast]
    rw [← Complex.exp_add]
    have hmod : (((g i + (m i : ZMod n)) * k i).val : ℤ) ≡
        ((g i * k i).val : ℤ) + m i * ((k i).val : ℤ) [ZMOD (n : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast; simp only [ZMod.natCast_zmod_val]; ring
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod
    have hqC : ((g i * k i).val : ℂ) + (m i : ℂ) * ((k i).val : ℂ) =
        (((g i + (m i : ZMod n)) * k i).val : ℂ) + (q : ℂ) * (n : ℂ) := by
      have hq' : ((g i * k i).val : ℤ) + m i * ((k i).val : ℤ) =
          (((g i + (m i : ZMod n)) * k i).val : ℤ) + q * (n : ℤ) := by linarith
      exact_mod_cast hq'
    have hexp : 2 * ↑Real.pi * Complex.I * ((g i * k i).val : ℂ) / (n : ℂ) +
        2 * ↑Real.pi * Complex.I * (m i : ℂ) * (((k i).val : ℂ) / (n : ℂ)) =
        2 * ↑Real.pi * Complex.I * (((g i + (m i : ZMod n)) * k i).val : ℂ) / (n : ℂ) +
        (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      have h1 : 2 * ↑Real.pi * Complex.I * ((g i * k i).val : ℂ) / (n : ℂ) +
          2 * ↑Real.pi * Complex.I * (m i : ℂ) * (((k i).val : ℂ) / (n : ℂ)) =
          2 * ↑Real.pi * Complex.I *
            (((g i * k i).val : ℂ) + (m i : ℂ) * ((k i).val : ℂ)) / (n : ℂ) := by ring
      rw [h1, hqC]
      field_simp [hn_ne]
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]; rfl
  have hUUh : U * Uᴴ = 1 := by
    have hdet_mul : Uᴴ.det * U.det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hU_unitary
    have hU_unit : IsUnit U.det := isUnit_iff_exists_inv'.mpr ⟨Uᴴ.det, hdet_mul⟩
    have hUh_eq : Uᴴ = U⁻¹ := by
      calc Uᴴ = Uᴴ * (U * U⁻¹) := by rw [Matrix.mul_nonsing_inv U hU_unit, Matrix.mul_one]
        _ = (Uᴴ * U) * U⁻¹ := by rw [Matrix.mul_assoc]
        _ = U⁻¹ := by rw [hU_unitary, Matrix.one_mul]
    rw [hUh_eq, Matrix.mul_nonsing_inv U hU_unit]
  have hdiag_conj : Uᴴ * (CC * CCᴴ + (η : ℂ) • (1 : Matrix G G ℂ)) * U =
      Matrix.diagonal (fun k : G ↦ ((‖lam k‖ ^ 2 + η : ℝ) : ℂ)) := by
    have hCC_diag : CC = U * Matrix.diagonal lam * Uᴴ := by
      rw [← hCU, Matrix.mul_assoc, hUUh, Matrix.mul_one]
    have hCCh_diag : CCᴴ = U * Matrix.diagonal (star lam) * Uᴴ := by
      rw [hCC_diag, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    calc Uᴴ * (CC * CCᴴ + (η : ℂ) • (1 : Matrix G G ℂ)) * U
        = Uᴴ * (CC * CCᴴ) * U + (η : ℂ) • (Uᴴ * U) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = Matrix.diagonal lam * Matrix.diagonal (star lam) + (η : ℂ) • (1 : Matrix G G ℂ) := by
          rw [hU_unitary, hCCh_diag, hCC_diag]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hU_unitary, Matrix.one_mul,
            ← Matrix.mul_assoc Uᴴ U, hU_unitary, Matrix.one_mul,
            Matrix.mul_one]
      _ = Matrix.diagonal (fun k : G ↦ ((‖lam k‖ ^ 2 + η : ℝ) : ℂ)) := by
          rw [Matrix.diagonal_mul_diagonal]
          ext k₁ k₂
          by_cases hk : k₁ = k₂
          · subst hk
            simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
              Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_add, Complex.ofReal_pow,
              Pi.star_apply]
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          · simp [hk]
  have hdetC := congrArg Matrix.det hdiag_conj
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Uᴴ.det), mul_assoc, ← Matrix.det_mul,
    hU_unitary, Matrix.det_one, mul_one, Matrix.det_diagonal] at hdetC
  have hmap_eq : (circulantMat d f n * (circulantMat d f n)ᵀ +
      η • (1 : Matrix G G ℝ)).map Complex.ofRealHom =
      CC * CCᴴ + (η : ℂ) • (1 : Matrix G G ℂ) := by
    ext g h
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, CC, Complex.ofRealHom_eq_coe,
      Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, Complex.star_def,
      Complex.conj_ofReal, smul_eq_mul]
    split_ifs <;> simp
  have hdet_real : ((circulantMat d f n * (circulantMat d f n)ᵀ +
      η • (1 : Matrix G G ℝ)).det : ℂ) =
      (CC * CCᴴ + (η : ℂ) • (1 : Matrix G G ℂ)).det := by
    rw [← hmap_eq]
    simpa [RingHom.mapMatrix_apply] using
      RingHom.map_det Complex.ofRealHom
        (circulantMat d f n * (circulantMat d f n)ᵀ + η • (1 : Matrix G G ℝ))
  rw [← hdet_real] at hdetC
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_prod] using hdetC)

end CirculantDFT

/-! ### Section 3: Torus Volume Preservation, Ellipsoid Volume, and Limit Lemmas -/

section TorusMeasureHelpers

lemma volume_mk_image_eq {ι : Type*} [Fintype ι] {W : Set (ι → ℝ)}
    (hW_open : IsOpen W)
    (hW_sub : W ⊆ Set.pi Set.univ fun _ : ι ↦ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) :
    (volume : Measure (UnitAddTorus ι))
      ((fun w : ι → ℝ ↦ fun i : ι ↦ (w i : UnitAddCircle)) '' W) =
      (volume : Measure (ι → ℝ)) W := by
  let q : (ι → ℝ) → UnitAddTorus ι := fun w i ↦ (w i : UnitAddCircle)
  let I : Set ℝ := Set.Ioc (-1 / 2 : ℝ) (1 / 2)
  have hmp : MeasurePreserving q
      (Measure.pi fun _ : ι ↦ (volume : Measure ℝ).restrict I)
      (volume : Measure (UnitAddTorus ι)) := by
    have h1 : ∀ _ : ι, MeasurePreserving (fun x : ℝ ↦ (x : UnitAddCircle))
        ((volume : Measure ℝ).restrict I) (volume : Measure UnitAddCircle) := fun _ ↦ by
      have h := UnitAddCircle.measurePreserving_mk (-1 / 2)
      rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
    simpa only [volume_pi] using measurePreserving_pi
      (fun _ : ι ↦ (volume : Measure ℝ).restrict I)
      (fun _ : ι ↦ (volume : Measure UnitAddCircle)) h1
  have hopen_im : IsOpen (q '' W) := by
    have hq_open : IsOpenMap q :=
      (IsOpenQuotientMap.piMap fun _ : ι ↦
        QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))).isOpenMap
    exact hq_open W hW_open
  rw [← hmp.measure_preimage hopen_im.measurableSet.nullMeasurableSet]
  have hpre_eq : q ⁻¹' (q '' W) ∩ Set.pi Set.univ (fun _ : ι ↦ I) = W := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.mem_univ_pi]
    constructor
    · rintro ⟨⟨w', hw', hww'⟩, hwI⟩
      have heq : w' = w := by
        ext i
        have hi := congrFun hww' i
        have h1 : w' i ∈ I := hW_sub hw' i (Set.mem_univ i)
        have h2 : w i ∈ I := hwI i
        rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hi
        obtain ⟨k, hk⟩ := hi
        rw [zsmul_eq_mul, mul_one] at hk
        have hlo : (-1 : ℝ) < w i - w' i := by linarith [h1.1, h1.2, h2.1, h2.2]
        have hhi : w i - w' i < 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
        have hk0 : k = 0 := by
          have h1' : (-1 : ℝ) < (k : ℝ) := by linarith
          have h2' : (k : ℝ) < 1 := by linarith
          have h1Z : (-1 : ℤ) < k := by exact_mod_cast h1'
          have h2Z : k < (1 : ℤ) := by exact_mod_cast h2'
          omega
        rw [hk0, Int.cast_zero] at hk
        linarith
      rwa [← heq]
    · intro hw
      exact ⟨⟨w, hw, rfl⟩, fun i ↦ hW_sub hw i (Set.mem_univ i)⟩
  rw [← Measure.restrict_pi_pi,
    Measure.restrict_apply (hopen_im.measurableSet.preimage hmp.measurable), hpre_eq]
  rfl

lemma volume_ellipsoid_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (hG : G.PosDef) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal ((G.det) ^ (-(1 / 2 : ℝ)) *
      (2 * r / Real.sqrt ((Fintype.card ι : ℝ) + 1)) ^ Fintype.card ι) ≤
      (volume : Measure (ι → ℝ)) {w : ι → ℝ | w ⬝ᵥ (G *ᵥ w) < r ^ 2} := by
  let H : Matrix ι ι ℝ := CFC.sqrt G
  have hH_mul : H * Hᵀ = G := hG.posSemidef.sqrt_mul_transpose_sqrt
  have hH_symm : Hᵀ = H := by
    have hH_psd : H.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg G)
    exact hH_psd.isHermitian.eq
  have hH_det_ne : H.det ≠ 0 := hG.isUnit_det_sqrt.ne_zero
  have hH_det_sq : H.det ^ 2 = G.det := by
    have := congrArg Matrix.det hH_mul
    rwa [Matrix.det_mul, Matrix.det_transpose, ← sq] at this
  have hG_det_pos : 0 < G.det := by
    rw [hG.isHermitian.det_eq_prod_eigenvalues]
    exact Finset.prod_pos fun i _ ↦ hG.eigenvalues_pos i
  let s : ℝ := r / Real.sqrt ((Fintype.card ι : ℝ) + 1)
  have hs_pos : 0 < s := by positivity
  let box : Set (ι → ℝ) := Set.pi Set.univ fun _ : ι ↦ Set.Ioo (-s) s
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := Matrix.toLin' H
  have hL_det : LinearMap.det L ≠ 0 := by rwa [LinearMap.det_toLin']
  have hsub : L ⁻¹' box ⊆ {w : ι → ℝ | w ⬝ᵥ (G *ᵥ w) < r ^ 2} := by
    intro w hw
    simp only [Set.mem_preimage, box, Set.mem_univ_pi, Set.mem_Ioo, L, Matrix.toLin'_apply] at hw
    change w ⬝ᵥ (G *ᵥ w) < r ^ 2
    have hquad : w ⬝ᵥ (G *ᵥ w) = (H *ᵥ w) ⬝ᵥ (H *ᵥ w) := by
      rw [← hH_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hH_symm]
    rw [hquad]
    calc (H *ᵥ w) ⬝ᵥ (H *ᵥ w)
        = ∑ i : ι, (H *ᵥ w) i * (H *ᵥ w) i := rfl
      _ ≤ ∑ _i : ι, s ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have habs : |(H *ᵥ w) i| < s := abs_lt.mpr (hw i)
          nlinarith [sq_abs ((H *ᵥ w) i), abs_nonneg ((H *ᵥ w) i)]
      _ = (Fintype.card ι : ℝ) * s ^ 2 := by simp
      _ < ((Fintype.card ι : ℝ) + 1) * s ^ 2 := by nlinarith [sq_pos_of_pos hs_pos]
      _ = r ^ 2 := by
          simp only [s, div_pow,
            Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (Fintype.card ι : ℝ) + 1)]
          field_simp [show ((Fintype.card ι : ℝ) + 1) ≠ 0 by positivity]
  refine (measure_mono hsub).trans' ?_
  rw [Measure.addHaar_preimage_linearMap volume hL_det box, LinearMap.det_toLin']
  have hvol_box : (volume : Measure (ι → ℝ)) box = ENNReal.ofReal ((2 * s) ^ Fintype.card ι) := by
    simp only [box, volume_pi, Measure.pi_pi, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
      Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * s)]
  rw [hvol_box, ← ENNReal.ofReal_mul (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have habs_inv : |(H.det)⁻¹| = (G.det) ^ (-(1 / 2 : ℝ)) := by
    rw [abs_inv, Real.rpow_neg hG_det_pos.le, ← Real.sqrt_eq_rpow, ← hH_det_sq,
      Real.sqrt_sq_eq_abs]
  rw [habs_inv]
  congr 1
  simp only [s, mul_div_assoc]

lemma tendsto_riemann_sum_torus {d : ℕ} (H : C(UnitAddTorus (Fin d), ℝ)) :
    Tendsto (fun n : ℕ ↦
        if h : n = 0 then (0 : ℝ) else
        let _ : NeZero n := ⟨h⟩
        ((n ^ d : ℕ) : ℝ)⁻¹ * ∑ k : Fin d → ZMod n,
          H (fun i ↦ (((k i).val : ℝ) / (n : ℝ) : UnitAddCircle)))
      atTop (𝓝 (∫ ϑ : UnitAddTorus (Fin d), H ϑ)) := by
  have huc : UniformContinuous H := CompactSpace.uniformContinuous_of_continuous H.continuous
  rw [Metric.uniformContinuous_iff] at huc
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨ρ, hρ_pos, hρ⟩ := huc (ε / 2) (by linarith)
  refine ⟨max 1 (Nat.ceil (2 / ρ) + 1), fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) hn)
  have hn_ne : n ≠ 0 := hn_pos.ne'
  let _ : NeZero n := ⟨hn_ne⟩
  simp only [hn_ne, ↓reduceDIte]
  have h1n_lt : (1 : ℝ) / (n : ℝ) < ρ := by
    have hceil : 2 / ρ < (n : ℝ) := by
      have : Nat.ceil (2 / ρ) + 1 ≤ n := le_trans (le_max_right _ _) hn
      have h1 : 2 / ρ ≤ (Nat.ceil (2 / ρ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 / ρ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)]
    have := (div_lt_iff₀ hρ_pos).mp hceil
    linarith
  let q : (Fin d → ℝ) → UnitAddTorus (Fin d) := fun θ i ↦ (θ i : UnitAddCircle)
  have hmp : MeasurePreserving q (LaurentPolynomialZ.unitCubeMeasure d)
      (volume : Measure (UnitAddTorus (Fin d))) := measurePreserving_coe_unitCubeMeasure d
  have hint_eq : ∫ ϑ : UnitAddTorus (Fin d), H ϑ =
      ∫ θ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1), H (q θ) := by
    have haesm : AEStronglyMeasurable H (Measure.map q (LaurentPolynomialZ.unitCubeMeasure d)) := by
      rw [hmp.map_eq]; exact H.continuous.aestronglyMeasurable
    have hmap := MeasureTheory.integral_map hmp.measurable.aemeasurable haesm
    rw [hmp.map_eq] at hmap
    have huc : LaurentPolynomialZ.unitCubeMeasure d =
        Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ioc 0 1) := rfl
    rw [hmap, huc, ← Measure.restrict_pi_pi]
    rfl
  let cell : (Fin d → ZMod n) → Set (Fin d → ℝ) := fun k ↦
    Set.pi Set.univ fun i : Fin d ↦
      Set.Ioc (((k i).val : ℝ) / (n : ℝ)) ((((k i).val : ℝ) + 1) / (n : ℝ))
  have hcell_meas : ∀ k, MeasurableSet (cell k) := fun k ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hcell_vol : ∀ k, (volume : Measure (Fin d → ℝ)) (cell k) =
      ENNReal.ofReal (((n ^ d : ℕ) : ℝ)⁻¹) := fun k ↦ by
    simp only [cell, volume_pi, Measure.pi_pi, Real.volume_Ioc]
    have hlen : ∀ i : Fin d, (((k i).val : ℝ) + 1) / (n : ℝ) - ((k i).val : ℝ) / (n : ℝ) =
        ((n : ℝ))⁻¹ := fun i ↦ by field_simp [Nat.cast_ne_zero.mpr hn_ne]; ring
    simp_rw [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹), inv_pow, Nat.cast_pow]
  have hcell_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin d → ZMod n)) cell := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro θ h1 h2
    obtain ⟨i, hi⟩ : ∃ i : Fin d, k₁ i ≠ k₂ i := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have h1i := h1 i (Set.mem_univ i)
    have h2i := h2 i (Set.mem_univ i)
    have hne_val : (k₁ i).val ≠ (k₂ i).val := fun h ↦ hi (ZMod.val_injective n h)
    have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have hle : ((k₁ i).val : ℝ) + 1 ≤ ((k₂ i).val : ℝ) := by exact_mod_cast hlt
      have : (((k₁ i).val : ℝ) + 1) / (n : ℝ) ≤ ((k₂ i).val : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right hle hn_posR.le
      linarith [h1i.2, h2i.1]
    · have hle : ((k₂ i).val : ℝ) + 1 ≤ ((k₁ i).val : ℝ) := by exact_mod_cast hgt
      have : (((k₂ i).val : ℝ) + 1) / (n : ℝ) ≤ ((k₁ i).val : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right hle hn_posR.le
      linarith [h2i.2, h1i.1]
  have hcell_union : (⋃ k ∈ (Finset.univ : Finset (Fin d → ZMod n)), cell k) =
      Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1) := by
    ext θ
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_const, Set.mem_univ_pi, Set.mem_Ioc, cell]
    constructor
    · rintro ⟨k, hk⟩ i
      have hki := hk i
      have hlt : ((k i).val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (k i).val_lt
      exact ⟨lt_of_le_of_lt (by positivity) hki.1,
        hki.2.trans ((div_le_one (Nat.cast_pos.mpr hn_pos)).mpr hlt)⟩
    · intro hθ
      have hex : ∀ i : Fin d, ∃ k : ZMod n,
          ((k.val : ℝ) / (n : ℝ)) < θ i ∧ θ i ≤ ((k.val : ℝ) + 1) / (n : ℝ) := fun i ↦ by
        let j : ℕ := Nat.ceil (θ i * (n : ℝ)) - 1
        have hpos_prod : 0 < θ i * (n : ℝ) := mul_pos (hθ i).1 (Nat.cast_pos.mpr hn_pos)
        have hceil_pos : 1 ≤ Nat.ceil (θ i * (n : ℝ)) := Nat.one_le_iff_ne_zero.mpr <|
          (Nat.ceil_pos.mpr hpos_prod).ne'
        have hceil_le : Nat.ceil (θ i * (n : ℝ)) ≤ n :=
          Nat.ceil_le.mpr (by nlinarith [(hθ i).2, Nat.cast_pos (α := ℝ).mpr hn_pos])
        have hj_lt : j < n := by omega
        refine ⟨(j : ZMod n), ?_, ?_⟩
        · rw [ZMod.val_natCast_of_lt hj_lt, div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)]
          have hlt_ceil : j < Nat.ceil (θ i * (n : ℝ)) := by omega
          exact Nat.lt_ceil.mp hlt_ceil
        · rw [ZMod.val_natCast_of_lt hj_lt, le_div_iff₀ (Nat.cast_pos.mpr hn_pos)]
          have hj1 : ((j : ℝ) + 1) = (Nat.ceil (θ i * (n : ℝ)) : ℝ) := by
            have : j + 1 = Nat.ceil (θ i * (n : ℝ)) := by omega
            exact_mod_cast this
          rw [hj1]; exact Nat.le_ceil _
      exact ⟨fun i ↦ Classical.choose (hex i), fun i ↦ Classical.choose_spec (hex i)⟩
  have hint_cell : ∀ k, IntegrableOn (fun θ ↦ H (q θ)) (cell k) volume := fun k ↦
    (H.continuous.comp
      (continuous_pi fun i ↦ continuous_quotient_mk'.comp
        (continuous_apply i))).integrableOn_Icc.mono_set
      (fun θ hθ ↦ ⟨fun i ↦ (hθ i (Set.mem_univ i)).1.le,
        fun i ↦ (hθ i (Set.mem_univ i)).2⟩)
  have hsum_int : ∫ ϑ : UnitAddTorus (Fin d), H ϑ =
      ∑ k : Fin d → ZMod n, ∫ θ in cell k, H (q θ) := by
    rw [hint_eq, ← hcell_union, integral_biUnion_finset _ (fun k _ ↦ hcell_meas k) hcell_disj
      (fun k _ ↦ hint_cell k)]
  have hterm_eq : ∀ k : Fin d → ZMod n,
      ((n ^ d : ℕ) : ℝ)⁻¹ * H (fun i ↦ (((k i).val : ℝ) / (n : ℝ) : UnitAddCircle)) =
        ∫ _θ in cell k, H (fun i ↦ (((k i).val : ℝ) / (n : ℝ) : UnitAddCircle)) := fun k ↦ by
    rw [setIntegral_const, smul_eq_mul, Measure.real, hcell_vol k,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hsum_int, Finset.mul_sum]
  simp_rw [hterm_eq]
  rw [Real.dist_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  have hnorm_le_abs : ∀ x : ℝ, ‖(x : UnitAddCircle)‖ ≤ |x| := fun x ↦ by
    by_cases hx : |x| ≤ 1 / 2
    · exact le_of_eq ((AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr
        (by simpa using hx))
    · push Not at hx
      rw [UnitAddCircle.norm_eq]
      exact (abs_sub_round x).trans hx.le
  have hcell_err : ∀ k : Fin d → ZMod n,
      |(∫ _θ in cell k, H (fun i ↦ (((k i).val : ℝ) / (n : ℝ) : UnitAddCircle))) -
        ∫ θ in cell k, H (q θ)| ≤ ((n ^ d : ℕ) : ℝ)⁻¹ * (ε / 2) := fun k ↦ by
    have hconst_int : IntegrableOn
        (fun _θ : Fin d → ℝ ↦ H (fun i ↦ (((k i).val : ℝ) / (n : ℝ) : UnitAddCircle)))
        (cell k) volume :=
      integrableOn_const (by rw [hcell_vol]; exact ENNReal.ofReal_ne_top)
    rw [← integral_sub hconst_int (hint_cell k), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ θ ∈ cell k,
        ‖H (fun i ↦ (((k i).val : ℝ) / (n : ℝ) : UnitAddCircle)) - H (q θ)‖ ≤ ε / 2 := by
      intro θ hθ
      rw [← dist_eq_norm]
      refine (hρ ?_).le
      refine (dist_pi_lt_iff hρ_pos).mpr fun i ↦ ?_
      have hθi := hθ i (Set.mem_univ i)
      have hdiff_lt : |((k i).val : ℝ) / (n : ℝ) - θ i| < ρ := by
        rw [abs_lt]
        have hlen : (((k i).val : ℝ) + 1) / (n : ℝ) - ((k i).val : ℝ) / (n : ℝ) =
            1 / (n : ℝ) := by field_simp [Nat.cast_ne_zero.mpr hn_ne]; ring
        constructor <;> linarith [hθi.1, hθi.2]
      calc dist ((((k i).val : ℝ) / (n : ℝ)) : UnitAddCircle) (q θ i)
          = ‖((((k i).val : ℝ) / (n : ℝ) - θ i : ℝ) : UnitAddCircle)‖ := by
            rw [dist_eq_norm]; rfl
        _ ≤ |((k i).val : ℝ) / (n : ℝ) - θ i| := hnorm_le_abs _
        _ < ρ := hdiff_lt
    refine (setIntegral_mono_on (hconst_int.sub (hint_cell k)).norm
      (integrableOn_const (by rw [hcell_vol]; exact ENNReal.ofReal_ne_top))
      (hcell_meas k) hpt).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, hcell_vol k,
      ENNReal.toReal_ofReal (by positivity)]
  have hsum_err : ∑ k : Fin d → ZMod n,
      |(∫ _θ in cell k, H (fun i ↦ (((k i).val : ℝ) / (n : ℝ) : UnitAddCircle))) -
        ∫ θ in cell k, H (q θ)| ≤ ε / 2 := by
    refine (Finset.sum_le_sum fun k _ ↦ hcell_err k).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Fintype.card_fin, ZMod.card, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (pow_ne_zero d hn_ne)), one_mul]
  linarith

lemma tendsto_log_norm_sq_add_eta {d : ℕ} {f : LaurentPolynomialZ d} (hf : f ≠ 0)
    (hsupp : ∀ m ∈ f.coeff.support, ∀ i : Fin d, 0 ≤ m i) :
    Tendsto (fun η : ℝ ↦
        (1 / 2 : ℝ) * ∫ ϑ : UnitAddTorus (Fin d), Real.log (‖evalTorus f ϑ‖ ^ 2 + η))
      (𝓝[>] 0) (𝓝 (Real.log (LaurentPolynomialZ.mahlerMeasure f))) := by
  have hint_torus :
      Integrable (fun ϑ : UnitAddTorus (Fin d) ↦ Real.log ‖evalTorus f ϑ‖) volume := by
    have hmp := measurePreserving_coe_unitCubeMeasure d
    refine (hmp.integrable_comp (Real.measurable_log.comp
      (continuous_evalTorus f).norm.measurable).aestronglyMeasurable).mp ?_
    refine (LaurentPolynomialZ.integrable_log_norm_evalComplex_unitTorusParam hf).congr
      (Eventually.of_forall fun θ ↦ ?_)
    exact congrArg (fun z ↦ Real.log ‖z‖) (evalTorus_coe_eq_evalComplex f θ).symm
  have hae_ne : ∀ᵐ ϑ ∂(volume : Measure (UnitAddTorus (Fin d))), evalTorus f ϑ ≠ 0 := by
    let P : MvPolynomial (Fin d) ℂ :=
      MvPolynomial.map (Int.castRingHom ℂ)
        (f.coeff.sum fun m c ↦
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (m i).toNat) c)
    have hP_eval : ∀ ϑ : UnitAddTorus (Fin d), MvPolynomial.toUnitAddTorus (Fin d) P ϑ =
        evalTorus f ϑ := fun ϑ ↦ by
      rw [MvPolynomial.toUnitAddTorus_apply, evalTorus_eq]
      change MvPolynomial.eval _ (MvPolynomial.map (Int.castRingHom ℂ)
        (∑ m ∈ f.coeff.support, MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun i ↦ (m i).toNat) (f.coeff m))) =
        ∑ m ∈ f.coeff.support, (f.coeff m : ℂ) * mFourier m ϑ
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial, Int.coe_castRingHom]
      change _ = (f.coeff m : ℂ) * ∏ i : Fin d, fourier (m i) (ϑ i)
      congr 1
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hexp : ((Finsupp.equivFunOnFinite.symm fun j ↦ (m j).toNat) i : ℤ) = m i := by
        change ((m i).toNat : ℤ) = m i; exact Int.toNat_of_nonneg (hsupp m hm i)
      obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (ϑ i)
      rw [← hr, fourier_coe_apply, fourier_coe_apply]
      simp only [Int.cast_one, mul_one, Complex.ofReal_one, div_one]
      rw [← Complex.exp_nat_mul]
      congr 1
      have : ((Finsupp.equivFunOnFinite.symm fun j ↦ (m j).toNat) i : ℂ) = (m i : ℂ) := by
        exact_mod_cast hexp
      rw [this]; ring
    have hP_ne : P ≠ 0 := by
      obtain ⟨m₀, hm₀⟩ := Finsupp.support_nonempty_iff.mpr
        fun h0 ↦ hf (AddMonoidAlgebra.coeff_eq_zero.mp h0)
      intro h0
      let α₀ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ (m₀ i).toNat
      have hc := congrArg (fun Q : MvPolynomial (Fin d) ℂ ↦ Q.coeff α₀) h0
      simp only [P, AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_map, Finsupp.sum,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
      rw [Finset.sum_eq_single m₀] at hc
      · simp only [α₀, ↓reduceIte, Int.coe_castRingHom] at hc
        exact Finsupp.mem_support_iff.mp hm₀ (Int.cast_eq_zero.mp hc)
      · intro m hm hne
        have hne' : (Finsupp.equivFunOnFinite.symm fun i ↦ (m i).toNat) ≠ α₀ := fun heq ↦ hne <| by
          ext i
          have h1 := hsupp m hm i; have h2 := hsupp m₀ hm₀ i
          have := congrArg (fun g : Fin d →₀ ℕ ↦ g i) heq
          change (m i).toNat = (m₀ i).toNat at this; omega
        simp [hne']
      · intro hnot; exact absurd hm₀ hnot
    have hnull := MvPolynomial.volume_setOfPred_toUnitAddTorus_eq_zero hP_ne
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ϑ hϑ
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hP_eval] at hϑ
    exact hϑ
  let M : ℝ := ∑ m ∈ f.coeff.support, |(f.coeff m : ℝ)|
  have hM_bd : ∀ ϑ : UnitAddTorus (Fin d), ‖evalTorus f ϑ‖ ≤ M := fun ϑ ↦ by
    rw [evalTorus_eq, Finsupp.sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    have hmf : ‖mFourier m ϑ‖ = 1 := by
      change ‖∏ i : Fin d, (fourier (m i) (ϑ i) : ℂ)‖ = 1
      rw [norm_prod]
      exact Finset.prod_eq_one fun i _ ↦ by rw [fourier_apply, Circle.norm_coe]
    rw [norm_mul, Complex.norm_intCast, hmf, mul_one]
  let bound : UnitAddTorus (Fin d) → ℝ :=
    fun ϑ ↦ 2 * |Real.log ‖evalTorus f ϑ‖| + |Real.log (M ^ 2 + 1)|
  have hdom : Tendsto (fun η : ℝ ↦
      ∫ ϑ : UnitAddTorus (Fin d), Real.log (‖evalTorus f ϑ‖ ^ 2 + η))
      (𝓝[>] 0) (𝓝 (∫ ϑ : UnitAddTorus (Fin d), 2 * Real.log ‖evalTorus f ϑ‖)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_
      ((hint_torus.norm.const_mul 2).add (integrable_const _)) ?_
    · filter_upwards [self_mem_nhdsWithin] with η _
      exact (Real.measurable_log.comp
        (((continuous_evalTorus f).norm.pow 2).add
          continuous_const).measurable).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with η ⟨hη0, hη1⟩
      filter_upwards [hae_ne] with ϑ hϑ
      have hpos : 0 < ‖evalTorus f ϑ‖ := norm_pos_iff.mpr hϑ
      have hlo : 2 * Real.log ‖evalTorus f ϑ‖ ≤ Real.log (‖evalTorus f ϑ‖ ^ 2 + η) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
        exact Real.log_le_log (sq_pos_of_pos hpos) (by linarith)
      have hhi : Real.log (‖evalTorus f ϑ‖ ^ 2 + η) ≤ Real.log (M ^ 2 + 1) :=
        Real.log_le_log (by positivity)
          (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hM_bd ϑ) 2) hη1.le)
      rw [Real.norm_eq_abs, abs_le]
      have h1 : -(2 * |Real.log ‖evalTorus f ϑ‖|) ≤ 2 * Real.log ‖evalTorus f ϑ‖ := by
        linarith [neg_abs_le (Real.log ‖evalTorus f ϑ‖)]
      have h2 : Real.log (M ^ 2 + 1) ≤ |Real.log (M ^ 2 + 1)| := le_abs_self _
      constructor <;>
        linarith [abs_nonneg (Real.log ‖evalTorus f ϑ‖), abs_nonneg (Real.log (M ^ 2 + 1))]
    · filter_upwards [hae_ne] with ϑ hϑ
      have hpos : 0 < ‖evalTorus f ϑ‖ := norm_pos_iff.mpr hϑ
      have hcont : ContinuousAt (fun η : ℝ ↦ Real.log (‖evalTorus f ϑ‖ ^ 2 + η)) 0 :=
        (continuousAt_const.add continuousAt_id).log
          (show ‖evalTorus f ϑ‖ ^ 2 + 0 ≠ 0 by rw [add_zero]; exact (sq_pos_of_pos hpos).ne')
      have ht : Tendsto (fun η : ℝ ↦ Real.log (‖evalTorus f ϑ‖ ^ 2 + η))
          (𝓝[>] (0 : ℝ)) (𝓝 (Real.log (‖evalTorus f ϑ‖ ^ 2 + 0))) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa [Real.log_pow] using ht
  rw [log_mahlerMeasure_eq_integral_evalTorus hf]
  have hmul := hdom.const_mul (1 / 2 : ℝ)
  rwa [integral_const_mul, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul] at hmul

lemma coeff_uMonomial_mul {d : ℕ} (k : Fin d → ℤ) (f : LaurentPolynomialZ d) (m : Fin d → ℤ) :
    (LaurentPolynomialZ.uMonomial d k * f).coeff m = f.coeff (m - k) := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add g h ihg ihh =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihg, ihh,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | single r c =>
    change (LaurentPolynomialZ.monomialZ d k 1 * LaurentPolynomialZ.monomialZ d r c).coeff m =
      (LaurentPolynomialZ.monomialZ d r c).coeff (m - k)
    rw [LaurentPolynomialZ.monomialZ_mul, one_mul]
    simp only [LaurentPolynomialZ.monomialZ_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    have hiff : k + r = m ↔ r = m - k := by
      constructor <;> intro h <;> [rw [← h]; rw [h]] <;> abel
    by_cases h : k + r = m
    · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd h hc),
        ite_eq_left_iff.mpr (fun hc ↦ absurd (hiff.mp h) hc)]
    · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h),
        ite_eq_right_iff.mpr (fun hc ↦ absurd (hiff.mpr hc) h)]

lemma exists_nonneg_shift {d : ℕ} (f : LaurentPolynomialZ d) :
    ∃ k : Fin d → ℤ,
      ∀ m ∈ (LaurentPolynomialZ.uMonomial d k * f).coeff.support, ∀ i : Fin d, 0 ≤ m i := by
  classical
  let k : Fin d → ℤ := fun i ↦ ((f.coeff.support.sup fun m ↦ (-(m i)).toNat : ℕ) : ℤ)
  refine ⟨k, fun m hm i ↦ ?_⟩
  have hcoeff : (LaurentPolynomialZ.uMonomial d k * f).coeff m = f.coeff (m - k) :=
    coeff_uMonomial_mul k f m
  have hm_sub : m - k ∈ f.coeff.support := by
    rw [Finsupp.mem_support_iff] at hm ⊢
    rwa [← hcoeff]
  have hle : (-(m - k) i).toNat ≤ f.coeff.support.sup fun m' ↦ (-(m' i)).toNat :=
    Finset.le_sup (f := fun m' ↦ (-(m' i)).toNat) hm_sub
  have hk_ge : -((m - k) i) ≤ k i := by
    change -((m - k) i) ≤ ((f.coeff.support.sup fun m' ↦ (-(m' i)).toNat : ℕ) : ℤ)
    have h1 : ((-(m - k) i).toNat : ℤ) ≤
        ((f.coeff.support.sup fun m' ↦ (-(m' i)).toNat : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hle
    have h2 : -((m - k) i) ≤ ((-(m - k) i).toNat : ℤ) := Int.self_le_toNat _
    exact h2.trans h1
  simp only [Pi.sub_apply] at hk_ge
  linarith

lemma principalSubgroup_uMonomial_mul {d : ℕ} (k : Fin d → ℤ) (f : LaurentPolynomialZ d) :
    PrincipalSubgroup d (LaurentPolynomialZ.uMonomial d k * f) = PrincipalSubgroup d f := by
  ext x
  simp only [mem_principalSubgroup_iff, LaurentPolynomialZ.uMonomial_def,
    principalEval_mul_monomialZ, one_zsmul]
  exact ⟨fun h n ↦ by simpa using h (n - k), fun h n ↦ h (n + k)⟩

lemma zdTopologicalEntropy_principalSubshift_uMonomial_mul {d : ℕ} (k : Fin d → ℤ)
    (f : LaurentPolynomialZ d) :
    zdTopologicalEntropy d (PrincipalSubshift d (LaurentPolynomialZ.uMonomial d k * f)) =
      zdTopologicalEntropy d (PrincipalSubshift d f) := by
  have hsub := principalSubgroup_uMonomial_mul k f
  let e : PrincipalSubshift d (LaurentPolynomialZ.uMonomial d k * f) ≃ᵤ PrincipalSubshift d f :=
    { toFun := fun x ↦ ⟨x.1, hsub ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hsub.symm ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      uniformContinuous_toFun := uniformContinuous_subtype_val.subtype_mk _
      uniformContinuous_invFun := uniformContinuous_subtype_val.subtype_mk _ }
  exact zdTopologicalEntropy_eq_of_equivariant_uniformEquiv e fun _ _ ↦ rfl

end TorusMeasureHelpers

end PaperLib.Dynamics.TopologicalEntropy
