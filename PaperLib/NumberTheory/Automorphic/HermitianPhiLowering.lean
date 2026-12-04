module
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Topology.Separation.Hausdorff
/-!
# Braun-Krieg-Nagaoka Hermitian Siegel Phi-Operator and Cusp Lowering
Hermitian Siegel $\Phi$-operator $(\Phi F)(Z_1) = \lim_{t \to +\infty} F(\iota_r(Z_1, t))$ lowering
weight-$\kappa$ Hermitian modular forms on $\mathcal{H}_r = \{Z \in M_r(\mathbb{C}) \mid (Z - Z^H) /
(2 i) > 0\}$ ($r \ge 2$) to $\mathcal{H}_{r-1}$, following H. Braun (1951), Ann. of Math. (2) 53,
143-160, A. Krieg (1985), LNM 1143, and S. Nagaoka (1989, 1996).
-/
@[expose] public section
namespace NumberTheory.Automorphic.HermitianPhiLowering
open Filter Matrix Topology
open scoped ComplexOrder
private lemma ite_true {α : Type*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := by simp [hp]
private lemma ite_false {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b := by simp [hp]
/-! ### 1. Hermitian Upper Half-Space and Cusp Ray Embedding -/
/-- Skew-Hermitian imaginary part $Y(Z) = (Z - Z^H) / (2 i)$ on $M_n(\mathbb{C})$. -/
noncomputable def hermImag {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := (2 *
  Complex.I)⁻¹ • (Z - Zᴴ)
@[scoped simp] theorem hermImag_zero {n : ℕ} : hermImag (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  simp [hermImag]
private lemma star_inv_two_mul_I : star ((2 * Complex.I : ℂ)⁻¹) = -(2 * Complex.I)⁻¹ := by
  rw [Complex.star_def, map_inv₀, map_mul, map_ofNat, Complex.conj_I]
  field_simp [mul_ne_zero two_ne_zero Complex.I_ne_zero, Complex.I_ne_zero]
@[scoped simp] theorem hermImag_conjTranspose {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) : (hermImag Z)ᴴ
    = hermImag Z := by
  rw [hermImag, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
    star_inv_two_mul_I, neg_smul, ← smul_neg, neg_sub]
theorem isHermitian_hermImag {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) : (hermImag Z).IsHermitian :=
  hermImag_conjTranspose Z
theorem hermImag_real_smul {n : ℕ} (c : ℝ) (Z : Matrix (Fin n) (Fin n) ℂ) : hermImag ((c : ℂ) • Z) =
    (c : ℂ) • hermImag Z := by
  rw [hermImag, hermImag, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, ← smul_sub,
    smul_comm]
/-- Braun's Hermitian upper half-space $\mathcal{H}_n = \{Z \in M_n(\mathbb{C}) \mid Y(Z) > 0\}$. -/
def IsUpperHalf {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) : Prop := (hermImag Z).PosDef
theorem im_det_hermImag_eq_zero {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : IsUpperHalf Z) :
    ((hermImag Z).det).im = 0 := by
  rw [hZ.isHermitian.det_eq_prod_eigenvalues]
  simpa using Complex.ofReal_im (∏ i, hZ.isHermitian.eigenvalues i)
theorem re_det_hermImag_pos {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : IsUpperHalf Z) : 0 <
    ((hermImag Z).det).re := by
  rw [hZ.isHermitian.det_eq_prod_eigenvalues]
  change 0 < (∏ i, (hZ.isHermitian.eigenvalues i : ℂ)).re
  rw [show (∏ i, (hZ.isHermitian.eigenvalues i : ℂ)) = ((∏ i, hZ.isHermitian.eigenvalues i : ℝ) : ℂ)
    by simp, Complex.ofReal_re]
  exact Finset.prod_pos fun i _ ↦ hZ.eigenvalues_pos i
theorem isUnit_det_hermImag {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : IsUpperHalf Z) : IsUnit
  (hermImag Z).det := Ne.isUnit fun h0 ↦ ne_of_gt (re_det_hermImag_pos hZ) (by rw [h0,
  Complex.zero_re])
theorem isHermUpperHalf_real_smul {n : ℕ} {c : ℝ} {Z : Matrix (Fin n) (Fin n) ℂ} (hc : 0 < c) (hZ :
    IsUpperHalf Z) : IsUpperHalf ((c : ℂ) • Z) := by
  rw [IsUpperHalf, Matrix.posDef_iff_dotProduct_mulVec] at hZ
  rw [IsUpperHalf, hermImag_real_smul, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hZ.1.eq],
    fun x hx ↦ ?_⟩
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos (Complex.real_lt_real.mpr hc) (hZ.2 hx)
/-- Bordered block-diagonal matrix $\mathrm{diag}(A, c) \in M_r(\mathbb{C})$. -/
def borderDiag (r : ℕ) (A : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) (c : ℂ) : Matrix (Fin r) (Fin r) ℂ
  := Matrix.of fun i j ↦ if hi : i.1 < r - 1 then if hj : j.1 < r - 1 then A ⟨i.1, hi⟩ ⟨j.1, hj⟩
  else 0 else if j.1 < r - 1 then 0 else c
@[scoped simp] theorem borderDiag_zero (r : ℕ) : borderDiag r (0 : Matrix (Fin (r - 1)) (Fin (r -
  1)) ℂ) 0 = 0 := Matrix.ext fun _ _ ↦ by simp [borderDiag]
theorem borderDiag_one {r : ℕ} (hr : 1 ≤ r) : borderDiag r (1 : Matrix (Fin (r - 1)) (Fin (r - 1))
    ℂ) 1 = 1 := Matrix.ext fun i j ↦ by
  have hilt := i.isLt
  have hjlt := j.isLt
  simp only [borderDiag, of_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs
  all_goals try rfl
  all_goals omega
theorem borderDiag_add (r : ℕ) (A₁ A₂ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) (c₁ c₂ : ℂ) :
    borderDiag r A₁ c₁ + borderDiag r A₂ c₂ = borderDiag r (A₁ + A₂) (c₁ + c₂) :=
  Matrix.ext fun _ _ ↦ by
    simp only [borderDiag, Matrix.add_apply, of_apply]
    split_ifs
    all_goals simp
theorem borderDiag_sub (r : ℕ) (A₁ A₂ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) (c₁ c₂ : ℂ) :
    borderDiag r A₁ c₁ - borderDiag r A₂ c₂ = borderDiag r (A₁ - A₂) (c₁ - c₂) :=
  Matrix.ext fun _ _ ↦ by
    simp only [borderDiag, Matrix.sub_apply, of_apply]
    split_ifs
    all_goals simp
theorem borderDiag_smul (r : ℕ) (a : ℂ) (A : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) (c : ℂ) : a •
    borderDiag r A c = borderDiag r (a • A) (a * c) := Matrix.ext fun _ _ ↦ by
  simp only [borderDiag, Matrix.smul_apply, of_apply, smul_eq_mul]
  split_ifs
  all_goals simp
@[scoped simp] theorem borderDiag_conjTranspose (r : ℕ) (A : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ)
    (c : ℂ) : (borderDiag r A c)ᴴ = borderDiag r Aᴴ (star c) := Matrix.ext fun _ _ ↦ by
  simp only [conjTranspose_apply, borderDiag, of_apply]
  split_ifs
  all_goals simp
private lemma fin_sum_split {r : ℕ} (hr : 1 ≤ r) {M : Type*} [AddCommMonoid M] (f : Fin r → M) : (∑
    k : Fin r, f k) = (∑ k : Fin (r - 1), f ⟨k.1, lt_of_lt_of_le k.isLt (Nat.sub_le r 1)⟩) + f ⟨r -
    1, Nat.sub_lt hr Nat.one_pos⟩ := by
  let e : Fin ((r - 1) + 1) ≃ Fin r := finCongr (Nat.sub_add_cancel hr)
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
  congr 1
theorem borderDiag_mul {r : ℕ} (hr : 1 ≤ r) (A₁ A₂ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) (c₁ c₂ :
    ℂ) : borderDiag r A₁ c₁ * borderDiag r A₂ c₂ = borderDiag r (A₁ * A₂) (c₁ * c₂) :=
  Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, fin_sum_split hr]
    by_cases hi : i.1 < r - 1
    · by_cases hj : j.1 < r - 1
      · simp [borderDiag, Matrix.mul_apply, hi, hj]
      · simp [borderDiag, hi, hj]
    · simp [borderDiag, hi, mul_ite]
theorem trace_borderDiag {r : ℕ} (hr : 1 ≤ r) (A : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) (c : ℂ) :
    (borderDiag r A c).trace = A.trace + c := by
  rw [trace, trace, fin_sum_split hr]
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by simp [borderDiag, k.isLt]
  · simp [borderDiag]
theorem det_borderDiag {r : ℕ} (hr : 1 ≤ r) (A : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) (c : ℂ) :
    (borderDiag r A c).det = A.det * c := by
  let e : Fin ((r - 1) + 1) ≃ Fin r := finCongr (Nat.sub_add_cancel hr)
  rw [← Matrix.det_reindex_self e.symm (borderDiag r A c)]
  change ((borderDiag r A c).submatrix e e).det = A.det * c
  have hlast : ¬ ((e (Fin.last (r - 1))).1 < r - 1) := lt_irrefl (r - 1)
  rw [Matrix.det_succ_row _ (Fin.last (r - 1)), Fin.sum_univ_castSucc, Finset.sum_eq_zero fun j _ ↦
    by simp [submatrix_apply, borderDiag, hlast, (show (e j.castSucc).1 < r - 1 from j.isLt)],
    zero_add,
    show (-1 : ℂ) ^ ((Fin.last (r - 1) : ℕ) + (Fin.last (r - 1) : ℕ)) = 1 by
      change (-1 : ℂ) ^ ((r - 1) + (r - 1)) = 1
      rw [← two_mul, pow_mul]
      norm_num, one_mul,
    show ((borderDiag r A c).submatrix e e) (Fin.last (r - 1)) (Fin.last (r - 1)) = c by
      simp [submatrix_apply, borderDiag, hlast],
    show ((borderDiag r A c).submatrix e e).submatrix
      (Fin.last (r - 1)).succAbove (Fin.last (r - 1)).succAbove = A from Matrix.ext fun i j ↦ by
        simp [submatrix_apply, Fin.succAbove_last, borderDiag, (show (e i.castSucc).1 < r - 1 from
          i.isLt), (show (e j.castSucc).1 < r - 1 from j.isLt)]
        rfl, mul_comm]
private lemma dotProduct_borderDiag_mulVec {r : ℕ} (hr : 1 ≤ r) (A : Matrix (Fin (r - 1)) (Fin (r -
    1)) ℂ) (c : ℂ) (x : Fin r → ℂ) : star x ⬝ᵥ (borderDiag r A c *ᵥ x) = star (fun i : Fin (r - 1) ↦
    x ⟨i.1, lt_of_lt_of_le i.isLt (Nat.sub_le r 1)⟩) ⬝ᵥ (A *ᵥ fun i : Fin (r - 1) ↦ x ⟨i.1,
    lt_of_lt_of_le i.isLt (Nat.sub_le r 1)⟩) + star (x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) * (c * x
    ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) := by
  rw [dotProduct, fin_sum_split hr, dotProduct]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.star_apply]
    congr 1
    rw [mulVec, dotProduct, fin_sum_split hr, mulVec, dotProduct, show borderDiag r A c ⟨i.1,
      lt_of_lt_of_le i.isLt (Nat.sub_le r 1)⟩
        ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ * x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ = 0 by
          simp [borderDiag, i.isLt], add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [borderDiag, i.isLt, j.isLt]
  · simp only [Pi.star_apply, mulVec, dotProduct]
    rw [fin_sum_split hr, Finset.sum_eq_zero fun k _ ↦ by simp [borderDiag, k.isLt], zero_add]
    simp [borderDiag]
theorem posDef_borderDiag_iff {r : ℕ} (hr : 1 ≤ r) (A : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) (t :
    ℝ) : (borderDiag r A (t : ℂ)).PosDef ↔ A.PosDef ∧ 0 < t := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hH, hpos⟩
    refine ⟨⟨Matrix.ext fun i j ↦ ?_, fun x hx ↦ ?_⟩, ?_⟩
    · simpa [borderDiag, i.isLt, j.isLt] using congrArg (fun M ↦ M ⟨i.1, lt_of_lt_of_le i.isLt
        (Nat.sub_le r 1)⟩ ⟨j.1, lt_of_lt_of_le j.isLt (Nat.sub_le r 1)⟩) hH.eq
    · let y : Fin r → ℂ := fun k ↦ if hk : k.1 < r - 1 then x ⟨k.1, hk⟩ else 0
      have hy : y ≠ 0 := fun hy0 ↦ hx (funext fun i ↦ by
        simpa [y, i.isLt] using congrFun hy0 ⟨i.1, lt_of_lt_of_le i.isLt (Nat.sub_le r 1)⟩)
      have hq := hpos hy
      rw [dotProduct_borderDiag_mulVec hr] at hq
      simpa [show (fun i : Fin (r - 1) ↦ y ⟨i.1, lt_of_lt_of_le i.isLt (Nat.sub_le r 1)⟩) = x from
        funext fun i ↦ by simp [y, i.isLt], show y ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ = 0 by
        simp [y]] using hq
    · let y : Fin r → ℂ := fun k ↦ if k.1 < r - 1 then 0 else 1
      have hy : y ≠ 0 := fun hy0 ↦ by
        simpa [y] using congrFun hy0 ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
      have hq := hpos hy
      rw [dotProduct_borderDiag_mulVec hr, show (fun i : Fin (r - 1) ↦ y ⟨i.1, lt_of_lt_of_le i.isLt
        (Nat.sub_le r 1)⟩) = 0 from funext fun i ↦ by simp [y, i.isLt], show y ⟨r - 1, Nat.sub_lt hr
        Nat.one_pos⟩ = 1 by simp [y], star_zero, zero_dotProduct, zero_add, star_one, one_mul,
        mul_one] at hq
      exact Complex.real_lt_real.mp hq
  · rintro ⟨⟨hAH, hApos⟩, ht⟩
    refine ⟨by rw [IsHermitian, borderDiag_conjTranspose, hAH.eq, Complex.star_def,
      Complex.conj_ofReal], fun x hx ↦ ?_⟩
    rw [dotProduct_borderDiag_mulVec hr]
    let x₁ : Fin (r - 1) → ℂ := fun i ↦ x ⟨i.1, lt_of_lt_of_le i.isLt (Nat.sub_le r 1)⟩
    let xl : ℂ := x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
    have hxl_eq : star xl * ((t : ℂ) * xl) = ((t * Complex.normSq xl : ℝ) : ℂ) := by
      rw [Complex.star_def, show (starRingEnd ℂ) xl * ((t : ℂ) * xl) = (t : ℂ) * (xl * (starRingEnd
        ℂ) xl) by ring, Complex.mul_conj, Complex.ofReal_mul]
    change 0 < star x₁ ⬝ᵥ (A *ᵥ x₁) + star xl * ((t : ℂ) * xl)
    rw [hxl_eq]
    by_cases hx₁ : x₁ = 0
    · have hxl : xl ≠ 0 := fun hxl0 ↦ hx (funext fun k ↦ by
        by_cases hk : k.1 < r - 1
        · simpa [x₁] using congrFun hx₁ ⟨k.1, hk⟩
        · have hkeq : k = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := Fin.ext (show k.1 = r - 1 by omega)
          rwa [hkeq])
      rw [hx₁, star_zero, zero_dotProduct, zero_add]
      exact Complex.real_lt_real.mpr (mul_pos ht (Complex.normSq_pos.mpr hxl))
    · exact add_pos_of_pos_of_nonneg (hApos hx₁) (Complex.real_le_real.mpr (mul_nonneg (le_of_lt ht)
        (Complex.normSq_nonneg xl)))
/-- Braun-Krieg cusp boundary ray embedding $\iota_r(Z_1, t) = \mathrm{diag}(Z_1, i t)$. -/
def cuspRay (r : ℕ) (Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) (t : ℝ) : Matrix (Fin r) (Fin r) ℂ
  := borderDiag r Z₁ (Complex.I * (t : ℂ))
@[scoped simp] theorem hermImag_cuspRay (r : ℕ) (Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) (t : ℝ)
    : hermImag (cuspRay r Z₁ t) = borderDiag r (hermImag Z₁) (t : ℂ) := by
  rw [cuspRay, hermImag, borderDiag_conjTranspose, borderDiag_sub, borderDiag_smul]
  congr 1
  rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
  field_simp [Complex.I_ne_zero]
  ring
theorem det_hermImag_cuspRay {r : ℕ} (hr : 2 ≤ r) (Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) (t :
    ℝ) : (hermImag (cuspRay r Z₁ t)).det = (t : ℂ) * (hermImag Z₁).det := by
  rw [hermImag_cuspRay, det_borderDiag (by omega), mul_comm]
theorem re_det_hermImag_cuspRay_pos {r : ℕ} (hr : 2 ≤ r) {Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ}
    {t : ℝ} (hdet : 0 < ((hermImag Z₁).det).re) (him : ((hermImag Z₁).det).im = 0) (ht : 0 < t) : 0
    < ((hermImag (cuspRay r Z₁ t)).det).re := by
  rw [det_hermImag_cuspRay hr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him, mul_zero,
    sub_zero]
  exact mul_pos ht hdet
theorem isUpperHalf_cuspRay_iff {r : ℕ} (hr : 2 ≤ r) (Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ)
    (t : ℝ) : IsUpperHalf (cuspRay r Z₁ t) ↔ IsUpperHalf Z₁ ∧ 0 < t := by
  rw [IsUpperHalf, hermImag_cuspRay]
  exact posDef_borderDiag_iff (by omega) (hermImag Z₁) t
theorem isHermUpperHalf_cuspRay {r : ℕ} (hr : 2 ≤ r) {Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ} {t
  : ℝ} (hZ₁ : IsUpperHalf Z₁) (ht : 0 < t) : IsUpperHalf (cuspRay r Z₁ t) :=
  (isUpperHalf_cuspRay_iff hr Z₁ t).mpr ⟨hZ₁, ht⟩
/-! ### 2. Imaginary Quadratic Dual Lattice and Semi-Definite Hermitian Fourier Restriction -/
/-- Pure-data parameters of an imaginary quadratic order for $E = \mathbb{Q}(\sqrt{-d})$. -/
structure ImagQuadLattice where
  /-- Squarefree positive radicand $d$ of $E = \mathbb{Q}(\sqrt{-d})$. -/
  radicand : ℕ
  /-- Absolute value $D > 0$ of the fundamental discriminant $-D$ of $E$. -/
  absDisc : ℕ
  /-- Parity numerator $\varepsilon \in \{0, 1\}$ of $\omega_E = (\varepsilon + i\sqrt{D}) / 2$. -/
  traceShift : ℕ
theorem ImagQuadLattice.ext {L₁ L₂ : ImagQuadLattice} (hr : L₁.radicand = L₂.radicand) (hd :
    L₁.absDisc = L₂.absDisc) (ht : L₁.traceShift = L₂.traceShift) : L₁ = L₂ :=
  match L₁, L₂, hr, hd, ht with
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
theorem ImagQuadLattice.ext_iff (L₁ L₂ : ImagQuadLattice) : L₁ = L₂ ↔ L₁.radicand = L₂.radicand ∧
  L₁.absDisc = L₂.absDisc ∧ L₁.traceShift = L₂.traceShift := ⟨fun h ↦ ⟨congrArg _ h, congrArg _ h,
  congrArg _ h⟩, fun h ↦ ImagQuadLattice.ext h.1 h.2.1 h.2.2⟩
/-- Scoped decidable equality on `ImagQuadLattice`. -/
scoped instance instDecidableEqImagQuadLat : DecidableEq ImagQuadLattice := fun L₁ L₂ ↦
  decidable_of_iff _ (ImagQuadLattice.ext_iff L₁ L₂).symm
/-- Fundamental discriminant and integral basis predicate for $E = \mathbb{Q}(\sqrt{-d})$. -/
def IsFundQuad (L : ImagQuadLattice) : Prop := 1 ≤ L.radicand ∧ Squarefree L.radicand ∧
  L.traceShift ≤ 1 ∧ L.absDisc = (if L.radicand % 4 = 3 then L.radicand else 4 * L.radicand) ∧
  L.traceShift = (if L.radicand % 4 = 3 then 1 else 0)
/-- Canonical ring-of-integers generator $\omega_E = (\varepsilon + i\sqrt{D}) / 2$. -/
noncomputable def ringIntGen (L : ImagQuadLattice) : ℂ := (((L.traceShift : ℝ) : ℂ) + Complex.I *
  (Real.sqrt (L.absDisc : ℝ) : ℂ)) / 2
/-- Off-diagonal inverse-different element $(u / 2) + i (2 v - \varepsilon u) / (2 \sqrt{D})$. -/
noncomputable def dualLatEntry (L : ImagQuadLattice) (u v : ℤ) : ℂ := (u : ℂ) / 2 + Complex.I * (((2
  * (v : ℝ) - (L.traceShift : ℝ) * (u : ℝ)) / (2 * Real.sqrt (L.absDisc : ℝ)) : ℝ) : ℂ)
theorem two_re_ringInt_dualLatEntry (L : ImagQuadLattice) (hD : 1 ≤ L.absDisc) (x y u v : ℤ) : 2 *
    (star ((x : ℂ) + (y : ℂ) * ringIntGen L) * dualLatEntry L u v).re = ((x * u + y * v : ℤ) : ℝ) :=
    by
  have hsqrt : Real.sqrt (L.absDisc : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast (by
    omega : 0 < L.absDisc)))
  rw [ringIntGen, dualLatEntry, Complex.star_def]
  simp only [map_add, map_intCast, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  field_simp [hsqrt]
  push_cast
  ring
/-- Upper-left $(r - 1) \times (r - 1)$ principal block $\beta_1$ of $\beta \in M_r(\mathbb{C})$. -/
def cuspSubblock {r : ℕ} (β : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ :=
  Matrix.of fun i j ↦ β ⟨i.1, lt_of_lt_of_le i.isLt (Nat.sub_le r 1)⟩ ⟨j.1, lt_of_lt_of_le j.isLt
  (Nat.sub_le r 1)⟩
/-- Off-diagonal last-column vector $\gamma \in \mathbb{C}^{r-1}$ of $\beta \in M_r(\mathbb{C})$. -/
def cuspCol {r : ℕ} (β : Matrix (Fin r) (Fin r) ℂ) : Fin (r - 1) → ℂ := fun i ↦ if hr : 1 ≤ r then β
  ⟨i.1, lt_of_lt_of_le i.isLt (Nat.sub_le r 1)⟩ ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ else 0
/-- Real part $b = \mathrm{Re}(\beta_{r-1, r-1})$ of the bottom-right entry of $\beta$. -/
def cuspCorner {r : ℕ} (β : Matrix (Fin r) (Fin r) ℂ) : ℝ := if hr : 1 ≤ r then (β ⟨r - 1,
  Nat.sub_lt hr Nat.one_pos⟩ ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩).re else 0
@[scoped simp] theorem cuspSubblock_borderDiag (r : ℕ) (A : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) (c
  : ℂ) : cuspSubblock (borderDiag r A c) = A := Matrix.ext fun _ _ ↦ by simp [cuspSubblock,
  borderDiag]
theorem cuspCorner_borderDiag {r : ℕ} (hr : 1 ≤ r) (A : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) (c :
  ℂ) : cuspCorner (borderDiag r A c) = c.re := by simp [cuspCorner, hr, borderDiag]
theorem posSemidef_cuspSubblock {r : ℕ} (hr : 1 ≤ r) {β : Matrix (Fin r) (Fin r) ℂ} (hβ :
    β.PosSemidef) : (cuspSubblock β).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hβ ⊢
  refine ⟨Matrix.ext fun i j ↦ by
    simpa [cuspSubblock, conjTranspose_apply] using congrArg (fun M ↦ M ⟨i.1, lt_of_lt_of_le i.isLt
      (Nat.sub_le r 1)⟩ ⟨j.1, lt_of_lt_of_le j.isLt (Nat.sub_le r 1)⟩) hβ.1.eq, fun x ↦ ?_⟩
  let y : Fin r → ℂ := fun k ↦ if hk : k.1 < r - 1 then x ⟨k.1, hk⟩ else 0
  have hdot : star y ⬝ᵥ (β *ᵥ y) = star x ⬝ᵥ (cuspSubblock β *ᵥ x) := by
    rw [dotProduct, fin_sum_split hr, dotProduct, show (star y) ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ *
      (β *ᵥ y) ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ = 0 by simp [y], add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.star_apply, y, i.isLt, ↓reduceDIte]
    congr 1
    rw [mulVec, dotProduct, fin_sum_split hr, mulVec, dotProduct, show β ⟨i.1, lt_of_lt_of_le i.isLt
      (Nat.sub_le r 1)⟩ ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ * y ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ =
      0 by simp [y], add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [cuspSubblock, j.isLt]
  exact hdot ▸ hβ.2 y
private lemma isHermitian_diag_im_zero {n : ℕ} {β : Matrix (Fin n) (Fin n) ℂ} (hβ : β.IsHermitian)
    (i : Fin n) : (β i i).im = 0 := by
  have hi := congrArg (fun M ↦ (M i i).im) hβ.eq
  simp only [conjTranspose_apply, Complex.star_def, Complex.conj_im] at hi
  linarith
private lemma posSemidef_two_point_quad {n : ℕ} {β : Matrix (Fin n) (Fin n) ℂ} (hβ : β.PosSemidef)
    {i k : Fin n} (hik : i ≠ k) (u v : ℂ) : 0 ≤ (β i i).re * Complex.normSq u + 2 * (star u * (β i k
    * v)).re + (β k k).re * Complex.normSq v := by
  let x : Fin n → ℂ := fun m ↦ if m = i then u else if m = k then v else 0
  have hnonneg := hβ.re_dotProduct_nonneg x
  have hsupp : ∀ m : Fin n, m ∉ ({i, k} : Finset (Fin n)) → x m = 0 := fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [x, hm.1, hm.2]
  have hmv : ∀ a : Fin n, (β *ᵥ x) a = β a i * u + β a k * v := fun a ↦ by
    rw [mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ ({i, k} : Finset (Fin n))) (fun
      m _ hm ↦ by simp [hsupp m hm]), Finset.sum_pair hik]
    simp [x, hik.symm]
  have hdiag : ∀ c w : ℂ, (star w * (c * w)).re = c.re * Complex.normSq w := fun c w ↦ by
    rw [show star w * (c * w) = c * (w * star w) by ring, Complex.star_def, Complex.mul_conj,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [show RCLike.re (star x ⬝ᵥ (β *ᵥ x)) = (β i i).re * Complex.normSq u + 2 * (star u * (β i k *
    v)).re +
        (β k k).re * Complex.normSq v by
    rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ ({i, k} : Finset (Fin n))) (fun m _ hm ↦
      by simp [hsupp m hm]), Finset.sum_pair hik, hmv i, hmv k,
      show β k i = star (β i k) by
        simpa [conjTranspose_apply] using (congrArg (fun M ↦ M k i) hβ.isHermitian.eq).symm]
    simp only [Pi.star_apply, x, ↓reduceIte, hik.symm]
    change (star u * (β i i * u + β i k * v) + star v * (star (β i k) * u + β k k * v)).re = _
    simp only [mul_add, Complex.add_re, hdiag, show (star v * (star (β i k) * u)).re =
      (star u * (β i k * v)).re by
        rw [show star v * (star (β i k) * u) = star (star u * (β i k * v)) by
          simp only [star_mul, star_star]
          ring, Complex.star_def, Complex.conj_re]]
    ring] at hnonneg
  exact hnonneg
theorem cuspCorner_nonneg {r : ℕ} (hr : 1 ≤ r) {β : Matrix (Fin r) (Fin r) ℂ} (hβ : β.PosSemidef) :
    0 ≤ cuspCorner β := by
  let last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  let x : Fin r → ℂ := fun m ↦ if m = last then 1 else 0
  have hx : RCLike.re (star x ⬝ᵥ (β *ᵥ x)) = (β last last).re := by
    rw [dotProduct, Finset.sum_eq_single last (fun m _ hm ↦ by simp [x, hm]) (fun habs ↦ absurd
      (Finset.mem_univ last) habs)]
    simp only [Pi.star_apply, x, ↓reduceIte, star_one, one_mul, mulVec, dotProduct]
    rw [Finset.sum_eq_single last (fun m _ hm ↦ by simp [hm]) (fun habs ↦ absurd (Finset.mem_univ
      last) habs)]
    simp
  simpa [cuspCorner, hr, hx] using hβ.re_dotProduct_nonneg x
theorem normSq_cuspCol_le {r : ℕ} (hr : 2 ≤ r) {β : Matrix (Fin r) (Fin r) ℂ} (hβ : β.PosSemidef) (j
    : Fin (r - 1)) : Complex.normSq (cuspCol β j) ≤ (cuspSubblock β j j).re * cuspCorner β := by
  have hr1 : 1 ≤ r := by omega
  let i : Fin r := ⟨j.1, lt_of_lt_of_le j.isLt (Nat.sub_le r 1)⟩
  let k : Fin r := ⟨r - 1, Nat.sub_lt hr1 Nat.one_pos⟩
  have hik : i ≠ k := fun heq ↦ Nat.ne_of_lt j.isLt (congrArg Fin.val heq)
  have hb_nonneg : 0 ≤ (β k k).re := by simpa [cuspCorner, hr1, k] using cuspCorner_nonneg hr1 hβ
  rw [show cuspCol β j = β i k by simp [cuspCol, hr1, i, k], show cuspSubblock β j j = β i i by simp
    [cuspSubblock, i], show cuspCorner β = (β k k).re by simp [cuspCorner, hr1, k]]
  have hcross : ∀ a : ℝ, (star (a : ℂ) * (β i k * (-star (β i k)))).re =
      -a * Complex.normSq (β i k) := fun a ↦ by
    rw [Complex.star_def, Complex.conj_ofReal, show (a : ℂ) * (β i k * -(starRingEnd ℂ) (β i k)) =
      (-(a : ℂ)) * (β i k * (starRingEnd ℂ) (β i k)) by ring, Complex.mul_conj, ←
      Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  rcases eq_or_lt_of_le hb_nonneg with hb0 | hbpos
  · by_contra hlt
    push Not at hlt
    have hnsq_pos : 0 < Complex.normSq (β i k) := by rwa [← hb0, mul_zero] at hlt
    let s : ℝ := ((β i i).re + 1) / (2 * Complex.normSq (β i k))
    have hq := posSemidef_two_point_quad hβ hik 1 (-(s : ℂ) * star (β i k))
    have hc1 : (star (1 : ℂ) * (β i k * (-(s : ℂ) * star (β i k)))).re =
        -s * Complex.normSq (β i k) := by
      rw [star_one, one_mul, Complex.star_def, show β i k * (-(s : ℂ) * (starRingEnd ℂ) (β i k)) =
        (-(s : ℂ)) * (β i k * (starRingEnd ℂ) (β i k)) by ring, Complex.mul_conj,
        ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [Complex.normSq_one, mul_one, ← hb0, zero_mul, add_zero, hc1] at hq
    have hs_eval : 2 * (-s * Complex.normSq (β i k)) = -((β i i).re + 1) := by
      dsimp [s]
      field_simp [ne_of_gt hnsq_pos]
    linarith
  · have hq := posSemidef_two_point_quad hβ hik ((β k k).re : ℂ) (-star (β i k))
    have hnsq_re : Complex.normSq ((β k k).re : ℂ) = (β k k).re * (β k k).re :=
      Complex.normSq_ofReal _
    have hnsq_neg : Complex.normSq (-star (β i k)) = Complex.normSq (β i k) := by
      rw [Complex.normSq_neg, Complex.star_def, Complex.normSq_conj]
    rw [hnsq_re, hnsq_neg, hcross (β k k).re] at hq
    linarith [nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (β k k).re * ((β i i).re * (β k k).re -
      Complex.normSq (β i k))) hbpos]
theorem cuspCol_eq_zero_of_corner {r : ℕ} (hr : 2 ≤ r) {β : Matrix (Fin r) (Fin r) ℂ} (hβ :
    β.PosSemidef) (hb : cuspCorner β = 0) : cuspCol β = 0 := by
  ext j
  have hle := normSq_cuspCol_le hr hβ j
  rw [hb, mul_zero] at hle
  exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
theorem eq_borderDiag_of_corner {r : ℕ} (hr : 2 ≤ r) {β : Matrix (Fin r) (Fin r) ℂ} (hβ :
    β.PosSemidef) (hb : cuspCorner β = 0) : β = borderDiag r (cuspSubblock β) 0 := by
  have hr1 : 1 ≤ r := by omega
  have hcol := cuspCol_eq_zero_of_corner hr hβ hb
  let last : Fin r := ⟨r - 1, Nat.sub_lt hr1 Nat.one_pos⟩
  have hlast_eq : ∀ {k : Fin r}, ¬ k.1 < r - 1 → k = last := fun {k} hk ↦ Fin.ext (show k.1 = r - 1
    by omega)
  ext i j
  simp only [borderDiag, of_apply, cuspSubblock]
  split_ifs with hi hj hj2
  · rfl
  · have hcj := congrFun hcol ⟨i.1, hi⟩
    simp only [cuspCol, hr1, ↓reduceDIte, Pi.zero_apply] at hcj
    rwa [hlast_eq hj]
  · have hcj := congrFun hcol ⟨j.1, hj2⟩
    simp only [cuspCol, hr1, ↓reduceDIte, Pi.zero_apply] at hcj
    have hsym := congrArg (fun M ↦ M i j) hβ.isHermitian.eq
    simp only [conjTranspose_apply] at hsym
    rw [← hsym, hlast_eq hi, hcj, star_zero]
  · rw [hlast_eq hi, hlast_eq hj2]
    exact Complex.ext (by simpa [cuspCorner, hr1] using hb) (isHermitian_diag_im_zero hβ.isHermitian
      last)
theorem trace_mul_cuspRay {r : ℕ} (hr : 2 ≤ r) {β : Matrix (Fin r) (Fin r) ℂ} (hβ : β.IsHermitian)
    (Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) (t : ℝ) : (β * cuspRay r Z₁ t).trace = (cuspSubblock
    β * Z₁).trace + Complex.I * (cuspCorner β : ℂ) * (t : ℂ) := by
  have hr1 : 1 ≤ r := by omega
  rw [trace, fin_sum_split hr1]
  congr 1
  · rw [trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [diag_apply, Matrix.mul_apply]
    rw [fin_sum_split hr1, show β ⟨i.1, lt_of_lt_of_le i.isLt (Nat.sub_le r 1)⟩ ⟨r - 1, Nat.sub_lt
      hr1 Nat.one_pos⟩ * cuspRay r Z₁ t ⟨r - 1, Nat.sub_lt hr1 Nat.one_pos⟩ ⟨i.1, lt_of_lt_of_le
      i.isLt (Nat.sub_le r 1)⟩ = 0 by simp [cuspRay, borderDiag, i.isLt], add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [cuspRay, borderDiag, cuspSubblock, k.isLt, i.isLt]
  · simp only [diag_apply, Matrix.mul_apply]
    rw [fin_sum_split hr1, Finset.sum_eq_zero fun k _ ↦ by simp [cuspRay, borderDiag, k.isLt],
      zero_add]
    have hdiag : β ⟨r - 1, Nat.sub_lt hr1 Nat.one_pos⟩ ⟨r - 1, Nat.sub_lt hr1 Nat.one_pos⟩ =
      (cuspCorner β : ℂ) := Complex.ext (by simp [cuspCorner, hr1]) (by rw [isHermitian_diag_im_zero
      hβ, Complex.ofReal_im])
    simp only [cuspRay, borderDiag, of_apply, lt_irrefl (r - 1), ↓reduceDIte, ↓reduceIte, hdiag]
    ring
/-- Hermitian Fourier exponential monomial $e^{2 \pi i \mathrm{tr}(\beta Z)}$. -/
noncomputable def fourierMonomial {n : ℕ} (β Z : Matrix (Fin n) (Fin n) ℂ) : ℂ := Complex.exp (2 *
  (Real.pi : ℂ) * Complex.I * (β * Z).trace)
@[scoped simp] theorem fourierMonomial_zero_left {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) :
  fourierMonomial (0 : Matrix (Fin n) (Fin n) ℂ) Z = 1 := by simp [fourierMonomial]
theorem fourierMonomial_add_left {n : ℕ} (β₁ β₂ Z : Matrix (Fin n) (Fin n) ℂ) : fourierMonomial (β₁
    + β₂) Z = fourierMonomial β₁ Z * fourierMonomial β₂ Z := by
  rw [fourierMonomial, fourierMonomial, fourierMonomial, add_mul, trace_add, mul_add,
    Complex.exp_add]
theorem fourierMonomial_cuspRay {r : ℕ} (hr : 2 ≤ r) {β : Matrix (Fin r) (Fin r) ℂ} (hβ :
    β.IsHermitian) (Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) (t : ℝ) : fourierMonomial β (cuspRay
    r Z₁ t) = fourierMonomial (cuspSubblock β) Z₁ * Complex.exp (-((2 * Real.pi * cuspCorner β * t :
    ℝ) : ℂ)) := by
  rw [fourierMonomial, fourierMonomial, trace_mul_cuspRay hr hβ, mul_add, Complex.exp_add]
  congr 2
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring
theorem norm_fourierMonomial_ray {r : ℕ} (hr : 2 ≤ r) {β : Matrix (Fin r) (Fin r) ℂ} (hβ :
    β.IsHermitian) (Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) (t : ℝ) : ‖fourierMonomial β (cuspRay
    r Z₁ t)‖ = ‖fourierMonomial (cuspSubblock β) Z₁‖ * Real.exp (-(2 * Real.pi * cuspCorner β * t))
    := by
  rw [fourierMonomial_cuspRay hr hβ, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
theorem tendsto_exp_cusp_decay {b : ℝ} (hb : 0 < b) : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(2 *
    Real.pi * b * t))) Filter.atTop (nhds 0) := by
  have hc : 0 < 2 * Real.pi * b := by positivity
  exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
    (Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id))
@[scoped simp] theorem exp_cusp_zero_corner (t : ℝ) : Real.exp (-(2 * Real.pi * (0 : ℝ) * t)) = 1 :=
  by simp
theorem tendsto_monomial_pos_corner {r : ℕ} (hr : 2 ≤ r) {β : Matrix (Fin r) (Fin r) ℂ} (hβ :
    β.IsHermitian) (hb : 0 < cuspCorner β) (Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) :
    Filter.Tendsto (fun t : ℝ ↦ fourierMonomial β (cuspRay r Z₁ t)) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, funext (norm_fourierMonomial_ray hr hβ Z₁), ← mul_zero
    ‖fourierMonomial (cuspSubblock β) Z₁‖]
  exact (tendsto_exp_cusp_decay hb).const_mul _
theorem tendsto_monomial_zero_corner {r : ℕ} (hr : 2 ≤ r) {β : Matrix (Fin r) (Fin r) ℂ} (hβ :
    β.IsHermitian) (hb : cuspCorner β = 0) (Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) :
    Filter.Tendsto (fun t : ℝ ↦ fourierMonomial β (cuspRay r Z₁ t)) Filter.atTop (nhds
    (fourierMonomial (cuspSubblock β) Z₁)) :=
  tendsto_const_nhds.congr fun _ ↦ by simp [fourierMonomial_cuspRay hr hβ, hb]
/-- Analytic Siegel $\Phi$-operator $(\Phi F)(Z_1) = \lim_{t \to +\infty} F(\iota_r(Z_1, t))$. -/
noncomputable def siegelPhi (r : ℕ) (F : Matrix (Fin r) (Fin r) ℂ → ℂ) (Z₁ : Matrix (Fin (r - 1))
  (Fin (r - 1)) ℂ) : ℂ := Filter.limUnder Filter.atTop (fun t : ℝ ↦ F (cuspRay r Z₁ t))
/-- Convergence predicate for $(\Phi F)(Z_1) = \lim_{t \to +\infty} F(\iota_r(Z_1, t))$. -/
def HasPhiLimit (r : ℕ) (F : Matrix (Fin r) (Fin r) ℂ → ℂ) (Z₁ : Matrix (Fin (r - 1)) (Fin (r
  - 1)) ℂ) : Prop := ∃ w : ℂ, Filter.Tendsto (fun t : ℝ ↦ F (cuspRay r Z₁ t)) Filter.atTop (nhds w)
theorem siegelPhi_eq_of_tendsto {r : ℕ} {F : Matrix (Fin r) (Fin r) ℂ → ℂ} {Z₁ : Matrix (Fin (r -
  1)) (Fin (r - 1)) ℂ} {w : ℂ} (h : Filter.Tendsto (fun t : ℝ ↦ F (cuspRay r Z₁ t)) Filter.atTop
  (nhds w)) : siegelPhi r F Z₁ = w := h.limUnder_eq
theorem siegelPhi_monomial_pos {r : ℕ} (hr : 2 ≤ r) {β : Matrix (Fin r) (Fin r) ℂ} (hβ :
  β.IsHermitian) (hb : 0 < cuspCorner β) (Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) : siegelPhi r
  (fourierMonomial β) Z₁ = 0 := siegelPhi_eq_of_tendsto (tendsto_monomial_pos_corner hr hβ hb Z₁)
theorem siegelPhi_monomial_zero {r : ℕ} (hr : 2 ≤ r) {β : Matrix (Fin r) (Fin r) ℂ} (hβ :
  β.IsHermitian) (hb : cuspCorner β = 0) (Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) : siegelPhi r
  (fourierMonomial β) Z₁ = fourierMonomial (cuspSubblock β) Z₁ := siegelPhi_eq_of_tendsto
  (tendsto_monomial_zero_corner hr hβ hb Z₁)
/-- Pure-data finite Hermitian Fourier expansion of genus $r$, mode count $m$, weight $\kappa$. -/
structure HermFourierSum (r m : ℕ) where
  /-- Modular weight $\kappa$ of the expansion. -/
  weight : ℕ
  /-- Indexed family of $r \times r$ complex Fourier exponent matrices $\beta_s$. -/
  freq : Fin m → Matrix (Fin r) (Fin r) ℂ
  /-- Indexed family of complex Fourier coefficients $a_s \in \mathbb{C}$. -/
  coeff : Fin m → ℂ
theorem HermFourierSum.ext {r m : ℕ} {S₁ S₂ : HermFourierSum r m} (hw : S₁.weight = S₂.weight) (hf :
    S₁.freq = S₂.freq) (hc : S₁.coeff = S₂.coeff) : S₁ = S₂ :=
  match S₁, S₂, hw, hf, hc with
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
theorem HermFourierSum.ext_iff {r m : ℕ} (S₁ S₂ : HermFourierSum r m) : S₁ = S₂ ↔ S₁.weight =
  S₂.weight ∧ S₁.freq = S₂.freq ∧ S₁.coeff = S₂.coeff := ⟨fun h ↦ ⟨congrArg _ h, congrArg _ h,
  congrArg _ h⟩, fun h ↦ HermFourierSum.ext h.1 h.2.1 h.2.2⟩
/-- Koecher positive semi-definiteness and positive weight ($\kappa \ge 1$, $\beta_s \ge 0$). -/
def IsSemidefFourier {r m : ℕ} (S : HermFourierSum r m) : Prop := 1 ≤ S.weight ∧ ∀ s : Fin m,
  (S.freq s).PosSemidef
/-- Analytic evaluation $\sum_s a_s e^{2\pi i\mathrm{tr}(\beta_s Z)}$ on $M_r(\mathbb{C})$. -/
noncomputable def evalFourierSum {r m : ℕ} (S : HermFourierSum r m) (Z : Matrix (Fin r) (Fin r) ℂ) :
  ℂ := ∑ s : Fin m, S.coeff s * fourierMonomial (S.freq s) Z
/-- Krieg-Nagaoka boundary-restricted Fourier sum on $M_{r-1}(\mathbb{C})$. -/
noncomputable def phiFourierSum {r m : ℕ} (S : HermFourierSum r m) : HermFourierSum (r - 1) m :=
  ⟨S.weight, fun s ↦ cuspSubblock (S.freq s), fun s ↦ if cuspCorner (S.freq s) = 0 then S.coeff s
  else 0⟩
theorem isSemiDef_phiFourierSum {r m : ℕ} (hr : 1 ≤ r) {S : HermFourierSum r m} (hS :
  IsSemidefFourier S) : IsSemidefFourier (phiFourierSum S) := ⟨hS.1, fun s ↦ posSemidef_cuspSubblock
  hr (hS.2 s)⟩
private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {g : ι → ℂ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun t : ℝ ↦ ∑ i ∈ s, f i t) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
  | insert a t ha ih =>
      simpa [Finset.sum_insert ha] using (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i
        (Finset.mem_insert_of_mem hi))
theorem tendsto_evalFourierSum {r m : ℕ} (hr : 2 ≤ r) {S : HermFourierSum r m} (hS :
    IsSemidefFourier S) (Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) : Filter.Tendsto (fun t : ℝ ↦
    evalFourierSum S (cuspRay r Z₁ t)) Filter.atTop (nhds (evalFourierSum (phiFourierSum S) Z₁)) :=
    by
  dsimp only [evalFourierSum, phiFourierSum]
  refine tendsto_sum_finset Finset.univ fun s _ ↦ ?_
  have hpsd := hS.2 s
  rcases eq_or_lt_of_le (cuspCorner_nonneg (by omega) hpsd) with hb0 | hbpos
  · rw [ite_true hb0.symm]
    exact (tendsto_monomial_zero_corner hr hpsd.isHermitian hb0.symm Z₁).const_mul (S.coeff s)
  · rw [ite_false (ne_of_gt hbpos), zero_mul, ← mul_zero (S.coeff s)]
    exact (tendsto_monomial_pos_corner hr hpsd.isHermitian hbpos Z₁).const_mul (S.coeff s)
theorem hasLimit_evalFourierSum {r m : ℕ} (hr : 2 ≤ r) {S : HermFourierSum r m} (hS :
  IsSemidefFourier S) (Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) : HasPhiLimit r
  (evalFourierSum S) Z₁ := ⟨evalFourierSum (phiFourierSum S) Z₁, tendsto_evalFourierSum hr hS Z₁⟩
theorem siegelPhi_evalFourierSum {r m : ℕ} (hr : 2 ≤ r) {S : HermFourierSum r m} (hS :
  IsSemidefFourier S) (Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) : siegelPhi r (evalFourierSum S)
  Z₁ = evalFourierSum (phiFourierSum S) Z₁ := siegelPhi_eq_of_tendsto (tendsto_evalFourierSum hr hS
  Z₁)
/-! ### 3. Klingen Parabolic Embedding and Weight-$\kappa$ Automorphy Preservation -/
/-- Pure-data $2 \times 2$ block matrix $(A, B, C, D)$ in $M_{2n}(\mathbb{C})$ for $U(n, n)$. -/
structure UnitarySympBlock (n : ℕ) where
  /-- Upper-left $n \times n$ block $A$. -/
  ul : Matrix (Fin n) (Fin n) ℂ
  /-- Upper-right $n \times n$ block $B$. -/
  ur : Matrix (Fin n) (Fin n) ℂ
  /-- Lower-left $n \times n$ block $C$. -/
  ll : Matrix (Fin n) (Fin n) ℂ
  /-- Lower-right $n \times n$ block $D$. -/
  lr : Matrix (Fin n) (Fin n) ℂ
theorem UnitarySympBlock.ext {n : ℕ} {g₁ g₂ : UnitarySympBlock n} (hul : g₁.ul = g₂.ul) (hur : g₁.ur
    = g₂.ur) (hll : g₁.ll = g₂.ll) (hlr : g₁.lr = g₂.lr) : g₁ = g₂ :=
  match g₁, g₂, hul, hur, hll, hlr with
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl
theorem UnitarySympBlock.ext_iff {n : ℕ} (g₁ g₂ : UnitarySympBlock n) : g₁ = g₂ ↔ g₁.ul = g₂.ul ∧
  g₁.ur = g₂.ur ∧ g₁.ll = g₂.ll ∧ g₁.lr = g₂.lr := ⟨fun h ↦ ⟨congrArg _ h, congrArg _ h, congrArg _
  h, congrArg _ h⟩, fun h ↦ UnitarySympBlock.ext h.1 h.2.1 h.2.2.1 h.2.2.2⟩
/-- Standard skew-Hermitian form $J_n = \begin{pmatrix} 0 & -I_n \\ I_n & 0 \end{pmatrix}$. -/
def skewSympForm (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks 0 (-1) 1 0
/-- Block matrix realization of `UnitarySympBlock n` on $\mathbb{C}^n \oplus \mathbb{C}^n$. -/
def toSympMatrix {n : ℕ} (g : UnitarySympBlock n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks g.ul g.ur g.ll g.lr
/-- Defining relations of the Hermitian symplectic-unitary group $U(n, n)$. -/
def IsUnitarySymp {n : ℕ} (g : UnitarySympBlock n) : Prop := (g.ulᴴ * g.ll).IsHermitian ∧ (g.urᴴ *
  g.lr).IsHermitian ∧ g.ulᴴ * g.lr - g.llᴴ * g.ur = 1
theorem isUnitarySymp_iff_matrix {n : ℕ} (g : UnitarySympBlock n) : IsUnitarySymp g ↔ (toSympMatrix
    g)ᴴ * skewSympForm n * toSympMatrix g = skewSympForm n := by
  rw [IsUnitarySymp, toSympMatrix, skewSympForm, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
  simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, mul_zero, mul_neg,
    mul_one, zero_add, add_zero, neg_mul]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by rw [h1, add_neg_cancel], ?_, ?_, by rw [h2, add_neg_cancel]⟩,
    fun ⟨h1, h2, _, h4⟩ ↦ ⟨sub_eq_zero.mp (by rwa [sub_eq_add_neg]),
      sub_eq_zero.mp (by rwa [sub_eq_add_neg]), by rw [← neg_sub, sub_eq_add_neg, h2, neg_neg]⟩⟩
  · simpa [sub_eq_add_neg, neg_sub] using congrArg Neg.neg h3
  · simpa [sub_eq_add_neg] using congrArg conjTranspose h3
/-- Canonical factor of automorphy $J(g, Z) = C Z + D \in M_n(\mathbb{C})$. -/
def automorphyMat {n : ℕ} (g : UnitarySympBlock n) (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n)
  (Fin n) ℂ := g.ll * Z + g.lr
/-- Fractional linear Siegel-Braun action $g \cdot Z = (A Z + B)(C Z + D)^{-1}$. -/
noncomputable def sympAct {n : ℕ} (g : UnitarySympBlock n) (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix
  (Fin n) (Fin n) ℂ := (g.ul * Z + g.ur) * (automorphyMat g Z)⁻¹
theorem hermImag_sympAct {n : ℕ} {g : UnitarySympBlock n} {Z : Matrix (Fin n) (Fin n) ℂ} (hg :
    IsUnitarySymp g) (hu : IsUnit (automorphyMat g Z).det) : hermImag (sympAct g Z) =
    ((automorphyMat g Z)⁻¹)ᴴ * hermImag Z * (automorphyMat g Z)⁻¹ := by
  let M := automorphyMat g Z
  have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hu
  have hMinvH : (M⁻¹)ᴴ * Mᴴ = 1 := by rw [← conjTranspose_mul, hMinv, conjTranspose_one]
  have hAC : g.llᴴ * g.ul = g.ulᴴ * g.ll := by simpa [conjTranspose_mul] using hg.1.eq
  have hBD : g.lrᴴ * g.ur = g.urᴴ * g.lr := by simpa [conjTranspose_mul] using hg.2.1.eq
  have hDA : g.lrᴴ * g.ul - g.urᴴ * g.ll = 1 := by
    simpa [conjTranspose_sub, conjTranspose_mul] using congrArg conjTranspose hg.2.2
  have hcore : Mᴴ * (g.ul * Z + g.ur) - (g.ul * Z + g.ur)ᴴ * M = Z - Zᴴ := by
    dsimp [M, automorphyMat]
    simp only [conjTranspose_add, conjTranspose_mul]
    rw [show (Zᴴ * g.llᴴ + g.lrᴴ) * (g.ul * Z + g.ur) - (Zᴴ * g.ulᴴ + g.urᴴ) * (g.ll * Z + g.lr) =
      Zᴴ * (g.llᴴ * g.ul - g.ulᴴ * g.ll) * Z - Zᴴ * (g.ulᴴ * g.lr - g.llᴴ * g.ur) + (g.lrᴴ * g.ul -
      g.urᴴ * g.ll) * Z + (g.lrᴴ * g.ur - g.urᴴ * g.lr) by noncomm_ring, hAC, sub_self, mul_zero,
      zero_mul, zero_sub, hg.2.2, mul_one, hDA, one_mul, hBD, sub_self, add_zero, neg_add_eq_sub]
  have hdiff : sympAct g Z - (sympAct g Z)ᴴ = (M⁻¹)ᴴ * (Z - Zᴴ) * M⁻¹ := by
    rw [← hcore]
    dsimp [sympAct]
    change (g.ul * Z + g.ur) * M⁻¹ - ((g.ul * Z + g.ur) * M⁻¹)ᴴ = _
    rw [conjTranspose_mul, ← one_mul ((g.ul * Z + g.ur) * M⁻¹), ← hMinvH, ← mul_one ((M⁻¹)ᴴ * (g.ul
      * Z + g.ur)ᴴ), ← hMinv]
    noncomm_ring
  rw [hermImag, hermImag, hdiff, Matrix.mul_smul, Matrix.smul_mul]
theorem isUpperHalf_sympAct {n : ℕ} {g : UnitarySympBlock n} {Z : Matrix (Fin n) (Fin n) ℂ} (hg
    : IsUnitarySymp g) (hZ : IsUpperHalf Z) (hu : IsUnit (automorphyMat g Z).det) :
    IsUpperHalf (sympAct g Z) := by
  rw [IsUpperHalf, Matrix.posDef_iff_dotProduct_mulVec] at hZ
  rw [IsUpperHalf, hermImag_sympAct hg hu, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hZ.1.eq, Matrix.mul_assoc], fun x hx ↦ ?_⟩
  let y := (automorphyMat g Z)⁻¹ *ᵥ x
  have hy : y ≠ 0 := fun hy0 ↦ hx (by
    rw [← one_mulVec x, ← Matrix.mul_nonsing_inv _ hu, ← mulVec_mulVec,
      show (automorphyMat g Z)⁻¹ *ᵥ x = 0 from hy0, mulVec_zero])
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  exact hZ.2 hy
/-- Klingen parabolic embedding $U(r - 1, r - 1) \hookrightarrow U(r, r)$ fixing the $r$-th cusp. -/
def klingenLift (r : ℕ) (g₁ : UnitarySympBlock (r - 1)) : UnitarySympBlock r := ⟨borderDiag r g₁.ul
  1, borderDiag r g₁.ur 0, borderDiag r g₁.ll 0, borderDiag r g₁.lr 1⟩
theorem isUnitarySymp_klingenLift {r : ℕ} (hr : 2 ≤ r) {g₁ : UnitarySympBlock (r - 1)} (hg₁ :
    IsUnitarySymp g₁) : IsUnitarySymp (klingenLift r g₁) := by
  have hr1 : 1 ≤ r := by omega
  exact ⟨by simp [klingenLift, IsHermitian, borderDiag_mul hr1, hg₁.1.eq],
    by simp [klingenLift, IsHermitian, borderDiag_mul hr1, hg₁.2.1.eq],
    by simp [klingenLift, borderDiag_mul hr1, borderDiag_sub, borderDiag_one hr1, hg₁.2.2]⟩
theorem automorphyMat_klingenLift {r : ℕ} (hr : 2 ≤ r) (g₁ : UnitarySympBlock (r - 1)) (Z₁ : Matrix
    (Fin (r - 1)) (Fin (r - 1)) ℂ) (t : ℝ) : automorphyMat (klingenLift r g₁) (cuspRay r Z₁ t) =
    borderDiag r (automorphyMat g₁ Z₁) 1 := by
  dsimp [automorphyMat, klingenLift, cuspRay]
  rw [borderDiag_mul (by omega), zero_mul, borderDiag_add, zero_add]
theorem det_automorphy_klingenLift {r : ℕ} (hr : 2 ≤ r) (g₁ : UnitarySympBlock (r - 1)) (Z₁ : Matrix
    (Fin (r - 1)) (Fin (r - 1)) ℂ) (t : ℝ) : (automorphyMat (klingenLift r g₁) (cuspRay r Z₁ t)).det
    = (automorphyMat g₁ Z₁).det := by
  rw [automorphyMat_klingenLift hr, det_borderDiag (by omega), mul_one]
theorem sympAct_klingenLift_ray {r : ℕ} (hr : 2 ≤ r) (g₁ : UnitarySympBlock (r - 1)) (Z₁ : Matrix
    (Fin (r - 1)) (Fin (r - 1)) ℂ) (t : ℝ) (hu : IsUnit (automorphyMat g₁ Z₁).det) : sympAct
    (klingenLift r g₁) (cuspRay r Z₁ t) = cuspRay r (sympAct g₁ Z₁) t := by
  have hr1 : 1 ≤ r := by omega
  have hinv : (borderDiag r (automorphyMat g₁ Z₁) 1)⁻¹ = borderDiag r (automorphyMat g₁ Z₁)⁻¹ 1 :=
    Matrix.inv_eq_right_inv (by
      rw [borderDiag_mul hr1, Matrix.mul_nonsing_inv _ hu, mul_one, borderDiag_one hr1])
  rw [sympAct, automorphyMat_klingenLift hr, hinv]
  dsimp [klingenLift, cuspRay]
  rw [borderDiag_mul hr1, one_mul, borderDiag_add, add_zero, borderDiag_mul hr1, mul_one]
  rfl
/-- Weight-$\kappa$ Hermitian modular transformation law ($\kappa \ge 1$) on $\mathcal{H}_n$. -/
def IsWeightAutomorphic {n : ℕ} (Γ : Set (UnitarySympBlock n)) (κ : ℕ) (F : Matrix (Fin n) (Fin n) ℂ
  → ℂ) : Prop := 1 ≤ κ ∧ ∀ g ∈ Γ, ∀ Z : Matrix (Fin n) (Fin n) ℂ, IsUpperHalf Z → IsUnit
  (automorphyMat g Z).det → F (sympAct g Z) = ((automorphyMat g Z).det) ^ κ * F Z
theorem siegelPhi_automorphy_pt {r κ : ℕ} (hr : 2 ≤ r) {Γ : Set (UnitarySympBlock r)} {F : Matrix
    (Fin r) (Fin r) ℂ → ℂ} (hF : IsWeightAutomorphic Γ κ F) {g₁ : UnitarySympBlock (r - 1)} (hg :
    klingenLift r g₁ ∈ Γ) {Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ} (hZ₁ : IsUpperHalf Z₁) (hu
    : IsUnit (automorphyMat g₁ Z₁).det) (hlim : HasPhiLimit r F Z₁) : HasPhiLimit r F
    (sympAct g₁ Z₁) ∧ siegelPhi r F (sympAct g₁ Z₁) = ((automorphyMat g₁ Z₁).det) ^ κ * siegelPhi r
    F Z₁ := by
  rcases hlim with ⟨w, hw⟩
  have hev : (fun t : ℝ ↦ ((automorphyMat g₁ Z₁).det) ^ κ * F (cuspRay r Z₁ t)) =ᶠ[Filter.atTop] fun
      t : ℝ ↦ F (cuspRay r (sympAct g₁ Z₁) t) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht1
    rw [← sympAct_klingenLift_ray hr g₁ Z₁ t hu, hF.2 _ hg _ (isHermUpperHalf_cuspRay hr hZ₁
      (lt_of_lt_of_le zero_lt_one ht1)) (by rwa [det_automorphy_klingenLift hr]),
      det_automorphy_klingenLift hr]
  have htend := (hw.const_mul (((automorphyMat g₁ Z₁).det) ^ κ)).congr' hev
  exact ⟨⟨_, htend⟩, by rw [siegelPhi_eq_of_tendsto htend, siegelPhi_eq_of_tendsto hw]⟩
theorem siegelPhi_isAutomorphic {r κ : ℕ} (hr : 2 ≤ r) {Γ₁ : Set (UnitarySympBlock (r - 1))} {F :
  Matrix (Fin r) (Fin r) ℂ → ℂ} (hF : IsWeightAutomorphic (klingenLift r '' Γ₁) κ F) (hlim : ∀ Z₁ :
  Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ, IsUpperHalf Z₁ → HasPhiLimit r F Z₁) :
  IsWeightAutomorphic Γ₁ κ (siegelPhi r F) := ⟨hF.1, fun g₁ hg₁ Z₁ hZ₁ hu ↦ (siegelPhi_automorphy_pt
  hr hF ⟨g₁, hg₁, rfl⟩ hZ₁ hu (hlim Z₁ hZ₁)).2⟩
/-! ### 4. Graded Ring Homomorphism, Iterated Cusp Tower, and Kernel Characterization -/
@[scoped simp] theorem siegelPhi_zero (r : ℕ) (Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) :
  siegelPhi r (0 : Matrix (Fin r) (Fin r) ℂ → ℂ) Z₁ = 0 := siegelPhi_eq_of_tendsto
  tendsto_const_nhds
theorem siegelPhi_linear {r : ℕ} (α β : ℂ) {F G : Matrix (Fin r) (Fin r) ℂ → ℂ} {Z₁ : Matrix (Fin (r
    - 1)) (Fin (r - 1)) ℂ} (hF : HasPhiLimit r F Z₁) (hG : HasPhiLimit r G Z₁) :
    HasPhiLimit r (fun Z ↦ α * F Z + β * G Z) Z₁ ∧ siegelPhi r (fun Z ↦ α * F Z + β * G Z) Z₁
    = α * siegelPhi r F Z₁ + β * siegelPhi r G Z₁ := by
  rcases hF, hG with ⟨⟨wF, hwF⟩, ⟨wG, hwG⟩⟩
  exact ⟨⟨_, (hwF.const_mul α).add (hwG.const_mul β)⟩, by
    rw [siegelPhi_eq_of_tendsto ((hwF.const_mul α).add (hwG.const_mul β)), siegelPhi_eq_of_tendsto
      hwF, siegelPhi_eq_of_tendsto hwG]⟩
theorem siegelPhi_mul {r : ℕ} {F G : Matrix (Fin r) (Fin r) ℂ → ℂ} {Z₁ : Matrix (Fin (r - 1)) (Fin
    (r - 1)) ℂ} (hF : HasPhiLimit r F Z₁) (hG : HasPhiLimit r G Z₁) : HasPhiLimit
    r (fun Z ↦ F Z * G Z) Z₁ ∧ siegelPhi r (fun Z ↦ F Z * G Z) Z₁ = siegelPhi r F Z₁ * siegelPhi r G
    Z₁ := by
  rcases hF, hG with ⟨⟨wF, hwF⟩, ⟨wG, hwG⟩⟩
  exact ⟨⟨_, hwF.mul hwG⟩, by
    rw [siegelPhi_eq_of_tendsto (hwF.mul hwG), siegelPhi_eq_of_tendsto hwF, siegelPhi_eq_of_tendsto
      hwG]⟩
theorem isAutomorphic_mul_graded {n κ₁ κ₂ : ℕ} {Γ : Set (UnitarySympBlock n)} {F G : Matrix (Fin n)
    (Fin n) ℂ → ℂ} (hF : IsWeightAutomorphic Γ κ₁ F) (hG : IsWeightAutomorphic Γ κ₂ G) :
    IsWeightAutomorphic Γ (κ₁ + κ₂) (fun Z ↦ F Z * G Z) := by
  refine ⟨Nat.le_add_right_of_le hF.1, fun g hg Z hZ hu ↦ ?_⟩
  dsimp only
  rw [hF.2 g hg Z hZ hu, hG.2 g hg Z hZ hu, pow_add]
  ring
theorem siegelPhi_graded_ring {r κ₁ κ₂ : ℕ} (hr : 2 ≤ r) {Γ₁ : Set (UnitarySympBlock (r - 1))} {F G
  : Matrix (Fin r) (Fin r) ℂ → ℂ} (hF : IsWeightAutomorphic (klingenLift r '' Γ₁) κ₁ F) (hG :
  IsWeightAutomorphic (klingenLift r '' Γ₁) κ₂ G) (hlimF : ∀ Z₁, IsUpperHalf Z₁ →
  HasPhiLimit r F Z₁) (hlimG : ∀ Z₁, IsUpperHalf Z₁ → HasPhiLimit r G Z₁) :
  IsWeightAutomorphic Γ₁ (κ₁ + κ₂) (siegelPhi r (fun Z ↦ F Z * G Z)) ∧ ∀ Z₁, IsUpperHalf Z₁ →
  siegelPhi r (fun Z ↦ F Z * G Z) Z₁ = siegelPhi r F Z₁ * siegelPhi r G Z₁ :=
  ⟨siegelPhi_isAutomorphic hr (isAutomorphic_mul_graded hF hG) (fun Z₁ hZ₁ ↦ (siegelPhi_mul (hlimF
  Z₁ hZ₁) (hlimG Z₁ hZ₁)).1), fun Z₁ hZ₁ ↦ (siegelPhi_mul (hlimF Z₁ hZ₁) (hlimG Z₁ hZ₁)).2⟩
/-- Cauchy product of two finite Hermitian Fourier expansions on $M_r(\mathbb{C})$. -/
noncomputable def mulFourierSum {r m₁ m₂ : ℕ} (S₁ : HermFourierSum r m₁) (S₂ : HermFourierSum r m₂)
  : HermFourierSum r (m₁ * m₂) := ⟨S₁.weight + S₂.weight, fun p ↦ S₁.freq (finProdFinEquiv.symm p).1
  + S₂.freq (finProdFinEquiv.symm p).2, fun p ↦ S₁.coeff (finProdFinEquiv.symm p).1 * S₂.coeff
  (finProdFinEquiv.symm p).2⟩
theorem isSemiDef_mulFourierSum {r m₁ m₂ : ℕ} {S₁ : HermFourierSum r m₁} {S₂ : HermFourierSum r m₂}
  (h₁ : IsSemidefFourier S₁) (h₂ : IsSemidefFourier S₂) : IsSemidefFourier (mulFourierSum S₁ S₂) :=
  ⟨Nat.le_add_right_of_le h₁.1, fun p ↦ (h₁.2 (finProdFinEquiv.symm p).1).add (h₂.2
  (finProdFinEquiv.symm p).2)⟩
theorem eval_mulFourierSum {r m₁ m₂ : ℕ} (S₁ : HermFourierSum r m₁) (S₂ : HermFourierSum r m₂) (Z :
    Matrix (Fin r) (Fin r) ℂ) : evalFourierSum (mulFourierSum S₁ S₂) Z = evalFourierSum S₁ Z *
    evalFourierSum S₂ Z := by
  dsimp only [evalFourierSum, mulFourierSum]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Equiv.symm_apply_apply, fourierMonomial_add_left]
  ring
theorem siegelPhi_mulFourierSum {r m₁ m₂ : ℕ} (hr : 2 ≤ r) {S₁ : HermFourierSum r m₁} {S₂ :
    HermFourierSum r m₂} (h₁ : IsSemidefFourier S₁) (h₂ : IsSemidefFourier S₂) (Z₁ : Matrix (Fin (r
    - 1)) (Fin (r - 1)) ℂ) : siegelPhi r (evalFourierSum (mulFourierSum S₁ S₂)) Z₁ = evalFourierSum
    (phiFourierSum S₁) Z₁ * evalFourierSum (phiFourierSum S₂) Z₁ := by
  have hfun : evalFourierSum (mulFourierSum S₁ S₂) = fun Z ↦ evalFourierSum S₁ Z * evalFourierSum S₂
    Z := funext (eval_mulFourierSum S₁ S₂)
  rw [hfun, (siegelPhi_mul (hasLimit_evalFourierSum hr h₁ Z₁) (hasLimit_evalFourierSum hr h₂ Z₁)).2,
    siegelPhi_evalFourierSum hr h₁, siegelPhi_evalFourierSum hr h₂]
/-- Iterated $k$-step cusp lowering $\Phi^{(k)}$ on finite Hermitian Fourier expansions. -/
noncomputable def iterPhiFourier : ∀ (k : ℕ) {r m : ℕ},
    HermFourierSum r m → HermFourierSum (r - k) m
  | 0, _, _, S => S
  | k + 1, _, _, S => phiFourierSum (iterPhiFourier k S)
@[scoped simp] theorem iterPhiFourier_zero {r m : ℕ} (S : HermFourierSum r m) : iterPhiFourier 0 S =
  S := rfl
@[scoped simp] theorem iterPhiFourier_one {r m : ℕ} (S : HermFourierSum r m) : iterPhiFourier 1 S =
  phiFourierSum S := rfl
@[scoped simp] theorem iterPhiFourier_succ (k : ℕ) {r m : ℕ} (S : HermFourierSum r m) :
  iterPhiFourier (k + 1) S = phiFourierSum (iterPhiFourier k S) := rfl
theorem siegelPhi_comp_two_step {r m : ℕ} (hr : 3 ≤ r) {S : HermFourierSum r m} (hS :
    IsSemidefFourier S) (Z₂ : Matrix (Fin (r - 2)) (Fin (r - 2)) ℂ) : siegelPhi (r - 1) (siegelPhi r
    (evalFourierSum S)) Z₂ = evalFourierSum (iterPhiFourier 2 S) Z₂ := by
  rw [funext (siegelPhi_evalFourierSum (by omega) hS)]
  exact siegelPhi_evalFourierSum (by omega) (isSemiDef_phiFourierSum (by omega) hS) Z₂
/-- Genus-$0$ constant Fourier term $a(0) = \sum_{\beta_s = 0} a_s$. -/
noncomputable def constTermFourier {r m : ℕ} (S : HermFourierSum r m) : ℂ := ∑ s : Fin m, if S.freq
  s = 0 then S.coeff s else 0
private lemma iterPhiFourier_freq_entry :
    ∀ (k : ℕ) {r m : ℕ} (S : HermFourierSum r m) (s : Fin m) (a b : Fin (r - k)), (iterPhiFourier k
      S).freq s a b = S.freq s ⟨a.1, lt_of_lt_of_le a.isLt (Nat.sub_le r k)⟩ ⟨b.1, lt_of_lt_of_le
      b.isLt (Nat.sub_le r k)⟩
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, _, _, S, s, a, b => by
      simp only [iterPhiFourier_succ, phiFourierSum, cuspSubblock, of_apply]
      exact iterPhiFourier_freq_entry k S s _ _
private lemma iterPhiFourier_coeff_eq :
    ∀ (k : ℕ) {r m : ℕ} (_ : k ≤ r) {S : HermFourierSum r m} (_ : IsSemidefFourier S) (s : Fin m),
      (iterPhiFourier k S).coeff s = if ∀ i : Fin r, r - k ≤ i.1 → S.freq s i i = 0 then S.coeff s
      else 0
  | 0, r, _, _, S, _, s => by
      rw [ite_true fun i hi ↦ absurd hi (not_le_of_gt i.isLt)]
      rfl
  | k + 1, r, _, hk, S, hS, s => by
      have hrk : 1 ≤ r - k := by omega
      simp only [iterPhiFourier_succ, phiFourierSum]
      rw [iterPhiFourier_coeff_eq k (by omega) hS s]
      have hcor : cuspCorner ((iterPhiFourier k S).freq s) = 0 ↔ S.freq s ⟨r - (k + 1), by omega⟩ ⟨r
          - (k + 1), by omega⟩ = 0 := by
        simp only [cuspCorner, hrk, ↓reduceDIte]
        rw [iterPhiFourier_freq_entry k S s ⟨r - k - 1, Nat.sub_lt hrk Nat.one_pos⟩ ⟨r - k - 1,
          Nat.sub_lt hrk Nat.one_pos⟩, show (⟨r - k - 1, lt_of_lt_of_le (Nat.sub_lt hrk Nat.one_pos)
          (Nat.sub_le r k)⟩ : Fin r) = ⟨r - (k + 1), by omega⟩ from Fin.ext (Nat.sub_sub r k 1)]
        exact ⟨fun hre ↦ Complex.ext hre (isHermitian_diag_im_zero (hS.2 s).isHermitian ⟨r - (k +
          1), by omega⟩), fun hz ↦ by rw [hz, Complex.zero_re]⟩
      by_cases hc0 : cuspCorner ((iterPhiFourier k S).freq s) = 0
      · rw [ite_true hc0]
        by_cases hprev : ∀ i : Fin r, r - k ≤ i.1 → S.freq s i i = 0
        · rw [ite_true hprev, ite_true fun i hi ↦ by
            by_cases hik : r - k ≤ i.1
            · exact hprev i hik
            · have hieq : i = ⟨r - (k + 1), by omega⟩ := Fin.ext (show i.1 = r - (k + 1) by omega)
              rw [hieq]
              exact hcor.mp hc0]
        · rw [ite_false hprev, ite_false fun hall ↦ hprev fun i hi ↦ hall i (by omega)]
      · rw [ite_false hc0, ite_false fun hall ↦ (mt hcor.mpr hc0) (hall ⟨r - (k + 1), by omega⟩
          (le_refl _))]
theorem iterPhiFourier_top_eq_const {r m : ℕ} {S : HermFourierSum r m} (hS : IsSemidefFourier S) (Z₀
    : Matrix (Fin (r - r)) (Fin (r - r)) ℂ) : evalFourierSum (iterPhiFourier r S) Z₀ =
    constTermFourier S := by
  unfold evalFourierSum constTermFourier
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have htr0 : (((iterPhiFourier r S).freq s) * Z₀).trace = 0 := by
    rw [trace]
    exact Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by simp)
  rw [show fourierMonomial ((iterPhiFourier r S).freq s) Z₀ = 1 by
    rw [fourierMonomial, htr0, mul_zero, Complex.exp_zero], mul_one,
    iterPhiFourier_coeff_eq r (le_refl r) hS s]
  have hcond : (∀ i : Fin r, r - r ≤ i.1 → S.freq s i i = 0) ↔ S.freq s = 0 :=
    ⟨fun hdiag ↦ (hS.2 s).trace_eq_zero_iff.mp (by
      rw [trace]
      exact Finset.sum_eq_zero fun i _ ↦ hdiag i (by omega)),
     fun h0 i _ ↦ by simp [h0]⟩
  by_cases hs : S.freq s = 0
  · rw [ite_true (hcond.mpr hs), ite_true hs]
  · rw [ite_false (mt hcond.mp hs), ite_false hs]
private lemma trace_herm_mul_im_zero {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : ((A * B).trace).im = 0 := by
  have him := congrArg Complex.im (show star (A * B).trace = (A * B).trace by
    rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm])
  rw [Complex.star_def, Complex.conj_im] at him
  linarith
private lemma exists_rank_one_posSemidef_sep {n : ℕ} {Δ : Matrix (Fin n) (Fin n) ℂ} (hΔ :
    Δ.IsHermitian) (hne : Δ ≠ 0) : ∃ Q : Matrix (Fin n) (Fin n) ℂ, Q.PosSemidef ∧ ((Δ * Q).trace).re
    ≠ 0 := by
  have hpol : Δ * ((1 + Δ)ᴴ * (1 + Δ)) - Δ * ((1 - Δ)ᴴ * (1 - Δ)) = Δᴴ * Δ + Δᴴ * Δ + Δᴴ * Δ + Δᴴ *
      Δ := by
    rw [conjTranspose_add, conjTranspose_sub, conjTranspose_one, hΔ.eq]
    noncomm_ring
  rcases Classical.byContradiction (fun h : ¬ ∃ i j : Fin n, Δ j i ≠ 0 ↦
    hne (Matrix.ext fun j i ↦ Decidable.byContradiction fun hij ↦ h ⟨i, j, hij⟩)) with ⟨i₀, j₀, hij⟩
  have htr_pos : 0 < ((Δᴴ * Δ).trace).re := by
    rw [show ((Δᴴ * Δ).trace).re = ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (Δ j i) by
      simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]]
    exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) ⟨i₀,
      Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _) ⟨j₀, Finset.mem_univ _,
      Complex.normSq_pos.mpr hij⟩⟩
  by_cases hp : ((Δ * ((1 + Δ)ᴴ * (1 + Δ))).trace).re ≠ 0
  · exact ⟨(1 + Δ)ᴴ * (1 + Δ), Matrix.posSemidef_conjTranspose_mul_self _, hp⟩
  · push Not at hp
    refine ⟨(1 - Δ)ᴴ * (1 - Δ), Matrix.posSemidef_conjTranspose_mul_self _, fun hm ↦ ?_⟩
    have hdiff := congrArg (fun M ↦ M.trace.re) hpol
    simp only [trace_sub, trace_add, Complex.sub_re, Complex.add_re, hp, hm, sub_self] at hdiff
    linarith
private lemma exists_nat_avoiding_linear {m : ℕ} (s : Finset (Fin m × Fin m)) (α β : Fin m × Fin m →
    ℝ) (hβ : ∀ i ∈ s, α i ≠ 0 ∨ β i ≠ 0) : ∃ k : ℕ, 1 ≤ k ∧ ∀ i ∈ s, α i + (k : ℝ) * β i ≠ 0 := by
  let U : Finset ℕ := Finset.Icc 1 (s.card + 1)
  let rootOf : Fin m × Fin m → ℕ := fun i ↦ if h : ∃ k : ℕ, k ∈ U ∧ α i + (k : ℝ) * β i = 0 then
    Classical.choose h else 0
  have hlt : (s.image rootOf ∩ U).card < U.card :=
    lt_of_le_of_lt (le_trans (Finset.card_le_card Finset.inter_subset_left) Finset.card_image_le)
      (by simp [U])
  rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨k, hkU, hknot⟩
  refine ⟨k, (Finset.mem_Icc.mp hkU).1, fun i his hzero ↦ hknot (Finset.mem_inter.mpr
    ⟨Finset.mem_image.mpr ⟨i, his, ?_⟩, hkU⟩)⟩
  have hex : ∃ n0 : ℕ, n0 ∈ U ∧ α i + (n0 : ℝ) * β i = 0 := ⟨k, hkU, hzero⟩
  let m0 : ℕ := Classical.choose hex
  have hspec : m0 ∈ U ∧ α i + (m0 : ℝ) * β i = 0 := Classical.choose_spec hex
  have hm_eq : m0 = k := by
    rcases mul_eq_zero.mp (show ((m0 : ℝ) - (k : ℝ)) * β i = 0 by linarith [hspec.2]) with hmk | hb0
    · exact Nat.cast_injective (sub_eq_zero.mp hmk)
    · rw [hb0, mul_zero, add_zero] at hzero
      exact (hβ i his).elim (fun ha ↦ absurd hzero ha) (fun hb ↦ absurd hb0 hb)
  simp [rootOf, hex, show Classical.choose hex = k from hm_eq]
private lemma exists_posDef_separating {n m : ℕ} (I : Finset (Fin m)) (M : Fin m → Matrix (Fin n)
    (Fin n) ℂ) (hH : ∀ s ∈ I, (M s).IsHermitian) (hinj : Set.InjOn M I) : ∃ P : Matrix (Fin n) (Fin
    n) ℂ, P.PosDef ∧ Set.InjOn (fun s ↦ ((M s * P).trace).re) I := by
  let pairs : Finset (Fin m × Fin m) := (I ×ˢ I).filter fun ab ↦ ab.1 ≠ ab.2
  suffices hstep : ∀ S : Finset (Fin m × Fin m), S ⊆ pairs → ∃ P : Matrix (Fin n) (Fin n) ℂ,
    P.PosDef ∧
        ∀ ab ∈ S, (((M ab.1 - M ab.2) * P).trace).re ≠ 0 by
    rcases hstep pairs (Finset.Subset.refl _) with ⟨P, hP, hsep⟩
    refine ⟨P, hP, fun a ha b hb heq ↦ ?_⟩
    by_contra hab
    apply hsep (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩)
    rw [sub_mul, trace_sub, Complex.sub_re]
    exact sub_eq_zero.mpr heq
  intro S
  refine Finset.induction_on S (fun _ ↦ ⟨1, Matrix.PosDef.one, fun _ hm ↦ absurd hm
    (Finset.notMem_empty _)⟩) fun pq T _ ih hsub ↦ ?_
  rcases ih (Finset.Subset.trans (Finset.subset_insert pq T) hsub) with ⟨P, hP, hTP⟩
  have hpq_mem := hsub (Finset.mem_insert_self pq T)
  rw [Finset.mem_filter, Finset.mem_product] at hpq_mem
  rcases exists_rank_one_posSemidef_sep ((hH pq.1 hpq_mem.1.1).sub (hH pq.2 hpq_mem.1.2))
    (sub_ne_zero.mpr fun hm ↦ hpq_mem.2 (hinj hpq_mem.1.1 hpq_mem.1.2 hm)) with ⟨Q, hQ, hΔQ⟩
  rcases exists_nat_avoiding_linear (insert pq T) (fun ab ↦ (((M ab.1 - M ab.2) * P).trace).re) (fun
    ab ↦ (((M ab.1 - M ab.2) * Q).trace).re) (fun ab hab ↦ (Finset.mem_insert.mp hab).elim (fun h ↦
    Or.inr (h ▸ hΔQ)) (fun h ↦ Or.inl (hTP ab h))) with ⟨k, _, hksep⟩
  refine ⟨P + (k : ℂ) • Q, ?_, fun ab hab ↦ ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hQ
    refine hP.add_posSemidef (Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by rw [IsHermitian,
      conjTranspose_smul, star_natCast, hQ.1.eq], fun x ↦ ?_⟩)
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (Nat.cast_nonneg k) (hQ.2 x)
  · rw [mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul, Complex.add_re, show (k : ℂ) =
      ((k : ℝ) : ℂ) by simp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    exact hksep ab hab
private lemma exp_sum_zero_imp_coeff_zero :
    ∀ (k : ℕ) {m : ℕ} (I : Finset (Fin m)) (_ : I.card = k) (lam : Fin m → ℝ) (c : Fin m → ℂ),
      Set.InjOn lam I → (∀ u : ℝ, 0 < u → ∑ s ∈ I, c s * Complex.exp (-((2 * Real.pi * lam s * u :
      ℝ) : ℂ)) = 0) → ∀ s ∈ I, c s = 0
  | 0, _, I, hk, _, _, _, _, s, hs => by
      rw [Finset.card_eq_zero.mp hk] at hs
      exact absurd hs (Finset.notMem_empty s)
  | k + 1, _, I, hk, lam, c, hinj, hsum, s, hs => by
      rcases Finset.exists_min_image I lam (Finset.card_pos.mp (by omega)) with ⟨s₀, hs₀, hmin⟩
      have hcs₀ : c s₀ = 0 := by
        have htail_zero : Filter.Tendsto (fun u : ℝ ↦ ∑ j ∈ I.erase s₀,
            c j * Complex.exp (-((2 * Real.pi * (lam j - lam s₀) * u : ℝ) : ℂ)))
            Filter.atTop (nhds 0) := by
          simpa using tendsto_sum_finset (I.erase s₀) (f := fun j u ↦ c j * Complex.exp (-((2 *
            Real.pi * (lam j - lam s₀) * u : ℝ) : ℂ))) (g := fun _ ↦ (0 : ℂ)) fun j hj ↦ by
              have hlt : lam s₀ < lam j := lt_of_le_of_ne (hmin j (Finset.mem_of_mem_erase hj))
                fun heq ↦ (Finset.ne_of_mem_erase hj) (hinj (Finset.mem_of_mem_erase hj) hs₀
                heq.symm)
              rw [← mul_zero (c j)]
              refine Filter.Tendsto.const_mul (c j) (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
              have hnorm : (fun u : ℝ ↦ ‖Complex.exp (-((2 * Real.pi * (lam j - lam s₀) * u : ℝ) :
                  ℂ))‖) = fun u : ℝ ↦ Real.exp (-(2 * Real.pi * (lam j - lam s₀) * u)) :=
                funext fun u ↦ by rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
              rw [hnorm]
              exact tendsto_exp_cusp_decay (sub_pos.mpr hlt)
        have htend := (tendsto_const_nhds (x := c s₀)).add htail_zero
        have hev : (fun u : ℝ ↦ c s₀ + ∑ j ∈ I.erase s₀, c j * Complex.exp (-((2 * Real.pi * (lam j
            - lam s₀) * u : ℝ) : ℂ))) =ᶠ[Filter.atTop] fun _ : ℝ ↦ (0 : ℂ) := by
          filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu1
          have hmul := congrArg (fun z ↦ Complex.exp (((2 * Real.pi * lam s₀ * u : ℝ) : ℂ)) * z)
            (hsum u (lt_of_lt_of_le zero_lt_one hu1))
          simp only [mul_zero, Finset.mul_sum] at hmul
          have hhead : Complex.exp (((2 * Real.pi * lam s₀ * u : ℝ) : ℂ)) *
              (c s₀ * Complex.exp (-((2 * Real.pi * lam s₀ * u : ℝ) : ℂ))) = c s₀ := by
            rw [mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
          rw [← Finset.add_sum_erase I _ hs₀, hhead] at hmul
          rw [← hmul]
          refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [← mul_left_comm, ← Complex.exp_add]
          congr 2
          push_cast
          ring
        simpa using tendsto_nhds_unique (htend.congr' hev) tendsto_const_nhds
      by_cases hss₀ : s = s₀
      · rwa [hss₀]
      · refine exp_sum_zero_imp_coeff_zero k (I.erase s₀) (by simp [Finset.card_erase_of_mem hs₀,
          hk]) lam c (hinj.mono (Finset.erase_subset s₀ I)) (fun u hu ↦ ?_) s (Finset.mem_erase.mpr
          ⟨hss₀, hs⟩)
        have htot := hsum u hu
        rwa [← Finset.add_sum_erase I _ hs₀, hcs₀, zero_mul, zero_add] at htot
theorem siegelPhi_eq_zero_iff_coeff {r m : ℕ} (hr : 2 ≤ r) {S : HermFourierSum r m} (hS :
    IsSemidefFourier S) (hinj : Function.Injective S.freq) : (∀ Z₁ : Matrix (Fin (r - 1)) (Fin (r -
    1)) ℂ, IsUpperHalf Z₁ → siegelPhi r (evalFourierSum S) Z₁ = 0) ↔ ∀ s : Fin m, cuspCorner
    (S.freq s) = 0 → S.coeff s = 0 := by
  refine ⟨fun hzero ↦ ?_, fun hcoeff Z₁ _ ↦ ?_⟩
  · let B : Finset (Fin m) := Finset.univ.filter fun s ↦ cuspCorner (S.freq s) = 0
    have hinjB : Set.InjOn (fun s : Fin m ↦ cuspSubblock (S.freq s)) B := fun s₁ hs₁ s₂ hs₂ hsub ↦
      hinj (by
        rw [eq_borderDiag_of_corner hr (hS.2 s₁) (Finset.mem_filter.mp hs₁).2,
          eq_borderDiag_of_corner hr (hS.2 s₂) (Finset.mem_filter.mp hs₂).2]
        exact congrArg (fun A ↦ borderDiag r A 0) hsub)
    have hHB : ∀ s ∈ B, (cuspSubblock (S.freq s)).IsHermitian := fun s _ ↦ (posSemidef_cuspSubblock
      (by omega) (hS.2 s)).isHermitian
    rcases exists_posDef_separating B (fun s ↦ cuspSubblock (S.freq s)) hHB hinjB with
      ⟨P, hP, hinj_lam⟩
    have hIP : IsUpperHalf (Complex.I • P) := by
      rw [IsUpperHalf, hermImag, conjTranspose_smul, hP.isHermitian.eq, Complex.star_def,
        Complex.conj_I, neg_smul, sub_neg_eq_add, ← two_smul ℂ, smul_smul, smul_smul,
        show (2 * Complex.I)⁻¹ * 2 * Complex.I = (1 : ℂ) by field_simp [Complex.I_ne_zero],
        one_smul]
      exact hP
    refine fun s hs0 ↦ exp_sum_zero_imp_coeff_zero B.card B rfl _ S.coeff hinj_lam (fun u hu ↦ ?_) s
      (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs0⟩)
    let Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ := (u : ℂ) • (Complex.I • P)
    have heval := hzero Z₁ (isHermUpperHalf_real_smul hu hIP)
    rw [siegelPhi_evalFourierSum hr hS Z₁] at heval
    dsimp only [evalFourierSum, phiFourierSum] at heval
    have htail : (∑ s ∈ Finset.univ.filter (fun s : Fin m ↦ ¬ cuspCorner (S.freq s) = 0),
        (if cuspCorner (S.freq s) = 0 then S.coeff s else 0) *
          fourierMonomial (cuspSubblock (S.freq s)) Z₁) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by rw [ite_false (Finset.mem_filter.mp hs).2, zero_mul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin m ↦ cuspCorner (S.freq s) =
      0), htail, add_zero] at heval
    rw [← heval]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [ite_true (Finset.mem_filter.mp hs).2, fourierMonomial]
    congr 2
    simp only [Z₁, Matrix.mul_smul, trace_smul, smul_eq_mul]
    rw [show (cuspSubblock (S.freq s) * P).trace = (((cuspSubblock (S.freq s) * P).trace).re : ℂ)
      from Complex.ext rfl (by rw [trace_herm_mul_im_zero (hHB s hs) hP.isHermitian,
        Complex.ofReal_im]), Complex.ofReal_re]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · rw [siegelPhi_evalFourierSum hr hS Z₁]
    dsimp only [evalFourierSum, phiFourierSum]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hb : cuspCorner (S.freq s) = 0
    · rw [ite_true hb, hcoeff s hb, zero_mul]
    · rw [ite_false hb, zero_mul]
/-! ### 5. Multi-Genus Arithmetic Realizations and Sharpness Counterexamples -/
/-- Explicit $2 \times 2$ Hermitian matrix with diagonal $(a, d)$ and off-diagonal $z$. -/
def hermTwoMat (a d : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i.1 = 0 then
  if j.1 = 0 then (a : ℂ) else z else if j.1 = 0 then star z else (d : ℂ)
theorem isHermitian_hermTwoMat (a d : ℝ) (z : ℂ) : (hermTwoMat a d z).IsHermitian :=
  Matrix.ext fun _ _ ↦ by
    simp only [conjTranspose_apply, hermTwoMat, of_apply]
    split_ifs
    all_goals simp
theorem posSemidef_hermTwoMat {a d : ℝ} {z : ℂ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hdet : Complex.normSq z ≤
    a * d) : (hermTwoMat a d z).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_hermTwoMat a d z, fun x ↦ ?_⟩
  rw [show star x ⬝ᵥ (hermTwoMat a d z *ᵥ x) = ((a * Complex.normSq (x 0) + 2 * (star (x 0) * (z * x
    1)).re +
      d * Complex.normSq (x 1) : ℝ) : ℂ) by
      rw [dotProduct, Fin.sum_univ_two,
        show (hermTwoMat a d z *ᵥ x) 0 = (a : ℂ) * x 0 + z * x 1 by
          simp [mulVec, dotProduct, Fin.sum_univ_two, hermTwoMat],
        show (hermTwoMat a d z *ᵥ x) 1 = star z * x 0 + (d : ℂ) * x 1 by
          simp [mulVec, dotProduct, Fin.sum_univ_two, hermTwoMat]]
      apply Complex.ext
      · simp [Complex.normSq_apply]
        ring
      · simp
        ring]
  refine Complex.real_le_real.mpr ?_
  have hcs : |(star (x 0) * (z * x 1)).re| ≤ Real.sqrt (a * Complex.normSq (x 0)) * Real.sqrt (d *
      Complex.normSq (x 1)) := by
    rw [← Real.sqrt_mul (mul_nonneg ha (Complex.normSq_nonneg _))]
    refine le_trans (Complex.abs_re_le_norm _) (Real.le_sqrt_of_sq_le ?_)
    rw [norm_mul, norm_mul, norm_star, mul_pow, mul_pow, Complex.sq_norm, Complex.sq_norm,
      Complex.sq_norm]
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdet (Complex.normSq_nonneg (x
      1))) (Complex.normSq_nonneg (x 0))]
  nlinarith [sq_nonneg (Real.sqrt (a * Complex.normSq (x 0)) - Real.sqrt (d * Complex.normSq (x
    1))), Real.sq_sqrt (mul_nonneg ha (Complex.normSq_nonneg (x 0))), Real.sq_sqrt (mul_nonneg hd
    (Complex.normSq_nonneg (x 1))), neg_le_of_abs_le hcs]
private lemma posSemidef_borderDiag_zero {r : ℕ} (hr : 1 ≤ r) {A : Matrix (Fin (r - 1)) (Fin (r -
    1)) ℂ} (hA : A.PosSemidef) : (borderDiag r A 0).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨by rw [IsHermitian, borderDiag_conjTranspose, star_zero, hA.1.eq], fun x ↦ ?_⟩
  rw [dotProduct_borderDiag_mulVec hr, zero_mul, mul_zero, add_zero]
  exact hA.2 _
/-- Positive semi-definite Hermitian Gram matrix $A^H A \in M_n(\mathbb{C})$. -/
def gramMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := Aᴴ * A
theorem posSemidef_gramMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : (gramMatrix A).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self A
private lemma cuspCorner_gramMatrix_pos {r : ℕ} (hr : 1 ≤ r) (A : Matrix (Fin r) (Fin r) ℂ) (hne : A
    ⟨0, by omega⟩ ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ ≠ 0) : 0 < cuspCorner (gramMatrix A) := by
  let last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hcor : cuspCorner (gramMatrix A) = ∑ k : Fin r, Complex.normSq (A k last) := by
    simp only [cuspCorner, hr, ↓reduceDIte, gramMatrix, Matrix.mul_apply, conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [hcor]
  exact Finset.sum_pos' (fun k _ ↦ Complex.normSq_nonneg _) ⟨⟨0, by omega⟩, Finset.mem_univ _,
    Complex.normSq_pos.mpr hne⟩
/-- Triple Hermitian-shear constructor $(I + S T,\ (I + S T) R + S,\ T,\ T R + I)$ in $U(n, n)$. -/
def tripleShearBlock {n : ℕ} (S T R : Matrix (Fin n) (Fin n) ℂ) : UnitarySympBlock n := ⟨1 + S * T,
  (1 + S * T) * R + S, T, T * R + 1⟩
theorem isUnitary_tripleShearBlock {n : ℕ} {S T R : Matrix (Fin n) (Fin n) ℂ} (hS : S.IsHermitian)
    (hT : T.IsHermitian) (hR : R.IsHermitian) : IsUnitarySymp (tripleShearBlock S T R) := by
  dsimp only [IsUnitarySymp, IsHermitian, tripleShearBlock]
  simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_one, hS.eq, hT.eq, hR.eq]
  exact ⟨by noncomm_ring, by noncomm_ring, by noncomm_ring⟩
/-- Gaussian imaginary quadratic lattice $E = \mathbb{Q}(i)$ ($d = 1$, $D = 4$). -/
def gaussianQuadLat : ImagQuadLattice := ⟨1, 4, 0⟩
/-- Eisenstein imaginary quadratic lattice $E = \mathbb{Q}(\sqrt{-3})$ ($d = 3$, $D = 3$). -/
def eisensteinQuadLat : ImagQuadLattice := ⟨3, 3, 1⟩
/-- Heegner imaginary quadratic lattice $E = \mathbb{Q}(\sqrt{-7})$ ($d = 7$, $D = 7$). -/
def heegnerQuadLat : ImagQuadLattice := ⟨7, 7, 1⟩
theorem gaussianQuadLat_fund : IsFundQuad gaussianQuadLat ∧ ringIntGen gaussianQuadLat =
    Complex.I := ⟨⟨by decide, squarefree_one, by decide, by decide, by decide⟩, by
  rw [ringIntGen]
  simp only [gaussianQuadLat, Nat.cast_zero, Complex.ofReal_zero, zero_add, Nat.cast_ofNat,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  ring⟩
theorem eisensteinQuadLat_fund : IsFundQuad eisensteinQuadLat ∧ dualLatEntry eisensteinQuadLat 1
    1 = (1 : ℂ) / 2 + Complex.I * (((1 / (2 * Real.sqrt 3)) : ℝ) : ℂ) :=
  ⟨⟨by decide, (Nat.prime_iff.mp (by decide : Nat.Prime 3)).squarefree, by decide, by decide,
    by decide⟩, by
    simp only [dualLatEntry, eisensteinQuadLat, Int.cast_one, Nat.cast_one, Nat.cast_ofNat]
    congr 2
    norm_num⟩
theorem heegnerQuadLat_fund : IsFundQuad heegnerQuadLat ∧ dualLatEntry heegnerQuadLat 2 3 = 1 +
    Complex.I * (((2 / Real.sqrt 7) : ℝ) : ℂ) :=
  ⟨⟨by decide, (Nat.prime_iff.mp (by decide : Nat.Prime 7)).squarefree, by decide, by decide,
    by decide⟩, by
    simp only [dualLatEntry, heegnerQuadLat, Int.cast_ofNat, Nat.cast_one, Nat.cast_ofNat,
      show (2 * (3 : ℝ) - 1 * (2 : ℝ)) / (2 * Real.sqrt 7) = 2 / Real.sqrt 7 by
        field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7))]
        ring]
    ring⟩
/-- Closed non-parabolic Gaussian unitary block in $U(2, 2)$ with off-diagonal complex entries. -/
def gaussianSympTwo : UnitarySympBlock 2 := tripleShearBlock (hermTwoMat 1 2 (1 + Complex.I))
  (hermTwoMat 2 3 (1 - Complex.I)) (hermTwoMat 1 2 (2 * Complex.I))
/-- Closed Eisenstein unitary block in $U(2, 2)$ with $\mathbb{Q}(\sqrt{-3})$ entries. -/
noncomputable def eisensteinSympTwo : UnitarySympBlock 2 := tripleShearBlock (hermTwoMat 3 1 (2 +
  ringIntGen eisensteinQuadLat)) (hermTwoMat 1 4 (1 + ringIntGen eisensteinQuadLat)) (hermTwoMat 2 3
  (-ringIntGen eisensteinQuadLat))
/-- Closed Heegner unitary block in $U(3, 3)$ with $\mathbb{Q}(\sqrt{-7})$ off-diagonal entries. -/
noncomputable def heegnerSympThree : UnitarySympBlock 3 := tripleShearBlock (gramMatrix (Matrix.of
  fun i j : Fin 3 ↦ if i ≤ j then ((i.1 + 1 : ℂ) + (j.1 : ℂ) * ringIntGen heegnerQuadLat) else 0))
  (gramMatrix (Matrix.of fun i j : Fin 3 ↦ if i ≤ j then ((j.1 + 2 : ℂ) - (i.1 : ℂ) * ringIntGen
  heegnerQuadLat) else 0)) (gramMatrix (Matrix.of fun i j : Fin 3 ↦ if i ≤ j then ((i.1 + j.1 + 1 :
  ℂ) + Complex.I) else 0))
theorem gaussianSympTwo_klingen : IsUnitarySymp gaussianSympTwo ∧
    IsUnitarySymp (klingenLift 3 gaussianSympTwo) :=
  let hg := isUnitary_tripleShearBlock (isHermitian_hermTwoMat _ _ _)
    (isHermitian_hermTwoMat _ _ _) (isHermitian_hermTwoMat _ _ _)
  ⟨hg, isUnitarySymp_klingenLift (by decide) hg⟩
theorem eisensteinSympTwo_klingen : IsUnitarySymp eisensteinSympTwo ∧
    IsUnitarySymp (klingenLift 3 eisensteinSympTwo) :=
  let hg := isUnitary_tripleShearBlock (isHermitian_hermTwoMat _ _ _)
    (isHermitian_hermTwoMat _ _ _) (isHermitian_hermTwoMat _ _ _)
  ⟨hg, isUnitarySymp_klingenLift (by decide) hg⟩
theorem heegnerSympThree_klingen : IsUnitarySymp heegnerSympThree ∧
    IsUnitarySymp (klingenLift 4 heegnerSympThree) :=
  let hg := isUnitary_tripleShearBlock (posSemidef_gramMatrix _).isHermitian
    (posSemidef_gramMatrix _).isHermitian (posSemidef_gramMatrix _).isHermitian
  ⟨hg, isUnitarySymp_klingenLift (by decide) hg⟩
/-- Closed genus-$2$, weight-$2$ Gaussian Hermitian Fourier sum over $\mathbb{Q}(i)$ ($D = 4$). -/
noncomputable def gaussianFourierTwo : HermFourierSum 2 3 := ⟨2, ![hermTwoMat 2 0 0,
  hermTwoMat 2 1 (dualLatEntry gaussianQuadLat 1 1),
  hermTwoMat 3 2 (dualLatEntry gaussianQuadLat 2 (-2))],
  ![2 + Complex.I, 3 - 2 * Complex.I, -1 + 4 * Complex.I]⟩
/-- Closed genus-$3$, weight-$4$ Eisenstein Hermitian Fourier sum over $\mathbb{Q}(\sqrt{-3})$. -/
noncomputable def eisensteinFourierThree : HermFourierSum 3 3 := ⟨4,
  ![borderDiag 3 (hermTwoMat 2 2 (dualLatEntry eisensteinQuadLat 1 1)) 0,
    borderDiag 3 (hermTwoMat 3 1 (dualLatEntry eisensteinQuadLat 0 1)) 0,
    gramMatrix (Matrix.of fun i j : Fin 3 ↦ if i ≤ j then
      ((i.1 + 1 : ℂ) + (j.1 : ℂ) * ringIntGen eisensteinQuadLat) else 0)],
  ![5 - Complex.I, 1 + 2 * Complex.I, -4 + 3 * Complex.I]⟩
/-- Closed genus-$4$, weight-$6$ Heegner cuspidal Fourier sum over $\mathbb{Q}(\sqrt{-7})$. -/
noncomputable def heegnerFourierFour : HermFourierSum 4 3 := ⟨6,
  ![gramMatrix (Matrix.of fun i j : Fin 4 ↦ if i ≤ j then
      ((i.1 + 1 : ℂ) + (j.1 : ℂ) * ringIntGen heegnerQuadLat) else 0),
    gramMatrix (Matrix.of fun i j : Fin 4 ↦ if i ≤ j then
      ((j.1 + 2 : ℂ) - (i.1 : ℂ) * ringIntGen heegnerQuadLat) else 0),
    gramMatrix (Matrix.of fun i j : Fin 4 ↦ if i ≤ j then
      ((i.1 + j.1 + 2 : ℂ) + Complex.I) else 0)],
  ![1 - 3 * Complex.I, 4 + Complex.I, -2 - 5 * Complex.I]⟩
theorem phi_gaussianFourierTwo : IsSemidefFourier gaussianFourierTwo ∧ siegelPhi 2 (evalFourierSum
    gaussianFourierTwo) (Complex.I • 1) = (2 + Complex.I) * Complex.exp (-((4 * Real.pi : ℝ) : ℂ))
    := by
  have hdl : ∀ u v : ℤ, dualLatEntry gaussianQuadLat u v =
      (u : ℂ) / 2 + Complex.I * ((v : ℂ) / 2) := fun u v ↦ by
    rw [dualLatEntry]
    simp only [gaussianQuadLat, Nat.cast_zero, Nat.cast_ofNat, zero_mul, sub_zero]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    push_cast
    ring
  have hsd : IsSemidefFourier gaussianFourierTwo := by
    refine ⟨by decide, fun s ↦ ?_⟩
    fin_cases s
    · exact posSemidef_hermTwoMat (by norm_num) (by norm_num) (by simp)
    · exact posSemidef_hermTwoMat (by norm_num) (by norm_num) (by norm_num [hdl,
        Complex.normSq_apply])
    · exact posSemidef_hermTwoMat (by norm_num) (by norm_num) (by norm_num [hdl,
        Complex.normSq_apply])
  refine ⟨hsd, ?_⟩
  rw [siegelPhi_evalFourierSum (by decide) hsd]
  unfold evalFourierSum phiFourierSum
  simp only [Fin.sum_univ_three]
  rw [ite_true (by simp [gaussianFourierTwo, cuspCorner, hermTwoMat]),
    ite_false (by simp [gaussianFourierTwo, cuspCorner, hermTwoMat]),
    ite_false (by simp [gaussianFourierTwo, cuspCorner, hermTwoMat]),
    zero_mul, zero_mul, add_zero, add_zero]
  simp only [gaussianFourierTwo, Matrix.cons_val_zero]
  congr 1
  rw [fourierMonomial, show (cuspSubblock (hermTwoMat 2 0 0) *
      (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ))).trace = 2 * Complex.I by
    rw [trace, Fin.sum_univ_one, diag_apply, Matrix.mul_apply, Fin.sum_univ_one]
    simp [cuspSubblock, hermTwoMat]]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring
theorem phi_eisensteinFourierThree : IsSemidefFourier eisensteinFourierThree ∧ (phiFourierSum
    eisensteinFourierThree).coeff 0 = 5 - Complex.I ∧ (phiFourierSum eisensteinFourierThree).coeff 2
    = 0 ∧ evalFourierSum (iterPhiFourier 2 eisensteinFourierThree) (Complex.I • 1) = 0 := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdl_le : ∀ (u : ℤ) (a d : ℝ), (u : ℝ) ^ 2 + (2 - (u : ℝ)) ^ 2 / 3 ≤ 4 * (a * d) →
      Complex.normSq (dualLatEntry eisensteinQuadLat u 1) ≤ a * d := fun u a d hc ↦ by
    rw [dualLatEntry, Complex.normSq_apply]
    simp only [eisensteinQuadLat, Nat.cast_one, Nat.cast_ofNat, Int.cast_one, Complex.add_re,
      Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.intCast_re,
      Complex.intCast_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    field_simp [ne_of_gt hs3]
    nlinarith [hsq3, hc]
  have hsd : IsSemidefFourier eisensteinFourierThree := by
    refine ⟨by decide, fun s ↦ ?_⟩
    fin_cases s
    · exact posSemidef_borderDiag_zero (by decide) (posSemidef_hermTwoMat (by norm_num)
        (by norm_num) (hdl_le 1 2 2 (by norm_num)))
    · exact posSemidef_borderDiag_zero (by decide) (posSemidef_hermTwoMat (by norm_num)
        (by norm_num) (hdl_le 0 3 1 (by norm_num)))
    · exact posSemidef_gramMatrix _
  have hc2 : cuspCorner (eisensteinFourierThree.freq 2) ≠ 0 :=
    ne_of_gt (cuspCorner_gramMatrix_pos (by decide) _ fun hz ↦ by
      have him := congrArg Complex.im hz
      norm_num [ringIntGen, eisensteinQuadLat, Complex.div_ofNat_im] at him)
  refine ⟨hsd, ?_, ?_, ?_⟩
  · change (if cuspCorner (eisensteinFourierThree.freq 0) = 0 then eisensteinFourierThree.coeff 0
      else 0) = 5 - Complex.I
    rw [ite_true (by simp [eisensteinFourierThree, cuspCorner_borderDiag])]
    rfl
  · change (if cuspCorner (eisensteinFourierThree.freq 2) = 0 then eisensteinFourierThree.coeff 2
      else 0) = 0
    rw [ite_false hc2]
  · dsimp only [iterPhiFourier, evalFourierSum, phiFourierSum]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    fin_cases s
    · simp [eisensteinFourierThree, cuspCorner, hermTwoMat]
    · simp [eisensteinFourierThree, cuspCorner, hermTwoMat]
    · simp [hc2]
theorem phi_heegnerFourierFour : IsSemidefFourier heegnerFourierFour ∧ heegnerFourierFour.coeff 0 ≠
    0 ∧ ∀ Z₁ : Matrix (Fin 3) (Fin 3) ℂ, siegelPhi 4 (evalFourierSum heegnerFourierFour) Z₁ = 0 :=
    by
  have hsd : IsSemidefFourier heegnerFourierFour := ⟨by decide, fun s ↦ by
    fin_cases s
    all_goals exact posSemidef_gramMatrix _⟩
  refine ⟨hsd, fun h0 ↦ by simpa [heegnerFourierFour] using congrArg Complex.re h0, fun Z₁ ↦ ?_⟩
  rw [siegelPhi_evalFourierSum (by decide) hsd]
  dsimp only [evalFourierSum, phiFourierSum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hpos_corner : 0 < cuspCorner (heegnerFourierFour.freq s) := by
    fin_cases s
    · refine cuspCorner_gramMatrix_pos (by decide) _ fun hz ↦ ?_
      have him := congrArg Complex.im hz
      norm_num [ringIntGen, heegnerQuadLat, Complex.div_ofNat_im] at him
    · refine cuspCorner_gramMatrix_pos (by decide) _ fun hz ↦ ?_
      have hre := congrArg Complex.re hz
      norm_num [ringIntGen, heegnerQuadLat] at hre
    · refine cuspCorner_gramMatrix_pos (by decide) _ fun hz ↦ ?_
      have him := congrArg Complex.im hz
      norm_num at him
  rw [ite_false (ne_of_gt hpos_corner), zero_mul]
theorem tendsto_norm_neg_corner {r : ℕ} (hr : 2 ≤ r) {β : Matrix (Fin r) (Fin r) ℂ} (hβ :
    β.IsHermitian) (hb : cuspCorner β < 0) (Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) :
    Filter.Tendsto (fun t : ℝ ↦ ‖fourierMonomial β (cuspRay r Z₁ t)‖) Filter.atTop Filter.atTop :=
    by
  rw [show (fun t : ℝ ↦ ‖fourierMonomial β (cuspRay r Z₁ t)‖) = fun t : ℝ ↦ ‖fourierMonomial
    (cuspSubblock β) Z₁‖ * Real.exp ((-2 * Real.pi * cuspCorner β) * t) from
      funext fun t ↦ by
        rw [norm_fourierMonomial_ray hr hβ Z₁ t]
        congr 2
        ring]
  exact Filter.Tendsto.const_mul_atTop (norm_pos_iff.mpr (Complex.exp_ne_zero _))
    (Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop (mul_pos_of_neg_of_neg (by linarith
    [Real.pi_pos]) hb) Filter.tendsto_id))
theorem not_hasLimit_neg_corner {r : ℕ} (hr : 2 ≤ r) {β : Matrix (Fin r) (Fin r) ℂ} (hβ :
    β.IsHermitian) (hb : cuspCorner β < 0) (Z₁ : Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ) : ¬
    HasPhiLimit r (fourierMonomial β) Z₁ := by
  rintro ⟨w, hw⟩
  have hev1 := hw.norm.eventually (gt_mem_nhds (by linarith : ‖w‖ < ‖w‖ + 1))
  have hev2 := (tendsto_norm_neg_corner hr hβ hb Z₁).eventually_ge_atTop (‖w‖ + 1)
  rcases (hev1.and hev2).exists with ⟨_, ht1, ht2⟩
  linarith
theorem neg_corner_blowup_genus2 : ¬ HasPhiLimit 2 (fourierMonomial (hermTwoMat 2 (-1) (1 +
    Complex.I))) (Complex.I • 1) := by
  refine not_hasLimit_neg_corner (by decide) (isHermitian_hermTwoMat 2 (-1) (1 + Complex.I)) ?_ _
  simp [cuspCorner, hermTwoMat]
/-- Anti-diagonal reversal matrix $P_r \in M_r(\mathbb{C})$ exchanging $0$ and $r - 1$. -/
def revPermMat (r : ℕ) : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j ↦ if i.1 + j.1 + 1 = r then 1
  else 0
/-- Non-parabolic coordinate-reversing $J$-inversion in $U(r, r)$. -/
def swapInvBlock (r : ℕ) : UnitarySympBlock r := ⟨0, -revPermMat r, revPermMat r, 0⟩
private lemma revPermMat_conjTranspose (r : ℕ) : (revPermMat r)ᴴ = revPermMat r :=
  Matrix.ext fun i j ↦ by
    simp only [conjTranspose_apply, revPermMat, of_apply]
    by_cases h : j.1 + i.1 + 1 = r
    · rw [ite_true h, ite_true (by omega), star_one]
    · rw [ite_false h, ite_false (by omega), star_zero]
theorem revPermMat_sq (r : ℕ) : revPermMat r * revPermMat r = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hilt := i.isLt
  have hjlt := j.isLt
  let k₀ : Fin r := ⟨r - 1 - i.1, by omega⟩
  have hk₀_val : k₀.1 = r - 1 - i.1 := rfl
  have hk₀ : i.1 + k₀.1 + 1 = r := by omega
  rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by
    simp [revPermMat, show i.1 + k.1 + 1 ≠ r from fun h2 ↦ hk (Fin.ext (by omega))])
    (fun habs ↦ absurd (Finset.mem_univ k₀) habs)]
  simp only [revPermMat, of_apply, hk₀, ↓reduceIte, one_mul]
  by_cases hij : i = j
  · subst hij
    rw [ite_true (by omega), ite_true rfl]
  · rw [ite_false (fun h2 ↦ hij (Fin.ext (by omega))), ite_false hij]
theorem isUnitarySymp_swapInvBlock (r : ℕ) : IsUnitarySymp (swapInvBlock r) := ⟨by simp
  [swapInvBlock, IsHermitian], by simp [swapInvBlock, IsHermitian], by simp [swapInvBlock,
  revPermMat_conjTranspose, revPermMat_sq]⟩
theorem swapInvBlock_breaks_cuspRay {r : ℕ} (hr : 2 ≤ r) {t : ℝ} (ht : 0 < t) (hne : t ≠ 1) : IsUnit
    (automorphyMat (swapInvBlock r) (cuspRay r (Complex.I • 1) t)).det ∧ ∀ W₁ : Matrix (Fin (r - 1))
    (Fin (r - 1)) ℂ, sympAct (swapInvBlock r) (cuspRay r (Complex.I • 1) t) ≠ cuspRay r W₁ t := by
  have hr1 : 1 ≤ r := by omega
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  let Z := cuspRay r (Complex.I • 1) t
  let Zinv := borderDiag r ((-Complex.I) • 1) (-(Complex.I / (t : ℂ)))
  have hZZinv : Z * Zinv = 1 := by
    dsimp [Z, Zinv, cuspRay]
    rw [borderDiag_mul hr1, smul_mul_smul_comm, mul_one, show Complex.I * -Complex.I = (1 : ℂ) by rw
      [mul_neg, Complex.I_mul_I, neg_neg], one_smul,
      show Complex.I * (t : ℂ) * -(Complex.I / (t : ℂ)) = 1 by
        field_simp [htC, Complex.I_ne_zero]
        rw [Complex.I_sq]
        ring, borderDiag_one hr1]
  have huJ : IsUnit (automorphyMat (swapInvBlock r) Z).det := by
    dsimp [automorphyMat, swapInvBlock]
    rw [add_zero, det_mul]
    exact (isUnit_iff_exists_inv.mpr ⟨(revPermMat r).det, by rw [← det_mul, revPermMat_sq,
      det_one]⟩).mul (isUnit_iff_exists_inv.mpr ⟨Zinv.det, by rw [← det_mul, hZZinv, det_one]⟩)
  refine ⟨huJ, fun W₁ heq ↦ ?_⟩
  have hJ_inv : (revPermMat r * Z)⁻¹ = Zinv * revPermMat r :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Z, hZZinv, one_mul, revPermMat_sq])
  have hact : sympAct (swapInvBlock r) Z = -revPermMat r * Zinv * revPermMat r := by
    dsimp [sympAct, automorphyMat, swapInvBlock]
    rw [zero_mul, zero_add, add_zero, hJ_inv]
    noncomm_ring
  let last : Fin r := ⟨r - 1, Nat.sub_lt hr1 Nat.one_pos⟩
  let z0 : Fin r := ⟨0, by omega⟩
  have hlast_val : last.1 = r - 1 := rfl
  have hz0_val : z0.1 = 0 := rfl
  have hlhs : (-revPermMat r * Zinv * revPermMat r) last last = Complex.I := by
    rw [show (-revPermMat r * Zinv * revPermMat r) last last =
        -((revPermMat r * (Zinv * revPermMat r)) last last) by
          rw [Matrix.mul_assoc]
          simp,
      Matrix.mul_apply, Finset.sum_eq_single z0 (fun k _ hk ↦ by
        simp [revPermMat, show last.1 + k.1 + 1 ≠ r from fun h ↦ hk (Fin.ext (by omega))])
        (fun habs ↦ absurd (Finset.mem_univ _) habs),
      Matrix.mul_apply, Finset.sum_eq_single z0 (fun k _ hk ↦ by
        simp [revPermMat, show k.1 + last.1 + 1 ≠ r from fun h ↦ hk (Fin.ext (by omega))])
        (fun habs ↦ absurd (Finset.mem_univ _) habs)]
    have h0last : last.1 + z0.1 + 1 = r := by omega
    have hlast0 : z0.1 + last.1 + 1 = r := by omega
    have h0lt : z0.1 < r - 1 := by omega
    simp [revPermMat, h0last, hlast0, Zinv, borderDiag, h0lt]
  have hrhs : cuspRay r W₁ t last last = Complex.I * (t : ℂ) := by simp [cuspRay, borderDiag, last]
  rw [hact] at heq
  have hentry := congrArg (fun M ↦ M last last) heq
  rw [hlhs, hrhs] at hentry
  exact hne (Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero (by simpa using
    hentry)).symm)
theorem gaussianSympTwo_breaks_ray : gaussianSympTwo.ll 1 0 ≠ 0 ∧ IsUnit (automorphyMat
    gaussianSympTwo (cuspRay 2 (Complex.I • 1) 1)).det ∧ ∀ W₁ : Matrix (Fin 1) (Fin 1) ℂ, sympAct
    gaussianSympTwo (cuspRay 2 (Complex.I • 1) 1) ≠ cuspRay 2 W₁ 1 := by
  have hne10 : gaussianSympTwo.ll 1 0 ≠ 0 := fun hz ↦ by
    rw [show gaussianSympTwo.ll 1 0 = 1 + Complex.I by simp [gaussianSympTwo, tripleShearBlock,
      hermTwoMat]] at hz
    have hre := congrArg Complex.re hz
    norm_num at hre
  let Z := cuspRay 2 (Complex.I • 1) 1
  have hzero_ne : (0 : Fin 2) ≠ 1 := by decide
  have hdet_re : ((automorphyMat gaussianSympTwo Z).det).re ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [automorphyMat, Matrix.mul_apply, Fin.sum_univ_two, gaussianSympTwo, tripleShearBlock,
      hermTwoMat, Z, cuspRay, borderDiag, hzero_ne]
    norm_num
  have hu : IsUnit (automorphyMat gaussianSympTwo Z).det := Ne.isUnit fun hz ↦ hdet_re (by rw [hz,
    Complex.zero_re])
  refine ⟨hne10, hu, fun W₁ heq ↦ ?_⟩
  have hmul11 : (gaussianSympTwo.ul * Z + gaussianSympTwo.ur) 1 1 = (cuspRay 2 W₁ 1 * automorphyMat
      gaussianSympTwo Z) 1 1 := by
    rw [← show sympAct gaussianSympTwo Z * automorphyMat gaussianSympTwo Z =
      gaussianSympTwo.ul * Z + gaussianSympTwo.ur by
        dsimp [sympAct]
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, mul_one], heq]
  have hre := congrArg Complex.re hmul11
  simp [Matrix.mul_apply, Fin.sum_univ_two, gaussianSympTwo, tripleShearBlock, hermTwoMat, Z,
    cuspRay, borderDiag, automorphyMat] at hre
  norm_num at hre
end NumberTheory.Automorphic.HermitianPhiLowering
