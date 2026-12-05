module

public import PaperLib.KnotTheory.Slice.Metabolic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.KnotTheory.TristramLevine.Averaged

import PaperLib.KnotTheory.Slice.FoxMilnor
import PaperLib.KnotTheory.TristramLevine.Basic
import PaperLib.KnotTheory.TristramLevine.Nullity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
/-!
# Prime-Power Roots of Unity, Vanishing Near `1`, and Tristram's Concordance Invariants

This module establishes local vanishing of `tristramLevineSignature` near `ω = 1`, prime-power
cyclotomic divisibility in `ℤ[T;T⁻¹]`, and Tristram's prime-power concordance invariants:

1. **Desingularization near `ω = 1`**: `i (Vᵀ - V)` is Hermitian with signature `0`; when
   `(V - Vᵀ).det ≠ 0`, `desingularizedTristramLevineForm V` forces `tristramLevineSignature V z = 0`
   near `1` on `Circle` and `averagedTristramLevineSignature V 1 = 0`.
2. **Cyclotomic divisibility**: over any characteristic-zero domain `S`, `f : ℤ[T;T⁻¹]` vanishes at
   a primitive `p ^ k`-th root of unity (`1 ≤ k`) iff `(cyclotomic (p ^ k) ℤ).toLaurent ∣ f`, which
   implies `(p : ℤ) ∣ f(1)` and forbids roots of unity of order `p ^ m` when `¬ (p : ℤ) ∣ f(1)`.
3. **Tristram's prime-power theorem**: when `¬ (p : ℤ) ∣ (V - Vᵀ).det`, `alexander V` never vanishes
   at `p ^ m`-th roots of unity, `averagedTristramLevineSignature` equals `tristramLevineSignature`,
   and `tristramLevineSignature` vanishes on slice matrices and is invariant under concordance.
4. **Non-torsion and sharpness**: positive orthogonal multiples of `trefoilSeifertMatrix` are
   non-slice, while composite order `6` and `3`-divisible determinant give singular roots.

## Main declarations

* `desingularizedTristramLevineForm`, `eventually_tristramLevineSignature_nhds_one_eq_zero`,
  `averagedTristramLevineSignature_one_of_det_sub_transpose_ne_zero`,
  `averagedTristramLevineSignature_one_matrix`: local vanishing near `1` and identity sharpness.
* `LaurentPolynomial.exists_eq_T_mul_toLaurent`,
  `LaurentPolynomial.eval₂_intCast_eq_zero_iff_cyclotomic_toLaurent_dvd`,
  `LaurentPolynomial.dvd_eval₂_one_of_isPrimitiveRoot_prime_pow`,
  `LaurentPolynomial.eval₂_ne_zero_of_pow_prime_pow_eq_one`: cyclotomic divisibility in `ℤ[T;T⁻¹]`.
* `eval₂_alexander_ne_zero_of_pow_prime_pow_eq_one`,
  `det_tristramLevineForm_ne_zero_of_pow_prime_pow_eq_one`,
  `averagedTristramLevineSignature_eq_of_pow_prime_pow_eq_one`,
  `IsMetabolicSeifertMatrix.tristramLevineSignature_eq_zero_of_pow_prime_pow_eq_one`,
  `IsAlgebraicallySlice.tristramLevineSignature_eq_zero_of_pow_prime_pow_eq_one`,
  `AlgebraicallyConcordant.tristramLevineSignature_eq_of_pow_prime_pow_eq_one`:
  Tristram's prime-power nonsingularity, slice vanishing, and concordance invariance.
* `IntegralSquareMatrix.orthogonalSumPow`,
  `not_isAlgebraicallySlice_orthogonalSumPow_trefoilSeifertMatrix`, `threeDivisibleSeifertMatrix`:
  infinite-order trefoil concordance witness and composite/`p`-divisible sharpness witnesses.
-/

@[expose] public section

open Filter Topology Matrix Function LaurentPolynomial Polynomial
open scoped ComplexConjugate

/-! ### Local vanishing of `tristramLevineSignature` near `ω = 1` -/

namespace TauCeti.KnotTheory

section DesingularizedNearOne

variable {ι : Type*}

/-- For any real square matrix `V`, multiplying `Vᵀ - V` by `Complex.I` yields a Hermitian matrix
`i (Vᵀ - V)`. -/
theorem isHermitian_I_smul_transpose_sub (V : Matrix ι ι ℝ) :
    (Complex.I • ((Vᵀ).map ((↑) : ℝ → ℂ) - V.map ((↑) : ℝ → ℂ))).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, sub_eq_add_neg]; ring

/-- Entrywise complex conjugation negates `i (Vᵀ - V)`. -/
theorem map_conj_I_smul_transpose_sub (V : Matrix ι ι ℝ) :
    (Complex.I • ((Vᵀ).map ((↑) : ℝ → ℂ) - V.map ((↑) : ℝ → ℂ))).map (starRingEnd ℂ) =
      -(Complex.I • ((Vᵀ).map ((↑) : ℝ → ℂ) - V.map ((↑) : ℝ → ℂ))) := by
  ext i j; simp

/-- The Hermitian matrix `i (Vᵀ - V)` has signature `0` on any finite index set `ι`. -/
@[simp] theorem signature_I_smul_transpose_sub_eq_zero [Fintype ι] (V : Matrix ι ι ℝ) :
    (isHermitian_I_smul_transpose_sub V).signature = 0 := by
  have h1 := (isHermitian_I_smul_transpose_sub V).signature_map_starRingEnd
  have h2 := (isHermitian_I_smul_transpose_sub V).signature_neg
  have key : ∀ {B : Matrix ι ι ℂ} (hB : B.IsHermitian),
      B = -(Complex.I • ((Vᵀ).map ((↑) : ℝ → ℂ) - V.map ((↑) : ℝ → ℂ))) →
        hB.signature = (isHermitian_I_smul_transpose_sub V).neg.signature := by
    rintro B hB rfl; rfl
  rw [key _ (map_conj_I_smul_transpose_sub V), h2] at h1
  omega

/-- Determinant formula `det(i (Vᵀ - V)) = i ^ card ι * det(Vᵀ - V)`. -/
theorem det_I_smul_transpose_sub [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℝ) :
    (Complex.I • ((Vᵀ).map ((↑) : ℝ → ℂ) - V.map ((↑) : ℝ → ℂ))).det =
      Complex.I ^ Fintype.card ι * ((Vᵀ - V).det : ℂ) := by
  have hmap : (Vᵀ).map ((↑) : ℝ → ℂ) - V.map ((↑) : ℝ → ℂ) =
      Complex.ofRealHom.mapMatrix (Vᵀ - V) := by ext i j; simp
  rw [Matrix.det_smul, hmap, ← RingHom.map_det]; rfl

/-- Whenever `(V - Vᵀ).det ≠ 0`, the Hermitian limit matrix `i (Vᵀ - V)` is nonsingular. -/
theorem det_I_smul_transpose_sub_ne_zero [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℝ}
    (hdet : (V - Vᵀ).det ≠ 0) :
    (Complex.I • ((Vᵀ).map ((↑) : ℝ → ℂ) - V.map ((↑) : ℝ → ℂ))).det ≠ 0 := by
  have hneg : Vᵀ - V = -(V - Vᵀ) := by ext i j; simp
  rw [det_I_smul_transpose_sub, hneg, Matrix.det_neg]
  exact mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) hdet))

/-- The desingularized Tristram–Levine Hermitian family `t ↦ t⁻¹ H_V(e^{it})` along `ℝ`, extended
across `t = 0` by `i (Vᵀ - V)`. -/
noncomputable def desingularizedTristramLevineForm (V : Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℂ :=
  if t = 0 then Complex.I • ((Vᵀ).map ((↑) : ℝ → ℂ) - V.map ((↑) : ℝ → ℂ))
  else (t⁻¹ : ℝ) • tristramLevineForm V (Circle.exp t : ℂ)

/-- Defining formula for `desingularizedTristramLevineForm`. -/
theorem desingularizedTristramLevineForm_def (V : Matrix ι ι ℝ) (t : ℝ) :
    desingularizedTristramLevineForm V t =
      if t = 0 then Complex.I • ((Vᵀ).map ((↑) : ℝ → ℂ) - V.map ((↑) : ℝ → ℂ))
      else (t⁻¹ : ℝ) • tristramLevineForm V (Circle.exp t : ℂ) := rfl

/-- At `t = 0`, `desingularizedTristramLevineForm V 0` equals `i (Vᵀ - V)`. -/
@[simp, grind =] theorem desingularizedTristramLevineForm_zero (V : Matrix ι ι ℝ) :
    desingularizedTristramLevineForm V 0 =
      Complex.I • ((Vᵀ).map ((↑) : ℝ → ℂ) - V.map ((↑) : ℝ → ℂ)) := by
  simp [desingularizedTristramLevineForm_def]

/-- Entrywise evaluation formula for `desingularizedTristramLevineForm V t`. -/
@[simp, grind =] theorem desingularizedTristramLevineForm_apply (V : Matrix ι ι ℝ) (t : ℝ)
    (i j : ι) : desingularizedTristramLevineForm V t i j =
      if t = 0 then Complex.I * ((V j i : ℂ) - (V i j : ℂ))
      else (t⁻¹ : ℝ) • tristramLevineForm V (Circle.exp t : ℂ) i j := by
  by_cases ht : t = 0 <;> simp [desingularizedTristramLevineForm_def, ht]

/-- Away from `0`, `desingularizedTristramLevineForm V t` is `t⁻¹ • H_V(e^{it})`. -/
theorem desingularizedTristramLevineForm_of_ne_zero (V : Matrix ι ι ℝ) {t : ℝ} (ht : t ≠ 0) :
    desingularizedTristramLevineForm V t =
      (t⁻¹ : ℝ) • tristramLevineForm V (Circle.exp t : ℂ) := by
  simp [desingularizedTristramLevineForm_def, ht]

/-- `desingularizedTristramLevineForm V t` is Hermitian for every `t : ℝ`. -/
theorem isHermitian_desingularizedTristramLevineForm (V : Matrix ι ι ℝ) (t : ℝ) :
    (desingularizedTristramLevineForm V t).IsHermitian := by
  rw [desingularizedTristramLevineForm_def]
  split_ifs with ht
  · exact isHermitian_I_smul_transpose_sub V
  · ext i j
    have hij := congrFun (congrFun (isHermitian_tristramLevineForm V (Circle.exp t : ℂ)).eq i) j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul,
      star_mul', RCLike.star_def, Complex.conj_ofReal] at hij ⊢
    rw [hij]

private lemma tendsto_slope_one_sub_exp_mul_const (c : ℂ) :
    Tendsto (fun t : ℝ ↦ (t⁻¹ : ℝ) • (1 - Complex.exp ((t : ℂ) * c))) (𝓝[≠] 0) (𝓝 (-c)) := by
  have hmul : HasDerivAt (fun z : ℂ ↦ z * c) c 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).mul_const c
  have hexp : HasDerivAt (fun z : ℂ ↦ Complex.exp (z * c)) c 0 := by simpa using hmul.cexp
  have hsub : HasDerivAt (fun z : ℂ ↦ 1 - Complex.exp (z * c)) (-c) (0 : ℝ) := by
    convert (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub hexp using 1; norm_num
  simpa using hsub.comp_ofReal.tendsto_slope_zero

/-- `desingularizedTristramLevineForm V` is continuous at `0`. -/
theorem continuousAt_desingularizedTristramLevineForm_zero (V : Matrix ι ι ℝ) :
    ContinuousAt (desingularizedTristramLevineForm V) 0 := by
  classical
  have hupd : desingularizedTristramLevineForm V =
      Function.update (fun t : ℝ ↦ (t⁻¹ : ℝ) • tristramLevineForm V (Circle.exp t : ℂ)) 0
        (Complex.I • ((Vᵀ).map ((↑) : ℝ → ℂ) - V.map ((↑) : ℝ → ℂ))) := by
    ext t i j
    by_cases ht : t = 0
    · subst ht; rw [desingularizedTristramLevineForm_zero, Function.update_self]
    · rw [desingularizedTristramLevineForm_of_ne_zero V ht, Function.update_of_ne ht]
  rw [hupd, continuousAt_update_same]
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have heq : (fun t : ℝ ↦ ((t⁻¹ : ℝ) • tristramLevineForm V (Circle.exp t : ℂ)) i j) =
      fun t : ℝ ↦ ((t⁻¹ : ℝ) • (1 - Complex.exp ((t : ℂ) * Complex.I))) * (V i j : ℂ) +
        ((t⁻¹ : ℝ) • (1 - Complex.exp ((t : ℂ) * (-Complex.I)))) * (V j i : ℂ) := by
    ext t
    have hconj : conj (Complex.exp ((t : ℂ) * Complex.I)) =
        Complex.exp ((t : ℂ) * (-Complex.I)) := by rw [← Complex.exp_conj]; simp
    simp only [Matrix.smul_apply, tristramLevineForm_apply, Circle.coe_exp, hconj,
      Complex.real_smul]
    ring
  rw [heq]
  have hlim : (-Complex.I) * (V i j : ℂ) + (-(-Complex.I)) * (V j i : ℂ) =
      (Complex.I • ((Vᵀ).map ((↑) : ℝ → ℂ) - V.map ((↑) : ℝ → ℂ))) i j := by simp; ring
  rw [← hlim]
  exact ((tendsto_slope_one_sub_exp_mul_const Complex.I).mul_const _).add
    ((tendsto_slope_one_sub_exp_mul_const (-Complex.I)).mul_const _)

private lemma signature_eq_of_eq_pos_smul [Fintype ι] {c : ℝ} (hc : 0 < c) {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A = c • B) :
    hA.signature = hB.signature := by
  have hreal : Matrix.signature A.realify = Matrix.signature B.realify := by
    rw [hAB, realify_smul, Matrix.signature_smul_of_pos hc]
  rw [hA.signature_realify, hB.signature_realify] at hreal
  omega

end DesingularizedNearOne

section VanishingNearOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `(V - Vᵀ).det ≠ 0`, then `tristramLevineSignature V (Circle.exp t) = 0` for all `t` near `0`
in `ℝ`. -/
theorem eventually_tristramLevineSignature_circleExp_eq_zero {V : Matrix ι ι ℝ}
    (hdet : (V - Vᵀ).det ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, tristramLevineSignature V (Circle.exp t : ℂ) = 0 := by
  have h0 : (isHermitian_desingularizedTristramLevineForm V 0).signature = 0 := by
    rw [signature_eq_of_eq_pos_smul one_pos (isHermitian_desingularizedTristramLevineForm V 0)
      (isHermitian_I_smul_transpose_sub V)
      (by rw [one_smul, desingularizedTristramLevineForm_zero]),
      signature_I_smul_transpose_sub_eq_zero]
  have hdet0 : IsUnit (desingularizedTristramLevineForm V 0).det := by
    rw [desingularizedTristramLevineForm_zero, isUnit_iff_ne_zero]
    exact det_I_smul_transpose_sub_ne_zero hdet
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp <|
    Matrix.IsHermitian.eventually_signature_eq_of_continuousAt
      (isHermitian_desingularizedTristramLevineForm V)
      (continuousAt_desingularizedTristramLevineForm_zero V) hdet0
  have hpos_sig {s : ℝ} (hs_pos : 0 < s) (hs_ball : s ∈ Metric.ball (0 : ℝ) δ) :
      tristramLevineSignature V (Circle.exp s : ℂ) = 0 := by
    rw [tristramLevineSignature_def,
      ← signature_eq_of_eq_pos_smul (inv_pos.mpr hs_pos)
        (isHermitian_desingularizedTristramLevineForm V s)
        (isHermitian_tristramLevineForm V (Circle.exp s : ℂ))
        (desingularizedTristramLevineForm_of_ne_zero V hs_pos.ne'),
      hball s hs_ball, h0]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hnt : -t ∈ Metric.ball (0 : ℝ) δ := by
      rwa [Metric.mem_ball, dist_zero_right, norm_neg, ← dist_zero_right]
    have hconj_exp : (Circle.exp (-t) : ℂ) = conj (Circle.exp t : ℂ) := by
      rw [Circle.exp_neg, Circle.coe_inv_eq_conj]
    rw [← tristramLevineSignature_conj, ← hconj_exp, hpos_sig (neg_pos.mpr ht_neg) hnt]
  · simp
  · exact hpos_sig ht_pos ht

/-- **Local vanishing of `tristramLevineSignature` near `ω = 1`**: if `(V - Vᵀ).det ≠ 0`, then
`tristramLevineSignature V z = 0` on a neighborhood of `1` in `Circle`. -/
theorem eventually_tristramLevineSignature_nhds_one_eq_zero {V : Matrix ι ι ℝ}
    (hdet : (V - Vᵀ).det ≠ 0) :
    ∀ᶠ z : Circle in 𝓝 (1 : Circle), tristramLevineSignature V z = 0 := by
  rw [← Circle.exp_zero, ← isLocalHomeomorph_circleExp.map_nhds_eq 0, Filter.eventually_map]
  exact eventually_tristramLevineSignature_circleExp_eq_zero hdet

/-- Clockwise limit of `tristramLevineSignature` at `ω = 1` vanishes when `(V - Vᵀ).det ≠ 0`. -/
theorem leftLim_tristramLevineSignature_one_of_det_sub_transpose_ne_zero {V : Matrix ι ι ℝ}
    (hdet : (V - Vᵀ).det ≠ 0) :
    leftLim (fun t : ℝ ↦ tristramLevineSignature V ↑((1 : Circle) * Circle.exp t)) 0 = 0 := by
  refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [(eventually_tristramLevineSignature_circleExp_eq_zero hdet).filter_mono
    nhdsWithin_le_nhds] with t ht
  simpa only [one_mul] using ht.symm

/-- Counterclockwise limit of `tristramLevineSignature` at `ω = 1` vanishes when
`(V - Vᵀ).det ≠ 0`. -/
theorem rightLim_tristramLevineSignature_one_of_det_sub_transpose_ne_zero {V : Matrix ι ι ℝ}
    (hdet : (V - Vᵀ).det ≠ 0) :
    rightLim (fun t : ℝ ↦ tristramLevineSignature V ↑((1 : Circle) * Circle.exp t)) 0 = 0 := by
  refine rightLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [(eventually_tristramLevineSignature_circleExp_eq_zero hdet).filter_mono
    nhdsWithin_le_nhds] with t ht
  simpa only [one_mul] using ht.symm

/-- `averagedTristramLevineSignature V 1 = 0` whenever `(V - Vᵀ).det ≠ 0`. -/
theorem averagedTristramLevineSignature_one_of_det_sub_transpose_ne_zero {V : Matrix ι ι ℝ}
    (hdet : (V - Vᵀ).det ≠ 0) :
    averagedTristramLevineSignature V 1 = 0 := by
  rw [averagedTristramLevineSignature_def,
    leftLim_tristramLevineSignature_one_of_det_sub_transpose_ne_zero hdet,
    rightLim_tristramLevineSignature_one_of_det_sub_transpose_ne_zero hdet]
  simp

/-- For any nonempty finite index set `ι`, `(1 - 1ᵀ).det = 0` on `Matrix ι ι ℝ`. -/
theorem det_sub_transpose_one [Nonempty ι] :
    ((1 : Matrix ι ι ℝ) - (1 : Matrix ι ι ℝ)ᵀ).det = 0 := by simp

/-- Away from `1` on `Circle`, `1 : Matrix ι ι ℝ` has Tristram–Levine signature `Fintype.card ι`. -/
theorem tristramLevineSignature_one_matrix_of_ne_one {ω : Circle} (hω : ω ≠ 1) :
    tristramLevineSignature (1 : Matrix ι ι ℝ) (ω : ℂ) = Fintype.card ι := by
  have hcoe : (ω : ℂ) ≠ 1 := fun h ↦ hω (Circle.ext h)
  have hc : 0 < 2 - 2 * (ω : ℂ).re := by
    have hnorm := Complex.norm_sub_one_sq_eq_of_norm_eq_one ω.norm_coe
    have hpos : 0 < ‖(ω : ℂ) - 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hcoe))
    linarith
  have hd : (1 : Matrix ι ι ℂ) * tristramLevineForm (1 : Matrix ι ι ℝ) (ω : ℂ) *
      (1 : Matrix ι ι ℂ)ᴴ =
      (Matrix.diagonal fun _ : ι ↦ 2 - 2 * (ω : ℂ).re).map ((↑) : ℝ → ℂ) := by
    rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hre : (ω : ℂ) + conj (ω : ℂ) = 2 * ((ω : ℂ).re : ℂ) := by
        simpa using Complex.add_conj (ω : ℂ)
      simp only [tristramLevineForm_apply, Matrix.one_apply_eq, Matrix.map_apply,
        Matrix.diagonal_apply_eq, Complex.ofReal_one, mul_one, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      linear_combination -hre
    · simp [hij, Ne.symm hij]
  rw [tristramLevineSignature_def,
    (isHermitian_tristramLevineForm (1 : Matrix ι ι ℝ) (ω : ℂ)).signature_eq_of_congr_diagonal
      (by simp) hd]
  simp [hc]

/-- Clockwise limit of `tristramLevineSignature (1 : Matrix ι ι ℝ)` at `ω = 1` is `card ι`. -/
theorem leftLim_tristramLevineSignature_one_matrix :
    leftLim (fun t : ℝ ↦ tristramLevineSignature (1 : Matrix ι ι ℝ) ↑((1 : Circle) * Circle.exp t))
      0 = Fintype.card ι := by
  have hz : ∀ᶠ z : Circle in 𝓝[≠] (1 : Circle),
      tristramLevineSignature (1 : Matrix ι ι ℝ) (z : ℂ) = Fintype.card ι := by
    filter_upwards [self_mem_nhdsWithin] with z using tristramLevineSignature_one_matrix_of_ne_one
  have hev := ((Circle.tendsto_mul_exp_nhdsNE 1).mono_left (nhdsLT_le_nhdsNE 0)).eventually hz
  exact leftLim_eq_of_tendsto (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- Counterclockwise limit of `tristramLevineSignature (1 : Matrix ι ι ℝ)` at `1` is `card ι`. -/
theorem rightLim_tristramLevineSignature_one_matrix :
    rightLim (fun t : ℝ ↦ tristramLevineSignature (1 : Matrix ι ι ℝ) ↑((1 : Circle) * Circle.exp t))
      0 = Fintype.card ι := by
  have hz : ∀ᶠ z : Circle in 𝓝[≠] (1 : Circle),
      tristramLevineSignature (1 : Matrix ι ι ℝ) (z : ℂ) = Fintype.card ι := by
    filter_upwards [self_mem_nhdsWithin] with z using tristramLevineSignature_one_matrix_of_ne_one
  have hev := ((Circle.tendsto_mul_exp_nhdsNE 1).mono_left (nhdsGT_le_nhdsNE 0)).eventually hz
  exact rightLim_eq_of_tendsto (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- For `1 : Matrix ι ι ℝ`, `averagedTristramLevineSignature 1 1 = Fintype.card ι`. -/
@[simp] theorem averagedTristramLevineSignature_one_matrix :
    averagedTristramLevineSignature (1 : Matrix ι ι ℝ) 1 = Fintype.card ι := by
  rw [averagedTristramLevineSignature_def, leftLim_tristramLevineSignature_one_matrix,
    rightLim_tristramLevineSignature_one_matrix]
  push_cast; ring

end VanishingNearOne

/-- `1 × 1` sharpness witness at `ω = 1`: `1 : Matrix (Fin 1) (Fin 1) ℝ` has `(1 - 1ᵀ).det = 0`,
`tristramLevineSignature 1 1 = 0`, and `averagedTristramLevineSignature 1 1 = 1`. -/
theorem averagedTristramLevineSignature_one_fin_one :
    ((1 : Matrix (Fin 1) (Fin 1) ℝ) - (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ).det = 0 ∧
      tristramLevineSignature (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 = 0 ∧
      leftLim (fun t ↦ tristramLevineSignature (1 : Matrix (Fin 1) (Fin 1) ℝ)
        ↑((1 : Circle) * Circle.exp t)) 0 = 1 ∧
      rightLim (fun t ↦ tristramLevineSignature (1 : Matrix (Fin 1) (Fin 1) ℝ)
        ↑((1 : Circle) * Circle.exp t)) 0 = 1 ∧
      averagedTristramLevineSignature (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 = 1 :=
  ⟨det_sub_transpose_one, tristramLevineSignature_one _,
    by simpa using leftLim_tristramLevineSignature_one_matrix (ι := Fin 1),
    by simpa using rightLim_tristramLevineSignature_one_matrix (ι := Fin 1), by simp⟩

/-- Nontrivial `2 × 2` sharpness witness at `ω = 1`: `1 : Matrix (Fin 2) (Fin 2) ℝ` satisfies
`(1 - 1ᵀ).det = 0`, `tristramLevineSignature 1 1 = 0`, and
`averagedTristramLevineSignature 1 1 = 2`. -/
theorem averagedTristramLevineSignature_one_fin_two :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).det = 0 ∧
      tristramLevineSignature (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 0 ∧
      leftLim (fun t ↦ tristramLevineSignature (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ↑((1 : Circle) * Circle.exp t)) 0 = 2 ∧
      rightLim (fun t ↦ tristramLevineSignature (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ↑((1 : Circle) * Circle.exp t)) 0 = 2 ∧
      averagedTristramLevineSignature (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 2 :=
  ⟨det_sub_transpose_one, tristramLevineSignature_one _,
    by simpa using leftLim_tristramLevineSignature_one_matrix (ι := Fin 2),
    by simpa using rightLim_tristramLevineSignature_one_matrix (ι := Fin 2), by simp⟩

end TauCeti.KnotTheory

/-! ### Prime-power cyclotomic divisibility of integer Laurent polynomials -/

namespace LaurentPolynomial

/-- Every Laurent polynomial `f : R[T;T⁻¹]` over a semiring `R` factors as `T d * p.toLaurent` for
some `d : ℤ` and `p : R[X]`. -/
theorem exists_eq_T_mul_toLaurent {R : Type*} [Semiring R] (f : R[T;T⁻¹]) :
    ∃ (d : ℤ) (p : R[X]), f = T d * p.toLaurent := by
  obtain ⟨n, p, hp⟩ := f.exists_T_pow
  exact ⟨-(n : ℤ), p, by simpa [T_mul, mul_T_assoc] using congrArg (T (-(n : ℤ)) * ·) hp.symm⟩

section CyclotomicDivisibility

variable {S : Type*} [CommRing S] [IsDomain S] [CharZero S]

/-- Over a characteristic-zero integral domain `S`, `f : ℤ[T;T⁻¹]` vanishes at a primitive
`p ^ k`-th root of unity `ζ : Sˣ` (`p` prime, `1 ≤ k`) if and only if
`(cyclotomic (p ^ k) ℤ).toLaurent ∣ f` in `ℤ[T;T⁻¹]`. -/
theorem eval₂_intCast_eq_zero_iff_cyclotomic_toLaurent_dvd {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {ζ : Sˣ} (hζ : IsPrimitiveRoot (ζ : S) (p ^ k)) (f : ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom S) ζ f = 0 ↔ (Polynomial.cyclotomic (p ^ k) ℤ).toLaurent ∣ f := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  obtain ⟨d, q, rfl⟩ := exists_eq_T_mul_toLaurent f
  have hunit_eval : IsUnit (eval₂ (Int.castRingHom S) ζ (T d)) := by
    rw [eval₂_T]; exact (ζ ^ d).isUnit
  rw [map_mul, hunit_eval.mul_right_eq_zero, eval₂_toLaurent, (isUnit_T d).dvd_mul_left]
  let K := FractionRing S
  have hinj : Function.Injective (algebraMap S K) := IsFractionRing.injective S K
  have : CharZero K := ⟨fun m n hmn ↦ Nat.cast_injective (R := S) (hinj (by simpa using hmn))⟩
  have hζK : IsPrimitiveRoot (algebraMap S K (ζ : S)) (p ^ k) := hζ.map_of_injective hinj
  have hevalK : Polynomial.eval₂ (Int.castRingHom S) (ζ : S) q = 0 ↔
      Polynomial.aeval (algebraMap S K (ζ : S)) (q.map (Int.castRingHom ℚ)) = 0 := by
    have hmap : algebraMap S K (Polynomial.eval₂ (Int.castRingHom S) (ζ : S) q) =
        Polynomial.eval₂ (Int.castRingHom K) (algebraMap S K (ζ : S)) q := by
      rw [Polynomial.hom_eval₂]; congr 1; ext n; simp
    have haeval : Polynomial.aeval (algebraMap S K (ζ : S)) (q.map (Int.castRingHom ℚ)) =
        Polynomial.eval₂ (Int.castRingHom K) (algebraMap S K (ζ : S)) q := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]; congr 1; ext n; simp
    rw [haeval, ← hmap, map_eq_zero_iff _ hinj]
  rw [hevalK, ← minpoly.dvd_iff, ← Polynomial.cyclotomic_eq_minpoly_rat hζK hpk_pos,
    ← Polynomial.map_cyclotomic_int (p ^ k) ℚ,
    Polynomial.map_dvd_map (Int.castRingHom ℚ) Int.cast_injective
      (Polynomial.cyclotomic.monic (p ^ k) ℤ)]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r.toLaurent, by rw [hr, map_mul]⟩, ?_⟩
  rintro ⟨g, hg⟩
  obtain ⟨m, r, rfl⟩ := exists_eq_T_mul_toLaurent g
  obtain ⟨u, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · exact ⟨X ^ u * r, Polynomial.toLaurent_injective
      (by simp only [hg, map_mul, Polynomial.toLaurent_X_pow, T_mul])⟩
  · have hq_mul : (X ^ u * q).toLaurent = (Polynomial.cyclotomic (p ^ k) ℤ * r).toLaurent := by
      have hcancel : (T (u : ℤ) : ℤ[T;T⁻¹]) * T (-(u : ℤ)) = 1 := by
        rw [← T_add, add_neg_cancel, T_zero]
      calc (X ^ u * q).toLaurent = T (u : ℤ) * q.toLaurent := by
              rw [map_mul, Polynomial.toLaurent_X_pow]
        _ = (T (u : ℤ) * T (-(u : ℤ))) *
              ((Polynomial.cyclotomic (p ^ k) ℤ).toLaurent * r.toLaurent) := by rw [hg]; ring
        _ = (Polynomial.cyclotomic (p ^ k) ℤ * r).toLaurent := by rw [hcancel, one_mul, map_mul]
    have hdvd_X : Polynomial.cyclotomic (p ^ k) ℤ ∣ X ^ u * q :=
      ⟨r, Polynomial.toLaurent_injective hq_mul⟩
    have hcop_rat : IsCoprime (Polynomial.cyclotomic (p ^ k) ℚ) ((X : ℚ[X]) ^ u) := by
      refine IsCoprime.pow_right ?_
      rw [Irreducible.coprime_iff_not_dvd (Polynomial.cyclotomic.irreducible_rat hpk_pos)]
      rintro ⟨c, hc⟩
      have hp1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
      have h0 := congrArg (Polynomial.eval (0 : ℚ)) hc
      rw [Polynomial.eval_X, Polynomial.eval_mul, ← Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.cyclotomic_coeff_zero ℚ hp1, one_mul] at h0
      have hc0 : c.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, ← h0]
      have h1 := congrArg (fun P : ℚ[X] ↦ P.coeff 1) hc
      rw [Polynomial.coeff_X_one, Polynomial.mul_coeff_one,
        Polynomial.cyclotomic_coeff_zero ℚ hp1, hc0, one_mul, mul_zero, add_zero] at h1
      have hc_ne : c ≠ 0 := fun h ↦ by simp [h] at h1
      have hc_deg : 1 ≤ c.natDegree := Polynomial.le_natDegree_of_ne_zero (by simp [h1.symm])
      have hd := congrArg Polynomial.natDegree hc
      rw [Polynomial.natDegree_X,
        Polynomial.natDegree_mul (Polynomial.cyclotomic_ne_zero _ ℚ) hc_ne,
        Polynomial.natDegree_cyclotomic] at hd
      have htot_pos : 0 < (p ^ k).totient := Nat.totient_pos.mpr hpk_pos
      omega
    have hdvd_rat : (Polynomial.cyclotomic (p ^ k) ℤ).map (Int.castRingHom ℚ) ∣
        q.map (Int.castRingHom ℚ) := by
      rw [Polynomial.map_cyclotomic_int]
      refine hcop_rat.dvd_of_dvd_mul_left ?_
      simpa [Polynomial.map_cyclotomic_int] using Polynomial.map_dvd (Int.castRingHom ℚ) hdvd_X
    rwa [Polynomial.map_dvd_map (Int.castRingHom ℚ) Int.cast_injective
      (Polynomial.cyclotomic.monic (p ^ k) ℤ)] at hdvd_rat

/-- If `f : ℤ[T;T⁻¹]` vanishes at a primitive `p ^ k`-th root of unity `ζ : Sˣ` (`p` prime,
`1 ≤ k`), then `(p : ℤ)` divides `f(1)`. -/
theorem dvd_eval₂_one_of_isPrimitiveRoot_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {ζ : Sˣ} (hζ : IsPrimitiveRoot (ζ : S) (p ^ k)) {f : ℤ[T;T⁻¹]}
    (hf : eval₂ (Int.castRingHom S) ζ f = 0) :
    (p : ℤ) ∣ eval₂ (RingHom.id ℤ) 1 f := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, rfl⟩ := (eval₂_intCast_eq_zero_iff_cyclotomic_toLaurent_dvd hp hk hζ f).mp hf
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hk_eq : 1 + j = j + 1 := by omega
  rw [map_mul, eval₂_toLaurent, Units.val_one, Polynomial.eval₂_id, hk_eq,
    Polynomial.eval_one_cyclotomic_prime_pow]
  exact dvd_mul_right (p : ℤ) _

/-- If `p` is prime and `¬ ((p : ℤ) ∣ f(1))`, then `f : ℤ[T;T⁻¹]` never vanishes at any unit
`ζ : Sˣ` satisfying `ζ ^ (p ^ m) = 1` (`m : ℕ`). -/
theorem eval₂_ne_zero_of_pow_prime_pow_eq_one {p : ℕ} (hp : p.Prime) {f : ℤ[T;T⁻¹]}
    (hf : ¬ ((p : ℤ) ∣ eval₂ (RingHom.id ℤ) 1 f)) (m : ℕ) {ζ : Sˣ} (hζ : ζ ^ (p ^ m) = 1) :
    eval₂ (Int.castRingHom S) ζ f ≠ 0 := by
  have hval : (ζ : S) ^ (p ^ m) = 1 := by simpa using congrArg Units.val hζ
  obtain ⟨k, _, hord⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_iff_pow_eq_one.mpr hval)
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [pow_zero] at hord
    have hζ1 : ζ = 1 := Units.ext (orderOf_eq_one_iff.mp hord)
    subst hζ1
    intro h0
    have heval : eval₂ (Int.castRingHom S) (1 : Sˣ) f = (eval₂ (RingHom.id ℤ) (1 : ℤˣ) f : S) := by
      simpa using (LaurentPolynomial.hom_eval₂ f (RingHom.id ℤ) (Int.castRingHom S) (1 : ℤˣ)).symm
    rw [heval, Int.cast_eq_zero] at h0
    exact hf (h0 ▸ dvd_zero (p : ℤ))
  · exact fun h0 ↦ hf (dvd_eval₂_one_of_isPrimitiveRoot_prime_pow hp
      (Nat.one_le_iff_ne_zero.mpr hk0) (hord ▸ IsPrimitiveRoot.orderOf (ζ : S)) h0)

/-- If `IsUnit (eval₂ (RingHom.id ℤ) 1 f)`, then `f : ℤ[T;T⁻¹]` never vanishes at any prime-power
root of unity `ζ : Sˣ` (`ζ ^ (p ^ m) = 1`) for any prime `p` and `m : ℕ`. -/
theorem eval₂_ne_zero_of_isUnit_eval₂_one_of_pow_prime_pow_eq_one {f : ℤ[T;T⁻¹]}
    (hf : IsUnit (eval₂ (RingHom.id ℤ) 1 f)) {p : ℕ} (hp : p.Prime) (m : ℕ) {ζ : Sˣ}
    (hζ : ζ ^ (p ^ m) = 1) :
    eval₂ (Int.castRingHom S) ζ f ≠ 0 :=
  eval₂_ne_zero_of_pow_prime_pow_eq_one hp
    (mt (isUnit_of_dvd_unit · hf) (Nat.prime_iff_prime_int.mp hp).not_isUnit) m hζ

end CyclotomicDivisibility

end LaurentPolynomial

/-! ### Tristram's prime-power nonsingularity and concordance invariance -/

namespace TauCeti.KnotTheory

section CardBound
variable {ι : Type*} [Fintype ι]

/-- For every real square matrix `V` on `ι` and `ω : ℂ`,
`|tristramLevineSignature V ω| ≤ Fintype.card ι`. -/
theorem abs_tristramLevineSignature_le_card (V : Matrix ι ι ℝ) (ω : ℂ) :
    |tristramLevineSignature V ω| ≤ Fintype.card ι := by
  have h := abs_tristramLevineSignature_add_nullity_le_card V ω; omega
end CardBound

section PrimePowerMatrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma det_map_real_sub_transpose_ne_zero_of_int {V : Matrix ι ι ℤ}
    (hdet : (V - Vᵀ).det ≠ 0) :
    (V.map ((↑) : ℤ → ℝ) - (V.map ((↑) : ℤ → ℝ))ᵀ).det ≠ 0 := by
  have hmap : V.map ((↑) : ℤ → ℝ) - (V.map ((↑) : ℤ → ℝ))ᵀ =
      (Int.castRingHom ℝ).mapMatrix (V - Vᵀ) := by ext i j; simp
  rw [hmap, ← RingHom.map_det, Int.coe_castRingHom]
  exact Int.cast_ne_zero.mpr hdet

/-- **Tristram's prime-power Alexander nonvanishing**: if `p` is prime and
`¬ ((p : ℤ) ∣ (V - Vᵀ).det)`, then `alexander V` is nonzero at every `p ^ m`-th root of unity
`ω : Circle` (`m : ℕ`). -/
theorem eval₂_alexander_ne_zero_of_pow_prime_pow_eq_one {V : Matrix ι ι ℤ} {p : ℕ} (hp : p.Prime)
    (hdet : ¬ ((p : ℤ) ∣ (V - Vᵀ).det)) {m : ℕ} {ω : Circle} (hω : ω ^ (p ^ m) = 1) :
    eval₂ (Int.castRingHom ℂ) (Circle.toUnits ω) (alexander V) ≠ 0 := by
  have hu : (Circle.toUnits ω) ^ (p ^ m) = 1 := by rw [← map_pow, hω, map_one]
  exact LaurentPolynomial.eval₂_ne_zero_of_pow_prime_pow_eq_one hp
    (by rwa [eval₂_one_alexander]) m hu

/-- Real-coefficient bridge for `eval₂_alexander_ne_zero_of_pow_prime_pow_eq_one`. -/
theorem eval₂_ofReal_alexander_ne_zero_of_pow_prime_pow_eq_one {V : Matrix ι ι ℤ} {p : ℕ}
    (hp : p.Prime) (hdet : ¬ ((p : ℤ) ∣ (V - Vᵀ).det)) {m : ℕ} {ω : Circle}
    (hω : ω ^ (p ^ m) = 1) :
    eval₂ Complex.ofRealHom (Circle.toUnits ω) (alexander (V.map ((↑) : ℤ → ℝ))) ≠ 0 := by
  have hcast : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  change eval₂ Complex.ofRealHom (Circle.toUnits ω) (alexander (V.map (Int.castRingHom ℝ))) ≠ 0
  rw [eval₂_alexander_map, hcast]
  exact eval₂_alexander_ne_zero_of_pow_prime_pow_eq_one hp hdet hω

/-- **Tristram's prime-power nonsingularity**: if `p` is prime and `¬ ((p : ℤ) ∣ (V - Vᵀ).det)`,
then for every `ω : Circle` with `ω ^ (p ^ m) = 1` and `ω ≠ 1`,
`(tristramLevineForm (V.map (↑)) ω).det ≠ 0`. -/
theorem det_tristramLevineForm_ne_zero_of_pow_prime_pow_eq_one {V : Matrix ι ι ℤ} {p : ℕ}
    (hp : p.Prime) (hdet : ¬ ((p : ℤ) ∣ (V - Vᵀ).det)) {m : ℕ} {ω : Circle}
    (hω : ω ^ (p ^ m) = 1) (hne : ω ≠ 1) :
    (tristramLevineForm (V.map ((↑) : ℤ → ℝ)) (ω : ℂ)).det ≠ 0 := by
  change (tristramLevineForm (V.map (Int.castRingHom ℝ)) (ω : ℂ)).det ≠ 0
  exact (det_tristramLevineForm_int_ne_zero_iff V ω hne).mpr
    (eval₂_alexander_ne_zero_of_pow_prime_pow_eq_one hp hdet hω)

/-- At every nontrivial `p ^ m`-th root of unity `ω ≠ 1` with `¬ ((p : ℤ) ∣ (V - Vᵀ).det)`,
`tristramLevineSignature (V.map (↑)) ω ≡ Fintype.card ι [ZMOD 2]`. -/
theorem tristramLevineSignature_modEq_two_of_pow_prime_pow_eq_one {V : Matrix ι ι ℤ} {p : ℕ}
    (hp : p.Prime) (hdet : ¬ ((p : ℤ) ∣ (V - Vᵀ).det)) {m : ℕ} {ω : Circle}
    (hω : ω ^ (p ^ m) = 1) (hne : ω ≠ 1) :
    tristramLevineSignature (V.map ((↑) : ℤ → ℝ)) (ω : ℂ) ≡ (Fintype.card ι : ℤ) [ZMOD 2] := by
  have hnull : tristramLevineNullity (V.map ((↑) : ℤ → ℝ)) (ω : ℂ) = 0 :=
    (Matrix.nullity_eq_zero_iff_det_ne_zero _).mpr
      (det_tristramLevineForm_ne_zero_of_pow_prime_pow_eq_one hp hdet hω hne)
  simpa [hnull] using tristramLevineSignature_add_nullity_modEq_two (V.map ((↑) : ℤ → ℝ)) (ω : ℂ)

private lemma eventually_tristramLevineSignature_mul_exp_eq_of_pow_prime_pow_eq_one
    {V : Matrix ι ι ℤ} {p : ℕ} (hp : p.Prime) (hdet : ¬ ((p : ℤ) ∣ (V - Vᵀ).det))
    {m : ℕ} {ω : Circle} (hω : ω ^ (p ^ m) = 1) :
    ∀ᶠ t : ℝ in 𝓝 0,
      tristramLevineSignature (V.map ((↑) : ℤ → ℝ)) ↑(ω * Circle.exp t) =
        tristramLevineSignature (V.map ((↑) : ℤ → ℝ)) (ω : ℂ) := by
  by_cases h1 : ω = 1
  · subst h1
    have hdetZ : (V - Vᵀ).det ≠ 0 := fun h0 ↦ hdet (h0 ▸ dvd_zero (p : ℤ))
    filter_upwards [eventually_tristramLevineSignature_circleExp_eq_zero
      (det_map_real_sub_transpose_ne_zero_of_int hdetZ)] with t ht
    simpa only [one_mul, Circle.coe_one, tristramLevineSignature_one] using ht
  · exact eventually_tristramLevineSignature_mul_exp_eq_of_det_ne_zero
      (det_tristramLevineForm_ne_zero_of_pow_prime_pow_eq_one hp hdet hω h1)

/-- Clockwise limit at any `p ^ m`-th root of unity (`m : ℕ`, including `ω = 1`) agrees with
`tristramLevineSignature` whenever `¬ ((p : ℤ) ∣ (V - Vᵀ).det)`. -/
theorem leftLim_tristramLevineSignature_eq_of_pow_prime_pow_eq_one {V : Matrix ι ι ℤ} {p : ℕ}
    (hp : p.Prime) (hdet : ¬ ((p : ℤ) ∣ (V - Vᵀ).det)) {m : ℕ} {ω : Circle}
    (hω : ω ^ (p ^ m) = 1) :
    leftLim (fun t : ℝ ↦ tristramLevineSignature (V.map ((↑) : ℤ → ℝ)) ↑(ω * Circle.exp t)) 0 =
      tristramLevineSignature (V.map ((↑) : ℤ → ℝ)) (ω : ℂ) :=
  leftLim_eq_of_tendsto (tendsto_const_nhds.congr' <|
    ((eventually_tristramLevineSignature_mul_exp_eq_of_pow_prime_pow_eq_one hp hdet hω).filter_mono
      nhdsWithin_le_nhds).mono fun _ h ↦ h.symm)

/-- Counterclockwise limit at any `p ^ m`-th root of unity (`m : ℕ`, including `ω = 1`) agrees with
`tristramLevineSignature` whenever `¬ ((p : ℤ) ∣ (V - Vᵀ).det)`. -/
theorem rightLim_tristramLevineSignature_eq_of_pow_prime_pow_eq_one {V : Matrix ι ι ℤ} {p : ℕ}
    (hp : p.Prime) (hdet : ¬ ((p : ℤ) ∣ (V - Vᵀ).det)) {m : ℕ} {ω : Circle}
    (hω : ω ^ (p ^ m) = 1) :
    rightLim (fun t : ℝ ↦ tristramLevineSignature (V.map ((↑) : ℤ → ℝ)) ↑(ω * Circle.exp t)) 0 =
      tristramLevineSignature (V.map ((↑) : ℤ → ℝ)) (ω : ℂ) :=
  rightLim_eq_of_tendsto (tendsto_const_nhds.congr' <|
    ((eventually_tristramLevineSignature_mul_exp_eq_of_pow_prime_pow_eq_one hp hdet hω).filter_mono
      nhdsWithin_le_nhds).mono fun _ h ↦ h.symm)

/-- **Agreement of averaged and unaveraged Tristram–Levine signatures at prime-power roots**: if
`p` is prime and `¬ ((p : ℤ) ∣ (V - Vᵀ).det)`, then for every `ω : Circle` with `ω ^ (p ^ m) = 1`
(including `ω = 1`), `averagedTristramLevineSignature (V.map (↑)) ω` equals
`tristramLevineSignature (V.map (↑)) ω`. -/
theorem averagedTristramLevineSignature_eq_of_pow_prime_pow_eq_one {V : Matrix ι ι ℤ} {p : ℕ}
    (hp : p.Prime) (hdet : ¬ ((p : ℤ) ∣ (V - Vᵀ).det)) {m : ℕ} {ω : Circle}
    (hω : ω ^ (p ^ m) = 1) :
    averagedTristramLevineSignature (V.map ((↑) : ℤ → ℝ)) ω =
      tristramLevineSignature (V.map ((↑) : ℤ → ℝ)) (ω : ℂ) := by
  rw [averagedTristramLevineSignature_def,
    leftLim_tristramLevineSignature_eq_of_pow_prime_pow_eq_one hp hdet hω,
    rightLim_tristramLevineSignature_eq_of_pow_prime_pow_eq_one hp hdet hω]
  ring

/-- Under `IsUnit (V - Vᵀ).det`, `alexander V` never vanishes at any prime-power root of unity
`ω : Circle` (`ω ^ (p ^ m) = 1`) for any prime `p`. -/
theorem eval₂_alexander_ne_zero_of_isUnit_det_of_pow_prime_pow_eq_one {V : Matrix ι ι ℤ}
    (hdet : IsUnit (V - Vᵀ).det) {p : ℕ} (hp : p.Prime) {m : ℕ} {ω : Circle}
    (hω : ω ^ (p ^ m) = 1) :
    eval₂ (Int.castRingHom ℂ) (Circle.toUnits ω) (alexander V) ≠ 0 :=
  eval₂_alexander_ne_zero_of_pow_prime_pow_eq_one hp
    (mt (isUnit_of_dvd_unit · hdet) (Nat.prime_iff_prime_int.mp hp).not_isUnit) hω

/-- Under `IsUnit (V - Vᵀ).det`, `tristramLevineForm (V.map (↑)) ω` is nonsingular at every
nontrivial prime-power root of unity `ω ≠ 1` for every prime `p`. -/
theorem det_tristramLevineForm_ne_zero_of_isUnit_det_of_pow_prime_pow_eq_one {V : Matrix ι ι ℤ}
    (hdet : IsUnit (V - Vᵀ).det) {p : ℕ} (hp : p.Prime) {m : ℕ} {ω : Circle}
    (hω : ω ^ (p ^ m) = 1) (hne : ω ≠ 1) :
    (tristramLevineForm (V.map ((↑) : ℤ → ℝ)) (ω : ℂ)).det ≠ 0 :=
  det_tristramLevineForm_ne_zero_of_pow_prime_pow_eq_one hp
    (mt (isUnit_of_dvd_unit · hdet) (Nat.prime_iff_prime_int.mp hp).not_isUnit) hω hne

/-- Under `IsUnit (V - Vᵀ).det`, `averagedTristramLevineSignature` agrees with
`tristramLevineSignature` at every prime-power root of unity (including `1`) for every prime `p`. -/
theorem averagedTristramLevineSignature_eq_of_isUnit_det_of_pow_prime_pow_eq_one
    {V : Matrix ι ι ℤ} (hdet : IsUnit (V - Vᵀ).det) {p : ℕ} (hp : p.Prime) {m : ℕ} {ω : Circle}
    (hω : ω ^ (p ^ m) = 1) :
    averagedTristramLevineSignature (V.map ((↑) : ℤ → ℝ)) ω =
      tristramLevineSignature (V.map ((↑) : ℤ → ℝ)) (ω : ℂ) :=
  averagedTristramLevineSignature_eq_of_pow_prime_pow_eq_one hp
    (mt (isUnit_of_dvd_unit · hdet) (Nat.prime_iff_prime_int.mp hp).not_isUnit) hω

/-- **Metabolic vanishing at prime-power roots**: if `V : Matrix ι ι ℤ` is metabolic and
`¬ ((p : ℤ) ∣ (V - Vᵀ).det)`, then `tristramLevineSignature (V.map (↑)) ω = 0` whenever
`ω ^ (p ^ m) = 1`. -/
theorem IsMetabolicSeifertMatrix.tristramLevineSignature_eq_zero_of_pow_prime_pow_eq_one
    {V : Matrix ι ι ℤ} (hV : IsMetabolicSeifertMatrix V) {p : ℕ} (hp : p.Prime)
    (hdet : ¬ ((p : ℤ) ∣ (V - Vᵀ).det)) {m : ℕ} {ω : Circle} (hω : ω ^ (p ^ m) = 1) :
    tristramLevineSignature (V.map ((↑) : ℤ → ℝ)) (ω : ℂ) = 0 := by
  change tristramLevineSignature (V.map (Int.castRingHom ℝ)) (ω : ℂ) = 0
  exact hV.tristramLevineSignature_map_eq_zero ω
    (Or.inr (eval₂_alexander_ne_zero_of_pow_prime_pow_eq_one hp hdet hω))

/-- Unconditional metabolic vanishing at all prime-power roots under `IsUnit (V - Vᵀ).det`. -/
theorem
    IsMetabolicSeifertMatrix.tristramLevineSignature_eq_zero_of_isUnit_det_of_pow_prime_pow_eq_one
    {V : Matrix ι ι ℤ} (hV : IsMetabolicSeifertMatrix V) (hdet : IsUnit (V - Vᵀ).det)
    {p : ℕ} (hp : p.Prime) {m : ℕ} {ω : Circle} (hω : ω ^ (p ^ m) = 1) :
    tristramLevineSignature (V.map ((↑) : ℤ → ℝ)) (ω : ℂ) = 0 :=
  hV.tristramLevineSignature_eq_zero_of_pow_prime_pow_eq_one hp
    (mt (isUnit_of_dvd_unit · hdet) (Nat.prime_iff_prime_int.mp hp).not_isUnit) hω

end PrimePowerMatrix

/-! ### Algebraic sliceness, concordance invariance, and non-torsion -/

namespace IntegralSquareMatrix

/-- **Tristram's prime-power slice obstruction**: if `X : IntegralSquareMatrix` is algebraically
slice and `p` is a prime not dividing `(X.2 - X.2ᵀ).det`, then `tristramLevineSignature` vanishes
at every `ω : Circle` with `ω ^ (p ^ m) = 1`. -/
theorem IsAlgebraicallySlice.tristramLevineSignature_eq_zero_of_pow_prime_pow_eq_one
    {X : IntegralSquareMatrix} (hX : IsAlgebraicallySlice X) {p : ℕ} (hp : p.Prime)
    (hdet : ¬ ((p : ℤ) ∣ (X.2 - X.2ᵀ).det)) {m : ℕ} {ω : Circle} (hω : ω ^ (p ^ m) = 1) :
    tristramLevineSignature (X.2.map ((↑) : ℤ → ℝ)) (ω : ℂ) = 0 := by
  have hdet_ne : (X.2 - X.2ᵀ).det ≠ 0 := fun h0 ↦ hdet (h0 ▸ dvd_zero (p : ℤ))
  have havg := hX.averagedTristramLevineSignature_eq_zero_of_det_ne_zero hdet_ne ω
  rw [averagedTristramLevineSignature_eq_of_pow_prime_pow_eq_one hp hdet hω] at havg
  exact Int.cast_eq_zero.mp havg

/-- Under `IsUnit (X.2 - X.2ᵀ).det`, every algebraically slice `X` has vanishing unaveraged
`tristramLevineSignature` at every prime-power root of unity for every prime `p`. -/
theorem IsAlgebraicallySlice.tristramLevineSignature_eq_zero_of_isUnit_det_of_pow_prime_pow_eq_one
    {X : IntegralSquareMatrix} (hX : IsAlgebraicallySlice X) (hdet : IsUnit (X.2 - X.2ᵀ).det)
    {p : ℕ} (hp : p.Prime) {m : ℕ} {ω : Circle} (hω : ω ^ (p ^ m) = 1) :
    tristramLevineSignature (X.2.map ((↑) : ℤ → ℝ)) (ω : ℂ) = 0 :=
  hX.tristramLevineSignature_eq_zero_of_pow_prime_pow_eq_one hp
    (mt (isUnit_of_dvd_unit · hdet) (Nat.prime_iff_prime_int.mp hp).not_isUnit) hω

/-- **Tristram's prime-power concordance invariance**: if `X` and `Y` are algebraically concordant
and `p` divides neither `(X.2 - X.2ᵀ).det` nor `(Y.2 - Y.2ᵀ).det`, then their unaveraged integer
signatures `tristramLevineSignature` coincide at every `ω : Circle` with `ω ^ (p ^ m) = 1`. -/
theorem AlgebraicallyConcordant.tristramLevineSignature_eq_of_pow_prime_pow_eq_one
    {X Y : IntegralSquareMatrix} (hXY : AlgebraicallyConcordant X Y) {p : ℕ} (hp : p.Prime)
    (hdetX : ¬ ((p : ℤ) ∣ (X.2 - X.2ᵀ).det)) (hdetY : ¬ ((p : ℤ) ∣ (Y.2 - Y.2ᵀ).det))
    {m : ℕ} {ω : Circle} (hω : ω ^ (p ^ m) = 1) :
    tristramLevineSignature (X.2.map ((↑) : ℤ → ℝ)) (ω : ℂ) =
      tristramLevineSignature (Y.2.map ((↑) : ℤ → ℝ)) (ω : ℂ) := by
  have hΔX : alexander X.2 ≠ 0 := fun h0 ↦ hdetX <| by
    rw [← eval₂_one_alexander X.2, h0, map_zero]; exact dvd_zero (p : ℤ)
  have hΔY : alexander Y.2 ≠ 0 := fun h0 ↦ hdetY <| by
    rw [← eval₂_one_alexander Y.2, h0, map_zero]; exact dvd_zero (p : ℤ)
  have havg := hXY.averagedTristramLevineSignature_eq hΔX hΔY ω
  rw [averagedTristramLevineSignature_eq_of_pow_prime_pow_eq_one hp hdetX hω,
    averagedTristramLevineSignature_eq_of_pow_prime_pow_eq_one hp hdetY hω] at havg
  exact Int.cast_injective havg

/-- Unconditional algebraic concordance invariance of `tristramLevineSignature` at all prime-power
roots of unity for matrices with unimodular intersection forms. -/
theorem AlgebraicallyConcordant.tristramLevineSignature_eq_of_isUnit_det_of_pow_prime_pow_eq_one
    {X Y : IntegralSquareMatrix} (hXY : AlgebraicallyConcordant X Y)
    (hdetX : IsUnit (X.2 - X.2ᵀ).det) (hdetY : IsUnit (Y.2 - Y.2ᵀ).det)
    {p : ℕ} (hp : p.Prime) {m : ℕ} {ω : Circle} (hω : ω ^ (p ^ m) = 1) :
    tristramLevineSignature (X.2.map ((↑) : ℤ → ℝ)) (ω : ℂ) =
      tristramLevineSignature (Y.2.map ((↑) : ℤ → ℝ)) (ω : ℂ) :=
  hXY.tristramLevineSignature_eq_of_pow_prime_pow_eq_one hp
    (mt (isUnit_of_dvd_unit · hdetX) (Nat.prime_iff_prime_int.mp hp).not_isUnit)
    (mt (isUnit_of_dvd_unit · hdetY) (Nat.prime_iff_prime_int.mp hp).not_isUnit) hω

/-- Additivity of `tristramLevineSignature` under `IntegralSquareMatrix.orthogonalSum`. -/
@[simp] theorem tristramLevineSignature_orthogonalSum (X Y : IntegralSquareMatrix) (ω : ℂ) :
    tristramLevineSignature ((orthogonalSum X Y).2.map ((↑) : ℤ → ℝ)) ω =
      tristramLevineSignature (X.2.map ((↑) : ℤ → ℝ)) ω +
        tristramLevineSignature (Y.2.map ((↑) : ℤ → ℝ)) ω := by
  rw [map_orthogonalSum_intCast]
  exact (tristramLevineSignature_submatrix_equiv_self finSumFinEquiv _ ω).trans
    (tristramLevineSignature_fromBlocks_zero _ _ ω)

/-- Multiplicativity of `(X.2 - X.2ᵀ).det` under `IntegralSquareMatrix.orthogonalSum`. -/
@[simp] theorem det_sub_transpose_orthogonalSum (X Y : IntegralSquareMatrix) :
    ((orthogonalSum X Y).2 - (orthogonalSum X Y).2ᵀ).det =
      (X.2 - X.2ᵀ).det * (Y.2 - Y.2ᵀ).det := by
  rcases X with ⟨m, V⟩; rcases Y with ⟨n, W⟩
  rw [orthogonalSum_mk]
  have hsub : (Matrix.fromBlocks V 0 0 W).submatrix finSumFinEquiv.symm finSumFinEquiv.symm -
      ((Matrix.fromBlocks V 0 0 W).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)ᵀ =
      (Matrix.fromBlocks (V - Vᵀ) 0 0 (W - Wᵀ)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext k l
    obtain ⟨_ | _, rfl⟩ := finSumFinEquiv.surjective k <;>
      obtain ⟨_ | _, rfl⟩ := finSumFinEquiv.surjective l <;>
      simp [Matrix.sub_apply, Matrix.transpose_apply]
  change ((Matrix.fromBlocks V 0 0 W).submatrix finSumFinEquiv.symm finSumFinEquiv.symm -
    ((Matrix.fromBlocks V 0 0 W).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)ᵀ).det = _
  rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]

/-- Iterated `r`-fold orthogonal block sum `X ⊕ ⋯ ⊕ X` of an `IntegralSquareMatrix`. -/
def orthogonalSumPow (X : IntegralSquareMatrix) : ℕ → IntegralSquareMatrix
  | 0 => ⟨0, 0⟩
  | r + 1 => orthogonalSum X (orthogonalSumPow X r)

/-- Defining recursion formula for `orthogonalSumPow`. -/
theorem orthogonalSumPow_def (X : IntegralSquareMatrix) (r : ℕ) :
    orthogonalSumPow X r = Nat.rec ⟨0, 0⟩ (fun _ acc ↦ orthogonalSum X acc) r := by
  induction r with
  | zero => rfl
  | succ _ ih => exact congrArg (orthogonalSum X) ih

/-- The `0`-fold orthogonal sum `orthogonalSumPow X 0` is the empty `0 × 0` matrix. -/
@[simp, grind =] theorem orthogonalSumPow_zero (X : IntegralSquareMatrix) :
    orthogonalSumPow X 0 = ⟨0, 0⟩ := rfl

/-- Recursive step `orthogonalSumPow X (r + 1) = orthogonalSum X (orthogonalSumPow X r)`. -/
@[simp, grind =] theorem orthogonalSumPow_succ (X : IntegralSquareMatrix) (r : ℕ) :
    orthogonalSumPow X (r + 1) = orthogonalSum X (orthogonalSumPow X r) := rfl

/-- The size of `orthogonalSumPow X r` is `r * X.1`. -/
@[simp, grind =] theorem orthogonalSumPow_fst (X : IntegralSquareMatrix) (r : ℕ) :
    (orthogonalSumPow X r).1 = r * X.1 := by
  induction r with
  | zero => simp
  | succ r ih => simp [ih, Nat.succ_mul, Nat.add_comm]

/-- Linearity of `tristramLevineSignature` on `orthogonalSumPow`. -/
@[simp] theorem tristramLevineSignature_orthogonalSumPow (X : IntegralSquareMatrix) (r : ℕ)
    (ω : ℂ) : tristramLevineSignature ((orthogonalSumPow X r).2.map ((↑) : ℤ → ℝ)) ω =
      (r : ℤ) * tristramLevineSignature (X.2.map ((↑) : ℤ → ℝ)) ω := by
  induction r with
  | zero =>
      have h0 : ((0 : Matrix (Fin 0) (Fin 0) ℤ).map ((↑) : ℤ → ℝ)) = 0 := by
        ext i; exact Fin.elim0 i
      change tristramLevineSignature ((0 : Matrix (Fin 0) (Fin 0) ℤ).map ((↑) : ℤ → ℝ)) ω = _
      rw [h0, tristramLevineSignature_zero_matrix]; simp
  | succ r ih =>
      rw [orthogonalSumPow_succ, tristramLevineSignature_orthogonalSum, ih]; push_cast; ring

/-- Power law for `(X.2 - X.2ᵀ).det` on `orthogonalSumPow`. -/
@[simp] theorem det_sub_transpose_orthogonalSumPow (X : IntegralSquareMatrix) (r : ℕ) :
    ((orthogonalSumPow X r).2 - (orthogonalSumPow X r).2ᵀ).det = (X.2 - X.2ᵀ).det ^ r := by
  induction r with
  | zero => change ((0 : Matrix (Fin 0) (Fin 0) ℤ) - (0 : Matrix (Fin 0) (Fin 0) ℤ)ᵀ).det = _; simp
  | succ r ih => rw [orthogonalSumPow_succ, det_sub_transpose_orthogonalSum, ih, pow_succ']

end IntegralSquareMatrix

/-- **Infinite order of the trefoil in algebraic concordance**: for every `r ≥ 1`, the `r`-fold
orthogonal sum of `(2, trefoilSeifertMatrix)` has Tristram–Levine signature `-2 * r ≠ 0` at `-1`
and is therefore not algebraically slice. -/
theorem not_isAlgebraicallySlice_orthogonalSumPow_trefoilSeifertMatrix {r : ℕ} (hr : 1 ≤ r) :
    ¬ IntegralSquareMatrix.IsAlgebraicallySlice
      (IntegralSquareMatrix.orthogonalSumPow ⟨2, trefoilSeifertMatrix⟩ r) := by
  intro hslice
  have hdet : IsUnit ((IntegralSquareMatrix.orthogonalSumPow ⟨2, trefoilSeifertMatrix⟩ r).2 -
      (IntegralSquareMatrix.orthogonalSumPow ⟨2, trefoilSeifertMatrix⟩ r).2ᵀ).det := by
    simp [det_sub_transpose_trefoilSeifertMatrix]
  have hpow : (-1 : Circle) ^ (2 ^ 1) = 1 := by ext; simp
  have hzero := hslice.tristramLevineSignature_eq_zero_of_isUnit_det_of_pow_prime_pow_eq_one
    hdet Nat.prime_two hpow
  rw [IntegralSquareMatrix.tristramLevineSignature_orthogonalSumPow, Circle.coe_neg,
    Circle.coe_one, tristramLevineSignature_neg_one, signature_trefoilSeifertMatrix] at hzero
  omega

/-! ### Sharpness witnesses at composite order and `p`-divisible determinant -/

section SharpnessWitnesses

/-- The `2 × 2` integer matrix `Matrix.of ![![1, 2], ![-1, 1]]` whose skew-symmetric intersection
form has `3`-divisible determinant `9 = 3²` and whose Alexander polynomial `3 (T + 1 + T⁻¹)`
vanishes at the primitive cube root of unity `e^{2πi/3}`. -/
def threeDivisibleSeifertMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![1, 2], ![-1, 1]]

/-- Defining formula for `threeDivisibleSeifertMatrix`. -/
theorem threeDivisibleSeifertMatrix_def :
    threeDivisibleSeifertMatrix = Matrix.of ![![1, 2], ![-1, 1]] := rfl

/-- Entrywise evaluation formula for `threeDivisibleSeifertMatrix`. -/
@[simp, grind =] theorem threeDivisibleSeifertMatrix_apply (i j : Fin 2) :
    threeDivisibleSeifertMatrix i j = Matrix.of ![![(1 : ℤ), 2], ![-1, 1]] i j := rfl

/-- `threeDivisibleSeifertMatrix` mapped into an arbitrary additive group with one. -/
@[simp] theorem map_threeDivisibleSeifertMatrix {S : Type*} [AddGroupWithOne S] :
    threeDivisibleSeifertMatrix.map ((↑) : ℤ → S) = Matrix.of ![![1, 2], ![-1, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `(threeDivisibleSeifertMatrix - threeDivisibleSeifertMatrixᵀ).det = 9`. -/
theorem det_sub_transpose_threeDivisibleSeifertMatrix :
    (threeDivisibleSeifertMatrix - threeDivisibleSeifertMatrixᵀ).det = 9 := by
  rw [Matrix.det_fin_two]; simp

/-- `3` divides `(threeDivisibleSeifertMatrix - threeDivisibleSeifertMatrixᵀ).det`. -/
theorem three_dvd_det_sub_transpose_threeDivisibleSeifertMatrix :
    (3 : ℤ) ∣ (threeDivisibleSeifertMatrix - threeDivisibleSeifertMatrixᵀ).det := by
  rw [det_sub_transpose_threeDivisibleSeifertMatrix]; decide

/-- `alexander threeDivisibleSeifertMatrix = 3 * (T 1 + 1 + T (-1))`. -/
theorem alexander_threeDivisibleSeifertMatrix :
    alexander threeDivisibleSeifertMatrix = 3 * (T 1 + 1 + T (-1)) := by
  rw [alexander_fin_two]; simp; ring

/-- `Circle.exp (Real.pi / 3)` is a `6`-th root of unity (`6 = 2 * 3` composite). -/
theorem pow_six_exp_pi_div_three : (Circle.exp (Real.pi / 3)) ^ 6 = 1 := by
  rw [← Circle.exp_natCast_mul]; convert Circle.exp_two_pi using 2; ring

/-- `Circle.exp (Real.pi / 3) ≠ 1`. -/
theorem exp_pi_div_three_ne_one : Circle.exp (Real.pi / 3) ≠ 1 :=
  Circle.exp_ne_one_of_pos_of_lt_two_pi (by positivity) (by linarith [Real.pi_pos])

/-- **Composite-order sharpness witness**: although `IsUnit (V_{3₁} - V_{3₁}ᵀ).det`, the trefoil
Alexander polynomial vanishes at the composite `6`-th root of unity `Circle.exp (Real.pi / 3)`. -/
theorem eval₂_alexander_trefoilSeifertMatrix_exp_pi_div_three :
    eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / 3)))
      (alexander trefoilSeifertMatrix) = 0 := by
  rw [alexander_trefoilSeifertMatrix]
  simp only [map_add, map_sub, map_one, eval₂_T, zpow_one, _root_.zpow_neg_one,
    Circle.toUnits_apply, Units.val_mk0, Units.val_inv_eq_inv_val]
  rw [Complex.inv_eq_conj (Circle.exp (Real.pi / 3)).norm_coe]
  linear_combination Circle.exp_pi_div_three_add_conj

/-- At the composite `6`-th root of unity `Circle.exp (Real.pi / 3)`, the trefoil Tristram–Levine
form is singular (`det = 0`). -/
theorem det_tristramLevineForm_trefoilSeifertMatrix_exp_pi_div_three :
    (tristramLevineForm (trefoilSeifertMatrix.map ((↑) : ℤ → ℝ))
      (Circle.exp (Real.pi / 3) : ℂ)).det = 0 := by
  by_contra hne
  exact (det_tristramLevineForm_int_ne_zero_iff trefoilSeifertMatrix
    (Circle.exp (Real.pi / 3)) exp_pi_div_three_ne_one).mp hne
    eval₂_alexander_trefoilSeifertMatrix_exp_pi_div_three

/-- `Circle.exp (2 * Real.pi / 3)` is a cube root of unity (`3 = 3 ^ 1` prime power). -/
theorem pow_three_exp_two_pi_div_three : (Circle.exp (2 * Real.pi / 3)) ^ 3 = 1 := by
  rw [← Circle.exp_natCast_mul]; convert Circle.exp_two_pi using 2; ring

/-- `Circle.exp (2 * Real.pi / 3) ≠ 1`. -/
theorem exp_two_pi_div_three_ne_one : Circle.exp (2 * Real.pi / 3) ≠ 1 :=
  Circle.exp_ne_one_of_pos_of_lt_two_pi (by positivity) (by linarith [Real.pi_pos])

/-- **`p`-divisible determinant sharpness witness**: for `threeDivisibleSeifertMatrix` (`p = 3`
dividing `det(V - Vᵀ) = 9`), `alexander` vanishes at `Circle.exp (2 * Real.pi / 3)`. -/
theorem eval₂_alexander_threeDivisibleSeifertMatrix_exp_two_pi_div_three :
    eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (2 * Real.pi / 3)))
      (alexander threeDivisibleSeifertMatrix) = 0 := by
  rw [alexander_threeDivisibleSeifertMatrix]
  simp only [map_mul, map_ofNat, map_add, map_one, eval₂_T, zpow_one, _root_.zpow_neg_one,
    Circle.toUnits_apply, Units.val_mk0, Units.val_inv_eq_inv_val]
  rw [Complex.inv_eq_conj (Circle.exp (2 * Real.pi / 3)).norm_coe]
  linear_combination 3 * Circle.exp_two_pi_div_three_add_conj

/-- At `Circle.exp (2 * Real.pi / 3)`, the Tristram–Levine form of `threeDivisibleSeifertMatrix`
is singular (`det = 0`). -/
theorem det_tristramLevineForm_threeDivisibleSeifertMatrix_exp_two_pi_div_three :
    (tristramLevineForm (threeDivisibleSeifertMatrix.map ((↑) : ℤ → ℝ))
      (Circle.exp (2 * Real.pi / 3) : ℂ)).det = 0 := by
  by_contra hne
  exact (det_tristramLevineForm_int_ne_zero_iff threeDivisibleSeifertMatrix
    (Circle.exp (2 * Real.pi / 3)) exp_two_pi_div_three_ne_one).mp hne
    eval₂_alexander_threeDivisibleSeifertMatrix_exp_two_pi_div_three

end SharpnessWitnesses

end TauCeti.KnotTheory
