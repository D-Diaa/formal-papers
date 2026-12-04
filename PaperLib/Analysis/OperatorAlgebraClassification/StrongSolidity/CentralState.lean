module

public import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.TracialExpectation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Order.Zorn

/-!
# Central States from Injectivity on Tracial Group von Neumann Algebras

Construction (under standard Lean axioms) of a tracial central state on $\mathcal{B}(\ell^2(G))$
from
injectivity of a
von Neumann subalgebra $Q \le L(G)$ (`VonNeumannAlgebra.exists_centralState_of_isInjective`),
together with Hilbert-space operator positivity, Cauchy–Schwarz, and diagonal $\ell^2$-operator
helpers.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ENNReal
open TauCeti

namespace VonNeumannAlgebra

section OperatorPositivityHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If $0 \le S \le c \cdot 1$ on a Hilbert space, then $\|S\| \le c$. -/
theorem opNorm_le_of_nonneg_of_le_smul_one {S : H →L[ℂ] H} {c : ℝ} (hc : 0 ≤ c)
    (hS0 : 0 ≤ S) (hSc : 0 ≤ (c : ℂ) • (1 : H →L[ℂ] H) - S) : ‖S‖ ≤ c := by
  let R := cfc (Real.sqrt : ℝ → ℝ) S
  have hR_pos : 0 ≤ R := cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hR_sa : star R = R := (ContinuousLinearMap.nonneg_iff_isPositive.mp hR_pos).isSelfAdjoint
  have hR_sq : R * R = S := by
    rw [← cfc_mul (f := Real.sqrt) (g := Real.sqrt) (a := S)]
    rw [cfc_congr (fun x hx ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hS0 hx)),
      cfc_id' ℝ S]
  have hdiff_pos := ContinuousLinearMap.nonneg_iff_isPositive.mp hSc
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun ξ ↦ ?_
  by_cases h0 : ‖S ξ‖ = 0
  · rw [h0]; exact mul_nonneg hc (norm_nonneg ξ)
  have hpos_norm : 0 < ‖S ξ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  have h1 : ⟪R ξ, S (R ξ)⟫_ℂ = ((‖S ξ‖ ^ 2 : ℝ) : ℂ) := by
    calc ⟪R ξ, S (R ξ)⟫_ℂ = ⟪R ξ, (R * R) (R ξ)⟫_ℂ := by rw [hR_sq]
      _ = ⟪(star R) (R ξ), R (R ξ)⟫_ℂ := by
            rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪S ξ, S ξ⟫_ℂ := by rw [hR_sa, ← mul_apply_eq_comp, hR_sq]
      _ = ((‖S ξ‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
  have h2 : ⟪R ξ, R ξ⟫_ℂ = ⟪ξ, S ξ⟫_ℂ := by
    calc ⟪R ξ, R ξ⟫_ℂ = ⟪ξ, (star R) (R ξ)⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪ξ, S ξ⟫_ℂ := by rw [hR_sa, ← mul_apply_eq_comp, hR_sq]
  have h3 : 0 ≤ ⟪R ξ, ((c : ℂ) • (1 : H →L[ℂ] H) - S) (R ξ)⟫_ℂ :=
    hdiff_pos.inner_nonneg_right (R ξ)
  have h4 : ‖S ξ‖ ^ 2 ≤ c * (⟪ξ, S ξ⟫_ℂ).re := by
    have hre : 0 ≤ (⟪R ξ, ((c : ℂ) • (1 : H →L[ℂ] H) - S) (R ξ)⟫_ℂ).re :=
      (Complex.le_def.mp h3).1
    have hsimp : ⟪R ξ, ((c : ℂ) • (1 : H →L[ℂ] H) - S) (R ξ)⟫_ℂ =
        (c : ℂ) * ⟪ξ, S ξ⟫_ℂ - ((‖S ξ‖ ^ 2 : ℝ) : ℂ) := by
      rw [sub_apply, inner_sub_right, smul_apply, one_apply_eq_self, inner_smul_right, h2, h1]
    rw [hsimp, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.ofReal_re] at hre
    linarith
  have h5 : (⟪ξ, S ξ⟫_ℂ).re ≤ ‖ξ‖ * ‖S ξ‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm ξ (S ξ))
  have h6 : ‖S ξ‖ ^ 2 ≤ c * (‖ξ‖ * ‖S ξ‖) :=
    h4.trans (mul_le_mul_of_nonneg_left h5 hc)
  nlinarith

/-- For self-adjoint $S$, $\|S\| \cdot 1 - S \ge 0$. -/
theorem selfAdjoint_opNorm_smul_one_sub_nonneg {S : H →L[ℂ] H} (hS : star S = S) :
    0 ≤ (‖S‖ : ℂ) • (1 : H →L[ℂ] H) - S := by
  have hsym : S.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪((‖S‖ : ℂ) • (1 : H →L[ℂ] H) - S) x, y⟫_ℂ =
      ⟪x, ((‖S‖ : ℂ) • (1 : H →L[ℂ] H) - S) y⟫_ℂ
    simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have hxy : ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ := hsym x y
    rw [hxy]
  · change 0 ≤ ⟪((‖S‖ : ℂ) • (1 : H →L[ℂ] H) - S) x, x⟫_ℂ
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
      Complex.conj_ofReal]
    have him : (⟪S x, x⟫_ℂ).im = 0 := by
      have hconj : starRingEnd ℂ ⟪S x, x⟫_ℂ = ⟪S x, x⟫_ℂ := by
        rw [inner_conj_symm]
        exact (hsym x x).symm
      exact Complex.conj_eq_iff_im.mp hconj
    have hre_bound : (⟪S x, x⟫_ℂ).re ≤ ‖S‖ * ‖x‖ ^ 2 := by
      calc (⟪S x, x⟫_ℂ).re ≤ ‖⟪S x, x⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖S x‖ * ‖x‖ := norm_inner_le_norm (S x) x
        _ ≤ (‖S‖ * ‖x‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (S.le_opNorm x) (norm_nonneg x)
        _ = ‖S‖ * ‖x‖ ^ 2 := by ring
    have hxx : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
    rw [hxx, ← Complex.ofReal_mul, Complex.le_def]
    refine ⟨?_, ?_⟩
    · simp only [Complex.zero_re, Complex.sub_re, Complex.ofReal_re]
      linarith
    · simp only [Complex.zero_im, Complex.sub_im, Complex.ofReal_im, him, sub_self]

/-- Every bounded operator decomposes as $T = (T_1 - T_2) + i(T_3 - T_4)$ with
$0 \le T_k$ and $\|T_k\| \le \|T\|$. -/
theorem exists_decomp_four_nonneg (T : H →L[ℂ] H) :
    ∃ T₁ T₂ T₃ T₄ : H →L[ℂ] H,
      0 ≤ T₁ ∧ 0 ≤ T₂ ∧ 0 ≤ T₃ ∧ 0 ≤ T₄ ∧
      ‖T₁‖ ≤ ‖T‖ ∧ ‖T₂‖ ≤ ‖T‖ ∧
      ‖T₃‖ ≤ ‖T‖ ∧ ‖T₄‖ ≤ ‖T‖ ∧
      T = T₁ - T₂ + Complex.I • (T₃ - T₄) := by
  let A : H →L[ℂ] H := ((2 : ℂ)⁻¹) • (T + star T)
  let B : H →L[ℂ] H := (-(Complex.I * (2 : ℂ)⁻¹)) • (T - star T)
  have hA_sa : star A = A := by
    simp only [A, star_smul, star_add, star_star, add_comm]
    congr 1; simp
  have hB_sa : star B = B := by
    simp only [B, star_smul, star_sub, star_star, star_neg, star_mul, Complex.star_def,
      Complex.conj_I, map_inv₀, map_ofNat]
    rw [← neg_sub T (star T), smul_neg, ← neg_smul]
    congr 1; ring
  have hA_norm : ‖A‖ ≤ ‖T‖ := by
    calc ‖A‖ = ‖(2 : ℂ)⁻¹‖ * ‖T + star T‖ := norm_smul _ _
      _ ≤ (2 : ℝ)⁻¹ * (‖T‖ + ‖star T‖) := by
          gcongr
          · simp
          · exact norm_add_le T (star T)
      _ = ‖T‖ := by rw [norm_star]; ring
  have hB_norm : ‖B‖ ≤ ‖T‖ := by
    calc ‖B‖ = ‖-(Complex.I * (2 : ℂ)⁻¹)‖ * ‖T - star T‖ := norm_smul _ _
      _ ≤ (2 : ℝ)⁻¹ * (‖T‖ + ‖star T‖) := by
          gcongr
          · simp
          · exact norm_sub_le T (star T)
      _ = ‖T‖ := by rw [norm_star]; ring
  let T₁ : H →L[ℂ] H := ((2 : ℂ)⁻¹) • ((‖A‖ : ℂ) • (1 : H →L[ℂ] H) + A)
  let T₂ : H →L[ℂ] H := ((2 : ℂ)⁻¹) • ((‖A‖ : ℂ) • (1 : H →L[ℂ] H) - A)
  let T₃ : H →L[ℂ] H := ((2 : ℂ)⁻¹) • ((‖B‖ : ℂ) • (1 : H →L[ℂ] H) + B)
  let T₄ : H →L[ℂ] H := ((2 : ℂ)⁻¹) • ((‖B‖ : ℂ) • (1 : H →L[ℂ] H) - B)
  have hhalf_nonneg : (0 : ℂ) ≤ (2 : ℂ)⁻¹ := by
    rw [Complex.le_def]; simp
  have hsmul_pos : ∀ {X : H →L[ℂ] H},
      0 ≤ X → 0 ≤ ((2 : ℂ)⁻¹) • X := fun {X} hX ↦ by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    have hXp := ContinuousLinearMap.nonneg_iff_isPositive.mp hX
    have hconj2 : starRingEnd ℂ ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [map_inv₀, map_ofNat]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · change ⟪(((2 : ℂ)⁻¹) • X) x, y⟫_ℂ = ⟪x, (((2 : ℂ)⁻¹) • X) y⟫_ℂ
      rw [smul_apply, smul_apply, inner_smul_left, inner_smul_right, hconj2]
      have hxy : ⟪X x, y⟫_ℂ = ⟪x, X y⟫_ℂ := hXp.isSymmetric x y
      rw [hxy]
    · change 0 ≤ ⟪(((2 : ℂ)⁻¹) • X) x, x⟫_ℂ
      rw [smul_apply, inner_smul_left, hconj2]
      exact mul_nonneg hhalf_nonneg (hXp.inner_nonneg_left x)
  have hpos_add : ∀ {S : H →L[ℂ] H}, star S = S →
      0 ≤ (‖S‖ : ℂ) • (1 : H →L[ℂ] H) + S := by
    intro S hS
    have h := selfAdjoint_opNorm_smul_one_sub_nonneg (S := -S) (by rw [star_neg, hS])
    simpa [norm_neg, sub_neg_eq_add] using h
  have hnorm_half : ∀ {S : H →L[ℂ] H},
      ‖((2 : ℂ)⁻¹) • ((‖S‖ : ℂ) • (1 : H →L[ℂ] H) + S)‖ ≤ ‖S‖ ∧
      ‖((2 : ℂ)⁻¹) • ((‖S‖ : ℂ) • (1 : H →L[ℂ] H) - S)‖ ≤ ‖S‖ := by
    intro S
    have h1_le : ‖(1 : H →L[ℂ] H)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    have h1 : ‖(‖S‖ : ℂ) • (1 : H →L[ℂ] H)‖ ≤ ‖S‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg S)]
      exact mul_le_of_le_one_right (norm_nonneg S) h1_le
    constructor
    · calc ‖((2 : ℂ)⁻¹) • ((‖S‖ : ℂ) • (1 : H →L[ℂ] H) + S)‖
          = (2 : ℝ)⁻¹ * ‖(‖S‖ : ℂ) • (1 : H →L[ℂ] H) + S‖ := by
              rw [norm_smul]; simp
        _ ≤ (2 : ℝ)⁻¹ * (‖S‖ + ‖S‖) := by
              gcongr; exact (norm_add_le _ _).trans (add_le_add h1 le_rfl)
        _ = ‖S‖ := by ring
    · calc ‖((2 : ℂ)⁻¹) • ((‖S‖ : ℂ) • (1 : H →L[ℂ] H) - S)‖
          = (2 : ℝ)⁻¹ * ‖(‖S‖ : ℂ) • (1 : H →L[ℂ] H) - S‖ := by
              rw [norm_smul]; simp
        _ ≤ (2 : ℝ)⁻¹ * (‖S‖ + ‖S‖) := by
              gcongr; exact (norm_sub_le _ _).trans (add_le_add h1 le_rfl)
        _ = ‖S‖ := by ring
  refine ⟨T₁, T₂, T₃, T₄,
    hsmul_pos (hpos_add hA_sa), hsmul_pos (selfAdjoint_opNorm_smul_one_sub_nonneg hA_sa),
    hsmul_pos (hpos_add hB_sa), hsmul_pos (selfAdjoint_opNorm_smul_one_sub_nonneg hB_sa),
    (hnorm_half (S := A)).1.trans hA_norm, (hnorm_half (S := A)).2.trans hA_norm,
    (hnorm_half (S := B)).1.trans hB_norm, (hnorm_half (S := B)).2.trans hB_norm, ?_⟩
  have h12 : T₁ - T₂ = A := by
    ext x
    simp only [T₁, T₂, sub_apply, smul_apply, add_apply, one_apply_eq_self]
    module
  have h34 : T₃ - T₄ = B := by
    ext x
    simp only [T₃, T₄, sub_apply, smul_apply, add_apply, one_apply_eq_self]
    module
  rw [h12, h34]
  ext x
  simp only [A, B, add_apply, sub_apply, smul_apply, smul_add, smul_sub, smul_smul]
  have hI : Complex.I * -(Complex.I * (2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
  rw [hI]
  module

/-- Conjugation by any bounded operator preserves positivity: $0 \le T \implies 0 \le a^* T a$. -/
theorem star_mul_mul_nonneg {T a : H →L[ℂ] H} (hT : 0 ≤ T) : 0 ≤ star a * T * a := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  have hTp := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪(star a * T * a) x, y⟫_ℂ = ⟪x, (star a * T * a) y⟫_ℂ
    simp only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    exact hTp.isSymmetric (a x) (a y)
  · change 0 ≤ ⟪(star a * T * a) x, x⟫_ℂ
    simp only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
    exact hTp.inner_nonneg_left (a x)

/-- Hermitian symmetry for positive linear functionals on $\mathcal{B}(H)$. -/
theorem posLinear_conj_symm {Φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
    (hpos : ∀ T : H →L[ℂ] H, 0 ≤ T → 0 ≤ Φ T) (X Y : H →L[ℂ] H) :
    Φ (star Y * X) = star (Φ (star X * Y)) := by
  have him_zero : ∀ Z : H →L[ℂ] H, (Φ (star Z * Z)).im = 0 := fun Z ↦
    (Complex.le_def.mp (hpos _ (star_mul_self_nonneg Z))).2.symm
  have h1 := him_zero (X + Y)
  have h2 := him_zero (X + Complex.I • Y)
  have hX := him_zero X
  have hY := him_zero Y
  have hexp1 : Φ (star (X + Y) * (X + Y)) =
      Φ (star X * X) + Φ (star X * Y) + Φ (star Y * X) + Φ (star Y * Y) := by
    rw [star_add, add_mul, mul_add, mul_add, map_add, map_add, map_add]; ring
  have hexp2 : Φ (star (X + Complex.I • Y) * (X + Complex.I • Y)) =
      Φ (star X * X) + Complex.I * Φ (star X * Y) - Complex.I * Φ (star Y * X) +
        Φ (star Y * Y) := by
    rw [star_add, star_smul, Complex.star_def, Complex.conj_I, add_mul, mul_add, mul_add,
      mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
      neg_mul, Complex.I_mul_I, neg_neg, one_smul, map_add, map_add, map_add,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hexp1] at h1; rw [hexp2] at h2
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add, hX, hY, add_zero] at h1 h2
  apply Complex.ext
  · simp only [Complex.star_def, Complex.conj_re]; linarith
  · simp only [Complex.star_def, Complex.conj_im]; linarith

/-- Cauchy–Schwarz inequality for positive linear functionals on $\mathcal{B}(H)$. -/
theorem posLinear_cauchy_schwarz {Φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
    (hpos : ∀ T : H →L[ℂ] H, 0 ≤ T → 0 ≤ Φ T) (X Y : H →L[ℂ] H) :
    ‖Φ (star X * Y)‖ ^ 2 ≤ (Φ (star X * X)).re * (Φ (star Y * Y)).re := by
  have hre : ∀ Z : H →L[ℂ] H, 0 ≤ (Φ (star Z * Z)).re := fun Z ↦
    (Complex.le_def.mp (hpos _ (star_mul_self_nonneg Z))).1
  have him : ∀ Z : H →L[ℂ] H, (Φ (star Z * Z)).im = 0 := fun Z ↦
    (Complex.le_def.mp (hpos _ (star_mul_self_nonneg Z))).2.symm
  have hquad : ∀ c : ℂ, 0 ≤ (Φ (star X * X)).re + 2 * (c * Φ (star X * Y)).re +
      ‖c‖ ^ 2 * (Φ (star Y * Y)).re := fun c ↦ by
    have h0 := hre (X + c • Y)
    have hexp : Φ (star (X + c • Y) * (X + c • Y)) =
        Φ (star X * X) + (c * Φ (star X * Y) + star c * star (Φ (star X * Y))) +
          (star c * c) * Φ (star Y * Y) := by
      rw [star_add, star_smul, add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, smul_smul, map_add, map_add, map_add,
        map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        posLinear_conj_symm hpos X Y]
      ring
    rw [hexp] at h0
    have hsc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hsum_conj : (c * Φ (star X * Y) + star c * star (Φ (star X * Y))).re =
        2 * (c * Φ (star X * Y)).re := by
      rw [Complex.add_re, ← star_mul', Complex.star_def, Complex.conj_re]; ring
    have hterm3 : (((‖c‖ ^ 2 : ℝ) : ℂ) * Φ (star Y * Y)).re =
        ‖c‖ ^ 2 * (Φ (star Y * Y)).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hsc, Complex.add_re, Complex.add_re, hsum_conj, hterm3] at h0
    exact h0
  set a := (Φ (star X * X)).re
  set b := (Φ (star Y * Y)).re
  set z := Φ (star X * Y)
  have hb0 : 0 ≤ b := hre Y
  by_cases hzb : z = 0
  · rw [hzb, norm_zero, zero_pow two_ne_zero]; exact mul_nonneg (hre X) hb0
  by_cases hb : b = 0
  · exfalso
    have hq := hquad (((-(a + 1) / ‖z‖ ^ 2 : ℝ) : ℂ) * star z)
    rw [hb, mul_zero, add_zero] at hq
    have hz_pos : (0 : ℝ) < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzb)
    have hcz : (((( -(a + 1) / ‖z‖ ^ 2 : ℝ) : ℂ) * star z) * z).re = -(a + 1) := by
      rw [mul_assoc, Complex.star_def, mul_comm (starRingEnd ℂ z) z, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
      field_simp [hz_pos.ne']
    rw [hcz] at hq
    linarith [hre X]
  · have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb)
    let r : ℝ := -(1 / b)
    have hq := hquad ((r : ℂ) * star z)
    have hcz : (((r : ℂ) * star z) * z).re = -(‖z‖ ^ 2 / b) := by
      rw [mul_assoc, Complex.star_def, mul_comm (starRingEnd ℂ z) z, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
      simp only [r]; ring
    have hcnorm : ‖((r : ℂ) * star z)‖ ^ 2 = ‖z‖ ^ 2 / b ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos (one_div_pos.mpr hb_pos), norm_star, mul_pow, one_div, inv_pow,
        div_eq_mul_inv, mul_comm]
    rw [hcz, hcnorm] at hq
    have hmul : 0 ≤ b * (a + 2 * -(‖z‖ ^ 2 / b) + ‖z‖ ^ 2 / b ^ 2 * b) :=
      mul_nonneg hb_pos.le hq
    have hsimp :
        b * (a + 2 * -(‖z‖ ^ 2 / b) + ‖z‖ ^ 2 / b ^ 2 * b) = a * b - ‖z‖ ^ 2 := by
      field_simp [hb_pos.ne']; ring
    linarith

/-- For $0 \le T$ and a positive linear functional $\Phi$,
$\mathrm{Re}\,\Phi(a^* T a) \le \|T\| \cdot \mathrm{Re}\,\Phi(a^* a)$. -/
theorem posLinear_re_conj_le {Φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
    (hpos : ∀ T : H →L[ℂ] H, 0 ≤ T → 0 ≤ Φ T) {T : H →L[ℂ] H} (hT : 0 ≤ T)
    (a : H →L[ℂ] H) :
    (Φ (star a * T * a)).re ≤ ‖T‖ * (Φ (star a * a)).re := by
  have hTsa : star T = T := (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).isSelfAdjoint
  have hdiff : 0 ≤ star a * ((‖T‖ : ℂ) • (1 : H →L[ℂ] H) - T) * a :=
    star_mul_mul_nonneg (selfAdjoint_opNorm_smul_one_sub_nonneg hTsa)
  have h0 : 0 ≤ (Φ (star a * ((‖T‖ : ℂ) • (1 : H →L[ℂ] H) - T) * a)).re :=
    (Complex.le_def.mp (hpos _ hdiff)).1
  have hexp : Φ (star a * ((‖T‖ : ℂ) • (1 : H →L[ℂ] H) - T) * a) =
      (‖T‖ : ℂ) * Φ (star a * a) - Φ (star a * T * a) := by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, map_sub, map_smul, smul_eq_mul]
  rw [hexp, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at h0
  linarith

end OperatorPositivityHelpers

section DiagonalLpOperator

variable {ι : Type*} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

lemma memℓp_diagLpOp (S : K →L[ℂ] K) (f : lp (fun _ : ι ↦ K) 2) :
    Memℓp (fun i ↦ S (f i)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  have hf := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  rw [h2] at hf
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
    (hf.mul_left (‖S‖ ^ 2))
  have hle : ‖S (f i)‖ ≤ ‖S‖ * ‖f i‖ := S.le_opNorm (f i)
  calc ‖S (f i)‖ ^ (2 : ℝ) = ‖S (f i)‖ ^ (2 : ℕ) := Real.rpow_two _
    _ ≤ (‖S‖ * ‖f i‖) ^ (2 : ℕ) := by gcongr
    _ = ‖S‖ ^ 2 * ‖f i‖ ^ (2 : ℝ) := by rw [mul_pow, Real.rpow_two]

/-- Coordinatewise diagonal operator $S \otimes 1$ on $\ell^2(\iota, K)$. -/
noncomputable def diagLpOp (S : K →L[ℂ] K) :
    lp (fun _ : ι ↦ K) 2 →L[ℂ] lp (fun _ : ι ↦ K) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun i ↦ S (f i), memℓp_diagLpOp S f⟩
      map_add' := fun f g ↦ by ext i; exact map_add S (f i) (g i)
      map_smul' := fun c f ↦ by ext i; exact map_smul S c (f i) }
    ‖S‖ fun f ↦ by
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      let g : lp (fun _ : ι ↦ K) 2 := ⟨fun i ↦ S (f i), memℓp_diagLpOp S f⟩
      change ‖g‖ ≤ ‖S‖ * ‖f‖
      have hsq : ‖g‖ ^ 2 ≤ (‖S‖ * ‖f‖) ^ 2 := by
        have hg_sum := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g
        have hf_sum := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
        rw [h2] at hg_sum hf_sum
        have hgs : Summable fun i ↦ ‖g i‖ ^ (2 : ℝ) := by
          simpa [h2] using (lp.memℓp g).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        have hfs : Summable fun i ↦ ‖f i‖ ^ (2 : ℝ) := by
          simpa [h2] using (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        have hle :
            ∑' i, ‖g i‖ ^ (2 : ℝ) ≤ ∑' i, (‖S‖ ^ 2 * ‖f i‖ ^ (2 : ℝ)) :=
          hgs.tsum_le_tsum (fun i ↦ by
            calc ‖g i‖ ^ (2 : ℝ) = ‖S (f i)‖ ^ (2 : ℕ) := Real.rpow_two _
              _ ≤ (‖S‖ * ‖f i‖) ^ (2 : ℕ) := by gcongr; exact S.le_opNorm _
              _ = ‖S‖ ^ 2 * ‖f i‖ ^ (2 : ℝ) := by rw [mul_pow, Real.rpow_two])
            (hfs.mul_left _)
        rw [tsum_mul_left] at hle
        calc ‖g‖ ^ (2 : ℕ) = ‖g‖ ^ (2 : ℝ) := (Real.rpow_two _).symm
          _ = ∑' i, ‖g i‖ ^ (2 : ℝ) := hg_sum
          _ ≤ ‖S‖ ^ 2 * ∑' i, ‖f i‖ ^ (2 : ℝ) := hle
          _ = ‖S‖ ^ 2 * ‖f‖ ^ (2 : ℝ) := by rw [hf_sum]
          _ = (‖S‖ * ‖f‖) ^ 2 := by rw [Real.rpow_two, mul_pow]
      nlinarith [norm_nonneg g, mul_nonneg (norm_nonneg S) (norm_nonneg f)]

@[simp] theorem diagLpOp_apply (S : K →L[ℂ] K) (f : lp (fun _ : ι ↦ K) 2) (i : ι) :
    diagLpOp S f i = S (f i) := rfl

@[simp] theorem diagLpOp_one : diagLpOp (ι := ι) (1 : K →L[ℂ] K) = 1 := by
  ext f i; rfl

theorem diagLpOp_add (S T : K →L[ℂ] K) :
    diagLpOp (ι := ι) (S + T) = diagLpOp S + diagLpOp T := by
  ext f i; rfl

theorem diagLpOp_smul (c : ℂ) (S : K →L[ℂ] K) :
    diagLpOp (ι := ι) (c • S) = c • diagLpOp S := by
  ext f i; rfl

theorem diagLpOp_mul (S T : K →L[ℂ] K) :
    diagLpOp (ι := ι) (S * T) = diagLpOp S * diagLpOp T := by
  ext f i; rfl

theorem diagLpOp_star [CompleteSpace K] (S : K →L[ℂ] K) :
    star (diagLpOp (ι := ι) S) = diagLpOp (star S) := by
  ext1 f; apply ext_inner_left ℂ; intro g
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1; funext i
  change ⟪S (g i), f i⟫_ℂ = ⟪g i, (star S) (f i)⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem diagLpOp_nonneg [CompleteSpace K] {S : K →L[ℂ] K} (hS : 0 ≤ S) :
    0 ≤ diagLpOp (ι := ι) S := by
  let R := cfc (Real.sqrt : ℝ → ℝ) S
  have hR_sa : star R = R :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _)).isSelfAdjoint
  have hR_sq : R * R = S := by
    rw [← cfc_mul (f := Real.sqrt) (g := Real.sqrt) (a := S)]
    rw [cfc_congr (fun x hx ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hS hx)),
      cfc_id' ℝ S]
  have hsq : diagLpOp (ι := ι) S = star (diagLpOp (ι := ι) R) * diagLpOp (ι := ι) R := by
    rw [diagLpOp_star, hR_sa, ← diagLpOp_mul, hR_sq]
  rw [hsq]
  exact star_mul_self_nonneg _

end DiagonalLpOperator

section InjectiveToCentralState

variable {G : Type*} [Group G]

private lemma subL2Left_adjoint {Q : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)} (a : Q) :
    (subL2Left a).adjoint = subL2Left (star a) := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  ext1 ξ; apply ext_inner_left ℂ; intro η
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  change ⟪a.1 η.1, ξ.1⟫_ℂ = ⟪η.1, (star a.1) ξ.1⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private lemma exists_sqrt_abs_equiv
    {Q : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (T : subL2 Q →L[ℂ] lp (fun _ : G ↦ ℂ) 2)
    (hT_equiv : ∀ a : Q, ∀ ζ : subL2 Q, T (subL2Left a ζ) = a.1 (T ζ)) :
    ∃ B : subL2 Q →L[ℂ] subL2 Q,
      (∀ a : Q, B * subL2Left a = subL2Left a * B) ∧
      (∀ ζ : subL2 Q, ‖T ζ‖ = ‖B ζ‖) := by
  let A : subL2 Q →L[ℂ] subL2 Q := T.adjoint.comp T
  have hA_pos : 0 ≤ A := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
    · change ⟪T.adjoint (T u), v⟫_ℂ = ⟪u, T.adjoint (T v)⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    · change 0 ≤ ⟪T.adjoint (T u), u⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_left]
      have h1pos : (1 : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2).IsPositive :=
        ContinuousLinearMap.nonneg_iff_isPositive.mp zero_le_one
      exact h1pos.inner_nonneg_left (T u)
  have hA_comm : ∀ a : Q, A * subL2Left a = subL2Left a * A := fun a ↦ by
    ext1 u; apply ext_inner_left ℂ; intro v
    calc ⟪v, (A * subL2Left a) u⟫_ℂ
        = ⟪v, T.adjoint (T (subL2Left a u))⟫_ℂ := rfl
      _ = ⟪T v, T (subL2Left a u)⟫_ℂ :=
            ContinuousLinearMap.adjoint_inner_right T v (T (subL2Left a u))
      _ = ⟪T v, a.1 (T u)⟫_ℂ := by rw [hT_equiv a u]
      _ = ⟪a.1.adjoint (T v), T u⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left a.1 (T u) (T v)).symm
      _ = ⟪(star a).1 (T v), T u⟫_ℂ := by
            change ⟪a.1.adjoint (T v), T u⟫_ℂ = ⟪(star a.1) (T v), T u⟫_ℂ
            rw [← ContinuousLinearMap.star_eq_adjoint a.1]
      _ = ⟪T (subL2Left (star a) v), T u⟫_ℂ := by rw [← hT_equiv (star a) v]
      _ = ⟪subL2Left (star a) v, T.adjoint (T u)⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_right T (subL2Left (star a) v) (T u)).symm
      _ = ⟪(subL2Left a).adjoint v, A u⟫_ℂ := by rw [subL2Left_adjoint]; rfl
      _ = ⟪v, subL2Left a (A u)⟫_ℂ :=
            ContinuousLinearMap.adjoint_inner_left (subL2Left a) (A u) v
      _ = ⟪v, (subL2Left a * A) u⟫_ℂ := rfl
  let B : subL2 Q →L[ℂ] subL2 Q := cfc (Real.sqrt : ℝ → ℝ) A
  have hB_pos : 0 ≤ B := cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hB_sa : star B = B := (ContinuousLinearMap.nonneg_iff_isPositive.mp hB_pos).isSelfAdjoint
  have hB_sq : B * B = A := by
    rw [← cfc_mul (f := Real.sqrt) (g := Real.sqrt) (a := A)]
    rw [cfc_congr (fun t ht ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hA_pos ht)),
      cfc_id' ℝ A]
  refine ⟨B, fun a ↦ Commute.cfc_real (hA_comm a) Real.sqrt, fun ζ ↦ ?_⟩
  have h1 : ((‖T ζ‖ ^ 2 : ℝ) : ℂ) = ⟪T ζ, T ζ⟫_ℂ := by
    rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
  have h2 : ((‖B ζ‖ ^ 2 : ℝ) : ℂ) = ⟪B ζ, B ζ⟫_ℂ := by
    rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
  have hBA : star B * B = A := by rw [hB_sa, hB_sq]
  have h3 : ⟪T ζ, T ζ⟫_ℂ = ⟪B ζ, B ζ⟫_ℂ := by
    calc ⟪T ζ, T ζ⟫_ℂ
        = ⟪ζ, A ζ⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right T ζ (T ζ)).symm
      _ = ⟪ζ, (star B * B) ζ⟫_ℂ := by rw [hBA]
      _ = ⟪ζ, B.adjoint (B ζ)⟫_ℂ := by
            rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint B]
      _ = ⟪B ζ, B ζ⟫_ℂ := ContinuousLinearMap.adjoint_inner_right B ζ (B ζ)
  have hsq : ‖T ζ‖ ^ 2 = ‖B ζ‖ ^ 2 := Complex.ofReal_injective (by rw [h1, h2, h3])
  nlinarith [norm_nonneg (T ζ), norm_nonneg (B ζ)]

private lemma polar_equiv_partialIso
    {Q : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    {K : Submodule ℂ (lp (fun _ : G ↦ ℂ) 2)}
    (hK_closed : IsClosed (K : Set (lp (fun _ : G ↦ ℂ) 2)))
    (T : subL2 Q →L[ℂ] lp (fun _ : G ↦ ℂ) 2) (hT_ne : T ≠ 0)
    (hT_equiv : ∀ a : Q, ∀ ζ : subL2 Q, T (subL2Left a ζ) = a.1 (T ζ))
    (hT_range : ∀ ζ : subL2 Q, T ζ ∈ K) :
    ∃ W : subL2 Q →L[ℂ] lp (fun _ : G ↦ ℂ) 2,
      W ≠ 0 ∧ IsStarProjection (W.comp W.adjoint) ∧
      (∀ a : Q, ∀ ζ : subL2 Q, W (subL2Left a ζ) = a.1 (W ζ)) ∧
      (∀ ζ : subL2 Q, W ζ ∈ K) := by
  obtain ⟨B, hB_comm, hnorm_eq⟩ := exists_sqrt_abs_equiv T hT_equiv
  let MB : Submodule ℂ (subL2 Q) := B.range.topologicalClosure
  let _ : CompleteSpace MB := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let eB : subL2 Q →ₗ[ℂ] MB :=
    { toFun := fun ζ ↦ ⟨B ζ, subset_closure ⟨ζ, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add B _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul B _ _) }
  have hdenseB : DenseRange eB := by
    intro v
    have hv : v.1 ∈ closure (B.range : Set (subL2 Q)) := v.2
    rw [Metric.mem_closure_iff] at hv ⊢
    intro ε hε
    obtain ⟨w, ⟨ζ, rfl⟩, hw⟩ := hv ε hε
    exact ⟨eB ζ, ⟨ζ, rfl⟩, hw⟩
  have hnormB : ∀ ζ : subL2 Q, ‖T.toLinearMap ζ‖ ≤ 1 * ‖eB ζ‖ := fun ζ ↦ by
    change ‖T ζ‖ ≤ 1 * ‖B ζ‖; rw [one_mul, hnorm_eq ζ]
  let W₀ : MB →L[ℂ] lp (fun _ : G ↦ ℂ) 2 := T.toLinearMap.extendOfNorm eB
  have hW₀_apply : ∀ ζ : subL2 Q, W₀ (eB ζ) = T ζ := fun ζ ↦
    LinearMap.extendOfNorm_eq hdenseB ⟨1, hnormB⟩ ζ
  have hW₀_iso : ∀ v : MB, ‖W₀ v‖ = ‖v‖ := by
    intro v
    have hcl : IsClosed {w : MB | ‖W₀ w‖ = ‖w‖} :=
      isClosed_eq W₀.continuous.norm continuous_norm
    have hsub : Set.range eB ⊆ {w : MB | ‖W₀ w‖ = ‖w‖} := by
      rintro _ ⟨ζ, rfl⟩
      change ‖W₀ (eB ζ)‖ = ‖eB ζ‖
      rw [hW₀_apply ζ]; exact hnorm_eq ζ
    exact closure_minimal hsub hcl (hdenseB v)
  have hW₀_range : ∀ v : MB, W₀ v ∈ K := by
    intro v
    have hsub : Set.range eB ⊆ W₀ ⁻¹' (K : Set (lp (fun _ : G ↦ ℂ) 2)) := by
      rintro _ ⟨ζ, rfl⟩
      change W₀ (eB ζ) ∈ K; rw [hW₀_apply ζ]; exact hT_range ζ
    exact closure_minimal hsub (hK_closed.preimage W₀.continuous) (hdenseB v)
  let W : subL2 Q →L[ℂ] lp (fun _ : G ↦ ℂ) 2 := W₀.comp MB.orthogonalProjectionOnto
  have hW_ne : W ≠ 0 := by
    intro h0; apply hT_ne; ext1 ζ
    have h1 := DFunLike.congr_fun h0 (B ζ)
    have hproj : MB.orthogonalProjectionOnto (B ζ) = eB ζ := by
      apply Subtype.ext
      exact Submodule.starProjection_eq_self_iff.mpr (subset_closure ⟨ζ, rfl⟩)
    change W₀ (MB.orthogonalProjectionOnto (B ζ)) = 0 at h1
    rw [hproj, hW₀_apply] at h1
    exact h1
  have hMB_idem : ∀ ζ : subL2 Q,
      MB.starProjection (MB.starProjection ζ) = MB.starProjection ζ :=
    fun ζ ↦ Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem MB ζ)
  have hW_adj_W : W.adjoint.comp W = MB.starProjection := by
    ext1 u; apply ext_inner_left ℂ; intro v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    change ⟪W₀ (MB.orthogonalProjectionOnto v), W₀ (MB.orthogonalProjectionOnto u)⟫_ℂ =
      ⟪v, MB.starProjection u⟫_ℂ
    have hiso_inner : ∀ x y : MB, ⟪W₀ x, W₀ y⟫_ℂ = ⟪x, y⟫_ℂ := fun x y ↦
      LinearIsometry.inner_map_map
        { toLinearMap := W₀.toLinearMap, norm_map' := hW₀_iso } x y
    rw [hiso_inner]
    change ⟪MB.starProjection v, MB.starProjection u⟫_ℂ = ⟪v, MB.starProjection u⟫_ℂ
    rw [Submodule.inner_starProjection_left_eq_right, hMB_idem]
  have hW_proj : W.comp MB.starProjection = W := by
    ext1 ζ
    change W₀ (MB.orthogonalProjectionOnto (MB.starProjection ζ)) =
      W₀ (MB.orthogonalProjectionOnto ζ)
    congr 1; apply Subtype.ext
    exact hMB_idem ζ
  have hW_equiv : ∀ a : Q, ∀ ζ : subL2 Q, W (subL2Left a ζ) = a.1 (W ζ) := by
    intro a ζ
    have hMB_inv : ∀ b : Q, ∀ v ∈ MB, subL2Left b v ∈ MB := fun b v hv ↦ by
      have hcl : IsClosed ((subL2Left b) ⁻¹' (MB : Set (subL2 Q))) :=
        (Submodule.isClosed_topologicalClosure _).preimage (subL2Left b).continuous
      have hsub : (B.range : Set (subL2 Q)) ⊆ (subL2Left b) ⁻¹' (MB : Set (subL2 Q)) := by
        rintro _ ⟨η, rfl⟩
        change subL2Left b (B η) ∈ MB
        have hc := DFunLike.congr_fun (hB_comm b) η
        simp only [mul_apply_eq_comp] at hc
        rw [← hc]
        exact subset_closure ⟨subL2Left b η, rfl⟩
      exact closure_minimal hsub hcl hv
    have hMB_comm : MB.starProjection * subL2Left a = subL2Left a * MB.starProjection := by
      ext1 v; apply ext_inner_left ℂ; intro w
      have hinv1 : MB.starProjection (subL2Left a (MB.starProjection v)) =
          subL2Left a (MB.starProjection v) :=
        Submodule.starProjection_eq_self_iff.mpr
          (hMB_inv a _ (Submodule.starProjection_apply_mem MB v))
      have hinv2 : MB.starProjection (subL2Left (star a) (MB.starProjection w)) =
          subL2Left (star a) (MB.starProjection w) :=
        Submodule.starProjection_eq_self_iff.mpr
          (hMB_inv (star a) _ (Submodule.starProjection_apply_mem MB w))
      calc ⟪w, (MB.starProjection * subL2Left a) v⟫_ℂ
          = ⟪MB.starProjection w, subL2Left a v⟫_ℂ := by
              rw [mul_apply_eq_comp, ← Submodule.inner_starProjection_left_eq_right]
        _ = ⟪(subL2Left a).adjoint (MB.starProjection w), v⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_left (subL2Left a) v _).symm
        _ = ⟪subL2Left (star a) (MB.starProjection w), v⟫_ℂ := by rw [subL2Left_adjoint]
        _ = ⟪MB.starProjection (subL2Left (star a) (MB.starProjection w)), v⟫_ℂ := by
              rw [hinv2]
        _ = ⟪subL2Left (star a) (MB.starProjection w), MB.starProjection v⟫_ℂ :=
              Submodule.inner_starProjection_left_eq_right MB _ _
        _ = ⟪(subL2Left a).adjoint (MB.starProjection w), MB.starProjection v⟫_ℂ := by
              rw [subL2Left_adjoint]
        _ = ⟪MB.starProjection w, subL2Left a (MB.starProjection v)⟫_ℂ :=
              ContinuousLinearMap.adjoint_inner_left (subL2Left a) _ _
        _ = ⟪w, MB.starProjection (subL2Left a (MB.starProjection v))⟫_ℂ :=
              Submodule.inner_starProjection_left_eq_right MB _ _
        _ = ⟪w, (subL2Left a * MB.starProjection) v⟫_ℂ := by
              rw [hinv1, mul_apply_eq_comp]
    have hW₀_equiv :
        ∀ v : MB, W₀ ⟨subL2Left a v.1, hMB_inv a v.1 v.2⟩ = a.1 (W₀ v) := by
      intro v
      let f1 : MB → lp (fun _ : G ↦ ℂ) 2 :=
        fun w ↦ W₀ ⟨subL2Left a w.1, hMB_inv a w.1 w.2⟩
      let f2 : MB → lp (fun _ : G ↦ ℂ) 2 := fun w ↦ a.1 (W₀ w)
      have hf1 : Continuous f1 :=
        W₀.continuous.comp (((subL2Left a).continuous.comp continuous_subtype_val).subtype_mk _)
      have hf2 : Continuous f2 := a.1.continuous.comp W₀.continuous
      have hsub : Set.range eB ⊆ {w : MB | f1 w = f2 w} := by
        rintro _ ⟨η, rfl⟩
        change W₀ ⟨subL2Left a (B η), _⟩ = a.1 (W₀ (eB η))
        have hc := DFunLike.congr_fun (hB_comm a) η
        simp only [mul_apply_eq_comp] at hc
        have heq : (⟨subL2Left a (B η), hMB_inv a (B η) (eB η).2⟩ : MB) =
            eB (subL2Left a η) := Subtype.ext hc.symm
        rw [heq, hW₀_apply, hW₀_apply, hT_equiv a η]
      exact closure_minimal hsub (isClosed_eq hf1 hf2) (hdenseB v)
    change W₀ (MB.orthogonalProjectionOnto (subL2Left a ζ)) =
      a.1 (W₀ (MB.orthogonalProjectionOnto ζ))
    have hproj_eq : MB.orthogonalProjectionOnto (subL2Left a ζ) =
        ⟨subL2Left a (MB.orthogonalProjectionOnto ζ).1,
          hMB_inv a _ (MB.orthogonalProjectionOnto ζ).2⟩ := by
      apply Subtype.ext
      change MB.starProjection (subL2Left a ζ) = subL2Left a (MB.starProjection ζ)
      have hc := DFunLike.congr_fun hMB_comm ζ
      simpa only [mul_apply_eq_comp] using hc
    rw [hproj_eq, hW₀_equiv]
  refine ⟨W, hW_ne, ⟨?_, ?_⟩, hW_equiv, fun ζ ↦ hW₀_range _⟩
  · change (W.comp W.adjoint).comp (W.comp W.adjoint) = W.comp W.adjoint
    calc (W.comp W.adjoint).comp (W.comp W.adjoint)
        = W.comp ((W.adjoint.comp W).comp W.adjoint) := rfl
      _ = (W.comp MB.starProjection).comp W.adjoint := by rw [hW_adj_W]; rfl
      _ = W.comp W.adjoint := by rw [hW_proj]
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]

private lemma exists_nonzero_equiv_partialIso
    {Q : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hQM : Q ≤ groupVonNeumannAlgebra G)
    {K : Submodule ℂ (lp (fun _ : G ↦ ℂ) 2)}
    (hK_closed : IsClosed (K : Set (lp (fun _ : G ↦ ℂ) 2)))
    (hK_inv : ∀ a ∈ Q, ∀ ξ ∈ K, a ξ ∈ K) (hK_ne : K ≠ ⊥) :
    ∃ u : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] subL2 Q,
      u ≠ 0 ∧ IsStarProjection (u.adjoint.comp u) ∧
      (∀ a : Q, ∀ ξ, u (a.1 ξ) = subL2Left a (u ξ)) ∧
      (∀ η : subL2 Q, u.adjoint η ∈ K) := by
  let _ : CompleteSpace K := hK_closed.completeSpace_coe
  have hPK_comm : ∀ a ∈ Q, K.starProjection * a = a * K.starProjection := by
    intro a ha
    ext1 v; apply ext_inner_left ℂ; intro w
    have hinv1 : K.starProjection (a (K.starProjection v)) = a (K.starProjection v) :=
      Submodule.starProjection_eq_self_iff.mpr
        (hK_inv a ha _ (Submodule.starProjection_apply_mem K v))
    have hinv2 : K.starProjection ((star a) (K.starProjection w)) =
        (star a) (K.starProjection w) :=
      Submodule.starProjection_eq_self_iff.mpr
        (hK_inv (star a) (star_mem ha) _ (Submodule.starProjection_apply_mem K w))
    calc ⟪w, (K.starProjection * a) v⟫_ℂ
        = ⟪K.starProjection w, a v⟫_ℂ := by
            rw [mul_apply_eq_comp, ← Submodule.inner_starProjection_left_eq_right]
      _ = ⟪(star a) (K.starProjection w), v⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪K.starProjection ((star a) (K.starProjection w)), v⟫_ℂ := by rw [hinv2]
      _ = ⟪(star a) (K.starProjection w), K.starProjection v⟫_ℂ :=
            Submodule.inner_starProjection_left_eq_right K _ _
      _ = ⟪K.starProjection w, a (K.starProjection v)⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪w, K.starProjection (a (K.starProjection v))⟫_ℂ :=
            Submodule.inner_starProjection_left_eq_right K _ _
      _ = ⟪w, (a * K.starProjection) v⟫_ℂ := by rw [hinv1, mul_apply_eq_comp]
  have hex :
      ∃ x : groupVonNeumannAlgebra G, K.starProjection (x.1 (groupDelta (1 : G))) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hK_zero : ∀ ξ : lp (fun _ : G ↦ ℂ) 2, K.starProjection ξ = 0 := by
      intro ξ
      have hcl : IsClosed {v : lp (fun _ : G ↦ ℂ) 2 | K.starProjection v = 0} :=
        isClosed_eq K.starProjection.continuous continuous_const
      have hsub : ((fun x : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 ↦
          x (groupDelta (1 : G))) '' (groupVonNeumannAlgebra G : Set _)) ⊆
          {z | K.starProjection z = 0} := by
        rintro _ ⟨x, hx, rfl⟩; exact hall ⟨x, hx⟩
      have htop : (groupVonNeumannAlgebra G).cyclicSubspace (groupDelta (1 : G)) = ⊤ := by
        rw [← Submodule.orthogonal_orthogonal
          (K := (groupVonNeumannAlgebra G).cyclicSubspace (groupDelta (1 : G)))]
        rw [eq_top_iff]; intro z _ u hu
        have hu0 : u = 0 := by
          ext g
          have hmem : groupDelta g ∈
              (groupVonNeumannAlgebra G).cyclicSubspace (groupDelta (1 : G)) := by
            have := apply_mem_cyclicSubspace (leftRegularCLM_mem_groupVonNeumannAlgebra g)
              (groupDelta (1 : G))
            simpa [leftRegularCLM_groupDelta] using this
          simpa [inner_groupDelta_left] using hu (groupDelta g) hmem
        rw [hu0, inner_zero_left]
      have hvmem : ξ ∈ closure ((fun x : lp (fun _ : G ↦ ℂ) 2 →L[ℂ]
          lp (fun _ : G ↦ ℂ) 2 ↦
          x (groupDelta (1 : G))) '' (groupVonNeumannAlgebra G : Set _)) := by
        rw [← coe_cyclicSubspace, htop]; trivial
      exact closure_minimal hsub hcl hvmem
    apply hK_ne
    rw [eq_bot_iff]; intro ξ hξ
    rw [Submodule.mem_bot, ← Submodule.starProjection_eq_self_iff.mpr hξ, hK_zero ξ]
  obtain ⟨x, hx_ne⟩ := hex
  let T : subL2 Q →L[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
    (K.starProjection.comp (rightMulOp x)).comp (subL2 Q).subtypeL
  have hT_ne : T ≠ 0 := by
    intro h0
    have h1 := DFunLike.congr_fun h0 (subL2Delta Q)
    have h2 : rightMulOp x (groupDelta (1 : G)) = x.1 (groupDelta (1 : G)) := by
      simpa using rightMulOp_apply_delta x (1 : groupVonNeumannAlgebra G)
    change K.starProjection (rightMulOp x (groupDelta (1 : G))) = 0 at h1
    rw [h2] at h1
    exact hx_ne h1
  have hT_equiv : ∀ a : Q, ∀ ζ : subL2 Q, T (subL2Left a ζ) = a.1 (T ζ) := fun a ζ ↦ by
    change K.starProjection (rightMulOp x (a.1 ζ.1)) =
      a.1 (K.starProjection (rightMulOp x ζ.1))
    have hR := DFunLike.congr_fun
      (mem_commutant_iff.mp (rightMulOp_mem_commutant x) a.1 (hQM a.2)) ζ.1
    have hP := DFunLike.congr_fun (hPK_comm a.1 a.2) (rightMulOp x ζ.1)
    simp only [mul_apply_eq_comp] at hR hP
    rw [← hR, hP]
  obtain ⟨W, hW_ne, hW_proj, hW_equiv, hW_range⟩ :=
    polar_equiv_partialIso hK_closed T hT_ne hT_equiv
      (fun _ ↦ Submodule.starProjection_apply_mem K _)
  refine ⟨W.adjoint, ?_, ?_, ?_, ?_⟩
  · intro h0; apply hW_ne
    rw [← ContinuousLinearMap.adjoint_adjoint W, h0, map_zero]
  · rwa [ContinuousLinearMap.adjoint_adjoint]
  · intro a ξ
    apply ext_inner_left ℂ; intro η
    calc ⟪η, W.adjoint (a.1 ξ)⟫_ℂ
        = ⟪W η, a.1 ξ⟫_ℂ := ContinuousLinearMap.adjoint_inner_right W η (a.1 ξ)
      _ = ⟪a.1.adjoint (W η), ξ⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left a.1 ξ (W η)).symm
      _ = ⟪(star a).1 (W η), ξ⟫_ℂ := by
            change ⟪a.1.adjoint (W η), ξ⟫_ℂ = ⟪(star a.1) (W η), ξ⟫_ℂ
            rw [← ContinuousLinearMap.star_eq_adjoint a.1]
      _ = ⟪W (subL2Left (star a) η), ξ⟫_ℂ := by rw [← hW_equiv (star a) η]
      _ = ⟪subL2Left (star a) η, W.adjoint ξ⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_right W (subL2Left (star a) η) ξ).symm
      _ = ⟪(subL2Left a).adjoint η, W.adjoint ξ⟫_ℂ := by rw [subL2Left_adjoint]
      _ = ⟪η, subL2Left a (W.adjoint ξ)⟫_ℂ :=
            ContinuousLinearMap.adjoint_inner_left (subL2Left a) (W.adjoint ξ) η
  · intro η
    rw [ContinuousLinearMap.adjoint_adjoint]
    exact hW_range η

private lemma partialIso_proj_facts {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {u : E₁ →L[ℂ] E₂} (hp : IsStarProjection (u.adjoint.comp u)) :
    (u.adjoint.comp u).comp u.adjoint = u.adjoint ∧
    ∀ x : (u.adjoint.comp u).range, ‖u x.1‖ = ‖x‖ := by
  have hproj := hp.isIdempotentElem.eq
  have huP : u.comp (u.adjoint.comp u) = u := by
    ext1 a
    have hmul : (u.adjoint.comp u) * (1 - u.adjoint.comp u) = 0 := by
      rw [mul_sub, mul_one, hproj, sub_self]
    have h0 : ⟪(1 - u.adjoint.comp u) a,
        (u.adjoint.comp u) ((1 - u.adjoint.comp u) a)⟫_ℂ = 0 := by
      have hma := DFunLike.congr_fun hmul a
      change (u.adjoint.comp u) ((1 - u.adjoint.comp u) a) = 0 at hma
      rw [hma, inner_zero_right]
    have hu0 : u ((1 - u.adjoint.comp u) a) = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      rw [← ContinuousLinearMap.adjoint_inner_right]
      exact h0
    have hsub : u a - u ((u.adjoint.comp u) a) = 0 := by
      simpa [sub_apply, one_apply_eq_self] using hu0
    exact (sub_eq_zero.mp hsub).symm
  have hadj : (u.adjoint.comp u).comp u.adjoint = u.adjoint := by
    have := congrArg ContinuousLinearMap.adjoint huP
    rw [ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.star_eq_adjoint (u.adjoint.comp u),
      hp.isSelfAdjoint] at this
    exact this
  refine ⟨hadj, fun x ↦ ?_⟩
  obtain ⟨z, hz⟩ := x.2
  have h1 : ((‖u x.1‖ ^ 2 : ℝ) : ℂ) = ⟪u x.1, u x.1⟫_ℂ := by
    rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
  have h2 : ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x.1, x.1⟫_ℂ := by
    rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]; rfl
  have h3 : ⟪u x.1, u x.1⟫_ℂ = ⟪x.1, x.1⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    have hx : (u.adjoint.comp u) x.1 = x.1 := by
      rw [← hz]
      exact DFunLike.congr_fun hproj z
    rw [show u.adjoint (u x.1) = x.1 from hx]
  have hsq : ‖u x.1‖ ^ 2 = ‖x‖ ^ 2 := Complex.ofReal_injective (by rw [h1, h2, h3])
  nlinarith [norm_nonneg (u x.1), norm_nonneg x]

private lemma exists_maximal_partialIso_family
    {Q : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hQM : Q ≤ groupVonNeumannAlgebra G) :
    ∃ F : Set (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] subL2 Q),
      (∀ u ∈ F, u ≠ 0 ∧ IsStarProjection (u.adjoint.comp u) ∧
        ∀ a : Q, ∀ ξ, u (a.1 ξ) = subL2Left a (u ξ)) ∧
      (∀ u ∈ F, ∀ v ∈ F, u ≠ v → u.comp v.adjoint = 0) ∧
      (⨅ u : F, LinearMap.ker u.1.toLinearMap) = ⊥ := by
  let H := lp (fun _ : G ↦ ℂ) 2
  let P_ok (u : H →L[ℂ] subL2 Q) : Prop :=
    u ≠ 0 ∧ IsStarProjection (u.adjoint.comp u) ∧
      (∀ a : Q, ∀ ξ, u (a.1 ξ) = subL2Left a (u ξ))
  let S_fam : Set (Set (H →L[ℂ] subL2 Q)) :=
    {F | (∀ u ∈ F, P_ok u) ∧ ∀ u ∈ F, ∀ v ∈ F, u ≠ v → u.comp v.adjoint = 0}
  have hchain : ∀ c ⊆ S_fam, IsChain (· ⊆ ·) c →
      ∃ ub ∈ S_fam, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rintro u ⟨s, hs, hus⟩; exact (hcS hs).1 u hus
    · rintro u ⟨s₁, hs₁, hu₁⟩ v ⟨s₂, hs₂, hv₂⟩ huv
      rcases hch.total hs₁ hs₂ with h12 | h21
      · exact (hcS hs₂).2 u (h12 hu₁) v hv₂ huv
      · exact (hcS hs₁).2 u hu₁ v (h21 hv₂) huv
  obtain ⟨F, hF_mem, hF_max⟩ := zorn_subset S_fam hchain
  let K : Submodule ℂ H := ⨅ u : F, LinearMap.ker u.1.toLinearMap
  have hK_closed : IsClosed (K : Set H) := by
    have : (K : Set H) = ⋂ u : F, (u.1 ⁻¹' {0}) := by ext ξ; simp [K]
    rw [this]
    exact isClosed_iInter fun u ↦ isClosed_singleton.preimage u.1.continuous
  have hK_inv : ∀ a ∈ Q, ∀ ξ ∈ K, a ξ ∈ K := by
    intro a ha ξ hξ
    rw [Submodule.mem_iInf] at hξ ⊢
    intro u
    change u.1 (a ξ) = 0
    rw [(hF_mem.1 u.1 u.2).2.2 ⟨a, ha⟩ ξ]
    have hu0 : u.1 ξ = 0 := hξ u
    rw [hu0, map_zero]
  have hK_bot : K = ⊥ := by
    by_contra hKne
    obtain ⟨w, hw_ne, hw_proj, hw_equiv, hw_range⟩ :=
      exists_nonzero_equiv_partialIso hQM hK_closed hK_inv hKne
    have hw_not : w ∉ F := by
      intro hmem
      apply hw_ne; ext1 ξ
      have h1 : w (w.adjoint (w ξ)) = 0 := by
        have hmemK : w.adjoint (w ξ) ∈ K := hw_range (w ξ)
        rw [Submodule.mem_iInf] at hmemK
        exact hmemK ⟨w, hmem⟩
      have h2 : w.adjoint (w ξ) = 0 := by
        have h3 := DFunLike.congr_fun hw_proj.isIdempotentElem.eq ξ
        change (w.adjoint.comp w) ((w.adjoint.comp w) ξ) = (w.adjoint.comp w) ξ at h3
        simpa only [ContinuousLinearMap.comp_apply, h1, map_zero] using h3.symm
      have hnorm : ⟪w ξ, w ξ⟫_ℂ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, h2, inner_zero_right]
      exact (inner_self_eq_zero (𝕜 := ℂ)).mp hnorm
    have hF'_mem : insert w F ∈ S_fam := by
      refine ⟨?_, ?_⟩
      · rintro u (rfl | hu)
        · exact ⟨hw_ne, hw_proj, hw_equiv⟩
        · exact hF_mem.1 u hu
      · rintro u (rfl | hu) v (rfl | hv) huv
        · exact (huv rfl).elim
        · have huw : v.comp u.adjoint = 0 := by
            ext1 η
            have hmemK := hw_range η
            rw [Submodule.mem_iInf] at hmemK
            exact hmemK ⟨v, hv⟩
          have hadj := congrArg ContinuousLinearMap.adjoint huw
          simpa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] using hadj
        · ext1 η
          have hmemK := hw_range η
          rw [Submodule.mem_iInf] at hmemK
          exact hmemK ⟨u, hu⟩
        · exact hF_mem.2 u hu v hv huv
    exact hw_not (hF_max hF'_mem (Set.subset_insert w F) (Set.mem_insert w F))
  exact ⟨F, hF_mem.1, hF_mem.2, hK_bot⟩

private lemma memℓp_lpPartialIsoEmb {ι E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (Hu : ι → Submodule ℂ E₁) (u : ι → (E₁ →L[ℂ] E₂))
    (hu_iso : ∀ (i : ι) (x : Hu i), ‖u i x.1‖ = ‖x‖)
    (f : lp (fun i : ι ↦ Hu i) 2) :
    Memℓp (fun i : ι ↦ u i (f i).1) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have hf := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  convert hf using 1
  funext i; rw [hu_iso i (f i)]

private noncomputable def lpPartialIsoEmb {ι E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (Hu : ι → Submodule ℂ E₁) (u : ι → (E₁ →L[ℂ] E₂))
    (hu_iso : ∀ (i : ι) (x : Hu i), ‖u i x.1‖ = ‖x‖) :
    lp (fun i : ι ↦ Hu i) 2 →ₗᵢ[ℂ] lp (fun _ : ι ↦ E₂) 2 :=
  { toFun := fun f ↦ ⟨fun i ↦ u i (f i).1, memℓp_lpPartialIsoEmb Hu u hu_iso f⟩
    map_add' := fun f g ↦ Subtype.ext (funext fun i ↦ map_add (u i) (f i).1 (g i).1)
    map_smul' := fun c f ↦ Subtype.ext (funext fun i ↦ map_smul (u i) c (f i).1)
    norm_map' := fun f ↦ by
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      let g : lp (fun _ : ι ↦ E₂) 2 :=
        ⟨fun i ↦ u i (f i).1, memℓp_lpPartialIsoEmb Hu u hu_iso f⟩
      change ‖g‖ = ‖f‖
      have hsq : ‖g‖ ^ (2 : ℝ≥0∞).toReal = ‖f‖ ^ (2 : ℝ≥0∞).toReal := by
        rw [lp.norm_rpow_eq_tsum (by norm_num), lp.norm_rpow_eq_tsum (by norm_num)]
        congr 1; funext i; exact congrArg (· ^ (2 : ℝ≥0∞).toReal) (hu_iso i (f i))
      rw [h2] at hsq
      have hsq' : ‖g‖ ^ (2 : ℕ) = ‖f‖ ^ (2 : ℕ) := by
        simpa only [Real.rpow_two] using hsq
      exact (sq_eq_sq₀ (norm_nonneg g) (norm_nonneg f)).mp hsq' }

private lemma linearIsometry_adjoint_comp_self {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (L : E₁ →ₗᵢ[ℂ] E₂) :
    L.toContinuousLinearMap.adjoint.comp L.toContinuousLinearMap = 1 := by
  ext1 ξ; apply ext_inner_left ℂ; intro η
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    one_apply_eq_self]
  exact L.inner_map_map η ξ

private lemma exists_isometry_of_orthogonal_partialIsos {H₁ K F : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (u : F → (H₁ →L[ℂ] K))
    (hu_proj : ∀ i, IsStarProjection ((u i).adjoint.comp (u i)))
    (hu_ortho : ∀ i j, i ≠ j → (u i).comp (u j).adjoint = 0)
    (hker : (⨅ i : F, LinearMap.ker (u i).toLinearMap) = ⊥) :
    ∃ L : H₁ →ₗᵢ[ℂ] lp (fun _ : F ↦ K) 2,
      ∀ (ξ : H₁) (i : F), L ξ i = u i ξ := by
  let Hu : F → Submodule ℂ H₁ := fun i ↦ ((u i).adjoint.comp (u i)).range
  have hHu_closed : ∀ i : F, IsClosed (Hu i : Set H₁) := fun i ↦
    ContinuousLinearMap.IsIdempotentElem.isClosed_range (hu_proj i).isIdempotentElem
  let _ : ∀ i : F, CompleteSpace (Hu i) := fun i ↦ (hHu_closed i).completeSpace_coe
  have hOrtho : OrthogonalFamily ℂ (fun i : F ↦ Hu i) (fun i : F ↦ (Hu i).subtypeₗᵢ) := by
    intro i j hij x y
    obtain ⟨ξ, hξ⟩ := x.2
    obtain ⟨η, hη⟩ := y.2
    change ⟪x.1, y.1⟫_ℂ = 0
    rw [← hξ, ← hη]
    change ⟪(u i).adjoint (u i ξ), (u j).adjoint (u j η)⟫_ℂ = 0
    have h0 : u i ((u j).adjoint (u j η)) = 0 := DFunLike.congr_fun (hu_ortho i j hij) (u j η)
    rw [ContinuousLinearMap.adjoint_inner_left, h0, inner_zero_right]
  have hRange_top : LinearMap.range hOrtho.linearIsometry.toLinearMap = ⊤ := by
    rw [hOrtho.range_linearIsometry]
    have hK_eq : (⨆ i : F, LinearMap.range (Hu i).subtypeₗᵢ.toLinearMap)ᗮ =
        ⨅ i : F, LinearMap.ker (u i).toLinearMap := by
      ext ξ
      rw [Submodule.mem_orthogonal, Submodule.mem_iInf]
      constructor
      · intro h i
        apply ext_inner_left ℂ; intro η
        rw [inner_zero_right]
        change ⟪η, u i ξ⟫_ℂ = 0
        rw [← ContinuousLinearMap.adjoint_inner_left]
        have hadj := (partialIso_proj_facts (hu_proj i)).1
        have hmem :
            (u i).adjoint η ∈ ⨆ j : F, LinearMap.range (Hu j).subtypeₗᵢ.toLinearMap :=
          Submodule.mem_iSup_of_mem i ⟨⟨(u i).adjoint η, ⟨(u i).adjoint η,
            DFunLike.congr_fun hadj η⟩⟩, rfl⟩
        exact h ((u i).adjoint η) hmem
      · intro h v hv
        have hsub : (⨆ i : F, LinearMap.range (Hu i).subtypeₗᵢ.toLinearMap) ≤
            (⨅ i : F, LinearMap.ker (u i).toLinearMap)ᗮ := by
          rw [iSup_le_iff]; intro i
          rintro _ ⟨⟨w, ⟨z, rfl⟩⟩, rfl⟩
          intro k hk
          rw [Submodule.mem_iInf] at hk
          change ⟪k, (u i).adjoint (u i z)⟫_ℂ = 0
          rw [ContinuousLinearMap.adjoint_inner_right]
          have huk : u i k = 0 := hk i
          rw [huk, inner_zero_left]
        exact inner_eq_zero_symm.mp ((hsub hv) ξ ((Submodule.mem_iInf _).mpr h))
    have hcl_eq : (⨆ i : F, LinearMap.range (Hu i).subtypeₗᵢ.toLinearMap).topologicalClosure =
        (⨅ i : F, LinearMap.ker (u i).toLinearMap)ᗮ := by
      rw [← hK_eq, Submodule.orthogonal_orthogonal_eq_closure]
    rw [hcl_eq, hker, Submodule.bot_orthogonal_eq_top]
  let U : lp (fun i : F ↦ Hu i) 2 ≃ₗᵢ[ℂ] H₁ :=
    LinearIsometryEquiv.ofSurjective hOrtho.linearIsometry
      (LinearMap.range_eq_top.mp hRange_top)
  let W_emb : lp (fun i : F ↦ Hu i) 2 →ₗᵢ[ℂ] lp (fun _ : F ↦ K) 2 :=
    lpPartialIsoEmb Hu u (fun i ↦ (partialIso_proj_facts (hu_proj i)).2)
  let L : H₁ →ₗᵢ[ℂ] lp (fun _ : F ↦ K) 2 := W_emb.comp U.symm.toLinearIsometry
  refine ⟨L, fun ξ i ↦ ?_⟩
  have hU : hOrtho.linearIsometry (U.symm ξ) = ξ := U.apply_symm_apply ξ
  have hsum : HasSum (fun j : F ↦ (U.symm ξ j).1) ξ := by
    have h := hOrtho.hasSum_linearIsometry (U.symm ξ)
    rw [hU] at h
    exact h
  have hsum_i : HasSum (fun j : F ↦ u i (U.symm ξ j).1) (u i ξ) :=
    hsum.map (u i).toLinearMap (u i).continuous
  have hterm : ∀ j : F, j ≠ i → u i (U.symm ξ j).1 = 0 := fun j hj ↦ by
    obtain ⟨z, hz⟩ := (U.symm ξ j).2
    rw [← hz]
    exact DFunLike.congr_fun (hu_ortho i j hj.symm) (u j z)
  have hsingle : HasSum (fun j : F ↦ u i (U.symm ξ j).1) (u i (U.symm ξ i).1) :=
    hasSum_single i hterm
  exact hsingle.unique hsum_i

private lemma exists_equiv_isometry_to_lp_subL2
    {Q : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hQM : Q ≤ groupVonNeumannAlgebra G) :
    ∃ (F : Set (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] subL2 Q))
      (L : lp (fun _ : G ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : F ↦ subL2 Q) 2),
      ∀ (a : Q) (ξ : lp (fun _ : G ↦ ℂ) 2), L (a.1 ξ) = diagLpOp (subL2Left a) (L ξ) := by
  obtain ⟨F, hF1, hF2, hK_bot⟩ := exists_maximal_partialIso_family hQM
  obtain ⟨L, hL⟩ := exists_isometry_of_orthogonal_partialIsos (F := F)
    (fun u ↦ u.1) (fun u ↦ (hF1 u.1 u.2).2.1)
    (fun u v huv ↦ hF2 u.1 u.2 v.1 v.2 (fun h ↦ huv (Subtype.ext h))) hK_bot
  refine ⟨F, L, fun a ξ ↦ Subtype.ext (funext fun u ↦ ?_)⟩
  rw [hL, diagLpOp_apply, hL]
  exact (hF1 u.1 u.2).2.2 a ξ

private lemma adjoint_diagLpOp_equiv_gen {H₁ K F : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (V : H₁ →L[ℂ] lp (fun _ : F ↦ K) 2)
    (A : H₁ →L[ℂ] H₁) (B : K →L[ℂ] K)
    (hV_star : ∀ ξ : H₁, V (A.adjoint ξ) = diagLpOp (ι := F) B.adjoint (V ξ))
    (f : lp (fun _ : F ↦ K) 2) :
    V.adjoint (diagLpOp (ι := F) B f) = A (V.adjoint f) := by
  apply ext_inner_left ℂ; intro ξ
  have hst : (diagLpOp (ι := F) B).adjoint = diagLpOp (ι := F) B.adjoint := by
    rw [← ContinuousLinearMap.star_eq_adjoint, diagLpOp_star,
      ContinuousLinearMap.star_eq_adjoint]
  calc ⟪ξ, V.adjoint (diagLpOp (ι := F) B f)⟫_ℂ
      = ⟪V ξ, diagLpOp (ι := F) B f⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_right V ξ _
    _ = ⟪(diagLpOp (ι := F) B).adjoint (V ξ), f⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_left (diagLpOp (ι := F) B) f (V ξ)).symm
    _ = ⟪diagLpOp (ι := F) B.adjoint (V ξ), f⟫_ℂ := by rw [hst]
    _ = ⟪V (A.adjoint ξ), f⟫_ℂ := by rw [← hV_star ξ]
    _ = ⟪A.adjoint ξ, V.adjoint f⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right V (A.adjoint ξ) f).symm
    _ = ⟪ξ, A (V.adjoint f)⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_left A (V.adjoint f) ξ

private noncomputable def liftDiagOp {H₁ K F : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : H₁ →ₗᵢ[ℂ] lp (fun _ : F ↦ K) 2) :
    (K →L[ℂ] K) →ₗ[ℂ] (H₁ →L[ℂ] H₁) where
  toFun S := (L.toContinuousLinearMap.adjoint.comp
    (diagLpOp (ι := F) S)).comp L.toContinuousLinearMap
  map_add' S₁ S₂ := by
    rw [diagLpOp_add, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
  map_smul' c S := by
    rw [diagLpOp_smul, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]; rfl

private lemma liftDiagOp_nonneg {H₁ K F : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : H₁ →ₗᵢ[ℂ] lp (fun _ : F ↦ K) 2) {S : K →L[ℂ] K} (hS : 0 ≤ S) :
    0 ≤ liftDiagOp L S := by
  let V := L.toContinuousLinearMap
  have hDp := ContinuousLinearMap.nonneg_iff_isPositive.mp (diagLpOp_nonneg (ι := F) hS)
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪V.adjoint (diagLpOp S (V x)), y⟫_ℂ = ⟪x, V.adjoint (diagLpOp S (V y))⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    exact hDp.isSymmetric (V x) (V y)
  · change 0 ≤ ⟪V.adjoint (diagLpOp S (V x)), x⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact hDp.inner_nonneg_left (V x)

private lemma liftDiagOp_one {H₁ K F : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : H₁ →ₗᵢ[ℂ] lp (fun _ : F ↦ K) 2) :
    liftDiagOp L 1 = 1 := by
  change (L.toContinuousLinearMap.adjoint.comp (diagLpOp (ι := F) 1)).comp
    L.toContinuousLinearMap = 1
  rw [diagLpOp_one]
  exact linearIsometry_adjoint_comp_self L

private lemma liftDiagOp_mul_left {H₁ K F : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : H₁ →ₗᵢ[ℂ] lp (fun _ : F ↦ K) 2)
    (A : H₁ →L[ℂ] H₁) (B : K →L[ℂ] K)
    (hL_star : ∀ ξ : H₁, L (A.adjoint ξ) = diagLpOp (ι := F) B.adjoint (L ξ))
    (S : K →L[ℂ] K) :
    liftDiagOp L (B * S) = A * liftDiagOp L S := by
  let V := L.toContinuousLinearMap
  ext1 ξ
  change V.adjoint (diagLpOp (ι := F) (B * S) (V ξ)) = A (V.adjoint (diagLpOp (ι := F) S (V ξ)))
  rw [diagLpOp_mul]
  exact adjoint_diagLpOp_equiv_gen V A B hL_star (diagLpOp (ι := F) S (V ξ))

private lemma liftDiagOp_mul_right {H₁ K F : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : H₁ →ₗᵢ[ℂ] lp (fun _ : F ↦ K) 2)
    (A : H₁ →L[ℂ] H₁) (B : K →L[ℂ] K)
    (hL_eq : ∀ ξ : H₁, L (A ξ) = diagLpOp (ι := F) B (L ξ))
    (S : K →L[ℂ] K) :
    liftDiagOp L (S * B) = liftDiagOp L S * A := by
  let V := L.toContinuousLinearMap
  ext1 ξ
  change V.adjoint (diagLpOp (ι := F) (S * B) (L ξ)) = V.adjoint (diagLpOp (ι := F) S (L (A ξ)))
  rw [diagLpOp_mul, mul_apply_eq_comp, ← hL_eq ξ]

private noncomputable def compressSubL2LM (Q : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)) :
    (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) →ₗ[ℂ] (subL2 Q →L[ℂ] subL2 Q) where
  toFun := compressSubL2 Q
  map_add' T₁ T₂ := by
    ext1 ξ; apply Subtype.ext
    change (subL2 Q).starProjection ((T₁ + T₂) ξ.1) = _
    rw [add_apply, map_add]; rfl
  map_smul' c T := by
    ext1 ξ; apply Subtype.ext
    change (subL2 Q).starProjection ((c • T) ξ.1) = _
    rw [smul_apply, map_smul]; rfl

private lemma centralState_of_subL2_expectation
    {Q : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hQM : Q ≤ groupVonNeumannAlgebra G)
    (E₀ : (subL2 Q →L[ℂ] subL2 Q) →ₗ[ℂ] Q)
    (hE₀_pos : ∀ S, 0 ≤ S → 0 ≤ (E₀ S).1)
    (hE₀_one : E₀ 1 = 1)
    (hE₀_l : ∀ (a : Q) (S : subL2 Q →L[ℂ] subL2 Q), E₀ (subL2Left a * S) = a * E₀ S)
    (hE₀_r : ∀ (S : subL2 Q →L[ℂ] subL2 Q) (a : Q), E₀ (S * subL2Left a) = E₀ S * a) :
    ∃ Φ : (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) →ₗ[ℂ] ℂ,
      (∀ T, 0 ≤ T → 0 ≤ Φ T) ∧
      Φ 1 = 1 ∧
      (∀ a ∈ Q, ∀ T, Φ (a * T) = Φ (T * a)) ∧
      (∀ x : groupVonNeumannAlgebra G, Φ x.1 = groupTrace G x) := by
  let H := lp (fun _ : G ↦ ℂ) 2
  let incl : Q →ₗ[ℂ] groupVonNeumannAlgebra G :=
    { toFun := fun a ↦ ⟨a.1, hQM a.2⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  let Φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
    (groupTrace G).toLinearMap.comp (incl.comp (E₀.comp (compressSubL2LM Q)))
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · intro T hT
    change 0 ≤ groupTrace G (incl (E₀ (compressSubL2 Q T)))
    rw [groupTrace_apply]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (hE₀_pos _ (compressSubL2_nonneg Q hT))).inner_nonneg_right _
  · change groupTrace G (incl (E₀ (compressSubL2 Q 1))) = 1
    have h1 : compressSubL2 Q (1 : H →L[ℂ] H) = 1 := by
      ext1 ξ; apply Subtype.ext
      exact Submodule.starProjection_eq_self_iff.mpr ξ.2
    rw [h1, hE₀_one]
    exact (isTracialState_groupTrace G).map_one
  · intro a ha T
    change groupTrace G (incl (E₀ (compressSubL2 Q (a * T)))) =
      groupTrace G (incl (E₀ (compressSubL2 Q (T * a))))
    have hl : compressSubL2 Q (a * T) = subL2Left ⟨a, ha⟩ * compressSubL2 Q T := by
      ext1 ξ; apply Subtype.ext
      change (subL2 Q).starProjection (a (T ξ.1)) = a ((subL2 Q).starProjection (T ξ.1))
      have hc := DFunLike.congr_fun
        (mem_commutant_iff.mp (subL2Proj_mem_commutant Q) a ha) (T ξ.1)
      simpa only [subL2Proj_def, mul_apply_eq_comp] using hc.symm
    have hr : compressSubL2 Q (T * a) = compressSubL2 Q T * subL2Left ⟨a, ha⟩ := by
      ext1 ξ; apply Subtype.ext; rfl
    rw [hl, hr, hE₀_l ⟨a, ha⟩, hE₀_r _ ⟨a, ha⟩]
    exact (isTracialState_groupTrace G).map_mul_comm ⟨a, hQM ha⟩
      ⟨(E₀ (compressSubL2 Q T)).1, hQM (E₀ _).2⟩
  · intro x
    change groupTrace G (incl (E₀ (compressSubL2 Q x.1))) = groupTrace G x
    have hcomp : compressSubL2 Q x.1 = subL2Left (groupCondExp hQM x) := by
      ext1 ξ; apply Subtype.ext
      exact (groupCondExp_apply_subL2 hQM x ξ.2).symm
    rw [hcomp, show subL2Left (groupCondExp hQM x) = subL2Left (groupCondExp hQM x) * 1 by
        rw [mul_one], hE₀_l, hE₀_one, mul_one]
    exact groupTrace_groupCondExp hQM x

/-- **Central state from injectivity:** if $Q \le L(G)$ is injective, there exists a $Q$-central
state $\Phi$ on $\mathcal{B}(\ell^2(G))$ extending the canonical trace $\tau_G$ on $L(G)$. -/
theorem exists_centralState_of_isInjective {Q : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hQM : Q ≤ groupVonNeumannAlgebra G) (hQinj : Q.IsInjective) :
    ∃ Φ : (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) →ₗ[ℂ] ℂ,
      (∀ T, 0 ≤ T → 0 ≤ Φ T) ∧
      Φ 1 = 1 ∧
      (∀ a ∈ Q, ∀ T, Φ (a * T) = Φ (T * a)) ∧
      (∀ x : groupVonNeumannAlgebra G, Φ x.1 = groupTrace G x) := by
  obtain ⟨F, L, hL_equiv⟩ := exists_equiv_isometry_to_lp_subL2 hQM
  obtain ⟨E, hE_pos, hE_one, hE_l, hE_r⟩ := exists_expectation_of_isInjective hQinj
  refine centralState_of_subL2_expectation hQM (E.comp (liftDiagOp L)) ?_ ?_ ?_ ?_
  · intro S hS
    exact hE_pos _ (liftDiagOp_nonneg L hS)
  · change E (liftDiagOp L 1) = 1
    rw [liftDiagOp_one L, hE_one]
  · intro a S
    change E (liftDiagOp L (subL2Left a * S)) = a * E (liftDiagOp L S)
    have hL_star : ∀ ξ : lp (fun _ : G ↦ ℂ) 2,
        L (a.1.adjoint ξ) = diagLpOp (ι := F) (subL2Left a).adjoint (L ξ) := fun ξ ↦ by
      rw [subL2Left_adjoint, ← hL_equiv (star a) ξ]; congr 1
    rw [liftDiagOp_mul_left L a.1 (subL2Left a) hL_star S, hE_l]
  · intro S a
    change E (liftDiagOp L (S * subL2Left a)) = E (liftDiagOp L S) * a
    rw [liftDiagOp_mul_right L a.1 (subL2Left a) (hL_equiv a) S, hE_r]

end InjectiveToCentralState

end VonNeumannAlgebra
