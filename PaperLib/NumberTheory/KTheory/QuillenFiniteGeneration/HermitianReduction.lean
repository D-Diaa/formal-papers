module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.NumberField.Norm
public import PaperLib.LinearAlgebra.GeneralLinearGroup.Minkowski
public import PaperLib.NumberTheory.GeometryOfNumbers.MinkowskiBasis

/-!
# Canonical Trace-Hermitian Reduction and Arithmetic Congruence Subgroups over Number Rings

Following A. Borel & J.-P. Serre (1973), *Corners and arithmetic groups*, Comment. Math. Helv. 48,
§7–9, D. Quillen (1973), *Finite generation of the groups $K_i$ of rings of algebraic integers*,
LNM 341, §3–4, and C. A. Weibel (2013), *The K-Book*, GSM 145, Ch. V.8, this module develops the
archimedean trace-Hermitian inner-product geometry on `Fin n → F` and `Fin n → 𝓞 F` together with
Weil-restriction congruence subgroup torsion-freeness for `GL_n(𝓞 F)` over any number field `F`.
-/

@[expose] public section

open scoped NumberField ComplexConjugate Matrix

namespace NumberTheory.KTheory.QuillenFiniteGeneration

/-! ### 1. Canonical Trace-Hermitian Form, Inner Product, and AM–GM Integrality Gap -/

section CanonicalHermitianForm

/-- Canonical archimedean trace-Hermitian squared length on `Fin n → F` for a number field `F`,
summed over all complex embeddings `σ : F →+* ℂ` (`\label{def:qfg-canonical-hermitian-form}`). -/
noncomputable def canonicalHermitianNormSq (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (v : Fin n → F) : ℝ :=
  ∑ σ : (F →+* ℂ), ∑ i : Fin n, Complex.normSq (σ (v i))

/-- Canonical archimedean trace-Hermitian real inner product on `Fin n → F` for a number field `F`
(`\label{def:qfg-canonical-hermitian-form}`). -/
noncomputable def canonicalHermitianRealInner (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (v w : Fin n → F) : ℝ :=
  ∑ σ : (F →+* ℂ), ∑ i : Fin n, (σ (v i) * star (σ (w i))).re

/-- Canonical archimedean trace-Hermitian Euclidean norm `√(canonicalHermitianNormSq F v)` on
`Fin n → F` (`\label{def:qfg-canonical-hermitian-form}`). -/
noncomputable def canonicalHermitianNorm (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (v : Fin n → F) : ℝ :=
  Real.sqrt (canonicalHermitianNormSq F v)

variable (F : Type*) [Field F] [NumberField F] {n : ℕ}

theorem canonicalHermitianNormSq_def (v : Fin n → F) :
    canonicalHermitianNormSq F v = ∑ σ : (F →+* ℂ), ∑ i : Fin n, Complex.normSq (σ (v i)) := rfl

theorem canonicalHermitianRealInner_def (v w : Fin n → F) :
    canonicalHermitianRealInner F v w =
      ∑ σ : (F →+* ℂ), ∑ i : Fin n, (σ (v i) * star (σ (w i))).re := rfl

theorem canonicalHermitianNorm_def (v : Fin n → F) :
    canonicalHermitianNorm F v = Real.sqrt (canonicalHermitianNormSq F v) := rfl

@[simp]
theorem canonicalHermitianNormSq_zero : canonicalHermitianNormSq F (0 : Fin n → F) = 0 := by
  simp [canonicalHermitianNormSq]

@[simp]
theorem canonicalHermitianNorm_zero : canonicalHermitianNorm F (0 : Fin n → F) = 0 := by
  simp [canonicalHermitianNorm]

/-- Self-pairing under `canonicalHermitianRealInner` recovers `canonicalHermitianNormSq`
(`\label{prop:qfg-hermitian-inner-properties}`). -/
@[simp]
theorem canonicalHermitianRealInner_self (v : Fin n → F) :
    canonicalHermitianRealInner F v v = canonicalHermitianNormSq F v := by
  rw [canonicalHermitianRealInner_def, canonicalHermitianNormSq_def]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

/-- Nonnegativity of `canonicalHermitianNormSq` (`\label{prop:qfg-hermitian-inner-properties}`). -/
theorem canonicalHermitianNormSq_nonneg (v : Fin n → F) : 0 ≤ canonicalHermitianNormSq F v :=
  Finset.sum_nonneg fun σ _ ↦ Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (σ (v i))

theorem canonicalHermitianNorm_nonneg (v : Fin n → F) : 0 ≤ canonicalHermitianNorm F v :=
  Real.sqrt_nonneg (canonicalHermitianNormSq F v)

@[simp]
theorem sq_canonicalHermitianNorm (v : Fin n → F) :
    canonicalHermitianNorm F v ^ 2 = canonicalHermitianNormSq F v :=
  Real.sq_sqrt (canonicalHermitianNormSq_nonneg F v)

/-- Symmetry of `canonicalHermitianRealInner` (`\label{prop:qfg-hermitian-inner-properties}`). -/
theorem canonicalHermitianRealInner_comm (v w : Fin n → F) :
    canonicalHermitianRealInner F v w = canonicalHermitianRealInner F w v := by
  rw [canonicalHermitianRealInner_def, canonicalHermitianRealInner_def]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Additivity of `canonicalHermitianRealInner` (`\label{prop:qfg-hermitian-inner-properties}`). -/
theorem canonicalHermitianRealInner_add_left (v u w : Fin n → F) :
    canonicalHermitianRealInner F (v + u) w =
      canonicalHermitianRealInner F v w + canonicalHermitianRealInner F u w := by
  simp only [canonicalHermitianRealInner_def, Pi.add_apply, map_add, add_mul, Complex.add_re,
    Finset.sum_add_distrib]

theorem canonicalHermitianRealInner_add_right (v w u : Fin n → F) :
    canonicalHermitianRealInner F v (w + u) =
      canonicalHermitianRealInner F v w + canonicalHermitianRealInner F v u := by
  rw [canonicalHermitianRealInner_comm F v (w + u), canonicalHermitianRealInner_add_left F w u v,
    canonicalHermitianRealInner_comm F w v, canonicalHermitianRealInner_comm F u v]

@[simp]
theorem canonicalHermitianRealInner_neg_right (v w : Fin n → F) :
    canonicalHermitianRealInner F v (-w) = -canonicalHermitianRealInner F v w := by
  simp only [canonicalHermitianRealInner_def, Pi.neg_apply, map_neg, star_neg, mul_neg,
    Complex.neg_re, Finset.sum_neg_distrib]

@[simp]
theorem canonicalHermitianNormSq_neg (v : Fin n → F) :
    canonicalHermitianNormSq F (-v) = canonicalHermitianNormSq F v := by
  simp [canonicalHermitianNormSq]

/-- `ℚ`- and `ℤ`-bilinearity of `canonicalHermitianRealInner`
(`\label{prop:qfg-hermitian-inner-properties}`). -/
theorem canonicalHermitianRealInner_rat_smul_left (q : ℚ) (v w : Fin n → F) :
    canonicalHermitianRealInner F (q • v) w = (q : ℝ) * canonicalHermitianRealInner F v w := by
  rw [canonicalHermitianRealInner_def, canonicalHermitianRealInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmap : σ ((q • v) i) = ((q : ℝ) : ℂ) * σ (v i) := by
    change σ (q • v i) = ((q : ℝ) : ℂ) * σ (v i)
    rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast, Complex.ofReal_ratCast]
  rw [hmap, mul_assoc, Complex.re_ofReal_mul]

theorem canonicalHermitianRealInner_rat_smul_right (q : ℚ) (v w : Fin n → F) :
    canonicalHermitianRealInner F v (q • w) = (q : ℝ) * canonicalHermitianRealInner F v w := by
  rw [canonicalHermitianRealInner_comm F v (q • w),
    canonicalHermitianRealInner_rat_smul_left F q w v, canonicalHermitianRealInner_comm F w v]

theorem canonicalHermitianRealInner_zsmul_left (c : ℤ) (v w : Fin n → F) :
    canonicalHermitianRealInner F (c • v) w = (c : ℝ) * canonicalHermitianRealInner F v w := by
  have heq : c • v = (c : ℚ) • v := funext fun i ↦ by simp [Rat.smul_def]
  rw [heq, canonicalHermitianRealInner_rat_smul_left, Rat.cast_intCast]

theorem canonicalHermitianNormSq_rat_smul (q : ℚ) (v : Fin n → F) :
    canonicalHermitianNormSq F (q • v) = (q : ℝ) ^ 2 * canonicalHermitianNormSq F v := by
  rw [← canonicalHermitianRealInner_self, canonicalHermitianRealInner_rat_smul_left,
    canonicalHermitianRealInner_rat_smul_right, canonicalHermitianRealInner_self]
  ring

theorem canonicalHermitianNorm_rat_smul (q : ℚ) (v : Fin n → F) :
    canonicalHermitianNorm F (q • v) = |(q : ℝ)| * canonicalHermitianNorm F v := by
  rw [canonicalHermitianNorm_def, canonicalHermitianNormSq_rat_smul,
    Real.sqrt_mul (sq_nonneg (q : ℝ)), Real.sqrt_sq_eq_abs, ← canonicalHermitianNorm_def]

/-- Polarization and parallelogram identities for `canonicalHermitianNormSq`
(`\label{prop:qfg-hermitian-inner-properties}`). -/
theorem canonicalHermitianNormSq_add (v w : Fin n → F) :
    canonicalHermitianNormSq F (v + w) =
      canonicalHermitianNormSq F v + 2 * canonicalHermitianRealInner F v w +
        canonicalHermitianNormSq F w := by
  rw [← canonicalHermitianRealInner_self, canonicalHermitianRealInner_add_left,
    canonicalHermitianRealInner_add_right, canonicalHermitianRealInner_add_right,
    canonicalHermitianRealInner_comm F w v, canonicalHermitianRealInner_self,
    canonicalHermitianRealInner_self]
  ring

theorem canonicalHermitianNormSq_sub (v w : Fin n → F) :
    canonicalHermitianNormSq F (v - w) =
      canonicalHermitianNormSq F v - 2 * canonicalHermitianRealInner F v w +
        canonicalHermitianNormSq F w := by
  rw [sub_eq_add_neg, canonicalHermitianNormSq_add, canonicalHermitianRealInner_neg_right,
    canonicalHermitianNormSq_neg]
  ring

theorem canonicalHermitianNormSq_parallelogram (v w : Fin n → F) :
    canonicalHermitianNormSq F (v + w) + canonicalHermitianNormSq F (v - w) =
      2 * (canonicalHermitianNormSq F v + canonicalHermitianNormSq F w) := by
  rw [canonicalHermitianNormSq_add, canonicalHermitianNormSq_sub]
  ring

/-- Squared Cauchy–Schwarz inequality for `canonicalHermitianRealInner`
(`\label{prop:qfg-hermitian-inner-properties}`). -/
theorem sq_canonicalHermitianRealInner_le (v w : Fin n → F) :
    canonicalHermitianRealInner F v w ^ 2 ≤
      canonicalHermitianNormSq F v * canonicalHermitianNormSq F w := by
  have hquad : ∀ t : ℝ,
      0 ≤ canonicalHermitianNormSq F v + 2 * t * canonicalHermitianRealInner F v w +
        t ^ 2 * canonicalHermitianNormSq F w := fun t ↦ by
    have hsum_nonneg :
        0 ≤ ∑ σ : (F →+* ℂ), ∑ i : Fin n,
          Complex.normSq (σ (v i) + (t : ℂ) * σ (w i)) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
    have hsum_eq :
        (∑ σ : (F →+* ℂ), ∑ i : Fin n, Complex.normSq (σ (v i) + (t : ℂ) * σ (w i))) =
          canonicalHermitianNormSq F v + 2 * t * canonicalHermitianRealInner F v w +
            t ^ 2 * canonicalHermitianNormSq F w := by
      rw [canonicalHermitianNormSq_def, canonicalHermitianRealInner_def,
        canonicalHermitianNormSq_def, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    rwa [hsum_eq] at hsum_nonneg
  set A : ℝ := canonicalHermitianNormSq F v
  set B : ℝ := canonicalHermitianRealInner F v w
  set C : ℝ := canonicalHermitianNormSq F w
  have hC_nonneg : 0 ≤ C := canonicalHermitianNormSq_nonneg F w
  rcases eq_or_lt_of_le hC_nonneg with hC0 | hC_pos
  · have hC_zero : C = 0 := hC0.symm
    have hB0 : B = 0 := by
      by_contra hB_ne
      have ht := hquad (-(A + 1) / (2 * B))
      rw [hC_zero, mul_zero, add_zero] at ht
      have hcalc : A + 2 * (-(A + 1) / (2 * B)) * B = -1 := by
        field_simp [hB_ne]
        ring
      linarith
    rw [hB0, hC_zero]
    norm_num
  · have hmul : 0 ≤ C * (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) :=
      mul_nonneg hC_pos.le (hquad (-B / C))
    have hcalc : C * (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) = A * C - B ^ 2 := by
      have hC_ne : C ≠ 0 := ne_of_gt hC_pos
      field_simp [hC_ne]
      ring
    linarith

/-- Cauchy–Schwarz and triangle inequalities (`\label{prop:qfg-hermitian-inner-properties}`). -/
theorem abs_canonicalHermitianRealInner_le (v w : Fin n → F) :
    |canonicalHermitianRealInner F v w| ≤
      canonicalHermitianNorm F v * canonicalHermitianNorm F w := by
  have hsq := Real.sqrt_le_sqrt (sq_canonicalHermitianRealInner_le F v w)
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (canonicalHermitianNormSq_nonneg F v)] at hsq

theorem canonicalHermitianNorm_add_le (v w : Fin n → F) :
    canonicalHermitianNorm F (v + w) ≤
      canonicalHermitianNorm F v + canonicalHermitianNorm F w := by
  have hcs := le_trans (le_abs_self _) (abs_canonicalHermitianRealInner_le F v w)
  have hsq : canonicalHermitianNormSq F (v + w) ≤
      (canonicalHermitianNorm F v + canonicalHermitianNorm F w) ^ 2 := by
    calc canonicalHermitianNormSq F (v + w)
        = canonicalHermitianNormSq F v + 2 * canonicalHermitianRealInner F v w +
            canonicalHermitianNormSq F w := canonicalHermitianNormSq_add F v w
      _ ≤ canonicalHermitianNorm F v ^ 2 +
            2 * (canonicalHermitianNorm F v * canonicalHermitianNorm F w) +
            canonicalHermitianNorm F w ^ 2 := by
          rw [sq_canonicalHermitianNorm, sq_canonicalHermitianNorm]
          linarith
      _ = (canonicalHermitianNorm F v + canonicalHermitianNorm F w) ^ 2 := by ring
  have hnonneg := add_nonneg (canonicalHermitianNorm_nonneg F v) (canonicalHermitianNorm_nonneg F w)
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hnonneg)

/-- **Strict positive-definiteness** of `canonicalHermitianNormSq`
(`\label{prop:qfg-hermitian-inner-properties}`). -/
@[simp]
theorem canonicalHermitianNormSq_eq_zero_iff (v : Fin n → F) :
    canonicalHermitianNormSq F v = 0 ↔ v = 0 := by
  constructor
  · intro h0
    rw [canonicalHermitianNormSq_def] at h0
    have houter := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ ↦
      Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (σ (v i))).mp h0
    obtain ⟨σ₀⟩ := (inferInstance : Nonempty (F →+* ℂ))
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Complex.normSq_nonneg (σ₀ (v i))).mp (houter σ₀ (Finset.mem_univ σ₀))
    funext i
    have hmap0 : σ₀ (v i) = 0 := Complex.normSq_eq_zero.mp (hinner i (Finset.mem_univ i))
    exact σ₀.injective (hmap0.trans (map_zero σ₀).symm)
  · rintro rfl
    exact canonicalHermitianNormSq_zero F

theorem canonicalHermitianNormSq_pos_iff {v : Fin n → F} :
    0 < canonicalHermitianNormSq F v ↔ v ≠ 0 := by
  refine ⟨fun hpos hv ↦ ?_, fun hv ↦ ?_⟩
  · rw [hv, canonicalHermitianNormSq_zero] at hpos
    linarith
  · exact lt_of_le_of_ne (canonicalHermitianNormSq_nonneg F v)
      (Ne.symm ((canonicalHermitianNormSq_eq_zero_iff F v).not.mpr hv))

@[simp]
theorem canonicalHermitianNorm_eq_zero_iff (v : Fin n → F) :
    canonicalHermitianNorm F v = 0 ↔ v = 0 := by
  rw [canonicalHermitianNorm_def, Real.sqrt_eq_zero (canonicalHermitianNormSq_nonneg F v),
    canonicalHermitianNormSq_eq_zero_iff]

/-- **Norm-product identity**: `∏ σ : (F →+* ℂ), Complex.normSq (σ x) = (Algebra.norm ℚ x : ℝ) ^ 2`
(`\label{thm:qfg-amgm-integrality-gap}`). -/
theorem prod_normSq_complexEmbeddings_eq_sq_norm (x : F) :
    (∏ σ : (F →+* ℂ), Complex.normSq (σ x)) = (Algebra.norm ℚ x : ℝ) ^ 2 := by
  have hnormSq := congrArg Complex.normSq (Algebra.norm_eq_prod_embeddings ℚ ℂ x)
  rw [map_prod] at hnormSq
  have hequiv :
      (∏ σ : (F →+* ℂ), Complex.normSq (σ x)) =
        ∏ f : (F →ₐ[ℚ] ℂ), Complex.normSq (f x) :=
    Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ)
      (fun σ ↦ Complex.normSq (σ x)) (fun f ↦ Complex.normSq (f x)) (fun _ ↦ rfl)
  have hlhs : Complex.normSq (algebraMap ℚ ℂ (Algebra.norm ℚ x)) =
      (Algebra.norm ℚ x : ℝ) ^ 2 := by
    rw [eq_ratCast, ← Complex.ofReal_ratCast, Complex.normSq_ofReal]
    ring
  rw [hequiv, ← hnormSq, hlhs]

theorem one_le_prod_normSq_of_ringOfIntegers_ne_zero {a : 𝓞 F} (ha : a ≠ 0) :
    (1 : ℝ) ≤ ∏ σ : (F →+* ℂ), Complex.normSq (σ (a : F)) := by
  rw [prod_normSq_complexEmbeddings_eq_sq_norm]
  have hnorm_ge_one : (1 : ℝ) ≤ |(Algebra.norm ℚ (a : F) : ℝ)| := by
    rw [← Algebra.coe_norm_int]
    exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr ha)
  calc (1 : ℝ)
      = 1 ^ 2 := by norm_num
    _ ≤ |(Algebra.norm ℚ (a : F) : ℝ)| ^ 2 := pow_le_pow_left₀ zero_le_one hnorm_ge_one 2
    _ = (Algebra.norm ℚ (a : F) : ℝ) ^ 2 := sq_abs _

/-- **Scalar arithmetic AM–GM integrality gap** (`\label{thm:qfg-amgm-integrality-gap}`). -/
theorem finrank_le_sum_normSq_of_ringOfIntegers_ne_zero {a : 𝓞 F} (ha : a ≠ 0) :
    (Module.finrank ℚ F : ℝ) ≤ ∑ σ : (F →+* ℂ), Complex.normSq (σ (a : F)) := by
  set d : ℕ := Module.finrank ℚ F
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  let w : (F →+* ℂ) → ℝ := fun _ ↦ (d : ℝ)⁻¹
  let z : (F →+* ℂ) → ℝ := fun σ ↦ Complex.normSq (σ (a : F))
  have hw_nonneg : ∀ σ ∈ (Finset.univ : Finset (F →+* ℂ)), 0 ≤ w σ :=
    fun _ _ ↦ inv_nonneg.mpr hd_pos.le
  have hw_sum : ∑ σ ∈ (Finset.univ : Finset (F →+* ℂ)), w σ = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card F ℂ,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ hd_ne
  have hz_nonneg : ∀ σ ∈ (Finset.univ : Finset (F →+* ℂ)), 0 ≤ z σ :=
    fun σ _ ↦ Complex.normSq_nonneg (σ (a : F))
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw_nonneg hw_sum hz_nonneg
  have hprod_rpow := Real.finsetProd_rpow Finset.univ z hz_nonneg (d : ℝ)⁻¹
  have hone_le_rpow :
      (1 : ℝ) ≤ (∏ σ ∈ (Finset.univ : Finset (F →+* ℂ)), z σ) ^ (d : ℝ)⁻¹ := by
    calc (1 : ℝ)
        = (1 : ℝ) ^ (d : ℝ)⁻¹ := (Real.one_rpow (d : ℝ)⁻¹).symm
      _ ≤ (∏ σ ∈ (Finset.univ : Finset (F →+* ℂ)), z σ) ^ (d : ℝ)⁻¹ :=
          Real.rpow_le_rpow zero_le_one (one_le_prod_normSq_of_ringOfIntegers_ne_zero F ha)
            (inv_nonneg.mpr hd_pos.le)
  have hone_le_arith : (1 : ℝ) ≤ (d : ℝ)⁻¹ * ∑ σ : (F →+* ℂ), z σ := by
    rw [Finset.mul_sum]
    exact hone_le_rpow.trans (hprod_rpow.symm.trans_le hamgm)
  have hmul := mul_le_mul_of_nonneg_left hone_le_arith hd_pos.le
  rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul] at hmul

/-- **Arithmetic AM–GM integrality gap**: every nonzero integral vector `v : Fin n → 𝓞 F` has
canonical trace-Hermitian squared length at least `[F : ℚ]`
(`\label{thm:qfg-amgm-integrality-gap}`). -/
theorem finrank_le_canonicalHermitianNormSq_of_ne_zero {v : Fin n → 𝓞 F} (hv : v ≠ 0) :
    (Module.finrank ℚ F : ℝ) ≤ canonicalHermitianNormSq F (fun j ↦ (v j : F)) := by
  have hex : ∃ i : Fin n, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  rw [canonicalHermitianNormSq_def, Finset.sum_comm]
  exact le_trans (finrank_le_sum_normSq_of_ringOfIntegers_ne_zero F hi₀)
    (Finset.single_le_sum
      (f := fun j : Fin n ↦ ∑ σ : (F →+* ℂ), Complex.normSq (σ (v j : F)))
      (fun j _ ↦ Finset.sum_nonneg fun σ _ ↦ Complex.normSq_nonneg (σ (v j : F)))
      (Finset.mem_univ i₀))

theorem one_le_canonicalHermitianNormSq_of_ne_zero {v : Fin n → 𝓞 F} (hv : v ≠ 0) :
    (1 : ℝ) ≤ canonicalHermitianNormSq F (fun j ↦ (v j : F)) := by
  have h1 : (1 : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  exact le_trans h1 (finrank_le_canonicalHermitianNormSq_of_ne_zero F hv)

theorem one_le_canonicalHermitianNorm_of_ne_zero {v : Fin n → 𝓞 F} (hv : v ≠ 0) :
    (1 : ℝ) ≤ canonicalHermitianNorm F (fun j ↦ (v j : F)) := by
  rw [canonicalHermitianNorm_def]
  exact Real.sqrt_one.symm.trans_le
    (Real.sqrt_le_sqrt (one_le_canonicalHermitianNormSq_of_ne_zero F hv))

@[simp]
theorem canonicalHermitianNormSq_single_one (j : Fin n) :
    canonicalHermitianNormSq F (Pi.single j (1 : F)) = (Module.finrank ℚ F : ℝ) := by
  rw [canonicalHermitianNormSq_def]
  have hinner : ∀ σ : (F →+* ℂ),
      (∑ i : Fin n, Complex.normSq (σ ((Pi.single j (1 : F) : Fin n → F) i))) = 1 := fun σ ↦ by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  simp only [hinner, Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card F ℂ,
    nsmul_eq_mul, mul_one]

end CanonicalHermitianForm

/-! ### 2. Bounded-Norm Finiteness, Minkowski-Reduced Bases, and Finite Hermitian Stabilizers -/

section FieldAction

/-- Left linear action of `g : Matrix.GeneralLinearGroup (Fin n) (𝓞 F)` on `Fin n → F`
(`\label{thm:qfg-hermitian-stabilizer-finite}`). -/
def glRingOfIntegersMulVec (F : Type*) [Field F] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) (𝓞 F)) (v : Fin n → F) : Fin n → F :=
  ((g : Matrix (Fin n) (Fin n) (𝓞 F)).map (algebraMap (𝓞 F) F)) *ᵥ v

@[simp]
theorem glRingOfIntegersMulVec_one (F : Type*) [Field F] {n : ℕ} (v : Fin n → F) :
    glRingOfIntegersMulVec F (1 : Matrix.GeneralLinearGroup (Fin n) (𝓞 F)) v = v := by
  simp [glRingOfIntegersMulVec]

@[simp]
theorem glRingOfIntegersMulVec_mul (F : Type*) [Field F] {n : ℕ}
    (g h : Matrix.GeneralLinearGroup (Fin n) (𝓞 F)) (v : Fin n → F) :
    glRingOfIntegersMulVec F (g * h) v =
      glRingOfIntegersMulVec F g (glRingOfIntegersMulVec F h v) := by
  simp [glRingOfIntegersMulVec, Matrix.map_mul, Matrix.mulVec_mulVec]

@[simp]
theorem glRingOfIntegersMulVec_single_one (F : Type*) [Field F] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) (𝓞 F)) (j : Fin n) :
    glRingOfIntegersMulVec F g (Pi.single j (1 : F)) =
      fun i : Fin n ↦ ((g : Matrix (Fin n) (Fin n) (𝓞 F)) i j : F) := by
  ext i
  simp [glRingOfIntegersMulVec, Matrix.mulVec, dotProduct, Pi.single_apply]

end FieldAction

section BoundedFinitenessAndMinkowski

variable (F : Type*) [Field F] [NumberField F]

/-- **Finiteness of bounded-length integral vectors**
(`\label{thm:qfg-bounded-integral-vectors-finite}`). -/
theorem finite_integralVectors_of_canonicalHermitianNormSq_le (n : ℕ) (B : ℝ) :
    {v : Fin n → 𝓞 F | canonicalHermitianNormSq F (fun i ↦ (v i : F)) ≤ B}.Finite := by
  rcases lt_or_ge B 0 with hB_neg | hB_nonneg
  · refine Set.Finite.subset Set.finite_empty fun v hv ↦ ?_
    have hv' : canonicalHermitianNormSq F (fun i ↦ (v i : F)) ≤ B := hv
    have h0 := canonicalHermitianNormSq_nonneg F (fun i ↦ (v i : F))
    linarith
  · let S : Set (𝓞 F) := {a : 𝓞 F | ∀ σ : (F →+* ℂ), ‖σ (a : F)‖ ≤ Real.sqrt B}
    have hS_fin : S.Finite := by
      have hK_fin := NumberField.Embeddings.finite_of_norm_le F ℂ (Real.sqrt B)
      refine (hK_fin.preimage NumberField.RingOfIntegers.coe_injective.injOn).subset fun a ha ↦
        ⟨NumberField.RingOfIntegers.isIntegral_coe a, ha⟩
    refine (Set.Finite.pi fun _ : Fin n ↦ hS_fin).subset fun v hv i _ σ ↦ ?_
    have hv' : canonicalHermitianNormSq F (fun j ↦ (v j : F)) ≤ B := hv
    have hterm_le : Complex.normSq (σ (v i : F)) ≤
        canonicalHermitianNormSq F (fun j ↦ (v j : F)) := by
      rw [canonicalHermitianNormSq_def]
      have h1 := Finset.single_le_sum
        (f := fun j : Fin n ↦ Complex.normSq (σ (v j : F)))
        (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ i)
      have h2 := Finset.single_le_sum
        (f := fun τ : (F →+* ℂ) ↦ ∑ j : Fin n, Complex.normSq (τ (v j : F)))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ σ)
      exact le_trans h1 h2
    have hsq_le : ‖σ (v i : F)‖ ^ 2 ≤ B := by
      rw [← Complex.normSq_eq_norm_sq]
      exact le_trans hterm_le hv'
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq_le)

/-- Ambient `ℓ²` real normed space `EuclideanSpace ℂ ((F →+* ℂ) × Fin n)` realizing the canonical
trace-Hermitian Euclidean metric on `Fin n → F`
(`\label{thm:qfg-minkowski-basis-hermitian-lattice}`). -/
abbrev HermitianEuclideanSpace (n : ℕ) : Type _ :=
  EuclideanSpace ℂ ((F →+* ℂ) × Fin n)

/-- Canonical `ℚ`-linear embedding `Fin n → F →ₗ[ℚ] HermitianEuclideanSpace F n` sending `v` to
`((σ, i) ↦ σ (v i))` (`\label{thm:qfg-minkowski-basis-hermitian-lattice}`). -/
noncomputable def canonicalHermitianEmbedding (n : ℕ) :
    (Fin n → F) →ₗ[ℚ] HermitianEuclideanSpace F n where
  toFun v := WithLp.toLp 2 (fun p : (F →+* ℂ) × Fin n ↦ p.1 (v p.2))
  map_add' _ _ := by
    ext p
    simp
  map_smul' q v := by
    ext p
    change p.1 (q • v p.2) = q • p.1 (v p.2)
    rw [Algebra.smul_def, map_mul, Algebra.smul_def, eq_ratCast, map_ratCast, eq_ratCast]

@[simp]
theorem canonicalHermitianEmbedding_apply (n : ℕ) (v : Fin n → F) (p : (F →+* ℂ) × Fin n) :
    canonicalHermitianEmbedding F n v p = p.1 (v p.2) := rfl

theorem norm_sq_canonicalHermitianEmbedding (n : ℕ) (v : Fin n → F) :
    ‖canonicalHermitianEmbedding F n v‖ ^ 2 = canonicalHermitianNormSq F v := by
  rw [PiLp.norm_sq_eq_of_L2, canonicalHermitianNormSq_def, ← Finset.univ_product_univ,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [canonicalHermitianEmbedding_apply, Complex.normSq_eq_norm_sq]

@[simp]
theorem norm_canonicalHermitianEmbedding (n : ℕ) (v : Fin n → F) :
    ‖canonicalHermitianEmbedding F n v‖ = canonicalHermitianNorm F v := by
  rw [canonicalHermitianNorm_def, ← norm_sq_canonicalHermitianEmbedding,
    Real.sqrt_sq (norm_nonneg _)]

theorem canonicalHermitianEmbedding_injective (n : ℕ) :
    Function.Injective (canonicalHermitianEmbedding F n) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hnorm : canonicalHermitianNorm F v = 0 := by
    rw [← norm_canonicalHermitianEmbedding, hv, norm_zero]
  exact (canonicalHermitianNorm_eq_zero_iff F v).mp hnorm

/-- Canonical `ℤ`-linear map `Fin n → 𝓞 F →ₗ[ℤ] HermitianEuclideanSpace F n`
(`\label{thm:qfg-minkowski-basis-hermitian-lattice}`). -/
noncomputable def integralHermitianLinearMap (n : ℕ) :
    (Fin n → 𝓞 F) →ₗ[ℤ] HermitianEuclideanSpace F n where
  toFun v := canonicalHermitianEmbedding F n (fun i ↦ (v i : F))
  map_add' v w := by
    have hcoe : (fun i ↦ ((v + w) i : F)) = (fun i ↦ (v i : F)) + (fun i ↦ (w i : F)) :=
      funext fun _ ↦ by simp
    rw [hcoe, map_add]
  map_smul' c v := by
    have hcoe : (fun i ↦ ((c • v) i : F)) = c • (fun i ↦ (v i : F)) :=
      funext fun _ ↦ by simp
    rw [hcoe, map_zsmul]
    rfl

@[simp]
theorem integralHermitianLinearMap_apply (n : ℕ) (v : Fin n → 𝓞 F) :
    integralHermitianLinearMap F n v = canonicalHermitianEmbedding F n (fun i ↦ (v i : F)) := rfl

theorem norm_integralHermitianLinearMap (n : ℕ) (v : Fin n → 𝓞 F) :
    ‖integralHermitianLinearMap F n v‖ = canonicalHermitianNorm F (fun i ↦ (v i : F)) := by
  rw [integralHermitianLinearMap_apply, norm_canonicalHermitianEmbedding]

theorem integralHermitianLinearMap_injective (n : ℕ) :
    Function.Injective (integralHermitianLinearMap F n) := by
  intro v w hvw
  rw [integralHermitianLinearMap_apply, integralHermitianLinearMap_apply] at hvw
  have hcoe := canonicalHermitianEmbedding_injective F n hvw
  funext i
  exact NumberField.RingOfIntegers.coe_injective (congrFun hcoe i)

/-- Canonical embedded `ℤ`-submodule `Λ_{F,n} ⊆ HermitianEuclideanSpace F n` of `Fin n → 𝓞 F`
under the trace-Hermitian embedding (`\label{thm:qfg-minkowski-basis-hermitian-lattice}`). -/
noncomputable def integralHermitianLattice (n : ℕ) :
    Submodule ℤ (HermitianEuclideanSpace F n) :=
  LinearMap.range (integralHermitianLinearMap F n)

theorem one_le_norm_of_mem_integralHermitianLattice_of_ne_zero {n : ℕ}
    {x : HermitianEuclideanSpace F n} (hx : x ∈ integralHermitianLattice F n) (hx0 : x ≠ 0) :
    (1 : ℝ) ≤ ‖x‖ := by
  obtain ⟨v, rfl⟩ := hx
  have hv0 : v ≠ 0 := fun hv ↦ hx0 (by rw [hv, map_zero])
  rw [norm_integralHermitianLinearMap]
  exact one_le_canonicalHermitianNorm_of_ne_zero F hv0

/-- Discreteness of `integralHermitianLattice F n` in `HermitianEuclideanSpace F n`
(`\label{thm:qfg-minkowski-basis-hermitian-lattice}`). -/
scoped instance instDiscreteTopologyIntegralHermitianLattice (n : ℕ) :
    DiscreteTopology (integralHermitianLattice F n) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro a
  have hsingleton :
      ({a} : Set (integralHermitianLattice F n)) =
        (Subtype.val : integralHermitianLattice F n → HermitianEuclideanSpace F n) ⁻¹'
          Metric.ball (a : HermitianEuclideanSpace F n) 1 := by
    ext b
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
    refine ⟨fun h ↦ by simp [h], fun hlt ↦ ?_⟩
    by_contra hba
    have hsub_ne : (b - a : integralHermitianLattice F n).1 ≠ 0 :=
      fun h0 ↦ hba (Subtype.ext (sub_eq_zero.mp h0))
    have hge := one_le_norm_of_mem_integralHermitianLattice_of_ne_zero F (b - a).2 hsub_ne
    change 1 ≤ ‖(b : HermitianEuclideanSpace F n) - (a : HermitianEuclideanSpace F n)‖ at hge
    linarith
  rw [hsingleton]
  exact continuous_subtype_val.isOpen_preimage _ Metric.isOpen_ball

/-- Product `ℤ`-basis of `Fin n → 𝓞 F` indexed by `Fin n × Module.Free.ChooseBasisIndex ℤ (𝓞 F)`
(`\label{def:qfg-congruence-weil-restriction}`). -/
noncomputable def weilRestrictionBasis (n : ℕ) :
    Module.Basis (Fin n × Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ℤ (Fin n → 𝓞 F) :=
  (Pi.basis fun _ : Fin n ↦ NumberField.RingOfIntegers.basis F).reindex
    (Equiv.sigmaEquivProd (Fin n) (Module.Free.ChooseBasisIndex ℤ (𝓞 F)))

@[simp]
theorem weilRestrictionBasis_apply (n : ℕ)
    (p : Fin n × Module.Free.ChooseBasisIndex ℤ (𝓞 F)) :
    weilRestrictionBasis F n p = Pi.single p.1 (NumberField.RingOfIntegers.basis F p.2) := by
  simp [weilRestrictionBasis, Pi.basis_apply]

@[simp]
theorem weilRestrictionBasis_repr_apply (n : ℕ) (v : Fin n → 𝓞 F)
    (p : Fin n × Module.Free.ChooseBasisIndex ℤ (𝓞 F)) :
    (weilRestrictionBasis F n).repr v p =
      (NumberField.RingOfIntegers.basis F).repr (v p.1) p.2 := by
  simp [weilRestrictionBasis, Pi.basis_repr]

/-- Canonical `ℤ`-basis of `integralHermitianLattice F n` of rank `n * [F : ℚ]`
(`\label{thm:qfg-minkowski-basis-hermitian-lattice}`). -/
noncomputable def integralHermitianCanonicalBasis (n : ℕ) :
    Module.Basis (Fin (n * Module.finrank ℚ F)) ℤ (integralHermitianLattice F n) := by
  let eRange : (Fin n → 𝓞 F) ≃ₗ[ℤ] integralHermitianLattice F n :=
    LinearEquiv.ofInjective (integralHermitianLinearMap F n)
      (integralHermitianLinearMap_injective F n)
  have hcard : Fintype.card (Fin n × Module.Free.ChooseBasisIndex ℤ (𝓞 F)) =
      n * Module.finrank ℚ F := by
    rw [Fintype.card_prod, Fintype.card_fin, ← Module.finrank_eq_card_chooseBasisIndex ℤ (𝓞 F),
      NumberField.RingOfIntegers.rank F]
  exact ((weilRestrictionBasis F n).map eRange).reindex (Fintype.equivFinOfCardEq hcard)

/-- **Existence of Minkowski-reduced `ℤ`-bases on `integralHermitianLattice F n`**
(`\label{thm:qfg-minkowski-basis-hermitian-lattice}`). -/
theorem exists_isMinkowskiBasis_integralHermitianLattice (n : ℕ) :
    ∃ b : Module.Basis (Fin (n * Module.finrank ℚ F)) ℤ (integralHermitianLattice F n),
      ZLattice.IsMinkowskiBasis b :=
  ZLattice.exists_isMinkowskiBasis_of_basis (integralHermitianCanonicalBasis F n)

/-- Specialization at `n = 1`: the canonically embedded ring of integers
`integralHermitianLattice F 1` admits a Minkowski-reduced `ℤ`-basis of rank `[F : ℚ]`
(`\label{thm:qfg-minkowski-basis-hermitian-lattice}`). -/
theorem exists_isMinkowskiBasis_ringOfIntegersHermitianLattice :
    ∃ b : Module.Basis (Fin (Module.finrank ℚ F)) ℤ (integralHermitianLattice F 1),
      ZLattice.IsMinkowskiBasis b := by
  obtain ⟨b₀, hb₀⟩ := exists_isMinkowskiBasis_integralHermitianLattice F 1
  have hrk : 1 * Module.finrank ℚ F = Module.finrank ℚ F := one_mul _
  exact ⟨b₀.reindex (finCongr hrk), (ZLattice.isMinkowskiBasis_reindex_finCongr b₀ hrk).mpr hb₀⟩

/-- **Finiteness of column-bounded matrices in `GL_n(𝓞 F)`**
(`\label{thm:qfg-hermitian-stabilizer-finite}`). -/
theorem finite_gl_ringOfIntegers_of_col_canonicalHermitianNormSq_le (n : ℕ) (B : ℝ) :
    {g : Matrix.GeneralLinearGroup (Fin n) (𝓞 F) |
      ∀ j : Fin n,
        canonicalHermitianNormSq F
          (fun i : Fin n ↦ ((g : Matrix (Fin n) (Fin n) (𝓞 F)) i j : F)) ≤ B}.Finite := by
  let Svec : Set (Fin n → 𝓞 F) :=
    {v : Fin n → 𝓞 F | canonicalHermitianNormSq F (fun i ↦ (v i : F)) ≤ B}
  have hpi_fin : (Set.pi Set.univ fun _ : Fin n ↦ Svec).Finite :=
    Set.Finite.pi fun _ ↦ finite_integralVectors_of_canonicalHermitianNormSq_le F n B
  let colMap : Matrix.GeneralLinearGroup (Fin n) (𝓞 F) → (Fin n → Fin n → 𝓞 F) :=
    fun g j i ↦ (g : Matrix (Fin n) (Fin n) (𝓞 F)) i j
  have hcol_inj : Function.Injective colMap := fun g₁ g₂ h ↦
    Matrix.GeneralLinearGroup.ext fun i j ↦ congrFun (congrFun h j) i
  exact (hpi_fin.preimage hcol_inj.injOn).subset fun g hg j _ ↦ hg j

/-- Subgroup of `GL_n(𝓞 F)` preserving `canonicalHermitianNormSq` on `Fin n → F`
(`\label{thm:qfg-hermitian-stabilizer-finite}`). -/
noncomputable def hermitianStabilizerSubgroup (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) (𝓞 F)) where
  carrier := {g | ∀ v : Fin n → F,
    canonicalHermitianNormSq F (glRingOfIntegersMulVec F g v) = canonicalHermitianNormSq F v}
  one_mem' v := by rw [glRingOfIntegersMulVec_one]
  mul_mem' {g h} hg hh v := by rw [glRingOfIntegersMulVec_mul, hg, hh]
  inv_mem' {g} hg v := by
    have hinv := hg (glRingOfIntegersMulVec F g⁻¹ v)
    rw [← glRingOfIntegersMulVec_mul, mul_inv_cancel, glRingOfIntegersMulVec_one] at hinv
    exact hinv.symm

@[simp]
theorem mem_hermitianStabilizerSubgroup_iff {n : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n) (𝓞 F)} :
    g ∈ hermitianStabilizerSubgroup F n ↔
      ∀ v : Fin n → F,
        canonicalHermitianNormSq F (glRingOfIntegersMulVec F g v) =
          canonicalHermitianNormSq F v := Iff.rfl

/-- **Finiteness of Hermitian stabilizers in `GL_n(𝓞 F)`**
(`\label{thm:qfg-hermitian-stabilizer-finite}`). -/
theorem finite_hermitianStabilizer_gl_ringOfIntegers (n : ℕ) :
    (hermitianStabilizerSubgroup F n : Set (Matrix.GeneralLinearGroup (Fin n) (𝓞 F))).Finite := by
  refine (finite_gl_ringOfIntegers_of_col_canonicalHermitianNormSq_le F n
    (Module.finrank ℚ F : ℝ)).subset fun g hg j ↦ ?_
  have hcol := hg (Pi.single j (1 : F))
  rw [glRingOfIntegersMulVec_single_one, canonicalHermitianNormSq_single_one] at hcol
  exact hcol.le

scoped instance instFiniteHermitianStabilizerSubgroup (n : ℕ) :
    Finite (hermitianStabilizerSubgroup F n) :=
  (finite_hermitianStabilizer_gl_ringOfIntegers F n).to_subtype

end BoundedFinitenessAndMinkowski

/-! ### 3. Weil-Restriction Arithmetic Congruence Subgroups `Γ_n(𝓞 F, m)` and Torsion-Freeness -/

section CongruenceDefs

variable (F : Type*) [Field F]

/-- Entrywise reduction homomorphism from `GL_n(𝓞 F)` to `GL_n(𝓞 F ⧸ Ideal.span {(m : 𝓞 F)})`
(`\label{def:qfg-congruence-weil-restriction}`). -/
def ringOfIntegersModHom (n m : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) (𝓞 F) →*
      Matrix.GeneralLinearGroup (Fin n) (𝓞 F ⧸ Ideal.span {(m : 𝓞 F)}) :=
  Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {(m : 𝓞 F)}))

@[simp]
theorem ringOfIntegersModHom_apply (n m : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) (𝓞 F))
    (i j : Fin n) :
    ringOfIntegersModHom F n m g i j =
      Ideal.Quotient.mk (Ideal.span {(m : 𝓞 F)}) ((g : Matrix (Fin n) (Fin n) (𝓞 F)) i j) := rfl

/-- Level-`m` principal congruence subgroup `Γ_n(𝓞 F, m)` of `GL_n(𝓞 F)`
(`\label{def:qfg-congruence-weil-restriction}`). -/
def ringOfIntegersCongruenceSubgroup (n m : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) (𝓞 F)) :=
  (ringOfIntegersModHom F n m).ker

scoped instance instNormalRingOfIntegersCongruenceSubgroup (n m : ℕ) :
    (ringOfIntegersCongruenceSubgroup F n m).Normal :=
  (ringOfIntegersModHom F n m).normal_ker

@[simp]
theorem mem_ringOfIntegersCongruenceSubgroup_iff {n m : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n) (𝓞 F)} :
    g ∈ ringOfIntegersCongruenceSubgroup F n m ↔ ringOfIntegersModHom F n m g = 1 := Iff.rfl

/-- Entrywise divisibility characterization of `ringOfIntegersCongruenceSubgroup F n m`
(`\label{prop:qfg-weil-restriction-congruence}`). -/
theorem mem_ringOfIntegersCongruenceSubgroup_iff_dvd_sub {n m : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n) (𝓞 F)} :
    g ∈ ringOfIntegersCongruenceSubgroup F n m ↔
      ∀ i j : Fin n,
        (m : 𝓞 F) ∣ (g : Matrix (Fin n) (Fin n) (𝓞 F)) i j -
          (1 : Matrix (Fin n) (Fin n) (𝓞 F)) i j := by
  rw [mem_ringOfIntegersCongruenceSubgroup_iff, Matrix.GeneralLinearGroup.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  have hone :
      (1 : Matrix.GeneralLinearGroup (Fin n) (𝓞 F ⧸ Ideal.span {(m : 𝓞 F)})) i j =
        Ideal.Quotient.mk (Ideal.span {(m : 𝓞 F)}) ((1 : Matrix (Fin n) (Fin n) (𝓞 F)) i j) := by
    change (1 : Matrix (Fin n) (Fin n) (𝓞 F ⧸ Ideal.span {(m : 𝓞 F)})) i j = _
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Matrix.one_apply_ne hij]
  rw [ringOfIntegersModHom_apply, hone, ← sub_eq_zero, ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

@[simp]
theorem ringOfIntegersCongruenceSubgroup_zero (n : ℕ) :
    ringOfIntegersCongruenceSubgroup F n 0 = ⊥ := by
  ext g
  rw [mem_ringOfIntegersCongruenceSubgroup_iff_dvd_sub, Subgroup.mem_bot,
    Matrix.GeneralLinearGroup.ext_iff]
  exact forall₂_congr fun _ _ ↦ by simp [sub_eq_zero]

@[simp]
theorem ringOfIntegersCongruenceSubgroup_one (n : ℕ) :
    ringOfIntegersCongruenceSubgroup F n 1 = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [mem_ringOfIntegersCongruenceSubgroup_iff_dvd_sub]
  exact fun _ _ ↦ by simp

theorem ringOfIntegersCongruenceSubgroup_le_of_dvd {n d m : ℕ} (hdm : d ∣ m) :
    ringOfIntegersCongruenceSubgroup F n m ≤ ringOfIntegersCongruenceSubgroup F n d := by
  intro g hg
  rw [mem_ringOfIntegersCongruenceSubgroup_iff_dvd_sub] at hg ⊢
  intro i j
  obtain ⟨c, rfl⟩ := hdm
  exact dvd_trans ⟨(c : 𝓞 F), by simp [Nat.cast_mul]⟩ (hg i j)

end CongruenceDefs

section WeilRestrictionAndCongruence

variable (F : Type*) [Field F] [NumberField F]

/-- Matrix Weil-restriction ring homomorphism from `Matrix (Fin n) (Fin n) (𝓞 F)` to integral
matrices indexed by `Fin n × Module.Free.ChooseBasisIndex ℤ (𝓞 F)`
(`\label{def:qfg-congruence-weil-restriction}`). -/
noncomputable def weilRestrictionMatrixRingHom (n : ℕ) :
    Matrix (Fin n) (Fin n) (𝓞 F) →+*
      Matrix (Fin n × Module.Free.ChooseBasisIndex ℤ (𝓞 F))
        (Fin n × Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ℤ :=
  (LinearMap.toMatrixAlgEquiv (weilRestrictionBasis F n)).toRingHom.comp
    { toFun := fun A ↦ (Matrix.mulVecLin A).restrictScalars ℤ
      map_one' := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp
      map_mul' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by simp
      map_zero' := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ by simp }

/-- Explicit entry formula for `weilRestrictionMatrixRingHom F n`
(`\label{def:qfg-congruence-weil-restriction}`). -/
theorem weilRestrictionMatrixRingHom_apply (n : ℕ) (A : Matrix (Fin n) (Fin n) (𝓞 F))
    (p q : Fin n × Module.Free.ChooseBasisIndex ℤ (𝓞 F)) :
    weilRestrictionMatrixRingHom F n A p q =
      (NumberField.RingOfIntegers.basis F).repr
        (A p.1 q.1 * NumberField.RingOfIntegers.basis F q.2) p.2 := by
  change LinearMap.toMatrixAlgEquiv (weilRestrictionBasis F n)
      ((Matrix.mulVecLin A).restrictScalars ℤ) p q = _
  rw [LinearMap.toMatrixAlgEquiv_apply, LinearMap.coe_restrictScalars, Matrix.mulVecLin_apply,
    weilRestrictionBasis_apply, weilRestrictionBasis_repr_apply]
  have hvec :
      (A *ᵥ Pi.single q.1 (NumberField.RingOfIntegers.basis F q.2)) p.1 =
        A p.1 q.1 * NumberField.RingOfIntegers.basis F q.2 := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hvec]

theorem weilRestrictionMatrixRingHom_injective (n : ℕ) :
    Function.Injective (weilRestrictionMatrixRingHom F n) := by
  intro A B hAB
  have hlin := (LinearMap.toMatrixAlgEquiv (weilRestrictionBasis F n)).injective hAB
  ext i j
  have happ := congrFun (LinearMap.congr_fun hlin (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using happ

/-- **Weil-restriction group homomorphism** from `GL_n(𝓞 F)` to
`GL (Fin n × Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ℤ`
(`\label{def:qfg-congruence-weil-restriction}`). -/
noncomputable def weilRestrictionHom (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) (𝓞 F) →*
      Matrix.GeneralLinearGroup (Fin n × Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ℤ :=
  Units.map (weilRestrictionMatrixRingHom F n).toMonoidHom

@[simp]
theorem coe_weilRestrictionHom (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) (𝓞 F)) :
    (weilRestrictionHom F n g :
      Matrix (Fin n × Module.Free.ChooseBasisIndex ℤ (𝓞 F))
        (Fin n × Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ℤ) =
      weilRestrictionMatrixRingHom F n (g : Matrix (Fin n) (Fin n) (𝓞 F)) := rfl

theorem weilRestrictionHom_injective (n : ℕ) :
    Function.Injective (weilRestrictionHom F n) :=
  Units.map_injective (weilRestrictionMatrixRingHom_injective F n)

/-- **Exact congruence compatibility of Weil restriction**: `g ∈ Γ_n(𝓞 F, m)` if and only if
`weilRestrictionHom F n g` lies in the level-`m` integral principal congruence subgroup
(`\label{prop:qfg-weil-restriction-congruence}`). -/
theorem mem_ringOfIntegersCongruenceSubgroup_iff_weilRestrictionHom_mem {n m : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n) (𝓞 F)} :
    g ∈ ringOfIntegersCongruenceSubgroup F n m ↔
      weilRestrictionHom F n g ∈
        Matrix.GeneralLinearGroup.principalCongruenceSubgroup
          (Fin n × Module.Free.ChooseBasisIndex ℤ (𝓞 F)) m := by
  rw [mem_ringOfIntegersCongruenceSubgroup_iff_dvd_sub,
    Matrix.GeneralLinearGroup.mem_principalCongruenceSubgroup_iff_dvd_sub]
  let ι := Fin n × Module.Free.ChooseBasisIndex ℤ (𝓞 F)
  let D : Matrix (Fin n) (Fin n) (𝓞 F) :=
    (g : Matrix (Fin n) (Fin n) (𝓞 F)) - (1 : Matrix (Fin n) (Fin n) (𝓞 F))
  have hRD (p q : ι) :
      (weilRestrictionHom F n g : Matrix ι ι ℤ) p q - (1 : Matrix ι ι ℤ) p q =
        weilRestrictionMatrixRingHom F n D p q := by
    rw [coe_weilRestrictionHom, ← Matrix.sub_apply, ← map_one (weilRestrictionMatrixRingHom F n),
      ← map_sub]
  constructor
  · intro hD p q
    rw [hRD p q, weilRestrictionMatrixRingHom_apply]
    obtain ⟨c, hc⟩ := hD p.1 q.1
    have hDpq : D p.1 q.1 = (m : 𝓞 F) * c := hc
    have hsmul :
        D p.1 q.1 * NumberField.RingOfIntegers.basis F q.2 =
          (m : ℤ) • (c * NumberField.RingOfIntegers.basis F q.2) := by
      rw [hDpq, zsmul_eq_mul, Int.cast_natCast, mul_assoc]
    rw [hsmul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right (m : ℤ) _
  · intro hRD_dvd i j
    let b := NumberField.RingOfIntegers.basis F
    have hcoord_dvd : ∀ α : Module.Free.ChooseBasisIndex ℤ (𝓞 F),
        (m : ℤ) ∣ b.repr (D i j) α := fun α ↦ by
      have hD_expand :
          D i j = ∑ β : Module.Free.ChooseBasisIndex ℤ (𝓞 F), b.repr 1 β • (D i j * b β) := by
        calc D i j
            = D i j * ∑ β, b.repr 1 β • b β := by
                conv_lhs => rw [← mul_one (D i j), ← b.sum_repr 1]
          _ = ∑ β, D i j * (b.repr 1 β • b β) := Finset.mul_sum _ _ _
          _ = ∑ β, b.repr 1 β • (D i j * b β) :=
                Finset.sum_congr rfl fun β _ ↦ mul_smul_comm _ _ _
      have hrepr_sum :
          b.repr (D i j) α =
            ∑ β : Module.Free.ChooseBasisIndex ℤ (𝓞 F),
              b.repr 1 β * b.repr (D i j * b β) α := by
        conv_lhs => rw [← b.coord_apply, hD_expand]
        rw [map_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [map_zsmul, zsmul_eq_mul, Int.cast_id, b.coord_apply]
      rw [hrepr_sum]
      refine Finset.dvd_sum fun β _ ↦ ?_
      have hdvd_pq := hRD_dvd (i, α) (j, β)
      rw [hRD (i, α) (j, β), weilRestrictionMatrixRingHom_apply] at hdvd_pq
      exact dvd_mul_of_dvd_right hdvd_pq (b.repr 1 β)
    let qCoord : Module.Free.ChooseBasisIndex ℤ (𝓞 F) → ℤ :=
      fun α ↦ b.repr (D i j) α / (m : ℤ)
    refine ⟨∑ α : Module.Free.ChooseBasisIndex ℤ (𝓞 F), qCoord α • b α, ?_⟩
    change D i j = _
    calc D i j
        = ∑ α, b.repr (D i j) α • b α := (b.sum_repr (D i j)).symm
      _ = ∑ α, ((m : ℤ) * qCoord α) • b α :=
            Finset.sum_congr rfl fun α _ ↦ by rw [Int.mul_ediv_cancel' (hcoord_dvd α)]
      _ = ∑ α, (m : 𝓞 F) * (qCoord α • b α) :=
            Finset.sum_congr rfl fun α _ ↦ by rw [mul_smul, zsmul_eq_mul, Int.cast_natCast]
      _ = (m : 𝓞 F) * ∑ α, qCoord α • b α := (Finset.mul_sum _ _ _).symm

theorem comap_principalCongruenceSubgroup_weilRestrictionHom (n m : ℕ) :
    (Matrix.GeneralLinearGroup.principalCongruenceSubgroup
      (Fin n × Module.Free.ChooseBasisIndex ℤ (𝓞 F)) m).comap (weilRestrictionHom F n) =
      ringOfIntegersCongruenceSubgroup F n m := by
  ext g
  exact (mem_ringOfIntegersCongruenceSubgroup_iff_weilRestrictionHom_mem F).symm

/-- For `m ≠ 0`, `𝓞 F ⧸ Ideal.span {(m : 𝓞 F)}` and `GL_n(𝓞 F ⧸ Ideal.span {(m : 𝓞 F)})` are
finite (`\label{prop:qfg-weil-restriction-congruence}`). -/
theorem finite_quotient_ringOfIntegers_span_nat {m : ℕ} (hm : m ≠ 0) :
    Finite (𝓞 F ⧸ Ideal.span {(m : 𝓞 F)}) := by
  have hm_cast : (m : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hm
  exact Ring.HasFiniteQuotients.finiteQuotient (by simp [hm_cast])

theorem finite_gl_quotient_ringOfIntegers_span_nat (n : ℕ) {m : ℕ} (hm : m ≠ 0) :
    Finite (Matrix.GeneralLinearGroup (Fin n) (𝓞 F ⧸ Ideal.span {(m : 𝓞 F)})) := by
  have : Finite (𝓞 F ⧸ Ideal.span {(m : 𝓞 F)}) :=
    finite_quotient_ringOfIntegers_span_nat F hm
  infer_instance

/-- **Finite index of `ringOfIntegersCongruenceSubgroup F n m` for `m ≠ 0`**
(`\label{prop:qfg-weil-restriction-congruence}`). -/
theorem finiteIndex_ringOfIntegersCongruenceSubgroup (n : ℕ) {m : ℕ} (hm : m ≠ 0) :
    (ringOfIntegersCongruenceSubgroup F n m).FiniteIndex := by
  have : Finite (Matrix.GeneralLinearGroup (Fin n) (𝓞 F ⧸ Ideal.span {(m : 𝓞 F)})) :=
    finite_gl_quotient_ringOfIntegers_span_nat F n hm
  exact Subgroup.finiteIndex_ker (ringOfIntegersModHom F n m)

scoped instance instFiniteIndexRingOfIntegersCongruenceSubgroup (n m : ℕ) [NeZero m] :
    (ringOfIntegersCongruenceSubgroup F n m).FiniteIndex :=
  finiteIndex_ringOfIntegersCongruenceSubgroup F n (NeZero.ne m)

/-- Elementwise Minkowski–Borel–Serre torsion-freeness (`m ≥ 3`)
(`\label{thm:qfg-minkowski-borel-serre-torsion-free}`). -/
theorem eq_one_of_mem_ringOfIntegersCongruenceSubgroup_of_pow_eq_one {n m k : ℕ} (hm : 3 ≤ m)
    {g : Matrix.GeneralLinearGroup (Fin n) (𝓞 F)}
    (hg : g ∈ ringOfIntegersCongruenceSubgroup F n m) (hk : k ≠ 0) (hgk : g ^ k = 1) :
    g = 1 := by
  have hgZ := (mem_ringOfIntegersCongruenceSubgroup_iff_weilRestrictionHom_mem F).mp hg
  have hpowZ : (weilRestrictionHom F n g) ^ k = 1 := by rw [← map_pow, hgk, map_one]
  have heq1 :=
    Matrix.GeneralLinearGroup.eq_one_of_mem_principalCongruenceSubgroup_of_pow_eq_one hm hgZ hk
      hpowZ
  exact weilRestrictionHom_injective F n (heq1.trans (map_one _).symm)

theorem not_isOfFinOrder_of_mem_ringOfIntegersCongruenceSubgroup {n m : ℕ} (hm : 3 ≤ m)
    {g : Matrix.GeneralLinearGroup (Fin n) (𝓞 F)}
    (hg : g ∈ ringOfIntegersCongruenceSubgroup F n m) (hg1 : g ≠ 1) :
    ¬ IsOfFinOrder g := by
  intro hfin
  obtain ⟨k, hk_pos, hgk⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  exact hg1 (eq_one_of_mem_ringOfIntegersCongruenceSubgroup_of_pow_eq_one F hm hg
    (Nat.ne_of_gt hk_pos) hgk)

/-- **Minkowski–Borel–Serre arithmetic torsion-freeness**: for every number field `F`, every
`n : ℕ`, and every `m ≥ 3`, `ringOfIntegersCongruenceSubgroup F n m` is torsion-free
(`\label{thm:qfg-minkowski-borel-serre-torsion-free}`). -/
theorem isMulTorsionFree_ringOfIntegersCongruenceSubgroup (n : ℕ) {m : ℕ} (hm : 3 ≤ m) :
    IsMulTorsionFree ↥(ringOfIntegersCongruenceSubgroup F n m) := by
  refine IsMulTorsionFree.of_not_isOfFinOrder fun g hg1 hfin ↦ ?_
  have hg1' : (g : Matrix.GeneralLinearGroup (Fin n) (𝓞 F)) ≠ 1 := fun h ↦ hg1 (Subtype.ext h)
  obtain ⟨k, hk_pos, hgk⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hfin' : IsOfFinOrder (g : Matrix.GeneralLinearGroup (Fin n) (𝓞 F)) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk_pos, congrArg Subtype.val hgk⟩
  exact not_isOfFinOrder_of_mem_ringOfIntegersCongruenceSubgroup F hm g.2 hg1' hfin'

theorem inf_ringOfIntegersCongruenceSubgroup_eq_bot_of_finite {n : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (𝓞 F))) [Finite H] {m : ℕ} (hm : 3 ≤ m) :
    H ⊓ ringOfIntegersCongruenceSubgroup F n m = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  obtain ⟨k, hk_pos, hgk⟩ :=
    isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨g, hg.1⟩ : H))
  exact eq_one_of_mem_ringOfIntegersCongruenceSubgroup_of_pow_eq_one F hm hg.2
    (Nat.ne_of_gt hk_pos) (congrArg Subtype.val hgk)

/-- Faithful reduction modulo `(m : 𝓞 F)` (`m ≥ 3`) on finite subgroups of `GL_n(𝓞 F)`
(`\label{thm:qfg-minkowski-borel-serre-torsion-free}`). -/
theorem injective_ringOfIntegersModHom_restrict_of_finite {n : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (𝓞 F))) [Finite H] {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective ((ringOfIntegersModHom F n m).domRestrict H) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have hmem : (x : Matrix.GeneralLinearGroup (Fin n) (𝓞 F)) ∈
      H ⊓ ringOfIntegersCongruenceSubgroup F n m := ⟨x.2, hx⟩
  rw [inf_ringOfIntegersCongruenceSubgroup_eq_bot_of_finite F H hm, Subgroup.mem_bot] at hmem
  exact Subtype.ext hmem

/-- **Faithful modulo-`3` reduction of finite subgroups of `GL_n(𝓞 F)`**
(`\label{thm:qfg-minkowski-borel-serre-torsion-free}`). -/
theorem injective_ringOfIntegersModHom_three_restrict_of_finite {n : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (𝓞 F))) [Finite H] :
    Function.Injective ((ringOfIntegersModHom F n 3).domRestrict H) :=
  injective_ringOfIntegersModHom_restrict_of_finite F H (by decide)

theorem natCard_dvd_natCard_mod_three_of_finite {n : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (𝓞 F))) [Finite H] :
    Nat.card H ∣
      Nat.card (Matrix.GeneralLinearGroup (Fin n) (𝓞 F ⧸ Ideal.span {(3 : 𝓞 F)})) := by
  have : Finite (Matrix.GeneralLinearGroup (Fin n) (𝓞 F ⧸ Ideal.span {(3 : 𝓞 F)})) :=
    finite_gl_quotient_ringOfIntegers_span_nat F n (by decide)
  let f : H →* H.map (ringOfIntegersModHom F n 3) :=
    { toFun := fun x ↦ ⟨ringOfIntegersModHom F n 3 x.1, x.1, x.2, rfl⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
  have hf_bij : Function.Bijective f :=
    ⟨fun _ _ h ↦ injective_ringOfIntegersModHom_three_restrict_of_finite F H
        (congrArg Subtype.val h),
     fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf_bij)]
  exact Subgroup.card_subgroup_dvd_card (H.map (ringOfIntegersModHom F n 3))

/-- **Uniform finite-subgroup order bound in `GL_n(𝓞 F)`**
(`\label{thm:qfg-minkowski-borel-serre-torsion-free}`). -/
theorem natCard_le_natCard_mod_three_of_finite {n : ℕ}
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (𝓞 F))) [Finite H] :
    Nat.card H ≤
      Nat.card (Matrix.GeneralLinearGroup (Fin n) (𝓞 F ⧸ Ideal.span {(3 : 𝓞 F)})) := by
  have : Finite (Matrix.GeneralLinearGroup (Fin n) (𝓞 F ⧸ Ideal.span {(3 : 𝓞 F)})) :=
    finite_gl_quotient_ringOfIntegers_span_nat F n (by decide)
  exact Nat.le_of_dvd Nat.card_pos (natCard_dvd_natCard_mod_three_of_finite F H)

end WeilRestrictionAndCongruence

/-! ### 4. Concrete Rational Witnesses and Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- Over `ℚ`, `canonicalHermitianRealInner` and `canonicalHermitianNormSq` reduce to standard
Euclidean inner products (`\label{prop:qfg-hermitian-witnesses-sharpness}`). -/
@[simp]
theorem canonicalHermitianRealInner_rat_eq {n : ℕ} (v w : Fin n → ℚ) :
    canonicalHermitianRealInner ℚ v w = ∑ i : Fin n, (v i : ℝ) * (w i : ℝ) := by
  rw [canonicalHermitianRealInner_def]
  have hcard : Fintype.card (ℚ →+* ℂ) = 1 := by
    rw [NumberField.Embeddings.card ℚ ℂ, Module.finrank_self]
  have hconst : ∀ σ : (ℚ →+* ℂ),
      (∑ i : Fin n, (σ (v i) * star (σ (w i))).re) =
        ∑ i : Fin n, (v i : ℝ) * (w i : ℝ) := fun σ ↦ by
    have hσ : ∀ q : ℚ, σ q = ((q : ℝ) : ℂ) := fun q ↦ by
      simp [eq_ratCast, Complex.ofReal_ratCast]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hσ (v i), hσ (w i)]
    simp [Complex.mul_re]
  simp only [hconst, Finset.sum_const, Finset.card_univ, hcard, one_smul]

@[simp]
theorem canonicalHermitianNormSq_rat_eq {n : ℕ} (v : Fin n → ℚ) :
    canonicalHermitianNormSq ℚ v = ∑ i : Fin n, (v i : ℝ) ^ 2 := by
  rw [← canonicalHermitianRealInner_self, canonicalHermitianRealInner_rat_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Integral vector `(1, 0)` in `(𝓞 ℚ)^2` (`\label{prop:qfg-hermitian-witnesses-sharpness}`). -/
def ratIntegralStdVec0 : Fin 2 → 𝓞 ℚ := ![1, 0]

/-- Integral vector `(3, 4)` in `(𝓞 ℚ)^2` (`\label{prop:qfg-hermitian-witnesses-sharpness}`). -/
def ratIntegralPythagoreanVec : Fin 2 → 𝓞 ℚ := ![3, 4]

theorem canonicalHermitianNormSq_ratIntegralStdVec0 :
    canonicalHermitianNormSq ℚ (fun i ↦ (ratIntegralStdVec0 i : ℚ)) = 1 := by
  rw [canonicalHermitianNormSq_rat_eq, Fin.sum_univ_two]
  simp [ratIntegralStdVec0]

theorem canonicalHermitianNormSq_ratIntegralPythagoreanVec :
    canonicalHermitianNormSq ℚ (fun i ↦ (ratIntegralPythagoreanVec i : ℚ)) = 25 := by
  rw [canonicalHermitianNormSq_rat_eq, Fin.sum_univ_two]
  simp only [ratIntegralPythagoreanVec, Matrix.cons_val_zero, Matrix.cons_val_one, map_ofNat,
    Rat.cast_ofNat]
  norm_num

theorem canonicalHermitianNorm_ratIntegralPythagoreanVec :
    canonicalHermitianNorm ℚ (fun i ↦ (ratIntegralPythagoreanVec i : ℚ)) = 5 := by
  rw [canonicalHermitianNorm_def, canonicalHermitianNormSq_ratIntegralPythagoreanVec]
  have h25 : (25 : ℝ) = 5 ^ 2 := by norm_num
  rw [h25, Real.sqrt_sq (by norm_num)]

theorem twoByTwo_mul_eq_one {R : Type*} [CommRing R] (a b c d a' b' c' d' : R)
    (h00 : a * a' + b * c' = 1) (h01 : a * b' + b * d' = 0)
    (h10 : c * a' + d * c' = 0) (h11 : c * b' + d * d' = 1) :
    Matrix.of ![![a, b], ![c, d]] * Matrix.of ![![a', b'], ![c', d']] = 1 := by
  ext i j
  fin_cases i
  · fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h00
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h01
  · fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h10
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h11

/-- Coordinate-swap involution `S` in `GL_2(𝓞 ℚ)`
(`\label{prop:qfg-hermitian-witnesses-sharpness}`). -/
def ratSwapGL2 : Matrix.GeneralLinearGroup (Fin 2) (𝓞 ℚ) where
  val := Matrix.of ![![0, 1], ![1, 0]]
  inv := Matrix.of ![![0, 1], ![1, 0]]
  val_inv := twoByTwo_mul_eq_one 0 1 1 0 0 1 1 0 (by ring) (by ring) (by ring) (by ring)
  inv_val := twoByTwo_mul_eq_one 0 1 1 0 0 1 1 0 (by ring) (by ring) (by ring) (by ring)

theorem ratSwapGL2_mem_hermitianStabilizerSubgroup :
    ratSwapGL2 ∈ hermitianStabilizerSubgroup ℚ 2 := by
  intro v
  rw [canonicalHermitianNormSq_rat_eq, canonicalHermitianNormSq_rat_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [glRingOfIntegersMulVec, ratSwapGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero,
    map_one, zero_mul, one_mul, zero_add, add_zero]
  ring

theorem neg_one_mem_hermitianStabilizerSubgroup (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    (-1 : Matrix.GeneralLinearGroup (Fin n) (𝓞 F)) ∈ hermitianStabilizerSubgroup F n := by
  intro v
  have hneg : glRingOfIntegersMulVec F (-1) v = -v := by
    ext i
    simp [glRingOfIntegersMulVec, Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [hneg, canonicalHermitianNormSq_neg]

theorem ratSwapGL2_ne_one : ratSwapGL2 ≠ 1 := by
  intro h
  have h00 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) (𝓞 ℚ) ↦
    (g : Matrix (Fin 2) (Fin 2) (𝓞 ℚ)) 0 0) h
  simp [ratSwapGL2] at h00

/-- Upper level-`3` unipotent shear in `GL_2(𝓞 ℚ)`
(`\label{prop:qfg-hermitian-witnesses-sharpness}`). -/
def ratCongruenceShearGL2 : Matrix.GeneralLinearGroup (Fin 2) (𝓞 ℚ) where
  val := Matrix.of ![![1, 3], ![0, 1]]
  inv := Matrix.of ![![1, -3], ![0, 1]]
  val_inv := twoByTwo_mul_eq_one 1 3 0 1 1 (-3) 0 1 (by ring) (by ring) (by ring) (by ring)
  inv_val := twoByTwo_mul_eq_one 1 (-3) 0 1 1 3 0 1 (by ring) (by ring) (by ring) (by ring)

/-- Lower level-`3` unipotent shear in `GL_2(𝓞 ℚ)`
(`\label{prop:qfg-hermitian-witnesses-sharpness}`). -/
def ratCongruenceLowerShearGL2 : Matrix.GeneralLinearGroup (Fin 2) (𝓞 ℚ) where
  val := Matrix.of ![![1, 0], ![3, 1]]
  inv := Matrix.of ![![1, 0], ![-3, 1]]
  val_inv := twoByTwo_mul_eq_one 1 0 3 1 1 0 (-3) 1 (by ring) (by ring) (by ring) (by ring)
  inv_val := twoByTwo_mul_eq_one 1 0 (-3) 1 1 0 3 1 (by ring) (by ring) (by ring) (by ring)

theorem ratCongruenceShearGL2_mem_three :
    ratCongruenceShearGL2 ∈ ringOfIntegersCongruenceSubgroup ℚ 2 3 := by
  rw [mem_ringOfIntegersCongruenceSubgroup_iff_dvd_sub]
  intro i j
  fin_cases i
  · fin_cases j
    · simp [ratCongruenceShearGL2]
    · exact ⟨1, by simp [ratCongruenceShearGL2]⟩
  · fin_cases j
    · simp [ratCongruenceShearGL2]
    · simp [ratCongruenceShearGL2]

theorem ratCongruenceLowerShearGL2_mem_three :
    ratCongruenceLowerShearGL2 ∈ ringOfIntegersCongruenceSubgroup ℚ 2 3 := by
  rw [mem_ringOfIntegersCongruenceSubgroup_iff_dvd_sub]
  intro i j
  fin_cases i
  · fin_cases j
    · simp [ratCongruenceLowerShearGL2]
    · simp [ratCongruenceLowerShearGL2]
  · fin_cases j
    · exact ⟨1, by simp [ratCongruenceLowerShearGL2]⟩
    · simp [ratCongruenceLowerShearGL2]

theorem ratCongruenceShearGL2_ne_one : ratCongruenceShearGL2 ≠ 1 := by
  intro h
  have h01 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) (𝓞 ℚ) ↦
    ((g : Matrix (Fin 2) (Fin 2) (𝓞 ℚ)) 0 1 : ℚ)) h
  simp [ratCongruenceShearGL2] at h01

theorem ratCongruenceShearGL2_ne_lowerShear :
    ratCongruenceShearGL2 ≠ ratCongruenceLowerShearGL2 := by
  intro h
  have h01 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) (𝓞 ℚ) ↦
    ((g : Matrix (Fin 2) (Fin 2) (𝓞 ℚ)) 0 1 : ℚ)) h
  simp [ratCongruenceShearGL2, ratCongruenceLowerShearGL2] at h01

theorem not_isOfFinOrder_ratCongruenceShearGL2 :
    ¬ IsOfFinOrder ratCongruenceShearGL2 :=
  not_isOfFinOrder_of_mem_ringOfIntegersCongruenceSubgroup ℚ (by decide)
    ratCongruenceShearGL2_mem_three ratCongruenceShearGL2_ne_one

/-- **Sharpness counterexample 1 (`m = 2` torsion)**: `-1 ∈ ringOfIntegersCongruenceSubgroup ℚ 1 2`
has exact order `2`, refuting `IsMulTorsionFree`
(`\label{prop:qfg-hermitian-witnesses-sharpness}`). -/
theorem neg_one_mem_ringOfIntegersCongruenceSubgroup_two (F : Type*) [Field F] (n : ℕ) :
    (-1 : Matrix.GeneralLinearGroup (Fin n) (𝓞 F)) ∈ ringOfIntegersCongruenceSubgroup F n 2 := by
  rw [mem_ringOfIntegersCongruenceSubgroup_iff_dvd_sub]
  intro i j
  by_cases hij : i = j
  · subst hij
    refine ⟨-1, ?_⟩
    simp only [Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply_eq, Nat.cast_ofNat,
      mul_neg, mul_one]
    ring
  · simp [Matrix.one_apply_ne hij]

theorem neg_one_mem_ringOfIntegersCongruenceSubgroup_rat_one_two :
    (-1 : Matrix.GeneralLinearGroup (Fin 1) (𝓞 ℚ)) ∈ ringOfIntegersCongruenceSubgroup ℚ 1 2 :=
  neg_one_mem_ringOfIntegersCongruenceSubgroup_two ℚ 1

theorem orderOf_neg_one_ringOfIntegersCongruenceSubgroup_rat_one_two :
    orderOf
      (⟨-1, neg_one_mem_ringOfIntegersCongruenceSubgroup_rat_one_two⟩ :
        ringOfIntegersCongruenceSubgroup ℚ 1 2) = 2 := by
  set u : ringOfIntegersCongruenceSubgroup ℚ 1 2 :=
    ⟨-1, neg_one_mem_ringOfIntegersCongruenceSubgroup_rat_one_two⟩
  have hneg_ne_one : (-1 : Matrix.GeneralLinearGroup (Fin 1) (𝓞 ℚ)) ≠ 1 := by
    intro h
    have h00 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 1) (𝓞 ℚ) ↦
      ((g : Matrix (Fin 1) (Fin 1) (𝓞 ℚ)) 0 0 : ℚ)) h
    norm_num at h00
  have hu1 : u ≠ 1 := fun h ↦ hneg_ne_one (congrArg Subtype.val h)
  have hu2 : u ^ 2 = 1 := Subtype.ext (by simp [u])
  have hdvd : orderOf u ∣ 2 := orderOf_dvd_of_pow_eq_one hu2
  have hne1 : orderOf u ≠ 1 := fun h1 ↦ hu1 (orderOf_eq_one_iff.mp h1)
  exact (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hne1

theorem not_isMulTorsionFree_ringOfIntegersCongruenceSubgroup_rat_one_two :
    ¬ IsMulTorsionFree ↥(ringOfIntegersCongruenceSubgroup ℚ 1 2) := by
  rw [not_isMulTorsionFree_iff_isOfFinOrder]
  refine ⟨⟨-1, neg_one_mem_ringOfIntegersCongruenceSubgroup_rat_one_two⟩, ?_, ?_⟩
  · intro h
    have h00 := congrArg (fun u : ringOfIntegersCongruenceSubgroup ℚ 1 2 ↦
      ((u.1 : Matrix (Fin 1) (Fin 1) (𝓞 ℚ)) 0 0 : ℚ)) h
    norm_num at h00
  · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, Subtype.ext (by simp)⟩

/-- **Sharpness counterexample 2 (necessity of integrality)**: `ratHarmonicVec k = (1/(k+1))` shows
that `{v : Fin 1 → ℚ | canonicalHermitianNormSq ℚ v ≤ 1}` is infinite
(`\label{prop:qfg-hermitian-witnesses-sharpness}`). -/
def ratHarmonicVec (k : ℕ) : Fin 1 → ℚ := fun _ ↦ 1 / ((k : ℚ) + 1)

theorem ratHarmonicVec_injective : Function.Injective ratHarmonicVec := by
  intro a b hab
  have h0 := congrFun hab 0
  simp only [ratHarmonicVec, one_div, inv_inj] at h0
  have hcast : (a : ℚ) = (b : ℚ) := by linarith
  exact Nat.cast_injective hcast

theorem canonicalHermitianNormSq_ratHarmonicVec (k : ℕ) :
    canonicalHermitianNormSq ℚ (ratHarmonicVec k) = 1 / ((k : ℝ) + 1) ^ 2 := by
  rw [canonicalHermitianNormSq_rat_eq, Fin.sum_univ_one]
  simp only [ratHarmonicVec, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast]
  have hpos : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hpos]

theorem canonicalHermitianNormSq_ratHarmonicVec_le_one (k : ℕ) :
    canonicalHermitianNormSq ℚ (ratHarmonicVec k) ≤ 1 := by
  rw [canonicalHermitianNormSq_ratHarmonicVec]
  have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  exact div_le_one_of_le₀ hk1 (sq_nonneg _)

theorem canonicalHermitianNormSq_ratHarmonicVec_one_lt_one :
    ratHarmonicVec 1 ≠ 0 ∧
      canonicalHermitianNormSq ℚ (ratHarmonicVec 1) < (Module.finrank ℚ ℚ : ℝ) := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hval := congrFun h0 0
    norm_num [ratHarmonicVec] at hval
  · rw [canonicalHermitianNormSq_ratHarmonicVec, Module.finrank_self]
    norm_num

theorem infinite_ratVectors_canonicalHermitianNormSq_le_one :
    {v : Fin 1 → ℚ | canonicalHermitianNormSq ℚ v ≤ 1}.Infinite :=
  Set.infinite_of_injective_forall_mem ratHarmonicVec_injective
    canonicalHermitianNormSq_ratHarmonicVec_le_one

theorem not_finite_ratVectors_canonicalHermitianNormSq_le_one :
    ¬ {v : Fin 1 → ℚ | canonicalHermitianNormSq ℚ v ≤ 1}.Finite :=
  infinite_ratVectors_canonicalHermitianNormSq_le_one.not_finite

end WitnessesAndSharpness

end NumberTheory.KTheory.QuillenFiniteGeneration
