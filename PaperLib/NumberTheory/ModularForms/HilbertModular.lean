module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Hilbert Modular Groups, Level Covers, and Hyperbolic Displacement Bounds

Foundational arithmetic and hyperbolic geometry for Hilbert modular groups over totally real number
fields $F$ of degree $n = [F : \mathbb{Q}]$: curvature $-1$ hyperbolic distance on $\mathbb{H}$
and Kobayashi distance on $\mathbb{H}^n$, rank-$2$ module $M = \mathcal{O}_F \oplus \mathfrak{a}$,
$\Gamma(1) = \mathrm{SL}(M)$ and $\Gamma_1(\eta)$, real embeddings and Möbius action, absence of
elliptic elements and unipotency of parabolics for $|\mathrm{Nm}(\eta)| > 4^n$, unconditional
semisimple and parabolic displacement bounds, cusp horoballs, normalized cusp lattices, uniform
cusp depth, canonical horoballs, thick part, injectivity radius lower bounds, and concrete
witnesses over $\mathbb{Q}$.

## Main declarations

- `UpperHalfPlane.hypDist`, `UpperHalfPlane.upperTriangularSL2`, `UpperHalfPlane.translationSL2`,
  `UpperHalfPlane.half_hypDist_translationSL2`,
  `UpperHalfPlane.abs_trace_div_two_le_cosh_half_hypDist`,
  `UpperHalfPlane.arcosh_abs_trace_div_two_le_half_hypDist`
- `HilbertModular.hilbertModule`, `HilbertModular.hilbertModularGroup`,
  `HilbertModular.hilbertGamma1`, `HilbertModular.exists_trace_sub_two_mem_of_mem_hilbertGamma1`
- `HilbertModular.isTotallyReal_of_realEmbeddingEquiv`, `HilbertModular.prod_realEmbedding_eq_norm`,
  `HilbertModular.embedSL2`, `HilbertModular.hilbertAction`, `HilbertModular.hilbertDist`,
  `HilbertModular.hilbertInjRadius`, `HilbertModular.hilbertQuotientInjRadius`
- `HilbertModular.hilbertGamma1_eq_one_of_hilbertAction_eq`,
  `HilbertModular.neg_one_not_mem_hilbertGamma1`,
  `HilbertModular.trace_eq_two_of_trace_sq_eq_four_of_mem_hilbertGamma1`,
  `HilbertModular.sub_one_sq_eq_zero_of_trace_sq_eq_four_of_mem_hilbertGamma1`
- `HilbertModular.arcosh_le_half_hilbertDist_of_trace_ne_two`,
  `HilbertModular.arsinh_le_half_hilbertDist_of_trace_ne_two`,
  `HilbertModular.log_sub_one_le_half_hilbertDist_of_trace_ne_two`
- `HilbertModular.translation`, `HilbertModular.upperTriangularSubgroup`,
  `HilbertModular.unipotentSubgroup`, `HilbertModular.imProd`, `HilbertModular.prodNorm`,
  `HilbertModular.horoball`, `HilbertModular.horoballOfDepth`,
  `HilbertModular.IsNormalizedCuspLattice`, `HilbertModular.cuspStabilizer`,
  `HilbertModular.cuspTranslationLattice`, `HilbertModular.cuspHoroball`,
  `HilbertModular.cuspHoroballImage`, `HilbertModular.IsAdmissibleCuspDepth`,
  `HilbertModular.uniformCuspDepth`, `HilbertModular.canonicalHoroball`,
  `HilbertModular.thickPart`, `HilbertModular.arsinh_le_half_hilbertDist_translation`,
  `HilbertModular.hilbertQuotientInjRadius_thickPart_ge_arsinh`,
  `HilbertModular.hilbertQuotientInjRadius_thickPart_ge_log`
-/

public section

open scoped UpperHalfPlane MatrixGroups NumberField nonZeroDivisors ComplexConjugate

/-! ### 1. Hyperbolic Distance and `SL(2, ℝ)` Displacement Bounds -/

namespace UpperHalfPlane

/-- Curvature $-1$ hyperbolic (Poincaré) distance on $\mathbb{H}$ ($ds^2 = (dx^2 + dy^2)/y^2$). -/
noncomputable def hypDist (z w : ℍ) : ℝ := dist z w

theorem hypDist_def (z w : ℍ) : hypDist z w = dist z w := by rw [hypDist]

theorem hypDist_nonneg (z w : ℍ) : 0 ≤ hypDist z w := by rw [hypDist_def]; exact dist_nonneg

@[simp]
theorem hypDist_smul (A : SL(2, ℝ)) (z w : ℍ) : hypDist (A • z) (A • w) = hypDist z w := by
  rw [hypDist_def, hypDist_def, dist_smul]

/-- Curvature $-1$ scaling check: $d_{\mathbb{H}}(i, t i) = |\log t|$ for $t > 0$. -/
theorem hypDist_I_pos_smul (t : {x : ℝ // 0 < x}) : hypDist I (t • I) = |Real.log (t : ℝ)| := by
  rw [hypDist_def, UpperHalfPlane.dist_of_re_eq (by simp)]; simp [Real.dist_eq]

/-- Upper-triangular matrix $\begin{pmatrix} a & b \\ 0 & a^{-1} \end{pmatrix} \in
\mathrm{SL}_2(\mathbb{R})$. -/
noncomputable def upperTriangularSL2 (a : ℝˣ) (b : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => (a : ℝ) | 0, 1 => b | 1, 0 => 0 | 1, 1 => (a⁻¹ : ℝˣ),
    by rw [Matrix.det_fin_two]; simp⟩

@[simp, grind =] theorem upperTriangularSL2_apply_00 (a : ℝˣ) (b : ℝ) :
    (upperTriangularSL2 a b).1 0 0 = a := by rw [upperTriangularSL2]; rfl
@[simp, grind =] theorem upperTriangularSL2_apply_01 (a : ℝˣ) (b : ℝ) :
    (upperTriangularSL2 a b).1 0 1 = b := by rw [upperTriangularSL2]; rfl
@[simp, grind =] theorem upperTriangularSL2_apply_10 (a : ℝˣ) (b : ℝ) :
    (upperTriangularSL2 a b).1 1 0 = 0 := by rw [upperTriangularSL2]; rfl
@[simp, grind =] theorem upperTriangularSL2_apply_11 (a : ℝˣ) (b : ℝ) :
    (upperTriangularSL2 a b).1 1 1 = (a : ℝ)⁻¹ := by rw [upperTriangularSL2]; simp

/-- Unipotent parabolic translation matrix $\begin{pmatrix} 1 & b \\ 0 & 1 \end{pmatrix} \in
\mathrm{SL}_2(\mathbb{R})$. -/
noncomputable def translationSL2 (b : ℝ) : SL(2, ℝ) := upperTriangularSL2 1 b

theorem translationSL2_def (b : ℝ) : translationSL2 b = upperTriangularSL2 1 b := by
  rw [translationSL2]

@[simp, grind =] theorem translationSL2_apply_00 (b : ℝ) : (translationSL2 b).1 0 0 = 1 := by
  simp [translationSL2_def]
@[simp, grind =] theorem translationSL2_apply_01 (b : ℝ) : (translationSL2 b).1 0 1 = b := by
  simp [translationSL2_def]
@[simp, grind =] theorem translationSL2_apply_10 (b : ℝ) : (translationSL2 b).1 1 0 = 0 := by
  simp [translationSL2_def]
@[simp, grind =] theorem translationSL2_apply_11 (b : ℝ) : (translationSL2 b).1 1 1 = 1 := by
  simp [translationSL2_def]

@[simp] theorem translationSL2_zero : translationSL2 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem translationSL2_add (b₁ b₂ : ℝ) :
    translationSL2 (b₁ + b₂) = translationSL2 b₁ * translationSL2 b₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem translationSL2_neg (b : ℝ) : translationSL2 (-b) = (translationSL2 b)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← translationSL2_add, neg_add_cancel, translationSL2_zero]

@[simp] theorem translationSL2_smul (b : ℝ) (z : ℍ) : translationSL2 b • z = b +ᵥ z := by
  apply UpperHalfPlane.ext; rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [add_comm]

/-- Exact parabolic translation half-displacement:
$\frac{1}{2} d_{\mathbb{H}}(z, T_b \cdot z) =
\mathrm{arsinh}\bigl(|b| / (2 \mathrm{Im}(z))\bigr)$. -/
theorem half_hypDist_translationSL2 (b : ℝ) (z : ℍ) :
    (1 / 2 : ℝ) * hypDist z (translationSL2 b • z) = Real.arsinh (|b| / (2 * z.im)) := by
  rw [hypDist_def, translationSL2_smul, UpperHalfPlane.dist_eq]
  have him : √(z.im * (b +ᵥ z).im) = z.im := by
    rw [UpperHalfPlane.vadd_im, Real.sqrt_mul_self z.im_pos.le]
  have hdist : dist (z : ℂ) ((b +ᵥ z : ℍ) : ℂ) = |b| := by
    rw [UpperHalfPlane.coe_vadd, dist_eq_norm,
      show (z : ℂ) - ((b : ℂ) + (z : ℂ)) = -(b : ℂ) by ring,
      norm_neg, Complex.norm_real, Real.norm_eq_abs]
  rw [him, hdist]; ring

/-- Fundamental trace lower bound for hyperbolic displacement:
$|\mathrm{tr}(A)| / 2 \le \cosh\bigl(\frac{1}{2} d_{\mathbb{H}}(z, A \cdot z)\bigr)$
for every $A \in \mathrm{SL}_2(\mathbb{R})$ and $z \in \mathbb{H}$. -/
theorem abs_trace_div_two_le_cosh_half_hypDist (A : SL(2, ℝ)) (z : ℍ) :
    |A.1.trace| / 2 ≤ Real.cosh ((1 / 2 : ℝ) * hypDist z (A • z)) := by
  rw [show (1 / 2 : ℝ) * hypDist z (A • z) = dist z (A • z) / 2 by rw [hypDist_def]; ring,
    UpperHalfPlane.cosh_half_dist]
  set a : ℝ := A.1 0 0; set b : ℝ := A.1 0 1; set c : ℝ := A.1 1 0; set d : ℝ := A.1 1 1
  set D : ℂ := (c : ℂ) * (z : ℂ) + (d : ℂ)
  have hD_ne : D ≠ 0 := by
    simpa [D, UpperHalfPlane.denom, c, d] using
      UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ A) z
  have hDbar_ne : conj D ≠ 0 := by simpa using hD_ne
  have hcoe : ((A • z : ℍ) : ℂ) = ((a : ℂ) * (z : ℂ) + (b : ℂ)) / D := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [D, a, b, c, d]
  have him : (A • z).im = z.im / Complex.normSq D := by
    have h1 := UpperHalfPlane.im_smul_eq_div_normSq (Matrix.SpecialLinearGroup.mapGL ℝ A) z
    have hdet : (Matrix.SpecialLinearGroup.mapGL ℝ A).det.val = 1 := by simp
    simpa [MulAction.compHom_smul_def, UpperHalfPlane.SLAction, D, UpperHalfPlane.denom, c, d,
      hdet] using h1
  have hsqrt : √(z.im * (A • z).im) = z.im / ‖D‖ := by
    rw [him, ← mul_div_assoc, Complex.normSq_eq_norm_sq, Real.sqrt_div (mul_self_nonneg z.im),
      Real.sqrt_mul_self z.im_pos.le, Real.sqrt_sq (norm_nonneg D)]
  have hconj : conj ((A • z : ℍ) : ℂ) = ((a : ℂ) * conj (z : ℂ) + (b : ℂ)) / conj D := by
    rw [hcoe, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  set W : ℂ := (c : ℂ) * ((z : ℂ) * conj (z : ℂ)) + (d : ℂ) * (z : ℂ) -
    (a : ℂ) * conj (z : ℂ) - (b : ℂ)
  have hdist : dist (z : ℂ) (conj ((A • z : ℍ) : ℂ)) = ‖W‖ / ‖D‖ := by
    rw [dist_eq_norm, show (z : ℂ) - conj ((A • z : ℍ) : ℂ) = W / conj D by
      rw [hconj, sub_div' hDbar_ne]; congr 1
      simp only [W, D, map_add, map_mul, Complex.conj_ofReal]; ring, norm_div, Complex.norm_conj]
  rw [show dist (z : ℂ) (conj ((A • z : ℍ) : ℂ)) / (2 * √(z.im * (A • z).im)) =
      ‖W‖ / (2 * z.im) by
    rw [hdist, hsqrt]; field_simp [norm_ne_zero_iff.mpr hD_ne, z.im_ne_zero]]
  have hWim : W.im = A.1.trace * z.im := by
    have hzz_re : ((c : ℂ) * ((z : ℂ) * conj (z : ℂ))).im = 0 := by
      rw [Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, Complex.mul_conj,
        Complex.ofReal_im, mul_zero]
    simp only [W, Complex.sub_im, Complex.add_im, hzz_re, zero_add, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.conj_im,
      UpperHalfPlane.coe_im, sub_zero, Matrix.trace_fin_two, a, d]; ring
  have habs_le : |A.1.trace| * z.im ≤ ‖W‖ := by
    rw [← abs_of_pos z.im_pos, ← abs_mul, ← hWim]; exact Complex.abs_im_le_norm W
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith

/-- Trace lower bound on hyperbolic displacement: for $A \in \mathrm{SL}_2(\mathbb{R})$ with
$|\mathrm{tr}(A)| \ge 2$ and $z \in \mathbb{H}$,
$\mathrm{arcosh}(|\mathrm{tr}(A)| / 2) \le \frac{1}{2} d_{\mathbb{H}}(z, A \cdot z)$. -/
theorem arcosh_abs_trace_div_two_le_half_hypDist (A : SL(2, ℝ)) (hA : 2 ≤ |A.1.trace|) (z : ℍ) :
    Real.arcosh (|A.1.trace| / 2) ≤ (1 / 2 : ℝ) * hypDist z (A • z) := by
  have hle := abs_trace_div_two_le_cosh_half_hypDist A z
  exact ((Real.arcosh_le_arcosh (by linarith) (by linarith)).mpr hle).trans_eq
    (Real.arcosh_cosh (mul_nonneg (by positivity) (hypDist_nonneg z (A • z))))

/-- Squared hyperbolic sine displacement lower bound:
$(\mathrm{tr}(A)^2 - 4) / 4 \le \sinh^2\bigl(\frac{1}{2} d_{\mathbb{H}}(z, A \cdot z)\bigr)$. -/
theorem trace_sq_sub_four_div_four_le_sinh_half_hypDist_sq (A : SL(2, ℝ)) (z : ℍ) :
    (A.1.trace ^ 2 - 4) / 4 ≤ Real.sinh ((1 / 2 : ℝ) * hypDist z (A • z)) ^ 2 := by
  have hsq : (|A.1.trace| / 2) ^ 2 ≤ Real.cosh ((1 / 2 : ℝ) * hypDist z (A • z)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (abs_trace_div_two_le_cosh_half_hypDist A z) 2
  have hsinh : Real.sinh ((1 / 2 : ℝ) * hypDist z (A • z)) ^ 2 =
      Real.cosh ((1 / 2 : ℝ) * hypDist z (A • z)) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq ((1 / 2 : ℝ) * hypDist z (A • z))]
  rw [hsinh]; rw [div_pow, sq_abs] at hsq; linarith

end UpperHalfPlane

/-! ### 2. Hilbert Modular Groups and Torsion Level Covers -/

namespace HilbertModular

section ModuleAndSubgroups

variable {F : Type*} [Field F]

/-- Rank-$2$ $\mathcal{O}_F$-module $M = \mathcal{O}_F \oplus \mathfrak{a} \subseteq F^2$. -/
def hilbertModule (𝔞 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) (Fin 2 → F) where
  carrier := {v : Fin 2 → F | v 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧ v 1 ∈ 𝔞}
  add_mem' {_ _} hu hv :=
    ⟨(1 : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule.add_mem hu.1 hv.1,
      𝔞.coeToSubmodule.add_mem hu.2 hv.2⟩
  zero_mem' := ⟨FractionalIdeal.zero_mem _, FractionalIdeal.zero_mem _⟩
  smul_mem' r {_} hv :=
    ⟨(1 : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule.smul_mem r hv.1,
      𝔞.coeToSubmodule.smul_mem r hv.2⟩

@[simp, grind =]
theorem mem_hilbertModule_iff {𝔞 : FractionalIdeal (𝓞 F)⁰ F} {v : Fin 2 → F} :
    v ∈ hilbertModule 𝔞 ↔ v 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧ v 1 ∈ 𝔞 := by
  rw [hilbertModule]; rfl

private lemma mul_mem_frac_of_mem_one_left {I : FractionalIdeal (𝓞 F)⁰ F} {a x : F}
    (ha : a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) (hx : x ∈ I) : a * x ∈ I := by
  rcases (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp ha with ⟨a₀, rfl⟩
  exact I.coeToSubmodule.smul_mem a₀ hx

private lemma mul_mem_frac_of_mem_one_right {I : FractionalIdeal (𝓞 F)⁰ F} {x a : F}
    (hx : x ∈ I) (ha : a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) : x * a ∈ I := by
  rw [mul_comm]; exact mul_mem_frac_of_mem_one_left ha hx

variable [NumberField F]

private lemma mul_mem_one_of_mem_inv {𝔞 : FractionalIdeal (𝓞 F)⁰ F} {b c : F}
    (hb : b ∈ 𝔞⁻¹) (hc : c ∈ 𝔞) : b * c ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  by_cases h𝔞 : 𝔞 = 0
  · subst h𝔞; rw [(FractionalIdeal.mem_zero_iff (𝓞 F)⁰).mp hc, mul_zero]
    exact FractionalIdeal.zero_mem _
  · exact (FractionalIdeal.mem_inv_iff h𝔞).mp hb c hc

private lemma inv_mul_ideal_mul_self_le (𝔞 : FractionalIdeal (𝓞 F)⁰ F) (η : Ideal (𝓞 F)) :
    𝔞⁻¹ * ((η : FractionalIdeal (𝓞 F)⁰ F) * 𝔞) ≤ (η : FractionalIdeal (𝓞 F)⁰ F) := by
  by_cases h𝔞 : 𝔞 = 0
  · rw [h𝔞, mul_zero, mul_zero]; exact bot_le
  · rw [show 𝔞⁻¹ * ((η : FractionalIdeal (𝓞 F)⁰ F) * 𝔞) =
        (η : FractionalIdeal (𝓞 F)⁰ F) * (𝔞 * 𝔞⁻¹) by ring, mul_inv_cancel₀ h𝔞, mul_one]

/-- Hilbert modular group $\Gamma(1) = \mathrm{SL}(\mathcal{O}_F \oplus \mathfrak{a}) \le
\mathrm{SL}_2(F)$. -/
def hilbertModularGroup (𝔞 : FractionalIdeal (𝓞 F)⁰ F) : Subgroup SL(2, F) where
  carrier := {g : SL(2, F) |
    g.1 0 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧ g.1 0 1 ∈ 𝔞⁻¹ ∧
    g.1 1 0 ∈ 𝔞 ∧ g.1 1 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)}
  one_mem' := ⟨FractionalIdeal.one_mem_one (𝓞 F)⁰, FractionalIdeal.zero_mem _,
    FractionalIdeal.zero_mem _, FractionalIdeal.one_mem_one (𝓞 F)⁰⟩
  mul_mem' {g h} hg hh := by
    rcases hg with ⟨hg00, hg01, hg10, hg11⟩; rcases hh with ⟨hh00, hh01, hh10, hh11⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    · exact (1 : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule.add_mem
        (mul_mem_frac_of_mem_one_left hg00 hh00) (mul_mem_one_of_mem_inv hg01 hh10)
    · exact (𝔞⁻¹).coeToSubmodule.add_mem (mul_mem_frac_of_mem_one_left hg00 hh01)
        (mul_mem_frac_of_mem_one_right hg01 hh11)
    · exact 𝔞.coeToSubmodule.add_mem (mul_mem_frac_of_mem_one_right hg10 hh00)
        (mul_mem_frac_of_mem_one_left hg11 hh10)
    · rw [mul_comm (g.1 1 0) (h.1 0 1)]
      exact (1 : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule.add_mem
        (mul_mem_one_of_mem_inv hh01 hg10) (mul_mem_frac_of_mem_one_left hg11 hh11)
  inv_mem' {g} hg := by
    rcases hg with ⟨hg00, hg01, hg10, hg11⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    · exact hg11
    · exact (𝔞⁻¹).coeToSubmodule.neg_mem hg01
    · exact 𝔞.coeToSubmodule.neg_mem hg10
    · exact hg00

@[simp, grind =]
theorem mem_hilbertModularGroup_iff {𝔞 : FractionalIdeal (𝓞 F)⁰ F} {g : SL(2, F)} :
    g ∈ hilbertModularGroup 𝔞 ↔
      g.1 0 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧ g.1 0 1 ∈ 𝔞⁻¹ ∧
      g.1 1 0 ∈ 𝔞 ∧ g.1 1 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [hilbertModularGroup]; rfl

/-- Characterization of $\Gamma(1) = \mathrm{SL}(M)$ as the stabilizer of
$M = \mathcal{O}_F \oplus \mathfrak{a}$ whenever $\mathfrak{a} \ne 0$. -/
theorem mem_hilbertModularGroup_iff_mulVec_mem {𝔞 : FractionalIdeal (𝓞 F)⁰ F} (h𝔞 : 𝔞 ≠ 0)
    (g : SL(2, F)) :
    g ∈ hilbertModularGroup 𝔞 ↔ ∀ v ∈ hilbertModule 𝔞, g.1.mulVec v ∈ hilbertModule 𝔞 := by
  constructor
  · intro hg v hv
    rcases mem_hilbertModularGroup_iff.mp hg with ⟨hg00, hg01, hg10, hg11⟩
    rcases mem_hilbertModule_iff.mp hv with ⟨hv0, hv1⟩
    rw [mem_hilbertModule_iff]
    refine ⟨?_, ?_⟩ <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
    · exact (1 : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule.add_mem
        (mul_mem_frac_of_mem_one_left hg00 hv0) (mul_mem_one_of_mem_inv hg01 hv1)
    · exact 𝔞.coeToSubmodule.add_mem
        (mul_mem_frac_of_mem_one_right hg10 hv0) (mul_mem_frac_of_mem_one_left hg11 hv1)
  · intro hmap
    rw [mem_hilbertModularGroup_iff]
    have h0 := mem_hilbertModule_iff.mp (hmap ![1, 0]
      (mem_hilbertModule_iff.mpr ⟨FractionalIdeal.one_mem_one (𝓞 F)⁰, FractionalIdeal.zero_mem _⟩))
    have hg01 : g.1 0 1 ∈ 𝔞⁻¹ := (FractionalIdeal.mem_inv_iff h𝔞).mpr fun y hy ↦ by
      have hy0 := mem_hilbertModule_iff.mp
        (hmap ![0, y] (mem_hilbertModule_iff.mpr ⟨FractionalIdeal.zero_mem _, hy⟩))
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hy0.1
    have hg11 : g.1 1 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have h1 : (1 : F) ∈ 𝔞 * 𝔞⁻¹ := by
        rw [mul_inv_cancel₀ h𝔞]; exact FractionalIdeal.one_mem_one (𝓞 F)⁰
      have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ (g.1 1 1) * (𝔞 * 𝔞⁻¹) ≤ 1 := by
        rw [← mul_assoc, FractionalIdeal.mul_le]
        intro x hx z hz; rw [FractionalIdeal.mem_inv_iff h𝔞] at hz
        suffices x ∈ 𝔞 from mul_comm x z ▸ hz x this
        refine (FractionalIdeal.mul_le.mpr fun r hr y hy ↦ ?_) hx
        rcases (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hr with ⟨c, rfl⟩
        have hy1 := mem_hilbertModule_iff.mp
          (hmap ![0, y] (mem_hilbertModule_iff.mpr ⟨FractionalIdeal.zero_mem _, hy⟩))
        rw [smul_mul_assoc]
        exact 𝔞.coeToSubmodule.smul_mem c
          (by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hy1.2)
      simpa using hle (FractionalIdeal.mul_mem_mul
        (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ (g.1 1 1)) h1)
    exact ⟨by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0.1, hg01,
      by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0.2, hg11⟩

/-- Torsion level subgroup $\Gamma_1(\eta) = \{g \in \Gamma(1) \mid g_{00} - 1 \in \eta,\,
g_{10} \in \eta \mathfrak{a}\}$. -/
def hilbertGamma1 (𝔞 : FractionalIdeal (𝓞 F)⁰ F) (η : Ideal (𝓞 F)) : Subgroup SL(2, F) where
  carrier := {g : SL(2, F) |
    g ∈ hilbertModularGroup 𝔞 ∧ g.1 0 0 - 1 ∈ (η : FractionalIdeal (𝓞 F)⁰ F) ∧
    g.1 1 0 ∈ (η : FractionalIdeal (𝓞 F)⁰ F) * 𝔞}
  one_mem' := ⟨(hilbertModularGroup 𝔞).one_mem, by simp,
    FractionalIdeal.zero_mem ((η : FractionalIdeal (𝓞 F)⁰ F) * 𝔞)⟩
  mul_mem' {g h} hg hh := by
    rcases hg with ⟨hgM, hg00, hg10⟩; rcases hh with ⟨hhM, hh00, hh10⟩
    have hgM' := mem_hilbertModularGroup_iff.mp hgM
    have hhM' := mem_hilbertModularGroup_iff.mp hhM
    refine ⟨(hilbertModularGroup 𝔞).mul_mem hgM hhM, ?_, ?_⟩ <;>
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    · rw [show g.1 0 0 * h.1 0 0 + g.1 0 1 * h.1 1 0 - 1 =
          (g.1 0 0 - 1) * h.1 0 0 + (h.1 0 0 - 1) + g.1 0 1 * h.1 1 0 by ring]
      exact (η : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule.add_mem
        ((η : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule.add_mem
          (mul_mem_frac_of_mem_one_right hg00 hhM'.1) hh00)
        (inv_mul_ideal_mul_self_le 𝔞 η (FractionalIdeal.mul_mem_mul hgM'.2.1 hh10))
    · exact ((η : FractionalIdeal (𝓞 F)⁰ F) * 𝔞).coeToSubmodule.add_mem
        (mul_mem_frac_of_mem_one_right hg10 hhM'.1) (mul_mem_frac_of_mem_one_left hgM'.2.2.2 hh10)
  inv_mem' {g} hg := by
    rcases hg with ⟨hgM, hg00, hg10⟩
    have hgM' := mem_hilbertModularGroup_iff.mp hgM
    refine ⟨(hilbertModularGroup 𝔞).inv_mem hgM, ?_, ?_⟩
    · rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
        Matrix.cons_val_fin_one]
      have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
        have hd := g.2; rwa [Matrix.det_fin_two] at hd
      rw [show g.1 1 1 - 1 = g.1 0 1 * g.1 1 0 - (g.1 0 0 - 1) * g.1 1 1 by
        linear_combination hdet]
      exact (η : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule.sub_mem
        (inv_mul_ideal_mul_self_le 𝔞 η (FractionalIdeal.mul_mem_mul hgM'.2.1 hg10))
        (mul_mem_frac_of_mem_one_right hg00 hgM'.2.2.2)
    · rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      exact ((η : FractionalIdeal (𝓞 F)⁰ F) * 𝔞).coeToSubmodule.neg_mem hg10

@[simp, grind =]
theorem mem_hilbertGamma1_iff {𝔞 : FractionalIdeal (𝓞 F)⁰ F} {η : Ideal (𝓞 F)} {g : SL(2, F)} :
    g ∈ hilbertGamma1 𝔞 η ↔
      g ∈ hilbertModularGroup 𝔞 ∧ g.1 0 0 - 1 ∈ (η : FractionalIdeal (𝓞 F)⁰ F) ∧
      g.1 1 0 ∈ (η : FractionalIdeal (𝓞 F)⁰ F) * 𝔞 := by
  rw [hilbertGamma1]; rfl

theorem hilbertGamma1_le_hilbertModularGroup (𝔞 : FractionalIdeal (𝓞 F)⁰ F) (η : Ideal (𝓞 F)) :
    hilbertGamma1 𝔞 η ≤ hilbertModularGroup 𝔞 := fun _ hg ↦ (mem_hilbertGamma1_iff.mp hg).1

/-- Trace congruence: $\mathrm{tr}(g) - 2 \in \eta$ for every $g \in \Gamma_1(\eta)$. -/
theorem trace_sub_two_mem_coeIdeal_of_mem_hilbertGamma1 {𝔞 : FractionalIdeal (𝓞 F)⁰ F}
    {η : Ideal (𝓞 F)} {g : SL(2, F)} (hg : g ∈ hilbertGamma1 𝔞 η) :
    g.1.trace - 2 ∈ (η : FractionalIdeal (𝓞 F)⁰ F) := by
  have hd_mem : g.1 1 1 - 1 ∈ (η : FractionalIdeal (𝓞 F)⁰ F) := by
    have hinv00 := (mem_hilbertGamma1_iff.mp ((hilbertGamma1 𝔞 η).inv_mem hg)).2.1
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] at hinv00
    simpa using hinv00
  rw [Matrix.trace_fin_two, show g.1 0 0 + g.1 1 1 - 2 = (g.1 0 0 - 1) + (g.1 1 1 - 1) by ring]
  exact (η : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule.add_mem
    (mem_hilbertGamma1_iff.mp hg).2.1 hd_mem

/-- Integral trace congruence: every $g \in \Gamma_1(\eta)$ has $x \in \eta \subseteq \mathcal{O}_F$
with $(x : F) = \mathrm{tr}(g) - 2$. -/
theorem exists_trace_sub_two_mem_of_mem_hilbertGamma1 {𝔞 : FractionalIdeal (𝓞 F)⁰ F}
    {η : Ideal (𝓞 F)} {g : SL(2, F)} (hg : g ∈ hilbertGamma1 𝔞 η) :
    ∃ x : 𝓞 F, x ∈ η ∧ (x : F) = g.1.trace - 2 :=
  (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp (trace_sub_two_mem_coeIdeal_of_mem_hilbertGamma1 hg)

/-- For every $g \in \Gamma(1)$, $\mathrm{tr}(g) + 2$ lies in $\mathcal{O}_F$. -/
theorem exists_trace_add_two_of_mem_hilbertModularGroup {𝔞 : FractionalIdeal (𝓞 F)⁰ F}
    {g : SL(2, F)} (hg : g ∈ hilbertModularGroup 𝔞) :
    ∃ y : 𝓞 F, (y : F) = g.1.trace + 2 := by
  have hg' := mem_hilbertModularGroup_iff.mp hg
  rcases (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hg'.1 with ⟨a, ha⟩
  rcases (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hg'.2.2.2 with ⟨d, hd⟩
  refine ⟨a + d + 2, ?_⟩
  rw [Matrix.trace_fin_two]
  change (algebraMap (𝓞 F) F) (a + d + 2) = g.1 0 0 + g.1 1 1 + 2
  rw [map_add, map_add, map_ofNat, ha, hd]

/-- Whenever $\mathfrak{a} \ne 0$, $\Gamma_1(\eta)$ contains a nontrivial unipotent translation. -/
theorem exists_ne_one_mem_hilbertGamma1 {𝔞 : FractionalIdeal (𝓞 F)⁰ F} (h𝔞 : 𝔞 ≠ 0)
    (η : Ideal (𝓞 F)) :
    ∃ g ∈ hilbertGamma1 𝔞 η, g ≠ 1 := by
  have hex : ∃ b : F, b ∈ 𝔞⁻¹ ∧ b ≠ 0 := by
    by_contra hall; push Not at hall
    apply inv_ne_zero h𝔞; ext x
    exact ⟨fun hx ↦ by simpa using hall x hx, fun hx ↦ by
      rw [FractionalIdeal.mem_zero_iff] at hx; rw [hx]; exact FractionalIdeal.zero_mem _⟩
  rcases hex with ⟨b, hb, hb_ne⟩
  let g : SL(2, F) := ⟨Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => 1 | 0, 1 => b | 1, 0 => 0 | 1, 1 => 1,
    by simp [Matrix.det_fin_two]⟩
  refine ⟨g, mem_hilbertGamma1_iff.mpr ⟨mem_hilbertModularGroup_iff.mpr
    ⟨FractionalIdeal.one_mem_one (𝓞 F)⁰, hb, FractionalIdeal.zero_mem _,
      FractionalIdeal.one_mem_one (𝓞 F)⁰⟩, by simp [g], FractionalIdeal.zero_mem _⟩, fun hg1 ↦ ?_⟩
  exact hb_ne (by simpa [g] using congrArg (fun m : SL(2, F) ↦ m.1 0 1) hg1)

end ModuleAndSubgroups

/-! ### 3. Real Embeddings, Action on $\mathbb{H}^n$, Kobayashi Distance, and Injectivity Radius -/

section EmbeddingsAndMetrics

variable {F : Type*} [Field F] {n : ℕ}

/-- If $\sigma : \mathrm{Fin}\, n \simeq (F \to \mathbb{R})$ and $[F : \mathbb{Q}] = n$, then $F$
is totally real. -/
theorem isTotallyReal_of_realEmbeddingEquiv [NumberField F] (σ : Fin n ≃ (F →+* ℝ))
    (hfin : Module.finrank ℚ F = n) :
    NumberField.IsTotallyReal F := by
  classical
  let f : Fin n → (F →+* ℂ) := fun i ↦ Complex.ofRealHom.comp (σ i)
  have hf_inj : Function.Injective f := fun i j hij ↦ σ.injective <| by
    ext x; exact Complex.ofReal_injective (congrArg (fun φ : F →+* ℂ ↦ φ x) hij)
  have hcard : Fintype.card (Fin n) = Fintype.card (F →+* ℂ) := by
    rw [Fintype.card_fin, NumberField.Embeddings.card F ℂ, hfin]
  have hf_bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
  refine ⟨fun v ↦ ?_⟩
  rcases hf_bij.2 v.embedding with ⟨i, hi⟩
  rw [NumberField.InfinitePlace.isReal_iff, ← hi, NumberField.ComplexEmbedding.isReal_iff]
  ext x; simp [f]

/-- Product of all real embeddings equals $\mathrm{Nm}_{F/\mathbb{Q}}(x)$. -/
theorem prod_realEmbedding_eq_norm [NumberField F] (σ : Fin n ≃ (F →+* ℝ))
    (hfin : Module.finrank ℚ F = n) (x : F) :
    (∏ i : Fin n, σ i x) = (Algebra.norm ℚ x : ℝ) := by
  classical
  apply Complex.ofReal_injective
  let f : Fin n → (F →ₐ[ℚ] ℂ) := fun i ↦ RingHom.equivRatAlgHom F ℂ (Complex.ofRealHom.comp (σ i))
  have hf_inj : Function.Injective f := fun i j hij ↦ σ.injective <| by
    ext y; exact Complex.ofReal_injective (congrArg (fun φ : F →ₐ[ℚ] ℂ ↦ φ y) hij)
  have hcard : Fintype.card (Fin n) = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [Fintype.card_fin, ← Fintype.card_congr (RingHom.equivRatAlgHom F ℂ),
      NumberField.Embeddings.card F ℂ, hfin]
  let e : Fin n ≃ (F →ₐ[ℚ] ℂ) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩)
  have hprod : (∏ i : Fin n, (σ i x : ℂ)) = ∏ ψ : F →ₐ[ℚ] ℂ, ψ x :=
    Fintype.prod_equiv e (fun i ↦ (σ i x : ℂ)) (fun ψ ↦ ψ x) fun i ↦ by
      simp [e, f, RingHom.equivRatAlgHom_apply]
  have hnorm : ((Algebra.norm ℚ x : ℚ) : ℂ) = ∏ ψ : F →ₐ[ℚ] ℂ, ψ x := by
    simpa using Algebra.norm_eq_prod_embeddings ℚ ℂ x
  rw [show ((∏ i : Fin n, σ i x : ℝ) : ℂ) = ∏ i : Fin n, (σ i x : ℂ) by push_cast; rfl,
    hprod, ← hnorm]
  norm_cast

/-- Any nonzero $x \in \eta \subseteq \mathcal{O}_F$ satisfies
$|\mathrm{Nm}(\eta)| \le \bigl|\prod_{i=1}^n \sigma_i(x)\bigr|$. -/
theorem absNorm_le_abs_prod_realEmbedding_of_mem [NumberField F] (σ : Fin n ≃ (F →+* ℝ))
    (hfin : Module.finrank ℚ F = n) {η : Ideal (𝓞 F)} {x : 𝓞 F} (hx : x ∈ η) (hne : x ≠ 0) :
    (Ideal.absNorm η : ℝ) ≤ |∏ i : Fin n, σ i (x : F)| := by
  rw [prod_realEmbedding_eq_norm σ hfin (x : F), ← Algebra.coe_norm_int]
  have hnat : Ideal.absNorm η ≤ (Algebra.norm ℤ x).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hne))
      (Int.natCast_dvd.mp (Ideal.absNorm_dvd_norm_of_mem hx))
  have hcast : (Ideal.absNorm η : ℝ) ≤ ((Algebra.norm ℤ x).natAbs : ℝ) := by exact_mod_cast hnat
  have habs : ((Algebra.norm ℤ x).natAbs : ℝ) = |(Algebra.norm ℤ x : ℝ)| := by
    have hZ := congrArg (Int.cast (R := ℝ)) (Int.natCast_natAbs (Algebra.norm ℤ x))
    rwa [Int.cast_natCast, Int.cast_abs] at hZ
  have hrat : ((Algebra.norm ℤ x : ℚ) : ℝ) = (Algebra.norm ℤ x : ℝ) := by norm_cast
  rw [hrat, ← habs]; exact hcast

/-- Any nonzero algebraic integer $x \in \mathcal{O}_F$ satisfies
$1 \le \bigl|\prod_{i=1}^n \sigma_i(x)\bigr|$. -/
theorem one_le_abs_prod_realEmbedding_of_ne_zero [NumberField F] (σ : Fin n ≃ (F →+* ℝ))
    (hfin : Module.finrank ℚ F = n) {x : 𝓞 F} (hne : x ≠ 0) :
    (1 : ℝ) ≤ |∏ i : Fin n, σ i (x : F)| := by
  simpa [Ideal.absNorm_top] using
    absNorm_le_abs_prod_realEmbedding_of_mem σ hfin (η := ⊤) Submodule.mem_top hne

/-- Real-embedding homomorphism $\mathrm{SL}_2(F) \to \mathrm{SL}_2(\mathbb{R})^n$. -/
def embedSL2 (σ : Fin n → (F →+* ℝ)) : SL(2, F) →* (Fin n → SL(2, ℝ)) :=
  MonoidHom.pi fun i ↦ Matrix.SpecialLinearGroup.map (σ i)

@[simp, grind =] theorem embedSL2_apply (σ : Fin n → (F →+* ℝ)) (g : SL(2, F)) (i : Fin n) :
    embedSL2 σ g i = Matrix.SpecialLinearGroup.map (σ i) g := by rw [embedSL2]; rfl

@[grind =] theorem embedSL2_apply_entry (σ : Fin n → (F →+* ℝ)) (g : SL(2, F)) (i : Fin n)
    (r s : Fin 2) : (embedSL2 σ g i).1 r s = σ i (g.1 r s) := by rw [embedSL2_apply]; rfl

theorem embedSL2_injective (hn : 1 ≤ n) (σ : Fin n → (F →+* ℝ)) :
    Function.Injective (embedSL2 σ) := fun _ _ hgh ↦ by
  ext r s
  have h0 := congrArg (fun m : Fin n → SL(2, ℝ) ↦ (m ⟨0, by omega⟩).1 r s) hgh
  simpa [embedSL2_apply_entry] using (σ ⟨0, by omega⟩).injective h0

/-- Componentwise Möbius action of $g \in \mathrm{SL}_2(F)$ on $\mathbb{H}^n$. -/
noncomputable def hilbertAction (σ : Fin n → (F →+* ℝ)) (g : SL(2, F)) (z : Fin n → ℍ) :
    Fin n → ℍ := fun i ↦ embedSL2 σ g i • z i

@[simp, grind =] theorem hilbertAction_apply (σ : Fin n → (F →+* ℝ)) (g : SL(2, F)) (z : Fin n → ℍ)
    (i : Fin n) : hilbertAction σ g z i = embedSL2 σ g i • z i := by rw [hilbertAction]

theorem hilbertAction_eq_smul (σ : Fin n → (F →+* ℝ)) (g : SL(2, F)) (z : Fin n → ℍ) :
    hilbertAction σ g z = embedSL2 σ g • z := by funext i; rw [hilbertAction_apply]; rfl

/-- Product Kobayashi (supremum) distance $d_{\mathbb{H}^n}(z, w) = \max_i d_{\mathbb{H}}(z_i, w_i)$
on $\mathbb{H}^n$. -/
noncomputable def hilbertDist (z w : Fin n → ℍ) : ℝ := dist z w

theorem hilbertDist_def (z w : Fin n → ℍ) : hilbertDist z w = dist z w := by rw [hilbertDist]

theorem hilbertDist_nonneg (z w : Fin n → ℍ) : 0 ≤ hilbertDist z w := by
  rw [hilbertDist_def]; exact dist_nonneg

theorem hypDist_le_hilbertDist (z w : Fin n → ℍ) (i : Fin n) :
    UpperHalfPlane.hypDist (z i) (w i) ≤ hilbertDist z w := by
  rw [UpperHalfPlane.hypDist_def, hilbertDist_def]; exact dist_le_pi_dist z w i

theorem hilbertDist_le_iff {z w : Fin n → ℍ} {r : ℝ} (hr : 0 ≤ r) :
    hilbertDist z w ≤ r ↔ ∀ i : Fin n, UpperHalfPlane.hypDist (z i) (w i) ≤ r := by
  simp only [hilbertDist_def, UpperHalfPlane.hypDist_def]; exact dist_pi_le_iff hr

@[simp] theorem hilbertDist_smul (g : Fin n → SL(2, ℝ)) (z w : Fin n → ℍ) :
    hilbertDist (g • z) (g • w) = hilbertDist z w := by
  apply le_antisymm
  · rw [hilbertDist_le_iff (hilbertDist_nonneg z w)]
    intro i; change UpperHalfPlane.hypDist (g i • z i) (g i • w i) ≤ hilbertDist z w
    rw [UpperHalfPlane.hypDist_smul]; exact hypDist_le_hilbertDist z w i
  · rw [hilbertDist_le_iff (hilbertDist_nonneg (g • z) (g • w))]
    intro i; rw [← UpperHalfPlane.hypDist_smul (g i) (z i) (w i)]
    exact hypDist_le_hilbertDist (g • z) (g • w) i

/-- Quotient injectivity radius $\mathrm{inj}_{\Gamma}(z) =
\frac{1}{2} \inf_{\gamma \in \Gamma \setminus \{1\}} d_{\mathbb{H}^n}(z, \gamma \cdot z)$. -/
noncomputable def hilbertInjRadius (Γ : Subgroup (Fin n → SL(2, ℝ))) (z : Fin n → ℍ) : ℝ :=
  (1 / 2 : ℝ) *
    sInf ((fun γ : Fin n → SL(2, ℝ) ↦ hilbertDist z (γ • z)) '' {γ | γ ∈ Γ ∧ γ ≠ 1})

theorem hilbertInjRadius_def (Γ : Subgroup (Fin n → SL(2, ℝ))) (z : Fin n → ℍ) :
    hilbertInjRadius Γ z = (1 / 2 : ℝ) *
      sInf ((fun γ : Fin n → SL(2, ℝ) ↦ hilbertDist z (γ • z)) '' {γ | γ ∈ Γ ∧ γ ≠ 1}) := by
  rw [hilbertInjRadius]

/-- Lower bound criterion for `HilbertModular.hilbertInjRadius` guarding against `sInf ∅ = 0`. -/
theorem le_hilbertInjRadius_of_forall {Γ : Subgroup (Fin n → SL(2, ℝ))}
    {z : Fin n → ℍ} {r : ℝ} (hΓ : ∃ γ ∈ Γ, γ ≠ 1)
    (hbound : ∀ γ ∈ Γ, γ ≠ 1 → r ≤ (1 / 2 : ℝ) * hilbertDist z (γ • z)) :
    r ≤ hilbertInjRadius Γ z := by
  rw [hilbertInjRadius_def]; rcases hΓ with ⟨γ₀, hγ₀Γ, hγ₀1⟩
  have hne : ((fun γ : Fin n → SL(2, ℝ) ↦ hilbertDist z (γ • z)) ''
      {γ | γ ∈ Γ ∧ γ ≠ 1}).Nonempty := ⟨hilbertDist z (γ₀ • z), γ₀, ⟨hγ₀Γ, hγ₀1⟩, rfl⟩
  have h2r : 2 * r ≤ sInf ((fun γ : Fin n → SL(2, ℝ) ↦ hilbertDist z (γ • z)) ''
      {γ | γ ∈ Γ ∧ γ ≠ 1}) :=
    le_csInf hne fun _ ⟨γ, ⟨hγΓ, hγ1⟩, h⟩ ↦ by linarith [hbound γ hγΓ hγ1, h]
  linarith

/-- $\Gamma$-invariance of `HilbertModular.hilbertInjRadius`. -/
theorem hilbertInjRadius_smul (Γ : Subgroup (Fin n → SL(2, ℝ))) {γ₀ : Fin n → SL(2, ℝ)}
    (hγ₀ : γ₀ ∈ Γ) (z : Fin n → ℍ) : hilbertInjRadius Γ (γ₀ • z) = hilbertInjRadius Γ z := by
  rw [hilbertInjRadius_def, hilbertInjRadius_def]; congr 2; ext d; constructor
  · rintro ⟨γ, ⟨hγΓ, hγ1⟩, rfl⟩
    refine ⟨γ₀⁻¹ * γ * γ₀, ⟨Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγ₀) hγΓ) hγ₀, fun hconj ↦ hγ1 <| by
      simpa [mul_assoc] using congrArg (fun x ↦ γ₀ * x * γ₀⁻¹) hconj⟩, ?_⟩
    dsimp only; rw [← hilbertDist_smul γ₀ z]; simp [mul_smul]
  · rintro ⟨γ, ⟨hγΓ, hγ1⟩, rfl⟩
    refine ⟨γ₀ * γ * γ₀⁻¹, ⟨Γ.mul_mem (Γ.mul_mem hγ₀ hγΓ) (Γ.inv_mem hγ₀), fun hconj ↦ hγ1 <| by
      simpa [mul_assoc] using congrArg (fun x ↦ γ₀⁻¹ * x * γ₀) hconj⟩, ?_⟩
    dsimp only; rw [← hilbertDist_smul γ₀ z]; simp [mul_smul]

/-- Quotient injectivity radius on $X_\Gamma = \Gamma \backslash \mathbb{H}^n$. -/
noncomputable def hilbertQuotientInjRadius (Γ : Subgroup (Fin n → SL(2, ℝ))) :
    MulAction.orbitRel.Quotient Γ (Fin n → ℍ) → ℝ :=
  Quotient.lift (hilbertInjRadius Γ) fun _ w ⟨⟨_, hγ⟩, h⟩ ↦ h ▸ hilbertInjRadius_smul Γ hγ w

@[simp, grind =] theorem hilbertQuotientInjRadius_mk (Γ : Subgroup (Fin n → SL(2, ℝ)))
    (z : Fin n → ℍ) :
    hilbertQuotientInjRadius Γ (Quotient.mk (MulAction.orbitRel Γ (Fin n → ℍ)) z) =
      hilbertInjRadius Γ z := by rw [hilbertQuotientInjRadius]; rfl

end EmbeddingsAndMetrics

/-! ### 4. Absence of Elliptic Elements and Unipotency of Parabolics -/

section NoEllipticAndUnipotent

variable {F : Type*} [Field F] [NumberField F] {n : ℕ}
variable {𝔞 : FractionalIdeal (𝓞 F)⁰ F} {η : Ideal (𝓞 F)}

private lemma exists_ge_rpow_of_prod_ge (hn : 1 ≤ n) {f : Fin n → ℝ}
    (hf : ∀ i : Fin n, 0 ≤ f i) {C : ℝ} (hC : 0 ≤ C) (hprod : C ≤ ∏ i : Fin n, f i) :
    ∃ i : Fin n, C ^ ((n : ℝ)⁻¹) ≤ f i := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rcases Finset.exists_mem_eq_sup' hne f with ⟨i, _, hi⟩
  refine ⟨i, ?_⟩
  have hpow_le : ∀ s : Finset (Fin n), ∏ j ∈ s, f j ≤ (f i) ^ s.card := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hi ▸ Finset.le_sup' f (Finset.mem_univ a)) ih
        (Finset.prod_nonneg fun j _ ↦ hf j) (hf i)
  have hle : C ≤ (f i) ^ n :=
    hprod.trans <| by simpa [Finset.card_fin] using hpow_le Finset.univ
  calc C ^ ((n : ℝ)⁻¹) ≤ ((f i) ^ n) ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow hC hle (by positivity)
    _ = f i := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hf i),
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]

private lemma four_lt_absNorm_rpow (hn : 1 ≤ n) (hη : 4 ^ n < Ideal.absNorm η) :
    (4 : ℝ) < (Ideal.absNorm η : ℝ) ^ ((n : ℝ)⁻¹) := by
  have hηR : (4 : ℝ) ^ n < (Ideal.absNorm η : ℝ) := by exact_mod_cast hη
  rw [show (4 : ℝ) = ((4 : ℝ) ^ n) ^ ((n : ℝ)⁻¹) by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]]
  exact Real.rpow_lt_rpow (by positivity) hηR (by positivity)

/-- If $g \in \Gamma_1(\eta)$ and $\mathrm{tr}(g) \ne 2$, then some real embedding satisfies
$|\sigma_i(\mathrm{tr}(g)) - 2| \ge |\mathrm{Nm}(\eta)|^{1/n}$. -/
theorem exists_abs_trace_sub_two_ge_of_mem_hilbertGamma1 (σ : Fin n ≃ (F →+* ℝ))
    (hfin : Module.finrank ℚ F = n) {g : SL(2, F)} (hg : g ∈ hilbertGamma1 𝔞 η)
    (htr : g.1.trace ≠ 2) :
    ∃ i : Fin n, (Ideal.absNorm η : ℝ) ^ ((n : ℝ)⁻¹) ≤ |σ i g.1.trace - 2| := by
  have hn : 1 ≤ n := hfin ▸ Module.finrank_pos
  rcases exists_trace_sub_two_mem_of_mem_hilbertGamma1 hg with ⟨x, hxη, hx_eq⟩
  have hx_ne : x ≠ 0 := fun hx0 ↦ htr <| sub_eq_zero.mp <| hx_eq.symm.trans (by simp [hx0])
  have hnorm : (Ideal.absNorm η : ℝ) ≤ ∏ i : Fin n, |σ i g.1.trace - 2| := by
    have h1 := absNorm_le_abs_prod_realEmbedding_of_mem σ hfin hxη hx_ne
    rw [Finset.abs_prod] at h1
    exact h1.trans_eq (Finset.prod_congr rfl fun i _ ↦ by rw [hx_eq, map_sub, map_ofNat])
  exact exists_ge_rpow_of_prod_ge hn (fun _ ↦ abs_nonneg _) (Nat.cast_nonneg _) hnorm

/-- If $|\mathrm{Nm}(\eta)| > 4^n$, $g \in \Gamma_1(\eta)$, and $\mathrm{tr}(g) \ne 2$, then
some real embedding satisfies $|\sigma_i(\mathrm{tr}(g))| > 2$. -/
theorem exists_two_lt_abs_trace_of_mem_hilbertGamma1 (σ : Fin n ≃ (F →+* ℝ))
    (hfin : Module.finrank ℚ F = n) (hη : 4 ^ n < Ideal.absNorm η) {g : SL(2, F)}
    (hg : g ∈ hilbertGamma1 𝔞 η) (htr : g.1.trace ≠ 2) :
    ∃ i : Fin n, 2 < |σ i g.1.trace| := by
  have hn : 1 ≤ n := hfin ▸ Module.finrank_pos
  rcases exists_abs_trace_sub_two_ge_of_mem_hilbertGamma1 σ hfin hg htr with ⟨i, hi⟩
  have h4lt := four_lt_absNorm_rpow hn hη
  have htri : |σ i g.1.trace - 2| ≤ |σ i g.1.trace| + 2 := by simpa using abs_sub (σ i g.1.trace) 2
  exact ⟨i, by linarith⟩

/-- If $|\mathrm{Nm}(\eta)| > 4^n$ and $g \in \Gamma_1(\eta)$, then $\mathrm{tr}(g) \ne -2$. -/
theorem trace_ne_neg_two_of_mem_hilbertGamma1 (σ : Fin n ≃ (F →+* ℝ))
    (hfin : Module.finrank ℚ F = n) (hη : 4 ^ n < Ideal.absNorm η) {g : SL(2, F)}
    (hg : g ∈ hilbertGamma1 𝔞 η) :
    g.1.trace ≠ -2 := fun hm2 ↦ by
  rcases exists_two_lt_abs_trace_of_mem_hilbertGamma1 σ hfin hη hg (by rw [hm2]; norm_num) with
    ⟨i, hi⟩
  rw [hm2, map_neg, map_ofNat] at hi; norm_num at hi

/-- If $|\mathrm{Nm}(\eta)| > 4^n$, then $-1 \notin \Gamma_1(\eta)$. -/
theorem neg_one_not_mem_hilbertGamma1 (σ : Fin n ≃ (F →+* ℝ)) (hfin : Module.finrank ℚ F = n)
    (hη : 4 ^ n < Ideal.absNorm η) :
    (-1 : SL(2, F)) ∉ hilbertGamma1 𝔞 η := fun hmem ↦
  trace_ne_neg_two_of_mem_hilbertGamma1 σ hfin hη hmem <| by
    rw [Matrix.trace_fin_two]; simp; ring

/-- If $|\mathrm{Nm}(\eta)| > 4^n$ and $g \in \Gamma_1(\eta)$, then $g$ cannot satisfy
$|\sigma_i(\mathrm{tr}(g))| < 2$ at every real embedding. -/
theorem not_forall_abs_trace_lt_two_of_mem_hilbertGamma1 (σ : Fin n ≃ (F →+* ℝ))
    (hfin : Module.finrank ℚ F = n) (hη : 4 ^ n < Ideal.absNorm η) {g : SL(2, F)}
    (hg : g ∈ hilbertGamma1 𝔞 η) :
    ¬ ∀ i : Fin n, |σ i g.1.trace| < 2 := fun hall ↦ by
  have hn : 1 ≤ n := hfin ▸ Module.finrank_pos
  have htr : g.1.trace ≠ 2 := fun h2 ↦ by
    have h0 := hall ⟨0, by omega⟩; rw [h2, map_ofNat] at h0; norm_num at h0
  rcases exists_two_lt_abs_trace_of_mem_hilbertGamma1 σ hfin hη hg htr with ⟨i, hi⟩
  linarith [hall i]

/-- When $|\mathrm{Nm}(\eta)| > 4^n$, $\Gamma_1(\eta)$ acts freely on $\mathbb{H}^n$. -/
theorem hilbertGamma1_eq_one_of_hilbertAction_eq (σ : Fin n ≃ (F →+* ℝ))
    (hfin : Module.finrank ℚ F = n) (hη : 4 ^ n < Ideal.absNorm η) {g : SL(2, F)}
    (hg : g ∈ hilbertGamma1 𝔞 η) {z : Fin n → ℍ} (hfix : hilbertAction σ g z = z) :
    g = 1 := by
  by_cases hsc : ∃ i : Fin n,
      Matrix.SpecialLinearGroup.mapGL ℝ (embedSL2 σ g i) ∈ Subgroup.center (GL (Fin 2) ℝ)
  · rcases hsc with ⟨i, hi⟩
    rcases (Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hi) with ⟨c, hc⟩
    have hgi : (embedSL2 σ g i).1 = Matrix.scalar (Fin 2) c := by simpa using hc.symm
    have hdet : (embedSL2 σ g i).1.det = 1 := (embedSL2 σ g i).2
    rw [hgi, Matrix.det_fin_two] at hdet
    have hg_off : ∀ r s : Fin 2, r ≠ s → g.1 r s = 0 := fun r s hrs ↦ (σ i).injective <| by
      simpa [embedSL2_apply_entry, Matrix.scalar_apply, Matrix.diagonal_apply, hrs] using
        congrArg (fun m ↦ m r s) hgi
    rcases sq_eq_one_iff.mp (show c ^ 2 = 1 by simpa [sq] using hdet) with rfl | rfl
    · ext r s; fin_cases r <;> fin_cases s
      · exact (σ i).injective (by simpa using congrArg (fun m ↦ m 0 0) hgi)
      · exact hg_off 0 1 (by decide)
      · exact hg_off 1 0 (by decide)
      · exact (σ i).injective (by simpa using congrArg (fun m ↦ m 1 1) hgi)
    · exfalso
      have hg00 : g.1 0 0 = -1 := (σ i).injective (by simpa using congrArg (fun m ↦ m 0 0) hgi)
      have hg11 : g.1 1 1 = -1 := (σ i).injective (by simpa using congrArg (fun m ↦ m 1 1) hgi)
      exact trace_ne_neg_two_of_mem_hilbertGamma1 σ hfin hη hg
        (by rw [Matrix.trace_fin_two, hg00, hg11]; ring)
  · push Not at hsc; exfalso
    refine not_forall_abs_trace_lt_two_of_mem_hilbertGamma1 σ hfin hη hg fun i ↦ ?_
    let gi := Matrix.SpecialLinearGroup.mapGL ℝ (embedSL2 σ g i)
    have hdet_pos : 0 < gi.val.det := by
      change 0 < (embedSL2 σ g i).1.det; rw [(embedSL2 σ g i).2]; norm_num
    have hfix_i : gi • z i = z i := by
      have h := congrFun hfix i; rwa [hilbertAction_apply] at h
    have hdiscr : (embedSL2 σ g i).1.discr < 0 := by
      change gi.val.discr < 0
      exact UpperHalfPlane.isElliptic_of_exists_smul_eq_self hdet_pos (hsc i) ⟨z i, hfix_i⟩
    rw [Matrix.discr_fin_two, (embedSL2 σ g i).2, Matrix.trace_fin_two] at hdiscr
    rw [show (embedSL2 σ g i).1 0 0 + (embedSL2 σ g i).1 1 1 = σ i g.1.trace by
      rw [Matrix.trace_fin_two, map_add]; simp] at hdiscr
    exact abs_lt_of_sq_lt_sq (by linarith) (by positivity)

omit [NumberField F] in
/-- For any $g \in \mathrm{SL}_2(F)$ with $\mathrm{tr}(g) = 2$, $(g - 1)^2 = 0$. -/
theorem sub_one_sq_eq_zero_of_trace_eq_two {g : SL(2, F)} (htr : g.1.trace = 2) :
    (g.1 - 1) ^ 2 = 0 := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have hd := g.2; rwa [Matrix.det_fin_two] at hd
  rw [Matrix.trace_fin_two] at htr
  ext i j; fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination g.1 0 0 * htr - hdet
  · linear_combination g.1 0 1 * htr
  · linear_combination g.1 1 0 * htr
  · linear_combination g.1 1 1 * htr - hdet

/-- When $|\mathrm{Nm}(\eta)| > 4^n$, any parabolic element $g \in \Gamma_1(\eta)$
($\mathrm{tr}(g)^2 = 4$) has $\mathrm{tr}(g) = 2$. -/
theorem trace_eq_two_of_trace_sq_eq_four_of_mem_hilbertGamma1 (σ : Fin n ≃ (F →+* ℝ))
    (hfin : Module.finrank ℚ F = n) (hη : 4 ^ n < Ideal.absNorm η) {g : SL(2, F)}
    (hg : g ∈ hilbertGamma1 𝔞 η) (hpar : g.1.trace ^ 2 = 4) :
    g.1.trace = 2 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show g.1.trace ^ 2 = (2 : F) ^ 2 by rw [hpar]; norm_num)
    with h2 | hm2
  · exact h2
  · exact absurd hm2 (trace_ne_neg_two_of_mem_hilbertGamma1 σ hfin hη hg)

/-- When $|\mathrm{Nm}(\eta)| > 4^n$, every parabolic element $g \in \Gamma_1(\eta)$ is unipotent:
$(g - 1)^2 = 0$. -/
theorem sub_one_sq_eq_zero_of_trace_sq_eq_four_of_mem_hilbertGamma1 (σ : Fin n ≃ (F →+* ℝ))
    (hfin : Module.finrank ℚ F = n) (hη : 4 ^ n < Ideal.absNorm η) {g : SL(2, F)}
    (hg : g ∈ hilbertGamma1 𝔞 η) (hpar : g.1.trace ^ 2 = 4) :
    (g.1 - 1) ^ 2 = 0 :=
  sub_one_sq_eq_zero_of_trace_eq_two
    (trace_eq_two_of_trace_sq_eq_four_of_mem_hilbertGamma1 σ hfin hη hg hpar)

end NoEllipticAndUnipotent

/-! ### 5. Unconditional Semisimple Displacement Bounds -/

section SemisimpleBounds

variable {F : Type*} [Field F] [NumberField F] {n : ℕ}
variable {𝔞 : FractionalIdeal (𝓞 F)⁰ F} {η : Ideal (𝓞 F)}

private lemma log_le_arsinh_half {t : ℝ} (ht : 0 < t) : Real.log t ≤ Real.arsinh (t / 2) := by
  rw [Real.arsinh]; apply Real.log_le_log ht
  have hsqrt : t / 2 ≤ √(1 + (t / 2) ^ 2) :=
    (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  linarith

/-- Semisimple $\mathrm{arcosh}$ lower bound: for $|\mathrm{Nm}(\eta)| > 4^n$,
$g \in \Gamma_1(\eta)$ with $\mathrm{tr}(g) \ne 2$, and $z \in \mathbb{H}^n$,
$\mathrm{arcosh}\bigl(\frac{1}{2} |\mathrm{Nm}(\eta)|^{1/n} - 1\bigr) \le
\frac{1}{2} d_{\mathbb{H}^n}(z, g \cdot z)$. -/
theorem arcosh_le_half_hilbertDist_of_trace_ne_two (σ : Fin n ≃ (F →+* ℝ))
    (hfin : Module.finrank ℚ F = n) (hη : 4 ^ n < Ideal.absNorm η) {g : SL(2, F)}
    (hg : g ∈ hilbertGamma1 𝔞 η) (htr : g.1.trace ≠ 2) (z : Fin n → ℍ) :
    Real.arcosh ((Ideal.absNorm η : ℝ) ^ ((n : ℝ)⁻¹) / 2 - 1) ≤
      (1 / 2 : ℝ) * hilbertDist z (hilbertAction σ g z) := by
  have hn : 1 ≤ n := hfin ▸ Module.finrank_pos
  rcases exists_abs_trace_sub_two_ge_of_mem_hilbertGamma1 σ hfin hg htr with ⟨i, hi⟩
  have h4lt := four_lt_absNorm_rpow hn hη
  have htri : |σ i g.1.trace - 2| ≤ |σ i g.1.trace| + 2 := by simpa using abs_sub (σ i g.1.trace) 2
  have htr_i : (embedSL2 σ g i).1.trace = σ i g.1.trace := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]; simp
  have h1 := (Real.arcosh_le_arcosh (by linarith) (by rw [htr_i]; linarith)).mpr
    (show (Ideal.absNorm η : ℝ) ^ ((n : ℝ)⁻¹) / 2 - 1 ≤ |(embedSL2 σ g i).1.trace| / 2 by
      rw [htr_i]; linarith)
  have h2 := UpperHalfPlane.arcosh_abs_trace_div_two_le_half_hypDist (embedSL2 σ g i)
    (by rw [htr_i]; linarith) (z i)
  have h3 := hypDist_le_hilbertDist z (hilbertAction σ g z) i
  rw [hilbertAction_apply] at h3; linarith

/-- Sharp semisimple $\mathrm{arsinh}$ lower bound: for $|\mathrm{Nm}(\eta)| > 4^n$,
$g \in \Gamma_1(\eta)$ with $\mathrm{tr}(g) \ne 2$, and $z \in \mathbb{H}^n$,
$\mathrm{arsinh}\bigl(\frac{1}{2} |\mathrm{Nm}(\eta)|^{1/(2n)}\bigr) \le
\frac{1}{2} d_{\mathbb{H}^n}(z, g \cdot z)$. -/
theorem arsinh_le_half_hilbertDist_of_trace_ne_two (σ : Fin n ≃ (F →+* ℝ))
    (hfin : Module.finrank ℚ F = n) (hη : 4 ^ n < Ideal.absNorm η) {g : SL(2, F)}
    (hg : g ∈ hilbertGamma1 𝔞 η) (htr : g.1.trace ≠ 2) (z : Fin n → ℍ) :
    Real.arsinh ((Ideal.absNorm η : ℝ) ^ ((2 * n : ℝ)⁻¹) / 2) ≤
      (1 / 2 : ℝ) * hilbertDist z (hilbertAction σ g z) := by
  have hn : 1 ≤ n := hfin ▸ Module.finrank_pos
  rcases exists_trace_sub_two_mem_of_mem_hilbertGamma1 hg with ⟨x, hxη, hx_eq⟩
  have hx_ne : x ≠ 0 := fun hx0 ↦ htr <| sub_eq_zero.mp <| hx_eq.symm.trans (by simp [hx0])
  rcases exists_trace_add_two_of_mem_hilbertModularGroup
    (hilbertGamma1_le_hilbertModularGroup 𝔞 η hg) with ⟨y, hy_eq⟩
  have hy_ne : y ≠ 0 := fun hy0 ↦ trace_ne_neg_two_of_mem_hilbertGamma1 σ hfin hη hg <|
    eq_neg_of_add_eq_zero_left <| hy_eq.symm.trans (by simp [hy0])
  have hprod_sub : (Ideal.absNorm η : ℝ) ≤ ∏ i : Fin n, |σ i g.1.trace - 2| := by
    have h1 := absNorm_le_abs_prod_realEmbedding_of_mem σ hfin hxη hx_ne
    rw [Finset.abs_prod] at h1
    exact h1.trans_eq (Finset.prod_congr rfl fun i _ ↦ by rw [hx_eq, map_sub, map_ofNat])
  have hprod_add : (1 : ℝ) ≤ ∏ i : Fin n, |σ i g.1.trace + 2| := by
    have h1 := one_le_abs_prod_realEmbedding_of_ne_zero σ hfin hy_ne
    rw [Finset.abs_prod] at h1
    exact h1.trans_eq (Finset.prod_congr rfl fun i _ ↦ by rw [hy_eq, map_add, map_ofNat])
  have hprod_sq : (Ideal.absNorm η : ℝ) ≤ ∏ i : Fin n, |σ i g.1.trace ^ 2 - 4| := by
    calc (Ideal.absNorm η : ℝ) = (Ideal.absNorm η : ℝ) * 1 := (mul_one _).symm
      _ ≤ (∏ i : Fin n, |σ i g.1.trace - 2|) * (∏ i : Fin n, |σ i g.1.trace + 2|) :=
        mul_le_mul hprod_sub hprod_add zero_le_one (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      _ = ∏ i : Fin n, |σ i g.1.trace ^ 2 - 4| := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [← abs_mul]; congr 1; ring
  rcases exists_ge_rpow_of_prod_ge hn (fun _ ↦ abs_nonneg _) (Nat.cast_nonneg _) hprod_sq with
    ⟨i, hi⟩
  have h4lt := four_lt_absNorm_rpow hn hη
  have htr_gt2 : 2 < |σ i g.1.trace| := by
    by_contra hle; push Not at hle
    have hsq_le : σ i g.1.trace ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hle 2; rw [sq_abs] at this; linarith
    have habs_le : |σ i g.1.trace ^ 2 - 4| ≤ 4 := by
      rw [abs_of_nonpos (by linarith)]; nlinarith [sq_nonneg (σ i g.1.trace)]
    linarith
  have htr_i : (embedSL2 σ g i).1.trace = σ i g.1.trace := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]; simp
  have hsq_ge : (Ideal.absNorm η : ℝ) ^ ((n : ℝ)⁻¹) ≤ (embedSL2 σ g i).1.trace ^ 2 - 4 := by
    have hpos_sub : 0 ≤ σ i g.1.trace ^ 2 - 4 := by
      have := pow_lt_pow_left₀ htr_gt2 (by positivity) (by decide : 2 ≠ 0)
      rw [sq_abs] at this; linarith
    rw [htr_i]; rwa [abs_of_nonneg hpos_sub] at hi
  have hsinh_sq :=
    UpperHalfPlane.trace_sq_sub_four_div_four_le_sinh_half_hypDist_sq (embedSL2 σ g i) (z i)
  have hrpow_sq : ((Ideal.absNorm η : ℝ) ^ ((2 * n : ℝ)⁻¹) / 2) ^ 2 =
      (Ideal.absNorm η : ℝ) ^ ((n : ℝ)⁻¹) / 4 := by
    rw [div_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (Nat.cast_nonneg _),
      show (2 * (n : ℝ))⁻¹ * ((2 : ℕ) : ℝ) = (n : ℝ)⁻¹ by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp [hn0]]
    norm_num
  have hsinh_val : (Ideal.absNorm η : ℝ) ^ ((2 * n : ℝ)⁻¹) / 2 ≤
      Real.sinh ((1 / 2 : ℝ) * UpperHalfPlane.hypDist (z i) (embedSL2 σ g i • z i)) :=
    le_of_sq_le_sq (by rw [hrpow_sq]; linarith)
      (Real.sinh_nonneg_iff.mpr (mul_nonneg (by positivity) (UpperHalfPlane.hypDist_nonneg _ _)))
  have harsinh_le : Real.arsinh ((Ideal.absNorm η : ℝ) ^ ((2 * n : ℝ)⁻¹) / 2) ≤
      (1 / 2 : ℝ) * UpperHalfPlane.hypDist (z i) (embedSL2 σ g i • z i) :=
    (Real.arsinh_strictMono.monotone hsinh_val).trans_eq (Real.arsinh_sinh _)
  have hpi := hypDist_le_hilbertDist z (hilbertAction σ g z) i
  rw [hilbertAction_apply] at hpi; linarith

/-- Unconditional Bakker–Tsimerman logarithmic semisimple displacement bound:
$\frac{1}{n} \log |\mathrm{Nm}(\eta)| - 1 \le \frac{1}{2} d_{\mathbb{H}^n}(z, g \cdot z)$. -/
theorem log_sub_one_le_half_hilbertDist_of_trace_ne_two (σ : Fin n ≃ (F →+* ℝ))
    (hfin : Module.finrank ℚ F = n) (hη : 4 ^ n < Ideal.absNorm η) {g : SL(2, F)}
    (hg : g ∈ hilbertGamma1 𝔞 η) (htr : g.1.trace ≠ 2) (z : Fin n → ℍ) :
    (1 / (n : ℝ)) * Real.log (Ideal.absNorm η : ℝ) - 1 ≤
      (1 / 2 : ℝ) * hilbertDist z (hilbertAction σ g z) := by
  have hn : 1 ≤ n := hfin ▸ Module.finrank_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_pos : (0 : ℝ) < (Ideal.absNorm η : ℝ) :=
    lt_trans (by positivity : (0 : ℝ) < (4 : ℝ) ^ n) (by exact_mod_cast hη)
  set M : ℝ := (Ideal.absNorm η : ℝ) ^ ((n : ℝ)⁻¹)
  have h4lt : (4 : ℝ) < M := four_lt_absNorm_rpow hn hη
  rw [← show Real.log M = (1 / (n : ℝ)) * Real.log (Ideal.absNorm η : ℝ) by
    rw [Real.log_rpow hη_pos]; ring]
  by_cases hM5 : M ≤ 5
  · have hars := arsinh_le_half_hilbertDist_of_trace_ne_two σ hfin hη hg htr z
    have hM_half : M ^ ((2 : ℝ)⁻¹) = (Ideal.absNorm η : ℝ) ^ ((2 * n : ℝ)⁻¹) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; field_simp [hn_pos.ne']
    have h1_le : 1 ≤ (Ideal.absNorm η : ℝ) ^ ((2 * n : ℝ)⁻¹) / 2 := by
      rw [← hM_half]
      have h4 : (2 : ℝ) = (4 : ℝ) ^ ((2 : ℝ)⁻¹) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      have h2_le : (2 : ℝ) ≤ M ^ ((2 : ℝ)⁻¹) :=
        h4.trans_le (Real.rpow_le_rpow (by norm_num) h4lt.le (by positivity))
      linarith
    have he2 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hlog5 : Real.log 5 - 1 ≤ Real.arsinh 1 := by
      rw [Real.arsinh, show Real.log 5 - 1 = Real.log (5 / Real.exp 1) by
        rw [Real.log_div (by norm_num) (Real.exp_ne_zero 1), Real.log_exp]]
      apply Real.log_le_log (by positivity)
      have h5div : 5 / Real.exp 1 ≤ 2 := (div_le_iff₀ (Real.exp_pos 1)).mpr (by linarith)
      calc 5 / Real.exp 1 ≤ 1 + 1 := by linarith
        _ ≤ 1 + √(1 + 1 ^ 2) := by
          gcongr; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hlogM_le : Real.log M ≤ Real.log 5 := Real.log_le_log (by linarith) hM5
    have hars1 := Real.arsinh_strictMono.monotone h1_le
    linarith
  · push Not at hM5
    have harc := arcosh_le_half_hilbertDist_of_trace_ne_two σ hfin hη hg htr z
    set u : ℝ := M / 2 - 1 with hu
    have hu_ge : (3 / 2 : ℝ) ≤ u := by linarith
    have hsqrt_ge : (2 / 3 : ℝ) * u ≤ √(u ^ 2 - 1) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ (2 / 3 : ℝ) * u)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hlogM_le : Real.log M - 1 ≤ Real.arcosh u := by
      rw [Real.arcosh, show Real.log M - 1 = Real.log (M / Real.exp 1) by
        rw [Real.log_div (by linarith) (Real.exp_ne_zero 1), Real.log_exp]]
      apply Real.log_le_log (by positivity)
      have hMdiv : M / Real.exp 1 ≤ M / 2 :=
        (div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)).mpr (by nlinarith)
      linarith
    exact hlogM_le.trans harc

end SemisimpleBounds

/-! ### 6. Cusp Horoballs, Normalized Lattices, Thick Part, and Parabolic Bounds -/

section CuspsAndThickPart

variable {n : ℕ} {ι : Type*}

/-- Product unipotent translation matrix $T_b \in \mathrm{SL}_2(\mathbb{R})^n$. -/
noncomputable def translation (b : Fin n → ℝ) : Fin n → SL(2, ℝ) :=
  fun i ↦ UpperHalfPlane.translationSL2 (b i)

@[simp, grind =]
theorem translation_apply (b : Fin n → ℝ) (i : Fin n) :
    translation b i = UpperHalfPlane.translationSL2 (b i) := by rw [translation]

@[simp]
theorem translation_zero : translation (0 : Fin n → ℝ) = 1 := by
  ext i r s; simp [translation_apply]

theorem translation_add (b₁ b₂ : Fin n → ℝ) :
    translation (b₁ + b₂) = translation b₁ * translation b₂ := by
  ext i r s
  change (translation (b₁ + b₂) i).1 r s = (translation b₁ i * translation b₂ i).1 r s
  rw [translation_apply, translation_apply, translation_apply, Pi.add_apply,
    UpperHalfPlane.translationSL2_add]

theorem translation_neg (b : Fin n → ℝ) : translation (-b) = (translation b)⁻¹ := by
  ext i r s
  change (translation (-b) i).1 r s = (translation b i)⁻¹.1 r s
  rw [translation_apply, translation_apply, Pi.neg_apply, UpperHalfPlane.translationSL2_neg]

/-- Upper-triangular parabolic stabilizer subgroup $P_\infty(\mathbb{R}) \le
\mathrm{SL}_2(\mathbb{R})^n$. -/
def upperTriangularSubgroup (n : ℕ) : Subgroup (Fin n → SL(2, ℝ)) where
  carrier := {g : Fin n → SL(2, ℝ) | ∀ i : Fin n, (g i).1 1 0 = 0}
  one_mem' _ := rfl
  mul_mem' {g h} hg hh i := by
    change ((g i).1 * (h i).1) 1 0 = 0; simp [Matrix.mul_apply, Fin.sum_univ_two, hg i, hh i]
  inv_mem' {g} hg i := by
    change (g i)⁻¹.1 1 0 = 0
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp [hg i]

@[simp, grind =]
theorem mem_upperTriangularSubgroup_iff {g : Fin n → SL(2, ℝ)} :
    g ∈ upperTriangularSubgroup n ↔ ∀ i : Fin n, (g i).1 1 0 = 0 := by
  rw [upperTriangularSubgroup]; rfl

/-- Unipotent parabolic subgroup $U_\infty(\mathbb{R}) \le P_\infty(\mathbb{R})$. -/
def unipotentSubgroup (n : ℕ) : Subgroup (Fin n → SL(2, ℝ)) where
  carrier := {g : Fin n → SL(2, ℝ) | ∀ i : Fin n,
    (g i).1 0 0 = 1 ∧ (g i).1 1 0 = 0 ∧ (g i).1 1 1 = 1}
  one_mem' _ := ⟨rfl, rfl, rfl⟩
  mul_mem' {g h} hg hh i := by
    rcases hg i with ⟨hg00, hg10, hg11⟩; rcases hh i with ⟨hh00, hh10, hh11⟩
    refine ⟨?_, ?_, ?_⟩ <;> change ((g i).1 * (h i).1) _ _ = _ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hg00, hg10, hg11, hh00, hh10, hh11]
  inv_mem' {g} hg i := by
    rcases hg i with ⟨hg00, hg10, hg11⟩
    refine ⟨?_, ?_, ?_⟩ <;> change (g i)⁻¹.1 _ _ = _ <;>
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] <;> simp [hg00, hg10, hg11]

@[simp, grind =]
theorem mem_unipotentSubgroup_iff {g : Fin n → SL(2, ℝ)} :
    g ∈ unipotentSubgroup n ↔
      ∀ i : Fin n, (g i).1 0 0 = 1 ∧ (g i).1 1 0 = 0 ∧ (g i).1 1 1 = 1 := by
  rw [unipotentSubgroup]; rfl

theorem mem_unipotentSubgroup_iff_exists_translation {g : Fin n → SL(2, ℝ)} :
    g ∈ unipotentSubgroup n ↔ ∃ b : Fin n → ℝ, g = translation b := by
  constructor
  · intro hg; refine ⟨fun i ↦ (g i).1 0 1, ?_⟩
    ext i r s; rcases mem_unipotentSubgroup_iff.mp hg i with ⟨h00, h10, h11⟩
    fin_cases r <;> fin_cases s <;> simp [translation_apply, h00, h10, h11]
  · rintro ⟨b, rfl⟩; rw [mem_unipotentSubgroup_iff]; intro i; simp [translation_apply]

/-- Any upper-triangular element with coordinatewise trace $2$ is a unipotent translation. -/
theorem exists_translation_of_mem_upperTriangularSubgroup_of_trace_eq_two
    {g : Fin n → SL(2, ℝ)} (hg : g ∈ upperTriangularSubgroup n)
    (htr : ∀ i : Fin n, (g i).1.trace = 2) :
    ∃ b : Fin n → ℝ, g = translation b := by
  rw [← mem_unipotentSubgroup_iff_exists_translation, mem_unipotentSubgroup_iff]
  intro i
  have h10 : (g i).1 1 0 = 0 := mem_upperTriangularSubgroup_iff.mp hg i
  have hdet : (g i).1 0 0 * (g i).1 1 1 = 1 := by
    have hd := (g i).2; rwa [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hd
  have hsum : (g i).1 0 0 + (g i).1 1 1 = 2 := by simpa [Matrix.trace_fin_two] using htr i
  have h00 : (g i).1 0 0 = 1 := sub_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    have hsub : (g i).1 1 1 = 2 - (g i).1 0 0 := by linarith
    rw [hsub] at hdet; nlinarith
  exact ⟨h00, h10, by linarith⟩

/-- Imaginary-part product $N(z) = \prod_{i=1}^n \mathrm{Im}(z_i)$ on $\mathbb{H}^n$. -/
noncomputable def imProd (z : Fin n → ℍ) : ℝ := ∏ i : Fin n, (z i).im

theorem imProd_def (z : Fin n → ℍ) : imProd z = ∏ i : Fin n, (z i).im := by rw [imProd]

theorem imProd_pos (z : Fin n → ℍ) : 0 < imProd z := by
  rw [imProd_def]; exact Finset.prod_pos fun i _ ↦ (z i).im_pos

/-- Coordinate product norm $\mathrm{Nm}_\infty(b) = \prod_{i=1}^n b_i$ on $\mathbb{R}^n$. -/
def prodNorm (b : Fin n → ℝ) : ℝ := ∏ i : Fin n, b i

theorem prodNorm_def (b : Fin n → ℝ) : prodNorm b = ∏ i : Fin n, b i := by rw [prodNorm]

/-- Height-threshold horoball $\{z \in \mathbb{H}^n \mid t < \prod_{i=1}^n \mathrm{Im}(z_i)\}$. -/
def horoball (t : ℝ) : Set (Fin n → ℍ) := {z : Fin n → ℍ | t < imProd z}

@[simp, grind =]
theorem mem_horoball_iff {t : ℝ} {z : Fin n → ℍ} : z ∈ horoball t ↔ t < imProd z := by
  rw [horoball]; rfl

/-- Depth-$s$ horoball $U(s) = \{z \in \mathbb{H}^n \mid N(z) > 1 / s\}$ based at $\infty$. -/
noncomputable def horoballOfDepth (s : ℝ) : Set (Fin n → ℍ) := horoball s⁻¹

@[simp, grind =]
theorem mem_horoballOfDepth_iff {s : ℝ} {z : Fin n → ℍ} :
    z ∈ horoballOfDepth s ↔ s⁻¹ < imProd z := by
  rw [horoballOfDepth, mem_horoball_iff]

/-- Normalization $\min_{0 \ne \lambda \in \Lambda} |\mathrm{Nm}_\infty(\lambda)| = 1$ for a cusp
translation lattice $\Lambda \le \mathbb{R}^n$. -/
def IsNormalizedCuspLattice (Λ : AddSubgroup (Fin n → ℝ)) : Prop :=
  IsLeast {r : ℝ | ∃ b ∈ Λ, b ≠ 0 ∧ r = |prodNorm b|} 1

@[simp, grind =]
theorem isNormalizedCuspLattice_iff {Λ : AddSubgroup (Fin n → ℝ)} :
    IsNormalizedCuspLattice Λ ↔ IsLeast {r : ℝ | ∃ b ∈ Λ, b ≠ 0 ∧ r = |prodNorm b|} 1 := by
  rw [IsNormalizedCuspLattice]

theorem one_le_abs_prodNorm_of_isNormalizedCuspLattice {Λ : AddSubgroup (Fin n → ℝ)}
    (hΛ : IsNormalizedCuspLattice Λ) {b : Fin n → ℝ} (hb : b ∈ Λ) (hne : b ≠ 0) :
    (1 : ℝ) ≤ |prodNorm b| :=
  (isNormalizedCuspLattice_iff.mp hΛ).2 ⟨b, hb, hne, rfl⟩

/-- Stabilizer subgroup $\Gamma_c = \Gamma \cap g^{-1} P_\infty(\mathbb{R}) g$. -/
def cuspStabilizer (Γ : Subgroup (Fin n → SL(2, ℝ))) (g : Fin n → SL(2, ℝ)) :
    Subgroup (Fin n → SL(2, ℝ)) :=
  Γ ⊓ (upperTriangularSubgroup n).comap (MulAut.conj g).toMonoidHom

@[simp, grind =]
theorem mem_cuspStabilizer_iff {Γ : Subgroup (Fin n → SL(2, ℝ))} {g γ : Fin n → SL(2, ℝ)} :
    γ ∈ cuspStabilizer Γ g ↔ γ ∈ Γ ∧ g * γ * g⁻¹ ∈ upperTriangularSubgroup n := by
  rw [cuspStabilizer]; rfl

/-- Unipotent translation lattice $\Lambda_c \le \mathbb{R}^n$ at a cusp conjugated to $\infty$. -/
def cuspTranslationLattice (Γ : Subgroup (Fin n → SL(2, ℝ))) (g : Fin n → SL(2, ℝ)) :
    AddSubgroup (Fin n → ℝ) where
  carrier := {b : Fin n → ℝ | g⁻¹ * translation b * g ∈ Γ}
  zero_mem' := by simp
  add_mem' {b₁ b₂} h₁ h₂ := by
    have heq : g⁻¹ * translation (b₁ + b₂) * g =
        (g⁻¹ * translation b₁ * g) * (g⁻¹ * translation b₂ * g) := by
      rw [translation_add]; group
    rw [Set.mem_ofPred_eq, heq]; exact Γ.mul_mem h₁ h₂
  neg_mem' {b} hb := by
    have heq : g⁻¹ * translation (-b) * g = (g⁻¹ * translation b * g)⁻¹ := by
      rw [translation_neg]; group
    rw [Set.mem_ofPred_eq, heq]; exact Γ.inv_mem hb

@[simp, grind =]
theorem mem_cuspTranslationLattice_iff {Γ : Subgroup (Fin n → SL(2, ℝ))} {g : Fin n → SL(2, ℝ)}
    {b : Fin n → ℝ} :
    b ∈ cuspTranslationLattice Γ g ↔ g⁻¹ * translation b * g ∈ Γ := by
  rw [cuspTranslationLattice]; rfl

/-- Horoball of depth $s$ at a cusp conjugated to $\infty$ by $g$. -/
noncomputable def cuspHoroball (g : Fin n → SL(2, ℝ)) (s : ℝ) : Set (Fin n → ℍ) :=
  {z : Fin n → ℍ | g • z ∈ horoballOfDepth s}

@[simp, grind =]
theorem mem_cuspHoroball_iff {g : Fin n → SL(2, ℝ)} {s : ℝ} {z : Fin n → ℍ} :
    z ∈ cuspHoroball g s ↔ s⁻¹ < imProd (g • z) := by
  rw [cuspHoroball]; exact mem_horoballOfDepth_iff

/-- Quotient image $H_c(s) \subseteq \Gamma \backslash \mathbb{H}^n$ of a depth-$s$ horoball. -/
noncomputable def cuspHoroballImage (Γ : Subgroup (Fin n → SL(2, ℝ))) (g : Fin n → SL(2, ℝ))
    (s : ℝ) : Set (MulAction.orbitRel.Quotient Γ (Fin n → ℍ)) :=
  Quotient.mk (MulAction.orbitRel Γ (Fin n → ℍ)) '' cuspHoroball g s

@[simp, grind =]
theorem mem_cuspHoroballImage_iff {Γ : Subgroup (Fin n → SL(2, ℝ))} {g : Fin n → SL(2, ℝ)} {s : ℝ}
    {x : MulAction.orbitRel.Quotient Γ (Fin n → ℍ)} :
    x ∈ cuspHoroballImage Γ g s ↔
      ∃ z ∈ cuspHoroball g s, Quotient.mk (MulAction.orbitRel Γ (Fin n → ℍ)) z = x := by
  rw [cuspHoroballImage]; rfl

/-- Admissibility of a cusp depth $s > 0$ for a cusp family `cuspConj`. -/
def IsAdmissibleCuspDepth (Γ : Subgroup (Fin n → SL(2, ℝ)))
    (cuspConj : ι → (Fin n → SL(2, ℝ))) (s : ℝ) : Prop :=
  0 < s ∧
    (∀ c : ι, ∀ z ∈ cuspHoroball (cuspConj c) s, ∀ γ ∈ Γ,
      γ • z ∈ cuspHoroball (cuspConj c) s → γ ∈ cuspStabilizer Γ (cuspConj c)) ∧
    Pairwise fun c₁ c₂ : ι ↦
      Disjoint (cuspHoroballImage Γ (cuspConj c₁) s) (cuspHoroballImage Γ (cuspConj c₂) s)

@[simp, grind =]
theorem isAdmissibleCuspDepth_iff {Γ : Subgroup (Fin n → SL(2, ℝ))}
    {cuspConj : ι → (Fin n → SL(2, ℝ))} {s : ℝ} :
    IsAdmissibleCuspDepth Γ cuspConj s ↔
      0 < s ∧
        (∀ c : ι, ∀ z ∈ cuspHoroball (cuspConj c) s, ∀ γ ∈ Γ,
          γ • z ∈ cuspHoroball (cuspConj c) s → γ ∈ cuspStabilizer Γ (cuspConj c)) ∧
        Pairwise fun c₁ c₂ : ι ↦
          Disjoint (cuspHoroballImage Γ (cuspConj c₁) s) (cuspHoroballImage Γ (cuspConj c₂) s) := by
  rw [IsAdmissibleCuspDepth]

/-- Uniform depth $d$ of the cusps: supremum of admissible cusp depths $s > 0$. -/
noncomputable def uniformCuspDepth (Γ : Subgroup (Fin n → SL(2, ℝ)))
    (cuspConj : ι → (Fin n → SL(2, ℝ))) : ℝ :=
  sSup {s : ℝ | IsAdmissibleCuspDepth Γ cuspConj s}

theorem uniformCuspDepth_def (Γ : Subgroup (Fin n → SL(2, ℝ))) (cuspConj : ι → (Fin n → SL(2, ℝ))) :
    uniformCuspDepth Γ cuspConj = sSup {s : ℝ | IsAdmissibleCuspDepth Γ cuspConj s} := by
  rw [uniformCuspDepth]

/-- Canonical horoball $H_c = H_c(d) \subseteq \Gamma \backslash \mathbb{H}^n$ at cusp $c$. -/
noncomputable def canonicalHoroball (Γ : Subgroup (Fin n → SL(2, ℝ)))
    (cuspConj : ι → (Fin n → SL(2, ℝ))) (c : ι) :
    Set (MulAction.orbitRel.Quotient Γ (Fin n → ℍ)) :=
  cuspHoroballImage Γ (cuspConj c) (uniformCuspDepth Γ cuspConj)

theorem canonicalHoroball_def (Γ : Subgroup (Fin n → SL(2, ℝ))) (cuspConj : ι → (Fin n → SL(2, ℝ)))
    (c : ι) : canonicalHoroball Γ cuspConj c =
      cuspHoroballImage Γ (cuspConj c) (uniformCuspDepth Γ cuspConj) := by rw [canonicalHoroball]

/-- Thick part $X_{\Gamma, \mathrm{thick}} = X_\Gamma \setminus \bigcup_c H_c$. -/
noncomputable def thickPart (Γ : Subgroup (Fin n → SL(2, ℝ)))
    (cuspConj : ι → (Fin n → SL(2, ℝ))) : Set (MulAction.orbitRel.Quotient Γ (Fin n → ℍ)) :=
  (⋃ c : ι, canonicalHoroball Γ cuspConj c)ᶜ

@[simp, grind =]
theorem mem_thickPart_iff {Γ : Subgroup (Fin n → SL(2, ℝ))} {cuspConj : ι → (Fin n → SL(2, ℝ))}
    {x : MulAction.orbitRel.Quotient Γ (Fin n → ℍ)} :
    x ∈ thickPart Γ cuspConj ↔ ∀ c : ι, x ∉ canonicalHoroball Γ cuspConj c := by
  rw [thickPart]; simp

/-- Any lift $z \in \mathbb{H}^n$ of a point in the thick part satisfies
$N(\mathrm{cuspConj}_c \cdot z) \le d^{-1}$ at every cusp $c$. -/
theorem imProd_le_inv_uniformCuspDepth_of_mem_thickPart {Γ : Subgroup (Fin n → SL(2, ℝ))}
    {cuspConj : ι → (Fin n → SL(2, ℝ))} {z : Fin n → ℍ}
    (hz : Quotient.mk (MulAction.orbitRel Γ (Fin n → ℍ)) z ∈ thickPart Γ cuspConj) (c : ι) :
    imProd (cuspConj c • z) ≤ (uniformCuspDepth Γ cuspConj)⁻¹ := by
  by_contra hlt; push Not at hlt
  exact (mem_thickPart_iff.mp hz c) <| by
    rw [canonicalHoroball_def, mem_cuspHoroballImage_iff]
    exact ⟨z, mem_cuspHoroball_iff.mpr hlt, rfl⟩

/-- Unconditional parabolic translation lower bound: if $n \ge 1$,
$|\mathrm{Nm}_\infty(b)| \ge c \ge 0$, and $N(z) \le s^{-1}$ ($s > 0$), then
$\frac{1}{2} d_{\mathbb{H}^n}(z, T_b \cdot z) \ge
\mathrm{arsinh}\bigl(\frac{1}{2} (c s)^{1/n}\bigr)$. -/
theorem arsinh_le_half_hilbertDist_translation (hn : 1 ≤ n) {b : Fin n → ℝ} {z : Fin n → ℍ}
    {c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (hb : c ≤ |prodNorm b|) (hz : imProd z ≤ s⁻¹) :
    Real.arsinh ((1 / 2 : ℝ) * (c * s) ^ ((n : ℝ)⁻¹)) ≤
      (1 / 2 : ℝ) * hilbertDist z (translation b • z) := by
  set u : Fin n → ℝ := fun i ↦ |b i| / (z i).im
  have hprod_u : c * s ≤ ∏ i : Fin n, u i := by
    have hprod_eq : ∏ i : Fin n, u i = |prodNorm b| / imProd z := by
      simp only [u, prodNorm_def, imProd_def, Finset.prod_div_distrib, Finset.abs_prod]
    rw [hprod_eq, le_div_iff₀ (imProd_pos z)]
    calc c * s * imProd z ≤ c * s * s⁻¹ := mul_le_mul_of_nonneg_left hz (mul_nonneg hc hs.le)
      _ = c := by field_simp [hs.ne']
      _ ≤ |prodNorm b| := hb
  rcases exists_ge_rpow_of_prod_ge hn (fun i ↦ div_nonneg (abs_nonneg _) (z i).im_pos.le)
    (mul_nonneg hc hs.le) hprod_u with ⟨i, hi⟩
  have hcoord : (1 / 2 : ℝ) * UpperHalfPlane.hypDist (z i) (translation b i • z i) =
      Real.arsinh (u i / 2) := by
    rw [translation_apply, UpperHalfPlane.half_hypDist_translationSL2]; congr 1; simp only [u]; ring
  have hars : Real.arsinh ((1 / 2 : ℝ) * (c * s) ^ ((n : ℝ)⁻¹)) ≤ Real.arsinh (u i / 2) :=
    Real.arsinh_strictMono.monotone (by linarith)
  have hpi : UpperHalfPlane.hypDist (z i) (translation b i • z i) ≤
      hilbertDist z (translation b • z) := hypDist_le_hilbertDist z (translation b • z) i
  linarith

/-- Parabolic translation bound for a normalized cusp lattice $\Lambda$ and $z \notin U(d)$. -/
theorem arsinh_le_half_hilbertDist_translation_of_isNormalizedCuspLattice (hn : 1 ≤ n)
    {Λ : AddSubgroup (Fin n → ℝ)} (hΛ : IsNormalizedCuspLattice Λ) {b : Fin n → ℝ} (hb : b ∈ Λ)
    (hb_ne : b ≠ 0) {z : Fin n → ℍ} {d : ℝ} (hd : 0 < d) (hz : z ∉ horoballOfDepth d) :
    Real.arsinh ((1 / 2 : ℝ) * d ^ ((n : ℝ)⁻¹)) ≤
      (1 / 2 : ℝ) * hilbertDist z (translation b • z) := by
  have hz' : imProd z ≤ d⁻¹ := by rwa [mem_horoballOfDepth_iff, not_lt] at hz
  simpa using arsinh_le_half_hilbertDist_translation hn zero_le_one hd
    (one_le_abs_prodNorm_of_isNormalizedCuspLattice hΛ hb hb_ne) hz'

/-- Parabolic translation bound specialized to cusp depth $d \ge |\mathrm{Nm}(\eta)|^{1/2}$. -/
theorem arsinh_absNorm_le_half_hilbertDist_translation {F : Type*} [Field F] [NumberField F]
    (hn : 1 ≤ n) {η : Ideal (𝓞 F)} {Λ : AddSubgroup (Fin n → ℝ)} (hΛ : IsNormalizedCuspLattice Λ)
    {b : Fin n → ℝ} (hb : b ∈ Λ) (hb_ne : b ≠ 0) {z : Fin n → ℍ} {d : ℝ} (hd : 0 < d)
    (hd_ge : (Ideal.absNorm η : ℝ) ^ (1 / 2 : ℝ) ≤ d) (hz : z ∉ horoballOfDepth d) :
    Real.arsinh ((1 / 2 : ℝ) * (Ideal.absNorm η : ℝ) ^ ((2 * n : ℝ)⁻¹)) ≤
      (1 / 2 : ℝ) * hilbertDist z (translation b • z) := by
  have h1 := arsinh_le_half_hilbertDist_translation_of_isNormalizedCuspLattice hn hΛ hb hb_ne hd hz
  have hpow : (Ideal.absNorm η : ℝ) ^ ((2 * n : ℝ)⁻¹) ≤ d ^ ((n : ℝ)⁻¹) := by
    have heq : (Ideal.absNorm η : ℝ) ^ ((2 * n : ℝ)⁻¹) =
        ((Ideal.absNorm η : ℝ) ^ (1 / 2 : ℝ)) ^ ((n : ℝ)⁻¹) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hn0]
    rw [heq]; exact Real.rpow_le_rpow (by positivity) hd_ge (by positivity)
  exact (Real.arsinh_strictMono.monotone (by linarith)).trans h1

/-- Comparison $\frac{1}{2n} \log m \le \mathrm{arsinh}\bigl(\frac{1}{2} m^{1/(2n)}\bigr)$ for
$m > 0$. -/
theorem half_log_absNorm_le_arsinh {m : ℕ} (hm : 0 < m) :
    (1 / (2 * (n : ℝ))) * Real.log (m : ℝ) ≤
      Real.arsinh ((1 / 2 : ℝ) * (m : ℝ) ^ ((2 * n : ℝ)⁻¹)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrpow_log : Real.log ((m : ℝ) ^ ((2 * n : ℝ)⁻¹)) =
      (1 / (2 * (n : ℝ))) * Real.log (m : ℝ) := by rw [Real.log_rpow hm_pos]; ring
  rw [← hrpow_log, show (1 / 2 : ℝ) * (m : ℝ) ^ ((2 * n : ℝ)⁻¹) =
      (m : ℝ) ^ ((2 * n : ℝ)⁻¹) / 2 by ring]
  exact log_le_arsinh_half (Real.rpow_pos_of_pos hm_pos _)

section ThickPartInjRadius

variable {F : Type*} [Field F] [NumberField F] {𝔞 : FractionalIdeal (𝓞 F)⁰ F} {η : Ideal (𝓞 F)}

/-- Combined thick-part injectivity radius lower bound ($\mathrm{arsinh}$ form)
for $|\mathrm{Nm}(\eta)| > 4^n$. -/
theorem hilbertQuotientInjRadius_thickPart_ge_arsinh (σ : Fin n ≃ (F →+* ℝ))
    (hfin : Module.finrank ℚ F = n) (cuspConj : ι → (Fin n → SL(2, ℝ))) (h𝔞 : 𝔞 ≠ 0)
    (hη : 4 ^ n < Ideal.absNorm η)
    (hnorm : ∀ c : ι, IsNormalizedCuspLattice
      (cuspTranslationLattice ((hilbertGamma1 𝔞 η).map (embedSL2 σ)) (cuspConj c)))
    (hpar_cusp : ∀ g ∈ hilbertGamma1 𝔞 η, g ≠ 1 → g.1.trace = 2 →
      ∃ c : ι, embedSL2 σ g ∈
        cuspStabilizer ((hilbertGamma1 𝔞 η).map (embedSL2 σ)) (cuspConj c))
    (hd_ge : (Ideal.absNorm η : ℝ) ^ (1 / 2 : ℝ) ≤
      uniformCuspDepth ((hilbertGamma1 𝔞 η).map (embedSL2 σ)) cuspConj) {z : Fin n → ℍ}
    (hz : Quotient.mk (MulAction.orbitRel ((hilbertGamma1 𝔞 η).map (embedSL2 σ)) (Fin n → ℍ)) z ∈
      thickPart ((hilbertGamma1 𝔞 η).map (embedSL2 σ)) cuspConj) :
    Real.arsinh ((1 / 2 : ℝ) * (Ideal.absNorm η : ℝ) ^ ((2 * n : ℝ)⁻¹)) ≤
      hilbertQuotientInjRadius ((hilbertGamma1 𝔞 η).map (embedSL2 σ))
        (Quotient.mk (MulAction.orbitRel ((hilbertGamma1 𝔞 η).map (embedSL2 σ))
          (Fin n → ℍ)) z) := by
  have hn : 1 ≤ n := hfin ▸ Module.finrank_pos
  set Γ := (hilbertGamma1 𝔞 η).map (embedSL2 σ); set d := uniformCuspDepth Γ cuspConj
  have hη_pos : (0 : ℝ) < (Ideal.absNorm η : ℝ) :=
    lt_trans (by positivity : (0 : ℝ) < (4 : ℝ) ^ n) (by exact_mod_cast hη)
  have hd_pos : 0 < d := lt_of_lt_of_le (Real.rpow_pos_of_pos hη_pos _) hd_ge
  rw [hilbertQuotientInjRadius_mk]
  apply le_hilbertInjRadius_of_forall
  · rcases exists_ne_one_mem_hilbertGamma1 h𝔞 η with ⟨g, hg, hg1⟩
    exact ⟨embedSL2 σ g, ⟨g, hg, rfl⟩,
      fun h1 ↦ hg1 (embedSL2_injective hn σ (h1.trans (map_one (embedSL2 σ)).symm))⟩
  · rintro _ ⟨g, hg, rfl⟩ hγ1
    have hg1 : g ≠ 1 := fun h ↦ hγ1 (by rw [h, map_one])
    by_cases htr : g.1.trace = 2
    · rcases hpar_cusp g hg hg1 htr with ⟨c, hc⟩
      have hconj_tr :
          ∀ i : Fin n, ((cuspConj c * embedSL2 σ g * (cuspConj c)⁻¹) i).1.trace = 2 := fun i ↦ by
        have hstep : ((cuspConj c * embedSL2 σ g * (cuspConj c)⁻¹) i).1.trace =
            (embedSL2 σ g i).1.trace := by
          change ((cuspConj c i).1 * (embedSL2 σ g i).1 * (cuspConj c i)⁻¹.1).trace = _
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
            show (cuspConj c i)⁻¹.1 * (cuspConj c i).1 = 1 from
              congrArg Subtype.val (inv_mul_cancel (cuspConj c i)), Matrix.one_mul]
        rw [hstep, Matrix.trace_fin_two, embedSL2_apply_entry, embedSL2_apply_entry, ← map_add,
          ← Matrix.trace_fin_two, htr, map_ofNat]
      rcases exists_translation_of_mem_upperTriangularSubgroup_of_trace_eq_two
        (mem_cuspStabilizer_iff.mp hc).2 hconj_tr with ⟨b, hb_eq⟩
      have hb_mem : b ∈ cuspTranslationLattice Γ (cuspConj c) := by
        rw [mem_cuspTranslationLattice_iff,
          show (cuspConj c)⁻¹ * translation b * cuspConj c = embedSL2 σ g by rw [← hb_eq]; group]
        exact ⟨g, hg, rfl⟩
      have hb_ne : b ≠ 0 := fun hb0 ↦ hγ1 <| by
        rw [hb0, translation_zero] at hb_eq
        simpa [mul_assoc] using congrArg (fun x ↦ (cuspConj c)⁻¹ * x * cuspConj c) hb_eq
      have hw_out : cuspConj c • z ∉ horoballOfDepth d := by
        rw [mem_horoballOfDepth_iff, not_lt]
        exact imProd_le_inv_uniformCuspDepth_of_mem_thickPart hz c
      have hdist_eq : hilbertDist z (embedSL2 σ g • z) =
          hilbertDist (cuspConj c • z) (translation b • (cuspConj c • z)) := by
        calc hilbertDist z (embedSL2 σ g • z)
            = hilbertDist (cuspConj c • z) (cuspConj c • (embedSL2 σ g • z)) :=
              (hilbertDist_smul (cuspConj c) z _).symm
          _ = hilbertDist (cuspConj c • z) (translation b • (cuspConj c • z)) := by
              congr 1; rw [← hb_eq]; simp [mul_smul]
      rw [hdist_eq]
      exact arsinh_absNorm_le_half_hilbertDist_translation hn (hnorm c) hb_mem hb_ne hd_pos hd_ge
        hw_out
    · have hsemi := arsinh_le_half_hilbertDist_of_trace_ne_two σ hfin hη hg htr z
      rw [hilbertAction_eq_smul] at hsemi
      rwa [show (1 / 2 : ℝ) * (Ideal.absNorm η : ℝ) ^ ((2 * n : ℝ)⁻¹) =
          (Ideal.absNorm η : ℝ) ^ ((2 * n : ℝ)⁻¹) / 2 by ring]

/-- Logarithmic thick-part injectivity radius lower bound: for $|\mathrm{Nm}(\eta)| > 4^n$,
$\mathrm{inj}_{X_1(\eta)}(x) \ge \frac{1}{2n} \log |\mathrm{Nm}(\eta)|$. -/
theorem hilbertQuotientInjRadius_thickPart_ge_log (σ : Fin n ≃ (F →+* ℝ))
    (hfin : Module.finrank ℚ F = n) (cuspConj : ι → (Fin n → SL(2, ℝ))) (h𝔞 : 𝔞 ≠ 0)
    (hη : 4 ^ n < Ideal.absNorm η)
    (hnorm : ∀ c : ι, IsNormalizedCuspLattice
      (cuspTranslationLattice ((hilbertGamma1 𝔞 η).map (embedSL2 σ)) (cuspConj c)))
    (hpar_cusp : ∀ g ∈ hilbertGamma1 𝔞 η, g ≠ 1 → g.1.trace = 2 →
      ∃ c : ι, embedSL2 σ g ∈
        cuspStabilizer ((hilbertGamma1 𝔞 η).map (embedSL2 σ)) (cuspConj c))
    (hd_ge : (Ideal.absNorm η : ℝ) ^ (1 / 2 : ℝ) ≤
      uniformCuspDepth ((hilbertGamma1 𝔞 η).map (embedSL2 σ)) cuspConj) {z : Fin n → ℍ}
    (hz : Quotient.mk (MulAction.orbitRel ((hilbertGamma1 𝔞 η).map (embedSL2 σ)) (Fin n → ℍ)) z ∈
      thickPart ((hilbertGamma1 𝔞 η).map (embedSL2 σ)) cuspConj) :
    (1 / (2 * (n : ℝ))) * Real.log (Ideal.absNorm η : ℝ) ≤
      hilbertQuotientInjRadius ((hilbertGamma1 𝔞 η).map (embedSL2 σ))
        (Quotient.mk (MulAction.orbitRel ((hilbertGamma1 𝔞 η).map (embedSL2 σ))
          (Fin n → ℍ)) z) :=
  (half_log_absNorm_le_arsinh (n := n) (lt_of_le_of_lt (Nat.zero_le _) hη)).trans
    (hilbertQuotientInjRadius_thickPart_ge_arsinh σ hfin cuspConj h𝔞 hη hnorm hpar_cusp hd_ge hz)

end ThickPartInjRadius

end CuspsAndThickPart

/-! ### 7. Concrete Nontrivial Witnesses over `ℚ` -/

section ConcreteWitnesses

/-- The unique real embedding equivalence $\mathrm{Fin}\, 1 \simeq (\mathbb{Q} \to \mathbb{R})$. -/
noncomputable def ratRealEmbeddingEquiv : Fin 1 ≃ (ℚ →+* ℝ) where
  toFun _ := Rat.castHom ℝ
  invFun _ := 0
  left_inv i := (Fin.eq_zero i).symm
  right_inv _ := Subsingleton.elim _ _

theorem ratRealEmbeddingEquiv_def : ratRealEmbeddingEquiv 0 = Rat.castHom ℝ := by
  rw [ratRealEmbeddingEquiv]; rfl

/-- The principal ideal $(m) \subseteq \mathcal{O}_{\mathbb{Q}}$ has absolute norm $m$. -/
theorem absNorm_span_rat_natCast (m : ℕ) : Ideal.absNorm (Ideal.span {(m : 𝓞 ℚ)}) = m := by
  rw [Ideal.absNorm_span_singleton]
  have hnorm : Algebra.norm ℤ (m : 𝓞 ℚ) = (m : ℤ) := by
    rw [show (m : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) (m : ℤ) by simp, Algebra.norm_algebraMap]
    have hrank : Module.finrank ℤ (𝓞 ℚ) = 1 := by simpa using NumberField.RingOfIntegers.rank ℚ
    rw [hrank, pow_one]
  rw [hnorm]; exact Int.natAbs_natCast m

private lemma rat_intCast_mem_one (k : ℤ) : (k : ℚ) ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) :=
  (FractionalIdeal.mem_one_iff (𝓞 ℚ)⁰).mpr ⟨(k : 𝓞 ℚ), by simp⟩

private lemma rat_neg_natCast_mem_span (m : ℕ) :
    (-(m : ℚ)) ∈ ((Ideal.span {(m : 𝓞 ℚ)} : Ideal (𝓞 ℚ)) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) :=
  (FractionalIdeal.mem_coeIdeal (𝓞 ℚ)⁰).mpr
    ⟨-(m : 𝓞 ℚ), (Ideal.span {(m : 𝓞 ℚ)}).neg_mem (Ideal.subset_span rfl), by
      rw [map_neg, map_natCast]⟩

/-- Active witness over $F = \mathbb{Q}$, $n = 1$, $\mathfrak{a} = (1)$, $\eta = (5)$:
$|\mathrm{Nm}(\eta)| = 5 > 4^1$, $\Gamma_1((5))$ acts freely on $\mathbb{H}^1$, excludes $-1$,
is proper in $\Gamma(1)$, and contains a hyperbolic element satisfying the semisimple bound. -/
theorem rat_level_five_witness :
    let η : Ideal (𝓞 ℚ) := Ideal.span {(5 : 𝓞 ℚ)}
    4 ^ 1 < Ideal.absNorm η ∧ (-1 : SL(2, ℚ)) ∉ hilbertGamma1 1 η ∧
      (∀ g ∈ hilbertGamma1 (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) η, ∀ z : Fin 1 → ℍ,
        hilbertAction ratRealEmbeddingEquiv g z = z → g = 1) ∧
      (∃ g ∈ hilbertGamma1 (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) η, g ≠ 1 ∧ g.1.trace ≠ 2 ∧
        ∀ z : Fin 1 → ℍ,
          Real.arsinh ((Ideal.absNorm η : ℝ) ^ ((2 * (1 : ℕ) : ℝ)⁻¹) / 2) ≤
            (1 / 2 : ℝ) * hilbertDist z (hilbertAction ratRealEmbeddingEquiv g z)) ∧
      (∃ s ∈ hilbertModularGroup (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ), s ∉ hilbertGamma1 1 η) := by
  intro η
  have hnorm5 : Ideal.absNorm η = 5 := absNorm_span_rat_natCast 5
  have h4lt : 4 ^ 1 < Ideal.absNorm η := by omega
  have hfin : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  refine ⟨h4lt, neg_one_not_mem_hilbertGamma1 ratRealEmbeddingEquiv hfin h4lt,
    fun g hg z hfix ↦
      hilbertGamma1_eq_one_of_hilbertAction_eq ratRealEmbeddingEquiv hfin h4lt hg hfix, ?_, ?_⟩
  · let g : SL(2, ℚ) := ⟨Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => (-4 : ℚ) | 0, 1 => 1 | 1, 0 => (-5 : ℚ) | 1, 1 => 1,
      by norm_num [Matrix.det_fin_two]⟩
    have hneg5 : (-5 : ℚ) ∈ (η : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
      simpa only [Nat.cast_ofNat] using rat_neg_natCast_mem_span 5
    have hg_mem : g ∈ hilbertGamma1 (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) η := by
      rw [mem_hilbertGamma1_iff, mem_hilbertModularGroup_iff]
      refine ⟨⟨by simpa [g] using rat_intCast_mem_one (-4), by simp [g],
        by simpa [g] using rat_intCast_mem_one (-5), by simp [g]⟩,
        by rwa [show g.1 0 0 - 1 = (-5 : ℚ) by norm_num [g]], by rw [mul_one]; exact hneg5⟩
    have hg_ne1 : g ≠ 1 := fun h ↦ by
      have h00 := congrArg (fun m : SL(2, ℚ) ↦ m.1 0 0) h; norm_num [g] at h00
    have hg_tr : g.1.trace ≠ 2 := by rw [Matrix.trace_fin_two]; norm_num [g]
    exact ⟨g, hg_mem, hg_ne1, hg_tr, fun z ↦
      arsinh_le_half_hilbertDist_of_trace_ne_two ratRealEmbeddingEquiv hfin h4lt hg_mem hg_tr z⟩
  · let s : SL(2, ℚ) := ⟨Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => (0 : ℚ) | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0,
      by norm_num [Matrix.det_fin_two]⟩
    refine ⟨s, mem_hilbertModularGroup_iff.mpr ⟨by simp [s],
      by simpa [s] using rat_intCast_mem_one (-1), by simp [s], by simp [s]⟩, fun hs ↦ ?_⟩
    rcases (FractionalIdeal.mem_coeIdeal (𝓞 ℚ)⁰).mp (mem_hilbertGamma1_iff.mp hs).2.1 with
      ⟨x, hxη, hx_eq⟩
    have hx_neg1 : x = -1 := NumberField.RingOfIntegers.coe_injective (by simpa [s] using hx_eq)
    subst hx_neg1
    have htop : η = ⊤ := Ideal.eq_top_of_isUnit_mem η (by simpa using η.neg_mem hxη) isUnit_one
    rw [htop, Ideal.absNorm_top] at hnorm5; omega

/-- Sharpness witness for $|\mathrm{Nm}(\eta)| > 4^n$: at $F = \mathbb{Q}$, $\eta = (4)$,
$|\mathrm{Nm}(\eta)| = 4^1$ and $\Gamma_1((4))$ contains a non-unipotent parabolic element. -/
theorem rat_level_four_sharpness_witness :
    let η : Ideal (𝓞 ℚ) := Ideal.span {(4 : 𝓞 ℚ)}
    Ideal.absNorm η = 4 ^ 1 ∧
      ∃ g ∈ hilbertGamma1 (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) η,
        g.1.trace ^ 2 = 4 ∧ g.1.trace ≠ 2 := by
  intro η
  have hnorm4 : Ideal.absNorm η = 4 := absNorm_span_rat_natCast 4
  refine ⟨by rw [hnorm4, pow_one], ?_⟩
  let g : SL(2, ℚ) := ⟨Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => (-3 : ℚ) | 0, 1 => 1 | 1, 0 => (-4 : ℚ) | 1, 1 => 1,
    by norm_num [Matrix.det_fin_two]⟩
  have hneg4 : (-4 : ℚ) ∈ (η : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
    simpa only [Nat.cast_ofNat] using rat_neg_natCast_mem_span 4
  refine ⟨g, ?_, by rw [Matrix.trace_fin_two]; norm_num [g],
    by rw [Matrix.trace_fin_two]; norm_num [g]⟩
  rw [mem_hilbertGamma1_iff, mem_hilbertModularGroup_iff]
  exact ⟨⟨by simpa [g] using rat_intCast_mem_one (-3), by simp [g],
    by simpa [g] using rat_intCast_mem_one (-4), by simp [g]⟩,
    by rwa [show g.1 0 0 - 1 = (-4 : ℚ) by norm_num [g]], by rw [mul_one]; exact hneg4⟩

/-- Non-vacuity and non-tautology witnesses for `HilbertModular.IsNormalizedCuspLattice`:
$\mathbb{Z}$ is normalized on $\mathbb{R}^1$, while $2\mathbb{Z}$ is not. -/
theorem isNormalizedCuspLattice_witnesses :
    (∃ Λ : AddSubgroup (Fin 1 → ℝ), IsNormalizedCuspLattice Λ) ∧
      (∃ Λ : AddSubgroup (Fin 1 → ℝ), ¬ IsNormalizedCuspLattice Λ) := by
  constructor
  · refine ⟨AddSubgroup.closure {fun _ : Fin 1 ↦ (1 : ℝ)}, isNormalizedCuspLattice_iff.mpr ⟨?_, ?_⟩⟩
    · exact ⟨fun _ ↦ 1, AddSubgroup.subset_closure rfl,
        fun h0 ↦ by have := congrFun h0 0; norm_num at this, by simp [prodNorm_def]⟩
    · rintro r ⟨b, hb, hb_ne, rfl⟩
      rcases AddSubgroup.mem_closure_singleton.mp hb with ⟨k, rfl⟩
      have hk_ne : k ≠ 0 := fun hk0 ↦ hb_ne <| by ext i; simp [hk0]
      simpa [prodNorm_def] using (show (1 : ℝ) ≤ |(k : ℝ)| by exact_mod_cast Int.one_le_abs hk_ne)
  · refine ⟨AddSubgroup.closure {fun _ : Fin 1 ↦ (2 : ℝ)}, fun h ↦ ?_⟩
    rcases (isNormalizedCuspLattice_iff.mp h).1 with ⟨b, hb, _, hb1⟩
    rcases AddSubgroup.mem_closure_singleton.mp hb with ⟨k, rfl⟩
    have h2k : |(2 * k : ℤ)| = 1 := by
      exact_mod_cast (show |((2 * k : ℤ) : ℝ)| = 1 by simpa [prodNorm_def, mul_comm] using hb1.symm)
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h2k with h | h <;> omega

end ConcreteWitnesses

end HilbertModular
