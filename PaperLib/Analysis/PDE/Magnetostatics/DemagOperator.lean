module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import TauCeti.Analysis.InnerProductSpace.RankOne

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Three-Dimensional Magnetostatic Demagnetizing Symbol and Operator

This module develops the three-dimensional Euclidean vector-algebra carriers, the magnetostatic
demagnetizing Fourier multiplier symbol $M(\xi)$, the whole-space demagnetizing (stray) field
operator $H_d$ on $L^2(\mathbb{R}^3; \mathbb{R}^3)$, and its fundamental Hilbert-space properties
(Fourier multiplier identity, non-expansiveness, self-adjointness, negative idempotence, and the
quadratic energy identity).

## Main declarations

* Carriers, complexification, conjugation, and cross product: `PaperLib.Magnetostatics.Vec3`,
  `PaperLib.Magnetostatics.CVec3`, `PaperLib.Magnetostatics.mkThreeCLM`,
  `PaperLib.Magnetostatics.mkThreeCLM_apply`, `PaperLib.Magnetostatics.toComplexVec3`,
  `PaperLib.Magnetostatics.reVec3`, `PaperLib.Magnetostatics.imVec3`,
  `PaperLib.Magnetostatics.conjVec3`, `PaperLib.Magnetostatics.crossCVec3`,
  `PaperLib.Magnetostatics.norm_crossCVec3_le`,
  `PaperLib.Magnetostatics.aestronglyMeasurable_crossCVec3_right`,
  `PaperLib.Magnetostatics.eq_zero_of_inner_eq_zero_of_crossCVec3_eq_zero`.
* Demagnetizing Fourier symbol: `PaperLib.Magnetostatics.demagSymbol`,
  `PaperLib.Magnetostatics.demagSymbol_apply`, `PaperLib.Magnetostatics.demagSymbol_zero`,
  `PaperLib.Magnetostatics.demagSymbol_neg`, `PaperLib.Magnetostatics.norm_demagSymbol_eq`,
  `PaperLib.Magnetostatics.norm_demagSymbol_le_one`,
  `PaperLib.Magnetostatics.inner_demagSymbol_symm`,
  `PaperLib.Magnetostatics.demagSymbol_demagSymbol`,
  `PaperLib.Magnetostatics.demagSymbol_conjVec3`,
  `PaperLib.Magnetostatics.demagSymbol_neg_conjVec3`.
* Whole-space demagnetizing operator and Hilbert-space properties:
  `PaperLib.Magnetostatics.toComplexVec3Lp`, `PaperLib.Magnetostatics.coeFn_toComplexVec3Lp`,
  `PaperLib.Magnetostatics.proj_bochnerPlancherelEquiv`,
  `PaperLib.Magnetostatics.bochnerPlancherelEquiv_coord_ae`,
  `PaperLib.Magnetostatics.demagSymbolMulLM`, `PaperLib.Magnetostatics.demagSymbolMulLM_apply`,
  `PaperLib.Magnetostatics.demagSymbolMulOp`, `PaperLib.Magnetostatics.demagSymbolMulOp_apply`,
  `PaperLib.Magnetostatics.coeFn_demagSymbolMulOp_ae`, `PaperLib.Magnetostatics.demagComplexOp`,
  `PaperLib.Magnetostatics.bochnerPlancherelEquiv_demagComplexOp`,
  `PaperLib.Magnetostatics.demagField`, `PaperLib.Magnetostatics.toComplexVec3Lp_demagField`,
  `PaperLib.Magnetostatics.bochnerPlancherelEquiv_demagField_ae`,
  `PaperLib.Magnetostatics.norm_demagField_le`, `PaperLib.Magnetostatics.inner_demagField_symm`,
  `PaperLib.Magnetostatics.demagField_demagField`,
  `PaperLib.Magnetostatics.neg_inner_demagField_self`.
-/

public section

noncomputable section

namespace PaperLib.Magnetostatics

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace RealInnerProductSpace SchwartzMap Topology

/-! ### Three-dimensional carriers, complexification, conjugation, and cross product -/

section VectorAlgebra

/-- Three-dimensional real Euclidean space $\mathbb{R}^3$. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Three-dimensional complex Euclidean space $\mathbb{C}^3$. -/
abbrev CVec3 := EuclideanSpace ℂ (Fin 3)

/-- Helper constructing an $\mathbb{R}$-linear contraction $\mathbb{K}_1^3 \to \mathbb{K}_2^3$
from a coordinatewise additive, $\mathbb{R}$-homogeneous, norm-nonincreasing map. -/
def mkThreeCLM {𝕜₁ 𝕜₂ : Type*} [RCLike 𝕜₁] [RCLike 𝕜₂]
    (f : 𝕜₁ → 𝕜₂) (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf_smul : ∀ (c : ℝ) x, f ((c : 𝕜₁) * x) = (c : 𝕜₂) * f x)
    (hf_norm : ∀ x, ‖f x‖ ≤ ‖x‖) :
    EuclideanSpace 𝕜₁ (Fin 3) →L[ℝ] EuclideanSpace 𝕜₂ (Fin 3) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ f (v i)
      map_add' := fun u v ↦ by ext i; simp [hf_add]
      map_smul' := fun c v ↦ by
        ext i; simp only [PiLp.smul_apply, RCLike.real_smul_eq_coe_mul, hf_smul]; rfl }
    1 fun v ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      exact Finset.sum_le_sum fun i _ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hf_norm _)

/-- Coordinate evaluation of `mkThreeCLM`. -/
@[simp, grind =]
theorem mkThreeCLM_apply {𝕜₁ 𝕜₂ : Type*} [RCLike 𝕜₁] [RCLike 𝕜₂]
    (f : 𝕜₁ → 𝕜₂) (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf_smul : ∀ (c : ℝ) x, f ((c : 𝕜₁) * x) = (c : 𝕜₂) * f x)
    (hf_norm : ∀ x, ‖f x‖ ≤ ‖x‖) (v : EuclideanSpace 𝕜₁ (Fin 3)) (i : Fin 3) :
    mkThreeCLM f hf_add hf_smul hf_norm v i = f (v i) := by unfold mkThreeCLM; rfl

private lemma mkThreeCLM_norm_le {𝕜₁ 𝕜₂ : Type*} [RCLike 𝕜₁] [RCLike 𝕜₂]
    (f : 𝕜₁ → 𝕜₂) (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf_smul : ∀ (c : ℝ) x, f ((c : 𝕜₁) * x) = (c : 𝕜₂) * f x)
    (hf_norm : ∀ x, ‖f x‖ ≤ ‖x‖) : ‖mkThreeCLM f hf_add hf_smul hf_norm‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Coordinatewise $\mathbb{R}$-linear isometric complexification $\mathbb{R}^3 \to \mathbb{C}^3$.
-/
def toComplexVec3 : Vec3 →L[ℝ] CVec3 :=
  mkThreeCLM Complex.ofReal (fun x y ↦ by push_cast; ring)
    (fun c x ↦ by simp [Complex.coe_algebraMap]) (fun x ↦ by simp [Complex.norm_real])

/-- Definitional formula for `toComplexVec3`. -/
theorem toComplexVec3_def (v : Vec3) :
    toComplexVec3 v = WithLp.toLp 2 fun i ↦ (v i : ℂ) := by unfold toComplexVec3 mkThreeCLM; rfl

/-- Coordinate evaluation of `toComplexVec3`. -/
@[simp, grind =]
theorem toComplexVec3_apply (v : Vec3) (i : Fin 3) : toComplexVec3 v i = (v i : ℂ) := by
  unfold toComplexVec3 mkThreeCLM; rfl

/-- `toComplexVec3` preserves the Euclidean norm. -/
@[simp]
theorem norm_toComplexVec3 (v : Vec3) : ‖toComplexVec3 v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.norm_real]

/-- `toComplexVec3` maps the real inner product to the complexified inner product. -/
@[simp]
theorem inner_toComplexVec3 (u v : Vec3) :
    ⟪toComplexVec3 u, toComplexVec3 v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]

/-- `toComplexVec3` is injective. -/
theorem toComplexVec3_injective : Function.Injective toComplexVec3 := fun u v huv ↦ by
  ext i; exact Complex.ofReal_injective (congrArg (fun x : CVec3 ↦ x i) huv)

/-- Coordinatewise real-part projection $\mathbb{C}^3 \to \mathbb{R}^3$. -/
def reVec3 : CVec3 →L[ℝ] Vec3 :=
  mkThreeCLM Complex.re Complex.add_re (fun c x ↦ by simp) Complex.abs_re_le_norm

/-- Definitional formula for `reVec3`. -/
theorem reVec3_def (v : CVec3) : reVec3 v = WithLp.toLp 2 fun i ↦ (v i).re := by
  unfold reVec3 mkThreeCLM; rfl

/-- Coordinate evaluation of `reVec3`. -/
@[simp, grind =]
theorem reVec3_apply (v : CVec3) (i : Fin 3) : reVec3 v i = (v i).re := by
  unfold reVec3 mkThreeCLM; rfl

/-- `reVec3` is a left inverse to `toComplexVec3`. -/
@[simp]
theorem reVec3_toComplexVec3 (v : Vec3) : reVec3 (toComplexVec3 v) = v := by ext i; simp

/-- `reVec3` is a contraction. -/
theorem norm_reVec3_le (v : CVec3) : ‖reVec3 v‖ ≤ ‖v‖ := by
  simpa using reVec3.le_of_opNorm_le (mkThreeCLM_norm_le _ _ _ _) v

/-- Coordinatewise imaginary-part projection $\mathbb{C}^3 \to \mathbb{R}^3$. -/
def imVec3 : CVec3 →L[ℝ] Vec3 :=
  mkThreeCLM Complex.im Complex.add_im (fun c x ↦ by simp) Complex.abs_im_le_norm

/-- Definitional formula for `imVec3`. -/
theorem imVec3_def (v : CVec3) : imVec3 v = WithLp.toLp 2 fun i ↦ (v i).im := by
  unfold imVec3 mkThreeCLM; rfl

/-- Coordinate evaluation of `imVec3`. -/
@[simp, grind =]
theorem imVec3_apply (v : CVec3) (i : Fin 3) : imVec3 v i = (v i).im := by
  unfold imVec3 mkThreeCLM; rfl

/-- `imVec3` vanishes on `toComplexVec3 v`. -/
@[simp]
theorem imVec3_toComplexVec3 (v : Vec3) : imVec3 (toComplexVec3 v) = 0 := by ext i; simp

/-- Coordinatewise complex conjugation $\mathbb{C}^3 \to \mathbb{C}^3$. -/
def conjVec3 : CVec3 →L[ℝ] CVec3 :=
  mkThreeCLM star star_add (fun c x ↦ by simp) (fun x ↦ by simp)

/-- Definitional formula for `conjVec3`. -/
theorem conjVec3_def (v : CVec3) : conjVec3 v = WithLp.toLp 2 fun i ↦ star (v i) := by
  unfold conjVec3 mkThreeCLM; rfl

/-- Coordinate evaluation of `conjVec3`. -/
@[simp, grind =]
theorem conjVec3_apply (v : CVec3) (i : Fin 3) : conjVec3 v i = star (v i) := by
  unfold conjVec3 mkThreeCLM; rfl

/-- `conjVec3` is involutive. -/
@[simp]
theorem conjVec3_conjVec3 (v : CVec3) : conjVec3 (conjVec3 v) = v := by ext i; simp

/-- `conjVec3` fixes real vectors embedded via `toComplexVec3`. -/
@[simp]
theorem conjVec3_toComplexVec3 (v : Vec3) : conjVec3 (toComplexVec3 v) = toComplexVec3 v := by
  ext i; simp

/-- `conjVec3` acts on complex scalar multiples by conjugating the scalar. -/
theorem conjVec3_smul_complex (c : ℂ) (v : CVec3) :
    conjVec3 (c • v) = star c • conjVec3 v := by ext i; simp

/-- A vector fixed by `conjVec3` is the complexification of its real part. -/
theorem toComplexVec3_reVec3_of_conjVec3_eq {v : CVec3} (hv : conjVec3 v = v) :
    toComplexVec3 (reVec3 v) = v := by
  ext i; exact Complex.conj_eq_iff_re.mp (congrArg (fun x : CVec3 ↦ x i) hv)

/-- Inner product of a real vector with a conjugated complex vector. -/
theorem inner_toComplexVec3_conjVec3 (ξ : Vec3) (v : CVec3) :
    ⟪toComplexVec3 ξ, conjVec3 v⟫_ℂ = star ⟪toComplexVec3 ξ, v⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, star_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply]

/-- Complex bilinear three-dimensional cross product on `CVec3`. -/
def crossCVec3 (u v : CVec3) : CVec3 :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Definitional formula for `crossCVec3`. -/
theorem crossCVec3_def (u v : CVec3) :
    crossCVec3 u v =
      WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] := by
  unfold crossCVec3; rfl

/-- Zeroth coordinate of `crossCVec3`. -/
@[simp, grind =]
theorem crossCVec3_apply_zero (u v : CVec3) :
    crossCVec3 u v 0 = u 1 * v 2 - u 2 * v 1 := by unfold crossCVec3; rfl

/-- First coordinate of `crossCVec3`. -/
@[simp, grind =]
theorem crossCVec3_apply_one (u v : CVec3) :
    crossCVec3 u v 1 = u 2 * v 0 - u 0 * v 2 := by unfold crossCVec3; rfl

/-- Second coordinate of `crossCVec3`. -/
@[simp, grind =]
theorem crossCVec3_apply_two (u v : CVec3) :
    crossCVec3 u v 2 = u 0 * v 1 - u 1 * v 0 := by unfold crossCVec3; rfl

/-- Complex scalar homogeneity in the second slot of `crossCVec3`. -/
theorem crossCVec3_smul_right (u : CVec3) (c : ℂ) (v : CVec3) :
    crossCVec3 u (c • v) = c • crossCVec3 u v := by ext i; fin_cases i <;> simp <;> ring

/-- Subtractivity in the second slot of `crossCVec3`. -/
theorem crossCVec3_sub_right (u v₁ v₂ : CVec3) :
    crossCVec3 u (v₁ - v₂) = crossCVec3 u v₁ - crossCVec3 u v₂ := by
  ext i; fin_cases i <;> simp <;> ring

/-- Orthogonality of `toComplexVec3 ξ` to `crossCVec3 (toComplexVec3 ξ) v`. -/
theorem inner_toComplexVec3_crossCVec3 (ξ : Vec3) (v : CVec3) :
    ⟪toComplexVec3 ξ, crossCVec3 (toComplexVec3 ξ) v⟫_ℂ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, toComplexVec3_apply, Complex.conj_ofReal,
    crossCVec3_apply_zero, crossCVec3_apply_one, crossCVec3_apply_two]
  ring

/-- Skew-adjointness of `crossCVec3 (toComplexVec3 ξ)` against `Complex.I • ·`. -/
theorem inner_I_smul_crossCVec3 (ξ : Vec3) (u v : CVec3) :
    ⟪u, Complex.I • crossCVec3 (toComplexVec3 ξ) v⟫_ℂ =
      -Complex.I * ⟪crossCVec3 (toComplexVec3 ξ) u, v⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, map_sub, map_mul,
    toComplexVec3_apply, Complex.conj_ofReal, crossCVec3_apply_zero, crossCVec3_apply_one,
    crossCVec3_apply_two]
  ring

/-- Quadratic norm bound for the complex three-dimensional cross product:
`‖crossCVec3 u v‖ ≤ 4 * (‖u‖ * ‖v‖)`. -/
theorem norm_crossCVec3_le (u v : CVec3) : ‖crossCVec3 u v‖ ≤ 4 * (‖u‖ * ‖v‖) := by
  have hpair : ∀ a b c d : Fin 3, ‖u a * v b - u c * v d‖ ≤ 2 * (‖u‖ * ‖v‖) := fun a b c d ↦ by
    have ha := PiLp.norm_apply_le u a; have hb := PiLp.norm_apply_le v b
    have hc := PiLp.norm_apply_le u c; have hd := PiLp.norm_apply_le v d
    calc ‖u a * v b - u c * v d‖ ≤ ‖u a‖ * ‖v b‖ + ‖u c‖ * ‖v d‖ := by
            simpa [norm_mul] using norm_sub_le (u a * v b) (u c * v d)
      _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := by gcongr
      _ = 2 * (‖u‖ * ‖v‖) := by ring
  have hsq : ∀ i : Fin 3, ‖crossCVec3 u v i‖ ^ 2 ≤ 4 * (‖u‖ ^ 2 * ‖v‖ ^ 2) := fun i ↦ by
    have hc : ‖crossCVec3 u v i‖ ≤ 2 * (‖u‖ * ‖v‖) := by
      fin_cases i
      · exact hpair 1 2 2 1
      · exact hpair 2 0 0 2
      · exact hpair 0 1 1 0
    nlinarith [norm_nonneg (crossCVec3 u v i)]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, mul_pow,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h0 := hsq 0; have h1 := hsq 1; have h2 := hsq 2
  nlinarith [mul_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖v‖)]

/-- Almost-everywhere strong measurability of `ξ ↦ crossCVec3 (toComplexVec3 ξ) (W ξ)`. -/
theorem aestronglyMeasurable_crossCVec3_right {W : Vec3 → CVec3}
    (hW : AEStronglyMeasurable W volume) :
    AEStronglyMeasurable (fun ξ : Vec3 ↦ crossCVec3 (toComplexVec3 ξ) (W ξ)) volume := by
  have hcoord : ∀ j : Fin 3, AEStronglyMeasurable (fun ξ : Vec3 ↦ W ξ j) volume := fun j ↦
    (EuclideanSpace.proj j : CVec3 →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable hW
  have hreal : ∀ j : Fin 3, AEStronglyMeasurable (fun ξ : Vec3 ↦ (ξ j : ℂ)) volume := fun j ↦
    (EuclideanSpace.proj j : CVec3 →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
      toComplexVec3.continuous.aestronglyMeasurable
  have heq : (fun ξ : Vec3 ↦ crossCVec3 (toComplexVec3 ξ) (W ξ)) = fun ξ : Vec3 ↦
      ((ξ 1 : ℂ) * W ξ 2 - (ξ 2 : ℂ) * W ξ 1) • (EuclideanSpace.single 0 (1 : ℂ) : CVec3) +
      ((ξ 2 : ℂ) * W ξ 0 - (ξ 0 : ℂ) * W ξ 2) • (EuclideanSpace.single 1 (1 : ℂ) : CVec3) +
      ((ξ 0 : ℂ) * W ξ 1 - (ξ 1 : ℂ) * W ξ 0) • (EuclideanSpace.single 2 (1 : ℂ) : CVec3) := by
    ext ξ i
    fin_cases i <;> simp [crossCVec3_apply_zero, crossCVec3_apply_one, crossCVec3_apply_two]
  rw [heq]
  exact (((((hreal 1).mul (hcoord 2)).sub ((hreal 2).mul (hcoord 1))).smul_const _).add
    ((((hreal 2).mul (hcoord 0)).sub ((hreal 0).mul (hcoord 2))).smul_const _)).add
    ((((hreal 0).mul (hcoord 1)).sub ((hreal 1).mul (hcoord 0))).smul_const _)

private lemma cross_triple_alg (a₀ a₁ a₂ b₀ b₁ b₂ : ℂ) :
    (a₀ * a₀ + a₁ * a₁ + a₂ * a₂) * b₀ =
      a₀ * (b₀ * a₀ + b₁ * a₁ + b₂ * a₂) + a₁ * (a₁ * b₀ - a₀ * b₁) -
        a₂ * (a₀ * b₂ - a₂ * b₀) := by ring

/-- A vector in $\mathbb{C}^3$ orthogonal to $\xi \neq 0$ and having vanishing cross product with
$\xi$ must be zero. -/
theorem eq_zero_of_inner_eq_zero_of_crossCVec3_eq_zero {ξ : Vec3} (hξ : ξ ≠ 0) {z : CVec3}
    (hdot : ⟪toComplexVec3 ξ, z⟫_ℂ = 0) (hcross : crossCVec3 (toComplexVec3 ξ) z = 0) :
    z = 0 := by
  have hnorm : ((‖ξ‖ ^ 2 : ℝ) : ℂ) =
      (ξ 0 : ℂ) * (ξ 0 : ℂ) + (ξ 1 : ℂ) * (ξ 1 : ℂ) + (ξ 2 : ℂ) * (ξ 2 : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]; push_cast; ring
  have hinner : z 0 * (ξ 0 : ℂ) + z 1 * (ξ 1 : ℂ) + z 2 * (ξ 2 : ℂ) = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply] using hdot
  have hc0 : (ξ 1 : ℂ) * z 2 - (ξ 2 : ℂ) * z 1 = 0 := by
    simpa [crossCVec3_apply_zero] using congrArg (fun v : CVec3 ↦ v 0) hcross
  have hc1 : (ξ 2 : ℂ) * z 0 - (ξ 0 : ℂ) * z 2 = 0 := by
    simpa [crossCVec3_apply_one] using congrArg (fun v : CVec3 ↦ v 1) hcross
  have hc2 : (ξ 0 : ℂ) * z 1 - (ξ 1 : ℂ) * z 0 = 0 := by
    simpa [crossCVec3_apply_two] using congrArg (fun v : CVec3 ↦ v 2) hcross
  have hnz : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
  ext i; simp only [PiLp.zero_apply]
  refine mul_left_cancel₀ hnz ?_; rw [mul_zero, hnorm]
  fin_cases i
  · change ((ξ 0 : ℂ) * (ξ 0 : ℂ) + (ξ 1 : ℂ) * (ξ 1 : ℂ) + (ξ 2 : ℂ) * (ξ 2 : ℂ)) * z 0 = 0
    rw [cross_triple_alg (ξ 0) (ξ 1) (ξ 2) (z 0) (z 1) (z 2), hinner]
    linear_combination -(ξ 1 : ℂ) * hc2 + (ξ 2 : ℂ) * hc1
  · change ((ξ 0 : ℂ) * (ξ 0 : ℂ) + (ξ 1 : ℂ) * (ξ 1 : ℂ) + (ξ 2 : ℂ) * (ξ 2 : ℂ)) * z 1 = 0
    rw [show (ξ 0 : ℂ) * (ξ 0 : ℂ) + (ξ 1 : ℂ) * (ξ 1 : ℂ) + (ξ 2 : ℂ) * (ξ 2 : ℂ) =
      (ξ 1 : ℂ) * (ξ 1 : ℂ) + (ξ 2 : ℂ) * (ξ 2 : ℂ) + (ξ 0 : ℂ) * (ξ 0 : ℂ) from by ring,
      cross_triple_alg (ξ 1) (ξ 2) (ξ 0) (z 1) (z 2) (z 0),
      show z 1 * (ξ 1 : ℂ) + z 2 * (ξ 2 : ℂ) + z 0 * (ξ 0 : ℂ) = 0 from by
        linear_combination hinner]
    linear_combination -(ξ 2 : ℂ) * hc0 + (ξ 0 : ℂ) * hc2
  · change ((ξ 0 : ℂ) * (ξ 0 : ℂ) + (ξ 1 : ℂ) * (ξ 1 : ℂ) + (ξ 2 : ℂ) * (ξ 2 : ℂ)) * z 2 = 0
    rw [show (ξ 0 : ℂ) * (ξ 0 : ℂ) + (ξ 1 : ℂ) * (ξ 1 : ℂ) + (ξ 2 : ℂ) * (ξ 2 : ℂ) =
      (ξ 2 : ℂ) * (ξ 2 : ℂ) + (ξ 0 : ℂ) * (ξ 0 : ℂ) + (ξ 1 : ℂ) * (ξ 1 : ℂ) from by ring,
      cross_triple_alg (ξ 2) (ξ 0) (ξ 1) (z 2) (z 0) (z 1),
      show z 2 * (ξ 2 : ℂ) + z 0 * (ξ 0 : ℂ) + z 1 * (ξ 1 : ℂ) = 0 from by
        linear_combination hinner]
    linear_combination -(ξ 0 : ℂ) * hc1 + (ξ 1 : ℂ) * hc0

end VectorAlgebra

/-! ### Demagnetizing Fourier symbol -/

section DemagSymbol

/-- Fourier symbol of the 3D magnetostatic demagnetizing operator at frequency
$\xi \in \mathbb{R}^3$, acting as $-\|\xi\|^{-2} \langle \xi, v \rangle \xi$ for $\xi \neq 0$
and $0$ for $\xi = 0$. -/
def demagSymbol (ξ : Vec3) : CVec3 →L[ℂ] CVec3 :=
  -TauCeti.rankOneDivNormSq ℂ (toComplexVec3 ξ) (toComplexVec3 ξ)

/-- Definitional unfolding of `demagSymbol`. -/
theorem demagSymbol_def (ξ : Vec3) :
    demagSymbol ξ = -TauCeti.rankOneDivNormSq ℂ (toComplexVec3 ξ) (toComplexVec3 ξ) := by
  unfold demagSymbol; rfl

/-- Pointwise action formula for `demagSymbol` (valid for all $\xi \in \mathbb{R}^3$, including
$\xi = 0$ via total division). -/
@[simp, grind =]
theorem demagSymbol_apply (ξ : Vec3) (v : CVec3) :
    demagSymbol ξ v =
      -((((‖ξ‖ : ℂ) ^ 2)⁻¹ * ⟪toComplexVec3 ξ, v⟫_ℂ) • toComplexVec3 ξ) := by
  rw [demagSymbol_def, neg_apply, TauCeti.rankOneDivNormSq_apply, norm_toComplexVec3]; rfl

/-- At zero frequency, `demagSymbol 0 = 0`. -/
@[simp]
theorem demagSymbol_zero : demagSymbol 0 = 0 := by ext v i; simp

/-- Even parity of `demagSymbol`: `demagSymbol (-ξ) = demagSymbol ξ`. -/
theorem demagSymbol_neg (ξ : Vec3) : demagSymbol (-ξ) = demagSymbol ξ := by
  ext v i
  simp only [demagSymbol_apply, map_neg, norm_neg, inner_neg_left, mul_neg, smul_neg, neg_neg,
    neg_smul]

/-- Exact operator norm of `demagSymbol ξ`: `0` at `ξ = 0` and `1` for `ξ ≠ 0`. -/
theorem norm_demagSymbol_eq (ξ : Vec3) : ‖demagSymbol ξ‖ = if ξ = 0 then 0 else 1 := by
  rw [demagSymbol_def, norm_neg, TauCeti.norm_rankOneDivNormSq, norm_toComplexVec3]
  by_cases hξ : ξ = 0 <;> simp [hξ]

/-- Operator norm bound `‖demagSymbol ξ‖ ≤ 1` for every frequency $\xi \in \mathbb{R}^3$. -/
theorem norm_demagSymbol_le_one (ξ : Vec3) : ‖demagSymbol ξ‖ ≤ 1 := by
  rw [norm_demagSymbol_eq]; split_ifs <;> norm_num

/-- Hermitian symmetry of `demagSymbol ξ`: `⟪demagSymbol ξ u, v⟫_ℂ = ⟪u, demagSymbol ξ v⟫_ℂ`. -/
theorem inner_demagSymbol_symm (ξ : Vec3) (u v : CVec3) :
    ⟪demagSymbol ξ u, v⟫_ℂ = ⟪u, demagSymbol ξ v⟫_ℂ := by
  simp only [demagSymbol_apply, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right,
    map_mul, map_inv₀, map_pow, Complex.conj_ofReal, inner_conj_symm]
  ring

/-- Idempotent-negation law: `demagSymbol ξ (demagSymbol ξ v) = -demagSymbol ξ v`. -/
theorem demagSymbol_demagSymbol (ξ : Vec3) (v : CVec3) :
    demagSymbol ξ (demagSymbol ξ v) = -demagSymbol ξ v := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have hx : toComplexVec3 ξ ≠ 0 :=
      fun h ↦ hξ (toComplexVec3_injective (h.trans (map_zero _).symm))
    rw [demagSymbol_def, neg_apply, neg_apply, map_neg, neg_neg]
    have h1 := TauCeti.rankOneDivNormSq_apply (𝕜 := ℂ) (toComplexVec3 ξ) (toComplexVec3 ξ) v
    rw [h1, map_smul, TauCeti.rankOneDivNormSq_apply_self _ hx, ← h1, neg_neg]

/-- Compatibility of `demagSymbol ξ` with coordinatewise complex conjugation. -/
theorem demagSymbol_conjVec3 (ξ : Vec3) (v : CVec3) :
    demagSymbol ξ (conjVec3 v) = conjVec3 (demagSymbol ξ v) := by
  rw [demagSymbol_apply, demagSymbol_apply, map_neg, conjVec3_smul_complex, conjVec3_toComplexVec3,
    inner_toComplexVec3_conjVec3]
  congr 2; simp

/-- Combined parity and reality symmetry:
`demagSymbol (-ξ) (conjVec3 v) = conjVec3 (demagSymbol ξ v)`. -/
theorem demagSymbol_neg_conjVec3 (ξ : Vec3) (v : CVec3) :
    demagSymbol (-ξ) (conjVec3 v) = conjVec3 (demagSymbol ξ v) := by
  rw [demagSymbol_neg, demagSymbol_conjVec3]

end DemagSymbol

/-! ### Whole-space demagnetizing operator `demagField` -/

section DemagOperator

/-- Isometric embedding $L^2(\mathbb{R}^3; \mathbb{R}^3) \to L^2(\mathbb{R}^3; \mathbb{C}^3)$
induced by `toComplexVec3`. -/
def toComplexVec3Lp :
    Lp Vec3 2 (volume : Measure Vec3) →L[ℝ] Lp CVec3 2 (volume : Measure Vec3) :=
  toComplexVec3.compLpL 2 (volume : Measure Vec3)

/-- Definitional unfolding of `toComplexVec3Lp`. -/
theorem toComplexVec3Lp_def :
    toComplexVec3Lp = toComplexVec3.compLpL 2 (volume : Measure Vec3) := by
  unfold toComplexVec3Lp; rfl

/-- Almost-everywhere pointwise action of `toComplexVec3Lp`. -/
theorem coeFn_toComplexVec3Lp (m : Lp Vec3 2 (volume : Measure Vec3)) :
    (toComplexVec3Lp m : Vec3 → CVec3) =ᵐ[volume] fun x ↦ toComplexVec3 (m x) :=
  toComplexVec3.coeFn_compLpL m

private lemma coeFn_reVec3Lp (f : Lp CVec3 2 (volume : Measure Vec3)) :
    (reVec3.compLpL 2 (volume : Measure Vec3) f : Vec3 → Vec3) =ᵐ[volume]
      fun x ↦ reVec3 (f x) :=
  reVec3.coeFn_compLpL f

private lemma coeFn_conjVec3Lp (f : Lp CVec3 2 (volume : Measure Vec3)) :
    (conjVec3.compLpL 2 (volume : Measure Vec3) f : Vec3 → CVec3) =ᵐ[volume]
      fun x ↦ conjVec3 (f x) :=
  conjVec3.coeFn_compLpL f

/-- `toComplexVec3Lp` preserves the $L^2$ norm. -/
@[simp]
theorem norm_toComplexVec3Lp (m : Lp Vec3 2 (volume : Measure Vec3)) :
    ‖toComplexVec3Lp m‖ = ‖m‖ := by
  have hsq : ‖toComplexVec3Lp m‖ ^ 2 = ‖m‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae
      ((coeFn_toComplexVec3Lp m).mono fun x hx ↦ by dsimp only; rw [hx, norm_toComplexVec3])
  nlinarith [norm_nonneg (toComplexVec3Lp m), norm_nonneg m]

/-- `toComplexVec3Lp` maps the real $L^2$ inner product to the complex $L^2$ inner product. -/
@[simp]
theorem inner_toComplexVec3Lp (m u : Lp Vec3 2 (volume : Measure Vec3)) :
    ⟪toComplexVec3Lp m, toComplexVec3Lp u⟫_ℂ = (⟪m, u⟫_ℝ : ℂ) := by
  rw [L2.inner_def, L2.inner_def, ← Complex.ofRealCLM_apply,
    ← Complex.ofRealCLM.integral_comp_comm (L2.integrable_inner m u)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toComplexVec3Lp m, coeFn_toComplexVec3Lp u] with x hm hu
  rw [hm, hu, Complex.ofRealCLM_apply, inner_toComplexVec3]

/-- `toComplexVec3Lp` is injective. -/
theorem toComplexVec3Lp_injective : Function.Injective toComplexVec3Lp := fun m u hmu ↦ by
  rw [← sub_eq_zero, ← norm_eq_zero, ← norm_toComplexVec3Lp, map_sub, hmu, sub_self, norm_zero]

private def projCLMReal (j : Fin 3) : CVec3 →L[ℝ] ℂ where
  toLinearMap := (EuclideanSpace.proj j : CVec3 →L[ℂ] ℂ).toLinearMap.restrictScalars ℝ
  cont := (EuclideanSpace.proj j : CVec3 →L[ℂ] ℂ).continuous

/-- Coordinate projection commutes with the angular-frequency Bochner–Plancherel equivalence on
$L^2(\mathbb{R}^3; \mathbb{C}^3)$. -/
theorem proj_bochnerPlancherelEquiv (g : Lp CVec3 2 (volume : Measure Vec3)) (j : Fin 3) :
    (EuclideanSpace.proj j : CVec3 →L[ℂ] ℂ).compLpL 2 (volume : Measure Vec3)
        (Lp.bochnerPlancherelEquiv Vec3 CVec3 g) =
      Lp.bochnerPlancherelEquiv Vec3 ℂ
        ((EuclideanSpace.proj j : CVec3 →L[ℂ] ℂ).compLpL 2 (volume : Measure Vec3) g) := by
  let p : CVec3 →L[ℂ] ℂ := EuclideanSpace.proj j
  let P := p.compLpL 2 (volume : Measure Vec3)
  let F := Lp.bochnerPlancherelEquiv Vec3 CVec3
  let F₁ := Lp.bochnerPlancherelEquiv Vec3 ℂ
  refine congrFun ((SchwartzMap.denseRange_toLpCLM (F := CVec3) (p := 2)
    ENNReal.ofNat_ne_top).equalizer (P.continuous.comp F.continuous)
    (F₁.continuous.comp P.continuous) (funext fun φ ↦ ?_)) g
  dsimp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
  let φj : 𝓢(Vec3, ℂ) := φ.postcompCLM p
  have hPφ : P (φ.toLp 2 volume) = φj.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [p.coeFn_compLpL (φ.toLp 2 volume), φ.coeFn_toLp 2 volume,
      φj.coeFn_toLp 2 volume] with x h1 h2 h3
    rw [h1, h2, h3]; rfl
  rw [hPφ]; apply Lp.ext
  have hφtoLp : φ.toLp 2 volume = (φ.memLp 2 volume).toLp φ := rfl
  have hφjtoLp : φj.toLp 2 volume = (φj.memLp 2 volume).toLp φj := rfl
  filter_upwards [p.coeFn_compLpL (F (φ.toLp 2 volume)),
    φ.integrable.coeFn_bochnerPlancherelEquiv_toLp (φ.memLp 2 volume),
    φj.integrable.coeFn_bochnerPlancherelEquiv_toLp (φj.memLp 2 volume)] with ξ h1 h2 h3
  rw [h1, hφtoLp, h2, hφjtoLp, h3, bochnerFourier_def, bochnerFourier_def]
  have hint : Integrable (fun x : Vec3 ↦
      Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • φ x) volume := by
    refine φ.integrable.norm.mono' ?_ (ae_of_all volume fun x ↦ ?_)
    · exact (by fun_prop : Continuous fun x : Vec3 ↦
        Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I)).aestronglyMeasurable.smul
        φ.continuous.aestronglyMeasurable
    · rw [norm_smul, show -(⟪x, ξ⟫_ℝ : ℂ) * Complex.I =
        ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I from by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
  change projCLMReal j (((2 * Real.pi) ^ (-(Module.finrank ℝ Vec3 : ℝ) / 2) : ℝ) •
      ∫ x : Vec3, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • φ x) =
    ((2 * Real.pi) ^ (-(Module.finrank ℝ Vec3 : ℝ) / 2) : ℝ) •
      ∫ x : Vec3, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) • φj x
  rw [map_smul, ← (projCLMReal j).integral_comp_comm hint]
  congr 1

/-- Almost-everywhere coordinate evaluation of the vector-valued Bochner–Plancherel transform. -/
theorem bochnerPlancherelEquiv_coord_ae (g : Lp CVec3 2 (volume : Measure Vec3)) (j : Fin 3) :
    (fun ξ : Vec3 ↦ (Lp.bochnerPlancherelEquiv Vec3 CVec3 g) ξ j) =ᵐ[volume]
      Lp.bochnerPlancherelEquiv Vec3 ℂ
        ((EuclideanSpace.proj j : CVec3 →L[ℂ] ℂ).compLpL 2 (volume : Measure Vec3) g) := by
  filter_upwards [(EuclideanSpace.proj j : CVec3 →L[ℂ] ℂ).coeFn_compLpL
      (Lp.bochnerPlancherelEquiv Vec3 CVec3 g)] with ξ hξ
  exact hξ.symm.trans (congrFun (congrArg
    (fun q : Lp ℂ 2 (volume : Measure Vec3) ↦ (q : Vec3 → ℂ))
    (proj_bochnerPlancherelEquiv g j)) ξ)

private lemma toComplexVec3Lp_reVec3Lp_of_conjVec3Lp_eq
    {f : Lp CVec3 2 (volume : Measure Vec3)}
    (hf : conjVec3.compLpL 2 (volume : Measure Vec3) f = f) :
    toComplexVec3Lp (reVec3.compLpL 2 (volume : Measure Vec3) f) = f := by
  apply Lp.ext
  have hconj : (fun x : Vec3 ↦ conjVec3 (f x)) =ᵐ[volume] f :=
    (coeFn_conjVec3Lp f).symm.trans (by rw [hf])
  filter_upwards [coeFn_toComplexVec3Lp (reVec3.compLpL 2 (volume : Measure Vec3) f),
    coeFn_reVec3Lp f, hconj] with x h1 h2 h3
  rw [h1, h2]; exact toComplexVec3_reVec3_of_conjVec3_eq h3

private lemma measurable_demagSymbol : Measurable demagSymbol := by
  have hfun : demagSymbol = fun ξ : Vec3 ↦
      -((((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) •
        InnerProductSpace.rankOne ℂ (toComplexVec3 ξ) (toComplexVec3 ξ)) := by
    ext ξ v i
    rw [neg_apply, smul_apply, InnerProductSpace.rankOne_apply, demagSymbol_apply]
    simp [mul_assoc]
  rw [hfun]
  have hinv : Measurable (fun ξ : Vec3 ↦ (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.continuous.measurable.comp
      (measurable_inv.comp (by fun_prop : Continuous fun ξ : Vec3 ↦ ‖ξ‖ ^ 2).measurable)
  have hrank : Continuous (fun ξ : Vec3 ↦
      InnerProductSpace.rankOne ℂ (toComplexVec3 ξ) (toComplexVec3 ξ)) :=
    (ContinuousLinearMap.smulRightL ℂ CVec3 CVec3).continuous₂.comp
      (((innerSL ℂ).continuous.comp toComplexVec3.continuous).prodMk toComplexVec3.continuous)
  exact (hinv.smul hrank.measurable).neg

private lemma memLp_demagSymbol_apply (f : Lp CVec3 2 (volume : Measure Vec3)) :
    MemLp (fun ξ : Vec3 ↦ demagSymbol ξ (f ξ)) 2 (volume : Measure Vec3) := by
  have hae : AEStronglyMeasurable (fun ξ : Vec3 ↦ demagSymbol ξ (f ξ)) volume :=
    (ContinuousLinearMap.id ℂ (CVec3 →L[ℂ] CVec3)).continuous₂.comp_aestronglyMeasurable₂
      measurable_demagSymbol.stronglyMeasurable.aestronglyMeasurable (Lp.aestronglyMeasurable f)
  refine (Lp.memLp f).mono hae (ae_of_all volume fun ξ ↦ ?_)
  calc ‖demagSymbol ξ (f ξ)‖ ≤ ‖demagSymbol ξ‖ * ‖f ξ‖ := (demagSymbol ξ).le_opNorm (f ξ)
    _ ≤ 1 * ‖f ξ‖ := by gcongr; exact norm_demagSymbol_le_one ξ
    _ = ‖f ξ‖ := one_mul _

/-- Linear map of pointwise multiplication by `demagSymbol` on $L^2(\mathbb{R}^3; \mathbb{C}^3)$.
-/
def demagSymbolMulLM :
    Lp CVec3 2 (volume : Measure Vec3) →ₗ[ℂ] Lp CVec3 2 (volume : Measure Vec3) where
  toFun f := (memLp_demagSymbol_apply f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_demagSymbol_apply (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_demagSymbol_apply f).toLp _) ((memLp_demagSymbol_apply g).toLp _),
      (memLp_demagSymbol_apply f).coeFn_toLp, (memLp_demagSymbol_apply g).coeFn_toLp,
      Lp.coeFn_add f g] with ξ h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, map_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_demagSymbol_apply (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_demagSymbol_apply f).toLp _),
      (memLp_demagSymbol_apply f).coeFn_toLp, Lp.coeFn_smul c f] with ξ h1 h2 h3 h4
    change ((memLp_demagSymbol_apply (c • f)).toLp _) ξ =
      (c • (memLp_demagSymbol_apply f).toLp _) ξ
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, map_smul]

/-- Almost-everywhere pointwise action of `demagSymbolMulLM`. -/
theorem demagSymbolMulLM_apply (f : Lp CVec3 2 (volume : Measure Vec3)) :
    (demagSymbolMulLM f : Vec3 → CVec3) =ᵐ[volume] fun ξ ↦ demagSymbol ξ (f ξ) :=
  (memLp_demagSymbol_apply f).coeFn_toLp

/-- Bounded operator of pointwise multiplication by `demagSymbol` on
$L^2(\mathbb{R}^3; \mathbb{C}^3)$. -/
def demagSymbolMulOp :
    Lp CVec3 2 (volume : Measure Vec3) →L[ℂ] Lp CVec3 2 (volume : Measure Vec3) :=
  demagSymbolMulLM.mkContinuous 1 fun f ↦ by
    have hmem := memLp_demagSymbol_apply f
    change ‖hmem.toLp _‖ ≤ 1 * ‖f‖
    rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
      (eLpNorm_mono_ae hmem.aestronglyMeasurable (ae_of_all volume fun ξ ↦ ?_))
    calc ‖demagSymbol ξ (f ξ)‖ ≤ ‖demagSymbol ξ‖ * ‖f ξ‖ := (demagSymbol ξ).le_opNorm (f ξ)
      _ ≤ 1 * ‖f ξ‖ := by gcongr; exact norm_demagSymbol_le_one ξ
      _ = ‖f ξ‖ := one_mul _

/-- Pointwise action of `demagSymbolMulOp` via `demagSymbolMulLM`. -/
theorem demagSymbolMulOp_apply (f : Lp CVec3 2 (volume : Measure Vec3)) :
    demagSymbolMulOp f = demagSymbolMulLM f := by unfold demagSymbolMulOp; rfl

/-- Almost-everywhere pointwise action of `demagSymbolMulOp`. -/
theorem coeFn_demagSymbolMulOp_ae (f : Lp CVec3 2 (volume : Measure Vec3)) :
    (demagSymbolMulOp f : Vec3 → CVec3) =ᵐ[volume] fun ξ ↦ demagSymbol ξ (f ξ) :=
  (memLp_demagSymbol_apply f).coeFn_toLp

private lemma norm_demagSymbolMulOp_apply_le (f : Lp CVec3 2 (volume : Measure Vec3)) :
    ‖demagSymbolMulOp f‖ ≤ ‖f‖ := by
  simpa using demagSymbolMulOp.le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) f

private lemma inner_demagSymbolMulOp_symm (f g : Lp CVec3 2 (volume : Measure Vec3)) :
    ⟪demagSymbolMulOp f, g⟫_ℂ = ⟪f, demagSymbolMulOp g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_demagSymbolMulOp_ae f, coeFn_demagSymbolMulOp_ae g] with ξ hf hg
  rw [hf, hg, inner_demagSymbol_symm]

private lemma demagSymbolMulOp_demagSymbolMulOp (f : Lp CVec3 2 (volume : Measure Vec3)) :
    demagSymbolMulOp (demagSymbolMulOp f) = -demagSymbolMulOp f := by
  apply Lp.ext
  filter_upwards [coeFn_demagSymbolMulOp_ae (demagSymbolMulOp f),
    coeFn_demagSymbolMulOp_ae f, Lp.coeFn_neg (demagSymbolMulOp f)] with ξ h1 h2 h3
  rw [h1, h3, Pi.neg_apply, h2, demagSymbol_demagSymbol]

private lemma conjVec3Lp_demagSymbolMulOp (f : Lp CVec3 2 (volume : Measure Vec3)) :
    conjVec3.compLpL 2 (volume : Measure Vec3) (demagSymbolMulOp f) =
      demagSymbolMulOp (conjVec3.compLpL 2 (volume : Measure Vec3) f) := by
  apply Lp.ext
  filter_upwards [coeFn_conjVec3Lp (demagSymbolMulOp f), coeFn_demagSymbolMulOp_ae f,
    coeFn_demagSymbolMulOp_ae (conjVec3.compLpL 2 (volume : Measure Vec3) f),
    coeFn_conjVec3Lp f] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4, demagSymbol_conjVec3]

/-- Complexified demagnetizing operator on $L^2(\mathbb{R}^3; \mathbb{C}^3)$. -/
def demagComplexOp :
    Lp CVec3 2 (volume : Measure Vec3) →L[ℂ] Lp CVec3 2 (volume : Measure Vec3) :=
  (Lp.bochnerPlancherelEquiv Vec3 CVec3).symm.toLinearIsometry.toContinuousLinearMap ∘L
    demagSymbolMulOp ∘L
    (Lp.bochnerPlancherelEquiv Vec3 CVec3).toLinearIsometry.toContinuousLinearMap

/-- Definitional unfolding of `demagComplexOp`. -/
theorem demagComplexOp_def :
    demagComplexOp =
      (Lp.bochnerPlancherelEquiv Vec3 CVec3).symm.toLinearIsometry.toContinuousLinearMap ∘L
        demagSymbolMulOp ∘L
        (Lp.bochnerPlancherelEquiv Vec3 CVec3).toLinearIsometry.toContinuousLinearMap := by
  unfold demagComplexOp; rfl

/-- Frequency-space diagonalization of `demagComplexOp`. -/
theorem bochnerPlancherelEquiv_demagComplexOp (f : Lp CVec3 2 (volume : Measure Vec3)) :
    Lp.bochnerPlancherelEquiv Vec3 CVec3 (demagComplexOp f) =
      demagSymbolMulOp (Lp.bochnerPlancherelEquiv Vec3 CVec3 f) :=
  (Lp.bochnerPlancherelEquiv Vec3 CVec3).apply_symm_apply _

private lemma norm_demagComplexOp_apply_le (f : Lp CVec3 2 (volume : Measure Vec3)) :
    ‖demagComplexOp f‖ ≤ ‖f‖ := by
  change ‖(Lp.bochnerPlancherelEquiv Vec3 CVec3).symm
    (demagSymbolMulOp (Lp.bochnerPlancherelEquiv Vec3 CVec3 f))‖ ≤ ‖f‖
  rw [(Lp.bochnerPlancherelEquiv Vec3 CVec3).symm.norm_map]
  exact (norm_demagSymbolMulOp_apply_le _).trans (Lp.norm_bochnerPlancherelEquiv f).le

private lemma inner_demagComplexOp_symm (f g : Lp CVec3 2 (volume : Measure Vec3)) :
    ⟪demagComplexOp f, g⟫_ℂ = ⟪f, demagComplexOp g⟫_ℂ := by
  rw [← (Lp.bochnerPlancherelEquiv Vec3 CVec3).inner_map_map (demagComplexOp f) g,
    ← (Lp.bochnerPlancherelEquiv Vec3 CVec3).inner_map_map f (demagComplexOp g),
    bochnerPlancherelEquiv_demagComplexOp, bochnerPlancherelEquiv_demagComplexOp,
    inner_demagSymbolMulOp_symm]

private lemma demagComplexOp_demagComplexOp (f : Lp CVec3 2 (volume : Measure Vec3)) :
    demagComplexOp (demagComplexOp f) = -demagComplexOp f := by
  apply (Lp.bochnerPlancherelEquiv Vec3 CVec3).injective
  rw [map_neg, bochnerPlancherelEquiv_demagComplexOp, bochnerPlancherelEquiv_demagComplexOp,
    demagSymbolMulOp_demagSymbolMulOp]

private lemma bochnerFourier_conjVec3_schwartz (φ : 𝓢(Vec3, CVec3)) (ξ : Vec3) :
    bochnerFourier (fun x : Vec3 ↦ conjVec3 (φ x)) ξ =
      conjVec3 (bochnerFourier (φ : Vec3 → CVec3) (-ξ)) := by
  rw [bochnerFourier_def, bochnerFourier_def, map_smul]; congr 1
  have hint : Integrable (fun x : Vec3 ↦
      Complex.exp (-(⟪x, -ξ⟫_ℝ : ℂ) * Complex.I) • φ x) volume := by
    refine φ.integrable.norm.mono' ?_ (ae_of_all volume fun x ↦ ?_)
    · exact (by fun_prop : Continuous fun x : Vec3 ↦
        Complex.exp (-(⟪x, -ξ⟫_ℝ : ℂ) * Complex.I)).aestronglyMeasurable.smul
        φ.continuous.aestronglyMeasurable
    · rw [norm_smul, show -(⟪x, -ξ⟫_ℝ : ℂ) * Complex.I =
        ((-⟪x, -ξ⟫_ℝ : ℝ) : ℂ) * Complex.I from by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← conjVec3.integral_comp_comm hint]
  refine integral_congr_ae (ae_of_all volume fun x ↦ ?_)
  dsimp only; rw [conjVec3_smul_complex, Complex.star_def, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, inner_neg_right]
  push_cast; ring

private lemma bochnerPlancherelEquiv_conjVec3Lp (f : Lp CVec3 2 (volume : Measure Vec3)) :
    Lp.bochnerPlancherelEquiv Vec3 CVec3 (conjVec3.compLpL 2 (volume : Measure Vec3) f) =
      Lp.dilateLinearIsometryEquiv Vec3 CVec3 (-1) (by norm_num)
        (conjVec3.compLpL 2 (volume : Measure Vec3) (Lp.bochnerPlancherelEquiv Vec3 CVec3 f)) := by
  let C := conjVec3.compLpL 2 (volume : Measure Vec3)
  let F := Lp.bochnerPlancherelEquiv Vec3 CVec3
  let R := Lp.dilateLinearIsometryEquiv Vec3 CVec3 (-1) (by norm_num)
  refine congrFun ((SchwartzMap.denseRange_toLpCLM (F := CVec3) (p := 2)
    ENNReal.ofNat_ne_top).equalizer (F.continuous.comp C.continuous)
    (R.continuous.comp (C.continuous.comp F.continuous)) (funext fun φ ↦ ?_)) f
  dsimp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
  let ψ : 𝓢(Vec3, CVec3) := φ.postcompCLM conjVec3
  have hconj_eq : C (φ.toLp 2 volume) = ψ.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [coeFn_conjVec3Lp (φ.toLp 2 volume), φ.coeFn_toLp 2 volume,
      ψ.coeFn_toLp 2 volume] with x h1 h2 h3
    rw [h1, h2, h3]; rfl
  rw [hconj_eq]; apply Lp.ext
  have hqmp : QuasiMeasurePreserving (fun ξ : Vec3 ↦ (-1 : ℝ) • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (show (-1 : ℝ) ≠ 0 by norm_num)
  have hψtoLp : ψ.toLp 2 volume = (ψ.memLp 2 volume).toLp ψ := rfl
  have hφtoLp : φ.toLp 2 volume = (φ.memLp 2 volume).toLp φ := rfl
  filter_upwards [ψ.integrable.coeFn_bochnerPlancherelEquiv_toLp (ψ.memLp 2 volume),
    Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) (C (F (φ.toLp 2 volume))),
    hqmp.ae_eq_comp (coeFn_conjVec3Lp (F (φ.toLp 2 volume))),
    hqmp.ae_eq_comp (φ.integrable.coeFn_bochnerPlancherelEquiv_toLp (φ.memLp 2 volume))]
    with ξ hξ1 hξ2 hξ3 hξ4
  dsimp only [Function.comp_apply] at hξ3 hξ4
  rw [hψtoLp, hξ1, hξ2, hξ3, hφtoLp, hξ4]
  simp only [abs_neg, abs_one, Real.one_rpow, one_smul, neg_smul, ψ]
  exact bochnerFourier_conjVec3_schwartz φ ξ

private lemma demagSymbolMulOp_dilate_neg_one (h : Lp CVec3 2 (volume : Measure Vec3)) :
    demagSymbolMulOp (Lp.dilateLinearIsometryEquiv Vec3 CVec3 (-1) (by norm_num) h) =
      Lp.dilateLinearIsometryEquiv Vec3 CVec3 (-1) (by norm_num) (demagSymbolMulOp h) := by
  let R := Lp.dilateLinearIsometryEquiv Vec3 CVec3 (-1) (by norm_num)
  apply Lp.ext
  have hqmp : QuasiMeasurePreserving (fun ξ : Vec3 ↦ (-1 : ℝ) • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (show (-1 : ℝ) ≠ 0 by norm_num)
  filter_upwards [coeFn_demagSymbolMulOp_ae (R h),
    Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) h,
    Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) (demagSymbolMulOp h),
    hqmp.ae_eq_comp (coeFn_demagSymbolMulOp_ae h)] with ξ hξ1 hξ2 hξ3 hξ4
  dsimp only [Function.comp_apply] at hξ4
  rw [hξ1, hξ2, hξ3, hξ4]
  simp only [abs_neg, abs_one, Real.one_rpow, one_smul, neg_smul, demagSymbol_neg]

private lemma conjVec3Lp_demagComplexOp (f : Lp CVec3 2 (volume : Measure Vec3)) :
    conjVec3.compLpL 2 (volume : Measure Vec3) (demagComplexOp f) =
      demagComplexOp (conjVec3.compLpL 2 (volume : Measure Vec3) f) := by
  apply (Lp.bochnerPlancherelEquiv Vec3 CVec3).injective
  rw [bochnerPlancherelEquiv_conjVec3Lp, bochnerPlancherelEquiv_demagComplexOp,
    bochnerPlancherelEquiv_demagComplexOp, conjVec3Lp_demagSymbolMulOp,
    ← demagSymbolMulOp_dilate_neg_one, ← bochnerPlancherelEquiv_conjVec3Lp]

/-- Canonical three-dimensional magnetostatic demagnetizing (stray) field operator
$H_d : L^2(\mathbb{R}^3; \mathbb{R}^3) \to L^2(\mathbb{R}^3; \mathbb{R}^3)$, acting on frequency
space via the rank-one symbol $-\|\xi\|^{-2} \langle \xi, \widehat{m}(\xi) \rangle \xi$. -/
def demagField :
    Lp Vec3 2 (volume : Measure Vec3) →L[ℝ] Lp Vec3 2 (volume : Measure Vec3) :=
  (reVec3.compLpL 2 (volume : Measure Vec3)) ∘L
    (demagComplexOp.restrictScalars ℝ) ∘L toComplexVec3Lp

/-- Definitional unfolding of `demagField`. -/
theorem demagField_def :
    demagField =
      (reVec3.compLpL 2 (volume : Measure Vec3)) ∘L
        (demagComplexOp.restrictScalars ℝ) ∘L toComplexVec3Lp := by
  unfold demagField; rfl

/-- Reality preservation: `toComplexVec3Lp (demagField m) = demagComplexOp (toComplexVec3Lp m)`. -/
theorem toComplexVec3Lp_demagField (m : Lp Vec3 2 (volume : Measure Vec3)) :
    toComplexVec3Lp (demagField m) = demagComplexOp (toComplexVec3Lp m) := by
  rw [demagField_def]
  refine toComplexVec3Lp_reVec3Lp_of_conjVec3Lp_eq ?_
  change conjVec3.compLpL 2 (volume : Measure Vec3) (demagComplexOp (toComplexVec3Lp m)) =
    demagComplexOp (toComplexVec3Lp m)
  rw [conjVec3Lp_demagComplexOp]; congr 1; apply Lp.ext
  filter_upwards [coeFn_conjVec3Lp (toComplexVec3Lp m), coeFn_toComplexVec3Lp m] with x h1 h2
  rw [h1, h2, conjVec3_toComplexVec3]

/-- Fourier-side characterization of `demagField`: the angular-frequency Bochner–Plancherel
transform of `demagField m` agrees almost everywhere with `ξ ↦ demagSymbol ξ (Φ_B(m)(ξ))`. -/
theorem bochnerPlancherelEquiv_demagField_ae (m : Lp Vec3 2 (volume : Measure Vec3)) :
    (⇑(Lp.bochnerPlancherelEquiv Vec3 CVec3 (toComplexVec3Lp (demagField m))) : Vec3 → CVec3)
      =ᵐ[volume] fun ξ ↦
        demagSymbol ξ ((Lp.bochnerPlancherelEquiv Vec3 CVec3 (toComplexVec3Lp m)) ξ) := by
  rw [toComplexVec3Lp_demagField, bochnerPlancherelEquiv_demagComplexOp]
  exact coeFn_demagSymbolMulOp_ae _

end DemagOperator

/-! ### Hilbert-space properties of `demagField` -/

section HilbertSpaceProperties

/-- Non-expansiveness of the demagnetizing field operator: `‖demagField m‖ ≤ ‖m‖`. -/
theorem norm_demagField_le (m : Lp Vec3 2 (volume : Measure Vec3)) :
    ‖demagField m‖ ≤ ‖m‖ := by
  rw [← norm_toComplexVec3Lp (demagField m), ← norm_toComplexVec3Lp m, toComplexVec3Lp_demagField]
  exact norm_demagComplexOp_apply_le (toComplexVec3Lp m)

/-- Self-adjointness of `demagField` in $L^2(\mathbb{R}^3; \mathbb{R}^3)$:
`⟪demagField m, u⟫_ℝ = ⟪m, demagField u⟫_ℝ`. -/
theorem inner_demagField_symm (m u : Lp Vec3 2 (volume : Measure Vec3)) :
    ⟪demagField m, u⟫_ℝ = ⟪m, demagField u⟫_ℝ := by
  apply Complex.ofReal_injective
  rw [← inner_toComplexVec3Lp, ← inner_toComplexVec3Lp,
    toComplexVec3Lp_demagField, toComplexVec3Lp_demagField, inner_demagComplexOp_symm]

/-- Idempotent-negation property: `demagField (demagField m) = -demagField m`. -/
theorem demagField_demagField (m : Lp Vec3 2 (volume : Measure Vec3)) :
    demagField (demagField m) = -demagField m := by
  apply toComplexVec3Lp_injective
  rw [map_neg, toComplexVec3Lp_demagField, toComplexVec3Lp_demagField,
    demagComplexOp_demagComplexOp]

/-- Energy identity `-⟪demagField m, m⟫_ℝ = ‖demagField m‖ ^ 2`. -/
theorem neg_inner_demagField_self (m : Lp Vec3 2 (volume : Measure Vec3)) :
    -⟪demagField m, m⟫_ℝ = ‖demagField m‖ ^ 2 := by
  have h1 : ⟪demagField m, demagField m⟫_ℝ = ⟪m, demagField (demagField m)⟫_ℝ :=
    inner_demagField_symm m (demagField m)
  have hcomm : ⟪m, demagField m⟫_ℝ = ⟪demagField m, m⟫_ℝ := real_inner_comm (demagField m) m
  rw [demagField_demagField, inner_neg_right, hcomm] at h1
  linarith [real_inner_self_eq_norm_sq (demagField m)]

end HilbertSpaceProperties

end PaperLib.Magnetostatics
