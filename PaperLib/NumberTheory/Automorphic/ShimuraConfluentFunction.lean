module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Archimedean Confluent Hypergeometric Whittaker Functions on Hermitian Tube Domains

This module develops Goro Shimura's archimedean theory of confluent hypergeometric Whittaker
functions and holomorphic Fourier modes on Hermitian tube domains of split rank $r \ge 2$ for
the unitary group $\mathrm{U}(r, r)$.

## Main declarations

- `Automorphic.ShimuraConfluentFunction.TubeDomainPoint`,
  `Automorphic.ShimuraConfluentFunction.IsTubeDomainPoint`,
  `Automorphic.ShimuraConfluentFunction.complexTubeMatrix`,
  `Automorphic.ShimuraConfluentFunction.tubeTranslate`,
  `Automorphic.ShimuraConfluentFunction.tubeCongruence`: Hermitian tube domain $H_r$ ($r \ge 2$),
  Cayley shifts, invertibility of $Z$ and $Z + i I_r$, translations, and congruence action.
- `Automorphic.ShimuraConfluentFunction.ConfluentParam`,
  `Automorphic.ShimuraConfluentFunction.IsRegularHermitianGamma`,
  `Automorphic.ShimuraConfluentFunction.hermitianGamma`: spectral parameter pairs $(\alpha, \beta)$,
  non-polar Hermitian gamma locus, and multivariate Hermitian gamma factor
  $\Gamma_r^{\mathrm{Herm}}(\alpha)$.
- `Automorphic.ShimuraConfluentFunction.ConfluentWhittakerEnvelope`,
  `Automorphic.ShimuraConfluentFunction.confluentWhittakerEval`,
  `Automorphic.ShimuraConfluentFunction.whittakerTubeMode`,
  `Automorphic.ShimuraConfluentFunction.finiteHolomorphicFourierSum`,
  `Automorphic.ShimuraConfluentFunction.cuspidalPosDefFourierSum`: Fourier cone stratification,
  archimedean confluent Whittaker evaluation, holomorphic collapse at $\beta = 0$, equivariance,
  contiguous shifts, finite Fourier sums, cusp decay, ground producers, and sharpness results.

## Source correspondence

Goro Shimura, *Confluent hypergeometric functions on tube domains*, Math. Ann. 260 (1982),
269--302, equations (1.7), (3.2)--(3.5), and Sections 3--4.
-/

@[expose] public section

namespace Automorphic.ShimuraConfluentFunction

open Matrix Complex
open scoped ComplexOrder

/-! ### Hermitian Tube Domain Geometry -/

/-- A point $(X, Y)$ in ambient matrix space $\mathrm{M}_r(\mathbb{C}) \times
\mathrm{M}_r(\mathbb{C})$ representing the horizontal coordinate $X$ and vertical coordinate $Y$ of
$Z = X + i Y$. -/
structure TubeDomainPoint (r : ℕ) : Type where
  /-- Horizontal matrix part $X \in \mathrm{M}_r(\mathbb{C})$. -/
  horizPart : Matrix (Fin r) (Fin r) ℂ
  /-- Vertical imaginary matrix part $Y \in \mathrm{M}_r(\mathbb{C})$. -/
  imagPart : Matrix (Fin r) (Fin r) ℂ
/-- Extensionality for `TubeDomainPoint`. -/
@[scoped ext] theorem TubeDomainPoint.ext {r : ℕ} {Z₁ Z₂ : TubeDomainPoint r}
    (hX : Z₁.horizPart = Z₂.horizPart) (hY : Z₁.imagPart = Z₂.imagPart) : Z₁ = Z₂ := by
  cases Z₁
  cases Z₂
  congr
/-- Complexified tube matrix $Z = X + i Y \in \mathrm{M}_r(\mathbb{C})$. -/
def complexTubeMatrix {r : ℕ} (Z : TubeDomainPoint r) : Matrix (Fin r) (Fin r) ℂ :=
  Z.horizPart + Complex.I • Z.imagPart
/-- Opposite complexified matrix $X - i Y \in \mathrm{M}_r(\mathbb{C})$. -/
def conjTubeMatrix {r : ℕ} (Z : TubeDomainPoint r) : Matrix (Fin r) (Fin r) ℂ :=
  Z.horizPart - Complex.I • Z.imagPart
/-- Upper Cayley-shifted tube matrix $Z + i I_r$. -/
def cayleyPlusI {r : ℕ} (Z : TubeDomainPoint r) : Matrix (Fin r) (Fin r) ℂ :=
  complexTubeMatrix Z + Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)
/-- Lower Cayley-shifted tube matrix $Z - i I_r$. -/
def cayleyMinusI {r : ℕ} (Z : TubeDomainPoint r) : Matrix (Fin r) (Fin r) ℂ :=
  complexTubeMatrix Z - Complex.I • (1 : Matrix (Fin r) (Fin r) ℂ)
/-- Membership predicate for the split-rank $r \ge 2$ Hermitian tube domain $H_r = \{Z = X + i Y
\mid X^* = X,\, Y > 0\}$. -/
def IsTubeDomainPoint {r : ℕ} (Z : TubeDomainPoint r) : Prop :=
  2 ≤ r ∧ Z.horizPart.IsHermitian ∧ Z.imagPart.PosDef
/-- Rank lower bound $2 \le r$ for a point of $H_r$. -/
theorem IsTubeDomainPoint.rank_ge_two {r : ℕ} {Z : TubeDomainPoint r}
    (hZ : IsTubeDomainPoint Z) : 2 ≤ r := by exact hZ.1
/-- Horizontal part $X$ of a point in $H_r$ is Hermitian. -/
theorem IsTubeDomainPoint.horizPart_isHermitian {r : ℕ} {Z : TubeDomainPoint r}
    (hZ : IsTubeDomainPoint Z) : Z.horizPart.IsHermitian := by exact hZ.2.1
/-- Imaginary part $Y$ of a point in $H_r$ is positive definite. -/
theorem IsTubeDomainPoint.imagPart_posDef {r : ℕ} {Z : TubeDomainPoint r}
    (hZ : IsTubeDomainPoint Z) : Z.imagPart.PosDef := by exact hZ.2.2
/-- Imaginary part $Y$ of a point in $H_r$ is Hermitian. -/
theorem IsTubeDomainPoint.imagPart_isHermitian {r : ℕ} {Z : TubeDomainPoint r}
    (hZ : IsTubeDomainPoint Z) : Z.imagPart.IsHermitian := by exact hZ.2.2.isHermitian
private theorem posDef_det_eq_ofReal_re {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.PosDef) : A.det = ((A.det.re : ℝ) : ℂ) ∧ A.det.im = 0 ∧ 0 < A.det.re := by
  have hdet : A.det = ∏ i : Fin r, ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) :=
    hA.isHermitian.det_eq_prod_eigenvalues
  have hcast : (∏ i : Fin r, ((hA.isHermitian.eigenvalues i : ℝ) : ℂ)) =
      (((∏ i : Fin r, hA.isHermitian.eigenvalues i : ℝ)) : ℂ) := by rw [Complex.ofReal_prod]
  have hprod_pos : 0 < ∏ i : Fin r, hA.isHermitian.eigenvalues i :=
    Finset.prod_pos fun i _ ↦ hA.eigenvalues_pos i
  have hre : A.det.re = ∏ i : Fin r, hA.isHermitian.eigenvalues i := by
    rw [hdet, hcast, Complex.ofReal_re]
  have him : A.det.im = 0 := by rw [hdet, hcast, Complex.ofReal_im]
  refine ⟨?_, him, hre ▸ hprod_pos⟩
  rw [← hre] at hcast
  exact hdet.trans hcast
/-- Positive definiteness of $Y$ implies strict positivity of $\mathrm{Re}(\det Y)$. -/
theorem IsTubeDomainPoint.det_imagPart_re_pos {r : ℕ} {Z : TubeDomainPoint r}
    (hZ : IsTubeDomainPoint Z) : 0 < (Z.imagPart.det).re := by
  exact (posDef_det_eq_ofReal_re hZ.imagPart_posDef).2.2
/-- The determinant of the imaginary part $Y$ of $Z \in H_r$ has zero imaginary part. -/
theorem IsTubeDomainPoint.det_imagPart_im_eq_zero {r : ℕ} {Z : TubeDomainPoint r}
    (hZ : IsTubeDomainPoint Z) : (Z.imagPart.det).im = 0 := by
  exact (posDef_det_eq_ofReal_re hZ.imagPart_posDef).2.1
/-- The determinant of $Y$ is a unit in $\mathbb{C}$ for every $Z \in H_r$. -/
theorem IsTubeDomainPoint.isUnit_det_imagPart {r : ℕ} {Z : TubeDomainPoint r}
    (hZ : IsTubeDomainPoint Z) : IsUnit Z.imagPart.det := by
  rw [isUnit_iff_ne_zero]
  intro hzero
  have hpos : 0 < (Z.imagPart.det).re := hZ.det_imagPart_re_pos
  rw [hzero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos
/-- The imaginary part matrix $Y$ is invertible in $\mathrm{M}_r(\mathbb{C})$ for $Z \in H_r$. -/
theorem IsTubeDomainPoint.isUnit_imagPart {r : ℕ} {Z : TubeDomainPoint r}
    (hZ : IsTubeDomainPoint Z) : IsUnit Z.imagPart := by exact hZ.imagPart_posDef.isUnit
private theorem isHermitian_quadForm_im_eq_zero {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.IsHermitian) (v : Fin r → ℂ) : (star v ⬝ᵥ (A *ᵥ v)).im = 0 := by
  have hconj : starRingEnd ℂ (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v) := by
    conv_lhs =>
      rw [← RCLike.star_def, star_dotProduct, star_star, star_mulVec,
        ← dotProduct_mulVec, hA.eq]
  exact Complex.conj_eq_iff_im.mp hconj
private theorem isUnit_of_hermitian_add_I_smul_posDef {r : ℕ}
    {X Y : Matrix (Fin r) (Fin r) ℂ} (hX : X.IsHermitian) (hY : Y.PosDef) :
    IsUnit (X + Complex.I • Y) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  by_contra hne
  have hw : u - v ≠ 0 := sub_ne_zero.mpr hne
  have hdot : star (u - v) ⬝ᵥ ((X + Complex.I • Y) *ᵥ (u - v)) = 0 := by
    rw [mulVec_sub, huv, sub_self, dotProduct_zero]
  rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot
  have him : (star (u - v) ⬝ᵥ (X *ᵥ (u - v)) +
      Complex.I * (star (u - v) ⬝ᵥ (Y *ᵥ (u - v)))).im = 0 := by rw [hdot, Complex.zero_im]
  rw [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    isHermitian_quadForm_im_eq_zero hX (u - v), zero_add] at him
  have hpos : 0 < RCLike.re (star (u - v) ⬝ᵥ (Y *ᵥ (u - v))) := hY.re_dotProduct_pos hw
  change 0 < (star (u - v) ⬝ᵥ (Y *ᵥ (u - v))).re at hpos
  exact lt_irrefl 0 (him ▸ hpos)
/-- Every complexified tube matrix $Z = X + i Y$ with $Z \in H_r$ is invertible. -/
theorem IsTubeDomainPoint.isUnit_complexTubeMatrix {r : ℕ} {Z : TubeDomainPoint r}
    (hZ : IsTubeDomainPoint Z) : IsUnit (complexTubeMatrix Z) := by
  exact isUnit_of_hermitian_add_I_smul_posDef hZ.horizPart_isHermitian hZ.imagPart_posDef
/-- Every upper Cayley matrix $Z + i I_r$ with $Z \in H_r$ has unit determinant. -/
theorem IsTubeDomainPoint.isUnit_det_cayleyPlusI {r : ℕ} {Z : TubeDomainPoint r}
    (hZ : IsTubeDomainPoint Z) : IsUnit (cayleyPlusI Z).det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  have heq : cayleyPlusI Z = Z.horizPart + Complex.I • (Z.imagPart + 1) := by
    simp only [cayleyPlusI, complexTubeMatrix, smul_add, add_assoc]
  rw [heq]
  exact isUnit_of_hermitian_add_I_smul_posDef hZ.horizPart_isHermitian
    (hZ.imagPart_posDef.add Matrix.PosDef.one)
/-- Conjugate transpose of $Z = X + i Y$ for $Z \in H_r$ equals $X - i Y$. -/
theorem IsTubeDomainPoint.conjTranspose_complexTubeMatrix {r : ℕ} {Z : TubeDomainPoint r}
    (hZ : IsTubeDomainPoint Z) : (complexTubeMatrix Z)ᴴ = conjTubeMatrix Z := by
  simp only [complexTubeMatrix, conjTubeMatrix, conjTranspose_add, conjTranspose_smul,
    RCLike.star_def, Complex.conj_I, neg_smul, hZ.horizPart_isHermitian.eq,
    hZ.imagPart_isHermitian.eq, sub_eq_add_neg]
/-- Cayley difference identity $(Z + i I_r) - (Z - i I_r) = 2 i I_r$. -/
theorem cayleyPlusI_sub_cayleyMinusI {r : ℕ} (Z : TubeDomainPoint r) :
    cayleyPlusI Z - cayleyMinusI Z = ((2 : ℂ) * Complex.I) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
  simp only [cayleyPlusI, cayleyMinusI, add_sub_sub_cancel, ← add_smul]
  ring_nf
/-- Horizontal translation $Z \mapsto Z + S$ on `TubeDomainPoint`. -/
def tubeTranslate {r : ℕ} (S : Matrix (Fin r) (Fin r) ℂ)
    (Z : TubeDomainPoint r) : TubeDomainPoint r :=
  { horizPart := Z.horizPart + S, imagPart := Z.imagPart }
/-- Horizontal part of a translated tube point. -/
@[scoped simp] theorem horizPart_tubeTranslate {r : ℕ} (S : Matrix (Fin r) (Fin r) ℂ)
    (Z : TubeDomainPoint r) : (tubeTranslate S Z).horizPart = Z.horizPart + S := by rfl
/-- Imaginary part of a translated tube point. -/
@[scoped simp] theorem imagPart_tubeTranslate {r : ℕ} (S : Matrix (Fin r) (Fin r) ℂ)
    (Z : TubeDomainPoint r) : (tubeTranslate S Z).imagPart = Z.imagPart := by rfl
/-- Zero translation acts as the identity on `TubeDomainPoint`. -/
@[scoped simp] theorem tubeTranslate_zero {r : ℕ} (Z : TubeDomainPoint r) :
    tubeTranslate 0 Z = Z := by
  apply TubeDomainPoint.ext
  · simp only [horizPart_tubeTranslate, add_zero]
  · rfl
/-- Complexified matrix of a translated point shifts by $S$. -/
@[scoped simp] theorem complexTubeMatrix_tubeTranslate {r : ℕ} (S : Matrix (Fin r) (Fin r) ℂ)
    (Z : TubeDomainPoint r) : complexTubeMatrix (tubeTranslate S Z) = complexTubeMatrix Z + S := by
  simp only [complexTubeMatrix, horizPart_tubeTranslate, imagPart_tubeTranslate]
  abel
/-- Hermitian translations preserve the tube domain $H_r$. -/
theorem isTubeDomainPoint_tubeTranslate {r : ℕ} {Z : TubeDomainPoint r}
    {S : Matrix (Fin r) (Fin r) ℂ} (hZ : IsTubeDomainPoint Z) (hS : S.IsHermitian) :
    IsTubeDomainPoint (tubeTranslate S Z) := by
  exact ⟨hZ.rank_ge_two, hZ.horizPart_isHermitian.add hS, hZ.imagPart_posDef⟩
/-- Congruence action $Z \mapsto g^* Z g$ of $\mathrm{M}_r(\mathbb{C})$ on `TubeDomainPoint`. -/
def tubeCongruence {r : ℕ} (g : Matrix (Fin r) (Fin r) ℂ)
    (Z : TubeDomainPoint r) : TubeDomainPoint r :=
  { horizPart := gᴴ * Z.horizPart * g, imagPart := gᴴ * Z.imagPart * g }
/-- Horizontal part under congruence $g^* X g$. -/
@[scoped simp] theorem horizPart_tubeCongruence {r : ℕ} (g : Matrix (Fin r) (Fin r) ℂ)
    (Z : TubeDomainPoint r) : (tubeCongruence g Z).horizPart = gᴴ * Z.horizPart * g := by rfl
/-- Imaginary part under congruence $g^* Y g$. -/
@[scoped simp] theorem imagPart_tubeCongruence {r : ℕ} (g : Matrix (Fin r) (Fin r) ℂ)
    (Z : TubeDomainPoint r) : (tubeCongruence g Z).imagPart = gᴴ * Z.imagPart * g := by rfl
/-- Identity matrix acts trivially by congruence on `TubeDomainPoint`. -/
@[scoped simp] theorem tubeCongruence_one {r : ℕ} (Z : TubeDomainPoint r) :
    tubeCongruence 1 Z = Z := by
  apply TubeDomainPoint.ext
  · simp only [horizPart_tubeCongruence, conjTranspose_one, one_mul, mul_one]
  · simp only [imagPart_tubeCongruence, conjTranspose_one, one_mul, mul_one]
/-- Complexified matrix transforms by $g^* Z g$ under `tubeCongruence`. -/
@[scoped simp] theorem complexTubeMatrix_tubeCongruence {r : ℕ} (g : Matrix (Fin r) (Fin r) ℂ)
    (Z : TubeDomainPoint r) :
    complexTubeMatrix (tubeCongruence g Z) = gᴴ * complexTubeMatrix Z * g := by
  simp only [complexTubeMatrix, horizPart_tubeCongruence, imagPart_tubeCongruence, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc]
/-- Composition law $(g_1 g_2) \cdot Z = g_2 \cdot (g_1 \cdot Z)$ for `tubeCongruence`. -/
theorem tubeCongruence_mul {r : ℕ} (g₁ g₂ : Matrix (Fin r) (Fin r) ℂ) (Z : TubeDomainPoint r) :
    tubeCongruence (g₁ * g₂) Z = tubeCongruence g₂ (tubeCongruence g₁ Z) := by
  apply TubeDomainPoint.ext
  · simp only [horizPart_tubeCongruence, conjTranspose_mul, Matrix.mul_assoc]
  · simp only [imagPart_tubeCongruence, conjTranspose_mul, Matrix.mul_assoc]
/-- Invertible congruence $Z \mapsto g^* Z g$ (`IsUnit g.det`) preserves $H_r$. -/
theorem isTubeDomainPoint_tubeCongruence {r : ℕ} {Z : TubeDomainPoint r}
    {g : Matrix (Fin r) (Fin r) ℂ} (hZ : IsTubeDomainPoint Z) (hg : IsUnit g.det) :
    IsTubeDomainPoint (tubeCongruence g Z) := by
  have hgU : IsUnit g := (Matrix.isUnit_iff_isUnit_det g).mpr hg
  refine ⟨hZ.rank_ge_two, ?_, ?_⟩
  · rw [horizPart_tubeCongruence, Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hZ.horizPart_isHermitian.eq, Matrix.mul_assoc]
  · rw [imagPart_tubeCongruence, ← star_eq_conjTranspose]
    exact (hgU.posDef_star_left_conjugate_iff).mpr hZ.imagPart_posDef
/-- Vertical dilation $X + i Y \mapsto X + i (t Y)$ along a real ray parameter $t$. -/
def tubeScale {r : ℕ} (t : ℝ) (Z : TubeDomainPoint r) : TubeDomainPoint r :=
  { horizPart := Z.horizPart, imagPart := (t : ℂ) • Z.imagPart }
/-- Horizontal part is unchanged by `tubeScale`. -/
@[scoped simp] theorem horizPart_tubeScale {r : ℕ} (t : ℝ) (Z : TubeDomainPoint r) :
    (tubeScale t Z).horizPart = Z.horizPart := by rfl
/-- Imaginary part scales by $t$ under `tubeScale`. -/
@[scoped simp] theorem imagPart_tubeScale {r : ℕ} (t : ℝ) (Z : TubeDomainPoint r) :
    (tubeScale t Z).imagPart = (t : ℂ) • Z.imagPart := by rfl
/-- Unit ray scale $t = 1$ acts as the identity on `TubeDomainPoint`. -/
@[scoped simp] theorem tubeScale_one {r : ℕ} (Z : TubeDomainPoint r) : tubeScale 1 Z = Z := by
  apply TubeDomainPoint.ext
  · rfl
  · simp only [imagPart_tubeScale, Complex.ofReal_one, one_smul]
/-- Strictly positive vertical scaling $t > 0$ preserves $H_r$. -/
theorem isTubeDomainPoint_tubeScale {r : ℕ} {Z : TubeDomainPoint r} {t : ℝ}
    (hZ : IsTubeDomainPoint Z) (ht : 0 < t) : IsTubeDomainPoint (tubeScale t Z) := by
  refine ⟨hZ.rank_ge_two, hZ.horizPart_isHermitian, ?_⟩
  have hsmul : ((t : ℂ) • Z.imagPart) = t • Z.imagPart := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [imagPart_tubeScale, hsmul]
  exact hZ.imagPart_posDef.smul ht

/-! ### Multivariate Hermitian Gamma Factor and Spectral Parameters -/

/-- Spectral parameter pair $(\alpha, \beta) \in \mathbb{C}^2$ governing Shimura's confluent
hypergeometric equations on $H_r$. -/
structure ConfluentParam : Type where
  /-- Holomorphic-type spectral exponent $\alpha \in \mathbb{C}$. -/
  alpha : ℂ
  /-- Anti-holomorphic confluent deformation exponent $\beta \in \mathbb{C}$. -/
  beta : ℂ
/-- Extensionality for `ConfluentParam`. -/
@[scoped ext] theorem ConfluentParam.ext {p₁ p₂ : ConfluentParam}
    (hα : p₁.alpha = p₂.alpha) (hβ : p₁.beta = p₂.beta) : p₁ = p₂ := by
  cases p₁
  cases p₂
  congr
/-- Contiguous upward shift $(\alpha, \beta) \mapsto (\alpha + 1, \beta)$. -/
def shiftAlpha (p : ConfluentParam) : ConfluentParam := { alpha := p.alpha + 1, beta := p.beta }
/-- First coordinate of `shiftAlpha`. -/
@[scoped simp] theorem alpha_shiftAlpha (p : ConfluentParam) :
    (shiftAlpha p).alpha = p.alpha + 1 := by rfl
/-- Second coordinate of `shiftAlpha`. -/
@[scoped simp] theorem beta_shiftAlpha (p : ConfluentParam) : (shiftAlpha p).beta = p.beta := by rfl
/-- Contiguous upward shift $(\alpha, \beta) \mapsto (\alpha, \beta + 1)$. -/
def shiftBeta (p : ConfluentParam) : ConfluentParam := { alpha := p.alpha, beta := p.beta + 1 }
/-- First coordinate of `shiftBeta`. -/
@[scoped simp] theorem alpha_shiftBeta (p : ConfluentParam) : (shiftBeta p).alpha = p.alpha := by
  rfl
/-- Second coordinate of `shiftBeta`. -/
@[scoped simp] theorem beta_shiftBeta (p : ConfluentParam) :
    (shiftBeta p).beta = p.beta + 1 := by rfl
/-- Predicate selecting the holomorphic specialization $\beta = 0$. -/
def IsHolomorphicParam (p : ConfluentParam) : Prop := p.beta = 0
/-- Non-polar regularity condition on $\alpha \in \mathbb{C}$ for the rank-$r$ Hermitian gamma
product $\prod_{j=0}^{r-1} \Gamma(\alpha - j)$. -/
def IsRegularHermitianGamma (r : ℕ) (α : ℂ) : Prop :=
  ∀ j : Fin r, ∀ m : ℕ, α - ((j : ℕ) : ℂ) ≠ -(m : ℂ)
/-- Every individual shifted factor $\Gamma(\alpha - j)$ is non-zero on the regular locus. -/
theorem IsRegularHermitianGamma.gamma_shift_ne_zero {r : ℕ} {α : ℂ}
    (hreg : IsRegularHermitianGamma r α) (j : Fin r) : Complex.Gamma (α - ((j : ℕ) : ℂ)) ≠ 0 := by
  exact Complex.Gamma_ne_zero (fun m ↦ hreg j m)
/-- Every linear shift $\alpha - j$ ($j \in \mathrm{Fin}\, r$) is non-zero on the regular locus. -/
theorem IsRegularHermitianGamma.shift_ne_zero {r : ℕ} {α : ℂ}
    (hreg : IsRegularHermitianGamma r α) (j : Fin r) : α - ((j : ℕ) : ℂ) ≠ 0 := by
  simpa only [Nat.cast_zero, neg_zero] using hreg j 0
/-- On the regular locus `IsRegularHermitianGamma r α`, the shifted gamma product is non-zero. -/
theorem IsRegularHermitianGamma.prod_gamma_ne_zero {r : ℕ} {α : ℂ}
    (hreg : IsRegularHermitianGamma r α) :
    (∏ j : Fin r, Complex.Gamma (α - ((j : ℕ) : ℂ))) ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hreg.gamma_shift_ne_zero j
/-- Half-plane sufficiency: if $\mathrm{Re}(\alpha) > r - 1$, then $\alpha$ lies in the regular
Hermitian gamma locus of rank $r$. -/
theorem isRegularHermitianGamma_of_re_gt {r : ℕ} {α : ℂ} (hα : (r : ℝ) - 1 < α.re) :
    IsRegularHermitianGamma r α := by
  intro j m heq
  have hre : (α - ((j : ℕ) : ℂ)).re = (-(m : ℂ)).re := congrArg Complex.re heq
  simp only [Complex.sub_re, Complex.natCast_re, Complex.neg_re] at hre
  have hjcast : ((j : ℕ) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast j.isLt
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith
/-- Critical weight $\alpha = r$ always lies in `IsRegularHermitianGamma r (r : ℂ)`. -/
theorem isRegularHermitianGamma_natCast_self (r : ℕ) : IsRegularHermitianGamma r (r : ℂ) := by
  apply isRegularHermitianGamma_of_re_gt
  simp only [Complex.natCast_re]
  linarith
/-- Upward unit shift $\alpha \mapsto \alpha + 1$ preserves `IsRegularHermitianGamma`. -/
theorem IsRegularHermitianGamma.add_one {r : ℕ} {α : ℂ}
    (hreg : IsRegularHermitianGamma r α) : IsRegularHermitianGamma r (α + 1) := by
  intro j m heq
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
  · have hstep : α - ((j : ℕ) : ℂ) = -(((m + 1 : ℕ) : ℂ)) := by
      rw [show α - ((j : ℕ) : ℂ) = (α + 1 - ((j : ℕ) : ℂ)) - 1 by ring, heq]
      push_cast
      ring
    exact hreg j (m + 1) hstep
  · have hklt : (j : ℕ) - 1 < r := by
      have hjlt : (j : ℕ) < r := j.isLt
      omega
    let jprev : Fin r := ⟨(j : ℕ) - 1, hklt⟩
    have hjcast : ((j : ℕ) : ℂ) = ((jprev : ℕ) : ℂ) + 1 := by
      exact_mod_cast (show (j : ℕ) = (j : ℕ) - 1 + 1 by omega)
    rw [hjcast] at heq
    exact hreg jprev m (by rw [show α - ((jprev : ℕ) : ℂ) =
      α + 1 - (((jprev : ℕ) : ℂ) + 1) by ring, heq])
/-- Shimura's multivariate Hermitian gamma factor $\Gamma_r^{\mathrm{Herm}}(\alpha) =
(2\pi)^{\binom{r}{2}} \prod_{j=0}^{r-1} \Gamma(\alpha - j)$. -/
noncomputable def hermitianGamma (r : ℕ) (α : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ)) ^ (Nat.choose r 2) * ∏ j : Fin r, Complex.Gamma (α - ((j : ℕ) : ℂ))
/-- Rank-$0$ base normalization $\Gamma_0^{\mathrm{Herm}}(\alpha) = 1$. -/
@[scoped simp] theorem hermitianGamma_zero_rank (α : ℂ) : hermitianGamma 0 α = 1 := by
  simp only [hermitianGamma, Nat.choose_zero_succ, pow_zero, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one]
/-- Rank-$1$ specialization $\Gamma_1^{\mathrm{Herm}}(\alpha) = \Gamma(\alpha)$. -/
@[scoped simp] theorem hermitianGamma_one_rank (α : ℂ) : hermitianGamma 1 α = Complex.Gamma α := by
  have hc1 : Nat.choose 1 2 = 0 := by rfl
  simp only [hermitianGamma, hc1, pow_zero, one_mul, Fin.prod_univ_one, Fin.val_zero, Nat.cast_zero,
    sub_zero]
/-- Rank-induction step $\Gamma_{r+1}^{\mathrm{Herm}}(\alpha) = (2\pi)^r \Gamma(\alpha - r)
\Gamma_r^{\mathrm{Herm}}(\alpha)$ exhibiting the integer Hermitian shift $j = r$. -/
theorem hermitianGamma_succ_rank (r : ℕ) (α : ℂ) : hermitianGamma (r + 1) α =
      (2 * (Real.pi : ℂ)) ^ r * Complex.Gamma (α - (r : ℂ)) * hermitianGamma r α := by
  have hchoose : Nat.choose (r + 1) 2 = r + Nat.choose r 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  simp only [hermitianGamma, hchoose, pow_add, Fin.prod_univ_castSucc, Fin.val_castSucc,
    Fin.val_last]
  ring
/-- Exact $(2\pi)^{r(r-1)/2}$ exponent identity $2 \binom{r}{2} = r(r - 1)$ for all $r$. -/
theorem hermitianGamma_two_mul_exponent (r : ℕ) : 2 * Nat.choose r 2 = r * (r - 1) := by
  rcases r with _ | k
  · rfl
  · simp only [Nat.add_sub_cancel]
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right, mul_add, ih]
      ring
/-- For every split rank $r \ge 2$, the integer Hermitian shift $j = 1 \in \mathrm{Fin}\, r$
creates a pole at $\alpha = 1$, refuting rank-$r$ regularity while rank-$1$ regularity holds. -/
theorem not_isRegularHermitianGamma_one_of_two_le {r : ℕ} (hr : 2 ≤ r) :
    ¬ IsRegularHermitianGamma r 1 ∧ IsRegularHermitianGamma 1 1 := by
  let j₁ : Fin r := ⟨1, hr⟩
  refine ⟨fun hreg ↦ ?_, by simpa only [Nat.cast_one] using isRegularHermitianGamma_natCast_self 1⟩
  have hne : (1 : ℂ) - ((j₁ : ℕ) : ℂ) ≠ -((0 : ℕ) : ℂ) := hreg j₁ 0
  change (1 : ℂ) - ((1 : ℕ) : ℂ) ≠ -((0 : ℕ) : ℂ) at hne
  norm_num at hne
/-- Non-vanishing $\Gamma_r^{\mathrm{Herm}}(\alpha) \neq 0$ on the regular locus. -/
theorem hermitianGamma_ne_zero {r : ℕ} {α : ℂ}
    (hreg : IsRegularHermitianGamma r α) : hermitianGamma r α ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero ?_)) hreg.prod_gamma_ne_zero
  exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
/-- Functional recurrence $\Gamma_r^{\mathrm{Herm}}(\alpha + 1) = \bigl(\prod_{j=0}^{r-1} (\alpha -
j)\bigr) \Gamma_r^{\mathrm{Herm}}(\alpha)$ under `IsRegularHermitianGamma r α`. -/
theorem hermitianGamma_add_one {r : ℕ} {α : ℂ} (hreg : IsRegularHermitianGamma r α) :
    hermitianGamma r (α + 1) =
      (∏ j : Fin r, (α - ((j : ℕ) : ℂ))) * hermitianGamma r α := by
  have hfactors : (∏ j : Fin r, Complex.Gamma (α + 1 - ((j : ℕ) : ℂ))) =
      (∏ j : Fin r, (α - ((j : ℕ) : ℂ))) *
        ∏ j : Fin r, Complex.Gamma (α - ((j : ℕ) : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [show α + 1 - ((j : ℕ) : ℂ) = (α - ((j : ℕ) : ℂ)) + 1 by ring,
      Complex.Gamma_add_one (α - ((j : ℕ) : ℂ)) (hreg.shift_ne_zero j)]
  simp only [hermitianGamma, hfactors]
  ring
/-- Functional ratio $\Gamma_r^{\mathrm{Herm}}(\alpha + 1) / \Gamma_r^{\mathrm{Herm}}(\alpha) =
\prod_{j=0}^{r-1} (\alpha - j)$ on `IsRegularHermitianGamma r α`. -/
theorem hermitianGamma_add_one_div {r : ℕ} {α : ℂ} (hreg : IsRegularHermitianGamma r α) :
    hermitianGamma r (α + 1) / hermitianGamma r α = ∏ j : Fin r, (α - ((j : ℕ) : ℂ)) := by
  rw [hermitianGamma_add_one hreg, mul_div_cancel_right₀ _ (hermitianGamma_ne_zero hreg)]
/-- Closed evaluation $\Gamma_2^{\mathrm{Herm}}(2) = 2\pi$. -/
theorem hermitianGamma_two_two : hermitianGamma 2 2 = 2 * (Real.pi : ℂ) := by
  rw [hermitianGamma_succ_rank 1 2, hermitianGamma_one_rank,
    show (2 : ℂ) - ((1 : ℕ) : ℂ) = 1 by norm_num, Complex.Gamma_one,
    show (2 : ℂ) = (1 : ℂ) + 1 by norm_num, Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one]
  ring
/-- Closed evaluation $\Gamma_2^{\mathrm{Herm}}(3) = 4\pi$. -/
theorem hermitianGamma_two_three : hermitianGamma 2 3 = 4 * (Real.pi : ℂ) := by
  rw [show (3 : ℂ) = ((2 : ℕ) : ℂ) + 1 by norm_num,
    hermitianGamma_add_one (isRegularHermitianGamma_natCast_self 2), Nat.cast_ofNat,
    hermitianGamma_two_two, Fin.prod_univ_two, Fin.val_zero, Fin.val_one]
  norm_num
  ring
/-- Closed evaluation $\Gamma_3^{\mathrm{Herm}}(3) = 16\pi^3$. -/
theorem hermitianGamma_three_three : hermitianGamma 3 3 = 16 * (Real.pi : ℂ) ^ 3 := by
  rw [hermitianGamma_succ_rank 2 3, hermitianGamma_two_three,
    show (3 : ℂ) - ((2 : ℕ) : ℂ) = 1 by norm_num, Complex.Gamma_one]
  ring

/-! ### Hermitian Fourier Cone Stratification and Trace Characters -/
/-- Singular boundary predicate on the positive-semidefinite Hermitian cone ($B \ge 0$ and $\det B
= 0$). -/
def IsSingularPosSemidef {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  B.PosSemidef ∧ B.det = 0
/-- Positive-definite Fourier matrices have real positive determinant and unit determinant. -/
theorem posDef_fourier_det_properties {r : ℕ} {B : Matrix (Fin r) (Fin r) ℂ} (hB : B.PosDef) :
    B.IsHermitian ∧ 0 < (B.det).re ∧ (B.det).im = 0 ∧ IsUnit B.det := by
  have hdet := posDef_det_eq_ofReal_re hB
  refine ⟨hB.isHermitian, hdet.2.2, hdet.2.1, isUnit_iff_ne_zero.mpr fun hzero ↦ ?_⟩
  have hpos : 0 < (B.det).re := hdet.2.2
  rw [hzero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos
/-- For any positive-definite Hermitian matrix $B > 0$, `(B.det.re : ℂ)` equals `B.det`. -/
theorem posDef_det_ofReal_re {r : ℕ} {B : Matrix (Fin r) (Fin r) ℂ} (hB : B.PosDef) :
    (((B.det).re : ℝ) : ℂ) = B.det :=
  (posDef_det_eq_ofReal_re hB).1.symm
/-- For rank $r \ge 2$, the zero matrix lies on the singular boundary of the positive-semidefinite
Hermitian cone. -/
theorem isSingularPosSemidef_zero {r : ℕ} (hr : 2 ≤ r) :
    IsSingularPosSemidef (0 : Matrix (Fin r) (Fin r) ℂ) := by
  have hne : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  exact ⟨Matrix.PosSemidef.zero, @Matrix.det_zero (Fin r) _ _ ℂ _ hne⟩
/-- Exhaustive and mutually exclusive stratification of $\mathrm{Herm}_r(\mathbb{C})$ into interior
positive-definite matrices ($B > 0$), singular boundary matrices ($B \ge 0, \det B = 0$), and
non-positive-semidefinite matrices ($\neg B.\mathrm{PosSemidef}$). -/
theorem hermitian_cone_trichotomy {r : ℕ} {B : Matrix (Fin r) (Fin r) ℂ} (hB : B.IsHermitian) :
    (B.PosDef ∧ ¬ IsSingularPosSemidef B ∧ B.PosSemidef) ∨
      (¬ B.PosDef ∧ IsSingularPosSemidef B ∧ B.PosSemidef) ∨
      (¬ B.PosDef ∧ ¬ IsSingularPosSemidef B ∧ ¬ B.PosSemidef) := by
  by_cases hpsd : B.PosSemidef
  · by_cases hdet : B.det = 0
    · exact Or.inr (Or.inl ⟨fun hpd ↦ (hpsd.posDef_iff_det_ne_zero.mp hpd) hdet,
        ⟨hpsd, hdet⟩, hpsd⟩)
    · have hpd : B.PosDef := by
        rw [← hB.eq, Matrix.posDef_conjTranspose_iff]
        exact hpsd.posDef_iff_det_ne_zero.mpr hdet
      exact Or.inl ⟨hpd, fun hsing ↦ hdet hsing.2, hpsd⟩
  · exact Or.inr (Or.inr ⟨fun hpd ↦ hpsd hpd.posSemidef, fun hsing ↦ hpsd hsing.1, hpsd⟩)
/-- Real trace pairing $\langle B, X \rangle = \mathrm{Re}(\mathrm{tr}(B X))$ on $r \times r$
complex matrices. -/
def hermitianTrace {r : ℕ} (B X : Matrix (Fin r) (Fin r) ℂ) : ℝ := ((B * X).trace).re
/-- Left-zero law for `hermitianTrace`. -/
@[scoped simp] theorem hermitianTrace_zero_left {r : ℕ} (X : Matrix (Fin r) (Fin r) ℂ) :
    hermitianTrace 0 X = 0 := by simp only [hermitianTrace, zero_mul, trace_zero, Complex.zero_re]
/-- Right-zero law for `hermitianTrace`. -/
@[scoped simp] theorem hermitianTrace_zero_right {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) :
    hermitianTrace B 0 = 0 := by simp only [hermitianTrace, mul_zero, trace_zero, Complex.zero_re]
/-- Symmetry $\langle B, X \rangle = \langle X, B \rangle$ of `hermitianTrace`. -/
theorem hermitianTrace_comm {r : ℕ} (B X : Matrix (Fin r) (Fin r) ℂ) :
    hermitianTrace B X = hermitianTrace X B := by
  rw [hermitianTrace, hermitianTrace, Matrix.trace_mul_comm]
/-- Right additivity of `hermitianTrace`. -/
theorem hermitianTrace_add_right {r : ℕ} (B X₁ X₂ : Matrix (Fin r) (Fin r) ℂ) :
    hermitianTrace B (X₁ + X₂) = hermitianTrace B X₁ + hermitianTrace B X₂ := by
  simp only [hermitianTrace, mul_add, trace_add, Complex.add_re]
/-- Real-scalar homogeneity of `hermitianTrace` in the second argument. -/
theorem hermitianTrace_smul_real_right {r : ℕ} (t : ℝ) (B Y : Matrix (Fin r) (Fin r) ℂ) :
    hermitianTrace B ((t : ℂ) • Y) = t * hermitianTrace B Y := by
  simp only [hermitianTrace, mul_smul_comm, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
/-- For Hermitian matrices $B$ and $X$, the matrix trace $\mathrm{tr}(B X)$ is purely real and
equals `(hermitianTrace B X : ℂ)`. -/
theorem trace_mul_eq_ofReal_hermitianTrace {r : ℕ} {B X : Matrix (Fin r) (Fin r) ℂ}
    (hB : B.IsHermitian) (hX : X.IsHermitian) :
    ((B * X).trace).im = 0 ∧ (B * X).trace = (hermitianTrace B X : ℂ) := by
  have hconj : starRingEnd ℂ ((B * X).trace) = (B * X).trace := by
    rw [← RCLike.star_def, ← Matrix.trace_conjTranspose, conjTranspose_mul, hX.eq, hB.eq,
      Matrix.trace_mul_comm]
  have him : ((B * X).trace).im = 0 := Complex.conj_eq_iff_im.mp hconj
  refine ⟨him, ?_⟩
  rw [hermitianTrace]
  exact (Complex.re_add_im ((B * X).trace)).symm.trans
    (by rw [him, Complex.ofReal_zero, zero_mul, add_zero])
private theorem posDef_diag_re_pos {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ}
    (hM : M.PosDef) (i : Fin r) : 0 < (M i i).re := by
  exact (Complex.pos_iff.mp (hM.diag_pos (i := i))).1
private theorem trace_posSemidef_mul_posDef_eq_sum {r : ℕ} {B Y : Matrix (Fin r) (Fin r) ℂ}
    (hB : B.PosSemidef) (hY : Y.PosDef) : ∃ M : Matrix (Fin r) (Fin r) ℂ, M.PosDef ∧
      hermitianTrace B Y = ∑ i : Fin r, (hB.isHermitian.eigenvalues i) * (M i i).re := by
  let u := hB.isHermitian.eigenvectorUnitary
  let U : Matrix (Fin r) (Fin r) ℂ := (u : Matrix (Fin r) (Fin r) ℂ)
  let d : Fin r → ℂ := RCLike.ofReal ∘ hB.isHermitian.eigenvalues
  let M : Matrix (Fin r) (Fin r) ℂ := star U * Y * U
  have hU_unit : IsUnit U := Unitary.isUnit_coe
  refine ⟨M, (hU_unit.posDef_star_left_conjugate_iff).mpr hY, ?_⟩
  have hspec : B = U * Matrix.diagonal d * star U := by
    simpa only [U, d, Unitary.conjStarAlgAut_apply] using hB.isHermitian.spectral_theorem
  have htr : (B * Y).trace = (Matrix.diagonal d * M).trace := by
    rw [hspec, Matrix.mul_assoc U (Matrix.diagonal d) (star U),
      Matrix.mul_assoc U (Matrix.diagonal d * star U) Y,
      Matrix.mul_assoc (Matrix.diagonal d) (star U) Y, Matrix.trace_mul_comm U,
      Matrix.mul_assoc (Matrix.diagonal d) (star U * Y) U]
  have hdiag : (Matrix.diagonal d * M).trace =
      ∑ i : Fin r, ((hB.isHermitian.eigenvalues i : ℝ) : ℂ) * M i i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, d, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal]
  rw [hermitianTrace, htr, hdiag, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Complex.re_ofReal_mul _ _
/-- Non-negativity $\mathrm{tr}(B Y) \ge 0$ for positive-semidefinite $B \ge 0$ and
positive-definite $Y > 0$. -/
theorem hermitianTrace_nonneg_of_posSemidef {r : ℕ} {B Y : Matrix (Fin r) (Fin r) ℂ}
    (hB : B.PosSemidef) (hY : Y.PosDef) : 0 ≤ hermitianTrace B Y := by
  obtain ⟨M, hM, heq⟩ := trace_posSemidef_mul_posDef_eq_sum hB hY
  rw [heq]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hB.eigenvalues_nonneg i) (le_of_lt (posDef_diag_re_pos hM i))
/-- Strict positivity $\mathrm{tr}(B Y) > 0$ for positive-definite $B > 0$ and $Z \in H_r$. -/
theorem hermitianTrace_pos_of_posDef {r : ℕ} {B : Matrix (Fin r) (Fin r) ℂ}
    {Z : TubeDomainPoint r} (hZ : IsTubeDomainPoint Z) (hB : B.PosDef) :
    0 < hermitianTrace B Z.imagPart := by
  obtain ⟨M, hM, heq⟩ := trace_posSemidef_mul_posDef_eq_sum hB.posSemidef hZ.imagPart_posDef
  rw [heq]
  have hr : 2 ≤ r := hZ.rank_ge_two
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun i _ ↦ mul_pos (hB.eigenvalues_pos i) (posDef_diag_re_pos hM i)) hne
/-- Tube exponential Fourier character $\mathbf{e}_B(Z) = \exp(2\pi i\,\mathrm{tr}(B Z))$. -/
noncomputable def tubeExpCharacter {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ)
    (Z : TubeDomainPoint r) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (B * complexTubeMatrix Z).trace)
/-- At $B = 0$, the tube exponential character is identically $1$. -/
@[scoped simp] theorem tubeExpCharacter_zero_left {r : ℕ} (Z : TubeDomainPoint r) :
    tubeExpCharacter 0 Z = 1 := by
  simp only [tubeExpCharacter, zero_mul, trace_zero, mul_zero, Complex.exp_zero]
/-- Exact separation $\exp(2\pi i\,\mathrm{tr}(B Z)) = \exp(2\pi i\,\mathrm{tr}(B X)) \cdot
\exp(-2\pi\,\mathrm{tr}(B Y))$. -/
theorem tubeExpCharacter_eq_mul_horiz_imag {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ)
    (Z : TubeDomainPoint r) : tubeExpCharacter B Z =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (B * Z.horizPart).trace) *
        Complex.exp (-2 * (Real.pi : ℂ) * (B * Z.imagPart).trace) := by
  rw [tubeExpCharacter, ← Complex.exp_add]
  congr 1
  simp only [complexTubeMatrix, mul_add, mul_smul_comm, trace_add, trace_smul, smul_eq_mul]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (B * Z.imagPart).trace) =
      2 * (Real.pi : ℂ) * (Complex.I * Complex.I) * (B * Z.imagPart).trace by ring,
    Complex.I_mul_I]
  ring
/-- Translation character law $\mathbf{e}_B(Z + S) = \exp(2\pi i\,\mathrm{tr}(B
S))\,\mathbf{e}_B(Z)$. -/
theorem tubeExpCharacter_tubeTranslate {r : ℕ} (B S : Matrix (Fin r) (Fin r) ℂ)
    (Z : TubeDomainPoint r) : tubeExpCharacter B (tubeTranslate S Z) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (B * S).trace) * tubeExpCharacter B Z := by
  rw [tubeExpCharacter, tubeExpCharacter, ← Complex.exp_add]
  congr 1
  simp only [complexTubeMatrix_tubeTranslate, mul_add, trace_add]
  ring
/-- Modulus identity $|\exp(2\pi i\,\mathrm{tr}(B Z))| = \exp(-2\pi\,\mathrm{tr}(B Y))$ for
Hermitian $B$ and $Z \in H_r$. -/
theorem norm_tubeExpCharacter_eq {r : ℕ} {B : Matrix (Fin r) (Fin r) ℂ}
    {Z : TubeDomainPoint r} (hZ : IsTubeDomainPoint Z) (hB : B.IsHermitian) :
    ‖tubeExpCharacter B Z‖ = Real.exp (-2 * Real.pi * hermitianTrace B Z.imagPart) := by
  rw [tubeExpCharacter_eq_mul_horiz_imag, norm_mul, Complex.norm_exp, Complex.norm_exp]
  have hX := (trace_mul_eq_ofReal_hermitianTrace hB hZ.horizPart_isHermitian).2
  have hY := (trace_mul_eq_ofReal_hermitianTrace hB hZ.imagPart_isHermitian).2
  have hreX : (2 * (Real.pi : ℂ) * Complex.I * (B * Z.horizPart).trace).re = 0 := by
    have hcomm : 2 * (Real.pi : ℂ) * Complex.I * (hermitianTrace B Z.horizPart : ℂ) =
        ((2 * Real.pi * hermitianTrace B Z.horizPart : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hX, hcomm, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  have hreY : (-2 * (Real.pi : ℂ) * (B * Z.imagPart).trace).re =
      -2 * Real.pi * hermitianTrace B Z.imagPart := by
    have hcast : -2 * (Real.pi : ℂ) * (hermitianTrace B Z.imagPart : ℂ) =
        ((-2 * Real.pi * hermitianTrace B Z.imagPart : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hY, hcast, Complex.ofReal_re]
  rw [hreX, Real.exp_zero, one_mul, hreY]
/-- Strict positive-definite exponential damping $|\exp(2\pi i\,\mathrm{tr}(B Z))| < 1$ for $Z \in
H_r$ and $B > 0$. -/
theorem norm_tubeExpCharacter_lt_one {r : ℕ} {B : Matrix (Fin r) (Fin r) ℂ}
    {Z : TubeDomainPoint r} (hZ : IsTubeDomainPoint Z) (hB : B.PosDef) :
    ‖tubeExpCharacter B Z‖ < 1 := by
  rw [norm_tubeExpCharacter_eq hZ hB.isHermitian, Real.exp_lt_one_iff]
  have htr : 0 < hermitianTrace B Z.imagPart := hermitianTrace_pos_of_posDef hZ hB
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith
/-- Contragredient Hermitian congruence $B \mapsto g^{-1} B (g^*)^{-1}$ invariance of
$\mathbf{e}_B(Z)$ for `IsUnit g.det`. -/
theorem tubeExpCharacter_contragredient_congruence {r : ℕ}
    (B : Matrix (Fin r) (Fin r) ℂ) (Z : TubeDomainPoint r)
    {g : Matrix (Fin r) (Fin r) ℂ} (hg : IsUnit g.det) :
    tubeExpCharacter (g⁻¹ * B * (gᴴ)⁻¹) (tubeCongruence g Z) = tubeExpCharacter B Z := by
  have hg_star_det : IsUnit gᴴ.det := by
    rw [det_conjTranspose]
    exact hg.star
  have hassoc : (g⁻¹ * B * (gᴴ)⁻¹) * (gᴴ * complexTubeMatrix Z * g) =
      g⁻¹ * ((B * complexTubeMatrix Z) * g) := by
    have h1 : (g⁻¹ * B * (gᴴ)⁻¹) * (gᴴ * complexTubeMatrix Z * g) =
        g⁻¹ * (B * (((gᴴ)⁻¹ * gᴴ) * (complexTubeMatrix Z * g))) := by simp only [Matrix.mul_assoc]
    rw [h1, Matrix.nonsing_inv_mul gᴴ hg_star_det, one_mul]
    simp only [Matrix.mul_assoc]
  have htr : ((g⁻¹ * B * (gᴴ)⁻¹) * complexTubeMatrix (tubeCongruence g Z)).trace =
      (B * complexTubeMatrix Z).trace := by
    rw [complexTubeMatrix_tubeCongruence, hassoc, Matrix.trace_mul_comm g⁻¹,
      Matrix.mul_assoc (B * complexTubeMatrix Z) g g⁻¹, Matrix.mul_nonsing_inv g hg, mul_one]
  simp only [tubeExpCharacter, htr]

/-! ### Archimedean Confluent Whittaker Envelope and Holomorphic Collapse -/

/-- Archimedean confluent Kummer--Whittaker envelope for rank $r$, specifying the spectral trace
profile, rank-indexed spectral weights, and quadratic trace damping rate. -/
structure ConfluentWhittakerEnvelope (r : ℕ) : Type where
  /-- Confluent Kummer profile evaluated on the $\mathrm{GL}_r(\mathbb{C})$-invariant trace
  $\mathrm{tr}(B Y)$. -/
  kummerProfile : ℂ → ℂ
  /-- Per-coordinate spectral polynomial weights across $\mathrm{Fin}\, r$. -/
  rankWeight : Fin r → ℂ
  /-- Real quadratic trace-square damping rate on $\mathrm{Re}(\mathrm{tr}((B Y)^2))$. -/
  quadDamping : ℝ
/-- Extensionality for `ConfluentWhittakerEnvelope`. -/
@[scoped ext] theorem ConfluentWhittakerEnvelope.ext {r : ℕ} {E₁ E₂ : ConfluentWhittakerEnvelope r}
    (hk : E₁.kummerProfile = E₂.kummerProfile) (hrw : E₁.rankWeight = E₂.rankWeight)
    (hqd : E₁.quadDamping = E₂.quadDamping) : E₁ = E₂ := by
  cases E₁
  cases E₂
  congr
/-- Leading positive-cone and critical-origin Whittaker kernel on $Y > 0$. -/
noncomputable def coneWhittakerKernel {r : ℕ}
    (Y B : Matrix (Fin r) (Fin r) ℂ) (p : ConfluentParam) : ℂ :=
  @ite ℂ (Y.PosDef ∧ IsRegularHermitianGamma r p.alpha) (Classical.propDecidable _)
    (@ite ℂ B.PosDef (Classical.propDecidable _)
      ((2 * (Real.pi : ℂ)) ^ ((r : ℂ) * p.alpha) * (hermitianGamma r p.alpha)⁻¹ *
        (((B.det).re : ℝ) : ℂ) ^ (p.alpha - (r : ℂ)) * (((Y.det).re : ℝ) : ℂ) ^ (-p.beta) *
        Complex.exp (-2 * (Real.pi : ℂ) * (B * Y).trace))
      (@ite ℂ (B = 0 ∧ p.alpha = (r : ℂ)) (Classical.propDecidable _)
        ((2 * (Real.pi : ℂ)) ^ ((r : ℂ) * p.alpha) * (hermitianGamma r p.alpha)⁻¹ *
          (((Y.det).re : ℝ) : ℂ) ^ (-p.beta))
        0))
    0
/-- Domain-guarded non-holomorphic confluent Kummer tail vanishing identically at $\beta = 0$. -/
noncomputable def confluentKummerTail {r : ℕ} (E : ConfluentWhittakerEnvelope r)
    (Y B : Matrix (Fin r) (Fin r) ℂ) (p : ConfluentParam) : ℂ :=
  @ite ℂ (Y.PosDef ∧ IsRegularHermitianGamma r (p.alpha + p.beta)) (Classical.propDecidable _)
    (p.beta * (hermitianGamma r (p.alpha + p.beta))⁻¹ *
      (((Y.det).re : ℝ) : ℂ) ^ ((r : ℂ) - (p.alpha + p.beta)) *
      (E.kummerProfile ((B * Y).trace) +
        ∑ j : Fin r, E.rankWeight j * ((B * Y).trace) ^ ((j : ℕ) + 1)) *
      Complex.exp (-((E.quadDamping * (((B * Y) * (B * Y)).trace).re : ℝ) : ℂ)))
    0
/-- At $\beta = 0$, the non-holomorphic Kummer tail vanishes unconditionally. -/
@[scoped simp] theorem confluentKummerTail_beta_zero {r : ℕ} (E : ConfluentWhittakerEnvelope r)
    (Y B : Matrix (Fin r) (Fin r) ℂ) (α : ℂ) :
    confluentKummerTail E Y B { alpha := α, beta := 0 } = 0 := by
  simp only [confluentKummerTail, zero_mul, ite_self]
/-- Shimura's archimedean confluent Whittaker evaluation $\xi_E(Y, B, \alpha, \beta)$. -/
noncomputable def confluentWhittakerEval {r : ℕ} (E : ConfluentWhittakerEnvelope r)
    (Y B : Matrix (Fin r) (Fin r) ℂ) (p : ConfluentParam) : ℂ :=
  coneWhittakerKernel Y B p + confluentKummerTail E Y B p
/-- Full tube-domain Fourier-Whittaker mode $W_E(Z, B, \alpha, \beta) = \exp(2\pi i\,\mathrm{tr}(B
X))\,\xi_E(Y, B, \alpha, \beta)$. -/
noncomputable def whittakerTubeMode {r : ℕ} (E : ConfluentWhittakerEnvelope r)
    (Z : TubeDomainPoint r) (B : Matrix (Fin r) (Fin r) ℂ) (p : ConfluentParam) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (B * Z.horizPart).trace) *
    confluentWhittakerEval E Z.imagPart B p
/-- Exact holomorphic collapse on the positive-definite cone $B > 0$ at $\beta = 0$: for $Z \in
H_r$ and regular $\alpha$, $W_E(Z, B, (\alpha, 0))$ equals $(2\pi)^{r\alpha}
(\Gamma_r^{\mathrm{Herm}}(\alpha))^{-1} (\mathrm{Re}\,\det B)^{\alpha - r} \exp(2\pi
i\,\mathrm{tr}(B Z))$. -/
theorem whittakerTubeMode_beta_zero_posDef {r : ℕ} (E : ConfluentWhittakerEnvelope r)
    {Z : TubeDomainPoint r} {B : Matrix (Fin r) (Fin r) ℂ} {α : ℂ}
    (hZ : IsTubeDomainPoint Z) (hreg : IsRegularHermitianGamma r α) (hB : B.PosDef) :
    whittakerTubeMode E Z B { alpha := α, beta := 0 } =
      (2 * (Real.pi : ℂ)) ^ ((r : ℂ) * α) * (hermitianGamma r α)⁻¹ *
        (((B.det).re : ℝ) : ℂ) ^ (α - (r : ℂ)) * tubeExpCharacter B Z := by
  have hY : Z.imagPart.PosDef := hZ.imagPart_posDef
  rw [whittakerTubeMode, confluentWhittakerEval, confluentKummerTail_beta_zero, add_zero,
    coneWhittakerKernel]
  simp only [hY, hreg, hB, and_self, ↓reduceIte, neg_zero, Complex.cpow_zero, mul_one]
  rw [tubeExpCharacter_eq_mul_horiz_imag]
  ring
/-- Support exclusion outside the positive-semidefinite cone at $\beta = 0$: for $Z \in H_r$ and
regular $\alpha$, whenever $\neg B.\mathrm{PosSemidef}$ the holomorphic mode vanishes. -/
theorem whittakerTubeMode_beta_zero_of_not_posSemidef {r : ℕ} (E : ConfluentWhittakerEnvelope r)
    {Z : TubeDomainPoint r} {B : Matrix (Fin r) (Fin r) ℂ} {α : ℂ}
    (hZ : IsTubeDomainPoint Z) (hreg : IsRegularHermitianGamma r α) (hB : ¬ B.PosSemidef) :
    whittakerTubeMode E Z B { alpha := α, beta := 0 } = 0 := by
  have hY : Z.imagPart.PosDef := hZ.imagPart_posDef
  have hnot_pd : ¬ B.PosDef := fun hpd ↦ hB hpd.posSemidef
  have hne_zero : B ≠ 0 := fun h0 ↦ hB (h0 ▸ Matrix.PosSemidef.zero)
  rw [whittakerTubeMode, confluentWhittakerEval, confluentKummerTail_beta_zero, add_zero,
    coneWhittakerKernel]
  simp only [hY, hreg, and_self, hnot_pd, hne_zero, false_and, ↓reduceIte, mul_zero]
/-- Singular boundary vanishing for cusp weights $\mathrm{Re}(\alpha) > r$: on $Z \in H_r$ at
$\beta = 0$, every singular boundary mode ($B \ge 0$, $\det B = 0$) vanishes identically. -/
theorem whittakerTubeMode_beta_zero_singular_of_re_gt {r : ℕ} (E : ConfluentWhittakerEnvelope r)
    {Z : TubeDomainPoint r} {B : Matrix (Fin r) (Fin r) ℂ} {α : ℂ}
    (hZ : IsTubeDomainPoint Z) (hsing : IsSingularPosSemidef B) (hα : (r : ℝ) < α.re) :
    whittakerTubeMode E Z B { alpha := α, beta := 0 } = 0 := by
  have hY : Z.imagPart.PosDef := hZ.imagPart_posDef
  have hreg : IsRegularHermitianGamma r α := isRegularHermitianGamma_of_re_gt (by linarith)
  have hnot_pd : ¬ B.PosDef := fun hpd ↦ (hsing.1.posDef_iff_det_ne_zero.mp hpd) hsing.2
  have hα_ne : α ≠ (r : ℂ) := fun heq ↦ lt_irrefl (r : ℝ) (by rwa [heq, Complex.natCast_re] at hα)
  rw [whittakerTubeMode, confluentWhittakerEval, confluentKummerTail_beta_zero, add_zero,
    coneWhittakerKernel]
  simp only [hY, hreg, and_self, hnot_pd, hα_ne, and_false, ↓reduceIte, mul_zero]
/-- Exclusive positive-definite support characterization for cusp weights $\mathrm{Re}(\alpha) > r$
at $\beta = 0$: on $Z \in H_r$ and Hermitian $B$, $W_E(Z, B, (\alpha, 0)) \neq 0$ iff $B > 0$. -/
theorem whittakerTubeMode_beta_zero_ne_zero_iff_posDef {r : ℕ} (E : ConfluentWhittakerEnvelope r)
    {Z : TubeDomainPoint r} {B : Matrix (Fin r) (Fin r) ℂ} {α : ℂ}
    (hZ : IsTubeDomainPoint Z) (hB_herm : B.IsHermitian) (hα : (r : ℝ) < α.re) :
    whittakerTubeMode E Z B { alpha := α, beta := 0 } ≠ 0 ↔ B.PosDef := by
  have hreg : IsRegularHermitianGamma r α := isRegularHermitianGamma_of_re_gt (by linarith)
  refine ⟨fun hne ↦ ?_, fun hpd ↦ ?_⟩
  · rcases hermitian_cone_trichotomy hB_herm with hpd | hsing | hnot
    · exact hpd.1
    · exact False.elim (hne (whittakerTubeMode_beta_zero_singular_of_re_gt E hZ hsing.2.1 hα))
    · exact False.elim (hne (whittakerTubeMode_beta_zero_of_not_posSemidef E hZ hreg hnot.2.2))
  · rw [whittakerTubeMode_beta_zero_posDef E hZ hreg hpd]
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hpow1 : (2 * (Real.pi : ℂ)) ^ ((r : ℂ) * α) ≠ 0 :=
      fun h0 ↦ h2pi_ne ((Complex.cpow_eq_zero_iff _ _).mp h0).1
    have hb_ne : (((B.det).re : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (posDef_fourier_det_properties hpd).2.1)
    have hpow2 : (((B.det).re : ℝ) : ℂ) ^ (α - (r : ℂ)) ≠ 0 :=
      fun h0 ↦ hb_ne ((Complex.cpow_eq_zero_iff _ _).mp h0).1
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero hpow1 (inv_ne_zero (hermitianGamma_ne_zero hreg))) hpow2)
      (Complex.exp_ne_zero _)
/-- Survival of the $B = 0$ constant term at the critical holomorphic weight $\alpha = r$, $\beta =
0$ on $H_r$. -/
theorem whittakerTubeMode_critical_weight_zero_fourier {r : ℕ} (E : ConfluentWhittakerEnvelope r)
    {Z : TubeDomainPoint r} (hZ : IsTubeDomainPoint Z) :
    whittakerTubeMode E Z 0 { alpha := (r : ℂ), beta := 0 } =
      (2 * (Real.pi : ℂ)) ^ ((r : ℂ) * (r : ℂ)) * (hermitianGamma r (r : ℂ))⁻¹ ∧
      whittakerTubeMode E Z 0 { alpha := (r : ℂ), beta := 0 } ≠ 0 := by
  have hreg : IsRegularHermitianGamma r (r : ℂ) := isRegularHermitianGamma_natCast_self r
  have hY : Z.imagPart.PosDef := hZ.imagPart_posDef
  have hsing : IsSingularPosSemidef (0 : Matrix (Fin r) (Fin r) ℂ) :=
    isSingularPosSemidef_zero hZ.rank_ge_two
  have hnot_pd : ¬ (0 : Matrix (Fin r) (Fin r) ℂ).PosDef :=
    fun hpd ↦ (hsing.1.posDef_iff_det_ne_zero.mp hpd) hsing.2
  have hval : whittakerTubeMode E Z 0 { alpha := (r : ℂ), beta := 0 } =
      (2 * (Real.pi : ℂ)) ^ ((r : ℂ) * (r : ℂ)) * (hermitianGamma r (r : ℂ))⁻¹ := by
    rw [whittakerTubeMode, confluentWhittakerEval, confluentKummerTail_beta_zero, add_zero,
      coneWhittakerKernel]
    simp only [hY, hreg, hnot_pd, and_self, ↓reduceIte, zero_mul, trace_zero, mul_zero,
      Complex.exp_zero, one_mul, neg_zero, Complex.cpow_zero, mul_one]
  refine ⟨hval, hval ▸ ?_⟩
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact mul_ne_zero (fun h0 ↦ h2pi_ne ((Complex.cpow_eq_zero_iff _ _).mp h0).1)
    (inv_ne_zero (hermitianGamma_ne_zero hreg))

/-! ### Equivariance, Translation, and Contiguous Shift Laws -/
/-- Horizontal translation character law for the full Whittaker-Fourier mode $W_E(Z, B, p)$. -/
theorem whittakerTubeMode_tubeTranslate {r : ℕ} (E : ConfluentWhittakerEnvelope r)
    (Z : TubeDomainPoint r) (S B : Matrix (Fin r) (Fin r) ℂ) (p : ConfluentParam) :
    whittakerTubeMode E (tubeTranslate S Z) B p =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (B * S).trace) * whittakerTubeMode E Z B p := by
  simp only [whittakerTubeMode, horizPart_tubeTranslate, imagPart_tubeTranslate, mul_add, trace_add]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring
private theorem conj_inv_eq_inv_conj {r : ℕ} {g : Matrix (Fin r) (Fin r) ℂ}
    (hg : IsUnit g.det) : (gᴴ)⁻¹ = (g⁻¹)ᴴ := by
  have hg_star : IsUnit gᴴ.det := by
    rw [det_conjTranspose]
    exact hg.star
  have hmul : gᴴ * (g⁻¹)ᴴ = 1 := by
    rw [← conjTranspose_mul, Matrix.nonsing_inv_mul g hg, conjTranspose_one]
  rw [← mul_one (gᴴ)⁻¹, ← hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul gᴴ hg_star, one_mul]
/-- Exact $\mathrm{GL}_r(\mathbb{C})$-equivariance of Shimura's archimedean confluent Whittaker
function under $Y \mapsto g^* Y g$ and $B \mapsto g^{-1} B (g^*)^{-1}$ (`IsUnit g.det`). -/
theorem confluentWhittakerEval_congruence {r : ℕ} (E : ConfluentWhittakerEnvelope r)
    {Y : Matrix (Fin r) (Fin r) ℂ} (B : Matrix (Fin r) (Fin r) ℂ) (p : ConfluentParam)
    {g : Matrix (Fin r) (Fin r) ℂ} (hY : Y.PosDef) (hg : IsUnit g.det) :
    confluentWhittakerEval E (gᴴ * Y * g) (g⁻¹ * B * (gᴴ)⁻¹) p =
      (((‖g.det‖ ^ 2 : ℝ)) : ℂ) ^ ((r : ℂ) - (p.alpha + p.beta)) *
        confluentWhittakerEval E Y B p := by
  have hgU : IsUnit g := (Matrix.isUnit_iff_isUnit_det g).mpr hg
  have hdet_ginv : g⁻¹.det = (g.det)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← det_mul, Matrix.mul_nonsing_inv g hg, det_one])
  have hg_invU : IsUnit g⁻¹ := (Matrix.isUnit_iff_isUnit_det g⁻¹).mpr
    (hdet_ginv ▸ isUnit_iff_ne_zero.mpr (inv_ne_zero hg.ne_zero))
  have hg_star_det : IsUnit gᴴ.det := det_conjTranspose g ▸ hg.star
  have hY' : (gᴴ * Y * g).PosDef :=
    star_eq_conjTranspose g ▸ (hgU.posDef_star_left_conjugate_iff).mpr hY
  have hB_iff : (g⁻¹ * B * (gᴴ)⁻¹).PosDef ↔ B.PosDef := by
    rw [conj_inv_eq_inv_conj hg, ← star_eq_conjTranspose]
    exact hg_invU.posDef_star_right_conjugate_iff
  have hB_zero_iff : g⁻¹ * B * (gᴴ)⁻¹ = 0 ↔ B = 0 := by
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp only [h0, mul_zero, zero_mul]⟩
    have hid : B = g * (g⁻¹ * B * (gᴴ)⁻¹) * gᴴ := by
      calc
        B = (g * g⁻¹) * B * ((gᴴ)⁻¹ * gᴴ) := by
          rw [Matrix.mul_nonsing_inv g hg, Matrix.nonsing_inv_mul gᴴ hg_star_det, one_mul, mul_one]
        _ = g * (g⁻¹ * B * (gᴴ)⁻¹) * gᴴ := by simp only [Matrix.mul_assoc]
    rw [hid, h0, mul_zero, zero_mul]
  have hprod_conj : (g⁻¹ * B * (gᴴ)⁻¹) * (gᴴ * Y * g) = g⁻¹ * (B * Y) * g := by
    have hassoc : (g⁻¹ * B * (gᴴ)⁻¹) * (gᴴ * Y * g) = g⁻¹ * (B * (((gᴴ)⁻¹ * gᴴ) * (Y * g))) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.nonsing_inv_mul gᴴ hg_star_det, one_mul]
    simp only [Matrix.mul_assoc]
  have htr1 : ((g⁻¹ * B * (gᴴ)⁻¹) * (gᴴ * Y * g)).trace = (B * Y).trace := by
    rw [hprod_conj, Matrix.mul_assoc g⁻¹ (B * Y) g, Matrix.trace_mul_comm g⁻¹,
      Matrix.mul_assoc (B * Y) g g⁻¹, Matrix.mul_nonsing_inv g hg, mul_one]
  have htr2 : (((g⁻¹ * B * (gᴴ)⁻¹) * (gᴴ * Y * g)) *
      ((g⁻¹ * B * (gᴴ)⁻¹) * (gᴴ * Y * g))).trace = ((B * Y) * (B * Y)).trace := by
    rw [hprod_conj]
    have hsq : (g⁻¹ * (B * Y) * g) * (g⁻¹ * (B * Y) * g) = g⁻¹ * (((B * Y) * (B * Y)) * g) := by
      have hassoc1 : (g⁻¹ * (B * Y) * g) * (g⁻¹ * (B * Y) * g) =
          g⁻¹ * (B * Y * ((g * g⁻¹) * (B * Y * g))) := by simp only [Matrix.mul_assoc]
      rw [hassoc1, Matrix.mul_nonsing_inv g hg, one_mul]
      simp only [Matrix.mul_assoc]
    rw [hsq, Matrix.trace_mul_comm g⁻¹, Matrix.mul_assoc ((B * Y) * (B * Y)) g g⁻¹,
      Matrix.mul_nonsing_inv g hg, mul_one]
  have hc_pos : 0 < ‖g.det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg.ne_zero)
  have hc_ne : (((‖g.det‖ ^ 2 : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
  have hy_pos : 0 < (Y.det).re := (posDef_det_eq_ofReal_re hY).2.2
  have hdetY' : ((gᴴ * Y * g).det).re = ‖g.det‖ ^ 2 * (Y.det).re := by
    rw [det_mul, det_mul, det_conjTranspose,
      show star g.det * Y.det * g.det = (g.det * star g.det) * Y.det by ring,
      RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have hy_pow_scale : ∀ s : ℂ, ((((gᴴ * Y * g).det).re : ℝ) : ℂ) ^ s =
      (((‖g.det‖ ^ 2 : ℝ)) : ℂ) ^ s * (((Y.det).re : ℝ) : ℂ) ^ s := fun s ↦ by
    rw [hdetY', Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (le_of_lt hc_pos) (le_of_lt hy_pos)]
  have hcone : coneWhittakerKernel (gᴴ * Y * g) (g⁻¹ * B * (gᴴ)⁻¹) p =
      (((‖g.det‖ ^ 2 : ℝ)) : ℂ) ^ ((r : ℂ) - (p.alpha + p.beta)) *
        coneWhittakerKernel Y B p := by
    rw [coneWhittakerKernel, coneWhittakerKernel]
    by_cases hreg : IsRegularHermitianGamma r p.alpha
    · simp only [hY', hY, hreg, and_self, ↓reduceIte]
      by_cases hB : B.PosDef
      · have hB' : (g⁻¹ * B * (gᴴ)⁻¹).PosDef := hB_iff.mpr hB
        simp only [hB', hB, ↓reduceIte, htr1, hy_pow_scale (-p.beta)]
        have hb_pos : 0 < (B.det).re := (posDef_fourier_det_properties hB).2.1
        have hdetB' : (((g⁻¹ * B * (gᴴ)⁻¹).det).re) = (‖g.det‖ ^ 2)⁻¹ * (B.det).re := by
          rw [det_mul, det_mul, conj_inv_eq_inv_conj hg, det_conjTranspose, hdet_ginv,
            star_inv₀, show (g.det)⁻¹ * B.det * (star g.det)⁻¹ =
              (g.det * star g.det)⁻¹ * B.det by ring,
            RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_inv,
            Complex.re_ofReal_mul]
        have hb_pow_scale : ((((g⁻¹ * B * (gᴴ)⁻¹).det).re : ℝ) : ℂ) ^ (p.alpha - (r : ℂ)) =
            (((‖g.det‖ ^ 2 : ℝ)) : ℂ) ^ ((r : ℂ) - p.alpha) *
              (((B.det).re : ℝ) : ℂ) ^ (p.alpha - (r : ℂ)) := by
          rw [hdetB', Complex.ofReal_mul,
            Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr (le_of_lt hc_pos)) (le_of_lt hb_pos),
            Complex.ofReal_inv]
          have hnot_pi : (((‖g.det‖ ^ 2 : ℝ)) : ℂ).arg ≠ Real.pi := by
            rw [Complex.arg_eq_zero_iff.mpr ⟨by simp only [Complex.ofReal_re, le_of_lt hc_pos],
              Complex.ofReal_im _⟩]
            exact ne_of_lt Real.pi_pos
          rw [Complex.inv_cpow_eq_ite]
          simp only [hnot_pi, ↓reduceIte, ← Complex.cpow_neg]
          rw [show -(p.alpha - (r : ℂ)) = (r : ℂ) - p.alpha by ring]
        have hexp_sum : (((‖g.det‖ ^ 2 : ℝ)) : ℂ) ^ ((r : ℂ) - (p.alpha + p.beta)) =
            (((‖g.det‖ ^ 2 : ℝ)) : ℂ) ^ ((r : ℂ) - p.alpha) *
              (((‖g.det‖ ^ 2 : ℝ)) : ℂ) ^ (-p.beta) := by
          rw [← Complex.cpow_add _ _ hc_ne, show (r : ℂ) - p.alpha + -p.beta =
            (r : ℂ) - (p.alpha + p.beta) by ring]
        rw [hb_pow_scale, hexp_sum]
        ring
      · have hB' : ¬ (g⁻¹ * B * (gᴴ)⁻¹).PosDef := fun h ↦ hB (hB_iff.mp h)
        simp only [hB', hB, ↓reduceIte, hB_zero_iff]
        by_cases hcrit : B = 0 ∧ p.alpha = (r : ℂ)
        · simp only [hcrit.1, hcrit.2, and_self, ↓reduceIte, hy_pow_scale (-p.beta)]
          rw [show (r : ℂ) - ((r : ℂ) + p.beta) = -p.beta by ring]
          ring
        · simp only [eq_false hcrit, ↓reduceIte, mul_zero]
    · simp only [hreg, and_false, ↓reduceIte, mul_zero]
  have htail : confluentKummerTail E (gᴴ * Y * g) (g⁻¹ * B * (gᴴ)⁻¹) p =
      (((‖g.det‖ ^ 2 : ℝ)) : ℂ) ^ ((r : ℂ) - (p.alpha + p.beta)) *
        confluentKummerTail E Y B p := by
    rw [confluentKummerTail, confluentKummerTail]
    by_cases hreg_sum : IsRegularHermitianGamma r (p.alpha + p.beta)
    · simp only [hY', hY, hreg_sum, and_self, ↓reduceIte, htr1, htr2,
        hy_pow_scale ((r : ℂ) - (p.alpha + p.beta))]
      ring
    · simp only [hreg_sum, and_false, ↓reduceIte, mul_zero]
  rw [confluentWhittakerEval, confluentWhittakerEval, hcone, htail, mul_add]
/-- Contiguous upward $\alpha \mapsto \alpha + 1$ shift relation on positive-definite holomorphic
Whittaker-Fourier modes ($\beta = 0$). -/
theorem whittakerTubeMode_beta_zero_shift_alpha {r : ℕ} (E : ConfluentWhittakerEnvelope r)
    {Z : TubeDomainPoint r} {B : Matrix (Fin r) (Fin r) ℂ} {α : ℂ}
    (hZ : IsTubeDomainPoint Z) (hreg : IsRegularHermitianGamma r α) (hB : B.PosDef) :
    (∏ j : Fin r, (α - ((j : ℕ) : ℂ))) *
        whittakerTubeMode E Z B (shiftAlpha { alpha := α, beta := 0 }) =
      (2 * (Real.pi : ℂ)) ^ (r : ℂ) * (((B.det).re : ℝ) : ℂ) *
        whittakerTubeMode E Z B { alpha := α, beta := 0 } := by
  have hshift_eq : shiftAlpha { alpha := α, beta := 0 } = { alpha := α + 1, beta := 0 } := by rfl
  rw [hshift_eq, whittakerTubeMode_beta_zero_posDef E hZ hreg.add_one hB,
    whittakerTubeMode_beta_zero_posDef E hZ hreg hB, hermitianGamma_add_one hreg, mul_inv]
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpow2pi : (2 * (Real.pi : ℂ)) ^ ((r : ℂ) * (α + 1)) =
      (2 * (Real.pi : ℂ)) ^ ((r : ℂ) * α) * (2 * (Real.pi : ℂ)) ^ (r : ℂ) := by
    rw [← Complex.cpow_add _ _ h2pi_ne, show (r : ℂ) * α + (r : ℂ) = (r : ℂ) * (α + 1) by ring]
  have hb_ne : (((B.det).re : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (posDef_fourier_det_properties hB).2.1)
  have hpowB : (((B.det).re : ℝ) : ℂ) ^ ((α + 1) - (r : ℂ)) =
      (((B.det).re : ℝ) : ℂ) ^ (α - (r : ℂ)) * (((B.det).re : ℝ) : ℂ) := by
    have hmul1 : (((B.det).re : ℝ) : ℂ) ^ (α - (r : ℂ)) * (((B.det).re : ℝ) : ℂ) =
        (((B.det).re : ℝ) : ℂ) ^ (α - (r : ℂ)) * (((B.det).re : ℝ) : ℂ) ^ (1 : ℂ) := by
      rw [Complex.cpow_one]
    rw [hmul1, ← Complex.cpow_add _ _ hb_ne, show α - (r : ℂ) + 1 = (α + 1) - (r : ℂ) by ring]
  have hprod_ne : (∏ j : Fin r, (α - ((j : ℕ) : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hreg.shift_ne_zero j
  rw [hpow2pi, hpowB]
  have hrearr : (∏ j : Fin r, (α - ((j : ℕ) : ℂ))) *
      ((2 * (Real.pi : ℂ)) ^ ((r : ℂ) * α) * (2 * (Real.pi : ℂ)) ^ (r : ℂ) *
        ((∏ j : Fin r, (α - ((j : ℕ) : ℂ)))⁻¹ * (hermitianGamma r α)⁻¹) *
        ((((B.det).re : ℝ) : ℂ) ^ (α - (r : ℂ)) * (((B.det).re : ℝ) : ℂ)) *
        tubeExpCharacter B Z) =
      ((∏ j : Fin r, (α - ((j : ℕ) : ℂ))) * (∏ j : Fin r, (α - ((j : ℕ) : ℂ)))⁻¹) *
        ((2 * (Real.pi : ℂ)) ^ (r : ℂ) * (((B.det).re : ℝ) : ℂ) *
          ((2 * (Real.pi : ℂ)) ^ ((r : ℂ) * α) * (hermitianGamma r α)⁻¹ *
            (((B.det).re : ℝ) : ℂ) ^ (α - (r : ℂ)) * tubeExpCharacter B Z)) := by ring
  rw [hrearr, mul_inv_cancel₀ hprod_ne, one_mul]
/-- Isobaric contiguous $(\alpha + 1, \beta) \leftrightarrow (\alpha, \beta + 1)$ relation on
non-positive-semidefinite Fourier matrices ($\neg B.\mathrm{PosSemidef}$). -/
theorem confluentWhittakerEval_isobaric_shift_not_posSemidef {r : ℕ}
    (E : ConfluentWhittakerEnvelope r) {Y B : Matrix (Fin r) (Fin r) ℂ} (p : ConfluentParam)
    (hY : Y.PosDef) (hreg : IsRegularHermitianGamma r (p.alpha + (p.beta + 1)))
    (hB : ¬ B.PosSemidef) :
    (p.beta + 1) * confluentWhittakerEval E Y B (shiftAlpha p) =
      p.beta * confluentWhittakerEval E Y B (shiftBeta p) := by
  have hnot_pd : ¬ B.PosDef := fun hpd ↦ hB hpd.posSemidef
  have hne_zero : B ≠ 0 := fun h0 ↦ hB (h0 ▸ Matrix.PosSemidef.zero)
  have hconeA : coneWhittakerKernel Y B (shiftAlpha p) = 0 := by
    simp only [coneWhittakerKernel, hnot_pd, hne_zero, false_and, ↓reduceIte, ite_self]
  have hconeB : coneWhittakerKernel Y B (shiftBeta p) = 0 := by
    simp only [coneWhittakerKernel, hnot_pd, hne_zero, false_and, ↓reduceIte, ite_self]
  have hsum : (shiftAlpha p).alpha + (shiftAlpha p).beta = p.alpha + (p.beta + 1) := by
    simp only [alpha_shiftAlpha, beta_shiftAlpha]
    ring
  rw [confluentWhittakerEval, confluentWhittakerEval, hconeA, hconeB, zero_add, zero_add,
    confluentKummerTail, confluentKummerTail, hsum]
  simp only [alpha_shiftBeta, beta_shiftAlpha, beta_shiftBeta, hY, hreg, and_self, ↓reduceIte]
  ring

/-! ### Finite Holomorphic Fourier Sum Assembly and Cusp Positivity -/
/-- Finite holomorphic Hermitian Fourier-Whittaker sum at $\beta = 0$ over a finite index set of
matrices $B \in \mathrm{M}_r(\mathbb{C})$. -/
noncomputable def finiteHolomorphicFourierSum {r : ℕ} (E : ConfluentWhittakerEnvelope r)
    (support : Finset (Matrix (Fin r) (Fin r) ℂ))
    (coeff : Matrix (Fin r) (Fin r) ℂ → ℂ) (α : ℂ) (Z : TubeDomainPoint r) : ℂ :=
  ∑ B ∈ support, coeff B * whittakerTubeMode E Z B { alpha := α, beta := 0 }
/-- Interior cuspidal ($B > 0$) sub-sum of a finite holomorphic Fourier-Whittaker expansion. -/
noncomputable def cuspidalPosDefFourierSum {r : ℕ} (E : ConfluentWhittakerEnvelope r)
    (support : Finset (Matrix (Fin r) (Fin r) ℂ))
    (coeff : Matrix (Fin r) (Fin r) ℂ → ℂ) (α : ℂ) (Z : TubeDomainPoint r) : ℂ :=
  ∑ B ∈ support,
    @ite ℂ B.PosDef (Classical.propDecidable _)
      (coeff B * whittakerTubeMode E Z B { alpha := α, beta := 0 }) 0
/-- For cusp weights $\mathrm{Re}(\alpha) > r$ on $Z \in H_r$, a finite holomorphic Fourier sum
over Hermitian matrices reduces identically to its positive-definite interior sum ($B > 0$). -/
theorem finiteHolomorphicFourierSum_eq_cuspidal_of_re_gt {r : ℕ}
    (E : ConfluentWhittakerEnvelope r) (support : Finset (Matrix (Fin r) (Fin r) ℂ))
    (coeff : Matrix (Fin r) (Fin r) ℂ → ℂ) {α : ℂ} {Z : TubeDomainPoint r}
    (hZ : IsTubeDomainPoint Z) (hsupp : ∀ B ∈ support, B.IsHermitian) (hα : (r : ℝ) < α.re) :
    finiteHolomorphicFourierSum E support coeff α Z =
      cuspidalPosDefFourierSum E support coeff α Z := by
  have hreg : IsRegularHermitianGamma r α := isRegularHermitianGamma_of_re_gt (by linarith)
  rw [finiteHolomorphicFourierSum, cuspidalPosDefFourierSum]
  refine Finset.sum_congr rfl fun B hB_mem ↦ ?_
  by_cases hpd : B.PosDef
  · simp only [hpd, ↓reduceIte]
  · simp only [hpd, ↓reduceIte]
    rcases hermitian_cone_trichotomy (hsupp B hB_mem) with hpos | hsing | hnot
    · exact absurd hpos.1 hpd
    · rw [whittakerTubeMode_beta_zero_singular_of_re_gt E hZ hsing.2.1 hα, mul_zero]
    · rw [whittakerTubeMode_beta_zero_of_not_posSemidef E hZ hreg hnot.2.2, mul_zero]
/-- At critical weight $\alpha = r$ on $Z \in H_r$, every finite holomorphic Fourier sum over
Hermitian matrices decomposes into its $B > 0$ interior sum plus its $B = 0$ constant term. -/
theorem finiteHolomorphicFourierSum_critical_decomp {r : ℕ}
    (E : ConfluentWhittakerEnvelope r) (support : Finset (Matrix (Fin r) (Fin r) ℂ))
    (coeff : Matrix (Fin r) (Fin r) ℂ → ℂ) {Z : TubeDomainPoint r}
    (hZ : IsTubeDomainPoint Z) (hsupp : ∀ B ∈ support, B.IsHermitian) :
    finiteHolomorphicFourierSum E support coeff (r : ℂ) Z =
      cuspidalPosDefFourierSum E support coeff (r : ℂ) Z +
        (@ite ℂ ((0 : Matrix (Fin r) (Fin r) ℂ) ∈ support) (Classical.propDecidable _)
          (coeff 0 * whittakerTubeMode E Z 0 { alpha := (r : ℂ), beta := 0 }) 0) := by
  classical
  have hreg_r : IsRegularHermitianGamma r (r : ℂ) := isRegularHermitianGamma_natCast_self r
  have hzero_not_pd : ¬ (0 : Matrix (Fin r) (Fin r) ℂ).PosDef := fun hpd ↦
    ((isSingularPosSemidef_zero hZ.rank_ge_two).1.posDef_iff_det_ne_zero.mp hpd)
      (isSingularPosSemidef_zero hZ.rank_ge_two).2
  have hterm_eq : ∀ B ∈ support,
      coeff B * whittakerTubeMode E Z B { alpha := (r : ℂ), beta := 0 } =
        (@ite ℂ B.PosDef (Classical.propDecidable _)
          (coeff B * whittakerTubeMode E Z B { alpha := (r : ℂ), beta := 0 }) 0) +
        (if B = 0 then
          coeff 0 * whittakerTubeMode E Z 0 { alpha := (r : ℂ), beta := 0 } else 0) := by
    intro B hB_mem
    by_cases hpd : B.PosDef
    · have hne0 : B ≠ 0 := fun h0 ↦ hzero_not_pd (h0 ▸ hpd)
      simp only [hpd, hne0, ↓reduceIte, add_zero]
    · simp only [hpd, ↓reduceIte, zero_add]
      by_cases h0 : B = 0
      · simp only [h0, ↓reduceIte]
      · simp only [h0, ↓reduceIte]
        rcases hermitian_cone_trichotomy (hsupp B hB_mem) with hpos | hsing | hnot
        · exact absurd hpos.1 hpd
        · rw [whittakerTubeMode, confluentWhittakerEval, confluentKummerTail_beta_zero, add_zero,
            coneWhittakerKernel]
          simp only [hZ.imagPart_posDef, hreg_r, and_self, hpd, h0, false_and, ↓reduceIte, mul_zero]
        · rw [whittakerTubeMode_beta_zero_of_not_posSemidef E hZ hreg_r hnot.2.2, mul_zero]
  rw [finiteHolomorphicFourierSum, cuspidalPosDefFourierSum, Finset.sum_congr rfl hterm_eq,
    Finset.sum_add_distrib, Finset.sum_ite_eq']
  congr
private theorem tendsto_finset_sum_zero {α : Type*} (s : Finset α) (f : α → ℝ → ℂ)
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t ↦ ∑ a ∈ s, f a t) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [show (0 : ℂ) = 0 + 0 by ring]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
/-- Rapid cusp decay: for regular $\alpha$ along the vertical ray $Z_t = X + i(t Y)$ ($Z \in H_r$),
the interior cuspidal sum `cuspidalPosDefFourierSum` tends to $0$ as $t \to +\infty$. -/
theorem tendsto_cuspidalPosDefFourierSum_atTop_zero {r : ℕ}
    (E : ConfluentWhittakerEnvelope r) (support : Finset (Matrix (Fin r) (Fin r) ℂ))
    (coeff : Matrix (Fin r) (Fin r) ℂ → ℂ) {α : ℂ} {Z : TubeDomainPoint r}
    (hZ : IsTubeDomainPoint Z) (hreg : IsRegularHermitianGamma r α) : Filter.Tendsto
      (fun t : ℝ ↦ cuspidalPosDefFourierSum E support coeff α (tubeScale t Z))
      Filter.atTop (nhds 0) := by
  refine tendsto_finset_sum_zero support _ fun B _ ↦ ?_
  by_cases hpd : B.PosDef
  · simp only [hpd, ↓reduceIte]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    let C : ℂ := coeff B * ((2 * (Real.pi : ℂ)) ^ ((r : ℂ) * α) *
      (hermitianGamma r α)⁻¹ * (((B.det).re : ℝ) : ℂ) ^ (α - (r : ℂ)))
    have hrate_pos : 0 < 2 * Real.pi * hermitianTrace B Z.imagPart :=
      mul_pos (mul_pos two_pos Real.pi_pos) (hermitianTrace_pos_of_posDef hZ hpd)
    have hexp_lim : Filter.Tendsto
        (fun t : ℝ ↦ ‖C‖ * Real.exp (-(2 * Real.pi * hermitianTrace B Z.imagPart) * t))
        Filter.atTop (nhds 0) := by
      rw [show (0 : ℝ) = ‖C‖ * 0 by ring]
      exact Filter.Tendsto.const_mul ‖C‖ (Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate_pos) Filter.tendsto_id))
    refine hexp_lim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hZt : IsTubeDomainPoint (tubeScale t Z) := isTubeDomainPoint_tubeScale hZ ht
    rw [whittakerTubeMode_beta_zero_posDef E hZt hreg hpd, ← mul_assoc]
    change ‖C‖ * Real.exp (-(2 * Real.pi * hermitianTrace B Z.imagPart) * t) =
      ‖C * tubeExpCharacter B (tubeScale t Z)‖
    rw [norm_mul C (tubeExpCharacter B (tubeScale t Z)),
      norm_tubeExpCharacter_eq hZt hpd.isHermitian, imagPart_tubeScale,
      hermitianTrace_smul_real_right]
    congr 2
    ring
  · simp only [hpd, ↓reduceIte]
    exact tendsto_const_nhds

/-! ### Ground Producers in Split Ranks 2 and 3 and Sharpness Counterexamples -/
private theorem forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  fin_cases i
  · exact h0
  · exact h1
private theorem forall_fin3 {P : Fin 3 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
/-- Non-diagonal $2 \times 2$ positive-definite Hermitian matrix $\begin{pmatrix} 2 & i \\ -i & 2
\end{pmatrix}$ of determinant $3$. -/
def hermitianOffDiag2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, Complex.I], ![-Complex.I, 2]]
/-- Diagonal $2 \times 2$ positive-definite Hermitian matrix $\mathrm{diag}(3, 5)$ ($\det = 15$).
-/
def hermitianDiag2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![3, 5]
/-- Diagonal $3 \times 3$ positive-definite Hermitian matrix $\mathrm{diag}(2, 3, 7)$ ($\det =
42$). -/
def hermitianDiag3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![2, 3, 7]
/-- Indefinite $2 \times 2$ Hermitian matrix $\mathrm{diag}(1, -2)$ of determinant $-2$. -/
def indefiniteDiag2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -2]
/-- Non-zero singular positive-semidefinite $2 \times 2$ boundary matrix $\mathrm{diag}(4, 0)$. -/
def singularBoundary2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![4, 0]
/-- Non-zero singular positive-semidefinite $3 \times 3$ matrix $\mathrm{diag}(2, 5, 0)$. -/
def singularBoundary3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![2, 5, 0]
/-- Non-Hermitian $2 \times 2$ complex matrix $\begin{pmatrix} i & 1 \\ 0 & 2 \end{pmatrix}$. -/
def nonHermitianSkew2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![Complex.I, 1], ![0, 2]]
/-- Non-diagonal rank-$2$ tube-domain ground point in $H_2$. -/
def offDiagTubePoint2 : TubeDomainPoint 2 :=
  { horizPart := Matrix.of ![![1, -Complex.I], ![Complex.I, -2]], imagPart := hermitianOffDiag2 }
/-- Diagonal rank-$2$ tube-domain ground point in $H_2$. -/
def diagTubePoint2 : TubeDomainPoint 2 :=
  { horizPart := indefiniteDiag2, imagPart := hermitianDiag2 }
/-- Diagonal rank-$3$ tube-domain ground point in $H_3$. -/
def diagTubePoint3 : TubeDomainPoint 3 :=
  { horizPart := Matrix.diagonal ![1, -2, 4], imagPart := hermitianDiag3 }
/-- Holomorphic critical-weight spectral parameter $(\alpha, \beta) = (2, 0)$ in rank $2$. -/
def holomorphicCritParam2 : ConfluentParam := { alpha := 2, beta := 0 }
/-- Holomorphic cusp-weight spectral parameter $(\alpha, \beta) = (3, 0)$. -/
def holomorphicCuspParam3 : ConfluentParam := { alpha := 3, beta := 0 }
/-- Non-holomorphic confluent spectral parameter $(\alpha, \beta) = (4, 1)$. -/
def confluentMixedParam41 : ConfluentParam := { alpha := 4, beta := 1 }
/-- Half-integral confluent spectral parameter $(\alpha, \beta) = (5 / 2, -1 / 2)$. -/
noncomputable def halfIntConfluentParam : ConfluentParam := { alpha := 5 / 2, beta := -1 / 2 }
/-- Linear rank-$2$ archimedean Whittaker envelope ground producer. -/
def linearWhittakerEnvelope2 : ConfluentWhittakerEnvelope 2 :=
  { kummerProfile := fun z ↦ 1 + z, rankWeight := fun j ↦ ((j : ℕ) : ℂ) + 1, quadDamping := 1 }
/-- Quadratic rank-$2$ archimedean Whittaker envelope ground producer. -/
def quadraticWhittakerEnvelope2 : ConfluentWhittakerEnvelope 2 :=
  { kummerProfile := fun z ↦ 2 + z ^ 2, rankWeight := fun j ↦ 3 - ((j : ℕ) : ℂ), quadDamping := 2 }
/-- Cubic rank-$3$ archimedean Whittaker envelope ground producer. -/
noncomputable def cubicWhittakerEnvelope3 : ConfluentWhittakerEnvelope 3 :=
  { kummerProfile := fun z ↦ 3 - z + z ^ 3
    rankWeight := fun j ↦ (((j : ℕ) + 1 : ℕ) : ℂ) ^ 2
    quadDamping := 1 / 2 }
/-- Positive definiteness and $\det = 3$ for `hermitianOffDiag2` and `offDiagTubePoint2`. -/
theorem isTubeDomainPoint_offDiagTubePoint2 :
    hermitianOffDiag2.PosDef ∧ hermitianOffDiag2.det = 3 ∧
      IsTubeDomainPoint offDiagTubePoint2 := by
  let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, Complex.I], ![0, 0]]
  have hdecomp : hermitianOffDiag2 = (1 : Matrix (Fin 2) (Fin 2) ℂ) + Lᴴ * L := by
    refine Matrix.ext (forall_fin2 (forall_fin2 ?_ ?_) (forall_fin2 ?_ ?_))
    · simp only [hermitianOffDiag2, L, Matrix.of_apply, Matrix.cons_val_zero, Matrix.add_apply,
        Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, conjTranspose_apply,
        RCLike.star_def, map_one]
      norm_num
    · simp only [hermitianOffDiag2, L, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.add_apply, Matrix.one_apply_ne zero_ne_one, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.isValue, conjTranspose_apply, RCLike.star_def, map_one, map_zero]
      ring
    · simp only [hermitianOffDiag2, L, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.add_apply, Matrix.one_apply_ne one_ne_zero, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.isValue, conjTranspose_apply, RCLike.star_def, Complex.conj_I, map_zero]
      ring
    · simp only [hermitianOffDiag2, L, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        conjTranspose_apply, RCLike.star_def, Complex.conj_I, map_zero]
      rw [show -Complex.I * Complex.I = -(Complex.I * Complex.I) by ring, Complex.I_mul_I]
      norm_num
  have hpd : hermitianOffDiag2.PosDef :=
    hdecomp ▸ Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self L)
  have hdet : hermitianOffDiag2.det = 3 := by
    rw [Matrix.det_fin_two]
    simp only [hermitianOffDiag2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show Complex.I * -Complex.I = -(Complex.I * Complex.I) by ring, Complex.I_mul_I]
    norm_num
  have hX : offDiagTubePoint2.horizPart.IsHermitian := by
    refine Matrix.ext (forall_fin2 (forall_fin2 ?_ ?_) (forall_fin2 ?_ ?_))
    · simp only [offDiagTubePoint2, conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        RCLike.star_def, map_one]
    · simp only [offDiagTubePoint2, conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.star_def, Complex.conj_I]
    · simp only [offDiagTubePoint2, conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.star_def, map_neg, Complex.conj_I, neg_neg]
    · simp only [offDiagTubePoint2, conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, RCLike.star_def, map_neg, map_ofNat]
  exact ⟨hpd, hdet, ⟨by omega, hX, hpd⟩⟩
/-- Positive definiteness and $\det = 15$ for `hermitianDiag2`, `IsTubeDomainPoint` for
`diagTubePoint2`, and indefiniteness of `indefiniteDiag2`. -/
theorem isTubeDomainPoint_diagTubePoint2 : hermitianDiag2.PosDef ∧ hermitianDiag2.det = 15 ∧
      indefiniteDiag2.IsHermitian ∧ ¬ indefiniteDiag2.PosSemidef ∧
      indefiniteDiag2.det = -2 ∧ IsTubeDomainPoint diagTubePoint2 := by
  have hpd : hermitianDiag2.PosDef := Matrix.PosDef.diagonal (forall_fin2
    ((RCLike.ofReal_pos (K := ℂ)).mpr (by norm_num : (0 : ℝ) < 3))
    ((RCLike.ofReal_pos (K := ℂ)).mpr (by norm_num : (0 : ℝ) < 5)))
  have hdetY : hermitianDiag2.det = 15 := by
    simp only [hermitianDiag2, Matrix.det_diagonal, Fin.prod_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hX_herm : indefiniteDiag2.IsHermitian := by
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ (funext (forall_fin2 ?_ ?_))
    · simp only [Pi.star_apply, Matrix.cons_val_zero, RCLike.star_def, map_one]
    · simp only [Pi.star_apply, Matrix.cons_val_one, Matrix.cons_val_zero, RCLike.star_def, map_neg,
        map_ofNat]
  have hdetX : indefiniteDiag2.det = -2 := by
    simp only [indefiniteDiag2, Matrix.det_diagonal, Fin.prod_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hnot_psd : ¬ indefiniteDiag2.PosSemidef := fun hpsd ↦ by
    have hre : (0 : ℝ) ≤ (-2 : ℂ).re := (Complex.nonneg_iff.mp (hdetX ▸ hpsd.det_nonneg)).1
    norm_num at hre
  exact ⟨hpd, hdetY, hX_herm, hnot_psd, hdetX, ⟨by omega, hX_herm, hpd⟩⟩
/-- Positive definiteness, $\det = 42$ for `hermitianDiag3`, and `IsTubeDomainPoint` for
`diagTubePoint3`. -/
theorem isTubeDomainPoint_diagTubePoint3 :
    hermitianDiag3.PosDef ∧ hermitianDiag3.det = 42 ∧ IsTubeDomainPoint diagTubePoint3 := by
  have hpd : hermitianDiag3.PosDef := Matrix.PosDef.diagonal (forall_fin3
    ((RCLike.ofReal_pos (K := ℂ)).mpr (by norm_num : (0 : ℝ) < 2))
    ((RCLike.ofReal_pos (K := ℂ)).mpr (by norm_num : (0 : ℝ) < 3))
    ((RCLike.ofReal_pos (K := ℂ)).mpr (by norm_num : (0 : ℝ) < 7)))
  have hdetY : hermitianDiag3.det = 42 := by
    simp only [hermitianDiag3, Matrix.det_diagonal, Fin.prod_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hX_herm : diagTubePoint3.horizPart.IsHermitian := by
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ (funext (forall_fin3 ?_ ?_ ?_))
    · simp only [Pi.star_apply, Matrix.cons_val_zero, RCLike.star_def, map_one]
    · simp only [Pi.star_apply, Matrix.cons_val_one, Matrix.cons_val_zero, RCLike.star_def, map_neg,
        map_ofNat]
    · simp only [Pi.star_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        RCLike.star_def, map_ofNat]
  exact ⟨hpd, hdetY, ⟨by omega, hX_herm, hpd⟩⟩
/-- Non-zero singular positive-semidefinite verification for `singularBoundary2` and
`singularBoundary3`, and regularity properties of the `ConfluentParam` producers. -/
theorem singularBoundary2_and_confluentParam_producers :
    IsSingularPosSemidef singularBoundary2 ∧ singularBoundary2 ≠ 0 ∧
      IsSingularPosSemidef singularBoundary3 ∧ singularBoundary3 ≠ 0 ∧
      IsHolomorphicParam holomorphicCritParam2 ∧ IsHolomorphicParam holomorphicCuspParam3 ∧
      IsRegularHermitianGamma 2 holomorphicCritParam2.alpha ∧
      IsRegularHermitianGamma 2 holomorphicCuspParam3.alpha ∧
      IsRegularHermitianGamma 3 holomorphicCuspParam3.alpha ∧
      IsRegularHermitianGamma 2 confluentMixedParam41.alpha ∧
      IsRegularHermitianGamma 2 halfIntConfluentParam.alpha ∧
      confluentMixedParam41.beta ≠ 0 ∧ halfIntConfluentParam.beta ≠ 0 := by
  have hpsd2 : singularBoundary2.PosSemidef := by
    rw [singularBoundary2, Matrix.posSemidef_diagonal_iff]
    exact forall_fin2 (Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩) (le_refl 0)
  have hdet2 : singularBoundary2.det = 0 := by
    simp only [singularBoundary2, Matrix.det_diagonal, Fin.prod_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero]
  have hne2 : singularBoundary2 ≠ 0 := fun h0 ↦ by
    have h00 : singularBoundary2 0 0 = 0 := by rw [h0, Matrix.zero_apply]
    simp only [singularBoundary2, Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h00
    norm_num at h00
  have hpsd3 : singularBoundary3.PosSemidef := by
    rw [singularBoundary3, Matrix.posSemidef_diagonal_iff]
    exact forall_fin3 (Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩)
      (Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩) (le_refl 0)
  have hdet3 : singularBoundary3.det = 0 := by
    simp only [singularBoundary3, Matrix.det_diagonal, Fin.prod_univ_three, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_zero]
  have hne3 : singularBoundary3 ≠ 0 := fun h0 ↦ by
    have h00 : singularBoundary3 0 0 = 0 := by rw [h0, Matrix.zero_apply]
    simp only [singularBoundary3, Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h00
    norm_num at h00
  refine ⟨⟨hpsd2, hdet2⟩, hne2, ⟨hpsd3, hdet3⟩, hne3, rfl, rfl, ?_, ?_, ?_, ?_, ?_,
    one_ne_zero, by norm_num [halfIntConfluentParam]⟩
  · exact isRegularHermitianGamma_of_re_gt (by norm_num [holomorphicCritParam2])
  · exact isRegularHermitianGamma_of_re_gt (by norm_num [holomorphicCuspParam3])
  · exact isRegularHermitianGamma_of_re_gt (by norm_num [holomorphicCuspParam3])
  · exact isRegularHermitianGamma_of_re_gt (by norm_num [confluentMixedParam41])
  · exact isRegularHermitianGamma_of_re_gt (by norm_num [halfIntConfluentParam])
/-- Sharpness counterexample (i): at $\beta = 1 \neq 0$ (`confluentMixedParam41`), the confluent
Whittaker evaluation does NOT vanish on the indefinite matrix `indefiniteDiag2`. -/
theorem confluentWhittakerEval_indefinite_ne_zero : ¬ indefiniteDiag2.PosSemidef ∧
      confluentWhittakerEval linearWhittakerEnvelope2 diagTubePoint2.imagPart
        indefiniteDiag2 confluentMixedParam41 ≠ 0 := by
  have hdiag := isTubeDomainPoint_diagTubePoint2
  refine ⟨hdiag.2.2.2.1, ?_⟩
  have hnot_pd : ¬ indefiniteDiag2.PosDef := fun hpd ↦ hdiag.2.2.2.1 hpd.posSemidef
  have hne_zero : indefiniteDiag2 ≠ 0 := fun h0 ↦ by
    have hdet : indefiniteDiag2.det = -2 := hdiag.2.2.2.2.1
    rw [h0, Matrix.det_zero] at hdet
    norm_num at hdet
  have hcone : coneWhittakerKernel diagTubePoint2.imagPart indefiniteDiag2
      confluentMixedParam41 = 0 := by
    simp only [coneWhittakerKernel, hnot_pd, hne_zero, false_and, ↓reduceIte, ite_self]
  have hreg5 : IsRegularHermitianGamma 2
      (confluentMixedParam41.alpha + confluentMixedParam41.beta) :=
    isRegularHermitianGamma_of_re_gt (by norm_num [confluentMixedParam41])
  have htr : (indefiniteDiag2 * diagTubePoint2.imagPart).trace = -7 := by
    simp only [indefiniteDiag2, diagTubePoint2, hermitianDiag2, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hY : diagTubePoint2.imagPart.PosDef := hdiag.1
  rw [confluentWhittakerEval, hcone, zero_add, confluentKummerTail]
  simp only [hY, hreg5, and_self, ↓reduceIte, htr]
  have hprof : linearWhittakerEnvelope2.kummerProfile (-7) +
      ∑ j : Fin 2, linearWhittakerEnvelope2.rankWeight j * (-7 : ℂ) ^ ((j : ℕ) + 1) = 85 := by
    simp only [linearWhittakerEnvelope2, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    norm_num
  have hy_ne : (((diagTubePoint2.imagPart.det).re : ℝ) : ℂ) ≠ 0 := by
    rw [diagTubePoint2, hdiag.2.1]
    norm_num
  rw [hprof]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (one_ne_zero : confluentMixedParam41.beta ≠ 0) (inv_ne_zero (hermitianGamma_ne_zero hreg5)))
    (fun h0 ↦ hy_ne ((Complex.cpow_eq_zero_iff _ _).mp h0).1)) (by norm_num : (85 : ℂ) ≠ 0))
    (Complex.exp_ne_zero _)
/-- Sharpness counterexample (ii): integer Hermitian poles at $(r, \alpha) \in \{(2, 1), (3, 1),
(3, 2)\}$ refute Hermitian gamma regularity. -/
theorem not_isRegularHermitianGamma_two_one_and_three_two :
    ¬ IsRegularHermitianGamma 2 1 ∧ ¬ IsRegularHermitianGamma 3 1 ∧
      ¬ IsRegularHermitianGamma 3 2 := by
  have h21 := (not_isRegularHermitianGamma_one_of_two_le (r := 2) (by omega)).1
  have h31 := (not_isRegularHermitianGamma_one_of_two_le (r := 3) (by omega)).1
  refine ⟨h21, h31, fun hreg ↦ ?_⟩
  have hne : (2 : ℂ) - (((⟨2, by omega⟩ : Fin 3) : ℕ) : ℂ) ≠ -((0 : ℕ) : ℂ) :=
    hreg ⟨2, by omega⟩ 0
  change (2 : ℂ) - ((2 : ℕ) : ℂ) ≠ -((0 : ℕ) : ℂ) at hne
  norm_num at hne
/-- Sharpness counterexample (iii): for `indefiniteDiag2`, $\mathrm{tr}(B Y) = -7 < 0$ against
`diagTubePoint2`, so $\exp(-2\pi t\,\mathrm{tr}(B Y)) \to +\infty$ and decay to $0$ fails. -/
theorem not_tendsto_indefinite_damping_zero : ¬ indefiniteDiag2.PosSemidef ∧
      hermitianTrace indefiniteDiag2 diagTubePoint2.imagPart = -7 ∧
      Filter.Tendsto
        (fun t : ℝ ↦ Real.exp (-2 * Real.pi * t *
          hermitianTrace indefiniteDiag2 diagTubePoint2.imagPart))
        Filter.atTop Filter.atTop ∧
      ¬ Filter.Tendsto
        (fun t : ℝ ↦ ‖tubeExpCharacter indefiniteDiag2 (tubeScale t diagTubePoint2)‖)
        Filter.atTop (nhds 0) := by
  have hdiag := isTubeDomainPoint_diagTubePoint2
  have htr : hermitianTrace indefiniteDiag2 diagTubePoint2.imagPart = -7 := by
    simp only [hermitianTrace, indefiniteDiag2, diagTubePoint2, hermitianDiag2,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hdiv : Filter.Tendsto
      (fun t : ℝ ↦ Real.exp (-2 * Real.pi * t *
        hermitianTrace indefiniteDiag2 diagTubePoint2.imagPart)) Filter.atTop Filter.atTop := by
    rw [htr, show (fun t : ℝ ↦ Real.exp (-2 * Real.pi * t * (-7))) =
      fun t : ℝ ↦ Real.exp ((14 * Real.pi) * t) from funext fun t ↦ congrArg Real.exp (by ring)]
    exact Real.tendsto_exp_atTop.comp
      (Filter.Tendsto.const_mul_atTop (mul_pos (by norm_num) Real.pi_pos) Filter.tendsto_id)
  refine ⟨hdiag.2.2.2.1, htr, hdiv, fun hlim0 ↦ not_tendsto_nhds_of_tendsto_atTop hdiv 0
    (hlim0.congr' ?_)⟩
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  rw [norm_tubeExpCharacter_eq (isTubeDomainPoint_tubeScale hdiag.2.2.2.2.2 ht) hdiag.2.2.1,
    imagPart_tubeScale, hermitianTrace_smul_real_right]
  congr 1
  ring
/-- Sharpness counterexample (iv): when $X$ is `nonHermitianSkew2`, $\mathrm{Im}(\mathrm{tr}(B X))
= 3 \neq 0$ against `hermitianDiag2`. -/
theorem nonHermitianSkew2_trace_im_ne_zero : ¬ nonHermitianSkew2.IsHermitian ∧
      ((hermitianDiag2 * nonHermitianSkew2).trace).im = 3 ∧
      ((hermitianDiag2 * nonHermitianSkew2).trace).im ≠ 0 := by
  have hnot : ¬ nonHermitianSkew2.IsHermitian := fun hherm ↦ by
    have h00 : (nonHermitianSkew2ᴴ) 0 0 = nonHermitianSkew2 0 0 := congrFun (congrFun hherm.eq 0) 0
    simp only [nonHermitianSkew2, conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      RCLike.star_def, Complex.conj_I] at h00
    have him := congrArg Complex.im h00
    simp only [Complex.neg_im, Complex.I_im] at him
    linarith
  have him3 : ((hermitianDiag2 * nonHermitianSkew2).trace).im = 3 := by
    simp only [hermitianDiag2, nonHermitianSkew2, Matrix.diagonal_mul, Matrix.trace,
      Matrix.diag_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    norm_num
  exact ⟨hnot, him3, him3 ▸ by norm_num⟩
/-- Sharpness counterexample (v) and ground evaluations for `quadraticWhittakerEnvelope2` and
`cubicWhittakerEnvelope3` across cusp and critical weights. -/
theorem envelope_producers_and_critical_boundary_sharpness :
    whittakerTubeMode linearWhittakerEnvelope2 diagTubePoint2 0 holomorphicCuspParam3 = 0 ∧
      whittakerTubeMode quadraticWhittakerEnvelope2 diagTubePoint2 0 holomorphicCritParam2 =
        8 * (Real.pi : ℂ) ^ 3 ∧
      whittakerTubeMode quadraticWhittakerEnvelope2 offDiagTubePoint2 hermitianOffDiag2
        holomorphicCuspParam3 ≠ 0 ∧
      whittakerTubeMode cubicWhittakerEnvelope3 diagTubePoint3 0 holomorphicCuspParam3 ≠ 0 := by
  have hZ2 : IsTubeDomainPoint diagTubePoint2 := isTubeDomainPoint_diagTubePoint2.2.2.2.2.2
  have hpd_off : hermitianOffDiag2.PosDef := isTubeDomainPoint_offDiagTubePoint2.1
  have hvanish :
      whittakerTubeMode linearWhittakerEnvelope2 diagTubePoint2 0 holomorphicCuspParam3 = 0 :=
    whittakerTubeMode_beta_zero_singular_of_re_gt linearWhittakerEnvelope2 hZ2
      (isSingularPosSemidef_zero (by omega)) (by norm_num [holomorphicCuspParam3])
  have hcrit2 := (whittakerTubeMode_critical_weight_zero_fourier quadraticWhittakerEnvelope2 hZ2).1
  have hval2 : whittakerTubeMode quadraticWhittakerEnvelope2 diagTubePoint2 0
      holomorphicCritParam2 = 8 * (Real.pi : ℂ) ^ 3 := by
    change whittakerTubeMode quadraticWhittakerEnvelope2 diagTubePoint2 0
      { alpha := 2, beta := 0 } = 8 * (Real.pi : ℂ) ^ 3
    rw [show ((2 : ℕ) : ℂ) = (2 : ℂ) by norm_num] at hcrit2
    rw [hcrit2, show (2 : ℂ) * (2 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
      hermitianGamma_two_two]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi_ne, two_ne_zero]
    ring
  have hpos_eval : whittakerTubeMode quadraticWhittakerEnvelope2 offDiagTubePoint2
      hermitianOffDiag2 holomorphicCuspParam3 ≠ 0 :=
    (whittakerTubeMode_beta_zero_ne_zero_iff_posDef (α := 3) quadraticWhittakerEnvelope2
      isTubeDomainPoint_offDiagTubePoint2.2.2 hpd_off.isHermitian (by norm_num)).mpr hpd_off
  have hc3 := (whittakerTubeMode_critical_weight_zero_fourier cubicWhittakerEnvelope3
    isTubeDomainPoint_diagTubePoint3.2.2).2
  have hcast3 : ({ alpha := ((3 : ℕ) : ℂ), beta := 0 } : ConfluentParam) =
      holomorphicCuspParam3 := ConfluentParam.ext (by norm_num [holomorphicCuspParam3]) rfl
  exact ⟨hvanish, hval2, hpos_eval, hcast3 ▸ hc3⟩

end Automorphic.ShimuraConfluentFunction
