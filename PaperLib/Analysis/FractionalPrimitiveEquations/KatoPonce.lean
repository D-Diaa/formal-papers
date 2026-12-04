module

public import PaperLib.Analysis.FractionalPrimitiveEquations.PeriodicMultiplier

/-!
# Admissible Kato–Ponce Exponents and Periodic Harmonic-Analytic Predicates

Class-scoped periodic harmonic-analytic predicates and admissible Kato–Ponce Hölder exponent tuples
on the one-dimensional unit torus $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`) with
normalized Haar probability measure: M. Riesz periodic Hilbert transform $L^p(\mathbb{T})$
boundedness, `IsKatoPonceExponents` with `ENNReal.HolderTriple` characterization, factor-swap
symmetry, concrete admissible families, and endpoint exclusions, plus domain-guarded periodic
Kato–Ponce fractional Leibniz, Brezis–Mironescu fractional Gagliardo–Nirenberg interpolation, and
critical fractional Sobolev embedding predicates.

## Main declarations

- `PeriodicHilbertLpBoundednessOn`, `PeriodicHilbertLpBoundedness`,
  `PeriodicHilbertLpBoundedness.mono`: domain-guarded M. Riesz $L^p(\mathbb{T})$ boundedness of the
  periodic Hilbert transform $\mathcal{H}$.
- `IsKatoPonceExponents`, `IsKatoPonceExponents.holderTriple_first`,
  `IsKatoPonceExponents.holderTriple_second`, `IsKatoPonceExponents.of_holderTriple`,
  `isKatoPonceExponents_iff_holderTriple`, `IsKatoPonceExponents.symm`: admissible Kato–Ponce
  exponent tuples $(r, p_1, q_1, p_2, q_2) \in [0, \infty]^5$ and their Hölder-triple algebra.
- `instIsKatoPonceExponentsTwoTop`, `instIsKatoPonceExponentsTwoFour`,
  `isKatoPonceExponents_two_top_two`, `isKatoPonceExponents_two_top_of_gt_two`,
  `isKatoPonceExponents_sub_two_symm`, `not_isKatoPonceExponents_one_target`,
  `not_isKatoPonceExponents_one_left`, `not_isKatoPonceExponents_two_two_top`: admissible families
  and sharp endpoint exclusions for `IsKatoPonceExponents`.
- `PeriodicKatoPonceLeibnizAt`, `PeriodicKatoPonceLeibniz`,
  `PeriodicKatoPonceLeibniz.periodicKatoPonceLeibnizAt`, `PeriodicKatoPonceLeibniz.mono`:
  domain-guarded periodic Kato–Ponce fractional Leibniz property.
- `PeriodicFractionalGNAt`, `PeriodicFractionalGagliardoNirenberg`,
  `PeriodicFractionalGagliardoNirenberg.mono`: domain-guarded Brezis–Mironescu periodic fractional
  Gagliardo–Nirenberg interpolation property.
- `PeriodicFractionalSobolevEmbeddingAt`, `PeriodicFractionalSobolevEmbedding`,
  `PeriodicFractionalSobolevEmbedding.mono`: domain-guarded critical periodic fractional Sobolev
  embedding on zero-mean profiles.
-/

@[expose] public section

section HarmonicPredicates

namespace FractionalPrimitiveEquations

open MeasureTheory
open scoped ENNReal

/-- Class-scoped domain-guarded $L^p(\mathbb{T})$ boundedness of the periodic Hilbert transform
$\mathcal{H}$ at exponent $p \in [0, \infty]$ on $\mathcal{F} \subseteq (\mathbb{T} \to \mathbb{R})$
for profiles in $\mathcal{D}(\mathcal{H}) \cap L^p(\mathbb{T})$. -/
def PeriodicHilbertLpBoundednessOn (ℱ : Set (UnitAddCircle → ℝ)) (p : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f ∈ ℱ, MemCircleMultiplierDomain hilbertTransformSymbol f →
    MemLp f p volume →
    MemLp (circleHilbertTransform f) p volume ∧
      lpNorm (circleHilbertTransform f) p volume ≤ C * lpNorm f p volume

/-- Unfolding characterization of `PeriodicHilbertLpBoundednessOn`. -/
@[simp, grind =] lemma periodicHilbertLpBoundednessOn_iff (ℱ : Set (UnitAddCircle → ℝ))
    (p : ℝ≥0∞) : PeriodicHilbertLpBoundednessOn ℱ p ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f ∈ ℱ, MemCircleMultiplierDomain hilbertTransformSymbol f →
        MemLp f p volume →
        MemLp (circleHilbertTransform f) p volume ∧
          lpNorm (circleHilbertTransform f) p volume ≤ C * lpNorm f p volume := Iff.rfl

/-- Reflexive-range M. Riesz periodic Hilbert transform $L^p(\mathbb{T})$ boundedness on a profile
class $\mathcal{F} \subseteq (\mathbb{T} \to \mathbb{R})$: `PeriodicHilbertLpBoundednessOn ℱ p`
holds for every $p \in [0, \infty]$ with $1 < p < \infty$. -/
def PeriodicHilbertLpBoundedness (ℱ : Set (UnitAddCircle → ℝ)) : Prop :=
  ∀ p : ℝ≥0∞, 1 < p → p < ∞ → PeriodicHilbertLpBoundednessOn ℱ p

/-- Unfolding characterization of `PeriodicHilbertLpBoundedness`. -/
@[simp, grind =] lemma periodicHilbertLpBoundedness_iff (ℱ : Set (UnitAddCircle → ℝ)) :
    PeriodicHilbertLpBoundedness ℱ ↔
      ∀ p : ℝ≥0∞, 1 < p → p < ∞ → PeriodicHilbertLpBoundednessOn ℱ p := Iff.rfl

/-- Monotonicity of `PeriodicHilbertLpBoundedness` under $\mathcal{F}_1 \subseteq \mathcal{F}_2$. -/
theorem PeriodicHilbertLpBoundedness.mono {ℱ₁ ℱ₂ : Set (UnitAddCircle → ℝ)}
    (hsub : ℱ₁ ⊆ ℱ₂) (h : PeriodicHilbertLpBoundedness ℱ₂) :
    PeriodicHilbertLpBoundedness ℱ₁ := fun p hp1 hptop ↦
  let ⟨C, hC, hbd⟩ := h p hp1 hptop
  ⟨C, hC, fun f hf hdom hmem ↦ hbd f (hsub hf) hdom hmem⟩

/-- Mixin predicate class asserting that $(r, p_1, q_1, p_2, q_2) \in [0, \infty]^5$ is an
admissible Hölder exponent tuple for the one-dimensional periodic Kato–Ponce fractional Leibniz
rule: $r^{-1} = p_1^{-1} + q_1^{-1} = p_2^{-1} + q_2^{-1}$ with $r, q_1, p_2 \in (1, \infty)$ and
$p_1, q_2 \in [1, \infty]$. -/
class IsKatoPonceExponents (r p₁ q₁ p₂ q₂ : ℝ≥0∞) : Prop where
  /-- Strict reflexivity lower bound $1 < r$ on the target integrability exponent. -/
  one_lt_target : 1 < r
  /-- Finiteness $r < \infty$ of the target integrability exponent. -/
  target_lt_top : r < ∞
  /-- Lower bound $1 \le p_1$ on the first factor integrability exponent. -/
  one_le_first_left : 1 ≤ p₁
  /-- Strict reflexivity lower bound $1 < q_1$ on the first fractional-derivative exponent. -/
  one_lt_first_right : 1 < q₁
  /-- Finiteness $q_1 < \infty$ of the first fractional-derivative exponent. -/
  first_right_lt_top : q₁ < ∞
  /-- Strict reflexivity lower bound $1 < p_2$ on the second fractional-derivative exponent. -/
  one_lt_second_left : 1 < p₂
  /-- Finiteness $p_2 < \infty$ of the second fractional-derivative exponent. -/
  second_left_lt_top : p₂ < ∞
  /-- Lower bound $1 \le q_2$ on the second factor integrability exponent. -/
  one_le_second_right : 1 ≤ q₂
  /-- First Hölder reciprocal relation $r^{-1} = p_1^{-1} + q_1^{-1}$. -/
  inv_eq_first : r⁻¹ = p₁⁻¹ + q₁⁻¹
  /-- Second Hölder reciprocal relation $r^{-1} = p_2^{-1} + q_2^{-1}$. -/
  inv_eq_second : r⁻¹ = p₂⁻¹ + q₂⁻¹

/-- Unfolding characterization of `IsKatoPonceExponents`. -/
@[simp, grind =] lemma isKatoPonceExponents_iff (r p₁ q₁ p₂ q₂ : ℝ≥0∞) :
    IsKatoPonceExponents r p₁ q₁ p₂ q₂ ↔
      1 < r ∧ r < ∞ ∧ 1 ≤ p₁ ∧ 1 < q₁ ∧ q₁ < ∞ ∧ 1 < p₂ ∧ p₂ < ∞ ∧ 1 ≤ q₂ ∧
        r⁻¹ = p₁⁻¹ + q₁⁻¹ ∧ r⁻¹ = p₂⁻¹ + q₂⁻¹ :=
  ⟨fun h ↦ ⟨h.one_lt_target, h.target_lt_top, h.one_le_first_left, h.one_lt_first_right,
    h.first_right_lt_top, h.one_lt_second_left, h.second_left_lt_top, h.one_le_second_right,
    h.inv_eq_first, h.inv_eq_second⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

/-- First `ENNReal.HolderTriple` projection $p_1^{-1} + q_1^{-1} = r^{-1}$ from
`IsKatoPonceExponents`. -/
theorem IsKatoPonceExponents.holderTriple_first {r p₁ q₁ p₂ q₂ : ℝ≥0∞}
    [IsKatoPonceExponents r p₁ q₁ p₂ q₂] : ENNReal.HolderTriple p₁ q₁ r :=
  ⟨(IsKatoPonceExponents.inv_eq_first (p₂ := p₂) (q₂ := q₂)).symm⟩

/-- Second `ENNReal.HolderTriple` projection $p_2^{-1} + q_2^{-1} = r^{-1}$ from
`IsKatoPonceExponents`. -/
theorem IsKatoPonceExponents.holderTriple_second {r p₁ q₁ p₂ q₂ : ℝ≥0∞}
    [IsKatoPonceExponents r p₁ q₁ p₂ q₂] : ENNReal.HolderTriple p₂ q₂ r :=
  ⟨(IsKatoPonceExponents.inv_eq_second (p₁ := p₁) (q₁ := q₁)).symm⟩

/-- Constructor for `IsKatoPonceExponents` from `ENNReal.HolderTriple` instances on $(p_1, q_1, r)$
and $(p_2, q_2, r)$ together with reflexivity and finiteness bounds. -/
theorem IsKatoPonceExponents.of_holderTriple {r p₁ q₁ p₂ q₂ : ℝ≥0∞}
    [ENNReal.HolderTriple p₁ q₁ r] [ENNReal.HolderTriple p₂ q₂ r]
    (hr₁ : 1 < r) (hr₂ : r < ∞) (hp₁ : 1 ≤ p₁) (hq₁ : 1 < q₁) (hq₁_top : q₁ < ∞)
    (hp₂ : 1 < p₂) (hp₂_top : p₂ < ∞) (hq₂ : 1 ≤ q₂) :
    IsKatoPonceExponents r p₁ q₁ p₂ q₂ :=
  ⟨hr₁, hr₂, hp₁, hq₁, hq₁_top, hp₂, hp₂_top, hq₂,
    ENNReal.HolderTriple.inv_eq p₁ q₁ r, ENNReal.HolderTriple.inv_eq p₂ q₂ r⟩

/-- Equivalence of `IsKatoPonceExponents` with reflexivity and finiteness bounds paired with
`ENNReal.HolderTriple` on $(p_1, q_1, r)$ and $(p_2, q_2, r)$. -/
theorem isKatoPonceExponents_iff_holderTriple (r p₁ q₁ p₂ q₂ : ℝ≥0∞) :
    IsKatoPonceExponents r p₁ q₁ p₂ q₂ ↔
      1 < r ∧ r < ∞ ∧ 1 ≤ p₁ ∧ 1 < q₁ ∧ q₁ < ∞ ∧ 1 < p₂ ∧ p₂ < ∞ ∧ 1 ≤ q₂ ∧
        ENNReal.HolderTriple p₁ q₁ r ∧ ENNReal.HolderTriple p₂ q₂ r := by
  rw [isKatoPonceExponents_iff, ENNReal.holderTriple_iff, ENNReal.holderTriple_iff,
    eq_comm (a := p₁⁻¹ + q₁⁻¹), eq_comm (a := p₂⁻¹ + q₂⁻¹)]

/-- Factor-swap symmetry of `IsKatoPonceExponents`: exchanging $(p_1, q_1)$ with $(q_2, p_2)$
preserves Kato–Ponce exponent admissibility. -/
theorem IsKatoPonceExponents.symm {r p₁ q₁ p₂ q₂ : ℝ≥0∞}
    [IsKatoPonceExponents r p₁ q₁ p₂ q₂] : IsKatoPonceExponents r q₂ p₂ q₁ p₁ :=
  ⟨IsKatoPonceExponents.one_lt_target (p₁ := p₁) (q₁ := q₁) (p₂ := p₂) (q₂ := q₂),
    IsKatoPonceExponents.target_lt_top (p₁ := p₁) (q₁ := q₁) (p₂ := p₂) (q₂ := q₂),
    IsKatoPonceExponents.one_le_second_right (r := r) (p₁ := p₁) (q₁ := q₁) (p₂ := p₂),
    IsKatoPonceExponents.one_lt_second_left (r := r) (p₁ := p₁) (q₁ := q₁) (q₂ := q₂),
    IsKatoPonceExponents.second_left_lt_top (r := r) (p₁ := p₁) (q₁ := q₁) (q₂ := q₂),
    IsKatoPonceExponents.one_lt_first_right (r := r) (p₁ := p₁) (p₂ := p₂) (q₂ := q₂),
    IsKatoPonceExponents.first_right_lt_top (r := r) (p₁ := p₁) (p₂ := p₂) (q₂ := q₂),
    IsKatoPonceExponents.one_le_first_left (r := r) (q₁ := q₁) (p₂ := p₂) (q₂ := q₂),
    (add_comm p₂⁻¹ q₂⁻¹) ▸ IsKatoPonceExponents.inv_eq_second (p₁ := p₁) (q₁ := q₁),
    (add_comm p₁⁻¹ q₁⁻¹) ▸ IsKatoPonceExponents.inv_eq_first (p₂ := p₂) (q₂ := q₂)⟩

/-- Endpoint $L^\infty$–$L^2$ Kato–Ponce admissibility instance for $(2, \infty, 2, 2, \infty)$. -/
instance instIsKatoPonceExponentsTwoTop : IsKatoPonceExponents 2 ∞ 2 2 ∞ :=
  IsKatoPonceExponents.of_holderTriple (by norm_num) ENNReal.ofNat_lt_top le_top
    (by norm_num) ENNReal.ofNat_lt_top (by norm_num) ENNReal.ofNat_lt_top le_top

/-- Interior finite-exponent Kato–Ponce admissibility instance for $(2, 4, 4, 4, 4)$. -/
instance instIsKatoPonceExponentsTwoFour : IsKatoPonceExponents 2 4 4 4 4 := by
  rw [isKatoPonceExponents_iff]
  have h4 : (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ := by
    have h4eq : (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
      norm_num
    rw [h4eq, ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
      one_mul]
  exact ⟨by norm_num, ENNReal.ofNat_lt_top, by norm_num, by norm_num, ENNReal.ofNat_lt_top,
    by norm_num, ENNReal.ofNat_lt_top, by norm_num, h4, h4⟩

/-- Admissibility of the endpoint Kato–Ponce exponent tuple $(2, \infty, 2, 2, \infty)$. -/
theorem isKatoPonceExponents_two_top_two : IsKatoPonceExponents 2 ∞ 2 2 ∞ :=
  inferInstance

/-- Admissibility of the asymmetric Kato–Ponce exponent tuple
$(2, \infty, 2, \mathrm{ofReal}(2p/(p - 2)), \mathrm{ofReal}(p))$ for every $p > 2$. -/
theorem isKatoPonceExponents_two_top_of_gt_two {p : ℝ} (hp : 2 < p) :
    IsKatoPonceExponents 2 ∞ 2 (ENNReal.ofReal (2 * p / (p - 2))) (ENNReal.ofReal p) := by
  have hp_pos : 0 < p := by linarith
  have hp2_pos : 0 < p - 2 := by linarith
  have hq_gt_one : 1 < 2 * p / (p - 2) := by rw [one_lt_div hp2_pos]; linarith
  have hq_pos : 0 < 2 * p / (p - 2) := by positivity
  rw [isKatoPonceExponents_iff]
  refine ⟨by norm_num, ENNReal.ofNat_lt_top, le_top, by norm_num, ENNReal.ofNat_lt_top,
    ENNReal.one_lt_ofReal.mpr hq_gt_one, ENNReal.ofReal_lt_top,
    ENNReal.one_le_ofReal.mpr (by linarith), by simp, ?_⟩
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [h2, ← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_inv_of_pos hp_pos,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; field_simp [hp_pos.ne', hp2_pos.ne']; ring

/-- Admissibility of the sub-$L^2$ target Kato–Ponce exponent tuple
$(\mathrm{ofReal}(r), \mathrm{ofReal}(2r/(2 - r)), 2, 2, \mathrm{ofReal}(2r/(2 - r)))$ for every
$1 < r < 2$. -/
theorem isKatoPonceExponents_sub_two_symm {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) :
    IsKatoPonceExponents (ENNReal.ofReal r) (ENNReal.ofReal (2 * r / (2 - r))) 2 2
      (ENNReal.ofReal (2 * r / (2 - r))) := by
  have hr_pos : 0 < r := by linarith
  have h2r_pos : 0 < 2 - r := by linarith
  have hq_gt_one : 1 < 2 * r / (2 - r) := by rw [one_lt_div h2r_pos]; linarith
  have hq_pos : 0 < 2 * r / (2 - r) := by positivity
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hrec : (ENNReal.ofReal r)⁻¹ =
      (ENNReal.ofReal (2 * r / (2 - r)))⁻¹ + (2 : ℝ≥0∞)⁻¹ := by
    rw [h2, ← ENNReal.ofReal_inv_of_pos hr_pos, ← ENNReal.ofReal_inv_of_pos hq_pos,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; field_simp [hr_pos.ne', h2r_pos.ne']; ring
  rw [isKatoPonceExponents_iff]
  exact ⟨ENNReal.one_lt_ofReal.mpr hr1, ENNReal.ofReal_lt_top,
    ENNReal.one_le_ofReal.mpr hq_gt_one.le, by norm_num, ENNReal.ofNat_lt_top,
    by norm_num, ENNReal.ofNat_lt_top, ENNReal.one_le_ofReal.mpr hq_gt_one.le, hrec,
    (add_comm (2 : ℝ≥0∞)⁻¹ _) ▸ hrec⟩

/-- Non-admissibility at endpoint target exponent $r = 1$: no tuple $(1, p_1, q_1, p_2, q_2)$
satisfies `IsKatoPonceExponents` since $1 < r$ fails. -/
theorem not_isKatoPonceExponents_one_target (p₁ q₁ p₂ q₂ : ℝ≥0∞) :
    ¬ IsKatoPonceExponents 1 p₁ q₁ p₂ q₂ := by
  simp [isKatoPonceExponents_iff]

/-- Concrete endpoint non-admissibility witness $(1, 2, 2, 2, 2)$ for `IsKatoPonceExponents`. -/
theorem not_isKatoPonceExponents_one_left : ¬ IsKatoPonceExponents 1 2 2 2 2 :=
  not_isKatoPonceExponents_one_target 2 2 2 2

/-- Non-admissibility of $(2, 2, \infty, \infty, 2)$: although both Hölder reciprocal identities
$2^{-1} = 2^{-1} + \infty^{-1} = \infty^{-1} + 2^{-1}$ hold, placing the fractional derivatives in
$L^\infty$ violates $q_1 < \infty$ and $p_2 < \infty$. -/
theorem not_isKatoPonceExponents_two_two_top : ¬ IsKatoPonceExponents 2 2 ∞ ∞ 2 := by
  simp [isKatoPonceExponents_iff]

/-- Fixed-parameter domain-guarded periodic Kato–Ponce fractional Leibniz property on a profile
class $\mathcal{F} \subseteq (\mathbb{T} \to \mathbb{R})$ at differentiability order $s \in
\mathbb{R}$ and exponents $(r, p_1, q_1, p_2, q_2) \in [0, \infty]^5$ for $f, g \in \mathcal{F}$
with $f \in L^{p_1}(\mathbb{T}) \cap \mathcal{D}(\Lambda_h^s)$, $g \in L^{q_2}(\mathbb{T}) \cap
\mathcal{D}(\Lambda_h^s)$, $\Lambda_h^s g \in L^{q_1}(\mathbb{T})$, $\Lambda_h^s f \in
L^{p_2}(\mathbb{T})$, and $f g \in \mathcal{D}(\Lambda_h^s)$. -/
def PeriodicKatoPonceLeibnizAt (ℱ : Set (UnitAddCircle → ℝ)) (s : ℝ)
    (r p₁ q₁ p₂ q₂ : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f ∈ ℱ, ∀ g ∈ ℱ,
    MemLp f p₁ volume →
    MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) f →
    MemLp g q₂ volume →
    MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) g →
    MemLp (circleFracLaplacian s g) q₁ volume →
    MemLp (circleFracLaplacian s f) p₂ volume →
    MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) (f * g) →
    MemLp (circleFracLaplacian s (f * g)) r volume ∧
      lpNorm (circleFracLaplacian s (f * g)) r volume ≤
        C * (lpNorm f p₁ volume * lpNorm (circleFracLaplacian s g) q₁ volume +
          lpNorm (circleFracLaplacian s f) p₂ volume * lpNorm g q₂ volume)

/-- Unfolding characterization of `PeriodicKatoPonceLeibnizAt`. -/
@[simp, grind =] lemma periodicKatoPonceLeibnizAt_iff (ℱ : Set (UnitAddCircle → ℝ)) (s : ℝ)
    (r p₁ q₁ p₂ q₂ : ℝ≥0∞) : PeriodicKatoPonceLeibnizAt ℱ s r p₁ q₁ p₂ q₂ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f ∈ ℱ, ∀ g ∈ ℱ,
        MemLp f p₁ volume →
        MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) f →
        MemLp g q₂ volume →
        MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) g →
        MemLp (circleFracLaplacian s g) q₁ volume →
        MemLp (circleFracLaplacian s f) p₂ volume →
        MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol s k : ℂ)) (f * g) →
        MemLp (circleFracLaplacian s (f * g)) r volume ∧
          lpNorm (circleFracLaplacian s (f * g)) r volume ≤
            C * (lpNorm f p₁ volume * lpNorm (circleFracLaplacian s g) q₁ volume +
              lpNorm (circleFracLaplacian s f) p₂ volume * lpNorm g q₂ volume) := Iff.rfl

/-- Periodic Kato–Ponce fractional Leibniz property on $\mathcal{F} \subseteq (\mathbb{T} \to
\mathbb{R})$: `PeriodicKatoPonceLeibnizAt` holds for every order $s > 0$ and every admissible
exponent tuple $(r, p_1, q_1, p_2, q_2)$ satisfying `IsKatoPonceExponents`. -/
def PeriodicKatoPonceLeibniz (ℱ : Set (UnitAddCircle → ℝ)) : Prop :=
  ∀ (s : ℝ) (r p₁ q₁ p₂ q₂ : ℝ≥0∞) [IsKatoPonceExponents r p₁ q₁ p₂ q₂],
    0 < s → PeriodicKatoPonceLeibnizAt ℱ s r p₁ q₁ p₂ q₂

/-- Unfolding characterization of `PeriodicKatoPonceLeibniz`. -/
@[simp, grind =] lemma periodicKatoPonceLeibniz_iff (ℱ : Set (UnitAddCircle → ℝ)) :
    PeriodicKatoPonceLeibniz ℱ ↔
      ∀ (s : ℝ) (r p₁ q₁ p₂ q₂ : ℝ≥0∞) [IsKatoPonceExponents r p₁ q₁ p₂ q₂],
        0 < s → PeriodicKatoPonceLeibnizAt ℱ s r p₁ q₁ p₂ q₂ := Iff.rfl

/-- Specialization of `PeriodicKatoPonceLeibniz` at fixed order $s > 0$ and admissible exponents
`[IsKatoPonceExponents r p₁ q₁ p₂ q₂]`. -/
lemma PeriodicKatoPonceLeibniz.periodicKatoPonceLeibnizAt {ℱ : Set (UnitAddCircle → ℝ)}
    (h : PeriodicKatoPonceLeibniz ℱ) {s : ℝ} {r p₁ q₁ p₂ q₂ : ℝ≥0∞}
    [IsKatoPonceExponents r p₁ q₁ p₂ q₂] (hs : 0 < s) :
    PeriodicKatoPonceLeibnizAt ℱ s r p₁ q₁ p₂ q₂ :=
  h s r p₁ q₁ p₂ q₂ hs

/-- Monotonicity of `PeriodicKatoPonceLeibniz` under $\mathcal{F}_1 \subseteq \mathcal{F}_2$. -/
theorem PeriodicKatoPonceLeibniz.mono {ℱ₁ ℱ₂ : Set (UnitAddCircle → ℝ)}
    (hsub : ℱ₁ ⊆ ℱ₂) (h : PeriodicKatoPonceLeibniz ℱ₂) :
    PeriodicKatoPonceLeibniz ℱ₁ := fun s r p₁ q₁ p₂ q₂ _ hs ↦
  let ⟨C, hC, hbd⟩ := h s r p₁ q₁ p₂ q₂ hs
  ⟨C, hC, fun f hf g hg hfp₁ hdomf hgq₂ hdomg hLgq₁ hLfp₂ hdomfg ↦
    hbd f (hsub hf) g (hsub hg) hfp₁ hdomf hgq₂ hdomg hLgq₁ hLfp₂ hdomfg⟩

/-- Fixed-parameter domain-guarded periodic fractional Gagliardo–Nirenberg interpolation property on
$\mathcal{F} \subseteq (\mathbb{T} \to \mathbb{R})$ at orders $(j, m) \in \mathbb{R}^2$ and
exponent $p \in [0, \infty]$ for $\omega \in \mathcal{F} \cap L^\infty(\mathbb{T}) \cap
\mathcal{D}(\Lambda_h^m) \cap \mathcal{D}(\Lambda_h^j)$. -/
def PeriodicFractionalGNAt (ℱ : Set (UnitAddCircle → ℝ)) (j m : ℝ) (p : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ω ∈ ℱ,
    MemLp ω ∞ volume →
    MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol m k : ℂ)) ω →
    MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol j k : ℂ)) ω →
    MemLp (circleFracLaplacian j ω) p volume ∧
      lpNorm (circleFracLaplacian j ω) p volume ≤
        C * lpNorm ω ∞ volume ^ (1 - j / m) *
          lpNorm (circleFracLaplacian m ω) 2 volume ^ (j / m)

/-- Unfolding characterization of `PeriodicFractionalGNAt`. -/
@[simp, grind =] lemma periodicFractionalGNAt_iff (ℱ : Set (UnitAddCircle → ℝ)) (j m : ℝ)
    (p : ℝ≥0∞) : PeriodicFractionalGNAt ℱ j m p ↔
      ∃ C : ℝ, 0 < C ∧ ∀ ω ∈ ℱ,
        MemLp ω ∞ volume →
        MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol m k : ℂ)) ω →
        MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol j k : ℂ)) ω →
        MemLp (circleFracLaplacian j ω) p volume ∧
          lpNorm (circleFracLaplacian j ω) p volume ≤
            C * lpNorm ω ∞ volume ^ (1 - j / m) *
              lpNorm (circleFracLaplacian m ω) 2 volume ^ (j / m) := Iff.rfl

/-- Brezis–Mironescu periodic fractional Gagliardo–Nirenberg interpolation property on
$\mathcal{F} \subseteq (\mathbb{T} \to \mathbb{R})$: for all $0 \le j < m$, setting $p = \infty$
for $j = 0$ and $p = \mathrm{ofReal}(2m/j)$ for $j > 0$, `PeriodicFractionalGNAt ℱ j m p` holds. -/
def PeriodicFractionalGagliardoNirenberg (ℱ : Set (UnitAddCircle → ℝ)) : Prop :=
  ∀ j m : ℝ, 0 ≤ j → j < m →
    PeriodicFractionalGNAt ℱ j m (if j = 0 then ∞ else ENNReal.ofReal (2 * m / j))

/-- Unfolding characterization of `PeriodicFractionalGagliardoNirenberg`. -/
@[simp, grind =] lemma periodicFractionalGagliardoNirenberg_iff (ℱ : Set (UnitAddCircle → ℝ)) :
    PeriodicFractionalGagliardoNirenberg ℱ ↔
      ∀ j m : ℝ, 0 ≤ j → j < m →
        PeriodicFractionalGNAt ℱ j m (if j = 0 then ∞ else ENNReal.ofReal (2 * m / j)) := Iff.rfl

/-- Monotonicity of `PeriodicFractionalGagliardoNirenberg` under restricting the profile class
$\mathcal{F}_1 \subseteq \mathcal{F}_2$. -/
theorem PeriodicFractionalGagliardoNirenberg.mono {ℱ₁ ℱ₂ : Set (UnitAddCircle → ℝ)}
    (hsub : ℱ₁ ⊆ ℱ₂) (h : PeriodicFractionalGagliardoNirenberg ℱ₂) :
    PeriodicFractionalGagliardoNirenberg ℱ₁ := fun j m hj hjm ↦
  let ⟨C, hC, hbd⟩ := h j m hj hjm
  ⟨C, hC, fun ω hω htop hdom_m hdom_j ↦ hbd ω (hsub hω) htop hdom_m hdom_j⟩

/-- Fixed-exponent domain-guarded critical periodic fractional Sobolev embedding on zero-mean
profiles in $\mathcal{F} \subseteq (\mathbb{T} \to \mathbb{R})$ at real exponent $q \in \mathbb{R}$:
every $f \in \mathcal{F}$ with $\int_{\mathbb{T}} f(x)\,dx = 0$, $f \in L^2(\mathbb{T})$, and
$f \in \mathcal{D}(\Lambda_h^{1/2 - 1/q})$ satisfies $f \in L^q(\mathbb{T})$ and
$\|f\|_{L^q(\mathbb{T})} \le C\,\|\Lambda_h^{1/2 - 1/q} f\|_{L^2(\mathbb{T})}$. -/
def PeriodicFractionalSobolevEmbeddingAt (ℱ : Set (UnitAddCircle → ℝ)) (q : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f ∈ ℱ, (∫ x : UnitAddCircle, f x) = 0 → MemLp f 2 volume →
    MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol (1 / 2 - 1 / q) k : ℂ)) f →
    MemLp f (ENNReal.ofReal q) volume ∧
      lpNorm f (ENNReal.ofReal q) volume ≤
        C * lpNorm (circleFracLaplacian (1 / 2 - 1 / q) f) 2 volume

/-- Unfolding characterization of `PeriodicFractionalSobolevEmbeddingAt`. -/
@[simp, grind =] lemma periodicFractionalSobolevEmbeddingAt_iff (ℱ : Set (UnitAddCircle → ℝ))
    (q : ℝ) : PeriodicFractionalSobolevEmbeddingAt ℱ q ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f ∈ ℱ, (∫ x : UnitAddCircle, f x) = 0 → MemLp f 2 volume →
        MemCircleMultiplierDomain (fun k ↦ (fracLaplacianSymbol (1 / 2 - 1 / q) k : ℂ)) f →
        MemLp f (ENNReal.ofReal q) volume ∧
          lpNorm f (ENNReal.ofReal q) volume ≤
            C * lpNorm (circleFracLaplacian (1 / 2 - 1 / q) f) 2 volume := Iff.rfl

/-- Critical periodic fractional Sobolev embedding property on
$\mathcal{F} \subseteq (\mathbb{T} \to \mathbb{R})$: `PeriodicFractionalSobolevEmbeddingAt ℱ q`
holds for every real exponent $q \ge 2$. -/
def PeriodicFractionalSobolevEmbedding (ℱ : Set (UnitAddCircle → ℝ)) : Prop :=
  ∀ q : ℝ, 2 ≤ q → PeriodicFractionalSobolevEmbeddingAt ℱ q

/-- Unfolding characterization of `PeriodicFractionalSobolevEmbedding`. -/
@[simp, grind =] lemma periodicFractionalSobolevEmbedding_iff (ℱ : Set (UnitAddCircle → ℝ)) :
    PeriodicFractionalSobolevEmbedding ℱ ↔
      ∀ q : ℝ, 2 ≤ q → PeriodicFractionalSobolevEmbeddingAt ℱ q := Iff.rfl

/-- Monotonicity of `PeriodicFractionalSobolevEmbedding` under restricting the profile class
$\mathcal{F}_1 \subseteq \mathcal{F}_2$. -/
theorem PeriodicFractionalSobolevEmbedding.mono {ℱ₁ ℱ₂ : Set (UnitAddCircle → ℝ)}
    (hsub : ℱ₁ ⊆ ℱ₂) (h : PeriodicFractionalSobolevEmbedding ℱ₂) :
    PeriodicFractionalSobolevEmbedding ℱ₁ := fun q hq ↦
  let ⟨C, hC, hbd⟩ := h q hq
  ⟨C, hC, fun f hf hmean h2 hdom ↦ hbd f (hsub hf) hmean h2 hdom⟩

end FractionalPrimitiveEquations

end HarmonicPredicates
