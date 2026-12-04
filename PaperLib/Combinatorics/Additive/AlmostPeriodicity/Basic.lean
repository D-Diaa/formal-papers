module

public import PaperLib.Analysis.Fourier.WienerNorm
public import PaperLib.Combinatorics.Additive.Bohr

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Expectation-Normalized Functions, Convolutions, $L^p$ Norms, and Fourier Bridges

This module builds the core analytical toolkit on a finite additive abelian group $G$ for
almost-periodicity, Croot–Sisask, Sanders' quasi-polynomial Bogolyubov lemma, and Kelley–Meka:
probability-normalized subset measures and indicators, expectation inner products, translations,
supremum norms, expectation-normalized convolutions and difference convolutions, iterated
convolutions from the normalized Dirac measure, unweighted and weighted $L^p$ norms with Hölder
and Young-type convexity bounds, and exact bridges to `AddChar.fourierTransform`.

## Main declarations

* `AddChar.expectMeasure`, `AddChar.indReal`, `AddChar.normInd`, `AddChar.expectInner`,
  `AddChar.translate`, `AddChar.supNorm`: normalized subset measures, real indicators, normalized
  indicators, expectation inner products, translation operators, and supremum norms.
* `AddChar.expectConv`, `AddChar.diffConv`, `AddChar.diracProb`, `AddChar.iterConv`:
  expectation-normalized real convolution, difference convolution, normalized Dirac mass, and
  iterated convolution powers.
* `AddChar.lpNorm`, `AddChar.lpNormRel`, `AddChar.lpNorm_mono`, `AddChar.lpNormRel_mono`,
  `AddChar.expectInner_le_lpNorm_mul_lpNorm`, `AddChar.lpNorm_expectConv_le_right`,
  `AddChar.abs_expectConv_le_lpNorm_mul_lpNorm`: unweighted and weighted $L^p$ norms, monotonicity,
  Hölder inequality, and convolution $L^p$-contractivity.
* `AddChar.fourierTransform_ofReal_expectConv`, `AddChar.fourierTransform_ofReal_diffConv`,
  `AddChar.fourierTransform_ofReal_iterConv`, `AddChar.expectInner_eq_sum_fourierTransform`,
  `AddChar.sum_norm_fourierTransform_normInd_sq`, `AddChar.supNorm_le_sum_norm_fourierTransform`,
  `AddChar.expect_pow_diffConv_self_eq`, `AddChar.expect_pow_of_diffConv_nonneg`: Fourier bridges,
  Parseval identities, Wiener-norm domination, and nonnegativity of self-difference moments.
* `AddChar.expectMeasure_zmodFour_pair`, `AddChar.expectConv_zmodFour_witness`,
  `AddChar.diffConv_zmodFour_witness`, `AddChar.expectInner_zmodFour_witness`,
  `AddChar.supNorm_zmodFour_witness`: explicit non-vacuity witnesses on $\mathbb{Z}/4\mathbb{Z}$.
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace AddChar

/-! ### Normalized Indicators, Measures, Inner Products, and Translates -/

section Measures

/-- The uniform probability measure $\mu(A) = |A| / |G|$ of a finite subset $A \subseteq G$. -/
noncomputable def expectMeasure {G : Type*} [Fintype G] (A : Finset G) : ℝ :=
  (#A : ℝ) / (Fintype.card G : ℝ)

/-- Definitional unfolding of `AddChar.expectMeasure`. -/
theorem expectMeasure_def {G : Type*} [Fintype G] (A : Finset G) :
    expectMeasure A = (#A : ℝ) / (Fintype.card G : ℝ) := rfl

/-- Nonnegativity of `AddChar.expectMeasure`. -/
theorem expectMeasure_nonneg {G : Type*} [Fintype G] (A : Finset G) :
    0 ≤ expectMeasure A := by
  rw [expectMeasure_def]
  positivity

/-- Probability upper bound `expectMeasure A ≤ 1`. -/
theorem expectMeasure_le_one {G : Type*} [Fintype G] (A : Finset G) :
    expectMeasure A ≤ 1 := by
  rw [expectMeasure_def]
  rcases Nat.eq_zero_or_pos (Fintype.card G) with hG | hG
  · simp [hG]
  · exact (div_le_one (Nat.cast_pos.mpr hG)).mpr (Nat.cast_le.mpr (Finset.card_le_univ A))

/-- Positivity of `AddChar.expectMeasure` on nonempty subsets. -/
theorem expectMeasure_pos {G : Type*} [Fintype G] {A : Finset G} (hA : A.Nonempty) :
    0 < expectMeasure A := by
  have hne : Nonempty G := ⟨hA.choose⟩
  rw [expectMeasure_def]
  exact div_pos (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)

/-- Characterization of zero uniform measure: `expectMeasure A = 0 ↔ A = ∅`. -/
theorem expectMeasure_eq_zero_iff {G : Type*} [Fintype G] (A : Finset G) :
    expectMeasure A = 0 ↔ A = ∅ := by
  rcases isEmpty_or_nonempty G with hG | hG
  · have hA : A = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ isEmptyElim x
    simp [hA, expectMeasure_def]
  · have hGpos : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [expectMeasure_def, div_eq_zero_iff]
    simp [hGpos]

/-- The uniform probability measure of the empty set is `0`. -/
@[simp]
theorem expectMeasure_empty {G : Type*} [Fintype G] :
    expectMeasure (∅ : Finset G) = 0 := by
  simp [expectMeasure_def]

/-- The uniform probability measure of `Finset.univ` is `1`. -/
@[simp]
theorem expectMeasure_univ {G : Type*} [Fintype G] [Nonempty G] :
    expectMeasure (Finset.univ : Finset G) = 1 := by
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [expectMeasure_def, Finset.card_univ, div_self hG]

/-- Monotonicity of `AddChar.expectMeasure` under subset inclusion. -/
theorem expectMeasure_mono {G : Type*} [Fintype G] {A B : Finset G} (hAB : A ⊆ B) :
    expectMeasure A ≤ expectMeasure B := by
  rw [expectMeasure_def, expectMeasure_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hAB))
    (Nat.cast_nonneg _)

/-- The real-valued indicator function $\mathbf{1}_A \colon G \to \mathbb{R}$ of a finite subset
$A \subseteq G$. -/
def indReal {G : Type*} [DecidableEq G] (A : Finset G) (x : G) : ℝ :=
  if x ∈ A then 1 else 0

/-- Function-level definitional formula for `AddChar.indReal`. -/
theorem indReal_def {G : Type*} [DecidableEq G] (A : Finset G) :
    indReal A = fun x : G ↦ if x ∈ A then (1 : ℝ) else 0 := rfl

/-- Pointwise evaluation formula for `AddChar.indReal`. -/
@[simp, grind =]
theorem indReal_apply {G : Type*} [DecidableEq G] (A : Finset G) (x : G) :
    indReal A x = if x ∈ A then 1 else 0 := rfl

/-- The real indicator of the empty set is `0`. -/
@[simp]
theorem indReal_empty {G : Type*} [DecidableEq G] : indReal (∅ : Finset G) = 0 := by
  ext x; simp

/-- Nonnegativity of `AddChar.indReal`. -/
theorem indReal_nonneg {G : Type*} [DecidableEq G] (A : Finset G) (x : G) :
    0 ≤ indReal A x := by
  rw [indReal_apply]
  split_ifs <;> norm_num

/-- Upper bound `indReal A x ≤ 1`. -/
theorem indReal_le_one {G : Type*} [DecidableEq G] (A : Finset G) (x : G) :
    indReal A x ≤ 1 := by
  rw [indReal_apply]
  split_ifs <;> norm_num

/-- Expectation of `AddChar.indReal A` equals `AddChar.expectMeasure A`. -/
theorem expect_indReal {G : Type*} [Fintype G] [DecidableEq G] (A : Finset G) :
    𝔼 x : G, indReal A x = expectMeasure A := by
  rw [Fintype.expect_eq_sum_div_card, expectMeasure_def]
  congr 1
  simp [indReal_apply]

/-- The $L^1$-normalized indicator $\mu_A(x) = \frac{|G|}{|A|} \mathbf{1}_A(x)$ of a subset
$A \subseteq G$ (totalized to $0$ when $A = \emptyset$). -/
noncomputable def normInd {G : Type*} [Fintype G] [DecidableEq G] (A : Finset G) (x : G) : ℝ :=
  if x ∈ A then (Fintype.card G : ℝ) / (#A : ℝ) else 0

/-- Function-level definitional formula for `AddChar.normInd`. -/
theorem normInd_def {G : Type*} [Fintype G] [DecidableEq G] (A : Finset G) :
    normInd A = fun x : G ↦ if x ∈ A then (Fintype.card G : ℝ) / (#A : ℝ) else 0 := rfl

/-- Pointwise evaluation formula for `AddChar.normInd`. -/
@[simp, grind =]
theorem normInd_apply {G : Type*} [Fintype G] [DecidableEq G] (A : Finset G) (x : G) :
    normInd A x = if x ∈ A then (Fintype.card G : ℝ) / (#A : ℝ) else 0 := rfl

/-- The normalized indicator of the empty set is `0`. -/
@[simp]
theorem normInd_empty {G : Type*} [Fintype G] [DecidableEq G] :
    normInd (∅ : Finset G) = 0 := by
  ext x; simp

/-- Nonnegativity of `AddChar.normInd`. -/
theorem normInd_nonneg {G : Type*} [Fintype G] [DecidableEq G] (A : Finset G) (x : G) :
    0 ≤ normInd A x := by
  rw [normInd_apply]
  split_ifs
  · positivity
  · exact le_rfl

/-- Total expectation of `AddChar.normInd A` is `1` when `A` is nonempty. -/
theorem expect_normInd {G : Type*} [Fintype G] [DecidableEq G] {A : Finset G}
    (hA : A.Nonempty) :
    𝔼 x : G, normInd A x = 1 := by
  have hne : Nonempty G := ⟨hA.choose⟩
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hAc : (#A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_ne_zero
  rw [Fintype.expect_eq_sum_div_card]
  have hsum : ∑ x : G, normInd A x = (#A : ℝ) * ((Fintype.card G : ℝ) / (#A : ℝ)) := by
    simp [normInd_apply]
  rw [hsum, mul_div_cancel₀ _ hAc, div_self hG]

/-- Expresses `AddChar.normInd A` as `(expectMeasure A)⁻¹ * indReal A x`. -/
theorem normInd_eq_inv_expectMeasure_mul_indReal {G : Type*} [Fintype G] [DecidableEq G]
    (A : Finset G) (x : G) :
    normInd A x = (expectMeasure A)⁻¹ * indReal A x := by
  rw [normInd_apply, expectMeasure_def, inv_div, indReal_apply]
  split_ifs <;> simp

/-- Pointwise upper bound `normInd A x ≤ (expectMeasure A)⁻¹`. -/
theorem normInd_le_inv_expectMeasure {G : Type*} [Fintype G] [DecidableEq G]
    (A : Finset G) (x : G) :
    normInd A x ≤ (expectMeasure A)⁻¹ := by
  rw [normInd_apply, expectMeasure_def, inv_div]
  split_ifs
  · exact le_rfl
  · positivity

/-- The expectation-normalized inner product $\langle f, g \rangle = \mathbb{E}_{x \in G}[f(x)g(x)]$
for real-valued functions on a finite group $G$. -/
noncomputable def expectInner {G : Type*} [Fintype G] (f g : G → ℝ) : ℝ :=
  𝔼 x : G, f x * g x

/-- Definitional unfolding of `AddChar.expectInner`. -/
theorem expectInner_def {G : Type*} [Fintype G] (f g : G → ℝ) :
    expectInner f g = 𝔼 x : G, f x * g x := rfl

/-- Symmetry of `AddChar.expectInner`. -/
theorem expectInner_comm {G : Type*} [Fintype G] (f g : G → ℝ) :
    expectInner f g = expectInner g f := by
  rw [expectInner_def, expectInner_def]
  exact Finset.expect_congr rfl fun x _ ↦ mul_comm _ _

/-- Left additivity of `AddChar.expectInner`. -/
theorem expectInner_add_left {G : Type*} [Fintype G] (f₁ f₂ g : G → ℝ) :
    expectInner (f₁ + f₂) g = expectInner f₁ g + expectInner f₂ g := by
  simp only [expectInner_def, Pi.add_apply, add_mul, Finset.expect_add_distrib]

/-- Right additivity of `AddChar.expectInner`. -/
theorem expectInner_add_right {G : Type*} [Fintype G] (f g₁ g₂ : G → ℝ) :
    expectInner f (g₁ + g₂) = expectInner f g₁ + expectInner f g₂ := by
  simp only [expectInner_def, Pi.add_apply, mul_add, Finset.expect_add_distrib]

/-- Left scalar homogeneity of `AddChar.expectInner`. -/
theorem expectInner_smul_left {G : Type*} [Fintype G] (c : ℝ) (f g : G → ℝ) :
    expectInner (c • f) g = c * expectInner f g := by
  simp only [expectInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_expect]

/-- Right scalar homogeneity of `AddChar.expectInner`. -/
theorem expectInner_smul_right {G : Type*} [Fintype G] (c : ℝ) (f g : G → ℝ) :
    expectInner f (c • g) = c * expectInner f g := by
  rw [expectInner_comm, expectInner_smul_left, expectInner_comm]

/-- Nonnegativity of `AddChar.expectInner` for nonnegative functions. -/
theorem expectInner_nonneg {G : Type*} [Fintype G] {f g : G → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ expectInner f g := by
  rw [expectInner_def, Fintype.expect_eq_sum_div_card]
  exact div_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hf x) (hg x)) (Nat.cast_nonneg _)

/-- Inner product of two real indicators equals the uniform measure of their intersection. -/
theorem expectInner_indReal_indReal {G : Type*} [Fintype G] [DecidableEq G] (A B : Finset G) :
    expectInner (indReal A) (indReal B) = expectMeasure (A ∩ B) := by
  rw [expectInner_def, ← expect_indReal (A ∩ B)]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  simp only [indReal_apply, Finset.mem_inter]
  split_ifs <;> simp_all

/-- Squared $L^2$-expectation of `AddChar.normInd A` equals `(expectMeasure A)⁻¹`. -/
theorem expectInner_normInd_self {G : Type*} [Fintype G] [DecidableEq G] {A : Finset G}
    (hA : A.Nonempty) :
    expectInner (normInd A) (normInd A) = (expectMeasure A)⁻¹ := by
  have hne : Nonempty G := ⟨hA.choose⟩
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hAc : (#A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_ne_zero
  rw [expectInner_def, Fintype.expect_eq_sum_div_card, expectMeasure_def, inv_div]
  have hsum : ∑ x : G, normInd A x * normInd A x =
      (#A : ℝ) * ((Fintype.card G : ℝ) / (#A : ℝ)) ^ 2 := by
    calc ∑ x : G, normInd A x * normInd A x
        = ∑ x : G, if x ∈ A then ((Fintype.card G : ℝ) / (#A : ℝ)) ^ 2 else 0 :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [normInd_apply]
            split_ifs <;> ring
      _ = (#A : ℝ) * ((Fintype.card G : ℝ) / (#A : ℝ)) ^ 2 := by
          simp [Finset.sum_ite_mem]
  rw [hsum]
  field_simp

/-- Conditional probability `expectInner (normInd A) (indReal B) = #(A ∩ B) / #A`. -/
theorem expectInner_normInd_indReal {G : Type*} [Fintype G] [DecidableEq G] (A B : Finset G) :
    expectInner (normInd A) (indReal B) = (#(A ∩ B) : ℝ) / (#A : ℝ) := by
  rw [expectInner_def, Fintype.expect_eq_sum_div_card]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · have hne : Nonempty G := ⟨hA.choose⟩
    have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum : ∑ x : G, normInd A x * indReal B x =
        (#(A ∩ B) : ℝ) * ((Fintype.card G : ℝ) / (#A : ℝ)) := by
      calc ∑ x : G, normInd A x * indReal B x
          = ∑ x : G, if x ∈ A ∩ B then (Fintype.card G : ℝ) / (#A : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [normInd_apply, indReal_apply]
            by_cases hx : x ∈ A ∩ B
            · obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
              simp [hx, hxA, hxB]
            · by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp_all
        _ = (#(A ∩ B) : ℝ) * ((Fintype.card G : ℝ) / (#A : ℝ)) := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    field_simp

/-- For nonempty `A ⊆ B`, `expectInner (normInd A) (indReal B) = 1`. -/
theorem expectInner_normInd_indReal_of_subset {G : Type*} [Fintype G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hAB : A ⊆ B) :
    expectInner (normInd A) (indReal B) = 1 := by
  rw [expectInner_normInd_indReal, Finset.inter_eq_left.mpr hAB]
  exact div_self (Nat.cast_ne_zero.mpr hA.card_ne_zero)

/-- The translation operator $(\tau_t f)(x) = f(x - t)$ on $G \to \mathbb{R}$. -/
def translate {G : Type*} [Sub G] (t : G) (f : G → ℝ) (x : G) : ℝ :=
  f (x - t)

/-- Function-level definitional formula for `AddChar.translate`. -/
theorem translate_def {G : Type*} [Sub G] (t : G) (f : G → ℝ) :
    translate t f = fun x : G ↦ f (x - t) := rfl

/-- Pointwise evaluation formula for `AddChar.translate`. -/
@[simp, grind =]
theorem translate_apply {G : Type*} [Sub G] (t : G) (f : G → ℝ) (x : G) :
    translate t f x = f (x - t) := rfl

/-- Translation by `0` is the identity operator. -/
@[simp]
theorem translate_zero {G : Type*} [AddCommGroup G] (f : G → ℝ) :
    translate (0 : G) f = f := by
  ext x; simp [translate_apply]

/-- Composition of translations corresponds to group addition. -/
theorem translate_add {G : Type*} [AddCommGroup G] (t₁ t₂ : G) (f : G → ℝ) :
    translate t₁ (translate t₂ f) = translate (t₁ + t₂) f := by
  ext x; simp [translate_apply, sub_sub]

/-- The supremum norm $\|f\|_\infty = \max_{x \in G} |f(x)|$ on a nonempty finite group $G$. -/
def supNorm {G : Type*} [Fintype G] [Nonempty G] (f : G → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |f x|)

/-- Definitional unfolding of `AddChar.supNorm`. -/
theorem supNorm_def {G : Type*} [Fintype G] [Nonempty G] (f : G → ℝ) :
    supNorm f = Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |f x|) := rfl

/-- Nonnegativity of `AddChar.supNorm`. -/
theorem supNorm_nonneg {G : Type*} [Fintype G] [Nonempty G] (f : G → ℝ) :
    0 ≤ supNorm f := by
  obtain ⟨x⟩ := ‹Nonempty G›
  exact (abs_nonneg (f x)).trans (Finset.le_sup' (fun y ↦ |f y|) (Finset.mem_univ x))

/-- Pointwise absolute value is bounded by `AddChar.supNorm`. -/
theorem abs_apply_le_supNorm {G : Type*} [Fintype G] [Nonempty G] (f : G → ℝ) (x : G) :
    |f x| ≤ supNorm f :=
  Finset.le_sup' (fun y ↦ |f y|) (Finset.mem_univ x)

/-- Characterization of upper bounds on `AddChar.supNorm`. -/
theorem supNorm_le_iff {G : Type*} [Fintype G] [Nonempty G] {f : G → ℝ} {c : ℝ} :
    supNorm f ≤ c ↔ ∀ x : G, |f x| ≤ c := by
  rw [supNorm_def, Finset.sup'_le_iff]
  simp

/-- Subadditivity of `AddChar.supNorm` under difference. -/
theorem supNorm_sub_le {G : Type*} [Fintype G] [Nonempty G] (f g : G → ℝ) :
    supNorm (f - g) ≤ supNorm f + supNorm g := by
  rw [supNorm_le_iff]
  intro x
  calc |f x - g x| ≤ |f x| + |g x| := abs_sub _ _
    _ ≤ supNorm f + supNorm g := add_le_add (abs_apply_le_supNorm f x) (abs_apply_le_supNorm g x)

/-- Translation invariance of `AddChar.supNorm`. -/
theorem supNorm_translate {G : Type*} [AddCommGroup G] [Fintype G] (t : G) (f : G → ℝ) :
    supNorm (translate t f) = supNorm f := by
  refine le_antisymm ?_ ?_
  · rw [supNorm_le_iff]; intro x; exact abs_apply_le_supNorm f (x - t)
  · rw [supNorm_le_iff]; intro x
    simpa [translate_apply] using abs_apply_le_supNorm (translate t f) (x + t)

end Measures

/-! ### Expectation-Normalized Convolution, Difference Convolution, and Iterated Powers -/

section Convolutions

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Expectation-normalized convolution $(f * g)(x) = \mathbb{E}_{y \in G}[f(y)\,g(x - y)]$. -/
noncomputable def expectConv (f g : G → ℝ) (x : G) : ℝ :=
  𝔼 y : G, f y * g (x - y)

/-- Function-level definitional formula for `AddChar.expectConv`. -/
theorem expectConv_def (f g : G → ℝ) :
    expectConv f g = fun x : G ↦ 𝔼 y : G, f y * g (x - y) := rfl

/-- Pointwise evaluation formula for `AddChar.expectConv`. -/
@[simp, grind =]
theorem expectConv_apply (f g : G → ℝ) (x : G) :
    expectConv f g x = 𝔼 y : G, f y * g (x - y) := rfl

/-- Convolution with `0` on the left is `0`. -/
@[simp]
theorem expectConv_zero_left (g : G → ℝ) : expectConv (0 : G → ℝ) g = 0 := by
  ext x; simp

/-- Convolution with `0` on the right is `0`. -/
@[simp]
theorem expectConv_zero_right (f : G → ℝ) : expectConv f (0 : G → ℝ) = 0 := by
  ext x; simp

/-- Commutativity of `AddChar.expectConv`. -/
theorem expectConv_comm (f g : G → ℝ) : expectConv f g = expectConv g f := by
  ext x
  rw [expectConv_apply, expectConv_apply]
  refine Fintype.expect_equiv (Equiv.subLeft x) _ _ fun y ↦ ?_
  rw [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

/-- Associativity of `AddChar.expectConv`. -/
theorem expectConv_assoc (f g h : G → ℝ) :
    expectConv (expectConv f g) h = expectConv f (expectConv g h) := by
  ext x
  simp only [expectConv_apply, Finset.expect_mul, Finset.mul_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.subRight y) _ _ fun z ↦ ?_
  change (f y * g (z - y)) * h (x - z) = f y * (g (z - y) * h ((x - y) - (z - y)))
  rw [show (x - y) - (z - y) = x - z by abel, mul_assoc]

/-- Left additivity of `AddChar.expectConv`. -/
theorem expectConv_add_left (f₁ f₂ g : G → ℝ) :
    expectConv (f₁ + f₂) g = expectConv f₁ g + expectConv f₂ g := by
  ext x
  simp only [expectConv_apply, Pi.add_apply, add_mul, Finset.expect_add_distrib]

/-- Right additivity of `AddChar.expectConv`. -/
theorem expectConv_add_right (f g₁ g₂ : G → ℝ) :
    expectConv f (g₁ + g₂) = expectConv f g₁ + expectConv f g₂ := by
  ext x
  simp only [expectConv_apply, Pi.add_apply, mul_add, Finset.expect_add_distrib]

/-- Left scalar homogeneity of `AddChar.expectConv`. -/
theorem expectConv_smul_left (c : ℝ) (f g : G → ℝ) :
    expectConv (c • f) g = c • expectConv f g := by
  ext x
  simp only [expectConv_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_expect]

/-- Right scalar homogeneity of `AddChar.expectConv`. -/
theorem expectConv_smul_right (c : ℝ) (f g : G → ℝ) :
    expectConv f (c • g) = c • expectConv f g := by
  rw [expectConv_comm, expectConv_smul_left, expectConv_comm]

/-- Nonnegativity of `AddChar.expectConv` for nonnegative functions. -/
theorem expectConv_nonneg {f g : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : G) :
    0 ≤ expectConv f g x := by
  rw [expectConv_apply, Fintype.expect_eq_sum_div_card]
  exact div_nonneg (Finset.sum_nonneg fun y _ ↦ mul_nonneg (hf y) (hg (x - y)))
    (Nat.cast_nonneg _)

/-- Total expectation of a convolution equals the product of the expectations. -/
theorem expect_expectConv (f g : G → ℝ) :
    𝔼 x : G, expectConv f g x = (𝔼 x : G, f x) * (𝔼 x : G, g x) := by
  simp only [expectConv_apply]
  rw [Finset.expect_comm]
  simp_rw [← Finset.mul_expect]
  have hshift (y : G) : 𝔼 x : G, g (x - y) = 𝔼 x : G, g x :=
    Fintype.expect_equiv (Equiv.subRight y) _ _ fun _ ↦ rfl
  simp_rw [hshift, ← Finset.expect_mul]

/-- Convolution with a constant function on the left yields the constant times the expectation. -/
theorem expectConv_const_left (c : ℝ) (g : G → ℝ) :
    expectConv (fun _ ↦ c) g = fun _ ↦ c * 𝔼 y : G, g y := by
  ext x
  rw [expectConv_apply, ← Finset.mul_expect]
  congr 1
  exact Fintype.expect_equiv (Equiv.subLeft x) _ _ fun _ ↦ rfl

/-- Convolution with a constant function on the right yields the expectation times the constant. -/
theorem expectConv_const_right (f : G → ℝ) (c : ℝ) :
    expectConv f (fun _ ↦ c) = fun _ ↦ (𝔼 x : G, f x) * c := by
  rw [expectConv_comm, expectConv_const_left]
  ext; rw [mul_comm]

/-- Translation equivariance of `AddChar.expectConv` in its left argument. -/
theorem expectConv_translate_left (t : G) (f g : G → ℝ) :
    expectConv (translate t f) g = translate t (expectConv f g) := by
  ext x
  rw [expectConv_apply, translate_apply, expectConv_apply]
  refine Fintype.expect_equiv (Equiv.subRight t) _ _ fun y ↦ ?_
  simp only [Equiv.subRight_apply, translate_apply]
  rw [show x - y = (x - t) - (y - t) by abel]

/-- Difference convolution $(f \circ g)(x) = \mathbb{E}_{y \in G}[f(x + y)\,g(y)]$. -/
noncomputable def diffConv (f g : G → ℝ) (x : G) : ℝ :=
  𝔼 y : G, f (x + y) * g y

/-- Function-level definitional formula for `AddChar.diffConv`. -/
theorem diffConv_def (f g : G → ℝ) :
    diffConv f g = fun x : G ↦ 𝔼 y : G, f (x + y) * g y := rfl

/-- Pointwise evaluation formula for `AddChar.diffConv`. -/
@[simp, grind =]
theorem diffConv_apply (f g : G → ℝ) (x : G) :
    diffConv f g x = 𝔼 y : G, f (x + y) * g y := rfl

/-- Expresses `diffConv f g` as `expectConv f (fun y ↦ g (-y))`. -/
theorem diffConv_eq_expectConv_neg (f g : G → ℝ) :
    diffConv f g = expectConv f (fun y ↦ g (-y)) := by
  ext x
  rw [diffConv_apply, expectConv_apply]
  refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun y ↦ ?_
  change f (x + y) * g y = f (x + y) * g (-(x - (x + y)))
  rw [neg_sub, add_sub_cancel_left]

/-- Nonnegativity of `AddChar.diffConv` for nonnegative functions. -/
theorem diffConv_nonneg {f g : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : G) :
    0 ≤ diffConv f g x := by
  rw [diffConv_eq_expectConv_neg]
  exact expectConv_nonneg hf (fun y ↦ hg (-y)) x

/-- Total expectation of a difference convolution equals the product of the expectations. -/
theorem expect_diffConv (f g : G → ℝ) :
    𝔼 x : G, diffConv f g x = (𝔼 x : G, f x) * (𝔼 x : G, g x) := by
  rw [diffConv_eq_expectConv_neg, expect_expectConv]
  congr 1
  exact Fintype.expect_equiv (Equiv.neg G) _ _ fun _ ↦ rfl

/-- Evaluation at `0` of the self-difference convolution of `normInd A`. -/
theorem diffConv_normInd_zero [DecidableEq G] {A : Finset G} (hA : A.Nonempty) :
    diffConv (normInd A) (normInd A) 0 = (expectMeasure A)⁻¹ := by
  rw [← expectInner_normInd_self hA, expectInner_def, diffConv_apply]
  exact Finset.expect_congr rfl fun y _ ↦ by rw [zero_add]

/-- Adjoint relation moving `expectConv` from the left factor of `expectInner` to `diffConv`. -/
theorem expectInner_expectConv_left (f g h : G → ℝ) :
    expectInner (expectConv f g) h = expectInner f (diffConv h g) := by
  simp only [expectInner_def, expectConv_apply, diffConv_apply,
    Finset.expect_mul, Finset.mul_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun y _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.subRight y) _ _ fun z ↦ ?_
  change (f y * g (z - y)) * h z = f y * (h (y + (z - y)) * g (z - y))
  rw [add_sub_cancel]
  ring

/-- Adjoint relation moving `diffConv` from the left factor of `expectInner` to `expectConv`. -/
theorem expectInner_diffConv_left (f g h : G → ℝ) :
    expectInner (diffConv f g) h = expectInner f (expectConv h g) := by
  rw [diffConv_eq_expectConv_neg, expectInner_expectConv_left, diffConv_eq_expectConv_neg]
  simp only [neg_neg]

/-- Adjoint relation moving `expectConv` from the right factor of `expectInner` to `diffConv`. -/
theorem expectInner_expectConv_right (f g h : G → ℝ) :
    expectInner f (expectConv g h) = expectInner (diffConv f g) h := by
  rw [expectConv_comm, ← expectInner_diffConv_left]

/-- Symmetric adjoint relation for `expectInner f (expectConv g h)`. -/
theorem expectInner_expectConv_right' (f g h : G → ℝ) :
    expectInner f (expectConv g h) = expectInner (diffConv f h) g := by
  rw [expectInner_comm, expectInner_expectConv_left, expectInner_comm]

/-- Adjoint relation moving `diffConv` from the right factor of `expectInner` to `expectConv`. -/
theorem expectInner_diffConv_right (f g h : G → ℝ) :
    expectInner f (diffConv g h) = expectInner (expectConv f h) g :=
  (expectInner_expectConv_left f h g).symm

variable (G) in
/-- The probability-normalized Dirac delta $\delta_0^{\mathrm{prob}}(x) = |G| \mathbf{1}_{x = 0}$
satisfying $\mathbb{E}_{x \in G}[\delta_0^{\mathrm{prob}}(x)] = 1$. -/
noncomputable def diracProb [DecidableEq G] (x : G) : ℝ :=
  if x = 0 then (Fintype.card G : ℝ) else 0

/-- Function-level definitional formula for `AddChar.diracProb`. -/
theorem diracProb_def [DecidableEq G] :
    diracProb G = fun x : G ↦ if x = 0 then (Fintype.card G : ℝ) else 0 := rfl

/-- Pointwise evaluation formula for `AddChar.diracProb`. -/
@[simp, grind =]
theorem diracProb_apply [DecidableEq G] (x : G) :
    diracProb G x = if x = 0 then (Fintype.card G : ℝ) else 0 := rfl

/-- Nonnegativity of `AddChar.diracProb`. -/
theorem diracProb_nonneg [DecidableEq G] (x : G) : 0 ≤ diracProb G x := by
  rw [diracProb_apply]
  split_ifs <;> positivity

/-- Total expectation of `AddChar.diracProb G` is `1`. -/
theorem expect_diracProb [DecidableEq G] : 𝔼 x : G, diracProb G x = 1 := by
  rw [Fintype.expect_eq_sum_div_card]
  simp [diracProb_apply]

/-- Right identity property of `AddChar.diracProb` under `AddChar.expectConv`. -/
theorem expectConv_diracProb [DecidableEq G] (f : G → ℝ) :
    expectConv f (diracProb G) = f := by
  ext x
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [expectConv_apply, Fintype.expect_eq_sum_div_card]
  have hterm : ∀ y : G, f y * diracProb G (x - y) =
      if y = x then f x * (Fintype.card G : ℝ) else 0 := fun y ↦ by
    rw [diracProb_apply]
    by_cases h : y = x
    · subst h; simp
    · have hxy : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      simp [h, hxy]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_div_cancel_right₀ _ hG]

/-- Left identity property of `AddChar.diracProb` under `AddChar.expectConv`. -/
theorem diracProb_expectConv [DecidableEq G] (f : G → ℝ) :
    expectConv (diracProb G) f = f := by
  rw [expectConv_comm, expectConv_diracProb]

/-- The $k$-fold iterated convolution $f^{(k)}$ under `AddChar.expectConv`, with
$f^{(0)} = \delta_0^{\mathrm{prob}}$. -/
noncomputable def iterConv [DecidableEq G] (f : G → ℝ) : ℕ → G → ℝ
  | 0 => diracProb G
  | k + 1 => expectConv f (iterConv f k)

/-- Zero-fold iterated convolution is `AddChar.diracProb`. -/
@[simp]
theorem iterConv_zero [DecidableEq G] (f : G → ℝ) : iterConv f 0 = diracProb G := rfl

/-- Successor recurrence for `AddChar.iterConv`. -/
theorem iterConv_succ [DecidableEq G] (f : G → ℝ) (k : ℕ) :
    iterConv f (k + 1) = expectConv f (iterConv f k) := rfl

/-- One-fold iterated convolution equals `f`. -/
@[simp]
theorem iterConv_one [DecidableEq G] (f : G → ℝ) : iterConv f 1 = f := by
  rw [iterConv_succ, iterConv_zero, expectConv_diracProb]

/-- Additive semigroups law for iterated convolution powers. -/
theorem iterConv_add [DecidableEq G] (f : G → ℝ) (m n : ℕ) :
    iterConv f (m + n) = expectConv (iterConv f m) (iterConv f n) := by
  induction m with
  | zero => simp [diracProb_expectConv]
  | succ m ih =>
    rw [Nat.succ_add, iterConv_succ, ih, iterConv_succ, expectConv_assoc]

/-- Nonnegativity of `AddChar.iterConv` for nonnegative functions. -/
theorem iterConv_nonneg [DecidableEq G] {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) (k : ℕ) (x : G) :
    0 ≤ iterConv f k x := by
  induction k generalizing x with
  | zero => exact diracProb_nonneg x
  | succ k ih => exact expectConv_nonneg hf ih x

/-- Iterated convolution preserves unit expectation. -/
theorem expect_iterConv [DecidableEq G] {f : G → ℝ} (hf : 𝔼 x : G, f x = 1) (k : ℕ) :
    𝔼 x : G, iterConv f k x = 1 := by
  induction k with
  | zero => exact expect_diracProb
  | succ k ih => rw [iterConv_succ, expect_expectConv, hf, ih, one_mul]

end Convolutions

/-! ### Expectation $L^p$ and Weighted $L^p(\mu)$ Norms -/

section LpNorms

section LpNormsFintype

variable {G : Type*} [Fintype G]

/-- The expectation-normalized $L^p$ norm
$\|f\|_{L^p(G)} = \bigl(\mathbb{E}_{x \in G}[|f(x)|^p]\bigr)^{1/p}$. -/
noncomputable def lpNorm (p : ℝ) (f : G → ℝ) : ℝ :=
  (𝔼 x : G, |f x| ^ p) ^ p⁻¹

/-- Definitional unfolding of `AddChar.lpNorm`. -/
theorem lpNorm_def (p : ℝ) (f : G → ℝ) :
    lpNorm p f = (𝔼 x : G, |f x| ^ p) ^ p⁻¹ := rfl

/-- Nonnegativity of `AddChar.lpNorm`. -/
theorem lpNorm_nonneg (p : ℝ) (f : G → ℝ) : 0 ≤ lpNorm p f := by
  rw [lpNorm_def]
  exact Real.rpow_nonneg
    (Finset.expect_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg (f x)) p) _

/-- The weighted expectation $L^p(\mu)$ norm
$\|f\|_{L^p(\mu)} = \bigl(\mathbb{E}_{x \in G}[\mu(x)\,|f(x)|^p]\bigr)^{1/p}$. -/
noncomputable def lpNormRel (μ : G → ℝ) (p : ℝ) (f : G → ℝ) : ℝ :=
  (𝔼 x : G, μ x * |f x| ^ p) ^ p⁻¹

/-- Definitional unfolding of `AddChar.lpNormRel`. -/
theorem lpNormRel_def (μ : G → ℝ) (p : ℝ) (f : G → ℝ) :
    lpNormRel μ p f = (𝔼 x : G, μ x * |f x| ^ p) ^ p⁻¹ := rfl

/-- Nonnegativity of `AddChar.lpNormRel` for nonnegative weights `μ`. -/
theorem lpNormRel_nonneg {μ : G → ℝ} (hμ : ∀ x, 0 ≤ μ x) (p : ℝ) (f : G → ℝ) :
    0 ≤ lpNormRel μ p f := by
  rw [lpNormRel_def]
  exact Real.rpow_nonneg
    (Finset.expect_nonneg fun x _ ↦ mul_nonneg (hμ x) (Real.rpow_nonneg (abs_nonneg _) _)) _

/-- Unit-weight `AddChar.lpNormRel` coincides with `AddChar.lpNorm`. -/
@[simp]
theorem lpNormRel_one_eq_lpNorm (p : ℝ) (f : G → ℝ) :
    lpNormRel (fun _ ↦ 1) p f = lpNorm p f := by
  simp [lpNormRel_def, lpNorm_def]

/-- Exact $p$-th power identity for `AddChar.lpNormRel` when `0 < p` and `μ ≥ 0`. -/
theorem rpow_lpNormRel_eq {μ : G → ℝ} (hμ : ∀ x, 0 ≤ μ x) {p : ℝ} (hp : 0 < p) (f : G → ℝ) :
    lpNormRel μ p f ^ p = 𝔼 x : G, μ x * |f x| ^ p := by
  rw [lpNormRel_def]
  have hnn : 0 ≤ 𝔼 x : G, μ x * |f x| ^ p :=
    Finset.expect_nonneg fun x _ ↦ mul_nonneg (hμ x) (Real.rpow_nonneg (abs_nonneg _) _)
  exact Real.rpow_inv_rpow hnn hp.ne'

/-- Positive homogeneity of `AddChar.lpNormRel` for `p ≠ 0` and `μ ≥ 0`. -/
theorem lpNormRel_smul {μ : G → ℝ} (hμ : ∀ x, 0 ≤ μ x) (c : ℝ) {p : ℝ} (hp : p ≠ 0)
    (f : G → ℝ) :
    lpNormRel μ p (c • f) = |c| * lpNormRel μ p f := by
  rw [lpNormRel_def, lpNormRel_def]
  have heq : 𝔼 x : G, μ x * |(c • f) x| ^ p = |c| ^ p * 𝔼 x : G, μ x * |f x| ^ p := by
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (f x))]
    ring
  have hnn : 0 ≤ 𝔼 x : G, μ x * |f x| ^ p :=
    Finset.expect_nonneg fun x _ ↦ mul_nonneg (hμ x) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [heq, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p) hnn,
    Real.rpow_rpow_inv (abs_nonneg c) hp]

/-- Weighted Jensen moment inequality: `(lpNormRel μ p f) ^ q ≤ 𝔼 x, μ x * |f x| ^ q`
for probability weight `μ` and `0 < p ≤ q`. -/
theorem lpNormRel_pow_le {μ : G → ℝ} (hμ_nn : ∀ x, 0 ≤ μ x) (hμ_sum : 𝔼 x : G, μ x = 1)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (f : G → ℝ) :
    lpNormRel μ p f ^ q ≤ 𝔼 x : G, μ x * |f x| ^ q := by
  let r : ℝ := q / p
  have hr : 1 ≤ r := (one_le_div hp).mpr hpq
  let w : G → ℝ := fun x ↦ (Fintype.card G : ℝ)⁻¹ * μ x
  have hw_nn : ∀ x ∈ (Finset.univ : Finset G), 0 ≤ w x := fun x _ ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hμ_nn x)
  have hw_sum : ∑ x : G, w x = 1 := by
    rw [← Finset.mul_sum, ← div_eq_inv_mul, ← Fintype.expect_eq_sum_div_card, hμ_sum]
  let z : G → ℝ := fun x ↦ |f x| ^ p
  have hz_nn : ∀ x ∈ (Finset.univ : Finset G), 0 ≤ z x := fun x _ ↦
    Real.rpow_nonneg (abs_nonneg _) _
  have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w z hw_nn hw_sum hz_nn hr
  have hbase_nn : 0 ≤ 𝔼 x : G, μ x * |f x| ^ p :=
    Finset.expect_nonneg fun x _ ↦ mul_nonneg (hμ_nn x) (Real.rpow_nonneg (abs_nonneg _) _)
  have hlhs : (∑ x : G, w x * z x) ^ r = lpNormRel μ p f ^ q := by
    have hsum_eq : ∑ x : G, w x * z x = 𝔼 x : G, μ x * |f x| ^ p := by
      rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [w, z]; ring
    rw [hsum_eq, lpNormRel_def, ← Real.rpow_mul hbase_nn, inv_mul_eq_div]
  have hrhs : ∑ x : G, w x * z x ^ r = 𝔼 x : G, μ x * |f x| ^ q := by
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [w, z, r]
    rw [← Real.rpow_mul (abs_nonneg (f x)), mul_div_cancel₀ _ hp.ne']
    ring
  rwa [hlhs, hrhs] at hjensen

/-- Monotonicity of `AddChar.lpNormRel` in `p` for probability weights `μ`. -/
theorem lpNormRel_mono {μ : G → ℝ} (hμ_nn : ∀ x, 0 ≤ μ x) (hμ_sum : 𝔼 x : G, μ x = 1)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (f : G → ℝ) :
    lpNormRel μ p f ≤ lpNormRel μ q f := by
  have hq : 0 < q := hp.trans_le hpq
  have hpow := lpNormRel_pow_le hμ_nn hμ_sum hp hpq f
  have hlhs := Real.rpow_le_rpow (Real.rpow_nonneg (lpNormRel_nonneg hμ_nn p f) q) hpow
    (inv_pos.mpr hq).le
  rwa [Real.rpow_rpow_inv (lpNormRel_nonneg hμ_nn p f) hq.ne'] at hlhs

/-- Homogeneity of `AddChar.lpNorm` for `p ≠ 0`. -/
theorem lpNorm_smul (c : ℝ) {p : ℝ} (hp : p ≠ 0) (f : G → ℝ) :
    lpNorm p (c • f) = |c| * lpNorm p f := by
  rw [← lpNormRel_one_eq_lpNorm, ← lpNormRel_one_eq_lpNorm]
  exact lpNormRel_smul (fun _ ↦ zero_le_one) c hp f

/-- Monotonicity of `AddChar.lpNorm` in `0 < p ≤ q`. -/
theorem lpNorm_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (f : G → ℝ) :
    lpNorm p f ≤ lpNorm q f := by
  rcases isEmpty_or_nonempty G with hG | hG
  · have hq : 0 < q := hp.trans_le hpq
    simp [lpNorm_def, hp.ne', hq.ne']
  · rw [← lpNormRel_one_eq_lpNorm, ← lpNormRel_one_eq_lpNorm]
    exact lpNormRel_mono (fun _ ↦ zero_le_one) Fintype.expect_one hp hpq f

/-- Even integer moment identity `lpNorm (2 * m) f ^ (2 * m) = 𝔼 x, f x ^ (2 * m)` for `m ≥ 1`. -/
theorem lpNorm_pow_two_mul {m : ℕ} (hm : 1 ≤ m) (f : G → ℝ) :
    lpNorm (2 * m : ℕ) f ^ (2 * m) = 𝔼 x : G, f x ^ (2 * m) := by
  have hm_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  rw [lpNorm_def, ← Real.rpow_natCast, ← Real.rpow_mul
    (Finset.expect_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg (f x)) _)]
  rw [inv_mul_cancel₀ hm_pos.ne', Real.rpow_one]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [Real.rpow_natCast]
  exact (even_two_mul m).pow_abs (f x)

/-- Expectation Hölder inequality `expectInner f g ≤ lpNorm p f * lpNorm q g`. -/
theorem expectInner_le_lpNorm_mul_lpNorm {p q : ℝ} (hpq : p.HolderConjugate q) (f g : G → ℝ) :
    expectInner f g ≤ lpNorm p f * lpNorm q g := by
  rcases isEmpty_or_nonempty G with hG | hG
  · simp [expectInner_def, lpNorm_def, hpq.ne_zero]
  · have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
    have hholder := Real.inner_le_Lp_mul_Lq Finset.univ f g hpq
    rw [expectInner_def, lpNorm_def, lpNorm_def, Fintype.expect_eq_sum_div_card,
      Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    have hsf : 0 ≤ ∑ x : G, |f x| ^ p :=
      Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hsg : 0 ≤ ∑ x : G, |g x| ^ q :=
      Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    rw [Real.div_rpow hsf hGpos.le, Real.div_rpow hsg hGpos.le, div_mul_div_comm,
      ← Real.rpow_add hGpos, hpq.inv_add_inv_eq_one, Real.rpow_one]
    simpa only [one_div] using div_le_div_of_nonneg_right hholder hGpos.le

/-- Absolute-value Hölder inequality `expectInner |f| |g| ≤ lpNorm p f * lpNorm q g`. -/
theorem expectInner_abs_le_lpNorm_mul_lpNorm {p q : ℝ} (hpq : p.HolderConjugate q)
    (f g : G → ℝ) :
    expectInner (fun x ↦ |f x|) (fun x ↦ |g x|) ≤ lpNorm p f * lpNorm q g := by
  simpa only [lpNorm_def, abs_abs] using
    expectInner_le_lpNorm_mul_lpNorm hpq (fun x ↦ |f x|) (fun x ↦ |g x|)

/-- Boundedness of `|expectInner f g|` by `lpNorm p f * lpNorm q g`. -/
theorem abs_expectInner_le_lpNorm_mul_lpNorm {p q : ℝ} (hpq : p.HolderConjugate q)
    (f g : G → ℝ) :
    |expectInner f g| ≤ lpNorm p f * lpNorm q g := by
  have htri : |expectInner f g| ≤ expectInner (fun x ↦ |f x|) (fun x ↦ |g x|) := by
    have hcard_abs : |(Fintype.card G : ℝ)| = (Fintype.card G : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [expectInner_def, expectInner_def, Fintype.expect_eq_sum_div_card,
      Fintype.expect_eq_sum_div_card, abs_div, hcard_abs]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc |∑ x : G, f x * g x| ≤ ∑ x : G, |f x * g x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : G, |f x| * |g x| := Finset.sum_congr rfl fun x _ ↦ abs_mul _ _
  exact htri.trans (expectInner_abs_le_lpNorm_mul_lpNorm hpq f g)

end LpNormsFintype

section LpNormsNonempty

variable {G : Type*} [Fintype G] [Nonempty G]

/-- Weighted $L^p(\mu)$ norm is bounded by `supNorm` for any probability weight `μ`. -/
theorem lpNormRel_le_supNorm {μ : G → ℝ} (hμ_nn : ∀ x, 0 ≤ μ x) (hμ_sum : 𝔼 x : G, μ x = 1)
    {p : ℝ} (hp : 0 < p) (f : G → ℝ) :
    lpNormRel μ p f ≤ supNorm f := by
  rw [lpNormRel_def]
  have hsup := supNorm_nonneg f
  have hbd : 𝔼 x : G, μ x * |f x| ^ p ≤ supNorm f ^ p := by
    calc 𝔼 x : G, μ x * |f x| ^ p
        ≤ 𝔼 x : G, μ x * supNorm f ^ p := by
          refine Finset.expect_le_expect fun x _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) (abs_apply_le_supNorm f x) hp.le) (hμ_nn x)
      _ = (𝔼 x : G, μ x) * supNorm f ^ p := (Finset.expect_mul _ _ _).symm
      _ = supNorm f ^ p := by rw [hμ_sum, one_mul]
  have hnn : 0 ≤ 𝔼 x : G, μ x * |f x| ^ p :=
    Finset.expect_nonneg fun x _ ↦ mul_nonneg (hμ_nn x) (Real.rpow_nonneg (abs_nonneg _) _)
  calc (𝔼 x : G, μ x * |f x| ^ p) ^ p⁻¹
      ≤ (supNorm f ^ p) ^ p⁻¹ := Real.rpow_le_rpow hnn hbd (inv_pos.mpr hp).le
    _ = supNorm f := Real.rpow_rpow_inv hsup hp.ne'

/-- Expectation $L^p$ norm is bounded by `supNorm` for `0 < p`. -/
theorem lpNorm_le_supNorm {p : ℝ} (hp : 0 < p) (f : G → ℝ) :
    lpNorm p f ≤ supNorm f := by
  rw [← lpNormRel_one_eq_lpNorm]
  exact lpNormRel_le_supNorm (fun _ ↦ zero_le_one) Fintype.expect_one hp f

end LpNormsNonempty

section LpNormsGroup

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Translation invariance of `AddChar.lpNorm`. -/
theorem lpNorm_translate (p : ℝ) (t : G) (f : G → ℝ) :
    lpNorm p (translate t f) = lpNorm p f := by
  simp only [lpNorm_def]
  congr 1
  exact Fintype.expect_equiv (Equiv.subRight t) _ _ fun _ ↦ rfl

/-- Young-type $L^p$-contractivity under convolution by a probability density `μ` (`1 ≤ p`). -/
theorem lpNorm_expectConv_le_right {μ : G → ℝ} (hμ_nn : ∀ x, 0 ≤ μ x)
    (hμ_sum : 𝔼 x : G, μ x = 1) {p : ℝ} (hp : 1 ≤ p) (f : G → ℝ) :
    lpNorm p (expectConv μ f) ≤ lpNorm p f := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let w : G → ℝ := fun y ↦ (Fintype.card G : ℝ)⁻¹ * μ y
  have hw_nn : ∀ y ∈ (Finset.univ : Finset G), 0 ≤ w y := fun y _ ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hμ_nn y)
  have hw_sum : ∑ y : G, w y = 1 := by
    rw [← Finset.mul_sum, ← div_eq_inv_mul, ← Fintype.expect_eq_sum_div_card, hμ_sum]
  have hpt : ∀ x : G, |expectConv μ f x| ^ p ≤ 𝔼 y : G, μ y * |f (x - y)| ^ p := fun x ↦ by
    have habs : |expectConv μ f x| ≤ ∑ y : G, w y * |f (x - y)| := by
      rw [expectConv_apply, Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
        abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      calc (Fintype.card G : ℝ)⁻¹ * |∑ y : G, μ y * f (x - y)|
          ≤ (Fintype.card G : ℝ)⁻¹ * ∑ y : G, |μ y * f (x - y)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = ∑ y : G, w y * |f (x - y)| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hμ_nn y)]
            simp only [w]; ring
    have hj := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w (fun y ↦ |f (x - y)|)
      hw_nn hw_sum (fun _ _ ↦ abs_nonneg _) hp
    have hpow := Real.rpow_le_rpow (abs_nonneg _) habs hp_pos.le
    refine hpow.trans (hj.trans_eq ?_)
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by simp only [w]; ring
  have hexp : 𝔼 x : G, |expectConv μ f x| ^ p ≤ 𝔼 x : G, |f x| ^ p := by
    calc 𝔼 x : G, |expectConv μ f x| ^ p
        ≤ 𝔼 x : G, 𝔼 y : G, μ y * |f (x - y)| ^ p := Finset.expect_le_expect fun x _ ↦ hpt x
      _ = 𝔼 y : G, 𝔼 x : G, μ y * |f (x - y)| ^ p := Finset.expect_comm _ _ _
      _ = 𝔼 y : G, μ y * 𝔼 x : G, |f (x - y)| ^ p :=
          Finset.expect_congr rfl fun y _ ↦ (Finset.mul_expect _ _ _).symm
      _ = 𝔼 y : G, μ y * 𝔼 x : G, |f x| ^ p :=
          Finset.expect_congr rfl fun y _ ↦ by
            congr 1; exact Fintype.expect_equiv (Equiv.subRight y) _ _ fun _ ↦ rfl
      _ = (𝔼 y : G, μ y) * 𝔼 x : G, |f x| ^ p := (Finset.expect_mul _ _ _).symm
      _ = 𝔼 x : G, |f x| ^ p := by rw [hμ_sum, one_mul]
  rw [lpNorm_def, lpNorm_def]
  exact Real.rpow_le_rpow
    (Finset.expect_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hexp
    (inv_pos.mpr hp_pos).le

/-- Pointwise $L^p$–$L^q$ convolution bound `|expectConv f g x| ≤ lpNorm p f * lpNorm q g`. -/
theorem abs_expectConv_le_lpNorm_mul_lpNorm {p q : ℝ} (hpq : p.HolderConjugate q)
    (f g : G → ℝ) (x : G) :
    |expectConv f g x| ≤ lpNorm p f * lpNorm q g := by
  have hinner : |expectConv f g x| ≤ expectInner (fun y ↦ |f y|) (fun y ↦ |g (x - y)|) := by
    have hcard_abs : |(Fintype.card G : ℝ)| = (Fintype.card G : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [expectConv_apply, expectInner_def, Fintype.expect_eq_sum_div_card,
      Fintype.expect_eq_sum_div_card, abs_div, hcard_abs]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc |∑ y : G, f y * g (x - y)| ≤ ∑ y : G, |f y * g (x - y)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : G, |f y| * |g (x - y)| := Finset.sum_congr rfl fun y _ ↦ abs_mul _ _
  refine hinner.trans ?_
  have hle := expectInner_le_lpNorm_mul_lpNorm hpq (fun y ↦ |f y|) (fun y ↦ |g (x - y)|)
  have hq_eq : lpNorm q (fun y ↦ |g (x - y)|) = lpNorm q g := by
    simp only [lpNorm_def, abs_abs]
    congr 1
    exact Fintype.expect_equiv (Equiv.subLeft x) _ _ fun _ ↦ rfl
  have hp_eq : lpNorm p (fun y ↦ |f y|) = lpNorm p f := by
    simp only [lpNorm_def, abs_abs]
  rwa [hp_eq, hq_eq] at hle

/-- Pointwise $L^\infty$-preservation under averaging by a probability density `μ`. -/
theorem abs_expectConv_le_supNorm {μ : G → ℝ} (hμ_nn : ∀ x, 0 ≤ μ x)
    (hμ_sum : 𝔼 x : G, μ x = 1) (f : G → ℝ) (x : G) :
    |expectConv μ f x| ≤ supNorm f := by
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_abs : |(Fintype.card G : ℝ)| = (Fintype.card G : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [expectConv_apply, Fintype.expect_eq_sum_div_card, abs_div, hcard_abs]
  calc |∑ y : G, μ y * f (x - y)| / (Fintype.card G : ℝ)
      ≤ (∑ y : G, |μ y * f (x - y)|) / (Fintype.card G : ℝ) :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hGpos.le
    _ = 𝔼 y : G, μ y * |f (x - y)| := by
        rw [Fintype.expect_eq_sum_div_card]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hμ_nn y)]
    _ ≤ 𝔼 y : G, μ y * supNorm f :=
        Finset.expect_le_expect fun y _ ↦
          mul_le_mul_of_nonneg_left (abs_apply_le_supNorm f (x - y)) (hμ_nn y)
    _ = (𝔼 y : G, μ y) * supNorm f := (Finset.expect_mul _ _ _).symm
    _ = supNorm f := by rw [hμ_sum, one_mul]

end LpNormsGroup

end LpNorms

/-! ### Fourier Bridges for Real Functions and Normalized Indicators -/

section FourierBridges

variable {G : Type*} [AddCommGroup G] [Fintype G]

private lemma coe_expect_ofReal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((𝔼 i ∈ s, f i : ℝ) : ℂ) = 𝔼 i ∈ s, (f i : ℂ) := by
  simp [Finset.expect_eq_sum_div_card]

private lemma ofReal_expectConv_eq_compactConv (f g : G → ℝ) :
    (fun x : G ↦ (expectConv f g x : ℂ)) =
      compactConv (fun x : G ↦ (f x : ℂ)) (fun x : G ↦ (g x : ℂ)) := by
  ext x
  rw [expectConv_comm, expectConv_apply, compactConv_apply, coe_expect_ofReal]
  exact Finset.expect_congr rfl fun y _ ↦ by push_cast; rw [mul_comm]

/-- Fourier transform of a real convolution is the product of Fourier transforms. -/
theorem fourierTransform_ofReal_expectConv (f g : G → ℝ) (χ : AddChar G ℂ) :
    fourierTransform (fun x : G ↦ (expectConv f g x : ℂ)) χ =
      fourierTransform (fun x : G ↦ (f x : ℂ)) χ *
        fourierTransform (fun x : G ↦ (g x : ℂ)) χ := by
  rw [ofReal_expectConv_eq_compactConv, fourierTransform_compactConv, Pi.mul_apply]

/-- Fourier transform of `x ↦ f (-x)` conjugates the Fourier transform of `f`. -/
theorem fourierTransform_ofReal_neg_arg (f : G → ℝ) (χ : AddChar G ℂ) :
    fourierTransform (fun x : G ↦ (f (-x) : ℂ)) χ =
      star (fourierTransform (fun x : G ↦ (f x : ℂ)) χ) := by
  rw [fourierTransform_apply, fourierTransform_apply]
  have heq : 𝔼 x : G, (f (-x) : ℂ) * χ (-x) = 𝔼 y : G, (f y : ℂ) * χ y :=
    Fintype.expect_equiv (Equiv.neg G) _ _ fun _ ↦ rfl
  rw [heq, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, star_div₀,
    star_sum, Complex.star_def, map_natCast]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← χ.map_neg_eq_conj, neg_neg, mul_comm]

/-- Fourier transform of `diffConv f g` equals
`fourierTransform f χ * star (fourierTransform g χ)`. -/
theorem fourierTransform_ofReal_diffConv (f g : G → ℝ) (χ : AddChar G ℂ) :
    fourierTransform (fun x : G ↦ (diffConv f g x : ℂ)) χ =
      fourierTransform (fun x : G ↦ (f x : ℂ)) χ *
        star (fourierTransform (fun x : G ↦ (g x : ℂ)) χ) := by
  simp_rw [diffConv_eq_expectConv_neg]
  rw [fourierTransform_ofReal_expectConv, fourierTransform_ofReal_neg_arg]

/-- Fourier transform of `diffConv f f` is pointwise nonnegative: `‖fourierTransform f χ‖ ^ 2`. -/
theorem fourierTransform_ofReal_diffConv_self (f : G → ℝ) (χ : AddChar G ℂ) :
    fourierTransform (fun x : G ↦ (diffConv f f x : ℂ)) χ =
      ((‖fourierTransform (fun x : G ↦ (f x : ℂ)) χ‖ ^ 2 : ℝ) : ℂ) := by
  rw [fourierTransform_ofReal_diffConv, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

/-- Fourier transform of `AddChar.diracProb G` is identically `1`. -/
theorem fourierTransform_ofReal_diracProb [DecidableEq G] (χ : AddChar G ℂ) :
    fourierTransform (fun x : G ↦ (diracProb G x : ℂ)) χ = 1 := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [fourierTransform_apply, Fintype.expect_eq_sum_div_card]
  have hterm : ∀ x : G, (diracProb G x : ℂ) * χ (-x) =
      if x = 0 then (Fintype.card G : ℂ) else 0 := fun x ↦ by
    rw [diracProb_apply]
    split_ifs with h
    · subst h; simp
    · simp
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, div_self hG]

/-- Fourier transform of $k$-fold iterated convolution equals the $k$-th power of the transform. -/
theorem fourierTransform_ofReal_iterConv [DecidableEq G] (f : G → ℝ) (k : ℕ)
    (χ : AddChar G ℂ) :
    fourierTransform (fun x : G ↦ (iterConv f k x : ℂ)) χ =
      fourierTransform (fun x : G ↦ (f x : ℂ)) χ ^ k := by
  induction k with
  | zero =>
    rw [iterConv_zero]
    simpa using fourierTransform_ofReal_diracProb χ
  | succ k ih =>
    simp_rw [iterConv_succ]
    rw [fourierTransform_ofReal_expectConv, ih, pow_succ']

/-- Fourier transform modulation formula under `AddChar.translate`. -/
theorem fourierTransform_ofReal_translate (t : G) (f : G → ℝ) (χ : AddChar G ℂ) :
    fourierTransform (fun x : G ↦ (translate t f x : ℂ)) χ =
      χ (-t) * fourierTransform (fun x : G ↦ (f x : ℂ)) χ := by
  simpa only [translate_apply] using AddChar.fourierTransform_translate (fun x ↦ (f x : ℂ)) t χ

/-- Plancherel identity for `AddChar.expectInner`. -/
theorem expectInner_eq_sum_fourierTransform (f g : G → ℝ) :
    ((expectInner f g : ℝ) : ℂ) =
      ∑ χ : AddChar G ℂ,
        fourierTransform (fun x : G ↦ (f x : ℂ)) χ *
          star (fourierTransform (fun x : G ↦ (g x : ℂ)) χ) := by
  have h0 : expectInner f g = diffConv f g 0 := by
    rw [expectInner_def, diffConv_apply]
    exact Finset.expect_congr rfl fun y _ ↦ by rw [zero_add]
  have hinv := congrFun (invFourierTransform_fourierTransform (fun x : G ↦ (diffConv f g x : ℂ))) 0
  rw [h0, ← hinv, invFourierTransform_apply]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [fourierTransform_ofReal_diffConv, χ.map_zero_eq_one, mul_one]

/-- $L^\infty$–$L^1$ bound on the Fourier transform of a real-valued function. -/
theorem norm_fourierTransform_ofReal_le_expect_abs (f : G → ℝ) (χ : AddChar G ℂ) :
    ‖fourierTransform (fun x : G ↦ (f x : ℂ)) χ‖ ≤ 𝔼 x : G, |f x| := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    norm_fourierTransform_le_expect_norm (fun x : G ↦ (f x : ℂ)) χ

/-- Every Fourier coefficient of `AddChar.normInd A` has norm at most `1`. -/
theorem norm_fourierTransform_normInd_le_one [DecidableEq G] (A : Finset G) (χ : AddChar G ℂ) :
    ‖fourierTransform (fun x : G ↦ (normInd A x : ℂ)) χ‖ ≤ 1 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · refine (norm_fourierTransform_ofReal_le_expect_abs (normInd A) χ).trans_eq ?_
    have habs : 𝔼 x : G, |normInd A x| = 𝔼 x : G, normInd A x :=
      Finset.expect_congr rfl fun x _ ↦ abs_of_nonneg (normInd_nonneg A x)
    rw [habs, expect_normInd hA]

/-- The trivial-character Fourier coefficient of `normInd A` equals `1` for nonempty `A`. -/
theorem fourierTransform_normInd_zero [DecidableEq G] {A : Finset G} (hA : A.Nonempty) :
    fourierTransform (fun x : G ↦ (normInd A x : ℂ)) 0 = 1 := by
  rw [fourierTransform_zero_char, ← coe_expect_ofReal, expect_normInd hA, Complex.ofReal_one]

/-- Parseval identity for `AddChar.normInd A`: the $L^2$ dual mass equals `|G| / |A|`. -/
theorem sum_norm_fourierTransform_normInd_sq [DecidableEq G] {A : Finset G} (hA : A.Nonempty) :
    ∑ χ : AddChar G ℂ, ‖fourierTransform (fun x : G ↦ (normInd A x : ℂ)) χ‖ ^ 2 =
      (Fintype.card G : ℝ) / (#A : ℝ) := by
  rw [← expect_norm_sq_eq_sum_fourierTransform]
  have hsq : 𝔼 x : G, ‖(normInd A x : ℂ)‖ ^ 2 = expectInner (normInd A) (normInd A) := by
    rw [expectInner_def]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
  rw [hsq, expectInner_normInd_self hA, expectMeasure_def, inv_div]

/-- Supremum norm is bounded above by the Wiener norm (sum of Fourier coefficient norms). -/
theorem supNorm_le_sum_norm_fourierTransform (f : G → ℝ) :
    supNorm f ≤ ∑ χ : AddChar G ℂ, ‖fourierTransform (fun x : G ↦ (f x : ℂ)) χ‖ := by
  rw [supNorm_le_iff]
  intro x
  simpa only [Complex.norm_real, Real.norm_eq_abs, spectralNorm_def] using
    norm_apply_le_spectralNorm (fun y : G ↦ (f y : ℂ)) x

/-- Exact dual expansion of the $k$-th moment $\mathbb{E}_{x \in G}[(f \circ f)(x)^k]$ over
zero-sum character $k$-tuples. -/
theorem expect_pow_diffConv_self_eq (f : G → ℝ) (k : ℕ) :
    𝔼 x : G, (diffConv f f x) ^ k =
      ∑ c : Fin k → AddChar G ℂ,
        if (∑ i : Fin k, c i) = 0
        then ∏ i : Fin k, ‖fourierTransform (fun x : G ↦ (f x : ℂ)) (c i)‖ ^ 2
        else 0 := by
  classical
  apply Complex.ofReal_injective
  have hpt : ∀ x : G, ((diffConv f f x : ℝ) : ℂ) =
      ∑ χ : AddChar G ℂ,
        ((‖fourierTransform (fun y : G ↦ (f y : ℂ)) χ‖ ^ 2 : ℝ) : ℂ) * χ x := fun x ↦ by
    have hinv :=
      congrFun (invFourierTransform_fourierTransform (fun y : G ↦ (diffConv f f y : ℂ))) x
    rw [← hinv, invFourierTransform_apply]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [fourierTransform_ofReal_diffConv_self]
  have hpow : ∀ x : G, ((diffConv f f x ^ k : ℝ) : ℂ) =
      ∑ c : Fin k → AddChar G ℂ,
        ((∏ i : Fin k, ‖fourierTransform (fun y : G ↦ (f y : ℂ)) (c i)‖ ^ 2 : ℝ) : ℂ) *
          (∑ i : Fin k, c i) x := fun x ↦ by
    rw [Complex.ofReal_pow, hpt x, Finset.sum_pow']
    have huniv : (Fintype.piFinset fun _ : Fin k ↦ (Finset.univ : Finset (AddChar G ℂ))) =
        Finset.univ := Fintype.piFinset_univ
    rw [huniv]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.prod_mul_distrib, Complex.ofReal_prod]
    congr 1
    have hprod_char : ∀ (s : Finset (Fin k)) (g : Fin k → AddChar G ℂ),
        (∏ i ∈ s, g i x) = (∑ i ∈ s, g i) x := fun s g ↦ by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddChar.add_apply]
    exact hprod_char Finset.univ c
  rw [coe_expect_ofReal]
  simp_rw [hpow]
  rw [Finset.expect_sum_comm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.mul_expect, AddChar.expect_eq_ite]
  split_ifs <;> simp

/-- Nonnegativity of all $k$-th moments $\mathbb{E}_{x \in G}[(f \circ f)(x)^k]$ for any real
function $f$ (even for odd $k$). -/
theorem expect_pow_of_diffConv_nonneg (f : G → ℝ) (k : ℕ) :
    0 ≤ 𝔼 x : G, (diffConv f f x) ^ k := by
  rw [expect_pow_diffConv_self_eq]
  refine Finset.sum_nonneg fun c _ ↦ ?_
  split_ifs
  · exact Finset.prod_nonneg fun i _ ↦ sq_nonneg _
  · exact le_rfl

end FourierBridges

/-! ### Non-Vacuity Witnesses on `ZMod 4` -/

section Witnesses

private lemma normInd_zmodFour_pair (x : ZMod 4) :
    normInd ({0, 1} : Finset (ZMod 4)) x = if x = 0 ∨ x = 1 then 2 else 0 := by
  have h01 : (0 : ZMod 4) ≠ 1 := by decide
  rw [normInd_apply, Finset.card_pair h01, ZMod.card]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> norm_num

private lemma normInd_zmodFour_pair_eval :
    normInd ({0, 1} : Finset (ZMod 4)) 0 = 2 ∧
      normInd ({0, 1} : Finset (ZMod 4)) 1 = 2 ∧
      normInd ({0, 1} : Finset (ZMod 4)) 2 = 0 ∧
      normInd ({0, 1} : Finset (ZMod 4)) 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [normInd_zmodFour_pair]; simp
  · rw [normInd_zmodFour_pair]; simp
  · rw [normInd_zmodFour_pair]
    split_ifs with h
    · exact absurd h (by decide)
    · rfl
  · rw [normInd_zmodFour_pair]
    split_ifs with h
    · exact absurd h (by decide)
    · rfl

private lemma sum_zmodFour (φ : ZMod 4 → ℝ) :
    ∑ y : ZMod 4, φ y = φ 0 + φ 1 + φ 2 + φ 3 := by
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Uniform measure witness on `{0, 1} ⊆ ZMod 4`. -/
theorem expectMeasure_zmodFour_pair :
    expectMeasure ({0, 1} : Finset (ZMod 4)) = 1 / 2 := by
  have h01 : (0 : ZMod 4) ≠ 1 := by decide
  rw [expectMeasure_def, Finset.card_pair h01, ZMod.card]
  norm_num

/-- Non-constant `AddChar.expectConv` witness on `{0, 1} ⊆ ZMod 4`. -/
theorem expectConv_zmodFour_witness :
    expectConv (normInd ({0, 1} : Finset (ZMod 4))) (normInd ({0, 1} : Finset (ZMod 4))) 1 = 2 ∧
      expectConv (normInd ({0, 1} : Finset (ZMod 4)))
        (normInd ({0, 1} : Finset (ZMod 4))) 3 = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := normInd_zmodFour_pair_eval
  constructor
  · rw [expectConv_apply, Fintype.expect_eq_sum_div_card, ZMod.card, sum_zmodFour]
    rw [show (1 : ZMod 4) - 0 = 1 by decide, show (1 : ZMod 4) - 1 = 0 by decide,
      show (1 : ZMod 4) - 2 = 3 by decide, show (1 : ZMod 4) - 3 = 2 by decide]
    rw [h0, h1, h2, h3]
    norm_num
  · rw [expectConv_apply, Fintype.expect_eq_sum_div_card, ZMod.card, sum_zmodFour]
    rw [show (3 : ZMod 4) - 0 = 3 by decide, show (3 : ZMod 4) - 1 = 2 by decide,
      show (3 : ZMod 4) - 2 = 1 by decide, show (3 : ZMod 4) - 3 = 0 by decide]
    rw [h0, h1, h2, h3]
    norm_num

/-- Non-constant `AddChar.diffConv` witness on `{0, 1} ⊆ ZMod 4`. -/
theorem diffConv_zmodFour_witness :
    diffConv (normInd ({0, 1} : Finset (ZMod 4))) (normInd ({0, 1} : Finset (ZMod 4))) 0 = 2 ∧
      diffConv (normInd ({0, 1} : Finset (ZMod 4))) (normInd ({0, 1} : Finset (ZMod 4))) 2 = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := normInd_zmodFour_pair_eval
  constructor
  · rw [diffConv_normInd_zero ⟨0, by simp⟩, expectMeasure_zmodFour_pair]
    norm_num
  · rw [diffConv_apply, Fintype.expect_eq_sum_div_card, ZMod.card, sum_zmodFour]
    rw [show (2 : ZMod 4) + 0 = 2 by decide, show (2 : ZMod 4) + 1 = 3 by decide,
      show (2 : ZMod 4) + 2 = 0 by decide, show (2 : ZMod 4) + 3 = 1 by decide]
    rw [h0, h1, h2, h3]
    norm_num

/-- Explicit `AddChar.expectInner` witness pairing `normInd {0, 1}` with `indReal {0, 2}` on
`ZMod 4`. -/
theorem expectInner_zmodFour_witness :
    expectInner (normInd ({0, 1} : Finset (ZMod 4))) (indReal ({0, 2} : Finset (ZMod 4))) =
      1 / 2 := by
  rw [expectInner_normInd_indReal]
  have hinter : ({0, 1} : Finset (ZMod 4)) ∩ ({0, 2} : Finset (ZMod 4)) = {0} := by decide
  have h01 : (0 : ZMod 4) ≠ 1 := by decide
  rw [hinter, Finset.card_singleton, Finset.card_pair h01]
  norm_num

/-- Explicit `AddChar.supNorm` witness for `normInd {0, 1}` on `ZMod 4`. -/
theorem supNorm_zmodFour_witness :
    supNorm (normInd ({0, 1} : Finset (ZMod 4))) = 2 := by
  obtain ⟨h0, _, _, _⟩ := normInd_zmodFour_pair_eval
  refine le_antisymm ?_ ?_
  · rw [supNorm_le_iff]
    intro x
    rw [normInd_zmodFour_pair]
    split_ifs <;> norm_num
  · calc (2 : ℝ) = |normInd ({0, 1} : Finset (ZMod 4)) 0| := by rw [h0]; norm_num
      _ ≤ supNorm (normInd ({0, 1} : Finset (ZMod 4))) := abs_apply_le_supNorm _ 0

end Witnesses

end AddChar
