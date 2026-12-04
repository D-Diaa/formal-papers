module

public import Mathlib.Analysis.CStarAlgebra.Classes

import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Complex Ternary Banach Algebras

Foundational Banach-space and algebraic theory of **complex ternary Banach algebras** (also known
as $C^*$-ternary rings; Zettl 1983), namely complex Banach spaces $X$ equipped with a ternary
product $(x, y, z) \mapsto \mathrm{tmul}(x, y, z)$ that is $\mathbb{C}$-linear in the outer
variables $x$ and $z$, conjugate-$\mathbb{C}$-linear in the middle variable $y$, ternary associative
in the sense
$$\mathrm{tmul}(\mathrm{tmul}(x, y, z), w, v) = \mathrm{tmul}(x, \mathrm{tmul}(w, z, y), v) =
  \mathrm{tmul}(x, y, \mathrm{tmul}(z, w, v)),$$
submultiplicative $\|\mathrm{tmul}(x, y, z)\| \le \|x\| \|y\| \|z\|$, and satisfies the
$C^*$-ternary norm identity $\|\mathrm{tmul}(x, x, x)\| = \|x\|^3$.

We establish zero, negation, subtraction, natural-number and integer scalar laws, outer
associativity, joint continuity and sequential limit compatibility of the ternary product, the
canonical instance on every complex $C^*$-algebra via $(x, y, z) \mapsto x y^* z$, and the core
predicates `IsTernaryMultiplicative`, `IsTernaryHomDerivationAt`, and `IsTernaryDerivation`
together with basic examples and non-examples.

## Main declarations

- `TernaryBanachAlgebra`, `TernaryBanachAlgebra.tmul`, `TernaryBanachAlgebra.zero_tmul`,
  `TernaryBanachAlgebra.tmul_zero_mid`, `TernaryBanachAlgebra.tmul_zero_right`,
  `TernaryBanachAlgebra.neg_tmul`, `TernaryBanachAlgebra.tmul_neg_mid`,
  `TernaryBanachAlgebra.tmul_neg_right`, `TernaryBanachAlgebra.tmul_assoc_outer`,
  `TernaryBanachAlgebra.continuous_tmul`, `TernaryBanachAlgebra.tendsto_tmul`:
  class definition, algebraic laws, and topological continuity of the ternary product.
- `CStarAlgebra.toTernaryBanachAlgebra`: canonical ternary Banach algebra structure on every
  complex $C^*$-algebra with ternary product $x y^* z$.
- `IsTernaryMultiplicative`, `IsTernaryHomDerivationAt`, `IsTernaryDerivation`:
  ternary multiplicative maps and maps satisfying the ternary $h$-derivation or ternary derivation
  Leibniz identity, with basic API and examples.
-/

@[expose] public section

open Filter
open scoped Topology

universe u v

/-- A **complex ternary Banach algebra** (Zettl 1983) is a complex Banach space `X` equipped with a
ternary product `tmul : X → X → X → X` that is `ℂ`-linear in the first and third variables,
conjugate-`ℂ`-linear in the middle variable, ternary associative, submultiplicative, and satisfies
`‖tmul x x x‖ = ‖x‖ ^ 3`. -/
class TernaryBanachAlgebra (X : Type u) extends
    NormedAddCommGroup X, NormedSpace ℂ X, CompleteSpace X where
  /-- The ternary product `(x, y, z) ↦ tmul x y z`. -/
  tmul : X → X → X → X
  /-- Additivity of the ternary product in the first variable. -/
  tmul_add_left (x₁ x₂ y z : X) : tmul (x₁ + x₂) y z = tmul x₁ y z + tmul x₂ y z
  /-- Additivity of the ternary product in the middle variable. -/
  tmul_add_mid (x y₁ y₂ z : X) : tmul x (y₁ + y₂) z = tmul x y₁ z + tmul x y₂ z
  /-- Additivity of the ternary product in the third variable. -/
  tmul_add_right (x y z₁ z₂ : X) : tmul x y (z₁ + z₂) = tmul x y z₁ + tmul x y z₂
  /-- Complex linearity of the ternary product in the first variable. -/
  tmul_smul_left (c : ℂ) (x y z : X) : tmul (c • x) y z = c • tmul x y z
  /-- Conjugate complex linearity of the ternary product in the middle variable. -/
  tmul_smul_mid (c : ℂ) (x y z : X) : tmul x (c • y) z = starRingEnd ℂ c • tmul x y z
  /-- Complex linearity of the ternary product in the third variable. -/
  tmul_smul_right (c : ℂ) (x y z : X) : tmul x y (c • z) = c • tmul x y z
  /-- Left-to-middle ternary associativity `(xyz)wv = x(wzy)v`. -/
  tmul_assoc_left (x y z w v : X) : tmul (tmul x y z) w v = tmul x (tmul w z y) v
  /-- Right-to-middle ternary associativity `xy(zwv) = x(wzy)v`. -/
  tmul_assoc_right (x y z w v : X) : tmul x y (tmul z w v) = tmul x (tmul w z y) v
  /-- Submultiplicativity `‖tmul x y z‖ ≤ ‖x‖ * ‖y‖ * ‖z‖`. -/
  norm_tmul_le (x y z : X) : ‖tmul x y z‖ ≤ ‖x‖ * ‖y‖ * ‖z‖
  /-- The $C^*$-ternary cube norm identity `‖tmul x x x‖ = ‖x‖ ^ 3`. -/
  norm_tmul_self (x : X) : ‖tmul x x x‖ = ‖x‖ ^ 3

namespace TernaryBanachAlgebra

section AlgebraicAndNormLaws

variable {X : Type*} [TernaryBanachAlgebra X]

/-- Zero absorption in the first variable of the ternary product. -/
@[simp, grind =]
theorem zero_tmul (y z : X) : tmul (0 : X) y z = 0 := by
  simpa only [zero_smul] using tmul_smul_left 0 (0 : X) y z

/-- Zero absorption in the middle variable of the ternary product. -/
@[simp, grind =]
theorem tmul_zero_mid (x z : X) : tmul x (0 : X) z = 0 := by
  simpa only [zero_smul, map_zero] using tmul_smul_mid 0 x (0 : X) z

/-- Zero absorption in the third variable of the ternary product. -/
@[simp, grind =]
theorem tmul_zero_right (x y : X) : tmul x y (0 : X) = 0 := by
  simpa only [zero_smul] using tmul_smul_right 0 x y (0 : X)

/-- Negation commutes with the ternary product in the first variable. -/
@[simp, grind =]
theorem neg_tmul (x y z : X) : tmul (-x) y z = -tmul x y z := by
  simpa only [neg_one_smul] using tmul_smul_left (-1) x y z

/-- Negation commutes with the ternary product in the middle variable. -/
@[simp, grind =]
theorem tmul_neg_mid (x y z : X) : tmul x (-y) z = -tmul x y z := by
  simpa only [neg_one_smul, map_neg, map_one] using tmul_smul_mid (-1) x y z

/-- Negation commutes with the ternary product in the third variable. -/
@[simp, grind =]
theorem tmul_neg_right (x y z : X) : tmul x y (-z) = -tmul x y z := by
  simpa only [neg_one_smul] using tmul_smul_right (-1) x y z

/-- Subtraction distributes over the ternary product in the first variable. -/
theorem sub_tmul (x₁ x₂ y z : X) : tmul (x₁ - x₂) y z = tmul x₁ y z - tmul x₂ y z := by
  rw [sub_eq_add_neg, tmul_add_left, neg_tmul, ← sub_eq_add_neg]

/-- Subtraction distributes over the ternary product in the middle variable. -/
theorem tmul_sub_mid (x y₁ y₂ z : X) : tmul x (y₁ - y₂) z = tmul x y₁ z - tmul x y₂ z := by
  rw [sub_eq_add_neg, tmul_add_mid, tmul_neg_mid, ← sub_eq_add_neg]

/-- Subtraction distributes over the ternary product in the third variable. -/
theorem tmul_sub_right (x y z₁ z₂ : X) : tmul x y (z₁ - z₂) = tmul x y z₁ - tmul x y z₂ := by
  rw [sub_eq_add_neg, tmul_add_right, tmul_neg_right, ← sub_eq_add_neg]

/-- Natural-number scalar multiples commute with the ternary product in the first variable. -/
@[simp, grind =]
theorem nsmul_tmul (n : ℕ) (x y z : X) : tmul (n • x) y z = n • tmul x y z := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, tmul_add_left, ih, succ_nsmul]

/-- Natural-number scalar multiples commute with the ternary product in the middle variable. -/
@[simp, grind =]
theorem tmul_nsmul_mid (n : ℕ) (x y z : X) : tmul x (n • y) z = n • tmul x y z := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, tmul_add_mid, ih, succ_nsmul]

/-- Natural-number scalar multiples commute with the ternary product in the third variable. -/
@[simp, grind =]
theorem tmul_nsmul_right (n : ℕ) (x y z : X) : tmul x y (n • z) = n • tmul x y z := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, tmul_add_right, ih, succ_nsmul]

/-- Integer scalar multiples commute with the ternary product in the first variable. -/
@[simp, grind =]
theorem zsmul_tmul (k : ℤ) (x y z : X) : tmul (k • x) y z = k • tmul x y z := by
  cases k with
  | ofNat n => simp
  | negSucc n => simp [negSucc_zsmul]

/-- Integer scalar multiples commute with the ternary product in the middle variable. -/
@[simp, grind =]
theorem tmul_zsmul_mid (k : ℤ) (x y z : X) : tmul x (k • y) z = k • tmul x y z := by
  cases k with
  | ofNat n => simp
  | negSucc n => simp [negSucc_zsmul]

/-- Integer scalar multiples commute with the ternary product in the third variable. -/
@[simp, grind =]
theorem tmul_zsmul_right (k : ℤ) (x y z : X) : tmul x y (k • z) = k • tmul x y z := by
  cases k with
  | ofNat n => simp
  | negSucc n => simp [negSucc_zsmul]

/-- Outer ternary associativity `(xyz)wv = xy(zwv)`. -/
theorem tmul_assoc_outer (x y z w v : X) : tmul (tmul x y z) w v = tmul x y (tmul z w v) :=
  (tmul_assoc_left x y z w v).trans (tmul_assoc_right x y z w v).symm

/-- `‖tmul x x x‖ > 0` if and only if `x ≠ 0`. -/
theorem norm_tmul_self_pos_iff (x : X) : 0 < ‖tmul x x x‖ ↔ x ≠ 0 := by
  rw [norm_tmul_self]
  exact ⟨fun h ↦ norm_ne_zero_iff.mp (fun hx0 ↦ by simp [hx0] at h),
    fun h ↦ pow_pos (norm_pos_iff.mpr h) 3⟩

/-- If `tmul x x x = 0`, then `x = 0`. -/
theorem eq_zero_of_tmul_self_eq_zero {x : X} (hx : tmul x x x = 0) : x = 0 := by
  by_contra hne
  have hpos : 0 < ‖tmul x x x‖ := (norm_tmul_self_pos_iff x).mpr hne
  rw [hx, norm_zero] at hpos
  exact lt_irrefl 0 hpos

/-- The ternary product `tmul : X → X → X → X` is jointly continuous. -/
theorem continuous_tmul : Continuous (fun p : X × X × X ↦ tmul p.1 p.2.1 p.2.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀, z₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := ‖x₀‖ + ‖y₀‖ + ‖z₀‖ + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨min 1 (ε / (3 * M ^ 2)), lt_min zero_lt_one (div_pos hε (by positivity)), ?_⟩
  rintro ⟨x, y, z⟩ hdist
  rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, dist_eq_norm, dist_eq_norm,
    dist_eq_norm] at hdist
  rcases hdist with ⟨hx, hy, hz⟩
  have hx1 : ‖x - x₀‖ ≤ 1 := (hx.trans_le (min_le_left _ _)).le
  have hy1 : ‖y - y₀‖ ≤ 1 := (hy.trans_le (min_le_left _ _)).le
  have hz1 : ‖z - z₀‖ ≤ 1 := (hz.trans_le (min_le_left _ _)).le
  have hx_lt : ‖x - x₀‖ < ε / (3 * M ^ 2) := hx.trans_le (min_le_right _ _)
  have hy_lt : ‖y - y₀‖ < ε / (3 * M ^ 2) := hy.trans_le (min_le_right _ _)
  have hz_lt : ‖z - z₀‖ < ε / (3 * M ^ 2) := hz.trans_le (min_le_right _ _)
  have hx₀M : ‖x₀‖ ≤ M := by dsimp [M]; linarith [norm_nonneg y₀, norm_nonneg z₀]
  have hy₀M : ‖y₀‖ ≤ M := by dsimp [M]; linarith [norm_nonneg x₀, norm_nonneg z₀]
  have hz₀M : ‖z₀‖ ≤ M := by dsimp [M]; linarith [norm_nonneg x₀, norm_nonneg y₀]
  have hyM : ‖y‖ ≤ M := by
    calc ‖y‖ ≤ ‖y₀‖ + ‖y - y₀‖ := norm_le_insert' y y₀
      _ ≤ M := by dsimp [M]; linarith [norm_nonneg x₀, norm_nonneg z₀]
  have hzM : ‖z‖ ≤ M := by
    calc ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_le_insert' z z₀
      _ ≤ M := by dsimp [M]; linarith [norm_nonneg x₀, norm_nonneg y₀]
  have hdecomp : tmul x y z - tmul x₀ y₀ z₀ =
      tmul (x - x₀) y z + tmul x₀ (y - y₀) z + tmul x₀ y₀ (z - z₀) := by
    rw [sub_tmul, tmul_sub_mid, tmul_sub_right]
    abel
  rw [dist_eq_norm, hdecomp]
  have h1 : ‖tmul (x - x₀) y z‖ ≤ ‖x - x₀‖ * M ^ 2 := by
    calc ‖tmul (x - x₀) y z‖ ≤ ‖x - x₀‖ * ‖y‖ * ‖z‖ := norm_tmul_le _ _ _
      _ ≤ ‖x - x₀‖ * M * M := by gcongr
      _ = ‖x - x₀‖ * M ^ 2 := by ring
  have h2 : ‖tmul x₀ (y - y₀) z‖ ≤ ‖y - y₀‖ * M ^ 2 := by
    calc ‖tmul x₀ (y - y₀) z‖ ≤ ‖x₀‖ * ‖y - y₀‖ * ‖z‖ := norm_tmul_le _ _ _
      _ ≤ M * ‖y - y₀‖ * M := by gcongr
      _ = ‖y - y₀‖ * M ^ 2 := by ring
  have h3 : ‖tmul x₀ y₀ (z - z₀)‖ ≤ ‖z - z₀‖ * M ^ 2 := by
    calc ‖tmul x₀ y₀ (z - z₀)‖ ≤ ‖x₀‖ * ‖y₀‖ * ‖z - z₀‖ := norm_tmul_le _ _ _
      _ ≤ M * M * ‖z - z₀‖ := by gcongr
      _ = ‖z - z₀‖ * M ^ 2 := by ring
  have htri1 := norm_add_le (tmul (x - x₀) y z + tmul x₀ (y - y₀) z) (tmul x₀ y₀ (z - z₀))
  have htri2 := norm_add_le (tmul (x - x₀) y z) (tmul x₀ (y - y₀) z)
  have hsum : (‖x - x₀‖ + ‖y - y₀‖ + ‖z - z₀‖) * M ^ 2 < ε := by
    have hlt3 : ‖x - x₀‖ + ‖y - y₀‖ + ‖z - z₀‖ < 3 * (ε / (3 * M ^ 2)) := by linarith
    calc (‖x - x₀‖ + ‖y - y₀‖ + ‖z - z₀‖) * M ^ 2
        < 3 * (ε / (3 * M ^ 2)) * M ^ 2 := by gcongr
      _ = ε := by field_simp
  linarith

/-- Sequential convergence is preserved by the ternary product. -/
theorem tendsto_tmul {ι : Type*} {l : Filter ι} {a b c : ι → X} {x y z : X}
    (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y)) (hc : Tendsto c l (𝓝 z)) :
    Tendsto (fun i ↦ tmul (a i) (b i) (c i)) l (𝓝 (tmul x y z)) := by
  have hprod : Tendsto (fun i ↦ (a i, b i, c i)) l (𝓝 (x, y, z)) := by
    rw [nhds_prod_eq, nhds_prod_eq]
    exact ha.prodMk (hb.prodMk hc)
  exact (continuous_tmul.tendsto (x, y, z)).comp hprod

end AlgebraicAndNormLaws

end TernaryBanachAlgebra

section CStarAlgebraInstance

/-- Every complex $C^*$-algebra is canonically a complex ternary Banach algebra under the ternary
product `(x, y, z) ↦ x * star y * z`. -/
noncomputable instance (priority := 100) CStarAlgebra.toTernaryBanachAlgebra
    {A : Type u} [CStarAlgebra A] : TernaryBanachAlgebra A where
  tmul x y z := x * star y * z
  tmul_add_left x₁ x₂ y z := by simp [add_mul]
  tmul_add_mid x y₁ y₂ z := by simp [star_add, mul_add, add_mul]
  tmul_add_right x y z₁ z₂ := by simp [mul_add]
  tmul_smul_left c x y z := by simp
  tmul_smul_mid c x y z := by simp [star_smul]
  tmul_smul_right c x y z := by simp
  tmul_assoc_left x y z w v := by simp [star_mul, mul_assoc]
  tmul_assoc_right x y z w v := by simp [star_mul, mul_assoc]
  norm_tmul_le x y z := by
    calc ‖x * star y * z‖ ≤ ‖x * star y‖ * ‖z‖ := norm_mul_le _ z
      _ ≤ (‖x‖ * ‖star y‖) * ‖z‖ := mul_le_mul_of_nonneg_right (norm_mul_le x (star y))
          (norm_nonneg z)
      _ = ‖x‖ * ‖y‖ * ‖z‖ := by rw [norm_star]
  norm_tmul_self x := by
    by_cases hx : x = 0
    · subst hx; simp
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      set u : A := star x * x
      have hu_star : star u = u := by simp [u]
      have hu_norm : ‖u‖ = ‖x‖ * ‖x‖ := CStarRing.norm_star_mul_self
      have hu_pos : 0 < ‖u‖ := by rw [hu_norm]; positivity
      have hu2_norm : ‖u * u‖ = ‖u‖ * ‖u‖ := by
        calc ‖u * u‖ = ‖star u * u‖ := by rw [hu_star]
          _ = ‖u‖ * ‖u‖ := CStarRing.norm_star_mul_self
      have hu2_star : star (u * u) = u * u := by simp [hu_star]
      have hu3_le : ‖u * (u * u)‖ ≤ ‖u‖ ^ 3 := by
        calc ‖u * (u * u)‖ ≤ ‖u‖ * ‖u * u‖ := norm_mul_le u (u * u)
          _ = ‖u‖ * (‖u‖ * ‖u‖) := by rw [hu2_norm]
          _ = ‖u‖ ^ 3 := by ring
      have hu3_ge : ‖u‖ ^ 3 ≤ ‖u * (u * u)‖ := by
        have h4 : ‖u‖ ^ 4 ≤ ‖u * (u * u)‖ * ‖u‖ := by
          calc ‖u‖ ^ 4 = (‖u‖ * ‖u‖) * (‖u‖ * ‖u‖) := by ring
            _ = ‖u * u‖ * ‖u * u‖ := by rw [hu2_norm]
            _ = ‖star (u * u) * (u * u)‖ := CStarRing.norm_star_mul_self.symm
            _ = ‖(u * u) * (u * u)‖ := by rw [hu2_star]
            _ = ‖(u * (u * u)) * u‖ := by simp only [mul_assoc]
            _ ≤ ‖u * (u * u)‖ * ‖u‖ := norm_mul_le _ u
        have h4' : ‖u‖ ^ 3 * ‖u‖ ≤ ‖u * (u * u)‖ * ‖u‖ := by
          calc ‖u‖ ^ 3 * ‖u‖ = ‖u‖ ^ 4 := by ring
            _ ≤ ‖u * (u * u)‖ * ‖u‖ := h4
        exact le_of_mul_le_mul_right h4' hu_pos
      have hu3 : ‖u * (u * u)‖ = ‖u‖ ^ 3 := le_antisymm hu3_le hu3_ge
      have hsq : ‖x * star x * x‖ ^ 2 = (‖x‖ ^ 3) ^ 2 := by
        calc ‖x * star x * x‖ ^ 2 = ‖x * star x * x‖ * ‖x * star x * x‖ := sq _
          _ = ‖star (x * star x * x) * (x * star x * x)‖ := CStarRing.norm_star_mul_self.symm
          _ = ‖u * (u * u)‖ := by
              have hprod : star (x * star x * x) * (x * star x * x) = u * (u * u) := by
                simp only [u, star_mul, star_star, mul_assoc]
              rw [hprod]
          _ = ‖u‖ ^ 3 := hu3
          _ = (‖x‖ * ‖x‖) ^ 3 := by rw [hu_norm]
          _ = (‖x‖ ^ 3) ^ 2 := by ring
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Evaluation of the canonical ternary product on a complex $C^*$-algebra. -/
@[simp, grind =]
theorem CStarAlgebra.toTernaryBanachAlgebra_tmul {A : Type*} [CStarAlgebra A] (x y z : A) :
    TernaryBanachAlgebra.tmul x y z = x * star y * z :=
  rfl

end CStarAlgebraInstance

section TernaryMorphismsAndDerivations

open TernaryBanachAlgebra

/-- A map `f : X → Y` between ternary Banach algebras is **ternary multiplicative** if
`f (tmul x y z) = tmul (f x) (f y) (f z)` for all `x, y, z : X`. -/
def IsTernaryMultiplicative {X : Type u} {Y : Type v}
    [TernaryBanachAlgebra X] [TernaryBanachAlgebra Y] (f : X → Y) : Prop :=
  ∀ x y z : X, f (tmul x y z) = tmul (f x) (f y) (f z)

/-- Definitional equality for `IsTernaryMultiplicative`. -/
theorem isTernaryMultiplicative_def {X : Type u} {Y : Type v}
    [TernaryBanachAlgebra X] [TernaryBanachAlgebra Y] (f : X → Y) :
    IsTernaryMultiplicative f = ∀ x y z : X, f (tmul x y z) = tmul (f x) (f y) (f z) :=
  rfl

/-- Characterization of `IsTernaryMultiplicative`. -/
theorem isTernaryMultiplicative_iff {X : Type u} {Y : Type v}
    [TernaryBanachAlgebra X] [TernaryBanachAlgebra Y] (f : X → Y) :
    IsTernaryMultiplicative f ↔ ∀ x y z : X, f (tmul x y z) = tmul (f x) (f y) (f z) :=
  Iff.rfl

/-- A map `D : X → Y` satisfies the **ternary `h`-derivation** Leibniz rule (for `h : X → Y`) if
`D (tmul x y z) = tmul (D x) (h y) (h z) + tmul (h x) (D y) (h z) + tmul (h x) (h y) (D z)`
for all `x, y, z : X`. Note that this predicate records only the ternary Leibniz identity and does
not assume `ℂ`-linearity. -/
def IsTernaryHomDerivationAt {X : Type u} {Y : Type v}
    [TernaryBanachAlgebra X] [TernaryBanachAlgebra Y] (h D : X → Y) : Prop :=
  ∀ x y z : X,
    D (tmul x y z) = tmul (D x) (h y) (h z) + tmul (h x) (D y) (h z) + tmul (h x) (h y) (D z)

/-- Definitional equality for `IsTernaryHomDerivationAt`. -/
theorem isTernaryHomDerivationAt_def {X : Type u} {Y : Type v}
    [TernaryBanachAlgebra X] [TernaryBanachAlgebra Y] (h D : X → Y) :
    IsTernaryHomDerivationAt h D =
      ∀ x y z : X,
        D (tmul x y z) =
          tmul (D x) (h y) (h z) + tmul (h x) (D y) (h z) + tmul (h x) (h y) (D z) :=
  rfl

/-- Characterization of `IsTernaryHomDerivationAt`. -/
theorem isTernaryHomDerivationAt_iff {X : Type u} {Y : Type v}
    [TernaryBanachAlgebra X] [TernaryBanachAlgebra Y] (h D : X → Y) :
    IsTernaryHomDerivationAt h D ↔
      ∀ x y z : X,
        D (tmul x y z) =
          tmul (D x) (h y) (h z) + tmul (h x) (D y) (h z) + tmul (h x) (h y) (D z) :=
  Iff.rfl

/-- A map `D : X → X` on a ternary Banach algebra satisfies the **ternary derivation** Leibniz
rule if `D (tmul x y z) = tmul (D x) y z + tmul x (D y) z + tmul x y (D z)` for all `x, y, z : X`.
Note that this predicate records only the ternary Leibniz identity and does not assume
`ℂ`-linearity. -/
def IsTernaryDerivation {X : Type u} [TernaryBanachAlgebra X] (D : X → X) : Prop :=
  IsTernaryHomDerivationAt id D

/-- Definitional equality for `IsTernaryDerivation`. -/
theorem isTernaryDerivation_def {X : Type u} [TernaryBanachAlgebra X] (D : X → X) :
    IsTernaryDerivation D = IsTernaryHomDerivationAt id D :=
  rfl

/-- Characterization of `IsTernaryDerivation`. -/
theorem isTernaryDerivation_iff {X : Type u} [TernaryBanachAlgebra X] (D : X → X) :
    IsTernaryDerivation D ↔
      ∀ x y z : X, D (tmul x y z) = tmul (D x) y z + tmul x (D y) z + tmul x y (D z) :=
  Iff.rfl

/-- The identity map on any ternary Banach algebra is ternary multiplicative. -/
theorem isTernaryMultiplicative_id (X : Type u) [TernaryBanachAlgebra X] :
    IsTernaryMultiplicative (id : X → X) :=
  fun _ _ _ ↦ rfl

/-- The zero map between ternary Banach algebras is ternary multiplicative. -/
theorem isTernaryMultiplicative_zero (X : Type u) (Y : Type v)
    [TernaryBanachAlgebra X] [TernaryBanachAlgebra Y] :
    IsTernaryMultiplicative (0 : X → Y) := by
  intro _ _ _
  simp

/-- The zero map is a ternary `h`-derivation for every map `h : X → Y`. -/
theorem isTernaryHomDerivationAt_zero {X : Type u} {Y : Type v}
    [TernaryBanachAlgebra X] [TernaryBanachAlgebra Y] (h : X → Y) :
    IsTernaryHomDerivationAt h (0 : X → Y) := by
  intro _ _ _
  simp

/-- Doubling on `ℂ` is not ternary multiplicative (`2 * (1 * 1 * 1) = 2 ≠ 8`). -/
theorem not_isTernaryMultiplicative_two_smul_complex :
    ¬ IsTernaryMultiplicative (fun z : ℂ ↦ (2 : ℂ) * z) := by
  intro h
  have h1 := h 1 1 1
  simp only [CStarAlgebra.toTernaryBanachAlgebra_tmul, star_one, mul_one] at h1
  norm_num at h1

end TernaryMorphismsAndDerivations
