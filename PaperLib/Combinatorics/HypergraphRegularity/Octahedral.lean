module

public import TauCeti.Combinatorics.Hypergraph.Energy

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Chebyshev

/-!
# Gowers Octahedral Norm and Quasirandom 3-Uniform Hypergraphs

For a finite vertex type `V` and a real `3`-tensor `f : V → V → V → ℝ`, quasirandomness and
triadic discrepancy are governed by the eighth power of the Gowers `B_{2, 2, 2}` (or `U^3` box)
octahedral functional,
`octahedralNormPow8 f = (∑ x, y, z : Fin 2 → V, ∏ a, b, c : Fin 2, f (x a) (y b) (z c)) / |V| ^ 6`.

This module develops `3`-tensor box linear forms, triadic pair-weight linear forms, and the
octahedral functional in `TauCeti`, together with octahedral quasirandomness and quantitative
triadic and box discrepancy bounds for `3`-uniform hypergraphs in `TauCeti.UniformHypergraph`:

1. **Box, triadic, and octahedral `3`-tensor functionals**: definitions, zero/empty evaluations,
   factorization of `1`-variable box forms through `2`-variable triadic forms, and the explicit
   `8`-factor vertex expansion of `octahedralNormPow8`.
2. **Fiber sum-of-squares identities and three-step Gowers–Cauchy–Schwarz**: folding coordinates
   expresses `octahedralNormPow8 f` as an average of squares, yielding nonnegativity, degree-`8`
   homogeneity, domination of `[-1, 1]`-valued triadic pair-weight forms and `1`-variable box forms
   via three iterated applications of Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`), and exact zero
   characterizations.
3. **Hypergraph centered `3`-tensors, pair-relation triangles, and discrepancy**: for a `3`-uniform
   hypergraph `H : UniformHypergraph 3 V` and density parameter `p : ℝ`, `octahedralNormPow8` of
   `H.centeredTensor3 p` controls hyperedge counts across arbitrary directed triangle sets
   `pairTriangles G₀₁ G₀₂ G₁₂` and Cartesian `3`-boxes `H.boxEdges A`, with `p = H.boxDensity` on
   the full box providing mean-zero centering, alongside separation and `[Nontrivial]` witnesses.

## Main declarations

* `TauCeti.boxLinearForm3`, `TauCeti.triadicLinearForm3`,
  `TauCeti.boxLinearForm3_eq_triadicLinearForm3`: normalized `1`-variable box and `2`-variable
  triadic linear forms of a real `3`-tensor and their factorization identity.
* `TauCeti.octahedralNormPow8`, `TauCeti.octahedralNormPow8_eq_sum_eight`,
  `TauCeti.octahedralNormPow8_eq_sum_sq`, `TauCeti.octahedralNormPow8_eq_sum_sq_mid`,
  `TauCeti.octahedralNormPow8_nonneg`: eighth power of the Gowers octahedral norm, explicit
  `8`-factor expansion, fiber sum-of-squares identities, and nonnegativity.
* `TauCeti.triadicLinearForm3_pow_eight_le_octahedralNormPow8`,
  `TauCeti.boxLinearForm3_pow_eight_le_octahedralNormPow8`: three-step Gowers–Cauchy–Schwarz
  inequalities for bounded triadic pair weights and `1`-variable box weights.
* `TauCeti.octahedralNormPow8_eq_zero_iff`,
  `TauCeti.octahedralNormPow8_eq_zero_iff_forall_triadicLinearForm3`: exact vanishing criteria.
* `TauCeti.pairTriangles`: ordered vertex triples supported on three pair relations
  `G₀₁, G₀₂, G₁₂ ⊆ V × V`.
* `TauCeti.UniformHypergraph.centeredTensor3`,
  `TauCeti.UniformHypergraph.IsOctahedralQuasirandom`: centered `3`-tensor at density `p` and
  `(p, ε)`-octahedral quasirandomness of a `3`-uniform hypergraph.
* `TauCeti.UniformHypergraph.abs_card_filter_pairTriangles_sub_pow_eight_le`,
  `TauCeti.UniformHypergraph.abs_card_boxEdges_sub_pow_eight_le`,
  `TauCeti.UniformHypergraph.IsOctahedralQuasirandom.abs_card_filter_pairTriangles_sub_le`,
  `TauCeti.UniformHypergraph.IsOctahedralQuasirandom.abs_card_boxEdges_sub_le`: eighth-power and
  `ε`-scale discrepancy bounds for triangle sets and Cartesian `3`-boxes.
* `TauCeti.UniformHypergraph.isOctahedralQuasirandom_empty_zero`,
  `TauCeti.UniformHypergraph.octahedralNormPow8_centeredTensor3_empty_half`,
  `TauCeti.UniformHypergraph.not_isOctahedralQuasirandom_empty_half_zero`,
  `TauCeti.UniformHypergraph.not_isOctahedralQuasirandom_complete_zero`,
  `TauCeti.UniformHypergraph.exists_isOctahedralQuasirandom`,
  `TauCeti.UniformHypergraph.exists_not_isOctahedralQuasirandom`: non-vacuity and separation
  witnesses.
-/

public section

open Finset

namespace TauCeti

/-! ### Box linear forms, triadic linear forms, and the octahedral functional -/

section TensorForms

variable {V : Type*} [Fintype V]

/-- The normalized **box linear form** of a real `3`-tensor `f : V → V → V → ℝ` against three
`1`-variable weight functions `u, v, w : V → ℝ`,
`(∑ x, ∑ y, ∑ z, f x y z * u x * v y * w z) / |V| ^ 3` (equal to `0` when `V` is empty). -/
noncomputable def boxLinearForm3 (f : V → V → V → ℝ) (u v w : V → ℝ) : ℝ :=
  (∑ x : V, ∑ y : V, ∑ z : V, f x y z * u x * v y * w z) / (Fintype.card V : ℝ) ^ 3

/-- Unfolding identity for `TauCeti.boxLinearForm3`. -/
theorem boxLinearForm3_def (f : V → V → V → ℝ) (u v w : V → ℝ) :
    boxLinearForm3 f u v w =
      (∑ x : V, ∑ y : V, ∑ z : V, f x y z * u x * v y * w z) / (Fintype.card V : ℝ) ^ 3 :=
  (rfl)

/-- The box linear form of the zero `3`-tensor vanishes. -/
@[simp, grind =]
theorem boxLinearForm3_zero (u v w : V → ℝ) :
    boxLinearForm3 (0 : V → V → V → ℝ) u v w = 0 := by simp [boxLinearForm3]

/-- On an empty vertex type, `TauCeti.boxLinearForm3` vanishes. -/
@[simp, grind =]
theorem boxLinearForm3_of_isEmpty [IsEmpty V] (f : V → V → V → ℝ) (u v w : V → ℝ) :
    boxLinearForm3 f u v w = 0 := by simp [boxLinearForm3]

/-- The normalized **triadic pair-weight linear form** of a real `3`-tensor `f : V → V → V → ℝ`
against three `2`-variable pair-weight functions `α, β, γ : V → V → ℝ`,
`(∑ x, ∑ y, ∑ z, f x y z * α x y * β x z * γ y z) / |V| ^ 3` (equal to `0` when `V` is empty). -/
noncomputable def triadicLinearForm3 (f : V → V → V → ℝ) (α β γ : V → V → ℝ) : ℝ :=
  (∑ x : V, ∑ y : V, ∑ z : V, f x y z * α x y * β x z * γ y z) / (Fintype.card V : ℝ) ^ 3

/-- Unfolding identity for `TauCeti.triadicLinearForm3`. -/
theorem triadicLinearForm3_def (f : V → V → V → ℝ) (α β γ : V → V → ℝ) :
    triadicLinearForm3 f α β γ =
      (∑ x : V, ∑ y : V, ∑ z : V, f x y z * α x y * β x z * γ y z) / (Fintype.card V : ℝ) ^ 3 :=
  (rfl)

/-- The triadic pair-weight linear form of the zero `3`-tensor vanishes. -/
@[simp, grind =]
theorem triadicLinearForm3_zero (α β γ : V → V → ℝ) :
    triadicLinearForm3 (0 : V → V → V → ℝ) α β γ = 0 := by simp [triadicLinearForm3]

/-- On an empty vertex type, `TauCeti.triadicLinearForm3` vanishes. -/
@[simp, grind =]
theorem triadicLinearForm3_of_isEmpty [IsEmpty V] (f : V → V → V → ℝ) (α β γ : V → V → ℝ) :
    triadicLinearForm3 f α β γ = 0 := by simp [triadicLinearForm3]

/-- Every `1`-variable box linear form `boxLinearForm3 f u v w` is an instance of
`triadicLinearForm3` with factored pair weights `α(x, y) = u(x) v(y)`, `β(x, z) = 1`, and
`γ(y, z) = w(z)`. -/
theorem boxLinearForm3_eq_triadicLinearForm3 (f : V → V → V → ℝ) (u v w : V → ℝ) :
    boxLinearForm3 f u v w =
      triadicLinearForm3 f (fun x y ↦ u x * v y) (fun _ _ ↦ 1) (fun _ z ↦ w z) := by
  rw [boxLinearForm3_def, triadicLinearForm3_def]
  congr 1
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ by ring

/-- The **Gowers octahedral functional** (eighth power of the Gowers `B_{2, 2, 2}` / `U^3` box
norm) of a real `3`-tensor `f : V → V → V → ℝ`, normalized by `|V| ^ 6` (equal to `0` when `V` is
empty). -/
noncomputable def octahedralNormPow8 (f : V → V → V → ℝ) : ℝ :=
  (∑ x : Fin 2 → V, ∑ y : Fin 2 → V, ∑ z : Fin 2 → V,
    ∏ a : Fin 2, ∏ b : Fin 2, ∏ c : Fin 2, f (x a) (y b) (z c)) / (Fintype.card V : ℝ) ^ 6

/-- Unfolding identity for `TauCeti.octahedralNormPow8`. -/
theorem octahedralNormPow8_def (f : V → V → V → ℝ) :
    octahedralNormPow8 f =
      (∑ x : Fin 2 → V, ∑ y : Fin 2 → V, ∑ z : Fin 2 → V,
        ∏ a : Fin 2, ∏ b : Fin 2, ∏ c : Fin 2, f (x a) (y b) (z c)) /
        (Fintype.card V : ℝ) ^ 6 :=
  (rfl)

/-- Explicit `8`-factor expansion of `TauCeti.octahedralNormPow8` over six vertex coordinates
`x₀, x₁, y₀, y₁, z₀, z₁ ∈ V`. -/
theorem octahedralNormPow8_eq_sum_eight (f : V → V → V → ℝ) :
    octahedralNormPow8 f =
      (∑ x₀ : V, ∑ x₁ : V, ∑ y₀ : V, ∑ y₁ : V, ∑ z₀ : V, ∑ z₁ : V,
        f x₀ y₀ z₀ * f x₀ y₀ z₁ * f x₀ y₁ z₀ * f x₀ y₁ z₁ *
          f x₁ y₀ z₀ * f x₁ y₀ z₁ * f x₁ y₁ z₀ * f x₁ y₁ z₁) /
        (Fintype.card V : ℝ) ^ 6 := by
  rw [octahedralNormPow8_def]
  congr 1
  rw [← (piFinTwoEquiv fun _ ↦ V).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x₀ _ ↦ sum_congr rfl fun x₁ _ ↦ ?_
  rw [← (piFinTwoEquiv fun _ ↦ V).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun y₀ _ ↦ sum_congr rfl fun y₁ _ ↦ ?_
  rw [← (piFinTwoEquiv fun _ ↦ V).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun z₀ _ ↦ sum_congr rfl fun z₁ _ ↦ ?_
  simp only [Fin.prod_univ_two, piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one]
  ring

/-- On an empty vertex type, `TauCeti.octahedralNormPow8` vanishes. -/
@[simp, grind =]
theorem octahedralNormPow8_of_isEmpty [IsEmpty V] (f : V → V → V → ℝ) :
    octahedralNormPow8 f = 0 := by
  rw [octahedralNormPow8_eq_sum_eight]
  simp

/-! ### Fiber sum-of-squares identities, positivity, and three-step Gowers–Cauchy–Schwarz -/

/-- **Sum-of-squares `z`-fiber identity.** Folding the third-coordinate pair `(z₀, z₁)` expresses
`octahedralNormPow8 f` as the normalized sum over `(x₀, x₁, y₀, y₁) ∈ V ^ 4` of the squares of
`∑ z, f x₀ y₀ z * f x₀ y₁ z * f x₁ y₀ z * f x₁ y₁ z`. -/
theorem octahedralNormPow8_eq_sum_sq (f : V → V → V → ℝ) :
    octahedralNormPow8 f =
      (∑ x₀ : V, ∑ x₁ : V, ∑ y₀ : V, ∑ y₁ : V,
        (∑ z : V, f x₀ y₀ z * f x₀ y₁ z * f x₁ y₀ z * f x₁ y₁ z) ^ 2) /
        (Fintype.card V : ℝ) ^ 6 := by
  rw [octahedralNormPow8_eq_sum_eight]
  congr 1
  refine sum_congr rfl fun x₀ _ ↦ sum_congr rfl fun x₁ _ ↦ ?_
  refine sum_congr rfl fun y₀ _ ↦ sum_congr rfl fun y₁ _ ↦ ?_
  rw [sq, sum_mul_sum]
  exact sum_congr rfl fun z₀ _ ↦ sum_congr rfl fun z₁ _ ↦ by ring

/-- **Sum-of-squares `y`-fiber identity.** Folding the middle-coordinate pair `(y₀, y₁)` expresses
`octahedralNormPow8 f` as the normalized sum over `(x₀, x₁, z₀, z₁) ∈ V ^ 4` of the squares of
`∑ y, f x₀ y z₀ * f x₁ y z₀ * f x₀ y z₁ * f x₁ y z₁`. -/
theorem octahedralNormPow8_eq_sum_sq_mid (f : V → V → V → ℝ) :
    octahedralNormPow8 f =
      (∑ x₀ : V, ∑ x₁ : V, ∑ z₀ : V, ∑ z₁ : V,
        (∑ y : V, f x₀ y z₀ * f x₁ y z₀ * f x₀ y z₁ * f x₁ y z₁) ^ 2) /
        (Fintype.card V : ℝ) ^ 6 := by
  rw [octahedralNormPow8_eq_sum_eight]
  congr 1
  refine sum_congr rfl fun x₀ _ ↦ sum_congr rfl fun x₁ _ ↦ ?_
  calc ∑ y₀ : V, ∑ y₁ : V, ∑ z₀ : V, ∑ z₁ : V,
          f x₀ y₀ z₀ * f x₀ y₀ z₁ * f x₀ y₁ z₀ * f x₀ y₁ z₁ *
            f x₁ y₀ z₀ * f x₁ y₀ z₁ * f x₁ y₁ z₀ * f x₁ y₁ z₁
      = ∑ y₀ : V, ∑ z₀ : V, ∑ z₁ : V, ∑ y₁ : V,
          f x₀ y₀ z₀ * f x₀ y₀ z₁ * f x₀ y₁ z₀ * f x₀ y₁ z₁ *
            f x₁ y₀ z₀ * f x₁ y₀ z₁ * f x₁ y₁ z₀ * f x₁ y₁ z₁ := by
        refine sum_congr rfl fun y₀ _ ↦ ?_
        rw [sum_comm]
        exact sum_congr rfl fun z₀ _ ↦ sum_comm
    _ = ∑ z₀ : V, ∑ z₁ : V, ∑ y₀ : V, ∑ y₁ : V,
          f x₀ y₀ z₀ * f x₀ y₀ z₁ * f x₀ y₁ z₀ * f x₀ y₁ z₁ *
            f x₁ y₀ z₀ * f x₁ y₀ z₁ * f x₁ y₁ z₀ * f x₁ y₁ z₁ := by
        rw [sum_comm]
        exact sum_congr rfl fun z₀ _ ↦ sum_comm
    _ = _ := by
        refine sum_congr rfl fun z₀ _ ↦ sum_congr rfl fun z₁ _ ↦ ?_
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun y₀ _ ↦ sum_congr rfl fun y₁ _ ↦ by ring

/-- The Gowers octahedral functional is nonnegative for every real `3`-tensor `f`. -/
theorem octahedralNormPow8_nonneg (f : V → V → V → ℝ) : 0 ≤ octahedralNormPow8 f := by
  rw [octahedralNormPow8_eq_sum_sq]
  positivity

/-- The Gowers octahedral functional of the zero `3`-tensor vanishes. -/
@[simp, grind =]
theorem octahedralNormPow8_zero : octahedralNormPow8 (0 : V → V → V → ℝ) = 0 := by
  rw [octahedralNormPow8_eq_sum_sq]
  simp

/-- Negating a `3`-tensor leaves its Gowers octahedral functional unchanged. -/
@[simp, grind =]
theorem octahedralNormPow8_neg (f : V → V → V → ℝ) :
    octahedralNormPow8 (-f) = octahedralNormPow8 f := by
  rw [octahedralNormPow8_eq_sum_sq, octahedralNormPow8_eq_sum_sq]
  congr 1
  refine sum_congr rfl fun x₀ _ ↦ sum_congr rfl fun x₁ _ ↦ ?_
  refine sum_congr rfl fun y₀ _ ↦ sum_congr rfl fun y₁ _ ↦ ?_
  congr 1
  exact sum_congr rfl fun z _ ↦ by simp only [Pi.neg_apply]; ring

/-- Scaling a `3`-tensor by `c : ℝ` multiplies `octahedralNormPow8` by `c ^ 8`. -/
@[simp, grind =]
theorem octahedralNormPow8_smul (c : ℝ) (f : V → V → V → ℝ) :
    octahedralNormPow8 (c • f) = c ^ 8 * octahedralNormPow8 f := by
  rw [octahedralNormPow8_eq_sum_sq, octahedralNormPow8_eq_sum_sq, ← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun x₀ _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun x₁ _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun y₀ _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun y₁ _ ↦ ?_
  have hinner : ∑ z : V, (c • f) x₀ y₀ z * (c • f) x₀ y₁ z * (c • f) x₁ y₀ z * (c • f) x₁ y₁ z =
      c ^ 4 * ∑ z : V, f x₀ y₀ z * f x₀ y₁ z * f x₁ y₀ z * f x₁ y₁ z := by
    rw [mul_sum]
    exact sum_congr rfl fun z _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hinner]
  ring

/-- On a nonempty finite vertex type `V`, the octahedral functional of the constant `3`-tensor `c`
equals `c ^ 8`. -/
theorem octahedralNormPow8_const [Nonempty V] (c : ℝ) :
    octahedralNormPow8 (fun _ _ _ : V ↦ c) = c ^ 8 := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [octahedralNormPow8_eq_sum_sq]
  have hsum : ∑ _x₀ : V, ∑ _x₁ : V, ∑ _y₀ : V, ∑ _y₁ : V,
      (∑ _z : V, c * c * c * c) ^ 2 = c ^ 8 * (Fintype.card V : ℝ) ^ 6 := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [hsum, mul_div_cancel_right₀ _ (pow_ne_zero 6 hcard)]

private lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  nlinarith [abs_nonneg a, abs_nonneg b]

/-- Pointwise `[-1, 1]`-weighted Cauchy–Schwarz inequality on a finite index type: when
`|w i| ≤ 1` for every `i : ι`, `(∑ i, w i * g i) ^ 2 ≤ |ι| * ∑ i, (g i) ^ 2`. -/
private lemma weighted_sum_sq_le_card_mul_sum_sq {ι : Type*} [Fintype ι]
    (w g : ι → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    (∑ i : ι, w i * g i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (g i) ^ 2 := by
  calc (∑ i : ι, w i * g i) ^ 2
      ≤ (#(univ : Finset ι) : ℝ) * ∑ i : ι, (w i * g i) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (g i) ^ 2 := by
        rw [card_univ]
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) (by positivity)
        rw [mul_pow, ← sq_abs]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (hw i))

/-- First Cauchy–Schwarz step in Gowers–Cauchy–Schwarz: eliminating `γ(y, z)` over `V × V` and
expanding the square over `(x₀, x₁) ∈ V × V`. -/
private lemma triadic_cs_step1 (f : V → V → V → ℝ) (α β γ : V → V → ℝ)
    (hγ : ∀ y z, |γ y z| ≤ 1) :
    (∑ x : V, ∑ y : V, ∑ z : V, f x y z * α x y * β x z * γ y z) ^ 2 ≤
      (Fintype.card V : ℝ) ^ 2 *
        ∑ x₀ : V, ∑ x₁ : V, ∑ y : V, α x₀ y * α x₁ y *
          ∑ z : V, f x₀ y z * f x₁ y z * β x₀ z * β x₁ z := by
  have hrearr : ∑ x : V, ∑ y : V, ∑ z : V, f x y z * α x y * β x z * γ y z =
      ∑ y : V, ∑ z : V, γ y z * ∑ x : V, f x y z * α x y * β x z := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun x _ ↦ by ring
  have hcs := weighted_sum_sq_le_card_mul_sum_sq (ι := V × V)
    (fun p ↦ γ p.1 p.2) (fun p ↦ ∑ x : V, f x p.1 p.2 * α x p.1 * β x p.2) (fun p ↦ hγ p.1 p.2)
  simp_rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sq] at hcs
  rw [hrearr]
  refine hcs.trans_eq (congrArg _ ?_)
  calc ∑ y : V, ∑ z : V, (∑ x : V, f x y z * α x y * β x z) ^ 2
      = ∑ y : V, ∑ z : V, ∑ x₀ : V, ∑ x₁ : V,
          (f x₀ y z * α x₀ y * β x₀ z) * (f x₁ y z * α x₁ y * β x₁ z) := by
        refine sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ ?_
        rw [sq, sum_mul_sum]
    _ = ∑ y : V, ∑ x₀ : V, ∑ x₁ : V, ∑ z : V,
          (f x₀ y z * α x₀ y * β x₀ z) * (f x₁ y z * α x₁ y * β x₁ z) := by
        refine sum_congr rfl fun y _ ↦ ?_
        rw [sum_comm]
        exact sum_congr rfl fun x₀ _ ↦ sum_comm
    _ = ∑ x₀ : V, ∑ x₁ : V, ∑ y : V, ∑ z : V,
          (f x₀ y z * α x₀ y * β x₀ z) * (f x₁ y z * α x₁ y * β x₁ z) := by
        rw [sum_comm]
        exact sum_congr rfl fun x₀ _ ↦ sum_comm
    _ = _ := by
        refine sum_congr rfl fun x₀ _ ↦ sum_congr rfl fun x₁ _ ↦ sum_congr rfl fun y _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun z _ ↦ by ring

/-- Second Cauchy–Schwarz step in Gowers–Cauchy–Schwarz: eliminating `α(x₀, y) * α(x₁, y)` over
`(V × V) × V` and expanding the square over `(z₀, z₁) ∈ V × V`. -/
private lemma triadic_cs_step2 (f : V → V → V → ℝ) (α β : V → V → ℝ)
    (hα : ∀ x y, |α x y| ≤ 1) :
    (∑ x₀ : V, ∑ x₁ : V, ∑ y : V, α x₀ y * α x₁ y *
        ∑ z : V, f x₀ y z * f x₁ y z * β x₀ z * β x₁ z) ^ 2 ≤
      (Fintype.card V : ℝ) ^ 3 *
        ∑ x₀ : V, ∑ x₁ : V, ∑ z₀ : V, ∑ z₁ : V,
          β x₀ z₀ * β x₁ z₀ * β x₀ z₁ * β x₁ z₁ *
            ∑ y : V, f x₀ y z₀ * f x₁ y z₀ * f x₀ y z₁ * f x₁ y z₁ := by
  have hcs := weighted_sum_sq_le_card_mul_sum_sq (ι := (V × V) × V)
    (fun q ↦ α q.1.1 q.2 * α q.1.2 q.2)
    (fun q ↦ ∑ z : V, f q.1.1 q.2 z * f q.1.2 q.2 z * β q.1.1 z * β q.1.2 z)
    (fun q ↦ abs_mul_le_one (hα q.1.1 q.2) (hα q.1.2 q.2))
  have hcard : (Fintype.card ((V × V) × V) : ℝ) = (Fintype.card V : ℝ) ^ 3 := by
    simp only [Fintype.card_prod, Nat.cast_mul]; ring
  rw [hcard] at hcs
  simp_rw [Fintype.sum_prod_type] at hcs
  refine hcs.trans_eq (congrArg _ ?_)
  refine sum_congr rfl fun x₀ _ ↦ sum_congr rfl fun x₁ _ ↦ ?_
  calc ∑ y : V, (∑ z : V, f x₀ y z * f x₁ y z * β x₀ z * β x₁ z) ^ 2
      = ∑ y : V, ∑ z₀ : V, ∑ z₁ : V,
          (f x₀ y z₀ * f x₁ y z₀ * β x₀ z₀ * β x₁ z₀) *
            (f x₀ y z₁ * f x₁ y z₁ * β x₀ z₁ * β x₁ z₁) := by
        refine sum_congr rfl fun y _ ↦ ?_
        rw [sq, sum_mul_sum]
    _ = ∑ z₀ : V, ∑ z₁ : V, ∑ y : V,
          (f x₀ y z₀ * f x₁ y z₀ * β x₀ z₀ * β x₁ z₀) *
            (f x₀ y z₁ * f x₁ y z₁ * β x₀ z₁ * β x₁ z₁) := by
        rw [sum_comm]
        exact sum_congr rfl fun z₀ _ ↦ sum_comm
    _ = _ := by
        refine sum_congr rfl fun z₀ _ ↦ sum_congr rfl fun z₁ _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun y _ ↦ by ring

/-- Third Cauchy–Schwarz step in Gowers–Cauchy–Schwarz: eliminating the `β`-quartet over
`(V × V) × (V × V)` to reach the `y`-fiber sum of squares of `f`. -/
private lemma triadic_cs_step3 (f : V → V → V → ℝ) (β : V → V → ℝ)
    (hβ : ∀ x z, |β x z| ≤ 1) :
    (∑ x₀ : V, ∑ x₁ : V, ∑ z₀ : V, ∑ z₁ : V,
        β x₀ z₀ * β x₁ z₀ * β x₀ z₁ * β x₁ z₁ *
          ∑ y : V, f x₀ y z₀ * f x₁ y z₀ * f x₀ y z₁ * f x₁ y z₁) ^ 2 ≤
      (Fintype.card V : ℝ) ^ 4 *
        ∑ x₀ : V, ∑ x₁ : V, ∑ z₀ : V, ∑ z₁ : V,
          (∑ y : V, f x₀ y z₀ * f x₁ y z₀ * f x₀ y z₁ * f x₁ y z₁) ^ 2 := by
  have hcs := weighted_sum_sq_le_card_mul_sum_sq (ι := (V × V) × (V × V))
    (fun r ↦ β r.1.1 r.2.1 * β r.1.2 r.2.1 * β r.1.1 r.2.2 * β r.1.2 r.2.2)
    (fun r ↦ ∑ y : V, f r.1.1 y r.2.1 * f r.1.2 y r.2.1 * f r.1.1 y r.2.2 * f r.1.2 y r.2.2)
    (fun r ↦ abs_mul_le_one
      (abs_mul_le_one (abs_mul_le_one (hβ r.1.1 r.2.1) (hβ r.1.2 r.2.1)) (hβ r.1.1 r.2.2))
      (hβ r.1.2 r.2.2))
  have hcard : (Fintype.card ((V × V) × (V × V)) : ℝ) = (Fintype.card V : ℝ) ^ 4 := by
    simp only [Fintype.card_prod, Nat.cast_mul]; ring
  rw [hcard] at hcs
  simp_rw [Fintype.sum_prod_type] at hcs
  exact hcs

/-- **Unnormalized Gowers–Cauchy–Schwarz inequality.** For any real `3`-tensor `f` and pair weights
`α, β, γ : V → V → ℝ` bounded in absolute value by `1`, the eighth power of the unnormalized
triadic sum is at most `octahedralNormPow8 f * |V| ^ 24`. -/
theorem abs_sum_triadic_pow_eight_le (f : V → V → V → ℝ) (α β γ : V → V → ℝ)
    (hα : ∀ x y, |α x y| ≤ 1) (hβ : ∀ x z, |β x z| ≤ 1) (hγ : ∀ y z, |γ y z| ≤ 1) :
    |∑ x : V, ∑ y : V, ∑ z : V, f x y z * α x y * β x z * γ y z| ^ 8 ≤
      octahedralNormPow8 f * (Fintype.card V : ℝ) ^ 24 := by
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    simp
  · have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV
    set N : ℝ := (Fintype.card V : ℝ)
    set S : ℝ := ∑ x : V, ∑ y : V, ∑ z : V, f x y z * α x y * β x z * γ y z
    set T₁ : ℝ := ∑ x₀ : V, ∑ x₁ : V, ∑ y : V, α x₀ y * α x₁ y *
      ∑ z : V, f x₀ y z * f x₁ y z * β x₀ z * β x₁ z
    set T₂ : ℝ := ∑ x₀ : V, ∑ x₁ : V, ∑ z₀ : V, ∑ z₁ : V,
      β x₀ z₀ * β x₁ z₀ * β x₀ z₁ * β x₁ z₁ *
        ∑ y : V, f x₀ y z₀ * f x₁ y z₀ * f x₀ y z₁ * f x₁ y z₁
    set T₃ : ℝ := ∑ x₀ : V, ∑ x₁ : V, ∑ z₀ : V, ∑ z₁ : V,
      (∑ y : V, f x₀ y z₀ * f x₁ y z₀ * f x₀ y z₁ * f x₁ y z₁) ^ 2
    have h1 : S ^ 2 ≤ N ^ 2 * T₁ := triadic_cs_step1 f α β γ hγ
    have h2 : T₁ ^ 2 ≤ N ^ 3 * T₂ := triadic_cs_step2 f α β hα
    have h3 : T₂ ^ 2 ≤ N ^ 4 * T₃ := triadic_cs_step3 f β hβ
    have hS4 : S ^ 4 ≤ N ^ 7 * T₂ := by
      calc S ^ 4 = (S ^ 2) ^ 2 := by ring
        _ ≤ (N ^ 2 * T₁) ^ 2 := pow_le_pow_left₀ (sq_nonneg S) h1 2
        _ = N ^ 4 * T₁ ^ 2 := by ring
        _ ≤ N ^ 4 * (N ^ 3 * T₂) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = N ^ 7 * T₂ := by ring
    have hS8 : S ^ 8 ≤ N ^ 18 * T₃ := by
      calc S ^ 8 = (S ^ 4) ^ 2 := by ring
        _ ≤ (N ^ 7 * T₂) ^ 2 := pow_le_pow_left₀ (by positivity) hS4 2
        _ = N ^ 14 * T₂ ^ 2 := by ring
        _ ≤ N ^ 14 * (N ^ 4 * T₃) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = N ^ 18 * T₃ := by ring
    have habs8 : |S| ^ 8 = S ^ 8 := by
      calc |S| ^ 8 = (|S| ^ 2) ^ 4 := by ring
        _ = (S ^ 2) ^ 4 := by rw [sq_abs]
        _ = S ^ 8 := by ring
    rw [habs8, octahedralNormPow8_eq_sum_sq_mid]
    have hpow : N ^ 24 = N ^ 6 * N ^ 18 := by ring
    rw [hpow, div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ (pow_ne_zero 6 hN),
      mul_comm]
    exact hS8

/-- **Gowers–Cauchy–Schwarz inequality for triadic pair weights.** For any real `3`-tensor `f` on a
finite vertex type `V` and any pair weights `α, β, γ : V → V → ℝ` bounded pointwise in `[-1, 1]`,
`|triadicLinearForm3 f α β γ| ^ 8 ≤ octahedralNormPow8 f`. -/
theorem triadicLinearForm3_pow_eight_le_octahedralNormPow8 (f : V → V → V → ℝ)
    (α β γ : V → V → ℝ) (hα : ∀ x y, |α x y| ≤ 1) (hβ : ∀ x z, |β x z| ≤ 1)
    (hγ : ∀ y z, |γ y z| ≤ 1) :
    |triadicLinearForm3 f α β γ| ^ 8 ≤ octahedralNormPow8 f := by
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    simp
  · have hN : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
    have hN3 : 0 ≤ (Fintype.card V : ℝ) ^ 3 := by positivity
    have hpos : 0 < ((Fintype.card V : ℝ) ^ 3) ^ 8 := by positivity
    rw [triadicLinearForm3_def, abs_div, abs_of_nonneg hN3, div_pow, div_le_iff₀ hpos]
    calc |∑ x : V, ∑ y : V, ∑ z : V, f x y z * α x y * β x z * γ y z| ^ 8
        ≤ octahedralNormPow8 f * (Fintype.card V : ℝ) ^ 24 :=
          abs_sum_triadic_pow_eight_le f α β γ hα hβ hγ
      _ = octahedralNormPow8 f * ((Fintype.card V : ℝ) ^ 3) ^ 8 := by ring

/-- **Octahedral domination of `1`-variable box linear forms.** For any real `3`-tensor `f` on a
finite vertex type `V` and any `1`-variable weights `u, v, w : V → ℝ` bounded pointwise in
`[-1, 1]`, `|boxLinearForm3 f u v w| ^ 8 ≤ octahedralNormPow8 f`. -/
theorem boxLinearForm3_pow_eight_le_octahedralNormPow8 (f : V → V → V → ℝ) (u v w : V → ℝ)
    (hu : ∀ x, |u x| ≤ 1) (hv : ∀ y, |v y| ≤ 1) (hw : ∀ z, |w z| ≤ 1) :
    |boxLinearForm3 f u v w| ^ 8 ≤ octahedralNormPow8 f := by
  rw [boxLinearForm3_eq_triadicLinearForm3]
  exact triadicLinearForm3_pow_eight_le_octahedralNormPow8 f _ _ _
    (fun x y ↦ abs_mul_le_one (hu x) (hv y)) (fun _ _ ↦ by norm_num) (fun _ z ↦ hw z)

private lemma eq_zero_of_forall_boxLinearForm3_eq_zero {f : V → V → V → ℝ}
    (h : ∀ u v w : V → ℝ, (∀ x, |u x| ≤ 1) → (∀ y, |v y| ≤ 1) → (∀ z, |w z| ≤ 1) →
      boxLinearForm3 f u v w = 0)
    (x₀ y₀ z₀ : V) : f x₀ y₀ z₀ = 0 := by
  classical
  have : Nonempty V := ⟨x₀⟩
  have hN : (Fintype.card V : ℝ) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let u : V → ℝ := fun x ↦ if x = x₀ then 1 else 0
  let v : V → ℝ := fun y ↦ if y = y₀ then 1 else 0
  let w : V → ℝ := fun z ↦ if z = z₀ then 1 else 0
  have hbox := h u v w (fun x ↦ by dsimp [u]; split_ifs <;> norm_num)
    (fun y ↦ by dsimp [v]; split_ifs <;> norm_num) (fun z ↦ by dsimp [w]; split_ifs <;> norm_num)
  rw [boxLinearForm3_def, div_eq_zero_iff] at hbox
  have hsum : ∑ x : V, ∑ y : V, ∑ z : V, f x y z * u x * v y * w z = f x₀ y₀ z₀ := by
    simp [u, v, w]
  rw [hsum] at hbox
  exact hbox.resolve_right hN

/-- **Exact zero characterization of the octahedral functional.** For any real `3`-tensor `f` on a
finite vertex type `V`, `octahedralNormPow8 f = 0` if and only if `f x y z = 0` for all
`x, y, z : V`. -/
theorem octahedralNormPow8_eq_zero_iff {f : V → V → V → ℝ} :
    octahedralNormPow8 f = 0 ↔ ∀ x y z, f x y z = 0 := by
  refine ⟨fun h0 ↦ eq_zero_of_forall_boxLinearForm3_eq_zero fun u v w hu hv hw ↦ ?_, fun hf ↦ ?_⟩
  · have hle := boxLinearForm3_pow_eight_le_octahedralNormPow8 f u v w hu hv hw
    rw [h0] at hle
    exact abs_eq_zero.mp (eq_zero_of_pow_eq_zero (le_antisymm hle (by positivity)))
  · have hfeq : f = 0 := by ext x y z; exact hf x y z
    rw [hfeq, octahedralNormPow8_zero]

/-- **Characterization of zero octahedral norm via bounded triadic forms.** The octahedral
functional `octahedralNormPow8 f` vanishes if and only if `triadicLinearForm3 f α β γ = 0` for all
`[-1, 1]`-bounded pair weights `α, β, γ : V → V → ℝ`. -/
theorem octahedralNormPow8_eq_zero_iff_forall_triadicLinearForm3 {f : V → V → V → ℝ} :
    octahedralNormPow8 f = 0 ↔
      ∀ α β γ : V → V → ℝ,
        (∀ x y, |α x y| ≤ 1) → (∀ x z, |β x z| ≤ 1) → (∀ y z, |γ y z| ≤ 1) →
          triadicLinearForm3 f α β γ = 0 := by
  refine ⟨fun h0 α β γ hα hβ hγ ↦ ?_, fun htri ↦ octahedralNormPow8_eq_zero_iff.mpr ?_⟩
  · have hle := triadicLinearForm3_pow_eight_le_octahedralNormPow8 f α β γ hα hβ hγ
    rw [h0] at hle
    exact abs_eq_zero.mp (eq_zero_of_pow_eq_zero (le_antisymm hle (by positivity)))
  · refine eq_zero_of_forall_boxLinearForm3_eq_zero fun u v w hu hv hw ↦ ?_
    rw [boxLinearForm3_eq_triadicLinearForm3]
    exact htri _ _ _ (fun x y ↦ abs_mul_le_one (hu x) (hv y))
      (fun _ _ ↦ by norm_num) (fun _ z ↦ hw z)

end TensorForms

/-! ### Directed triangles on three pair relations -/

section PairTriangles

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of ordered vertex triples `(x, y, z) ∈ V × V × V` supported on three directed pair
relations `G₀₁, G₀₂, G₁₂ ⊆ V × V`, namely those satisfying `(x, y) ∈ G₀₁`, `(x, z) ∈ G₀₂`, and
`(y, z) ∈ G₁₂`. -/
def pairTriangles (G₀₁ G₀₂ G₁₂ : Finset (V × V)) : Finset (V × V × V) :=
  univ.filter fun t ↦ (t.1, t.2.1) ∈ G₀₁ ∧ (t.1, t.2.2) ∈ G₀₂ ∧ (t.2.1, t.2.2) ∈ G₁₂

/-- Unfolding identity for `TauCeti.pairTriangles`. -/
theorem pairTriangles_def (G₀₁ G₀₂ G₁₂ : Finset (V × V)) :
    pairTriangles G₀₁ G₀₂ G₁₂ =
      univ.filter fun t ↦ (t.1, t.2.1) ∈ G₀₁ ∧ (t.1, t.2.2) ∈ G₀₂ ∧ (t.2.1, t.2.2) ∈ G₁₂ :=
  (rfl)

/-- Membership characterization for `TauCeti.pairTriangles`. -/
@[simp, grind =]
theorem mem_pairTriangles_iff {G₀₁ G₀₂ G₁₂ : Finset (V × V)} {t : V × V × V} :
    t ∈ pairTriangles G₀₁ G₀₂ G₁₂ ↔
      (t.1, t.2.1) ∈ G₀₁ ∧ (t.1, t.2.2) ∈ G₀₂ ∧ (t.2.1, t.2.2) ∈ G₁₂ := by
  simp [pairTriangles]

/-- For Cartesian pair relations `A₀ ×ˢ A₁`, `A₀ ×ˢ A₂`, and `A₁ ×ˢ A₂`, `pairTriangles` equals the
Cartesian `3`-box `A₀ ×ˢ A₁ ×ˢ A₂`. -/
@[simp, grind =]
theorem pairTriangles_product (A₀ A₁ A₂ : Finset V) :
    pairTriangles (A₀ ×ˢ A₁) (A₀ ×ˢ A₂) (A₁ ×ˢ A₂) = A₀ ×ˢ A₁ ×ˢ A₂ := by
  ext ⟨x, y, z⟩
  simp only [mem_pairTriangles_iff, mem_product]
  tauto

/-- The triangle set of three Cartesian pair relations `A₀ ×ˢ A₁`, `A₀ ×ˢ A₂`, `A₁ ×ˢ A₂` has
cardinality `#A₀ * #A₁ * #A₂`. -/
theorem card_pairTriangles_product (A₀ A₁ A₂ : Finset V) :
    #(pairTriangles (A₀ ×ˢ A₁) (A₀ ×ˢ A₂) (A₁ ×ˢ A₂)) = #A₀ * #A₁ * #A₂ := by
  rw [pairTriangles_product, card_product, card_product, mul_assoc]

end PairTriangles

/-! ### Centered `3`-tensors, octahedral quasirandomness, and discrepancy of `3`-graphs -/

namespace UniformHypergraph

section CenteredTensor

variable {V : Type*} [DecidableEq V]

/-- The **centered `3`-tensor** of a `3`-uniform hypergraph `H` at density parameter `p : ℝ`,
assigning `(1 : ℝ) - p` when `{x, y, z} ∈ H.edges` and `-p` otherwise. -/
noncomputable def centeredTensor3 (H : UniformHypergraph 3 V) (p : ℝ) (x y z : V) : ℝ :=
  (if ({x, y, z} : Finset V) ∈ H.edges then 1 else 0) - p

/-- Unfolding identity for `TauCeti.UniformHypergraph.centeredTensor3`. -/
theorem centeredTensor3_def (H : UniformHypergraph 3 V) (p : ℝ) (x y z : V) :
    H.centeredTensor3 p x y z = (if ({x, y, z} : Finset V) ∈ H.edges then 1 else 0) - p :=
  (rfl)

/-- Evaluation of `centeredTensor3` on an edge-forming triple `{x, y, z} ∈ H.edges`. -/
theorem centeredTensor3_of_mem {H : UniformHypergraph 3 V} {p : ℝ} {x y z : V}
    (h : ({x, y, z} : Finset V) ∈ H.edges) :
    H.centeredTensor3 p x y z = 1 - p := by simp [centeredTensor3, h]

/-- Evaluation of `centeredTensor3` on a non-edge triple `{x, y, z} ∉ H.edges`. -/
theorem centeredTensor3_of_notMem {H : UniformHypergraph 3 V} {p : ℝ} {x y z : V}
    (h : ({x, y, z} : Finset V) ∉ H.edges) :
    H.centeredTensor3 p x y z = -p := by simp [centeredTensor3, h]

/-- On the empty `3`-uniform hypergraph, `centeredTensor3` is identically `-p`. -/
@[simp, grind =]
theorem centeredTensor3_empty (p : ℝ) (x y z : V) :
    (empty 3 V).centeredTensor3 p x y z = -p := by
  rw [centeredTensor3_def, edges_empty]
  simp

/-- Any triple repeating its first two coordinates evaluates to `-p` under `centeredTensor3`. -/
@[simp, grind =]
theorem centeredTensor3_self_left (H : UniformHypergraph 3 V) (p : ℝ) (x z : V) :
    H.centeredTensor3 p x x z = -p := by
  refine centeredTensor3_of_notMem fun hmem ↦ ?_
  have hcard := H.edge_card _ hmem
  have hle : #({x, x, z} : Finset V) ≤ 2 := by rw [insert_idem]; exact card_le_two
  omega

/-- Any triple repeating its first and third coordinates evaluates to `-p` under `centeredTensor3`.
-/
@[simp, grind =]
theorem centeredTensor3_self_mid (H : UniformHypergraph 3 V) (p : ℝ) (x y : V) :
    H.centeredTensor3 p x y x = -p := by
  refine centeredTensor3_of_notMem fun hmem ↦ ?_
  have hcard := H.edge_card _ hmem
  have heq : ({x, y, x} : Finset V) = {x, y} := by ext v; simp [or_comm]
  rw [heq] at hcard
  have hle : #({x, y} : Finset V) ≤ 2 := card_le_two
  omega

/-- Any triple repeating its last two coordinates evaluates to `-p` under `centeredTensor3`. -/
@[simp, grind =]
theorem centeredTensor3_self_right (H : UniformHypergraph 3 V) (p : ℝ) (x y : V) :
    H.centeredTensor3 p x y y = -p := by
  refine centeredTensor3_of_notMem fun hmem ↦ ?_
  have hcard := H.edge_card _ hmem
  have heq : ({x, y, y} : Finset V) = {x, y} := by ext v; simp
  rw [heq] at hcard
  have hle : #({x, y} : Finset V) ≤ 2 := card_le_two
  omega

/-- Symmetry of `centeredTensor3` under swapping the first two vertex arguments. -/
theorem centeredTensor3_comm_left (H : UniformHypergraph 3 V) (p : ℝ) (x y z : V) :
    H.centeredTensor3 p y x z = H.centeredTensor3 p x y z := by
  simp only [centeredTensor3_def, insert_comm y x {z}]

/-- Symmetry of `centeredTensor3` under swapping the last two vertex arguments. -/
theorem centeredTensor3_comm_right (H : UniformHypergraph 3 V) (p : ℝ) (x y z : V) :
    H.centeredTensor3 p x z y = H.centeredTensor3 p x y z := by
  have hpair : ({z, y} : Finset V) = {y, z} := pair_comm z y
  simp only [centeredTensor3_def, hpair]

/-- Symmetry of `centeredTensor3` under swapping the first and third vertex arguments. -/
theorem centeredTensor3_comm_outer (H : UniformHypergraph 3 V) (p : ℝ) (x y z : V) :
    H.centeredTensor3 p z y x = H.centeredTensor3 p x y z := by
  rw [centeredTensor3_comm_left, centeredTensor3_comm_right, centeredTensor3_comm_left]

/-- Cyclic permutation invariance of `centeredTensor3`. -/
theorem centeredTensor3_rotate (H : UniformHypergraph 3 V) (p : ℝ) (x y z : V) :
    H.centeredTensor3 p y z x = H.centeredTensor3 p x y z := by
  rw [centeredTensor3_comm_right, centeredTensor3_comm_left]

private lemma image_univ_fin3 (x : Fin 3 → V) :
    (univ : Finset (Fin 3)).image x = {x 0, x 1, x 2} := by
  ext v
  simp [Fin.exists_fin_succ, eq_comm]

/-- The cardinality of `H.boxEdges A` for a `3`-uniform hypergraph `H` equals the number of ordered
triples in `A 0 ×ˢ A 1 ×ˢ A 2` whose underlying vertex set belongs to `H.edges`. -/
theorem card_boxEdges_eq_card_filter_product (H : UniformHypergraph 3 V)
    (A : Fin 3 → Finset V) :
    #(H.boxEdges A) =
      #((A 0 ×ˢ A 1 ×ˢ A 2).filter fun t ↦ ({t.1, t.2.1, t.2.2} : Finset V) ∈ H.edges) := by
  refine card_bij (fun x _ ↦ (x 0, x 1, x 2))
    (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_) (fun ⟨a, b, c⟩ ht ↦ ?_)
  · obtain ⟨hA, he⟩ := mem_boxEdges.mp hx
    rw [image_univ_fin3] at he
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hA 0, mem_product.mpr ⟨hA 1, hA 2⟩⟩, he⟩
  · simp only [Prod.mk.injEq] at h
    funext ⟨i, hi⟩
    rcases i with _ | _ | _ | i <;> [exact h.1; exact h.2.1; exact h.2.2; omega]
  · simp only [mem_filter, mem_product] at ht
    refine ⟨Fin.cons a (Fin.cons b (Fin.cons c finZeroElim)), mem_boxEdges.mpr ⟨?_, ?_⟩, rfl⟩
    · rintro ⟨_ | _ | _ | i, hi⟩ <;> [exact ht.1.1; exact ht.1.2.1; exact ht.1.2.2; omega]
    · rw [image_univ_fin3]
      exact ht.2

end CenteredTensor

/-! ### Octahedral quasirandomness and quantitative discrepancy bounds -/

section Quasirandom

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A `3`-uniform hypergraph `H` on a finite vertex type `V` is **`(p, ε)`-octahedrally
quasirandom** if `octahedralNormPow8 (H.centeredTensor3 p) ≤ ε`. -/
def IsOctahedralQuasirandom (H : UniformHypergraph 3 V) (p ε : ℝ) : Prop :=
  octahedralNormPow8 (H.centeredTensor3 p) ≤ ε

/-- Unfolding identity for `TauCeti.UniformHypergraph.IsOctahedralQuasirandom`. -/
theorem isOctahedralQuasirandom_def (H : UniformHypergraph 3 V) (p ε : ℝ) :
    H.IsOctahedralQuasirandom p ε = (octahedralNormPow8 (H.centeredTensor3 p) ≤ ε) :=
  (rfl)

/-- Defining inequality for `TauCeti.UniformHypergraph.IsOctahedralQuasirandom`. -/
@[simp, grind =]
theorem isOctahedralQuasirandom_iff {H : UniformHypergraph 3 V} {p ε : ℝ} :
    H.IsOctahedralQuasirandom p ε ↔ octahedralNormPow8 (H.centeredTensor3 p) ≤ ε :=
  Iff.rfl

/-- Monotonicity of `(p, ε)`-octahedral quasirandomness in the tolerance `ε`. -/
theorem IsOctahedralQuasirandom.mono {H : UniformHypergraph 3 V} {p ε₁ ε₂ : ℝ}
    (h : H.IsOctahedralQuasirandom p ε₁) (hε : ε₁ ≤ ε₂) :
    H.IsOctahedralQuasirandom p ε₂ :=
  h.trans hε

/-- Any tolerance `ε` witnessing `H.IsOctahedralQuasirandom p ε` is nonnegative. -/
theorem IsOctahedralQuasirandom.nonneg {H : UniformHypergraph 3 V} {p ε : ℝ}
    (h : H.IsOctahedralQuasirandom p ε) : 0 ≤ ε :=
  (octahedralNormPow8_nonneg _).trans h

/-- **Octahedral control of triadic pair-triangle discrepancy.** For any three directed pair
relations `G₀₁, G₀₂, G₁₂ ⊆ V × V`, the eighth power of the deviation between the number of
hyperedge-forming ordered triangles in `pairTriangles G₀₁ G₀₂ G₁₂` and `p * #(pairTriangles ...)`
is bounded by `octahedralNormPow8 (H.centeredTensor3 p) * |V| ^ 24`. -/
theorem abs_card_filter_pairTriangles_sub_pow_eight_le (H : UniformHypergraph 3 V) (p : ℝ)
    (G₀₁ G₀₂ G₁₂ : Finset (V × V)) :
    |(#((pairTriangles G₀₁ G₀₂ G₁₂).filter
          fun t ↦ ({t.1, t.2.1, t.2.2} : Finset V) ∈ H.edges) : ℝ) -
        p * #(pairTriangles G₀₁ G₀₂ G₁₂)| ^ 8 ≤
      octahedralNormPow8 (H.centeredTensor3 p) * (Fintype.card V : ℝ) ^ 24 := by
  let α : V → V → ℝ := fun x y ↦ if (x, y) ∈ G₀₁ then 1 else 0
  let β : V → V → ℝ := fun x z ↦ if (x, z) ∈ G₀₂ then 1 else 0
  let γ : V → V → ℝ := fun y z ↦ if (y, z) ∈ G₁₂ then 1 else 0
  have hα : ∀ x y, |α x y| ≤ 1 := fun x y ↦ by dsimp [α]; split_ifs <;> norm_num
  have hβ : ∀ x z, |β x z| ≤ 1 := fun x z ↦ by dsimp [β]; split_ifs <;> norm_num
  have hγ : ∀ y z, |γ y z| ≤ 1 := fun y z ↦ by dsimp [γ]; split_ifs <;> norm_num
  have hsum : ∑ x : V, ∑ y : V, ∑ z : V, H.centeredTensor3 p x y z * α x y * β x z * γ y z =
      (#((pairTriangles G₀₁ G₀₂ G₁₂).filter
          fun t ↦ ({t.1, t.2.1, t.2.2} : Finset V) ∈ H.edges) : ℝ) -
        p * #(pairTriangles G₀₁ G₀₂ G₁₂) := by
    have hprod : ∑ x : V, ∑ y : V, ∑ z : V, H.centeredTensor3 p x y z * α x y * β x z * γ y z =
        ∑ t : V × V × V,
          if t ∈ pairTriangles G₀₁ G₀₂ G₁₂ then H.centeredTensor3 p t.1 t.2.1 t.2.2 else 0 := by
      simp_rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ ?_
      by_cases h01 : (x, y) ∈ G₀₁ <;> by_cases h02 : (x, z) ∈ G₀₂ <;>
        by_cases h12 : (y, z) ∈ G₁₂ <;> simp [α, β, γ, h01, h02, h12]
    rw [hprod, ← sum_filter, filter_mem_eq_inter, univ_inter]
    simp_rw [centeredTensor3_def]
    rw [sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul, mul_comm _ p]
  rw [← hsum]
  exact abs_sum_triadic_pow_eight_le (H.centeredTensor3 p) α β γ hα hβ hγ

/-- **Octahedral control of Cartesian `3`-box discrepancy.** For any `3`-tuple of vertex subsets
`A : Fin 3 → Finset V`, the eighth power of `|#(H.boxEdges A) - p * ∏ i, #(A i)|` is at most
`octahedralNormPow8 (H.centeredTensor3 p) * |V| ^ 24`. -/
theorem abs_card_boxEdges_sub_pow_eight_le (H : UniformHypergraph 3 V) (p : ℝ)
    (A : Fin 3 → Finset V) :
    |(#(H.boxEdges A) : ℝ) - p * ∏ i, (#(A i) : ℝ)| ^ 8 ≤
      octahedralNormPow8 (H.centeredTensor3 p) * (Fintype.card V : ℝ) ^ 24 := by
  have h := abs_card_filter_pairTriangles_sub_pow_eight_le H p (A 0 ×ˢ A 1) (A 0 ×ˢ A 2)
    (A 1 ×ˢ A 2)
  rw [card_pairTriangles_product, pairTriangles_product,
    ← card_boxEdges_eq_card_filter_product H A] at h
  have hprod : (∏ i : Fin 3, (#(A i) : ℝ)) = (#(A 0) * #(A 1) * #(A 2) : ℕ) := by
    rw [Fin.prod_univ_three]
    push_cast
    ring
  rwa [hprod]

/-- Under `(p, ε ^ 8)`-octahedral quasirandomness with `0 ≤ ε`, the hyperedge discrepancy across
any directed triangle set `pairTriangles G₀₁ G₀₂ G₁₂` is at most `ε * |V| ^ 3`. -/
theorem IsOctahedralQuasirandom.abs_card_filter_pairTriangles_sub_le
    {H : UniformHypergraph 3 V} {p ε : ℝ}
    (hH : H.IsOctahedralQuasirandom p (ε ^ 8)) (hε : 0 ≤ ε)
    (G₀₁ G₀₂ G₁₂ : Finset (V × V)) :
    |(#((pairTriangles G₀₁ G₀₂ G₁₂).filter
          fun t ↦ ({t.1, t.2.1, t.2.2} : Finset V) ∈ H.edges) : ℝ) -
        p * #(pairTriangles G₀₁ G₀₂ G₁₂)| ≤
      ε * (Fintype.card V : ℝ) ^ 3 := by
  refine le_of_pow_le_pow_left₀ (by positivity : 8 ≠ 0) (by positivity) ?_
  calc |(#((pairTriangles G₀₁ G₀₂ G₁₂).filter
            fun t ↦ ({t.1, t.2.1, t.2.2} : Finset V) ∈ H.edges) : ℝ) -
          p * #(pairTriangles G₀₁ G₀₂ G₁₂)| ^ 8
      ≤ octahedralNormPow8 (H.centeredTensor3 p) * (Fintype.card V : ℝ) ^ 24 :=
        abs_card_filter_pairTriangles_sub_pow_eight_le H p G₀₁ G₀₂ G₁₂
    _ ≤ ε ^ 8 * (Fintype.card V : ℝ) ^ 24 :=
        mul_le_mul_of_nonneg_right hH (by positivity)
    _ = (ε * (Fintype.card V : ℝ) ^ 3) ^ 8 := by ring

/-- Under `(p, ε ^ 8)`-octahedral quasirandomness with `0 ≤ ε`, the hyperedge discrepancy across
every Cartesian `3`-box `A : Fin 3 → Finset V` is at most `ε * |V| ^ 3`. -/
theorem IsOctahedralQuasirandom.abs_card_boxEdges_sub_le
    {H : UniformHypergraph 3 V} {p ε : ℝ}
    (hH : H.IsOctahedralQuasirandom p (ε ^ 8)) (hε : 0 ≤ ε)
    (A : Fin 3 → Finset V) :
    |(#(H.boxEdges A) : ℝ) - p * ∏ i, (#(A i) : ℝ)| ≤
      ε * (Fintype.card V : ℝ) ^ 3 := by
  refine le_of_pow_le_pow_left₀ (by positivity : 8 ≠ 0) (by positivity) ?_
  calc |(#(H.boxEdges A) : ℝ) - p * ∏ i, (#(A i) : ℝ)| ^ 8
      ≤ octahedralNormPow8 (H.centeredTensor3 p) * (Fintype.card V : ℝ) ^ 24 :=
        abs_card_boxEdges_sub_pow_eight_le H p A
    _ ≤ ε ^ 8 * (Fintype.card V : ℝ) ^ 24 :=
        mul_le_mul_of_nonneg_right hH (by positivity)
    _ = (ε * (Fintype.card V : ℝ) ^ 3) ^ 8 := by ring

/-- At the global ordered edge fraction `p = H.boxDensity (fun _ ↦ univ)`, the centered `3`-tensor
`H.centeredTensor3 p` has global mean zero against constant unit weights. -/
theorem boxLinearForm3_centeredTensor3_boxDensity_univ (H : UniformHypergraph 3 V) :
    boxLinearForm3 (H.centeredTensor3 (H.boxDensity fun _ ↦ univ))
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) = 0 := by
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    simp
  · have hN : (Fintype.card V : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr hV)
    rw [boxLinearForm3_def]
    have hsum : ∑ x : V, ∑ y : V, ∑ z : V,
          H.centeredTensor3 (H.boxDensity fun _ ↦ univ) x y z * 1 * 1 * 1 =
        (#(H.boxEdges fun _ ↦ univ) : ℝ) -
          (H.boxDensity fun _ ↦ univ : ℝ) * (Fintype.card V : ℝ) ^ 3 := by
      have hcard := H.card_boxEdges_eq_card_filter_product (fun _ ↦ univ)
      have huniv : (univ ×ˢ univ ×ˢ univ : Finset (V × V × V)) = univ := by
        ext ⟨x, y, z⟩; simp
      rw [huniv] at hcard
      simp only [centeredTensor3_def, mul_one, sum_sub_distrib, sum_const, card_univ,
        nsmul_eq_mul]
      have hite : ∑ x : V, ∑ y : V, ∑ z : V,
            (if ({x, y, z} : Finset V) ∈ H.edges then (1 : ℝ) else 0) =
          (#(univ.filter fun t : V × V × V ↦ ({t.1, t.2.1, t.2.2} : Finset V) ∈ H.edges) : ℝ) := by
        rw [← sum_boole]
        simp_rw [Fintype.sum_prod_type]
      rw [hite, ← hcard]
      ring
    rw [hsum, boxDensity_def]
    simp only [Fin.prod_univ_three, card_univ]
    push_cast
    have hpow : (Fintype.card V : ℝ) * Fintype.card V * Fintype.card V =
        (Fintype.card V : ℝ) ^ 3 := by ring
    rw [hpow, div_mul_cancel₀ _ hN, sub_self, zero_div]

/-- Specialization of `IsOctahedralQuasirandom.abs_card_filter_pairTriangles_sub_le` to the global
ordered edge fraction `p = H.boxDensity (fun _ ↦ univ)`. -/
theorem IsOctahedralQuasirandom.abs_card_filter_pairTriangles_sub_boxDensity_univ_le
    {H : UniformHypergraph 3 V} {ε : ℝ}
    (hH : H.IsOctahedralQuasirandom (H.boxDensity fun _ ↦ univ) (ε ^ 8)) (hε : 0 ≤ ε)
    (G₀₁ G₀₂ G₁₂ : Finset (V × V)) :
    |(#((pairTriangles G₀₁ G₀₂ G₁₂).filter
          fun t ↦ ({t.1, t.2.1, t.2.2} : Finset V) ∈ H.edges) : ℝ) -
        H.boxDensity (fun _ ↦ univ) * #(pairTriangles G₀₁ G₀₂ G₁₂)| ≤
      ε * (Fintype.card V : ℝ) ^ 3 :=
  hH.abs_card_filter_pairTriangles_sub_le hε G₀₁ G₀₂ G₁₂

/-- Specialization of `IsOctahedralQuasirandom.abs_card_boxEdges_sub_le` to the global ordered edge
fraction `p = H.boxDensity (fun _ ↦ univ)`. -/
theorem IsOctahedralQuasirandom.abs_card_boxEdges_sub_boxDensity_univ_le
    {H : UniformHypergraph 3 V} {ε : ℝ}
    (hH : H.IsOctahedralQuasirandom (H.boxDensity fun _ ↦ univ) (ε ^ 8)) (hε : 0 ≤ ε)
    (A : Fin 3 → Finset V) :
    |(#(H.boxEdges A) : ℝ) - H.boxDensity (fun _ ↦ univ) * ∏ i, (#(A i) : ℝ)| ≤
      ε * (Fintype.card V : ℝ) ^ 3 :=
  hH.abs_card_boxEdges_sub_le hε A

/-! ### Non-vacuity and separation witnesses -/

/-- At `p = 0`, the centered `3`-tensor of the empty `3`-uniform hypergraph has octahedral norm
`0`. -/
@[simp, grind =]
theorem octahedralNormPow8_centeredTensor3_empty_zero :
    octahedralNormPow8 ((empty 3 V).centeredTensor3 0) = 0 := by
  have hzero : (empty 3 V).centeredTensor3 0 = 0 := by ext x y z; simp
  rw [hzero, octahedralNormPow8_zero]

/-- The empty `3`-uniform hypergraph is `(0, 0)`-octahedrally quasirandom on every finite vertex
type `V`. -/
theorem isOctahedralQuasirandom_empty_zero : (empty 3 V).IsOctahedralQuasirandom 0 0 := by
  simp

/-- On any nonempty finite vertex type `V`, the octahedral functional of `(empty 3 V)` centered at
density `p` equals `p ^ 8`. -/
theorem octahedralNormPow8_centeredTensor3_empty [Nonempty V] (p : ℝ) :
    octahedralNormPow8 ((empty 3 V).centeredTensor3 p) = p ^ 8 := by
  have hconst : (empty 3 V).centeredTensor3 p = fun _ _ _ ↦ -p := by ext x y z; simp
  rw [hconst, octahedralNormPow8_const]
  ring

/-- On any nonempty finite vertex type `V`, the empty `3`-uniform hypergraph is
`(p, 0)`-octahedrally quasirandom if and only if `p = 0`. -/
theorem isOctahedralQuasirandom_empty_zero_iff [Nonempty V] {p : ℝ} :
    (empty 3 V).IsOctahedralQuasirandom p 0 ↔ p = 0 := by
  rw [isOctahedralQuasirandom_iff, octahedralNormPow8_centeredTensor3_empty]
  exact ⟨fun h ↦ eq_zero_of_pow_eq_zero (le_antisymm h (by positivity)), fun hp ↦ by simp [hp]⟩

/-- On any nonempty finite vertex type `V`, centering the empty `3`-uniform hypergraph at density
`1 / 2` produces octahedral functional `1 / 256`. -/
theorem octahedralNormPow8_centeredTensor3_empty_half [Nonempty V] :
    octahedralNormPow8 ((empty 3 V).centeredTensor3 (1 / 2)) = 1 / 256 := by
  rw [octahedralNormPow8_centeredTensor3_empty]
  norm_num

/-- On any nonempty finite vertex type `V`, the empty `3`-uniform hypergraph is not
`(1 / 2, 0)`-octahedrally quasirandom. -/
theorem not_isOctahedralQuasirandom_empty_half_zero [Nonempty V] :
    ¬(empty 3 V).IsOctahedralQuasirandom (1 / 2) 0 := by
  rw [isOctahedralQuasirandom_empty_zero_iff]
  norm_num

/-- Whenever `3 ≤ Fintype.card V`, the complete `3`-uniform hypergraph `complete 3 V` is not
`(p, 0)`-octahedrally quasirandom for any density parameter `p : ℝ`, because distinct triples take
value `1 - p` while diagonal triples take value `-p`. -/
theorem not_isOctahedralQuasirandom_complete_zero (hV : 3 ≤ Fintype.card V) (p : ℝ) :
    ¬(complete 3 V).IsOctahedralQuasirandom p 0 := by
  intro hq
  rw [isOctahedralQuasirandom_iff] at hq
  have hzero := octahedralNormPow8_eq_zero_iff.mp
    (le_antisymm hq (octahedralNormPow8_nonneg _))
  obtain ⟨e, -, he⟩ := exists_subset_card_eq (s := (univ : Finset V)) (by simpa using hV)
  obtain ⟨x, y, z, -, -, -, rfl⟩ := card_eq_three.mp he
  have hdiag := hzero x x x
  rw [centeredTensor3_self_left] at hdiag
  have hedge := hzero x y z
  rw [centeredTensor3_of_mem (mem_edges_complete.mpr he)] at hedge
  linarith

end Quasirandom

section Witnesses

/-- On every nontrivial finite vertex type `V`, there exists a `3`-uniform hypergraph `H` and a
unique density parameter `p : ℝ` at which `H` is `(p, 0)`-octahedrally quasirandom. -/
theorem exists_isOctahedralQuasirandom (V : Type*) [Fintype V] [DecidableEq V] [Nontrivial V] :
    ∃ (H : UniformHypergraph 3 V) (p : ℝ),
      H.IsOctahedralQuasirandom p 0 ∧ ∀ q, H.IsOctahedralQuasirandom q 0 ↔ q = p :=
  ⟨empty 3 V, 0, isOctahedralQuasirandom_empty_zero, fun _ ↦ isOctahedralQuasirandom_empty_zero_iff⟩

/-- On every nontrivial finite vertex type `V`, there exist a `3`-uniform hypergraph `H` and a
density parameter `p : ℝ` such that `H` is not `(p, 0)`-octahedrally quasirandom. -/
theorem exists_not_isOctahedralQuasirandom (V : Type*) [Fintype V] [DecidableEq V]
    [Nontrivial V] :
    ∃ (H : UniformHypergraph 3 V) (p : ℝ), ¬H.IsOctahedralQuasirandom p 0 :=
  ⟨empty 3 V, 1 / 2, not_isOctahedralQuasirandom_empty_half_zero⟩

/-- On `Fin 3`, the complete `3`-uniform hypergraph `complete 3 (Fin 3)` (which has a nonempty edge
set) is not `(p, 0)`-octahedrally quasirandom at its own ordered edge fraction
`p = (complete 3 (Fin 3)).boxDensity (fun _ ↦ univ)`. -/
theorem not_isOctahedralQuasirandom_complete_fin3_boxDensity_zero :
    ¬(complete 3 (Fin 3)).IsOctahedralQuasirandom
      ((complete 3 (Fin 3)).boxDensity fun _ ↦ univ) 0 :=
  not_isOctahedralQuasirandom_complete_zero (by decide) _

end Witnesses

end UniformHypergraph

end TauCeti
