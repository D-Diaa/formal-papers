module

public import PaperLib.Algebra.HsiangAlgebra.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Basic Structure Theory of Metrized and Radial Hsiang Algebras

Foundational structural theorems for Euclidean metrized commutative real algebras and exact radial
Hsiang algebras (`HsiangAlgebra` namespace):

1. **Symmetric metric representation and self-adjointness**:
   - `HsiangAlgebra.IsEuclideanMetric.existsUnique_repr`: finite-dimensional Riesz representation
     for linear functionals under `IsEuclideanMetric`.
   - `HsiangAlgebra.IsInvariantMetric.isAdjointPair_mulLeft` and
     `HsiangAlgebra.IsInvariantMetric.isSymmetric_mulLeft`: symmetry of `LinearMap.mulLeft ℝ x`
     with respect to an invariant metric.
2. **Idempotent existence in Euclidean metrized commutative algebras**:
   - `HsiangAlgebra.exists_cubicForm_ne_zero_of_mul_ne_zero`: complete polarization of the cubic
     form $u(x) = \frac{1}{6} B(x^2, x)$ shows $u \not\equiv 0$ whenever multiplication is nonzero.
   - `HsiangAlgebra.exists_ne_zero_idempotent_of_cubicForm_ne_zero` and
     `HsiangAlgebra.exists_ne_zero_idempotent_of_mul_ne_zero`: every finite-dimensional commutative
     Euclidean metrized algebra with nonzero multiplication admits a nonzero idempotent.
3. **Exact radial Hsiang fundamentals and linearized quartic identity**:
   - `HsiangAlgebra.IsExactRadialHsiang.quartic_eq`,
     `HsiangAlgebra.IsExactRadialHsiang.trace_eq_zero`.
   - `HsiangAlgebra.quartic_eq_iff_linearized`,
     `HsiangAlgebra.isExactRadialHsiang_iff_quartic_op`: equivalence between
     $B(x^2, x^3) = \theta B(x, x) B(x^2, x)$ and the polarized operator law
     $4 (x^3 \cdot x) + x^2 \cdot x^2 = 3 \theta B(x, x) x^2 + 2 \theta B(x^2, x) x$.
   - `HsiangAlgebra.IsExactRadialHsiang.idempotent_norm`: every nonzero idempotent $c$ satisfies
     $B(c, c) = 1 / \theta$ (and $B(c, c) = 3 / 4$ in the normalized $\theta = 4/3$ case).
4. **Peirce decomposition, dimension formulas, and fusion rules**:
   - `HsiangAlgebra.peirce_orthog_of_ne`: distinct Peirce eigenspaces are `B`-orthogonal.
   - `HsiangAlgebra.peirce_cubic_on_ortho` and `HsiangAlgebra.peirceEigenspace_one_eq_span`:
     for a nonzero idempotent $c$ in an exact radial Hsiang algebra, $A_c(1) = \mathbb{R} c$
     (`finrank = 1`), and on $c^\perp$ the operator $L_c$ satisfies $(L_c + 1)(4 L_c^2 - 1) = 0$.
   - `HsiangAlgebra.peirce_decomp_exactRadialHsiang`, `HsiangAlgebra.peirceDecompEquiv`,
     `HsiangAlgebra.peirceDimHalf_eq`, and `HsiangAlgebra.finrank_eq_peirceDims`: orthogonal
     decomposition $A = A_c(1) \oplus A_c(-1) \oplus A_c(-1/2) \oplus A_c(1/2)$ and dimension laws
     $\dim A_c(1/2) = 2 n_1 + n_2 - 2$ and $\dim A = 3 n_1 + 2 n_2 - 1$.
   - `HsiangAlgebra.mul_self_of_mem_peirceNegOne`,
     `HsiangAlgebra.mul_mem_peirceHalf_of_mem_peirceNegOne_negHalf`,
     `HsiangAlgebra.mul_add_mem_peirceNegHalf`, `HsiangAlgebra.mul_mem_hidden_of_mem_hidden`,
     `HsiangAlgebra.peirceNegHalf_cube_formula`, and `HsiangAlgebra.idempotent_of_mem_peirceNegOne`:
     Peirce multiplication rules, cubic law on $A_c(-1/2)$, closure of $A_c(1) \oplus A_c(-1/2)$,
     and idempotent generation from $A_c(-1)$.

## Main declarations

- `HsiangAlgebra.IsEuclideanMetric.existsUnique_repr`,
  `HsiangAlgebra.IsInvariantMetric.isSymmetric_mulLeft`
- `HsiangAlgebra.exists_cubicForm_ne_zero_of_mul_ne_zero`,
  `HsiangAlgebra.exists_ne_zero_idempotent_of_cubicForm_ne_zero`,
  `HsiangAlgebra.exists_ne_zero_idempotent_of_mul_ne_zero`
- `HsiangAlgebra.quartic_eq_iff_linearized`,
  `HsiangAlgebra.isExactRadialHsiang_iff_quartic_op`,
  `HsiangAlgebra.IsExactRadialHsiang.idempotent_norm`
- `HsiangAlgebra.peirce_cubic_on_ortho`,
  `HsiangAlgebra.peirceEigenspace_one_eq_span`,
  `HsiangAlgebra.peirce_decomp_exactRadialHsiang`,
  `HsiangAlgebra.peirceDecompEquiv`,
  `HsiangAlgebra.peirceDimHalf_eq`,
  `HsiangAlgebra.finrank_eq_peirceDims`
- `HsiangAlgebra.mul_self_of_mem_peirceNegOne`,
  `HsiangAlgebra.mul_mem_peirceHalf_of_mem_peirceNegOne_negHalf`,
  `HsiangAlgebra.mul_add_mem_peirceNegHalf`,
  `HsiangAlgebra.mul_mem_hidden_of_mem_hidden`,
  `HsiangAlgebra.peirceNegHalf_cube_formula`,
  `HsiangAlgebra.idempotent_of_mem_peirceNegOne`

## Source correspondence

- Literature: Nadirashvili--Tkachev--Vlăduţ, *Nonlinear Elliptic Equations and Nonassociative
  Algebras* (AMS, 2014), Ch. 6.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace HsiangAlgebra

/-! ### 1. Symmetric metric representation and self-adjointness of left multiplication -/

section MetricAndSymmetry

section LinearRepr

variable {A : Type*} [AddCommGroup A] [Module ℝ A]

/-- Finite-dimensional Riesz representation for a Euclidean bilinear metric `B`: every linear
functional `φ : A →ₗ[ℝ] ℝ` is uniquely represented as `x ↦ B v x`. -/
theorem IsEuclideanMetric.existsUnique_repr [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (hB : IsEuclideanMetric B) (φ : A →ₗ[ℝ] ℝ) :
    ∃! v : A, ∀ x : A, B v x = φ x := by
  let e : A ≃ₗ[ℝ] Module.Dual ℝ A := B.toDual hB.isMetric.2
  refine ⟨e.symm φ, fun x ↦ ?_, fun w hw ↦ ?_⟩
  · change (e (e.symm φ)) x = φ x
    rw [e.apply_symm_apply]
  · apply e.injective
    rw [e.apply_symm_apply]
    ext x
    exact hw x

/-- Nondegeneracy cancellation on the right: if `B u z = B v z` for all `z`, then `u = v`. -/
theorem IsEuclideanMetric.ext_left {B : LinearMap.BilinForm ℝ A} (hB : IsEuclideanMetric B)
    {u v : A} (h : ∀ z : A, B u z = B v z) : u = v := by
  have h0 : B (u - v) (u - v) = 0 := by
    rw [B.sub_left, h (u - v), sub_self]
  exact sub_eq_zero.mp ((hB.self_eq_zero_iff (u - v)).mp h0)

end LinearRepr

section CommAlgebraMetricNoSMul

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]

/-- Complete symmetry of the trilinear form `B (x * y) z` in a commutative metrized algebra:
`B (x * y) z = B y (x * z)`. -/
theorem IsInvariantMetric.mul_left_comm {B : LinearMap.BilinForm ℝ A}
    (hI : IsInvariantMetric B) (x y z : A) :
    B (x * y) z = B y (x * z) := by
  rw [mul_comm x y, (isInvariantMetric_def B).mp hI |>.2 y x z]

end CommAlgebraMetricNoSMul

section CommAlgebraMetric

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]

/-- Left multiplication `LinearMap.mulLeft ℝ x` is `B`-self-adjoint under an invariant metric. -/
theorem IsInvariantMetric.isAdjointPair_mulLeft {B : LinearMap.BilinForm ℝ A}
    (hI : IsInvariantMetric B) (x : A) :
    LinearMap.IsAdjointPair B B (LinearMap.mulLeft ℝ x) (LinearMap.mulLeft ℝ x) := by
  intro y z
  simp only [LinearMap.mulLeft_apply]
  exact hI.mul_left_comm x y z

/-- Left multiplication `LinearMap.mulLeft ℝ x` is symmetric with respect to the inner product
induced by `hB.toCore`. -/
theorem IsInvariantMetric.isSymmetric_mulLeft {B : LinearMap.BilinForm ℝ A}
    (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B) (x : A) :
    @LinearMap.IsSymmetric ℝ A _
      (@InnerProductSpace.Core.toNormedAddCommGroup ℝ A _ _ _ hB.toCore).toSeminormedAddCommGroup
      (@InnerProductSpace.ofCore ℝ A _ _ _ hB.toCore.toCore)
      (LinearMap.mulLeft ℝ x) := by
  let _ : NormedAddCommGroup A :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ A _ _ _ hB.toCore
  let _ : InnerProductSpace ℝ A := @InnerProductSpace.ofCore ℝ A _ _ _ hB.toCore.toCore
  intro y z
  change B (x * y) z = B y (x * z)
  exact hI.mul_left_comm x y z

end CommAlgebraMetric

end MetricAndSymmetry

/-! ### 2. Polarization of `cubicForm` and existence of nonzero idempotents -/

section IdempotentExistence

section CubicPolarize

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]

/-- Full polarization identity recovering the trilinear form `B (x * y) z` from `cubicForm B`. -/
theorem cubicForm_polarize {B : LinearMap.BilinForm ℝ A} (hI : IsInvariantMetric B)
    (x y z : A) :
    cubicForm B (x + y + z) - cubicForm B (x + y) - cubicForm B (x + z) - cubicForm B (y + z) +
      cubicForm B x + cubicForm B y + cubicForm B z = B (x * y) z := by
  obtain ⟨hS, hAssoc⟩ := (isInvariantMetric_def B).mp hI
  have hsym : ∀ u v : A, B u v = B v u := fun u v ↦ hS.eq u v
  have hxy_z : B (x * z) y = B (x * y) z := by
    rw [hAssoc x z y, mul_comm z y, ← hAssoc x y z]
  have hyz_x : B (y * z) x = B (x * y) z := by
    rw [hsym (y * z) x, ← hAssoc x y z]
  have hxx_y : B (x * y) x = B (x * x) y := by
    rw [mul_comm x y, hAssoc y x x, hsym y (x * x)]
  have hxx_z : B (x * z) x = B (x * x) z := by
    rw [mul_comm x z, hAssoc z x x, hsym z (x * x)]
  have hyy_x : B (x * y) y = B (y * y) x := by
    rw [hAssoc x y y, hsym x (y * y)]
  have hyy_z : B (y * z) y = B (y * y) z := by
    rw [mul_comm y z, hAssoc z y y, hsym z (y * y)]
  have hzz_x : B (x * z) z = B (z * z) x := by
    rw [hAssoc x z z, hsym x (z * z)]
  have hzz_y : B (y * z) z = B (z * z) y := by
    rw [hAssoc y z z, hsym y (z * z)]
  simp only [cubicForm_apply, add_mul, mul_add, map_add, LinearMap.add_apply]
  rw [mul_comm y x, mul_comm z x, mul_comm z y]
  simp only [hxy_z, hyz_x, hxx_y, hxx_z, hyy_x, hyy_z, hzz_x, hzz_y]
  ring

/-- In a Euclidean metrized commutative algebra, if multiplication is not identically zero then the
associated cubic form `cubicForm B` is not identically zero. -/
theorem exists_cubicForm_ne_zero_of_mul_ne_zero {B : LinearMap.BilinForm ℝ A}
    (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B) (hmul : ∃ x y : A, x * y ≠ 0) :
    ∃ x : A, cubicForm B x ≠ 0 := by
  obtain ⟨x, y, hxy⟩ := hmul
  by_contra hzero
  push Not at hzero
  have hpol := cubicForm_polarize hI x y (x * y)
  simp only [hzero, sub_self, add_zero] at hpol
  exact hxy ((hB.self_eq_zero_iff (x * y)).mp hpol.symm)

end CubicPolarize

section IdempotentMax

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
  [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]

/-- Algebraic first-variation lemma: if a real polynomial
$P(t) = c_1 t + c_2 t^2 + c_3 t^3 + c_4 t^4 + c_5 t^5 + c_6 t^6$ satisfies $P(t) \ge 0$ for all
$t \in \mathbb{R}$, then $c_1 = 0$. -/
private lemma linear_coeff_eq_zero_of_poly6_nonneg {c₁ c₂ c₃ c₄ c₅ c₆ : ℝ}
    (h : ∀ t : ℝ, 0 ≤ c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 + c₆ * t ^ 6) :
    c₁ = 0 := by
  by_contra hc₁
  let M : ℝ := |c₂| + |c₃| + |c₄| + |c₅| + |c₆| + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := min (1 / 2) (|c₁| / (2 * M))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (abs_pos.mpr hc₁) (by positivity))
  have hδ_le_one : δ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hδ_bound : δ * M ≤ |c₁| / 2 := by
    have hle : δ ≤ |c₁| / (2 * M) := min_le_right _ _
    calc δ * M ≤ (|c₁| / (2 * M)) * M := mul_le_mul_of_nonneg_right hle hM_pos.le
      _ = |c₁| / 2 := by field_simp
  let t : ℝ := if 0 < c₁ then -δ else δ
  have ht_abs : |t| = δ := by
    simp only [t]
    split_ifs <;> simp [abs_of_pos hδ_pos]
  have hc₁t : c₁ * t = -(|c₁| * δ) := by
    simp only [t]
    split_ifs with hp
    · rw [abs_of_pos hp]; ring
    · have hn : c₁ < 0 := lt_of_le_of_ne (not_lt.mp hp) hc₁
      rw [abs_of_neg hn]; ring
  have hpow : ∀ k : ℕ, 2 ≤ k → |t| ^ k ≤ δ ^ 2 := by
    intro k hk
    rw [ht_abs]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add]
    exact mul_le_of_le_one_right (sq_nonneg δ) (pow_le_one₀ hδ_pos.le hδ_le_one)
  have hterm : ∀ (c : ℝ) (k : ℕ), 2 ≤ k → c * t ^ k ≤ |c| * δ ^ 2 := fun c k hk ↦
    le_trans (le_abs_self _) (by
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (hpow k hk) (abs_nonneg c))
  have hrem : c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 + c₆ * t ^ 6 ≤ δ ^ 2 * M := by
    have h1 := hterm c₂ 2 le_rfl
    have h2 := hterm c₃ 3 (by omega)
    have h3 := hterm c₄ 4 (by omega)
    have h4 := hterm c₅ 5 (by omega)
    have h5 := hterm c₆ 6 (by omega)
    have h6 : 0 ≤ δ ^ 2 := sq_nonneg δ
    dsimp only [M]
    linarith
  have htot := h t
  have hstrict : δ ^ 2 * M < |c₁| * δ := by
    calc δ ^ 2 * M = δ * (δ * M) := by ring
      _ ≤ δ * (|c₁| / 2) := mul_le_mul_of_nonneg_left hδ_bound hδ_pos.le
      _ < δ * |c₁| := mul_lt_mul_of_pos_left (half_lt_self (abs_pos.mpr hc₁)) hδ_pos
      _ = |c₁| * δ := mul_comm _ _
  linarith

/-- Expansion of `cubicForm B (z + t • y)` as a cubic polynomial in `t : ℝ`. -/
private lemma cubicForm_add_smul_eq {B : LinearMap.BilinForm ℝ A} (hI : IsInvariantMetric B)
    (z y : A) (t : ℝ) :
    cubicForm B (z + t • y) =
      cubicForm B z + ((1 / 2 : ℝ) * B (z * z) y) * t +
        ((1 / 2 : ℝ) * B (y * y) z) * t ^ 2 + cubicForm B y * t ^ 3 := by
  obtain ⟨hS, hAssoc⟩ := (isInvariantMetric_def B).mp hI
  have hzy_z : B ((z * y) : A) z = B (z * z) y := by
    rw [mul_comm z y, hAssoc y z z, hS.eq y (z * z)]
  have hyz_z : B ((y * z) : A) z = B (z * z) y := by
    rw [hAssoc y z z, hS.eq y (z * z)]
  have hzy_y : B ((z * y) : A) y = B (y * y) z := by
    rw [hAssoc z y y, hS.eq z (y * y)]
  have hyz_y : B ((y * z) : A) y = B (y * y) z := by
    rw [mul_comm y z, hAssoc z y y, hS.eq z (y * y)]
  simp only [cubicForm_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hzy_z, hyz_z, hzy_y, hyz_y]
  ring

/-- Any finite-dimensional commutative Euclidean metrized algebra whose cubic form `cubicForm B` is
not identically zero contains a nonzero idempotent. -/
theorem exists_ne_zero_idempotent_of_cubicForm_ne_zero [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    (hu : ∃ x : A, cubicForm B x ≠ 0) :
    ∃ c : A, c ≠ 0 ∧ c * c = c := by
  let _ : NormedAddCommGroup A :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ A _ _ _ hB.toCore
  let _ : InnerProductSpace ℝ A := @InnerProductSpace.ofCore ℝ A _ _ _ hB.toCore.toCore
  let n := Module.finrank ℝ A
  let b : OrthonormalBasis (Fin n) ℝ A := stdOrthonormalBasis ℝ A
  let iso : A ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := b.repr
  obtain ⟨x₀, hx₀_u⟩ := hu
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0; subst h0; simp [cubicForm_apply] at hx₀_u
  let x₁ : A := (if 0 < cubicForm B x₀ then 1 else -1 : ℝ) • (‖x₀‖⁻¹ • x₀)
  have hx₁_norm : ‖x₁‖ = 1 := by
    have hnorm_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
    simp only [x₁, norm_smul, norm_inv]
    split_ifs <;> simp [ne_of_gt hnorm_pos]
  have hx₁_pos : 0 < cubicForm B x₁ := by
    have hnorm_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
    simp only [x₁, cubicForm_smul]
    split_ifs with hp
    · positivity
    · have hn : 0 < -cubicForm B x₀ := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hp) hx₀_u)
      have hneg : (-1 : ℝ) ^ 3 * (‖x₀‖⁻¹ ^ 3 * cubicForm B x₀) =
          ‖x₀‖⁻¹ ^ 3 * (-cubicForm B x₀) := by ring
      rw [hneg]
      positivity
  let fE : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ cubicForm B (iso.symm w)
  have hfE_eq : ∀ w : EuclideanSpace ℝ (Fin n),
      fE w = (1 / 6 : ℝ) * ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        (w i * w j * w k) * B (b i * b j) (b k) := by
    intro w
    have hrepr : iso.symm w = ∑ i : Fin n, w i • b i := by
      have hsum := (b.sum_repr' (iso.symm w)).symm
      have hcoeff : ∀ i : Fin n, ⟪b i, iso.symm w⟫_ℝ = w i := fun i ↦ by
        rw [← b.repr_apply_apply]
        exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) (b.repr.apply_symm_apply w)
      simpa only [hcoeff] using hsum
    dsimp only [fE]
    have hmul : (∑ i : Fin n, w i • b i) * (∑ j : Fin n, w j • b j) =
        ∑ i : Fin n, ∑ j : Fin n, (w i * w j) • (b i * b j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ smul_mul_smul_comm (w i) (b i) (w j) (b j)
    rw [cubicForm_apply, hrepr, hmul, map_sum]
    simp only [LinearMap.sum_apply, map_sum, B.smul_left, B.smul_right]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  have hcont_sum : ∀ (s : Finset (Fin n)) (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i ∈ s, Continuous (g i)) → Continuous fun w ↦ ∑ i ∈ s, g i w := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => intro _ _; simpa using continuous_const
    | @insert a s ha ih =>
      intro g hg
      have h1 : Continuous (g a) := hg a (Finset.mem_insert_self a s)
      have h2 : Continuous fun w ↦ ∑ i ∈ s, g i w :=
        ih g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      have hadd : Continuous fun w ↦ g a w + ∑ i ∈ s, g i w := Continuous.add h1 h2
      simpa only [Finset.sum_insert ha] using hadd
  have hfE_cont : Continuous fE := by
    have heq : fE = fun w : EuclideanSpace ℝ (Fin n) ↦
        (1 / 6 : ℝ) * ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (w i * w j * w k) * B (b i * b j) (b k) := funext hfE_eq
    rw [heq]
    refine continuous_const.mul (hcont_sum _ _ fun k _ ↦
      hcont_sum _ _ fun i _ ↦ hcont_sum _ _ fun j _ ↦ ?_)
    exact (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).mul
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j)).mul
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k)).mul continuous_const
  have hS_comp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := isCompact_sphere 0 1
  have hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
    ⟨iso x₁, by simp [iso.norm_map, hx₁_norm]⟩
  obtain ⟨w_max, hw_mem, hw_max⟩ := hS_comp.exists_isMaxOn hS_ne hfE_cont.continuousOn
  let z : A := iso.symm w_max
  have hz_norm : B z z = 1 := by
    have hn : ‖z‖ = 1 := by
      simpa [z, iso.symm.norm_map] using mem_sphere_zero_iff_norm.mp hw_mem
    have hsq : ‖z‖ ^ 2 = B z z := (norm_sq_eq_re_inner (𝕜 := ℝ) z).trans rfl
    rw [← hsq, hn, one_pow]
  have hz_pos : 0 < cubicForm B z := by
    have hle : fE (iso x₁) ≤ fE w_max := hw_max (by simp [iso.norm_map, hx₁_norm])
    have hx₁_eq : fE (iso x₁) = cubicForm B x₁ := by simp [fE]
    exact lt_of_lt_of_le hx₁_pos (hx₁_eq ▸ hle)
  have hz_bound : ∀ v : A, (cubicForm B v) ^ 2 ≤ (cubicForm B z) ^ 2 * (B v v) ^ 3 := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp [cubicForm_apply]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hv_sph : iso (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [mem_sphere_zero_iff_norm, iso.norm_map, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (ne_of_gt hv_pos)]
      have hle : cubicForm B (‖v‖⁻¹ • v) ≤ cubicForm B z := by
        have h : fE (iso (‖v‖⁻¹ • v)) ≤ fE w_max := hw_max hv_sph
        dsimp only [fE] at h
        rwa [iso.symm_apply_apply] at h
      rw [cubicForm_smul] at hle
      have hle' : cubicForm B v ≤ cubicForm B z * ‖v‖ ^ 3 := by
        have hmul := mul_le_mul_of_nonneg_left hle (pow_nonneg hv_pos.le 3)
        have hinv : ‖v‖ ^ 3 * (‖v‖⁻¹ ^ 3 * cubicForm B v) = cubicForm B v := by
          field_simp
        linarith
      have hneg_sph : iso (‖v‖⁻¹ • (-v)) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [mem_sphere_zero_iff_norm, iso.norm_map, norm_smul, norm_neg, norm_inv, norm_norm,
          inv_mul_cancel₀ (ne_of_gt hv_pos)]
      have hle_neg : cubicForm B (‖v‖⁻¹ • (-v)) ≤ cubicForm B z := by
        have h : fE (iso (‖v‖⁻¹ • (-v))) ≤ fE w_max := hw_max hneg_sph
        dsimp only [fE] at h
        rwa [iso.symm_apply_apply] at h
      have hneg_smul : ‖v‖⁻¹ • (-v) = (-‖v‖⁻¹) • v := by rw [neg_smul, smul_neg]
      rw [hneg_smul, cubicForm_smul] at hle_neg
      have hle_neg' : -cubicForm B v ≤ cubicForm B z * ‖v‖ ^ 3 := by
        have hmul := mul_le_mul_of_nonneg_left hle_neg (pow_nonneg hv_pos.le 3)
        have hinv : ‖v‖ ^ 3 * ((-‖v‖⁻¹) ^ 3 * cubicForm B v) = -cubicForm B v := by
          field_simp
        linarith
      have habs : |cubicForm B v| ≤ cubicForm B z * ‖v‖ ^ 3 := abs_le.mpr ⟨by linarith, hle'⟩
      have hsq_le : (cubicForm B v) ^ 2 ≤ (cubicForm B z * ‖v‖ ^ 3) ^ 2 := by
        rw [← sq_abs (cubicForm B v)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hnorm_B : ‖v‖ ^ 2 = B v v := (norm_sq_eq_re_inner (𝕜 := ℝ) v).trans rfl
      calc (cubicForm B v) ^ 2 ≤ (cubicForm B z) ^ 2 * (‖v‖ ^ 2) ^ 3 := by
            linarith [show (cubicForm B z * ‖v‖ ^ 3) ^ 2 =
              (cubicForm B z) ^ 2 * (‖v‖ ^ 2) ^ 3 by ring]
        _ = (cubicForm B z) ^ 2 * (B v v) ^ 3 := by rw [hnorm_B]
  have hgrad : ∀ y : A, B (z * z) y = 6 * cubicForm B z * B z y := by
    intro y
    let u₀ := cubicForm B z
    let a₁ := (1 / 2 : ℝ) * B (z * z) y
    let a₂ := (1 / 2 : ℝ) * B (y * y) z
    let a₃ := cubicForm B y
    let b₁ := 2 * B z y
    let b₂ := B y y
    have hB_exp : ∀ t : ℝ, B (z + t • y) (z + t • y) = 1 + b₁ * t + b₂ * t ^ 2 := fun t ↦ by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hz_norm, hB.symm y z, b₁, b₂]
      ring
    have hpoly : ∀ t : ℝ, 0 ≤
        (3 * u₀ ^ 2 * b₁ - 2 * u₀ * a₁) * t +
        (3 * u₀ ^ 2 * b₁ ^ 2 + 3 * u₀ ^ 2 * b₂ - a₁ ^ 2 - 2 * u₀ * a₂) * t ^ 2 +
        (u₀ ^ 2 * b₁ ^ 3 + 6 * u₀ ^ 2 * b₁ * b₂ - 2 * a₁ * a₂ - 2 * u₀ * a₃) * t ^ 3 +
        (3 * u₀ ^ 2 * b₁ ^ 2 * b₂ + 3 * u₀ ^ 2 * b₂ ^ 2 - a₂ ^ 2 - 2 * a₁ * a₃) * t ^ 4 +
        (3 * u₀ ^ 2 * b₁ * b₂ ^ 2 - 2 * a₂ * a₃) * t ^ 5 +
        (u₀ ^ 2 * b₂ ^ 3 - a₃ ^ 2) * t ^ 6 := by
      intro t
      have hb := hz_bound (z + t • y)
      rw [cubicForm_add_smul_eq hI z y t, hB_exp t] at hb
      change (u₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3) ^ 2 ≤ u₀ ^ 2 * (1 + b₁ * t + b₂ * t ^ 2) ^ 3
        at hb
      linarith [show u₀ ^ 2 * (1 + b₁ * t + b₂ * t ^ 2) ^ 3 -
          (u₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3) ^ 2 =
        (3 * u₀ ^ 2 * b₁ - 2 * u₀ * a₁) * t +
        (3 * u₀ ^ 2 * b₁ ^ 2 + 3 * u₀ ^ 2 * b₂ - a₁ ^ 2 - 2 * u₀ * a₂) * t ^ 2 +
        (u₀ ^ 2 * b₁ ^ 3 + 6 * u₀ ^ 2 * b₁ * b₂ - 2 * a₁ * a₂ - 2 * u₀ * a₃) * t ^ 3 +
        (3 * u₀ ^ 2 * b₁ ^ 2 * b₂ + 3 * u₀ ^ 2 * b₂ ^ 2 - a₂ ^ 2 - 2 * a₁ * a₃) * t ^ 4 +
        (3 * u₀ ^ 2 * b₁ * b₂ ^ 2 - 2 * a₂ * a₃) * t ^ 5 +
        (u₀ ^ 2 * b₂ ^ 3 - a₃ ^ 2) * t ^ 6 by ring]
    have hc₁ := linear_coeff_eq_zero_of_poly6_nonneg hpoly
    have hu₀_ne : u₀ ≠ 0 := ne_of_gt hz_pos
    have ha₁_eq : 3 * u₀ * b₁ - 2 * a₁ = 0 := by
      apply mul_left_cancel₀ hu₀_ne
      linarith
    dsimp only [a₁, b₁] at ha₁_eq
    linarith
  have hzz : z * z = (6 * cubicForm B z) • z :=
    hB.ext_left fun y ↦ by rw [hgrad y, B.smul_left, mul_comm]
  let k : ℝ := 6 * cubicForm B z
  have hk_ne : k ≠ 0 := ne_of_gt (by positivity)
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0] at hz_norm; simp at hz_norm
  refine ⟨k⁻¹ • z, smul_ne_zero (inv_ne_zero hk_ne) hz_ne, ?_⟩
  rw [smul_mul_smul_comm, hzz, smul_smul]
  change (k⁻¹ * k⁻¹ * k) • z = k⁻¹ • z
  congr 1
  field_simp

/-- Any finite-dimensional commutative Euclidean metrized algebra with nonzero multiplication
contains a nonzero idempotent. -/
theorem exists_ne_zero_idempotent_of_mul_ne_zero [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    (hmul : ∃ x y : A, x * y ≠ 0) :
    ∃ c : A, c ≠ 0 ∧ c * c = c :=
  exists_ne_zero_idempotent_of_cubicForm_ne_zero hB hI
    (exists_cubicForm_ne_zero_of_mul_ne_zero hB hI hmul)

end IdempotentMax

end IdempotentExistence

/-! ### 3. Exact radial Hsiang fundamentals and linearized quartic identity -/

section RadialHsiangBasic

section NoScalarTower

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]

/-- Quartic Hsiang equation for an exact radial Hsiang algebra:
$B(x^2, x^3) = \theta B(x, x) B(x, x^2)$. -/
theorem IsExactRadialHsiang.quartic_eq {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) (x : A) :
    B (x * x) ((x * x) * x) = θ * B x x * B x (x * x) :=
  (isExactRadialHsiang_iff.mp h).2.2.2 x

/-- Exactness `tr(L_x) = 0` for an exact radial Hsiang algebra. -/
theorem IsExactRadialHsiang.trace_eq_zero {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) (x : A) :
    LinearMap.trace ℝ A (LinearMap.mulLeft ℝ x) = 0 :=
  ((isExact_def (A := A)).mp ((isExactRadialHsiang_def B θ).mp h).2) x

/-- In an exact radial Hsiang algebra with parameter `θ`, any nonzero idempotent `c` satisfies
`θ * B c c = 1`, hence `θ > 0` and `B c c = 1 / θ`. -/
theorem IsExactRadialHsiang.idempotent_norm {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) {c : A} (hc : c ≠ 0) (hcc : c * c = c) :
    B c c = 1 / θ ∧ 0 < θ := by
  obtain ⟨hB, _, _, hQ⟩ := isExactRadialHsiang_iff.mp h
  have hpos : 0 < B c c := hB.pos hc
  have hqc := hQ c
  rw [hcc, hcc] at hqc
  have hmul1 : θ * B c c = 1 := by
    apply mul_right_cancel₀ (ne_of_gt hpos)
    linarith
  have hθ_pos : 0 < θ := by
    by_contra hle
    push Not at hle
    have : θ * B c c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hpos.le
    linarith
  refine ⟨?_, hθ_pos⟩
  field_simp [ne_of_gt hθ_pos]
  linarith

/-- Every nonzero idempotent `c` in a normalized radial Hsiang algebra (`θ = 4/3`) has squared
length `B c c = 3 / 4`. -/
theorem IsNormalizedRadialHsiang.idempotent_norm {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c) :
    B c c = 3 / 4 := by
  have hn := (((isNormalizedRadialHsiang_def B).mp h).idempotent_norm hc hcc).1
  norm_num at hn
  exact hn

end NoScalarTower

section WithScalarTower

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
  [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]

/-- Linear coefficient extraction for a degree-5 polynomial vanishing identically on `ℝ`. -/
private lemma linear_coeff_eq_zero_of_poly5_eq_zero {c₁ c₂ c₃ c₄ c₅ : ℝ}
    (h : ∀ t : ℝ, c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 = 0) :
    c₁ = 0 :=
  linear_coeff_eq_zero_of_poly6_nonneg (c₂ := c₂) (c₃ := c₃) (c₄ := c₄) (c₅ := c₅) (c₆ := 0)
    fun t ↦ by linarith [h t]

/-- Directional derivative equivalence between the scalar quartic identity
$B(x^2, x^3) = \theta B(x, x) B(x, x^2)$ and the linearized quartic operator identity
$4 (x^3 \cdot x) + x^2 \cdot x^2 = 3 \theta B(x, x) x^2 + 2 \theta B(x^2, x) x$. -/
theorem quartic_eq_iff_linearized {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B) :
    (∀ x : A, B (x * x) ((x * x) * x) = θ * B x x * B x (x * x)) ↔
      ∀ x : A, (4 : ℝ) • (((x * x) * x) * x) + (x * x) * (x * x) =
        (3 * θ * B x x) • (x * x) + (2 * θ * B (x * x) x) • x := by
  obtain ⟨hS, hAssoc⟩ := (isInvariantMetric_def B).mp hI
  constructor
  · intro hQ x
    apply hB.ext_left
    intro y
    let x2 := x * x
    let xy := x * y
    let y2 := y * y
    have hsq : ∀ t : ℝ, (x + t • y) * (x + t • y) = x2 + (2 * t) • xy + (t ^ 2) • y2 := fun t ↦ by
      simp only [x2, xy, y2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_comm y x]
      module
    let d1 := x2 * y + (2 : ℝ) • (xy * x)
    let d2 := (2 : ℝ) • (xy * y) + y2 * x
    let d3 := y2 * y
    have hcub : ∀ t : ℝ, ((x + t • y) * (x + t • y)) * (x + t • y) =
        (x2 * x) + t • d1 + (t ^ 2) • d2 + (t ^ 3) • d3 := fun t ↦ by
      rw [hsq t]
      simp only [d1, d2, d3, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
      module
    have hF0 : ∀ t : ℝ,
        B ((x + t • y) * (x + t • y)) (((x + t • y) * (x + t • y)) * (x + t • y)) -
          θ * B (x + t • y) (x + t • y) * B (x + t • y) ((x + t • y) * (x + t • y)) = 0 :=
      fun t ↦ sub_eq_zero.mpr (hQ (x + t • y))
    let c₁ : ℝ := B x2 d1 + 2 * B xy (x2 * x) -
      θ * ((B x y + B y x) * B x x2 + B x x * (2 * B x xy + B y x2))
    let c₂ : ℝ := B x2 d2 + 2 * B xy d1 + B y2 (x2 * x) -
      θ * (B y y * B x x2 + (B x y + B y x) * (2 * B x xy + B y x2) +
        B x x * (B x y2 + 2 * B y xy))
    let c₃ : ℝ := B x2 d3 + 2 * B xy d2 + B y2 d1 -
      θ * (B y y * (2 * B x xy + B y x2) + (B x y + B y x) * (B x y2 + 2 * B y xy) +
        B x x * B y y2)
    let c₄ : ℝ := 2 * B xy d3 + B y2 d2 -
      θ * (B y y * (B x y2 + 2 * B y xy) + (B x y + B y x) * B y y2)
    let c₅ : ℝ := B y2 d3 - θ * (B y y * B y y2)
    have hpoly : ∀ t : ℝ, c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 = 0 := by
      intro t
      have ht := hF0 t
      have h0 := hF0 0
      simp only [zero_smul, add_zero] at h0
      rw [hcub t, hsq t] at ht
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at ht
      dsimp only [c₁, c₂, c₃, c₄, c₅, x2] at ht h0 ⊢
      linarith
    have hc₁_zero := linear_coeff_eq_zero_of_poly5_eq_zero hpoly
    have ht1a : B x2 (x2 * y) = B (x2 * x2) y := (hAssoc x2 x2 y).symm
    have ht1b : B x2 (xy * x) = B (((x * x) * x) * x) y := by
      dsimp only [x2, xy]
      calc B (x * x) ((x * y) * x)
          = B ((x * x) * (x * y)) x := (hAssoc (x * x) (x * y) x).symm
        _ = B ((x * y) * (x * x)) x := by rw [mul_comm (x * x) (x * y)]
        _ = B (x * y) ((x * x) * x) := hAssoc (x * y) (x * x) x
        _ = B (y * x) ((x * x) * x) := by rw [mul_comm x y]
        _ = B y (x * ((x * x) * x)) := hAssoc y x ((x * x) * x)
        _ = B (x * ((x * x) * x)) y := hS.eq _ _
        _ = B (((x * x) * x) * x) y := by rw [mul_comm x ((x * x) * x)]
    have ht1 : B x2 d1 = B (x2 * x2) y + 2 * B (((x * x) * x) * x) y := by
      dsimp only [d1]
      rw [B.add_right, B.smul_right, ht1a, ht1b]
    have ht2 : B xy (x2 * x) = B (((x * x) * x) * x) y := by
      dsimp only [xy, x2]
      rw [mul_comm x y, hAssoc y x ((x * x) * x), hS.eq y (x * ((x * x) * x)),
        mul_comm x ((x * x) * x)]
    have ht3 : B x xy = B (x * x) y := (hAssoc x x y).symm
    have ht4 : B y x2 = B (x * x) y := hS.eq y (x * x)
    have ht5 : B x x2 = B (x * x) x := hS.eq x (x * x)
    have ht6 : B y x = B x y := hS.eq y x
    dsimp only [c₁] at hc₁_zero
    rw [ht1, ht2, ht3, ht4, ht5, ht6] at hc₁_zero
    simp only [x2, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul] at hc₁_zero ⊢
    linarith
  · intro hOp x
    have hx := congrArg (fun v ↦ B v x) (hOp x)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hx
    have h1 : B ((((x * x) * x) * x) : A) x = B (x * x) ((x * x) * x) := by
      rw [hAssoc ((x * x) * x) x x, hS.eq ((x * x) * x) (x * x)]
    have h2 : B (((x * x) * (x * x)) : A) x = B (x * x) ((x * x) * x) := by
      rw [hAssoc (x * x) (x * x) x]
    have h3 : B (x * x) x = B x (x * x) := hS.eq (x * x) x
    rw [h1, h2, h3] at hx
    linarith

/-- Operator characterization of exact radial Hsiang algebras. -/
theorem isExactRadialHsiang_iff_quartic_op {B : LinearMap.BilinForm ℝ A} {θ : ℝ} :
    IsExactRadialHsiang B θ ↔
      IsEuclideanMetric B ∧ IsInvariantMetric B ∧ IsExact A ∧
        ∀ x : A, (4 : ℝ) • (((x * x) * x) * x) + (x * x) * (x * x) =
          (3 * θ * B x x) • (x * x) + (2 * θ * B (x * x) x) • x := by
  rw [isExactRadialHsiang_iff]
  refine ⟨fun ⟨hB, hI, hEx, hQ⟩ ↦ ⟨hB, hI, hEx, (quartic_eq_iff_linearized hB hI).mp hQ⟩,
    fun ⟨hB, hI, hEx, hOp⟩ ↦ ⟨hB, hI, hEx, (quartic_eq_iff_linearized hB hI).mpr hOp⟩⟩

/-- Linearized quartic identity directly from `IsExactRadialHsiang B θ`. -/
theorem IsExactRadialHsiang.linearized_quartic {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) (x : A) :
    (4 : ℝ) • (((x * x) * x) * x) + (x * x) * (x * x) =
      (3 * θ * B x x) • (x * x) + (2 * θ * B (x * x) x) • x :=
  (isExactRadialHsiang_iff_quartic_op.mp h).2.2.2 x

end WithScalarTower

end RadialHsiangBasic

/-! ### 4. Peirce spectrum, orthogonal decomposition, dimension laws, and fusion rules -/

section PeirceTheory

section PeirceOrthog

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]

/-- Distinct Peirce eigenspaces of `c` in a commutative metrized algebra are `B`-orthogonal. -/
theorem peirce_orthog_of_ne {B : LinearMap.BilinForm ℝ A} (hI : IsInvariantMetric B)
    (c : A) {μ ν : ℝ} (hμν : μ ≠ ν) {x y : A}
    (hx : x ∈ peirceEigenspace c μ) (hy : y ∈ peirceEigenspace c ν) :
    B x y = 0 := by
  have hcx : c * x = μ • x := (mem_peirceEigenspace_iff c μ x).mp hx
  have hcy : c * y = ν • y := (mem_peirceEigenspace_iff c ν y).mp hy
  have h1 : B (c * x) y = μ * B x y := by rw [hcx, B.smul_left]
  have h2 : B (c * x) y = ν * B x y := by
    rw [hI.mul_left_comm c x y, hcy, B.smul_right]
  have hsub : (μ - ν) * B x y = 0 := by linarith
  rcases mul_eq_zero.mp hsub with h0 | h0
  · exact absurd (sub_eq_zero.mp h0) hμν
  · exact h0

/-- Uniqueness of zero sum across the four Peirce eigenspaces `1, -1, -1/2, 1/2`. -/
private lemma peirce_sum_eq_zero {B : LinearMap.BilinForm ℝ A}
    (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B) (c : A)
    {x₁ x₂ x₃ x₄ : A}
    (h₁ : x₁ ∈ peirceEigenspace c 1) (h₂ : x₂ ∈ peirceEigenspace c (-1))
    (h₃ : x₃ ∈ peirceEigenspace c (-1 / 2)) (h₄ : x₄ ∈ peirceEigenspace c (1 / 2))
    (hsum : x₁ + x₂ + x₃ + x₄ = 0) :
    x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0 := by
  have horth12 : B x₁ x₂ = 0 := peirce_orthog_of_ne hI c (by norm_num) h₁ h₂
  have horth13 : B x₁ x₃ = 0 := peirce_orthog_of_ne hI c (by norm_num) h₁ h₃
  have horth14 : B x₁ x₄ = 0 := peirce_orthog_of_ne hI c (by norm_num) h₁ h₄
  have horth21 : B x₂ x₁ = 0 := peirce_orthog_of_ne hI c (by norm_num) h₂ h₁
  have horth23 : B x₂ x₃ = 0 := peirce_orthog_of_ne hI c (by norm_num) h₂ h₃
  have horth24 : B x₂ x₄ = 0 := peirce_orthog_of_ne hI c (by norm_num) h₂ h₄
  have horth31 : B x₃ x₁ = 0 := peirce_orthog_of_ne hI c (by norm_num) h₃ h₁
  have horth32 : B x₃ x₂ = 0 := peirce_orthog_of_ne hI c (by norm_num) h₃ h₂
  have horth34 : B x₃ x₄ = 0 := peirce_orthog_of_ne hI c (by norm_num) h₃ h₄
  have horth41 : B x₄ x₁ = 0 := peirce_orthog_of_ne hI c (by norm_num) h₄ h₁
  have horth42 : B x₄ x₂ = 0 := peirce_orthog_of_ne hI c (by norm_num) h₄ h₂
  have horth43 : B x₄ x₃ = 0 := peirce_orthog_of_ne hI c (by norm_num) h₄ h₃
  refine ⟨(hB.self_eq_zero_iff x₁).mp ?_, (hB.self_eq_zero_iff x₂).mp ?_,
    (hB.self_eq_zero_iff x₃).mp ?_, (hB.self_eq_zero_iff x₄).mp ?_⟩
  · have h := congrArg (B x₁) hsum
    simp only [map_add, map_zero, horth12, horth13, horth14, add_zero] at h
    exact h
  · have h := congrArg (B x₂) hsum
    simp only [map_add, map_zero, horth21, horth23, horth24, zero_add, add_zero] at h
    exact h
  · have h := congrArg (B x₃) hsum
    simp only [map_add, map_zero, horth31, horth32, horth34, zero_add, add_zero] at h
    exact h
  · have h := congrArg (B x₄) hsum
    simp only [map_add, map_zero, horth41, horth42, horth43, zero_add] at h
    exact h

end PeirceOrthog

section PeirceSpectrum

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
  [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]

/-- Linear, quadratic, cubic, and quartic coefficient extraction for a degree-4 polynomial in `t`
vanishing identically on `ℝ`. -/
private lemma coeffs_eq_zero_of_poly4_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {v₁ v₂ v₃ v₄ : V}
    (h : ∀ t : ℝ, t • v₁ + (t ^ 2) • v₂ + (t ^ 3) • v₃ + (t ^ 4) • v₄ = 0) :
    v₁ = 0 ∧ v₂ = 0 ∧ v₃ = 0 ∧ v₄ = 0 := by
  have h1 : (1 : ℝ) • v₁ + (1 : ℝ) • v₂ + (1 : ℝ) • v₃ + (1 : ℝ) • v₄ = 0 := by
    simpa using h 1
  have hm1 : (-1 : ℝ) • v₁ + (1 : ℝ) • v₂ + (-1 : ℝ) • v₃ + (1 : ℝ) • v₄ = 0 := by
    have := h (-1); norm_num at this ⊢; simpa [neg_one_smul] using this
  have h2 : (2 : ℝ) • v₁ + (4 : ℝ) • v₂ + (8 : ℝ) • v₃ + (16 : ℝ) • v₄ = 0 := by
    have := h 2; norm_num at this; exact this
  have hm2 : (-2 : ℝ) • v₁ + (4 : ℝ) • v₂ + (-8 : ℝ) • v₃ + (16 : ℝ) • v₄ = 0 := by
    have := h (-2); norm_num at this; simpa [neg_smul] using this
  have hodd1 : (2 : ℝ) • v₁ + (2 : ℝ) • v₃ = 0 := by
    calc (2 : ℝ) • v₁ + (2 : ℝ) • v₃
        = ((1 : ℝ) • v₁ + (1 : ℝ) • v₂ + (1 : ℝ) • v₃ + (1 : ℝ) • v₄) -
          ((-1 : ℝ) • v₁ + (1 : ℝ) • v₂ + (-1 : ℝ) • v₃ + (1 : ℝ) • v₄) := by module
      _ = 0 - 0 := by rw [h1, hm1]
      _ = 0 := sub_zero 0
  have hodd2 : (4 : ℝ) • v₁ + (16 : ℝ) • v₃ = 0 := by
    calc (4 : ℝ) • v₁ + (16 : ℝ) • v₃
        = ((2 : ℝ) • v₁ + (4 : ℝ) • v₂ + (8 : ℝ) • v₃ + (16 : ℝ) • v₄) -
          ((-2 : ℝ) • v₁ + (4 : ℝ) • v₂ + (-8 : ℝ) • v₃ + (16 : ℝ) • v₄) := by module
      _ = 0 - 0 := by rw [h2, hm2]
      _ = 0 := sub_zero 0
  have heven1 : (2 : ℝ) • v₂ + (2 : ℝ) • v₄ = 0 := by
    calc (2 : ℝ) • v₂ + (2 : ℝ) • v₄
        = ((1 : ℝ) • v₁ + (1 : ℝ) • v₂ + (1 : ℝ) • v₃ + (1 : ℝ) • v₄) +
          ((-1 : ℝ) • v₁ + (1 : ℝ) • v₂ + (-1 : ℝ) • v₃ + (1 : ℝ) • v₄) := by module
      _ = 0 + 0 := by rw [h1, hm1]
      _ = 0 := add_zero 0
  have heven2 : (8 : ℝ) • v₂ + (32 : ℝ) • v₄ = 0 := by
    calc (8 : ℝ) • v₂ + (32 : ℝ) • v₄
        = ((2 : ℝ) • v₁ + (4 : ℝ) • v₂ + (8 : ℝ) • v₃ + (16 : ℝ) • v₄) +
          ((-2 : ℝ) • v₁ + (4 : ℝ) • v₂ + (-8 : ℝ) • v₃ + (16 : ℝ) • v₄) := by module
      _ = 0 + 0 := by rw [h2, hm2]
      _ = 0 := add_zero 0
  have hv₃ : v₃ = 0 := by
    have h12 : (12 : ℝ) • v₃ = 0 := by
      calc (12 : ℝ) • v₃
          = ((4 : ℝ) • v₁ + (16 : ℝ) • v₃) - (2 : ℝ) • ((2 : ℝ) • v₁ + (2 : ℝ) • v₃) := by module
        _ = 0 - (2 : ℝ) • 0 := by rw [hodd2, hodd1]
        _ = 0 := by simp
    exact (smul_eq_zero.mp h12).resolve_left (by norm_num)
  have hv₁ : v₁ = 0 := by
    rw [hv₃, smul_zero, add_zero] at hodd1
    exact (smul_eq_zero.mp hodd1).resolve_left (by norm_num)
  have hv₄ : v₄ = 0 := by
    have h24 : (24 : ℝ) • v₄ = 0 := by
      calc (24 : ℝ) • v₄
          = ((8 : ℝ) • v₂ + (32 : ℝ) • v₄) - (4 : ℝ) • ((2 : ℝ) • v₂ + (2 : ℝ) • v₄) := by module
        _ = 0 - (4 : ℝ) • 0 := by rw [heven2, heven1]
        _ = 0 := by simp
    exact (smul_eq_zero.mp h24).resolve_left (by norm_num)
  have hv₂ : v₂ = 0 := by
    rw [hv₄, smul_zero, add_zero] at heven1
    exact (smul_eq_zero.mp heven1).resolve_left (by norm_num)
  exact ⟨hv₁, hv₂, hv₃, hv₄⟩

/-- Simultaneous extraction of the `t`, `t^2`, `t^3`, and `t^4` terms from the linearized quartic
identity evaluated at `c + t • u` for any exact radial Hsiang algebra with parameter `θ` when
`c * c = c`, `c ≠ 0`, and `B c u = 0`. -/
private lemma exact_quartic_ortho_coeffs {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {u : A} (hu : B c u = 0) :
    ((8 : ℝ) • (c * (c * (c * u))) + (8 : ℝ) • (c * (c * u)) -
        (2 : ℝ) • (c * u) - (2 : ℝ) • u = 0) ∧
    ((4 : ℝ) • (c * (c * (u * u)) + (2 : ℝ) • (c * ((c * u) * u)) +
        (c * u) * u + (2 : ℝ) • ((c * (c * u)) * u)) +
      ((2 : ℝ) • (c * (u * u)) + (4 : ℝ) • ((c * u) * (c * u))) -
      ((3 : ℝ) • (u * u) + (3 * θ * B u u + 6 * θ * B (u * u) c) • c) = 0) ∧
    ((4 : ℝ) • (c * ((u * u) * u) + (c * (u * u)) * u + (2 : ℝ) • (((c * u) * u) * u)) +
      (4 : ℝ) • ((c * u) * (u * u)) -
      ((6 * θ * B u u) • (c * u) + (6 * θ * B (u * u) c) • u +
        (2 * θ * B (u * u) u) • c) = 0) ∧
    ((4 : ℝ) • (((u * u) * u) * u) + (u * u) * (u * u) -
      ((3 * θ * B u u) • (u * u) + (2 * θ * B (u * u) u) • u) = 0) := by
  obtain ⟨hB, hI, _, hOp⟩ := isExactRadialHsiang_iff_quartic_op.mp h
  obtain ⟨hcc_norm, hθ_pos⟩ := h.idempotent_norm hc hcc
  have hθB : θ * B c c = 1 := by
    rw [hcc_norm, mul_one_div_cancel (ne_of_gt hθ_pos)]
  have huc : B u c = 0 := by rw [hB.symm u c, hu]
  have hcu_u : B (c * u) u = B (u * u) c := by
    calc B (c * u) u
        = B c (u * u) := ((isInvariantMetric_def B).mp hI).2 c u u
      _ = B (u * u) c := hB.symm c (u * u)
  have hcu_c : B (c * u) c = 0 := by
    rw [mul_comm c u, ((isInvariantMetric_def B).mp hI).2 u c c, hcc, huc]
  apply coeffs_eq_zero_of_poly4_eq_zero
  intro t
  have ht := sub_eq_zero.mpr (hOp (c + t • u))
  have hsq : (c + t • u) * (c + t • u) = c + (2 * t) • (c * u) + (t ^ 2) • (u * u) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hcc, mul_comm u c]
    module
  have hcub : ((c + t • u) * (c + t • u)) * (c + t • u) =
      c + t • (c * u + (2 : ℝ) • (c * (c * u))) +
      (t ^ 2) • (c * (u * u) + (2 : ℝ) • ((c * u) * u)) +
      (t ^ 3) • ((u * u) * u) := by
    rw [hsq]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hcc, mul_comm (c * u) c,
      mul_comm (u * u) c, smul_add, smul_smul]
    module
  have hB1 : θ * B (c + t • u) (c + t • u) = 1 + t ^ 2 * (θ * B u u) := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hu, huc]
    linarith [hθB]
  have hB2 : θ * B ((c + t • u) * (c + t • u)) (c + t • u) =
      1 + t ^ 2 * (3 * θ * B (u * u) c) + t ^ 3 * (θ * B (u * u) u) := by
    rw [hsq]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hu, hcu_c, hcu_u]
    linarith [hθB]
  have h3B1 : 3 * θ * B (c + t • u) (c + t • u) = 3 + 3 * t ^ 2 * (θ * B u u) := by
    linarith [hB1]
  have h2B2 : 2 * θ * B ((c + t • u) * (c + t • u)) (c + t • u) =
      2 + 6 * t ^ 2 * (θ * B (u * u) c) + 2 * t ^ 3 * (θ * B (u * u) u) := by
    linarith [hB2]
  rw [h3B1, h2B2, hcub, hsq] at ht
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hcc,
    mul_comm (c * u + (2 : ℝ) • (c * (c * u))) c,
    mul_comm (c * (u * u) + (2 : ℝ) • ((c * u) * u)) c,
    mul_comm ((u * u) * u) c,
    mul_comm (c * u) c, mul_comm (u * u) c, mul_comm (u * u) (c * u)] at ht
  linear_combination (norm := module) ht

/-- On the `B`-orthogonal complement `B c u = 0` of a nonzero idempotent `c` in an exact radial
Hsiang algebra, `L_c` satisfies
`4 • (c * (c * (c * u))) + 4 • (c * (c * u)) - c * u - u = 0`, i.e.
`(L_c + 1)(2 L_c + 1)(2 L_c - 1) u = 0`. -/
theorem peirce_cubic_on_ortho {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {u : A} (hu : B c u = 0) :
    (4 : ℝ) • (c * (c * (c * u))) + (4 : ℝ) • (c * (c * u)) - c * u - u = 0 := by
  have h1 := (exact_quartic_ortho_coeffs h hc hcc hu).1
  have h2 : (2 : ℝ) • ((4 : ℝ) • (c * (c * (c * u))) + (4 : ℝ) • (c * (c * u)) - c * u - u) = 0 :=
    by linear_combination (norm := module) h1
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- For a nonzero idempotent `c` in an exact radial Hsiang algebra, the Peirce `1`-eigenspace is
one-dimensional: `peirceEigenspace c 1 = Submodule.span ℝ {c}`. -/
theorem peirceEigenspace_one_eq_span {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) {c : A} (hc : c ≠ 0) (hcc : c * c = c) :
    peirceEigenspace c 1 = Submodule.span ℝ {c} := by
  obtain ⟨hcc_norm, hθ_pos⟩ := h.idempotent_norm hc hcc
  have hθB : θ * B c c = 1 := by rw [hcc_norm, mul_one_div_cancel (ne_of_gt hθ_pos)]
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · have hcx : c * x = x := by simpa using (mem_peirceEigenspace_iff c 1 x).mp hx
    let α : ℝ := θ * B c x
    let u : A := x - α • c
    have hu_orth : B c u = 0 := by
      simp only [u, B.sub_right, B.smul_right, α]
      calc B c x - θ * B c x * B c c = B c x * (1 - θ * B c c) := by ring
        _ = 0 := by rw [hθB, sub_self, mul_zero]
    have hcu : c * u = u := by
      simp only [u, mul_sub, mul_smul_comm, hcx, hcc]
    have hcub := peirce_cubic_on_ortho h hc hcc hu_orth
    rw [hcu, hcu, hcu] at hcub
    have h6u : (6 : ℝ) • u = 0 := by linear_combination (norm := module) hcub
    have hu0 : u = 0 := (smul_eq_zero.mp h6u).resolve_left (by norm_num)
    have hx_eq : x = α • c := sub_eq_zero.mp hu0
    rw [hx_eq]
    exact Submodule.smul_mem _ α (Submodule.subset_span (Set.mem_singleton c))
  · rw [Submodule.span_singleton_le_iff_mem, mem_peirceEigenspace_iff, one_smul]
    exact hcc

/-- The Peirce `1`-eigenspace of a nonzero idempotent `c` in an exact radial Hsiang algebra has
dimension `1`. -/
theorem finrank_peirceEigenspace_one {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) {c : A} (hc : c ≠ 0) (hcc : c * c = c) :
    Module.finrank ℝ (peirceEigenspace c 1) = 1 := by
  rw [peirceEigenspace_one_eq_span h hc hcc, finrank_span_singleton hc]

/-- Explicit Lagrange-interpolation Peirce decomposition equivalence
`A ≃ₗ[ℝ] A_c(1) × A_c(-1) × A_c(-1/2) × A_c(1/2)` attached to a nonzero idempotent `c` in an
exact radial Hsiang algebra. -/
noncomputable def peirceDecompEquiv {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) {c : A} (hc : c ≠ 0) (hcc : c * c = c) :
    A ≃ₗ[ℝ]
      peirceEigenspace c 1 × peirceEigenspace c (-1) ×
        peirceEigenspace c (-1 / 2) × peirceEigenspace c (1 / 2) := by
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp h
  obtain ⟨hcc_norm, hθ_pos⟩ := h.idempotent_norm hc hcc
  have hθB : θ * B c c = 1 := by rw [hcc_norm, mul_one_div_cancel (ne_of_gt hθ_pos)]
  let u : A → A := fun x ↦ x - (θ * B c x) • c
  have hu_orth : ∀ x : A, B c (u x) = 0 := fun x ↦ by
    simp only [u, B.sub_right, B.smul_right]
    calc B c x - θ * B c x * B c c = B c x * (1 - θ * B c c) := by ring
      _ = 0 := by rw [hθB, sub_self, mul_zero]
  have hp1_mem : ∀ x : A, (θ * B c x) • c ∈ peirceEigenspace c 1 := fun x ↦ by
    rw [mem_peirceEigenspace_iff, mul_smul_comm, hcc, one_smul]
  have hpm1_mem : ∀ x : A,
      (4 / 3 : ℝ) • (c * (c * u x)) - (1 / 3 : ℝ) • u x ∈ peirceEigenspace c (-1) := fun x ↦ by
    rw [mem_peirceEigenspace_iff]
    have hcub := peirce_cubic_on_ortho h hc hcc (hu_orth x)
    simp only [mul_sub, mul_smul_comm]
    linear_combination (norm := module) (1 / 3 : ℝ) • hcub
  have hpmh_mem : ∀ x : A,
      -(2 : ℝ) • (c * (c * u x)) - c * u x + u x ∈ peirceEigenspace c (-1 / 2) := fun x ↦ by
    rw [mem_peirceEigenspace_iff]
    have hcub := peirce_cubic_on_ortho h hc hcc (hu_orth x)
    simp only [mul_add, mul_sub, mul_smul_comm, neg_smul, mul_neg]
    linear_combination (norm := module) -(1 / 2 : ℝ) • hcub
  have hph_mem : ∀ x : A,
      (2 / 3 : ℝ) • (c * (c * u x)) + c * u x + (1 / 3 : ℝ) • u x ∈
        peirceEigenspace c (1 / 2) := fun x ↦ by
    rw [mem_peirceEigenspace_iff]
    have hcub := peirce_cubic_on_ortho h hc hcc (hu_orth x)
    simp only [mul_add, mul_smul_comm]
    linear_combination (norm := module) (1 / 6 : ℝ) • hcub
  have hu_add : ∀ x y : A, u (x + y) = u x + u y := fun x y ↦ by
    simp only [u, B.add_right]; module
  have hu_smul : ∀ (r : ℝ) (x : A), u (r • x) = r • u x := fun r x ↦ by
    simp only [u, B.smul_right]; module
  have hsum_eq : ∀ x : A,
      (θ * B c x) • c + ((4 / 3 : ℝ) • (c * (c * u x)) - (1 / 3 : ℝ) • u x) +
        (-(2 : ℝ) • (c * (c * u x)) - c * u x + u x) +
        ((2 / 3 : ℝ) • (c * (c * u x)) + c * u x + (1 / 3 : ℝ) • u x) = x := fun x ↦ by
    dsimp only [u]; module
  refine
    { toFun x :=
        (⟨(θ * B c x) • c, hp1_mem x⟩,
         ⟨(4 / 3 : ℝ) • (c * (c * u x)) - (1 / 3 : ℝ) • u x, hpm1_mem x⟩,
         ⟨-(2 : ℝ) • (c * (c * u x)) - c * u x + u x, hpmh_mem x⟩,
         ⟨(2 / 3 : ℝ) • (c * (c * u x)) + c * u x + (1 / 3 : ℝ) • u x, hph_mem x⟩)
      invFun p := (p.1 : A) + (p.2.1 : A) + (p.2.2.1 : A) + (p.2.2.2 : A)
      map_add' x y := by
        simp only [Prod.mk_add_mk]
        refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_)
          (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
        · simp only [B.add_right, Submodule.coe_add]; module
        · simp only [hu_add, mul_add, Submodule.coe_add]; module
        · simp only [hu_add, mul_add, Submodule.coe_add]; module
        · simp only [hu_add, mul_add, Submodule.coe_add]; module
      map_smul' r x := by
        simp only [RingHom.id_apply, Prod.smul_mk]
        refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_)
          (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
        · simp only [B.smul_right, Submodule.coe_smul]; module
        · simp only [hu_smul, mul_smul_comm, Submodule.coe_smul]; module
        · simp only [hu_smul, mul_smul_comm, Submodule.coe_smul]; module
        · simp only [hu_smul, mul_smul_comm, Submodule.coe_smul]; module
      left_inv x := hsum_eq x
      right_inv p := by
        let s : A := (p.1 : A) + (p.2.1 : A) + (p.2.2.1 : A) + (p.2.2.2 : A)
        have hzero :
            ((θ * B c s) • c - (p.1 : A)) +
            (((4 / 3 : ℝ) • (c * (c * u s)) - (1 / 3 : ℝ) • u s) - (p.2.1 : A)) +
            ((-(2 : ℝ) • (c * (c * u s)) - c * u s + u s) - (p.2.2.1 : A)) +
            (((2 / 3 : ℝ) • (c * (c * u s)) + c * u s + (1 / 3 : ℝ) • u s) - (p.2.2.2 : A)) =
              0 := by
          have hs := hsum_eq s
          dsimp only [s] at hs ⊢
          linear_combination (norm := module) hs
        obtain ⟨hd1, hd2, hd3, hd4⟩ := peirce_sum_eq_zero hB hI c
          (Submodule.sub_mem _ (hp1_mem s) p.1.2)
          (Submodule.sub_mem _ (hpm1_mem s) p.2.1.2)
          (Submodule.sub_mem _ (hpmh_mem s) p.2.2.1.2)
          (Submodule.sub_mem _ (hph_mem s) p.2.2.2.2) hzero
        exact Prod.ext (Subtype.ext (sub_eq_zero.mp hd1))
          (Prod.ext (Subtype.ext (sub_eq_zero.mp hd2))
            (Prod.ext (Subtype.ext (sub_eq_zero.mp hd3))
              (Subtype.ext (sub_eq_zero.mp hd4)))) }

/-- Inverse evaluation of `HsiangAlgebra.peirceDecompEquiv`: sums the four eigenspace components. -/
@[simp, grind =]
theorem peirceDecompEquiv_symm_apply {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    (p : peirceEigenspace c 1 × peirceEigenspace c (-1) ×
      peirceEigenspace c (-1 / 2) × peirceEigenspace c (1 / 2)) :
    (peirceDecompEquiv h hc hcc).symm p =
      (p.1 : A) + (p.2.1 : A) + (p.2.2.1 : A) + (p.2.2.2 : A) := rfl

/-- Orthogonal direct-sum Peirce decomposition of an exact radial Hsiang algebra at any nonzero
idempotent `c`: every `x : A` writes uniquely as `x₁ + x₂ + x₃ + x₄` in the four eigenspaces
`A_c(1)`, `A_c(-1)`, `A_c(-1/2)`, `A_c(1/2)`. -/
theorem peirce_decomp_exactRadialHsiang {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) {c : A} (hc : c ≠ 0) (hcc : c * c = c) (x : A) :
    ∃! p : peirceEigenspace c 1 × peirceEigenspace c (-1) ×
        peirceEigenspace c (-1 / 2) × peirceEigenspace c (1 / 2),
      x = (p.1 : A) + (p.2.1 : A) + (p.2.2.1 : A) + (p.2.2.2 : A) := by
  let e := peirceDecompEquiv h hc hcc
  refine ⟨e x, (e.symm_apply_apply x).symm, fun q hq ↦ ?_⟩
  apply e.symm.injective
  rw [e.symm_apply_apply, peirceDecompEquiv_symm_apply, ← hq]

/-- The four Peirce eigenspaces span the whole exact radial Hsiang algebra `A`. -/
theorem peirce_sup_eq_top {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) {c : A} (hc : c ≠ 0) (hcc : c * c = c) :
    peirceEigenspace c 1 ⊔ peirceEigenspace c (-1) ⊔
      peirceEigenspace c (-1 / 2) ⊔ peirceEigenspace c (1 / 2) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨p, hx, _⟩ := peirce_decomp_exactRadialHsiang h hc hcc x
  rw [hx]
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left p.1.2)))
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right p.2.1.2))))
      (Submodule.mem_sup_left (Submodule.mem_sup_right p.2.2.1.2)))
    (Submodule.mem_sup_right p.2.2.2.2)

/-- Dimension sum identity `finrank ℝ A = 1 + n₁ + n₂ + n_{1/2}` for a finite-dimensional exact
radial Hsiang algebra. -/
theorem finrank_eq_one_add_peirceDims [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) {c : A} (hc : c ≠ 0) (hcc : c * c = c) :
    Module.finrank ℝ A = 1 + peirceDimNegOne c + peirceDimNegHalf c + peirceDimHalf c := by
  have hfr := (peirceDecompEquiv h hc hcc).finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    finrank_peirceEigenspace_one h hc hcc] at hfr
  change Module.finrank ℝ A = 1 + (peirceDimNegOne c + (peirceDimNegHalf c + peirceDimHalf c))
    at hfr
  omega

/-- Exactness trace identity `dim A_c(1/2) + 2 = 2 * dim A_c(-1) + dim A_c(-1/2)` in a
finite-dimensional exact radial Hsiang algebra. -/
theorem peirceDimHalf_add_two [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) {c : A} (hc : c ≠ 0) (hcc : c * c = c) :
    peirceDimHalf c + 2 = 2 * peirceDimNegOne c + peirceDimNegHalf c := by
  let e := peirceDecompEquiv h hc hcc
  let D : (peirceEigenspace c 1 × peirceEigenspace c (-1) ×
      peirceEigenspace c (-1 / 2) × peirceEigenspace c (1 / 2)) →ₗ[ℝ]
      (peirceEigenspace c 1 × peirceEigenspace c (-1) ×
      peirceEigenspace c (-1 / 2) × peirceEigenspace c (1 / 2)) :=
    LinearMap.prodMap ((1 : ℝ) • LinearMap.id)
      (LinearMap.prodMap ((-1 : ℝ) • LinearMap.id)
        (LinearMap.prodMap ((-1 / 2 : ℝ) • LinearMap.id) ((1 / 2 : ℝ) • LinearMap.id)))
  have hconj : e.conj (LinearMap.mulLeft ℝ c) = D := by
    apply LinearMap.ext
    intro p
    apply e.symm.injective
    change e.symm (e (c * e.symm p)) = e.symm (D p)
    rw [e.symm_apply_apply, peirceDecompEquiv_symm_apply, peirceDecompEquiv_symm_apply]
    have h1 := (mem_peirceEigenspace_iff c 1 p.1.1).mp p.1.2
    have h2 := (mem_peirceEigenspace_iff c (-1) p.2.1.1).mp p.2.1.2
    have h3 := (mem_peirceEigenspace_iff c (-1 / 2) p.2.2.1.1).mp p.2.2.1.2
    have h4 := (mem_peirceEigenspace_iff c (1 / 2) p.2.2.2.1).mp p.2.2.2.2
    simp only [D, LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Submodule.coe_smul, mul_add, h1, h2, h3, h4]
  have htr0 : LinearMap.trace ℝ _ D = 0 := by
    rw [← hconj, LinearMap.trace_conj', h.trace_eq_zero c]
  have htrD : LinearMap.trace ℝ _ D =
      (1 : ℝ) * (Module.finrank ℝ (peirceEigenspace c 1) : ℝ) +
      (-1 : ℝ) * (peirceDimNegOne c : ℝ) +
      (-1 / 2 : ℝ) * (peirceDimNegHalf c : ℝ) +
      (1 / 2 : ℝ) * (peirceDimHalf c : ℝ) := by
    simp only [D, LinearMap.trace_prodMap', map_smul, LinearMap.trace_id, smul_eq_mul]
    change (1 : ℝ) * (Module.finrank ℝ (peirceEigenspace c 1) : ℝ) +
      ((-1 : ℝ) * (peirceDimNegOne c : ℝ) +
      ((-1 / 2 : ℝ) * (peirceDimNegHalf c : ℝ) + (1 / 2 : ℝ) * (peirceDimHalf c : ℝ))) = _
    ring
  rw [finrank_peirceEigenspace_one h hc hcc] at htrD
  have hreal : (peirceDimHalf c : ℝ) + 2 =
      2 * (peirceDimNegOne c : ℝ) + (peirceDimNegHalf c : ℝ) := by
    push_cast at htrD
    linarith
  exact_mod_cast hreal

/-- Subtraction form of the Peirce `1/2`-dimension law:
`dim A_c(1/2) = 2 * dim A_c(-1) + dim A_c(-1/2) - 2` (with `2 * n₁ + n₂ ≥ 2`). -/
theorem peirceDimHalf_eq [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) {c : A} (hc : c ≠ 0) (hcc : c * c = c) :
    peirceDimHalf c = 2 * peirceDimNegOne c + peirceDimNegHalf c - 2 := by
  have hadd := peirceDimHalf_add_two h hc hcc
  omega

/-- Additive form of the total dimension law:
`finrank ℝ A + 1 = 3 * dim A_c(-1) + 2 * dim A_c(-1/2)`. -/
theorem finrank_add_one_eq_peirceDims [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) {c : A} (hc : c ≠ 0) (hcc : c * c = c) :
    Module.finrank ℝ A + 1 = 3 * peirceDimNegOne c + 2 * peirceDimNegHalf c := by
  have hsum := finrank_eq_one_add_peirceDims h hc hcc
  have hhalf := peirceDimHalf_add_two h hc hcc
  omega

/-- Total dimension law for a finite-dimensional exact radial Hsiang algebra:
`finrank ℝ A = 3 * dim A_c(-1) + 2 * dim A_c(-1/2) - 1`. -/
theorem finrank_eq_peirceDims [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) {c : A} (hc : c ≠ 0) (hcc : c * c = c) :
    Module.finrank ℝ A = 3 * peirceDimNegOne c + 2 * peirceDimNegHalf c - 1 := by
  have hadd := finrank_add_one_eq_peirceDims h hc hcc
  omega

/-- Helper: if `a • L_c² w + b • L_c w + d • w = 0` in an exact radial Hsiang algebra, then each
Peirce component `w_μ` satisfies `(a μ² + b μ + d) • w_μ = 0`. -/
private lemma peirce_quad_components {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {a b d : ℝ} {w : A}
    (hq : a • (c * (c * w)) + b • (c * w) + d • w = 0) :
    ∃ (w₁ w₂ w₃ w₄ : A),
      w₁ ∈ peirceEigenspace c 1 ∧ w₂ ∈ peirceEigenspace c (-1) ∧
      w₃ ∈ peirceEigenspace c (-1 / 2) ∧ w₄ ∈ peirceEigenspace c (1 / 2) ∧
      w = w₁ + w₂ + w₃ + w₄ ∧
      (a + b + d) • w₁ = 0 ∧ (a - b + d) • w₂ = 0 ∧
      (a / 4 - b / 2 + d) • w₃ = 0 ∧ (a / 4 + b / 2 + d) • w₄ = 0 := by
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp h
  obtain ⟨p, hw, _⟩ := peirce_decomp_exactRadialHsiang h hc hcc w
  have h1 := (mem_peirceEigenspace_iff c 1 p.1.1).mp p.1.2
  have h2 := (mem_peirceEigenspace_iff c (-1) p.2.1.1).mp p.2.1.2
  have h3 := (mem_peirceEigenspace_iff c (-1 / 2) p.2.2.1.1).mp p.2.2.1.2
  have h4 := (mem_peirceEigenspace_iff c (1 / 2) p.2.2.2.1).mp p.2.2.2.2
  have hcw : c * w = (1 : ℝ) • p.1.1 + (-1 : ℝ) • p.2.1.1 +
      (-1 / 2 : ℝ) • p.2.2.1.1 + (1 / 2 : ℝ) • p.2.2.2.1 := by
    rw [hw]; simp only [mul_add, h1, h2, h3, h4]
  have hccw : c * (c * w) = (1 : ℝ) • p.1.1 + (1 : ℝ) • p.2.1.1 +
      (1 / 4 : ℝ) • p.2.2.1.1 + (1 / 4 : ℝ) • p.2.2.2.1 := by
    rw [hcw]
    simp only [mul_add, mul_smul_comm, h1, h2, h3, h4, smul_smul]
    norm_num
  have hsum0 : (a + b + d) • p.1.1 + (a - b + d) • p.2.1.1 +
      (a / 4 - b / 2 + d) • p.2.2.1.1 + (a / 4 + b / 2 + d) • p.2.2.2.1 = 0 := by
    rw [hccw, hcw, hw] at hq
    linear_combination (norm := module) hq
  obtain ⟨z₁, z₂, z₃, z₄⟩ := peirce_sum_eq_zero hB hI c
    (Submodule.smul_mem _ _ p.1.2) (Submodule.smul_mem _ _ p.2.1.2)
    (Submodule.smul_mem _ _ p.2.2.1.2) (Submodule.smul_mem _ _ p.2.2.2.2) hsum0
  exact ⟨p.1.1, p.2.1.1, p.2.2.1.1, p.2.2.2.1, p.1.2, p.2.1.2, p.2.2.1.2, p.2.2.2.2,
    hw, z₁, z₂, z₃, z₄⟩

/-- Peirce fusion rule on `A_c(-1)`: for `u ∈ A_c(-1)`, `u * u = -(θ * B u u) • c`. -/
theorem mul_self_of_mem_peirceNegOne {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {u : A} (hu : u ∈ peirceEigenspace c (-1)) :
    u * u = -(θ * B u u) • c := by
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp h
  have hc1 : c ∈ peirceEigenspace c 1 := (mem_peirceEigenspace_iff c 1 c).mpr (by simpa using hcc)
  have hu_orth : B c u = 0 := peirce_orthog_of_ne hI c (by norm_num) hc1 hu
  have hcu : c * u = -u := by simpa using (mem_peirceEigenspace_iff c (-1) u).mp hu
  have hccu : c * (c * u) = u := by rw [hcu, mul_neg, hcu, neg_neg]
  have hBuuc : B (u * u) c = -B u u := by
    calc B (u * u) c = B u (u * c) := ((isInvariantMetric_def B).mp hI).2 u u c
      _ = B u (c * u) := by rw [mul_comm u c]
      _ = B u (-u) := by rw [hcu]
      _ = -B u u := map_neg (B u) u
  have he2 := (exact_quartic_ortho_coeffs h hc hcc hu_orth).2.1
  rw [hccu, hcu, hBuuc] at he2
  simp only [neg_mul, mul_neg, neg_neg] at he2
  let z : A := u * u + (θ * B u u) • c
  have hquad : (4 : ℝ) • (c * (c * z)) + (-6 : ℝ) • (c * z) + (5 : ℝ) • z = 0 := by
    simp only [z, mul_add, mul_smul_comm, hcc]
    linear_combination (norm := module) he2
  obtain ⟨z₁, z₂, z₃, z₄, _, _, _, _, hz, h1, h2, h3, h4⟩ :=
    peirce_quad_components h hc hcc hquad
  have hz₁ : z₁ = 0 := (smul_eq_zero.mp h1).resolve_left (by norm_num)
  have hz₂ : z₂ = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hz₃ : z₃ = 0 := (smul_eq_zero.mp h3).resolve_left (by norm_num)
  have hz₄ : z₄ = 0 := (smul_eq_zero.mp h4).resolve_left (by norm_num)
  have hz0 : z = 0 := by rw [hz, hz₁, hz₂, hz₃, hz₄]; simp
  dsimp only [z] at hz0
  linear_combination (norm := module) hz0

/-- Polarized Peirce fusion rule on `A_c(-1)`: for `u, v ∈ A_c(-1)`,
`u * v = -(θ * B u v) • c`. -/
theorem mul_of_mem_peirceNegOne {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {u v : A} (hu : u ∈ peirceEigenspace c (-1)) (hv : v ∈ peirceEigenspace c (-1)) :
    u * v = -(θ * B u v) • c := by
  obtain ⟨hB, _, _, _⟩ := isExactRadialHsiang_iff.mp h
  have h1 := mul_self_of_mem_peirceNegOne h hc hcc (Submodule.add_mem _ hu hv)
  have h2 := mul_self_of_mem_peirceNegOne h hc hcc hu
  have h3 := mul_self_of_mem_peirceNegOne h hc hcc hv
  simp only [add_mul, mul_add, mul_comm v u, map_add, LinearMap.add_apply, hB.symm v u] at h1
  have h2eq : (2 : ℝ) • (u * v) = (2 : ℝ) • (-(θ * B u v) • c) := by
    linear_combination (norm := module) h1 - h2 - h3
  exact (smul_right_injective A (by norm_num : (2 : ℝ) ≠ 0)) h2eq

/-- Peirce fusion rule between `A_c(-1)` and `A_c(-1/2)`: for `u ∈ A_c(-1)` and
`v ∈ A_c(-1/2)`, the product `u * v` lies in `A_c(1/2)`. -/
theorem mul_mem_peirceHalf_of_mem_peirceNegOne_negHalf {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {u v : A} (hu : u ∈ peirceEigenspace c (-1)) (hv : v ∈ peirceEigenspace c (-1 / 2)) :
    u * v ∈ peirceEigenspace c (1 / 2) := by
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp h
  have hc1 : c ∈ peirceEigenspace c 1 := (mem_peirceEigenspace_iff c 1 c).mpr (by simpa using hcc)
  have hu_orth : B c u = 0 := peirce_orthog_of_ne hI c (by norm_num) hc1 hu
  have hv_orth : B c v = 0 := peirce_orthog_of_ne hI c (by norm_num) hc1 hv
  have huv_orth : B c (u + v) = 0 := by rw [B.add_right, hu_orth, hv_orth, add_zero]
  have hBuv : B u v = 0 := peirce_orthog_of_ne hI c (by norm_num) hu hv
  have hBvu : B v u = 0 := by rw [hB.symm v u, hBuv]
  have hcu : c * u = -u := by simpa using (mem_peirceEigenspace_iff c (-1) u).mp hu
  have hcv : c * v = (-1 / 2 : ℝ) • v := (mem_peirceEigenspace_iff c (-1 / 2) v).mp hv
  have hBuvc : B (u * v) c = 0 := by
    calc B (u * v) c = B u (v * c) := ((isInvariantMetric_def B).mp hI).2 u v c
      _ = B u (c * v) := by rw [mul_comm v c]
      _ = B u ((-1 / 2 : ℝ) • v) := by rw [hcv]
      _ = (-1 / 2 : ℝ) * B u v := B.smul_right _ _ _
      _ = 0 := by rw [hBuv, mul_zero]
  have he_uv := (exact_quartic_ortho_coeffs h hc hcc huv_orth).2.1
  have he_u := (exact_quartic_ortho_coeffs h hc hcc hu_orth).2.1
  have he_v := (exact_quartic_ortho_coeffs h hc hcc hv_orth).2.1
  have hquad : (8 : ℝ) • (c * (c * (u * v))) + (-8 : ℝ) • (c * (u * v)) +
      (2 : ℝ) • (u * v) = 0 := by
    have hdiff : ∀ (x y : A), x = 0 → y = 0 → x - y = 0 := fun _ _ hx hy ↦ by rw [hx, hy, sub_self]
    have h0 := hdiff _ _ (hdiff _ _ he_uv he_u) he_v
    simp only [mul_add, add_mul, hcu, hcv, mul_neg, neg_mul, smul_mul_assoc,
      mul_smul_comm, mul_comm v u, map_add, LinearMap.add_apply, hBuv, hBvu, hBuvc] at h0
    linear_combination (norm := module) h0
  obtain ⟨w₁, w₂, w₃, w₄, _, _, _, hw₄, hw, h1, h2, h3, _⟩ :=
    peirce_quad_components h hc hcc hquad
  have hw₁ : w₁ = 0 := (smul_eq_zero.mp h1).resolve_left (by norm_num)
  have hw₂ : w₂ = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hw₃ : w₃ = 0 := (smul_eq_zero.mp h3).resolve_left (by norm_num)
  rw [hw, hw₁, hw₂, hw₃, zero_add, zero_add, zero_add]
  exact hw₄

/-- Diagonal Peirce fusion rule on `A_c(-1/2)`: for `v ∈ A_c(-1/2)`,
`v * v + (1 / 2 * θ * B v v) • c ∈ A_c(-1/2)`. -/
private lemma mul_self_add_mem_peirceNegHalf {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {v : A} (hv : v ∈ peirceEigenspace c (-1 / 2)) :
    v * v + (1 / 2 * θ * B v v) • c ∈ peirceEigenspace c (-1 / 2) := by
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp h
  obtain ⟨hcc_norm, hθ_pos⟩ := h.idempotent_norm hc hcc
  have hθB : θ * B c c = 1 := by rw [hcc_norm, mul_one_div_cancel (ne_of_gt hθ_pos)]
  have hc1 : c ∈ peirceEigenspace c 1 := (mem_peirceEigenspace_iff c 1 c).mpr (by simpa using hcc)
  have hv_orth : B c v = 0 := peirce_orthog_of_ne hI c (by norm_num) hc1 hv
  have hcv : c * v = (-1 / 2 : ℝ) • v := (mem_peirceEigenspace_iff c (-1 / 2) v).mp hv
  have hccv : c * (c * v) = (1 / 4 : ℝ) • v := by
    rw [hcv, mul_smul_comm, hcv, smul_smul]; norm_num
  have hBvvc : B (v * v) c = -(1 / 2 : ℝ) * B v v := by
    calc B (v * v) c = B v (v * c) := ((isInvariantMetric_def B).mp hI).2 v v c
      _ = B v (c * v) := by rw [mul_comm v c]
      _ = B v ((-1 / 2 : ℝ) • v) := by rw [hcv]
      _ = (-1 / 2 : ℝ) * B v v := B.smul_right _ _ _
      _ = -(1 / 2 : ℝ) * B v v := by ring
  have he2 := (exact_quartic_ortho_coeffs h hc hcc hv_orth).2.1
  rw [hccv, hcv, hBvvc] at he2
  simp only [smul_mul_assoc, mul_smul_comm] at he2
  have hquad : (4 : ℝ) • (c * (c * (v * v))) + (-2 : ℝ) • (c * (v * v)) +
      (-2 : ℝ) • (v * v) = 0 := by
    linear_combination (norm := module) he2
  obtain ⟨w₁, w₂, w₃, w₄, hw₁, _, hw₃, _, hw, _, h2, _, h4⟩ :=
    peirce_quad_components h hc hcc hquad
  have hw₂ : w₂ = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hw₄ : w₄ = 0 := (smul_eq_zero.mp h4).resolve_left (by norm_num)
  have hvv : v * v = w₁ + w₃ := by rw [hw, hw₂, hw₄, add_zero, add_zero]
  rw [peirceEigenspace_one_eq_span h hc hcc, Submodule.mem_span_singleton] at hw₁
  obtain ⟨α, rfl⟩ := hw₁
  have hBw₃c : B w₃ c = 0 := peirce_orthog_of_ne hI c (by norm_num) hw₃ hc1
  have hα : α = -(1 / 2 * θ * B v v) := by
    have hpair := congrArg (fun x ↦ B x c) hvv
    simp only [hBvvc, B.add_left, B.smul_left, hBw₃c, add_zero] at hpair
    have hmul : θ * (-(1 / 2 : ℝ) * B v v) = θ * (α * B c c) :=
      congrArg (fun r ↦ θ * r) hpair
    have : θ * (α * B c c) = α := by
      calc θ * (α * B c c) = α * (θ * B c c) := by ring
        _ = α := by rw [hθB, mul_one]
    linarith
  have htarget : v * v + (1 / 2 * θ * B v v) • c = w₃ := by
    rw [hvv, hα]
    module
  rw [htarget]
  exact hw₃

/-- Bilinear Peirce fusion rule on `A_c(-1/2)`: for `v, w ∈ A_c(-1/2)`,
`v * w + (1 / 2 * θ * B v w) • c ∈ A_c(-1/2)`. -/
theorem mul_add_mem_peirceNegHalf {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {v w : A} (hv : v ∈ peirceEigenspace c (-1 / 2)) (hw : w ∈ peirceEigenspace c (-1 / 2)) :
    v * w + (1 / 2 * θ * B v w) • c ∈ peirceEigenspace c (-1 / 2) := by
  obtain ⟨hB, _, _, _⟩ := isExactRadialHsiang_iff.mp h
  have h1 := mul_self_add_mem_peirceNegHalf h hc hcc (Submodule.add_mem _ hv hw)
  have h2 := mul_self_add_mem_peirceNegHalf h hc hcc hv
  have h3 := mul_self_add_mem_peirceNegHalf h hc hcc hw
  have hsub := Submodule.sub_mem _ (Submodule.sub_mem _ h1 h2) h3
  have hscale := Submodule.smul_mem _ (1 / 2 : ℝ) hsub
  have heq : (1 / 2 : ℝ) •
      (((v + w) * (v + w) + (1 / 2 * θ * B (v + w) (v + w)) • c) -
        (v * v + (1 / 2 * θ * B v v) • c) -
        (w * w + (1 / 2 * θ * B w w) • c)) =
      v * w + (1 / 2 * θ * B v w) • c := by
    simp only [add_mul, mul_add, mul_comm w v, map_add, LinearMap.add_apply, hB.symm w v]
    module
  rwa [heq] at hscale

/-- Closure of the hidden Jordan carrier `A_c(1) ⊔ A_c(-1/2)` under the Hsiang product `*`. -/
theorem mul_mem_hidden_of_mem_hidden {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {x y : A}
    (hx : x ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2))
    (hy : y ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2)) :
    x * y ∈ peirceEigenspace c 1 ⊔ peirceEigenspace c (-1 / 2) := by
  rw [Submodule.mem_sup] at hx hy
  obtain ⟨x₁, hx₁, v, hv, rfl⟩ := hx
  obtain ⟨y₁, hy₁, w, hw, rfl⟩ := hy
  rw [peirceEigenspace_one_eq_span h hc hcc, Submodule.mem_span_singleton] at hx₁ hy₁
  obtain ⟨α, rfl⟩ := hx₁
  obtain ⟨β, rfl⟩ := hy₁
  have hcv : c * v = (-1 / 2 : ℝ) • v := (mem_peirceEigenspace_iff c (-1 / 2) v).mp hv
  have hcw : c * w = (-1 / 2 : ℝ) • w := (mem_peirceEigenspace_iff c (-1 / 2) w).mp hw
  have hvw := mul_add_mem_peirceNegHalf h hc hcc hv hw
  have hc1 : c ∈ peirceEigenspace c 1 := (mem_peirceEigenspace_iff c 1 c).mpr (by simpa using hcc)
  have hdecomp : (α • c + v) * (β • c + w) =
      (α * β - 1 / 2 * θ * B v w) • c +
        ((-(α / 2) • w + -(β / 2) • v) + (v * w + (1 / 2 * θ * B v w) • c)) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hcc, mul_comm v c, hcv, hcw]
    module
  rw [hdecomp]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.smul_mem _ _ hc1))
    (Submodule.mem_sup_right
      (Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ hw) (Submodule.smul_mem _ _ hv)) hvw))

/-- Cubic identity on `A_c(-1/2)` in an exact radial Hsiang algebra: for `v ∈ A_c(-1/2)` and
`z = v * v + (1 / 2 * θ * B v v) • c ∈ A_c(-1/2)`, we have
`z * v = -(1 / 2 * θ * B z v) • c + (1 / 2 * θ * B v v) • v` and
`(v * v) * v = -(1 / 2 * θ * B z v) • c + (3 / 4 * θ * B v v) • v`. -/
theorem peirceNegHalf_cube_formula {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsExactRadialHsiang B θ) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {v : A} (hv : v ∈ peirceEigenspace c (-1 / 2)) :
    let z : A := v * v + (1 / 2 * θ * B v v) • c
    z * v = -(1 / 2 * θ * B z v) • c + (1 / 2 * θ * B v v) • v ∧
      (v * v) * v = -(1 / 2 * θ * B z v) • c + (3 / 4 * θ * B v v) • v := by
  intro z
  obtain ⟨hB, hI, _, _⟩ := isExactRadialHsiang_iff.mp h
  have hc1 : c ∈ peirceEigenspace c 1 := (mem_peirceEigenspace_iff c 1 c).mpr (by simpa using hcc)
  have hv_orth : B c v = 0 := peirce_orthog_of_ne hI c (by norm_num) hc1 hv
  have hcv : c * v = (-1 / 2 : ℝ) • v := (mem_peirceEigenspace_iff c (-1 / 2) v).mp hv
  have hz_mem : z ∈ peirceEigenspace c (-1 / 2) := mul_self_add_mem_peirceNegHalf h hc hcc hv
  have hcz : c * z = (-1 / 2 : ℝ) • z := (mem_peirceEigenspace_iff c (-1 / 2) z).mp hz_mem
  have hzv_mem : z * v + (1 / 2 * θ * B z v) • c ∈ peirceEigenspace c (-1 / 2) :=
    mul_add_mem_peirceNegHalf h hc hcc hz_mem hv
  have hczv : c * (z * v) = (-1 / 2 : ℝ) • (z * v) - (3 / 4 * θ * B z v) • c := by
    have h0 := (mem_peirceEigenspace_iff c (-1 / 2) _).mp hzv_mem
    simp only [mul_add, mul_smul_comm, hcc] at h0
    linear_combination (norm := module) h0
  have hvv_eq : v * v = z - (1 / 2 * θ * B v v) • c := by
    dsimp only [z]; module
  have hcvv : c * (v * v) = (-1 / 2 : ℝ) • z - (1 / 2 * θ * B v v) • c := by
    rw [hvv_eq, mul_sub, mul_smul_comm, hcz, hcc]
  have hvvv_eq : (v * v) * v = z * v + (1 / 4 * θ * B v v) • v := by
    rw [hvv_eq, sub_mul, smul_mul_assoc, hcv]
    module
  have hcvvv : c * ((v * v) * v) = (-1 / 2 : ℝ) • (z * v) - (3 / 4 * θ * B z v) • c -
      (1 / 8 * θ * B v v) • v := by
    rw [hvvv_eq, mul_add, mul_smul_comm, hczv, hcv]
    module
  have hBvvc : B (v * v) c = -(1 / 2 : ℝ) * B v v := by
    calc B (v * v) c = B v (v * c) := ((isInvariantMetric_def B).mp hI).2 v v c
      _ = B v (c * v) := by rw [mul_comm v c]
      _ = B v ((-1 / 2 : ℝ) • v) := by rw [hcv]
      _ = (-1 / 2 : ℝ) * B v v := B.smul_right _ _ _
      _ = -(1 / 2 : ℝ) * B v v := by ring
  have hBvvv : B (v * v) v = B z v := by
    rw [hvv_eq, B.sub_left, B.smul_left, hv_orth, mul_zero, sub_zero]
  have he3 := (exact_quartic_ortho_coeffs h hc hcc hv_orth).2.2.1
  rw [hcvvv, hcvv, hcv, hBvvc, hBvvv] at he3
  simp only [sub_mul, smul_mul_assoc, hcv, mul_comm v (v * v), hvvv_eq] at he3
  have h10 : (-10 : ℝ) • (z * v) =
      (-10 : ℝ) • (-(1 / 2 * θ * B z v) • c + (1 / 2 * θ * B v v) • v) := by
    linear_combination (norm := module) he3
  have hzv : z * v = -(1 / 2 * θ * B z v) • c + (1 / 2 * θ * B v v) • v :=
    smul_right_injective A (by norm_num : (-10 : ℝ) ≠ 0) h10
  refine ⟨hzv, ?_⟩
  rw [hvvv_eq, hzv]
  module

/-- Constructing a nonzero idempotent from a Peirce `(-1)`-eigenvector in a normalized radial
Hsiang algebra: if `u ∈ A_c(-1)` satisfies `B u u = 3 / 4`, then
`-(1 / 2) • c + (√3 / 2) • u` is a nonzero idempotent. -/
theorem idempotent_of_mem_peirceNegOne {B : LinearMap.BilinForm ℝ A}
    (h : IsNormalizedRadialHsiang B) {c : A} (hc : c ≠ 0) (hcc : c * c = c)
    {u : A} (hu : u ∈ peirceEigenspace c (-1)) (hBuu : B u u = 3 / 4) :
    (-(1 / 2 : ℝ) • c + (Real.sqrt 3 / 2) • u ≠ 0) ∧
      (-(1 / 2 : ℝ) • c + (Real.sqrt 3 / 2) • u) * (-(1 / 2 : ℝ) • c + (Real.sqrt 3 / 2) • u) =
        -(1 / 2 : ℝ) • c + (Real.sqrt 3 / 2) • u := by
  have hEx := (isNormalizedRadialHsiang_def B).mp h
  obtain ⟨_, hI, _, _⟩ := isExactRadialHsiang_iff.mp hEx
  have hc1 : c ∈ peirceEigenspace c 1 := (mem_peirceEigenspace_iff c 1 c).mpr (by simpa using hcc)
  have hcu_orth : B u c = 0 := peirce_orthog_of_ne hI c (by norm_num) hu hc1
  have hBcc : B c c = 3 / 4 := h.idempotent_norm hc hcc
  have hcu : c * u = -u := by simpa using (mem_peirceEigenspace_iff c (-1) u).mp hu
  have huu : u * u = -c := by
    have h0 := mul_self_of_mem_peirceNegOne hEx hc hcc hu
    rw [hBuu] at h0
    simpa [show -((4 / 3 : ℝ) * (3 / 4)) = -1 by norm_num] using h0
  refine ⟨?_, ?_⟩
  · intro h0
    have hpair := congrArg (fun x ↦ B x c) h0
    simp only [map_add, map_smul, map_zero, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hBcc, hcu_orth] at hpair
    norm_num at hpair
  · have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hcoeff : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4 := by
      calc Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = (Real.sqrt 3 * Real.sqrt 3) / 4 := by ring
        _ = 3 / 4 := by rw [hsq3]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hcc,
      mul_comm u c, hcu, huu, smul_add, smul_neg, smul_smul, hcoeff]
    module

end PeirceSpectrum

end PeirceTheory

end HsiangAlgebra
