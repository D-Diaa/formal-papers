module

public import PaperLib.Algebra.HsiangAlgebra.Basic
public import Mathlib.Data.List.TFAE

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Pairwise
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Classification of Degenerate (Non-Exact) Radial Hsiang Algebras

Complete proof of the degenerate radial Hsiang theorem (Nadirashvili--Tkachev--Vlăduţ,
*Nonlinear Elliptic Equations and Nonassociative Algebras*, AMS, 2014, Section 6.6.3): for a
finite-dimensional commutative real algebra `A` equipped with a Euclidean invariant metric `B`
satisfying the radial Hsiang identity with parameter `θ`, the following are equivalent:

1. `¬ IsExact A` (some left multiplication operator has nonzero trace);
2. `Module.finrank ℝ (algSquareSubmodule A) = 1` (the linear span of products `x * y` is
   one-dimensional);
3. `∃ ω : A →ₗ[ℝ] ℝ, ω ≠ 0 ∧ ∀ x : A, cubicForm B x = (ω x) ^ 3` (the cubic form is the cube of a
   nonzero linear functional).

## Main declarations

- `HsiangAlgebra.algSquareSubmodule`, `HsiangAlgebra.algSquareSubmodule_def`,
  `HsiangAlgebra.mul_mem_algSquareSubmodule`
- `HsiangAlgebra.exists_maximal_idempotent_of_cubicForm_ne_zero`,
  `HsiangAlgebra.exists_maximal_idempotent_of_mul_ne_zero`
- `HsiangAlgebra.radialHsiang_iff_linearized`,
  `HsiangAlgebra.IsRadialHsiang.trace_repr_eq_smul_idempotent`,
  `HsiangAlgebra.IsRadialHsiang.idempotent_unique_of_not_isExact`
- `HsiangAlgebra.exists_cubicForm_eq_cube_of_finrank_algSquareSubmodule_eq_one`,
  `HsiangAlgebra.not_isExact_and_finrank_algSquareSubmodule_eq_one_of_cubicForm_eq_cube`,
  `HsiangAlgebra.finrank_algSquareSubmodule_eq_one_of_not_isExact`,
  `HsiangAlgebra.degenerate_radialHsiang_tfae`

## Source correspondence

- Literature: Nadirashvili--Tkachev--Vlăduţ, *Nonlinear Elliptic Equations and Nonassociative
  Algebras* (AMS, 2014), Section 6.6.3.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace HsiangAlgebra

/-! ### 1. The algebra square submodule $A^2$ -/

section AlgSquare

variable (A : Type*) [NonUnitalNonAssocRing A] [Module ℝ A]

/-- The algebra square submodule $A^2 = \mathrm{span}_{\mathbb{R}} \{x \cdot y \mid x, y \in A\}$
of a real nonassociative algebra. -/
def algSquareSubmodule : Submodule ℝ A :=
  Submodule.span ℝ (Set.range fun p : A × A ↦ p.1 * p.2)

/-- Definitional unfolding of `HsiangAlgebra.algSquareSubmodule`. -/
theorem algSquareSubmodule_def :
    algSquareSubmodule A = Submodule.span ℝ (Set.range fun p : A × A ↦ p.1 * p.2) := rfl

end AlgSquare

/-- Every product `x * y` lies in `algSquareSubmodule A`. -/
theorem mul_mem_algSquareSubmodule {A : Type*} [NonUnitalNonAssocRing A] [Module ℝ A]
    (x y : A) : x * y ∈ algSquareSubmodule A :=
  Submodule.subset_span ⟨(x, y), rfl⟩

/-! ### 2. Maximal idempotents with orthogonal eigenvalue bound $\le 1/2$ -/

section MaximalIdempotent

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
  [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]

/-- Algebraic first- and second-variation lemma: if a real degree-6 polynomial with zero constant
term is nonnegative on `ℝ`, then its linear coefficient vanishes and its quadratic coefficient is
nonnegative. -/
private lemma linear_zero_and_quad_nonneg_of_poly6_nonneg {c₁ c₂ c₃ c₄ c₅ c₆ : ℝ}
    (h : ∀ t : ℝ,
      0 ≤ c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 + c₆ * t ^ 6) :
    c₁ = 0 ∧ 0 ≤ c₂ := by
  have hc₁ : c₁ = 0 := by
    by_contra hne
    let M : ℝ := |c₂| + |c₃| + |c₄| + |c₅| + |c₆| + 1
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := min (1 / 2) (|c₁| / (2 * M))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (abs_pos.mpr hne) (by positivity))
    have hδ_le_one : δ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    have hδ_bound : δ * M ≤ |c₁| / 2 := by
      calc δ * M ≤ (|c₁| / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le
        _ = |c₁| / 2 := by field_simp
    let t : ℝ := if 0 < c₁ then -δ else δ
    have ht_abs : |t| = δ := by
      simp only [t]; split_ifs <;> simp [abs_of_pos hδ_pos]
    have hc₁t : c₁ * t = -(|c₁| * δ) := by
      simp only [t]
      split_ifs with hp
      · rw [abs_of_pos hp]; ring
      · have hn : c₁ < 0 := lt_of_le_of_ne (not_lt.mp hp) hne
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
      dsimp only [M]
      linarith [hterm c₂ 2 le_rfl, hterm c₃ 3 (by omega), hterm c₄ 4 (by omega),
        hterm c₅ 5 (by omega), hterm c₆ 6 (by omega), sq_nonneg δ]
    have htot := h t
    have hstrict : δ ^ 2 * M < |c₁| * δ := by
      calc δ ^ 2 * M = δ * (δ * M) := by ring
        _ ≤ δ * (|c₁| / 2) := mul_le_mul_of_nonneg_left hδ_bound hδ_pos.le
        _ < δ * |c₁| := mul_lt_mul_of_pos_left (half_lt_self (abs_pos.mpr hne)) hδ_pos
        _ = |c₁| * δ := mul_comm _ _
    linarith
  refine ⟨hc₁, ?_⟩
  subst hc₁
  by_contra hneg
  push Not at hneg
  let M : ℝ := |c₃| + |c₄| + |c₅| + |c₆| + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := min (1 / 2) ((-c₂) / (2 * M))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (neg_pos.mpr hneg) (by positivity))
  have hδ_le_one : δ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hδ_bound : δ * M ≤ (-c₂) / 2 := by
    calc δ * M ≤ ((-c₂) / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le
      _ = (-c₂) / 2 := by field_simp
  have hpow : ∀ k : ℕ, 3 ≤ k → δ ^ k ≤ δ ^ 3 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hδ_pos.le 3) (pow_le_one₀ hδ_pos.le hδ_le_one)
  have hterm : ∀ (c : ℝ) (k : ℕ), 3 ≤ k → c * δ ^ k ≤ |c| * δ ^ 3 := fun c k hk ↦
    le_trans (le_abs_self _) (by
      rw [abs_mul, abs_pow, abs_of_pos hδ_pos]
      exact mul_le_mul_of_nonneg_left (hpow k hk) (abs_nonneg c))
  have hrem : c₃ * δ ^ 3 + c₄ * δ ^ 4 + c₅ * δ ^ 5 + c₆ * δ ^ 6 ≤ δ ^ 3 * M := by
    dsimp only [M]
    linarith [hterm c₃ 3 le_rfl, hterm c₄ 4 (by omega), hterm c₅ 5 (by omega),
      hterm c₆ 6 (by omega), pow_nonneg hδ_pos.le 3]
  have htot := h δ
  have hstrict : δ ^ 3 * M < (-c₂) * δ ^ 2 := by
    calc δ ^ 3 * M = δ ^ 2 * (δ * M) := by ring
      _ ≤ δ ^ 2 * ((-c₂) / 2) := mul_le_mul_of_nonneg_left hδ_bound (sq_nonneg δ)
      _ < δ ^ 2 * (-c₂) :=
          mul_lt_mul_of_pos_left (half_lt_self (neg_pos.mpr hneg)) (sq_pos_of_pos hδ_pos)
      _ = (-c₂) * δ ^ 2 := mul_comm _ _
  linarith

/-- Expansion of `cubicForm B (z + t • y)` as a cubic polynomial in `t : ℝ`. -/
private lemma cubicForm_add_smul_eq {B : LinearMap.BilinForm ℝ A} (hI : IsInvariantMetric B)
    (z y : A) (t : ℝ) :
    cubicForm B (z + t • y) =
      cubicForm B z + ((1 / 2 : ℝ) * B (z * z) y) * t +
        ((1 / 2 : ℝ) * B (y * y) z) * t ^ 2 + cubicForm B y * t ^ 3 := by
  obtain ⟨hS, hAssoc⟩ := (isInvariantMetric_def B).mp hI
  have hzy_z : B (z * y) z = B (z * z) y := by rw [mul_comm z y, hAssoc y z z, hS.eq y (z * z)]
  have hyz_z : B (y * z) z = B (z * z) y := by rw [hAssoc y z z, hS.eq y (z * z)]
  have hzy_y : B (z * y) y = B (y * y) z := by rw [hAssoc z y y, hS.eq z (y * y)]
  have hyz_y : B (y * z) y = B (y * y) z := by rw [mul_comm y z, hAssoc z y y, hS.eq z (y * y)]
  simp only [cubicForm_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hzy_z, hyz_z, hzy_y, hyz_y]
  ring

/-- Any finite-dimensional commutative Euclidean metrized algebra whose cubic form is not
identically zero contains a nonzero idempotent `c` whose left multiplication satisfies the
second-variation bound `B (c * y) y ≤ (1 / 2) * B y y` on the orthogonal complement `B c y = 0`. -/
theorem exists_maximal_idempotent_of_cubicForm_ne_zero [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    (hu : ∃ x : A, cubicForm B x ≠ 0) :
    ∃ c : A, c ≠ 0 ∧ c * c = c ∧ ∀ y : A, B c y = 0 → B (c * y) y ≤ (1 / 2 : ℝ) * B y y := by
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
      convert h1.add h2 using 1
      ext w
      simp [Finset.sum_insert ha]
  have hfE_cont : Continuous fE := by
    rw [show fE = fun w : EuclideanSpace ℝ (Fin n) ↦
        (1 / 6 : ℝ) * ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (w i * w j * w k) * B (b i * b j) (b k) from funext hfE_eq]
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
        have hinv : ‖v‖ ^ 3 * (‖v‖⁻¹ ^ 3 * cubicForm B v) = cubicForm B v := by field_simp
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
        have hinv : ‖v‖ ^ 3 * ((-‖v‖⁻¹) ^ 3 * cubicForm B v) = -cubicForm B v := by field_simp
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
  have hvar : ∀ y : A,
      B (z * z) y = 6 * cubicForm B z * B z y ∧
        (B z y = 0 → B (z * y) y ≤ 3 * cubicForm B z * B y y) := by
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
    obtain ⟨hc₁, hc₂⟩ := linear_zero_and_quad_nonneg_of_poly6_nonneg hpoly
    have hu₀_ne : u₀ ≠ 0 := ne_of_gt hz_pos
    have hgrad : B (z * z) y = 6 * u₀ * B z y := by
      have ha₁_eq : 3 * u₀ * b₁ - 2 * a₁ = 0 :=
        mul_left_cancel₀ hu₀_ne (by linarith)
      dsimp only [a₁, b₁] at ha₁_eq
      linarith
    refine ⟨hgrad, fun hzy ↦ ?_⟩
    have hb₁_zero : b₁ = 0 := by simp [b₁, hzy]
    have ha₁_zero : a₁ = 0 := by simp [a₁, hgrad, hzy]
    rw [hb₁_zero, ha₁_zero] at hc₂
    have hBzyy : B (z * y) y = B (y * y) z := by
      rw [((isInvariantMetric_def B).mp hI).2 z y y, hB.symm z (y * y)]
    have h2 : 0 ≤ u₀ * (3 * u₀ * B y y - B (z * y) y) := by
      dsimp only [a₂, b₂] at hc₂
      rw [hBzyy]
      linarith
    nlinarith [hz_pos]
  have hzz : z * z = (6 * cubicForm B z) • z :=
    hB.ext_left fun y ↦ by rw [(hvar y).1, B.smul_left, mul_comm]
  let k : ℝ := 6 * cubicForm B z
  have hk_pos : 0 < k := by positivity
  have hk_ne : k ≠ 0 := ne_of_gt hk_pos
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0] at hz_norm; simp at hz_norm
  refine ⟨k⁻¹ • z, smul_ne_zero (inv_ne_zero hk_ne) hz_ne, ?_, fun y hy ↦ ?_⟩
  · rw [smul_mul_smul_comm, hzz, smul_smul]
    change (k⁻¹ * k⁻¹ * k) • z = k⁻¹ • z
    congr 1; field_simp
  · have hzy : B z y = 0 := by
      rw [B.smul_left] at hy
      exact (mul_eq_zero.mp hy).resolve_left (inv_ne_zero hk_ne)
    have hbound := (hvar y).2 hzy
    rw [smul_mul_assoc, B.smul_left]
    have hle : k⁻¹ * B (z * y) y ≤ k⁻¹ * (3 * cubicForm B z * B y y) :=
      mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hk_pos.le)
    have hrhs : k⁻¹ * (3 * cubicForm B z * B y y) = (1 / 2 : ℝ) * B y y := by
      dsimp only [k]
      field_simp [ne_of_gt hz_pos]
      ring
    linarith

/-- Any finite-dimensional commutative Euclidean metrized algebra with nonzero multiplication
contains a nonzero idempotent `c` satisfying `B (c * y) y ≤ (1 / 2) * B y y` whenever `B c y = 0`.
-/
theorem exists_maximal_idempotent_of_mul_ne_zero [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    (hmul : ∃ x y : A, x * y ≠ 0) :
    ∃ c : A, c ≠ 0 ∧ c * c = c ∧ ∀ y : A, B c y = 0 → B (c * y) y ≤ (1 / 2 : ℝ) * B y y :=
  exists_maximal_idempotent_of_cubicForm_ne_zero hB hI
    (exists_cubicForm_ne_zero_of_mul_ne_zero hB hI hmul)

end MaximalIdempotent

/-! ### 3. Linearized radial Hsiang identity and idempotent uniqueness -/

section LinearizedRadial

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
  [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]

/-- Linear coefficient extraction for a degree-5 real polynomial vanishing identically on `ℝ`. -/
private lemma linear_coeff_eq_zero_of_poly5_eq_zero {c₁ c₂ c₃ c₄ c₅ : ℝ}
    (h : ∀ t : ℝ, c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 = 0) :
    c₁ = 0 :=
  (linear_zero_and_quad_nonneg_of_poly6_nonneg (c₂ := c₂) (c₃ := c₃) (c₄ := c₄) (c₅ := c₅)
    (c₆ := 0) fun t ↦ by linarith [h t]).1

/-- Coefficient extraction for a degree-4 vector polynomial vanishing identically on `ℝ`. -/
private lemma coeffs_eq_zero_of_poly4_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {v₁ v₂ v₃ v₄ : V}
    (h : ∀ t : ℝ, t • v₁ + (t ^ 2) • v₂ + (t ^ 3) • v₃ + (t ^ 4) • v₄ = 0) :
    v₁ = 0 ∧ v₂ = 0 ∧ v₃ = 0 ∧ v₄ = 0 := by
  have h1 : (1 : ℝ) • v₁ + (1 : ℝ) • v₂ + (1 : ℝ) • v₃ + (1 : ℝ) • v₄ = 0 := by simpa using h 1
  have hm1 : (-1 : ℝ) • v₁ + (1 : ℝ) • v₂ + (-1 : ℝ) • v₃ + (1 : ℝ) • v₄ = 0 := by
    have := h (-1); norm_num at this ⊢; simpa [neg_one_smul] using this
  have h2 : (2 : ℝ) • v₁ + (4 : ℝ) • v₂ + (8 : ℝ) • v₃ + (16 : ℝ) • v₄ = 0 := by
    have := h 2; norm_num at this; exact this
  have hm2 : (-2 : ℝ) • v₁ + (4 : ℝ) • v₂ + (-8 : ℝ) • v₃ + (16 : ℝ) • v₄ = 0 := by
    have := h (-2); norm_num at this; simpa [neg_smul] using this
  have hv₁ : v₁ = 0 := by
    have : (12 : ℝ) • v₁ = 0 := by linear_combination (norm := module) 8 • h1 - 8 • hm1 - h2 + hm2
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have hv₃ : v₃ = 0 := by
    have : (12 : ℝ) • v₃ = 0 := by linear_combination (norm := module) 2 • hm1 - 2 • h1 + h2 - hm2
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have hv₂ : v₂ = 0 := by
    have : (24 : ℝ) • v₂ = 0 := by linear_combination (norm := module) 16 • h1 + 16 • hm1 - h2 - hm2
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have hv₄ : v₄ = 0 := by
    have : (24 : ℝ) • v₄ = 0 := by linear_combination (norm := module) h2 + hm2 - 4 • h1 - 4 • hm1
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  exact ⟨hv₁, hv₂, hv₃, hv₄⟩

/-- Directional derivative equivalence between the scalar radial Hsiang identity
$B(x^2, x^3) - B(x^2, x^2) B(\ell, x) = \theta B(x, x) B(x, x^2)$ and the linearized vector
identity
$4 (x^3 \cdot x) + x^2 \cdot x^2 - 4 B(\ell, x) x^3 - B(x^2, x^2) \ell
  = 3 \theta B(x, x) x^2 + 2 \theta B(x^2, x) x$. -/
theorem radialHsiang_iff_linearized {B : LinearMap.BilinForm ℝ A} {θ : ℝ} {ℓ : A}
    (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B) :
    (∀ x : A, B (x * x) ((x * x) * x) - B (x * x) (x * x) * B ℓ x =
        θ * B x x * B x (x * x)) ↔
      ∀ x : A, (4 : ℝ) • (((x * x) * x) * x) + (x * x) * (x * x) -
        (4 * B ℓ x) • ((x * x) * x) - B (x * x) (x * x) • ℓ =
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
          B ((x + t • y) * (x + t • y)) ((x + t • y) * (x + t • y)) * B ℓ (x + t • y) -
          θ * B (x + t • y) (x + t • y) * B (x + t • y) ((x + t • y) * (x + t • y)) = 0 :=
      fun t ↦ sub_eq_zero.mpr (hQ (x + t • y))
    let q0 : ℝ := B x2 x2
    let q1 : ℝ := 2 * B x2 xy + 2 * B xy x2
    let q2 : ℝ := B x2 y2 + 4 * B xy xy + B y2 x2
    let q3 : ℝ := 2 * B xy y2 + 2 * B y2 xy
    let q4 : ℝ := B y2 y2
    let c₁ : ℝ := B x2 d1 + 2 * B xy (x2 * x) - (q0 * B ℓ y + q1 * B ℓ x) -
      θ * ((B x y + B y x) * B x x2 + B x x * (2 * B x xy + B y x2))
    let c₂ : ℝ := B x2 d2 + 2 * B xy d1 + B y2 (x2 * x) - (q1 * B ℓ y + q2 * B ℓ x) -
      θ * (B y y * B x x2 + (B x y + B y x) * (2 * B x xy + B y x2) +
        B x x * (B x y2 + 2 * B y xy))
    let c₃ : ℝ := B x2 d3 + 2 * B xy d2 + B y2 d1 - (q2 * B ℓ y + q3 * B ℓ x) -
      θ * (B y y * (2 * B x xy + B y x2) + (B x y + B y x) * (B x y2 + 2 * B y xy) +
        B x x * B y y2)
    let c₄ : ℝ := 2 * B xy d3 + B y2 d2 - (q3 * B ℓ y + q4 * B ℓ x) -
      θ * (B y y * (B x y2 + 2 * B y xy) + (B x y + B y x) * B y y2)
    let c₅ : ℝ := B y2 d3 - q4 * B ℓ y - θ * (B y y * B y y2)
    have hpoly : ∀ t : ℝ, c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 + c₅ * t ^ 5 = 0 := by
      intro t
      have ht := hF0 t
      have h0 := hF0 0
      simp only [zero_smul, add_zero] at h0
      rw [hcub t, hsq t] at ht
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at ht
      dsimp only [c₁, c₂, c₃, c₄, c₅, q0, q1, q2, q3, q4, x2] at ht h0 ⊢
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
    have hq1 : q1 = 4 * B (x2 * x) y := by
      have h1 : B x2 xy = B (x2 * x) y := (hAssoc x2 x y).symm
      have h2 : B xy x2 = B (x2 * x) y := by rw [hS.eq xy x2, h1]
      dsimp only [q1]; rw [h1, h2]; ring
    have ht3 : B x xy = B (x * x) y := (hAssoc x x y).symm
    have ht4 : B y x2 = B (x * x) y := hS.eq y (x * x)
    have ht5 : B x x2 = B (x * x) x := hS.eq x (x * x)
    have ht6 : B y x = B x y := hS.eq y x
    dsimp only [c₁] at hc₁_zero
    rw [ht1, ht2, hq1, ht3, ht4, ht5, ht6] at hc₁_zero
    simp only [q0, x2, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul] at hc₁_zero ⊢
    linarith
  · intro hOp x
    have hx := congrArg (fun v ↦ B v x) (hOp x)
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul] at hx
    have h1 : B ((((x * x) * x) * x) : A) x = B (x * x) ((x * x) * x) := by
      rw [hAssoc ((x * x) * x) x x, hS.eq ((x * x) * x) (x * x)]
    have h2 : B (((x * x) * (x * x)) : A) x = B (x * x) ((x * x) * x) := by
      rw [hAssoc (x * x) (x * x) x]
    have h3 : B ((x * x) * x) x = B (x * x) (x * x) := hAssoc (x * x) x x
    have h4 : B (x * x) x = B x (x * x) := hS.eq (x * x) x
    rw [h1, h2, h3, h4] at hx
    linarith

/-- In a radial Hsiang algebra `IsRadialHsiang B θ`, if `ℓ : A` represents the trace functional
`x ↦ tr L(x)`, then every nonzero idempotent `c` satisfies `θ * B c c = 1 - B ℓ c` and
`B c c • ℓ = B ℓ c • c`. -/
theorem IsRadialHsiang.trace_repr_eq_smul_idempotent
    {B : LinearMap.BilinForm ℝ A} {θ : ℝ} {ℓ : A}
    (h : IsRadialHsiang B θ)
    (hℓ : ∀ x : A, B ℓ x = LinearMap.trace ℝ A (LinearMap.mulLeft ℝ x))
    {c : A} (hc : c ≠ 0) (hcc : c * c = c) :
    θ * B c c = 1 - B ℓ c ∧ B c c • ℓ = B ℓ c • c := by
  obtain ⟨hB, hI, hR⟩ := (isRadialHsiang_def B θ).mp h
  have hQ : ∀ x : A, B (x * x) ((x * x) * x) - B (x * x) (x * x) * B ℓ x =
      θ * B x x * B x (x * x) := fun x ↦ by rw [hℓ x]; exact hR x
  have hpos : 0 < B c c := hB.pos hc
  have hθa : θ * B c c = 1 - B ℓ c := by
    have hqc := hQ c
    rw [hcc, hcc] at hqc
    have hmul : (θ * B c c) * B c c = (1 - B ℓ c) * B c c := by linarith
    exact mul_right_cancel₀ (ne_of_gt hpos) hmul
  have hOp := (radialHsiang_iff_linearized hB hI).mp hQ c
  rw [hcc, hcc, hcc] at hOp
  refine ⟨hθa, ?_⟩
  have hmul5 : (3 * θ * B c c) • c + (2 * θ * B c c) • c = (5 * (1 - B ℓ c)) • c := by
    rw [← add_smul]
    congr 1
    linarith [hθa]
  rw [hmul5] at hOp
  linear_combination (norm := module) -hOp

/-- In a finite-dimensional non-exact radial Hsiang algebra, any two nonzero idempotents are
equal. -/
theorem IsRadialHsiang.idempotent_unique_of_not_isExact [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsRadialHsiang B θ) (hNotEx : ¬ IsExact A)
    {c₁ c₂ : A} (hc₁ : c₁ ≠ 0) (hcc₁ : c₁ * c₁ = c₁) (hc₂ : c₂ ≠ 0) (hcc₂ : c₂ * c₂ = c₂) :
    c₁ = c₂ := by
  obtain ⟨hB, _, _⟩ := (isRadialHsiang_def B θ).mp h
  let trLin : A →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ LinearMap.trace ℝ A (LinearMap.mulLeft ℝ x)
      map_add' := fun x y ↦ by
        rw [show LinearMap.mulLeft ℝ (x + y) = LinearMap.mulLeft ℝ x + LinearMap.mulLeft ℝ y from
          by ext z; simp [add_mul], map_add]
      map_smul' := fun r x ↦ by
        rw [show LinearMap.mulLeft ℝ (r • x) = r • LinearMap.mulLeft ℝ x from
          by ext z; exact smul_mul_assoc r x z, map_smul, RingHom.id_apply] }
  obtain ⟨ℓ, hℓ, _⟩ := hB.existsUnique_repr trLin
  have hℓ_ne : ℓ ≠ 0 := by
    intro h0; apply hNotEx; rw [isExact_def]; intro x
    have := hℓ x; rw [h0, map_zero, LinearMap.zero_apply] at this; exact this.symm
  have h1 := (h.trace_repr_eq_smul_idempotent hℓ hc₁ hcc₁).2
  have h2 := (h.trace_repr_eq_smul_idempotent hℓ hc₂ hcc₂).2
  have ha₁ : B c₁ c₁ ≠ 0 := ne_of_gt (hB.pos hc₁)
  have ha₂ : B c₂ c₂ ≠ 0 := ne_of_gt (hB.pos hc₂)
  have hlam₁ : B ℓ c₁ ≠ 0 := by
    intro h0; rw [h0, zero_smul] at h1
    exact hℓ_ne ((smul_eq_zero.mp h1).resolve_left ha₁)
  have hlam₂ : B ℓ c₂ ≠ 0 := by
    intro h0; rw [h0, zero_smul] at h2
    exact hℓ_ne ((smul_eq_zero.mp h2).resolve_left ha₂)
  let r : ℝ := (B c₂ c₂ * B ℓ c₁) / (B ℓ c₂ * B c₁ c₁)
  have hr_ne : r ≠ 0 := by
    dsimp only [r]
    exact div_ne_zero (mul_ne_zero ha₂ hlam₁) (mul_ne_zero hlam₂ ha₁)
  have hc₂_eq : c₂ = r • c₁ := by
    have hmul : (B ℓ c₂ * B c₁ c₁) • c₂ = (B c₂ c₂ * B ℓ c₁) • c₁ := by
      calc (B ℓ c₂ * B c₁ c₁) • c₂
          = B c₁ c₁ • (B ℓ c₂ • c₂) := by rw [mul_comm, mul_smul]
        _ = B c₁ c₁ • (B c₂ c₂ • ℓ) := by rw [h2]
        _ = B c₂ c₂ • (B c₁ c₁ • ℓ) := by rw [smul_comm]
        _ = B c₂ c₂ • (B ℓ c₁ • c₁) := by rw [h1]
        _ = (B c₂ c₂ * B ℓ c₁) • c₁ := by rw [mul_smul]
    have hinv : (B ℓ c₂ * B c₁ c₁)⁻¹ • ((B ℓ c₂ * B c₁ c₁) • c₂) =
        (B ℓ c₂ * B c₁ c₁)⁻¹ • ((B c₂ c₂ * B ℓ c₁) • c₁) := congrArg _ hmul
    rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hlam₂ ha₁), one_smul, smul_smul] at hinv
    rw [hinv]
    congr 1
    dsimp only [r]
    ring
  have hr_sq : r * r = r := by
    have hsq : (r * r) • c₁ = r • c₁ := by
      calc (r * r) • c₁ = (r • c₁) * (r • c₁) := by rw [smul_mul_smul_comm, hcc₁]
        _ = c₂ * c₂ := by rw [← hc₂_eq]
        _ = c₂ := hcc₂
        _ = r • c₁ := hc₂_eq
    have hdiff : (r * r - r) • c₁ = 0 := by rw [sub_smul, hsq, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hc₁)
  have hr1 : r = 1 := mul_left_cancel₀ hr_ne (by linarith)
  rw [hc₂_eq, hr1, one_smul]

end LinearizedRadial

/-! ### 4. Equivalence of rank-one square, pure-cube cubic form, and non-exactness -/

section DegenerateEquivalence

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
  [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]

omit [SMulCommClass ℝ A A] [IsScalarTower ℝ A A] in
/-- If the algebra square submodule $A^2$ is one-dimensional in a finite-dimensional commutative
Euclidean metrized algebra, then `cubicForm B` is the cube of a nonzero linear functional. -/
theorem exists_cubicForm_eq_cube_of_finrank_algSquareSubmodule_eq_one [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    (hdim : Module.finrank ℝ (algSquareSubmodule A) = 1) :
    ∃ ω : A →ₗ[ℝ] ℝ, ω ≠ 0 ∧ ∀ x : A, cubicForm B x = (ω x) ^ 3 := by
  have hne_bot : algSquareSubmodule A ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hdim; norm_num at hdim
  obtain ⟨e₀, he₀_mem, he₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hBe₀_pos : 0 < B e₀ e₀ := hB.pos he₀_ne
  let e : A := (Real.sqrt (B e₀ e₀))⁻¹ • e₀
  have he_mem : e ∈ algSquareSubmodule A := Submodule.smul_mem _ _ he₀_mem
  have he_ne : e ≠ 0 := smul_ne_zero (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hBe₀_pos))) he₀_ne
  have hBee : B e e = 1 := by
    simp only [e, B.smul_left, B.smul_right]
    have hsq : Real.sqrt (B e₀ e₀) * Real.sqrt (B e₀ e₀) = B e₀ e₀ :=
      Real.mul_self_sqrt hBe₀_pos.le
    have hsne : Real.sqrt (B e₀ e₀) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hBe₀_pos)
    field_simp [hsne]
    rw [sq, hsq]
  have hspan_eq : algSquareSubmodule A = Submodule.span ℝ {e} := by
    have hle : Submodule.span ℝ {e} ≤ algSquareSubmodule A :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he_mem)
    have hfr : Module.finrank ℝ (Submodule.span ℝ {e}) =
        Module.finrank ℝ (algSquareSubmodule A) := by
      rw [finrank_span_singleton he_ne, hdim]
    exact (Submodule.eq_of_le_of_finrank_eq hle hfr).symm
  have hmul_eq : ∀ x y : A, x * y = B (x * y) e • e := by
    intro x y
    have hmem : x * y ∈ Submodule.span ℝ {e} := hspan_eq ▸ mul_mem_algSquareSubmodule x y
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    have hr_eq : B (x * y) e = r := by rw [← hr, B.smul_left, hBee, mul_one]
    rw [hr_eq, hr]
  have hinv_eq : ∀ x y z : A, B (x * y) e * B e z = B (y * z) e * B e x := by
    intro x y z
    have h := ((isInvariantMetric_def B).mp hI).2 x y z
    conv_lhs at h => rw [hmul_eq x y, B.smul_left]
    conv_rhs at h => rw [hmul_eq y z, B.smul_right, hB.symm x e]
    linarith
  have hstep1 : ∀ x y : A, B (x * y) e = B (y * e) e * B e x := fun x y ↦ by
    have h := hinv_eq x y e
    rw [hBee, mul_one] at h
    exact h
  let α : ℝ := B (e * e) e
  have hstep2 : ∀ y : A, B (y * e) e = α * B e y := fun y ↦ by
    have h := hstep1 y e
    rw [mul_comm y e] at h ⊢
    exact h
  have hcoeff : ∀ x y : A, B (x * y) e = α * B e x * B e y := fun x y ↦ by
    rw [hstep1 x y, hstep2 y]; ring
  have hα_ne : α ≠ 0 := by
    intro hα0
    have hmul0 : ∀ x y : A, x * y = 0 := fun x y ↦ by
      rw [hmul_eq x y, hcoeff x y, hα0, zero_mul, zero_mul, zero_smul]
    have hbot : algSquareSubmodule A = ⊥ := by
      rw [algSquareSubmodule_def, Submodule.span_eq_bot]
      rintro _ ⟨⟨x, y⟩, rfl⟩
      exact hmul0 x y
    exact hne_bot hbot
  let r : ℝ := α / 6
  have hr_ne : r ≠ 0 := div_ne_zero hα_ne (by norm_num)
  let c : ℝ := if 0 ≤ r then r ^ ((1 : ℝ) / 3) else -((-r) ^ ((1 : ℝ) / 3))
  have hc_cube : c ^ 3 = r := by
    dsimp only [c]
    split_ifs with hpos
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
      norm_num
    · have hneg : 0 ≤ -r := by linarith
      have h1 : (-((-r) ^ ((1 : ℝ) / 3))) ^ 3 = -(((-r) ^ ((1 : ℝ) / 3)) ^ 3) := by ring
      rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul hneg]
      norm_num
  have hc_ne : c ≠ 0 := by
    intro h0; rw [h0] at hc_cube; norm_num at hc_cube; exact hr_ne hc_cube.symm
  refine ⟨c • B e, ?_, fun x ↦ ?_⟩
  · intro h0
    have heval := DFunLike.congr_fun h0 e
    simp only [LinearMap.smul_apply, smul_eq_mul, hBee, mul_one, LinearMap.zero_apply] at heval
    exact hc_ne heval
  · simp only [cubicForm_apply, LinearMap.smul_apply, smul_eq_mul]
    conv_lhs => rw [hmul_eq x x, B.smul_left, hcoeff x x]
    rw [mul_pow, hc_cube]
    dsimp only [r]
    ring

omit [IsScalarTower ℝ A A] in
/-- If the cubic form of a finite-dimensional commutative Euclidean metrized algebra is the cube of
a nonzero linear functional `ω`, then the algebra is non-exact and its square submodule $A^2$ is
one-dimensional. -/
theorem not_isExact_and_finrank_algSquareSubmodule_eq_one_of_cubicForm_eq_cube
    [FiniteDimensional ℝ A] {B : LinearMap.BilinForm ℝ A}
    (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    {ω : A →ₗ[ℝ] ℝ} (hω : ω ≠ 0) (hcube : ∀ x : A, cubicForm B x = (ω x) ^ 3) :
    ¬ IsExact A ∧ Module.finrank ℝ (algSquareSubmodule A) = 1 := by
  obtain ⟨w, hw, _⟩ := hB.existsUnique_repr ω
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hω
    ext x
    rw [← hw x, h0, map_zero, LinearMap.zero_apply]
  have hmul_eq : ∀ x y : A, x * y = (6 * ω x * ω y) • w := by
    intro x y
    apply hB.ext_left
    intro z
    have hpol := cubicForm_polarize hI x y z
    simp only [hcube, map_add] at hpol
    have hring : (ω x + ω y + ω z) ^ 3 - (ω x + ω y) ^ 3 - (ω x + ω z) ^ 3 - (ω y + ω z) ^ 3 +
        (ω x) ^ 3 + (ω y) ^ 3 + (ω z) ^ 3 = 6 * ω x * ω y * ω z := by ring
    rw [hring] at hpol
    rw [B.smul_left, hw z, ← hpol]
  have hLw : LinearMap.mulLeft ℝ w = ((6 * ω w) • ω).smulRight w := by
    ext y
    simp only [LinearMap.mulLeft_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      smul_eq_mul, hmul_eq w y]
  have htr : LinearMap.trace ℝ A (LinearMap.mulLeft ℝ w) = 6 * (B w w) ^ 2 := by
    rw [hLw, LinearMap.trace_smulRight]
    simp only [LinearMap.smul_apply, smul_eq_mul, ← hw w]
    ring
  have hNotEx : ¬ IsExact A := by
    intro hEx
    have h0 := (isExact_def (A := A)).mp hEx w
    rw [htr] at h0
    have hpos : 0 < 6 * (B w w) ^ 2 := by have := hB.pos hw_ne; positivity
    linarith
  have hspan_eq : algSquareSubmodule A = Submodule.span ℝ {w} := by
    refine le_antisymm ?_ ?_
    · rw [algSquareSubmodule_def, Submodule.span_le]
      rintro _ ⟨⟨x, y⟩, rfl⟩
      rw [SetLike.mem_coe]
      change x * y ∈ Submodule.span ℝ {w}
      rw [hmul_eq x y]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton w))
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      have hww : w * w = (6 * (B w w) ^ 2) • w := by
        rw [hmul_eq w w, ← hw w]; congr 1; ring
      have hc_pos : 0 < 6 * (B w w) ^ 2 := by have := hB.pos hw_ne; positivity
      have hw_eq : w = (6 * (B w w) ^ 2)⁻¹ • (w * w) := by
        rw [hww, smul_smul, inv_mul_cancel₀ (ne_of_gt hc_pos), one_smul]
      rw [hw_eq]
      exact Submodule.smul_mem _ _ (mul_mem_algSquareSubmodule w w)
  exact ⟨hNotEx, by rw [hspan_eq, finrank_span_singleton hw_ne]⟩

end DegenerateEquivalence

/-- Auxiliary carrier equipping a multiplicatively closed submodule `S` of `A` with its inherited
`NonUnitalNonAssocCommRing` structure, used to apply idempotent existence on `c^\perp`. -/
@[ext]
private structure ClosedSubalg {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
    (S : Submodule ℝ A) (hS : ∀ u ∈ S, ∀ v ∈ S, u * v ∈ S) where
  val : A
  mem : val ∈ S

private instance instNonUnitalNonAssocCommRingClosedSubalg {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module ℝ A]
    (S : Submodule ℝ A) (hS : ∀ u ∈ S, ∀ v ∈ S, u * v ∈ S) :
    NonUnitalNonAssocCommRing (ClosedSubalg S hS) where
  add x y := ⟨x.val + y.val, S.add_mem x.mem y.mem⟩
  add_assoc _ _ _ := ClosedSubalg.ext (_root_.add_assoc _ _ _)
  zero := ⟨0, S.zero_mem⟩
  zero_add _ := ClosedSubalg.ext (_root_.zero_add _)
  add_zero _ := ClosedSubalg.ext (_root_.add_zero _)
  nsmul n x := ⟨n • x.val, S.smul_of_tower_mem n x.mem⟩
  nsmul_zero _ := ClosedSubalg.ext (_root_.zero_nsmul _)
  nsmul_succ _ _ := ClosedSubalg.ext (_root_.succ_nsmul _ _)
  neg x := ⟨-x.val, S.neg_mem x.mem⟩
  sub x y := ⟨x.val - y.val, S.sub_mem x.mem y.mem⟩
  sub_eq_add_neg _ _ := ClosedSubalg.ext (_root_.sub_eq_add_neg _ _)
  zsmul n x := ⟨n • x.val, S.smul_of_tower_mem n x.mem⟩
  zsmul_zero' _ := ClosedSubalg.ext (_root_.zero_zsmul _)
  zsmul_succ' n x := ClosedSubalg.ext (by
    change ((n.succ : ℤ) • x.val) = (n : ℤ) • x.val + x.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := ClosedSubalg.ext (by
    change (Int.negSucc n • x.val) = -(((n + 1 : ℕ) : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel _ := ClosedSubalg.ext (_root_.neg_add_cancel _)
  add_comm _ _ := ClosedSubalg.ext (_root_.add_comm _ _)
  mul x y := ⟨x.val * y.val, hS x.val x.mem y.val y.mem⟩
  left_distrib _ _ _ := ClosedSubalg.ext (_root_.mul_add _ _ _)
  right_distrib _ _ _ := ClosedSubalg.ext (_root_.add_mul _ _ _)
  zero_mul _ := ClosedSubalg.ext (MulZeroClass.zero_mul _)
  mul_zero _ := ClosedSubalg.ext (MulZeroClass.mul_zero _)
  mul_comm _ _ := ClosedSubalg.ext (_root_.mul_comm _ _)

private instance instModuleClosedSubalg {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module ℝ A]
    (S : Submodule ℝ A) (hS : ∀ u ∈ S, ∀ v ∈ S, u * v ∈ S) :
    Module ℝ (ClosedSubalg S hS) where
  smul r x := ⟨r • x.val, S.smul_mem r x.mem⟩
  one_smul _ := ClosedSubalg.ext (_root_.one_smul _ _)
  mul_smul _ _ _ := ClosedSubalg.ext (smul_smul _ _ _).symm
  smul_zero _ := ClosedSubalg.ext (_root_.smul_zero _)
  smul_add _ _ _ := ClosedSubalg.ext (_root_.smul_add _ _ _)
  add_smul _ _ _ := ClosedSubalg.ext (_root_.add_smul _ _ _)
  zero_smul _ := ClosedSubalg.ext (_root_.zero_smul _ _)

private instance instSMulCommClassClosedSubalg {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module ℝ A] [SMulCommClass ℝ A A]
    (S : Submodule ℝ A) (hS : ∀ u ∈ S, ∀ v ∈ S, u * v ∈ S) :
    SMulCommClass ℝ (ClosedSubalg S hS) (ClosedSubalg S hS) where
  smul_comm r x y := ClosedSubalg.ext (mul_smul_comm r x.val y.val).symm

private instance instIsScalarTowerClosedSubalg {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module ℝ A] [IsScalarTower ℝ A A]
    (S : Submodule ℝ A) (hS : ∀ u ∈ S, ∀ v ∈ S, u * v ∈ S) :
    IsScalarTower ℝ (ClosedSubalg S hS) (ClosedSubalg S hS) where
  smul_assoc r x y := ClosedSubalg.ext (smul_mul_assoc r x.val y.val)

section DegenerateEquivalence

variable {A : Type*} [NonUnitalNonAssocCommRing A] [Module ℝ A]
  [SMulCommClass ℝ A A] [IsScalarTower ℝ A A]

/-- Any multiplicatively closed submodule `S` of a finite-dimensional commutative Euclidean
metrized algebra with nonzero multiplication on `S` contains a nonzero idempotent. -/
private lemma exists_ne_zero_idempotent_in_closedSubmodule [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    (S : Submodule ℝ A) (hS : ∀ u ∈ S, ∀ v ∈ S, u * v ∈ S)
    (hmul : ∃ u ∈ S, ∃ v ∈ S, u * v ≠ 0) :
    ∃ d ∈ S, d ≠ 0 ∧ d * d = d := by
  let e : ClosedSubalg S hS ≃ₗ[ℝ] ↥S :=
    { toFun := fun x ↦ ⟨x.val, x.mem⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : FiniteDimensional ℝ (ClosedSubalg S hS) := e.symm.finiteDimensional
  let BS : LinearMap.BilinForm ℝ (ClosedSubalg S hS) :=
    LinearMap.mk₂ ℝ (fun x y ↦ B x.val y.val)
      (fun _ _ _ ↦ B.add_left _ _ _) (fun _ _ _ ↦ B.smul_left _ _ _)
      (fun _ _ _ ↦ B.add_right _ _ _) (fun _ _ _ ↦ B.smul_right _ _ _)
  have hBS : IsEuclideanMetric BS :=
    ⟨⟨fun x y ↦ hB.symm x.val y.val⟩,
      fun x hx ↦ hB.pos fun h0 ↦ hx (ClosedSubalg.ext h0)⟩
  have hIS : IsInvariantMetric BS :=
    ⟨hBS.1, fun x y z ↦ ((isInvariantMetric_def B).mp hI).2 x.val y.val z.val⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hmul
  have hmulS : ∃ x y : ClosedSubalg S hS, x * y ≠ 0 :=
    ⟨⟨u, hu⟩, ⟨v, hv⟩, fun h0 ↦ huv (congrArg ClosedSubalg.val h0)⟩
  obtain ⟨d, hd_ne, hdd⟩ := exists_ne_zero_idempotent_of_mul_ne_zero hBS hIS hmulS
  exact ⟨d.val, d.mem, fun h0 ↦ hd_ne (ClosedSubalg.ext h0), congrArg ClosedSubalg.val hdd⟩

/-- Spectral and quadratic-square equations for an orthogonal eigenvector `v` of `L_c` in a radial
Hsiang algebra with trace representative `ℓ`. -/
private lemma radial_eigenvector_equations
    {B : LinearMap.BilinForm ℝ A} {θ : ℝ} {ℓ c v : A} {μ : ℝ}
    (hB : IsEuclideanMetric B) (hI : IsInvariantMetric B)
    (hOp : ∀ x : A, (4 : ℝ) • (((x * x) * x) * x) + (x * x) * (x * x) -
        (4 * B ℓ x) • ((x * x) * x) - B (x * x) (x * x) • ℓ =
        (3 * θ * B x x) • (x * x) + (2 * θ * B (x * x) x) • x)
    (hc : c ≠ 0) (hcc : c * c = c)
    (hθa : θ * B c c = 1 - B ℓ c) (hℓc : B c c • ℓ = B ℓ c • c)
    (hv_ne : v ≠ 0) (hv_orth : B c v = 0) (hv_eig : c * v = μ • v) :
    let a := B c c
    let k := 1 - B ℓ c
    let w := v * v - (μ * B v v / a) • c
    (4 * μ ^ 3 + k * (4 * μ ^ 2 - μ - 1) = 0) ∧
    (B c w = 0) ∧
    ((4 : ℝ) • (c * (c * w)) + (8 * μ + 4 * k - 2) • (c * w) +
      (12 * μ ^ 2 + 8 * k * μ - 4 * μ - 3 * k) • w = 0) ∧
    (w = 0 → k * (3 * μ - 1) * (μ + 1) = 0) := by
  intro a k w
  have ha_pos : 0 < a := hB.pos hc
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have hb_pos : 0 < B v v := hB.pos hv_ne
  have hvc : B v c = 0 := by rw [hB.symm v c, hv_orth]
  have hℓ_eq : ℓ = (B ℓ c / a) • c := by
    have h1 := congrArg (a⁻¹ • ·) hℓc
    rw [smul_smul, inv_mul_cancel₀ ha_ne, one_smul, smul_smul] at h1
    calc ℓ = (a⁻¹ * B ℓ c) • c := h1
      _ = (B ℓ c / a) • c := by congr 1; ring
  have hℓv : B ℓ v = 0 := by rw [hℓ_eq, B.smul_left, hv_orth, mul_zero]
  have hθ_eq : θ = k / a := by
    have : θ * a = k := hθa
    field_simp [ha_ne]; linarith
  let u : A := v * v
  have hBcu : B c u = μ * B v v := by
    calc B c (v * v) = B (c * v) v := (((isInvariantMetric_def B).mp hI).2 c v v).symm
      _ = B (μ • v) v := by rw [hv_eig]
      _ = μ * B v v := B.smul_left μ v v
  have hBuc : B u c = μ * B v v := by rw [hB.symm u c, hBcu]
  have hcw_orth : B c w = 0 := by
    simp only [w, u, B.sub_right, B.smul_right, hBcu]
    change μ * B v v - μ * B v v / a * a = 0
    field_simp [ha_ne]; ring
  let b : ℝ := B v v
  let lam : ℝ := B ℓ c
  have hlam : lam = 1 - k := by dsimp only [lam, k]; ring
  have hpoly : ∀ t : ℝ,
      t • ((8 * μ ^ 3 + 8 * k * μ ^ 2 - 2 * k * μ - 2 * k) • v) +
      (t ^ 2) • ((4 : ℝ) • (c * (c * u)) + (8 * μ + 4 * k - 2) • (c * u) +
        (12 * μ ^ 2 + 8 * k * μ - 4 * μ - 3 * k) • u +
        ((-4 * (1 - k) * μ ^ 2 + (-2 - 4 * k) * μ - 3 * k) * b / a) • c) +
      (t ^ 3) • ((4 : ℝ) • (c * (u * v) + (c * u) * v) + (12 * μ - 4 * lam) • (u * v) -
        (12 * k * μ * b / a) • v - ((4 * μ * lam + 2 * k) * B u v / a) • c) +
      (t ^ 4) • ((4 : ℝ) • ((u * v) * v) + u * u - (lam * B u u / a) • c -
        (3 * k * b / a) • u - (2 * k * B u v / a) • v) = 0 := by
    intro t
    have ht := sub_eq_zero.mpr (hOp (c + t • v))
    have hsq : (c + t • v) * (c + t • v) = c + (2 * t * μ) • v + (t ^ 2) • u := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hcc, mul_comm v c, hv_eig, u]
      module
    have hcub : ((c + t • v) * (c + t • v)) * (c + t • v) =
        c + t • ((μ + 2 * μ ^ 2) • v) + (t ^ 2) • (c * u + (2 * μ) • u) + (t ^ 3) • (u * v) := by
      rw [hsq]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hcc, mul_comm v c, hv_eig,
        mul_comm u c, smul_add, smul_smul, u]
      module
    have hBlx : B ℓ (c + t • v) = lam := by
      simp only [B.add_right, B.smul_right, hℓv, mul_zero, add_zero, lam]
    have hBxx : B (c + t • v) (c + t • v) = a + t ^ 2 * b := by
      simp only [B.add_left, B.add_right, B.smul_left, B.smul_right, hv_orth, hvc, a, b]
      ring
    have hBx2x2 : B ((c + t • v) * (c + t • v)) ((c + t • v) * (c + t • v)) =
        a + t ^ 2 * ((4 * μ ^ 2 + 2 * μ) * b) + t ^ 3 * (4 * μ * B u v) + t ^ 4 * B u u := by
      rw [hsq]
      simp only [B.add_left, B.add_right, B.smul_left, B.smul_right, hv_orth, hvc, hBcu, hBuc,
        hB.symm v u, a, b]
      ring
    have hBx2x : B ((c + t • v) * (c + t • v)) (c + t • v) =
        a + t ^ 2 * (3 * μ * b) + t ^ 3 * B u v := by
      rw [hsq]
      simp only [B.add_left, B.add_right, B.smul_left, B.smul_right, hv_orth, hvc, hBuc, a, b]
      ring
    have hcoeff_a1 : 3 * (k / a) * (a + t ^ 2 * b) = 3 * k + 3 * t ^ 2 * (k * b / a) := by
      field_simp [ha_ne]
    have hcoeff_a2 : 2 * (k / a) * (a + t ^ 2 * (3 * μ * b) + t ^ 3 * B u v) =
        2 * k + 6 * t ^ 2 * (k * μ * b / a) + 2 * t ^ 3 * (k * B u v / a) := by
      field_simp [ha_ne]; ring
    have hterm_l : (a + t ^ 2 * ((4 * μ ^ 2 + 2 * μ) * b) + t ^ 3 * (4 * μ * B u v) +
        t ^ 4 * B u u) • ((B ℓ c / a) • c) =
        (lam + t ^ 2 * ((4 * μ ^ 2 + 2 * μ) * lam * b / a) +
          t ^ 3 * (4 * μ * lam * B u v / a) + t ^ 4 * (lam * B u u / a)) • c := by
      rw [smul_smul]; congr 1
      dsimp only [lam]
      field_simp [ha_ne]
    have hvv_eq_u : v * v = u := rfl
    rw [hBlx, hBxx, hBx2x2, hBx2x, hcub, hsq, hℓ_eq, hθ_eq, hcoeff_a1, hcoeff_a2, hterm_l] at ht
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hcc, mul_comm v c, hv_eig,
      hvv_eq_u, mul_comm u c, mul_comm (c * u) c, mul_comm (u * v) c, mul_comm v u,
      smul_add, smul_smul] at ht
    rw [hlam] at ht ⊢
    linear_combination (norm := module) ht
  obtain ⟨hv1, hv2, _, _⟩ := coeffs_eq_zero_of_poly4_eq_zero hpoly
  have hP : 4 * μ ^ 3 + k * (4 * μ ^ 2 - μ - 1) = 0 := by
    have h0 := (smul_eq_zero.mp hv1).resolve_right hv_ne
    linarith
  have hu_eq : u = (μ * b / a) • c + w := by
    dsimp only [w, u, b]; module
  have hQ : (4 : ℝ) • (c * (c * w)) + (8 * μ + 4 * k - 2) • (c * w) +
      (12 * μ ^ 2 + 8 * k * μ - 4 * μ - 3 * k) • w = 0 := by
    rw [hu_eq] at hv2
    simp only [mul_add, mul_smul_comm, hcc] at hv2
    have hc_coeff : (4 * (μ * b / a) + (8 * μ + 4 * k - 2) * (μ * b / a) +
        (12 * μ ^ 2 + 8 * k * μ - 4 * μ - 3 * k) * (μ * b / a) +
        (-4 * (1 - k) * μ ^ 2 + (-2 - 4 * k) * μ - 3 * k) * b / a) = 0 := by
      have hfac : (4 * (μ * b / a) + (8 * μ + 4 * k - 2) * (μ * b / a) +
          (12 * μ ^ 2 + 8 * k * μ - 4 * μ - 3 * k) * (μ * b / a) +
          (-4 * (1 - k) * μ ^ 2 + (-2 - 4 * k) * μ - 3 * k) * b / a) =
          3 * (4 * μ ^ 3 + k * (4 * μ ^ 2 - μ - 1)) * (b / a) := by ring
      rw [hfac, hP]; ring
    have hv2' : (4 : ℝ) • (c * (c * w)) + (8 * μ + 4 * k - 2) • (c * w) +
        (12 * μ ^ 2 + 8 * k * μ - 4 * μ - 3 * k) • w +
        (4 * (μ * b / a) + (8 * μ + 4 * k - 2) * (μ * b / a) +
          (12 * μ ^ 2 + 8 * k * μ - 4 * μ - 3 * k) * (μ * b / a) +
          (-4 * (1 - k) * μ ^ 2 + (-2 - 4 * k) * μ - 3 * k) * b / a) • c = 0 := by
      linear_combination (norm := module) hv2
    rw [hc_coeff, zero_smul, add_zero] at hv2'
    exact hv2'
  refine ⟨hP, hcw_orth, hQ, fun hw0 ↦ ?_⟩
  have hvv : v * v = (μ * b / a) • c := by
    have : v * v - (μ * b / a) • c = 0 := hw0
    linear_combination (norm := module) this
  have hOpv := hOp v
  have hvvv : (v * v) * v = (μ ^ 2 * b / a) • v := by
    rw [hvv, smul_mul_assoc, hv_eig, smul_smul]; congr 1; ring
  have hvvvv : ((v * v) * v) * v = (μ ^ 3 * b ^ 2 / a ^ 2) • c := by
    rw [hvvv, smul_mul_assoc, hvv, smul_smul]; congr 1; ring
  have hvv_vv : (v * v) * (v * v) = (μ ^ 2 * b ^ 2 / a ^ 2) • c := by
    rw [hvv, smul_mul_smul_comm, hcc]; congr 1; ring
  have hBvv_vv : B (v * v) (v * v) = μ ^ 2 * b ^ 2 / a := by
    rw [hvv, B.smul_left, B.smul_right]; field_simp [ha_ne]; ring
  have hBvv_v : B (v * v) v = 0 := by rw [hvv, B.smul_left, hv_orth, mul_zero]
  rw [hvvvv, hvv_vv, hℓv, hBvv_vv, hBvv_v, hℓ_eq, hθ_eq, hvv] at hOpv
  have hdiff : ((4 * μ ^ 3 + k * μ ^ 2 - 3 * k * μ) * (b ^ 2 / a ^ 2)) • c = 0 := by
    have hcoeff : (4 * (μ ^ 3 * b ^ 2 / a ^ 2) + μ ^ 2 * b ^ 2 / a ^ 2 -
        (μ ^ 2 * b ^ 2 / a) * (B ℓ c / a) - 3 * (k / a) * b * (μ * b / a)) =
        (4 * μ ^ 3 + k * μ ^ 2 - 3 * k * μ) * (b ^ 2 / a ^ 2) := by
      have hlam' : B ℓ c = 1 - k := by dsimp only [k]; ring
      rw [hlam']; field_simp [ha_ne]; ring
    have h0 : (4 * (μ ^ 3 * b ^ 2 / a ^ 2) + μ ^ 2 * b ^ 2 / a ^ 2 -
        (μ ^ 2 * b ^ 2 / a) * (B ℓ c / a) - 3 * (k / a) * b * (μ * b / a)) • c = 0 := by
      simp only [mul_zero, zero_smul, sub_zero, add_zero, smul_smul] at hOpv
      linear_combination (norm := module) hOpv
    rwa [hcoeff] at h0
  have hscal : 4 * μ ^ 3 + k * μ ^ 2 - 3 * k * μ = 0 := by
    have h1 := (smul_eq_zero.mp hdiff).resolve_right hc
    have hpos_fac : 0 < b ^ 2 / a ^ 2 := div_pos (sq_pos_of_pos hb_pos) (sq_pos_of_pos ha_pos)
    exact (mul_eq_zero.mp h1).resolve_right (ne_of_gt hpos_fac)
  linarith [hP, hscal]

/-- Pure polynomial contradiction ruling out the regime `k = 1 - λ > 0, k ≠ 1`: if `μ < 0`
satisfies `P(μ) = 0`, `s` satisfies `P(s) = 0` and `Q_μ(s) = 0`, then `4 μ² - 2 μ - 3 = 0`,
`s = (3 - 8 μ) / 17`, `k = (-3 - 26 μ) / 17`, and no root `t` of `P` can satisfy `Q_s(t) = 0`
(nor can `s ∈ {1/3, -1}`). -/
private lemma no_consistent_eigenpair_of_pos_k {k μ s : ℝ}
    (hk_pos : 0 < k) (hk_ne : k ≠ 1) (hμ_neg : μ < 0)
    (hPμ : 4 * μ ^ 3 + k * (4 * μ ^ 2 - μ - 1) = 0)
    (hPs : 4 * s ^ 3 + k * (4 * s ^ 2 - s - 1) = 0)
    (hQμs : 4 * s ^ 2 + (8 * μ + 4 * k - 2) * s + (12 * μ ^ 2 + 8 * k * μ - 4 * μ - 3 * k) = 0) :
    (k * (3 * s - 1) * (s + 1) ≠ 0) ∧
      ∀ t : ℝ, 4 * t ^ 3 + k * (4 * t ^ 2 - t - 1) = 0 →
        4 * t ^ 2 + (8 * s + 4 * k - 2) * t +
          (12 * s ^ 2 + 8 * k * s - 4 * s - 3 * k) ≠ 0 := by
  let D : ℝ := 4 * μ ^ 2 - μ - 1
  have hkD : k * D = -4 * μ ^ 3 := by dsimp only [D]; linarith
  have hD_pos : 0 < D := by
    have hμ3_pos : 0 < -4 * μ ^ 3 := by nlinarith [sq_pos_of_neg hμ_neg]
    nlinarith
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hs_ne_μ : s ≠ μ := by
    intro hsm
    have hQmm0 : 4 * μ ^ 2 + (8 * μ + 4 * k - 2) * μ +
        (12 * μ ^ 2 + 8 * k * μ - 4 * μ - 3 * k) = 0 := by
      rwa [hsm] at hQμs
    have hQmm' : 6 * μ * (2 * μ + 1) * (4 * μ - 1) * (μ - 1) = 0 := by
      have h1 : D * (4 * μ ^ 2 + (8 * μ + 4 * k - 2) * μ +
          (12 * μ ^ 2 + 8 * k * μ - 4 * μ - 3 * k)) -
          (12 * μ - 3) * (k * D + 4 * μ ^ 3) =
          6 * μ * (2 * μ + 1) * (4 * μ - 1) * (μ - 1) := by
        dsimp only [D]; ring
      rw [hQmm0, hkD, mul_zero, show -4 * μ ^ 3 + 4 * μ ^ 3 = 0 by ring, mul_zero, sub_zero] at h1
      exact h1.symm
    have h2μ1 : 2 * μ + 1 = 0 := by
      rcases mul_eq_zero.mp hQmm' with h1 | h4
      · rcases mul_eq_zero.mp h1 with h2 | h3
        · rcases mul_eq_zero.mp h2 with h0 | hmid
          · linarith
          · exact hmid
        · linarith
      · linarith
    have hμ_half : μ = -1 / 2 := by linarith
    rw [hμ_half] at hPμ
    norm_num at hPμ
    exact hk_ne (by linarith)
  have hAs : D * s ^ 2 - μ * (μ + 1) * s - μ ^ 2 = 0 := by
    have hfact : 4 * (s - μ) * (D * s ^ 2 - μ * (μ + 1) * s - μ ^ 2) =
        D * (4 * s ^ 3 + k * (4 * s ^ 2 - s - 1)) -
          (4 * s ^ 2 - s - 1) * (4 * μ ^ 3 + k * D) := by
      dsimp only [D]; ring
    rw [hPs, hPμ, mul_zero, mul_zero, sub_zero] at hfact
    have hsm : 4 * (s - μ) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hs_ne_μ)
    exact (mul_eq_zero.mp hfact).resolve_left hsm
  have hDs : D * s = -2 * μ * (μ - 1) * (2 * μ + 1) := by
    have hlin : 2 * (2 * μ - 1) * (D * s + 2 * μ * (μ - 1) * (2 * μ + 1)) =
        D * (4 * s ^ 2 + (8 * μ + 4 * k - 2) * s + (12 * μ ^ 2 + 8 * k * μ - 4 * μ - 3 * k)) -
          4 * (D * s ^ 2 - μ * (μ + 1) * s - μ ^ 2) -
          (4 * s + 8 * μ - 3) * (4 * μ ^ 3 + k * D) := by
      dsimp only [D]; ring
    rw [hQμs, hAs, hPμ, mul_zero, mul_zero, mul_zero, sub_zero, sub_zero] at hlin
    have h2μ : 2 * (2 * μ - 1) ≠ 0 := by linarith
    have h0 := (mul_eq_zero.mp hlin).resolve_left h2μ
    linarith
  have hquad_μ : 4 * μ ^ 2 - 2 * μ - 3 = 0 := by
    have hsub : μ ^ 2 * D * (4 * μ ^ 2 - 2 * μ - 3) =
        D * (D * s ^ 2 - μ * (μ + 1) * s - μ ^ 2) -
          (D * s + 2 * μ * (μ - 1) * (2 * μ + 1)) * (D * s - 2 * μ * (μ - 1) * (2 * μ + 1) -
            μ * (μ + 1)) := by
      dsimp only [D]; ring
    have h0 : D * s + 2 * μ * (μ - 1) * (2 * μ + 1) = 0 := by linarith
    rw [h0, hAs, zero_mul, mul_zero, sub_zero] at hsub
    have hfac_ne : μ ^ 2 * D ≠ 0 := mul_ne_zero (pow_ne_zero 2 (ne_of_lt hμ_neg)) hD_ne
    exact (mul_eq_zero.mp hsub).resolve_left hfac_ne
  have hμ_lo : -2 / 3 < μ := by
    by_contra hle; push Not at hle
    have : 0 < 4 * μ ^ 2 - 2 * μ - 3 := by nlinarith
    linarith
  have hμ_hi : μ < -9 / 14 := by
    by_contra hge; push Not at hge
    have : 4 * μ ^ 2 - 2 * μ - 3 < 0 := by nlinarith
    linarith
  have hD_lin : D = μ + 2 := by dsimp only [D]; linarith
  have hk_lin : 17 * k = -3 - 26 * μ := by
    have h1 : (μ + 2) * (17 * k + 3 + 26 * μ) =
        17 * (k * (μ + 2) + 4 * μ ^ 3) + (-17 * μ - 2) * (4 * μ ^ 2 - 2 * μ - 3) := by ring
    rw [← hD_lin, hkD, show -4 * μ ^ 3 + 4 * μ ^ 3 = 0 by ring, hquad_μ, mul_zero, mul_zero,
      add_zero] at h1
    have h0 := (mul_eq_zero.mp h1).resolve_left hD_ne
    linarith
  have hs_lin : 17 * s = 3 - 8 * μ := by
    have h1 : (μ + 2) * (17 * s - 3 + 8 * μ) =
        17 * ((μ + 2) * s + 2 * μ * (μ - 1) * (2 * μ + 1)) +
          (-17 * μ + 2) * (4 * μ ^ 2 - 2 * μ - 3) := by ring
    have hDs0 : D * s + 2 * μ * (μ - 1) * (2 * μ + 1) = 0 := by linarith
    rw [← hD_lin, hDs0, hquad_μ, mul_zero, mul_zero, add_zero] at h1
    have h0 := (mul_eq_zero.mp h1).resolve_left hD_ne
    linarith
  have hP_fact : ∀ t : ℝ,
      17 * (4 * t ^ 3 + k * (4 * t ^ 2 - t - 1)) = 68 * (t - μ) ^ 2 * (t - s) := by
    intro t
    have h1 : 17 * (4 * t ^ 3 + k * (4 * t ^ 2 - t - 1)) - 68 * (t - μ) ^ 2 * (t - s) =
        (4 * t ^ 2 - t - 1) * (17 * k + 3 + 26 * μ) +
        4 * (t - μ) ^ 2 * (17 * s - 3 + 8 * μ) +
        (-8 * μ - t - 1) * (4 * μ ^ 2 - 2 * μ - 3) := by ring
    rw [show 17 * k + 3 + 26 * μ = 0 by linarith,
      show 17 * s - 3 + 8 * μ = 0 by linarith, hquad_μ] at h1
    linarith
  refine ⟨?_, fun t hPt hQst ↦ ?_⟩
  · have h3s : 0 < 3 * s - 1 := by linarith
    have hs1 : 0 < s + 1 := by linarith
    positivity
  · have hfact := hP_fact t
    rw [hPt, mul_zero] at hfact
    have hcases : t = μ ∨ t = s := by
      rcases mul_eq_zero.mp hfact.symm with h1 | h2
      · left
        have hsq : (t - μ) ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left (by norm_num)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      · right; exact sub_eq_zero.mp h2
    rcases hcases with hteq | hteq
    · rw [hteq] at hQst
      have hQm : 289 * (4 * μ ^ 2 + (8 * s + 4 * k - 2) * μ +
            (12 * s ^ 2 + 8 * k * s - 4 * s - 3 * k)) = 534 + 854 * μ := by
        have h0 : 289 * (4 * μ ^ 2 + (8 * s + 4 * k - 2) * μ +
            (12 * s ^ 2 + 8 * k * s - 4 * s - 3 * k)) - (534 + 854 * μ) =
            (-32 + 204 * s + 40 * μ + 136 * k) * (17 * s - 3 + 8 * μ) +
            (-27 + 4 * μ) * (17 * k + 3 + 26 * μ) +
            183 * (4 * μ ^ 2 - 2 * μ - 3) := by ring
        rw [show 17 * s - 3 + 8 * μ = 0 by linarith,
          show 17 * k + 3 + 26 * μ = 0 by linarith, hquad_μ] at h0
        linarith
      rw [hQst, mul_zero] at hQm
      linarith
    · rw [hteq] at hQst
      have hQs : 289 * (4 * s ^ 2 + (8 * s + 4 * k - 2) * s +
            (12 * s ^ 2 + 8 * k * s - 4 * s - 3 * k)) = 2979 + 2358 * μ := by
        have h0 : 289 * (4 * s ^ 2 + (8 * s + 4 * k - 2) * s +
            (12 * s ^ 2 + 8 * k * s - 4 * s - 3 * k)) - (2979 + 2358 * μ) =
            (-30 + 408 * s - 192 * μ + 204 * k) * (17 * s - 3 + 8 * μ) +
            (-15 - 96 * μ) * (17 * k + 3 + 26 * μ) +
            1008 * (4 * μ ^ 2 - 2 * μ - 3) := by ring
        rw [show 17 * s - 3 + 8 * μ = 0 by linarith,
          show 17 * k + 3 + 26 * μ = 0 by linarith, hquad_μ] at h0
        linarith
      rw [hQst, mul_zero] at hQs
      linarith

/-- In a finite-dimensional non-exact radial Hsiang algebra, the algebra square submodule $A^2$ is
one-dimensional. -/
theorem finrank_algSquareSubmodule_eq_one_of_not_isExact [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {θ : ℝ}
    (h : IsRadialHsiang B θ) (hNotEx : ¬ IsExact A) :
    Module.finrank ℝ (algSquareSubmodule A) = 1 := by
  obtain ⟨hB, hI, hR⟩ := (isRadialHsiang_def B θ).mp h
  have hmul_ne : ∃ x y : A, x * y ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hNotEx
    rw [isExact_def]
    intro x
    have hLx : LinearMap.mulLeft ℝ x = 0 := by ext y; exact hzero x y
    rw [hLx, map_zero]
  obtain ⟨c, hc, hcc, hc_max⟩ := exists_maximal_idempotent_of_mul_ne_zero hB hI hmul_ne
  let trLin : A →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ LinearMap.trace ℝ A (LinearMap.mulLeft ℝ x)
      map_add' := fun x y ↦ by
        rw [show LinearMap.mulLeft ℝ (x + y) = LinearMap.mulLeft ℝ x + LinearMap.mulLeft ℝ y from
          by ext z; simp [add_mul], map_add]
      map_smul' := fun r x ↦ by
        rw [show LinearMap.mulLeft ℝ (r • x) = r • LinearMap.mulLeft ℝ x from
          by ext z; exact smul_mul_assoc r x z, map_smul, RingHom.id_apply] }
  obtain ⟨ℓ, hℓ, _⟩ := hB.existsUnique_repr trLin
  have hℓ_ne : ℓ ≠ 0 := by
    intro h0; apply hNotEx; rw [isExact_def]; intro x
    have := hℓ x; rw [h0, map_zero, LinearMap.zero_apply] at this; exact this.symm
  obtain ⟨hθa, hℓc⟩ := h.trace_repr_eq_smul_idempotent hℓ hc hcc
  have ha_pos : 0 < B c c := hB.pos hc
  have ha_ne : B c c ≠ 0 := ne_of_gt ha_pos
  have hlam_ne : B ℓ c ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hℓc
    exact hℓ_ne ((smul_eq_zero.mp hℓc).resolve_left ha_ne)
  have hOp := (radialHsiang_iff_linearized hB hI).mp
    (fun x ↦ by rw [hℓ x]; exact hR x)
  let _ : NormedAddCommGroup A :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ A _ _ _ hB.toCore
  let _ : InnerProductSpace ℝ A := @InnerProductSpace.ofCore ℝ A _ _ _ hB.toCore.toCore
  let cPerp : Submodule ℝ A := LinearMap.ker (B c)
  have hcPerp_mem : ∀ v : A, v ∈ cPerp ↔ B c v = 0 := fun _ ↦ Iff.rfl
  have hcPerp_inv : ∀ v ∈ cPerp, LinearMap.mulLeft ℝ c v ∈ cPerp := by
    intro v hv
    rw [hcPerp_mem, LinearMap.mulLeft_apply,
      (((isInvariantMetric_def B).mp hI).2 c c v).symm, hcc]
    exact hv
  let T : Module.End ℝ cPerp := (LinearMap.mulLeft ℝ c).restrict hcPerp_inv
  have hTsym : T.IsSymmetric := fun u v ↦ hI.mul_left_comm c u.1 v.1
  let m : ℕ := Module.finrank ℝ cPerp
  let eb : OrthonormalBasis (Fin m) ℝ cPerp := hTsym.eigenvectorBasis rfl
  let μ : Fin m → ℝ := hTsym.eigenvalues rfl
  have hT_eb : ∀ i : Fin m, T (eb i) = μ i • eb i := fun i ↦ by
    simp [eb, μ]
  have heb_eig : ∀ i : Fin m, c * (eb i).1 = μ i • (eb i).1 := fun i ↦
    congrArg Subtype.val (hT_eb i)
  have heb_orth : ∀ i : Fin m, B c (eb i).1 = 0 := fun i ↦ (eb i).2
  have heb_norm : ∀ i : Fin m, B (eb i).1 (eb i).1 = 1 := fun i ↦ by
    have h1 : ⟪eb i, eb i⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, eb.orthonormal.1 i, one_pow]
    exact h1
  have heb_ne : ∀ i : Fin m, (eb i).1 ≠ 0 := fun i h0 ↦ by
    have := heb_norm i; simp [h0] at this
  have hμ_le_half : ∀ i : Fin m, μ i ≤ 1 / 2 := fun i ↦ by
    have hle := hc_max (eb i).1 (heb_orth i)
    rw [heb_eig i, B.smul_left, heb_norm i, mul_one] at hle
    linarith
  -- Trace formula: `B ℓ c = 1 + ∑ i, μ i`.
  let splitEquiv : A ≃ₗ[ℝ] ℝ × cPerp :=
    { toFun := fun x ↦ (B c x / B c c, ⟨x - (B c x / B c c) • c, by
        rw [hcPerp_mem, B.sub_right, B.smul_right, div_mul_cancel₀ _ ha_ne, sub_self]⟩)
      invFun := fun p ↦ p.1 • c + p.2.1
      map_add' := fun x y ↦ by
        refine Prod.ext (by simp [B.add_right, add_div]) (Subtype.ext ?_)
        change (x + y) - (B c (x + y) / B c c) • c =
          (x - (B c x / B c c) • c) + (y - (B c y / B c c) • c)
        rw [B.add_right, add_div, add_smul]; module
      map_smul' := fun r x ↦ by
        refine Prod.ext (by simp [B.smul_right, mul_div_assoc]) (Subtype.ext ?_)
        change r • x - (B c (r • x) / B c c) • c = r • (x - (B c x / B c c) • c)
        rw [B.smul_right, mul_div_assoc]; module
      left_inv := fun x ↦ by dsimp only; module
      right_inv := fun p ↦ by
        refine Prod.ext ?_ (Subtype.ext ?_)
        · dsimp only
          rw [B.add_right, B.smul_right, (hcPerp_mem p.2.1).mp p.2.2, add_zero,
            mul_div_cancel_right₀ _ ha_ne]
        · dsimp only
          rw [B.add_right, B.smul_right, (hcPerp_mem p.2.1).mp p.2.2, add_zero,
            mul_div_cancel_right₀ _ ha_ne]
          module }
  have hconj : splitEquiv.conj (LinearMap.mulLeft ℝ c) = LinearMap.prodMap LinearMap.id T := by
    apply LinearMap.ext
    intro p
    apply splitEquiv.symm.injective
    change splitEquiv.symm (splitEquiv (c * (p.1 • c + p.2.1))) =
      p.1 • c + (T p.2).1
    rw [splitEquiv.symm_apply_apply, mul_add, mul_smul_comm, hcc]
    rfl
  have htrT : LinearMap.trace ℝ cPerp T = ∑ i : Fin m, μ i := by
    rw [LinearMap.trace_eq_matrix_trace ℝ eb.toBasis T]
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hT_eb i, map_smul,
      Finsupp.smul_apply, smul_eq_mul, ← OrthonormalBasis.coe_toBasis eb, eb.toBasis.repr_self,
      Finsupp.single_eq_same, mul_one]
  have htr_sum : B ℓ c = 1 + ∑ i : Fin m, μ i := by
    rw [hℓ c]
    change LinearMap.trace ℝ A (LinearMap.mulLeft ℝ c) = 1 + ∑ i : Fin m, μ i
    rw [← LinearMap.trace_conj' (LinearMap.mulLeft ℝ c) splitEquiv, hconj,
      LinearMap.trace_prodMap', LinearMap.trace_id, Module.finrank_self, Nat.cast_one, htrT]
  let k : ℝ := 1 - B ℓ c
  have hk_ne : k ≠ 1 := fun hk1 ↦ hlam_ne (by dsimp only [k] at hk1; linarith)
  have hsum_μ : ∑ i : Fin m, μ i = -k := by dsimp only [k]; linarith
  have hP_all : ∀ i : Fin m, 4 * (μ i) ^ 3 + k * (4 * (μ i) ^ 2 - μ i - 1) = 0 := fun i ↦
    (radial_eigenvector_equations hB hI hOp hc hcc hθa hℓc
      (heb_ne i) (heb_orth i) (heb_eig i)).1
  rcases lt_trichotomy k 0 with hk_neg | hk_zero | hk_pos
  · -- Case `k < 0` (`λ > 1`): some `μ i > 0`, contradicting `P(μ i) = 0` since `μ i ≤ 1/2`.
    exfalso
    have hsum_pos : 0 < ∑ i : Fin m, μ i := by linarith
    have hex_pos : ∃ i : Fin m, 0 < μ i := by
      by_contra hall
      push Not at hall
      have hle : ∑ i : Fin m, μ i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hall i
      linarith
    obtain ⟨i, hi_pos⟩ := hex_pos
    have hi_le : μ i ≤ 1 / 2 := hμ_le_half i
    have hquad_neg : 4 * (μ i) ^ 2 - μ i - 1 < 0 := by nlinarith
    have hP_pos : 0 < 4 * (μ i) ^ 3 + k * (4 * (μ i) ^ 2 - μ i - 1) := by
      have h1 : 0 < 4 * (μ i) ^ 3 := by positivity
      have h2 : 0 < k * (4 * (μ i) ^ 2 - μ i - 1) := mul_pos_of_neg_of_neg hk_neg hquad_neg
      linarith
    linarith [hP_all i]
  · -- Case `k = 0` (`λ = 1`): `c * v = 0` on `c^\perp`, hence `c^\perp` has zero multiplication.
    have hμ_zero : ∀ i : Fin m, μ i = 0 := fun i ↦ by
      have h0 := hP_all i
      rw [hk_zero, zero_mul, add_zero] at h0
      rcases eq_or_ne (μ i) 0 with h | h
      · exact h
      · exact absurd (by linarith : (μ i) ^ 3 = 0) (pow_ne_zero 3 h)
    have hc_mul_perp : ∀ v ∈ cPerp, c * v = 0 := by
      intro v hv
      have hT0 : T ⟨v, hv⟩ = 0 := by
        have hrepr := (eb.sum_repr' ⟨v, hv⟩).symm
        rw [hrepr, map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_smul, hT_eb i, hμ_zero i, zero_smul, smul_zero]
      exact congrArg Subtype.val hT0
    have hcPerp_closed : ∀ u ∈ cPerp, ∀ v ∈ cPerp, u * v ∈ cPerp := by
      intro u hu v _
      rw [hcPerp_mem, (((isInvariantMetric_def B).mp hI).2 c u v).symm, hc_mul_perp u hu,
        map_zero, LinearMap.zero_apply]
    have hcPerp_mul_zero : ∀ u ∈ cPerp, ∀ v ∈ cPerp, u * v = 0 := by
      by_contra hnz
      push Not at hnz
      obtain ⟨d, hd_mem, hd_ne, hdd⟩ :=
        exists_ne_zero_idempotent_in_closedSubmodule hB hI cPerp hcPerp_closed hnz
      have hdc : d = c := h.idempotent_unique_of_not_isExact hNotEx hd_ne hdd hc hcc
      have h0 : B c c = 0 := hdc ▸ (hcPerp_mem d).mp hd_mem
      linarith
    have hspan_eq : algSquareSubmodule A = Submodule.span ℝ {c} := by
      refine le_antisymm ?_ ?_
      · rw [algSquareSubmodule_def, Submodule.span_le]
        rintro _ ⟨⟨x, y⟩, rfl⟩
        rw [SetLike.mem_coe]
        change x * y ∈ Submodule.span ℝ {c}
        let α : ℝ := B c x / B c c
        let β : ℝ := B c y / B c c
        let u : A := x - α • c
        let v : A := y - β • c
        have hu : u ∈ cPerp := by
          rw [hcPerp_mem]; dsimp only [u, α]; rw [B.sub_right, B.smul_right,
            div_mul_cancel₀ _ ha_ne, sub_self]
        have hv : v ∈ cPerp := by
          rw [hcPerp_mem]; dsimp only [v, β]; rw [B.sub_right, B.smul_right,
            div_mul_cancel₀ _ ha_ne, sub_self]
        have hx : x = α • c + u := by dsimp only [u]; module
        have hy : y = β • c + v := by dsimp only [v]; module
        rw [hx, hy, add_mul, mul_add, mul_add, smul_mul_smul_comm, hcc, smul_mul_assoc,
          hc_mul_perp v hv, smul_zero, mul_smul_comm, mul_comm u c, hc_mul_perp u hu, smul_zero,
          hcPerp_mul_zero u hu v hv, add_zero, add_zero, add_zero]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton c))
      · rw [Submodule.span_le, Set.singleton_subset_iff, ← hcc]
        exact mul_mem_algSquareSubmodule c c
    rw [hspan_eq, finrank_span_singleton hc]
  · -- Case `k > 0` (`λ < 1`, `k ≠ 1`): double-step quadratic contradiction on `Q_μ` and `Q_s`.
    exfalso
    have hstep : ∀ i : Fin m,
        (k * (3 * μ i - 1) * (μ i + 1) ≠ 0) →
        ∃ j : Fin m, 4 * (μ j) ^ 2 + (8 * μ i + 4 * k - 2) * (μ j) +
          (12 * (μ i) ^ 2 + 8 * k * μ i - 4 * μ i - 3 * k) = 0 := by
      intro i hni
      obtain ⟨_, hcw_orth, hQ_op, hw0_imp⟩ :=
        radial_eigenvector_equations hB hI hOp hc hcc hθa hℓc
          (heb_ne i) (heb_orth i) (heb_eig i)
      let wv : cPerp := ⟨(eb i).1 * (eb i).1 - (μ i * B (eb i).1 (eb i).1 / B c c) • c, hcw_orth⟩
      have hwv_ne : wv ≠ 0 := fun h0 ↦ hni (hw0_imp (congrArg Subtype.val h0))
      have hex_j : ∃ j : Fin m, ⟪eb j, wv⟫_ℝ ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hwv_ne
        rw [← eb.sum_repr' wv]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hall j, zero_smul]
      obtain ⟨j, hj_ne⟩ := hex_j
      have hQ_sub : (4 : ℝ) • (T (T wv)) + (8 * μ i + 4 * k - 2) • (T wv) +
          (12 * (μ i) ^ 2 + 8 * k * μ i - 4 * μ i - 3 * k) • wv = 0 :=
        Subtype.ext hQ_op
      have hpair := congrArg (fun z : cPerp ↦ ⟪eb j, z⟫_ℝ) hQ_sub
      have hT1 : ⟪eb j, T wv⟫_ℝ = μ j * ⟪eb j, wv⟫_ℝ := by
        rw [← hTsym (eb j) wv, hT_eb j, real_inner_smul_left]
      have hT2 : ⟪eb j, T (T wv)⟫_ℝ = (μ j) ^ 2 * ⟪eb j, wv⟫_ℝ := by
        rw [← hTsym (eb j) (T wv), hT_eb j, real_inner_smul_left, hT1]
        ring
      simp only [inner_add_right, real_inner_smul_right, inner_zero_right, hT1, hT2] at hpair
      have hfac : (4 * (μ j) ^ 2 + (8 * μ i + 4 * k - 2) * μ j +
          (12 * (μ i) ^ 2 + 8 * k * μ i - 4 * μ i - 3 * k)) * ⟪eb j, wv⟫_ℝ = 0 := by
        linarith
      exact ⟨j, (mul_eq_zero.mp hfac).resolve_right hj_ne⟩
    have hex_neg : ∃ i : Fin m, μ i < 0 := by
      by_contra hall
      push Not at hall
      have hge : 0 ≤ ∑ i : Fin m, μ i := Finset.sum_nonneg fun i _ ↦ hall i
      linarith
    obtain ⟨i₀, hi₀_neg⟩ := hex_neg
    have hni₀ : k * (3 * μ i₀ - 1) * (μ i₀ + 1) ≠ 0 := by
      intro h0
      rcases mul_eq_zero.mp h0 with h1 | h2
      · rcases mul_eq_zero.mp h1 with hk0 | h3
        · linarith
        · linarith
      · have hμ1 : μ i₀ = -1 := by linarith
        have hP1 := hP_all i₀
        rw [hμ1] at hP1
        norm_num at hP1
        exact hk_ne (by linarith)
    obtain ⟨j₀, hQj₀⟩ := hstep i₀ hni₀
    obtain ⟨hnj₀, hno_t⟩ := no_consistent_eigenpair_of_pos_k hk_pos hk_ne hi₀_neg
      (hP_all i₀) (hP_all j₀) hQj₀
    obtain ⟨r₀, hQr₀⟩ := hstep j₀ hnj₀
    exact hno_t (μ r₀) (hP_all r₀) hQr₀

/-- **Classification of degenerate (non-exact) radial Hsiang algebras**: in any finite-dimensional
radial Hsiang algebra `(A, B, θ)`, non-exactness, one-dimensionality of $A^2$, and pure-cube
factorization `cubicForm B x = (ω x) ^ 3` (`ω ≠ 0`) are equivalent. -/
theorem degenerate_radialHsiang_tfae [FiniteDimensional ℝ A]
    {B : LinearMap.BilinForm ℝ A} {θ : ℝ} (h : IsRadialHsiang B θ) :
    List.TFAE [
      ¬ IsExact A,
      Module.finrank ℝ (algSquareSubmodule A) = 1,
      ∃ ω : A →ₗ[ℝ] ℝ, ω ≠ 0 ∧ ∀ x : A, cubicForm B x = (ω x) ^ 3
    ] := by
  obtain ⟨hB, hI, _⟩ := (isRadialHsiang_def B θ).mp h
  apply List.tfae_of_cycle (a := ¬ IsExact A) (b := Module.finrank ℝ (algSquareSubmodule A) = 1)
    (l := [∃ ω : A →ₗ[ℝ] ℝ, ω ≠ 0 ∧ ∀ x : A, cubicForm B x = (ω x) ^ 3])
  · exact List.IsChain.cons_cons (finrank_algSquareSubmodule_eq_one_of_not_isExact h)
      (List.IsChain.cons_cons (exists_cubicForm_eq_cube_of_finrank_algSquareSubmodule_eq_one hB hI)
        (List.IsChain.singleton _))
  · rintro ⟨ω, hω, hcube⟩
    exact (not_isExact_and_finrank_algSquareSubmodule_eq_one_of_cubicForm_eq_cube
      hB hI hω hcube).1

end DegenerateEquivalence

end HsiangAlgebra
