module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Combinatorics.LatticePolytope.Triangulation
import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Half-Open Diophantine Cones and Polyhedral Cross-Section Decompositions

Geometric cone-decomposition infrastructure for homogeneous integer linear systems
$\Phi \alpha = 0$ ($\Phi \in \mathbb{Z}^{\rho \times \mu}$) of full real row rank admitting a
strictly positive integer solution: nonnegative and strictly positive Diophantine solution sets
(`LatticePolytope.diophantineNSet`, `LatticePolytope.diophantinePosSet`), half-open integer
simplicial cones (`LatticePolytope.halfOpenIntCone`), fundamental half-open parallelepipeds
(`LatticePolytope.fundParallelepiped`), partial cone filtrations
(`LatticePolytope.partialHalfOpenIntCone`), and the joint half-open simplicial cone partition of
$\mathcal{S}_{\ge 0}(\Phi)$ and $\mathcal{S}_{> 0}(\Phi)$
(`LatticePolytope.exists_diophantine_cone_decomp`).

## Main declarations

- `LatticePolytope.diophantineNSet`, `LatticePolytope.diophantinePosSet`,
  `LatticePolytope.mem_diophantineNSet_iff_real`: nonnegative and strictly positive integer
  solution cones of $\Phi \alpha = 0$.
- `LatticePolytope.halfOpenIntCone`, `LatticePolytope.fundParallelepiped`,
  `LatticePolytope.partialHalfOpenIntCone`: half-open integer cones, fundamental parallelepipeds,
  and inductive partial-ray subcones.
- `LatticePolytope.fundParallelepiped_le_sum`, `LatticePolytope.finite_fundParallelepiped`,
  `LatticePolytope.sub_mem_fundParallelepiped_compl`,
  `LatticePolytope.fundParallelepiped_add_unique`,
  `LatticePolytope.mem_halfOpenIntCone_iff_exists_fundParallelepiped`: coordinate bounds,
  finiteness, complement involution, and unique ray-reduction decomposition.
- `LatticePolytope.exists_diophantine_cone_decomp`: simultaneous finite linearly independent
  half-open integer cone partition of $\mathcal{S}_{\ge 0}(\Phi)$ and $\mathcal{S}_{> 0}(\Phi)$
  extracted from the normalized cross-section polytope.

##, proved under standard Lean axioms (cf.
R. P. Stanley, *Linear homogeneous Diophantine equations and magic labelings of graphs*,
Duke Math. J. 40 (1973), 607--632; *Enumerative Combinatorics*, Vol. 1, Chapter 4):
- `\label{def:diophantine-cone-sets}`: `LatticePolytope.diophantineNSet`,
  `LatticePolytope.diophantinePosSet`, `LatticePolytope.halfOpenIntCone`,
  `LatticePolytope.fundParallelepiped`, `LatticePolytope.partialHalfOpenIntCone`.
- `\label{prop:diophantine-fund-parallelepiped}`: `LatticePolytope.fundParallelepiped_le_sum`,
  `LatticePolytope.finite_fundParallelepiped`, `LatticePolytope.sub_mem_fundParallelepiped_compl`,
  `LatticePolytope.fundParallelepiped_add_unique`,
  `LatticePolytope.mem_halfOpenIntCone_iff_exists_fundParallelepiped`,
  `LatticePolytope.partialHalfOpenIntCone_empty`,
  `LatticePolytope.partialHalfOpenIntCone_univ`,
  `LatticePolytope.partialHalfOpenIntCone_subset_insert`,
  `LatticePolytope.partialHalfOpenIntCone_add_ray_iff`,
  `LatticePolytope.le_of_mem_partialHalfOpenIntCone_diff`.
- `\label{thm:diophantine-cone-decomp}`: `LatticePolytope.exists_diophantine_cone_decomp`.
-/

public section

open Set Filter
open scoped Matrix Topology

namespace LatticePolytope

/-! ### 1. Diophantine solution sets -/

section SolutionSets

/-- The cone of nonnegative integer solutions $\alpha \in \mathbb{N}^\mu$ to $\Phi \alpha = 0$. -/
def diophantineNSet {ρ μ : Type*} [Fintype μ] (Φ : Matrix ρ μ ℤ) : Set (μ → ℕ) :=
  {α | Φ *ᵥ (fun j ↦ (α j : ℤ)) = 0}

/-- Definitional unfolding of `LatticePolytope.diophantineNSet`. -/
theorem diophantineNSet_def {ρ μ : Type*} [Fintype μ] (Φ : Matrix ρ μ ℤ) :
    diophantineNSet Φ = {α | Φ *ᵥ (fun j ↦ (α j : ℤ)) = 0} := by rfl

/-- Membership characterization for `LatticePolytope.diophantineNSet`. -/
@[simp, grind =]
theorem mem_diophantineNSet_iff {ρ μ : Type*} [Fintype μ] {Φ : Matrix ρ μ ℤ} {α : μ → ℕ} :
    α ∈ diophantineNSet Φ ↔ Φ *ᵥ (fun j ↦ (α j : ℤ)) = 0 := by rfl

/-- The set of strictly positive integer solutions $\alpha \in \mathbb{Z}_{>0}^\mu$ to
$\Phi \alpha = 0$. -/
def diophantinePosSet {ρ μ : Type*} [Fintype μ] (Φ : Matrix ρ μ ℤ) : Set (μ → ℕ) :=
  {α | (∀ j, 0 < α j) ∧ Φ *ᵥ (fun j ↦ (α j : ℤ)) = 0}

/-- Definitional unfolding of `LatticePolytope.diophantinePosSet`. -/
theorem diophantinePosSet_def {ρ μ : Type*} [Fintype μ] (Φ : Matrix ρ μ ℤ) :
    diophantinePosSet Φ = {α | (∀ j, 0 < α j) ∧ Φ *ᵥ (fun j ↦ (α j : ℤ)) = 0} := by rfl

/-- Membership characterization for `LatticePolytope.diophantinePosSet`. -/
@[simp, grind =]
theorem mem_diophantinePosSet_iff {ρ μ : Type*} [Fintype μ] {Φ : Matrix ρ μ ℤ} {α : μ → ℕ} :
    α ∈ diophantinePosSet Φ ↔ (∀ j, 0 < α j) ∧ Φ *ᵥ (fun j ↦ (α j : ℤ)) = 0 := by rfl

/-- Real-cast characterization of membership in `LatticePolytope.diophantineNSet`. -/
theorem mem_diophantineNSet_iff_real {ρ μ : Type*} [Fintype μ] {Φ : Matrix ρ μ ℤ} {α : μ → ℕ} :
    α ∈ diophantineNSet Φ ↔ Φ.map (Int.cast : ℤ → ℝ) *ᵥ (fun j ↦ (α j : ℝ)) = 0 := by
  rw [mem_diophantineNSet_iff]; constructor
  · intro h; ext i
    have hi : ((Φ *ᵥ fun j ↦ (α j : ℤ)) i : ℝ) = 0 := by rw [congrArg (· i) h]; simp
    simpa [Matrix.mulVec, dotProduct] using hi
  · intro h; ext i; have hi := congrArg (· i) h
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hi
    have hi' : ((Φ *ᵥ fun j ↦ (α j : ℤ)) i : ℝ) = 0 := by
      rw [Matrix.mulVec, dotProduct]; push_cast; exact hi
    exact Int.cast_eq_zero.mp hi'

end SolutionSets

/-! ### 2. Half-open integer cones and fundamental parallelepipeds -/

section SimplicialCones

private def castNatVec {μ : Type*} (α : μ → ℕ) : μ → ℝ := fun j ↦ (α j : ℝ)

/-- The half-open integer cone spanned by rays `v : Fin r → (μ → ℕ)` with strict positivity on
the ray subset `T : Finset (Fin r)`. -/
def halfOpenIntCone {r : ℕ} {μ : Type*} (v : Fin r → (μ → ℕ)) (T : Finset (Fin r)) :
    Set (μ → ℕ) :=
  {α | ∃ c : Fin r → ℝ, (∀ a, if a ∈ T then 0 < c a else 0 ≤ c a) ∧
    ∑ a, c a • (fun j ↦ (v a j : ℝ)) = fun j ↦ (α j : ℝ)}

/-- Definitional unfolding of `LatticePolytope.halfOpenIntCone`. -/
theorem halfOpenIntCone_def {r : ℕ} {μ : Type*} (v : Fin r → (μ → ℕ)) (T : Finset (Fin r)) :
    halfOpenIntCone v T = {α | ∃ c : Fin r → ℝ, (∀ a, if a ∈ T then 0 < c a else 0 ≤ c a) ∧
      ∑ a, c a • (fun j ↦ (v a j : ℝ)) = fun j ↦ (α j : ℝ)} := by rfl

/-- Membership characterization for `LatticePolytope.halfOpenIntCone`. -/
@[simp, grind =]
theorem mem_halfOpenIntCone_iff {r : ℕ} {μ : Type*} {v : Fin r → (μ → ℕ)} {T : Finset (Fin r)}
    {α : μ → ℕ} :
    α ∈ halfOpenIntCone v T ↔ ∃ c : Fin r → ℝ, (∀ a, if a ∈ T then 0 < c a else 0 ≤ c a) ∧
      ∑ a, c a • (fun j ↦ (v a j : ℝ)) = fun j ↦ (α j : ℝ) := by rfl

/-- The fundamental half-open parallelepiped of `v : Fin r → (μ → ℕ)` with strict face `T`,
using half-open weight intervals `(0, 1]` on `T` and `[0, 1)` on `Tᶜ`. -/
def fundParallelepiped {r : ℕ} {μ : Type*} (v : Fin r → (μ → ℕ)) (T : Finset (Fin r)) :
    Set (μ → ℕ) :=
  {β | ∃ u : Fin r → ℝ,
    (∀ a, if a ∈ T then 0 < u a ∧ u a ≤ 1 else 0 ≤ u a ∧ u a < 1) ∧
    ∑ a, u a • (fun j ↦ (v a j : ℝ)) = fun j ↦ (β j : ℝ)}

/-- Definitional unfolding of `LatticePolytope.fundParallelepiped`. -/
theorem fundParallelepiped_def {r : ℕ} {μ : Type*} (v : Fin r → (μ → ℕ)) (T : Finset (Fin r)) :
    fundParallelepiped v T = {β | ∃ u : Fin r → ℝ,
      (∀ a, if a ∈ T then 0 < u a ∧ u a ≤ 1 else 0 ≤ u a ∧ u a < 1) ∧
      ∑ a, u a • (fun j ↦ (v a j : ℝ)) = fun j ↦ (β j : ℝ)} := by rfl

/-- Membership characterization for `LatticePolytope.fundParallelepiped`. -/
@[simp, grind =]
theorem mem_fundParallelepiped_iff {r : ℕ} {μ : Type*} {v : Fin r → (μ → ℕ)}
    {T : Finset (Fin r)} {β : μ → ℕ} :
    β ∈ fundParallelepiped v T ↔ ∃ u : Fin r → ℝ,
      (∀ a, if a ∈ T then 0 < u a ∧ u a ≤ 1 else 0 ≤ u a ∧ u a < 1) ∧
      ∑ a, u a • (fun j ↦ (v a j : ℝ)) = fun j ↦ (β j : ℝ) := by rfl

/-- Partial subcone of `halfOpenIntCone v T` allowing nonnegative integer ray multiples only from
`A : Finset (Fin r)`. -/
def partialHalfOpenIntCone {r : ℕ} {μ : Type*} (v : Fin r → (μ → ℕ)) (T A : Finset (Fin r)) :
    Set (μ → ℕ) :=
  {α | ∃ β ∈ fundParallelepiped v T,
    ∃ m : Fin r → ℕ, (∀ b, b ∉ A → m b = 0) ∧ α = β + ∑ b, m b • v b}

/-- Definitional unfolding of `LatticePolytope.partialHalfOpenIntCone`. -/
theorem partialHalfOpenIntCone_def {r : ℕ} {μ : Type*} (v : Fin r → (μ → ℕ))
    (T A : Finset (Fin r)) :
    partialHalfOpenIntCone v T A = {α | ∃ β ∈ fundParallelepiped v T,
      ∃ m : Fin r → ℕ, (∀ b, b ∉ A → m b = 0) ∧ α = β + ∑ b, m b • v b} := by rfl

/-- Membership characterization for `LatticePolytope.partialHalfOpenIntCone`. -/
@[simp, grind =]
theorem mem_partialHalfOpenIntCone_iff {r : ℕ} {μ : Type*} {v : Fin r → (μ → ℕ)}
    {T A : Finset (Fin r)} {α : μ → ℕ} :
    α ∈ partialHalfOpenIntCone v T A ↔ ∃ β ∈ fundParallelepiped v T,
      ∃ m : Fin r → ℕ, (∀ b, b ∉ A → m b = 0) ∧ α = β + ∑ b, m b • v b := by rfl

private noncomputable def coneIntPart (p : Prop) [Decidable p] (c : ℝ) : ℕ :=
  if p then ⌈c⌉₊ - 1 else ⌊c⌋₊

private lemma coneIntPart_spec (p : Prop) [Decidable p] {c : ℝ}
    (hc : if p then 0 < c else 0 ≤ c) :
    if p then 0 < c - (coneIntPart p c : ℝ) ∧ c - (coneIntPart p c : ℝ) ≤ 1
    else 0 ≤ c - (coneIntPart p c : ℝ) ∧ c - (coneIntPart p c : ℝ) < 1 := by
  dsimp only [coneIntPart]
  split_ifs with hp <;> simp only [hp, ↓reduceIte] at hc
  · have h1 : 1 ≤ ⌈c⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hc).ne'
    rw [Nat.cast_sub h1, Nat.cast_one]
    exact ⟨by linarith [Nat.ceil_lt_add_one hc.le], by linarith [Nat.le_ceil c]⟩
  · exact ⟨sub_nonneg.mpr (Nat.floor_le hc),
      sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one c)⟩

private lemma coneIntPart_unique (p : Prop) [Decidable p] {m₁ m₂ : ℕ} {u₁ u₂ : ℝ}
    (h₁ : if p then 0 < u₁ ∧ u₁ ≤ 1 else 0 ≤ u₁ ∧ u₁ < 1)
    (h₂ : if p then 0 < u₂ ∧ u₂ ≤ 1 else 0 ≤ u₂ ∧ u₂ < 1)
    (heq : (m₁ : ℝ) + u₁ = (m₂ : ℝ) + u₂) : m₁ = m₂ := by
  split_ifs at h₁ h₂ <;> exact_mod_cast le_antisymm
    (Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (m₁ : ℝ) < (m₂ : ℝ) + 1)))
    (Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (m₂ : ℝ) < (m₁ : ℝ) + 1)))

/-- Uniqueness of the ray-reduced decomposition `β + ∑ a, m a • v a` when the rays `v` are
`ℝ`-linearly independent. -/
theorem fundParallelepiped_add_unique {r : ℕ} {μ : Type*} {v : Fin r → (μ → ℕ)}
    (hlin : LinearIndependent ℝ (fun a (j : μ) ↦ (v a j : ℝ))) {T : Finset (Fin r)}
    {β₁ β₂ : μ → ℕ} (hβ₁ : β₁ ∈ fundParallelepiped v T) (hβ₂ : β₂ ∈ fundParallelepiped v T)
    {m₁ m₂ : Fin r → ℕ} (heq : β₁ + ∑ a, m₁ a • v a = β₂ + ∑ a, m₂ a • v a) :
    β₁ = β₂ ∧ m₁ = m₂ := by
  classical
  obtain ⟨u₁, hu₁, hsum₁⟩ := hβ₁; obtain ⟨u₂, hu₂, hsum₂⟩ := hβ₂
  have hreal :
      ∑ a, (((m₁ a : ℝ) + u₁ a) - ((m₂ a : ℝ) + u₂ a)) • (fun j ↦ (v a j : ℝ)) = 0 := by
    ext j
    have hj := congrArg (fun f : μ → ℕ ↦ (f j : ℝ)) heq
    have hb₁ := congrArg (· j) hsum₁; have hb₂ := congrArg (· j) hsum₂
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add,
      Nat.cast_sum, Nat.cast_mul, Pi.zero_apply] at hj hb₁ hb₂ ⊢
    simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]; linarith
  have hm_eq : m₁ = m₂ := funext fun a ↦ coneIntPart_unique (a ∈ T) (hu₁ a) (hu₂ a)
    (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin _ hreal a))
  subst hm_eq; exact ⟨add_right_cancel heq, rfl⟩

/-- Every element of `halfOpenIntCone v T` decomposes via a point in `fundParallelepiped v T`
and a nonnegative integer ray combination. -/
theorem mem_halfOpenIntCone_iff_exists_fundParallelepiped {r : ℕ} {μ : Type*}
    {v : Fin r → (μ → ℕ)} (T : Finset (Fin r)) (α : μ → ℕ) :
    α ∈ halfOpenIntCone v T ↔
      ∃ β ∈ fundParallelepiped v T, ∃ m : Fin r → ℕ, α = β + ∑ a, m a • v a := by
  classical
  constructor
  · rintro ⟨c, hc, hsum⟩
    let m : Fin r → ℕ := fun a ↦ coneIntPart (a ∈ T) (c a)
    let u : Fin r → ℝ := fun a ↦ c a - (m a : ℝ)
    have hu : ∀ a, if a ∈ T then 0 < u a ∧ u a ≤ 1 else 0 ≤ u a ∧ u a < 1 :=
      fun a ↦ coneIntPart_spec (a ∈ T) (hc a)
    have hu0 : ∀ a, 0 ≤ u a := fun a ↦ by
      have h := hu a; split_ifs at h <;> [exact h.1.le; exact h.1]
    have hle : ∀ j, ∑ a, m a * v a j ≤ α j := fun j ↦ by
      have hj := congrArg (· j) hsum
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
      have hnn : 0 ≤ ∑ a, u a * (v a j : ℝ) :=
        Finset.sum_nonneg fun a _ ↦ mul_nonneg (hu0 a) (Nat.cast_nonneg _)
      have hsplit : (α j : ℝ) = ((∑ a, m a * v a j : ℕ) : ℝ) + ∑ a, u a * (v a j : ℝ) := by
        rw [← hj, Nat.cast_sum]; simp_rw [Nat.cast_mul, ← Finset.sum_add_distrib, ← add_mul]
        exact Finset.sum_congr rfl fun a _ ↦ by dsimp [u]; ring
      exact_mod_cast (by linarith : ((∑ a, m a * v a j : ℕ) : ℝ) ≤ (α j : ℝ))
    let β : μ → ℕ := fun j ↦ α j - ∑ a, m a * v a j
    refine ⟨β, ⟨u, hu, ?_⟩, m, ?_⟩
    · ext j; have hj := congrArg (· j) hsum
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, β, Nat.cast_sub (hle j),
        Nat.cast_sum, Nat.cast_mul] at hj ⊢
      rw [← hj, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by dsimp [u]; ring
    · ext j; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, β]
      exact (Nat.sub_add_cancel (hle j)).symm
  · rintro ⟨β, ⟨u, hu, hβ⟩, m, rfl⟩
    refine ⟨fun a ↦ (m a : ℝ) + u a, fun a ↦ ?_, ?_⟩
    · have h := hu a; split_ifs at h ⊢ <;> linarith [Nat.cast_nonneg (α := ℝ) (m a)]
    · ext j; have hb := congrArg (· j) hβ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Nat.cast_add,
        Nat.cast_sum, Nat.cast_mul] at hb ⊢
      simp_rw [add_mul, Finset.sum_add_distrib, hb]; ring

/-- Every point `β ∈ fundParallelepiped v T` is bounded coordinatewise by `∑ a, v a j`. -/
theorem fundParallelepiped_le_sum {r : ℕ} {μ : Type*} {v : Fin r → (μ → ℕ)}
    {T : Finset (Fin r)} {β : μ → ℕ} (hβ : β ∈ fundParallelepiped v T) (j : μ) :
    β j ≤ ∑ a, v a j := by
  obtain ⟨u, hu, hsum⟩ := hβ; have hj := congrArg (· j) hsum
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
  refine mod_cast (by
    rw [← hj, Nat.cast_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have ha := hu a; have hu1 : u a ≤ 1 := by split_ifs at ha <;> [exact ha.2; exact ha.2.le]
    nlinarith [Nat.cast_nonneg (α := ℝ) (v a j)] : (β j : ℝ) ≤ ((∑ a, v a j : ℕ) : ℝ))

/-- On a finite coordinate index type `μ`, `fundParallelepiped v T` is finite. -/
theorem finite_fundParallelepiped {r : ℕ} {μ : Type*} [Finite μ] (v : Fin r → (μ → ℕ))
    (T : Finset (Fin r)) : (fundParallelepiped v T).Finite :=
  (Set.Finite.pi (fun j : μ ↦ Set.finite_Iic (∑ a, v a j))).subset
    fun _ hβ j _ ↦ fundParallelepiped_le_sum hβ j

/-- The reflection `β ↦ (∑ a, v a) - β` maps `fundParallelepiped v T` into
`fundParallelepiped v Tᶜ`. -/
theorem sub_mem_fundParallelepiped_compl {r : ℕ} {μ : Type*} {v : Fin r → (μ → ℕ)}
    {T : Finset (Fin r)} {β : μ → ℕ} (hβ : β ∈ fundParallelepiped v T) :
    (fun j ↦ (∑ a, v a j) - β j) ∈ fundParallelepiped v Tᶜ := by
  have hle := fundParallelepiped_le_sum hβ; obtain ⟨u, hu, hsum⟩ := hβ
  refine ⟨fun a ↦ 1 - u a, fun a ↦ ?_, ?_⟩
  · have ha := hu a
    by_cases haT : a ∈ T
    · simp only [Finset.mem_compl, haT, not_true_eq_false, ↓reduceIte] at ha ⊢
      exact ⟨by linarith, by linarith⟩
    · simp only [Finset.mem_compl, haT, not_false_eq_true, ↓reduceIte] at ha ⊢
      exact ⟨by linarith, by linarith⟩
  · ext j; have hj := congrArg (· j) hsum
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
    rw [Nat.cast_sub (hle j), Nat.cast_sum, ← hj, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- The base case `A = ∅` of `partialHalfOpenIntCone v T A` equals `fundParallelepiped v T`. -/
@[simp]
theorem partialHalfOpenIntCone_empty {r : ℕ} {μ : Type*} (v : Fin r → (μ → ℕ))
    (T : Finset (Fin r)) : partialHalfOpenIntCone v T ∅ = fundParallelepiped v T := by
  ext α; refine ⟨fun ⟨β, hβ, m, hm, hα⟩ ↦ ?_, fun hα ↦ ⟨α, hα, 0, fun _ _ ↦ rfl, by simp⟩⟩
  have hm0 : m = 0 := funext fun b ↦ hm b (Finset.notMem_empty b)
  rw [hα, hm0]; simpa using hβ

/-- At `A = Finset.univ`, `partialHalfOpenIntCone v T A` equals `halfOpenIntCone v T`. -/
@[simp]
theorem partialHalfOpenIntCone_univ {r : ℕ} {μ : Type*} (v : Fin r → (μ → ℕ))
    (T : Finset (Fin r)) :
    partialHalfOpenIntCone v T Finset.univ = halfOpenIntCone v T := by
  ext α; rw [mem_halfOpenIntCone_iff_exists_fundParallelepiped]
  exact ⟨fun ⟨β, hβ, m, _, hα⟩ ↦ ⟨β, hβ, m, hα⟩,
    fun ⟨β, hβ, m, hα⟩ ↦ ⟨β, hβ, m, fun b hb ↦ absurd (Finset.mem_univ b) hb, hα⟩⟩

/-- Enlarging the ray subset `A` enlarges `partialHalfOpenIntCone v T A`. -/
theorem partialHalfOpenIntCone_subset_insert {r : ℕ} {μ : Type*} (v : Fin r → (μ → ℕ))
    (T A : Finset (Fin r)) (a : Fin r) :
    partialHalfOpenIntCone v T A ⊆ partialHalfOpenIntCone v T (insert a A) :=
  fun _ ⟨β, hβ, m, hm, hα⟩ ↦
    ⟨β, hβ, m, fun b hb ↦ hm b (fun hbA ↦ hb (Finset.mem_insert_of_mem hbA)), hα⟩

private lemma sum_update_smul {r : ℕ} {μ : Type*} (v : Fin r → (μ → ℕ)) (m : Fin r → ℕ)
    (a : Fin r) (k : ℕ) :
    ∑ b, Function.update m a k b • v b = k • v a + ∑ b ∈ Finset.univ.erase a, m b • v b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
  exact congrArg (k • v a + ·) (Finset.sum_congr rfl fun b hb ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)])

/-- Translation by a linearly independent new ray `v a` (`a ∉ A`) identifies
`partialHalfOpenIntCone v T (insert a A)` with the difference
`partialHalfOpenIntCone v T (insert a A) \ partialHalfOpenIntCone v T A`. -/
theorem partialHalfOpenIntCone_add_ray_iff {r : ℕ} {μ : Type*} {v : Fin r → (μ → ℕ)}
    (hlin : LinearIndependent ℝ (fun a (j : μ) ↦ (v a j : ℝ))) {T A : Finset (Fin r)}
    {a : Fin r} (ha : a ∉ A) (γ : μ → ℕ) :
    γ ∈ partialHalfOpenIntCone v T (insert a A) ↔
      γ + v a ∈ partialHalfOpenIntCone v T (insert a A) \ partialHalfOpenIntCone v T A := by
  classical
  constructor
  · rintro ⟨β, hβ, m, hm, rfl⟩
    let m' : Fin r → ℕ := Function.update m a (m a + 1)
    have hsum' : ∑ b, m' b • v b = (∑ b, m b • v b) + v a := by
      rw [sum_update_smul, ← Finset.add_sum_erase _ (fun b ↦ m b • v b) (Finset.mem_univ a),
        add_smul, one_smul]; abel
    refine ⟨⟨β, hβ, m', fun b hb ↦ ?_, by rw [hsum', add_assoc]⟩,
      fun ⟨β₂, hβ₂, m₂, hm₂, heq₂⟩ ↦ ?_⟩
    · have hba : b ≠ a := fun h ↦ hb (h ▸ Finset.mem_insert_self a A)
      dsimp only [m']; rw [Function.update_of_ne hba]; exact hm b hb
    · have hm_eq := (fundParallelepiped_add_unique (m₁ := m') (m₂ := m₂) hlin hβ hβ₂
        (by rw [hsum', ← add_assoc, heq₂])).2
      have hma := congrArg (· a) hm_eq; simp [m', hm₂ a ha] at hma
  · rintro ⟨⟨β, hβ, m, hm, heq⟩, hnotA⟩
    have hma : 1 ≤ m a := by
      by_contra h0; have hma0 : m a = 0 := by omega
      refine hnotA ⟨β, hβ, m, fun b hb ↦ ?_, heq⟩
      exact if hba : b = a then hba ▸ hma0 else hm b (by simp [hba, hb])
    let m' : Fin r → ℕ := Function.update m a (m a - 1)
    have hsum' : (∑ b, m' b • v b) + v a = ∑ b, m b • v b := by
      rw [sum_update_smul, ← Finset.add_sum_erase _ (fun b ↦ m b • v b) (Finset.mem_univ a)]
      calc ((m a - 1) • v a + ∑ x ∈ Finset.univ.erase a, m x • v x) + v a
          = ((m a - 1) + 1) • v a + ∑ x ∈ Finset.univ.erase a, m x • v x := by
            rw [add_smul, one_smul]; abel
        _ = _ := by rw [Nat.sub_add_cancel hma]
    refine ⟨β, hβ, m', fun b hb ↦ ?_, add_right_cancel (by rw [add_assoc, hsum', ← heq])⟩
    have hba : b ≠ a := fun h ↦ hb (h ▸ Finset.mem_insert_self a A)
    dsimp only [m']; rw [Function.update_of_ne hba]; exact hm b hb

/-- Every vector in `partialHalfOpenIntCone v T (insert a A) \ partialHalfOpenIntCone v T A`
dominates `v a` coordinatewise. -/
theorem le_of_mem_partialHalfOpenIntCone_diff {r : ℕ} {μ : Type*} {v : Fin r → (μ → ℕ)}
    {T A : Finset (Fin r)} {a : Fin r} {α : μ → ℕ}
    (hα : α ∈ partialHalfOpenIntCone v T (insert a A) \ partialHalfOpenIntCone v T A) :
    v a ≤ α := by
  rcases hα with ⟨⟨β, _, m, hm, rfl⟩, hnotA⟩
  have hma : 1 ≤ m a := by
    by_contra h0; have hma0 : m a = 0 := by omega
    refine hnotA ⟨β, ‹_›, m, fun b hb ↦ ?_, rfl⟩
    exact if hba : b = a then hba ▸ hma0 else hm b (by simp [hba, hb])
  intro j
  have hle_sum : m a * v a j ≤ ∑ b, m b * v b j :=
    Finset.single_le_sum (f := fun b ↦ m b * v b j) (fun b _ ↦ Nat.zero_le _) (Finset.mem_univ a)
  have hv_le : v a j ≤ m a * v a j := Nat.le_mul_of_pos_left _ hma
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; omega

end SimplicialCones

/-! ### 3. Normalized cross-section polytope and joint half-open cone partition -/

section ConeDecomp

private def diophantineSlice {ρ μ : Type*} [Fintype μ] (Φ : Matrix ρ μ ℤ) : Set (μ → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ Φ.map (Int.cast : ℤ → ℝ) *ᵥ x = 0 ∧ ∑ j, x j = 1}

private lemma diophantineSlice_props {ρ μ : Type*} [Fintype ρ] [Fintype μ] [Nonempty μ]
    (Φ : Matrix ρ μ ℤ) (hrank : (Φ.map (Int.cast : ℤ → ℝ)).rank = Fintype.card ρ)
    (hpos : (diophantinePosSet Φ).Nonempty) :
    Convex.IsPolytope (diophantineSlice Φ) ∧
      (diophantineSlice Φ).Nonempty ∧
      (diophantineSlice Φ).extremePoints ℝ ⊆ ratPoints μ ∧
      Module.finrank ℝ (vectorSpan ℝ (diophantineSlice Φ)) + 1 =
        Fintype.card μ - Fintype.card ρ ∧
      intrinsicInterior ℝ (diophantineSlice Φ) =
        {x ∈ diophantineSlice Φ | ∀ j, 0 < x j} := by
  classical
  obtain ⟨α₀, hα₀_pos, hα₀_ker⟩ := hpos
  let x₀ : μ → ℝ := castNatVec α₀
  have hx₀_pos : ∀ j, 0 < x₀ j := fun j ↦ Nat.cast_pos.mpr (hα₀_pos j)
  have hx₀_ker : Φ.map (Int.cast : ℤ → ℝ) *ᵥ x₀ = 0 := by
    ext i; simpa [Matrix.mulVec, dotProduct, x₀, castNatVec] using
      congrArg (fun z : ρ → ℤ ↦ (z i : ℝ)) hα₀_ker
  let L₀ : ℝ := ∑ j : μ, x₀ j
  have hL₀_pos : 0 < L₀ := Finset.sum_pos (fun j _ ↦ hx₀_pos j) Finset.univ_nonempty
  let xTil : μ → ℝ := L₀⁻¹ • x₀
  have hxTil_pos : ∀ j, 0 < xTil j := fun j ↦ mul_pos (inv_pos.mpr hL₀_pos) (hx₀_pos j)
  have hxTil_ker : Φ.map (Int.cast : ℤ → ℝ) *ᵥ xTil = 0 := by
    rw [Matrix.mulVec_smul, hx₀_ker, smul_zero]
  have hxTil_sum : ∑ j, xTil j = 1 := by
    simp only [xTil, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hL₀_pos.ne'
  have hxTil_mem : xTil ∈ diophantineSlice Φ := ⟨fun j ↦ (hxTil_pos j).le, hxTil_ker, hxTil_sum⟩
  let A : Matrix (μ ⊕ ρ ⊕ ρ ⊕ Unit ⊕ Unit) μ ℤ := Matrix.of fun r j ↦ match r with
    | Sum.inl k => if j = k then -1 else 0
    | Sum.inr (Sum.inl i) => Φ i j
    | Sum.inr (Sum.inr (Sum.inl i)) => -Φ i j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => -1
  let b : (μ ⊕ ρ ⊕ ρ ⊕ Unit ⊕ Unit) → ℤ := fun r ↦ match r with
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => -1
    | _ => 0
  have hP_half : diophantineSlice Φ =
      (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun r ↦ (b r : ℝ)) := by
    ext x
    simp only [diophantineSlice, mem_ofPred_eq, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def,
      Sum.forall, Unique.forall_iff, A, b, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Matrix.of_apply, Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero, ite_mul,
      neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_neg_distrib]
    refine ⟨fun ⟨h0, hk, hs⟩ ↦ ⟨fun j ↦ by linarith [h0 j], fun i ↦ ?_, fun i ↦ ?_,
        by linarith, by linarith⟩,
      fun ⟨h0, hk1, hk2, hs1, hs2⟩ ↦ ⟨fun j ↦ by linarith [h0 j], ?_, by linarith⟩⟩
    · have hi := congrArg (· i) hk
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hi; exact hi.le
    · have hi := congrArg (· i) hk
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hi; linarith
    · ext i; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
      linarith [hk1 i, hk2 i]
  have hrat : TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt μ) (diophantineSlice Φ) :=
    hP_half ▸ isRationalPolyhedron_int_halfspacePolyhedron A b
  have hbdd : Bornology.IsBounded (diophantineSlice Φ) :=
    Metric.isBounded_closedBall (x := (0 : μ → ℝ)) (r := 1) |>.subset fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j; rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 j), ← hx.2.2]
      exact Finset.single_le_sum (fun k _ ↦ hx.1 k) (Finset.mem_univ j)
  obtain ⟨V, _, _, hV_eq⟩ :=
    exists_finset_convexHull_of_isRationalPolyhedron_of_isBounded hrat hbdd ⟨xTil, hxTil_mem⟩
  let K : Submodule ℝ (μ → ℝ) := LinearMap.ker (Φ.map (Int.cast : ℤ → ℝ)).mulVecLin
  let σ : K →ₗ[ℝ] ℝ := (∑ j : μ, LinearMap.proj j).comp K.subtype
  let W : Submodule ℝ (μ → ℝ) := Submodule.map K.subtype (LinearMap.ker σ)
  have hmem_W (v : μ → ℝ) : v ∈ W ↔ Φ.map (Int.cast : ℤ → ℝ) *ᵥ v = 0 ∧ ∑ j, v j = 0 := by
    simp only [W, Submodule.mem_map, LinearMap.mem_ker, σ, LinearMap.comp_apply,
      Submodule.coe_subtype, LinearMap.sum_apply, LinearMap.proj_apply, K]
    exact ⟨fun ⟨⟨_, hvK⟩, hvS, hveq⟩ ↦ hveq ▸ ⟨hvK, hvS⟩,
      fun ⟨hvK, hvS⟩ ↦ ⟨⟨v, hvK⟩, hvS, rfl⟩⟩
  have hvspan : vectorSpan ℝ (diophantineSlice Φ) = W := by
    refine le_antisymm ?_ fun v hv ↦ ?_
    · rw [vectorSpan_eq_span_vsub_set_right ℝ hxTil_mem, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩; dsimp only; rw [vsub_eq_sub, SetLike.mem_coe, hmem_W]
      exact ⟨by rw [Matrix.mulVec_sub, hy.2.1, hxTil_ker, sub_self],
        by simp [Finset.sum_sub_distrib, hy.2.2, hxTil_sum]⟩
    · obtain ⟨hvK, hvS⟩ := (hmem_W v).mp hv
      let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty xTil
      have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hxTil_pos j
      let ε : ℝ := δ / (2 * (1 + ‖v‖))
      have hden : 0 < 2 * (1 + ‖v‖) := by positivity
      have hε : 0 < ε := div_pos hδ hden
      have hy_mem : xTil + ε • v ∈ diophantineSlice Φ := by
        refine ⟨fun j ↦ ?_, by rw [Matrix.mulVec_add, hxTil_ker, Matrix.mulVec_smul, hvK]; simp,
          by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hxTil_sum, hvS]⟩
        have h1 : ε * |v j| ≤ δ / 2 := by
          dsimp [ε]; rw [div_mul_eq_mul_div, div_le_div_iff₀ hden two_pos]
          nlinarith [norm_nonneg v, Real.norm_eq_abs (v j) ▸ norm_le_pi_norm v j]
        have h2 : -(ε * |v j|) ≤ ε * v j := by nlinarith [neg_abs_le (v j), hε]
        have h3 : δ ≤ xTil j := Finset.inf'_le xTil (Finset.mem_univ j)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
      simpa [vsub_eq_sub, smul_smul, inv_mul_cancel₀ hε.ne'] using Submodule.smul_mem
        (vectorSpan ℝ (diophantineSlice Φ)) ε⁻¹ (vsub_mem_vectorSpan ℝ hy_mem hxTil_mem)
  have hfinK : Module.finrank ℝ K = Fintype.card μ - Fintype.card ρ := by
    have hrn := (Φ.map (Int.cast : ℤ → ℝ)).mulVecLin.finrank_range_add_finrank_ker
    change (Φ.map (Int.cast : ℤ → ℝ)).rank + Module.finrank ℝ K = Module.finrank ℝ (μ → ℝ) at hrn
    rw [hrank, Module.finrank_pi] at hrn; omega
  have hfinW : Module.finrank ℝ W + 1 = Module.finrank ℝ K := by
    rw [Submodule.finrank_map_subtype_eq]
    have hσ := σ.finrank_range_add_finrank_ker
    have hsurj : LinearMap.range σ = ⊤ := eq_top_iff.mpr fun r _ ↦
      ⟨r • ⟨xTil, hxTil_ker⟩, by simp [σ, smul_eq_mul, hxTil_sum]⟩
    rw [hsurj, finrank_top, Module.finrank_self, add_comm] at hσ; exact hσ
  have hxTil_ne : (⟨xTil, hxTil_ker⟩ : K) ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun z : K ↦ ∑ j : μ, (z : μ → ℝ) j) h0
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, Finset.sum_const_zero] at h
    linarith [hxTil_sum]
  have hK_pos : 1 ≤ Module.finrank ℝ K :=
    Module.finrank_pos_iff.mpr ⟨⟨⟨xTil, hxTil_ker⟩, 0, hxTil_ne⟩⟩
  have hint : intrinsicInterior ℝ (diophantineSlice Φ) =
      {x ∈ diophantineSlice Φ | ∀ j, 0 < x j} := by
    ext x; rw [TauCeti.mem_intrinsicInterior_iff_eventually]; constructor
    · rintro ⟨hx_aff, hx_ev⟩
      have hx_mem : x ∈ diophantineSlice Φ := hx_ev.self_of_nhds hx_aff
      refine ⟨hx_mem, fun j ↦ ?_⟩; by_contra hnj
      have hxj0 : x j = 0 := le_antisymm (not_lt.mp hnj) (hx_mem.1 j)
      have hv_dir : x - xTil ∈ (affineSpan ℝ (diophantineSlice Φ)).direction := by
        rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ hx_mem hxTil_mem
      have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior
        (TauCeti.mem_intrinsicInterior_iff_eventually.mpr ⟨hx_aff, hx_ev⟩) hv_dir
      obtain ⟨ε, hε_mem, hε_pos⟩ :=
        ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
      have hneg := hε_mem.1 j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hxj0, zero_sub,
        zero_add] at hneg
      exact not_le.mpr (mul_pos (mem_Ioi.mp hε_pos) (hxTil_pos j)) (by linarith)
    · rintro ⟨hx_mem, hx_pos⟩; refine ⟨subset_affineSpan ℝ _ hx_mem, ?_⟩
      have hU : IsOpen (Set.pi Set.univ fun _ : μ ↦ Set.Ioi (0 : ℝ)) :=
        isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
      filter_upwards [hU.mem_nhds fun j _ ↦ hx_pos j] with y hyU hyAff
      have hy_dir : y - xTil ∈ (affineSpan ℝ (diophantineSlice Φ)).direction :=
        AffineSubspace.vsub_mem_direction hyAff (subset_affineSpan ℝ _ hxTil_mem)
      rw [direction_affineSpan, hvspan, hmem_W] at hy_dir
      refine ⟨fun j ↦ (hyU j (Set.mem_univ j)).le,
        by rw [Matrix.mulVec_sub, sub_eq_zero, hxTil_ker] at hy_dir; exact hy_dir.1, ?_⟩
      have hsum := hy_dir.2
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, hxTil_sum, sub_eq_zero] at hsum; exact hsum
  exact ⟨Convex.isPolytope_iff.mpr ⟨V, hV_eq.symm⟩, ⟨xTil, hxTil_mem⟩,
    extremePoints_subset_ratPoints_of_isRationalPolyhedron hrat, by rw [hvspan]; omega, hint⟩

/-- **Joint half-open simplicial cone partition**: for a full-row-rank integer matrix
$\Phi \in \mathbb{Z}^{\rho \times \mu}$ ($\mu$ nonempty) with
$\mathcal{S}_{> 0}(\Phi) \neq \emptyset$, there exist $m > 0$, $r = |\mu| - |\rho|$, linearly
independent ray families $v_k : \mathrm{Fin}\,r \to (\mathbb{N}^\mu \setminus \{0\}) \cap
\mathcal{S}_{\ge 0}(\Phi)$, and strict face sets $S_k \subseteq \mathrm{Fin}\,r$ such that
$\{\mathcal{C}(v_k, S_k)\}$ partitions $\mathcal{S}_{\ge 0}(\Phi)$ and
$\{\mathcal{C}(v_k, S_k^c)\}$ partitions $\mathcal{S}_{> 0}(\Phi)$. -/
theorem exists_diophantine_cone_decomp {ρ μ : Type*} [Fintype ρ] [Fintype μ] [Nonempty μ]
    (Φ : Matrix ρ μ ℤ) (hrank : (Φ.map (Int.cast : ℤ → ℝ)).rank = Fintype.card ρ)
    (hpos : (diophantinePosSet Φ).Nonempty) :
    ∃ (m r : ℕ) (v : Fin m → Fin r → (μ → ℕ)) (S : Fin m → Finset (Fin r)),
      0 < m ∧ r = Fintype.card μ - Fintype.card ρ ∧
      (∀ k a, v k a ∈ diophantineNSet Φ ∧ v k a ≠ 0) ∧
      (∀ k, LinearIndependent ℝ (fun a (j : μ) ↦ (v k a j : ℝ))) ∧
      (∀ k, halfOpenIntCone (v k) (S k) ⊆ diophantineNSet Φ) ∧
      (∀ α ∈ diophantineNSet Φ, ∃! k, α ∈ halfOpenIntCone (v k) (S k)) ∧
      (∀ k, halfOpenIntCone (v k) (S k)ᶜ ⊆ diophantinePosSet Φ) ∧
      (∀ α ∈ diophantinePosSet Φ, ∃! k, α ∈ halfOpenIntCone (v k) (S k)ᶜ) := by
  classical
  obtain ⟨hpoly, hne, hext, hdim, hint⟩ := diophantineSlice_props Φ hrank hpos
  obtain ⟨m, s, S, hmpos, hsind, hsext, hSne, hSuniq, hcov_P, hdisj_P, hcov_int, hdisj_int⟩ :=
    Convex.exists_halfOpenSimplex_decomp hpoly hne
  let r : ℕ := Module.finrank ℝ (vectorSpan ℝ (diophantineSlice Φ)) + 1
  have hs_mem (k : Fin m) (a : Fin r) : s k a ∈ diophantineSlice Φ :=
    extremePoints_subset (hsext k (Set.mem_range_self a))
  choose q hq using fun k a ↦ hext (hsext k (Set.mem_range_self a))
  let N : Fin m → Fin r → ℕ := fun k a ↦ ∏ j : μ, (q k a j).den
  have hN_pos (k : Fin m) (a : Fin r) : 0 < N k a := Finset.prod_pos fun j _ ↦ (q k a j).pos
  let v : Fin m → Fin r → (μ → ℕ) := fun k a j ↦
    (q k a j).num.toNat * ∏ j' ∈ Finset.univ.erase j, (q k a j').den
  have hv_cast (k : Fin m) (a : Fin r) : (fun j ↦ (v k a j : ℝ)) = (N k a : ℝ) • s k a := by
    ext j
    have hnn : 0 ≤ (q k a j).num :=
      Rat.num_nonneg.mpr <| by exact_mod_cast (hq k a j).symm ▸ (hs_mem k a).1 j
    have hnum : ((q k a j).num.toNat : ℝ) = ((q k a j).den : ℝ) * s k a j := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn, ← hq k a j]
      exact_mod_cast (Rat.mul_den_eq_num (q k a j)).symm.trans (mul_comm _ _)
    simp only [v, N, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_prod, hnum]
    rw [mul_assoc, mul_comm (s k a j), ← mul_assoc,
      Finset.mul_prod_erase Finset.univ (fun j' ↦ ((q k a j').den : ℝ)) (Finset.mem_univ j)]
  have hv_mem (k : Fin m) (a : Fin r) : v k a ∈ diophantineNSet Φ :=
    mem_diophantineNSet_iff_real.mpr <| by
      rw [hv_cast, Matrix.mulVec_smul, (hs_mem k a).2.1, smul_zero]
  have hv_ne (k : Fin m) (a : Fin r) : v k a ≠ 0 := fun h0 ↦ by
    have hsum : ∑ j, (v k a j : ℝ) = (N k a : ℝ) := by
      simpa [← Finset.mul_sum, (hs_mem k a).2.2] using
        congrArg (fun f : μ → ℝ ↦ ∑ j, f j) (hv_cast k a)
    simp [h0] at hsum; exact (Nat.cast_pos.mpr (hN_pos k a)).ne' hsum.symm
  have hv_lin (k : Fin m) : LinearIndependent ℝ (fun a (j : μ) ↦ (v k a j : ℝ)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc a
    have hsum0 : ∑ b, c b * (N k b : ℝ) = 0 := by
      have htot := congrArg (fun f : μ → ℝ ↦ ∑ j, f j) hc
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hv_cast, Pi.zero_apply,
        Finset.sum_const_zero] at htot
      rw [Finset.sum_comm] at htot
      simpa [← Finset.mul_sum, (hs_mem k _).2.2, mul_assoc] using htot
    have hzero := (affineIndependent_iff.mp (hsind k)) Finset.univ (fun b ↦ c b * (N k b : ℝ))
      hsum0 (by simpa [hv_cast, smul_smul] using hc) a (Finset.mem_univ a)
    exact (mul_eq_zero.mp hzero).resolve_right (Nat.cast_pos.mpr (hN_pos k a)).ne'
  have hzero_cone (k : Fin m) (T : Finset (Fin r)) :
      (0 : μ → ℕ) ∈ halfOpenIntCone (v k) T ↔ T = ∅ := by
    refine ⟨fun ⟨c, hc, hsum⟩ ↦ Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_,
      fun hT ↦ ⟨0, fun a ↦ by simp [hT], by ext j; simp⟩⟩
    have hc0 := Fintype.linearIndependent_iff.mp (hv_lin k) c
      (by ext j; simpa using congrArg (· j) hsum) a
    have hpos_a := hc a; simp only [ha, ↓reduceIte, hc0, lt_self_iff_false] at hpos_a
  have hL_pos {α : μ → ℕ} (hα : α ≠ 0) : 0 < ∑ j, (α j : ℝ) := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hα
    exact Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj₀)⟩
  have hcone_iff (k : Fin m) (T : Finset (Fin r)) {α : μ → ℕ} (hα : α ≠ 0) :
      α ∈ halfOpenIntCone (v k) T ↔
        ((∑ j, (α j : ℝ))⁻¹ • castNatVec α) ∈ Convex.halfOpenSimplex (s k) T := by
    let L : ℝ := ∑ j, (α j : ℝ); have hL : 0 < L := hL_pos hα
    rw [Convex.mem_halfOpenSimplex_iff]
    constructor
    · rintro ⟨c, hc, hsum⟩
      have hw1 : ∑ a, L⁻¹ * (c a * (N k a : ℝ)) = 1 := by
        have htot := congrArg (fun f : μ → ℝ ↦ ∑ j, f j) hsum
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hv_cast] at htot
        rw [Finset.sum_comm] at htot
        have htot' : ∑ a, c a * (N k a : ℝ) = L := by
          simpa [L, ← Finset.mul_sum, (hs_mem k _).2.2, mul_assoc] using htot
        rw [← Finset.mul_sum, htot', inv_mul_cancel₀ hL.ne']
      refine ⟨fun a ↦ L⁻¹ * (c a * (N k a : ℝ)), hw1, fun a ↦ ?_, ?_⟩
      · have ha := hc a; have hN : (0 : ℝ) < N k a := Nat.cast_pos.mpr (hN_pos k a)
        split_ifs at ha ⊢
        · positivity
        · exact mul_nonneg (inv_nonneg.mpr hL.le) (mul_nonneg ha hN.le)
      · rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw1]
        ext j; have hj := congrArg (· j) hsum
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hv_cast] at hj
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hj, L, castNatVec]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    · rintro ⟨w, hw1, hwpos, hcomb⟩
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw1] at hcomb
      refine ⟨fun a ↦ L * w a * (N k a : ℝ)⁻¹, fun a ↦ ?_, ?_⟩
      · have ha := hwpos a; have hN : (0 : ℝ) < N k a := Nat.cast_pos.mpr (hN_pos k a)
        split_ifs at ha ⊢
        · positivity
        · exact mul_nonneg (mul_nonneg hL.le ha) (inv_nonneg.mpr hN.le)
      · ext j; have hj := congrArg (· j) hcomb
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hv_cast] at hj ⊢
        change ∑ x, w x * s k x j = L⁻¹ * castNatVec α j at hj
        change ∑ x, L * w x * (N k x : ℝ)⁻¹ * (N k x * s k x j) = (α j : ℝ)
        rw [show (α j : ℝ) = L * (L⁻¹ * castNatVec α j) by
          change (α j : ℝ) = L * (L⁻¹ * (α j : ℝ))
          rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul], ← hj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hN : (N k a : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hN_pos k a)).ne'; field_simp
  have hN_sub (k : Fin m) : halfOpenIntCone (v k) (S k) ⊆ diophantineNSet Φ := by
    rintro α ⟨c, _, hsum⟩; rw [mem_diophantineNSet_iff_real, ← hsum, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun a _ ↦ by
      rw [Matrix.mulVec_smul, mem_diophantineNSet_iff_real.mp (hv_mem k a), smul_zero]
  have hslice {α : μ → ℕ} (hαN : α ∈ diophantineNSet Φ) (hα : α ≠ 0) :
      ((∑ j, (α j : ℝ))⁻¹ • castNatVec α) ∈ diophantineSlice Φ :=
    ⟨fun j ↦ mul_nonneg (inv_nonneg.mpr (hL_pos hα).le) (Nat.cast_nonneg _),
      by rw [show castNatVec α = fun j ↦ (α j : ℝ) from rfl, Matrix.mulVec_smul,
        mem_diophantineNSet_iff_real.mp hαN, smul_zero],
      by simp only [Pi.smul_apply, smul_eq_mul, castNatVec, ← Finset.mul_sum]
         exact inv_mul_cancel₀ (hL_pos hα).ne'⟩
  have hN_cov (α : μ → ℕ) (hαN : α ∈ diophantineNSet Φ) :
      ∃! k, α ∈ halfOpenIntCone (v k) (S k) := by
    by_cases hα : α = 0
    · subst hα; obtain ⟨k₀, hk₀, huniq⟩ := hSuniq
      exact ⟨k₀, (hzero_cone k₀ (S k₀)).mpr hk₀, fun k hk ↦ huniq k ((hzero_cone k (S k)).mp hk)⟩
    · have hx := hslice hαN hα; rw [hcov_P, Set.mem_iUnion] at hx; obtain ⟨k₀, hk₀⟩ := hx
      exact ⟨k₀, (hcone_iff k₀ (S k₀) hα).mpr hk₀, fun k hk ↦ by_contra fun hne ↦
        Set.disjoint_left.mp (hdisj_P (Set.mem_univ k) (Set.mem_univ k₀) hne)
          ((hcone_iff k (S k) hα).mp hk) hk₀⟩
  have hPos_sub (k : Fin m) : halfOpenIntCone (v k) (S k)ᶜ ⊆ diophantinePosSet Φ := by
    intro α hα
    have hα_ne : α ≠ 0 := fun h0 ↦
      hSne k (compl_inj_iff.mp (by simpa using (hzero_cone k (S k)ᶜ).mp (h0 ▸ hα)))
    have hx : ((∑ j, (α j : ℝ))⁻¹ • castNatVec α) ∈ intrinsicInterior ℝ (diophantineSlice Φ) := by
      rw [hcov_int, Set.mem_iUnion]; exact ⟨k, (hcone_iff k (S k)ᶜ hα_ne).mp hα⟩
    rw [hint] at hx; have hL := hL_pos hα_ne
    exact ⟨fun j ↦ Nat.cast_pos.mp ((pos_iff_pos_of_mul_pos (hx.2 j)).mp (inv_pos.mpr hL)),
      mem_diophantineNSet_iff_real.mpr ((smul_eq_zero.mp (by
        have h0 := hx.1.2.1; rwa [Matrix.mulVec_smul] at h0)).resolve_left (inv_ne_zero hL.ne'))⟩
  have hPos_cov (α : μ → ℕ) (hαP : α ∈ diophantinePosSet Φ) :
      ∃! k, α ∈ halfOpenIntCone (v k) (S k)ᶜ := by
    obtain ⟨j₀⟩ := ‹Nonempty μ›
    have hα_ne : α ≠ 0 := fun h0 ↦ by simpa [h0] using hαP.1 j₀
    have hx : ((∑ j, (α j : ℝ))⁻¹ • castNatVec α) ∈ intrinsicInterior ℝ (diophantineSlice Φ) := by
      rw [hint]; exact ⟨hslice hαP.2 hα_ne, fun j ↦
        mul_pos (inv_pos.mpr (hL_pos hα_ne)) (Nat.cast_pos.mpr (hαP.1 j))⟩
    rw [hcov_int, Set.mem_iUnion] at hx; obtain ⟨k₀, hk₀⟩ := hx
    exact ⟨k₀, (hcone_iff k₀ (S k₀)ᶜ hα_ne).mpr hk₀, fun k hk ↦ by_contra fun hne ↦
      Set.disjoint_left.mp (hdisj_int (Set.mem_univ k) (Set.mem_univ k₀) hne)
        ((hcone_iff k (S k)ᶜ hα_ne).mp hk) hk₀⟩
  exact ⟨m, r, v, S, hmpos, hdim, fun k a ↦ ⟨hv_mem k a, hv_ne k a⟩, hv_lin,
    hN_sub, hN_cov, hPos_sub, hPos_cov⟩

end ConeDecomp

end LatticePolytope
