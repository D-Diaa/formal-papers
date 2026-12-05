module

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.RealPolyhedra

import PaperLib.Optimization.Convex.FenchelRockafellar
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Geoffrion's Lagrangian Relaxation Duality Theorem

Formalization of A. M. Geoffrion's Lagrangian relaxation duality theorem in finite-dimensional real
coordinate spaces `n → ℝ` under standard Lean axioms. For coupling inequalities `A *ᵥ x ≤ b`,
objective `c ⬝ᵥ x`, and a general nonconvex set `X : Set (n → ℝ)`, dualizing `A *ᵥ x ≤ b` yields
`PaperLib.Optimization.lagrangianDualFun A b c X lam` and its supremum
`PaperLib.Optimization.lagrangianDualOptVal A b c X` over `0 ≤ lam`, equated to
`PaperLib.Optimization.convexifiedPrimalOptVal A b c X` over
`PaperLib.Optimization.convexifiedPrimalSet A b X`:

1. **Convex-hull invariance & weak duality**: attainment on compact `X`, invariance under
   `convexHull ℝ X`, weak duality, and compactness/attainment of `convexifiedPrimalSet A b X`.
2. **Compact zero duality gap & Slater attainment**: strict hyperplane separation proves
   `lagrangianDualOptVal A b c X = convexifiedPrimalOptVal A b c X` without Slater's condition;
   Uzawa–Slater saddle-point theory gives dual attainment under strict feasibility.
3. **Polyhedral convex hull & unconditional MILP attainment**: bounded finite unions of real
   polyhedra—including bounded mixed-integer polyhedra—have polyhedral convex hulls, yielding
   attained strong duality via affine Farkas duality without Slater's condition.
4. **Supporting hyperplanes & `Fin 2` witnesses**: Lagrangian cuts support `convexHull ℝ X` at `X`,
   and explicit `Fin 2` witnesses show strict MILP improvement over LP relaxation and compact
   non-attainment without Slater's condition.

## Main definitions

- `PaperLib.Optimization.lagrangianDualFun`: Lagrangian dual function
  `lam ↦ sInf ((fun x ↦ c ⬝ᵥ x + lam ⬝ᵥ (A *ᵥ x - b)) '' X)`.
- `PaperLib.Optimization.convexifiedPrimalSet`: convexified primal feasible set
  `{x ∈ convexHull ℝ X | A *ᵥ x ≤ b}`.
- `PaperLib.Optimization.convexifiedPrimalOptVal`: convexified primal optimal value
  `sInf ((c ⬝ᵥ ·) '' convexifiedPrimalSet A b X)`.
- `PaperLib.Optimization.lagrangianDualOptVal`: Lagrangian dual optimal value
  `sSup (lagrangianDualFun A b c X '' {lam : m → ℝ | 0 ≤ lam})`.

## Main results

- **Core API**: `PaperLib.Optimization.lagrangianDualFun_def`,
  `PaperLib.Optimization.lagrangianDualFun_apply`,
  `PaperLib.Optimization.convexifiedPrimalSet_def`,
  `PaperLib.Optimization.mem_convexifiedPrimalSet_iff`,
  `PaperLib.Optimization.convexifiedPrimalOptVal_def`,
  `PaperLib.Optimization.convexifiedPrimalOptVal_apply`,
  `PaperLib.Optimization.lagrangianDualOptVal_def`,
  `PaperLib.Optimization.lagrangianDualOptVal_apply`.
- **Convex-hull invariance & weak duality**:
  `PaperLib.Optimization.exists_isMinOn_lagrangian_of_isCompact`,
  `PaperLib.Optimization.lagrangianDualFun_le_of_mem_convexHull`,
  `PaperLib.Optimization.lagrangianDualFun_eq_convexHull`,
  `PaperLib.Optimization.lagrangianDualFun_le_of_mem_convexifiedPrimalSet`,
  `PaperLib.Optimization.lagrangianDualFun_le_convexifiedPrimalOptVal`,
  `PaperLib.Optimization.lagrangianDualOptVal_le_convexifiedPrimalOptVal`,
  `PaperLib.Optimization.isCompact_convexifiedPrimalSet`,
  `PaperLib.Optimization.exists_isMinOn_convexifiedPrimalSet`.
- **Strong duality & Slater attainment**:
  `PaperLib.Optimization.geoffrion_lagrangian_duality_compact`,
  `PaperLib.Optimization.geoffrion_dual_attainment_of_slater`.
- **Polyhedral convex hull & MILP attainment** (`PaperLib.Optimization.*`):
  `exists_halfspacePolyhedron_convexHull_of_isFiniteUnionPolyhedra_of_isBounded`,
  `isFiniteUnionPolyhedra_halfspacePolyhedron_inter_mixedIntPoints_of_isBounded`,
  `geoffrion_lagrangian_duality_polyhedral`, `geoffrion_lagrangian_duality_milp`.
- **Supporting hyperplanes & `Fin 2` witnesses**:
  `PaperLib.Optimization.lagrangianCut_supporting_hyperplane`,
  `PaperLib.Optimization.exists_geoffrion_milp_witness_fin2`,
  `PaperLib.Optimization.exists_geoffrion_compact_nonattainment_witness_fin2`.

## References

- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970.
  DOI: `10.1515/9781400873173`.
- A. M. Geoffrion, *Lagrangean relaxation for integer programming*, Mathematical Programming
  Studies 2 (1974), 82–114. DOI: `10.1007/bfb0120690`.
- M. L. Fisher, *The Lagrangian Relaxation Method for Solving Integer Programming Problems*,
  Management Science 27 (1981), 1–18. DOI: `10.1287/mnsc.27.1.1`.
- G. Nemhauser and L. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988.
  DOI: `10.1002/9781118627372`.
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in Mathematics,
  Springer, 2014. DOI: `10.1007/978-3-319-11008-0`.
-/

public section

open scoped Matrix Pointwise
open Optimization
  (IsFiniteUnionPolyhedra isFiniteUnionPolyhedra_iff isFiniteUnionPolyhedra_of_finite_iUnion
    exists_finset_conv_add_recession_of_halfspacePolyhedron
    exists_halfspacePolyhedron_of_conv_add_cone)

namespace PaperLib.Optimization

/-! ### 1. Core definitions -/

section Defs

variable {m n : Type*}

/-- Lagrangian dual function `lam ↦ sInf ((fun x ↦ c ⬝ᵥ x + lam ⬝ᵥ (A *ᵥ x - b)) '' X)`
obtained by dualizing `A *ᵥ x ≤ b` over `X : Set (n → ℝ)`. -/
noncomputable def lagrangianDualFun [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (X : Set (n → ℝ)) (lam : m → ℝ) : ℝ :=
  sInf ((fun x ↦ c ⬝ᵥ x + lam ⬝ᵥ (A *ᵥ x - b)) '' X)

theorem lagrangianDualFun_def [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (X : Set (n → ℝ)) :
    lagrangianDualFun A b c X =
      fun lam ↦ sInf ((fun x ↦ c ⬝ᵥ x + lam ⬝ᵥ (A *ᵥ x - b)) '' X) := by rfl

@[simp, grind =] theorem lagrangianDualFun_apply [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (X : Set (n → ℝ)) (lam : m → ℝ) :
    lagrangianDualFun A b c X lam =
      sInf ((fun x ↦ c ⬝ᵥ x + lam ⬝ᵥ (A *ᵥ x - b)) '' X) := by rfl

/-- Convexified primal feasible set `{x ∈ convexHull ℝ X | A *ᵥ x ≤ b}`. -/
def convexifiedPrimalSet [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (X : Set (n → ℝ)) : Set (n → ℝ) :=
  {x ∈ convexHull ℝ X | A *ᵥ x ≤ b}

theorem convexifiedPrimalSet_def [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (X : Set (n → ℝ)) :
    convexifiedPrimalSet A b X = {x ∈ convexHull ℝ X | A *ᵥ x ≤ b} := by rfl

@[simp, grind =] theorem mem_convexifiedPrimalSet_iff [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {X : Set (n → ℝ)} {x : n → ℝ} :
    x ∈ convexifiedPrimalSet A b X ↔ x ∈ convexHull ℝ X ∧ A *ᵥ x ≤ b := by rfl

/-- Optimal value `sInf ((c ⬝ᵥ ·) '' convexifiedPrimalSet A b X)` of the convexified primal. -/
noncomputable def convexifiedPrimalOptVal [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (X : Set (n → ℝ)) : ℝ :=
  sInf ((c ⬝ᵥ ·) '' convexifiedPrimalSet A b X)

theorem convexifiedPrimalOptVal_def [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) :
    convexifiedPrimalOptVal A b c =
      fun X ↦ sInf ((c ⬝ᵥ ·) '' convexifiedPrimalSet A b X) := by rfl

@[simp, grind =] theorem convexifiedPrimalOptVal_apply [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (X : Set (n → ℝ)) :
    convexifiedPrimalOptVal A b c X =
      sInf ((c ⬝ᵥ ·) '' convexifiedPrimalSet A b X) := by rfl

/-- Optimal value `sSup (lagrangianDualFun A b c X '' {lam | 0 ≤ lam})` of the Lagrangian dual. -/
noncomputable def lagrangianDualOptVal [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (X : Set (n → ℝ)) : ℝ :=
  sSup (lagrangianDualFun A b c X '' {lam : m → ℝ | 0 ≤ lam})

theorem lagrangianDualOptVal_def [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) :
    lagrangianDualOptVal A b c =
      fun X ↦ sSup (lagrangianDualFun A b c X '' {lam : m → ℝ | 0 ≤ lam}) := by rfl

@[simp, grind =] theorem lagrangianDualOptVal_apply [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (X : Set (n → ℝ)) :
    lagrangianDualOptVal A b c X =
      sSup (lagrangianDualFun A b c X '' {lam : m → ℝ | 0 ≤ lam}) := by rfl

end Defs

/-! ### 2. Continuity helpers, convex-hull invariance, and weak duality -/

private lemma continuous_dotProduct_left {n : Type*} [Fintype n] (c : n → ℝ) :
    Continuous (fun x : n → ℝ ↦ c ⬝ᵥ x) :=
  LinearMap.continuous_of_finiteDimensional
    ({ toFun := (c ⬝ᵥ ·), map_add' := dotProduct_add c,
       map_smul' := fun (r : ℝ) x ↦ by simp [dotProduct_smul] } : (n → ℝ) →ₗ[ℝ] ℝ)

private lemma continuous_mulVec_left {m n : Type*} [Fintype n] (A : Matrix m n ℝ) :
    Continuous (fun x : n → ℝ ↦ A *ᵥ x) :=
  A.mulVecLin.continuous_of_finiteDimensional

private lemma continuous_lagrangian_obj {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (lam : m → ℝ) :
    Continuous (fun x : n → ℝ ↦ c ⬝ᵥ x + lam ⬝ᵥ (A *ᵥ x - b)) :=
  (continuous_dotProduct_left c).add <|
    (continuous_dotProduct_left lam).comp ((continuous_mulVec_left A).sub continuous_const)

private lemma mulVec_sub_convex_comb {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (x y : n → ℝ) {α β : ℝ} (hsum : α + β = 1) :
    A *ᵥ (α • x + β • y) - b = α • (A *ᵥ x - b) + β • (A *ᵥ y - b) := by
  ext i
  have hmul : (A *ᵥ (α • x + β • y)) i = α * (A *ᵥ x) i + β * (A *ᵥ y) i := by
    simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hmul]
  linear_combination b i * hsum

private lemma lagrangian_obj_convex_comb {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (lam : m → ℝ)
    (x y : n → ℝ) {α β : ℝ} (hsum : α + β = 1) :
    c ⬝ᵥ (α • x + β • y) + lam ⬝ᵥ (A *ᵥ (α • x + β • y) - b) =
      α * (c ⬝ᵥ x + lam ⬝ᵥ (A *ᵥ x - b)) + β * (c ⬝ᵥ y + lam ⬝ᵥ (A *ᵥ y - b)) := by
  rw [mulVec_sub_convex_comb A b x y hsum]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring

private lemma dotProduct_nonpos_of_nonneg_of_nonpos {m : Type*} [Fintype m]
    {u v : m → ℝ} (hu : 0 ≤ u) (hv : v ≤ 0) : u ⬝ᵥ v ≤ 0 :=
  Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hu i) (hv i)

section ConvexHullAndWeakDuality

variable {m n : Type*}

/-- For nonempty compact `X : Set (n → ℝ)`, the Lagrangian relaxation subproblem
`x ↦ c ⬝ᵥ x + lam ⬝ᵥ (A *ᵥ x - b)` attains `lagrangianDualFun A b c X lam` at some `x ∈ X`. -/
theorem exists_isMinOn_lagrangian_of_isCompact [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {X : Set (n → ℝ)} {lam : m → ℝ}
    (hX_ne : X.Nonempty) (hX : IsCompact X) :
    ∃ x ∈ X,
      IsMinOn (fun x ↦ c ⬝ᵥ x + lam ⬝ᵥ (A *ᵥ x - b)) X x ∧
      lagrangianDualFun A b c X lam = c ⬝ᵥ x + lam ⬝ᵥ (A *ᵥ x - b) := by
  obtain ⟨x, hxX, hmin⟩ :=
    hX.exists_isMinOn hX_ne (continuous_lagrangian_obj A b c lam).continuousOn
  refine ⟨x, hxX, hmin, ?_⟩
  rw [lagrangianDualFun_apply]
  exact IsLeast.csInf_eq ⟨⟨x, hxX, rfl⟩, by rintro _ ⟨y, hyX, rfl⟩; exact hmin hyX⟩

/-- For compact `X : Set (n → ℝ)` and `x ∈ convexHull ℝ X`, `lagrangianDualFun A b c X lam`
bounds `c ⬝ᵥ x + lam ⬝ᵥ (A *ᵥ x - b)` from below. -/
theorem lagrangianDualFun_le_of_mem_convexHull [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {X : Set (n → ℝ)} {lam : m → ℝ}
    (hX : IsCompact X) {x : n → ℝ} (hx : x ∈ convexHull ℝ X) :
    lagrangianDualFun A b c X lam ≤ c ⬝ᵥ x + lam ⬝ᵥ (A *ᵥ x - b) := by
  have hbdd : BddBelow ((fun y ↦ c ⬝ᵥ y + lam ⬝ᵥ (A *ᵥ y - b)) '' X) :=
    (hX.image (continuous_lagrangian_obj A b c lam)).bddBelow
  let S : Set (n → ℝ) := {y | lagrangianDualFun A b c X lam ≤ c ⬝ᵥ y + lam ⬝ᵥ (A *ᵥ y - b)}
  refine convexHull_min (s := X) (t := S) (fun y hy ↦ csInf_le hbdd ⟨y, hy, rfl⟩)
    (fun y₁ hy₁ y₂ hy₂ α β hα hβ hsum ↦ ?_) hx
  change lagrangianDualFun A b c X lam ≤
    c ⬝ᵥ (α • y₁ + β • y₂) + lam ⬝ᵥ (A *ᵥ (α • y₁ + β • y₂) - b)
  rw [lagrangian_obj_convex_comb A b c lam y₁ y₂ hsum]
  have hy₁' : lagrangianDualFun A b c X lam ≤ c ⬝ᵥ y₁ + lam ⬝ᵥ (A *ᵥ y₁ - b) := hy₁
  have hy₂' : lagrangianDualFun A b c X lam ≤ c ⬝ᵥ y₂ + lam ⬝ᵥ (A *ᵥ y₂ - b) := hy₂
  have hsplit : lagrangianDualFun A b c X lam =
      α * lagrangianDualFun A b c X lam + β * lagrangianDualFun A b c X lam := by
    linear_combination -lagrangianDualFun A b c X lam * hsum
  linarith [mul_le_mul_of_nonneg_left hy₁' hα, mul_le_mul_of_nonneg_left hy₂' hβ]

/-- **Convex-hull invariance of the Lagrangian dual function**: for nonempty compact `X`,
replacing `X` by `convexHull ℝ X` leaves `lagrangianDualFun A b c X lam` unchanged. -/
theorem lagrangianDualFun_eq_convexHull [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {X : Set (n → ℝ)} {lam : m → ℝ}
    (hX_ne : X.Nonempty) (hX : IsCompact X) :
    lagrangianDualFun A b c X lam = lagrangianDualFun A b c (convexHull ℝ X) lam := by
  refine le_antisymm ?_ ?_
  · rw [lagrangianDualFun_apply]
    exact le_csInf (hX_ne.convexHull.image _)
      (by rintro _ ⟨x, hx, rfl⟩; exact lagrangianDualFun_le_of_mem_convexHull hX hx)
  · rw [lagrangianDualFun_apply, lagrangianDualFun_apply]
    have hbdd : BddBelow ((fun x ↦ c ⬝ᵥ x + lam ⬝ᵥ (A *ᵥ x - b)) '' convexHull ℝ X) :=
      ⟨lagrangianDualFun A b c X lam, by
        rintro _ ⟨x, hx, rfl⟩; exact lagrangianDualFun_le_of_mem_convexHull hX hx⟩
    exact csInf_le_csInf hbdd (hX_ne.image _) (Set.image_mono (subset_convexHull ℝ X))

/-- Pointwise weak duality: for compact `X`, `0 ≤ lam`, and `x ∈ convexifiedPrimalSet A b X`,
`lagrangianDualFun A b c X lam ≤ c ⬝ᵥ x`. -/
theorem lagrangianDualFun_le_of_mem_convexifiedPrimalSet [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {X : Set (n → ℝ)} {lam : m → ℝ}
    (hX : IsCompact X) (hlam : 0 ≤ lam) {x : n → ℝ} (hx : x ∈ convexifiedPrimalSet A b X) :
    lagrangianDualFun A b c X lam ≤ c ⬝ᵥ x := by
  have h1 := lagrangianDualFun_le_of_mem_convexHull (A := A) (b := b) (c := c) (lam := lam) hX hx.1
  have h2 := dotProduct_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.2 hx.2)
  linarith

/-- Weak duality at `0 ≤ lam`: when `X` is compact and `convexifiedPrimalSet A b X` is nonempty,
`lagrangianDualFun A b c X lam ≤ convexifiedPrimalOptVal A b c X`. -/
theorem lagrangianDualFun_le_convexifiedPrimalOptVal [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {X : Set (n → ℝ)} {lam : m → ℝ}
    (hX : IsCompact X) (hne : (convexifiedPrimalSet A b X).Nonempty) (hlam : 0 ≤ lam) :
    lagrangianDualFun A b c X lam ≤ convexifiedPrimalOptVal A b c X := by
  rw [convexifiedPrimalOptVal_apply]
  exact le_csInf (hne.image _)
    (by rintro _ ⟨x, hx, rfl⟩; exact lagrangianDualFun_le_of_mem_convexifiedPrimalSet hX hlam hx)

/-- **Weak Lagrangian duality**: for compact `X` with nonempty convexified primal feasible set,
`lagrangianDualOptVal A b c X ≤ convexifiedPrimalOptVal A b c X`. -/
theorem lagrangianDualOptVal_le_convexifiedPrimalOptVal [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {X : Set (n → ℝ)}
    (hX : IsCompact X) (hne : (convexifiedPrimalSet A b X).Nonempty) :
    lagrangianDualOptVal A b c X ≤ convexifiedPrimalOptVal A b c X := by
  rw [lagrangianDualOptVal_apply]
  have hne_lam : ({lam : m → ℝ | 0 ≤ lam}).Nonempty := ⟨0, show (0 : m → ℝ) ≤ 0 from le_rfl⟩
  exact csSup_le (hne_lam.image _)
    (by rintro _ ⟨lam, hlam, rfl⟩; exact lagrangianDualFun_le_convexifiedPrimalOptVal hX hne hlam)

/-- Compactness of `convexifiedPrimalSet A b X` whenever `X` is compact. -/
theorem isCompact_convexifiedPrimalSet [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {X : Set (n → ℝ)} (hX : IsCompact X) :
    IsCompact (convexifiedPrimalSet A b X) := by
  have heq : convexifiedPrimalSet A b X = convexHull ℝ X ∩ A.halfspacePolyhedron b := by
    ext x; simp [Matrix.mem_halfspacePolyhedron_iff]
  exact heq ▸ hX.convexHull.inter_right (Matrix.isClosed_halfspacePolyhedron A b)

/-- Primal attainment for the convexified problem: when `X` is compact and
`convexifiedPrimalSet A b X` is nonempty, `c ⬝ᵥ ·` attains `convexifiedPrimalOptVal A b c X`. -/
theorem exists_isMinOn_convexifiedPrimalSet [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {X : Set (n → ℝ)}
    (hX : IsCompact X) (hne : (convexifiedPrimalSet A b X).Nonempty) :
    ∃ xStar ∈ convexifiedPrimalSet A b X,
      IsMinOn (c ⬝ᵥ ·) (convexifiedPrimalSet A b X) xStar ∧
      c ⬝ᵥ xStar = convexifiedPrimalOptVal A b c X := by
  obtain ⟨xStar, hxStar, hmin⟩ :=
    (isCompact_convexifiedPrimalSet hX).exists_isMinOn hne
      (continuous_dotProduct_left c).continuousOn
  refine ⟨xStar, hxStar, hmin, ?_⟩
  rw [convexifiedPrimalOptVal_apply]; symm
  exact IsLeast.csInf_eq ⟨⟨xStar, hxStar, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩

end ConvexHullAndWeakDuality

/-! ### 3. Compact Geoffrion strong duality (without Slater's condition) and Slater attainment -/

private lemma strongDual_prod_apply {m : Type*} [Fintype m] [DecidableEq m]
    (f : StrongDual ℝ ((m → ℝ) × ℝ)) (y : m → ℝ) (t : ℝ) :
    f (y, t) = (∑ i : m, f (Pi.single i 1, 0) * y i) + f (0, 1) * t := by
  have hsplit : (y, t) = (∑ i : m, y i • (Pi.single i (1 : ℝ), (0 : ℝ))) +
      t • ((0 : m → ℝ), (1 : ℝ)) :=
    Prod.ext (funext fun j ↦ by simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply])
      (by simp [Prod.snd_sum])
  conv_lhs => rw [hsplit]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _) (mul_comm _ _)

private lemma nonneg_of_forall_pos_mul_add_lt {a b c : ℝ}
    (h : ∀ t : ℝ, 0 < t → (-a) * t + b < c) : 0 ≤ a := by
  by_contra hlt; push Not at hlt
  set t : ℝ := (|c - b| + 1) / (-a)
  have hmul : (-a) * t = |c - b| + 1 := mul_div_cancel₀ _ (by linarith)
  linarith [h t (div_pos (by positivity) (by linarith)), le_abs_self (c - b)]

section StrongDuality

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Geoffrion's compact Lagrangian duality theorem (without Slater's condition)**: if
`X : Set (n → ℝ)` is compact and `convexifiedPrimalSet A b X` is nonempty, then the Lagrangian
dual supremum equals the convexified primal optimum:
`lagrangianDualOptVal A b c X = convexifiedPrimalOptVal A b c X`. -/
theorem geoffrion_lagrangian_duality_compact
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {X : Set (n → ℝ)}
    (hX : IsCompact X) (hne : (convexifiedPrimalSet A b X).Nonempty) :
    lagrangianDualOptVal A b c X = convexifiedPrimalOptVal A b c X := by
  classical
  refine le_antisymm (lagrangianDualOptVal_le_convexifiedPrimalOptVal hX hne) ?_
  set vStar : ℝ := convexifiedPrimalOptVal A b c X
  have hbdd_dual : BddAbove (lagrangianDualFun A b c X '' {lam : m → ℝ | 0 ≤ lam}) :=
    ⟨vStar, fun _ ⟨lam, hlam, h⟩ ↦
      h ▸ lagrangianDualFun_le_convexifiedPrimalOptVal hX hne hlam⟩
  obtain ⟨xStar, hxStar, hminStar, hvStar_eq⟩ := exists_isMinOn_convexifiedPrimalSet hX hne
  have hX_ne : X.Nonempty := convexHull_nonempty_iff.1 ⟨xStar, hxStar.1⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  suffices ∃ lam : m → ℝ, 0 ≤ lam ∧ vStar - ε ≤ lagrangianDualFun A b c X lam by
    obtain ⟨lam, hlam, hge⟩ := this
    have hle : lagrangianDualFun A b c X lam ≤ lagrangianDualOptVal A b c X := by
      rw [lagrangianDualOptVal_apply]; exact le_csSup hbdd_dual ⟨lam, hlam, rfl⟩
    linarith
  let φ : (n → ℝ) → (m → ℝ) × ℝ := fun x ↦ (A *ᵥ x - b, c ⬝ᵥ x)
  let S₁ : Set ((m → ℝ) × ℝ) := φ '' convexHull ℝ X
  let S₂ : Set ((m → ℝ) × ℝ) := {p : (m → ℝ) × ℝ | p.1 ≤ 0 ∧ p.2 ≤ vStar - ε}
  have hS₁_comp : IsCompact S₁ := hX.convexHull.image
    (((continuous_mulVec_left A).sub continuous_const).prodMk (continuous_dotProduct_left c))
  have hS₁_conv : Convex ℝ S₁ := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ α β hα hβ hsum
    exact ⟨α • x₁ + β • x₂, convex_convexHull ℝ X hx₁ hx₂ hα hβ hsum,
      Prod.ext (mulVec_sub_convex_comb A b x₁ x₂ hsum)
        (by simp [φ, smul_eq_mul, dotProduct_add, dotProduct_smul])⟩
  have hS₂_conv : Convex ℝ S₂ := by
    rintro ⟨u₁, t₁⟩ ⟨hu₁, ht₁⟩ ⟨u₂, t₂⟩ ⟨hu₂, ht₂⟩ α β hα hβ hsum
    refine ⟨fun i ↦ by
      have hu₁' : u₁ i ≤ 0 := hu₁ i; have hu₂' : u₂ i ≤ 0 := hu₂ i
      change α * u₁ i + β * u₂ i ≤ 0; nlinarith, ?_⟩
    have hv : vStar - ε = α * (vStar - ε) + β * (vStar - ε) := by
      linear_combination -(vStar - ε) * hsum
    change α * t₁ + β * t₂ ≤ vStar - ε
    linarith [mul_le_mul_of_nonneg_left ht₁ hα, mul_le_mul_of_nonneg_left ht₂ hβ]
  have hS₂_closed : IsClosed S₂ :=
    (isClosed_le continuous_fst continuous_const).inter
      (isClosed_le continuous_snd continuous_const)
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.2 fun p ⟨x, hx_hull, hpx⟩ hp₂ ↦ by
    subst hpx
    have hmin_x : vStar ≤ c ⬝ᵥ x := by
      rw [show vStar = c ⬝ᵥ xStar from hvStar_eq.symm]; exact hminStar ⟨hx_hull, sub_nonpos.1 hp₂.1⟩
    linarith [hp₂.2]
  obtain ⟨f, u, v, hf₁, huv, hf₂⟩ :=
    geometric_hahn_banach_compact_closed hS₁_conv hS₁_comp hS₂_conv hS₂_closed hdisj
  let μ : m → ℝ := fun i ↦ -f (Pi.single i 1, 0)
  let μ₀ : ℝ := -f (0, 1)
  have hΨ : ∀ y : m → ℝ, ∀ t : ℝ, μ ⬝ᵥ y + μ₀ * t = -f (y, t) := fun y t ↦ by
    rw [strongDual_prod_apply]; simp only [μ, μ₀, dotProduct, neg_mul, Finset.sum_neg_distrib]; ring
  have hΨ₁ : ∀ a ∈ S₁, -u < μ ⬝ᵥ a.1 + μ₀ * a.2 := fun a ha ↦ by rw [hΨ]; linarith [hf₁ a ha]
  have hΨ₂ : ∀ p ∈ S₂, μ ⬝ᵥ p.1 + μ₀ * p.2 < -v := fun p hp ↦ by rw [hΨ]; linarith [hf₂ p hp]
  have hμ₀_nonneg : 0 ≤ μ₀ := nonneg_of_forall_pos_mul_add_lt (b := μ₀ * (vStar - ε)) (c := -v)
    fun t ht ↦ by
      have hlt := hΨ₂ ((0 : m → ℝ), vStar - ε - t) ⟨le_rfl, by linarith⟩
      simp only [dotProduct_zero, zero_add] at hlt; linarith
  have hμ_nonneg : 0 ≤ μ := fun i ↦
    nonneg_of_forall_pos_mul_add_lt (b := μ₀ * (vStar - ε)) (c := -v) fun t ht ↦ by
      have hvec : (-t) • Pi.single i (1 : ℝ) ≤ 0 := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp; linarith
        · simp [Pi.single_eq_of_ne hji]
      have hlt := hΨ₂ ((-t) • Pi.single i (1 : ℝ), vStar - ε) ⟨hvec, le_rfl⟩
      have hdot : μ ⬝ᵥ ((-t) • Pi.single i (1 : ℝ)) = (-μ i) * t := by
        simp only [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]; ring
      rwa [hdot] at hlt
  have h0_lt : μ₀ * (vStar - ε) < -v := by
    simpa [dotProduct_zero] using hΨ₂ ((0 : m → ℝ), vStar - ε) ⟨le_rfl, le_rfl⟩
  have hμ₀_pos : 0 < μ₀ := lt_of_le_of_ne hμ₀_nonneg fun hzero ↦ by
    have hv_neg : 0 < -v := by simpa [← hzero] using h0_lt
    have hxStar_gt := hΨ₁ (φ xStar) ⟨xStar, hxStar.1, rfl⟩
    have hdot_le := dotProduct_nonpos_of_nonneg_of_nonpos hμ_nonneg (sub_nonpos.2 hxStar.2)
    simp only [φ, ← hzero, zero_mul, add_zero] at hxStar_gt; linarith
  refine ⟨μ₀⁻¹ • μ, fun i ↦ mul_nonneg (inv_nonneg.2 hμ₀_pos.le) (hμ_nonneg i), ?_⟩
  rw [lagrangianDualFun_apply]
  refine le_csInf (hX_ne.image _) ?_
  rintro _ ⟨x, hxX, rfl⟩
  have hx_gt := hΨ₁ (φ x) ⟨x, subset_convexHull ℝ X hxX, rfl⟩
  have hcomb : μ₀ * (vStar - ε) < μ ⬝ᵥ (A *ᵥ x - b) + μ₀ * (c ⬝ᵥ x) := by
    simp only [φ] at hx_gt; linarith
  have hdiv := mul_lt_mul_of_pos_left hcomb (inv_pos.2 hμ₀_pos)
  dsimp only; rw [smul_dotProduct, smul_eq_mul]
  have h1 : μ₀⁻¹ * (μ₀ * (vStar - ε)) = vStar - ε := inv_mul_cancel_left₀ hμ₀_pos.ne' _
  have h2 : μ₀⁻¹ * (μ ⬝ᵥ (A *ᵥ x - b) + μ₀ * (c ⬝ᵥ x)) =
      c ⬝ᵥ x + μ₀⁻¹ * (μ ⬝ᵥ (A *ᵥ x - b)) := by
    rw [mul_add, inv_mul_cancel_left₀ hμ₀_pos.ne', add_comm]
  linarith

/-- **Dual attainment under Slater's condition**: if `X : Set (n → ℝ)` is compact and there exists
`xHat ∈ convexHull ℝ X` satisfying the strict inequalities `(A *ᵥ xHat) i < b i` for all `i : m`,
then there exists a nonnegative multiplier `lamStar : m → ℝ` maximizing `lagrangianDualFun A b c X`
over `{lam | 0 ≤ lam}` with value `convexifiedPrimalOptVal A b c X`. -/
theorem geoffrion_dual_attainment_of_slater
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {X : Set (n → ℝ)}
    (hX : IsCompact X) (hslater : ∃ xHat ∈ convexHull ℝ X, ∀ i : m, (A *ᵥ xHat) i < b i) :
    ∃ lamStar : m → ℝ,
      0 ≤ lamStar ∧
      IsMaxOn (lagrangianDualFun A b c X) {lam | 0 ≤ lam} lamStar ∧
      lagrangianDualFun A b c X lamStar = convexifiedPrimalOptVal A b c X := by
  let C : Set (n → ℝ) := convexHull ℝ X
  let f₀ : (n → ℝ) → ℝ := fun x ↦ c ⬝ᵥ x
  let g : m → (n → ℝ) → ℝ := fun i x ↦ (A *ᵥ x) i - b i
  have hC : Convex ℝ C := convex_convexHull ℝ X
  have hf₀ : ConvexOn ℝ C f₀ := ⟨hC, fun x _ y _ α β _ _ _ ↦ by
    simp [f₀, dotProduct_add, dotProduct_smul, smul_eq_mul]⟩
  have hg : ∀ i, ConvexOn ℝ C (g i) := fun i ↦ ⟨hC, fun x _ y _ α β _ _ hsum ↦ by
    simpa [g, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      le_of_eq (congr_fun (mulVec_sub_convex_comb A b x y hsum) i)⟩
  have hsl : TauCeti.HasSlaterCondition C g := TauCeti.hasSlaterCondition_iff.2 <| by
    obtain ⟨xHat, hxHat, hstrict⟩ := hslater
    exact ⟨xHat, hxHat, fun i ↦ sub_neg.2 (hstrict i)⟩
  have hfeas_eq : TauCeti.ineqFeasibleSet C g = convexifiedPrimalSet A b X := by
    ext x; simp only [TauCeti.mem_ineqFeasibleSet_iff, mem_convexifiedPrimalSet_iff, C, g]
    exact ⟨fun ⟨hxC, hle⟩ ↦ ⟨hxC, fun i ↦ sub_nonpos.1 (hle i)⟩,
      fun ⟨hxC, hle⟩ ↦ ⟨hxC, fun i ↦ sub_nonpos.2 (hle i)⟩⟩
  have hne : (convexifiedPrimalSet A b X).Nonempty := hfeas_eq ▸ hsl.nonempty_ineqFeasibleSet
  obtain ⟨xStar, hxStar, hminStar, hvStar_eq⟩ := exists_isMinOn_convexifiedPrimalSet hX hne
  have hX_ne : X.Nonempty := convexHull_nonempty_iff.1 ⟨xStar, hxStar.1⟩
  obtain ⟨lamStar, hsad⟩ := TauCeti.exists_isLagrangianSaddleOn_of_hasSlaterCondition
    hC hf₀ hg hsl (hfeas_eq.symm ▸ hxStar) (hfeas_eq.symm ▸ hminStar)
  obtain ⟨_, hlam_nn, hcompl, hminL⟩ := TauCeti.isLagrangianSaddleOn_iff_feasible_compl.1 hsad
  have hval_ge : convexifiedPrimalOptVal A b c X ≤ lagrangianDualFun A b c X lamStar := by
    rw [← hvStar_eq, lagrangianDualFun_apply]
    refine le_csInf (hX_ne.image _) fun _ ⟨x, hxX, hx⟩ ↦ hx ▸ ?_
    have hle := hminL x (subset_convexHull ℝ X hxX)
    simp only [TauCeti.ineqLagrangian_def, f₀, g, hcompl, Finset.sum_const_zero, add_zero] at hle
    simpa [dotProduct, Pi.sub_apply] using hle
  have hval_eq : lagrangianDualFun A b c X lamStar = convexifiedPrimalOptVal A b c X :=
    le_antisymm (lagrangianDualFun_le_convexifiedPrimalOptVal hX hne hlam_nn) hval_ge
  exact ⟨lamStar, hlam_nn, fun lam hlam ↦ hval_eq.symm ▸
    lagrangianDualFun_le_convexifiedPrimalOptVal hX hne hlam, hval_eq⟩

end StrongDuality

/-! ### 4. Polyhedral convex hulls and unconditional MILP Geoffrion duality -/

private lemma halfspacePolyhedron_zero_eq_singleton_of_isBounded
    {p n : Type*} [Fintype n] {A : Matrix p n ℝ} {b : p → ℝ}
    (hne : (A.halfspacePolyhedron b).Nonempty)
    (hbdd : Bornology.IsBounded (A.halfspacePolyhedron b)) :
    A.halfspacePolyhedron 0 = {0} := by
  ext v; simp only [Set.mem_singleton_iff]
  refine ⟨fun hv ↦ by_contra fun hv_ne ↦ ?_, fun h ↦ by
    rw [h, Matrix.mem_halfspacePolyhedron_iff]; simp⟩
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall x₀).1 hbdd
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
  set t : ℝ := (max C 0 + 1) / ‖v‖
  have ht_nonneg : 0 ≤ t := div_nonneg (by positivity) hnorm_pos.le
  have hmem : x₀ + t • v ∈ A.halfspacePolyhedron b := by
    rw [Matrix.mem_halfspacePolyhedron_iff] at hx₀ hv ⊢
    intro i
    have hmul : (A *ᵥ (x₀ + t • v)) i = (A *ᵥ x₀) i + t * (A *ᵥ v) i := by
      simp [Matrix.mulVec_add, Matrix.mulVec_smul]
    have hvi : (A *ᵥ v) i ≤ 0 := hv i
    rw [hmul]; nlinarith [hx₀ i]
  have hdist : dist (x₀ + t • v) x₀ ≤ C := hC hmem
  have hdist_eq : dist (x₀ + t • v) x₀ = max C 0 + 1 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_nonneg]
    exact div_mul_cancel₀ _ hnorm_pos.ne'
  linarith [le_max_left C 0]

private lemma set_add_singleton_zero {E : Type*} [AddMonoid E] (S : Set E) :
    S + ({0} : Set E) = S := by
  ext x; simp

private lemma pointedCone_hull_empty_eq {n : Type*} :
    (PointedCone.hull ℝ (∅ : Set (n → ℝ)) : Set (n → ℝ)) = {0} := by
  have h : PointedCone.hull ℝ (∅ : Set (n → ℝ)) = ⊥ := Submodule.span_empty
  rw [h]; ext x; simp

section PolyhedralAndMILP

/-- The convex hull of any bounded finite union of real half-space polyhedra in `n → ℝ` is a
single real half-space polyhedron `M.halfspacePolyhedron d`. -/
theorem exists_halfspacePolyhedron_convexHull_of_isFiniteUnionPolyhedra_of_isBounded
    {n : Type*} [Fintype n] {X : Set (n → ℝ)}
    (hX : IsFiniteUnionPolyhedra X) (hbdd : Bornology.IsBounded X) :
    ∃ (k : ℕ) (M : Matrix (Fin k) n ℝ) (d : Fin k → ℝ),
      convexHull ℝ X = M.halfspacePolyhedron d := by
  classical
  obtain ⟨p, r, A, b, rfl⟩ := isFiniteUnionPolyhedra_iff.1 hX
  have hpiece : ∀ i : Fin p, ∃ V : Finset (n → ℝ),
      (V : Set (n → ℝ)) ⊆ (A i).halfspacePolyhedron (b i) ∧
      (A i).halfspacePolyhedron (b i) = convexHull ℝ (V : Set (n → ℝ)) := by
    intro i
    by_cases hne : ((A i).halfspacePolyhedron (b i)).Nonempty
    · have hbdd_i : Bornology.IsBounded ((A i).halfspacePolyhedron (b i)) :=
        hbdd.subset (Set.subset_iUnion (fun j : Fin p ↦ (A j).halfspacePolyhedron (b j)) i)
      obtain ⟨V, _, hV_sub, hP_eq⟩ :=
        exists_finset_conv_add_recession_of_halfspacePolyhedron (A i) (b i) hne
      rw [halfspacePolyhedron_zero_eq_singleton_of_isBounded hne hbdd_i,
        set_add_singleton_zero] at hP_eq
      exact ⟨V, hV_sub, hP_eq⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨∅, by simp [hne], by simp [hne]⟩
  choose V hV_sub hV_eq using hpiece
  let W : Finset (n → ℝ) := Finset.univ.biUnion V
  have hconv_eq :
      convexHull ℝ (⋃ i : Fin p, (A i).halfspacePolyhedron (b i)) =
        convexHull ℝ (W : Set (n → ℝ)) := by
    refine le_antisymm ?_ ?_
    · refine convexHull_min (Set.iUnion_subset fun i ↦ ?_) (convex_convexHull ℝ _)
      rw [hV_eq i]
      exact convexHull_mono fun x hx ↦
        Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hx⟩)
    · refine convexHull_mono fun x hx ↦ ?_
      obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hx)
      exact Set.mem_iUnion.2 ⟨i, hV_sub i hxi⟩
  obtain ⟨k, M, d, hMW⟩ := exists_halfspacePolyhedron_of_conv_add_cone W ∅
  rw [Finset.coe_empty, pointedCone_hull_empty_eq, set_add_singleton_zero] at hMW
  exact ⟨k, M, d, hconv_eq.trans hMW⟩

/-- The mixed-integer feasible set `D.halfspacePolyhedron d ∩ mixedIntPoints I` of any bounded real
half-space polyhedron `D.halfspacePolyhedron d` is a finite union of real half-space polyhedra. -/
theorem isFiniteUnionPolyhedra_halfspacePolyhedron_inter_mixedIntPoints_of_isBounded
    {p n : Type*} [Finite p] [Fintype n] (D : Matrix p n ℝ) (d : p → ℝ) (I : Set n)
    (hbdd : Bornology.IsBounded (D.halfspacePolyhedron d)) :
    IsFiniteUnionPolyhedra (D.halfspacePolyhedron d ∩ mixedIntPoints I) := by
  classical
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : n → ℝ)).1 hbdd
  let N : ℤ := ⌈max B 0⌉ + 1
  let K : Finset (I → ℤ) := Fintype.piFinset fun _ : I ↦ Finset.Icc (-N) N
  let DE : Matrix (p ⊕ (I ⊕ I)) n ℝ := Matrix.of fun row j ↦
    match row with
    | Sum.inl r => D r j
    | Sum.inr (Sum.inl i) => if j = i.1 then 1 else 0
    | Sum.inr (Sum.inr i) => if j = i.1 then -1 else 0
  let rhs : (I → ℤ) → (I ⊕ I → ℝ) := fun z row ↦
    match row with
    | Sum.inl i => (z i : ℝ)
    | Sum.inr i => -(z i : ℝ)
  have hslice_iff (z : I → ℤ) (x : n → ℝ) :
      x ∈ DE.halfspacePolyhedron (Sum.elim d (rhs z)) ↔
        x ∈ D.halfspacePolyhedron d ∧ ∀ i : I, x i.1 = (z i : ℝ) := by
    rw [Matrix.mem_halfspacePolyhedron_iff, Matrix.mem_halfspacePolyhedron_iff]
    constructor
    · intro h
      refine ⟨fun r ↦ by simpa [DE, Matrix.mulVec, dotProduct] using h (Sum.inl r), fun i ↦ ?_⟩
      have h1 : x i.1 ≤ (z i : ℝ) := by
        simpa [DE, Matrix.mulVec, dotProduct, rhs] using h (Sum.inr (Sum.inl i))
      have h2 : -x i.1 ≤ -(z i : ℝ) := by
        simpa [DE, Matrix.mulVec, dotProduct, rhs] using h (Sum.inr (Sum.inr i))
      linarith
    · rintro ⟨hD, hI⟩ (r | (i | i))
      · simpa [DE, Matrix.mulVec, dotProduct] using hD r
      · simp [DE, Matrix.mulVec, dotProduct, rhs, hI i]
      · simp [DE, Matrix.mulVec, dotProduct, rhs, hI i]
  have hunion :
      D.halfspacePolyhedron d ∩ mixedIntPoints I =
        ⋃ z : K, DE.halfspacePolyhedron (Sum.elim d (rhs z.1)) := by
    ext x
    simp only [Set.mem_inter_iff, mem_mixedIntPoints_iff, Set.mem_iUnion, hslice_iff]
    refine ⟨fun ⟨hxD, hxInt⟩ ↦ ?_, fun ⟨⟨z, _⟩, hxD, hI⟩ ↦
      ⟨hxD, fun j hj ↦ ⟨z ⟨j, hj⟩, (hI ⟨j, hj⟩).symm⟩⟩⟩
    choose z hz using fun i : I ↦ hxInt i.1 i.2
    have hzK : z ∈ K := Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Icc.2 <| by
      have hdist : ‖x‖ ≤ B := by simpa [Metric.mem_closedBall, dist_zero_right] using hB hxD
      have hcoord : ‖x i.1‖ ≤ max B 0 :=
        (norm_le_pi_norm x i.1).trans (hdist.trans (le_max_left B 0))
      rw [Real.norm_eq_abs, abs_le] at hcoord
      have hceil : max B 0 ≤ (⌈max B 0⌉ : ℝ) := Int.le_ceil _
      have hleN : (z i : ℝ) ≤ (N : ℝ) := by
        simp only [N, Int.cast_add, Int.cast_one]; linarith [hz i, hcoord.2]
      have hgeN : ((-N : ℤ) : ℝ) ≤ (z i : ℝ) := by
        simp only [N, Int.cast_neg, Int.cast_add, Int.cast_one]; linarith [hz i, hcoord.1]
      exact ⟨by exact_mod_cast hgeN, by exact_mod_cast hleN⟩
    exact ⟨⟨z, hzK⟩, hxD, fun i ↦ (hz i).symm⟩
  rw [hunion]
  exact isFiniteUnionPolyhedra_of_finite_iUnion (fun _ : K ↦ DE) (fun z : K ↦ Sum.elim d (rhs z.1))

/-- **Unconditional polyhedral Geoffrion duality (with attained dual optimum and no Slater
condition)**: if `X : Set (n → ℝ)` is a bounded finite union of real half-space polyhedra and
`convexifiedPrimalSet A b X` is nonempty, then there exists a nonnegative multiplier `lamStar`
attaining `lagrangianDualFun A b c X lamStar = convexifiedPrimalOptVal A b c X`, and
`lagrangianDualOptVal A b c X = convexifiedPrimalOptVal A b c X`. -/
theorem geoffrion_lagrangian_duality_polyhedral
    {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {X : Set (n → ℝ)}
    (hX : IsFiniteUnionPolyhedra X) (hbdd : Bornology.IsBounded X)
    (hne : (convexifiedPrimalSet A b X).Nonempty) :
    (∃ lamStar : m → ℝ,
      0 ≤ lamStar ∧
      IsMaxOn (lagrangianDualFun A b c X) {lam | 0 ≤ lam} lamStar ∧
      lagrangianDualFun A b c X lamStar = convexifiedPrimalOptVal A b c X) ∧
    lagrangianDualOptVal A b c X = convexifiedPrimalOptVal A b c X := by
  have hX_comp : IsCompact X := Metric.isCompact_of_isClosed_isBounded hX.isClosed hbdd
  obtain ⟨k, M, d, hconv⟩ :=
    exists_halfspacePolyhedron_convexHull_of_isFiniteUnionPolyhedra_of_isBounded hX hbdd
  obtain ⟨xStar, hxStar, hminStar, hvStar_eq⟩ := exists_isMinOn_convexifiedPrimalSet hX_comp hne
  have hX_ne : X.Nonempty := convexHull_nonempty_iff.1 ⟨xStar, hxStar.1⟩
  set vStar : ℝ := convexifiedPrimalOptVal A b c X
  let AM : Matrix (m ⊕ Fin k) n ℝ := Matrix.of fun r j ↦
    match r with | Sum.inl i => A i j | Sum.inr j' => M j' j
  have hfeas_iff (x : n → ℝ) :
      AM *ᵥ x ≤ Sum.elim b d ↔ x ∈ convexifiedPrimalSet A b X := by
    rw [mem_convexifiedPrimalSet_iff, hconv, Matrix.mem_halfspacePolyhedron_iff]
    exact ⟨fun h ↦ ⟨fun j ↦ by simpa [AM, Matrix.mulVec, dotProduct] using h (Sum.inr j),
        fun i ↦ by simpa [AM, Matrix.mulVec, dotProduct] using h (Sum.inl i)⟩,
      fun ⟨hM, hA⟩ r ↦ by
        cases r with
        | inl i => simpa [AM, Matrix.mulVec, dotProduct] using hA i
        | inr j => simpa [AM, Matrix.mulVec, dotProduct] using hM j⟩
  have hbound : ∀ x : n → ℝ, AM *ᵥ x ≤ Sum.elim b d → (-c) ⬝ᵥ x ≤ -vStar := fun x hx ↦ by
    have hle : vStar ≤ c ⬝ᵥ x := by
      rw [show vStar = c ⬝ᵥ xStar from hvStar_eq.symm]; exact hminStar ((hfeas_iff x).1 hx)
    simp only [neg_dotProduct]; linarith
  obtain ⟨u, hu_nn, hu_eq, hu_dot⟩ :=
    (Matrix.farkas_affine ⟨xStar, (hfeas_iff xStar).2 hxStar⟩ (-c) (-vStar)).1 hbound
  let lamStar : m → ℝ := u ∘ Sum.inl
  let nu : Fin k → ℝ := u ∘ Sum.inr
  have hlam_nn : 0 ≤ lamStar := fun i ↦ hu_nn (Sum.inl i)
  have hnu_nn : 0 ≤ nu := fun j ↦ hu_nn (Sum.inr j)
  have hgrad : Aᵀ *ᵥ lamStar + Mᵀ *ᵥ nu = -c := by
    ext j
    simpa [AM, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      lamStar, nu] using congr_fun hu_eq j
  have hrhs : lamStar ⬝ᵥ b + nu ⬝ᵥ d ≤ -vStar := by
    simpa [dotProduct, Fintype.sum_sum_type, lamStar, nu] using hu_dot
  have hval_ge : vStar ≤ lagrangianDualFun A b c X lamStar := by
    rw [lagrangianDualFun_apply]
    refine le_csInf (hX_ne.image _) ?_
    rintro _ ⟨x, hxX, rfl⟩
    have hxM : M *ᵥ x ≤ d :=
      Matrix.mem_halfspacePolyhedron_iff.1 (hconv ▸ subset_convexHull ℝ X hxX)
    have hnu_le : nu ⬝ᵥ (M *ᵥ x) ≤ nu ⬝ᵥ d := by
      have hdot := dotProduct_nonpos_of_nonneg_of_nonpos hnu_nn (sub_nonpos.2 hxM)
      rw [dotProduct_sub] at hdot; linarith
    have hcomb : c ⬝ᵥ x + (Aᵀ *ᵥ lamStar) ⬝ᵥ x = -(Mᵀ *ᵥ nu ⬝ᵥ x) := by
      have hsum : (c + Aᵀ *ᵥ lamStar + Mᵀ *ᵥ nu) ⬝ᵥ x = 0 := by
        rw [add_assoc, hgrad, add_neg_cancel, zero_dotProduct]
      simp only [add_dotProduct] at hsum; linarith
    have hA_adj : lamStar ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ lamStar) ⬝ᵥ x := by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    have hM_adj : nu ⬝ᵥ (M *ᵥ x) = (Mᵀ *ᵥ nu) ⬝ᵥ x := by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    dsimp only; rw [dotProduct_sub, hA_adj]; linarith
  have hval_eq : lagrangianDualFun A b c X lamStar = vStar :=
    le_antisymm (lagrangianDualFun_le_convexifiedPrimalOptVal hX_comp hne hlam_nn) hval_ge
  exact ⟨⟨lamStar, hlam_nn, fun lam hlam ↦ hval_eq.symm ▸
    lagrangianDualFun_le_convexifiedPrimalOptVal hX_comp hne hlam, hval_eq⟩,
    geoffrion_lagrangian_duality_compact hX_comp hne⟩

/-- **Geoffrion's MILP Lagrangian relaxation duality theorem**: for any bounded half-space
polyhedron `D.halfspacePolyhedron d` and mixed-integer index set `I`, whenever the convexified
primal problem over `X = D.halfspacePolyhedron d ∩ mixedIntPoints I` is feasible, there exists an
optimal nonnegative Lagrangian multiplier `lamStar` attaining zero duality gap against the
convexified primal optimum (with no Slater condition required). -/
theorem geoffrion_lagrangian_duality_milp
    {m n p : Type*} [Fintype m] [Fintype n] [Finite p]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {D : Matrix p n ℝ} {d : p → ℝ} {I : Set n}
    (hbdd : Bornology.IsBounded (D.halfspacePolyhedron d))
    (hne : (convexifiedPrimalSet A b (D.halfspacePolyhedron d ∩ mixedIntPoints I)).Nonempty) :
    (∃ lamStar : m → ℝ,
      0 ≤ lamStar ∧
      IsMaxOn (lagrangianDualFun A b c (D.halfspacePolyhedron d ∩ mixedIntPoints I))
        {lam | 0 ≤ lam} lamStar ∧
      lagrangianDualFun A b c (D.halfspacePolyhedron d ∩ mixedIntPoints I) lamStar =
        convexifiedPrimalOptVal A b c (D.halfspacePolyhedron d ∩ mixedIntPoints I)) ∧
    lagrangianDualOptVal A b c (D.halfspacePolyhedron d ∩ mixedIntPoints I) =
      convexifiedPrimalOptVal A b c (D.halfspacePolyhedron d ∩ mixedIntPoints I) :=
  geoffrion_lagrangian_duality_polyhedral
    (isFiniteUnionPolyhedra_halfspacePolyhedron_inter_mixedIntPoints_of_isBounded D d I hbdd)
    (hbdd.subset Set.inter_subset_left) hne

end PolyhedralAndMILP

/-! ### 5. Supporting hyperplane / Lagrange cut characterization -/

section SupportingHyperplane

/-- **Lagrangian cut / supporting hyperplane characterization**: for nonempty compact
`X : Set (n → ℝ)` and any multiplier `lam : m → ℝ`, the affine functional
`x ↦ lagrangianDualFun A b c X lam - (c ⬝ᵥ x + lam ⬝ᵥ (A *ᵥ x - b))` is nonpositive on
`convexHull ℝ X` and vanishes at some point `x' ∈ X`. -/
theorem lagrangianCut_supporting_hyperplane
    {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {X : Set (n → ℝ)}
    (hX_ne : X.Nonempty) (hX : IsCompact X) (lam : m → ℝ) :
    (∀ x ∈ convexHull ℝ X,
      lagrangianDualFun A b c X lam - (c ⬝ᵥ x + lam ⬝ᵥ (A *ᵥ x - b)) ≤ 0) ∧
    (∃ x' ∈ X,
      lagrangianDualFun A b c X lam - (c ⬝ᵥ x' + lam ⬝ᵥ (A *ᵥ x' - b)) = 0) := by
  refine ⟨fun x hx ↦ sub_nonpos.2 (lagrangianDualFun_le_of_mem_convexHull hX hx), ?_⟩
  obtain ⟨x', hx', _, heq⟩ :=
    exists_isMinOn_lagrangian_of_isCompact (A := A) (b := b) (c := c) (lam := lam) hX_ne hX
  exact ⟨x', hx', sub_eq_zero.2 heq⟩

end SupportingHyperplane

/-! ### 6. Concrete `Fin 2` MILP improvement and compact non-attainment witnesses -/

section Witnesses

/-- Concrete `Fin 2` mixed-integer linear program demonstrating strict improvement of the
Geoffrion Lagrangian dual bound (`-7 / 4`) over the continuous LP relaxation (`-5 / 2`), with an
attained strictly positive dual optimal multiplier `lamStar = fun _ ↦ 1 / 2`. -/
theorem exists_geoffrion_milp_witness_fin2 :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (c : Fin 2 → ℝ)
      (D : Matrix (Fin 4) (Fin 2) ℝ) (d : Fin 4 → ℝ) (I : Set (Fin 2)) (lamStar : Fin 1 → ℝ),
      Bornology.IsBounded (D.halfspacePolyhedron d) ∧
      0 ≤ lamStar ∧ lamStar ≠ 0 ∧
      IsMaxOn (lagrangianDualFun A b c (D.halfspacePolyhedron d ∩ mixedIntPoints I))
        {lam | 0 ≤ lam} lamStar ∧
      lagrangianDualFun A b c (D.halfspacePolyhedron d ∩ mixedIntPoints I) lamStar =
        convexifiedPrimalOptVal A b c (D.halfspacePolyhedron d ∩ mixedIntPoints I) ∧
      lagrangianDualOptVal A b c (D.halfspacePolyhedron d ∩ mixedIntPoints I) =
        convexifiedPrimalOptVal A b c (D.halfspacePolyhedron d ∩ mixedIntPoints I) ∧
      sInf ((c ⬝ᵥ ·) '' {x ∈ D.halfspacePolyhedron d | A *ᵥ x ≤ b}) <
        lagrangianDualOptVal A b c (D.halfspacePolyhedron d ∩ mixedIntPoints I) := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 2 else 1
  let b : Fin 1 → ℝ := fun _ ↦ 2
  let c : Fin 2 → ℝ := fun j ↦ if j = 0 then -1 else -2
  let D : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -1 else 0) else if i = 1 then (if j = 0 then 0 else -1)
    else if i = 2 then (if j = 0 then -2 else 2) else 2
  let d : Fin 4 → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 0 else if i = 2 then 1 else 3
  let I : Set (Fin 2) := {0}
  let X : Set (Fin 2 → ℝ) := D.halfspacePolyhedron d ∩ mixedIntPoints I
  let lamStar : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hD_iff (x : Fin 2 → ℝ) :
      x ∈ D.halfspacePolyhedron d ↔
        0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 2 * x 1 - 2 * x 0 ≤ 1 ∧ 2 * x 0 + 2 * x 1 ≤ 3 := by
    rw [Matrix.mem_halfspacePolyhedron_iff]
    refine ⟨fun h ↦ ?_, fun h0123 i ↦ by
      rcases h0123 with ⟨h0, h1, h2, h3⟩
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, D, d] <;>
        linarith [h0, h1, h2, h3]⟩
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, D, d] at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hA_iff (x : Fin 2 → ℝ) : A *ᵥ x ≤ b ↔ 2 * x 0 + x 1 ≤ 2 :=
    ⟨fun h ↦ by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, b] using h 0,
      fun h i ↦ by fin_cases i; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, b] using h⟩
  have hc_eq (x : Fin 2 → ℝ) : c ⬝ᵥ x = -x 0 - 2 * x 1 := by
    simp [dotProduct, Fin.sum_univ_two, c]; ring
  have hbdd : Bornology.IsBounded (D.halfspacePolyhedron d) :=
    (Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → ℝ)).2 ⟨2, fun x hx ↦ by
      rw [hD_iff] at hx
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
      intro j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Real.norm_eq_abs, abs_le] <;>
        constructor <;> linarith⟩
  have hX_y_le : X ⊆ {x : Fin 2 → ℝ | x 1 ≤ 1 / 2} := by
    rintro x ⟨hxD, hxInt⟩
    rw [hD_iff] at hxD
    obtain ⟨z, hz⟩ := (mem_mixedIntPoints_iff.1 hxInt) 0 rfl
    have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast (hz.symm ▸ hxD.1)
    have hz1 : z ≤ (1 : ℤ) := Int.lt_add_one_iff.1
      (by exact_mod_cast (show (z : ℝ) < 2 by linarith [hxD.2.1, hxD.2.2.2, hz]) : z < 1 + 1)
    rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
    · have : x 0 = 0 := by simpa using hz.symm
      change x 1 ≤ 1 / 2; linarith [hxD.2.2.1]
    · have : x 0 = 1 := by simpa using hz.symm
      change x 1 ≤ 1 / 2; linarith [hxD.2.2.2]
  have hhull_y_le : ∀ x ∈ convexHull ℝ X, x 1 ≤ 1 / 2 := convexHull_min hX_y_le
    fun x hx y hy α β hα hβ hsum ↦ by
      have hx' : x 1 ≤ 1 / 2 := hx; have hy' : y 1 ≤ 1 / 2 := hy
      have hhalf : (1 / 2 : ℝ) = α * (1 / 2) + β * (1 / 2) := by linear_combination -(1 / 2) * hsum
      change α * x 1 + β * y 1 ≤ 1 / 2
      linarith [mul_le_mul_of_nonneg_left hx' hα, mul_le_mul_of_nonneg_left hy' hβ, hhalf]
  let x₀ : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 1 / 2
  let x₁ : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 1 / 2
  have hx₀_mem : x₀ ∈ X := ⟨(hD_iff x₀).2 (by simp only [x₀]; norm_num),
    mem_mixedIntPoints_iff.2 fun j hj ↦ ⟨0, by rw [Set.mem_singleton_iff.1 hj]; simp [x₀]⟩⟩
  have hx₁_mem : x₁ ∈ X := ⟨(hD_iff x₁).2 (by simp only [x₁]; norm_num),
    mem_mixedIntPoints_iff.2 fun j hj ↦ ⟨1, by rw [Set.mem_singleton_iff.1 hj]; simp [x₁]⟩⟩
  let xMid : Fin 2 → ℝ := (1 / 4 : ℝ) • x₀ + (3 / 4 : ℝ) • x₁
  have hxMid_mem : xMid ∈ convexifiedPrimalSet A b X :=
    ⟨convex_convexHull ℝ X (subset_convexHull ℝ X hx₀_mem) (subset_convexHull ℝ X hx₁_mem)
      (by norm_num) (by norm_num) (by norm_num),
      (hA_iff xMid).2 (by simp only [xMid, x₀, x₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                          norm_num)⟩
  have hconv_val : convexifiedPrimalOptVal A b c X = -(7 / 4 : ℝ) := by
    rw [convexifiedPrimalOptVal_apply]
    refine IsLeast.csInf_eq ⟨⟨xMid, hxMid_mem, by
      dsimp only; rw [hc_eq]
      simp only [xMid, x₀, x₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; norm_num⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [hc_eq]; linarith [hhull_y_le x hx.1, (hA_iff x).1 hx.2]
  have hX_comp : IsCompact X := Metric.isCompact_of_isClosed_isBounded
    (isFiniteUnionPolyhedra_halfspacePolyhedron_inter_mixedIntPoints_of_isBounded D d I
      hbdd).isClosed (hbdd.subset Set.inter_subset_left)
  have hdual_lam : lagrangianDualFun A b c X lamStar = -(7 / 4 : ℝ) := by
    rw [lagrangianDualFun_apply]
    refine IsLeast.csInf_eq ⟨⟨x₀, hx₀_mem, by
      dsimp only; rw [hc_eq]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, b, lamStar, x₀]; norm_num⟩, ?_⟩
    rintro _ ⟨x, hxX, rfl⟩; dsimp only; rw [hc_eq]
    have hy : x 1 ≤ 1 / 2 := hX_y_le hxX
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Pi.sub_apply,
      A, b, lamStar, Matrix.of_apply]
    norm_num; linarith
  have hopt_eq : lagrangianDualOptVal A b c X = convexifiedPrimalOptVal A b c X :=
    (geoffrion_lagrangian_duality_milp (A := A) (b := b) (c := c) hbdd ⟨xMid, hxMid_mem⟩).2
  have hlp_val : sInf ((c ⬝ᵥ ·) '' {x ∈ D.halfspacePolyhedron d | A *ᵥ x ≤ b}) = -(5 / 2 : ℝ) := by
    let xLP : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / 2 else 1
    refine IsLeast.csInf_eq ⟨⟨xLP, ⟨(hD_iff xLP).2 (by simp only [xLP]; norm_num),
        (hA_iff xLP).2 (by simp only [xLP]; norm_num)⟩, by
        dsimp only; rw [hc_eq]; simp only [xLP]; norm_num⟩, ?_⟩
    rintro _ ⟨x, ⟨hxD, hxA⟩, rfl⟩; dsimp only; rw [hc_eq]; rw [hD_iff] at hxD; rw [hA_iff] at hxA
    linarith [hxD.2.2.1, hxD.2.2.2]
  refine ⟨A, b, c, D, d, I, lamStar, hbdd, fun _ ↦ by norm_num [lamStar],
    fun h ↦ by have h0 := congr_fun h 0; norm_num [lamStar] at h0,
    fun lam hlam ↦ by
      rw [hdual_lam, ← hconv_val]
      exact lagrangianDualFun_le_convexifiedPrimalOptVal hX_comp ⟨xMid, hxMid_mem⟩ hlam,
    hdual_lam.trans hconv_val.symm, hopt_eq, by rw [hlp_val, hopt_eq, hconv_val]; norm_num⟩

/-- Sharpness witness for dual non-attainment without Slater's condition: on the compact convex
disk `X = {x : Fin 2 → ℝ | (x 0 - 1)^2 + (x 1)^2 ≤ 1}` with constraint `x 0 ≤ 0` and objective
`x 1`, Geoffrion's compact duality theorem gives
`lagrangianDualOptVal A b c X = convexifiedPrimalOptVal A b c X = 0`, yet
`lagrangianDualFun A b c X lam < 0` for every nonnegative multiplier `lam : Fin 1 → ℝ`. -/
theorem exists_geoffrion_compact_nonattainment_witness_fin2 :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (c : Fin 2 → ℝ) (X : Set (Fin 2 → ℝ)),
      IsCompact X ∧ Convex ℝ X ∧ (convexifiedPrimalSet A b X).Nonempty ∧
      lagrangianDualOptVal A b c X = 0 ∧ convexifiedPrimalOptVal A b c X = 0 ∧
      ∀ lam : Fin 1 → ℝ, 0 ≤ lam → lagrangianDualFun A b c X lam < 0 := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let b : Fin 1 → ℝ := 0
  let c : Fin 2 → ℝ := fun j ↦ if j = 1 then 1 else 0
  let X : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | (x 0 - 1) ^ 2 + (x 1) ^ 2 ≤ 1}
  have hX_conv : Convex ℝ X := fun x hx y hy α β hα hβ hsum ↦ by
    change (α * x 0 + β * y 0 - 1) ^ 2 + (α * x 1 + β * y 1) ^ 2 ≤ 1
    have hx' : (x 0 - 1) ^ 2 + (x 1) ^ 2 ≤ 1 := hx
    have hy' : (y 0 - 1) ^ 2 + (y 1) ^ 2 ≤ 1 := hy
    have h1 : α * x 0 + β * y 0 - 1 = α * (x 0 - 1) + β * (y 0 - 1) := by linear_combination hsum
    have hident :
        (α * (x 0 - 1) + β * (y 0 - 1)) ^ 2 + (α * x 1 + β * y 1) ^ 2 =
          α * ((x 0 - 1) ^ 2 + (x 1) ^ 2) + β * ((y 0 - 1) ^ 2 + (y 1) ^ 2) -
            α * β * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
      linear_combination (α * ((x 0 - 1) ^ 2 + (x 1) ^ 2) +
        β * ((y 0 - 1) ^ 2 + (y 1) ^ 2)) * hsum
    rw [h1, hident]
    nlinarith [show 0 ≤ α * β * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) by positivity]
  have hX_comp : IsCompact X := Metric.isCompact_of_isClosed_isBounded
    (isClosed_le ((((continuous_apply (0 : Fin 2)).sub continuous_const).pow 2).add
      ((continuous_apply (1 : Fin 2)).pow 2)) continuous_const)
    ((Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → ℝ)).2 ⟨2, fun x hx ↦ by
      have hx' : (x 0 - 1) ^ 2 + (x 1) ^ 2 ≤ 1 := hx
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
      intro j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Real.norm_eq_abs, abs_le] <;>
        constructor <;> nlinarith⟩)
  have hA_eq (x : Fin 2 → ℝ) : (A *ᵥ x) 0 = x 0 := by simp [Matrix.mulVec, dotProduct, A]
  have hc_eq (x : Fin 2 → ℝ) : c ⬝ᵥ x = x 1 := by simp [dotProduct, c]
  have hfeas_eq : convexifiedPrimalSet A b X = {0} := by
    ext x; rw [mem_convexifiedPrimalSet_iff, hX_conv.convexHull_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxX, hxA⟩ ↦ ?_, ?_⟩
    · have hx0 : x 0 ≤ 0 := by simpa [hA_eq, b] using hxA 0
      have hx' : (x 0 - 1) ^ 2 + (x 1) ^ 2 ≤ 1 := hxX
      ext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply] <;> nlinarith
    · rintro rfl
      exact ⟨by change ((0 : ℝ) - 1) ^ 2 + (0 : ℝ) ^ 2 ≤ 1; norm_num,
        fun i ↦ by fin_cases i; simp [hA_eq, b]⟩
  have hne : (convexifiedPrimalSet A b X).Nonempty := hfeas_eq ▸ ⟨0, rfl⟩
  have hprimal_zero : convexifiedPrimalOptVal A b c X = 0 := by
    rw [convexifiedPrimalOptVal_apply, hfeas_eq, Set.image_singleton, csInf_singleton,
      dotProduct_zero]
  refine ⟨A, b, c, X, hX_comp, hX_conv, hne,
    (geoffrion_lagrangian_duality_compact hX_comp hne).trans hprimal_zero, hprimal_zero,
    fun lam hlam ↦ ?_⟩
  set t : ℝ := lam 0 + 1
  have ht_pos : 0 < t := by linarith [show (0 : ℝ) ≤ lam 0 from hlam 0]
  have hden_pos : 0 < t ^ 2 + 1 := add_pos (sq_pos_of_pos ht_pos) one_pos
  let x : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / (t ^ 2 + 1) else -t / (t ^ 2 + 1)
  have hx_mem : x ∈ X := by
    change (1 / (t ^ 2 + 1) - 1) ^ 2 + (-t / (t ^ 2 + 1)) ^ 2 ≤ 1
    rw [show (1 / (t ^ 2 + 1) - 1) ^ 2 + (-t / (t ^ 2 + 1)) ^ 2 = t ^ 2 / (t ^ 2 + 1) by
      field_simp; ring, div_le_one hden_pos]; linarith
  have hle : lagrangianDualFun A b c X lam ≤ c ⬝ᵥ x + lam ⬝ᵥ (A *ᵥ x - b) :=
    csInf_le (hX_comp.image (continuous_lagrangian_obj A b c lam)).bddBelow ⟨x, hx_mem, rfl⟩
  have hval : c ⬝ᵥ x + lam ⬝ᵥ (A *ᵥ x - b) = -1 / (t ^ 2 + 1) := by
    rw [hc_eq]
    simp only [dotProduct, Fin.sum_univ_one, Pi.sub_apply, hA_eq, b, Pi.zero_apply, sub_zero, x,
      Fin.isValue, one_ne_zero, ↓reduceIte]
    rw [show lam 0 = t - 1 by simp [t]]; field_simp; ring
  linarith [div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hden_pos]

end Witnesses

end PaperLib.Optimization
