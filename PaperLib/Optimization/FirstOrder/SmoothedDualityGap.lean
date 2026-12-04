module

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Proximal-Smoothed Duality Gap for Equality-Constrained Quadratic Programs

First-order primal-dual saddle-point theory and proximal-smoothed duality gap analysis for convex
equality-constrained quadratic programs over finite index types `ι` and `κ`:
$$\min_{x \in \mathbb{R}^\iota} \; \tfrac{1}{2} \langle x, Q x \rangle + \langle c, x \rangle
\qquad \text{subject to} \qquad A x = b.$$

1. **Equality-constrained Lagrangian and saddle-point set**:
   `Optimization.qpEqLagrangian`, `Optimization.IsQPEqSaddlePoint`, `Optimization.qpEqSaddleSet`,
   exact first-order KKT characterization under `Q.PosSemidef`, and closedness and convexity of
   the saddle set on `WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)`.
2. **Proximal-smoothed duality gap and quadratic growth**:
   `Optimization.qpSmoothedGap` following Applegate, Hinder, Lu, and Lubin, boundedness above of
   the supremand for positive smoothing modulus `0 < ξ`, non-negativity, invariance under the
   choice of saddle reference point, and the quadratic growth predicate
   `Optimization.HasSmoothedGapQuadGrowth`.
3. **Concrete `Fin 2` witnesses**:
   global quadratic growth witness `Optimization.exists_hasSmoothedGapQuadGrowth_fin2` for
   `Q = 1, A = 1, c = 0, b = 0`, and unsmoothed unboundedness sharpness witness
   `Optimization.exists_not_bddAbove_qpSmoothedGap_zero_fin2` showing `0 < ξ` cannot be weakened
   to `ξ = 0`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Optimization.qpEqLagrangian`, `Optimization.IsQPEqSaddlePoint`, `Optimization.qpEqSaddleSet`,
  `Optimization.isQPEqSaddlePoint_iff`, `Optimization.isClosed_qpEqSaddleSet`,
  `Optimization.convex_qpEqSaddleSet`.
- `Optimization.qpSmoothedGap`, `Optimization.bddAbove_qpSmoothedGap_range`,
  `Optimization.le_qpSmoothedGap`, `Optimization.qpSmoothedGap_le_iff`,
  `Optimization.qpSmoothedGap_nonneg`, `Optimization.qpSmoothedGap_eq_of_mem_qpEqSaddleSet`,
  `Optimization.HasSmoothedGapQuadGrowth`.
- `Optimization.exists_hasSmoothedGapQuadGrowth_fin2`,
  `Optimization.exists_not_bddAbove_qpSmoothedGap_zero_fin2`.
-/

public section

noncomputable section

open Matrix Set
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace Optimization

/-! ### Equality-Constrained QP Lagrangian, Saddle Set, and Smoothed Duality Gap -/

section SaddleAndGap

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma dotProduct_mulVec_nonneg_of_posSemidef {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (v : ι → ℝ) : 0 ≤ v ⬝ᵥ (Q *ᵥ v) := by
  simpa using hQ.dotProduct_mulVec_nonneg v

private lemma dotProduct_mulVec_transpose_eq (A : Matrix κ ι ℝ) (y : κ → ℝ) (x : ι → ℝ) :
    y ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ y) ⬝ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose]

private lemma euclidean_inner_eq_dotProduct {α : Type*} [Fintype α]
    (u v : EuclideanSpace ℝ α) : ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply]
  exact dotProduct_comm v.ofLp u.ofLp

/-- Primal-dual Lagrangian
$L(x, y) = \mathrm{qpObj}(Q, c, x) - \langle y, A x - b \rangle_{\mathbb{R}}$
of a convex equality-constrained quadratic program. -/
def qpEqLagrangian (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : ℝ :=
  qpObj Q c.ofLp x.ofLp - ⟪y, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ x.ofLp) - b⟫_ℝ

/-- Defining formula for `Optimization.qpEqLagrangian`. -/
theorem qpEqLagrangian_def (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) :
    qpEqLagrangian Q c A b = fun x y ↦
      qpObj Q c.ofLp x.ofLp - ⟪y, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ x.ofLp) - b⟫_ℝ := by
  rfl

/-- Pointwise evaluation formula for `Optimization.qpEqLagrangian`. -/
theorem qpEqLagrangian_apply (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    qpEqLagrangian Q c A b x y =
      qpObj Q c.ofLp x.ofLp - ⟪y, (EuclideanSpace.equiv κ ℝ).symm (A *ᵥ x.ofLp) - b⟫_ℝ := by
  rfl

@[simp, grind =]
theorem qpEqLagrangian_zero_right (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    qpEqLagrangian Q c A b x 0 = qpObj Q c.ofLp x.ofLp := by
  simp [qpEqLagrangian_apply]

/-- Coordinate dot-product representation of `Optimization.qpEqLagrangian`. -/
theorem qpEqLagrangian_eq_dotProduct (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι)
    (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ κ) :
    qpEqLagrangian Q c A b x y =
      qpObj Q c.ofLp x.ofLp - y.ofLp ⬝ᵥ (A *ᵥ x.ofLp - b.ofLp) := by
  rw [qpEqLagrangian_apply, euclidean_inner_eq_dotProduct]
  rfl

/-- Saddle-point predicate for `Optimization.qpEqLagrangian` on the joint primal-dual Hilbert space
`WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)`. -/
def IsQPEqSaddlePoint (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) : Prop :=
  ∀ x y, qpEqLagrangian Q c A b z.fst y ≤ qpEqLagrangian Q c A b x z.snd

/-- Defining formula for `Optimization.IsQPEqSaddlePoint`. -/
theorem isQPEqSaddlePoint_def (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    IsQPEqSaddlePoint Q c A b z =
      (∀ x y, qpEqLagrangian Q c A b z.fst y ≤ qpEqLagrangian Q c A b x z.snd) := by
  rfl

/-- Set of primal-dual saddle points of `Optimization.qpEqLagrangian`. -/
def qpEqSaddleSet (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) : Set (WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :=
  {z | IsQPEqSaddlePoint Q c A b z}

/-- Defining formula for `Optimization.qpEqSaddleSet`. -/
theorem qpEqSaddleSet_def (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) :
    qpEqSaddleSet Q c A b = {z | IsQPEqSaddlePoint Q c A b z} := by
  rfl

@[simp, grind =]
theorem mem_qpEqSaddleSet_iff {Q : Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι} {A : Matrix κ ι ℝ}
    {b : EuclideanSpace ℝ κ} {z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)} :
    z ∈ qpEqSaddleSet Q c A b ↔ IsQPEqSaddlePoint Q c A b z := by
  rfl

private lemma eq_zero_of_dotProduct_self_nonpos {α : Type*} [Fintype α] {v : α → ℝ}
    (hv : v ⬝ᵥ v ≤ 0) : v = 0 := by
  funext i
  have hsum : ∑ j : α, v j * v j ≤ 0 := hv
  have hnonneg : ∀ j ∈ (Finset.univ : Finset α), 0 ≤ v j * v j := fun j _ ↦ mul_self_nonneg (v j)
  have hzero : ∀ j ∈ (Finset.univ : Finset α), v j * v j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp (le_antisymm hsum (Finset.sum_nonneg hnonneg))
  exact mul_self_eq_zero.mp (hzero i (Finset.mem_univ i))

private lemma eq_zero_of_quad_ineq {Q : Matrix ι ι ℝ} {g : ι → ℝ}
    (h : ∀ t : ℝ, 0 ≤ -(t * (g ⬝ᵥ g)) + (1 / 2 : ℝ) * t ^ 2 * (g ⬝ᵥ (Q *ᵥ g))) :
    g = 0 := by
  by_contra hg
  have hgg_nonneg : 0 ≤ g ⬝ᵥ g := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (g i)
  have hgg_pos : 0 < g ⬝ᵥ g := lt_of_le_of_ne hgg_nonneg fun h0 ↦
    hg (eq_zero_of_dotProduct_self_nonpos h0.symm.le)
  by_cases hQg : g ⬝ᵥ (Q *ᵥ g) ≤ 0
  · have h1 := h 1
    linarith
  · push Not at hQg
    have ht := h ((g ⬝ᵥ g) / (g ⬝ᵥ (Q *ᵥ g)))
    have hcalc : -(((g ⬝ᵥ g) / (g ⬝ᵥ (Q *ᵥ g))) * (g ⬝ᵥ g)) +
        (1 / 2 : ℝ) * ((g ⬝ᵥ g) / (g ⬝ᵥ (Q *ᵥ g))) ^ 2 * (g ⬝ᵥ (Q *ᵥ g)) =
        -((g ⬝ᵥ g) ^ 2 / (2 * (g ⬝ᵥ (Q *ᵥ g)))) := by
      field_simp [hQg.ne']
      ring
    rw [hcalc] at ht
    have hpos : 0 < (g ⬝ᵥ g) ^ 2 / (2 * (g ⬝ᵥ (Q *ᵥ g))) := by positivity
    linarith

private lemma mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) {d : ι → ℝ} (hd : d ⬝ᵥ (Q *ᵥ d) = 0) :
    Q *ᵥ d = 0 := by
  have hSymm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.1
  apply eq_zero_of_quad_ineq (Q := Q)
  intro t
  have hpsd := dotProduct_mulVec_nonneg_of_posSemidef hQ (d - t • (Q *ᵥ d))
  have hsymm : d ⬝ᵥ (Q *ᵥ (Q *ᵥ d)) = (Q *ᵥ d) ⬝ᵥ (Q *ᵥ d) := by
    rw [dotProduct_mulVec_transpose_eq, hSymm.eq]
  have hexp : (d - t • (Q *ᵥ d)) ⬝ᵥ (Q *ᵥ (d - t • (Q *ᵥ d))) =
      d ⬝ᵥ (Q *ᵥ d) - 2 * (t * ((Q *ᵥ d) ⬝ᵥ (Q *ᵥ d))) +
        t ^ 2 * ((Q *ᵥ d) ⬝ᵥ (Q *ᵥ (Q *ᵥ d))) := by
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hsymm]
    ring
  rw [hexp, hd] at hpsd
  linarith

/-- First-order KKT characterization of `Optimization.IsQPEqSaddlePoint` when `Q` is positive
semidefinite: $z = (x, y)$ is a saddle point if and only if $A x = b$ and
$Q x + c - A^\top y = 0$. -/
theorem isQPEqSaddlePoint_iff {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ ι)
    (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    IsQPEqSaddlePoint Q c A b z ↔
      A *ᵥ z.fst.ofLp = b.ofLp ∧ Q *ᵥ z.fst.ofLp + c.ofLp - Aᵀ *ᵥ z.snd.ofLp = 0 := by
  have hSymm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.1
  rw [isQPEqSaddlePoint_def]
  constructor
  · intro h
    have hfeas : A *ᵥ z.fst.ofLp = b.ofLp := by
      let r : κ → ℝ := A *ᵥ z.fst.ofLp - b.ofLp
      have hy := h z.fst (z.snd - (EuclideanSpace.equiv κ ℝ).symm r)
      simp only [qpEqLagrangian_eq_dotProduct] at hy
      have hdot : (z.snd - (EuclideanSpace.equiv κ ℝ).symm r).ofLp ⬝ᵥ r =
          z.snd.ofLp ⬝ᵥ r - r ⬝ᵥ r := by
        change (z.snd.ofLp - r) ⬝ᵥ r = z.snd.ofLp ⬝ᵥ r - r ⬝ᵥ r
        exact sub_dotProduct z.snd.ofLp r r
      have hr : r ⬝ᵥ r ≤ 0 := by linarith
      exact sub_eq_zero.mp (eq_zero_of_dotProduct_self_nonpos hr)
    refine ⟨hfeas, ?_⟩
    let g : ι → ℝ := Q *ᵥ z.fst.ofLp + c.ofLp - Aᵀ *ᵥ z.snd.ofLp
    suffices hg : g = 0 from hg
    apply eq_zero_of_quad_ineq (Q := Q)
    intro t
    have hx := h (z.fst - t • (EuclideanSpace.equiv ι ℝ).symm g) z.snd
    simp only [qpEqLagrangian_eq_dotProduct, hfeas, sub_self, dotProduct_zero, sub_zero] at hx
    have hq := qpObj_sub_eq hSymm c.ofLp z.fst.ofLp
      ((z.fst - t • (EuclideanSpace.equiv ι ℝ).symm g).ofLp)
    have hdiff : (z.fst - t • (EuclideanSpace.equiv ι ℝ).symm g).ofLp - z.fst.ofLp = -(t • g) := by
      change (z.fst.ofLp - t • g) - z.fst.ofLp = -(t • g)
      abel
    have hAterm : z.snd.ofLp ⬝ᵥ
        (A *ᵥ (z.fst - t • (EuclideanSpace.equiv ι ℝ).symm g).ofLp - b.ofLp) =
        -(t * ((Aᵀ *ᵥ z.snd.ofLp) ⬝ᵥ g)) := by
      have hlin : A *ᵥ (z.fst - t • (EuclideanSpace.equiv ι ℝ).symm g).ofLp - b.ofLp =
          -(t • (A *ᵥ g)) := by
        change A *ᵥ (z.fst.ofLp - t • g) - b.ofLp = -(t • (A *ᵥ g))
        rw [mulVec_sub, hfeas, mulVec_smul]
        abel
      rw [hlin, dotProduct_neg, dotProduct_smul, smul_eq_mul, dotProduct_mulVec_transpose_eq]
    have hg_expand : (c.ofLp + Q *ᵥ z.fst.ofLp) ⬝ᵥ g - (Aᵀ *ᵥ z.snd.ofLp) ⬝ᵥ g = g ⬝ᵥ g := by
      rw [← sub_dotProduct]
      congr 1
      dsimp [g]
      abel
    have hquad : qpObj Q c.ofLp (z.fst - t • (EuclideanSpace.equiv ι ℝ).symm g).ofLp -
        qpObj Q c.ofLp z.fst.ofLp -
        z.snd.ofLp ⬝ᵥ (A *ᵥ (z.fst - t • (EuclideanSpace.equiv ι ℝ).symm g).ofLp - b.ofLp) =
        -(t * (g ⬝ᵥ g)) + (1 / 2 : ℝ) * t ^ 2 * (g ⬝ᵥ (Q *ᵥ g)) := by
      rw [hq, hdiff, hAterm]
      simp only [dotProduct_neg, dotProduct_smul, neg_dotProduct, smul_dotProduct,
        mulVec_neg, mulVec_smul, smul_eq_mul]
      rw [← hg_expand]
      ring
    linarith
  · rintro ⟨hfeas, hstat⟩ x y
    simp only [qpEqLagrangian_eq_dotProduct, hfeas, sub_self, dotProduct_zero, sub_zero]
    have hq := qpObj_sub_eq hSymm c.ofLp z.fst.ofLp x.ofLp
    have hAterm : z.snd.ofLp ⬝ᵥ (A *ᵥ x.ofLp - b.ofLp) =
        (Aᵀ *ᵥ z.snd.ofLp) ⬝ᵥ (x.ofLp - z.fst.ofLp) := by
      rw [← hfeas, ← mulVec_sub, dotProduct_mulVec_transpose_eq]
    have hlin : (c.ofLp + Q *ᵥ z.fst.ofLp) ⬝ᵥ (x.ofLp - z.fst.ofLp) -
        (Aᵀ *ᵥ z.snd.ofLp) ⬝ᵥ (x.ofLp - z.fst.ofLp) = 0 := by
      rw [← sub_dotProduct]
      have hzero : c.ofLp + Q *ᵥ z.fst.ofLp - Aᵀ *ᵥ z.snd.ofLp = 0 := by
        rw [add_comm c.ofLp, hstat]
      rw [hzero, zero_dotProduct]
    have hpsd := dotProduct_mulVec_nonneg_of_posSemidef hQ (x.ofLp - z.fst.ofLp)
    linarith

private lemma continuous_qpEqLagrangian_fst (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι)
    (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ) :
    Continuous (fun x : EuclideanSpace ℝ ι ↦ qpEqLagrangian Q c A b x y) := by
  simp only [qpEqLagrangian_eq_dotProduct]
  refine Continuous.sub ?_ ?_
  · exact (continuous_qpObj Q c.ofLp).comp (PiLp.continuous_ofLp 2 _)
  · refine continuous_finsetSum _ fun j _ ↦ Continuous.mul continuous_const ?_
    refine Continuous.sub ?_ continuous_const
    exact continuous_finsetSum _ fun i _ ↦
      Continuous.mul continuous_const ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

private lemma continuous_qpEqLagrangian_snd (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι)
    (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    Continuous (fun y : EuclideanSpace ℝ κ ↦ qpEqLagrangian Q c A b x y) := by
  simp only [qpEqLagrangian_eq_dotProduct]
  refine Continuous.sub continuous_const ?_
  exact continuous_finsetSum _ fun j _ ↦
    Continuous.mul ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)) continuous_const

/-- The equality-constrained QP saddle set `Optimization.qpEqSaddleSet` is closed. -/
theorem isClosed_qpEqSaddleSet (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) :
    IsClosed (qpEqSaddleSet Q c A b) := by
  have heq : qpEqSaddleSet Q c A b =
      ⋂ (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ),
        {z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) |
          qpEqLagrangian Q c A b z.fst y ≤ qpEqLagrangian Q c A b x z.snd} := by
    ext z
    simp [qpEqSaddleSet_def, isQPEqSaddlePoint_def]
  rw [heq]
  refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_le ?_ ?_
  · exact (continuous_qpEqLagrangian_fst Q c A b y).comp (WithLp.continuous_fst 2 _ _)
  · exact (continuous_qpEqLagrangian_snd Q c A b x).comp (WithLp.continuous_snd 2 _ _)

/-- Under `Q.PosSemidef`, the saddle set `Optimization.qpEqSaddleSet` is convex. -/
theorem convex_qpEqSaddleSet {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ ι)
    (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) :
    Convex ℝ (qpEqSaddleSet Q c A b) := by
  intro z₁ hz₁ z₂ hz₂ a₁ a₂ _ _ hab
  rw [mem_qpEqSaddleSet_iff, isQPEqSaddlePoint_iff hQ] at hz₁ hz₂ ⊢
  have hfst : (a₁ • z₁ + a₂ • z₂).fst.ofLp = a₁ • z₁.fst.ofLp + a₂ • z₂.fst.ofLp := rfl
  have hsnd : (a₁ • z₁ + a₂ • z₂).snd.ofLp = a₁ • z₁.snd.ofLp + a₂ • z₂.snd.ofLp := rfl
  rw [hfst, hsnd]
  constructor
  · rw [mulVec_add, mulVec_smul, mulVec_smul, hz₁.1, hz₂.1, ← add_smul, hab, one_smul]
  · have h1 : Q *ᵥ z₁.fst.ofLp - Aᵀ *ᵥ z₁.snd.ofLp = -c.ofLp := by
      ext i; have hi := congr_fun hz₁.2 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Pi.neg_apply] at hi ⊢
      linarith
    have h2 : Q *ᵥ z₂.fst.ofLp - Aᵀ *ᵥ z₂.snd.ofLp = -c.ofLp := by
      ext i; have hi := congr_fun hz₂.2 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Pi.neg_apply] at hi ⊢
      linarith
    ext i
    have hi1 := congr_fun h1 i
    have hi2 := congr_fun h2 i
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.neg_apply, Pi.zero_apply, smul_eq_mul] at hi1 hi2 ⊢
    calc a₁ * (Q *ᵥ z₁.fst.ofLp) i + a₂ * (Q *ᵥ z₂.fst.ofLp) i + c.ofLp i -
          (a₁ * (Aᵀ *ᵥ z₁.snd.ofLp) i + a₂ * (Aᵀ *ᵥ z₂.snd.ofLp) i)
        = a₁ * ((Q *ᵥ z₁.fst.ofLp) i - (Aᵀ *ᵥ z₁.snd.ofLp) i) +
          a₂ * ((Q *ᵥ z₂.fst.ofLp) i - (Aᵀ *ᵥ z₂.snd.ofLp) i) + c.ofLp i := by ring
      _ = a₁ * (-c.ofLp i) + a₂ * (-c.ofLp i) + c.ofLp i := by rw [hi1, hi2]
      _ = (1 - (a₁ + a₂)) * c.ofLp i := by ring
      _ = 0 := by rw [hab, sub_self, zero_mul]

/-- Proximal-smoothed primal-dual gap at `z` centered at reference point `zRef` with smoothing
modulus `ξ`:
$$G_\xi(z; z_{\mathrm{ref}}) = \sup_{\hat{z}} \Bigl( L(x, \hat{y}) - L(\hat{x}, y) -
  \tfrac{\xi}{2} \|\hat{z} - z_{\mathrm{ref}}\|_2^2 \Bigr).$$ -/
def qpSmoothedGap (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (ξ : ℝ)
    (z zRef : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) : ℝ :=
  ⨆ zHat : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ),
    (qpEqLagrangian Q c A b z.fst zHat.snd -
      qpEqLagrangian Q c A b zHat.fst z.snd -
      (ξ / 2) * ‖zHat - zRef‖ ^ 2)

/-- Defining formula for `Optimization.qpSmoothedGap`. -/
theorem qpSmoothedGap_def (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (ξ : ℝ)
    (z zRef : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    qpSmoothedGap Q c A b ξ z zRef =
      ⨆ zHat : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ),
        (qpEqLagrangian Q c A b z.fst zHat.snd -
          qpEqLagrangian Q c A b zHat.fst z.snd -
          (ξ / 2) * ‖zHat - zRef‖ ^ 2) := by
  rfl

/-- Under `Q.PosSemidef` and `0 < ξ`, the smoothed-gap supremand is bounded above on the entire
primal-dual space. -/
theorem bddAbove_qpSmoothedGap_range {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) {ξ : ℝ} (hξ : 0 < ξ)
    (z zRef : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    BddAbove (Set.range fun zHat : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) ↦
      qpEqLagrangian Q c A b z.fst zHat.snd -
        qpEqLagrangian Q c A b zHat.fst z.snd -
        (ξ / 2) * ‖zHat - zRef‖ ^ 2) := by
  have hSymm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.1
  let gx : EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm (Aᵀ *ᵥ z.snd.ofLp - Q *ᵥ zRef.fst.ofLp - c.ofLp)
  let gy : EuclideanSpace ℝ κ := -((EuclideanSpace.equiv κ ℝ).symm (A *ᵥ z.fst.ofLp) - b)
  refine ⟨qpEqLagrangian Q c A b z.fst zRef.snd - qpEqLagrangian Q c A b zRef.fst z.snd +
    (‖gx‖ ^ 2 + ‖gy‖ ^ 2) / (2 * ξ), ?_⟩
  rintro _ ⟨zHat, rfl⟩
  dsimp only
  let u : EuclideanSpace ℝ ι := zHat.fst - zRef.fst
  let v : EuclideanSpace ℝ κ := zHat.snd - zRef.snd
  have hnorm : ‖zHat - zRef‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 (zHat - zRef)
  have hy_diff : qpEqLagrangian Q c A b z.fst zHat.snd - qpEqLagrangian Q c A b z.fst zRef.snd =
      ⟪v, gy⟫_ℝ := by
    simp only [qpEqLagrangian_apply, gy, inner_neg_right]
    have hv : zHat.snd = zRef.snd + v := (add_sub_cancel zRef.snd zHat.snd).symm
    rw [hv, inner_add_left]
    ring
  have hx_diff : qpEqLagrangian Q c A b zRef.fst z.snd - qpEqLagrangian Q c A b zHat.fst z.snd ≤
      ⟪u, gx⟫_ℝ := by
    simp only [qpEqLagrangian_eq_dotProduct]
    have hu : zHat.fst.ofLp = zRef.fst.ofLp + u.ofLp := by
      change zHat.fst.ofLp = zRef.fst.ofLp + (zHat.fst.ofLp - zRef.fst.ofLp)
      abel
    have hq : qpObj Q c.ofLp zHat.fst.ofLp =
        qpObj Q c.ofLp zRef.fst.ofLp + (c.ofLp + Q *ᵥ zRef.fst.ofLp) ⬝ᵥ u.ofLp +
          (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (Q *ᵥ u.ofLp)) := by
      rw [hu, qpObj_add hSymm c.ofLp zRef.fst.ofLp u.ofLp]
    have hpsd := dotProduct_mulVec_nonneg_of_posSemidef hQ u.ofLp
    have hA : z.snd.ofLp ⬝ᵥ (A *ᵥ zHat.fst.ofLp - b.ofLp) -
        z.snd.ofLp ⬝ᵥ (A *ᵥ zRef.fst.ofLp - b.ofLp) =
        (Aᵀ *ᵥ z.snd.ofLp) ⬝ᵥ u.ofLp := by
      rw [← dotProduct_sub]
      have hsub : (A *ᵥ zHat.fst.ofLp - b.ofLp) - (A *ᵥ zRef.fst.ofLp - b.ofLp) = A *ᵥ u.ofLp := by
        rw [hu, mulVec_add]
        abel
      rw [hsub, dotProduct_mulVec_transpose_eq]
    have hinner : ⟪u, gx⟫_ℝ =
        (Aᵀ *ᵥ z.snd.ofLp) ⬝ᵥ u.ofLp - (c.ofLp + Q *ᵥ zRef.fst.ofLp) ⬝ᵥ u.ofLp := by
      rw [euclidean_inner_eq_dotProduct, dotProduct_comm]
      have hgx : gx.ofLp = Aᵀ *ᵥ z.snd.ofLp - (c.ofLp + Q *ᵥ zRef.fst.ofLp) := by
        change Aᵀ *ᵥ z.snd.ofLp - Q *ᵥ zRef.fst.ofLp - c.ofLp = _
        abel
      rw [hgx, sub_dotProduct]
    linarith
  have hu_quad : ⟪u, gx⟫_ℝ - (ξ / 2) * ‖u‖ ^ 2 ≤ ‖gx‖ ^ 2 / (2 * ξ) := by
    have hcs : ⟪u, gx⟫_ℝ ≤ ‖u‖ * ‖gx‖ := real_inner_le_norm u gx
    have hsq : 0 ≤ (ξ * ‖u‖ - ‖gx‖) ^ 2 := sq_nonneg _
    have h2xi : 0 < 2 * ξ := by positivity
    exact (le_div_iff₀ h2xi).mpr (by nlinarith)
  have hv_quad : ⟪v, gy⟫_ℝ - (ξ / 2) * ‖v‖ ^ 2 ≤ ‖gy‖ ^ 2 / (2 * ξ) := by
    have hcs : ⟪v, gy⟫_ℝ ≤ ‖v‖ * ‖gy‖ := real_inner_le_norm v gy
    have hsq : 0 ≤ (ξ * ‖v‖ - ‖gy‖) ^ 2 := sq_nonneg _
    have h2xi : 0 < 2 * ξ := by positivity
    exact (le_div_iff₀ h2xi).mpr (by nlinarith)
  rw [hnorm, add_div]
  linarith

/-- Any test point `zHat` gives a lower bound on `Optimization.qpSmoothedGap`. -/
theorem le_qpSmoothedGap {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ ι)
    (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) {ξ : ℝ} (hξ : 0 < ξ)
    (z zRef zHat : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    qpEqLagrangian Q c A b z.fst zHat.snd -
        qpEqLagrangian Q c A b zHat.fst z.snd -
        (ξ / 2) * ‖zHat - zRef‖ ^ 2 ≤
      qpSmoothedGap Q c A b ξ z zRef := by
  rw [qpSmoothedGap_def]
  exact le_ciSup (bddAbove_qpSmoothedGap_range hQ c A b hξ z zRef) zHat

/-- Upper-bound characterization of `Optimization.qpSmoothedGap` under `Q.PosSemidef` and
`0 < ξ`. -/
theorem qpSmoothedGap_le_iff {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ ι)
    (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) {ξ B : ℝ} (hξ : 0 < ξ)
    (z zRef : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    qpSmoothedGap Q c A b ξ z zRef ≤ B ↔
      ∀ zHat : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ),
        qpEqLagrangian Q c A b z.fst zHat.snd -
          qpEqLagrangian Q c A b zHat.fst z.snd -
          (ξ / 2) * ‖zHat - zRef‖ ^ 2 ≤ B := by
  constructor
  · intro hB zHat
    exact (le_qpSmoothedGap hQ c A b hξ z zRef zHat).trans hB
  · intro hB
    rw [qpSmoothedGap_def]
    exact ciSup_le hB

/-- Non-negativity of `Optimization.qpSmoothedGap` whenever `zRef` is a saddle point. -/
theorem qpSmoothedGap_nonneg {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ ι)
    (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) {ξ : ℝ} (hξ : 0 < ξ)
    (z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ))
    {zRef : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)}
    (hzRef : zRef ∈ qpEqSaddleSet Q c A b) :
    0 ≤ qpSmoothedGap Q c A b ξ z zRef := by
  have hle := le_qpSmoothedGap hQ c A b hξ z zRef zRef
  have hsad := hzRef z.fst z.snd
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, sub_zero] at hle
  linarith

/-- Invariance of `Optimization.qpSmoothedGap` with respect to the choice of saddle reference point
`z₁, z₂ ∈ qpEqSaddleSet Q c A b`. -/
theorem qpSmoothedGap_eq_of_mem_qpEqSaddleSet {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) {ξ : ℝ} (hξ : 0 < ξ)
    (z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ))
    {z₁ z₂ : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)}
    (hz₁ : z₁ ∈ qpEqSaddleSet Q c A b) (hz₂ : z₂ ∈ qpEqSaddleSet Q c A b) :
    qpSmoothedGap Q c A b ξ z z₁ = qpSmoothedGap Q c A b ξ z z₂ := by
  have hSymm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.1
  have h1 := (isQPEqSaddlePoint_iff hQ c A b z₁).mp hz₁
  have h2 := (isQPEqSaddlePoint_iff hQ c A b z₂).mp hz₂
  let dx : ι → ℝ := z₂.fst.ofLp - z₁.fst.ofLp
  let dy : κ → ℝ := z₂.snd.ofLp - z₁.snd.ofLp
  have hAdx : A *ᵥ dx = 0 := by
    dsimp [dx]; rw [mulVec_sub, h2.1, h1.1, sub_self]
  have hQdx_eq_ATdy : Q *ᵥ dx = Aᵀ *ᵥ dy := by
    dsimp [dx, dy]
    rw [mulVec_sub, mulVec_sub]
    ext i
    have hi1 := congr_fun h1.2 i
    have hi2 := congr_fun h2.2 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi1 hi2 ⊢
    linarith
  have hdQ : dx ⬝ᵥ (Q *ᵥ dx) = 0 := by
    rw [hQdx_eq_ATdy, dotProduct_comm, ← dotProduct_mulVec_transpose_eq, hAdx, dotProduct_zero]
  have hQdx : Q *ᵥ dx = 0 := mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero hQ hdQ
  have hATdy : Aᵀ *ᵥ dy = 0 := hQdx_eq_ATdy.symm.trans hQdx
  have hcdx : c.ofLp ⬝ᵥ dx = 0 := by
    have hc : c.ofLp = Aᵀ *ᵥ z₁.snd.ofLp - Q *ᵥ z₁.fst.ofLp := by
      ext i; have hi := congr_fun h1.2 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢; linarith
    rw [hc, sub_dotProduct, ← dotProduct_mulVec_transpose_eq, hAdx, dotProduct_zero, zero_sub]
    have ht2 : (Q *ᵥ z₁.fst.ofLp) ⬝ᵥ dx = z₁.fst.ofLp ⬝ᵥ (Q *ᵥ dx) := by
      rw [dotProduct_mulVec_transpose_eq, hSymm.eq]
    rw [ht2, hQdx, dotProduct_zero, neg_zero]
  have hbdy : dy ⬝ᵥ b.ofLp = 0 := by
    rw [← h1.1, dotProduct_mulVec_transpose_eq, hATdy, zero_dotProduct]
  have hshift : ∀ zHat : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ),
      qpEqLagrangian Q c A b z.fst (zHat + (z₂ - z₁)).snd -
        qpEqLagrangian Q c A b (zHat + (z₂ - z₁)).fst z.snd -
        (ξ / 2) * ‖(zHat + (z₂ - z₁)) - z₂‖ ^ 2 =
      qpEqLagrangian Q c A b z.fst zHat.snd -
        qpEqLagrangian Q c A b zHat.fst z.snd -
        (ξ / 2) * ‖zHat - z₁‖ ^ 2 := by
    intro zHat
    have hnorm : (zHat + (z₂ - z₁)) - z₂ = zHat - z₁ := by abel
    have hy_inv : qpEqLagrangian Q c A b z.fst (zHat + (z₂ - z₁)).snd =
        qpEqLagrangian Q c A b z.fst zHat.snd := by
      simp only [qpEqLagrangian_eq_dotProduct]
      have hsnd : (zHat + (z₂ - z₁)).snd.ofLp = zHat.snd.ofLp + dy := rfl
      have hdy : dy ⬝ᵥ (A *ᵥ z.fst.ofLp - b.ofLp) = 0 := by
        rw [dotProduct_sub, dotProduct_mulVec_transpose_eq, hATdy, zero_dotProduct, hbdy, sub_self]
      rw [hsnd, add_dotProduct, hdy, add_zero]
    have hx_inv : qpEqLagrangian Q c A b (zHat + (z₂ - z₁)).fst z.snd =
        qpEqLagrangian Q c A b zHat.fst z.snd := by
      simp only [qpEqLagrangian_eq_dotProduct]
      have hfst : (zHat + (z₂ - z₁)).fst.ofLp = zHat.fst.ofLp + dx := rfl
      rw [hfst, qpObj_add hSymm c.ofLp zHat.fst.ofLp dx]
      have hQterm : (c.ofLp + Q *ᵥ zHat.fst.ofLp) ⬝ᵥ dx = 0 := by
        rw [add_dotProduct, hcdx, zero_add, dotProduct_comm, dotProduct_mulVec_transpose_eq,
          hSymm.eq, hQdx, zero_dotProduct]
      rw [hQterm, hdQ, mulVec_add, hAdx, add_zero]
      simp only [mul_zero, add_zero]
    rw [hnorm, hy_inv, hx_inv]
  apply le_antisymm
  · rw [qpSmoothedGap_le_iff hQ c A b hξ]
    intro zHat
    rw [← hshift zHat]
    exact le_qpSmoothedGap hQ c A b hξ z z₂ (zHat + (z₂ - z₁))
  · rw [qpSmoothedGap_le_iff hQ c A b hξ]
    intro zHat
    have hsub : (zHat - (z₂ - z₁)) + (z₂ - z₁) = zHat := sub_add_cancel zHat (z₂ - z₁)
    have h := le_qpSmoothedGap hQ c A b hξ z z₁ (zHat - (z₂ - z₁))
    rw [← hshift (zHat - (z₂ - z₁)), hsub] at h
    exact h

/-- Quadratic growth of `Optimization.qpSmoothedGap` with modulus `α` and smoothing parameter `ξ`
on a subset `S` of the primal-dual space. -/
def HasSmoothedGapQuadGrowth (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (A : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) (ξ α : ℝ)
    (S : Set (WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ))) : Prop :=
  0 < ξ ∧ 0 < α ∧
    ∀ z ∈ S, ∀ zStar ∈ qpEqSaddleSet Q c A b,
      α * Metric.infDist z (qpEqSaddleSet Q c A b) ^ 2 ≤ qpSmoothedGap Q c A b ξ z zStar

/-- Defining formula for `Optimization.HasSmoothedGapQuadGrowth`. -/
theorem hasSmoothedGapQuadGrowth_def (Q : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι)
    (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) (ξ α : ℝ)
    (S : Set (WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ))) :
    HasSmoothedGapQuadGrowth Q c A b ξ α S =
      (0 < ξ ∧ 0 < α ∧
        ∀ z ∈ S, ∀ zStar ∈ qpEqSaddleSet Q c A b,
          α * Metric.infDist z (qpEqSaddleSet Q c A b) ^ 2 ≤ qpSmoothedGap Q c A b ξ z zStar) := by
  rfl

@[simp, grind =]
theorem hasSmoothedGapQuadGrowth_iff {Q : Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι}
    {A : Matrix κ ι ℝ} {b : EuclideanSpace ℝ κ} {ξ α : ℝ}
    {S : Set (WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ))} :
    HasSmoothedGapQuadGrowth Q c A b ξ α S ↔
      0 < ξ ∧ 0 < α ∧
        ∀ z ∈ S, ∀ zStar ∈ qpEqSaddleSet Q c A b,
          α * Metric.infDist z (qpEqSaddleSet Q c A b) ^ 2 ≤ qpSmoothedGap Q c A b ξ z zStar := by
  rfl

end SaddleAndGap

/-! ### Concrete `Fin 2` Quadratic Growth and Sharpness Witnesses -/

private lemma posSemidef_one_fin2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one, fun x ↦ ?_⟩
  simp only [star_trivial, one_mulVec]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma qpEqSaddleSet_one_zero_fin2 :
    qpEqSaddleSet (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 = {0} := by
  have hQ := posSemidef_one_fin2
  ext z
  rw [mem_qpEqSaddleSet_iff, isQPEqSaddlePoint_iff hQ, Set.mem_singleton_iff]
  rw [one_mulVec, transpose_one, one_mulVec]
  constructor
  · rintro ⟨hx, hy⟩
    have hx0 : z.fst = 0 := by ext i; exact congr_fun hx i
    have hy0 : z.snd = 0 := by
      ext i
      have hi := congr_fun hy i
      have hxi := congr_fun hx i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, PiLp.zero_apply] at hi hxi ⊢
      linarith
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext hx0 hy0
  · rintro rfl
    simp

/-- Global quadratic growth witness on `Fin 2`: for `Q = 1`, `A = 1`, `c = 0`, and `b = 0`,
`Optimization.qpEqSaddleSet` is `{0}` and `Optimization.HasSmoothedGapQuadGrowth` holds globally on
`Set.univ` with smoothing modulus `ξ = 1` and growth constant `α = 1 / 4`. -/
theorem exists_hasSmoothedGapQuadGrowth_fin2 :
    ∃ (Q A : Matrix (Fin 2) (Fin 2) ℝ) (c b : EuclideanSpace ℝ (Fin 2)),
      Q = 1 ∧ A = 1 ∧ c = 0 ∧ b = 0 ∧
      Q.PosSemidef ∧
      qpEqSaddleSet Q c A b = {0} ∧
      HasSmoothedGapQuadGrowth Q c A b 1 (1 / 4) Set.univ := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let c : EuclideanSpace ℝ (Fin 2) := 0
  let b : EuclideanSpace ℝ (Fin 2) := 0
  have hQ : Q.PosSemidef := posSemidef_one_fin2
  have hsaddle_eq : qpEqSaddleSet Q c A b = {0} := qpEqSaddleSet_one_zero_fin2
  refine ⟨Q, A, c, b, rfl, rfl, rfl, rfl, hQ, hsaddle_eq, ?_⟩
  refine ⟨by norm_num, by norm_num, fun z _ zStar hzStar ↦ ?_⟩
  have hzStar0 : zStar = 0 := by rw [hsaddle_eq] at hzStar; exact hzStar
  subst hzStar0
  rw [hsaddle_eq, Metric.infDist_singleton, dist_zero_right]
  let zHat : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 ((1 / 2 : ℝ) • z.snd, -z.fst)
  have hle := le_qpSmoothedGap hQ c A b (by norm_num : (0 : ℝ) < 1) z 0 zHat
  have hqpObj_eq : ∀ u : EuclideanSpace ℝ (Fin 2),
      qpObj Q c.ofLp u.ofLp = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
    intro u
    dsimp [Q, c]
    rw [qpObj_zero_grad, one_mulVec, ← euclidean_inner_eq_dotProduct,
      real_inner_self_eq_norm_sq]
  have hL1 : qpEqLagrangian Q c A b z.fst zHat.snd = (3 / 2 : ℝ) * ‖z.fst‖ ^ 2 := by
    rw [qpEqLagrangian_apply, hqpObj_eq]
    change (1 / 2 : ℝ) * ‖z.fst‖ ^ 2 -
      ⟪-z.fst, (EuclideanSpace.equiv (Fin 2) ℝ).symm (1 *ᵥ z.fst.ofLp) - 0⟫_ℝ = _
    rw [one_mulVec, sub_zero]
    have hid : (EuclideanSpace.equiv (Fin 2) ℝ).symm z.fst.ofLp = z.fst := rfl
    rw [hid, inner_neg_left, real_inner_self_eq_norm_sq]
    ring
  have hL2 : qpEqLagrangian Q c A b zHat.fst z.snd = -(3 / 8 : ℝ) * ‖z.snd‖ ^ 2 := by
    rw [qpEqLagrangian_apply, hqpObj_eq]
    change (1 / 2 : ℝ) * ‖(1 / 2 : ℝ) • z.snd‖ ^ 2 -
      ⟪z.snd, (EuclideanSpace.equiv (Fin 2) ℝ).symm (1 *ᵥ ((1 / 2 : ℝ) • z.snd).ofLp) - 0⟫_ℝ = _
    rw [one_mulVec, sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsm : (EuclideanSpace.equiv (Fin 2) ℝ).symm ((1 / 2 : ℝ) • z.snd).ofLp =
        (1 / 2 : ℝ) • z.snd := rfl
    rw [hsm, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hzHat_norm : ‖zHat - 0‖ ^ 2 = (1 / 4 : ℝ) * ‖z.snd‖ ^ 2 + ‖z.fst‖ ^ 2 := by
    rw [sub_zero, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(1 / 2 : ℝ) • z.snd‖ ^ 2 + ‖-z.fst‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), norm_neg]
    ring
  have hz_norm : ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 z
  rw [hL1, hL2, hzHat_norm] at hle
  nlinarith [sq_nonneg ‖z.fst‖]

/-- Sharpness witness for strict positivity `0 < ξ` in `Optimization.bddAbove_qpSmoothedGap_range`:
when `ξ = 0`, even with `Q = 1` positive semidefinite and `zRef ∈ qpEqSaddleSet Q c A b`, the
unsmoothed supremand range is not bounded above at any infeasible primal iterate `A x ≠ b`. -/
theorem exists_not_bddAbove_qpSmoothedGap_zero_fin2 :
    ∃ (Q A : Matrix (Fin 2) (Fin 2) ℝ) (c b : EuclideanSpace ℝ (Fin 2))
      (z zRef : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))),
      Q.PosSemidef ∧
      zRef ∈ qpEqSaddleSet Q c A b ∧
      ¬ BddAbove (Set.range fun zHat :
          WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦
        qpEqLagrangian Q c A b z.fst zHat.snd -
          qpEqLagrangian Q c A b zHat.fst z.snd -
          ((0 : ℝ) / 2) * ‖zHat - zRef‖ ^ 2) := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let c : EuclideanSpace ℝ (Fin 2) := 0
  let b : EuclideanSpace ℝ (Fin 2) := 0
  let x₀ : EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ if i = 0 then 1 else 0)
  let z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 (x₀, 0)
  have hQ : Q.PosSemidef := posSemidef_one_fin2
  have hz0 : (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ∈
      qpEqSaddleSet Q c A b := by
    rw [qpEqSaddleSet_one_zero_fin2]
    exact Set.mem_singleton 0
  refine ⟨Q, A, c, b, z, 0, hQ, hz0, ?_⟩
  rintro ⟨B, hB⟩
  let yHat : EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ if i = 0 then -B else 0)
  let zHat : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 (0, yHat)
  have hle := hB (Set.mem_range_self zHat)
  have hL1 : qpEqLagrangian Q c A b z.fst zHat.snd = 1 / 2 + B := by
    rw [qpEqLagrangian_eq_dotProduct]
    simp [Q, A, c, b, z, x₀, zHat, yHat, qpObj_def, mulVec, dotProduct]
  have hL2 : qpEqLagrangian Q c A b zHat.fst z.snd = 0 := by
    rw [qpEqLagrangian_eq_dotProduct]
    simp [Q, A, c, b, z, zHat, qpObj_def]
  rw [hL1, hL2] at hle
  linarith

end Optimization
