module

public import PaperLib.Optimization.NonlinearProgramming.ParametricQuadratic.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Optimization.IntegerProgramming.Basic
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Parametric Right-Hand-Side Linear Programming and Piecewise-Affine Value Functions

Foundational theory of multiparametric right-hand-side (mpLP) linear programs
$$\min_{z \in \mathbb{R}^{\iota_z}} \; c^\top z \qquad \text{subject to} \qquad G z \le W + S x$$
built on `PaperLib.Optimization.IsMPQPFeasible`, `PaperLib.Optimization.mpqpFeasibleSet`, and
`PaperLib.Optimization.mpqpFeasibleParams` from
`PaperLib.Optimization.NonlinearProgramming.ParametricQuadratic.Basic`:

1. **Parametric RHS optimal value and optimality**: primal optimality predicate
   `LinearProgramming.IsRHSOptimal` and optimal value function `LinearProgramming.rhsLPVal`.
2. **Polyhedral epigraph, primal attainment, and finite affine supremum representation**:
   epigraph polyhedrality (`LinearProgramming.isConvexPolyhedron_rhsLPEpigraph`), primal optimal
   attainment whenever `rhsLPVal` is bounded below
   (`LinearProgramming.exists_isRHSOptimal_of_bddBelow`), representation of `rhsLPVal` as a finite
   pointwise maximum of affine functions
   (`LinearProgramming.exists_finset_affine_sup_eq_rhsLPVal`), convexity
   (`LinearProgramming.convexOn_rhsLPVal`), and continuity
   (`LinearProgramming.continuousOn_rhsLPVal`), together with uniform dual-feasibility lower
   bounds (`LinearProgramming.bddBelow_rhsLP_of_dualFeasible`).
3. **Concrete non-vacuity and sharpness witnesses**: an explicit two-variable 1D parametric LP
   ($\min \{z_0 + 2 z_1 : z_0 + z_1 \ge x,\; z_0 \ge 0,\; z_1 \ge 0\}$) with piecewise-affine
   value function $\max(0, x)$, and a sharpness witness showing that `BddBelow` is required for
   attainment.

## Main declarations

- `LinearProgramming.rhsLPVal`, `rhsLPVal_def`, `LinearProgramming.IsRHSOptimal`,
  `isRHSOptimal_def`, `isRHSOptimal_iff`, `IsRHSOptimal.feasible`,
  `IsRHSOptimal.le_of_feasible`, `rhsLPVal_le_of_isMPQPFeasible`, `rhsLPVal_eq_of_isRHSOptimal`.
- `LinearProgramming.rhsLPEpigraph`, `rhsLPEpigraph_def`, `mem_rhsLPEpigraph_iff`,
  `LinearProgramming.isConvexPolyhedron_rhsLPEpigraph`,
  `LinearProgramming.exists_isRHSOptimal_of_bddBelow`,
  `LinearProgramming.exists_finset_affine_sup_eq_rhsLPVal`,
  `LinearProgramming.convexOn_rhsLPVal`, `LinearProgramming.continuousOn_rhsLPVal`,
  `LinearProgramming.bddBelow_rhsLP_of_dualFeasible`,
  `LinearProgramming.convexOn_rhsLPVal_of_dualFeasible`,
  `LinearProgramming.continuousOn_rhsLPVal_of_dualFeasible`.
- `LinearProgramming.rhsLPVal_twoVar_witness`,
  `LinearProgramming.not_exists_isRHSOptimal_unbounded_fin1`.
-/

public section

open Matrix Set
open scoped Topology BigOperators

namespace LinearProgramming

/-! ### Parametric Right-Hand-Side Linear Programming Definitions and Basic APIs -/

section ParametricRHSDefs

variable {ιz ιx ιq : Type*} [Fintype ιz] [Fintype ιx]

/-- Optimal value function
$V^*(x) = \inf \{c^\top z \mid G z \le W + S x\}$ of a parametric RHS linear program. -/
@[expose] noncomputable def rhsLPVal (c : ιz → ℝ) (G : Matrix ιq ιz ℝ) (W : ιq → ℝ)
    (S : Matrix ιq ιx ℝ) (x : ιx → ℝ) : ℝ :=
  sInf {v | ∃ z, PaperLib.Optimization.IsMPQPFeasible G W S x z ∧ c ⬝ᵥ z = v}

/-- Definitional unfolding of `LinearProgramming.rhsLPVal`. -/
lemma rhsLPVal_def (c : ιz → ℝ) (G : Matrix ιq ιz ℝ) (W : ιq → ℝ)
    (S : Matrix ιq ιx ℝ) (x : ιx → ℝ) :
    rhsLPVal c G W S x =
      sInf {v | ∃ z, PaperLib.Optimization.IsMPQPFeasible G W S x z ∧ c ⬝ᵥ z = v} := rfl

/-- Global primal optimality predicate for the parametric RHS linear program at parameter `x`
and decision `z`. -/
@[expose] def IsRHSOptimal (c : ιz → ℝ) (G : Matrix ιq ιz ℝ) (W : ιq → ℝ)
    (S : Matrix ιq ιx ℝ) (x : ιx → ℝ) (z : ιz → ℝ) : Prop :=
  PaperLib.Optimization.IsMPQPFeasible G W S x z ∧
    ∀ w, PaperLib.Optimization.IsMPQPFeasible G W S x w → c ⬝ᵥ z ≤ c ⬝ᵥ w

/-- Definitional unfolding of `LinearProgramming.IsRHSOptimal`. -/
lemma isRHSOptimal_def (c : ιz → ℝ) (G : Matrix ιq ιz ℝ) (W : ιq → ℝ)
    (S : Matrix ιq ιx ℝ) (x : ιx → ℝ) (z : ιz → ℝ) :
    IsRHSOptimal c G W S x z =
      (PaperLib.Optimization.IsMPQPFeasible G W S x z ∧
        ∀ w, PaperLib.Optimization.IsMPQPFeasible G W S x w → c ⬝ᵥ z ≤ c ⬝ᵥ w) := rfl

@[simp, grind =]
lemma isRHSOptimal_iff {c : ιz → ℝ} {G : Matrix ιq ιz ℝ} {W : ιq → ℝ}
    {S : Matrix ιq ιx ℝ} {x : ιx → ℝ} {z : ιz → ℝ} :
    IsRHSOptimal c G W S x z ↔
      PaperLib.Optimization.IsMPQPFeasible G W S x z ∧
        ∀ w, PaperLib.Optimization.IsMPQPFeasible G W S x w → c ⬝ᵥ z ≤ c ⬝ᵥ w :=
  Iff.rfl

/-- Primal feasibility projection from `LinearProgramming.IsRHSOptimal`. -/
theorem IsRHSOptimal.feasible {c : ιz → ℝ} {G : Matrix ιq ιz ℝ} {W : ιq → ℝ}
    {S : Matrix ιq ιx ℝ} {x : ιx → ℝ} {z : ιz → ℝ} (h : IsRHSOptimal c G W S x z) :
    PaperLib.Optimization.IsMPQPFeasible G W S x z := h.1

/-- Optimality inequality projection from `LinearProgramming.IsRHSOptimal`. -/
theorem IsRHSOptimal.le_of_feasible {c : ιz → ℝ} {G : Matrix ιq ιz ℝ} {W : ιq → ℝ}
    {S : Matrix ιq ιx ℝ} {x : ιx → ℝ} {z w : ιz → ℝ}
    (h : IsRHSOptimal c G W S x z) (hw : PaperLib.Optimization.IsMPQPFeasible G W S x w) :
    c ⬝ᵥ z ≤ c ⬝ᵥ w :=
  h.2 w hw

/-- When the feasible objective set is bounded below, `rhsLPVal` bounds `c ⬝ᵥ z` from below at
every feasible decision `z`. -/
theorem rhsLPVal_le_of_isMPQPFeasible {c : ιz → ℝ} {G : Matrix ιq ιz ℝ} {W : ιq → ℝ}
    {S : Matrix ιq ιx ℝ} {x : ιx → ℝ} {z : ιz → ℝ}
    (hbdd : BddBelow {v | ∃ w, PaperLib.Optimization.IsMPQPFeasible G W S x w ∧ c ⬝ᵥ w = v})
    (hz : PaperLib.Optimization.IsMPQPFeasible G W S x z) :
    rhsLPVal c G W S x ≤ c ⬝ᵥ z :=
  csInf_le hbdd ⟨z, hz, rfl⟩

/-- At any optimal decision `z`, `rhsLPVal` equals `c ⬝ᵥ z`. -/
theorem rhsLPVal_eq_of_isRHSOptimal {c : ιz → ℝ} {G : Matrix ιq ιz ℝ} {W : ιq → ℝ}
    {S : Matrix ιq ιx ℝ} {x : ιx → ℝ} {z : ιz → ℝ}
    (hz : IsRHSOptimal c G W S x z) :
    rhsLPVal c G W S x = c ⬝ᵥ z := by
  have hbdd : BddBelow {v | ∃ w, PaperLib.Optimization.IsMPQPFeasible G W S x w ∧ c ⬝ᵥ w = v} :=
    ⟨c ⬝ᵥ z, by rintro v ⟨w, hw, rfl⟩; exact hz.le_of_feasible hw⟩
  exact le_antisymm (rhsLPVal_le_of_isMPQPFeasible hbdd hz.feasible)
    (le_csInf ⟨c ⬝ᵥ z, z, hz.feasible, rfl⟩ (by rintro v ⟨w, hw, rfl⟩; exact hz.le_of_feasible hw))

end ParametricRHSDefs

/-! ### Polyhedral Epigraph, Attainment, and Piecewise-Affine Value Function -/

section ParametricRHSPolyhedral

variable {ιz ιx ιq : Type*} [Fintype ιz] [Fintype ιx]

/-- Epigraph set $\{(x, t) \in \mathbb{R}^{\iota_x} \times \mathbb{R} \mid \exists z,\;
G z \le W + S x \text{ and } c^\top z \le t\}$ of a parametric RHS linear program. -/
@[expose] def rhsLPEpigraph (c : ιz → ℝ) (G : Matrix ιq ιz ℝ) (W : ιq → ℝ)
    (S : Matrix ιq ιx ℝ) : Set ((ιx → ℝ) × ℝ) :=
  {(x, t) | ∃ z, PaperLib.Optimization.IsMPQPFeasible G W S x z ∧ c ⬝ᵥ z ≤ t}

/-- Definitional unfolding of `LinearProgramming.rhsLPEpigraph`. -/
lemma rhsLPEpigraph_def (c : ιz → ℝ) (G : Matrix ιq ιz ℝ) (W : ιq → ℝ)
    (S : Matrix ιq ιx ℝ) :
    rhsLPEpigraph c G W S =
      {(x, t) | ∃ z, PaperLib.Optimization.IsMPQPFeasible G W S x z ∧ c ⬝ᵥ z ≤ t} := rfl

@[simp, grind =]
lemma mem_rhsLPEpigraph_iff {c : ιz → ℝ} {G : Matrix ιq ιz ℝ} {W : ιq → ℝ}
    {S : Matrix ιq ιx ℝ} {p : (ιx → ℝ) × ℝ} :
    p ∈ rhsLPEpigraph c G W S ↔
      ∃ z, PaperLib.Optimization.IsMPQPFeasible G W S p.1 z ∧ c ⬝ᵥ z ≤ p.2 := Iff.rfl

private def augEpigraphG (c : ιz → ℝ) (G : Matrix ιq ιz ℝ) : Matrix (ιq ⊕ Unit) ιz ℝ :=
  Matrix.of fun r j ↦ match r with
    | Sum.inl i => G i j
    | Sum.inr () => c j

private def augEpigraphW (W : ιq → ℝ) : ιq ⊕ Unit → ℝ :=
  Sum.elim W (fun _ ↦ 0)

private def augEpigraphS (S : Matrix ιq ιx ℝ) : Matrix (ιq ⊕ Unit) (ιx ⊕ Unit) ℝ :=
  Matrix.of fun r k ↦ match r, k with
    | Sum.inl i, Sum.inl j => S i j
    | Sum.inl _, Sum.inr () => 0
    | Sum.inr (), Sum.inl _ => 0
    | Sum.inr (), Sum.inr () => 1

private lemma augEpigraph_feasible_iff (c : ιz → ℝ) (G : Matrix ιq ιz ℝ) (W : ιq → ℝ)
    (S : Matrix ιq ιx ℝ) (x : ιx → ℝ) (t : ℝ) (z : ιz → ℝ) :
    PaperLib.Optimization.IsMPQPFeasible (augEpigraphG c G) (augEpigraphW W) (augEpigraphS S)
      (Sum.elim x (fun _ ↦ t)) z ↔
      PaperLib.Optimization.IsMPQPFeasible G W S x z ∧ c ⬝ᵥ z ≤ t := by
  rw [PaperLib.Optimization.isMPQPFeasible_iff, PaperLib.Optimization.isMPQPFeasible_iff,
    Sum.forall]
  refine and_congr (forall_congr' fun i ↦ ?_) ?_
  · have hG : (augEpigraphG c G *ᵥ z) (Sum.inl i) = (G *ᵥ z) i := rfl
    have hS : (augEpigraphS S *ᵥ Sum.elim x (fun _ ↦ t)) (Sum.inl i) = (S *ᵥ x) i := by
      simp [mulVec, dotProduct, augEpigraphS, Fintype.sum_sum_type]
    rw [hG, augEpigraphW, Sum.elim_inl, hS]
  · refine ⟨fun h ↦ ?_, fun h u ↦ ?_⟩
    · have h0 := h ()
      have hG : (augEpigraphG c G *ᵥ z) (Sum.inr ()) = c ⬝ᵥ z := rfl
      have hS : (augEpigraphS S *ᵥ Sum.elim x (fun _ ↦ t)) (Sum.inr ()) = t := by
        simp [mulVec, dotProduct, augEpigraphS, Fintype.sum_sum_type]
      rw [hG, augEpigraphW, Sum.elim_inr, zero_add, hS] at h0
      exact h0
    · cases u
      have hG : (augEpigraphG c G *ᵥ z) (Sum.inr ()) = c ⬝ᵥ z := rfl
      have hS : (augEpigraphS S *ᵥ Sum.elim x (fun _ ↦ t)) (Sum.inr ()) = t := by
        simp [mulVec, dotProduct, augEpigraphS, Fintype.sum_sum_type]
      rw [hG, augEpigraphW, Sum.elim_inr, zero_add, hS]
      exact h

private def prodToSumAffine (ιx : Type*) : ((ιx → ℝ) × ℝ) →ᴬ[ℝ] ((ιx ⊕ Unit) → ℝ) :=
  { toFun := fun p ↦ Sum.elim p.1 (fun _ ↦ p.2)
    linear :=
      { toFun := fun p ↦ Sum.elim p.1 (fun _ ↦ p.2)
        map_add' := fun p q ↦ by ext (j | ⟨⟩) <;> simp
        map_smul' := fun a p ↦ by ext (j | ⟨⟩) <;> simp }
    map_vadd' := fun p q ↦ by ext (j | ⟨⟩) <;> simp
    cont := continuous_pi fun k ↦ match k with
      | Sum.inl j => (continuous_apply j).comp continuous_fst
      | Sum.inr () => continuous_snd }

/-- When `ιq` is finite, the epigraph `rhsLPEpigraph c G W S` of a parametric RHS linear program is
a convex polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem isConvexPolyhedron_rhsLPEpigraph [Finite ιq]
    (c : ιz → ℝ) (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) :
    TauCeti.IsConvexPolyhedron (rhsLPEpigraph c G W S) := by
  have hpoly : TauCeti.IsConvexPolyhedron
      (PaperLib.Optimization.mpqpFeasibleParams
        (augEpigraphG c G) (augEpigraphW W) (augEpigraphS S)) :=
    PaperLib.Optimization.isConvexPolyhedron_mpqpFeasibleParams _ _ _
  have hpre : (prodToSumAffine ιx) ⁻¹'
      PaperLib.Optimization.mpqpFeasibleParams
        (augEpigraphG c G) (augEpigraphW W) (augEpigraphS S) =
      rhsLPEpigraph c G W S := by
    ext ⟨x, t⟩
    simp only [Set.mem_preimage, PaperLib.Optimization.mem_mpqpFeasibleParams_iff,
      mem_rhsLPEpigraph_iff]
    change (∃ z, PaperLib.Optimization.IsMPQPFeasible
      (augEpigraphG c G) (augEpigraphW W) (augEpigraphS S)
      (Sum.elim x fun _ ↦ t) z) ↔ ∃ z, PaperLib.Optimization.IsMPQPFeasible G W S x z ∧ c ⬝ᵥ z ≤ t
    simp only [augEpigraph_feasible_iff]
  rw [← hpre]
  exact hpoly.preimage (prodToSumAffine ιx)

/-- Whenever `x ∈ PaperLib.Optimization.mpqpFeasibleParams G W S` and the feasible objective set is
bounded below, the parametric RHS linear program attains its optimal value `rhsLPVal c G W S x`. -/
theorem exists_isRHSOptimal_of_bddBelow [Finite ιq]
    {c : ιz → ℝ} {G : Matrix ιq ιz ℝ} {W : ιq → ℝ} {S : Matrix ιq ιx ℝ}
    {x : ιx → ℝ} (hx : x ∈ PaperLib.Optimization.mpqpFeasibleParams G W S)
    (hbdd : BddBelow {v | ∃ z, PaperLib.Optimization.IsMPQPFeasible G W S x z ∧ c ⬝ᵥ z = v}) :
    ∃ z, IsRHSOptimal c G W S x z ∧ c ⬝ᵥ z = rhsLPVal c G W S x := by
  let V : Set ℝ := {v | ∃ z, PaperLib.Optimization.IsMPQPFeasible G W S x z ∧ c ⬝ᵥ z = v}
  let Ex : Set ℝ := {t | ∃ z, PaperLib.Optimization.IsMPQPFeasible G W S x z ∧ c ⬝ᵥ z ≤ t}
  obtain ⟨z₀, hz₀⟩ := PaperLib.Optimization.mem_mpqpFeasibleParams_iff.mp hx
  have hV_ne : V.Nonempty := ⟨c ⬝ᵥ z₀, z₀, hz₀, rfl⟩
  have hV_sub_Ex : V ⊆ Ex := by
    rintro v ⟨z, hz, rfl⟩
    exact ⟨z, hz, le_rfl⟩
  have hEx_ne : Ex.Nonempty := hV_ne.mono hV_sub_Ex
  have hEx_bdd : BddBelow Ex := by
    obtain ⟨b, hb⟩ := hbdd
    refine ⟨b, ?_⟩
    rintro t ⟨z, hz, hzt⟩
    exact (hb ⟨z, hz, rfl⟩).trans hzt
  have hinf_eq : sInf Ex = sInf V := by
    refine le_antisymm (csInf_le_csInf hEx_bdd hV_ne hV_sub_Ex) (le_csInf hEx_ne ?_)
    rintro t ⟨z, hz, hzt⟩
    exact (csInf_le hbdd ⟨z, hz, rfl⟩).trans hzt
  have hEx_closed : IsClosed Ex := by
    have hepi : IsClosed (rhsLPEpigraph c G W S) :=
      (isConvexPolyhedron_rhsLPEpigraph c G W S).isClosed
    have hpre : (fun t : ℝ ↦ (x, t)) ⁻¹' rhsLPEpigraph c G W S = Ex := by
      ext t
      simp only [Set.mem_preimage, mem_rhsLPEpigraph_iff, Ex, Set.mem_ofPred_eq]
    rw [← hpre]
    exact hepi.preimage (continuous_const.prodMk continuous_id)
  have hmem : sInf Ex ∈ Ex := hEx_closed.csInf_mem hEx_ne hEx_bdd
  rw [hinf_eq] at hmem
  obtain ⟨z, hz, hzle⟩ := hmem
  have hz_opt : IsRHSOptimal c G W S x z :=
    ⟨hz, fun w hw ↦ hzle.trans (csInf_le hbdd ⟨w, hw, rfl⟩)⟩
  refine ⟨z, hz_opt, ?_⟩
  exact le_antisymm hzle (csInf_le hbdd ⟨z, hz, rfl⟩)

private lemma transpose_mulVec_dotProduct_rhs {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (u : α → ℝ) (v : β → ℝ) :
    (Aᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]

/-- On any nonempty subset `D ⊆ PaperLib.Optimization.mpqpFeasibleParams G W S` where the LP is
bounded below, `rhsLPVal c G W S` agrees on `D` with the finite pointwise maximum of a nonempty
`Finset` of affine functions `x ↦ a ⬝ᵥ x + b`. -/
theorem exists_finset_affine_sup_eq_rhsLPVal [Finite ιq]
    {c : ιz → ℝ} {G : Matrix ιq ιz ℝ} {W : ιq → ℝ} {S : Matrix ιq ιx ℝ}
    {D : Set (ιx → ℝ)} (hD_ne : D.Nonempty)
    (hD_sub : D ⊆ PaperLib.Optimization.mpqpFeasibleParams G W S)
    (hbdd : ∀ x ∈ D,
      BddBelow {v | ∃ z, PaperLib.Optimization.IsMPQPFeasible G W S x z ∧ c ⬝ᵥ z = v}) :
    ∃ (J : Finset ((ιx → ℝ) × ℝ)) (hJ : J.Nonempty),
      ∀ x ∈ D, rhsLPVal c G W S x = Finset.sup' J hJ (fun ab ↦ ab.1 ⬝ᵥ x + ab.2) := by
  classical
  let _ := Fintype.ofFinite ιq
  let G' := augEpigraphG c G
  let W' := augEpigraphW W
  let S' := augEpigraphS S
  let φ : (ιq ⊕ Unit) ⊕ ιz ⊕ ιz → Module.Dual ℝ ((ιq ⊕ Unit) → ℝ) :=
    Sum.elim (fun i ↦ (LinearMap.proj i : Module.Dual ℝ ((ιq ⊕ Unit) → ℝ)))
      (Sum.elim (fun j ↦ (LinearMap.proj j : Module.Dual ℝ (ιz → ℝ)) ∘ₗ G'ᵀ.mulVecLin)
        (fun j ↦ -((LinearMap.proj j : Module.Dual ℝ (ιz → ℝ)) ∘ₗ G'ᵀ.mulVecLin)))
  let K : PointedCone ℝ ((ιq ⊕ Unit) → ℝ) := PointedCone.dual LinearMap.id (Set.range φ)
  have hK_mem : ∀ r : (ιq ⊕ Unit) → ℝ, r ∈ K ↔ (∀ i, 0 ≤ r i) ∧ G'ᵀ *ᵥ r = 0 := by
    intro r
    rw [PointedCone.mem_dual]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, funext fun j ↦ le_antisymm ?_ ?_⟩
      · simpa [φ] using h ⟨Sum.inl i, rfl⟩
      · simpa [φ, mulVec_transpose] using h ⟨Sum.inr (Sum.inr j), rfl⟩
      · simpa [φ, mulVec_transpose] using h ⟨Sum.inr (Sum.inl j), rfl⟩
    · rintro ⟨hnn, hG⟩ _ ⟨i | (j | j), rfl⟩
      · exact hnn i
      · simp [φ, ← mulVec_transpose, hG]
      · simp [φ, ← mulVec_transpose, hG]
  have hK_dfg : K.DualFG
      (LinearMap.id : Module.Dual ℝ ((ιq ⊕ Unit) → ℝ) →ₗ[ℝ] Module.Dual ℝ ((ιq ⊕ Unit) → ℝ)) :=
    PointedCone.DualFG.dual_of_finite LinearMap.id (Set.finite_range φ)
  obtain ⟨R, hR⟩ := hK_dfg.fg
  have hR_nonneg : ∀ r ∈ R, ∀ i, 0 ≤ r i := fun r hr ↦
    ((hK_mem r).mp (by rw [← hR]; exact Submodule.subset_span hr)).1
  have hepi_iff : ∀ (x : ιx → ℝ) (t : ℝ),
      (∃ z, PaperLib.Optimization.IsMPQPFeasible G W S x z ∧ c ⬝ᵥ z ≤ t) ↔
        ∀ r ∈ R, 0 ≤ r ⬝ᵥ (W' + S' *ᵥ Sum.elim x (fun _ ↦ t)) := by
    intro x t
    have h1 : (∃ z, PaperLib.Optimization.IsMPQPFeasible G W S x z ∧ c ⬝ᵥ z ≤ t) ↔
        ∃ z : ιz → ℝ, G' *ᵥ z ≤ W' + S' *ᵥ Sum.elim x (fun _ ↦ t) :=
      exists_congr fun z ↦ by
        rw [← augEpigraph_feasible_iff, PaperLib.Optimization.isMPQPFeasible_iff, Pi.le_def]; rfl
    rw [h1, G'.exists_mulVec_le_iff_not_exists_dual (W' + S' *ᵥ Sum.elim x (fun _ ↦ t))]
    push Not
    refine ⟨fun h r hr ↦ ?_, fun h r hnn hG ↦ ?_⟩
    · obtain ⟨h1', h2'⟩ := (hK_mem r).mp (by rw [← hR]; exact Submodule.subset_span hr)
      exact h r h1' h2'
    · have hrK : r ∈ Submodule.span (Nonneg ℝ) (R : Set ((ιq ⊕ Unit) → ℝ)) := by
        rw [hR]; exact (hK_mem r).mpr ⟨hnn, hG⟩
      refine Submodule.span_induction
        (p := fun y _ ↦ 0 ≤ y ⬝ᵥ (W' + S' *ᵥ Sum.elim x (fun _ ↦ t)))
        (fun y hy ↦ h y hy) (by simp)
        (fun y₁ y₂ _ _ ih₁ ih₂ ↦ by rw [add_dotProduct]; exact add_nonneg ih₁ ih₂)
        (fun a y _ ih ↦ by
          rw [← Nonneg.coe_smul, smul_dotProduct, smul_eq_mul]; exact mul_nonneg a.2 ih)
        hrK
  have hdot_expand : ∀ (r : (ιq ⊕ Unit) → ℝ) (x : ιx → ℝ) (t : ℝ),
      r ⬝ᵥ (W' + S' *ᵥ Sum.elim x (fun _ ↦ t)) =
        ((Sᵀ *ᵥ (fun i ↦ r (Sum.inl i))) ⬝ᵥ x + (fun i ↦ r (Sum.inl i)) ⬝ᵥ W) +
          r (Sum.inr ()) * t := by
    intro r x t
    rw [dotProduct_add, dotProduct, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, PUnit.default_eq_unit, W', augEpigraphW, Sum.elim_inl,
      Sum.elim_inr, mul_zero, add_zero]
    have hSx : ∑ i : ιq, r (Sum.inl i) * (S' *ᵥ Sum.elim x (fun _ ↦ t)) (Sum.inl i) =
        (Sᵀ *ᵥ (fun i ↦ r (Sum.inl i))) ⬝ᵥ x := by
      have hrow : ∀ i : ιq, (S' *ᵥ Sum.elim x (fun _ ↦ t)) (Sum.inl i) = (S *ᵥ x) i := fun i ↦ by
        simp [mulVec, dotProduct, augEpigraphS, S', Fintype.sum_sum_type]
      simp_rw [hrow]
      exact (transpose_mulVec_dotProduct_rhs S (fun i ↦ r (Sum.inl i)) x).symm
    have hSt : (S' *ᵥ Sum.elim x (fun _ ↦ t)) (Sum.inr ()) = t := by
      simp [mulVec, dotProduct, augEpigraphS, S', Fintype.sum_sum_type]
    rw [hSx, hSt]
    change (fun i ↦ r (Sum.inl i)) ⬝ᵥ W +
      ((Sᵀ *ᵥ (fun i ↦ r (Sum.inl i))) ⬝ᵥ x + r (Sum.inr ()) * t) = _
    ring
  let Rpos : Finset ((ιq ⊕ Unit) → ℝ) := R.filter (fun r ↦ 0 < r (Sum.inr ()))
  have hRpos_ne : Rpos.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hD_ne
    obtain ⟨z₀, hz₀_opt, hz₀_val⟩ := exists_isRHSOptimal_of_bddBelow (hD_sub hx₀) (hbdd x₀ hx₀)
    have hopt_mem : ∀ r ∈ R,
        0 ≤ r ⬝ᵥ (W' + S' *ᵥ Sum.elim x₀ (fun _ ↦ rhsLPVal c G W S x₀)) :=
      (hepi_iff x₀ (rhsLPVal c G W S x₀)).mp ⟨z₀, hz₀_opt.feasible, hz₀_val.le⟩
    by_contra hRpos_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hRpos_empty
    have hsub1 : ∀ r ∈ R,
        0 ≤ r ⬝ᵥ (W' + S' *ᵥ Sum.elim x₀ (fun _ ↦ rhsLPVal c G W S x₀ - 1)) := by
      intro r hr
      have hmu_le : r (Sum.inr ()) ≤ 0 := by
        by_contra hgt
        push Not at hgt
        have : r ∈ Rpos := Finset.mem_filter.mpr ⟨hr, hgt⟩
        rw [hRpos_empty] at this
        exact Finset.notMem_empty r this
      have hmu_eq : r (Sum.inr ()) = 0 := le_antisymm hmu_le (hR_nonneg r hr (Sum.inr ()))
      have h0 := hopt_mem r hr
      rw [hdot_expand, hmu_eq, zero_mul, add_zero] at h0
      rw [hdot_expand, hmu_eq, zero_mul, add_zero]
      exact h0
    obtain ⟨z₁, hz₁_feas, hz₁_le⟩ :=
      (hepi_iff x₀ (rhsLPVal c G W S x₀ - 1)).mpr hsub1
    have hge : rhsLPVal c G W S x₀ ≤ c ⬝ᵥ z₁ :=
      rhsLPVal_le_of_isMPQPFeasible (hbdd x₀ hx₀) hz₁_feas
    linarith
  let mkAffine (r : (ιq ⊕ Unit) → ℝ) : (ιx → ℝ) × ℝ :=
    (-((r (Sum.inr ()))⁻¹ • (Sᵀ *ᵥ (fun i ↦ r (Sum.inl i)))),
      -((r (Sum.inr ()))⁻¹ * ((fun i ↦ r (Sum.inl i)) ⬝ᵥ W)))
  have hmk_apply : ∀ (r : (ιq ⊕ Unit) → ℝ) (x : ιx → ℝ),
      (mkAffine r).1 ⬝ᵥ x + (mkAffine r).2 =
        -((r (Sum.inr ()))⁻¹ *
          ((Sᵀ *ᵥ (fun i ↦ r (Sum.inl i))) ⬝ᵥ x + (fun i ↦ r (Sum.inl i)) ⬝ᵥ W)) := by
    intro r x
    simp only [mkAffine, neg_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  let J : Finset ((ιx → ℝ) × ℝ) := Rpos.image mkAffine
  have hJ : J.Nonempty := hRpos_ne.image mkAffine
  refine ⟨J, hJ, fun x hx ↦ ?_⟩
  obtain ⟨zx, hzx_opt, hzx_val⟩ := exists_isRHSOptimal_of_bddBelow (hD_sub hx) (hbdd x hx)
  have hupper : Finset.sup' J hJ (fun ab ↦ ab.1 ⬝ᵥ x + ab.2) ≤ rhsLPVal c G W S x := by
    refine Finset.sup'_le hJ _ fun ab hab ↦ ?_
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hab
    have hrR : r ∈ R := (Finset.mem_filter.mp hr).1
    have hmu : 0 < r (Sum.inr ()) := (Finset.mem_filter.mp hr).2
    have hmem := ((hepi_iff x (rhsLPVal c G W S x)).mp ⟨zx, hzx_opt.feasible, hzx_val.le⟩) r hrR
    rw [hdot_expand] at hmem
    rw [hmk_apply]
    have hdiv : 0 ≤ (r (Sum.inr ()))⁻¹ *
        (((Sᵀ *ᵥ (fun i ↦ r (Sum.inl i))) ⬝ᵥ x + (fun i ↦ r (Sum.inl i)) ⬝ᵥ W) +
          r (Sum.inr ()) * rhsLPVal c G W S x) :=
      mul_nonneg (inv_nonneg.mpr hmu.le) hmem
    have hcancel : (r (Sum.inr ()))⁻¹ *
        (((Sᵀ *ᵥ (fun i ↦ r (Sum.inl i))) ⬝ᵥ x + (fun i ↦ r (Sum.inl i)) ⬝ᵥ W) +
          r (Sum.inr ()) * rhsLPVal c G W S x) =
        (r (Sum.inr ()))⁻¹ *
          ((Sᵀ *ᵥ (fun i ↦ r (Sum.inl i))) ⬝ᵥ x + (fun i ↦ r (Sum.inl i)) ⬝ᵥ W) +
          rhsLPVal c G W S x := by
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hmu.ne', one_mul]
    linarith
  have hlower : rhsLPVal c G W S x ≤ Finset.sup' J hJ (fun ab ↦ ab.1 ⬝ᵥ x + ab.2) := by
    set M := Finset.sup' J hJ (fun ab ↦ ab.1 ⬝ᵥ x + ab.2)
    have hM_epi : ∀ r ∈ R, 0 ≤ r ⬝ᵥ (W' + S' *ᵥ Sum.elim x (fun _ ↦ M)) := by
      intro r hr
      rw [hdot_expand]
      rcases (hR_nonneg r hr (Sum.inr ())).eq_or_lt with hmu0 | hmupos
      · have hmem := ((hepi_iff x (rhsLPVal c G W S x)).mp ⟨zx, hzx_opt.feasible, hzx_val.le⟩) r hr
        rw [hdot_expand, ← hmu0, zero_mul, add_zero] at hmem
        rw [← hmu0, zero_mul, add_zero]
        exact hmem
      · have hrpos : r ∈ Rpos := Finset.mem_filter.mpr ⟨hr, hmupos⟩
        have hleM : (mkAffine r).1 ⬝ᵥ x + (mkAffine r).2 ≤ M :=
          Finset.le_sup' (fun ab : (ιx → ℝ) × ℝ ↦ ab.1 ⬝ᵥ x + ab.2)
            (Finset.mem_image_of_mem mkAffine hrpos)
        rw [hmk_apply] at hleM
        have hmul : 0 ≤ r (Sum.inr ()) *
            (M + (r (Sum.inr ()))⁻¹ *
              ((Sᵀ *ᵥ (fun i ↦ r (Sum.inl i))) ⬝ᵥ x + (fun i ↦ r (Sum.inl i)) ⬝ᵥ W)) :=
          mul_nonneg hmupos.le (by linarith)
        have hcancel : r (Sum.inr ()) *
            (M + (r (Sum.inr ()))⁻¹ *
              ((Sᵀ *ᵥ (fun i ↦ r (Sum.inl i))) ⬝ᵥ x + (fun i ↦ r (Sum.inl i)) ⬝ᵥ W)) =
            ((Sᵀ *ᵥ (fun i ↦ r (Sum.inl i))) ⬝ᵥ x + (fun i ↦ r (Sum.inl i)) ⬝ᵥ W) +
              r (Sum.inr ()) * M := by
          rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hmupos.ne', one_mul, add_comm]
        linarith
    obtain ⟨zM, hzM_feas, hzM_le⟩ := (hepi_iff x M).mpr hM_epi
    exact (rhsLPVal_le_of_isMPQPFeasible (hbdd x hx) hzM_feas).trans hzM_le
  exact le_antisymm hlower hupper

/-- Convexity of the parametric RHS linear program optimal value function `rhsLPVal c G W S`
on any convex subset `D ⊆ PaperLib.Optimization.mpqpFeasibleParams G W S` where the program is
bounded below. -/
theorem convexOn_rhsLPVal [Finite ιq]
    {c : ιz → ℝ} {G : Matrix ιq ιz ℝ} {W : ιq → ℝ} {S : Matrix ιq ιx ℝ}
    {D : Set (ιx → ℝ)} (hD_conv : Convex ℝ D)
    (hD_sub : D ⊆ PaperLib.Optimization.mpqpFeasibleParams G W S)
    (hbdd : ∀ x ∈ D,
      BddBelow {v | ∃ z, PaperLib.Optimization.IsMPQPFeasible G W S x z ∧ c ⬝ᵥ z = v}) :
    ConvexOn ℝ D (rhsLPVal c G W S) := by
  rcases D.eq_empty_or_nonempty with rfl | hD_ne
  · exact ⟨convex_empty, fun _ hx ↦ False.elim hx⟩
  · obtain ⟨J, hJ, heq⟩ := exists_finset_affine_sup_eq_rhsLPVal hD_ne hD_sub hbdd
    refine ⟨hD_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rw [heq x hx, heq y hy, heq (a • x + b • y) (hD_conv hx hy ha hb hab)]
    refine Finset.sup'_le hJ _ fun ab habJ ↦ ?_
    have hlin : ab.1 ⬝ᵥ (a • x + b • y) + ab.2 =
        a * (ab.1 ⬝ᵥ x + ab.2) + b * (ab.1 ⬝ᵥ y + ab.2) := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      calc a * (ab.1 ⬝ᵥ x) + b * (ab.1 ⬝ᵥ y) + ab.2
          = a * (ab.1 ⬝ᵥ x) + b * (ab.1 ⬝ᵥ y) + (a + b) * ab.2 := by rw [hab, one_mul]
        _ = a * (ab.1 ⬝ᵥ x + ab.2) + b * (ab.1 ⬝ᵥ y + ab.2) := by ring
    rw [hlin]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun p : (ιx → ℝ) × ℝ ↦ p.1 ⬝ᵥ x + p.2) habJ) ha)
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun p : (ιx → ℝ) × ℝ ↦ p.1 ⬝ᵥ y + p.2) habJ) hb)

/-- Continuity of the parametric RHS linear program optimal value function `rhsLPVal c G W S`
on any subset `D ⊆ PaperLib.Optimization.mpqpFeasibleParams G W S` where the program is bounded
below. -/
theorem continuousOn_rhsLPVal [Finite ιq]
    {c : ιz → ℝ} {G : Matrix ιq ιz ℝ} {W : ιq → ℝ} {S : Matrix ιq ιx ℝ}
    {D : Set (ιx → ℝ)}
    (hD_sub : D ⊆ PaperLib.Optimization.mpqpFeasibleParams G W S)
    (hbdd : ∀ x ∈ D,
      BddBelow {v | ∃ z, PaperLib.Optimization.IsMPQPFeasible G W S x z ∧ c ⬝ᵥ z = v}) :
    ContinuousOn (rhsLPVal c G W S) D := by
  rcases D.eq_empty_or_nonempty with rfl | hD_ne
  · exact continuousOn_empty _
  · obtain ⟨J, hJ, heq⟩ := exists_finset_affine_sup_eq_rhsLPVal hD_ne hD_sub hbdd
    have hcont : Continuous
        (Finset.sup' J hJ (fun ab : (ιx → ℝ) × ℝ ↦ fun x : ιx → ℝ ↦ ab.1 ⬝ᵥ x + ab.2)) := by
      clear heq
      induction J using Finset.induction_on with
      | empty => exact False.elim (Finset.not_nonempty_empty hJ)
      | @insert a s _ ih =>
        have h1 : Continuous (fun x : ιx → ℝ ↦ a.1 ⬝ᵥ x + a.2) :=
          (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)).add
            continuous_const
        rcases s.eq_empty_or_nonempty with rfl | hs
        · simpa using h1
        · rw [Finset.sup'_insert hs]
          exact Continuous.max h1 (ih hs)
    exact hcont.continuousOn.congr fun x hx ↦ (heq x hx).trans
      (Finset.sup'_apply (H := hJ) (f := fun ab y ↦ ab.1 ⬝ᵥ y + ab.2) (b := x)).symm

/-- Dual feasibility `∃ lam ≥ 0, Gᵀ *ᵥ lam + c = 0` uniformly bounds the parametric RHS linear
program from below at every parameter `x`. -/
theorem bddBelow_rhsLP_of_dualFeasible [Fintype ιq]
    {c : ιz → ℝ} {G : Matrix ιq ιz ℝ} {W : ιq → ℝ} {S : Matrix ιq ιx ℝ}
    (hdual : ∃ lam : ιq → ℝ, (∀ i, 0 ≤ lam i) ∧ Gᵀ *ᵥ lam + c = 0)
    (x : ιx → ℝ) :
    BddBelow {v | ∃ z, PaperLib.Optimization.IsMPQPFeasible G W S x z ∧ c ⬝ᵥ z = v} := by
  obtain ⟨lam, hlam_nn, hlam_eq⟩ := hdual
  refine ⟨-(lam ⬝ᵥ (W + S *ᵥ x)), ?_⟩
  rintro v ⟨z, hz, rfl⟩
  have h1 : lam ⬝ᵥ (G *ᵥ z) ≤ lam ⬝ᵥ (W + S *ᵥ x) :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (PaperLib.Optimization.isMPQPFeasible_iff.mp hz i) (hlam_nn i)
  have h2 : lam ⬝ᵥ (G *ᵥ z) = -(c ⬝ᵥ z) := by
    rw [← transpose_mulVec_dotProduct_rhs, eq_neg_of_add_eq_zero_left hlam_eq, neg_dotProduct]
  linarith

/-- Under dual feasibility `∃ lam ≥ 0, Gᵀ *ᵥ lam + c = 0`, `rhsLPVal c G W S` is convex on the
entire feasible parameter polyhedron `PaperLib.Optimization.mpqpFeasibleParams G W S`. -/
theorem convexOn_rhsLPVal_of_dualFeasible [Fintype ιq]
    {c : ιz → ℝ} {G : Matrix ιq ιz ℝ} {W : ιq → ℝ} {S : Matrix ιq ιx ℝ}
    (hdual : ∃ lam : ιq → ℝ, (∀ i, 0 ≤ lam i) ∧ Gᵀ *ᵥ lam + c = 0) :
    ConvexOn ℝ (PaperLib.Optimization.mpqpFeasibleParams G W S) (rhsLPVal c G W S) :=
  convexOn_rhsLPVal (PaperLib.Optimization.convex_mpqpFeasibleParams G W S) Subset.rfl
    fun x _ ↦ bddBelow_rhsLP_of_dualFeasible hdual x

/-- Under dual feasibility `∃ lam ≥ 0, Gᵀ *ᵥ lam + c = 0`, `rhsLPVal c G W S` is continuous on the
entire feasible parameter polyhedron `PaperLib.Optimization.mpqpFeasibleParams G W S`. -/
theorem continuousOn_rhsLPVal_of_dualFeasible [Fintype ιq]
    {c : ιz → ℝ} {G : Matrix ιq ιz ℝ} {W : ιq → ℝ} {S : Matrix ιq ιx ℝ}
    (hdual : ∃ lam : ιq → ℝ, (∀ i, 0 ≤ lam i) ∧ Gᵀ *ᵥ lam + c = 0) :
    ContinuousOn (rhsLPVal c G W S) (PaperLib.Optimization.mpqpFeasibleParams G W S) :=
  continuousOn_rhsLPVal Subset.rfl fun x _ ↦ bddBelow_rhsLP_of_dualFeasible hdual x

end ParametricRHSPolyhedral

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section ParametricRHSWitnesses

/-- Concrete two-variable 1D parametric LP witness:
$\min \{z_0 + 2 z_1 : -z_0 - z_1 \le -x,\; -z_0 \le 0,\; -z_1 \le 0\}$ has
`PaperLib.Optimization.mpqpFeasibleParams = Set.univ` and piecewise-affine value function
`rhsLPVal = max(0, x)`. -/
theorem rhsLPVal_twoVar_witness :
    let c : Fin 2 → ℝ := ![1, 2]
    let G : Matrix (Fin 3) (Fin 2) ℝ := !![-1, -1; -1, 0; 0, -1]
    let W : Fin 3 → ℝ := 0
    let S : Matrix (Fin 3) (Fin 1) ℝ := !![-1; 0; 0]
    PaperLib.Optimization.mpqpFeasibleParams G W S = Set.univ ∧
      ∀ t : ℝ, rhsLPVal c G W S (fun _ ↦ t) = max 0 t := by
  intro c G W S
  have hfeas : PaperLib.Optimization.mpqpFeasibleParams G W S = Set.univ := by
    ext x
    simp only [PaperLib.Optimization.mem_mpqpFeasibleParams_iff,
      PaperLib.Optimization.isMPQPFeasible_iff, Set.mem_univ, iff_true]
    refine ⟨![max 0 (x 0), 0], fun i ↦ ?_⟩
    fin_cases i
    · simp [G, W, S, mulVec, dotProduct, Fin.sum_univ_two]
    · simp [G, W, S, mulVec, dotProduct, Fin.sum_univ_two]
    · simp [G, W, S, mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hfeas, fun t ↦ ?_⟩
  let zStar : Fin 2 → ℝ := ![max 0 t, 0]
  have hzOpt : IsRHSOptimal c G W S (fun _ ↦ t) zStar := by
    refine ⟨PaperLib.Optimization.isMPQPFeasible_iff.mpr fun i ↦ ?_, fun w hw ↦ ?_⟩
    · fin_cases i
      · simp [G, W, S, zStar, mulVec, dotProduct, Fin.sum_univ_two]
      · simp [G, W, S, zStar, mulVec, dotProduct, Fin.sum_univ_two]
      · simp [G, W, S, zStar, mulVec, dotProduct, Fin.sum_univ_two]
    · have hw' := PaperLib.Optimization.isMPQPFeasible_iff.mp hw
      have h0 := hw' 0
      have h1 := hw' 1
      have h2 := hw' 2
      simp [G, W, S, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2
      simp only [c, zStar, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rcases le_total 0 t with ht | ht
      · rw [max_eq_right ht]; linarith
      · rw [max_eq_left ht]; linarith
  rw [rhsLPVal_eq_of_isRHSOptimal hzOpt]
  simp [c, zStar, dotProduct, Fin.sum_univ_two]

/-- Sharpness witness for `exists_isRHSOptimal_of_bddBelow`: for the 1D parametric LP
$\min \{-z : 0 \cdot z \le x\}$ at $x = 0$, the program is feasible (`0 ∈ mpqpFeasibleParams`),
yet `{v | ...} = Set.univ` is not bounded below and no primal optimal solution exists. -/
theorem not_exists_isRHSOptimal_unbounded_fin1 :
    let c : Fin 1 → ℝ := ![-1]
    let G : Matrix (Fin 1) (Fin 1) ℝ := 0
    let W : Fin 1 → ℝ := 0
    let S : Matrix (Fin 1) (Fin 1) ℝ := 0
    (0 : Fin 1 → ℝ) ∈ PaperLib.Optimization.mpqpFeasibleParams G W S ∧
      ¬ BddBelow {v | ∃ z, PaperLib.Optimization.IsMPQPFeasible G W S 0 z ∧ c ⬝ᵥ z = v} ∧
      ¬ ∃ z, IsRHSOptimal c G W S 0 z := by
  intro c G W S
  refine ⟨PaperLib.Optimization.mem_mpqpFeasibleParams_iff.mpr
    ⟨0, PaperLib.Optimization.isMPQPFeasible_iff.mpr fun i ↦ by simp [G, W, S]⟩, ?_, ?_⟩
  · rintro ⟨b, hb⟩
    have hmem : b - 1 ∈ {v | ∃ z, PaperLib.Optimization.IsMPQPFeasible G W S 0 z ∧ c ⬝ᵥ z = v} :=
      ⟨fun _ ↦ 1 - b, PaperLib.Optimization.isMPQPFeasible_iff.mpr fun i ↦ by simp [G, W, S],
        by simp [c, dotProduct]⟩
    linarith [hb hmem]
  · rintro ⟨z, _, hopt⟩
    have hw : PaperLib.Optimization.IsMPQPFeasible G W S 0 (fun _ ↦ z 0 + 1) :=
      PaperLib.Optimization.isMPQPFeasible_iff.mpr fun i ↦ by simp [G, W, S]
    have hle := hopt (fun _ ↦ z 0 + 1) hw
    simp only [c, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero] at hle
    linarith

end ParametricRHSWitnesses

end LinearProgramming
