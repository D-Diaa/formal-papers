/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import PaperLib.Geometry.Symplectic.LinearLagrangian
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Tactic.Linarith

/-!
# Graph Symplectic Geometry and Abstract Boundary Conditions for Real Symmetric Operators

Symplectic description of self-adjoint extensions of closed densely defined symmetric operators on a
real Hilbert space `H` in the `L²` product space `WithLp 2 (H × H)`.

## Main declarations

* `LinearPMap.graphJ`, `LinearPMap.graphJ_apply`, `LinearPMap.graphJ_symm_apply`,
  `LinearPMap.graphJ_comp_graphJ`, `LinearPMap.graphJ_adjoint`, `LinearPMap.graphJ_isometry`:
  the canonical skew-adjoint unitary graph rotation `J(x, y) = (-y, x)` on `WithLp 2 (H × H)`.
* `LinearPMap.graphSymplecticForm`, `LinearPMap.graphSymplecticForm_apply`:
  the canonical symplectic form `j((x₁, y₁), (x₂, y₂)) = ⟪x₁, y₂⟫ - ⟪y₁, x₂⟫`.
* `LinearPMap.sympGraph`, `LinearPMap.mem_sympGraph_iff`, `LinearPMap.isClosed_sympGraph_iff`:
  embedding of `T.graph` in `WithLp 2 (H × H)`.
* `LinearPMap.adjoint_sympGraph_eq_orthogonal_map_graphJ`,
  `LinearPMap.adjoint_sympGraph_eq_symplectic_orthogonal`,
  `LinearPMap.isFormalAdjoint_iff_isIsotropic_sympGraph`,
  `LinearPMap.isSelfAdjoint_iff_isLagrangian_sympGraph`,
  `LinearPMap.exists_operator_of_sympGraph_le`:
  graph–symplectic correspondence for symmetric and self-adjoint extensions.
* `LinearPMap.boundarySpace`, `LinearPMap.boundarySpace_eq_inter_map_graphJ`,
  `LinearPMap.boundaryJ`, `LinearPMap.boundarySymplecticForm`,
  `LinearPMap.isLagrangian_sympGraph_iff_isLagrangian_comap_boundarySpace`:
  the boundary Hilbert symplectic space `𝒞 = graph(A₀*) ⊖ graph(A₀) = ℳ ∩ J(ℳ)`.
* `LinearPMap.exists_isSelfAdjoint_extension_of_ker_iff`:
  abstract boundary conditions `Θ(ζ) = 0` for finite-defect real symmetric operators.
-/

@[expose] public section

noncomputable section

open Module TauCeti WithLp
open scoped InnerProductSpace LinearPMap

namespace LinearPMap

section GraphSymplectic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The canonical graph rotation `J(x, y) = (-y, x)` on the Hilbert direct sum `WithLp 2 (H × H)`.
-/
def graphJ : WithLp 2 (H × H) ≃L[ℝ] WithLp 2 (H × H) where
  toFun p := WithLp.toLp 2 (-(WithLp.ofLp p).2, (WithLp.ofLp p).1)
  invFun p := WithLp.toLp 2 ((WithLp.ofLp p).2, -(WithLp.ofLp p).1)
  map_add' p q := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [add_comm]
  map_smul' c p := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp
  left_inv p := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp
  right_inv p := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp
  continuous_toFun :=
    (WithLp.prod_continuous_toLp 2 H H).comp
      ((WithLp.prod_continuous_ofLp 2 H H).snd.neg.prodMk
        (WithLp.prod_continuous_ofLp 2 H H).fst)
  continuous_invFun :=
    (WithLp.prod_continuous_toLp 2 H H).comp
      ((WithLp.prod_continuous_ofLp 2 H H).snd.prodMk
        (WithLp.prod_continuous_ofLp 2 H H).fst.neg)

@[simp, grind =]
theorem graphJ_apply (p : WithLp 2 (H × H)) :
    graphJ p = WithLp.toLp 2 (-(WithLp.ofLp p).2, (WithLp.ofLp p).1) := rfl

@[simp, grind =]
theorem graphJ_symm_apply (p : WithLp 2 (H × H)) :
    graphJ.symm p = WithLp.toLp 2 ((WithLp.ofLp p).2, -(WithLp.ofLp p).1) := rfl

theorem graphJ_graphJ (p : WithLp 2 (H × H)) : graphJ (graphJ p) = -p := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp

theorem graphJ_comp_graphJ :
    (graphJ (H := H) : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)) ∘L
      (graphJ (H := H) : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)) =
      -ContinuousLinearMap.id ℝ _ := by
  apply ContinuousLinearMap.ext
  intro p
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp

theorem graphJ_symm_eq_neg :
    ((graphJ (H := H)).symm : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)) =
      -(graphJ (H := H) : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)) := by
  apply ContinuousLinearMap.ext
  intro p
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp

theorem graphJ_isometry : Isometry (graphJ (H := H)) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun p ↦ ?_
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2]
  simp [norm_neg, add_comm]

theorem graphJ_inner (p q : WithLp 2 (H × H)) :
    ⟪graphJ p, graphJ q⟫_ℝ = ⟪p, q⟫_ℝ := by
  simp only [WithLp.prod_inner_apply, graphJ_apply, inner_neg_left, inner_neg_right, neg_neg,
    add_comm]

variable [CompleteSpace H]

@[simp]
theorem graphJ_adjoint :
    (graphJ (H := H)).toContinuousLinearMap.adjoint =
      -(graphJ (H := H)).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro p
  apply ext_inner_left ℝ
  intro q
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪graphJ q, p⟫_ℝ = ⟪q, -graphJ p⟫_ℝ
  rw [inner_neg_right]
  simp only [WithLp.prod_inner_apply, graphJ_apply, inner_neg_left, inner_neg_right]
  ring

/-- The canonical symplectic form `j((x₁, y₁), (x₂, y₂)) = ⟪x₁, y₂⟫ - ⟪y₁, x₂⟫` on
`WithLp 2 (H × H)`, represented by `graphJ`. -/
def graphSymplecticForm : SymplecticForm (WithLp 2 (H × H)) :=
  SymplecticForm.ofSkewAdjoint (graphJ_adjoint (H := H))

@[simp, grind =]
theorem graphSymplecticForm_apply (p q : WithLp 2 (H × H)) :
    graphSymplecticForm p q =
      ⟪(WithLp.ofLp p).1, (WithLp.ofLp q).2⟫_ℝ -
        ⟪(WithLp.ofLp p).2, (WithLp.ofLp q).1⟫_ℝ := by
  simp only [graphSymplecticForm, SymplecticForm.ofSkewAdjoint_apply,
    WithLp.prod_inner_apply, graphJ_apply, inner_neg_left]
  ring

end GraphSymplectic

section OperatorGraphL2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma isLagrangian_iff_orthogonal_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ω : TauCeti.SymplecticForm V) (L : Submodule ℝ V) :
    ω.IsLagrangian L ↔ ω.orthogonal L = L := by
  rw [TauCeti.SymplecticForm.isLagrangian_iff, TauCeti.SymplecticForm.isIsotropic_iff_le,
    TauCeti.SymplecticForm.isCoisotropic_iff_le, le_antisymm_iff, and_comm]

/-- The graph of a partial linear map `T : H →ₗ.[ℝ] H` embedded into the Hilbert product space
`WithLp 2 (H × H)`. -/
def sympGraph (T : H →ₗ.[ℝ] H) : Submodule ℝ (WithLp 2 (H × H)) :=
  T.graph.comap (WithLp.prodContinuousLinearEquiv 2 ℝ H H).toLinearMap

theorem sympGraph_def (T : H →ₗ.[ℝ] H) :
    T.sympGraph = T.graph.comap (WithLp.prodContinuousLinearEquiv 2 ℝ H H).toLinearMap := rfl

@[simp, grind =]
theorem mem_sympGraph_iff (T : H →ₗ.[ℝ] H) (p : WithLp 2 (H × H)) :
    p ∈ T.sympGraph ↔ ∃ x : T.domain, (x : H) = (WithLp.ofLp p).1 ∧ T x = (WithLp.ofLp p).2 := by
  simp only [sympGraph, Submodule.mem_comap, LinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_toLinearEquiv, WithLp.prodContinuousLinearEquiv_apply,
    mem_graph_iff]

theorem mem_sympGraph (T : H →ₗ.[ℝ] H) (x : T.domain) :
    WithLp.toLp 2 ((x : H), T x) ∈ T.sympGraph :=
  (mem_sympGraph_iff T _).mpr ⟨x, rfl, rfl⟩

@[simp]
theorem isClosed_sympGraph_iff (T : H →ₗ.[ℝ] H) :
    _root_.IsClosed (T.sympGraph : Set (WithLp 2 (H × H))) ↔ T.IsClosed := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  constructor
  · intro h
    have himg : (T.graph : Set (H × H)) = e.symm ⁻¹' (T.sympGraph : Set (WithLp 2 (H × H))) := by
      ext p
      simp [sympGraph, e]
    rw [IsClosed, himg]
    exact h.preimage e.symm.continuous
  · intro h
    exact h.preimage e.continuous

theorem sympGraph_mono {T S : H →ₗ.[ℝ] H} (h : T ≤ S) : T.sympGraph ≤ S.sympGraph := by
  intro p hp
  obtain ⟨x, hx1, hx2⟩ := (mem_sympGraph_iff T p).mp hp
  refine (mem_sympGraph_iff S p).mpr ⟨⟨(x : H), h.1 x.2⟩, hx1, ?_⟩
  rw [← hx2]
  exact (h.2 (x := x) (y := ⟨(x : H), h.1 x.2⟩) rfl).symm

theorem sympGraph_injective : Function.Injective (sympGraph (H := H)) := by
  intro T S h
  apply eq_of_eq_graph
  ext ⟨x, y⟩
  have hmem := congrArg (fun M : Submodule ℝ (WithLp 2 (H × H)) ↦ WithLp.toLp 2 (x, y) ∈ M) h
  simpa [sympGraph] using hmem

@[simp]
theorem sympGraph_inj {T S : H →ₗ.[ℝ] H} : T.sympGraph = S.sympGraph ↔ T = S :=
  sympGraph_injective.eq_iff

variable [CompleteSpace H]

/-- Fundamental graph-symplectic adjoint identity: for a densely defined operator `T`,
`graph(T*) = (J(graph T))ᗮ` in `WithLp 2 (H × H)`. -/
theorem adjoint_sympGraph_eq_orthogonal_map_graphJ {T : H →ₗ.[ℝ] H}
    (hd : Dense (T.domain : Set H)) :
    T†.sympGraph = (T.sympGraph.map graphJ.toLinearMap)ᗮ := by
  ext p
  rw [mem_sympGraph_iff, Submodule.mem_orthogonal]
  constructor
  · rintro ⟨x, hx1, hx2⟩ q hq
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hq
    obtain ⟨y, hy1, hy2⟩ := (mem_sympGraph_iff T w).mp hw
    rw [WithLp.prod_inner_apply]
    change ⟪(WithLp.ofLp (graphJ w)).1, (WithLp.ofLp p).1⟫_ℝ +
      ⟪(WithLp.ofLp (graphJ w)).2, (WithLp.ofLp p).2⟫_ℝ = 0
    rw [graphJ_apply]
    simp only
    rw [← hx1, ← hx2, ← hy1, ← hy2, inner_neg_left]
    linarith [adjoint_isFormalAdjoint hd x y, real_inner_comm (T† x) (y : H),
      real_inner_comm (T y) (x : H)]
  · intro hp
    have hpair : ∀ y : T.domain,
        ⟪(WithLp.ofLp p).2, (y : H)⟫_ℝ = ⟪(WithLp.ofLp p).1, T y⟫_ℝ := by
      intro y
      have h0 := hp (graphJ (WithLp.toLp 2 ((y : H), T y)))
        (Submodule.mem_map_of_mem (T.mem_sympGraph y))
      simp only [WithLp.prod_inner_apply, graphJ_apply, inner_neg_left] at h0
      linarith [real_inner_comm (T y) (WithLp.ofLp p).1,
        real_inner_comm (y : H) (WithLp.ofLp p).2]
    have hx : (WithLp.ofLp p).1 ∈ T†.domain :=
      mem_adjoint_domain_of_exists _ ⟨(WithLp.ofLp p).2, hpair⟩
    refine ⟨⟨(WithLp.ofLp p).1, hx⟩, rfl, ?_⟩
    exact adjoint_apply_eq hd ⟨(WithLp.ofLp p).1, hx⟩ hpair

/-- For a densely defined operator `T`, `graph(T*)` is the symplectic complement of `graph(T)` in
`(WithLp 2 (H × H), graphSymplecticForm)`. -/
theorem adjoint_sympGraph_eq_symplectic_orthogonal {T : H →ₗ.[ℝ] H}
    (hd : Dense (T.domain : Set H)) :
    T†.sympGraph = graphSymplecticForm.orthogonal T.sympGraph := by
  rw [adjoint_sympGraph_eq_orthogonal_map_graphJ hd]
  ext p
  rw [Submodule.mem_orthogonal, SymplecticForm.mem_orthogonal_iff]
  constructor
  · intro hp q hq
    have h0 := hp (graphJ q) (Submodule.mem_map_of_mem hq)
    simpa [graphSymplecticForm, SymplecticForm.ofSkewAdjoint_apply, real_inner_comm] using h0
  · intro hp r hr
    obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp hr
    simpa [graphSymplecticForm, SymplecticForm.ofSkewAdjoint_apply, real_inner_comm] using hp q hq

/-- A partial linear map on a real Hilbert space is symmetric (`IsFormalAdjoint T T`) if and only
if its graph is an isotropic subspace for `graphSymplecticForm`. -/
theorem isFormalAdjoint_iff_isIsotropic_sympGraph (T : H →ₗ.[ℝ] H) :
    T.IsFormalAdjoint T ↔ graphSymplecticForm.IsIsotropic T.sympGraph := by
  rw [SymplecticForm.isIsotropic_iff]
  constructor
  · intro h p hp q hq
    obtain ⟨x, hx1, hx2⟩ := (mem_sympGraph_iff T p).mp hp
    obtain ⟨y, hy1, hy2⟩ := (mem_sympGraph_iff T q).mp hq
    rw [graphSymplecticForm_apply, ← hx1, ← hx2, ← hy1, ← hy2]
    linarith [h x y, real_inner_comm (T x) (y : H)]
  · intro h x y
    have h0 := h (WithLp.toLp 2 ((x : H), T x)) (T.mem_sympGraph x)
      (WithLp.toLp 2 ((y : H), T y)) (T.mem_sympGraph y)
    rw [graphSymplecticForm_apply] at h0
    linarith [real_inner_comm (T x) (y : H)]

/-- A partial linear map on a real Hilbert space is self-adjoint if and only if its domain is dense
and its graph is Lagrangian for `graphSymplecticForm`. -/
theorem isSelfAdjoint_iff_isLagrangian_sympGraph (T : H →ₗ.[ℝ] H) :
    IsSelfAdjoint T ↔
      Dense (T.domain : Set H) ∧ graphSymplecticForm.IsLagrangian T.sympGraph := by
  constructor
  · intro hT
    have hd : Dense (T.domain : Set H) := hT.dense_domain
    refine ⟨hd, ?_⟩
    rw [isLagrangian_iff_orthogonal_eq, ← adjoint_sympGraph_eq_symplectic_orthogonal hd,
      isSelfAdjoint_def.mp hT]
  · rintro ⟨hd, hL⟩
    rw [isSelfAdjoint_def, ← sympGraph_inj, adjoint_sympGraph_eq_symplectic_orthogonal hd]
    exact (isLagrangian_iff_orthogonal_eq _ _).mp hL

/-- Any subspace `L` between `A₀.sympGraph` and `A₀†.sympGraph` (for densely defined `A₀`) is
single-valued and equals `A.sympGraph` for a unique operator `A` with `A₀ ≤ A ≤ A₀†`. Moreover,
`A` is self-adjoint if and only if `L` is Lagrangian for `graphSymplecticForm`. -/
theorem exists_operator_of_sympGraph_le {A₀ : H →ₗ.[ℝ] H}
    (hd : Dense (A₀.domain : Set H)) {L : Submodule ℝ (WithLp 2 (H × H))}
    (hlo : A₀.sympGraph ≤ L) (hhi : L ≤ A₀†.sympGraph) :
    ∃ A : H →ₗ.[ℝ] H, A₀ ≤ A ∧ A ≤ A₀† ∧ A.sympGraph = L ∧
      (IsSelfAdjoint A ↔ graphSymplecticForm.IsLagrangian L) := by
  let dom : Submodule ℝ H :=
    { carrier := {x : H | ∃ hx : x ∈ A₀†.domain, WithLp.toLp 2 (x, A₀† ⟨x, hx⟩) ∈ L}
      zero_mem' := ⟨A₀†.domain.zero_mem, by
        have hzero : A₀† ⟨(0 : H), A₀†.domain.zero_mem⟩ = 0 := map_zero A₀†
        have h0 : WithLp.toLp 2 ((0 : H), (0 : H)) = 0 := by
          apply WithLp.ofLp_injective 2
          apply Prod.ext <;> simp
        rw [hzero, h0]
        exact L.zero_mem⟩
      add_mem' := fun {x y} ⟨hx, hLx⟩ ⟨hy, hLy⟩ ↦ ⟨A₀†.domain.add_mem hx hy, by
        have hsum : WithLp.toLp 2 (x + y, A₀† ⟨x + y, A₀†.domain.add_mem hx hy⟩) =
            WithLp.toLp 2 (x, A₀† ⟨x, hx⟩) + WithLp.toLp 2 (y, A₀† ⟨y, hy⟩) := by
          apply WithLp.ofLp_injective 2
          apply Prod.ext
          · simp
          · change A₀† (⟨x, hx⟩ + ⟨y, hy⟩) = A₀† ⟨x, hx⟩ + A₀† ⟨y, hy⟩
            rw [map_add]
        rw [hsum]
        exact L.add_mem hLx hLy⟩
      smul_mem' := fun c {x} ⟨hx, hLx⟩ ↦ ⟨A₀†.domain.smul_mem c hx, by
        have hsm : WithLp.toLp 2 (c • x, A₀† ⟨c • x, A₀†.domain.smul_mem c hx⟩) =
            c • WithLp.toLp 2 (x, A₀† ⟨x, hx⟩) := by
          apply WithLp.ofLp_injective 2
          apply Prod.ext
          · simp
          · change A₀† (c • ⟨x, hx⟩) = c • A₀† ⟨x, hx⟩
            rw [map_smul]
        rw [hsm]
        exact L.smul_mem c hLx⟩ }
  let A : H →ₗ.[ℝ] H := A₀†.domRestrict dom
  have hdom_le : dom ≤ A₀†.domain := fun _ ⟨hx, _⟩ ↦ hx
  have hA_dom_eq : A.domain = dom := inf_of_le_left hdom_le
  have hA_graph : A.sympGraph = L := by
    ext p
    rw [mem_sympGraph_iff]
    constructor
    · rintro ⟨x, hx1, hx2⟩
      obtain ⟨hxadj, hLx⟩ := (hA_dom_eq ▸ x.2 : (x : H) ∈ dom)
      have hAx : A x = A₀† ⟨(x : H), hxadj⟩ := rfl
      have hp_eq : p = WithLp.toLp 2 ((x : H), A₀† ⟨(x : H), hxadj⟩) := by
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · exact hx1.symm
        · rw [← hx2, hAx]
      rw [hp_eq]
      exact hLx
    · intro hpL
      obtain ⟨x, hx1, hx2⟩ := (mem_sympGraph_iff A₀† p).mp (hhi hpL)
      have hx_dom : (x : H) ∈ dom := ⟨x.2, by
        have hp_eq : WithLp.toLp 2 ((x : H), A₀† x) = p := by
          apply WithLp.ofLp_injective 2
          exact Prod.ext hx1 hx2
        rw [hp_eq]
        exact hpL⟩
      refine ⟨⟨(x : H), hA_dom_eq ▸ hx_dom⟩, rfl.trans hx1, ?_⟩
      change A₀† x = (WithLp.ofLp p).2
      exact hx2
  have hA_ge : A₀ ≤ A := by
    refine ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
    · have hxL : WithLp.toLp 2 (x, A₀ ⟨x, hx⟩) ∈ L := hlo (A₀.mem_sympGraph ⟨x, hx⟩)
      obtain ⟨x', hx1', hx2'⟩ := (mem_sympGraph_iff A₀† _).mp (hhi hxL)
      have hx'eq : (x' : H) = x := hx1'
      have hxadj : x ∈ A₀†.domain := hx'eq ▸ x'.2
      have hAadj : A₀† ⟨x, hxadj⟩ = A₀ ⟨x, hx⟩ := by
        have hxsub : (⟨x, hxadj⟩ : A₀†.domain) = x' := Subtype.ext hx'eq.symm
        rw [hxsub]
        exact hx2'
      rw [hA_dom_eq]
      exact ⟨hxadj, by simpa [hAadj] using hxL⟩
    · have hmem : WithLp.toLp 2 ((x : H), A₀ x) ∈ A.sympGraph := by
        rw [hA_graph]
        exact hlo (A₀.mem_sympGraph x)
      obtain ⟨z, hz1, hz2⟩ := (mem_sympGraph_iff A _).mp hmem
      have hzy : z = y := Subtype.ext (hz1.trans hxy)
      rw [← hzy]
      exact hz2.symm
  have hdA : Dense (A.domain : Set H) := hd.mono (SetLike.coe_subset_coe.mpr hA_ge.1)
  refine ⟨A, hA_ge, domRestrict_le, hA_graph, ?_⟩
  rw [isSelfAdjoint_iff_isLagrangian_sympGraph, hA_graph]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hdA, h⟩⟩

end OperatorGraphL2

section BoundarySpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The boundary symplectic Hilbert space `𝒞 = graph(A₀*) ⊖ graph(A₀)` of a partial linear map
`A₀` in `WithLp 2 (H × H)`. -/
def boundarySpace (A₀ : H →ₗ.[ℝ] H) : Submodule ℝ (WithLp 2 (H × H)) :=
  A₀†.sympGraph ⊓ (A₀.sympGraph)ᗮ

theorem boundarySpace_def (A₀ : H →ₗ.[ℝ] H) :
    A₀.boundarySpace = A₀†.sympGraph ⊓ (A₀.sympGraph)ᗮ := rfl

@[simp, grind =]
theorem mem_boundarySpace_iff (A₀ : H →ₗ.[ℝ] H) (p : WithLp 2 (H × H)) :
    p ∈ A₀.boundarySpace ↔ p ∈ A₀†.sympGraph ∧ p ∈ (A₀.sympGraph)ᗮ := Iff.rfl

theorem isClosed_boundarySpace {A₀ : H →ₗ.[ℝ] H} (hd : Dense (A₀.domain : Set H)) :
    _root_.IsClosed (A₀.boundarySpace : Set (WithLp 2 (H × H))) :=
  ((isClosed_sympGraph_iff A₀†).mpr (adjoint_isClosed hd)).inter (Submodule.isClosed_orthogonal _)

omit [CompleteSpace H] in
private lemma map_graphJ_map_graphJ (S : Submodule ℝ (WithLp 2 (H × H))) :
    (S.map graphJ.toLinearMap).map graphJ.toLinearMap = S := by
  ext p
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    rw [graphJ_graphJ]
    exact S.neg_mem hr
  · intro hp
    refine ⟨-graphJ p, ⟨-p, S.neg_mem hp, ?_⟩, ?_⟩
    · apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp
    · apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp

omit [CompleteSpace H] in
private lemma orthogonal_map_graphJ (S : Submodule ℝ (WithLp 2 (H × H))) :
    (S.map graphJ.toLinearMap)ᗮ = Sᗮ.map graphJ.toLinearMap := by
  ext p
  rw [Submodule.mem_orthogonal, Submodule.mem_map]
  constructor
  · intro hp
    refine ⟨-graphJ p, ?_, ?_⟩
    · rw [Submodule.mem_orthogonal]
      intro u hu
      calc ⟪u, -graphJ p⟫_ℝ = -⟪u, graphJ p⟫_ℝ := inner_neg_right _ _
        _ = -⟪graphJ u, graphJ (graphJ p)⟫_ℝ := by rw [graphJ_inner]
        _ = ⟪graphJ u, p⟫_ℝ := by rw [graphJ_graphJ, inner_neg_right, neg_neg]
        _ = 0 := hp (graphJ u) (Submodule.mem_map_of_mem hu)
    · apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp
  · rintro ⟨q, hq, rfl⟩ u hu
    obtain ⟨r, hr, rfl⟩ := Submodule.mem_map.mp hu
    simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv, graphJ_inner]
    exact (Submodule.mem_orthogonal _ q).mp hq r hr

/-- For a closed densely defined operator `A₀`, `(graph(A₀))ᗮ = J(graph(A₀*))`. -/
theorem orthogonal_sympGraph_eq_map_graphJ {A₀ : H →ₗ.[ℝ] H}
    (hd : Dense (A₀.domain : Set H)) (hcl : A₀.IsClosed) :
    (A₀.sympGraph)ᗮ = A₀†.sympGraph.map graphJ.toLinearMap := by
  have h1 : A₀†.sympGraph = (A₀.sympGraph.map graphJ.toLinearMap)ᗮ :=
    adjoint_sympGraph_eq_orthogonal_map_graphJ hd
  have hcl_map :
      _root_.IsClosed (A₀.sympGraph.map graphJ.toLinearMap : Set (WithLp 2 (H × H))) := by
    have himg : (A₀.sympGraph.map graphJ.toLinearMap : Set (WithLp 2 (H × H))) =
        graphJ.toHomeomorph '' (A₀.sympGraph : Set (WithLp 2 (H × H))) := by
      ext p; simp
    rw [himg]
    exact graphJ.toHomeomorph.isClosed_image.mpr ((isClosed_sympGraph_iff A₀).mpr hcl)
  have h2 : (A₀†.sympGraph)ᗮ = A₀.sympGraph.map graphJ.toLinearMap := by
    rw [h1, Submodule.orthogonal_orthogonal_eq_closure, hcl_map.submodule_topologicalClosure_eq]
  have h3 := congrArg (fun S : Submodule ℝ (WithLp 2 (H × H)) ↦ S.map graphJ.toLinearMap) h2
  rw [← orthogonal_map_graphJ, map_graphJ_map_graphJ] at h3
  have hcl_adj_map :
      _root_.IsClosed (A₀†.sympGraph.map graphJ.toLinearMap : Set (WithLp 2 (H × H))) := by
    have himg : (A₀†.sympGraph.map graphJ.toLinearMap : Set (WithLp 2 (H × H))) =
        graphJ.toHomeomorph '' (A₀†.sympGraph : Set (WithLp 2 (H × H))) := by
      ext p; simp
    rw [himg]
    exact graphJ.toHomeomorph.isClosed_image.mpr
      ((isClosed_sympGraph_iff A₀†).mpr (adjoint_isClosed hd))
  have h4 := congrArg (fun S : Submodule ℝ (WithLp 2 (H × H)) ↦ Sᗮ) h3
  rwa [Submodule.orthogonal_orthogonal_eq_closure, hcl_adj_map.submodule_topologicalClosure_eq,
    eq_comm] at h4

/-- For a closed densely defined operator `A₀`, `𝒞 = graph(A₀*) ∩ J(graph(A₀*))`. -/
theorem boundarySpace_eq_inter_map_graphJ {A₀ : H →ₗ.[ℝ] H}
    (hd : Dense (A₀.domain : Set H)) (hcl : A₀.IsClosed) :
    A₀.boundarySpace = A₀†.sympGraph ⊓ A₀†.sympGraph.map graphJ.toLinearMap := by
  rw [boundarySpace_def, orthogonal_sympGraph_eq_map_graphJ hd hcl]

/-- The boundary space `𝒞` is invariant under `J`. -/
theorem map_graphJ_boundarySpace {A₀ : H →ₗ.[ℝ] H}
    (hd : Dense (A₀.domain : Set H)) (hcl : A₀.IsClosed) :
    A₀.boundarySpace.map graphJ.toLinearMap = A₀.boundarySpace := by
  rw [boundarySpace_eq_inter_map_graphJ hd hcl]
  ext p
  simp only [Submodule.mem_map, Submodule.mem_inf, LinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_toLinearEquiv]
  constructor
  · rintro ⟨_, ⟨hq1, ⟨r, hr, rfl⟩⟩, rfl⟩
    refine ⟨?_, graphJ r, hq1, rfl⟩
    rw [graphJ_graphJ]
    exact A₀†.sympGraph.neg_mem hr
  · rintro ⟨hp1, q, hq1, hqp⟩
    have hqJ : graphJ q ∈ A₀†.sympGraph := by
      change graphJ.toLinearMap q = p at hqp
      exact hqp ▸ hp1
    refine ⟨q, ⟨hq1, ⟨-graphJ q, A₀†.sympGraph.neg_mem hqJ, ?_⟩⟩, hqp⟩
    rw [graphJ.map_neg, graphJ_graphJ, neg_neg]

/-- `graphJ` maps `A₀.boundarySpace` into `A₀.boundarySpace`. -/
theorem graphJ_mem_boundarySpace {A₀ : H →ₗ.[ℝ] H}
    (hd : Dense (A₀.domain : Set H)) (hcl : A₀.IsClosed)
    {p : WithLp 2 (H × H)} (hp : p ∈ A₀.boundarySpace) :
    graphJ p ∈ A₀.boundarySpace := by
  rw [← map_graphJ_boundarySpace hd hcl]
  exact Submodule.mem_map_of_mem hp

/-- The restricted skew-adjoint unitary rotation `J_𝒞` on the boundary space `𝒞`. -/
def boundaryJ {A₀ : H →ₗ.[ℝ] H} (hd : Dense (A₀.domain : Set H)) (hcl : A₀.IsClosed) :
    A₀.boundarySpace ≃L[ℝ] A₀.boundarySpace where
  toFun p := ⟨graphJ (p : WithLp 2 (H × H)), graphJ_mem_boundarySpace hd hcl p.2⟩
  invFun p := ⟨-graphJ (p : WithLp 2 (H × H)),
    A₀.boundarySpace.neg_mem (graphJ_mem_boundarySpace hd hcl p.2)⟩
  map_add' _ _ := Subtype.ext (by apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp [add_comm])
  map_smul' _ _ := Subtype.ext (by apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp)
  left_inv _ := Subtype.ext (by apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp)
  right_inv _ := Subtype.ext (by apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp)
  continuous_toFun := (graphJ.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (graphJ.continuous.comp continuous_subtype_val).neg.subtype_mk _

@[simp, grind =]
theorem coe_boundaryJ_apply {A₀ : H →ₗ.[ℝ] H} (hd : Dense (A₀.domain : Set H))
    (hcl : A₀.IsClosed) (p : A₀.boundarySpace) :
    ((boundaryJ hd hcl p : A₀.boundarySpace) : WithLp 2 (H × H)) =
      graphJ (p : WithLp 2 (H × H)) := rfl

@[simp, grind =]
theorem coe_boundaryJ_symm_apply {A₀ : H →ₗ.[ℝ] H} (hd : Dense (A₀.domain : Set H))
    (hcl : A₀.IsClosed) (p : A₀.boundarySpace) :
    (((boundaryJ hd hcl).symm p : A₀.boundarySpace) : WithLp 2 (H × H)) =
      -graphJ (p : WithLp 2 (H × H)) := rfl

theorem boundaryJ_adjoint {A₀ : H →ₗ.[ℝ] H} (hd : Dense (A₀.domain : Set H))
    (hcl : A₀.IsClosed) [CompleteSpace A₀.boundarySpace] :
    (boundaryJ hd hcl).toContinuousLinearMap.adjoint =
      -(boundaryJ hd hcl).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro p
  apply ext_inner_left ℝ
  intro q
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪(boundaryJ hd hcl q : WithLp 2 (H × H)), (p : WithLp 2 (H × H))⟫_ℝ =
    ⟪(q : WithLp 2 (H × H)), -(boundaryJ hd hcl p : WithLp 2 (H × H))⟫_ℝ
  rw [inner_neg_right, coe_boundaryJ_apply, coe_boundaryJ_apply]
  have h := ContinuousLinearMap.adjoint_inner_right (graphJ (H := H)).toContinuousLinearMap
    (q : WithLp 2 (H × H)) (p : WithLp 2 (H × H))
  rw [graphJ_adjoint] at h
  change ⟪(q : WithLp 2 (H × H)), -graphJ (p : WithLp 2 (H × H))⟫_ℝ =
    ⟪graphJ (q : WithLp 2 (H × H)), (p : WithLp 2 (H × H))⟫_ℝ at h
  rw [inner_neg_right] at h
  exact h.symm

/-- The canonical symplectic form `j_𝒞` induced on the boundary Hilbert space `𝒞` by `J_𝒞`. -/
def boundarySymplecticForm {A₀ : H →ₗ.[ℝ] H} (hd : Dense (A₀.domain : Set H))
    (hcl : A₀.IsClosed) : TauCeti.SymplecticForm A₀.boundarySpace :=
  let _ : CompleteSpace A₀.boundarySpace := (isClosed_boundarySpace hd).completeSpace_coe
  TauCeti.SymplecticForm.ofSkewAdjoint (boundaryJ_adjoint hd hcl)

@[simp, grind =]
theorem boundarySymplecticForm_apply {A₀ : H →ₗ.[ℝ] H} (hd : Dense (A₀.domain : Set H))
    (hcl : A₀.IsClosed) (p q : A₀.boundarySpace) :
    boundarySymplecticForm hd hcl p q =
      graphSymplecticForm (p : WithLp 2 (H × H)) (q : WithLp 2 (H × H)) := by
  let _ : CompleteSpace A₀.boundarySpace := (isClosed_boundarySpace hd).completeSpace_coe
  rw [boundarySymplecticForm, TauCeti.SymplecticForm.ofSkewAdjoint_apply, graphSymplecticForm,
    TauCeti.SymplecticForm.ofSkewAdjoint_apply]
  rfl

theorem boundarySymplecticForm_eq_ofSkewAdjoint {A₀ : H →ₗ.[ℝ] H}
    (hd : Dense (A₀.domain : Set H)) (hcl : A₀.IsClosed) [CompleteSpace A₀.boundarySpace] :
    boundarySymplecticForm hd hcl =
      TauCeti.SymplecticForm.ofSkewAdjoint (boundaryJ_adjoint hd hcl) :=
  TauCeti.SymplecticForm.toBilinForm_injective rfl

theorem sympGraph_sup_boundarySpace {A₀ : H →ₗ.[ℝ] H}
    (hd : Dense (A₀.domain : Set H)) (hsym : A₀.IsFormalAdjoint A₀) (hcl : A₀.IsClosed) :
    A₀.sympGraph ⊔ A₀.boundarySpace = A₀†.sympGraph := by
  have hle : A₀.sympGraph ≤ A₀†.sympGraph := sympGraph_mono (hsym.le_adjoint hd)
  let _ : CompleteSpace A₀.sympGraph := ((isClosed_sympGraph_iff A₀).mpr hcl).completeSpace_coe
  let _ : A₀.sympGraph.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace _
  rw [boundarySpace_def, inf_comm]
  exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle

private lemma graphSymplecticForm_orthogonal_adjoint {A₀ : H →ₗ.[ℝ] H}
    (hd : Dense (A₀.domain : Set H)) (hcl : A₀.IsClosed) :
    graphSymplecticForm.orthogonal A₀†.sympGraph = A₀.sympGraph := by
  ext p
  rw [TauCeti.SymplecticForm.mem_orthogonal_iff]
  have h0 : ∀ q : WithLp 2 (H × H),
      (fun v w ↦ (graphSymplecticForm.toBilinForm v) w) q p = ⟪graphJ q, p⟫_ℝ := fun _ ↦ rfl
  simp_rw [h0]
  have h1 : (∀ q ∈ A₀†.sympGraph, ⟪graphJ q, p⟫_ℝ = 0) ↔
      p ∈ (A₀†.sympGraph.map graphJ.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    exact ⟨fun h _ hr ↦ let ⟨q, hq, hqr⟩ := Submodule.mem_map.mp hr
        hqr ▸ real_inner_comm p (graphJ q) ▸ h q hq,
      fun h q hq ↦ real_inner_comm (graphJ q) p ▸ h (graphJ q) (Submodule.mem_map_of_mem hq)⟩
  rw [h1, ← orthogonal_sympGraph_eq_map_graphJ hd hcl]
  have hcl_G : _root_.IsClosed (A₀.sympGraph : Set (WithLp 2 (H × H))) :=
    (isClosed_sympGraph_iff A₀).mpr hcl
  rw [Submodule.orthogonal_orthogonal_eq_closure, hcl_G.submodule_topologicalClosure_eq]

/-- A subspace `K` between `graph(A₀)` and `graph(A₀*)` is Lagrangian in `(H², j)` if and only if
its boundary projection `K ∩ 𝒞` is Lagrangian in `(𝒞, j_𝒞)`. -/
theorem isLagrangian_sympGraph_iff_isLagrangian_comap_boundarySpace {A₀ : H →ₗ.[ℝ] H}
    (hd : Dense (A₀.domain : Set H)) (hsym : A₀.IsFormalAdjoint A₀) (hcl : A₀.IsClosed)
    {K : Submodule ℝ (WithLp 2 (H × H))} (hlo : A₀.sympGraph ≤ K) (hhi : K ≤ A₀†.sympGraph) :
    graphSymplecticForm.IsLagrangian K ↔
      (boundarySymplecticForm hd hcl).IsLagrangian (K.comap A₀.boundarySpace.subtype) := by
  have hdecomp : ∀ S : Submodule ℝ (WithLp 2 (H × H)),
      A₀.sympGraph ≤ S → S ≤ A₀†.sympGraph →
        S = A₀.sympGraph ⊔ (S.comap A₀.boundarySpace.subtype).map A₀.boundarySpace.subtype := by
    intro S hSlo hShi
    rw [Submodule.map_comap_subtype, ← sup_inf_assoc_of_le _ hSlo,
      sympGraph_sup_boundarySpace hd hsym hcl, inf_eq_right.mpr hShi]
  have hKorth_lo : A₀.sympGraph ≤ graphSymplecticForm.orthogonal K := by
    rw [← graphSymplecticForm_orthogonal_adjoint hd hcl]
    exact TauCeti.SymplecticForm.orthogonal_le hhi
  have hKorth_hi : graphSymplecticForm.orthogonal K ≤ A₀†.sympGraph := by
    rw [adjoint_sympGraph_eq_symplectic_orthogonal hd]
    exact TauCeti.SymplecticForm.orthogonal_le hlo
  have hLorth : (boundarySymplecticForm hd hcl).orthogonal (K.comap A₀.boundarySpace.subtype) =
      (graphSymplecticForm.orthogonal K).comap A₀.boundarySpace.subtype := by
    ext c
    rw [TauCeti.SymplecticForm.mem_orthogonal_iff, Submodule.mem_comap,
      TauCeti.SymplecticForm.mem_orthogonal_iff]
    constructor
    · intro hc k hk
      rw [hdecomp K hlo hhi] at hk
      obtain ⟨g, hg, c', hc', rfl⟩ := Submodule.mem_sup.mp hk
      obtain ⟨c0, hc0, rfl⟩ := Submodule.mem_map.mp hc'
      change ⟪graphJ (g + (c0 : WithLp 2 (H × H))), (c : WithLp 2 (H × H))⟫_ℝ = 0
      rw [graphJ.map_add, inner_add_left]
      have hg_orth : ⟪graphJ g, (c : WithLp 2 (H × H))⟫_ℝ = 0 := by
        have hcM : (c : WithLp 2 (H × H)) ∈ A₀†.sympGraph := c.2.1
        rw [adjoint_sympGraph_eq_symplectic_orthogonal hd,
          TauCeti.SymplecticForm.mem_orthogonal_iff] at hcM
        exact hcM g hg
      have hc_orth : ⟪graphJ (c0 : WithLp 2 (H × H)), (c : WithLp 2 (H × H))⟫_ℝ = 0 := by
        have hc0' := hc c0 hc0
        rw [boundarySymplecticForm_apply, graphSymplecticForm_apply] at hc0'
        have hgs : graphSymplecticForm (c0 : WithLp 2 (H × H)) (c : WithLp 2 (H × H)) =
            ⟪graphJ (c0 : WithLp 2 (H × H)), (c : WithLp 2 (H × H))⟫_ℝ := rfl
        rw [← hgs, graphSymplecticForm_apply]
        exact hc0'
      rw [hg_orth, hc_orth, add_zero]
    · intro hc c0 hc0
      rw [boundarySymplecticForm_apply]
      exact hc (c0 : WithLp 2 (H × H)) (by simpa using hc0)
  rw [isLagrangian_iff_orthogonal_eq, isLagrangian_iff_orthogonal_eq, hLorth]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by rw [hdecomp _ hKorth_lo hKorth_hi, h, ← hdecomp K hlo hhi]⟩

end BoundarySpace

section AbstractBC

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma sympGraph_le_ker_map_iff {A₀ : H →ₗ.[ℝ] H}
    (hd : Dense (A₀.domain : Set H)) (hsym : A₀.IsFormalAdjoint A₀) (hcl : A₀.IsClosed)
    [CompleteSpace A₀†.sympGraph] {m : ℕ}
    (Θ : A₀†.sympGraph →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    A₀.sympGraph ≤ (LinearMap.ker Θ.toLinearMap).map A₀†.sympGraph.subtype ↔
      (LinearMap.range Θ.adjoint.toLinearMap).map A₀†.sympGraph.subtype ≤ A₀.boundarySpace := by
  have hM_orth : (A₀.sympGraph.comap A₀†.sympGraph.subtype)ᗮ =
      A₀.boundarySpace.comap A₀†.sympGraph.subtype := by
    ext p
    rw [Submodule.mem_orthogonal, Submodule.mem_comap]
    constructor
    · intro hp
      refine ⟨p.2, (Submodule.mem_orthogonal _ _).mpr fun q hq ↦ ?_⟩
      simpa [real_inner_comm] using
        hp ⟨q, sympGraph_mono (hsym.le_adjoint hd) hq⟩ (by simpa using hq)
    · intro hp q hq
      simpa [real_inner_comm] using (Submodule.mem_orthogonal _ _).mp hp.2
        (q : WithLp 2 (H × H)) (by simpa using hq)
  have hker_orth : (LinearMap.ker Θ.toLinearMap)ᗮ = LinearMap.range Θ.adjoint.toLinearMap := by
    have _ : FiniteDimensional ℝ (LinearMap.range Θ.adjoint.toLinearMap) :=
      LinearMap.finiteDimensional_range Θ.adjoint.toLinearMap
    have hcl_adj : _root_.IsClosed (LinearMap.range Θ.adjoint.toLinearMap : Set A₀†.sympGraph) :=
      Submodule.isClosed_of_finiteDimensional _
    change Θ.kerᗮ = Θ.adjoint.range
    rw [ContinuousLinearMap.orthogonal_ker, hcl_adj.submodule_topologicalClosure_eq]
  have h1 : A₀.sympGraph ≤ (LinearMap.ker Θ.toLinearMap).map A₀†.sympGraph.subtype ↔
      A₀.sympGraph.comap A₀†.sympGraph.subtype ≤ LinearMap.ker Θ.toLinearMap :=
    ⟨fun h _ hx ↦ let ⟨_, hy, hyx⟩ := Submodule.mem_map.mp (h hx); (Subtype.ext hyx) ▸ hy,
      fun h x hx ↦ Submodule.mem_map.mpr ⟨⟨x, sympGraph_mono (hsym.le_adjoint hd) hx⟩, h hx, rfl⟩⟩
  have h2 : A₀.sympGraph.comap A₀†.sympGraph.subtype ≤ LinearMap.ker Θ.toLinearMap ↔
      (LinearMap.ker Θ.toLinearMap)ᗮ ≤ (A₀.sympGraph.comap A₀†.sympGraph.subtype)ᗮ := by
    have hcl_ker :
        _root_.IsClosed (LinearMap.ker Θ.toLinearMap : Set A₀†.sympGraph) := Θ.isClosed_ker
    have hcl_G : _root_.IsClosed (A₀.sympGraph.comap A₀†.sympGraph.subtype : Set A₀†.sympGraph) :=
      ((isClosed_sympGraph_iff A₀).mpr hcl).preimage continuous_subtype_val
    refine ⟨Submodule.orthogonal_le, fun h ↦ ?_⟩
    have h' := Submodule.orthogonal_le h
    rw [Submodule.orthogonal_orthogonal_eq_closure] at h'
    rw [Submodule.orthogonal_orthogonal_eq_closure] at h'
    rwa [hcl_ker.submodule_topologicalClosure_eq, hcl_G.submodule_topologicalClosure_eq] at h'
  rw [h1, h2, hker_orth, hM_orth]
  exact ⟨fun h p hp ↦ let ⟨_, hq, hqp⟩ := Submodule.mem_map.mp hp; hqp ▸ h hq,
    fun h _ hq ↦ h (Submodule.mem_map_of_mem hq)⟩

private lemma boundary_comp_eq_neg_sympGraph_comp {A₀ : H →ₗ.[ℝ] H}
    (hd : Dense (A₀.domain : Set H)) (hcl : A₀.IsClosed)
    [CompleteSpace A₀†.sympGraph] [A₀†.sympGraph.HasOrthogonalProjection]
    [CompleteSpace A₀.boundarySpace] {m : ℕ}
    (Θ : A₀†.sympGraph →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hc24 : (LinearMap.range Θ.adjoint.toLinearMap).map A₀†.sympGraph.subtype ≤ A₀.boundarySpace) :
    let incCM : A₀.boundarySpace →L[ℝ] A₀†.sympGraph :=
      { toLinearMap := Submodule.inclusion inf_le_left
        cont := continuous_subtype_val.subtype_mk _ }
    (Θ ∘L incCM) ∘L (boundaryJ hd hcl).symm.toContinuousLinearMap ∘L (Θ ∘L incCM).adjoint =
      -(Θ ∘L A₀†.sympGraph.orthogonalProjectionOnto ∘L graphJ.toContinuousLinearMap ∘L
        A₀†.sympGraph.subtypeL ∘L Θ.adjoint) := by
  intro incCM
  ext y i
  have hadj_mem : ((Θ.adjoint y : A₀†.sympGraph) : WithLp 2 (H × H)) ∈ A₀.boundarySpace :=
    hc24 (Submodule.mem_map_of_mem (LinearMap.mem_range_self _ y))
  have hadj_eq : (Θ ∘L incCM).adjoint y = ⟨(Θ.adjoint y : A₀†.sympGraph), hadj_mem⟩ := by
    apply ext_inner_right ℝ
    intro c
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪y, Θ (incCM c)⟫_ℝ = ⟪Θ.adjoint y, incCM c⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left]
  have hJ_M : graphJ ((Θ.adjoint y : A₀†.sympGraph) : WithLp 2 (H × H)) ∈ A₀†.sympGraph :=
    (inf_le_left : A₀.boundarySpace ≤ A₀†.sympGraph) (graphJ_mem_boundarySpace hd hcl hadj_mem)
  have hproj : A₀†.sympGraph.orthogonalProjectionOnto
      (graphJ ((Θ.adjoint y : A₀†.sympGraph) : WithLp 2 (H × H))) =
      ⟨graphJ ((Θ.adjoint y : A₀†.sympGraph) : WithLp 2 (H × H)), hJ_M⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hJ_M⟩
  have hinc : incCM ((boundaryJ hd hcl).symm ((Θ ∘L incCM).adjoint y)) =
      -(A₀†.sympGraph.orthogonalProjectionOnto
        (graphJ ((Θ.adjoint y : A₀†.sympGraph) : WithLp 2 (H × H)))) := by
    apply Subtype.ext
    change ((boundaryJ hd hcl).symm ((Θ ∘L incCM).adjoint y) : WithLp 2 (H × H)) = _
    rw [coe_boundaryJ_symm_apply, hadj_eq, Submodule.coe_neg, hproj]
  have hval := congrArg (fun x ↦ (Θ x) i) hinc
  simpa [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_neg] using hval

/-- **Linear abstract boundary conditions.** For a closed densely defined symmetric operator `A₀`
of finite defect `m` (so `dim 𝒞 = 2m`), `ker Θ` (for `Θ : graph(A₀*) →L ℝᵐ`) is the graph of a
self-adjoint extension `A` of `A₀` if and only if:
1. `Θ` is surjective onto `ℝᵐ`;
2. `range Θ† ⊆ 𝒞` inside `graph(A₀*)`; and
3. `Θ ∘ P_M ∘ J ∘ ι_M ∘ Θ† = 0` (i.e., `Θ J Θ* = 0`). -/
theorem exists_isSelfAdjoint_extension_of_ker_iff {A₀ : H →ₗ.[ℝ] H}
    (hd : Dense (A₀.domain : Set H)) (hsym : A₀.IsFormalAdjoint A₀) (hcl : A₀.IsClosed)
    [CompleteSpace A₀†.sympGraph] [A₀†.sympGraph.HasOrthogonalProjection]
    [FiniteDimensional ℝ A₀.boundarySpace] {m : ℕ}
    (hdim : Module.finrank ℝ A₀.boundarySpace = 2 * m)
    (Θ : A₀†.sympGraph →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    (∃ A : H →ₗ.[ℝ] H, A₀ ≤ A ∧ IsSelfAdjoint A ∧
        A.sympGraph = (LinearMap.ker Θ.toLinearMap).map A₀†.sympGraph.subtype) ↔
      Function.Surjective Θ ∧
        (LinearMap.range Θ.adjoint.toLinearMap).map A₀†.sympGraph.subtype ≤ A₀.boundarySpace ∧
        Θ ∘L A₀†.sympGraph.orthogonalProjectionOnto ∘L graphJ.toContinuousLinearMap ∘L
          A₀†.sympGraph.subtypeL ∘L Θ.adjoint = 0 := by
  let hCM : A₀.boundarySpace ≤ A₀†.sympGraph := inf_le_left
  let incCM : A₀.boundarySpace →L[ℝ] A₀†.sympGraph :=
    { toLinearMap := Submodule.inclusion hCM
      cont := continuous_subtype_val.subtype_mk _ }
  let ΘC : A₀.boundarySpace →L[ℝ] EuclideanSpace ℝ (Fin m) := Θ ∘L incCM
  have hker_eq : (((LinearMap.ker Θ.toLinearMap).map A₀†.sympGraph.subtype).comap
      A₀.boundarySpace.subtype) = LinearMap.ker ΘC.toLinearMap := by
    ext c
    simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_map, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, ΘC, ContinuousLinearMap.comp_apply]
    exact ⟨fun ⟨y, hy, hyc⟩ ↦ (Subtype.ext hyc : y = incCM c) ▸ hy, fun hc ↦ ⟨incCM c, hc, rfl⟩⟩
  constructor
  · rintro ⟨A, hlo, hAsa, hAgr⟩
    have hlo' : A₀.sympGraph ≤ (LinearMap.ker Θ.toLinearMap).map A₀†.sympGraph.subtype :=
      hAgr ▸ sympGraph_mono hlo
    have hc24 := (sympGraph_le_ker_map_iff hd hsym hcl Θ).mp hlo'
    have hhi' : (LinearMap.ker Θ.toLinearMap).map A₀†.sympGraph.subtype ≤ A₀†.sympGraph :=
      Submodule.map_subtype_le _ _
    have hL_lag : (boundarySymplecticForm hd hcl).IsLagrangian
        (((LinearMap.ker Θ.toLinearMap).map A₀†.sympGraph.subtype).comap
          A₀.boundarySpace.subtype) := by
      rw [← isLagrangian_sympGraph_iff_isLagrangian_comap_boundarySpace hd hsym hcl hlo' hhi',
        ← hAgr]
      exact (isSelfAdjoint_iff_isLagrangian_sympGraph A).mp hAsa |>.2
    rw [hker_eq, boundarySymplecticForm_eq_ofSkewAdjoint hd hcl,
      TauCeti.SymplecticForm.isLagrangian_ker_ofSkewAdjoint_iff
        (boundaryJ_adjoint hd hcl) ΘC hdim (by simp)] at hL_lag
    refine ⟨fun y ↦ let ⟨c, hc⟩ := hL_lag.1 y; ⟨incCM c, hc⟩, hc24, ?_⟩
    have heq := boundary_comp_eq_neg_sympGraph_comp hd hcl Θ hc24
    change ΘC ∘L (boundaryJ hd hcl).symm.toContinuousLinearMap ∘L ΘC.adjoint = _ at heq
    rw [hL_lag.2, eq_comm, neg_eq_zero] at heq
    exact heq
  · rintro ⟨hsurj, hc24, hcomp⟩
    have hlo' := (sympGraph_le_ker_map_iff hd hsym hcl Θ).mpr hc24
    have hhi' : (LinearMap.ker Θ.toLinearMap).map A₀†.sympGraph.subtype ≤ A₀†.sympGraph :=
      Submodule.map_subtype_le _ _
    have hL_lag : (boundarySymplecticForm hd hcl).IsLagrangian
        (((LinearMap.ker Θ.toLinearMap).map A₀†.sympGraph.subtype).comap
          A₀.boundarySpace.subtype) := by
      rw [hker_eq, boundarySymplecticForm_eq_ofSkewAdjoint hd hcl,
        TauCeti.SymplecticForm.isLagrangian_ker_ofSkewAdjoint_iff
          (boundaryJ_adjoint hd hcl) ΘC hdim (by simp)]
      refine ⟨fun y ↦ ?_, ?_⟩
      · obtain ⟨p, hp⟩ := hsurj y
        have hqM : (p : WithLp 2 (H × H)) ∈ A₀.sympGraph ⊔ A₀.boundarySpace := by
          rw [sympGraph_sup_boundarySpace hd hsym hcl]
          exact p.2
        obtain ⟨g, hg, c, hc, hgc⟩ := Submodule.mem_sup.mp hqM
        have hgM : g ∈ A₀†.sympGraph := sympGraph_mono (hsym.le_adjoint hd) hg
        have hg_ker : (⟨g, hgM⟩ : A₀†.sympGraph) ∈ LinearMap.ker Θ.toLinearMap := by
          obtain ⟨z, hz, hzg⟩ := Submodule.mem_map.mp (hlo' hg)
          have hzg' : z = ⟨g, hgM⟩ := Subtype.ext hzg
          rwa [hzg'] at hz
        have hp_split : p = ⟨g, hgM⟩ + incCM ⟨c, hc⟩ := Subtype.ext hgc.symm
        refine ⟨⟨c, hc⟩, ?_⟩
        change Θ (incCM ⟨c, hc⟩) = y
        rw [← hp, hp_split, Θ.map_add, show Θ ⟨g, hgM⟩ = 0 from hg_ker, zero_add]
      · have heq := boundary_comp_eq_neg_sympGraph_comp hd hcl Θ hc24
        change ΘC ∘L (boundaryJ hd hcl).symm.toContinuousLinearMap ∘L ΘC.adjoint = _ at heq
        rw [heq, hcomp, neg_zero]
    obtain ⟨A, hloA, _, hAgr, hAsa⟩ := exists_operator_of_sympGraph_le hd hlo' hhi'
    refine ⟨A, hloA, hAsa.mpr ?_, hAgr⟩
    rwa [isLagrangian_sympGraph_iff_isLagrangian_comap_boundarySpace hd hsym hcl hlo' hhi']

end AbstractBC

end LinearPMap

end
