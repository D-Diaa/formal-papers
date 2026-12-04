/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-!
# High-Rank Cones in Banach Spaces, k-Monotonicity, and Projective Contraction

This module develops the linear-algebraic and Banach-space theory of closed cones of rank `k`,
strictly cone-positive linear operators, the graph transform on `k`-dimensional subspaces,
projective contraction, and the generalized Krein-Rutman / Perron-Frobenius invariant splitting.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `IsCone`: A nonempty closed subset of a real normed space invariant under real scalar
  multiplication.
* `IsRankKCone`: A cone containing a `k`-dimensional subspace and no subspace of dimension
  greater than `k`.
* `standardCone`: The canonical rank-`k` norm cone `{x | ‖x - P x‖ ≤ α * ‖P x‖}` associated with
  a continuous finite-rank projection `P`.
* `graphSubmodule`, `cographSubmodule`: Graph subspaces over `P.range` and `P.ker`.
* `IsConeInvariant`, `IsStrictlyConePositive`: Cone-preserving and strictly cone-positive bounded
  linear operators.
* `graphTransform`, `cographTransform`: Induced projective actions of a bounded linear operator on
  bounded linear maps `P.range →L[ℝ] P.ker` and `P.ker →L[ℝ] P.range`.

## Main results

* `isRankKCone_iff_no_succ_dim`: Equivalence between bounding all subspaces in `C` by dimension `k`
  and forbidding `(k + 1)`-dimensional subspaces in `C`.
* `isRankKCone_standardCone`: Every finite-rank continuous projection `P` of rank `k` generates a
  rank-`k` cone `standardCone P α` for any `α ≥ 0`.
* `existsUnique_graph_of_subset_standardCone`: Every `k`-dimensional subspace contained in
  `standardCone P α` is uniquely the graph of a continuous linear map `L : P.range →L[ℝ] P.ker`
  with `‖L‖ ≤ α`.
* `isStrictlyConePositive_of_block_bounds`: Explicit block-operator bounds guaranteeing strict
  cone positivity.
* `existsUnique_invariant_rankK_subspace`: Projective contraction via Banach's fixed-point theorem
  yielding a unique `T`-invariant `k`-dimensional subspace `W* ⊆ standardCone P α` with exponential
  attraction of all `k`-dimensional subspaces in the cone.
* `exists_invariant_splitting_and_domination`: Existence of a `T`-invariant topological splitting
  `E = W* ⊕ V*` with `dim W* = k`, `W* ⊆ standardCone P α`, `V* ∩ standardCone P α = {0}`, and
  exponential spectral domination on `W*` over `V*`.

## References

* G. Fusco and W. M. Oliva, *A Perron theorem for the existence of invariant subspaces*,
  Ann. Mat. Pura Appl. (4) **160** (1991), 63–76. DOI: `10.1007/bf01764120`.
* P. Poláčik and I. Tereščák, *Exponential separation and invariant bundles for maps in ordered
  Banach spaces with applications to parabolic equations*, J. Dynam. Differential Equations **5**
  (1993), 279–303. DOI: `10.1007/bf01053163`.
* L. Feng, Y. Wang, and J. Wu, *Semiflows "monotone with respect to high-rank cones" on a Banach
  space*, SIAM J. Math. Anal. **49** (2017), 142–161. DOI: `10.1137/16m1064295`.
-/

public section

namespace PaperLib.Dynamics.Topological.HighRankCone.RankKCone

open Filter Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Section 1: Cones and Cones of Rank `k` -/

/-- A (symmetric) cone in a real normed space is a nonempty closed subset invariant under
multiplication by all real scalars. -/
@[expose] def IsCone (C : Set E) : Prop :=
  IsClosed C ∧ C.Nonempty ∧ ∀ (t : ℝ) {x : E}, x ∈ C → t • x ∈ C

/-- Every cone contains the origin. -/
lemma IsCone.zero_mem {C : Set E} (hC : IsCone C) : (0 : E) ∈ C := by
  rcases hC.2.1 with ⟨x, hx⟩
  simpa using hC.2.2 0 hx

/-- A cone is closed under real scalar multiplication. -/
lemma IsCone.smul_mem {C : Set E} (hC : IsCone C) (t : ℝ) {x : E} (hx : x ∈ C) : t • x ∈ C :=
  hC.2.2 t hx

/-- Membership in a cone is invariant under nonzero real scalar multiplication. -/
lemma IsCone.smul_mem_iff {C : Set E} (hC : IsCone C) {t : ℝ} (ht : t ≠ 0) {x : E} :
    t • x ∈ C ↔ x ∈ C :=
  ⟨fun h => by simpa [inv_smul_smul₀ ht] using hC.smul_mem t⁻¹ h, hC.smul_mem t⟩

/-- A cone `C` has rank `k` if it contains a `k`-dimensional subspace and every subspace contained
in `C` is finite-dimensional of dimension at most `k`. -/
@[expose] def IsRankKCone (k : ℕ) (C : Set E) : Prop :=
  IsCone C ∧
    (∃ W : Submodule ℝ E, Module.Finite ℝ W ∧ Module.finrank ℝ W = k ∧ (W : Set E) ⊆ C) ∧
    (∀ U : Submodule ℝ E, (U : Set E) ⊆ C → Module.Finite ℝ U ∧ Module.finrank ℝ U ≤ k)

private lemma exists_submodule_finrank_eq_of_not_finite {U : Submodule ℝ E}
    (hU : ¬ Module.Finite ℝ U) (n : ℕ) :
    ∃ W : Submodule ℝ E, W ≤ U ∧ Module.Finite ℝ W ∧ Module.finrank ℝ W = n := by
  induction n with
  | zero =>
    exact ⟨⊥, bot_le, inferInstance, finrank_bot ℝ E⟩
  | succ n ih =>
    rcases ih with ⟨W, hWU, hW, hdim⟩
    have : Module.Finite ℝ W := hW
    have hnotle : ¬ U ≤ W := fun hUW => hU (le_antisymm hUW hWU ▸ hW)
    obtain ⟨u, huU, huW⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
    have hu0 : u ≠ 0 := fun h => huW (h ▸ W.zero_mem)
    have : Module.Finite ℝ (Submodule.span ℝ ({u} : Set E)) :=
      Module.Finite.span_of_finite ℝ (Set.finite_singleton u)
    refine ⟨W ⊔ Submodule.span ℝ {u},
      sup_le hWU (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huU)),
      inferInstance, ?_⟩
    have hinf : W ⊓ Submodule.span ℝ {u} = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hxW, hxS⟩
      rcases Submodule.mem_span_singleton.mp hxS with ⟨c, rfl⟩
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        have : u ∈ W := by
          simpa [hc] using W.smul_mem c⁻¹ hxW
        exact huW this
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {u})
    rw [hinf, finrank_bot, add_zero, hdim, finrank_span_singleton hu0] at hadd
    exact hadd

private lemma exists_submodule_finrank_eq_of_le {U : Submodule ℝ E} [Module.Finite ℝ U]
    {n : ℕ} (hn : n ≤ Module.finrank ℝ U) :
    ∃ W : Submodule ℝ E, W ≤ U ∧ Module.Finite ℝ W ∧ Module.finrank ℝ W = n := by
  let b := Module.finBasis ℝ U
  let v : Fin n → E := fun i => (b (Fin.castLE hn i) : E)
  have hv : LinearIndependent ℝ v :=
    (b.linearIndependent.comp (Fin.castLE hn) (Fin.castLE_injective hn)).map'
      U.subtype U.ker_subtype
  let bW := Module.Basis.span hv
  refine ⟨Submodule.span ℝ (Set.range v), ?_, Module.Finite.of_basis bW, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (b (Fin.castLE hn i)).2
  · simpa using Module.finrank_eq_card_basis bW

/-- A cone has rank `k` if and only if it contains a `k`-dimensional subspace and contains no
`(k + 1)`-dimensional subspace. -/
theorem isRankKCone_iff_no_succ_dim {k : ℕ} {C : Set E} :
    IsRankKCone k C ↔
      IsCone C ∧
      (∃ W : Submodule ℝ E, Module.Finite ℝ W ∧ Module.finrank ℝ W = k ∧ (W : Set E) ⊆ C) ∧
      (∀ U : Submodule ℝ E, Module.Finite ℝ U → (U : Set E) ⊆ C → Module.finrank ℝ U ≠ k + 1) := by
  constructor
  · rintro ⟨hC, hW, hmax⟩
    refine ⟨hC, hW, fun U _ hUC => ?_⟩
    have hle := (hmax U hUC).2
    omega
  · rintro ⟨hC, hW, hno⟩
    refine ⟨hC, hW, fun U hUC => ?_⟩
    have hfin : Module.Finite ℝ U := by
      by_contra hnotfin
      rcases exists_submodule_finrank_eq_of_not_finite hnotfin (k + 1) with
        ⟨W, hWU, hWfin, hWdim⟩
      exact hno W hWfin (fun x hx => hUC (hWU hx)) hWdim
    refine ⟨hfin, ?_⟩
    by_contra hgt
    have hk1 : k + 1 ≤ Module.finrank ℝ U := by omega
    rcases exists_submodule_finrank_eq_of_le hk1 with ⟨W, hWU, hWfin, hWdim⟩
    exact hno W hWfin (fun x hx => hUC (hWU hx)) hWdim

/-- If `V` is a subspace of codimension `k` (complementary to a `k`-dimensional subspace `W₀`)
intersecting a set `C` only at `0`, then every `k`-dimensional subspace `U ⊆ C` is complementary
to `V`. -/
theorem isCompl_of_disjoint_cone {k : ℕ} {C : Set E} {W₀ V U : Submodule ℝ E}
    (hW₀V : IsCompl W₀ V) [Module.Finite ℝ W₀] (hdimW₀ : Module.finrank ℝ W₀ = k)
    (hVC : (V : Set E) ∩ C ⊆ {0})
    [Module.Finite ℝ U] (hdimU : Module.finrank ℝ U = k) (hUC : (U : Set E) ⊆ C) :
    IsCompl U V := by
  have hdisj : Disjoint U V := by
    rw [Submodule.disjoint_def]
    intro x hxU hxV
    have hx : x ∈ (V : Set E) ∩ C := ⟨hxV, hUC hxU⟩
    exact Set.mem_singleton_iff.mp (hVC hx)
  have he_inj : Function.Injective (V.mkQ.comp W₀.subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hwV : (w : E) ∈ V := (Submodule.Quotient.mk_eq_zero V).mp hw
    exact Subtype.ext (Submodule.disjoint_def.mp hW₀V.disjoint w w.2 hwV)
  have he_surj : Function.Surjective (V.mkQ.comp W₀.subtype) := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective V q
    have hx : x ∈ W₀ ⊔ V := by
      rw [hW₀V.sup_eq_top]
      trivial
    rcases Submodule.mem_sup.mp hx with ⟨w, hw, v, hv, rfl⟩
    refine ⟨⟨w, hw⟩, ?_⟩
    change V.mkQ w = V.mkQ (w + v)
    have hv0 : V.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero V).mpr hv
    rw [map_add, hv0, add_zero]
  let e : W₀ ≃ₗ[ℝ] E ⧸ V := LinearEquiv.ofBijective _ ⟨he_inj, he_surj⟩
  have : Module.Finite ℝ (E ⧸ V) := Module.Finite.equiv e
  have hdimQ : Module.finrank ℝ (E ⧸ V) = k := by
    rw [← e.finrank_eq, hdimW₀]
  have hf_inj : Function.Injective (V.mkQ.comp U.subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have huV : (u : E) ∈ V := (Submodule.Quotient.mk_eq_zero V).mp hu
    exact Subtype.ext (Submodule.disjoint_def.mp hdisj u u.2 huV)
  have hf_surj : Function.Surjective (V.mkQ.comp U.subtype) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdimU.trans hdimQ.symm)).mp hf_inj
  refine ⟨hdisj, ?_⟩
  rw [codisjoint_iff, eq_top_iff]
  intro x _
  obtain ⟨u, hu⟩ := hf_surj (V.mkQ x)
  have hsub : x - (u : E) ∈ V := by
    rw [← Submodule.Quotient.mk_eq_zero V]
    change V.mkQ (x - (u : E)) = 0
    rw [map_sub, sub_eq_zero]
    exact hu.symm
  exact Submodule.mem_sup.mpr ⟨u, u.2, x - u, hsub, by abel⟩

/-! ### Section 2: Standard Norm Cones of Rank `k` and Graph Representation -/

/-- The standard norm cone of aperture `α` associated with a continuous linear projection `P`:
the set of vectors whose kernel component has norm at most `α` times their range component. -/
@[expose] def standardCone (P : E →L[ℝ] E) (α : ℝ) : Set E :=
  { x : E | ‖x - P x‖ ≤ α * ‖P x‖ }

/-- Membership characterization for `standardCone`. -/
@[simp] lemma mem_standardCone_iff {P : E →L[ℝ] E} {α : ℝ} {x : E} :
    x ∈ standardCone P α ↔ ‖x - P x‖ ≤ α * ‖P x‖ := Iff.rfl

/-- For any continuous idempotent projection `P` of finite rank `k` and any `α ≥ 0`,
`standardCone P α` is a closed cone of rank `k`. -/
theorem isRankKCone_standardCone {k : ℕ} {P : E →L[ℝ] E} (hP : IsIdempotentElem P)
    [Module.Finite ℝ P.range] (hdim : Module.finrank ℝ P.range = k) {α : ℝ} (hα : 0 ≤ α) :
    IsRankKCone k (standardCone P α) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨P.range, inferInstance, hdim, ?_⟩, ?_⟩
  · exact isClosed_le (continuous_id.sub P.continuous).norm
      (continuous_const.mul P.continuous.norm)
  · exact ⟨0, by simp⟩
  · intro t x hx
    change ‖t • x - P (t • x)‖ ≤ α * ‖P (t • x)‖
    rw [map_smul, ← smul_sub, norm_smul, norm_smul]
    have hmul := mul_le_mul_of_nonneg_left hx (norm_nonneg t)
    linarith
  · intro x hx
    rcases hx with ⟨y, rfl⟩
    have hPy : P (P y) = P y := by
      simpa [mul_apply_eq_comp] using congrArg (fun f : E →L[ℝ] E => f y) hP
    change ‖P y - P (P y)‖ ≤ α * ‖P (P y)‖
    rw [hPy, sub_self, norm_zero]
    positivity
  · intro U hU
    let f : U →ₗ[ℝ] P.range :=
      (P.toLinearMap.domRestrict U).codRestrict P.range (fun u => ⟨u.1, rfl⟩)
    have hf : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have hPu : P u.1 = 0 := congrArg Subtype.val hu
      have huC : ‖u.1 - P u.1‖ ≤ α * ‖P u.1‖ := hU u.2
      rw [hPu, sub_zero, norm_zero, mul_zero] at huC
      exact Subtype.ext (norm_le_zero_iff.mp huC)
    have : Module.Finite ℝ U := Module.Finite.of_injective f hf
    exact ⟨inferInstance, hdim ▸ LinearMap.finrank_le_finrank_of_injective hf⟩

/-- When `α > 0`, every nonzero vector in `P.range` lies in the topological interior of
`standardCone P α`. -/
theorem range_subset_interior_standardCone {P : E →L[ℝ] E} (hP : IsIdempotentElem P)
    {α : ℝ} (hα : 0 < α) :
    (P.range : Set E) \ {0} ⊆ interior (standardCone P α) := by
  have hU_open : IsOpen {y : E | ‖y - P y‖ < α * ‖P y‖} :=
    isOpen_lt (continuous_id.sub P.continuous).norm (continuous_const.mul P.continuous.norm)
  have hU_sub : {y : E | ‖y - P y‖ < α * ‖P y‖} ⊆ interior (standardCone P α) :=
    interior_maximal
      (fun x (hx : ‖x - P x‖ < α * ‖P x‖) => (le_of_lt hx : ‖x - P x‖ ≤ α * ‖P x‖)) hU_open
  intro x hx
  apply hU_sub
  rcases hx with ⟨⟨y, rfl⟩, hx0⟩
  have hne : P y ≠ 0 := by simpa using hx0
  have hPx : P (P y) = P y := by
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun hP y
  change ‖P y - P (P y)‖ < α * ‖P (P y)‖
  rw [hPx, sub_self, norm_zero]
  exact mul_pos hα (norm_pos_iff.mpr hne)

/-- The graph subspace `{ w + L w | w ∈ P.range }` of a continuous linear map
`L : P.range →L[ℝ] P.ker`. -/
@[expose] def graphSubmodule (P : E →L[ℝ] E) (L : P.range →L[ℝ] P.ker) : Submodule ℝ E :=
  LinearMap.range (P.range.subtype + P.ker.subtype.comp L.toLinearMap)

/-- The cograph subspace `{ K v + v | v ∈ P.ker }` of a continuous linear map
`K : P.ker →L[ℝ] P.range`. -/
@[expose] def cographSubmodule (P : E →L[ℝ] E) (K : P.ker →L[ℝ] P.range) : Submodule ℝ E :=
  LinearMap.range (P.range.subtype.comp K.toLinearMap + P.ker.subtype)

/-- Membership characterization for `graphSubmodule`. -/
lemma mem_graphSubmodule_iff {P : E →L[ℝ] E} {L : P.range →L[ℝ] P.ker} {v : E} :
    v ∈ graphSubmodule P L ↔ ∃ w : P.range, (w : E) + (L w : E) = v :=
  LinearMap.mem_range

/-- Membership characterization for `cographSubmodule`. -/
lemma mem_cographSubmodule_iff {P : E →L[ℝ] E} {K : P.ker →L[ℝ] P.range} {v : E} :
    v ∈ cographSubmodule P K ↔ ∃ u : P.ker, (K u : E) + (u : E) = v :=
  LinearMap.mem_range

/-- The graph of any `L : P.range →L[ℝ] P.ker` has the same finite dimension as `P.range`. -/
lemma graphSubmodule_finrank {P : E →L[ℝ] E} (hP : IsIdempotentElem P)
    [Module.Finite ℝ P.range] (L : P.range →L[ℝ] P.ker) :
    Module.Finite ℝ (graphSubmodule P L) ∧
      Module.finrank ℝ (graphSubmodule P L) = Module.finrank ℝ P.range := by
  let f : P.range →ₗ[ℝ] E := P.range.subtype + P.ker.subtype.comp L.toLinearMap
  have hPf : ∀ w : P.range, P (f w) = (w : E) := by
    intro w
    have hw : P (w : E) = (w : E) := by
      rcases w.2 with ⟨x, hx⟩
      rw [← hx]
      exact congrArg (fun Q : E →L[ℝ] E => Q x) hP
    have hLw : P (L w : E) = 0 := LinearMap.mem_ker.mp (L w).2
    simp only [f, LinearMap.add_apply, Submodule.coe_subtype, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, map_add, hw, hLw, add_zero]
  have hf : Function.Injective f := by
    intro w₁ w₂ h
    apply Subtype.ext
    rw [← hPf w₁, ← hPf w₂, h]
  let e : P.range ≃ₗ[ℝ] graphSubmodule P L := LinearEquiv.ofInjective f hf
  exact ⟨Module.Finite.equiv e, e.finrank_eq.symm⟩

/-- The graph of `L : P.range →L[ℝ] P.ker` is contained in `standardCone P α` if and only if
`‖L‖ ≤ α`. -/
lemma graphSubmodule_subset_standardCone_iff {P : E →L[ℝ] E} (hP : IsIdempotentElem P)
    {α : ℝ} (hα : 0 ≤ α) (L : P.range →L[ℝ] P.ker) :
    (graphSubmodule P L : Set E) ⊆ standardCone P α ↔ ‖L‖ ≤ α := by
  have hPw : ∀ w : P.range, P w = w := by
    rintro ⟨w, ⟨y, rfl⟩⟩
    exact congrArg (fun f : E →L[ℝ] E => f y) hP
  have hPker : ∀ v : P.ker, P v = 0 := fun v => v.2
  rw [ContinuousLinearMap.opNorm_le_iff hα]
  constructor
  · intro h w
    have hx : (w : E) + (L w : E) ∈ (graphSubmodule P L : Set E) := ⟨w, rfl⟩
    have hmem : ‖((w : E) + (L w : E)) - P ((w : E) + (L w : E))‖ ≤
        α * ‖P ((w : E) + (L w : E))‖ := h hx
    have hPx : P ((w : E) + (L w : E)) = (w : E) := by
      rw [map_add, hPw w, hPker (L w), add_zero]
    rw [hPx, add_sub_cancel_left] at hmem
    exact hmem
  · rintro h _ ⟨w, rfl⟩
    change ‖((w : E) + (L w : E)) - P ((w : E) + (L w : E))‖ ≤
      α * ‖P ((w : E) + (L w : E))‖
    have hPx : P ((w : E) + (L w : E)) = (w : E) := by
      rw [map_add, hPw w, hPker (L w), add_zero]
    rw [hPx, add_sub_cancel_left]
    exact h w

/-- Every `k`-dimensional subspace contained in `standardCone P α` is uniquely the graph of a
continuous linear map `L : P.range →L[ℝ] P.ker` with `‖L‖ ≤ α`. -/
theorem existsUnique_graph_of_subset_standardCone {k : ℕ} {P : E →L[ℝ] E}
    (hP : IsIdempotentElem P) [Module.Finite ℝ P.range] (hdim : Module.finrank ℝ P.range = k)
    {α : ℝ} (hα : 0 ≤ α) {U : Submodule ℝ E} [Module.Finite ℝ U]
    (hdimU : Module.finrank ℝ U = k) (hUC : (U : Set E) ⊆ standardCone P α) :
    ∃! L : P.range →L[ℝ] P.ker, ‖L‖ ≤ α ∧ U = graphSubmodule P L := by
  have hP_apply : ∀ x : E, P (P x) = P x := fun x =>
    ContinuousLinearMap.ext_iff.mp hP x
  have hP_range : ∀ w : P.range, P (w : E) = (w : E) := by
    rintro ⟨_, x, rfl⟩
    exact hP_apply x
  let φ : U →ₗ[ℝ] P.range := P.toLinearMap.rangeRestrict.comp U.subtype
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hPu : P (u : E) = 0 := congrArg Subtype.val hu
    have huC : (u : E) ∈ standardCone P α := hUC u.2
    simp only [standardCone, Set.mem_ofPred_eq, hPu, sub_zero, norm_zero, mul_zero] at huC
    exact Subtype.ext (norm_le_zero_iff.mp huC)
  have hφ_surj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdimU.trans hdim.symm)).mp hφ_inj
  let e : U ≃ₗ[ℝ] P.range := LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have hPe : ∀ w : P.range, P (e.symm w : E) = (w : E) := fun w =>
    congrArg Subtype.val (e.apply_symm_apply w)
  let L₀ : P.range →ₗ[ℝ] P.ker :=
    LinearMap.codRestrict P.ker (U.subtype.comp e.symm.toLinearMap - P.range.subtype) fun w => by
      change P ((e.symm w : E) - (w : E)) = 0
      rw [map_sub, hPe w, hP_range w, sub_self]
  let L : P.range →L[ℝ] P.ker := L₀.toContinuousLinearMap
  have hL_apply : ∀ w : P.range, (L w : E) = (e.symm w : E) - (w : E) := fun _ => rfl
  have hU_eq : U = graphSubmodule P L := by
    ext x
    constructor
    · intro hx
      refine ⟨φ ⟨x, hx⟩, ?_⟩
      have he : e.symm (φ ⟨x, hx⟩) = ⟨x, hx⟩ := e.symm_apply_apply ⟨x, hx⟩
      change (φ ⟨x, hx⟩ : E) + (L (φ ⟨x, hx⟩) : E) = x
      rw [hL_apply, he]
      abel_nf
    · rintro ⟨w, rfl⟩
      have hxw : (w : E) + (L w : E) = (e.symm w : E) := by
        rw [hL_apply]
        abel
      change (w : E) + (L w : E) ∈ U
      rw [hxw]
      exact (e.symm w).2
  have hL_norm : ‖L‖ ≤ α :=
    (graphSubmodule_subset_standardCone_iff hP hα L).mp (hU_eq ▸ hUC)
  refine ⟨L, ⟨hL_norm, hU_eq⟩, fun L' ⟨_, hU_eq'⟩ => ?_⟩
  apply ContinuousLinearMap.ext
  intro w
  apply Subtype.ext
  have hmem : (w : E) + (L' w : E) ∈ graphSubmodule P L := by
    rw [← hU_eq, hU_eq']
    exact ⟨w, rfl⟩
  rcases hmem with ⟨w', hw'⟩
  change (w' : E) + (L w' : E) = (w : E) + (L' w : E) at hw'
  have hkerL : P (L w' : E) = 0 := LinearMap.mem_ker.mp (L w').2
  have hkerL' : P (L' w : E) = 0 := LinearMap.mem_ker.mp (L' w).2
  have hww' : (w' : E) = (w : E) := by
    have hPeq := congrArg P hw'
    simp only [map_add, hP_range, hkerL, hkerL', add_zero] at hPeq
    exact hPeq
  have hw_eq : w' = w := Subtype.ext hww'
  subst hw_eq
  exact add_left_cancel hw'.symm

/-! ### Section 3: Cone Invariance, Strict Positivity, and Block Decomposition -/

/-- A bounded linear operator `T` is cone-invariant (`C`-monotonic) if `T(C) ⊆ C`. -/
@[expose] def IsConeInvariant (T : E →L[ℝ] E) (C : Set E) : Prop :=
  ∀ x ∈ C, T x ∈ C

/-- A bounded linear operator `T` is strictly `C`-positive if it maps every nonzero vector of `C`
into the interior of `C` without annihilating it. -/
@[expose] def IsStrictlyConePositive (T : E →L[ℝ] E) (C : Set E) : Prop :=
  ∀ x ∈ C, x ≠ 0 → T x ∈ interior C ∧ T x ≠ 0

/-- The `(P.range, P.range)` block `w ↦ P (T w)` of `T` with respect to an idempotent `P`. -/
@[expose] def blockA (P : E →L[ℝ] E) (T : E →L[ℝ] E) : P.range →L[ℝ] P.range :=
  (P.comp (T.comp P.range.subtypeL)).codRestrict P.range (fun w => ⟨T w, rfl⟩)

/-- The `(P.ker, P.range)` block `v ↦ P (T v)` of `T` with respect to an idempotent `P`. -/
@[expose] def blockB (P : E →L[ℝ] E) (T : E →L[ℝ] E) : P.ker →L[ℝ] P.range :=
  (P.comp (T.comp P.ker.subtypeL)).codRestrict P.range (fun v => ⟨T v, rfl⟩)

/-- The `(P.range, P.ker)` block `w ↦ T w - P (T w)` of `T` with respect to an idempotent `P`. -/
@[expose] def blockC (P : E →L[ℝ] E) (hP : IsIdempotentElem P) (T : E →L[ℝ] E) :
    P.range →L[ℝ] P.ker :=
  ((ContinuousLinearMap.id ℝ E - P).comp (T.comp P.range.subtypeL)).codRestrict P.ker (fun w => by
    change P (T w - P (T w)) = 0
    have hPP : P (P (T w)) = P (T w) := by
      simpa [mul_apply_eq_comp] using congrArg (fun f => f (T w)) hP.eq
    rw [map_sub, hPP, sub_self])

/-- The `(P.ker, P.ker)` block `v ↦ T v - P (T v)` of `T` with respect to an idempotent `P`. -/
@[expose] def blockD (P : E →L[ℝ] E) (hP : IsIdempotentElem P) (T : E →L[ℝ] E) :
    P.ker →L[ℝ] P.ker :=
  ((ContinuousLinearMap.id ℝ E - P).comp (T.comp P.ker.subtypeL)).codRestrict P.ker (fun v => by
    change P (T v - P (T v)) = 0
    have hPP : P (P (T v)) = P (T v) := by
      simpa [mul_apply_eq_comp] using congrArg (fun f => f (T v)) hP.eq
    rw [map_sub, hPP, sub_self])

/-- Action of `blockA P T` on elements of `P.range`. -/
lemma blockA_apply (P T : E →L[ℝ] E) (w : P.range) :
    (blockA P T w : E) = P (T w) := rfl

/-- Action of `blockB P T` on elements of `P.ker`. -/
lemma blockB_apply (P T : E →L[ℝ] E) (v : P.ker) :
    (blockB P T v : E) = P (T v) := rfl

/-- Action of `blockC P hP T` on elements of `P.range`. -/
lemma blockC_apply (P : E →L[ℝ] E) (hP : IsIdempotentElem P) (T : E →L[ℝ] E) (w : P.range) :
    (blockC P hP T w : E) = T w - P (T w) := rfl

/-- Action of `blockD P hP T` on elements of `P.ker`. -/
lemma blockD_apply (P : E →L[ℝ] E) (hP : IsIdempotentElem P) (T : E →L[ℝ] E) (v : P.ker) :
    (blockD P hP T v : E) = T v - P (T v) := rfl

/-- Explicit block-norm dominance conditions imply strict cone positivity (and cone invariance)
of `T` with respect to `standardCone P α`. -/
theorem isStrictlyConePositive_of_block_bounds {P T : E →L[ℝ] E} (hP : IsIdempotentElem P)
    (eA : P.range ≃L[ℝ] P.range) (hA : eA.toContinuousLinearMap = blockA P T)
    {α : ℝ} (hα : 0 < α)
    (hCD : ‖eA.symm.toContinuousLinearMap‖ * (‖blockC P hP T‖ + ‖blockD P hP T‖ * α) <
      α * (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α)) :
    IsStrictlyConePositive T (standardCone P α) ∧ IsConeInvariant T (standardCone P α) := by
  have hPP : ∀ z : E, P (P z) = P z := fun z => by
    simpa [mul_apply_eq_comp] using congrArg (fun f => f z) hP.eq
  have hopen : IsOpen { z : E | ‖z - P z‖ < α * ‖P z‖ } :=
    isOpen_lt (continuous_id.sub P.continuous).norm (continuous_const.mul P.continuous.norm)
  have hsub : { z : E | ‖z - P z‖ < α * ‖P z‖ } ⊆ standardCone P α :=
    fun z hz => show ‖z - P z‖ ≤ α * ‖P z‖ from le_of_lt hz
  have hstrict : IsStrictlyConePositive T (standardCone P α) := by
    intro x hx hx0
    set w : P.range := ⟨P x, ⟨x, rfl⟩⟩
    set v : P.ker := ⟨x - P x, by change P (x - P x) = 0; rw [map_sub, hPP, sub_self]⟩
    have hv_le : ‖v‖ ≤ α * ‖w‖ := hx
    have hw_pos : 0 < ‖w‖ := by
      by_contra h
      push Not at h
      have hw0 : ‖w‖ = 0 := le_antisymm h (norm_nonneg w)
      have hv0 : ‖v‖ = 0 :=
        le_antisymm (by rw [hw0, mul_zero] at hv_le; exact hv_le) (norm_nonneg v)
      have hPx : P x = 0 := norm_eq_zero.mp hw0
      have hxPx : x - P x = 0 := norm_eq_zero.mp hv0
      exact hx0 (by rw [← sub_add_cancel x (P x), hxPx, hPx, zero_add])
    set w' : P.range := ⟨P (T x), ⟨T x, rfl⟩⟩
    have hx_eq : x = (w : E) + (v : E) := by change x = P x + (x - P x); abel
    have hw'_eq : w' = eA w + blockB P T v := by
      apply Subtype.ext
      have hAw : (eA w : E) = P (T (w : E)) := by
        have h1 : eA w = blockA P T w := congrArg (fun f => f w) hA
        rw [h1]; rfl
      change P (T x) = (eA w : E) + P (T (v : E))
      rw [hAw, ← map_add, ← map_add, ← hx_eq]
    have hker_eq : T x - P (T x) = (blockC P hP T w : E) + (blockD P hP T v : E) := by
      change T x - P (T x) = (T (w : E) - P (T (w : E))) + (T (v : E) - P (T (v : E)))
      conv_lhs => rw [hx_eq]
      rw [map_add, map_add]
      abel
    set M := ‖eA.symm.toContinuousLinearMap‖
    have hM_nonneg : 0 ≤ M := norm_nonneg _
    have h_eAw : eA w = w' - blockB P T v := eq_sub_of_add_eq hw'_eq.symm
    have hw_bound : ‖w‖ ≤ M * (‖w'‖ + ‖blockB P T‖ * (α * ‖w‖)) := by
      have h1 : ‖w‖ ≤ M * ‖eA w‖ := by
        simpa [M] using eA.symm.toContinuousLinearMap.le_opNorm (eA w)
      have h2 : ‖eA w‖ ≤ ‖w'‖ + ‖blockB P T v‖ := by rw [h_eAw]; exact norm_sub_le w' (blockB P T v)
      have h3 : ‖blockB P T v‖ ≤ ‖blockB P T‖ * (α * ‖w‖) :=
        (blockB P T).le_opNorm v |>.trans (mul_le_mul_of_nonneg_left hv_le (norm_nonneg _))
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (add_le_add le_rfl h3)) hM_nonneg)
    have h_lower : (1 - M * ‖blockB P T‖ * α) * ‖w‖ ≤ M * ‖w'‖ := by linarith
    have hM_pos : 0 < M := by
      by_contra hM0
      push Not at hM0
      have hMeq : M = 0 := le_antisymm hM0 hM_nonneg
      rw [hMeq] at h_lower
      nlinarith
    have h_upper : ‖T x - P (T x)‖ ≤ (‖blockC P hP T‖ + ‖blockD P hP T‖ * α) * ‖w‖ := by
      rw [hker_eq]
      have h1 : ‖(blockC P hP T w : E) + (blockD P hP T v : E)‖ ≤
          ‖blockC P hP T w‖ + ‖blockD P hP T v‖ := norm_add_le _ _
      have h2 : ‖blockC P hP T w‖ ≤ ‖blockC P hP T‖ * ‖w‖ := (blockC P hP T).le_opNorm w
      have h3 : ‖blockD P hP T v‖ ≤ ‖blockD P hP T‖ * (α * ‖w‖) :=
        (blockD P hP T).le_opNorm v |>.trans (mul_le_mul_of_nonneg_left hv_le (norm_nonneg _))
      linarith
    have h_strict_ineq : ‖T x - P (T x)‖ < α * ‖P (T x)‖ := by
      have h1 : M * ‖T x - P (T x)‖ ≤ M * ((‖blockC P hP T‖ + ‖blockD P hP T‖ * α) * ‖w‖) :=
        mul_le_mul_of_nonneg_left h_upper hM_nonneg
      have h2 : M * (‖blockC P hP T‖ + ‖blockD P hP T‖ * α) * ‖w‖ <
          α * (1 - M * ‖blockB P T‖ * α) * ‖w‖ :=
        mul_lt_mul_of_pos_right hCD hw_pos
      have h3 : α * ((1 - M * ‖blockB P T‖ * α) * ‖w‖) ≤ α * (M * ‖w'‖) :=
        mul_le_mul_of_nonneg_left h_lower (le_of_lt hα)
      have hM_lt : M * ‖T x - P (T x)‖ < M * (α * ‖P (T x)‖) := by
        change M * ‖T x - P (T x)‖ < M * (α * ‖w'‖)
        linarith
      exact lt_of_mul_lt_mul_left hM_lt hM_nonneg
    refine ⟨interior_maximal hsub hopen h_strict_ineq, ?_⟩
    intro hTx0
    rw [hTx0, map_zero, sub_zero, norm_zero, mul_zero] at h_strict_ineq
    exact lt_irrefl 0 h_strict_ineq
  refine ⟨hstrict, ?_⟩
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0; simp
  · exact interior_subset (hstrict x hx hx0).1

/-- Every dominant spectral scaling `μ • P + λ • (id - P)` with `0 ≤ λ < μ` is strictly positive
on `standardCone P α` for any `α > 0`. -/
theorem isStrictlyConePositive_scaling_proj (P : E →L[ℝ] E) (hP : IsIdempotentElem P)
    (μ lam α : ℝ) (hlam : 0 ≤ lam) (hgap : lam < μ) (hα : 0 < α) :
    IsStrictlyConePositive (μ • P + lam • (ContinuousLinearMap.id ℝ E - P))
      (standardCone P α) := by
  intro x hx hx0
  have hPP : ∀ y : E, P (P y) = P y := fun y => by
    simpa [mul_apply_eq_comp] using congrArg (fun f => f y) hP.eq
  have hPx0 : P x ≠ 0 := by
    intro hPx
    have hnorm : ‖x‖ ≤ 0 := by
      have hx' : ‖x - P x‖ ≤ α * ‖P x‖ := hx
      simpa [hPx] using hx'
    exact hx0 (norm_le_zero_iff.mp hnorm)
  have hPx_pos : 0 < ‖P x‖ := norm_pos_iff.mpr hPx0
  have hμ_pos : 0 < μ := lt_of_le_of_lt hlam hgap
  set T : E →L[ℝ] E := μ • P + lam • (ContinuousLinearMap.id ℝ E - P)
  have hTx : T x = μ • P x + lam • (x - P x) := by simp [T]
  have hPTx : P (T x) = μ • P x := by
    rw [hTx, map_add, map_smul, map_smul, map_sub, hPP x, sub_self, smul_zero, add_zero]
  have hsubTx : T x - P (T x) = lam • (x - P x) := by rw [hPTx, hTx, add_sub_cancel_left]
  refine ⟨?_, ?_⟩
  · refine mem_interior.mpr ⟨{ y : E | ‖y - P y‖ < α * ‖P y‖ },
      fun y (hy : ‖y - P y‖ < α * ‖P y‖) => show ‖y - P y‖ ≤ α * ‖P y‖ from le_of_lt hy, ?_, ?_⟩
    · exact isOpen_lt (continuous_id.sub P.continuous).norm (continuous_const.mul P.continuous.norm)
    · change ‖T x - P (T x)‖ < α * ‖P (T x)‖
      rw [hsubTx, hPTx, norm_smul, norm_smul, Real.norm_of_nonneg hlam,
        Real.norm_of_nonneg hμ_pos.le]
      have h1 : lam * ‖x - P x‖ ≤ lam * (α * ‖P x‖) := mul_le_mul_of_nonneg_left hx hlam
      have h2 : lam * (α * ‖P x‖) < μ * (α * ‖P x‖) :=
        mul_lt_mul_of_pos_right hgap (mul_pos hα hPx_pos)
      linarith
  · intro hTx0
    have h0 : μ • P x = 0 := by rw [← hPTx, hTx0, map_zero]
    exact hPx0 ((smul_eq_zero.mp h0).resolve_left hμ_pos.ne')

/-! ### Section 4: Graph Transform, Projective Contraction, and Invariant Splitting -/

/-- The projective graph transform `L ↦ (C + D ∘ L) ∘ (A + B ∘ L)⁻¹` on continuous linear maps
`P.range →L[ℝ] P.ker`, defaulting to `0` when `A + B ∘ L` is not bijective. -/
noncomputable def graphTransform (P : E →L[ℝ] E) (hP : IsIdempotentElem P)
    [Module.Finite ℝ P.range] (T : E →L[ℝ] E) (L : P.range →L[ℝ] P.ker) :
    P.range →L[ℝ] P.ker := by
  classical
  exact if h : Function.Bijective (blockA P T + (blockB P T).comp L) then
    (blockC P hP T + (blockD P hP T).comp L).comp
      (LinearMap.toContinuousLinearMap
        (LinearEquiv.ofBijective (blockA P T + (blockB P T).comp L).toLinearMap h).symm.toLinearMap)
  else 0

/-- Formula for `graphTransform` given an explicit two-sided inverse `R` of `A + B ∘ L`. -/
lemma graphTransform_eq_comp_of_inverse {P : E →L[ℝ] E} (hP : IsIdempotentElem P)
    [Module.Finite ℝ P.range] {T : E →L[ℝ] E} {L : P.range →L[ℝ] P.ker}
    {R : P.range →L[ℝ] P.range}
    (hMR : (blockA P T + (blockB P T).comp L) * R = 1)
    (hRM : R * (blockA P T + (blockB P T).comp L) = 1) :
    graphTransform P hP T L = (blockC P hP T + (blockD P hP T).comp L).comp R := by
  classical
  have hbij : Function.Bijective (blockA P T + (blockB P T).comp L) :=
    Function.bijective_iff_has_inverse.mpr ⟨R,
      fun v => by simpa using DFunLike.congr_fun hRM v,
      fun v => by simpa using DFunLike.congr_fun hMR v⟩
  dsimp only [graphTransform]
  rw [dite_eq_left hbij]
  congr 1
  ext v
  set M := blockA P T + (blockB P T).comp L
  have happly : M ((LinearEquiv.ofBijective M.toLinearMap hbij).symm v) = v :=
    (LinearEquiv.ofBijective M.toLinearMap hbij).apply_symm_apply v
  have hleft := congrArg R happly
  have hinv : R (M ((LinearEquiv.ofBijective M.toLinearMap hbij).symm v)) =
      (LinearEquiv.ofBijective M.toLinearMap hbij).symm v := by
    simpa using DFunLike.congr_fun hRM
      ((LinearEquiv.ofBijective M.toLinearMap hbij).symm v)
  exact congrArg Subtype.val (hinv.symm.trans hleft)

/-- The complementary graph transform `K ↦ A⁻¹ ∘ (K ∘ (C ∘ K + D) - B)` on continuous linear maps
`P.ker →L[ℝ] P.range`, used to construct the complementary `T`-invariant subspace `V*`. -/
@[expose] def cographTransform (P : E →L[ℝ] E) (hP : IsIdempotentElem P) (T : E →L[ℝ] E)
    (eA : P.range ≃L[ℝ] P.range) (K : P.ker →L[ℝ] P.range) : P.ker →L[ℝ] P.range :=
  eA.symm.toContinuousLinearMap.comp
    (K.comp ((blockC P hP T).comp K + blockD P hP T) - blockB P T)

private lemma bijective_add_comp_and_norm_inv_le {P T : E →L[ℝ] E} [Module.Finite ℝ P.range]
    (eA : P.range ≃L[ℝ] P.range) (hA : eA.toContinuousLinearMap = blockA P T)
    {α : ℝ} (_hα : 0 ≤ α) (hB : ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α < 1)
    {L : P.range →L[ℝ] P.ker} (hL : ‖L‖ ≤ α) :
    ∃ h : Function.Bijective (blockA P T + (blockB P T).comp L),
      ‖LinearMap.toContinuousLinearMap
          (LinearEquiv.ofBijective
            (blockA P T + (blockB P T).comp L).toLinearMap h).symm.toLinearMap‖ ≤
        ‖eA.symm.toContinuousLinearMap‖ /
          (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α) := by
  have hw_le : ∀ w : P.range,
      (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α) * ‖w‖ ≤
        ‖eA.symm.toContinuousLinearMap‖ * ‖(blockA P T + (blockB P T).comp L) w‖ := by
    intro w
    have hAw : eA w = blockA P T w := by
      simpa using congrArg (fun f => f w) hA
    have hw_eq : w = eA.symm.toContinuousLinearMap
        ((blockA P T + (blockB P T).comp L) w - blockB P T (L w)) := by
      have hsub : (blockA P T + (blockB P T).comp L) w - blockB P T (L w) = eA w := by
        simp [hAw]
      rw [hsub]
      exact (eA.symm_apply_apply w).symm
    have h1 : ‖w‖ ≤ ‖eA.symm.toContinuousLinearMap‖ *
        (‖(blockA P T + (blockB P T).comp L) w‖ + ‖blockB P T (L w)‖) := by
      calc ‖w‖
          = ‖eA.symm.toContinuousLinearMap
              ((blockA P T + (blockB P T).comp L) w - blockB P T (L w))‖ := by rw [← hw_eq]
        _ ≤ ‖eA.symm.toContinuousLinearMap‖ *
              ‖(blockA P T + (blockB P T).comp L) w - blockB P T (L w)‖ :=
            eA.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖eA.symm.toContinuousLinearMap‖ *
              (‖(blockA P T + (blockB P T).comp L) w‖ + ‖blockB P T (L w)‖) := by
            gcongr
            exact norm_sub_le _ _
    have hBL : ‖blockB P T (L w)‖ ≤ ‖blockB P T‖ * α * ‖w‖ := by
      calc ‖blockB P T (L w)‖
          ≤ ‖blockB P T‖ * ‖L w‖ := (blockB P T).le_opNorm (L w)
        _ ≤ ‖blockB P T‖ * (‖L‖ * ‖w‖) := by gcongr; exact L.le_opNorm w
        _ ≤ ‖blockB P T‖ * (α * ‖w‖) := by gcongr
        _ = ‖blockB P T‖ * α * ‖w‖ := by ring
    have h2 : ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T (L w)‖ ≤
        ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α * ‖w‖ := by
      calc ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T (L w)‖
          ≤ ‖eA.symm.toContinuousLinearMap‖ * (‖blockB P T‖ * α * ‖w‖) := by gcongr
        _ = ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α * ‖w‖ := by ring
    rw [mul_add] at h1
    linarith
  have hc : 0 < 1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α := sub_pos.mpr hB
  have hinj : Function.Injective (blockA P T + (blockB P T).comp L).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h0 := hw_le w
    have hMw : (blockA P T + (blockB P T).comp L) w = 0 := hw
    rw [hMw, norm_zero, mul_zero] at h0
    have hnw : ‖w‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right h0 hc) (norm_nonneg w)
    exact norm_eq_zero.mp hnw
  have hbij : Function.Bijective (blockA P T + (blockB P T).comp L) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  refine ⟨hbij,
      ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg _) hc.le) fun y => ?_⟩
  set w := (LinearEquiv.ofBijective (blockA P T + (blockB P T).comp L).toLinearMap hbij).symm y
  have hMw : (blockA P T + (blockB P T).comp L) w = y :=
    (LinearEquiv.ofBijective (blockA P T + (blockB P T).comp L).toLinearMap hbij).apply_symm_apply y
  have h0 := hw_le w
  rw [hMw] at h0
  change ‖w‖ ≤ ‖eA.symm.toContinuousLinearMap‖ /
      (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α) * ‖y‖
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

/-- When `A + B ∘ L` is bijective, `T` maps `graphSubmodule P L` onto
`graphSubmodule P (graphTransform P hP T L)`. -/
lemma map_graphSubmodule_eq_graphTransform {P T : E →L[ℝ] E} (hP : IsIdempotentElem P)
    [Module.Finite ℝ P.range] (L : P.range →L[ℝ] P.ker)
    (hbij : Function.Bijective (blockA P T + (blockB P T).comp L)) :
    Submodule.map T.toLinearMap (graphSubmodule P L) =
      graphSubmodule P (graphTransform P hP T L) := by
  let f := blockA P T + (blockB P T).comp L
  let e := LinearEquiv.ofBijective f.toLinearMap hbij
  have hdecomp : ∀ w : P.range,
      T ((w : E) + (L w : E)) =
        ((f w : P.range) : E) +
        (((blockC P hP T + (blockD P hP T).comp L) w : P.ker) : E) := by
    intro w
    change T ((w : E) + (L w : E)) =
      (P (T w) + P (T (L w))) + ((T w - P (T w)) + (T (L w) - P (T (L w))))
    rw [map_add]
    abel
  have hgt : ∀ u : P.range,
      graphTransform P hP T L u =
        (blockC P hP T + (blockD P hP T).comp L) (e.symm u) := by
    intro u
    simp only [graphTransform, dite_eq_left hbij]
    rfl
  ext x
  constructor
  · rintro ⟨y, ⟨w, rfl⟩, rfl⟩
    refine ⟨f w, ?_⟩
    change ((f w : P.range) : E) + ((graphTransform P hP T L (f w) : P.ker) : E) =
      T ((w : E) + (L w : E))
    rw [hgt, hdecomp w]
    have hsymm : e.symm (f w) = w := e.symm_apply_apply w
    rw [hsymm]
  · rintro ⟨u, rfl⟩
    refine ⟨((e.symm u : P.range) : E) + ((L (e.symm u) : P.ker) : E), ⟨e.symm u, rfl⟩, ?_⟩
    change T (((e.symm u : P.range) : E) + ((L (e.symm u) : P.ker) : E)) =
      (u : E) + ((graphTransform P hP T L u : P.ker) : E)
    rw [hdecomp, hgt]
    have happly : f (e.symm u) = u := e.apply_symm_apply u
    rw [happly]

/-- Under the cone-invariance block inequality, `graphTransform` maps the closed ball
`{L | ‖L‖ ≤ α}` into itself. -/
lemma norm_graphTransform_le {P T : E →L[ℝ] E} (hP : IsIdempotentElem P)
    [Module.Finite ℝ P.range]
    (eA : P.range ≃L[ℝ] P.range) (hA : eA.toContinuousLinearMap = blockA P T)
    {α : ℝ} (hα : 0 ≤ α) (hB : ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α < 1)
    (hCD : ‖eA.symm.toContinuousLinearMap‖ * (‖blockC P hP T‖ + ‖blockD P hP T‖ * α) ≤
      α * (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α))
    {L : P.range →L[ℝ] P.ker} (hL : ‖L‖ ≤ α) :
    ‖graphTransform P hP T L‖ ≤ α := by
  obtain ⟨hbij, hinv⟩ := bijective_add_comp_and_norm_inv_le eA hA hα hB hL
  rw [graphTransform, dite_eq_left hbij]
  have hnum : ‖blockC P hP T + (blockD P hP T).comp L‖ ≤
      ‖blockC P hP T‖ + ‖blockD P hP T‖ * α := by
    calc ‖blockC P hP T + (blockD P hP T).comp L‖
        ≤ ‖blockC P hP T‖ + ‖(blockD P hP T).comp L‖ := norm_add_le _ _
      _ ≤ ‖blockC P hP T‖ + ‖blockD P hP T‖ * ‖L‖ := by
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖blockC P hP T‖ + ‖blockD P hP T‖ * α := by gcongr
  have hpos : 0 < 1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α := sub_pos.mpr hB
  calc ‖(blockC P hP T + (blockD P hP T).comp L).comp
        (LinearMap.toContinuousLinearMap
          (LinearEquiv.ofBijective
            (blockA P T + (blockB P T).comp L).toLinearMap hbij).symm.toLinearMap)‖
      ≤ ‖blockC P hP T + (blockD P hP T).comp L‖ *
        ‖LinearMap.toContinuousLinearMap
          (LinearEquiv.ofBijective
            (blockA P T + (blockB P T).comp L).toLinearMap hbij).symm.toLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖blockC P hP T‖ + ‖blockD P hP T‖ * α) *
        (‖eA.symm.toContinuousLinearMap‖ /
          (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α)) := by
        gcongr
    _ = (‖eA.symm.toContinuousLinearMap‖ * (‖blockC P hP T‖ + ‖blockD P hP T‖ * α)) /
        (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α) := by
        ring
    _ ≤ α := by
        rw [div_le_iff₀ hpos]
        exact hCD

/-- Projective Lipschitz bound for `graphTransform` on the closed ball `{L | ‖L‖ ≤ α}`. -/
lemma norm_graphTransform_sub_le {P T : E →L[ℝ] E} (hP : IsIdempotentElem P)
    [Module.Finite ℝ P.range]
    (eA : P.range ≃L[ℝ] P.range) (hA : eA.toContinuousLinearMap = blockA P T)
    {α : ℝ} (hα : 0 ≤ α) (hB : ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α < 1)
    (hCD : ‖eA.symm.toContinuousLinearMap‖ * (‖blockC P hP T‖ + ‖blockD P hP T‖ * α) ≤
      α * (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α))
    {L₁ L₂ : P.range →L[ℝ] P.ker} (hL₁ : ‖L₁‖ ≤ α) (hL₂ : ‖L₂‖ ≤ α) :
    ‖graphTransform P hP T L₁ - graphTransform P hP T L₂‖ ≤
      (‖eA.symm.toContinuousLinearMap‖ * (‖blockD P hP T‖ + α * ‖blockB P T‖) /
        (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α)) * ‖L₁ - L₂‖ := by
  obtain ⟨hbij₁, _⟩ := bijective_add_comp_and_norm_inv_le eA hA hα hB hL₁
  obtain ⟨hbij₂, hinv₂⟩ := bijective_add_comp_and_norm_inv_le eA hA hα hB hL₂
  set inv₁ : P.range →L[ℝ] P.range :=
    LinearMap.toContinuousLinearMap
      (LinearEquiv.ofBijective
        (blockA P T + (blockB P T).comp L₁).toLinearMap hbij₁).symm.toLinearMap
  set inv₂ : P.range →L[ℝ] P.range :=
    LinearMap.toContinuousLinearMap
      (LinearEquiv.ofBijective
        (blockA P T + (blockB P T).comp L₂).toLinearMap hbij₂).symm.toLinearMap
  have hΓ₁ : graphTransform P hP T L₁ =
      (blockC P hP T + (blockD P hP T).comp L₁).comp inv₁ := by
    unfold graphTransform
    rw [dite_eq_left hbij₁]
  have hΓ₂ : graphTransform P hP T L₂ =
      (blockC P hP T + (blockD P hP T).comp L₂).comp inv₂ := by
    unfold graphTransform
    rw [dite_eq_left hbij₂]
  have hdiff : graphTransform P hP T L₁ - graphTransform P hP T L₂ =
      (blockD P hP T - (graphTransform P hP T L₁).comp (blockB P T)).comp
        ((L₁ - L₂).comp inv₂) := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [sub_apply, ContinuousLinearMap.comp_apply]
    set u := inv₂ w
    have hu₂ : (blockA P T + (blockB P T).comp L₂) u = w :=
      (LinearEquiv.ofBijective
        (blockA P T + (blockB P T).comp L₂).toLinearMap hbij₂).apply_symm_apply w
    have hu₁ : inv₁ ((blockA P T + (blockB P T).comp L₁) u) = u :=
      (LinearEquiv.ofBijective
        (blockA P T + (blockB P T).comp L₁).toLinearMap hbij₁).symm_apply_apply u
    have h1 : graphTransform P hP T L₁ ((blockA P T + (blockB P T).comp L₁) u) =
        (blockC P hP T + (blockD P hP T).comp L₁) u := by
      rw [hΓ₁, ContinuousLinearMap.comp_apply, hu₁]
    have h2 : graphTransform P hP T L₂ w = (blockC P hP T + (blockD P hP T).comp L₂) u := by
      rw [hΓ₂, ContinuousLinearMap.comp_apply]
    have hsplit : w = (blockA P T + (blockB P T).comp L₁) u - blockB P T ((L₁ - L₂) u) := by
      rw [← hu₂]
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        sub_apply, map_sub]
      abel
    rw [h2, hsplit, map_sub, h1]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      sub_apply, map_sub]
    abel
  have hnorm₁ : ‖graphTransform P hP T L₁‖ ≤ α :=
    norm_graphTransform_le hP eA hA hα hB hCD hL₁
  have hD : ‖blockD P hP T - (graphTransform P hP T L₁).comp (blockB P T)‖ ≤
      ‖blockD P hP T‖ + α * ‖blockB P T‖ := by
    calc ‖blockD P hP T - (graphTransform P hP T L₁).comp (blockB P T)‖
        ≤ ‖blockD P hP T‖ + ‖(graphTransform P hP T L₁).comp (blockB P T)‖ := norm_sub_le _ _
      _ ≤ ‖blockD P hP T‖ + ‖graphTransform P hP T L₁‖ * ‖blockB P T‖ := by
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖blockD P hP T‖ + α * ‖blockB P T‖ := by gcongr
  calc ‖graphTransform P hP T L₁ - graphTransform P hP T L₂‖
      = ‖(blockD P hP T - (graphTransform P hP T L₁).comp (blockB P T)).comp
          ((L₁ - L₂).comp inv₂)‖ := by rw [hdiff]
    _ ≤ ‖blockD P hP T - (graphTransform P hP T L₁).comp (blockB P T)‖ *
          ‖(L₁ - L₂).comp inv₂‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖blockD P hP T - (graphTransform P hP T L₁).comp (blockB P T)‖ *
          (‖L₁ - L₂‖ * ‖inv₂‖) := by
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖blockD P hP T‖ + α * ‖blockB P T‖) *
          (‖L₁ - L₂‖ * (‖eA.symm.toContinuousLinearMap‖ /
            (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α))) := by
        gcongr
    _ = (‖eA.symm.toContinuousLinearMap‖ * (‖blockD P hP T‖ + α * ‖blockB P T‖) /
          (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α)) * ‖L₁ - L₂‖ := by
        ring

/-- **Invariant `k`-Dimensional Subspace and Projective Attraction Theorem.**
In a Banach space `E`, if the block dominance conditions yield a strict projective contraction on
`{L : P.range →L[ℝ] P.ker | ‖L‖ ≤ α}`, then there exists a unique `T`-invariant `k`-dimensional
subspace `W* ⊆ standardCone P α` (namely `graphSubmodule P L*`), and for every `L₀` with
`‖L₀‖ ≤ α`, the iterates `(graphTransform P hP T)^[n] L₀` converge to `L*`. -/
theorem existsUnique_invariant_rankK_subspace [CompleteSpace E] {k : ℕ} {P T : E →L[ℝ] E}
    (hP : IsIdempotentElem P) [Module.Finite ℝ P.range] (hdim : Module.finrank ℝ P.range = k)
    (eA : P.range ≃L[ℝ] P.range) (hA : eA.toContinuousLinearMap = blockA P T)
    {α : ℝ} (hα : 0 ≤ α)
    (hCD : ‖eA.symm.toContinuousLinearMap‖ * (‖blockC P hP T‖ + ‖blockD P hP T‖ * α) ≤
      α * (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α))
    (hLip : ‖eA.symm.toContinuousLinearMap‖ * (‖blockD P hP T‖ + 2 * α * ‖blockB P T‖) < 1) :
    ∃ Lstar : P.range →L[ℝ] P.ker,
      ‖Lstar‖ ≤ α ∧
      (∀ L₀ : P.range →L[ℝ] P.ker, ‖L₀‖ ≤ α →
        Tendsto (fun n => (graphTransform P hP T)^[n] L₀) atTop (𝓝 Lstar)) ∧
      (∃! W : Submodule ℝ E,
        Module.Finite ℝ W ∧ Module.finrank ℝ W = k ∧
        (W : Set E) ⊆ standardCone P α ∧
        Submodule.map T.toLinearMap W = W) ∧
      Submodule.map T.toLinearMap (graphSubmodule P Lstar) = graphSubmodule P Lstar := by
  have : CompleteSpace P.ker :=
    (isClosed_singleton.preimage P.continuous).completeSpace_coe
  have eq_of_norm_sub_eq_zero :
      ∀ {L₁ L₂ : P.range →L[ℝ] P.ker}, ‖L₁ - L₂‖ = 0 → L₁ = L₂ := by
    intro L₁ L₂ h
    apply ContinuousLinearMap.ext
    intro x
    have hx : ‖(L₁ - L₂) x‖ ≤ 0 := by
      calc ‖(L₁ - L₂) x‖ ≤ ‖L₁ - L₂‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
        _ = 0 := by rw [h, zero_mul]
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hx (norm_nonneg _)))
  have hB : ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α < 1 := by
    nlinarith [norm_nonneg eA.symm.toContinuousLinearMap,
      norm_nonneg (blockB P T), norm_nonneg (blockD P hP T)]
  have hdenom : 0 < 1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α := by
    linarith
  set q : ℝ :=
    ‖eA.symm.toContinuousLinearMap‖ * (‖blockD P hP T‖ + α * ‖blockB P T‖) /
      (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α)
  have hq_nonneg : 0 ≤ q := by
    positivity
  have hq_lt : q < 1 := by
    rw [div_lt_one hdenom]
    linarith
  let u : ℕ → (P.range →L[ℝ] P.ker) := fun n => (graphTransform P hP T)^[n] 0
  have hu_norm : ∀ n : ℕ, ‖u n‖ ≤ α := by
    intro n
    induction n with
    | zero => simpa [u] using hα
    | succ n ih =>
      simpa [u, Function.iterate_succ_apply'] using
        norm_graphTransform_le hP eA hA hα hB hCD ih
  have hu_step : ∀ n : ℕ, dist (u n) (u (n + 1)) ≤ ‖u 1‖ * q ^ n := by
    intro n
    induction n with
    | zero =>
      simp [u, dist_eq_norm]
    | succ n ih =>
      rw [dist_eq_norm] at ih ⊢
      calc ‖u (n + 1) - u (n + 2)‖
          = ‖graphTransform P hP T (u n) - graphTransform P hP T (u (n + 1))‖ := by
            simp only [u, Function.iterate_succ_apply']
        _ ≤ q * ‖u n - u (n + 1)‖ :=
            norm_graphTransform_sub_le hP eA hA hα hB hCD (hu_norm n) (hu_norm (n + 1))
        _ ≤ q * (‖u 1‖ * q ^ n) := mul_le_mul_of_nonneg_left ih hq_nonneg
        _ = ‖u 1‖ * q ^ (n + 1) := by rw [pow_succ]; ring
  have hu_cauchy : CauchySeq u := cauchySeq_of_le_geometric q ‖u 1‖ hq_lt hu_step
  obtain ⟨Lstar, hLstar_tendsto⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hLstar_norm : ‖Lstar‖ ≤ α := by
    have hmem : Lstar ∈ closedBall (0 : P.range →L[ℝ] P.ker) α :=
      isClosed_closedBall.mem_of_tendsto hLstar_tendsto
        (Eventually.of_forall fun n => mem_closedBall_zero_iff.mpr (hu_norm n))
    exact mem_closedBall_zero_iff.mp hmem
  have hLstar_fix : graphTransform P hP T Lstar = Lstar := by
    apply eq_of_norm_sub_eq_zero
    apply le_antisymm _ (norm_nonneg _)
    have ht1 : Tendsto (fun n => ‖u n - Lstar‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hLstar_tendsto
    have ht2 : Tendsto (fun n => ‖u (n + 1) - Lstar‖) atTop (𝓝 0) :=
      ht1.comp (tendsto_add_atTop_nat 1)
    have htrhs : Tendsto (fun n => q * ‖u n - Lstar‖ + ‖u (n + 1) - Lstar‖) atTop (𝓝 0) := by
      simpa using (ht1.const_mul q).add ht2
    refine ge_of_tendsto htrhs (Eventually.of_forall fun n => ?_)
    have htri : ‖graphTransform P hP T Lstar - Lstar‖ ≤
        ‖graphTransform P hP T Lstar - u (n + 1)‖ + ‖u (n + 1) - Lstar‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (graphTransform P hP T Lstar - u (n + 1)) (u (n + 1) - Lstar)
    have hstep : ‖graphTransform P hP T Lstar - u (n + 1)‖ ≤ q * ‖u n - Lstar‖ := by
      calc ‖graphTransform P hP T Lstar - u (n + 1)‖
          = ‖graphTransform P hP T Lstar - graphTransform P hP T (u n)‖ := by
            simp only [u, Function.iterate_succ_apply']
        _ ≤ q * ‖Lstar - u n‖ :=
            norm_graphTransform_sub_le hP eA hA hα hB hCD hLstar_norm (hu_norm n)
        _ = q * ‖u n - Lstar‖ := by rw [norm_sub_rev]
    linarith
  have hiter : ∀ L₀ : P.range →L[ℝ] P.ker, ‖L₀‖ ≤ α →
      Tendsto (fun n => (graphTransform P hP T)^[n] L₀) atTop (𝓝 Lstar) := by
    intro L₀ hL₀
    have hbound : ∀ n : ℕ,
        ‖(graphTransform P hP T)^[n] L₀‖ ≤ α ∧
        ‖(graphTransform P hP T)^[n] L₀ - Lstar‖ ≤ q ^ n * ‖L₀ - Lstar‖ := by
      intro n
      induction n with
      | zero => exact ⟨hL₀, by simp⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨norm_graphTransform_le hP eA hA hα hB hCD ih.1, ?_⟩
        calc ‖graphTransform P hP T ((graphTransform P hP T)^[n] L₀) - Lstar‖
            = ‖graphTransform P hP T ((graphTransform P hP T)^[n] L₀) -
                graphTransform P hP T Lstar‖ := by rw [hLstar_fix]
          _ ≤ q * ‖(graphTransform P hP T)^[n] L₀ - Lstar‖ :=
              norm_graphTransform_sub_le hP eA hA hα hB hCD ih.1 hLstar_norm
          _ ≤ q * (q ^ n * ‖L₀ - Lstar‖) :=
              mul_le_mul_of_nonneg_left ih.2 hq_nonneg
          _ = q ^ (n + 1) * ‖L₀ - Lstar‖ := by rw [pow_succ']; ring
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => (hbound n).2) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt).mul_const ‖L₀ - Lstar‖
  have hinv : Submodule.map T.toLinearMap (graphSubmodule P Lstar) = graphSubmodule P Lstar := by
    obtain ⟨hbij, -⟩ := bijective_add_comp_and_norm_inv_le eA hA hα hB hLstar_norm
    rw [map_graphSubmodule_eq_graphTransform hP Lstar hbij, hLstar_fix]
  refine ⟨Lstar, hLstar_norm, hiter, ?_, hinv⟩
  have ⟨hfinStar, hdimStar⟩ := graphSubmodule_finrank hP Lstar
  refine ⟨graphSubmodule P Lstar,
    ⟨hfinStar, hdimStar.trans hdim,
      (graphSubmodule_subset_standardCone_iff hP hα Lstar).mpr hLstar_norm, hinv⟩, ?_⟩
  rintro W ⟨hWfin, hWdim, hWsub, hWinv⟩
  have := hWfin
  obtain ⟨L, ⟨hLnorm, rfl⟩, hLuniq⟩ :=
    existsUnique_graph_of_subset_standardCone hP hdim hα hWdim hWsub
  obtain ⟨hbijL, -⟩ := bijective_add_comp_and_norm_inv_le eA hA hα hB hLnorm
  have hgraph_eq : graphSubmodule P L = graphSubmodule P (graphTransform P hP T L) := by
    rw [← map_graphSubmodule_eq_graphTransform hP L hbijL, hWinv]
  have hLfix : graphTransform P hP T L = L :=
    hLuniq (graphTransform P hP T L)
      ⟨norm_graphTransform_le hP eA hA hα hB hCD hLnorm, hgraph_eq⟩
  have hle : ‖L - Lstar‖ ≤ q * ‖L - Lstar‖ := by
    calc ‖L - Lstar‖
        = ‖graphTransform P hP T L - graphTransform P hP T Lstar‖ := by
          rw [hLfix, hLstar_fix]
      _ ≤ q * ‖L - Lstar‖ :=
          norm_graphTransform_sub_le hP eA hA hα hB hCD hLnorm hLstar_norm
  have hzero : ‖L - Lstar‖ = 0 := by
    nlinarith [norm_nonneg (L - Lstar)]
  have hLLstar : L = Lstar := eq_of_norm_sub_eq_zero hzero
  rw [hLLstar]

/-- Self-mapping and Lipschitz contraction bounds for `cographTransform` on `{K | ‖K‖ ≤ β}`. -/
lemma cographTransform_mapsTo_and_lipschitz {P T : E →L[ℝ] E} (hP : IsIdempotentElem P)
    (eA : P.range ≃L[ℝ] P.range)
    {β : ℝ} (hβ : 0 ≤ β)
    (hself : ‖eA.symm.toContinuousLinearMap‖ *
      (‖blockC P hP T‖ * β ^ 2 + ‖blockD P hP T‖ * β + ‖blockB P T‖) ≤ β) :
    (∀ K : P.ker →L[ℝ] P.range, ‖K‖ ≤ β → ‖cographTransform P hP T eA K‖ ≤ β) ∧
    (∀ K₁ K₂ : P.ker →L[ℝ] P.range, ‖K₁‖ ≤ β → ‖K₂‖ ≤ β →
      ‖cographTransform P hP T eA K₁ - cographTransform P hP T eA K₂‖ ≤
        (‖eA.symm.toContinuousLinearMap‖ * (‖blockD P hP T‖ + 2 * β * ‖blockC P hP T‖)) *
          ‖K₁ - K₂‖) := by
  refine ⟨?_, ?_⟩
  · intro K hK
    have h1 : ‖K.comp ((blockC P hP T).comp K + blockD P hP T) - blockB P T‖ ≤
        ‖blockC P hP T‖ * β ^ 2 + ‖blockD P hP T‖ * β + ‖blockB P T‖ := by
      calc
        ‖K.comp ((blockC P hP T).comp K + blockD P hP T) - blockB P T‖
            ≤ ‖K.comp ((blockC P hP T).comp K + blockD P hP T)‖ + ‖blockB P T‖ :=
          norm_sub_le _ _
        _ ≤ ‖K‖ * ‖(blockC P hP T).comp K + blockD P hP T‖ + ‖blockB P T‖ := by
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖K‖ * (‖(blockC P hP T).comp K‖ + ‖blockD P hP T‖) + ‖blockB P T‖ := by
          gcongr
          exact norm_add_le _ _
        _ ≤ ‖K‖ * (‖blockC P hP T‖ * ‖K‖ + ‖blockD P hP T‖) + ‖blockB P T‖ := by
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ β * (‖blockC P hP T‖ * β + ‖blockD P hP T‖) + ‖blockB P T‖ := by
          gcongr
        _ = ‖blockC P hP T‖ * β ^ 2 + ‖blockD P hP T‖ * β + ‖blockB P T‖ := by ring
    calc
      ‖cographTransform P hP T eA K‖
          ≤ ‖eA.symm.toContinuousLinearMap‖ *
              ‖K.comp ((blockC P hP T).comp K + blockD P hP T) - blockB P T‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖eA.symm.toContinuousLinearMap‖ *
            (‖blockC P hP T‖ * β ^ 2 + ‖blockD P hP T‖ * β + ‖blockB P T‖) := by
        gcongr
      _ ≤ β := hself
  · intro K₁ K₂ hK₁ hK₂
    have hdiff :
        cographTransform P hP T eA K₁ - cographTransform P hP T eA K₂ =
          eA.symm.toContinuousLinearMap.comp
            ((K₁ - K₂).comp ((blockC P hP T).comp K₁) +
              K₂.comp ((blockC P hP T).comp (K₁ - K₂)) +
              (K₁ - K₂).comp (blockD P hP T)) := by
      ext v
      simp only [cographTransform, sub_apply, add_apply,
        ContinuousLinearMap.comp_apply, map_sub, map_add]
      abel
    rw [hdiff]
    have hinner :
        ‖(K₁ - K₂).comp ((blockC P hP T).comp K₁) +
            K₂.comp ((blockC P hP T).comp (K₁ - K₂)) +
            (K₁ - K₂).comp (blockD P hP T)‖ ≤
          (‖blockD P hP T‖ + 2 * β * ‖blockC P hP T‖) * ‖K₁ - K₂‖ := by
      calc
        ‖(K₁ - K₂).comp ((blockC P hP T).comp K₁) +
            K₂.comp ((blockC P hP T).comp (K₁ - K₂)) +
            (K₁ - K₂).comp (blockD P hP T)‖
            ≤ ‖(K₁ - K₂).comp ((blockC P hP T).comp K₁) +
                K₂.comp ((blockC P hP T).comp (K₁ - K₂))‖ +
              ‖(K₁ - K₂).comp (blockD P hP T)‖ :=
          norm_add_le _ _
        _ ≤ (‖(K₁ - K₂).comp ((blockC P hP T).comp K₁)‖ +
              ‖K₂.comp ((blockC P hP T).comp (K₁ - K₂))‖) +
            ‖(K₁ - K₂).comp (blockD P hP T)‖ := by
          gcongr
          exact norm_add_le _ _
        _ ≤ (‖K₁ - K₂‖ * ‖(blockC P hP T).comp K₁‖ +
              ‖K₂‖ * ‖(blockC P hP T).comp (K₁ - K₂)‖) +
            ‖K₁ - K₂‖ * ‖blockD P hP T‖ := by
          gcongr
          · exact ContinuousLinearMap.opNorm_comp_le _ _
          · exact ContinuousLinearMap.opNorm_comp_le _ _
          · exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖K₁ - K₂‖ * (‖blockC P hP T‖ * ‖K₁‖) +
              ‖K₂‖ * (‖blockC P hP T‖ * ‖K₁ - K₂‖)) +
            ‖K₁ - K₂‖ * ‖blockD P hP T‖ := by
          gcongr
          · exact ContinuousLinearMap.opNorm_comp_le _ _
          · exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖K₁ - K₂‖ * (‖blockC P hP T‖ * β) +
              β * (‖blockC P hP T‖ * ‖K₁ - K₂‖)) +
            ‖K₁ - K₂‖ * ‖blockD P hP T‖ := by
          gcongr
        _ = (‖blockD P hP T‖ + 2 * β * ‖blockC P hP T‖) * ‖K₁ - K₂‖ := by ring
    calc
      ‖eA.symm.toContinuousLinearMap.comp
          ((K₁ - K₂).comp ((blockC P hP T).comp K₁) +
            K₂.comp ((blockC P hP T).comp (K₁ - K₂)) +
            (K₁ - K₂).comp (blockD P hP T))‖
          ≤ ‖eA.symm.toContinuousLinearMap‖ *
              ‖(K₁ - K₂).comp ((blockC P hP T).comp K₁) +
                K₂.comp ((blockC P hP T).comp (K₁ - K₂)) +
                (K₁ - K₂).comp (blockD P hP T)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖eA.symm.toContinuousLinearMap‖ *
            ((‖blockD P hP T‖ + 2 * β * ‖blockC P hP T‖) * ‖K₁ - K₂‖) := by
        gcongr
      _ = ‖eA.symm.toContinuousLinearMap‖ *
            (‖blockD P hP T‖ + 2 * β * ‖blockC P hP T‖) * ‖K₁ - K₂‖ := by ring

/-- When `‖L‖ * ‖K‖ < 1`, the graph of `L` and cograph of `K` form a closed complementary pair
`E = graphSubmodule P L ⊕ cographSubmodule P K`, and if `α * ‖K‖ < 1` then `cographSubmodule P K`
intersects `standardCone P α` only at `0`. -/
lemma isCompl_graph_cograph {P : E →L[ℝ] E} (hP : IsIdempotentElem P)
    [Module.Finite ℝ P.range]
    (L : P.range →L[ℝ] P.ker) (K : P.ker →L[ℝ] P.range)
    (hLK : ‖L‖ * ‖K‖ < 1) :
    IsCompl (graphSubmodule P L) (cographSubmodule P K) ∧
      IsClosed (cographSubmodule P K : Set E) ∧
      ∀ {α : ℝ}, 0 ≤ α → α * ‖K‖ < 1 →
        (cographSubmodule P K : Set E) ∩ standardCone P α ⊆ {0} := by
  have hPP : ∀ x : E, P (P x) = P x := fun x => by
    simpa [mul_apply_eq_comp] using congrArg (fun f => f x) hP.eq
  have hP_range : ∀ w : P.range, P w = w := by
    rintro ⟨_, x, rfl⟩
    exact hPP x
  have hP_ker : ∀ v : P.ker, P v = 0 := fun v => v.2
  have h_fixed : ∀ w : P.range, w = K (L w) → w = 0 := by
    intro w hw
    have h1 : ‖w‖ ≤ ‖L‖ * ‖K‖ * ‖w‖ := by
      calc ‖w‖ = ‖K (L w)‖ := congrArg norm hw
        _ ≤ ‖K‖ * ‖L w‖ := K.le_opNorm (L w)
        _ ≤ ‖K‖ * (‖L‖ * ‖w‖) := mul_le_mul_of_nonneg_left (L.le_opNorm w) (norm_nonneg K)
        _ = ‖L‖ * ‖K‖ * ‖w‖ := by ring
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg w])
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x ⟨w, rfl⟩ ⟨v, hv⟩
    have hPw : (w : E) = (K v : E) := by
      have := congrArg P hv
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        ContinuousLinearMap.coe_coe, map_add, hP_range, hP_ker, add_zero] at this
      exact this.symm
    have hLv : (L w : E) = (v : E) := by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        ContinuousLinearMap.coe_coe] at hv
      rw [← hPw] at hv
      exact add_left_cancel hv.symm
    have hv_eq : v = L w := Subtype.ext hLv.symm
    have hw_eq : w = K (L w) := Subtype.ext (by rw [hPw, hv_eq])
    have hw0 : w = 0 := h_fixed w hw_eq
    simp [hw0]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let M : P.range →ₗ[ℝ] P.range := LinearMap.id - (K.comp L).toLinearMap
    have hM_inj : Function.Injective M := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      exact h_fixed w (sub_eq_zero.mp hw)
    have hM_surj : Function.Surjective M := LinearMap.injective_iff_surjective.mp hM_inj
    let w₀ : P.range := ⟨P x, ⟨x, rfl⟩⟩
    let v₀ : P.ker := ⟨x - P x, by
      change P (x - P x) = 0
      rw [map_sub, hPP, sub_self]⟩
    rcases hM_surj (w₀ - K v₀) with ⟨w, hw⟩
    let v : P.ker := v₀ - L w
    rw [Submodule.mem_sup]
    refine ⟨(w : E) + (L w : E), ⟨w, rfl⟩, (K v : E) + (v : E), ⟨v, rfl⟩, ?_⟩
    have h1 : w + K v = w₀ := by
      have hw' : w - K (L w) = w₀ - K v₀ := hw
      calc w + K v = w + (K v₀ - K (L w)) := by simp [v, map_sub]
        _ = (w - K (L w)) + K v₀ := by abel
        _ = w₀ := by rw [hw', sub_add_cancel]
    have h2 : L w + v = v₀ := add_sub_cancel (L w) v₀
    have h1' : (w : E) + (K v : E) = P x := congrArg Subtype.val h1
    have h2' : (L w : E) + (v : E) = x - P x := congrArg Subtype.val h2
    calc ((w : E) + (L w : E)) + ((K v : E) + (v : E))
        = ((w : E) + (K v : E)) + ((L w : E) + (v : E)) := by abel
      _ = P x + (x - P x) := by rw [h1', h2']
      _ = x := add_sub_cancel (P x) x
  · let Q : E →L[ℝ] P.ker := (ContinuousLinearMap.id ℝ E - P).codRestrict P.ker (fun x => by
      change P (x - P x) = 0
      rw [map_sub, hPP, sub_self])
    let Φ : E →L[ℝ] E := P - P.range.subtypeL.comp (K.comp Q)
    have hset : (cographSubmodule P K : Set E) = Φ ⁻¹' {0} := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨v, rfl⟩
        have hQx : Q ((K v : E) + (v : E)) = v := by
          apply Subtype.ext
          change ((K v : E) + (v : E)) - P ((K v : E) + (v : E)) = (v : E)
          rw [map_add, hP_range, hP_ker, add_zero, add_sub_cancel_left]
        change P ((K v : E) + (v : E)) - (K (Q ((K v : E) + (v : E))) : E) = 0
        rw [map_add, hP_range, hP_ker, add_zero, hQx, sub_self]
      · intro hΦ
        have hPx : P x = (K (Q x) : E) := sub_eq_zero.mp hΦ
        refine ⟨Q x, ?_⟩
        change (K (Q x) : E) + (x - P x) = x
        rw [← hPx, add_sub_cancel]
    rw [hset]
    exact isClosed_singleton.preimage Φ.continuous
  · intro α hα hαK x ⟨⟨v, hv⟩, hxcone⟩
    simp only [Set.mem_singleton_iff]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      ContinuousLinearMap.coe_coe] at hv
    have hPx : P x = (K v : E) := by
      rw [← hv, map_add, hP_range, hP_ker, add_zero]
    have hxPx : x - P x = (v : E) := by
      rw [hPx, ← hv, add_sub_cancel_left]
    have hnorm : ‖v‖ ≤ α * ‖K‖ * ‖v‖ := by
      calc ‖v‖ = ‖x - P x‖ := by rw [hxPx]; rfl
        _ ≤ α * ‖P x‖ := hxcone
        _ = α * ‖K v‖ := by rw [hPx]; rfl
        _ ≤ α * (‖K‖ * ‖v‖) := mul_le_mul_of_nonneg_left (K.le_opNorm v) hα
        _ = α * ‖K‖ * ‖v‖ := by ring
    have hv0 : v = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg v])
    rw [← hv, hv0]
    simp

/-- **Generalized Krein-Rutman / Perron-Frobenius Invariant Splitting and Spectral Domination.**
In a Banach space `E`, under joint cone-contraction and cograph-contraction bounds with
`α * β < 1`, there exists a `T`-invariant topological direct-sum splitting `E = W* ⊕ V*` such that:
1. `W*` is a `k`-dimensional subspace contained in `standardCone P α` with `T(W*) = W*`;
2. `V*` is a closed subspace with `T(V*) ⊆ V*` and `V* ∩ standardCone P α = {0}`;
3. On `W*` and `V*`, iterates of `T` satisfy the exponential spectral separation estimates
   `(1 - a b α)^n ‖P w‖ ≤ a^n ‖P (T^n w)‖` and `‖T^n v - P (T^n v)‖ ≤ (d + c β)^n ‖v - P v‖`. -/
theorem exists_invariant_splitting_and_domination [CompleteSpace E] {k : ℕ} {P T : E →L[ℝ] E}
    (hP : IsIdempotentElem P) [Module.Finite ℝ P.range] (hdim : Module.finrank ℝ P.range = k)
    (eA : P.range ≃L[ℝ] P.range) (hA : eA.toContinuousLinearMap = blockA P T)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α * β < 1)
    (hCD : ‖eA.symm.toContinuousLinearMap‖ * (‖blockC P hP T‖ + ‖blockD P hP T‖ * α) ≤
      α * (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α))
    (hLipL : ‖eA.symm.toContinuousLinearMap‖ * (‖blockD P hP T‖ + 2 * α * ‖blockB P T‖) < 1)
    (hselfK : ‖eA.symm.toContinuousLinearMap‖ *
      (‖blockC P hP T‖ * β ^ 2 + ‖blockD P hP T‖ * β + ‖blockB P T‖) ≤ β)
    (hLipK : ‖eA.symm.toContinuousLinearMap‖ * (‖blockD P hP T‖ + 2 * β * ‖blockC P hP T‖) < 1) :
    ∃ (W V : Submodule ℝ E),
      Module.Finite ℝ W ∧
      Module.finrank ℝ W = k ∧
      IsClosed (V : Set E) ∧
      IsCompl W V ∧
      (W : Set E) ⊆ standardCone P α ∧
      (V : Set E) ∩ standardCone P α ⊆ {0} ∧
      Submodule.map T.toLinearMap W = W ∧
      Submodule.map T.toLinearMap V ≤ V ∧
      (∀ (n : ℕ) (w : E), w ∈ W →
        (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α) ^ n * ‖P w‖ ≤
          ‖eA.symm.toContinuousLinearMap‖ ^ n * ‖P ((T ^ n) w)‖) ∧
      (∀ (n : ℕ) (v : E), v ∈ V →
        ‖(T ^ n) v - P ((T ^ n) v)‖ ≤
          (‖blockD P hP T‖ + ‖blockC P hP T‖ * β) ^ n * ‖v - P v‖) := by
  rcases existsUnique_invariant_rankK_subspace hP hdim eA hA hα hCD hLipL with
    ⟨Lstar, hLstar_norm, _, _, hW_inv⟩
  have hP_range : ∀ x : P.range, P (x : E) = (x : E) := by
    intro x
    rcases x.2 with ⟨y, hy⟩
    rw [← hy]
    simpa [mul_apply_eq_comp] using congrArg (fun f => f y) hP.eq
  have hblockA : ∀ w : P.range, ((blockA P T w : P.range) : E) = P (T w) := fun _ => rfl
  have hblockB : ∀ v : P.ker, ((blockB P T v : P.range) : E) = P (T v) := fun _ => rfl
  have hblockC : ∀ w : P.range, ((blockC P hP T w : P.ker) : E) = T w - P (T w) := fun _ => rfl
  have hblockD : ∀ v : P.ker, ((blockD P hP T v : P.ker) : E) = T v - P (T v) := fun _ => rfl
  have : CompleteSpace P.range := FiniteDimensional.completeSpace ℝ P.range
  let : NormedAddCommGroup (P.ker →L[ℝ] P.range) :=
    NormedAddCommGroup.ofSeparation fun K hK => by
      ext u
      have h : ‖K u‖ ≤ 0 := by simpa [hK] using K.le_opNorm u
      exact congrArg Subtype.val (norm_le_zero_iff.mp h)
  rcases cographTransform_mapsTo_and_lipschitz hP eA hβ hselfK with ⟨hK_maps, hK_lip⟩
  let S : Set (P.ker →L[ℝ] P.range) := closedBall 0 β
  have hSc : IsComplete S := isClosed_closedBall.isComplete
  have hSmaps : Set.MapsTo (cographTransform P hP T eA) S S := fun K hK =>
    mem_closedBall_zero_iff.mpr (hK_maps K (mem_closedBall_zero_iff.mp hK))
  let qK : NNReal :=
    ⟨‖eA.symm.toContinuousLinearMap‖ * (‖blockD P hP T‖ + 2 * β * ‖blockC P hP T‖), by positivity⟩
  have hqK : qK < 1 := by exact_mod_cast hLipK
  have hg_cont : ContractingWith qK (hSmaps.restrict (cographTransform P hP T eA) S S) := by
    refine ⟨hqK, LipschitzWith.of_dist_le_mul fun K₁ K₂ => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact hK_lip K₁.1 K₂.1 (mem_closedBall_zero_iff.mp K₁.2) (mem_closedBall_zero_iff.mp K₂.2)
  rcases ContractingWith.exists_fixedPoint' hSc hSmaps hg_cont (mem_closedBall_self hβ)
    (edist_ne_top _ _) with ⟨Kstar, hKstar_mem, hKstar_fix, _, _⟩
  have hKstar_norm : ‖Kstar‖ ≤ β := mem_closedBall_zero_iff.mp hKstar_mem
  have hKstar_eq : cographTransform P hP T eA Kstar = Kstar := hKstar_fix
  have hLK : ‖Lstar‖ * ‖Kstar‖ < 1 :=
    lt_of_le_of_lt (mul_le_mul hLstar_norm hKstar_norm (norm_nonneg _) hα) hαβ
  have hαK : α * ‖Kstar‖ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hKstar_norm hα) hαβ
  rcases isCompl_graph_cograph hP Lstar Kstar hLK with ⟨hcompl, hV_closed, hV_disj⟩
  rcases graphSubmodule_finrank hP Lstar with ⟨hW_fin, hW_dim⟩
  have hW_cone : (graphSubmodule P Lstar : Set E) ⊆ standardCone P α :=
    (graphSubmodule_subset_standardCone_iff hP hα Lstar).2 hLstar_norm
  have hV_inv : Submodule.map T.toLinearMap (cographSubmodule P Kstar)
      ≤ cographSubmodule P Kstar := by
    rintro _ ⟨v, hv, rfl⟩
    rcases hv with ⟨u, rfl⟩
    let u' : P.ker := (blockC P hP T) (Kstar u) + (blockD P hP T) u
    refine ⟨u', ?_⟩
    have hker_eq : T ((Kstar u : E) + (u : E)) - P (T ((Kstar u : E) + (u : E))) = (u' : E) := by
      simp only [u', Submodule.coe_add, hblockC, hblockD, map_add]
      abel
    have hfix_u : (blockA P T) (Kstar u) + (blockB P T) u = Kstar u' := by
      have h1 : eA (Kstar u) = Kstar u' - (blockB P T) u := by
        have h2 := congrArg (fun f => eA (f u)) hKstar_eq.symm
        simpa [cographTransform, u'] using h2
      rw [← hA]
      exact eq_sub_iff_add_eq.mp h1
    have hrange_eq : P (T ((Kstar u : E) + (u : E))) = (Kstar u' : E) := by
      have h3 : ((blockA P T) (Kstar u) + (blockB P T) u : E) = (Kstar u' : E) :=
        congrArg Subtype.val hfix_u
      simpa [Submodule.coe_add, hblockA, hblockB, map_add] using h3
    change (Kstar u' : E) + (u' : E) = T ((Kstar u : E) + (u : E))
    rw [← hrange_eq, ← hker_eq, add_sub_cancel]
  have hW_step : ∀ w ∈ graphSubmodule P Lstar,
      (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α) * ‖P w‖ ≤
        ‖eA.symm.toContinuousLinearMap‖ * ‖P (T w)‖ := by
    intro w hw
    have hw_cone : ‖w - P w‖ ≤ α * ‖P w‖ := hW_cone hw
    let wP : P.range := ⟨P w, ⟨w, rfl⟩⟩
    let wK : P.ker := ⟨w - P w, by
      change P (w - P w) = 0
      have hPP : P (P w) = P w := by
        simpa [mul_apply_eq_comp] using congrArg (fun f => f w) hP.eq
      rw [map_sub, hPP, sub_self]⟩
    let yP : P.range := ⟨P (T w), ⟨T w, rfl⟩⟩
    have hyP : yP = eA wP + (blockB P T) wK := by
      apply Subtype.ext
      change P (T w) = ((eA.toContinuousLinearMap wP : P.range) : E)
          + ((blockB P T wK : P.range) : E)
      rw [hA, hblockA, hblockB]
      have hdecomp : w = (wP : E) + (wK : E) := by simp [wP, wK]
      conv_lhs => rw [hdecomp]
      rw [map_add, map_add]
    have hwP_eq : wP = eA.symm yP - eA.symm ((blockB P T) wK) := by
      have h1 := congrArg eA.symm hyP
      simp only [map_add, ContinuousLinearEquiv.symm_apply_apply] at h1
      exact eq_sub_of_add_eq h1.symm
    have hnorm_wP : ‖P w‖ ≤ ‖eA.symm.toContinuousLinearMap‖ * ‖P (T w)‖ +
        ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * (α * ‖P w‖) := by
      calc ‖P w‖ = ‖wP‖ := rfl
        _ = ‖eA.symm yP - eA.symm ((blockB P T) wK)‖ := by rw [hwP_eq]
        _ ≤ ‖eA.symm yP‖ + ‖eA.symm ((blockB P T) wK)‖ := norm_sub_le _ _
        _ ≤ ‖eA.symm.toContinuousLinearMap‖ * ‖yP‖ +
            ‖eA.symm.toContinuousLinearMap‖ * ‖(blockB P T) wK‖ := by
          gcongr
          · exact eA.symm.toContinuousLinearMap.le_opNorm yP
          · exact eA.symm.toContinuousLinearMap.le_opNorm ((blockB P T) wK)
        _ ≤ ‖eA.symm.toContinuousLinearMap‖ * ‖P (T w)‖ +
            ‖eA.symm.toContinuousLinearMap‖ * (‖blockB P T‖ * ‖wK‖) := by
          gcongr
          · exact le_rfl
          · exact (blockB P T).le_opNorm wK
        _ ≤ ‖eA.symm.toContinuousLinearMap‖ * ‖P (T w)‖ +
            ‖eA.symm.toContinuousLinearMap‖ * (‖blockB P T‖ * (α * ‖P w‖)) := by
          gcongr
          exact hw_cone
        _ = ‖eA.symm.toContinuousLinearMap‖ * ‖P (T w)‖ +
            ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * (α * ‖P w‖) := by ring
    linarith
  have h1c_nonneg : 0 ≤ 1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α := by
    have h1 : ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α ≤
        ‖eA.symm.toContinuousLinearMap‖ * (‖blockD P hP T‖ + 2 * α * ‖blockB P T‖) := by
      have hBα : 0 ≤ α * ‖blockB P T‖ := mul_nonneg hα (norm_nonneg _)
      have h2 : ‖blockB P T‖ * α ≤ ‖blockD P hP T‖ + 2 * α * ‖blockB P T‖ := by
        have hD0 : 0 ≤ ‖blockD P hP T‖ := norm_nonneg _
        linarith
      calc ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α
          = ‖eA.symm.toContinuousLinearMap‖ * (‖blockB P T‖ * α) := by ring
        _ ≤ ‖eA.symm.toContinuousLinearMap‖ * (‖blockD P hP T‖ + 2 * α * ‖blockB P T‖) :=
            mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    linarith
  have hW_pow : ∀ (n : ℕ) (w : E), w ∈ graphSubmodule P Lstar →
      (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α) ^ n * ‖P w‖ ≤
        ‖eA.symm.toContinuousLinearMap‖ ^ n * ‖P ((T ^ n) w)‖ := by
    intro n
    induction n with
    | zero =>
      intro w _
      simp
    | succ n ih =>
      intro w hw
      have hTw : T w ∈ graphSubmodule P Lstar := by
        rw [← hW_inv]
        exact ⟨w, hw, rfl⟩
      have hstep := hW_step w hw
      have hih := ih (T w) hTw
      have hpow : (T ^ (n + 1)) w = (T ^ n) (T w) := by
        rw [pow_succ, mul_apply_eq_comp]
      rw [hpow, pow_succ, pow_succ]
      calc (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α) ^ n *
              (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α) * ‖P w‖
          = (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α) ^ n *
              ((1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α) * ‖P w‖) := by ring
        _ ≤ (1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α) ^ n *
              (‖eA.symm.toContinuousLinearMap‖ * ‖P (T w)‖) := by
            exact mul_le_mul_of_nonneg_left hstep (pow_nonneg h1c_nonneg n)
        _ = ‖eA.symm.toContinuousLinearMap‖ *
              ((1 - ‖eA.symm.toContinuousLinearMap‖ * ‖blockB P T‖ * α) ^ n * ‖P (T w)‖) := by ring
        _ ≤ ‖eA.symm.toContinuousLinearMap‖ *
              (‖eA.symm.toContinuousLinearMap‖ ^ n * ‖P ((T ^ n) (T w))‖) := by
            exact mul_le_mul_of_nonneg_left hih (norm_nonneg _)
        _ = ‖eA.symm.toContinuousLinearMap‖ ^ n * ‖eA.symm.toContinuousLinearMap‖ *
              ‖P ((T ^ n) (T w))‖ := by ring
  have hV_step : ∀ v ∈ cographSubmodule P Kstar,
      ‖T v - P (T v)‖ ≤ (‖blockD P hP T‖ + ‖blockC P hP T‖ * β) * ‖v - P v‖ := by
    intro v hv
    rcases hv with ⟨u, rfl⟩
    have hu_ker : P (u : E) = 0 := u.2
    have hv_sub : ((Kstar u : E) + (u : E)) - P ((Kstar u : E) + (u : E)) = (u : E) := by
      rw [map_add, hP_range (Kstar u), hu_ker, add_zero, add_sub_cancel_left]
    have hTv_sub : T ((Kstar u : E) + (u : E)) - P (T ((Kstar u : E) + (u : E))) =
        (((blockC P hP T) (Kstar u) + (blockD P hP T) u : P.ker) : E) := by
      simp only [Submodule.coe_add, hblockC, hblockD, map_add]
      abel
    change ‖T ((Kstar u : E) + (u : E)) - P (T ((Kstar u : E) + (u : E)))‖ ≤
      (‖blockD P hP T‖ + ‖blockC P hP T‖ * β) *
        ‖((Kstar u : E) + (u : E)) - P ((Kstar u : E) + (u : E))‖
    rw [hv_sub, hTv_sub]
    calc ‖(((blockC P hP T) (Kstar u) + (blockD P hP T) u : P.ker) : E)‖
        = ‖(blockC P hP T) (Kstar u) + (blockD P hP T) u‖ := rfl
      _ ≤ ‖(blockC P hP T) (Kstar u)‖ + ‖(blockD P hP T) u‖ := norm_add_le _ _
      _ ≤ ‖blockC P hP T‖ * ‖Kstar u‖ + ‖blockD P hP T‖ * ‖u‖ := by
          gcongr
          · exact (blockC P hP T).le_opNorm (Kstar u)
          · exact (blockD P hP T).le_opNorm u
      _ ≤ ‖blockC P hP T‖ * (‖Kstar‖ * ‖u‖) + ‖blockD P hP T‖ * ‖u‖ := by
          gcongr
          exact Kstar.le_opNorm u
      _ ≤ ‖blockC P hP T‖ * (β * ‖u‖) + ‖blockD P hP T‖ * ‖u‖ := by
          gcongr
      _ = (‖blockD P hP T‖ + ‖blockC P hP T‖ * β) * ‖u‖ := by ring
      _ = (‖blockD P hP T‖ + ‖blockC P hP T‖ * β) * ‖(u : E)‖ := rfl
  have hV_pow : ∀ (n : ℕ) (v : E), v ∈ cographSubmodule P Kstar →
      ‖(T ^ n) v - P ((T ^ n) v)‖ ≤
        (‖blockD P hP T‖ + ‖blockC P hP T‖ * β) ^ n * ‖v - P v‖ := by
    intro n
    induction n with
    | zero =>
      intro v _
      simp
    | succ n ih =>
      intro v hv
      have hTv : T v ∈ cographSubmodule P Kstar := hV_inv ⟨v, hv, rfl⟩
      have hstep := hV_step v hv
      have hih := ih (T v) hTv
      have hpow : (T ^ (n + 1)) v = (T ^ n) (T v) := by
        rw [pow_succ, mul_apply_eq_comp]
      rw [hpow, pow_succ]
      calc ‖(T ^ n) (T v) - P ((T ^ n) (T v))‖
          ≤ (‖blockD P hP T‖ + ‖blockC P hP T‖ * β) ^ n * ‖T v - P (T v)‖ := hih
        _ ≤ (‖blockD P hP T‖ + ‖blockC P hP T‖ * β) ^ n *
              ((‖blockD P hP T‖ + ‖blockC P hP T‖ * β) * ‖v - P v‖) := by
            exact mul_le_mul_of_nonneg_left hstep (pow_nonneg (by positivity) n)
        _ = (‖blockD P hP T‖ + ‖blockC P hP T‖ * β) ^ n *
              (‖blockD P hP T‖ + ‖blockC P hP T‖ * β) * ‖v - P v‖ := by ring
  exact ⟨graphSubmodule P Lstar, cographSubmodule P Kstar, hW_fin, hW_dim.trans hdim,
    hV_closed, hcompl, hW_cone, hV_disj hα hαK, hW_inv, hV_inv, hW_pow, hV_pow⟩

end PaperLib.Dynamics.Topological.HighRankCone.RankKCone
