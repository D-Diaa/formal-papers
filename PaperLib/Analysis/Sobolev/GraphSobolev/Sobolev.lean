/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GraphSobolev.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Weighted Graph Sobolev Spaces $\mathcal{H}_W(V)$ and $\mathcal{H}_{W,0}(\Omega)$

Weighted discrete Sobolev Hilbert spaces $\mathcal{H}_W(V)$ (`PaperLib.SimpleGraph.WeightedGraphH1`)
and closed zero-boundary subspaces $\mathcal{H}_{W,0}(\Omega)$
(`PaperLib.SimpleGraph.WeightedGraphH1Zero`) on a simple graph $G = (V, E)$ with strictly positive
vertex weight $\mu$, symmetric nonnegative edge conductance $\omega$, and strictly positive
potential $W$.

## Main definitions

- `PaperLib.SimpleGraph.weightedGraphH1Sub`, `PaperLib.SimpleGraph.WeightedGraphH1`,
  `PaperLib.SimpleGraph.weightedGraphH1EquivSub`, `PaperLib.SimpleGraph.weightedGraphH1EvalCLM`,
  `PaperLib.SimpleGraph.weightedGraphH1OfFun`, `PaperLib.SimpleGraph.weightedGraphH1OfFinsupp`:
  weighted graph Sobolev Hilbert space $\mathcal{H}_W(V)$ embedded isometrically into
  $\ell^2((V \times V) \oplus V; \mathbb{R})$, point evaluations, and constructors.
- `PaperLib.SimpleGraph.weightedGraphH1ZeroSub`, `PaperLib.SimpleGraph.WeightedGraphH1Zero`,
  `PaperLib.SimpleGraph.weightedGraphH1ZeroEquivSub`,
  `PaperLib.SimpleGraph.weightedGraphH1ZeroIncl`,
  `PaperLib.SimpleGraph.weightedGraphH1ZeroOfFun`: closed zero-boundary subspaces
  $\mathcal{H}_{W,0}(\Omega)$.

## Main results

- `PaperLib.SimpleGraph.weightedGraphH1_ext`,
  `PaperLib.SimpleGraph.weightedGraphH1_abs_apply_le`,
  `PaperLib.SimpleGraph.weightedGraphH1_tendsto_apply_of_weak`: extensionality, pointwise bounds,
  and weak-to-pointwise convergence.
- `PaperLib.SimpleGraph.weightedGraphH1_inner_eq_tsum`,
  `PaperLib.SimpleGraph.weightedGraphH1_norm_sq_eq_tsum`,
  `PaperLib.SimpleGraph.not_finiteDimensional_weightedGraphH1`: series inner-product/norm formulas
  and infinite-dimensionality on infinite graphs.
- `PaperLib.SimpleGraph.weightedGraphH1Zero_inner_eq_sum`,
  `PaperLib.SimpleGraph.weightedGraphH1Zero_norm_sq_eq_sum`,
  `PaperLib.SimpleGraph.finiteDimensional_weightedGraphH1Zero`: finite-domain energy formulas and
  finite-dimensionality on finite subsets $\Omega$.

## References

- A. Grigor'yan, *Introduction to Analysis on Graphs*, University Lecture Series 71, AMS, 2018,
  doi:10.1090/ulect/071.
- M. I. Ostrovskii, *Sobolev spaces on graphs*, Quaestiones Mathematicae 28 (2005), 501–523,
  doi:10.2989/16073600509486144.
- F. R. K. Chung, S.-T. Yau, *Eigenvalues of graphs and Sobolev inequalities*, Combinatorics,
  Probability and Computing 4 (1995), 11–25, doi:10.1017/s0963548300001449.
-/

public section

open SimpleGraph
open scoped ENNReal InnerProductSpace Topology

namespace PaperLib.SimpleGraph

section WeightedH1Space

variable {V : Type*}

private lemma continuous_lp_eval {ι : Type*} (i : ι) :
    Continuous (fun ξ : lp (fun _ : ι ↦ ℝ) 2 ↦ ξ i) := by
  refine LipschitzWith.continuous (K := 1) fun ξ η ↦ ?_
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.dist_eq, _root_.dist_eq_norm]
  simpa [lp.coeFn_sub] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (ξ - η) i

/-- The closed linear subspace of `ℓ²((V × V) ⊕ V; ℝ)` representing `WeightedGraphH1`:
`ξ (inl (x, y))` equals `√(ω x y / 2) * (ξ (inr y) / √(μ y * W y) - ξ (inr x) / √(μ x * W x))`
when `G.Adj x y`, and `0` otherwise. -/
noncomputable def weightedGraphH1Sub (G : SimpleGraph V) (μ : V → ℝ) (ω : V → V → ℝ)
    (W : V → ℝ) : Submodule ℝ (lp (fun _ : (V × V) ⊕ V ↦ ℝ) 2) where
  carrier := {ξ |
    (∀ x y : V, G.Adj x y →
      ξ (Sum.inl (x, y)) =
        Real.sqrt (ω x y / 2) *
          (ξ (Sum.inr y) / Real.sqrt (μ y * W y) -
           ξ (Sum.inr x) / Real.sqrt (μ x * W x))) ∧
    (∀ x y : V, ¬ G.Adj x y → ξ (Sum.inl (x, y)) = 0)}
  zero_mem' := ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  add_mem' {ξ η} hξ hη := by
    refine ⟨fun x y hadj ↦ ?_, fun x y hnot ↦ ?_⟩
    · simp only [lp.coeFn_add, Pi.add_apply, hξ.1 x y hadj, hη.1 x y hadj]
      ring
    · simp [hξ.2 x y hnot, hη.2 x y hnot]
  smul_mem' c {ξ} hξ := by
    refine ⟨fun x y hadj ↦ ?_, fun x y hnot ↦ ?_⟩
    · simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hξ.1 x y hadj]
      ring
    · simp [hξ.2 x y hnot]

lemma mem_weightedGraphH1Sub_iff {G : SimpleGraph V} {μ : V → ℝ} {ω : V → V → ℝ} {W : V → ℝ}
    {ξ : lp (fun _ : (V × V) ⊕ V ↦ ℝ) 2} :
    ξ ∈ weightedGraphH1Sub G μ ω W ↔
      (∀ x y : V, G.Adj x y →
        ξ (Sum.inl (x, y)) =
          Real.sqrt (ω x y / 2) *
            (ξ (Sum.inr y) / Real.sqrt (μ y * W y) -
             ξ (Sum.inr x) / Real.sqrt (μ x * W x))) ∧
      (∀ x y : V, ¬ G.Adj x y → ξ (Sum.inl (x, y)) = 0) :=
  Iff.rfl

/-- `weightedGraphH1Sub` is a closed subspace of `ℓ²((V × V) ⊕ V; ℝ)`. -/
theorem isClosed_weightedGraphH1Sub (G : SimpleGraph V) (μ : V → ℝ) (ω : V → V → ℝ) (W : V → ℝ) :
    IsClosed (weightedGraphH1Sub G μ ω W : Set (lp (fun _ : (V × V) ⊕ V ↦ ℝ) 2)) := by
  have heq : (weightedGraphH1Sub G μ ω W : Set (lp (fun _ : (V × V) ⊕ V ↦ ℝ) 2)) =
      (⋂ x : V, ⋂ y : V, ⋂ _ : G.Adj x y,
        {ξ : lp (fun _ : (V × V) ⊕ V ↦ ℝ) 2 |
          ξ (Sum.inl (x, y)) =
            Real.sqrt (ω x y / 2) *
              (ξ (Sum.inr y) / Real.sqrt (μ y * W y) -
               ξ (Sum.inr x) / Real.sqrt (μ x * W x))}) ∩
      (⋂ x : V, ⋂ y : V, ⋂ _ : ¬ G.Adj x y,
        {ξ : lp (fun _ : (V × V) ⊕ V ↦ ℝ) 2 | ξ (Sum.inl (x, y)) = 0}) := by
    ext ξ
    simp [SetLike.mem_coe, mem_weightedGraphH1Sub_iff]
  rw [heq]
  refine IsClosed.inter
    (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ ?_)
    (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ ?_)
  · refine isClosed_eq (continuous_lp_eval (Sum.inl (x, y))) ?_
    exact continuous_const.mul
      (((continuous_lp_eval (Sum.inr y)).div_const _).sub
        ((continuous_lp_eval (Sum.inr x)).div_const _))
  · exact isClosed_eq (continuous_lp_eval (Sum.inl (x, y))) continuous_const

/-- Completeness of `weightedGraphH1Sub`. -/
noncomputable instance instCompleteSpaceWeightedGraphH1Sub (G : SimpleGraph V) (μ : V → ℝ)
    (ω : V → V → ℝ) (W : V → ℝ) :
    CompleteSpace (weightedGraphH1Sub G μ ω W) :=
  have : IsClosed (weightedGraphH1Sub G μ ω W : Set (lp (fun _ : (V × V) ⊕ V ↦ ℝ) 2)) :=
    isClosed_weightedGraphH1Sub G μ ω W
  IsClosed.completeSpace_coe

/-- The weighted graph Sobolev Hilbert space `ℋ_W(V)` of functions `u : V → ℝ` satisfying
`∑' x, μ x * |∇ u(x)|² < ∞` and `∑' x, μ x * W x * (u x)² < ∞`. -/
structure WeightedGraphH1 {V : Type*} (G : SimpleGraph V) (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x)
    (ω : V → V → ℝ) (W : V → ℝ) (hW : ∀ x : V, 0 < W x) where
  /-- The underlying vector in the closed subspace `weightedGraphH1Sub`. -/
  toSub : weightedGraphH1Sub G μ ω W

private lemma sqrt_mu_mul_W_pos {μ : V → ℝ} (hμ : ∀ x : V, 0 < μ x)
    {W : V → ℝ} (hW : ∀ x : V, 0 < W x) (x : V) :
    0 < Real.sqrt (μ x * W x) :=
  Real.sqrt_pos.mpr (mul_pos (hμ x) (hW x))

section WeightedH1API

variable {G : SimpleGraph V} {μ : V → ℝ} {hμ : ∀ x : V, 0 < μ x}
  {ω : V → V → ℝ} {W : V → ℝ} {hW : ∀ x : V, 0 < W x}

/-- Pointwise evaluation `u x = u.toSub.1 (Sum.inr x) / Real.sqrt (μ x * W x)`. -/
noncomputable instance instFunLikeWeightedGraphH1 :
    FunLike (WeightedGraphH1 G μ hμ ω W hW) V ℝ where
  coe u x := u.toSub.1 (Sum.inr x) / Real.sqrt (μ x * W x)
  coe_injective u v h := by
    cases u with | mk u =>
    cases v with | mk v =>
    congr 1
    apply Subtype.ext
    ext i
    have hinr (z : V) : u.1 (Sum.inr z) = v.1 (Sum.inr z) :=
      (div_left_inj₀ (sqrt_mu_mul_W_pos hμ hW z).ne').mp (congrFun h z)
    rcases i with ⟨x, y⟩ | z
    · by_cases hadj : G.Adj x y
      · rw [u.2.1 x y hadj, v.2.1 x y hadj, hinr x, hinr y]
      · rw [u.2.2 x y hadj, v.2.2 x y hadj]
    · exact hinr z

lemma weightedGraphH1_toSub_inr (u : WeightedGraphH1 G μ hμ ω W hW) (x : V) :
    u.toSub.1 (Sum.inr x) = Real.sqrt (μ x * W x) * u x :=
  (mul_div_cancel₀ (u.toSub.1 (Sum.inr x)) (sqrt_mu_mul_W_pos hμ hW x).ne').symm

lemma weightedGraphH1_toSub_inl_adj (u : WeightedGraphH1 G μ hμ ω W hW) {x y : V}
    (h : G.Adj x y) :
    u.toSub.1 (Sum.inl (x, y)) = Real.sqrt (ω x y / 2) * (u y - u x) :=
  u.toSub.2.1 x y h

lemma weightedGraphH1_toSub_inl_not_adj (u : WeightedGraphH1 G μ hμ ω W hW) {x y : V}
    (h : ¬ G.Adj x y) :
    u.toSub.1 (Sum.inl (x, y)) = 0 :=
  u.toSub.2.2 x y h

/-- Two elements of `WeightedGraphH1` coincide iff they agree pointwise on all vertices. -/
@[ext]
theorem weightedGraphH1_ext {u v : WeightedGraphH1 G μ hμ ω W hW} (h : ∀ x : V, u x = v x) :
    u = v :=
  DFunLike.ext u v h

/-- Scalar multiplication on `WeightedGraphH1`, inherited from `weightedGraphH1Sub`. -/
noncomputable instance instSMulWeightedGraphH1 : SMul ℝ (WeightedGraphH1 G μ hμ ω W hW) where
  smul c u := ⟨c • u.toSub⟩

/-- Real inner product on `WeightedGraphH1`, inherited from `weightedGraphH1Sub`. -/
noncomputable instance instInnerWeightedGraphH1 : Inner ℝ (WeightedGraphH1 G μ hμ ω W hW) where
  inner u v := ⟪u.toSub, v.toSub⟫_ℝ

/-- Normed additive commutative group structure on `WeightedGraphH1`. -/
noncomputable instance instNormedAddCommGroupWeightedGraphH1 :
    NormedAddCommGroup (WeightedGraphH1 G μ hμ ω W hW) where
  zero := ⟨0⟩
  add u v := ⟨u.toSub + v.toSub⟩
  neg u := ⟨-u.toSub⟩
  sub u v := ⟨u.toSub - v.toSub⟩
  nsmul n u := ⟨n • u.toSub⟩
  zsmul n u := ⟨n • u.toSub⟩
  add_assoc u v w := by
    cases u; cases v; cases w; exact congrArg WeightedGraphH1.mk (add_assoc _ _ _)
  zero_add u := by cases u; exact congrArg WeightedGraphH1.mk (zero_add _)
  add_zero u := by cases u; exact congrArg WeightedGraphH1.mk (add_zero _)
  nsmul_zero u := by cases u; exact congrArg WeightedGraphH1.mk (zero_nsmul _)
  nsmul_succ n u := by cases u; exact congrArg WeightedGraphH1.mk (succ_nsmul _ _)
  zsmul_zero' u := by cases u; exact congrArg WeightedGraphH1.mk (zero_zsmul _)
  zsmul_succ' n u := by
    cases u
    refine congrArg WeightedGraphH1.mk ?_
    change ((n + 1 : ℕ) : ℤ) • _ = (n : ℤ) • _ + _
    push_cast
    rw [add_zsmul, one_zsmul]
  zsmul_neg' n u := by
    cases u
    refine congrArg WeightedGraphH1.mk ?_
    change Int.negSucc n • _ = -(((n + 1 : ℕ) : ℤ) • _)
    rw [negSucc_zsmul, natCast_zsmul]
  add_comm u v := by cases u; cases v; exact congrArg WeightedGraphH1.mk (add_comm _ _)
  sub_eq_add_neg u v := by
    cases u; cases v; exact congrArg WeightedGraphH1.mk (sub_eq_add_neg _ _)
  neg_add_cancel u := by cases u; exact congrArg WeightedGraphH1.mk (neg_add_cancel _)
  norm u := ‖u.toSub‖
  dist u v := Dist.dist u.toSub v.toSub
  edist u v := EDist.edist u.toSub v.toSub
  dist_self u := _root_.dist_self u.toSub
  dist_comm u v := _root_.dist_comm u.toSub v.toSub
  dist_triangle u v w := _root_.dist_triangle u.toSub v.toSub w.toSub
  edist_dist u v := _root_.edist_dist u.toSub v.toSub
  dist_eq u v := by
    change Dist.dist u.toSub v.toSub = ‖-u.toSub + v.toSub‖
    rw [_root_.dist_comm, _root_.dist_eq_norm, sub_eq_neg_add, add_comm]
  eq_of_dist_eq_zero {u v} h := by
    cases u; cases v; exact congrArg WeightedGraphH1.mk (eq_of_dist_eq_zero h)

/-- Real inner product space structure on `WeightedGraphH1`. -/
noncomputable instance instInnerProductSpaceWeightedGraphH1 :
    InnerProductSpace ℝ (WeightedGraphH1 G μ hμ ω W hW) where
  one_smul u := by cases u; exact congrArg WeightedGraphH1.mk (one_smul ℝ _)
  mul_smul a b u := by cases u; exact congrArg WeightedGraphH1.mk (mul_smul a b _)
  smul_zero a := congrArg WeightedGraphH1.mk (smul_zero a)
  smul_add a u v := by cases u; cases v; exact congrArg WeightedGraphH1.mk (smul_add a _ _)
  add_smul a b u := by cases u; exact congrArg WeightedGraphH1.mk (add_smul a b _)
  zero_smul u := by cases u; exact congrArg WeightedGraphH1.mk (zero_smul ℝ _)
  norm_smul_le a u := norm_smul_le a u.toSub
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner (𝕜 := ℝ) u.toSub
  conj_inner_symm u v := inner_conj_symm (𝕜 := ℝ) u.toSub v.toSub
  add_left u₁ u₂ v := inner_add_left u₁.toSub u₂.toSub v.toSub
  smul_left u v c := inner_smul_left u.toSub v.toSub c

@[simp, grind =]
lemma weightedGraphH1_apply_zero (x : V) : (0 : WeightedGraphH1 G μ hμ ω W hW) x = 0 := by
  change ((0 : weightedGraphH1Sub G μ ω W).1 (Sum.inr x)) / Real.sqrt (μ x * W x) = 0
  simp

@[simp, grind =]
lemma weightedGraphH1_apply_add (u v : WeightedGraphH1 G μ hμ ω W hW) (x : V) :
    (u + v) x = u x + v x := by
  change (u.toSub.1 + v.toSub.1) (Sum.inr x) / Real.sqrt (μ x * W x) = _
  rw [lp.coeFn_add, Pi.add_apply, add_div]
  rfl

@[simp, grind =]
lemma weightedGraphH1_apply_neg (u : WeightedGraphH1 G μ hμ ω W hW) (x : V) : (-u) x = -u x := by
  change (-u.toSub.1) (Sum.inr x) / Real.sqrt (μ x * W x) = _
  rw [lp.coeFn_neg, Pi.neg_apply, neg_div]
  rfl

@[simp, grind =]
lemma weightedGraphH1_apply_sub (u v : WeightedGraphH1 G μ hμ ω W hW) (x : V) :
    (u - v) x = u x - v x := by
  change (u.toSub.1 - v.toSub.1) (Sum.inr x) / Real.sqrt (μ x * W x) = _
  rw [lp.coeFn_sub, Pi.sub_apply, sub_div]
  rfl

@[simp, grind =]
lemma weightedGraphH1_apply_smul (c : ℝ) (u : WeightedGraphH1 G μ hμ ω W hW) (x : V) :
    (c • u) x = c * u x := by
  change (c • u.toSub.1) (Sum.inr x) / Real.sqrt (μ x * W x) = _
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  rfl

end WeightedH1API

/-- Canonical linear isometry identifying `WeightedGraphH1` with `weightedGraphH1Sub`. -/
noncomputable def weightedGraphH1EquivSub (G : SimpleGraph V) (μ : V → ℝ)
    (hμ : ∀ x : V, 0 < μ x) (ω : V → V → ℝ) (W : V → ℝ) (hW : ∀ x : V, 0 < W x) :
    WeightedGraphH1 G μ hμ ω W hW ≃ₗᵢ[ℝ] weightedGraphH1Sub G μ ω W where
  toFun := WeightedGraphH1.toSub
  invFun := WeightedGraphH1.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

lemma weightedGraphH1EquivSub_def (G : SimpleGraph V) (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x)
    (ω : V → V → ℝ) (W : V → ℝ) (hW : ∀ x : V, 0 < W x) (u : WeightedGraphH1 G μ hμ ω W hW) :
    weightedGraphH1EquivSub G μ hμ ω W hW u = u.toSub := by rfl

@[simp, grind =]
lemma weightedGraphH1EquivSub_apply_inr {G : SimpleGraph V} {μ : V → ℝ} {hμ : ∀ x : V, 0 < μ x}
    {ω : V → V → ℝ} {W : V → ℝ} {hW : ∀ x : V, 0 < W x}
    (u : WeightedGraphH1 G μ hμ ω W hW) (x : V) :
    (weightedGraphH1EquivSub G μ hμ ω W hW u).1 (Sum.inr x) = Real.sqrt (μ x * W x) * u x :=
  weightedGraphH1_toSub_inr u x

@[simp, grind =]
lemma weightedGraphH1EquivSub_symm_apply {G : SimpleGraph V} {μ : V → ℝ} {hμ : ∀ x : V, 0 < μ x}
    {ω : V → V → ℝ} {W : V → ℝ} {hW : ∀ x : V, 0 < W x}
    (ξ : weightedGraphH1Sub G μ ω W) (x : V) :
    (weightedGraphH1EquivSub G μ hμ ω W hW).symm ξ x =
      ξ.1 (Sum.inr x) / Real.sqrt (μ x * W x) := by rfl

/-- Completeness of `WeightedGraphH1`, transferred from `weightedGraphH1Sub`. -/
noncomputable instance instCompleteSpaceWeightedGraphH1 {G : SimpleGraph V} {μ : V → ℝ}
    {hμ : ∀ x : V, 0 < μ x} {ω : V → V → ℝ} {W : V → ℝ} {hW : ∀ x : V, 0 < W x} :
    CompleteSpace (WeightedGraphH1 G μ hμ ω W hW) := by
  let e : WeightedGraphH1 G μ hμ ω W hW ≃ᵤ weightedGraphH1Sub G μ ω W :=
    { toEquiv := (weightedGraphH1EquivSub G μ hμ ω W hW).toEquiv
      uniformContinuous_toFun := (weightedGraphH1EquivSub G μ hμ ω W hW).isometry.uniformContinuous
      uniformContinuous_invFun :=
        (weightedGraphH1EquivSub G μ hμ ω W hW).symm.isometry.uniformContinuous }
  exact e.completeSpace_iff.mpr inferInstance

/-- Pointwise bound `√(μ x * W x) * |u x| ≤ ‖u‖` for `u : WeightedGraphH1`. -/
theorem weightedGraphH1_abs_apply_le {G : SimpleGraph V} {μ : V → ℝ} {hμ : ∀ x : V, 0 < μ x}
    {ω : V → V → ℝ} {W : V → ℝ} {hW : ∀ x : V, 0 < W x}
    (u : WeightedGraphH1 G μ hμ ω W hW) (x : V) :
    Real.sqrt (μ x * W x) * |u x| ≤ ‖u‖ := by
  have hle := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) u.toSub.1 (Sum.inr x)
  rw [Real.norm_eq_abs, weightedGraphH1_toSub_inr u x, abs_mul,
    abs_of_pos (sqrt_mu_mul_W_pos hμ hW x)] at hle
  exact hle

/-- Pointwise quadratic bound `μ x * W x * (u x)^2 ≤ ‖u‖^2` for `u : WeightedGraphH1`. -/
theorem weightedGraphH1_mul_sq_le {G : SimpleGraph V} {μ : V → ℝ} {hμ : ∀ x : V, 0 < μ x}
    {ω : V → V → ℝ} {W : V → ℝ} {hW : ∀ x : V, 0 < W x}
    (u : WeightedGraphH1 G μ hμ ω W hW) (x : V) :
    μ x * W x * (u x) ^ 2 ≤ ‖u‖ ^ 2 := by
  have hle := weightedGraphH1_abs_apply_le u x
  have hsq : (Real.sqrt (μ x * W x) * |u x|) ^ 2 ≤ ‖u‖ ^ 2 := by gcongr
  rwa [mul_pow, Real.sq_sqrt (mul_pos (hμ x) (hW x)).le, sq_abs] at hsq

/-- Continuous point evaluation functional `u ↦ u x` on `WeightedGraphH1`. -/
noncomputable def weightedGraphH1EvalCLM (G : SimpleGraph V) (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x)
    (ω : V → V → ℝ) (W : V → ℝ) (hW : ∀ x : V, 0 < W x) (x : V) :
    WeightedGraphH1 G μ hμ ω W hW →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u x
      map_add' := fun u v ↦ weightedGraphH1_apply_add u v x
      map_smul' := fun c u ↦ weightedGraphH1_apply_smul c u x }
    ((Real.sqrt (μ x * W x))⁻¹)
    (fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      have hpos := sqrt_mu_mul_W_pos hμ hW x
      calc |u x| = (Real.sqrt (μ x * W x))⁻¹ * (Real.sqrt (μ x * W x) * |u x|) := by
              rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        _ ≤ (Real.sqrt (μ x * W x))⁻¹ * ‖u‖ :=
              mul_le_mul_of_nonneg_left (weightedGraphH1_abs_apply_le u x) (by positivity))

lemma weightedGraphH1EvalCLM_def (G : SimpleGraph V) (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x)
    (ω : V → V → ℝ) (W : V → ℝ) (hW : ∀ x : V, 0 < W x) (x : V)
    (u : WeightedGraphH1 G μ hμ ω W hW) :
    weightedGraphH1EvalCLM G μ hμ ω W hW x u = u x := by rfl

@[simp, grind =]
lemma weightedGraphH1EvalCLM_apply (G : SimpleGraph V) (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x)
    (ω : V → V → ℝ) (W : V → ℝ) (hW : ∀ x : V, 0 < W x) (x : V)
    (u : WeightedGraphH1 G μ hμ ω W hW) :
    weightedGraphH1EvalCLM G μ hμ ω W hW x u = u x := by rfl

/-- Weak convergence in `WeightedGraphH1` implies pointwise convergence at every vertex. -/
theorem weightedGraphH1_tendsto_apply_of_weak {G : SimpleGraph V} {μ : V → ℝ}
    {hμ : ∀ x : V, 0 < μ x} {ω : V → V → ℝ} {W : V → ℝ} {hW : ∀ x : V, 0 < W x}
    {u : ℕ → WeightedGraphH1 G μ hμ ω W hW} {v : WeightedGraphH1 G μ hμ ω W hW}
    (hw : Filter.Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) Filter.atTop (𝓝 (toWeakSpace ℝ _ v)))
    (x : V) :
    Filter.Tendsto (fun n ↦ u n x) Filter.atTop (𝓝 (v x)) := by
  let φ := weightedGraphH1EvalCLM G μ hμ ω W hW x
  have hcont : Continuous fun w : WeakSpace ℝ (WeightedGraphH1 G μ hμ ω W hW) ↦
      (topDualPairing ℝ (WeightedGraphH1 G μ hμ ω W hW)).flip w φ :=
    WeakBilin.eval_continuous (topDualPairing ℝ (WeightedGraphH1 G μ hμ ω W hW)).flip φ
  exact (hcont.tendsto (toWeakSpace ℝ _ v)).comp hw

/-- For every `u : WeightedGraphH1`, `x ↦ μ x * W x * (u x)^2` is summable. -/
theorem weightedGraphH1_summable_potential_mul_sq {G : SimpleGraph V} {μ : V → ℝ}
    {hμ : ∀ x : V, 0 < μ x} {ω : V → V → ℝ} {W : V → ℝ} {hW : ∀ x : V, 0 < W x}
    (u : WeightedGraphH1 G μ hμ ω W hW) :
    Summable (fun x : V ↦ μ x * W x * (u x) ^ 2) := by
  have hsum := (lp.summable_inner (𝕜 := ℝ) u.toSub.1 u.toSub.1).comp_injective
    (Sum.inr_injective (α := V × V) (β := V))
  refine hsum.congr fun x ↦ ?_
  simp only [Function.comp_def, RCLike.inner_apply, conj_trivial, weightedGraphH1_toSub_inr u x]
  calc Real.sqrt (μ x * W x) * u x * (Real.sqrt (μ x * W x) * u x)
      = (Real.sqrt (μ x * W x)) ^ 2 * (u x) ^ 2 := by ring
    _ = μ x * W x * (u x) ^ 2 := by rw [Real.sq_sqrt (mul_pos (hμ x) (hW x)).le]

/-- The weighted potential term `∑' x, μ x * W x * (u x)^2` is bounded above by `‖u‖^2`. -/
theorem weightedGraphH1_tsum_potential_mul_sq_le {G : SimpleGraph V} {μ : V → ℝ}
    {hμ : ∀ x : V, 0 < μ x} {ω : V → V → ℝ} {W : V → ℝ} {hW : ∀ x : V, 0 < W x}
    (u : WeightedGraphH1 G μ hμ ω W hW) :
    ∑' x : V, μ x * W x * (u x) ^ 2 ≤ ‖u‖ ^ 2 := by
  have hinner := lp.summable_inner (𝕜 := ℝ) u.toSub.1 u.toSub.1
  have hinl : Summable ((fun i ↦ ⟪u.toSub.1 i, u.toSub.1 i⟫_ℝ) ∘ Sum.inl) :=
    hinner.comp_injective Sum.inl_injective
  have hinr : Summable ((fun i ↦ ⟪u.toSub.1 i, u.toSub.1 i⟫_ℝ) ∘ Sum.inr) :=
    hinner.comp_injective Sum.inr_injective
  have hnorm : ‖u‖ ^ 2 =
      (∑' p : V × V, (u.toSub.1 (Sum.inl p)) ^ 2) +
        ∑' x : V, μ x * W x * (u x) ^ 2 := by
    change ‖u.toSub.1‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, Summable.tsum_sum hinl hinr]
    congr 1
    · refine tsum_congr fun p ↦ ?_
      simp [sq]
    · refine tsum_congr fun x ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, weightedGraphH1_toSub_inr]
      rw [← sq, mul_pow, Real.sq_sqrt (mul_pos (hμ x) (hW x)).le]
  rw [hnorm]
  exact le_add_of_nonneg_left (tsum_nonneg fun _ ↦ sq_nonneg _)

section InnerAndNormFormulas

private lemma tsum_inl_slice_eq_weightedGradInner {G : SimpleGraph V} [G.LocallyFinite]
    {μ : V → ℝ} {hμ : ∀ x : V, 0 < μ x} {ω : V → V → ℝ} {W : V → ℝ} {hW : ∀ x : V, 0 < W x}
    (hω : ∀ x y : V, G.Adj x y → 0 ≤ ω x y)
    (u v : WeightedGraphH1 G μ hμ ω W hW) (x : V) :
    ∑' y : V, u.toSub.1 (Sum.inl (x, y)) * v.toSub.1 (Sum.inl (x, y)) =
      μ x * weightedGradInner G μ ω u v x := by
  rw [tsum_eq_sum (s := G.neighborFinset x)]
  · rw [weightedGradInner_def, ← mul_assoc]
    have hmul : μ x * (1 / (2 * μ x)) = 1 / 2 := by
      have hne : μ x ≠ 0 := (hμ x).ne'
      field_simp [hne]
    rw [hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hadj : G.Adj x y := (G.mem_neighborFinset x y).mp hy
    rw [weightedGraphH1_toSub_inl_adj u hadj, weightedGraphH1_toSub_inl_adj v hadj]
    have hnonneg : 0 ≤ ω x y / 2 := div_nonneg (hω x y hadj) zero_le_two
    calc Real.sqrt (ω x y / 2) * (u y - u x) * (Real.sqrt (ω x y / 2) * (v y - v x))
        = (Real.sqrt (ω x y / 2)) ^ 2 * ((u y - u x) * (v y - v x)) := by ring
      _ = (ω x y / 2) * ((u y - u x) * (v y - v x)) := by rw [Real.sq_sqrt hnonneg]
      _ = 1 / 2 * (ω x y * (u y - u x) * (v y - v x)) := by ring
  · intro y hy
    have hnot : ¬ G.Adj x y := fun hadj ↦ hy ((G.mem_neighborFinset x y).mpr hadj)
    rw [weightedGraphH1_toSub_inl_not_adj u hnot, zero_mul]

/-- Exact inner product formula on `WeightedGraphH1`:
`⟪u, v⟫_ℝ = (∑' x, μ x * weightedGradInner G μ ω u v x) + ∑' x, μ x * W x * u x * v x`. -/
theorem weightedGraphH1_inner_eq_tsum {G : SimpleGraph V} [G.LocallyFinite]
    {μ : V → ℝ} {hμ : ∀ x : V, 0 < μ x} {ω : V → V → ℝ} {W : V → ℝ} {hW : ∀ x : V, 0 < W x}
    (hω : ∀ x y : V, G.Adj x y → 0 ≤ ω x y)
    (u v : WeightedGraphH1 G μ hμ ω W hW) :
    ⟪u, v⟫_ℝ =
      (∑' x : V, μ x * weightedGradInner G μ ω u v x) +
        ∑' x : V, μ x * W x * u x * v x := by
  have hinner := lp.summable_inner (𝕜 := ℝ) u.toSub.1 v.toSub.1
  have hinl : Summable ((fun i ↦ ⟪u.toSub.1 i, v.toSub.1 i⟫_ℝ) ∘ Sum.inl) :=
    hinner.comp_injective Sum.inl_injective
  have hinr : Summable ((fun i ↦ ⟪u.toSub.1 i, v.toSub.1 i⟫_ℝ) ∘ Sum.inr) :=
    hinner.comp_injective Sum.inr_injective
  change ⟪u.toSub.1, v.toSub.1⟫_ℝ = _
  rw [lp.inner_eq_tsum, Summable.tsum_sum hinl hinr]
  congr 1
  · have hprod : Summable fun p : V × V ↦ u.toSub.1 (Sum.inl p) * v.toSub.1 (Sum.inl p) :=
      hinl.congr fun p ↦ by simp [RCLike.inner_apply, conj_trivial, mul_comm]
    have hslice (x : V) :
        Summable fun y : V ↦ u.toSub.1 (Sum.inl (x, y)) * v.toSub.1 (Sum.inl (x, y)) :=
      hprod.comp_injective fun y₁ y₂ h ↦ by simpa using congrArg Prod.snd h
    rw [show (∑' p : V × V, ⟪u.toSub.1 (Sum.inl p), v.toSub.1 (Sum.inl p)⟫_ℝ) =
        ∑' p : V × V, u.toSub.1 (Sum.inl p) * v.toSub.1 (Sum.inl p) from
      tsum_congr fun p ↦ by simp [RCLike.inner_apply, conj_trivial, mul_comm]]
    rw [Summable.tsum_prod' hprod hslice]
    exact tsum_congr fun x ↦ tsum_inl_slice_eq_weightedGradInner hω u v x
  · refine tsum_congr fun x ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, weightedGraphH1_toSub_inr]
    calc Real.sqrt (μ x * W x) * v x * (Real.sqrt (μ x * W x) * u x)
        = (Real.sqrt (μ x * W x)) ^ 2 * u x * v x := by ring
      _ = μ x * W x * u x * v x := by rw [Real.sq_sqrt (mul_pos (hμ x) (hW x)).le]

/-- Exact squared norm formula on `WeightedGraphH1`:
`‖u‖^2 = (∑' x, μ x * weightedGradNormSq G μ ω u x) + ∑' x, μ x * W x * (u x)^2`. -/
theorem weightedGraphH1_norm_sq_eq_tsum {G : SimpleGraph V} [G.LocallyFinite]
    {μ : V → ℝ} {hμ : ∀ x : V, 0 < μ x} {ω : V → V → ℝ} {W : V → ℝ} {hW : ∀ x : V, 0 < W x}
    (hω : ∀ x y : V, G.Adj x y → 0 ≤ ω x y)
    (u : WeightedGraphH1 G μ hμ ω W hW) :
    ‖u‖ ^ 2 =
      (∑' x : V, μ x * weightedGradNormSq G μ ω u x) +
        ∑' x : V, μ x * W x * (u x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, weightedGraphH1_inner_eq_tsum hω u u]
  simp_rw [weightedGradNormSq_def]
  congr 1
  exact tsum_congr fun _ ↦ by ring

/-- For every `u : WeightedGraphH1`, `x ↦ μ x * weightedGradNormSq G μ ω u x` is summable. -/
theorem weightedGraphH1_summable_weightedGradNormSq {G : SimpleGraph V} [G.LocallyFinite]
    {μ : V → ℝ} {hμ : ∀ x : V, 0 < μ x} {ω : V → V → ℝ} {W : V → ℝ} {hW : ∀ x : V, 0 < W x}
    (hω : ∀ x y : V, G.Adj x y → 0 ≤ ω x y)
    (u : WeightedGraphH1 G μ hμ ω W hW) :
    Summable (fun x : V ↦ μ x * weightedGradNormSq G μ ω u x) := by
  have hinner := (lp.summable_inner (𝕜 := ℝ) u.toSub.1 u.toSub.1).comp_injective Sum.inl_injective
  have hprod : Summable fun p : V × V ↦ u.toSub.1 (Sum.inl p) * u.toSub.1 (Sum.inl p) :=
    hinner.congr fun p ↦ by rw [Function.comp_apply, RCLike.inner_apply, conj_trivial]
  have hnn : 0 ≤ fun p : V × V ↦ u.toSub.1 (Sum.inl p) * u.toSub.1 (Sum.inl p) :=
    fun p ↦ mul_self_nonneg _
  have hsum := ((summable_prod_of_nonneg hnn).mp hprod).2
  refine hsum.congr fun x ↦ ?_
  rw [weightedGradNormSq_def]
  exact tsum_inl_slice_eq_weightedGradInner hω u u x

/-- The gradient energy `∑' x, μ x * weightedGradNormSq G μ ω u x` is bounded by `‖u‖^2`. -/
theorem weightedGraphH1_tsum_weightedGradNormSq_le {G : SimpleGraph V} [G.LocallyFinite]
    {μ : V → ℝ} {hμ : ∀ x : V, 0 < μ x} {ω : V → V → ℝ} {W : V → ℝ} {hW : ∀ x : V, 0 < W x}
    (hω : ∀ x y : V, G.Adj x y → 0 ≤ ω x y)
    (u : WeightedGraphH1 G μ hμ ω W hW) :
    ∑' x : V, μ x * weightedGradNormSq G μ ω u x ≤ ‖u‖ ^ 2 := by
  rw [weightedGraphH1_norm_sq_eq_tsum hω u]
  exact le_add_of_nonneg_right
    (tsum_nonneg fun x ↦ mul_nonneg (mul_pos (hμ x) (hW x)).le (sq_nonneg _))

/-- Construct an element of `WeightedGraphH1` from a function `u : V → ℝ` with finite gradient
and potential energies. -/
noncomputable def weightedGraphH1OfFun (G : SimpleGraph V) [G.LocallyFinite] (μ : V → ℝ)
    (hμ : ∀ x : V, 0 < μ x) {ω : V → V → ℝ} (hω : ∀ x y : V, G.Adj x y → 0 ≤ ω x y)
    (W : V → ℝ) (hW : ∀ x : V, 0 < W x) (u : V → ℝ)
    (hgrad : Summable (fun x : V ↦ μ x * weightedGradNormSq G μ ω u x))
    (hpot : Summable (fun x : V ↦ μ x * W x * (u x) ^ 2)) :
    WeightedGraphH1 G μ hμ ω W hW := by
  classical
  let f : (V × V) ⊕ V → ℝ := Sum.elim
    (fun p : V × V ↦ if G.Adj p.1 p.2 then Real.sqrt (ω p.1 p.2 / 2) * (u p.2 - u p.1) else 0)
    (fun x : V ↦ Real.sqrt (μ x * W x) * u x)
  have hf_mem : Memℓp f 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have h2 : (2 : ENNReal).toReal = (2 : ℕ) := by norm_num
    simp only [h2, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
    refine Summable.sum (fun i ↦ (f i) ^ 2) ?_ ?_
    · change Summable fun p : V × V ↦ (f (Sum.inl p)) ^ 2
      have hnn : 0 ≤ fun p : V × V ↦ (f (Sum.inl p)) ^ 2 := fun _ ↦ sq_nonneg _
      rw [summable_prod_of_nonneg hnn]
      refine ⟨fun x ↦ summable_of_ne_finset_zero (s := G.neighborFinset x) fun y hy ↦ ?_, ?_⟩
      · have hnot : ¬ G.Adj x y := fun hadj ↦ hy ((G.mem_neighborFinset x y).mpr hadj)
        simp [f, hnot]
      · refine hgrad.congr fun x ↦ ?_
        rw [tsum_eq_sum (s := G.neighborFinset x)]
        · rw [weightedGradNormSq_def, weightedGradInner_def, ← mul_assoc]
          have hne : μ x ≠ 0 := (hμ x).ne'
          have hmul : μ x * (1 / (2 * μ x)) = 1 / 2 := by field_simp [hne]
          rw [hmul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          have hadj : G.Adj x y := (G.mem_neighborFinset x y).mp hy
          simp only [f, Sum.elim_inl]
          split_ifs
          rw [mul_pow, Real.sq_sqrt (div_nonneg (hω x y hadj) zero_le_two)]; ring
        · intro y hy
          have hnot : ¬ G.Adj x y := fun hadj ↦ hy ((G.mem_neighborFinset x y).mpr hadj)
          simp [f, hnot]
    · refine hpot.congr fun x ↦ ?_
      simp only [Function.comp_def, f, Sum.elim_inr, mul_pow,
        Real.sq_sqrt (mul_pos (hμ x) (hW x)).le, mul_assoc]
  refine ⟨⟨⟨f, hf_mem⟩, ⟨fun x y hadj ↦ ?_, fun x y hnot ↦ ?_⟩⟩⟩
  · have hxpos : Real.sqrt (μ x * W x) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (hμ x) (hW x))).ne'
    have hypos : Real.sqrt (μ y * W y) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (hμ y) (hW y))).ne'
    simp [f, hadj, mul_div_cancel_left₀ _ hxpos, mul_div_cancel_left₀ _ hypos]
  · simp [f, hnot]

@[simp, grind =]
lemma weightedGraphH1OfFun_apply (G : SimpleGraph V) [G.LocallyFinite] (μ : V → ℝ)
    (hμ : ∀ x : V, 0 < μ x) {ω : V → V → ℝ} (hω : ∀ x y : V, G.Adj x y → 0 ≤ ω x y)
    (W : V → ℝ) (hW : ∀ x : V, 0 < W x) (u : V → ℝ)
    (hgrad : Summable (fun x : V ↦ μ x * weightedGradNormSq G μ ω u x))
    (hpot : Summable (fun x : V ↦ μ x * W x * (u x) ^ 2)) (x : V) :
    weightedGraphH1OfFun G μ hμ hω W hW u hgrad hpot x = u x := by
  classical
  change (Real.sqrt (μ x * W x) * u x) / Real.sqrt (μ x * W x) = u x
  exact mul_div_cancel_left₀ (u x) (sqrt_mu_mul_W_pos hμ hW x).ne'

/-- Canonical embedding of finitely supported functions `V →₀ ℝ` into `WeightedGraphH1`. -/
noncomputable def weightedGraphH1OfFinsupp (G : SimpleGraph V) [G.LocallyFinite] (μ : V → ℝ)
    (hμ : ∀ x : V, 0 < μ x) (ω : V → V → ℝ) (W : V → ℝ) (hW : ∀ x : V, 0 < W x)
    (φ : V →₀ ℝ) : WeightedGraphH1 G μ hμ ω W hW := by
  classical
  let f : (V × V) ⊕ V → ℝ := Sum.elim
    (fun p : V × V ↦ if G.Adj p.1 p.2 then Real.sqrt (ω p.1 p.2 / 2) * (φ p.2 - φ p.1) else 0)
    (fun x : V ↦ Real.sqrt (μ x * W x) * φ x)
  let S : Finset V := φ.support ∪ φ.support.biUnion fun x ↦ G.neighborFinset x
  let T : Set ((V × V) ⊕ V) :=
    (Sum.inl '' ((S ×ˢ S : Finset (V × V)) : Set (V × V))) ∪
      (Sum.inr '' (φ.support : Set V))
  have hT_fin : T.Finite :=
    ((S ×ˢ S).finite_toSet.image Sum.inl).union (φ.support.finite_toSet.image Sum.inr)
  have hf_mem : Memℓp f 2 := by
    refine (Memℓp.of_exponent_ge ?_ zero_le)
    rw [memℓp_zero_iff]
    refine hT_fin.subset fun i hi ↦ ?_
    rw [Set.mem_ofPred_eq] at hi
    rcases i with ⟨x, y⟩ | x
    · refine Set.mem_union_left _ (Set.mem_image_of_mem _ ?_)
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, S, Finset.mem_union,
        Finset.mem_biUnion, G.mem_neighborFinset]
      by_cases hadj : G.Adj x y
      · have hne : φ y - φ x ≠ 0 := fun h0 ↦ hi (by simp [f, hadj, h0])
        by_cases hfx : φ x = 0
        · have hfy : φ y ≠ 0 := fun hy0 ↦ hne (by simp [hfx, hy0])
          have hys : y ∈ φ.support := Finsupp.mem_support_iff.mpr hfy
          exact ⟨Or.inr ⟨y, hys, hadj.symm⟩, Or.inl hys⟩
        · have hxs : x ∈ φ.support := Finsupp.mem_support_iff.mpr hfx
          exact ⟨Or.inl hxs, Or.inr ⟨x, hxs, hadj⟩⟩
      · exact False.elim (hi (by simp [f, hadj]))
    · refine Set.mem_union_right _ (Set.mem_image_of_mem _ ?_)
      exact Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr fun h0 ↦ hi (by simp [f, h0]))
  refine ⟨⟨⟨f, hf_mem⟩, ⟨fun x y hadj ↦ ?_, fun x y hnot ↦ ?_⟩⟩⟩
  · have hxpos : Real.sqrt (μ x * W x) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (hμ x) (hW x))).ne'
    have hypos : Real.sqrt (μ y * W y) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (hμ y) (hW y))).ne'
    simp [f, hadj, mul_div_cancel_left₀ _ hxpos, mul_div_cancel_left₀ _ hypos]
  · simp [f, hnot]

@[simp, grind =]
lemma weightedGraphH1OfFinsupp_apply (G : SimpleGraph V) [G.LocallyFinite] (μ : V → ℝ)
    (hμ : ∀ x : V, 0 < μ x) (ω : V → V → ℝ) (W : V → ℝ) (hW : ∀ x : V, 0 < W x)
    (φ : V →₀ ℝ) (x : V) :
    weightedGraphH1OfFinsupp G μ hμ ω W hW φ x = φ x := by
  classical
  change (Real.sqrt (μ x * W x) * φ x) / Real.sqrt (μ x * W x) = φ x
  exact mul_div_cancel_left₀ (φ x) (sqrt_mu_mul_W_pos hμ hW x).ne'

/-- When `V` is infinite and `G` is locally finite, `WeightedGraphH1` is infinite-dimensional. -/
theorem not_finiteDimensional_weightedGraphH1 {G : SimpleGraph V} {μ : V → ℝ}
    {hμ : ∀ x : V, 0 < μ x} {ω : V → V → ℝ} {W : V → ℝ} {hW : ∀ x : V, 0 < W x}
    [Infinite V] [G.LocallyFinite] :
    ¬ FiniteDimensional ℝ (WeightedGraphH1 G μ hμ ω W hW) := by
  intro hfin
  classical
  let δ : V → WeightedGraphH1 G μ hμ ω W hW :=
    fun x ↦ weightedGraphH1OfFinsupp G μ hμ ω W hW (Finsupp.single x 1)
  have hlin : LinearIndependent ℝ δ := by
    refine linearIndependent_iff'.mpr fun s g hsum i hi ↦ ?_
    have heval := congrArg (fun u : WeightedGraphH1 G μ hμ ω W hW ↦ u i) hsum
    have hsum_eval : ∀ (t : Finset V) (c : V → ℝ) (z : V),
        (∑ j ∈ t, c j • δ j) z = ∑ j ∈ t, c j * δ j z := by
      intro t c z
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, weightedGraphH1_apply_add,
          weightedGraphH1_apply_smul, ih]
    rw [hsum_eval s g i, weightedGraphH1_apply_zero] at heval
    have hsingle : ∀ j ∈ s, g j * δ j i = if j = i then g i else 0 := fun j _ ↦ by
      simp only [δ, weightedGraphH1OfFinsupp_apply, Finsupp.single_apply]
      split_ifs with hji
      · subst hji; ring
      · ring
    rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' s i] at heval
    simpa [hi] using heval
  have hfinV : Finite V := hlin.finite
  exact not_finite V

end InnerAndNormFormulas

end WeightedH1Space

section WeightedH1ZeroSpace

variable {V : Type*}

/-- Closed linear subspace of `WeightedGraphH1` consisting of functions vanishing outside `Ω`. -/
noncomputable def weightedGraphH1ZeroSub (G : SimpleGraph V) (μ : V → ℝ)
    (hμ : ∀ x : V, 0 < μ x) (ω : V → V → ℝ) (W : V → ℝ) (hW : ∀ x : V, 0 < W x)
    (Ω : Set V) : Submodule ℝ (WeightedGraphH1 G μ hμ ω W hW) where
  carrier := {u | ∀ x ∉ Ω, u x = 0}
  zero_mem' x _ := weightedGraphH1_apply_zero x
  add_mem' {u v} hu hv x hx := by simp [hu x hx, hv x hx]
  smul_mem' c {u} hu x hx := by simp [hu x hx]

lemma mem_weightedGraphH1ZeroSub_iff {G : SimpleGraph V} {μ : V → ℝ} {hμ : ∀ x : V, 0 < μ x}
    {ω : V → V → ℝ} {W : V → ℝ} {hW : ∀ x : V, 0 < W x} {Ω : Set V}
    {u : WeightedGraphH1 G μ hμ ω W hW} :
    u ∈ weightedGraphH1ZeroSub G μ hμ ω W hW Ω ↔ ∀ x ∉ Ω, u x = 0 := Iff.rfl

/-- `weightedGraphH1ZeroSub` is a closed subspace of `WeightedGraphH1`. -/
theorem isClosed_weightedGraphH1ZeroSub (G : SimpleGraph V) (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x)
    (ω : V → V → ℝ) (W : V → ℝ) (hW : ∀ x : V, 0 < W x) (Ω : Set V) :
    IsClosed (weightedGraphH1ZeroSub G μ hμ ω W hW Ω : Set (WeightedGraphH1 G μ hμ ω W hW)) := by
  have heq : (weightedGraphH1ZeroSub G μ hμ ω W hW Ω : Set (WeightedGraphH1 G μ hμ ω W hW)) =
      ⋂ x : V, ⋂ _ : x ∉ Ω, {u | weightedGraphH1EvalCLM G μ hμ ω W hW x u = 0} := by
    ext u
    simp [SetLike.mem_coe, mem_weightedGraphH1ZeroSub_iff]
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
    isClosed_eq (weightedGraphH1EvalCLM G μ hμ ω W hW x).continuous continuous_const

/-- Completeness of `weightedGraphH1ZeroSub`. -/
noncomputable instance instCompleteSpaceWeightedGraphH1ZeroSub (G : SimpleGraph V) (μ : V → ℝ)
    (hμ : ∀ x : V, 0 < μ x) (ω : V → V → ℝ) (W : V → ℝ) (hW : ∀ x : V, 0 < W x)
    (Ω : Set V) :
    CompleteSpace (weightedGraphH1ZeroSub G μ hμ ω W hW Ω) :=
  have : IsClosed (weightedGraphH1ZeroSub G μ hμ ω W hW Ω :
      Set (WeightedGraphH1 G μ hμ ω W hW)) :=
    isClosed_weightedGraphH1ZeroSub G μ hμ ω W hW Ω
  IsClosed.completeSpace_coe

/-- The zero-boundary weighted graph Sobolev Hilbert space `ℋ_{W,0}(Ω)` of functions in
`ℋ_W(V)` vanishing outside `Ω ⊆ V`. -/
structure WeightedGraphH1Zero {V : Type*} (G : SimpleGraph V) (μ : V → ℝ)
    (hμ : ∀ x : V, 0 < μ x) (ω : V → V → ℝ) (W : V → ℝ) (hW : ∀ x : V, 0 < W x)
    (Ω : Set V) where
  /-- The underlying vector in `weightedGraphH1ZeroSub`. -/
  toSub : weightedGraphH1ZeroSub G μ hμ ω W hW Ω

section WeightedH1ZeroAPI

variable {G : SimpleGraph V} {μ : V → ℝ} {hμ : ∀ x : V, 0 < μ x}
  {ω : V → V → ℝ} {W : V → ℝ} {hW : ∀ x : V, 0 < W x} {Ω : Set V}

/-- Pointwise evaluation on `WeightedGraphH1Zero`. -/
noncomputable instance instFunLikeWeightedGraphH1Zero :
    FunLike (WeightedGraphH1Zero G μ hμ ω W hW Ω) V ℝ where
  coe u x := u.toSub.1 x
  coe_injective u v h := by
    cases u; cases v
    congr 1
    exact Subtype.ext (weightedGraphH1_ext (congrFun h))

/-- Two elements of `WeightedGraphH1Zero` coincide iff they agree pointwise on all vertices. -/
@[ext]
theorem weightedGraphH1Zero_ext {u v : WeightedGraphH1Zero G μ hμ ω W hW Ω}
    (h : ∀ x : V, u x = v x) : u = v :=
  DFunLike.ext u v h

/-- Every `u : WeightedGraphH1Zero` vanishes outside `Ω`. -/
theorem WeightedGraphH1Zero.eq_zero_of_notMem (u : WeightedGraphH1Zero G μ hμ ω W hW Ω)
    {x : V} (hx : x ∉ Ω) : u x = 0 :=
  u.toSub.2 x hx

/-- Scalar multiplication on `WeightedGraphH1Zero`, inherited from `weightedGraphH1ZeroSub`. -/
noncomputable instance instSMulWeightedGraphH1Zero :
    SMul ℝ (WeightedGraphH1Zero G μ hμ ω W hW Ω) where
  smul c u := ⟨c • u.toSub⟩

/-- Real inner product on `WeightedGraphH1Zero`, inherited from `weightedGraphH1ZeroSub`. -/
noncomputable instance instInnerWeightedGraphH1Zero :
    Inner ℝ (WeightedGraphH1Zero G μ hμ ω W hW Ω) where
  inner u v := ⟪u.toSub, v.toSub⟫_ℝ

/-- Normed additive commutative group structure on `WeightedGraphH1Zero`. -/
noncomputable instance instNormedAddCommGroupWeightedGraphH1Zero :
    NormedAddCommGroup (WeightedGraphH1Zero G μ hμ ω W hW Ω) where
  zero := ⟨0⟩
  add u v := ⟨u.toSub + v.toSub⟩
  neg u := ⟨-u.toSub⟩
  sub u v := ⟨u.toSub - v.toSub⟩
  nsmul n u := ⟨n • u.toSub⟩
  zsmul n u := ⟨n • u.toSub⟩
  add_assoc u v w := by
    cases u; cases v; cases w; exact congrArg WeightedGraphH1Zero.mk (add_assoc _ _ _)
  zero_add u := by cases u; exact congrArg WeightedGraphH1Zero.mk (zero_add _)
  add_zero u := by cases u; exact congrArg WeightedGraphH1Zero.mk (add_zero _)
  nsmul_zero u := by cases u; exact congrArg WeightedGraphH1Zero.mk (zero_nsmul _)
  nsmul_succ n u := by cases u; exact congrArg WeightedGraphH1Zero.mk (succ_nsmul _ _)
  zsmul_zero' u := by cases u; exact congrArg WeightedGraphH1Zero.mk (zero_zsmul _)
  zsmul_succ' n u := by
    cases u
    refine congrArg WeightedGraphH1Zero.mk ?_
    change ((n + 1 : ℕ) : ℤ) • _ = (n : ℤ) • _ + _
    push_cast
    rw [add_zsmul, one_zsmul]
  zsmul_neg' n u := by
    cases u
    refine congrArg WeightedGraphH1Zero.mk ?_
    change Int.negSucc n • _ = -(((n + 1 : ℕ) : ℤ) • _)
    rw [negSucc_zsmul, natCast_zsmul]
  add_comm u v := by cases u; cases v; exact congrArg WeightedGraphH1Zero.mk (add_comm _ _)
  sub_eq_add_neg u v := by
    cases u; cases v; exact congrArg WeightedGraphH1Zero.mk (sub_eq_add_neg _ _)
  neg_add_cancel u := by cases u; exact congrArg WeightedGraphH1Zero.mk (neg_add_cancel _)
  norm u := ‖u.toSub‖
  dist u v := Dist.dist u.toSub v.toSub
  edist u v := EDist.edist u.toSub v.toSub
  dist_self u := _root_.dist_self u.toSub
  dist_comm u v := _root_.dist_comm u.toSub v.toSub
  dist_triangle u v w := _root_.dist_triangle u.toSub v.toSub w.toSub
  edist_dist u v := _root_.edist_dist u.toSub v.toSub
  dist_eq u v := by
    change Dist.dist u.toSub v.toSub = ‖-u.toSub + v.toSub‖
    rw [_root_.dist_comm, _root_.dist_eq_norm, sub_eq_neg_add, add_comm]
  eq_of_dist_eq_zero {u v} h := by
    cases u; cases v; exact congrArg WeightedGraphH1Zero.mk (eq_of_dist_eq_zero h)

/-- Real inner product space structure on `WeightedGraphH1Zero`. -/
noncomputable instance instInnerProductSpaceWeightedGraphH1Zero :
    InnerProductSpace ℝ (WeightedGraphH1Zero G μ hμ ω W hW Ω) where
  one_smul u := by cases u; exact congrArg WeightedGraphH1Zero.mk (one_smul ℝ _)
  mul_smul a b u := by cases u; exact congrArg WeightedGraphH1Zero.mk (mul_smul a b _)
  smul_zero a := congrArg WeightedGraphH1Zero.mk (smul_zero a)
  smul_add a u v := by cases u; cases v; exact congrArg WeightedGraphH1Zero.mk (smul_add a _ _)
  add_smul a b u := by cases u; exact congrArg WeightedGraphH1Zero.mk (add_smul a b _)
  zero_smul u := by cases u; exact congrArg WeightedGraphH1Zero.mk (zero_smul ℝ _)
  norm_smul_le a u := norm_smul_le a u.toSub
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner (𝕜 := ℝ) u.toSub
  conj_inner_symm u v := inner_conj_symm (𝕜 := ℝ) u.toSub v.toSub
  add_left u₁ u₂ v := inner_add_left u₁.toSub u₂.toSub v.toSub
  smul_left u v c := inner_smul_left u.toSub v.toSub c

@[simp, grind =]
lemma weightedGraphH1Zero_apply_zero (x : V) : (0 : WeightedGraphH1Zero G μ hμ ω W hW Ω) x = 0 :=
  weightedGraphH1_apply_zero x

@[simp, grind =]
lemma weightedGraphH1Zero_apply_add (u v : WeightedGraphH1Zero G μ hμ ω W hW Ω) (x : V) :
    (u + v) x = u x + v x :=
  weightedGraphH1_apply_add u.toSub.1 v.toSub.1 x

@[simp, grind =]
lemma weightedGraphH1Zero_apply_neg (u : WeightedGraphH1Zero G μ hμ ω W hW Ω) (x : V) :
    (-u) x = -u x :=
  weightedGraphH1_apply_neg u.toSub.1 x

@[simp, grind =]
lemma weightedGraphH1Zero_apply_sub (u v : WeightedGraphH1Zero G μ hμ ω W hW Ω) (x : V) :
    (u - v) x = u x - v x :=
  weightedGraphH1_apply_sub u.toSub.1 v.toSub.1 x

@[simp, grind =]
lemma weightedGraphH1Zero_apply_smul (c : ℝ) (u : WeightedGraphH1Zero G μ hμ ω W hW Ω) (x : V) :
    (c • u) x = c * u x :=
  weightedGraphH1_apply_smul c u.toSub.1 x

/-- Canonical linear isometry identifying `WeightedGraphH1Zero` with `weightedGraphH1ZeroSub`. -/
noncomputable def weightedGraphH1ZeroEquivSub (G : SimpleGraph V) (μ : V → ℝ)
    (hμ : ∀ x : V, 0 < μ x) (ω : V → V → ℝ) (W : V → ℝ) (hW : ∀ x : V, 0 < W x)
    (Ω : Set V) :
    WeightedGraphH1Zero G μ hμ ω W hW Ω ≃ₗᵢ[ℝ] weightedGraphH1ZeroSub G μ hμ ω W hW Ω where
  toFun := WeightedGraphH1Zero.toSub
  invFun := WeightedGraphH1Zero.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

lemma weightedGraphH1ZeroEquivSub_def (G : SimpleGraph V) (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x)
    (ω : V → V → ℝ) (W : V → ℝ) (hW : ∀ x : V, 0 < W x) (Ω : Set V)
    (u : WeightedGraphH1Zero G μ hμ ω W hW Ω) :
    weightedGraphH1ZeroEquivSub G μ hμ ω W hW Ω u = u.toSub := by rfl

@[simp, grind =]
lemma weightedGraphH1ZeroEquivSub_apply (u : WeightedGraphH1Zero G μ hμ ω W hW Ω) (x : V) :
    (weightedGraphH1ZeroEquivSub G μ hμ ω W hW Ω u).1 x = u x := by rfl

@[simp, grind =]
lemma weightedGraphH1ZeroEquivSub_symm_apply (ξ : weightedGraphH1ZeroSub G μ hμ ω W hW Ω)
    (x : V) :
    (weightedGraphH1ZeroEquivSub G μ hμ ω W hW Ω).symm ξ x = ξ.1 x := by rfl

/-- Completeness of `WeightedGraphH1Zero`, transferred from `weightedGraphH1ZeroSub`. -/
noncomputable instance instCompleteSpaceWeightedGraphH1Zero :
    CompleteSpace (WeightedGraphH1Zero G μ hμ ω W hW Ω) := by
  let e : WeightedGraphH1Zero G μ hμ ω W hW Ω ≃ᵤ weightedGraphH1ZeroSub G μ hμ ω W hW Ω :=
    { toEquiv := (weightedGraphH1ZeroEquivSub G μ hμ ω W hW Ω).toEquiv
      uniformContinuous_toFun :=
        (weightedGraphH1ZeroEquivSub G μ hμ ω W hW Ω).isometry.uniformContinuous
      uniformContinuous_invFun :=
        (weightedGraphH1ZeroEquivSub G μ hμ ω W hW Ω).symm.isometry.uniformContinuous }
  exact e.completeSpace_iff.mpr inferInstance

/-- Canonical linear isometry inclusion `WeightedGraphH1Zero ... Ω →ₗᵢ[ℝ] WeightedGraphH1 ...`. -/
noncomputable def weightedGraphH1ZeroIncl (G : SimpleGraph V) (μ : V → ℝ)
    (hμ : ∀ x : V, 0 < μ x) (ω : V → V → ℝ) (W : V → ℝ) (hW : ∀ x : V, 0 < W x)
    (Ω : Set V) :
    WeightedGraphH1Zero G μ hμ ω W hW Ω →ₗᵢ[ℝ] WeightedGraphH1 G μ hμ ω W hW where
  toFun u := u.toSub.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

lemma weightedGraphH1ZeroIncl_def (u : WeightedGraphH1Zero G μ hμ ω W hW Ω) :
    weightedGraphH1ZeroIncl G μ hμ ω W hW Ω u = u.toSub.1 := by rfl

@[simp, grind =]
lemma weightedGraphH1ZeroIncl_apply (u : WeightedGraphH1Zero G μ hμ ω W hW Ω) (x : V) :
    weightedGraphH1ZeroIncl G μ hμ ω W hW Ω u x = u x := by rfl

lemma norm_weightedGraphH1ZeroIncl (u : WeightedGraphH1Zero G μ hμ ω W hW Ω) :
    ‖weightedGraphH1ZeroIncl G μ hμ ω W hW Ω u‖ = ‖u‖ := by rfl

lemma inner_weightedGraphH1ZeroIncl (u v : WeightedGraphH1Zero G μ hμ ω W hW Ω) :
    ⟪weightedGraphH1ZeroIncl G μ hμ ω W hW Ω u,
      weightedGraphH1ZeroIncl G μ hμ ω W hW Ω v⟫_ℝ = ⟪u, v⟫_ℝ := by rfl

end WeightedH1ZeroAPI

section FiniteDomain

/-- Finite-domain inner product formula on `WeightedGraphH1Zero`:
`⟪u, v⟫_ℝ = ∑_{x ∈ \overline{Ω}} μ x * ⟨∇u, ∇v⟩(x) + ∑_{x ∈ Ω} μ x * W x * u x * v x`. -/
theorem weightedGraphH1Zero_inner_eq_sum {G : SimpleGraph V} [G.LocallyFinite]
    {μ : V → ℝ} {hμ : ∀ x : V, 0 < μ x} {ω : V → V → ℝ} {W : V → ℝ} {hW : ∀ x : V, 0 < W x}
    (hω : ∀ x y : V, G.Adj x y → 0 ≤ ω x y) {Ω : Set V} (hΩ : Ω.Finite)
    (u v : WeightedGraphH1Zero G μ hμ ω W hW Ω) :
    ⟪u, v⟫_ℝ =
      (∑ x ∈ (finite_vertexClosure (G := G) hΩ).toFinset,
          μ x * weightedGradInner G μ ω u v x) +
        ∑ x ∈ hΩ.toFinset, μ x * W x * u x * v x := by
  rw [← inner_weightedGraphH1ZeroIncl u v, weightedGraphH1_inner_eq_tsum hω]
  have h1 :
      ∑' x : V, μ x * weightedGradInner G μ ω (weightedGraphH1ZeroIncl G μ hμ ω W hW Ω u)
        (weightedGraphH1ZeroIncl G μ hμ ω W hW Ω v) x =
      ∑ x ∈ (finite_vertexClosure (G := G) hΩ).toFinset,
        μ x * weightedGradInner G μ ω u v x := by
    have hv : ∀ z ∉ Ω, (weightedGraphH1ZeroIncl G μ hμ ω W hW Ω v : V → ℝ) z = 0 :=
      fun z hz ↦ v.eq_zero_of_notMem hz
    rw [tsum_eq_sum (s := (finite_vertexClosure (G := G) hΩ).toFinset)]
    · exact Finset.sum_congr rfl fun _ _ ↦ rfl
    · intro x hx
      have hx' : x ∉ vertexClosure G Ω := fun hmem ↦
        hx ((finite_vertexClosure (G := G) hΩ).mem_toFinset.mpr hmem)
      rw [weightedGradInner_eq_zero_of_eq_zero_outside G hv hx', mul_zero]
  have h2 :
      ∑' x : V, μ x * W x * (weightedGraphH1ZeroIncl G μ hμ ω W hW Ω u x) *
        (weightedGraphH1ZeroIncl G μ hμ ω W hW Ω v x) =
      ∑ x ∈ hΩ.toFinset, μ x * W x * u x * v x := by
    rw [tsum_eq_sum (s := hΩ.toFinset)]
    · exact Finset.sum_congr rfl fun _ _ ↦ rfl
    · intro x hx
      have hx' : x ∉ Ω := fun hmem ↦ hx (hΩ.mem_toFinset.mpr hmem)
      rw [weightedGraphH1ZeroIncl_apply, u.eq_zero_of_notMem hx', mul_zero, zero_mul]
  rw [h1, h2]

/-- Finite-domain squared norm formula on `WeightedGraphH1Zero`:
`‖u‖^2 = ∑_{x ∈ \overline{Ω}} μ x * |∇u(x)|^2 + ∑_{x ∈ Ω} μ x * W x * (u x)^2`. -/
theorem weightedGraphH1Zero_norm_sq_eq_sum {G : SimpleGraph V} [G.LocallyFinite]
    {μ : V → ℝ} {hμ : ∀ x : V, 0 < μ x} {ω : V → V → ℝ} {W : V → ℝ} {hW : ∀ x : V, 0 < W x}
    (hω : ∀ x y : V, G.Adj x y → 0 ≤ ω x y) {Ω : Set V} (hΩ : Ω.Finite)
    (u : WeightedGraphH1Zero G μ hμ ω W hW Ω) :
    ‖u‖ ^ 2 =
      (∑ x ∈ (finite_vertexClosure (G := G) hΩ).toFinset,
          μ x * weightedGradNormSq G μ ω u x) +
        ∑ x ∈ hΩ.toFinset, μ x * W x * (u x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, weightedGraphH1Zero_inner_eq_sum hω hΩ u u]
  simp_rw [weightedGradNormSq_def]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Construct an element of `WeightedGraphH1Zero` from any function `u : V → ℝ` vanishing outside a
finite set `Ω`. -/
noncomputable def weightedGraphH1ZeroOfFun (G : SimpleGraph V) [G.LocallyFinite] (μ : V → ℝ)
    (hμ : ∀ x : V, 0 < μ x) (ω : V → V → ℝ) (W : V → ℝ) (hW : ∀ x : V, 0 < W x)
    {Ω : Set V} (hΩ : Ω.Finite) (u : V → ℝ) (hu : ∀ x ∉ Ω, u x = 0) :
    WeightedGraphH1Zero G μ hμ ω W hW Ω :=
  let φ : V →₀ ℝ := Finsupp.onFinset hΩ.toFinset u fun x hx ↦
    hΩ.mem_toFinset.mpr (by_contra fun hnot ↦ hx (hu x hnot))
  ⟨⟨weightedGraphH1OfFinsupp G μ hμ ω W hW φ, fun x hx ↦ by
    rw [weightedGraphH1OfFinsupp_apply]
    exact hu x hx⟩⟩

@[simp, grind =]
lemma weightedGraphH1ZeroOfFun_apply (G : SimpleGraph V) [G.LocallyFinite] (μ : V → ℝ)
    (hμ : ∀ x : V, 0 < μ x) (ω : V → V → ℝ) (W : V → ℝ) (hW : ∀ x : V, 0 < W x)
    {Ω : Set V} (hΩ : Ω.Finite) (u : V → ℝ) (hu : ∀ x ∉ Ω, u x = 0) (x : V) :
    weightedGraphH1ZeroOfFun G μ hμ ω W hW hΩ u hu x = u x :=
  weightedGraphH1OfFinsupp_apply G μ hμ ω W hW _ x

/-- When `Ω` is finite, `WeightedGraphH1Zero ... Ω` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_weightedGraphH1Zero {G : SimpleGraph V} {μ : V → ℝ}
    {hμ : ∀ x : V, 0 < μ x} {ω : V → V → ℝ} {W : V → ℝ} {hW : ∀ x : V, 0 < W x}
    {Ω : Set V} (hΩ : Ω.Finite) :
    FiniteDimensional ℝ (WeightedGraphH1Zero G μ hμ ω W hW Ω) := by
  let _ : Fintype hΩ.toFinset := Finset.fintypeCoeSort hΩ.toFinset
  let restrict : WeightedGraphH1Zero G μ hμ ω W hW Ω →ₗ[ℝ] (hΩ.toFinset → ℝ) :=
    { toFun := fun u x ↦ u x.1
      map_add' := fun u v ↦ funext fun x ↦ weightedGraphH1Zero_apply_add u v x.1
      map_smul' := fun c u ↦ funext fun x ↦ weightedGraphH1Zero_apply_smul c u x.1 }
  refine Module.Finite.of_injective restrict fun u v h ↦ weightedGraphH1Zero_ext fun x ↦ ?_
  by_cases hx : x ∈ Ω
  · exact congrFun h ⟨x, hΩ.mem_toFinset.mpr hx⟩
  · rw [u.eq_zero_of_notMem hx, v.eq_zero_of_notMem hx]

end FiniteDomain

end WeightedH1ZeroSpace

end PaperLib.SimpleGraph
