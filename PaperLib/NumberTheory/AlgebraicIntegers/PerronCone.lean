module

public import PaperLib.NumberTheory.AlgebraicIntegers.PerronSpace
public import TauCeti.Geometry.Convex.Cone.LatticePoints

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Rational Perron Cone, Gordan's Lemma, and the Slim Cone Lemma

This module constructs under standard Lean axioms the rational polyhedral subcone
`NumberField.perronRationalCone hβ`, the Perron semigroup `NumberField.perronSemigroup hβ`,
Gordan's finite-generation theorem, and the Slim Cone absorption lemma on top of
`PaperLib.NumberTheory.AlgebraicIntegers.PerronSpace`:

1. **Rational polyhedral subcone (`NumberField.perronRationalCone`)**: covers the compact image of
   `NumberField.perronClosedSlice β` under `v ↦ β⁻¹ • ((1 ⊗ₜ ⟨β, _⟩) * v)` by finitely many
   rational simplices via `NumberField.denseRange_embedQ` and
   `NumberField.exists_pos_nat_smul_mem_range_embedO`, yielding
   `NumberField.perronConeGens hβ : Finset (𝓞 ℚ⟮β⟯)` such that
   `NumberField.perronRationalCone hβ ≤ NumberField.perronOpenCone β`,
   `(1 ⊗ₜ ⟨β, _⟩) * NumberField.perronClosedCone β ⊆ NumberField.perronRationalCone hβ`, and
   `NumberField.perronEigenvector hβ.isAlgebraic ∈ interior (NumberField.perronRationalCone hβ)`.
2. **Perron semigroup & Gordan's lemma**: defines
   `NumberField.perronSemigroup hβ : AddSubsemigroup (𝓞 ℚ⟮β⟯)` as
   `{u | u ≠ 0 ∧ NumberField.embedO β u ∈ KR_β}`, identifies it with nonzero lattice points via
   `PointedCone.latticePoints`, proves closure under `NumberField.perronAlgInt hβ.isIntegral` and
   exact division by `2`, and proves finite generation
   (`NumberField.exists_finset_closure_perronSemigroup` and
   `NumberField.fg_latticePoints_perronRationalCone`) via a compact zonotope bound and
   `NumberField.Embeddings.finite_of_norm_le`.
3. **Slim Cone Lemma & concrete witnesses**: proves
   `NumberField.exists_nat_pow_mul_mem_add_perronSemigroup`, using
   `NumberField.exists_pos_bound_perronConjPi` and
   `NumberField.perronEigenvector_mem_interior_perronRationalCone` to show
   `(NumberField.perronAlgInt hβ.isIntegral) ^ n * t ∈ s + NumberField.perronSemigroup hβ` for all
   sufficiently large `n`, alongside degree-`1` (`2`) and degree-`2` (`1 + √2`) witnesses.

## Main declarations

* `NumberField.exists_perronConeGens`, `NumberField.perronConeGens`,
  `NumberField.perronConeGens_nonempty`,
  `NumberField.embedO_mem_perronOpenConeSet_of_mem_perronConeGens`,
  `NumberField.ne_zero_of_mem_perronConeGens`, `NumberField.perronRationalCone`,
  `NumberField.perronRationalCone_def`, `NumberField.perronRationalCone_le_perronOpenCone`,
  `NumberField.mul_gen_mem_perronRationalCone`,
  `NumberField.perronEigenvector_mem_interior_perronRationalCone`.
* `NumberField.perronSemigroup`, `NumberField.mem_perronSemigroup_iff`,
  `NumberField.embedO_mem_perronOpenConeSet_of_mem_perronSemigroup`,
  `NumberField.pos_of_mem_perronSemigroup`,
  `NumberField.mem_perronSemigroup_iff_ne_zero_and_mem_latticePoints`,
  `NumberField.perronConeGens_subset_perronSemigroup`,
  `NumberField.perronSemigroup_mul_perronAlgInt`, `NumberField.perronSemigroup_pow_mul`,
  `NumberField.perronAlgInt_mem_perronSemigroup`, `NumberField.mem_perronSemigroup_of_two_mul`,
  `NumberField.exists_finset_closure_perronSemigroup`,
  `NumberField.fg_latticePoints_perronRationalCone`,
  `NumberField.exists_nat_pow_mul_mem_add_perronSemigroup`.
* `NumberField.perronAlgInt_two_mem_perronSemigroup`,
  `NumberField.perronAlgInt_one_add_sqrt_two_mem_perronSemigroup`.

`\label{sec:perron-cone}`; Lind, *Ergodic Theory Dynam. Systems* 4 (1984, 283–300; Lind–Marcus,
*An Introduction to Symbolic Dynamics and Coding*, 2nd ed., Cambridge Univ. Press, 2021, §11.1):
- `\label{prop:perron-cone-rational}`: `NumberField.exists_perronConeGens`,
  `NumberField.perronConeGens`, `NumberField.perronConeGens_nonempty`,
  `NumberField.embedO_mem_perronOpenConeSet_of_mem_perronConeGens`,
  `NumberField.ne_zero_of_mem_perronConeGens`, `NumberField.perronRationalCone`,
  `NumberField.perronRationalCone_def`, `NumberField.perronRationalCone_le_perronOpenCone`,
  `NumberField.mul_gen_mem_perronRationalCone`,
  `NumberField.perronEigenvector_mem_interior_perronRationalCone`.
- `\label{prop:perron-cone-semigroup-gordan}`: `NumberField.perronSemigroup`,
  `NumberField.mem_perronSemigroup_iff`,
  `NumberField.embedO_mem_perronOpenConeSet_of_mem_perronSemigroup`,
  `NumberField.pos_of_mem_perronSemigroup`,
  `NumberField.mem_perronSemigroup_iff_ne_zero_and_mem_latticePoints`,
  `NumberField.perronConeGens_subset_perronSemigroup`,
  `NumberField.perronSemigroup_mul_perronAlgInt`, `NumberField.perronSemigroup_pow_mul`,
  `NumberField.perronAlgInt_mem_perronSemigroup`, `NumberField.mem_perronSemigroup_of_two_mul`,
  `NumberField.exists_finset_closure_perronSemigroup`,
  `NumberField.fg_latticePoints_perronRationalCone`.
- `\label{thm:perron-cone-slim}`: `NumberField.exists_nat_pow_mul_mem_add_perronSemigroup`,
  `NumberField.perronAlgInt_two_mem_perronSemigroup`,
  `NumberField.perronAlgInt_one_add_sqrt_two_mem_perronSemigroup`.
-/

@[expose] public section

open scoped BigOperators TensorProduct Pointwise Topology NumberField
open Polynomial Module

namespace NumberField

/-! ### Rational Polyhedral Subcone `KR_β` -/

section RationalCone

private lemma barycentric_simplex_basis {E : Type*} [AddCommGroup E] [Module ℝ E]
    (m : ℕ) (b : Basis (Fin m) ℝ E) :
    ∃ (w : Fin (m + 1) → E) (c : E → Fin (m + 1) → ℝ),
      (∀ z : E, ∑ i : Fin (m + 1), c z i = 1) ∧
      (∑ i : Fin (m + 1), w i = 0) ∧
      (∀ z : E, ∑ i : Fin (m + 1), c z i • w i = z) := by
  let w : Fin (m + 1) → E :=
    Fin.cases (-∑ j : Fin m, b j) (fun j ↦ ((m + 1 : ℝ) • b j) - ∑ l : Fin m, b l)
  let c : E → Fin (m + 1) → ℝ := fun z ↦
    Fin.cases ((1 - ∑ j : Fin m, b.repr z j) / (m + 1 : ℝ))
      (fun j ↦ (1 + b.repr z j) / (m + 1 : ℝ))
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hm_ne : (m + 1 : ℝ) ≠ 0 := hm_pos.ne'
  refine ⟨w, c, ?_, ?_, ?_⟩
  · intro z
    rw [Fin.sum_univ_succ]
    simp only [c, Fin.cases_zero, Fin.cases_succ, ← Finset.sum_div, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, ← add_div]
    rw [div_eq_one_iff_eq hm_ne]
    ring
  · rw [Fin.sum_univ_succ]
    simp only [w, Fin.cases_zero, Fin.cases_succ, Finset.sum_sub_distrib, ← Finset.smul_sum,
      Finset.sum_const, Finset.card_fin]
    have hsm : ((m + 1 : ℝ) • ∑ j : Fin m, b j) - (m : ℝ) • ∑ j : Fin m, b j =
        ∑ j : Fin m, b j := by
      rw [← sub_smul, add_sub_cancel_left, one_smul]
    rw [← Nat.cast_smul_eq_nsmul ℝ, hsm]
    exact neg_add_cancel _
  · intro z
    rw [Fin.sum_univ_succ]
    simp only [c, w, Fin.cases_zero, Fin.cases_succ, smul_neg, smul_sub, smul_smul,
      Finset.sum_sub_distrib]
    have hdiv : ∀ j : Fin m, (1 + b.repr z j) / (m + 1 : ℝ) * (m + 1 : ℝ) = 1 + b.repr z j :=
      fun j ↦ div_mul_cancel₀ _ hm_ne
    have hcomb : -(((1 - ∑ j : Fin m, b.repr z j) / (m + 1 : ℝ)) • ∑ l : Fin m, b l) -
        ∑ j : Fin m, ((1 + b.repr z j) / (m + 1 : ℝ)) • ∑ l : Fin m, b l =
        -∑ l : Fin m, b l := by
      rw [← Finset.sum_smul, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_one, sub_eq_add_neg, ← neg_smul, ← neg_smul, ← add_smul,
        ← neg_add]
      have hcoeff : ((1 - ∑ j : Fin m, b.repr z j) / (m + 1 : ℝ) +
          ((m : ℝ) + ∑ j : Fin m, b.repr z j) / (m + 1 : ℝ)) = 1 := by
        rw [← add_div, div_eq_one_iff_eq hm_ne]
        ring
      rw [hcoeff, neg_smul, one_smul]
    calc -(((1 - ∑ j : Fin m, b.repr z j) / (m + 1 : ℝ)) • ∑ j : Fin m, b j) +
          (∑ j : Fin m, (((1 + b.repr z j) / (m + 1 : ℝ) * (m + 1 : ℝ)) • b j) -
            ∑ j : Fin m, ((1 + b.repr z j) / (m + 1 : ℝ)) • ∑ l : Fin m, b l)
        = (-(((1 - ∑ j : Fin m, b.repr z j) / (m + 1 : ℝ)) • ∑ l : Fin m, b l) -
            ∑ j : Fin m, ((1 + b.repr z j) / (m + 1 : ℝ)) • ∑ l : Fin m, b l) +
            ∑ j : Fin m, (1 + b.repr z j) • b j := by
          simp_rw [hdiv]
          abel
      _ = (-∑ l : Fin m, b l) + (∑ j : Fin m, b j + ∑ j : Fin m, b.repr z j • b j) := by
          simp_rw [add_smul, one_smul, Finset.sum_add_distrib]
          rw [hcomb]
      _ = ∑ j : Fin m, b.repr z j • b j := by rw [← add_assoc, neg_add_cancel, zero_add]
      _ = z := b.sum_repr z

private noncomputable def simplexKerProj {β : ℝ} (x : PerronSpace β)
    (hx : PerronSpace.domEval β x = 1) :
    PerronSpace β →ₗ[ℝ] LinearMap.ker (PerronSpace.domEval β).toLinearMap where
  toFun v := ⟨v - PerronSpace.domEval β v • x, by simp [hx]⟩
  map_add' u v := Subtype.ext (by simp [add_smul]; abel)
  map_smul' r v := Subtype.ext (by simp [smul_sub, smul_smul])

private lemma simplexKerProj_self {β : ℝ} (x : PerronSpace β)
    (hx : PerronSpace.domEval β x = 1) :
    simplexKerProj x hx x = 0 :=
  Subtype.ext (by simp [simplexKerProj, hx])

private noncomputable def simplexCoverMatrix {β : ℝ} {m : ℕ}
    (b : Basis (Fin m) ℝ (LinearMap.ker (PerronSpace.domEval β).toLinearMap))
    (x : PerronSpace β) (hx : PerronSpace.domEval β x = 1)
    (y : Fin (m + 1) → PerronSpace β) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i j ↦ Fin.cases 1
    (fun k ↦ b.repr (simplexKerProj x hx ((PerronSpace.domEval β (y j))⁻¹ • y j)) k) i

private lemma simplexCoverMatrix_zero {β : ℝ} {m : ℕ}
    (b : Basis (Fin m) ℝ (LinearMap.ker (PerronSpace.domEval β).toLinearMap))
    (x : PerronSpace β) (hx : PerronSpace.domEval β x = 1)
    (y : Fin (m + 1) → PerronSpace β) (j : Fin (m + 1)) :
    simplexCoverMatrix b x hx y 0 j = 1 :=
  rfl

private lemma simplexCoverMatrix_succ {β : ℝ} {m : ℕ}
    (b : Basis (Fin m) ℝ (LinearMap.ker (PerronSpace.domEval β).toLinearMap))
    (x : PerronSpace β) (hx : PerronSpace.domEval β x = 1)
    (y : Fin (m + 1) → PerronSpace β) (k : Fin m) (j : Fin (m + 1)) :
    simplexCoverMatrix b x hx y k.succ j =
      b.repr (simplexKerProj x hx ((PerronSpace.domEval β (y j))⁻¹ • y j)) k :=
  rfl

private lemma simplex_cover_matrix_det_ne_zero {β : ℝ} {m : ℕ}
    (b : Basis (Fin m) ℝ (LinearMap.ker (PerronSpace.domEval β).toLinearMap))
    (x : PerronSpace β) (hx : PerronSpace.domEval β x = 1)
    (w : Fin (m + 1) → LinearMap.ker (PerronSpace.domEval β).toLinearMap)
    (c : LinearMap.ker (PerronSpace.domEval β).toLinearMap → Fin (m + 1) → ℝ)
    (hc_sum : ∀ z, ∑ i : Fin (m + 1), c z i = 1)
    (hw_sum : ∑ i : Fin (m + 1), w i = 0)
    (hc_repr : ∀ z, ∑ i : Fin (m + 1), c z i • w i = z)
    {ε : ℝ} (hε_ne : ε ≠ 0) :
    (simplexCoverMatrix b x hx (fun i ↦ x + ε • (w i : PerronSpace β))).det ≠ 0 := by
  let H₀ := LinearMap.ker (PerronSpace.domEval β).toLinearMap
  let y₀ : Fin (m + 1) → PerronSpace β := fun i ↦ x + ε • (w i : PerronSpace β)
  have hy₀_dom : ∀ i, PerronSpace.domEval β (y₀ i) = 1 := fun i ↦ by
    have hw_ker : PerronSpace.domEval β (w i : PerronSpace β) = 0 := (w i).2
    simp [y₀, hx, hw_ker]
  have hπy : ∀ j, simplexKerProj x hx (y₀ j) = ε • w j := fun j ↦ Subtype.ext (by
    change (x + ε • (w j : PerronSpace β)) -
      PerronSpace.domEval β (x + ε • (w j : PerronSpace β)) • x = ε • (w j : PerronSpace β)
    rw [hy₀_dom j, one_smul, add_sub_cancel_left])
  have hrow_sum : ∀ (k : Fin m) (f : Fin (m + 1) → ℝ),
      (∑ j : Fin (m + 1), (ε * b.repr (w j) k) * f j) =
        ε * b.repr (∑ j : Fin (m + 1), f j • w j) k := by
    intro k f
    rw [← b.coord_apply, map_sum]
    simp_rw [map_smul, smul_eq_mul, b.coord_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hm_ne : (m + 1 : ℝ) ≠ 0 := by positivity
  have hM₀_surj : Function.Surjective (simplexCoverMatrix b x hx y₀).mulVec := by
    intro rhs
    let s : ℝ := rhs 0
    let z₀ : H₀ := ∑ k : Fin m, rhs k.succ • b k
    let v_sol : Fin (m + 1) → ℝ := fun j ↦ (s - 1) / (m + 1 : ℝ) + c (ε⁻¹ • z₀) j
    refine ⟨v_sol, ?_⟩
    ext i
    rw [Matrix.mulVec, dotProduct]
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp only [simplexCoverMatrix_zero, one_mul, v_sol, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, hc_sum]
      have hm' : (m + 1 : ℝ) * ((s - 1) / (m + 1 : ℝ)) = s - 1 := mul_div_cancel₀ _ hm_ne
      push_cast
      linarith [hm']
    · simp only [simplexCoverMatrix_succ, hy₀_dom, inv_one, one_smul, hπy, map_smul,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [hrow_sum]
      have hcomb : (∑ j : Fin (m + 1), v_sol j • w j) = ε⁻¹ • z₀ := by
        simp_rw [v_sol, add_smul, Finset.sum_add_distrib]
        have hzero : (∑ j : Fin (m + 1), ((s - 1) / (m + 1 : ℝ)) • w j) = 0 := by
          rw [← Finset.smul_sum, hw_sum, smul_zero]
        rw [hzero, zero_add, hc_repr]
      rw [hcomb, ← b.coord_apply, map_smul, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hε_ne, one_mul]
      dsimp only [z₀]
      rw [map_sum]
      simp [b.coord_apply, Basis.repr_self, Finsupp.single_apply]
  have hM₀_unit : IsUnit (simplexCoverMatrix b x hx y₀) :=
    Matrix.mulVec_surjective_iff_isUnit.mp hM₀_surj
  exact ((Matrix.isUnit_iff_isUnit_det (simplexCoverMatrix b x hx y₀)).mp hM₀_unit).ne_zero

private lemma simplex_cover_adj_mulVec_pos {β : ℝ} {m : ℕ}
    (b : Basis (Fin m) ℝ (LinearMap.ker (PerronSpace.domEval β).toLinearMap))
    (x : PerronSpace β) (hx : PerronSpace.domEval β x = 1)
    (w : Fin (m + 1) → LinearMap.ker (PerronSpace.domEval β).toLinearMap)
    (hw_sum : ∑ i : Fin (m + 1), w i = 0)
    (ε : ℝ)
    (hdet : (simplexCoverMatrix b x hx (fun i ↦ x + ε • (w i : PerronSpace β))).det ≠ 0) :
    ∀ j : Fin (m + 1),
      0 < (((simplexCoverMatrix b x hx (fun i ↦ x + ε • (w i : PerronSpace β))).det⁻¹ •
        (simplexCoverMatrix b x hx (fun i ↦ x + ε • (w i : PerronSpace β))).adjugate).mulVec
        (Fin.cases 1 (0 : Fin m → ℝ))) j := by
  let y₀ : Fin (m + 1) → PerronSpace β := fun i ↦ x + ε • (w i : PerronSpace β)
  let M₀ := simplexCoverMatrix b x hx y₀
  change ∀ j, 0 < ((M₀.det⁻¹ • M₀.adjugate).mulVec (Fin.cases 1 (0 : Fin m → ℝ))) j
  have hy₀_dom : ∀ i, PerronSpace.domEval β (y₀ i) = 1 := fun i ↦ by
    have hw_ker : PerronSpace.domEval β (w i : PerronSpace β) = 0 := (w i).2
    simp [y₀, hx, hw_ker]
  have hπy : ∀ j, simplexKerProj x hx (y₀ j) = ε • w j := fun j ↦ Subtype.ext (by
    change (x + ε • (w j : PerronSpace β)) -
      PerronSpace.domEval β (x + ε • (w j : PerronSpace β)) • x = ε • (w j : PerronSpace β)
    rw [hy₀_dom j, one_smul, add_sub_cancel_left])
  have hm_ne : (m + 1 : ℝ) ≠ 0 := by positivity
  have hmul_c : M₀.mulVec (fun _ ↦ (1 : ℝ) / (m + 1 : ℝ)) = Fin.cases 1 (0 : Fin m → ℝ) := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp only [M₀, simplexCoverMatrix_zero, one_mul, Fin.cases_zero, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      push_cast
      exact mul_div_cancel₀ 1 hm_ne
    · simp only [M₀, simplexCoverMatrix_succ, Fin.cases_succ, Pi.zero_apply, hy₀_dom,
        inv_one, one_smul, hπy, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      calc ∑ j : Fin (m + 1), ε * (b.repr (w j)) k * (1 / (m + 1 : ℝ))
          = ε * (b.coord k (∑ j : Fin (m + 1), w j)) * (1 / (m + 1 : ℝ)) := by
            rw [map_sum]
            simp only [b.coord_apply, Finset.mul_sum, Finset.sum_mul]
        _ = 0 := by rw [hw_sum, map_zero, mul_zero, zero_mul]
  have hinv_eq : (M₀.det⁻¹ • M₀.adjugate) * M₀ = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  intro j
  rw [← hmul_c, Matrix.mulVec_mulVec, hinv_eq, Matrix.one_mulVec]
  positivity

private lemma simplex_cover_matrix_inv_adj_continuousAt {β : ℝ} (hβ : IsAlgebraic ℚ β)
    [TopologicalSpace (PerronSpace β)] [IsModuleTopology ℝ (PerronSpace β)]
    {m : ℕ} (b : Basis (Fin m) ℝ (LinearMap.ker (PerronSpace.domEval β).toLinearMap))
    (x : PerronSpace β) (hx : PerronSpace.domEval β x = 1)
    (y₀ : Fin (m + 1) → PerronSpace β)
    (hy₀_ne : ∀ j, PerronSpace.domEval β (y₀ j) ≠ 0)
    (hdet₀ : (simplexCoverMatrix b x hx y₀).det ≠ 0)
    (rhs₀ : Fin (m + 1) → ℝ) :
    ContinuousAt (fun y ↦ (simplexCoverMatrix b x hx y).det) y₀ ∧
      ∀ j, ContinuousAt
        (fun y ↦ (((simplexCoverMatrix b x hx y).det⁻¹ •
          (simplexCoverMatrix b x hx y).adjugate).mulVec rhs₀) j) y₀ := by
  have _ : IsTopologicalAddGroup (PerronSpace β) :=
    IsModuleTopology.isTopologicalAddGroup ℝ (PerronSpace β)
  have _ : T2Space (PerronSpace β) :=
    (tensorPowerBasisContinuousEquiv hβ).toHomeomorph.isEmbedding.t2Space
  have _ : FiniteDimensional ℝ (PerronSpace β) :=
    (tensorPowerBasis hβ).finiteDimensional_of_finite
  have hπ_cont : Continuous (simplexKerProj x hx) :=
    IsModuleTopology.continuous_of_linearMap (simplexKerProj x hx)
  have hcoord_cont : ∀ k : Fin m, Continuous (fun z ↦ b.repr z k) := fun k ↦
    (b.coord k).continuous_of_finiteDimensional
  have hM_cont : ∀ i j, ContinuousAt (fun y ↦ simplexCoverMatrix b x hx y i j) y₀ := by
    intro i j
    cases i using Fin.cases with
    | zero => exact continuousAt_const
    | succ k =>
      have hdom_at : ContinuousAt (fun y : Fin (m + 1) → PerronSpace β ↦
          PerronSpace.domEval β (y j)) y₀ :=
        (continuous_domEval β).continuousAt.comp (continuous_apply j).continuousAt
      have hdiv_cont : ContinuousAt (fun y : Fin (m + 1) → PerronSpace β ↦
          (PerronSpace.domEval β (y j))⁻¹ • y j) y₀ :=
        (hdom_at.inv₀ (hy₀_ne j)).smul (continuous_apply j).continuousAt
      exact (hcoord_cont k).continuousAt.comp (hπ_cont.continuousAt.comp hdiv_cont)
  have hdet_cont : ContinuousAt (fun y ↦ (simplexCoverMatrix b x hx y).det) y₀ := by
    simp only [Matrix.det_apply]
    refine tendsto_finsetSum _ fun σ _ ↦ ?_
    exact (tendsto_finsetProd _ fun i _ ↦ hM_cont (σ i) i).const_smul (Equiv.Perm.sign σ)
  have hadj_cont : ∀ i j, ContinuousAt (fun y ↦ (simplexCoverMatrix b x hx y).adjugate i j) y₀ := by
    intro i j
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine tendsto_finsetSum _ fun σ _ ↦ ?_
    refine (tendsto_finsetProd _ fun r _ ↦ ?_).const_smul (Equiv.Perm.sign σ)
    by_cases hr : σ r = j
    · simp only [Matrix.updateRow_apply, hr, ↓reduceIte]
      exact continuousAt_const
    · simp only [Matrix.updateRow_apply, hr, ↓reduceIte]
      exact hM_cont (σ r) r
  refine ⟨hdet_cont, fun j ↦ ?_⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
  refine tendsto_finsetSum _ fun l _ ↦ ?_
  exact ((hdet_cont.inv₀ hdet₀).mul (hadj_cont j l)).mul continuousAt_const

private lemma simplex_cover_hull_of_coeff {β : ℝ} {m : ℕ}
    (b : Basis (Fin m) ℝ (LinearMap.ker (PerronSpace.domEval β).toLinearMap))
    (x : PerronSpace β) (hx : PerronSpace.domEval β x = 1)
    (y : Fin (m + 1) → PerronSpace β)
    (hy_pos : ∀ j, 0 < PerronSpace.domEval β (y j))
    (hdet : (simplexCoverMatrix b x hx y).det ≠ 0)
    (z : PerronSpace β) (hz1 : PerronSpace.domEval β z = 1)
    (hcoeff_pos : ∀ j, 0 < (((simplexCoverMatrix b x hx y).det⁻¹ •
      (simplexCoverMatrix b x hx y).adjugate).mulVec
      (Fin.cases 1 (fun k ↦ b.repr (simplexKerProj x hx z) k))) j) :
    z ∈ PointedCone.hull ℝ (Set.range y) := by
  let M := simplexCoverMatrix b x hx y
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := M.det⁻¹ • M.adjugate
  let rhs_z : Fin (m + 1) → ℝ := Fin.cases 1 (fun k ↦ b.repr (simplexKerProj x hx z) k)
  let coeff : Fin (m + 1) → ℝ := N.mulVec rhs_z
  have hMN : M * N = 1 := by
    dsimp only [N]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have hmul_eq : M.mulVec coeff = rhs_z := by
    dsimp only [coeff]
    rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]
  have hsum_coeff : ∑ j : Fin (m + 1), coeff j = 1 := by
    have h0 := congrFun hmul_eq 0
    simpa [M, simplexCoverMatrix_zero, rhs_z, Matrix.mulVec, dotProduct] using h0
  have hπ_sum : ∑ j : Fin (m + 1),
      coeff j • simplexKerProj x hx ((PerronSpace.domEval β (y j))⁻¹ • y j) =
      simplexKerProj x hx z := by
    apply b.repr.injective
    ext k
    have hk := congrFun hmul_eq k.succ
    simp only [M, simplexCoverMatrix_succ, rhs_z, Fin.cases_succ, Matrix.mulVec, dotProduct] at hk
    rw [← b.coord_apply, ← b.coord_apply, map_sum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hk
    rw [map_smul, smul_eq_mul, b.coord_apply, mul_comm]
  have hz_eq : z = ∑ j : Fin (m + 1), (coeff j / PerronSpace.domEval β (y j)) • y j := by
    have hval := congrArg
      (Subtype.val : LinearMap.ker (PerronSpace.domEval β).toLinearMap → PerronSpace β) hπ_sum
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, simplexKerProj,
      LinearMap.coe_mk, AddHom.coe_mk] at hval
    have hdom_y : ∀ j, PerronSpace.domEval β ((PerronSpace.domEval β (y j))⁻¹ • y j) = 1 := by
      intro j
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hy_pos j).ne']
    simp_rw [hdom_y, one_smul, hz1, one_smul, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, hsum_coeff, one_smul, smul_smul, ← div_eq_mul_inv] at hval
    exact sub_left_inj.mp hval.symm
  rw [hz_eq]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have hnn : 0 ≤ coeff j / PerronSpace.domEval β (y j) :=
    div_nonneg (hcoeff_pos j).le (hy_pos j).le
  exact (PointedCone.hull ℝ (Set.range y)).smul_mem hnn (PointedCone.subset_hull ⟨j, rfl⟩)

private lemma exists_simplex_cover_slice_point {β : ℝ} (hβ : IsAlgebraic ℚ β)
    [TopologicalSpace (PerronSpace β)] [IsModuleTopology ℝ (PerronSpace β)]
    (x : PerronSpace β) (hx : x ∈ perronSlice β) :
    ∃ (k : ℕ) (y : Fin (k + 1) → PerronSpace β) (U : Set (PerronSpace β)),
      IsOpen U ∧ x ∈ U ∧
        (∀ i, y i ∈ Set.range (embedQ β) ∧ y i ∈ perronOpenConeSet β) ∧
        ∀ z ∈ U, PerronSpace.domEval β z = 1 →
          z ∈ PointedCone.hull ℝ (Set.range y) := by
  classical
  have _ : IsTopologicalAddGroup (PerronSpace β) :=
    IsModuleTopology.isTopologicalAddGroup ℝ (PerronSpace β)
  have _ : T2Space (PerronSpace β) :=
    (tensorPowerBasisContinuousEquiv hβ).toHomeomorph.isEmbedding.t2Space
  let H₀ : Submodule ℝ (PerronSpace β) := LinearMap.ker (PerronSpace.domEval β).toLinearMap
  have _ : FiniteDimensional ℝ (PerronSpace β) :=
    (tensorPowerBasis hβ).finiteDimensional_of_finite
  let m : ℕ := Module.finrank ℝ H₀
  let b : Basis (Fin m) ℝ H₀ := Module.finBasis ℝ H₀
  obtain ⟨w, c, hc_sum, hw_sum, hc_repr⟩ := barycentric_simplex_basis m b
  have hopen : IsOpen (perronOpenConeSet β) := perronOpenConeSet_isOpen hβ
  have hε_ev : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i : Fin (m + 1),
      x + ε • (w i : PerronSpace β) ∈ perronOpenConeSet β := by
    rw [Filter.eventually_all]
    intro i
    have hcont : Continuous (fun ε : ℝ ↦ x + ε • (w i : PerronSpace β)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (hcont.continuousAt (x := (0 : ℝ))).preimage_mem_nhds (by simpa using hopen.mem_nhds hx.1)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.nhds_basis_ball.eventually_iff.mp hε_ev
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ
  let y₀ : Fin (m + 1) → PerronSpace β := fun i ↦ x + ε • (w i : PerronSpace β)
  have hy₀_open : ∀ i, y₀ i ∈ perronOpenConeSet β := fun i ↦
    hδ_ball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε_pos.le]
      exact half_lt_self hδ) i
  have hy₀_ne : ∀ i, PerronSpace.domEval β (y₀ i) ≠ 0 := fun i ↦ (hy₀_open i).1.ne'
  have hM₀_det : (simplexCoverMatrix b x hx.2 y₀).det ≠ 0 :=
    simplex_cover_matrix_det_ne_zero b x hx.2 w c hc_sum hw_sum hc_repr hε_pos.ne'
  let rhs₀ : Fin (m + 1) → ℝ := Fin.cases 1 (0 : Fin m → ℝ)
  have hN₀_pos := simplex_cover_adj_mulVec_pos b x hx.2 w hw_sum ε hM₀_det
  obtain ⟨hdet_cont, hinv_vec_cont⟩ :=
    simplex_cover_matrix_inv_adj_continuousAt hβ b x hx.2 y₀ hy₀_ne hM₀_det rhs₀
  have hy_ev : ∀ᶠ y in 𝓝 y₀,
      (∀ i, y i ∈ perronOpenConeSet β) ∧ (simplexCoverMatrix b x hx.2 y).det ≠ 0 ∧
        (∀ j, 0 < (((simplexCoverMatrix b x hx.2 y).det⁻¹ •
          (simplexCoverMatrix b x hx.2 y).adjugate).mulVec rhs₀) j) := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · rw [Filter.eventually_all]
      intro i
      exact (continuous_apply i).continuousAt.preimage_mem_nhds (hopen.mem_nhds (hy₀_open i))
    · exact hdet_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hM₀_det)
    · rw [Filter.eventually_all]
      intro j
      exact (hinv_vec_cont j).preimage_mem_nhds (isOpen_Ioi.mem_nhds (hN₀_pos j))
  obtain ⟨V, hV_sub, hV_open, hy₀_V⟩ := mem_nhds_iff.mp hy_ev
  have hpi_dense : DenseRange (fun q : Fin (m + 1) → PerronField β ↦ fun i ↦ embedQ β (q i)) :=
    DenseRange.piMap fun _ ↦ denseRange_embedQ hβ
  obtain ⟨q, hq_V⟩ := hpi_dense.exists_mem_open hV_open ⟨y₀, hy₀_V⟩
  let y : Fin (m + 1) → PerronSpace β := fun i ↦ embedQ β (q i)
  obtain ⟨hy_open, hy_det, hy_pos⟩ := hV_sub hq_V
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    (simplexCoverMatrix b x hx.2 y).det⁻¹ • (simplexCoverMatrix b x hx.2 y).adjugate
  let rhs_z : PerronSpace β → Fin (m + 1) → ℝ := fun z ↦
    Fin.cases 1 (fun k ↦ b.repr (simplexKerProj x hx.2 z) k)
  have hπ_cont : Continuous (simplexKerProj x hx.2) :=
    IsModuleTopology.continuous_of_linearMap (simplexKerProj x hx.2)
  have hcoord_cont : ∀ k : Fin m, Continuous (fun z : H₀ ↦ b.repr z k) := fun k ↦
    (b.coord k).continuous_of_finiteDimensional
  have hrhs_cont : ∀ i, Continuous (fun z ↦ rhs_z z i) := fun i ↦ by
    cases i using Fin.cases with
    | zero => exact continuous_const
    | succ k => exact (hcoord_cont k).comp hπ_cont
  have hz_cont : ∀ j, Continuous (fun z ↦ (N.mulVec (rhs_z z)) j) := fun j ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun l _ ↦ continuous_const.mul (hrhs_cont l)
  let U : Set (PerronSpace β) := ⋂ j : Fin (m + 1), {z | 0 < (N.mulVec (rhs_z z)) j}
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (hz_cont j)
  have hx_U : x ∈ U := by
    rw [Set.mem_iInter]
    intro j
    have hrhs_x : rhs_z x = rhs₀ := by
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ k => simp [rhs_z, rhs₀, simplexKerProj_self]
    simpa [y, N, hrhs_x] using hy_pos j
  refine ⟨m, y, U, hU_open, hx_U, fun i ↦ ⟨⟨q i, rfl⟩, hy_open i⟩, fun z hzU hz1 ↦ ?_⟩
  exact simplex_cover_hull_of_coeff b x hx.2 y (fun j ↦ (hy_open j).1) hy_det z hz1
    (fun j ↦ (Set.mem_iInter.mp hzU) j)

/-- Existence of a nonempty finite set of integral generators `gens ⊆ 𝓞 (PerronField β)` whose
image under `embedO β` lies in `perronOpenConeSet β` and whose `ℝ`-pointed cone captures
`(1 ⊗ₜ[ℚ] gen) * v` for all `v ∈ perronClosedCone β`. -/
theorem exists_perronConeGens {β : ℝ} (hβ : β.IsPerron) :
    ∃ gens : Finset (𝓞 (PerronField β)),
      gens.Nonempty ∧
      (∀ g ∈ gens, embedO β g ∈ perronOpenConeSet β) ∧
      ∀ v ∈ perronClosedCone β,
        (1 ⊗ₜ[ℚ] IntermediateField.AdjoinSimple.gen ℚ β) * v ∈
          PointedCone.hull ℝ (embedO β '' (gens : Set (𝓞 (PerronField β)))) := by
  classical
  let _ : TopologicalSpace (PerronSpace β) := PerronSpace.instTopologicalSpace β
  let _ : IsModuleTopology ℝ (PerronSpace β) := PerronSpace.instIsModuleTopology β
  have _ : ContinuousAdd (PerronSpace β) := IsModuleTopology.toContinuousAdd ℝ (PerronSpace β)
  have hβ_alg : IsAlgebraic ℚ β := hβ.isAlgebraic
  let T : PerronSpace β →ₗ[ℝ] PerronSpace β :=
    { toFun := fun v ↦ β⁻¹ • ((1 ⊗ₜ[ℚ] IntermediateField.AdjoinSimple.gen ℚ β) * v)
      map_add' := fun u v ↦ by rw [mul_add, smul_add]
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply]
        rw [Algebra.mul_smul_comm, smul_comm] }
  have hT_cont : Continuous T := IsModuleTopology.continuous_of_linearMap T
  let C : Set (PerronSpace β) := T '' perronClosedSlice β
  have hC_comp : IsCompact C := (perronClosedSlice_isCompact hβ_alg).image hT_cont
  have hC_sub : C ⊆ perronSlice β := by
    rintro _ ⟨v, hv, rfl⟩
    have hv0 : v ≠ 0 := by
      intro h0
      have h1 := hv.2
      simp [h0] at h1
    have hmul_open :
        (1 ⊗ₜ[ℚ] IntermediateField.AdjoinSimple.gen ℚ β) * v ∈ perronOpenConeSet β :=
      mul_gen_mem_perronOpenConeSet_of_mem_perronClosedCone hβ hv.1 hv0
    have hT_open : T v ∈ perronOpenConeSet β :=
      perronOpenConeSet_smul_mem (inv_pos.mpr hβ.pos) hmul_open
    have hT_dom : PerronSpace.domEval β (T v) = 1 := by
      change PerronSpace.domEval β
          (β⁻¹ • ((1 ⊗ₜ[ℚ] IntermediateField.AdjoinSimple.gen ℚ β) * v)) = 1
      rw [map_smul, smul_eq_mul, map_mul, PerronSpace.domEval_tmul, one_mul,
        IntermediateField.AdjoinSimple.coe_gen, hv.2, mul_one, inv_mul_cancel₀ hβ.pos.ne']
    exact ⟨hT_open, hT_dom⟩
  have hcov : ∀ x : C, ∃ (k : ℕ) (y : Fin (k + 1) → PerronSpace β) (U : Set (PerronSpace β)),
      IsOpen U ∧ (x : PerronSpace β) ∈ U ∧
        (∀ i, ∃ (m : ℕ) (u : 𝓞 (PerronField β)),
          0 < m ∧ embedO β u ∈ perronOpenConeSet β ∧ y i = (m : ℝ)⁻¹ • embedO β u) ∧
        ∀ z ∈ U, PerronSpace.domEval β z = 1 →
          z ∈ PointedCone.hull ℝ (Set.range y) := by
    intro x
    obtain ⟨k, y, U, hU_open, hx_U, hy_prop, hU_hull⟩ :=
      exists_simplex_cover_slice_point hβ_alg x.1 (hC_sub x.2)
    refine ⟨k, y, U, hU_open, hx_U, fun i ↦ ?_, hU_hull⟩
    obtain ⟨⟨q, hq⟩, hy_open⟩ := hy_prop i
    obtain ⟨m, u, hm, hmu⟩ := exists_pos_nat_smul_mem_range_embedO hβ_alg q
    rw [hq] at hmu
    have hu_open : embedO β u ∈ perronOpenConeSet β := by
      rw [← hmu]
      exact perronOpenConeSet_smul_mem (Nat.cast_pos.mpr hm) hy_open
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    refine ⟨m, u, hm, hu_open, ?_⟩
    rw [← hmu, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
  choose k y U hU_open hx_U hy_lift hU_hull using hcov
  have hC_sub_cov : C ⊆ ⋃ x : C, U x := fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hx_U ⟨z, hz⟩⟩
  obtain ⟨F, hF⟩ := hC_comp.elim_finite_subcover U hU_open hC_sub_cov
  choose m u hm_pos hu_open hy_eq using hy_lift
  let gens : Finset (𝓞 (PerronField β)) :=
    insert (perronAlgInt hβ.isIntegral)
      (F.biUnion fun x ↦ (Finset.univ : Finset (Fin (k x + 1))).image fun i ↦ u x i)
  refine ⟨gens, Finset.insert_nonempty _ _, ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg'
    · have h1_ne : (1 ⊗ₜ[ℚ] (1 : PerronField β) : PerronSpace β) ≠ 0 := by
        intro h0
        have hdom := congrArg (PerronSpace.domEval β) h0
        simp at hdom
      have hmul := mul_gen_mem_perronOpenConeSet_of_mem_perronClosedCone hβ
        (one_tmul_one_mem_perronClosedSlice β).1 h1_ne
      simpa using hmul
    · obtain ⟨x, -, hx_img⟩ := Finset.mem_biUnion.mp hg'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx_img
      exact hu_open x i
  · intro v hv
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hdom_pos : 0 < PerronSpace.domEval β v :=
        domEval_pos_of_mem_perronClosedCone hβ_alg hv hv0
      let v₁ : PerronSpace β := (PerronSpace.domEval β v)⁻¹ • v
      have hv₁_mem : v₁ ∈ perronClosedSlice β := by
        rw [mem_perronClosedSlice_iff]
        have hdom1 : PerronSpace.domEval β v₁ = 1 := by
          simp [v₁, inv_mul_cancel₀ hdom_pos.ne']
        refine ⟨hdom1, fun σ hσ ↦ ?_⟩
        have hsm := (perronClosedCone β).smul_mem (inv_nonneg.mpr hdom_pos.le) hv
        have hle := hsm.2 σ hσ
        change ‖PerronSpace.conjEval β σ v₁‖ ≤ PerronSpace.domEval β v₁ at hle
        rwa [hdom1] at hle
      have hTv_C : T v₁ ∈ C := ⟨v₁, hv₁_mem, rfl⟩
      have hTv_dom : PerronSpace.domEval β (T v₁) = 1 := (hC_sub hTv_C).2
      obtain ⟨x, hxF, hxU⟩ := Set.mem_iUnion₂.mp (hF hTv_C)
      have hhull : T v₁ ∈ PointedCone.hull ℝ (Set.range (y x)) := hU_hull x (T v₁) hxU hTv_dom
      have hle_hull : PointedCone.hull ℝ (Set.range (y x)) ≤
          PointedCone.hull ℝ (embedO β '' (gens : Set (𝓞 (PerronField β)))) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        rw [hy_eq x i]
        have hm_nn : 0 ≤ (m x i : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
        rw [show (m x i : ℝ)⁻¹ • embedO β (u x i) =
            (⟨(m x i : ℝ)⁻¹, hm_nn⟩ : {r : ℝ // 0 ≤ r}) • embedO β (u x i) from rfl]
        refine Submodule.smul_mem _ _ (PointedCone.subset_hull ⟨u x i, ?_, rfl⟩)
        exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨x, hxF, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩))
      have hTv_hull : T v₁ ∈ PointedCone.hull ℝ (embedO β '' (gens : Set (𝓞 (PerronField β)))) :=
        hle_hull hhull
      have hscale : (1 ⊗ₜ[ℚ] IntermediateField.AdjoinSimple.gen ℚ β) * v =
          (β * PerronSpace.domEval β v) • T v₁ := by
        dsimp only [T, v₁, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Algebra.mul_smul_comm, smul_smul, smul_smul]
        have hc : β * PerronSpace.domEval β v * β⁻¹ * (PerronSpace.domEval β v)⁻¹ = 1 := by
          field_simp [hβ.pos.ne', hdom_pos.ne']
        rw [hc, one_smul]
      have hc_nn : 0 ≤ β * PerronSpace.domEval β v := mul_nonneg hβ.pos.le hdom_pos.le
      rw [hscale, show (β * PerronSpace.domEval β v) • T v₁ =
          (⟨β * PerronSpace.domEval β v, hc_nn⟩ : {r : ℝ // 0 ≤ r}) • T v₁ from rfl]
      exact Submodule.smul_mem _ _ hTv_hull

/-- Finite set of nonzero integral generators of the rational polyhedral subcone
`perronRationalCone hβ`. -/
noncomputable def perronConeGens {β : ℝ} (hβ : β.IsPerron) : Finset (𝓞 (PerronField β)) :=
  Classical.choose (exists_perronConeGens hβ)

/-- `perronConeGens hβ` is nonempty. -/
theorem perronConeGens_nonempty {β : ℝ} (hβ : β.IsPerron) : (perronConeGens hβ).Nonempty :=
  (Classical.choose_spec (exists_perronConeGens hβ)).1

/-- Every generator in `perronConeGens hβ` maps into `perronOpenConeSet β`. -/
theorem embedO_mem_perronOpenConeSet_of_mem_perronConeGens {β : ℝ} (hβ : β.IsPerron)
    {g : 𝓞 (PerronField β)} (hg : g ∈ perronConeGens hβ) :
    embedO β g ∈ perronOpenConeSet β :=
  (Classical.choose_spec (exists_perronConeGens hβ)).2.1 g hg

/-- Every generator in `perronConeGens hβ` is nonzero. -/
theorem ne_zero_of_mem_perronConeGens {β : ℝ} (hβ : β.IsPerron) {g : 𝓞 (PerronField β)}
    (hg : g ∈ perronConeGens hβ) : g ≠ 0 := by
  intro h0
  have hmem := embedO_mem_perronOpenConeSet_of_mem_perronConeGens hβ hg
  simp [h0] at hmem

/-- The rational polyhedral subcone `KR_β` generated by `embedO β '' perronConeGens hβ`. -/
noncomputable def perronRationalCone {β : ℝ} (hβ : β.IsPerron) : PointedCone ℝ (PerronSpace β) :=
  PointedCone.hull ℝ (embedO β '' (perronConeGens hβ : Set (𝓞 (PerronField β))))

/-- Definitional unfolding of `perronRationalCone`. -/
lemma perronRationalCone_def {β : ℝ} (hβ : β.IsPerron) :
    perronRationalCone hβ =
      PointedCone.hull ℝ (embedO β '' (perronConeGens hβ : Set (𝓞 (PerronField β)))) :=
  rfl

/-- **Rational Cone strict containment**: `perronRationalCone hβ ≤ perronOpenCone β` (hence every
nonzero vector in `perronRationalCone hβ` belongs to `perronOpenConeSet β`). -/
theorem perronRationalCone_le_perronOpenCone {β : ℝ} (hβ : β.IsPerron) :
    perronRationalCone hβ ≤ perronOpenCone β := by
  rw [perronRationalCone_def]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g, hg, rfl⟩
  exact Or.inr (embedO_mem_perronOpenConeSet_of_mem_perronConeGens hβ hg)

/-- **Rational Cone absorption**: for every `v ∈ perronClosedCone β`,
`(1 ⊗ₜ[ℚ] gen) * v ∈ perronRationalCone hβ`. -/
theorem mul_gen_mem_perronRationalCone {β : ℝ} (hβ : β.IsPerron) {v : PerronSpace β}
    (hv : v ∈ perronClosedCone β) :
    (1 ⊗ₜ[ℚ] IntermediateField.AdjoinSimple.gen ℚ β) * v ∈ perronRationalCone hβ :=
  (Classical.choose_spec (exists_perronConeGens hβ)).2.2 v hv

/-- `perronEigenvector hβ.isAlgebraic` lies in the topological interior of
`perronRationalCone hβ`. -/
theorem perronEigenvector_mem_interior_perronRationalCone {β : ℝ} (hβ : β.IsPerron)
    [TopologicalSpace (PerronSpace β)] [IsModuleTopology ℝ (PerronSpace β)] :
    perronEigenvector hβ.isAlgebraic ∈ interior (perronRationalCone hβ : Set (PerronSpace β)) := by
  have _ : ContinuousAdd (PerronSpace β) := IsModuleTopology.toContinuousAdd ℝ (PerronSpace β)
  have hβ_alg := hβ.isAlgebraic
  let gen := IntermediateField.AdjoinSimple.gen ℚ β
  have hgen_ne : gen ≠ 0 := by
    intro h0
    have hval := congrArg (IntermediateField.val (PerronField β)) h0
    simp [gen] at hval
    linarith [hβ.one_lt]
  let e_lin : PerronSpace β ≃ₗ[ℝ] PerronSpace β :=
    { toFun := fun v ↦ β⁻¹ • ((1 ⊗ₜ[ℚ] gen) * v)
      invFun := fun v ↦ β • ((1 ⊗ₜ[ℚ] gen⁻¹) * v)
      map_add' := fun u v ↦ by rw [mul_add, smul_add]
      map_smul' := fun r v ↦ by simp only [RingHom.id_apply]; rw [Algebra.mul_smul_comm, smul_comm]
      left_inv := fun v ↦ by
        simp only [Algebra.mul_smul_comm, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, inv_mul_cancel₀ hgen_ne, smul_smul, mul_inv_cancel₀ hβ.pos.ne', one_smul]
        change (1 : PerronSpace β) * v = v; rw [one_mul]
      right_inv := fun v ↦ by
        simp only [Algebra.mul_smul_comm, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, mul_inv_cancel₀ hgen_ne, smul_smul, inv_mul_cancel₀ hβ.pos.ne', one_smul]
        change (1 : PerronSpace β) * v = v; rw [one_mul] }
  let T : PerronSpace β ≃L[ℝ] PerronSpace β :=
    { e_lin with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap e_lin.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap e_lin.symm.toLinearMap }
  have hT_open : IsOpen (T '' perronOpenConeSet β) :=
    T.toHomeomorph.isOpenMap _ (perronOpenConeSet_isOpen hβ_alg)
  have hT_sub : T '' perronOpenConeSet β ⊆ (perronRationalCone hβ : Set (PerronSpace β)) := by
    rintro _ ⟨v, hv, rfl⟩
    have hv_closed : v ∈ perronClosedCone β := perronOpenCone_le_perronClosedCone β (Or.inr hv)
    have hmul := mul_gen_mem_perronRationalCone hβ hv_closed
    change β⁻¹ • ((1 ⊗ₜ[ℚ] gen) * v) ∈ perronRationalCone hβ
    have hnn : 0 ≤ β⁻¹ := inv_nonneg.mpr hβ.pos.le
    exact (perronRationalCone hβ).smul_mem hnn hmul
  have hT_eig : T (perronEigenvector hβ_alg) = perronEigenvector hβ_alg := by
    change β⁻¹ • ((1 ⊗ₜ[ℚ] gen) * perronEigenvector hβ_alg) = perronEigenvector hβ_alg
    rw [mul_gen_perronEigenvector hβ_alg, smul_smul, inv_mul_cancel₀ hβ.pos.ne', one_smul]
  refine mem_interior.mpr ⟨T '' perronOpenConeSet β, hT_sub, hT_open, ?_⟩
  rw [← hT_eig]
  exact Set.mem_image_of_mem T (perronEigenvector_mem_perronOpenConeSet hβ_alg)

end RationalCone

/-! ### Perron Semigroup, Gordan's Lemma, and the Slim Cone Lemma -/

section PerronSemigroup

/-- The Perron semigroup `S_β := (KR_β ∩ 𝓞_β) \ {0}` of nonzero algebraic integers in
`PerronField β` whose image under `embedO β` lies in `perronRationalCone hβ`. -/
noncomputable def perronSemigroup {β : ℝ} (hβ : β.IsPerron) :
    AddSubsemigroup (𝓞 (PerronField β)) where
  carrier := {u | u ≠ 0 ∧ embedO β u ∈ perronRationalCone hβ}
  add_mem' {u v} hu hv := by
    refine ⟨?_, ?_⟩
    · intro h0
      have hu_open : embedO β u ∈ perronOpenConeSet β := by
        rcases mem_perronOpenCone_iff.mp (perronRationalCone_le_perronOpenCone hβ hu.2) with h | h
        · exact False.elim (hu.1 (embedO_injective β (by simpa using h)))
        · exact h
      have hv_open : embedO β v ∈ perronOpenConeSet β := by
        rcases mem_perronOpenCone_iff.mp (perronRationalCone_le_perronOpenCone hβ hv.2) with h | h
        · exact False.elim (hv.1 (embedO_injective β (by simpa using h)))
        · exact h
      have hsum_open := perronOpenConeSet_add_mem hu_open hv_open
      rw [← map_add, h0, map_zero] at hsum_open
      exact zero_notMem_perronOpenConeSet β hsum_open
    · rw [map_add]
      exact (perronRationalCone hβ).add_mem hu.2 hv.2

/-- Membership characterization for `perronSemigroup`. -/
@[simp, grind =]
theorem mem_perronSemigroup_iff {β : ℝ} (hβ : β.IsPerron) {u : 𝓞 (PerronField β)} :
    u ∈ perronSemigroup hβ ↔ u ≠ 0 ∧ embedO β u ∈ perronRationalCone hβ :=
  Iff.rfl

/-- Every element `u ∈ perronSemigroup hβ` has `embedO β u ∈ perronOpenConeSet β`. -/
theorem embedO_mem_perronOpenConeSet_of_mem_perronSemigroup {β : ℝ} (hβ : β.IsPerron)
    {u : 𝓞 (PerronField β)} (hu : u ∈ perronSemigroup hβ) :
    embedO β u ∈ perronOpenConeSet β := by
  rcases mem_perronOpenCone_iff.mp (perronRationalCone_le_perronOpenCone hβ hu.2) with h0 | h
  · exact False.elim (hu.1 (embedO_injective β (by simpa using h0)))
  · exact h

/-- Every element `u ∈ perronSemigroup hβ` is strictly positive as a real number. -/
theorem pos_of_mem_perronSemigroup {β : ℝ} (hβ : β.IsPerron) {u : 𝓞 (PerronField β)}
    (hu : u ∈ perronSemigroup hβ) :
    0 < ((u : PerronField β) : ℝ) := by
  simpa using (embedO_mem_perronOpenConeSet_of_mem_perronSemigroup hβ hu).1

/-- Relating `perronSemigroup hβ` to `PointedCone.latticePoints`. -/
theorem mem_perronSemigroup_iff_ne_zero_and_mem_latticePoints {β : ℝ} (hβ : β.IsPerron)
    {u : 𝓞 (PerronField β)} :
    u ∈ perronSemigroup hβ ↔
      u ≠ 0 ∧ u ∈ (perronRationalCone hβ).latticePoints (embedO β).toAddMonoidHom := by
  rw [mem_perronSemigroup_iff, PointedCone.mem_latticePoints]
  rfl

/-- `perronConeGens hβ` is contained in `perronSemigroup hβ`. -/
theorem perronConeGens_subset_perronSemigroup {β : ℝ} (hβ : β.IsPerron) :
    (perronConeGens hβ : Set (𝓞 (PerronField β))) ⊆ perronSemigroup hβ := by
  intro g hg
  refine ⟨ne_zero_of_mem_perronConeGens hβ hg, ?_⟩
  rw [perronRationalCone_def]
  exact PointedCone.subset_hull ⟨g, hg, rfl⟩

/-- `perronSemigroup hβ` is closed under multiplication by `perronAlgInt hβ.isIntegral`. -/
theorem perronSemigroup_mul_perronAlgInt {β : ℝ} (hβ : β.IsPerron) {u : 𝓞 (PerronField β)}
    (hu : u ∈ perronSemigroup hβ) :
    perronAlgInt hβ.isIntegral * u ∈ perronSemigroup hβ := by
  refine ⟨mul_ne_zero (perronAlgInt_ne_zero hβ.isIntegral hβ.pos.ne') hu.1, ?_⟩
  rw [map_mul, embedO_perronAlgInt]
  exact mul_gen_mem_perronRationalCone hβ (perronOpenCone_le_perronClosedCone β
    (perronRationalCone_le_perronOpenCone hβ hu.2))

/-- `perronSemigroup hβ` is closed under multiplication by `(perronAlgInt hβ.isIntegral) ^ n`. -/
theorem perronSemigroup_pow_mul {β : ℝ} (hβ : β.IsPerron) (n : ℕ) {u : 𝓞 (PerronField β)}
    (hu : u ∈ perronSemigroup hβ) :
    perronAlgInt hβ.isIntegral ^ n * u ∈ perronSemigroup hβ := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact perronSemigroup_mul_perronAlgInt hβ ih

/-- `perronAlgInt hβ.isIntegral` belongs to `perronSemigroup hβ` (hence `perronSemigroup hβ` is
nonempty). -/
theorem perronAlgInt_mem_perronSemigroup {β : ℝ} (hβ : β.IsPerron) :
    perronAlgInt hβ.isIntegral ∈ perronSemigroup hβ := by
  refine ⟨perronAlgInt_ne_zero hβ.isIntegral hβ.pos.ne', ?_⟩
  have h1 : (1 ⊗ₜ[ℚ] (1 : PerronField β) : PerronSpace β) ∈ perronClosedCone β :=
    (one_tmul_one_mem_perronClosedSlice β).1
  simpa using mul_gen_mem_perronRationalCone hβ h1

/-- `perronSemigroup hβ` is closed under exact division by `2` in `𝓞 (PerronField β)`. -/
theorem mem_perronSemigroup_of_two_mul {β : ℝ} (hβ : β.IsPerron) {u : 𝓞 (PerronField β)}
    (hu : 2 * u ∈ perronSemigroup hβ) :
    u ∈ perronSemigroup hβ := by
  refine ⟨fun h0 ↦ hu.1 (by simp [h0]), ?_⟩
  have h2 : (2 : ℝ) • embedO β u ∈ perronRationalCone hβ := by
    have h2' := hu.2
    rw [map_mul, map_ofNat, two_mul, ← two_smul ℝ] at h2'
    exact h2'
  have hu_eq : embedO β u = (2 : ℝ)⁻¹ • ((2 : ℝ) • embedO β u) := by
    rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [hu_eq]
  exact (perronRationalCone hβ).smul_mem (by positivity) h2

private lemma pos_nsmul_mem_addSubsemigroup_closure {M : Type*} [AddCommMonoid M]
    {S : Set M} {x : M} (hx : x ∈ S) {n : ℕ} (hn : 0 < n) :
    n • x ∈ AddSubsemigroup.closure S := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction k with
  | zero => simpa using AddSubsemigroup.subset_closure hx
  | succ k ih =>
    rw [succ_nsmul]
    exact AddSubsemigroup.add_mem _ (ih (Nat.succ_pos k)) (AddSubsemigroup.subset_closure hx)

private lemma finset_nonempty_sum_mem_addSubsemigroup {M : Type*} [AddCommMonoid M]
    (K : AddSubsemigroup M) {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → M} (hf : ∀ i ∈ s, f i ∈ K) : (∑ i ∈ s, f i) ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    by_cases hs' : s.Nonempty
    · exact K.add_mem (hf a (Finset.mem_insert_self a s))
        (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
      subst hs0
      simpa using hf a (Finset.mem_insert_self a ∅)

/-- **Gordan's Lemma for the Perron semigroup**: `perronSemigroup hβ` is finitely generated by a
nonempty `Finset (𝓞 (PerronField β))`. -/
theorem exists_finset_closure_perronSemigroup {β : ℝ} (hβ : β.IsPerron) :
    ∃ S₀ : Finset (𝓞 (PerronField β)),
      S₀.Nonempty ∧
      (S₀ : Set (𝓞 (PerronField β))) ⊆ perronSemigroup hβ ∧
      AddSubsemigroup.closure (S₀ : Set (𝓞 (PerronField β))) = perronSemigroup hβ := by
  classical
  have _ : NumberField (PerronField β) := numberField_perronField hβ.isAlgebraic
  let B : ℝ := ∑ g ∈ perronConeGens hβ,
    ∑ σ : PerronField β →ₐ[ℚ] ℂ, ‖σ (g : PerronField β)‖
  let H_set : Set (𝓞 (PerronField β)) :=
    {u : 𝓞 (PerronField β) | u ∈ perronSemigroup hβ ∧
      ∀ σ : PerronField β →ₐ[ℚ] ℂ, ‖σ (u : PerronField β)‖ ≤ B}
  have hH_fin : H_set.Finite := by
    let img := NumberField.Embeddings.finite_of_norm_le (PerronField β) ℂ B
    have hsub : (Subtype.val : 𝓞 (PerronField β) → PerronField β) '' H_set ⊆
        {x : PerronField β | IsIntegral ℤ x ∧ ∀ φ : PerronField β →+* ℂ, ‖φ x‖ ≤ B} := by
      rintro _ ⟨u, ⟨_, huB⟩, rfl⟩
      refine ⟨u.2, fun φ ↦ ?_⟩
      exact huB { φ with commutes' := fun q ↦ by simp }
    exact (img.subset hsub).of_finite_image fun x _ y _ hxy ↦
      NumberField.RingOfIntegers.coe_injective hxy
  let S₀ : Finset (𝓞 (PerronField β)) := hH_fin.toFinset
  have hS₀_mem : ∀ u, u ∈ S₀ ↔ u ∈ H_set := fun u ↦ hH_fin.mem_toFinset
  have hgens_sub : perronConeGens hβ ⊆ S₀ := by
    intro g hg
    rw [hS₀_mem]
    refine ⟨perronConeGens_subset_perronSemigroup hβ hg, fun σ ↦ ?_⟩
    have hle1 : ‖σ (g : PerronField β)‖ ≤ ∑ τ : PerronField β →ₐ[ℚ] ℂ, ‖τ (g : PerronField β)‖ :=
      Finset.single_le_sum (f := fun τ : PerronField β →ₐ[ℚ] ℂ ↦ ‖τ (g : PerronField β)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ σ)
    exact hle1.trans (Finset.single_le_sum
      (f := fun h : 𝓞 (PerronField β) ↦ ∑ τ : PerronField β →ₐ[ℚ] ℂ, ‖τ (h : PerronField β)‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hg)
  have hS₀_ne : S₀.Nonempty := (perronConeGens_nonempty hβ).mono hgens_sub
  have hS₀_sub : (S₀ : Set (𝓞 (PerronField β))) ⊆ perronSemigroup hβ :=
    fun u hu ↦ ((hS₀_mem u).mp hu).1
  refine ⟨S₀, hS₀_ne, hS₀_sub, le_antisymm (AddSubsemigroup.closure_le.mpr hS₀_sub) ?_⟩
  intro u hu
  have hu_hull : embedO β u ∈
      PointedCone.hull ℝ (embedO β '' (perronConeGens hβ : Set (𝓞 (PerronField β)))) :=
    hu.2
  rw [PointedCone.mem_hull_set] at hu_hull
  obtain ⟨c, hc_supp, hc_nn, hc_sum⟩ := hu_hull
  have hc_sum_gens : embedO β u = ∑ g ∈ perronConeGens hβ, c (embedO β g) • embedO β g := by
    rw [← hc_sum, Finsupp.sum]
    have hsub : c.support ⊆ (perronConeGens hβ).image (embedO β) := by
      intro v hv
      obtain ⟨g, hg, rfl⟩ := hc_supp hv
      exact Finset.mem_image_of_mem (embedO β) hg
    rw [Finset.sum_subset hsub (fun v _ hv ↦ by simp [Finsupp.notMem_support_iff.mp hv])]
    exact Finset.sum_image fun a _ b _ hab ↦ embedO_injective β hab
  let n : 𝓞 (PerronField β) → ℕ := fun g ↦ ⌊c (embedO β g)⌋.toNat
  let r : 𝓞 (PerronField β) → ℝ := fun g ↦ Int.fract (c (embedO β g))
  have hn_add_r : ∀ g, (n g : ℝ) + r g = c (embedO β g) := by
    intro g
    have hn_eq : ((n g : ℕ) : ℝ) = (⌊c (embedO β g)⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (hc_nn _))
    rw [hn_eq, Int.floor_add_fract]
  let u_int : 𝓞 (PerronField β) := ∑ g ∈ perronConeGens hβ, n g • g
  let u_rem : 𝓞 (PerronField β) := u - u_int
  have hu_rem_embed : embedO β u_rem = ∑ g ∈ perronConeGens hβ, r g • embedO β g := by
    rw [map_sub, hc_sum_gens]
    have huint_embed : embedO β u_int = ∑ g ∈ perronConeGens hβ, (n g : ℝ) • embedO β g := by
      dsimp only [u_int]
      rw [map_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [huint_embed, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← sub_smul, show c (embedO β g) - (n g : ℝ) = r g by linarith [hn_add_r g]]
  have hu_rem_cone : embedO β u_rem ∈ perronRationalCone hβ := by
    rw [hu_rem_embed, perronRationalCone_def]
    refine Submodule.sum_mem _ fun g hg ↦ ?_
    have hr_nn : 0 ≤ r g := Int.fract_nonneg _
    rw [show r g • embedO β g = (⟨r g, hr_nn⟩ : {t : ℝ // 0 ≤ t}) • embedO β g from rfl]
    exact Submodule.smul_mem _ _ (PointedCone.subset_hull ⟨g, hg, rfl⟩)
  have hu_rem_bound : ∀ σ : PerronField β →ₐ[ℚ] ℂ, ‖σ (u_rem : PerronField β)‖ ≤ B := by
    intro σ
    rw [← conjEval_embedO β σ u_rem, hu_rem_embed, map_sum]
    calc ‖∑ g ∈ perronConeGens hβ, PerronSpace.conjEval β σ (r g • embedO β g)‖
        ≤ ∑ g ∈ perronConeGens hβ, ‖PerronSpace.conjEval β σ (r g • embedO β g)‖ :=
          norm_sum_le _ _
      _ = ∑ g ∈ perronConeGens hβ, r g * ‖σ (g : PerronField β)‖ := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [map_smul, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Int.fract_nonneg _), conjEval_embedO]
      _ ≤ ∑ g ∈ perronConeGens hβ, 1 * ‖σ (g : PerronField β)‖ := by
          refine Finset.sum_le_sum fun g _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (Int.fract_lt_one _).le (norm_nonneg _)
      _ ≤ B := by
          simp_rw [one_mul]
          refine Finset.sum_le_sum fun g _ ↦ ?_
          exact Finset.single_le_sum (f := fun τ : PerronField β →ₐ[ℚ] ℂ ↦ ‖τ (g : PerronField β)‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ σ)
  let G : Finset (𝓞 (PerronField β)) := (perronConeGens hβ).filter (fun g ↦ 0 < n g)
  have hu_int_eq : u_int = ∑ g ∈ G, n g • g := by
    dsimp only [u_int, G]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    split_ifs with hn
    · rfl
    · simp [Nat.eq_zero_of_not_pos hn]
  have hu_eq : u = u_int + u_rem := (add_sub_cancel u_int u).symm
  by_cases hG : G.Nonempty
  · have hu_int_mem : u_int ∈ AddSubsemigroup.closure (S₀ : Set (𝓞 (PerronField β))) := by
      rw [hu_int_eq]
      refine finset_nonempty_sum_mem_addSubsemigroup _ hG fun g hg ↦ ?_
      have hg_filt := Finset.mem_filter.mp hg
      exact pos_nsmul_mem_addSubsemigroup_closure (hgens_sub hg_filt.1) hg_filt.2
    by_cases hrem0 : u_rem = 0
    · simpa [hu_eq, hrem0] using hu_int_mem
    · have hrem_S₀ : u_rem ∈ S₀ := (hS₀_mem u_rem).mpr ⟨⟨hrem0, hu_rem_cone⟩, hu_rem_bound⟩
      rw [hu_eq]
      exact AddSubsemigroup.add_mem _ hu_int_mem (AddSubsemigroup.subset_closure hrem_S₀)
  · have hG_empty : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hG
    have hu_int0 : u_int = 0 := by rw [hu_int_eq, hG_empty, Finset.sum_empty]
    have hrem_eq : u_rem = u := by simp [u_rem, hu_int0]
    have hrem_S₀ : u_rem ∈ S₀ :=
      (hS₀_mem u_rem).mpr ⟨⟨hrem_eq ▸ hu.1, hu_rem_cone⟩, hu_rem_bound⟩
    rw [← hrem_eq]
    exact AddSubsemigroup.subset_closure hrem_S₀

/-- Lattice-point submonoid of `perronRationalCone hβ` is finitely generated. -/
theorem fg_latticePoints_perronRationalCone {β : ℝ} (hβ : β.IsPerron) :
    ((perronRationalCone hβ).latticePoints (embedO β).toAddMonoidHom).FG := by
  obtain ⟨S₀, _, hS₀_sub, hS₀_eq⟩ := exists_finset_closure_perronSemigroup hβ
  refine AddSubmonoid.isAddFG_iff.mpr ⟨S₀, ?_⟩
  ext u
  constructor
  · intro hu
    exact (AddSubmonoid.closure_le.mpr fun s hs ↦
      ((mem_perronSemigroup_iff_ne_zero_and_mem_latticePoints hβ).mp (hS₀_sub hs)).2) hu
  · intro hu
    by_cases hu0 : u = 0
    · rw [hu0]; exact zero_mem _
    · have hu_sem : u ∈ perronSemigroup hβ :=
        (mem_perronSemigroup_iff_ne_zero_and_mem_latticePoints hβ).mpr ⟨hu0, hu⟩
      clear hu0 hu
      rw [← hS₀_eq] at hu_sem
      induction hu_sem using AddSubsemigroup.closure_induction with
      | mem x hx => exact AddSubmonoid.subset_closure hx
      | add x y _ _ hx hy => exact add_mem hx hy

/-- **Slim Cone Lemma**: for every `s ∈ perronSemigroup hβ`, there exists `N : ℕ` such that for
all `n ≥ N` and `t ∈ perronSemigroup hβ`, `(perronAlgInt hβ.isIntegral) ^ n * t = s + r` for some
`r ∈ perronSemigroup hβ`. -/
theorem exists_nat_pow_mul_mem_add_perronSemigroup {β : ℝ} (hβ : β.IsPerron)
    {s : 𝓞 (PerronField β)} (hs : s ∈ perronSemigroup hβ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ perronSemigroup hβ,
      perronAlgInt hβ.isIntegral ^ n * t ∈
        {u | ∃ r ∈ perronSemigroup hβ, u = s + r} := by
  classical
  let _ : TopologicalSpace (PerronSpace β) := PerronSpace.instTopologicalSpace β
  let _ : IsModuleTopology ℝ (PerronSpace β) := PerronSpace.instIsModuleTopology β
  have _ : ContinuousAdd (PerronSpace β) := IsModuleTopology.toContinuousAdd ℝ (PerronSpace β)
  have hβ_alg : IsAlgebraic ℚ β := hβ.isAlgebraic
  have _ : NumberField (PerronField β) := numberField_perronField hβ_alg
  obtain ⟨S₀, _, hS₀_sub, hS₀_eq⟩ := exists_finset_closure_perronSemigroup hβ
  obtain ⟨c₀, hc₀_pos, hc₀_bound⟩ := exists_pos_bound_perronConjPi hβ_alg
  let e := tensorPowerBasisContinuousEquiv hβ_alg
  let α := perronAlgInt hβ.isIntegral
  let v₁ := perronEigenvector hβ_alg
  have hv₁_int :
      v₁ ∈ interior (perronRationalCone hβ : Set (PerronSpace β)) ∩ perronOpenConeSet β :=
    ⟨perronEigenvector_mem_interior_perronRationalCone hβ,
      perronEigenvector_mem_perronOpenConeSet hβ_alg⟩
  have hopen_int :
      IsOpen (interior (perronRationalCone hβ : Set (PerronSpace β)) ∩ perronOpenConeSet β) :=
    isOpen_interior.inter (perronOpenConeSet_isOpen hβ_alg)
  have hgen_ev : ∀ g ∈ S₀, ∃ Ng : ℕ, ∀ n ≥ Ng, α ^ n * g - s ∈ perronSemigroup hβ := by
    intro g hg
    let cg : ℝ := PerronSpace.domEval β (embedO β g)
    have hcg_pos : 0 < cg := by
      dsimp only [cg]
      rw [domEval_embedO]
      exact pos_of_mem_perronSemigroup hβ (hS₀_sub hg)
    let w : ℕ → PerronSpace β := fun n ↦ (β ^ n * cg)⁻¹ • embedO β (α ^ n * g - s)
    have hconj_tend : ∀ σ : PerronField β →ₐ[ℚ] ℂ,
        Filter.Tendsto (fun n ↦ ‖PerronSpace.conjEval β σ (w n - v₁)‖) Filter.atTop (𝓝 0) := by
      intro σ
      have hβ_inv : Filter.Tendsto (fun n : ℕ ↦ (β⁻¹) ^ n) Filter.atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hβ.pos.le)
          (inv_lt_one_of_one_lt₀ hβ.one_lt)
      by_cases hσ : σ = PerronField.domComplexAlgHom β
      · subst hσ
        have heq : ∀ n : ℕ,
            ‖PerronSpace.conjEval β (PerronField.domComplexAlgHom β) (w n - v₁)‖ =
              (β⁻¹) ^ n * (cg⁻¹ * |PerronSpace.domEval β (embedO β s)|) := by
          intro n
          rw [map_sub, PerronSpace.conjEval_domComplexAlgHom, PerronSpace.conjEval_domComplexAlgHom,
            domEval_perronEigenvector, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have hdom_w : PerronSpace.domEval β (w n) =
              1 - (β⁻¹) ^ n * (cg⁻¹ * PerronSpace.domEval β (embedO β s)) := by
            dsimp only [w]
            rw [map_smul, smul_eq_mul, domEval_embedO]
            push_cast
            simp only [α, coe_perronAlgInt, IntermediateField.AdjoinSimple.coe_gen]
            rw [← domEval_embedO β g, ← domEval_embedO β s, mul_sub,
              inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero n hβ.pos.ne') hcg_pos.ne'),
              mul_inv, ← inv_pow]
            ring
          rw [hdom_w, sub_sub_cancel_left, abs_neg, abs_mul, abs_pow,
            abs_of_nonneg (inv_nonneg.mpr hβ.pos.le), abs_mul,
            abs_of_nonneg (inv_nonneg.mpr hcg_pos.le)]
        simp_rw [heq]; simpa using hβ_inv.mul_const _
      · have hgen_lt := norm_algHom_gen_lt hβ hσ
        have hq_tend : Filter.Tendsto
            (fun n : ℕ ↦ (‖σ (IntermediateField.AdjoinSimple.gen ℚ β)‖ / β) ^ n)
            Filter.atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one
            (div_nonneg (norm_nonneg _) hβ.pos.le) ((div_lt_one hβ.pos).mpr hgen_lt)
        have hbound_n : ∀ n : ℕ, ‖PerronSpace.conjEval β σ (w n - v₁)‖ ≤
            (‖σ (IntermediateField.AdjoinSimple.gen ℚ β)‖ / β) ^ n *
              (cg⁻¹ * ‖σ (g : PerronField β)‖) +
            (β⁻¹) ^ n * (cg⁻¹ * ‖σ (s : PerronField β)‖) := by
          intro n
          rw [map_sub, conjEval_perronEigenvector_ne hβ_alg hσ, sub_zero]
          dsimp only [w]
          rw [map_smul, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (mul_pos (pow_pos hβ.pos n) hcg_pos).le),
            conjEval_embedO]
          push_cast
          simp only [α, coe_perronAlgInt]
          rw [map_sub, map_mul, map_pow]
          have hle_tri :
              ‖σ (IntermediateField.AdjoinSimple.gen ℚ β) ^ n * σ (g : PerronField β) -
                σ (s : PerronField β)‖ ≤
                ‖σ (IntermediateField.AdjoinSimple.gen ℚ β)‖ ^ n * ‖σ (g : PerronField β)‖ +
                  ‖σ (s : PerronField β)‖ :=
            (norm_sub_le _ _).trans (by rw [norm_mul, norm_pow])
          calc (β ^ n * cg)⁻¹ *
                ‖σ (IntermediateField.AdjoinSimple.gen ℚ β) ^ n * σ (g : PerronField β) -
                  σ (s : PerronField β)‖
              ≤ (β ^ n * cg)⁻¹ *
                  (‖σ (IntermediateField.AdjoinSimple.gen ℚ β)‖ ^ n * ‖σ (g : PerronField β)‖ +
                    ‖σ (s : PerronField β)‖) :=
                mul_le_mul_of_nonneg_left hle_tri
                  (inv_nonneg.mpr (mul_nonneg (pow_nonneg hβ.pos.le n) hcg_pos.le))
            _ = (‖σ (IntermediateField.AdjoinSimple.gen ℚ β)‖ / β) ^ n *
                  (cg⁻¹ * ‖σ (g : PerronField β)‖) +
                  (β⁻¹) ^ n * (cg⁻¹ * ‖σ (s : PerronField β)‖) := by
                rw [div_pow, inv_pow, mul_add, mul_inv]; ring
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using (hq_tend.mul_const _).add (hβ_inv.mul_const _))
          (fun _ ↦ norm_nonneg _) hbound_n
    have he_tend : Filter.Tendsto (fun n ↦ e (w n - v₁)) Filter.atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hε' : 0 < c₀ * (ε / 2) := mul_pos hc₀_pos (half_pos hε)
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr fun σ ↦
        (hconj_tend σ).eventually (gt_mem_nhds hε'))
      refine ⟨N₀, fun n hn ↦ ?_⟩
      have hnorm_le : ‖e (w n - v₁)‖ ≤ ε / 2 := (mul_le_mul_iff_right₀ hc₀_pos).mp
        (hc₀_bound (w n - v₁) (c₀ * (ε / 2)) hε'.le fun σ ↦ (hN₀ n hn σ).le)
      rw [dist_zero_right]
      exact hnorm_le.trans_lt (half_lt_self hε)
    have hw_tend : Filter.Tendsto w Filter.atTop (𝓝 v₁) := by
      have hsub_tend : Filter.Tendsto (fun n ↦ w n - v₁) Filter.atTop (𝓝 0) := by
        simpa [Function.comp_def, e.symm_apply_apply] using
          e.symm.continuous.continuousAt.tendsto.comp he_tend
      simpa using hsub_tend.add (tendsto_const_nhds (x := v₁))
    have hw_ev : ∀ᶠ n in Filter.atTop,
        w n ∈ interior (perronRationalCone hβ : Set (PerronSpace β)) ∩ perronOpenConeSet β :=
      hw_tend.eventually (hopen_int.mem_nhds hv₁_int)
    obtain ⟨Ng, hNg⟩ := Filter.eventually_atTop.mp hw_ev
    refine ⟨Ng, fun n hn ↦ ?_⟩
    obtain ⟨hn_int, hn_open⟩ := hNg n hn
    have hpos_sc : 0 < β ^ n * cg := mul_pos (pow_pos hβ.pos n) hcg_pos
    have hem_eq : embedO β (α ^ n * g - s) = (β ^ n * cg) • w n := by
      dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hpos_sc.ne', one_smul]
    have hem_cone : embedO β (α ^ n * g - s) ∈ perronRationalCone hβ := by
      rw [hem_eq]
      exact (perronRationalCone hβ).smul_mem hpos_sc.le (interior_subset hn_int)
    have hem_open : embedO β (α ^ n * g - s) ∈ perronOpenConeSet β := by
      rw [hem_eq]; exact perronOpenConeSet_smul_mem hpos_sc hn_open
    refine ⟨fun h0 ↦ ?_, hem_cone⟩
    rw [h0, map_zero] at hem_open
    exact zero_notMem_perronOpenConeSet β hem_open
  choose N_fun hN_fun using hgen_ev
  refine ⟨S₀.sup fun g ↦ if hg : g ∈ S₀ then N_fun g hg else 0, fun n hn t ht ↦ ?_⟩
  let A : AddSubsemigroup (𝓞 (PerronField β)) :=
    { carrier := {t | α ^ n * t ∈ {u | ∃ r ∈ perronSemigroup hβ, u = s + r}}
      add_mem' := by
        rintro t₁ t₂ ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩
        refine ⟨r₁ + s + r₂, (perronSemigroup hβ).add_mem ((perronSemigroup hβ).add_mem hr₁ hs) hr₂,
          ?_⟩
        rw [mul_add, h₁, h₂]
        abel }
  have hS₀_A : (S₀ : Set (𝓞 (PerronField β))) ⊆ A := by
    intro g hg
    have hle : N_fun g hg ≤ S₀.sup fun g ↦ if hg : g ∈ S₀ then N_fun g hg else 0 := by
      have h := Finset.le_sup (f := fun g ↦ if hg : g ∈ S₀ then N_fun g hg else 0) hg
      split_ifs at h
      · exact h
      · exact absurd (Finset.mem_coe.mp hg) ‹_›
    have hn_g : N_fun g hg ≤ n := hle.trans hn
    exact ⟨α ^ n * g - s, hN_fun g hg n hn_g, (add_sub_cancel s (α ^ n * g)).symm⟩
  have hle_A : perronSemigroup hβ ≤ A := by
    rw [← hS₀_eq, AddSubsemigroup.closure_le]
    exact hS₀_A
  exact hle_A ht

end PerronSemigroup

section Witnesses

/-- Positive degree-`1` Perron witness: for `β = 2`, `perronAlgInt` belongs to
`perronSemigroup Real.isPerron_two`. -/
theorem perronAlgInt_two_mem_perronSemigroup :
    perronAlgInt Real.isPerron_two.isIntegral ∈ perronSemigroup Real.isPerron_two :=
  perronAlgInt_mem_perronSemigroup Real.isPerron_two

/-- Positive degree-`2` irrational Perron witness: for `β = 1 + Real.sqrt 2`, `perronAlgInt`
belongs to `perronSemigroup Real.isPerron_one_add_sqrt_two`. -/
theorem perronAlgInt_one_add_sqrt_two_mem_perronSemigroup :
    perronAlgInt Real.isPerron_one_add_sqrt_two.isIntegral ∈
      perronSemigroup Real.isPerron_one_add_sqrt_two :=
  perronAlgInt_mem_perronSemigroup Real.isPerron_one_add_sqrt_two

end Witnesses

end NumberField
