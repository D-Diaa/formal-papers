/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.LinearRelation.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Small
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Linear Relations on Hilbert Spaces: Von Neumann Decomposition and Coddington's Theorem

This module develops Hilbert-space dimension invariants, the von Neumann graph-orthogonal
decomposition `T† = T ⊕ M_+(T) ⊕ M_-(T)` of a closed Hermitian linear relation, the explicit
boundary-form formula in von Neumann coordinates, and Coddington's unitary parametrization and
criterion for self-adjoint extensions.

## Main definitions

* `PaperLib.LinearRelation.hilbertDim`: basis-independent Hilbert dimension.
* `PaperLib.LinearRelation.deficiencyGraphPlus`, `PaperLib.LinearRelation.deficiencyGraphMinus`:
  positive and negative deficiency graphs `M_+(T)` and `M_-(T)` in `H × H`.
* `PaperLib.LinearRelation.unitaryExtension`: self-adjoint extension `T_U` associated with a
  unitary isomorphism `U : K_+(T) ≃ₗᵢ[ℂ] K_-(T)`.

## Main results

* `PaperLib.LinearRelation.hilbertDim_eq_of_linearIsometryEquiv`,
  `PaperLib.LinearRelation.nonempty_linearIsometryEquiv_iff_hilbertDim_eq`,
  `PaperLib.LinearRelation.hilbertDim_eq_finrank`: invariance and finite-dimensional evaluation of
  Hilbert dimension.
* `PaperLib.LinearRelation.adjoint_eq_sup_deficiency`,
  `PaperLib.LinearRelation.existsUnique_decomp_adjoint`,
  `PaperLib.LinearRelation.exists_decomp_adjoint_orthogonal`,
  `PaperLib.LinearRelation.boundaryForm_decomp`: von Neumann decomposition of `T†` and boundary
  form formula.
* `PaperLib.LinearRelation.exists_isSelfAdjointRel_extension_iff`,
  `PaperLib.LinearRelation.exists_isSelfAdjointRel_extension_iff_nonempty_linearIsometryEquiv`,
  `PaperLib.LinearRelation.exists_isSelfAdjointRel_extension_iff_rank`,
  `PaperLib.LinearRelation.exists_isSelfAdjointRel_extension_iff_finrank`: Coddington's
  self-adjoint extension theorem.

## References

* R. F. Arens, *Operational calculus of linear relations*, Pacific J. Math. 11 (1961), 9–23.
* J. Behrndt, S. Hassi, and H. de Snoo, *Boundary Value Problems, Weyl Functions, and
  Differential Operators*, Birkhäuser (2020).
* E. A. Coddington and H. S. V. de Snoo, *Positive selfadjoint extensions of positive symmetric
  subspaces*, Math. Z. 159 (1978), 203–214.
* A. Dijksma and H. S. V. de Snoo, *Self-adjoint extensions of symmetric subspaces*, Pacific J.
  Math. 54 (1974), 71–100.
* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995).
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012).
-/

public section

noncomputable section

open Complex TopologicalSpace
open scoped InnerProductSpace ComplexConjugate Cardinal ENNReal

namespace PaperLib.LinearRelation
/-! ### Auxiliary definitional API and Hilbert space dimension -/

section DefsAPI

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Definitional expansion of `PaperLib.LinearRelation.deficiencyIndex`. -/
theorem deficiencyIndex_def (T : Submodule 𝕜 (E × E)) (z : 𝕜) :
    deficiencyIndex T z = Module.finrank 𝕜 (deficiencySubspace T z) := rfl

/-- Definitional expansion of `PaperLib.LinearRelation.IsGKNSet`. -/
theorem isGKNSet_def {d : ℕ} (T : Submodule 𝕜 (E × E)) (β : Fin d → E × E) :
    IsGKNSet T β ↔ (∀ j : Fin d, β j ∈ T.adjoint) ∧
      (∀ c : Fin d → 𝕜, (∑ j : Fin d, c j • β j) ∈ T → c = 0) ∧
      (∀ j k : Fin d, boundaryForm (𝕜 := 𝕜) (β j) (β k) = 0) := Iff.rfl

private lemma deficiencyPlus_eq_deficiencySubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : Submodule ℂ (H × H)) :
    deficiencyPlus T = deficiencySubspace T Complex.I := by ext u; simp

private lemma deficiencyMinus_eq_deficiencySubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : Submodule ℂ (H × H)) :
    deficiencyMinus T = deficiencySubspace T (-Complex.I) := by ext u; simp

/-- Definitional expansion of `PaperLib.LinearRelation.deficiencyIndexPlus`. -/
theorem deficiencyIndexPlus_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Submodule ℂ (H × H)) : deficiencyIndexPlus T = deficiencyIndex T Complex.I := rfl

/-- Definitional expansion of `PaperLib.LinearRelation.deficiencyIndexMinus`. -/
theorem deficiencyIndexMinus_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Submodule ℂ (H × H)) : deficiencyIndexMinus T = deficiencyIndex T (-Complex.I) := rfl

private lemma adjoint_antitone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T₁ T₂ : Submodule ℂ (H × H)} (h : T₁ ≤ T₂) : T₂.adjoint ≤ T₁.adjoint := fun _ hq ↦
  mem_adjoint_iff_forall_boundaryForm.mpr fun p hp ↦
    mem_adjoint_iff_forall_boundaryForm.mp hq p (h hp)

end DefsAPI

section HilbertDimension

universe u v w w₁ w₂

/-- The Hilbert dimension of a complete inner product space `E`, defined as the cardinality of
an orthonormal Hilbert basis of `E`. -/
def hilbertDim (𝕜 : Type*) (E : Type u) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] : Cardinal.{u} :=
  Cardinal.mk (Classical.choose (TauCeti.exists_hilbertBasis_of_small.{u} 𝕜 E))

/-- Definitional expansion of `PaperLib.LinearRelation.hilbertDim`. -/
theorem hilbertDim_def (𝕜 : Type*) (E : Type u) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    ∃ (ι : Type u) (_ : Nonempty (HilbertBasis ι 𝕜 E)), hilbertDim 𝕜 E = Cardinal.mk ι :=
  ⟨_, Classical.choose_spec (TauCeti.exists_hilbertBasis_of_small.{u} 𝕜 E), rfl⟩

private lemma lift_mk_le_lift_mk_of_hilbertBasis {𝕜 : Type*} {E : Type w} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {ι₁ : Type u} {ι₂ : Type v} (b₁ : HilbertBasis ι₁ 𝕜 E) (b₂ : HilbertBasis ι₂ 𝕜 E) :
    Cardinal.lift.{v} (Cardinal.mk ι₁) ≤ Cardinal.lift.{u} (Cardinal.mk ι₂) := by
  by_cases hfin : Finite ι₂
  · let _ := Fintype.ofFinite ι₂
    have h1 : Cardinal.lift.{max u v w} (Cardinal.mk ι₁) ≤
        Cardinal.lift.{max u v w} (Module.rank 𝕜 E) := by
      simpa using Cardinal.lift_le.{max u v w}.mpr
        b₁.orthonormal.linearIndependent.cardinal_lift_le_rank
    have h2 : Cardinal.lift.{max u v w} (Cardinal.mk ι₂) =
        Cardinal.lift.{max u v w} (Module.rank 𝕜 E) := by
      simpa using congrArg Cardinal.lift.{max u v w}
        (b₂.toOrthonormalBasis.toBasis.mk_eq_rank'.{_, _, _, 0})
    exact (Cardinal.lift_le.{max u v w}).mp (by simpa using h1.trans_eq h2.symm)
  · have hinf : Infinite ι₂ := not_finite_iff_infinite.mp hfin
    let S : ι₂ → Set ι₁ := fun j ↦ {i : ι₁ | ⟪b₁ i, b₂ j⟫_𝕜 ≠ 0}
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    have hS_cnt : ∀ j : ι₂, (S j).Countable := fun j ↦ by
      have hsum : Summable (fun i : ι₁ ↦ ‖b₁.repr (b₂ j) i‖ ^ 2) := by
        simpa using (lp.memℓp (b₁.repr (b₂ j))).summable hp
      refine hsum.countable_support.mono fun i hi ↦ ?_
      rw [Function.mem_support, ne_eq, sq_eq_zero_iff, norm_eq_zero, b₁.repr_apply_apply]; exact hi
    have hcov : ∀ i : ι₁, ∃ j : ι₂, i ∈ S j := fun i ↦ by
      by_contra hnone; simp only [S, Set.mem_ofPred_eq, not_exists, not_not] at hnone
      have hzero : b₂.repr (b₁ i) = 0 := lp.ext <| funext fun j ↦ by
        rw [b₂.repr_apply_apply, ← inner_conj_symm, hnone j, map_zero, lp.coeFn_zero, Pi.zero_apply]
      have hnorm := b₁.orthonormal.norm_eq_one i
      rw [b₂.repr.injective (hzero.trans (map_zero b₂.repr).symm), norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hle1 : Cardinal.lift.{v} (Cardinal.mk ι₁) ≤
        Cardinal.lift.{u} (Cardinal.mk (Σ j : ι₂, S j)) := by
      simpa using Cardinal.mk_le_of_surjective
        (f := fun p : ULift.{u} (Σ j : ι₂, S j) ↦ ULift.up.{v} p.down.2.1)
        (fun ⟨i⟩ ↦ let ⟨j, hj⟩ := hcov i; ⟨⟨⟨j, i, hj⟩⟩, rfl⟩)
    have hle2 : Cardinal.mk (Σ j : ι₂, S j) ≤ Cardinal.lift.{u} (Cardinal.mk ι₂) := by
      have hsum : (Cardinal.sum fun j : ι₂ ↦ Cardinal.mk (S j)) ≤
          Cardinal.sum fun _ : ι₂ ↦ Cardinal.aleph0.{u} :=
        Cardinal.sum_le_sum _ _ fun j ↦ Cardinal.le_aleph0_iff_set_countable.mpr (hS_cnt j)
      rw [Cardinal.mk_sigma]
      refine hsum.trans_eq ?_
      rw [Cardinal.sum_const, ← Cardinal.mk_uLift, Cardinal.lift_aleph0,
        Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk (ULift.{u} ι₂))]
    exact hle1.trans (by simpa using Cardinal.lift_le.{u}.mpr hle2)

private lemma lift_mk_eq_of_hilbertBasis_equiv {𝕜 : Type*} {E₁ : Type u} {E₂ : Type v}
    [RCLike 𝕜] [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
    {ι₁ : Type w₁} {ι₂ : Type w₂} (b₁ : HilbertBasis ι₁ 𝕜 E₁) (b₂ : HilbertBasis ι₂ 𝕜 E₂)
    (e : E₁ ≃ₗᵢ[𝕜] E₂) :
    Cardinal.lift.{w₂} (Cardinal.mk ι₁) = Cardinal.lift.{w₁} (Cardinal.mk ι₂) := by
  let b₁' : HilbertBasis ι₁ 𝕜 E₂ := HilbertBasis.ofRepr (e.symm.trans b₁.repr)
  exact le_antisymm (lift_mk_le_lift_mk_of_hilbertBasis b₁' b₂)
    (lift_mk_le_lift_mk_of_hilbertBasis b₂ b₁')

/-- Any Hilbert basis of `E` indexed by `ι : Type u` has cardinality `hilbertDim 𝕜 E`. -/
theorem hilbertDim_eq_mk_of_hilbertBasis {𝕜 : Type*} {E : Type u} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {ι : Type u} (b : HilbertBasis ι 𝕜 E) : hilbertDim 𝕜 E = Cardinal.mk ι := by
  change Cardinal.mk (Classical.choose (TauCeti.exists_hilbertBasis_of_small.{u} 𝕜 E)) =
    Cardinal.mk ι
  obtain ⟨b₀⟩ := Classical.choose_spec (TauCeti.exists_hilbertBasis_of_small.{u} 𝕜 E)
  simpa using lift_mk_eq_of_hilbertBasis_equiv b₀ b (LinearIsometryEquiv.refl 𝕜 E)

/-- Hilbert dimension is invariant under linear isometric equivalence. -/
theorem hilbertDim_eq_of_linearIsometryEquiv {𝕜 : Type*} {E₁ E₂ : Type u} [RCLike 𝕜]
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
    (e : E₁ ≃ₗᵢ[𝕜] E₂) : hilbertDim 𝕜 E₁ = hilbertDim 𝕜 E₂ := by
  change Cardinal.mk (Classical.choose (TauCeti.exists_hilbertBasis_of_small.{u} 𝕜 E₁)) =
    Cardinal.mk (Classical.choose (TauCeti.exists_hilbertBasis_of_small.{u} 𝕜 E₂))
  obtain ⟨b₁⟩ := Classical.choose_spec (TauCeti.exists_hilbertBasis_of_small.{u} 𝕜 E₁)
  obtain ⟨b₂⟩ := Classical.choose_spec (TauCeti.exists_hilbertBasis_of_small.{u} 𝕜 E₂)
  simpa using lift_mk_eq_of_hilbertBasis_equiv b₁ b₂ e

/-- Two complete inner product spaces in the same universe are unitarily equivalent if and only
if they have the same Hilbert dimension. -/
theorem nonempty_linearIsometryEquiv_iff_hilbertDim_eq {𝕜 : Type*} {E₁ E₂ : Type u} [RCLike 𝕜]
    [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂] :
    Nonempty (E₁ ≃ₗᵢ[𝕜] E₂) ↔ hilbertDim 𝕜 E₁ = hilbertDim 𝕜 E₂ := by
  refine ⟨fun ⟨e⟩ ↦ hilbertDim_eq_of_linearIsometryEquiv e, fun heq ↦ ?_⟩
  change Cardinal.mk (Classical.choose (TauCeti.exists_hilbertBasis_of_small.{u} 𝕜 E₁)) =
    Cardinal.mk (Classical.choose (TauCeti.exists_hilbertBasis_of_small.{u} 𝕜 E₂)) at heq
  obtain ⟨b₁⟩ := Classical.choose_spec (TauCeti.exists_hilbertBasis_of_small.{u} 𝕜 E₁)
  obtain ⟨b₂⟩ := Classical.choose_spec (TauCeti.exists_hilbertBasis_of_small.{u} 𝕜 E₂)
  obtain ⟨σ⟩ := Cardinal.eq.mp heq
  let b₁' : HilbertBasis _ 𝕜 E₁ := HilbertBasis.mk (b₁.orthonormal.comp _ σ.symm.injective) (by
    rw [Set.range_comp, Set.range_eq_univ.mpr σ.symm.surjective, Set.image_univ]
    exact b₁.dense_span.ge)
  exact ⟨b₁'.repr.trans b₂.repr.symm⟩

/-- In finite dimensions, `hilbertDim 𝕜 E` equals `Module.finrank 𝕜 E`. -/
theorem hilbertDim_eq_finrank (𝕜 : Type*) (E : Type u) [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] [FiniteDimensional 𝕜 E] :
    hilbertDim 𝕜 E = (Module.finrank 𝕜 E : Cardinal.{u}) := by
  change Cardinal.mk (Classical.choose (TauCeti.exists_hilbertBasis_of_small.{u} 𝕜 E)) =
    (Module.finrank 𝕜 E : Cardinal.{u})
  obtain ⟨b₀⟩ := Classical.choose_spec (TauCeti.exists_hilbertBasis_of_small.{u} 𝕜 E)
  simpa using lift_mk_eq_of_hilbertBasis_equiv b₀ (stdOrthonormalBasis 𝕜 E).toHilbertBasis
    (LinearIsometryEquiv.refl 𝕜 E)

/-- For a finite-dimensional complete inner product space, `hilbertDim` equals `Module.rank`. -/
theorem hilbertDim_eq_rank_of_finiteDimensional (𝕜 : Type*) (E : Type u) [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] [FiniteDimensional 𝕜 E] :
    hilbertDim 𝕜 E = Module.rank 𝕜 E := by rw [hilbertDim_eq_finrank, Module.finrank_eq_rank]

private lemma hilbertDim_eq_aleph0_of_separable_infinite {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E] (hinf : ¬ FiniteDimensional ℂ E) :
    hilbertDim ℂ E = Cardinal.aleph0 := by
  change Cardinal.mk (Classical.choose (TauCeti.exists_hilbertBasis_of_small.{u} ℂ E)) =
    Cardinal.aleph0
  set ι := Classical.choose (TauCeti.exists_hilbertBasis_of_small.{u} ℂ E)
  obtain ⟨b⟩ := Classical.choose_spec (TauCeti.exists_hilbertBasis_of_small.{u} ℂ E)
  have hι_inf : Infinite ι := by
    by_contra hfin; rw [not_infinite_iff_finite] at hfin
    let _ := Fintype.ofFinite ι; exact hinf b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
  have hd_ex : ∀ i : ι, ∃ d ∈ D, dist (b i) d < 1 / 2 := fun i ↦ by
    obtain ⟨d, hdB, hdD⟩ := hDd.inter_open_nonempty _ Metric.isOpen_ball
      ⟨b i, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩
    exact ⟨d, hdD, Metric.mem_ball'.mp hdB⟩
  let d : ι → D := fun i ↦ ⟨(hd_ex i).choose, (hd_ex i).choose_spec.1⟩
  have hd_inj : Function.Injective d := fun i j hij ↦ by
    by_contra hne
    have hdist_lt : dist (b i) (b j) < 1 := by
      calc dist (b i) (b j) ≤ dist (b i) (d i : E) + dist (d i : E) (b j) := dist_triangle _ _ _
        _ = dist (b i) (d i : E) + dist (b j) (d j : E) := by
            rw [congrArg Subtype.val hij, dist_comm (d j : E)]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hd_ex i).choose_spec.2 (hd_ex j).choose_spec.2
        _ = 1 := by norm_num
    have hsq : ‖b i - b j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq ℂ E _ _ _ (b i) (b j), b.orthonormal.inner_eq_zero hne, map_zero,
        mul_zero, sub_zero, b.orthonormal.norm_eq_one i, b.orthonormal.norm_eq_one j]; norm_num
    rw [dist_eq_norm] at hdist_lt; nlinarith [norm_nonneg (b i - b j)]
  let _ : Countable D := Set.countable_coe_iff.mpr hDc
  let _ : Countable ι := hd_inj.countable
  exact Cardinal.mk_eq_aleph0 ι

private lemma rank_l2_nat : Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) = Cardinal.continuum := by
  have hle : Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ≤ Cardinal.continuum := by
    have b := Module.Free.chooseBasis ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
    have hr : Cardinal.mk (Module.Free.ChooseBasisIndex ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) =
        Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by simpa using b.mk_eq_rank
    have h2 : Cardinal.mk (ℕ → ℂ) = Cardinal.continuum := by
      simp [Cardinal.mk_complex, Cardinal.continuum_power_aleph0]
    exact ((hr.symm.trans_le (Cardinal.mk_le_of_injective b.injective)).trans
      (Cardinal.mk_le_of_injective (fun _ _ h ↦ lp.ext h))).trans_eq h2
  have hge : Cardinal.continuum ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    let g : Set.Ioo (0 : ℝ) (1 : ℝ) → lp (fun _ : ℕ ↦ ℂ) 2 := fun t ↦
      ⟨fun n : ℕ ↦ ((t.1 ^ n : ℝ) : ℂ), by
        change Memℓp (fun n : ℕ ↦ ((t.1 ^ n : ℝ) : ℂ)) 2; rw [memℓp_gen_iff hp]
        exact (summable_geometric_of_lt_one (sq_nonneg t.1)
          (by nlinarith [t.2.1, t.2.2])).congr fun n ↦ by
            simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real, Real.norm_eq_abs,
              abs_pow, abs_of_pos t.2.1]; ring⟩
    have hlin : LinearIndependent ℂ g := by
      rw [linearIndependent_iff']; intro s c hsum t ht; let e := s.equivFin
      have hv : ∀ i : Fin s.card,
          (∑ j : Fin s.card, c (e.symm j) * ((e.symm j).1.1 : ℂ) ^ (i : ℕ)) = 0 := fun i ↦ by
        have hi := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f (i : ℕ)) hsum
        simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          lp.coeFn_zero, Pi.zero_apply] at hi
        rw [← Finset.sum_coe_sort s, ← Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)] at hi
        simpa [g] using hi
      have hinj : Function.Injective (fun j : Fin s.card ↦ ((e.symm j).1.1 : ℂ)) :=
        fun _ _ h ↦ e.symm.injective (Subtype.ext (Subtype.ext (Complex.ofReal_injective h)))
      simpa using congrFun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj hv) (e ⟨t, ht⟩)
    exact (Cardinal.mk_Ioo_real zero_lt_one).symm.trans_le hlin.cardinal_le_rank
  exact le_antisymm hle hge

private lemma rank_of_hilbertDim_eq_aleph0 {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (h : hilbertDim ℂ E = Cardinal.aleph0) :
    Module.rank ℂ E = Cardinal.lift.{u} Cardinal.continuum := by
  change Cardinal.mk (Classical.choose (TauCeti.exists_hilbertBasis_of_small.{u} ℂ E)) =
    Cardinal.aleph0 at h
  obtain ⟨b⟩ := Classical.choose_spec (TauCeti.exists_hilbertBasis_of_small.{u} ℂ E)
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp (show Cardinal.lift.{0} (Cardinal.mk (Classical.choose
    (TauCeti.exists_hilbertBasis_of_small.{u} ℂ E))) = Cardinal.lift.{u} (Cardinal.mk ℕ) by
    rw [h]; simp)
  let bℕ : HilbertBasis ℕ ℂ E := HilbertBasis.mk (b.orthonormal.comp _ e.symm.injective) (by
    rw [Set.range_comp, Set.range_eq_univ.mpr e.symm.surjective, Set.image_univ]
    exact b.dense_span.ge)
  have hr := bℕ.repr.toLinearEquiv.lift_rank_eq; rw [rank_l2_nat] at hr; simpa using hr

private lemma separable_dim_trichotomy {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E] :
    (FiniteDimensional ℂ E ∧ hilbertDim ℂ E = Module.rank ℂ E ∧
      Module.rank ℂ E < Cardinal.aleph0) ∨
    (hilbertDim ℂ E = Cardinal.aleph0 ∧
      Module.rank ℂ E = Cardinal.lift.{u} Cardinal.continuum) := by
  by_cases h : FiniteDimensional ℂ E
  · refine Or.inl ⟨h, hilbertDim_eq_rank_of_finiteDimensional ℂ E, ?_⟩
    rw [← Module.finrank_eq_rank]; exact Cardinal.natCast_lt_aleph0 (n := Module.finrank ℂ E)
  · have hd := hilbertDim_eq_aleph0_of_separable_infinite h
    exact Or.inr ⟨hd, rank_of_hilbertDim_eq_aleph0 hd⟩

/-- On separable complex Hilbert spaces in the same universe, equality of Hilbert dimension is
equivalent to equality of `Module.rank`. -/
theorem hilbertDim_eq_iff_rank_eq_of_separableSpace {E₁ E₂ : Type u}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁] [SeparableSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂] [SeparableSpace E₂] :
    hilbertDim ℂ E₁ = hilbertDim ℂ E₂ ↔ Module.rank ℂ E₁ = Module.rank ℂ E₂ := by
  have hlt : Cardinal.aleph0 < Cardinal.lift.{u} Cardinal.continuum :=
    Cardinal.aleph0_lt_lift.mpr Cardinal.aleph0_lt_continuum
  rcases separable_dim_trichotomy (E := E₁) with ⟨_, hd1, hr1⟩ | ⟨hd1, hr1⟩ <;>
    rcases separable_dim_trichotomy (E := E₂) with ⟨_, hd2, hr2⟩ | ⟨hd2, hr2⟩
  · rw [hd1, hd2]
  · rw [hd1, hd2, hr2]; exact ⟨fun h ↦ False.elim (ne_of_lt (hd1 ▸ hr1) h),
      fun h ↦ False.elim (ne_of_lt (lt_trans hr1 hlt) h)⟩
  · rw [hd1, hd2, hr1]; exact ⟨fun h ↦ False.elim (ne_of_gt (hd2 ▸ hr2) h),
      fun h ↦ False.elim (ne_of_gt (lt_trans hr2 hlt) h)⟩
  · simp [hd1, hd2, hr1, hr2]

end HilbertDimension

/-! ### Von Neumann orthogonal decomposition and boundary form on `T†` -/

section VonNeumannDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The positive deficiency graph `M_+(T) = {(u, i u) | u ∈ K_+(T)}` in `H × H`. -/
def deficiencyGraphPlus (T : Submodule ℂ (H × H)) : Submodule ℂ (H × H) :=
  (deficiencyPlus T).map ((LinearMap.id (R := ℂ) (M := H)).prod (Complex.I • LinearMap.id))

/-- Definitional expansion of `PaperLib.LinearRelation.deficiencyGraphPlus`. -/
theorem deficiencyGraphPlus_def (T : Submodule ℂ (H × H)) :
    deficiencyGraphPlus T =
      (deficiencyPlus T).map ((LinearMap.id (R := ℂ) (M := H)).prod (Complex.I • LinearMap.id)) :=
  by rfl

@[simp, grind =]
theorem mem_deficiencyGraphPlus_iff {T : Submodule ℂ (H × H)} {p : H × H} :
    p ∈ deficiencyGraphPlus T ↔ p.1 ∈ deficiencyPlus T ∧ p.2 = Complex.I • p.1 := by
  rw [deficiencyGraphPlus_def, Submodule.mem_map]
  refine ⟨fun ⟨u, hu, hp⟩ ↦ ?_, fun ⟨hp1, hp2⟩ ↦ ⟨p.1, hp1, Prod.ext rfl hp2.symm⟩⟩
  subst hp; exact ⟨hu, rfl⟩

/-- The negative deficiency graph `M_-(T) = {(v, -i v) | v ∈ K_-(T)}` in `H × H`. -/
def deficiencyGraphMinus (T : Submodule ℂ (H × H)) : Submodule ℂ (H × H) :=
  (deficiencyMinus T).map ((LinearMap.id (R := ℂ) (M := H)).prod ((-Complex.I) • LinearMap.id))

/-- Definitional expansion of `PaperLib.LinearRelation.deficiencyGraphMinus`. -/
theorem deficiencyGraphMinus_def (T : Submodule ℂ (H × H)) :
    deficiencyGraphMinus T =
      (deficiencyMinus T).map
        ((LinearMap.id (R := ℂ) (M := H)).prod ((-Complex.I) • LinearMap.id)) := by rfl

@[simp, grind =]
theorem mem_deficiencyGraphMinus_iff {T : Submodule ℂ (H × H)} {p : H × H} :
    p ∈ deficiencyGraphMinus T ↔ p.1 ∈ deficiencyMinus T ∧ p.2 = (-Complex.I) • p.1 := by
  rw [deficiencyGraphMinus_def, Submodule.mem_map]
  refine ⟨fun ⟨v, hv, hp⟩ ↦ ?_, fun ⟨hp1, hp2⟩ ↦ ⟨p.1, hp1, Prod.ext rfl hp2.symm⟩⟩
  subst hp; exact ⟨hv, rfl⟩

theorem deficiencyGraphPlus_le_adjoint (T : Submodule ℂ (H × H)) :
    deficiencyGraphPlus T ≤ T.adjoint := by
  intro p hp; obtain ⟨hp1, hp2⟩ := mem_deficiencyGraphPlus_iff.mp hp
  have hp_eq : p = (p.1, Complex.I • p.1) := Prod.ext rfl hp2
  rw [hp_eq]; exact mem_deficiencyPlus_iff.mp hp1

theorem deficiencyGraphMinus_le_adjoint (T : Submodule ℂ (H × H)) :
    deficiencyGraphMinus T ≤ T.adjoint := by
  intro p hp; obtain ⟨hp1, hp2⟩ := mem_deficiencyGraphMinus_iff.mp hp
  have hp_eq : p = (p.1, (-Complex.I) • p.1) := Prod.ext rfl hp2
  rw [hp_eq]; exact mem_deficiencyMinus_iff.mp hp1

private lemma prodL2_inner (x y : H × H) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℂ = ⟪x.1, y.1⟫_ℂ + ⟪x.2, y.2⟫_ℂ := rfl

/-- Any element of `T` is orthogonal to `M_+(T)` in the `WithLp 2 (H × H)` graph inner product. -/
theorem graphInner_eq_zero_of_mem_mem_deficiencyGraphPlus {T : Submodule ℂ (H × H)}
    {t p : H × H} (ht : t ∈ T) (hp : p ∈ deficiencyGraphPlus T) :
    ⟪WithLp.toLp 2 t, WithLp.toLp 2 p⟫_ℂ = 0 := by
  obtain ⟨hp1, hp2⟩ := mem_deficiencyGraphPlus_iff.mp hp
  have hadj := mem_adjoint_iff_forall_boundaryForm.mp (mem_deficiencyPlus_iff.mp hp1) t ht
  rw [boundaryForm_def, inner_smul_left, Complex.conj_I] at hadj
  have hadj' := congrArg (starRingEnd ℂ) hadj
  simp only [map_sub, map_mul, map_neg, Complex.conj_I, neg_neg, inner_conj_symm, map_zero] at hadj'
  rw [prodL2_inner, hp2, inner_smul_right]
  linear_combination -Complex.I * hadj' + ⟪t.1, p.1⟫_ℂ * Complex.I_sq

/-- Any element of `T` is orthogonal to `M_-(T)` in the `WithLp 2 (H × H)` graph inner product. -/
theorem graphInner_eq_zero_of_mem_mem_deficiencyGraphMinus {T : Submodule ℂ (H × H)}
    {t q : H × H} (ht : t ∈ T) (hq : q ∈ deficiencyGraphMinus T) :
    ⟪WithLp.toLp 2 t, WithLp.toLp 2 q⟫_ℂ = 0 := by
  obtain ⟨hq1, hq2⟩ := mem_deficiencyGraphMinus_iff.mp hq
  have hadj := mem_adjoint_iff_forall_boundaryForm.mp (mem_deficiencyMinus_iff.mp hq1) t ht
  rw [boundaryForm_def, inner_smul_left, map_neg, Complex.conj_I, neg_neg] at hadj
  have hadj' := congrArg (starRingEnd ℂ) hadj
  simp only [map_sub, map_mul, Complex.conj_I, inner_conj_symm, map_zero] at hadj'
  rw [prodL2_inner, hq2, inner_smul_right]
  linear_combination Complex.I * hadj' + ⟪t.1, q.1⟫_ℂ * Complex.I_sq

/-- `M_+(T)` and `M_-(T)` are mutually orthogonal in the `WithLp 2 (H × H)` graph inner product.
-/
theorem graphInner_eq_zero_of_mem_deficiencyGraphPlus_mem_deficiencyGraphMinus
    {T : Submodule ℂ (H × H)} {p q : H × H}
    (hp : p ∈ deficiencyGraphPlus T) (hq : q ∈ deficiencyGraphMinus T) :
    ⟪WithLp.toLp 2 p, WithLp.toLp 2 q⟫_ℂ = 0 := by
  obtain ⟨_, hp2⟩ := mem_deficiencyGraphPlus_iff.mp hp
  obtain ⟨_, hq2⟩ := mem_deficiencyGraphMinus_iff.mp hq
  rw [prodL2_inner, hp2, hq2, inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf; rw [Complex.I_sq]; ring

private lemma decomp_adjoint_eq_zero_of_sum_eq_zero {T : Submodule ℂ (H × H)}
    {t : T} {u : deficiencyPlus T} {v : deficiencyMinus T}
    (hsum : (t : H × H) + ((u : H), Complex.I • (u : H)) +
      ((v : H), (-Complex.I) • (v : H)) = 0) : t = 0 ∧ u = 0 ∧ v = 0 := by
  let a : WithLp 2 (H × H) := WithLp.toLp 2 (t : H × H)
  let b : WithLp 2 (H × H) := WithLp.toLp 2 ((u : H), Complex.I • (u : H))
  let c : WithLp 2 (H × H) := WithLp.toLp 2 ((v : H), (-Complex.I) • (v : H))
  have habc : a + b + c = 0 := (WithLp.equiv 2 (H × H)).injective (by simpa [a, b, c] using hsum)
  have hu_mem : ((u : H), Complex.I • (u : H)) ∈ deficiencyGraphPlus T :=
    mem_deficiencyGraphPlus_iff.mpr ⟨u.2, rfl⟩
  have hv_mem : ((v : H), (-Complex.I) • (v : H)) ∈ deficiencyGraphMinus T :=
    mem_deficiencyGraphMinus_iff.mpr ⟨v.2, rfl⟩
  have hab := graphInner_eq_zero_of_mem_mem_deficiencyGraphPlus t.2 hu_mem
  have hac := graphInner_eq_zero_of_mem_mem_deficiencyGraphMinus t.2 hv_mem
  have hbc := graphInner_eq_zero_of_mem_deficiencyGraphPlus_mem_deficiencyGraphMinus hu_mem hv_mem
  have horth0 : ∀ x y z : WithLp 2 (H × H),
      x + y + z = 0 → ⟪x, y⟫_ℂ = 0 → ⟪x, z⟫_ℂ = 0 → x = 0 := fun x y z h hxy hxz ↦ by
    have hi := congrArg (inner ℂ x) h
    simp only [inner_add_right, inner_zero_right, hxy, hxz, add_zero] at hi
    exact inner_self_eq_zero.mp hi
  exact ⟨Subtype.ext (congrArg WithLp.ofLp (horth0 a b c habc hab hac)),
    Subtype.ext (congrArg (Prod.fst ∘ WithLp.ofLp) (horth0 b a c (by rw [← habc]; abel)
      (by rw [← inner_conj_symm, hab, map_zero]) hbc)),
    Subtype.ext (congrArg (Prod.fst ∘ WithLp.ofLp) (horth0 c a b (by rw [← habc]; abel)
      (by rw [← inner_conj_symm, hac, map_zero]) (by rw [← inner_conj_symm, hbc, map_zero])))⟩

private lemma exists_decomp_adjoint_aux [CompleteSpace H] {T : Submodule ℂ (H × H)}
    (hcl : IsClosed (T : Set (H × H))) (hT : IsHermitian T) {γ : H × H} (hγ : γ ∈ T.adjoint) :
    ∃ (t : T) (u : deficiencyPlus T) (v : deficiencyMinus T),
      γ = (t : H × H) + ((u : H), Complex.I • (u : H)) +
        ((v : H), (-Complex.I) • (v : H)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ H H
  let K : Submodule ℂ (WithLp 2 (H × H)) := T.comap e.toLinearMap
  let _ : CompleteSpace K := (hcl.preimage e.continuous).completeSpace_coe
  let p := K.starProjection (e.symm γ); have htT : e p ∈ T := K.starProjection_apply_mem (e.symm γ)
  let δ : H × H := γ - e p
  have hδ_adj : δ ∈ T.adjoint := T.adjoint.sub_mem hγ ((isHermitian_def T).mp hT htT)
  have hδ_orth : e.symm δ ∈ Kᗮ := by
    have hsub : e.symm γ - p ∈ Kᗮ := K.sub_starProjection_mem_orthogonal (e.symm γ)
    simpa [δ, map_sub] using hsub
  have hrel : ∀ x x' : H, (x, x') ∈ T →
      ⟪δ.1, x⟫_ℂ + ⟪δ.2, x'⟫_ℂ = 0 ∧ ⟪δ.2, x⟫_ℂ - ⟪δ.1, x'⟫_ℂ = 0 := fun x x' hx ↦ by
    have hxK : e.symm (x, x') ∈ K := by
      change e (e.symm (x, x')) ∈ T; rw [e.apply_symm_apply]; exact hx
    have horth := (Submodule.mem_orthogonal' K (e.symm δ)).mp hδ_orth (e.symm (x, x')) hxK
    have horth' : ⟪δ.1, x⟫_ℂ + ⟪δ.2, x'⟫_ℂ = 0 := by
      have h1 := prodL2_inner δ (x, x')
      change ⟪WithLp.toLp 2 δ, WithLp.toLp 2 (x, x')⟫_ℂ = 0 at horth
      rw [horth] at h1; exact h1.symm
    have hadj := mem_adjoint_iff_forall_boundaryForm.mp hδ_adj (x, x') hx
    rw [boundaryForm_def] at hadj; exact ⟨horth', hadj⟩
  let u₀ : H := δ.2 + Complex.I • δ.1; let v₀ : H := δ.2 - Complex.I • δ.1
  have hu₀ : u₀ ∈ deficiencyPlus T := by
    rw [mem_deficiencyPlus_iff, mem_adjoint_iff_forall_boundaryForm]
    rintro ⟨x, x'⟩ hx; obtain ⟨h1, h2⟩ := hrel x x' hx
    rw [boundaryForm_apply]; simp only [u₀, inner_add_left, inner_smul_left, Complex.conj_I]
    linear_combination -h1 + (-Complex.I) * h2 + ⟪δ.1, x⟫_ℂ * Complex.I_sq
  have hv₀ : v₀ ∈ deficiencyMinus T := by
    rw [mem_deficiencyMinus_iff, mem_adjoint_iff_forall_boundaryForm]
    rintro ⟨x, x'⟩ hx; obtain ⟨h1, h2⟩ := hrel x x' hx
    rw [boundaryForm_apply]
    simp only [v₀, inner_sub_left, inner_smul_left, map_neg, Complex.conj_I, neg_neg]
    linear_combination -h1 + Complex.I * h2 + ⟪δ.1, x⟫_ℂ * Complex.I_sq
  let c : ℂ := (2 * Complex.I)⁻¹
  have hc : 2 * Complex.I * c = 1 := mul_inv_cancel₀ (by simp [Complex.I_ne_zero])
  refine ⟨⟨e p, htT⟩, ⟨c • u₀, (deficiencyPlus T).smul_mem c hu₀⟩,
    ⟨(-c) • v₀, (deficiencyMinus T).smul_mem (-c) hv₀⟩, ?_⟩
  have hγ_eq : (e p) + δ = γ := add_sub_cancel _ _
  have hδ1 : c • u₀ + (-c) • v₀ = δ.1 := by
    simp only [u₀, v₀, smul_add, smul_sub, neg_smul, smul_smul]
    have hI : (c * Complex.I) • δ.1 - (-c * Complex.I) • δ.1 = (2 * Complex.I * c) • δ.1 := by
      rw [neg_mul, neg_smul, sub_neg_eq_add, ← add_smul]; congr 1; ring
    calc c • δ.2 + (c * Complex.I) • δ.1 + (-(c • δ.2) - (-c * Complex.I) • δ.1)
        = (c • δ.2 + -(c • δ.2)) + ((c * Complex.I) • δ.1 - (-c * Complex.I) • δ.1) := by abel
      _ = δ.1 := by rw [add_neg_cancel, zero_add, hI, hc, one_smul]
  have hδ2 : Complex.I • (c • u₀) + (-Complex.I) • ((-c) • v₀) = δ.2 := by
    simp only [u₀, v₀, smul_add, smul_sub, neg_smul, smul_smul]
    have hI1 : Complex.I * (c * Complex.I) = -c := by linear_combination c * Complex.I_sq
    have hI2 : (-Complex.I) * (-c * Complex.I) = -c := by linear_combination c * Complex.I_sq
    rw [hI1, hI2, neg_smul, smul_neg, neg_neg, smul_smul, sub_neg_eq_add]
    have h2c : (Complex.I * c) • δ.2 + (Complex.I * c) • δ.2 = (2 * Complex.I * c) • δ.2 := by
      rw [← add_smul]; congr 1; ring
    calc (Complex.I * c) • δ.2 + -(c • δ.1) + ((Complex.I * c) • δ.2 + c • δ.1)
        = ((Complex.I * c) • δ.2 + (Complex.I * c) • δ.2) + (-(c • δ.1) + c • δ.1) := by abel
      _ = δ.2 := by rw [h2c, neg_add_cancel, add_zero, hc, one_smul]
  ext
  · have h1 : γ.1 = (e p).1 + δ.1 := by rw [← hγ_eq]; rfl
    rw [h1, ← hδ1]; simp only [Prod.fst_add, add_assoc]
  · have h2 : γ.2 = (e p).2 + δ.2 := by rw [← hγ_eq]; rfl
    rw [h2, ← hδ2]; simp only [Prod.snd_add, add_assoc]

/-- **Von Neumann orthogonal decomposition of `T†` (submodule form).** For a closed Hermitian
linear relation `T` on a complex Hilbert space `H`, `T† = T ⊔ M_+(T) ⊔ M_-(T)`. -/
theorem adjoint_eq_sup_deficiency [CompleteSpace H] {T : Submodule ℂ (H × H)}
    (hcl : IsClosed (T : Set (H × H))) (hT : IsHermitian T) :
    T.adjoint = T ⊔ deficiencyGraphPlus T ⊔ deficiencyGraphMinus T := by
  refine le_antisymm (fun γ hγ ↦ ?_)
    (sup_le (sup_le ((isHermitian_def T).mp hT) (deficiencyGraphPlus_le_adjoint T))
      (deficiencyGraphMinus_le_adjoint T))
  obtain ⟨t, u, v, heq⟩ := exists_decomp_adjoint_aux hcl hT hγ; rw [heq]
  exact Submodule.add_mem_sup
    (Submodule.add_mem_sup t.2 (mem_deficiencyGraphPlus_iff.mpr ⟨u.2, rfl⟩))
    (mem_deficiencyGraphMinus_iff.mpr ⟨v.2, rfl⟩)

/-- **Von Neumann orthogonal decomposition of `T†` (unique decomposition).** Every element
`γ ∈ T†` of a closed Hermitian linear relation `T` decomposes uniquely as
`γ = t + (u, i u) + (v, -i v)` with `t ∈ T`, `u ∈ K_+(T)`, and `v ∈ K_-(T)`. -/
theorem existsUnique_decomp_adjoint [CompleteSpace H] {T : Submodule ℂ (H × H)}
    (hcl : IsClosed (T : Set (H × H))) (hT : IsHermitian T) (γ : T.adjoint) :
    ∃! p : T × deficiencyPlus T × deficiencyMinus T,
      (γ : H × H) = (p.1 : H × H) + ((p.2.1 : H), Complex.I • (p.2.1 : H)) +
        ((p.2.2 : H), (-Complex.I) • (p.2.2 : H)) := by
  obtain ⟨t, u, v, heq⟩ := exists_decomp_adjoint_aux hcl hT γ.2
  refine ⟨⟨t, u, v⟩, heq, fun ⟨t', u', v'⟩ h' ↦ ?_⟩
  have hdiff : ((t' - t : T) : H × H) +
      (((u' - u : deficiencyPlus T) : H), Complex.I • ((u' - u : deficiencyPlus T) : H)) +
      (((v' - v : deficiencyMinus T) : H),
        (-Complex.I) • ((v' - v : deficiencyMinus T) : H)) = 0 := by
    have hsub : ((t' : H × H) + ((u' : H), Complex.I • (u' : H)) +
          ((v' : H), (-Complex.I) • (v' : H))) -
        ((t : H × H) + ((u : H), Complex.I • (u : H)) +
          ((v : H), (-Complex.I) • (v : H))) = 0 := by rw [← h', ← heq, sub_self]
    convert hsub using 1; ext <;> simp [smul_sub] <;> abel
  obtain ⟨ht0, hu0, hv0⟩ := decomp_adjoint_eq_zero_of_sum_eq_zero hdiff
  exact Prod.ext (sub_eq_zero.mp ht0) (Prod.ext (sub_eq_zero.mp hu0) (sub_eq_zero.mp hv0))

/-- **Pairwise graph-orthogonal decomposition of `T†`.** Every `γ ∈ T†` decomposes into
`t ∈ T`, `(u, i u) ∈ M_+(T)`, and `(v, -i v) ∈ M_-(T)` pairwise orthogonal in `WithLp 2 (H × H)`.
-/
theorem exists_decomp_adjoint_orthogonal [CompleteSpace H] {T : Submodule ℂ (H × H)}
    (hcl : IsClosed (T : Set (H × H))) (hT : IsHermitian T) {γ : H × H} (hγ : γ ∈ T.adjoint) :
    ∃ (t : H × H) (u v : H),
      t ∈ T ∧ u ∈ deficiencyPlus T ∧ v ∈ deficiencyMinus T ∧
      γ = t + (u, Complex.I • u) + (v, (-Complex.I) • v) ∧
      ⟪WithLp.toLp 2 t, WithLp.toLp 2 (u, Complex.I • u)⟫_ℂ = 0 ∧
      ⟪WithLp.toLp 2 t, WithLp.toLp 2 (v, (-Complex.I) • v)⟫_ℂ = 0 ∧
      ⟪WithLp.toLp 2 (u, Complex.I • u), WithLp.toLp 2 (v, (-Complex.I) • v)⟫_ℂ = 0 := by
  obtain ⟨t, u, v, heq⟩ := exists_decomp_adjoint_aux hcl hT hγ
  refine ⟨t, u, v, t.2, u.2, v.2, heq,
    graphInner_eq_zero_of_mem_mem_deficiencyGraphPlus t.2
      (mem_deficiencyGraphPlus_iff.mpr ⟨u.2, rfl⟩),
    graphInner_eq_zero_of_mem_mem_deficiencyGraphMinus t.2
      (mem_deficiencyGraphMinus_iff.mpr ⟨v.2, rfl⟩),
    graphInner_eq_zero_of_mem_deficiencyGraphPlus_mem_deficiencyGraphMinus
      (mem_deficiencyGraphPlus_iff.mpr ⟨u.2, rfl⟩) (mem_deficiencyGraphMinus_iff.mpr ⟨v.2, rfl⟩)⟩

private lemma boundaryForm_add_left (p₁ p₂ q : H × H) :
    boundaryForm (𝕜 := ℂ) (p₁ + p₂) q =
      boundaryForm (𝕜 := ℂ) p₁ q + boundaryForm (𝕜 := ℂ) p₂ q := by
  simp only [boundaryForm_def, Prod.fst_add, Prod.snd_add, inner_add_right]; ring

private lemma boundaryForm_add_right (p q₁ q₂ : H × H) :
    boundaryForm (𝕜 := ℂ) p (q₁ + q₂) =
      boundaryForm (𝕜 := ℂ) p q₁ + boundaryForm (𝕜 := ℂ) p q₂ := by
  simp only [boundaryForm_def, Prod.fst_add, Prod.snd_add, inner_add_left]; ring

private lemma boundaryForm_eq_zero_of_mem_adjoint {T : Submodule ℂ (H × H)} {p q : H × H}
    (hp : p ∈ T.adjoint) (hq : q ∈ T) : boundaryForm (𝕜 := ℂ) p q = 0 := by
  rw [boundaryForm_skew, mem_adjoint_iff_forall_boundaryForm.mp hp q hq, map_zero, neg_zero]

/-- **Boundary form on `T†` in von Neumann coordinates.** For a Hermitian relation `T` and any
decompositions `γⱼ = tⱼ + (uⱼ, i uⱼ) + (vⱼ, -i vⱼ)` with `tⱼ ∈ T`, `uⱼ ∈ K_+(T)`, and
`vⱼ ∈ K_-(T)`, we have `[γ₁ : γ₂] = 2i (⟪v₂, v₁⟫ - ⟪u₂, u₁⟫)`. -/
theorem boundaryForm_decomp {T : Submodule ℂ (H × H)} (hT : IsHermitian T)
    {γ₁ γ₂ t₁ t₂ : H × H} {u₁ u₂ v₁ v₂ : H}
    (ht₁ : t₁ ∈ T) (hu₁ : u₁ ∈ deficiencyPlus T) (hv₁ : v₁ ∈ deficiencyMinus T)
    (ht₂ : t₂ ∈ T) (hu₂ : u₂ ∈ deficiencyPlus T) (hv₂ : v₂ ∈ deficiencyMinus T)
    (hγ₁ : γ₁ = t₁ + (u₁, Complex.I • u₁) + (v₁, (-Complex.I) • v₁))
    (hγ₂ : γ₂ = t₂ + (u₂, Complex.I • u₂) + (v₂, (-Complex.I) • v₂)) :
    boundaryForm (𝕜 := ℂ) γ₁ γ₂ = 2 * Complex.I * (⟪v₂, v₁⟫_ℂ - ⟪u₂, u₁⟫_ℂ) := by
  have hp₁ : (u₁, Complex.I • u₁) ∈ T.adjoint := mem_deficiencyPlus_iff.mp hu₁
  have hm₁ : (v₁, (-Complex.I) • v₁) ∈ T.adjoint := mem_deficiencyMinus_iff.mp hv₁
  have hp₂ : (u₂, Complex.I • u₂) ∈ T.adjoint := mem_deficiencyPlus_iff.mp hu₂
  have hm₂ : (v₂, (-Complex.I) • v₂) ∈ T.adjoint := mem_deficiencyMinus_iff.mp hv₂
  rw [hγ₁, hγ₂]
  simp only [boundaryForm_add_left, boundaryForm_add_right,
    isHermitian_iff_boundaryForm.mp hT t₁ ht₁ t₂ ht₂,
    mem_adjoint_iff_forall_boundaryForm.mp hp₂ t₁ ht₁,
    mem_adjoint_iff_forall_boundaryForm.mp hm₂ t₁ ht₁,
    boundaryForm_eq_zero_of_mem_adjoint hp₁ ht₂,
    boundaryForm_eq_zero_of_mem_adjoint hm₁ ht₂]
  simp only [boundaryForm_apply, inner_smul_left, inner_smul_right, map_neg, Complex.conj_I,
    neg_neg]
  ring

end VonNeumannDecomposition

/-! ### Unitary parametrization and Coddington's self-adjoint extension theorem -/

section Coddington

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The self-adjoint extension `T ⊕ {(u + U u, i u - i U u) | u ∈ K_+(T)}` associated with a
unitary isomorphism `U : K_+(T) ≃ₗᵢ[ℂ] K_-(T)`. -/
def unitaryExtension (T : Submodule ℂ (H × H)) (U : deficiencyPlus T ≃ₗᵢ[ℂ] deficiencyMinus T) :
    Submodule ℂ (H × H) where
  carrier := {γ : H × H | ∃ (t : T) (u : deficiencyPlus T),
    γ = (t : H × H) + ((u : H), Complex.I • (u : H)) +
      ((U u : H), (-Complex.I) • (U u : H))}
  zero_mem' := ⟨0, 0, by ext <;> simp⟩
  add_mem' := by
    rintro γ₁ γ₂ ⟨t₁, u₁, rfl⟩ ⟨t₂, u₂, rfl⟩; refine ⟨t₁ + t₂, u₁ + u₂, ?_⟩
    simp only [Submodule.coe_add, map_add, smul_add]; ext <;> simp <;> abel
  smul_mem' := by
    rintro c γ ⟨t, u, rfl⟩; refine ⟨c • t, c • u, ?_⟩
    simp only [SetLike.val_smul, map_smul, smul_add]; ext <;> simp [smul_smul, mul_comm c]

/-- Definitional expansion of `PaperLib.LinearRelation.unitaryExtension`. -/
theorem unitaryExtension_def (T : Submodule ℂ (H × H))
    (U : deficiencyPlus T ≃ₗᵢ[ℂ] deficiencyMinus T) :
    (unitaryExtension T U : Set (H × H)) =
      {γ : H × H | ∃ (t : T) (u : deficiencyPlus T),
        γ = (t : H × H) + ((u : H), Complex.I • (u : H)) +
          ((U u : H), (-Complex.I) • (U u : H))} := by rfl

@[grind =]
theorem mem_unitaryExtension_iff {T : Submodule ℂ (H × H)}
    {U : deficiencyPlus T ≃ₗᵢ[ℂ] deficiencyMinus T} {γ : H × H} :
    γ ∈ unitaryExtension T U ↔
      ∃ (t : T) (u : deficiencyPlus T),
        γ = (t : H × H) + ((u : H), Complex.I • (u : H)) +
          ((U u : H), (-Complex.I) • (U u : H)) := by rfl

theorem le_unitaryExtension (T : Submodule ℂ (H × H))
    (U : deficiencyPlus T ≃ₗᵢ[ℂ] deficiencyMinus T) : T ≤ unitaryExtension T U := fun t ht ↦
  mem_unitaryExtension_iff.mpr ⟨⟨t, ht⟩, 0, by ext <;> simp⟩

theorem unitaryExtension_le_adjoint {T : Submodule ℂ (H × H)} (hT : IsHermitian T)
    (U : deficiencyPlus T ≃ₗᵢ[ℂ] deficiencyMinus T) : unitaryExtension T U ≤ T.adjoint := by
  rintro γ hγ; obtain ⟨t, u, rfl⟩ := mem_unitaryExtension_iff.mp hγ
  exact T.adjoint.add_mem (T.adjoint.add_mem ((isHermitian_def T).mp hT t.2)
    (mem_deficiencyPlus_iff.mp u.2)) (mem_deficiencyMinus_iff.mp (U u).2)

instance instCompleteSpaceDeficiencyPlus [CompleteSpace H] (T : Submodule ℂ (H × H)) :
    CompleteSpace (deficiencyPlus T) :=
  (show IsClosed (deficiencyPlus T : Set H) by
    rw [deficiencyPlus_eq_deficiencySubspace]; exact isClosed_deficiencySubspace T Complex.I
  ).completeSpace_coe

instance instCompleteSpaceDeficiencyMinus [CompleteSpace H] (T : Submodule ℂ (H × H)) :
    CompleteSpace (deficiencyMinus T) :=
  (show IsClosed (deficiencyMinus T : Set H) by
    rw [deficiencyMinus_eq_deficiencySubspace]; exact isClosed_deficiencySubspace T (-Complex.I)
  ).completeSpace_coe

/-- Every `unitaryExtension T U` of a closed Hermitian relation `T` is self-adjoint. -/
theorem isSelfAdjointRel_unitaryExtension [CompleteSpace H] {T : Submodule ℂ (H × H)}
    (hcl : IsClosed (T : Set (H × H))) (hT : IsHermitian T)
    (U : deficiencyPlus T ≃ₗᵢ[ℂ] deficiencyMinus T) :
    IsSelfAdjointRel (unitaryExtension T U) := by
  rw [isSelfAdjointRel_def]; refine le_antisymm (fun γ hγ ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨t, u, v, ht, hu, hv, rfl, -, -, -⟩ :=
      exists_decomp_adjoint_orthogonal hcl hT (adjoint_antitone (le_unitaryExtension T U) hγ)
    obtain ⟨w, hw⟩ := U.surjective (⟨v, hv⟩ - U ⟨u, hu⟩)
    let η : H × H := 0 + ((w : H), Complex.I • (w : H)) +
      ((U w : H), (-Complex.I) • (U w : H))
    have hbf := mem_adjoint_iff_forall_boundaryForm.mp hγ η
      (mem_unitaryExtension_iff.mpr ⟨0, w, rfl⟩)
    rw [boundaryForm_skew, show η = 0 + ((w : H), Complex.I • (w : H)) +
      ((U w : H), (-Complex.I) • (U w : H)) from rfl,
      boundaryForm_decomp hT ht hu hv T.zero_mem w.2 (U w).2 rfl rfl,
      neg_eq_zero, map_eq_zero] at hbf
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    have hinner := (mul_eq_zero.mp hbf).resolve_left h2I
    change ⟪U w, (⟨v, hv⟩ : deficiencyMinus T)⟫_ℂ - ⟪w, (⟨u, hu⟩ : deficiencyPlus T)⟫_ℂ = 0
      at hinner
    rw [← U.inner_map_map w ⟨u, hu⟩, ← inner_sub_right, hw, inner_self_eq_zero, sub_eq_zero]
      at hinner
    have hv_eq : v = (U ⟨u, hu⟩ : H) := congrArg Subtype.val hinner
    refine mem_unitaryExtension_iff.mpr ⟨⟨t, ht⟩, ⟨u, hu⟩, ?_⟩
    dsimp only; rw [hv_eq]
  · rw [mem_adjoint_iff_forall_boundaryForm]; intro q hq
    obtain ⟨t₁, u₁, rfl⟩ := mem_unitaryExtension_iff.mp hq
    obtain ⟨t₂, u₂, rfl⟩ := mem_unitaryExtension_iff.mp hp
    rw [boundaryForm_decomp hT t₁.2 u₁.2 (U u₁).2 t₂.2 u₂.2 (U u₂).2 rfl rfl]
    have hin : ⟪(U u₂ : H), (U u₁ : H)⟫_ℂ = ⟪(u₂ : H), (u₁ : H)⟫_ℂ := U.inner_map_map u₂ u₁
    rw [hin, sub_self, mul_zero]

/-- Every self-adjoint extension `T₁` of a closed Hermitian relation `T` is of the form
`unitaryExtension T U` for some unitary isomorphism `U : K_+(T) ≃ₗᵢ[ℂ] K_-(T)`. -/
theorem exists_unitaryExtension_of_isSelfAdjointRel [CompleteSpace H] {T T₁ : Submodule ℂ (H × H)}
    (hcl : IsClosed (T : Set (H × H))) (hT : IsHermitian T)
    (hTT₁ : T ≤ T₁) (hT₁ : IsSelfAdjointRel T₁) :
    ∃ U : deficiencyPlus T ≃ₗᵢ[ℂ] deficiencyMinus T, T₁ = unitaryExtension T U := by
  rw [isSelfAdjointRel_def] at hT₁
  have hT₁_closed : IsClosed (T₁ : Set (H × H)) := by rw [← hT₁]; exact isClosed_adjoint T₁
  have hT₁_herm : IsHermitian T₁ := isHermitian_iff_boundaryForm.mpr fun p hp q hq ↦ by
    rw [← hT₁] at hq; exact mem_adjoint_iff_forall_boundaryForm.mp hq p hp
  have hT₁_adj : T₁ ≤ T.adjoint := hT₁ ▸ adjoint_antitone hTT₁
  let W : Submodule ℂ (deficiencyPlus T) :=
    { carrier := {u : deficiencyPlus T | ∃ v : deficiencyMinus T,
        ((u : H), Complex.I • (u : H)) + ((v : H), (-Complex.I) • (v : H)) ∈ T₁}
      zero_mem' := ⟨0, by convert T₁.zero_mem using 1; ext <;> simp⟩
      add_mem' := by
        rintro u₁ u₂ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩; refine ⟨v₁ + v₂, ?_⟩
        convert T₁.add_mem hv₁ hv₂ using 1; ext <;> simp [smul_add] <;> abel
      smul_mem' := by
        rintro c u ⟨v, hv⟩; refine ⟨c • v, ?_⟩
        convert T₁.smul_mem c hv using 1; ext <;> simp [smul_smul, mul_comm c] }
  have hnorm_eq : ∀ {u : deficiencyPlus T} {v : deficiencyMinus T},
      ((u : H), Complex.I • (u : H)) + ((v : H), (-Complex.I) • (v : H)) ∈ T₁ →
      ‖v‖ = ‖u‖ := fun {u v} huv ↦ by
    let p0 : H × H := 0 + ((u : H), Complex.I • (u : H)) + ((v : H), (-Complex.I) • (v : H))
    have hp0 : p0 ∈ T₁ := by simpa [p0] using huv
    have hbf := isHermitian_iff_boundaryForm.mp hT₁_herm p0 hp0 p0 hp0
    rw [boundaryForm_decomp hT T.zero_mem u.2 v.2 T.zero_mem u.2 v.2 rfl rfl] at hbf
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    have hin : ⟪(v : H), (v : H)⟫_ℂ = ⟪(u : H), (u : H)⟫_ℂ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hbf).resolve_left h2I)
    have hre := congrArg RCLike.re hin
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
    exact (sq_eq_sq₀ (norm_nonneg v) (norm_nonneg u)).mp hre
  have huniq_v : ∀ (u : deficiencyPlus T) (v₁ v₂ : deficiencyMinus T),
      ((u : H), Complex.I • (u : H)) + ((v₁ : H), (-Complex.I) • (v₁ : H)) ∈ T₁ →
      ((u : H), Complex.I • (u : H)) + ((v₂ : H), (-Complex.I) • (v₂ : H)) ∈ T₁ →
      v₁ = v₂ := fun u v₁ v₂ h₁ h₂ ↦ by
    have hsub : (((0 : deficiencyPlus T) : H), Complex.I • ((0 : deficiencyPlus T) : H)) +
        (((v₁ - v₂ : deficiencyMinus T) : H),
          (-Complex.I) • ((v₁ - v₂ : deficiencyMinus T) : H)) ∈ T₁ := by
      convert T₁.sub_mem h₁ h₂ using 1; ext <;> simp [smul_sub]
    have hn := hnorm_eq hsub; rw [norm_zero, norm_eq_zero] at hn; exact sub_eq_zero.mp hn
  let U₀ : W →ₗᵢ[ℂ] deficiencyMinus T :=
    { toFun := fun u ↦ u.2.choose
      map_add' := fun u₁ u₂ ↦ by
        refine huniq_v (u₁ + u₂ : deficiencyPlus T) _ (u₁.2.choose + u₂.2.choose)
          (u₁ + u₂).2.choose_spec ?_
        convert T₁.add_mem u₁.2.choose_spec u₂.2.choose_spec using 1
        ext <;> simp [smul_add] <;> abel
      map_smul' := fun c u ↦ by
        refine huniq_v (c • u : deficiencyPlus T) _ (c • u.2.choose)
          (c • u).2.choose_spec ?_
        convert T₁.smul_mem c u.2.choose_spec using 1
        ext <;> simp [smul_smul, mul_comm c]
      norm_map' := fun u ↦ hnorm_eq u.2.choose_spec }
  have hU₀_mem : ∀ u : W,
      (((u : deficiencyPlus T) : H), Complex.I • ((u : deficiencyPlus T) : H)) +
        ((U₀ u : H), (-Complex.I) • (U₀ u : H)) ∈ T₁ := fun u ↦ u.2.choose_spec
  have hW_closed : IsClosed (W : Set (deficiencyPlus T)) := by
    rw [← isSeqClosed_iff_isClosed]; intro un u hun hlim
    have hcauchy : CauchySeq (fun n ↦ U₀ ⟨un n, hun n⟩) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [U₀.dist_map ⟨un m, hun m⟩ ⟨un n, hun n⟩]; exact hN m hm n hn
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨v, ?_⟩
    let Φ : deficiencyPlus T × deficiencyMinus T → H × H := fun p ↦
      ((p.1 : H), Complex.I • (p.1 : H)) + ((p.2 : H), (-Complex.I) • (p.2 : H))
    have hΦ_cont : Continuous Φ :=
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_const.smul (continuous_subtype_val.comp continuous_fst))).add
      ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_const.smul (continuous_subtype_val.comp continuous_snd)))
    exact hT₁_closed.mem_of_tendsto (hΦ_cont.continuousAt.tendsto.comp (hlim.prodMk_nhds hv))
      (Filter.Eventually.of_forall fun n ↦ hU₀_mem ⟨un n, hun n⟩)
  let _ : CompleteSpace W := hW_closed.completeSpace_coe
  let _ : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have hdecomp_mem : ∀ {γ t : H × H} {u v : H}, t ∈ T → (hu : u ∈ deficiencyPlus T) →
      (hv : v ∈ deficiencyMinus T) →
      γ = t + (u, Complex.I • u) + (v, (-Complex.I) • v) → γ ∈ T₁ →
      (((⟨u, hu⟩ : deficiencyPlus T) : H),
        Complex.I • ((⟨u, hu⟩ : deficiencyPlus T) : H)) +
        (((⟨v, hv⟩ : deficiencyMinus T) : H),
        (-Complex.I) • ((⟨v, hv⟩ : deficiencyMinus T) : H)) ∈ T₁ := by
    intro γ t u v ht hu hv rfl hγ
    convert T₁.sub_mem hγ (hTT₁ ht) using 1; ext <;> simp <;> abel
  have hW_top : W = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]; intro w hw
    have hadj : ((w : H), Complex.I • (w : H)) ∈ T₁.adjoint := by
      rw [mem_adjoint_iff_forall_boundaryForm]; intro γ hγ
      obtain ⟨t, u, v, ht, hu, hv, rfl, -, -, -⟩ :=
        exists_decomp_adjoint_orthogonal hcl hT (hT₁_adj hγ)
      have huW : (⟨u, hu⟩ : deficiencyPlus T) ∈ W := ⟨⟨v, hv⟩, hdecomp_mem ht hu hv rfl hγ⟩
      have hwu : ⟪(w : H), u⟫_ℂ = 0 := (Submodule.mem_orthogonal' W w).mp hw ⟨u, hu⟩ huW
      have hbf := boundaryForm_decomp hT ht hu hv T.zero_mem w.2 (deficiencyMinus T).zero_mem rfl
        (by ext <;> simp : ((w : H), Complex.I • (w : H)) =
          0 + ((w : H), Complex.I • (w : H)) + ((0 : H), (-Complex.I) • (0 : H)))
      rw [hbf, inner_zero_left, hwu, sub_self, mul_zero]
    rw [hT₁] at hadj
    have hwW : w ∈ W := ⟨0, by
      change ((w : H), Complex.I • (w : H)) + ((0 : H), (-Complex.I) • (0 : H)) ∈ T₁
      simpa using hadj⟩
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal' W w).mp hw w hwW)
  let eW : deficiencyPlus T ≃ₗᵢ[ℂ] W :=
    LinearIsometryEquiv.ofSurjective
      { toLinearMap :=
          { toFun := fun x ↦ ⟨x, hW_top ▸ trivial⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        norm_map' := fun _ ↦ rfl }
      (fun ⟨x, _⟩ ↦ ⟨x, rfl⟩)
  let U₁ : deficiencyPlus T →ₗᵢ[ℂ] deficiencyMinus T := U₀.comp eW.toLinearIsometry
  have hU₁_mem : ∀ u : deficiencyPlus T,
      ((u : H), Complex.I • (u : H)) + ((U₁ u : H), (-Complex.I) • (U₁ u : H)) ∈ T₁ := fun u ↦ by
    have huW : u ∈ W := hW_top ▸ trivial; have heq : eW u = ⟨u, huW⟩ := rfl
    change ((u : H), Complex.I • (u : H)) +
      ((U₀ (eW u) : H), (-Complex.I) • (U₀ (eW u) : H)) ∈ T₁
    rw [heq]; exact hU₀_mem ⟨u, huW⟩
  have hU₁_surj : Function.Surjective U₁ := by
    let R := LinearMap.range U₁.toLinearMap
    let _ : CompleteSpace R :=
      U₁.isometry.isUniformInducing.isComplete_range.isClosed.completeSpace_coe
    let _ : R.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace R
    change Function.Surjective U₁.toLinearMap
    rw [← LinearMap.range_eq_top, ← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro w hw
    have hadj : ((w : H), (-Complex.I) • (w : H)) ∈ T₁.adjoint := by
      rw [mem_adjoint_iff_forall_boundaryForm]; intro γ hγ
      obtain ⟨t, u, v, ht, hu, hv, rfl, -, -, -⟩ :=
        exists_decomp_adjoint_orthogonal hcl hT (hT₁_adj hγ)
      have hv_eq : (⟨v, hv⟩ : deficiencyMinus T) = U₁ ⟨u, hu⟩ :=
        huniq_v ⟨u, hu⟩ ⟨v, hv⟩ (U₁ ⟨u, hu⟩) (hdecomp_mem ht hu hv rfl hγ) (hU₁_mem ⟨u, hu⟩)
      have hvR : (⟨v, hv⟩ : deficiencyMinus T) ∈ R := ⟨⟨u, hu⟩, hv_eq.symm⟩
      have hwv : ⟪(w : H), v⟫_ℂ = 0 := (Submodule.mem_orthogonal' R w).mp hw ⟨v, hv⟩ hvR
      have hbf := boundaryForm_decomp hT ht hu hv T.zero_mem (deficiencyPlus T).zero_mem w.2 rfl
        (by ext <;> simp : ((w : H), (-Complex.I) • (w : H)) =
          0 + ((0 : H), Complex.I • (0 : H)) + ((w : H), (-Complex.I) • (w : H)))
      rw [hbf, hwv, inner_zero_left, sub_self, mul_zero]
    rw [hT₁] at hadj
    have h0w : (((0 : deficiencyPlus T) : H), Complex.I • ((0 : deficiencyPlus T) : H)) +
        ((w : H), (-Complex.I) • (w : H)) ∈ T₁ := by
      change ((0 : H), Complex.I • (0 : H)) + ((w : H), (-Complex.I) • (w : H)) ∈ T₁
      simpa using hadj
    have hw_eq : w = U₁ 0 := huniq_v 0 w (U₁ 0) h0w (hU₁_mem 0)
    rwa [map_zero] at hw_eq
  let U : deficiencyPlus T ≃ₗᵢ[ℂ] deficiencyMinus T :=
    LinearIsometryEquiv.ofSurjective U₁ hU₁_surj
  refine ⟨U, le_antisymm ?_ ?_⟩
  · intro γ hγ
    obtain ⟨t, u, v, ht, hu, hv, rfl, -, -, -⟩ :=
      exists_decomp_adjoint_orthogonal hcl hT (hT₁_adj hγ)
    have hv_eq : (⟨v, hv⟩ : deficiencyMinus T) = U ⟨u, hu⟩ :=
      huniq_v ⟨u, hu⟩ ⟨v, hv⟩ (U ⟨u, hu⟩) (hdecomp_mem ht hu hv rfl hγ) (hU₁_mem ⟨u, hu⟩)
    have hv_val : v = (U ⟨u, hu⟩ : H) := congrArg Subtype.val hv_eq
    exact mem_unitaryExtension_iff.mpr ⟨⟨t, ht⟩, ⟨u, hu⟩, by rw [hv_val]⟩
  · intro γ hγ
    obtain ⟨t, u, rfl⟩ := mem_unitaryExtension_iff.mp hγ
    rw [add_assoc]
    exact T₁.add_mem (hTT₁ t.2) (hU₁_mem u)

/-- **Coddington's self-adjoint extension theorem (unitary equivalence form).** A closed
Hermitian linear relation `T` on a complex Hilbert space `H` admits a self-adjoint extension if
and only if `K_+(T)` and `K_-(T)` are unitarily equivalent. -/
theorem exists_isSelfAdjointRel_extension_iff_nonempty_linearIsometryEquiv [CompleteSpace H]
    {T : Submodule ℂ (H × H)} (hcl : IsClosed (T : Set (H × H))) (hT : IsHermitian T) :
    (∃ T₁ : Submodule ℂ (H × H), T ≤ T₁ ∧ IsSelfAdjointRel T₁) ↔
      Nonempty (deficiencyPlus T ≃ₗᵢ[ℂ] deficiencyMinus T) := by
  refine ⟨fun ⟨T₁, hTT₁, hT₁⟩ ↦ ?_, fun ⟨U⟩ ↦ ?_⟩
  · obtain ⟨U, _⟩ := exists_unitaryExtension_of_isSelfAdjointRel hcl hT hTT₁ hT₁; exact ⟨U⟩
  · exact ⟨unitaryExtension T U, le_unitaryExtension T U,
      isSelfAdjointRel_unitaryExtension hcl hT U⟩

/-- **Coddington's self-adjoint extension theorem (Hilbert dimension form).** A closed Hermitian
linear relation `T` on a complex Hilbert space `H` admits a self-adjoint extension if and only if
`hilbertDim ℂ (deficiencyPlus T) = hilbertDim ℂ (deficiencyMinus T)`. -/
theorem exists_isSelfAdjointRel_extension_iff [CompleteSpace H]
    {T : Submodule ℂ (H × H)} (hcl : IsClosed (T : Set (H × H))) (hT : IsHermitian T) :
    (∃ T₁ : Submodule ℂ (H × H), T ≤ T₁ ∧ IsSelfAdjointRel T₁) ↔
      hilbertDim ℂ (deficiencyPlus T) = hilbertDim ℂ (deficiencyMinus T) :=
  (exists_isSelfAdjointRel_extension_iff_nonempty_linearIsometryEquiv hcl hT).trans
    nonempty_linearIsometryEquiv_iff_hilbertDim_eq

/-- **Coddington's self-adjoint extension theorem (separable rank form).** For a closed Hermitian
linear relation `T` on a separable complex Hilbert space `H`, `T` admits a self-adjoint extension
if and only if `Module.rank ℂ (deficiencyPlus T) = Module.rank ℂ (deficiencyMinus T)`. -/
theorem exists_isSelfAdjointRel_extension_iff_rank [CompleteSpace H] [SeparableSpace H]
    {T : Submodule ℂ (H × H)} (hcl : IsClosed (T : Set (H × H))) (hT : IsHermitian T) :
    (∃ T₁ : Submodule ℂ (H × H), T ≤ T₁ ∧ IsSelfAdjointRel T₁) ↔
      Module.rank ℂ (deficiencyPlus T) = Module.rank ℂ (deficiencyMinus T) :=
  (exists_isSelfAdjointRel_extension_iff hcl hT).trans hilbertDim_eq_iff_rank_eq_of_separableSpace

/-- **Coddington's self-adjoint extension theorem (finite deficiency indices).** When `K_+(T)` and
`K_-(T)` are finite-dimensional, a closed Hermitian relation `T` admits a self-adjoint extension
if and only if `deficiencyIndexPlus T = deficiencyIndexMinus T`. -/
theorem exists_isSelfAdjointRel_extension_iff_finrank [CompleteSpace H]
    {T : Submodule ℂ (H × H)} (hcl : IsClosed (T : Set (H × H))) (hT : IsHermitian T)
    [FiniteDimensional ℂ (deficiencyPlus T)] [FiniteDimensional ℂ (deficiencyMinus T)] :
    (∃ T₁ : Submodule ℂ (H × H), T ≤ T₁ ∧ IsSelfAdjointRel T₁) ↔
      deficiencyIndexPlus T = deficiencyIndexMinus T := by
  rw [exists_isSelfAdjointRel_extension_iff hcl hT, hilbertDim_eq_finrank,
    hilbertDim_eq_finrank, Nat.cast_inj]
  rfl

end Coddington

end PaperLib.LinearRelation

end
