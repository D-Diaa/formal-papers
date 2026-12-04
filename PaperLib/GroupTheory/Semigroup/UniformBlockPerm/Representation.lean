/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.UniformBlockPerm.SimpleModule
public import PaperLib.RepresentationTheory.AlgebraRepresentation.SimultaneousDensity

import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix
import PaperLib.RepresentationTheory.Symmetric.CentralIdempotent
import TauCeti.RepresentationTheory.Symmetric.Specht.SumOfSquares
import TauCeti.RingTheory.Semisimple.Wedderburn.Blocks

/-!
# Semisimplicity and Artin–Wedderburn Decomposition of $\mathbb{C}[\mathcal{U}_k]$

Establishes the complex representation theory of the uniform block permutation monoid
$\mathcal{U}_k = \mathrm{UniformBlockPerm}\,(\mathrm{Fin}\,k)$ on the modules
`Semigroup.UniformBlockPerm.SimpleModule k f`, unconditionally under standard Lean axioms:

1. **Dimension, simplicity, Schur-splitting, and pairwise non-isomorphism**: computes
   `PaperLib.Semigroup.UniformBlockPerm.SimpleModule.finrank_eq` and proves
   `PaperLib.Semigroup.UniformBlockPerm.SimpleModule.isSimpleModule`,
   `PaperLib.Semigroup.UniformBlockPerm.SimpleModule.isSchurSplit`, and
   `PaperLib.Semigroup.UniformBlockPerm.SimpleModule.pairwise_noniso`.
2. **Artin–Wedderburn isomorphism and semisimplicity**: constructs the explicit $\mathbb{C}$-algebra
   isomorphism `PaperLib.Semigroup.UniformBlockPerm.monoidAlgebraEquivPiEnd`, deduces
   `PaperLib.Semigroup.UniformBlockPerm.isSemisimpleRing_monoidAlgebra`, proves completeness
   `PaperLib.Semigroup.UniformBlockPerm.existsUnique_nonempty_linearEquiv_simpleModule`,
   establishes the $\mathcal{J}$-class sum-of-squares identity
   `PaperLib.Semigroup.UniformBlockPerm.card_jClass_eq_sum_sq_finrank`, and records concrete
   cardinality and representation witnesses at $k = 3$.

## Main definitions

* `PaperLib.Semigroup.UniformBlockPerm.SimpleModule.instFiniteDimensional`,
  `PaperLib.Semigroup.UniformBlockPerm.SimpleModule.instNontrivial`: finite-dimensionality and
  nontriviality of `SimpleModule k f` over `ℂ`.
* `PaperLib.Semigroup.UniformBlockPerm.monoidAlgebraEquivPiEnd`: explicit Artin–Wedderburn
  `ℂ`-algebra isomorphism
  `MonoidAlgebra ℂ (UniformBlockPerm (Fin k)) ≃ₐ[ℂ] ∀ f, Module.End ℂ (SimpleModule k f)`.

## Main results

* `PaperLib.Semigroup.UniformBlockPerm.SimpleModule.finrank_eq`,
  `PaperLib.Semigroup.UniformBlockPerm.SimpleModule.isSimpleModule`,
  `PaperLib.Semigroup.UniformBlockPerm.SimpleModule.isSchurSplit`,
  `PaperLib.Semigroup.UniformBlockPerm.SimpleModule.pairwise_noniso`.
* `PaperLib.Semigroup.UniformBlockPerm.card_jClass_eq_sum_sq_finrank`,
  `PaperLib.Semigroup.UniformBlockPerm.monoidAlgebraEquivPiEnd_def`,
  `PaperLib.Semigroup.UniformBlockPerm.monoidAlgebraEquivPiEnd_apply`,
  `PaperLib.Semigroup.UniformBlockPerm.isSemisimpleRing_monoidAlgebra`,
  `PaperLib.Semigroup.UniformBlockPerm.existsUnique_nonempty_linearEquiv_simpleModule`.
* `PaperLib.Semigroup.UniformBlockPerm.card_uniformBlockPerm_fin3`.

## References

* D. G. FitzGerald (2003), *A presentation for the monoid of uniform block permutations*,
  Bull. Austral. Math. Soc. **68**, 317–324.
* M. Kosuda and R. Orellana (2024), *The representation theory of the uniform block permutation
  algebra*, J. Algebra / diagram-algebra representation theory of $\mathbb{C}[\mathcal{U}_k]$.

## Tags

uniform block permutation monoid, Artin-Wedderburn, semisimple algebra, Specht module
-/

public section

open scoped BigOperators Finset MonoidAlgebra Nat TensorProduct
open _root_.Semigroup (UniformBlockPerm)
open _root_.Semigroup.UniformBlockPerm
open _root_.Semigroup.UniformBlockPerm.SimpleModule
  (equivPi single equivPi_single single_zero single_add single_smul permPart coe_permPart
    tensorAct tensorAct_eq_map tensorAct_one tensorAct_mul blockPermIrrep
    blockPermIrrep_congr_size smul_symEmb_single smul_idemSetoid_eq_single
    smul_idemSetoid_eq_zero_of_not_le exists_perm_eq_and_blockPerm)

namespace PaperLib.Semigroup.UniformBlockPerm

/-! ### 1. Dimension, Simplicity, Schur-Splitting, and Non-Isomorphism -/

section SimpleModuleTheory

namespace SimpleModule

noncomputable instance instFiniteDimensional (k : ℕ) (f : IrrepIndex k) :
    FiniteDimensional ℂ (SimpleModule k f) :=
  have : ∀ i : Fin k, FiniteDimensional ℂ (TauCeti.spechtModuleℂ (f.shape i)).V :=
    fun _ ↦ inferInstance
  have : FiniteDimensional ℂ (⨂[ℂ] i : Fin k, (TauCeti.spechtModuleℂ (f.shape i)).V) :=
    PiTensorProduct.finite
  (equivPi k f).symm.finiteDimensional

/-- Dimension formula for `SimpleModule k f`:
`finrank ℂ (SimpleModule k f)` equals
`PaperLib.Nat.Partition.setPartitionCount f.type * ∏ i, standardCount (ofPartition (f.shape i))`. -/
theorem finrank_eq (k : ℕ) (f : IrrepIndex k) :
    Module.finrank ℂ (SimpleModule k f) =
      PaperLib.Nat.Partition.setPartitionCount f.type *
        ∏ i : Fin k, TauCeti.standardCount (YoungDiagram.ofPartition (f.shape i)) := by
  rw [(equivPi k f).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, ← Nat.Partition.setPartitionCount_eq_card_subtype f.type]
  congr 1
  let b : ∀ i : Fin k, Module.Basis
      (Fin (Module.finrank ℂ (TauCeti.spechtModuleℂ (f.shape i)).V)) ℂ
      (TauCeti.spechtModuleℂ (f.shape i)).V :=
    fun i ↦ Module.finBasis ℂ (TauCeti.spechtModuleℂ (f.shape i)).V
  rw [Module.finrank_eq_card_basis (Basis.piTensorProduct b), Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_fin, TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule]

private lemma finrank_pos (k : ℕ) (f : IrrepIndex k) :
    0 < Module.finrank ℂ (SimpleModule k f) := by
  rw [finrank_eq]
  have hsp : 0 < PaperLib.Nat.Partition.setPartitionCount f.type := by
    have hmul := Nat.Partition.setPartitionCount_mul_prod_eq_factorial f.type
    have hpos : 0 < k ! := Nat.factorial_pos k
    rw [← hmul] at hpos; exact Nat.pos_of_mul_pos_right hpos
  exact mul_pos hsp (Finset.prod_pos fun i _ ↦ by
    rw [← TauCeti.finrank_spechtModule (f.shape i)]; exact TauCeti.finrank_spechtModule_pos _)

noncomputable instance instNontrivial (k : ℕ) (f : IrrepIndex k) :
    Nontrivial (SimpleModule k f) :=
  Module.nontrivial_of_finrank_pos (finrank_pos k f)

private lemma exists_equivPi_ne_zero {k : ℕ} (f : IrrepIndex k) {v : SimpleModule k f}
    (hv : v ≠ 0) : ∃ P, equivPi k f v P ≠ 0 := by
  by_contra hall; push Not at hall
  exact hv (_root_.Semigroup.UniformBlockPerm.SimpleModule.ext fun P ↦ by
    rw [hall P, map_zero, Pi.zero_apply])

private lemma piTensorProduct_map_update_zero {k : ℕ} (f : IrrepIndex k)
    (T : ∀ i : Fin k, Module.End ℂ (TauCeti.spechtModuleℂ (f.shape i)).V) (i₀ : Fin k) :
    PiTensorProduct.map (Function.update T i₀ 0) = 0 := by
  rw [show (0 : Module.End ℂ (TauCeti.spechtModuleℂ (f.shape i₀)).V) =
      (0 : ℂ) • (0 : Module.End ℂ _) from (zero_smul ℂ _).symm,
    PiTensorProduct.map_update_smul, zero_smul]

private lemma spechtModuleℂ_lsmul_surjective {d : ℕ} (μ : d.Partition) :
    Function.Surjective (Representation.asAlgebraHom (TauCeti.spechtModuleℂ μ).ρ) := by
  have hirr : Representation.IsIrreducible (TauCeti.spechtModuleℂ μ).ρ :=
    (FDRep.simple_iff_isIrreducible (TauCeti.spechtModuleℂ μ)).mp inferInstance
  have _ : IsSimpleModule (MonoidAlgebra ℂ (Equiv.Perm (Fin d)))
      (Representation.asModule (TauCeti.spechtModuleℂ μ).ρ) :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mp hirr
  have _ : FiniteDimensional ℂ (Representation.asModule (TauCeti.spechtModuleℂ μ).ρ) :=
    (Representation.asModuleEquiv (TauCeti.spechtModuleℂ μ).ρ).symm.finiteDimensional
  have hsplit : Module.IsSchurSplit ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin d)))
      (Representation.asModule (TauCeti.spechtModuleℂ μ).ρ) :=
    Module.IsSchurSplit.of_isAlgClosed
  intro T
  obtain ⟨a, ha⟩ := hsplit.lsmul_surjective
    ((Representation.asModuleEquiv (TauCeti.spechtModuleℂ μ).ρ).symm.toLinearMap ∘ₗ T ∘ₗ
      (Representation.asModuleEquiv (TauCeti.spechtModuleℂ μ).ρ).toLinearMap)
  refine ⟨a, LinearMap.ext fun v ↦ ?_⟩
  have hv := LinearMap.congr_fun ha
    ((Representation.asModuleEquiv (TauCeti.spechtModuleℂ μ).ρ).symm v)
  rw [Algebra.lsmul_coe] at hv
  have hv' := congrArg (Representation.asModuleEquiv (TauCeti.spechtModuleℂ μ).ρ) hv
  rw [Representation.asModuleEquiv_map_smul, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply] at hv'
  exact hv'

private lemma sub_piTensor_eq_top_of_perm_invariant {k : ℕ} (f : IrrepIndex k)
    (W : Submodule ℂ (⨂[ℂ] i : Fin k, (TauCeti.spechtModuleℂ (f.shape i)).V))
    (hWne : W ≠ ⊥)
    (hWperm : ∀ (π : ∀ i : Fin k, Equiv.Perm (Fin (f.size i))) (x : _),
      x ∈ W → tensorAct f π x ∈ W) : W = ⊤ := by
  -- Step 1: By induction on `n ≤ k` and Burnside density on `spechtModuleℂ`, `W` is stable under
  -- arbitrary factorwise tensor endomorphisms `PiTensorProduct.map T`.
  have hWend : ∀ n : ℕ, n ≤ k →
      ∀ T : ∀ i : Fin k, Module.End ℂ (TauCeti.spechtModuleℂ (f.shape i)).V,
      (∀ i : Fin k, n ≤ (i : ℕ) → ∃ πi : Equiv.Perm (Fin (f.size i)),
        T i = (TauCeti.spechtModuleℂ (f.shape i)).ρ πi) →
      ∀ x ∈ W, PiTensorProduct.map T x ∈ W := by
    intro n; induction n with
    | zero =>
      intro _ T hT x hx
      choose π hπ using fun i : Fin k ↦ hT i (Nat.zero_le _)
      have hTeq : PiTensorProduct.map T = tensorAct f π := by
        rw [tensorAct_eq_map]; congr 1; exact funext hπ
      exact hTeq ▸ hWperm π x hx
    | succ m ih =>
      intro hm T hT x hx
      let i₀ : Fin k := ⟨m, hm⟩
      obtain ⟨a, ha⟩ := spechtModuleℂ_lsmul_surjective (f.shape i₀) (T i₀)
      have hstep : ∀ a : MonoidAlgebra ℂ (Equiv.Perm (Fin (f.size i₀))),
          PiTensorProduct.map (Function.update T i₀
            (Representation.asAlgebraHom (TauCeti.spechtModuleℂ (f.shape i₀)).ρ a)) x ∈ W := by
        intro a; induction a using MonoidAlgebra.induction_linear with
        | zero =>
          rw [map_zero, piTensorProduct_map_update_zero, LinearMap.zero_apply]
          exact W.zero_mem
        | add _ _ ha₁ ha₂ =>
          rw [map_add, PiTensorProduct.map_update_add, LinearMap.add_apply]
          exact W.add_mem ha₁ ha₂
        | single π₀ c =>
          rw [Representation.asAlgebraHom_single, PiTensorProduct.map_update_smul,
            LinearMap.smul_apply]
          refine W.smul_mem c (ih (Nat.le_of_lt hm) _ (fun i hi ↦ ?_) x hx)
          by_cases hi₀ : i = i₀
          · subst hi₀; exact ⟨π₀, by simp⟩
          · rw [Function.update_of_ne hi₀]
            exact hT i (by have : (i : ℕ) ≠ m := fun h ↦ hi₀ (Fin.ext h); omega)
      conv_rhs => rw [← Function.update_eq_self i₀ T, ← ha]
      exact hstep a
  -- Step 2: Rank-1 coordinate operators send a nonzero vector `x ∈ W` onto every tensor basis
  -- element `B p`, forcing `W = ⊤`.
  let b : ∀ i : Fin k, Module.Basis
      (Fin (Module.finrank ℂ (TauCeti.spechtModuleℂ (f.shape i)).V)) ℂ
      (TauCeti.spechtModuleℂ (f.shape i)).V :=
    fun i ↦ Module.finBasis ℂ (TauCeti.spechtModuleℂ (f.shape i)).V
  let B := Basis.piTensorProduct b
  obtain ⟨x, hxW, hx0⟩ := W.ne_bot_iff.mp hWne
  obtain ⟨q, hq⟩ := Finsupp.ne_iff.mp (fun h ↦ hx0 (B.repr.map_eq_zero_iff.mp h))
  rw [eq_top_iff, ← B.span_eq, Submodule.span_le]; rintro _ ⟨p, rfl⟩
  let E : ∀ i : Fin k, Module.End ℂ (TauCeti.spechtModuleℂ (f.shape i)).V := fun i ↦
    (b i).constr ℂ fun r ↦ if r = q i then b i (p i) else 0
  have hEx : PiTensorProduct.map E x = (B.repr x q) • B p := by
    conv_lhs => rw [← B.sum_repr x]
    rw [map_sum, Finset.sum_eq_single q]
    · rw [map_smul, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
        Basis.piTensorProduct_apply]
      congr 2; funext i; simp [E]
    · intro r _ hrq
      rw [map_smul, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, r i₀ ≠ q i₀ := by
        by_contra hall; push Not at hall; exact hrq (funext hall)
      have h0 : E i₀ (b i₀ (r i₀)) = 0 := by simp [E, hi₀]
      rw [MultilinearMap.map_coord_zero (PiTensorProduct.tprod ℂ) i₀ h0, smul_zero]
    · intro hq_univ; exact absurd (Finset.mem_univ q) hq_univ
  have hmem := hWend k (le_refl k) E (fun i hi ↦ absurd i.isLt (not_lt.mpr hi)) x hxW
  rw [hEx] at hmem
  simpa [smul_smul, inv_mul_cancel₀ hq] using W.smul_mem (B.repr x q)⁻¹ hmem

/-- Every `SimpleModule k f` is a simple module over `MonoidAlgebra ℂ (UniformBlockPerm (Fin k))`.
-/
theorem isSimpleModule (k : ℕ) (f : IrrepIndex k) :
    IsSimpleModule (MonoidAlgebra ℂ (UniformBlockPerm (Fin k))) (SimpleModule k f) := by
  classical
  have _ : Nontrivial (SimpleModule k f) := instNontrivial k f
  rw [isSimpleModule_iff]; refine ⟨fun U ↦ ?_⟩
  by_cases hU : U = ⊥
  · exact Or.inl hU
  · right
    -- Step 1: Isolate a single nonzero fiber `P₀` of `U` via `idemSetoid` and form the
    -- permutation-invariant subspace `W ⊆ V_f`.
    obtain ⟨v, hvU, hv0⟩ := U.ne_bot_iff.mp hU
    obtain ⟨P₀, hP₀⟩ := exists_equivPi_ne_zero f hv0
    let W : Submodule ℂ (⨂[ℂ] i : Fin k, (TauCeti.spechtModuleℂ (f.shape i)).V) :=
      { carrier := {x | single f P₀ x ∈ U}
        zero_mem' := by change single f P₀ 0 ∈ U; rw [single_zero]; exact U.zero_mem
        add_mem' := fun hx hy ↦ by
          change single f P₀ (_ + _) ∈ U; rw [single_add]; exact U.add_mem hx hy
        smul_mem' := fun c _ hx ↦ by
          change single f P₀ (c • _) ∈ U; rw [single_smul]
          exact (U.restrictScalars ℂ).smul_mem c hx }
    have hWne : W ≠ ⊥ := fun hbot ↦ hP₀ <| by
      have hmem : equivPi k f v P₀ ∈ W := by
        change single f P₀ (equivPi k f v P₀) ∈ U
        rw [← smul_idemSetoid_eq_single f P₀ v]; exact U.smul_mem _ hvU
      rwa [hbot, Submodule.mem_bot] at hmem
    -- Step 2: Show `W = ⊤` via `sub_piTensor_eq_top_of_perm_invariant`, then transport
    -- `single f P₀` across all partitions `Q` by `S_k`-transitivity.
    have hW_top := sub_piTensor_eq_top_of_perm_invariant f W hWne fun π x hx ↦ by
      obtain ⟨σ, hσP, hσπ⟩ := exists_perm_eq_and_blockPerm f P₀ π
      change single f P₀ (tensorAct f π x) ∈ U
      have hact : (MonoidAlgebra.single (symEmb (Fin k) σ) (1 : ℂ)) • single f P₀ x =
          single f P₀ (tensorAct f π x) := by
        rw [smul_symEmb_single, show permPart P₀ σ = P₀ from
          Subtype.ext ((coe_permPart P₀ σ).trans hσP), funext hσπ]
      rw [← hact]; exact U.smul_mem _ hx
    refine eq_top_iff.mpr fun z _ ↦ ?_
    have hz : z = ∑ Q, single f Q (equivPi k f z Q) :=
      _root_.Semigroup.UniformBlockPerm.SimpleModule.ext fun Q ↦ by
        rw [map_sum, Finset.sum_apply]; simp_rw [equivPi_single, Pi.single_apply]
        rw [Finset.sum_eq_single Q (fun _ _ h ↦ ite_eq_right (Ne.symm h))
          (fun h ↦ absurd (Finset.mem_univ Q) h), ite_eq_left rfl]
    rw [hz]; refine U.sum_mem fun Q _ ↦ ?_
    obtain ⟨τ, hτ⟩ :=
      PaperLib.Finpartition.exists_perm_eq_of_toNatPartition_eq (P₀.2.trans Q.2.symm)
    let y' := tensorAct f (fun i ↦ (blockPermIrrep f P₀ τ i)⁻¹) (equivPi k f z Q)
    have hy' : single f P₀ y' ∈ U := by change y' ∈ W; rw [hW_top]; trivial
    have hact : (MonoidAlgebra.single (symEmb (Fin k) τ) (1 : ℂ)) • single f P₀ y' =
        single f Q (equivPi k f z Q) := by
      rw [smul_symEmb_single, show permPart P₀ τ = Q from
        Subtype.ext ((coe_permPart P₀ τ).trans hτ)]
      congr 1; dsimp only [y']; rw [← mul_apply_eq_comp, ← tensorAct_mul]
      rw [show blockPermIrrep f P₀ τ * (fun i ↦ (blockPermIrrep f P₀ τ i)⁻¹) = 1 from
        funext fun i ↦ by simp, tensorAct_one, one_apply_eq_self]
    rw [← hact]; exact U.smul_mem _ hy'

/-- Every `SimpleModule k f` is Schur-split over $\mathbb{C}$ as a
`MonoidAlgebra ℂ (UniformBlockPerm (Fin k))`-module. -/
theorem isSchurSplit (k : ℕ) (f : IrrepIndex k) :
    Module.IsSchurSplit ℂ (MonoidAlgebra ℂ (UniformBlockPerm (Fin k))) (SimpleModule k f) :=
  have := isSimpleModule k f
  Module.IsSchurSplit.of_isAlgClosed

private lemma spechtModuleℂ_asAlgebraHom_spechtBlockIdempotent {d : ℕ} (μ ν : d.Partition) :
    Representation.asAlgebraHom (TauCeti.spechtModuleℂ ν).ρ (TauCeti.spechtBlockIdempotent ℂ μ) =
      if μ = ν then LinearMap.id else 0 := by
  have _ : NeZero (d.factorial : ℚ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)⟩
  have hbc : ∀ a : MonoidAlgebra ℚ (Equiv.Perm (Fin d)),
      Representation.asAlgebraHom
          (Representation.baseChange ℂ (TauCeti.spechtModule (R := ℚ) ν).ρ)
          (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin d)) (Algebra.ofId ℚ ℂ) a) =
        (Representation.asAlgebraHom (TauCeti.spechtModule (R := ℚ) ν).ρ a).baseChange ℂ := by
    intro a; induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx hy => rw [map_add, map_add, map_add, LinearMap.baseChange_add, hx, hy]
    | single σ q =>
      apply LinearMap.ext; intro z; induction z using TensorProduct.inductionOn with
      | tmul c v =>
        rw [MonoidAlgebra.mapAlgHom_single, Representation.asAlgebraHom_single,
          Representation.asAlgebraHom_single, LinearMap.smul_apply, Representation.baseChange_apply,
          LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.smul_apply,
          Algebra.ofId_apply, eq_ratCast]
        calc ((q : ℂ) • (c ⊗ₜ[ℚ] (TauCeti.spechtModule (R := ℚ) ν).ρ σ v))
            = ((q : ℂ) * c) ⊗ₜ[ℚ] ((TauCeti.spechtModule (R := ℚ) ν).ρ σ v) := by
              rw [TensorProduct.smul_tmul', smul_eq_mul]
          _ = (q • c) ⊗ₜ[ℚ] ((TauCeti.spechtModule (R := ℚ) ν).ρ σ v) := by
              rw [Algebra.smul_def, eq_ratCast]
          _ = c ⊗ₜ[ℚ] (q • (TauCeti.spechtModule (R := ℚ) ν).ρ σ v) :=
              TensorProduct.smul_tmul q c _
      | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  have hbase : Representation.asAlgebraHom
      (FDRep.of (Representation.baseChange ℂ (TauCeti.spechtModule (R := ℚ) ν).ρ)).ρ
      (TauCeti.spechtBlockIdempotent ℂ μ) = if μ = ν then LinearMap.id else 0 := by
    change Representation.asAlgebraHom
        (Representation.baseChange ℂ (TauCeti.spechtModule (R := ℚ) ν).ρ)
        (TauCeti.spechtBlockIdempotent ℂ μ) = _
    rw [TauCeti.spechtBlockIdempotent_eq_spechtCentralIdempotent ℂ μ,
      ← TauCeti.map_spechtCentralIdempotent (Algebra.ofId ℚ ℂ) μ,
      hbc, TauCeti.asAlgebraHom_spechtCentralIdempotent_spechtModule μ ν]
    split_ifs
    · exact LinearMap.baseChange_id
    · simp
  have h : ∀ X : FDRep ℂ (Equiv.Perm (Fin d)),
      X = FDRep.of (Representation.baseChange ℂ (TauCeti.spechtModule (R := ℚ) ν).ρ) →
      Representation.asAlgebraHom X.ρ (TauCeti.spechtBlockIdempotent ℂ μ) =
        if μ = ν then LinearMap.id else 0 := by
    rintro X rfl; exact hbase
  exact h _ (TauCeti.spechtModuleℂ_def ν)

private lemma sum_spechtBlockIdempotent_cast_eq {m n : ℕ} (hm : m = n) (μ : m.Partition)
    (ν : n.Partition) :
    ∑ π : Equiv.Perm (Fin n),
        (TauCeti.spechtBlockIdempotent ℂ ν).coeff π •
          (TauCeti.spechtModuleℂ μ).ρ ((finCongr hm.symm).permCongr π) =
      if ν = Equiv.cast (congrArg Nat.Partition hm) μ then LinearMap.id else 0 := by
  subst hm
  have hdec : TauCeti.spechtBlockIdempotent ℂ ν =
      ∑ π : Equiv.Perm (Fin m),
        (TauCeti.spechtBlockIdempotent ℂ ν).coeff π • MonoidAlgebra.single π (1 : ℂ) := by
    ext σ; classical
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single σ]
    · simp
    · exact fun τ _ hτ ↦ by simp [hτ]
    · exact fun hσ ↦ absurd (Finset.mem_univ σ) hσ
  have hsum : (∑ π : Equiv.Perm (Fin m),
      (TauCeti.spechtBlockIdempotent ℂ ν).coeff π •
        (TauCeti.spechtModuleℂ μ).ρ ((finCongr rfl).permCongr π)) =
      Representation.asAlgebraHom (TauCeti.spechtModuleℂ μ).ρ
        (TauCeti.spechtBlockIdempotent ℂ ν) := by
    conv_rhs => rw [hdec]
    rw [map_sum]; refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hpi : (finCongr (rfl : m = m)).permCongr π = π := Equiv.ext fun _ ↦ rfl
    rw [map_smul, Representation.asAlgebraHom_single_one, hpi]
  rw [hsum, spechtModuleℂ_asAlgebraHom_spechtBlockIdempotent ν μ]; rfl

private lemma sum_update_single_eq {k : ℕ} (f : IrrepIndex k)
    (P : {P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f.type})
    {m : ℕ} (i₀ : Fin k) (hm : m = f.size i₀)
    (c : Equiv.Perm (Fin m) → ℂ) (σ : Equiv.Perm (Fin m) → Equiv.Perm (Fin k))
    (hσ : ∀ π, PaperLib.Finpartition.perm (σ π) P.1 = P.1 ∧
      blockPermIrrep f P (σ π) =
        Function.update (1 : ∀ i : Fin k, Equiv.Perm (Fin (f.size i))) i₀
          (Equiv.permCongr (finCongr hm) π))
    (x : ⨂[ℂ] i : Fin k, (TauCeti.spechtModuleℂ (f.shape i)).V) :
    (∑ π : Equiv.Perm (Fin m),
        (c π • MonoidAlgebra.single (symEmb (Fin k) (σ π) * idemSetoid P.1.toUnivSetoid)
          (1 : ℂ))) •
        single f P x =
      single f P (PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) i₀
        (∑ π : Equiv.Perm (Fin m),
          c π • (TauCeti.spechtModuleℂ (f.shape i₀)).ρ
            ((finCongr hm).permCongr π))) x) := by
  rw [Finset.sum_smul]
  have hterm : ∀ π : Equiv.Perm (Fin m),
      (c π • MonoidAlgebra.single (symEmb (Fin k) (σ π) * idemSetoid P.1.toUnivSetoid)
          (1 : ℂ)) •
        single f P x =
        single f P (PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) i₀
          (c π • (TauCeti.spechtModuleℂ (f.shape i₀)).ρ
            ((finCongr hm).permCongr π))) x) := fun π ↦ by
    rw [smul_assoc, ← one_mul (1 : ℂ), ← MonoidAlgebra.single_mul_single, mul_smul,
      smul_idemSetoid_eq_single, equivPi_single, Pi.single_eq_same, smul_symEmb_single,
      show permPart P (σ π) = P from Subtype.ext ((coe_permPart P (σ π)).trans (hσ π).1),
      (hσ π).2, ← single_smul]
    congr 1; rw [tensorAct_eq_map]
    have hupd : (fun i ↦ (TauCeti.spechtModuleℂ (f.shape i)).ρ
        (Function.update (1 : ∀ j : Fin k, Equiv.Perm (Fin (f.size j))) i₀
          (Equiv.permCongr (finCongr hm) π) i)) =
        Function.update (fun i : Fin k ↦
            (LinearMap.id : Module.End ℂ (TauCeti.spechtModuleℂ (f.shape i)).V)) i₀
          ((TauCeti.spechtModuleℂ (f.shape i₀)).ρ ((finCongr hm).permCongr π)) := by
      funext i; by_cases hi : i = i₀
      · subst hi; simp
      · simp [hi]; rfl
    rw [hupd, PiTensorProduct.map_update_smul, LinearMap.smul_apply]
  simp_rw [hterm]; ext Q
  rw [map_sum, Finset.sum_apply]; simp only [equivPi_single]
  by_cases hQ : Q = P
  · subst hQ; simp only [Pi.single_eq_same, ← LinearMap.sum_apply]; congr 1
    clear hterm
    induction (Finset.univ : Finset (Equiv.Perm (Fin m))) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, piTensorProduct_map_update_zero]
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, PiTensorProduct.map_update_add, ih]
  · simp only [Pi.single_eq_of_ne hQ, Finset.sum_const_zero]

private lemma exists_nonzero_single {k : ℕ} (f : IrrepIndex k)
    (P : {P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f.type}) :
    ∃ y : ⨂[ℂ] i : Fin k, (TauCeti.spechtModuleℂ (f.shape i)).V, single f P y ≠ 0 := by
  have _ : Nontrivial (SimpleModule k f) := instNontrivial k f
  obtain ⟨v, hv⟩ := exists_ne (0 : SimpleModule k f)
  obtain ⟨Q, hQ⟩ := exists_equivPi_ne_zero f hv
  refine ⟨equivPi k f v Q, fun h ↦ hQ ?_⟩
  have h0 := congrArg (fun w ↦ equivPi k f w P) h
  rwa [equivPi_single, map_zero, Pi.single_eq_same, Pi.zero_apply] at h0

private lemma pairwise_noniso_of_type_ne_of_card_le {k : ℕ} {f₁ f₂ : IrrepIndex k}
    (hne : f₁.type ≠ f₂.type) (hcard : f₁.type.parts.card ≤ f₂.type.parts.card)
    (e : SimpleModule k f₁ ≃ₗ[MonoidAlgebra ℂ (UniformBlockPerm (Fin k))] SimpleModule k f₂) :
    False := by
  classical
  let P₀ : {P : Finpartition (Finset.univ : Finset (Fin k)) //
      PaperLib.Finpartition.toNatPartition P = f₁.type} :=
    ⟨f₁.type.canonicalFinpartition, Nat.Partition.toNatPartition_canonicalFinpartition f₁.type⟩
  obtain ⟨y₁, hv₁_ne⟩ := exists_nonzero_single f₁ P₀
  let v₁ := single f₁ P₀ y₁
  let a₀ : MonoidAlgebra ℂ (UniformBlockPerm (Fin k)) :=
    MonoidAlgebra.single (idemSetoid P₀.1.toUnivSetoid) 1
  have ha₁ : a₀ • v₁ = v₁ := by
    rw [smul_idemSetoid_eq_single]; congr 1; dsimp only [v₁]; rw [equivPi_single, Pi.single_eq_same]
  have ha₂ : ∀ v₂ : SimpleModule k f₂, a₀ • v₂ = 0 := fun v₂ ↦
    smul_idemSetoid_eq_zero_of_not_le f₂ P₀.1.toUnivSetoid (fun Q hle ↦ hne <| by
      have hPQ : P₀.1 ≤ Q.1 := Finpartition.toUnivSetoid_le_toUnivSetoid_iff.mp hle
      have hcard' : (PaperLib.Finpartition.toNatPartition Q.1).parts.card ≤
          (PaperLib.Finpartition.toNatPartition P₀.1).parts.card :=
        (Nat.Partition.isCoarser_of_finpartition_le hPQ).card_parts_le
      rw [P₀.2, Q.2] at hcard'
      have hp : #P₀.1.parts = f₁.type.parts.card := by
        rw [← PaperLib.Finpartition.card_parts_toNatPartition P₀.1, P₀.2]
      have hq : #Q.1.parts = f₂.type.parts.card := by
        rw [← PaperLib.Finpartition.card_parts_toNatPartition Q.1, Q.2]
      have hPQeq := Finpartition.eq_of_le_of_card_parts_le hPQ (by omega)
      exact P₀.2.symm.trans
        ((congrArg PaperLib.Finpartition.toNatPartition hPQeq).trans Q.2)) v₂
  have heq : e v₁ = 0 := by calc e v₁ = e (a₀ • v₁) := by rw [ha₁]
    _ = a₀ • e v₁ := e.map_smul a₀ v₁
    _ = 0 := ha₂ (e v₁)
  exact hv₁_ne (e.injective (heq.trans e.map_zero.symm))

/-- Distinct index tuples `f₁ ≠ f₂` produce non-isomorphic simple modules over
`MonoidAlgebra ℂ (UniformBlockPerm (Fin k))`. -/
theorem pairwise_noniso (k : ℕ) :
    Pairwise fun f₁ f₂ : IrrepIndex k ↦
      IsEmpty (SimpleModule k f₁ ≃ₗ[MonoidAlgebra ℂ (UniformBlockPerm (Fin k))] SimpleModule k f₂)
    := by
  intro f₁ f₂ hne; refine ⟨fun e ↦ ?_⟩
  by_cases htype : f₁.type = f₂.type
  · -- Step 1: When `f₁.type = f₂.type`, locate a coordinate `i₀` where the Specht shapes differ
    -- and lift its central Specht block idempotent to `E ∈ ℂ[U_k]`.
    have hsize : f₁.size = f₂.size := IrrepIndex.size_eq_of_type_eq htype
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k,
        Equiv.cast (congrArg Nat.Partition (congrFun hsize i₀)) (f₁.shape i₀) ≠ f₂.shape i₀ := by
      by_contra hall; push Not at hall; exact hne (IrrepIndex.ext hsize hall)
    let P₀ : Finpartition (Finset.univ : Finset (Fin k)) := f₁.type.canonicalFinpartition
    let P₀₁ : {P : Finpartition (Finset.univ : Finset (Fin k)) //
        PaperLib.Finpartition.toNatPartition P = f₁.type} :=
      ⟨P₀, Nat.Partition.toNatPartition_canonicalFinpartition f₁.type⟩
    let P₀₂ : {P : Finpartition (Finset.univ : Finset (Fin k)) //
        PaperLib.Finpartition.toNatPartition P = f₂.type} :=
      ⟨P₀, (Nat.Partition.toNatPartition_canonicalFinpartition f₁.type).trans htype⟩
    let z := TauCeti.spechtBlockIdempotent ℂ (f₁.shape i₀)
    let σOf : Equiv.Perm (Fin (f₁.size i₀)) → Equiv.Perm (Fin k) := fun π ↦
      Classical.choose (exists_perm_eq_and_blockPerm f₁ P₀₁
        (Function.update (1 : ∀ i : Fin k, Equiv.Perm (Fin (f₁.size i))) i₀ π))
    have hσOf : ∀ π : Equiv.Perm (Fin (f₁.size i₀)),
        PaperLib.Finpartition.perm (σOf π) P₀ = P₀ ∧
          blockPermIrrep f₁ P₀₁ (σOf π) =
            Function.update (1 : ∀ i : Fin k, Equiv.Perm (Fin (f₁.size i))) i₀ π := fun π ↦
      have hsp := Classical.choose_spec (exists_perm_eq_and_blockPerm f₁ P₀₁
        (Function.update (1 : ∀ i : Fin k, Equiv.Perm (Fin (f₁.size i))) i₀ π))
      ⟨hsp.1, funext hsp.2⟩
    let E : MonoidAlgebra ℂ (UniformBlockPerm (Fin k)) :=
      ∑ π : Equiv.Perm (Fin (f₁.size i₀)),
        z.coeff π • MonoidAlgebra.single (symEmb (Fin k) (σOf π) * idemSetoid P₀.toUnivSetoid)
          (1 : ℂ)
    -- Step 2: Show `E` fixes a nonzero vector `v₁` of `SimpleModule k f₁` while annihilating all
    -- of `SimpleModule k f₂`, contradicting equivariance of `e`.
    obtain ⟨y₁, hv₁_ne⟩ := exists_nonzero_single f₁ P₀₁
    let v₁ := single f₁ P₀₁ y₁
    have hE₁ : E • v₁ = v₁ := by
      have h := sum_update_single_eq f₁ P₀₁ i₀ rfl z.coeff σOf (fun π ↦ by
        refine ⟨(hσOf π).1, ?_⟩; rw [(hσOf π).2]; congr 1) y₁
      have hsum := sum_spechtBlockIdempotent_cast_eq rfl (f₁.shape i₀) (f₁.shape i₀)
      simp only [Equiv.cast_refl, Equiv.refl_apply, ↓reduceIte] at hsum
      dsimp only [E, v₁]
      rw [h, hsum, Function.update_eq_self, PiTensorProduct.map_id, LinearMap.id_apply]
    have hE₂ : ∀ v₂ : SimpleModule k f₂, E • v₂ = 0 := fun v₂ ↦ by
      have hv₂ : (MonoidAlgebra.single (idemSetoid P₀.toUnivSetoid) (1 : ℂ)) • v₂ =
          single f₂ P₀₂ (equivPi k f₂ v₂ P₀₂) := smul_idemSetoid_eq_single f₂ P₀₂ v₂
      have hterm : E • v₂ =
          (∑ π : Equiv.Perm (Fin (f₁.size i₀)),
            (z.coeff π • MonoidAlgebra.single (symEmb (Fin k) (σOf π) *
              idemSetoid P₀.toUnivSetoid) (1 : ℂ))) • single f₂ P₀₂ (equivPi k f₂ v₂ P₀₂) := by
        dsimp only [E]
        rw [Finset.sum_smul, Finset.sum_smul]
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        rw [smul_assoc, smul_assoc, ← one_mul (1 : ℂ), ← MonoidAlgebra.single_mul_single,
          mul_smul, mul_smul]
        have hv₂' : MonoidAlgebra.single (idemSetoid P₀.toUnivSetoid) (1 : ℂ) •
            single f₂ P₀₂ (equivPi k f₂ v₂ P₀₂) =
            single f₂ P₀₂ (equivPi k f₂ v₂ P₀₂) := by
          rw [show P₀.toUnivSetoid = P₀₂.1.toUnivSetoid from rfl, smul_idemSetoid_eq_single,
            equivPi_single, Pi.single_eq_same]
        rw [hv₂, hv₂']
      have h := sum_update_single_eq f₂ P₀₂ i₀ (congrFun hsize i₀) z.coeff σOf (fun π ↦ by
        refine ⟨(hσOf π).1, funext fun i ↦ ?_⟩
        rw [blockPermIrrep_congr_size htype P₀₁ P₀₂ rfl (σOf π) i, (hσOf π).2]
        by_cases hi : i = i₀
        · subst hi; simp
        · rw [Function.update_of_ne hi, Function.update_of_ne hi, Pi.one_apply, Pi.one_apply]
          exact Equiv.ext fun _ ↦ by simp) (equivPi k f₂ v₂ P₀₂)
      have hne_cast : f₁.shape i₀ ≠
          Equiv.cast (congrArg Nat.Partition (congrFun hsize i₀).symm) (f₂.shape i₀) := by
        intro heq; apply hi₀; rw [heq]; simp [Equiv.cast]
      have hsum := sum_spechtBlockIdempotent_cast_eq (congrFun hsize i₀).symm
        (f₂.shape i₀) (f₁.shape i₀)
      rw [ite_eq_right hne_cast] at hsum
      have hsum' : (∑ π : Equiv.Perm (Fin (f₁.size i₀)),
          z.coeff π • (TauCeti.spechtModuleℂ (f₂.shape i₀)).ρ
            ((finCongr (congrFun hsize i₀)).permCongr π)) = 0 := hsum
      rw [hterm, h, hsum', piTensorProduct_map_update_zero, LinearMap.zero_apply, single_zero]
    have heq : e v₁ = 0 := by calc e v₁ = e (E • v₁) := by rw [hE₁]
      _ = E • e v₁ := e.map_smul E v₁
      _ = 0 := hE₂ (e v₁)
    exact hv₁_ne (e.injective (heq.trans e.map_zero.symm))
  · -- Step 3: When `f₁.type ≠ f₂.type`, order by number of parts and separate via `idemSetoid`.
    rcases le_total f₁.type.parts.card f₂.type.parts.card with hle | hle
    · exact pairwise_noniso_of_type_ne_of_card_le htype hle e
    · exact pairwise_noniso_of_type_ne_of_card_le (Ne.symm htype) hle e.symm

end SimpleModule

end SimpleModuleTheory

/-! ### 2. Artin–Wedderburn Isomorphism, Semisimplicity, Completeness, and Sum of Squares -/

section ArtinWedderburn

/-- $\mathcal{J}$-class sum-of-squares identity: the cardinality of `jClass μ` equals the sum of
squares of dimensions of all irreducible modules `SimpleModule k f` of partition type `μ`. -/
theorem card_jClass_eq_sum_sq_finrank {k : ℕ} (μ : Nat.Partition k) :
    (jClass μ).card =
      ∑ f ∈ Finset.univ.filter (fun f : IrrepIndex k ↦ f.type = μ),
        Module.finrank ℂ (SimpleModule k f) ^ 2 := by
  classical
  -- Step 1: Reindex the sum over `{f : IrrepIndex k // f.type = μ}` and rewrite each summand via
  -- `SimpleModule.finrank_eq` and `IrrepIndex.typeFiberEquiv μ`.
  have hsum : ∑ f ∈ Finset.univ.filter (fun f : IrrepIndex k ↦ f.type = μ),
        Module.finrank ℂ (SimpleModule k f) ^ 2 =
      ∑ f : {f : IrrepIndex k // f.type = μ}, Module.finrank ℂ (SimpleModule k f.1) ^ 2 :=
    Finset.sum_subtype (Finset.univ.filter (fun f : IrrepIndex k ↦ f.type = μ))
      (p := fun f ↦ f.type = μ)
      (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun f ↦ Module.finrank ℂ (SimpleModule k f) ^ 2)
  rw [hsum]
  have hterm : ∀ f : {f : IrrepIndex k // f.type = μ},
      Module.finrank ℂ (SimpleModule k f.1) ^ 2 =
        PaperLib.Nat.Partition.setPartitionCount μ ^ 2 *
          ∏ i : Fin k, TauCeti.standardCount
            (YoungDiagram.ofPartition (IrrepIndex.typeFiberEquiv μ f i)) ^ 2 := fun f ↦ by
    rw [SimpleModule.finrank_eq, f.2, mul_pow, Finset.prod_pow]
    congr 2; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : f.1.size i = μ.parts.count ((i : ℕ) + 1) := by
      rw [← f.1.count_type_parts_succ i, f.2]
    have hshape : ∀ {m n : ℕ} (hm : m = n) (sh : m.Partition),
        TauCeti.standardCount (YoungDiagram.ofPartition sh) =
          TauCeti.standardCount
            (YoungDiagram.ofPartition (Equiv.cast (congrArg Nat.Partition hm) sh)) := by
      intro m n hm sh; subst hm; rfl
    rw [hshape hi (f.1.shape i), IrrepIndex.typeFiberEquiv_apply]
  -- Step 2: Factor out `PaperLib.Nat.Partition.setPartitionCount μ ^ 2`, interchange product and
  -- sum, and apply the symmetric-group sum-of-squares identity `TauCeti.sum_sq_standardCount`.
  simp_rw [hterm]
  rw [← Finset.mul_sum, Fintype.sum_equiv (IrrepIndex.typeFiberEquiv μ) _
    (fun lam ↦ ∏ i : Fin k, TauCeti.standardCount (YoungDiagram.ofPartition (lam i)) ^ 2)
    (fun _ ↦ rfl)]
  have hp := Fintype.prod_sum (fun (i : Fin k) (sh : (μ.parts.count ((i : ℕ) + 1)).Partition) ↦
    TauCeti.standardCount (YoungDiagram.ofPartition sh) ^ 2)
  rw [← hp]
  have hsq : ∀ i : Fin k,
      ∑ sh : (μ.parts.count ((i : ℕ) + 1)).Partition,
          TauCeti.standardCount (YoungDiagram.ofPartition sh) ^ 2 =
        (μ.parts.count ((i : ℕ) + 1))! := fun i ↦ TauCeti.sum_sq_standardCount _
  simp_rw [hsq]; rw [card_jClass_eq]; congr 1
  let e : Fin k ≃ Finset.Icc 1 k :=
    { toFun := fun i ↦ ⟨(i : ℕ) + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos i.1, i.isLt⟩⟩
      invFun := fun m ↦ ⟨m.1 - 1, by have := Finset.mem_Icc.mp m.2; omega⟩
      left_inv := fun i ↦ Fin.ext (by simp)
      right_inv := fun m ↦ Subtype.ext (by have := Finset.mem_Icc.mp m.2; dsimp only; omega) }
  rw [← Finset.prod_coe_sort (Finset.Icc 1 k)]
  exact (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm

private lemma sum_finrank_simpleModule_sq (k : ℕ) :
    ∑ f : IrrepIndex k, Module.finrank ℂ (SimpleModule k f) ^ 2 =
      Fintype.card (UniformBlockPerm (Fin k)) := by
  classical
  have h1 : ∑ f : IrrepIndex k, Module.finrank ℂ (SimpleModule k f) ^ 2 =
      ∑ μ : Nat.Partition k,
        ∑ f ∈ Finset.univ.filter (fun f : IrrepIndex k ↦ f.type = μ),
          Module.finrank ℂ (SimpleModule k f) ^ 2 := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (IrrepIndex k)) IrrepIndex.type
      (fun f ↦ Module.finrank ℂ (SimpleModule k f) ^ 2)]
  have h2 : ∑ μ : Nat.Partition k, (jClass μ).card =
      Fintype.card (UniformBlockPerm (Fin k)) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := type) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_; rw [jClass_def]
  rw [h1, ← h2]
  exact Finset.sum_congr rfl fun μ _ ↦ (card_jClass_eq_sum_sq_finrank μ).symm

/-- **Artin–Wedderburn isomorphism for $\mathbb{C}[\mathcal{U}_k]$**: the product action
homomorphism `Algebra.piLsmul` gives a $\mathbb{C}$-algebra isomorphism
`MonoidAlgebra ℂ (UniformBlockPerm (Fin k)) ≃ₐ[ℂ] ∀ f, Module.End ℂ (SimpleModule k f)`. -/
noncomputable def monoidAlgebraEquivPiEnd (k : ℕ) :
    MonoidAlgebra ℂ (UniformBlockPerm (Fin k)) ≃ₐ[ℂ]
      ∀ f : IrrepIndex k, Module.End ℂ (SimpleModule k f) :=
  let toPi := Algebra.piLsmul ℂ (MonoidAlgebra ℂ (UniformBlockPerm (Fin k))) (SimpleModule k)
  have hsurj : Function.Surjective toPi :=
    Module.IsSchurSplit.piLsmul_surjective (SimpleModule.isSchurSplit k)
      (SimpleModule.pairwise_noniso k)
  have hdim : Module.finrank ℂ (MonoidAlgebra ℂ (UniformBlockPerm (Fin k))) =
      Module.finrank ℂ (∀ f : IrrepIndex k, Module.End ℂ (SimpleModule k f)) := by
    have hlhs : Module.finrank ℂ (MonoidAlgebra ℂ (UniformBlockPerm (Fin k))) =
        Fintype.card (UniformBlockPerm (Fin k)) :=
      Module.finrank_eq_card_basis (MonoidAlgebra.basis (UniformBlockPerm (Fin k)) ℂ)
    have hrhs : Module.finrank ℂ (∀ f : IrrepIndex k, Module.End ℂ (SimpleModule k f)) =
        ∑ f : IrrepIndex k, Module.finrank ℂ (SimpleModule k f) ^ 2 := by
      rw [Module.finrank_pi_fintype]
      exact Finset.sum_congr rfl fun f _ ↦ by rw [Module.finrank_linearMap, sq]
    rw [hlhs, hrhs, sum_finrank_simpleModule_sq]
  have hbij : Function.Bijective toPi :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := toPi.toLinearMap) hdim).mpr hsurj, hsurj⟩
  AlgEquiv.ofBijective toPi hbij

/-- Underlying `ℂ`-algebra homomorphism of `monoidAlgebraEquivPiEnd k` equals `Algebra.piLsmul`. -/
theorem monoidAlgebraEquivPiEnd_def (k : ℕ) :
    (monoidAlgebraEquivPiEnd k).toAlgHom =
      Algebra.piLsmul ℂ (MonoidAlgebra ℂ (UniformBlockPerm (Fin k))) (SimpleModule k) := by
  dsimp only [monoidAlgebraEquivPiEnd]; exact AlgEquiv.toAlgHom_ofBijective _ _

/-- Coordinate evaluation of `monoidAlgebraEquivPiEnd k` at `f` is left multiplication on
`SimpleModule k f`. -/
@[simp, grind =] theorem monoidAlgebraEquivPiEnd_apply (k : ℕ)
    (a : MonoidAlgebra ℂ (UniformBlockPerm (Fin k))) (f : IrrepIndex k) :
    monoidAlgebraEquivPiEnd k a f = Algebra.lsmul ℂ ℂ (SimpleModule k f) a :=
  congrFun (AlgHom.congr_fun (monoidAlgebraEquivPiEnd_def k) a) f

private lemma isSimpleRing_end_simpleModule (k : ℕ) (f : IrrepIndex k) :
    IsSimpleRing (Module.End ℂ (SimpleModule k f)) := by
  have _ : Nontrivial (SimpleModule k f) := SimpleModule.instNontrivial k f
  have _ : NeZero (Module.finrank ℂ (SimpleModule k f)) := ⟨Module.finrank_pos.ne'⟩
  exact IsSimpleRing.of_ringEquiv
    (LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ (SimpleModule k f))).symm.toRingEquiv
    inferInstance

/-- The complex monoid algebra $\mathbb{C}[\mathcal{U}_k]$ is a semisimple ring for every
$k \in \mathbb{N}$. -/
theorem isSemisimpleRing_monoidAlgebra (k : ℕ) :
    IsSemisimpleRing (MonoidAlgebra ℂ (UniformBlockPerm (Fin k))) := by
  have _ : ∀ f : IrrepIndex k, IsSemisimpleRing (Module.End ℂ (SimpleModule k f)) := fun f ↦ by
    have _ : Nontrivial (SimpleModule k f) := SimpleModule.instNontrivial k f
    have _ : NeZero (Module.finrank ℂ (SimpleModule k f)) := ⟨Module.finrank_pos.ne'⟩
    exact (LinearMap.toMatrixAlgEquiv
      (Module.finBasis ℂ (SimpleModule k f))).symm.toRingEquiv.isSemisimpleRing
  exact (monoidAlgebraEquivPiEnd k).toRingEquiv.symm.isSemisimpleRing

/-- **Classification of simple $\mathbb{C}[\mathcal{U}_k]$-modules**: every simple left
$\mathbb{C}[\mathcal{U}_k]$-module is isomorphic to `SimpleModule k f` for a unique
`f : IrrepIndex k`. -/
theorem existsUnique_nonempty_linearEquiv_simpleModule (k : ℕ)
    {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra ℂ (UniformBlockPerm (Fin k))) M]
    [IsSimpleModule (MonoidAlgebra ℂ (UniformBlockPerm (Fin k))) M] :
    ∃! f : IrrepIndex k,
      Nonempty (M ≃ₗ[MonoidAlgebra ℂ (UniformBlockPerm (Fin k))] SimpleModule k f) := by
  let R := MonoidAlgebra ℂ (UniformBlockPerm (Fin k))
  have _ : IsSemisimpleRing R := isSemisimpleRing_monoidAlgebra k
  -- Step 1: Embed each `SimpleModule k f` onto a minimal left ideal `S f ≤ R` and verify that the
  -- induced map to `SimpleSubmoduleClasses R R` is injective by `pairwise_noniso`.
  have hideal : ∀ f : IrrepIndex k, ∃ I : Ideal R, Nonempty (SimpleModule k f ≃ₗ[R] I) :=
    fun f ↦ by
      have _ := SimpleModule.isSimpleModule k f
      exact IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule R (SimpleModule k f)
  choose S hS using hideal
  have hS_simple : ∀ f : IrrepIndex k, IsSimpleModule R (S f) := fun f ↦ by
    have _ := SimpleModule.isSimpleModule k f
    exact IsSimpleModule.congr (hS f).some.symm
  let toClass : IrrepIndex k → TauCeti.SimpleSubmoduleClasses R R :=
    fun f ↦ @TauCeti.SimpleSubmoduleClasses.mk R _ R _ _ (S f) (hS_simple f)
  have hinj : Function.Injective toClass := fun f₁ f₂ h ↦ by
    have _ := hS_simple f₁; have _ := hS_simple f₂
    rw [TauCeti.SimpleSubmoduleClasses.mk_eq_mk_iff] at h
    by_contra hne
    exact (SimpleModule.pairwise_noniso k hne).false
      ((hS f₁).some.trans (h.some.trans (hS f₂).some.symm))
  -- Step 2: Match cardinalities via `monoidAlgebraEquivPiEnd k` to obtain surjectivity of
  -- `toClass`, then transfer `M` through a minimal left ideal `IM`.
  have _ : ∀ f : IrrepIndex k, IsSimpleRing (Module.End ℂ (SimpleModule k f)) :=
    isSimpleRing_end_simpleModule k
  have hcard : Nat.card (TauCeti.SimpleSubmoduleClasses R R) = Nat.card (IrrepIndex k) :=
    (monoidAlgebraEquivPiEnd k).toRingEquiv.card_simpleSubmoduleClasses_eq_of_pi
  have hsurj : Function.Surjective toClass := by
    classical
    let _ : Fintype (TauCeti.SimpleSubmoduleClasses R R) := Fintype.ofFinite _
    exact ((Fintype.bijective_iff_injective_and_card toClass).mpr ⟨hinj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard]⟩).2
  obtain ⟨IM, ⟨eM⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule R M
  have _ : IsSimpleModule R IM := IsSimpleModule.congr eM.symm
  obtain ⟨f, hf⟩ := hsurj (TauCeti.SimpleSubmoduleClasses.mk IM)
  have _ := hS_simple f
  rw [TauCeti.SimpleSubmoduleClasses.mk_eq_mk_iff] at hf
  have hMain : Nonempty (M ≃ₗ[R] SimpleModule k f) :=
    ⟨eM.trans (hf.some.symm.trans (hS f).some.symm)⟩
  refine ⟨f, hMain, fun f' hf' ↦ ?_⟩
  by_contra hne
  exact (SimpleModule.pairwise_noniso k hne).false (hf'.some.symm.trans hMain.some)

end ArtinWedderburn

/-! ### 3. Concrete Witnesses at $k = 3$ -/

section Witnesses

private lemma sort_parts_three (μ : Nat.Partition 3) :
    μ.parts.sort (· ≥ ·) = [3] ∨ μ.parts.sort (· ≥ ·) = [2, 1] ∨
      μ.parts.sort (· ≥ ·) = [1, 1, 1] := by
  have hs := Multiset.pairwise_sort μ.parts (· ≥ ·)
  have hp : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ μ.parts_pos (by simpa using hx)
  have hsum : (μ.parts.sort (· ≥ ·)).sum = 3 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]
  generalize μ.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  all_goals simp_all
  all_goals omega

private lemma partition_three_cases (μ : Nat.Partition 3) :
    μ = Nat.Partition.indiscrete 3 ∨ μ = TauCeti.Nat.Partition.singletonSecondRow 1 ∨
      μ = TauCeti.Nat.Partition.ones 3 := by
  rcases sort_parts_three μ with h | h | h
  · left; apply Nat.Partition.sort_parts_injective; dsimp only
    rw [h, Nat.Partition.indiscrete_parts (by decide)]; simp
  · right; left; apply Nat.Partition.sort_parts_injective; dsimp only
    rw [h, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
  · right; right; apply Nat.Partition.sort_parts_injective; dsimp only
    rw [h, TauCeti.Nat.Partition.ones_parts]
    simp [Multiset.replicate_succ, Multiset.sort_cons]

private lemma setPartitionCount_three_of_prod {μ : Nat.Partition 3} {d : ℕ}
    (hd : (∏ i ∈ Finset.Icc 1 3, (μ.parts.count i)! * (i !) ^ (μ.parts.count i)) = d) :
    PaperLib.Nat.Partition.setPartitionCount μ * d = 6 := by
  have h := Nat.Partition.setPartitionCount_mul_prod_eq_factorial μ
  rwa [hd, show 3 ! = 6 by decide] at h

private lemma setPartitionCount_three_indiscrete :
    PaperLib.Nat.Partition.setPartitionCount (Nat.Partition.indiscrete 3) = 1 := by
  have h := setPartitionCount_three_of_prod (μ := Nat.Partition.indiscrete 3) (d := 6) (by
    rw [Nat.Partition.indiscrete_parts (by decide), show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp [Finset.prod_insert, Nat.factorial])
  omega

private lemma setPartitionCount_three_singletonSecondRow :
    PaperLib.Nat.Partition.setPartitionCount (TauCeti.Nat.Partition.singletonSecondRow 1) = 3 := by
  have h := setPartitionCount_three_of_prod
    (μ := TauCeti.Nat.Partition.singletonSecondRow 1) (d := 2) (by
      rw [TauCeti.Nat.Partition.singletonSecondRow_parts, show Finset.Icc 1 3 = {1, 2, 3} by decide]
      simp [Finset.prod_insert, Nat.factorial])
  omega

private lemma setPartitionCount_three_ones :
    PaperLib.Nat.Partition.setPartitionCount (TauCeti.Nat.Partition.ones 3) = 1 := by
  have h := setPartitionCount_three_of_prod (μ := TauCeti.Nat.Partition.ones 3) (d := 6) (by
    rw [TauCeti.Nat.Partition.ones_parts, show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp [Finset.prod_insert, Nat.factorial])
  omega

/-- Active cardinality witness at $k = 3$: $|\mathcal{U}_3| = 16$, decomposed by
$\mathcal{J}$-classes as $1 + 9 + 6 = 16$. -/
theorem card_uniformBlockPerm_fin3 :
    Fintype.card (UniformBlockPerm (Fin 3)) = 16 := by
  classical
  have huniv : (Finset.univ : Finset (Nat.Partition 3)) =
      {Nat.Partition.indiscrete 3, TauCeti.Nat.Partition.singletonSecondRow 1,
        TauCeti.Nat.Partition.ones 3} := by
    ext μ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact partition_three_cases μ
  have hne12 : Nat.Partition.indiscrete 3 ≠ TauCeti.Nat.Partition.singletonSecondRow 1 := fun h ↦ by
    have := congrArg (fun μ : Nat.Partition 3 ↦ μ.parts.card) h
    rw [Nat.Partition.indiscrete_parts (by decide),
      TauCeti.Nat.Partition.singletonSecondRow_parts] at this; simp at this
  have hne13 : Nat.Partition.indiscrete 3 ≠ TauCeti.Nat.Partition.ones 3 := fun h ↦ by
    have := congrArg (fun μ : Nat.Partition 3 ↦ μ.parts.card) h
    rw [Nat.Partition.indiscrete_parts (by decide), TauCeti.Nat.Partition.ones_parts] at this
    simp at this
  have hne23 : TauCeti.Nat.Partition.singletonSecondRow 1 ≠ TauCeti.Nat.Partition.ones 3 :=
    fun h ↦ by
      have := congrArg (fun μ : Nat.Partition 3 ↦ μ.parts.card) h
      rw [TauCeti.Nat.Partition.singletonSecondRow_parts, TauCeti.Nat.Partition.ones_parts] at this
      simp at this
  have hj1 : (jClass (Nat.Partition.indiscrete 3)).card = 1 := by
    rw [card_jClass_eq, setPartitionCount_three_indiscrete,
      Nat.Partition.indiscrete_parts (by decide), show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp [Finset.prod_insert]
  have hj2 : (jClass (TauCeti.Nat.Partition.singletonSecondRow 1)).card = 9 := by
    rw [card_jClass_eq, setPartitionCount_three_singletonSecondRow,
      TauCeti.Nat.Partition.singletonSecondRow_parts, show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp [Finset.prod_insert]
  have hj3 : (jClass (TauCeti.Nat.Partition.ones 3)).card = 6 := by
    rw [card_jClass_eq, setPartitionCount_three_ones,
      TauCeti.Nat.Partition.ones_parts, show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp [Finset.prod_insert, Nat.factorial]
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
    (f := type) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  simp only [← jClass_def]
  rw [huniv, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
    Finset.sum_singleton, hj1, hj2, hj3]; norm_num

-- Non-vacuity and dimension witness at `k = 3`: `UniformBlockPerm (Fin 3)` admits a
-- 3-dimensional simple module of type `(2, 1)` and a 2-dimensional simple module of type `(1^3)`
-- with shape `(2, 1)`, while `finrank ℂ (MonoidAlgebra ℂ (UniformBlockPerm (Fin 3))) = 16`.
example :
    let size1 : Fin 3 → ℕ := fun i ↦ match i with | 0 => 1 | 1 => 1 | 2 => 0
    let f : IrrepIndex 3 :=
      { size := size1
        sum_mul := by decide
        shape := fun i ↦ match i with
          | 0 => Nat.Partition.indiscrete 1 | 1 => Nat.Partition.indiscrete 1
          | 2 => Nat.Partition.indiscrete 0 }
    let size2 : Fin 3 → ℕ := fun i ↦ match i with | 0 => 3 | 1 => 0 | 2 => 0
    let f₂ : IrrepIndex 3 :=
      { size := size2
        sum_mul := by decide
        shape := fun i ↦ match i with
          | 0 => TauCeti.Nat.Partition.singletonSecondRow 1
          | 1 => Nat.Partition.indiscrete 0 | 2 => Nat.Partition.indiscrete 0 }
    Nontrivial (SimpleModule 3 f) ∧
      IsSimpleModule (MonoidAlgebra ℂ (UniformBlockPerm (Fin 3))) (SimpleModule 3 f) ∧
      Module.finrank ℂ (SimpleModule 3 f) = 3 ∧
      Module.finrank ℂ (SimpleModule 3 f₂) = 2 ∧
      Module.finrank ℂ (MonoidAlgebra ℂ (UniformBlockPerm (Fin 3))) = 16 := by
  intro size1 f size2 f₂
  have hft : f.type = TauCeti.Nat.Partition.singletonSecondRow 1 := by
    apply Nat.Partition.ext
    rw [IrrepIndex.type_parts, Fin.sum_univ_three]
    dsimp only [f, size1]
    simp only [TauCeti.Nat.Partition.singletonSecondRow_parts, Multiset.replicate_succ,
      Multiset.replicate_zero, add_zero, Multiset.insert_eq_cons]
    exact Multiset.cons_swap 1 2 0
  have hf₂t : f₂.type = TauCeti.Nat.Partition.ones 3 := by
    apply Nat.Partition.ext
    rw [IrrepIndex.type_parts, Fin.sum_univ_three]
    dsimp only [f₂, size2]
    simp [TauCeti.Nat.Partition.ones_parts]
  have hdim1 : Module.finrank ℂ (SimpleModule 3 f) = 3 := by
    rw [SimpleModule.finrank_eq, hft, setPartitionCount_three_singletonSecondRow,
      Fin.prod_univ_three]
    dsimp only [f]
    rw [← TauCeti.finrank_spechtModule (Nat.Partition.indiscrete 1),
      ← TauCeti.finrank_spechtModule (Nat.Partition.indiscrete 0),
      TauCeti.finrank_spechtModule_indiscrete, TauCeti.finrank_spechtModule_indiscrete]
    norm_num
  have hdim2 : Module.finrank ℂ (SimpleModule 3 f₂) = 2 := by
    rw [SimpleModule.finrank_eq, hf₂t, setPartitionCount_three_ones, Fin.prod_univ_three]
    dsimp only [f₂]
    rw [← TauCeti.finrank_spechtModule (TauCeti.Nat.Partition.singletonSecondRow 1),
      ← TauCeti.finrank_spechtModule (Nat.Partition.indiscrete 0),
      TauCeti.finrank_spechtModule_singletonSecondRow, TauCeti.finrank_spechtModule_indiscrete]
    norm_num
  have hdimA : Module.finrank ℂ (MonoidAlgebra ℂ (UniformBlockPerm (Fin 3))) = 16 := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (UniformBlockPerm (Fin 3)) ℂ),
      card_uniformBlockPerm_fin3]
  exact ⟨SimpleModule.instNontrivial 3 f, SimpleModule.isSimpleModule 3 f, hdim1, hdim2, hdimA⟩

end Witnesses

end PaperLib.Semigroup.UniformBlockPerm
