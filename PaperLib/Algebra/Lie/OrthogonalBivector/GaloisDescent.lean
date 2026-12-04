/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.SkewAdjoint
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.TensorProduct.Submodule

/-!
# Galois Descent over Algebraically Closed Extensions for Subspaces, Forms, and Lie Algebras

Galois descent along algebraically closed extensions `Ω / K` of a perfect field `K` (including
transcendental extensions such as `ℂ / ℚ`), together with scalar extension and `Aut(A / R)`
equivariance for submodules, bilinear-form orthogonals, and Lie subalgebras.

## Main declarations

* `PaperLib.IsAlgClosed.forall_tensorMap_algEquiv_eq_self_iff`,
  `PaperLib.IsAlgClosed.complex_fixedSet_algEquiv_rat`: `Aut(Ω / K)`-fixed tensors and `Aut(ℂ / ℚ)`.
* `PaperLib.Submodule.baseChange_comap_eq_of_forall_algEquiv_mem`,
  `PaperLib.Submodule.existsUnique_baseChange_eq_iff_forall_algEquiv_mem`,
  `PaperLib.Submodule.finrank_baseChange`,
  `PaperLib.Submodule.finrank_comap_eq_of_forall_algEquiv_mem`,
  `PaperLib.Submodule.scalarAutMap`, `PaperLib.Submodule.finrank_scalarAutMap`: Galois subspace
  descent, `finrank`, and `Aut(A / R)` transport.
* `PaperLib.LinearMap.BilinForm.baseChange_tensorMap_algEquiv`,
  `PaperLib.LinearMap.BilinForm.orthogonal_baseChange`,
  `PaperLib.LinearMap.BilinForm.comap_orthogonal_baseChange_of_forall_algEquiv_mem`,
  `PaperLib.LinearMap.BilinForm.span_algEquiv_orbit_eq_top_of_orthogonal_comap_eq_bot`:
  equivariance, descent, and orbit-spanning for base-changed bilinear forms and orthogonals.
* `PaperLib.LieSubalgebra.baseChange`, `PaperLib.LieSubalgebra.comapOneTmul`,
  `PaperLib.LieSubalgebra.existsUnique_baseChange_eq_iff_forall_algEquiv_mem`,
  `PaperLib.LinearMap.endConj`, `PaperLib.LinearMap.forall_endConj_eq_self_iff`,
  `PaperLib.LieSubalgebra.baseChange_mem_lieSpan_baseChange_iff`,
  `PaperLib.LinearMap.BilinForm.eq_skewAdjointLieSubalgebra_of_lieSpan_baseChange_eq`: Galois
  descent and faithful base-change reflection for Lie subalgebras and skew-adjoint endomorphisms.
* `PaperLib.IsAlgClosed.complex_rat_invariant_line_descends`,
  `PaperLib.IsAlgClosed.complex_rat_isotropic_line_not_descends`: `[Nontrivial]` witnesses over
  `ℚ ⊆ ℂ` on `Fin 2 → ℚ`.

## References

* Armand Borel, *Linear Algebraic Groups*, Graduate Texts in Mathematics, vol. 126,
  Springer-Verlag, New York, 1991.
* William C. Waterhouse, *Introduction to Affine Group Schemes*, Graduate Texts in Mathematics,
  vol. 66, Springer-Verlag, New York, 1979.
-/

public section

open scoped TensorProduct

/-! ### Fixed tensors over algebraically closed extensions -/

namespace PaperLib.IsAlgClosed

variable {K Ω V : Type*} [Field K] [PerfectField K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  [AddCommGroup V] [Module K V]

/-- An element of `Ω ⊗[K] V` is fixed by `σ ⊗ id` for every `σ : Ω ≃ₐ[K] Ω` over a perfect field
`K` and an algebraically closed extension `Ω` if and only if it lies in the image of `V` via
`v ↦ 1 ⊗ₜ v`. -/
theorem forall_tensorMap_algEquiv_eq_self_iff (x : Ω ⊗[K] V) :
    (∀ σ : Ω ≃ₐ[K] Ω, TensorProduct.map σ.toLinearMap LinearMap.id x = x) ↔
      ∃ v : V, 1 ⊗ₜ[K] v = x := by
  classical
  let b := Module.Free.chooseBasis K V
  constructor
  · intro hx
    have hc (i) : ∃ c : K, algebraMap K Ω c = (b.baseChange Ω).repr x i := by
      refine (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed _).mpr fun σ ↦ ?_
      exact (b.map_baseChange_repr σ.toLinearMap x i).trans
        (congrArg (fun y ↦ (b.baseChange Ω).repr y i) (hx σ))
    choose c hc using hc
    refine ⟨∑ i ∈ ((b.baseChange Ω).repr x).support, c i • b i, ?_⟩
    conv_rhs => rw [← (b.baseChange Ω).linearCombination_repr x]
    simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul,
      Finsupp.linearCombination_apply, Finsupp.sum, Module.Basis.baseChange_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hc i]
    simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
  · rintro ⟨v, rfl⟩ σ
    simp

/-- The fixed subfield of `ℂ` under all `ℚ`-algebra automorphisms is `ℚ`. -/
theorem complex_fixedSet_algEquiv_rat :
    {z : ℂ | ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ z = z} = Set.range (algebraMap ℚ ℂ) := by
  ext z
  exact (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed (K := ℚ) z).symm

end PaperLib.IsAlgClosed

/-! ### Galois descent of subspaces and semilinear automorphism transport -/

namespace PaperLib

section TensorMapAlgEquivHelpers

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M]

private theorem tensorMap_algEquiv_smul (σ : A ≃ₐ[R] A) (c : A) (x : A ⊗[R] M) :
    TensorProduct.map σ.toLinearMap LinearMap.id (c • x) =
      σ c • TensorProduct.map σ.toLinearMap LinearMap.id x := by
  induction x using TensorProduct.inductionOn with
  | tmul a m => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

private theorem tensorMap_algEquiv_refl (x : A ⊗[R] M) :
    TensorProduct.map (AlgEquiv.refl : A ≃ₐ[R] A).toLinearMap LinearMap.id x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a m => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem tensorMap_algEquiv_trans (σ τ : A ≃ₐ[R] A) (x : A ⊗[R] M) :
    TensorProduct.map (τ.trans σ).toLinearMap LinearMap.id x =
      TensorProduct.map σ.toLinearMap LinearMap.id
        (TensorProduct.map τ.toLinearMap LinearMap.id x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a m => rfl
  | add x y hx hy => simp only [map_add, hy, hx]

private theorem tensorMap_algEquiv_symm_apply (σ : A ≃ₐ[R] A) (x : A ⊗[R] M) :
    TensorProduct.map σ.symm.toLinearMap LinearMap.id
      (TensorProduct.map σ.toLinearMap LinearMap.id x) = x := by
  rw [← tensorMap_algEquiv_trans, σ.self_trans_symm, tensorMap_algEquiv_refl]

private theorem tensorMap_algEquiv_apply_symm (σ : A ≃ₐ[R] A) (x : A ⊗[R] M) :
    TensorProduct.map σ.toLinearMap LinearMap.id
      (TensorProduct.map σ.symm.toLinearMap LinearMap.id x) = x :=
  tensorMap_algEquiv_symm_apply σ.symm x

end TensorMapAlgEquivHelpers

end PaperLib

namespace PaperLib.Submodule

open _root_.Submodule

section AlgClosedDescent

variable {K Ω V : Type*} [Field K] [PerfectField K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  [AddCommGroup V] [Module K V]

private theorem eq_bot_of_forall_algEquiv_mem (W : Submodule Ω (Ω ⊗[K] V))
    (hW : ∀ σ : Ω ≃ₐ[K] Ω, ∀ x ∈ W, TensorProduct.map σ.toLinearMap LinearMap.id x ∈ W)
    (h : ∀ v : V, 1 ⊗ₜ[K] v ∈ W → v = 0) : W = ⊥ := by
  classical
  let c := (Module.Free.chooseBasis K V).baseChange Ω
  by_contra hne
  have hex : ∃ n, ∃ w ∈ W, w ≠ 0 ∧ (c.repr w).support.card = n :=
    let ⟨w, hw, hw0⟩ := _root_.Submodule.exists_mem_ne_zero_of_ne_bot hne; ⟨_, w, hw, hw0, rfl⟩
  obtain ⟨w, hw, hw0, hcard⟩ := Nat.find_spec hex
  obtain ⟨i, hi⟩ : (c.repr w).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr ((map_ne_zero_iff _ c.repr.injective).mpr hw0)
  have hwi : c.repr w i ≠ 0 := Finsupp.mem_support_iff.mp hi
  set u := (c.repr w i)⁻¹ • w
  have hu : u ∈ W := W.smul_mem _ hw
  have hui : c.repr u i = 1 := by simp [u, inv_mul_cancel₀ hwi]
  have hsupp : (c.repr u).support = (c.repr w).support := by
    simp only [u, map_smul]; exact Finsupp.support_smul_eq (inv_ne_zero hwi)
  have hfix (σ : Ω ≃ₐ[K] Ω) : TensorProduct.map σ.toLinearMap LinearMap.id u = u := by
    by_contra hne'
    set d := TensorProduct.map σ.toLinearMap LinearMap.id u - u
    have hrepr (j) : c.repr d j = σ (c.repr u j) - c.repr u j := by
      simp only [d, map_sub, Finsupp.sub_apply, c, AlgEquiv.toLinearMap_apply,
        ← (Module.Free.chooseBasis K V).map_baseChange_repr σ.toLinearMap]
    have hsub : (c.repr d).support ⊂ (c.repr u).support := by
      refine (Finset.ssubset_iff_of_subset fun j hj ↦ ?_).mpr ⟨i, by rwa [hsupp], ?_⟩
      · rw [Finsupp.mem_support_iff] at hj ⊢
        exact fun hu0 ↦ hj (by rw [hrepr, hu0, map_zero, sub_zero])
      · rw [Finsupp.notMem_support_iff, hrepr, hui, map_one, sub_self]
    have hmin := Nat.find_min' hex ⟨d, W.sub_mem (hW σ u hu) hu, sub_ne_zero.mpr hne', rfl⟩
    have hlt := Finset.card_lt_card hsub
    rw [hsupp, hcard] at hlt; omega
  obtain ⟨v, hv⟩ := (PaperLib.IsAlgClosed.forall_tensorMap_algEquiv_eq_self_iff u).mp hfix
  rw [h v (hv ▸ hu), TensorProduct.tmul_zero] at hv
  simp [← hv] at hui

/-- **Galois descent of subspaces over algebraically closed extensions.** For a perfect field `K`
and an algebraically closed extension `Ω`, any `Ω`-subspace of `Ω ⊗[K] V` invariant under
`σ ⊗ id` for all `σ : Ω ≃ₐ[K] Ω` is the scalar extension of its preimage in `V`. -/
theorem baseChange_comap_eq_of_forall_algEquiv_mem (W : Submodule Ω (Ω ⊗[K] V))
    (hW : ∀ σ : Ω ≃ₐ[K] Ω, ∀ x ∈ W, TensorProduct.map σ.toLinearMap LinearMap.id x ∈ W) :
    ((W.restrictScalars K).comap (TensorProduct.mk K Ω V 1)).baseChange Ω = W := by
  set p := (W.restrictScalars K).comap (TensorProduct.mk K Ω V 1)
  have hle : p.baseChange Ω ≤ W := baseChange_le_iff_le_comap.mpr le_rfl
  refine le_antisymm hle fun x hx ↦ ?_
  let f : Ω ⊗[K] V →ₗ[Ω] Ω ⊗[K] (V ⧸ p) := TensorProduct.AlgebraTensorModule.lTensor Ω Ω p.mkQ
  have hf (y : Ω ⊗[K] V) : f y = p.mkQ.lTensor Ω y :=
    congrFun (TensorProduct.AlgebraTensorModule.coe_lTensor (A := Ω) (M := Ω) p.mkQ) y
  have hker {y : Ω ⊗[K] V} (hy : f y = 0) : y ∈ p.baseChange Ω := by
    rw [hf, ← LinearMap.mem_ker, lTensor_mkQ] at hy; obtain ⟨z, rfl⟩ := hy; exact ⟨z, rfl⟩
  have hcomm (σ : Ω ≃ₐ[K] Ω) (y : Ω ⊗[K] V) :
      TensorProduct.map σ.toLinearMap LinearMap.id (f y) =
        f (TensorProduct.map σ.toLinearMap LinearMap.id y) := by
    induction y using TensorProduct.inductionOn with
    | tmul a v => simp [hf]
    | add y z hy hz => simp only [map_add, hy, hz]
  have hbot : W.map f = ⊥ := by
    refine eq_bot_of_forall_algEquiv_mem _ ?_ ?_
    · rintro σ _ ⟨y, hy, rfl⟩
      exact ⟨_, hW σ y hy, (hcomm σ y).symm⟩
    · intro v ⟨y, hy, hyv⟩
      obtain ⟨v, rfl⟩ := p.mkQ_surjective v
      have hdiff : y - 1 ⊗ₜ[K] v ∈ W := hle (hker (by rw [map_sub, hyv]; simp [hf]))
      have hv : 1 ⊗ₜ[K] v ∈ W := by simpa using W.sub_mem hy hdiff
      exact (_root_.Submodule.Quotient.mk_eq_zero p).mpr hv
  have hfx : f x ∈ W.map f := ⟨x, hx, rfl⟩
  rw [hbot, _root_.Submodule.mem_bot] at hfx
  exact hker hfx

/-- An `Ω`-subspace of `Ω ⊗[K] V` arises by scalar extension from a unique `K`-subspace of `V`
if and only if it is invariant under `σ ⊗ id` for all `σ : Ω ≃ₐ[K] Ω`. -/
theorem existsUnique_baseChange_eq_iff_forall_algEquiv_mem (W : Submodule Ω (Ω ⊗[K] V)) :
    (∃! p : Submodule K V, p.baseChange Ω = W) ↔
      ∀ σ : Ω ≃ₐ[K] Ω, ∀ x ∈ W, TensorProduct.map σ.toLinearMap LinearMap.id x ∈ W := by
  refine ⟨fun ⟨p, hp, _⟩ σ x hx ↦ hp ▸ p.map_mem_baseChange σ.toLinearMap (hp.symm ▸ hx),
    fun hW ↦ ⟨_, baseChange_comap_eq_of_forall_algEquiv_mem W hW, fun p hp ↦
      baseChange_injective (hp.trans (baseChange_comap_eq_of_forall_algEquiv_mem W hW).symm)⟩⟩

end AlgClosedDescent

section FinrankDescent

variable {K : Type*} (L : Type*) {V : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V]

/-- Scalar extension of a subspace along a field extension preserves `finrank` unconditionally
(both sides are simultaneously finite-dimensional or zero). -/
@[simp]
theorem finrank_baseChange (p : Submodule K V) :
    Module.finrank L (p.baseChange L) = Module.finrank K p :=
  (_root_.Submodule.toBaseChange.toLinearEquiv L p).finrank_eq.symm.trans Module.finrank_baseChange

variable {L} in
/-- **Dimension preservation under Galois descent.** Over a perfect field `K` and an algebraically
closed extension `Ω`, the descended `K`-subspace of an `Aut(Ω / K)`-invariant subspace
`W ≤ Ω ⊗[K] V` has the same `finrank` as `W`. -/
theorem finrank_comap_eq_of_forall_algEquiv_mem [PerfectField K] [IsAlgClosed L]
    (W : Submodule L (L ⊗[K] V))
    (hW : ∀ σ : L ≃ₐ[K] L, ∀ x ∈ W, TensorProduct.map σ.toLinearMap LinearMap.id x ∈ W) :
    Module.finrank K ((W.restrictScalars K).comap (TensorProduct.mk K L V 1)) =
      Module.finrank L W := by
  conv_rhs => rw [← baseChange_comap_eq_of_forall_algEquiv_mem W hW]
  exact (finrank_baseChange L _).symm

end FinrankDescent

section ScalarAutMap

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M]

/-- Semilinear image of an `A`-submodule of `A ⊗[R] M` under `σ ⊗ id` for `σ : A ≃ₐ[R] A`. -/
@[expose]
def scalarAutMap (σ : A ≃ₐ[R] A) (W : Submodule A (A ⊗[R] M)) : Submodule A (A ⊗[R] M) where
  carrier := TensorProduct.map σ.toLinearMap LinearMap.id '' W
  add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, W.add_mem ha hb, map_add _ _ _⟩
  zero_mem' := ⟨0, W.zero_mem, map_zero _⟩
  smul_mem' c _ := by
    rintro ⟨a, ha, rfl⟩
    exact ⟨σ.symm c • a, W.smul_mem _ ha,
      by rw [tensorMap_algEquiv_smul, AlgEquiv.apply_symm_apply]⟩

/-- Explicit carrier description of `PaperLib.Submodule.scalarAutMap`. -/
theorem scalarAutMap_def (σ : A ≃ₐ[R] A) (W : Submodule A (A ⊗[R] M)) :
    (scalarAutMap σ W : Set (A ⊗[R] M)) =
      TensorProduct.map σ.toLinearMap LinearMap.id '' (W : Set (A ⊗[R] M)) :=
  rfl

@[simp, grind =]
theorem mem_scalarAutMap_iff (σ : A ≃ₐ[R] A) (W : Submodule A (A ⊗[R] M)) (x : A ⊗[R] M) :
    x ∈ scalarAutMap σ W ↔
      TensorProduct.map σ.symm.toLinearMap LinearMap.id x ∈ W :=
  ⟨fun ⟨_, hy, hx⟩ ↦ hx ▸ by rwa [tensorMap_algEquiv_symm_apply],
    fun hx ↦ ⟨_, hx, tensorMap_algEquiv_apply_symm σ x⟩⟩

@[simp, grind =]
theorem scalarAutMap_refl (W : Submodule A (A ⊗[R] M)) :
    scalarAutMap (AlgEquiv.refl : A ≃ₐ[R] A) W = W := by
  ext x; rw [mem_scalarAutMap_iff]
  exact Iff.of_eq (congrArg (· ∈ W) (tensorMap_algEquiv_refl x))

/-- Functoriality of `PaperLib.Submodule.scalarAutMap` under composition of `R`-algebra
automorphisms. -/
theorem scalarAutMap_trans (σ τ : A ≃ₐ[R] A) (W : Submodule A (A ⊗[R] M)) :
    scalarAutMap (τ.trans σ) W = scalarAutMap σ (scalarAutMap τ W) := by
  ext x; simp only [mem_scalarAutMap_iff]
  exact Iff.of_eq (congrArg (· ∈ W) (tensorMap_algEquiv_trans τ.symm σ.symm x))

/-- Semilinear scalar-automorphism transport preserves `finrank` of submodules unconditionally. -/
@[simp]
theorem finrank_scalarAutMap (σ : A ≃ₐ[R] A) (W : Submodule A (A ⊗[R] M)) :
    Module.finrank A (scalarAutMap σ W) = Module.finrank A W := by
  let e : W ≃+ scalarAutMap σ W :=
    { toFun := fun x ↦ ⟨TensorProduct.map σ.toLinearMap LinearMap.id x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨TensorProduct.map σ.symm.toLinearMap LinearMap.id y.1,
        (mem_scalarAutMap_iff σ W y.1).mp y.2⟩
      left_inv := fun x ↦ Subtype.ext (tensorMap_algEquiv_symm_apply σ x.1)
      right_inv := fun y ↦ Subtype.ext (tensorMap_algEquiv_apply_symm σ y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1) }
  have hrank : Module.rank A W = Module.rank A (scalarAutMap σ W) :=
    rank_eq_of_equiv_equiv σ e σ.bijective fun c x ↦ Subtype.ext (tensorMap_algEquiv_smul σ c x.1)
  simp only [Module.finrank, hrank]

/-- The `A`-span of the `Aut(A / R)`-orbit of any element `u : A ⊗[R] M` is invariant under
`σ ⊗ id` for all `σ : A ≃ₐ[R] A`. -/
theorem forall_algEquiv_mem_span_orbit (u : A ⊗[R] M) (σ : A ≃ₐ[R] A) {x : A ⊗[R] M}
    (hx : x ∈ _root_.Submodule.span A
      (Set.range fun τ : A ≃ₐ[R] A ↦ TensorProduct.map τ.toLinearMap LinearMap.id u)) :
    TensorProduct.map σ.toLinearMap LinearMap.id x ∈ _root_.Submodule.span A
      (Set.range fun τ : A ≃ₐ[R] A ↦ TensorProduct.map τ.toLinearMap LinearMap.id u) := by
  refine _root_.Submodule.span_induction (fun _ ⟨τ, hτ⟩ ↦ ?_) (by simp)
    (fun a b _ _ ha hb ↦ by rw [map_add]; exact _root_.Submodule.add_mem _ ha hb)
    (fun c a _ ha ↦ by rw [tensorMap_algEquiv_smul]; exact _root_.Submodule.smul_mem _ (σ c) ha) hx
  rw [← hτ, ← tensorMap_algEquiv_trans]
  exact _root_.Submodule.subset_span ⟨τ.trans σ, rfl⟩

end ScalarAutMap

end PaperLib.Submodule

/-! ### Base-changed bilinear forms, orthogonals, and Galois descent -/

namespace PaperLib.LinearMap.BilinForm

open _root_.LinearMap (BilinForm)
open _root_.LinearMap.BilinForm
open Module

section Semiring

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M]

/-- Evaluating a base-changed bilinear form on `σ ⊗ id`-translates applies `σ` to the pairing. -/
@[simp, grind =]
theorem baseChange_tensorMap_algEquiv (B : BilinForm R M) (σ : A ≃ₐ[R] A) (x y : A ⊗[R] M) :
    B.baseChange A (TensorProduct.map σ.toLinearMap LinearMap.id x)
      (TensorProduct.map σ.toLinearMap LinearMap.id y) = σ (B.baseChange A x y) := by
  simpa [_root_.LinearMap.rTensor] using B.baseChange_rTensor_rTensor σ.toAlgHom x y

/-- If `W : Submodule A (A ⊗[R] M)` is invariant under `Aut(A / R)`, then its orthogonal complement
with respect to `B.baseChange A` is also invariant under `Aut(A / R)`. -/
theorem forall_algEquiv_mem_orthogonal (B : BilinForm R M) (W : Submodule A (A ⊗[R] M))
    (hW : ∀ σ : A ≃ₐ[R] A, ∀ x ∈ W, TensorProduct.map σ.toLinearMap LinearMap.id x ∈ W)
    (σ : A ≃ₐ[R] A) {x : A ⊗[R] M} (hx : x ∈ (B.baseChange A).orthogonal W) :
    TensorProduct.map σ.toLinearMap LinearMap.id x ∈ (B.baseChange A).orthogonal W := by
  rw [mem_orthogonal_iff]
  intro z hz
  rw [← tensorMap_algEquiv_apply_symm σ z, baseChange_tensorMap_algEquiv,
    (mem_orthogonal_iff.mp hx) _ (hW σ.symm z hz), map_zero]

end Semiring

section FreeBaseChange

variable {R : Type*} (A : Type*) {M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- Along any free scalar extension `A / R` (in particular any field extension), taking the
orthogonal complement commutes unconditionally with scalar extension of submodules. -/
@[simp, grind =]
theorem orthogonal_baseChange [Module.Free R A] (B : BilinForm R M) (p : Submodule R M) :
    (B.baseChange A).orthogonal (p.baseChange A) = (B.orthogonal p).baseChange A := by
  classical
  refine le_antisymm ?_ ?_
  · let b := Module.Free.chooseBasis R A
    let e := TensorProduct.equivFinsuppOfBasisLeft (N := M) b
    intro x hx
    have hcoord (z : A ⊗[R] M) (w : M) (i) :
        B w (e z i) = b.repr (B.baseChange A (1 ⊗ₜ[R] w) z) i := by
      induction z using TensorProduct.inductionOn with
      | tmul a m => simp [e, mul_comm]
      | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
    have hi (i) : e x i ∈ B.orthogonal p := mem_orthogonal_iff.mpr fun w hw ↦ by
      rw [hcoord, (mem_orthogonal_iff.mp hx) (1 ⊗ₜ[R] w) (p.tmul_mem_baseChange_of_mem 1 hw),
        map_zero, Finsupp.zero_apply]
    have hx_eq : x = ∑ i ∈ (e x).support, b i ⊗ₜ[R] e x i := by
      apply e.injective
      conv_lhs => rw [← Finsupp.sum_single (e x)]
      simp [e, Finsupp.sum]
    rw [hx_eq]
    exact _root_.Submodule.sum_mem _ fun i _ ↦
      (B.orthogonal p).tmul_mem_baseChange_of_mem (b i) (hi i)
  · refine _root_.Submodule.baseChange_le_iff_le_comap.mpr fun v hv ↦ ?_
    change (1 : A) ⊗ₜ[R] v ∈ (B.baseChange A).orthogonal (p.baseChange A)
    rw [mem_orthogonal_iff]
    exact fun z hz ↦ _root_.Submodule.baseChange_le_iff_le_comap
      (q := _root_.LinearMap.ker ((B.baseChange A).flip (1 ⊗ₜ[R] v))).mpr
        (fun w hw ↦ by simp [(mem_orthogonal_iff.mp hv) w hw]) hz

variable {A} in
/-- Nondegeneracy of `(B.baseChange A).restrict W` is preserved under semilinear scalar-automorphism
transport `PaperLib.Submodule.scalarAutMap σ W` for any symmetric bilinear form `B`. -/
theorem nondegenerate_restrict_scalarAutMap {B : BilinForm R M} (hB : B.IsSymm) (σ : A ≃ₐ[R] A)
    {W : Submodule A (A ⊗[R] M)} (hW : ((B.baseChange A).restrict W).Nondegenerate) :
    ((B.baseChange A).restrict (PaperLib.Submodule.scalarAutMap σ W)).Nondegenerate := by
  have hBsymm : (B.baseChange A).IsSymm :=
    BilinForm.isSymm_iff.mpr (BilinForm.IsSymm.baseChange A (BilinForm.isSymm_iff.mp hB))
  refine ⟨fun ⟨_, a, ha, rfl⟩ h ↦ Subtype.ext ?_, fun ⟨_, a, ha, rfl⟩ h ↦ Subtype.ext ?_⟩
  · have ha0 : a = 0 := congrArg Subtype.val (hW.1 ⟨a, ha⟩ fun ⟨b, hb⟩ ↦ by
      simpa [baseChange_tensorMap_algEquiv] using
        h ⟨TensorProduct.map σ.toLinearMap LinearMap.id b, ⟨b, hb, rfl⟩⟩)
    simp [ha0]
  · have ha0 : a = 0 := congrArg Subtype.val (hW.2 ⟨a, ha⟩ fun ⟨b, hb⟩ ↦ by
      simpa [baseChange_tensorMap_algEquiv, hBsymm.eq] using
        h ⟨TensorProduct.map σ.toLinearMap LinearMap.id b, ⟨b, hb, rfl⟩⟩)
    simp [ha0]

end FreeBaseChange

section AlgClosedOrthogonal

variable {K Ω V : Type*} [Field K] [PerfectField K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  [AddCommGroup V] [Module K V]

/-- **Galois descent of orthogonal complements.** Over a perfect field `K` and algebraically closed
`Ω`, the `K`-preimage of `(B.baseChange Ω).orthogonal W` for an `Aut(Ω / K)`-invariant subspace `W`
equals `B.orthogonal` of the `K`-preimage of `W`. -/
theorem comap_orthogonal_baseChange_of_forall_algEquiv_mem (B : BilinForm K V)
    (W : Submodule Ω (Ω ⊗[K] V))
    (hW : ∀ σ : Ω ≃ₐ[K] Ω, ∀ x ∈ W, TensorProduct.map σ.toLinearMap LinearMap.id x ∈ W) :
    (((B.baseChange Ω).orthogonal W).restrictScalars K).comap (TensorProduct.mk K Ω V 1) =
      B.orthogonal ((W.restrictScalars K).comap (TensorProduct.mk K Ω V 1)) := by
  apply _root_.Submodule.baseChange_injective (A := Ω)
  rw [PaperLib.Submodule.baseChange_comap_eq_of_forall_algEquiv_mem
        ((B.baseChange Ω).orthogonal W) (forall_algEquiv_mem_orthogonal B W hW),
    ← orthogonal_baseChange Ω B,
    PaperLib.Submodule.baseChange_comap_eq_of_forall_algEquiv_mem W hW]

/-- If `B` is nondegenerate on finite-dimensional `V` over a perfect field `K` and `(Ω ∙ u)^⊥`
contains no nonzero `K`-rational vector `1 ⊗ₜ v`, then the `Aut(Ω / K)`-orbit of `u` spans
`Ω ⊗[K] V` over `Ω`. -/
theorem span_algEquiv_orbit_eq_top_of_orthogonal_comap_eq_bot [FiniteDimensional K V]
    {B : BilinForm K V} (hnd : B.Nondegenerate) {u : Ω ⊗[K] V}
    (hno : ∀ v : V, 1 ⊗ₜ[K] v ∈ (B.baseChange Ω).orthogonal (Ω ∙ u) → v = 0) :
    _root_.Submodule.span Ω
      (Set.range fun σ : Ω ≃ₐ[K] Ω ↦ TensorProduct.map σ.toLinearMap LinearMap.id u) = ⊤ := by
  set W : Submodule Ω (Ω ⊗[K] V) :=
    _root_.Submodule.span Ω
      (Set.range fun σ : Ω ≃ₐ[K] Ω ↦ TensorProduct.map σ.toLinearMap LinearMap.id u)
  by_contra hne
  have hdesc := PaperLib.Submodule.baseChange_comap_eq_of_forall_algEquiv_mem W
    (PaperLib.Submodule.forall_algEquiv_mem_span_orbit u)
  set W₀ := (W.restrictScalars K).comap (TensorProduct.mk K Ω V 1)
  have hW₀_ne : W₀ ≠ ⊤ := fun h ↦ hne (by rw [← hdesc, h, _root_.Submodule.baseChange_top])
  have hW₀_dim : finrank K W₀ < finrank K V :=
    lt_of_le_of_ne (_root_.Submodule.finrank_le _) fun heq ↦
      hW₀_ne (_root_.Submodule.eq_top_of_finrank_eq heq)
  have horth_pos : 0 < finrank K ↥(B.orthogonal W₀) := by
    have horth := B.finrank_orthogonal hnd W₀; omega
  obtain ⟨v, hv_orth, hv0⟩ := _root_.Submodule.exists_mem_ne_zero_of_ne_bot (p := B.orthogonal W₀)
    fun h ↦ by rw [h, finrank_bot] at horth_pos; omega
  have huW : u ∈ W₀.baseChange Ω :=
    hdesc ▸ _root_.Submodule.subset_span ⟨AlgEquiv.refl, tensorMap_algEquiv_refl u⟩
  have hv_orthΩ : 1 ⊗ₜ[K] v ∈ (B.baseChange Ω).orthogonal (Ω ∙ u) := by
    refine orthogonal_le (_root_.Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huW)) ?_
    rw [orthogonal_baseChange Ω B]
    exact (B.orthogonal W₀).tmul_mem_baseChange_of_mem 1 hv_orth
  exact hv0 (hno v hv_orthΩ)

end AlgClosedOrthogonal

end PaperLib.LinearMap.BilinForm

/-! ### Scalar extension and Galois descent for Lie subalgebras -/

namespace PaperLib.LieSubalgebra

open _root_.LieSubalgebra

section BaseChange

variable {R : Type*} (A : Type*) {L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L]

/-- Scalar extension of an `R`-Lie subalgebra `H : LieSubalgebra R L` to an `A`-Lie subalgebra of
`A ⊗[R] L`. -/
@[expose]
def baseChange (H : LieSubalgebra R L) : LieSubalgebra A (A ⊗[R] L) where
  __ := H.toSubmodule.baseChange A
  lie_mem' {x y} hx hy := by
    change ⁅x, y⁆ ∈ H.toSubmodule.baseChange A
    rw [_root_.Submodule.baseChange_eq_span] at hx hy ⊢
    refine _root_.Submodule.span_induction (fun _ hx₀ ↦ ?_) (by simp)
      (fun u₁ u₂ _ _ hu₁ hu₂ ↦ by rw [add_lie]; exact _root_.Submodule.add_mem _ hu₁ hu₂)
      (fun a u _ hu ↦ by rw [smul_lie]; exact _root_.Submodule.smul_mem _ a hu) hx
    obtain ⟨x₀, hx₀, rfl⟩ := hx₀
    refine _root_.Submodule.span_induction (fun _ hy₀ ↦ ?_) (by simp)
      (fun v₁ v₂ _ _ hv₁ hv₂ ↦ by rw [lie_add]; exact _root_.Submodule.add_mem _ hv₁ hv₂)
      (fun b v _ hv ↦ by rw [lie_smul]; exact _root_.Submodule.smul_mem _ b hv) hy
    obtain ⟨y₀, hy₀, rfl⟩ := hy₀
    change ⁅(1 : A) ⊗ₜ[R] x₀, (1 : A) ⊗ₜ[R] y₀⁆ ∈ _
    rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
    exact _root_.Submodule.subset_span ⟨⁅x₀, y₀⁆, H.lie_mem hx₀ hy₀, rfl⟩

/-- Underlying submodule characterization of `PaperLib.LieSubalgebra.baseChange`. -/
theorem baseChange_def (H : LieSubalgebra R L) :
    (baseChange A H).toSubmodule = H.toSubmodule.baseChange A :=
  rfl

@[simp, grind =]
theorem toSubmodule_baseChange (H : LieSubalgebra R L) :
    (baseChange A H : Submodule A (A ⊗[R] L)) = H.toSubmodule.baseChange A :=
  rfl

variable {A} in
/-- Pure tensors `a ⊗ₜ x` with `x ∈ H` belong to `PaperLib.LieSubalgebra.baseChange A H`. -/
theorem tmul_mem_baseChange_of_mem (H : LieSubalgebra R L) (a : A) {x : L} (hx : x ∈ H) :
    a ⊗ₜ[R] x ∈ baseChange A H :=
  H.toSubmodule.tmul_mem_baseChange_of_mem a hx

@[simp, grind =]
theorem baseChange_bot : baseChange A (⊥ : LieSubalgebra R L) = ⊥ := by
  rw [← _root_.LieSubalgebra.toSubmodule_inj, toSubmodule_baseChange, bot_toSubmodule,
    _root_.Submodule.baseChange_bot, bot_toSubmodule]

@[simp, grind =]
theorem baseChange_top : baseChange A (⊤ : LieSubalgebra R L) = ⊤ := by
  rw [← _root_.LieSubalgebra.toSubmodule_inj, toSubmodule_baseChange, top_toSubmodule,
    _root_.Submodule.baseChange_top, top_toSubmodule]

variable {A}

/-- Preimage of an `A`-Lie subalgebra `S : LieSubalgebra A (A ⊗[R] L)` along `x ↦ 1 ⊗ₜ x`. -/
@[expose]
def comapOneTmul (S : LieSubalgebra A (A ⊗[R] L)) : LieSubalgebra R L where
  __ := (S.toSubmodule.restrictScalars R).comap (TensorProduct.mk R A L 1)
  lie_mem' {x y} hx hy := by
    change (1 : A) ⊗ₜ[R] ⁅x, y⁆ ∈ S
    have hbr : (1 : A) ⊗ₜ[R] ⁅x, y⁆ = ⁅(1 : A) ⊗ₜ[R] x, (1 : A) ⊗ₜ[R] y⁆ := by simp
    exact hbr ▸ S.lie_mem hx hy

/-- Underlying submodule characterization of `PaperLib.LieSubalgebra.comapOneTmul`. -/
theorem comapOneTmul_def (S : LieSubalgebra A (A ⊗[R] L)) :
    (comapOneTmul S : Submodule R L) =
      (S.toSubmodule.restrictScalars R).comap (TensorProduct.mk R A L 1) :=
  rfl

@[simp, grind =]
theorem toSubmodule_comapOneTmul (S : LieSubalgebra A (A ⊗[R] L)) :
    (comapOneTmul S).toSubmodule =
      (S.toSubmodule.restrictScalars R).comap (TensorProduct.mk R A L 1) :=
  rfl

@[simp, grind =]
theorem mem_comapOneTmul_iff (S : LieSubalgebra A (A ⊗[R] L)) (x : L) :
    x ∈ comapOneTmul S ↔ (1 : A) ⊗ₜ[R] x ∈ S :=
  Iff.rfl

end BaseChange

section AlgClosedLieDescent

variable {K Ω L : Type*} [Field K] [PerfectField K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  [LieRing L] [LieAlgebra K L]

/-- **Galois descent of Lie subalgebras.** Over a perfect field `K` and an algebraically closed
extension `Ω`, any `Aut(Ω / K)`-invariant `Ω`-Lie subalgebra `S` of `Ω ⊗[K] L` is the scalar
extension of `PaperLib.LieSubalgebra.comapOneTmul S`. -/
theorem baseChange_comapOneTmul_eq_of_forall_algEquiv_mem (S : LieSubalgebra Ω (Ω ⊗[K] L))
    (hS : ∀ σ : Ω ≃ₐ[K] Ω, ∀ x ∈ S, TensorProduct.map σ.toLinearMap LinearMap.id x ∈ S) :
    baseChange Ω (comapOneTmul S) = S := by
  rw [← _root_.LieSubalgebra.toSubmodule_inj, toSubmodule_baseChange, toSubmodule_comapOneTmul]
  exact PaperLib.Submodule.baseChange_comap_eq_of_forall_algEquiv_mem S.toSubmodule hS

/-- An `Ω`-Lie subalgebra of `Ω ⊗[K] L` arises as `PaperLib.LieSubalgebra.baseChange Ω H` for a
unique `K`-Lie subalgebra `H ≤ L` if and only if it is invariant under `σ ⊗ id` for all
`σ : Ω ≃ₐ[K] Ω`. -/
theorem existsUnique_baseChange_eq_iff_forall_algEquiv_mem (S : LieSubalgebra Ω (Ω ⊗[K] L)) :
    (∃! H : LieSubalgebra K L, baseChange Ω H = S) ↔
      ∀ σ : Ω ≃ₐ[K] Ω, ∀ x ∈ S, TensorProduct.map σ.toLinearMap LinearMap.id x ∈ S := by
  constructor
  · rintro ⟨H, rfl, -⟩ σ x hx
    exact H.toSubmodule.map_mem_baseChange σ.toLinearMap hx
  · intro hS
    refine ⟨comapOneTmul S, baseChange_comapOneTmul_eq_of_forall_algEquiv_mem S hS, fun H hH ↦ ?_⟩
    rw [← _root_.LieSubalgebra.toSubmodule_inj]
    refine _root_.Submodule.baseChange_injective (A := Ω) ?_
    rw [← toSubmodule_baseChange, ← toSubmodule_baseChange, hH,
      baseChange_comapOneTmul_eq_of_forall_algEquiv_mem S hS]

/-- Galois descent of `Aut(Ω / K)`-invariant Lie subalgebras preserves `finrank`. -/
theorem finrank_comapOneTmul_eq_of_forall_algEquiv_mem (S : LieSubalgebra Ω (Ω ⊗[K] L))
    (hS : ∀ σ : Ω ≃ₐ[K] Ω, ∀ x ∈ S, TensorProduct.map σ.toLinearMap LinearMap.id x ∈ S) :
    Module.finrank K (comapOneTmul S) = Module.finrank Ω S :=
  PaperLib.Submodule.finrank_comap_eq_of_forall_algEquiv_mem S.toSubmodule hS

end AlgClosedLieDescent

end PaperLib.LieSubalgebra

/-! ### Conjugation action and descent on endomorphism and skew-adjoint Lie subalgebras -/

namespace PaperLib.LinearMap

open _root_.LinearMap

section EndConj

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Semilinear conjugation of an `A`-linear endomorphism `f : Module.End A (A ⊗[R] M)` by
`σ ⊗ id` for `σ : A ≃ₐ[R] A`. -/
@[expose]
def endConj (σ : A ≃ₐ[R] A) (f : Module.End A (A ⊗[R] M)) : Module.End A (A ⊗[R] M) where
  toFun x := TensorProduct.map σ.toLinearMap LinearMap.id
    (f (TensorProduct.map σ.symm.toLinearMap LinearMap.id x))
  map_add' x y := by simp [map_add]
  map_smul' c x := by
    rw [tensorMap_algEquiv_smul, map_smul, tensorMap_algEquiv_smul, RingHom.id_apply,
      AlgEquiv.apply_symm_apply]

/-- Explicit evaluation formula for `PaperLib.LinearMap.endConj`. -/
theorem endConj_def (σ : A ≃ₐ[R] A) (f : Module.End A (A ⊗[R] M)) (x : A ⊗[R] M) :
    endConj σ f x = TensorProduct.map σ.toLinearMap LinearMap.id
      (f (TensorProduct.map σ.symm.toLinearMap LinearMap.id x)) :=
  rfl

@[simp, grind =]
theorem endConj_apply (σ : A ≃ₐ[R] A) (f : Module.End A (A ⊗[R] M)) (x : A ⊗[R] M) :
    endConj σ f x = TensorProduct.map σ.toLinearMap LinearMap.id
      (f (TensorProduct.map σ.symm.toLinearMap LinearMap.id x)) :=
  rfl

@[simp, grind =]
theorem endConj_zero (σ : A ≃ₐ[R] A) : endConj σ (0 : Module.End A (A ⊗[R] M)) = 0 :=
  _root_.LinearMap.ext fun _ ↦ by simp

@[simp, grind =]
theorem endConj_add (σ : A ≃ₐ[R] A) (f g : Module.End A (A ⊗[R] M)) :
    endConj σ (f + g) = endConj σ f + endConj σ g :=
  _root_.LinearMap.ext fun _ ↦ by simp [map_add]

@[simp, grind =]
theorem endConj_smul (σ : A ≃ₐ[R] A) (c : A) (f : Module.End A (A ⊗[R] M)) :
    endConj σ (c • f) = σ c • endConj σ f :=
  _root_.LinearMap.ext fun _ ↦ by simp [tensorMap_algEquiv_smul]

@[simp, grind =]
theorem endConj_lie (σ : A ≃ₐ[R] A) (f g : Module.End A (A ⊗[R] M)) :
    endConj σ ⁅f, g⁆ = ⁅endConj σ f, endConj σ g⁆ := by
  refine _root_.LinearMap.ext fun x ↦ ?_
  change TensorProduct.map σ.toLinearMap LinearMap.id
      (f (g (TensorProduct.map σ.symm.toLinearMap LinearMap.id x)) -
        g (f (TensorProduct.map σ.symm.toLinearMap LinearMap.id x))) =
    endConj σ f (endConj σ g x) - endConj σ g (endConj σ f x)
  simp [tensorMap_algEquiv_symm_apply]

@[simp, grind =]
theorem endConj_baseChange (σ : A ≃ₐ[R] A) (f : Module.End R M) :
    endConj σ (f.baseChange A) = f.baseChange A := by
  ext m; simp

end EndConj

section EndConjDescent

variable {K Ω V : Type*} [Field K] [PerfectField K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  [AddCommGroup V] [Module K V]

/-- Over a perfect field `K` and an algebraically closed extension `Ω`, an `Ω`-linear endomorphism
`f : Module.End Ω (Ω ⊗[K] V)` is fixed by `PaperLib.LinearMap.endConj σ` for every
`σ : Ω ≃ₐ[K] Ω` if and only if it arises as `g.baseChange Ω` for a `K`-linear endomorphism
`g : Module.End K V`. -/
theorem forall_endConj_eq_self_iff (f : Module.End Ω (Ω ⊗[K] V)) :
    (∀ σ : Ω ≃ₐ[K] Ω, endConj σ f = f) ↔ ∃ g : Module.End K V, g.baseChange Ω = f := by
  constructor
  · intro hf
    have hinj : Function.Injective (TensorProduct.mk K Ω V 1) := fun v w hvw ↦ by
      have h0 : (1 : Ω) ⊗ₜ[K] (v - w) = 0 := by
        rw [TensorProduct.tmul_sub]; exact sub_eq_zero.mpr hvw
      exact sub_eq_zero.mp ((Module.FaithfullyFlat.one_tmul_eq_zero_iff K V (v - w)).mp h0)
    let e := LinearEquiv.ofInjective (TensorProduct.mk K Ω V 1) hinj
    have hmem (v : V) : f (1 ⊗ₜ[K] v) ∈ _root_.LinearMap.range (TensorProduct.mk K Ω V 1) :=
      (PaperLib.IsAlgClosed.forall_tensorMap_algEquiv_eq_self_iff _).mp fun σ ↦ by
        simpa [endConj_apply] using DFunLike.congr_fun (hf σ) (1 ⊗ₜ[K] v)
    let g : Module.End K V :=
      e.symm.toLinearMap.comp (((f.restrictScalars K).comp (TensorProduct.mk K Ω V 1)).codRestrict
        (_root_.LinearMap.range (TensorProduct.mk K Ω V 1)) hmem)
    have hg (v : V) : (1 : Ω) ⊗ₜ[K] g v = f (1 ⊗ₜ[K] v) :=
      congrArg Subtype.val (e.apply_symm_apply ⟨f (1 ⊗ₜ[K] v), hmem v⟩)
    exact ⟨g, by ext v; simpa using hg v⟩
  · rintro ⟨g, rfl⟩ σ
    exact endConj_baseChange σ g

end EndConjDescent

end PaperLib.LinearMap

namespace PaperLib.LieSubalgebra

open _root_.LieSubalgebra

section EndBaseChange

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie span over `A` of the base-changed operators from `𝔥 : LieSubalgebra R (Module.End R M)`
already coincides as an `A`-submodule with their `A`-linear span. -/
theorem toSubmodule_lieSpan_baseChange (𝔥 : LieSubalgebra R (Module.End R M)) :
    (_root_.LieSubalgebra.lieSpan A (Module.End A (A ⊗[R] M))
      (Set.range fun f : 𝔥 ↦ (f : Module.End R M).baseChange A)).toSubmodule =
      _root_.Submodule.span A (Set.range fun f : 𝔥 ↦ (f : Module.End R M).baseChange A) := by
  refine le_antisymm ?_ (_root_.Submodule.span_le.mpr _root_.LieSubalgebra.subset_lieSpan)
  let S : LieSubalgebra A (Module.End A (A ⊗[R] M)) :=
    { toSubmodule :=
        _root_.Submodule.span A (Set.range fun f : 𝔥 ↦ (f : Module.End R M).baseChange A)
      lie_mem' := fun hx hy ↦ by
        refine _root_.Submodule.span_induction (fun _ hf ↦ ?_) (by simp)
          (fun a b _ _ ha hb ↦ by rw [add_lie]; exact _root_.Submodule.add_mem _ ha hb)
          (fun c a _ ha ↦ by rw [smul_lie]; exact _root_.Submodule.smul_mem _ _ ha) hx
        obtain ⟨f₀, rfl⟩ := hf
        refine _root_.Submodule.span_induction (fun _ hg ↦ ?_) (by simp)
          (fun a b _ _ ha hb ↦ by rw [lie_add]; exact _root_.Submodule.add_mem _ ha hb)
          (fun c a _ ha ↦ by rw [lie_smul]; exact _root_.Submodule.smul_mem _ _ ha) hy
        obtain ⟨g₀, rfl⟩ := hg
        have hbr : ⁅(f₀ : Module.End R M).baseChange A, (g₀ : Module.End R M).baseChange A⁆ =
            ((⁅f₀, g₀⁆ : 𝔥) : Module.End R M).baseChange A := by ext z; simp [Ring.lie_def]
        exact hbr ▸ _root_.Submodule.subset_span ⟨⁅f₀, g₀⁆, rfl⟩ }
  exact (_root_.LieSubalgebra.lieSpan_le (L := Module.End A (A ⊗[R] M)) (K := S)).mpr
    fun _ hx ↦ _root_.Submodule.subset_span hx

/-- Conjugation `PaperLib.LinearMap.endConj σ` preserves the `A`-Lie span generated by the
base-changed operators of any `R`-Lie subalgebra `𝔥 ≤ Module.End R M`. -/
theorem endConj_mem_lieSpan_baseChange (𝔥 : LieSubalgebra R (Module.End R M)) (σ : A ≃ₐ[R] A)
    {f : Module.End A (A ⊗[R] M)}
    (hf : f ∈ _root_.LieSubalgebra.lieSpan A (Module.End A (A ⊗[R] M))
      (Set.range fun g : 𝔥 ↦ (g : Module.End R M).baseChange A)) :
    PaperLib.LinearMap.endConj σ f ∈ _root_.LieSubalgebra.lieSpan A (Module.End A (A ⊗[R] M))
      (Set.range fun g : 𝔥 ↦ (g : Module.End R M).baseChange A) := by
  let 𝔥A := _root_.LieSubalgebra.lieSpan A (Module.End A (A ⊗[R] M))
    (Set.range fun g : 𝔥 ↦ (g : Module.End R M).baseChange A)
  let S : LieSubalgebra A (Module.End A (A ⊗[R] M)) :=
    { toSubmodule :=
        { carrier := {x | PaperLib.LinearMap.endConj σ x ∈ 𝔥A}
          add_mem' := fun ha hb ↦ by
            simp only [Set.mem_ofPred_eq, PaperLib.LinearMap.endConj_add]
            exact 𝔥A.add_mem ha hb
          zero_mem' := by
            simp only [Set.mem_ofPred_eq, PaperLib.LinearMap.endConj_zero]
            exact 𝔥A.zero_mem
          smul_mem' := fun c _ hx ↦ by
            simp only [Set.mem_ofPred_eq, PaperLib.LinearMap.endConj_smul]
            exact 𝔥A.smul_mem (σ c) hx }
      lie_mem' := fun hx hy ↦ by
        change PaperLib.LinearMap.endConj σ ⁅_, _⁆ ∈ 𝔥A
        rw [PaperLib.LinearMap.endConj_lie]; exact 𝔥A.lie_mem hx hy }
  have hle : 𝔥A ≤ S := _root_.LieSubalgebra.lieSpan_le.mpr (by
    rintro _ ⟨g, rfl⟩
    change PaperLib.LinearMap.endConj σ ((g : Module.End R M).baseChange A) ∈ 𝔥A
    rw [PaperLib.LinearMap.endConj_baseChange]
    exact _root_.LieSubalgebra.subset_lieSpan ⟨g, rfl⟩)
  exact hle hf

end EndBaseChange

section FieldEndBaseChange

variable {F : Type*} (L : Type*) {V : Type*} [Field F] [Field L] [Algebra F L]
  [AddCommGroup V] [Module F V]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Over any field extension `L / F`, scalar extension faithfully reflects membership in any
endomorphism Lie subalgebra `𝔥 ≤ Module.End F V`. -/
@[simp]
theorem baseChange_mem_lieSpan_baseChange_iff (𝔥 : LieSubalgebra F (Module.End F V))
    (f : Module.End F V) :
    f.baseChange L ∈ _root_.LieSubalgebra.lieSpan L (Module.End L (L ⊗[F] V))
      (Set.range fun g : 𝔥 ↦ (g : Module.End F V).baseChange L) ↔ f ∈ 𝔥 := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ _root_.LieSubalgebra.subset_lieSpan ⟨(⟨f, hf⟩ : 𝔥), rfl⟩⟩
  classical
  let bL := Module.Free.chooseBasis F L
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr
    ((map_ne_zero_iff _ bL.repr.injective).mpr (one_ne_zero : (1 : L) ≠ 0))
  let p : L →ₗ[F] F := (bL.repr 1 i₀)⁻¹ • bL.coord i₀
  have hp1 : p 1 = 1 := by simp [p, inv_mul_cancel₀ (Finsupp.mem_support_iff.mp hi₀)]
  let retract (T : Module.End L (L ⊗[F] V)) : Module.End F V :=
    (TensorProduct.lid F V).toLinearMap ∘ₗ p.rTensor V ∘ₗ T.restrictScalars F ∘ₗ
      TensorProduct.mk F L V 1
  have hret_add (T₁ T₂ : Module.End L (L ⊗[F] V)) :
      retract (T₁ + T₂) = retract T₁ + retract T₂ := by ext v; simp [retract]
  have hret_smul (c : L) (g : Module.End F V) : retract (c • g.baseChange L) = p c • g := by
    ext v; simp [retract, TensorProduct.smul_tmul']
  have hret_id (g : Module.End F V) : retract (g.baseChange L) = g := by
    simpa [hp1] using hret_smul 1 g
  have hmem : f.baseChange L ∈
      _root_.Submodule.span L (Set.range fun g : 𝔥 ↦ (g : Module.End F V).baseChange L) := by
    rwa [← toSubmodule_lieSpan_baseChange]
  have hret_all :
      ∀ T ∈ _root_.Submodule.span L (Set.range fun g : 𝔥 ↦ (g : Module.End F V).baseChange L),
      ∀ c : L, retract (c • T) ∈ 𝔥.toSubmodule := fun T hT ↦
    _root_.Submodule.span_induction
      (fun _ ⟨g, hg⟩ c ↦ by rw [← hg, hret_smul]; exact 𝔥.smul_mem (p c) g.2)
      (fun c ↦ by simp [retract])
      (fun a b _ _ ha hb c ↦ by
        rw [smul_add, hret_add]; exact _root_.Submodule.add_mem _ (ha c) (hb c))
      (fun d a _ ha c ↦ by rw [smul_smul]; exact ha (c * d)) hT
  simpa [hret_id] using hret_all _ hmem 1

end FieldEndBaseChange

end PaperLib.LieSubalgebra

namespace PaperLib.LinearMap.BilinForm

open _root_.LinearMap (BilinForm)
open _root_.LinearMap.BilinForm

section SkewAdjointBaseChange

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Scalar extension of an `R`-linear endomorphism preserves skew-adjointness, and reflects it
whenever `A` is `R`-torsion-free (`FaithfulSMul R A`). -/
@[simp, grind =]
theorem baseChange_mem_skewAdjointLieSubalgebra_iff [FaithfulSMul R A]
    (B : BilinForm R M) (f : Module.End R M) :
    f.baseChange A ∈ skewAdjointLieSubalgebra (B.baseChange A) ↔
      f ∈ skewAdjointLieSubalgebra B := by
  change f.baseChange A ∈ (B.baseChange A).skewAdjointSubmodule ↔ f ∈ B.skewAdjointSubmodule
  rw [_root_.LinearMap.mem_skewAdjointSubmodule, _root_.LinearMap.mem_skewAdjointSubmodule]
  constructor
  · intro hf x y
    have hxy := hf (1 ⊗ₜ[R] x) (1 ⊗ₜ[R] y)
    simp only [Pi.neg_apply, _root_.LinearMap.baseChange_tmul, map_neg,
      BilinForm.baseChange_tmul, one_mul, ← Algebra.algebraMap_eq_smul_one] at hxy
    rw [← map_neg] at hxy
    rw [Pi.neg_apply, map_neg]
    exact FaithfulSMul.algebraMap_injective R A hxy
  · intro hf x y
    induction x using TensorProduct.inductionOn with
    | tmul a v =>
      induction y using TensorProduct.inductionOn with
      | tmul b w =>
        have hvw : B (f v) w = -B v (f w) := by simpa [Pi.neg_apply, map_neg] using hf v w
        simp [Pi.neg_apply, hvw]
      | add y₁ y₂ hy₁ hy₂ =>
        simp only [Pi.neg_apply, map_add, map_neg, neg_add] at hy₁ hy₂ ⊢; rw [hy₁, hy₂]
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, _root_.LinearMap.add_apply, hx₁, hx₂]

/-- Semilinear conjugation `PaperLib.LinearMap.endConj σ` preserves
`skewAdjointLieSubalgebra (B.baseChange A)`. -/
theorem endConj_mem_skewAdjointLieSubalgebra (B : BilinForm R M) (σ : A ≃ₐ[R] A)
    {f : Module.End A (A ⊗[R] M)} (hf : f ∈ skewAdjointLieSubalgebra (B.baseChange A)) :
    PaperLib.LinearMap.endConj σ f ∈ skewAdjointLieSubalgebra (B.baseChange A) := by
  change PaperLib.LinearMap.endConj σ f ∈ (B.baseChange A).skewAdjointSubmodule
  rw [_root_.LinearMap.mem_skewAdjointSubmodule]
  have hf' := (_root_.LinearMap.mem_skewAdjointSubmodule f).mp hf
  intro x y
  rw [Pi.neg_apply, PaperLib.LinearMap.endConj_apply, PaperLib.LinearMap.endConj_apply, map_neg]
  conv_lhs => rw [← tensorMap_algEquiv_apply_symm σ y, baseChange_tensorMap_algEquiv]
  conv_rhs => rw [← tensorMap_algEquiv_apply_symm σ x, baseChange_tensorMap_algEquiv, ← map_neg]
  exact congrArg σ (by simpa [Pi.neg_apply, map_neg] using hf' _ _)

/-- Over any field extension `L / F`, if `𝔥 ≤ skewAdjointLieSubalgebra B` has `L`-Lie span equal
to `skewAdjointLieSubalgebra (B.baseChange L)`, then `𝔥 = skewAdjointLieSubalgebra B`. -/
theorem eq_skewAdjointLieSubalgebra_of_lieSpan_baseChange_eq {F L V : Type*}
    [Field F] [Field L] [Algebra F L] [AddCommGroup V] [Module F V]
    {B : BilinForm F V} {𝔥 : LieSubalgebra F (Module.End F V)}
    (h𝔥 : 𝔥 ≤ skewAdjointLieSubalgebra B)
    (heq : _root_.LieSubalgebra.lieSpan L (Module.End L (L ⊗[F] V))
      (Set.range fun f : 𝔥 ↦ (f : Module.End F V).baseChange L) =
        skewAdjointLieSubalgebra (B.baseChange L)) :
    𝔥 = skewAdjointLieSubalgebra B := by
  refine le_antisymm h𝔥 fun f hf ↦
    (PaperLib.LieSubalgebra.baseChange_mem_lieSpan_baseChange_iff L 𝔥 f).mp ?_
  rw [heq]
  exact (baseChange_mem_skewAdjointLieSubalgebra_iff (A := L) B f).mpr hf

end SkewAdjointBaseChange

end PaperLib.LinearMap.BilinForm

/-! ### Concrete `[Nontrivial]` witnesses over `ℚ ⊆ ℂ` -/

namespace PaperLib.IsAlgClosed

private theorem complex_I_ne_neg_self : (-Complex.I : ℂ) ≠ Complex.I := fun h ↦
  Complex.I_ne_zero ((mul_eq_zero.mp
    (by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp h : (2 : ℂ) * Complex.I = 0)).resolve_left
      two_ne_zero)

private noncomputable def ratComplexCoord (i : Fin 2) : ℂ ⊗[ℚ] (Fin 2 → ℚ) →ₗ[ℂ] ℂ :=
  _root_.LinearMap.liftBaseChange ℂ (Algebra.linearMap ℚ ℂ ∘ₗ _root_.LinearMap.proj i)

private theorem ratComplexCoord_tmul (i : Fin 2) (c : ℂ) (v : Fin 2 → ℚ) :
    ratComplexCoord i (c ⊗ₜ[ℚ] v) = c * (v i : ℂ) := by
  simp [ratComplexCoord]

/-- On the `2`-dimensional space `Fin 2 → ℚ`, the complex line `ℂ ∙ (i ⊗ₜ (1, 1))` has a generator
moved by complex conjugation, yet is `Aut(ℂ / ℚ)`-invariant and descends uniquely to the proper
nonzero `1`-dimensional `ℚ`-subspace `ℚ ∙ (1, 1)`. -/
theorem complex_rat_invariant_line_descends :
    let d : Fin 2 → ℚ := fun _ ↦ 1
    let W : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)) := _root_.Submodule.span ℂ {(Complex.I : ℂ) ⊗ₜ[ℚ] d}
    TensorProduct.map (Complex.conjAe.restrictScalars ℚ).toLinearMap LinearMap.id
        ((Complex.I : ℂ) ⊗ₜ[ℚ] d) ≠ (Complex.I : ℂ) ⊗ₜ[ℚ] d ∧
      (∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ x ∈ W, TensorProduct.map σ.toLinearMap LinearMap.id x ∈ W) ∧
      ((W.restrictScalars ℚ).comap (TensorProduct.mk ℚ ℂ (Fin 2 → ℚ) 1) =
        _root_.Submodule.span ℚ {d}) ∧
      ⊥ < _root_.Submodule.span ℚ {d} ∧ _root_.Submodule.span ℚ {d} < ⊤ ∧
      Module.finrank ℚ ((W.restrictScalars ℚ).comap (TensorProduct.mk ℚ ℂ (Fin 2 → ℚ) 1)) = 1 := by
  intro d W
  have hd_ne : d ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hW_eq : W = (_root_.Submodule.span ℚ {d}).baseChange ℂ := by
    rw [_root_.Submodule.baseChange_span, Set.image_singleton, TensorProduct.mk_apply]
    refine le_antisymm
      (_root_.Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      (_root_.Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · rw [← mul_one Complex.I, ← smul_eq_mul, ← TensorProduct.smul_tmul']
      exact _root_.Submodule.smul_mem _ Complex.I (_root_.Submodule.mem_span_singleton_self _)
    · have h1 : (1 : ℂ) ⊗ₜ[ℚ] d = (-Complex.I) • ((Complex.I : ℂ) ⊗ₜ[ℚ] d) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, neg_mul, Complex.I_mul_I, neg_neg]
      exact h1 ▸ _root_.Submodule.smul_mem _ (-Complex.I)
        (_root_.Submodule.mem_span_singleton_self _)
  have hinv : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ x ∈ W, TensorProduct.map σ.toLinearMap LinearMap.id x ∈ W := by
    rw [hW_eq]
    exact fun σ _ hx ↦ (_root_.Submodule.span ℚ {d}).map_mem_baseChange σ.toLinearMap hx
  have hcomap : (W.restrictScalars ℚ).comap (TensorProduct.mk ℚ ℂ (Fin 2 → ℚ) 1) =
      _root_.Submodule.span ℚ {d} :=
    _root_.Submodule.baseChange_injective (A := ℂ)
      ((PaperLib.Submodule.baseChange_comap_eq_of_forall_algEquiv_mem W hinv).trans hW_eq)
  refine ⟨fun heq ↦ ?_, hinv, hcomap,
    (bot_lt_iff_ne_bot.mpr (_root_.Submodule.span_singleton_eq_bot.not.mpr hd_ne)),
    lt_top_iff_ne_top.mpr fun htop ↦ ?_, by rw [hcomap, finrank_span_singleton hd_ne]⟩
  · have h0 := congrArg (ratComplexCoord (0 : Fin 2)) heq
    simp only [TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, AlgEquiv.restrictScalars_apply,
      Complex.conjAe_coe, Complex.conj_I, _root_.LinearMap.id_apply, ratComplexCoord_tmul, d,
      Rat.cast_one, mul_one] at h0
    exact complex_I_ne_neg_self h0
  · obtain ⟨c, hc⟩ := _root_.Submodule.mem_span_singleton.mp
      (htop ▸ _root_.Submodule.mem_top : (Pi.single (0 : Fin 2) (1 : ℚ) : Fin 2 → ℚ) ∈ _)
    exact one_ne_zero ((by simpa [d] using congrFun hc 0 : c = 1).symm.trans
      (by simpa [d] using congrFun hc 1 : c = 0))

/-- On `Fin 2 → ℚ` equipped with the standard Euclidean form `B(x, y) = x 0 * y 0 + x 1 * y 1`,
the complex isotropic line `ℂ ∙ (1 ⊗ₜ e₀ + i ⊗ₜ e₁)` (`ℂ ∙ (1, i)`) has complex dimension `1`
and is isotropic for `B.baseChange ℂ`, but is not `Aut(ℂ / ℚ)`-invariant, meets `1 ⊗ₜ (Fin 2 → ℚ)`
only at `0`, and does not descend to any `ℚ`-subspace of `Fin 2 → ℚ`. -/
theorem complex_rat_isotropic_line_not_descends :
    let B : _root_.LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
      _root_.LinearMap.BilinForm.linMulLin (_root_.LinearMap.proj (0 : Fin 2))
          (_root_.LinearMap.proj (0 : Fin 2)) +
        _root_.LinearMap.BilinForm.linMulLin (_root_.LinearMap.proj (1 : Fin 2))
          (_root_.LinearMap.proj (1 : Fin 2))
    let u : ℂ ⊗[ℚ] (Fin 2 → ℚ) :=
      (1 : ℂ) ⊗ₜ[ℚ] Pi.single (0 : Fin 2) (1 : ℚ) +
        Complex.I ⊗ₜ[ℚ] Pi.single (1 : Fin 2) (1 : ℚ)
    let W : Submodule ℂ (ℂ ⊗[ℚ] (Fin 2 → ℚ)) := _root_.Submodule.span ℂ {u}
    Module.finrank ℂ W = 1 ∧
      B.baseChange ℂ u u = 0 ∧
      ¬ (∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ x ∈ W, TensorProduct.map σ.toLinearMap LinearMap.id x ∈ W) ∧
      (W.restrictScalars ℚ).comap (TensorProduct.mk ℚ ℂ (Fin 2 → ℚ) 1) = ⊥ ∧
      ¬ ∃ p : Submodule ℚ (Fin 2 → ℚ), p.baseChange ℂ = W := by
  intro B u W
  have hu0 : ratComplexCoord (0 : Fin 2) u = 1 := by simp [u, ratComplexCoord_tmul]
  have hu1 : ratComplexCoord (1 : Fin 2) u = Complex.I := by simp [u, ratComplexCoord_tmul]
  have hu_ne : u ≠ 0 := fun h ↦ by rw [h, map_zero] at hu0; exact one_ne_zero hu0.symm
  have hnot_inv :
      ¬ (∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ x ∈ W, TensorProduct.map σ.toLinearMap LinearMap.id x ∈ W) := by
    intro hinv
    obtain ⟨c, hc⟩ := _root_.Submodule.mem_span_singleton.mp
      (hinv (Complex.conjAe.restrictScalars ℚ) u (_root_.Submodule.mem_span_singleton_self u))
    have hc0 : c = 1 := by
      have h0 := congrArg (ratComplexCoord (0 : Fin 2)) hc
      simpa [u, ratComplexCoord_tmul, hu0] using h0
    have hc1 : c * Complex.I = -Complex.I := by
      have h1 := congrArg (ratComplexCoord (1 : Fin 2)) hc
      simpa [u, ratComplexCoord_tmul, hu1] using h1
    rw [hc0, one_mul] at hc1
    exact complex_I_ne_neg_self hc1.symm
  refine ⟨finrank_span_singleton hu_ne, by simp [B, u], hnot_inv,
    (_root_.Submodule.eq_bot_iff _).mpr ?_,
    fun ⟨p, hp⟩ ↦ hnot_inv fun σ _ hx ↦ hp ▸ p.map_mem_baseChange σ.toLinearMap (hp.symm ▸ hx)⟩
  intro v hv
  obtain ⟨c, hc⟩ := _root_.Submodule.mem_span_singleton.mp hv
  have hc0 : c = v 0 := by
    simpa [ratComplexCoord_tmul, hu0] using congrArg (ratComplexCoord (0 : Fin 2)) hc
  have hc1 : (v 0 : ℂ) * Complex.I = v 1 := by
    rw [← hc0]; simpa [ratComplexCoord_tmul, hu1] using congrArg (ratComplexCoord (1 : Fin 2)) hc
  have him := congrArg Complex.im hc1
  simp only [Complex.mul_im, Complex.ratCast_re, Complex.I_im, mul_one, Complex.ratCast_im,
    Complex.I_re, mul_zero, add_zero] at him
  have hv0 : v 0 = 0 := Rat.cast_eq_zero.mp him
  have hv1 : v 1 = 0 := by
    rw [hv0, Rat.cast_zero, zero_mul] at hc1
    exact Rat.cast_eq_zero.mp hc1.symm
  ext ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact hv0
  | 1, _ => exact hv1

end PaperLib.IsAlgClosed
