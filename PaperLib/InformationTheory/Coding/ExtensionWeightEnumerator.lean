module

public import PaperLib.InformationTheory.Coding.GeneralizedCovering.Basic
public import PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FinCases

/-!
# Jurrius Extension Weight Enumerator for Linear Codes

This module defines higher weight counts and Jurrius's extension weight enumerator for linear
codes `C : TauCeti.LinearCode F ι`, constructs canonical tensor-product and coordinate
identifications for `CodingTheory.scalarExtend E C`, and proves Jurrius's weight enumerator
identity expressing the Hamming weight distribution of `scalarExtend E C` via higher weight
counts of `C`:

1. **Higher weight counts (`CodingTheory.higherWeightCount`)**: $A_w^{(r)}(C)$, the number of
   `r`-dimensional subcodes `W ≤ C` of support size `w`, with evaluations at `r = 0`,
   `r > finrank F C`, `w = 0`, and `(q - 1) * A_w^(1)(C) = A_w(C)`.
2. **Jurrius weight enumerator (`CodingTheory.jurriusWeightEnumerator`)**:
   $\sum_{r = 0}^{\dim_F C} A_w^{(r)}(C) \prod_{i = 0}^{r - 1} (Q - q^i)$, plus evaluations at
   `w = 0` and `Q = q`.
3. **Tensor-product and coordinate equivalences**: `CodingTheory.scalarExtendEquivTensorProduct`
   identifying `E ⊗[F] C ≃ₗ[E] scalarExtend E C`, `CodingTheory.scalarExtendEquivPi`, and
   `CodingTheory.scalarExtendEquivPiOfBasis`.
4. **Main theorem (`CodingTheory.weightDistribution_scalarExtend_eq_jurriusWeightEnumerator`)**:
   `(scalarExtend E C : Set (ι → E)).weightDistribution w = jurriusWeightEnumerator C w |E|` for
   finite `F`, `E / F`, and `ι`, proved constructively via associated subcodes and fiber counting.
5. **Specializations and concrete witness**: specializations to `w = 0`, `E = F`, and
   `TauCeti.repetitionCode (ZMod 2) (Fin 2)` over `GaloisField 2 2`.
-/

public section

open Finset Function Set
open scoped TensorProduct

namespace CodingTheory

open TauCeti

/-! ### 1. Higher weight counts and Jurrius weight enumerator -/

section HigherWeightCounts

/-- The `r`-th higher weight count $A_w^{(r)}(C)$ of a linear code `C : TauCeti.LinearCode F ι`,
counting `r`-dimensional `F`-subcodes `W ≤ C` with coordinate support size `w`. -/
noncomputable def higherWeightCount {F ι : Type*} [Field F]
    (C : TauCeti.LinearCode F ι) (r w : ℕ) : ℕ :=
  Set.ncard {W : TauCeti.LinearCode F ι |
    W ≤ C ∧ Module.finrank F W = r ∧ (TauCeti.subcodeSupport W).ncard = w}

/-- Definitional expansion of `CodingTheory.higherWeightCount`. -/
theorem higherWeightCount_def {F ι : Type*} [Field F]
    (C : TauCeti.LinearCode F ι) (r w : ℕ) :
    higherWeightCount C r w = Set.ncard {W : TauCeti.LinearCode F ι |
      W ≤ C ∧ Module.finrank F W = r ∧ (TauCeti.subcodeSupport W).ncard = w} := by
  rfl

/-- At dimension `r = 0`, `higherWeightCount C 0 w` equals `1` if `w = 0` and `0` otherwise. -/
theorem higherWeightCount_zero_left {F ι : Type*} [Field F] [Finite ι]
    (C : TauCeti.LinearCode F ι) (w : ℕ) :
    higherWeightCount C 0 w = if w = 0 then 1 else 0 := by
  rw [higherWeightCount_def]
  have hset : {W : TauCeti.LinearCode F ι |
      W ≤ C ∧ Module.finrank F W = 0 ∧ (TauCeti.subcodeSupport W).ncard = w} =
      if w = 0 then {(⊥ : TauCeti.LinearCode F ι)} else ∅ := by
    ext W
    simp only [Set.mem_ofPred_eq]
    by_cases hw : w = 0
    · subst hw
      simp only [ite_true, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hdim, _⟩ ↦ Submodule.finrank_eq_zero.mp hdim,
        fun hW ↦ hW ▸ ⟨bot_le, by simp, by simp⟩⟩
    · simp only [hw, ite_false, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hdim, hsupp⟩
      have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hdim
      subst hbot
      simp at hsupp
      exact hw hsupp.symm
  rw [hset]
  split_ifs <;> simp

/-- For `r > Module.finrank F C`, no subcode of `C` has dimension `r`, so `higherWeightCount`
vanishes. -/
theorem higherWeightCount_eq_zero_of_finrank_lt {F ι : Type*} [Field F] [Finite ι]
    {C : TauCeti.LinearCode F ι} {r : ℕ} (hr : Module.finrank F C < r) (w : ℕ) :
    higherWeightCount C r w = 0 := by
  rw [higherWeightCount_def]
  have hempty : {W : TauCeti.LinearCode F ι |
      W ≤ C ∧ Module.finrank F W = r ∧ (TauCeti.subcodeSupport W).ncard = w} = ∅ := by
    ext W
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hWC, hdim, -⟩
    have hle := Submodule.finrank_mono hWC
    omega
  rw [hempty, Set.ncard_empty]

/-- Every positive-dimensional subcode has nonempty finite support when `ι` is finite, so
`higherWeightCount C r 0 = 0` for all `0 < r`. -/
theorem higherWeightCount_eq_zero_of_pos_zero {F ι : Type*} [Field F] [Finite ι]
    (C : TauCeti.LinearCode F ι) {r : ℕ} (hr : 0 < r) :
    higherWeightCount C r 0 = 0 := by
  rw [higherWeightCount_def]
  have hempty : {W : TauCeti.LinearCode F ι |
      W ≤ C ∧ Module.finrank F W = r ∧ (TauCeti.subcodeSupport W).ncard = 0} = ∅ := by
    ext W
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hdim, hsupp⟩
    obtain ⟨c, hc0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (hdim ▸ hr)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h ↦ hc0 (Subtype.ext h))
    have hpos : 0 < (TauCeti.subcodeSupport W).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨i, TauCeti.mem_subcodeSupport.mpr ⟨c, c.2, hi⟩⟩
    omega
  rw [hempty, Set.ncard_empty]

/-- At `r = 1` and `w = 0`, `higherWeightCount C 1 0 = 0` whenever `ι` is finite. -/
theorem higherWeightCount_one_zero {F ι : Type*} [Field F] [Finite ι]
    (C : TauCeti.LinearCode F ι) :
    higherWeightCount C 1 0 = 0 :=
  higherWeightCount_eq_zero_of_pos_zero C Nat.one_pos

/-- Each `1`-dimensional subcode of support size `w ≠ 0` contains `|F| - 1` nonzero codewords of
weight `w`, yielding `(Fintype.card F - 1) * higherWeightCount C 1 w = weightDistribution C w`. -/
theorem mul_higherWeightCount_one {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]
    (C : TauCeti.LinearCode F ι) {w : ℕ} (hw : w ≠ 0) :
    (Fintype.card F - 1) * higherWeightCount C 1 w = (C : Set (ι → F)).weightDistribution w := by
  classical
  let _ : Finite (TauCeti.LinearCode F ι) := Finite.of_injective SetLike.coe SetLike.coe_injective
  let _ : Fintype (TauCeti.LinearCode F ι) := Fintype.ofFinite _
  let S₁ : Finset (TauCeti.LinearCode F ι) :=
    Finset.univ.filter fun W ↦
      W ≤ C ∧ Module.finrank F W = 1 ∧ (TauCeti.subcodeSupport W).ncard = w
  let Cw : Finset (ι → F) := Finset.univ.filter fun x ↦ x ∈ C ∧ hammingNorm x = w
  have hS₁ : S₁.card = higherWeightCount C 1 w := by
    rw [higherWeightCount_def, ← Set.ncard_coe_finset]
    congr 1; ext W; simp [S₁]
  have hCw : Cw.card = (C : Set (ι → F)).weightDistribution w := by
    rw [Set.weightDistribution_eq_card_filter (Set.toFinite _)]
    congr 1; ext x; simp [Cw]
  let f : (ι → F) → TauCeti.LinearCode F ι := fun x ↦ Submodule.span F ({x} : Set (ι → F))
  have hmaps : ∀ x ∈ Cw, f x ∈ S₁ := by
    intro x hx
    obtain ⟨hxC, hxw⟩ := (Finset.mem_filter.mp hx).2
    have hx0 : x ≠ 0 := fun h ↦ hw (by subst h; simpa [hammingNorm_zero] using hxw.symm)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxC), finrank_span_singleton hx0, ?_⟩
    rw [TauCeti.subcodeSupport_span_singleton, ← TauCeti.hammingNorm_eq_ncard_support, hxw]
  have hfib := Finset.card_eq_sum_card_fiberwise (f := f) (s := Cw) (t := S₁) hmaps
  have hfiber_card : ∀ W ∈ S₁, (Cw.filter fun x ↦ f x = W).card = Fintype.card F - 1 := by
    intro W hW
    obtain ⟨hWC, hdim, hsupp⟩ := (Finset.mem_filter.mp hW).2
    have hfilter : Cw.filter (fun x ↦ f x = W) =
        Finset.univ.filter fun x : ι → F ↦ x ∈ W ∧ x ≠ 0 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Cw, f]
      refine ⟨fun ⟨⟨_, hxw⟩, hfx⟩ ↦ ⟨hfx ▸ Submodule.mem_span_singleton_self x,
          fun h ↦ hw (by subst h; simpa [hammingNorm_zero] using hxw.symm)⟩,
        fun ⟨hxW, hx0⟩ ↦ ?_⟩
      have hfx_eq : Submodule.span F ({x} : Set (ι → F)) = W :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxW))
          ((finrank_span_singleton hx0).trans hdim.symm)
      refine ⟨⟨hWC hxW, ?_⟩, hfx_eq⟩
      rw [TauCeti.hammingNorm_eq_ncard_support, ← TauCeti.subcodeSupport_span_singleton,
        hfx_eq, hsupp]
    rw [hfilter]
    have hsplit : (Finset.univ.filter fun x : ι → F ↦ x ∈ W) =
        insert 0 (Finset.univ.filter fun x : ι → F ↦ x ∈ W ∧ x ≠ 0) := by
      ext x; by_cases hx0 : x = 0 <;> simp [hx0, W.zero_mem]
    have hnot : (0 : ι → F) ∉ Finset.univ.filter fun x : ι → F ↦ x ∈ W ∧ x ≠ 0 := by simp
    have hcard_insert := congrArg Finset.card hsplit
    rw [Finset.card_insert_of_notMem hnot] at hcard_insert
    have hWcard : (Finset.univ.filter fun x : ι → F ↦ x ∈ W).card = Fintype.card F := by
      have hset : ((Finset.univ.filter fun x : ι → F ↦ x ∈ W : Finset (ι → F)) : Set (ι → F)) =
          (W : Set (ι → F)) := by ext x; simp
      have hcoe : (Finset.univ.filter fun x : ι → F ↦ x ∈ W).card = Nat.card W := by
        rw [← Set.ncard_coe_finset, hset, ← Nat.card_coe_set_eq]; rfl
      rw [hcoe, Module.natCard_eq_pow_finrank (K := F), hdim, pow_one, Nat.card_eq_fintype_card]
    omega
  rw [← hCw, hfib, Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul, mul_comm, hS₁]

/-- Jurrius's weight enumerator coefficient at weight `w` and extension cardinality `Q`:
$\sum_{r = 0}^{\dim_F C} A_w^{(r)}(C) \prod_{i = 0}^{r - 1} (Q - q^i)$, where $q = |F|$. -/
noncomputable def jurriusWeightEnumerator {F ι : Type*} [Field F] [Fintype F]
    (C : TauCeti.LinearCode F ι) (w Q : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (Module.finrank F C + 1),
    higherWeightCount C r w * ∏ i ∈ Finset.range r, (Q - Fintype.card F ^ i)

/-- Definitional expansion of `CodingTheory.jurriusWeightEnumerator`. -/
theorem jurriusWeightEnumerator_def {F ι : Type*} [Field F] [Fintype F]
    (C : TauCeti.LinearCode F ι) (w Q : ℕ) :
    jurriusWeightEnumerator C w Q =
      ∑ r ∈ Finset.range (Module.finrank F C + 1),
        higherWeightCount C r w * ∏ i ∈ Finset.range r, (Q - Fintype.card F ^ i) := by
  rfl

/-- At weight `w = 0`, `jurriusWeightEnumerator C 0 Q = 1` for every `Q : ℕ`. -/
theorem jurriusWeightEnumerator_zero {F ι : Type*} [Field F] [Fintype F] [Finite ι]
    (C : TauCeti.LinearCode F ι) (Q : ℕ) :
    jurriusWeightEnumerator C 0 Q = 1 := by
  rw [jurriusWeightEnumerator_def, Finset.sum_eq_single 0]
  · simp [higherWeightCount_zero_left]
  · intro r _ hr0
    rw [higherWeightCount_eq_zero_of_pos_zero C (Nat.pos_of_ne_zero hr0), zero_mul]
  · simp

end HigherWeightCounts

/-! ### 2. Tensor-product and coordinate equivalences for scalar extensions -/

section ScalarExtendEquivs

private def scalarExtendLiftSource {F ι : Type*} [Field F]
    (E : Type*) [Field E] [Algebra F E] (C : TauCeti.LinearCode F ι) :
    C →ₗ[F] (ι → E) where
  toFun c := algebraMap F E ∘ c.1
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' a c := funext fun i ↦ by
    change algebraMap F E (a * c.1 i) = a • algebraMap F E (c.1 i)
    rw [map_mul, Algebra.smul_def]

private lemma linearIndependent_scalarExtendLiftSource {F ι : Type*} [Field F]
    (E : Type*) [Field E] [Algebra F E] (C : TauCeti.LinearCode F ι)
    {κ : Type*} (b : Module.Basis κ F C) :
    LinearIndependent E (scalarExtendLiftSource E C ∘ b) := by
  let B := Module.Basis.ofVectorSpace F E
  rw [linearIndependent_iff']
  intro s c hc j hj
  apply B.ext_elem
  intro t
  have hsum_F : ∑ j' ∈ s, B.coord t (c j') • b j' = 0 := by
    apply Subtype.ext
    funext i
    have hi : ∑ j' ∈ s, c j' * algebraMap F E ((b j').1 i) = 0 := by
      simpa [scalarExtendLiftSource, Finset.sum_apply] using congrFun hc i
    have hmap := congrArg (B.coord t) hi
    rw [map_zero, map_sum] at hmap
    have hcoord : ∑ j' ∈ s, B.coord t (c j' * algebraMap F E ((b j').1 i)) =
        ∑ j' ∈ s, B.coord t (c j') * (b j').1 i :=
      Finset.sum_congr rfl fun j' _ ↦ by
        rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    have hval : ((∑ j' ∈ s, B.coord t (c j') • b j' : C) : ι → F) i =
        ∑ j' ∈ s, B.coord t (c j') * (b j').1 i := by
      simp [Finset.sum_apply]
    rw [hval, ← hcoord, hmap, Submodule.coe_zero, Pi.zero_apply]
  simpa [B.coord_apply] using
    (linearIndependent_iff'.mp b.linearIndependent) s (fun j' ↦ B.coord t (c j')) hsum_F j hj

/-- Canonical `E`-linear equivalence identifying `E ⊗[F] C` with `scalarExtend E C` via
`e ⊗ₜ[F] c ↦ e • (algebraMap F E ∘ c.1)`. -/
noncomputable def scalarExtendEquivTensorProduct {F ι : Type*} [Field F]
    (E : Type*) [Field E] [Algebra F E] (C : TauCeti.LinearCode F ι) :
    (E ⊗[F] C) ≃ₗ[E] scalarExtend E C :=
  let l := scalarExtendLiftSource E C
  let f : E ⊗[F] C →ₗ[E] (ι → E) := l.liftBaseChange E
  have hinj : Function.Injective f :=
    (LinearMap.liftBaseChange_injective_iff l (Module.Free.chooseBasis F C)).mpr
      (linearIndependent_scalarExtendLiftSource E C (Module.Free.chooseBasis F C))
  have hrange : LinearMap.range f = scalarExtend E C := by
    rw [LinearMap.range_liftBaseChange, scalarExtend_def]
    congr 1; ext w; simp [l, scalarExtendLiftSource]
  (LinearEquiv.ofInjective f hinj).trans (LinearEquiv.ofEq _ _ hrange)

/-- Action of `CodingTheory.scalarExtendEquivTensorProduct` on a pure tensor `e ⊗ₜ[F] c`. -/
@[simp]
theorem scalarExtendEquivTensorProduct_tmul {F ι : Type*} [Field F]
    (E : Type*) [Field E] [Algebra F E] (C : TauCeti.LinearCode F ι) (e : E) (c : C) :
    ((scalarExtendEquivTensorProduct E C (e ⊗ₜ[F] c)) : ι → E) = e • (algebraMap F E ∘ c.1) := by
  rfl

/-- `E`-linear equivalence identifying `scalarExtend E C` with `Fin (Module.finrank F C) → E`
using `Module.finBasis F C`. -/
noncomputable def scalarExtendEquivPi {F ι : Type*} [Field F]
    (E : Type*) [Field E] [Algebra F E] [Finite ι] (C : TauCeti.LinearCode F ι) :
    scalarExtend E C ≃ₗ[E] (Fin (Module.finrank F C) → E) :=
  (scalarExtendEquivTensorProduct E C).symm.trans ((Module.finBasis F C).baseChange E).equivFun

/-- Explicit expansion of `(scalarExtendEquivPi E C).symm α` as an `E`-linear combination of
the lifted `F`-basis `Module.finBasis F C`. -/
theorem val_scalarExtendEquivPi_symm {F ι : Type*} [Field F]
    (E : Type*) [Field E] [Algebra F E] [Finite ι] (C : TauCeti.LinearCode F ι)
    (α : Fin (Module.finrank F C) → E) :
    ((scalarExtendEquivPi E C).symm α : ι → E) =
      ∑ j : Fin (Module.finrank F C), α j • (algebraMap F E ∘ (Module.finBasis F C j).1) := by
  let b := Module.finBasis F C
  have hsymm : ((b.baseChange E).equivFun.symm α) = ∑ j, α j ⊗ₜ[F] b j := by
    rw [Module.Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  change ((scalarExtendEquivTensorProduct E C ((b.baseChange E).equivFun.symm α)) : ι → E) = _
  rw [hsymm, map_sum, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [scalarExtendEquivTensorProduct_tmul]

/-- Given a finite `F`-basis `B` of `E`, `scalarExtend E C` is `F`-linearly equivalent to
`κ → C` via coordinate projections. -/
noncomputable def scalarExtendEquivPiOfBasis {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]
    [Finite ι] [Fintype κ] (B : Module.Basis κ F E) (C : TauCeti.LinearCode F ι) :
    scalarExtend E C ≃ₗ[F] (κ → C) where
  toFun w s := ⟨fun i ↦ B.coord s (w.1 i), (mem_scalarExtend_iff_forall_coord B).mp w.2 s⟩
  invFun f :=
    ⟨fun i ↦ ∑ s : κ, B s • algebraMap F E ((f s).1 i), by
      have heq : (fun i ↦ ∑ s : κ, B s • algebraMap F E ((f s).1 i)) =
          ∑ s : κ, B s • (algebraMap F E ∘ (f s).1) := funext fun i ↦ by
        rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun s _ ↦ rfl
      rw [heq]
      exact Submodule.sum_mem _ fun s _ ↦
        Submodule.smul_mem _ _ (comp_algebraMap_mem_scalarExtend E (f s).2)⟩
  map_add' _ _ := funext fun _ ↦ Subtype.ext (funext fun _ ↦ map_add _ _ _)
  map_smul' a _ := funext fun _ ↦ Subtype.ext (funext fun _ ↦ map_smul _ _ _)
  left_inv w := Subtype.ext <| funext fun i ↦ by
    dsimp only
    rw [Finset.sum_congr rfl fun s _ ↦ by rw [smul_eq_mul, mul_comm, ← Algebra.smul_def]]
    simp [B.coord_apply]
  right_inv f := funext fun s ↦ Subtype.ext <| funext fun i ↦ by
    classical
    dsimp only
    rw [map_sum, Finset.sum_congr rfl fun t _ ↦ by
      rw [smul_eq_mul, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul,
        B.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero]]
    simp

end ScalarExtendEquivs

/-! ### 3. Jurrius's weight enumerator identity -/

section JurriusIdentity

private def evalSubcodeLinearMap {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    (z : ι → E) : Module.Dual F E →ₗ[F] (ι → F) where
  toFun φ i := φ (z i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def evalSubcode {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    (z : ι → E) : TauCeti.LinearCode F ι :=
  LinearMap.range (evalSubcodeLinearMap (F := F) z)

private lemma evalSubcode_le_of_mem_scalarExtend {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    {C : TauCeti.LinearCode F ι} {z : ι → E} (hz : z ∈ scalarExtend E C) :
    evalSubcode (F := F) z ≤ C := by
  rw [scalarExtend_def] at hz
  rintro _ ⟨φ, rfl⟩
  revert φ
  refine Submodule.span_induction
    (p := fun w _ ↦ ∀ φ : Module.Dual F E, evalSubcodeLinearMap w φ ∈ C)
    (fun _ hx φ ↦ ?_)
    (fun φ ↦ (funext fun _ ↦ map_zero φ : evalSubcodeLinearMap (0 : ι → E) φ = 0) ▸ C.zero_mem)
    (fun w₁ w₂ _ _ hw₁ hw₂ φ ↦
      (funext fun i ↦ map_add φ (w₁ i) (w₂ i) :
        evalSubcodeLinearMap (w₁ + w₂) φ =
          evalSubcodeLinearMap w₁ φ + evalSubcodeLinearMap w₂ φ) ▸ C.add_mem (hw₁ φ) (hw₂ φ))
    (fun e w₀ _ hw₀ φ ↦ ?_) hz
  · rcases hx with ⟨x, hxC, rfl⟩
    have hlin : evalSubcodeLinearMap (algebraMap F E ∘ x) φ = φ 1 • x := funext fun i ↦ by
      change φ (algebraMap F E (x i)) = φ 1 * x i
      rw [← mul_one (algebraMap F E (x i)), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    exact hlin ▸ C.smul_mem _ hxC
  · exact hw₀ { toFun := fun y ↦ φ (e * y)
                map_add' := fun y₁ y₂ ↦ by rw [mul_add, map_add]
                map_smul' := fun a y ↦ by dsimp; rw [mul_smul_comm, map_smul]; rfl }

private lemma support_eq_subcodeSupport_evalSubcode {F E ι : Type*} [Field F] [Field E]
    [Algebra F E] (z : ι → E) :
    Function.support z = TauCeti.subcodeSupport (evalSubcode (F := F) z) := by
  ext i
  rw [Function.mem_support, TauCeti.mem_subcodeSupport]
  refine ⟨fun hzi ↦ ?_, fun ⟨_, ⟨φ, rfl⟩, hφ⟩ hzi ↦ hφ (by simp [evalSubcodeLinearMap, hzi])⟩
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero F hzi
  exact ⟨evalSubcodeLinearMap z φ, ⟨φ, rfl⟩, hφ⟩

private lemma hammingNorm_eq_ncard_subcodeSupport_evalSubcode {F E ι : Type*} [Field F] [Field E]
    [DecidableEq E] [Algebra F E] [Fintype ι] (z : ι → E) :
    hammingNorm z = (TauCeti.subcodeSupport (evalSubcode (F := F) z)).ncard := by
  rw [TauCeti.hammingNorm_eq_ncard_support, support_eq_subcodeSupport_evalSubcode (F := F)]

private lemma mem_scalarExtend_of_evalSubcode_le {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Finite ι] {W : TauCeti.LinearCode F ι} {z : ι → E} (hWz : evalSubcode (F := F) z ≤ W) :
    z ∈ scalarExtend E W := by
  let B := Module.Basis.ofVectorSpace F E
  exact (mem_scalarExtend_iff_forall_coord B).mpr fun s ↦ hWz ⟨B.coord s, rfl⟩

private lemma linearIndependent_iff_forall_exists_dual {F E : Type*} [Field F] [Field E]
    [Algebra F E] {r : ℕ} (α : Fin r → E) :
    LinearIndependent F α ↔ ∀ y : Fin r → F, ∃ φ : Module.Dual F E, ∀ j : Fin r, φ (α j) = y j := by
  constructor
  · intro hli y
    let S : Submodule F E := Submodule.span F (Set.range α)
    let b : Module.Basis (Fin r) F S := Module.Basis.span hli
    refine ⟨Subspace.dualLift S (b.constr F y), fun j ↦ ?_⟩
    have hmem : α j ∈ S := Submodule.subset_span ⟨j, rfl⟩
    rw [Subspace.dualLift_of_mem hmem, (Module.Basis.span_apply hli j).symm,
      Module.Basis.constr_basis]
  · intro h
    rw [Fintype.linearIndependent_iff]
    intro c hc j₀
    obtain ⟨φ, hφ⟩ := h (fun j ↦ if j = j₀ then 1 else 0)
    have hsum : φ (∑ j : Fin r, c j • α j) = 0 := by rw [hc, map_zero]
    rw [map_sum] at hsum
    simpa [map_smul, smul_eq_mul, hφ] using hsum

private lemma evalSubcode_eq_iff_linearIndependent {F E ι : Type*} [Field F] [Field E]
    [Algebra F E] [Finite ι] (W : TauCeti.LinearCode F ι)
    (α : Fin (Module.finrank F W) → E) :
    evalSubcode (F := F) ((scalarExtendEquivPi E W).symm α).1 = W ↔ LinearIndependent F α := by
  let b := Module.finBasis F W
  let z := ((scalarExtendEquivPi E W).symm α).1
  have hle : evalSubcode (F := F) z ≤ W :=
    evalSubcode_le_of_mem_scalarExtend ((scalarExtendEquivPi E W).symm α).2
  have hlin (φ : Module.Dual F E) :
      evalSubcodeLinearMap z φ = (b.equivFun.symm fun j ↦ φ (α j)).1 := by
    have hz_eq : z = ∑ j, α j • (algebraMap F E ∘ (b j).1) := val_scalarExtendEquivPi_symm E W α
    ext i
    rw [evalSubcodeLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hz_eq, Finset.sum_apply, map_sum,
      Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change φ (α j * algebraMap F E ((b j).1 i)) = φ (α j) * (b j).1 i
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  rw [le_antisymm_iff, and_iff_right hle, linearIndependent_iff_forall_exists_dual]
  constructor
  · intro hWle y
    obtain ⟨φ, hφ⟩ := hWle (b.equivFun.symm y).2
    exact ⟨φ, fun j ↦ congrFun (b.equivFun.symm.injective (Subtype.ext ((hlin φ).symm.trans hφ))) j⟩
  · intro hdual x hx
    obtain ⟨φ, hφ⟩ := hdual (b.equivFun ⟨x, hx⟩)
    refine ⟨φ, ?_⟩
    have hfun : (fun j ↦ φ (α j)) = b.equivFun ⟨x, hx⟩ := funext hφ
    rw [hlin φ, hfun, b.equivFun.symm_apply_apply]

private noncomputable def evalSubcodeFiberEquiv {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Finite ι] {C W : TauCeti.LinearCode F ι} (hWC : W ≤ C) :
    {z : scalarExtend E C // evalSubcode (F := F) z.1 = W} ≃
      {α : Fin (Module.finrank F W) → E // LinearIndependent F α} where
  toFun z :=
    ⟨scalarExtendEquivPi E W ⟨z.1.1, mem_scalarExtend_of_evalSubcode_le (le_of_eq z.2)⟩,
      (evalSubcode_eq_iff_linearIndependent W _).mp <| by
        simpa [(scalarExtendEquivPi E W).symm_apply_apply] using z.2⟩
  invFun α :=
    let w := (scalarExtendEquivPi E W).symm α.1
    ⟨⟨w.1, scalarExtend_mono E hWC w.2⟩,
      (evalSubcode_eq_iff_linearIndependent W α.1).mpr α.2⟩
  left_inv z := Subtype.ext (Subtype.ext (by simp [(scalarExtendEquivPi E W).symm_apply_apply]))
  right_inv α := Subtype.ext (funext fun j ↦ by simp [(scalarExtendEquivPi E W).apply_symm_apply])

private lemma linearIndependent_snoc_iff {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    {r : ℕ} (α : Fin r → E) (x : E) :
    LinearIndependent F (Fin.snoc α x) ↔
      LinearIndependent F α ∧ x ∉ Submodule.span F (Set.range α) := by
  constructor
  · intro h
    have hα : LinearIndependent F α := by
      simpa [Function.comp_def] using h.comp Fin.castSucc (Fin.castSucc_injective r)
    refine ⟨hα, fun hx ↦ ?_⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
    let d : Fin (r + 1) → F := Fin.snoc c (-1 : F)
    have hsum : ∑ i : Fin (r + 1), d i • (Fin.snoc α x : Fin (r + 1) → E) i = 0 := by
      rw [Fin.sum_univ_castSucc]; simp [d, hc]
    have hd := (Fintype.linearIndependent_iff.mp h) d hsum (Fin.last r)
    simp [d] at hd
  · rintro ⟨hα, hx⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_castSucc] at hc
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
    have hlast : c (Fin.last r) = 0 := by
      by_contra h0
      have hx_mem : x ∈ Submodule.span F (Set.range α) := by
        have hmul := congrArg (fun v ↦ (c (Fin.last r))⁻¹ • v) hc
        simp only [smul_add, smul_zero, smul_smul, inv_mul_cancel₀ h0, one_smul] at hmul
        rw [eq_neg_of_add_eq_zero_right hmul]
        exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))))
      exact hx hx_mem
    have hinit : ∑ j : Fin r, c j.castSucc • α j = 0 := by simpa [hlast] using hc
    exact Fin.lastCases hlast (Fintype.linearIndependent_iff.mp hα (fun j ↦ c j.castSucc) hinit)

private lemma card_linearIndependent_fin {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] (r : ℕ) :
    Nat.card {α : Fin r → E // LinearIndependent F α} =
      ∏ i ∈ Finset.range r, (Fintype.card E - Fintype.card F ^ i) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  induction r with
  | zero =>
    have huniv : (Finset.univ.filter fun α : Fin 0 → E ↦ LinearIndependent F α) = Finset.univ := by
      ext α; simp
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero,
      Finset.prod_range_zero]
  | succ r ih =>
    let e : (Fin r → E) × E ≃ (Fin (r + 1) → E) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun β ↦ (fun j ↦ β j.castSucc, β (Fin.last r))
        left_inv := fun p ↦ Prod.ext (funext fun j ↦ by simp) (by simp)
        right_inv := fun β ↦ funext (Fin.lastCases (by simp) (by simp)) }
    let P : Finset ((Fin r → E) × E) :=
      Finset.univ.filter fun p ↦ LinearIndependent F p.1 ∧ p.2 ∉ Submodule.span F (Set.range p.1)
    have hcard_eq : (Finset.univ.filter fun β : Fin (r + 1) → E ↦ LinearIndependent F β).card =
        P.card := by
      refine Finset.card_equiv e.symm fun β ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, e, Equiv.coe_fn_symm_mk]
      have hβ : Fin.snoc (fun j ↦ β j.castSucc) (β (Fin.last r)) = β :=
        funext (Fin.lastCases (by simp) (by simp))
      conv_lhs => rw [← hβ]
      exact linearIndependent_snoc_iff (F := F) (fun j ↦ β j.castSucc) (β (Fin.last r))
    let S := Finset.univ.filter fun α : Fin r → E ↦ LinearIndependent F α
    have hP_fib : P.card =
        ∑ α ∈ S, (Finset.univ.filter fun x : E ↦ x ∉ Submodule.span F (Set.range α)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := P) (t := S)
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩)]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · intro p hp
        have h1 : p.1 = α := (Finset.mem_filter.mp hp).2
        have hx := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ hx⟩
      · intro p₁ hp₁ p₂ hp₂ h2
        exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h2
      · intro x hx
        exact ⟨(α, x), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hα).2, (Finset.mem_filter.mp hx).2⟩, rfl⟩, rfl⟩
    have hterm : ∀ α ∈ S,
        (Finset.univ.filter fun x : E ↦ x ∉ Submodule.span F (Set.range α)).card =
          Fintype.card E - Fintype.card F ^ r := by
      intro α hα
      let sα : Finset E := Finset.univ.filter fun x ↦ x ∈ Submodule.span F (Set.range α)
      have hsα_compl : (Finset.univ.filter fun x : E ↦ x ∉ Submodule.span F (Set.range α)) =
          Finset.univ \ sα := by ext x; simp [sα]
      have hsα_card : sα.card = Fintype.card F ^ r := by
        have hset : (sα : Set E) = (Submodule.span F (Set.range α) : Set E) := by ext x; simp [sα]
        have hcoe : sα.card = Nat.card (Submodule.span F (Set.range α)) := by
          rw [← Set.ncard_coe_finset, hset, ← Nat.card_coe_set_eq]; rfl
        have hdim : Module.finrank F (Submodule.span F (Set.range α)) = r := by
          rw [finrank_span_eq_card (Finset.mem_filter.mp hα).2, Fintype.card_fin]
        rw [hcoe, Module.natCard_eq_pow_finrank (K := F), hdim, Nat.card_eq_fintype_card]
      rw [hsα_compl, Finset.card_sdiff_of_subset (Finset.subset_univ sα), Finset.card_univ,
        hsα_card]
    rw [hcard_eq, hP_fib, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, ih,
      Finset.prod_range_succ]

/-- **Jurrius's weight enumerator identity**: for every linear code `C : TauCeti.LinearCode F ι`
over a finite field `F`, finite field extension `E / F`, finite coordinate set `ι`, and weight
`w : ℕ`, `(scalarExtend E C : Set (ι → E)).weightDistribution w` equals
`jurriusWeightEnumerator C w (Fintype.card E)`. -/
theorem weightDistribution_scalarExtend_eq_jurriusWeightEnumerator {F E ι : Type*}
    [Field F] [Fintype F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E] [Fintype ι]
    (C : TauCeti.LinearCode F ι) (w : ℕ) :
    (scalarExtend E C : Set (ι → E)).weightDistribution w =
      jurriusWeightEnumerator C w (Fintype.card E) := by
  classical
  let _ : Finite (TauCeti.LinearCode F ι) := Finite.of_injective SetLike.coe SetLike.coe_injective
  let _ : Fintype (TauCeti.LinearCode F ι) := Fintype.ofFinite _
  let Z : Finset (scalarExtend E C) := Finset.univ.filter fun z ↦ hammingNorm z.1 = w
  have hZ : (scalarExtend E C : Set (ι → E)).weightDistribution w = Z.card := by
    rw [Set.weightDistribution_eq_card_filter (Set.toFinite _)]
    refine Finset.card_bij (fun x hx ↦ ⟨x, by simpa using (Finset.mem_filter.mp hx).1⟩)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun z hz ↦ ⟨z.1, Finset.mem_filter.mpr ⟨by simp, (Finset.mem_filter.mp hz).2⟩, rfl⟩)
  let subcodes : Finset (TauCeti.LinearCode F ι) :=
    Finset.univ.filter fun W ↦ W ≤ C ∧ (TauCeti.subcodeSupport W).ncard = w
  have hmaps : ∀ z ∈ Z, evalSubcode (F := F) z.1 ∈ subcodes := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, evalSubcode_le_of_mem_scalarExtend z.2, ?_⟩
    rw [← hammingNorm_eq_ncard_subcodeSupport_evalSubcode (F := F) z.1, (Finset.mem_filter.mp hz).2]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun z : scalarExtend E C ↦ evalSubcode (F := F) z.1) (s := Z) (t := subcodes) hmaps
  have hfiber_card : ∀ W ∈ subcodes,
      (Z.filter fun z ↦ evalSubcode (F := F) z.1 = W).card =
        ∏ i ∈ Finset.range (Module.finrank F W), (Fintype.card E - Fintype.card F ^ i) := by
    intro W hW
    obtain ⟨hWC, hsupp⟩ := (Finset.mem_filter.mp hW).2
    have hfilt : Z.filter (fun z ↦ evalSubcode (F := F) z.1 = W) =
        Finset.univ.filter fun z : scalarExtend E C ↦ evalSubcode (F := F) z.1 = W := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Z]
      refine ⟨fun h ↦ h.2, fun hzW ↦ ⟨?_, hzW⟩⟩
      rw [hammingNorm_eq_ncard_subcodeSupport_evalSubcode (F := F) z.1, hzW, hsupp]
    rw [hfilt, ← card_linearIndependent_fin (F := F) (E := E) (Module.finrank F W),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij
      (fun z hz ↦ (evalSubcodeFiberEquiv hWC ⟨z, (Finset.mem_filter.mp hz).2⟩).1)
      (fun z hz ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (evalSubcodeFiberEquiv hWC ⟨z, (Finset.mem_filter.mp hz).2⟩).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val ((evalSubcodeFiberEquiv hWC).injective (Subtype.ext h)))
      (fun α hα ↦ ⟨((evalSubcodeFiberEquiv hWC).symm ⟨α, (Finset.mem_filter.mp hα).2⟩).1,
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,
            ((evalSubcodeFiberEquiv hWC).symm ⟨α, (Finset.mem_filter.mp hα).2⟩).2⟩,
        congrArg Subtype.val ((evalSubcodeFiberEquiv hWC).apply_symm_apply
          ⟨α, (Finset.mem_filter.mp hα).2⟩)⟩)
  have hgroup := Finset.sum_fiberwise_of_maps_to
    (s := subcodes) (t := Finset.range (Module.finrank F C + 1)) (g := fun W ↦ Module.finrank F W)
    (f := fun W ↦ ∏ i ∈ Finset.range (Module.finrank F W), (Fintype.card E - Fintype.card F ^ i))
    (fun W hW ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Submodule.finrank_mono (Finset.mem_filter.mp hW).2.1)))
  rw [hZ, hfib, Finset.sum_congr rfl hfiber_card, ← hgroup, jurriusWeightEnumerator_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsum_r :
      (∑ W ∈ subcodes.filter (fun W : TauCeti.LinearCode F ι ↦ Module.finrank F W = r),
        ∏ i ∈ Finset.range (Module.finrank F W), (Fintype.card E - Fintype.card F ^ i)) =
      (subcodes.filter fun W : TauCeti.LinearCode F ι ↦ Module.finrank F W = r).card *
        ∏ i ∈ Finset.range r, (Fintype.card E - Fintype.card F ^ i) := by
    rw [Finset.sum_congr rfl fun W hW ↦ by rw [(Finset.mem_filter.mp hW).2],
      Finset.sum_const, smul_eq_mul]
  rw [hsum_r]
  congr 1
  rw [higherWeightCount_def, ← Set.ncard_coe_finset]
  congr 1; ext W; simp [subcodes]; tauto

end JurriusIdentity

/-! ### 4. Boundary specializations and concrete witness -/

section SpecializationsAndWitness

/-- Extending scalars from `F` to `F` itself leaves every linear code unchanged. -/
@[simp]
theorem scalarExtend_self {F ι : Type*} [Field F] (C : TauCeti.LinearCode F ι) :
    scalarExtend F C = C := by
  rw [scalarExtend_def]
  have himg : (fun x : ι → F ↦ algebraMap F F ∘ x) '' (C : Set (ι → F)) = (C : Set (ι → F)) := by
    ext x; simp
  rw [himg, Submodule.span_eq]

/-- The extended code `scalarExtend E C` always contains a unique codeword of weight `0`. -/
theorem weightDistribution_scalarExtend_zero {F E ι : Type*} [Field F] [Field E] [DecidableEq E]
    [Algebra F E] [Fintype ι] (C : TauCeti.LinearCode F ι) :
    (scalarExtend E C : Set (ι → E)).weightDistribution 0 = 1 :=
  Set.weightDistribution_zero (scalarExtend E C).zero_mem

/-- Algebraic specialization of `jurriusWeightEnumerator` at `Q = Fintype.card F`: terms with
`r ≥ 2` vanish at the `i = 1` factor, recovering `(C : Set (ι → F)).weightDistribution w`. -/
theorem jurriusWeightEnumerator_self {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] (C : TauCeti.LinearCode F ι) (w : ℕ) :
    jurriusWeightEnumerator C w (Fintype.card F) = (C : Set (ι → F)).weightDistribution w := by
  rw [jurriusWeightEnumerator_def]
  have hsplit : ∑ r ∈ Finset.range (Module.finrank F C + 1),
      higherWeightCount C r w * ∏ i ∈ Finset.range r, (Fintype.card F - Fintype.card F ^ i) =
      higherWeightCount C 0 w + (Fintype.card F - 1) * higherWeightCount C 1 w := by
    by_cases hdim0 : Module.finrank F C = 0
    · rw [hdim0, Finset.sum_range_one]
      simp [higherWeightCount_eq_zero_of_finrank_lt (C := C) (r := 1) (by omega)]
    · rw [← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ Module.finrank F C + 1)]
      have htail : ∑ r ∈ Finset.Ico 2 (Module.finrank F C + 1), higherWeightCount C r w *
          ∏ i ∈ Finset.range r, (Fintype.card F - Fintype.card F ^ i) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have hprod0 : ∏ i ∈ Finset.range r, (Fintype.card F - Fintype.card F ^ i) = 0 :=
            Finset.prod_eq_zero (i := 1)
              (Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hr).1; omega))
              (by simp)
          rw [hprod0, mul_zero]
      rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_one]
      simp [mul_comm]
  rw [hsplit]
  by_cases hw : w = 0
  · subst hw
    rw [higherWeightCount_zero_left, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      higherWeightCount_one_zero, mul_zero, add_zero, Set.weightDistribution_zero C.zero_mem]
  · rw [higherWeightCount_zero_left, ite_eq_right_iff.mpr (fun h ↦ absurd h hw), zero_add,
      mul_higherWeightCount_one C hw]

/-- Self-extension weight distribution identity `(scalarExtend F C).weightDistribution w =
C.weightDistribution w`. -/
theorem weightDistribution_scalarExtend_self {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] (C : TauCeti.LinearCode F ι) (w : ℕ) :
    (scalarExtend F C : Set (ι → F)).weightDistribution w =
      (C : Set (ι → F)).weightDistribution w := by
  rw [scalarExtend_self]

private lemma scalarExtend_repetitionCode {F E ι : Type*} [Field F] [Field E] [Algebra F E] :
    scalarExtend E (TauCeti.repetitionCode F ι) = TauCeti.repetitionCode E ι := by
  apply le_antisymm
  · rw [scalarExtend_def, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, rfl⟩ := (TauCeti.mem_repetitionCode _ _).mp hx
    exact (TauCeti.mem_repetitionCode _ _).mpr ⟨algebraMap F E a, rfl⟩
  · intro x hx
    obtain ⟨e, rfl⟩ := (TauCeti.mem_repetitionCode _ _).mp hx
    have h1 : Function.const ι (1 : F) ∈ TauCeti.repetitionCode F ι :=
      (TauCeti.mem_repetitionCode _ _).mpr ⟨1, rfl⟩
    have hcomp : e • (algebraMap F E ∘ Function.const ι (1 : F)) = Function.const ι e := by
      ext i; simp
    rw [← hcomp]
    exact Submodule.smul_mem _ e (comp_algebraMap_mem_scalarExtend E h1)

/-- Concrete witness over `GaloisField 2 2`: the scalar extension of the `[2, 1, 2]_2`
repetition code has weight distribution `1` at weight `0`, `3` at weight `2`, and `0` elsewhere. -/
theorem weightDistribution_scalarExtend_repetitionCode_fin_two_gf4 (w : ℕ) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
    let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
    (scalarExtend (GaloisField 2 2) (TauCeti.repetitionCode (ZMod 2) (Fin 2)) :
      Set (Fin 2 → GaloisField 2 2)).weightDistribution w =
      if w = 0 then 1 else if w = 2 then 3 else 0 := by
  dsimp only
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
  rw [scalarExtend_repetitionCode]
  have hcw := TauCeti.weightDistribution_eq_of_constant_weight
    (C := (TauCeti.repetitionCode (GaloisField 2 2) (Fin 2) : Set (Fin 2 → GaloisField 2 2)))
    (d := 2) (Set.toFinite _) (TauCeti.repetitionCode (GaloisField 2 2) (Fin 2)).zero_mem
    (fun x hx hx0 ↦ by
      obtain ⟨a, rfl⟩ := (TauCeti.mem_repetitionCode _ _).mp hx
      have ha0 : a ≠ 0 := fun ha ↦ hx0 (by simp [ha])
      rw [TauCeti.hammingNorm_const, ite_eq_right_iff.mpr (fun h ↦ absurd h ha0),
        Fintype.card_fin]) w
  have hcard :
      Nat.card (TauCeti.repetitionCode (GaloisField 2 2) (Fin 2) :
        Set (Fin 2 → GaloisField 2 2)) = 4 := by
    change Nat.card (TauCeti.repetitionCode (GaloisField 2 2) (Fin 2)) = 4
    rw [TauCeti.natCard_repetitionCode, GaloisField.card 2 2 (by decide)]
    norm_num
  rw [hcw, hcard]

/-- Matching Jurrius weight enumerator evaluation for `TauCeti.repetitionCode (ZMod 2) (Fin 2)`
at `Q = Fintype.card (GaloisField 2 2)`, computed directly from higher weight counts. -/
theorem jurriusWeightEnumerator_repetitionCode_fin_two_gf4 (w : ℕ) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
    jurriusWeightEnumerator (TauCeti.repetitionCode (ZMod 2) (Fin 2)) w
      (Fintype.card (GaloisField 2 2)) =
      if w = 0 then 1 else if w = 2 then 3 else 0 := by
  dsimp only
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  let C := TauCeti.repetitionCode (ZMod 2) (Fin 2)
  have hpow := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C)
  rw [TauCeti.natCard_repetitionCode, Nat.card_zmod] at hpow
  have hdim : Module.finrank (ZMod 2) C = 1 :=
    Nat.pow_right_injective (by decide : 1 < 2) (by simpa using hpow.symm)
  have hcardE : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  rw [jurriusWeightEnumerator_def, hdim, hcardE, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Finset.prod_range_zero, Finset.prod_range_one, mul_one, pow_zero,
    higherWeightCount_zero_left]
  by_cases hw : w = 0
  · subst hw
    simp [higherWeightCount_one_zero]
  · have hmul := mul_higherWeightCount_one C hw
    rw [ZMod.card 2] at hmul
    simp only [Nat.reduceSub, one_mul] at hmul
    have hcw := TauCeti.weightDistribution_eq_of_constant_weight
      (C := (C : Set (Fin 2 → ZMod 2))) (d := 2) (Set.toFinite _) C.zero_mem
      (fun x hx hx0 ↦ by
        obtain ⟨a, rfl⟩ := (TauCeti.mem_repetitionCode _ _).mp hx
        have ha0 : a ≠ 0 := fun ha ↦ hx0 (by simp [ha])
        rw [TauCeti.hammingNorm_const, ite_eq_right_iff.mpr (fun h ↦ absurd h ha0),
          Fintype.card_fin]) w
    have hcardC : Nat.card (C : Set (Fin 2 → ZMod 2)) = 2 := by
      change Nat.card C = 2
      rw [TauCeti.natCard_repetitionCode, Nat.card_zmod]
    rw [hmul, hcw, hcardC]
    by_cases hw2 : w = 2 <;> simp [hw, hw2]

end SpecializationsAndWitness

end CodingTheory
