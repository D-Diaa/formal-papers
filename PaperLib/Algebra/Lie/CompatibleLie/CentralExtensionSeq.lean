/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.CompatibleLie.Basic
public import PaperLib.Algebra.Lie.CompatibleLie.Cohomology
public import PaperLib.Algebra.Lie.CompatibleLie.Isomorphism

/-!
# Exact-Sequence Central Extensions of Compatible Lie Algebras

This module formalizes exact-sequence central extensions `0 → V →[i] E →[p] L → 0` of compatible
Lie algebras, full central extensions `im(i) = Z(E)`, the canonical center-quotient sequence
`0 → Z(E) → E → E / Z(E) → 0`, realization of cocycle extensions `L_ω` as exact-sequence central
extensions, and uniqueness of the base algebra `L` modulo `Z(E)`. All results are proved under
standard Lean axioms.

## Main definitions

* `CompatibleLie.TrivialCompatibleLie`: wrapper equipping an `R`-module with the zero-bracket
  compatible Lie algebra structure.
* `CompatibleLie.CompatibleCentralExtensionSeq`,
  `CompatibleLie.CompatibleCentralExtensionSeq.IsFull`: exact-sequence central extensions and
  fullness (`im(i) = Z(E)`).
* `CompatibleLie.CompatibleLieAlgebra.centerQuotientSeq`: canonical full central extension
  `0 → Z(E) → E → E / Z(E) → 0`.
* `CompatibleLie.CompatibleCentralExtension.toSeq`: realization of `L_ω` as a central extension
  sequence.
* `CompatibleLie.CompatibleCentralExtensionSeq.isoQuotientCenterOfIsFull`: identification
  `E / Z(E) ≃ L` for a full central extension.

## Main results

* `CompatibleLie.CompatibleLieAlgebra.centerQuotientSeq_isFull`: fullness of the canonical
  center-quotient sequence.
* `CompatibleLie.CompatibleCentralExtension.toSeq_isFull_iff`: `toSeq ω` is full if and only if
  `ω` is admissible.
* `CompatibleLie.CompatibleCentralExtensionSeq.iso_base_of_isFullCentralExtensionSeq`: base
  uniqueness across full central extensions with total algebra `E`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 1–3*, Springer-Verlag, Berlin, 1998, Ch. I.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in
  Mathematics, Vol. 9, Springer-Verlag, New York–Berlin, 1972.
-/

public section

universe u v w

namespace CompatibleLie

open scoped CompatibleLie

section TrivialCompatibleLieSection

variable (R : Type u) (V : Type w) [CommRing R]

/-- Wrapper equipping an arbitrary `R`-module `V` with the abelian (zero-bracket) compatible Lie
algebra structure. -/
@[ext]
structure TrivialCompatibleLie where
  /-- Underlying module element. -/
  val : V

namespace TrivialCompatibleLie

variable {R V} [AddCommGroup V] [Module R V]

instance : AddCommGroup (TrivialCompatibleLie V) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' n a := by ext; exact SubNegMonoid.zsmul_succ' n a.val
  zsmul_neg' n a := by ext; exact SubNegMonoid.zsmul_neg' n a.val
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _

instance : Module R (TrivialCompatibleLie V) where
  smul r a := ⟨r • a.val⟩
  one_smul _ := by ext; exact one_smul R _
  mul_smul r s _ := by ext; exact mul_smul r s _
  smul_zero r := by ext; exact smul_zero r
  smul_add r _ _ := by ext; exact smul_add r _ _
  add_smul r s _ := by ext; exact add_smul r s _
  zero_smul _ := by ext; exact zero_smul R _

@[simp] theorem zero_val : (0 : TrivialCompatibleLie V).val = 0 := rfl

@[simp] theorem add_val (a b : TrivialCompatibleLie V) : (a + b).val = a.val + b.val := rfl

@[simp] theorem neg_val (a : TrivialCompatibleLie V) : (-a).val = -a.val := rfl

@[simp] theorem sub_val (a b : TrivialCompatibleLie V) : (a - b).val = a.val - b.val := rfl

@[simp] theorem smul_val (r : R) (a : TrivialCompatibleLie V) : (r • a).val = r • a.val := rfl

instance : CompatibleLieRing (TrivialCompatibleLie V) where
  bracket₁ := 0
  bracket₂ := 0
  bracket₁_self _ := rfl
  leibniz₁ _ _ _ := by simp
  bracket₂_self _ := rfl
  leibniz₂ _ _ _ := by simp
  mixed_jacobi _ _ _ := by simp

instance : CompatibleLieAlgebra R (TrivialCompatibleLie V) where
  lie₁_smul r _ _ := by ext; exact (smul_zero r).symm
  lie₂_smul r _ _ := by ext; exact (smul_zero r).symm

/-- Canonical `R`-linear equivalence `TrivialCompatibleLie V ≃ₗ[R] V`. -/
@[expose]
def linearEquiv : TrivialCompatibleLie V ≃ₗ[R] V where
  toFun := TrivialCompatibleLie.val
  invFun := TrivialCompatibleLie.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem linearEquiv_apply (x : TrivialCompatibleLie V) : linearEquiv (R := R) x = x.val :=
  rfl

@[simp] theorem linearEquiv_symm_apply (v : V) :
    (linearEquiv (R := R)).symm v = ⟨v⟩ := rfl

@[simp] theorem bracket₁_eq_zero (x y : TrivialCompatibleLie V) :
    (⁅x, y⁆₁ : TrivialCompatibleLie V) = 0 := rfl

@[simp] theorem bracket₂_eq_zero (x y : TrivialCompatibleLie V) :
    (⁅x, y⁆₂ : TrivialCompatibleLie V) = 0 := rfl

/-- Any `TrivialCompatibleLie V` is abelian. -/
theorem isAbelian : CompatibleLieAlgebra.IsAbelian (TrivialCompatibleLie V) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

end TrivialCompatibleLie

end TrivialCompatibleLieSection

section ExactCentralExtensions

/-- An exact-sequence central extension `0 → V →[i] E →[p] L → 0` of compatible Lie algebras over
`R`, where `im(i) = ker(p)` lies in `Z(E)`. -/
structure CompatibleCentralExtensionSeq (R : Type u) (L : Type v) (V : Type w) (E : Type*)
    [CommRing R]
    [AddCommGroup L] [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]
    [AddCommGroup V] [Module R V] [CompatibleLieRing V] [CompatibleLieAlgebra R V]
    [AddCommGroup E] [Module R E] [CompatibleLieRing E] [CompatibleLieAlgebra R E] where
  /-- Inclusion of the central kernel `V → E`. -/
  i : CompatibleLieHom R V E
  /-- Surjective projection onto the quotient algebra `E → L`. -/
  p : CompatibleLieHom R E L
  /-- Injectivity of `i`. -/
  i_inj : Function.Injective i
  /-- Surjectivity of `p`. -/
  p_surj : Function.Surjective p
  /-- Exactness at `E`: `im(i) = ker(p)`. -/
  exact : LinearMap.range i.toLinearMap = LinearMap.ker p.toLinearMap
  /-- Centrality of the kernel: `im(i) ⊆ Z(E)`. -/
  central : LinearMap.range i.toLinearMap ≤ (CompatibleLieAlgebra.center R E).toSubmodule

namespace CompatibleCentralExtensionSeq

variable {R : Type u} {L : Type v} {V : Type w} {E : Type*} [CommRing R]
  [AddCommGroup L] [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]
  [AddCommGroup V] [Module R V] [CompatibleLieRing V] [CompatibleLieAlgebra R V]
  [AddCommGroup E] [Module R E] [CompatibleLieRing E] [CompatibleLieAlgebra R E]

/-- A central extension `0 → V →[i] E →[p] L → 0` is full if `im(i) = Z(E)`. -/
def IsFull (seq : CompatibleCentralExtensionSeq R L V E) : Prop :=
  LinearMap.range seq.i.toLinearMap = (CompatibleLieAlgebra.center R E).toSubmodule

/-- The central kernel `V` of a central extension sequence is abelian. -/
theorem isAbelian_fiber (seq : CompatibleCentralExtensionSeq R L V E) :
    CompatibleLieAlgebra.IsAbelian V := by
  refine ⟨fun u v ↦ seq.i_inj ?_, fun u v ↦ seq.i_inj ?_⟩
  · rw [seq.i.map_bracket₁, map_zero]
    exact ((CompatibleLieAlgebra.mem_center_iff R E (seq.i u)).mp
      (seq.central ⟨u, rfl⟩)).1 (seq.i v)
  · rw [seq.i.map_bracket₂, map_zero]
    exact ((CompatibleLieAlgebra.mem_center_iff R E (seq.i u)).mp
      (seq.central ⟨u, rfl⟩)).2 (seq.i v)

/-- Quotient ideal `im(i)` inside `E`. -/
def kernelIdeal (seq : CompatibleCentralExtensionSeq R L V E) : CompatibleLieIdeal R E where
  toSubmodule := LinearMap.range seq.i.toLinearMap
  bracket₁_mem_left' x {y} hy := by
    rw [CompatibleLieAlgebra.bracket₁_skew,
      ((CompatibleLieAlgebra.mem_center_iff R E y).mp (seq.central hy)).1 x, neg_zero]
    exact Submodule.zero_mem _
  bracket₂_mem_left' x {y} hy := by
    rw [CompatibleLieAlgebra.bracket₂_skew,
      ((CompatibleLieAlgebra.mem_center_iff R E y).mp (seq.central hy)).2 x, neg_zero]
    exact Submodule.zero_mem _

/-- Every central extension `0 → V →[i] E →[p] L → 0` identifies `E / im(i) ≃ L`. -/
noncomputable def isoQuotientKernel (seq : CompatibleCentralExtensionSeq R L V E) :
    CompatibleLieEquiv R (E ⧸ (kernelIdeal seq).toSubmodule) L :=
  (CompatibleLieIdeal.quotEquivOfEq (I := kernelIdeal seq) (J := seq.p.ker)
    (by rw [seq.p.ker_toSubmodule]; exact seq.exact)).trans
    (seq.p.quotKerEquivOfSurjective seq.p_surj)

end CompatibleCentralExtensionSeq

/-- Every compatible Lie algebra `E` sits in a canonical full central extension
`0 → Z(E) → E → E / Z(E) → 0`. -/
def CompatibleLieAlgebra.centerQuotientSeq (R : Type u) (E : Type v) [CommRing R]
    [AddCommGroup E] [Module R E] [CompatibleLieRing E] [CompatibleLieAlgebra R E] :
    CompatibleCentralExtensionSeq R
      (E ⧸ (CompatibleLieAlgebra.center R E).toSubmodule)
      (CompatibleLieSubalgebra.Elem (CompatibleLieAlgebra.center R E).toSubalgebra)
      E where
  i := CompatibleLieSubalgebra.Elem.subtypeHom _
  p := CompatibleLieIdeal.Quotient.mkQ (CompatibleLieAlgebra.center R E)
  i_inj := CompatibleLieSubalgebra.Elem.subtypeHom_injective _
  p_surj := Submodule.Quotient.mk_surjective _
  exact := by
    rw [CompatibleLieSubalgebra.Elem.range_subtypeHom,
      CompatibleLieIdeal.toSubalgebra_toSubmodule]
    exact (Submodule.ker_mkQ (CompatibleLieAlgebra.center R E).toSubmodule).symm
  central := by
    rw [CompatibleLieSubalgebra.Elem.range_subtypeHom,
      CompatibleLieIdeal.toSubalgebra_toSubmodule]

/-- The canonical center-quotient sequence `0 → Z(E) → E → E / Z(E) → 0` is full. -/
theorem CompatibleLieAlgebra.centerQuotientSeq_isFull (R : Type u) (E : Type v) [CommRing R]
    [AddCommGroup E] [Module R E] [CompatibleLieRing E] [CompatibleLieAlgebra R E] :
    (CompatibleLieAlgebra.centerQuotientSeq R E).IsFull := by
  rw [CompatibleCentralExtensionSeq.IsFull, CompatibleLieAlgebra.centerQuotientSeq,
    CompatibleLieSubalgebra.Elem.range_subtypeHom, CompatibleLieIdeal.toSubalgebra_toSubmodule]

/-- View a cocycle central extension `L_ω` as an exact-sequence central extension
`0 → V → L_ω → L → 0`. -/
def CompatibleCentralExtension.toSeq {R : Type u} {L : Type v} {V : Type w}
    [CommRing R] [AddCommGroup L] [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]
    [AddCommGroup V] [Module R V] (ω : CompatibleTwoCocycle R L V) :
    CompatibleCentralExtensionSeq R L (TrivialCompatibleLie V)
      (CompatibleCentralExtension R L V ω) where
  i :=
    { toLinearMap :=
        { toFun := fun v ↦ ⟨0, v.val⟩
          map_add' := fun _ _ ↦ by ext <;> simp
          map_smul' := fun _ _ ↦ by ext <;> simp }
      map_bracket₁' := fun _ _ ↦ by ext <;> simp
      map_bracket₂' := fun _ _ ↦ by ext <;> simp }
  p := CompatibleCentralExtension.proj ω
  i_inj := fun _ _ h ↦ TrivialCompatibleLie.ext (congr_arg CompatibleCentralExtension.fiber h)
  p_surj := fun x ↦ ⟨⟨x, 0⟩, by simp⟩
  exact := by
    ext q
    simp only [LinearMap.mem_range, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mem_ker]
    have hproj : (CompatibleCentralExtension.proj ω).toLinearMap q = q.base :=
      CompatibleCentralExtension.proj_apply ω q
    rw [hproj]
    refine ⟨?_, fun h ↦ ⟨⟨q.fiber⟩, by ext <;> [exact h.symm; rfl]⟩⟩
    rintro ⟨v, rfl⟩
    rfl
  central := by
    rintro _ ⟨v, rfl⟩
    rw [mem_center_compatibleCentralExtension]
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

/-- The central extension sequence `toSeq ω` is full if and only if `ω` is admissible. -/
theorem CompatibleCentralExtension.toSeq_isFull_iff {R : Type u} {L : Type v} {V : Type w}
    [CommRing R] [AddCommGroup L] [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]
    [AddCommGroup V] [Module R V] (ω : CompatibleTwoCocycle R L V) :
    (CompatibleCentralExtension.toSeq ω).IsFull ↔ ω.IsAdmissible := by
  rw [CompatibleCentralExtensionSeq.IsFull, isAdmissible_iff_center_eq_ker]
  have hi : ∀ v : TrivialCompatibleLie V,
      ((CompatibleCentralExtension.toSeq ω).i.toLinearMap v :
        CompatibleCentralExtension R L V ω) = ⟨0, v.val⟩ := fun _ ↦ rfl
  constructor
  · intro h p
    rw [← h]
    exact ⟨fun ⟨v, hv⟩ ↦ by rw [← hv, hi],
      fun hp ↦ ⟨⟨p.fiber⟩, by rw [hi]; ext <;> [exact hp.symm; rfl]⟩⟩
  · intro h
    ext q
    rw [h q]
    exact ⟨fun ⟨v, hv⟩ ↦ by rw [← hv, hi],
      fun hq ↦ ⟨⟨q.fiber⟩, by rw [hi]; ext <;> [exact hq.symm; rfl]⟩⟩

/-- Quotient identification for full central extensions: if `0 → V →[i] E →[p] L → 0` is a full
central extension, then `E / Z(E) ≃ L` as compatible Lie algebras. -/
noncomputable def CompatibleCentralExtensionSeq.isoQuotientCenterOfIsFull
    {R : Type u} {L : Type v} {V : Type w} {E : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]
    [AddCommGroup V] [Module R V] [CompatibleLieRing V] [CompatibleLieAlgebra R V]
    [AddCommGroup E] [Module R E] [CompatibleLieRing E] [CompatibleLieAlgebra R E]
    (seq : CompatibleCentralExtensionSeq R L V E) (hfull : seq.IsFull) :
    CompatibleLieEquiv R (E ⧸ (CompatibleLieAlgebra.center R E).toSubmodule) L :=
  (CompatibleLieIdeal.quotEquivOfEq (I := CompatibleLieAlgebra.center R E) (J := seq.p.ker)
    (by rw [seq.p.ker_toSubmodule, ← seq.exact, hfull])).trans
    (seq.p.quotKerEquivOfSurjective seq.p_surj)

/-- Base uniqueness for full central extensions: any two full central extensions of compatible Lie
algebras with total algebra `E` have isomorphic base algebras `L ≃ L'`. -/
theorem CompatibleCentralExtensionSeq.iso_base_of_isFullCentralExtensionSeq
    {R : Type u} {L : Type v} {V : Type w} {L' : Type*} {V' : Type*} {E : Type*}
    [CommRing R]
    [AddCommGroup L] [Module R L] [CompatibleLieRing L] [CompatibleLieAlgebra R L]
    [AddCommGroup V] [Module R V] [CompatibleLieRing V] [CompatibleLieAlgebra R V]
    [AddCommGroup L'] [Module R L'] [CompatibleLieRing L'] [CompatibleLieAlgebra R L']
    [AddCommGroup V'] [Module R V'] [CompatibleLieRing V'] [CompatibleLieAlgebra R V']
    [AddCommGroup E] [Module R E] [CompatibleLieRing E] [CompatibleLieAlgebra R E]
    (seq₁ : CompatibleCentralExtensionSeq R L V E) (h₁ : seq₁.IsFull)
    (seq₂ : CompatibleCentralExtensionSeq R L' V' E) (h₂ : seq₂.IsFull) :
    Nonempty (CompatibleLieEquiv R L L') :=
  ⟨(CompatibleCentralExtensionSeq.isoQuotientCenterOfIsFull seq₁ h₁).symm.trans
    (CompatibleCentralExtensionSeq.isoQuotientCenterOfIsFull seq₂ h₂)⟩

end ExactCentralExtensions

end CompatibleLie

end
