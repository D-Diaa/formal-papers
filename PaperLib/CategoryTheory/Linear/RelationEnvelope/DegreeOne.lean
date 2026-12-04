module

public import PaperLib.CategoryTheory.Linear.RelationEnvelope.Basic
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

import PaperLib.AlgebraicGeometry.Motives.SemisimpleKaroubi
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Degree-One Artin–Wedderburn Decomposition and Sharpness at Critical Parameter $t = 1$

This module classifies all $q + 3$ subspaces of $\mathbb{F}_q \times \mathbb{F}_q$, computes the
exact multiplication table of the degree-one endomorphism algebra
`End (PaperLib.CategoryTheory.LinearRelationCat.of Fq k t Fq)` (and
`End (⟨1⟩ : PaperLib.CategoryTheory.SkeletalLinearRelationCat Fq k t)`), and proves both its
generic Artin–Wedderburn splitting and its critical degeneration at $t = 1 = q^0$:

1. **Subspace classification**: `degreeOneSubspaceEquiv` establishes a canonical bijection
   `(Fin 4 ⊕ Fqˣ) ≃ Submodule Fq (Fq × Fq)` enumerating `⊥`, `Fq × {0}`, `{0} × Fq`, `⊤`, and the
   graphs `((a : Fq) • LinearMap.id).graph` for `a : Fqˣ`.
2. **Artin–Wedderburn decomposition away from $t = 1$**: over any commutative ring `k` with
   `IsUnit (t - 1)`, `PaperLib.CategoryTheory.LinearRelationCat.endDegreeOneAlgEquiv` and
   `PaperLib.CategoryTheory.SkeletalLinearRelationCat.endOneAlgEquiv` establish explicit
   $k$-algebra isomorphisms
   `End (LinearRelationCat.of Fq k t Fq) ≃ₐ[k] Matrix (Fin 2) (Fin 2) k × MonoidAlgebra k Fqˣ`
   and `End (⟨1⟩ : SkeletalLinearRelationCat Fq k t) ≃ₐ[k] Matrix (Fin 2) (Fin 2) k × k[Fqˣ]`.
   Over a field `k` of characteristic zero with `t ≠ 1`, Maschke's theorem on `Fqˣ` and
   Wedderburn–Artin semisimplicity of `Matrix (Fin 2) (Fin 2) k` yield `IsSemisimpleRing` for both
   degree-one endomorphism algebras under standard Lean axioms.
3. **Critical degeneration at $t = 1$**: over any nontrivial commutative ring `k`, the alternating
   element `y = h_⊤ - h_L - h_R + h_⊥ ≠ 0` satisfies `y * x * y = 0` for every endomorphism `x`,
   refuting von Neumann regularity and proving `¬ IsSemisimpleRing` at $t = 1$.

## Main definitions

- `PaperLib.CategoryTheory.LinearRelationCat.fstAxis`,
  `PaperLib.CategoryTheory.LinearRelationCat.sndAxis`,
  `PaperLib.CategoryTheory.LinearRelationCat.unitGraph`,
  `PaperLib.CategoryTheory.LinearRelationCat.degreeOneSubspace`,
  `PaperLib.CategoryTheory.LinearRelationCat.degreeOneSubspaceEquiv`:
  classification `(Fin 4 ⊕ Fqˣ) ≃ Submodule Fq (Fq × Fq)` of all subspaces in degree one.
- `PaperLib.CategoryTheory.LinearRelationCat.endDegreeOneAlgHom`,
  `PaperLib.CategoryTheory.LinearRelationCat.endDegreeOneAlgEquiv`,
  `PaperLib.CategoryTheory.LinearRelationCat.endDegreeOneAlgEquivOfNeOne`:
  canonical $k$-algebra homomorphism and `IsUnit (t - 1)` / `t ≠ 1` $k$-algebra isomorphism
  `End (LinearRelationCat.of Fq k t Fq) ≃ₐ[k] Matrix (Fin 2) (Fin 2) k × MonoidAlgebra k Fqˣ`.
- `PaperLib.CategoryTheory.SkeletalLinearRelationCat.endOneAlgEquiv`,
  `PaperLib.CategoryTheory.SkeletalLinearRelationCat.endOneAlgEquivOfNeOne`:
  transferred degree-one $k$-algebra isomorphism for `End ⟨1⟩`.
- `PaperLib.CategoryTheory.LinearRelationCat.criticalDegenerateEnd`:
  critical alternating element `y = h_⊤ - h_L - h_R + h_⊥` at `t = 1`.

## Main results

- `PaperLib.CategoryTheory.LinearRelationCat.isSemisimpleRing_end_degreeOne`,
  `PaperLib.CategoryTheory.SkeletalLinearRelationCat.isSemisimpleRing_end_one`:
  semisimplicity of `End([1])` over `[Field k] [CharZero k]` when `t ≠ 1` (standard Lean axioms).
- `PaperLib.CategoryTheory.LinearRelationCat.criticalDegenerateEnd_ne_zero`,
  `PaperLib.CategoryTheory.LinearRelationCat.criticalDegenerateEnd_mul_mul_self`,
  `PaperLib.CategoryTheory.LinearRelationCat.not_isSemisimpleRing_end_one`,
  `PaperLib.CategoryTheory.SkeletalLinearRelationCat.not_isSemisimpleRing_end_one`:
  non-regularity and non-semisimplicity at the critical parameter $t = 1 = q^0$ (standard Lean
  axioms).

## References

* F. Knop, *Tensor envelopes of regular categories*, Adv. Math. **214** (2007), no. 2, 571–617,
  DOI `10.1016/j.aim.2007.03.001`.
-/

public section

open CategoryTheory

namespace PaperLib

namespace CategoryTheory

universe u v

namespace LinearRelationCat

section SubspaceClassification

variable (Fq : Type u) [Field Fq]

/-- The horizontal axis subspace `Fq × {0}` inside `Fq × Fq`. -/
def fstAxis : Submodule Fq (Fq × Fq) :=
  LinearMap.ker (LinearMap.snd Fq Fq Fq)

@[simp, grind =]
theorem mem_fstAxis {x : Fq × Fq} : x ∈ fstAxis Fq ↔ x.2 = 0 :=
  Iff.rfl

/-- The vertical axis subspace `{0} × Fq` inside `Fq × Fq`. -/
def sndAxis : Submodule Fq (Fq × Fq) :=
  LinearMap.ker (LinearMap.fst Fq Fq Fq)

@[simp, grind =]
theorem mem_sndAxis {x : Fq × Fq} : x ∈ sndAxis Fq ↔ x.1 = 0 :=
  Iff.rfl

/-- The invertible-slope graph `{(u, a * u) | u : Fq}` inside `Fq × Fq` for `a : Fqˣ`. -/
def unitGraph (a : Fqˣ) : Submodule Fq (Fq × Fq) :=
  ((a : Fq) • (LinearMap.id : Fq →ₗ[Fq] Fq)).graph

@[simp, grind =]
theorem mem_unitGraph {a : Fqˣ} {x : Fq × Fq} :
    x ∈ unitGraph Fq a ↔ x.2 = (a : Fq) * x.1 :=
  Iff.rfl

@[simp]
theorem unitGraph_one : unitGraph Fq 1 = (LinearMap.id : Fq →ₗ[Fq] Fq).graph := by
  ext ⟨u, w⟩
  simp

/-- Enumeration of all subspaces of `Fq × Fq` indexed by `Fin 4 ⊕ Fqˣ`:
`inl 0 = ⊥`, `inl 1 = Fq × {0}`, `inl 2 = {0} × Fq`, `inl 3 = ⊤`, and `inr a = unitGraph Fq a`. -/
def degreeOneSubspace : Fin 4 ⊕ Fqˣ → Submodule Fq (Fq × Fq)
  | .inl 0 => ⊥
  | .inl 1 => fstAxis Fq
  | .inl 2 => sndAxis Fq
  | .inl 3 => ⊤
  | .inr a => unitGraph Fq a

private theorem one_zero_mem_degreeOneSubspace_iff (idx : Fin 4 ⊕ Fqˣ) :
    ((1 : Fq), (0 : Fq)) ∈ degreeOneSubspace Fq idx ↔ idx = .inl 1 ∨ idx = .inl 3 := by
  rcases idx with (i | a)
  · fin_cases i <;> simp [degreeOneSubspace]
  · simp [degreeOneSubspace, eq_comm, a.ne_zero]

private theorem zero_one_mem_degreeOneSubspace_iff (idx : Fin 4 ⊕ Fqˣ) :
    ((0 : Fq), (1 : Fq)) ∈ degreeOneSubspace Fq idx ↔ idx = .inl 2 ∨ idx = .inl 3 := by
  rcases idx with (i | a)
  · fin_cases i <;> simp [degreeOneSubspace]
  · simp [degreeOneSubspace]

/-- The enumeration `degreeOneSubspace Fq` is injective. -/
theorem degreeOneSubspace_injective : Function.Injective (degreeOneSubspace Fq) := by
  intro idx₁ idx₂ h
  have h10 : ((1 : Fq), (0 : Fq)) ∈ degreeOneSubspace Fq idx₁ ↔
      ((1 : Fq), (0 : Fq)) ∈ degreeOneSubspace Fq idx₂ := by rw [h]
  have h01 : ((0 : Fq), (1 : Fq)) ∈ degreeOneSubspace Fq idx₁ ↔
      ((0 : Fq), (1 : Fq)) ∈ degreeOneSubspace Fq idx₂ := by rw [h]
  rw [one_zero_mem_degreeOneSubspace_iff, one_zero_mem_degreeOneSubspace_iff] at h10
  rw [zero_one_mem_degreeOneSubspace_iff, zero_one_mem_degreeOneSubspace_iff] at h01
  rcases idx₁ with (i | a) <;> rcases idx₂ with (j | b)
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i
    · have hb : ((1 : Fq), (b : Fq)) ∈ degreeOneSubspace Fq (.inr b) := by simp [degreeOneSubspace]
      rw [← h] at hb
      simp [degreeOneSubspace] at hb
    · simp at h10
    · simp at h01
    · simp at h10
  · fin_cases j
    · have ha : ((1 : Fq), (a : Fq)) ∈ degreeOneSubspace Fq (.inr a) := by simp [degreeOneSubspace]
      rw [h] at ha
      simp [degreeOneSubspace] at ha
    · simp at h10
    · simp at h01
    · simp at h10
  · have ha : ((1 : Fq), (a : Fq)) ∈ degreeOneSubspace Fq (.inr a) := by simp [degreeOneSubspace]
    rw [h] at ha
    simp only [degreeOneSubspace, mem_unitGraph, mul_one] at ha
    exact congrArg Sum.inr (Units.ext ha)

/-- Every `Fq`-subspace of `Fq × Fq` appears in `degreeOneSubspace Fq`. -/
theorem degreeOneSubspace_surjective : Function.Surjective (degreeOneSubspace Fq) := by
  intro S
  by_cases h10 : ((1 : Fq), (0 : Fq)) ∈ S <;> by_cases h01 : ((0 : Fq), (1 : Fq)) ∈ S
  · refine ⟨.inl 3, ?_⟩
    ext ⟨u, v⟩
    simp only [degreeOneSubspace, _root_.Submodule.mem_top, true_iff]
    have hsum : (u, v) = u • ((1 : Fq), (0 : Fq)) + v • ((0 : Fq), (1 : Fq)) := by ext <;> simp
    rw [hsum]
    exact S.add_mem (S.smul_mem u h10) (S.smul_mem v h01)
  · refine ⟨.inl 1, ?_⟩
    ext ⟨u, v⟩
    simp only [degreeOneSubspace, mem_fstAxis]
    refine ⟨fun hv ↦ ?_, fun huv ↦ ?_⟩
    · subst hv
      simpa using S.smul_mem u h10
    · by_contra hv
      have hdiff : ((0 : Fq), v) ∈ S := by
        have := S.sub_mem huv (S.smul_mem u h10)
        simpa using this
      have : ((0 : Fq), (1 : Fq)) ∈ S := by
        simpa [inv_mul_cancel₀ hv] using S.smul_mem v⁻¹ hdiff
      exact h01 this
  · refine ⟨.inl 2, ?_⟩
    ext ⟨u, v⟩
    simp only [degreeOneSubspace, mem_sndAxis]
    refine ⟨fun hu ↦ ?_, fun huv ↦ ?_⟩
    · subst hu
      simpa using S.smul_mem v h01
    · by_contra hu
      have hdiff : (u, (0 : Fq)) ∈ S := by
        have := S.sub_mem huv (S.smul_mem v h01)
        simpa using this
      have : ((1 : Fq), (0 : Fq)) ∈ S := by
        simpa [inv_mul_cancel₀ hu] using S.smul_mem u⁻¹ hdiff
      exact h10 this
  · by_cases hbot : S = ⊥
    · exact ⟨.inl 0, hbot.symm⟩
    · obtain ⟨⟨x, y⟩, hxy, hne⟩ := S.exists_mem_ne_zero_of_ne_bot hbot
      have hx : x ≠ 0 := by
        intro hx0
        subst hx0
        have hy : y ≠ 0 := fun hy0 ↦ hne (Prod.ext rfl hy0)
        have : ((0 : Fq), (1 : Fq)) ∈ S := by
          simpa [inv_mul_cancel₀ hy] using S.smul_mem y⁻¹ hxy
        exact h01 this
      have hy : y ≠ 0 := by
        intro hy0
        subst hy0
        have : ((1 : Fq), (0 : Fq)) ∈ S := by
          simpa [inv_mul_cancel₀ hx] using S.smul_mem x⁻¹ hxy
        exact h10 this
      let a : Fqˣ := Units.mk0 (y * x⁻¹) (mul_ne_zero hy (inv_ne_zero hx))
      have h1a : ((1 : Fq), (a : Fq)) ∈ S := by
        have := S.smul_mem x⁻¹ hxy
        simpa [a, smul_eq_mul, inv_mul_cancel₀ hx, mul_comm] using this
      refine ⟨.inr a, ?_⟩
      ext ⟨u, v⟩
      simp only [degreeOneSubspace, mem_unitGraph]
      refine ⟨fun hv ↦ ?_, fun huv ↦ ?_⟩
      · subst hv
        simpa [mul_comm] using S.smul_mem u h1a
      · by_contra hv
        have hdiff : ((0 : Fq), v - (a : Fq) * u) ∈ S := by
          have := S.sub_mem huv (S.smul_mem u h1a)
          simpa [mul_comm] using this
        have hsub_ne : v - (a : Fq) * u ≠ 0 := sub_ne_zero.mpr hv
        have : ((0 : Fq), (1 : Fq)) ∈ S := by
          simpa [inv_mul_cancel₀ hsub_ne] using S.smul_mem (v - (a : Fq) * u)⁻¹ hdiff
        exact h01 this

/-- Canonical bijection `(Fin 4 ⊕ Fqˣ) ≃ Submodule Fq (Fq × Fq)` classifying all `Fq`-subspaces in
degree one. -/
noncomputable def degreeOneSubspaceEquiv : (Fin 4 ⊕ Fqˣ) ≃ Submodule Fq (Fq × Fq) :=
  Equiv.ofBijective (degreeOneSubspace Fq)
    ⟨degreeOneSubspace_injective Fq, degreeOneSubspace_surjective Fq⟩

@[simp]
theorem degreeOneSubspaceEquiv_apply (idx : Fin 4 ⊕ Fqˣ) :
    degreeOneSubspaceEquiv Fq idx = degreeOneSubspace Fq idx := by
  rfl

end SubspaceClassification

section MultiplicationTable

variable {Fq : Type u} [Field Fq]

private theorem fstAxis_relKernel (Q : Submodule Fq (Fq × Fq)) :
    PaperLib.Submodule.relKernel (fstAxis Fq) Q = ⊥ := by
  ext v
  simp only [PaperLib.Submodule.mem_relKernel, mem_fstAxis, _root_.Submodule.mem_bot]
  exact ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, hv.symm ▸ zero_mem Q⟩⟩

private theorem relKernel_sndAxis (P : Submodule Fq (Fq × Fq)) :
    PaperLib.Submodule.relKernel P (sndAxis Fq) = ⊥ := by
  ext v
  simp only [PaperLib.Submodule.mem_relKernel, mem_sndAxis, _root_.Submodule.mem_bot]
  exact ⟨fun h ↦ h.2, fun hv ↦ ⟨hv.symm ▸ zero_mem P, hv⟩⟩

private theorem fstAxis_relExcessDim (Q : Submodule Fq (Fq × Fq)) :
    PaperLib.Submodule.relExcessDim (fstAxis Fq) Q = 0 := by
  rw [PaperLib.Submodule.relExcessDim_def, fstAxis_relKernel, finrank_bot]

private theorem relExcessDim_sndAxis (P : Submodule Fq (Fq × Fq)) :
    PaperLib.Submodule.relExcessDim P (sndAxis Fq) = 0 := by
  rw [PaperLib.Submodule.relExcessDim_def, relKernel_sndAxis, finrank_bot]

private theorem unitGraph_relExcessDim (a : Fqˣ) (Q : Submodule Fq (Fq × Fq)) :
    PaperLib.Submodule.relExcessDim (unitGraph Fq a) Q = 0 :=
  PaperLib.Submodule.graph_relExcessDim _ Q

private theorem relExcessDim_unitGraph (P : Submodule Fq (Fq × Fq)) (a : Fqˣ) :
    PaperLib.Submodule.relExcessDim P (unitGraph Fq a) = 0 :=
  PaperLib.Submodule.relExcessDim_graph_of_injective P (fun _ _ h ↦ mul_left_cancel₀ a.ne_zero h)

private theorem sndAxis_relExcessDim_fstAxis :
    PaperLib.Submodule.relExcessDim (sndAxis Fq) (fstAxis Fq) = 1 := by
  have hk : PaperLib.Submodule.relKernel (sndAxis Fq) (fstAxis Fq) = ⊤ := by ext v; simp
  rw [PaperLib.Submodule.relExcessDim_def, hk, finrank_top, Module.finrank_self]

private theorem sndAxis_relExcessDim_top :
    PaperLib.Submodule.relExcessDim (sndAxis Fq) (⊤ : Submodule Fq (Fq × Fq)) = 1 := by
  have hk : PaperLib.Submodule.relKernel (sndAxis Fq) (⊤ : Submodule Fq (Fq × Fq)) = ⊤ := by
    ext v; simp
  rw [PaperLib.Submodule.relExcessDim_def, hk, finrank_top, Module.finrank_self]

private theorem top_relExcessDim_fstAxis :
    PaperLib.Submodule.relExcessDim (⊤ : Submodule Fq (Fq × Fq)) (fstAxis Fq) = 1 := by
  have hk : PaperLib.Submodule.relKernel (⊤ : Submodule Fq (Fq × Fq)) (fstAxis Fq) = ⊤ := by
    ext v; simp
  rw [PaperLib.Submodule.relExcessDim_def, hk, finrank_top, Module.finrank_self]

private theorem top_relExcessDim_top :
    PaperLib.Submodule.relExcessDim (⊤ : Submodule Fq (Fq × Fq))
      (⊤ : Submodule Fq (Fq × Fq)) = 1 := by
  have hk : PaperLib.Submodule.relKernel (⊤ : Submodule Fq (Fq × Fq))
      (⊤ : Submodule Fq (Fq × Fq)) = ⊤ := by
    ext v; simp
  rw [PaperLib.Submodule.relExcessDim_def, hk, finrank_top, Module.finrank_self]

private theorem unitGraph_relComp_unitGraph (a b : Fqˣ) :
    (unitGraph Fq b).relComp (unitGraph Fq a) = unitGraph Fq (a * b) := by
  ext ⟨u, w⟩
  simp [unitGraph, mul_assoc]

private theorem unitGraph_relComp_bot (a : Fqˣ) :
    (unitGraph Fq a).relComp (⊥ : Submodule Fq (Fq × Fq)) = ⊥ := by
  ext ⟨u, w⟩
  simp [_root_.Submodule.mem_relComp, a.ne_zero]

private theorem bot_relComp_unitGraph (a : Fqˣ) :
    (⊥ : Submodule Fq (Fq × Fq)).relComp (unitGraph Fq a) = ⊥ := by
  ext ⟨u, w⟩
  simp [_root_.Submodule.mem_relComp]

private theorem unitGraph_relComp_fstAxis (a : Fqˣ) :
    (unitGraph Fq a).relComp (fstAxis Fq) = fstAxis Fq := by
  ext ⟨u, w⟩
  simp [_root_.Submodule.mem_relComp]

private theorem fstAxis_relComp_unitGraph (a : Fqˣ) :
    (fstAxis Fq).relComp (unitGraph Fq a) = fstAxis Fq := by
  ext ⟨u, w⟩
  simp [_root_.Submodule.mem_relComp]

private theorem unitGraph_relComp_sndAxis (a : Fqˣ) :
    (unitGraph Fq a).relComp (sndAxis Fq) = sndAxis Fq := by
  ext ⟨u, w⟩
  simp [_root_.Submodule.mem_relComp, a.ne_zero]

private theorem sndAxis_relComp_unitGraph (a : Fqˣ) :
    (sndAxis Fq).relComp (unitGraph Fq a) = sndAxis Fq := by
  ext ⟨u, w⟩
  simp only [_root_.Submodule.mem_relComp, mem_sndAxis, mem_unitGraph]
  exact ⟨fun ⟨_, hu, _⟩ ↦ hu, fun hu ↦ ⟨(a⁻¹ : Fqˣ) * w, hu, by simp⟩⟩

private theorem unitGraph_relComp_top (a : Fqˣ) :
    (unitGraph Fq a).relComp (⊤ : Submodule Fq (Fq × Fq)) = ⊤ := by
  ext ⟨u, w⟩
  simp [_root_.Submodule.mem_relComp]

private theorem top_relComp_unitGraph (a : Fqˣ) :
    (⊤ : Submodule Fq (Fq × Fq)).relComp (unitGraph Fq a) = ⊤ := by
  ext ⟨u, w⟩
  simp only [_root_.Submodule.mem_relComp, _root_.Submodule.mem_top, mem_unitGraph, true_and,
    iff_true]
  exact ⟨(a⁻¹ : Fqˣ) * w, by simp⟩

private theorem bot_relComp_bot :
    (⊥ : Submodule Fq (Fq × Fq)).relComp (⊥ : Submodule Fq (Fq × Fq)) = ⊥ := by
  ext ⟨u, w⟩; simp [_root_.Submodule.mem_relComp]

private theorem bot_relComp_fstAxis :
    (⊥ : Submodule Fq (Fq × Fq)).relComp (fstAxis Fq) = ⊥ := by
  ext ⟨u, w⟩; simp [_root_.Submodule.mem_relComp]

private theorem bot_relComp_sndAxis :
    (⊥ : Submodule Fq (Fq × Fq)).relComp (sndAxis Fq) = sndAxis Fq := by
  ext ⟨u, w⟩; simp [_root_.Submodule.mem_relComp]

private theorem bot_relComp_top :
    (⊥ : Submodule Fq (Fq × Fq)).relComp (⊤ : Submodule Fq (Fq × Fq)) = sndAxis Fq := by
  ext ⟨u, w⟩; simp [_root_.Submodule.mem_relComp]

private theorem fstAxis_relComp_bot :
    (fstAxis Fq).relComp (⊥ : Submodule Fq (Fq × Fq)) = fstAxis Fq := by
  ext ⟨u, w⟩; simp [_root_.Submodule.mem_relComp]

private theorem fstAxis_relComp_fstAxis :
    (fstAxis Fq).relComp (fstAxis Fq) = fstAxis Fq := by
  ext ⟨u, w⟩; simp [_root_.Submodule.mem_relComp]

private theorem fstAxis_relComp_sndAxis :
    (fstAxis Fq).relComp (sndAxis Fq) = ⊤ := by
  ext ⟨u, w⟩; simp [_root_.Submodule.mem_relComp]

private theorem fstAxis_relComp_top :
    (fstAxis Fq).relComp (⊤ : Submodule Fq (Fq × Fq)) = ⊤ := by
  ext ⟨u, w⟩; simp [_root_.Submodule.mem_relComp]

private theorem sndAxis_relComp_bot :
    (sndAxis Fq).relComp (⊥ : Submodule Fq (Fq × Fq)) = ⊥ := by
  ext ⟨u, w⟩; simp [_root_.Submodule.mem_relComp]

private theorem sndAxis_relComp_fstAxis :
    (sndAxis Fq).relComp (fstAxis Fq) = ⊥ := by
  ext ⟨u, w⟩
  simp only [_root_.Submodule.mem_relComp, mem_sndAxis, mem_fstAxis, _root_.Submodule.mem_bot,
    Prod.mk_eq_zero]
  exact ⟨fun ⟨_, hu, hw⟩ ↦ ⟨hu, hw⟩, fun ⟨hu, hw⟩ ↦ ⟨0, hu, hw⟩⟩

private theorem sndAxis_relComp_sndAxis :
    (sndAxis Fq).relComp (sndAxis Fq) = sndAxis Fq := by
  ext ⟨u, w⟩; simp [_root_.Submodule.mem_relComp]

private theorem sndAxis_relComp_top :
    (sndAxis Fq).relComp (⊤ : Submodule Fq (Fq × Fq)) = sndAxis Fq := by
  ext ⟨u, w⟩
  simp only [_root_.Submodule.mem_relComp, mem_sndAxis, _root_.Submodule.mem_top, and_true]
  exact ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨0, hu⟩⟩

private theorem top_relComp_bot :
    (⊤ : Submodule Fq (Fq × Fq)).relComp (⊥ : Submodule Fq (Fq × Fq)) = fstAxis Fq := by
  ext ⟨u, w⟩; simp [_root_.Submodule.mem_relComp]

private theorem top_relComp_fstAxis :
    (⊤ : Submodule Fq (Fq × Fq)).relComp (fstAxis Fq) = fstAxis Fq := by
  ext ⟨u, w⟩
  simp only [_root_.Submodule.mem_relComp, _root_.Submodule.mem_top, mem_fstAxis, true_and]
  exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨0, hw⟩⟩

private theorem top_relComp_sndAxis :
    (⊤ : Submodule Fq (Fq × Fq)).relComp (sndAxis Fq) = ⊤ := by
  ext ⟨u, w⟩; simp [_root_.Submodule.mem_relComp]

private theorem top_relComp_top :
    (⊤ : Submodule Fq (Fq × Fq)).relComp (⊤ : Submodule Fq (Fq × Fq)) = ⊤ := by
  ext ⟨u, w⟩
  simp only [_root_.Submodule.mem_relComp, _root_.Submodule.mem_top, and_self]
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨0, trivial⟩⟩

end MultiplicationTable

section DegreeOneAlgebra

section

variable {Fq : Type u} [Field Fq] [Finite Fq] {k : Type v} [CommRing k] {t : k}

/-- Basis endomorphism `[S]` in `End (LinearRelationCat.of Fq k t Fq)` attached to an `Fq`-subspace
`S ≤ Fq × Fq`. -/
noncomputable def basisEnd (S : Submodule Fq (Fq × Fq)) :
    End (LinearRelationCat.of Fq k t Fq) :=
  End.of (relHom S 1)

/-- Explicit definition of `PaperLib.CategoryTheory.LinearRelationCat.basisEnd`. -/
theorem basisEnd_def (S : Submodule Fq (Fq × Fq)) :
    basisEnd (k := k) (t := t) S = End.of (relHom S 1) := by
  rfl

theorem basisEnd_unitGraph_one :
    basisEnd (k := k) (t := t) (unitGraph Fq 1) = 1 := by
  ext1
  simp [basisEnd, relHom_def, id_def]

/-- Product of two subspace basis endomorphisms in `End (LinearRelationCat.of Fq k t Fq)`. -/
theorem basisEnd_mul_basisEnd (A B : Submodule Fq (Fq × Fq)) :
    basisEnd (k := k) (t := t) A * basisEnd (k := k) (t := t) B =
      (t ^ PaperLib.Submodule.relExcessDim B A) • basisEnd (k := k) (t := t) (B.relComp A) := by
  ext1
  simp only [basisEnd, End.mul_asHom, End.smul_asHom, relHom_comp_relHom]
  rw [relHom_def, relHom_def, Finsupp.smul_single, one_mul, one_mul, smul_eq_mul, mul_one]

end

section

variable {k : Type v} [CommRing k]

/-- Values of the canonical degree-one algebra homomorphism on `Fin 4 ⊕ Fqˣ`. -/
noncomputable def degreeOneTargetOnIndex (Fq : Type u) [Field Fq] (t : k) :
    Fin 4 ⊕ Fqˣ → Matrix (Fin 2) (Fin 2) k × MonoidAlgebra k Fqˣ
  | .inl ⟨0, _⟩ => (Matrix.of ![![1, 0], ![0, 0]], 0)
  | .inl ⟨1, _⟩ => (Matrix.of ![![1, t - 1], ![0, 0]], 0)
  | .inl ⟨2, _⟩ => (Matrix.of ![![1, 0], ![1, 0]], 0)
  | .inl ⟨3, _⟩ => (Matrix.of ![![1, t - 1], ![1, t - 1]], 0)
  | .inr a => (1, MonoidAlgebra.single a 1)

end

/-- Underlying $k$-linear map of `LinearRelationCat.endDegreeOneAlgHom`. -/
noncomputable def degreeOneTargetLinear (Fq : Type u) [Field Fq] [Finite Fq]
    (k : Type v) [CommRing k] (t : k) :
    End (LinearRelationCat.of Fq k t Fq) →ₗ[k]
      Matrix (Fin 2) (Fin 2) k × MonoidAlgebra k Fqˣ :=
  (Finsupp.lsum k fun S : Submodule Fq (Fq × Fq) ↦
    LinearMap.toSpanSingleton k _
      (degreeOneTargetOnIndex Fq t ((degreeOneSubspaceEquiv Fq).symm S))).comp
    (End.linearEquiv (R := k) (X := LinearRelationCat.of Fq k t Fq)).toLinearMap

section

variable {Fq : Type u} [Field Fq] [Finite Fq] {k : Type v} [CommRing k] {t : k}

theorem degreeOneTargetLinear_basisEnd (idx : Fin 4 ⊕ Fqˣ) :
    degreeOneTargetLinear Fq k t (basisEnd (degreeOneSubspace Fq idx)) =
      degreeOneTargetOnIndex Fq t idx := by
  have heq : (degreeOneSubspaceEquiv Fq).symm (degreeOneSubspace Fq idx) = idx :=
    (degreeOneSubspaceEquiv Fq).symm_apply_apply idx
  rw [basisEnd_def, relHom_def]
  change (Finsupp.lsum k fun S : Submodule Fq (Fq × Fq) ↦
      LinearMap.toSpanSingleton k _
        (degreeOneTargetOnIndex Fq t ((degreeOneSubspaceEquiv Fq).symm S)))
    (Finsupp.single (degreeOneSubspace Fq idx) (1 : k)) = _
  simp [heq]

private theorem endLinearEquiv_symm_single (S : Submodule Fq (Fq × Fq)) :
    (End.linearEquiv (R := k) (X := LinearRelationCat.of Fq k t Fq)).symm
        (Finsupp.single S (1 : k)) =
      basisEnd S := by
  rw [basisEnd_def, relHom_def]
  rfl

private theorem degreeOneTargetLinear_bot :
    degreeOneTargetLinear Fq k t (basisEnd ⊥) = degreeOneTargetOnIndex Fq t (.inl 0) :=
  degreeOneTargetLinear_basisEnd (.inl 0)

private theorem degreeOneTargetLinear_fstAxis :
    degreeOneTargetLinear Fq k t (basisEnd (fstAxis Fq)) =
      degreeOneTargetOnIndex Fq t (.inl 1) :=
  degreeOneTargetLinear_basisEnd (.inl 1)

private theorem degreeOneTargetLinear_sndAxis :
    degreeOneTargetLinear Fq k t (basisEnd (sndAxis Fq)) =
      degreeOneTargetOnIndex Fq t (.inl 2) :=
  degreeOneTargetLinear_basisEnd (.inl 2)

private theorem degreeOneTargetLinear_top :
    degreeOneTargetLinear Fq k t (basisEnd ⊤) = degreeOneTargetOnIndex Fq t (.inl 3) :=
  degreeOneTargetLinear_basisEnd (.inl 3)

private theorem degreeOneTargetLinear_unitGraph (a : Fqˣ) :
    degreeOneTargetLinear Fq k t (basisEnd (unitGraph Fq a)) =
      degreeOneTargetOnIndex Fq t (.inr a) :=
  degreeOneTargetLinear_basisEnd (.inr a)

private theorem degreeOneTargetLinear_mul_basis (idx₁ idx₂ : Fin 4 ⊕ Fqˣ) :
    degreeOneTargetLinear Fq k t
        (basisEnd (degreeOneSubspace Fq idx₁) * basisEnd (degreeOneSubspace Fq idx₂)) =
      degreeOneTargetLinear Fq k t (basisEnd (degreeOneSubspace Fq idx₁)) *
        degreeOneTargetLinear Fq k t (basisEnd (degreeOneSubspace Fq idx₂)) := by
  rw [basisEnd_mul_basisEnd, map_smul, degreeOneTargetLinear_basisEnd,
    degreeOneTargetLinear_basisEnd]
  rcases idx₁ with (i | a) <;> rcases idx₂ with (j | b)
  · (fin_cases i <;> fin_cases j) <;>
      simp only [degreeOneSubspace, PaperLib.Submodule.bot_relExcessDim,
        PaperLib.Submodule.relExcessDim_bot, fstAxis_relExcessDim, relExcessDim_sndAxis,
        sndAxis_relExcessDim_fstAxis, sndAxis_relExcessDim_top, top_relExcessDim_fstAxis,
        top_relExcessDim_top, pow_zero, pow_one, one_smul, bot_relComp_bot, bot_relComp_fstAxis,
        bot_relComp_sndAxis, bot_relComp_top, fstAxis_relComp_bot, fstAxis_relComp_fstAxis,
        fstAxis_relComp_sndAxis, fstAxis_relComp_top, sndAxis_relComp_bot, sndAxis_relComp_fstAxis,
        sndAxis_relComp_sndAxis, sndAxis_relComp_top, top_relComp_bot, top_relComp_fstAxis,
        top_relComp_sndAxis, top_relComp_top, degreeOneTargetLinear_bot,
        degreeOneTargetLinear_fstAxis, degreeOneTargetLinear_sndAxis,
        degreeOneTargetLinear_top] <;>
      refine Prod.ext ?_ (by simp [degreeOneTargetOnIndex]) <;>
      (ext r c; fin_cases r <;> fin_cases c <;>
        simp [degreeOneTargetOnIndex] <;> ring)
  · fin_cases i <;>
      simp [degreeOneSubspace, unitGraph_relExcessDim, unitGraph_relComp_bot,
        unitGraph_relComp_fstAxis, unitGraph_relComp_sndAxis, unitGraph_relComp_top,
        degreeOneTargetLinear_bot, degreeOneTargetLinear_fstAxis, degreeOneTargetLinear_sndAxis,
        degreeOneTargetLinear_top, degreeOneTargetOnIndex]
  · fin_cases j <;>
      simp [degreeOneSubspace, relExcessDim_unitGraph, bot_relComp_unitGraph,
        fstAxis_relComp_unitGraph, sndAxis_relComp_unitGraph, top_relComp_unitGraph,
        degreeOneTargetLinear_bot, degreeOneTargetLinear_fstAxis, degreeOneTargetLinear_sndAxis,
        degreeOneTargetLinear_top, degreeOneTargetOnIndex]
  · simp [degreeOneSubspace, relExcessDim_unitGraph, unitGraph_relComp_unitGraph,
      degreeOneTargetLinear_unitGraph, degreeOneTargetOnIndex]

private theorem degreeOneTargetLinear_mul (f g : End (LinearRelationCat.of Fq k t Fq)) :
    degreeOneTargetLinear Fq k t (f * g) =
      degreeOneTargetLinear Fq k t f * degreeOneTargetLinear Fq k t g := by
  let eEnd := End.linearEquiv (R := k) (X := LinearRelationCat.of Fq k t Fq)
  let L : (Submodule Fq (Fq × Fq) →₀ k) →ₗ[k] (Submodule Fq (Fq × Fq) →₀ k) →ₗ[k]
      (Matrix (Fin 2) (Fin 2) k × MonoidAlgebra k Fqˣ) :=
    { toFun := fun f' ↦
        { toFun := fun g' ↦ degreeOneTargetLinear Fq k t (eEnd.symm f' * eEnd.symm g')
          map_add' := fun g₁ g₂ ↦ by rw [map_add, mul_add, map_add]
          map_smul' := fun c g₁ ↦ by
            rw [map_smul, mul_smul_comm, map_smul, RingHom.id_apply] }
      map_add' := fun f₁ f₂ ↦ by
        apply LinearMap.ext; intro g'
        change degreeOneTargetLinear Fq k t (eEnd.symm (f₁ + f₂) * eEnd.symm g') = _
        rw [map_add, add_mul, map_add]
        rfl
      map_smul' := fun c f₁ ↦ by
        apply LinearMap.ext; intro g'
        change degreeOneTargetLinear Fq k t (eEnd.symm (c • f₁) * eEnd.symm g') = _
        rw [map_smul, smul_mul_assoc, map_smul]
        rfl }
  let R : (Submodule Fq (Fq × Fq) →₀ k) →ₗ[k] (Submodule Fq (Fq × Fq) →₀ k) →ₗ[k]
      (Matrix (Fin 2) (Fin 2) k × MonoidAlgebra k Fqˣ) :=
    { toFun := fun f' ↦
        { toFun := fun g' ↦ degreeOneTargetLinear Fq k t (eEnd.symm f') *
              degreeOneTargetLinear Fq k t (eEnd.symm g')
          map_add' := fun g₁ g₂ ↦ by rw [map_add, map_add, mul_add]
          map_smul' := fun c g₁ ↦ by
            rw [map_smul, map_smul, mul_smul_comm, RingHom.id_apply] }
      map_add' := fun f₁ f₂ ↦ by
        apply LinearMap.ext; intro g'
        change degreeOneTargetLinear Fq k t (eEnd.symm (f₁ + f₂)) * _ = _
        rw [map_add, map_add, add_mul]
        rfl
      map_smul' := fun c f₁ ↦ by
        apply LinearMap.ext; intro g'
        change degreeOneTargetLinear Fq k t (eEnd.symm (c • f₁)) * _ = _
        rw [map_smul, map_smul, smul_mul_assoc]
        rfl }
  have hLR : L = R := by
    refine Finsupp.lhom_ext' fun P ↦ LinearMap.ext_ring ?_
    refine Finsupp.lhom_ext' fun Q ↦ LinearMap.ext_ring ?_
    obtain ⟨idx₁, rfl⟩ := degreeOneSubspace_surjective Fq P
    obtain ⟨idx₂, rfl⟩ := degreeOneSubspace_surjective Fq Q
    simp only [L, R, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [endLinearEquiv_symm_single, endLinearEquiv_symm_single]
    exact degreeOneTargetLinear_mul_basis idx₁ idx₂
  exact congrFun (congrArg DFunLike.coe
    (congrFun (congrArg DFunLike.coe hLR) (eEnd f))) (eEnd g)

end

/-- Canonical $k$-algebra homomorphism
`End (LinearRelationCat.of Fq k t Fq) →ₐ[k] Matrix (Fin 2) (Fin 2) k × MonoidAlgebra k Fqˣ`
defined for every commutative ring `k` and every parameter `t : k`. -/
noncomputable def endDegreeOneAlgHom (Fq : Type u) [Field Fq] [Finite Fq]
    (k : Type v) [CommRing k] (t : k) :
    End (LinearRelationCat.of Fq k t Fq) →ₐ[k]
      Matrix (Fin 2) (Fin 2) k × MonoidAlgebra k Fqˣ :=
  AlgHom.ofLinearMap (degreeOneTargetLinear Fq k t)
    (by
      rw [← basisEnd_unitGraph_one, degreeOneTargetLinear_unitGraph]
      rfl)
    degreeOneTargetLinear_mul

section

variable {Fq : Type u} [Field Fq] [Finite Fq] {k : Type v} [CommRing k] {t : k}

theorem endDegreeOneAlgHom_basisEnd (idx : Fin 4 ⊕ Fqˣ) :
    endDegreeOneAlgHom Fq k t (basisEnd (degreeOneSubspace Fq idx)) =
      degreeOneTargetOnIndex Fq t idx :=
  degreeOneTargetLinear_basisEnd idx

end

/-- **Artin–Wedderburn Decomposition of the Degree-One Endomorphism Algebra**:
over any finite field `Fq` and commutative ring `k`, whenever `IsUnit (t - 1)`, the endomorphism
algebra `End (LinearRelationCat.of Fq k t Fq)` is canonically isomorphic as a $k$-algebra to
`Matrix (Fin 2) (Fin 2) k × MonoidAlgebra k Fqˣ`. -/
noncomputable def endDegreeOneAlgEquiv (Fq : Type u) [Field Fq] [Finite Fq]
    (k : Type v) [CommRing k] {t : k} (ht : IsUnit (t - 1)) :
    End (LinearRelationCat.of Fq k t Fq) ≃ₐ[k]
      Matrix (Fin 2) (Fin 2) k × MonoidAlgebra k Fqˣ := by
  let u : kˣ := ht.unit
  have hu_val : (u : k) = t - 1 := IsUnit.unit_spec ht
  have hu_mul : (t - 1) * (↑u⁻¹ : k) = 1 := by rw [← hu_val]; exact Units.mul_inv u
  have hinv_mul : (↑u⁻¹ : k) * (t - 1) = 1 := by rw [← hu_val]; exact Units.inv_mul u
  let hZ : End (LinearRelationCat.of Fq k t Fq) := basisEnd (degreeOneSubspace Fq (.inl 0))
  let hL : End (LinearRelationCat.of Fq k t Fq) := basisEnd (degreeOneSubspace Fq (.inl 1))
  let hR : End (LinearRelationCat.of Fq k t Fq) := basisEnd (degreeOneSubspace Fq (.inl 2))
  let hT : End (LinearRelationCat.of Fq k t Fq) := basisEnd (degreeOneSubspace Fq (.inl 3))
  let E00 : End (LinearRelationCat.of Fq k t Fq) := hZ
  let E01 : End (LinearRelationCat.of Fq k t Fq) := (↑u⁻¹ : k) • (hL - hZ)
  let E10 : End (LinearRelationCat.of Fq k t Fq) := hR - hZ
  let E11 : End (LinearRelationCat.of Fq k t Fq) := (↑u⁻¹ : k) • (hT - hL - hR + hZ)
  let e₁ : End (LinearRelationCat.of Fq k t Fq) := E00 + E11
  let invMat : Matrix (Fin 2) (Fin 2) k →ₗ[k] End (LinearRelationCat.of Fq k t Fq) :=
    { toFun := fun M ↦ M 0 0 • E00 + M 0 1 • E01 + M 1 0 • E10 + M 1 1 • E11
      map_add' := fun M N ↦ by simp only [Matrix.add_apply, add_smul]; abel
      map_smul' := fun c M ↦ by simp only [Matrix.smul_apply, smul_eq_mul, mul_smul,
        RingHom.id_apply, smul_add] }
  let invGrpFinsupp : (Fqˣ →₀ k) →ₗ[k] End (LinearRelationCat.of Fq k t Fq) :=
    Finsupp.lsum k fun a : Fqˣ ↦
      LinearMap.toSpanSingleton k _ (basisEnd (degreeOneSubspace Fq (.inr a)) - e₁)
  let invGrp : MonoidAlgebra k Fqˣ →ₗ[k] End (LinearRelationCat.of Fq k t Fq) :=
    invGrpFinsupp.comp (MonoidAlgebra.coeffLinearEquiv (R := k) (S := k) (M := Fqˣ)).toLinearMap
  let invMap : (Matrix (Fin 2) (Fin 2) k × MonoidAlgebra k Fqˣ) →ₗ[k]
      End (LinearRelationCat.of Fq k t Fq) :=
    invMat.coprod invGrp
  refine AlgEquiv.ofBijective (endDegreeOneAlgHom Fq k t) ⟨fun f g hfg ↦ ?_, fun x ↦ ⟨invMap x, ?_⟩⟩
  · have hleft : invMap.comp (degreeOneTargetLinear Fq k t) = LinearMap.id := by
      apply LinearMap.ext
      intro z
      obtain ⟨z', rfl⟩ := (End.linearEquiv (R := k)
        (X := LinearRelationCat.of Fq k t Fq)).symm.surjective z
      revert z'
      suffices invMap.comp ((degreeOneTargetLinear Fq k t).comp
          (End.linearEquiv (R := k)
            (X := LinearRelationCat.of Fq k t Fq)).symm.toLinearMap) =
          (End.linearEquiv (R := k)
            (X := LinearRelationCat.of Fq k t Fq)).symm.toLinearMap by
        intro z'
        exact congrFun (congrArg DFunLike.coe this) z'
      refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
      obtain ⟨idx, rfl⟩ := degreeOneSubspace_surjective Fq S
      dsimp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
        LinearEquiv.coe_toLinearMap]
      rw [endLinearEquiv_symm_single, degreeOneTargetLinear_basisEnd]
      rcases idx with (i | a)
      · fin_cases i
        · simp [invMap, invMat, degreeOneTargetOnIndex, E00, hZ]
        · simp only [invMap, LinearMap.coprod_apply, map_zero, add_zero, invMat,
            LinearMap.coe_mk, AddHom.coe_mk, degreeOneTargetOnIndex, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_smul,
            zero_smul, E00, E01]
          rw [smul_smul, hu_mul, one_smul]
          abel
        · simp only [invMap, LinearMap.coprod_apply, map_zero, add_zero, invMat,
            LinearMap.coe_mk, AddHom.coe_mk, degreeOneTargetOnIndex, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_smul,
            zero_smul, E00, E10]
          abel
        · simp only [invMap, LinearMap.coprod_apply, map_zero, add_zero, invMat,
            LinearMap.coe_mk, AddHom.coe_mk, degreeOneTargetOnIndex, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_smul, E00,
            E01, E10, E11]
          rw [smul_smul, smul_smul, hu_mul, one_smul, one_smul]
          abel
      · have hgrp : invGrp (MonoidAlgebra.single a 1) =
            basisEnd (degreeOneSubspace Fq (.inr a)) - e₁ := by
          simp [invGrp, invGrpFinsupp]
        simp only [invMap, LinearMap.coprod_apply, degreeOneTargetOnIndex, hgrp, invMat,
          LinearMap.coe_mk, AddHom.coe_mk, Matrix.one_apply_eq, Matrix.one_apply_ne,
          Matrix.one_apply_ne', ne_eq, Fin.isValue, zero_ne_one, not_false_eq_true, one_smul,
          zero_smul, add_zero, e₁]
        abel
    have hf := congrFun (congrArg DFunLike.coe hleft) f
    have hg := congrFun (congrArg DFunLike.coe hleft) g
    change invMap (endDegreeOneAlgHom Fq k t f) = f at hf
    change invMap (endDegreeOneAlgHom Fq k t g) = g at hg
    rw [← hf, ← hg, hfg]
  · rcases x with ⟨M, p⟩
    change degreeOneTargetLinear Fq k t (invMat M + invGrp p) = (M, p)
    rw [map_add]
    have hE00 : degreeOneTargetLinear Fq k t E00 = (Matrix.of ![![1, 0], ![0, 0]], 0) := by
      simp [E00, hZ, degreeOneTargetLinear_basisEnd, degreeOneTargetOnIndex]
    have hE01 : degreeOneTargetLinear Fq k t E01 = (Matrix.of ![![0, 1], ![0, 0]], 0) := by
      simp only [E01, hL, hZ, map_smul, map_sub, degreeOneTargetLinear_basisEnd,
        degreeOneTargetOnIndex]
      refine Prod.ext ?_ (by simp)
      ext r c
      fin_cases r <;> fin_cases c <;> simp [hinv_mul]
    have hE10 : degreeOneTargetLinear Fq k t E10 = (Matrix.of ![![0, 0], ![1, 0]], 0) := by
      simp only [E10, hR, hZ, map_sub, degreeOneTargetLinear_basisEnd, degreeOneTargetOnIndex]
      refine Prod.ext ?_ (by simp)
      ext r c
      fin_cases r <;> fin_cases c <;> simp
    have hE11 : degreeOneTargetLinear Fq k t E11 = (Matrix.of ![![0, 0], ![0, 1]], 0) := by
      simp only [E11, hT, hL, hR, hZ, map_smul, map_add, map_sub, degreeOneTargetLinear_basisEnd,
        degreeOneTargetOnIndex]
      refine Prod.ext ?_ (by simp)
      ext r c
      fin_cases r <;> fin_cases c <;> simp [hinv_mul]
    have he₁ : degreeOneTargetLinear Fq k t e₁ = (1, 0) := by
      simp only [e₁, map_add, hE00, hE11]
      refine Prod.ext ?_ (by simp)
      ext r c
      fin_cases r <;> fin_cases c <;> simp
    have hM : degreeOneTargetLinear Fq k t (invMat M) = (M, 0) := by
      simp only [invMat, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, hE00, hE01, hE10,
        hE11]
      refine Prod.ext ?_ (by simp)
      ext r c
      fin_cases r <;> fin_cases c <;> simp
    have hp : degreeOneTargetLinear Fq k t (invGrp p) = (0, p) := by
      let eCoeff := MonoidAlgebra.coeffLinearEquiv (R := k) (S := k) (M := Fqˣ)
      have hcomp : ((degreeOneTargetLinear Fq k t).comp invGrpFinsupp) =
          (LinearMap.inr k (Matrix (Fin 2) (Fin 2) k) (MonoidAlgebra k Fqˣ)).comp
            eCoeff.symm.toLinearMap := by
        refine Finsupp.lhom_ext' fun a ↦ LinearMap.ext_ring ?_
        change degreeOneTargetLinear Fq k t (invGrpFinsupp (Finsupp.single a (1 : k))) =
          (0, eCoeff.symm (Finsupp.single a (1 : k)))
        have ha : invGrpFinsupp (Finsupp.single a (1 : k)) =
            basisEnd (degreeOneSubspace Fq (.inr a)) - e₁ := by
          simp [invGrpFinsupp]
        have hs : eCoeff.symm (Finsupp.single a (1 : k)) = MonoidAlgebra.single a 1 := by
          apply eCoeff.injective
          simp [eCoeff]
        rw [ha, hs, map_sub, degreeOneTargetLinear_basisEnd, he₁]
        simp [degreeOneTargetOnIndex]
      have hp' := congrFun (congrArg DFunLike.coe hcomp) (eCoeff p)
      simpa [invGrp, eCoeff] using hp'
    rw [hM, hp]
    simp

/-- Specialization of `LinearRelationCat.endDegreeOneAlgEquiv` over a field `K` whenever `t ≠ 1`. -/
noncomputable def endDegreeOneAlgEquivOfNeOne (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] {t : K} (ht : t ≠ 1) :
    End (LinearRelationCat.of Fq K t Fq) ≃ₐ[K]
      Matrix (Fin 2) (Fin 2) K × MonoidAlgebra K Fqˣ :=
  endDegreeOneAlgEquiv Fq K (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ht))

/-- **Degree-One Semisimplicity (standard Lean axioms)**:
over any finite field `Fq` and any field `K` of characteristic zero, whenever `t ≠ 1`, the
degree-one endomorphism ring `End (LinearRelationCat.of Fq K t Fq)` is semisimple. -/
theorem isSemisimpleRing_end_degreeOne (Fq : Type u) [Field Fq] [Finite Fq]
    (K : Type v) [Field K] [CharZero K] {t : K} (ht : t ≠ 1) :
    IsSemisimpleRing (End (LinearRelationCat.of Fq K t Fq)) := by
  have hcard : NeZero (Nat.card Fqˣ : K) :=
    ⟨Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Nat.card_pos)⟩
  exact (endDegreeOneAlgEquivOfNeOne Fq K ht).toRingEquiv.symm.isSemisimpleRing

end DegreeOneAlgebra

section CriticalDegeneration

variable (Fq : Type u) [Field Fq] [Finite Fq] (k : Type v) [CommRing k]

/-- The critical alternating element `y = h_⊤ - h_L - h_R + h_⊥` in
`End (LinearRelationCat.of Fq k 1 Fq)` at parameter `t = 1 = q^0`. -/
noncomputable def criticalDegenerateEnd :
    End (LinearRelationCat.of Fq k 1 Fq) :=
  basisEnd ⊤ - basisEnd (fstAxis Fq) - basisEnd (sndAxis Fq) + basisEnd ⊥

/-- Explicit formula for `LinearRelationCat.criticalDegenerateEnd`. -/
theorem criticalDegenerateEnd_def :
    criticalDegenerateEnd Fq k =
      basisEnd ⊤ - basisEnd (fstAxis Fq) - basisEnd (sndAxis Fq) + basisEnd ⊥ := by
  rfl

/-- Over any nontrivial commutative ring `k`, `criticalDegenerateEnd Fq k` is nonzero. -/
theorem criticalDegenerateEnd_ne_zero [Nontrivial k] :
    criticalDegenerateEnd Fq k ≠ 0 := by
  intro h0
  have heval := congrArg
    (fun g : End (LinearRelationCat.of Fq k 1 Fq) ↦
      Finsupp.lapply (R := k) (degreeOneSubspace Fq (.inl 3)) g.asHom) h0
  have h03 : (degreeOneSubspace Fq (.inl 0) : Submodule Fq (Fq × Fq)) ≠
      degreeOneSubspace Fq (.inl 3) :=
    fun h ↦ by cases degreeOneSubspace_injective Fq h
  have h13 : (degreeOneSubspace Fq (.inl 1) : Submodule Fq (Fq × Fq)) ≠
      degreeOneSubspace Fq (.inl 3) :=
    fun h ↦ by cases degreeOneSubspace_injective Fq h
  have h23 : (degreeOneSubspace Fq (.inl 2) : Submodule Fq (Fq × Fq)) ≠
      degreeOneSubspace Fq (.inl 3) :=
    fun h ↦ by cases degreeOneSubspace_injective Fq h
  simp only [criticalDegenerateEnd_def, basisEnd_def, relHom_def] at heval
  change Finsupp.lapply (R := k) (degreeOneSubspace Fq (.inl 3))
      (Finsupp.single (degreeOneSubspace Fq (.inl 3)) (1 : k) -
        Finsupp.single (degreeOneSubspace Fq (.inl 1)) (1 : k) -
        Finsupp.single (degreeOneSubspace Fq (.inl 2)) (1 : k) +
        Finsupp.single (degreeOneSubspace Fq (.inl 0)) (1 : k)) = 0 at heval
  simp [h03, h13, h23] at heval

private theorem criticalDegenerateEnd_mul_basis_inl (j : Fin 4) :
    criticalDegenerateEnd Fq k * basisEnd (degreeOneSubspace Fq (.inl j)) = 0 := by
  rw [criticalDegenerateEnd_def, add_mul, sub_mul, sub_mul]
  fin_cases j
  · simp only [degreeOneSubspace, basisEnd_mul_basisEnd, PaperLib.Submodule.bot_relExcessDim,
      pow_zero, one_smul, bot_relComp_top, bot_relComp_fstAxis, bot_relComp_sndAxis,
      bot_relComp_bot]
    abel
  · simp only [degreeOneSubspace, basisEnd_mul_basisEnd, fstAxis_relExcessDim, pow_zero, one_smul,
      fstAxis_relComp_top, fstAxis_relComp_fstAxis, fstAxis_relComp_sndAxis, fstAxis_relComp_bot]
    abel
  · simp only [degreeOneSubspace, basisEnd_mul_basisEnd, sndAxis_relExcessDim_top,
      sndAxis_relExcessDim_fstAxis, relExcessDim_sndAxis, PaperLib.Submodule.relExcessDim_bot,
      one_pow, one_smul, sndAxis_relComp_top, sndAxis_relComp_fstAxis, sndAxis_relComp_sndAxis,
      sndAxis_relComp_bot]
    abel
  · simp only [degreeOneSubspace, basisEnd_mul_basisEnd, top_relExcessDim_top,
      top_relExcessDim_fstAxis, relExcessDim_sndAxis, PaperLib.Submodule.relExcessDim_bot,
      one_pow, one_smul, top_relComp_top, top_relComp_fstAxis, top_relComp_sndAxis,
      top_relComp_bot]
    abel

private theorem criticalDegenerateEnd_mul_self :
    criticalDegenerateEnd Fq k * criticalDegenerateEnd Fq k = 0 := by
  have h0 := criticalDegenerateEnd_mul_basis_inl Fq k 0
  have h1 := criticalDegenerateEnd_mul_basis_inl Fq k 1
  have h2 := criticalDegenerateEnd_mul_basis_inl Fq k 2
  have h3 := criticalDegenerateEnd_mul_basis_inl Fq k 3
  simp only [degreeOneSubspace] at h0 h1 h2 h3
  calc
    criticalDegenerateEnd Fq k * criticalDegenerateEnd Fq k =
        criticalDegenerateEnd Fq k * basisEnd ⊤ -
          criticalDegenerateEnd Fq k * basisEnd (fstAxis Fq) -
          criticalDegenerateEnd Fq k * basisEnd (sndAxis Fq) +
          criticalDegenerateEnd Fq k * basisEnd ⊥ := by
      rw [criticalDegenerateEnd_def, mul_add, mul_sub, mul_sub]
    _ = 0 := by rw [h3, h1, h2, h0]; simp

private theorem criticalDegenerateEnd_mul_unitGraph (a : Fqˣ) :
    criticalDegenerateEnd Fq k * basisEnd (unitGraph Fq a) = criticalDegenerateEnd Fq k := by
  rw [criticalDegenerateEnd_def, add_mul, sub_mul, sub_mul]
  simp [basisEnd_mul_basisEnd, unitGraph_relExcessDim, unitGraph_relComp_top,
    unitGraph_relComp_fstAxis, unitGraph_relComp_sndAxis, unitGraph_relComp_bot]

/-- At the critical parameter `t = 1`, `y * x * y = 0` for every endomorphism `x` in
`End (LinearRelationCat.of Fq k 1 Fq)`. -/
theorem criticalDegenerateEnd_mul_mul_self
    (x : End (LinearRelationCat.of Fq k 1 Fq)) :
    criticalDegenerateEnd Fq k * x * criticalDegenerateEnd Fq k = 0 := by
  let eEnd := End.linearEquiv (R := k) (X := LinearRelationCat.of Fq k 1 Fq)
  let sandwich : (Submodule Fq (Fq × Fq) →₀ k) →ₗ[k] End (LinearRelationCat.of Fq k 1 Fq) :=
    { toFun := fun g ↦ criticalDegenerateEnd Fq k * eEnd.symm g * criticalDegenerateEnd Fq k
      map_add' := fun g₁ g₂ ↦ by rw [map_add, mul_add, add_mul]
      map_smul' := fun c g₁ ↦ by
        rw [map_smul, mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
  have hzero : sandwich = 0 := by
    refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
    obtain ⟨idx, rfl⟩ := degreeOneSubspace_surjective Fq S
    dsimp only [sandwich, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
    rw [endLinearEquiv_symm_single]
    rcases idx with (j | a)
    · rw [criticalDegenerateEnd_mul_basis_inl, zero_mul]
    · simp only [degreeOneSubspace, criticalDegenerateEnd_mul_unitGraph,
        criticalDegenerateEnd_mul_self]
  exact congrFun (congrArg DFunLike.coe hzero) (eEnd x)

/-- Over any nontrivial commutative ring `k`, `criticalDegenerateEnd Fq k` has no von Neumann inner
inverse in `End (LinearRelationCat.of Fq k 1 Fq)`. -/
theorem not_exists_mul_mul_eq_criticalDegenerateEnd [Nontrivial k] :
    ¬ ∃ x : End (LinearRelationCat.of Fq k 1 Fq),
      criticalDegenerateEnd Fq k * x * criticalDegenerateEnd Fq k =
        criticalDegenerateEnd Fq k := by
  rintro ⟨x, hx⟩
  rw [criticalDegenerateEnd_mul_mul_self] at hx
  exact criticalDegenerateEnd_ne_zero Fq k hx.symm

/-- **Critical Sharpness in Degree One (standard Lean axioms)**:
at `t = 1 = q^0` over any nontrivial commutative ring `k`, the degree-one endomorphism ring
`End (LinearRelationCat.of Fq k 1 Fq)` is not semisimple. -/
theorem not_isSemisimpleRing_end_one [Nontrivial k] :
    ¬ IsSemisimpleRing (End (LinearRelationCat.of Fq k 1 Fq)) := by
  intro hss
  exact not_exists_mul_mul_eq_criticalDegenerateEnd Fq k
    (PaperLib.IsSemisimpleRing.exists_mul_mul_self (criticalDegenerateEnd Fq k))

end CriticalDegeneration

end LinearRelationCat

namespace SkeletalLinearRelationCat

variable (Fq : Type u) [Field Fq] [Finite Fq] (k : Type v) [CommRing k]

/-- Canonical $k$-algebra isomorphism between `End (⟨1⟩ : SkeletalLinearRelationCat Fq k t)` and
`End (LinearRelationCat.of Fq k t Fq)` induced by evaluation at `0 : Fin 1`. -/
noncomputable def endOneEquivDegreeOne (t : k) :
    End (⟨1⟩ : SkeletalLinearRelationCat Fq k t) ≃ₐ[k]
      End (LinearRelationCat.of Fq k t Fq) :=
  (endToObjAlgEquiv (⟨1⟩ : SkeletalLinearRelationCat Fq k t)).trans
    (Iso.endAlgEquiv
      (LinearRelationCat.isoOfLinearEquiv (t := t) (LinearEquiv.funUnique (Fin 1) Fq Fq)))

/-- **Artin–Wedderburn Decomposition for Skeletal Degree One**:
whenever `IsUnit (t - 1)` in `k`, `End (⟨1⟩ : SkeletalLinearRelationCat Fq k t)` is isomorphic as
a $k$-algebra to `Matrix (Fin 2) (Fin 2) k × MonoidAlgebra k Fqˣ`. -/
noncomputable def endOneAlgEquiv {t : k} (ht : IsUnit (t - 1)) :
    End (⟨1⟩ : SkeletalLinearRelationCat Fq k t) ≃ₐ[k]
      Matrix (Fin 2) (Fin 2) k × MonoidAlgebra k Fqˣ :=
  (endOneEquivDegreeOne Fq k t).trans (LinearRelationCat.endDegreeOneAlgEquiv Fq k ht)

/-- Specialization of `SkeletalLinearRelationCat.endOneAlgEquiv` over a field `K` when `t ≠ 1`. -/
noncomputable def endOneAlgEquivOfNeOne (K : Type v) [Field K] {t : K} (ht : t ≠ 1) :
    End (⟨1⟩ : SkeletalLinearRelationCat Fq K t) ≃ₐ[K]
      Matrix (Fin 2) (Fin 2) K × MonoidAlgebra K Fqˣ :=
  endOneAlgEquiv Fq K (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ht))

/-- Over any field `K` of characteristic zero, `End (⟨1⟩ : SkeletalLinearRelationCat Fq K t)` is a
semisimple ring whenever `t ≠ 1`. -/
theorem isSemisimpleRing_end_one (K : Type v) [Field K] [CharZero K] {t : K} (ht : t ≠ 1) :
    IsSemisimpleRing (End (⟨1⟩ : SkeletalLinearRelationCat Fq K t)) :=
  let _ := LinearRelationCat.isSemisimpleRing_end_degreeOne Fq K ht
  (endOneEquivDegreeOne Fq K t).toRingEquiv.symm.isSemisimpleRing

/-- At the critical parameter `t = 1`, `End (⟨1⟩ : SkeletalLinearRelationCat Fq k 1)` is not a
semisimple ring over any nontrivial commutative ring `k`. -/
theorem not_isSemisimpleRing_end_one [Nontrivial k] :
    ¬ IsSemisimpleRing (End (⟨1⟩ : SkeletalLinearRelationCat Fq k 1)) := by
  intro hss
  exact LinearRelationCat.not_isSemisimpleRing_end_one Fq k
    (endOneEquivDegreeOne Fq k 1).toRingEquiv.isSemisimpleRing

end SkeletalLinearRelationCat

end CategoryTheory

end PaperLib
