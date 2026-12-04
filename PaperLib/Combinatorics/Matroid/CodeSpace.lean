module

public import PaperLib.Combinatorics.Matroid.GenericMatrix
public import Mathlib.InformationTheory.Hamming
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.InformationTheory.Coding.Binary.Basic
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Linear-Code Column Matroids, Binary Circuit Spaces, and Circuit–Cocircuit Intersections

This module connects linear codes presented by generator and parity-check matrices with the column
matroids of those matrices, develops identically self-dual matroids and circuit–cocircuit
intersection size sets (including the step-two reduction property), and establishes the binary
incidence dictionary identifying the cocircuit and circuit spaces of a binary column matroid with
the row code `Matrix.generatedBy` and its Euclidean dual `Matrix.checkedBy`.

## Main declarations

- `PaperLib.Matroid.IsIdenticallySelfDual`, `PaperLib.Matroid.isIdenticallySelfDual_iff`,
  `PaperLib.Matroid.isIdenticallySelfDual_iff_forall_isCircuit_iff_isCocircuit`,
  `PaperLib.Matroid.IsIdenticallySelfDual.two_mul_rank_eq_ncard_ground`: identically self-dual
  matroids, circuit–cocircuit coincidence, and the half-ground-cardinality rank identity.
- `PaperLib.Matroid.circuitCocircuitInterSizes`,
  `PaperLib.Matroid.mem_circuitCocircuitInterSizes_iff_of_finitary`,
  `PaperLib.Matroid.one_notMem_circuitCocircuitInterSizes`,
  `PaperLib.Matroid.isBinary_iff_forall_mem_circuitCocircuitInterSizes_even`,
  `PaperLib.Matroid.HasCircuitCocircuitStepTwo`: circuit–cocircuit intersection sizes, exclusion
  of `1`, binary parity characterization, and step-two intersection reduction.
- `PaperLib.Matroid.binaryIncidence`, `PaperLib.Matroid.circuitSpace`,
  `PaperLib.Matroid.cocircuitSpace`: `ZMod 2` incidence vectors and binary circuit and cocircuit
  subspaces of a matroid.
- `PaperLib.Matrix.colMatroid_rank_eq_rank`,
  `PaperLib.Matrix.colMatroid_rank_eq_finrank_generatedBy`,
  `PaperLib.Matrix.colMatroid_indep_iff_forall_checkedBy`,
  `PaperLib.Matrix.colMatroid_coindep_iff_forall_generatedBy`,
  `PaperLib.Matrix.colMatroid_isCircuit_iff_minimal_support_euclideanDual`,
  `PaperLib.Matrix.colMatroid_isCocircuit_iff_minimal_support_generatedBy`,
  `PaperLib.Matrix.colMatroid_dual_eq_of_generatedBy_eq_euclideanDual`: primal and dual support
  characterizations of column matroids and dual column matroids over any field.
- `PaperLib.Matrix.colMatroid_cocircuitSpace_eq_generatedBy`,
  `PaperLib.Matrix.colMatroid_circuitSpace_eq_euclideanDual`,
  `PaperLib.Matrix.colMatroid_circuitSpace_eq_checkedBy`,
  `PaperLib.Matrix.colMatroid_isIdenticallySelfDual_iff_isSelfDual`,
  `PaperLib.Matrix.repPairMatrix`: binary code-space identifications over `ZMod 2` and
  positive/negative self-duality benchmarks.
-/

public section

open Set Function Submodule

/-! ### 1. Identically Self-Dual Matroids, Circuit–Cocircuit Intersections, and Binary Spaces -/

namespace PaperLib.Matroid

open _root_.Matroid

section IdenticallySelfDualAndIntersections

variable {α : Type*}

/-- A matroid `M` is *identically self-dual* if its dual `M✶` equals `M` (`M✶ = M`). -/
@[expose] def IsIdenticallySelfDual (M : Matroid α) : Prop := M✶ = M

/-- Definitional unfolding of `PaperLib.Matroid.IsIdenticallySelfDual`. -/
theorem isIdenticallySelfDual_def (M : Matroid α) : IsIdenticallySelfDual M = (M✶ = M) := rfl

/-- `M` is identically self-dual if and only if `M✶ = M`. -/
@[simp, grind =] theorem isIdenticallySelfDual_iff {M : Matroid α} :
    IsIdenticallySelfDual M ↔ M✶ = M := Iff.rfl

/-- An identically self-dual matroid equals its dual `M✶`. -/
theorem IsIdenticallySelfDual.dual_eq {M : Matroid α} (hM : IsIdenticallySelfDual M) : M✶ = M :=
  hM

/-- The dual of an identically self-dual matroid is identically self-dual. -/
theorem IsIdenticallySelfDual.dual {M : Matroid α} (hM : IsIdenticallySelfDual M) :
    IsIdenticallySelfDual M✶ := by
  rw [isIdenticallySelfDual_iff, dual_dual]; exact hM.dual_eq.symm

/-- In an identically self-dual matroid, cocircuits and circuits coincide. -/
theorem IsIdenticallySelfDual.isCocircuit_iff_isCircuit {M : Matroid α} {C : Set α}
    (hM : IsIdenticallySelfDual M) : M.IsCocircuit C ↔ M.IsCircuit C := by
  rw [isCocircuit_def, hM.dual_eq]

/-- A matroid `M` is identically self-dual if and only if its circuits and cocircuits coincide. -/
theorem isIdenticallySelfDual_iff_forall_isCircuit_iff_isCocircuit {M : Matroid α} :
    IsIdenticallySelfDual M ↔ ∀ C : Set α, M.IsCircuit C ↔ M.IsCocircuit C := by
  rw [isIdenticallySelfDual_iff]
  refine ⟨fun h C ↦ by rw [isCocircuit_def, h], fun h ↦ ext_indep rfl fun I hI ↦ ?_⟩
  rw [dual_ground] at hI
  rw [M✶.indep_iff_forall_subset_not_isCircuit hI, M.indep_iff_forall_subset_not_isCircuit hI]
  exact forall₂_congr fun C _ ↦ not_congr (h C).symm

/-- Finite-matroid specialization characterizing identical self-duality by coincidence of circuits
and cocircuits. -/
theorem isIdenticallySelfDual_iff_forall_isCircuit_iff_isCocircuit_of_finite {M : Matroid α}
    [M.Finite] : IsIdenticallySelfDual M ↔ ∀ C : Set α, M.IsCircuit C ↔ M.IsCocircuit C := by
  rw [isIdenticallySelfDual_iff]
  refine ⟨fun h C ↦ by rw [isCocircuit_def, h], fun h ↦ ext_indep rfl fun I hI ↦ ?_⟩
  rw [dual_ground] at hI
  rw [indep_iff_forall_finite_subset_indep, indep_iff_forall_finite_subset_indep]
  refine forall₂_congr fun J hJI ↦ forall_congr' fun _ ↦ ?_
  have hJE : J ⊆ M.E := hJI.trans hI
  rw [M✶.indep_iff_forall_subset_not_isCircuit hJE, M.indep_iff_forall_subset_not_isCircuit hJE]
  exact forall₂_congr fun C _ ↦ not_congr (h C).symm

/-- Every finite identically self-dual matroid `M` satisfies `2 * M.rank = M.E.ncard`. -/
theorem IsIdenticallySelfDual.two_mul_rank_eq_ncard_ground {M : Matroid α} [M.Finite]
    (hM : IsIdenticallySelfDual M) : 2 * M.rank = M.E.ncard := by
  have h := M.dual_rk_add_rank Subset.rfl
  rw [hM.dual_eq, rk_ground, sdiff_self, rk_empty, zero_add, ← two_mul] at h
  exact h

/-- The set of finite cardinalities attained by intersections `C ∩ K` as `C` ranges over circuits
and `K` ranges over cocircuits of `M`, defined via `Set.encard` so infinite intersections are not
mapped to `0`. -/
@[expose] def circuitCocircuitInterSizes (M : Matroid α) : Set ℕ :=
  {s : ℕ | ∃ C K : Set α, M.IsCircuit C ∧ M.IsCocircuit K ∧ (C ∩ K).encard = (s : ℕ∞)}

/-- Definitional unfolding of `PaperLib.Matroid.circuitCocircuitInterSizes`. -/
theorem circuitCocircuitInterSizes_def (M : Matroid α) :
    circuitCocircuitInterSizes M =
      {s : ℕ | ∃ C K : Set α, M.IsCircuit C ∧ M.IsCocircuit K ∧ (C ∩ K).encard = (s : ℕ∞)} := rfl

/-- Membership characterization for `PaperLib.Matroid.circuitCocircuitInterSizes` via
`Set.encard`. -/
theorem mem_circuitCocircuitInterSizes_iff {M : Matroid α} {s : ℕ} :
    s ∈ circuitCocircuitInterSizes M ↔
      ∃ C K : Set α, M.IsCircuit C ∧ M.IsCocircuit K ∧ (C ∩ K).encard = (s : ℕ∞) := Iff.rfl

/-- In any finitary matroid `M`, every circuit `C` is finite, so
`s ∈ circuitCocircuitInterSizes M` is equivalent to
`∃ C K, M.IsCircuit C ∧ M.IsCocircuit K ∧ (C ∩ K).ncard = s`. -/
@[simp, grind =]
theorem mem_circuitCocircuitInterSizes_iff_of_finitary {M : Matroid α} [M.Finitary] {s : ℕ} :
    s ∈ circuitCocircuitInterSizes M ↔
      ∃ C K : Set α, M.IsCircuit C ∧ M.IsCocircuit K ∧ (C ∩ K).ncard = s := by
  rw [mem_circuitCocircuitInterSizes_iff]
  refine exists₂_congr fun C K ↦ and_congr_right fun hC ↦ and_congr_right fun _ ↦ ?_
  rw [← (hC.finite.subset inter_subset_left).cast_ncard_eq, Nat.cast_inj]

/-- Finite-matroid `Set.ncard` membership characterization for
`PaperLib.Matroid.circuitCocircuitInterSizes`. -/
theorem mem_circuitCocircuitInterSizes_iff_of_finite {M : Matroid α} [M.Finite] {s : ℕ} :
    s ∈ circuitCocircuitInterSizes M ↔
      ∃ C K : Set α, M.IsCircuit C ∧ M.IsCocircuit K ∧ (C ∩ K).ncard = s :=
  mem_circuitCocircuitInterSizes_iff_of_finitary

/-- Matroid duality preserves the set of circuit–cocircuit intersection sizes. -/
@[simp] theorem dual_circuitCocircuitInterSizes_eq (M : Matroid α) :
    circuitCocircuitInterSizes M✶ = circuitCocircuitInterSizes M := by
  ext s
  simp only [mem_circuitCocircuitInterSizes_iff, dual_isCocircuit_iff, isCocircuit_def]
  exact ⟨fun ⟨C, K, hC, hK, hs⟩ ↦ ⟨K, C, hK, hC, by rwa [inter_comm]⟩,
    fun ⟨C, K, hC, hK, hs⟩ ↦ ⟨K, C, hK, hC, by rwa [inter_comm]⟩⟩

/-- No circuit and cocircuit of a matroid can intersect in a single element. -/
theorem one_notMem_circuitCocircuitInterSizes (M : Matroid α) :
    1 ∉ circuitCocircuitInterSizes M := by
  rintro ⟨C, K, hC, hK, h1⟩; rw [Nat.cast_one] at h1
  obtain ⟨e, he⟩ := encard_eq_one.mp h1
  exact hC.inter_isCocircuit_ne_singleton hK he

/-- A finite matroid `M` is binary if and only if every element of `circuitCocircuitInterSizes M`
is even. -/
theorem isBinary_iff_forall_mem_circuitCocircuitInterSizes_even {M : Matroid α} [M.Finite] :
    M.IsBinary ↔ ∀ s ∈ circuitCocircuitInterSizes M, Even s := by
  rw [isBinary_iff_forall_isCircuit_isCocircuit_even]
  simp only [mem_circuitCocircuitInterSizes_iff_of_finitary]
  exact ⟨fun h s ⟨C, K, hC, hK, hs⟩ ↦ hs ▸ h hC hK,
    fun h C K hC hK ↦ h (C ∩ K).ncard ⟨C, K, hC, hK, rfl⟩⟩

/-- The *circuit–cocircuit step-two property*: for every `k ≥ 4`, if `M` has a circuit and a
cocircuit meeting in `k` elements, then `M` also has a circuit and a cocircuit meeting in `k - 2`
elements. -/
@[expose] def HasCircuitCocircuitStepTwo (M : Matroid α) : Prop :=
  ∀ k ≥ 4, k ∈ circuitCocircuitInterSizes M → k - 2 ∈ circuitCocircuitInterSizes M

/-- Definitional unfolding of `PaperLib.Matroid.HasCircuitCocircuitStepTwo`. -/
theorem hasCircuitCocircuitStepTwo_def (M : Matroid α) :
    HasCircuitCocircuitStepTwo M =
      (∀ k ≥ 4, k ∈ circuitCocircuitInterSizes M → k - 2 ∈ circuitCocircuitInterSizes M) := rfl

/-- Unfolded characterization of `PaperLib.Matroid.HasCircuitCocircuitStepTwo`. -/
@[grind =] theorem hasCircuitCocircuitStepTwo_iff {M : Matroid α} :
    HasCircuitCocircuitStepTwo M ↔
      ∀ k ≥ 4, k ∈ circuitCocircuitInterSizes M → k - 2 ∈ circuitCocircuitInterSizes M := Iff.rfl

/-- Matroid duality preserves `HasCircuitCocircuitStepTwo`. -/
@[simp, grind =] theorem dual_hasCircuitCocircuitStepTwo_iff {M : Matroid α} :
    HasCircuitCocircuitStepTwo M✶ ↔ HasCircuitCocircuitStepTwo M := by
  simp only [hasCircuitCocircuitStepTwo_iff, dual_circuitCocircuitInterSizes_eq]

end IdenticallySelfDualAndIntersections

/-! ### 2. Binary Incidence Vectors and Circuit / Cocircuit Spaces over `ZMod 2` -/

section BinarySpaces

variable {α : Type*}

private lemma zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (hx rfl).elim
  · rfl

/-- The `ZMod 2`-valued characteristic (incidence) vector of a subset `X : Set α`. -/
@[expose] noncomputable def binaryIncidence (X : Set α) : α → ZMod 2 := by
  classical exact fun a ↦ if a ∈ X then 1 else 0

/-- Definitional unfolding of `PaperLib.Matroid.binaryIncidence`. -/
theorem binaryIncidence_def (X : Set α) :
    binaryIncidence X = fun a ↦ @ite _ (a ∈ X) (Classical.propDecidable _) 1 0 := rfl

/-- `binaryIncidence X` evaluates to `1` on elements of `X`. -/
@[simp, grind =] theorem binaryIncidence_of_mem {X : Set α} {a : α} (ha : a ∈ X) :
    binaryIncidence X a = 1 := by simp [binaryIncidence_def, ha]

/-- `binaryIncidence X` evaluates to `0` outside `X`. -/
@[simp, grind =] theorem binaryIncidence_of_notMem {X : Set α} {a : α} (ha : a ∉ X) :
    binaryIncidence X a = 0 := by simp [binaryIncidence_def, ha]

/-- The support of `binaryIncidence X` is `X`. -/
@[simp] theorem support_binaryIncidence (X : Set α) : Function.support (binaryIncidence X) = X := by
  ext a; by_cases ha : a ∈ X <;> simp [ha]

/-- Every `ZMod 2`-word `u : α → ZMod 2` is the incidence vector of its support. -/
@[simp] theorem binaryIncidence_support (u : α → ZMod 2) :
    binaryIncidence (Function.support u) = u := by
  ext a; by_cases ha : u a = 0
  · simp [Function.mem_support, ha]
  · simp [Function.mem_support, zmod_two_eq_one_of_ne_zero ha]

/-- The incidence vector of the empty set is `0`. -/
@[simp] theorem binaryIncidence_empty : binaryIncidence (∅ : Set α) = 0 := by ext a; simp

/-- The incidence vector of `Set.univ` is the all-ones vector `1`. -/
@[simp] theorem binaryIncidence_univ : binaryIncidence (Set.univ : Set α) = 1 := by ext a; simp

/-- The incidence vector of `symmDiff X Y` is `binaryIncidence X + binaryIncidence Y`. -/
@[simp] theorem binaryIncidence_symmDiff (X Y : Set α) :
    binaryIncidence (symmDiff X Y) = binaryIncidence X + binaryIncidence Y := by
  ext a; have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  by_cases hX : a ∈ X <;> by_cases hY : a ∈ Y <;> simp [Set.mem_symmDiff, hX, hY, h11]

/-- Over `ZMod 2`, `Function.support (u + v)` is the symmetric difference of supports. -/
@[simp] theorem support_add_zmod_two (u v : α → ZMod 2) :
    Function.support (u + v) = symmDiff (Function.support u) (Function.support v) := by
  rw [← support_binaryIncidence (symmDiff _ _), binaryIncidence_symmDiff,
    binaryIncidence_support, binaryIncidence_support]

/-- On a finite coordinate type `α`, `hammingNorm (binaryIncidence X)` equals `X.ncard`. -/
theorem hammingNorm_binaryIncidence [Fintype α] (X : Set α) :
    hammingNorm (binaryIncidence X) = X.ncard := by
  classical
  rw [hammingNorm, Set.ncard_eq_toFinset_card']; congr 1; ext a; by_cases ha : a ∈ X <;> simp [ha]

/-- On a finite coordinate type `α`, `(Function.support u).ncard` equals `hammingNorm u`. -/
theorem support_ncard_eq_hammingNorm [Fintype α] (u : α → ZMod 2) :
    (Function.support u).ncard = hammingNorm u := by
  rw [← hammingNorm_binaryIncidence, binaryIncidence_support]

/-- On a finite coordinate type `α`, the standard dot product of `binaryIncidence X` and
`binaryIncidence Y` equals `((X ∩ Y).ncard : ZMod 2)`. -/
theorem dotProduct_binaryIncidence [Fintype α] (X Y : Set α) :
    binaryIncidence X ⬝ᵥ binaryIncidence Y = ((X ∩ Y).ncard : ZMod 2) := by
  classical
  rw [TauCeti.dotProduct_eq_card_support_inter, Set.ncard_eq_toFinset_card']
  congr 2; ext a; by_cases hX : a ∈ X <;> by_cases hY : a ∈ Y <;> simp [hX, hY]

/-- The *binary circuit space* of `M`, spanned over `ZMod 2` by circuit incidence vectors. -/
@[expose] noncomputable def circuitSpace (M : Matroid α) : Submodule (ZMod 2) (α → ZMod 2) :=
  Submodule.span (ZMod 2) (binaryIncidence '' {C : Set α | M.IsCircuit C})

/-- The *binary cocircuit space* of `M`, spanned over `ZMod 2` by cocircuit incidence vectors. -/
@[expose] noncomputable def cocircuitSpace (M : Matroid α) : Submodule (ZMod 2) (α → ZMod 2) :=
  Submodule.span (ZMod 2) (binaryIncidence '' {K : Set α | M.IsCocircuit K})

/-- Definitional unfolding of `PaperLib.Matroid.circuitSpace`. -/
theorem circuitSpace_def (M : Matroid α) :
    circuitSpace M = Submodule.span (ZMod 2) (binaryIncidence '' {C : Set α | M.IsCircuit C}) :=
  rfl

/-- Definitional unfolding of `PaperLib.Matroid.cocircuitSpace`. -/
theorem cocircuitSpace_def (M : Matroid α) :
    cocircuitSpace M =
      Submodule.span (ZMod 2) (binaryIncidence '' {K : Set α | M.IsCocircuit K}) := rfl

/-- The incidence vector of every circuit of `M` belongs to `circuitSpace M`. -/
theorem binaryIncidence_mem_circuitSpace {M : Matroid α} {C : Set α} (hC : M.IsCircuit C) :
    binaryIncidence C ∈ circuitSpace M := Submodule.subset_span ⟨C, hC, rfl⟩

/-- The incidence vector of every cocircuit of `M` belongs to `cocircuitSpace M`. -/
theorem binaryIncidence_mem_cocircuitSpace {M : Matroid α} {K : Set α} (hK : M.IsCocircuit K) :
    binaryIncidence K ∈ cocircuitSpace M := Submodule.subset_span ⟨K, hK, rfl⟩

/-- The circuit space of `M✶` is the cocircuit space of `M`. -/
@[simp] theorem dual_circuitSpace (M : Matroid α) : circuitSpace M✶ = cocircuitSpace M := rfl

/-- The cocircuit space of `M✶` is the circuit space of `M`. -/
@[simp] theorem dual_cocircuitSpace (M : Matroid α) : cocircuitSpace M✶ = circuitSpace M := by
  simp only [cocircuitSpace_def, circuitSpace_def, dual_isCocircuit_iff]

end BinarySpaces

end PaperLib.Matroid

/-! ### 3. Linear-Code Column Matroids, Dual Supports, and Binary Code Spaces -/

namespace PaperLib.Matrix

open _root_.Matrix

private lemma minimal_dep_iff_minimal_support {α R : Type*} [Zero R] {M : Matroid α}
    {W : Set (α → R)}
    (hdep : ∀ D : Set α, M.Dep D ↔ ∃ x ∈ W, x ≠ 0 ∧ Function.support x ⊆ D) {C : Set α} :
    Minimal M.Dep C ↔
      Minimal (fun S : Set α ↦ S.Nonempty ∧ ∃ x ∈ W, Function.support x = S) C := by
  have himp {S : Set α} (hS : S.Nonempty ∧ ∃ x ∈ W, Function.support x = S) : M.Dep S := by
    obtain ⟨hSne, x, hxW, hsupp⟩ := hS
    refine (hdep S).mpr ⟨x, hxW, ?_, hsupp.le⟩
    rintro rfl; exact hSne.ne_empty (hsupp.symm.trans Function.support_zero)
  refine ⟨fun hC ↦ ⟨?_, fun S hS hSC ↦ hC.le_of_le (himp hS) hSC⟩,
    fun hC ↦ ⟨himp hC.prop, fun S hS hSC ↦ ?_⟩⟩
  · obtain ⟨x, hxW, hx0, hsupp⟩ := (hdep C).mp hC.prop
    have hsub : Function.support x = C :=
      hsupp.antisymm (hC.le_of_le (himp ⟨Function.support_nonempty_iff.mpr hx0, x, hxW, rfl⟩) hsupp)
    exact ⟨hsub ▸ Function.support_nonempty_iff.mpr hx0, x, hxW, hsub⟩
  · obtain ⟨x, hxW, hx0, hsupp⟩ := (hdep S).mp hS
    exact (hC.le_of_le ⟨Function.support_nonempty_iff.mpr hx0, x, hxW, rfl⟩
      (hsupp.trans hSC)).trans hsupp

section ColMatroidCheckedBy

variable {F m ι : Type*} [Field F] [Fintype ι]

/-- Over a field `F`, `G.colMatroid.rank` of any finite-column matrix `G` equals `G.rank`. -/
theorem colMatroid_rank_eq_rank (G : Matrix m ι F) : G.colMatroid.rank = G.rank := by
  have himg : (fun j i ↦ G i j) '' (Set.univ : Set ι) = Set.range G.col := by
    rw [Set.image_univ]; rfl
  have : Module.Finite F ↥(Submodule.span F ((fun j i ↦ G i j) '' (Set.univ : Set ι))) := by
    rw [himg]; exact Module.Finite.span_of_finite F (Set.finite_range G.col)
  rw [colMatroid_def, Matroid.vectorMatroid_rank_eq_finrank, himg, G.rank_eq_finrank_span_cols]

/-- A column subset `I ⊆ ι` is independent in `G.colMatroid` if and only if no nonzero word checked
by `G` (`G *ᵥ x = 0`) has support contained in `I`. -/
theorem colMatroid_indep_iff_forall_checkedBy (G : Matrix m ι F) {I : Set ι} :
    G.colMatroid.Indep I ↔ ∀ x ∈ G.checkedBy, Function.support x ⊆ I → x = 0 := by
  classical
  let _ : Fintype I := Set.Finite.fintype (Set.toFinite I)
  have hmulVec {x : ι → F} (hsupp : Function.support x ⊆ I) (i : m) :
      (G *ᵥ x) i = ∑ j : I, x j.1 * G i j.1 := by
    simp only [_root_.Matrix.mulVec, dotProduct]
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι)) (p := (· ∈ I))]
    have hout : ∑ j ∈ Finset.univ.filter (· ∉ I), G i j * x j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hj0 : x j = 0 := by
          by_contra hne; exact (Finset.mem_filter.mp hj).2 (hsupp (Function.mem_support.mpr hne))
        rw [hj0, mul_zero]
    rw [hout, add_zero]
    exact Finset.sum_bij (fun j hj ↦ (⟨j, (Finset.mem_filter.mp hj).2⟩ : I))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
      (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun _ _ ↦ mul_comm _ _)
  rw [colMatroid_indep_iff, Fintype.linearIndependent_iff]
  constructor
  · intro hli x hx hsupp
    rw [_root_.Matrix.mem_checkedBy_iff] at hx
    have hsum : ∑ j : I, x j.1 • (fun i ↦ G i j.1) = 0 := by
      ext i; simpa [Finset.sum_apply, ← hmulVec hsupp i] using congr_fun hx i
    have hinI := hli (fun j : I ↦ x j.1) hsum
    ext j
    by_cases hjI : j ∈ I
    · exact hinI ⟨j, hjI⟩
    · by_contra hne; exact hjI (hsupp (Function.mem_support.mpr hne))
  · intro h g hg
    let x : ι → F := fun j ↦ if hj : j ∈ I then g ⟨j, hj⟩ else 0
    have hsupp : Function.support x ⊆ I := fun j hj ↦ by
      by_contra hjI; exact Function.mem_support.mp hj (by simp [x, hjI])
    have hxchk : x ∈ G.checkedBy := by
      rw [_root_.Matrix.mem_checkedBy_iff]; ext i
      simpa [hmulVec hsupp i, x, Finset.sum_apply] using congr_fun hg i
    intro j
    simpa [x, j.2] using congr_fun (h x hxchk hsupp) j.1

end ColMatroidCheckedBy

section ColMatroidGeneratedBy

variable {F m k ι : Type*} [Field F] [Fintype m] [Fintype k]

/-- The rank of `G.colMatroid` equals the `F`-dimension of `G.generatedBy`. -/
theorem colMatroid_rank_eq_finrank_generatedBy [Finite ι] (G : Matrix m ι F) :
    G.colMatroid.rank = Module.finrank F G.generatedBy := by
  cases nonempty_fintype ι
  rw [colMatroid_rank_eq_rank, _root_.Matrix.finrank_generatedBy]

/-- A column subset `J ⊆ ι` is coindependent in `G.colMatroid` if and only if no nonzero codeword
in `G.generatedBy` has support contained in `J`. -/
theorem colMatroid_coindep_iff_forall_generatedBy (G : Matrix m ι F) {J : Set ι} :
    G.colMatroid.Coindep J ↔ ∀ u ∈ G.generatedBy, Function.support u ⊆ J → u = 0 := by
  rw [G.colMatroid.coindep_iff_closure_compl_eq_ground (Set.subset_univ J), colMatroid_ground,
    ← Set.compl_eq_univ_sdiff, Set.eq_univ_iff_forall]
  simp_rw [colMatroid_def, Matroid.mem_vectorMatroid_closure_iff, Set.mem_univ, true_and,
    Set.inter_univ]
  let W : Submodule F (m → F) := Submodule.span F ((fun j i ↦ G i j) '' Jᶜ)
  change (∀ j : ι, (fun i ↦ G i j) ∈ W) ↔ _
  constructor
  · intro hspan u hu hsupp
    obtain ⟨a, rfl⟩ := _root_.Matrix.mem_generatedBy_iff.mp hu
    let φ : (m → F) →ₗ[F] F :=
      { toFun := fun w ↦ a ⬝ᵥ w
        map_add' := dotProduct_add a
        map_smul' := fun c w ↦ by simp [dotProduct_smul] }
    have hker : W ≤ LinearMap.ker φ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hjJ, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change (a ᵥ* G) j = 0
      by_contra hne; exact hjJ (hsupp (Function.mem_support.mpr hne))
    ext j; exact LinearMap.mem_ker.mp (hker (hspan j))
  · intro h j₀
    by_contra hj₀
    obtain ⟨φ, hφ_ne, hφW⟩ := W.exists_dual_map_eq_bot_of_notMem hj₀ inferInstance
    classical
    let a : m → F := fun i ↦ φ (Pi.single i 1)
    have hφ_eq (w : m → F) : a ⬝ᵥ w = φ w := by
      have hw : w = ∑ i : m, w i • Pi.single i 1 := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hw]
      rw [map_sum]; simp only [dotProduct, a, map_smul, smul_eq_mul, mul_comm]
    let u : ι → F := a ᵥ* G
    have hu_mem : u ∈ G.generatedBy := _root_.Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩
    have hu_supp : Function.support u ⊆ J := fun j hj ↦ by
      by_contra hjJ
      have hjW : (fun i ↦ G i j) ∈ W := Submodule.subset_span ⟨j, hjJ, rfl⟩
      have hφ0 : φ (fun i ↦ G i j) = 0 :=
        (Submodule.mem_bot F).mp (hφW ▸ Submodule.mem_map_of_mem hjW)
      exact Function.mem_support.mp hj ((hφ_eq (fun i ↦ G i j)).trans hφ0)
    exact hφ_ne ((hφ_eq (fun i ↦ G i j₀)).symm.trans (congr_fun (h u hu_mem hu_supp) j₀))

/-- A column subset `D ⊆ ι` is dependent in `(G.colMatroid)✶` if and only if some nonzero codeword
in `G.generatedBy` has support contained in `D`. -/
theorem colMatroid_dual_dep_iff_exists_generatedBy (G : Matrix m ι F) {D : Set ι} :
    (G.colMatroid)✶.Dep D ↔ ∃ u ∈ G.generatedBy, u ≠ 0 ∧ Function.support u ⊆ D := by
  rw [Matroid.dep_iff, Matroid.dual_ground, colMatroid_ground, and_iff_left (Set.subset_univ D),
    ← Matroid.coindep_def, colMatroid_coindep_iff_forall_generatedBy]
  push Not; simp only [and_comm]

/-- The cocircuits of `G.colMatroid` are precisely the inclusion-minimal nonempty supports of
codewords in `G.generatedBy`. -/
theorem colMatroid_isCocircuit_iff_minimal_support_generatedBy (G : Matrix m ι F) {K : Set ι} :
    G.colMatroid.IsCocircuit K ↔
      Minimal (fun S : Set ι ↦ S.Nonempty ∧ ∃ u ∈ G.generatedBy, Function.support u = S) K := by
  rw [Matroid.isCocircuit_def, Matroid.isCircuit_def]
  exact minimal_dep_iff_minimal_support fun D ↦ colMatroid_dual_dep_iff_exists_generatedBy G

/-- Two matrices generating the same linear code have identical column matroids. -/
theorem colMatroid_eq_of_generatedBy_eq {G₁ : Matrix m ι F} {G₂ : Matrix k ι F}
    (h : G₁.generatedBy = G₂.generatedBy) : G₁.colMatroid = G₂.colMatroid := by
  refine Matroid.dual_inj.mp (Matroid.ext_indep rfl fun J _ ↦ ?_)
  rw [← Matroid.coindep_def, ← Matroid.coindep_def,
    colMatroid_coindep_iff_forall_generatedBy, colMatroid_coindep_iff_forall_generatedBy, h]

end ColMatroidGeneratedBy

section ColMatroidEuclideanDual

variable {F m k ι : Type*} [Field F] [Fintype m] [Fintype k] [Fintype ι]

/-- A column subset `I ⊆ ι` is independent in `G.colMatroid` if and only if no nonzero word in the
Euclidean dual `G.generatedBy.euclideanDual` has support contained in `I`. -/
theorem colMatroid_indep_iff_forall_euclideanDual (G : Matrix m ι F) {I : Set ι} :
    G.colMatroid.Indep I ↔ ∀ x ∈ G.generatedBy.euclideanDual, Function.support x ⊆ I → x = 0 := by
  rw [colMatroid_indep_iff_forall_checkedBy, _root_.Matrix.checkedBy_eq_euclideanDual_generatedBy]

/-- A column subset `D ⊆ ι` is dependent in `G.colMatroid` if and only if some nonzero word in
`G.generatedBy.euclideanDual` has support contained in `D`. -/
theorem colMatroid_dep_iff_exists_euclideanDual (G : Matrix m ι F) {D : Set ι} :
    G.colMatroid.Dep D ↔ ∃ x ∈ G.generatedBy.euclideanDual, x ≠ 0 ∧ Function.support x ⊆ D := by
  rw [Matroid.dep_iff, colMatroid_ground, and_iff_left (Set.subset_univ D),
    colMatroid_indep_iff_forall_euclideanDual]
  push Not; simp only [and_comm]

/-- The circuits of `G.colMatroid` are precisely the inclusion-minimal nonempty supports of words
in the Euclidean dual code `G.generatedBy.euclideanDual`. -/
theorem colMatroid_isCircuit_iff_minimal_support_euclideanDual (G : Matrix m ι F) {C : Set ι} :
    G.colMatroid.IsCircuit C ↔
      Minimal
        (fun S : Set ι ↦ S.Nonempty ∧ ∃ x ∈ G.generatedBy.euclideanDual, Function.support x = S)
        C := by
  rw [Matroid.isCircuit_def]
  exact minimal_dep_iff_minimal_support fun D ↦ colMatroid_dep_iff_exists_euclideanDual G

/-- If `H` generates `G.generatedBy.euclideanDual`, then `(G.colMatroid)✶ = H.colMatroid`. -/
theorem colMatroid_dual_eq_of_generatedBy_eq_euclideanDual {G : Matrix m ι F} {H : Matrix k ι F}
    (h : H.generatedBy = G.generatedBy.euclideanDual) : (G.colMatroid)✶ = H.colMatroid := by
  refine Matroid.ext_indep rfl fun I _ ↦ ?_
  rw [← Matroid.coindep_def, colMatroid_coindep_iff_forall_generatedBy,
    colMatroid_indep_iff_forall_euclideanDual, h, Submodule.euclideanDual_euclideanDual]

/-- Every generator matrix of a Euclidean self-dual linear code has an identically self-dual column
matroid. -/
theorem colMatroid_isIdenticallySelfDual_of_isSelfDual {G : Matrix m ι F}
    (hG : G.generatedBy.IsSelfDual) : PaperLib.Matroid.IsIdenticallySelfDual G.colMatroid := by
  rw [PaperLib.Matroid.isIdenticallySelfDual_iff]
  exact colMatroid_dual_eq_of_generatedBy_eq_euclideanDual (Submodule.isSelfDual_iff.mp hG)

end ColMatroidEuclideanDual

/-! ### 4. Binary Circuit and Cocircuit Spaces of Column Matroids -/

section BinaryColMatroid

/-- Over `ZMod 2`, the cocircuit space of `G.colMatroid` coincides with `G.generatedBy`. -/
theorem colMatroid_cocircuitSpace_eq_generatedBy {m ι : Type*} [Fintype m] [Finite ι]
    (G : Matrix m ι (ZMod 2)) : PaperLib.Matroid.cocircuitSpace G.colMatroid = G.generatedBy := by
  cases nonempty_fintype ι
  have hle : PaperLib.Matroid.cocircuitSpace G.colMatroid ≤ G.generatedBy := by
    rw [PaperLib.Matroid.cocircuitSpace_def, Submodule.span_le]
    rintro _ ⟨K, hK, rfl⟩
    obtain ⟨⟨_, u, hu, rfl⟩, -⟩ :=
      (colMatroid_isCocircuit_iff_minimal_support_generatedBy G (K := K)).mp hK
    rw [SetLike.mem_coe, PaperLib.Matroid.binaryIncidence_support]; exact hu
  refine le_antisymm hle ?_
  suffices hstrong : ∀ n : ℕ, ∀ u ∈ G.generatedBy, hammingNorm u = n →
      u ∈ PaperLib.Matroid.cocircuitSpace G.colMatroid from
    fun u hu ↦ hstrong (hammingNorm u) u hu rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu hn
    by_cases hu0 : u = 0
    · subst hu0; exact Submodule.zero_mem _
    · have hdep : (G.colMatroid)✶.Dep (Function.support u) :=
        (colMatroid_dual_dep_iff_exists_generatedBy G).mpr ⟨u, hu, hu0, Subset.rfl⟩
      obtain ⟨K, hKu, hK⟩ := hdep.exists_isCircuit_subset
      obtain ⟨e₀, he₀K⟩ := hK.nonempty
      let v : ι → ZMod 2 := PaperLib.Matroid.binaryIncidence K
      have hv_cocirc : v ∈ PaperLib.Matroid.cocircuitSpace G.colMatroid :=
        PaperLib.Matroid.binaryIncidence_mem_cocircuitSpace hK
      have hsupp_add : Function.support (u + v) = Function.support u \ K := by
        rw [PaperLib.Matroid.support_add_zmod_two, PaperLib.Matroid.support_binaryIncidence]; ext a
        by_cases haK : a ∈ K
        · simp [Set.mem_symmDiff, haK, Function.mem_support.mp (hKu haK)]
        · simp [Set.mem_symmDiff, haK]
      have hlt : hammingNorm (u + v) < n := by
        rw [← hn, ← PaperLib.Matroid.support_ncard_eq_hammingNorm,
          ← PaperLib.Matroid.support_ncard_eq_hammingNorm, hsupp_add]
        exact Set.ncard_lt_ncard ⟨sdiff_subset, fun hsub ↦ (hsub (hKu he₀K)).2 he₀K⟩
          (Set.toFinite _)
      have huv_mem : u + v ∈ PaperLib.Matroid.cocircuitSpace G.colMatroid :=
        ih (hammingNorm (u + v)) hlt (u + v) (Submodule.add_mem _ hu (hle hv_cocirc)) rfl
      have huv_eq : (u + v) + v = u := by
        ext a; simp only [Pi.add_apply, add_assoc]
        have hvv : v a + v a = 0 := by generalize v a = x; fin_cases x <;> rfl
        rw [hvv, add_zero]
      exact huv_eq ▸ Submodule.add_mem _ huv_mem hv_cocirc

/-- Over `ZMod 2`, `PaperLib.Matroid.circuitSpace G.colMatroid` coincides with
`G.generatedBy.euclideanDual`. -/
theorem colMatroid_circuitSpace_eq_euclideanDual {m ι : Type*} [Fintype m] [Fintype ι]
    (G : Matrix m ι (ZMod 2)) :
    PaperLib.Matroid.circuitSpace G.colMatroid = G.generatedBy.euclideanDual := by
  obtain ⟨H, hH, -⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix G.generatedBy.euclideanDual
  have hHgen : H.generatedBy = G.generatedBy.euclideanDual :=
    (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hH
  rw [← PaperLib.Matroid.dual_cocircuitSpace,
    colMatroid_dual_eq_of_generatedBy_eq_euclideanDual hHgen,
    colMatroid_cocircuitSpace_eq_generatedBy, hHgen]

/-- Over `ZMod 2`, `PaperLib.Matroid.circuitSpace G.colMatroid` coincides with `G.checkedBy`. -/
theorem colMatroid_circuitSpace_eq_checkedBy {m ι : Type*} [Fintype ι]
    (G : Matrix m ι (ZMod 2)) : PaperLib.Matroid.circuitSpace G.colMatroid = G.checkedBy := by
  obtain ⟨H, hH, -⟩ := TauCeti.LinearCode.exists_isParityCheckMatrix G.checkedBy
  have hHchk : H.checkedBy = G.checkedBy :=
    (TauCeti.LinearCode.isParityCheckMatrix_def _ _).mp hH
  have hcol : G.colMatroid = H.colMatroid := by
    refine Matroid.ext_indep rfl fun I _ ↦ ?_
    rw [colMatroid_indep_iff_forall_checkedBy, colMatroid_indep_iff_forall_checkedBy, hHchk]
  rw [hcol, colMatroid_circuitSpace_eq_euclideanDual,
    ← _root_.Matrix.checkedBy_eq_euclideanDual_generatedBy, hHchk]

/-- Over `ZMod 2`, `G.colMatroid` is identically self-dual if and only if `G.generatedBy` is
Euclidean self-dual. -/
theorem colMatroid_isIdenticallySelfDual_iff_isSelfDual {m ι : Type*} [Fintype m] [Fintype ι]
    (G : Matrix m ι (ZMod 2)) :
    PaperLib.Matroid.IsIdenticallySelfDual G.colMatroid ↔ G.generatedBy.IsSelfDual := by
  refine ⟨fun hM ↦ Submodule.isSelfDual_iff.mpr ?_, colMatroid_isIdenticallySelfDual_of_isSelfDual⟩
  conv_lhs =>
    rw [← colMatroid_cocircuitSpace_eq_generatedBy, ← PaperLib.Matroid.dual_circuitSpace,
      hM.dual_eq, colMatroid_circuitSpace_eq_euclideanDual]

end BinaryColMatroid

/-! ### 5. Positive and Negative Self-Dual Benchmarks -/

section Benchmarks

/-- The `2 × 4` binary generator matrix with rows `(1, 1, 0, 0)` and `(0, 0, 1, 1)`, presenting
the direct sum of two length-`2` binary repetition codes. -/
@[expose] def repPairMatrix : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  _root_.Matrix.of fun i j ↦ match i, j with | 0, 0 | 0, 1 | 1, 2 | 1, 3 => 1 | _, _ => 0

/-- Definitional unfolding of `PaperLib.Matrix.repPairMatrix`. -/
theorem repPairMatrix_def :
    repPairMatrix = _root_.Matrix.of fun (i : Fin 2) (j : Fin 4) ↦
      match i, j with | 0, 0 | 0, 1 | 1, 2 | 1, 3 => (1 : ZMod 2) | _, _ => 0 := rfl

/-- The binary linear code generated by `repPairMatrix` is Euclidean self-dual. -/
theorem repPairMatrix_generatedBy_isSelfDual : repPairMatrix.generatedBy.IsSelfDual := by
  have hgram : repPairMatrix * repPairMatrix.transpose = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hli : LinearIndependent (ZMod 2) repPairMatrix.row := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    fin_cases i
    · simpa [repPairMatrix, _root_.Matrix.row, Fin.sum_univ_two] using congr_fun hg 0
    · simpa [repPairMatrix, _root_.Matrix.row, Fin.sum_univ_two] using congr_fun hg 2
  refine _root_.Matrix.generatedBy_isSelfDual_of_mul_transpose_eq_zero_and_card_le
    repPairMatrix hgram ?_
  rw [hli.rank_matrix, Fintype.card_fin, Fintype.card_fin]

/-- The column matroid of `repPairMatrix` is identically self-dual. -/
theorem repPairMatrix_colMatroid_isIdenticallySelfDual :
    PaperLib.Matroid.IsIdenticallySelfDual repPairMatrix.colMatroid :=
  colMatroid_isIdenticallySelfDual_of_isSelfDual repPairMatrix_generatedBy_isSelfDual

private lemma repPairMatrix_colMatroid_isCircuit_iff {C : Set (Fin 4)} :
    repPairMatrix.colMatroid.IsCircuit C ↔ C = {0, 1} ∨ C = {2, 3} := by
  rw [colMatroid_isCircuit_iff_minimal_support_euclideanDual,
    repPairMatrix_generatedBy_isSelfDual.euclideanDual_eq]
  have hmem (x : Fin 4 → ZMod 2) : x ∈ repPairMatrix.generatedBy ↔ x 0 = x 1 ∧ x 2 = x 3 := by
    rw [_root_.Matrix.mem_generatedBy_iff]
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨h01, h23⟩ ↦ ⟨![x 0, x 2], ?_⟩⟩
    · subst ha; simp [repPairMatrix, _root_.Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    · ext j; fin_cases j <;> simp [repPairMatrix, _root_.Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, h01, h23]
  have hprop (S : Set (Fin 4)) :
      (S.Nonempty ∧ ∃ x ∈ repPairMatrix.generatedBy, Function.support x = S) ↔
        S = {0, 1} ∨ S = {2, 3} ∨ S = Set.univ := by
    constructor
    · rintro ⟨hSne, x, hx, rfl⟩; obtain ⟨h01, h23⟩ := (hmem x).mp hx
      by_cases hx0 : x 0 = 0 <;> by_cases hx2 : x 2 = 0
      · exact (hSne.ne_empty (by ext j; fin_cases j <;> simp [hx0, hx2, ← h01, ← h23])).elim
      · exact Or.inr (Or.inl (by ext j; fin_cases j <;> simp [hx0, hx2, ← h01, ← h23]))
      · exact Or.inl (by ext j; fin_cases j <;> simp [hx0, hx2, ← h01, ← h23])
      · exact Or.inr (Or.inr (by ext j; fin_cases j <;> simp [hx0, hx2, ← h01, ← h23]))
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨0, by simp⟩, ![1, 1, 0, 0], (hmem _).mpr ⟨rfl, rfl⟩,
          by ext j; fin_cases j <;> simp⟩
      · exact ⟨⟨2, by simp⟩, ![0, 0, 1, 1], (hmem _).mpr ⟨rfl, rfl⟩,
          by ext j; fin_cases j <;> simp⟩
      · exact ⟨⟨0, mem_univ 0⟩, ![1, 1, 1, 1], (hmem _).mpr ⟨rfl, rfl⟩,
          by ext j; fin_cases j <;> simp⟩
  simp_rw [minimal_iff, hprop]
  have hnot2 : (2 : Fin 4) ∉ ({0, 1} : Set (Fin 4)) := by simp
  have hnot0 : (0 : Fin 4) ∉ ({2, 3} : Set (Fin 4)) := by simp
  refine ⟨fun ⟨hC, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hC with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hnot2 (hmin (Or.inl rfl) (Set.subset_univ _) ▸ mem_univ 2)).elim
  · rcases h with rfl | rfl
    · refine ⟨Or.inl rfl, fun S hS hsub ↦ ?_⟩
      rcases hS with rfl | rfl | rfl
      · rfl
      · exact (hnot2 (hsub (by simp))).elim
      · exact (hnot2 (hsub (mem_univ 2))).elim
    · refine ⟨Or.inr (Or.inl rfl), fun S hS hsub ↦ ?_⟩
      rcases hS with rfl | rfl | rfl
      · exact (hnot0 (hsub (by simp))).elim
      · rfl
      · exact (hnot0 (hsub (mem_univ 0))).elim

/-- The circuit–cocircuit intersection sizes of `repPairMatrix.colMatroid` are `{0, 2}`. -/
theorem repPairMatrix_colMatroid_circuitCocircuitInterSizes :
    PaperLib.Matroid.circuitCocircuitInterSizes repPairMatrix.colMatroid = {0, 2} := by
  have hsd := repPairMatrix_colMatroid_isIdenticallySelfDual
  ext s
  rw [PaperLib.Matroid.mem_circuitCocircuitInterSizes_iff_of_finitary]
  simp_rw [hsd.isCocircuit_iff_isCircuit, repPairMatrix_colMatroid_isCircuit_iff]
  have hdisj : ({0, 1} : Set (Fin 4)) ∩ {2, 3} = ∅ := by ext j; fin_cases j <;> simp
  have hdisj' : ({2, 3} : Set (Fin 4)) ∩ {0, 1} = ∅ := by rw [Set.inter_comm, hdisj]
  have hcard01 : ({0, 1} : Set (Fin 4)).ncard = 2 := Set.ncard_pair (by decide)
  have hcard23 : ({2, 3} : Set (Fin 4)).ncard = 2 := Set.ncard_pair (by decide)
  constructor
  · rintro ⟨C, K, rfl | rfl, rfl | rfl, rfl⟩ <;> simp [hcard01, hcard23, hdisj, hdisj']
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨{0, 1}, {2, 3}, Or.inl rfl, Or.inr rfl, by simp [hdisj]⟩
    · exact ⟨{0, 1}, {0, 1}, Or.inl rfl, Or.inl rfl, by simp [hcard01]⟩

/-- The column matroid of `repPairMatrix` satisfies `HasCircuitCocircuitStepTwo`. -/
theorem repPairMatrix_colMatroid_hasCircuitCocircuitStepTwo :
    PaperLib.Matroid.HasCircuitCocircuitStepTwo repPairMatrix.colMatroid := by
  rw [PaperLib.Matroid.hasCircuitCocircuitStepTwo_iff,
    repPairMatrix_colMatroid_circuitCocircuitInterSizes]
  rintro k hk4 (rfl | rfl) <;> omega

/-- Negative witness: the column matroid of the `2 × 2` identity matrix over `ZMod 2` is not
identically self-dual. -/
theorem not_isIdenticallySelfDual_colMatroid_one :
    ¬ PaperLib.Matroid.IsIdenticallySelfDual (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).colMatroid := by
  intro hsd
  have h2 := hsd.two_mul_rank_eq_ncard_ground
  rw [colMatroid_rank_eq_rank, _root_.Matrix.rank_one, colMatroid_ground,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h2
  omega

end Benchmarks

end PaperLib.Matrix
