/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.RootSystem.WeightLattice
public import TauCeti.LinearAlgebra.RootSystem.DominantCone
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.SimpleReflections
import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral

/-!
# Dominance Order on Dominant Weights and Coset Lattices

This module develops Stembridge's partial order of dominance on dominant integral weights of a
finite reduced crystallographic root system `P : RootPairing ι R M N` with base `b : P.Base` over
an integral domain `R` of characteristic zero:

1. **Dominance order and simple-root coordinates**: `dominanceLE`, `dominanceLT`,
   `DominanceCoversOn`, `DominantCovers`, and the dominant coset `dominantCoset b ν`
   (`(ν + Λ_R(P)) ∩ Λ⁺(P, b)`). We prove that `(P.root '' b.support)` gives a `ℤ`-basis
   `simpleRootSpanBasis` of `P.rootSpan ℤ`, characterize `Q⁺(b)` by nonnegative coordinates, show
   that `dominanceLE` defines a partial order with finite intervals, and prove that
   `dominantCoset b ν` is nonempty if and only if `ν ∈ P.weightLattice`.
2. **Coset lattice structure**: using off-diagonal nonpositivity of the Cartan matrix and
   invertibility of `b.cartanMatrix` (`cartanMatrix_det_ne_zero`), we construct a strictly positive
   dominant integral root vector `η₀ ∈ P.rootSpan ℤ ∩ Λ⁺(P, b)`, prove that the componentwise
   minimum `cosetMeet` in simple-root coordinates preserves `dominantCoset b ν` and gives the meet,
   prove existence of the join `cosetJoin`, package the resulting lattice `dominantCosetLattice`,
   and verify on rational `A₃` that joins need not coincide with componentwise maxima.

See `PaperLib.LinearAlgebra.RootSystem.DominantWeightOrder.Covering` for Stembridge's covering
theorem and the explicit classification of covering relations in type `Aₙ`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.RootSystem.dominanceLE`, `PaperLib.RootSystem.dominanceLT`,
  `PaperLib.RootSystem.DominanceCoversOn`, `PaperLib.RootSystem.DominantCovers`,
  `PaperLib.RootSystem.dominantCoset`: dominance relation, covering relation, and dominant cosets.
* `PaperLib.RootSystem.simpleRootSpanBasis`, `PaperLib.RootSystem.dominancePartialOrder`:
  simple-root `ℤ`-basis of `P.rootSpan ℤ` and dominance partial order on `M`.
* `PaperLib.RootSystem.weightCorootInt`: integer-valued coroot pairing on `P.weightLattice`.
* `PaperLib.RootSystem.cosetMeet`, `PaperLib.RootSystem.cosetJoin`,
  `PaperLib.RootSystem.dominantCosetLattice`: coset lattice operations on `dominantCoset b ν`.

## Main results

* `PaperLib.RootSystem.mem_posRootCone_iff_mem_closure_posRoots`,
  `PaperLib.RootSystem.mem_posRootCone_iff_forall_nonneg_repr`,
  `PaperLib.RootSystem.dominanceLE_iff_forall_repr_le`,
  `PaperLib.RootSystem.finite_dominance_interval`,
  `PaperLib.RootSystem.dominantCoset_nonempty_iff`: cone, coordinate, interval-finiteness, and
  coset-nonemptiness results.
* `PaperLib.RootSystem.cartanMatrix_det_ne_zero`,
  `PaperLib.RootSystem.exists_strictlyPos_dominantIntegral_mem_rootSpan`: Cartan determinant
  nonvanishing and strictly positive dominant integral root vector.
* `PaperLib.RootSystem.cosetMeet_mem_dominantCoset`, `PaperLib.RootSystem.le_cosetMeet`,
  `PaperLib.RootSystem.exists_least_upperBound_dominantCoset`,
  `PaperLib.RootSystem.join_ne_compMax_A_three`: Stembridge's dominant-coset lattice theorem and
  the `A₃` non-coincidence witness for joins.

## References

* John R. Stembridge, *The partial order of dominant weights*, Advances in Mathematics **136**
  (1998), 340–364.
* Nicolas Bourbaki, *Lie Groups and Lie Algebras: Chapters 4–6*, Springer, 2002,
  `doi:10.1007/978-3-540-89394-3`.
* James E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in
  Mathematics **9**, Springer, 1972, `doi:10.1007/978-1-4612-6398-2`.

## Tags

root system, dominant weight, dominance order, coset lattice, Stembridge
-/

public section

open Module Submodule

namespace PaperLib.RootSystem

/-! ### Dominance Order, Simple-Root Coordinates, and Dominant Cosets -/

section DominanceOrder

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- A weight `μ` is **dominated** by `λ` relative to a base `b` (`μ ≤_b λ`) if `λ - μ` lies in the
positive-root cone `TauCeti.posRootCone P b`. -/
def dominanceLE (μ lam : M) : Prop :=
  lam - μ ∈ TauCeti.posRootCone P b

/-- Definitional unfolding of `PaperLib.RootSystem.dominanceLE`. -/
lemma dominanceLE_def (μ lam : M) :
    dominanceLE b μ lam = (lam - μ ∈ TauCeti.posRootCone P b) := (rfl)

/-- Characterization of `dominanceLE b μ lam` as `lam - μ ∈ TauCeti.posRootCone P b`. -/
@[simp, grind =]
theorem dominanceLE_iff {μ lam : M} :
    dominanceLE b μ lam ↔ lam - μ ∈ TauCeti.posRootCone P b := Iff.rfl

/-- Strict dominance relation `μ <_b λ`, meaning `μ ≤_b λ` and `μ ≠ λ`. -/
def dominanceLT (μ lam : M) : Prop :=
  dominanceLE b μ lam ∧ μ ≠ lam

/-- Definitional unfolding of `PaperLib.RootSystem.dominanceLT`. -/
lemma dominanceLT_def (μ lam : M) :
    dominanceLT b μ lam = (dominanceLE b μ lam ∧ μ ≠ lam) := (rfl)

/-- Characterization of `dominanceLT b μ lam`. -/
@[simp, grind =]
theorem dominanceLT_iff {μ lam : M} :
    dominanceLT b μ lam ↔ dominanceLE b μ lam ∧ μ ≠ lam := Iff.rfl

/-- Restricted covering relation `μ ⋖_T λ` on a subset `T ⊆ M` under the dominance order `≤_b`. -/
def DominanceCoversOn (T : Set M) (μ lam : M) : Prop :=
  μ ∈ T ∧ lam ∈ T ∧ dominanceLT b μ lam ∧
    ¬ ∃ γ ∈ T, dominanceLT b μ γ ∧ dominanceLT b γ lam

/-- Characterization of `DominanceCoversOn b T μ lam`. -/
theorem dominanceCoversOn_iff {T : Set M} {μ lam : M} :
    DominanceCoversOn b T μ lam ↔
      μ ∈ T ∧ lam ∈ T ∧ dominanceLT b μ lam ∧
        ¬ ∃ γ ∈ T, dominanceLT b μ γ ∧ dominanceLT b γ lam := Iff.rfl

/-- Covering relation `μ ⋖ λ` in the poset of dominant integral weights `Λ⁺(P, b)` equipped with
the dominance order `≤_b`. -/
def DominantCovers (μ lam : M) : Prop :=
  DominanceCoversOn b {x : M | b.IsDominantIntegral x} μ lam

/-- Characterization of `DominantCovers b μ lam` on dominant integral weights. -/
theorem dominantCovers_iff {μ lam : M} :
    DominantCovers b μ lam ↔
      b.IsDominantIntegral μ ∧ b.IsDominantIntegral lam ∧ dominanceLT b μ lam ∧
        ¬ ∃ γ : M, b.IsDominantIntegral γ ∧ dominanceLT b μ γ ∧ dominanceLT b γ lam := by
  simp [DominantCovers, DominanceCoversOn]

/-- The **dominant coset** `C_ν(P, b) := (ν + Λ_R(P)) ∩ Λ⁺(P, b)` of a weight `ν ∈ M`. -/
def dominantCoset (ν : M) : Set M :=
  {x : M | x - ν ∈ P.rootSpan ℤ ∧ b.IsDominantIntegral x}

/-- Membership in `dominantCoset b ν`. -/
@[simp, grind =]
theorem mem_dominantCoset {ν x : M} :
    x ∈ dominantCoset b ν ↔ x - ν ∈ P.rootSpan ℤ ∧ b.IsDominantIntegral x := Iff.rfl

/-- Reflexivity of `dominanceLE`. -/
theorem dominanceLE_refl (x : M) : dominanceLE b x x := by
  rw [dominanceLE_iff, sub_self]
  exact AddSubmonoid.zero_mem _

/-- Transitivity of `dominanceLE`. -/
theorem dominanceLE_trans {x y z : M} (hxy : dominanceLE b x y) (hyz : dominanceLE b y z) :
    dominanceLE b x z := by
  rw [dominanceLE_iff] at hxy hyz ⊢
  have hadd : z - x = (z - y) + (y - x) := by abel
  rw [hadd]
  exact AddSubmonoid.add_mem _ hyz hxy

/-- The root lattice `P.rootSpan ℤ` is generated over `ℤ` by the simple roots
`P.root '' b.support`. -/
theorem rootSpan_eq_span_support :
    P.rootSpan ℤ = Submodule.span ℤ (P.root '' b.support) := by
  refine le_antisymm ?_ (Submodule.span_mono ?_)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hcl : AddSubmonoid.closure (P.root '' b.support) ≤
        (Submodule.span ℤ (P.root '' b.support)).toAddSubmonoid :=
      AddSubmonoid.closure_le.mpr Submodule.subset_span
    rcases b.root_mem_or_neg_mem k with hk | hk
    · exact hcl hk
    · exact neg_neg (P.root k) ▸ Submodule.neg_mem _ (hcl hk)
  · rintro _ ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩

end DominanceOrder

section ConeAndPoset

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- An element of `M` lies in `TauCeti.posRootCone P b` if and only if it lies in the additive
submonoid generated by all positive roots `{P.root β | β ∈ TauCeti.posRoots P b}`. -/
theorem mem_posRootCone_iff_mem_closure_posRoots {x : M} :
    x ∈ TauCeti.posRootCone P b ↔ x ∈ AddSubmonoid.closure (P.root '' TauCeti.posRoots P b) := by
  constructor
  · intro hx
    obtain ⟨f, hf⟩ := (TauCeti.mem_posRootCone P b).mp hx
    rw [hf]
    refine AddSubmonoid.sum_mem _ fun j hj ↦ ?_
    refine AddSubmonoid.nsmul_mem (AddSubmonoid.closure (P.root '' TauCeti.posRoots P b)) ?_ (f j)
    exact AddSubmonoid.subset_closure ⟨j, TauCeti.support_subset_posRoots P b hj, rfl⟩
  · intro hx
    refine (AddSubmonoid.closure_le.mpr ?_) hx
    intro y hy
    obtain ⟨β, hβ, rfl⟩ := hy
    exact TauCeti.root_mem_posRootCone_of_mem_posRoots P b hβ

/-- Characterization of `TauCeti.posRootCone P b` as sums of nonempty or empty lists of positive
root indices. -/
theorem mem_posRootCone_iff_exists_list_posRoots {x : M} :
    x ∈ TauCeti.posRootCone P b ↔
      ∃ L : List ι, (∀ β ∈ L, β ∈ TauCeti.posRoots P b) ∧ (L.map P.root).sum = x := by
  rw [mem_posRootCone_iff_mem_closure_posRoots]
  constructor
  · intro hx
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨β, hβ, rfl⟩ := hy
      exact ⟨[β], fun γ hγ ↦ by simp_all, by simp⟩
    | zero => exact ⟨[], by simp, by simp⟩
    | add y z _ _ ihy ihz =>
      obtain ⟨L₁, hL₁, rfl⟩ := ihy
      obtain ⟨L₂, hL₂, rfl⟩ := ihz
      exact ⟨L₁ ++ L₂, fun β hβ ↦ (List.mem_append.mp hβ).elim (hL₁ β) (hL₂ β), by simp⟩
  · rintro ⟨L, hL, rfl⟩
    induction L with
    | nil => simp
    | cons β L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure ⟨β, hL β (by simp), rfl⟩)
        (ih fun γ hγ ↦ hL γ (by simp [hγ]))

/-- The simple roots `(P.root i)_{i ∈ b.support}` form a `ℤ`-basis of the root lattice
`P.rootSpan ℤ`. -/
noncomputable def simpleRootSpanBasis : Basis b.support ℤ (P.rootSpan ℤ) :=
  Basis.mk
    (v := fun i : b.support ↦ ⟨P.root i, Submodule.subset_span ⟨i, rfl⟩⟩)
    (by
      classical
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hcast : ∑ j : b.support, (c j : R) • P.root j = 0 := by
        have hc' := congrArg Subtype.val hc
        simpa [Int.cast_smul_eq_zsmul] using hc'
      have hlin := b.linearIndepOn_root
      rw [linearIndepOn_iff'] at hlin
      have hfin :
          ∑ j ∈ b.support, (if h : j ∈ b.support then (c ⟨j, h⟩ : R) else 0) • P.root j = 0 := by
        rw [← Finset.sum_coe_sort b.support]
        convert hcast using 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp
      have hzero := hlin b.support (fun j ↦ if h : j ∈ b.support then (c ⟨j, h⟩ : R) else 0)
        (fun j hj ↦ hj) hfin i.1 i.2
      simp only [i.2, ↓reduceDIte] at hzero
      exact Int.cast_injective (α := R) (by simpa using hzero))
    (by
      have hspan : Submodule.span ℤ (Set.range fun i : b.support ↦
          (⟨P.root i, Submodule.subset_span ⟨i, rfl⟩⟩ : P.rootSpan ℤ)) = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hx : (x : M) ∈ Submodule.span ℤ (P.root '' b.support) := by
          rw [← rootSpan_eq_span_support]
          exact x.2
        have hmap : Submodule.map (P.rootSpan ℤ).subtype
            (Submodule.span ℤ (Set.range fun i : b.support ↦
              (⟨P.root i, Submodule.subset_span ⟨i, rfl⟩⟩ : P.rootSpan ℤ))) =
            Submodule.span ℤ (P.root '' b.support) := by
          rw [Submodule.map_span, ← Set.range_comp]
          congr 1
          ext y
          simp
        rw [← hmap, Submodule.mem_map] at hx
        obtain ⟨y, hy, hyx⟩ := hx
        rwa [← Subtype.ext hyx]
      exact hspan.ge)

/-- Coercing the `i`-th basis vector of `simpleRootSpanBasis b` to `M` yields `P.root i`. -/
@[simp]
theorem coe_simpleRootSpanBasis (i : b.support) :
    ((simpleRootSpanBasis b i : P.rootSpan ℤ) : M) = P.root i := by
  simp [simpleRootSpanBasis]

/-- Any `ℤ`-linear combination of simple roots determines the coordinates in
`simpleRootSpanBasis b`. -/
theorem simpleRootSpanBasis_repr_eq_of_eq_sum {x : P.rootSpan ℤ} {c : b.support → ℤ}
    (hx : (x : M) = ∑ i : b.support, c i • P.root i) (i : b.support) :
    (simpleRootSpanBasis b).repr x i = c i := by
  classical
  have hx_sub : x = ∑ j : b.support, c j • simpleRootSpanBasis b j := by
    apply Subtype.ext
    simpa [coe_simpleRootSpanBasis] using hx
  rw [hx_sub, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp only [map_zsmul, Basis.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp

/-- A root-lattice element `x ∈ P.rootSpan ℤ` lies in `TauCeti.posRootCone P b` if and only if
all of its simple-root coordinates in `simpleRootSpanBasis b` are nonnegative. -/
theorem mem_posRootCone_iff_forall_nonneg_repr {x : P.rootSpan ℤ} :
    (x : M) ∈ TauCeti.posRootCone P b ↔ ∀ i : b.support, 0 ≤ (simpleRootSpanBasis b).repr x i := by
  classical
  constructor
  · intro hx i
    obtain ⟨f, hf⟩ := (TauCeti.mem_posRootCone P b).mp hx
    have hf' : (x : M) = ∑ j : b.support, (f j : ℤ) • P.root j := by
      rw [hf, ← Finset.sum_coe_sort b.support]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [natCast_zsmul]
    rw [simpleRootSpanBasis_repr_eq_of_eq_sum b hf' i]
    exact Int.natCast_nonneg _
  · intro hnonneg
    rw [TauCeti.mem_posRootCone]
    refine ⟨fun j ↦
      if hj : j ∈ b.support then ((simpleRootSpanBasis b).repr x ⟨j, hj⟩).toNat else 0, ?_⟩
    have hx_sum := (simpleRootSpanBasis b).sum_repr x
    have hval := congrArg Subtype.val hx_sum
    simp only [Submodule.coe_sum, SetLike.val_smul, coe_simpleRootSpanBasis] at hval
    rw [← Finset.sum_coe_sort b.support]
    conv_lhs => rw [← hval]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [j.2, ↓reduceDIte]
    rw [← natCast_zsmul, Int.toNat_of_nonneg (hnonneg j)]

/-- Pointedness of `TauCeti.posRootCone P b`: if `x ∈ Q⁺(b)` and `-x ∈ Q⁺(b)`, then `x = 0`. -/
theorem eq_zero_of_mem_posRootCone_of_neg_mem {x : M} (hx : x ∈ TauCeti.posRootCone P b)
    (hneg : -x ∈ TauCeti.posRootCone P b) : x = 0 :=
  TauCeti.eq_zero_of_add_eq_zero_of_mem_posRootCone P b hx hneg (add_neg_cancel x)

/-- Antisymmetry of `dominanceLE`. -/
theorem dominanceLE_antisymm {x y : M} (hxy : dominanceLE b x y) (hyx : dominanceLE b y x) :
    x = y := by
  rw [dominanceLE_iff] at hxy hyx
  have hneg : -(y - x) = x - y := by abel
  have h0 := eq_zero_of_mem_posRootCone_of_neg_mem b hxy (hneg ▸ hyx)
  exact (sub_eq_zero.mp h0).symm

/-- The dominance partial order `(M, ≤_b)` relative to a base `b`. -/
@[expose, instance_reducible]
noncomputable def dominancePartialOrder : PartialOrder M where
  le := dominanceLE b
  lt := dominanceLT b
  le_refl := dominanceLE_refl b
  le_trans _ _ _ := dominanceLE_trans b
  le_antisymm _ _ := dominanceLE_antisymm b
  lt_iff_le_not_ge x y := by
    constructor
    · rintro ⟨hxy, hne⟩
      exact ⟨hxy, fun hyx ↦ hne (dominanceLE_antisymm b hxy hyx)⟩
    · rintro ⟨hxy, hnot⟩
      exact ⟨hxy, fun heq ↦ hnot (heq ▸ dominanceLE_refl b x)⟩

/-- Dominance order on a root-lattice coset `ν + P.rootSpan ℤ` is equivalent to componentwise
inequality in the simple-root coordinates `simpleRootSpanBasis b`. -/
theorem dominanceLE_iff_forall_repr_le {ν μ lam : M}
    (hμ : μ - ν ∈ P.rootSpan ℤ) (hlam : lam - ν ∈ P.rootSpan ℤ) :
    dominanceLE b μ lam ↔
      ∀ i : b.support,
        (simpleRootSpanBasis b).repr ⟨μ - ν, hμ⟩ i ≤
          (simpleRootSpanBasis b).repr ⟨lam - ν, hlam⟩ i := by
  have hsub : lam - μ ∈ P.rootSpan ℤ := by
    have heq : lam - μ = (lam - ν) - (μ - ν) := by abel
    rw [heq]
    exact Submodule.sub_mem _ hlam hμ
  have hdiff : (⟨lam - μ, hsub⟩ : P.rootSpan ℤ) = ⟨lam - ν, hlam⟩ - ⟨μ - ν, hμ⟩ := by
    ext; simp
  rw [dominanceLE_iff, mem_posRootCone_iff_forall_nonneg_repr (b := b) (x := ⟨lam - μ, hsub⟩),
    hdiff]
  simp [map_sub]

/-- Every dominance interval `{γ : M | μ ≤_b γ ∧ γ ≤_b λ}` is finite. -/
theorem finite_dominance_interval (μ lam : M) :
    ({γ : M | dominanceLE b μ γ ∧ dominanceLE b γ lam}).Finite := by
  classical
  by_cases hle : dominanceLE b μ lam
  · have hsub : lam - μ ∈ P.rootSpan ℤ := by
      obtain ⟨f, hf⟩ := (TauCeti.mem_posRootCone P b).mp hle
      rw [hf]
      exact Submodule.sum_mem _ fun j _ ↦
        AddSubmonoid.nsmul_mem (P.rootSpan ℤ).toAddSubmonoid (Submodule.subset_span ⟨j, rfl⟩) (f j)
    let S_box : Set (b.support → ℤ) :=
      Set.univ.pi fun i ↦ Set.Icc 0 ((simpleRootSpanBasis b).repr ⟨lam - μ, hsub⟩ i)
    have hbox_fin : S_box.Finite := Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
    have hmem_span : ∀ γ, dominanceLE b μ γ → γ - μ ∈ P.rootSpan ℤ := fun γ hγ ↦ by
      obtain ⟨f, hf⟩ := (TauCeti.mem_posRootCone P b).mp hγ
      rw [hf]
      exact Submodule.sum_mem _ fun j _ ↦
        AddSubmonoid.nsmul_mem (P.rootSpan ℤ).toAddSubmonoid (Submodule.subset_span ⟨j, rfl⟩) (f j)
    let φ : M → (b.support → ℤ) := fun γ i ↦
      if h : γ - μ ∈ P.rootSpan ℤ then (simpleRootSpanBasis b).repr ⟨γ - μ, h⟩ i else 0
    refine Set.Finite.of_injOn (f := φ) ?_ ?_ hbox_fin
    · rintro γ ⟨hμγ, hγlam⟩ i _
      have hγ := hmem_span γ hμγ
      simp only [φ, hγ, ↓reduceDIte, Set.mem_Icc]
      refine ⟨(mem_posRootCone_iff_forall_nonneg_repr b (x := ⟨γ - μ, hγ⟩)).mp hμγ i, ?_⟩
      exact (dominanceLE_iff_forall_repr_le b hγ hsub).mp hγlam i
    · rintro γ₁ ⟨hμγ₁, _⟩ γ₂ ⟨hμγ₂, _⟩ hφ
      have h1 := hmem_span γ₁ hμγ₁
      have h2 := hmem_span γ₂ hμγ₂
      have hrepr : (simpleRootSpanBasis b).repr ⟨γ₁ - μ, h1⟩ =
          (simpleRootSpanBasis b).repr ⟨γ₂ - μ, h2⟩ := by
        ext i
        have hi := congrFun hφ i
        simpa [φ, h1, h2] using hi
      have heq := (simpleRootSpanBasis b).repr.injective hrepr
      have hval := congrArg Subtype.val heq
      exact sub_left_inj.mp hval
  · have hempty : {γ : M | dominanceLE b μ γ ∧ dominanceLE b γ lam} = ∅ := by
      ext γ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      exact hle (dominanceLE_trans b h1 h2)
    rw [hempty]
    exact Set.finite_empty

/-- The dominant coset `dominantCoset b ν` is nonempty if and only if `ν ∈ P.weightLattice`. -/
theorem dominantCoset_nonempty_iff [Finite ι] [IsDomain R] [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] (ν : M) :
    (dominantCoset b ν).Nonempty ↔ ν ∈ P.weightLattice := by
  constructor
  · rintro ⟨lam, hsub, hdom⟩
    have hlam : lam ∈ P.weightLattice := hdom.mem_weightLattice
    have hsub_w : lam - ν ∈ P.weightLattice := P.rootSpan_le_weightLattice hsub
    have hν : ν = lam - (lam - ν) := by abel
    rw [hν]
    exact Submodule.sub_mem _ hlam hsub_w
  · intro hν
    obtain ⟨w, hw_dom⟩ := b.exists_weylGroup_smul_isDominantIntegral hν
    exact ⟨w • ν, P.weylGroup_smul_sub_mem_rootSpan w hν, hw_dom⟩

end ConeAndPoset

/-! ### Integral Coroot Pairings on the Weight Lattice -/

section WeightCorootInt

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

/-- For a weight `x ∈ P.weightLattice` over a characteristic-zero ring `R`, `weightCorootInt P i x`
is the unique integer `z : ℤ` satisfying `P.coroot' i x = (z : R)`. -/
noncomputable def weightCorootInt (i : ι) : P.weightLattice →+ ℤ where
  toFun x := (P.mem_weightLattice.mp x.2 i).choose
  map_zero' := by
    apply Int.cast_injective (α := R)
    simpa using (P.mem_weightLattice.mp (0 : P.weightLattice).2 i).choose_spec.symm
  map_add' x y := by
    apply Int.cast_injective (α := R)
    have hx := (P.mem_weightLattice.mp x.2 i).choose_spec
    have hy := (P.mem_weightLattice.mp y.2 i).choose_spec
    have hxy := (P.mem_weightLattice.mp (x + y).2 i).choose_spec
    have hadd : P.coroot' i ((x + y : P.weightLattice) : M) =
        P.coroot' i (x : M) + P.coroot' i (y : M) := by
      rw [Submodule.coe_add, map_add]
    push_cast
    exact hxy.symm.trans (hadd.trans (congrArg₂ (· + ·) hx hy))

/-- Casting `weightCorootInt P i x` back to `R` recovers `P.coroot' i x`. -/
@[simp]
theorem intCast_weightCorootInt (i : ι) (x : P.weightLattice) :
    ((weightCorootInt P i x : ℤ) : R) = P.coroot' i (x : M) :=
  ((P.mem_weightLattice.mp x.2 i).choose_spec).symm

/-- Characterization of `weightCorootInt P i x = z` by `P.coroot' i x = z`. -/
theorem weightCorootInt_eq_iff (i : ι) (x : P.weightLattice) (z : ℤ) :
    weightCorootInt P i x = z ↔ P.coroot' i (x : M) = (z : R) := by
  constructor
  · rintro rfl
    exact (intCast_weightCorootInt P i x).symm
  · intro hz
    exact Int.cast_injective (α := R) ((intCast_weightCorootInt P i x).trans hz)

/-- On an element of `P.rootSpan ℤ`, `weightCorootInt` coincides with `P.coroot'In ℤ`. -/
theorem weightCorootInt_rootSpanMem [P.IsCrystallographic] (i : ι) (x₀ : P.rootSpan ℤ) :
    weightCorootInt P i ⟨x₀, P.rootSpan_le_weightLattice x₀.2⟩ = P.coroot'In ℤ i x₀ := by
  rw [weightCorootInt_eq_iff]
  have h1 := P.algebraMap_coroot'In_apply (S := ℤ) i x₀
  simpa using h1.symm

/-- On a root `P.root j`, `weightCorootInt P i` equals `P.pairingIn ℤ j i`. -/
@[simp]
theorem weightCorootInt_root [P.IsCrystallographic] (j i : ι) :
    weightCorootInt P i ⟨P.root j, P.root_mem_weightLattice j⟩ = P.pairingIn ℤ j i := by
  rw [weightCorootInt_eq_iff, P.root_coroot'_eq_pairing]
  simpa using (P.algebraMap_pairingIn ℤ j i).symm

/-- Weyl-group invariance of `weightCorootInt`: `⟨w • x, α_{w(i)}^∨⟩_ℤ = ⟨x, α_i^∨⟩_ℤ`. -/
theorem weightCorootInt_weylGroup_smul (w : P.weylGroup) (i : ι) (x : P.weightLattice) :
    weightCorootInt P (P.weylGroupToPerm w i)
        ⟨w • (x : M), P.weylGroup_smul_mem_weightLattice w x.2⟩ =
      weightCorootInt P i x := by
  rw [weightCorootInt_eq_iff, P.coroot'_weylGroupToPerm_smul, intCast_weightCorootInt]

/-- Opposite root index negates `weightCorootInt`. -/
@[simp]
theorem weightCorootInt_reflectionPerm_self (i : ι) (x : P.weightLattice) :
    weightCorootInt P (P.reflectionPerm i i) x = -weightCorootInt P i x := by
  rw [weightCorootInt_eq_iff, P.coroot'_reflectionPerm_self, LinearMap.neg_apply, Int.cast_neg,
    intCast_weightCorootInt]

/-- A weight `x ∈ P.weightLattice` is dominant integral relative to `b` if and only if
`0 ≤ weightCorootInt P i ⟨x, hx⟩` for all `i ∈ b.support`. -/
theorem isDominantIntegral_iff_forall_weightCorootInt_nonneg (b : P.Base) {x : M}
    (hx : x ∈ P.weightLattice) :
    b.IsDominantIntegral x ↔ ∀ i ∈ b.support, 0 ≤ weightCorootInt P i ⟨x, hx⟩ := by
  rw [RootPairing.Base.isDominantIntegral_iff]
  constructor
  · intro hdom i hi
    obtain ⟨n, hn⟩ := hdom i hi
    have hzn : weightCorootInt P i ⟨x, hx⟩ = (n : ℤ) :=
      (weightCorootInt_eq_iff P i ⟨x, hx⟩ n).mpr (by simpa using hn)
    omega
  · intro hnonneg i hi
    refine ⟨(weightCorootInt P i ⟨x, hx⟩).toNat, ?_⟩
    rw [← Int.cast_natCast (R := R), Int.toNat_of_nonneg (hnonneg i hi), intCast_weightCorootInt]

/-- Every dominant integral weight pairs nonnegatively with every positive coroot. -/
theorem weightCorootInt_nonneg_of_isDominantIntegral [Finite ι] [IsDomain R]
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) {x : M} (hx : b.IsDominantIntegral x)
    {k : ι} (hk : k ∈ TauCeti.posRoots P b) :
    0 ≤ weightCorootInt P k ⟨x, hx.mem_weightLattice⟩ := by
  have := P.flip_isReduced
  have hk_flip : k ∈ TauCeti.posRoots P.flip b.flip := by rwa [TauCeti.posRoots_flip]
  have hc_cone : P.coroot k ∈ TauCeti.posRootCone P.flip b.flip :=
    TauCeti.root_mem_posRootCone_of_mem_posRoots P.flip b.flip hk_flip
  obtain ⟨f, hf⟩ := (TauCeti.mem_posRootCone P.flip b.flip).mp hc_cone
  have hnat : ∃ n : ℕ, P.toLinearMap x (P.coroot k) = (n : R) := by
    have hcor : P.coroot k = ∑ j ∈ b.support, f j • P.coroot j := by
      simpa [b.flip_support] using hf
    choose g hg using fun j : b.support ↦ (RootPairing.Base.isDominantIntegral_iff b).mp hx j.1 j.2
    refine ⟨∑ j : b.support, f j * g j, ?_⟩
    rw [hcor, map_sum, ← Finset.sum_coe_sort b.support, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_nsmul, nsmul_eq_mul, Nat.cast_mul, ← hg j]
    rfl
  obtain ⟨n, hn⟩ := hnat
  have hzn : weightCorootInt P k ⟨x, hx.mem_weightLattice⟩ = (n : ℤ) :=
    (weightCorootInt_eq_iff P k ⟨x, hx.mem_weightLattice⟩ n).mpr (by simpa using hn)
  omega

omit [CharZero R] in
private lemma isDominantIntegral_add (b : P.Base) {x y : M}
    (hx : b.IsDominantIntegral x) (hy : b.IsDominantIntegral y) :
    b.IsDominantIntegral (x + y) := by
  rw [RootPairing.Base.isDominantIntegral_iff] at hx hy ⊢
  intro i hi
  obtain ⟨nx, hnx⟩ := hx i hi
  obtain ⟨ny, hny⟩ := hy i hi
  exact ⟨nx + ny, by rw [map_add, hnx, hny, Nat.cast_add]⟩

omit [CharZero R] in
private lemma isDominantIntegral_nsmul (b : P.Base) {x : M}
    (hx : b.IsDominantIntegral x) (k : ℕ) :
    b.IsDominantIntegral (k • x) := by
  rw [RootPairing.Base.isDominantIntegral_iff] at hx ⊢
  intro i hi
  obtain ⟨n, hn⟩ := hx i hi
  exact ⟨k * n, by rw [map_nsmul, hn, nsmul_eq_mul, Nat.cast_mul]⟩

end WeightCorootInt

/-! ### Cartan Determinant, Strictly Positive Dominant Vector, and Coset Lattices -/

section CosetLattice

variable {ι R M N : Type*} [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}

omit [IsDomain R] in
private lemma two_mul_posRootForm_posForm_rootSpanMem [Fintype ι] [P.IsCrystallographic]
    (j : ι) (x₀ : P.rootSpan ℤ) :
    2 * (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ j) x₀ =
      (P.posRootForm ℤ).rootLength j * P.coroot'In ℤ j x₀ := by
  apply FaithfulSMul.algebraMap_injective ℤ R
  have h1 := P.flip.two_mul_corootForm_coroot_apply j (x₀ : M)
  change 2 * P.RootForm (P.root j) x₀ = P.RootForm (P.root j) (P.root j) * P.coroot' j x₀ at h1
  simp only [map_mul, map_ofNat, RootPairing.RootPositiveForm.algebraMap_posForm,
    RootPairing.RootPositiveForm.algebraMap_rootLength, P.algebraMap_coroot'In_apply]
  exact h1

omit [IsDomain R] in
private lemma posRootForm_posForm_symm [Fintype ι] [P.IsCrystallographic]
    (x y : P.rootSpan ℤ) :
    (P.posRootForm ℤ).posForm x y = (P.posRootForm ℤ).posForm y x := by
  apply FaithfulSMul.algebraMap_injective ℤ R
  simp only [RootPairing.RootPositiveForm.algebraMap_posForm]
  exact (P.posRootForm ℤ).symm.eq (x : M) (y : M)

/-- The determinant of the Cartan matrix of any base `b` of a finite crystallographic root pairing
over a characteristic-zero integral domain is nonzero. -/
theorem cartanMatrix_det_ne_zero [Finite ι] [P.IsCrystallographic] [DecidableEq ι] (b : P.Base) :
    b.cartanMatrix.det ≠ 0 := by
  have := Fintype.ofFinite ι
  rw [← Matrix.det_transpose]
  by_contra hdet
  have hne : ∃ w : b.support → ℚ, w ≠ 0 ∧
      (b.cartanMatrix.map (Int.cast : ℤ → ℚ)).transpose.mulVec w = 0 := by
    have hdetQ : (b.cartanMatrix.map (Int.castRingHom ℚ)).transpose.det = 0 := by
      have hdet' : b.cartanMatrix.det = 0 := by simpa [Matrix.det_transpose] using hdet
      rw [Matrix.det_transpose]
      change ((Int.castRingHom ℚ).mapMatrix b.cartanMatrix).det = 0
      rw [← RingHom.map_det, hdet', map_zero]
    exact Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ
  obtain ⟨w, hw_ne, hw_mul⟩ := hne
  obtain ⟨d, hd_pos, hd⟩ : ∃ d : ℕ, 0 < d ∧ ∀ i : b.support, ∃ z : ℤ, (d : ℚ) * w i = z := by
    let prodDen : ℕ := ∏ i : b.support, (w i).den
    refine ⟨prodDen, Finset.prod_pos fun i _ ↦ (w i).pos, fun i ↦ ?_⟩
    have hdvd : (w i).den ∣ prodDen := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨(w i).num * (k : ℤ), ?_⟩
    have hm : w i * ((w i).den : ℚ) = (w i).num := Rat.mul_den_eq_num (w i)
    calc (prodDen : ℚ) * w i = (((w i).den * k : ℕ) : ℚ) * w i := by rw [hk]
      _ = (w i * ((w i).den : ℚ)) * (k : ℚ) := by push_cast; ring
      _ = ((w i).num * (k : ℤ) : ℤ) := by rw [hm]; push_cast; ring
  choose v hv using hd
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hw_ne
    ext i
    have hvi := hv i
    rw [hv0, Pi.zero_apply, Int.cast_zero, mul_eq_zero] at hvi
    exact hvi.resolve_left (Nat.cast_ne_zero.mpr hd_pos.ne')
  have hv_cartan : ∀ j : b.support, ∑ i : b.support, v i * b.cartanMatrix i j = 0 := by
    intro j
    apply Int.cast_injective (α := ℚ)
    have hrow := congrFun hw_mul j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Pi.zero_apply] at hrow
    have hrow' : ∑ i : b.support, (b.cartanMatrix i j : ℚ) * ((d : ℚ) * w i) = 0 := by
      calc ∑ i : b.support, (b.cartanMatrix i j : ℚ) * ((d : ℚ) * w i)
          = (d : ℚ) * ∑ i : b.support, (b.cartanMatrix i j : ℚ) * w i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [hrow, mul_zero]
    push_cast
    convert hrow' using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hv i, mul_comm]
  let x₀ : P.rootSpan ℤ := ∑ i : b.support, v i • P.rootSpanMem ℤ i
  have hcor_x₀ : ∀ j : b.support, P.coroot'In ℤ j.1 x₀ = 0 := fun j ↦ by
    simp only [x₀, map_sum, map_zsmul, Int.zsmul_eq_mul]
    convert hv_cartan j using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
  have hform0 : 2 * (P.posRootForm ℤ).posForm x₀ x₀ = 0 := by
    conv_lhs => enter [2, 1]; rw [show x₀ = ∑ j : b.support, v j • P.rootSpanMem ℤ j from rfl]
    simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, Int.zsmul_eq_mul,
      Finset.mul_sum, mul_left_comm (2 : ℤ), two_mul_posRootForm_posForm_rootSpanMem, hcor_x₀,
      mul_zero, Finset.sum_const_zero]
  have hx₀_zero : x₀ = 0 := by
    by_contra hx0
    have hpos := P.posRootForm_posForm_pos_of_ne_zero ℤ hx0
    omega
  have hx₀_simple : x₀ = ∑ i : b.support, v i • simpleRootSpanBasis b i := by
    ext
    simp [x₀]
  rw [hx₀_simple] at hx₀_zero
  have hv0 : v = 0 := funext fun i ↦ by
    have h := congrArg (fun z ↦ (simpleRootSpanBasis b).repr z i) hx₀_zero
    rw [map_sum, map_zero, Finsupp.coe_finsetSum, Finset.sum_apply] at h
    simp only [map_zsmul, Basis.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
      Finsupp.zero_apply] at h
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
      (fun hm ↦ absurd (Finset.mem_univ i) hm)] at h
    simpa using h
  exact hv_ne hv0

/-- For a finite crystallographic root system over a characteristic-zero integral domain,
the connection index `[P.weightLattice : P.rootSpan ℤ]` is positive. -/
theorem relIndex_rootSpan_weightLattice_pos [Finite ι] [P.IsRootSystem] [P.IsCrystallographic]
    (b : P.Base) :
    0 < (P.rootSpan ℤ).toAddSubgroup.relIndex P.weightLattice.toAddSubgroup := by
  classical
  rw [b.relIndex_rootSpan_weightLattice]
  exact Int.natAbs_pos.mpr (cartanMatrix_det_ne_zero b)

/-- Multiplying any integral weight `x ∈ P.weightLattice` by `|det C(b)|` places it in
`P.rootSpan ℤ`. -/
theorem natAbs_det_cartanMatrix_smul_mem_rootSpan [Finite ι] [P.IsRootSystem] [P.IsCrystallographic]
    [DecidableEq ι] (b : P.Base) {x : M} (hx : x ∈ P.weightLattice) :
    b.cartanMatrix.det.natAbs • x ∈ P.rootSpan ℤ := by
  have hpos := relIndex_rootSpan_weightLattice_pos b
  let Q := P.weightLattice.toAddSubgroup ⧸
    (P.rootSpan ℤ).toAddSubgroup.addSubgroupOf P.weightLattice.toAddSubgroup
  have hcard : Nat.card Q = b.cartanMatrix.det.natAbs := by
    rw [← b.relIndex_rootSpan_weightLattice]
    rfl
  have : Finite Q :=
    Nat.finite_of_card_ne_zero (hcard ▸ (Int.natAbs_pos.mpr (cartanMatrix_det_ne_zero b)).ne')
  let q : Q := QuotientAddGroup.mk ⟨x, hx⟩
  have horder := addOrderOf_dvd_natCard q
  have hnsmul : Nat.card Q • q = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp horder
  rw [hcard, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hnsmul
  exact hnsmul

/-- Existence of a strictly positive dominant integral root vector `η₀ ∈ P.rootSpan ℤ ∩ Λ⁺(P, b)`
whose simple-root coordinates are all at least `1`. -/
theorem exists_strictlyPos_dominantIntegral_mem_rootSpan [Finite ι] [P.IsRootSystem]
    [P.IsCrystallographic] (b : P.Base) :
    ∃ η₀ ∈ P.rootSpan ℤ,
      b.IsDominantIntegral η₀ ∧
        η₀ ∈ TauCeti.posRootCone P b ∧
        ∀ hη₀ : η₀ ∈ P.rootSpan ℤ, ∀ i : b.support,
          1 ≤ (simpleRootSpanBasis b).repr ⟨η₀, hη₀⟩ i := by
  classical
  have := Fintype.ofFinite ι
  let m : ℕ := b.cartanMatrix.det.natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr (cartanMatrix_det_ne_zero b)
  let rhoW : M := ∑ i : b.support, b.fundamentalWeightBasis i
  have hrho_mem : rhoW ∈ P.weightLattice :=
    Submodule.sum_mem _ fun i _ ↦ b.fundamentalWeightBasis_mem_weightLattice i
  have hrho_pair : ∀ j : b.support, P.coroot' j.1 rhoW = 1 := fun j ↦ by
    simp [rhoW]
  let η₀ : M := m • rhoW
  have hη₀_span : η₀ ∈ P.rootSpan ℤ := natAbs_det_cartanMatrix_smul_mem_rootSpan b hrho_mem
  have hη₀_pair : ∀ j : b.support, P.coroot' j.1 η₀ = (m : R) := fun j ↦ by
    simp [η₀, map_nsmul, hrho_pair j, nsmul_eq_mul]
  have hη₀_dom : b.IsDominantIntegral η₀ :=
    (RootPairing.Base.isDominantIntegral_iff b).mpr fun j hj ↦ ⟨m, hη₀_pair ⟨j, hj⟩⟩
  let η₀_sub : P.rootSpan ℤ := ⟨η₀, hη₀_span⟩
  let d : b.support → ℤ := fun i ↦ (simpleRootSpanBasis b).repr η₀_sub i
  have hη₀_eq : η₀_sub = ∑ i : b.support, d i • simpleRootSpanBasis b i :=
    ((simpleRootSpanBasis b).sum_repr η₀_sub).symm
  let S_neg : Finset b.support := Finset.univ.filter fun i ↦ d i < 0
  let x_pos : P.rootSpan ℤ :=
    ∑ i ∈ Finset.univ \ S_neg, d i • P.rootSpanMem ℤ i.1
  let x_neg : P.rootSpan ℤ :=
    ∑ i ∈ S_neg, (-d i) • P.rootSpanMem ℤ i.1
  have hsplit : η₀_sub = x_pos - x_neg := by
    ext
    simp only [x_pos, x_neg, Submodule.coe_sub, Submodule.coe_sum, SetLike.val_smul]
    conv_lhs =>
      rw [hη₀_eq, Submodule.coe_sum, ← Finset.sum_sdiff (Finset.subset_univ S_neg)]
    simp [neg_smul, sub_eq_add_neg]
  have hpos_neg_le : (P.posRootForm ℤ).posForm x_pos x_neg ≤ 0 := by
    simp only [x_pos, x_neg, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
      Int.zsmul_eq_mul]
    refine Finset.sum_nonpos fun j hj ↦ ?_
    refine mul_nonpos_of_nonneg_of_nonpos (by
      have hj' := (Finset.mem_filter.mp hj).2
      omega) ?_
    refine Finset.sum_nonpos fun i hi ↦ ?_
    have hi_nonneg : 0 ≤ d i := by
      simp only [S_neg, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
        not_lt] at hi
      exact hi
    have hij : i ≠ j := by
      intro heq; subst heq
      have hnot : i ∉ S_neg := (Finset.mem_sdiff.mp hi).2
      exact hnot hj
    have hcart : b.cartanMatrix i j ≤ 0 := b.cartanMatrix_le_zero_of_ne i j hij
    have h2 : 2 * (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ i.1) (P.rootSpanMem ℤ j.1) =
        (P.posRootForm ℤ).rootLength j.1 * b.cartanMatrix i j := by
      rw [posRootForm_posForm_symm,
        two_mul_posRootForm_posForm_rootSpanMem j.1 (P.rootSpanMem ℤ i.1)]
      congr 1
    have hlen : 0 < (P.posRootForm ℤ).rootLength j.1 := (P.posRootForm ℤ).rootLength_pos j.1
    have hform_le : (P.posRootForm ℤ).posForm (P.rootSpanMem ℤ i.1) (P.rootSpanMem ℤ j.1) ≤ 0 := by
      have hmul : (P.posRootForm ℤ).rootLength j.1 * b.cartanMatrix i j ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hlen.le hcart
      omega
    exact mul_nonpos_of_nonneg_of_nonpos hi_nonneg hform_le
  have hη₀_neg_nonneg : 0 ≤ (P.posRootForm ℤ).posForm η₀_sub x_neg := by
    have h2 : 2 * (P.posRootForm ℤ).posForm η₀_sub x_neg =
        ∑ j ∈ S_neg, (-d j) * ((P.posRootForm ℤ).rootLength j.1 * (m : ℤ)) := by
      simp only [x_neg, map_sum, map_zsmul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsym := posRootForm_posForm_symm η₀_sub (P.rootSpanMem ℤ j.1)
      have h2j := two_mul_posRootForm_posForm_rootSpanMem (P := P) j.1 η₀_sub
      have hcor : P.coroot'In ℤ j.1 η₀_sub = (m : ℤ) := by
        apply FaithfulSMul.algebraMap_injective ℤ R
        have h1 := P.algebraMap_coroot'In_apply (S := ℤ) j.1 η₀_sub
        simpa [η₀_sub, hη₀_pair j] using h1
      rw [hsym, ← hcor]
      linear_combination (-d j) * h2j
    have hsum_nonneg : 0 ≤ ∑ j ∈ S_neg, (-d j) * ((P.posRootForm ℤ).rootLength j.1 * (m : ℤ)) := by
      refine Finset.sum_nonneg fun j hj ↦ ?_
      have hj' := (Finset.mem_filter.mp hj).2
      have hlen := ((P.posRootForm ℤ).rootLength_pos j.1).le
      exact mul_nonneg (by omega) (mul_nonneg hlen (Int.natCast_nonneg m))
    omega
  have hx_neg_le : (P.posRootForm ℤ).posForm x_neg x_neg ≤ 0 := by
    have hcalc : (P.posRootForm ℤ).posForm η₀_sub x_neg =
        (P.posRootForm ℤ).posForm x_pos x_neg - (P.posRootForm ℤ).posForm x_neg x_neg := by
      rw [hsplit, map_sub, LinearMap.sub_apply]
    omega
  have hx_neg_zero : x_neg = 0 := by
    by_contra hx0
    have hpos := P.posRootForm_posForm_pos_of_ne_zero ℤ hx0
    omega
  have hd_nonneg : ∀ i : b.support, 0 ≤ d i := by
    intro i
    by_contra hlt
    push Not at hlt
    have hi : i ∈ S_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
    have hx_neg_repr : (simpleRootSpanBasis b).repr x_neg i = -d i := by
      have hx_neg_eq : x_neg = ∑ j ∈ S_neg, (-d j) • simpleRootSpanBasis b j := by
        ext; simp [x_neg]
      rw [hx_neg_eq, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      simp only [map_zsmul, Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.single_apply]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd hi h)]
      simp
    rw [hx_neg_zero, map_zero, Finsupp.zero_apply] at hx_neg_repr
    omega
  have hd_pos : ∀ j₀ : b.support, 1 ≤ d j₀ := by
    intro j₀
    by_contra hlt
    push Not at hlt
    have hd_ge := hd_nonneg j₀
    have hd0 : d j₀ = 0 := by omega
    have hcor : (m : ℤ) = ∑ i ∈ Finset.univ.erase j₀, d i * b.cartanMatrix i j₀ := by
      apply Int.cast_injective (α := R)
      have h1 : P.coroot' j₀.1 η₀ =
          ∑ i ∈ Finset.univ.erase j₀, (d i : R) * P.coroot' j₀.1 (P.root i.1) := by
        have hval := congrArg Subtype.val hη₀_eq
        simp only [η₀_sub, Submodule.coe_sum, SetLike.val_smul, coe_simpleRootSpanBasis] at hval
        conv_lhs => rw [hval]
        rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        simp only [map_zsmul, hd0, zero_smul, map_zero, zero_add, zsmul_eq_mul]
      rw [hη₀_pair j₀] at h1
      push_cast
      convert h1 using 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h2' := P.algebraMap_pairingIn ℤ i.1 j₀.1
      simp only [eq_intCast] at h2'
      have hcm : b.cartanMatrix i j₀ = P.pairingIn ℤ i.1 j₀.1 :=
        RootPairing.Base.cartanMatrixIn_def ℤ b i j₀
      rw [P.root_coroot'_eq_pairing, hcm]
      exact congrArg ((d i : R) * ·) h2'
    have hle0 : ∑ i ∈ Finset.univ.erase j₀, d i * b.cartanMatrix i j₀ ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦
        mul_nonpos_of_nonneg_of_nonpos (hd_nonneg i)
          (b.cartanMatrix_le_zero_of_ne i j₀ (Finset.ne_of_mem_erase hi))
    have hm_gt0 : (0 : ℤ) < m := Int.natCast_pos.mpr hm_pos
    omega
  refine ⟨η₀, hη₀_span, hη₀_dom, ?_, fun h i ↦ hd_pos i⟩
  exact (mem_posRootCone_iff_forall_nonneg_repr b (x := η₀_sub)).mpr hd_nonneg

section CosetMeet

variable (b : P.Base)

omit [IsDomain R] in
/-- Componentwise minimum in simple-root coordinates on the coset `ν + P.rootSpan ℤ`
(defaulting to `0` outside the coset). -/
noncomputable def cosetMeet (ν μ lam : M) : M := by
  classical
  exact if h : μ - ν ∈ P.rootSpan ℤ ∧ lam - ν ∈ P.rootSpan ℤ then
    ν + ∑ i : b.support,
      min ((simpleRootSpanBasis b).repr ⟨μ - ν, h.1⟩ i)
          ((simpleRootSpanBasis b).repr ⟨lam - ν, h.2⟩ i) • P.root i
  else 0

omit [IsDomain R] in
/-- Expansion of `cosetMeet b ν μ lam` on elements of `ν + P.rootSpan ℤ`. -/
theorem cosetMeet_eq {ν μ lam : M} (hμ : μ - ν ∈ P.rootSpan ℤ) (hlam : lam - ν ∈ P.rootSpan ℤ) :
    cosetMeet b ν μ lam =
      ν + ∑ i : b.support,
        min ((simpleRootSpanBasis b).repr ⟨μ - ν, hμ⟩ i)
            ((simpleRootSpanBasis b).repr ⟨lam - ν, hlam⟩ i) • P.root i := by
  classical
  simp [cosetMeet, hμ, hlam]

omit [IsDomain R] in
/-- `cosetMeet b ν μ lam - ν` belongs to `P.rootSpan ℤ` whenever `μ` and `lam` lie in
`ν + P.rootSpan ℤ`. -/
theorem cosetMeet_sub_mem_rootSpan {ν μ lam : M}
    (hμ : μ - ν ∈ P.rootSpan ℤ) (hlam : lam - ν ∈ P.rootSpan ℤ) :
    cosetMeet b ν μ lam - ν ∈ P.rootSpan ℤ := by
  rw [cosetMeet_eq b hμ hlam, add_sub_cancel_left]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩)

omit [IsDomain R] in
/-- Simple-root coordinates of `cosetMeet b ν μ lam - ν` equal the componentwise minima of the
coordinates of `μ - ν` and `lam - ν`. -/
theorem repr_cosetMeet_sub {ν μ lam : M}
    (hμ : μ - ν ∈ P.rootSpan ℤ) (hlam : lam - ν ∈ P.rootSpan ℤ) (i : b.support) :
    (simpleRootSpanBasis b).repr ⟨cosetMeet b ν μ lam - ν, cosetMeet_sub_mem_rootSpan b hμ hlam⟩ i =
      min ((simpleRootSpanBasis b).repr ⟨μ - ν, hμ⟩ i)
          ((simpleRootSpanBasis b).repr ⟨lam - ν, hlam⟩ i) := by
  apply simpleRootSpanBasis_repr_eq_of_eq_sum b
  change cosetMeet b ν μ lam - ν = _
  rw [cosetMeet_eq b hμ hlam, add_sub_cancel_left]

omit [IsDomain R] in
/-- `cosetMeet b ν μ lam` is a lower bound of `μ` under `dominanceLE`. -/
theorem cosetMeet_le_left {ν μ lam : M}
    (hμ : μ - ν ∈ P.rootSpan ℤ) (hlam : lam - ν ∈ P.rootSpan ℤ) :
    dominanceLE b (cosetMeet b ν μ lam) μ := by
  rw [dominanceLE_iff_forall_repr_le b (cosetMeet_sub_mem_rootSpan b hμ hlam) hμ]
  intro i
  rw [repr_cosetMeet_sub b hμ hlam]
  exact min_le_left _ _

omit [IsDomain R] in
/-- `cosetMeet b ν μ lam` is a lower bound of `lam` under `dominanceLE`. -/
theorem cosetMeet_le_right {ν μ lam : M}
    (hμ : μ - ν ∈ P.rootSpan ℤ) (hlam : lam - ν ∈ P.rootSpan ℤ) :
    dominanceLE b (cosetMeet b ν μ lam) lam := by
  rw [dominanceLE_iff_forall_repr_le b (cosetMeet_sub_mem_rootSpan b hμ hlam) hlam]
  intro i
  rw [repr_cosetMeet_sub b hμ hlam]
  exact min_le_right _ _

omit [IsDomain R] in
/-- Any common lower bound `γ ∈ ν + P.rootSpan ℤ` of `μ` and `lam` under `dominanceLE` lies
below `cosetMeet b ν μ lam`. -/
theorem le_cosetMeet {ν γ μ lam : M}
    (hγ : γ - ν ∈ P.rootSpan ℤ) (hμ : μ - ν ∈ P.rootSpan ℤ) (hlam : lam - ν ∈ P.rootSpan ℤ)
    (hγμ : dominanceLE b γ μ) (hγlam : dominanceLE b γ lam) :
    dominanceLE b γ (cosetMeet b ν μ lam) := by
  rw [dominanceLE_iff_forall_repr_le b hγ (cosetMeet_sub_mem_rootSpan b hμ hlam)]
  intro i
  rw [repr_cosetMeet_sub b hμ hlam]
  exact le_min ((dominanceLE_iff_forall_repr_le b hγ hμ).mp hγμ i)
    ((dominanceLE_iff_forall_repr_le b hγ hlam).mp hγlam i)

end CosetMeet

variable [P.IsRootSystem] [P.IsCrystallographic] (b : P.Base)

omit [P.IsRootSystem] in
/-- **Componentwise minimum preserves dominant cosets**: for `μ, λ ∈ dominantCoset b ν`, their
componentwise minimum `cosetMeet b ν μ λ` also belongs to `dominantCoset b ν`. -/
theorem cosetMeet_mem_dominantCoset [Finite ι] {ν μ lam : M}
    (hμ : μ ∈ dominantCoset b ν) (hlam : lam ∈ dominantCoset b ν) :
    cosetMeet b ν μ lam ∈ dominantCoset b ν := by
  obtain ⟨hμ_span, hμ_dom⟩ := hμ
  obtain ⟨hlam_span, hlam_dom⟩ := hlam
  set ξ := cosetMeet b ν μ lam with hξ_def
  have hξ_span : ξ - ν ∈ P.rootSpan ℤ := cosetMeet_sub_mem_rootSpan b hμ_span hlam_span
  refine ⟨hξ_span, ?_⟩
  have hξ_w : ξ ∈ P.weightLattice := by
    have hsub : ξ - μ = (ξ - ν) - (μ - ν) := by abel
    have h1 : ξ - μ ∈ P.weightLattice :=
      P.rootSpan_le_weightLattice (hsub ▸ Submodule.sub_mem _ hξ_span hμ_span)
    simpa [sub_add_cancel] using Submodule.add_mem _ h1 hμ_dom.mem_weightLattice
  rw [isDominantIntegral_iff_forall_weightCorootInt_nonneg P b hξ_w]
  intro j hj
  let j₀ : b.support := ⟨j, hj⟩
  let cξ := (simpleRootSpanBasis b).repr ⟨ξ - ν, hξ_span⟩
  let cμ := (simpleRootSpanBasis b).repr ⟨μ - ν, hμ_span⟩
  let clam := (simpleRootSpanBasis b).repr ⟨lam - ν, hlam_span⟩
  have hpair_nonpos : ∀ (θ : M) (hθ_span : θ - ν ∈ P.rootSpan ℤ) (hθ_dom : b.IsDominantIntegral θ),
      dominanceLE b ξ θ →
      (simpleRootSpanBasis b).repr ⟨ξ - ν, hξ_span⟩ j₀ =
        (simpleRootSpanBasis b).repr ⟨θ - ν, hθ_span⟩ j₀ →
      0 ≤ weightCorootInt P j ⟨ξ, hξ_w⟩ := fun θ hθ_span hθ_dom hθξ_le hj0 ↦ by
    classical
    have hsub_span : θ - ξ ∈ P.rootSpan ℤ := by
      have heq : θ - ξ = (θ - ν) - (ξ - ν) := by abel
      exact heq ▸ Submodule.sub_mem _ hθ_span hξ_span
    have hsub_sum : θ - ξ =
        ∑ i ∈ Finset.univ.erase j₀,
          ((simpleRootSpanBasis b).repr ⟨θ - ν, hθ_span⟩ i - cξ i) • P.root i := by
      have hθξ : (⟨θ - ξ, hsub_span⟩ : P.rootSpan ℤ) = ⟨θ - ν, hθ_span⟩ - ⟨ξ - ν, hξ_span⟩ := by
        ext; simp
      have hrepr := congrArg Subtype.val ((simpleRootSpanBasis b).sum_repr ⟨θ - ξ, hsub_span⟩)
      simp only [Submodule.coe_sum, SetLike.val_smul, coe_simpleRootSpanBasis] at hrepr
      rw [← hrepr, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hj0_zero : (simpleRootSpanBasis b).repr ⟨θ - ξ, hsub_span⟩ j₀ = 0 := by
        rw [hθξ, map_sub, Finsupp.coe_sub, Pi.sub_apply, hj0, sub_self]
      simp only [hj0_zero, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hθξ, map_sub, Finsupp.coe_sub, Pi.sub_apply]
    have hdiff_nonneg : ∀ i : b.support,
        0 ≤ (simpleRootSpanBasis b).repr ⟨θ - ν, hθ_span⟩ i - cξ i := by
      intro i
      have hle := (dominanceLE_iff_forall_repr_le b hξ_span hθ_span).mp hθξ_le i
      dsimp only [cξ]
      omega
    have hcor_le : weightCorootInt P j ⟨θ - ξ, P.rootSpan_le_weightLattice hsub_span⟩ ≤ 0 := by
      have hsub_eq : (⟨θ - ξ, P.rootSpan_le_weightLattice hsub_span⟩ : P.weightLattice) =
          ∑ i ∈ Finset.univ.erase j₀,
            ((simpleRootSpanBasis b).repr ⟨θ - ν, hθ_span⟩ i - cξ i) •
              ⟨P.root i, P.root_mem_weightLattice i⟩ := by
        ext
        simp only [Submodule.coe_sum, SetLike.val_smul]
        exact hsub_sum
      rw [hsub_eq, map_sum]
      refine Finset.sum_nonpos fun i hi ↦ ?_
      rw [map_zsmul, Int.zsmul_eq_mul, weightCorootInt_root]
      have hcart : P.pairingIn ℤ i.1 j₀.1 ≤ 0 :=
        b.cartanMatrix_le_zero_of_ne i j₀ (Finset.ne_of_mem_erase hi)
      exact mul_nonpos_of_nonneg_of_nonpos (hdiff_nonneg i) hcart
    have hθ_nonneg : 0 ≤ weightCorootInt P j ⟨θ, hθ_dom.mem_weightLattice⟩ :=
      (isDominantIntegral_iff_forall_weightCorootInt_nonneg P b hθ_dom.mem_weightLattice).mp
        hθ_dom j hj
    have hsub_add : (⟨θ, hθ_dom.mem_weightLattice⟩ : P.weightLattice) - ⟨ξ, hξ_w⟩ =
        ⟨θ - ξ, P.rootSpan_le_weightLattice hsub_span⟩ := by
      ext; rfl
    have hsub_map : weightCorootInt P j ⟨θ, hθ_dom.mem_weightLattice⟩ -
        weightCorootInt P j ⟨ξ, hξ_w⟩ ≤ 0 := by
      rw [← map_sub, hsub_add]
      exact hcor_le
    omega
  rcases min_cases (cμ j₀) (clam j₀) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · exact hpair_nonpos μ hμ_span hμ_dom (cosetMeet_le_left b hμ_span hlam_span)
      (by rw [repr_cosetMeet_sub b hμ_span hlam_span j₀, hmin])
  · exact hpair_nonpos lam hlam_span hlam_dom (cosetMeet_le_right b hμ_span hlam_span)
      (by rw [repr_cosetMeet_sub b hμ_span hlam_span j₀, hmin])

/-- **Existence of common upper bounds in dominant cosets**: any `μ, λ ∈ dominantCoset b ν` admit
a common upper bound `γ₀ ∈ dominantCoset b ν`. -/
theorem exists_common_upperBound_dominantCoset [Finite ι] {ν μ lam : M}
    (hμ : μ ∈ dominantCoset b ν) (hlam : lam ∈ dominantCoset b ν) :
    ∃ γ₀ ∈ dominantCoset b ν, dominanceLE b μ γ₀ ∧ dominanceLE b lam γ₀ := by
  obtain ⟨hμ_span, hμ_dom⟩ := hμ
  obtain ⟨hlam_span, hlam_dom⟩ := hlam
  obtain ⟨η₀, hη₀_span, hη₀_dom, hη₀_cone, hη₀_pos⟩ :=
    exists_strictlyPos_dominantIntegral_mem_rootSpan b
  let N : ℕ := Finset.univ.sup fun i : b.support ↦
    ((simpleRootSpanBasis b).repr ⟨lam - ν, hlam_span⟩ i -
      (simpleRootSpanBasis b).repr ⟨μ - ν, hμ_span⟩ i).toNat
  let γ₀ : M := μ + N • η₀
  have hγ₀_span : γ₀ - ν ∈ P.rootSpan ℤ := by
    have heq : γ₀ - ν = (μ - ν) + (N : ℤ) • η₀ := by
      simp [γ₀, natCast_zsmul]
      abel
    rw [heq]
    exact Submodule.add_mem _ hμ_span (Submodule.smul_mem _ (N : ℤ) hη₀_span)
  have hγ₀_dom : b.IsDominantIntegral γ₀ :=
    isDominantIntegral_add P b hμ_dom (isDominantIntegral_nsmul P b hη₀_dom N)
  refine ⟨γ₀, ⟨hγ₀_span, hγ₀_dom⟩, ?_, ?_⟩
  · rw [dominanceLE_iff]
    simpa [γ₀] using AddSubmonoid.nsmul_mem (TauCeti.posRootCone P b) hη₀_cone N
  · rw [dominanceLE_iff_forall_repr_le b hlam_span hγ₀_span]
    intro i
    have hN : (simpleRootSpanBasis b).repr ⟨lam - ν, hlam_span⟩ i -
        (simpleRootSpanBasis b).repr ⟨μ - ν, hμ_span⟩ i ≤ (N : ℤ) := by
      have hle : ((simpleRootSpanBasis b).repr ⟨lam - ν, hlam_span⟩ i -
          (simpleRootSpanBasis b).repr ⟨μ - ν, hμ_span⟩ i).toNat ≤ N :=
        Finset.le_sup (f := fun j : b.support ↦
          ((simpleRootSpanBasis b).repr ⟨lam - ν, hlam_span⟩ j -
            (simpleRootSpanBasis b).repr ⟨μ - ν, hμ_span⟩ j).toNat) (Finset.mem_univ i)
      omega
    have hsplit : (⟨γ₀ - ν, hγ₀_span⟩ : P.rootSpan ℤ) =
        ⟨μ - ν, hμ_span⟩ + (N : ℤ) • ⟨η₀, hη₀_span⟩ := by
      ext; simp [γ₀, natCast_zsmul, add_sub_right_comm]
    rw [hsplit, map_add, map_zsmul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have h1 : 1 ≤ (simpleRootSpanBasis b).repr ⟨η₀, hη₀_span⟩ i := hη₀_pos hη₀_span i
    have hNmul : (N : ℤ) ≤ (N : ℤ) * (simpleRootSpanBasis b).repr ⟨η₀, hη₀_span⟩ i :=
      le_mul_of_one_le_right (Int.natCast_nonneg N) h1
    omega

omit [P.IsRootSystem] in
private lemma exists_finset_meet_dominantCoset [Finite ι] (ν : M) (s : Finset M)
    (hs_ne : s.Nonempty) (hs_mem : ∀ γ ∈ s, γ ∈ dominantCoset b ν) :
    ∃ δ ∈ dominantCoset b ν, (∀ γ ∈ s, dominanceLE b δ γ) ∧
      ∀ η ∈ dominantCoset b ν, (∀ γ ∈ s, dominanceLE b η γ) → dominanceLE b η δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs_ne
  | @insert a s ha ih =>
    by_cases hs0 : s = ∅
    · subst hs0
      refine ⟨a, hs_mem a (by simp), fun γ hγ ↦ ?_, fun η _ hη ↦ hη a (by simp)⟩
      rw [Finset.mem_singleton.mp hγ]
      exact dominanceLE_refl b a
    · have hs_ne' : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
      obtain ⟨δ', hδ'_mem, hδ'_le, hδ'_glb⟩ := ih hs_ne' fun γ hγ ↦ hs_mem γ (by simp [hγ])
      have ha_mem : a ∈ dominantCoset b ν := hs_mem a (by simp)
      refine ⟨cosetMeet b ν a δ', cosetMeet_mem_dominantCoset b ha_mem hδ'_mem, fun γ hγ ↦ ?_,
        fun η hη_mem hη ↦ ?_⟩
      · rcases Finset.mem_insert.mp hγ with rfl | hγs
        · exact cosetMeet_le_left b ha_mem.1 hδ'_mem.1
        · exact dominanceLE_trans b (cosetMeet_le_right b ha_mem.1 hδ'_mem.1) (hδ'_le γ hγs)
      · exact le_cosetMeet b hη_mem.1 ha_mem.1 hδ'_mem.1 (hη a (by simp))
          (hδ'_glb η hη_mem fun γ hγ ↦ hη γ (by simp [hγ]))

/-- **Existence of joins in dominant cosets**: for any `μ, λ ∈ dominantCoset b ν`, the set of
common upper bounds in `dominantCoset b ν` admits a least element (join). -/
theorem exists_least_upperBound_dominantCoset [Finite ι] {ν μ lam : M}
    (hμ : μ ∈ dominantCoset b ν) (hlam : lam ∈ dominantCoset b ν) :
    ∃ δ ∈ dominantCoset b ν, dominanceLE b μ δ ∧ dominanceLE b lam δ ∧
      ∀ η ∈ dominantCoset b ν, dominanceLE b μ η → dominanceLE b lam η → dominanceLE b δ η := by
  classical
  obtain ⟨γ₀, hγ₀_mem, hμγ₀, hlamγ₀⟩ := exists_common_upperBound_dominantCoset b hμ hlam
  let U_set : Set M :=
    {γ : M | γ ∈ dominantCoset b ν ∧ dominanceLE b μ γ ∧ dominanceLE b lam γ ∧ dominanceLE b γ γ₀}
  have hU_fin : U_set.Finite :=
    (finite_dominance_interval b μ γ₀).subset fun γ hγ ↦ ⟨hγ.2.1, hγ.2.2.2⟩
  let U : Finset M := hU_fin.toFinset
  have hU_mem : ∀ γ : M, γ ∈ U ↔ γ ∈ U_set := fun γ ↦ hU_fin.mem_toFinset
  have hγ₀_U : γ₀ ∈ U := (hU_mem γ₀).mpr ⟨hγ₀_mem, hμγ₀, hlamγ₀, dominanceLE_refl b γ₀⟩
  obtain ⟨δ, hδ_mem, hδ_le, hδ_glb⟩ :=
    exists_finset_meet_dominantCoset b ν U ⟨γ₀, hγ₀_U⟩ fun γ hγ ↦ ((hU_mem γ).mp hγ).1
  refine ⟨δ, hδ_mem, ?_, ?_, fun η hη_mem hμη hlamη ↦ ?_⟩
  · exact hδ_glb μ hμ fun γ hγ ↦ ((hU_mem γ).mp hγ).2.1
  · exact hδ_glb lam hlam fun γ hγ ↦ ((hU_mem γ).mp hγ).2.2.1
  · let ξ := cosetMeet b ν η γ₀
    have hξ_mem : ξ ∈ dominantCoset b ν := cosetMeet_mem_dominantCoset b hη_mem hγ₀_mem
    have hξ_U : ξ ∈ U := (hU_mem ξ).mpr ⟨hξ_mem,
      le_cosetMeet b hμ.1 hη_mem.1 hγ₀_mem.1 hμη hμγ₀,
      le_cosetMeet b hlam.1 hη_mem.1 hγ₀_mem.1 hlamη hlamγ₀,
      cosetMeet_le_right b hη_mem.1 hγ₀_mem.1⟩
    exact dominanceLE_trans b (hδ_le ξ hξ_U) (cosetMeet_le_left b hη_mem.1 hγ₀_mem.1)

/-- Join operation on `dominantCoset b ν` (defaulting to `0` outside the coset). -/
noncomputable def cosetJoin [Finite ι] (ν μ lam : M) : M := by
  classical
  exact if h : μ ∈ dominantCoset b ν ∧ lam ∈ dominantCoset b ν then
    (exists_least_upperBound_dominantCoset b h.1 h.2).choose
  else 0

/-- `cosetJoin b ν μ λ` belongs to `dominantCoset b ν`. -/
theorem cosetJoin_mem_dominantCoset [Finite ι] {ν μ lam : M}
    (hμ : μ ∈ dominantCoset b ν) (hlam : lam ∈ dominantCoset b ν) :
    cosetJoin b ν μ lam ∈ dominantCoset b ν := by
  classical
  simpa [cosetJoin, hμ, hlam] using (exists_least_upperBound_dominantCoset b hμ hlam).choose_spec.1

/-- `μ ≤_b cosetJoin b ν μ λ` on `dominantCoset b ν`. -/
theorem left_le_cosetJoin [Finite ι] {ν μ lam : M}
    (hμ : μ ∈ dominantCoset b ν) (hlam : lam ∈ dominantCoset b ν) :
    dominanceLE b μ (cosetJoin b ν μ lam) := by
  classical
  simpa [cosetJoin, hμ, hlam] using
    (exists_least_upperBound_dominantCoset b hμ hlam).choose_spec.2.1

/-- `λ ≤_b cosetJoin b ν μ λ` on `dominantCoset b ν`. -/
theorem right_le_cosetJoin [Finite ι] {ν μ lam : M}
    (hμ : μ ∈ dominantCoset b ν) (hlam : lam ∈ dominantCoset b ν) :
    dominanceLE b lam (cosetJoin b ν μ lam) := by
  classical
  simpa [cosetJoin, hμ, hlam] using
    (exists_least_upperBound_dominantCoset b hμ hlam).choose_spec.2.2.1

/-- `cosetJoin b ν μ λ` is the least upper bound of `μ` and `λ` in `dominantCoset b ν`. -/
theorem cosetJoin_le [Finite ι] {ν μ lam η : M}
    (hμ : μ ∈ dominantCoset b ν) (hlam : lam ∈ dominantCoset b ν) (hη : η ∈ dominantCoset b ν)
    (hμη : dominanceLE b μ η) (hlamη : dominanceLE b lam η) :
    dominanceLE b (cosetJoin b ν μ lam) η := by
  classical
  simpa [cosetJoin, hμ, hlam] using
    (exists_least_upperBound_dominantCoset b hμ hlam).choose_spec.2.2.2 η hη hμη hlamη

/-- **Stembridge's dominant-coset lattice theorem**: every dominant coset `dominantCoset b ν`
carries a lattice structure under the dominance order `dominanceLE b`, whose meet is given by
`cosetMeet b ν` (componentwise minimum in simple-root coordinates) and whose join is
`cosetJoin b ν`. -/
@[expose, instance_reducible]
noncomputable def dominantCosetLattice [Finite ι] (ν : M) : Lattice ↥(dominantCoset b ν) where
  le x y := dominanceLE b x.1 y.1
  lt x y := dominanceLT b x.1 y.1
  le_refl x := dominanceLE_refl b x.1
  le_trans _ _ _ := dominanceLE_trans b
  le_antisymm x y hxy hyx := Subtype.ext (dominanceLE_antisymm b hxy hyx)
  lt_iff_le_not_ge x y := by
    constructor
    · rintro ⟨hxy, hne⟩
      exact ⟨hxy, fun hyx ↦ hne (dominanceLE_antisymm b hxy hyx)⟩
    · rintro ⟨hxy, hnot⟩
      exact ⟨hxy, fun heq ↦ hnot (heq ▸ dominanceLE_refl b x.1)⟩
  inf x y := ⟨cosetMeet b ν x.1 y.1, cosetMeet_mem_dominantCoset b x.2 y.2⟩
  inf_le_left x y :=
    cosetMeet_le_left b ((mem_dominantCoset b).mp x.2).1 ((mem_dominantCoset b).mp y.2).1
  inf_le_right x y :=
    cosetMeet_le_right b ((mem_dominantCoset b).mp x.2).1 ((mem_dominantCoset b).mp y.2).1
  le_inf z x y hzx hzy := le_cosetMeet b ((mem_dominantCoset b).mp z.2).1
    ((mem_dominantCoset b).mp x.2).1 ((mem_dominantCoset b).mp y.2).1 hzx hzy
  sup x y := ⟨cosetJoin b ν x.1 y.1, cosetJoin_mem_dominantCoset b x.2 y.2⟩
  le_sup_left x y := left_le_cosetJoin b x.2 y.2
  le_sup_right x y := right_le_cosetJoin b x.2 y.2
  sup_le x y z hxz hyz := cosetJoin_le b x.2 y.2 z.2 hxz hyz

/-- The meet operation in `dominantCosetLattice b ν` coincides on underlying weights with
`cosetMeet b ν`. -/
theorem dominantCosetLattice_inf_coe [Finite ι] (ν : M) (x y : ↥(dominantCoset b ν)) :
    (((dominantCosetLattice b ν).inf x y : ↥(dominantCoset b ν)) : M) =
      cosetMeet b ν x.1 y.1 := rfl

end CosetLattice

section TypeARemark

/-- **Non-coincidence of joins with componentwise maxima**: in the rational `A₃` root system
with `ν = 0`, the weights `λ = 3 α₀ + 2 α₁ + α₂ = 4 ϖ₀` and `μ = α₀ + 2 α₁ + 3 α₂ = 4 ϖ₂` both
belong to `dominantCoset b 0`, whereas their componentwise maximum `3 α₀ + 2 α₁ + 3 α₂` in
simple-root coordinates is not dominant integral (its pairing with `α₁^∨` equals `-2`). -/
theorem join_ne_compMax_A_three :
    let ht : (TauCeti.DynkinType.A 3).Valid := by decide
    let P := (TauCeti.DynkinType.A 3).rationalRootSystem ht
    let b := (TauCeti.DynkinType.A 3).rationalBase ht
    let e := (TauCeti.DynkinType.A 3).simpleSupportEquiv ht
    let idx0 : Fin (TauCeti.DynkinType.A 3).rank :=
      Fin.cast (TauCeti.DynkinType.rank_A 3).symm ⟨0, by decide⟩
    let idx1 : Fin (TauCeti.DynkinType.A 3).rank :=
      Fin.cast (TauCeti.DynkinType.rank_A 3).symm ⟨1, by decide⟩
    let idx2 : Fin (TauCeti.DynkinType.A 3).rank :=
      Fin.cast (TauCeti.DynkinType.rank_A 3).symm ⟨2, by decide⟩
    let lam : Fin (TauCeti.DynkinType.A 3).rank → ℚ :=
      (3 : ℤ) • P.root (e idx0).1 + (2 : ℤ) • P.root (e idx1).1 +
        (1 : ℤ) • P.root (e idx2).1
    let mu : Fin (TauCeti.DynkinType.A 3).rank → ℚ :=
      (1 : ℤ) • P.root (e idx0).1 + (2 : ℤ) • P.root (e idx1).1 +
        (3 : ℤ) • P.root (e idx2).1
    let compMax : Fin (TauCeti.DynkinType.A 3).rank → ℚ :=
      (3 : ℤ) • P.root (e idx0).1 + (2 : ℤ) • P.root (e idx1).1 +
        (3 : ℤ) • P.root (e idx2).1
    lam ∈ dominantCoset b 0 ∧ mu ∈ dominantCoset b 0 ∧
      P.coroot' (e idx1).1 compMax = -2 ∧
      ¬ b.IsDominantIntegral compMax ∧
      cosetJoin b 0 lam mu ≠ compMax := by
  intro ht P b e idx0 idx1 idx2 lam mu compMax
  have hlam_span : lam - 0 ∈ P.rootSpan ℤ := by
    rw [sub_zero]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hmu_span : mu - 0 ∈ P.rootSpan ℤ := by
    rw [sub_zero]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hpair_eq : ∀ i j : Fin 3,
      P.coroot' (e (Fin.cast (TauCeti.DynkinType.rank_A 3).symm j)).1
          (P.root (e (Fin.cast (TauCeti.DynkinType.rank_A 3).symm i)).1) =
        (CartanMatrix.A 3 i j : ℚ) := fun i j ↦ by
    let ci := Fin.cast (TauCeti.DynkinType.rank_A 3).symm i
    let cj := Fin.cast (TauCeti.DynkinType.rank_A 3).symm j
    have h1 := P.algebraMap_pairingIn ℤ (e ci).1 (e cj).1
    have h2 : P.pairingIn ℤ (e ci).1 (e cj).1 = b.cartanMatrix (e ci) (e cj) :=
      (RootPairing.Base.cartanMatrixIn_def ℤ b (e ci) (e cj)).symm
    have h3 : b.cartanMatrix (e ci) (e cj) = (TauCeti.DynkinType.A 3).cartanMatrix ci cj :=
      TauCeti.DynkinType.cartanMatrix_rationalBase (TauCeti.DynkinType.A 3) ht ci cj
    rw [P.root_coroot'_eq_pairing, ← h1, h2, h3, TauCeti.DynkinType.cartanMatrix_A]
    rfl
  have hlam_dom : b.IsDominantIntegral lam := by
    rw [RootPairing.Base.isDominantIntegral_iff b]
    intro k hk
    obtain ⟨j', hj⟩ := e.surjective ⟨k, hk⟩
    let j : Fin 3 := Fin.cast (TauCeti.DynkinType.rank_A 3) j'
    have hj' : Fin.cast (TauCeti.DynkinType.rank_A 3).symm j = j' := Fin.ext rfl
    have hkj : k = (e (Fin.cast (TauCeti.DynkinType.rank_A 3).symm j)).1 := by
      rw [hj', hj]
    rw [hkj]
    have hval : P.coroot' (e (Fin.cast (TauCeti.DynkinType.rank_A 3).symm j)).1 lam =
        3 * (CartanMatrix.A 3 ⟨0, by decide⟩ j : ℚ) +
        2 * (CartanMatrix.A 3 ⟨1, by decide⟩ j : ℚ) +
        1 * (CartanMatrix.A 3 ⟨2, by decide⟩ j : ℚ) := by
      dsimp only [lam, idx0, idx1, idx2]
      rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul, hpair_eq, hpair_eq, hpair_eq]
      norm_num
    rw [hval]
    clear_value j
    fin_cases j <;> norm_num [CartanMatrix.A]
    · exact ⟨4, by norm_num⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  have hmu_dom : b.IsDominantIntegral mu := by
    rw [RootPairing.Base.isDominantIntegral_iff b]
    intro k hk
    obtain ⟨j', hj⟩ := e.surjective ⟨k, hk⟩
    let j : Fin 3 := Fin.cast (TauCeti.DynkinType.rank_A 3) j'
    have hj' : Fin.cast (TauCeti.DynkinType.rank_A 3).symm j = j' := Fin.ext rfl
    have hkj : k = (e (Fin.cast (TauCeti.DynkinType.rank_A 3).symm j)).1 := by
      rw [hj', hj]
    rw [hkj]
    have hval : P.coroot' (e (Fin.cast (TauCeti.DynkinType.rank_A 3).symm j)).1 mu =
        1 * (CartanMatrix.A 3 ⟨0, by decide⟩ j : ℚ) +
        2 * (CartanMatrix.A 3 ⟨1, by decide⟩ j : ℚ) +
        3 * (CartanMatrix.A 3 ⟨2, by decide⟩ j : ℚ) := by
      dsimp only [mu, idx0, idx1, idx2]
      rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul, hpair_eq, hpair_eq, hpair_eq]
      norm_num
    rw [hval]
    clear_value j
    fin_cases j <;> norm_num [CartanMatrix.A]
    · exact ⟨0, by norm_num⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨4, by norm_num⟩
  have hcomp_val : P.coroot' (e idx1).1 compMax = -2 := by
    dsimp only [compMax, idx0, idx1, idx2]
    rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul, hpair_eq, hpair_eq, hpair_eq]
    norm_num [CartanMatrix.A]
  have hcomp_not_dom : ¬ b.IsDominantIntegral compMax := by
    intro hdom
    obtain ⟨n, hn⟩ := (RootPairing.Base.isDominantIntegral_iff b).mp hdom
      (e idx1).1 (e idx1).2
    rw [hcomp_val] at hn
    have h0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    linarith
  have hne : cosetJoin b 0 lam mu ≠ compMax := fun heq ↦ by
    have hjoin_dom := (cosetJoin_mem_dominantCoset b ⟨hlam_span, hlam_dom⟩ ⟨hmu_span, hmu_dom⟩).2
    exact hcomp_not_dom (heq ▸ hjoin_dom)
  exact ⟨⟨hlam_span, hlam_dom⟩, ⟨hmu_span, hmu_dom⟩, hcomp_val, hcomp_not_dom, hne⟩

end TypeARemark

end PaperLib.RootSystem

