/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.BasePolytope
public import PaperLib.Combinatorics.Matroid.Rank
public import PaperLib.Combinatorics.Matroid.Union.EdmondsUnion
public import PaperLib.Combinatorics.Polymatroid.BasePolymatroid
public import PaperLib.Combinatorics.Polymatroid.Basic
public import PaperLib.Combinatorics.Polymatroid.Duality
public import PaperLib.Combinatorics.Polymatroid.Slice
public import PaperLib.Optimization.Combinatorial.LovaszExtension

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Matroid–Polymatroid Equivalences, Base Polytopes, Greedy Optimality, and Lovász Convexity

Cross-stack interoperability bridges unifying finite matroids, unit-capacity integer polymatroids,
signed integer `BasePolymatroid`s, real matroid `BasePolytope`s, Edmonds' polymatroid greedy
optimization, Edmonds–Nash-Williams matroid union rank polymatroids, and Lovász's unit-cube
submodularity–convexity theorem.

## Main declarations

* `Optimization.Submodular.PolymatroidInterop.matroidRankToPolymatroid`,
  `Optimization.Submodular.PolymatroidInterop.matroidRank_toPolymatroid`,
  `Optimization.Submodular.PolymatroidInterop.matroidRank_isPolymatroidFn`,
  `Optimization.Submodular.PolymatroidInterop.indexedUnion_toPolymatroid_rank_attainment`:
  canonical embedding of finite matroids into `Polymatroid α`, real `IsPolymatroidFn` bridge, and
  attained Edmonds–Nash-Williams rank bounds for indexed matroid unions.
* `Optimization.Submodular.PolymatroidInterop.unitCapPolymatroidEquivMatroid`,
  `Optimization.Submodular.PolymatroidInterop.unitCapPolymatroid_equiv_matroid`,
  `Optimization.Submodular.PolymatroidInterop.matroidRank_toPolymatroid_dual`,
  `Optimization.Submodular.PolymatroidInterop.matroidRank_toPolymatroid_delete`,
  `Optimization.Submodular.PolymatroidInterop.matroidRank_toPolymatroid_contract`,
  `Optimization.Submodular.PolymatroidInterop.unitCapPolymatroid_toMatroid_dual`,
  `Optimization.Submodular.PolymatroidInterop.unitCapPolymatroid_toMatroid_delete`,
  `Optimization.Submodular.PolymatroidInterop.unitCapPolymatroid_toMatroid_contract`:
  exact bijection between finite matroids and `{0, 1}`-unit-capacity polymatroids commuting with
  Whitney/`1`-duality, deletion, and contraction.
* `Optimization.Submodular.PolymatroidInterop.basePolytope_eq_convexHull_toBasePolymatroid`,
  `Optimization.Submodular.PolymatroidInterop.basePolytope_eq_basePolyhedron`,
  `Optimization.Submodular.PolymatroidInterop.basePolytope_eq_basePolymatroid_bridge`:
  exact equality on `[Fintype α]` between the vertex-hull `Matroid.basePolytope`, the convex hull
  of the integer bases of `Matroid.toBasePolymatroid`, and Edmonds' linear-inequality
  `basePolyhedron` (proved via geometric Hahn–Banach separation and greedy integrality).
* `Optimization.Submodular.PolymatroidInterop.basePolymatroidGreedyBase`,
  `Optimization.Submodular.PolymatroidInterop.basePolymatroidGreedyBase_mem_basesFinset`,
  `Optimization.Submodular.PolymatroidInterop.edmondsGreedy_maximizes_basePolymatroid`,
  `Optimization.Submodular.PolymatroidInterop.exists_isBase_maximizes_basePolymatroid`:
  Edmonds' greedy linear-optimization optimality over any signed integer `BasePolymatroid α`
  (simultaneously over integer bases and over the real base polyhedron).
* `Optimization.Submodular.PolymatroidInterop.lovaszExtension_convex_iff_submodular`,
  `Optimization.Submodular.PolymatroidInterop.lovaszExtension_convex_unitCube_iff_univ`:
  Lovász's theorem characterizing submodularity of a normalized set function $f$ by convexity of
  its Lovász extension $f^L$ on the unit cube $[0, 1]^E$.
* `Optimization.Submodular.PolymatroidInterop.unifTwoThree_basePolytope_interior_witness`,
  `Optimization.Submodular.PolymatroidInterop.twoPolymatroid_not_unitCap_witness`:
  fractional base-polytope witness on $U_{2, 3}$ and strict separation between $2$-polymatroids and
  matroid rank polymatroids.
-/

@[expose] public section

open Finset Set
open scoped BigOperators Matroid

namespace Optimization.Submodular.PolymatroidInterop

/-! ### 1. Matroid Rank to Polymatroid and Matroid Union Rank Bridges -/

section MatroidRankToPolymatroid

/-- Canonical `Polymatroid α` associated with the natural-number rank function of a finite matroid
`M : Matroid α`. -/
noncomputable def matroidRankToPolymatroid {α : Type*} (M : Matroid α) [M.Finite] :
    Polymatroid α :=
  Polymatroid.ofMatroid M

/-- Definitional unfolding of `matroidRankToPolymatroid`. -/
lemma matroidRankToPolymatroid_def {α : Type*} (M : Matroid α) [M.Finite] :
    matroidRankToPolymatroid M = Polymatroid.ofMatroid M := rfl

/-- Ground set of `matroidRankToPolymatroid M`. -/
@[simp, grind =]
lemma matroidRankToPolymatroid_ground {α : Type*} (M : Matroid α) [M.Finite] :
    (matroidRankToPolymatroid M).E = M.E := rfl

/-- Subset rank of `matroidRankToPolymatroid M`. -/
@[simp, grind =]
lemma matroidRankToPolymatroid_rk {α : Type*} (M : Matroid α) [M.Finite] (X : Set α) :
    (matroidRankToPolymatroid M).rk X = M.rk X := rfl

/-- Total rank of `matroidRankToPolymatroid M`. -/
@[simp, grind =]
lemma matroidRankToPolymatroid_r {α : Type*} (M : Matroid α) [M.Finite] :
    (matroidRankToPolymatroid M).r = M.rank :=
  Polymatroid.ofMatroid_r M

/-- Every finite matroid induces a `{0, 1}`-unit-capacity polymatroid (`IsKPolymatroid 1`). -/
theorem matroidRankToPolymatroid_isKPolymatroid_one {α : Type*} (M : Matroid α) [M.Finite] :
    (matroidRankToPolymatroid M).IsKPolymatroid 1 :=
  Polymatroid.ofMatroid_isKPolymatroid_one M

/-- **Matroid Rank to Polymatroid Bridge**: `matroidRankToPolymatroid M` preserves ground set,
subset rank, and total rank, and satisfies unit singleton capacity `IsKPolymatroid 1`. -/
theorem matroidRank_toPolymatroid {α : Type*} (M : Matroid α) [M.Finite] :
    (matroidRankToPolymatroid M).E = M.E ∧
      (∀ X : Set α, (matroidRankToPolymatroid M).rk X = M.rk X) ∧
      (matroidRankToPolymatroid M).r = M.rank ∧
      (matroidRankToPolymatroid M).IsKPolymatroid 1 :=
  ⟨rfl, fun _ ↦ rfl, Polymatroid.ofMatroid_r M, Polymatroid.ofMatroid_isKPolymatroid_one M⟩

/-- For any matroid `M : Matroid α`, the real-valued finite-subset rank function
`S ↦ (M.rk (S : Set α) : ℝ)` is a polymatroid rank function (`IsPolymatroidFn`). -/
theorem matroidRank_isPolymatroidFn {α : Type*} [DecidableEq α] (M : Matroid α) :
    IsPolymatroidFn (fun S : Finset α ↦ (M.rk (S : Set α) : ℝ)) :=
  M.isPolymatroidFn_cast_finsetRk (K := ℝ)

/-- **Edmonds–Nash-Williams Union Rank Polymatroid Attainment**: for a finite family of finite
matroids $(M_i)_{i \in \iota}$, `matroidRankToPolymatroid (Matroid.indexedUnion M)` is a
`1`-polymatroid on $\bigcup_i E(M_i)$ whose subset rank on every $X \subseteq \bigcup_i E(M_i)$ is
bounded above by $\sum_i r_{M_i}(A) + |X \setminus A|$ for all $A \subseteq X$ and attained at some
$A_0 \subseteq X$. -/
theorem indexedUnion_toPolymatroid_rank_attainment {ι α : Type*} [Fintype ι]
    (M : ι → Matroid α) [∀ i, (M i).Finite] {X : Set α}
    (hX : X ⊆ ⋃ i, (M i).E) :
    (matroidRankToPolymatroid (Matroid.indexedUnion M)).IsKPolymatroid 1 ∧
      (∀ A ⊆ X,
        (matroidRankToPolymatroid (Matroid.indexedUnion M)).rk X ≤
          (∑ i, (matroidRankToPolymatroid (M i)).rk A) + (X \ A).ncard) ∧
      ∃ A₀ ⊆ X,
        (matroidRankToPolymatroid (Matroid.indexedUnion M)).rk X =
          (∑ i, (matroidRankToPolymatroid (M i)).rk A₀) + (X \ A₀).ncard := by
  have hXfin : X.Finite := (Set.finite_iUnion fun i ↦ (M i).ground_finite).subset hX
  have hcast : ∀ A ⊆ X,
      (((∑ i, (M i).rk A) + (X \ A).ncard : ℕ) : ℕ∞) =
        (∑ i, (M i).eRk A) + (X \ A).encard := fun A hA ↦ by
    have hAfin : A.Finite := hXfin.subset hA
    rw [Nat.cast_add, Nat.cast_sum, hXfin.sdiff.cast_ncard_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Matroid.cast_rk_eq ((M i).isRkFinite_of_finite hAfin)
  have hUfin : (Matroid.indexedUnion M).IsRkFinite X :=
    (Matroid.indexedUnion M).isRkFinite_of_finite hXfin
  refine ⟨matroidRankToPolymatroid_isKPolymatroid_one _, fun A hA ↦ ?_, ?_⟩
  · simp only [matroidRankToPolymatroid_rk]
    apply (Nat.cast_le (α := ℕ∞)).mp
    rw [hcast A hA, Matroid.cast_rk_eq hUfin]
    exact Matroid.indexedUnion_eRk_le M X A
  · obtain ⟨A₀, hA₀, heq⟩ := Matroid.exists_indexedUnion_eRk_eq M X
    refine ⟨A₀, hA₀, ?_⟩
    simp only [matroidRankToPolymatroid_rk]
    apply Nat.cast_injective (R := ℕ∞)
    rw [hcast A₀ hA₀, ← heq, Matroid.cast_rk_eq hUfin]

end MatroidRankToPolymatroid

/-! ### 2. Bijection Between Finite Matroids and Unit-Capacity Polymatroids -/

section UnitCapEquiv

/-- **Canonical Equivalence Between Unit-Capacity Polymatroids and Finite Matroids**: on any
ambient type `α`, `Polymatroid.toMatroid` and `matroidRankToPolymatroid` form mutually inverse
bijections between `{P : Polymatroid α // P.IsKPolymatroid 1}` and `{M : Matroid α // M.Finite}`. -/
noncomputable def unitCapPolymatroidEquivMatroid (α : Type*) :
    {P : Polymatroid α // P.IsKPolymatroid 1} ≃ {M : Matroid α // M.Finite} where
  toFun P := ⟨P.1.toMatroid P.2, Polymatroid.instFiniteToMatroid P.1 P.2⟩
  invFun M := ⟨@matroidRankToPolymatroid α M.1 M.2,
    @matroidRankToPolymatroid_isKPolymatroid_one α M.1 M.2⟩
  left_inv P := Subtype.ext (Polymatroid.ofMatroid_toMatroid P.1 P.2)
  right_inv M := Subtype.ext (@Polymatroid.toMatroid_ofMatroid α M.1 M.2)

/-- Forward evaluation of `unitCapPolymatroidEquivMatroid`. -/
@[simp]
lemma unitCapPolymatroidEquivMatroid_apply_coe {α : Type*}
    (P : {P : Polymatroid α // P.IsKPolymatroid 1}) :
    (unitCapPolymatroidEquivMatroid α P).1 = P.1.toMatroid P.2 := rfl

/-- Inverse evaluation of `unitCapPolymatroidEquivMatroid`. -/
@[simp]
lemma unitCapPolymatroidEquivMatroid_symm_apply_coe {α : Type*}
    (M : {M : Matroid α // M.Finite}) :
    ((unitCapPolymatroidEquivMatroid α).symm M).1 = @matroidRankToPolymatroid α M.1 M.2 := rfl

/-- **Unit-Capacity Polymatroid and Finite Matroid Bijection Bridge**:
`unitCapPolymatroidEquivMatroid α` is bijective and preserves ground sets and subset ranks. -/
theorem unitCapPolymatroid_equiv_matroid (α : Type*) :
    Function.Bijective (unitCapPolymatroidEquivMatroid α) ∧
      ∀ P : {P : Polymatroid α // P.IsKPolymatroid 1},
        (unitCapPolymatroidEquivMatroid α P).1.E = P.1.E ∧
          ∀ X : Set α, (unitCapPolymatroidEquivMatroid α P).1.rk X = P.1.rk X :=
  ⟨(unitCapPolymatroidEquivMatroid α).bijective,
    fun P ↦ ⟨Polymatroid.toMatroid_ground P.1 P.2, Polymatroid.toMatroid_rk P.1 P.2⟩⟩

/-- `matroidRankToPolymatroid` intertwines Whitney duality `M✶` with polymatroid `1`-duality
`Polymatroid.kDual`. -/
theorem matroidRank_toPolymatroid_dual {α : Type*} (M : Matroid α) [M.Finite] :
    (matroidRankToPolymatroid M).kDual (matroidRankToPolymatroid_isKPolymatroid_one M) =
      matroidRankToPolymatroid M✶ :=
  Polymatroid.kDual_ofMatroid M

/-- `matroidRankToPolymatroid` commutes with deletion of any subset `D : Set α`. -/
theorem matroidRank_toPolymatroid_delete {α : Type*} (M : Matroid α) [M.Finite] (D : Set α) :
    matroidRankToPolymatroid (M ＼ D) = (matroidRankToPolymatroid M).delete D :=
  Polymatroid.ext (by simp) fun X _ ↦ by
    rw [matroidRankToPolymatroid_rk, Matroid.delete_rk_eq, Polymatroid.delete_rk_eq_sdiff,
      matroidRankToPolymatroid_rk]

/-- `matroidRankToPolymatroid` commutes with contraction of any subset `C : Set α`. -/
theorem matroidRank_toPolymatroid_contract {α : Type*} (M : Matroid α) [M.Finite] (C : Set α) :
    matroidRankToPolymatroid (M ／ C) = (matroidRankToPolymatroid M).contract C :=
  Polymatroid.ext rfl fun X _ ↦ by
    have hM := M.contract_rk_add_rk_eq C X
    have hP := (matroidRankToPolymatroid M).contract_rk_add_rk C X
    simp only [matroidRankToPolymatroid_rk] at hP ⊢
    omega

/-- `Polymatroid.toMatroid` intertwines polymatroid `1`-duality with Whitney matroid duality. -/
theorem unitCapPolymatroid_toMatroid_dual {α : Type*} (P : Polymatroid α)
    (hP : P.IsKPolymatroid 1) :
    (P.kDual hP).toMatroid (Polymatroid.kDual_isKPolymatroid hP) = (P.toMatroid hP)✶ := by
  have heq : matroidRankToPolymatroid
      ((P.kDual hP).toMatroid (Polymatroid.kDual_isKPolymatroid hP)) =
      matroidRankToPolymatroid (P.toMatroid hP)✶ := by
    rw [matroidRankToPolymatroid_def, Polymatroid.ofMatroid_toMatroid,
      ← matroidRank_toPolymatroid_dual]
    have hof : matroidRankToPolymatroid (P.toMatroid hP) = P :=
      Polymatroid.ofMatroid_toMatroid P hP
    exact (Polymatroid.kDual_eq_iff (Polymatroid.kDual_isKPolymatroid hP)
      (Polymatroid.kDual_isKPolymatroid _)).mp (by
        rw [Polymatroid.kDual_kDual, Polymatroid.kDual_kDual, hof])
  have h1 := Polymatroid.toMatroid_ofMatroid
    ((P.kDual hP).toMatroid (Polymatroid.kDual_isKPolymatroid hP))
  have h2 := Polymatroid.toMatroid_ofMatroid (P.toMatroid hP)✶
  have hto : ∀ {Q₁ Q₂ : Polymatroid α} (h₁ : Q₁.IsKPolymatroid 1) (h₂ : Q₂.IsKPolymatroid 1),
      Q₁ = Q₂ → Q₁.toMatroid h₁ = Q₂.toMatroid h₂ := by rintro Q _ _ _ rfl; rfl
  rw [← h1, ← h2]
  exact hto _ _ heq

/-- `Polymatroid.toMatroid` commutes with deletion of any subset `D : Set α`. -/
theorem unitCapPolymatroid_toMatroid_delete {α : Type*} (P : Polymatroid α)
    (hP : P.IsKPolymatroid 1) (D : Set α) :
    (P.delete D).toMatroid (hP.delete D) = P.toMatroid hP ＼ D := by
  have heq : Polymatroid.ofMatroid ((P.delete D).toMatroid (hP.delete D)) =
      Polymatroid.ofMatroid (P.toMatroid hP ＼ D) := by
    rw [Polymatroid.ofMatroid_toMatroid, ← matroidRankToPolymatroid_def,
      matroidRank_toPolymatroid_delete, matroidRankToPolymatroid_def,
      Polymatroid.ofMatroid_toMatroid]
  have hto : ∀ {Q₁ Q₂ : Polymatroid α} (h₁ : Q₁.IsKPolymatroid 1) (h₂ : Q₂.IsKPolymatroid 1),
      Q₁ = Q₂ → Q₁.toMatroid h₁ = Q₂.toMatroid h₂ := by rintro Q _ _ _ rfl; rfl
  rw [← Polymatroid.toMatroid_ofMatroid ((P.delete D).toMatroid (hP.delete D)),
    ← Polymatroid.toMatroid_ofMatroid (P.toMatroid hP ＼ D)]
  exact hto _ _ heq

/-- `Polymatroid.toMatroid` commutes with contraction of any subset `C : Set α`. -/
theorem unitCapPolymatroid_toMatroid_contract {α : Type*} (P : Polymatroid α)
    (hP : P.IsKPolymatroid 1) (C : Set α) :
    (P.contract C).toMatroid (hP.contract C) = P.toMatroid hP ／ C := by
  have heq : Polymatroid.ofMatroid ((P.contract C).toMatroid (hP.contract C)) =
      Polymatroid.ofMatroid (P.toMatroid hP ／ C) := by
    rw [Polymatroid.ofMatroid_toMatroid, ← matroidRankToPolymatroid_def,
      matroidRank_toPolymatroid_contract, matroidRankToPolymatroid_def,
      Polymatroid.ofMatroid_toMatroid]
  have hto : ∀ {Q₁ Q₂ : Polymatroid α} (h₁ : Q₁.IsKPolymatroid 1) (h₂ : Q₂.IsKPolymatroid 1),
      Q₁ = Q₂ → Q₁.toMatroid h₁ = Q₂.toMatroid h₂ := by rintro Q _ _ _ rfl; rfl
  rw [← Polymatroid.toMatroid_ofMatroid ((P.contract C).toMatroid (hP.contract C)),
    ← Polymatroid.toMatroid_ofMatroid (P.toMatroid hP ／ C)]
  exact hto _ _ heq

end UnitCapEquiv

/-! ### 3. Equality of Matroid `BasePolytope`, `BasePolymatroid` Hull, and `basePolyhedron` -/

section BasePolytopePolymatroidBridge

private lemma realCastBases_toBasePolymatroid_eq {α : Type*} (M : Matroid α) [M.Finite] :
    ((fun (a : α → ℤ) (e : α) ↦ (a e : ℝ)) '' (M.toBasePolymatroid.basesFinset : Set (α → ℤ))) =
      (fun B : Set α ↦ Set.indicator B (1 : α → ℝ)) '' {B | M.IsBase B} := by
  classical
  ext x
  simp only [Set.mem_image, Finset.mem_coe, BasePolymatroid.mem_basesFinset_iff,
    Matroid.isBase_toBasePolymatroid_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ⟨B, hB, rfl⟩, rfl⟩
    refine ⟨(B : Set α), hB, ?_⟩
    ext e
    by_cases he : e ∈ B <;> simp [Set.indicator, he]
  · rintro ⟨B, hB, rfl⟩
    have hBfin : B.Finite := hB.finite
    refine ⟨fun e ↦ if e ∈ hBfin.toFinset then 1 else 0,
      ⟨hBfin.toFinset, by simpa using hB, rfl⟩, ?_⟩
    ext e
    by_cases he : e ∈ B <;> simp [Set.indicator, he]

/-- For every finite matroid `M : Matroid α`, the real matroid base polytope `M.basePolytope`
equals the convex hull of the real-cast integer bases in `M.toBasePolymatroid.basesFinset`. -/
theorem basePolytope_eq_convexHull_toBasePolymatroid {α : Type*} (M : Matroid α) [M.Finite] :
    M.basePolytope =
      convexHull ℝ ((fun (a : α → ℤ) (e : α) ↦ (a e : ℝ)) ''
        (M.toBasePolymatroid.basesFinset : Set (α → ℤ))) := by
  rw [Matroid.basePolytope_def, realCastBases_toBasePolymatroid_eq]

/-- **Edmonds' Matroid Base Polytope Linear-Inequality Theorem**: on a finite ambient type `α`, the
convex hull `M.basePolytope` of base indicators equals Edmonds' base polyhedron
`basePolyhedron (fun S : Finset α ↦ (M.rk (S : Set α) : ℝ))`. -/
theorem basePolytope_eq_basePolyhedron {α : Type*} [Fintype α] (M : Matroid α) :
    M.basePolytope = basePolyhedron (fun S : Finset α ↦ (M.rk (S : Set α) : ℝ)) := by
  classical
  have _ : M.Finite := ⟨Set.toFinite M.E⟩
  let fR : Finset α → ℝ := fun S ↦ (M.rk (S : Set α) : ℝ)
  have h_univ : M.rk ((Finset.univ : Finset α) : Set α) = M.rank := by
    rw [Finset.coe_univ, ← M.rk_inter_ground, Set.univ_inter, M.rk_ground]
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · refine mem_basePolyhedron_iff.mpr ⟨mem_extendedPolymatroid_iff.mpr fun S ↦
      M.sum_subset_le_rk_of_mem_basePolytope S hx, ?_⟩
    rw [h_univ]
    exact M.sum_eq_rank_of_mem_basePolytope hx
  · by_contra hx_not
    obtain ⟨L, u, hLx, hu_lt⟩ := geometric_hahn_banach_point_closed
      M.convex_basePolytope M.isCompact_basePolytope.isClosed hx_not
    let w : α → ℝ := fun e ↦ -L (Pi.single e 1)
    have hsum_eq_neg_L : ∀ z : α → ℝ, ∑ e : α, w e * z e = -L z := fun z ↦ by
      have hz_decomp : z = ∑ e : α, z e • Pi.single e (1 : ℝ) := by
        ext e
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hz_decomp]
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      dsimp only [w]
      ring
    obtain ⟨σ, hwσ⟩ := exists_equiv_antitone w
    let fZ : Finset α → ℤ := fun S ↦ (M.rk (S : Set α) : ℤ)
    have hfZ0 : fZ ∅ = 0 := by simp [fZ]
    have hfZ_mono : Monotone fZ := fun A B hAB ↦ by
      dsimp only [fZ]
      exact_mod_cast M.rk_mono (Finset.coe_subset.mpr hAB)
    have hfZ_sub : TauCeti.IsSubmodular fZ :=
      (M.isPolymatroidFn_cast_finsetRk (K := ℤ)).submodular
    let a : α → ℤ := greedyVec fZ σ
    have ha_bp : a ∈ basePolyhedron fZ := greedyVec_mem_basePolyhedron hfZ0 hfZ_sub σ
    have ha_nn : ∀ e, 0 ≤ a e := greedyVec_nonneg_of_monotone hfZ_mono σ
    have ha_zero_out : ∀ e ∉ M.toBasePolymatroid.E, a e = 0 := fun e he ↦ by
      have heM : e ∉ M.E := by simpa [Matroid.toBasePolymatroid_E] using he
      have hrk0 : M.rk ({e} : Set α) = 0 := by
        rw [← M.rk_inter_ground, show ({e} : Set α) ∩ M.E = ∅ by
          ext d
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false, not_and]
          rintro rfl
          exact heM, M.rk_empty]
      have hle : a e ≤ 0 := by
        have h1 := (mem_extendedPolymatroid_iff.mp (mem_basePolyhedron_iff.mp ha_bp).1) {e}
        simpa [fZ, hrk0] using h1
      exact le_antisymm hle (ha_nn e)
    have ha_isBase : M.toBasePolymatroid.IsBase a := by
      refine ⟨ha_zero_out, fun I _ ↦ ?_, ?_⟩
      · simpa [fZ] using (mem_extendedPolymatroid_iff.mp (mem_basePolyhedron_iff.mp ha_bp).1) I
      · have hsum_all : ∑ e ∈ M.toBasePolymatroid.E, a e = ∑ e : α, a e :=
          Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ha_zero_out e he
        rw [hsum_all, (mem_basePolyhedron_iff.mp ha_bp).2, Matroid.toBasePolymatroid_rk,
          Matroid.toBasePolymatroid_E, M.ground_finite.coe_toFinset, M.rk_ground]
        dsimp only [fZ]
        rw [h_univ]
    obtain ⟨B, hB, ha_ind⟩ := (Matroid.isBase_toBasePolymatroid_iff M).mp ha_isBase
    have hg_eq_ind : greedyVec fR σ = Set.indicator (B : Set α) (1 : α → ℝ) := by
      ext e
      have hcast : greedyVec fR σ e = (a e : ℝ) := by
        let i := σ.symm e
        have hi : σ i = e := σ.apply_symm_apply e
        rw [← hi, greedyVec_sigma]
        change fR (chainPrefix σ i.succ) - fR (chainPrefix σ i.castSucc) =
          ((greedyVec fZ σ (σ i) : ℤ) : ℝ)
        conv_rhs => rw [greedyVec_sigma]
        simp [fR, fZ]
      rw [hcast, ha_ind]
      by_cases heB : e ∈ B <;> simp [Set.indicator, heB]
    have hg_mem : greedyVec fR σ ∈ M.basePolytope :=
      hg_eq_ind ▸ M.indicator_mem_basePolytope hB
    have hfR0 : fR ∅ = 0 := by simp [fR]
    have hopt := sum_mul_le_sum_mul_greedyVec_of_mem_basePolyhedron hfR0 hwσ hx
    rw [hsum_eq_neg_L x, hsum_eq_neg_L (greedyVec fR σ)] at hopt
    have hLg : u < L (greedyVec fR σ) := hu_lt _ hg_mem
    linarith

/-- **Matroid Base Polytope and Base Polymatroid Unification Bridge**: on `[Fintype α]`, the real
matroid base polytope `M.basePolytope` coincides simultaneously with:
1. the real convex hull of `M.toBasePolymatroid.basesFinset`;
2. Edmonds' linear-inequality base polyhedron `basePolyhedron (fun S ↦ (M.rk S : ℝ))`; and
3. the intersection `polymatroid (fun S ↦ (M.rk S : ℝ)) ∩ basePolyhedron (fun S ↦ (M.rk S : ℝ))`. -/
theorem basePolytope_eq_basePolymatroid_bridge {α : Type*} [Fintype α] (M : Matroid α) :
    M.basePolytope =
        convexHull ℝ ((fun (a : α → ℤ) (e : α) ↦ (a e : ℝ)) ''
          (M.toBasePolymatroid.basesFinset : Set (α → ℤ))) ∧
      M.basePolytope = basePolyhedron (fun S : Finset α ↦ (M.rk (S : Set α) : ℝ)) ∧
      M.basePolytope = polymatroid (fun S : Finset α ↦ (M.rk (S : Set α) : ℝ)) ∩
        basePolyhedron (fun S : Finset α ↦ (M.rk (S : Set α) : ℝ)) := by
  classical
  have _ : M.Finite := ⟨Set.toFinite M.E⟩
  have hbp := basePolytope_eq_basePolyhedron M
  refine ⟨basePolytope_eq_convexHull_toBasePolymatroid M, hbp, ?_⟩
  rw [hbp, eq_comm, Set.inter_eq_right]
  exact (matroidRank_isPolymatroidFn M).basePolyhedron_subset_polymatroid

end BasePolytopePolymatroidBridge

/-! ### 4. Edmonds' Greedy Linear Optimization Over Signed `BasePolymatroid` -/

section GreedyBasePolymatroid

/-- Greedy integer base of a signed `BasePolymatroid α` along an enumeration `σ : Fin n ≃ ↥P.E`,
extended by `0` outside `P.E`. -/
noncomputable def basePolymatroidGreedyBase {α : Type*} {n : ℕ} (P : BasePolymatroid α)
    (σ : Fin n ≃ ↥P.E) (e : α) : ℤ := by
  classical
  exact if he : e ∈ P.E then
    greedyVec (fun S : Finset ↥P.E ↦ P.rk (S.map (Function.Embedding.subtype _))) σ ⟨e, he⟩
  else 0

/-- Definitional unfolding of `basePolymatroidGreedyBase` under `[DecidableEq α]`. -/
theorem basePolymatroidGreedyBase_def {α : Type*} [DecidableEq α] {n : ℕ} (P : BasePolymatroid α)
    (σ : Fin n ≃ ↥P.E) (e : α) :
    basePolymatroidGreedyBase P σ e =
      if he : e ∈ P.E then
        greedyVec (fun S : Finset ↥P.E ↦ P.rk (S.map (Function.Embedding.subtype _))) σ ⟨e, he⟩
      else 0 := by
  dsimp only [basePolymatroidGreedyBase]
  obtain rfl : Classical.decEq α = ‹DecidableEq α› := Subsingleton.elim _ _
  rfl

private lemma isSubmodular_subtype_rk {α : Type*} [DecidableEq α] (P : BasePolymatroid α) :
    TauCeti.IsSubmodular (fun S : Finset ↥P.E ↦ P.rk (S.map (Function.Embedding.subtype _))) := by
  rw [TauCeti.isSubmodular_def]
  intro X Y
  change P.rk ((X ∪ Y).map (Function.Embedding.subtype _)) +
      P.rk ((X ∩ Y).map (Function.Embedding.subtype _)) ≤
    P.rk (X.map (Function.Embedding.subtype _)) + P.rk (Y.map (Function.Embedding.subtype _))
  have hXE : X.map (Function.Embedding.subtype _) ⊆ P.E := by
    intro a ha; obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ha; exact u.2
  have hYE : Y.map (Function.Embedding.subtype _) ⊆ P.E := by
    intro a ha; obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ha; exact u.2
  have hsub := P.rk_submod' hXE hYE
    (I := (X ∩ Y).map (Function.Embedding.subtype _))
    (U := (X ∪ Y).map (Function.Embedding.subtype _))
    (fun e ↦ by
      simp only [Finset.mem_map, Finset.mem_inter, Function.Embedding.coe_subtype]
      exact ⟨fun ⟨u, ⟨huX, huY⟩, hEq⟩ ↦ ⟨⟨u, huX, hEq⟩, ⟨u, huY, hEq⟩⟩,
        fun ⟨⟨u₁, huX, h₁⟩, ⟨u₂, huY, h₂⟩⟩ ↦ by
          subst h₁
          obtain rfl : u₁ = u₂ := Subtype.ext h₂.symm
          exact ⟨u₁, ⟨huX, huY⟩, rfl⟩⟩)
    (fun e ↦ by
      simp only [Finset.mem_map, Finset.mem_union, Function.Embedding.coe_subtype]
      exact ⟨fun ⟨u, hu, hEq⟩ ↦
          hu.elim (fun h ↦ Or.inl ⟨u, h, hEq⟩) (fun h ↦ Or.inr ⟨u, h, hEq⟩),
        fun h ↦ h.elim (fun ⟨u, hu, hEq⟩ ↦ ⟨u, Or.inl hu, hEq⟩)
          (fun ⟨u, hu, hEq⟩ ↦ ⟨u, Or.inr hu, hEq⟩)⟩)
  linarith

/-- For every enumeration `σ : Fin n ≃ ↥P.E`, `basePolymatroidGreedyBase P σ` is an integer base of
`P` (`basePolymatroidGreedyBase P σ ∈ P.basesFinset`). -/
theorem basePolymatroidGreedyBase_mem_basesFinset {α : Type*} {n : ℕ} (P : BasePolymatroid α)
    (σ : Fin n ≃ ↥P.E) :
    basePolymatroidGreedyBase P σ ∈ P.basesFinset := by
  classical
  rw [BasePolymatroid.mem_basesFinset_iff]
  let fZ : Finset ↥P.E → ℤ := fun S ↦ P.rk (S.map (Function.Embedding.subtype _))
  have hfZ0 : fZ ∅ = 0 := by simp [fZ]
  have hbp := greedyVec_mem_basePolyhedron hfZ0 (isSubmodular_subtype_rk P) σ
  obtain ⟨hEP, hTot⟩ := mem_basePolyhedron_iff.mp hbp
  rw [mem_extendedPolymatroid_iff] at hEP
  have huniv_map : (Finset.univ : Finset ↥P.E).map (Function.Embedding.subtype _) = P.E := by
    rw [Finset.univ_eq_attach, Finset.attach_map_val]
  refine ⟨fun e he ↦ by simp [basePolymatroidGreedyBase_def, he], fun I hIE ↦ ?_, ?_⟩
  · let I' : Finset ↥P.E := Finset.univ.filter (fun u : ↥P.E ↦ u.1 ∈ I)
    have hmap : I'.map (Function.Embedding.subtype _) = I := by
      ext e
      simp only [I', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype]
      exact ⟨fun ⟨u, hu, hEq⟩ ↦ hEq ▸ hu, fun heI ↦ ⟨⟨e, hIE heI⟩, heI, rfl⟩⟩
    have hsum : ∑ e ∈ I, basePolymatroidGreedyBase P σ e = ∑ u ∈ I', greedyVec fZ σ u := by
      rw [← hmap, Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [basePolymatroidGreedyBase_def, u.2, fZ]
    rw [hsum, ← hmap]
    exact hEP I'
  · have hsum : ∑ e ∈ P.E, basePolymatroidGreedyBase P σ e =
        ∑ u : ↥P.E, greedyVec fZ σ u := by
      conv_lhs => rw [← huniv_map]
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [basePolymatroidGreedyBase_def, u.2, fZ]
    rw [hsum, hTot]
    dsimp only [fZ]
    rw [huniv_map]

/-- **Edmonds' Greedy Linear Optimization Over Signed `BasePolymatroid`**: for any signed integer
`BasePolymatroid α`, any real weight function `w : α → ℝ`, and any enumeration `σ : Fin n ≃ ↥P.E`
ordering `w` nonincreasingly on `P.E`, the greedy integer base `a = basePolymatroidGreedyBase P σ`
lies in `P.basesFinset` and maximizes `∑ e ∈ P.E, w e * x e` simultaneously over all integer bases
`b ∈ P.basesFinset` and over all real vectors `x` in the base polyhedron of `P`. -/
theorem edmondsGreedy_maximizes_basePolymatroid {α : Type*} {n : ℕ} (P : BasePolymatroid α)
    {w : α → ℝ} {σ : Fin n ≃ ↥P.E} (hwσ : Antitone (fun i : Fin n ↦ w (σ i).1)) :
    basePolymatroidGreedyBase P σ ∈ P.basesFinset ∧
      (∀ b ∈ P.basesFinset,
        ∑ e ∈ P.E, w e * (b e : ℝ) ≤
          ∑ e ∈ P.E, w e * (basePolymatroidGreedyBase P σ e : ℝ)) ∧
      (∀ x : α → ℝ,
        (∀ I ⊆ P.E, ∑ e ∈ I, x e ≤ (P.rk I : ℝ)) →
        ∑ e ∈ P.E, x e = (P.rk P.E : ℝ) →
        ∑ e ∈ P.E, w e * x e ≤
          ∑ e ∈ P.E, w e * (basePolymatroidGreedyBase P σ e : ℝ)) := by
  classical
  let fZ : Finset ↥P.E → ℤ := fun S ↦ P.rk (S.map (Function.Embedding.subtype _))
  let fR : Finset ↥P.E → ℝ := fun S ↦ (fZ S : ℝ)
  have hfR0 : fR ∅ = 0 := by simp [fR, fZ]
  have huniv_map : (Finset.univ : Finset ↥P.E).map (Function.Embedding.subtype _) = P.E := by
    rw [Finset.univ_eq_attach, Finset.attach_map_val]
  have hreal_opt : ∀ x : α → ℝ,
      (∀ I ⊆ P.E, ∑ e ∈ I, x e ≤ (P.rk I : ℝ)) →
      ∑ e ∈ P.E, x e = (P.rk P.E : ℝ) →
      ∑ e ∈ P.E, w e * x e ≤ ∑ e ∈ P.E, w e * (basePolymatroidGreedyBase P σ e : ℝ) := by
    intro x hx_le hx_eq
    let x' : ↥P.E → ℝ := fun u ↦ x u.1
    let w' : ↥P.E → ℝ := fun u ↦ w u.1
    have hx'_bp : x' ∈ basePolyhedron fR := by
      refine mem_basePolyhedron_iff.mpr ⟨mem_extendedPolymatroid_iff.mpr fun S ↦ ?_, ?_⟩
      · have hSE : S.map (Function.Embedding.subtype _) ⊆ P.E := by
          intro e he; obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp he; exact u.2
        have hsum : ∑ u ∈ S, x' u = ∑ e ∈ S.map (Function.Embedding.subtype _), x e := by
          rw [Finset.sum_map]; rfl
        rw [hsum]
        exact hx_le _ hSE
      · have hsum : ∑ u : ↥P.E, x' u = ∑ e ∈ P.E, x e := by
          conv_rhs => rw [← huniv_map]
          rw [Finset.sum_map]; rfl
        rw [hsum, hx_eq]
        dsimp only [fR, fZ]
        rw [huniv_map]
    have hle := sum_mul_le_sum_mul_greedyVec_of_mem_basePolyhedron hfR0
      (w := w') (σ := σ) hwσ hx'_bp
    have hL : ∑ u : ↥P.E, w' u * x' u = ∑ e ∈ P.E, w e * x e := by
      conv_rhs => rw [← huniv_map]
      rw [Finset.sum_map]; rfl
    have hR : ∑ u : ↥P.E, w' u * greedyVec fR σ u =
        ∑ e ∈ P.E, w e * (basePolymatroidGreedyBase P σ e : ℝ) := by
      conv_rhs => rw [← huniv_map]
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ congrArg (w u.1 * ·) ?_
      change greedyVec fR σ u = (basePolymatroidGreedyBase P σ u.1 : ℝ)
      rw [basePolymatroidGreedyBase_def, dite_eq_left u.2]
      let i := σ.symm u
      have hi : σ i = u := σ.apply_symm_apply u
      rw [← hi, greedyVec_sigma]
      change fR (chainPrefix σ i.succ) - fR (chainPrefix σ i.castSucc) =
        ((greedyVec fZ σ (σ i) : ℤ) : ℝ)
      conv_rhs => rw [greedyVec_sigma]
      simp [fR]
    rwa [hL, hR] at hle
  refine ⟨basePolymatroidGreedyBase_mem_basesFinset P σ, fun b hb ↦ ?_, hreal_opt⟩
  have hb' := BasePolymatroid.mem_basesFinset_iff.mp hb
  exact hreal_opt (fun e ↦ (b e : ℝ))
    (fun I hIE ↦ by exact_mod_cast hb'.sum_le_rk_of_subset hIE)
    (by exact_mod_cast hb'.sum_ground_eq_rk)

/-- For every signed `BasePolymatroid α` and every real weight function `w : α → ℝ`, there exists
an integer base `a ∈ P.basesFinset` maximizing `∑ e ∈ P.E, w e * (b e : ℝ)` over `P.basesFinset`. -/
theorem exists_isBase_maximizes_basePolymatroid {α : Type*} (P : BasePolymatroid α) (w : α → ℝ) :
    ∃ a ∈ P.basesFinset, ∀ b ∈ P.basesFinset,
      ∑ e ∈ P.E, w e * (b e : ℝ) ≤ ∑ e ∈ P.E, w e * (a e : ℝ) := by
  obtain ⟨σ, hwσ⟩ := exists_equiv_antitone (fun u : ↥P.E ↦ w u.1)
  obtain ⟨ha, hmax, _⟩ := edmondsGreedy_maximizes_basePolymatroid P hwσ
  exact ⟨basePolymatroidGreedyBase P σ, ha, hmax⟩

end GreedyBasePolymatroid

/-! ### 5. Lovász's Theorem on the Unit Cube $[0, 1]^E$ -/

section LovaszUnitCube

/-- **Lovász's Unit-Cube Convexity–Submodularity Theorem**: for a normalized set function
$f : \mathrm{Finset}\, E \to \mathbb{R}$ ($f(\emptyset) = 0$) on a finite ground set $E$, the
Lovász extension $f^L$ is convex on the unit cube $[0, 1]^E$ if and only if $f$ is submodular. -/
theorem lovaszExtension_convex_iff_submodular {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (h0 : f ∅ = 0) :
    ConvexOn ℝ (Set.pi Set.univ fun _ : E ↦ Set.Icc (0 : ℝ) 1) (lovaszExtension f) ↔
      TauCeti.IsSubmodular f := by
  refine ⟨fun hconv ↦ ?_, fun hf ↦
    (hf.convexOn_lovaszExtension h0).subset (Set.subset_univ _)
      (convex_pi fun _ _ ↦ convex_Icc 0 1)⟩
  rw [TauCeti.isSubmodular_def]
  intro S T
  let ind : Finset E → E → ℝ := fun A e ↦ if e ∈ A then 1 else 0
  have hind_mem : ∀ A : Finset E, ind A ∈ Set.pi Set.univ fun _ : E ↦ Set.Icc (0 : ℝ) 1 := by
    intro A e _
    by_cases he : e ∈ A <;> simp [ind, he]
  have hmid := hconv.2 (hind_mem S) (hind_mem T) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hscale := mul_le_mul_of_nonneg_left hmid (by norm_num : (0 : ℝ) ≤ 2)
  rw [← lovaszExtension_smul_nonneg f (by norm_num : (0 : ℝ) ≤ 2)] at hscale
  have hvec : (2 : ℝ) • ((1 / 2 : ℝ) • ind S + (1 / 2 : ℝ) • ind T) = ind S + ind T := by
    ext e; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have hrhs : (2 : ℝ) * ((1 / 2 : ℝ) • lovaszExtension f (ind S) +
      (1 / 2 : ℝ) • lovaszExtension f (ind T)) = f S + f T := by
    rw [lovaszExtension_indicator_of_map_empty h0 S, lovaszExtension_indicator_of_map_empty h0 T]
    simp only [smul_eq_mul]
    ring
  rw [hvec, hrhs] at hscale
  let g : E → ℝ := ind (S ∪ T) + ind (S ∩ T)
  have hg_eq : g = ind S + ind T := by
    ext e
    by_cases heS : e ∈ S <;> by_cases heT : e ∈ T <;> simp [g, ind, heS, heT, add_comm]
  obtain ⟨σ, hgσ⟩ := exists_equiv_antitone g
  have huσ : Antitone (ind (S ∪ T) ∘ σ) := fun i j hij ↦ by
    dsimp only [Function.comp_apply, ind]
    by_cases hj : σ j ∈ S ∪ T
    · have hi : σ i ∈ S ∪ T := by
        by_contra hnot
        have hnotI : σ i ∉ S ∩ T := fun h ↦ hnot (Finset.inter_subset_union h)
        have hgi : g (σ i) = 0 := by
          dsimp only [g, Pi.add_apply, ind]
          rw [ite_eq_right hnot, ite_eq_right hnotI, add_zero]
        have hgj : 1 ≤ g (σ j) := by
          dsimp only [g, Pi.add_apply, ind]
          rw [ite_eq_left hj]
          by_cases hjI : σ j ∈ S ∩ T <;> [rw [ite_eq_left hjI]; rw [ite_eq_right hjI]] <;> norm_num
        have hgij : g (σ j) ≤ g (σ i) := hgσ hij
        linarith
      rw [ite_eq_left hi, ite_eq_left hj]
    · rw [ite_eq_right hj]
      by_cases hi : σ i ∈ S ∪ T <;> [rw [ite_eq_left hi]; rw [ite_eq_right hi]]; norm_num
  have hiσ : Antitone (ind (S ∩ T) ∘ σ) := fun i j hij ↦ by
    dsimp only [Function.comp_apply, ind]
    by_cases hj : σ j ∈ S ∩ T
    · have hi : σ i ∈ S ∩ T := by
        by_contra hnot
        have hjU : σ j ∈ S ∪ T := Finset.inter_subset_union hj
        have hgj : g (σ j) = 2 := by
          dsimp only [g, Pi.add_apply, ind]
          rw [ite_eq_left hjU, ite_eq_left hj]
          norm_num
        have hgi : g (σ i) ≤ 1 := by
          dsimp only [g, Pi.add_apply, ind]
          rw [ite_eq_right hnot]
          by_cases hiU : σ i ∈ S ∪ T <;> [rw [ite_eq_left hiU]; rw [ite_eq_right hiU]] <;> norm_num
        have hgij : g (σ j) ≤ g (σ i) := hgσ hij
        linarith
      rw [ite_eq_left hi, ite_eq_left hj]
    · rw [ite_eq_right hj]
      by_cases hi : σ i ∈ S ∩ T <;> [rw [ite_eq_left hi]; rw [ite_eq_right hi]]; norm_num
  have hg_eval : lovaszExtension f g = f (S ∪ T) + f (S ∩ T) := by
    rw [lovaszExtension_eq_sum_greedyVec f hgσ]
    simp only [g, Pi.add_apply, add_mul, Finset.sum_add_distrib,
      ← lovaszExtension_eq_sum_greedyVec f huσ, ← lovaszExtension_eq_sum_greedyVec f hiσ,
      ind, lovaszExtension_indicator_of_map_empty h0]
  change f (S ∪ T) + f (S ∩ T) ≤ f S + f T
  linarith [hg_eq ▸ hg_eval]

/-- For a normalized set function $f : \mathrm{Finset}\, E \to \mathbb{R}$, convexity of the Lovász
extension on the unit cube $[0, 1]^E$ is equivalent to global convexity on $\mathbb{R}^E$. -/
theorem lovaszExtension_convex_unitCube_iff_univ {E : Type*} [Fintype E]
    {f : Finset E → ℝ} (h0 : f ∅ = 0) :
    ConvexOn ℝ (Set.pi Set.univ fun _ : E ↦ Set.Icc (0 : ℝ) 1) (lovaszExtension f) ↔
      ConvexOn ℝ Set.univ (lovaszExtension f) := by
  classical
  exact (lovaszExtension_convex_iff_submodular h0).trans
    (isSubmodular_iff_convexOn_lovaszExtension h0)

end LovaszUnitCube

/-! ### 6. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- **Uniform Matroid $U_{2, 3}$ Fractional Base-Polytope Witness**: on `Fin 3`, the uniform
matroid `M = Matroid.unifOn Set.univ 2` maps under `matroidRankToPolymatroid` to a `1`-polymatroid
of rank $2$, and its base polytope contains the fractional interior point $(2/3, 2/3, 2/3)$ that is
not an integer indicator vector. -/
theorem unifTwoThree_basePolytope_interior_witness :
    let M : Matroid (Fin 3) := Matroid.unifOn Set.univ 2
    let x : Fin 3 → ℝ := fun _ ↦ 2 / 3
    (matroidRankToPolymatroid M).IsKPolymatroid 1 ∧
      (matroidRankToPolymatroid M).r = 2 ∧
      x ∈ M.basePolytope ∧
      (∀ e : Fin 3, 0 < x e ∧ x e < 1) := by
  dsimp only
  let M : Matroid (Fin 3) := Matroid.unifOn Set.univ 2
  have hcard_rk : ∀ S : Finset (Fin 3), M.rk (S : Set (Fin 3)) = min S.card 2 := fun S ↦ by
    rw [Matroid.unifOn_rk_eq_of_finite (by simp)]
    simp [Set.ncard_coe_finset, min_comm]
  have hrank : M.rank = 2 := by
    have hu := hcard_rk Finset.univ
    rw [Finset.coe_univ, ← M.rk_inter_ground, Set.univ_inter, M.rk_ground, Finset.card_univ,
      Fintype.card_fin] at hu
    exact hu
  refine ⟨matroidRankToPolymatroid_isKPolymatroid_one M,
    by rw [matroidRankToPolymatroid_r]; exact hrank, ?_,
    fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  rw [basePolytope_eq_basePolyhedron M, mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]
  refine ⟨fun S ↦ ?_, ?_⟩
  · rw [hcard_rk S, Finset.sum_const, nsmul_eq_mul]
    have hle3 : S.card ≤ 3 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 3)
    rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3) with h | h | h | h <;>
      (rw [h]; norm_num)
  · rw [hcard_rk Finset.univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num

/-- **Strict Separation Witness Between $2$-Polymatroids and Matroids**: on `Fin 2`,
`Polymatroid.uniformOn Set.univ Set.finite_univ 2 3` is a genuine `2`-polymatroid of total rank $3$
that is not a `1`-polymatroid and hence does not arise from any matroid. -/
theorem twoPolymatroid_not_unitCap_witness :
    let P : Polymatroid (Fin 2) := Polymatroid.uniformOn Set.univ Set.finite_univ 2 3
    P.IsKPolymatroid 2 ∧ P.r = 3 ∧ ¬ P.IsKPolymatroid 1 := by
  dsimp only
  let P : Polymatroid (Fin 2) := Polymatroid.uniformOn Set.univ Set.finite_univ 2 3
  refine ⟨Polymatroid.uniformOn_isKPolymatroid _ _ 2 3, ?_, fun h1 ↦ ?_⟩
  · rw [Polymatroid.uniformOn_r, Set.ncard_univ, Nat.card_fin]
    decide
  · have h0 := h1 0 (Set.mem_univ 0)
    rw [Polymatroid.uniformOn_rk_of_subset _ 2 3 (Set.subset_univ _), Set.ncard_singleton] at h0
    omega

end Witnesses

end Optimization.Submodular.PolymatroidInterop
