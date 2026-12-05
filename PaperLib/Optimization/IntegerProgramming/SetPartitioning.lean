module

public import PaperLib.Optimization.IntegerProgramming.GraverEdges
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polyhedral 1-Skeletons, Quasi-Integrality, and Set-Partitioning Polyhedra

This module introduces polyhedral 1-skeleton graphs, integer-vertex 1-skeleton graphs, and
quasi-integrality of polyhedra, and proves the Trubin (1969) / Balas–Padberg (1972)
quasi-integrality theorem for set-partitioning polyhedra `{x ≥ 0 | A *ᵥ x = 1}` with `0/1`
matrix `A`. All proofs use only the standard Lean axioms.

## Main declarations

- `Optimization.polyhedronSkeletonGraph`, `Optimization.integerSkeletonGraph`,
  `Optimization.IsQuasiIntegral`: polyhedral and integer 1-skeleton graphs, quasi-integrality,
  connectedness, and equivalence with the full 1-skeleton when all extreme points are integral.
- `Matrix.mem_extremePoints_setPartitioning_eq_zero_or_one`,
  `Matrix.binary_mem_setPartitioning_mem_extremePoints`,
  `Matrix.mem_extremePoints_inter_intPoints_setPartitioning_iff`: binary characterization of
  integer extreme points of `0/1` set-partitioning polyhedra.
- `Matrix.isQuasiIntegral_setPartitioning`: Trubin's quasi-integrality theorem for every `0/1`
  set-partitioning polyhedron `A.standardPolyhedron (fun _ ↦ 1)` with `[Fintype n]`.
- `Matrix.setPartitioning_witness_fin_three_fin_four`,
  `Matrix.binary_mem_setPartitioning_not_mem_extremePoints_zero_col`,
  `Optimization.not_isQuasiIntegral_diamond_fin_two`: non-vacuity and sharpness witnesses.
-/

public section

namespace Optimization

/-- The polyhedral 1-skeleton graph on `Set.extremePoints ℝ P`, joining distinct extreme points
whose connecting closed line segment is an extreme subset of `P`. -/
def polyhedronSkeletonGraph {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) :
    SimpleGraph ↥(Set.extremePoints ℝ P) where
  Adj u v := IsPolyhedronEdge P u.1 v.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.2.2.1 rfl⟩

/-- Definitional equality for `Optimization.polyhedronSkeletonGraph`. -/
lemma polyhedronSkeletonGraph_def {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) :
    polyhedronSkeletonGraph P =
      { Adj := fun u v ↦ IsPolyhedronEdge P u.1 v.1
        symm := ⟨fun _ _ h ↦ h.symm⟩, loopless := ⟨fun _ h ↦ h.2.2.1 rfl⟩ } := by rfl

/-- Adjacency in `Optimization.polyhedronSkeletonGraph P` coincides with `IsPolyhedronEdge P`. -/
@[simp, grind =]
lemma polyhedronSkeletonGraph_adj {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}
    {u v : ↥(Set.extremePoints ℝ P)} :
    (polyhedronSkeletonGraph P).Adj u v ↔ IsPolyhedronEdge P u.1 v.1 := by rfl

/-- The integer 1-skeleton graph on `Set.extremePoints ℝ P ∩ intPoints n`, joining distinct
integer extreme points whose connecting closed line segment is an extreme subset of `P`. -/
def integerSkeletonGraph {n : Type*} (P : Set (n → ℝ)) :
    SimpleGraph ↥(Set.extremePoints ℝ P ∩ intPoints n) where
  Adj u v := IsPolyhedronEdge P u.1 v.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.2.2.1 rfl⟩

/-- Definitional equality for `Optimization.integerSkeletonGraph`. -/
lemma integerSkeletonGraph_def {n : Type*} (P : Set (n → ℝ)) :
    integerSkeletonGraph P =
      { Adj := fun u v ↦ IsPolyhedronEdge P u.1 v.1
        symm := ⟨fun _ _ h ↦ h.symm⟩, loopless := ⟨fun _ h ↦ h.2.2.1 rfl⟩ } := by rfl

/-- Adjacency in `Optimization.integerSkeletonGraph P` coincides with `IsPolyhedronEdge P`. -/
@[simp, grind =]
lemma integerSkeletonGraph_adj {n : Type*} {P : Set (n → ℝ)}
    {u v : ↥(Set.extremePoints ℝ P ∩ intPoints n)} :
    (integerSkeletonGraph P).Adj u v ↔ IsPolyhedronEdge P u.1 v.1 := by rfl

/-- A set `P ⊆ (n → ℝ)` is *quasi-integral* when its integer 1-skeleton graph
`Optimization.integerSkeletonGraph P` is preconnected. -/
def IsQuasiIntegral {n : Type*} (P : Set (n → ℝ)) : Prop :=
  (integerSkeletonGraph P).Preconnected

/-- Definitional equality for `Optimization.IsQuasiIntegral`. -/
lemma isQuasiIntegral_def {n : Type*} (P : Set (n → ℝ)) :
    IsQuasiIntegral P = (integerSkeletonGraph P).Preconnected := by rfl

/-- Characterization of `Optimization.IsQuasiIntegral P` as preconnectedness of
`Optimization.integerSkeletonGraph P`. -/
@[simp, grind =]
lemma isQuasiIntegral_iff {n : Type*} {P : Set (n → ℝ)} :
    IsQuasiIntegral P ↔ (integerSkeletonGraph P).Preconnected := by rfl

/-- When `P` is quasi-integral and possesses at least one integer extreme point, its integer
1-skeleton graph is connected. -/
theorem IsQuasiIntegral.connected {n : Type*} {P : Set (n → ℝ)}
    (hP : IsQuasiIntegral P) (hne : (Set.extremePoints ℝ P ∩ intPoints n).Nonempty) :
    (integerSkeletonGraph P).Connected :=
  { preconnected := hP, nonempty := hne.to_subtype }

/-- If every extreme point of `P` is integral, then `P` is quasi-integral if and only if its
full polyhedral 1-skeleton graph is preconnected. -/
theorem isQuasiIntegral_iff_polyhedronSkeletonGraph_preconnected {n : Type*} {P : Set (n → ℝ)}
    (hsub : Set.extremePoints ℝ P ⊆ intPoints n) :
    IsQuasiIntegral P ↔ (polyhedronSkeletonGraph P).Preconnected := by
  rw [isQuasiIntegral_iff]
  let e : integerSkeletonGraph P ≃g polyhedronSkeletonGraph P :=
    { toFun := fun u ↦ ⟨u.1, u.2.1⟩, invFun := fun u ↦ ⟨u.1, u.2, hsub u.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := by intro _ _; rfl }
  exact e.preconnected_iff

end Optimization

namespace Matrix

private lemma zero_of_col_zero_mem_extremePoints {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {u : n → ℝ}
    (hu : u ∈ Set.extremePoints ℝ (A.standardPolyhedron (fun _ ↦ (1 : ℝ))))
    {j : n} (hcol : ∀ i : m, A i j = 0) : u j = 0 := by
  classical
  by_contra hj
  have huP := hu.1; have huj_nn : 0 ≤ u j := huP.2 j
  have hupd (c : ℝ) (hc : 0 ≤ c) :
      Function.update u j c ∈ A.standardPolyhedron (fun _ ↦ (1 : ℝ)) := by
    refine ⟨funext fun i ↦ ?_, fun k ↦ ?_⟩
    · rw [← congrFun huP.1 i]; simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkj : k = j <;> simp [hkj, hcol i]
    · change 0 ≤ Function.update u j c k
      by_cases hkj : k = j
      · simpa [hkj] using hc
      · simpa [hkj] using huP.2 k
  have hx₁P := hupd (2 * u j) (by linarith)
  have hx₂P := hupd 0 le_rfl
  have hopen : u ∈ openSegment ℝ (Function.update u j (2 * u j)) (Function.update u j 0) :=
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, funext fun k ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [Function.update_of_ne hkj, show (2⁻¹ : ℝ) * u k + 2⁻¹ * u k = u k by ring]⟩
  have hxeq := congrFun (hu.2 hx₁P hx₂P hopen) j
  simp only [Function.update_self] at hxeq; exact hj (by linarith)

private lemma le_one_of_mem_setPartitioning {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    {x : n → ℝ} (hx : x ∈ A.standardPolyhedron (fun _ ↦ (1 : ℝ)))
    {i : m} {j : n} (hij : A i j = 1) : x j ≤ 1 := by
  have hterm : ∀ k : n, 0 ≤ A i k * x k := fun k ↦ by
    rcases h01 i k with hk | hk
    · simp [hk]
    · rw [hk, one_mul]; exact hx.2 k
  have hsingle := Finset.single_le_sum (fun k _ ↦ hterm k) (Finset.mem_univ j)
  rw [hij, one_mul, show (∑ k : n, A i k * x k) = 1 from congrFun hx.1 i] at hsingle; exact hsingle

/-- Every integer extreme point of a `0/1` set-partitioning polyhedron
`A.standardPolyhedron (fun _ ↦ 1)` is a `{0, 1}`-vector supported on columns with at least one
`1` entry. -/
theorem mem_extremePoints_setPartitioning_eq_zero_or_one {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) {u : n → ℝ}
    (hu : u ∈ Set.extremePoints ℝ (A.standardPolyhedron (fun _ ↦ (1 : ℝ))) ∩ intPoints n) :
    (∀ j, u j = 0 ∨ u j = 1) ∧ ∀ j, u j = 1 → ∃ i, A i j = 1 := by
  have hsupp : ∀ j, u j = 1 → ∃ i, A i j = 1 := fun j huj ↦ by
    by_contra hno; push Not at hno
    linarith [zero_of_col_zero_mem_extremePoints hu.1 fun i ↦ (h01 i j).resolve_right (hno i)]
  refine ⟨fun j ↦ ?_, hsupp⟩
  by_cases hex : ∃ i, A i j = 1
  · obtain ⟨i, hij⟩ := hex; obtain ⟨z, hz⟩ := (mem_intPoints_iff.mp hu.2) j
    have h0 : (0 : ℤ) ≤ z := by exact_mod_cast (hz ▸ hu.1.1.2 j : (0 : ℝ) ≤ (z : ℝ))
    have h1 : z ≤ (1 : ℤ) := by
      exact_mod_cast (hz ▸ le_one_of_mem_setPartitioning h01 hu.1.1 hij : (z : ℝ) ≤ 1)
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> [left; right] <;> simpa using hz.symm
  · push Not at hex
    exact Or.inl (zero_of_col_zero_mem_extremePoints hu.1 fun i ↦ (h01 i j).resolve_right (hex i))

/-- Every `{0, 1}`-vector in `A.standardPolyhedron (fun _ ↦ 1)` whose `1`-coordinates each
appear in at least one row of `A` is an integer extreme point of `A.standardPolyhedron (fun _ ↦ 1)`.
-/
theorem binary_mem_setPartitioning_mem_extremePoints {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) {u : n → ℝ}
    (huP : u ∈ A.standardPolyhedron (fun _ ↦ (1 : ℝ)))
    (hu01 : ∀ j, u j = 0 ∨ u j = 1) (hsupp : ∀ j, u j = 1 → ∃ i, A i j = 1) :
    u ∈ Set.extremePoints ℝ (A.standardPolyhedron (fun _ ↦ (1 : ℝ))) ∩ intPoints n := by
  refine ⟨⟨huP, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ funext fun j ↦ ?_⟩, ?_⟩
  · have hEq : a * x₁ j + b * x₂ j = u j := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcomb j
    rcases hu01 j with hj0 | hj1
    · rw [hj0] at hEq ⊢
      have hx₁0 : 0 ≤ x₁ j := hx₁.2 j; have hx₂0 : 0 ≤ x₂ j := hx₂.2 j; nlinarith
    · rw [hj1] at hEq ⊢; obtain ⟨i, hij⟩ := hsupp j hj1
      have := le_one_of_mem_setPartitioning h01 hx₁ hij
      have := le_one_of_mem_setPartitioning h01 hx₂ hij; nlinarith
  · rw [mem_intPoints_iff]; intro j
    rcases hu01 j with hj0 | hj1 <;> [exact ⟨0, by simp [hj0]⟩; exact ⟨1, by simp [hj1]⟩]

/-- Characterization of integer extreme points of a `0/1` set-partitioning polyhedron. -/
theorem mem_extremePoints_inter_intPoints_setPartitioning_iff {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) {u : n → ℝ} :
    u ∈ Set.extremePoints ℝ (A.standardPolyhedron (fun _ ↦ (1 : ℝ))) ∩ intPoints n ↔
      u ∈ A.standardPolyhedron (fun _ ↦ (1 : ℝ)) ∧
        (∀ j, u j = 0 ∨ u j = 1) ∧ ∀ j, u j = 1 → ∃ i, A i j = 1 :=
  ⟨fun hu ↦ ⟨hu.1.1, mem_extremePoints_setPartitioning_eq_zero_or_one h01 hu⟩,
    fun ⟨huP, hu01, hsupp⟩ ↦ binary_mem_setPartitioning_mem_extremePoints h01 huP hu01 hsupp⟩

section TrubinHelpers

private def spZ {n : Type*} (u v : n → ℝ) : Set n := {j | u j = 0 ∧ v j = 0}

private def spO {n : Type*} (u v : n → ℝ) : Set n := {j | u j = 1 ∧ v j = 1}

private def spJ₁ {n : Type*} (u v : n → ℝ) : Set n := {j | u j = 1 ∧ v j = 0}

private def spJ₂ {n : Type*} (u v : n → ℝ) : Set n := {j | u j = 0 ∧ v j = 1}

private def spD {n : Type*} (u v : n → ℝ) : Set n := {j | j ∈ spJ₁ u v ∨ j ∈ spJ₂ u v}

private def spFace {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (u v : n → ℝ) : Set (n → ℝ) :=
  {x ∈ A.standardPolyhedron (fun _ ↦ (1 : ℝ)) | ∀ j ∈ spZ u v, x j = 0}

private lemma isExtreme_spFace {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (u v : n → ℝ) :
    IsExtreme ℝ (A.standardPolyhedron (fun _ ↦ (1 : ℝ))) (spFace A u v) := by
  refine ⟨fun _ hx ↦ hx.1, fun x₁ hx₁ x₂ hx₂ z hz ⟨a, b, ha, hb, _, hcomb⟩ ↦ ⟨hx₁, fun j hjZ ↦ ?_⟩⟩
  have hEq : a * x₁ j + b * x₂ j = 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz.2 j hjZ] using congrFun hcomb j
  have hx₁0 : 0 ≤ x₁ j := hx₁.2 j; have hx₂0 : 0 ≤ x₂ j := hx₂.2 j; nlinarith

private lemma convex_spFace {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (u v : n → ℝ) :
    Convex ℝ (spFace A u v) := fun _ hx _ hy _ _ ha hb hab ↦
  ⟨convex_standardPolyhedron A (fun _ ↦ (1 : ℝ)) hx.1 hy.1 ha hb hab, fun j hjZ ↦ by
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2 j hjZ, hy.2 j hjZ]⟩

private lemma row_unique_one_of_binary {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
    {w : n → ℝ} (hwP : w ∈ A.standardPolyhedron (fun _ ↦ (1 : ℝ)))
    (hw01 : ∀ j, w j = 0 ∨ w j = 1) (i : m) :
    ∃ j₀ : n, A i j₀ = 1 ∧ w j₀ = 1 ∧ ∀ k, A i k = 1 → k ≠ j₀ → w k = 0 := by
  classical
  let S : Finset n := Finset.univ.filter (fun j ↦ A i j = 1 ∧ w j = 1)
  have hsum : (∑ j : n, A i j * w j) = (S.card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : A i j = 1 ∧ w j = 1
    · simp [hj]
    · rcases h01 i j with ha | ha <;> rcases hw01 j with hw | hw <;> simp_all
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp
    (show S.card = 1 by exact_mod_cast hsum.symm.trans (congrFun hwP.1 i))
  have hj₀_spec := (Finset.mem_filter.mp (hj₀.symm ▸ Finset.mem_singleton_self j₀)).2
  refine ⟨j₀, hj₀_spec.1, hj₀_spec.2, fun k hik hkj ↦ ?_⟩
  have hk_not : k ∉ S := by rw [hj₀, Finset.mem_singleton]; exact hkj
  rw [Finset.mem_filter] at hk_not
  exact (hw01 k).resolve_right fun hwk ↦ hk_not ⟨Finset.mem_univ k, hik, hwk⟩

private def spGraph {m n : Type*} (A : Matrix m n ℝ) (u v : n → ℝ) : SimpleGraph ↥(spD u v) where
  Adj a b := a ≠ b ∧ ∃ i : m, (∀ j ∈ spO u v, A i j = 0) ∧ A i a.1 = 1 ∧ A i b.1 = 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ hi ↦ ⟨hi.1, hi.2.2, hi.2.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def spVal {n : Type*} (u v x : n → ℝ) (a : ↥(spD u v)) : ℝ :=
  u a.1 * x a.1 + (1 - u a.1) * (1 - x a.1)

private def spParam {m n : Type*} (A : Matrix m n ℝ) (u v : n → ℝ)
    [DecidablePred (· ∈ spO u v)] [DecidablePred (· ∈ spD u v)] [DecidablePred (· ∈ spJ₁ u v)]
    (t : (spGraph A u v).ConnectedComponent → ℝ) (j : n) : ℝ :=
  if j ∈ spO u v then 1
  else if hj : j ∈ spD u v then
    if j ∈ spJ₁ u v then t ((spGraph A u v).connectedComponentMk ⟨j, hj⟩)
    else 1 - t ((spGraph A u v).connectedComponentMk ⟨j, hj⟩)
  else 0

private lemma spParam_affine {m n : Type*} (A : Matrix m n ℝ) (u v : n → ℝ)
    [DecidablePred (· ∈ spO u v)] [DecidablePred (· ∈ spD u v)] [DecidablePred (· ∈ spJ₁ u v)]
    {α β : ℝ} (hαβ : α + β = 1) (t₀ t₁ : (spGraph A u v).ConnectedComponent → ℝ) :
    spParam A u v (α • t₀ + β • t₁) = α • spParam A u v t₀ + β • spParam A u v t₁ := by
  ext j; simp only [spParam, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with hO hD hJ₁ <;> [linear_combination -hαβ; rfl; linear_combination -hαβ; ring]

section ScopedVars
variable {m n : Type*} [Fintype n] {A : Matrix m n ℝ} (h01 : ∀ i j, A i j = 0 ∨ A i j = 1)
  {u v : n → ℝ} (hu : u ∈ Set.extremePoints ℝ (A.standardPolyhedron (fun _ ↦ 1)) ∩ intPoints n)
  (hv : v ∈ Set.extremePoints ℝ (A.standardPolyhedron (fun _ ↦ 1)) ∩ intPoints n)
include h01 hu hv

private lemma spFace_eq_one_of_mem_spO {x : n → ℝ} (hx : x ∈ spFace A u v) {j₀ : n}
    (hj₀ : j₀ ∈ spO u v) : x j₀ = 1 := by
  classical
  have huB := mem_extremePoints_setPartitioning_eq_zero_or_one h01 hu
  have hvB := mem_extremePoints_setPartitioning_eq_zero_or_one h01 hv
  obtain ⟨i, hij₀⟩ := huB.2 j₀ hj₀.1
  obtain ⟨j₁, -, -, hrest_u⟩ := row_unique_one_of_binary h01 hu.1.1 huB.1 i
  have hj₁_eq : j₁ = j₀ := by by_contra hne; linarith [hrest_u j₀ hij₀ (Ne.symm hne), hj₀.1]
  obtain ⟨j₂, -, -, hrest_v⟩ := row_unique_one_of_binary h01 hv.1.1 hvB.1 i
  have hj₂_eq : j₂ = j₀ := by by_contra hne; linarith [hrest_v j₀ hij₀ (Ne.symm hne), hj₀.2]
  subst hj₁_eq
  have hsingle : (∑ k : n, A i k * x k) = A i j₁ * x j₁ := by
    refine Finset.sum_eq_single j₁ (fun k _ hkj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
    rcases h01 i k with hik | hik
    · simp [hik]
    · rw [hx.2 k ⟨hrest_u k hik hkj, hrest_v k hik (hj₂_eq ▸ hkj)⟩, mul_zero]
  simpa [Matrix.mulVec, dotProduct, hsingle, hij₀] using congrFun hx.1.1 i

private lemma row_disjoint_spO_spec {i : m} (hdisj : ∀ j ∈ spO u v, A i j = 0) :
    ∃ j₁ ∈ spJ₁ u v, ∃ j₂ ∈ spJ₂ u v, A i j₁ = 1 ∧ A i j₂ = 1 ∧
      (∀ k, A i k = 1 → k = j₁ ∨ k = j₂ ∨ k ∈ spZ u v) ∧
      ∀ x ∈ spFace A u v, x j₁ + x j₂ = 1 := by
  classical
  have huB := mem_extremePoints_setPartitioning_eq_zero_or_one h01 hu
  have hvB := mem_extremePoints_setPartitioning_eq_zero_or_one h01 hv
  obtain ⟨j₁, hij₁, hj₁u, hrest_u⟩ := row_unique_one_of_binary h01 hu.1.1 huB.1 i
  obtain ⟨j₂, hij₂, hj₂v, hrest_v⟩ := row_unique_one_of_binary h01 hv.1.1 hvB.1 i
  have hj₁v : v j₁ = 0 := (hvB.1 j₁).resolve_right fun hv1 ↦ by linarith [hdisj j₁ ⟨hj₁u, hv1⟩]
  have hj₂u : u j₂ = 0 := (huB.1 j₂).resolve_right fun hu1 ↦ by linarith [hdisj j₂ ⟨hu1, hj₂v⟩]
  have hne : j₁ ≠ j₂ := fun h ↦ by subst h; linarith
  refine ⟨j₁, ⟨hj₁u, hj₁v⟩, j₂, ⟨hj₂u, hj₂v⟩, hij₁, hij₂, fun k hik ↦ ?_, fun x hx ↦ ?_⟩
  · exact (eq_or_ne k j₁).imp_right fun hk1 ↦
      (eq_or_ne k j₂).imp_right fun hk2 ↦ ⟨hrest_u k hik hk1, hrest_v k hik hk2⟩
  · have hsplit : (∑ k : n, A i k * x k) = A i j₁ * x j₁ + A i j₂ * x j₂ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)]
      have hzero : (∑ k ∈ (Finset.univ.erase j₁).erase j₂, A i k * x k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk2 : k ≠ j₂ := (Finset.mem_erase.mp hk).1
          have hk1 : k ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          rcases h01 i k with hik | hik
          · simp [hik]
          · rw [hx.2 k ⟨hrest_u k hik hk1, hrest_v k hik hk2⟩, mul_zero]
      linarith
    simpa [Matrix.mulVec, dotProduct, hsplit, hij₁, hij₂] using congrFun hx.1.1 i

private lemma spGraph_adj_spec {a b : ↥(spD u v)} (hab : (spGraph A u v).Adj a b) :
    ((a.1 ∈ spJ₁ u v ∧ b.1 ∈ spJ₂ u v) ∨ (a.1 ∈ spJ₂ u v ∧ b.1 ∈ spJ₁ u v)) ∧
      ∀ x ∈ spFace A u v, x a.1 + x b.1 = 1 := by
  obtain ⟨hne, i, hdisj, hia, hib⟩ := hab
  obtain ⟨j₁, hj₁, j₂, hj₂, -, -, hcases, hxsum⟩ := row_disjoint_spO_spec h01 hu hv hdisj
  have notZ : ∀ {c : n}, c ∈ spD u v → c ∉ spZ u v := fun hc hz ↦ by
    rcases hc with h1 | h2 <;> [linarith [h1.1, hz.1]; linarith [h2.2, hz.2]]
  have ha_cases := (hcases a.1 hia).imp_right fun h ↦ h.resolve_right (notZ a.2)
  have hb_cases := (hcases b.1 hib).imp_right fun h ↦ h.resolve_right (notZ b.2)
  have hval_ne : a.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h)
  rcases ha_cases with rfl | rfl <;> rcases hb_cases with hbeq | hbeq
  · exact False.elim (hval_ne hbeq.symm)
  · rw [hbeq]; exact ⟨Or.inl ⟨hj₁, hj₂⟩, hxsum⟩
  · rw [hbeq]; exact ⟨Or.inr ⟨hj₂, hj₁⟩, fun x hx ↦ by linarith [hxsum x hx]⟩
  · exact False.elim (hval_ne hbeq.symm)

private lemma spVal_reachable_eq {x : n → ℝ} (hx : x ∈ spFace A u v) {a b : ↥(spD u v)}
    (hr : (spGraph A u v).Reachable a b) : spVal u v x a = spVal u v x b := by
  obtain ⟨w⟩ := hr; induction w with
  | nil => rfl
  | @cons p q r hpq _ ih =>
    have hstep : spVal u v x p = spVal u v x q := by
      obtain ⟨hpart, hsum⟩ := spGraph_adj_spec h01 hu hv hpq
      rcases hpart with ⟨hp1, hq2⟩ | ⟨hp2, hq1⟩
      · simp only [spVal, hp1.1, hq2.1]; linarith [hsum x hx]
      · simp only [spVal, hp2.1, hq1.1]; linarith [hsum x hx]
    exact hstep.trans ih

private noncomputable def spCompVal (x : n → ℝ) (hx : x ∈ spFace A u v) :
    (spGraph A u v).ConnectedComponent → ℝ :=
  SimpleGraph.ConnectedComponent.lift (spVal u v x) fun _ _ p _ ↦
    spVal_reachable_eq h01 hu hv hx p.reachable

private lemma spCompVal_mem_Icc (x : n → ℝ) (hx : x ∈ spFace A u v)
    (C : (spGraph A u v).ConnectedComponent) :
    0 ≤ spCompVal h01 hu hv x hx C ∧ spCompVal h01 hu hv x hx C ≤ 1 := by
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h a =>
    change 0 ≤ spVal u v x a ∧ spVal u v x a ≤ 1
    have hx0 : 0 ≤ x a.1 := hx.1.2 a.1
    rcases a.2 with ha1 | ha2
    · obtain ⟨i, hi⟩ := (mem_extremePoints_setPartitioning_eq_zero_or_one h01 hu).2 a.1 ha1.1
      have hx1 := le_one_of_mem_setPartitioning h01 hx.1 hi
      simp only [spVal, ha1.1]; exact ⟨by linarith, by linarith⟩
    · obtain ⟨i, hi⟩ := (mem_extremePoints_setPartitioning_eq_zero_or_one h01 hv).2 a.1 ha2.2
      have hx1 := le_one_of_mem_setPartitioning h01 hx.1 hi
      simp only [spVal, ha2.1]; exact ⟨by linarith, by linarith⟩

private lemma spParam_mem_spFace
    [DecidablePred (· ∈ spO u v)] [DecidablePred (· ∈ spD u v)] [DecidablePred (· ∈ spJ₁ u v)]
    {t : (spGraph A u v).ConnectedComponent → ℝ} (ht : ∀ C, 0 ≤ t C ∧ t C ≤ 1) :
    spParam A u v t ∈ spFace A u v := by
  classical
  have huB := mem_extremePoints_setPartitioning_eq_zero_or_one h01 hu
  have hvB := mem_extremePoints_setPartitioning_eq_zero_or_one h01 hv
  have hnn : ∀ j, 0 ≤ spParam A u v t j := fun j ↦ by
    dsimp only [spParam]; split_ifs with hO hD hJ₁
    · norm_num
    · exact (ht _).1
    · linarith [(ht ((spGraph A u v).connectedComponentMk ⟨j, hD⟩)).2]
    · norm_num
  have hZ : ∀ j ∈ spZ u v, spParam A u v t j = 0 := fun j hj ↦ by
    have hnO : j ∉ spO u v := fun h ↦ by linarith [hj.1, h.1]
    have hnD : j ∉ spD u v := fun h ↦ by
      rcases h with h | h <;> [linarith [hj.1, h.1]; linarith [hj.2, h.2]]
    simp [spParam, hnO, hnD]
  refine ⟨⟨funext fun i ↦ ?_, hnn⟩, hZ⟩
  by_cases hrowO : ∃ j₀ ∈ spO u v, A i j₀ = 1
  · obtain ⟨j₀, hj₀, hij₀⟩ := hrowO
    obtain ⟨j₁, -, -, hrest_u⟩ := row_unique_one_of_binary h01 hu.1.1 huB.1 i
    obtain ⟨j₂, -, -, hrest_v⟩ := row_unique_one_of_binary h01 hv.1.1 hvB.1 i
    have hj₁_eq : j₁ = j₀ := by by_contra hne; linarith [hrest_u j₀ hij₀ (Ne.symm hne), hj₀.1]
    have hj₂_eq : j₂ = j₀ := by by_contra hne; linarith [hrest_v j₀ hij₀ (Ne.symm hne), hj₀.2]
    simp only [Matrix.mulVec, dotProduct]
    have hsingle : (∑ k : n, A i k * spParam A u v t k) = A i j₀ * spParam A u v t j₀ := by
      refine Finset.sum_eq_single j₀ (fun k _ hkj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      rcases h01 i k with hik | hik
      · simp [hik]
      · rw [hZ k ⟨hrest_u k hik (hj₁_eq ▸ hkj), hrest_v k hik (hj₂_eq ▸ hkj)⟩, mul_zero]
    rw [hsingle, hij₀, one_mul]; simp [spParam, hj₀]
  · push Not at hrowO
    have hdisj : ∀ j ∈ spO u v, A i j = 0 := fun j hj ↦ (h01 i j).resolve_right (hrowO j hj)
    obtain ⟨j₁, hj₁, j₂, hj₂, hij₁, hij₂, hcases, -⟩ := row_disjoint_spO_spec h01 hu hv hdisj
    have hj₁_notO : j₁ ∉ spO u v := fun h ↦ by linarith [hj₁.2, h.2]
    have hj₂_notO : j₂ ∉ spO u v := fun h ↦ by linarith [hj₂.1, h.1]
    have hj₂_notJ₁ : j₂ ∉ spJ₁ u v := fun h ↦ by linarith [hj₂.1, h.1]
    have hne : j₁ ≠ j₂ := fun h ↦ by subst h; linarith [hj₁.1, hj₂.1]
    have hadj : (spGraph A u v).Adj ⟨j₁, Or.inl hj₁⟩ ⟨j₂, Or.inr hj₂⟩ :=
      ⟨fun h ↦ hne (congrArg Subtype.val h), i, hdisj, hij₁, hij₂⟩
    have hcomp := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)]
    have hzero : (∑ k ∈ (Finset.univ.erase j₁).erase j₂, A i k * spParam A u v t k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk2 : k ≠ j₂ := (Finset.mem_erase.mp hk).1
        have hk1 : k ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rcases h01 i k with hik | hik
        · simp [hik]
        · rcases hcases k hik with rfl | rfl | hkZ <;>
            [exact absurd rfl hk1; exact absurd rfl hk2; rw [hZ k hkZ, mul_zero]]
    have hj₁D : j₁ ∈ spD u v := Or.inl hj₁
    have hj₂D : j₂ ∈ spD u v := Or.inr hj₂
    rw [hzero, hij₁, hij₂, one_mul, one_mul,
      show spParam A u v t j₁ = t ((spGraph A u v).connectedComponentMk ⟨j₁, hj₁D⟩) by
        simp [spParam, hj₁_notO, hj₁D, hj₁],
      show spParam A u v t j₂ = 1 - t ((spGraph A u v).connectedComponentMk ⟨j₂, hj₂D⟩) by
        simp [spParam, hj₂_notO, hj₂D, hj₂_notJ₁], hcomp]; ring

private lemma spParam_spCompVal
    [DecidablePred (· ∈ spO u v)] [DecidablePred (· ∈ spD u v)] [DecidablePred (· ∈ spJ₁ u v)]
    (x : n → ℝ) (hx : x ∈ spFace A u v) : spParam A u v (spCompVal h01 hu hv x hx) = x := by
  have huB := mem_extremePoints_setPartitioning_eq_zero_or_one h01 hu
  have hvB := mem_extremePoints_setPartitioning_eq_zero_or_one h01 hv
  ext j; dsimp only [spParam]; split_ifs with hO hD hJ₁
  · exact (spFace_eq_one_of_mem_spO h01 hu hv hx hO).symm
  · change spVal u v x ⟨j, hD⟩ = x j; simp [spVal, hJ₁.1]
  · change 1 - spVal u v x ⟨j, hD⟩ = x j; simp [spVal, (hD.resolve_left hJ₁).1]
  · exact (hx.2 j
      ⟨(huB.1 j).resolve_right fun hu1 ↦ (hvB.1 j).elim
          (fun hv0 ↦ hD (Or.inl ⟨hu1, hv0⟩)) fun hv1 ↦ hO ⟨hu1, hv1⟩,
        (hvB.1 j).resolve_right fun hv1 ↦ (huB.1 j).elim
          (fun hu0 ↦ hD (Or.inr ⟨hu0, hv1⟩)) fun hu1 ↦ hO ⟨hu1, hv1⟩⟩).symm

private lemma spCompVal_spParam
    [DecidablePred (· ∈ spO u v)] [DecidablePred (· ∈ spD u v)] [DecidablePred (· ∈ spJ₁ u v)]
    {t : (spGraph A u v).ConnectedComponent → ℝ} (ht : ∀ C, 0 ≤ t C ∧ t C ≤ 1) :
    spCompVal h01 hu hv (spParam A u v t) (spParam_mem_spFace h01 hu hv ht) = t := by
  ext C; induction C using SimpleGraph.ConnectedComponent.ind with
  | h a =>
    change spVal u v (spParam A u v t) a = t ((spGraph A u v).connectedComponentMk a)
    have ha_notO : a.1 ∉ spO u v := fun h ↦ by
      rcases a.2 with h1 | h2 <;> [linarith [h1.2, h.2]; linarith [h2.1, h.1]]
    rcases a.2 with ha1 | ha2
    · simp [spVal, spParam, ha1.1, ha_notO, a.2, ha1]
    · have ha_notJ₁ : a.1 ∉ spJ₁ u v := fun h ↦ by linarith [ha2.1, h.1]
      simp [spVal, spParam, ha2.1, ha_notO, a.2, ha_notJ₁]

private lemma spCompVal_affine {α β : ℝ} (hαβ : α + β = 1) {x y z : n → ℝ}
    (hx : x ∈ spFace A u v) (hy : y ∈ spFace A u v) (hz : z ∈ spFace A u v)
    (hcomb : z = α • x + β • y) :
    spCompVal h01 hu hv z hz = α • spCompVal h01 hu hv x hx + β • spCompVal h01 hu hv y hy := by
  ext C; induction C using SimpleGraph.ConnectedComponent.ind with
  | h a =>
    change spVal u v z a = α * spVal u v x a + β * spVal u v y a
    have hz_a : z a.1 = α * x a.1 + β * y a.1 := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcomb a.1
    rcases a.2 with ha1 | ha2
    · simp only [spVal, ha1.1, hz_a]; ring
    · simp only [spVal, ha2.1, hz_a]; linear_combination -hαβ

private lemma spParam_zero_one_mem_extremePoints
    [DecidablePred (· ∈ spO u v)] [DecidablePred (· ∈ spD u v)] [DecidablePred (· ∈ spJ₁ u v)]
    {t : (spGraph A u v).ConnectedComponent → ℝ} (ht01 : ∀ C, t C = 0 ∨ t C = 1) :
    spParam A u v t ∈ Set.extremePoints ℝ (A.standardPolyhedron (fun _ ↦ 1)) ∩ intPoints n := by
  have htIcc : ∀ C, 0 ≤ t C ∧ t C ≤ 1 := fun C ↦ by rcases ht01 C with h | h <;> rw [h] <;> norm_num
  have hsuppD : ∀ j ∈ spD u v, ∃ i, A i j = 1 := fun j hj ↦ by
    rcases hj with h1 | h2
    · exact (mem_extremePoints_setPartitioning_eq_zero_or_one h01 hu).2 j h1.1
    · exact (mem_extremePoints_setPartitioning_eq_zero_or_one h01 hv).2 j h2.2
  refine binary_mem_setPartitioning_mem_extremePoints h01
    (spParam_mem_spFace h01 hu hv htIcc).1 (fun j ↦ ?_) (fun j hj1 ↦ ?_)
  · dsimp only [spParam]; split_ifs with hO hD hJ₁
    · exact Or.inr rfl
    · exact ht01 _
    · rcases ht01 ((spGraph A u v).connectedComponentMk ⟨j, hD⟩) with h | h <;> simp [h]
    · exact Or.inl rfl
  · dsimp only [spParam] at hj1; split_ifs at hj1 with hO hD hJ₁ <;>
      first | exact (mem_extremePoints_setPartitioning_eq_zero_or_one h01 hu).2 j hO.1 |
        exact hsuppD j hD | norm_num at hj1

private lemma spParam_flip_isPolyhedronEdge
    [DecidablePred (· ∈ spO u v)] [DecidablePred (· ∈ spD u v)] [DecidablePred (· ∈ spJ₁ u v)]
    {t₀ t₁ : (spGraph A u v).ConnectedComponent → ℝ}
    (ht₀ : ∀ C, t₀ C = 0 ∨ t₀ C = 1) (ht₁ : ∀ C, t₁ C = 0 ∨ t₁ C = 1)
    (C₀ : (spGraph A u v).ConnectedComponent) (hC₀_1 : t₀ C₀ = 1) (hC₀_0 : t₁ C₀ = 0)
    (hagree : ∀ C, C ≠ C₀ → t₀ C = t₁ C) :
    IsPolyhedronEdge (A.standardPolyhedron (fun _ ↦ (1 : ℝ)))
      (spParam A u v t₀) (spParam A u v t₁) := by
  have ht₀I : ∀ C, 0 ≤ t₀ C ∧ t₀ C ≤ 1 := fun C ↦ by rcases ht₀ C with h | h <;> rw [h] <;> norm_num
  have ht₁I : ∀ C, 0 ≤ t₁ C ∧ t₁ C ≤ 1 := fun C ↦ by rcases ht₁ C with h | h <;> rw [h] <;> norm_num
  have hp₀F := spParam_mem_spFace h01 hu hv ht₀I; have hp₁F := spParam_mem_spFace h01 hu hv ht₁I
  have hne : spParam A u v t₀ ≠ spParam A u v t₁ := by
    obtain ⟨a₀, rfl⟩ := C₀.exists_rep; intro heq; have hcoord := congrFun heq a₀.1
    have ha₀_notO : a₀.1 ∉ spO u v := fun h ↦ by
      rcases a₀.2 with h1 | h2 <;> [linarith [h1.2, h.2]; linarith [h2.1, h.1]]
    have h1 : t₀ ((spGraph A u v).connectedComponentMk ⟨a₀.1, a₀.2⟩) = 1 := hC₀_1
    have h0 : t₁ ((spGraph A u v).connectedComponentMk ⟨a₀.1, a₀.2⟩) = 0 := hC₀_0
    simp only [spParam, ha₀_notO, ↓reduceIte, a₀.2, ↓reduceDIte] at hcoord
    by_cases haJ₁ : a₀.1 ∈ spJ₁ u v <;> simp only [haJ₁, ↓reduceIte] at hcoord <;> linarith
  refine ⟨(spParam_zero_one_mem_extremePoints h01 hu hv ht₀).1,
    (spParam_zero_one_mem_extremePoints h01 hu hv ht₁).1, hne,
    (isExtreme_spFace A u v).trans ⟨(convex_spFace A u v).segment_subset hp₀F hp₁F, ?_⟩⟩
  intro x₁ hx₁ x₂ hx₂ z ⟨α, β, hα, hβ, hαβ, hz_seg⟩ ⟨p, q, hp, hq, hpq, hz_open⟩
  have hzF := (convex_spFace A u v).segment_subset hp₀F hp₁F ⟨α, β, hα, hβ, hαβ, hz_seg⟩
  let r₁ := spCompVal h01 hu hv x₁ hx₁; let r₂ := spCompVal h01 hu hv x₂ hx₂
  let r_z := spCompVal h01 hu hv z hzF
  have hr₁I := spCompVal_mem_Icc h01 hu hv x₁ hx₁; have hr₂I := spCompVal_mem_Icc h01 hu hv x₂ hx₂
  have hrz_comb : r_z = p • r₁ + q • r₂ :=
    spCompVal_affine h01 hu hv hpq hx₁ hx₂ hzF hz_open.symm
  have hrz_seg : r_z = α • t₀ + β • t₁ := by
    have hrz := spCompVal_affine h01 hu hv hαβ hp₀F hp₁F hzF hz_seg.symm
    rwa [spCompVal_spParam h01 hu hv ht₀I, spCompVal_spParam h01 hu hv ht₁I] at hrz
  have hr₁_agree : ∀ C, C ≠ C₀ → r₁ C = t₀ C := fun C hC ↦ by
    have hrzC : p * r₁ C + q * r₂ C = t₀ C := by
      have h1 := congrFun hrz_comb C; have h2 := congrFun hrz_seg C
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hagree C hC] at h1 h2
      linarith [show α * t₀ C + β * t₀ C = t₀ C by linear_combination t₀ C * hαβ]
    rcases ht₀ C with h0 | h1 <;> [rw [h0] at hrzC ⊢; rw [h1] at hrzC ⊢] <;>
      nlinarith [(hr₁I C).1, (hr₁I C).2, (hr₂I C).1, (hr₂I C).2]
  let α₁ : ℝ := r₁ C₀; let β₁ : ℝ := 1 - r₁ C₀
  have hr₁_eq : r₁ = α₁ • t₀ + β₁ • t₁ := by
    ext C; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hC : C = C₀
    · subst hC; simp [α₁, β₁, hC₀_1, hC₀_0]
    · rw [hr₁_agree C hC, ← hagree C hC]; simp only [α₁, β₁]; ring
  refine ⟨α₁, β₁, (hr₁I C₀).1, by linarith [(hr₁I C₀).2], by simp [α₁, β₁], ?_⟩
  rw [← spParam_affine A u v (by simp [α₁, β₁] : α₁ + β₁ = 1) t₀ t₁, ← hr₁_eq]
  exact spParam_spCompVal h01 hu hv x₁ hx₁

end ScopedVars

end TrubinHelpers

/-- **Trubin's quasi-integrality theorem.** For every `0/1` matrix `A : Matrix m n ℝ` with
`[Fintype n]`, the set-partitioning polyhedron `A.standardPolyhedron (fun _ ↦ 1)` is
quasi-integral: any two of its integer extreme points are joined by a path of edges in its
integer 1-skeleton graph. -/
theorem isQuasiIntegral_setPartitioning {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) :
    Optimization.IsQuasiIntegral (A.standardPolyhedron (fun _ ↦ (1 : ℝ))) := by
  classical
  rw [Optimization.isQuasiIntegral_iff]; intro u_pt v_pt
  let u := u_pt.1; let v := v_pt.1; have hu := u_pt.2; have hv := v_pt.2
  have huB := mem_extremePoints_setPartitioning_eq_zero_or_one h01 hu
  have hvB := mem_extremePoints_setPartitioning_eq_zero_or_one h01 hv
  let tS : Finset (spGraph A u v).ConnectedComponent →
      (spGraph A u v).ConnectedComponent → ℝ := fun S C ↦ if C ∈ S then 0 else 1
  have htS_01 : ∀ S C, tS S C = 0 ∨ tS S C = 1 := fun S C ↦ by dsimp only [tS]; split_ifs <;> simp
  have hu_eq : spParam A u v (tS ∅) = u := by
    ext j; simp only [spParam, tS, Finset.notMem_empty, ↓reduceIte]
    split_ifs with hO hD hJ₁
    · exact hO.1.symm
    · exact hJ₁.1.symm
    · linarith [(hD.resolve_left hJ₁).1]
    · exact ((huB.1 j).resolve_right fun hj1 ↦ (hvB.1 j).elim
        (fun hv0 ↦ hD (Or.inl ⟨hj1, hv0⟩)) fun hv1 ↦ hO ⟨hj1, hv1⟩).symm
  have hv_eq : spParam A u v (tS Finset.univ) = v := by
    ext j; simp only [spParam, tS, Finset.mem_univ, ↓reduceIte]
    split_ifs with hO hD hJ₁
    · exact hO.2.symm
    · exact hJ₁.2.symm
    · linarith [(hD.resolve_left hJ₁).2]
    · exact ((hvB.1 j).resolve_right fun hj1 ↦ (huB.1 j).elim
        (fun hu0 ↦ hD (Or.inr ⟨hu0, hj1⟩)) fun hu1 ↦ hO ⟨hu1, hj1⟩).symm
  let mkPt (S : Finset (spGraph A u v).ConnectedComponent) :
      ↥(Set.extremePoints ℝ (A.standardPolyhedron (fun _ ↦ 1)) ∩ intPoints n) :=
    ⟨spParam A u v (tS S), spParam_zero_one_mem_extremePoints h01 hu hv (htS_01 S)⟩
  have hreach : ∀ S, (Optimization.integerSkeletonGraph
      (A.standardPolyhedron (fun _ ↦ 1))).Reachable u_pt (mkPt S) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => rw [show mkPt ∅ = u_pt from Subtype.ext hu_eq]
    | @insert C₀ S hC₀ ih =>
      exact ih.trans (SimpleGraph.Adj.reachable (spParam_flip_isPolyhedronEdge h01 hu hv
        (htS_01 S) (htS_01 (insert C₀ S)) C₀ (by simp [tS, hC₀]) (by simp [tS])
        fun C hC ↦ by simp [tS, Finset.mem_insert, hC]))
  have hlast := hreach Finset.univ
  rwa [show mkPt Finset.univ = v_pt from Subtype.ext hv_eq] at hlast

/-- Non-vacuity witness on `Fin 3 × Fin 4`: the `0/1` matrix `(I₃ | 1)` defines a quasi-integral
set-partitioning polyhedron whose integer 1-skeleton contains the edge joining `![1, 1, 1, 0]` and
`![0, 0, 0, 1]`. -/
theorem setPartitioning_witness_fin_three_fin_four :
    let A : Matrix (Fin 3) (Fin 4) ℝ :=
      Matrix.of ![![1, 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1]]
    let P : Set (Fin 4 → ℝ) := A.standardPolyhedron (fun _ ↦ 1)
    let u : Fin 4 → ℝ := ![1, 1, 1, 0]
    let v : Fin 4 → ℝ := ![0, 0, 0, 1]
    (∀ i j, A i j = 0 ∨ A i j = 1) ∧ Optimization.IsQuasiIntegral P ∧
      ∃ (hu : u ∈ Set.extremePoints ℝ P ∩ intPoints (Fin 4))
        (hv : v ∈ Set.extremePoints ℝ P ∩ intPoints (Fin 4)),
        u ≠ v ∧ (Optimization.integerSkeletonGraph P).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  intro A P u v
  have h01 : ∀ i j, A i j = 0 ∨ A i j = 1 := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A]
  have huP : u ∈ P :=
    ⟨by ext i; fin_cases i <;> simp [A, u, Matrix.mulVec, dotProduct, Fin.sum_univ_four],
      fun j ↦ by fin_cases j <;> norm_num [u]⟩
  have hvP : v ∈ P :=
    ⟨by ext i; fin_cases i <;> simp [A, v, Matrix.mulVec, dotProduct, Fin.sum_univ_four],
      fun j ↦ by fin_cases j <;> norm_num [v]⟩
  have hu : u ∈ Set.extremePoints ℝ P ∩ intPoints (Fin 4) :=
    binary_mem_setPartitioning_mem_extremePoints h01 huP (fun j ↦ by fin_cases j <;> simp [u])
      fun j _ ↦ by fin_cases j <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨0, rfl⟩]
  have hv : v ∈ Set.extremePoints ℝ P ∩ intPoints (Fin 4) :=
    binary_mem_setPartitioning_mem_extremePoints h01 hvP (fun j ↦ by fin_cases j <;> simp [v])
      fun j hj ↦ by fin_cases j <;>
        [norm_num [v] at hj; norm_num [v] at hj; norm_num [v] at hj; exact ⟨0, rfl⟩]
  have hseg : P = segment ℝ u v := by
    ext x; constructor
    · intro hx
      have hrow (i : Fin 3) : x i.castSucc + x 3 = 1 := by
        have hi := congrFun hx.1 i
        fin_cases i <;> simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using hi
      have hx0 := hrow 0; have hx1 := hrow 1; have hx2 := hrow 2; simp at hx0 hx1 hx2
      have : 0 ≤ x 0 := hx.2 0; have : 0 ≤ x 3 := hx.2 3
      refine ⟨1 - x 3, x 3, by linarith, ‹0 ≤ x 3›, by ring, funext fun j ↦ ?_⟩
      fin_cases j <;> simp [u, v] <;> linarith
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      exact convex_standardPolyhedron A (fun _ ↦ 1) huP hvP ha hb hab
  refine ⟨h01, isQuasiIntegral_setPartitioning A h01, hu, hv,
    fun h ↦ by have := congrFun h 0; norm_num [u, v] at this, ?_⟩
  refine ⟨hu.1, hv.1, fun h ↦ by have := congrFun h 0; norm_num [u, v] at this, ?_⟩
  rw [← hseg]; exact IsExtreme.refl ℝ P

/-- Sharpness witness for column-support in `Matrix.binary_mem_setPartitioning_mem_extremePoints`:
with an all-zero column, a binary feasible point need not be an extreme point. -/
theorem binary_mem_setPartitioning_not_mem_extremePoints_zero_col :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let P : Set (Fin 2 → ℝ) := A.standardPolyhedron (fun _ ↦ 1)
    let u : Fin 2 → ℝ := ![1, 1]
    (∀ i j, A i j = 0 ∨ A i j = 1) ∧ u ∈ P ∧ (∀ j, u j = 0 ∨ u j = 1) ∧
      u ∉ Set.extremePoints ℝ P := by
  intro A P u
  have h01 : ∀ i j, A i j = 0 ∨ A i j = 1 := fun i j ↦ by fin_cases i; fin_cases j <;> simp [A]
  have hmem (v : Fin 2 → ℝ) (hv0 : v 0 = 1) (hv1 : 0 ≤ v 1) : v ∈ P :=
    ⟨by ext i; fin_cases i; simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv0],
      fun j ↦ by change 0 ≤ v j; fin_cases j <;> simp <;> linarith⟩
  have huP := hmem u rfl (by norm_num [u])
  have hx₁P := hmem ![1, 0] rfl le_rfl
  have hx₂P := hmem ![1, 2] rfl (by norm_num)
  refine ⟨h01, huP, fun j ↦ by fin_cases j <;> simp [u], fun hext ↦ ?_⟩
  have hopen : u ∈ openSegment ℝ (![1, 0] : Fin 2 → ℝ) ![1, 2] :=
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, funext fun j ↦ by
      fin_cases j <;> norm_num [u]⟩
  have heq := congrFun (hext.2 hx₁P hx₂P hopen) 1; norm_num [u] at heq

end Matrix

namespace Optimization

/-- Sharpness counterexample to quasi-integrality on `Fin 2 → ℝ`: the rational diamond
`{(x₀, x₁) | |x₁| ≤ x₀ ≤ 1 - |x₁|}` has two integer extreme points `![0, 0]` and `![1, 0]`
separated by fractional extreme points `![1/2, 1/2]` and `![1/2, -1/2]`, so its integer
1-skeleton is disconnected and `¬ Optimization.IsQuasiIntegral P`. -/
theorem not_isQuasiIntegral_diamond_fin_two :
    let A : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of ![![-1, 1], ![-1, -1], ![1, 1], ![1, -1]]
    let b : Fin 4 → ℝ := ![0, 0, 1, 1]
    let P : Set (Fin 2 → ℝ) := A.halfspacePolyhedron b
    (![0, 0] : Fin 2 → ℝ) ∈ Set.extremePoints ℝ P ∩ intPoints (Fin 2) ∧
    (![1, 0] : Fin 2 → ℝ) ∈ Set.extremePoints ℝ P ∩ intPoints (Fin 2) ∧
    (![2⁻¹, 2⁻¹] : Fin 2 → ℝ) ∈ Set.extremePoints ℝ P ∧
    (![2⁻¹, 2⁻¹] : Fin 2 → ℝ) ∉ intPoints (Fin 2) ∧
    (![2⁻¹, -2⁻¹] : Fin 2 → ℝ) ∈ Set.extremePoints ℝ P ∧
    (![2⁻¹, -2⁻¹] : Fin 2 → ℝ) ∉ intPoints (Fin 2) ∧
    ¬ IsPolyhedronEdge P ![0, 0] ![1, 0] ∧ ¬ Optimization.IsQuasiIntegral P := by
  intro A b P
  have hmem_iff : ∀ x : Fin 2 → ℝ, x ∈ P ↔
      -x 0 + x 1 ≤ 0 ∧ -x 0 - x 1 ≤ 0 ∧ x 0 + x 1 ≤ 1 ∧ x 0 - x 1 ≤ 1 := fun x ↦ by
    rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]; constructor
    · intro h; have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2 h3
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h2, h3⟩ i
      fin_cases i <;> simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
  have ext_of {x : Fin 2 → ℝ} (hxP : x ∈ P) (k : Fin 2) (s : ℝ) (hs : s ≠ 0)
      (hmax : ∀ y : Fin 2 → ℝ, -y 0 + y 1 ≤ 0 ∧ -y 0 - y 1 ≤ 0 ∧ y 0 + y 1 ≤ 1 ∧
        y 0 - y 1 ≤ 1 → s * y k ≤ s * x k)
      (huniq : ∀ y : Fin 2 → ℝ, -y 0 + y 1 ≤ 0 ∧ -y 0 - y 1 ≤ 0 ∧ y 0 + y 1 ≤ 1 ∧
        y 0 - y 1 ≤ 1 → y k = x k → y 0 = x 0 ∧ y 1 = x 1) :
      x ∈ Set.extremePoints ℝ P :=
    ⟨hxP, fun x₁ hx₁ x₂ hx₂ ⟨a, b', ha, hb', hab, hcomb⟩ ↦ by
      have hck : a * (s * x₁ k) + b' * (s * x₂ k) = s * x k := by
        have hk := congrFun hcomb k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk; linear_combination s * hk
      have h1 : s * x₁ k ≤ s * x k := hmax x₁ ((hmem_iff x₁).mp hx₁)
      have h2 : s * x₂ k ≤ s * x k := hmax x₂ ((hmem_iff x₂).mp hx₂)
      have hdiff : a * (s * x₁ k - s * x k) + b' * (s * x₂ k - s * x k) = 0 := by
        linear_combination hck - (s * x k) * hab
      obtain ⟨e0, e1⟩ := huniq x₁ ((hmem_iff x₁).mp hx₁) (mul_left_cancel₀ hs (by nlinarith))
      ext j; fin_cases j <;> simp [e0, e1]⟩
  have hpP : (![2⁻¹, 2⁻¹] : Fin 2 → ℝ) ∈ P := (hmem_iff _).mpr (by norm_num)
  have hqP : (![2⁻¹, -2⁻¹] : Fin 2 → ℝ) ∈ P := (hmem_iff _).mpr (by norm_num)
  have hu0_ext : (![0, 0] : Fin 2 → ℝ) ∈ Set.extremePoints ℝ P :=
    ext_of ((hmem_iff _).mpr (by norm_num)) 0 (-1) (by norm_num)
      (fun _ h ↦ by norm_num; linarith)
      fun _ h h0 ↦ by norm_num at h0 ⊢; exact ⟨by linarith, by linarith⟩
  have hv1_ext : (![1, 0] : Fin 2 → ℝ) ∈ Set.extremePoints ℝ P :=
    ext_of ((hmem_iff _).mpr (by norm_num)) 0 1 one_ne_zero (fun _ h ↦ by norm_num; linarith)
      fun _ h h0 ↦ by norm_num at h0 ⊢; exact ⟨by linarith, by linarith⟩
  have hp_ext : (![2⁻¹, 2⁻¹] : Fin 2 → ℝ) ∈ Set.extremePoints ℝ P :=
    ext_of hpP 1 1 one_ne_zero (fun _ h ↦ by norm_num; linarith)
      fun _ h h1 ↦ by norm_num at h1 ⊢; exact ⟨by linarith, by linarith⟩
  have hq_ext : (![2⁻¹, -2⁻¹] : Fin 2 → ℝ) ∈ Set.extremePoints ℝ P :=
    ext_of hqP 1 (-1) (by norm_num) (fun _ h ↦ by norm_num; linarith)
      fun _ h h1 ↦ by norm_num at h1 ⊢; exact ⟨by linarith, by linarith⟩
  have hhalf_not_int : ∀ s : Fin 2 → ℝ, s 0 = 2⁻¹ → s ∉ intPoints (Fin 2) := fun s hs0 hsZ ↦ by
    obtain ⟨z, hz⟩ := (mem_intPoints_iff.mp hsZ) 0; rw [hs0] at hz
    have : (0 : ℤ) < z := by exact_mod_cast (by linarith : (0 : ℝ) < (z : ℝ))
    have : z < (1 : ℤ) := by exact_mod_cast (by linarith : (z : ℝ) < 1)
    omega
  have hu0_int : (![0, 0] : Fin 2 → ℝ) ∈ intPoints (Fin 2) :=
    mem_intPoints_iff.mpr fun j ↦ by fin_cases j <;> exact ⟨0, by simp⟩
  have hv1_int : (![1, 0] : Fin 2 → ℝ) ∈ intPoints (Fin 2) :=
    mem_intPoints_iff.mpr fun j ↦ by fin_cases j <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
  have hnot_edge : ¬ IsPolyhedronEdge P ![0, 0] ![1, 0] := fun hedge ↦ by
    let m : Fin 2 → ℝ := ![2⁻¹, 0]
    have hm_seg : m ∈ segment ℝ (![0, 0] : Fin 2 → ℝ) ![1, 0] :=
      ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num,
        funext fun j ↦ by fin_cases j <;> norm_num [m]⟩
    have hm_open : m ∈ openSegment ℝ (![2⁻¹, 2⁻¹] : Fin 2 → ℝ) ![2⁻¹, -2⁻¹] :=
      ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num,
        funext fun j ↦ by fin_cases j <;> norm_num [m]⟩
    obtain ⟨_, _, _, _, _, hp_seg⟩ := hedge.2.2.2.left_mem_of_mem_openSegment hpP hqP hm_seg hm_open
    have h1 := congrFun hp_seg 1; norm_num at h1
  have hnot_qi : ¬ Optimization.IsQuasiIntegral P := by
    intro hqi; rw [Optimization.isQuasiIntegral_iff] at hqi
    have hint_cases : ∀ w : Fin 2 → ℝ, w ∈ P → w ∈ intPoints (Fin 2) →
        w = ![0, 0] ∨ w = ![1, 0] := fun w hwP hwZ ↦ by
      have hw := (hmem_iff w).mp hwP; obtain ⟨z0, hz0⟩ := (mem_intPoints_iff.mp hwZ) 0
      have : (0 : ℤ) ≤ z0 := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (z0 : ℝ))
      have : z0 ≤ (1 : ℤ) := by exact_mod_cast (by linarith : (z0 : ℝ) ≤ 1)
      rcases (by omega : z0 = 0 ∨ z0 = 1) with rfl | rfl
      · left; have hw0 : w 0 = 0 := by simpa using hz0.symm
        ext j; fin_cases j <;> [exact hw0; (simp; linarith)]
      · right; have hw0 : w 0 = 1 := by simpa using hz0.symm
        ext j; fin_cases j <;> [exact hw0; (simp; linarith)]
    let u_pt : ↥(Set.extremePoints ℝ P ∩ intPoints (Fin 2)) := ⟨![0, 0], hu0_ext, hu0_int⟩
    let v_pt : ↥(Set.extremePoints ℝ P ∩ intPoints (Fin 2)) := ⟨![1, 0], hv1_ext, hv1_int⟩
    obtain ⟨w⟩ := hqi u_pt v_pt
    have hw_eq : ∀ {y : ↥(Set.extremePoints ℝ P ∩ intPoints (Fin 2))},
        (integerSkeletonGraph P).Walk u_pt y → y = u_pt := by
      rintro y (_ | @⟨_, b', _, hab, _⟩)
      · rfl
      · exfalso; rcases hint_cases b'.1 b'.2.1.1 b'.2.2 with hb0 | hb1
        · exact hab.2.2.1 hb0.symm
        · exact hnot_edge (hb1 ▸ hab)
    have h01 := congrFun (congrArg Subtype.val (hw_eq w)) 0; norm_num [u_pt, v_pt] at h01
  exact ⟨⟨hu0_ext, hu0_int⟩, ⟨hv1_ext, hv1_int⟩, hp_ext, hhalf_not_int _ rfl,
    hq_ext, hhalf_not_int _ rfl, hnot_edge, hnot_qi⟩

end Optimization
