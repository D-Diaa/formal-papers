module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.CantorBendixson
public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Finite-Order Cantor–Bendixson Derived Sets and Rank

This module develops the finite-order Cantor–Bendixson rank
$r(A) = \inf \{n \in \mathbb{N} \mid A^{(n)} \text{ is finite}\} \in \mathbb{N} \cup \{\infty\}$
of a subset $A \subseteq X$ of a topological space $X$ under standard Lean axioms, together with
its monotonicity, finite-union, closure-invariance, recursive, homeomorphism-invariance, and
closed-set `CantorBendixson.iteratedDerivedSet` bridge properties, as well as explicit closed
realizations of every finite rank $n \in \mathbb{N}$ and of rank $\top$ in `unitInterval`
($[0, 1]$).

## Main declarations

* `TopologicalSpace.cantorBendixsonRank`, `TopologicalSpace.cantorBendixsonRank_def`: finite
  Cantor–Bendixson rank in `ℕ∞`.
* `TopologicalSpace.derivedSet_iterate_mono`, `TopologicalSpace.derivedSet_iterate_union`,
  `TopologicalSpace.derivedSet_iterate_finite_of_finite`,
  `TopologicalSpace.derivedSet_iterate_succ_closure`,
  `TopologicalSpace.derivedSet_iterate_image_homeomorph`,
  `TopologicalSpace.derivedSet_iterate_eq_iteratedDerivedSet`: iterated derived-set calculus and
  agreement with `CantorBendixson.iteratedDerivedSet` on closed sets.
* `TopologicalSpace.cantorBendixsonRank_le_iff`,
  `TopologicalSpace.cantorBendixsonRank_eq_zero_iff`,
  `TopologicalSpace.cantorBendixsonRank_eq_succ_derivedSet`,
  `TopologicalSpace.cantorBendixsonRank_mono`, `TopologicalSpace.cantorBendixsonRank_union`,
  `TopologicalSpace.cantorBendixsonRank_closure`,
  `TopologicalSpace.cantorBendixsonRank_image_homeomorph`,
  `TopologicalSpace.cantorBendixsonRank_preimage_homeomorph`: rank calculus in $T_1$ spaces.
* `TopologicalSpace.unitSeqZeroSet`, `TopologicalSpace.unitSeqZeroSet_def`,
  `TopologicalSpace.cantorBendixsonRank_unitSeqZeroSet`, `TopologicalSpace.cbRankUnitSet`,
  `TopologicalSpace.cbRankUnitSet_zero`, `TopologicalSpace.cbRankUnitSet_succ`,
  `TopologicalSpace.isClosed_cbRankUnitSet`, `TopologicalSpace.derivedSet_iterate_cbRankUnitSet`,
  `TopologicalSpace.cantorBendixsonRank_cbRankUnitSet`,
  `TopologicalSpace.derivedSet_iterate_univ_unitInterval`,
  `TopologicalSpace.cantorBendixsonRank_univ_unitInterval`: explicit rank-$0$, rank-$1$, rank-$n$,
  and rank-$\top$ witnesses in `unitInterval`.
-/

public section

open Filter Set Topology

namespace TopologicalSpace

section DerivedSetIter

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Monotonicity of the $n$-th iterated derived set $A \mapsto A^{(n)}$. -/
theorem derivedSet_iterate_mono {A B : Set X} (hAB : A ⊆ B) (n : ℕ) :
    (derivedSet : Set X → Set X)^[n] A ⊆ (derivedSet : Set X → Set X)^[n] B := by
  induction n with
  | zero => exact hAB
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact derivedSet_mono _ _ ih

/-- Additivity of the $n$-th iterated derived set over finite unions:
$(A \cup B)^{(n)} = A^{(n)} \cup B^{(n)}$. -/
theorem derivedSet_iterate_union (A B : Set X) (n : ℕ) :
    (derivedSet : Set X → Set X)^[n] (A ∪ B) =
      (derivedSet : Set X → Set X)^[n] A ∪ (derivedSet : Set X → Set X)^[n] B := by
  induction n with
  | zero => simp
  | succ n ih => simp [Function.iterate_succ_apply', ih, derivedSet_union]

/-- In a $T_1$ space, the derived set of a finite set is empty. -/
theorem derivedSet_eq_empty_of_finite [T1Space X] {A : Set X} (hA : A.Finite) :
    derivedSet A = ∅ := by
  ext x
  simp only [mem_derivedSet, mem_empty_iff_false, iff_false]
  intro hx
  exact Set.Infinite.of_accPt hx hA

/-- In a $T_1$ space, every iterated derived set of a finite set is finite. -/
theorem derivedSet_iterate_finite_of_finite [T1Space X] {A : Set X} (hA : A.Finite) (n : ℕ) :
    ((derivedSet : Set X → Set X)^[n] A).Finite := by
  cases n with
  | zero => exact hA
  | succ n =>
    rw [Function.iterate_succ_apply, derivedSet_eq_empty_of_finite hA]
    induction n with
    | zero => exact finite_empty
    | succ k ih =>
      rw [Function.iterate_succ_apply', derivedSet_eq_empty_of_finite ih]
      exact finite_empty

/-- In a $T_1$ space, finiteness of $A^{(m)}$ implies finiteness of $A^{(n)}$ for all $m \le n$. -/
theorem derivedSet_iterate_finite_of_le [T1Space X] {A : Set X} {m n : ℕ} (hmn : m ≤ n)
    (hm : ((derivedSet : Set X → Set X)^[m] A).Finite) :
    ((derivedSet : Set X → Set X)^[n] A).Finite := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [add_comm, Function.iterate_add_apply]
  exact derivedSet_iterate_finite_of_finite hm k

/-- In a $T_1$ space, closure does not change any positive-order iterated derived set:
$(\overline{A})^{(n+1)} = A^{(n+1)}$. -/
theorem derivedSet_iterate_succ_closure [T1Space X] (A : Set X) (n : ℕ) :
    (derivedSet : Set X → Set X)^[n + 1] (closure A) =
      (derivedSet : Set X → Set X)^[n + 1] A := by
  induction n with
  | zero => simp [derivedSet_closure]
  | succ n ih =>
    rw [Function.iterate_succ_apply' (n := n + 1),
      Function.iterate_succ_apply' (n := n + 1), ih]

/-- Every homeomorphism commutes with the single derived-set operator:
$(g(A))' = g(A')$. -/
theorem derivedSet_image_homeomorph (g : X ≃ₜ Y) (A : Set X) :
    derivedSet (g '' A) = g '' derivedSet A := by
  refine subset_antisymm ?_ ?_
  · rintro y hy
    refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
    have h1 := g.symm.continuous.image_derivedSet (A := g '' A) g.symm.injective
    have hmem : g.symm y ∈ g.symm '' derivedSet (g '' A) := ⟨y, hy, rfl⟩
    simpa [Set.image_image] using h1 hmem
  · exact g.continuous.image_derivedSet g.injective

/-- Every homeomorphism commutes with the $n$-th iterated derived-set operator:
$(g(A))^{(n)} = g(A^{(n)})$. -/
theorem derivedSet_iterate_image_homeomorph (g : X ≃ₜ Y) (A : Set X) (n : ℕ) :
    (derivedSet : Set Y → Set Y)^[n] (g '' A) =
      g '' ((derivedSet : Set X → Set X)^[n] A) := by
  induction n with
  | zero => simp
  | succ n ih => simp [Function.iterate_succ_apply', ih, derivedSet_image_homeomorph]

/-- Every homeomorphism commutes with the $n$-th iterated derived-set operator under preimages:
$(g^{-1}(B))^{(n)} = g^{-1}(B^{(n)})$. -/
theorem derivedSet_iterate_preimage_homeomorph (g : X ≃ₜ Y) (B : Set Y) (n : ℕ) :
    (derivedSet : Set X → Set X)^[n] (g ⁻¹' B) =
      g ⁻¹' ((derivedSet : Set Y → Set Y)^[n] B) := by
  have h1 : g ⁻¹' B = g.symm '' B := (g.toEquiv.image_symm_eq_preimage B).symm
  have h2 : g ⁻¹' ((derivedSet : Set Y → Set Y)^[n] B) =
      g.symm '' ((derivedSet : Set Y → Set Y)^[n] B) :=
    (g.toEquiv.image_symm_eq_preimage _).symm
  rw [h1, h2, derivedSet_iterate_image_homeomorph]

/-- On any closed subset of a $T_1$ space, the $n$-th iterated derived set $A^{(n)}$ agrees with
the $n$-th relative Cantor–Bendixson iterate `iteratedDerivedSet A n`. -/
theorem derivedSet_iterate_eq_iteratedDerivedSet [T1Space X] {A : Set X} (hA : IsClosed A)
    (n : ℕ) : (derivedSet : Set X → Set X)^[n] A = iteratedDerivedSet A n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hclosed : IsClosed ((derivedSet : Set X → Set X)^[n] A) := by
      cases n with
      | zero => exact hA
      | succ m =>
        rw [Function.iterate_succ_apply']
        exact isClosed_derivedSet _
    rw [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one,
      iteratedDerivedSet_succ, ← ih, hclosed.relDerivedSet_eq]

end DerivedSetIter

section CantorBendixsonRank

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The finite Cantor–Bendixson rank of a subset $A \subseteq X$, defined in `ℕ∞` as
$\inf \{n \in \mathbb{N} \mid A^{(n)} \text{ is finite}\}$. It equals $0$ when $A$ is finite,
$r(A') + 1$ when $A$ is infinite of finite rank in a $T_1$ space, and $\top$ when no finite iterate
of `derivedSet` is finite. -/
noncomputable def cantorBendixsonRank (A : Set X) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | ((derivedSet : Set X → Set X)^[n] A).Finite})

/-- Definitional unfolding of `TopologicalSpace.cantorBendixsonRank`. -/
theorem cantorBendixsonRank_def (A : Set X) :
    cantorBendixsonRank A =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | ((derivedSet : Set X → Set X)^[n] A).Finite}) := by
  unfold cantorBendixsonRank
  rfl

/-- In a $T_1$ space, $r(A) \le n$ holds if and only if the $n$-th derived set $A^{(n)}$ is
finite. -/
@[simp, grind =]
theorem cantorBendixsonRank_le_iff [T1Space X] {A : Set X} {n : ℕ} :
    cantorBendixsonRank A ≤ n ↔ ((derivedSet : Set X → Set X)^[n] A).Finite := by
  rw [cantorBendixsonRank_def]
  constructor
  · intro h
    by_contra hinf
    have hle : (n + 1 : ℕ∞) ≤ sInf ((Nat.cast : ℕ → ℕ∞) ''
        {k : ℕ | ((derivedSet : Set X → Set X)^[k] A).Finite}) := by
      refine le_sInf ?_
      rintro _ ⟨k, hk, rfl⟩
      have hnk : n + 1 ≤ k := by
        by_contra hle
        exact hinf (derivedSet_iterate_finite_of_le (by omega) hk)
      exact_mod_cast hnk
    have hlt := lt_of_le_of_lt h (by norm_cast; omega : (n : ℕ∞) < (n + 1 : ℕ∞))
    exact not_le_of_gt hlt hle
  · intro hn
    exact sInf_le ⟨n, hn, rfl⟩

/-- If $A^{(n)}$ is finite, then $r(A) \le n$ (without requiring $T_1$). -/
theorem cantorBendixsonRank_le_of_finite {A : Set X} {n : ℕ}
    (hn : ((derivedSet : Set X → Set X)^[n] A).Finite) :
    cantorBendixsonRank A ≤ n :=
  sInf_le ⟨n, hn, rfl⟩

/-- In a $T_1$ space, $r(A) = 0$ holds if and only if $A$ is finite. -/
@[simp, grind =]
theorem cantorBendixsonRank_eq_zero_iff [T1Space X] {A : Set X} :
    cantorBendixsonRank A = 0 ↔ A.Finite := by
  rw [← nonpos_iff_eq_zero]
  simpa using cantorBendixsonRank_le_iff (A := A) (n := 0)

/-- In a $T_1$ space, $r(A) < \top$ holds if and only if some finite-order derived set $A^{(n)}$ is
finite. -/
theorem cantorBendixsonRank_lt_top_iff [T1Space X] {A : Set X} :
    cantorBendixsonRank A < ⊤ ↔ ∃ n : ℕ, ((derivedSet : Set X → Set X)^[n] A).Finite := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h.ne
    exact ⟨n, cantorBendixsonRank_le_iff.mp (by rw [← hn])⟩
  · rintro ⟨n, hn⟩
    exact lt_of_le_of_lt (cantorBendixsonRank_le_iff.mpr hn) (ENat.natCast_lt_top n)

/-- In a $T_1$ space, if $A$ is infinite, then $r(A) = r(A') + 1$ in `ℕ∞`. -/
theorem cantorBendixsonRank_eq_succ_derivedSet [T1Space X] {A : Set X} (hA : A.Infinite) :
    cantorBendixsonRank A = cantorBendixsonRank (derivedSet A) + 1 := by
  refine le_antisymm ?_ ?_
  · by_cases htop : cantorBendixsonRank (derivedSet A) = ⊤
    · simp [htop]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      have hfin : ((derivedSet : Set X → Set X)^[n] (derivedSet A)).Finite :=
        cantorBendixsonRank_le_iff.mp (by rw [← hn])
      rw [← hn]
      norm_cast
      exact cantorBendixsonRank_le_iff.mpr (by simpa [Function.iterate_succ_apply] using hfin)
  · by_cases htop : cantorBendixsonRank A = ⊤
    · simp [htop]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      have hn_pos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        exact hA (cantorBendixsonRank_eq_zero_iff.mp hn.symm)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      have hfin : ((derivedSet : Set X → Set X)^[m] (derivedSet A)).Finite := by
        rw [← Function.iterate_succ_apply]
        exact cantorBendixsonRank_le_iff.mp (by rw [← hn])
      have hm : cantorBendixsonRank (derivedSet A) ≤ m := cantorBendixsonRank_le_iff.mpr hfin
      calc
        cantorBendixsonRank (derivedSet A) + 1 ≤ (m : ℕ∞) + 1 := add_le_add hm le_rfl
        _ = ((m + 1 : ℕ) : ℕ∞) := by norm_cast
        _ = cantorBendixsonRank A := hn

/-- Monotonicity of `cantorBendixsonRank` in a $T_1$ space: $A \subseteq B \implies r(A) \le r(B)$.
-/
theorem cantorBendixsonRank_mono [T1Space X] {A B : Set X} (hAB : A ⊆ B) :
    cantorBendixsonRank A ≤ cantorBendixsonRank B := by
  by_cases htop : cantorBendixsonRank B = ⊤
  · simp [htop]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    have hfinB : ((derivedSet : Set X → Set X)^[n] B).Finite :=
      cantorBendixsonRank_le_iff.mp (by rw [← hn])
    have hfinA : ((derivedSet : Set X → Set X)^[n] A).Finite :=
      hfinB.subset (derivedSet_iterate_mono hAB n)
    exact (cantorBendixsonRank_le_iff.mpr hfinA).trans_eq hn

/-- Finite-union law for `cantorBendixsonRank` in a $T_1$ space:
$r(A \cup B) = \max(r(A), r(B))$. -/
@[simp, grind =]
theorem cantorBendixsonRank_union [T1Space X] (A B : Set X) :
    cantorBendixsonRank (A ∪ B) = max (cantorBendixsonRank A) (cantorBendixsonRank B) := by
  refine le_antisymm ?_ (max_le (cantorBendixsonRank_mono subset_union_left)
    (cantorBendixsonRank_mono subset_union_right))
  by_cases htop : max (cantorBendixsonRank A) (cantorBendixsonRank B) = ⊤
  · simp [htop]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    have hA : cantorBendixsonRank A ≤ n := (le_max_left _ _).trans_eq hn.symm
    have hB : cantorBendixsonRank B ≤ n := (le_max_right _ _).trans_eq hn.symm
    have hfin : ((derivedSet : Set X → Set X)^[n] (A ∪ B)).Finite := by
      rw [derivedSet_iterate_union]
      exact (cantorBendixsonRank_le_iff.mp hA).union (cantorBendixsonRank_le_iff.mp hB)
    exact (cantorBendixsonRank_le_iff.mpr hfin).trans_eq hn

/-- Closure invariance of `cantorBendixsonRank` in a $T_1$ space: $r(\overline{A}) = r(A)$. -/
@[simp]
theorem cantorBendixsonRank_closure [T1Space X] (A : Set X) :
    cantorBendixsonRank (closure A) = cantorBendixsonRank A := by
  refine le_antisymm ?_ (cantorBendixsonRank_mono subset_closure)
  by_cases hfin : A.Finite
  · rw [hfin.isClosed.closure_eq]
  · by_cases htop : cantorBendixsonRank A = ⊤
    · simp [htop]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      have hn_pos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        exact hfin (cantorBendixsonRank_eq_zero_iff.mp hn.symm)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      have hfin_m1 : ((derivedSet : Set X → Set X)^[m + 1] (closure A)).Finite := by
        rw [derivedSet_iterate_succ_closure]
        exact cantorBendixsonRank_le_iff.mp (by rw [← hn])
      exact (cantorBendixsonRank_le_iff.mpr hfin_m1).trans_eq hn

/-- Homeomorphism invariance of `cantorBendixsonRank`: $r(g(A)) = r(A)$. -/
@[simp]
theorem cantorBendixsonRank_image_homeomorph (g : X ≃ₜ Y) (A : Set X) :
    cantorBendixsonRank (g '' A) = cantorBendixsonRank A := by
  simp only [cantorBendixsonRank_def, derivedSet_iterate_image_homeomorph]
  congr 1; ext _
  simp [Set.finite_image_iff g.injective.injOn]

/-- Homeomorphism preimage invariance of `cantorBendixsonRank`: $r(g^{-1}(B)) = r(B)$. -/
@[simp]
theorem cantorBendixsonRank_preimage_homeomorph (g : X ≃ₜ Y) (B : Set Y) :
    cantorBendixsonRank (g ⁻¹' B) = cantorBendixsonRank B := by
  have h : g ⁻¹' B = g.symm '' B := (g.toEquiv.image_symm_eq_preimage B).symm
  rw [h, cantorBendixsonRank_image_homeomorph]

/-- In a $T_1$ space, if $x$ has an open neighborhood $U$ whose intersection with $A$ is finite,
then $x \notin A'$. -/
theorem not_mem_derivedSet_of_inter_finite [T1Space X] {A U : Set X} (hU : IsOpen U) {x : X}
    (hxU : x ∈ U) (hfin : (U ∩ A).Finite) : x ∉ derivedSet A := by
  intro hx
  have hV_open : IsOpen (U \ ((U ∩ A) \ {x})) :=
    hU.sdiff (hfin.subset Set.sdiff_subset).isClosed
  have hxV : x ∈ U \ ((U ∩ A) \ {x}) := ⟨hxU, fun h ↦ h.2 rfl⟩
  rw [mem_derivedSet, accPt_iff_frequently, frequently_nhds_iff] at hx
  obtain ⟨y, hyV, hyne, hyA⟩ := hx _ hxV hV_open
  exact hyV.2 ⟨⟨hyV.1, hyA⟩, hyne⟩

/-- In a $T_1$ space, if $x$ has an open neighborhood $U$ such that $U \cap A \subseteq U \cap B$,
or more generally $U \cap A = U \cap B$, then $x \in A' \iff x \in B'$. -/
theorem mem_derivedSet_iff_of_open_inter_eq {A B U : Set X} (hU : IsOpen U) {x : X} (hxU : x ∈ U)
    (hinter : U ∩ A = U ∩ B) : x ∈ derivedSet A ↔ x ∈ derivedSet B := by
  simp only [mem_derivedSet, accPt_iff_frequently, frequently_nhds_iff]
  constructor <;> intro h V hxV hV <;>
    obtain ⟨y, hyVU, hyne, hy⟩ := h (V ∩ U) ⟨hxV, hxU⟩ (hV.inter hU)
  · have hyB : y ∈ U ∩ B := hinter ▸ ⟨hyVU.2, hy⟩
    exact ⟨y, hyVU.1, hyne, hyB.2⟩
  · have hyA : y ∈ U ∩ A := hinter.symm ▸ ⟨hyVU.2, hy⟩
    exact ⟨y, hyVU.1, hyne, hyA.2⟩

/-- In a $T_1$ space, if $U$ is open and $U \cap A = U \cap B$, then
$U \cap A^{(n)} = U \cap B^{(n)}$ for all $n \in \mathbb{N}$. -/
theorem open_inter_derivedSet_iterate_eq {A B U : Set X} (hU : IsOpen U) (hinter : U ∩ A = U ∩ B)
    (n : ℕ) : U ∩ (derivedSet : Set X → Set X)^[n] A =
      U ∩ (derivedSet : Set X → Set X)^[n] B := by
  induction n with
  | zero => exact hinter
  | succ n ih =>
    ext x
    simp only [Set.mem_inter_iff, Function.iterate_succ_apply']
    exact and_congr_right fun hxU ↦ mem_derivedSet_iff_of_open_inter_eq hU hxU ih

end CantorBendixsonRank

section UnitIntervalWitnesses

private noncomputable def unitInvSucc (k : ℕ) : unitInterval :=
  ⟨1 / ((k : ℝ) + 1), by positivity,
    div_le_self zero_le_one (by linarith [show (0 : ℝ) ≤ k by positivity])⟩

/-- The canonical rank-$1$ sequence $\{0\} \cup \{1/(k+1) \mid k \in \mathbb{N}\}$ in
`unitInterval`. -/
noncomputable def unitSeqZeroSet : Set unitInterval :=
  {0} ∪ Set.range unitInvSucc

/-- Definitional unfolding of `TopologicalSpace.unitSeqZeroSet`. -/
theorem unitSeqZeroSet_def :
    unitSeqZeroSet = {0} ∪ {x : unitInterval | ∃ k : ℕ, (x : ℝ) = 1 / ((k : ℝ) + 1)} := by
  ext x
  simp only [unitSeqZeroSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_range,
    Set.mem_ofPred_eq, unitInvSucc, Subtype.ext_iff]
  simp only [eq_comm]

/-- The derived set of `unitSeqZeroSet` is `{0}`. -/
@[simp]
theorem derivedSet_unitSeqZeroSet : derivedSet unitSeqZeroSet = {(0 : unitInterval)} := by
  ext x
  rw [mem_singleton_iff]
  constructor
  · intro hx
    by_contra hx0
    have hx_pos : (0 : ℝ) < (x : ℝ) :=
      lt_of_le_of_ne x.2.1 (fun h ↦ hx0 (Subtype.ext h.symm))
    let U : Set unitInterval := {y : unitInterval | (x : ℝ) / 2 < (y : ℝ)}
    have hU_open : IsOpen U := isOpen_Ioi.preimage continuous_subtype_val
    have hxU : x ∈ U := by change (x : ℝ) / 2 < (x : ℝ); linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / (x : ℝ))
    have hfin : (U ∩ unitSeqZeroSet).Finite := by
      refine ((Set.finite_lt_nat N).image unitInvSucc).subset ?_
      rintro y ⟨hyU, hy0 | ⟨k, rfl⟩⟩
      · simp only [Set.mem_singleton_iff] at hy0
        subst hy0
        change (x : ℝ) / 2 < 0 at hyU
        linarith
      · refine ⟨k, ?_, rfl⟩
        change (x : ℝ) / 2 < 1 / ((k : ℝ) + 1) at hyU
        have hk : ((k : ℝ) + 1) < 2 / (x : ℝ) := by
          rw [lt_div_iff₀ hx_pos]
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp hyU
          linarith
        exact_mod_cast (by linarith : (k : ℝ) < N)
    exact not_mem_derivedSet_of_inter_finite hU_open hxU hfin hx
  · rintro rfl
    rw [mem_derivedSet, accPt_iff_frequently, frequently_nhds_iff]
    intro U hxU hU
    rw [Metric.isOpen_iff] at hU
    obtain ⟨ε, hε, hball⟩ := hU 0 hxU
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨unitInvSucc k, hball ?_, ?_, Or.inr ⟨k, rfl⟩⟩
    · change dist (1 / ((k : ℝ) + 1)) (0 : ℝ) < ε
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      simpa only [one_div] using hk
    · intro h
      have h0 := congrArg Subtype.val h
      simp only [Set.Icc.coe_zero, unitInvSucc] at h0
      exact (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)).ne' h0

/-- The Cantor–Bendixson rank of `unitSeqZeroSet` is `1`. -/
theorem cantorBendixsonRank_unitSeqZeroSet :
    cantorBendixsonRank unitSeqZeroSet = 1 := by
  have hinf : unitSeqZeroSet.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := unitInvSucc) ?_ fun k ↦ Or.inr ⟨k, rfl⟩
    intro i j hij
    have hval := congrArg Subtype.val hij
    simp only [unitInvSucc, one_div, inv_inj] at hval
    exact_mod_cast (by linarith : (i : ℝ) = j)
  rw [cantorBendixsonRank_eq_succ_derivedSet hinf, derivedSet_unitSeqZeroSet,
    cantorBendixsonRank_eq_zero_iff.mpr (Set.finite_singleton 0), zero_add]

private noncomputable def scaleUnitCell (k : ℕ) (y : unitInterval) : unitInterval :=
  ⟨1 / (2 : ℝ) ^ (k + 2) + (y : ℝ) / (2 : ℝ) ^ (k + 3),
    add_nonneg (by positivity) (div_nonneg y.2.1 (by positivity)),
    by
      have h1 : (y : ℝ) / (2 : ℝ) ^ (k + 3) ≤ 1 / (2 : ℝ) ^ (k + 3) :=
        div_le_div_of_nonneg_right y.2.2 (by positivity)
      have h2 : (1 : ℝ) / (2 : ℝ) ^ (k + 2) + 1 / (2 : ℝ) ^ (k + 3) ≤ 1 := by
        have hpow' : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by ring
        rw [hpow']
        have hsum : (1 : ℝ) / (2 : ℝ) ^ (k + 2) + 1 / (2 * (2 : ℝ) ^ (k + 2)) =
            (3 / 2 : ℝ) / (2 : ℝ) ^ (k + 2) := by ring
        rw [hsum, div_le_one (by positivity)]
        have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      linarith⟩

private lemma scaleUnitCell_injective (k : ℕ) : Function.Injective (scaleUnitCell k) := by
  intro a b hab
  have hv := congrArg Subtype.val hab
  simp only [scaleUnitCell] at hv
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + 3) := by positivity
  exact Subtype.ext (by
    have hdiv : (a : ℝ) / (2 : ℝ) ^ (k + 3) = (b : ℝ) / (2 : ℝ) ^ (k + 3) := by linarith
    exact (div_left_inj₀ hpow.ne').mp hdiv)

private lemma scaleUnitCell_continuous (k : ℕ) : Continuous (scaleUnitCell k) := by
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  refine Continuous.continuousAt ?_
  apply Continuous.subtype_mk
  fun_prop

private lemma scaleUnitCell_lt_prev {k : ℕ} (a b : unitInterval) :
    (scaleUnitCell (k + 1) a : ℝ) < (scaleUnitCell k b : ℝ) := by
  simp only [scaleUnitCell]
  have h1 : (a : ℝ) / (2 : ℝ) ^ (k + 1 + 3) ≤ 1 / (2 : ℝ) ^ (k + 4) := by
    rw [show k + 1 + 3 = k + 4 by omega]
    exact div_le_div_of_nonneg_right a.2.2 (by positivity)
  have h2 : 1 / (2 : ℝ) ^ (k + 1 + 2) + 1 / (2 : ℝ) ^ (k + 4) =
      3 / (2 : ℝ) ^ (k + 4) := by
    rw [show k + 1 + 2 = k + 3 by omega, show (2 : ℝ) ^ (k + 4) = 2 * (2 : ℝ) ^ (k + 3) by ring]
    ring
  have h3 : 3 / (2 : ℝ) ^ (k + 4) < 1 / (2 : ℝ) ^ (k + 2) := by
    rw [show (2 : ℝ) ^ (k + 4) = 4 * (2 : ℝ) ^ (k + 2) by ring]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
    rw [div_lt_div_iff₀ (by positivity) hpos]
    linarith
  have h4 : (0 : ℝ) ≤ (b : ℝ) / (2 : ℝ) ^ (k + 3) := div_nonneg b.2.1 (by positivity)
  linarith

private lemma scaleUnitCell_disjoint {j k : ℕ} (hjk : j ≠ k) (a b : unitInterval) :
    scaleUnitCell j a ≠ scaleUnitCell k b := by
  wlog hlt : j < k generalizing j k a b
  · exact (this hjk.symm b a (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)).symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hmono : ∀ n a b, (scaleUnitCell (j + n + 1) a : ℝ) < (scaleUnitCell j b : ℝ) := by
    intro n
    induction n with
    | zero => exact fun a b ↦ scaleUnitCell_lt_prev a b
    | succ n ih =>
      intro a b
      calc
        (scaleUnitCell (j + (n + 1) + 1) a : ℝ)
            < (scaleUnitCell (j + n + 1) 0 : ℝ) := by
          rw [show j + (n + 1) + 1 = (j + n + 1) + 1 by omega]
          exact scaleUnitCell_lt_prev a 0
        _ < (scaleUnitCell j b : ℝ) := ih 0 b
  intro h
  exact (hmono m b a).ne' (congrArg Subtype.val h)

/-- Explicit closed subset `cbRankUnitSet n ⊆ unitInterval` whose $n$-th derived set is `{0}`,
hence having exact Cantor–Bendixson rank `n`. -/
noncomputable def cbRankUnitSet : ℕ → Set unitInterval
  | 0 => {0}
  | n + 1 => {0} ∪ ⋃ k : ℕ, scaleUnitCell k '' cbRankUnitSet n

/-- Base case unfolding of `TopologicalSpace.cbRankUnitSet` at `0`. -/
@[simp]
theorem cbRankUnitSet_zero : cbRankUnitSet 0 = {0} := by
  unfold cbRankUnitSet
  rfl

/-- Recursive unfolding of `TopologicalSpace.cbRankUnitSet` at `n + 1`. -/
theorem cbRankUnitSet_succ (n : ℕ) :
    cbRankUnitSet (n + 1) =
      {0} ∪ ⋃ k : ℕ, {y : unitInterval | ∃ z ∈ cbRankUnitSet n,
        (y : ℝ) = 1 / (2 : ℝ) ^ (k + 2) + (z : ℝ) / (2 : ℝ) ^ (k + 3)} := by
  ext y
  simp only [cbRankUnitSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
    Set.mem_image, Set.mem_ofPred_eq, scaleUnitCell, Subtype.ext_iff]
  simp only [eq_comm]

private lemma zero_mem_cbRankUnitSet (n : ℕ) : (0 : unitInterval) ∈ cbRankUnitSet n := by
  cases n <;> simp [cbRankUnitSet]

private lemma scaleUnitCell_zero_mem_cbRankUnitSet (n k : ℕ) :
    scaleUnitCell k 0 ∈ cbRankUnitSet (n + 1) :=
  Or.inr (Set.mem_iUnion.mpr ⟨k, 0, zero_mem_cbRankUnitSet n, rfl⟩)

private lemma scaleUnitCell_bounds (k : ℕ) (z : unitInterval) :
    1 / (2 : ℝ) ^ (k + 2) ≤ (scaleUnitCell k z : ℝ) ∧
      (scaleUnitCell k z : ℝ) ≤ 1 / (2 : ℝ) ^ (k + 2) + 1 / (2 : ℝ) ^ (k + 3) := by
  simp only [scaleUnitCell]
  exact ⟨le_add_of_nonneg_right (div_nonneg z.2.1 (by positivity)),
    add_le_add le_rfl (div_le_div_of_nonneg_right z.2.2 (by positivity))⟩

private lemma scaleUnitCell_open_inter_eq (n k : ℕ) :
    let U : Set unitInterval :=
      {y : unitInterval | 1 / (2 : ℝ) ^ (k + 2) - 1 / (2 : ℝ) ^ (k + 5) < (y : ℝ) ∧
        (y : ℝ) < 1 / (2 : ℝ) ^ (k + 2) + 1 / (2 : ℝ) ^ (k + 3) + 1 / (2 : ℝ) ^ (k + 5)}
    U ∩ cbRankUnitSet (n + 1) = U ∩ (scaleUnitCell k '' cbRankUnitSet n) := by
  intro U
  ext y
  refine ⟨fun ⟨hyU, hy⟩ ↦ ⟨hyU, ?_⟩, fun ⟨hyU, hy⟩ ↦ ⟨hyU, Or.inr (Set.mem_iUnion.mpr ⟨k, hy⟩)⟩⟩
  rcases hy with rfl | hyi
  · exfalso
    have hy0 : 1 / (2 : ℝ) ^ (k + 2) - 1 / (2 : ℝ) ^ (k + 5) < 0 := hyU.1
    rw [show (2 : ℝ) ^ (k + 5) = 8 * (2 : ℝ) ^ (k + 2) by ring] at hy0
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
    have : 0 < 1 / (2 : ℝ) ^ (k + 2) - 1 / (8 * (2 : ℝ) ^ (k + 2)) := by
      rw [show 1 / (2 : ℝ) ^ (k + 2) - 1 / (8 * (2 : ℝ) ^ (k + 2)) =
          7 / (8 * (2 : ℝ) ^ (k + 2)) by ring]
      positivity
    linarith
  · obtain ⟨j, z, hz, rfl⟩ := Set.mem_iUnion.mp hyi
    by_cases hjk : j = k
    · subst hjk; exact ⟨z, hz, rfl⟩
    · exfalso
      have hjb := scaleUnitCell_bounds j z
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hle : j + 2 ≤ k + 1 := by omega
        have hpow : (2 : ℝ) ^ (j + 2) ≤ (2 : ℝ) ^ (k + 1) :=
          pow_le_pow_right₀ (by norm_num) hle
        have hdiv : (1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ 1 / (2 : ℝ) ^ (j + 2) :=
          one_div_le_one_div_of_le (by positivity) hpow
        have hupper := hyU.2
        have hsum : 1 / (2 : ℝ) ^ (k + 2) + 1 / (2 : ℝ) ^ (k + 3) + 1 / (2 : ℝ) ^ (k + 5) <
            1 / (2 : ℝ) ^ (k + 1) := by
          rw [show (2 : ℝ) ^ (k + 1) = 16 * (2 : ℝ) ^ (k + 1) / 16 by ring]
          have hpow1 : (2 : ℝ) ^ (k + 2) = 2 * (2 : ℝ) ^ (k + 1) := by ring
          have hpow2 : (2 : ℝ) ^ (k + 3) = 4 * (2 : ℝ) ^ (k + 1) := by ring
          have hpow3 : (2 : ℝ) ^ (k + 5) = 16 * (2 : ℝ) ^ (k + 1) := by ring
          rw [hpow1, hpow2, hpow3]
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
          have hlhs : 1 / (2 * (2 : ℝ) ^ (k + 1)) + 1 / (4 * (2 : ℝ) ^ (k + 1)) +
              1 / (16 * (2 : ℝ) ^ (k + 1)) = 13 / (16 * (2 : ℝ) ^ (k + 1)) := by ring
          have hrhs : 1 / (16 * (2 : ℝ) ^ (k + 1) / 16) = 16 / (16 * (2 : ℝ) ^ (k + 1)) := by ring
          rw [hlhs, hrhs]
          exact div_lt_div_of_pos_right (by norm_num) (by positivity)
        linarith
      · have hle : k + 3 ≤ j + 2 := by omega
        have hpow : (2 : ℝ) ^ (k + 3) ≤ (2 : ℝ) ^ (j + 2) :=
          pow_le_pow_right₀ (by norm_num) hle
        have hdiv : (1 : ℝ) / (2 : ℝ) ^ (j + 2) ≤ 1 / (2 : ℝ) ^ (k + 3) :=
          one_div_le_one_div_of_le (by positivity) hpow
        have hpow3 : (2 : ℝ) ^ (j + 3) = 2 * (2 : ℝ) ^ (j + 2) := by ring
        have hdiv3 : (1 : ℝ) / (2 : ℝ) ^ (j + 3) ≤ 1 / (2 : ℝ) ^ (k + 4) := by
          rw [hpow3, show (2 : ℝ) ^ (k + 4) = 2 * (2 : ℝ) ^ (k + 3) by ring]
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        have hlower := hyU.1
        have hsum : 1 / (2 : ℝ) ^ (k + 3) + 1 / (2 : ℝ) ^ (k + 4) <
            1 / (2 : ℝ) ^ (k + 2) - 1 / (2 : ℝ) ^ (k + 5) := by
          have h1 : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by ring
          have h2 : (2 : ℝ) ^ (k + 4) = 4 * (2 : ℝ) ^ (k + 2) := by ring
          have h3 : (2 : ℝ) ^ (k + 5) = 8 * (2 : ℝ) ^ (k + 2) := by ring
          rw [h1, h2, h3]
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
          have hl : 1 / (2 * (2 : ℝ) ^ (k + 2)) + 1 / (4 * (2 : ℝ) ^ (k + 2)) =
              6 / (8 * (2 : ℝ) ^ (k + 2)) := by ring
          have hr : 1 / (2 : ℝ) ^ (k + 2) - 1 / (8 * (2 : ℝ) ^ (k + 2)) =
              7 / (8 * (2 : ℝ) ^ (k + 2)) := by ring
          rw [hl, hr]
          exact div_lt_div_of_pos_right (by norm_num) (by positivity)
        linarith

private lemma scaleUnitCell_mem_open {k : ℕ} (z : unitInterval) :
    scaleUnitCell k z ∈
      {y : unitInterval | 1 / (2 : ℝ) ^ (k + 2) - 1 / (2 : ℝ) ^ (k + 5) < (y : ℝ) ∧
        (y : ℝ) < 1 / (2 : ℝ) ^ (k + 2) + 1 / (2 : ℝ) ^ (k + 3) + 1 / (2 : ℝ) ^ (k + 5)} := by
  have hb := scaleUnitCell_bounds k z
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 5) := by positivity
  exact ⟨by linarith, by linarith⟩

private lemma isOpen_scaleUnitCellWindow (k : ℕ) :
    IsOpen {y : unitInterval | 1 / (2 : ℝ) ^ (k + 2) - 1 / (2 : ℝ) ^ (k + 5) < (y : ℝ) ∧
      (y : ℝ) < 1 / (2 : ℝ) ^ (k + 2) + 1 / (2 : ℝ) ^ (k + 3) + 1 / (2 : ℝ) ^ (k + 5)} :=
  (isOpen_Ioi.preimage continuous_subtype_val).inter
    (isOpen_Iio.preimage continuous_subtype_val)

private noncomputable def scaleUnitCellHomeomorph (k : ℕ) :
    unitInterval ≃ₜ Set.Icc (1 / (2 : ℝ) ^ (k + 2))
      (1 / (2 : ℝ) ^ (k + 2) + 1 / (2 : ℝ) ^ (k + 3)) where
  toFun y := ⟨(scaleUnitCell k y : ℝ), scaleUnitCell_bounds k y⟩
  invFun z := ⟨((z : ℝ) - 1 / (2 : ℝ) ^ (k + 2)) * (2 : ℝ) ^ (k + 3),
    mul_nonneg (sub_nonneg.mpr z.2.1) (by positivity),
    by
      have hsub : (z : ℝ) - 1 / (2 : ℝ) ^ (k + 2) ≤ 1 / (2 : ℝ) ^ (k + 3) := by linarith [z.2.2]
      calc ((z : ℝ) - 1 / (2 : ℝ) ^ (k + 2)) * (2 : ℝ) ^ (k + 3)
          ≤ (1 / (2 : ℝ) ^ (k + 3)) * (2 : ℝ) ^ (k + 3) :=
            mul_le_mul_of_nonneg_right hsub (by positivity)
        _ = 1 := by field_simp⟩
  left_inv y := Subtype.ext (by simp [scaleUnitCell])
  right_inv z := Subtype.ext (by simp [scaleUnitCell])
  continuous_toFun :=
    Continuous.subtype_mk (continuous_subtype_val.comp (scaleUnitCell_continuous k)) _
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

private lemma isClosed_scaleUnitCell_image {k : ℕ} {S : Set unitInterval} (hS : IsClosed S) :
    IsClosed (scaleUnitCell k '' S) :=
  (hS.isCompact.image (scaleUnitCell_continuous k)).isClosed

private lemma accPt_zero_of_zero_mem_derivedSet_aux (n : ℕ) :
    (0 : unitInterval) ∈ derivedSet (cbRankUnitSet (n + 1)) := by
  rw [mem_derivedSet, accPt_iff_frequently, frequently_nhds_iff]
  intro U hxU hU
  rw [Metric.isOpen_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU 0 hxU
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨scaleUnitCell k 0, hball ?_, ?_, scaleUnitCell_zero_mem_cbRankUnitSet n k⟩
  · change dist (scaleUnitCell k 0 : ℝ) (0 : ℝ) < ε
    have hval : (scaleUnitCell k 0 : ℝ) = 1 / (2 : ℝ) ^ (k + 2) := by simp [scaleUnitCell]
    rw [hval, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have hle : 1 / (2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ k := by
      rw [one_div_pow]
      have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact one_div_le_one_div_of_le (by positivity) hpow
    linarith
  · intro h
    have h0 := congrArg Subtype.val h
    simp [scaleUnitCell] at h0

private lemma cbRankUnitSet_subset_Iic_eps (n : ℕ) {x : unitInterval} (hx : 0 < (x : ℝ)) :
    ∃ K : ℕ, ∀ y ∈ cbRankUnitSet (n + 1), (x : ℝ) / 2 < (y : ℝ) →
      ∃ k < K, y ∈ scaleUnitCell k '' cbRankUnitSet n := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / (x : ℝ))
  refine ⟨K, fun y hy hyx ↦ ?_⟩
  rcases hy with rfl | hyi
  · change (x : ℝ) / 2 < 0 at hyx; linarith
  · obtain ⟨k, z, hz, rfl⟩ := Set.mem_iUnion.mp hyi
    refine ⟨k, ?_, z, hz, rfl⟩
    have hb := (scaleUnitCell_bounds k z).2
    have hle : (1 : ℝ) / (2 : ℝ) ^ (k + 2) + 1 / (2 : ℝ) ^ (k + 3) ≤ 1 / (k + 1 : ℝ) := by
      have hsum : 1 / (2 : ℝ) ^ (k + 2) + 1 / (2 : ℝ) ^ (k + 3) =
          3 / (2 : ℝ) ^ (k + 3) := by
        rw [show (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) by ring]; ring
      rw [hsum]
      have hpow : 3 * ((k : ℝ) + 1) ≤ (2 : ℝ) ^ (k + 3) := by
        clear * -
        induction k with
        | zero => norm_num
        | succ k ih =>
          have h3 : (3 : ℝ) * ((k : ℝ) + 1 + 1) ≤ 2 * (3 * ((k : ℝ) + 1)) := by
            have hk : (0 : ℝ) ≤ k := by positivity
            linarith
          rw [pow_succ']
          push_cast
          linarith
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    have hlt : (x : ℝ) / 2 < 1 / ((k : ℝ) + 1) := by linarith
    have hk : ((k : ℝ) + 1) < 2 / (x : ℝ) := by
      rw [lt_div_iff₀ hx]
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp hlt
      linarith
    exact_mod_cast (by linarith : (k : ℝ) < K)

private lemma derivedSet_scaleUnitCell_image_subset {k : ℕ} {S : Set unitInterval} :
    derivedSet (scaleUnitCell k '' S) ⊆ scaleUnitCell k '' derivedSet S := by
  have himg_closed : IsClosed (Set.range (scaleUnitCell k)) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image (scaleUnitCell_continuous k)).isClosed
  intro y hy
  have hy_range : y ∈ Set.range (scaleUnitCell k) :=
    (isClosed_iff_derivedSet_subset _).mp himg_closed
      (derivedSet_mono _ _ (Set.image_subset_range _ _) hy)
  obtain ⟨z, rfl⟩ := hy_range
  refine ⟨z, ?_, rfl⟩
  rw [mem_derivedSet, accPt_iff_frequently, frequently_nhds_iff] at hy ⊢
  intro V hzV hV
  let e := scaleUnitCellHomeomorph k
  let W_sub : Set (Set.Icc (1 / (2 : ℝ) ^ (k + 2))
      (1 / (2 : ℝ) ^ (k + 2) + 1 / (2 : ℝ) ^ (k + 3))) := e.symm ⁻¹' V
  have hW_open : IsOpen W_sub := hV.preimage e.continuous_invFun
  rw [isOpen_induced_iff] at hW_open
  obtain ⟨U_real, hU_real_open, hU_eq⟩ := hW_open
  let U : Set unitInterval := Subtype.val ⁻¹' U_real
  have hU_open : IsOpen U := hU_real_open.preimage continuous_subtype_val
  have hzU : scaleUnitCell k z ∈ U := by
    have hmem : e z ∈ W_sub := by simp [W_sub, hzV]
    have hmem' : (⟨(scaleUnitCell k z : ℝ), scaleUnitCell_bounds k z⟩ :
        Set.Icc (1 / (2 : ℝ) ^ (k + 2))
          (1 / (2 : ℝ) ^ (k + 2) + 1 / (2 : ℝ) ^ (k + 3))) ∈
        Subtype.val ⁻¹' U_real := hU_eq.symm ▸ hmem
    exact hmem'
  obtain ⟨y', hy'U, hy'ne, ⟨w, hwS, rfl⟩⟩ := hy U hzU hU_open
  refine ⟨w, ?_, fun h ↦ hy'ne (congrArg (scaleUnitCell k) h), hwS⟩
  have hmem' : (⟨(scaleUnitCell k w : ℝ), scaleUnitCell_bounds k w⟩ :
      Set.Icc (1 / (2 : ℝ) ^ (k + 2))
        (1 / (2 : ℝ) ^ (k + 2) + 1 / (2 : ℝ) ^ (k + 3))) ∈ W_sub := by
    rw [← hU_eq]
    exact hy'U
  simpa [W_sub, e, scaleUnitCellHomeomorph, scaleUnitCell] using hmem'

private lemma derivedSet_iterate_scaleUnitCell_image_subset (k : ℕ) (S : Set unitInterval)
    (m : ℕ) :
    (derivedSet : Set unitInterval → Set unitInterval)^[m] (scaleUnitCell k '' S) ⊆
      scaleUnitCell k '' ((derivedSet : Set unitInterval → Set unitInterval)^[m] S) := by
  induction m with
  | zero => exact Set.Subset.rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ((derivedSet_mono _ _ ih).trans derivedSet_scaleUnitCell_image_subset).trans
      (by rw [Function.iterate_succ_apply'])

private lemma image_derivedSet_iterate_scaleUnitCell (k : ℕ) (S : Set unitInterval) (m : ℕ) :
    scaleUnitCell k '' ((derivedSet : Set unitInterval → Set unitInterval)^[m] S) ⊆
      (derivedSet : Set unitInterval → Set unitInterval)^[m] (scaleUnitCell k '' S) := by
  induction m with
  | zero => exact Set.Subset.rfl
  | succ m ihm =>
    simp only [Function.iterate_succ_apply']
    exact ((scaleUnitCell_continuous k).image_derivedSet
      (scaleUnitCell_injective k)).trans (derivedSet_mono _ _ ihm)

private lemma derivedSet_iterate_biUnion_finset (S : Finset ℕ) (f : ℕ → Set unitInterval)
    (n : ℕ) :
    (derivedSet : Set unitInterval → Set unitInterval)^[n] (⋃ k ∈ S, f k) =
      ⋃ k ∈ S, (derivedSet : Set unitInterval → Set unitInterval)^[n] (f k) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    cases n with
    | zero => rfl
    | succ m =>
      rw [Function.iterate_succ_apply, derivedSet_eq_empty_of_finite finite_empty]
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply', ihm, derivedSet_eq_empty_of_finite finite_empty]
  | @insert a s has ihs =>
    simp only [Finset.mem_insert, Set.iUnion_or, Set.iUnion_union_distrib,
      Set.iUnion_iUnion_eq_left, derivedSet_iterate_union, ihs]

private lemma tendsto_scaleUnitCell_zero :
    Tendsto (fun k : ℕ ↦ scaleUnitCell k 0) atTop (𝓝 (0 : unitInterval)) := by
  rw [tendsto_subtype_rng]
  have hval : (fun k : ℕ ↦ (scaleUnitCell k 0 : ℝ)) = fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) := by
    ext k; simp [scaleUnitCell]
  rw [hval, Set.Icc.coe_zero]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
    (tendsto_add_atTop_nat 2)

/-- For every $n \in \mathbb{N}$, `cbRankUnitSet n` is closed in `unitInterval`, and its $n$-th
iterated derived set equals `{0}`. -/
theorem isClosed_and_derivedSet_iterate_cbRankUnitSet (n : ℕ) :
    IsClosed (cbRankUnitSet n) ∧
      (derivedSet : Set unitInterval → Set unitInterval)^[n] (cbRankUnitSet n) = {0} := by
  induction n with
  | zero => exact ⟨isClosed_singleton, rfl⟩
  | succ n ih =>
    have hclosed : IsClosed (cbRankUnitSet (n + 1)) := by
      rw [isClosed_iff_derivedSet_subset]
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; exact zero_mem_cbRankUnitSet (n + 1)
      · have hx_pos : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (fun h ↦ hx0 (Subtype.ext h.symm))
        obtain ⟨K, hK⟩ := cbRankUnitSet_subset_Iic_eps n hx_pos
        let U : Set unitInterval := {y : unitInterval | (x : ℝ) / 2 < (y : ℝ)}
        have hU_open : IsOpen U := isOpen_Ioi.preimage continuous_subtype_val
        have hxU : x ∈ U := by change (x : ℝ) / 2 < (x : ℝ); linarith
        have hsub : U ∩ cbRankUnitSet (n + 1) =
            U ∩ ⋃ k ∈ Finset.range K, scaleUnitCell k '' cbRankUnitSet n := by
          ext y
          refine ⟨fun ⟨hyU, hy⟩ ↦ ⟨hyU, ?_⟩, fun ⟨hyU, hy⟩ ↦ ⟨hyU, ?_⟩⟩
          · obtain ⟨k, hk, hyk⟩ := hK y hy hyU
            exact Set.mem_biUnion (Finset.mem_range.mpr hk) hyk
          · obtain ⟨k, _, hyk⟩ := Set.mem_iUnion₂.mp hy
            exact Or.inr (Set.mem_iUnion.mpr ⟨k, hyk⟩)
        have hmem := (mem_derivedSet_iff_of_open_inter_eq hU_open hxU hsub).mp hx
        have hclosed_union :
            IsClosed (⋃ k ∈ Finset.range K, scaleUnitCell k '' cbRankUnitSet n) :=
          (Finset.range K).finite_toSet.isClosed_biUnion fun k _ ↦
            isClosed_scaleUnitCell_image ih.1
        have hmem_union : x ∈ ⋃ k ∈ Finset.range K, scaleUnitCell k '' cbRankUnitSet n :=
          (isClosed_iff_derivedSet_subset _).mp hclosed_union hmem
        obtain ⟨k, _, hyk⟩ := Set.mem_iUnion₂.mp hmem_union
        exact Or.inr (Set.mem_iUnion.mpr ⟨k, hyk⟩)
    refine ⟨hclosed, ?_⟩
    have hcell_mem : ∀ k : ℕ, scaleUnitCell k 0 ∈
        (derivedSet : Set unitInterval → Set unitInterval)^[n] (cbRankUnitSet (n + 1)) := by
      intro k
      have hmem_img : scaleUnitCell k 0 ∈
          (derivedSet : Set unitInterval → Set unitInterval)^[n]
            (scaleUnitCell k '' cbRankUnitSet n) :=
        image_derivedSet_iterate_scaleUnitCell k (cbRankUnitSet n) n
          ⟨0, ih.2 ▸ rfl, rfl⟩
      exact (Set.ext_iff.mp (open_inter_derivedSet_iterate_eq (isOpen_scaleUnitCellWindow k)
        (scaleUnitCell_open_inter_eq n k) n) (scaleUnitCell k 0) |>.mpr
        ⟨scaleUnitCell_mem_open 0, hmem_img⟩).2
    have hstep_n : (derivedSet : Set unitInterval → Set unitInterval)^[n] (cbRankUnitSet (n + 1)) =
        {0} ∪ Set.range fun k : ℕ ↦ scaleUnitCell k 0 := by
      ext y
      constructor
      · intro hy
        by_cases hy0 : y = 0
        · exact Or.inl hy0
        · have hy_pos : 0 < (y : ℝ) := lt_of_le_of_ne y.2.1 (fun h ↦ hy0 (Subtype.ext h.symm))
          obtain ⟨K, hK⟩ := cbRankUnitSet_subset_Iic_eps n hy_pos
          let U : Set unitInterval := {z : unitInterval | (y : ℝ) / 2 < (z : ℝ)}
          have hU_open : IsOpen U := isOpen_Ioi.preimage continuous_subtype_val
          have hyU : y ∈ U := by change (y : ℝ) / 2 < (y : ℝ); linarith
          have hsub : U ∩ cbRankUnitSet (n + 1) =
              U ∩ ⋃ k ∈ Finset.range K, scaleUnitCell k '' cbRankUnitSet n := by
            ext z
            refine ⟨fun ⟨hzU, hz⟩ ↦ ⟨hzU, ?_⟩, fun ⟨hzU, hz⟩ ↦ ⟨hzU, ?_⟩⟩
            · obtain ⟨k, hk, hzk⟩ := hK z hz hzU
              exact Set.mem_biUnion (Finset.mem_range.mpr hk) hzk
            · obtain ⟨k, _, hzk⟩ := Set.mem_iUnion₂.mp hz
              exact Or.inr (Set.mem_iUnion.mpr ⟨k, hzk⟩)
          have hy_inter :=
            (Set.ext_iff.mp (open_inter_derivedSet_iterate_eq hU_open hsub n) y).mp ⟨hyU, hy⟩
          have hy_union : y ∈ (derivedSet : Set unitInterval → Set unitInterval)^[n]
              (⋃ k ∈ Finset.range K, scaleUnitCell k '' cbRankUnitSet n) := hy_inter.2
          clear hsub hy_inter
          rw [derivedSet_iterate_biUnion_finset] at hy_union
          obtain ⟨k, _, hyk⟩ := Set.mem_iUnion₂.mp hy_union
          have hyk' := derivedSet_iterate_scaleUnitCell_image_subset k (cbRankUnitSet n) n hyk
          rw [ih.2, Set.image_singleton] at hyk'
          exact Or.inr ⟨k, hyk'.symm⟩
      · rintro (rfl | ⟨k, rfl⟩)
        · cases n with
          | zero => exact zero_mem_cbRankUnitSet 1
          | succ m =>
            have hm_closed : IsClosed ((derivedSet : Set unitInterval → Set unitInterval)^[m + 1]
                (cbRankUnitSet (m + 2))) := by
              rw [Function.iterate_succ_apply']
              exact isClosed_derivedSet _
            exact hm_closed.mem_of_tendsto tendsto_scaleUnitCell_zero
              (Eventually.of_forall hcell_mem)
        · exact hcell_mem k
    rw [Function.iterate_succ_apply', hstep_n]
    ext y
    rw [mem_singleton_iff]
    constructor
    · intro hy
      by_contra hy0
      have hy_pos : 0 < (y : ℝ) := lt_of_le_of_ne y.2.1 (fun h ↦ hy0 (Subtype.ext h.symm))
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / (y : ℝ))
      let U : Set unitInterval := {z : unitInterval | (y : ℝ) / 2 < (z : ℝ)}
      have hU_open : IsOpen U := isOpen_Ioi.preimage continuous_subtype_val
      have hyU : y ∈ U := by change (y : ℝ) / 2 < (y : ℝ); linarith
      have hfin : (U ∩ ({0} ∪ Set.range fun k : ℕ ↦ scaleUnitCell k 0)).Finite := by
        refine ((Set.finite_lt_nat N).image fun k : ℕ ↦ scaleUnitCell k 0).subset ?_
        rintro z ⟨hzU, hz0 | ⟨k, rfl⟩⟩
        · simp only [Set.mem_singleton_iff] at hz0; subst hz0
          change (y : ℝ) / 2 < 0 at hzU; linarith
        · refine ⟨k, ?_, rfl⟩
          have hk0 : (scaleUnitCell k 0 : ℝ) = 1 / (2 : ℝ) ^ (k + 2) := by simp [scaleUnitCell]
          have hpow : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ (k + 2) := by
            clear * -
            induction k with
            | zero => norm_num
            | succ k ih =>
              have hk : (0 : ℝ) ≤ k := by positivity
              rw [pow_succ']
              push_cast
              linarith
          have hzU' : (y : ℝ) / 2 < (scaleUnitCell k 0 : ℝ) := hzU
          have hz' : (y : ℝ) / 2 < 1 / (2 : ℝ) ^ (k + 2) := hk0 ▸ hzU'
          have hz'' : (y : ℝ) / 2 < 1 / ((k : ℝ) + 1) :=
            lt_of_lt_of_le hz' (one_div_le_one_div_of_le (by positivity) hpow)
          have hk : ((k : ℝ) + 1) < 2 / (y : ℝ) := by
            rw [lt_div_iff₀ hy_pos]
            have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp hz''
            linarith
          exact_mod_cast (by linarith : (k : ℝ) < N)
      exact not_mem_derivedSet_of_inter_finite hU_open hyU hfin hy
    · rintro rfl
      rw [mem_derivedSet, accPt_iff_frequently, frequently_nhds_iff]
      intro U hxU hU
      rw [Metric.isOpen_iff] at hU
      obtain ⟨ε, hε, hball⟩ := hU 0 hxU
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨scaleUnitCell k 0, hball ?_, ?_, Or.inr ⟨k, rfl⟩⟩
      · change dist (scaleUnitCell k 0 : ℝ) (0 : ℝ) < ε
        have hval : (scaleUnitCell k 0 : ℝ) = 1 / (2 : ℝ) ^ (k + 2) := by simp [scaleUnitCell]
        rw [hval, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        have hle : 1 / (2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ k := by
          rw [one_div_pow]
          exact one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_right₀ (by norm_num) (by omega))
        linarith
      · intro h
        have h0 := congrArg Subtype.val h
        simp [scaleUnitCell] at h0

/-- Every closed subset `cbRankUnitSet n` is closed in `unitInterval`. -/
theorem isClosed_cbRankUnitSet (n : ℕ) : IsClosed (cbRankUnitSet n) :=
  (isClosed_and_derivedSet_iterate_cbRankUnitSet n).1

/-- The $n$-th iterated derived set of `cbRankUnitSet n` is `{0}`. -/
@[simp]
theorem derivedSet_iterate_cbRankUnitSet (n : ℕ) :
    (derivedSet : Set unitInterval → Set unitInterval)^[n] (cbRankUnitSet n) = {0} :=
  (isClosed_and_derivedSet_iterate_cbRankUnitSet n).2

/-- The Cantor–Bendixson rank of `cbRankUnitSet n` is `n` for every `n : ℕ`. -/
@[simp]
theorem cantorBendixsonRank_cbRankUnitSet (n : ℕ) :
    cantorBendixsonRank (cbRankUnitSet n) = n := by
  cases n with
  | zero => simp [cbRankUnitSet]
  | succ m =>
    refine le_antisymm ?_ ?_
    · exact cantorBendixsonRank_le_iff.mpr
        (by rw [derivedSet_iterate_cbRankUnitSet]; exact finite_singleton 0)
    · by_contra hlt
      have hlt' : cantorBendixsonRank (cbRankUnitSet (m + 1)) < ((m + 1 : ℕ) : ℕ∞) :=
        lt_of_not_ge hlt
      have hle : cantorBendixsonRank (cbRankUnitSet (m + 1)) ≤ m := by
        obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp
          (lt_trans hlt' (ENat.natCast_lt_top (m + 1))).ne
        rw [← hk] at hlt' ⊢
        exact_mod_cast Nat.le_of_lt_succ (Nat.cast_lt.mp hlt')
      have hfin : ((derivedSet : Set unitInterval → Set unitInterval)^[m]
          (cbRankUnitSet (m + 1))).Finite := cantorBendixsonRank_le_iff.mp hle
      have hinf : (Set.range fun k : ℕ ↦ scaleUnitCell k 0).Infinite := by
        refine Set.infinite_range_of_injective fun i j hij ↦ ?_
        by_contra hne
        exact scaleUnitCell_disjoint hne 0 0 hij
      have hsub : Set.range (fun k : ℕ ↦ scaleUnitCell k 0) ⊆
          (derivedSet : Set unitInterval → Set unitInterval)^[m] (cbRankUnitSet (m + 1)) := by
        intro y hy
        obtain ⟨k, rfl⟩ := hy
        have hmem_img : scaleUnitCell k 0 ∈
            (derivedSet : Set unitInterval → Set unitInterval)^[m]
              (scaleUnitCell k '' cbRankUnitSet m) :=
          image_derivedSet_iterate_scaleUnitCell k (cbRankUnitSet m) m
            ⟨0, derivedSet_iterate_cbRankUnitSet m ▸ rfl, rfl⟩
        exact (Set.ext_iff.mp (open_inter_derivedSet_iterate_eq (isOpen_scaleUnitCellWindow k)
          (scaleUnitCell_open_inter_eq m k) m) (scaleUnitCell k 0) |>.mpr
          ⟨scaleUnitCell_mem_open 0, hmem_img⟩).2
      exact hinf (hfin.subset hsub)

private lemma derivedSet_univ_unitInterval :
    derivedSet (Set.univ : Set unitInterval) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true, mem_derivedSet, accPt_iff_frequently, frequently_nhds_iff]
  intro U hxU hU
  rw [Metric.isOpen_iff] at hU
  obtain ⟨ε, hε, hball⟩ := hU x hxU
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
  by_cases hx : (x : ℝ) ≤ 1 / 2
  · let y : unitInterval := ⟨(x : ℝ) + δ, by linarith [x.2.1], by linarith⟩
    refine ⟨y, hball ?_, ?_, trivial⟩
    · change dist ((x : ℝ) + δ) (x : ℝ) < ε
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact hδ_lt
    · intro hyx
      have hv := congrArg Subtype.val hyx
      change (x : ℝ) + δ = (x : ℝ) at hv
      linarith
  · push Not at hx
    let y : unitInterval := ⟨(x : ℝ) - δ, by linarith, by linarith [x.2.2]⟩
    refine ⟨y, hball ?_, ?_, trivial⟩
    · change dist ((x : ℝ) - δ) (x : ℝ) < ε
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
      exact hδ_lt
    · intro hyx
      have hv := congrArg Subtype.val hyx
      change (x : ℝ) - δ = (x : ℝ) at hv
      linarith

/-- Every finite-order iterated derived set of `Set.univ : Set unitInterval` equals `Set.univ`. -/
theorem derivedSet_iterate_univ_unitInterval (n : ℕ) :
    (derivedSet : Set unitInterval → Set unitInterval)^[n] Set.univ = Set.univ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, derivedSet_univ_unitInterval]

/-- The Cantor–Bendixson rank of the full unit interval `Set.univ : Set unitInterval` is `⊤`. -/
@[simp]
theorem cantorBendixsonRank_univ_unitInterval :
    cantorBendixsonRank (Set.univ : Set unitInterval) = ⊤ := by
  by_contra hne
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  have hfin : ((derivedSet : Set unitInterval → Set unitInterval)^[n] Set.univ).Finite :=
    cantorBendixsonRank_le_iff.mp hn.symm.le
  rw [derivedSet_iterate_univ_unitInterval] at hfin
  have hinf : unitSeqZeroSet.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := unitInvSucc) ?_ fun k ↦ Or.inr ⟨k, rfl⟩
    intro i j hij
    have hval := congrArg Subtype.val hij
    simp only [unitInvSucc, one_div, inv_inj] at hval
    exact_mod_cast (by linarith : (i : ℝ) = j)
  exact hinf (hfin.subset (Set.subset_univ _))

end UnitIntervalWitnesses

end TopologicalSpace

