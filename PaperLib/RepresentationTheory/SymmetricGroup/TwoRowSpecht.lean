module

public import Mathlib.Data.Sym.Card
public import TauCeti.Algebra.MonoidAlgebra.ScalarExtension
public import TauCeti.RepresentationTheory.Rep.OfMulAction
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
public import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
public import TauCeti.RepresentationTheory.Symmetric.Standard

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import TauCeti.RepresentationTheory.Augmentation.BaseChange
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow

/-!
# Two-Row Partitions $(n-2, 2)$ and the Zero-Degree Edge Space

This module develops the combinatorics of the two-row partitions $(n + 2, 2) \vdash n + 4$
(equivalently $(n - 2, 2) \vdash n$ for $n \ge 4$) and the $\mathfrak{S}(V)$-representation theory
of the edge permutation space $R[\mathrm{EdgePair}(V)]$ on unordered pairs of distinct vertices:
star vectors, the vertex-degree map, the zero-degree edge submodule $W_V(R)$, the direct-sum
splitting $K[\mathrm{EdgePair}(V)] = \mathrm{starSpan}_K(V) \oplus W_V(K)$ with sharpness
counterexamples in positive characteristic, dimension formula
$\dim_K W_V(K) = \lvert V \rvert (\lvert V \rvert - 3) / 2$, and base-change freeness over any
commutative $\mathbb{Q}$-algebra.

## Main declarations

* `Nat.Partition.twoSecondRow`, `Nat.Partition.twoSecondRowOfLe`: the two-row partitions
  $(n + 2, 2) \vdash n + 4$ and $(n - 2, 2) \vdash n$ ($n \ge 4$), with row- and column-length
  evaluations (`Nat.Partition.rowLen_ofPartition_twoSecondRow_zero`,
  `Nat.Partition.colLen_ofPartition_twoSecondRow_of_two_le`, etc.).
* `Equiv.Perm.EdgePair`, `Equiv.Perm.EdgePair.mk`, `Equiv.Perm.card_edgePair`: unordered pairs of
  distinct elements of $V$ with their natural $\mathfrak{S}(V)$-action and cardinality
  $\binom{\lvert V \rvert}{2}$.
* `Equiv.Perm.starVector`, `Equiv.Perm.completeGraphVector`, `Equiv.Perm.starSpanSubmodule`,
  `Equiv.Perm.starSpanSubrepresentation`, `Equiv.Perm.zeroDegreeEdgeSubmodule`,
  `Equiv.Perm.zeroDegreeEdgeSubrepresentation`, `Equiv.Perm.vertexDegreeMap`: star vectors,
  the star-span subrepresentation, and the zero-degree edge subrepresentation $W_V(R)$.
* `Equiv.Perm.linearIndependent_starVector`, `Equiv.Perm.isCompl_starSpan_zeroDegreeEdgeSubmodule`,
  `Equiv.Perm.finrank_zeroDegreeEdgeSubmodule`,
  `Equiv.Perm.zeroDegreeEdgeSubmodule_eq_bot_of_card_le_two`,
  `Equiv.Perm.zeroDegreeEdgeSubmodule_eq_bot_of_card_eq_three`,
  `Equiv.Perm.isBaseChange_zeroDegreeEdgeScalarMap`, `Equiv.Perm.zeroDegreeEdgeBasis`:
  linear independence of star vectors, direct-sum splitting
  $K[\mathrm{EdgePair}(V)] = \mathrm{starSpan}_K(V) \oplus W_V(K)$, dimension formula
  $\dim_K W_V(K) = \lvert V \rvert (\lvert V \rvert - 3) / 2$, sharpness counterexamples in
  characteristics $2$ and $3$, and rational-algebra base-change bases.
-/

@[expose] public section

/-! ### 1. Two-row partitions `(n + 2, 2)` and `(n - 2, 2)` -/

namespace Nat.Partition

/-- The two-row partition $(n + 2, 2) \vdash n + 4$. -/
def twoSecondRow (n : ℕ) : (n + 4).Partition :=
  Nat.Partition.ofSums (n + 4) {n + 2, 2} (by simp)

/-- The two-row partition $(n - 2, 2) \vdash n$ for $4 \le n$. -/
def twoSecondRowOfLe (n : ℕ) (hn : 4 ≤ n) : n.Partition :=
  Nat.Partition.ofSums n {n - 2, 2} (by simp; omega)

/-- The multiset of parts of `twoSecondRow n` is `{n + 2, 2}`. -/
@[simp]
theorem twoSecondRow_parts (n : ℕ) : (twoSecondRow n).parts = {n + 2, 2} := by
  simp [twoSecondRow, Multiset.filter_eq_self]

/-- The multiset of parts of `twoSecondRowOfLe n hn` is `{n - 2, 2}`. -/
@[simp]
theorem twoSecondRowOfLe_parts (n : ℕ) (hn : 4 ≤ n) :
    (twoSecondRowOfLe n hn).parts = {n - 2, 2} := by
  simp only [twoSecondRowOfLe, Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
  intro x hx
  rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> omega

/-- Identification of `twoSecondRowOfLe n hn` with `twoSecondRow (n - 4)` via `Equiv.cast`. -/
theorem twoSecondRowOfLe_eq_cast_twoSecondRow (n : ℕ) (hn : 4 ≤ n) :
    twoSecondRowOfLe n hn = Equiv.cast (congrArg Nat.Partition (by omega : n - 4 + 4 = n))
      (twoSecondRow (n - 4)) := by
  apply Nat.Partition.ext
  rw [TauCeti.parts_equivCast (by omega), twoSecondRowOfLe_parts, twoSecondRow_parts,
    show n - 2 = n - 4 + 2 by omega]

/-- The decreasingly sorted parts of `twoSecondRow n` are `[n + 2, 2]`. -/
theorem sort_parts_twoSecondRow (n : ℕ) :
    (twoSecondRow n).parts.sort (· ≥ ·) = [n + 2, 2] := by
  rw [twoSecondRow_parts, Multiset.insert_eq_cons,
    Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]

/-- Row `0` of `YoungDiagram.ofPartition (twoSecondRow n)` has length `n + 2`. -/
theorem rowLen_ofPartition_twoSecondRow_zero (n : ℕ) :
    (YoungDiagram.ofPartition (twoSecondRow n)).rowLen 0 = n + 2 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_twoSecondRow]
  rfl

/-- Row `1` of `YoungDiagram.ofPartition (twoSecondRow n)` has length `2`. -/
theorem rowLen_ofPartition_twoSecondRow_one (n : ℕ) :
    (YoungDiagram.ofPartition (twoSecondRow n)).rowLen 1 = 2 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_twoSecondRow]
  rfl

/-- Row `2` of `YoungDiagram.ofPartition (twoSecondRow n)` has length `0`. -/
theorem rowLen_ofPartition_twoSecondRow_two (n : ℕ) :
    (YoungDiagram.ofPartition (twoSecondRow n)).rowLen 2 = 0 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_twoSecondRow]
  rfl

/-- Column `0` of `YoungDiagram.ofPartition (twoSecondRow n)` has length `2`. -/
theorem colLen_ofPartition_twoSecondRow_zero (n : ℕ) :
    (YoungDiagram.ofPartition (twoSecondRow n)).colLen 0 = 2 := by
  rw [YoungDiagram.colLen_ofPartition, twoSecondRow_parts, Multiset.insert_eq_cons,
    Multiset.filter_cons, Multiset.filter_singleton]
  split_ifs <;> simp <;> omega

/-- Column `1` of `YoungDiagram.ofPartition (twoSecondRow n)` has length `2`. -/
theorem colLen_ofPartition_twoSecondRow_one (n : ℕ) :
    (YoungDiagram.ofPartition (twoSecondRow n)).colLen 1 = 2 := by
  rw [YoungDiagram.colLen_ofPartition, twoSecondRow_parts, Multiset.insert_eq_cons,
    Multiset.filter_cons, Multiset.filter_singleton]
  split_ifs <;> simp <;> omega

/-- For `2 ≤ c`, column `c` of `YoungDiagram.ofPartition (twoSecondRow n)` has length `1` if
`c < n + 2` and `0` if `n + 2 ≤ c`. -/
theorem colLen_ofPartition_twoSecondRow_of_two_le (n c : ℕ) (hc : 2 ≤ c) :
    (YoungDiagram.ofPartition (twoSecondRow n)).colLen c = if c < n + 2 then 1 else 0 := by
  rw [YoungDiagram.colLen_ofPartition, twoSecondRow_parts, Multiset.insert_eq_cons,
    Multiset.filter_cons, Multiset.filter_singleton]
  split_ifs <;> simp <;> omega

end Nat.Partition

/-! ### 2. Unordered distinct pairs and zero-degree edge space -/

namespace Equiv.Perm

/-- Unordered pair of distinct elements of `V`, modeled as an off-diagonal element of `Sym2 V`. -/
@[ext]
structure EdgePair (V : Type*) : Type _ where
  ofSym2 ::
  /-- Underlying unordered pair in `Sym2 V`. -/
  val : Sym2 V
  /-- Proof that the unordered pair is off-diagonal (distinct endpoints). -/
  not_isDiag : ¬val.IsDiag

instance EdgePair.instCoeOut (V : Type*) : CoeOut (EdgePair V) (Sym2 V) :=
  ⟨EdgePair.val⟩

/-- Equivalence between `EdgePair V` and `{e : Sym2 V // ¬e.IsDiag}`. -/
def EdgePair.equivSubtype (V : Type*) : EdgePair V ≃ {e : Sym2 V // ¬e.IsDiag} where
  toFun e := ⟨e.val, e.not_isDiag⟩
  invFun e := ⟨e.1, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance EdgePair.instDecidableEq (V : Type*) [DecidableEq V] : DecidableEq (EdgePair V) :=
  fun e₁ e₂ ↦ decidable_of_iff (e₁.val = e₂.val) EdgePair.ext_iff.symm

instance EdgePair.instFinite (V : Type*) [Finite V] : Finite (EdgePair V) :=
  Finite.of_equiv _ (EdgePair.equivSubtype V).symm

instance EdgePair.instFintype (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype (EdgePair V) :=
  Fintype.ofEquiv _ (EdgePair.equivSubtype V).symm

/-- Construct an `EdgePair V` from two distinct elements `a ≠ b`. -/
def EdgePair.mk {V : Type*} {a b : V} (hab : a ≠ b) : EdgePair V :=
  ⟨s(a, b), by simpa using hab⟩

/-- Underlying unordered pair of `EdgePair.mk hab`. -/
@[simp, grind =]
theorem EdgePair.coe_mk {V : Type*} {a b : V} (hab : a ≠ b) :
    ((EdgePair.mk hab : EdgePair V) : Sym2 V) = s(a, b) :=
  rfl

/-- Swapping the endpoints of `EdgePair.mk` produces the same `EdgePair`. -/
theorem EdgePair.mk_swap {V : Type*} {a b : V} (hab : a ≠ b) :
    EdgePair.mk hab.symm = EdgePair.mk hab :=
  EdgePair.ext Sym2.eq_swap

/-- Two `EdgePair.mk` values are equal if and only if their endpoints match in either order. -/
theorem EdgePair.mk_eq_mk_iff {V : Type*} {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d) :
    EdgePair.mk hab = EdgePair.mk hcd ↔ a = c ∧ b = d ∨ a = d ∧ b = c := by
  simp [EdgePair.ext_iff, EdgePair.mk]

/-- Every `EdgePair V` is of the form `EdgePair.mk hab` for some `a ≠ b`. -/
@[elab_as_elim]
theorem EdgePair.inductionOn {V : Type*} {P : EdgePair V → Prop}
    (h : ∀ {a b : V} (hab : a ≠ b), P (EdgePair.mk hab)) (e : EdgePair V) : P e := by
  rcases e with ⟨⟨a, b⟩, hz⟩
  exact h (by simpa using hz)

/-- Number of unordered distinct vertex pairs in a finite type `V`. -/
theorem card_edgePair (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (EdgePair V) = (Fintype.card V).choose 2 := by
  rw [Fintype.card_congr (EdgePair.equivSubtype V)]
  exact Sym2.card_subtype_not_diag

/-- Natural action of `Equiv.Perm V` on `EdgePair V` via `Sym2.map`. -/
instance instMulActionEdgePair (V : Type*) : MulAction (Equiv.Perm V) (EdgePair V) where
  smul σ e := ⟨(e : Sym2 V).map σ, (Sym2.isDiag_map σ.injective).not.mpr e.not_isDiag⟩
  one_smul e := EdgePair.ext (by
    change (e : Sym2 V).map (1 : Equiv.Perm V) = (e : Sym2 V)
    rw [Equiv.Perm.coe_one]
    exact congrFun Sym2.map_id (e : Sym2 V))
  mul_smul σ τ e := EdgePair.ext (by
    change (e : Sym2 V).map (σ * τ) = ((e : Sym2 V).map τ).map σ
    rw [Equiv.Perm.coe_mul, Sym2.map_map])

/-- Underlying `Sym2 V` of `σ • e`. -/
@[simp, grind =]
theorem coe_smul_edgePair {V : Type*} (σ : Equiv.Perm V) (e : EdgePair V) :
    ((σ • e : EdgePair V) : Sym2 V) = (e : Sym2 V).map σ :=
  rfl

/-- Action of `σ` on `EdgePair.mk hab`. -/
@[simp, grind =]
theorem smul_edgePair_mk {V : Type*} (σ : Equiv.Perm V) {a b : V} (hab : a ≠ b) :
    σ • EdgePair.mk hab = EdgePair.mk (σ.injective.ne hab) :=
  rfl

/-- Membership of `v` in `(σ • e : Sym2 V)`. -/
theorem mem_coe_smul_edgePair_iff {V : Type*} (σ : Equiv.Perm V) (e : EdgePair V) (v : V) :
    v ∈ ((σ • e : EdgePair V) : Sym2 V) ↔ σ⁻¹ v ∈ (e : Sym2 V) := by
  rw [coe_smul_edgePair, Sym2.mem_map]
  exact ⟨fun ⟨x, hx, hxv⟩ ↦ by simpa [← hxv] using hx,
    fun hx ↦ ⟨σ⁻¹ v, hx, by simp⟩⟩

/-- Star vector attached to a vertex `v : V` in `MonoidAlgebra R (EdgePair V)`: the sum of
all edge basis vectors incident to `v`. -/
noncomputable def starVector (R : Type*) [Semiring R] {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) : MonoidAlgebra R (EdgePair V) :=
  ∑ e : EdgePair V, if v ∈ (e : Sym2 V) then MonoidAlgebra.single e 1 else 0

/-- Definitional equation for `starVector`. -/
theorem starVector_def (R : Type*) [Semiring R] {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) :
    starVector R v =
      ∑ e : EdgePair V, if v ∈ (e : Sym2 V) then MonoidAlgebra.single e 1 else 0 :=
  (rfl)

/-- Coefficient of `e` in `starVector R v`. -/
@[simp, grind =]
theorem coeff_starVector (R : Type*) [Semiring R] {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) (e : EdgePair V) :
    (starVector R v).coeff e = if v ∈ (e : Sym2 V) then 1 else 0 := by
  rw [starVector_def, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single e]
  · split_ifs <;> simp
  · intro e' _ he'
    split_ifs <;> simp [MonoidAlgebra.coeff_single, he']
  · intro h
    exact absurd (Finset.mem_univ e) h

/-- Permutation action on `starVector R v`. -/
@[simp]
theorem ofMulAction_starVector (R : Type*) [Semiring R] {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) (v : V) :
    Representation.ofMulAction R (Equiv.Perm V) (EdgePair V) σ (starVector R v) =
      starVector R (σ v) := by
  ext e
  rw [Representation.coeff_ofMulAction, coeff_starVector, coeff_starVector]
  have hmem : v ∈ ((σ⁻¹ • e : EdgePair V) : Sym2 V) ↔ σ v ∈ (e : Sym2 V) := by
    rw [mem_coe_smul_edgePair_iff, inv_inv]
  by_cases h : σ v ∈ (e : Sym2 V)
  · rw [ite_eq_left (hmem.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hv ↦ h (hmem.mp hv)), ite_eq_right h]

/-- Complete-graph vector in `MonoidAlgebra R (EdgePair V)`: the sum of all edge basis
vectors. -/
noncomputable def completeGraphVector (R : Type*) [Semiring R] (V : Type*)
    [Fintype V] [DecidableEq V] : MonoidAlgebra R (EdgePair V) :=
  ∑ e : EdgePair V, MonoidAlgebra.single e 1

/-- Definitional equation for `completeGraphVector`. -/
theorem completeGraphVector_def (R : Type*) [Semiring R] (V : Type*) [Fintype V] [DecidableEq V] :
    completeGraphVector R V = ∑ e : EdgePair V, MonoidAlgebra.single e 1 :=
  (rfl)

/-- Coefficient of `e` in `completeGraphVector R V` is `1`. -/
@[simp, grind =]
theorem coeff_completeGraphVector (R : Type*) [Semiring R] (V : Type*)
    [Fintype V] [DecidableEq V] (e : EdgePair V) :
    (completeGraphVector R V).coeff e = 1 := by
  rw [completeGraphVector_def, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single e]
  · simp
  · intro e' _ he'
    simp [MonoidAlgebra.coeff_single, he']
  · intro h
    exact absurd (Finset.mem_univ e) h

/-- Summing `starVector R v` over all vertices `v : V` yields `2 • completeGraphVector R V`. -/
theorem sum_starVector_eq_two_smul_completeGraphVector (R : Type*) [Semiring R] (V : Type*)
    [Fintype V] [DecidableEq V] :
    ∑ v : V, starVector R v = (2 : R) • completeGraphVector R V := by
  ext e
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, coeff_completeGraphVector, smul_eq_mul, mul_one]
  simp_rw [coeff_starVector, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter fun v : V ↦ v ∈ (e : Sym2 V)).card = 2 := by
    rw [← Sym2.card_toFinset_of_not_isDiag e.val e.not_isDiag]
    congr 1
    ext v
    simp
  rw [hcard, Nat.cast_two]

/-- Submodule of `MonoidAlgebra R (EdgePair V)` spanned by the star vectors `starVector R v`. -/
noncomputable def starSpanSubmodule (R : Type*) [Semiring R] (V : Type*)
    [Fintype V] [DecidableEq V] : Submodule R (MonoidAlgebra R (EdgePair V)) :=
  Submodule.span R (Set.range (starVector R (V := V)))

/-- Definitional equation for `starSpanSubmodule`. -/
theorem starSpanSubmodule_def (R : Type*) [Semiring R] (V : Type*)
    [Fintype V] [DecidableEq V] :
    starSpanSubmodule R V = Submodule.span R (Set.range (starVector R (V := V))) :=
  (rfl)

/-- Every `starVector R v` belongs to `starSpanSubmodule R V`. -/
@[simp]
theorem starVector_mem_starSpanSubmodule (R : Type*) [Semiring R] {V : Type*}
    [Fintype V] [DecidableEq V] (v : V) :
    starVector R v ∈ starSpanSubmodule R V :=
  Submodule.subset_span ⟨v, rfl⟩

/-- `completeGraphVector R V` belongs to `starSpanSubmodule K V` over any field with
`(2 : K) ≠ 0`. -/
theorem completeGraphVector_mem_starSpanSubmodule (K : Type*) [Field K] (V : Type*)
    [Fintype V] [DecidableEq V] (h2 : (2 : K) ≠ 0) :
    completeGraphVector K V ∈ starSpanSubmodule K V := by
  have hsum : (∑ v : V, starVector K v) ∈ starSpanSubmodule K V :=
    Submodule.sum_mem _ fun v _ ↦ starVector_mem_starSpanSubmodule K v
  have h := Submodule.smul_mem (starSpanSubmodule K V) (2 : K)⁻¹ hsum
  rw [sum_starVector_eq_two_smul_completeGraphVector, smul_smul, inv_mul_cancel₀ h2, one_smul] at h
  exact h

/-- The star-span subrepresentation of `MonoidAlgebra R (EdgePair V)`. -/
noncomputable def starSpanSubrepresentation (R : Type*) [Semiring R] (V : Type*)
    [Fintype V] [DecidableEq V] :
    Subrepresentation (Representation.ofMulAction R (Equiv.Perm V) (EdgePair V)) where
  toSubmodule := starSpanSubmodule R V
  apply_mem_toSubmodule σ _ hv := by
    have h : starSpanSubmodule R V ≤
        (starSpanSubmodule R V).comap
          (Representation.ofMulAction R (Equiv.Perm V) (EdgePair V) σ) := by
      rw [starSpanSubmodule_def, Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, ofMulAction_starVector]
      exact starVector_mem_starSpanSubmodule R (σ v)
    exact h hv

/-- Zero-degree edge submodule $W_V(R) \le R[\mathrm{EdgePair}(V)]$, consisting of formal
combinations of distinct vertex pairs whose incident edge coefficients sum to zero at every
vertex. -/
noncomputable def zeroDegreeEdgeSubmodule (R : Type*) [Semiring R] (V : Type*)
    [Fintype V] [DecidableEq V] : Submodule R (MonoidAlgebra R (EdgePair V)) where
  carrier := {z : MonoidAlgebra R (EdgePair V) |
    ∀ v : V, ∑ e : EdgePair V, (if v ∈ (e : Sym2 V) then z.coeff e else 0) = 0}
  zero_mem' v := by simp
  add_mem' {x y} hx hy v := by
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply]
    have hsplit : (∑ e : EdgePair V, if v ∈ (e : Sym2 V) then x.coeff e + y.coeff e else 0) =
        (∑ e : EdgePair V, if v ∈ (e : Sym2 V) then x.coeff e else 0) +
          (∑ e : EdgePair V, if v ∈ (e : Sym2 V) then y.coeff e else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
    rw [hsplit, hx v, hy v, add_zero]
  smul_mem' c {z} hz v := by
    simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    have hmul : (∑ e : EdgePair V, if v ∈ (e : Sym2 V) then c * z.coeff e else 0) =
        c * (∑ e : EdgePair V, if v ∈ (e : Sym2 V) then z.coeff e else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
    rw [hmul, hz v, mul_zero]

/-- Membership characterization for `zeroDegreeEdgeSubmodule`. -/
@[grind =]
theorem mem_zeroDegreeEdgeSubmodule_iff (R : Type*) [Semiring R] {V : Type*}
    [Fintype V] [DecidableEq V] {z : MonoidAlgebra R (EdgePair V)} :
    z ∈ zeroDegreeEdgeSubmodule R V ↔
      ∀ v : V, ∑ e : EdgePair V, (if v ∈ (e : Sym2 V) then z.coeff e else 0) = 0 :=
  Iff.rfl

/-- Zero-degree edge subrepresentation $W_V(R)$ of $\mathfrak{S}(V)$ on
$R[\mathrm{EdgePair}(V)]$. -/
noncomputable def zeroDegreeEdgeSubrepresentation (R : Type*) [Semiring R] (V : Type*)
    [Fintype V] [DecidableEq V] :
    Subrepresentation (Representation.ofMulAction R (Equiv.Perm V) (EdgePair V)) where
  toSubmodule := zeroDegreeEdgeSubmodule R V
  apply_mem_toSubmodule σ z hz := by
    rw [mem_zeroDegreeEdgeSubmodule_iff] at hz ⊢
    intro v
    have hcoeff : ∀ e : EdgePair V,
        (Representation.ofMulAction R (Equiv.Perm V) (EdgePair V) σ z).coeff e =
          z.coeff (σ⁻¹ • e) :=
      fun e ↦ Representation.coeff_ofMulAction σ z e
    simp_rw [hcoeff]
    have hsum : (∑ e : EdgePair V, if v ∈ (e : Sym2 V) then z.coeff (σ⁻¹ • e) else 0) =
        ∑ e : EdgePair V, if σ⁻¹ v ∈ ((σ⁻¹ • e : EdgePair V) : Sym2 V) then
          z.coeff (σ⁻¹ • e) else 0 :=
      Finset.sum_congr rfl fun e _ ↦ by
        simp only [mem_coe_smul_edgePair_iff, inv_inv, ← Equiv.Perm.mul_apply,
          mul_inv_cancel, Equiv.Perm.one_apply]
    rw [hsum]
    exact (Equiv.sum_comp (MulAction.toPerm σ⁻¹)
      (fun e : EdgePair V ↦ if σ⁻¹ v ∈ (e : Sym2 V) then z.coeff e else 0)).trans (hz (σ⁻¹ v))

/-- Vertex-degree linear map $R[\mathrm{EdgePair}(V)] \to (V \to R)$ sending $z$ to the function
$v \mapsto \sum_{e \ni v} z_e$. Its kernel is `zeroDegreeEdgeSubmodule R V`. -/
noncomputable def vertexDegreeMap (R : Type*) [Semiring R] (V : Type*)
    [Fintype V] [DecidableEq V] :
    MonoidAlgebra R (EdgePair V) →ₗ[R] (V → R) where
  toFun z v := ∑ e : EdgePair V, if v ∈ (e : Sym2 V) then z.coeff e else 0
  map_add' x y := funext fun v ↦ by
    simp only [Pi.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
  map_smul' c z := funext fun v ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_smul,
      Finsupp.smul_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp

/-- Definitional evaluation of `vertexDegreeMap R V`. -/
theorem vertexDegreeMap_apply (R : Type*) [Semiring R] {V : Type*}
    [Fintype V] [DecidableEq V] (z : MonoidAlgebra R (EdgePair V)) (v : V) :
    vertexDegreeMap R V z v =
      ∑ e : EdgePair V, if v ∈ (e : Sym2 V) then z.coeff e else 0 :=
  rfl

/-- The kernel of `vertexDegreeMap R V` is `zeroDegreeEdgeSubmodule R V`. -/
theorem ker_vertexDegreeMap (R : Type*) [Semiring R] (V : Type*)
    [Fintype V] [DecidableEq V] :
    LinearMap.ker (vertexDegreeMap R V) = zeroDegreeEdgeSubmodule R V := by
  ext z
  simp [LinearMap.mem_ker, funext_iff, vertexDegreeMap_apply,
    mem_zeroDegreeEdgeSubmodule_iff]

/-- Evaluation of `vertexDegreeMap R V` on a single edge basis vector `MonoidAlgebra.single e r`. -/
@[simp]
theorem vertexDegreeMap_single (R : Type*) [Semiring R] {V : Type*}
    [Fintype V] [DecidableEq V] (e : EdgePair V) (r : R) (v : V) :
    vertexDegreeMap R V (MonoidAlgebra.single e r) v = if v ∈ (e : Sym2 V) then r else 0 := by
  rw [vertexDegreeMap_apply, Finset.sum_eq_single e]
  · simp
  · intro e' _ he'
    simp [MonoidAlgebra.coeff_single, he']
  · intro h
    exact absurd (Finset.mem_univ e) h

/-- Evaluation of `vertexDegreeMap R V` on `MonoidAlgebra.single (EdgePair.mk hab) r`. -/
theorem vertexDegreeMap_single_mk (R : Type*) [Semiring R] {V : Type*}
    [Fintype V] [DecidableEq V] {a b : V} (hab : a ≠ b) (r : R) (v : V) :
    vertexDegreeMap R V (MonoidAlgebra.single (EdgePair.mk hab) r) v =
      (if v = a then r else 0) + (if v = b then r else 0) := by
  rw [vertexDegreeMap_single]
  by_cases hva : v = a <;> by_cases hvb : v = b
  · exact absurd (hva.symm.trans hvb) hab
  · subst hva
    simp [hvb]
  · subst hvb
    simp [hva]
  · have hnot : v ∉ ((EdgePair.mk hab : EdgePair V) : Sym2 V) := by
      simp [EdgePair.coe_mk, hva, hvb]
    rw [ite_eq_right hnot, ite_eq_right hva, ite_eq_right hvb, add_zero]

/-- Bijection between edges incident to `w` and vertices `u ≠ w`. -/
private noncomputable def edgePairContainingEquiv {V : Type*} (w : V) :
    {e : EdgePair V // w ∈ (e : Sym2 V)} ≃ {u : V // u ≠ w} where
  toFun e := ⟨Sym2.Mem.other e.2, Sym2.other_ne e.1.not_isDiag e.2⟩
  invFun u := ⟨EdgePair.mk u.2.symm, by simp⟩
  left_inv e := Subtype.ext (EdgePair.ext (Sym2.other_spec e.2))
  right_inv u := Subtype.ext (by
    have h := Sym2.other_spec (by simp : w ∈ (EdgePair.mk u.2.symm : Sym2 V))
    simp only [EdgePair.coe_mk, Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h.symm u.2)

/-- Evaluation of `vertexDegreeMap R V` on `starVector R w`. -/
@[simp]
theorem vertexDegreeMap_starVector (R : Type*) [Semiring R] {V : Type*}
    [Fintype V] [DecidableEq V] (w v : V) :
    vertexDegreeMap R V (starVector R w) v =
      if v = w then ((Fintype.card V - 1 : ℕ) : R) else 1 := by
  rw [vertexDegreeMap_apply]
  simp_rw [coeff_starVector]
  by_cases hvw : v = w
  · subst hvw
    rw [ite_eq_left rfl]
    have hsum : (∑ e : EdgePair V, if v ∈ (e : Sym2 V) then
          (if v ∈ (e : Sym2 V) then (1 : R) else 0) else 0) =
        ∑ _ : {e : EdgePair V // v ∈ (e : Sym2 V)}, (1 : R) := by
      have hite : ∀ e : EdgePair V,
          (if v ∈ (e : Sym2 V) then (if v ∈ (e : Sym2 V) then (1 : R) else 0) else 0) =
            if v ∈ (e : Sym2 V) then (1 : R) else 0 := fun e ↦ by
        split_ifs <;> rfl
      simp_rw [hite, ← Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter fun e : EdgePair V ↦ v ∈ (e : Sym2 V))
        (fun _ ↦ by simp) (fun _ ↦ (1 : R))
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_congr (edgePairContainingEquiv v),
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hvw]
    let e₀ : EdgePair V := EdgePair.mk hvw
    rw [Finset.sum_eq_single e₀]
    · simp [e₀]
    · intro e _ he
      by_cases hv : v ∈ (e : Sym2 V)
      · rw [ite_eq_left hv]
        by_cases hw : w ∈ (e : Sym2 V)
        · exfalso
          apply he
          induction e using EdgePair.inductionOn with
          | h _ =>
            rw [EdgePair.coe_mk, Sym2.mem_iff] at hv hw
            rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
            · exact absurd rfl hvw
            · rfl
            · exact EdgePair.ext Sym2.eq_swap
            · exact absurd rfl hvw
        · rw [ite_eq_right hw]
      · rw [ite_eq_right hv]
    · intro h
      exact absurd (Finset.mem_univ e₀) h

/-- Summing `vertexDegreeMap R V z v` over all vertices `v : V` yields `2 * ∑ e, z.coeff e`. -/
theorem sum_vertexDegreeMap (R : Type*) [Semiring R] {V : Type*}
    [Fintype V] [DecidableEq V] (z : MonoidAlgebra R (EdgePair V)) :
    ∑ v : V, vertexDegreeMap R V z v = (2 : R) * ∑ e : EdgePair V, z.coeff e := by
  simp_rw [vertexDegreeMap_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hsum : (∑ v : V, if v ∈ (e : Sym2 V) then z.coeff e else 0) =
      (Finset.univ.filter fun v : V ↦ v ∈ (e : Sym2 V)).card • z.coeff e := by
    rw [← Finset.sum_filter, Finset.sum_const]
  have hcard : (Finset.univ.filter fun v : V ↦ v ∈ (e : Sym2 V)).card = 2 := by
    rw [← Sym2.card_toFinset_of_not_isDiag e.val e.not_isDiag]
    congr 1
    ext v
    simp
  rw [hsum, hcard, nsmul_eq_mul, Nat.cast_two]

/-- Existence of three pairwise distinct elements when `3 ≤ Fintype.card V`. -/
private lemma exists_three_distinct {V : Type*} [Fintype V]
    (hV : 3 ≤ Fintype.card V) (u : V) :
    ∃ v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  classical
  have h1 : 0 < (Finset.univ.erase u).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp h1
  rw [Finset.mem_erase] at hv
  have h2 : 0 < ((Finset.univ.erase u).erase v).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr hv),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp h2
  rw [Finset.mem_erase, Finset.mem_erase] at hw
  exact ⟨v, w, hv.1.symm, hw.2.1.symm, hw.1.symm⟩

/-- Over any commutative ring `R` in which `2` is a unit, the star vectors are linearly
independent whenever `3 ≤ Fintype.card V`. -/
theorem linearIndependent_starVector_of_isUnit (R : Type*) [CommRing R] (V : Type*)
    [Fintype V] [DecidableEq V] (h2 : IsUnit (2 : R)) (hV : 3 ≤ Fintype.card V) :
    LinearIndependent R (starVector R (V := V)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc u
  obtain ⟨v, w, huv, huw, hvw⟩ := exists_three_distinct hV u
  have hcoeff : ∀ {x y : V} (hxy : x ≠ y), c x + c y = 0 := by
    intro x y hxy
    have h0 := congrArg (fun z : MonoidAlgebra R (EdgePair V) ↦ z.coeff (EdgePair.mk hxy)) hc
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at h0
    have hsum : (∑ z : V, (c z • starVector R z).coeff (EdgePair.mk hxy)) = c x + c y := by
      have hterm : ∀ z : V, (c z • starVector R z).coeff (EdgePair.mk hxy) =
          (if z = x then c x else 0) + (if z = y then c y else 0) := by
        intro z
        rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_starVector, smul_eq_mul]
        by_cases hzx : z = x <;> by_cases hzy : z = y
        · exact absurd (hzx.symm.trans hzy) hxy
        · subst hzx
          simp [hzy]
        · subst hzy
          simp [hzx]
        · have hnot : z ∉ ((EdgePair.mk hxy : EdgePair V) : Sym2 V) := by
            simp [EdgePair.coe_mk, hzx, hzy]
          rw [ite_eq_right hnot, mul_zero, ite_eq_right hzx, ite_eq_right hzy, add_zero]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact hsum.symm.trans h0
  have h1 := hcoeff huv
  have h2' := hcoeff huw
  have h3 := hcoeff hvw
  have hmul : (2 : R) * c u = 0 := by
    calc
      (2 : R) * c u = (c u + c v) + (c u + c w) - (c v + c w) := by ring
      _ = 0 + 0 - 0 := by rw [h1, h2', h3]
      _ = 0 := by ring
  exact h2.mul_right_eq_zero.mp hmul

/-- Over any field `K` with `(2 : K) ≠ 0`, the star vectors are linearly independent whenever
`3 ≤ Fintype.card V`. -/
theorem linearIndependent_starVector (K : Type*) [Field K] (V : Type*)
    [Fintype V] [DecidableEq V] (h2 : (2 : K) ≠ 0) (hV : 3 ≤ Fintype.card V) :
    LinearIndependent K (starVector K (V := V)) :=
  linearIndependent_starVector_of_isUnit K V (Ne.isUnit h2) hV

section Splitting

variable (R : Type*) [CommRing R] (V : Type*) [Fintype V] [DecidableEq V]

/-- Explicit projection onto `starSpanSubmodule R V` when `3 ≤ Fintype.card V` and
`Fintype.card V - 1` and `Fintype.card V - 2` are units in `R`. -/
private noncomputable def starProjMap
    (hn1 : IsUnit ((Fintype.card V - 1 : ℕ) : R))
    (hn2 : IsUnit ((Fintype.card V - 2 : ℕ) : R)) :
    MonoidAlgebra R (EdgePair V) →ₗ[R] starSpanSubmodule R V where
  toFun z :=
    let S : R := ((hn1.unit⁻¹ : Rˣ) : R) * ∑ e : EdgePair V, z.coeff e
    ∑ v : V, (((hn2.unit⁻¹ : Rˣ) : R) * (vertexDegreeMap R V z v - S)) •
      ⟨starVector R v, starVector_mem_starSpanSubmodule R v⟩
  map_add' x y := by
    apply Subtype.ext
    rw [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_sum, Submodule.coe_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [SetLike.val_smul, SetLike.val_smul, SetLike.val_smul, ← add_smul]
    congr 1
    simp only [map_add, Pi.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finset.sum_add_distrib]
    ring
  map_smul' a z := by
    apply Subtype.ext
    rw [SetLike.val_smul, Submodule.coe_sum, Submodule.coe_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [SetLike.val_smul, SetLike.val_smul, smul_smul]
    congr 1
    simp only [RingHom.id_apply, map_smul, Pi.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, ← Finset.mul_sum]
    ring

private theorem coe_starProjMap_apply
    (hn1 : IsUnit ((Fintype.card V - 1 : ℕ) : R))
    (hn2 : IsUnit ((Fintype.card V - 2 : ℕ) : R))
    (z : MonoidAlgebra R (EdgePair V)) :
    (starProjMap R V hn1 hn2 z : MonoidAlgebra R (EdgePair V)) =
      ∑ v : V, (((hn2.unit⁻¹ : Rˣ) : R) *
        (vertexDegreeMap R V z v - ((hn1.unit⁻¹ : Rˣ) : R) * ∑ e : EdgePair V, z.coeff e)) •
        starVector R v := by
  simp [starProjMap]

private theorem sum_coeff_starVector (w : V) :
    ∑ e : EdgePair V, (starVector R w).coeff e = ((Fintype.card V - 1 : ℕ) : R) := by
  simp_rw [coeff_starVector]
  have hsum : (∑ e : EdgePair V, if w ∈ (e : Sym2 V) then (1 : R) else 0) =
      ∑ _ : {e : EdgePair V // w ∈ (e : Sym2 V)}, (1 : R) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (Finset.univ.filter fun e : EdgePair V ↦ w ∈ (e : Sym2 V))
      (fun _ ↦ by simp) (fun _ ↦ (1 : R))
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_congr (edgePairContainingEquiv w),
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, nsmul_eq_mul, mul_one]

private theorem starProjMap_starVector
    (hn1 : IsUnit ((Fintype.card V - 1 : ℕ) : R))
    (hn2 : IsUnit ((Fintype.card V - 2 : ℕ) : R))
    (hV : 3 ≤ Fintype.card V) (w : V) :
    (starProjMap R V hn1 hn2 (starVector R w) : MonoidAlgebra R (EdgePair V)) =
      starVector R w := by
  rw [coe_starProjMap_apply, sum_coeff_starVector]
  have hS : ((hn1.unit⁻¹ : Rˣ) : R) * ((Fintype.card V - 1 : ℕ) : R) = 1 :=
    hn1.val_inv_mul
  rw [hS]
  have hcast : ((Fintype.card V - 1 : ℕ) : R) - 1 = ((Fintype.card V - 2 : ℕ) : R) := by
    have h1 : Fintype.card V - 1 = (Fintype.card V - 2) + 1 := by omega
    rw [h1, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [Finset.sum_eq_single w]
  · rw [vertexDegreeMap_starVector, ite_eq_left rfl, hcast, hn2.val_inv_mul, one_smul]
  · intro v _ hvw
    rw [vertexDegreeMap_starVector, ite_eq_right hvw, sub_self, mul_zero, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ w) h

private theorem coe_starProjMap_of_mem_starSpan
    (hn1 : IsUnit ((Fintype.card V - 1 : ℕ) : R))
    (hn2 : IsUnit ((Fintype.card V - 2 : ℕ) : R))
    (hV : 3 ≤ Fintype.card V) {z : MonoidAlgebra R (EdgePair V)}
    (hz : z ∈ starSpanSubmodule R V) :
    (starProjMap R V hn1 hn2 z : MonoidAlgebra R (EdgePair V)) = z := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    exact starProjMap_starVector R V hn1 hn2 hV w
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, Submodule.coe_add, hx, hy]
  | smul a x _ hx =>
    rw [map_smul, SetLike.val_smul, hx]

private theorem sub_coe_starProjMap_mem_zeroDegree
    (hn1 : IsUnit ((Fintype.card V - 1 : ℕ) : R))
    (hn2 : IsUnit ((Fintype.card V - 2 : ℕ) : R))
    (hV : 3 ≤ Fintype.card V) (z : MonoidAlgebra R (EdgePair V)) :
    z - (starProjMap R V hn1 hn2 z : MonoidAlgebra R (EdgePair V)) ∈
      zeroDegreeEdgeSubmodule R V := by
  rw [← ker_vertexDegreeMap, LinearMap.mem_ker, map_sub, sub_eq_zero]
  let S : R := ((hn1.unit⁻¹ : Rˣ) : R) * ∑ e : EdgePair V, z.coeff e
  let c : V → R := fun v ↦ ((hn2.unit⁻¹ : Rˣ) : R) * (vertexDegreeMap R V z v - S)
  have hproj : (starProjMap R V hn1 hn2 z : MonoidAlgebra R (EdgePair V)) =
      ∑ w : V, c w • starVector R w :=
    coe_starProjMap_apply R V hn1 hn2 z
  have hsumc : ∑ w : V, c w = S := by
    have h1 : ((Fintype.card V - 1 : ℕ) : R) * S = ∑ e : EdgePair V, z.coeff e := by
      dsimp [S]
      rw [← mul_assoc, hn1.mul_val_inv, one_mul]
    have h2 : (2 : R) * ((Fintype.card V - 1 : ℕ) : R) =
        ((Fintype.card V - 2 : ℕ) : R) + (Fintype.card V : R) := by
      have hn : 2 * (Fintype.card V - 1) = (Fintype.card V - 2) + Fintype.card V := by omega
      rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, ← Nat.cast_add, hn]
    have hdegsum : ∑ w : V, (vertexDegreeMap R V z w - S) =
        ((Fintype.card V - 2 : ℕ) : R) * S := by
      rw [Finset.sum_sub_distrib, sum_vertexDegreeMap, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← h1, ← mul_assoc, h2, add_mul, add_sub_cancel_right]
    dsimp [c]
    rw [← Finset.mul_sum]
    change ((hn2.unit⁻¹ : Rˣ) : R) * ∑ w : V, (vertexDegreeMap R V z w - S) = S
    rw [hdegsum, ← mul_assoc, hn2.val_inv_mul, one_mul]
  funext v
  rw [hproj, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, vertexDegreeMap_starVector]
  have hcast : ((Fintype.card V - 1 : ℕ) : R) = ((Fintype.card V - 2 : ℕ) : R) + 1 := by
    have hn : Fintype.card V - 1 = (Fintype.card V - 2) + 1 := by omega
    rw [hn, Nat.cast_add, Nat.cast_one]
  have hterm : ∀ w : V, c w * (if v = w then ((Fintype.card V - 1 : ℕ) : R) else 1) =
      (if w = v then ((Fintype.card V - 2 : ℕ) : R) * c v else 0) + c w := by
    intro w
    by_cases hvw : v = w
    · subst hvw
      rw [ite_eq_left rfl, ite_eq_left rfl, hcast]
      ring
    · have hwv : w ≠ v := Ne.symm hvw
      rw [ite_eq_right hvw, ite_eq_right hwv, mul_one, zero_add]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hsumc]
  dsimp [c]
  rw [← mul_assoc, hn2.mul_val_inv, one_mul, sub_add_cancel]

private theorem starProjMap_eq_zero_of_mem_zeroDegree
    (h2 : IsUnit (2 : R))
    (hn1 : IsUnit ((Fintype.card V - 1 : ℕ) : R))
    (hn2 : IsUnit ((Fintype.card V - 2 : ℕ) : R))
    {z : MonoidAlgebra R (EdgePair V)} (hz : z ∈ zeroDegreeEdgeSubmodule R V) :
    starProjMap R V hn1 hn2 z = 0 := by
  have hdeg : ∀ v : V, vertexDegreeMap R V z v = 0 := by
    intro v
    rw [← ker_vertexDegreeMap, LinearMap.mem_ker] at hz
    exact congrFun hz v
  have hsum_deg : ∑ v : V, vertexDegreeMap R V z v = 0 :=
    Finset.sum_eq_zero fun v _ ↦ hdeg v
  rw [sum_vertexDegreeMap] at hsum_deg
  have hsum_e : ∑ e : EdgePair V, z.coeff e = 0 := h2.mul_right_eq_zero.mp hsum_deg
  apply Subtype.ext
  rw [coe_starProjMap_apply, ZeroMemClass.coe_zero]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [hdeg v, hsum_e, mul_zero, sub_self, mul_zero, zero_smul]

/-- Direct-sum splitting over any commutative ring `R` when `2`, `|V| - 1`, and `|V| - 2`
are units and `3 ≤ |V|`. -/
theorem isCompl_starSpan_zeroDegreeEdgeSubmodule_of_isUnit
    (h2 : IsUnit (2 : R))
    (hn1 : IsUnit ((Fintype.card V - 1 : ℕ) : R))
    (hn2 : IsUnit ((Fintype.card V - 2 : ℕ) : R))
    (hV : 3 ≤ Fintype.card V) :
    IsCompl (starSpanSubmodule R V) (zeroDegreeEdgeSubmodule R V) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
  constructor
  · intro z hz
    rw [Submodule.mem_inf] at hz
    rw [← coe_starProjMap_of_mem_starSpan R V hn1 hn2 hV hz.1,
      starProjMap_eq_zero_of_mem_zeroDegree R V h2 hn1 hn2 hz.2, ZeroMemClass.coe_zero,
      Submodule.mem_bot]
  · intro z _
    rw [Submodule.mem_sup]
    exact ⟨(starProjMap R V hn1 hn2 z : MonoidAlgebra R (EdgePair V)),
      (starProjMap R V hn1 hn2 z).2,
      z - (starProjMap R V hn1 hn2 z : MonoidAlgebra R (EdgePair V)),
      sub_coe_starProjMap_mem_zeroDegree R V hn1 hn2 hV z,
      add_sub_cancel _ _⟩

/-- Direct-sum splitting when `Fintype.card V ≤ 2`. -/
theorem isCompl_starSpan_zeroDegreeEdgeSubmodule_of_card_le_two
    (hV : Fintype.card V ≤ 2) :
    IsCompl (starSpanSubmodule R V) (zeroDegreeEdgeSubmodule R V) := by
  rcases Nat.lt_or_eq_of_le hV with hlt | hcard
  · have hempty : IsEmpty (EdgePair V) := by
      refine ⟨fun e ↦ ?_⟩
      induction e using EdgePair.inductionOn with
      | h hab =>
        have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨_, _, hab⟩
        omega
    have hsub : Subsingleton (MonoidAlgebra R (EdgePair V)) :=
      ⟨fun x y ↦ MonoidAlgebra.coeff_inj.mp (Finsupp.ext fun e ↦ hempty.elim e)⟩
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
    exact ⟨fun z _ ↦ (Submodule.mem_bot R).mpr (Subsingleton.elim z 0),
      fun z _ ↦ Submodule.mem_sup.mpr ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _,
        Subsingleton.elim _ _⟩⟩
  · obtain ⟨a, b, hab⟩ : ∃ a b : V, a ≠ b := Fintype.one_lt_card_iff.mp (by omega)
    let e₀ : EdgePair V := EdgePair.mk hab
    have he₀ : ∀ e : EdgePair V, e = e₀ := by
      intro e
      induction e using EdgePair.inductionOn with
      | h hxy =>
        rename_i x y
        have hmem : ∀ z : V, z = a ∨ z = b := by
          intro z
          by_contra hz
          push Not at hz
          have h3 : 3 ≤ Fintype.card V := by
            have hsub : ({a, b, z} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
            have hcard3 : ({a, b, z} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hab, hz.1.symm]),
                Finset.card_insert_of_notMem (by simp [hz.2.symm]), Finset.card_singleton]
            omega
          omega
        rcases hmem x with rfl | rfl <;> rcases hmem y with rfl | rfl
        · exact absurd rfl hxy
        · rfl
        · exact EdgePair.ext Sym2.eq_swap
        · exact absurd rfl hxy
    have hstar_a : starVector R a = MonoidAlgebra.single e₀ 1 := by
      rw [starVector_def, Finset.sum_eq_single e₀]
      · simp [e₀]
      · intro e _ he
        exact absurd (he₀ e) he
      · intro h
        exact absurd (Finset.mem_univ e₀) h
    have htop : starSpanSubmodule R V = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz : z = z.coeff e₀ • MonoidAlgebra.single e₀ 1 := by
        ext e
        rw [he₀ e, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
          Finsupp.single_eq_same, smul_eq_mul, mul_one]
      rw [hz, ← hstar_a]
      exact Submodule.smul_mem _ _ (starVector_mem_starSpanSubmodule R a)
    have hbot : zeroDegreeEdgeSubmodule R V = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      rw [mem_zeroDegreeEdgeSubmodule_iff] at hz
      have hza := hz a
      rw [Finset.sum_eq_single e₀] at hza
      · simp only [e₀, EdgePair.coe_mk, Sym2.mem_iff, true_or, ite_true] at hza
        rw [Submodule.mem_bot]
        ext e
        rw [he₀ e, hza, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      · intro e _ he
        exact absurd (he₀ e) he
      · intro h
        exact absurd (Finset.mem_univ e₀) h
    rw [htop, hbot]
    exact isCompl_top_bot

end Splitting

/-- Over any field `K` with `(2 : K) ≠ 0` and either `Fintype.card V ≤ 2` or both
`((Fintype.card V - 1 : ℕ) : K) ≠ 0` and `((Fintype.card V - 2 : ℕ) : K) ≠ 0`,
`starSpanSubmodule K V` and `zeroDegreeEdgeSubmodule K V` are complementary submodules of
`MonoidAlgebra K (EdgePair V)`. -/
theorem isCompl_starSpan_zeroDegreeEdgeSubmodule (K : Type*) [Field K] (V : Type*)
    [Fintype V] [DecidableEq V] (h2 : (2 : K) ≠ 0)
    (hV : Fintype.card V ≤ 2 ∨
      (((Fintype.card V - 1 : ℕ) : K) ≠ 0 ∧ ((Fintype.card V - 2 : ℕ) : K) ≠ 0)) :
    IsCompl (starSpanSubmodule K V) (zeroDegreeEdgeSubmodule K V) := by
  rcases hV with hle | ⟨hn1, hn2⟩
  · exact isCompl_starSpan_zeroDegreeEdgeSubmodule_of_card_le_two K V hle
  · rcases le_or_gt (Fintype.card V) 2 with hle | hgt
    · exact isCompl_starSpan_zeroDegreeEdgeSubmodule_of_card_le_two K V hle
    · exact isCompl_starSpan_zeroDegreeEdgeSubmodule_of_isUnit K V
        (Ne.isUnit h2) (Ne.isUnit hn1) (Ne.isUnit hn2) hgt

/-- Over any field `K` of characteristic zero, `starSpanSubmodule K V` and
`zeroDegreeEdgeSubmodule K V` are complementary for every finite type `V`. -/
theorem isCompl_starSpan_zeroDegreeEdgeSubmodule_of_charZero (K : Type*) [Field K] [CharZero K]
    (V : Type*) [Fintype V] [DecidableEq V] :
    IsCompl (starSpanSubmodule K V) (zeroDegreeEdgeSubmodule K V) := by
  refine isCompl_starSpan_zeroDegreeEdgeSubmodule K V two_ne_zero ?_
  rcases le_or_gt (Fintype.card V) 2 with hle | hgt
  · exact Or.inl hle
  · exact Or.inr ⟨Nat.cast_ne_zero.mpr (by omega), Nat.cast_ne_zero.mpr (by omega)⟩

/-- Sharpness of `(2 : K) ≠ 0` in `isCompl_starSpan_zeroDegreeEdgeSubmodule`: over `ZMod 2` on
`Fin 4`, `starVector 0 + starVector 1` is a nonzero element in the intersection of
`starSpanSubmodule` and `zeroDegreeEdgeSubmodule`. -/
theorem not_isCompl_starSpan_zeroDegreeEdgeSubmodule_zmod2_fin4 :
    ¬ IsCompl (starSpanSubmodule (ZMod 2) (Fin 4))
        (zeroDegreeEdgeSubmodule (ZMod 2) (Fin 4)) := by
  intro hc
  let z : MonoidAlgebra (ZMod 2) (EdgePair (Fin 4)) :=
    starVector (ZMod 2) (0 : Fin 4) + starVector (ZMod 2) (1 : Fin 4)
  have hz1 : z ∈ starSpanSubmodule (ZMod 2) (Fin 4) :=
    Submodule.add_mem _ (starVector_mem_starSpanSubmodule _ 0)
      (starVector_mem_starSpanSubmodule _ 1)
  have hz2 : z ∈ zeroDegreeEdgeSubmodule (ZMod 2) (Fin 4) := by
    rw [← ker_vertexDegreeMap, LinearMap.mem_ker]
    ext v
    simp only [z, map_add, Pi.add_apply, Pi.zero_apply, vertexDegreeMap_starVector,
      Fintype.card_fin]
    fin_cases v <;> decide
  have hbot : z ∈ (⊥ : Submodule (ZMod 2) (MonoidAlgebra (ZMod 2) (EdgePair (Fin 4)))) :=
    hc.disjoint.le_bot ⟨hz1, hz2⟩
  rw [Submodule.mem_bot] at hbot
  have hcoeff := congrArg
    (fun w : MonoidAlgebra (ZMod 2) (EdgePair (Fin 4)) ↦
      w.coeff (EdgePair.mk (by decide : (0 : Fin 4) ≠ 2))) hbot
  simp [z] at hcoeff

/-- Sharpness of `((Fintype.card V - 1 : ℕ) : K) ≠ 0` in
`isCompl_starSpan_zeroDegreeEdgeSubmodule`: over `ZMod 3` on `Fin 4`, `(2 : ZMod 3) ≠ 0` and
`((4 - 2 : ℕ) : ZMod 3) ≠ 0` both hold, yet `∑ w : Fin 4, starVector (ZMod 3) w` is a nonzero
element in `starSpanSubmodule ⊓ zeroDegreeEdgeSubmodule`. -/
theorem not_isCompl_starSpan_zeroDegreeEdgeSubmodule_zmod3_fin4 :
    ¬ IsCompl (starSpanSubmodule (ZMod 3) (Fin 4))
        (zeroDegreeEdgeSubmodule (ZMod 3) (Fin 4)) := by
  intro hc
  let z : MonoidAlgebra (ZMod 3) (EdgePair (Fin 4)) :=
    ∑ w : Fin 4, starVector (ZMod 3) w
  have hz1 : z ∈ starSpanSubmodule (ZMod 3) (Fin 4) :=
    Submodule.sum_mem _ fun w _ ↦ starVector_mem_starSpanSubmodule _ w
  have hz2 : z ∈ zeroDegreeEdgeSubmodule (ZMod 3) (Fin 4) := by
    rw [← ker_vertexDegreeMap, LinearMap.mem_ker]
    ext v
    simp only [z, map_sum, Finset.sum_apply, Pi.zero_apply, vertexDegreeMap_starVector,
      Fintype.card_fin]
    fin_cases v <;> decide
  have hbot : z ∈ (⊥ : Submodule (ZMod 3) (MonoidAlgebra (ZMod 3) (EdgePair (Fin 4)))) :=
    hc.disjoint.le_bot ⟨hz1, hz2⟩
  rw [Submodule.mem_bot] at hbot
  have hcoeff := congrArg
    (fun w : MonoidAlgebra (ZMod 3) (EdgePair (Fin 4)) ↦
      w.coeff (EdgePair.mk (by decide : (0 : Fin 4) ≠ 1))) hbot
  have h0 : (starVector (ZMod 3) (0 : Fin 4)).coeff
      (EdgePair.mk (by decide : (0 : Fin 4) ≠ 1)) = 1 := by
    rw [coeff_starVector, ite_eq_left (by simp)]
  have h1 : (starVector (ZMod 3) (1 : Fin 4)).coeff
      (EdgePair.mk (by decide : (0 : Fin 4) ≠ 1)) = 1 := by
    rw [coeff_starVector, ite_eq_left (by simp)]
  have h2 : (starVector (ZMod 3) (2 : Fin 4)).coeff
      (EdgePair.mk (by decide : (0 : Fin 4) ≠ 1)) = 0 := by
    rw [coeff_starVector, ite_eq_right (by simp)]
  have h3 : (starVector (ZMod 3) (3 : Fin 4)).coeff
      (EdgePair.mk (by decide : (0 : Fin 4) ≠ 1)) = 0 := by
    rw [coeff_starVector, ite_eq_right (by simp)]
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Fin.sum_univ_four,
    h0, h1, h2, h3, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  exact absurd hcoeff (by decide)

/-- Sharpness of `((Fintype.card V - 2 : ℕ) : K) ≠ 0` in
`isCompl_starSpan_zeroDegreeEdgeSubmodule`: over `ZMod 3` on `Fin 5`, `(2 : ZMod 3) ≠ 0` and
`((5 - 1 : ℕ) : ZMod 3) ≠ 0` both hold, yet `starVector (ZMod 3) 0 - starVector (ZMod 3) 1` is a
nonzero element in `starSpanSubmodule ⊓ zeroDegreeEdgeSubmodule`. -/
theorem not_isCompl_starSpan_zeroDegreeEdgeSubmodule_zmod3_fin5 :
    ¬ IsCompl (starSpanSubmodule (ZMod 3) (Fin 5))
        (zeroDegreeEdgeSubmodule (ZMod 3) (Fin 5)) := by
  intro hc
  let z : MonoidAlgebra (ZMod 3) (EdgePair (Fin 5)) :=
    starVector (ZMod 3) (0 : Fin 5) - starVector (ZMod 3) (1 : Fin 5)
  have hz1 : z ∈ starSpanSubmodule (ZMod 3) (Fin 5) :=
    Submodule.sub_mem _ (starVector_mem_starSpanSubmodule _ 0)
      (starVector_mem_starSpanSubmodule _ 1)
  have hz2 : z ∈ zeroDegreeEdgeSubmodule (ZMod 3) (Fin 5) := by
    rw [← ker_vertexDegreeMap, LinearMap.mem_ker]
    ext v
    simp only [z, map_sub, Pi.sub_apply, Pi.zero_apply, vertexDegreeMap_starVector,
      Fintype.card_fin]
    fin_cases v <;> decide
  have hbot : z ∈ (⊥ : Submodule (ZMod 3) (MonoidAlgebra (ZMod 3) (EdgePair (Fin 5)))) :=
    hc.disjoint.le_bot ⟨hz1, hz2⟩
  rw [Submodule.mem_bot] at hbot
  have hcoeff := congrArg
    (fun w : MonoidAlgebra (ZMod 3) (EdgePair (Fin 5)) ↦
      w.coeff (EdgePair.mk (by decide : (0 : Fin 5) ≠ 2))) hbot
  simp [z] at hcoeff

/-- Surjectivity of `vertexDegreeMap K V` whenever `(2 : K) ≠ 0` and `3 ≤ Fintype.card V`. -/
theorem surjective_vertexDegreeMap (K : Type*) [Field K] (V : Type*)
    [Fintype V] [DecidableEq V] (h2 : (2 : K) ≠ 0) (hV : 3 ≤ Fintype.card V) :
    Function.Surjective (vertexDegreeMap K V) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro f _
  have hbasis : f = ∑ u : V, f u • Pi.single u (1 : K) := by
    ext u
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hbasis]
  refine Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ ?_
  obtain ⟨v, w, huv, huw, hvw⟩ := exists_three_distinct hV u
  refine ⟨(2 : K)⁻¹ • (MonoidAlgebra.single (EdgePair.mk huv) 1 +
      MonoidAlgebra.single (EdgePair.mk huw) 1 -
      MonoidAlgebra.single (EdgePair.mk hvw) 1), ?_⟩
  ext x
  rw [map_smul, map_sub, map_add, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
    vertexDegreeMap_single_mk K huv, vertexDegreeMap_single_mk K huw,
    vertexDegreeMap_single_mk K hvw, smul_eq_mul]
  by_cases hxu : x = u
  · subst hxu
    simp only [ite_true, huv, ite_false, add_zero, huw, sub_zero, Pi.single_eq_same]
    rw [← two_mul, mul_one, inv_mul_cancel₀ h2]
  · by_cases hxv : x = v
    · subst hxv
      simp [huv.symm, hvw]
    · by_cases hxw : x = w
      · subst hxw
        simp [huw.symm, hvw.symm]
      · simp [hxu, hxv, hxw]

/-- When `Fintype.card V ≤ 2`, `zeroDegreeEdgeSubmodule R V = ⊥`. -/
theorem zeroDegreeEdgeSubmodule_eq_bot_of_card_le_two (R : Type*) [CommRing R] (V : Type*)
    [Fintype V] [DecidableEq V] (hV : Fintype.card V ≤ 2) :
    zeroDegreeEdgeSubmodule R V = ⊥ := by
  rcases Nat.lt_or_eq_of_le hV with hlt | hcard
  · have hempty : IsEmpty (EdgePair V) := by
      refine ⟨fun e ↦ ?_⟩
      induction e using EdgePair.inductionOn with
      | h hab =>
        have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨_, _, hab⟩
        omega
    rw [eq_bot_iff]
    intro z _
    rw [Submodule.mem_bot]
    exact MonoidAlgebra.coeff_inj.mp (Finsupp.ext fun e ↦ hempty.elim e)
  · obtain ⟨a, b, hab⟩ : ∃ a b : V, a ≠ b := Fintype.one_lt_card_iff.mp (by omega)
    let e₀ : EdgePair V := EdgePair.mk hab
    have he₀ : ∀ e : EdgePair V, e = e₀ := by
      intro e
      induction e using EdgePair.inductionOn with
      | h hxy =>
        rename_i x y
        have hmem : ∀ z : V, z = a ∨ z = b := by
          intro z
          by_contra hz
          push Not at hz
          have h3 : 3 ≤ Fintype.card V := by
            have hsub : ({a, b, z} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
            have hcard3 : ({a, b, z} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hab, hz.1.symm]),
                Finset.card_insert_of_notMem (by simp [hz.2.symm]), Finset.card_singleton]
            omega
          omega
        rcases hmem x with rfl | rfl <;> rcases hmem y with rfl | rfl
        · exact absurd rfl hxy
        · rfl
        · exact EdgePair.ext Sym2.eq_swap
        · exact absurd rfl hxy
    rw [eq_bot_iff]
    intro z hz
    rw [mem_zeroDegreeEdgeSubmodule_iff] at hz
    have hza := hz a
    rw [Finset.sum_eq_single e₀] at hza
    · simp only [e₀, EdgePair.coe_mk, Sym2.mem_iff, true_or, ite_true] at hza
      rw [Submodule.mem_bot]
      ext e
      rw [he₀ e, hza, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · intro e _ he
      exact absurd (he₀ e) he
    · intro h
      exact absurd (Finset.mem_univ e₀) h

/-- Dimension of `zeroDegreeEdgeSubmodule K V` when `3 ≤ Fintype.card V` and `(2 : K) ≠ 0`:
$\dim_K W_V(K) = \binom{\lvert V \rvert}{2} - \lvert V \rvert$. -/
theorem finrank_zeroDegreeEdgeSubmodule_of_three_le (K : Type*) [Field K] (V : Type*)
    [Fintype V] [DecidableEq V] (h2 : (2 : K) ≠ 0) (hV : 3 ≤ Fintype.card V) :
    Module.finrank K (zeroDegreeEdgeSubmodule K V) =
      (Fintype.card V).choose 2 - Fintype.card V := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (vertexDegreeMap K V)
  have hrange : LinearMap.range (vertexDegreeMap K V) = ⊤ :=
    LinearMap.range_eq_top.mpr (surjective_vertexDegreeMap K V h2 hV)
  rw [hrange, finrank_top, Module.finrank_pi, ker_vertexDegreeMap] at hrk
  have hdom : Module.finrank K (MonoidAlgebra K (EdgePair V)) = (Fintype.card V).choose 2 := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (EdgePair V) K), card_edgePair]
  rw [hdom] at hrk
  omega

/-- Dimension of `zeroDegreeEdgeSubmodule K V` over any field `K` with `(2 : K) ≠ 0`:
$\dim_K W_V(K) = \lvert V \rvert (\lvert V \rvert - 3) / 2$. -/
theorem finrank_zeroDegreeEdgeSubmodule (K : Type*) [Field K] (V : Type*)
    [Fintype V] [DecidableEq V] (h2 : (2 : K) ≠ 0) :
    Module.finrank K (zeroDegreeEdgeSubmodule K V) =
      Fintype.card V * (Fintype.card V - 3) / 2 := by
  rcases le_or_gt (Fintype.card V) 2 with hle | hgt
  · rw [zeroDegreeEdgeSubmodule_eq_bot_of_card_le_two K V hle, finrank_bot]
    have hzero : Fintype.card V - 3 = 0 := by omega
    rw [hzero, mul_zero, Nat.zero_div]
  · rw [finrank_zeroDegreeEdgeSubmodule_of_three_le K V h2 hgt]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, Fintype.card V = k + 3 := ⟨Fintype.card V - 3, by omega⟩
    rw [hk, Nat.add_sub_cancel, Nat.choose_two_right]
    have hmul : (k + 3) * (k + 3 - 1) = (k + 3) * k + 2 * (k + 3) := by
      rw [show k + 3 - 1 = k + 2 by omega]
      ring
    rw [hmul, Nat.add_mul_div_left _ _ Nat.zero_lt_two, Nat.add_sub_cancel]

/-- When `Fintype.card V = 3` and `(2 : K) ≠ 0`, `zeroDegreeEdgeSubmodule K V = ⊥`. -/
theorem zeroDegreeEdgeSubmodule_eq_bot_of_card_eq_three (K : Type*) [Field K] (V : Type*)
    [Fintype V] [DecidableEq V] (h2 : (2 : K) ≠ 0) (hV : Fintype.card V = 3) :
    zeroDegreeEdgeSubmodule K V = ⊥ := by
  rw [← Submodule.finrank_eq_zero, finrank_zeroDegreeEdgeSubmodule K V h2, hV]

section BaseChange

open scoped TensorProduct

/-- Scalar extension of `zeroDegreeEdgeSubmodule` along `R → S`. -/
noncomputable def zeroDegreeEdgeScalarMap (R S : Type*) [CommSemiring R] [Semiring S] [Algebra R S]
    (V : Type*) [Fintype V] [DecidableEq V] :
    zeroDegreeEdgeSubmodule R V →ₗ[R] zeroDegreeEdgeSubmodule S V where
  toFun z := ⟨TauCeti.monoidAlgebraScalarMap R S (EdgePair V) z.1, fun v ↦ by
    have h : ∑ e : EdgePair V, (if v ∈ (e : Sym2 V) then
        (TauCeti.monoidAlgebraScalarMap R S (EdgePair V) z.1).coeff e else 0) =
        algebraMap R S (∑ e : EdgePair V,
          if v ∈ (e : Sym2 V) then z.1.coeff e else 0) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [TauCeti.coeff_monoidAlgebraScalarMap]
      split_ifs <;> simp
    rw [h, (mem_zeroDegreeEdgeSubmodule_iff R).mp z.2 v, map_zero]⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' a z := Subtype.ext (map_smul _ a z.1)

@[simp]
theorem coe_zeroDegreeEdgeScalarMap (R S : Type*) [CommSemiring R] [Semiring S] [Algebra R S]
    (V : Type*) [Fintype V] [DecidableEq V] (z : zeroDegreeEdgeSubmodule R V) :
    (zeroDegreeEdgeScalarMap R S V z : MonoidAlgebra S (EdgePair V)) =
      TauCeti.monoidAlgebraScalarMap R S (EdgePair V) z :=
  rfl

/-- Scalar extension of `zeroDegreeEdgeSubmodule` commutes with the $\mathfrak{S}(V)$-action. -/
@[simp]
theorem zeroDegreeEdgeScalarMap_action (R S : Type*) [CommSemiring R] [Semiring S] [Algebra R S]
    (V : Type*) [Fintype V] [DecidableEq V] (σ : Equiv.Perm V)
    (z : zeroDegreeEdgeSubmodule R V) :
    zeroDegreeEdgeScalarMap R S V
        ((zeroDegreeEdgeSubrepresentation R V).toRepresentation σ z) =
      (zeroDegreeEdgeSubrepresentation S V).toRepresentation σ
        (zeroDegreeEdgeScalarMap R S V z) := by
  apply Subtype.ext
  apply MonoidAlgebra.coeff_injective
  ext e
  change (TauCeti.monoidAlgebraScalarMap R S (EdgePair V)
      (Representation.ofMulAction R (Equiv.Perm V) (EdgePair V) σ z.1)).coeff e =
    (Representation.ofMulAction S (Equiv.Perm V) (EdgePair V) σ
      (TauCeti.monoidAlgebraScalarMap R S (EdgePair V) z.1)).coeff e
  rw [TauCeti.coeff_monoidAlgebraScalarMap, Representation.coeff_ofMulAction,
    Representation.coeff_ofMulAction, TauCeti.coeff_monoidAlgebraScalarMap]

private noncomputable def starSpanScalarMap (R S : Type*) [CommSemiring R] [Semiring S]
    [Algebra R S] (V : Type*) [Fintype V] [DecidableEq V] :
    starSpanSubmodule R V →ₗ[R] starSpanSubmodule S V where
  toFun z := ⟨TauCeti.monoidAlgebraScalarMap R S (EdgePair V) z.1, by
    obtain ⟨x, hx⟩ := z
    induction hx using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨v, rfl⟩ := hu
      have hsv : TauCeti.monoidAlgebraScalarMap R S (EdgePair V) (starVector R v) =
          starVector S v := by
        ext e
        rw [TauCeti.coeff_monoidAlgebraScalarMap, coeff_starVector, coeff_starVector]
        split_ifs <;> simp
      rw [hsv]
      exact starVector_mem_starSpanSubmodule S v
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [map_smul, ← algebraMap_smul S a]
      exact Submodule.smul_mem _ (algebraMap R S a) hx⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' a z := Subtype.ext (map_smul _ a z.1)

private theorem coe_starSpanScalarMap (R S : Type*) [CommSemiring R] [Semiring S] [Algebra R S]
    (V : Type*) [Fintype V] [DecidableEq V] (z : starSpanSubmodule R V) :
    (starSpanScalarMap R S V z : MonoidAlgebra S (EdgePair V)) =
      TauCeti.monoidAlgebraScalarMap R S (EdgePair V) z :=
  rfl

private noncomputable def zeroDegreeRetractMap (R : Type*) [CommRing R] (V : Type*)
    [Fintype V] [DecidableEq V]
    (hn1 : IsUnit ((Fintype.card V - 1 : ℕ) : R))
    (hn2 : IsUnit ((Fintype.card V - 2 : ℕ) : R))
    (hV : 3 ≤ Fintype.card V) :
    MonoidAlgebra R (EdgePair V) →ₗ[R] zeroDegreeEdgeSubmodule R V where
  toFun z := ⟨z - (starProjMap R V hn1 hn2 z : MonoidAlgebra R (EdgePair V)),
    sub_coe_starProjMap_mem_zeroDegree R V hn1 hn2 hV z⟩
  map_add' x y := Subtype.ext (by simp [map_add]; abel)
  map_smul' a z := Subtype.ext (by simp [map_smul, smul_sub])

@[simp]
private theorem coe_zeroDegreeRetractMap (R : Type*) [CommRing R] (V : Type*)
    [Fintype V] [DecidableEq V]
    (hn1 : IsUnit ((Fintype.card V - 1 : ℕ) : R))
    (hn2 : IsUnit ((Fintype.card V - 2 : ℕ) : R))
    (hV : 3 ≤ Fintype.card V) (z : MonoidAlgebra R (EdgePair V)) :
    (zeroDegreeRetractMap R V hn1 hn2 hV z : MonoidAlgebra R (EdgePair V)) =
      z - (starProjMap R V hn1 hn2 z : MonoidAlgebra R (EdgePair V)) :=
  rfl

private theorem zeroDegreeRetractMap_exact_and_surjective (K : Type*) [CommRing K] (V : Type*)
    [Fintype V] [DecidableEq V] (h2K : IsUnit (2 : K))
    (hn1K : IsUnit ((Fintype.card V - 1 : ℕ) : K))
    (hn2K : IsUnit ((Fintype.card V - 2 : ℕ) : K))
    (hgt : 3 ≤ Fintype.card V) :
    Function.Exact (starSpanSubmodule K V).subtype
      (zeroDegreeRetractMap K V hn1K hn2K hgt) ∧
    Function.Surjective (zeroDegreeRetractMap K V hn1K hn2K hgt) := by
  constructor
  · rw [LinearMap.exact_iff, Submodule.range_subtype]
    ext z
    rw [LinearMap.mem_ker]
    constructor
    · intro hz
      have hcoe : (starProjMap K V hn1K hn2K z : MonoidAlgebra K (EdgePair V)) = z := by
        have hz0 := congrArg Subtype.val hz
        rw [coe_zeroDegreeRetractMap, ZeroMemClass.coe_zero, sub_eq_zero] at hz0
        exact hz0.symm
      rw [← hcoe]
      exact (starProjMap K V hn1K hn2K z).2
    · intro hz
      apply Subtype.ext
      rw [coe_zeroDegreeRetractMap, ZeroMemClass.coe_zero,
        coe_starProjMap_of_mem_starSpan K V hn1K hn2K hgt hz, sub_self]
  · intro z
    refine ⟨z.1, Subtype.ext ?_⟩
    rw [coe_zeroDegreeRetractMap,
      starProjMap_eq_zero_of_mem_zeroDegree K V h2K hn1K hn2K z.2,
      ZeroMemClass.coe_zero, sub_zero]

private lemma isUnit_natCast_of_rat (R : Type*) [CommRing R] [Algebra ℚ R] (m : ℕ)
    (hm : m ≠ 0) : IsUnit (m : R) := by
  have hℚ : IsUnit (m : ℚ) := Ne.isUnit (Nat.cast_ne_zero.mpr hm)
  have hR := RingHom.isUnit_map (algebraMap ℚ R) hℚ
  rwa [map_natCast] at hR

private noncomputable def starSpanBasis (R : Type*) [CommRing R] (V : Type*)
    [Fintype V] [DecidableEq V] (h2 : IsUnit (2 : R)) (hV : 3 ≤ Fintype.card V) :
    Module.Basis V R (starSpanSubmodule R V) :=
  Module.Basis.mk (v := fun v ↦ ⟨starVector R v, starVector_mem_starSpanSubmodule R v⟩)
    ((linearIndependent_starVector_of_isUnit R V h2 hV).of_comp
      (starSpanSubmodule R V).subtype)
    (by
      rw [top_le_iff, eq_top_iff]
      rintro ⟨x, hx⟩ _
      rw [Submodule.mem_span_range_iff_exists_fun]
      rw [starSpanSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨c, rfl⟩ := hx
      exact ⟨c, Subtype.ext (by simp)⟩)

private theorem isBaseChange_starSpanScalarMap (R : Type*) [CommRing R] [Algebra ℚ R]
    (V : Type*) [Fintype V] [DecidableEq V] (hV : 3 ≤ Fintype.card V) :
    IsBaseChange R (starSpanScalarMap ℚ R V) := by
  have h2ℚ : IsUnit (2 : ℚ) := Ne.isUnit two_ne_zero
  have h2R : IsUnit (2 : R) := isUnit_natCast_of_rat R 2 (by decide)
  let bℚ := starSpanBasis ℚ V h2ℚ hV
  let bR := starSpanBasis R V h2R hV
  let e : (R ⊗[ℚ] starSpanSubmodule ℚ V) ≃ₗ[R] starSpanSubmodule R V :=
    (bℚ.baseChange R).equiv bR (Equiv.refl V)
  refine IsBaseChange.of_equiv e fun x ↦ ?_
  have heq : ((e.toLinearMap.restrictScalars ℚ).comp
      (TensorProduct.mk ℚ R (starSpanSubmodule ℚ V) 1)) = starSpanScalarMap ℚ R V := by
    apply bℚ.ext
    intro v
    have h1 : e (1 ⊗ₜ[ℚ] bℚ v) = bR v := by
      simpa only [e, Module.Basis.baseChange_apply, Equiv.refl_apply] using
        (bℚ.baseChange R).equiv_apply v bR (Equiv.refl V)
    simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
      TensorProduct.mk_apply, h1]
    apply Subtype.ext
    rw [coe_starSpanScalarMap]
    simp only [bℚ, bR, starSpanBasis, Module.Basis.mk_apply]
    ext edge
    rw [TauCeti.coeff_monoidAlgebraScalarMap, coeff_starVector, coeff_starVector]
    split_ifs <;> simp
  exact LinearMap.congr_fun heq x

/-- Base change commutes with `zeroDegreeEdgeSubmodule` along `ℚ → R` for any commutative
`ℚ`-algebra `R`. -/
theorem isBaseChange_zeroDegreeEdgeScalarMap (R : Type*) [CommRing R] [Algebra ℚ R]
    (V : Type*) [Fintype V] [DecidableEq V] :
    IsBaseChange R (zeroDegreeEdgeScalarMap ℚ R V) := by
  classical
  rcases le_or_gt (Fintype.card V) 2 with hle | hgt
  · have hbotℚ := zeroDegreeEdgeSubmodule_eq_bot_of_card_le_two ℚ V hle
    have hbotR := zeroDegreeEdgeSubmodule_eq_bot_of_card_le_two R V hle
    have hsubℚ : Subsingleton (zeroDegreeEdgeSubmodule ℚ V) :=
      ⟨fun x y ↦ Subtype.ext (((Submodule.mem_bot ℚ).mp (hbotℚ ▸ x.2)).trans
        ((Submodule.mem_bot ℚ).mp (hbotℚ ▸ y.2)).symm)⟩
    have hsubR : Subsingleton (zeroDegreeEdgeSubmodule R V) :=
      ⟨fun x y ↦ Subtype.ext (((Submodule.mem_bot R).mp (hbotR ▸ x.2)).trans
        ((Submodule.mem_bot R).mp (hbotR ▸ y.2)).symm)⟩
    exact IsBaseChange.of_equiv (LinearEquiv.ofSubsingleton _ _) fun _ ↦ Subsingleton.elim _ _
  · have h2ℚ : IsUnit (2 : ℚ) := Ne.isUnit two_ne_zero
    have h2R : IsUnit (2 : R) := isUnit_natCast_of_rat R 2 (by decide)
    have hn1ℚ : IsUnit ((Fintype.card V - 1 : ℕ) : ℚ) :=
      Ne.isUnit (Nat.cast_ne_zero.mpr (by omega))
    have hn2ℚ : IsUnit ((Fintype.card V - 2 : ℕ) : ℚ) :=
      Ne.isUnit (Nat.cast_ne_zero.mpr (by omega))
    have hn1R : IsUnit ((Fintype.card V - 1 : ℕ) : R) :=
      isUnit_natCast_of_rat R (Fintype.card V - 1) (by omega)
    have hn2R : IsUnit ((Fintype.card V - 2 : ℕ) : R) :=
      isUnit_natCast_of_rat R (Fintype.card V - 2) (by omega)
    obtain ⟨hexℚ, hsurjℚ⟩ :=
      zeroDegreeRetractMap_exact_and_surjective ℚ V h2ℚ hn1ℚ hn2ℚ hgt
    obtain ⟨hexR, hsurjR⟩ :=
      zeroDegreeRetractMap_exact_and_surjective R V h2R hn1R hn2R hgt
    refine IsBaseChange.of_right_exact R (starSpanScalarMap ℚ R V)
      (TauCeti.monoidAlgebraScalarMap ℚ R (EdgePair V)) (zeroDegreeEdgeScalarMap ℚ R V)
      ?_ ?_ (isBaseChange_starSpanScalarMap R V hgt)
      (TauCeti.isBaseChange_monoidAlgebraScalarMap ℚ R (EdgePair V))
      hexℚ hsurjℚ hexR hsurjR
    · exact LinearMap.ext fun _ ↦ rfl
    · refine LinearMap.ext fun z ↦ Subtype.ext ?_
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        coe_zeroDegreeEdgeScalarMap, coe_zeroDegreeRetractMap, map_sub]
      congr 1
      let p := (starProjMap ℚ V hn1ℚ hn2ℚ z : MonoidAlgebra ℚ (EdgePair V))
      have hzsplit : z = p + (z - p) := (add_sub_cancel p z).symm
      have hm1 : TauCeti.monoidAlgebraScalarMap ℚ R (EdgePair V) p ∈
          starSpanSubmodule R V := by
        have := (starSpanScalarMap ℚ R V (starProjMap ℚ V hn1ℚ hn2ℚ z)).2
        rwa [coe_starSpanScalarMap] at this
      have hm2 : TauCeti.monoidAlgebraScalarMap ℚ R (EdgePair V) (z - p) ∈
          zeroDegreeEdgeSubmodule R V := by
        have := (zeroDegreeEdgeScalarMap ℚ R V ⟨_,
          sub_coe_starProjMap_mem_zeroDegree ℚ V hn1ℚ hn2ℚ hgt z⟩).2
        rwa [coe_zeroDegreeEdgeScalarMap] at this
      have hcomm : (starProjMap R V hn1R hn2R (TauCeti.monoidAlgebraScalarMap ℚ R (EdgePair V) z) :
          MonoidAlgebra R (EdgePair V)) =
          TauCeti.monoidAlgebraScalarMap ℚ R (EdgePair V) p :=
        calc
          (starProjMap R V hn1R hn2R (TauCeti.monoidAlgebraScalarMap ℚ R (EdgePair V) z) :
              MonoidAlgebra R (EdgePair V))
            = (starProjMap R V hn1R hn2R
                (TauCeti.monoidAlgebraScalarMap ℚ R (EdgePair V) p +
                  TauCeti.monoidAlgebraScalarMap ℚ R (EdgePair V) (z - p)) :
                MonoidAlgebra R (EdgePair V)) := by
              rw [← map_add, ← hzsplit]
          _ = (starProjMap R V hn1R hn2R
                (TauCeti.monoidAlgebraScalarMap ℚ R (EdgePair V) p) :
                MonoidAlgebra R (EdgePair V)) +
              (starProjMap R V hn1R hn2R
                (TauCeti.monoidAlgebraScalarMap ℚ R (EdgePair V) (z - p)) :
                MonoidAlgebra R (EdgePair V)) := by
              rw [map_add, Submodule.coe_add]
          _ = TauCeti.monoidAlgebraScalarMap ℚ R (EdgePair V) p + 0 := by
              rw [coe_starProjMap_of_mem_starSpan R V hn1R hn2R hgt hm1,
                starProjMap_eq_zero_of_mem_zeroDegree R V h2R hn1R hn2R hm2,
                ZeroMemClass.coe_zero]
          _ = TauCeti.monoidAlgebraScalarMap ℚ R (EdgePair V) p := add_zero _
      exact hcomm.symm

/-- Explicit $R$-basis of `zeroDegreeEdgeSubmodule R V` indexed by
`Fin (Fintype.card V * (Fintype.card V - 3) / 2)` for any commutative `ℚ`-algebra `R`. -/
noncomputable def zeroDegreeEdgeBasis (R : Type*) [CommRing R] [Algebra ℚ R] (V : Type*)
    [Fintype V] [DecidableEq V] :
    Module.Basis (Fin (Fintype.card V * (Fintype.card V - 3) / 2)) R
      (zeroDegreeEdgeSubmodule R V) :=
  (isBaseChange_zeroDegreeEdgeScalarMap R V).basis
    (Module.finBasisOfFinrankEq ℚ (zeroDegreeEdgeSubmodule ℚ V)
      (finrank_zeroDegreeEdgeSubmodule ℚ V two_ne_zero))

instance instModuleFreeZeroDegreeEdgeSubmodule (R : Type*) [CommRing R] [Algebra ℚ R]
    (V : Type*) [Fintype V] [DecidableEq V] :
    Module.Free R (zeroDegreeEdgeSubmodule R V) :=
  Module.Free.of_basis (zeroDegreeEdgeBasis R V)

instance instModuleFiniteZeroDegreeEdgeSubmodule (R : Type*) [CommRing R] [Algebra ℚ R]
    (V : Type*) [Fintype V] [DecidableEq V] :
    Module.Finite R (zeroDegreeEdgeSubmodule R V) :=
  Module.Finite.of_basis (zeroDegreeEdgeBasis R V)

end BaseChange

end Equiv.Perm
