module

public import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
public import PaperLib.LinearAlgebra.Matrix.CombinatorialHodge.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Hodge Subspaces, Dimensions, and Walk Weights

Subspace decompositions, exact `Module.finrank` dimension formulas, and graph walk-weight
characterizations of strongly transitive additive comparison matrices (STACMs), all proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Matrix.skewSymmSubspace`: the subspace of skew-symmetric `V × V` real matrices.
* `PaperLib.Matrix.stacmSubmodule`: the subspace of STACMs
  `LinearMap.range (PaperLib.Matrix.combGradLinear V)`.
* `PaperLib.Matrix.cyclicSubmodule`: the subspace of cyclic (skew-symmetric, divergence-free)
  matrices.
* `PaperLib.Matrix.zeroSumEquivStacm`: linear equivalence
  `Submodule.zeroSum ℝ ℝ V ≃ₗ[ℝ] PaperLib.Matrix.stacmSubmodule V`.
* `PaperLib.Matrix.skewSymmEquivStacmProdCyclic`: linear equivalence
  `PaperLib.Matrix.skewSymmSubspace V ≃ₗ[ℝ] stacmSubmodule V × cyclicSubmodule V`.
* `PaperLib.Matrix.walkWeight`: the sum of matrix entries along a walk in a `SimpleGraph`.

## Main results

* `PaperLib.Matrix.mem_skewSymmSubspace`, `PaperLib.Matrix.mem_stacmSubmodule`,
  `PaperLib.Matrix.mem_cyclicSubmodule`: membership characterizations of the Hodge subspaces.
* `PaperLib.Matrix.ker_combGradLinear_eq_span_const`: the kernel of
  `PaperLib.Matrix.combGradLinear V` is the one-dimensional span of the constant-ones vector.
* `PaperLib.Matrix.coe_zeroSumEquivStacm_apply`,
  `PaperLib.Matrix.coe_zeroSumEquivStacm_symm_apply`,
  `PaperLib.Matrix.coe_skewSymmEquivStacmProdCyclic_apply_fst`,
  `PaperLib.Matrix.coe_skewSymmEquivStacmProdCyclic_apply_snd`,
  `PaperLib.Matrix.coe_skewSymmEquivStacmProdCyclic_symm_apply`: coercion evaluation formulas for
  the Hodge subspace equivalences.
* `PaperLib.Matrix.finrank_stacmSubmodule`, `PaperLib.Matrix.finrank_skewSymmSubspace`,
  `PaperLib.Matrix.finrank_cyclicSubmodule`: exact dimension formulas `|V| - 1`,
  `|V| * (|V| - 1) / 2`, and `(|V| - 1) * (|V| - 2) / 2`.
* `PaperLib.Matrix.walkWeight_nil`, `PaperLib.Matrix.walkWeight_cons`,
  `PaperLib.Matrix.walkWeight_append`, `PaperLib.Matrix.walkWeight_reverse`,
  `PaperLib.Matrix.walkWeight_combGrad`, `PaperLib.Matrix.isSTACM_iff_walkWeight_eq`,
  `PaperLib.Matrix.exists_distinct_triangle_ne_zero`: path-sum characterization of STACMs along
  walks in `SimpleGraph`.

## References

* X. Jiang, L.-H. Lim, Y. Yao, and Y. Ye, *Statistical ranking and combinatorial Hodge theory*,
  Math. Program. **127** (2011), 203–244. doi:10.1007/s10107-010-0419-x
* L.-H. Lim, *Hodge Laplacians on Graphs*, SIAM Rev. **62** (2020), 685–715.
  doi:10.1137/18m1223101
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013.
  doi:10.1017/cbo9781139020411
* J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011.
  doi:10.1093/acprof:oso/9780198566946.001.0001
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open scoped BigOperators

section SubspacesAndDimensions

variable {V : Type*}

/-- The subspace of skew-symmetric `V × V` real matrices. -/
def skewSymmSubspace (V : Type*) : Submodule ℝ (Matrix V V ℝ) where
  carrier := {A | IsSkewSymm A}
  add_mem' := _root_.Matrix.IsSkewSymm.add
  zero_mem' := isSkewSymm_zero
  smul_mem' _ _ hA := _root_.Matrix.IsSkewSymm.smul hA

/-- Membership in `PaperLib.Matrix.skewSymmSubspace V` is equivalent to skew-symmetry. -/
@[simp, grind =]
lemma mem_skewSymmSubspace (A : Matrix V V ℝ) :
    A ∈ skewSymmSubspace V ↔ IsSkewSymm A := Iff.rfl

/-- The subspace of STACMs `LinearMap.range (combGradLinear V)`. -/
def stacmSubmodule (V : Type*) : Submodule ℝ (Matrix V V ℝ) :=
  LinearMap.range (combGradLinear V)

/-- Membership in `PaperLib.Matrix.stacmSubmodule V` is equivalent to `PaperLib.Matrix.IsSTACM`. -/
@[simp, grind =]
lemma mem_stacmSubmodule (A : Matrix V V ℝ) : A ∈ stacmSubmodule V ↔ IsSTACM A := by
  simp [stacmSubmodule, combGradLinear_apply]

/-- The kernel of `combGradLinear V` is the 1-dimensional line of constant vectors. -/
theorem ker_combGradLinear_eq_span_const (V : Type*) :
    LinearMap.ker (combGradLinear V) = Submodule.span ℝ {Function.const V (1 : ℝ)} := by
  ext v
  simp only [LinearMap.mem_ker, combGradLinear_apply, combGrad_eq_zero_iff,
    Submodule.mem_span_singleton]
  constructor
  · intro hv
    by_cases hne : Nonempty V
    · obtain ⟨i₀⟩ := hne
      refine ⟨v i₀, ?_⟩
      ext j
      simp [hv j i₀]
    · refine ⟨0, ?_⟩
      ext j
      exact (hne ⟨j⟩).elim
  · rintro ⟨c, rfl⟩ i j
    simp

/-- The subspace of cyclic (skew-symmetric, divergence-free) matrices. -/
noncomputable def cyclicSubmodule (V : Type*) [Fintype V] : Submodule ℝ (Matrix V V ℝ) :=
  skewSymmSubspace V ⊓ LinearMap.ker (combDivLinear V)

/-- Membership in `PaperLib.Matrix.cyclicSubmodule V` is equivalent to `PaperLib.Matrix.IsCyclic`.
-/
@[simp, grind =]
lemma mem_cyclicSubmodule [Fintype V] (C : Matrix V V ℝ) :
    C ∈ cyclicSubmodule V ↔ IsCyclic C := by
  rw [cyclicSubmodule, Submodule.mem_inf, mem_skewSymmSubspace, LinearMap.mem_ker,
    combDivLinear_apply, isCyclic_def]

/-- Linear equivalence between `Submodule.zeroSum ℝ ℝ V` and `stacmSubmodule V` given by
`combGrad` and `combDiv`. -/
noncomputable def zeroSumEquivStacm (V : Type*) [Fintype V] [Nonempty V] :
    Submodule.zeroSum ℝ ℝ V ≃ₗ[ℝ] stacmSubmodule V where
  toFun v := ⟨combGrad v.1, (mem_stacmSubmodule _).mpr ((isSTACM_def _).mpr ⟨v.1, rfl⟩)⟩
  map_add' u v := Subtype.ext (combGrad_add u.1 v.1)
  map_smul' c v := Subtype.ext (combGrad_smul c v.1)
  invFun A :=
    ⟨combDiv A.1,
      Submodule.mem_zeroSum_iff.mpr
        (IsSkewSymm.sum_combDiv (IsSTACM.isSkewSymm ((mem_stacmSubmodule A.1).mp A.2)))⟩
  left_inv v := Subtype.ext (combDiv_combGrad_of_sum_eq_zero (Submodule.mem_zeroSum_iff.mp v.2))
  right_inv A := by
    rcases A with ⟨M, hM⟩
    obtain ⟨v, rfl⟩ := (isSTACM_def M).mp ((mem_stacmSubmodule M).mp hM)
    exact Subtype.ext (combGrad_combDiv_combGrad v)

/-- Evaluating `PaperLib.Matrix.zeroSumEquivStacm` in `Matrix V V ℝ` yields `combGrad`. -/
@[simp]
lemma coe_zeroSumEquivStacm_apply [Fintype V] [Nonempty V] (v : Submodule.zeroSum ℝ ℝ V) :
    (zeroSumEquivStacm V v : Matrix V V ℝ) = combGrad (v : V → ℝ) := by
  rfl

/-- Evaluating the inverse of `PaperLib.Matrix.zeroSumEquivStacm` in `V → ℝ` yields `combDiv`. -/
@[simp]
lemma coe_zeroSumEquivStacm_symm_apply [Fintype V] [Nonempty V] (A : stacmSubmodule V) :
    ((zeroSumEquivStacm V).symm A : V → ℝ) = combDiv (A : Matrix V V ℝ) := by
  rfl

/-- The STACM subspace has dimension `|V| - 1` when `V` is nonempty. -/
theorem finrank_stacmSubmodule (V : Type*) [Fintype V] [Nonempty V] :
    Module.finrank ℝ (stacmSubmodule V) = Fintype.card V - 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (combGradLinear V)
  have hker : Module.finrank ℝ (LinearMap.ker (combGradLinear V)) = 1 := by
    rw [ker_combGradLinear_eq_span_const]
    refine finrank_span_singleton ?_
    intro h
    obtain ⟨i₀⟩ := ‹Nonempty V›
    have := congrFun h i₀
    norm_num at this
  have hdom : Module.finrank ℝ (V → ℝ) = Fintype.card V := Module.finrank_pi ℝ
  have hstacm : stacmSubmodule V = LinearMap.range (combGradLinear V) := rfl
  rw [hstacm]
  omega

/-- The skew-symmetric subspace splits as an internal direct sum `stacmSubmodule ⊕ cyclicSubmodule`
(linearly equivalent to their product). -/
noncomputable def skewSymmEquivStacmProdCyclic (V : Type*) [Fintype V] [Nonempty V] :
    skewSymmSubspace V ≃ₗ[ℝ] stacmSubmodule V × cyclicSubmodule V where
  toFun A :=
    (⟨combGrad (combDiv A.1),
        (mem_stacmSubmodule _).mpr ((isSTACM_def _).mpr ⟨combDiv A.1, rfl⟩)⟩,
     ⟨combRot A.1,
        (mem_cyclicSubmodule _).mpr ((isCyclic_def _).mpr
          ⟨IsSkewSymm.combRot ((mem_skewSymmSubspace _).mp A.2),
            combDiv_combRot ((mem_skewSymmSubspace _).mp A.2)⟩)⟩)
  map_add' A B := by
    apply Prod.ext
    · apply Subtype.ext; simp [combDiv_add, combGrad_add]
    · apply Subtype.ext; simp [combRot_add]
  map_smul' c A := by
    apply Prod.ext
    · apply Subtype.ext; simp [combDiv_smul, combGrad_smul]
    · apply Subtype.ext; simp [combRot_smul]
  invFun p :=
    ⟨p.1.1 + p.2.1, (mem_skewSymmSubspace _).mpr
      ((IsSTACM.isSkewSymm ((mem_stacmSubmodule p.1.1).mp p.1.2)).add
        ((isCyclic_def _).mp ((mem_cyclicSubmodule p.2.1).mp p.2.2)).1)⟩
  left_inv A := by
    apply Subtype.ext
    change combGrad (combDiv A.1) + combRot A.1 = A.1
    rw [combRot_eq_sub_combGrad_combDiv ((mem_skewSymmSubspace _).mp A.2), add_sub_cancel]
  right_inv p := by
    rcases p with ⟨⟨S, hS⟩, ⟨C, hC⟩⟩
    obtain ⟨v, rfl⟩ := (isSTACM_def S).mp ((mem_stacmSubmodule S).mp hS)
    obtain ⟨hCskew, hCdiv⟩ := (isCyclic_def C).mp ((mem_cyclicSubmodule C).mp hC)
    apply Prod.ext
    · apply Subtype.ext
      change combGrad (combDiv (combGrad v + C)) = combGrad v
      rw [combDiv_add, hCdiv, add_zero, combGrad_combDiv_combGrad]
    · apply Subtype.ext
      change combRot (combGrad v + C) = C
      rw [combRot_add, combRot_combGrad, zero_add, combRot_eq_sub_combGrad_combDiv hCskew,
        hCdiv, combGrad_zero, sub_zero]

/-- Evaluating the first component of `PaperLib.Matrix.skewSymmEquivStacmProdCyclic` in
`Matrix V V ℝ` yields `combGrad (combDiv A)`. -/
@[simp]
lemma coe_skewSymmEquivStacmProdCyclic_apply_fst [Fintype V] [Nonempty V]
    (A : skewSymmSubspace V) :
    ((skewSymmEquivStacmProdCyclic V A).1 : Matrix V V ℝ) =
      combGrad (combDiv (A : Matrix V V ℝ)) := by
  rfl

/-- Evaluating the second component of `PaperLib.Matrix.skewSymmEquivStacmProdCyclic` in
`Matrix V V ℝ` yields `combRot A`. -/
@[simp]
lemma coe_skewSymmEquivStacmProdCyclic_apply_snd [Fintype V] [Nonempty V]
    (A : skewSymmSubspace V) :
    ((skewSymmEquivStacmProdCyclic V A).2 : Matrix V V ℝ) = combRot (A : Matrix V V ℝ) := by
  rfl

/-- Evaluating the inverse of `PaperLib.Matrix.skewSymmEquivStacmProdCyclic` in `Matrix V V ℝ`
yields the sum `p.1 + p.2`. -/
@[simp]
lemma coe_skewSymmEquivStacmProdCyclic_symm_apply [Fintype V] [Nonempty V]
    (p : stacmSubmodule V × cyclicSubmodule V) :
    ((skewSymmEquivStacmProdCyclic V).symm p : Matrix V V ℝ) =
      (p.1 : Matrix V V ℝ) + (p.2 : Matrix V V ℝ) := by
  rfl

private noncomputable def skewSymmUpperEquiv (n : ℕ) :
    skewSymmSubspace (Fin n) ≃ₗ[ℝ] ({p : Fin n × Fin n // p.1 < p.2} → ℝ) where
  toFun A p := A.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨_root_.Matrix.of fun i j ↦
      if h : i < j then f ⟨(i, j), h⟩
      else if h' : j < i then -f ⟨(j, i), h'⟩
      else 0, by
      rw [mem_skewSymmSubspace, _root_.Matrix.IsSkewSymm.ext_iff]
      intro i j
      simp only [_root_.Matrix.of_apply]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, not_lt.mpr h.le]
      · simp
      · simp [h, not_lt.mpr h.le]⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    simp only [_root_.Matrix.of_apply]
    have hA : IsSkewSymm A.1 := (mem_skewSymmSubspace _).mp A.2
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h]
    · simp [hA.diag_eq_zero_real]
    · simp [h, not_lt.mpr h.le, hA.apply j i]
  right_inv f := by
    ext ⟨⟨i, j⟩, h⟩
    simp [h]

private lemma card_fin_lt_pairs (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2 := by
  have h1 : Fintype.card {p : Fin n × Fin n // p.1 < p.2} =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card := by
    rw [Fintype.card_subtype]
  rw [h1]
  have hdisj : Disjoint (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2)
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1) := by
    rw [Finset.disjoint_filter]
    intro p _ hlt hgt; exact lt_asymm hlt hgt
  have hswap_card : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1).card =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      exact ⟨(p.2, p.1), by simpa using hp, by simp⟩
  have hunion : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) ∪
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1) =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2 := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_or_lt_iff_ne
  have hne : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).card +
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card = n * n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n × Fin n)))
      (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)
    simpa [Fintype.card_prod] using this
  have hdiag : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card = n := by
    refine (Finset.card_bij (s := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2)
      (t := Finset.univ) (fun p _ ↦ p.1) ?_ ?_ ?_).trans
      (Finset.card_univ.trans (Fintype.card_fin n))
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Prod.ext h (ha.symm.trans (h.trans hb))
    · intro i _; exact ⟨(i, i), by simp only [Finset.mem_filter, Finset.mem_univ, true_and], rfl⟩
  have h2 : 2 * (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card = n * (n - 1) := by
    have hu := Finset.card_union_of_disjoint hdisj
    rw [hunion, hswap_card] at hu
    have hmul : n * n = n * (n - 1) + n := by
      cases n with
      | zero => simp
      | succ k => simp [Nat.mul_succ, add_comm]
    omega
  omega

/-- The space of skew-symmetric `V × V` real matrices has dimension `|V| * (|V| - 1) / 2`. -/
theorem finrank_skewSymmSubspace (V : Type*) [Fintype V] :
    Module.finrank ℝ (skewSymmSubspace V) = Fintype.card V * (Fintype.card V - 1) / 2 := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eMat : skewSymmSubspace V ≃ₗ[ℝ] skewSymmSubspace (Fin (Fintype.card V)) :=
    { toFun := fun A ↦ ⟨_root_.Matrix.of fun i j ↦ A.1 (e.symm i) (e.symm j), by
        rw [mem_skewSymmSubspace, _root_.Matrix.IsSkewSymm.ext_iff]
        intro i j
        exact ((mem_skewSymmSubspace _).mp A.2).apply (e.symm i) (e.symm j)⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext i j; rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext i j; rfl)
      invFun := fun B ↦ ⟨_root_.Matrix.of fun i j ↦ B.1 (e i) (e j), by
        rw [mem_skewSymmSubspace, _root_.Matrix.IsSkewSymm.ext_iff]
        intro i j
        exact ((mem_skewSymmSubspace _).mp B.2).apply (e i) (e j)⟩
      left_inv := fun A ↦ Subtype.ext (by ext i j; simp)
      right_inv := fun B ↦ Subtype.ext (by ext i j; simp) }
  rw [eMat.finrank_eq, (skewSymmUpperEquiv (Fintype.card V)).finrank_eq,
    Module.finrank_pi ℝ, card_fin_lt_pairs]

/-- The space of cyclic (divergence-free skew-symmetric) matrices has dimension
`(|V| - 1) * (|V| - 2) / 2` for nonempty `V`. -/
theorem finrank_cyclicSubmodule (V : Type*) [Fintype V] [Nonempty V] :
    Module.finrank ℝ (cyclicSubmodule V) =
      (Fintype.card V - 1) * (Fintype.card V - 2) / 2 := by
  have hsum : Module.finrank ℝ (skewSymmSubspace V) =
      Module.finrank ℝ (stacmSubmodule V) + Module.finrank ℝ (cyclicSubmodule V) := by
    rw [(skewSymmEquivStacmProdCyclic V).finrank_eq, Module.finrank_prod]
  rw [finrank_skewSymmSubspace V, finrank_stacmSubmodule V] at hsum
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  set m := Fintype.card V
  have hmul : m * (m - 1) = 2 * (m - 1) + (m - 1) * (m - 2) := by
    cases m with
    | zero => omega
    | succ k =>
      cases k with
      | zero => simp
      | succ r =>
        change (r + 2) * (r + 1) = 2 * (r + 1) + (r + 1) * r
        ring
  have heven : 2 ∣ (m - 1) * (m - 2) := by
    rcases Nat.even_or_odd (m - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (m - 2), ?_⟩; rw [hk]; ring
    · have hsub : m - 2 = 2 * k := by omega
      refine ⟨(m - 1) * k, ?_⟩; rw [hsub]; ring
  rcases heven with ⟨q, hq⟩
  have hdiv1 : m * (m - 1) / 2 = (m - 1) + q := by
    rw [hmul, hq]
    have : 2 * (m - 1) + 2 * q = 2 * ((m - 1) + q) := by ring
    rw [this, Nat.mul_div_right _ (by norm_num)]
  have hdiv2 : (m - 1) * (m - 2) / 2 = q := by
    rw [hq, Nat.mul_div_right _ (by norm_num)]
  change m * (m - 1) / 2 = (m - 1) + Module.finrank ℝ (cyclicSubmodule V) at hsum
  rw [hdiv1, ← hdiv2] at hsum
  omega

end SubspacesAndDimensions

section WalkWeights

variable {V : Type*}

/-- The sum of matrix entries `A u v` along a walk `p` in a simple graph `G`. -/
def walkWeight {G : SimpleGraph V} (A : Matrix V V ℝ) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := w) _ p => A u w + walkWeight A p

/-- The walk weight of the empty walk `SimpleGraph.Walk.nil` is `0`. -/
@[simp]
lemma walkWeight_nil {G : SimpleGraph V} (A : Matrix V V ℝ) (u : V) :
    walkWeight A (SimpleGraph.Walk.nil : G.Walk u u) = 0 := by rfl

/-- The walk weight of `SimpleGraph.Walk.cons h p` is `A u v + walkWeight A p`. -/
@[simp]
lemma walkWeight_cons {G : SimpleGraph V} (A : Matrix V V ℝ) {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) :
    walkWeight A (SimpleGraph.Walk.cons h p) = A u v + walkWeight A p := by rfl

/-- The walk weight of a concatenated walk `p.append q` is the sum of the walk weights. -/
@[simp]
lemma walkWeight_append {G : SimpleGraph V} (A : Matrix V V ℝ) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    walkWeight A (p.append q) = walkWeight A p + walkWeight A q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_assoc]

/-- Reversing a walk negates its walk weight when the matrix `A` is skew-symmetric. -/
@[simp]
lemma walkWeight_reverse {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : IsSkewSymm A) {u v : V}
    (p : G.Walk u v) :
    walkWeight A p.reverse = -walkWeight A p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [SimpleGraph.Walk.reverse_cons, walkWeight_append, walkWeight_cons, walkWeight_nil,
      ih]
    rw [hA.apply]
    ring

/-- Along any walk in any graph, the `combGrad v`-weight telescopes to `v u - v w`. -/
@[simp]
theorem walkWeight_combGrad {G : SimpleGraph V} (v : V → ℝ) {u w : V} (p : G.Walk u w) :
    walkWeight (combGrad v) p = v u - v w := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [walkWeight_cons, combGrad_apply, ih]
    ring

/-- A skew-symmetric matrix is a STACM if and only if any two walks in `⊤` with the same endpoints
have equal `walkWeight`. -/
theorem isSTACM_iff_walkWeight_eq [Nonempty V] {A : Matrix V V ℝ} (hA : IsSkewSymm A) :
    IsSTACM A ↔ ∀ {u w : V} (p q : (⊤ : SimpleGraph V).Walk u w),
      walkWeight A p = walkWeight A q := by
  constructor
  · intro hstacm u w p q
    obtain ⟨v, rfl⟩ := (isSTACM_def A).mp hstacm
    simp [walkWeight_combGrad]
  · intro h
    rw [isSTACM_iff_triangle_sum]
    intro i j k
    by_cases hij : i = j
    · subst hij; rw [hA.diag_eq_zero_real, zero_add, hA.apply]; ring
    by_cases hjk : j = k
    · subst hjk; rw [hA.diag_eq_zero_real, add_zero, hA.apply]; ring
    by_cases hik : i = k
    · subst hik; rw [hA.diag_eq_zero_real, add_zero, hA.apply]; ring
    have h1 : (⊤ : SimpleGraph V).Adj i j := hij
    have h2 : (⊤ : SimpleGraph V).Adj j k := hjk
    have h3 : (⊤ : SimpleGraph V).Adj i k := hik
    let p : (⊤ : SimpleGraph V).Walk i k := .cons h1 (.cons h2 .nil)
    let q : (⊤ : SimpleGraph V).Walk i k := .cons h3 .nil
    have hpq := h p q
    simp only [p, q, walkWeight_cons, walkWeight_nil, add_zero] at hpq
    have hki := hA.apply i k
    linarith

/-- If a skew-symmetric matrix `A` is not a STACM, there exist three pairwise distinct vertices
`i, j, k` with `A i j + A j k + A k i ≠ 0` (so the direct edge `(i, k)` and two-step path
`(i, j, k)` have distinct `A`-weights). -/
theorem exists_distinct_triangle_ne_zero [Nonempty V] {A : Matrix V V ℝ}
    (hA : IsSkewSymm A) (hnot : ¬IsSTACM A) :
    ∃ i j k : V, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ A i j + A j k + A k i ≠ 0 := by
  rw [isSTACM_iff_triangle_sum] at hnot
  push Not at hnot
  obtain ⟨i, j, k, hne⟩ := hnot
  refine ⟨i, j, k, ?_, ?_, ?_, hne⟩
  · rintro rfl; apply hne; rw [hA.diag_eq_zero_real, zero_add, hA.apply]; ring
  · rintro rfl; apply hne; rw [hA.diag_eq_zero_real, add_zero, hA.apply]; ring
  · rintro rfl; apply hne; rw [hA.diag_eq_zero_real, add_zero, hA.apply]; ring

end WalkWeights

end PaperLib.Matrix
