module

public import PaperLib.AlgebraicGeometry.Curves.DualGraphBridge
public import PaperLib.AlgebraicGeometry.Moduli.PrestableStrata
public import PaperLib.AlgebraicGeometry.Tropical.GraphHomology
public import Mathlib.Data.ZMod.Defs
public import Mathlib.NumberTheory.BernoulliPolynomials

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.Curves.DualGraph.Basic
import TauCeti.AlgebraicGeometry.Curves.DualGraph.Clutching

/-!
# Pixton's Finite-`r` Formula, Bernoulli Polynomiality, and Logarithmic DR Stability

We formalize `k`-balanced ramification weight vectors `A : Fin n → ℤ` satisfying
`∑ a_i = k(2g - 2 + n)`, admissible mod-`r` dual-graph edge weightings over `ZMod r`, exact
uniqueness and existence of tree edge flows (`h¹ = 0`), exact fundamental-cycle parameterization on
1-loop graphs (`h¹ = 1`), and explicit Bernoulli/Faulhaber polynomiality in `r` via
`Polynomial.bernoulli`.

## Main declarations

- `AlgebraicGeometry.LogChowDoubleRamif.IsKBalancedRamification`,
  `AlgebraicGeometry.LogChowDoubleRamif.IsAdmissibleKModWeighting`,
  `AlgebraicGeometry.LogChowDoubleRamif.admissibleKModWeightings`,
  `AlgebraicGeometry.LogChowDoubleRamif.sum_logCanonicalDegree_eq`: `k`-balanced ramification
  vectors and admissible mod-`r` dual-graph weightings.
- `AlgebraicGeometry.LogChowDoubleRamif.treeFlowOfTarget`,
  `AlgebraicGeometry.LogChowDoubleRamif.treeEdgeFlow`,
  `AlgebraicGeometry.LogChowDoubleRamif.isAdmissibleKModWeighting_iff_treeEdgeFlow`,
  `AlgebraicGeometry.LogChowDoubleRamif.oneLoopWeightingEquiv_data`: unique tree flows (`h¹ = 0`)
  and exact fundamental-cycle parameterization on 1-loop graphs (`h¹ = 1`).
- `AlgebraicGeometry.LogChowDoubleRamif.oneLoopBernoulliSumPoly`,
  `AlgebraicGeometry.LogChowDoubleRamif.natDegree_oneLoopBernoulliSumPoly_le`,
  `AlgebraicGeometry.LogChowDoubleRamif.eval_oneLoopBernoulliSumPoly_eq`: explicit
  `Polynomial.bernoulli` polynomiality for `h¹ = 1` weight sums.
-/

public section

namespace AlgebraicGeometry.LogChowDoubleRamif

open TauCeti.DualGraph

/-! ### 1. `k`-Balanced ramification vectors and admissible mod-`r` weightings -/

section BalancedAndModWeightings

/-- A ramification vector `A : Fin n → ℤ` is **`k`-balanced** in genus `g` if
`∑ i, A i = k * (2 * g - 2 + n)`. -/
@[expose] def IsKBalancedRamification (g n : ℕ) (k : ℤ) (A : Fin n → ℤ) : Prop :=
  (∑ i : Fin n, A i) = k * (2 * (g : ℤ) - 2 + (n : ℤ))

@[simp, grind =] theorem isKBalancedRamification_iff (g n : ℕ) (k : ℤ) (A : Fin n → ℤ) :
    IsKBalancedRamification g n k A ↔
      (∑ i : Fin n, A i) = k * (2 * (g : ℤ) - 2 + (n : ℤ)) := Iff.rfl

/-- Reversing `(k, A) ↦ (-k, -A)` preserves `k`-balance. -/
theorem isKBalancedRamification_neg {g n : ℕ} {k : ℤ} {A : Fin n → ℤ}
    (h : IsKBalancedRamification g n k A) : IsKBalancedRamification g n (-k) (-A) := by
  rw [isKBalancedRamification_iff] at h ⊢
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_mul]
  rw [h]

/-- A ramification vector `A` is `0`-balanced iff `∑ i, A i = 0`. -/
theorem isKBalancedRamification_zero_iff (g n : ℕ) (A : Fin n → ℤ) :
    IsKBalancedRamification g n 0 A ↔ (∑ i : Fin n, A i) = 0 := by
  simp [isKBalancedRamification_iff]

/-- Total log-canonical degree across all vertices of a finite dual graph equals `2g - 2 + n`. -/
theorem sum_logCanonicalDegree_eq {nv ne n : ℕ} (G : FinDualGraph nv ne n) :
    (∑ v : Fin nv, G.toDualGraph.logCanonicalDegree v) =
      2 * (G.toDualGraph.arithmeticGenus : ℤ) - 2 + (n : ℤ) := by
  have hval : (∑ v : Fin nv, (G.toDualGraph.valence v : ℤ)) = 2 * (ne : ℤ) := by
    have hv := congrArg (Nat.cast (R := ℤ)) G.toDualGraph.sum_valence
    simpa [Fintype.card_fin] using hv
  have hmark : (∑ v : Fin nv, (G.toDualGraph.numMarkings v : ℤ)) = (n : ℤ) := by
    have hm := congrArg (Nat.cast (R := ℤ)) G.toDualGraph.sum_numMarkings
    simpa [Fintype.card_fin] using hm
  have hgen : (G.toDualGraph.arithmeticGenus : ℤ) + (nv : ℤ) =
      (∑ v : Fin nv, (G.genus v : ℤ)) + (ne : ℤ) + 1 := by
    have hg := congrArg (Nat.cast (R := ℤ)) G.toDualGraph.arithmeticGenus_add_card_vertex
    simpa [Fintype.card_fin] using hg
  simp only [logCanonicalDegree_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  change 2 * (∑ v : Fin nv, (G.genus v : ℤ)) - (nv : ℤ) * 2 +
      (∑ v : Fin nv, (G.toDualGraph.valence v : ℤ)) +
      (∑ v : Fin nv, (G.toDualGraph.numMarkings v : ℤ)) = _
  rw [hval, hmark]
  linarith

/-- Vertex balancing target `k * logCanonicalDegree v - ∑_{i ↦ v} A_i` at vertex `v`. -/
@[expose] def vertexFlowTarget {nv ne n : ℕ} (G : FinDualGraph nv ne n) (k : ℤ) (A : Fin n → ℤ)
    (v : Fin nv) : ℤ :=
  k * G.toDualGraph.logCanonicalDegree v -
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ G.marking i = v), A i

/-- Definitional expansion of `vertexFlowTarget`. -/
theorem vertexFlowTarget_def {nv ne n : ℕ} (G : FinDualGraph nv ne n) (k : ℤ) (A : Fin n → ℤ)
    (v : Fin nv) :
    vertexFlowTarget G k A v =
      k * G.toDualGraph.logCanonicalDegree v -
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ G.marking i = v), A i := rfl

/-- Under `k`-balance, vertex balancing targets sum to `0` over all vertices of `G`. -/
theorem sum_vertexFlowTarget_eq_zero {nv ne n : ℕ} (G : FinDualGraph nv ne n)
    {k : ℤ} {A : Fin n → ℤ}
    (hbal : IsKBalancedRamification G.toDualGraph.arithmeticGenus n k A) :
    (∑ v : Fin nv, vertexFlowTarget G k A v) = 0 := by
  simp only [vertexFlowTarget, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_logCanonicalDegree_eq]
  have hpart : (∑ v : Fin nv, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ G.marking i = v), A i) =
      ∑ i : Fin n, A i := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin n)) G.marking A]
  rw [hpart, (isKBalancedRamification_iff _ _ _ _).1 hbal, sub_self]

/-- Negating `(k, A)` negates `vertexFlowTarget`. -/
theorem vertexFlowTarget_neg {nv ne n : ℕ} (G : FinDualGraph nv ne n) (k : ℤ) (A : Fin n → ℤ)
    (v : Fin nv) : vertexFlowTarget G (-k) (-A) v = -vertexFlowTarget G k A v := by
  simp only [vertexFlowTarget, Pi.neg_apply, Finset.sum_neg_distrib, neg_mul]
  ring

/-- `L¹` bound on `vertexFlowTarget` for a stable graph `G` of arithmetic genus `g`. -/
theorem sum_natAbs_vertexFlowTarget_le {nv ne n g : ℕ} {G : FinDualGraph nv ne n}
    (hstab : G.toDualGraph.IsStable) (hg : G.toDualGraph.arithmeticGenus = g)
    (k : ℤ) (A : Fin n → ℤ) :
    (∑ v : Fin nv, (vertexFlowTarget G k A v).natAbs) ≤
      k.natAbs * (2 * g + n) + ∑ i : Fin n, (A i).natAbs := by
  have hv_le : ∀ v : Fin nv, ((vertexFlowTarget G k A v).natAbs : ℤ) ≤
      (k.natAbs : ℤ) * G.toDualGraph.logCanonicalDegree v +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ G.marking i = v), ((A i).natAbs : ℤ) := by
    intro v
    have hlcd : 0 ≤ G.toDualGraph.logCanonicalDegree v :=
      le_of_lt ((TauCeti.DualGraph.isStable_iff (G := G.toDualGraph)).1 hstab v)
    have hsub : ((vertexFlowTarget G k A v).natAbs : ℤ) ≤
        ((k * G.toDualGraph.logCanonicalDegree v).natAbs : ℤ) +
          ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ G.marking i = v), A i).natAbs : ℤ) := by
      rw [vertexFlowTarget_def, ← Nat.cast_add, Int.ofNat_le]
      exact Int.natAbs_sub_le _ _
    have hmul : ((k * G.toDualGraph.logCanonicalDegree v).natAbs : ℤ) =
        (k.natAbs : ℤ) * G.toDualGraph.logCanonicalDegree v := by
      rw [Int.natAbs_mul, Nat.cast_mul, Int.natAbs_of_nonneg hlcd]
    have hsumA : ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ G.marking i = v), A i).natAbs : ℤ) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ G.marking i = v), ((A i).natAbs : ℤ) := by
      rw [← Nat.cast_sum, Int.ofNat_le]
      exact Int.natAbs_sum_le _ _
    linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin nv))) (fun v _ ↦ hv_le v)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_logCanonicalDegree_eq, hg] at hsum
  have hpart : (∑ v : Fin nv, ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ G.marking i = v),
      ((A i).natAbs : ℤ)) = ∑ i : Fin n, ((A i).natAbs : ℤ) := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin n)) G.marking
      (fun i ↦ ((A i).natAbs : ℤ))]
  rw [hpart] at hsum
  have hbound : (k.natAbs : ℤ) * (2 * (g : ℤ) - 2 + (n : ℤ)) ≤
      (k.natAbs : ℤ) * (2 * (g : ℤ) + (n : ℤ)) :=
    mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
  have hfinal : (∑ v : Fin nv, ((vertexFlowTarget G k A v).natAbs : ℤ)) ≤
      (k.natAbs : ℤ) * (2 * (g : ℤ) + (n : ℤ)) + ∑ i : Fin n, ((A i).natAbs : ℤ) := by
    linarith
  rw [← Int.ofNat_le]
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] using hfinal

/-- A mod-`r` half-edge weighting `w : Fin ne × Fin 2 → ZMod r` is **admissible** for `(G, k, A)`
when `w(e, 0) + w(e, 1) = 0` on every edge and Kirchhoff vertex balance holds modulo `r` at every
vertex. -/
@[expose] def IsAdmissibleKModWeighting {nv ne n : ℕ} (G : FinDualGraph nv ne n) (r : ℕ)
    (k : ℤ) (A : Fin n → ℤ) (w : Fin ne × Fin 2 → ZMod r) : Prop :=
  (∀ e : Fin ne, w (e, 0) + w (e, 1) = 0) ∧
    ∀ v : Fin nv,
      (∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 = v), w h) =
        (vertexFlowTarget G k A v : ZMod r)

/-- Decidability of `IsAdmissibleKModWeighting G r k A`. -/
instance instDecidablePredIsAdmissibleKModWeighting {nv ne n : ℕ} (G : FinDualGraph nv ne n)
    (r : ℕ) (k : ℤ) (A : Fin n → ℤ) :
    DecidablePred (IsAdmissibleKModWeighting G r k A) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Finite set of all admissible mod-`r` weightings on `G` for `(k, A)`. -/
def admissibleKModWeightings {nv ne n : ℕ} (G : FinDualGraph nv ne n) (r : ℕ) (k : ℤ)
    (A : Fin n → ℤ) [NeZero r] : Finset (Fin ne × Fin 2 → ZMod r) :=
  Finset.univ.filter (IsAdmissibleKModWeighting G r k A)

/-- Membership criterion for `admissibleKModWeightings G r k A`. -/
@[simp, grind =] theorem mem_admissibleKModWeightings_iff {nv ne n : ℕ}
    (G : FinDualGraph nv ne n) (r : ℕ) [NeZero r] (k : ℤ) (A : Fin n → ℤ)
    (w : Fin ne × Fin 2 → ZMod r) :
    w ∈ admissibleKModWeightings G r k A ↔ IsAdmissibleKModWeighting G r k A w := by
  simp [admissibleKModWeightings]

/-- Admissibility is invariant under simultaneous reversal `(k, A, w) ↦ (-k, -A, -w)`. -/
theorem isAdmissibleKModWeighting_neg_iff {nv ne n : ℕ} (G : FinDualGraph nv ne n) (r : ℕ)
    (k : ℤ) (A : Fin n → ℤ) (w : Fin ne × Fin 2 → ZMod r) :
    IsAdmissibleKModWeighting G r (-k) (-A) (-w) ↔ IsAdmissibleKModWeighting G r k A w := by
  constructor <;> rintro ⟨he, hv⟩ <;> refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
  · have h := he e; simp only [Pi.neg_apply] at h; linear_combination -h
  · have h := hv v
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, vertexFlowTarget_neg, Int.cast_neg] at h
    exact neg_inj.1 h
  · simp only [Pi.neg_apply, ← neg_add, he e, neg_zero]
  · simp only [Pi.neg_apply, Finset.sum_neg_distrib, vertexFlowTarget_neg, Int.cast_neg, hv v]

/-- Residue product `((-w)(e, 0)).val * ((-w)(e, 1)).val` is invariant under negation when
`w(e, 0) + w(e, 1) = 0`. -/
theorem prod_val_neg_eq {ne r : ℕ} (w : Fin ne × Fin 2 → ZMod r)
    (hw : ∀ e : Fin ne, w (e, 0) + w (e, 1) = 0) (e : Fin ne) :
    ((-w) (e, 0)).val * ((-w) (e, 1)).val = (w (e, 0)).val * (w (e, 1)).val := by
  have h1 : w (e, 1) = -w (e, 0) := eq_neg_of_add_eq_zero_right (hw e)
  have h0 : w (e, 0) = -w (e, 1) := eq_neg_of_add_eq_zero_left (hw e)
  simp only [Pi.neg_apply]
  rw [← h1, ← h0, mul_comm]

/-- Canonical `1`-vertex, `1`-edge self-loop `FinDualGraph` of arithmetic genus `g₀ + 1`. -/
abbrev oneLoopFinGraph (g₀ n : ℕ) : FinDualGraph 1 1 n where
  vertexPos := Nat.zero_lt_one
  endpoint _ _ := 0
  genus _ := g₀
  marking _ := 0
  connected v w := by rw [Subsingleton.elim v w]

/-- Arithmetic genus of `oneLoopFinGraph g₀ n` is `g₀ + 1`. -/
@[simp] theorem arithmeticGenus_oneLoopFinGraph (g₀ n : ℕ) :
    (oneLoopFinGraph g₀ n).toDualGraph.arithmeticGenus = g₀ + 1 := by
  simp [arithmeticGenus_def, firstBetti_def]

/-- First Betti number of `oneLoopFinGraph g₀ n` is `1`. -/
@[simp] theorem firstBetti_oneLoopFinGraph (g₀ n : ℕ) :
    (oneLoopFinGraph g₀ n).toDualGraph.firstBetti = 1 := by
  simp [firstBetti_def]

/-- Stability criterion for `oneLoopFinGraph g₀ n`: stable iff `0 < 2 * g₀ + n`. -/
theorem isStable_oneLoopFinGraph_iff (g₀ n : ℕ) :
    (oneLoopFinGraph g₀ n).toDualGraph.IsStable ↔ 0 < 2 * g₀ + n := by
  rw [isStable_iff, Fin.forall_fin_one, logCanonicalDegree_def, valence_def, numMarkings_def]
  simp [oneLoopFinGraph]
  omega

/-- Canonical `1`-vertex, `1`-edge self-loop prestable graph of arithmetic genus `g₀ + 1`. -/
abbrev oneLoopPrestableGraph (g₀ n : ℕ) : DecoratedPrestableGraph (g₀ + 1) n where
  nv := 1
  ne := 1
  graph := oneLoopFinGraph g₀ n
  arithmeticGenus_eq := arithmeticGenus_oneLoopFinGraph g₀ n
  decoration := 0

/-- Codimension of `oneLoopPrestableGraph g₀ n` is `1`. -/
@[simp] theorem codimension_oneLoopPrestableGraph (g₀ n : ℕ) :
    (oneLoopPrestableGraph g₀ n).codimension = 1 := by
  simp [DecoratedPrestableGraph.codimension_def]

/-- On `oneLoopFinGraph g₀ n` with `k`-balanced `A`, a weighting `w` is admissible iff
`w(0, 0) + w(0, 1) = 0`. -/
theorem isAdmissibleKModWeighting_oneLoopFinGraph_iff (g₀ n r : ℕ) {k : ℤ} {A : Fin n → ℤ}
    (hbal : IsKBalancedRamification (g₀ + 1) n k A) (w : Fin 1 × Fin 2 → ZMod r) :
    IsAdmissibleKModWeighting (oneLoopFinGraph g₀ n) r k A w ↔ w (0, 0) + w (0, 1) = 0 := by
  constructor
  · exact fun hw ↦ hw.1 0
  · intro he
    refine ⟨fun e ↦ by fin_cases e; exact he, fun v ↦ ?_⟩
    rw [Subsingleton.elim v 0]
    have hsum : (Finset.univ.filter fun h : Fin 1 × Fin 2 ↦
        (oneLoopFinGraph g₀ n).endpoint h.1 h.2 = 0) = Finset.univ := by
      ext h; simp
    have hzero : (∑ v : Fin 1, vertexFlowTarget (oneLoopFinGraph g₀ n) k A v) = 0 :=
      sum_vertexFlowTarget_eq_zero _ (by simpa [arithmeticGenus_oneLoopFinGraph] using hbal)
    rw [Fin.sum_univ_one] at hzero
    rw [hsum, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, he, hzero, Int.cast_zero]

end BalancedAndModWeightings

/-! ### 2. Tree flow (`h¹ = 0`) and 1-loop fundamental-cycle parameterization (`h¹ = 1`) -/

section TreeAndOneLoopFlows

private lemma finDualGraph_endpoint_sum_eq_boundary {nv ne n : ℕ} (G : FinDualGraph nv ne n)
    {R : Type*} [AddCommGroup R] (c : Fin ne → R) (v : Fin nv) :
    (∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 = v),
        if h.2 = 0 then c h.1 else -c h.1) =
      ∑ e : Fin ne, ((if G.endpoint e 0 = v then c e else 0) -
        (if G.endpoint e 1 = v then c e else 0)) := by
  classical
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue]
  by_cases h0 : G.endpoint e 0 = v <;> by_cases h1 : G.endpoint e 1 = v <;>
    simp [h0, h1, sub_eq_add_neg]

private lemma sum_filter_subset_eq {nv ne n : ℕ} (G : FinDualGraph nv ne n)
    {R : Type*} [AddCommGroup R] (S : Finset (Fin nv)) (w : Fin ne × Fin 2 → R) :
    (∑ v ∈ S, ∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 = v), w h) =
      ∑ e : Fin ne, ((if G.endpoint e 0 ∈ S then w (e, 0) else 0) +
        (if G.endpoint e 1 ∈ S then w (e, 1) else 0)) := by
  classical
  have hfib : (∑ v ∈ S, ∑ h ∈ Finset.univ.filter
      (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 = v), w h) =
      ∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 ∈ S), w h := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 ∈ S) (t := S)
      (g := fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2) (fun _ hh ↦ (Finset.mem_filter.1 hh).2)]
    refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hh ↦ ⟨hh ▸ hv, hh⟩, And.right⟩
  rw [hfib, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Fin.sum_univ_two]

/-- Connected component of `G.endpoint e 0` after removing edge `e` from spanning edge set `T`. -/
noncomputable def treeCutSide {nv ne n : ℕ} (G : FinDualGraph nv ne n) (T : Finset (Fin ne))
    (e : Fin ne) : Finset (Fin nv) := by
  classical
  exact Finset.univ.filter fun v ↦
    Relation.ReflTransGen (G.toDualGraph.EdgeAdj (T.erase e)) (G.endpoint e 0) v

/-- Membership criterion for `treeCutSide G T e`: `v` lies on the `G.endpoint e 0` side of the
cut after removing `e` from `T`. -/
theorem mem_treeCutSide_iff {nv ne n : ℕ} (G : FinDualGraph nv ne n)
    (T : Finset (Fin ne)) (e : Fin ne) (v : Fin nv) :
    v ∈ treeCutSide G T e ↔
      Relation.ReflTransGen (G.toDualGraph.EdgeAdj (T.erase e)) (G.endpoint e 0) v := by
  classical
  simp [treeCutSide]

/-- Definitional expansion of `treeCutSide G T e` via `Finset.filter`. -/
theorem treeCutSide_def {nv ne n : ℕ} (G : FinDualGraph nv ne n) (T : Finset (Fin ne))
    (e : Fin ne) :
    treeCutSide G T e =
      @Finset.filter (Fin nv) (fun v ↦
        Relation.ReflTransGen (G.toDualGraph.EdgeAdj (T.erase e)) (G.endpoint e 0) v)
        (Classical.decPred _) Finset.univ := by
  ext v
  simp [mem_treeCutSide_iff]

private lemma endpoint_zero_mem_treeCutSide {nv ne n : ℕ} (G : FinDualGraph nv ne n)
    (T : Finset (Fin ne)) (e : Fin ne) : G.endpoint e 0 ∈ treeCutSide G T e := by
  rw [mem_treeCutSide_iff]

private lemma endpoint_mem_treeCutSide_iff_of_mem {nv ne n : ℕ} (G : FinDualGraph nv ne n)
    (T : Finset (Fin ne)) {e f : Fin ne} (hf : f ∈ T.erase e) :
    G.endpoint f 0 ∈ treeCutSide G T e ↔ G.endpoint f 1 ∈ treeCutSide G T e := by
  simp only [mem_treeCutSide_iff]
  constructor
  · intro h; exact h.tail ⟨f, hf, .inl ⟨rfl, rfl⟩⟩
  · intro h; exact h.tail ⟨f, hf, .inr ⟨rfl, rfl⟩⟩

private lemma endpoint_one_notMem_treeCutSide {nv ne n : ℕ} {G : FinDualGraph nv ne n}
    {T : Finset (Fin ne)} (hT : G.toDualGraph.IsSpanningTree T) {e : Fin ne} (he : e ∈ T) :
    G.endpoint e 1 ∉ treeCutSide G T e := by
  rw [mem_treeCutSide_iff]; intro hreach
  obtain ⟨p, hpsupp, hpbd, _⟩ := G.toDualGraph.exists_simpleChain_of_reach hreach
  let c : Fin ne → ℤ := p - Pi.single e 1
  have hcbd : c ∈ G.toDualGraph.firstHomology := by
    rw [mem_firstHomology_iff]
    change G.toDualGraph.boundaryMap (p - Pi.single e 1) = 0
    rw [map_sub, hpbd, G.toDualGraph.boundaryMap_single, sub_self]
  have hcsupp : ∀ f ∉ T, c f = 0 := fun f hf ↦ by
    have hfe : f ≠ e := fun h ↦ hf (h ▸ he)
    have hfTe : f ∉ T.erase e := fun h ↦ hf (Finset.mem_of_mem_erase h)
    simp [c, hpsupp f hfTe, hfe]
  have hc0 : c = 0 := ((isAcyclicEdgeSet_iff G.toDualGraph).1 hT.2) c hcbd hcsupp
  have hce : c e = 0 := congrFun hc0 e
  have hpe : p e = 0 := hpsupp e (Finset.notMem_erase e T)
  simp [c, hpe] at hce

/-- Canonical integral flow on a spanning tree `T` balancing a vertex target `target`. -/
noncomputable def treeFlowOfTarget {nv ne n : ℕ} (G : FinDualGraph nv ne n) (T : Finset (Fin ne))
    (target : Fin nv → ℤ) (e : Fin ne) : ℤ :=
  by
    classical
    exact if e ∈ T then ∑ v ∈ treeCutSide G T e, target v else 0

/-- On an edge `e ∈ T`, `treeFlowOfTarget G T target e` sums `target` over `treeCutSide G T e`. -/
theorem treeFlowOfTarget_eq_sum_of_mem {nv ne n : ℕ} (G : FinDualGraph nv ne n)
    (T : Finset (Fin ne)) (target : Fin nv → ℤ) {e : Fin ne} (he : e ∈ T) :
    treeFlowOfTarget G T target e = ∑ v ∈ treeCutSide G T e, target v := by
  classical
  simp only [treeFlowOfTarget]
  exact ite_eq_left he

/-- Outside `T`, `treeFlowOfTarget G T target e` vanishes. -/
theorem treeFlowOfTarget_eq_zero_of_notMem {nv ne n : ℕ} (G : FinDualGraph nv ne n)
    (T : Finset (Fin ne)) (target : Fin nv → ℤ) {e : Fin ne} (he : e ∉ T) :
    treeFlowOfTarget G T target e = 0 := by
  classical
  simp only [treeFlowOfTarget]
  exact ite_eq_right he

/-- Absolute value bound `|treeFlowOfTarget G T target e| ≤ ∑ v, |target v|`. -/
theorem natAbs_treeFlowOfTarget_le {nv ne n : ℕ} (G : FinDualGraph nv ne n) (T : Finset (Fin ne))
    (target : Fin nv → ℤ) (e : Fin ne) :
    (treeFlowOfTarget G T target e).natAbs ≤ ∑ v : Fin nv, (target v).natAbs := by
  by_cases he : e ∈ T
  · rw [treeFlowOfTarget_eq_sum_of_mem G T target he]
    refine (Int.natAbs_sum_le _ _).trans ?_
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · rw [treeFlowOfTarget_eq_zero_of_notMem G T target he]
    exact Nat.zero_le _

/-- Canonical integral tree edge flow for `(G, k, A)` across all edges of `G`. -/
@[expose] noncomputable def treeEdgeFlow {nv ne n : ℕ} (G : FinDualGraph nv ne n) (k : ℤ)
    (A : Fin n → ℤ) (e : Fin ne) : ℤ :=
  treeFlowOfTarget G Finset.univ (vertexFlowTarget G k A) e

/-- Definitional expansion of `treeEdgeFlow`. -/
theorem treeEdgeFlow_def {nv ne n : ℕ} (G : FinDualGraph nv ne n) (k : ℤ) (A : Fin n → ℤ)
    (e : Fin ne) :
    treeEdgeFlow G k A e = treeFlowOfTarget G Finset.univ (vertexFlowTarget G k A) e := rfl

/-- At `k = 0, A = 0`, the tree edge flow vanishes identically. -/
theorem treeEdgeFlow_zero {nv ne n : ℕ} (G : FinDualGraph nv ne n) (e : Fin ne) :
    treeEdgeFlow G 0 0 e = 0 := by
  classical
  simp [treeEdgeFlow, treeFlowOfTarget, vertexFlowTarget]

/-- Reversing `(k, A) ↦ (-k, -A)` negates `treeEdgeFlow`. -/
theorem treeEdgeFlow_neg {nv ne n : ℕ} (G : FinDualGraph nv ne n) (k : ℤ) (A : Fin n → ℤ)
    (e : Fin ne) : treeEdgeFlow G (-k) (-A) e = -treeEdgeFlow G k A e := by
  classical
  simp [treeEdgeFlow, treeFlowOfTarget, vertexFlowTarget_neg, Finset.sum_neg_distrib]

/-- Uniqueness of Kirchhoff flows supported on a spanning tree `T` over any commutative ring `R`. -/
theorem treeFlowOfTarget_unique {nv ne n : ℕ} (G : FinDualGraph nv ne n) {T : Finset (Fin ne)}
    (hT : G.toDualGraph.IsSpanningTree T) (target : Fin nv → ℤ)
    {R : Type*} [CommRing R] (w : Fin ne × Fin 2 → R)
    (hsupp : ∀ e ∉ T, w (e, 0) = 0 ∧ w (e, 1) = 0)
    (hedge : ∀ e : Fin ne, w (e, 0) + w (e, 1) = 0)
    (hvert : ∀ v : Fin nv,
      (∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 = v), w h) =
        (target v : R))
    (e : Fin ne) :
    w (e, 0) = (treeFlowOfTarget G T target e : R) ∧
      w (e, 1) = -(treeFlowOfTarget G T target e : R) := by
  classical
  by_cases he : e ∈ T
  · have hsumS := sum_filter_subset_eq G (treeCutSide G T e) w
    have hleft : (∑ v ∈ treeCutSide G T e, ∑ h ∈ Finset.univ.filter
        (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 = v), w h) =
        ∑ v ∈ treeCutSide G T e, (target v : R) :=
      Finset.sum_congr rfl fun v _ ↦ hvert v
    have hright : (∑ f : Fin ne, ((if G.endpoint f 0 ∈ treeCutSide G T e then w (f, 0) else 0) +
        (if G.endpoint f 1 ∈ treeCutSide G T e then w (f, 1) else 0))) = w (e, 0) := by
      rw [Finset.sum_eq_single e]
      · simp [endpoint_zero_mem_treeCutSide, endpoint_one_notMem_treeCutSide hT he]
      · intro f _ hfe
        by_cases hfT : f ∈ T
        · have hfTe : f ∈ T.erase e := Finset.mem_erase.2 ⟨hfe, hfT⟩
          by_cases hf0 : G.endpoint f 0 ∈ treeCutSide G T e
          · have hf1 := (endpoint_mem_treeCutSide_iff_of_mem G T hfTe).1 hf0
            simp [hf0, hf1, hedge f]
          · have hf1 : G.endpoint f 1 ∉ treeCutSide G T e := fun h ↦
              hf0 ((endpoint_mem_treeCutSide_iff_of_mem G T hfTe).2 h)
            simp [hf0, hf1]
        · simp [(hsupp f hfT).1, (hsupp f hfT).2]
      · intro hnot; exact absurd (Finset.mem_univ e) hnot
    have heq : w (e, 0) = ∑ v ∈ treeCutSide G T e, (target v : R) := by
      rw [← hright, ← hsumS, hleft]
    have htf : (treeFlowOfTarget G T target e : R) = ∑ v ∈ treeCutSide G T e, (target v : R) := by
      simp [treeFlowOfTarget, he]
    rw [htf]
    refine ⟨heq, ?_⟩
    have h1 := hedge e; linear_combination h1 - heq
  · have h0 := hsupp e he
    have htf : treeFlowOfTarget G T target e = 0 := by simp [treeFlowOfTarget, he]
    simp [htf, h0.1, h0.2]

/-- Existence of an integral Kirchhoff flow `treeFlowOfTarget G T target` supported on a spanning
tree `T` for any zero-sum vertex target `target`. -/
theorem treeFlowOfTarget_exists_solution {nv ne n : ℕ} (G : FinDualGraph nv ne n)
    {T : Finset (Fin ne)} (hT : G.toDualGraph.IsSpanningTree T)
    (target : Fin nv → ℤ) (hsum : (∑ v : Fin nv, target v) = 0) :
    (∀ e ∉ T, treeFlowOfTarget G T target e = 0) ∧
      ∀ v : Fin nv,
        (∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 = v),
          if h.2 = 0 then treeFlowOfTarget G T target h.1
          else -treeFlowOfTarget G T target h.1) = target v := by
  classical
  let v₀ : Fin nv := ⟨0, G.vertexPos⟩
  let c : Fin ne → ℤ := fun e ↦ -(∑ u : Fin nv, target u * hT.treePath v₀ u e)
  let w : Fin ne × Fin 2 → ℤ := fun h ↦ if h.2 = 0 then c h.1 else -c h.1
  have hsupp : ∀ e ∉ T, w (e, 0) = 0 ∧ w (e, 1) = 0 := fun e he ↦ by
    have hc0 : c e = 0 := by
      simp only [c, neg_eq_zero]
      exact Finset.sum_eq_zero fun u _ ↦ by
        rw [hT.treePath_eq_zero_of_notMem v₀ u he, mul_zero]
    simp [w, hc0]
  have hedge : ∀ e : Fin ne, w (e, 0) + w (e, 1) = 0 := fun e ↦ by simp [w]
  have hvert : ∀ v : Fin nv,
      (∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 = v), w h) =
        target v := fun v ↦ by
    have hbd_sum : G.toDualGraph.boundaryMap c =
        -(∑ u : Fin nv, target u • (Pi.single u (1 : ℤ) - Pi.single v₀ (1 : ℤ))) := by
      have hc_eq : c = -(∑ u : Fin nv, target u • hT.treePath v₀ u) := by
        ext e; simp [c, Finset.sum_apply]
      rw [hc_eq, map_neg, map_sum]
      congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [map_zsmul, hT.boundaryMap_treePath]
    have hbd_v := congrFun hbd_sum v
    rw [boundaryMap_apply] at hbd_v
    have hsum_target :
        (∑ u : Fin nv, (target u • (Pi.single u (1 : ℤ) - Pi.single v₀ (1 : ℤ) : Fin nv → ℤ)) v) =
          target v := by
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      by_cases hv : v = v₀
      · simp [hv, hsum]
      · simp [hv]
    have hbd_v' : ∑ e : Fin ne, ((if G.endpoint e 1 = v then c e else 0) -
        (if G.endpoint e 0 = v then c e else 0)) = -target v := by
      rw [hbd_v, Pi.neg_apply, Finset.sum_apply, hsum_target]
    rw [finDualGraph_endpoint_sum_eq_boundary G c v]
    have hneg : ∑ e : Fin ne, ((if G.endpoint e 0 = v then c e else 0) -
        (if G.endpoint e 1 = v then c e else 0)) =
        -(∑ e : Fin ne, ((if G.endpoint e 1 = v then c e else 0) -
          (if G.endpoint e 0 = v then c e else 0))) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hneg, hbd_v', neg_neg]
  have huniq : ∀ e : Fin ne, c e = treeFlowOfTarget G T target e := fun e ↦
    (treeFlowOfTarget_unique G hT target w hsupp hedge hvert e).1
  refine ⟨fun e he ↦ by classical simp [treeFlowOfTarget, he], fun v ↦ ?_⟩
  have heq : (fun h : Fin ne × Fin 2 ↦ if h.2 = 0 then treeFlowOfTarget G T target h.1
      else -treeFlowOfTarget G T target h.1) = w := by
    ext ⟨e, i⟩; fin_cases i <;> simp [w, huniq e]
  rw [heq]; exact hvert v

/-- When `firstBetti = 0`, the full edge set `Finset.univ` is a spanning tree of `G`. -/
theorem isSpanningTree_univ_of_firstBetti_eq_zero {nv ne n : ℕ} {G : FinDualGraph nv ne n}
    (hb : G.toDualGraph.firstBetti = 0) : G.toDualGraph.IsSpanningTree Finset.univ := by
  rw [isSpanningTree_iff_connected_card]
  refine ⟨G.toDualGraph.isConnectedEdgeSet_univ, ?_⟩
  have h1 := G.toDualGraph.firstBetti_add_card_vertex
  rw [hb, zero_add] at h1
  simpa using h1.symm

/-- On a tree (`firstBetti = 0`) with `k`-balanced `A`, `w` is admissible iff it agrees with
`treeEdgeFlow G k A` modulo `r`. -/
theorem isAdmissibleKModWeighting_iff_treeEdgeFlow {nv ne n : ℕ} {G : FinDualGraph nv ne n}
    (hb : G.toDualGraph.firstBetti = 0) (r : ℕ) {k : ℤ} {A : Fin n → ℤ}
    (hbal : IsKBalancedRamification G.toDualGraph.arithmeticGenus n k A)
    (w : Fin ne × Fin 2 → ZMod r) :
    IsAdmissibleKModWeighting G r k A w ↔
      ∀ e : Fin ne, w (e, 0) = (treeEdgeFlow G k A e : ZMod r) ∧
        w (e, 1) = -(treeEdgeFlow G k A e : ZMod r) := by
  have hT := isSpanningTree_univ_of_firstBetti_eq_zero hb
  constructor
  · intro ⟨hedge, hvert⟩ e
    have hvert' : ∀ v : Fin nv,
        (∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 = v), w h) =
          (vertexFlowTarget G k A v : ZMod r) := hvert
    exact treeFlowOfTarget_unique G hT (vertexFlowTarget G k A) w
      (fun _ hnot ↦ absurd (Finset.mem_univ _) hnot) hedge hvert' e
  · intro hw
    have hex := treeFlowOfTarget_exists_solution G hT (vertexFlowTarget G k A)
      (sum_vertexFlowTarget_eq_zero G hbal)
    refine ⟨fun e ↦ by rw [(hw e).1, (hw e).2, add_neg_cancel], fun v ↦ ?_⟩
    have hv := hex.2 v
    have hvz := congrArg (Int.cast (R := ZMod r)) hv
    rw [Int.cast_sum] at hvz
    rw [← hvz]
    refine Finset.sum_congr rfl fun ⟨e, i⟩ _ ↦ ?_
    fin_cases i <;> simp [(hw e).1, (hw e).2, treeEdgeFlow]

/-- A tree (`firstBetti = 0`) with `k`-balanced `A` has exactly one admissible mod-`r`
weighting. -/
theorem card_admissibleKModWeightings_of_firstBetti_zero {nv ne n : ℕ}
    {G : FinDualGraph nv ne n} (hb : G.toDualGraph.firstBetti = 0) (r : ℕ) [NeZero r]
    {k : ℤ} {A : Fin n → ℤ}
    (hbal : IsKBalancedRamification G.toDualGraph.arithmeticGenus n k A) :
    (admissibleKModWeightings G r k A).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨fun h ↦ if h.2 = 0 then (treeEdgeFlow G k A h.1 : ZMod r)
    else -(treeEdgeFlow G k A h.1 : ZMod r), ?_⟩
  ext w
  simp only [mem_admissibleKModWeightings_iff, Finset.mem_singleton,
    isAdmissibleKModWeighting_iff_treeEdgeFlow hb r hbal]
  constructor
  · intro hw; ext ⟨e, i⟩; fin_cases i <;> simp [(hw e).1, (hw e).2]
  · intro hw e; subst hw; simp

/-- Every edge of a tree (`firstBetti = 0`) is a bridge. -/
theorem finDualGraph_isBridge_of_firstBetti_zero {nv ne n : ℕ} {G : FinDualGraph nv ne n}
    (hb : G.toDualGraph.firstBetti = 0) (e : Fin ne) : G.toDualGraph.IsBridge e := by
  classical
  have hT := isSpanningTree_univ_of_firstBetti_eq_zero hb
  rw [isBridge_iff_exists_sep]
  refine ⟨fun v ↦ decide (v ∈ treeCutSide G Finset.univ e), ?_, ?_⟩
  · have h0 := endpoint_zero_mem_treeCutSide G Finset.univ e
    have h1 := endpoint_one_notMem_treeCutSide hT (Finset.mem_univ e)
    simp [h0, h1]
  · intro e' he'
    have hmem : e' ∈ (Finset.univ : Finset (Fin ne)).erase e :=
      Finset.mem_erase.2 ⟨he', Finset.mem_univ _⟩
    simp [endpoint_mem_treeCutSide_iff_of_mem G Finset.univ hmem]

/-- Exact parameterization of all admissible mod-`r` weightings on any 1-loop graph (`firstBetti =
1`) via a base spanning-tree flow `u` and fundamental cycle `γ` (`γ e ∈ {-1, 0, 1}`). -/
theorem oneLoopWeightingEquiv_data {nv ne n : ℕ} {G : FinDualGraph nv ne n}
    (hb : G.toDualGraph.firstBetti = 1) {k : ℤ} {A : Fin n → ℤ}
    (hbal : IsKBalancedRamification G.toDualGraph.arithmeticGenus n k A) :
    ∃ (e₀ : Fin ne) (u γ : Fin ne → ℤ),
      γ e₀ = 1 ∧ (∀ e, γ e = -1 ∨ γ e = 0 ∨ γ e = 1) ∧
      (∀ e, (treeCutSide G (Finset.univ.erase e₀) e).card ≤ nv) ∧
      (∀ e, u e = treeFlowOfTarget G (Finset.univ.erase e₀) (vertexFlowTarget G k A) e) ∧
      ∀ (r : ℕ) [NeZero r] (w : Fin ne × Fin 2 → ZMod r),
        IsAdmissibleKModWeighting G r k A w ↔
          ∃ a : ZMod r, ∀ e : Fin ne,
            w (e, 0) = (u e : ZMod r) + a * (γ e : ZMod r) ∧
              w (e, 1) = -((u e : ZMod r) + a * (γ e : ZMod r)) := by
  classical
  obtain ⟨T, hT⟩ := G.toDualGraph.exists_spanningTree
  have hc : Tᶜ.card = 1 := by rw [hT.compl_card_eq, hb]
  obtain ⟨e₀, he₀c⟩ := Finset.card_eq_one.1 hc
  have he₀ : e₀ ∉ T := by
    have : e₀ ∈ Tᶜ := he₀c ▸ Finset.mem_singleton_self e₀
    simpa using this
  have hT_eq : T = Finset.univ.erase e₀ := by
    ext e; constructor
    · intro he; exact Finset.mem_erase.2 ⟨fun h ↦ he₀ (h ▸ he), Finset.mem_univ _⟩
    · intro he
      by_contra hnot
      have hmem : e ∈ Tᶜ := by simpa using hnot
      rw [he₀c, Finset.mem_singleton] at hmem
      exact (Finset.mem_erase.1 he).1 hmem
  subst hT_eq
  let γ : Fin ne → ℤ := (hT.fundamentalCycle e₀ he₀).1
  let u : Fin ne → ℤ := treeFlowOfTarget G (Finset.univ.erase e₀) (vertexFlowTarget G k A)
  have hex := treeFlowOfTarget_exists_solution G hT (vertexFlowTarget G k A)
    (sum_vertexFlowTarget_eq_zero G hbal)
  have hγ_bd : G.toDualGraph.boundaryMap γ = 0 :=
    (mem_firstHomology_iff G.toDualGraph).1 (hT.fundamentalCycle e₀ he₀).2
  refine ⟨e₀, u, γ, hT.fundamentalCycle_apply_self e₀ he₀,
    fun e ↦ hT.fundamentalCycle_coeff_mem e₀ he₀ e,
    fun e ↦ (Finset.card_le_univ _).trans_eq (Fintype.card_fin nv), fun e ↦ rfl, fun r _ w ↦ ?_⟩
  constructor
  · intro ⟨hedge, hvert⟩
    refine ⟨w (e₀, 0), fun e ↦ ?_⟩
    let a := w (e₀, 0)
    let w' : Fin ne × Fin 2 → ZMod r := fun h ↦
      w h - if h.2 = 0 then a * (γ h.1 : ZMod r) else -a * (γ h.1 : ZMod r)
    have hsupp' : ∀ f ∉ Finset.univ.erase e₀, w' (f, 0) = 0 ∧ w' (f, 1) = 0 := by
      intro f hf
      have hfe : f = e₀ := by simpa using hf
      rw [hfe]
      have hγe : γ e₀ = 1 := hT.fundamentalCycle_apply_self e₀ he₀
      have hw1 : w (e₀, 1) = -a := eq_neg_of_add_eq_zero_right (hedge e₀)
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp [w', a, hγe, hw1, h10]
    have hedge' : ∀ f : Fin ne, w' (f, 0) + w' (f, 1) = 0 := fun f ↦ by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [w', ↓reduceIte, ite_eq_right h10]
      have h := hedge f; linear_combination h
    have hvert' : ∀ v : Fin nv,
        (∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 = v), w' h) =
          (vertexFlowTarget G k A v : ZMod r) := fun v ↦ by
      have hγ_v : (∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 = v),
          if h.2 = 0 then a * (γ h.1 : ZMod r) else -a * (γ h.1 : ZMod r)) = 0 := by
        have hsum_eq : (∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 = v),
            if h.2 = 0 then a * (γ h.1 : ZMod r) else -a * (γ h.1 : ZMod r)) =
            a * ∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 = v),
              ((if h.2 = 0 then γ h.1 else -γ h.1 : ℤ) : ZMod r) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ⟨f, i⟩ _ ↦ ?_
          fin_cases i <;> simp [mul_neg]
        rw [hsum_eq]
        have hbd0 := congrArg (Int.cast (R := ZMod r)) (congrFun hγ_bd v)
        rw [boundaryMap_apply, Pi.zero_apply, Int.cast_zero, Int.cast_sum] at hbd0
        have heq_bd : (∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 = v),
            ((if h.2 = 0 then γ h.1 else -γ h.1 : ℤ) : ZMod r)) =
            -(∑ f : Fin ne, (((if G.endpoint f 1 = v then γ f else 0) -
              (if G.endpoint f 0 = v then γ f else 0) : ℤ) : ZMod r)) := by
          have hfin := congrArg (Int.cast (R := ZMod r))
            (finDualGraph_endpoint_sum_eq_boundary G γ v)
          rw [Int.cast_sum, Int.cast_sum] at hfin
          rw [hfin, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          simp only [← Int.cast_neg]; congr 1; ring
        rw [heq_bd, hbd0, neg_zero, mul_zero]
      simp only [w', Finset.sum_sub_distrib, hγ_v, sub_zero, hvert v]
    have huniq := treeFlowOfTarget_unique G hT (vertexFlowTarget G k A) w' hsupp' hedge' hvert' e
    have hw0 := huniq.1
    simp only [w', ↓reduceIte] at hw0
    have h0 : w (e, 0) = (u e : ZMod r) + a * (γ e : ZMod r) := by
      linear_combination hw0
    refine ⟨h0, ?_⟩
    have he := hedge e; linear_combination he - h0
  · rintro ⟨a, hw⟩
    refine ⟨fun e ↦ by rw [(hw e).1, (hw e).2, add_neg_cancel], fun v ↦ ?_⟩
    have h1 : (∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 = v), w h) =
        (∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 = v),
          ((if h.2 = 0 then u h.1 else -u h.1 : ℤ) : ZMod r)) +
        a * (∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 = v),
          ((if h.2 = 0 then γ h.1 else -γ h.1 : ℤ) : ZMod r)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨f, i⟩ _ ↦ ?_
      fin_cases i
      · simp [(hw f).1]
      · simp [(hw f).2]; ring
    have hu_v := congrArg (Int.cast (R := ZMod r)) (hex.2 v)
    rw [Int.cast_sum] at hu_v
    have hbd0 := congrArg (Int.cast (R := ZMod r)) (congrFun hγ_bd v)
    rw [boundaryMap_apply, Pi.zero_apply, Int.cast_zero, Int.cast_sum] at hbd0
    have hγ_v : (∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 = v),
        ((if h.2 = 0 then γ h.1 else -γ h.1 : ℤ) : ZMod r)) = 0 := by
      have hfin := congrArg (Int.cast (R := ZMod r))
        (finDualGraph_endpoint_sum_eq_boundary G γ v)
      rw [Int.cast_sum, Int.cast_sum] at hfin
      rw [hfin]
      rw [show (∑ x : Fin ne, (((if G.endpoint x 0 = v then γ x else 0) -
          (if G.endpoint x 1 = v then γ x else 0) : ℤ) : ZMod r)) =
          -(∑ x : Fin ne, (((if G.endpoint x 1 = v then γ x else 0) -
            (if G.endpoint x 0 = v then γ x else 0) : ℤ) : ZMod r)) by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [← Int.cast_neg]; congr 1; ring]
      rw [hbd0, neg_zero]
    rw [h1, hu_v, hγ_v, mul_zero, add_zero]

end TreeAndOneLoopFlows

/-! ### 3. 1-loop Bernoulli summation polynomials, Pixton's cycle, and Lagrange evaluation -/

section BernoulliAndPixtonCycle

open Polynomial

private lemma natDegree_bernoulli_le (n : ℕ) : (Polynomial.bernoulli n).natDegree ≤ n := by
  rw [Polynomial.bernoulli_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

private lemma bernoulli_neg_nat_sub_eq (t C : ℕ) :
    ((Polynomial.bernoulli (t + 1)).eval (-(C : ℚ)) - _root_.bernoulli (t + 1)) *
        ((t + 1 : ℚ)⁻¹) =
      -∑ b ∈ Finset.Icc 1 C, (-(b : ℚ)) ^ t := by
  induction C with
  | zero => simp [Polynomial.bernoulli_eval_zero]
  | succ C ih =>
    have hstep := Polynomial.bernoulli_eval_one_add (t + 1) (-((C + 1 : ℕ) : ℚ))
    have h1 : (1 : ℚ) + -((C + 1 : ℕ) : ℚ) = -(C : ℚ) := by push_cast; ring
    rw [h1] at hstep
    have hdiff : ((Polynomial.bernoulli (t + 1)).eval (-((C + 1 : ℕ) : ℚ)) -
        _root_.bernoulli (t + 1)) * (t + 1 : ℚ)⁻¹ =
        ((Polynomial.bernoulli (t + 1)).eval (-(C : ℚ)) - _root_.bernoulli (t + 1)) *
          (t + 1 : ℚ)⁻¹ - (-((C + 1 : ℕ) : ℚ)) ^ t := by
      have hne : (t + 1 : ℚ) ≠ 0 := by positivity
      have hnat : ((t + 1 : ℕ) : ℚ) * (-((C + 1 : ℕ) : ℚ)) ^ (t + 1 - 1) =
          (t + 1 : ℚ) * (-((C + 1 : ℕ) : ℚ)) ^ t := by simp
      rw [hstep, hnat]; field_simp [hne]; ring
    rw [hdiff, ih, Finset.sum_Icc_succ_top (by omega)]
    push_cast; ring

private noncomputable def oneLoopEdgeBivarPoly {m : ℕ} (c p : Fin m → ℕ) :
    Polynomial (Polynomial ℚ) :=
  ∏ k : Fin m, ((Polynomial.X + Polynomial.C (Polynomial.C (c k : ℚ))) *
    (Polynomial.C Polynomial.X - Polynomial.X - Polynomial.C (Polynomial.C (c k : ℚ)))) ^ (p k)

private lemma oneLoopEdgeBivarPoly_eval {m : ℕ} (c p : Fin m → ℕ) (r a : ℚ) :
    ((oneLoopEdgeBivarPoly c p).eval (Polynomial.C a)).eval r =
      ∏ k : Fin m, ((a + (c k : ℚ)) * (r - a - (c k : ℚ))) ^ (p k) := by
  simp only [oneLoopEdgeBivarPoly, Polynomial.eval_prod, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]

private def bivarTotalDegBound (f : Polynomial (Polynomial ℚ)) (d : ℕ) : Prop :=
  ∀ t ∈ f.support, (f.coeff t).natDegree + t ≤ d

private lemma bivarTotalDegBound_one : bivarTotalDegBound 1 0 := by
  intro t ht
  rw [Polynomial.mem_support_iff] at ht
  have ht0 : t = 0 := by
    by_contra hne
    exact ht (by simp [Polynomial.coeff_one, hne])
  subst ht0
  simp

private lemma bivarTotalDegBound_mul {f g : Polynomial (Polynomial ℚ)} {d₁ d₂ : ℕ}
    (hf : bivarTotalDegBound f d₁) (hg : bivarTotalDegBound g d₂) :
    bivarTotalDegBound (f * g) (d₁ + d₂) := by
  classical
  intro t ht
  rw [Polynomial.mem_support_iff, Polynomial.coeff_mul] at ht
  obtain ⟨⟨a₀, b₀⟩, hab₀, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  have ha₀ : a₀ ∈ f.support := Polynomial.mem_support_iff.2 (left_ne_zero_of_mul hnz)
  have hb₀ : b₀ ∈ g.support := Polynomial.mem_support_iff.2 (right_ne_zero_of_mul hnz)
  have ht_le : t ≤ d₁ + d₂ := by
    have := (Finset.mem_antidiagonal.1 hab₀)
    have := hf a₀ ha₀
    have := hg b₀ hb₀
    omega
  rw [Polynomial.coeff_mul]
  have hdeg : (∑ ab ∈ Finset.antidiagonal t, f.coeff ab.1 * g.coeff ab.2).natDegree ≤
      d₁ + d₂ - t := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun ab hab ↦ ?_
    rcases ab with ⟨a, b⟩
    dsimp only
    have hab' : a + b = t := Finset.mem_antidiagonal.1 hab
    by_cases hfa : f.coeff a = 0
    · simp [hfa]
    · by_cases hgb : g.coeff b = 0
      · simp [hgb]
      · have ha := hf a (Polynomial.mem_support_iff.2 hfa)
        have hb := hg b (Polynomial.mem_support_iff.2 hgb)
        exact Polynomial.natDegree_mul_le.trans (by omega)
  omega

private lemma bivarTotalDegBound_pow {f : Polynomial (Polynomial ℚ)} {d : ℕ}
    (hf : bivarTotalDegBound f d) (p : ℕ) : bivarTotalDegBound (f ^ p) (d * p) := by
  induction p with
  | zero => simpa using bivarTotalDegBound_one
  | succ p ih =>
    rw [pow_succ, Nat.mul_succ]
    exact bivarTotalDegBound_mul ih hf

private lemma bivarTotalDegBound_factor1 (c : ℕ) :
    bivarTotalDegBound (Polynomial.X + Polynomial.C (Polynomial.C (c : ℚ))) 1 := by
  intro t ht
  rw [Polynomial.mem_support_iff] at ht
  rcases t with _ | _ | t
  · simp
  · simp
  · have hdeg : (Polynomial.X + Polynomial.C (Polynomial.C (c : ℚ))).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp)
    exact absurd (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))) ht

private lemma bivarTotalDegBound_factor2 (c : ℕ) :
    bivarTotalDegBound
      (Polynomial.C Polynomial.X - Polynomial.X - Polynomial.C (Polynomial.C (c : ℚ))) 1 := by
  intro t ht
  rw [Polynomial.mem_support_iff] at ht
  rcases t with _ | _ | t
  · simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_X_zero, sub_zero]
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  · simp only [Polynomial.coeff_sub, Polynomial.coeff_C_succ, zero_sub]
    simp
  · have hdeg : (Polynomial.C Polynomial.X - Polynomial.X -
        Polynomial.C (Polynomial.C (c : ℚ))).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans <| max_le
        ((Polynomial.natDegree_sub_le _ _).trans (by simp)) (by simp)
    exact absurd (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))) ht

private lemma natDegree_add_natDegree_oneLoopEdgeBivarPoly {m : ℕ} (c p : Fin m → ℕ) :
    ∀ t ∈ (oneLoopEdgeBivarPoly c p).support,
      ((oneLoopEdgeBivarPoly c p).coeff t).natDegree + t ≤ 2 * ∑ k : Fin m, p k := by
  have hgen : ∀ s : Finset (Fin m),
      bivarTotalDegBound
        (∏ k ∈ s, ((Polynomial.X + Polynomial.C (Polynomial.C (c k : ℚ))) *
          (Polynomial.C Polynomial.X - Polynomial.X -
            Polynomial.C (Polynomial.C (c k : ℚ)))) ^ (p k))
        (2 * ∑ k ∈ s, p k) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using bivarTotalDegBound_one
    | @insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk, Nat.mul_add]
      have hfac := bivarTotalDegBound_pow
        (bivarTotalDegBound_mul (bivarTotalDegBound_factor1 (c k))
          (bivarTotalDegBound_factor2 (c k))) (p k)
      simpa only [one_add_one_eq_two, add_comm] using bivarTotalDegBound_mul hfac ih
  exact hgen Finset.univ

private noncomputable def oneLoopMainPoly {m : ℕ} (c p : Fin m → ℕ) : Polynomial ℚ :=
  let C : ℕ := (Finset.univ : Finset (Fin m)).sup c
  let F := oneLoopEdgeBivarPoly c p
  ∑ t ∈ F.support, F.coeff t *
    (((Polynomial.bernoulli (t + 1)).comp (Polynomial.X - Polynomial.C (C : ℚ)) -
      Polynomial.C (_root_.bernoulli (t + 1))) * Polynomial.C ((t + 1 : ℚ)⁻¹))

private noncomputable def oneLoopBdryFactor (b ck : ℕ) : Polynomial ℚ :=
  if b ≤ ck then
    Polynomial.C ((ck : ℤ) - (b : ℤ) : ℚ) *
      (Polynomial.X - Polynomial.C ((ck : ℤ) - (b : ℤ) : ℚ))
  else
    (Polynomial.X - Polynomial.C ((b : ℤ) - (ck : ℤ) : ℚ)) *
      Polynomial.C ((b : ℤ) - (ck : ℤ) : ℚ)

private noncomputable def oneLoopBdryPoly {m : ℕ} (c p : Fin m → ℕ) : Polynomial ℚ :=
  let C : ℕ := (Finset.univ : Finset (Fin m)).sup c
  ∑ b ∈ Finset.Icc 1 C, ∏ k : Fin m, (oneLoopBdryFactor b (c k)) ^ (p k)

private lemma oneLoopBdryFactor_eval_zero (b ck : ℕ) :
    (oneLoopBdryFactor b ck).eval 0 =
      ((-(b : ℚ) + (ck : ℚ)) * ((b : ℚ) - (ck : ℚ))) := by
  unfold oneLoopBdryFactor
  split_ifs <;> simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Int.cast_natCast] <;> ring

private lemma oneLoopMainPoly_add_bdryPoly_eval_zero {m : ℕ} (c p : Fin m → ℕ) :
    (oneLoopMainPoly c p + oneLoopBdryPoly c p).eval 0 = 0 := by
  let C : ℕ := (Finset.univ : Finset (Fin m)).sup c
  let F := oneLoopEdgeBivarPoly c p
  have hmain : (oneLoopMainPoly c p).eval 0 =
      -∑ b ∈ Finset.Icc 1 C, ∏ k : Fin m,
        ((-(b : ℚ) + (c k : ℚ)) * ((b : ℚ) - (c k : ℚ))) ^ (p k) := by
    simp only [oneLoopMainPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub]
    have hterm : ∀ t ∈ F.support,
        (F.coeff t).eval 0 *
          (((Polynomial.bernoulli (t + 1)).eval (-(C : ℚ)) - _root_.bernoulli (t + 1)) *
            (t + 1 : ℚ)⁻¹) =
          -(∑ b ∈ Finset.Icc 1 C, (F.coeff t).eval 0 * (-(b : ℚ)) ^ t) := fun t _ ↦ by
      rw [bernoulli_neg_nat_sub_eq t C, mul_neg, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hev := oneLoopEdgeBivarPoly_eval c p 0 (-(b : ℚ))
    have heq : (∑ t ∈ F.support, (F.coeff t).eval 0 * (-(b : ℚ)) ^ t) =
        ((F.eval (Polynomial.C (-(b : ℚ)))).eval 0) := by
      conv_rhs =>
        rw [Polynomial.as_sum_support F, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [Polynomial.eval_monomial, Polynomial.eval_pow, Polynomial.eval_mul]
    rw [heq, hev]
    refine Finset.prod_congr rfl fun k _ ↦ by ring
  have hbdry : (oneLoopBdryPoly c p).eval 0 =
      ∑ b ∈ Finset.Icc 1 C, ∏ k : Fin m,
        ((-(b : ℚ) + (c k : ℚ)) * ((b : ℚ) - (c k : ℚ))) ^ (p k) := by
    simp only [oneLoopBdryPoly, Polynomial.eval_finsetSum, Polynomial.eval_prod,
      Polynomial.eval_pow, oneLoopBdryFactor_eval_zero]
    rfl
  rw [Polynomial.eval_add, hmain, hbdry, neg_add_cancel]

/-- Explicit Bernoulli/Faulhaber polynomial `P(r) ∈ ℚ[X]` for 1-loop weighted sums
`r⁻¹ ∑_{a ∈ ZMod r} ∏_k ((a + c_k).val * (-(a + c_k)).val)^{p_k}` valid for all `r > sup c`. -/
noncomputable def oneLoopBernoulliSumPoly {m : ℕ} (c p : Fin m → ℕ) : Polynomial ℚ :=
  (oneLoopMainPoly c p + oneLoopBdryPoly c p).divX

/-- Degree upper bound `(oneLoopBernoulliSumPoly c p).natDegree ≤ 2 * ∑ k, p k`. -/
theorem natDegree_oneLoopBernoulliSumPoly_le {m : ℕ} (c p : Fin m → ℕ) :
    (oneLoopBernoulliSumPoly c p).natDegree ≤ 2 * ∑ k : Fin m, p k := by
  rw [oneLoopBernoulliSumPoly, Polynomial.natDegree_divX_eq_natDegree_tsub_one]
  refine Nat.sub_le_of_le_add ?_
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t ht ↦ ?_
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := natDegree_add_natDegree_oneLoopEdgeBivarPoly c p t ht
    have h2 : (((Polynomial.bernoulli (t + 1)).comp
        (Polynomial.X - Polynomial.C ((Finset.univ.sup c : ℕ) : ℚ)) -
        Polynomial.C (_root_.bernoulli (t + 1))) * Polynomial.C ((t + 1 : ℚ)⁻¹)).natDegree ≤
        t + 1 := by
      refine Polynomial.natDegree_mul_le.trans ?_
      have hc : (Polynomial.C ((t + 1 : ℚ)⁻¹)).natDegree = 0 := Polynomial.natDegree_C _
      have hs : ((Polynomial.bernoulli (t + 1)).comp
          (Polynomial.X - Polynomial.C ((Finset.univ.sup c : ℕ) : ℚ)) -
          Polynomial.C (_root_.bernoulli (t + 1))).natDegree ≤ t + 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
        refine Polynomial.natDegree_comp_le.trans ?_
        have hb := natDegree_bernoulli_le (t + 1)
        have hl : (Polynomial.X - Polynomial.C ((Finset.univ.sup c : ℕ) : ℚ)).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
        nlinarith
      omega
    omega
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ ↦ ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hsum : ∑ k : Fin m, ((oneLoopBdryFactor b (c k)) ^ p k).natDegree ≤
        ∑ k : Fin m, p k := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      refine (Polynomial.natDegree_pow_le).trans ?_
      have hbf : (oneLoopBdryFactor b (c k)).natDegree ≤ 1 := by
        unfold oneLoopBdryFactor
        split_ifs
        · refine Polynomial.natDegree_mul_le.trans ?_
          have hC1 : (Polynomial.C ((c k : ℤ) - (b : ℤ) : ℚ)).natDegree = 0 :=
            Polynomial.natDegree_C _
          have hlin : (Polynomial.X - Polynomial.C ((c k : ℤ) - (b : ℤ) : ℚ)).natDegree ≤ 1 :=
            (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by rw [hC1]; omega))
          omega
        · refine Polynomial.natDegree_mul_le.trans ?_
          have hC1 : (Polynomial.C ((b : ℤ) - (c k : ℤ) : ℚ)).natDegree = 0 :=
            Polynomial.natDegree_C _
          have hlin : (Polynomial.X - Polynomial.C ((b : ℤ) - (c k : ℤ) : ℚ)).natDegree ≤ 1 :=
            (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by rw [hC1]; omega))
          omega
      exact (Nat.mul_le_mul_left (p k) hbf).trans_eq (mul_one _)
    exact hsum.trans (by omega)

/-- For all `r > sup c`, `oneLoopBernoulliSumPoly c p` evaluates at `r` to the exact normalized
mod-`r` 1-loop edge-factor average. -/
theorem eval_oneLoopBernoulliSumPoly_eq {m : ℕ} (c p : Fin m → ℕ)
    {r : ℕ} [NeZero r] (hr : (Finset.univ : Finset (Fin m)).sup c < r) :
    (oneLoopBernoulliSumPoly c p).eval (r : ℚ) =
      (r : ℚ)⁻¹ * ∑ a : ZMod r,
        ∏ k : Fin m,
          (((a + (c k : ZMod r)).val : ℚ) * ((-(a + (c k : ZMod r))).val : ℚ)) ^ (p k) := by
  let C : ℕ := (Finset.univ : Finset (Fin m)).sup c
  let F := oneLoopEdgeBivarPoly c p
  have hrpos : 0 < r := NeZero.pos r
  have hrq : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hrpos.ne'
  have hmul : (oneLoopBernoulliSumPoly c p).eval (r : ℚ) * (r : ℚ) =
      (oneLoopMainPoly c p + oneLoopBdryPoly c p).eval (r : ℚ) := by
    have hdiv := Polynomial.divX_mul_X_add (oneLoopMainPoly c p + oneLoopBdryPoly c p)
    have hc0 : (oneLoopMainPoly c p + oneLoopBdryPoly c p).coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact oneLoopMainPoly_add_bdryPoly_eval_zero c p
    rw [hc0, map_zero, add_zero] at hdiv
    have hev := congrArg (Polynomial.eval (r : ℚ)) hdiv
    simpa [oneLoopBernoulliSumPoly] using hev
  have hsum_zmod : (∑ a : ZMod r,
      ∏ k : Fin m,
        (((a + (c k : ZMod r)).val : ℚ) * ((-(a + (c k : ZMod r))).val : ℚ)) ^ (p k)) =
      ∑ a ∈ Finset.range r,
        ∏ k : Fin m,
          ((((a : ZMod r) + (c k : ZMod r)).val : ℚ) *
            ((-((a : ZMod r) + (c k : ZMod r))).val : ℚ)) ^ (p k) := by
    rw [← Fin.sum_univ_eq_sum_range]
    symm
    refine Finset.sum_bij (fun a _ ↦ (a : ZMod r)) (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ a₂ _ h ↦ Fin.ext (by
        have hv := congrArg ZMod.val h
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt a₁.isLt,
          Nat.mod_eq_of_lt a₂.isLt] using hv))
      (fun x _ ↦ ⟨⟨x.val, ZMod.val_lt x⟩, Finset.mem_univ _, by simp⟩)
      fun _ _ ↦ rfl
  have hsplit : (∑ a ∈ Finset.range r,
      ∏ k : Fin m,
        ((((a : ZMod r) + (c k : ZMod r)).val : ℚ) *
          ((-((a : ZMod r) + (c k : ZMod r))).val : ℚ)) ^ (p k)) =
      (∑ a ∈ Finset.range (r - C),
        ∏ k : Fin m,
          ((((a : ZMod r) + (c k : ZMod r)).val : ℚ) *
            ((-((a : ZMod r) + (c k : ZMod r))).val : ℚ)) ^ (p k)) +
      (∑ b ∈ Finset.Icc 1 C,
        ∏ k : Fin m,
          (((((r - b : ℕ) : ZMod r) + (c k : ZMod r)).val : ℚ) *
            ((-(((r - b : ℕ) : ZMod r) + (c k : ZMod r))).val : ℚ)) ^ (p k)) := by
    have hrC : r - C ≤ r := Nat.sub_le _ _
    rw [← Finset.sum_range_add_sum_Ico _ hrC]
    congr 1
    symm
    refine Finset.sum_bij (fun b _ ↦ r - b) (fun b hb ↦ by
      rw [Finset.mem_Icc] at hb; rw [Finset.mem_Ico]; omega)
      (fun b₁ hb₁ b₂ hb₂ h ↦ by
        rw [Finset.mem_Icc] at hb₁ hb₂; omega)
      (fun a ha ↦ by
        rw [Finset.mem_Ico] at ha
        exact ⟨r - a, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩)
      fun _ _ ↦ rfl
  have hmain_eq : (∑ a ∈ Finset.range (r - C),
      ∏ k : Fin m,
        ((((a : ZMod r) + (c k : ZMod r)).val : ℚ) *
          ((-((a : ZMod r) + (c k : ZMod r))).val : ℚ)) ^ (p k)) =
      (oneLoopMainPoly c p).eval (r : ℚ) := by
    have hterm_a : ∀ a ∈ Finset.range (r - C),
        (∏ k : Fin m,
          ((((a : ZMod r) + (c k : ZMod r)).val : ℚ) *
            ((-((a : ZMod r) + (c k : ZMod r))).val : ℚ)) ^ (p k)) =
          ((F.eval (Polynomial.C (a : ℚ))).eval (r : ℚ)) := fun a ha ↦ by
      rw [Finset.mem_range] at ha
      rw [oneLoopEdgeBivarPoly_eval]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      congr 1
      have hck : c k ≤ C := Finset.le_sup (Finset.mem_univ k)
      have hlt : a + c k < r := by omega
      have hcast : (a : ZMod r) + (c k : ZMod r) = ((a + c k : ℕ) : ZMod r) := by push_cast; rfl
      rw [hcast]
      have hval : (((a + c k : ℕ) : ZMod r).val) = a + c k := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      by_cases hz : a + c k = 0
      · have hz' : ((a + c k : ℕ) : ZMod r) = 0 := by simp [hz]
        have ha0 : a = 0 := by omega
        have hck0 : c k = 0 := by omega
        rw [hz', neg_zero, ZMod.val_zero]
        simp [ha0, hck0]
      · have hne0 : ((a + c k : ℕ) : ZMod r) ≠ 0 := by
          intro h0
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_zero, hval] at hv
          exact hz hv
        have hneg : (-((a + c k : ℕ) : ZMod r)).val = r - (a + c k) := by
          rw [ZMod.neg_val, ite_eq_right hne0, hval]
        rw [hval, hneg, Nat.cast_sub hlt.le]
        push_cast; ring
    rw [Finset.sum_congr rfl hterm_a]
    have hpoly_a : ∀ a ∈ Finset.range (r - C),
        ((F.eval (Polynomial.C (a : ℚ))).eval (r : ℚ)) =
          ∑ t ∈ F.support, (F.coeff t).eval (r : ℚ) * (a : ℚ) ^ t := fun a _ ↦ by
      conv_lhs =>
        rw [Polynomial.as_sum_support F, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [Polynomial.eval_monomial, Polynomial.eval_pow, Polynomial.eval_mul]
    rw [Finset.sum_congr rfl hpoly_a, Finset.sum_comm]
    simp only [oneLoopMainPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    have hbern := Polynomial.sum_range_pow_eq_bernoulli_sub (r - C) t
    have hne : (t + 1 : ℚ) ≠ 0 := by positivity
    have hrC : ((r - C : ℕ) : ℚ) = (r : ℚ) - (C : ℚ) := Nat.cast_sub hr.le
    rw [hrC] at hbern
    rw [← hbern]
    field_simp [hne]
  have hbdry_eq : (∑ b ∈ Finset.Icc 1 C,
      ∏ k : Fin m,
        (((((r - b : ℕ) : ZMod r) + (c k : ZMod r)).val : ℚ) *
          ((-(((r - b : ℕ) : ZMod r) + (c k : ZMod r))).val : ℚ)) ^ (p k)) =
      (oneLoopBdryPoly c p).eval (r : ℚ) := by
    simp only [oneLoopBdryPoly, Polynomial.eval_finsetSum, Polynomial.eval_prod,
      Polynomial.eval_pow]
    refine Finset.sum_congr rfl fun b hb ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    congr 1
    rw [Finset.mem_Icc] at hb
    have hck : c k ≤ C := Finset.le_sup (Finset.mem_univ k)
    have hsum_cast : ((r - b : ℕ) : ZMod r) + (c k : ZMod r) =
        ((r - b + c k : ℕ) : ZMod r) := by push_cast; rfl
    rw [hsum_cast]
    by_cases hbc : b ≤ c k
    · have hnat_eq : r - b + c k = r + (c k - b) := by omega
      have hlt : c k - b < r := by omega
      have hmod : ((r - b + c k : ℕ) : ZMod r) = ((c k - b : ℕ) : ZMod r) := by
        rw [hnat_eq, Nat.cast_add, ZMod.natCast_self, zero_add]
      rw [hmod]
      have hval : (((c k - b : ℕ) : ZMod r).val) = c k - b := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      unfold oneLoopBdryFactor
      rw [ite_eq_left hbc]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hcast_diff : ((c k - b : ℕ) : ℚ) = ((c k : ℤ) - (b : ℤ) : ℚ) := by
        rw [Nat.cast_sub hbc]; push_cast; rfl
      by_cases hcb0 : c k - b = 0
      · have heq : c k = b := by omega
        have hcmod : ((c k - b : ℕ) : ZMod r) = 0 := by simp [hcb0]
        rw [hcmod, neg_zero, ZMod.val_zero]
        simp [heq]
      · have hne0 : ((c k - b : ℕ) : ZMod r) ≠ 0 := by
          intro h0
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_zero, hval] at hv
          exact hcb0 hv
        have hneg : (-((c k - b : ℕ) : ZMod r)).val = r - (c k - b) := by
          rw [ZMod.neg_val, ite_eq_right hne0, hval]
        rw [hval, hneg, Nat.cast_sub hlt.le, hcast_diff]
    · have hlt_r : r - b + c k < r := by omega
      have hpos_bc : 0 < b - c k := by omega
      have hlt_bc : b - c k < r := by omega
      have hval : (((r - b + c k : ℕ) : ZMod r).val) = r - b + c k := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_r]
      have hne0 : ((r - b + c k : ℕ) : ZMod r) ≠ 0 := by
        intro h0
        have hv := congrArg ZMod.val h0
        rw [ZMod.val_zero, hval] at hv
        omega
      have hneg : (-((r - b + c k : ℕ) : ZMod r)).val = b - c k := by
        rw [ZMod.neg_val, ite_eq_right hne0, hval]
        omega
      unfold oneLoopBdryFactor
      rw [ite_eq_right hbc]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have h1 : ((r - b + c k : ℕ) : ℚ) = (r : ℚ) - ((b : ℤ) - (c k : ℤ) : ℚ) := by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
      have h2 : ((b - c k : ℕ) : ℚ) = ((b : ℤ) - (c k : ℤ) : ℚ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hval, hneg, h1, h2]
  rw [hsum_zmod, hsplit, hmain_eq, hbdry_eq, ← Polynomial.eval_add] at *
  rw [← hmul]
  field_simp [hrq]

end BernoulliAndPixtonCycle

/-! ### 4. Non-degenerate witnesses and sharpness -/

section Witnesses

/-- Concrete tree witness: on `twoVertexTreeGraph 3 {0, 1}` with `k = 1` and `1`-balanced
ramification `A = ![3, 0, -2]`, the unique admissible mod-`7` weighting realizes the integral
tree flow `-2` on edge `0`. -/
theorem twoVertexTree_flow_witness :
    let Γ := twoVertexTreeGraph 3 {0, 1}
    let A : Fin 3 → ℤ := ![3, 0, -2]
    IsKBalancedRamification Γ.graph.toDualGraph.arithmeticGenus 3 1 A ∧
      Γ.graph.toDualGraph.firstBetti = 0 ∧
      Γ.graph.toDualGraph.IsBridge 0 ∧
      treeEdgeFlow Γ.graph 1 A 0 = -2 ∧
      (admissibleKModWeightings Γ.graph 7 1 A).card = 1 ∧
      ∀ w ∈ admissibleKModWeightings Γ.graph 7 1 A,
        w (0, 0) = (-2 : ZMod 7) ∧ w (0, 1) = (2 : ZMod 7) := by
  intro Γ A
  have hgen : Γ.graph.toDualGraph.arithmeticGenus = 0 := Γ.arithmeticGenus_eq
  have hbal : IsKBalancedRamification Γ.graph.toDualGraph.arithmeticGenus 3 1 A := by
    rw [hgen, isKBalancedRamification_iff, Fin.sum_univ_three]
    norm_num [A]
  have hb : Γ.graph.toDualGraph.firstBetti = 0 := firstBetti_twoVertexTreeGraph 3 {0, 1}
  have hbr : Γ.graph.toDualGraph.IsBridge 0 := finDualGraph_isBridge_of_firstBetti_zero hb 0
  have hT := isSpanningTree_univ_of_firstBetti_eq_zero hb
  have hex := treeFlowOfTarget_exists_solution Γ.graph hT (vertexFlowTarget Γ.graph 1 A)
    (sum_vertexFlowTarget_eq_zero Γ.graph hbal)
  have hflow : treeEdgeFlow Γ.graph 1 A 0 = -2 := by
    have hv0 := hex.2 (0 : Fin 2)
    have hfilt : (Finset.univ.filter fun h : Fin 1 × Fin 2 ↦
        Γ.graph.endpoint h.1 h.2 = (0 : Fin 2)) = {(0, 0)} := by
      ext ⟨e, i⟩
      fin_cases e; fin_cases i <;> decide
    have hmark0 : (Finset.univ.filter fun i : Fin 3 ↦ Γ.graph.marking i = (0 : Fin 2)) =
        {0, 1} := by
      ext i; fin_cases i <;> decide
    have hlcd : Γ.graph.toDualGraph.logCanonicalDegree (0 : Fin 2) = 1 := by
      rw [logCanonicalDegree_def, valence_twoVertexTreeGraph, numMarkings_twoVertexTreeGraph_zero]
      decide
    have hvt : vertexFlowTarget Γ.graph 1 A (0 : Fin 2) = -2 := by
      rw [vertexFlowTarget, hlcd, hmark0]
      norm_num [A]
    rw [hfilt, Finset.sum_singleton] at hv0
    dsimp only [↓reduceIte] at hv0
    change treeEdgeFlow Γ.graph 1 A 0 = vertexFlowTarget Γ.graph 1 A (0 : Fin 2) at hv0
    rw [hv0, hvt]
  refine ⟨hbal, hb, hbr, hflow, card_admissibleKModWeightings_of_firstBetti_zero hb 7 hbal,
    fun w hw ↦ ?_⟩
  rw [mem_admissibleKModWeightings_iff, isAdmissibleKModWeighting_iff_treeEdgeFlow hb 7 hbal] at hw
  simpa [hflow] using hw 0

/-- Concrete 1-loop Bernoulli witness: on `oneLoopFinGraph 0 2`, `oneLoopBernoulliSumPoly` with
shift `![0]` and exponent `![1]` has `natDegree ≤ 2` and evaluates to `(4 : ℚ) / 3` at `r = 3`
and `4` at `r = 5`. -/
theorem selfLoop_oneLoop_bernoulli_witness :
    (oneLoopFinGraph 0 2).toDualGraph.firstBetti = 1 ∧
      IsKBalancedRamification (oneLoopFinGraph 0 2).toDualGraph.arithmeticGenus 2 0 ![1, -1] ∧
      (oneLoopBernoulliSumPoly ![0] ![1]).natDegree ≤ 2 ∧
      (oneLoopBernoulliSumPoly ![0] ![1]).eval 3 = (4 : ℚ) / 3 ∧
      (oneLoopBernoulliSumPoly ![0] ![1]).eval 5 = (4 : ℚ) := by
  have hb : (oneLoopFinGraph 0 2).toDualGraph.firstBetti = 1 := firstBetti_oneLoopFinGraph 0 2
  have hbal : IsKBalancedRamification (oneLoopFinGraph 0 2).toDualGraph.arithmeticGenus 2 0
      ![1, -1] := by
    rw [arithmeticGenus_oneLoopFinGraph, isKBalancedRamification_iff, Fin.sum_univ_two]
    norm_num
  have hdeg : (oneLoopBernoulliSumPoly ![0] ![1]).natDegree ≤ 2 := by
    refine (natDegree_oneLoopBernoulliSumPoly_le ![0] ![1]).trans ?_
    simp
  have hsup : (Finset.univ : Finset (Fin 1)).sup ![0] = 0 := by
    rw [Finset.univ_unique]; simp
  have hev3 : (oneLoopBernoulliSumPoly ![0] ![1]).eval 3 = (4 : ℚ) / 3 := by
    have h3 := eval_oneLoopBernoulliSumPoly_eq ![0] ![1] (r := 3) (by rw [hsup]; decide)
    rw [Nat.cast_ofNat] at h3
    rw [h3]
    simp_rw [Fintype.prod_unique]
    simp only [Fin.default_eq_zero, Matrix.cons_val_zero, Nat.cast_zero, add_zero, pow_one]
    have hs : (∑ x : Fin 3, (x : ZMod 3).val * (-(x : ZMod 3)).val) = 4 := by decide
    have hq : (∑ x : ZMod 3, (x.val : ℚ) * ((-x).val : ℚ)) = 4 := by
      have hcast : (∑ x : Fin 3, ((x : ZMod 3).val : ℚ) * ((-(x : ZMod 3)).val : ℚ)) =
          ((∑ x : Fin 3, (x : ZMod 3).val * (-(x : ZMod 3)).val : ℕ) : ℚ) := by
        push_cast; rfl
      change (∑ x : Fin 3, ((x : ZMod 3).val : ℚ) * ((-(x : ZMod 3)).val : ℚ)) = 4
      rw [hcast, hs]; norm_num
    rw [hq]; norm_num
  have hev5 : (oneLoopBernoulliSumPoly ![0] ![1]).eval 5 = (4 : ℚ) := by
    have h5 := eval_oneLoopBernoulliSumPoly_eq ![0] ![1] (r := 5) (by rw [hsup]; decide)
    rw [Nat.cast_ofNat] at h5
    rw [h5]
    simp_rw [Fintype.prod_unique]
    simp only [Fin.default_eq_zero, Matrix.cons_val_zero, Nat.cast_zero, add_zero, pow_one]
    have hs : (∑ x : Fin 5, (x : ZMod 5).val * (-(x : ZMod 5)).val) = 20 := by decide
    have hq : (∑ x : ZMod 5, (x.val : ℚ) * ((-x).val : ℚ)) = 20 := by
      have hcast : (∑ x : Fin 5, ((x : ZMod 5).val : ℚ) * ((-(x : ZMod 5)).val : ℚ)) =
          ((∑ x : Fin 5, (x : ZMod 5).val * (-(x : ZMod 5)).val : ℕ) : ℚ) := by
        push_cast; rfl
      change (∑ x : Fin 5, ((x : ZMod 5).val : ℚ) * ((-(x : ZMod 5)).val : ℚ)) = 20
      rw [hcast, hs]; norm_num
    rw [hq]; norm_num
  exact ⟨hb, hbal, hdeg, hev3, hev5⟩

/-- Sharpness witness: without `k`-balance, vertex balancing targets fail to sum to zero. -/
theorem isKBalancedRamification_sharpness_witness :
    ¬ IsKBalancedRamification 1 2 0 ![1, 0] ∧
      (∑ v : Fin 1, vertexFlowTarget (oneLoopFinGraph 0 2) 0 ![1, 0] v) ≠ 0 := by
  constructor
  · rw [isKBalancedRamification_iff, Fin.sum_univ_two]
    norm_num
  · rw [Fin.sum_univ_one, vertexFlowTarget]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦
        (oneLoopFinGraph 0 2).marking i = (0 : Fin 1)) = Finset.univ := by
      ext i; simp
    rw [hfilt, Fin.sum_univ_two]
    norm_num

end Witnesses

end AlgebraicGeometry.LogChowDoubleRamif
