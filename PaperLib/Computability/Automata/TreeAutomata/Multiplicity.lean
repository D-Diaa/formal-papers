module

public import PaperLib.Computability.Automata.TreeAutomata.RankedTree
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Multiplicity Tree Automata

This module develops multiplicity (weighted) tree automata over arbitrary commutative semirings,
together with their tensor-coefficient representation, positivity and co-linearity predicates,
and concrete non-degenerate witnesses. All results are proved under standard Lean axioms.

## Main definitions
* `PaperLib.TreeAutomata.multilinearCoeff`: extracts the tensor coefficients of a multilinear map
  on `Fin d → K` in the standard basis.
* `PaperLib.TreeAutomata.multilinearOfCoeff`: constructs a multilinear map on `Fin d → K` from its
  tensor coefficients.
* `PaperLib.TreeAutomata.MultiplicityTreeAutomaton`: a finite-dimensional multiplicity tree
  automaton over a ranked alphabet `Ω : ℕ → Type u` and commutative semiring `K`, specified by
  multilinear transition maps and an output vector.
* `PaperLib.TreeAutomata.MultiplicityTreeAutomaton.ofCoeff`: builds a multiplicity tree automaton
  directly from transition coefficient tensors and an output vector.
* `PaperLib.TreeAutomata.MultiplicityTreeAutomaton.eval` and
  `PaperLib.TreeAutomata.MultiplicityTreeAutomaton.weight`: state-vector evaluation and recognized
  formal tree series.
* `PaperLib.TreeAutomata.MultiplicityTreeAutomaton.IsPositive` and
  `PaperLib.TreeAutomata.MultiplicityTreeAutomaton.IsColinear`: non-negative and co-linear (at most
  one nonzero entry per transition column) multiplicity tree automata.
* `PaperLib.TreeAutomata.leafCountMTA` and `PaperLib.TreeAutomata.leafParityMTA`: two-dimensional
  witnesses over `BinaryLeafAlphabet` showing that positive automata strictly contain co-linear
  automata.

## Main results
* `PaperLib.TreeAutomata.multilinearCoeff_ofCoeff` and
  `PaperLib.TreeAutomata.multilinearOfCoeff_coeff`: mutual inverse identities between multilinear
  maps on `Fin d → K` and their tensor coefficients.
* `PaperLib.TreeAutomata.multilinearMap_apply_eq_sum_coeff`: explicit tensor-contraction expansion
  of any multilinear map on `Fin d → K`.
* `PaperLib.TreeAutomata.MultiplicityTreeAutomaton.eval_nonneg` and
  `PaperLib.TreeAutomata.MultiplicityTreeAutomaton.weight_nonneg`: positivity of state vectors and
  tree series for positive multiplicity tree automata over ordered commutative semirings.
* `PaperLib.TreeAutomata.leafCountMTA_weight`, `PaperLib.TreeAutomata.leafCountMTA_isPositive`, and
  `PaperLib.TreeAutomata.leafCountMTA_not_isColinear`: exact leaf-count evaluation and strict
  separation between positive and co-linear automata.
* `PaperLib.TreeAutomata.leafParityMTA_isColinear` and
  `PaperLib.TreeAutomata.leafParityMTA_weight`: a two-dimensional non-degenerate co-linear
  multiplicity tree automaton tracking leaf-count parity.

## References
* J. Berstel and C. Reutenauer, *Recognizable formal power series on trees*, Theoretical Computer
  Science 18 (1982), 115–148. DOI: 10.1016/0304-3975(82)90019-6.
* S. Bozapalidis, *Equational elements in additive algebras*, Theory of Computing Systems 32
  (1999), 1–33. DOI: 10.1007/s002240000110.
* M. Droste, W. Kuich, and H. Vogler (eds.), *Handbook of Weighted Automata*, Springer, 2009.
  DOI: 10.1007/978-3-642-01492-5.
* S. Kiefer, I. Marušić, and J. Worrell, *Minimisation of multiplicity tree automata*, Logical
  Methods in Computer Science 13(1:16) (2017). DOI: 10.23638/lmcs-13(1:16)2017.
-/

public section

namespace PaperLib.TreeAutomata

universe u v

/-! ### Multilinear Maps and Tensor Coefficients -/

section MultilinearCoeff

variable {k d : ℕ} {K : Type v} [CommSemiring K]

/-- Extract the tensor coefficient `c_i(j₁, ..., jₖ)` of a multilinear map
`η : (Fin d → K)^k → (Fin d → K)` by evaluating `η` on standard basis vectors
`e_{j₁}, ..., e_{jₖ}` and reading coordinate `i`. -/
def multilinearCoeff
    (η : MultilinearMap (RingHom.id K) (fun _ : Fin k => Fin d → K) (Fin d → K))
    (i : Fin d) (j : Fin k → Fin d) : K :=
  η (fun r => Pi.single (j r) 1) i

/-- Unfolding lemma for `multilinearCoeff`. -/
theorem multilinearCoeff_def
    (η : MultilinearMap (RingHom.id K) (fun _ : Fin k => Fin d → K) (Fin d → K))
    (i : Fin d) (j : Fin k → Fin d) :
    multilinearCoeff η i j = η (fun r => Pi.single (j r) 1) i := by rfl

/-- Construct a multilinear map `(Fin d → K)^k → (Fin d → K)` from a tensor of coefficients
`c : Fin d → (Fin k → Fin d) → K` via full contraction
`(xs, i) ↦ ∑ j, c i j * ∏ r, xs r (j r)`. -/
def multilinearOfCoeff (c : Fin d → (Fin k → Fin d) → K) :
    MultilinearMap (RingHom.id K) (fun _ : Fin k => Fin d → K) (Fin d → K) where
  toFun xs i := ∑ j : Fin k → Fin d, c i j * ∏ r : Fin k, xs r (j r)
  map_update_add' m p x y := by
    funext i
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hprod :
        ∏ r : Fin k, Function.update m p (x + y) r (j r) =
          (x (j p) + y (j p)) * ∏ r ∈ Finset.univ.erase p, m r (j r) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
      simp only [Function.update_self, Pi.add_apply]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    have hprod_x :
        ∏ r : Fin k, Function.update m p x r (j r) =
          x (j p) * ∏ r ∈ Finset.univ.erase p, m r (j r) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    have hprod_y :
        ∏ r : Fin k, Function.update m p y r (j r) =
          y (j p) * ∏ r ∈ Finset.univ.erase p, m r (j r) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    rw [hprod, hprod_x, hprod_y, add_mul, mul_add]
  map_update_smul' m p a x := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hprod_ax :
        ∏ r : Fin k, Function.update m p (a • x) r (j r) =
          (a * x (j p)) * ∏ r ∈ Finset.univ.erase p, m r (j r) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
      simp only [Function.update_self, Pi.smul_apply, smul_eq_mul]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    have hprod_x :
        ∏ r : Fin k, Function.update m p x r (j r) =
          x (j p) * ∏ r ∈ Finset.univ.erase p, m r (j r) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
    rw [hprod_ax, hprod_x, RingHom.id_apply]
    ac_rfl

/-- Application formula for `multilinearOfCoeff`. -/
@[simp] theorem multilinearOfCoeff_apply (c : Fin d → (Fin k → Fin d) → K)
    (xs : Fin k → Fin d → K) (i : Fin d) :
    multilinearOfCoeff c xs i = ∑ j : Fin k → Fin d, c i j * ∏ r : Fin k, xs r (j r) := by rfl

/-- Extracting the tensor coefficients of `multilinearOfCoeff c` recovers `c`. -/
@[simp] theorem multilinearCoeff_ofCoeff (c : Fin d → (Fin k → Fin d) → K)
    (i : Fin d) (j : Fin k → Fin d) :
    multilinearCoeff (multilinearOfCoeff c) i j = c i j := by
  rw [multilinearCoeff_def, multilinearOfCoeff_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    have hex : ∃ r : Fin k, j' r ≠ j r := by
      by_contra h
      push Not at h
      exact hj' (funext h)
    rcases hex with ⟨r, hr⟩
    have hprod : ∏ s : Fin k, (Pi.single (j s) (1 : K) : Fin d → K) (j' s) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (Pi.single_eq_of_ne hr _)
    rw [hprod, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Expansion of a vector `v : Fin d → K` in the standard basis `Pi.single m 1`. -/
private theorem pi_eq_sum_single (v : Fin d → K) :
    v = ∑ m : Fin d, v m • Pi.single m (1 : K) := by
  funext l
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single l]
  · simp
  · intro m _ hm
    simp [Pi.single_eq_of_ne (Ne.symm hm)]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

/-- Every multilinear map `η : (Fin d → K)^k → (Fin d → K)` expands as the tensor contraction of
its standard-basis coefficients `multilinearCoeff η`. -/
theorem multilinearMap_apply_eq_sum_coeff
    (η : MultilinearMap (RingHom.id K) (fun _ : Fin k => Fin d → K) (Fin d → K))
    (xs : Fin k → Fin d → K) (i : Fin d) :
    η xs i = ∑ j : Fin k → Fin d, multilinearCoeff η i j * ∏ r : Fin k, xs r (j r) := by
  have hxs : xs = fun r => ∑ m ∈ (Finset.univ : Finset (Fin d)), xs r m • Pi.single m (1 : K) :=
    funext fun r => pi_eq_sum_single (xs r)
  conv_lhs => rw [hxs]
  rw [MultilinearMap.map_sum_finset]
  rw [Finset.sum_apply]
  have hpi :
      Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset (Fin d))) = Finset.univ := by
    ext j
    simp
  rw [hpi]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MultilinearMap.map_smul_univ]
  simp only [Pi.smul_apply, smul_eq_mul, multilinearCoeff_def]
  exact mul_comm _ _

/-- Reconstructing a multilinear map from its tensor coefficients recovers the original map. -/
@[simp] theorem multilinearOfCoeff_coeff
    (η : MultilinearMap (RingHom.id K) (fun _ : Fin k => Fin d → K) (Fin d → K)) :
    multilinearOfCoeff (multilinearCoeff η) = η := by
  ext xs i
  rw [multilinearOfCoeff_apply, multilinearMap_apply_eq_sum_coeff]

end MultilinearCoeff

/-! ### Multiplicity Tree Automata -/

/-- A `d`-dimensional multiplicity (weighted) tree automaton over a ranked alphabet
`Ω : ℕ → Type u` and commutative semiring `K`, assigning to each `k`-ary symbol `σ : Ω k` a
`k`-linear transition map `(Fin d → K)^k → (Fin d → K)` together with an output vector
`output : Fin d → K`. -/
structure MultiplicityTreeAutomaton (Ω : ℕ → Type u) (K : Type v) [CommSemiring K] (d : ℕ) where
  /-- Multilinear transition map associated to each symbol of arity `k`. -/
  transition :
    ∀ {k : ℕ}, Ω k → MultilinearMap (RingHom.id K) (fun _ : Fin k => Fin d → K) (Fin d → K)
  /-- Output (final) weight vector in `Fin d → K`. -/
  output : Fin d → K

namespace MultiplicityTreeAutomaton

section Basic

variable {Ω : ℕ → Type u} {K : Type v} [CommSemiring K] {d : ℕ}

/-- Extensionality for multiplicity tree automata: two automata are equal iff they have the same
transitions and the same output vector. -/
@[ext] theorem ext {A B : MultiplicityTreeAutomaton Ω K d}
    (ht : ∀ {k : ℕ} (σ : Ω k), A.transition σ = B.transition σ)
    (ho : A.output = B.output) : A = B := by
  cases A
  cases B
  simp only [mk.injEq]
  refine ⟨?_, ho⟩
  funext k σ
  exact ht σ

/-- Tensor coefficient `c^σ_i(j₁, ..., jₖ)` of the transition map of `A` at symbol `σ`. -/
def coeff (A : MultiplicityTreeAutomaton Ω K d) {k : ℕ} (σ : Ω k)
    (i : Fin d) (j : Fin k → Fin d) : K :=
  multilinearCoeff (A.transition σ) i j

/-- Unfolding lemma for `MultiplicityTreeAutomaton.coeff`. -/
theorem coeff_def (A : MultiplicityTreeAutomaton Ω K d) {k : ℕ} (σ : Ω k)
    (i : Fin d) (j : Fin k → Fin d) :
    A.coeff σ i j = multilinearCoeff (A.transition σ) i j := by rfl

/-- Construct a multiplicity tree automaton directly from transition coefficient tensors
`c : ∀ {k}, Ω k → Fin d → (Fin k → Fin d) → K` and an output vector `out : Fin d → K`. -/
def ofCoeff (c : ∀ {k : ℕ}, Ω k → Fin d → (Fin k → Fin d) → K) (out : Fin d → K) :
    MultiplicityTreeAutomaton Ω K d where
  transition := fun σ => multilinearOfCoeff (c σ)
  output := out

/-- Transition map of `ofCoeff c out` at symbol `σ`. -/
@[simp] theorem ofCoeff_transition (c : ∀ {k : ℕ}, Ω k → Fin d → (Fin k → Fin d) → K)
    (out : Fin d → K) {k : ℕ} (σ : Ω k) :
    (ofCoeff c out).transition σ = multilinearOfCoeff (c σ) := by rfl

/-- Output vector of `ofCoeff c out`. -/
@[simp] theorem ofCoeff_output (c : ∀ {k : ℕ}, Ω k → Fin d → (Fin k → Fin d) → K)
    (out : Fin d → K) :
    (ofCoeff c out).output = out := by rfl

/-- Tensor coefficients of `ofCoeff c out` recover `c`. -/
@[simp] theorem coeff_ofCoeff (c : ∀ {k : ℕ}, Ω k → Fin d → (Fin k → Fin d) → K)
    (out : Fin d → K) {k : ℕ} (σ : Ω k) (i : Fin d) (j : Fin k → Fin d) :
    (ofCoeff c out).coeff σ i j = c σ i j := by
  rw [coeff_def, ofCoeff_transition, multilinearCoeff_ofCoeff]

/-- Reconstructing an automaton from its own tensor coefficients and output vector recovers it. -/
@[simp] theorem ofCoeff_coeff (A : MultiplicityTreeAutomaton Ω K d) :
    ofCoeff (fun σ => A.coeff σ) A.output = A := by
  refine MultiplicityTreeAutomaton.ext (fun σ => ?_) rfl
  rw [ofCoeff_transition]
  exact multilinearOfCoeff_coeff (A.transition σ)

/-- Bottom-up state-vector evaluation `μ_A(t) ∈ Fin d → K` of a multiplicity tree automaton `A`
on a ranked tree `t`. -/
def eval (A : MultiplicityTreeAutomaton Ω K d) : RankedTree Ω → (Fin d → K)
  | .node σ children => A.transition σ (fun i => A.eval (children i))

/-- Evaluation of a multiplicity tree automaton at an arbitrary node. -/
@[simp] theorem eval_node (A : MultiplicityTreeAutomaton Ω K d) {k : ℕ}
    (σ : Ω k) (children : Fin k → RankedTree Ω) :
    A.eval (RankedTree.node σ children) = A.transition σ (fun i => A.eval (children i)) := by rfl

/-- Evaluation of a multiplicity tree automaton at a leaf `σ ∈ Ω 0`. -/
@[simp] theorem eval_leaf (A : MultiplicityTreeAutomaton Ω K d) (σ : Ω 0) :
    A.eval (RankedTree.leaf σ) = A.transition σ Fin.elim0 := by
  rw [RankedTree.leaf_def, eval_node]
  congr 1
  funext i
  exact Fin.elim0 i

/-- Coordinatewise tensor-contraction expansion of `A.eval` at a node. -/
theorem eval_node_apply (A : MultiplicityTreeAutomaton Ω K d) {k : ℕ}
    (σ : Ω k) (children : Fin k → RankedTree Ω) (i : Fin d) :
    A.eval (RankedTree.node σ children) i =
      ∑ j : Fin k → Fin d,
        multilinearCoeff (A.transition σ) i j * ∏ r : Fin k, A.eval (children r) (j r) := by
  rw [eval_node, multilinearMap_apply_eq_sum_coeff]

/-- Coordinatewise evaluation of `A.eval` at a leaf in terms of nullary tensor coefficients. -/
theorem eval_leaf_apply (A : MultiplicityTreeAutomaton Ω K d) (σ : Ω 0) (i : Fin d) :
    A.eval (RankedTree.leaf σ) i = multilinearCoeff (A.transition σ) i Fin.elim0 := by
  rw [eval_leaf, multilinearCoeff_def]
  have h : (Fin.elim0 : Fin 0 → Fin d → K) = fun r => Pi.single (Fin.elim0 r) 1 :=
    funext fun r => Fin.elim0 r
  rw [h]

/-- Formal tree series recognized by a multiplicity tree automaton `A`: the inner product of the
output vector with the state vector `A.eval t`. -/
def weight (A : MultiplicityTreeAutomaton Ω K d) : TreeSeries Ω K :=
  fun t => dotProduct A.output (A.eval t)

/-- Unfolding lemma for `MultiplicityTreeAutomaton.weight`. -/
theorem weight_def (A : MultiplicityTreeAutomaton Ω K d) :
    A.weight = fun t => dotProduct A.output (A.eval t) := by rfl

/-- Pointwise evaluation formula for `MultiplicityTreeAutomaton.weight`. -/
@[simp] theorem weight_apply (A : MultiplicityTreeAutomaton Ω K d) (t : RankedTree Ω) :
    A.weight t = ∑ i : Fin d, A.output i * A.eval t i := by rfl

end Basic

/-! ### Positive and Co-linear Multiplicity Tree Automata -/

section PositiveAndColinear

variable {Ω : ℕ → Type u} {K : Type v} [CommSemiring K] {d : ℕ}

/-- A multiplicity tree automaton is *positive* (non-negative) if every coordinate of its output
vector and every tensor coefficient of every transition map is non-negative. -/
def IsPositive [PartialOrder K] (A : MultiplicityTreeAutomaton Ω K d) : Prop :=
  (∀ i : Fin d, 0 ≤ A.output i) ∧
    ∀ {k : ℕ} (σ : Ω k) (i : Fin d) (j : Fin k → Fin d),
      0 ≤ multilinearCoeff (A.transition σ) i j

/-- Unfolding lemma for `MultiplicityTreeAutomaton.IsPositive`. -/
theorem isPositive_def [PartialOrder K] (A : MultiplicityTreeAutomaton Ω K d) :
    A.IsPositive =
      ((∀ i : Fin d, 0 ≤ A.output i) ∧
        ∀ {k : ℕ} (σ : Ω k) (i : Fin d) (j : Fin k → Fin d),
          0 ≤ multilinearCoeff (A.transition σ) i j) := by rfl

/-- Characterization of `MultiplicityTreeAutomaton.IsPositive`. -/
theorem isPositive_iff [PartialOrder K] (A : MultiplicityTreeAutomaton Ω K d) :
    A.IsPositive ↔
      (∀ i : Fin d, 0 ≤ A.output i) ∧
        ∀ {k : ℕ} (σ : Ω k) (i : Fin d) (j : Fin k → Fin d),
          0 ≤ multilinearCoeff (A.transition σ) i j := Iff.rfl

/-- Positivity of an automaton constructed via `ofCoeff`. -/
theorem isPositive_ofCoeff_iff [PartialOrder K]
    (c : ∀ {k : ℕ}, Ω k → Fin d → (Fin k → Fin d) → K) (out : Fin d → K) :
    (ofCoeff c out).IsPositive ↔
      (∀ i : Fin d, 0 ≤ out i) ∧
        ∀ {k : ℕ} (σ : Ω k) (i : Fin d) (j : Fin k → Fin d), 0 ≤ c σ i j := by
  simp [isPositive_iff]

/-- Every output coordinate of a positive automaton is non-negative. -/
theorem IsPositive.output_nonneg [PartialOrder K] {A : MultiplicityTreeAutomaton Ω K d}
    (hA : A.IsPositive) (i : Fin d) : 0 ≤ A.output i :=
  hA.1 i

/-- Every transition tensor coefficient of a positive automaton is non-negative. -/
theorem IsPositive.coeff_nonneg [PartialOrder K] {A : MultiplicityTreeAutomaton Ω K d}
    (hA : A.IsPositive) {k : ℕ} (σ : Ω k) (i : Fin d) (j : Fin k → Fin d) :
    0 ≤ multilinearCoeff (A.transition σ) i j :=
  hA.2 σ i j

/-- Every coordinate of the state vector of a positive automaton is non-negative. -/
theorem eval_nonneg [PartialOrder K] [IsOrderedRing K]
    {A : MultiplicityTreeAutomaton Ω K d} (hA : A.IsPositive)
    (t : RankedTree Ω) (i : Fin d) :
    0 ≤ A.eval t i := by
  induction t generalizing i with
  | node σ children ih =>
    rw [eval_node_apply]
    refine Finset.sum_nonneg fun j _ => mul_nonneg (hA.coeff_nonneg σ i j) ?_
    exact Finset.prod_nonneg fun r _ => ih r (j r)

/-- Every tree weight assigned by a positive automaton is non-negative. -/
theorem weight_nonneg [PartialOrder K] [IsOrderedRing K]
    {A : MultiplicityTreeAutomaton Ω K d} (hA : A.IsPositive) (t : RankedTree Ω) :
    0 ≤ A.weight t := by
  rw [weight_apply]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hA.output_nonneg i) (eval_nonneg hA t i)

/-- A multiplicity tree automaton is *co-linear* if it is positive and every column `j` of every
transition tensor `multilinearCoeff (A.transition σ) · j` has at most one nonzero entry. -/
def IsColinear [PartialOrder K] (A : MultiplicityTreeAutomaton Ω K d) : Prop :=
  A.IsPositive ∧
    ∀ {k : ℕ} (σ : Ω k) (j : Fin k → Fin d) (i₁ i₂ : Fin d),
      multilinearCoeff (A.transition σ) i₁ j ≠ 0 →
      multilinearCoeff (A.transition σ) i₂ j ≠ 0 →
      i₁ = i₂

/-- Unfolding lemma for `MultiplicityTreeAutomaton.IsColinear`. -/
theorem isColinear_def [PartialOrder K] (A : MultiplicityTreeAutomaton Ω K d) :
    A.IsColinear =
      (A.IsPositive ∧
        ∀ {k : ℕ} (σ : Ω k) (j : Fin k → Fin d) (i₁ i₂ : Fin d),
          multilinearCoeff (A.transition σ) i₁ j ≠ 0 →
          multilinearCoeff (A.transition σ) i₂ j ≠ 0 →
          i₁ = i₂) := by rfl

/-- Characterization of `MultiplicityTreeAutomaton.IsColinear`. -/
theorem isColinear_iff [PartialOrder K] (A : MultiplicityTreeAutomaton Ω K d) :
    A.IsColinear ↔
      A.IsPositive ∧
        ∀ {k : ℕ} (σ : Ω k) (j : Fin k → Fin d) (i₁ i₂ : Fin d),
          multilinearCoeff (A.transition σ) i₁ j ≠ 0 →
          multilinearCoeff (A.transition σ) i₂ j ≠ 0 →
          i₁ = i₂ := Iff.rfl

/-- Every co-linear multiplicity tree automaton is positive. -/
theorem IsColinear.isPositive [PartialOrder K] {A : MultiplicityTreeAutomaton Ω K d}
    (hA : A.IsColinear) : A.IsPositive :=
  hA.1

/-- Column uniqueness for a co-linear multiplicity tree automaton. -/
theorem IsColinear.eq_of_coeff_ne_zero [PartialOrder K] {A : MultiplicityTreeAutomaton Ω K d}
    (hA : A.IsColinear) {k : ℕ} (σ : Ω k) (j : Fin k → Fin d) {i₁ i₂ : Fin d}
    (h₁ : multilinearCoeff (A.transition σ) i₁ j ≠ 0)
    (h₂ : multilinearCoeff (A.transition σ) i₂ j ≠ 0) :
    i₁ = i₂ :=
  hA.2 σ j i₁ i₂ h₁ h₂

/-- Co-linearity of an automaton constructed via `ofCoeff`. -/
theorem isColinear_ofCoeff_iff [PartialOrder K]
    (c : ∀ {k : ℕ}, Ω k → Fin d → (Fin k → Fin d) → K) (out : Fin d → K) :
    (ofCoeff c out).IsColinear ↔
      ((∀ i : Fin d, 0 ≤ out i) ∧
        ∀ {k : ℕ} (σ : Ω k) (i : Fin d) (j : Fin k → Fin d), 0 ≤ c σ i j) ∧
        ∀ {k : ℕ} (σ : Ω k) (j : Fin k → Fin d) (i₁ i₂ : Fin d),
          c σ i₁ j ≠ 0 → c σ i₂ j ≠ 0 → i₁ = i₂ := by
  simp [isColinear_iff, isPositive_ofCoeff_iff]

end PositiveAndColinear

end MultiplicityTreeAutomaton

/-! ### Non-Degenerate Witnesses over `BinaryLeafAlphabet` -/

section Witnesses

/-- Transition tensor coefficients for the two-dimensional leaf-counting automaton over
`BinaryLeafAlphabet`: `μ_a = ![1, 1]`, and for the binary symbol `b`,
`c^0_{0,1} = c^0_{1,0} = 1` and `c^1_{1,1} = 1` (all other entries `0`). -/
private def leafCountCoeff (K : Type v) [CommSemiring K] :
    ∀ {k : ℕ}, BinaryLeafAlphabet k → Fin 2 → (Fin k → Fin 2) → K
  | 0, _, _, _ => 1
  | 1, σ, _, _ => σ.elim
  | 2, _, i, j =>
      if i = 0 then
        if (j 0 = 0 ∧ j 1 = 1) ∨ (j 0 = 1 ∧ j 1 = 0) then 1 else 0
      else
        if j 0 = 1 ∧ j 1 = 1 then 1 else 0
  | _ + 3, σ, _, _ => σ.elim

/-- A concrete two-dimensional multiplicity tree automaton over `BinaryLeafAlphabet` whose state
vector on every tree `t` is `![(t.leafCount : K), 1]` and whose recognized tree series is the
leaf-count function `t ↦ (t.leafCount : K)`. -/
def leafCountMTA (K : Type v) [CommSemiring K] :
    MultiplicityTreeAutomaton BinaryLeafAlphabet K 2 :=
  MultiplicityTreeAutomaton.ofCoeff (leafCountCoeff K) ![1, 0]

/-- Output vector of `leafCountMTA K`. -/
@[simp] theorem leafCountMTA_output (K : Type v) [CommSemiring K] :
    (leafCountMTA K).output = ![1, 0] := by rfl

/-- Nullary transition coefficients of `leafCountMTA K`. -/
@[simp] theorem leafCountMTA_coeff_zero (K : Type v) [CommSemiring K]
    (σ : BinaryLeafAlphabet 0) (i : Fin 2) (j : Fin 0 → Fin 2) :
    multilinearCoeff ((leafCountMTA K).transition σ) i j = 1 := by
  change multilinearCoeff (multilinearOfCoeff (leafCountCoeff K σ)) i j = 1
  rw [multilinearCoeff_ofCoeff]
  rfl

/-- Binary transition coefficients of `leafCountMTA K`. -/
@[simp] theorem leafCountMTA_coeff_two (K : Type v) [CommSemiring K]
    (σ : BinaryLeafAlphabet 2) (i : Fin 2) (j : Fin 2 → Fin 2) :
    multilinearCoeff ((leafCountMTA K).transition σ) i j =
      if i = 0 then
        if (j 0 = 0 ∧ j 1 = 1) ∨ (j 0 = 1 ∧ j 1 = 0) then 1 else 0
      else
        if j 0 = 1 ∧ j 1 = 1 then 1 else 0 := by
  change multilinearCoeff (multilinearOfCoeff (leafCountCoeff K σ)) i j = _
  rw [multilinearCoeff_ofCoeff]
  rfl

/-- Expand a sum over `Fin 2 → Fin 2` into its four explicit terms. -/
private theorem sum_fin2_fin2 {K : Type v} [AddCommMonoid K] (f : (Fin 2 → Fin 2) → K) :
    ∑ j : Fin 2 → Fin 2, f j = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  have huniv :
      (Finset.univ : Finset (Fin 2 → Fin 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h0 : j 0 = 0 ∨ j 0 = 1 := by generalize j 0 = a; fin_cases a <;> simp
    have h1 : j 1 = 0 ∨ j 1 = 1 := by generalize j 1 = b; fin_cases b <;> simp
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · left; funext r; fin_cases r <;> simp [h0, h1]
    · right; left; funext r; fin_cases r <;> simp [h0, h1]
    · right; right; left; funext r; fin_cases r <;> simp [h0, h1]
    · right; right; right; funext r; fin_cases r <;> simp [h0, h1]
  rw [huniv]
  have h01 : (![0, 0] : Fin 2 → Fin 2) ≠ ![0, 1] := by
    intro h; exact absurd (congrFun h 1) (by decide)
  have h02 : (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 0] := by
    intro h; exact absurd (congrFun h 0) (by decide)
  have h03 : (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 1] := by
    intro h; exact absurd (congrFun h 0) (by decide)
  have h12 : (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 0] := by
    intro h; exact absurd (congrFun h 0) (by decide)
  have h13 : (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 1] := by
    intro h; exact absurd (congrFun h 0) (by decide)
  have h23 : (![1, 0] : Fin 2 → Fin 2) ≠ ![1, 1] := by
    intro h; exact absurd (congrFun h 1) (by decide)
  simp [Finset.sum_insert, h01, h02, h03, h12, h13, h23, add_assoc]

/-- Helper expanding the binary transition of `leafCountMTA K` on arbitrary input vectors. -/
private theorem leafCountMTA_transition_two {K : Type v} [CommSemiring K]
    (σ : BinaryLeafAlphabet 2) (xs : Fin 2 → Fin 2 → K) :
    (leafCountMTA K).transition σ xs =
      ![xs 0 0 * xs 1 1 + xs 0 1 * xs 1 0, xs 0 1 * xs 1 1] := by
  funext i
  rw [multilinearMap_apply_eq_sum_coeff, sum_fin2_fin2]
  fin_cases i
  · simp [leafCountMTA_coeff_two, Fin.prod_univ_two]
  · simp [leafCountMTA_coeff_two, Fin.prod_univ_two]

/-- State vector of `leafCountMTA K` on any tree `t` over `BinaryLeafAlphabet` is
`![(t.leafCount : K), 1]`. -/
@[simp] theorem leafCountMTA_eval (K : Type v) [CommSemiring K]
    (t : RankedTree BinaryLeafAlphabet) :
    (leafCountMTA K).eval t = ![(t.leafCount : K), 1] := by
  induction t with
  | node σ children ih =>
    rename_i k
    match k with
    | 0 =>
      rw [MultiplicityTreeAutomaton.eval_node]
      funext i
      rw [multilinearMap_apply_eq_sum_coeff]
      have huniv : (Finset.univ : Finset (Fin 0 → Fin 2)) = {Fin.elim0} := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext r
        exact Fin.elim0 r
      rw [huniv, Finset.sum_singleton, leafCountMTA_coeff_zero]
      fin_cases i <;> simp
    | 1 => exact σ.elim
    | 2 =>
      rw [MultiplicityTreeAutomaton.eval_node, leafCountMTA_transition_two]
      have h0 : (leafCountMTA K).eval (children 0) = ![((children 0).leafCount : K), 1] := ih 0
      have h1 : (leafCountMTA K).eval (children 1) = ![((children 1).leafCount : K), 1] := ih 1
      rw [h0, h1]
      simp [RankedTree.leafCount_node_succ, Fin.sum_univ_two]
    | _ + 3 => exact σ.elim

/-- The multiplicity tree automaton `leafCountMTA K` recognizes the leaf-count tree series. -/
theorem leafCountMTA_weight (K : Type v) [CommSemiring K]
    (t : RankedTree BinaryLeafAlphabet) :
    (leafCountMTA K).weight t = (t.leafCount : K) := by
  rw [MultiplicityTreeAutomaton.weight_apply, leafCountMTA_eval, leafCountMTA_output]
  simp [Fin.sum_univ_two]

/-- `leafCountMTA K` is positive over any partially ordered commutative semiring with `0 ≤ 1`. -/
theorem leafCountMTA_isPositive (K : Type v) [CommSemiring K]
    [PartialOrder K] [ZeroLEOneClass K] :
    (leafCountMTA K).IsPositive := by
  rw [MultiplicityTreeAutomaton.isPositive_iff]
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · intro k σ i j
    match k with
    | 0 =>
      rw [leafCountMTA_coeff_zero]
      exact zero_le_one
    | 1 => exact σ.elim
    | 2 =>
      rw [leafCountMTA_coeff_two]
      split_ifs <;> simp
    | _ + 3 => exact σ.elim

/-- `leafCountMTA K` is not co-linear whenever `K` is nontrivial, because the nullary transition
vector `![1, 1]` has two nonzero entries in its unique column. -/
theorem leafCountMTA_not_isColinear (K : Type v) [CommSemiring K]
    [PartialOrder K] [Nontrivial K] :
    ¬ (leafCountMTA K).IsColinear := by
  intro hcol
  let σ₀ : BinaryLeafAlphabet 0 := PUnit.unit
  have h0 : multilinearCoeff ((leafCountMTA K).transition σ₀) 0 Fin.elim0 ≠ 0 := by
    rw [leafCountMTA_coeff_zero]
    exact one_ne_zero
  have h1 : multilinearCoeff ((leafCountMTA K).transition σ₀) 1 Fin.elim0 ≠ 0 := by
    rw [leafCountMTA_coeff_zero]
    exact one_ne_zero
  have h01 : (0 : Fin 2) = 1 := hcol.eq_of_coeff_ne_zero σ₀ Fin.elim0 h0 h1
  exact absurd h01 (by decide)

/-- Transition tensor coefficients for the two-dimensional leaf-parity automaton over
`BinaryLeafAlphabet`: state `0` tracks odd leaf count and state `1` tracks even leaf count. -/
private def leafParityCoeff (K : Type v) [CommSemiring K] :
    ∀ {k : ℕ}, BinaryLeafAlphabet k → Fin 2 → (Fin k → Fin 2) → K
  | 0, _, i, _ => if i = 0 then 1 else 0
  | 1, σ, _, _ => σ.elim
  | 2, _, i, j =>
      if i = 0 then
        if j 0 ≠ j 1 then 1 else 0
      else
        if j 0 = j 1 then 1 else 0
  | _ + 3, σ, _, _ => σ.elim

/-- A concrete two-dimensional co-linear positive multiplicity tree automaton over
`BinaryLeafAlphabet` whose state vector is `![1, 0]` on trees with odd leaf count and `![0, 1]` on
trees with even leaf count. -/
def leafParityMTA (K : Type v) [CommSemiring K] :
    MultiplicityTreeAutomaton BinaryLeafAlphabet K 2 :=
  MultiplicityTreeAutomaton.ofCoeff (leafParityCoeff K) ![1, 0]

/-- Output vector of `leafParityMTA K`. -/
@[simp] theorem leafParityMTA_output (K : Type v) [CommSemiring K] :
    (leafParityMTA K).output = ![1, 0] := by rfl

/-- Nullary transition coefficients of `leafParityMTA K`. -/
@[simp] theorem leafParityMTA_coeff_zero (K : Type v) [CommSemiring K]
    (σ : BinaryLeafAlphabet 0) (i : Fin 2) (j : Fin 0 → Fin 2) :
    multilinearCoeff ((leafParityMTA K).transition σ) i j = if i = 0 then 1 else 0 := by
  change multilinearCoeff (multilinearOfCoeff (leafParityCoeff K σ)) i j = _
  rw [multilinearCoeff_ofCoeff]
  rfl

/-- Binary transition coefficients of `leafParityMTA K`. -/
@[simp] theorem leafParityMTA_coeff_two (K : Type v) [CommSemiring K]
    (σ : BinaryLeafAlphabet 2) (i : Fin 2) (j : Fin 2 → Fin 2) :
    multilinearCoeff ((leafParityMTA K).transition σ) i j =
      if i = 0 then
        if j 0 ≠ j 1 then 1 else 0
      else
        if j 0 = j 1 then 1 else 0 := by
  change multilinearCoeff (multilinearOfCoeff (leafParityCoeff K σ)) i j = _
  rw [multilinearCoeff_ofCoeff]
  rfl

/-- `leafParityMTA K` is a non-degenerate two-dimensional co-linear multiplicity tree automaton
over any partially ordered commutative semiring with `0 ≤ 1`. -/
theorem leafParityMTA_isColinear (K : Type v) [CommSemiring K]
    [PartialOrder K] [ZeroLEOneClass K] :
    (leafParityMTA K).IsColinear := by
  rw [MultiplicityTreeAutomaton.isColinear_iff, MultiplicityTreeAutomaton.isPositive_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> simp
  · intro k σ i j
    match k with
    | 0 =>
      rw [leafParityMTA_coeff_zero]
      split_ifs <;> simp
    | 1 => exact σ.elim
    | 2 =>
      rw [leafParityMTA_coeff_two]
      split_ifs <;> simp
    | _ + 3 => exact σ.elim
  · intro k σ j i₁ i₂ h₁ h₂
    match k with
    | 0 =>
      rw [leafParityMTA_coeff_zero] at h₁ h₂
      fin_cases i₁ <;> fin_cases i₂ <;> simp_all
    | 1 => exact σ.elim
    | 2 =>
      rw [leafParityMTA_coeff_two] at h₁ h₂
      fin_cases i₁ <;> fin_cases i₂ <;> simp_all
    | _ + 3 => exact σ.elim

/-- Helper expanding the binary transition of `leafParityMTA K` on arbitrary input vectors. -/
private theorem leafParityMTA_transition_two {K : Type v} [CommSemiring K]
    (σ : BinaryLeafAlphabet 2) (xs : Fin 2 → Fin 2 → K) :
    (leafParityMTA K).transition σ xs =
      ![xs 0 0 * xs 1 1 + xs 0 1 * xs 1 0, xs 0 0 * xs 1 0 + xs 0 1 * xs 1 1] := by
  funext i
  rw [multilinearMap_apply_eq_sum_coeff, sum_fin2_fin2]
  fin_cases i
  · simp [leafParityMTA_coeff_two, Fin.prod_univ_two]
  · simp [leafParityMTA_coeff_two, Fin.prod_univ_two]

/-- State vector of `leafParityMTA K`: `![1, 0]` if `t.leafCount` is odd and `![0, 1]` if
`t.leafCount` is even. -/
@[simp] theorem leafParityMTA_eval (K : Type v) [CommSemiring K]
    (t : RankedTree BinaryLeafAlphabet) :
    (leafParityMTA K).eval t = if t.leafCount % 2 = 1 then ![1, 0] else ![0, 1] := by
  induction t with
  | node σ children ih =>
    rename_i k
    match k with
    | 0 =>
      rw [MultiplicityTreeAutomaton.eval_node]
      funext i
      rw [multilinearMap_apply_eq_sum_coeff]
      have huniv : (Finset.univ : Finset (Fin 0 → Fin 2)) = {Fin.elim0} := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext r
        exact Fin.elim0 r
      rw [huniv, Finset.sum_singleton, leafParityMTA_coeff_zero]
      fin_cases i <;> simp
    | 1 => exact σ.elim
    | 2 =>
      rw [MultiplicityTreeAutomaton.eval_node, leafParityMTA_transition_two]
      have h0 := ih 0
      have h1 := ih 1
      rw [h0, h1]
      rw [RankedTree.leafCount_node_succ, Fin.sum_univ_two]
      have hm0 : (children 0).leafCount % 2 = 0 ∨ (children 0).leafCount % 2 = 1 := by omega
      have hm1 : (children 1).leafCount % 2 = 0 ∨ (children 1).leafCount % 2 = 1 := by omega
      rcases hm0 with hm0 | hm0 <;> rcases hm1 with hm1 | hm1 <;>
        have hsum : ((children 0).leafCount + (children 1).leafCount) % 2 =
            ((children 0).leafCount % 2 + (children 1).leafCount % 2) % 2 := Nat.add_mod _ _ 2 <;>
        simp [hm0, hm1, hsum]
    | _ + 3 => exact σ.elim

/-- `leafParityMTA K` assigns weight `1` to trees with odd leaf count and `0` to trees with even
leaf count. -/
theorem leafParityMTA_weight (K : Type v) [CommSemiring K]
    (t : RankedTree BinaryLeafAlphabet) :
    (leafParityMTA K).weight t = if t.leafCount % 2 = 1 then 1 else 0 := by
  rw [MultiplicityTreeAutomaton.weight_apply, leafParityMTA_eval, leafParityMTA_output]
  split_ifs <;> simp [Fin.sum_univ_two]

end Witnesses

end PaperLib.TreeAutomata

end
