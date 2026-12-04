module

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Prefix.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Binary Union Circuits (Union DAGs), Homomorphic Pullbacks, and Endpoint Counting

This module defines the free idempotent commutative semigroup interpretation (`finsetUnionInterp`)
of `Cslib.Circuits.Prefix.prefixSignature` circuits on `Finset (Fin n)`, together with a compact
binary union straight-line program representation (`UnionDAG n`) eliminating unary identity gates.

It establishes three core structural tools for lower bounds on monotone union circuits computing
contiguous range queries:

1. **Homomorphic pullback (`exists_pullback_unionDAG`)**: pulling back a `UnionDAG n` along an
   embedding `f : Fin m ↪ Fin n` preserves all nonempty preimage wire values while retaining only
   the *active* gates whose two children both hit `image f` with strictly smaller preimages.
2. **Subset restriction (`exists_restrict_unionDAG`)**: restricting a `UnionDAG n` to wires
   evaluated inside `image f` preserves all intra-subset wire values while counting only gates
   contained in `image f`.
3. **Earliest inactive hitting-gate endpoint lemmas (`exists_inactiveHit_min'`,
   `exists_inactiveHit_max'`)**: every element outside `image f` appearing as the minimum or
   maximum of a wire hitting `image f` is witnessed as the minimum or maximum of an *inactive*
   hitting gate.

## Main definitions

* `PaperLib.Computability.Circuit.finsetUnionInterp`: evaluation of `prefixSignature` gates on
  `Finset (Fin n)` by binary set union (`mul`) and identity (`id`), realizing the free idempotent
  commutative semigroup on `n` generators.
* `PaperLib.Computability.Circuit.UnionDAG`: binary union straight-line program on `n` singleton
  inputs.
* `PaperLib.Computability.Circuit.UnionDAG.eval`: wire evaluation of a `UnionDAG`.
* `PaperLib.Computability.Circuit.UnionDAG.ComputesRangeSet`: predicate asserting that a
  `UnionDAG` computes every interval `[a, b]` in a query set `Q`.
* `PaperLib.Computability.Circuit.preimageFinset`: preimage of a `Finset (Fin n)` under an
  embedding `f : Fin m ↪ Fin n`.
* `PaperLib.Computability.Circuit.UnionDAG.IsActive`,
  `PaperLib.Computability.Circuit.UnionDAG.IsInactiveHit`: active and inactive hitting gates with
  respect to an embedded subset.

## Main results

* `PaperLib.Computability.Circuit.exists_unionDAG_of_program`: converts any `prefixSignature`
  program into a `UnionDAG` of size equal to its binary gate count.
* `PaperLib.Computability.Circuit.exists_pullback_unionDAG`: homomorphic pullback of a `UnionDAG`
  onto an embedded subset of size equal to the number of active gates.
* `PaperLib.Computability.Circuit.exists_restrict_unionDAG`: restriction of a `UnionDAG` to wires
  contained in an embedded subset.
* `PaperLib.Computability.Circuit.exists_inactiveHit_min'`,
  `PaperLib.Computability.Circuit.exists_inactiveHit_max'`: inactive hitting-gate witnesses for
  external minima and maxima of hitting wires.
* `PaperLib.Computability.Circuit.unionDAG_card_nonSingleton_le_size`: any `UnionDAG` computing a
  set `Q` of non-singleton ranges has size at least `Q.card`.

## References

* Bernard Chazelle and Burton Rosenberg, *The complexity of computing partial sums off-line*,
  Internat. J. Comput. Geom. Appl. **1** (1991), no. 1, 33–45,
  `doi:10.1142/S0218195991000049`.
-/

public section

namespace PaperLib.Computability.Circuit

open Cslib.Circuits
open Cslib.Circuits.Prefix

/-- Interpretation of `Cslib.Circuits.Prefix.prefixSignature` on `Finset (Fin n)` by set union
(`mul`) and identity (`id`), realizing the free idempotent commutative semigroup on `n`
generators. -/
@[expose] def finsetUnionInterp (n : ℕ) : Interpretation prefixSignature (Finset (Fin n))
  | .mul, args => args 0 ∪ args 1
  | .id, args => args 0

/-- A binary union straight-line program on `n` inputs: wires `0, ..., n - 1` evaluate to
singletons `{j}`, and gate `k : Fin size` (at wire index `n + k`) computes the union of wires
`lhs k` and `rhs k`. -/
structure UnionDAG (n : ℕ) where
  /-- Number of binary union gates. -/
  size : ℕ
  /-- Left input wire index of each gate. -/
  lhs : Fin size → ℕ
  /-- Right input wire index of each gate. -/
  rhs : Fin size → ℕ
  /-- Acyclicity bound on left input wires. -/
  lhs_lt : ∀ k : Fin size, lhs k < n + k.val
  /-- Acyclicity bound on right input wires. -/
  rhs_lt : ∀ k : Fin size, rhs k < n + k.val

/-- Evaluates wire `idx < n + D.size` of a binary union DAG `D` over `(Finset (Fin n), ∪)`. -/
def UnionDAG.eval {n : ℕ} (D : UnionDAG n) (idx : ℕ) (h : idx < n + D.size) :
    Finset (Fin n) :=
  if hin : idx < n then
    {⟨idx, hin⟩}
  else
    let k : Fin D.size := ⟨idx - n, by omega⟩
    have hk : k.val = idx - n := rfl
    have hl : D.lhs k < idx := by
      have := D.lhs_lt k
      omega
    have hr : D.rhs k < idx := by
      have := D.rhs_lt k
      omega
    D.eval (D.lhs k) (by omega) ∪ D.eval (D.rhs k) (by omega)
termination_by idx

/-- Congruence of `UnionDAG.eval` with respect to wire index equality. -/
theorem UnionDAG.eval_congr {n : ℕ} (D : UnionDAG n) {i j : ℕ} (hij : i = j)
    (hi : i < n + D.size) (hj : j < n + D.size) :
    D.eval i hi = D.eval j hj := by
  subst hij
  rfl

/-- Input wire `j` evaluates to the singleton `{j}`. -/
theorem UnionDAG.eval_input {n : ℕ} (D : UnionDAG n) (j : Fin n) :
    D.eval j.val (by omega) = {j} := by
  rw [UnionDAG.eval]
  simp only [j.isLt, ↓reduceDIte]

/-- Gate wire `n + k` evaluates to the union of its two input wires. -/
theorem UnionDAG.eval_gate {n : ℕ} (D : UnionDAG n) (k : Fin D.size) :
    D.eval (n + k.val) (by omega) =
      D.eval (D.lhs k) (by have := D.lhs_lt k; omega) ∪
      D.eval (D.rhs k) (by have := D.rhs_lt k; omega) := by
  rw [UnionDAG.eval]
  have hnot : ¬ (n + k.val < n) := by omega
  simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- Every wire of a `UnionDAG` evaluates to a nonempty subset of `Fin n`. -/
theorem UnionDAG.eval_nonempty {n : ℕ} (D : UnionDAG n) :
    ∀ (idx : ℕ) (h : idx < n + D.size), (D.eval idx h).Nonempty := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | _ idx ih =>
    intro h
    by_cases hin : idx < n
    · rw [UnionDAG.eval]
      simp only [hin, ↓reduceDIte]
      exact Finset.singleton_nonempty _
    · obtain ⟨k, hk⟩ : ∃ k : Fin D.size, idx = n + k.val :=
        ⟨⟨idx - n, by omega⟩, by dsimp; omega⟩
      subst hk
      have hgate := D.eval_gate k
      have hl : D.lhs k < n + k.val := D.lhs_lt k
      have hne := ih (D.lhs k) hl (by omega)
      rw [hgate]
      exact hne.mono Finset.subset_union_left

/-- The empty `UnionDAG` with `0` binary union gates on `n` inputs. -/
def UnionDAG.empty (n : ℕ) : UnionDAG n where
  size := 0
  lhs := Fin.elim0
  rhs := Fin.elim0
  lhs_lt := fun k ↦ k.elim0
  rhs_lt := fun k ↦ k.elim0

/-- The empty `UnionDAG` has size `0`. -/
@[simp] theorem UnionDAG.size_empty (n : ℕ) : (UnionDAG.empty n).size = 0 := by rfl

/-- Appends one binary union gate combining wires `l` and `r` to a `UnionDAG`. -/
def UnionDAG.addGate {n : ℕ} (D : UnionDAG n) (l r : ℕ)
    (hl : l < n + D.size) (hr : r < n + D.size) : UnionDAG n where
  size := D.size + 1
  lhs := fun k ↦ if hk : k.val < D.size then D.lhs ⟨k.val, hk⟩ else l
  rhs := fun k ↦ if hk : k.val < D.size then D.rhs ⟨k.val, hk⟩ else r
  lhs_lt := fun k ↦ by
    split_ifs with hk
    · exact D.lhs_lt ⟨k.val, hk⟩
    · have : k.val = D.size := by omega
      omega
  rhs_lt := fun k ↦ by
    split_ifs with hk
    · exact D.rhs_lt ⟨k.val, hk⟩
    · have : k.val = D.size := by omega
      omega

/-- Appending a gate increases the size of a `UnionDAG` by `1`. -/
@[simp] theorem UnionDAG.size_addGate {n : ℕ} (D : UnionDAG n) (l r : ℕ)
    (hl : l < n + D.size) (hr : r < n + D.size) :
    (D.addGate l r hl hr).size = D.size + 1 := by rfl

/-- Appending a gate preserves the evaluations of all pre-existing wires. -/
theorem UnionDAG.eval_addGate_old {n : ℕ} (D : UnionDAG n) (l r : ℕ)
    (hl : l < n + D.size) (hr : r < n + D.size) :
    ∀ (idx : ℕ) (h : idx < n + D.size),
      (D.addGate l r hl hr).eval idx (by rw [size_addGate]; omega) = D.eval idx h := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | _ idx ih =>
    intro h
    by_cases hin : idx < n
    · rw [UnionDAG.eval, UnionDAG.eval]
      simp only [hin, ↓reduceDIte]
    · obtain ⟨t, ht, hidx_eq⟩ : ∃ (t : ℕ) (ht : t < D.size), idx = n + t :=
        ⟨idx - n, by omega, by omega⟩
      subst hidx_eq
      let k : Fin D.size := ⟨t, ht⟩
      let k' : Fin (D.addGate l r hl hr).size := ⟨t, by rw [size_addGate]; omega⟩
      have hl_eq : (D.addGate l r hl hr).lhs k' = D.lhs k := by
        dsimp only [UnionDAG.addGate, k', k]
        simp only [ht, ↓reduceDIte]
      have hr_eq : (D.addGate l r hl hr).rhs k' = D.rhs k := by
        dsimp only [UnionDAG.addGate, k', k]
        simp only [ht, ↓reduceDIte]
      have h1 := (D.addGate l r hl hr).eval_gate k'
      have h2 := D.eval_gate k
      have hlt_l : D.lhs k < n + t := D.lhs_lt k
      have hlt_r : D.rhs k < n + t := D.rhs_lt k
      have ih_l := ih (D.lhs k) hlt_l (by omega)
      have ih_r := ih (D.rhs k) hlt_r (by omega)
      rw [h1, h2]
      congr 1
      · exact ((D.addGate l r hl hr).eval_congr hl_eq _ _).trans ih_l
      · exact ((D.addGate l r hl hr).eval_congr hr_eq _ _).trans ih_r

/-- The newly appended gate of `D.addGate l r hl hr` evaluates to `D.eval l ∪ D.eval r`. -/
theorem UnionDAG.eval_addGate_last {n : ℕ} (D : UnionDAG n) (l r : ℕ)
    (hl : l < n + D.size) (hr : r < n + D.size) :
    (D.addGate l r hl hr).eval (n + D.size) (by rw [size_addGate]; omega) =
      D.eval l hl ∪ D.eval r hr := by
  let k' : Fin (D.addGate l r hl hr).size := ⟨D.size, by rw [size_addGate]; omega⟩
  have h1 := (D.addGate l r hl hr).eval_gate k'
  have hl_eq : (D.addGate l r hl hr).lhs k' = l := by
    dsimp only [UnionDAG.addGate, k']
    simp
  have hr_eq : (D.addGate l r hl hr).rhs k' = r := by
    dsimp only [UnionDAG.addGate, k']
    simp
  rw [h1]
  congr 1
  · exact ((D.addGate l r hl hr).eval_congr hl_eq _ _).trans (D.eval_addGate_old l r hl hr l hl)
  · exact ((D.addGate l r hl hr).eval_congr hr_eq _ _).trans (D.eval_addGate_old l r hl hr r hr)

/-- Every `prefixSignature` program converts into a `UnionDAG` of size equal to its binary gate
count (`cost (mul ↦ 1, id ↦ 0)`) computing all wire values of the program under
`finsetUnionInterp n`. -/
theorem exists_unionDAG_of_program {n : ℕ} :
    ∀ {g : ℕ} (p : Program prefixSignature n g),
      ∃ D : UnionDAG n,
        D.size = p.cost (fun | .mul => 1 | .id => 0) ∧
        ∀ w : Wire n g, ∃ (idx : ℕ) (h : idx < n + D.size),
          D.eval idx h = p.trace (finsetUnionInterp n) (fun j ↦ {j}) w
  | _, .empty => by
    refine ⟨UnionDAG.empty n, rfl, fun w ↦ ?_⟩
    cases w with
    | input j =>
      exact ⟨j.val, by rw [UnionDAG.size_empty]; omega, (UnionDAG.empty n).eval_input j⟩
    | gate k => exact k.elim0
  | _, .gate q line => by
    obtain ⟨D, hsz, htr⟩ := exists_unionDAG_of_program q
    cases line with
    | mk op wires =>
      cases op with
      | id =>
        refine ⟨D, ?_, fun w ↦ ?_⟩
        · rw [Program.cost_gate, hsz]; rfl
        · cases w with
          | input j => exact ⟨j.val, by omega, D.eval_input j⟩
          | gate k =>
            refine Fin.lastCases ?_ ?_ k
            · obtain ⟨idx, hidx, hev⟩ := htr (wires 0)
              refine ⟨idx, hidx, ?_⟩
              rw [Program.trace_gate_last]
              exact hev
            · intro k'
              obtain ⟨idx, hidx, hev⟩ := htr (.gate k')
              refine ⟨idx, hidx, ?_⟩
              change _ = (q.gate ⟨.id, wires⟩).trace (finsetUnionInterp n) (fun j ↦ {j})
                (Wire.gate k').castSucc
              rw [Program.trace_gate_castSucc]
              exact hev
      | mul =>
        obtain ⟨l, hl, hevl⟩ := htr (wires 0)
        obtain ⟨r, hr, hevr⟩ := htr (wires 1)
        refine ⟨D.addGate l r hl hr, ?_, fun w ↦ ?_⟩
        · rw [Program.cost_gate, UnionDAG.size_addGate, hsz]
        · cases w with
          | input j =>
            exact ⟨j.val, by rw [UnionDAG.size_addGate]; omega,
              (D.addGate l r hl hr).eval_input j⟩
          | gate k =>
            refine Fin.lastCases ?_ ?_ k
            · refine ⟨n + D.size, by rw [UnionDAG.size_addGate]; omega, ?_⟩
              rw [D.eval_addGate_last l r hl hr, Program.trace_gate_last]
              change D.eval l hl ∪ D.eval r hr =
                q.trace (finsetUnionInterp n) (fun j ↦ {j}) (wires 0) ∪
                q.trace (finsetUnionInterp n) (fun j ↦ {j}) (wires 1)
              rw [hevl, hevr]
            · intro k'
              obtain ⟨idx, hidx, hev⟩ := htr (.gate k')
              refine ⟨idx, by rw [UnionDAG.size_addGate]; omega, ?_⟩
              rw [D.eval_addGate_old l r hl hr idx hidx]
              change _ = (q.gate ⟨.mul, wires⟩).trace (finsetUnionInterp n) (fun j ↦ {j})
                (Wire.gate k').castSucc
              rw [Program.trace_gate_castSucc]
              exact hev

/-- Predicate asserting that every range `(a, b) ∈ Q` equals `D.eval idx` for some wire `idx`. -/
@[expose] def UnionDAG.ComputesRangeSet {n : ℕ} (D : UnionDAG n)
    (Q : Finset (Fin n × Fin n)) : Prop :=
  ∀ q ∈ Q, ∃ (idx : ℕ) (h : idx < n + D.size), D.eval idx h = Finset.Icc q.1 q.2

/-- Preimage of a subset `S : Finset (Fin n)` along an embedding `f : Fin m ↪ Fin n`. -/
def preimageFinset {m n : ℕ} (f : Fin m ↪ Fin n) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ f j ∈ S

/-- Membership characterization for `preimageFinset`. -/
theorem mem_preimageFinset {m n : ℕ} (f : Fin m ↪ Fin n) (S : Finset (Fin n)) (j : Fin m) :
    j ∈ preimageFinset f S ↔ f j ∈ S := by
  simp [preimageFinset]

/-- `preimageFinset` preserves binary unions. -/
theorem preimageFinset_union {m n : ℕ} (f : Fin m ↪ Fin n) (S T : Finset (Fin n)) :
    preimageFinset f (S ∪ T) = preimageFinset f S ∪ preimageFinset f T := by
  ext j
  simp [preimageFinset]

/-- The preimage of a singleton `{f j}` in the image of `f` is `{j}`. -/
theorem preimageFinset_singleton_of_mem {m n : ℕ} (f : Fin m ↪ Fin n) (j : Fin m) :
    preimageFinset f {f j} = {j} := by
  ext i
  simp only [mem_preimageFinset, Finset.mem_singleton]
  exact ⟨fun h ↦ f.injective h, fun h ↦ congrArg f h⟩

/-- The preimage of a singleton `{a}` outside `image f` is empty. -/
theorem preimageFinset_singleton_of_not_mem {m n : ℕ} (f : Fin m ↪ Fin n) {a : Fin n}
    (ha : a ∉ Finset.univ.image f) : preimageFinset f {a} = ∅ := by
  ext j
  simp only [mem_preimageFinset, Finset.mem_singleton, Finset.notMem_empty, iff_false]
  intro h
  exact ha (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)

/-- `preimageFinset` is monotone with respect to subset inclusion. -/
theorem preimageFinset_subset_mono {m n : ℕ} (f : Fin m ↪ Fin n) {S T : Finset (Fin n)}
    (h : S ⊆ T) : preimageFinset f S ⊆ preimageFinset f T := by
  intro j hj
  rw [mem_preimageFinset] at hj ⊢
  exact h hj

/-- A gate `k` of `D` is *active* with respect to `f : Fin m ↪ Fin n` if both of its child wires
have nonempty preimages under `f`, each strictly smaller than the gate's own preimage. -/
@[expose] def UnionDAG.IsActive {m n : ℕ} (D : UnionDAG n) (f : Fin m ↪ Fin n) (k : Fin D.size) :
    Prop :=
  (preimageFinset f (D.eval (D.lhs k) (by have := D.lhs_lt k; omega))).Nonempty ∧
  (preimageFinset f (D.eval (D.rhs k) (by have := D.rhs_lt k; omega))).Nonempty ∧
  preimageFinset f (D.eval (D.lhs k) (by have := D.lhs_lt k; omega)) ≠
    preimageFinset f (D.eval (n + k.val) (by omega)) ∧
  preimageFinset f (D.eval (D.rhs k) (by have := D.rhs_lt k; omega)) ≠
    preimageFinset f (D.eval (n + k.val) (by omega))

/-- A gate `k` of `D` is an *inactive hitting gate* with respect to `f` if its preimage under `f`
is nonempty while `k` is not active. -/
@[expose] def UnionDAG.IsInactiveHit {m n : ℕ} (D : UnionDAG n) (f : Fin m ↪ Fin n)
    (k : Fin D.size) : Prop :=
  (preimageFinset f (D.eval (n + k.val) (by omega))).Nonempty ∧ ¬ D.IsActive f k

/-- The finite set of active gates of `D` with respect to `f`. -/
def UnionDAG.activeGates {m n : ℕ} (D : UnionDAG n) (f : Fin m ↪ Fin n) : Finset (Fin D.size) :=
  Finset.univ.filter fun k ↦
    (preimageFinset f (D.eval (D.lhs k) (by have := D.lhs_lt k; omega))).Nonempty ∧
    (preimageFinset f (D.eval (D.rhs k) (by have := D.rhs_lt k; omega))).Nonempty ∧
    preimageFinset f (D.eval (D.lhs k) (by have := D.lhs_lt k; omega)) ≠
      preimageFinset f (D.eval (n + k.val) (by omega)) ∧
    preimageFinset f (D.eval (D.rhs k) (by have := D.rhs_lt k; omega)) ≠
      preimageFinset f (D.eval (n + k.val) (by omega))

/-- Membership characterization for `UnionDAG.activeGates`. -/
theorem UnionDAG.mem_activeGates {m n : ℕ} (D : UnionDAG n) (f : Fin m ↪ Fin n)
    (k : Fin D.size) : k ∈ D.activeGates f ↔ D.IsActive f k := by
  simp [UnionDAG.activeGates, UnionDAG.IsActive]

/-- The finite set of inactive hitting gates of `D` with respect to `f`. -/
def UnionDAG.inactiveHitGates {m n : ℕ} (D : UnionDAG n) (f : Fin m ↪ Fin n) :
    Finset (Fin D.size) :=
  Finset.univ.filter fun k ↦
    (preimageFinset f (D.eval (n + k.val) (by omega))).Nonempty ∧
    ¬ ((preimageFinset f (D.eval (D.lhs k) (by have := D.lhs_lt k; omega))).Nonempty ∧
       (preimageFinset f (D.eval (D.rhs k) (by have := D.rhs_lt k; omega))).Nonempty ∧
       preimageFinset f (D.eval (D.lhs k) (by have := D.lhs_lt k; omega)) ≠
         preimageFinset f (D.eval (n + k.val) (by omega)) ∧
       preimageFinset f (D.eval (D.rhs k) (by have := D.rhs_lt k; omega)) ≠
         preimageFinset f (D.eval (n + k.val) (by omega)))

/-- Membership characterization for `UnionDAG.inactiveHitGates`. -/
theorem UnionDAG.mem_inactiveHitGates {m n : ℕ} (D : UnionDAG n) (f : Fin m ↪ Fin n)
    (k : Fin D.size) : k ∈ D.inactiveHitGates f ↔ D.IsInactiveHit f k := by
  simp [UnionDAG.inactiveHitGates, UnionDAG.IsInactiveHit, UnionDAG.IsActive]

/-- **Homomorphic pullback of a union DAG**: for any embedding `f : Fin m ↪ Fin n`, there exists
a `UnionDAG m` whose size equals `(D.activeGates f).card` and which computes the preimage under
`f` of every wire of `D` whose preimage is nonempty. -/
theorem exists_pullback_unionDAG {m n : ℕ} (D : UnionDAG n) (f : Fin m ↪ Fin n) :
    ∃ D' : UnionDAG m,
      D'.size = (D.activeGates f).card ∧
      ∀ (idx : ℕ) (h : idx < n + D.size),
        (preimageFinset f (D.eval idx h)).Nonempty →
        ∃ (idx' : ℕ) (h' : idx' < m + D'.size),
          D'.eval idx' h' = preimageFinset f (D.eval idx h) := by
  have hrec : ∀ (t : ℕ) (ht : t ≤ D.size),
      ∃ D' : UnionDAG m,
        D'.size = ((D.activeGates f).filter fun k : Fin D.size ↦ k.val < t).card ∧
        ∀ (idx : ℕ) (h : idx < n + t),
          (preimageFinset f (D.eval idx (by omega))).Nonempty →
          ∃ (idx' : ℕ) (h' : idx' < m + D'.size),
            D'.eval idx' h' = preimageFinset f (D.eval idx (by omega)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨UnionDAG.empty m, ?_, fun idx h hne ↦ ?_⟩
      · simp
      · have hlt : idx < n := by omega
        have hev : ∀ h', D.eval idx h' = {⟨idx, hlt⟩} := fun h' ↦
          (D.eval_congr rfl h' _).trans (D.eval_input ⟨idx, hlt⟩)
        rw [hev] at hne
        obtain ⟨j, hj⟩ := hne
        rw [mem_preimageFinset, Finset.mem_singleton] at hj
        refine ⟨j.val, by rw [UnionDAG.size_empty]; omega, ?_⟩
        rw [hev, (UnionDAG.empty m).eval_input j, ← hj, preimageFinset_singleton_of_mem]
    | succ t ih =>
      intro ht
      obtain ⟨D', hsz', hmap'⟩ := ih (by omega)
      let k : Fin D.size := ⟨t, by omega⟩
      have hgate := D.eval_gate k
      have hl_lt : D.lhs k < n + t := D.lhs_lt k
      have hr_lt : D.rhs k < n + t := D.rhs_lt k
      have hfilt_step :
          ((D.activeGates f).filter fun j : Fin D.size ↦ j.val < t + 1) =
          ((D.activeGates f).filter fun j : Fin D.size ↦ j.val < t) ∪
            (if k ∈ D.activeGates f then {k} else ∅) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_union]
        split_ifs with hact
        · simp only [Finset.mem_singleton, Fin.ext_iff, k]
          constructor
          · intro ⟨hj1, hj2⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj2) with hlt | heq
            · left; exact ⟨hj1, hlt⟩
            · right; exact heq
          · rintro (⟨hj1, hlt⟩ | heq)
            · exact ⟨hj1, by omega⟩
            · exact ⟨by have hjeq : j = k := Fin.ext heq; rwa [hjeq], by omega⟩
        · simp only [Finset.notMem_empty, or_false]
          constructor
          · intro ⟨hj1, hj2⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj2) with hlt | heq
            · exact ⟨hj1, hlt⟩
            · have hjeq : j = k := Fin.ext heq
              exact absurd (hjeq ▸ hj1) hact
          · intro ⟨hj1, hlt⟩; exact ⟨hj1, by omega⟩
      have hdisj : Disjoint
          ((D.activeGates f).filter fun j : Fin D.size ↦ j.val < t)
          (if k ∈ D.activeGates f then {k} else ∅) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_filter] at hj1
        split_ifs at hj2 with hact
        · rw [Finset.mem_singleton] at hj2
          subst hj2
          exact Nat.lt_irrefl t hj1.2
        · exact Finset.notMem_empty _ hj2
      by_cases hact : k ∈ D.activeGates f
      · have hact' : D.IsActive f k := (D.mem_activeGates f k).mp hact
        obtain ⟨idxL, hidxL, hevL⟩ := hmap' (D.lhs k) hl_lt hact'.1
        obtain ⟨idxR, hidxR, hevR⟩ := hmap' (D.rhs k) hr_lt hact'.2.1
        refine ⟨D'.addGate idxL idxR hidxL hidxR, ?_, fun idx hidx hne ↦ ?_⟩
        · rw [hfilt_step, Finset.card_union_of_disjoint hdisj]
          simp only [hact, ↓reduceIte, Finset.card_singleton, UnionDAG.size_addGate]
          omega
        · rcases Nat.lt_or_eq_of_le (by omega : idx ≤ n + t) with hlt | heq
          · obtain ⟨idx', hidx', hev'⟩ := hmap' idx hlt hne
            refine ⟨idx', by rw [UnionDAG.size_addGate]; omega, ?_⟩
            rw [D'.eval_addGate_old idxL idxR hidxL hidxR idx' hidx']
            exact hev'
          · refine ⟨m + D'.size, by rw [UnionDAG.size_addGate]; omega, ?_⟩
            rw [D'.eval_addGate_last idxL idxR hidxL hidxR, hevL, hevR, ← preimageFinset_union]
            have heval_eq : D.eval idx (by omega) =
                D.eval (D.lhs k) (by omega) ∪ D.eval (D.rhs k) (by omega) :=
              (D.eval_congr (by dsimp only [k]; omega) _ _).trans hgate
            rw [heval_eq]
      · refine ⟨D', ?_, fun idx hidx hne ↦ ?_⟩
        · rw [hfilt_step, Finset.card_union_of_disjoint hdisj]
          simp only [hact, ↓reduceIte, Finset.card_empty, add_zero]
          exact hsz'
        · rcases Nat.lt_or_eq_of_le (by omega : idx ≤ n + t) with hlt | heq
          · exact hmap' idx hlt hne
          · have heval_eq : D.eval idx (by omega) =
                D.eval (D.lhs k) (by omega) ∪ D.eval (D.rhs k) (by omega) :=
              (D.eval_congr (by dsimp only [k]; omega) _ _).trans hgate
            have hpre_eq : preimageFinset f (D.eval idx (by omega)) =
                preimageFinset f (D.eval (D.lhs k) (by omega)) ∪
                preimageFinset f (D.eval (D.rhs k) (by omega)) := by
              rw [heval_eq, preimageFinset_union]
            have hnot_act : ¬ D.IsActive f k := fun h ↦ hact ((D.mem_activeGates f k).mpr h)
            have hk_eval : D.eval (n + k.val) (by omega) = D.eval idx (by omega) :=
              D.eval_congr (by dsimp only [k]; omega) _ _
            by_cases hL : (preimageFinset f (D.eval (D.lhs k) (by omega))).Nonempty
            · by_cases hR : (preimageFinset f (D.eval (D.rhs k) (by omega))).Nonempty
              · by_cases heqL : preimageFinset f (D.eval (D.lhs k) (by omega)) =
                    preimageFinset f (D.eval idx (by omega))
                · obtain ⟨idx', hidx', hev'⟩ := hmap' (D.lhs k) hl_lt hL
                  exact ⟨idx', hidx', hev'.trans heqL⟩
                · by_cases heqR : preimageFinset f (D.eval (D.rhs k) (by omega)) =
                      preimageFinset f (D.eval idx (by omega))
                  · obtain ⟨idx', hidx', hev'⟩ := hmap' (D.rhs k) hr_lt hR
                    exact ⟨idx', hidx', hev'.trans heqR⟩
                  · exact absurd ⟨hL, hR, by rwa [hk_eval], by rwa [hk_eval]⟩ hnot_act
              · rw [Finset.not_nonempty_iff_eq_empty] at hR
                have heqL : preimageFinset f (D.eval (D.lhs k) (by omega)) =
                    preimageFinset f (D.eval idx (by omega)) := by
                  rw [hpre_eq, hR, Finset.union_empty]
                obtain ⟨idx', hidx', hev'⟩ := hmap' (D.lhs k) hl_lt hL
                exact ⟨idx', hidx', hev'.trans heqL⟩
            · rw [Finset.not_nonempty_iff_eq_empty] at hL
              have heqR : preimageFinset f (D.eval (D.rhs k) (by omega)) =
                  preimageFinset f (D.eval idx (by omega)) := by
                rw [hpre_eq, hL, Finset.empty_union]
              have hR : (preimageFinset f (D.eval (D.rhs k) (by omega))).Nonempty := by
                rwa [heqR]
              obtain ⟨idx', hidx', hev'⟩ := hmap' (D.rhs k) hr_lt hR
              exact ⟨idx', hidx', hev'.trans heqR⟩
  obtain ⟨D', hsz', hmap'⟩ := hrec D.size (le_refl _)
  refine ⟨D', ?_, hmap'⟩
  rw [hsz']
  congr 1
  ext k
  simp

/-- **Subset restriction of a union DAG**: for any embedding `f : Fin m ↪ Fin n`, there exists a
`UnionDAG m` whose size equals the number of gates of `D` evaluating inside `image f` and which
computes the preimage under `f` of every wire evaluating inside `image f`. -/
theorem exists_restrict_unionDAG {m n : ℕ} (D : UnionDAG n) (f : Fin m ↪ Fin n) :
    ∃ D' : UnionDAG m,
      D'.size = (Finset.univ.filter fun k : Fin D.size ↦
        D.eval (n + k.val) (by omega) ⊆ Finset.univ.image f).card ∧
      ∀ (idx : ℕ) (h : idx < n + D.size),
        D.eval idx h ⊆ Finset.univ.image f →
        ∃ (idx' : ℕ) (h' : idx' < m + D'.size),
          D'.eval idx' h' = preimageFinset f (D.eval idx h) := by
  let SAll : Finset (Fin D.size) :=
    Finset.univ.filter fun k : Fin D.size ↦ D.eval (n + k.val) (by omega) ⊆ Finset.univ.image f
  have hrec : ∀ (t : ℕ) (ht : t ≤ D.size),
      ∃ D' : UnionDAG m,
        D'.size = (SAll.filter fun k : Fin D.size ↦ k.val < t).card ∧
        ∀ (idx : ℕ) (h : idx < n + t),
          D.eval idx (by omega) ⊆ Finset.univ.image f →
          ∃ (idx' : ℕ) (h' : idx' < m + D'.size),
            D'.eval idx' h' = preimageFinset f (D.eval idx (by omega)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨UnionDAG.empty m, ?_, fun idx h hsub ↦ ?_⟩
      · simp
      · have hlt : idx < n := by omega
        have hev : ∀ h', D.eval idx h' = {⟨idx, hlt⟩} := fun h' ↦
          (D.eval_congr rfl h' _).trans (D.eval_input ⟨idx, hlt⟩)
        rw [hev] at hsub
        have hmem : (⟨idx, hlt⟩ : Fin n) ∈ Finset.univ.image f :=
          hsub (Finset.mem_singleton_self _)
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        refine ⟨j.val, by rw [UnionDAG.size_empty]; omega, ?_⟩
        rw [hev, (UnionDAG.empty m).eval_input j, ← hj, preimageFinset_singleton_of_mem]
    | succ t ih =>
      intro ht
      obtain ⟨D', hsz', hmap'⟩ := ih (by omega)
      let k : Fin D.size := ⟨t, by omega⟩
      have hgate := D.eval_gate k
      have hl_lt : D.lhs k < n + t := D.lhs_lt k
      have hr_lt : D.rhs k < n + t := D.rhs_lt k
      have hfilt_step :
          (SAll.filter fun j : Fin D.size ↦ j.val < t + 1) =
          (SAll.filter fun j : Fin D.size ↦ j.val < t) ∪ (if k ∈ SAll then {k} else ∅) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_union]
        split_ifs with hsub
        · simp only [Finset.mem_singleton, Fin.ext_iff, k]
          constructor
          · intro ⟨hj1, hj2⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj2) with hlt | heq
            · left; exact ⟨hj1, hlt⟩
            · right; exact heq
          · rintro (⟨hj1, hlt⟩ | heq)
            · exact ⟨hj1, by omega⟩
            · exact ⟨by have hjeq : j = k := Fin.ext heq; rwa [hjeq], by omega⟩
        · simp only [Finset.notMem_empty, or_false]
          constructor
          · intro ⟨hj1, hj2⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj2) with hlt | heq
            · exact ⟨hj1, hlt⟩
            · have hjeq : j = k := Fin.ext heq
              exact absurd (hjeq ▸ hj1) hsub
          · intro ⟨hj1, hlt⟩; exact ⟨hj1, by omega⟩
      have hdisj : Disjoint
          (SAll.filter fun j : Fin D.size ↦ j.val < t) (if k ∈ SAll then {k} else ∅) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_filter] at hj1
        split_ifs at hj2 with hsub
        · rw [Finset.mem_singleton] at hj2; subst hj2; exact Nat.lt_irrefl t hj1.2
        · exact Finset.notMem_empty _ hj2
      by_cases hsub : k ∈ SAll
      · have hsub' : D.eval (n + k.val) (by omega) ⊆ Finset.univ.image f :=
          (Finset.mem_filter.mp hsub).2
        have hsubL : D.eval (D.lhs k) (by omega) ⊆ Finset.univ.image f := by
          rw [hgate] at hsub'; exact Finset.subset_union_left.trans hsub'
        have hsubR : D.eval (D.rhs k) (by omega) ⊆ Finset.univ.image f := by
          rw [hgate] at hsub'; exact Finset.subset_union_right.trans hsub'
        obtain ⟨idxL, hidxL, hevL⟩ := hmap' (D.lhs k) hl_lt hsubL
        obtain ⟨idxR, hidxR, hevR⟩ := hmap' (D.rhs k) hr_lt hsubR
        refine ⟨D'.addGate idxL idxR hidxL hidxR, ?_, fun idx hidx hsub_idx ↦ ?_⟩
        · rw [hfilt_step, Finset.card_union_of_disjoint hdisj]
          simp only [hsub, ↓reduceIte, Finset.card_singleton, UnionDAG.size_addGate]
          omega
        · rcases Nat.lt_or_eq_of_le (by omega : idx ≤ n + t) with hlt | heq
          · obtain ⟨idx', hidx', hev'⟩ := hmap' idx hlt hsub_idx
            refine ⟨idx', by rw [UnionDAG.size_addGate]; omega, ?_⟩
            rw [D'.eval_addGate_old idxL idxR hidxL hidxR idx' hidx']
            exact hev'
          · refine ⟨m + D'.size, by rw [UnionDAG.size_addGate]; omega, ?_⟩
            rw [D'.eval_addGate_last idxL idxR hidxL hidxR, hevL, hevR, ← preimageFinset_union]
            have heval_eq : D.eval idx (by omega) =
                D.eval (D.lhs k) (by omega) ∪ D.eval (D.rhs k) (by omega) :=
              (D.eval_congr (by dsimp only [k]; omega) _ _).trans hgate
            rw [heval_eq]
      · refine ⟨D', ?_, fun idx hidx hsub_idx ↦ ?_⟩
        · rw [hfilt_step, Finset.card_union_of_disjoint hdisj]
          simp only [hsub, ↓reduceIte, Finset.card_empty, add_zero]
          exact hsz'
        · rcases Nat.lt_or_eq_of_le (by omega : idx ≤ n + t) with hlt | heq
          · exact hmap' idx hlt hsub_idx
          · exfalso
            have heval_eq : D.eval (n + k.val) (by omega) = D.eval idx (by omega) :=
              D.eval_congr (by dsimp only [k]; omega) _ _
            exact hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heval_eq ▸ hsub_idx⟩)
  obtain ⟨D', hsz', hmap'⟩ := hrec D.size (le_refl _)
  refine ⟨D', ?_, hmap'⟩
  rw [hsz']
  congr 1
  ext k
  simp [SAll]

/-- **Earliest inactive hitting-gate minimum lemma**: if `a ∉ image f` is the minimum of some wire
of `D` whose preimage under `f` is nonempty, then some inactive hitting gate `k` of `D` also has
minimum `a`. -/
theorem exists_inactiveHit_min' {m n : ℕ} (D : UnionDAG n) (f : Fin m ↪ Fin n)
    {a : Fin n} (ha : a ∉ Finset.univ.image f)
    {idx : ℕ} (hidx : idx < n + D.size)
    (hmin : (D.eval idx hidx).min' (D.eval_nonempty idx hidx) = a)
    (hhit : (preimageFinset f (D.eval idx hidx)).Nonempty) :
    ∃ k : Fin D.size,
      D.IsInactiveHit f k ∧
      (D.eval (n + k.val) (by omega)).min' (D.eval_nonempty _ _) = a := by
  let S : Finset (Fin D.size) := Finset.univ.filter fun k : Fin D.size ↦
    (D.eval (n + k.val) (by omega)).min' (D.eval_nonempty _ _) = a ∧
    (preimageFinset f (D.eval (n + k.val) (by omega))).Nonempty
  have hS_ne : S.Nonempty := by
    by_cases hin : idx < n
    · exfalso
      have hev : D.eval idx hidx = {⟨idx, hin⟩} :=
        (D.eval_congr rfl _ _).trans (D.eval_input ⟨idx, hin⟩)
      have hja : (⟨idx, hin⟩ : Fin n) = a := by
        simpa only [hev, Finset.min'_singleton] using hmin
      rw [hev, hja, preimageFinset_singleton_of_not_mem f ha] at hhit
      exact Finset.not_nonempty_empty hhit
    · let k : Fin D.size := ⟨idx - n, by omega⟩
      have hk_eq : D.eval (n + k.val) (by omega) = D.eval idx hidx :=
        D.eval_congr (by dsimp only [k]; omega) _ _
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · simpa only [hk_eq] using hmin
      · simpa only [hk_eq] using hhit
  obtain ⟨k₀, hk₀_def⟩ : ∃ k₀ : Fin D.size, k₀ = S.min' hS_ne := ⟨S.min' hS_ne, rfl⟩
  have hk₀_mem : k₀ ∈ S := hk₀_def ▸ Finset.min'_mem S hS_ne
  rw [Finset.mem_filter] at hk₀_mem
  obtain ⟨_, hk₀_min, hk₀_hit⟩ := hk₀_mem
  have ha_mem : a ∈ D.eval (n + k₀.val) (Nat.add_lt_add_left k₀.isLt n) := by
    rw [← hk₀_min]; exact Finset.min'_mem _ _
  have hgate := D.eval_gate k₀
  rw [hgate, Finset.mem_union] at ha_mem
  have hchild_not_hit : ∀ (w : ℕ) (hw : w < n + k₀.val),
      a ∈ D.eval w (Nat.lt_trans hw (Nat.add_lt_add_left k₀.isLt n)) →
      D.eval w (Nat.lt_trans hw (Nat.add_lt_add_left k₀.isLt n)) ⊆
        D.eval (n + k₀.val) (Nat.add_lt_add_left k₀.isLt n) →
      ¬ (preimageFinset f
          (D.eval w (Nat.lt_trans hw (Nat.add_lt_add_left k₀.isLt n)))).Nonempty := by
    intro w hw ha_w hsub_w hne_w
    have hw_lt : w < n + D.size := Nat.lt_trans hw (Nat.add_lt_add_left k₀.isLt n)
    have hw_min : (D.eval w hw_lt).min' (D.eval_nonempty w hw_lt) = a := by
      apply le_antisymm
      · exact Finset.min'_le _ a ha_w
      · rw [← hk₀_min]
        exact Finset.min'_le _ _ (hsub_w (Finset.min'_mem _ _))
    by_cases hwin : w < n
    · have hev : D.eval w hw_lt = {⟨w, hwin⟩} :=
        (D.eval_congr rfl _ _).trans (D.eval_input ⟨w, hwin⟩)
      have hwa : (⟨w, hwin⟩ : Fin n) = a := by
        simpa only [hev, Finset.min'_singleton] using hw_min
      rw [hev, hwa, preimageFinset_singleton_of_not_mem f ha] at hne_w
      exact Finset.not_nonempty_empty hne_w
    · let k' : Fin D.size := ⟨w - n, by omega⟩
      have hk'_eq : D.eval (n + k'.val) (by omega) = D.eval w hw_lt :=
        D.eval_congr (by dsimp only [k']; omega) _ _
      have hk'_mem : k' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa only [hk'_eq] using hw_min, by simpa only [hk'_eq] using hne_w⟩
      have hle : k₀ ≤ k' := hk₀_def ▸ Finset.min'_le S k' hk'_mem
      change k₀.val ≤ k'.val at hle
      dsimp only [k'] at hle
      omega
  refine ⟨k₀, ⟨hk₀_hit, ?_⟩, hk₀_min⟩
  intro hact
  rcases ha_mem with haL | haR
  · exact hchild_not_hit (D.lhs k₀) (D.lhs_lt k₀) haL
      (by rw [hgate]; exact Finset.subset_union_left) hact.1
  · exact hchild_not_hit (D.rhs k₀) (D.rhs_lt k₀) haR
      (by rw [hgate]; exact Finset.subset_union_right) hact.2.1

/-- **Earliest inactive hitting-gate maximum lemma**: dual to `exists_inactiveHit_min'`, if
`c ∉ image f` is the maximum of some wire of `D` whose preimage under `f` is nonempty, then some
inactive hitting gate `k` of `D` also has maximum `c`. -/
theorem exists_inactiveHit_max' {m n : ℕ} (D : UnionDAG n) (f : Fin m ↪ Fin n)
    {c : Fin n} (hc : c ∉ Finset.univ.image f)
    {idx : ℕ} (hidx : idx < n + D.size)
    (hmax : (D.eval idx hidx).max' (D.eval_nonempty idx hidx) = c)
    (hhit : (preimageFinset f (D.eval idx hidx)).Nonempty) :
    ∃ k : Fin D.size,
      D.IsInactiveHit f k ∧
      (D.eval (n + k.val) (by omega)).max' (D.eval_nonempty _ _) = c := by
  let S : Finset (Fin D.size) := Finset.univ.filter fun k : Fin D.size ↦
    (D.eval (n + k.val) (by omega)).max' (D.eval_nonempty _ _) = c ∧
    (preimageFinset f (D.eval (n + k.val) (by omega))).Nonempty
  have hS_ne : S.Nonempty := by
    by_cases hin : idx < n
    · exfalso
      have hev : D.eval idx hidx = {⟨idx, hin⟩} :=
        (D.eval_congr rfl _ _).trans (D.eval_input ⟨idx, hin⟩)
      have hjc : (⟨idx, hin⟩ : Fin n) = c := by
        simpa only [hev, Finset.max'_singleton] using hmax
      rw [hev, hjc, preimageFinset_singleton_of_not_mem f hc] at hhit
      exact Finset.not_nonempty_empty hhit
    · let k : Fin D.size := ⟨idx - n, by omega⟩
      have hk_eq : D.eval (n + k.val) (by omega) = D.eval idx hidx :=
        D.eval_congr (by dsimp only [k]; omega) _ _
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · simpa only [hk_eq] using hmax
      · simpa only [hk_eq] using hhit
  obtain ⟨k₀, hk₀_def⟩ : ∃ k₀ : Fin D.size, k₀ = S.min' hS_ne := ⟨S.min' hS_ne, rfl⟩
  have hk₀_mem : k₀ ∈ S := hk₀_def ▸ Finset.min'_mem S hS_ne
  rw [Finset.mem_filter] at hk₀_mem
  obtain ⟨_, hk₀_max, hk₀_hit⟩ := hk₀_mem
  have hc_mem : c ∈ D.eval (n + k₀.val) (Nat.add_lt_add_left k₀.isLt n) := by
    rw [← hk₀_max]; exact Finset.max'_mem _ _
  have hgate := D.eval_gate k₀
  rw [hgate, Finset.mem_union] at hc_mem
  have hchild_not_hit : ∀ (w : ℕ) (hw : w < n + k₀.val),
      c ∈ D.eval w (Nat.lt_trans hw (Nat.add_lt_add_left k₀.isLt n)) →
      D.eval w (Nat.lt_trans hw (Nat.add_lt_add_left k₀.isLt n)) ⊆
        D.eval (n + k₀.val) (Nat.add_lt_add_left k₀.isLt n) →
      ¬ (preimageFinset f
          (D.eval w (Nat.lt_trans hw (Nat.add_lt_add_left k₀.isLt n)))).Nonempty := by
    intro w hw hc_w hsub_w hne_w
    have hw_lt : w < n + D.size := Nat.lt_trans hw (Nat.add_lt_add_left k₀.isLt n)
    have hw_max : (D.eval w hw_lt).max' (D.eval_nonempty w hw_lt) = c := by
      apply le_antisymm
      · rw [← hk₀_max]
        exact Finset.le_max' _ _ (hsub_w (Finset.max'_mem _ _))
      · exact Finset.le_max' _ c hc_w
    by_cases hwin : w < n
    · have hev : D.eval w hw_lt = {⟨w, hwin⟩} :=
        (D.eval_congr rfl _ _).trans (D.eval_input ⟨w, hwin⟩)
      have hwc : (⟨w, hwin⟩ : Fin n) = c := by
        simpa only [hev, Finset.max'_singleton] using hw_max
      rw [hev, hwc, preimageFinset_singleton_of_not_mem f hc] at hne_w
      exact Finset.not_nonempty_empty hne_w
    · let k' : Fin D.size := ⟨w - n, by omega⟩
      have hk'_eq : D.eval (n + k'.val) (by omega) = D.eval w hw_lt :=
        D.eval_congr (by dsimp only [k']; omega) _ _
      have hk'_mem : k' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa only [hk'_eq] using hw_max, by simpa only [hk'_eq] using hne_w⟩
      have hle : k₀ ≤ k' := hk₀_def ▸ Finset.min'_le S k' hk'_mem
      change k₀.val ≤ k'.val at hle
      dsimp only [k'] at hle
      omega
  refine ⟨k₀, ⟨hk₀_hit, ?_⟩, hk₀_max⟩
  intro hact
  rcases hc_mem with hcL | hcR
  · exact hchild_not_hit (D.lhs k₀) (D.lhs_lt k₀) hcL
      (by rw [hgate]; exact Finset.subset_union_left) hact.1
  · exact hchild_not_hit (D.rhs k₀) (D.rhs_lt k₀) hcR
      (by rw [hgate]; exact Finset.subset_union_right) hact.2.1

/-- Every `UnionDAG` computing a set `Q` of non-singleton ranges `[a, b]` (`a < b`) has size at
least `Q.card`. -/
theorem unionDAG_card_nonSingleton_le_size {n : ℕ} (D : UnionDAG n)
    (Q : Finset (Fin n × Fin n)) (hQ : ∀ q ∈ Q, q.1 < q.2) (hcomp : D.ComputesRangeSet Q) :
    Q.card ≤ D.size := by
  let gImg : Finset (Finset (Fin n)) :=
    Finset.univ.image fun k : Fin D.size ↦ D.eval (n + k.val) (by omega)
  let qImg : Finset (Finset (Fin n)) := Q.image fun q ↦ Finset.Icc q.1 q.2
  have hq_inj : Set.InjOn (fun q : Fin n × Fin n ↦ Finset.Icc q.1 q.2) (Q : Set _) := by
    intro q₁ hq₁ q₂ hq₂ heq
    dsimp only at heq
    have h1 : q₁.1 ≤ q₁.2 := le_of_lt (hQ q₁ hq₁)
    have h2 : q₂.1 ≤ q₂.2 := le_of_lt (hQ q₂ hq₂)
    have h1a : q₁.1 ∈ Finset.Icc q₂.1 q₂.2 := heq ▸ Finset.mem_Icc.mpr ⟨le_refl _, h1⟩
    have h1b : q₁.2 ∈ Finset.Icc q₂.1 q₂.2 := heq ▸ Finset.mem_Icc.mpr ⟨h1, le_refl _⟩
    have h2a : q₂.1 ∈ Finset.Icc q₁.1 q₁.2 := heq.symm ▸ Finset.mem_Icc.mpr ⟨le_refl _, h2⟩
    have h2b : q₂.2 ∈ Finset.Icc q₁.1 q₁.2 := heq.symm ▸ Finset.mem_Icc.mpr ⟨h2, le_refl _⟩
    exact Prod.ext (le_antisymm (Finset.mem_Icc.mp h2a).1 (Finset.mem_Icc.mp h1a).1)
      (le_antisymm (Finset.mem_Icc.mp h1b).2 (Finset.mem_Icc.mp h2b).2)
  have hsub : qImg ⊆ gImg := by
    intro S hS
    rw [Finset.mem_image] at hS
    obtain ⟨q, hq, rfl⟩ := hS
    obtain ⟨idx, hidx, hev⟩ := hcomp q hq
    by_cases hin : idx < n
    · exfalso
      have hev_in : D.eval idx hidx = {⟨idx, hin⟩} :=
        (D.eval_congr rfl _ _).trans (D.eval_input ⟨idx, hin⟩)
      rw [hev_in] at hev
      have h1 : q.1 ∈ ({⟨idx, hin⟩} : Finset (Fin n)) :=
        hev ▸ Finset.mem_Icc.mpr ⟨le_refl _, le_of_lt (hQ q hq)⟩
      have h2 : q.2 ∈ ({⟨idx, hin⟩} : Finset (Fin n)) :=
        hev ▸ Finset.mem_Icc.mpr ⟨le_of_lt (hQ q hq), le_refl _⟩
      rw [Finset.mem_singleton] at h1 h2
      have := hQ q hq
      rw [h1, h2] at this
      exact lt_irrefl _ this
    · refine Finset.mem_image.mpr ⟨⟨idx - n, by omega⟩, Finset.mem_univ _, ?_⟩
      exact (D.eval_congr (by dsimp; omega) _ _).trans hev
  calc
    Q.card = qImg.card := (Finset.card_image_of_injOn hq_inj).symm
    _ ≤ gImg.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin D.size)).card := Finset.card_image_le
    _ = D.size := Fintype.card_fin D.size

end PaperLib.Computability.Circuit
