module

public import PaperLib.Optimization.Control.PathComplete.Digraph
public import TauCeti.Data.Sym.Basic

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-!
# Sum, Composition, and Transitive Lifts of Labeled Directed Graphs

Canonical lift constructions on alphabet-labeled directed graphs (`Control.LabeledDigraph`)
used to analyze path-complete Lyapunov certificates and switching sequences:

1. **Symmetric sum lifts (`sumLiftSlice`, `sumLift`)**: the `T`-th symmetric power graph on
   unordered `T`-tuples `Sym S T`, together with the disjoint union over all positive orders
   `T > 0`, simulation of the base graph via diagonal replication, simulation monotonicity, and
   preservation of path-completeness.
2. **Forward and backward composition lifts (`forwardLiftSlice`, `forwardLift`,
   `backwardLiftSlice`, `backwardLift`)**: finite-memory buffer lifts on `S × (Fin T → α)` and
   their disjoint unions over `T : ℕ`, transpose duality between forward and backward lifts, and
   simulation monotonicity.
3. **Weak connectivity preservation**: preservation of sink-freeness and weak connectivity by the
   one-step forward lift, bisimulation isomorphism between iterated one-step forward lifts and
   higher-order forward slices, and inductive preservation of weak connectivity across all
   finite-order forward and backward composition lifts.
4. **Transitive forward composition lift (`TransCompStep`, `transitiveForwardLift`)**: the
   variable-horizon transition graph on `S × List α` simulating `G` and every finite-order forward
   composition lift.

## Main declarations

- `Control.LabeledDigraph.sumLiftSlice`, `Control.LabeledDigraph.sumLift`: `T`-th symmetric sum
  lift and positive-order disjoint union lift.
- `Control.LabeledDigraph.sumLift_simulates_slice`,
  `Control.LabeledDigraph.sumLiftSlice_simulates_self`,
  `Control.LabeledDigraph.sumLift_simulates_self`: simulation relations for sum lifts.
- `Control.LabeledDigraph.Simulates.sumLiftSlice`, `Control.LabeledDigraph.Simulates.sumLift`,
  `Control.LabeledDigraph.IsPathComplete.sumLiftSlice`,
  `Control.LabeledDigraph.IsPathComplete.sumLift`: monotonicity and path-completeness of sum lifts.
- `Control.LabeledDigraph.forwardLiftSlice`, `Control.LabeledDigraph.forwardLift`,
  `Control.LabeledDigraph.backwardLiftSlice`, `Control.LabeledDigraph.backwardLift`: forward and
  backward composition lifts.
- `Control.LabeledDigraph.backwardLiftSlice_eq_transpose_forwardLiftSlice_transpose`,
  `Control.LabeledDigraph.backwardLift_eq_transpose_forwardLift_transpose`: transpose duality.
- `Control.LabeledDigraph.IsSinkFree.forwardLiftSlice_one`,
  `Control.LabeledDigraph.IsWeaklyConnected.forwardLiftSlice_one`,
  `Control.LabeledDigraph.forwardLiftSlice_succ_simulates`,
  `Control.LabeledDigraph.forwardLiftSlice_one_forwardLiftSlice_simulates`,
  `Control.LabeledDigraph.IsWeaklyConnected.forwardLiftSlice`,
  `Control.LabeledDigraph.IsWeaklyConnected.backwardLiftSlice`: weak connectivity preservation.
- `Control.LabeledDigraph.TransCompStep`, `Control.LabeledDigraph.transitiveForwardLift`,
  `Control.LabeledDigraph.transitiveForwardLift_simulates_self`,
  `Control.LabeledDigraph.transitiveForwardLift_simulates_forwardLiftSlice`,
  `Control.LabeledDigraph.transitiveForwardLift_simulates_forwardLift`: transitive forward
  composition lift and simulation theorems.
-/

namespace Control

universe u v w

public section

namespace LabeledDigraph

variable {S : Type u} {α : Type v}

/-! ### Symmetric sum lifts -/

/-- The `T`-th symmetric sum lift of `G`, on unordered `T`-tuples `Sym S T`, with a labeled edge
from `u` to `v` carrying `i` whenever ordered representatives `a, b : Fin T → S` satisfy
`G.adj (a k) (b k) i` coordinatewise. -/
def sumLiftSlice (G : LabeledDigraph S α) (T : ℕ) : LabeledDigraph (Sym S T) α where
  adj u v i := ∃ a b : Fin T → S,
    Sym.ofFn a = u ∧ Sym.ofFn b = v ∧ ∀ k : Fin T, G.adj (a k) (b k) i

@[simp, grind =]
theorem sumLiftSlice_adj (G : LabeledDigraph S α) (T : ℕ) (u v : Sym S T) (i : α) :
    (G.sumLiftSlice T).adj u v i ↔
      ∃ a b : Fin T → S, Sym.ofFn a = u ∧ Sym.ofFn b = v ∧ ∀ k : Fin T, G.adj (a k) (b k) i :=
  Iff.rfl

theorem sumLiftSlice_def (G : LabeledDigraph S α) (T : ℕ) :
    G.sumLiftSlice T = ⟨fun u v i ↦ ∃ a b : Fin T → S,
      Sym.ofFn a = u ∧ Sym.ofFn b = v ∧ ∀ k : Fin T, G.adj (a k) (b k) i⟩ := by
  ext u v i
  exact sumLiftSlice_adj G T u v i

/-- The disjoint union of all positive-order symmetric sum lifts `G.sumLiftSlice T` (`T > 0`). -/
def sumLift (G : LabeledDigraph S α) :
    LabeledDigraph (Σ T : {T : ℕ // 0 < T}, Sym S T.1) α where
  adj p q i := ∃ h : p.1 = q.1, (G.sumLiftSlice p.1.1).adj p.2 (h ▸ q.2) i

@[simp, grind =]
theorem sumLift_adj (G : LabeledDigraph S α)
    (p q : Σ T : {T : ℕ // 0 < T}, Sym S T.1) (i : α) :
    G.sumLift.adj p q i ↔ ∃ h : p.1 = q.1, (G.sumLiftSlice p.1.1).adj p.2 (h ▸ q.2) i :=
  Iff.rfl

theorem sumLift_def (G : LabeledDigraph S α) :
    G.sumLift = ⟨fun p q i ↦ ∃ h : p.1 = q.1, (G.sumLiftSlice p.1.1).adj p.2 (h ▸ q.2) i⟩ := by
  ext p q i
  exact sumLift_adj G p q i

/-- The full symmetric sum lift simulates each positive-order slice `G.sumLiftSlice T`. -/
theorem sumLift_simulates_slice {T : ℕ} (hT : 0 < T) (G : LabeledDigraph S α) :
    G.sumLift.Simulates (G.sumLiftSlice T) :=
  simulates_iff.mpr ⟨fun u ↦ ⟨⟨T, hT⟩, u⟩, fun _ _ _ huv ↦ ⟨rfl, huv⟩⟩

/-- Every positive-order symmetric sum lift simulates the base graph `G` via diagonal
replication `s ↦ Sym.replicate T s`. -/
theorem sumLiftSlice_simulates_self {T : ℕ} (_hT : 0 < T) (G : LabeledDigraph S α) :
    (G.sumLiftSlice T).Simulates G := by
  refine simulates_iff.mpr ⟨Sym.replicate T, fun a b i hab ↦ ?_⟩
  rw [sumLiftSlice_adj]
  exact ⟨fun _ ↦ a, fun _ ↦ b,
    Sym.coe_injective (by simp [Sym.coe_replicate, Multiset.coe_replicate]),
    Sym.coe_injective (by simp [Sym.coe_replicate, Multiset.coe_replicate]),
    fun _ ↦ hab⟩

/-- The full positive-order symmetric sum lift simulates `G`. -/
theorem sumLift_simulates_self (G : LabeledDigraph S α) : G.sumLift.Simulates G :=
  (sumLift_simulates_slice Nat.zero_lt_one G).trans
    (sumLiftSlice_simulates_self Nat.zero_lt_one G)

/-- Simulation is monotone with respect to `sumLiftSlice`. -/
theorem Simulates.sumLiftSlice {S₁ : Type u} {S₂ : Type w}
    {G₁ : LabeledDigraph S₁ α} {G₂ : LabeledDigraph S₂ α}
    (hsim : G₁.Simulates G₂) (T : ℕ) :
    (G₁.sumLiftSlice T).Simulates (G₂.sumLiftSlice T) := by
  rcases simulates_iff.mp hsim with ⟨R, hR⟩
  refine simulates_iff.mpr ⟨Sym.map R, fun u v i huv ↦ ?_⟩
  rcases (sumLiftSlice_adj G₂ T u v i).mp huv with ⟨a, b, rfl, rfl, hab⟩
  rw [sumLiftSlice_adj]
  exact ⟨R ∘ a, R ∘ b, (Sym.map_ofFn R a).symm, (Sym.map_ofFn R b).symm,
    fun k ↦ hR (a k) (b k) i (hab k)⟩

/-- Simulation is monotone with respect to `sumLift`. -/
theorem Simulates.sumLift {S₁ : Type u} {S₂ : Type w}
    {G₁ : LabeledDigraph S₁ α} {G₂ : LabeledDigraph S₂ α}
    (hsim : G₁.Simulates G₂) :
    G₁.sumLift.Simulates G₂.sumLift := by
  rcases simulates_iff.mp hsim with ⟨R, hR⟩
  refine simulates_iff.mpr ⟨fun p ↦ ⟨p.1, Sym.map R p.2⟩, fun p q i hpq ↦ ?_⟩
  rcases p with ⟨T₁, u⟩
  rcases q with ⟨T₂, v⟩
  rcases (sumLift_adj G₂ ⟨T₁, u⟩ ⟨T₂, v⟩ i).mp hpq with ⟨h, huv⟩
  cases h
  rw [sumLift_adj]
  refine ⟨rfl, ?_⟩
  rcases (sumLiftSlice_adj G₂ T₁.1 u v i).mp huv with ⟨a, b, ha, hb, hab⟩
  rw [sumLiftSlice_adj]
  dsimp only
  exact ⟨R ∘ a, R ∘ b, by rw [← ha, Sym.map_ofFn], by rw [← hb, Sym.map_ofFn],
    fun k ↦ hR (a k) (b k) i (hab k)⟩

/-- Every positive-order symmetric sum lift of a path-complete graph is path-complete. -/
theorem IsPathComplete.sumLiftSlice {G : LabeledDigraph S α} (hG : G.IsPathComplete)
    {T : ℕ} (hT : 0 < T) :
    (G.sumLiftSlice T).IsPathComplete :=
  hG.of_simulates (sumLiftSlice_simulates_self hT G)

/-- The full positive-order symmetric sum lift of a path-complete graph is path-complete. -/
theorem IsPathComplete.sumLift {G : LabeledDigraph S α} (hG : G.IsPathComplete) :
    G.sumLift.IsPathComplete :=
  hG.of_simulates (sumLift_simulates_self G)

/-! ### Forward and backward composition lifts -/

/-- The `T`-step forward composition lift of `G` on `S × (Fin T → α)`. For `T = 0`, edges agree
with `G`; for `T = m + 1`, a state `(a, w)` stores a vertex `a` and `m + 1` pending edge labels
(newest at `0`, oldest at `Fin.last m`), and traversing `a --i--> b` emits `j = w (Fin.last m)`
while shifting `i` into the front of the buffer. -/
def forwardLiftSlice (G : LabeledDigraph S α) : (T : ℕ) → LabeledDigraph (S × (Fin T → α)) α
  | 0 => ⟨fun p q i ↦ G.adj p.1 q.1 i⟩
  | m + 1 => ⟨fun p q j ↦
      ∃ i : α, G.adj p.1 q.1 i ∧ j = p.2 (Fin.last m) ∧ q.2 = Fin.cons i (Fin.init p.2)⟩

@[simp, grind =]
theorem forwardLiftSlice_zero_adj (G : LabeledDigraph S α)
    (p q : S × (Fin 0 → α)) (i : α) :
    (G.forwardLiftSlice 0).adj p q i ↔ G.adj p.1 q.1 i :=
  Iff.rfl

@[simp, grind =]
theorem forwardLiftSlice_succ_adj (G : LabeledDigraph S α) (m : ℕ)
    (p q : S × (Fin (m + 1) → α)) (j : α) :
    (G.forwardLiftSlice (m + 1)).adj p q j ↔
      ∃ i : α, G.adj p.1 q.1 i ∧ j = p.2 (Fin.last m) ∧ q.2 = Fin.cons i (Fin.init p.2) :=
  Iff.rfl

/-- The disjoint union of all finite-order forward composition lifts of `G`. -/
def forwardLift (G : LabeledDigraph S α) :
    LabeledDigraph (Σ T : ℕ, S × (Fin T → α)) α where
  adj p q j := ∃ h : p.1 = q.1, (G.forwardLiftSlice p.1).adj p.2 (h ▸ q.2) j

@[simp, grind =]
theorem forwardLift_adj (G : LabeledDigraph S α)
    (p q : Σ T : ℕ, S × (Fin T → α)) (j : α) :
    G.forwardLift.adj p q j ↔ ∃ h : p.1 = q.1, (G.forwardLiftSlice p.1).adj p.2 (h ▸ q.2) j :=
  Iff.rfl

theorem forwardLift_def (G : LabeledDigraph S α) :
    G.forwardLift =
      ⟨fun p q j ↦ ∃ h : p.1 = q.1, (G.forwardLiftSlice p.1).adj p.2 (h ▸ q.2) j⟩ := by
  ext p q j
  exact forwardLift_adj G p q j

/-- The full forward composition lift simulates each finite-order slice `G.forwardLiftSlice T`. -/
theorem forwardLift_simulates_slice (T : ℕ) (G : LabeledDigraph S α) :
    G.forwardLift.Simulates (G.forwardLiftSlice T) :=
  simulates_iff.mpr ⟨fun p ↦ ⟨T, p⟩, fun _ _ _ hpq ↦ ⟨rfl, hpq⟩⟩

/-- The full forward composition lift simulates `G` via its order-`0` slice. -/
theorem forwardLift_simulates_self (G : LabeledDigraph S α) : G.forwardLift.Simulates G :=
  simulates_iff.mpr ⟨fun s ↦ ⟨0, (s, Fin.elim0)⟩, fun _ _ _ hab ↦ ⟨rfl, hab⟩⟩

/-- The `T`-th backward composition lift of `G` on `S × (Fin T → α)`, dual to `forwardLiftSlice`:
for `T = m + 1`, an edge from `(a, w')` to `(b, w)` labeled `j` corresponds to a base edge
`a --i--> b` with `j = w (Fin.last m)` and `w' = Fin.cons i (Fin.init w)`. -/
def backwardLiftSlice (G : LabeledDigraph S α) : (T : ℕ) → LabeledDigraph (S × (Fin T → α)) α
  | 0 => ⟨fun p q i ↦ G.adj p.1 q.1 i⟩
  | m + 1 => ⟨fun p q j ↦
      ∃ i : α, G.adj p.1 q.1 i ∧ j = q.2 (Fin.last m) ∧ p.2 = Fin.cons i (Fin.init q.2)⟩

@[simp, grind =]
theorem backwardLiftSlice_zero_adj (G : LabeledDigraph S α)
    (p q : S × (Fin 0 → α)) (i : α) :
    (G.backwardLiftSlice 0).adj p q i ↔ G.adj p.1 q.1 i :=
  Iff.rfl

@[simp, grind =]
theorem backwardLiftSlice_succ_adj (G : LabeledDigraph S α) (m : ℕ)
    (p q : S × (Fin (m + 1) → α)) (j : α) :
    (G.backwardLiftSlice (m + 1)).adj p q j ↔
      ∃ i : α, G.adj p.1 q.1 i ∧ j = q.2 (Fin.last m) ∧ p.2 = Fin.cons i (Fin.init q.2) :=
  Iff.rfl

/-- The disjoint union of all finite-order backward composition lifts of `G`. -/
def backwardLift (G : LabeledDigraph S α) :
    LabeledDigraph (Σ T : ℕ, S × (Fin T → α)) α where
  adj p q j := ∃ h : p.1 = q.1, (G.backwardLiftSlice p.1).adj p.2 (h ▸ q.2) j

@[simp, grind =]
theorem backwardLift_adj (G : LabeledDigraph S α)
    (p q : Σ T : ℕ, S × (Fin T → α)) (j : α) :
    G.backwardLift.adj p q j ↔ ∃ h : p.1 = q.1, (G.backwardLiftSlice p.1).adj p.2 (h ▸ q.2) j :=
  Iff.rfl

theorem backwardLift_def (G : LabeledDigraph S α) :
    G.backwardLift =
      ⟨fun p q j ↦ ∃ h : p.1 = q.1, (G.backwardLiftSlice p.1).adj p.2 (h ▸ q.2) j⟩ := by
  ext p q j
  exact backwardLift_adj G p q j

/-- The full backward composition lift simulates each slice `G.backwardLiftSlice T`. -/
theorem backwardLift_simulates_slice (T : ℕ) (G : LabeledDigraph S α) :
    G.backwardLift.Simulates (G.backwardLiftSlice T) :=
  simulates_iff.mpr ⟨fun p ↦ ⟨T, p⟩, fun _ _ _ hpq ↦ ⟨rfl, hpq⟩⟩

/-- The full backward composition lift simulates `G` via its order-`0` slice. -/
theorem backwardLift_simulates_self (G : LabeledDigraph S α) : G.backwardLift.Simulates G :=
  simulates_iff.mpr ⟨fun s ↦ ⟨0, (s, Fin.elim0)⟩, fun _ _ _ hab ↦ ⟨rfl, hab⟩⟩

/-- Transpose duality between backward and forward composition lift slices. -/
theorem backwardLiftSlice_eq_transpose_forwardLiftSlice_transpose
    (G : LabeledDigraph S α) (T : ℕ) :
    G.backwardLiftSlice T = (G.transpose.forwardLiftSlice T).transpose := by
  ext p q j
  cases T with
  | zero =>
    simp only [backwardLiftSlice_zero_adj, transpose_adj, forwardLiftSlice_zero_adj]
  | succ m =>
    simp only [backwardLiftSlice_succ_adj, transpose_adj, forwardLiftSlice_succ_adj]

/-- Transpose duality between the full backward and forward composition lifts. -/
theorem backwardLift_eq_transpose_forwardLift_transpose (G : LabeledDigraph S α) :
    G.backwardLift = (G.transpose.forwardLift).transpose := by
  ext ⟨T₁, p₂⟩ ⟨T₂, q₂⟩ j
  simp only [backwardLift_adj, transpose_adj, forwardLift_adj,
    backwardLiftSlice_eq_transpose_forwardLiftSlice_transpose]
  constructor
  · rintro ⟨rfl, hpq⟩
    exact ⟨rfl, hpq⟩
  · rintro ⟨rfl, hpq⟩
    exact ⟨rfl, hpq⟩

/-- Simulation is monotone with respect to `forwardLiftSlice`. -/
theorem Simulates.forwardLiftSlice {S₁ : Type u} {S₂ : Type w}
    {G₁ : LabeledDigraph S₁ α} {G₂ : LabeledDigraph S₂ α}
    (hsim : G₁.Simulates G₂) (T : ℕ) :
    (G₁.forwardLiftSlice T).Simulates (G₂.forwardLiftSlice T) := by
  rcases simulates_iff.mp hsim with ⟨R, hR⟩
  refine simulates_iff.mpr ⟨fun p ↦ (R p.1, p.2), fun p q j hpq ↦ ?_⟩
  cases T with
  | zero => exact hR p.1 q.1 j hpq
  | succ m =>
    rcases (forwardLiftSlice_succ_adj G₂ m p q j).mp hpq with ⟨i, hadj, hj, hq⟩
    exact (forwardLiftSlice_succ_adj G₁ m _ _ j).mpr ⟨i, hR p.1 q.1 i hadj, hj, hq⟩

/-- Simulation is monotone with respect to `forwardLift`. -/
theorem Simulates.forwardLift {S₁ : Type u} {S₂ : Type w}
    {G₁ : LabeledDigraph S₁ α} {G₂ : LabeledDigraph S₂ α}
    (hsim : G₁.Simulates G₂) :
    G₁.forwardLift.Simulates G₂.forwardLift := by
  rcases simulates_iff.mp hsim with ⟨R, hR⟩
  refine simulates_iff.mpr ⟨fun p ↦ ⟨p.1, (R p.2.1, p.2.2)⟩, fun p q j hpq ↦ ?_⟩
  rcases p with ⟨T₁, p₂⟩
  rcases q with ⟨T₂, q₂⟩
  rcases (forwardLift_adj G₂ ⟨T₁, p₂⟩ ⟨T₂, q₂⟩ j).mp hpq with ⟨h, hpq⟩
  cases h
  rw [forwardLift_adj]
  refine ⟨rfl, ?_⟩
  cases T₁ with
  | zero => exact hR p₂.1 q₂.1 j hpq
  | succ m =>
    rcases (forwardLiftSlice_succ_adj G₂ m p₂ q₂ j).mp hpq with ⟨i, hadj, hj, hq⟩
    exact (forwardLiftSlice_succ_adj G₁ m _ _ j).mpr ⟨i, hR p₂.1 q₂.1 i hadj, hj, hq⟩

/-- Simulation is monotone with respect to `backwardLiftSlice`. -/
theorem Simulates.backwardLiftSlice {S₁ : Type u} {S₂ : Type w}
    {G₁ : LabeledDigraph S₁ α} {G₂ : LabeledDigraph S₂ α}
    (hsim : G₁.Simulates G₂) (T : ℕ) :
    (G₁.backwardLiftSlice T).Simulates (G₂.backwardLiftSlice T) := by
  rw [backwardLiftSlice_eq_transpose_forwardLiftSlice_transpose,
    backwardLiftSlice_eq_transpose_forwardLiftSlice_transpose, simulates_transpose_iff]
  exact (simulates_transpose_iff.mpr hsim).forwardLiftSlice T

/-- Simulation is monotone with respect to `backwardLift`. -/
theorem Simulates.backwardLift {S₁ : Type u} {S₂ : Type w}
    {G₁ : LabeledDigraph S₁ α} {G₂ : LabeledDigraph S₂ α}
    (hsim : G₁.Simulates G₂) :
    G₁.backwardLift.Simulates G₂.backwardLift := by
  rw [backwardLift_eq_transpose_forwardLift_transpose,
    backwardLift_eq_transpose_forwardLift_transpose, simulates_transpose_iff]
  exact (simulates_transpose_iff.mpr hsim).forwardLift

/-! ### Connectedness preservation under composition lifts -/

/-- The one-step forward composition lift preserves sink-freeness. -/
theorem IsSinkFree.forwardLiftSlice_one {G : LabeledDigraph S α} (hsf : G.IsSinkFree) :
    (G.forwardLiftSlice 1).IsSinkFree := by
  rw [isSinkFree_iff]
  rintro ⟨a, w⟩
  obtain ⟨b, i, hab⟩ := isSinkFree_iff.mp hsf a
  exact ⟨(b, Fin.cons i (Fin.init w)), w (Fin.last 0),
    (forwardLiftSlice_succ_adj G 0 (a, w) _ _).mpr ⟨i, hab, rfl, rfl⟩⟩

/-- The one-step forward composition lift preserves weak connectivity when `G` is sink-free. -/
theorem IsWeaklyConnected.forwardLiftSlice_one {G : LabeledDigraph S α}
    (hwc : G.IsWeaklyConnected) (hsf : G.IsSinkFree) :
    (G.forwardLiftSlice 1).IsWeaklyConnected := by
  obtain ⟨⟨s₀⟩, hconn⟩ := isWeaklyConnected_iff.mp hwc
  obtain ⟨b₀, i₀, _⟩ := isSinkFree_iff.mp hsf s₀
  rw [isWeaklyConnected_iff]
  refine ⟨⟨(s₀, fun _ ↦ i₀)⟩, ?_⟩
  have hedge : ∀ (x y : S) (i : α) (u : Fin 1 → α),
      G.adj x y i → (G.forwardLiftSlice 1).HasEdge (x, u) (y, fun _ ↦ i) := by
    intro x y i u hxy
    rw [hasEdge_iff]
    refine ⟨u (Fin.last 0), (forwardLiftSlice_succ_adj G 0 (x, u) _ _).mpr
      ⟨i, hxy, rfl, ?_⟩⟩
    ext k
    have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.2)
    rw [hk, Fin.cons_zero]
  have hfiber : ∀ (x : S) (u u' : Fin 1 → α),
      Relation.EqvGen (G.forwardLiftSlice 1).HasEdge (x, u) (x, u') := by
    intro x u u'
    obtain ⟨y, i, hxy⟩ := isSinkFree_iff.mp hsf x
    exact Relation.EqvGen.trans _ (y, fun _ ↦ i) _
      (Relation.EqvGen.rel _ _ (hedge x y i u hxy))
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (hedge x y i u' hxy)))
  suffices hmain : ∀ a b : S, Relation.EqvGen G.HasEdge a b →
      ∀ u v : Fin 1 → α, Relation.EqvGen (G.forwardLiftSlice 1).HasEdge (a, u) (b, v) from
    fun p q ↦ hmain p.1 q.1 (hconn p.1 q.1) p.2 q.2
  intro a b hab
  induction hab with
  | rel x y hxy =>
    rcases hasEdge_iff.mp hxy with ⟨i, hi⟩
    intro u v
    exact Relation.EqvGen.trans _ (y, fun _ ↦ i) _
      (Relation.EqvGen.rel _ _ (hedge x y i u hi)) (hfiber y (fun _ ↦ i) v)
  | refl x => exact hfiber x
  | symm x y _ ih => intro u v; exact Relation.EqvGen.symm _ _ (ih v u)
  | trans x y z _ _ ih₁ ih₂ =>
    intro u v
    exact Relation.EqvGen.trans _ (y, u) _ (ih₁ u u) (ih₂ u v)

private def forwardSliceStepEquiv (S : Type u) (α : Type v) (k : ℕ) :
    (S × (Fin k → α)) × (Fin 1 → α) ≃ S × (Fin (k + 1) → α) where
  toFun p := (p.1.1, Fin.snoc p.1.2 (p.2 0))
  invFun q := ((q.1, Fin.init q.2), fun _ ↦ q.2 (Fin.last k))
  left_inv p := by
    rcases p with ⟨⟨a, w⟩, u⟩
    simp only [Fin.init_snoc, Fin.snoc_last]
    ext1
    · rfl
    · ext i
      rw [Subsingleton.elim i 0]
  right_inv q := by
    rcases q with ⟨a, v⟩
    simp only [Fin.snoc_init_self]

private theorem forwardSliceStepEquiv_adj_iff (G : LabeledDigraph S α) (k : ℕ)
    (p q : (S × (Fin k → α)) × (Fin 1 → α)) (j : α) :
    ((G.forwardLiftSlice k).forwardLiftSlice 1).adj p q j ↔
      (G.forwardLiftSlice (k + 1)).adj
        (forwardSliceStepEquiv S α k p) (forwardSliceStepEquiv S α k q) j := by
  rcases p with ⟨⟨a, w⟩, u⟩
  rcases q with ⟨⟨b, w'⟩, u'⟩
  cases k with
  | zero =>
    simp only [forwardLiftSlice_succ_adj, forwardLiftSlice_zero_adj, forwardSliceStepEquiv,
      Equiv.coe_fn_mk]
    constructor
    · rintro ⟨i, hab, hj, hu'⟩
      refine ⟨i, hab, ?_, ?_⟩
      · rw [Fin.snoc_last]
        exact hj
      · ext r
        have hr : r = Fin.last 0 := Fin.ext (Nat.lt_one_iff.mp r.2)
        rw [hr, Fin.snoc_last]
        have h0 := congrFun hu' 0
        rw [Fin.cons_zero] at h0
        exact h0
    · rintro ⟨i, hab, hj, hv'⟩
      refine ⟨i, hab, ?_, ?_⟩
      · rw [Fin.snoc_last] at hj
        exact hj
      · ext r
        have hr : r = 0 := Fin.ext (Nat.lt_one_iff.mp r.2)
        rw [hr, Fin.cons_zero]
        have h0 := congrFun hv' (Fin.last 0)
        rw [Fin.snoc_last] at h0
        exact h0
  | succ m =>
    simp only [forwardLiftSlice_succ_adj, forwardSliceStepEquiv, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨i₁, ⟨i₀, hab, hi₁, hw'⟩, hj, hu'⟩
      refine ⟨i₀, hab, ?_, ?_⟩
      · rw [Fin.snoc_last]
        exact hj
      · have hu'0 : u' 0 = w (Fin.last m) := by
          have h0 := congrFun hu' 0
          simpa [Fin.cons_zero, hi₁] using h0
        rw [hu'0, hw', Fin.init_snoc, ← Fin.cons_snoc_eq_snoc_cons, Fin.snoc_init_self]
    · rintro ⟨i₀, hab, hj, hv'⟩
      refine ⟨w (Fin.last m), ⟨i₀, hab, rfl, ?_⟩, ?_, ?_⟩
      · have hinit := congrArg Fin.init hv'
        rw [Fin.init_snoc, Fin.init_snoc] at hinit
        rw [hinit]
        ext r
        cases r using Fin.cases with
        | zero => rfl
        | succ s => rfl
      · rw [Fin.snoc_last] at hj
        exact hj
      · ext r
        have hr : r = 0 := Fin.ext (Nat.lt_one_iff.mp r.2)
        rw [hr, Fin.cons_zero]
        have hlast := congrFun hv' (Fin.last (m + 1))
        simpa [Fin.snoc_last, Fin.cons_last] using hlast

/-- `G.forwardLiftSlice (k + 1)` simulates `(G.forwardLiftSlice k).forwardLiftSlice 1`. -/
theorem forwardLiftSlice_succ_simulates (k : ℕ) (G : LabeledDigraph S α) :
    (G.forwardLiftSlice (k + 1)).Simulates ((G.forwardLiftSlice k).forwardLiftSlice 1) :=
  simulates_iff.mpr ⟨forwardSliceStepEquiv S α k, fun p q j hpq ↦
    (forwardSliceStepEquiv_adj_iff G k p q j).mp hpq⟩

/-- `(G.forwardLiftSlice k).forwardLiftSlice 1` simulates `G.forwardLiftSlice (k + 1)`. -/
theorem forwardLiftSlice_one_forwardLiftSlice_simulates (k : ℕ) (G : LabeledDigraph S α) :
    ((G.forwardLiftSlice k).forwardLiftSlice 1).Simulates (G.forwardLiftSlice (k + 1)) := by
  refine simulates_iff.mpr ⟨(forwardSliceStepEquiv S α k).symm, fun p q j hpq ↦ ?_⟩
  rw [forwardSliceStepEquiv_adj_iff]
  simpa using hpq

private theorem isWeaklyConnected_of_equiv {S₁ : Type u} {S₂ : Type w}
    {G₁ : LabeledDigraph S₁ α} {G₂ : LabeledDigraph S₂ α}
    (e : S₂ ≃ S₁) (hadj : ∀ a b i, G₂.adj a b i ↔ G₁.adj (e a) (e b) i)
    (hwc : G₁.IsWeaklyConnected) : G₂.IsWeaklyConnected := by
  obtain ⟨⟨s₁⟩, hconn⟩ := isWeaklyConnected_iff.mp hwc
  rw [isWeaklyConnected_iff]
  refine ⟨⟨e.symm s₁⟩, fun a b ↦ ?_⟩
  have hpath := hconn (e a) (e b)
  suffices h : ∀ x y : S₁, Relation.EqvGen G₁.HasEdge x y →
      Relation.EqvGen G₂.HasEdge (e.symm x) (e.symm y) by
    simpa using h (e a) (e b) hpath
  intro x y hxy
  induction hxy with
  | rel u v huv =>
    rcases hasEdge_iff.mp huv with ⟨i, hi⟩
    refine Relation.EqvGen.rel _ _ (hasEdge_iff.mpr ⟨i, (hadj _ _ i).mpr ?_⟩)
    simpa using hi
  | refl u => exact Relation.EqvGen.refl _
  | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans u v z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private theorem isSinkFree_of_equiv {S₁ : Type u} {S₂ : Type w}
    {G₁ : LabeledDigraph S₁ α} {G₂ : LabeledDigraph S₂ α}
    (e : S₂ ≃ S₁) (hadj : ∀ a b i, G₂.adj a b i ↔ G₁.adj (e a) (e b) i)
    (hsf : G₁.IsSinkFree) : G₂.IsSinkFree := by
  rw [isSinkFree_iff]
  intro a
  obtain ⟨b', i, hb'⟩ := isSinkFree_iff.mp hsf (e a)
  refine ⟨e.symm b', i, (hadj _ _ i).mpr ?_⟩
  simpa using hb'

/-- Every finite-order forward composition lift of a weakly connected, sink-free graph is
weakly connected. -/
theorem IsWeaklyConnected.forwardLiftSlice {G : LabeledDigraph S α}
    (hwc : G.IsWeaklyConnected) (hsf : G.IsSinkFree) (T : ℕ) :
    (G.forwardLiftSlice T).IsWeaklyConnected := by
  suffices hboth : (G.forwardLiftSlice T).IsWeaklyConnected ∧ (G.forwardLiftSlice T).IsSinkFree from
    hboth.1
  induction T with
  | zero =>
    let e₀ : S × (Fin 0 → α) ≃ S := Equiv.prodUnique S (Fin 0 → α)
    have hadj₀ : ∀ a b i, (G.forwardLiftSlice 0).adj a b i ↔ G.adj (e₀ a) (e₀ b) i :=
      fun _ _ _ ↦ Iff.rfl
    exact ⟨isWeaklyConnected_of_equiv e₀ hadj₀ hwc, isSinkFree_of_equiv e₀ hadj₀ hsf⟩
  | succ k ih =>
    have hwc1 : ((G.forwardLiftSlice k).forwardLiftSlice 1).IsWeaklyConnected :=
      ih.1.forwardLiftSlice_one ih.2
    have hsf1 : ((G.forwardLiftSlice k).forwardLiftSlice 1).IsSinkFree :=
      ih.2.forwardLiftSlice_one
    let e := (forwardSliceStepEquiv S α k).symm
    have hadj : ∀ a b i, (G.forwardLiftSlice (k + 1)).adj a b i ↔
        ((G.forwardLiftSlice k).forwardLiftSlice 1).adj (e a) (e b) i := by
      intro a b i
      rw [forwardSliceStepEquiv_adj_iff]
      simp [e]
    exact ⟨isWeaklyConnected_of_equiv e hadj hwc1, isSinkFree_of_equiv e hadj hsf1⟩

/-- Every finite-order backward composition lift of a weakly connected, source-free graph is
weakly connected. -/
theorem IsWeaklyConnected.backwardLiftSlice {G : LabeledDigraph S α}
    (hwc : G.IsWeaklyConnected) (hsrc : G.IsSourceFree) (T : ℕ) :
    (G.backwardLiftSlice T).IsWeaklyConnected := by
  rw [backwardLiftSlice_eq_transpose_forwardLiftSlice_transpose, isWeaklyConnected_transpose_iff]
  exact (isWeaklyConnected_transpose_iff.mpr hwc).forwardLiftSlice
    (isSinkFree_transpose_iff.mpr hsrc) T

/-! ### Transitive closure of the forward composition lift -/

/-- One-step transition relation on `(state, pending-word)` pairs in `S × List α`: traversing an
edge `a --i--> b` in `G` prepends `i` to the pending label list `w`. -/
def TransCompStep (G : LabeledDigraph S α) (u v : S × List α) : Prop :=
  ∃ a b : S, ∃ i : α, ∃ w : List α, G.adj a b i ∧ u = (a, w) ∧ v = (b, i :: w)

@[simp, grind =]
theorem transCompStep_iff (G : LabeledDigraph S α) (u v : S × List α) :
    G.TransCompStep u v ↔
      ∃ a b : S, ∃ i : α, ∃ w : List α, G.adj a b i ∧ u = (a, w) ∧ v = (b, i :: w) :=
  Iff.rfl

theorem transCompStep_def (G : LabeledDigraph S α) :
    G.TransCompStep = fun u v ↦
      ∃ a b : S, ∃ i : α, ∃ w : List α, G.adj a b i ∧ u = (a, w) ∧ v = (b, i :: w) := by
  ext u v
  exact transCompStep_iff G u v

/-- The transitive closure of the forward composition lift on `S × List α`, where `(a, w)` has
a `k`-labeled edge to `(b, w')` iff `(b, w' ++ [k])` is reachable from `(a, w)` via zero or more
`TransCompStep` transitions. -/
def transitiveForwardLift (G : LabeledDigraph S α) : LabeledDigraph (S × List α) α where
  adj p q k := Relation.ReflTransGen G.TransCompStep p (q.1, q.2 ++ [k])

@[simp, grind =]
theorem transitiveForwardLift_adj (G : LabeledDigraph S α) (p q : S × List α) (k : α) :
    G.transitiveForwardLift.adj p q k ↔
      Relation.ReflTransGen G.TransCompStep p (q.1, q.2 ++ [k]) :=
  Iff.rfl

theorem transitiveForwardLift_def (G : LabeledDigraph S α) :
    G.transitiveForwardLift =
      ⟨fun p q k ↦ Relation.ReflTransGen G.TransCompStep p (q.1, q.2 ++ [k])⟩ := by
  ext p q k
  exact transitiveForwardLift_adj G p q k

/-- `G.transitiveForwardLift` simulates `G` via the empty-buffer embedding `s ↦ (s, [])`. -/
theorem transitiveForwardLift_simulates_self (G : LabeledDigraph S α) :
    G.transitiveForwardLift.Simulates G := by
  refine simulates_iff.mpr ⟨fun s ↦ (s, []), fun a b i hab ↦ ?_⟩
  rw [transitiveForwardLift_adj]
  exact Relation.ReflTransGen.single ⟨a, b, i, [], hab, rfl, rfl⟩

/-- `G.transitiveForwardLift` simulates every finite-order slice `G.forwardLiftSlice T` via
`(s, w) ↦ (s, List.ofFn w)`. -/
theorem transitiveForwardLift_simulates_forwardLiftSlice (T : ℕ) (G : LabeledDigraph S α) :
    G.transitiveForwardLift.Simulates (G.forwardLiftSlice T) := by
  refine simulates_iff.mpr ⟨fun p ↦ (p.1, List.ofFn p.2), fun p q k hpq ↦ ?_⟩
  dsimp only
  rw [transitiveForwardLift_adj]
  cases T with
  | zero =>
    rw [List.ofFn_zero, List.ofFn_zero]
    exact Relation.ReflTransGen.single ⟨p.1, q.1, k, [], hpq, rfl, rfl⟩
  | succ m =>
    rcases (forwardLiftSlice_succ_adj G m p q k).mp hpq with ⟨i, hadj, hk, hq⟩
    have hw : List.ofFn q.2 ++ [k] = i :: List.ofFn p.2 := by
      have hcons : List.ofFn (Fin.cons i (Fin.init p.2)) = i :: List.ofFn (Fin.init p.2) :=
        List.ofFn_succ
      have hsnoc : List.ofFn (Fin.snoc (Fin.init p.2) (p.2 (Fin.last m))) =
          List.ofFn (Fin.init p.2) ++ [p.2 (Fin.last m)] := by
        simpa [Fin.snoc_eq_append] using
          (List.ofFn_fin_append (Fin.init p.2) (Fin.cons (p.2 (Fin.last m)) Fin.elim0))
      rw [hq, hk, hcons, List.cons_append, ← hsnoc, Fin.snoc_init_self]
    rw [hw]
    exact Relation.ReflTransGen.single ⟨p.1, q.1, i, List.ofFn p.2, hadj, rfl, rfl⟩

/-- `G.transitiveForwardLift` simulates the full disjoint union `G.forwardLift`. -/
theorem transitiveForwardLift_simulates_forwardLift (G : LabeledDigraph S α) :
    G.transitiveForwardLift.Simulates G.forwardLift := by
  refine simulates_iff.mpr ⟨fun p ↦ (p.2.1, List.ofFn p.2.2), fun p q k hpq ↦ ?_⟩
  rcases p with ⟨T₁, p₂⟩
  rcases q with ⟨T₂, q₂⟩
  rcases (forwardLift_adj G ⟨T₁, p₂⟩ ⟨T₂, q₂⟩ k).mp hpq with ⟨h, hpq⟩
  cases h
  dsimp only
  rw [transitiveForwardLift_adj]
  cases T₁ with
  | zero =>
    rw [List.ofFn_zero, List.ofFn_zero]
    exact Relation.ReflTransGen.single ⟨p₂.1, q₂.1, k, [], hpq, rfl, rfl⟩
  | succ m =>
    rcases (forwardLiftSlice_succ_adj G m p₂ q₂ k).mp hpq with ⟨i, hadj, hk, hq⟩
    have hw : List.ofFn q₂.2 ++ [k] = i :: List.ofFn p₂.2 := by
      have hcons : List.ofFn (Fin.cons i (Fin.init p₂.2)) = i :: List.ofFn (Fin.init p₂.2) :=
        List.ofFn_succ
      have hsnoc : List.ofFn (Fin.snoc (Fin.init p₂.2) (p₂.2 (Fin.last m))) =
          List.ofFn (Fin.init p₂.2) ++ [p₂.2 (Fin.last m)] := by
        simpa [Fin.snoc_eq_append] using
          (List.ofFn_fin_append (Fin.init p₂.2) (Fin.cons (p₂.2 (Fin.last m)) Fin.elim0))
      rw [hq, hk, hcons, List.cons_append, ← hsnoc, Fin.snoc_init_self]
    rw [hw]
    exact Relation.ReflTransGen.single ⟨p₂.1, q₂.1, i, List.ofFn p₂.2, hadj, rfl, rfl⟩

end LabeledDigraph

end

end Control
